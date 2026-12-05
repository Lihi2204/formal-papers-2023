module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Faouzi Bellili, Amine
   Mezghani, Josef A. Nossek, "Physically Consistent Models for Intelligent Reflective
   Surface-assisted Communications under Mutual Coupling and Element Size Constraint",
   arXiv:2302.11130 (v1), https://arxiv.org/abs/2302.11130v1. Copyright (c) 2023 Mohamed Akrout,
   Faouzi Bellili, Amine Mezghani, Josef A. Nossek; notice: "This work was supported by the
   Discovery Grants Program of the Natural Sciences and Engineering Research Council of Canada
   (NSERC) and Futurewei Technologies." Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2302_11130.ChannelModel
public import Papers.arxiv_2302_11130.MutualCoupling
public import Papers.arxiv_2302_11130.WirtingerGradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

/-!
# IRS Phase Shifter Optimization, Real Reactance Gradient, and Mutual Coupling Scenarios

This module formalizes the projected gradient ascent procedure for purely reactive IRS loads from
Section IV and the three mutual-coupling evaluation scenarios
from Section V of Mohamed Akrout, Faouzi Bellili, Amine Mezghani, and
Josef A. Nossek, *"Physically Consistent Models for Intelligent Reflective Surface-assisted
Communications under Mutual Coupling and Element Size Constraint"* (`arXiv:2302.11130v1`), in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_11130.matrixDSecIV_add_ne_signalPlusNoiseMatrix_of_chuImpedance` and
  `Papers.arxiv_2302_11130.matrixDSecIV_add_ne_signalPlusNoiseMatrix_of_chuCircuit`:
  concrete 1-element Chu CMS antenna counterexamples (both unit-parameter and full matched
  multiport circuit realization) proving that omitting the Hermitian conjugate on $\bm{Q}$ in
  Section IV Eq. (15c) violates
  $\bm{D} + \bm{B}\bm{Q}\bm{E} = \mathbf{I} + \bm{H}\bm{R}_{\mathrm{T}}\bm{H}^{\mathsf{H}}$
  when $\bm{Z}_{\mathrm{RT}} \ne \mathbf{0}$.
- `Papers.arxiv_2302_11130.wirtingerDerivativeVec_ne_conjugateGradientVec_of_chuImpedance`:
  concrete Chu CMS counterexample proving that the stacked derivative $\mathrm{diag}(\bm{Q}\bm{P})$
  in Appendix I Eq. (21) (line 436) has strictly negative imaginary part whereas the true conjugate
  gradient $\mathrm{diag}(\bm{Q}\bm{P})^*$ in Section IV Eq. (14) has strictly positive imaginary
  part, so Appendix I line 436 differs from Eq. (14) and `TauCeti.conjWirtingerDeriv`.
- `Papers.arxiv_2302_11130.isSiegelUpperHalf_I_smul_diagonal_pureReactanceVec_add`,
  `Papers.arxiv_2302_11130.isUnit_det_diagonal_pureReactanceVec_add_of_symm_posDef_re`, and
  `Papers.arxiv_2302_11130.isUnit_det_diagonal_pureReactanceVec_add_of_isSymm_strictRowDiagDom_re`
  (passive reciprocal IRS resolvent invertibility via `PaperLib`'s `Matrix.IsSiegelUpperHalf`
  and `Matrix.IsStrictlyRowDiagDominant`).
- `Papers.arxiv_2302_11130.pureReactanceVec_update`,
  `Papers.arxiv_2302_11130.hasDerivAt_matrixQ_pureReactanceVec_update`,
  `Papers.arxiv_2302_11130.hasDerivAt_achievableRate_pureReactanceVec`, and
  `Papers.arxiv_2302_11130.deriv_achievableRate_pureReactanceVec`: exact real partial derivative
  $\frac{\partial C(\mathrm{j}\bm{X})}{\partial X_k} =
  2\Im\{(\mathrm{diag}(\bm{Q}(\mathrm{j}\bm{X})\bm{P}(\mathrm{j}\bm{X}))^*)_k\}$.
- `Papers.arxiv_2302_11130.gradientAscentStep`,
  `Papers.arxiv_2302_11130.gradientAscentStep_pureReactanceVec`,
  `Papers.arxiv_2302_11130.gradientAscentStep_pureReactanceVec_eq_deriv`,
  `Papers.arxiv_2302_11130.hasDerivAt_achievableRate_gradientAscentStep_zero`, and
  `Papers.arxiv_2302_11130.exists_pos_achievableRate_lt_gradientAscentStep`: projected gradient
  ascent update (Section IV, Eq. (16)), equivalence with real gradient ascent at step size
  $\alpha / 2$, and first-order strict rate ascent theorem.
- `Papers.arxiv_2302_11130.scenario1Rate`, `Papers.arxiv_2302_11130.scenario2Rate`,
  `Papers.arxiv_2302_11130.scenario3MismatchedRate`, and
  `Papers.arxiv_2302_11130.scenarios_agree_of_isDiag`: Section V mutual coupling, decoupled, and
  mismatched phase-shift evaluation scenarios.
- `Papers.arxiv_2302_11130.chuSystem_nonvacuity` and
  `Papers.arxiv_2302_11130.exists_strictAscent_chuSystem`: joint intended-domain non-vacuity
  and strict ascent witness on a coupled $2 \times 1$ planar Chu CMS IRS-assisted MIMO system.

## Source correspondence

- Section IV, Eqs. (15c) & (16) (`\label{eq:grad-expression-variables}`, `main.tex` lines 308,
  315–318): projected gradient ascent update
  on purely imaginary IRS loads $\bm{z}_{\mathrm{IRS}} = \mathrm{j}\bm{X}$.
- Appendix I (`\label{appendix:gradient-derivation}`, `main.tex` lines 430–438, Eq. (21)):
  missing complex conjugate in the stacked gradient formula at line 436 compared against Eq. (14).
- Section V (`\label{sec:results}`, `main.tex` lines 330–357): Scenarios 1–3 comparing mutual
  coupling, decoupled diagonal modeling, and mismatched phase-shift optimization.

## Formalization Notes

See `README.md#formalization-notes` for details on the missing Hermitian conjugate in Section
IV Eq. (15c) and the missing complex conjugate in Appendix I Eq. (21) (line 436).
-/

public section

namespace Papers.arxiv_2302_11130

open Matrix Complex
open scoped Matrix BigOperators ComplexOrder

variable {ιT ιS ιR : Type*}

/-! ### Counterexamples for Section IV Eq. (15c) and Appendix I Eq. (21) (Line 436) -/

private lemma finOne_inv_zero_zero {M : Matrix (Fin 1) (Fin 1) ℂ} (hM : IsUnit M.det) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  have hMul : (M * M⁻¹) 0 0 = 1 := by
    rw [Matrix.mul_nonsing_inv _ hM]
    rfl
  rw [Matrix.mul_apply, Finset.sum_eq_single 0] at hMul
  · exact inv_eq_of_mul_eq_one_right hMul |>.symm
  · intro b _ hb
    exact False.elim (hb (Subsingleton.elim b 0))
  · intro h0
    exact False.elim (h0 (Finset.mem_univ 0))

/-- On a 1-element Chu CMS antenna system with physical parameters $a, c, R, f > 0$, non-zero
direct link $\bm{A} = \mathbf{I}$, $\bm{B} = \mathbf{I}$, $\bm{C} = \mathbf{I}$,
$\bm{R}_{\mathrm{T}} = \mathbf{I}$, and purely reactive load $z_{\mathrm{IRS},0} = \mathrm{j} X_0$
with $X_0 \le 0$, the resolvent $\bm{Q}$ is well-defined and invertible, but replacing
$\bm{Q}^{\mathsf{H}}$ by $\bm{Q}$ in $\bm{D}_{\mathrm{SecIV}}$ fails to equal the
signal-plus-noise matrix $\mathbf{I} + \bm{H}\bm{R}_{\mathrm{T}}\bm{H}^{\mathsf{H}}$. -/
theorem matrixDSecIV_add_ne_signalPlusNoiseMatrix_of_chuImpedance
    {a c R f : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 < R) (hf : 0 < f)
    {X : Fin 1 → ℝ} (hX : X 0 ≤ 0) :
    let Z_S : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ chuImpedance a c R f
    let z_IRS : Fin 1 → ℂ := pureReactanceVec X
    let I1 : Matrix (Fin 1) (Fin 1) ℂ := 1
    IsUnit (Matrix.diagonal z_IRS + Z_S).det ∧
      matrixDSecIV I1 I1 I1 Z_S I1 z_IRS +
          I1 * matrixQ Z_S z_IRS * matrixE I1 I1 I1 Z_S I1 z_IRS ≠
        signalPlusNoiseMatrix (channelMatrixABC I1 I1 I1 Z_S z_IRS) I1 := by
  intro Z_S z_IRS I1
  let z : ℂ := (Matrix.diagonal z_IRS + Z_S) 0 0
  have hz_re : 0 < z.re := by
    change 0 < (pureReactanceVec X 0 + chuImpedance a c R f).re
    rw [Complex.add_re, re_pureReactanceVec_apply, zero_add]
    exact re_chuImpedance_pos ha.ne' hc.ne' hf.ne' hR
  have hz_im : z.im < 0 := by
    change (pureReactanceVec X 0 + chuImpedance a c R f).im < 0
    rw [Complex.add_im, im_pureReactanceVec_apply]
    linarith [im_chuImpedance_neg ha hc hR hf]
  have hz_ne : z ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, Complex.zero_re] at hz_re)
  have hDet : (Matrix.diagonal z_IRS + Z_S).det = z := Matrix.det_fin_one _
  have hUnit : IsUnit (Matrix.diagonal z_IRS + Z_S).det := by
    rw [hDet]
    exact hz_ne.isUnit
  refine ⟨hUnit, ?_⟩
  intro hEq
  have hDiff :
      (matrixDSecIV I1 I1 I1 Z_S I1 z_IRS +
          I1 * matrixQ Z_S z_IRS * matrixE I1 I1 I1 Z_S I1 z_IRS) -
        signalPlusNoiseMatrix (channelMatrixABC I1 I1 I1 Z_S z_IRS) I1 =
      (matrixQ Z_S z_IRS)ᴴ - matrixQ Z_S z_IRS := by
    rw [signalPlusNoiseMatrix_eq_matrixD_add_mul, add_sub_add_right_eq_sub,
      matrixDSecIV_sub_matrixD]
    simp [I1]
  rw [hEq, sub_self] at hDiff
  have hEntry := congr_arg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) hDiff.symm
  simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
    sub_eq_zero] at hEntry
  have hQ00 : matrixQ Z_S z_IRS 0 0 = z⁻¹ := by
    rw [matrixQ_def]
    exact finOne_inv_zero_zero hUnit
  have hQ_im_zero : (matrixQ Z_S z_IRS 0 0).im = 0 := by
    have him := congr_arg Complex.im hEntry
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  rw [hQ00, Complex.inv_im] at hQ_im_zero
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
  have him_zero : (-z.im) = 0 := by
    nlinarith [div_mul_cancel₀ (-z.im) hns.ne']
  exact hz_im.ne (neg_eq_zero.mp him_zero)

/-- Circuit-realized counterexample for Section IV Eq. (15c): on a matched 1-element Chu CMS
MIMO circuit ($\bm{Z}_{\mathrm{G}} = \bm{Z}_{\mathrm{T}} = R_0\mathbf{I}_1$,
$\bm{Z}_{\mathrm{L}} = \bm{Z}_{\mathrm{R}} = R_0\mathbf{I}_1$,
$\bm{Z}_{\mathrm{RT}} = \bm{Z}_{\mathrm{RS}} = \bm{Z}_{\mathrm{ST}} = \mathbf{I}_1$,
$\bm{R}_{\mathrm{T}} = \frac{1}{N_{\mathrm{T}}}\mathbf{I}_1 = \mathbf{I}_1$,
$z_{\mathrm{IRS},0} = \mathrm{j}X_0$ with $X_0 \le 0$), substituting the true multiport circuit
matrices $\bm{A}, \bm{B}, \bm{C}$ into $\bm{D}_{\mathrm{SecIV}}$ fails to match
$\mathbf{I} + \bm{H}\bm{R}_{\mathrm{T}}\bm{H}^{\mathsf{H}}$. -/
theorem matrixDSecIV_add_ne_signalPlusNoiseMatrix_of_chuCircuit
    {a c R R₀ f : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 < R) (hR₀ : 0 < R₀) (hf : 0 < f)
    {X : Fin 1 → ℝ} (hX : X 0 ≤ 0) :
    let Z_S : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ chuImpedance a c R f
    let Z_G : Matrix (Fin 1) (Fin 1) ℂ := (R₀ : ℂ) • 1
    let Z_L : Matrix (Fin 1) (Fin 1) ℂ := (R₀ : ℂ) • 1
    let A := auxMatrixA Z_G Z_G Z_L Z_L (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let B := auxMatrixB Z_L Z_L (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let C := auxMatrixC Z_G Z_G (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let R_T := transmitCovariance (Fin 1)
    let z_IRS : Fin 1 → ℂ := pureReactanceVec X
    IsUnit (Matrix.diagonal z_IRS + Z_S).det ∧
      matrixDSecIV A B C Z_S R_T z_IRS +
          B * matrixQ Z_S z_IRS * matrixE A B C Z_S R_T z_IRS ≠
        signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T := by
  intro Z_S Z_G Z_L A B C R_T z_IRS
  let z : ℂ := (Matrix.diagonal z_IRS + Z_S) 0 0
  have hz_re : 0 < z.re := by
    change 0 < (pureReactanceVec X 0 + chuImpedance a c R f).re
    rw [Complex.add_re, re_pureReactanceVec_apply, zero_add]
    exact re_chuImpedance_pos ha.ne' hc.ne' hf.ne' hR
  have hz_im : z.im < 0 := by
    change (pureReactanceVec X 0 + chuImpedance a c R f).im < 0
    rw [Complex.add_im, im_pureReactanceVec_apply]
    linarith [im_chuImpedance_neg ha hc hR hf]
  have hz_ne : z ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, Complex.zero_re] at hz_re)
  have hUnit : IsUnit (Matrix.diagonal z_IRS + Z_S).det := by
    rw [Matrix.det_fin_one]
    exact hz_ne.isUnit
  refine ⟨hUnit, ?_⟩
  have hR₀c : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀.ne'
  have hB : B = (2 : ℂ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    auxMatrixB_of_matched_load hR₀c 1
  have hC : C = (2 * (R₀ : ℂ))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    auxMatrixC_of_matched_generator hR₀c 1
  have hA : A = (4 * (R₀ : ℂ))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    change auxMatrixA Z_G Z_G Z_L Z_L (1 : Matrix (Fin 1) (Fin 1) ℂ) = _
    rw [auxMatrixA_def]
    have hZLi : Z_L⁻¹ = (R₀ : ℂ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
      Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul, inv_mul_cancel₀ hR₀c, one_smul])
    have h1ZZ : (1 + Z_L * Z_L⁻¹)⁻¹ = (2 : ℂ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hZLi, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        mul_inv_cancel₀ hR₀c, one_smul]
      have h2 : (1 : Matrix (Fin 1) (Fin 1) ℂ) + 1 = (2 : ℂ) • 1 :=
        (two_smul ℂ (1 : Matrix (Fin 1) (Fin 1) ℂ)).symm
      rw [h2]
      exact Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul])
    have hGG : (Z_G + Z_G)⁻¹ = (2 * (R₀ : ℂ))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      have h2G : Z_G + Z_G = (2 * (R₀ : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        dsimp only [Z_G]
        rw [← add_smul, ← two_mul]
      rw [h2G]
      exact Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hR₀c), one_smul])
    rw [h1ZZ, hGG, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1
    ring
  have hRT : R_T = 1 := by
    simp [R_T, transmitCovariance_def]
  intro hEq
  have hDiff :
      (matrixDSecIV A B C Z_S R_T z_IRS +
          B * matrixQ Z_S z_IRS * matrixE A B C Z_S R_T z_IRS) -
        signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T =
      A * R_T * Cᴴ * ((matrixQ Z_S z_IRS)ᴴ - matrixQ Z_S z_IRS) * Bᴴ := by
    rw [signalPlusNoiseMatrix_eq_matrixD_add_mul, add_sub_add_right_eq_sub,
      matrixDSecIV_sub_matrixD]
  rw [hEq, sub_self, hA, hB, hC, hRT] at hDiff
  have hScale :
      ((4 * (R₀ : ℂ))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) * 1 *
          ((2 * (R₀ : ℂ))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
          ((matrixQ Z_S z_IRS)ᴴ - matrixQ Z_S z_IRS) *
          ((2 : ℂ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ =
        ((16 * (R₀ : ℂ) ^ 2)⁻¹) • ((matrixQ Z_S z_IRS)ᴴ - matrixQ Z_S z_IRS) := by
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, smul_smul]
    congr 1
    ring
  rw [hScale] at hDiff
  have hEntry := congr_arg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) hDiff.symm
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
    smul_eq_mul, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
    pow_eq_zero_iff, Ne, not_false_eq_true, hR₀c, or_self] at hEntry
  have hQ00 : matrixQ Z_S z_IRS 0 0 = z⁻¹ := by
    rw [matrixQ_def]
    exact finOne_inv_zero_zero hUnit
  have hQ_im_zero : (matrixQ Z_S z_IRS 0 0).im = 0 := by
    have him := congr_arg Complex.im (sub_eq_zero.mp hEntry)
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  rw [hQ00, Complex.inv_im] at hQ_im_zero
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
  have him_zero : (-z.im) = 0 := by
    nlinarith [div_mul_cancel₀ (-z.im) hns.ne']
  exact hz_im.ne (neg_eq_zero.mp him_zero)

/-- Concrete 1-element Chu CMS antenna counterexample demonstrating Erratum #2 (Appendix I Eq. (21),
line 436 vs. Section IV Eq. (14)): at $\bm{z}_{\mathrm{IRS}} = \mathbf{0}$, $\bm{A} = \mathbf{0}$,
$\bm{B} = \bm{C} = \mathbf{I}_1$,
$\bm{R}_{\mathrm{T}} = \mathrm{transmitCovariance}(\mathrm{Fin}\,1) = \mathbf{I}_1$, the stacked
Wirtinger derivative $\mathrm{diag}(\bm{Q}\bm{P})_0$ has strictly **negative** imaginary part
whereas the true conjugate gradient $(\mathrm{diag}(\bm{Q}\bm{P})^*)_0$ has strictly **positive**
imaginary part, so Appendix I line 436 is not equal to Eq. (14) or `TauCeti.conjWirtingerDeriv`. -/
theorem wirtingerDerivativeVec_ne_conjugateGradientVec_of_chuImpedance
    {a c R f : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 < R) (hf : 0 < f) :
    let Z_S : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ chuImpedance a c R f
    let A : Matrix (Fin 1) (Fin 1) ℂ := 0
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let C : Matrix (Fin 1) (Fin 1) ℂ := 1
    let R_T : Matrix (Fin 1) (Fin 1) ℂ := transmitCovariance (Fin 1)
    let z_IRS : Fin 1 → ℂ := 0
    IsUnit (Matrix.diagonal z_IRS + Z_S).det ∧
      (wirtingerDerivativeVec A B C Z_S R_T z_IRS 0).im < 0 ∧
      0 < (conjugateGradientVec A B C Z_S R_T z_IRS 0).im ∧
      wirtingerDerivativeVec A B C Z_S R_T z_IRS ≠
        conjugateGradientVec A B C Z_S R_T z_IRS ∧
      TauCeti.wirtingerDeriv
          (fun z : Fin 1 → ℂ ↦ (achievableRate A B C Z_S R_T z : ℂ)) z_IRS (basisVec 0) ≠
        TauCeti.conjWirtingerDeriv
          (fun z : Fin 1 → ℂ ↦ (achievableRate A B C Z_S R_T z : ℂ)) z_IRS (basisVec 0) := by
  intro Z_S A B C R_T z_IRS
  let z : ℂ := chuImpedance a c R f
  have hz_re : 0 < z.re := re_chuImpedance_pos ha.ne' hc.ne' hf.ne' hR
  have hz_im : z.im < 0 := im_chuImpedance_neg ha hc hR hf
  have hz_ne : z ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, Complex.zero_re] at hz_re)
  have hDet : (Matrix.diagonal z_IRS + Z_S).det = z := by
    rw [Matrix.det_fin_one]
    simp [z_IRS, Z_S, z]
  have hUnit : IsUnit (Matrix.diagonal z_IRS + Z_S).det := by
    rw [hDet]
    exact hz_ne.isUnit
  have hQ00 : matrixQ Z_S z_IRS 0 0 = z⁻¹ := by
    rw [matrixQ_def, finOne_inv_zero_zero hUnit]
    simp [z_IRS, Z_S, z]
  have hRT : R_T = 1 := by
    simp [R_T, transmitCovariance_def]
  have hR_psd : R_T.PosSemidef := posSemidef_transmitCovariance
  have hQ_mat : matrixQ Z_S z_IRS = Matrix.of fun _ _ ↦ z⁻¹ := by
    ext i j
    fin_cases i
    fin_cases j
    exact hQ00
  have hH_mat : channelMatrixABC A B C Z_S z_IRS = Matrix.of fun _ _ ↦ -z⁻¹ := by
    ext i j
    fin_cases i
    fin_cases j
    simp [channelMatrixABC_eq_sub_mul_matrixQ, A, B, C, hQ_mat]
  let m : ℝ := 1 + (Complex.normSq z)⁻¹
  have hm_pos : 0 < m := by
    have : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
    positivity
  have hM_mat :
      signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T =
        Matrix.of fun _ _ ↦ (m : ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [signalPlusNoiseMatrix_def, hRT, hH_mat, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fin.sum_univ_one]
    rw [Complex.star_def, map_neg, neg_mul, mul_neg, neg_neg, Complex.mul_conj,
      Complex.normSq_inv]
    simp [m]
  have hMinv_mat :
      (signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T)⁻¹ =
        Matrix.of fun _ _ ↦ ((m⁻¹ : ℝ) : ℂ) := by
    have hDetM : IsUnit (signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T).det :=
      (det_signalPlusNoiseMatrix_pos _ hR_psd).2.2.2
    have hInv00 :
        (signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T)⁻¹ 0 0 = ((m⁻¹ : ℝ) : ℂ) := by
      rw [finOne_inv_zero_zero hDetM, hM_mat]
      simp [Complex.ofReal_inv]
    ext i j
    fin_cases i
    fin_cases j
    exact hInv00
  have hE_mat : matrixE A B C Z_S R_T z_IRS = Matrix.of fun _ _ ↦ star (z⁻¹) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [matrixE_eq_neg_mul_channelMatrixABC_conjTranspose, C, hRT, hH_mat]
  have hP00 :
      irsMatrixP A B C Z_S R_T z_IRS 0 0 =
        -((Real.logb 2 (Real.exp 1) * m⁻¹ * (Complex.normSq z)⁻¹ : ℝ) : ℂ) := by
    rw [irsMatrixP_eq_signalPlusNoiseMatrix_inv, hE_mat, hMinv_mat, hQ_mat]
    simp only [B, Matrix.smul_apply, Matrix.mul_one, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_one, smul_eq_mul, neg_mul, Complex.star_def]
    have hNorm : z⁻¹ * starRingEnd ℂ (z⁻¹) = ((Complex.normSq z)⁻¹ : ℝ) := by
      rw [Complex.mul_conj, Complex.normSq_inv]
    calc -(↑(Real.logb 2 (Real.exp 1)) * (starRingEnd ℂ (z⁻¹) * (m⁻¹ : ℝ) * z⁻¹))
        = -(↑(Real.logb 2 (Real.exp 1)) * (m⁻¹ : ℝ) * (z⁻¹ * starRingEnd ℂ (z⁻¹))) := by ring
      _ = -((Real.logb 2 (Real.exp 1) * m⁻¹ * (Complex.normSq z)⁻¹ : ℝ) : ℂ) := by
            rw [hNorm]
            push_cast
            ring
  have hQP00 :
      wirtingerDerivativeVec A B C Z_S R_T z_IRS 0 =
        -((Real.logb 2 (Real.exp 1) * m⁻¹ * (Complex.normSq z)⁻¹ : ℝ) : ℂ) * z⁻¹ := by
    rw [wirtingerDerivativeVec_def, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single 0]
    · rw [hQ00, hP00, mul_comm z⁻¹]
    · intro b _ hb
      exact False.elim (hb (Subsingleton.elim b 0))
    · intro h0
      exact False.elim (h0 (Finset.mem_univ 0))
  have hLog2e_pos : 0 < Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp, one_div, inv_pos]
    exact Real.log_pos one_lt_two
  have hc_pos : 0 < Real.logb 2 (Real.exp 1) * m⁻¹ * (Complex.normSq z)⁻¹ := by
    have : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
    positivity
  have hIm_neg : (wirtingerDerivativeVec A B C Z_S R_T z_IRS 0).im < 0 := by
    rw [hQP00, neg_mul, Complex.neg_im, Complex.im_ofReal_mul, Complex.inv_im]
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
    have hpos :
        0 < Real.logb 2 (Real.exp 1) * m⁻¹ * (Complex.normSq z)⁻¹ * (-z.im / Complex.normSq z) :=
      mul_pos hc_pos (div_pos (neg_pos.mpr hz_im) hns)
    nlinarith
  have hConjIm_pos : 0 < (conjugateGradientVec A B C Z_S R_T z_IRS 0).im := by
    rw [conjugateGradientVec_apply, Complex.star_def, Complex.conj_im]
    exact neg_pos.mpr hIm_neg
  have hVecNe :
      wirtingerDerivativeVec A B C Z_S R_T z_IRS ≠
        conjugateGradientVec A B C Z_S R_T z_IRS := by
    intro hEq
    have h0 := congrFun hEq 0
    have him := congrArg Complex.im h0
    linarith
  refine ⟨hUnit, hIm_neg, hConjIm_pos, hVecNe, ?_⟩
  rw [wirtingerDeriv_achievableRate_basisVec A B C hUnit hR_psd 0,
    conjWirtingerDeriv_achievableRate_basisVec A B C hUnit hR_psd 0]
  intro hEq
  have him := congrArg Complex.im hEq
  linarith

/-! ### Passive Reciprocal IRS Resolvent Invertibility via `SiegelSpace` and `DiagDominant` -/

/-- Multiplying $\mathrm{diag}(\mathrm{j}\bm{X}) + \bm{Z}_{\mathrm{S}}$ by $\mathrm{j}$ embeds a
symmetric IRS impedance matrix with positive-definite real resistance matrix
$\Re\{\bm{Z}_{\mathrm{S}}\} \succ 0$ into `PaperLib`'s Siegel upper half-space
`Matrix.IsSiegelUpperHalf`. -/
theorem isSiegelUpperHalf_I_smul_diagonal_pureReactanceVec_add
    [DecidableEq ιS]
    {Z_S : Matrix ιS ιS ℂ} (hSymm : Z_S.IsSymm)
    (hPosDefRe : (Z_S.map Complex.re).PosDef) (X : ιS → ℝ) :
    (Complex.I • (Matrix.diagonal (pureReactanceVec X) + Z_S)).IsSiegelUpperHalf := by
  rw [Matrix.isSiegelUpperHalf_iff]
  refine ⟨((Matrix.isSymm_diagonal _).add hSymm).smul Complex.I, ?_⟩
  have hIm :
      (Complex.I • (Matrix.diagonal (pureReactanceVec X) + Z_S)).map Complex.im =
        Z_S.map Complex.re := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [pureReactanceVec_apply]
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hIm]
  exact hPosDefRe

/-- Any symmetric IRS impedance matrix $\bm{Z}_{\mathrm{S}}$ with strictly positive-definite
real resistance matrix $\Re\{\bm{Z}_{\mathrm{S}}\} \succ 0$ yields an invertible resolvent
$\mathrm{diag}(\mathrm{j}\bm{X}) + \bm{Z}_{\mathrm{S}}$ for every purely reactive load vector
$\bm{X}$, via `Matrix.IsSiegelUpperHalf.isUnit_det`. -/
theorem isUnit_det_diagonal_pureReactanceVec_add_of_symm_posDef_re
    [Fintype ιS] [DecidableEq ιS]
    {Z_S : Matrix ιS ιS ℂ} (hSymm : Z_S.IsSymm)
    (hPosDefRe : (Z_S.map Complex.re).PosDef) (X : ιS → ℝ) :
    IsUnit (Matrix.diagonal (pureReactanceVec X) + Z_S).det := by
  have hUnitI :=
    (isSiegelUpperHalf_I_smul_diagonal_pureReactanceVec_add hSymm hPosDefRe X).isUnit_det
  rw [Matrix.det_smul] at hUnitI
  exact (mul_ne_zero_iff.mp hUnitI.ne_zero).2.isUnit

/-- Strict row diagonal dominance of $\Re\{\bm{Z}_{\mathrm{S}}\}$ with non-negative self
resistances on a symmetric complex matrix $\bm{Z}_{\mathrm{S}}$ implies positive definiteness of
$\Re\{\bm{Z}_{\mathrm{S}}\}$ via `Matrix.IsHermitian.posDef_of_isStrictlyRowDiagDominant`. -/
theorem posDef_re_of_isSymm_strictRowDiagDom_re
    [Fintype ιS] [DecidableEq ιS]
    {Z_S : Matrix ιS ιS ℂ} (hSymm : Z_S.IsSymm)
    (hdiag : ∀ i, 0 ≤ (Z_S i i).re)
    (hdom : (Z_S.map Complex.re).IsStrictlyRowDiagDominant) :
    (Z_S.map Complex.re).PosDef :=
  (Matrix.isHermitian_iff_isSymm.mpr (hSymm.map Complex.re)).posDef_of_isStrictlyRowDiagDominant
    (fun i ↦ by simpa using hdiag i) hdom

/-- Any symmetric IRS impedance matrix whose real part has non-negative diagonal entries and is
strictly row diagonally dominant guarantees invertibility of
$\mathrm{diag}(\mathrm{j}\bm{X}) + \bm{Z}_{\mathrm{S}}$ for every purely reactive load vector
$\bm{X}$. -/
theorem isUnit_det_diagonal_pureReactanceVec_add_of_isSymm_strictRowDiagDom_re
    [Fintype ιS] [DecidableEq ιS]
    {Z_S : Matrix ιS ιS ℂ} (hSymm : Z_S.IsSymm)
    (hdiag : ∀ i, 0 ≤ (Z_S i i).re)
    (hdom : (Z_S.map Complex.re).IsStrictlyRowDiagDominant) (X : ιS → ℝ) :
    IsUnit (Matrix.diagonal (pureReactanceVec X) + Z_S).det :=
  isUnit_det_diagonal_pureReactanceVec_add_of_symm_posDef_re hSymm
    (posDef_re_of_isSymm_strictRowDiagDom_re hSymm hdiag hdom) X

/-- For any diagonal IRS impedance matrix $\mathrm{diag}(Z_{\mathrm{self}})$ whose elements have
strictly positive radiation resistance $\Re\{Z_{\mathrm{self},k}\} > 0$ (in particular Chu CMS
antennas), and for any purely reactive phase-shifter load vector $\bm{z}_{\mathrm{IRS}} =
\mathrm{j}\bm{X}$, the sum $\mathrm{diag}(\mathrm{j}\bm{X}) + \mathrm{diag}(Z_{\mathrm{self}})$ is
invertible. -/
theorem isUnit_det_diagonal_pureReactanceVec_add_diagonal [Fintype ιS] [DecidableEq ιS]
    {Z_self : ιS → ℂ} (hRe : ∀ k, 0 < (Z_self k).re) (X : ιS → ℝ) :
    IsUnit (Matrix.diagonal (pureReactanceVec X) + Matrix.diagonal Z_self).det := by
  rw [Matrix.diagonal_add, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro k _ hk
  have hReZero := congr_arg Complex.re hk
  simp only [Complex.add_re, re_pureReactanceVec_apply, zero_add, Complex.zero_re] at hReZero
  exact (hRe k).ne' hReZero

/-! ### Exact Real Reactance Derivative and Projected Gradient Ascent Update -/

theorem pureReactanceVec_update [DecidableEq ιS] (X : ιS → ℝ) (k : ιS) (x_k : ℝ) :
    pureReactanceVec (Function.update X k x_k) =
      Function.update (pureReactanceVec X) k (Complex.I * (x_k : ℂ)) := by
  ext l
  by_cases h : l = k
  · subst h
    simp only [pureReactanceVec_apply, Function.update_self]
  · simp only [pureReactanceVec_apply, Function.update_of_ne h]

private lemma hasDerivAt_I_mul_ofReal (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I x₀ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 x₀ :=
    Complex.ofRealCLM.hasDerivAt (x := x₀)
  simpa using h1.const_mul Complex.I

/-- Real reactance partial derivative of the IRS resolvent matrix
$\bm{Q}(\mathrm{j}\,\mathrm{update}(\bm{X}, k, x_k))$ with respect to $x_k$:
$\frac{\partial \bm{Q}(\mathrm{j}\bm{X})}{\partial X_k} =
-\mathrm{j}\bm{Q}\bm{e}_k\bm{e}_k^{\mathsf{T}}\bm{Q}$. -/
theorem hasDerivAt_matrixQ_pureReactanceVec_update [Fintype ιS] [DecidableEq ιS]
    {Z_S : Matrix ιS ιS ℂ} {X : ιS → ℝ}
    (hQ : IsUnit (Matrix.diagonal (pureReactanceVec X) + Z_S).det) (k i j : ιS) :
    HasDerivAt
      (fun x_k : ℝ ↦ matrixQ Z_S (pureReactanceVec (Function.update X k x_k)) i j)
      ((Complex.I • (-matrixQ Z_S (pureReactanceVec X) * basisMatrix k *
        matrixQ Z_S (pureReactanceVec X))) i j) (X k) := by
  have hEq :
      (fun x_k : ℝ ↦ matrixQ Z_S (pureReactanceVec (Function.update X k x_k)) i j) =
        (fun z_k : ℂ ↦ matrixQ Z_S (Function.update (pureReactanceVec X) k z_k) i j) ∘
          (fun x_k : ℝ ↦ Complex.I * (x_k : ℂ)) := by
    ext x_k
    simp [pureReactanceVec_update]
  rw [hEq]
  have h1 :
      HasDerivAt
        (fun z_k : ℂ ↦ matrixQ Z_S (Function.update (pureReactanceVec X) k z_k) i j)
        ((-matrixQ Z_S (pureReactanceVec X) * basisMatrix k *
          matrixQ Z_S (pureReactanceVec X)) i j)
        (Complex.I * (X k : ℂ)) := by
    simpa only [pureReactanceVec_apply] using hasDerivAt_matrixQ_update hQ k i j
  exact h1.scomp (X k) (hasDerivAt_I_mul_ofReal (X k))

/-- Exact real partial derivative of the achievable rate $C(\mathrm{j}\bm{X})$ with respect to the
$k$-th IRS reactance $X_k$:
$\frac{\partial C(\mathrm{j}\bm{X})}{\partial X_k} =
2 \Im\{(\mathrm{diag}(\bm{Q}(\mathrm{j}\bm{X})\bm{P}(\mathrm{j}\bm{X}))^*)_k\}$. -/
theorem hasDerivAt_achievableRate_pureReactanceVec
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {X : ιS → ℝ}
    (hQ : IsUnit (Matrix.diagonal (pureReactanceVec X) + Z_S).det)
    (hR : R_T.PosSemidef) (k : ιS) :
    HasDerivAt
      (fun x_k : ℝ ↦ achievableRate A B C Z_S R_T (pureReactanceVec (Function.update X k x_k)))
      (2 * (conjugateGradientVec A B C Z_S R_T (pureReactanceVec X) k).im) (X k) := by
  have hf :
      HasFDerivAt
        (fun z_k : ℂ ↦ achievableRate A B C Z_S R_T (Function.update (pureReactanceVec X) k z_k))
        (realLinearMulReCLM (wirtingerDerivativeVec A B C Z_S R_T (pureReactanceVec X) k))
        (Complex.I * (X k : ℂ)) := by
    simpa only [pureReactanceVec_apply] using hasFDerivAt_achievableRate_update A B C hQ hR k
  have hComp := hf.comp_hasDerivAt (X k) (hasDerivAt_I_mul_ofReal (X k))
  have hEq :
      ((fun z_k : ℂ ↦
          achievableRate A B C Z_S R_T (Function.update (pureReactanceVec X) k z_k)) ∘
        fun x_k : ℝ ↦ Complex.I * (x_k : ℂ)) =
      fun x_k : ℝ ↦ achievableRate A B C Z_S R_T (pureReactanceVec (Function.update X k x_k)) := by
    ext x_k
    simp [pureReactanceVec_update]
  rw [hEq] at hComp
  refine hComp.congr_deriv ?_
  rw [realLinearMulReCLM_apply, conjugateGradientVec_apply]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.star_def, Complex.conj_im]

/-- Value of the real derivative $\frac{\partial C(\mathrm{j}\bm{X})}{\partial X_k}$ at $X_k$. -/
theorem deriv_achievableRate_pureReactanceVec
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {X : ιS → ℝ}
    (hQ : IsUnit (Matrix.diagonal (pureReactanceVec X) + Z_S).det)
    (hR : R_T.PosSemidef) (k : ιS) :
    deriv
        (fun x_k : ℝ ↦ achievableRate A B C Z_S R_T (pureReactanceVec (Function.update X k x_k)))
        (X k) =
      2 * (conjugateGradientVec A B C Z_S R_T (pureReactanceVec X) k).im :=
  (hasDerivAt_achievableRate_pureReactanceVec A B C hQ hR k).deriv

/-- Projected gradient ascent update at time step $t$ for the purely imaginary IRS phase-shifter
loads (Section IV, Eq. (16)):
$\bm{z}_{\mathrm{IRS}}^{t+1} = \bm{z}_{\mathrm{IRS}}^t + \mathrm{j}\alpha
\Im\{\mathrm{diag}(\bm{Q}(\bm{z}_{\mathrm{IRS}}^t)\bm{P}(\bm{z}_{\mathrm{IRS}}^t))^*\}$. -/
noncomputable def gradientAscentStep
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (α : ℝ) (z_IRS : ιS → ℂ) : ιS → ℂ :=
  fun k ↦
    z_IRS k +
      Complex.I * (α : ℂ) * ((conjugateGradientVec A B C Z_S R_T z_IRS k).im : ℂ)

theorem gradientAscentStep_def
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (α : ℝ) (z_IRS : ιS → ℂ) :
    gradientAscentStep A B C Z_S R_T α z_IRS =
      fun k ↦
        z_IRS k +
          Complex.I * (α : ℂ) * ((conjugateGradientVec A B C Z_S R_T z_IRS k).im : ℂ) := by
  rfl

@[simp, grind =]
theorem gradientAscentStep_apply
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (α : ℝ) (z_IRS : ιS → ℂ) (k : ιS) :
    gradientAscentStep A B C Z_S R_T α z_IRS k =
      z_IRS k +
        Complex.I * (α : ℂ) * ((conjugateGradientVec A B C Z_S R_T z_IRS k).im : ℂ) := by
  rfl

/-- The projected gradient ascent update preserves purely reactive IRS loads
$\bm{z}_{\mathrm{IRS}} = \mathrm{j}\bm{X}$, updating each real reactance by
$X_k^{t+1} = X_k^t + \alpha \Im\{(\nabla_{\bm{z}_{\mathrm{IRS}}} C(\mathrm{j}\bm{X}^t))_k\}$. -/
theorem gradientAscentStep_pureReactanceVec
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_S : Matrix ιS ιS ℂ) (R_T : Matrix ιT ιT ℂ) (α : ℝ) (X : ιS → ℝ) :
    gradientAscentStep A B C Z_S R_T α (pureReactanceVec X) =
      pureReactanceVec
        (fun k ↦ X k + α * (conjugateGradientVec A B C Z_S R_T (pureReactanceVec X) k).im) := by
  ext k
  simp only [gradientAscentStep_apply, pureReactanceVec_apply]
  push_cast
  ring

/-- The projected gradient ascent step on purely reactive IRS loads $\bm{z}_{\mathrm{IRS}} =
\mathrm{j}\bm{X}$ is exact real gradient ascent on $C(\mathrm{j}\bm{X})$ with effective step size
$\alpha / 2$:
$X_k^{t+1} = X_k^t + \frac{\alpha}{2} \frac{\partial C(\mathrm{j}\bm{X})}{\partial X_k}$. -/
theorem gradientAscentStep_pureReactanceVec_eq_deriv
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} (α : ℝ) {X : ιS → ℝ}
    (hQ : IsUnit (Matrix.diagonal (pureReactanceVec X) + Z_S).det)
    (hR : R_T.PosSemidef) :
    gradientAscentStep A B C Z_S R_T α (pureReactanceVec X) =
      pureReactanceVec
        (fun k ↦
          X k +
            (α / 2) *
              deriv
                (fun x_k : ℝ ↦
                  achievableRate A B C Z_S R_T (pureReactanceVec (Function.update X k x_k)))
                (X k)) := by
  rw [gradientAscentStep_pureReactanceVec]
  congr 1
  ext k
  rw [deriv_achievableRate_pureReactanceVec A B C hQ hR k]
  ring

/-- Exact first-order step-size derivative of the achievable rate along the projected gradient
ascent direction (Section IV, Eq. (16)):
$\frac{\mathrm{d}}{\mathrm{d}\alpha}\Big|_{\alpha=0} C(\bm{z}_{\mathrm{IRS}} +
\mathrm{j}\alpha\Im\{\nabla_{\bm{z}^*}C\}) =
2\sum_k \Im\{(\nabla_{\bm{z}^*}C)_k\}^2 \ge 0$. -/
theorem hasDerivAt_achievableRate_gradientAscentStep_zero
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {X : ιS → ℝ}
    (hQ : IsUnit (Matrix.diagonal (pureReactanceVec X) + Z_S).det)
    (hR : R_T.PosSemidef) :
    HasDerivAt
      (fun α : ℝ ↦
        achievableRate A B C Z_S R_T (gradientAscentStep A B C Z_S R_T α (pureReactanceVec X)))
      (2 * ∑ k : ιS, (conjugateGradientVec A B C Z_S R_T (pureReactanceVec X) k).im ^ 2) 0 := by
  let z₀ : ιS → ℂ := pureReactanceVec X
  let dir : ιS → ℂ :=
    fun k ↦ Complex.I * ((conjugateGradientVec A B C Z_S R_T z₀ k).im : ℂ)
  have hLine : HasDerivAt (fun α : ℝ ↦ z₀ + α • dir) dir 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const dir).const_add z₀
  have hEq :
      ∀ α : ℝ, gradientAscentStep A B C Z_S R_T α z₀ = z₀ + α • dir := by
    intro α
    ext k
    simp only [gradientAscentStep_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, dir]
    ring
  have hComp :
      HasDerivAt
        (fun α : ℝ ↦ achievableRate A B C Z_S R_T (gradientAscentStep A B C Z_S R_T α z₀))
        (realLinearSumReCLM (wirtingerDerivativeVec A B C Z_S R_T z₀) dir) 0 := by
    simp_rw [hEq]
    have hF :
        HasFDerivAt (fun z : ιS → ℂ ↦ achievableRate A B C Z_S R_T z)
          (realLinearSumReCLM (wirtingerDerivativeVec A B C Z_S R_T z₀))
          (z₀ + (0 : ℝ) • dir) := by
      simpa only [zero_smul, add_zero] using hasFDerivAt_achievableRate A B C hQ hR
    exact hF.comp_hasDerivAt 0 hLine
  refine hComp.congr_deriv ?_
  rw [realLinearSumReCLM_apply, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hw :
      wirtingerDerivativeVec A B C Z_S R_T z₀ k =
        star (conjugateGradientVec A B C Z_S R_T z₀ k) := by
    rw [conjugateGradientVec_apply, star_star]
  rw [hw]
  dsimp [dir]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  dsimp only [z₀]
  ring

/-- **Strict ascent for Section IV Eq. (16)**: wherever the projected gradient
$\Im\{\nabla_{\bm{z}^*}C(\mathrm{j}\bm{X})\}$ is non-zero, sufficiently small positive step
sizes $\alpha \in (0, \alpha_0)$ strictly increase the achievable rate. -/
theorem exists_pos_achievableRate_lt_gradientAscentStep
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    {Z_S : Matrix ιS ιS ℂ} {R_T : Matrix ιT ιT ℂ} {X : ιS → ℝ}
    (hQ : IsUnit (Matrix.diagonal (pureReactanceVec X) + Z_S).det)
    (hR : R_T.PosSemidef)
    (hGrad : ∃ k : ιS, (conjugateGradientVec A B C Z_S R_T (pureReactanceVec X) k).im ≠ 0) :
    ∃ α₀ > 0, ∀ α ∈ Set.Ioo 0 α₀,
      achievableRate A B C Z_S R_T (pureReactanceVec X) <
        achievableRate A B C Z_S R_T (gradientAscentStep A B C Z_S R_T α (pureReactanceVec X)) := by
  obtain ⟨k₀, hk₀⟩ := hGrad
  let rateAt : ℝ → ℝ :=
    fun α ↦ achievableRate A B C Z_S R_T (gradientAscentStep A B C Z_S R_T α (pureReactanceVec X))
  let d : ℝ := 2 * ∑ k : ιS, (conjugateGradientVec A B C Z_S R_T (pureReactanceVec X) k).im ^ 2
  have hd_pos : 0 < d := by
    have hsq : 0 < (conjugateGradientVec A B C Z_S R_T (pureReactanceVec X) k₀).im ^ 2 :=
      sq_pos_of_ne_zero hk₀
    have hle :=
      Finset.single_le_sum
        (fun k _ ↦ sq_nonneg (conjugateGradientVec A B C Z_S R_T (pureReactanceVec X) k).im)
        (Finset.mem_univ k₀)
    dsimp [d]
    linarith
  have hDeriv := hasDerivAt_achievableRate_gradientAscentStep_zero A B C hQ hR
  have hEv :
      ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < α⁻¹ * (rateAt (0 + α) - rateAt 0) :=
    hDeriv.tendsto_slope_zero_right.eventually (lt_mem_nhds hd_pos)
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hEv
  rcases hEv with ⟨α₀, hα₀, hSub⟩
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  have hMem : α ∈ Metric.ball (0 : ℝ) α₀ ∩ Set.Ioi 0 :=
    ⟨mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs, abs_of_pos hα.1]; exact hα.2), hα.1⟩
  have hSlopePos : 0 < α⁻¹ * (rateAt (0 + α) - rateAt 0) := hSub hMem
  have hDiffPos : 0 < rateAt (0 + α) - rateAt 0 := by
    simpa [mul_inv_cancel_left₀ hα.1.ne'] using mul_pos hα.1 hSlopePos
  have h0 : rateAt 0 = achievableRate A B C Z_S R_T (pureReactanceVec X) := by
    dsimp [rateAt]
    congr 1
    ext k
    simp [gradientAscentStep_apply]
  have hαEq : rateAt (0 + α) = rateAt α := by rw [zero_add]
  linarith

/-! ### Section V: Three Mutual Coupling Evaluation Scenarios and Chu CMS System Non-Vacuity -/

/-- Scenario 1 achievable rate (Section V): full mutual coupling IRS impedance matrix
$\bm{Z}_{\mathrm{S}} = \mathrm{irsImpedanceMatrix}(Z_{\mathrm{self}}, k_0, \mathrm{dist},
\mathrm{angle})$ evaluated at phase-shifter loads $\bm{z}_{\mathrm{IRS,MC}}$. -/
noncomputable def scenario1Rate
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_self : ιS → ℂ) (k₀ : ℝ) (dist angle : ιS → ιS → ℝ)
    (R_T : Matrix ιT ιT ℂ) (z_IRS_MC : ιS → ℂ) : ℝ :=
  achievableRate A B C (irsImpedanceMatrix Z_self k₀ dist angle) R_T z_IRS_MC

theorem scenario1Rate_def
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_self : ιS → ℂ) (k₀ : ℝ) (dist angle : ιS → ιS → ℝ)
    (R_T : Matrix ιT ιT ℂ) (z_IRS_MC : ιS → ℂ) :
    scenario1Rate A B C Z_self k₀ dist angle R_T z_IRS_MC =
      achievableRate A B C (irsImpedanceMatrix Z_self k₀ dist angle) R_T z_IRS_MC := by
  rfl

/-- Scenario 2 achievable rate (Section V): decoupled diagonal IRS impedance model
$\mathrm{diag}(\bm{Z}_{\mathrm{S}}) = \mathrm{diag}(Z_{\mathrm{self}})$ evaluated at
phase-shifter loads $\bm{z}_{\mathrm{IRS,dec}}$. -/
noncomputable def scenario2Rate
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_self : ιS → ℂ) (k₀ : ℝ) (dist angle : ιS → ιS → ℝ)
    (R_T : Matrix ιT ιT ℂ) (z_IRS_dec : ιS → ℂ) : ℝ :=
  achievableRate A B C (diagMatrix (irsImpedanceMatrix Z_self k₀ dist angle)) R_T z_IRS_dec

theorem scenario2Rate_def
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_self : ιS → ℂ) (k₀ : ℝ) (dist angle : ιS → ιS → ℝ)
    (R_T : Matrix ιT ιT ℂ) (z_IRS_dec : ιS → ℂ) :
    scenario2Rate A B C Z_self k₀ dist angle R_T z_IRS_dec =
      achievableRate A B C (diagMatrix (irsImpedanceMatrix Z_self k₀ dist angle)) R_T
        z_IRS_dec := by
  rfl

theorem scenario2Rate_eq_diagonal
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_self : ιS → ℂ) (k₀ : ℝ) (dist angle : ιS → ιS → ℝ)
    (R_T : Matrix ιT ιT ℂ) (z_IRS_dec : ιS → ℂ) :
    scenario2Rate A B C Z_self k₀ dist angle R_T z_IRS_dec =
      achievableRate A B C (Matrix.diagonal Z_self) R_T z_IRS_dec := by
  rw [scenario2Rate_def, diagMatrix_irsImpedanceMatrix]

/-- Scenario 3 achievable rate (Section V): mismatched evaluation of the phase-shifter loads
$\bm{z}_{\mathrm{IRS,dec}}$ (obtained under the decoupled model
$\mathrm{diag}(\bm{Z}_{\mathrm{S}})$) on the true mutual-coupling IRS impedance matrix
$\bm{Z}_{\mathrm{S}}$. -/
noncomputable def scenario3MismatchedRate
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_self : ιS → ℂ) (k₀ : ℝ) (dist angle : ιS → ιS → ℝ)
    (R_T : Matrix ιT ιT ℂ) (z_IRS_dec : ιS → ℂ) : ℝ :=
  achievableRate A B C (irsImpedanceMatrix Z_self k₀ dist angle) R_T z_IRS_dec

theorem scenario3MismatchedRate_def
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_self : ιS → ℂ) (k₀ : ℝ) (dist angle : ιS → ιS → ℝ)
    (R_T : Matrix ιT ιT ℂ) (z_IRS_dec : ιS → ℂ) :
    scenario3MismatchedRate A B C Z_self k₀ dist angle R_T z_IRS_dec =
      achievableRate A B C (irsImpedanceMatrix Z_self k₀ dist angle) R_T z_IRS_dec := by
  rfl

/-- Comparing one step of gradient ascent under Scenario 1 (optimized using the full mutual
coupling matrix $\bm{Z}_{\mathrm{S}}$) versus Scenario 3 (optimized using the decoupled diagonal
matrix $\mathrm{diag}(\bm{Z}_{\mathrm{S}})$ and evaluated on $\bm{Z}_{\mathrm{S}}$): when mutual
coupling vanishes ($\bm{Z}_{\mathrm{S}}$ is diagonal), all three scenarios produce identical
updated loads and achievable rates. -/
theorem scenarios_agree_of_isDiag
    [Fintype ιT] [Fintype ιS] [DecidableEq ιS] [Fintype ιR] [DecidableEq ιR]
    (A : Matrix ιR ιT ℂ) (B : Matrix ιR ιS ℂ) (C : Matrix ιS ιT ℂ)
    (Z_self : ιS → ℂ) (k₀ : ℝ) (dist angle : ιS → ιS → ℝ)
    (R_T : Matrix ιT ιT ℂ) (α : ℝ) (z_IRS : ιS → ℂ)
    (hDiag : (irsImpedanceMatrix Z_self k₀ dist angle).IsDiag) :
    let Z_S := irsImpedanceMatrix Z_self k₀ dist angle
    let z_MC := gradientAscentStep A B C Z_S R_T α z_IRS
    let z_dec := gradientAscentStep A B C (diagMatrix Z_S) R_T α z_IRS
    z_dec = z_MC ∧
      scenario2Rate A B C Z_self k₀ dist angle R_T z_dec =
        scenario1Rate A B C Z_self k₀ dist angle R_T z_MC ∧
      scenario3MismatchedRate A B C Z_self k₀ dist angle R_T z_dec =
        scenario1Rate A B C Z_self k₀ dist angle R_T z_MC := by
  intro Z_S z_MC z_dec
  have hDiagEq : diagMatrix Z_S = Z_S := by
    rw [diagMatrix_def]
    exact hDiag.diagonal_diag
  have hz : z_dec = z_MC := by
    simp only [z_dec, z_MC, hDiagEq]
  refine ⟨hz, ?_, ?_⟩
  · simp only [scenario2Rate_def, scenario1Rate_def, Z_S, hDiagEq, hz]
  · simp only [scenario3MismatchedRate_def, scenario1Rate_def, hz]

/-- Nonvanishing of the broadside mutual coupling impedance between identical antennas with
positive radiation resistance whenever $k_0 > 0$ and $d > 0$. -/
theorem chuMutualCoupling_broadside_ne_zero
    {Z : ℂ} (hZ : 0 < Z.re) {k₀ d : ℝ} (hk₀ : 0 < k₀) (hd : 0 < d) :
    chuMutualCoupling Z Z k₀ d (Real.pi / 2) (Real.pi / 2) ≠ 0 := by
  rw [chuMutualCoupling_broadside]
  have hSqrt : Real.sqrt (Z.re * Z.re) = Z.re := Real.sqrt_mul_self hZ.le
  rw [hSqrt]
  have hPre : (-3 / 2 * (Z.re : ℂ)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hZ.ne')
  refine mul_ne_zero (mul_ne_zero hPre ?_) (Complex.exp_ne_zero _)
  let x : ℝ := k₀ * d
  have hx : 0 < x := mul_pos hk₀ hd
  let w : ℂ := Complex.I * (k₀ : ℂ) * (d : ℂ)
  have hw_eq : w = Complex.I * (x : ℂ) := by
    simp only [w, x, Complex.ofReal_mul, mul_assoc]
  have hw_ne : w ≠ 0 := by
    rw [hw_eq]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')
  intro hZero
  rw [dipoleTransverseFactor_def] at hZero
  have hSum : 1 / w + 1 / w ^ 2 + 1 / w ^ 3 = 0 := hZero
  have hPoly : w ^ 2 + w + 1 = 0 := by
    have hMul := congrArg (· * w ^ 3) hSum
    rw [zero_mul] at hMul
    have hSimp : (1 / w + 1 / w ^ 2 + 1 / w ^ 3) * w ^ 3 = w ^ 2 + w + 1 := by
      field_simp [hw_ne]
    rwa [hSimp] at hMul
  have hIm := congrArg Complex.im hPoly
  have hw2 : w ^ 2 = -((x ^ 2 : ℝ) : ℂ) := by
    rw [hw_eq, mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [hw2, hw_eq] at hIm
  simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.one_im, neg_zero, zero_mul, one_mul, add_zero,
    zero_add, Complex.zero_im] at hIm
  exact hx.ne' hIm

/-- Strict real-part dominance of the broadside mutual coupling impedance at Section V's
quarter-lambda / fifth-lambda spacing ($k_0 d \in (6/5, 63/50)$, covering $k_0 \delta = 2\pi / 5$):
$|\Re\{\mathcal{MC}(d, \pi/2, \pi/2)\}| < \Re\{Z\}$. -/
theorem abs_re_chuMutualCoupling_broadside_lt_re
    {Z : ℂ} (hZ : 0 < Z.re) {k₀ d : ℝ} (hLow : 6 / 5 < k₀ * d) (hHigh : k₀ * d < 63 / 50) :
    |(chuMutualCoupling Z Z k₀ d (Real.pi / 2) (Real.pi / 2)).re| < Z.re := by
  let x : ℝ := k₀ * d
  have hx_pos : 0 < x := by linarith
  have hx_lt_pi_div_two : x < Real.pi / 2 := by
    linarith [Real.pi_gt_three]
  have hSin_nn : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith [Real.pi_pos])
  have hSin_le : Real.sin x ≤ 1 := Real.sin_le_one x
  have hCos_nn : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx_lt_pi_div_two.le⟩
  have hCos_le_sub : Real.cos x ≤ Real.pi / 2 - x := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le (by linarith)
  have hCos_lt : Real.cos x < 3 / 8 := by
    linarith [Real.pi_lt_d2]
  rw [chuMutualCoupling_broadside, Real.sqrt_mul_self hZ.le]
  have hExp : Complex.exp (-Complex.I * (k₀ : ℂ) * (d : ℂ)) =
      (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
    have hArg : -Complex.I * (k₀ : ℂ) * (d : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by
      simp only [x, Complex.ofReal_neg, Complex.ofReal_mul]
      ring
    rw [hArg, Complex.exp_ofReal_mul_I]
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hDip : dipoleTransverseFactor k₀ d =
      (-(1 / x ^ 2 : ℝ) : ℂ) + (((1 / x ^ 3 - 1 / x : ℝ) : ℂ) * Complex.I) := by
    rw [dipoleTransverseFactor_def]
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hw : Complex.I * (k₀ : ℂ) * (d : ℂ) = Complex.I * (x : ℂ) := by
      simp [x, mul_assoc]
    have ht1 : 1 / (Complex.I * (x : ℂ)) = -Complex.I / (x : ℂ) := by
      rw [div_eq_div_iff (mul_ne_zero Complex.I_ne_zero hxc) hxc]
      linear_combination (x : ℂ) * Complex.I_sq
    have ht2 : 1 / (Complex.I * (x : ℂ)) ^ 2 = -1 / (x : ℂ) ^ 2 := by
      rw [mul_pow, Complex.I_sq]
      ring
    have ht3 : 1 / (Complex.I * (x : ℂ)) ^ 3 = Complex.I / (x : ℂ) ^ 3 := by
      have hI3 : (Complex.I * (x : ℂ)) ^ 3 = -Complex.I * (x : ℂ) ^ 3 := by
        rw [mul_pow, pow_succ, Complex.I_sq]
        ring
      rw [hI3, div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (pow_ne_zero 3 hxc))
        (pow_ne_zero 3 hxc)]
      linear_combination ((x : ℂ) ^ 3) * Complex.I_sq
    rw [hw, ht1, ht2, ht3]
    push_cast
    ring
  rw [hExp, hDip]
  have hReEq :
      ((-3 / 2 * (Z.re : ℂ)) *
          ((-(1 / x ^ 2 : ℝ) : ℂ) + (((1 / x ^ 3 - 1 / x : ℝ) : ℂ) * Complex.I)) *
          ((Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I)).re =
        (3 / 2) * Z.re * (Real.cos x / x ^ 2 + (1 / x - 1 / x ^ 3) * Real.sin x) := by
    have hPre1 : (-3 / 2 * (Z.re : ℂ)) = ((-3 / 2 * Z.re : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hPre1]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hReEq]
  let t : ℝ := Real.cos x / x ^ 2 + (1 / x - 1 / x ^ 3) * Real.sin x
  have hDiff_pos : 0 < 1 / x - 1 / x ^ 3 := by
    rw [sub_pos, one_div_lt_one_div (pow_pos hx_pos 3) hx_pos]
    nlinarith
  have ht_nn : 0 ≤ t :=
    add_nonneg (div_nonneg hCos_nn (sq_nonneg x)) (mul_nonneg hDiff_pos.le hSin_nn)
  have ht_le : t ≤ (3 / 8) * (1 / x ^ 2) + (1 / x - 1 / x ^ 3) := by
    have h1 : Real.cos x / x ^ 2 ≤ (3 / 8) * (1 / x ^ 2) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hCos_lt.le (sq_nonneg x)
    have h2 : (1 / x - 1 / x ^ 3) * Real.sin x ≤ (1 / x - 1 / x ^ 3) * 1 :=
      mul_le_mul_of_nonneg_left hSin_le hDiff_pos.le
    dsimp [t]
    linarith
  have hx1 : 1 / x < 5 / 6 := by
    rw [one_div, inv_lt_comm₀ hx_pos (by norm_num)]
    linarith
  have hx2 : 1 / x ^ 2 < 25 / 36 := by
    rw [one_div, inv_lt_comm₀ (sq_pos_of_pos hx_pos) (by norm_num)]
    nlinarith
  have hx3 : (50 / 63 : ℝ) ^ 3 < 1 / x ^ 3 := by
    rw [one_div, lt_inv_comm₀ (by positivity) (pow_pos hx_pos 3)]
    have h3 : x ^ 3 < (63 / 50 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hHigh hx_pos.le (by norm_num)
    linarith [show ((50 / 63 : ℝ) ^ 3)⁻¹ = (63 / 50 : ℝ) ^ 3 by norm_num]
  have hnum : (3 / 8 : ℝ) * (25 / 36) + (5 / 6 - (50 / 63 : ℝ) ^ 3) < 2 / 3 := by norm_num
  have ht_lt : t < 2 / 3 := by linarith
  have hProd_nn : 0 ≤ (3 / 2) * Z.re * t := by positivity
  rw [abs_of_nonneg hProd_nn]
  nlinarith

/-- Joint intended-domain non-vacuity verification on a concrete coupled multi-element
($N_{\mathrm{T}} = N_{\mathrm{R}} = 2$, $2 \times 1$ planar IRS grid) Chu CMS antenna
IRS-assisted MIMO communication system with Section V's physical parameters
($c = 3 \times 10^8\,\mathrm{m/s}$, $f = 3 \times 10^{10}\,\mathrm{Hz}$, $R_0 = 50\,\Omega$,
$a_{\mathrm{S}} = \frac{c}{10 f}$, $\delta = 2 a_{\mathrm{S}}$, blocked direct link
$\bm{Z}_{\mathrm{RT}} = \mathbf{0}$, and matched generator/load impedances):
exhibits genuine off-diagonal mutual coupling ($\neg \bm{Z}_{\mathrm{S}}.\mathrm{IsDiag}$),
strict row diagonal dominance of $\Re\{\bm{Z}_{\mathrm{S}}\}$, Siegel upper half-space membership
of $\mathrm{j}(\mathrm{diag}(\mathrm{j}\bm{X}) + \bm{Z}_{\mathrm{S}})$, coupled AND decoupled
resolvent invertibility, exact reactance `HasDerivAt` for **both** coupled `scenario1Rate` and
decoupled `scenario2Rate`, and exact first-order Section IV Eq. (16) gradient ascent for
`scenario1Rate`. -/
theorem chuSystem_nonvacuity
    (Z_RS : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ)
    (Z_ST : Matrix (Fin 2 × Fin 1) (Fin 2) ℂ)
    (X : Fin 2 × Fin 1 → ℝ) :
    let c : ℝ := 3e8
    let f : ℝ := 3e10
    let R₀ : ℝ := 50
    let wavelength : ℝ := c / f
    let a_S : ℝ := wavelength / 10
    let δ : ℝ := 2 * a_S
    let k₀ : ℝ := wavenumberOfWavelength wavelength
    let Z_self : Fin 2 × Fin 1 → ℂ := fun _ ↦ chuImpedance a_S c R₀ f
    let dist := irsGridDist δ
    let angle := irsGridParallelAngle (N₁ := 2) (N₂ := 1)
    let Z_S : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
      irsImpedanceMatrix Z_self k₀ dist angle
    let Z_S_dec : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ := diagMatrix Z_S
    let Z_G : Matrix (Fin 2) (Fin 2) ℂ := (R₀ : ℂ) • 1
    let Z_L : Matrix (Fin 2) (Fin 2) ℂ := (R₀ : ℂ) • 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := auxMatrixA Z_G Z_G Z_L Z_L 0
    let B : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ := auxMatrixB Z_L Z_L Z_RS
    let C : Matrix (Fin 2 × Fin 1) (Fin 2) ℂ := auxMatrixC Z_G Z_G Z_ST
    let R_T : Matrix (Fin 2) (Fin 2) ℂ := transmitCovariance (Fin 2)
    let z_IRS : Fin 2 × Fin 1 → ℂ := pureReactanceVec X
    0 < (chuImpedance a_S c R₀ f).re ∧
      (chuImpedance a_S c R₀ f).im < 0 ∧
      Z_S.IsSymm ∧
      ¬ Z_S.IsDiag ∧
      (Z_S.map Complex.re).IsStrictlyRowDiagDominant ∧
      (Z_S.map Complex.re).PosDef ∧
      (Complex.I • (Matrix.diagonal z_IRS + Z_S)).IsSiegelUpperHalf ∧
      IsUnit (Matrix.diagonal z_IRS + Z_S).det ∧
      IsUnit (Matrix.diagonal z_IRS + Z_S_dec).det ∧
      (matrixQ Z_S z_IRS).IsSymm ∧
      R_T.PosDef ∧
      A = 0 ∧
      matrixDSecIV A B C Z_S R_T z_IRS = matrixD A B C Z_S R_T z_IRS ∧
      0 ≤ scenario1Rate A B C Z_self k₀ dist angle R_T z_IRS ∧
      0 ≤ scenario2Rate A B C Z_self k₀ dist angle R_T z_IRS ∧
      (∀ k : Fin 2 × Fin 1,
        HasDerivAt
          (fun x_k : ℝ ↦
            scenario1Rate A B C Z_self k₀ dist angle R_T
              (pureReactanceVec (Function.update X k x_k)))
          (2 * (conjugateGradientVec A B C Z_S R_T z_IRS k).im) (X k)) ∧
      (∀ k : Fin 2 × Fin 1,
        HasDerivAt
          (fun x_k : ℝ ↦
            scenario2Rate A B C Z_self k₀ dist angle R_T
              (pureReactanceVec (Function.update X k x_k)))
          (2 * (conjugateGradientVec A B C Z_S_dec R_T z_IRS k).im) (X k)) ∧
      HasDerivAt
        (fun α : ℝ ↦
          scenario1Rate A B C Z_self k₀ dist angle R_T
            (gradientAscentStep A B C Z_S R_T α z_IRS))
        (2 * ∑ k : Fin 2 × Fin 1, (conjugateGradientVec A B C Z_S R_T z_IRS k).im ^ 2) 0 := by
  intro c f R₀ wavelength a_S δ k₀ Z_self dist angle Z_S Z_S_dec Z_G Z_L A B C R_T z_IRS
  have hc : 0 < c := by norm_num [c]
  have hf : 0 < f := by norm_num [f]
  have hR₀ : 0 < R₀ := by norm_num [R₀]
  have hlam : 0 < wavelength := by norm_num [wavelength, c, f]
  have ha : 0 < a_S := by norm_num [a_S, wavelength, c, f]
  have hδ : 0 < δ := by linarith
  have hk₀_eq : k₀ = 2 * Real.pi / wavelength := by
    rw [show k₀ = wavenumberOfWavelength wavelength from rfl, wavenumberOfWavelength_def]
  have hk₀ : 0 < k₀ := by
    rw [hk₀_eq]
    exact div_pos (mul_pos two_pos Real.pi_pos) hlam
  have hChuRe : 0 < (chuImpedance a_S c R₀ f).re :=
    re_chuImpedance_pos ha.ne' hc.ne' hf.ne' hR₀
  have hChuIm : (chuImpedance a_S c R₀ f).im < 0 :=
    im_chuImpedance_neg ha hc hR₀ hf
  have hDist01 : dist (0, 0) (1, 0) = δ := by
    simp [dist, irsGridDist_def]
  have hDist10 : dist (1, 0) (0, 0) = δ := by
    simp [dist, irsGridDist_def]
  have hAng01 : angle (0, 0) (1, 0) = Real.pi / 2 :=
    irsGridParallelAngle_broadside (by decide) rfl
  have hAng10 : angle (1, 0) (0, 0) = Real.pi / 2 :=
    irsGridParallelAngle_broadside (by decide) rfl
  have hkδ : k₀ * δ = 2 * Real.pi / 5 := by
    rw [hk₀_eq]
    dsimp [δ, a_S, wavelength]
    field_simp [hc.ne', hf.ne']
    ring
  have hLow : 6 / 5 < k₀ * δ := by
    rw [hkδ]
    linarith [Real.pi_gt_three]
  have hHigh : k₀ * δ < 63 / 50 := by
    rw [hkδ]
    linarith [Real.pi_lt_d2]
  have hMC_lt :
      |(chuMutualCoupling (chuImpedance a_S c R₀ f) (chuImpedance a_S c R₀ f)
        k₀ δ (Real.pi / 2) (Real.pi / 2)).re| < (chuImpedance a_S c R₀ f).re :=
    abs_re_chuMutualCoupling_broadside_lt_re hChuRe hLow hHigh
  have hMC_ne :
      chuMutualCoupling (chuImpedance a_S c R₀ f) (chuImpedance a_S c R₀ f)
        k₀ δ (Real.pi / 2) (Real.pi / 2) ≠ 0 :=
    chuMutualCoupling_broadside_ne_zero hChuRe hk₀ hδ
  have hSymmZS : Z_S.IsSymm :=
    isSymm_irsGridImpedanceMatrix Z_self k₀ δ angle
  have h01_eq :
      Z_S (0, 0) (1, 0) =
        chuMutualCoupling (chuImpedance a_S c R₀ f) (chuImpedance a_S c R₀ f)
          k₀ δ (Real.pi / 2) (Real.pi / 2) := by
    dsimp [Z_S]
    rw [irsImpedanceMatrix_apply_ne Z_self k₀ dist angle
      (by decide : ((0, 0) : Fin 2 × Fin 1) ≠ (1, 0)), hDist01, hAng01, hAng10]
  have h10_eq :
      Z_S (1, 0) (0, 0) =
        chuMutualCoupling (chuImpedance a_S c R₀ f) (chuImpedance a_S c R₀ f)
          k₀ δ (Real.pi / 2) (Real.pi / 2) := by
    dsimp [Z_S]
    rw [irsImpedanceMatrix_apply_ne Z_self k₀ dist angle
      (by decide : ((1, 0) : Fin 2 × Fin 1) ≠ (0, 0)), hDist10, hAng10, hAng01]
  have hNotDiag : ¬ Z_S.IsDiag := by
    intro hDiag
    have h01 : Z_S (0, 0) (1, 0) = 0 := hDiag (by decide)
    rw [h01_eq] at h01
    exact hMC_ne h01
  have hDom : (Z_S.map Complex.re).IsStrictlyRowDiagDominant := by
    intro p
    rw [Matrix.offDiagRowSum_def]
    have hp : p = (0, 0) ∨ p = (1, 0) := by
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
    rcases hp with rfl | rfl
    · have hErase : (Finset.univ.erase ((0, 0) : Fin 2 × Fin 1)) = {(1, 0)} := by decide
      rw [hErase, Finset.sum_singleton]
      simpa [Matrix.map_apply, Z_S, Z_self, irsImpedanceMatrix_apply_same, h01_eq,
        Real.norm_eq_abs, abs_of_pos hChuRe] using hMC_lt
    · have hErase : (Finset.univ.erase ((1, 0) : Fin 2 × Fin 1)) = {(0, 0)} := by decide
      rw [hErase, Finset.sum_singleton]
      simpa [Matrix.map_apply, Z_S, Z_self, irsImpedanceMatrix_apply_same, h10_eq,
        Real.norm_eq_abs, abs_of_pos hChuRe] using hMC_lt
  have hDiagNonneg : ∀ i, 0 ≤ (Z_S i i).re := by
    intro i
    simpa [Z_S, Z_self] using hChuRe.le
  have hPosDefRe : (Z_S.map Complex.re).PosDef :=
    posDef_re_of_isSymm_strictRowDiagDom_re hSymmZS hDiagNonneg hDom
  have hSiegel : (Complex.I • (Matrix.diagonal z_IRS + Z_S)).IsSiegelUpperHalf :=
    isSiegelUpperHalf_I_smul_diagonal_pureReactanceVec_add hSymmZS hPosDefRe X
  have hUnitCoupled : IsUnit (Matrix.diagonal z_IRS + Z_S).det :=
    isUnit_det_diagonal_pureReactanceVec_add_of_symm_posDef_re hSymmZS hPosDefRe X
  have hUnitDec : IsUnit (Matrix.diagonal z_IRS + Z_S_dec).det := by
    change IsUnit (Matrix.diagonal (pureReactanceVec X) + diagMatrix Z_S).det
    rw [show Z_S = irsImpedanceMatrix Z_self k₀ dist angle from rfl,
      diagMatrix_irsImpedanceMatrix]
    exact isUnit_det_diagonal_pureReactanceVec_add_diagonal (fun _ ↦ hChuRe) X
  have hSymmQ : (matrixQ Z_S z_IRS).IsSymm := isSymm_matrixQ hSymmZS z_IRS
  have hPosDefRT : R_T.PosDef := posDef_transmitCovariance
  have hPosSemidefRT : R_T.PosSemidef := posSemidef_transmitCovariance
  have hA : A = 0 := auxMatrixA_of_no_direct_link Z_G Z_G Z_L Z_L
  have hDEq : matrixDSecIV A B C Z_S R_T z_IRS = matrixD A B C Z_S R_T z_IRS := by
    rw [hA, matrixDSecIV_eq_matrixD_of_auxMatrixA_zero]
  refine ⟨hChuRe, hChuIm, hSymmZS, hNotDiag, hDom, hPosDefRe, hSiegel, hUnitCoupled,
    hUnitDec, hSymmQ, hPosDefRT, hA, hDEq,
    achievableRate_nonneg A B C Z_S hPosSemidefRT z_IRS,
    achievableRate_nonneg A B C Z_S_dec hPosSemidefRT z_IRS,
    fun k ↦ hasDerivAt_achievableRate_pureReactanceVec A B C hUnitCoupled hPosSemidefRT k,
    fun k ↦ hasDerivAt_achievableRate_pureReactanceVec A B C hUnitDec hPosSemidefRT k, ?_⟩
  exact hasDerivAt_achievableRate_gradientAscentStep_zero A B C hUnitCoupled hPosSemidefRT

/-- **Concrete strict ascent witness on Section V's coupled $2 \times 1$ Chu CMS IRS grid**:
at symmetric mode coupling ($\bm{Z}_{\mathrm{RS}} = \bm{e}_0\mathbf{1}^{\mathsf{T}}$,
$\bm{Z}_{\mathrm{ST}} = \mathbf{1}\bm{e}_0^{\mathsf{T}}$) and uniform reactance
$X_k = 1 - \Im\{Z_{\mathrm{Chu}}(f) + \mathcal{MC}(\delta, \pi/2, \pi/2)\}$, the projected
gradient is non-zero and every sufficiently small positive step size $\alpha \in (0, \alpha_0)$
strictly increases Scenario 1's achievable rate under full mutual coupling. -/
theorem exists_strictAscent_chuSystem :
    let c : ℝ := 3e8
    let f : ℝ := 3e10
    let R₀ : ℝ := 50
    let wavelength : ℝ := c / f
    let a_S : ℝ := wavelength / 10
    let δ : ℝ := 2 * a_S
    let k₀ : ℝ := wavenumberOfWavelength wavelength
    let Z_self : Fin 2 × Fin 1 → ℂ := fun _ ↦ chuImpedance a_S c R₀ f
    let dist := irsGridDist δ
    let angle := irsGridParallelAngle (N₁ := 2) (N₂ := 1)
    let Z_S := irsImpedanceMatrix Z_self k₀ dist angle
    let Z_G : Matrix (Fin 2) (Fin 2) ℂ := (R₀ : ℂ) • 1
    let Z_L : Matrix (Fin 2) (Fin 2) ℂ := (R₀ : ℂ) • 1
    let A := auxMatrixA Z_G Z_G Z_L Z_L 0
    let Z_RS : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let Z_ST : Matrix (Fin 2 × Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let B := auxMatrixB Z_L Z_L Z_RS
    let C := auxMatrixC Z_G Z_G Z_ST
    let R_T := transmitCovariance (Fin 2)
    let w₀ : ℂ :=
      chuMutualCoupling (chuImpedance a_S c R₀ f) (chuImpedance a_S c R₀ f)
        k₀ δ (Real.pi / 2) (Real.pi / 2)
    let X : Fin 2 × Fin 1 → ℝ := fun _ ↦ 1 - (chuImpedance a_S c R₀ f + w₀).im
    ∃ α₀ > 0, ∀ α ∈ Set.Ioo 0 α₀,
      scenario1Rate A B C Z_self k₀ dist angle R_T (pureReactanceVec X) <
        scenario1Rate A B C Z_self k₀ dist angle R_T
          (gradientAscentStep A B C Z_S R_T α (pureReactanceVec X)) := by
  intro c f R₀ wavelength a_S δ k₀ Z_self dist angle Z_S Z_G Z_L A Z_RS Z_ST B C R_T w₀ X
  have hc : 0 < c := by norm_num [c]
  have hf : 0 < f := by norm_num [f]
  have hR₀ : 0 < R₀ := by norm_num [R₀]
  have ha : 0 < a_S := by norm_num [a_S, wavelength, c, f]
  have hChuRe : 0 < (chuImpedance a_S c R₀ f).re :=
    re_chuImpedance_pos ha.ne' hc.ne' hf.ne' hR₀
  have hDist01 : dist (0, 0) (1, 0) = δ := by simp [dist, irsGridDist_def]
  have hDist10 : dist (1, 0) (0, 0) = δ := by simp [dist, irsGridDist_def]
  have hAng01 : angle (0, 0) (1, 0) = Real.pi / 2 :=
    irsGridParallelAngle_broadside (by decide) rfl
  have hAng10 : angle (1, 0) (0, 0) = Real.pi / 2 :=
    irsGridParallelAngle_broadside (by decide) rfl
  have hk₀_eq : k₀ = 2 * Real.pi / wavelength := by
    rw [show k₀ = wavenumberOfWavelength wavelength from rfl, wavenumberOfWavelength_def]
  have hkδ : k₀ * δ = 2 * Real.pi / 5 := by
    rw [hk₀_eq]
    dsimp [δ, a_S, wavelength]
    field_simp [hc.ne', hf.ne']
    ring
  have hLow : 6 / 5 < k₀ * δ := by
    rw [hkδ]
    linarith [Real.pi_gt_three]
  have hHigh : k₀ * δ < 63 / 50 := by
    rw [hkδ]
    linarith [Real.pi_lt_d2]
  have hMC_lt : |w₀.re| < (chuImpedance a_S c R₀ f).re :=
    abs_re_chuMutualCoupling_broadside_lt_re hChuRe hLow hHigh
  have hSys := chuSystem_nonvacuity Z_RS Z_ST X
  rcases hSys with ⟨_, _, _, _, _, _, _, hUnitCoupled, _, hSymmQ, _, hA, _⟩
  have hUnitCoupled' : IsUnit (Matrix.diagonal (pureReactanceVec X) + Z_S).det := hUnitCoupled
  have hSymmQ' : (matrixQ Z_S (pureReactanceVec X)).IsSymm := hSymmQ
  have hA' : A = 0 := hA
  have hPosSemidefRT : R_T.PosSemidef := posSemidef_transmitCovariance
  let z₀ : ℂ := chuImpedance a_S c R₀ f
  let μ : ℂ := Complex.I * (X (0, 0) : ℂ) + z₀ + w₀
  have hμ_re : 0 < μ.re := by
    have h1 : μ.re = z₀.re + w₀.re := by
      simp [μ, Complex.add_re, Complex.I_re, Complex.I_im]
    linarith [neg_lt_of_abs_lt hMC_lt]
  have hμ_im : μ.im = 1 := by
    simp [μ, X]
    dsimp [z₀]
    ring
  have hμ_ne : μ ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, Complex.zero_re] at hμ_re)
  let ones : Fin 2 × Fin 1 → ℂ := fun _ ↦ 1
  let z_IRS : Fin 2 × Fin 1 → ℂ := pureReactanceVec X
  have h01_ne : ((0, 0) : Fin 2 × Fin 1) ≠ (1, 0) := by decide
  have h10_ne : ((1, 0) : Fin 2 × Fin 1) ≠ (0, 0) := by decide
  have hMulOnes : (Matrix.diagonal z_IRS + Z_S) *ᵥ ones = μ • ones := by
    ext ⟨i, j⟩
    fin_cases j
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Pi.smul_apply, smul_eq_mul, ones,
        mul_one, Z_S, Z_self, z_IRS]
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta, Fin.isValue]
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ h01_ne,
        irsImpedanceMatrix_apply_same, irsImpedanceMatrix_apply_ne Z_self k₀ dist angle h01_ne,
        hDist01, hAng01, hAng10, pureReactanceVec_apply]
      dsimp [Z_self, X, μ, z₀, w₀]
      ring
    · simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Pi.smul_apply, smul_eq_mul, ones,
        mul_one, Z_S, Z_self, z_IRS]
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
      rw [Matrix.diagonal_apply_ne _ h10_ne, Matrix.diagonal_apply_eq,
        irsImpedanceMatrix_apply_ne Z_self k₀ dist angle h10_ne, irsImpedanceMatrix_apply_same,
        hDist10, hAng10, hAng01, pureReactanceVec_apply]
      dsimp [Z_self, X, μ, z₀, w₀]
      ring
  have hQ_ones : matrixQ Z_S z_IRS *ᵥ ones = μ⁻¹ • ones := by
    have hLeft := congrArg (matrixQ Z_S z_IRS *ᵥ ·) hMulOnes
    rw [Matrix.mulVec_mulVec, matrixQ_mul hUnitCoupled', Matrix.one_mulVec,
      Matrix.mulVec_smul] at hLeft
    have hRight := congrArg (μ⁻¹ • ·) hLeft.symm
    rwa [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul] at hRight
  have hSumQ : (∑ p : Fin 2 × Fin 1, ∑ q : Fin 2 × Fin 1, matrixQ Z_S z_IRS p q) = 2 * μ⁻¹ := by
    have h1 : ∀ p, (∑ q : Fin 2 × Fin 1, matrixQ Z_S z_IRS p q) = (matrixQ Z_S z_IRS *ᵥ ones) p :=
      fun p ↦ by simp [Matrix.mulVec, dotProduct, ones]
    simp_rw [h1, hQ_ones, Pi.smul_apply, smul_eq_mul, ones, mul_one, Fintype.sum_prod_type]
    norm_num
  have hQ_row_sum : ∀ q : Fin 2 × Fin 1, (∑ p : Fin 2 × Fin 1, matrixQ Z_S z_IRS p q) = μ⁻¹ := by
    intro q
    have hSymmEq :
        (∑ p : Fin 2 × Fin 1, matrixQ Z_S z_IRS p q) = (matrixQ Z_S z_IRS *ᵥ ones) q := by
      simp only [Matrix.mulVec, dotProduct, ones, mul_one]
      dsimp only [z_IRS]
      exact Finset.sum_congr rfl fun p _ ↦ hSymmQ'.apply q p
    rw [hSymmEq, hQ_ones]
    simp [ones]
  have hQ_col_sum : ∀ p : Fin 2 × Fin 1, (∑ q : Fin 2 × Fin 1, matrixQ Z_S z_IRS p q) = μ⁻¹ := by
    intro p
    have hEq : (∑ q : Fin 2 × Fin 1, matrixQ Z_S z_IRS p q) = (matrixQ Z_S z_IRS *ᵥ ones) p := by
      simp [Matrix.mulVec, dotProduct, ones]
    rw [hEq, hQ_ones]
    simp [ones]
  have hR₀c : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀.ne'
  have hB : B = (2 : ℂ)⁻¹ • Z_RS := auxMatrixB_of_matched_load hR₀c Z_RS
  have hC : C = (2 * (R₀ : ℂ))⁻¹ • Z_ST := auxMatrixC_of_matched_generator hR₀c Z_ST
  have hH :
      channelMatrixABC A B C Z_S z_IRS =
        Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then -((2 * (R₀ : ℂ))⁻¹ * μ⁻¹) else 0 := by
    rw [channelMatrixABC_eq_sub_mul_matrixQ, hA', zero_sub, hB, hC]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Z_RS, Z_ST,
        Matrix.of_apply, smul_eq_mul, and_self, ↓reduceIte, mul_one]
      have hFactor :
          (∑ l : Fin 2 × Fin 1,
              (∑ k : Fin 2 × Fin 1, (2 : ℂ)⁻¹ * matrixQ Z_S z_IRS k l) * (2 * (R₀ : ℂ))⁻¹) =
            (2 : ℂ)⁻¹ * (2 * (R₀ : ℂ))⁻¹ *
              (∑ k : Fin 2 × Fin 1, ∑ l : Fin 2 × Fin 1, matrixQ Z_S z_IRS k l) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        ring
      rw [hFactor, hSumQ]
      ring
    · simp [Matrix.mul_apply, Z_ST]
    · simp [Matrix.mul_apply, Z_RS]
    · simp [Matrix.mul_apply, Z_ST]
  have hRT_eq : R_T = (2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [R_T, transmitCovariance_def]
  let cₘ : ℝ := (2 : ℝ)⁻¹ * (2 * R₀)⁻¹ ^ 2 * Complex.normSq (μ⁻¹)
  have hcₘ_nn : 0 ≤ cₘ := by
    have : 0 ≤ Complex.normSq (μ⁻¹) := Complex.normSq_nonneg _
    dsimp only [cₘ]
    positivity
  have h1c_ne : (1 + (cₘ : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 1 + cₘ ≠ 0)
  have hM :
      signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then ((1 + cₘ : ℝ) : ℂ) else 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · simp only [signalPlusNoiseMatrix_def, hH, hRT_eq, Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.diagonal_apply_eq, ↓reduceIte, Fin.sum_univ_two, zero_ne_one,
        one_ne_zero, and_false, and_true, mul_zero, add_zero, smul_eq_mul, mul_one, star_zero,
        Complex.ofReal_add, Complex.ofReal_one]
      have hNorm :
          -((2 * (R₀ : ℂ))⁻¹ * μ⁻¹) * (2 : ℂ)⁻¹ * star (-((2 * (R₀ : ℂ))⁻¹ * μ⁻¹)) =
            (cₘ : ℂ) := by
        have hμconj := Complex.mul_conj (μ⁻¹)
        have h2Rconj : starRingEnd ℂ ((2 * (R₀ : ℂ))⁻¹) = (2 * (R₀ : ℂ))⁻¹ := by
          simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
        rw [Complex.star_def, map_neg, map_mul, h2Rconj]
        calc -((2 * (R₀ : ℂ))⁻¹ * μ⁻¹) * (2 : ℂ)⁻¹ *
              (-((2 * (R₀ : ℂ))⁻¹ * starRingEnd ℂ (μ⁻¹)))
            = (2 : ℂ)⁻¹ * ((2 * (R₀ : ℂ))⁻¹) ^ 2 * (μ⁻¹ * starRingEnd ℂ (μ⁻¹)) := by ring
          _ = (cₘ : ℂ) := by
              rw [hμconj]
              dsimp only [cₘ]
              push_cast
              ring
      rw [hNorm]
    · simp [signalPlusNoiseMatrix_def, hH, hRT_eq, Matrix.mul_apply]
    · simp [signalPlusNoiseMatrix_def, hH, hRT_eq, Matrix.mul_apply]
    · simp [signalPlusNoiseMatrix_def, hH, hRT_eq, Matrix.mul_apply]
  have hMinv :
      (signalPlusNoiseMatrix (channelMatrixABC A B C Z_S z_IRS) R_T)⁻¹ =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (((1 + cₘ)⁻¹ : ℝ) : ℂ) else 1) := by
    rw [hM]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ofReal_inv, inv_mul_cancel₀ h1c_ne]
  have hE :
      matrixE A B C Z_S R_T z_IRS =
        Matrix.of fun (_ : Fin 2 × Fin 1) (j : Fin 2) ↦
          if j = 0 then (8 * (R₀ : ℂ) ^ 2)⁻¹ * star (μ⁻¹) else 0 := by
    rw [matrixE_eq_neg_mul_channelMatrixABC_conjTranspose, hH, hC, hRT_eq]
    ext p j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Z_ST, ↓reduceIte, Fin.sum_univ_two,
        Fin.isValue, zero_ne_one, one_ne_zero, mul_zero, zero_mul, smul_eq_mul, mul_one,
        and_true, and_false, neg_mul, Complex.star_def, map_zero]
      rw [map_neg, map_mul, map_inv₀ (starRingEnd ℂ) (2 * (R₀ : ℂ)), map_mul, map_ofNat,
        Complex.conj_ofReal]
      ring
    · simp [Matrix.mul_apply, Z_ST]
  have hP_ent :
      ∀ p q : Fin 2 × Fin 1,
        irsMatrixP A B C Z_S R_T z_IRS p q =
          (-((Real.logb 2 (Real.exp 1) * (16 * R₀ ^ 2 * (1 + cₘ))⁻¹ : ℝ) : ℂ) * star (μ⁻¹)) *
            (∑ r : Fin 2 × Fin 1, matrixQ Z_S z_IRS r q) := by
    intro p q
    rw [irsMatrixP_eq_signalPlusNoiseMatrix_inv, hE, hMinv, hB]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      smul_eq_mul, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero,
      zero_mul, add_zero, Z_RS]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    push_cast
    field_simp [hR₀c, h1c_ne]
    ring
  have hQP00 :
      wirtingerDerivativeVec A B C Z_S R_T z_IRS (0, 0) =
        -((Real.logb 2 (Real.exp 1) * (16 * R₀ ^ 2 * (1 + cₘ))⁻¹ *
            Complex.normSq (μ⁻¹) : ℝ) : ℂ) * μ⁻¹ := by
    rw [wirtingerDerivativeVec_def, Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [hP_ent _ (0, 0), hQ_row_sum (0, 0), ← Finset.sum_mul, hQ_col_sum (0, 0)]
    have hNorm : star (μ⁻¹) * μ⁻¹ = ((Complex.normSq (μ⁻¹) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    calc μ⁻¹ *
          (-((Real.logb 2 (Real.exp 1) * (16 * R₀ ^ 2 * (1 + cₘ))⁻¹ : ℝ) : ℂ) *
            star (μ⁻¹) * μ⁻¹)
        = -((Real.logb 2 (Real.exp 1) * (16 * R₀ ^ 2 * (1 + cₘ))⁻¹ : ℝ) : ℂ) *
            (star (μ⁻¹) * μ⁻¹) * μ⁻¹ := by ring
      _ = -((Real.logb 2 (Real.exp 1) * (16 * R₀ ^ 2 * (1 + cₘ))⁻¹ *
            Complex.normSq (μ⁻¹) : ℝ) : ℂ) * μ⁻¹ := by
            rw [hNorm]
            push_cast
            ring
  have hLog2e_pos : 0 < Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp, one_div, inv_pos]
    exact Real.log_pos one_lt_two
  have hμinv_im_neg : (μ⁻¹).im < 0 := by
    rw [Complex.inv_im, hμ_im]
    exact div_neg_of_neg_of_pos (by norm_num) (Complex.normSq_pos.mpr hμ_ne)
  have hGradNe :
      (conjugateGradientVec A B C Z_S R_T (pureReactanceVec X) (0, 0)).im ≠ 0 := by
    rw [conjugateGradientVec_apply, Complex.star_def, Complex.conj_im]
    change -(wirtingerDerivativeVec A B C Z_S R_T z_IRS (0, 0)).im ≠ 0
    rw [hQP00, neg_mul, Complex.neg_im, neg_neg, Complex.im_ofReal_mul]
    have hc_pos :
        0 < Real.logb 2 (Real.exp 1) * (16 * R₀ ^ 2 * (1 + cₘ))⁻¹ * Complex.normSq (μ⁻¹) := by
      have hns : 0 < Complex.normSq (μ⁻¹) := Complex.normSq_pos.mpr (inv_ne_zero hμ_ne)
      positivity
    exact (mul_neg_of_pos_of_neg hc_pos hμinv_im_neg).ne
  exact exists_pos_achievableRate_lt_gradientAscentStep A B C hUnitCoupled' hPosSemidefRT
    ⟨(0, 0), hGradNe⟩

end Papers.arxiv_2302_11130
