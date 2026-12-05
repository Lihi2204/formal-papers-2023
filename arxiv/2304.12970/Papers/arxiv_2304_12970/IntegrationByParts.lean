module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "On plurisubharmonic Gaussian
   correlation of Barthe and Cordero-Erausquin", arXiv:2304.12970,
   https://arxiv.org/abs/2304.12970v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12970.ComplexGaussianBase
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Complex Ornstein–Uhlenbeck Operators and Second-Order Integration by Parts

This module formalizes the complex Ornstein–Uhlenbeck differential operators $\mathbb{L}$, $L$,
$\overline{L}$ and angular derivative on `Fin n → ℂ`, their commutativity and circular-symmetry
collapses, and the first- and second-order complex Gaussian integration-by-parts formulas (Lemma 2.1
and Remark 2.2 of `arXiv:2304.12970v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_12970.complexL`, `Papers.arxiv_2304_12970.conjComplexL`,
  `Papers.arxiv_2304_12970.complexOU`, `Papers.arxiv_2304_12970.angularOp`:
  complex generators $L, \overline{L}$, real Ornstein–Uhlenbeck operator $\mathbb{L}$, and angular
  generator $\sum_j (y_j \partial_{x_j} - x_j \partial_{y_j})$.
- `Papers.arxiv_2304_12970.complexL_eq_sum_exp_wirtingerCoord`: exponential-conjugation form
  $L f = \sum_j e^{|w|^2} \partial_{w_j}(e^{-|w|^2} \partial_{\overline{w_j}} f)$.
- `Papers.arxiv_2304_12970.wirtingerCoord_complexL_comm`: commutativity
  $\partial_{z_j} L f = L \partial_{z_j} f$.
- `Papers.arxiv_2304_12970.complexL_eq_complexOU_add`,
  `Papers.arxiv_2304_12970.conjComplexL_eq_complexOU_sub`,
  `Papers.arxiv_2304_12970.complexL_eq_complexOU_of_isCircularSymmetric`,
  `Papers.arxiv_2304_12970.complexL_sq_eq_conjComplexL_complexL_of_isCircularSymmetric`,
  `Papers.arxiv_2304_12970.complexL_sq_eq_complexOU_sq_of_isCircularSymmetric`:
  angular decompositions and collapse of $L, \overline{L}, L^2$ onto $\mathbb{L}, \mathbb{L}^2$
  for circular-symmetric functions.
- `Papers.arxiv_2304_12970.integral_complexL_mul_eq_neg`,
  `Papers.arxiv_2304_12970.integral_complexL_mul_eq_mul_conjComplexL`,
  `Papers.arxiv_2304_12970.integral_complexL_sq_mul_of_isCircularSymmetric`,
  `Papers.arxiv_2304_12970.integral_complexL_sq_mul_eq_integral_trace_complexHessian`:
  first-order and second-order complex Gaussian integration by parts.
- `Papers.arxiv_2304_12970.integral_neg_complexL_mul_conj`,
  `Papers.arxiv_2304_12970.re_integral_neg_complexL_mul_conj_nonneg`:
  coercivity $\int (-L f) \overline{f}\,d\gamma = \int |\partial_{\overline{z}} f|^2\,d\gamma
  \ge 0$.

## Source correspondence

In `Hua-ComplexGaussCorr.ltx` (`arXiv:2304.12970v1`):
- Section 2, Lemma 2.1 (`\label{l:2ibp}`, lines 367–396) and Remark 2.2 (lines 397–400).

## Formalization Notes

None.
-/

@[expose] public section

open Complex ComplexConjugate MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ComplexOrder ContDiff ENNReal InnerProductSpace Laplacian Matrix NNReal

namespace Papers.arxiv_2304_12970

/-! ### 1. Complex Ornstein–Uhlenbeck Operators $\mathbb{L}$, $L$, $\overline{L}$, and Angular
Generator -/

section Operators

variable {n : ℕ}

/-- The complex differential operator
$L f(z) = \sum_{j=1}^n (\partial^2_{z_j \overline{z_j}} f(z) -
\overline{z_j} \partial_{\overline{z_j}} f(z))$. -/
noncomputable def complexL (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, (mixedWirtinger f j j z - star (z j) * conjWirtingerCoord f j z)

/-- The conjugate complex differential operator
$\overline{L} f(z) = \sum_{j=1}^n (\partial^2_{z_j \overline{z_j}} f(z) -
z_j \partial_{z_j} f(z))$. -/
noncomputable def conjComplexL (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, (mixedWirtinger f j j z - z j * wirtingerCoord f j z)

/-- The Ornstein–Uhlenbeck operator $\mathbb{L}$ on $\mathbb{C}^n \simeq \mathbb{R}^{2n}$:
$\mathbb{L} f(w) = \frac{1}{4} \Delta_{\mathbb{R}^{2n}} f(w) - \frac{1}{2} D f(w)(w)$. -/
noncomputable def complexOU (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  (4 : ℂ)⁻¹ * Δ (f ∘ (complexToRealEuclidean (Fin n)).symm) (complexToRealEuclidean (Fin n) z) -
    (2 : ℂ)⁻¹ * fderiv ℝ f z z

/-- The angular generator $\sum_{j=1}^n (y_j \partial_{x_j} f(z) - x_j \partial_{y_j} f(z))$. -/
noncomputable def angularOp (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, (((z j).im : ℂ) * realPartCoord f j z - ((z j).re : ℂ) * imagPartCoord f j z)

theorem complexL_def (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    complexL f z =
      ∑ j : Fin n, (mixedWirtinger f j j z - star (z j) * conjWirtingerCoord f j z) := rfl

theorem conjComplexL_def (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    conjComplexL f z =
      ∑ j : Fin n, (mixedWirtinger f j j z - z j * wirtingerCoord f j z) := rfl

theorem complexOU_def (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    complexOU f z =
      (4 : ℂ)⁻¹ *
          Δ (f ∘ (complexToRealEuclidean (Fin n)).symm) (complexToRealEuclidean (Fin n) z) -
        (2 : ℂ)⁻¹ * fderiv ℝ f z z := rfl

theorem angularOp_def (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    angularOp f z =
      ∑ j : Fin n, (((z j).im : ℂ) * realPartCoord f j z - ((z j).re : ℂ) * imagPartCoord f j z) :=
  rfl

theorem HasCkPolyGrowth.complexL {m : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : HasCkPolyGrowth (m + 2) f) : HasCkPolyGrowth m (complexL f) :=
  HasCkPolyGrowth.sum Finset.univ fun j _ ↦
    (hf.mixedWirtinger j j).sub
      ((hasCkPolyGrowth_conj_coord m j).mul ((hf.conjWirtingerCoord j).of_le (Nat.le_succ m)))

theorem HasCkPolyGrowth.conjComplexL {m : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : HasCkPolyGrowth (m + 2) f) : HasCkPolyGrowth m (conjComplexL f) :=
  HasCkPolyGrowth.sum Finset.univ fun j _ ↦
    (hf.mixedWirtinger j j).sub
      ((hasCkPolyGrowth_coord m j).mul ((hf.wirtingerCoord j).of_le (Nat.le_succ m)))

theorem star_complexL {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f z) :
    star (complexL f z) = conjComplexL (fun w ↦ star (f w)) z := by
  rw [complexL_def, conjComplexL_def, Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change star (mixedWirtinger f j j z - star (z j) * conjWirtingerCoord f j z) =
    mixedWirtinger (fun w ↦ star (f w)) j j z - z j * wirtingerCoord (fun w ↦ star (f w)) j z
  rw [star_sub, star_mul', star_star, mixedWirtinger_conj hf j j, wirtingerCoord_conj]

/-- Exponential-conjugation identity for $L$:
$L f(z) = \sum_{j=1}^n e^{|z|^2} \partial_{z_j}(e^{-|z|^2} \partial_{\overline{z_j}} f)(z)$ for
$C^2$ functions $f$. -/
theorem complexL_eq_sum_exp_wirtingerCoord {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    complexL f z =
      ∑ j : Fin n, Complex.exp (∑ k : Fin n, (‖z k‖ ^ 2 : ℂ)) *
        wirtingerCoord
          (fun w ↦ Complex.exp (-∑ k : Fin n, (‖w k‖ ^ 2 : ℂ)) * conjWirtingerCoord f j w) j z := by
  rw [complexL_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let q : (Fin n → ℂ) → ℂ := fun w ↦ -∑ k : Fin n, w k * star (w k)
  have hq_eq (w : Fin n → ℂ) : (-∑ k : Fin n, (‖w k‖ ^ 2 : ℂ)) = q w := by
    simp only [q, neg_inj]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.star_def, mul_comm, Complex.conj_mul']
  have hproj_diff (k : Fin n) : Differentiable ℝ (fun w : Fin n → ℂ ↦ w k) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) k).differentiable
  have hterm_diff (k : Fin n) : Differentiable ℝ (fun w : Fin n → ℂ ↦ w k * star (w k)) :=
    (hproj_diff k).mul (Complex.conjCLE.differentiable.comp (hproj_diff k))
  have hq_diff : Differentiable ℝ q :=
    Differentiable.neg (Differentiable.fun_sum fun k _ ↦ hterm_diff k)
  have hexp_diff : DifferentiableAt ℝ (fun w ↦ Complex.exp (q w)) z := (hq_diff z).cexp
  have hcw_diff : DifferentiableAt ℝ (conjWirtingerCoord f j) z :=
    (contDiffAt_conjWirtingerCoord (m := 1) hf j).differentiableAt one_ne_zero
  have hq_wirt : wirtingerCoord q j z = -star (z j) := by
    have hneg : wirtingerCoord q j z =
        -wirtingerCoord (fun w : Fin n → ℂ ↦ ∑ k ∈ Finset.univ, w k * star (w k)) j z := by
      have h0 : (fun w : Fin n → ℂ ↦ (0 : ℂ)) -
          (fun w : Fin n → ℂ ↦ ∑ k ∈ Finset.univ, w k * star (w k)) = q := by
        ext w; simp [q]
      have hsum_diff : DifferentiableAt ℝ
          (fun w : Fin n → ℂ ↦ ∑ k ∈ Finset.univ, w k * star (w k)) z :=
        DifferentiableAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm_diff k z
      have hsub := wirtingerCoord_sub (differentiableAt_const (0 : ℂ) (x := z)) hsum_diff j
      have hw0 : wirtingerCoord (fun _ : Fin n → ℂ ↦ (0 : ℂ)) j z = 0 := by
        simp [wirtingerCoord_def]
      rw [← h0]; change wirtingerCoord (fun w ↦ 0 - ∑ k ∈ Finset.univ, w k * star (w k)) j z = _
      rw [hsub, hw0, zero_sub]
    rw [hneg, wirtingerCoord_sum Finset.univ (fun k _ ↦ hterm_diff k z) j]
    have hterm (k : Fin n) :
        wirtingerCoord (fun w : Fin n → ℂ ↦ w k * star (w k)) j z =
          if k = j then star (z j) else 0 := by
      have hconj_diff : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ star (w k)) z :=
        (Complex.conjCLE.differentiable.comp (hproj_diff k)) z
      rw [wirtingerCoord_mul (hproj_diff k z) hconj_diff j,
        wirtingerCoord_conj_coord, mul_zero, zero_add, wirtingerCoord_coord]
      split_ifs with hkj <;> simp [hkj]
    simp_rw [hterm]
    simp
  have hexp_wirt : wirtingerCoord (fun w ↦ Complex.exp (q w)) j z =
      Complex.exp (q z) * (-star (z j)) := by
    have h1 : HasDerivAt Complex.exp (Complex.exp (q z)) (q z) := Complex.hasDerivAt_exp (q z)
    have hfderiv : HasFDerivAt (fun w ↦ Complex.exp (q w))
        ((ContinuousLinearMap.mulLeftRight ℝ ℂ (Complex.exp (q z)) 1).comp (fderiv ℝ q z)) z := by
      have h1' : HasFDerivAt Complex.exp
          (ContinuousLinearMap.mulLeftRight ℝ ℂ (Complex.exp (q z)) 1) (q z) :=
        (h1.hasFDerivAt.restrictScalars ℝ).congr_fderiv
          (by ext v; simp [ContinuousLinearMap.mulLeftRight_apply, mul_comm])
      exact h1'.comp z (hq_diff z).hasFDerivAt
    rw [wirtingerCoord_def, TauCeti.wirtingerDeriv_apply, hfderiv.fderiv, ← hq_wirt,
      wirtingerCoord_def, TauCeti.wirtingerDeriv_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, mul_one,
      smul_eq_mul]
    ring
  rw [show (fun w ↦ Complex.exp (-∑ k : Fin n, (‖w k‖ ^ 2 : ℂ)) * conjWirtingerCoord f j w) =
      fun w ↦ Complex.exp (q w) * conjWirtingerCoord f j w from
      funext fun w ↦ by rw [hq_eq w],
    wirtingerCoord_mul hexp_diff hcw_diff j, hexp_wirt, ← mixedWirtinger_def]
  have hcancel : Complex.exp (∑ k : Fin n, (‖z k‖ ^ 2 : ℂ)) * Complex.exp (q z) = 1 := by
    rw [← hq_eq z, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc mixedWirtinger f j j z - star (z j) * conjWirtingerCoord f j z
      = 1 * (mixedWirtinger f j j z - star (z j) * conjWirtingerCoord f j z) := (one_mul _).symm
    _ = (Complex.exp (∑ k : Fin n, (‖z k‖ ^ 2 : ℂ)) * Complex.exp (q z)) *
          (mixedWirtinger f j j z - star (z j) * conjWirtingerCoord f j z) := by rw [hcancel]
    _ = _ := by ring

theorem laplacian_symm_complexToRealEuclidean {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiff ℝ 2 f) :
    Δ (f ∘ (complexToRealEuclidean (Fin n)).symm) (complexToRealEuclidean (Fin n) z) =
      ∑ j : Fin n, (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
        fderiv ℝ (fderiv ℝ f) z (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) := by
  let e := complexToRealEuclidean (Fin n)
  let b := EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  dsimp only
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp :=
    (e.symm : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] Fin n → ℂ).iteratedFDeriv_comp_right
      hf (e z) le_rfl
  have hinl : e.symm (b (Sum.inl j)) = coordBasis n j := by
    ext k
    simp only [e, b, EuclideanSpace.basisFun_apply, PiLp.single_apply,
      complexToRealEuclidean_symm_apply, coordBasis_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  have hinr : e.symm (b (Sum.inr j)) = Complex.I • coordBasis n j := by
    ext k
    simp only [e, b, EuclideanSpace.basisFun_apply, PiLp.single_apply,
      complexToRealEuclidean_symm_apply, Pi.smul_apply, coordBasis_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  have happ (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
      iteratedFDeriv ℝ 2 (f ∘ e.symm) (e z) ![u, u] =
        fderiv ℝ (fderiv ℝ f) z (e.symm u) (e.symm u) := by
    change iteratedFDeriv ℝ 2
      (f ∘ ⇑(e.symm : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] Fin n → ℂ))
      (e z) ![u, u] = _
    rw [hcomp]
    simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, e.symm_apply_apply,
      iteratedFDeriv_two_apply]
  rw [happ (b (Sum.inl j)), happ (b (Sum.inr j)), hinl, hinr]

/-- Real-coordinate expansion of $\mathbb{L}$:
$\mathbb{L} f(z) = \sum_{j=1}^n \left(\frac{1}{4}(\partial^2_{x_j x_j} + \partial^2_{y_j y_j}) f(z)
- \frac{1}{2}(x_j \partial_{x_j} f(z) + y_j \partial_{y_j} f(z))\right)$. -/
theorem complexOU_eq_sum_real_coords {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiff ℝ 2 f) :
    complexOU f z =
      ∑ j : Fin n, ((4 : ℂ)⁻¹ *
          (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
            fderiv ℝ (fderiv ℝ f) z (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) -
        (2 : ℂ)⁻¹ * (((z j).re : ℂ) * realPartCoord f j z +
          ((z j).im : ℂ) * imagPartCoord f j z)) := by
  have hz : z =
      ∑ j : Fin n, ((z j).re • coordBasis n j + (z j).im • (Complex.I • coordBasis n j)) := by
    ext k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, coordBasis_apply, Complex.real_smul]
    rw [Finset.sum_eq_single k]
    · simp [Complex.re_add_im]
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hfderiv_z : fderiv ℝ f z z =
      ∑ j : Fin n, (((z j).re : ℂ) * realPartCoord f j z +
        ((z j).im : ℂ) * imagPartCoord f j z) := by
    calc fderiv ℝ f z z
        = fderiv ℝ f z
            (∑ j : Fin n, ((z j).re • coordBasis n j + (z j).im • (Complex.I • coordBasis n j))) :=
          congrArg (fderiv ℝ f z) hz
      _ = ∑ j : Fin n, (((z j).re : ℂ) * realPartCoord f j z +
            ((z j).im : ℂ) * imagPartCoord f j z) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]; rfl
  rw [complexOU_def, laplacian_symm_complexToRealEuclidean hf, hfderiv_z, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]

private lemma star_eq_re_sub_im_mul_I (w : ℂ) :
    star w = (w.re : ℂ) - (w.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

theorem complexOU_eq_half_complexL_add_conjComplexL {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiff ℝ 2 f) :
    complexOU f z = (2 : ℂ)⁻¹ * (complexL f z + conjComplexL f z) := by
  rw [complexOU_eq_sum_real_coords hf, complexL_def, conjComplexL_def, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mixedWirtinger_diag_eq_quarter_fderiv_fderiv (hf.contDiffAt (x := z)) j,
    wirtingerCoord_eq_realPart_sub_imagPart, conjWirtingerCoord_eq_realPart_add_imagPart,
    star_eq_re_sub_im_mul_I (z j)]
  have hzj : z j = ((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I := (Complex.re_add_im (z j)).symm
  conv_rhs => rw [hzj]
  calc (4 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
          fderiv ℝ (fderiv ℝ f) z (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) -
        (2 : ℂ)⁻¹ * (((z j).re : ℂ) * realPartCoord f j z +
          ((z j).im : ℂ) * imagPartCoord f j z)
      = (2 : ℂ)⁻¹ * ((4 : ℂ)⁻¹ *
            (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
              fderiv ℝ (fderiv ℝ f) z (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) -
          (((z j).re : ℂ) - ((z j).im : ℂ) * Complex.I) *
            ((2 : ℂ)⁻¹ * (realPartCoord f j z + Complex.I * imagPartCoord f j z)) +
          ((4 : ℂ)⁻¹ *
            (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
              fderiv ℝ (fderiv ℝ f) z (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) -
          (((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I) *
            ((2 : ℂ)⁻¹ * (realPartCoord f j z - Complex.I * imagPartCoord f j z)))) -
        (2 : ℂ)⁻¹ * ((z j).im : ℂ) * imagPartCoord f j z * (Complex.I ^ 2 + 1) := by ring
    _ = _ := by
        rw [Complex.I_sq]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        ring

theorem angularOp_eq_neg_fderiv_I_smul (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    angularOp f z = -fderiv ℝ f z (Complex.I • z) := by
  have hIz : Complex.I • z =
      ∑ j : Fin n, ((-(z j).im) • coordBasis n j + (z j).re • (Complex.I • coordBasis n j)) := by
    ext k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, coordBasis_apply, Complex.real_smul]
    rw [Finset.sum_eq_single k]
    · apply Complex.ext <;> simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hIz, map_sum, ← Finset.sum_neg_distrib, angularOp_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  simp only [Complex.ofReal_neg, realPartCoord_def, imagPartCoord_def]; ring

/-- Decomposition of $L$ into the Ornstein–Uhlenbeck operator and angular generator:
$L f(z) = \mathbb{L} f(z) + \frac{i}{2} \sum_{j=1}^n (y_j \partial_{x_j} f(z) -
x_j \partial_{y_j} f(z))$ for $C^2$ complex $f$. -/
theorem complexL_eq_complexOU_add {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiff ℝ 2 f) :
    complexL f z = complexOU f z + (Complex.I / 2) * angularOp f z := by
  rw [complexL_def, complexOU_eq_sum_real_coords hf, angularOp_def, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mixedWirtinger_diag_eq_quarter_fderiv_fderiv (hf.contDiffAt (x := z)) j,
    conjWirtingerCoord_eq_realPart_add_imagPart, star_eq_re_sub_im_mul_I (z j)]
  calc (4 : ℂ)⁻¹ *
          (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
            fderiv ℝ (fderiv ℝ f) z (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) -
        (((z j).re : ℂ) - ((z j).im : ℂ) * Complex.I) *
          ((2 : ℂ)⁻¹ * (realPartCoord f j z + Complex.I * imagPartCoord f j z))
      = (4 : ℂ)⁻¹ *
          (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
            fderiv ℝ (fderiv ℝ f) z (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) -
        (2 : ℂ)⁻¹ * (((z j).re : ℂ) * realPartCoord f j z +
          ((z j).im : ℂ) * imagPartCoord f j z) +
        (Complex.I / 2) * (((z j).im : ℂ) * realPartCoord f j z -
          ((z j).re : ℂ) * imagPartCoord f j z) +
        (2 : ℂ)⁻¹ * ((z j).im : ℂ) * imagPartCoord f j z * (Complex.I ^ 2 + 1) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- Decomposition of $\overline{L}$ into the Ornstein–Uhlenbeck operator and angular generator:
$\overline{L} f(z) = \mathbb{L} f(z) - \frac{i}{2} \sum_{j=1}^n (y_j \partial_{x_j} f(z) -
x_j \partial_{y_j} f(z))$ for $C^2$ complex $f$. -/
theorem conjComplexL_eq_complexOU_sub {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiff ℝ 2 f) :
    conjComplexL f z = complexOU f z - (Complex.I / 2) * angularOp f z := by
  rw [conjComplexL_def, complexOU_eq_sum_real_coords hf, angularOp_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mixedWirtinger_diag_eq_quarter_fderiv_fderiv (hf.contDiffAt (x := z)) j,
    wirtingerCoord_eq_realPart_sub_imagPart]
  have hzj : z j = ((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I := (Complex.re_add_im (z j)).symm
  conv_lhs => rw [hzj]
  calc (4 : ℂ)⁻¹ *
          (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
            fderiv ℝ (fderiv ℝ f) z (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) -
        (((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I) *
          ((2 : ℂ)⁻¹ * (realPartCoord f j z - Complex.I * imagPartCoord f j z))
      = (4 : ℂ)⁻¹ *
          (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
            fderiv ℝ (fderiv ℝ f) z (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) -
        (2 : ℂ)⁻¹ * (((z j).re : ℂ) * realPartCoord f j z +
          ((z j).im : ℂ) * imagPartCoord f j z) -
        (Complex.I / 2) * (((z j).im : ℂ) * realPartCoord f j z -
          ((z j).re : ℂ) * imagPartCoord f j z) +
        (2 : ℂ)⁻¹ * ((z j).im : ℂ) * imagPartCoord f j z * (Complex.I ^ 2 + 1) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- If $f$ is circular-symmetric, its angular derivative vanishes everywhere. -/
theorem angularOp_eq_zero_of_isCircularSymmetric {f : (Fin n → ℂ) → ℂ}
    (hf : IsCircularSymmetric f) (z : Fin n → ℂ) : angularOp f z = 0 := by
  rw [angularOp_eq_neg_fderiv_I_smul, neg_eq_zero]
  by_cases hdiff : DifferentiableAt ℝ f z
  · have hcurve : HasDerivAt (fun θ : ℝ ↦ Complex.exp (θ * Complex.I) • z) (Complex.I • z) 0 := by
      have hexp : HasDerivAt (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) Complex.I 0 := by
        have h1 : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * Complex.I) Complex.I 0 := by
          simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
        simpa [Function.comp_def] using
          HasDerivAt.scomp (0 : ℝ) (Complex.hasDerivAt_exp ((0 : ℂ) * Complex.I)) h1
      simpa using hexp.smul_const z
    have hcomp : HasDerivAt (fun θ : ℝ ↦ f (Complex.exp (θ * Complex.I) • z))
        (fderiv ℝ f z (Complex.I • z)) 0 := by
      have hfz : HasFDerivAt f (fderiv ℝ f z) (Complex.exp ((0 : ℝ) * Complex.I) • z) := by
        simpa using hdiff.hasFDerivAt
      exact hfz.comp_hasDerivAt 0 hcurve
    rw [show (fun θ : ℝ ↦ f (Complex.exp (θ * Complex.I) • z)) = fun _ ↦ f z from
      funext fun θ ↦ hf.circle_smul θ z] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (f z))
  · rw [fderiv_zero_of_not_differentiableAt hdiff, zero_apply]

/-- Circular symmetry is preserved by $\mathbb{L}$ (`complexOU`) on all functions. -/
theorem IsCircularSymmetric.complexOU {f : (Fin n → ℂ) → ℂ} (hf : IsCircularSymmetric f) :
    IsCircularSymmetric (Papers.arxiv_2304_12970.complexOU f) := by
  rw [isCircularSymmetric_iff_unit_smul]
  intro u hu z
  have hu0 : u ≠ 0 := by intro h0; simp [h0] at hu
  let e := complexToRealEuclidean (Fin n)
  let R : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun w ↦ u • w
        invFun := fun w ↦ u⁻¹ • w
        left_inv := fun w ↦ by ext k; simp [inv_mul_cancel_left₀ hu0]
        right_inv := fun w ↦ by ext k; simp [mul_inv_cancel_left₀ hu0]
        map_add' := fun x y ↦ smul_add u x y
        map_smul' := fun r x ↦ (smul_comm r u x).symm }
  have hR_apply (w : Fin n → ℂ) : R w = u • w := rfl
  have hfR : f ∘ R = f := funext fun w ↦ hf.unit_smul hu w
  have hd_eq : fderiv ℝ f (u • z) (u • z) = fderiv ℝ f z z := by
    have hchain : fderiv ℝ (f ∘ R) z = (fderiv ℝ f (R z)).comp (R : (Fin n → ℂ) →L[ℝ] _) :=
      R.comp_right_fderiv
    rw [hfR] at hchain
    have hval := congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L z) hchain
    simpa [hR_apply] using hval.symm
  let U_lin : EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    { (e.symm.trans (R.trans e)).toLinearEquiv with
      norm_map' := fun x ↦ by
        have hnorm (w : Fin n → ℂ) : ‖e w‖ ^ 2 = ∑ k : Fin n, ‖w k‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [e, complexToRealEuclidean_apply, Real.norm_eq_abs, sq_abs]
          change (w k).re ^ 2 + (w k).im ^ 2 = ‖w k‖ ^ 2
          rw [← Complex.normSq_add_mul_I (w k).re (w k).im, Complex.re_add_im,
            Complex.normSq_eq_norm_sq]
        have h1 := hnorm (u • e.symm x); have h2 := hnorm (e.symm x)
        simp only [Pi.smul_apply, norm_smul, hu, one_mul] at h1
        have hsq_eq : ‖(e.symm.trans (R.trans e)) x‖ ^ 2 = ‖x‖ ^ 2 := by
          change ‖e (R (e.symm x))‖ ^ 2 = ‖x‖ ^ 2
          rw [hR_apply, h1, ← h2, e.apply_symm_apply]
        nlinarith [norm_nonneg ((e.symm.trans (R.trans e)) x), norm_nonneg x,
          show ‖((e.symm.trans (R.trans e)).toLinearEquiv x)‖ =
            ‖(e.symm.trans (R.trans e)) x‖ from rfl] }
  have hU_apply (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : U_lin x = e (u • e.symm x) := rfl
  have hfg : (f ∘ e.symm) ∘ U_lin = f ∘ e.symm := by
    ext x; simp [Function.comp_apply, hU_apply, e.symm_apply_apply, hf.unit_smul hu]
  have hlap : Δ (f ∘ e.symm) (e (u • z)) = Δ (f ∘ e.symm) (e z) := by
    have hl := congr_fun (TauCeti.laplacian_comp_linearIsometryEquiv_right U_lin (f ∘ e.symm)) (e z)
    rw [hfg] at hl; simpa [Function.comp_apply, hU_apply, e.symm_apply_apply] using hl.symm
  rw [complexOU_def, complexOU_def]
  change (4 : ℂ)⁻¹ * Δ (f ∘ e.symm) (e (u • z)) - (2 : ℂ)⁻¹ * fderiv ℝ f (u • z) (u • z) =
    (4 : ℂ)⁻¹ * Δ (f ∘ e.symm) (e z) - (2 : ℂ)⁻¹ * fderiv ℝ f z z
  rw [hlap, hd_eq]

/-- On circular-symmetric $C^2$ functions, $L f = \mathbb{L} f$. -/
theorem complexL_eq_complexOU_of_isCircularSymmetric {f : (Fin n → ℂ) → ℂ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_circ : IsCircularSymmetric f) :
    complexL f = complexOU f := by
  ext z
  rw [complexL_eq_complexOU_add hf_c2,
    angularOp_eq_zero_of_isCircularSymmetric hf_circ z, mul_zero, add_zero]

/-- On circular-symmetric $C^2$ functions, $\overline{L} f = \mathbb{L} f$. -/
theorem conjComplexL_eq_complexOU_of_isCircularSymmetric {f : (Fin n → ℂ) → ℂ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_circ : IsCircularSymmetric f) :
    conjComplexL f = complexOU f := by
  ext z
  rw [conjComplexL_eq_complexOU_sub hf_c2,
    angularOp_eq_zero_of_isCircularSymmetric hf_circ z, mul_zero, sub_zero]

/-- On circular-symmetric $C^2$ functions, $L f = \overline{L} f$. -/
theorem complexL_eq_conjComplexL_of_isCircularSymmetric {f : (Fin n → ℂ) → ℂ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_circ : IsCircularSymmetric f) :
    complexL f = conjComplexL f :=
  (complexL_eq_complexOU_of_isCircularSymmetric hf_c2 hf_circ).trans
    (conjComplexL_eq_complexOU_of_isCircularSymmetric hf_c2 hf_circ).symm

private lemma contDiff_two_complexL_of_contDiff_four {f : (Fin n → ℂ) → ℂ}
    (hf_c4 : ContDiff ℝ 4 f) : ContDiff ℝ 2 (complexL f) := by
  refine ContDiff.sum fun j _ ↦ ?_
  have hm : ContDiff ℝ 2 (mixedWirtinger f j j) :=
    contDiff_iff_contDiffAt.mpr fun z ↦
      contDiffAt_wirtingerCoord (m := 2)
        (contDiffAt_conjWirtingerCoord (m := 3) (hf_c4.contDiffAt (x := z)) j) j
  have hc : ContDiff ℝ 2 (conjWirtingerCoord f j) :=
    contDiff_iff_contDiffAt.mpr fun z ↦
      contDiffAt_conjWirtingerCoord (m := 2) ((hf_c4.of_le (by norm_num)).contDiffAt (x := z)) j
  have hsz : ContDiff ℝ 2 (fun z : Fin n → ℂ ↦ star (z j)) :=
    Complex.conjCLE.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) j (φ := fun _ ↦ ℂ)).contDiff
  exact hm.sub (hsz.mul hc)

/-- On circular-symmetric $C^4$ functions, $L^2 f = \overline{L} L f$. -/
theorem complexL_sq_eq_conjComplexL_complexL_of_isCircularSymmetric {f : (Fin n → ℂ) → ℂ}
    (hf_c4 : ContDiff ℝ 4 f) (hf_circ : IsCircularSymmetric f) :
    complexL (complexL f) = conjComplexL (complexL f) := by
  have hLf_eq := complexL_eq_complexOU_of_isCircularSymmetric (hf_c4.of_le (by norm_num)) hf_circ
  exact complexL_eq_conjComplexL_of_isCircularSymmetric
    (contDiff_two_complexL_of_contDiff_four hf_c4) (hLf_eq ▸ hf_circ.complexOU)

/-- On circular-symmetric $C^4$ functions, $L^2 f = \mathbb{L}^2 f$. -/
theorem complexL_sq_eq_complexOU_sq_of_isCircularSymmetric {f : (Fin n → ℂ) → ℂ}
    (hf_c4 : ContDiff ℝ 4 f) (hf_circ : IsCircularSymmetric f) :
    complexL (complexL f) = complexOU (complexOU f) := by
  have hLf_eq := complexL_eq_complexOU_of_isCircularSymmetric (hf_c4.of_le (by norm_num)) hf_circ
  have hLf_c2 : ContDiff ℝ 2 (complexOU f) :=
    hLf_eq ▸ contDiff_two_complexL_of_contDiff_four hf_c4
  rw [hLf_eq, complexL_eq_complexOU_of_isCircularSymmetric hLf_c2 hf_circ.complexOU]

/-- Commutativity of holomorphic Wirtinger derivatives with $L$:
$\partial_{z_j} (L f)(z) = L (\partial_{z_j} f)(z)$ for every $C^3$ function
$f \colon \mathbb{C}^n \to \mathbb{C}$. -/
theorem wirtingerCoord_complexL_comm {f : (Fin n → ℂ) → ℂ} (hf : ContDiff ℝ 3 f)
    (j : Fin n) (z : Fin n → ℂ) :
    wirtingerCoord (complexL f) j z = complexL (wirtingerCoord f j) z := by
  have hm_c1 (k : Fin n) : ContDiffAt ℝ 1 (mixedWirtinger f k k) z :=
    contDiffAt_wirtingerCoord (m := 1)
      (contDiffAt_conjWirtingerCoord (m := 2) (hf.contDiffAt (x := z)) k) k
  have hc_c2 (k : Fin n) : ContDiffAt ℝ 2 (conjWirtingerCoord f k) z :=
    contDiffAt_conjWirtingerCoord (m := 2) (hf.contDiffAt (x := z)) k
  have hsz_diff (k : Fin n) : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ star (w k)) z :=
    (Complex.conjCLE.differentiable.comp (differentiable_apply k)) z
  have hterm_diff (k : Fin n) : DifferentiableAt ℝ
      (fun w ↦ mixedWirtinger f k k w - star (w k) * conjWirtingerCoord f k w) z :=
    ((hm_c1 k).differentiableAt one_ne_zero).sub
      ((hsz_diff k).mul ((hc_c2 k).differentiableAt two_ne_zero))
  rw [show complexL f = fun w ↦ ∑ k : Fin n,
      (mixedWirtinger f k k w - star (w k) * conjWirtingerCoord f k w) from rfl,
    wirtingerCoord_sum Finset.univ (fun k _ ↦ hterm_diff k) j, complexL_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : wirtingerCoord
      (fun w ↦ mixedWirtinger f k k w - star (w k) * conjWirtingerCoord f k w) j z =
      wirtingerCoord (mixedWirtinger f k k) j z -
        wirtingerCoord (fun w ↦ star (w k) * conjWirtingerCoord f k w) j z :=
    wirtingerCoord_sub ((hm_c1 k).differentiableAt one_ne_zero)
      ((hsz_diff k).mul ((hc_c2 k).differentiableAt two_ne_zero)) j
  have hmul := wirtingerCoord_mul (hsz_diff k) ((hc_c2 k).differentiableAt two_ne_zero) j
  rw [hsub, hmul, wirtingerCoord_conj_coord, zero_mul, add_zero]
  congr 1
  · change wirtingerCoord (wirtingerCoord (conjWirtingerCoord f k) k) j z =
      wirtingerCoord (conjWirtingerCoord (wirtingerCoord f j) k) k z
    rw [wirtingerCoord_wirtingerCoord_comm (hc_c2 k) j k]
    rw [show wirtingerCoord (conjWirtingerCoord f k) j =
        conjWirtingerCoord (wirtingerCoord f j) k from
      funext fun w ↦ wirtingerCoord_conjWirtingerCoord_comm
        ((hf.of_le (by norm_num)).contDiffAt (x := w)) j k]
  · rw [wirtingerCoord_conjWirtingerCoord_comm ((hf.of_le (by norm_num)).contDiffAt (x := z)) j k]

end Operators

/-! ### 2. First- and Second-Order Complex Gaussian Integration by Parts -/

section IntegrationByParts

variable {n : ℕ}

private lemma integral_coord_smul_pi_gaussianReal_half
    (a : Fin n ⊕ Fin n) {G : (Fin n ⊕ Fin n → ℝ) → ℂ}
    (hG_cont : Continuous G)
    (hxG_int : Integrable (fun x ↦ (x a : ℂ) * G x)
      (Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)))
    (hdG : ∀ x t, HasDerivAt (fun s ↦ G (Function.update x a s))
      (deriv (fun s ↦ G (Function.update x a s)) t) t)
    (hdG_cont : Continuous (fun x ↦ deriv (fun s ↦ G (Function.update x a s)) (x a)))
    (hdG_int : Integrable (fun x ↦ deriv (fun s ↦ G (Function.update x a s)) (x a))
      (Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0))) :
    ∫ x, (x a : ℂ) * G x ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) =
      (2 : ℂ)⁻¹ * ∫ x, deriv (fun s ↦ G (Function.update x a s)) (x a)
        ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) := by
  set γ : Measure ℝ := gaussianReal 0 (2⁻¹ : ℝ≥0)
  set μ : Measure (Fin n ⊕ Fin n → ℝ) := Measure.pi fun _ ↦ γ
  have hmp : MeasurePreserving
      (fun q : (Fin n ⊕ Fin n → ℝ) × ℝ ↦ Function.update q.1 a q.2) (μ.prod γ) μ :=
    TauCeti.measurePreserving_update_prod_pi (fun _ : Fin n ⊕ Fin n ↦ γ) a
  have hLHS_prod : Integrable
      (fun q : (Fin n ⊕ Fin n → ℝ) × ℝ ↦ (q.2 : ℂ) * G (Function.update q.1 a q.2)) (μ.prod γ) := by
    simpa only [Function.comp_def, Function.update_self] using
      hmp.integrable_comp_of_integrable hxG_int
  have hRHS_prod : Integrable
      (fun q : (Fin n ⊕ Fin n → ℝ) × ℝ ↦
        deriv (fun s ↦ G (Function.update q.1 a s)) q.2) (μ.prod γ) := by
    refine (hmp.integrable_comp_of_integrable hdG_int).congr (ae_of_all _ fun q ↦ ?_)
    simp only [Function.comp_def, Function.update_self]; congr 1; ext s; rw [Function.update_idem]
  have hae1 := (integrable_prod_iff hLHS_prod.aestronglyMeasurable).mp hLHS_prod |>.1
  have hae2 := (integrable_prod_iff hRHS_prod.aestronglyMeasurable).mp hRHS_prod |>.1
  have hca : Continuous (fun x : Fin n ⊕ Fin n → ℝ ↦ (x a : ℂ) * G x) :=
    (Complex.continuous_ofReal.comp (continuous_apply a)).mul hG_cont
  rw [← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hca.aestronglyMeasurable,
    integral_map hmp.measurable.aemeasurable hdG_cont.aestronglyMeasurable]
  simp only [Function.update_self]
  have hRHS_eq : ∫ z, deriv (fun s ↦ G (Function.update (Function.update z.1 a z.2) a s)) z.2
      ∂(μ.prod γ) = ∫ z, deriv (fun s ↦ G (Function.update z.1 a s)) z.2 ∂(μ.prod γ) :=
    integral_congr_ae (ae_of_all _ fun q ↦ by
      dsimp only
      rw [show (fun s ↦ G (Function.update (Function.update q.1 a q.2) a s)) =
          fun s ↦ G (Function.update q.1 a s) from funext fun s ↦ by rw [Function.update_idem]])
  rw [hRHS_eq, integral_prod _ hLHS_prod, integral_prod _ hRHS_prod, ← integral_const_mul]
  refine integral_congr_ae ((hae1.and hae2).mono fun x ⟨hx1, hx2⟩ ↦ ?_)
  dsimp only
  have h1d := TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
    (E := ℂ) 0 (2⁻¹ : ℝ≥0) (fun s ↦ G (Function.update x a s))
    (fun t ↦ (hdG x t).differentiableAt)
    (by simpa only [sub_zero, Complex.real_smul] using hx1) hx2
  simpa only [sub_zero, NNReal.coe_inv, NNReal.coe_ofNat, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat] using h1d

/-- Complex Stein identity in the $\overline{z_j}$ coordinate:
$\int \overline{z_j} \Phi(z)\,d\gamma(z) = \int \partial_{z_j} \Phi(z)\,d\gamma(z)$ for
`HasC1PolyGrowth Φ`. -/
theorem integral_conj_coord_mul_eq_wirtingerCoord {Φ : (Fin n → ℂ) → ℂ}
    (hΦ : HasC1PolyGrowth Φ) (j : Fin n) :
    ∫ z, star (z j) * Φ z ∂(stdComplexGaussian n) =
      ∫ z, wirtingerCoord Φ j z ∂(stdComplexGaussian n) := by
  let e := complexToRealPi (Fin n)
  let G : (Fin n ⊕ Fin n → ℝ) → ℂ := Φ ∘ e.symm
  have hG_c1 : ContDiff ℝ 1 G := hΦ.contDiff.comp e.symm.contDiff
  have hΦ_cont : Continuous Φ := hΦ.continuous
  have hre_deriv (x : Fin n ⊕ Fin n → ℝ) (t : ℝ) :
      HasDerivAt (fun s ↦ G (Function.update x (Sum.inl j) s))
        (realPartCoord Φ j (e.symm (Function.update x (Sum.inl j) t))) t := by
    have hcurve : HasDerivAt (fun s : ℝ ↦ e.symm (Function.update x (Sum.inl j) s))
        (coordBasis n j) t := by
      have hlin (s : ℝ) : e.symm (Function.update x (Sum.inl j) s) =
          e.symm (Function.update x (Sum.inl j) t) + (s - t) • coordBasis n j := by
        funext k
        simp only [e, complexToRealPi_symm_apply, Pi.add_apply, Pi.smul_apply, coordBasis_apply,
          Complex.real_smul]
        by_cases hkj : k = j
        · subst hkj; apply Complex.ext <;> simp
        · have h1 : (Sum.inl k : Fin n ⊕ Fin n) ≠ Sum.inl j := fun h ↦ hkj (Sum.inl.inj h)
          have h2 : (Sum.inr k : Fin n ⊕ Fin n) ≠ Sum.inl j := Sum.inr_ne_inl
          apply Complex.ext <;> simp [hkj, h1, h2]
      rw [funext hlin]
      simpa using (((hasDerivAt_id t).sub_const t).smul_const (coordBasis n j)).const_add
        (e.symm (Function.update x (Sum.inl j) t))
    exact ((hΦ.contDiff.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hcurve)
  have him_deriv (x : Fin n ⊕ Fin n → ℝ) (t : ℝ) :
      HasDerivAt (fun s ↦ G (Function.update x (Sum.inr j) s))
        (imagPartCoord Φ j (e.symm (Function.update x (Sum.inr j) t))) t := by
    have hcurve : HasDerivAt (fun s : ℝ ↦ e.symm (Function.update x (Sum.inr j) s))
        (Complex.I • coordBasis n j) t := by
      have hlin (s : ℝ) : e.symm (Function.update x (Sum.inr j) s) =
          e.symm (Function.update x (Sum.inr j) t) + (s - t) • (Complex.I • coordBasis n j) := by
        funext k
        simp only [e, complexToRealPi_symm_apply, Pi.add_apply, Pi.smul_apply, coordBasis_apply,
          Complex.real_smul]
        by_cases hkj : k = j
        · subst hkj; apply Complex.ext <;> simp
        · have h1 : (Sum.inl k : Fin n ⊕ Fin n) ≠ Sum.inr j := Sum.inl_ne_inr
          have h2 : (Sum.inr k : Fin n ⊕ Fin n) ≠ Sum.inr j := fun h ↦ hkj (Sum.inr.inj h)
          apply Complex.ext <;> simp [hkj, h1, h2]
      rw [funext hlin]
      simpa using (((hasDerivAt_id t).sub_const t).smul_const
        (Complex.I • coordBasis n j)).const_add (e.symm (Function.update x (Sum.inr j) t))
    exact ((hΦ.contDiff.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hcurve)
  have hre_eq (x : Fin n ⊕ Fin n → ℝ) :
      deriv (fun s ↦ G (Function.update x (Sum.inl j) s)) (x (Sum.inl j)) =
        realPartCoord Φ j (e.symm x) := by
    simpa [Function.update_eq_self] using (hre_deriv x (x (Sum.inl j))).deriv
  have him_eq (x : Fin n ⊕ Fin n → ℝ) :
      deriv (fun s ↦ G (Function.update x (Sum.inr j) s)) (x (Sum.inr j)) =
        imagPartCoord Φ j (e.symm x) := by
    simpa [Function.update_eq_self] using (him_deriv x (x (Sum.inr j))).deriv
  have hmp : MeasurePreserving e (stdComplexGaussian n)
      (Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) :=
    ⟨e.continuous.measurable, map_complexToRealPi_stdComplexGaussian n⟩
  have hmp_symm := hmp.symm e.toHomeomorph.toMeasurableEquiv
  have hre_pg : HasPolyGrowth (realPartCoord Φ j) :=
    (hΦ.fderiv_apply_const (coordBasis n j)).hasPolyGrowth
  have him_pg : HasPolyGrowth (imagPartCoord Φ j) :=
    (hΦ.fderiv_apply_const (Complex.I • coordBasis n j)).hasPolyGrowth
  have hre_cont : Continuous (realPartCoord Φ j) :=
    (hΦ.fderiv_apply_const (coordBasis n j)).continuous
  have him_cont : Continuous (imagPartCoord Φ j) :=
    (hΦ.fderiv_apply_const (Complex.I • coordBasis n j)).continuous
  have hint_re_Φ : Integrable (fun z ↦ ((z j).re : ℂ) * Φ z) (stdComplexGaussian n) :=
    (((hasPolyGrowth_coord j).mono fun z ↦ by
      simp [Real.norm_eq_abs, Complex.abs_re_le_norm]).mul
      hΦ.hasPolyGrowth).integrable_of_continuous
      ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_apply j))).mul
        hΦ_cont)
  have hint_im_Φ : Integrable (fun z ↦ ((z j).im : ℂ) * Φ z) (stdComplexGaussian n) :=
    (((hasPolyGrowth_coord j).mono fun z ↦ by
      simp [Real.norm_eq_abs, Complex.abs_im_le_norm]).mul
      hΦ.hasPolyGrowth).integrable_of_continuous
      ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp (continuous_apply j))).mul
        hΦ_cont)
  have h1 := integral_coord_smul_pi_gaussianReal_half (Sum.inl j) hG_c1.continuous
    ((hmp_symm.integrable_comp_of_integrable hint_re_Φ).congr (ae_of_all _ fun x ↦ by
      simp [G, e, complexToRealPi_symm_apply]))
    (fun x t ↦ (hre_deriv x t).congr_deriv ((hre_deriv x t).deriv.symm))
    (by rw [funext hre_eq]; exact hre_cont.comp e.symm.continuous)
    (by
      rw [funext hre_eq]
      exact hmp_symm.integrable_comp_of_integrable (hre_pg.integrable_of_continuous hre_cont))
  have h2 := integral_coord_smul_pi_gaussianReal_half (Sum.inr j) hG_c1.continuous
    ((hmp_symm.integrable_comp_of_integrable hint_im_Φ).congr (ae_of_all _ fun x ↦ by
      simp [G, e, complexToRealPi_symm_apply]))
    (fun x t ↦ (him_deriv x t).congr_deriv ((him_deriv x t).deriv.symm))
    (by rw [funext him_eq]; exact him_cont.comp e.symm.continuous)
    (by
      rw [funext him_eq]
      exact hmp_symm.integrable_comp_of_integrable (him_pg.integrable_of_continuous him_cont))
  simp_rw [hre_eq] at h1; simp_rw [him_eq] at h2
  have hpull1 : ∫ x, (x (Sum.inl j) : ℂ) * G x
      ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) =
      ∫ z, ((z j).re : ℂ) * Φ z ∂(stdComplexGaussian n) := by
    have hc : Continuous (fun x : Fin n ⊕ Fin n → ℝ ↦ (x (Sum.inl j) : ℂ) * G x) :=
      (Complex.continuous_ofReal.comp (continuous_apply (Sum.inl j))).mul hG_c1.continuous
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [G, e])
  have hpull2 : ∫ x, (x (Sum.inr j) : ℂ) * G x
      ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) =
      ∫ z, ((z j).im : ℂ) * Φ z ∂(stdComplexGaussian n) := by
    have hc : Continuous (fun x : Fin n ⊕ Fin n → ℝ ↦ (x (Sum.inr j) : ℂ) * G x) :=
      (Complex.continuous_ofReal.comp (continuous_apply (Sum.inr j))).mul hG_c1.continuous
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [G, e])
  have hpull_re : ∫ x, realPartCoord Φ j (e.symm x)
      ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) =
      ∫ z, realPartCoord Φ j z ∂(stdComplexGaussian n) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (f := fun x ↦ realPartCoord Φ j (e.symm x))
      (hre_cont.comp e.symm.continuous).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [e])
  have hpull_im : ∫ x, imagPartCoord Φ j (e.symm x)
      ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) =
      ∫ z, imagPartCoord Φ j z ∂(stdComplexGaussian n) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (f := fun x ↦ imagPartCoord Φ j (e.symm x))
      (him_cont.comp e.symm.continuous).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [e])
  rw [hpull1, hpull_re] at h1; rw [hpull2, hpull_im] at h2
  have hint_re_d : Integrable (realPartCoord Φ j) (stdComplexGaussian n) :=
    hre_pg.integrable_of_continuous hre_cont
  have hint_im_d : Integrable (imagPartCoord Φ j) (stdComplexGaussian n) :=
    him_pg.integrable_of_continuous him_cont
  have hlhs : (fun z : Fin n → ℂ ↦ star (z j) * Φ z) =
      fun z ↦ ((z j).re : ℂ) * Φ z - Complex.I * (((z j).im : ℂ) * Φ z) := by
    ext z; rw [star_eq_re_sub_im_mul_I (z j)]; ring
  have hrhs : wirtingerCoord Φ j =
      fun z ↦ (2 : ℂ)⁻¹ * (realPartCoord Φ j z - Complex.I * imagPartCoord Φ j z) :=
    funext fun z ↦ wirtingerCoord_eq_realPart_sub_imagPart Φ j z
  rw [hlhs, integral_sub hint_re_Φ (hint_im_Φ.const_mul Complex.I), integral_const_mul, h1, h2,
    hrhs, integral_const_mul, integral_sub hint_re_d (hint_im_d.const_mul Complex.I),
    integral_const_mul]
  ring

/-- Complex Stein identity in the $z_j$ coordinate:
$\int z_j \Phi(z)\,d\gamma(z) = \int \partial_{\overline{z_j}} \Phi(z)\,d\gamma(z)$ for
`HasC1PolyGrowth Φ`. -/
theorem integral_coord_mul_eq_conjWirtingerCoord {Φ : (Fin n → ℂ) → ℂ}
    (hΦ : HasC1PolyGrowth Φ) (j : Fin n) :
    ∫ z, z j * Φ z ∂(stdComplexGaussian n) =
      ∫ z, conjWirtingerCoord Φ j z ∂(stdComplexGaussian n) := by
  have hconj := congrArg (starRingEnd ℂ) (integral_conj_coord_mul_eq_wirtingerCoord hΦ.conj j)
  rw [← integral_conj, ← integral_conj] at hconj
  refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans
    (hconj.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_)))
  · change z j * Φ z = (starRingEnd ℂ) ((starRingEnd ℂ) (z j) * (starRingEnd ℂ) (Φ z))
    simp
  · change (starRingEnd ℂ) (wirtingerCoord (fun w ↦ star (Φ w)) j z) = conjWirtingerCoord Φ j z
    rw [wirtingerCoord_conj, Complex.star_def, starRingEnd_self_apply]

theorem integral_wirtingerCoord_sub_conj_coord_mul {u v : (Fin n → ℂ) → ℂ}
    (hu : HasC1PolyGrowth u) (hv : HasC1PolyGrowth v) (j : Fin n) :
    ∫ z, (wirtingerCoord u j z - star (z j) * u z) * v z ∂(stdComplexGaussian n) =
      -∫ z, u z * wirtingerCoord v j z ∂(stdComplexGaussian n) := by
  have hstein := integral_conj_coord_mul_eq_wirtingerCoord (hu.mul hv) j
  have hleib : (fun z ↦ wirtingerCoord (fun w ↦ u w * v w) j z) =
      fun z ↦ u z * wirtingerCoord v j z + wirtingerCoord u j z * v z :=
    funext fun z ↦ wirtingerCoord_mul (hu.contDiff.differentiable one_ne_zero z)
      (hv.contDiff.differentiable one_ne_zero z) j
  have hint_uwv : Integrable (fun z ↦ u z * wirtingerCoord v j z) (stdComplexGaussian n) :=
    (hu.hasPolyGrowth.mul (hv.wirtingerCoord j).hasPolyGrowth).integrable_of_continuous
      (hu.continuous.mul (hv.wirtingerCoord j).continuous)
  have hint_wuv : Integrable (fun z ↦ wirtingerCoord u j z * v z) (stdComplexGaussian n) :=
    ((hu.wirtingerCoord j).hasPolyGrowth.mul hv.hasPolyGrowth).integrable_of_continuous
      ((hu.wirtingerCoord j).continuous.mul hv.continuous)
  have hint_zuv : Integrable (fun z ↦ star (z j) * (u z * v z)) (stdComplexGaussian n) :=
    ((hasPolyGrowth_conj_coord j).mul (hu.hasPolyGrowth.mul
        hv.hasPolyGrowth)).integrable_of_continuous
      ((continuous_star.comp (continuous_apply j)).mul (hu.continuous.mul hv.continuous))
  rw [hleib, integral_add hint_uwv hint_wuv] at hstein
  rw [show (fun z ↦ (wirtingerCoord u j z - star (z j) * u z) * v z) =
      fun z ↦ wirtingerCoord u j z * v z - star (z j) * (u z * v z) by ext z; ring,
    integral_sub hint_wuv hint_zuv, hstein]
  ring

theorem integral_conjWirtingerCoord_sub_coord_mul {u v : (Fin n → ℂ) → ℂ}
    (hu : HasC1PolyGrowth u) (hv : HasC1PolyGrowth v) (j : Fin n) :
    ∫ z, (conjWirtingerCoord u j z - z j * u z) * v z ∂(stdComplexGaussian n) =
      -∫ z, u z * conjWirtingerCoord v j z ∂(stdComplexGaussian n) := by
  have hstein := integral_coord_mul_eq_conjWirtingerCoord (hu.mul hv) j
  have hleib : (fun z ↦ conjWirtingerCoord (fun w ↦ u w * v w) j z) =
      fun z ↦ u z * conjWirtingerCoord v j z + conjWirtingerCoord u j z * v z :=
    funext fun z ↦ conjWirtingerCoord_mul (hu.contDiff.differentiable one_ne_zero z)
      (hv.contDiff.differentiable one_ne_zero z) j
  have hint_uwv : Integrable (fun z ↦ u z * conjWirtingerCoord v j z) (stdComplexGaussian n) :=
    (hu.hasPolyGrowth.mul (hv.conjWirtingerCoord j).hasPolyGrowth).integrable_of_continuous
      (hu.continuous.mul (hv.conjWirtingerCoord j).continuous)
  have hint_wuv : Integrable (fun z ↦ conjWirtingerCoord u j z * v z) (stdComplexGaussian n) :=
    ((hu.conjWirtingerCoord j).hasPolyGrowth.mul hv.hasPolyGrowth).integrable_of_continuous
      ((hu.conjWirtingerCoord j).continuous.mul hv.continuous)
  have hint_zuv : Integrable (fun z ↦ z j * (u z * v z)) (stdComplexGaussian n) :=
    ((hasPolyGrowth_coord j).mul (hu.hasPolyGrowth.mul hv.hasPolyGrowth)).integrable_of_continuous
      ((continuous_apply j).mul (hu.continuous.mul hv.continuous))
  rw [hleib, integral_add hint_uwv hint_wuv] at hstein
  rw [show (fun z ↦ (conjWirtingerCoord u j z - z j * u z) * v z) =
      fun z ↦ conjWirtingerCoord u j z * v z - z j * (u z * v z) by ext z; ring,
    integral_sub hint_wuv hint_zuv, hstein]
  ring

/-- **First-order integration by parts for $L$**:
$\int (L f)(z) g(z)\,d\gamma(z) = - \int (\partial_{\overline{z}} f(z) \cdot \partial_z g(z))\,
d\gamma(z)$. -/
theorem integral_complexL_mul_eq_neg_dotProduct {f g : (Fin n → ℂ) → ℂ}
    (hf : HasC2PolyGrowth f) (hg : HasC1PolyGrowth g) :
    ∫ z, complexL f z * g z ∂(stdComplexGaussian n) =
      -∫ z, (conjWirtingerGrad f z ⬝ᵥ wirtingerGrad g z) ∂(stdComplexGaussian n) := by
  have hterm_int (j : Fin n) : Integrable
      (fun z ↦ (mixedWirtinger f j j z - star (z j) * conjWirtingerCoord f j z) * g z)
      (stdComplexGaussian n) := by
    have h1 := (hf.mixedWirtinger j j).hasPolyGrowth.sub
      ((hasPolyGrowth_conj_coord j).mul (hf.conjWirtingerCoord j).hasPolyGrowth)
    have hc1 := (hf.mixedWirtinger j j).continuous.sub
      ((continuous_star.comp (continuous_apply j)).mul (hf.conjWirtingerCoord j).continuous)
    exact (h1.mul hg.hasPolyGrowth).integrable_of_continuous (hc1.mul hg.continuous)
  have hrhs_int (j : Fin n) : Integrable
      (fun z ↦ conjWirtingerCoord f j z * wirtingerCoord g j z) (stdComplexGaussian n) :=
    ((hf.conjWirtingerCoord j).hasPolyGrowth.mul
      (hg.wirtingerCoord j).hasPolyGrowth).integrable_of_continuous
      ((hf.conjWirtingerCoord j).continuous.mul (hg.wirtingerCoord j).continuous)
  rw [show (fun z ↦ complexL f z * g z) =
      fun z ↦ ∑ j : Fin n,
        (mixedWirtinger f j j z - star (z j) * conjWirtingerCoord f j z) * g z by
      ext z; rw [complexL_def, Finset.sum_mul],
    integral_finsetSum Finset.univ fun j _ ↦ hterm_int j,
    show (fun z ↦ conjWirtingerGrad f z ⬝ᵥ wirtingerGrad g z) =
      fun z ↦ ∑ j : Fin n, conjWirtingerCoord f j z * wirtingerCoord g j z from rfl,
    integral_finsetSum Finset.univ fun j _ ↦ hrhs_int j, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦
    integral_wirtingerCoord_sub_conj_coord_mul (hf.conjWirtingerCoord j) hg j

/-- Coordinate-sum form of first-order complex Gaussian integration by parts for $L$:
$\int (L f)(z) g(z)\,d\gamma(z) = -\int \sum_{j=1}^n \partial_{\overline{z_j}} f(z)
\partial_{z_j} g(z)\,d\gamma(z)$. -/
theorem integral_complexL_mul_eq_neg {f g : (Fin n → ℂ) → ℂ}
    (hf : HasC2PolyGrowth f) (hg : HasC2PolyGrowth g) :
    ∫ z, complexL f z * g z ∂(stdComplexGaussian n) =
      -∫ z, (∑ j : Fin n, conjWirtingerCoord f j z * wirtingerCoord g j z)
        ∂(stdComplexGaussian n) :=
  integral_complexL_mul_eq_neg_dotProduct hf (hg.of_le (by norm_num))

/-- **Adjoint integration by parts between $L$ and $\overline{L}$**:
$\int (L f)(z) g(z)\,d\gamma(z) = \int f(z) (\overline{L} g)(z)\,d\gamma(z)$ for `HasC2PolyGrowth`
functions $f, g$. -/
theorem integral_complexL_mul_eq_mul_conjComplexL {f g : (Fin n → ℂ) → ℂ}
    (hf : HasC2PolyGrowth f) (hg : HasC2PolyGrowth g) :
    ∫ z, complexL f z * g z ∂(stdComplexGaussian n) =
      ∫ z, f z * conjComplexL g z ∂(stdComplexGaussian n) := by
  rw [integral_complexL_mul_eq_neg hf hg]
  have hrhs_int (j : Fin n) : Integrable
      (fun z ↦ conjWirtingerCoord f j z * wirtingerCoord g j z) (stdComplexGaussian n) :=
    ((hf.conjWirtingerCoord j).hasPolyGrowth.mul
      (hg.wirtingerCoord j).hasPolyGrowth).integrable_of_continuous
      ((hf.conjWirtingerCoord j).continuous.mul (hg.wirtingerCoord j).continuous)
  have hadj_int (j : Fin n) : Integrable
      (fun z ↦ f z * (mixedWirtinger g j j z - z j * wirtingerCoord g j z))
      (stdComplexGaussian n) := by
    have h1 := (hg.mixedWirtinger j j).hasPolyGrowth.sub
      ((hasPolyGrowth_coord j).mul (hg.wirtingerCoord j).hasPolyGrowth)
    have hc1 := (hg.mixedWirtinger j j).continuous.sub
      ((continuous_apply j).mul (hg.wirtingerCoord j).continuous)
    exact (hf.hasPolyGrowth.mul h1).integrable_of_continuous (hf.continuous.mul hc1)
  rw [integral_finsetSum Finset.univ fun j _ ↦ hrhs_int j, ← Finset.sum_neg_distrib,
    show (fun z ↦ f z * conjComplexL g z) =
      fun z ↦ ∑ j : Fin n, f z * (mixedWirtinger g j j z - z j * wirtingerCoord g j z) by
        ext z; rw [conjComplexL_def, Finset.mul_sum],
    integral_finsetSum Finset.univ fun j _ ↦ hadj_int j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hibp := integral_conjWirtingerCoord_sub_coord_mul
    (hg.wirtingerCoord j) (hf.of_le (by norm_num)) j
  have hcomm_g (z : Fin n → ℂ) :
      conjWirtingerCoord (wirtingerCoord g j) j z = mixedWirtinger g j j z :=
    (wirtingerCoord_conjWirtingerCoord_comm (hg.contDiff.contDiffAt (x := z)) j j).symm
  rw [show (fun z ↦ (conjWirtingerCoord (wirtingerCoord g j) j z -
        z j * wirtingerCoord g j z) * f z) =
      fun z ↦ f z * (mixedWirtinger g j j z - z j * wirtingerCoord g j z) by
      ext z; rw [hcomm_g z]; ring,
    show (fun z ↦ wirtingerCoord g j z * conjWirtingerCoord f j z) =
      fun z ↦ conjWirtingerCoord f j z * wirtingerCoord g j z by ext z; ring] at hibp
  exact hibp.symm

/-- **Coercivity of $-L$**:
$\int (-L f)(z) \overline{f(z)}\,d\gamma(z) = \int \sum_{j=1}^n |\partial_{\overline{z_j}} f(z)|^2\,
d\gamma(z)$ for `HasC2PolyGrowth f`. -/
theorem integral_neg_complexL_mul_conj {f : (Fin n → ℂ) → ℂ} (hf : HasC2PolyGrowth f) :
    ∫ z, (-complexL f z) * star (f z) ∂(stdComplexGaussian n) =
      ∫ z, (∑ j : Fin n, (‖conjWirtingerCoord f j z‖ ^ 2 : ℂ)) ∂(stdComplexGaussian n) := by
  rw [show (fun z ↦ (-complexL f z) * star (f z)) =
      fun z ↦ -(complexL f z * star (f z)) by ext z; ring,
    integral_neg, integral_complexL_mul_eq_neg hf hf.conj, neg_neg]
  refine integral_congr_ae (ae_of_all _ fun z ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [wirtingerCoord_conj, Complex.star_def, mul_comm, Complex.conj_mul']

/-- Nonnegativity in `ℂ` of the quadratic form $\int (-L f)(z) \overline{f(z)}\,d\gamma(z)$. -/
theorem nonneg_integral_neg_complexL_mul_conj {f : (Fin n → ℂ) → ℂ} (hf : HasC2PolyGrowth f) :
    (0 : ℂ) ≤ ∫ z, (-complexL f z) * star (f z) ∂(stdComplexGaussian n) := by
  rw [integral_neg_complexL_mul_conj hf,
    show (fun z : Fin n → ℂ ↦ ∑ j : Fin n, (‖conjWirtingerCoord f j z‖ ^ 2 : ℂ)) =
      fun z ↦ ((∑ j : Fin n, ‖conjWirtingerCoord f j z‖ ^ 2 : ℝ) : ℂ) by ext z; simp,
    integral_complex_ofReal, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨integral_nonneg fun z ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _, rfl⟩

/-- Nonnegativity of $\mathrm{Re} \int (-L f)(z) \overline{f(z)}\,d\gamma(z)$ for
`HasC2PolyGrowth f`. -/
theorem re_integral_neg_complexL_mul_conj_nonneg {f : (Fin n → ℂ) → ℂ} (hf : HasC2PolyGrowth f) :
    0 ≤ (∫ z, (-complexL f z) * star (f z) ∂(stdComplexGaussian n)).re :=
  (Complex.nonneg_iff.mp (nonneg_integral_neg_complexL_mul_conj hf)).1

theorem im_integral_neg_complexL_mul_conj_eq_zero {f : (Fin n → ℂ) → ℂ} (hf : HasC2PolyGrowth f) :
    (∫ z, (-complexL f z) * star (f z) ∂(stdComplexGaussian n)).im = 0 :=
  (Complex.nonneg_iff.mp (nonneg_integral_neg_complexL_mul_conj hf)).2.symm

/-- **Second-order complex Gaussian integration by parts**: for circular-symmetric $f$ with
`HasC4PolyGrowth f` and any $g$ with `HasC2PolyGrowth g`,
$\int (L^2 f)(z) g(z)\,d\gamma(z) = \sum_{j, k} \int \partial^2_{z_j \overline{z_k}} f(z)
\partial^2_{z_k \overline{z_j}} g(z)\,d\gamma(z)$. -/
theorem integral_complexL_sq_mul_of_isCircularSymmetric {f g : (Fin n → ℂ) → ℂ}
    (hf : HasC4PolyGrowth f) (hg : HasC2PolyGrowth g) (hf_circ : IsCircularSymmetric f) :
    ∫ z, complexL (complexL f) z * g z ∂(stdComplexGaussian n) =
      ∑ j : Fin n, ∑ k : Fin n,
        ∫ z, mixedWirtinger f j k z * mixedWirtinger g k j z ∂(stdComplexGaussian n) := by
  have hLf_c2 : HasC2PolyGrowth (complexL f) := hf.complexL
  rw [complexL_sq_eq_conjComplexL_complexL_of_isCircularSymmetric hf.contDiff hf_circ]
  have hstep1 : ∫ z, conjComplexL (complexL f) z * g z ∂(stdComplexGaussian n) =
      ∫ z, complexL g z * complexL f z ∂(stdComplexGaussian n) :=
    (integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _)).trans
      (integral_complexL_mul_eq_mul_conjComplexL hg hLf_c2).symm
  rw [hstep1, integral_complexL_mul_eq_neg hg hLf_c2]
  have hmf (j k : Fin n) : HasCkPolyGrowth 2 (mixedWirtinger f j k) := hf.mixedWirtinger j k
  have hjk_int (j k : Fin n) : Integrable
      (fun z ↦ mixedWirtinger f j k z * mixedWirtinger g k j z) (stdComplexGaussian n) :=
    ((hmf j k).hasPolyGrowth.mul
      (hg.mixedWirtinger k j).hasPolyGrowth).integrable_of_continuous
      ((hmf j k).continuous.mul (hg.mixedWirtinger k j).continuous)
  have hsum_int (j : Fin n) : Integrable
      (fun z ↦ conjWirtingerCoord g j z * wirtingerCoord (complexL f) j z)
      (stdComplexGaussian n) :=
    ((hg.conjWirtingerCoord j).hasPolyGrowth.mul
      (hLf_c2.wirtingerCoord j).hasPolyGrowth).integrable_of_continuous
      ((hg.conjWirtingerCoord j).continuous.mul (hLf_c2.wirtingerCoord j).continuous)
  rw [integral_finsetSum Finset.univ fun j _ ↦ hsum_int j, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hwf_c3 : HasCkPolyGrowth 3 (wirtingerCoord f j) := hf.wirtingerCoord j
  have hwf_c2 : HasC2PolyGrowth (wirtingerCoord f j) := hwf_c3.of_le (by norm_num)
  rw [integral_congr_ae (ae_of_all _ fun z ↦ by
      rw [wirtingerCoord_complexL_comm (hf.contDiff.of_le (by norm_num)) j z, mul_comm]),
    integral_complexL_mul_eq_neg_dotProduct hwf_c2 (hg.conjWirtingerCoord j), neg_neg]
  have hk_eq : (fun z ↦ conjWirtingerGrad (wirtingerCoord f j) z ⬝ᵥ
        wirtingerGrad (conjWirtingerCoord g j) z) =
      fun z ↦ ∑ k : Fin n, mixedWirtinger f j k z * mixedWirtinger g k j z := by
    ext z; simp only [dotProduct, conjWirtingerGrad_apply, wirtingerGrad_apply, mixedWirtinger_def]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← wirtingerCoord_conjWirtingerCoord_comm
        ((hf.contDiff.of_le (by norm_num)).contDiffAt (x := z)) j k]
  rw [hk_eq, integral_finsetSum Finset.univ fun k _ ↦ hjk_int j k]

/-- Single-integral form of second-order complex Gaussian integration by parts for
circular-symmetric $f$. -/
theorem integral_complexL_sq_mul_eq_integral_sum_of_isCircularSymmetric
    {f g : (Fin n → ℂ) → ℂ} (hf : HasC4PolyGrowth f) (hg : HasC2PolyGrowth g)
    (hf_circ : IsCircularSymmetric f) :
    ∫ z, complexL (complexL f) z * g z ∂(stdComplexGaussian n) =
      ∫ z, (∑ j : Fin n, ∑ k : Fin n, mixedWirtinger f j k z * mixedWirtinger g k j z)
        ∂(stdComplexGaussian n) := by
  have hmf (j k : Fin n) : HasCkPolyGrowth 2 (mixedWirtinger f j k) := hf.mixedWirtinger j k
  have hjk_int (j k : Fin n) : Integrable
      (fun z ↦ mixedWirtinger f j k z * mixedWirtinger g k j z) (stdComplexGaussian n) :=
    ((hmf j k).hasPolyGrowth.mul
      (hg.mixedWirtinger k j).hasPolyGrowth).integrable_of_continuous
      ((hmf j k).continuous.mul (hg.mixedWirtinger k j).continuous)
  rw [integral_complexL_sq_mul_of_isCircularSymmetric hf hg hf_circ,
    integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hjk_int j k]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum Finset.univ fun k _ ↦ hjk_int j k).symm

/-- Trace specialization of the second-order integration-by-parts identity for real-valued
functions $f, g \colon \mathbb{C}^n \to \mathbb{R}$:
$\int (L^2 f)(z) g(z)\,d\gamma(z) = \int \mathrm{Tr}(D^2_{\mathbb{C}} f(z) D^2_{\mathbb{C}} g(z))\,
d\gamma(z)$. -/
theorem integral_complexL_sq_mul_eq_integral_trace_complexHessian
    {f g : (Fin n → ℂ) → ℝ} (hf : HasC4PolyGrowth f) (hg : HasC2PolyGrowth g)
    (hf_circ : IsCircularSymmetric f) :
    ∫ z, complexL (complexL (fun w ↦ (f w : ℂ))) z * (g z : ℂ) ∂(stdComplexGaussian n) =
      ∫ z, (complexHessian f z * complexHessian g z).trace ∂(stdComplexGaussian n) := by
  have hfC_circ : IsCircularSymmetric (fun w ↦ (f w : ℂ)) :=
    fun θ hθ w ↦ congrArg Complex.ofReal (hf_circ θ hθ w)
  rw [integral_complexL_sq_mul_eq_integral_sum_of_isCircularSymmetric hf.ofReal hg.ofReal hfC_circ]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  exact sum_mul_eq_trace_mul (complexHessian f z) (complexHessian g z)

end IntegrationByParts

end Papers.arxiv_2304_12970
