module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, Ovidiu Costin, Boris Pittel,
   "The likely maximum size of twin subtrees in a large random tree", arXiv:2312.01190,
   https://arxiv.org/abs/2312.01190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SectorAsymptotics
public import Papers.arxiv_2312_01190.GenFun

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic

/-!
# Uniform Right-Half-Plane Bessel Bound and Lemma 1

This module establishes the uniform right-half-plane decay estimate for the order-zero modified
Bessel function `I_0(2z)` and the generating function `H(z) = ∑_{r ≥ 0} z^r / (r!)^2`
(`Lemma \ref{lem1}` of `arXiv:2312.01190`) under standard Lean axioms.

## Main declarations

* `GLaplace`, `GLaplace_def`, `GLaplace_zero`, `besselI_zero_two_mul_eq_div_pi_mul_GLaplace`,
  `GLaplace_conj`: the `[0, 4]` Laplace integral representation `G(z)` for `I_0(2z)` and its
  Schwarz reflection symmetry.
* `norm_GLaplace_le_pi`, `norm_besselI_zero_two_mul_le_exp`: uniform `‖G(z)‖ ≤ π` and
  `‖I_0(2z)‖ ≤ ‖exp(2z)‖` bounds for `0 ≤ z.re`.
* `norm_GLaplace_le_of_fourth_quadrant`, `norm_GLaplace_le_of_rhp`: the `45°`-ray contour
  deformation bound `‖G(z)‖ ≤ 2^(5/4) √π ‖z‖^(-1/2)` for `0 ≤ z.re`, `z ≠ 0`, proved via
  2D Fubini and the Fundamental Theorem of Calculus.
* `GLaplace_ofReal_ge`: real-axis lower bound `\eqref{eq:gabs}` for `G(r)` (`1 ≤ r`).
* `exists_besselI_zero_two_mul_rhp_bound`, `lemma_one`: Lemma `\ref{lem1}` for `I_0(2z)` on
  `0 ≤ z.re` and for `H(z)` on all of `ℂ`.

## Source correspondence

* `arXiv:2312.01190`, `main.tex`:
  * Lemma `\ref{lem1}` (lines 200–208): `lemma_one`.
  * Eq. `\eqref{2}`: `exists_besselI_zero_two_mul_rhp_bound`.
  * Eq. `\eqref{2.1}`, `\eqref{eq:lap1}`: `GLaplace`,
    `besselI_zero_two_mul_eq_div_pi_mul_GLaplace`.
  * Eqs. `\eqref{eq:g-homot}`–`\eqref{eq:ineq1}`: `GLaplace_conj`,
    `norm_GLaplace_le_of_fourth_quadrant`, `norm_GLaplace_le_of_rhp`.
  * Eq. `\eqref{eq:gabs}`: `GLaplace_ofReal_ge`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2312_01190

/-! ### Laplace integral `GLaplace` and basic right-half-plane bounds -/

/-- The `[0, 4]` Laplace-type integral
$G(z) = \int_0^4 \frac{e^{-zy}}{\sqrt{y(4-y)}}\,dy$ appearing in the representation of
$I_0(2z)$. -/
noncomputable def GLaplace (z : ℂ) : ℂ :=
  ∫ y in (0 : ℝ)..4, Complex.exp (-z * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ)

/-- Definitional expansion of `GLaplace`. -/
theorem GLaplace_def (z : ℂ) :
    GLaplace z =
      ∫ y in (0 : ℝ)..4, Complex.exp (-z * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ) := by
  rfl

/-- Evaluation of `GLaplace` at `z = 0`. -/
@[simp]
theorem GLaplace_zero : GLaplace 0 = (Real.pi : ℂ) := by
  simpa [GLaplace_def] using Complex.integral_laplaceBesselI0_zero

/-- Laplace integral representation `\eqref{2.1}`:
$I_0(2z) = \pi^{-1} \exp(2z) G(z)$. -/
theorem besselI_zero_two_mul_eq_div_pi_mul_GLaplace (z : ℂ) :
    Complex.besselI 0 (2 * z) = (Real.pi : ℂ)⁻¹ * Complex.exp (2 * z) * GLaplace z := by
  rw [GLaplace_def]
  exact Complex.besselI_zero_two_mul_eq_integral z

/-- Schwarz reflection symmetry $G(\overline{z}) = \overline{G(z)}$. -/
theorem GLaplace_conj (z : ℂ) :
    GLaplace (starRingEnd ℂ z) = starRingEnd ℂ (GLaplace z) := by
  have hcomm :=
    (Complex.conjCLE.toContinuousLinearMap).intervalIntegral_comp_comm
      (Complex.intervalIntegrable_laplaceBesselI0 z)
  change
    ∫ y in (0 : ℝ)..4,
        starRingEnd ℂ (Complex.exp (-z * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ)) =
      starRingEnd ℂ
        (∫ y in (0 : ℝ)..4,
          Complex.exp (-z * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ)) at hcomm
  rw [GLaplace_def, GLaplace_def, ← hcomm]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [map_div₀, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal]

/-- Uniform right-half-plane bound `‖G(z)‖ ≤ π` for `0 ≤ z.re`. -/
theorem norm_GLaplace_le_pi {z : ℂ} (hz : 0 ≤ z.re) : ‖GLaplace z‖ ≤ Real.pi := by
  rw [GLaplace_def]
  let w : ℝ → ℝ := fun y ↦ 1 / Real.sqrt (y * (4 - y))
  have hw_int : IntervalIntegrable w volume 0 4 := by
    simpa only [w, sub_zero] using
      TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := (0 : ℝ)) (b := 4)
  have hw_val : ∫ y in (0 : ℝ)..4, w y = Real.pi := by
    simpa only [w, sub_zero] using
      TauCeti.integral_one_div_sqrt_mul_sub_mul_sub (a := (0 : ℝ)) (b := 4) (by norm_num)
  have hnorm :
      ‖∫ y in (0 : ℝ)..4, Complex.exp (-z * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ)‖ ≤
        ∫ y in (0 : ℝ)..4, ‖Complex.exp (-z * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 4)
  refine hnorm.trans ?_
  refine (intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 4)
    (Complex.intervalIntegrable_laplaceBesselI0 z).norm hw_int fun y hy ↦ ?_).trans_eq hw_val
  have hexp : ‖Complex.exp (-z * (y : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, show (-z * (y : ℂ)).re = -z.re * y by simp]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hy.1])
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
  calc ‖Complex.exp (-z * (y : ℂ))‖ * (Real.sqrt (y * (4 - y)))⁻¹
      ≤ 1 * (Real.sqrt (y * (4 - y)))⁻¹ :=
        mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = w y := by simp [w, one_div]

/-- Uniform right-half-plane bound `‖I_0(2z)‖ ≤ ‖exp(2z)‖` for `0 ≤ z.re`. -/
theorem norm_besselI_zero_two_mul_le_exp {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.besselI 0 (2 * z)‖ ≤ ‖Complex.exp (2 * z)‖ := by
  rw [besselI_zero_two_mul_eq_div_pi_mul_GLaplace, norm_mul, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc Real.pi⁻¹ * ‖Complex.exp (2 * z)‖ * ‖GLaplace z‖
      ≤ Real.pi⁻¹ * ‖Complex.exp (2 * z)‖ * Real.pi := by gcongr; exact norm_GLaplace_le_pi hz
    _ = ‖Complex.exp (2 * z)‖ := by field_simp [Real.pi_ne_zero]

/-! ### `45°`-ray contour deformation bound (`\eqref{eq:ineq1}`) -/

private noncomputable def diagUnit : ℂ :=
  Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)

private lemma diagUnit_re : diagUnit.re = Real.sqrt 2 / 2 := by
  dsimp [diagUnit]
  rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]

private lemma diagUnit_im : diagUnit.im = Real.sqrt 2 / 2 := by
  dsimp [diagUnit]
  rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]

private lemma diagUnit_re_pos : 0 < diagUnit.re := by
  rw [diagUnit_re]
  exact div_pos (Real.sqrt_pos.mpr zero_lt_two) zero_lt_two

private lemma diagUnit_im_pos : 0 < diagUnit.im := by
  rw [diagUnit_im]
  exact div_pos (Real.sqrt_pos.mpr zero_lt_two) zero_lt_two

private lemma diagUnit_norm : ‖diagUnit‖ = 1 := by
  dsimp [diagUnit]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / 4)

private lemma diagUnit_sq_sum : diagUnit.re ^ 2 + diagUnit.im ^ 2 = 1 := by
  rw [diagUnit_re, diagUnit_im]
  nlinarith [Real.sq_sqrt zero_le_two]

private noncomputable def glaplaceIntegrand (z y : ℂ) : ℂ :=
  Complex.exp (-z * y) * y ^ (-(1 / 2 : ℂ)) * (4 - y) ^ (-(1 / 2 : ℂ))

private noncomputable def glaplaceIntegrandDeriv (z y : ℂ) : ℂ :=
  (-z * Complex.exp (-z * y) * y ^ (-(1 / 2 : ℂ)) +
    Complex.exp (-z * y) * (-(1 / 2 : ℂ) * y ^ (-(1 / 2 : ℂ) - 1))) *
      (4 - y) ^ (-(1 / 2 : ℂ)) +
    Complex.exp (-z * y) * y ^ (-(1 / 2 : ℂ)) *
      ((-(1 / 2 : ℂ)) * (4 - y) ^ (-(1 / 2 : ℂ) - 1) * (-1))

private lemma glaplaceIntegrand_ofReal (z : ℂ) {s : ℝ} (hs0 : 0 < s) (hs4 : s < 4) :
    glaplaceIntegrand z (s : ℂ) =
      Complex.exp (-z * (s : ℂ)) / ((Real.sqrt (s * (4 - s)) : ℝ) : ℂ) := by
  have hs4_pos : 0 < 4 - s := sub_pos.mpr hs4
  have h1 : (s : ℂ) ^ (-(1 / 2 : ℂ)) = (((Real.sqrt s)⁻¹ : ℝ) : ℂ) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hs0.le, Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow]
  have h2 : (4 - (s : ℂ)) ^ (-(1 / 2 : ℂ)) = (((Real.sqrt (4 - s))⁻¹ : ℝ) : ℂ) := by
    rw [show (4 : ℂ) - (s : ℂ) = ((4 - s : ℝ) : ℂ) by push_cast; rfl,
      show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hs4_pos.le, Real.rpow_neg hs4_pos.le, ← Real.sqrt_eq_rpow]
  rw [glaplaceIntegrand, h1, h2, mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
    ← Real.sqrt_mul hs0.le, Complex.ofReal_inv, div_eq_mul_inv]

private lemma hasDerivAt_glaplaceIntegrand (z : ℂ) {y : ℂ} (hy1 : y ∈ Complex.slitPlane)
    (hy2 : 4 - y ∈ Complex.slitPlane) :
    HasDerivAt (glaplaceIntegrand z) (glaplaceIntegrandDeriv z y) y := by
  have h_exp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-z * w)) (-z * Complex.exp (-z * y)) y := by
    have hlin : HasDerivAt (fun w : ℂ ↦ -z * w) (-z) y := by
      simpa using (hasDerivAt_id y).const_mul (-z)
    simpa [mul_comm] using hlin.cexp
  have h_pow1 : HasDerivAt (fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ)))
      (-(1 / 2 : ℂ) * y ^ (-(1 / 2 : ℂ) - 1)) y := by
    simpa using (hasDerivAt_id y).cpow_const (c := -(1 / 2 : ℂ)) hy1
  have h_pow2 : HasDerivAt (fun w : ℂ ↦ (4 - w) ^ (-(1 / 2 : ℂ)))
      (-(1 / 2 : ℂ) * (4 - y) ^ (-(1 / 2 : ℂ) - 1) * (-1)) y := by
    have hsub : HasDerivAt (fun w : ℂ ↦ 4 - w) (-1 : ℂ) y :=
      ((hasDerivAt_const y (4 : ℂ)).fun_sub (hasDerivAt_id y)).congr_deriv (by ring)
    exact hsub.cpow_const (c := -(1 / 2 : ℂ)) hy2
  exact (h_exp.mul h_pow1).mul h_pow2

private lemma continuousAt_glaplaceIntegrand (z : ℂ) {y : ℂ} (hy1 : y ∈ Complex.slitPlane)
    (hy2 : 4 - y ∈ Complex.slitPlane) :
    ContinuousAt (glaplaceIntegrand z) y :=
  (hasDerivAt_glaplaceIntegrand z hy1 hy2).continuousAt

private lemma continuousAt_glaplaceIntegrandDeriv (z : ℂ) {y : ℂ} (hy1 : y ∈ Complex.slitPlane)
    (hy2 : 4 - y ∈ Complex.slitPlane) :
    ContinuousAt (glaplaceIntegrandDeriv z) y := by
  have hc_exp : ContinuousAt (fun w : ℂ ↦ Complex.exp (-z * w)) y :=
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
  have hc_p1 : ContinuousAt (fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ))) y :=
    ((hasDerivAt_id y).cpow_const (c := -(1 / 2 : ℂ)) hy1).continuousAt
  have hc_p1' : ContinuousAt (fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ) - 1)) y :=
    ((hasDerivAt_id y).cpow_const (c := -(1 / 2 : ℂ) - 1) hy1).continuousAt
  have hsub : HasDerivAt (fun w : ℂ ↦ 4 - w) (-1 : ℂ) y :=
    ((hasDerivAt_const y (4 : ℂ)).fun_sub (hasDerivAt_id y)).congr_deriv (by ring)
  have hc_p2 : ContinuousAt (fun w : ℂ ↦ (4 - w) ^ (-(1 / 2 : ℂ))) y :=
    (hsub.cpow_const (c := -(1 / 2 : ℂ)) hy2).continuousAt
  have hc_p2' : ContinuousAt (fun w : ℂ ↦ (4 - w) ^ (-(1 / 2 : ℂ) - 1)) y :=
    (hsub.cpow_const (c := -(1 / 2 : ℂ) - 1) hy2).continuousAt
  unfold glaplaceIntegrandDeriv
  exact ((((continuousAt_const.mul hc_exp).mul hc_p1).add
    (hc_exp.mul (continuousAt_const.mul hc_p1'))).mul hc_p2).add
    ((hc_exp.mul hc_p1).mul ((continuousAt_const.mul hc_p2').mul continuousAt_const))

private lemma continuousOn_glaplaceIntegrand_comp (z : ℂ) {α : Type*} [TopologicalSpace α]
    {p : α → ℂ} (hp : Continuous p) {S : Set α}
    (hS : ∀ x ∈ S, p x ∈ Complex.slitPlane ∧ 4 - p x ∈ Complex.slitPlane) :
    ContinuousOn (fun x ↦ glaplaceIntegrand z (p x)) S := fun x hx ↦
  (ContinuousAt.comp (g := glaplaceIntegrand z) (f := p)
    (continuousAt_glaplaceIntegrand z (hS x hx).1 (hS x hx).2) hp.continuousAt).continuousWithinAt

private lemma continuousOn_glaplaceIntegrandDeriv_comp (z : ℂ) {α : Type*} [TopologicalSpace α]
    {p : α → ℂ} (hp : Continuous p) {S : Set α}
    (hS : ∀ x ∈ S, p x ∈ Complex.slitPlane ∧ 4 - p x ∈ Complex.slitPlane) :
    ContinuousOn (fun x ↦ glaplaceIntegrandDeriv z (p x)) S := fun x hx ↦
  (ContinuousAt.comp (g := glaplaceIntegrandDeriv z) (f := p)
    (continuousAt_glaplaceIntegrandDeriv z (hS x hx).1 (hS x hx).2)
    hp.continuousAt).continuousWithinAt

private lemma add_mul_diagUnit_mem_slitPlane {s τ : ℝ} (hs0 : 0 < s) (hs4 : s < 4)
    (hτ : 0 ≤ τ) :
    (s : ℂ) + (τ : ℂ) * diagUnit ∈ Complex.slitPlane ∧
      4 - ((s : ℂ) + (τ : ℂ) * diagUnit) ∈ Complex.slitPlane := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · simp only [Complex.ofReal_zero, zero_mul, add_zero]
    refine ⟨Complex.ofReal_mem_slitPlane.mpr hs0, ?_⟩
    rw [show (4 : ℂ) - (s : ℂ) = ((4 - s : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr hs4)
  · have him : 0 < ((s : ℂ) + (τ : ℂ) * diagUnit).im := by
      rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos hτ_pos diagUnit_im_pos
    have him2 : (4 - ((s : ℂ) + (τ : ℂ) * diagUnit)).im < 0 := by
      rw [Complex.sub_im, Complex.im_ofNat, zero_sub]
      exact neg_lt_zero.mpr him
    exact ⟨Or.inr him.ne', Or.inr him2.ne⟩

private lemma im_pos_mem_slitPlane {w : ℂ} (hw : 0 < w.im) :
    w ∈ Complex.slitPlane ∧ 4 - w ∈ Complex.slitPlane :=
  ⟨Or.inr hw.ne',
    Or.inr (by rw [Complex.sub_im, Complex.im_ofNat, zero_sub]; exact (neg_lt_zero.mpr hw).ne)⟩

private lemma glaplaceIntegrand_fubini_ftc (z : ℂ) {ε a : ℝ} (hε0 : 0 < ε)
    (hε_half : ε < 1 / 2) (ha : 0 < a) :
    (∫ s in ε..(4 - ε), glaplaceIntegrand z ((s : ℂ) + (a : ℂ) * diagUnit)) -
        (∫ s in ε..(4 - ε), glaplaceIntegrand z (s : ℂ)) =
      diagUnit * ∫ τ in (0 : ℝ)..a,
        (glaplaceIntegrand z (((4 - ε : ℝ) : ℂ) + (τ : ℂ) * diagUnit) -
          glaplaceIntegrand z ((ε : ℂ) + (τ : ℂ) * diagUnit)) := by
  have hε_le : ε ≤ 4 - ε := by linarith
  let F : ℝ → ℝ → ℂ := fun s τ ↦
    diagUnit * glaplaceIntegrandDeriv z ((s : ℂ) + (τ : ℂ) * diagUnit)
  have hp_cont : Continuous (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * diagUnit) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hF_cont : ContinuousOn F.uncurry (Icc ε (4 - ε) ×ˢ Icc 0 a) := by
    have hD := continuousOn_glaplaceIntegrandDeriv_comp z hp_cont
      (S := Icc ε (4 - ε) ×ˢ Icc 0 a) fun q hq ↦
        add_mul_diagUnit_mem_slitPlane (hε0.trans_le hq.1.1)
          (lt_of_le_of_lt hq.1.2 (by linarith)) hq.2.1
    exact continuousOn_const.mul hD
  have hF_int : IntegrableOn F.uncurry (uIoc ε (4 - ε) ×ˢ uIoc 0 a) := by
    rw [uIoc_of_le hε_le, uIoc_of_le ha.le]
    exact (hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int
  have hLHS :
      (∫ s in ε..(4 - ε), ∫ τ in (0 : ℝ)..a, F s τ) =
        (∫ s in ε..(4 - ε), glaplaceIntegrand z ((s : ℂ) + (a : ℂ) * diagUnit)) -
          (∫ s in ε..(4 - ε), glaplaceIntegrand z (s : ℂ)) := by
    have h_inner (s : ℝ) (hs : s ∈ uIcc ε (4 - ε)) :
        ∫ τ in (0 : ℝ)..a, F s τ =
          glaplaceIntegrand z ((s : ℂ) + (a : ℂ) * diagUnit) - glaplaceIntegrand z (s : ℂ) := by
      rw [uIcc_of_le hε_le] at hs
      have hs0 : 0 < s := hε0.trans_le hs.1
      have hs4 : s < 4 := lt_of_le_of_lt hs.2 (by linarith)
      have hderiv : ∀ τ ∈ uIcc (0 : ℝ) a,
          HasDerivAt (fun t : ℝ ↦ glaplaceIntegrand z ((s : ℂ) + (t : ℂ) * diagUnit))
            (F s τ) τ := fun τ hτ ↦ by
        rw [uIcc_of_le ha.le] at hτ
        obtain ⟨hy1, hy2⟩ := add_mul_diagUnit_mem_slitPlane hs0 hs4 hτ.1
        have hg := hasDerivAt_glaplaceIntegrand z hy1 hy2
        have hpath : HasDerivAt (fun t : ℝ ↦ (s : ℂ) + (t : ℂ) * diagUnit) diagUnit τ := by
          have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * diagUnit) diagUnit τ := by
            simpa using ((hasDerivAt_id τ).ofReal_comp).mul_const diagUnit
          exact h1.const_add (s : ℂ)
        simpa only [Function.comp_def, smul_eq_mul, F, mul_comm] using hg.scomp τ hpath
      have hint : IntervalIntegrable (F s) volume 0 a := by
        refine ContinuousOn.intervalIntegrable_of_Icc ha.le ?_
        exact continuousOn_const.mul (continuousOn_glaplaceIntegrandDeriv_comp z
          (by fun_prop) (S := Icc 0 a) fun τ hτ ↦ add_mul_diagUnit_mem_slitPlane hs0 hs4 hτ.1)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simpa using hftc
    have hint1 :
        IntervalIntegrable (fun s : ℝ ↦ glaplaceIntegrand z ((s : ℂ) + (a : ℂ) * diagUnit))
          volume ε (4 - ε) :=
      (continuousOn_glaplaceIntegrand_comp z (by fun_prop) (S := Icc ε (4 - ε)) fun s hs ↦
        add_mul_diagUnit_mem_slitPlane (hε0.trans_le hs.1)
          (lt_of_le_of_lt hs.2 (by linarith)) ha.le).intervalIntegrable_of_Icc hε_le
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ glaplaceIntegrand z (s : ℂ))
        volume ε (4 - ε) :=
      (continuousOn_glaplaceIntegrand_comp z Complex.continuous_ofReal
        (S := Icc ε (4 - ε)) fun s hs ↦ by
          simpa using add_mul_diagUnit_mem_slitPlane (hε0.trans_le hs.1)
            (lt_of_le_of_lt hs.2 (by linarith)) le_rfl).intervalIntegrable_of_Icc hε_le
    rw [intervalIntegral.integral_congr h_inner, intervalIntegral.integral_sub hint1 hint2]
  have hRHS :
      (∫ τ in (0 : ℝ)..a, ∫ s in ε..(4 - ε), F s τ) =
        diagUnit * ∫ τ in (0 : ℝ)..a,
          (glaplaceIntegrand z (((4 - ε : ℝ) : ℂ) + (τ : ℂ) * diagUnit) -
            glaplaceIntegrand z ((ε : ℂ) + (τ : ℂ) * diagUnit)) := by
    have h_inner (τ : ℝ) (hτ : τ ∈ uIcc (0 : ℝ) a) :
        ∫ s in ε..(4 - ε), F s τ =
          diagUnit * (glaplaceIntegrand z (((4 - ε : ℝ) : ℂ) + (τ : ℂ) * diagUnit) -
            glaplaceIntegrand z ((ε : ℂ) + (τ : ℂ) * diagUnit)) := by
      rw [uIcc_of_le ha.le] at hτ
      have hderiv : ∀ s ∈ uIcc ε (4 - ε),
          HasDerivAt (fun x : ℝ ↦ glaplaceIntegrand z ((x : ℂ) + (τ : ℂ) * diagUnit))
            (glaplaceIntegrandDeriv z ((s : ℂ) + (τ : ℂ) * diagUnit)) s := fun s hs ↦ by
        rw [uIcc_of_le hε_le] at hs
        obtain ⟨hy1, hy2⟩ := add_mul_diagUnit_mem_slitPlane (hε0.trans_le hs.1)
          (lt_of_le_of_lt hs.2 (by linarith)) hτ.1
        have hg := hasDerivAt_glaplaceIntegrand z hy1 hy2
        have hpath : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (τ : ℂ) * diagUnit) (1 : ℂ) s :=
          ((hasDerivAt_id s).ofReal_comp).add_const ((τ : ℂ) * diagUnit)
        simpa only [Function.comp_def, smul_eq_mul, one_mul] using hg.scomp s hpath
      have hint : IntervalIntegrable
          (fun s : ℝ ↦ glaplaceIntegrandDeriv z ((s : ℂ) + (τ : ℂ) * diagUnit))
          volume ε (4 - ε) :=
        (continuousOn_glaplaceIntegrandDeriv_comp z (by fun_prop) (S := Icc ε (4 - ε)) fun s hs ↦
          add_mul_diagUnit_mem_slitPlane (hε0.trans_le hs.1)
            (lt_of_le_of_lt hs.2 (by linarith)) hτ.1).intervalIntegrable_of_Icc hε_le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simp only [F, intervalIntegral.integral_const_mul, hftc]
    rw [intervalIntegral.integral_congr h_inner, intervalIntegral.integral_const_mul]
  rw [← hLHS, hswap, hRHS]

private lemma norm_le_re_sub_im_of_fourth_quadrant {z : ℂ} (hre : 0 ≤ z.re) (him : z.im ≤ 0) :
    ‖z‖ ≤ z.re - z.im := by
  have hnonneg : 0 ≤ z.re - z.im := sub_nonneg.mpr (him.trans hre)
  have hmul : z.re * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hre him
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ (z.re - z.im) ^ 2 := by nlinarith
  rw [Complex.norm_def, Complex.normSq_apply]
  exact Real.sqrt_le_iff.mpr ⟨hnonneg, by linarith⟩

private lemma re_neg_mul_add_diagUnit_le {z : ℂ} (hre : 0 ≤ z.re) (him : z.im ≤ 0)
    {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) :
    (-z * ((s : ℂ) + (τ : ℂ) * diagUnit)).re ≤ -(‖z‖ / Real.sqrt 2) * τ := by
  have hzu : ‖z‖ / Real.sqrt 2 ≤ (z * diagUnit).re := by
    rw [Complex.mul_re, diagUnit_re, diagUnit_im]
    have hdiff := norm_le_re_sub_im_of_fourth_quadrant hre him
    have hdiv : ‖z‖ / Real.sqrt 2 = ‖z‖ * (Real.sqrt 2 / 2) := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
      nlinarith
    rw [hdiv]
    nlinarith [Real.sqrt_pos.mpr zero_lt_two]
  have hre_eq : (-z * ((s : ℂ) + (τ : ℂ) * diagUnit)).re =
      -z.re * s - τ * (z * diagUnit).re := by
    simp [mul_add, ← mul_assoc]
    ring
  rw [hre_eq]
  nlinarith

private lemma norm_exp_neg_mul_add_diagUnit_le {z : ℂ} (hre : 0 ≤ z.re) (him : z.im ≤ 0)
    {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) :
    ‖Complex.exp (-z * ((s : ℂ) + (τ : ℂ) * diagUnit))‖ ≤
      Real.exp (-(‖z‖ / Real.sqrt 2) * τ) := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr (re_neg_mul_add_diagUnit_le hre him hs hτ)

private lemma norm_exp_neg_mul_add_diagUnit_le_one {z : ℂ} (hre : 0 ≤ z.re) (him : z.im ≤ 0)
    {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) :
    ‖Complex.exp (-z * ((s : ℂ) + (τ : ℂ) * diagUnit))‖ ≤ 1 := by
  have hnonpos : -(‖z‖ / Real.sqrt 2) * τ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg (norm_nonneg z) (Real.sqrt_nonneg 2))) hτ
  exact (norm_exp_neg_mul_add_diagUnit_le hre him hs hτ).trans (Real.exp_le_one_iff.mpr hnonpos)

private lemma norm_ofReal_add_mul_diagUnit_ge {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 ≤ τ) :
    τ ≤ ‖(x : ℂ) + (τ : ℂ) * diagUnit‖ := by
  rw [Complex.norm_def, Real.le_sqrt hτ (Complex.normSq_nonneg _), Complex.normSq_apply]
  have hre : ((x : ℂ) + (τ : ℂ) * diagUnit).re = x + τ * diagUnit.re := by simp
  have him : ((x : ℂ) + (τ : ℂ) * diagUnit).im = τ * diagUnit.im := by simp
  rw [hre, him]
  have hre_sq :
      (x + τ * diagUnit.re) * (x + τ * diagUnit.re) + (τ * diagUnit.im) * (τ * diagUnit.im) =
        x ^ 2 + 2 * x * τ * diagUnit.re + τ ^ 2 * (diagUnit.re ^ 2 + diagUnit.im ^ 2) := by
    ring
  rw [hre_sq, diagUnit_sq_sum, mul_one]
  nlinarith [sq_nonneg x, mul_nonneg hx hτ, diagUnit_re_pos]

private lemma norm_four_sub_ofReal_add_mul_diagUnit_ge {x τ : ℝ} (hx : x ≤ 1 / 2) :
    2 ≤ ‖(4 : ℂ) - ((x : ℂ) + (τ : ℂ) * diagUnit)‖ := by
  rw [Complex.norm_def, Real.le_sqrt zero_le_two (Complex.normSq_nonneg _),
    Complex.normSq_apply]
  have hre : ((4 : ℂ) - ((x : ℂ) + (τ : ℂ) * diagUnit)).re = (4 - x) - τ * diagUnit.re := by
    simp; ring
  have him : ((4 : ℂ) - ((x : ℂ) + (τ : ℂ) * diagUnit)).im = -(τ * diagUnit.im) := by simp
  rw [hre, him]
  have hsq_sum := diagUnit_sq_sum
  have hdiag_re : diagUnit.re = Real.sqrt 2 / 2 := diagUnit_re
  have h4x : (7 / 2 : ℝ) ≤ 4 - x := by linarith
  have hident :
      ((4 - x) - τ * diagUnit.re) * ((4 - x) - τ * diagUnit.re) +
        (-(τ * diagUnit.im)) * (-(τ * diagUnit.im)) =
      (τ - (4 - x) * diagUnit.re) ^ 2 + (4 - x) ^ 2 * (1 - diagUnit.re ^ 2) := by
    linear_combination (τ ^ 2) * hsq_sum
  have h1m : 1 - diagUnit.re ^ 2 = 1 / 2 := by
    rw [hdiag_re]
    nlinarith [Real.sq_sqrt zero_le_two]
  rw [hident, h1m]
  nlinarith [sq_nonneg (τ - (4 - x) * diagUnit.re)]

private lemma norm_glaplaceIntegrand_eq (z w : ℂ) :
    ‖glaplaceIntegrand z w‖ =
      ‖Complex.exp (-z * w)‖ * ‖w‖ ^ (-(1 / 2 : ℝ)) * ‖4 - w‖ ^ (-(1 / 2 : ℝ)) := by
  rw [glaplaceIntegrand, norm_mul, norm_mul,
    show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_real, Complex.norm_cpow_real]

private lemma tendsto_integral_shrink {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 4)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_half : ∀ n, ε n < 1 / 2)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ s in (ε n)..(4 - ε n), f s) atTop (𝓝 (∫ s in (0 : ℝ)..4, f s)) := by
  have hf_Icc : IntegrableOn f (uIcc 0 4) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4),
      ← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact hf
  have hprim : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, f s) (Icc 0 4) := by
    simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] using
      intervalIntegral.continuousOn_primitive_interval hf_Icc
  have hlim_4 : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..(4 - ε n), f s)
      atTop (𝓝 (∫ s in (0 : ℝ)..4, f s)) := by
    refine (hprim 4 (by norm_num)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using tendsto_const_nhds.sub hε_lim,
      Filter.Eventually.of_forall fun n ↦ ⟨by linarith [hε_half n], by linarith [hε_pos n]⟩⟩)
  have hlim_0 : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..(ε n), f s)
      atTop (𝓝 (∫ s in (0 : ℝ)..0, f s)) := by
    refine (hprim 0 (by norm_num)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hε_lim,
      Filter.Eventually.of_forall fun n ↦ ⟨(hε_pos n).le, by linarith [hε_half n]⟩⟩)
  have hsub := hlim_4.sub hlim_0
  rw [intervalIntegral.integral_same, sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  have h01 : IntervalIntegrable f volume 0 (ε n) := by
    refine hf.mono_set ?_
    rw [uIcc_of_le (hε_pos n).le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]
    exact Icc_subset_Icc le_rfl (by linarith [hε_half n])
  have h12 : IntervalIntegrable f volume (ε n) (4 - ε n) := by
    refine hf.mono_set ?_
    rw [uIcc_of_le (by linarith [hε_half n] : ε n ≤ 4 - ε n),
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]
    exact Icc_subset_Icc (hε_pos n).le (by linarith [hε_pos n])
  rw [← intervalIntegral.integral_add_adjacent_intervals h01 h12]
  ring

private lemma glaplaceIntegrand_contour_bound {z : ℂ} (hre : 0 ≤ z.re) (him : z.im ≤ 0)
    {a : ℝ} (ha : 0 < a) :
    ‖GLaplace z‖ ≤
      ‖∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((τ : ℂ) * diagUnit)‖ +
        ‖∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((4 : ℂ) + (τ : ℂ) * diagUnit)‖ +
        4 * Real.sqrt 2 / a := by
  let ε : ℕ → ℝ := fun n ↦ (n + 3 : ℝ)⁻¹
  have hε_pos (n : ℕ) : 0 < ε n := inv_pos.mpr (by positivity)
  have hε_half (n : ℕ) : ε n < 1 / 2 := by
    dsimp [ε]
    rw [one_div]
    exact inv_strictAnti₀ two_pos (by linarith)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hid (n : ℕ) :
      ∫ s in (ε n)..(4 - ε n), glaplaceIntegrand z (s : ℂ) =
        (∫ s in (ε n)..(4 - ε n), glaplaceIntegrand z ((s : ℂ) + (a : ℂ) * diagUnit)) -
          diagUnit * ∫ τ in (0 : ℝ)..a,
            (glaplaceIntegrand z (((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit) -
              glaplaceIntegrand z ((ε n : ℂ) + (τ : ℂ) * diagUnit)) := by
    linear_combination -(glaplaceIntegrand_fubini_ftc z (hε_pos n) (hε_half n) ha)
  -- Limit 1: LHS → GLaplace z
  have hlim_LHS :
      Tendsto (fun n : ℕ ↦ ∫ s in (ε n)..(4 - ε n), glaplaceIntegrand z (s : ℂ))
        atTop (𝓝 (GLaplace z)) := by
    have hlim := tendsto_integral_shrink (Complex.intervalIntegrable_laplaceBesselI0 z)
      hε_pos hε_half hε_lim
    rw [← GLaplace_def] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith [hε_half n]),
      intervalIntegral.integral_of_le (by linarith [hε_half n]),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    exact (glaplaceIntegrand_ofReal z ((hε_pos n).trans hs.1)
      (lt_of_lt_of_le hs.2 (by linarith [hε_pos n]))).symm
  -- Limit 2: top edge → ∫ s in 0..4, glaplaceIntegrand z (s + a * u)
  let topFun : ℝ → ℂ := fun s ↦ glaplaceIntegrand z ((s : ℂ) + (a : ℂ) * diagUnit)
  have htop_int : IntervalIntegrable topFun volume 0 4 := by
    refine (continuousOn_glaplaceIntegrand_comp z
      (p := fun s : ℝ ↦ (s : ℂ) + (a : ℂ) * diagUnit) (by fun_prop) (S := Icc 0 4)
      fun s _ ↦ ?_).intervalIntegrable_of_Icc (by norm_num)
    refine im_pos_mem_slitPlane ?_
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos ha diagUnit_im_pos
  have hlim_top :
      Tendsto (fun n : ℕ ↦ ∫ s in (ε n)..(4 - ε n), topFun s)
        atTop (𝓝 (∫ s in (0 : ℝ)..4, topFun s)) :=
    tendsto_integral_shrink htop_int hε_pos hε_half hε_lim
  -- Limit 3: left vertical edge via DCT
  have hlim_left :
      Tendsto
        (fun n : ℕ ↦ ∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((ε n : ℂ) + (τ : ℂ) * diagUnit))
        atTop (𝓝 (∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((τ : ℂ) * diagUnit))) := by
    let F_L : ℕ → ℝ → ℂ := fun n τ ↦ glaplaceIntegrand z ((ε n : ℂ) + (τ : ℂ) * diagUnit)
    let f_L : ℝ → ℂ := fun τ ↦ glaplaceIntegrand z ((τ : ℂ) * diagUnit)
    let bnd_L : ℝ → ℝ := fun τ ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ))
    have hF_meas (n : ℕ) : AEStronglyMeasurable (F_L n) (volume.restrict (Ioc 0 a)) := by
      have hc := continuousOn_glaplaceIntegrand_comp z
        (p := fun τ : ℝ ↦ (ε n : ℂ) + (τ : ℂ) * diagUnit) (by fun_prop)
        (S := Icc 0 a) fun τ hτ ↦
          add_mul_diagUnit_mem_slitPlane (hε_pos n) (by linarith [hε_half n]) hτ.1
      exact (hc.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    have hbnd_int : Integrable bnd_L (volume.restrict (Ioc 0 a)) := by
      rw [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
      exact (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : -(1 : ℝ) < -(1 / 2))).const_mul _
    have hF_bd : ∀ᶠ n in atTop, ∀ᵐ τ ∂volume.restrict (Ioc 0 a), ‖F_L n τ‖ ≤ bnd_L τ := by
      refine Filter.Eventually.of_forall fun n ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ_pos : 0 < τ := hτ.1
      dsimp only [F_L, bnd_L]
      rw [norm_glaplaceIntegrand_eq]
      have hexp := norm_exp_neg_mul_add_diagUnit_le_one hre him (hε_pos n).le hτ_pos.le
      have hn1 : ‖(ε n : ℂ) + (τ : ℂ) * diagUnit‖ ^ (-(1 / 2 : ℝ)) ≤ τ ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hτ_pos
          (norm_ofReal_add_mul_diagUnit_ge (hε_pos n).le hτ_pos.le) (by norm_num)
      have hn2 : ‖(4 : ℂ) - ((ε n : ℂ) + (τ : ℂ) * diagUnit)‖ ^ (-(1 / 2 : ℝ)) ≤
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos two_pos
          (norm_four_sub_ofReal_add_mul_diagUnit_ge (hε_half n).le) (by norm_num)
      calc ‖Complex.exp (-z * ((ε n : ℂ) + (τ : ℂ) * diagUnit))‖ *
            ‖(ε n : ℂ) + (τ : ℂ) * diagUnit‖ ^ (-(1 / 2 : ℝ)) *
            ‖(4 : ℂ) - ((ε n : ℂ) + (τ : ℂ) * diagUnit)‖ ^ (-(1 / 2 : ℝ))
          ≤ 1 * τ ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul hexp hn1 (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one)
              hn2 (Real.rpow_nonneg (norm_nonneg _) _)
              (mul_nonneg zero_le_one (Real.rpow_nonneg hτ_pos.le _))
        _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ)) := by ring
    have hF_pt :
        ∀ᵐ τ ∂volume.restrict (Ioc 0 a), Tendsto (fun n ↦ F_L n τ) atTop (𝓝 (f_L τ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ_pos : 0 < τ := hτ.1
      have him' : 0 < ((τ : ℂ) * diagUnit).im := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hτ_pos diagUnit_im_pos
      obtain ⟨hy1, hy2⟩ := im_pos_mem_slitPlane him'
      have hlin : Tendsto (fun n : ℕ ↦ (ε n : ℂ) + (τ : ℂ) * diagUnit) atTop
          (𝓝 ((τ : ℂ) * diagUnit)) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp hε_lim).add tendsto_const_nhds
      exact ((continuousAt_glaplaceIntegrand z hy1 hy2).tendsto.comp hlin :
        Tendsto (fun n ↦ glaplaceIntegrand z ((ε n : ℂ) + (τ : ℂ) * diagUnit)) atTop
          (𝓝 (f_L τ)))
    simpa only [F_L, f_L, intervalIntegral.integral_of_le ha.le] using
      tendsto_integral_filter_of_dominated_convergence bnd_L
        (Filter.Eventually.of_forall hF_meas) hF_bd hbnd_int hF_pt
  -- Limit 4: right vertical edge via DCT
  have hlim_right :
      Tendsto (fun n : ℕ ↦
          ∫ τ in (0 : ℝ)..a, glaplaceIntegrand z (((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit))
        atTop (𝓝 (∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((4 : ℂ) + (τ : ℂ) * diagUnit))) := by
    let F_R : ℕ → ℝ → ℂ := fun n τ ↦
      glaplaceIntegrand z (((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit)
    let f_R : ℝ → ℂ := fun τ ↦ glaplaceIntegrand z ((4 : ℂ) + (τ : ℂ) * diagUnit)
    let C_R : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) * diagUnit.im ^ (-(1 / 2 : ℝ))
    let bnd_R : ℝ → ℝ := fun τ ↦ C_R * τ ^ (-(1 / 2 : ℝ))
    have hF_meas (n : ℕ) : AEStronglyMeasurable (F_R n) (volume.restrict (Ioc 0 a)) := by
      have hc := continuousOn_glaplaceIntegrand_comp z
        (p := fun τ : ℝ ↦ ((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit) (by fun_prop)
        (S := Icc 0 a) fun τ hτ ↦
          add_mul_diagUnit_mem_slitPlane (by linarith [hε_half n])
            (by linarith [hε_pos n]) hτ.1
      exact (hc.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    have hbnd_int : Integrable bnd_R (volume.restrict (Ioc 0 a)) := by
      rw [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
      exact (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : -(1 : ℝ) < -(1 / 2))).const_mul _
    have hF_bd : ∀ᶠ n in atTop, ∀ᵐ τ ∂volume.restrict (Ioc 0 a), ‖F_R n τ‖ ≤ bnd_R τ := by
      refine Filter.Eventually.of_forall fun n ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ_pos : 0 < τ := hτ.1
      dsimp only [F_R, bnd_R]
      rw [norm_glaplaceIntegrand_eq]
      have h4e_nn : 0 ≤ 4 - ε n := by linarith [hε_half n]
      have hexp := norm_exp_neg_mul_add_diagUnit_le_one hre him h4e_nn hτ_pos.le
      have hre1 : (2 : ℝ) ≤ ‖((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit‖ := by
        have hre_le := Complex.re_le_norm (((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          zero_mul, sub_zero] at hre_le
        linarith [hε_half n, mul_nonneg hτ_pos.le diagUnit_re_pos.le]
      have hn1 : ‖((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit‖ ^ (-(1 / 2 : ℝ)) ≤
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos two_pos hre1 (by norm_num)
      have him2 : τ * diagUnit.im ≤
          ‖(4 : ℂ) - (((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit)‖ := by
        have him_le :=
          Complex.abs_im_le_norm ((4 : ℂ) - (((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit))
        have him_eq : ((4 : ℂ) - (((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit)).im =
            -(τ * diagUnit.im) := by
          simp
        rw [him_eq, abs_neg, abs_of_nonneg (mul_nonneg hτ_pos.le diagUnit_im_pos.le)] at him_le
        exact him_le
      have hpos2 : 0 < τ * diagUnit.im := mul_pos hτ_pos diagUnit_im_pos
      have hn2 : ‖(4 : ℂ) - (((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit)‖ ^ (-(1 / 2 : ℝ)) ≤
          diagUnit.im ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ)) := by
        calc ‖(4 : ℂ) - (((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit)‖ ^ (-(1 / 2 : ℝ))
            ≤ (τ * diagUnit.im) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hpos2 him2 (by norm_num)
          _ = diagUnit.im ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ)) := by
              rw [mul_comm τ _, Real.mul_rpow diagUnit_im_pos.le hτ_pos.le]
      calc ‖Complex.exp (-z * (((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit))‖ *
            ‖((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit‖ ^ (-(1 / 2 : ℝ)) *
            ‖(4 : ℂ) - (((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit)‖ ^ (-(1 / 2 : ℝ))
          ≤ 1 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (diagUnit.im ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul (mul_le_mul hexp hn1 (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one)
              hn2 (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
        _ = C_R * τ ^ (-(1 / 2 : ℝ)) := by dsimp [C_R]; ring
    have hF_pt :
        ∀ᵐ τ ∂volume.restrict (Ioc 0 a), Tendsto (fun n ↦ F_R n τ) atTop (𝓝 (f_R τ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ_pos : 0 < τ := hτ.1
      have him' : 0 < ((4 : ℂ) + (τ : ℂ) * diagUnit).im := by
        rw [Complex.add_im, Complex.im_ofNat, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hτ_pos diagUnit_im_pos
      obtain ⟨hy1, hy2⟩ := im_pos_mem_slitPlane him'
      have h4_lim : Tendsto (fun n : ℕ ↦ ((4 - ε n : ℝ) : ℂ)) atTop (𝓝 (4 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 4).comp
          (by simpa using tendsto_const_nhds.sub hε_lim :
            Tendsto (fun n : ℕ ↦ 4 - ε n) atTop (𝓝 4))
      have hlin : Tendsto (fun n : ℕ ↦ ((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit) atTop
          (𝓝 ((4 : ℂ) + (τ : ℂ) * diagUnit)) := h4_lim.add tendsto_const_nhds
      exact ((continuousAt_glaplaceIntegrand z hy1 hy2).tendsto.comp hlin :
        Tendsto (fun n ↦ glaplaceIntegrand z (((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit)) atTop
          (𝓝 (f_R τ)))
    simpa only [F_R, f_R, intervalIntegral.integral_of_le ha.le] using
      tendsto_integral_filter_of_dominated_convergence bnd_R
        (Filter.Eventually.of_forall hF_meas) hF_bd hbnd_int hF_pt
  -- Combine limits
  have hRHS_lim :
      Tendsto (fun n : ℕ ↦
          (∫ s in (ε n)..(4 - ε n), glaplaceIntegrand z ((s : ℂ) + (a : ℂ) * diagUnit)) -
            diagUnit * ∫ τ in (0 : ℝ)..a,
              (glaplaceIntegrand z (((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit) -
                glaplaceIntegrand z ((ε n : ℂ) + (τ : ℂ) * diagUnit)))
        atTop
        (𝓝 ((∫ s in (0 : ℝ)..4, topFun s) -
          diagUnit * ((∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((4 : ℂ) + (τ : ℂ) * diagUnit)) -
            (∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((τ : ℂ) * diagUnit))))) := by
    refine (hlim_top.sub ((hlim_right.sub hlim_left).const_mul diagUnit)).congr fun n ↦ ?_
    have hint_r : IntervalIntegrable
        (fun τ : ℝ ↦ glaplaceIntegrand z (((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit))
        volume 0 a :=
      (continuousOn_glaplaceIntegrand_comp z
        (p := fun τ : ℝ ↦ ((4 - ε n : ℝ) : ℂ) + (τ : ℂ) * diagUnit) (by fun_prop)
        (S := Icc 0 a) fun τ hτ ↦
          add_mul_diagUnit_mem_slitPlane (by linarith [hε_half n])
            (by linarith [hε_pos n]) hτ.1).intervalIntegrable_of_Icc ha.le
    have hint_l : IntervalIntegrable
        (fun τ : ℝ ↦ glaplaceIntegrand z ((ε n : ℂ) + (τ : ℂ) * diagUnit))
        volume 0 a :=
      (continuousOn_glaplaceIntegrand_comp z
        (p := fun τ : ℝ ↦ (ε n : ℂ) + (τ : ℂ) * diagUnit) (by fun_prop)
        (S := Icc 0 a) fun τ hτ ↦
          add_mul_diagUnit_mem_slitPlane (hε_pos n) (by linarith [hε_half n])
            hτ.1).intervalIntegrable_of_Icc ha.le
    rw [intervalIntegral.integral_sub hint_r hint_l]
  have hlim_eq :
      GLaplace z =
        (∫ s in (0 : ℝ)..4, topFun s) -
          diagUnit * ((∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((4 : ℂ) + (τ : ℂ) * diagUnit)) -
            (∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((τ : ℂ) * diagUnit))) :=
    tendsto_nhds_unique (hlim_LHS.congr fun n ↦ hid n) hRHS_lim
  -- Bound the top edge
  have htop_bd : ‖∫ s in (0 : ℝ)..4, topFun s‖ ≤ 4 * Real.sqrt 2 / a := by
    have hpt : ∀ s ∈ Icc (0 : ℝ) 4, ‖topFun s‖ ≤ Real.sqrt 2 / a := fun s hs ↦ by
      dsimp only [topFun]
      rw [norm_glaplaceIntegrand_eq]
      have hexp := norm_exp_neg_mul_add_diagUnit_le_one hre him hs.1 ha.le
      have him1 : a * diagUnit.im ≤ ‖(s : ℂ) + (a : ℂ) * diagUnit‖ := by
        have h := Complex.abs_im_le_norm ((s : ℂ) + (a : ℂ) * diagUnit)
        have heq : ((s : ℂ) + (a : ℂ) * diagUnit).im = a * diagUnit.im := by simp
        rwa [heq, abs_of_nonneg (mul_nonneg ha.le diagUnit_im_pos.le)] at h
      have him2 : a * diagUnit.im ≤ ‖(4 : ℂ) - ((s : ℂ) + (a : ℂ) * diagUnit)‖ := by
        have h := Complex.abs_im_le_norm ((4 : ℂ) - ((s : ℂ) + (a : ℂ) * diagUnit))
        have heq : ((4 : ℂ) - ((s : ℂ) + (a : ℂ) * diagUnit)).im = -(a * diagUnit.im) := by simp
        rwa [heq, abs_neg, abs_of_nonneg (mul_nonneg ha.le diagUnit_im_pos.le)] at h
      have hpos : 0 < a * diagUnit.im := mul_pos ha diagUnit_im_pos
      have hn1 : ‖(s : ℂ) + (a : ℂ) * diagUnit‖ ^ (-(1 / 2 : ℝ)) ≤
          (a * diagUnit.im) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos him1 (by norm_num)
      have hn2 : ‖(4 : ℂ) - ((s : ℂ) + (a : ℂ) * diagUnit)‖ ^ (-(1 / 2 : ℝ)) ≤
          (a * diagUnit.im) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos him2 (by norm_num)
      have hmul_rpow :
          (a * diagUnit.im) ^ (-(1 / 2 : ℝ)) * (a * diagUnit.im) ^ (-(1 / 2 : ℝ)) =
            Real.sqrt 2 / a := by
        rw [← Real.rpow_add hpos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one, diagUnit_im]
        have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
        field_simp [ha.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
        nlinarith
      calc ‖Complex.exp (-z * ((s : ℂ) + (a : ℂ) * diagUnit))‖ *
            ‖(s : ℂ) + (a : ℂ) * diagUnit‖ ^ (-(1 / 2 : ℝ)) *
            ‖(4 : ℂ) - ((s : ℂ) + (a : ℂ) * diagUnit)‖ ^ (-(1 / 2 : ℝ))
          ≤ 1 * (a * diagUnit.im) ^ (-(1 / 2 : ℝ)) * (a * diagUnit.im) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul hexp hn1 (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one)
              hn2 (Real.rpow_nonneg (norm_nonneg _) _)
              (mul_nonneg zero_le_one (Real.rpow_nonneg hpos.le _))
        _ = Real.sqrt 2 / a := by rw [one_mul, hmul_rpow]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (f := topFun)
      (fun s hs ↦ hpt s (Ioc_subset_Icc_self (Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 4) ▸ hs)))
    simpa [show |(4 : ℝ) - 0| = 4 by norm_num, mul_comm, mul_div_assoc] using hbd
  -- Combine norms via triangle inequality
  rw [hlim_eq]
  have h1 := norm_sub_le (∫ s in (0 : ℝ)..4, topFun s)
    (diagUnit * ((∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((4 : ℂ) + (τ : ℂ) * diagUnit)) -
      (∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((τ : ℂ) * diagUnit))))
  have h2 :
      ‖diagUnit * ((∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((4 : ℂ) + (τ : ℂ) * diagUnit)) -
          (∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((τ : ℂ) * diagUnit)))‖ ≤
        ‖∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((4 : ℂ) + (τ : ℂ) * diagUnit)‖ +
          ‖∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((τ : ℂ) * diagUnit)‖ := by
    rw [norm_mul, diagUnit_norm, one_mul]
    exact norm_sub_le _ _
  linarith

private lemma integrableOn_exp_neg_mul_rpow_neg_half {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-b * τ) * τ ^ (-(1 / 2 : ℝ))) (Ioi 0) := by
  have hG := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)
  have hcomp : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(b * τ)) * (b * τ) ^ ((1 / 2 : ℝ) - 1))
      (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (f := fun v : ℝ ↦ Real.exp (-v) * v ^ ((1 / 2 : ℝ) - 1)) (c := 0) hb).mpr
      (by simpa using hG)
  refine IntegrableOn.congr_fun (hcomp.const_mul (b ^ (1 / 2 : ℝ))) (fun τ hτ ↦ ?_)
    measurableSet_Ioi
  rw [mem_Ioi] at hτ
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.mul_rpow hb.le hτ.le, neg_mul]
  have hbr : b ^ (1 / 2 : ℝ) * b ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero]
  linear_combination Real.exp (-(b * τ)) * τ ^ (-(1 / 2 : ℝ)) * hbr

private lemma integral_Ioi_exp_neg_mul_rpow_neg_half {b : ℝ} (hb : 0 < b) :
    ∫ τ in Ioi (0 : ℝ), Real.exp (-b * τ) * τ ^ (-(1 / 2 : ℝ)) = Real.sqrt (Real.pi / b) := by
  have hc := Complex.integral_cexp_neg_mul_rpow_Ioi (a := 1 / 2) (by norm_num) (w := (b : ℂ))
    (by simpa using hb)
  have hlhs :
      ∫ τ in Ioi (0 : ℝ), Complex.exp (-(b : ℂ) * (τ : ℂ)) * ((τ ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) =
        ((∫ τ in Ioi (0 : ℝ), Real.exp (-b * τ) * τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    calc ∫ τ in Ioi (0 : ℝ), Complex.exp (-(b : ℂ) * (τ : ℂ)) * ((τ ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ)
        = ∫ τ in Ioi (0 : ℝ), ((Real.exp (-b * τ) * τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
          setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
            rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
            push_cast
            rfl
      _ = ((∫ τ in Ioi (0 : ℝ), Real.exp (-b * τ) * τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
          integral_ofReal
  have hrhs :
      Complex.Gamma ((1 / 2 : ℝ) : ℂ) / (b : ℂ) ^ ((1 / 2 : ℝ) : ℂ) =
        ((Real.sqrt (Real.pi / b) : ℝ) : ℂ) := by
    rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl, Complex.Gamma_one_half_eq,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow Real.pi_pos.le, ← Complex.ofReal_cpow hb.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Complex.ofReal_div,
      ← Real.sqrt_div Real.pi_pos.le]
  exact Complex.ofReal_inj.mp (hlhs.symm.trans (hc.trans hrhs))

private lemma norm_ray_integral_le {p : ℝ → ℂ} {M : ℝ → ℝ} {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hp_cont : ContinuousOn (fun τ ↦ p τ) (Ioi 0)) (hM_Ioi : IntegrableOn M (Ioi 0))
    (hM_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] M)
    (hpt : ∀ τ ∈ Ioc 0 a, ‖p τ‖ ≤ C * M τ) :
    ‖∫ τ in (0 : ℝ)..a, p τ‖ ≤ C * ∫ τ in Ioi (0 : ℝ), M τ := by
  have hp_meas : AEStronglyMeasurable p (volume.restrict (Ioc 0 a)) :=
    (hp_cont.aestronglyMeasurable measurableSet_Ioi).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  have hM_Ioc : IntegrableOn M (Ioc 0 a) := hM_Ioi.mono_set Ioc_subset_Ioi_self
  have hp_int : IntegrableOn (fun τ ↦ ‖p τ‖) (Ioc 0 a) :=
    (hM_Ioc.const_mul C).mono' hp_meas.norm
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          simpa only [Real.norm_eq_abs, abs_norm] using hpt τ hτ)
  rw [intervalIntegral.integral_of_le ha.le]
  calc ‖∫ τ in Ioc 0 a, p τ‖
      ≤ ∫ τ in Ioc 0 a, ‖p τ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ in Ioc 0 a, C * M τ :=
        setIntegral_mono_on hp_int (hM_Ioc.const_mul C) measurableSet_Ioc hpt
    _ = C * ∫ τ in Ioc 0 a, M τ := integral_const_mul C _
    _ ≤ C * ∫ τ in Ioi 0, M τ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hM_Ioi hM_nn Ioc_subset_Ioi_self.eventuallySubset) hC

/-- Fourth-quadrant `45°`-ray decay bound `\eqref{eq:ineq1}`: for `0 ≤ z.re`, `z.im ≤ 0`, `z ≠ 0`,
$\|G(z)\| \le 2^{5/4} \sqrt{\pi} \|z\|^{-1/2}$. -/
theorem norm_GLaplace_le_of_fourth_quadrant {z : ℂ} (hre : 0 ≤ z.re) (him : z.im ≤ 0)
    (hz : z ≠ 0) :
    ‖GLaplace z‖ ≤ 2 ^ (5 / 4 : ℝ) * Real.sqrt Real.pi * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let b : ℝ := ‖z‖ / Real.sqrt 2
  have hb : 0 < b := div_pos hznorm (Real.sqrt_pos.mpr zero_lt_two)
  let M : ℝ → ℝ := fun τ ↦ Real.exp (-b * τ) * τ ^ (-(1 / 2 : ℝ))
  have hM_Ioi : IntegrableOn M (Ioi 0) := integrableOn_exp_neg_mul_rpow_neg_half hb
  have hM_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 < τ := hτ
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hτ0.le _)
  have hM_val :
      2 * ∫ τ in Ioi (0 : ℝ), M τ =
        2 ^ (5 / 4 : ℝ) * Real.sqrt Real.pi * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
    rw [integral_Ioi_exp_neg_mul_rpow_neg_half hb]
    dsimp only [b]
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div hznorm.le, div_div_eq_mul_div]
    have hpow2 : (2 : ℝ) * Real.sqrt (Real.sqrt 2) = 2 ^ (5 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
      nth_rw 1 [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add two_pos]
      congr 1
      norm_num
    have hpowz : (Real.sqrt ‖z‖)⁻¹ = ‖z‖ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hznorm.le]
    rw [← hpowz, ← hpow2]
    ring
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let a : ℝ := max 1 (8 * Real.sqrt 2 / δ)
  have ha : 0 < a := lt_of_lt_of_le one_pos (le_max_left _ _)
  have htail : 4 * Real.sqrt 2 / a < δ := by
    have hpos : 0 < 8 * Real.sqrt 2 / δ := by positivity
    calc 4 * Real.sqrt 2 / a
        ≤ 4 * Real.sqrt 2 / (8 * Real.sqrt 2 / δ) :=
          div_le_div_of_nonneg_left (by positivity) hpos (le_max_right _ _)
      _ = δ / 2 := by
          field_simp [hδ.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
          ring
      _ < δ := half_lt_self hδ
  have hbd_a := glaplaceIntegrand_contour_bound hre him ha
  have hint1 :
      ‖∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((τ : ℂ) * diagUnit)‖ ≤
        (2 : ℝ) ^ (-(3 / 4 : ℝ)) * ∫ τ in Ioi (0 : ℝ), M τ := by
    refine norm_ray_integral_le ha (by positivity) ?_ hM_Ioi hM_nn fun τ hτ ↦ ?_
    · refine continuousOn_glaplaceIntegrand_comp z
        (p := fun τ : ℝ ↦ (τ : ℂ) * diagUnit) (by fun_prop)
        fun τ (hτ : 0 < τ) ↦ im_pos_mem_slitPlane ?_
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos hτ diagUnit_im_pos
    · have hτ0 : 0 < τ := hτ.1
      dsimp only [M]
      rw [norm_glaplaceIntegrand_eq]
      have hexp : ‖Complex.exp (-z * ((τ : ℂ) * diagUnit))‖ ≤ Real.exp (-b * τ) := by
        simpa only [Complex.ofReal_zero, zero_add] using
          norm_exp_neg_mul_add_diagUnit_le hre him le_rfl hτ0.le
      have hn1 : ‖(τ : ℂ) * diagUnit‖ ^ (-(1 / 2 : ℝ)) = τ ^ (-(1 / 2 : ℝ)) := by
        rw [norm_mul, diagUnit_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
      have hn2_sq : 8 ≤ ‖(4 : ℂ) - (τ : ℂ) * diagUnit‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre4 : ((4 : ℂ) - (τ : ℂ) * diagUnit).re = 4 - τ * diagUnit.re := by simp
        have him4 : ((4 : ℂ) - (τ : ℂ) * diagUnit).im = -(τ * diagUnit.im) := by simp
        rw [hre4, him4]
        have hsq_sum := diagUnit_sq_sum
        have hdiag_re : diagUnit.re = Real.sqrt 2 / 2 := diagUnit_re
        have hident :
            (4 - τ * diagUnit.re) * (4 - τ * diagUnit.re) +
              (-(τ * diagUnit.im)) * (-(τ * diagUnit.im)) =
            (τ - 4 * diagUnit.re) ^ 2 + 16 * (1 - diagUnit.re ^ 2) := by
          linear_combination (τ ^ 2) * hsq_sum
        have h1m : 1 - diagUnit.re ^ 2 = 1 / 2 := by
          rw [hdiag_re]
          nlinarith [Real.sq_sqrt zero_le_two]
        rw [hident, h1m]
        linarith [sq_nonneg (τ - 4 * diagUnit.re)]
      have hn2 : ‖(4 : ℂ) - (τ : ℂ) * diagUnit‖ ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
        have hr1 : ‖(4 : ℂ) - (τ : ℂ) * diagUnit‖ ^ (-(1 / 2 : ℝ)) =
            (‖(4 : ℂ) - (τ : ℂ) * diagUnit‖ ^ 2) ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
          congr 1
          norm_num
        have hr2 : (8 : ℝ) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast _ 3,
            ← Real.rpow_mul zero_le_two]
          congr 1
          norm_num
        rw [hr1, ← hr2]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) hn2_sq (by norm_num)
      calc ‖Complex.exp (-z * ((τ : ℂ) * diagUnit))‖ *
            ‖(τ : ℂ) * diagUnit‖ ^ (-(1 / 2 : ℝ)) *
            ‖(4 : ℂ) - (τ : ℂ) * diagUnit‖ ^ (-(1 / 2 : ℝ))
          ≤ Real.exp (-b * τ) * τ ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [hn1]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hτ0.le _))
              hn2 (Real.rpow_nonneg (norm_nonneg _) _)
              (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hτ0.le _))
        _ = (2 : ℝ) ^ (-(3 / 4 : ℝ)) * (Real.exp (-b * τ) * τ ^ (-(1 / 2 : ℝ))) := by ring
  have hint2 :
      ‖∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((4 : ℂ) + (τ : ℂ) * diagUnit)‖ ≤
        (2 : ℝ) ^ (-1 : ℝ) * ∫ τ in Ioi (0 : ℝ), M τ := by
    refine norm_ray_integral_le ha (by positivity) ?_ hM_Ioi hM_nn fun τ hτ ↦ ?_
    · refine continuousOn_glaplaceIntegrand_comp z
        (p := fun τ : ℝ ↦ (4 : ℂ) + (τ : ℂ) * diagUnit) (by fun_prop)
        fun τ (hτ : 0 < τ) ↦ im_pos_mem_slitPlane ?_
      rw [Complex.add_im, Complex.im_ofNat, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos hτ diagUnit_im_pos
    · have hτ0 : 0 < τ := hτ.1
      dsimp only [M]
      rw [norm_glaplaceIntegrand_eq]
      have hexp : ‖Complex.exp (-z * ((4 : ℂ) + (τ : ℂ) * diagUnit))‖ ≤ Real.exp (-b * τ) := by
        simpa only [Complex.ofReal_ofNat] using
          norm_exp_neg_mul_add_diagUnit_le hre him (by norm_num : (0 : ℝ) ≤ 4) hτ0.le
      have hre4 : 4 ≤ ‖(4 : ℂ) + (τ : ℂ) * diagUnit‖ := by
        have hre_le := Complex.re_le_norm ((4 : ℂ) + (τ : ℂ) * diagUnit)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.re_ofNat] at hre_le
        linarith [mul_nonneg hτ0.le diagUnit_re_pos.le]
      have hn1 : ‖(4 : ℂ) + (τ : ℂ) * diagUnit‖ ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) := by
        have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (-1 : ℝ) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul zero_le_two]
          congr 1
          norm_num
        rw [← h4]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) hre4 (by norm_num)
      have hn2 : ‖(4 : ℂ) - ((4 : ℂ) + (τ : ℂ) * diagUnit)‖ ^ (-(1 / 2 : ℝ)) =
          τ ^ (-(1 / 2 : ℝ)) := by
        rw [show (4 : ℂ) - ((4 : ℂ) + (τ : ℂ) * diagUnit) = -((τ : ℂ) * diagUnit) by ring,
          norm_neg, norm_mul, diagUnit_norm, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hτ0.le]
      calc ‖Complex.exp (-z * ((4 : ℂ) + (τ : ℂ) * diagUnit))‖ *
            ‖(4 : ℂ) + (τ : ℂ) * diagUnit‖ ^ (-(1 / 2 : ℝ)) *
            ‖(4 : ℂ) - ((4 : ℂ) + (τ : ℂ) * diagUnit)‖ ^ (-(1 / 2 : ℝ))
          ≤ Real.exp (-b * τ) * (2 : ℝ) ^ (-1 : ℝ) * τ ^ (-(1 / 2 : ℝ)) := by
            rw [hn2]
            exact mul_le_mul (mul_le_mul hexp hn1 (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.exp_pos _).le) le_rfl (Real.rpow_nonneg hτ0.le _)
              (mul_nonneg (Real.exp_pos _).le (by positivity))
        _ = (2 : ℝ) ^ (-1 : ℝ) * (Real.exp (-b * τ) * τ ^ (-(1 / 2 : ℝ))) := by ring
  have hcoeff : (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (2 : ℝ) ^ (-1 : ℝ) ≤ 2 := by
    have h1 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
    have h2 : (2 : ℝ) ^ (-1 : ℝ) ≤ 1 := by norm_num
    linarith
  have hM_int_nn : 0 ≤ ∫ τ in Ioi (0 : ℝ), M τ := setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.mp hτ).le _)
  calc ‖GLaplace z‖
      ≤ ‖∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((τ : ℂ) * diagUnit)‖ +
          ‖∫ τ in (0 : ℝ)..a, glaplaceIntegrand z ((4 : ℂ) + (τ : ℂ) * diagUnit)‖ +
          4 * Real.sqrt 2 / a := hbd_a
    _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) * (∫ τ in Ioi (0 : ℝ), M τ) +
          (2 : ℝ) ^ (-1 : ℝ) * (∫ τ in Ioi (0 : ℝ), M τ) +
          4 * Real.sqrt 2 / a := by gcongr
    _ = ((2 : ℝ) ^ (-(3 / 4 : ℝ)) + (2 : ℝ) ^ (-1 : ℝ)) * (∫ τ in Ioi (0 : ℝ), M τ) +
          4 * Real.sqrt 2 / a := by rw [add_mul]
    _ ≤ 2 * (∫ τ in Ioi (0 : ℝ), M τ) + 4 * Real.sqrt 2 / a := by gcongr
    _ < 2 ^ (5 / 4 : ℝ) * Real.sqrt Real.pi * ‖z‖ ^ (-(1 / 2 : ℝ)) + δ := by
        rw [hM_val]
        linarith

/-- Right-half-plane `45°`-ray decay bound `\eqref{eq:ineq1}`: for `0 ≤ z.re` and `z ≠ 0`,
$\|G(z)\| \le 2^{5/4} \sqrt{\pi} \|z\|^{-1/2}$. -/
theorem norm_GLaplace_le_of_rhp {z : ℂ} (hre : 0 ≤ z.re) (hz : z ≠ 0) :
    ‖GLaplace z‖ ≤ 2 ^ (5 / 4 : ℝ) * Real.sqrt Real.pi * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
  rcases le_or_gt z.im 0 with him | him
  · exact norm_GLaplace_le_of_fourth_quadrant hre him hz
  · let w : ℂ := starRingEnd ℂ z
    have hw_re : 0 ≤ w.re := by simpa [w] using hre
    have hw_im : w.im ≤ 0 := by simp [w]; linarith
    have hw_ne : w ≠ 0 := by simp [w, hz]
    have hbd := norm_GLaplace_le_of_fourth_quadrant hw_re hw_im hw_ne
    have hconj : ‖GLaplace z‖ = ‖GLaplace w‖ := by
      dsimp [w]
      rw [GLaplace_conj, Complex.norm_conj]
    have hwnorm : ‖w‖ = ‖z‖ := by simp [w]
    rwa [← hconj, hwnorm] at hbd

/-- Real-axis lower bound `\eqref{eq:gabs}`: for `1 ≤ r`,
$\frac{1}{2} \left(\int_0^4 \eta^{-1/2} e^{-\eta}\,d\eta\right) r^{-1/2}
  \le (G(r)).\mathrm{re}$. -/
theorem GLaplace_ofReal_ge {r : ℝ} (hr : 1 ≤ r) :
    (1 / 2 : ℝ) * (∫ η in (0 : ℝ)..4, η ^ (-(1 / 2 : ℝ)) * Real.exp (-η)) *
        r ^ (-(1 / 2 : ℝ)) ≤
      (GLaplace (r : ℂ)).re := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hre_eq : (GLaplace (r : ℂ)).re =
      ∫ y in (0 : ℝ)..4, Real.exp (-r * y) / Real.sqrt (y * (4 - y)) := by
    rw [GLaplace_def]
    have hcongr :
        ∫ y in (0 : ℝ)..4,
            Complex.exp (-(r : ℂ) * (y : ℂ)) / ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ) =
          ((∫ y in (0 : ℝ)..4, Real.exp (-r * y) / Real.sqrt (y * (4 - y)) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      push_cast
      rfl
    rw [hcongr, Complex.ofReal_re]
  have hf_int : IntervalIntegrable (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ)) * Real.exp (-r * y))
      volume 0 4 :=
    (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : -(1 : ℝ) < -(1 / 2))).mul_continuousOn
      (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-r * y)).continuousOn
  have hg_int : IntervalIntegrable (fun y : ℝ ↦ Real.exp (-r * y) / Real.sqrt (y * (4 - y)))
      volume 0 4 := by
    have hw : IntervalIntegrable (fun y : ℝ ↦ 1 / Real.sqrt (y * (4 - y))) volume 0 4 := by
      simpa only [sub_zero] using
        TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := (0 : ℝ)) (b := 4)
    have hmul := hw.continuousOn_mul
      (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-r * y)).continuousOn
    have hfun : (fun y : ℝ ↦ Real.exp (-r * y) * (1 / Real.sqrt (y * (4 - y)))) =
        fun y : ℝ ↦ Real.exp (-r * y) / Real.sqrt (y * (4 - y)) := funext fun y ↦ by ring
    rwa [hfun] at hmul
  have hstep1 :
      (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..4, y ^ (-(1 / 2 : ℝ)) * Real.exp (-r * y) ≤
        (GLaplace (r : ℂ)).re := by
    rw [hre_eq, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hf_oo : IntegrableOn (fun y : ℝ ↦ (1 / 2 : ℝ) * (y ^ (-(1 / 2 : ℝ)) * Real.exp (-r * y)))
        (Ioo 0 4) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp (hf_int.const_mul _))
    have hg_oo : IntegrableOn (fun y : ℝ ↦ Real.exp (-r * y) / Real.sqrt (y * (4 - y)))
        (Ioo 0 4) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hg_int)
    refine setIntegral_mono_on hf_oo hg_oo measurableSet_Ioo fun y hy ↦ ?_
    have hy0 : 0 < y := hy.1
    have h4y : 0 < 4 - y := sub_pos.mpr hy.2
    have hsqrt_4y : Real.sqrt (4 - y) ≤ 2 := by
      have h2 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [h2]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_prod : Real.sqrt (y * (4 - y)) = Real.sqrt y * Real.sqrt (4 - y) :=
      Real.sqrt_mul hy0.le (4 - y)
    have hsqrt_le : Real.sqrt (y * (4 - y)) ≤ 2 * Real.sqrt y := by
      rw [hsqrt_prod]
      nlinarith [Real.sqrt_nonneg y]
    have hsqrt_pos : 0 < Real.sqrt (y * (4 - y)) := Real.sqrt_pos.mpr (mul_pos hy0 h4y)
    have hinv_le : (2 * Real.sqrt y)⁻¹ ≤ (Real.sqrt (y * (4 - y)))⁻¹ :=
      inv_anti₀ hsqrt_pos hsqrt_le
    have hpow_eq : (1 / 2 : ℝ) * y ^ (-(1 / 2 : ℝ)) = (2 * Real.sqrt y)⁻¹ := by
      rw [Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow, one_div, mul_inv, mul_comm]
    calc (1 / 2 : ℝ) * (y ^ (-(1 / 2 : ℝ)) * Real.exp (-r * y))
        = (2 * Real.sqrt y)⁻¹ * Real.exp (-r * y) := by rw [← mul_assoc, hpow_eq]
      _ ≤ (Real.sqrt (y * (4 - y)))⁻¹ * Real.exp (-r * y) :=
          mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le
      _ = Real.exp (-r * y) / Real.sqrt (y * (4 - y)) := by rw [div_eq_mul_inv, mul_comm]
  have hsub :
      ∫ y in (0 : ℝ)..4, y ^ (-(1 / 2 : ℝ)) * Real.exp (-r * y) =
        r ^ (-(1 / 2 : ℝ)) * ∫ η in (0 : ℝ)..(4 * r), η ^ (-(1 / 2 : ℝ)) * Real.exp (-η) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun η : ℝ ↦ η ^ (-(1 / 2 : ℝ)) * Real.exp (-η)) (a := (0 : ℝ)) (b := 4) hr_pos.ne'
    rw [mul_zero, smul_eq_mul, mul_comm r 4] at hcomp
    have hcongr :
        ∫ y in (0 : ℝ)..4, y ^ (-(1 / 2 : ℝ)) * Real.exp (-r * y) =
          r ^ (1 / 2 : ℝ) *
            ∫ y in (0 : ℝ)..4, (r * y) ^ (-(1 / 2 : ℝ)) * Real.exp (-(r * y)) := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [Real.mul_rpow hr_pos.le hy.1.le, neg_mul]
      have hrr : r ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero]
      calc y ^ (-(1 / 2 : ℝ)) * Real.exp (-(r * y))
          = (r ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ))) *
              (y ^ (-(1 / 2 : ℝ)) * Real.exp (-(r * y))) := by rw [hrr, one_mul]
        _ = r ^ (1 / 2 : ℝ) *
              (r ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ)) * Real.exp (-(r * y))) := by ring
    rw [hcongr, hcomp]
    have hr_pow : r ^ (1 / 2 : ℝ) * r⁻¹ = r ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr_pos]
      congr 1
      norm_num
    rw [← mul_assoc, hr_pow]
  have hmono :
      ∫ η in (0 : ℝ)..4, η ^ (-(1 / 2 : ℝ)) * Real.exp (-η) ≤
        ∫ η in (0 : ℝ)..(4 * r), η ^ (-(1 / 2 : ℝ)) * Real.exp (-η) := by
    have h_int_04 : IntervalIntegrable (fun η : ℝ ↦ η ^ (-(1 / 2 : ℝ)) * Real.exp (-η))
        volume 0 4 :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : -(1 : ℝ) < -(1 / 2))).mul_continuousOn
        (by fun_prop : Continuous fun η : ℝ ↦ Real.exp (-η)).continuousOn
    have h_int_4r : IntervalIntegrable (fun η : ℝ ↦ η ^ (-(1 / 2 : ℝ)) * Real.exp (-η))
        volume 4 (4 * r) :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : -(1 : ℝ) < -(1 / 2))).mul_continuousOn
        (by fun_prop : Continuous fun η : ℝ ↦ Real.exp (-η)).continuousOn
    have hnonneg : 0 ≤ ∫ η in (4 : ℝ)..(4 * r), η ^ (-(1 / 2 : ℝ)) * Real.exp (-η) :=
      intervalIntegral.integral_nonneg (by linarith) fun η hη ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [hη.1]) _) (Real.exp_pos _).le
    rw [← intervalIntegral.integral_add_adjacent_intervals h_int_04 h_int_4r]
    linarith
  calc (1 / 2 : ℝ) * (∫ η in (0 : ℝ)..4, η ^ (-(1 / 2 : ℝ)) * Real.exp (-η)) * r ^ (-(1 / 2 : ℝ))
      = (1 / 2 : ℝ) * (r ^ (-(1 / 2 : ℝ)) *
          ∫ η in (0 : ℝ)..4, η ^ (-(1 / 2 : ℝ)) * Real.exp (-η)) := by ring
    _ ≤ (1 / 2 : ℝ) * (r ^ (-(1 / 2 : ℝ)) *
          ∫ η in (0 : ℝ)..(4 * r), η ^ (-(1 / 2 : ℝ)) * Real.exp (-η)) := by gcongr
    _ = (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..4, y ^ (-(1 / 2 : ℝ)) * Real.exp (-r * y) := by rw [hsub]
    _ ≤ (GLaplace (r : ℂ)).re := hstep1

/-! ### Lemma `\ref{lem1}` (`exists_besselI_zero_two_mul_rhp_bound` and `lemma_one`) -/

/-- Right-half-plane Bessel decay bound `\eqref{2}`: there exists `α > 0` such that for all
`z : ℂ` with `0 ≤ z.re`,
`‖I_0(2z)‖ ≤ ‖exp(2z)‖ / max 1 (α * √‖z‖)`. -/
theorem exists_besselI_zero_two_mul_rhp_bound :
    ∃ α > 0, ∀ z : ℂ, 0 ≤ z.re →
      ‖Complex.besselI 0 (2 * z)‖ ≤ ‖Complex.exp (2 * z)‖ / max 1 (α * Real.sqrt ‖z‖) := by
  let α : ℝ := Real.sqrt Real.pi / 2 ^ (5 / 4 : ℝ)
  have hα : 0 < α := by positivity
  refine ⟨α, hα, fun z hz ↦ ?_⟩
  rcases le_or_gt (α * Real.sqrt ‖z‖) 1 with hsmall | hlarge
  · rw [max_eq_left hsmall, div_one]
    exact norm_besselI_zero_two_mul_le_exp hz
  · have hsqrt_pos : 0 < Real.sqrt ‖z‖ := by nlinarith
    have hznorm : 0 < ‖z‖ := Real.sqrt_pos.mp hsqrt_pos
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hznorm
    rw [max_eq_right hlarge.le, besselI_zero_two_mul_eq_div_pi_mul_GLaplace, norm_mul, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hG := norm_GLaplace_le_of_rhp hz hz_ne
    have hznorm_pow : ‖z‖ ^ (-(1 / 2 : ℝ)) = (Real.sqrt ‖z‖)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hznorm.le]
    have hconst : Real.pi⁻¹ * (2 ^ (5 / 4 : ℝ) * Real.sqrt Real.pi * ‖z‖ ^ (-(1 / 2 : ℝ))) =
        (α * Real.sqrt ‖z‖)⁻¹ := by
      let s : ℝ := Real.sqrt Real.pi
      let p : ℝ := (2 : ℝ) ^ (5 / 4 : ℝ)
      have hs_sq : s * s = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hα_eq : α = s / p := rfl
      change Real.pi⁻¹ * (p * s * ‖z‖ ^ (-(1 / 2 : ℝ))) = (α * Real.sqrt ‖z‖)⁻¹
      rw [hznorm_pow, hα_eq, mul_inv, inv_div, ← hs_sq, mul_inv]
      calc (s⁻¹ * s⁻¹) * (p * s * (Real.sqrt ‖z‖)⁻¹)
          = (s⁻¹ * s) * (p * s⁻¹ * (Real.sqrt ‖z‖)⁻¹) := by ring
        _ = 1 * (p * s⁻¹ * (Real.sqrt ‖z‖)⁻¹) := by rw [inv_mul_cancel₀ hs_ne]
        _ = p / s * (Real.sqrt ‖z‖)⁻¹ := by rw [one_mul, div_eq_mul_inv]
    calc Real.pi⁻¹ * ‖Complex.exp (2 * z)‖ * ‖GLaplace z‖
        ≤ Real.pi⁻¹ * ‖Complex.exp (2 * z)‖ *
            (2 ^ (5 / 4 : ℝ) * Real.sqrt Real.pi * ‖z‖ ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = ‖Complex.exp (2 * z)‖ *
            (Real.pi⁻¹ * (2 ^ (5 / 4 : ℝ) * Real.sqrt Real.pi * ‖z‖ ^ (-(1 / 2 : ℝ)))) := by ring
      _ = ‖Complex.exp (2 * z)‖ / (α * Real.sqrt ‖z‖) := by
          rw [hconst, div_eq_mul_inv]

/-- Lemma `\ref{lem1}` of `arXiv:2312.01190`: there exists an absolute constant `α > 0` such that
for every `z : ℂ`,
`‖H z‖ ≤ ‖exp (2 * z ^ (1 / 2))‖ / max 1 (α * ‖z‖ ^ (1 / 4))`. -/
theorem lemma_one :
    ∃ α > 0, ∀ z : ℂ,
      ‖H z‖ ≤ ‖Complex.exp (2 * z ^ ((1 / 2 : ℝ) : ℂ))‖ / max 1 (α * ‖z‖ ^ (1 / 4 : ℝ)) := by
  obtain ⟨α, hα, hbd⟩ := exists_besselI_zero_two_mul_rhp_bound
  refine ⟨α, hα, fun z ↦ ?_⟩
  let w : ℂ := z ^ ((1 / 2 : ℝ) : ℂ)
  have hw_sq : w ^ 2 = z := by
    dsimp [w]
    rw [show ((1 / 2 : ℝ) : ℂ) = ((2 : ℕ)⁻¹ : ℂ) by norm_num]
    exact Complex.cpow_nat_inv_pow z (by decide : 2 ≠ 0)
  have hw_re : 0 ≤ w.re := by
    dsimp [w]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [Complex.cpow_ofReal_re]
      refine mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) ?_
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · linarith [Complex.neg_pi_lt_arg z]
      · linarith [Complex.arg_le_pi z]
  have hsqrt_w : Real.sqrt ‖w‖ = ‖z‖ ^ (1 / 4 : ℝ) := by
    dsimp [w]
    rw [Complex.norm_cpow_real, Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg z)]
    congr 1
    norm_num
  have hH_eq : H z = Complex.besselI 0 (2 * w) := by
    rw [← hw_sq]
    exact H_sq_eq_besselI_zero w
  have hres := hbd w hw_re
  rwa [← hH_eq, hsqrt_w] at hres

end Papers.arxiv_2312_01190
