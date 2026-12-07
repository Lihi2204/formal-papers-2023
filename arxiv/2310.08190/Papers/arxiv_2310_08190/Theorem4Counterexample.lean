module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Rouleux, "Tunneling for a
   semi-classical magnetic Schr\"odinger operator with symmetries", arXiv:2310.08190 (v1),
   https://arxiv.org/abs/2310.08190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08190.Defs
public import Papers.arxiv_2310_08190.Example9

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample Construction for Theorem 4

This module constructs the gauge-transformed planar magnetic harmonic oscillator counterexample
used to witness all standing hypotheses and refute Theorem 4 of Michel Rouleux,
*Tunneling for a semi-classical magnetic Schrödinger operator with symmetries*
(`arXiv:2310.08190v1`), verified under standard Lean axioms.

* **Gauge transformation**: Adding the exact radial gauge $\nabla(5\|x\|^2) = 10x$ to `example9A`
  yields `thm4GaugePotential`, preserves `IsNonDegenerateMagneticWell` (`thm4_gauge_well`),
  produces normalized ground state `thm4GroundState` (`thm4_groundState`), and solves Eq. (12)
  globally via `thm4PhaseI` (`thm4_solves_eq8`).
* **Eikonal & exact Agmon distances**: Truncated radial Agmon weights `thm4Phi0`, `thm4Phi1`, and
  `thm4PhiA` satisfy global `IsEikonalSubsolution Set.univ`, exact eikonal equality on
  `Metric.ball 0 4`, and exact global $C^1$-path Agmon distance (`IsExactAgmonDistanceAt Set.univ`)
  at every point of `Metric.closedBall 0 3` (`thm4_phi0_isExactAgmonDistanceAt`,
  `thm4_phi1_isExactAgmonDistanceAt`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08190

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section GaugeCounterexample

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma hasFDerivAt_norm_ne_zero {x : R2} (hx : x ≠ 0) :
    HasFDerivAt (fun y : R2 ↦ ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
  have hd := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg y)])).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    real_inner_smul_left, Real.sqrt_sq (norm_nonneg x)]; field_simp [norm_ne_zero_iff.mpr hx]

private lemma gradient_norm_sq_mul (a : ℝ) (x : R2) :
    gradient (fun y : R2 ↦ a * ‖y‖ ^ 2) x = (2 * a) • x := by
  have hfd : HasFDerivAt (fun y : R2 ↦ a * ‖y‖ ^ 2) ((2 * a) • innerSL ℝ x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul a).congr_fderiv
      (by ext z; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)
  rw [gradient, hfd.fderiv, map_smul,
    show innerSL ℝ x = InnerProductSpace.toDual ℝ R2 x from rfl,
    (InnerProductSpace.toDual ℝ R2).symm_apply_apply]

/-- Gauge-transformed vector potential $A_{\mathrm{gauge}}(x) = A_{\mathrm{ex9}}(x) + 10x$
corresponding to the exact radial gauge $\chi(x) = 5\|x\|^2$. -/
def thm4GaugePotential (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  example9A x + (10 : ℝ) • x

/-- Function-level unfolding of `thm4GaugePotential`. -/
theorem thm4GaugePotential_def :
    thm4GaugePotential = fun x : EuclideanSpace ℝ (Fin 2) ↦ example9A x + (10 : ℝ) • x := by rfl

/-- Pointwise evaluation of `thm4GaugePotential`. -/
@[simp] theorem thm4GaugePotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    thm4GaugePotential x = example9A x + (10 : ℝ) • x := by rfl

/-- Imaginary phase $\Phi_I(x) = \frac{5}{2}\|x\|^2$ solving Eq. (12) globally for
`thm4GaugePotential`. -/
def thm4PhaseI (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (5 / 2 : ℝ) * ‖x‖ ^ 2

/-- Function-level unfolding of `thm4PhaseI`. -/
theorem thm4PhaseI_def :
    thm4PhaseI = fun x : EuclideanSpace ℝ (Fin 2) ↦ (5 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Pointwise evaluation of `thm4PhaseI`. -/
@[simp] theorem thm4PhaseI_apply (x : EuclideanSpace ℝ (Fin 2)) :
    thm4PhaseI x = (5 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Gauge-transformed normalized ground state $u_A(x) = e^{i 5\mu\|x\|^2 / h} u_{\mathrm{ex9}}(x)$
of `magSchrodingerOp h μ thm4GaugePotential example9V`. -/
def thm4GroundState (h μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * ((5 * μ * ‖x‖ ^ 2 / h : ℝ) : ℂ)) * example9GroundState h μ x

/-- Function-level unfolding of `thm4GroundState`. -/
theorem thm4GroundState_def (h μ : ℝ) :
    thm4GroundState h μ = fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * ((5 * μ * ‖x‖ ^ 2 / h : ℝ) : ℂ)) *
        example9GroundState h μ x := by rfl

/-- Pointwise evaluation of `thm4GroundState`. -/
@[simp] theorem thm4GroundState_apply (h μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    thm4GroundState h μ x =
      Complex.exp (Complex.I * ((5 * μ * ‖x‖ ^ 2 / h : ℝ) : ℂ)) *
        example9GroundState h μ x := by rfl

/-- Free ($\mu = 0$) normalized ground state $u_0(x) = u_{\mathrm{ex9}}(h, 0)(x)$ of
$-h^2\Delta + \|x\|^2$. -/
def thm4FreeGroundState (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ := example9GroundState h 0 x

/-- Function-level unfolding of `thm4FreeGroundState`. -/
theorem thm4FreeGroundState_def (h : ℝ) :
    thm4FreeGroundState h = fun x : EuclideanSpace ℝ (Fin 2) ↦ example9GroundState h 0 x := by rfl

/-- Pointwise evaluation of `thm4FreeGroundState`. -/
@[simp] theorem thm4FreeGroundState_apply (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    thm4FreeGroundState h x = example9GroundState h 0 x := by rfl

private def example9ALin' : R2 →L[ℝ] R2 := LinearMap.toContinuousLinearMap
  { toFun := example9A
    map_add' := fun x y ↦ by ext j; fin_cases j <;> simp [example9A_apply] <;> ring
    map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp [example9A_apply] <;> ring }

private def thm4GaugeLin : R2 →L[ℝ] R2 := example9ALin' + (10 : ℝ) • ContinuousLinearMap.id ℝ R2

private lemma thm4GaugePotential_eq_lin : thm4GaugePotential = thm4GaugeLin := by
  ext x j; simp [thm4GaugePotential_apply, thm4GaugeLin, example9ALin']

/-- Smoothness of `thm4GaugePotential`. -/
theorem thm4GaugePotential_contDiff : ContDiff ℝ ∞ thm4GaugePotential := by
  rw [thm4GaugePotential_eq_lin]; exact thm4GaugeLin.contDiff

/-- Pointwise squared Euclidean norm $\|A_{\mathrm{gauge}}(x)\|^2 = \frac{401}{4}\|x\|^2$. -/
theorem thm4GaugePotential_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖thm4GaugePotential x‖ ^ 2 = (401 / 4 : ℝ) * ‖x‖ ^ 2 := by
  rw [thm4GaugePotential_apply, norm_add_sq_real, example9A_norm_sq, real_inner_smul_right,
    inner_example9A_self, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]; ring

/-- `(x₀ = 0, ξ = 0)` is a non-degenerate magnetic well for `(example9V, thm4GaugePotential, μ)`.
-/
theorem thm4_gauge_well (μ : ℝ) :
    IsNonDegenerateMagneticWell Set.univ example9V thm4GaugePotential μ 0 := by
  rw [thm4GaugePotential_eq_lin]
  exact example9V_isNonDegenerateMagneticWell_of_linear thm4GaugeLin μ

private def gaugePhase (h μ : ℝ) (x : R2) : ℂ :=
  Complex.exp (Complex.I * ((5 * μ * ‖x‖ ^ 2 / h : ℝ) : ℂ))

/-- Smoothness of `thm4GroundState h μ`. -/
theorem thm4GroundState_contDiff (h μ : ℝ) : ContDiff ℝ ∞ (thm4GroundState h μ) :=
  (((Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const h)).const_smul Complex.I).cexp).mul
    (example9GroundState_contDiff h μ)

private lemma gaugePhase_norm (h μ : ℝ) (x : R2) : ‖gaugePhase h μ x‖ = 1 := by
  rw [gaugePhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma gaugePhase_mul_inv (h μ : ℝ) (x : R2) :
    gaugePhase h μ x * Complex.exp (-Complex.I * ((5 * μ * ‖x‖ ^ 2 / h : ℝ) : ℂ)) = 1 := by
  rw [gaugePhase, ← Complex.exp_add]; simp

private lemma fderiv_gaugePhase_mul {h : ℝ} (μ : ℝ) {f : R2 → ℂ} {x : R2}
    (hf : DifferentiableAt ℝ f x) (j : Fin 2) :
    fderiv ℝ (fun y ↦ gaugePhase h μ y * f y) x (EuclideanSpace.single j 1) =
      gaugePhase h μ x * (fderiv ℝ f x (EuclideanSpace.single j 1) +
        Complex.I * ((10 * μ / h * x j : ℝ) : ℂ) * f x) := by
  have hr : HasFDerivAt (fun y : R2 ↦ 5 * μ * ‖y‖ ^ 2 / h) ((10 * μ / h) • innerSL ℝ x) x :=
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (5 * μ / h)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp only; ring)).congr_fderiv (by
        ext z; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
          innerSL_apply_apply]; ring)
  have hgp : HasFDerivAt (gaugePhase h μ)
      (gaugePhase h μ x • (Complex.I • (Complex.ofRealCLM.comp ((10 * μ / h) • innerSL ℝ x))))
      x := (Complex.hasDerivAt_exp _).comp_hasFDerivAt x
        ((Complex.ofRealCLM.hasFDerivAt.comp x hr).const_mul Complex.I)
  rw [(hgp.fun_mul hf.hasFDerivAt).fderiv]; simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]; push_cast; ring

private lemma gauge_cancel_mul {h : ℝ} (hh : h ≠ 0) (μ aj xj : ℝ) (g0 g1 gp : ℂ) :
    (-Complex.I * (h : ℂ)) * (gp * (g1 + Complex.I * ((10 * μ / h * xj : ℝ) : ℂ) * g0)) -
        ((μ * (aj + 10 * xj) : ℝ) : ℂ) * (gp * g0) =
      gp * ((-Complex.I * (h : ℂ)) * g1 - ((μ * aj : ℝ) : ℂ) * g0) := by
  have hII : (-Complex.I * (h : ℂ)) * (Complex.I * ((10 * μ / h * xj : ℝ) : ℂ)) =
      ((10 * μ * xj : ℝ) : ℂ) := by
    rw [show (-Complex.I * (h : ℂ)) * (Complex.I * ((10 * μ / h * xj : ℝ) : ℂ)) = (-Complex.I *
      Complex.I) * (((h * (10 * μ / h * xj) : ℝ) : ℂ)) by push_cast; ring,
      show (-Complex.I * Complex.I : ℂ) = 1 by simp, one_mul]; congr 1; field_simp [hh]
  push_cast at hII ⊢; linear_combination gp * g0 * hII

private lemma magMomentum_gauge_local {h : ℝ} (hh : h ≠ 0) (μ : ℝ) {f : R2 → ℂ} {x : R2}
    (hf : DifferentiableAt ℝ f x) :
    magMomentum h μ thm4GaugePotential (fun y ↦ gaugePhase h μ y * f y) x =
      gaugePhase h μ x • magMomentum h μ example9A f x := by
  ext j; simp only [magMomentum_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
    thm4GaugePotential_apply, PiLp.add_apply, fderiv_gaugePhase_mul μ hf j]
  exact gauge_cancel_mul hh μ (example9A x j) (x j) (f x)
    (fderiv ℝ f x (EuclideanSpace.single j 1)) (gaugePhase h μ x)

private lemma magSchrodingerOp_gauge_local {h : ℝ} (hh : h ≠ 0) (μ : ℝ) {f : R2 → ℂ}
    (hf : ContDiff ℝ 2 f) (x : R2) :
    magSchrodingerOp h μ thm4GaugePotential example9V (fun y ↦ gaugePhase h μ y * f y) x =
      gaugePhase h μ x * magSchrodingerOp h μ example9A example9V f x := by
  have hfd_f : ∀ y : R2, DifferentiableAt ℝ f y := fun y ↦ hf.differentiable (by norm_num) y
  have hmom_eq : ∀ y j, magMomentum h μ thm4GaugePotential (fun z ↦ gaugePhase h μ z * f z) y j =
      gaugePhase h μ y * magMomentum h μ example9A f y j := fun y j ↦ by
    rw [magMomentum_gauge_local hh μ (hfd_f y), PiLp.smul_apply, smul_eq_mul]
  have hmom_diff : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ magMomentum h μ example9A f y j) x :=
    fun j ↦ by
      have heq : (fun y ↦ magMomentum h μ example9A f y j) = fun y ↦ (-Complex.I * (h : ℂ)) *
          fderiv ℝ f y (EuclideanSpace.single j 1) - ((μ * example9A y j : ℝ) : ℂ) * f y :=
        funext fun y ↦ by rw [magMomentum_apply, WithLp.ofLp_toLp]
      rw [heq]
      have hf1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x :=
        ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
          (hf.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero x
      have hAj : DifferentiableAt ℝ (fun y ↦ example9A y j) x :=
        (EuclideanSpace.proj j : R2 →L[ℝ] ℝ).differentiableAt.comp x
          (example9ALin'.differentiableAt (x := x))
      exact (hf1.const_mul _).sub
        ((Complex.ofRealCLM.differentiableAt.comp x (hAj.const_mul μ)).mul (hfd_f x))
  rw [magSchrodingerOp_apply, magSchrodingerOp_apply]
  have hterm : ∀ j : Fin 2, (-Complex.I * (h : ℂ)) * fderiv ℝ (fun y ↦
          magMomentum h μ thm4GaugePotential (fun z ↦ gaugePhase h μ z * f z) y j) x
          (EuclideanSpace.single j 1) - ((μ * thm4GaugePotential x j : ℝ) : ℂ) *
          magMomentum h μ thm4GaugePotential (fun z ↦ gaugePhase h μ z * f z) x j =
        gaugePhase h μ x * ((-Complex.I * (h : ℂ)) * fderiv ℝ (fun y ↦
            magMomentum h μ example9A f y j) x (EuclideanSpace.single j 1) -
          ((μ * example9A x j : ℝ) : ℂ) * magMomentum h μ example9A f x j) := fun j ↦ by
    rw [show (fun y ↦ magMomentum h μ thm4GaugePotential (fun z ↦ gaugePhase h μ z * f z) y j) =
      fun y ↦ gaugePhase h μ y * magMomentum h μ example9A f y j from funext (hmom_eq · j),
      fderiv_gaugePhase_mul μ (hmom_diff j) j, hmom_eq x j, thm4GaugePotential_apply,
      PiLp.add_apply]
    exact gauge_cancel_mul hh μ (example9A x j) (x j) (magMomentum h μ example9A f x j)
      (fderiv ℝ (fun y ↦ magMomentum h μ example9A f y j) x (EuclideanSpace.single j 1))
      (gaugePhase h μ x)
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- For `h > 0` and any `μ : ℝ`, `(2 * example9ExpCoeff μ * h, thm4GroundState h μ)` is a
normalized non-degenerate whole-space ground state of `magSchrodingerOp h μ thm4GaugePotential
example9V`. -/
theorem thm4_groundState {h : ℝ} (hh : 0 < h) (μ : ℝ) :
    IsNormalizedWholeSpaceGroundState h μ thm4GaugePotential example9V
      (2 * example9ExpCoeff μ * h) (thm4GroundState h μ) := by
  have hex9 := example9_groundState hh μ; rw [isNormalizedWholeSpaceGroundState_iff] at hex9 ⊢
  rcases hex9 with ⟨hu_cd, hu_int, hu_norm, hu_eig, hu_var⟩
  have hfn : thm4GroundState h μ = fun x ↦ gaugePhase h μ x * example9GroundState h μ x := rfl
  have hnorm_pt : ∀ x : R2, ‖thm4GroundState h μ x‖ ^ 2 = ‖example9GroundState h μ x‖ ^ 2 :=
    fun x ↦ by rw [hfn, norm_mul, gaugePhase_norm, one_mul]
  refine ⟨thm4GroundState_contDiff h μ,
    by simpa only [hnorm_pt] using hu_int, by simpa only [hnorm_pt] using hu_norm, fun x ↦ by
      rw [hfn, magSchrodingerOp_gauge_local hh.ne' μ (hu_cd.of_le (by simp)) x, hu_eig x]
      ring, fun w hw hw2 hm2 hV2 ↦ ?_⟩
  let gp_inv : R2 → ℂ := fun y ↦ Complex.exp (-Complex.I * ((5 * μ * ‖y‖ ^ 2 / h : ℝ) : ℂ))
  let w₀ : R2 → ℂ := fun y ↦ gp_inv y * w y
  have hgp_inv_cd : ContDiff ℝ ∞ gp_inv := ((Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const h)).const_smul (-Complex.I)).cexp
  have hw₀_cd : ContDiff ℝ 2 w₀ := (hgp_inv_cd.of_le (by simp)).mul hw
  have hw_eq : w = fun y ↦ gaugePhase h μ y * w₀ y := by
    ext y; dsimp only [w₀, gp_inv]; rw [← mul_assoc, gaugePhase_mul_inv, one_mul]
  have hgp_inv_norm : ∀ y : R2, ‖gp_inv y‖ = 1 := fun y ↦ by
    dsimp only [gp_inv]; rw [show -Complex.I * ((5 * μ * ‖y‖ ^ 2 / h : ℝ) : ℂ) =
      ((-(5 * μ * ‖y‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hw₀_norm : ∀ y : R2, ‖w₀ y‖ ^ 2 = ‖w y‖ ^ 2 :=
    fun y ↦ by dsimp only [w₀]; rw [norm_mul, hgp_inv_norm, one_mul]
  have hm₀_norm : ∀ y : R2, ‖magMomentum h μ example9A w₀ y‖ ^ 2 =
      ‖magMomentum h μ thm4GaugePotential w y‖ ^ 2 := fun y ↦ by
    have heq := magMomentum_gauge_local hh.ne' μ (hw₀_cd.differentiable (by norm_num) y)
    rw [← hw_eq] at heq; rw [heq, norm_smul, gaugePhase_norm, one_mul]
  obtain ⟨hineq, huniq⟩ := hu_var w₀ hw₀_cd (by simpa only [hw₀_norm] using hw2)
    (by simpa only [hm₀_norm] using hm2) (by simpa only [hw₀_norm] using hV2)
  simp only [hw₀_norm, hm₀_norm] at hineq huniq; refine ⟨hineq, fun heq ↦ ?_⟩
  obtain ⟨c, hc⟩ := huniq heq; refine ⟨c, fun x ↦ by
    rw [congrFun hw_eq x, hc x]; dsimp only [gaugePhase]; rw [thm4GroundState_apply]; ring⟩

/-- For `h > 0` and any `μ : ℝ`, `(2 * h, thm4FreeGroundState h)` is a normalized non-degenerate
whole-space ground state of the magnetic-free operator `magSchrodingerOp h μ 0 example9V`. -/
theorem thm4_freeGroundState {h : ℝ} (hh : 0 < h) (μ : ℝ) :
    IsNormalizedWholeSpaceGroundState h μ 0 example9V (2 * h) (thm4FreeGroundState h) := by
  have hex0 := example9_groundState hh 0; rw [example9ExpCoeff_zero, mul_one] at hex0
  have hmom : ∀ (w : R2 → ℂ) (x : R2), magMomentum h μ 0 w x = magMomentum h 0 example9A w x :=
    fun w x ↦ by ext j; simp [magMomentum_apply]
  have hop : ∀ (w : R2 → ℂ) (x : R2),
      magSchrodingerOp h μ 0 example9V w x = magSchrodingerOp h 0 example9A example9V w x :=
    fun w x ↦ by
      simp only [magSchrodingerOp_apply, Pi.zero_apply, PiLp.zero_apply, mul_zero,
        Complex.ofReal_zero, zero_mul, sub_zero]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show (fun y ↦ magMomentum h μ 0 w y j) = fun y ↦ magMomentum h 0 example9A w y j from
          funext fun y ↦ congrArg (· j) (hmom w y)]
  rw [isNormalizedWholeSpaceGroundState_iff] at hex0 ⊢
  simpa only [thm4FreeGroundState_def, hop, hmom] using hex0

/-- Global exact solution of Eq. (12) (`SolvesCurrentPhaseOrthogonality`) on `ℝ²` for
`thm4GaugePotential`, `thm4GroundState`, `thm4FreeGroundState`, and `thm4PhaseI`. -/
theorem thm4_solves_eq8 {h : ℝ} (hh : 0 < h) (μ : ℝ) :
    SolvesCurrentPhaseOrthogonality Set.univ thm4GaugePotential
      (fun x ↦ thm4GroundState h μ x / thm4FreeGroundState h x) thm4PhaseI := by
  rw [solvesCurrentPhaseOrthogonality_iff]; intro x _
  let c : ℝ := example9ExpCoeff μ; let θ : R2 → ℝ := fun y ↦ 5 * μ * ‖y‖ ^ 2 / h
  let r : R2 → ℝ := fun y ↦ (Real.sqrt (c / (Real.pi * h)) / Real.sqrt (1 / (Real.pi * h))) *
    Real.exp (-(c - 1) * ‖y‖ ^ 2 / (2 * h))
  have hu_polar : (fun y ↦ thm4GroundState h μ y / thm4FreeGroundState h y) =
      fun y ↦ (r y : ℂ) * Complex.exp (Complex.I * (θ y : ℂ)) := by
    ext y; simp only [thm4GroundState_apply, thm4FreeGroundState_apply, example9GroundState_apply,
      example9ExpCoeff_zero]
    have hexp : Real.exp (-(c - 1) * ‖y‖ ^ 2 / (2 * h)) =
        Real.exp (-c * ‖y‖ ^ 2 / (2 * h)) / Real.exp (-1 * ‖y‖ ^ 2 / (2 * h)) := by
      rw [← Real.exp_sub]; congr 1; field_simp [hh.ne']; ring
    have hr_eq : (r y : ℂ) =
        ((Real.sqrt (c / (Real.pi * h)) * Real.exp (-c * ‖y‖ ^ 2 / (2 * h)) : ℝ) : ℂ) /
          ((Real.sqrt (1 / (Real.pi * h)) * Real.exp (-1 * ‖y‖ ^ 2 / (2 * h)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div]; congr 1; dsimp only [r]; rw [hexp]; ring
    dsimp only [θ, c]; rw [hr_eq]; ring
  have hr_diff : DifferentiableAt ℝ r x := (contDiff_const.mul
    (((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const (2 * h)).exp :
      ContDiff ℝ ∞ _)).differentiable (by simp) x
  have hθ_diff : DifferentiableAt ℝ θ x :=
    (((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const h :
      ContDiff ℝ ∞ _)).differentiable (by simp) x
  rw [quantumCurrent_polar hu_polar hr_diff hθ_diff]
  have hgrad2θ : gradient (fun y : R2 ↦ 2 * θ y) x = (20 * μ / h) • x := by
    rw [show (fun y : R2 ↦ 2 * θ y) = fun y : R2 ↦ (10 * μ / h) * ‖y‖ ^ 2 from by
      ext y; dsimp only [θ]; ring, gradient_norm_sq_mul]; congr 1; ring
  have hgradPhi : gradient thm4PhaseI x = (5 : ℝ) • x := by
    rw [thm4PhaseI_def, gradient_norm_sq_mul]; norm_num
  have hperp : ⟪x, example9A x⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_example9A_self x
  rw [hgrad2θ, hgradPhi, thm4GaugePotential_apply, smul_smul, show (2 : ℝ) • (5 : ℝ) • x -
    (example9A x + (10 : ℝ) • x) = -example9A x by
      rw [smul_smul, show (2 : ℝ) * 5 = 10 by norm_num]; abel,
    real_inner_smul_left, inner_neg_right, hperp, neg_zero, mul_zero]

end GaugeCounterexample

section TruncatedAndExactAgmon

private def radialTruncatedAgmon (g : ℝ → ℝ) (x : R2) : ℝ := ∫ t in (0 : ℝ)..min ‖x‖ 4, g t

private lemma radialTruncatedAgmon_lipschitz {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ t, 0 ≤ g t) {K : ℝ≥0} (hg_bdd : ∀ t ∈ Icc (0 : ℝ) 4, g t ≤ K) :
    LipschitzOnWith K (radialTruncatedAgmon g) Set.univ := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x _ y _
  let a : ℝ := min ‖x‖ 4; let b : ℝ := min ‖y‖ 4
  have hdiff : radialTruncatedAgmon g x - radialTruncatedAgmon g y = ∫ t in b..a, g t := by
    have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 b) (hg_cont.intervalIntegrable b a)
    change (∫ t in (0 : ℝ)..a, g t) - ∫ t in (0 : ℝ)..b, g t = _; linarith
  have hab_norm : |∫ t in b..a, g t| ≤ (K : ℝ) * |a - b| := by
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := b) (b := a)
        (C := (K : ℝ)) fun t ht ↦ by
          rw [Real.norm_of_nonneg (hg_nn t), uIoc_eq_union] at *
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hg_bdd t
            ⟨(le_min (by positivity) (by norm_num)).trans h1.le, h2.trans (min_le_right _ _)⟩
  have hmin : |a - b| ≤ |‖x‖ - ‖y‖| := by
    rcases le_total ‖x‖ 4 with hx | hx <;> rcases le_total ‖y‖ 4 with hy | hy
    · simp [a, b, hx, hy]
    · simp only [a, b, min_eq_left hx, min_eq_right hy]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · simp only [a, b, min_eq_right hx, min_eq_left hy]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · simp [a, b, hx, hy]
  rw [Real.dist_eq, hdiff]
  exact hab_norm.trans ((mul_le_mul_of_nonneg_left hmin K.coe_nonneg).trans
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) K.coe_nonneg))

private lemma radialTruncatedAgmon_eq_zero_of_forall {g : ℝ → ℝ} {x : R2}
    (h0 : ∀ t ∈ Icc (0 : ℝ) ‖x‖, g t = 0) : radialTruncatedAgmon g x = 0 := by
  rw [radialTruncatedAgmon, intervalIntegral.integral_of_le
    (le_min (norm_nonneg x) (by norm_num))]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
    h0 t ⟨ht.1.le, ht.2.trans (min_le_left _ _)⟩

private lemma radialTruncatedAgmon_gradient_ball_ne_zero {g : ℝ → ℝ} (hg_cont : Continuous g)
    {x : R2} (hx0 : x ≠ 0) (hx4 : ‖x‖ < 4) :
    gradient (radialTruncatedAgmon g) x = g ‖x‖ • (‖x‖⁻¹ • x) := by
  let ψ : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, g t
  have hψ := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 ‖x‖)
    (hg_cont.stronglyMeasurableAtFilter volume (𝓝 ‖x‖)) hg_cont.continuousAt
  have hev : radialTruncatedAgmon g =ᶠ[𝓝 x] fun y : R2 ↦ ψ ‖y‖ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx4)] with y hy
    simp only [radialTruncatedAgmon, ψ, min_eq_left (mem_ball_zero_iff.mp hy).le]
  have hfd : HasFDerivAt (radialTruncatedAgmon g) (innerSL ℝ (g ‖x‖ • (‖x‖⁻¹ • x))) x :=
    ((hψ.comp_hasFDerivAt x
      (hasFDerivAt_norm_ne_zero hx0)).congr_of_eventuallyEq hev).congr_fderiv
      (by ext z; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left])
  rw [gradient, hfd.fderiv]
  rw [show innerSL ℝ (g ‖x‖ • (‖x‖⁻¹ • x)) =
    InnerProductSpace.toDual ℝ R2 (g ‖x‖ • (‖x‖⁻¹ • x)) from rfl]
  exact (InnerProductSpace.toDual ℝ R2).symm_apply_apply _

private lemma radialTruncatedAgmon_norm_gradient_ball {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ t, 0 ≤ g t) (hg_zero : ∃ r₀ > 0, ∀ t ∈ Icc (0 : ℝ) r₀, g t = 0)
    {x : R2} (hx : ‖x‖ < 4) : ‖gradient (radialTruncatedAgmon g) x‖ ^ 2 = g ‖x‖ ^ 2 := by
  by_cases hx0 : x = 0
  · subst hx0; obtain ⟨r₀, hr₀, hg0⟩ := hg_zero
    have hev : radialTruncatedAgmon g =ᶠ[𝓝 (0 : R2)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀)] with y hy
      exact radialTruncatedAgmon_eq_zero_of_forall fun t ht ↦
        hg0 t ⟨ht.1, ht.2.trans (mem_ball_zero_iff.mp hy).le⟩
    rw [hev.gradient_eq, gradient_fun_const, norm_zero, zero_pow two_ne_zero,
      hg0 0 ⟨le_rfl, hr₀.le⟩, zero_pow two_ne_zero]
  · rw [radialTruncatedAgmon_gradient_ball_ne_zero hg_cont hx0 hx, norm_smul, norm_smul,
      Real.norm_of_nonneg (hg_nn _), Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0), mul_one]

private lemma radialTruncatedAgmon_isEikonalSubsolution {g : ℝ → ℝ} {W : R2 → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) {K : ℝ≥0}
    (hg_bdd : ∀ t ∈ Icc (0 : ℝ) 4, g t ≤ K) (hW_eq : ∀ x : R2, g ‖x‖ ^ 2 = max (W x) 0)
    (hW_zero : ∀ x : R2, W x ≤ 0 → ∀ t ∈ Icc (0 : ℝ) ‖x‖, g t = 0)
    (hg_zero : ∃ r₀ > 0, ∀ t ∈ Icc (0 : ℝ) r₀, g t = 0) :
    IsEikonalSubsolution Set.univ W (radialTruncatedAgmon g) ∧
      ∀ x ∈ Metric.ball (0 : R2) 4, ‖gradient (radialTruncatedAgmon g) x‖ ^ 2 = max (W x) 0 := by
  have hlip := radialTruncatedAgmon_lipschitz hg_cont hg_nn hg_bdd
  refine ⟨isEikonalSubsolution_iff.mpr ⟨⟨K, hlip⟩, hlip.continuousOn.mono (by simp),
    fun x _ ↦ intervalIntegral.integral_nonneg (le_min (norm_nonneg x) (by norm_num))
      fun t _ ↦ hg_nn t,
    fun x hx ↦ radialTruncatedAgmon_eq_zero_of_forall (hW_zero x (mem_agmonSublevelSet.mp hx).2),
    ?_⟩, fun x hx ↦ by rw [radialTruncatedAgmon_norm_gradient_ball hg_cont hg_nn hg_zero
      (mem_ball_zero_iff.mp hx), hW_eq]⟩
  rw [Measure.restrict_univ]
  have hae : ∀ᵐ x : R2 ∂volume, x ∉ sphere (0 : R2) 4 := by
    rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using
      Measure.addHaar_sphere volume (0 : R2) 4
  refine hae.mono fun x hx ↦ ?_
  rcases lt_or_gt_of_ne (fun h4 ↦ hx (by simpa [mem_sphere_zero_iff_norm] using h4)) with
    hlt | hgt
  · rw [radialTruncatedAgmon_norm_gradient_ball hg_cont hg_nn hg_zero hlt, hW_eq]
  · have hev : radialTruncatedAgmon g =ᶠ[𝓝 x] fun _ ↦ ∫ t in (0 : ℝ)..4, g t := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
      simp only [radialTruncatedAgmon, min_eq_right (le_of_lt hy)]
    rw [hev.gradient_eq, gradient_fun_const, norm_zero, zero_pow two_ne_zero]
    exact le_max_right _ _

private lemma continuousOn_deriv_of_contDiffOn {γ : ℝ → R2} {U : Set ℝ} {a b : ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 1 γ U) (hIU : Icc a b ⊆ U) :
    ContinuousOn (deriv γ) (Icc a b) := fun t ht ↦ by
  have htU := hIU ht
  have hfd_c := ((hγ.contDiffAt (hU.mem_nhds htU)).fderiv_right (m := 0) (by simp)).continuousAt
  have hder : deriv γ =ᶠ[𝓝 t] fun s ↦ fderiv ℝ γ s 1 :=
    eventually_of_mem (hU.mem_nhds htU) fun s hs ↦
      ((hγ.contDiffAt (hU.mem_nhds hs)).differentiableAt one_ne_zero).hasFDerivAt.hasDerivAt.deriv
  exact ((hfd_c.clm_apply continuousAt_const).congr_of_eventuallyEq
    hder.symm).continuousWithinAt

private lemma radialTruncatedAgmon_isExactAgmonDistanceAt {g : ℝ → ℝ} {W : R2 → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) (hW_eq : ∀ y : R2, g ‖y‖ ^ 2 = max (W y) 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hg_zero_on : ∀ t ∈ Icc (0 : ℝ) r₀, g t = 0)
    (hW_sub : ∀ y : R2, W y ≤ 0 ↔ ‖y‖ ≤ r₀) {x : R2} (hx4 : ‖x‖ ≤ 4) :
    IsExactAgmonDistanceAt Set.univ W (radialTruncatedAgmon g) x := by
  let ψ : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, g t
  have hψ_deriv (r : ℝ) : HasDerivAt ψ (g r) r :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hg_cont.continuousAt
  have hψ_zero {r : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) : ψ r = 0 := by
    rw [show ψ r = ∫ t in (0 : ℝ)..r, g t from rfl, intervalIntegral.integral_of_le hr0]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hg_zero_on t ⟨ht.1.le, ht.2.trans hrr₀⟩
  have hΦ_eq : radialTruncatedAgmon g x = ψ ‖x‖ := by
    simp only [radialTruncatedAgmon, min_eq_left hx4, ψ]
  have hlen_eq (γ : ℝ → R2) : agmonPathLength W γ = ∫ t in (0 : ℝ)..1, g ‖γ t‖ * ‖deriv γ t‖ := by
    rw [agmonPathLength_apply]; congr 1 with t
    rw [← hW_eq (γ t), Real.sqrt_sq (hg_nn _)]
  rw [isExactAgmonDistanceAt_iff]
  by_cases hxr₀ : ‖x‖ ≤ r₀
  · have hΦ0 : radialTruncatedAgmon g x = 0 := hΦ_eq ▸ hψ_zero (norm_nonneg x) hxr₀
    refine ⟨fun γ _ _ _ _ ↦ ?_, fun ε hε ↦ ⟨fun _ ↦ x, ⟨Set.univ, isOpen_univ, subset_univ _,
      contDiffOn_const⟩, fun _ _ ↦ mem_univ _, mem_agmonSublevelSet.mpr ⟨mem_univ _,
      (hW_sub x).mpr hxr₀⟩, rfl, ?_⟩⟩
    · rw [hΦ0, hlen_eq]
      exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦
        mul_nonneg (hg_nn _) (norm_nonneg _)
    · rw [hlen_eq]; simp only [deriv_const', norm_zero, mul_zero, intervalIntegral.integral_zero]
      linarith
  · push Not at hxr₀
    refine ⟨fun γ ⟨U, hU, hIU, hγ⟩ _ hγ0 hγ1 ↦ ?_, fun ε hε ↦ ?_⟩
    · have hγ0_le : ‖γ 0‖ ≤ r₀ := (hW_sub (γ 0)).mp (mem_agmonSublevelSet.mp hγ0).2
      have hγ_cont : ContinuousOn γ (Icc 0 1) := hγ.continuousOn.mono hIU
      let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ‖γ t‖ ≤ r₀}
      have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0_le⟩
      have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
      have hS_cl : IsClosed S :=
        hγ_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      let s₀ : ℝ := sSup S
      have hs₀_mem : s₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
      have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀_mem.1.2 fun h1 ↦ by
        have := hs₀_mem.2; rw [h1, hγ1] at this; linarith
      have hs₀_eq : ‖γ s₀‖ = r₀ := by
        refine le_antisymm hs₀_mem.2 (not_lt.mp fun hlt ↦ ?_)
        have hcont : ContinuousWithinAt (fun t ↦ ‖γ t‖) (Icc 0 1) s₀ :=
          (hγ_cont s₀ hs₀_mem.1).norm
        have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] s₀, ‖γ t‖ < r₀ :=
          hcont (Iio_mem_nhds hlt)
        obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp hev
        let t₁ := min (s₀ + δ / 2) 1
        have ht₁_mem : t₁ ∈ Icc (0 : ℝ) 1 :=
          ⟨le_min (by linarith [hs₀_mem.1.1, hδ]) zero_le_one, min_le_right _ _⟩
        have ht₁_dist : t₁ ∈ ball s₀ δ := by
          rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_lt]
          constructor <;> linarith [le_min (by linarith : s₀ ≤ s₀ + δ / 2) hs₀_lt1.le,
            min_le_left (s₀ + δ / 2) 1]
        have ht₁_S : t₁ ∈ S := ⟨ht₁_mem, le_of_lt (hδ_lt ⟨ht₁_dist, ht₁_mem⟩)⟩
        have ht₁_le := le_csSup hS_bdd ht₁_S
        have : s₀ < t₁ := lt_min (by linarith) hs₀_lt1
        linarith
      have hge_r₀ : ∀ t ∈ Icc s₀ 1, r₀ ≤ ‖γ t‖ := fun t ⟨ht1, ht2⟩ ↦ by
        rcases eq_or_lt_of_le ht1 with rfl | hgt
        · exact hs₀_eq.ge
        · exact le_of_not_ge fun hle ↦ not_le_of_gt hgt
            (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hgt.le, ht2⟩, hle⟩)
      let F : ℝ → ℝ := fun t ↦ ψ ‖γ t‖
      let f : ℝ → ℝ := fun t ↦ g ‖γ t‖ * ⟪‖γ t‖⁻¹ • γ t, deriv γ t⟫_ℝ
      have hγ_cd : ∀ t ∈ Icc s₀ 1, t ∈ U ∧ γ t ≠ 0 ∧ DifferentiableAt ℝ γ t := fun t ht ↦ by
        have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hs₀_mem.1.1.trans ht.1, ht.2⟩
        have hne : γ t ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hr₀ (hge_r₀ t ht)).ne'
        exact ⟨hIU ht01, hne, (hγ.contDiffAt (hU.mem_nhds (hIU ht01))).differentiableAt one_ne_zero⟩
      have hF_deriv : ∀ t ∈ Icc s₀ 1, HasDerivAt F (f t) t := fun t ht ↦ by
        obtain ⟨_, hne, hdiff⟩ := hγ_cd t ht
        have hn : HasDerivAt (fun s ↦ ‖γ s‖) ⟪‖γ t‖⁻¹ • γ t, deriv γ t⟫_ℝ t := by
          simpa only [Function.comp_def, innerSL_apply_apply] using
            (hasFDerivAt_norm_ne_zero hne).comp_hasDerivAt t hdiff.hasDerivAt
        exact (hψ_deriv ‖γ t‖).comp t hn
      have hU_sub : Icc s₀ 1 ⊆ Icc 0 1 := fun _ ht ↦ ⟨hs₀_mem.1.1.trans ht.1, ht.2⟩
      have hγ_sub := hγ_cont.mono hU_sub
      have hd_s₀ : ContinuousOn (deriv γ) (Icc s₀ 1) :=
        continuousOn_deriv_of_contDiffOn hU hγ (hU_sub.trans hIU)
      have hf_cont : ContinuousOn f (Icc s₀ 1) := by
        have hunit_cont : ContinuousOn (fun t ↦ ‖γ t‖⁻¹ • γ t) (Icc s₀ 1) :=
          (hγ_sub.norm.inv₀ fun t ht ↦ norm_ne_zero_iff.mpr (hγ_cd t ht).2.1).smul hγ_sub
        exact (hg_cont.comp_continuousOn hγ_sub.norm).mul (hunit_cont.inner hd_s₀)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hF_deriv t (by simpa [uIcc_of_le hs₀_lt1.le] using ht))
        (hf_cont.intervalIntegrable_of_Icc hs₀_lt1.le)
      have hF1 : F 1 = radialTruncatedAgmon g x := by simp only [F, hγ1, hΦ_eq]
      have hFs₀ : F s₀ = 0 := by simp only [F, hs₀_eq, hψ_zero hr₀.le le_rfl]
      rw [hF1, hFs₀, sub_zero] at hftc
      have hle_s₀1 : ∫ t in s₀..1, f t ≤ ∫ t in s₀..1, g ‖γ t‖ * ‖deriv γ t‖ := by
        have hg_int : IntervalIntegrable (fun t ↦ g ‖γ t‖ * ‖deriv γ t‖) volume s₀ 1 :=
          ((hg_cont.comp_continuousOn hγ_sub.norm).mul hd_s₀.norm).intervalIntegrable_of_Icc
            hs₀_lt1.le
        refine intervalIntegral.integral_mono_on hs₀_lt1.le
          (hf_cont.intervalIntegrable_of_Icc hs₀_lt1.le) hg_int fun t ht ↦ ?_
        dsimp only [f]
        refine mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans_eq ?_) (hg_nn _)
        have hn1 : ‖‖γ t‖⁻¹ • γ t‖ = 1 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hγ_cd t ht).2.1)]
        rw [hn1, one_mul]
      have hle_01 : ∫ t in s₀..1, g ‖γ t‖ * ‖deriv γ t‖ ≤
          ∫ t in (0 : ℝ)..1, g ‖γ t‖ * ‖deriv γ t‖ := by
        have hd_01 : ContinuousOn (deriv γ) (Icc 0 1) :=
          continuousOn_deriv_of_contDiffOn hU hγ hIU
        have h01_int : IntervalIntegrable (fun t ↦ g ‖γ t‖ * ‖deriv γ t‖) volume 0 1 :=
          ((hg_cont.comp_continuousOn hγ_cont.norm).mul hd_01.norm).intervalIntegrable_of_Icc
            zero_le_one
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (h01_int.mono_set (uIcc_subset_uIcc_left
            (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs₀_mem.1)))
          (h01_int.mono_set (uIcc_subset_uIcc_right
            (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs₀_mem.1)))
        have hnn0 : 0 ≤ ∫ t in (0 : ℝ)..s₀, g ‖γ t‖ * ‖deriv γ t‖ :=
          intervalIntegral.integral_nonneg hs₀_mem.1.1 fun _ _ ↦
            mul_nonneg (hg_nn _) (norm_nonneg _)
        linarith
      rw [hlen_eq, ← hftc]; exact hle_s₀1.trans hle_01
    · let L : ℝ := ‖x‖ - r₀
      have hL_pos : 0 < L := sub_pos.mpr hxr₀
      have hx_pos : 0 < ‖x‖ := hr₀.trans hxr₀
      let γ : ℝ → R2 := fun t ↦ ((L * t + r₀) / ‖x‖) • x
      have hγ_cd : ContDiff ℝ 1 γ :=
        ((((contDiff_const.mul contDiff_id).add contDiff_const).div_const ‖x‖).smul contDiff_const)
      have hγ0 : γ 0 ∈ agmonSublevelSet Set.univ W := by
        refine mem_agmonSublevelSet.mpr ⟨mem_univ _, (hW_sub (γ 0)).mpr ?_⟩
        simp only [γ, mul_zero, zero_add, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hr₀.le hx_pos.le)]
        rw [div_mul_cancel₀ _ hx_pos.ne']
      have hγ1 : γ 1 = x := by
        simp only [γ, mul_one, L, sub_add_cancel, div_self hx_pos.ne', one_smul]
      have hderiv (t : ℝ) : HasDerivAt γ ((L / ‖x‖) • x) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (L * s + r₀) / ‖x‖) (L / ‖x‖) t := by
          simpa using (((hasDerivAt_id t).const_mul L).add_const r₀).div_const ‖x‖
        exact h1.smul_const x
      have hlen : agmonPathLength W γ = radialTruncatedAgmon g x := by
        rw [hlen_eq]
        have hpt : ∀ t ∈ uIcc (0 : ℝ) 1, g ‖γ t‖ * ‖deriv γ t‖ = g (L * t + r₀) * L := by
          intro t ht; rw [uIcc_of_le zero_le_one] at ht
          have hpos_t : 0 ≤ L * t + r₀ := add_nonneg (mul_nonneg hL_pos.le ht.1) hr₀.le
          have hnorm : ‖γ t‖ = L * t + r₀ := by
            simp only [γ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hpos_t hx_pos.le)]
            exact div_mul_cancel₀ _ hx_pos.ne'
          have hder : ‖deriv γ t‖ = L := by
            rw [(hderiv t).deriv, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg hL_pos.le hx_pos.le)]
            exact div_mul_cancel₀ _ hx_pos.ne'
          rw [hnorm, hder]
        have hint_g : IntervalIntegrable (fun t ↦ g (L * t + r₀) * L) volume 0 1 :=
          ((hg_cont.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
            continuous_const).intervalIntegrable 0 1
        have hcomp : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ ψ (L * s + r₀))
            (g (L * t + r₀) * L) t := fun t _ ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ L * s + r₀) L t := by
            simpa using (((hasDerivAt_id t).const_mul L).add_const r₀)
          simpa only [Function.comp_def] using (hψ_deriv (L * t + r₀)).comp t hlin
        rw [intervalIntegral.integral_congr hpt,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint_g]
        simp only [mul_one, mul_zero, zero_add, L, sub_add_cancel, hψ_zero hr₀.le le_rfl,
          sub_zero, hΦ_eq]
      exact ⟨γ, ⟨Set.univ, isOpen_univ, subset_univ _, hγ_cd.contDiffOn⟩, fun _ _ ↦ mem_univ _,
        hγ0, hγ1, by linarith⟩

/-- Truncated radial Agmon distance
$\Phi_0(h, x) = \int_0^{\min(\|x\|, 4)} \sqrt{(t^2 - 2h)_+}\,dt$ for
$V(x) - \lambda_0(h) = \|x\|^2 - 2h$. -/
def thm4Phi0 (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in (0 : ℝ)..min ‖x‖ 4, Real.sqrt (max (t ^ 2 - 2 * h) 0)

/-- Function-level unfolding of `thm4Phi0`. -/
theorem thm4Phi0_def (h : ℝ) : thm4Phi0 h = fun x : EuclideanSpace ℝ (Fin 2) ↦
    ∫ t in (0 : ℝ)..min ‖x‖ 4, Real.sqrt (max (t ^ 2 - 2 * h) 0) := by rfl

/-- Pointwise evaluation of `thm4Phi0`. -/
@[simp] theorem thm4Phi0_apply (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    thm4Phi0 h x = ∫ t in (0 : ℝ)..min ‖x‖ 4, Real.sqrt (max (t ^ 2 - 2 * h) 0) := by rfl

/-- Truncated radial Agmon distance $\Phi_1(h, \mu, x)$ for
$\mu^2\|A_{\mathrm{gauge}}(x)\|^2 - \lambda_A(h) + \lambda_0(h)$. -/
def thm4Phi1 (h μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in (0 : ℝ)..min ‖x‖ 4,
    Real.sqrt (max (μ ^ 2 * ((401 / 4 : ℝ) * t ^ 2) - (2 * example9ExpCoeff μ * h - 2 * h)) 0)

/-- Function-level unfolding of `thm4Phi1`. -/
theorem thm4Phi1_def (h μ : ℝ) : thm4Phi1 h μ = fun x : EuclideanSpace ℝ (Fin 2) ↦
    ∫ t in (0 : ℝ)..min ‖x‖ 4, Real.sqrt (max (μ ^ 2 * ((401 / 4 : ℝ) * t ^ 2) -
      (2 * example9ExpCoeff μ * h - 2 * h)) 0) := by rfl

/-- Pointwise evaluation of `thm4Phi1`. -/
@[simp] theorem thm4Phi1_apply (h μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    thm4Phi1 h μ x = ∫ t in (0 : ℝ)..min ‖x‖ 4, Real.sqrt (max (μ ^ 2 * ((401 / 4 : ℝ) * t ^ 2) -
      (2 * example9ExpCoeff μ * h - 2 * h)) 0) := by rfl

/-- Combined Agmon weight $\Phi_A(h, \mu, x) = \max(\Phi_0(h, x), \Phi_1(h, \mu, x))$. -/
def thm4PhiA (h μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := max (thm4Phi0 h x) (thm4Phi1 h μ x)

/-- Function-level unfolding of `thm4PhiA`. -/
theorem thm4PhiA_def (h μ : ℝ) :
    thm4PhiA h μ = fun x : EuclideanSpace ℝ (Fin 2) ↦
      max (thm4Phi0 h x) (thm4Phi1 h μ x) := by rfl

/-- Pointwise evaluation of `thm4PhiA`. -/
@[simp] theorem thm4PhiA_apply (h μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    thm4PhiA h μ x = max (thm4Phi0 h x) (thm4Phi1 h μ x) := by rfl

private lemma thm4Phi0_props {h : ℝ} (hh : 0 < h) :
    IsEikonalSubsolution Set.univ (fun x ↦ example9V x - 2 * h) (thm4Phi0 h) ∧
      ∀ x ∈ Metric.ball (0 : R2) 4, ‖gradient (thm4Phi0 h) x‖ ^ 2 = max (example9V x - 2 * h) 0 :=
  radialTruncatedAgmon_isEikonalSubsolution (by fun_prop) (fun _ ↦ Real.sqrt_nonneg _) (K := 4)
    (fun t ht ↦ by
      change Real.sqrt (max (t ^ 2 - 2 * h) 0) ≤ (4 : ℝ)
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (max_le (by nlinarith [ht.1, ht.2, hh]) (by norm_num)))
    (fun x ↦ by rw [Real.sq_sqrt (le_max_right _ _), example9V_apply])
    (fun x hx t ht ↦ by
      have hsq : t ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith [ht.1, norm_nonneg x]) ht.2
      rw [example9V_apply] at hx; simp [max_eq_right (by linarith : t ^ 2 - 2 * h ≤ 0)])
    ⟨Real.sqrt (2 * h), Real.sqrt_pos.mpr (by linarith), fun t ht ↦ by
      have hsq : t ^ 2 ≤ Real.sqrt (2 * h) ^ 2 :=
        sq_le_sq' (by linarith [ht.1, Real.sqrt_nonneg (2 * h)]) ht.2
      rw [Real.sq_sqrt (by positivity)] at hsq; simp [max_eq_right (sub_nonpos.mpr hsq)]⟩

/-- `thm4Phi0 h` is a global `IsEikonalSubsolution` for `example9V x - 2 * h` on `ℝ²`. -/
theorem thm4_phi0_isEikonalSubsolution {h : ℝ} (hh : 0 < h) :
    IsEikonalSubsolution Set.univ (fun x ↦ example9V x - 2 * h) (thm4Phi0 h) :=
  (thm4Phi0_props hh).1

/-- Exact eikonal equality for `thm4Phi0 h` everywhere on `Metric.ball 0 4`. -/
theorem thm4_phi0_eikonal_eq {h : ℝ} (hh : 0 < h) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball 0 4) : ‖gradient (thm4Phi0 h) x‖ ^ 2 = max (example9V x - 2 * h) 0 :=
  (thm4Phi0_props hh).2 x hx

/-- `thm4Phi0 h` agrees with the exact global $C^1$-path Agmon distance
`IsExactAgmonDistanceAt Set.univ` at every point of `Metric.closedBall 0 3`. -/
theorem thm4_phi0_isExactAgmonDistanceAt {h : ℝ} (hh : 0 < h) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall 0 3) :
    IsExactAgmonDistanceAt Set.univ (fun y ↦ example9V y - 2 * h) (thm4Phi0 h) x := by
  let r₀ : ℝ := Real.sqrt (2 * h)
  refine radialTruncatedAgmon_isExactAgmonDistanceAt
    (g := fun t ↦ Real.sqrt (max (t ^ 2 - 2 * h) 0)) (r₀ := r₀) (by fun_prop)
    (fun _ ↦ Real.sqrt_nonneg _)
    (fun y ↦ by rw [Real.sq_sqrt (le_max_right _ _), example9V_apply])
    (Real.sqrt_pos.mpr (by linarith))
    (fun t ht ↦ by
      have hsq : t ^ 2 ≤ r₀ ^ 2 := (sq_le_sq₀ ht.1 (Real.sqrt_nonneg _)).mpr ht.2
      rw [Real.sq_sqrt (by positivity)] at hsq; simp [max_eq_right (sub_nonpos.mpr hsq)])
    (fun y ↦ by
      rw [example9V_apply, sub_nonpos, ← Real.sqrt_le_sqrt_iff (by positivity : 0 ≤ 2 * h),
        Real.sqrt_sq (norm_nonneg y)])
    ((mem_closedBall_zero_iff.mp hx).trans (by norm_num))

private lemma thm4Phi1_props {h : ℝ} (hh : 0 < h) (μ : ℝ) :
    IsEikonalSubsolution Set.univ
      (fun x ↦ μ ^ 2 * ‖thm4GaugePotential x‖ ^ 2 - 2 * example9ExpCoeff μ * h + 2 * h)
      (thm4Phi1 h μ) ∧
      ∀ x ∈ Metric.ball (0 : R2) 4, ‖gradient (thm4Phi1 h μ) x‖ ^ 2 =
        max (μ ^ 2 * ‖thm4GaugePotential x‖ ^ 2 - 2 * example9ExpCoeff μ * h + 2 * h) 0 := by
  let shift : ℝ := 2 * example9ExpCoeff μ * h - 2 * h
  have hsh_nn : 0 ≤ shift := by dsimp only [shift]; nlinarith [example9ExpCoeff_ge_one μ]
  refine radialTruncatedAgmon_isEikonalSubsolution (by fun_prop) (fun _ ↦ Real.sqrt_nonneg _)
    (K := ⟨41 * |μ|, by positivity⟩) (fun t ht ↦ by
      change Real.sqrt (max (μ ^ 2 * ((401 / 4 : ℝ) * t ^ 2) - shift) 0) ≤ 41 * |μ|
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 41 * |μ|)]
      refine Real.sqrt_le_sqrt (max_le ?_ (by positivity))
      have ht2 : t ^ 2 ≤ 16 := by nlinarith [ht.1, ht.2]
      rw [mul_pow, sq_abs]; nlinarith [sq_nonneg μ])
    (fun x ↦ by rw [Real.sq_sqrt (le_max_right _ _), thm4GaugePotential_norm_sq]; congr 2; ring)
    (fun x hx t ht ↦ by
      rw [thm4GaugePotential_norm_sq] at hx
      have hm := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [ht.1, norm_nonneg x]) ht.2 :
        t ^ 2 ≤ ‖x‖ ^ 2) (mul_nonneg (sq_nonneg μ) (by norm_num : (0 : ℝ) ≤ 401 / 4))
      rw [max_eq_right (by linarith : μ ^ 2 * ((401 / 4 : ℝ) * t ^ 2) - shift ≤ 0),
        Real.sqrt_zero])
    ?_
  by_cases hμ0 : μ = 0
  · exact ⟨1, one_pos, fun t _ ↦ by subst hμ0; simp⟩
  · have hc_gt1 : 1 < example9ExpCoeff μ := by
      rw [example9ExpCoeff_apply, Real.lt_sqrt (by norm_num)]; linarith [sq_pos_iff.mpr hμ0]
    have hsh_pos : 0 < shift := by dsimp only [shift]; nlinarith
    let r₀ : ℝ := Real.sqrt (shift / (μ ^ 2 * (401 / 4 : ℝ)))
    refine ⟨r₀, Real.sqrt_pos.mpr (div_pos hsh_pos (mul_pos (sq_pos_iff.mpr hμ0) (by norm_num))),
      fun t ht ↦ ?_⟩
    have hle : t ^ 2 ≤ r₀ ^ 2 := (sq_le_sq₀ ht.1 (Real.sqrt_nonneg _)).mpr ht.2
    rw [Real.sq_sqrt (div_nonneg hsh_pos.le (by positivity))] at hle
    have hm := mul_le_mul_of_nonneg_left hle
      (mul_nonneg (sq_nonneg μ) (by norm_num : (0 : ℝ) ≤ 401 / 4))
    rw [mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hμ0) (by norm_num))] at hm
    rw [max_eq_right (by linarith : μ ^ 2 * ((401 / 4 : ℝ) * t ^ 2) - shift ≤ 0), Real.sqrt_zero]

/-- `thm4Phi1 h μ` is a global `IsEikonalSubsolution` for
`μ ^ 2 * ‖thm4GaugePotential x‖ ^ 2 - 2 * example9ExpCoeff μ * h + 2 * h` on `ℝ²`. -/
theorem thm4_phi1_isEikonalSubsolution {h : ℝ} (hh : 0 < h) (μ : ℝ) :
    IsEikonalSubsolution Set.univ
      (fun x ↦ μ ^ 2 * ‖thm4GaugePotential x‖ ^ 2 - 2 * example9ExpCoeff μ * h + 2 * h)
      (thm4Phi1 h μ) :=
  (thm4Phi1_props hh μ).1

/-- Exact eikonal equality for `thm4Phi1 h μ` everywhere on `Metric.ball 0 4`. -/
theorem thm4_phi1_eikonal_eq {h : ℝ} (hh : 0 < h) (μ : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball 0 4) :
    ‖gradient (thm4Phi1 h μ) x‖ ^ 2 =
      max (μ ^ 2 * ‖thm4GaugePotential x‖ ^ 2 - 2 * example9ExpCoeff μ * h + 2 * h) 0 :=
  (thm4Phi1_props hh μ).2 x hx

/-- `thm4Phi1 h μ` agrees with the exact global $C^1$-path Agmon distance
`IsExactAgmonDistanceAt Set.univ` at every point of `Metric.closedBall 0 3`. -/
theorem thm4_phi1_isExactAgmonDistanceAt {h : ℝ} (hh : 0 < h) (μ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall 0 3) :
    IsExactAgmonDistanceAt Set.univ
      (fun y ↦ μ ^ 2 * ‖thm4GaugePotential y‖ ^ 2 - 2 * example9ExpCoeff μ * h + 2 * h)
      (thm4Phi1 h μ) x := by
  by_cases hμ0 : μ = 0
  · subst hμ0; simp only [zero_pow two_ne_zero, zero_mul, example9ExpCoeff_zero, zero_sub]
    have hphi0 : thm4Phi1 h 0 x = 0 := by simp [thm4Phi1_apply]
    rw [isExactAgmonDistanceAt_iff, hphi0]
    refine ⟨fun γ _ _ _ _ ↦ ?_, fun ε hε ↦ ⟨fun _ ↦ x, ⟨Set.univ, isOpen_univ, subset_univ _,
      contDiffOn_const⟩, fun _ _ ↦ mem_univ _, mem_agmonSublevelSet.mpr ⟨mem_univ _, by linarith⟩,
      rfl, by simpa only [mul_one, neg_add_cancel, agmonPathLength_apply, max_self, Real.sqrt_zero,
        deriv_const', norm_zero, mul_zero, intervalIntegral.integral_zero, zero_add] using hε⟩⟩
    rw [agmonPathLength_apply]
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  · let shift : ℝ := 2 * example9ExpCoeff μ * h - 2 * h
    have hc_gt1 : 1 < example9ExpCoeff μ := by
      rw [example9ExpCoeff_apply, Real.lt_sqrt (by norm_num)]; linarith [sq_pos_iff.mpr hμ0]
    have hsh_pos : 0 < shift := by dsimp only [shift]; nlinarith
    let cA : ℝ := μ ^ 2 * (401 / 4 : ℝ)
    have hcA_pos : 0 < cA := mul_pos (sq_pos_iff.mpr hμ0) (by norm_num)
    let r₀ : ℝ := Real.sqrt (shift / cA)
    refine radialTruncatedAgmon_isExactAgmonDistanceAt
      (g := fun t ↦ Real.sqrt (max (μ ^ 2 * ((401 / 4 : ℝ) * t ^ 2) - shift) 0)) (r₀ := r₀)
      (by fun_prop) (fun _ ↦ Real.sqrt_nonneg _)
      (fun y ↦ by rw [Real.sq_sqrt (le_max_right _ _), thm4GaugePotential_norm_sq]; congr 2; ring)
      (Real.sqrt_pos.mpr (div_pos hsh_pos hcA_pos))
      (fun t ht ↦ by
        have hle : t ^ 2 ≤ r₀ ^ 2 := (sq_le_sq₀ ht.1 (Real.sqrt_nonneg _)).mpr ht.2
        rw [Real.sq_sqrt (div_nonneg hsh_pos.le hcA_pos.le)] at hle
        have hm := mul_le_mul_of_nonneg_left hle hcA_pos.le
        rw [mul_div_cancel₀ _ hcA_pos.ne'] at hm
        dsimp only [cA] at hm
        have hm' : μ ^ 2 * ((401 / 4 : ℝ) * t ^ 2) ≤ shift := by linarith
        simp [max_eq_right (sub_nonpos.mpr hm')])
      (fun y ↦ by
        rw [thm4GaugePotential_norm_sq]
        have heq : μ ^ 2 * ((401 / 4 : ℝ) * ‖y‖ ^ 2) -
            2 * example9ExpCoeff μ * h + 2 * h = cA * ‖y‖ ^ 2 - shift := by
          dsimp only [cA, shift]; ring
        rw [heq, sub_nonpos, ← le_div_iff₀' hcA_pos,
          ← Real.sqrt_le_sqrt_iff (div_nonneg hsh_pos.le hcA_pos.le),
          Real.sqrt_sq (norm_nonneg y)])
      ((mem_closedBall_zero_iff.mp hx).trans (by norm_num))

end TruncatedAndExactAgmon

end Papers.arxiv_2310_08190

end
