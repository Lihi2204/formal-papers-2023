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

import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Example (9): 2D Magnetic Harmonic Oscillator Ground State and Eigenvalue Repair

This module formalizes Example (9) (`JPCS_QTS12_Rouleux.tex`, lines 273–277) of Michel Rouleux,
*Tunneling for a semi-classical magnetic Schrödinger operator with symmetries*
(`arXiv:2310.08190v1`), verified under standard Lean axioms.

* **Well & definitions**: On $\mathbb{R}^2$ with $V(x) = \|x\|^2$, $A(x) = (-x_2/2, x_1/2)$, and
  $c(\mu) = \sqrt{1 + \mu^2/4}$, `(0, 0)` is a non-degenerate magnetic well (`example9_well`).
* **Repair & uniqueness**: The normalized Gaussian $u_A(x) = \sqrt{c(\mu)/(\pi h)}\,
  \exp(-c(\mu)\|x\|^2/(2h))$ is the unique ground state of $P_A$ on $L^2(\mathbb{R}^2)$ with
  eigenvalue $2 c(\mu) h$ (`example9_groundState`).
* **Typo refutation**: For every nonzero amplitude `Const : ℂ`, $\mathrm{Const}\,
  \exp(-c(\mu)\|x\|^2/(2h))$ fails to have eigenvalue $c(\mu) h$, refuting the factor-of-2 typo
  $\lambda_A(h) = c(\mu) h$ in Eq. (9) (`example9_typo_refuted`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08190

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Topology

section PlaneCalculusHelpers

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev ej (j : Fin 2) : R2 := EuclideanSpace.single j 1
private abbrev pR (j : Fin 2) : R2 →L[ℝ] ℝ := EuclideanSpace.proj j
private def e0 : R2 := ej 0
private def e1 : R2 := ej 1

private lemma fin2_basis_decomp (v : R2) : v = v 0 • e0 + v 1 • e1 := by
  ext j; fin_cases j <;> simp [e0, e1]

private lemma clm_eq_zero_of_apply_e0_e1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : R2 →L[ℝ] F} (h0 : L e0 = 0) (h1 : L e1 = 0) : L = 0 := by
  ext v; conv_lhs => rw [fin2_basis_decomp v]
  simp [map_add, map_smul, h0, h1]

private lemma norm_sq_r2 (x : R2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_add_le {a b : ℂ} : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := norm_add_le a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]

private lemma fderivDivergence_smul_cutoff {η : R2 → ℝ} (hη : ContDiff ℝ 1 η)
    {G : R2 → R2} (hG : ContDiff ℝ 1 G) (x : R2) :
    fderivDivergence (fun y ↦ η y • G y) x = η x * fderivDivergence G x + fderiv ℝ η x (G x) := by
  rw [fderivDivergence_apply, fderivDivergence_apply]
  have hterm (j : Fin 2) : fderiv ℝ (fun y ↦ (η y • G y) j) x (ej j) =
      η x * fderiv ℝ (fun y ↦ G y j) x (ej j) + G x j * fderiv ℝ η x (ej j) := by
    have hGj : DifferentiableAt ℝ (fun y ↦ G y j) x :=
      (pR j).differentiableAt.comp x (hG.differentiable one_ne_zero x)
    change fderiv ℝ (fun y ↦ η y * G y j) x (ej j) = _
    rw [((hη.differentiable one_ne_zero x).hasFDerivAt.fun_mul hGj.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
  conv_rhs => rw [fin2_basis_decomp (G x)]
  simp only [map_add, map_smul, smul_eq_mul, e0, e1, Fin.sum_univ_two]

private lemma integral_fderivDivergence_cutoff_eq_zero (b : ContDiffBump (0 : R2))
    (hb_out : b.rOut = 2) {G : R2 → R2} (hG : ContDiff ℝ 1 G) {R : ℝ} (hR : 0 < R) :
    ∫ x : R2, (b (R⁻¹ • x) * fderivDivergence G x +
        fderiv ℝ (fun y ↦ b (R⁻¹ • y)) x (G x)) = 0 := by
  let η : R2 → ℝ := fun y ↦ b (R⁻¹ • y); let F : R2 → R2 := fun y ↦ η y • G y
  have hη : ContDiff ℝ ∞ η := b.contDiff.comp (contDiff_const_smul R⁻¹)
  have hF : ContDiff ℝ 1 F := (hη.of_le (by simp)).smul hG
  have hfar (y : R2) (hy : 2 * R ≤ ‖y‖) : η y = 0 := by
    apply b.zero_of_le_dist; rw [hb_out, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]; exact (le_inv_mul_iff₀ hR).2 (by linarith)
  have hdiv_zero (x : R2) (hx : x ∉ ball (0 : R2) (3 * R)) : fderivDivergence F x = 0 := by
    rw [mem_ball_zero_iff, not_lt] at hx
    have hev : F =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show 2 * R < ‖x‖ by linarith)] with z hz using by simp [F, hfar z hz.le]
    rw [fderivDivergence_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hevj : (fun y ↦ F y j) =ᶠ[𝓝 x] 0 := hev.mono fun z hz ↦ by simp [hz]
    rw [hevj.fderiv_eq]; simp
  have hdiv_cont : Continuous (fderivDivergence F) := by
    rw [fderivDivergence_def]; exact continuous_finsetSum _ fun j _ ↦
      (((pR j).contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hball : ∫ x in ball (0 : R2) (3 * R), fderivDivergence F x = 0 := by
    rw [PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere (n := 2) (by decide)
      (0 : R2) (by positivity : 0 < 3 * R) hF.continuous.continuousOn hF.contDiffOn
      ((hdiv_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (3 * R))).mono_set
        ball_subset_closedBall)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      rw [mem_sphere_zero_iff_norm] at hy; simp [F, hfar y (by linarith)]
  rw [show (fun x : R2 ↦ η x * fderivDivergence G x + fderiv ℝ η x (G x)) = fderivDivergence F
    from funext fun x ↦ (fderivDivergence_smul_cutoff (hη.of_le (by simp)) hG x).symm,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_zero, hball]

private lemma hasFDerivAt_mul_norm_sq (a : ℝ) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ a * ‖y‖ ^ 2) ((2 * a) • innerSL ℝ x) x :=
  ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul a).congr_fderiv
    (by ext z; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_mul_norm_sq_div (a b : ℝ) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ a * ‖y‖ ^ 2 / b) ((2 * a / b) • innerSL ℝ x) x :=
  ((hasFDerivAt_mul_norm_sq (a / b) x).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by dsimp only; ring)).congr_fderiv
    (by ext z; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring)

private lemma gradient_norm_sq_mul (a : ℝ) (x : R2) :
    gradient (fun y : R2 ↦ a * ‖y‖ ^ 2) x = (2 * a) • x := by
  rw [gradient, (hasFDerivAt_mul_norm_sq a x).fderiv, map_smul,
    show innerSL ℝ x = InnerProductSpace.toDual ℝ R2 x from rfl,
    (InnerProductSpace.toDual ℝ R2).symm_apply_apply]

private lemma tendsto_integral_bump_mul (b : ContDiffBump (0 : R2)) {f : R2 → ℝ}
    (hf : Integrable f volume) :
    Tendsto (fun n : ℕ ↦ ∫ x : R2, b (((n : ℝ) + 1)⁻¹ • x) * f x) atTop (𝓝 (∫ x : R2, f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖) (fun n ↦
    ((b.continuous.comp (continuous_const_smul _)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)) hf.norm (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg b.nonneg]
        exact mul_le_of_le_one_left (abs_nonneg _) b.le_one) (ae_of_all _ fun x ↦ ?_)
  have h1 : Tendsto (fun n : ℕ ↦ b (((n : ℝ) + 1)⁻¹ • x)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (‖x‖ / b.rIn)] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt := (div_lt_iff₀ b.rIn_pos).1 hn; symm; apply b.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn')]
    exact (inv_mul_le_iff₀ hn').2 (by nlinarith [b.rIn_pos])
  simpa using h1.mul_const (f x)

end PlaneCalculusHelpers

section Example9

/-- Harmonic confining potential $V(x) = \|x\|^2$ on $\mathbb{R}^2$. -/
def example9V (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖ ^ 2

/-- Function-level unfolding of `example9V`. -/
theorem example9V_def : example9V = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 := by rfl

/-- Pointwise evaluation of `example9V`. -/
@[simp] theorem example9V_apply (x : EuclideanSpace ℝ (Fin 2)) : example9V x = ‖x‖ ^ 2 := by rfl

/-- Symmetric-gauge vector potential $A(x) = (-x_2/2, x_1/2)$ on $\mathbb{R}^2$ from Eq. (9). -/
def example9A (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(1 / 2 : ℝ) * x 1, (1 / 2 : ℝ) * x 0]

/-- Function-level unfolding of `example9A`. -/
theorem example9A_def : example9A = fun x : EuclideanSpace ℝ (Fin 2) ↦
    WithLp.toLp 2 ![-(1 / 2 : ℝ) * x 1, (1 / 2 : ℝ) * x 0] := by rfl

/-- Pointwise evaluation of `example9A`. -/
@[simp] theorem example9A_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example9A x = WithLp.toLp 2 ![-(1 / 2 : ℝ) * x 1, (1 / 2 : ℝ) * x 0] := by rfl

/-- Ground-state decay exponent $c(\mu) = \sqrt{1 + \mu^2 / 4}$ from Eq. (9). -/
def example9ExpCoeff (μ : ℝ) : ℝ := Real.sqrt (1 + μ ^ 2 / 4)

/-- Function-level unfolding of `example9ExpCoeff`. -/
theorem example9ExpCoeff_def :
    example9ExpCoeff = fun μ : ℝ ↦ Real.sqrt (1 + μ ^ 2 / 4) := by rfl

/-- Pointwise evaluation of `example9ExpCoeff`. -/
@[simp] theorem example9ExpCoeff_apply (μ : ℝ) :
    example9ExpCoeff μ = Real.sqrt (1 + μ ^ 2 / 4) := by rfl

/-- Normalized Gaussian ground state of Example (9) on $L^2(\mathbb{R}^2)$. -/
def example9GroundState (h μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((Real.sqrt (example9ExpCoeff μ / (Real.pi * h)) *
    Real.exp (-example9ExpCoeff μ * ‖x‖ ^ 2 / (2 * h)) : ℝ) : ℂ)

/-- Function-level unfolding of `example9GroundState`. -/
theorem example9GroundState_def (h μ : ℝ) :
    example9GroundState h μ = fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((Real.sqrt (example9ExpCoeff μ / (Real.pi * h)) *
        Real.exp (-example9ExpCoeff μ * ‖x‖ ^ 2 / (2 * h)) : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `example9GroundState`. -/
@[simp] theorem example9GroundState_apply (h μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example9GroundState h μ x = ((Real.sqrt (example9ExpCoeff μ / (Real.pi * h)) *
      Real.exp (-example9ExpCoeff μ * ‖x‖ ^ 2 / (2 * h)) : ℝ) : ℂ) := by rfl

/-- Squared-exponent identity $c(\mu)^2 = 1 + \mu^2 / 4$. -/
theorem example9ExpCoeff_sq (μ : ℝ) : example9ExpCoeff μ ^ 2 = 1 + μ ^ 2 / 4 := by
  rw [example9ExpCoeff_apply, Real.sq_sqrt (by positivity)]

/-- Lower bound $1 \le c(\mu)$. -/
theorem example9ExpCoeff_ge_one (μ : ℝ) : 1 ≤ example9ExpCoeff μ := by
  rw [example9ExpCoeff_apply]; exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg μ])

/-- Positivity $0 < c(\mu)$. -/
theorem example9ExpCoeff_pos (μ : ℝ) : 0 < example9ExpCoeff μ :=
  lt_of_lt_of_le zero_lt_one (example9ExpCoeff_ge_one μ)

/-- Zero-coupling value $c(0) = 1$. -/
theorem example9ExpCoeff_zero : example9ExpCoeff 0 = 1 := by simp [example9ExpCoeff_apply]

private def example9ALin : R2 →L[ℝ] R2 := LinearMap.toContinuousLinearMap
  { toFun := example9A
    map_add' := fun x y ↦ by ext j; fin_cases j <;> simp [example9A_apply] <;> ring
    map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp [example9A_apply] <;> ring }

private lemma example9A_eq_lin : example9A = example9ALin := rfl

private lemma example9A_contDiff : ContDiff ℝ ∞ example9A := example9ALin.contDiff

/-- Pointwise squared Euclidean norm $\|A_{\mathrm{ex9}}(x)\|^2 = \frac{1}{4}\|x\|^2$. -/
theorem example9A_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖example9A x‖ ^ 2 = (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, norm_sq_r2]
  simp only [example9A_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]; ring

/-- Radial orthogonality $\langle A_{\mathrm{ex9}}(x), x\rangle = 0$ on $\mathbb{R}^2$. -/
theorem inner_example9A_self (x : EuclideanSpace ℝ (Fin 2)) : ⟪example9A x, x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [example9A_apply, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring

private lemma fderivDivergence_example9A (x : R2) : fderivDivergence example9A x = 0 := by
  rw [fderivDivergence_apply, example9A_eq_lin, Fin.sum_univ_two]
  have hcomp (j : Fin 2) : fderiv ℝ (fun y : R2 ↦ example9ALin y j) x (ej j) = 0 := by
    change fderiv ℝ ((pR j).comp example9ALin) x _ = 0
    rw [((pR j).comp example9ALin).fderiv]; fin_cases j <;> simp [example9ALin, example9A_apply]
  rw [hcomp 0, hcomp 1, add_zero]

private lemma example9V_grad : gradient example9V = fun x : R2 ↦ (2 : ℝ) • x := by
  ext1 x
  rw [show example9V = fun y : R2 ↦ 1 * ‖y‖ ^ 2 by ext y; simp, gradient_norm_sq_mul]; simp

private lemma example9V_fderiv_grad :
    fderiv ℝ (gradient example9V) 0 = (2 : ℝ) • ContinuousLinearMap.id ℝ R2 := by
  rw [example9V_grad]; exact ((2 : ℝ) • ContinuousLinearMap.id ℝ R2).fderiv

/-- The origin `0` is a non-degenerate scalar potential well of `example9V` on `ℝ²`. -/
theorem example9V_well : IsNonDegenerateWell Set.univ example9V 0 := by
  rw [isNonDegenerateWell_iff]
  refine ⟨by simpa only [example9V_def] using (contDiff_norm_sq ℝ : ContDiff ℝ ∞ fun x : R2 ↦
    ‖x‖ ^ 2), fun x _ ↦ by rw [example9V_apply]; positivity, mem_univ 0, by simp [example9V_apply],
    fun x _ hx ↦ norm_eq_zero.1 (sq_eq_zero_iff.1 (by simpa only [example9V_apply] using hx)),
    by simp [example9V_grad], 2, by positivity, fun ξ ↦ by rw [example9V_fderiv_grad, smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]⟩

/-- Any continuous linear vector potential $A \colon \mathbb{R}^2 \to_L \mathbb{R}^2$ makes
`(0, 0)` a non-degenerate magnetic well for `example9V` at every coupling $\mu \in \mathbb{R}$. -/
theorem example9V_isNonDegenerateMagneticWell_of_linear
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (μ : ℝ) :
    IsNonDegenerateMagneticWell Set.univ example9V A μ 0 := by
  rw [isNonDegenerateMagneticWell_iff]; refine ⟨example9V_well, A.contDiff, A.map_zero, ?_⟩
  let K : ℝ := |μ| * ‖A‖; let c : ℝ := 1 / (2 * (K ^ 2 + 1))
  refine ⟨c, by positivity, fun x ξ ↦ ?_⟩
  have hK2 : 2 * c * K ^ 2 ≤ 1 := by
    rw [show 2 * c * K ^ 2 = K ^ 2 / (K ^ 2 + 1) by dsimp only [c]; field_simp,
      div_le_one (by positivity)]; linarith
  have hc2 : 2 * c ≤ 1 := by
    rw [show 2 * c = 1 / (K ^ 2 + 1) by dsimp only [c]; field_simp, div_le_one (by positivity)]
    nlinarith [sq_nonneg K]
  have hAy : ‖μ • fderiv ℝ A 0 x‖ ≤ K * ‖x‖ := by
    rw [A.fderiv, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.le_opNorm x) (abs_nonneg μ)
  have h1 : ‖ξ‖ ≤ ‖ξ - μ • fderiv ℝ A 0 x‖ + K * ‖x‖ := by
    have := norm_add_le (ξ - μ • fderiv ℝ A 0 x) (μ • fderiv ℝ A 0 x)
    rw [sub_add_cancel] at this; linarith
  have htri : ‖ξ‖ ^ 2 ≤ 2 * ‖ξ - μ • fderiv ℝ A 0 x‖ ^ 2 + 2 * (K * ‖x‖) ^ 2 := by
    nlinarith [sq_nonneg (‖ξ - μ • fderiv ℝ A 0 x‖ - K * ‖x‖), norm_nonneg ξ,
      norm_nonneg (ξ - μ • fderiv ℝ A 0 x), mul_nonneg (by positivity : 0 ≤ K) (norm_nonneg x)]
  have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ c)
  rw [example9V_fderiv_grad, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖ξ - μ • fderiv ℝ A 0 x‖]

/-- `(x₀ = 0, ξ = 0)` is a non-degenerate magnetic well for Example (9) for every `μ : ℝ`. -/
theorem example9_well (μ : ℝ) : IsNonDegenerateMagneticWell Set.univ example9V example9A μ 0 := by
  rw [example9A_eq_lin]; exact example9V_isNonDegenerateMagneticWell_of_linear example9ALin μ

/-- Smoothness of `example9GroundState h μ`. -/
theorem example9GroundState_contDiff (h μ : ℝ) :
    ContDiff ℝ ∞ (example9GroundState h μ) := by
  rw [example9GroundState_def]; exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (((contDiff_norm_sq ℝ).const_smul (-example9ExpCoeff μ)).div_const (2 * h)).exp)

/-- Pointwise squared modulus of `example9GroundState h μ` for $h \ge 0$. -/
theorem example9GroundState_norm_sq {h : ℝ} (hh : 0 ≤ h) (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖example9GroundState h μ x‖ ^ 2 =
      (example9ExpCoeff μ / (Real.pi * h)) * Real.exp (-example9ExpCoeff μ * ‖x‖ ^ 2 / h) := by
  rw [example9GroundState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (div_nonneg (example9ExpCoeff_pos μ).le (by positivity)), ← Real.exp_nat_mul]
  congr 2; ring

private lemma example9GroundState_norm_sq_integral {h : ℝ} (hh : 0 < h) (μ : ℝ) :
    Integrable (fun x ↦ ‖example9GroundState h μ x‖ ^ 2) ∧
      ∫ x, ‖example9GroundState h μ x‖ ^ 2 = 1 := by
  have hc := example9ExpCoeff_pos μ; have hb : 0 < example9ExpCoeff μ / h := div_pos hc hh
  have hint_exp : Integrable (fun x : R2 ↦ Real.exp (-(example9ExpCoeff μ / h) * ‖x‖ ^ 2)) :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R2)
      (b := ((example9ExpCoeff μ / h : ℝ) : ℂ)) (by simpa using hb) 0 0).norm.congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [Complex.norm_exp]; congr 1; rw [show
        -((example9ExpCoeff μ / h : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : R2), x⟫_ℝ : ℂ) =
          ((-(example9ExpCoeff μ / h) * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re])
  have hpt (x : R2) : ‖example9GroundState h μ x‖ ^ 2 = (example9ExpCoeff μ / (Real.pi * h)) *
      Real.exp (-(example9ExpCoeff μ / h) * ‖x‖ ^ 2) := by
    rw [example9GroundState_norm_sq hh.le μ x]; congr 2; ring
  simp_rw [hpt]; refine ⟨hint_exp.const_mul _, ?_⟩
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (V := R2) hb,
    finrank_euclideanSpace_fin]; norm_num; field_simp [hh.ne', hc.ne', Real.pi_ne_zero]

private lemma fderiv_example9GroundState (h μ : ℝ) (x v : R2) :
    fderiv ℝ (example9GroundState h μ) x v =
      ((-(example9ExpCoeff μ / h) * ⟪x, v⟫_ℝ : ℝ) : ℂ) * example9GroundState h μ x := by
  let c : ℝ := example9ExpCoeff μ; let A₀ : ℝ := Real.sqrt (c / (Real.pi * h))
  let r : R2 → ℝ := fun y ↦ A₀ * Real.exp (-(c / (2 * h)) * ‖y‖ ^ 2)
  have hfn : example9GroundState h μ = fun y ↦ (r y : ℂ) := funext fun y ↦ by
    rw [example9GroundState_apply, show -example9ExpCoeff μ * ‖y‖ ^ 2 / (2 * h) =
      -(c / (2 * h)) * ‖y‖ ^ 2 by dsimp only [c]; ring]
  have hr : HasFDerivAt r (((-(c / h) * r x : ℝ)) • innerSL ℝ x) x :=
    (((hasFDerivAt_mul_norm_sq (-(c / (2 * h))) x).exp).const_mul A₀).congr_fderiv
      (by ext z; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring)
  have hc_fd : HasFDerivAt (fun y ↦ (r y : ℂ))
      (Complex.ofRealCLM.comp (((-(c / h) * r x : ℝ)) • innerSL ℝ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hr
  rw [hfn, hc_fd.fderiv]; simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_apply, smul_eq_mul, innerSL_apply_apply]; push_cast; ring

private lemma example9GroundState_eigen {h : ℝ} (hh : 0 < h) (μ : ℝ) (x : R2) :
    magSchrodingerOp h μ example9A example9V (example9GroundState h μ) x =
      ((2 * example9ExpCoeff μ * h : ℝ) : ℂ) * example9GroundState h μ x := by
  let c : ℝ := example9ExpCoeff μ; let u := example9GroundState h μ
  have hu : ContDiffAt ℝ 2 u x := ((example9GroundState_contDiff h μ).of_le (by simp)).contDiffAt
  rw [magSchrodingerOp_eq_expanded h μ example9V hu
    ((example9A_contDiff.of_le (by simp)).contDiffAt)]
  have hfd_j (j : Fin 2) : fderiv ℝ u x (ej j) = ((-(c / h) * x j : ℝ) : ℂ) * u x := by
    dsimp only [u, c]; simpa [EuclideanSpace.inner_single_right, conj_trivial] using
      fderiv_example9GroundState h μ x (ej j)
  have hmag : ∑ j : Fin 2, (example9A x j : ℂ) * fderiv ℝ u x (ej j) = 0 := by
    rw [Fin.sum_univ_two, hfd_j 0, hfd_j 1]; simp only [example9A_apply, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
  have hlap : complexLaplacian u x =
      ((-(2 * c / h) + (c / h) ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ) * u x := by
    rw [complexLaplacian_eq_sum_fderiv hu]
    have h2j (j : Fin 2) : fderiv ℝ (fun y ↦ fderiv ℝ u y (ej j)) x (ej j) =
        ((-(c / h) + (c / h) ^ 2 * x j ^ 2 : ℝ) : ℂ) * u x := by
      have heq : (fun y : R2 ↦ fderiv ℝ u y (ej j)) =
          fun y ↦ ((-(c / h) * y j : ℝ) : ℂ) * u y := funext fun y ↦ by
        dsimp only [u, c]; simpa [EuclideanSpace.inner_single_right, conj_trivial] using
          fderiv_example9GroundState h μ y (ej j)
      have hcoord : HasFDerivAt (fun y : R2 ↦ ((-(c / h) * y j : ℝ) : ℂ))
          (Complex.ofRealCLM.comp (-(c / h) • pR j)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x ((pR j).hasFDerivAt.const_mul (-(c / h)))
      rw [heq, (hcoord.fun_mul (hu.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        smul_eq_mul, EuclideanSpace.coe_proj, PiLp.single_apply, reduceIte, hfd_j j]
      push_cast; ring
    simp_rw [h2j, Fin.sum_univ_two, norm_sq_r2]; push_cast; ring
  have hAnorm : (‖example9A x‖ : ℂ) ^ 2 = (1 / 4 : ℂ) * (‖x‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, example9A_norm_sq]; push_cast; rfl
  simp only [hlap, hmag, fderivDivergence_example9A, hAnorm, example9V_apply]
  have hc_sq : (c : ℂ) ^ 2 = 1 + (μ : ℂ) ^ 2 / 4 := by exact_mod_cast example9ExpCoeff_sq μ
  push_cast
  have hdiff : -((h : ℂ) ^ 2) * (((-(2 * (c : ℂ) / (h : ℂ)) + ((c : ℂ) / (h : ℂ)) ^ 2 *
        (‖x‖ : ℂ) ^ 2)) * u x) + 2 * Complex.I * (h : ℂ) * (μ : ℂ) * 0 + (Complex.I * (h : ℂ) *
        (μ : ℂ) * 0 + ((μ : ℂ) ^ 2 * ((1 / 4 : ℂ) * (‖x‖ : ℂ) ^ 2) + (‖x‖ : ℂ) ^ 2)) * u x -
      2 * (c : ℂ) * (h : ℂ) * u x = (1 + (μ : ℂ) ^ 2 / 4 - (c : ℂ) ^ 2) *
        (‖x‖ : ℂ) ^ 2 * u x := by field_simp [hh.ne']; ring
  rw [← sub_eq_zero, hdiff, hc_sq]; ring

private def chiralOp (s : ℝ) (h μ : ℝ) (w : R2 → ℂ) (x : R2) : ℂ :=
  (h : ℂ) * (fderiv ℝ w x e0 + (s : ℂ) * Complex.I * fderiv ℝ w x e1) +
    ((example9ExpCoeff μ : ℂ) * ((x 0 : ℂ) + (s : ℂ) * Complex.I * (x 1 : ℂ))) * w x

private lemma continuous_chiralOp (s : ℝ) {h μ : ℝ} {w : R2 → ℂ} (hw : ContDiff ℝ 2 w) :
    Continuous (chiralOp s h μ w) := by
  have hfd := hw.continuous_fderiv (by simp)
  exact (continuous_const.mul ((hfd.clm_apply continuous_const).add (continuous_const.mul
    (hfd.clm_apply continuous_const)))).add ((continuous_const.mul ((Complex.continuous_ofReal.comp
      (pR 0).continuous).add (continuous_const.mul
      (Complex.continuous_ofReal.comp (pR 1).continuous)))).mul hw.continuous)

private def divField1 (w : R2 → ℂ) (y : R2) : R2 := ‖w y‖ ^ 2 • y

private def divField2 (w : R2 → ℂ) (y : R2) : R2 := WithLp.toLp 2
  ![(fderiv ℝ w y e1 * starRingEnd ℂ (w y)).im, -(fderiv ℝ w y e0 * starRingEnd ℂ (w y)).im]

private lemma contDiff_fderiv_apply {w : R2 → ℂ} (hw : ContDiff ℝ 2 w) (v : R2) :
    ContDiff ℝ 1 (fun y : R2 ↦ fderiv ℝ w y v) :=
  (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp (hw.fderiv_right (m := 1) (by norm_num))

private lemma contDiff_divField1 {w : R2 → ℂ} (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (divField1 w) :=
  ((hw.of_le (by norm_num) : ContDiff ℝ 1 w).norm_sq ℝ).smul contDiff_id

private lemma contDiff_divField2 {w : R2 → ℂ} (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (divField2 w) := by
  have hconj : ContDiff ℝ 1 (fun y : R2 ↦ starRingEnd ℂ (w y)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hw.of_le (by norm_num))
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
  fin_cases j
  · exact Complex.imCLM.contDiff.comp ((contDiff_fderiv_apply hw e1).mul hconj)
  · exact (Complex.imCLM.contDiff.comp ((contDiff_fderiv_apply hw e0).mul hconj)).neg

private lemma fderivDivergence_divField1 {w : R2 → ℂ} (hw : ContDiff ℝ 2 w) (x : R2) :
    fderivDivergence (divField1 w) x = 2 * ‖w x‖ ^ 2 +
      2 * (x 0 * (fderiv ℝ w x e0 * starRingEnd ℂ (w x)).re +
        x 1 * (fderiv ℝ w x e1 * starRingEnd ℂ (w x)).re) := by
  have hw1 := hw.differentiable (by norm_num) x
  have hnsq_fd : HasFDerivAt (fun y : R2 ↦ ‖w y‖ ^ 2) ((2 * (w x).re) •
      (Complex.reCLM.comp (fderiv ℝ w x)) + (2 * (w x).im) • (Complex.imCLM.comp
        (fderiv ℝ w x))) x := by
    rw [show (fun y : R2 ↦ ‖w y‖ ^ 2) = fun y ↦ (w y).re ^ 2 + (w y).im ^ 2 from funext fun y ↦
      by rw [Complex.sq_norm, Complex.normSq_apply]; ring]
    exact (((Complex.reCLM.hasFDerivAt.comp x hw1.hasFDerivAt).pow 2).fun_add
      ((Complex.imCLM.hasFDerivAt.comp x hw1.hasFDerivAt).pow 2)).congr_fderiv (by ext z; simp)
  have hcoord (j : Fin 2) : fderiv ℝ (fun y ↦ divField1 w y j) x (ej j) =
      ‖w x‖ ^ 2 + 2 * x j * (fderiv ℝ w x (ej j) * starRingEnd ℂ (w x)).re := by
    change fderiv ℝ (fun y ↦ ‖w y‖ ^ 2 * (pR j) y) x _ = _
    rw [(hnsq_fd.fun_mul (pR j).hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul, EuclideanSpace.coe_proj, PiLp.single_apply, reduceIte,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [fderivDivergence_apply, Fin.sum_univ_two, hcoord 0, hcoord 1]
  change _ = 2 * ‖w x‖ ^ 2 + 2 * (x 0 * (fderiv ℝ w x e0 * starRingEnd ℂ (w x)).re +
    x 1 * (fderiv ℝ w x e1 * starRingEnd ℂ (w x)).re); simp only [e0, e1]; ring

private lemma fderivDivergence_divField2 {w : R2 → ℂ} (hw : ContDiff ℝ 2 w) (x : R2) :
    fderivDivergence (divField2 w) x =
      -2 * (fderiv ℝ w x e0 * starRingEnd ℂ (fderiv ℝ w x e1)).im := by
  let fc : R2 → ℂ := fun y ↦ starRingEnd ℂ (w y)
  have hconj : HasFDerivAt fc ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ w x)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
      (hw.differentiable (by norm_num) x).hasFDerivAt
  have hc0 := ((contDiff_fderiv_apply hw e0).differentiable one_ne_zero x).hasFDerivAt
  have hc1 := ((contDiff_fderiv_apply hw e1).differentiable one_ne_zero x).hasFDerivAt
  have him0 : fderiv ℝ (fun y ↦ (fderiv ℝ w y e1 * fc y).im) x = _ :=
    (Complex.imCLM.hasFDerivAt.comp x (hc1.fun_mul hconj)).fderiv
  have him1 : fderiv ℝ (fun y ↦ -(fderiv ℝ w y e0 * fc y).im) x = _ :=
    ((Complex.imCLM.hasFDerivAt.comp x (hc0.fun_mul hconj)).neg).fderiv
  have hsymm : fderiv ℝ (fun y ↦ fderiv ℝ w y e1) x e0 =
      fderiv ℝ (fun y ↦ fderiv ℝ w y e0) x e1 := by
    have hfd := ((hw.contDiffAt (x := x)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)
    have h_ev (v : R2) : fderiv ℝ (fun y ↦ fderiv ℝ w y v) x =
        (ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ w) x) := by
      simpa [Function.comp_def, ContinuousLinearMap.apply_apply] using
        ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    rw [h_ev e0, h_ev e1]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact (hw.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num) e0 e1
  have hconj_eval : ∀ z : ℂ, (Complex.conjCLE : ℂ →L[ℝ] ℂ) z = starRingEnd ℂ z := fun _ ↦ rfl
  rw [fderivDivergence_apply, Fin.sum_univ_two]
  change fderiv ℝ (fun y ↦ (fderiv ℝ w y e1 * fc y).im) x e0 +
    fderiv ℝ (fun y ↦ -(fderiv ℝ w y e0 * fc y).im) x e1 = _
  rw [him0, him1]; simp only [neg_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    smul_eq_mul, Complex.imCLM_apply, hconj_eval, hsymm, Complex.add_im, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, fc]; ring

private lemma pointwise_chiral_identity (h μ : ℝ) {w : R2 → ℂ} (hw : ContDiff ℝ 2 w) (x : R2) :
    let c : ℝ := example9ExpCoeff μ; let t : ℝ := (c + μ / 2) / (2 * c)
    t * ‖chiralOp 1 h μ w x‖ ^ 2 + (1 - t) * ‖chiralOp (-1) h μ w x‖ ^ 2 =
      (‖magMomentum h μ example9A w x‖ ^ 2 + example9V x * ‖w x‖ ^ 2 -
        2 * c * h * ‖w x‖ ^ 2) + (c * h * fderivDivergence (divField1 w) x -
          (μ * h ^ 2 / (2 * c)) * fderivDivergence (divField2 w) x) := by
  intro c t; have hc_ne : c ≠ 0 := (example9ExpCoeff_pos μ).ne'
  have hc_sq : c ^ 2 = 1 + μ ^ 2 / 4 := example9ExpCoeff_sq μ
  rw [norm_sq_magMomentum, Fin.sum_univ_two, example9V_apply, norm_sq_r2,
    fderivDivergence_divField1 hw x, fderivDivergence_divField2 hw x]
  simp only [chiralOp, example9A_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.sq_norm, Complex.normSq_apply]
  change _ = _ + (c * h * _ - μ * h ^ 2 / (2 * c) * _)
  simp only [e0, e1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  dsimp only [t]; field_simp [hc_ne]
  linear_combination (4 * c * ((w x).re ^ 2 + (w x).im ^ 2) * (x 0 ^ 2 + x 1 ^ 2)) * hc_sq

private lemma integrable_fderiv_of_energy {h : ℝ} (hh : 0 < h) (μ : ℝ) {w : R2 → ℂ}
    (hw : ContDiff ℝ 2 w) (hm2 : Integrable (fun x ↦ ‖magMomentum h μ example9A w x‖ ^ 2))
    (hV2 : Integrable (fun x ↦ example9V x * ‖w x‖ ^ 2)) (j : Fin 2) :
    Integrable (fun x ↦ ‖fderiv ℝ w x (ej j)‖ ^ 2) := by
  have hcont : Continuous fun x : R2 ↦ ‖fderiv ℝ w x (ej j)‖ ^ 2 :=
    ((hw.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2
  refine (((hm2.const_mul 2).add (hV2.const_mul (μ ^ 2 / 2))).const_mul (h⁻¹ ^ 2)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have heq : (-Complex.I * (h : ℂ)) * fderiv ℝ w x (ej j) =
      magMomentum h μ example9A w x j + ((μ * example9A x j : ℝ) : ℂ) * w x := by
    rw [magMomentum_apply, WithLp.ofLp_toLp]; ring
  have hnorm_lhs : ‖(-Complex.I * (h : ℂ)) * fderiv ℝ w x (ej j)‖ ^ 2 =
      h ^ 2 * ‖fderiv ℝ w x (ej j)‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hh.le, mul_pow]
  have hnorm_m := (sq_le_sq₀ (norm_nonneg (magMomentum h μ example9A w x j))
    (norm_nonneg _)).mpr (PiLp.norm_apply_le _ j)
  have hnorm_A : example9A x j ^ 2 ≤ (1 / 4 : ℝ) * example9V x := by
    rw [example9V_apply, norm_sq_r2]
    fin_cases j <;> simp [example9A_apply] <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hnorm_rhs : ‖magMomentum h μ example9A w x j + ((μ * example9A x j : ℝ) : ℂ) * w x‖ ^ 2 ≤
      2 * ‖magMomentum h μ example9A w x‖ ^ 2 + (μ ^ 2 / 2) * (example9V x * ‖w x‖ ^ 2) := by
    refine norm_sq_add_le.trans (add_le_add (by linarith) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hnorm_A (mul_nonneg (sq_nonneg μ) (sq_nonneg ‖w x‖))]
  have hbound : h ^ 2 * ‖fderiv ℝ w x (ej j)‖ ^ 2 ≤ 2 * ‖magMomentum h μ example9A w x‖ ^ 2 +
      (μ ^ 2 / 2) * (example9V x * ‖w x‖ ^ 2) := by rw [← hnorm_lhs, heq]; exact hnorm_rhs
  simpa [mul_inv, ← mul_assoc, hh.ne'] using mul_le_mul_of_nonneg_left hbound (sq_nonneg h⁻¹)

private lemma integrable_chiralOp_sq {s : ℝ} (hs : s = 1 ∨ s = -1) {h : ℝ} (hh : 0 < h) (μ : ℝ)
    {w : R2 → ℂ} (hw : ContDiff ℝ 2 w)
    (hm2 : Integrable (fun x ↦ ‖magMomentum h μ example9A w x‖ ^ 2))
    (hV2 : Integrable (fun x ↦ example9V x * ‖w x‖ ^ 2)) :
    Integrable (fun x ↦ ‖chiralOp s h μ w x‖ ^ 2) := by
  let c := example9ExpCoeff μ; have hc_pos := example9ExpCoeff_pos μ
  have hf0 := integrable_fderiv_of_energy hh μ hw hm2 hV2 0
  have hf1 := integrable_fderiv_of_energy hh μ hw hm2 hV2 1
  have hxw2 : Integrable (fun x : R2 ↦ ‖x‖ ^ 2 * ‖w x‖ ^ 2) := by
    simpa only [example9V_def] using hV2
  refine (((((hf0.add hf1).const_mul (h ^ 2)).add (hxw2.const_mul (c ^ 2))).const_mul 4)).mono'
    ((continuous_chiralOp s hw).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : ‖chiralOp s h μ w x‖ ^ 2 ≤
      2 * ‖(h : ℂ) * (fderiv ℝ w x e0 + (s : ℂ) * Complex.I * fderiv ℝ w x e1)‖ ^ 2 +
        2 * ‖((c : ℂ) * ((x 0 : ℂ) + (s : ℂ) * Complex.I * (x 1 : ℂ))) * w x‖ ^ 2 :=
    norm_sq_add_le
  have h2 : ‖(h : ℂ) * (fderiv ℝ w x e0 + (s : ℂ) * Complex.I * fderiv ℝ w x e1)‖ ^ 2 ≤
      2 * h ^ 2 * (‖fderiv ℝ w x e0‖ ^ 2 + ‖fderiv ℝ w x e1‖ ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le, mul_pow]
    have ha := norm_sq_add_le (a := fderiv ℝ w x e0) (b := (s : ℂ) * Complex.I * fderiv ℝ w x e1)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, mul_pow,
      sq_abs, hs2, one_mul] at ha; nlinarith [sq_nonneg h]
  have h3 : ‖((c : ℂ) * ((x 0 : ℂ) + (s : ℂ) * Complex.I * (x 1 : ℂ))) * w x‖ ^ 2 =
      c ^ 2 * (‖x‖ ^ 2 * ‖w x‖ ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow, mul_pow,
      Complex.sq_norm, Complex.normSq_apply, norm_sq_r2]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    linear_combination (x 1 ^ 2 * c ^ 2 * ‖w x‖ ^ 2) * hs2
  change _ ≤ 4 * (h ^ 2 * (‖fderiv ℝ w x e0‖ ^ 2 + ‖fderiv ℝ w x e1‖ ^ 2) +
    c ^ 2 * (‖x‖ ^ 2 * ‖w x‖ ^ 2))
  linarith [mul_nonneg (sq_nonneg c) (mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖w x‖))]

private lemma example9_variational_identity {h : ℝ} (hh : 0 < h) (μ : ℝ) {w : R2 → ℂ}
    (hw : ContDiff ℝ 2 w) (hw2 : Integrable (fun x ↦ ‖w x‖ ^ 2))
    (hm2 : Integrable (fun x ↦ ‖magMomentum h μ example9A w x‖ ^ 2))
    (hV2 : Integrable (fun x ↦ example9V x * ‖w x‖ ^ 2)) :
    let c : ℝ := example9ExpCoeff μ; let t : ℝ := (c + μ / 2) / (2 * c)
    ∫ x, (t * ‖chiralOp 1 h μ w x‖ ^ 2 + (1 - t) * ‖chiralOp (-1) h μ w x‖ ^ 2) =
      ∫ x, (‖magMomentum h μ example9A w x‖ ^ 2 + example9V x * ‖w x‖ ^ 2 -
        2 * c * h * ‖w x‖ ^ 2) := by
  intro c t; have hc_pos := example9ExpCoeff_pos μ
  let lhs : R2 → ℝ := fun x ↦
    t * ‖chiralOp 1 h μ w x‖ ^ 2 + (1 - t) * ‖chiralOp (-1) h μ w x‖ ^ 2
  let rhs : R2 → ℝ := fun x ↦
    ‖magMomentum h μ example9A w x‖ ^ 2 + example9V x * ‖w x‖ ^ 2 - 2 * c * h * ‖w x‖ ^ 2
  change ∫ x, lhs x = ∫ x, rhs x
  have hf0 := integrable_fderiv_of_energy hh μ hw hm2 hV2 0
  have hf1 := integrable_fderiv_of_energy hh μ hw hm2 hV2 1
  have hLHS_int : Integrable lhs volume :=
    ((integrable_chiralOp_sq (Or.inl rfl) hh μ hw hm2 hV2).const_mul t).add
      ((integrable_chiralOp_sq (Or.inr rfl) hh μ hw hm2 hV2).const_mul (1 - t))
  have hRHS_int : Integrable rhs volume := (hm2.add hV2).sub (hw2.const_mul (2 * c * h))
  let G : R2 → R2 := fun y ↦ (c * h) • divField1 w y - (μ * h ^ 2 / (2 * c)) • divField2 w y
  have hG : ContDiff ℝ 1 G := ((contDiff_divField1 hw).const_smul (c * h)).sub
    ((contDiff_divField2 hw).const_smul (μ * h ^ 2 / (2 * c)))
  have hdivG (x : R2) : fderivDivergence G x = c * h * fderivDivergence (divField1 w) x -
      (μ * h ^ 2 / (2 * c)) * fderivDivergence (divField2 w) x := by
    rw [fderivDivergence_apply, fderivDivergence_apply, fderivDivergence_apply]
    have hterm (j : Fin 2) : fderiv ℝ (fun y ↦ G y j) x (ej j) =
        c * h * fderiv ℝ (fun y ↦ divField1 w y j) x (ej j) -
          (μ * h ^ 2 / (2 * c)) * fderiv ℝ (fun y ↦ divField2 w y j) x (ej j) := by
      have hd1 : DifferentiableAt ℝ (fun y ↦ divField1 w y j) x :=
        (pR j).differentiableAt.comp x ((contDiff_divField1 hw).differentiable one_ne_zero x)
      have hd2 : DifferentiableAt ℝ (fun y ↦ divField2 w y j) x :=
        (pR j).differentiableAt.comp x ((contDiff_divField2 hw).differentiable one_ne_zero x)
      change fderiv ℝ (fun y ↦ (c * h) * divField1 w y j -
        (μ * h ^ 2 / (2 * c)) * divField2 w y j) x (ej j) = _
      rw [((hd1.hasFDerivAt.const_mul (c * h)).fun_sub
        (hd2.hasFDerivAt.const_mul (μ * h ^ 2 / (2 * c)))).fderiv]; simp [smul_eq_mul]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  let b : ContDiffBump (0 : R2) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : R2, ‖fderiv ℝ (b : R2 → ℝ) x‖ ≤ C :=
    let ⟨C, hC⟩ := ((b.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm
      |>.bddAbove_range_of_hasCompactSupport (b.hasCompactSupport.fderiv ℝ).norm
    ⟨C, fun x ↦ hC ⟨x, rfl⟩⟩
  let η : ℕ → R2 → ℝ := fun n x ↦ b (((n : ℝ) + 1)⁻¹ • x)
  have hη_smooth (n : ℕ) : ContDiff ℝ ∞ (η n) := b.contDiff.comp (contDiff_const_smul _)
  have hη_fd_lim (x : R2) : Tendsto (fun n ↦ fderiv ℝ (η n) x (G x)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hev : η n =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2
        (by linarith : ‖x‖ < (n : ℝ) + 1))] with z hz
      apply b.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn')]
      exact (inv_mul_le_iff₀ hn').2 (by linarith [mem_ball_zero_iff.1 hz])
    rw [hev.fderiv_eq]; simp
  have hG2_int : Integrable (fun x ↦ ‖divField2 w x‖) := by
    refine (hw2.add ((hf0.add hf1).div_const 2)).mono'
      (contDiff_divField2 hw).continuous.norm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hsq : ‖divField2 w x‖ ^ 2 = (fderiv ℝ w x e1 * starRingEnd ℂ (w x)).im ^ 2 +
        (fderiv ℝ w x e0 * starRingEnd ℂ (w x)).im ^ 2 := by
      rw [divField2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]; ring
    have him_sq (v : R2) : (fderiv ℝ w x v * starRingEnd ℂ (w x)).im ^ 2 ≤
        ‖fderiv ℝ w x v‖ ^ 2 * ‖w x‖ ^ 2 := by
      have hle := (Complex.abs_im_le_norm (fderiv ℝ w x v * starRingEnd ℂ (w x))).trans_eq
        (by rw [norm_mul, Complex.norm_conj])
      simpa [sq_abs, mul_pow] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hle
    have hnn : 0 ≤ ‖w x‖ ^ 2 + (‖fderiv ℝ w x e0‖ ^ 2 + ‖fderiv ℝ w x e1‖ ^ 2) / 2 := by
      positivity
    refine (sq_le_sq₀ (norm_nonneg _) hnn).mp ?_
    rw [hsq]; nlinarith [him_sq e0, him_sq e1, sq_nonneg (‖w x‖ ^ 2 - (‖fderiv ℝ w x e0‖ ^ 2 +
      ‖fderiv ℝ w x e1‖ ^ 2) / 2), sq_nonneg ‖w x‖, sq_nonneg ‖fderiv ℝ w x e0‖,
      sq_nonneg ‖fderiv ℝ w x e1‖]
  have hη_bound (n : ℕ) (x : R2) : |fderiv ℝ (η n) x (G x)| ≤
      (2 * C * c * h) * ‖w x‖ ^ 2 + C * |μ * h ^ 2 / (2 * c)| * ‖divField2 w x‖ := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hfd_norm : ‖fderiv ℝ (η n) x‖ ≤ ((n : ℝ) + 1)⁻¹ * C := by
      have hcmp : fderiv ℝ (fun y : R2 ↦ b (((n : ℝ) + 1)⁻¹ • y)) x = _ :=
        (((b.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp x
          (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ R2).hasFDerivAt).fderiv
      have hfd_eq : fderiv ℝ (η n) x =
          ((n : ℝ) + 1)⁻¹ • fderiv ℝ (b : R2 → ℝ) (((n : ℝ) + 1)⁻¹ • x) := by
        change fderiv ℝ (fun y : R2 ↦ b (((n : ℝ) + 1)⁻¹ • y)) x = _; rw [hcmp]; ext z; simp
      rw [hfd_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
      exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr hn.le)
    by_cases hgt : 2 * ((n : ℝ) + 1) < ‖x‖
    · have hev : η n =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with z hz
        apply b.zero_of_le_dist; rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hn)]; exact (le_inv_mul_iff₀ hn).2 (by linarith)
      rw [hev.fderiv_eq]; simp only [fderiv_zero, Pi.zero_apply, zero_apply, abs_zero]; positivity
    · push Not at hgt
      have hfd1 : |fderiv ℝ (η n) x ((c * h) • divField1 w x)| ≤ (2 * C * c * h) * ‖w x‖ ^ 2 := by
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (mul_pos hc_pos hh),
          ← Real.norm_eq_abs (fderiv ℝ (η n) x (divField1 w x))]
        have hdiv1 : ‖divField1 w x‖ = ‖w x‖ ^ 2 * ‖x‖ := by
          dsimp only [divField1]; rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        have ha := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hfd_norm hdiv1.le (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hn.le) hC0))
        have hm : ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ 2 := by rw [inv_mul_le_iff₀ hn]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hm (mul_nonneg hC0 (sq_nonneg ‖w x‖)),
          mul_pos hc_pos hh]
      have hfd2 : |fderiv ℝ (η n) x ((μ * h ^ 2 / (2 * c)) • divField2 w x)| ≤
          C * |μ * h ^ 2 / (2 * c)| * ‖divField2 w x‖ := by
        rw [map_smul, smul_eq_mul, abs_mul, ← Real.norm_eq_abs (fderiv ℝ (η n) x (divField2 w x))]
        have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have ha : ‖fderiv ℝ (η n) x (divField2 w x)‖ ≤ C * ‖divField2 w x‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hfd_norm.trans (by nlinarith)) (norm_nonneg _))
        nlinarith [mul_le_mul_of_nonneg_left ha (abs_nonneg (μ * h ^ 2 / (2 * c)))]
      rw [show fderiv ℝ (η n) x (G x) = fderiv ℝ (η n) x ((c * h) • divField1 w x) -
        fderiv ℝ (η n) x ((μ * h ^ 2 / (2 * c)) • divField2 w x) by dsimp only [G]; rw [map_sub]]
      exact (abs_sub _ _).trans (add_le_add hfd1 hfd2)
  have hint_bump {f : R2 → ℝ} (hf : Integrable f volume) (n : ℕ) :
      Integrable (fun x : R2 ↦ η n x * f x) := hf.norm.mono'
    ((hη_smooth n).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun x ↦
      by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg b.nonneg]
         exact mul_le_of_le_one_left (abs_nonneg _) b.le_one)
  have hηG_int (n : ℕ) : Integrable (fun x : R2 ↦ fderiv ℝ (η n) x (G x)) :=
    ((hw2.const_mul _).add (hG2_int.const_mul _)).mono'
      (((hη_smooth n).continuous_fderiv (by simp)).clm_apply hG.continuous).aestronglyMeasurable
      (ae_of_all _ fun x ↦ hη_bound n x)
  have hEq_n (n : ℕ) :
      ∫ x : R2, η n x * lhs x = (∫ x : R2, η n x * rhs x) - ∫ x : R2, fderiv ℝ (η n) x (G x) := by
    have hzero : ∫ x : R2, (η n x * fderivDivergence G x + fderiv ℝ (η n) x (G x)) = 0 :=
      integral_fderivDivergence_cutoff_eq_zero b rfl hG (by positivity)
    have hpt3 : (fun x : R2 ↦ η n x * fderivDivergence G x + fderiv ℝ (η n) x (G x)) =
        fun x ↦ η n x * lhs x - η n x * rhs x + fderiv ℝ (η n) x (G x) := by
      ext x; have hid := pointwise_chiral_identity h μ hw x; dsimp only [lhs, rhs, c, t] at hid ⊢
      rw [← hdivG x] at hid; rw [hid]; ring
    have hsub_int : Integrable (fun x : R2 ↦ η n x * lhs x - η n x * rhs x) volume :=
      (hint_bump hLHS_int n).sub (hint_bump hRHS_int n)
    rw [hpt3, integral_add hsub_int (hηG_int n),
      integral_sub (hint_bump hLHS_int n) (hint_bump hRHS_int n)] at hzero; linarith
  have hR2_tend : Tendsto (fun n ↦ ∫ x : R2, fderiv ℝ (η n) x (G x)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ x : R2, (0 : ℝ) by simp]
    exact tendsto_integral_of_dominated_convergence _ (fun n ↦ (hηG_int n).aestronglyMeasurable)
      ((hw2.const_mul _).add (hG2_int.const_mul _))
      (fun n ↦ ae_of_all _ fun x ↦ hη_bound n x) (ae_of_all _ fun x ↦ hη_fd_lim x)
  have hR_tend := (tendsto_integral_bump_mul b hRHS_int).sub hR2_tend; rw [sub_zero] at hR_tend
  exact tendsto_nhds_unique (tendsto_integral_bump_mul b hLHS_int)
    (hR_tend.congr fun n ↦ (hEq_n n).symm)

/-- For `h > 0` and any `μ : ℝ`, `(2 * example9ExpCoeff μ * h, example9GroundState h μ)` is a
normalized non-degenerate whole-space ground state of Example (9). -/
theorem example9_groundState {h : ℝ} (hh : 0 < h) (μ : ℝ) :
    IsNormalizedWholeSpaceGroundState h μ example9A example9V
      (2 * example9ExpCoeff μ * h) (example9GroundState h μ) := by
  rw [isNormalizedWholeSpaceGroundState_iff]
  obtain ⟨hnorm_int, hnorm_eq⟩ := example9GroundState_norm_sq_integral hh μ
  refine ⟨example9GroundState_contDiff h μ, hnorm_int, hnorm_eq,
    example9GroundState_eigen hh μ, fun w hw hw2 hm2 hV2 ↦ ?_⟩
  let c : ℝ := example9ExpCoeff μ; let t : ℝ := (c + μ / 2) / (2 * c)
  let lhs : R2 → ℝ := fun x ↦
    t * ‖chiralOp 1 h μ w x‖ ^ 2 + (1 - t) * ‖chiralOp (-1) h μ w x‖ ^ 2
  have hc_pos := example9ExpCoeff_pos μ; have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_gt : |μ| / 2 < c := (sq_lt_sq₀ (by positivity) hc_pos.le).mp
    (by rw [div_pow, sq_abs, example9ExpCoeff_sq]; linarith)
  have ht_pos : 0 < t := div_pos (by linarith [neg_le_abs μ]) (by positivity)
  have ht_lt1 : 0 < 1 - t := by
    rw [show 1 - t = (c - μ / 2) / (2 * c) by dsimp only [t]; field_simp [hc_ne]; ring]
    exact div_pos (by linarith [le_abs_self μ]) (by positivity)
  have hid := example9_variational_identity hh μ hw hw2 hm2 hV2; dsimp only at hid
  have hint_sub : ∫ x, (‖magMomentum h μ example9A w x‖ ^ 2 + example9V x * ‖w x‖ ^ 2 -
      2 * c * h * ‖w x‖ ^ 2) = (∫ x, (‖magMomentum h μ example9A w x‖ ^ 2 +
        example9V x * ‖w x‖ ^ 2)) - (2 * c * h) * ∫ x, ‖w x‖ ^ 2 := by
    rw [integral_sub (show Integrable (fun x ↦ ‖magMomentum h μ example9A w x‖ ^ 2 +
        example9V x * ‖w x‖ ^ 2) _ from hm2.add hV2) (hw2.const_mul _), integral_const_mul]
  have hnonneg : 0 ≤ ∫ x, lhs x := integral_nonneg fun x ↦
    add_nonneg (mul_nonneg ht_pos.le (sq_nonneg _)) (mul_nonneg ht_lt1.le (sq_nonneg _))
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hzero_int : ∫ x, lhs x = 0 := by linarith
  have hint_fn : Integrable lhs volume :=
    ((integrable_chiralOp_sq (Or.inl rfl) hh μ hw hm2 hV2).const_mul t).add
      ((integrable_chiralOp_sq (Or.inr rfl) hh μ hw hm2 hV2).const_mul (1 - t))
  have hcont_fn : Continuous lhs := (continuous_const.mul ((continuous_chiralOp 1 hw).norm.pow
    2)).add (continuous_const.mul ((continuous_chiralOp (-1) hw).norm.pow 2))
  have hzero_all := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg (fun x ↦ add_nonneg
    (mul_nonneg ht_pos.le (sq_nonneg _)) (mul_nonneg ht_lt1.le (sq_nonneg _)))
    hint_fn).1 hzero_int) hcont_fn continuous_const
  have hderiv_eq (x : R2) : fderiv ℝ w x e0 = -((c / h : ℝ) : ℂ) * (x 0 : ℂ) * w x ∧
      fderiv ℝ w x e1 = -((c / h : ℝ) : ℂ) * (x 1 : ℂ) * w x := by
    have hx := congrFun hzero_all x; dsimp only [lhs, Pi.zero_apply] at hx
    have hp0 : chiralOp 1 h μ w x = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by
      nlinarith [sq_nonneg ‖chiralOp 1 h μ w x‖, sq_nonneg ‖chiralOp (-1) h μ w x‖]))
    have hm0 : chiralOp (-1) h μ w x = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by
      nlinarith [sq_nonneg ‖chiralOp 1 h μ w x‖, sq_nonneg ‖chiralOp (-1) h μ w x‖]))
    dsimp only [chiralOp] at hp0 hm0
    have h0' : (h : ℂ) * fderiv ℝ w x e0 + (c : ℂ) * (x 0 : ℂ) * w x = 0 :=
      (mul_eq_zero.mp (by push_cast at hp0 hm0; linear_combination hp0 + hm0 : 2 *
        ((h : ℂ) * fderiv ℝ w x e0 + (c : ℂ) * (x 0 : ℂ) * w x) = 0)).resolve_left two_ne_zero
    have h1' : (h : ℂ) * fderiv ℝ w x e1 + (c : ℂ) * (x 1 : ℂ) * w x = 0 :=
      (mul_eq_zero.mp (by push_cast at hp0 hm0; linear_combination hp0 - hm0 : 2 * Complex.I *
        ((h : ℂ) * fderiv ℝ w x e1 + (c : ℂ) * (x 1 : ℂ) * w x) = 0)).resolve_left
        (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have hc0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have hinv : (h : ℂ) * -((c / h : ℝ) : ℂ) = -(c : ℂ) := by push_cast; field_simp [hc0]
    constructor <;> apply mul_left_cancel₀ hc0 <;> rw [← mul_assoc, ← mul_assoc, hinv]
    · linear_combination h0'
    · linear_combination h1'
  let g : R2 → ℂ := fun y ↦ ((Real.exp (c * ‖y‖ ^ 2 / (2 * h)) : ℝ) : ℂ) * w y
  have hexp_cd : ContDiff ℝ ∞ (fun y : R2 ↦ Real.exp (c * ‖y‖ ^ 2 / (2 * h))) :=
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const (2 * h)).exp
  have hg_diff : Differentiable ℝ g := (Complex.ofRealCLM.differentiable.comp
    (hexp_cd.differentiable (by simp))).mul (hw.differentiable (by norm_num))
  have hg_fd_zero (x : R2) : fderiv ℝ g x = 0 := by
    have harg : HasFDerivAt (fun y : R2 ↦ c * ‖y‖ ^ 2 / (2 * h)) ((c / h) • innerSL ℝ x) x :=
      (hasFDerivAt_mul_norm_sq_div c (2 * h) x).congr_fderiv
        (by ext z; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring)
    have hr_fd : HasFDerivAt (fun y : R2 ↦ Real.exp (c * ‖y‖ ^ 2 / (2 * h)))
        ((c / h * Real.exp (c * ‖x‖ ^ 2 / (2 * h))) • innerSL ℝ x) x := harg.exp.congr_fderiv
      (by ext z; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring)
    have hmul : fderiv ℝ (fun y ↦ ((Real.exp (c * ‖y‖ ^ 2 / (2 * h)) : ℝ) : ℂ) * w y) x = _ :=
      ((Complex.ofRealCLM.hasFDerivAt.comp x hr_fd).fun_mul
        (hw.differentiable (by norm_num) x).hasFDerivAt).fderiv
    have h_ej : ∀ (v : R2) (j : Fin 2), ⟪x, v⟫_ℝ = x j →
        fderiv ℝ w x v = -((c / h : ℝ) : ℂ) * (x j : ℂ) * w x →
        fderiv ℝ (fun y ↦ ((Real.exp (c * ‖y‖ ^ 2 / (2 * h)) : ℝ) : ℂ) * w y) x v = 0 :=
      fun v j hv hd ↦ by
        rw [hmul]; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, innerSL_apply_apply]
        rw [hv, hd]; push_cast; ring
    exact clm_eq_zero_of_apply_e0_e1
      (h_ej e0 0 (by simp [e0, EuclideanSpace.inner_single_right]) (hderiv_eq x).1)
      (h_ej e1 1 (by simp [e1, EuclideanSpace.inner_single_right]) (hderiv_eq x).2)
  let amp : ℝ := Real.sqrt (c / (Real.pi * h)); refine ⟨w 0 / (amp : ℂ), fun x ↦ ?_⟩
  have hgx := is_const_of_fderiv_eq_zero hg_diff hg_fd_zero x 0; dsimp only [g] at hgx
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, Real.exp_zero, Complex.ofReal_one, one_mul] at hgx
  have hprod : ((Real.exp (-c * ‖x‖ ^ 2 / (2 * h)) : ℝ) : ℂ) *
      ((Real.exp (c * ‖x‖ ^ 2 / (2 * h)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -c * ‖x‖ ^ 2 / (2 * h) +
      c * ‖x‖ ^ 2 / (2 * h) = 0 by ring, Real.exp_zero, Complex.ofReal_one]
  have hamp_ne : (amp : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  calc w x = (((Real.exp (-c * ‖x‖ ^ 2 / (2 * h)) : ℝ) : ℂ) *
          ((Real.exp (c * ‖x‖ ^ 2 / (2 * h)) : ℝ) : ℂ)) * w x := by rw [hprod, one_mul]
    _ = ((Real.exp (-c * ‖x‖ ^ 2 / (2 * h)) : ℝ) : ℂ) * w 0 := by rw [mul_assoc, hgx]
    _ = (w 0 / (amp : ℂ)) * example9GroundState h μ x := by
        rw [example9GroundState_apply, Complex.ofReal_mul]
        change _ = (w 0 / (amp : ℂ)) *
          ((amp : ℂ) * ((Real.exp (-c * ‖x‖ ^ 2 / (2 * h)) : ℝ) : ℂ))
        field_simp [hamp_ne]

private lemma magSchrodingerOp_const_smul {d : ℕ} (h μ : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℂ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    magSchrodingerOp h μ A V (c • f) x = c * magSchrodingerOp h μ A V f x := by
  rw [magSchrodingerOp_apply, magSchrodingerOp_apply]
  have hterm (j : Fin d) : (-Complex.I * (h : ℂ)) *
        fderiv ℝ (fun y ↦ magMomentum h μ A (c • f) y j) x (EuclideanSpace.single j 1) -
      ((μ * A x j : ℝ) : ℂ) * magMomentum h μ A (c • f) x j =
      c * ((-Complex.I * (h : ℂ)) *
          fderiv ℝ (fun y ↦ magMomentum h μ A f y j) x (EuclideanSpace.single j 1) -
        ((μ * A x j : ℝ) : ℂ) * magMomentum h μ A f x j) := by
    have hfun : (fun y ↦ magMomentum h μ A (c • f) y j) =
        c • (fun y ↦ magMomentum h μ A f y j) := funext fun y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, magMomentum_const_smul, PiLp.smul_apply]
    have hm := magMomentum_const_smul (A := A) h μ c f x
    rw [hfun, fderiv_const_smul_field]
    simp only [Pi.smul_apply, smul_apply, smul_eq_mul, hm, PiLp.smul_apply]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Refutation of the factor-of-2 eigenvalue typo $\lambda_A(h) = c(\mu) h$ in Eq. (9)
(`JPCS_QTS12_Rouleux.tex`, line 277) for any nonzero constant prefactor `Const : ℂ`:
$u(x) = \mathrm{Const} \exp(-c(\mu)\|x\|^2/(2h))$ satisfies $P_A u(0) \ne c(\mu) h\,u(0)$
and hence is not a whole-space ground state at eigenvalue $c(\mu) h$. -/
theorem example9_typo_refuted {h : ℝ} (hh : 0 < h) (μ : ℝ) {Const : ℂ} (hConst : Const ≠ 0) :
    let u : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
      Const * ((Real.exp (-example9ExpCoeff μ * ‖x‖ ^ 2 / (2 * h)) : ℝ) : ℂ)
    magSchrodingerOp h μ example9A example9V u 0 ≠ (example9ExpCoeff μ * h : ℂ) * u 0 ∧
      ¬ IsNormalizedWholeSpaceGroundState h μ example9A example9V (example9ExpCoeff μ * h) u := by
  intro u
  let amp : ℝ := Real.sqrt (example9ExpCoeff μ / (Real.pi * h))
  have hamp_pos : 0 < amp := Real.sqrt_pos.mpr (div_pos (example9ExpCoeff_pos μ) (by positivity))
  have hamp_ne : (amp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hamp_pos.ne'
  let α : ℂ := Const / (amp : ℂ)
  have hu_eq : u = α • example9GroundState h μ := funext fun x ↦ by
    dsimp only [u, α, Pi.smul_apply, smul_eq_mul]
    rw [example9GroundState_apply, Complex.ofReal_mul]
    change Const * _ = (Const / (amp : ℂ)) *
      ((amp : ℂ) * ((Real.exp (-example9ExpCoeff μ * ‖x‖ ^ 2 / (2 * h)) : ℝ) : ℂ))
    field_simp [hamp_ne]
  have heig0 : magSchrodingerOp h μ example9A example9V u 0 =
      ((2 * example9ExpCoeff μ * h : ℝ) : ℂ) * u 0 := by
    rw [hu_eq, magSchrodingerOp_const_smul, example9GroundState_eigen hh μ 0]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hu0 : u 0 ≠ 0 := by simpa [u] using hConst
  have hneq : magSchrodingerOp h μ example9A example9V u 0 ≠
      ((example9ExpCoeff μ * h : ℝ) : ℂ) * u 0 := by
    intro heq; rw [heig0] at heq
    have hreal : 2 * example9ExpCoeff μ * h = example9ExpCoeff μ * h := by
      exact_mod_cast mul_right_cancel₀ hu0 heq
    nlinarith [example9ExpCoeff_pos μ]
  refine ⟨by push_cast at hneq; exact hneq, fun hgs ↦ ?_⟩
  have heig := (isNormalizedWholeSpaceGroundState_iff.mp hgs).2.2.2.1 0
  push_cast at heig hneq; exact hneq heig

end Example9

end Papers.arxiv_2310_08190

end
