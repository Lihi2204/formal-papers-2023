module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Infinite order
   differential operators associated with superoscillations in the half-plane barrier",
   arXiv:2305.19715 (v1), https://arxiv.org/abs/2305.19715v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexErfc
public import Papers.arxiv_2305_19715.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Estimates, Holomorphicity, and Specializations of the Half-Plane Green's Function

This module develops the analytic properties of the auxiliary function $\Lambda$, the reduced
Green's function $\widetilde{G}_{D,N}$, the complexified radial Green's function $G_{D,N}$, and
the spatial Neumann kernel specialization at $\mathbf{e}_2 = (0, 1)$, all under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2305_19715.lambdaFun_eq_cexp_mul_erfc`,
  `Papers.arxiv_2305_19715.differentiable_lambdaFun`,
  `Papers.arxiv_2305_19715.analyticAt_lambdaFun`,
  `Papers.arxiv_2305_19715.continuous_lambdaFun`,
  `Papers.arxiv_2305_19715.norm_lambdaFun_le`,
  `Papers.arxiv_2305_19715.lambdaFun_add_lambdaFun_neg`: representation $\Lambda(z) = e^{z^2}
  \mathrm{erfc}(z)$, entireness, growth bound $|\Lambda(z)| \le 2 e^{|z|^2}$, and reflection
  identity $\Lambda(z) + \Lambda(-z) = 2 e^{z^2}$.
* `Papers.arxiv_2305_19715.differentiableOn_greenFunRed`,
  `Papers.arxiv_2305_19715.analyticOnNhd_greenFunRed`,
  `Papers.arxiv_2305_19715.continuousOn_greenFunRed_prod`,
  `Papers.arxiv_2305_19715.continuousOn_greenFunRad_rotated`,
  `Papers.arxiv_2305_19715.continuousOn_greenFunRed_halfPlane`: right-half-plane
  holomorphicity and joint/slice continuity of $\widetilde{G}_{D,N}$ and rotated $G_{D,N}$.
* `Papers.arxiv_2305_19715.norm_greenFunRed_le`,
  `Papers.arxiv_2305_19715.norm_greenFunRad_rotated_le`,
  `Papers.arxiv_2305_19715.norm_greenFun_le`,
  `Papers.arxiv_2305_19715.continuousOn_greenFun`: exponential growth estimates and continuity
  of $G_{D,N}$.
* `Papers.arxiv_2305_19715.e₂`, `Papers.arxiv_2305_19715.e₂_def`,
  `Papers.arxiv_2305_19715.e₂_mem_halfPlaneOmega`,
  `Papers.arxiv_2305_19715.polarRadius_e₂`, `Papers.arxiv_2305_19715.polarAngle_e₂`,
  `Papers.arxiv_2305_19715.greenFun_neumann_at_e2`: Neumann Green's function collapse to the
  free heat kernel at $\mathbf{x} = (0, 1)$.

## Source correspondence

* `main.tex` (`arXiv:2305.19715v1`, Section 2, L188–198,
  L233–264, `Eq_Lambda`, `Eq_Gtilde`, `Eq_Gtilde_estimate`): $\Lambda$ identity, holomorphicity
  and estimates of $\widetilde{G}_{D,N}$ and $G_{D,N}$.

## Formalization Notes

* Supports Erratum #1 (`main.tex:380`, `Eq_U_continuity`): `greenFun_neumann_at_e2` proves that at
  $\mathbf{x} = (0, 1)$, the Neumann Green's function collapses to the free 2D heat kernel, which
  is needed to construct the counterexample to the paper's stated continuity bound on
  $\mathcal{A}_1(\mathbb{C}^2)$ in downstream operator modules.
-/

public section

open scoped Real ENNReal Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2305_19715

/-! ### Properties of $\Lambda$ -/

/-- Closed-form identity $\Lambda(z) = e^{z^2} \mathrm{erfc}(z)$ for all
$z \in \mathbb{C}$. -/
theorem lambdaFun_eq_cexp_mul_erfc (z : ℂ) :
    lambdaFun z = Complex.exp (z ^ 2) * Complex.erfc z := by
  rw [lambdaFun_def, Complex.erfc_eq_integral_Ioi z, mul_left_comm]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine congr_arg _ (funext fun s ↦ ?_)
  rw [← Complex.exp_add]
  congr 1
  ring

/-- `lambdaFun` is entire (`Differentiable ℂ lambdaFun`). -/
@[fun_prop]
theorem differentiable_lambdaFun : Differentiable ℂ lambdaFun := by
  rw [show lambdaFun = fun z ↦ Complex.exp (z ^ 2) * Complex.erfc z from
    funext lambdaFun_eq_cexp_mul_erfc]
  exact (differentiable_id.pow 2).cexp.mul Complex.differentiable_erfc

/-- `lambdaFun` is complex analytic at every point `z : ℂ`. -/
theorem analyticAt_lambdaFun (z : ℂ) : AnalyticAt ℂ lambdaFun z := by
  rw [show lambdaFun = fun w ↦ Complex.exp (w ^ 2) * Complex.erfc w from
    funext lambdaFun_eq_cexp_mul_erfc]
  exact ((analyticAt_id.pow 2).cexp).mul (Complex.analyticAt_erfc z)

/-- `lambdaFun` is continuous on $\mathbb{C}$. -/
@[fun_prop]
theorem continuous_lambdaFun : Continuous lambdaFun :=
  differentiable_lambdaFun.continuous

/-- Exponential quadratic bound $|\Lambda(z)| \le 2 e^{|z|^2}$ for all $z \in \mathbb{C}$. -/
theorem norm_lambdaFun_le (z : ℂ) : ‖lambdaFun z‖ ≤ 2 * Real.exp (‖z‖ ^ 2) := by
  rw [lambdaFun_eq_cexp_mul_erfc, norm_mul, Complex.norm_exp]
  have hsq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]
    ring
  have herfc : ‖Complex.erfc z‖ ≤ Real.exp (z.im ^ 2) * 2 :=
    (Complex.norm_erfc_le_exp_im_sq_mul_erfc_re z).trans
      (mul_le_mul_of_nonneg_left (TauCeti.Real.erfc_lt_two z.re).le (Real.exp_pos _).le)
  have hbound : Real.exp (z.re ^ 2 - z.im ^ 2) * ‖Complex.erfc z‖ ≤
      2 * Real.exp (z.re ^ 2) := by
    calc Real.exp (z.re ^ 2 - z.im ^ 2) * ‖Complex.erfc z‖
        ≤ Real.exp (z.re ^ 2 - z.im ^ 2) * (Real.exp (z.im ^ 2) * 2) :=
          mul_le_mul_of_nonneg_left herfc (Real.exp_pos _).le
      _ = 2 * (Real.exp (z.re ^ 2 - z.im ^ 2) * Real.exp (z.im ^ 2)) := by ring
      _ = 2 * Real.exp (z.re ^ 2) := by rw [← Real.exp_add, sub_add_cancel]
  have hre : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg z.im]
  rw [hsq]
  exact hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by norm_num))

/-- Reflection identity $\Lambda(z) + \Lambda(-z) = 2 e^{z^2}$ for all $z \in \mathbb{C}$. -/
theorem lambdaFun_add_lambdaFun_neg (z : ℂ) :
    lambdaFun z + lambdaFun (-z) = 2 * Complex.exp (z ^ 2) := by
  rw [lambdaFun_eq_cexp_mul_erfc, lambdaFun_eq_cexp_mul_erfc, neg_sq, Complex.erfc_neg]
  ring

/-! ### Holomorphicity and Continuity of $\widetilde{G}_{D,N}$ and $G_{D,N}$ -/

private lemma ofReal_mul_mem_slitPlane {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.re) :
    (r : ℂ) * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  simp [mul_pos hr hz]

private lemma i_mul_ofReal_mem_slitPlane {t : ℝ} (ht : 0 < t) :
    Complex.I * (t : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  simp [ht.ne']

/-- For fixed $t > 0$, $\mathbf{x} \in \Omega$, and $\theta \in \mathbb{R}$, the reduced Green's
function $z \mapsto \widetilde{G}_{D,N}(t, \mathbf{x}, z(\cos\theta, \sin\theta))$ is complex
differentiable on $\mathbb{C}_{\Re > 0}$. -/
theorem differentiableOn_greenFunRed {t : ℝ} (_ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega) (θ : ℝ) (bc : BoundaryCond) :
    DifferentiableOn ℂ (fun z ↦ greenFunRed t x z θ bc) {z : ℂ | 0 < z.re} := by
  rw [show (fun z ↦ greenFunRed t x z θ bc) = fun z ↦
      Complex.exp (-((polarRadius x : ℂ) ^ 2 + 2 * (polarRadius x : ℂ) * z) /
          (4 * Complex.I * (t : ℂ))) / (8 * Complex.I * (Real.pi : ℂ) * (t : ℂ)) *
        (lambdaFun (((polarRadius x : ℂ) * z) ^ ((1 : ℂ) / 2) /
            (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2) *
              (Real.cos ((polarAngle x - θ) / 2) : ℂ)) +
          bc.sign * lambdaFun (-(((polarRadius x : ℂ) * z) ^ ((1 : ℂ) / 2) /
            (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2) *
              (Real.sin ((polarAngle x + θ) / 2) : ℂ)))) from
    funext fun z ↦ greenFunRed_def t x z θ bc]
  have hr : 0 < polarRadius x := polarRadius_pos hx
  have hw : DifferentiableOn ℂ
      (fun z : ℂ ↦ ((polarRadius x : ℂ) * z) ^ ((1 : ℂ) / 2) /
        (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2))
      {z : ℂ | 0 < z.re} := by
    refine (DifferentiableOn.cpow_const ?_ ?_).div_const _
    · exact (differentiable_id.const_mul (polarRadius x : ℂ)).differentiableOn
    · intro z hz
      exact ofReal_mul_mem_slitPlane hr hz
  have hexp : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp (-((polarRadius x : ℂ) ^ 2 + 2 * (polarRadius x : ℂ) * z) /
          (4 * Complex.I * (t : ℂ))) / (8 * Complex.I * (Real.pi : ℂ) * (t : ℂ)))
      {z : ℂ | 0 < z.re} :=
    ((((differentiable_const _).add (differentiable_id.const_mul _)).neg.div_const
      _).cexp.div_const _).differentiableOn
  have hlam1 : DifferentiableOn ℂ
      (fun z : ℂ ↦ lambdaFun (((polarRadius x : ℂ) * z) ^ ((1 : ℂ) / 2) /
        (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2) * (Real.cos ((polarAngle x - θ) / 2) : ℂ)))
      {z : ℂ | 0 < z.re} :=
    differentiable_lambdaFun.comp_differentiableOn (hw.mul_const _)
  have hlam2 : DifferentiableOn ℂ
      (fun z : ℂ ↦ lambdaFun (-(((polarRadius x : ℂ) * z) ^ ((1 : ℂ) / 2) /
        (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2) * (Real.sin ((polarAngle x + θ) / 2) : ℂ))))
      {z : ℂ | 0 < z.re} :=
    differentiable_lambdaFun.comp_differentiableOn (hw.mul_const _).neg
  exact hexp.mul (hlam1.add (hlam2.const_mul bc.sign))

/-- For fixed $t > 0$, $\mathbf{x} \in \Omega$, and $\theta \in \mathbb{R}$, the reduced Green's
function $z \mapsto \widetilde{G}_{D,N}(t, \mathbf{x}, z(\cos\theta, \sin\theta))$ is holomorphic
(`AnalyticOnNhd`) on $\mathbb{C}_{\Re > 0}$. -/
theorem analyticOnNhd_greenFunRed {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega) (θ : ℝ) (bc : BoundaryCond) :
    AnalyticOnNhd ℂ (fun z ↦ greenFunRed t x z θ bc) {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (Complex.analyticOnNhd_iff_differentiableOn hopen).mpr
    (differentiableOn_greenFunRed ht hx θ bc)

/-- For fixed $t > 0$, $\mathbf{x} \in \Omega$, and $\theta \in \mathbb{R}$, the complexified
radial Green's function $z \mapsto G_{D,N}(t, \mathbf{x}, z(\cos\theta, \sin\theta))$ is complex
differentiable on $\mathbb{C}_{\Re > 0}$. -/
theorem differentiableOn_greenFunRad {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega) (θ : ℝ) (bc : BoundaryCond) :
    DifferentiableOn ℂ (fun z ↦ greenFunRad t x z θ bc) {z : ℂ | 0 < z.re} := by
  rw [show (fun z ↦ greenFunRad t x z θ bc) = fun z ↦
      Complex.exp (-(z ^ 2) / (4 * Complex.I * (t : ℂ))) * greenFunRed t x z θ bc from
    funext fun z ↦ greenFunRad_eq_exp_mul_greenFunRed ht.ne' x z θ bc]
  have hexp : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp (-(z ^ 2) / (4 * Complex.I * (t : ℂ)))) {z : ℂ | 0 < z.re} :=
    (((differentiable_id.pow 2).neg.div_const _).cexp).differentiableOn
  exact hexp.mul (differentiableOn_greenFunRed ht hx θ bc)

/-- For fixed $t > 0$, $\mathbf{x} \in \Omega$, and $\theta \in \mathbb{R}$,
$z \mapsto G_{D,N}(t, \mathbf{x}, z(\cos\theta, \sin\theta))$ is holomorphic on
$\mathbb{C}_{\Re > 0}$. -/
theorem analyticOnNhd_greenFunRad {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega) (θ : ℝ) (bc : BoundaryCond) :
    AnalyticOnNhd ℂ (fun z ↦ greenFunRad t x z θ bc) {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (Complex.analyticOnNhd_iff_differentiableOn hopen).mpr
    (differentiableOn_greenFunRad ht hx θ bc)

/-- Joint continuity of $(t, \mathbf{x}, z, \theta) \mapsto \widetilde{G}_{D,N}(t, \mathbf{x},
z(\cos\theta, \sin\theta))$ on $(0, \infty) \times \Omega \times \mathbb{C}_{\Re > 0} \times
\mathbb{R}$. -/
theorem continuousOn_greenFunRed_prod (bc : BoundaryCond) :
    ContinuousOn
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦
        greenFunRed p.1.1 p.1.2 p.2.1 p.2.2 bc)
      ((Ioi (0 : ℝ) ×ˢ halfPlaneOmega) ×ˢ ({z : ℂ | 0 < z.re} ×ˢ univ)) := by
  let S : Set ((ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ)) :=
    (Ioi (0 : ℝ) ×ˢ halfPlaneOmega) ×ˢ ({z : ℂ | 0 < z.re} ×ˢ univ)
  rw [show (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦
      greenFunRed p.1.1 p.1.2 p.2.1 p.2.2 bc) = fun p ↦
        Complex.exp (-((polarRadius p.1.2 : ℂ) ^ 2 + 2 * (polarRadius p.1.2 : ℂ) * p.2.1) /
            (4 * Complex.I * (p.1.1 : ℂ))) / (8 * Complex.I * (Real.pi : ℂ) * (p.1.1 : ℂ)) *
          (lambdaFun (((polarRadius p.1.2 : ℂ) * p.2.1) ^ ((1 : ℂ) / 2) /
              (Complex.I * (p.1.1 : ℂ)) ^ ((1 : ℂ) / 2) *
                (Real.cos ((polarAngle p.1.2 - p.2.2) / 2) : ℂ)) +
            bc.sign * lambdaFun (-(((polarRadius p.1.2 : ℂ) * p.2.1) ^ ((1 : ℂ) / 2) /
              (Complex.I * (p.1.1 : ℂ)) ^ ((1 : ℂ) / 2) *
                (Real.sin ((polarAngle p.1.2 + p.2.2) / 2) : ℂ)))) from
    funext fun p ↦ greenFunRed_def p.1.1 p.1.2 p.2.1 p.2.2 bc]
  have ht_cont : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦ (p.1.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)
  have hr_cont : Continuous
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦ (polarRadius p.1.2 : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_polarRadius.comp (continuous_snd.comp continuous_fst))
  have hz_cont : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦ p.2.1) :=
    continuous_fst.comp continuous_snd
  have hθ_cont : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  have hφ_cont : ContinuousOn
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦ polarAngle p.1.2) S :=
    continuousOn_polarAngle.comp (continuous_snd.comp continuous_fst).continuousOn
      fun _ hp ↦ hp.1.2
  have ht_ne : ∀ p ∈ S, (p.1.1 : ℂ) ≠ 0 := fun p hp ↦
    Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hp.1.1).ne'
  have hwnum : ContinuousOn
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦
        ((polarRadius p.1.2 : ℂ) * p.2.1) ^ ((1 : ℂ) / 2)) S :=
    (hr_cont.mul hz_cont).continuousOn.cpow_const fun p hp ↦
      ofReal_mul_mem_slitPlane (polarRadius_pos hp.1.2) hp.2.1
  have hwden : ContinuousOn
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦
        (Complex.I * (p.1.1 : ℂ)) ^ ((1 : ℂ) / 2)) S :=
    (continuous_const.mul ht_cont).continuousOn.cpow_const fun p hp ↦
      i_mul_ofReal_mem_slitPlane hp.1.1
  have hwden_ne : ∀ p ∈ S, (Complex.I * (p.1.1 : ℂ)) ^ ((1 : ℂ) / 2) ≠ 0 := fun p hp ↦ by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero Complex.I_ne_zero (ht_ne p hp))]
    exact Complex.exp_ne_zero _
  have hw_cont : ContinuousOn
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦
        ((polarRadius p.1.2 : ℂ) * p.2.1) ^ ((1 : ℂ) / 2) /
          (Complex.I * (p.1.1 : ℂ)) ^ ((1 : ℂ) / 2)) S :=
    hwnum.div hwden hwden_ne
  have hexp_cont : ContinuousOn
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦
        Complex.exp (-((polarRadius p.1.2 : ℂ) ^ 2 + 2 * (polarRadius p.1.2 : ℂ) * p.2.1) /
            (4 * Complex.I * (p.1.1 : ℂ))) /
          (8 * Complex.I * (Real.pi : ℂ) * (p.1.1 : ℂ))) S := by
    refine ContinuousOn.div (ContinuousOn.cexp ?_)
      ((continuous_const.mul ht_cont).continuousOn) fun p hp ↦ ?_
    · refine ContinuousOn.div ?_ ((continuous_const.mul ht_cont).continuousOn) fun p hp ↦ ?_
      · exact (((hr_cont.pow 2).add
          ((continuous_const.mul hr_cont).mul hz_cont)).neg).continuousOn
      · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (ht_ne p hp)
    · exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (ht_ne p hp)
  have hcos_cont : ContinuousOn
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦
        (Real.cos ((polarAngle p.1.2 - p.2.2) / 2) : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_cos.comp_continuousOn
        ((hφ_cont.sub hθ_cont.continuousOn).div_const 2))
  have hsin_cont : ContinuousOn
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦
        (Real.sin ((polarAngle p.1.2 + p.2.2) / 2) : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_sin.comp_continuousOn
        ((hφ_cont.add hθ_cont.continuousOn).div_const 2))
  have hlam1_cont : ContinuousOn
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦
        lambdaFun (((polarRadius p.1.2 : ℂ) * p.2.1) ^ ((1 : ℂ) / 2) /
          (Complex.I * (p.1.1 : ℂ)) ^ ((1 : ℂ) / 2) *
            (Real.cos ((polarAngle p.1.2 - p.2.2) / 2) : ℂ))) S :=
    continuous_lambdaFun.comp_continuousOn (hw_cont.mul hcos_cont)
  have hlam2_cont : ContinuousOn
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦
        lambdaFun (-(((polarRadius p.1.2 : ℂ) * p.2.1) ^ ((1 : ℂ) / 2) /
          (Complex.I * (p.1.1 : ℂ)) ^ ((1 : ℂ) / 2) *
            (Real.sin ((polarAngle p.1.2 + p.2.2) / 2) : ℂ)))) S :=
    continuous_lambdaFun.comp_continuousOn (hw_cont.mul hsin_cont).neg
  exact hexp_cont.mul (hlam1_cont.add (continuousOn_const.mul hlam2_cont))

/-- Joint continuity of $(t, \mathbf{x}, z, \theta) \mapsto G_{D,N}(t, \mathbf{x},
z(\cos\theta, \sin\theta))$ on $(0, \infty) \times \Omega \times \mathbb{C}_{\Re > 0} \times
\mathbb{R}$. -/
theorem continuousOn_greenFunRad_prod (bc : BoundaryCond) :
    ContinuousOn
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦
        greenFunRad p.1.1 p.1.2 p.2.1 p.2.2 bc)
      ((Ioi (0 : ℝ) ×ˢ halfPlaneOmega) ×ˢ ({z : ℂ | 0 < z.re} ×ˢ univ)) := by
  let S : Set ((ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ)) :=
    (Ioi (0 : ℝ) ×ˢ halfPlaneOmega) ×ˢ ({z : ℂ | 0 < z.re} ×ˢ univ)
  have hcont_exp : ContinuousOn
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) ↦
        Complex.exp (-(p.2.1 ^ 2) / (4 * Complex.I * (p.1.1 : ℂ)))) S := by
    refine ContinuousOn.cexp (ContinuousOn.div ?_ ?_ fun p hp ↦ ?_)
    · exact ((continuous_fst.comp continuous_snd).pow 2).neg.continuousOn
    · exact (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst))).continuousOn
    · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hp.1.1).ne')
  refine (hcont_exp.mul (continuousOn_greenFunRed_prod bc)).congr fun p hp ↦ ?_
  exact greenFunRad_eq_exp_mul_greenFunRed (mem_Ioi.mp hp.1.1).ne' p.1.2 p.2.1 p.2.2 bc

private lemma rotated_re_pos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))).re := by
  have hre : ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))).re = ρ * Real.cos α := by
    rw [mul_comm Complex.I (α : ℂ), Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  exact mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩)

/-- Joint continuity of $(t, \mathbf{x}, \rho, \theta) \mapsto G_{D,N}(t, \mathbf{x},
\rho e^{i\alpha}(\cos\theta, \sin\theta))$ on $(0, \infty) \times \Omega \times (0, \infty)
\times \mathbb{R}$ for any rotation angle $\alpha \in (0, \pi/2)$. -/
theorem continuousOn_greenFunRad_rotated (α : ℝ) (hα : α ∈ Ioo 0 (Real.pi / 2))
    (bc : BoundaryCond) :
    ContinuousOn
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℝ × ℝ) ↦
        greenFunRad p.1.1 p.1.2 ((p.2.1 : ℂ) * Complex.exp (Complex.I * (α : ℂ))) p.2.2 bc)
      ((Ioi (0 : ℝ) ×ˢ halfPlaneOmega) ×ˢ (Ioi (0 : ℝ) ×ˢ univ)) := by
  let g : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℝ × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) :=
    fun p ↦ (p.1, ((p.2.1 : ℂ) * Complex.exp (Complex.I * (α : ℂ)), p.2.2))
  have hg : Continuous g := by
    refine continuous_fst.prodMk ?_
    exact ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).mul
      continuous_const).prodMk (continuous_snd.comp continuous_snd)
  refine (continuousOn_greenFunRad_prod bc).comp hg.continuousOn fun p hp ↦ ?_
  refine ⟨hp.1, ⟨rotated_re_pos hα hp.2.1, mem_univ _⟩⟩

/-- Continuity of $(t, \mathbf{x}) \mapsto \widetilde{G}_{D,N}(t, \mathbf{x},
z(\cos\theta, \sin\theta))$ on $(0, \infty) \times \Omega$ for fixed $z \in \mathbb{C}_{\Re > 0}$
and $\theta \in \mathbb{R}$. -/
theorem continuousOn_greenFunRed_halfPlane {z : ℂ} (hz : 0 < z.re) (θ : ℝ)
    (bc : BoundaryCond) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ greenFunRed p.1 p.2 z θ bc)
      (Ioi (0 : ℝ) ×ˢ halfPlaneOmega) := by
  let g : ℝ × EuclideanSpace ℝ (Fin 2) → (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) :=
    fun p ↦ (p, (z, θ))
  have hg : Continuous g := continuous_id.prodMk continuous_const
  exact (continuousOn_greenFunRed_prod bc).comp hg.continuousOn fun p hp ↦ ⟨hp, ⟨hz, mem_univ _⟩⟩

/-- Continuity of $(t, \mathbf{x}) \mapsto G_{D,N}(t, \mathbf{x},
\rho e^{i\alpha}(\cos\theta, \sin\theta))$ on $(0, \infty) \times \Omega$ for fixed
$\alpha \in (0, \pi/2)$, $\rho > 0$, and $\theta \in \mathbb{R}$. -/
theorem continuousOn_greenFunRad_rotated_halfPlane {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) (bc : BoundaryCond) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        greenFunRad p.1 p.2 ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ bc)
      (Ioi (0 : ℝ) ×ˢ halfPlaneOmega) := by
  let g : ℝ × EuclideanSpace ℝ (Fin 2) → (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℝ × ℝ) :=
    fun p ↦ (p, (ρ, θ))
  have hg : Continuous g := continuous_id.prodMk continuous_const
  exact (continuousOn_greenFunRad_rotated α hα bc).comp hg.continuousOn
    fun p hp ↦ ⟨hp, ⟨hρ, mem_univ _⟩⟩

/-- Joint continuity of $(z, \theta) \mapsto \widetilde{G}_{D,N}(t, \mathbf{x},
z(\cos\theta, \sin\theta))$ on $\mathbb{C}_{\Re > 0} \times \mathbb{R}$ for fixed $t > 0$
and $\mathbf{x} \in \Omega$. -/
theorem continuousOn_greenFunRed_polar {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega) (bc : BoundaryCond) :
    ContinuousOn (fun q : ℂ × ℝ ↦ greenFunRed t x q.1 q.2 bc)
      ({z : ℂ | 0 < z.re} ×ˢ univ) := by
  let g : ℂ × ℝ → (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) := fun q ↦ ((t, x), q)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  exact (continuousOn_greenFunRed_prod bc).comp hg.continuousOn fun q hq ↦ ⟨⟨ht, hx⟩, hq⟩

/-- Joint continuity of $(\rho, \theta) \mapsto G_{D,N}(t, \mathbf{x},
\rho e^{i\alpha}(\cos\theta, \sin\theta))$ on $(0, \infty) \times \mathbb{R}$ for fixed $t > 0$,
$\mathbf{x} \in \Omega$, and $\alpha \in (0, \pi/2)$. -/
theorem continuousOn_greenFunRad_rotated_polar {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) (bc : BoundaryCond) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦
        greenFunRad t x ((q.1 : ℂ) * Complex.exp (Complex.I * (α : ℂ))) q.2 bc)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  let g : ℝ × ℝ → (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℝ × ℝ) := fun q ↦ ((t, x), q)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  exact (continuousOn_greenFunRad_rotated α hα bc).comp hg.continuousOn fun q hq ↦ ⟨⟨ht, hx⟩, hq⟩

/-! ### Exponential Estimates (`Eq_Gtilde_estimate`) and Continuity of $G_{D,N}$ -/

/-- Squared-modulus identity for the square-root argument in `greenFunRed`:
$\bigl\lvert (r z)^{1/2} / (i t)^{1/2} \bigr\rvert^2 = r \lvert z \rvert / t$. -/
theorem norm_sqrt_div_sq {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {z : ℂ} (hz : 0 < z.re) :
    ‖((r : ℂ) * z) ^ ((1 : ℂ) / 2) / (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2)‖ ^ 2 =
      r * ‖z‖ / t := by
  have hnum_ne : (r : ℂ) * z ≠ 0 := by
    intro h
    have hre : ((r : ℂ) * z).re = 0 := by simp [h]
    have hpos : 0 < ((r : ℂ) * z).re := by simp [mul_pos hr hz]
    linarith
  have hden_ne : Complex.I * (t : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
  have hhalf_re : ((1 : ℂ) / 2).re = (1 / 2 : ℝ) := by norm_num
  have hhalf_im : ((1 : ℂ) / 2).im = 0 := by norm_num
  have hn1 : ‖((r : ℂ) * z) ^ ((1 : ℂ) / 2)‖ = ‖(r : ℂ) * z‖ ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_cpow_of_ne_zero hnum_ne, hhalf_re, hhalf_im, mul_zero,
      Real.exp_zero, div_one]
  have hn2 : ‖(Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2)‖ = ‖Complex.I * (t : ℂ)‖ ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_cpow_of_ne_zero hden_ne, hhalf_re, hhalf_im, mul_zero,
      Real.exp_zero, div_one]
  rw [norm_div, hn1, hn2, div_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
  norm_num [Real.rpow_one]
  rw [abs_of_pos hr, abs_of_pos ht]

/-- Norm of the reflection sign `bc.sign` is `1`. -/
@[simp]
theorem norm_boundaryCond_sign (bc : BoundaryCond) : ‖bc.sign‖ = 1 := by
  cases bc <;> simp

private lemma norm_eight_I_pi_mul {t : ℝ} (ht : 0 < t) :
    ‖8 * Complex.I * (Real.pi : ℂ) * (t : ℂ)‖ = 8 * Real.pi * t := by
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_of_nonneg ht.le]

/-- Exponential estimate `Eq_Gtilde_estimate` for the reduced Green's function:
$\lvert \widetilde{G}_{D,N}(t, \mathbf{x}, z(\cos\theta, \sin\theta)) \rvert
  \le \frac{1}{2 \pi t} e^{3 r \lvert z \rvert / (2 t)}$
for all $t > 0$, $\mathbf{x} \in \Omega$, $z \in \mathbb{C}_{\Re > 0}$, and
$\theta \in \mathbb{R}$. -/
theorem norm_greenFunRed_le {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ halfPlaneOmega) {z : ℂ} (hz : 0 < z.re) (θ : ℝ) (bc : BoundaryCond) :
    ‖greenFunRed t x z θ bc‖ ≤
      1 / (2 * Real.pi * t) * Real.exp (3 * polarRadius x * ‖z‖ / (2 * t)) := by
  rw [greenFunRed_def]
  dsimp only
  set r : ℝ := polarRadius x
  set φ : ℝ := polarAngle x
  set w : ℂ := ((r : ℂ) * z) ^ ((1 : ℂ) / 2) / (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2)
  have hr : 0 < r := polarRadius_pos hx
  have hw2 : ‖w‖ ^ 2 = r * ‖z‖ / t := norm_sqrt_div_sq hr ht hz
  have hexp_re : (-((r : ℂ) ^ 2 + 2 * (r : ℂ) * z) / (4 * Complex.I * (t : ℂ))).re =
      -(r * z.im) / (2 * t) := by
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hsplit : -((r : ℂ) ^ 2 + 2 * (r : ℂ) * z) / (4 * Complex.I * (t : ℂ)) =
        ((Complex.I * ((r : ℂ) ^ 2 + 2 * (r : ℂ) * z)) / (4 : ℂ)) * ((t : ℂ)⁻¹) := by
      field_simp [Complex.I_ne_zero, ht_ne]
      rw [Complex.I_sq]
      ring
    rw [hsplit]
    have him :
        ((Complex.I * ((r : ℂ) ^ 2 + 2 * (r : ℂ) * z)) / (4 : ℂ)).re = -(r * z.im) / 2 := by
      simp [Complex.mul_re, sq]
      ring
    simp [Complex.mul_re, him]
    ring
  have hexp_le : ‖Complex.exp (-((r : ℂ) ^ 2 + 2 * (r : ℂ) * z) / (4 * Complex.I * (t : ℂ)))‖ ≤
      Real.exp (r * ‖z‖ / (2 * t)) := by
    rw [Complex.norm_exp, hexp_re]
    refine Real.exp_le_exp.mpr ?_
    have him_le : -z.im ≤ ‖z‖ := (neg_le_abs z.im).trans (Complex.abs_im_le_norm z)
    rw [show -(r * z.im) / (2 * t) = r * (-z.im) / (2 * t) by ring]
    gcongr
  have hlam1 : ‖lambdaFun (w * (Real.cos ((φ - θ) / 2) : ℂ))‖ ≤
      2 * Real.exp (r * ‖z‖ / t) := by
    refine (norm_lambdaFun_le _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by norm_num))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hw2]
    exact mul_le_of_le_one_right (by positivity) (Real.cos_sq_le_one _)
  have hlam2 : ‖lambdaFun (-(w * (Real.sin ((φ + θ) / 2) : ℂ)))‖ ≤
      2 * Real.exp (r * ‖z‖ / t) := by
    refine (norm_lambdaFun_le _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by norm_num))
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hw2]
    exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)
  have hsum : ‖lambdaFun (w * (Real.cos ((φ - θ) / 2) : ℂ)) +
      bc.sign * lambdaFun (-(w * (Real.sin ((φ + θ) / 2) : ℂ)))‖ ≤
      4 * Real.exp (r * ‖z‖ / t) := by
    calc ‖lambdaFun (w * (Real.cos ((φ - θ) / 2) : ℂ)) +
          bc.sign * lambdaFun (-(w * (Real.sin ((φ + θ) / 2) : ℂ)))‖
        ≤ ‖lambdaFun (w * (Real.cos ((φ - θ) / 2) : ℂ))‖ +
            ‖bc.sign * lambdaFun (-(w * (Real.sin ((φ + θ) / 2) : ℂ)))‖ := norm_add_le _ _
      _ = ‖lambdaFun (w * (Real.cos ((φ - θ) / 2) : ℂ))‖ +
            ‖lambdaFun (-(w * (Real.sin ((φ + θ) / 2) : ℂ)))‖ := by
          rw [norm_mul, norm_boundaryCond_sign, one_mul]
      _ ≤ 2 * Real.exp (r * ‖z‖ / t) + 2 * Real.exp (r * ‖z‖ / t) := add_le_add hlam1 hlam2
      _ = 4 * Real.exp (r * ‖z‖ / t) := by ring
  rw [norm_mul, norm_div, norm_eight_I_pi_mul ht]
  calc ‖Complex.exp (-((r : ℂ) ^ 2 + 2 * (r : ℂ) * z) / (4 * Complex.I * (t : ℂ)))‖ /
        (8 * Real.pi * t) *
        ‖lambdaFun (w * (Real.cos ((φ - θ) / 2) : ℂ)) +
          bc.sign * lambdaFun (-(w * (Real.sin ((φ + θ) / 2) : ℂ)))‖
      ≤ (Real.exp (r * ‖z‖ / (2 * t)) / (8 * Real.pi * t)) * (4 * Real.exp (r * ‖z‖ / t)) := by
        gcongr
    _ = 1 / (2 * Real.pi * t) * (Real.exp (r * ‖z‖ / (2 * t)) * Real.exp (r * ‖z‖ / t)) := by
        ring
    _ = 1 / (2 * Real.pi * t) * Real.exp (3 * r * ‖z‖ / (2 * t)) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma norm_exp_neg_ofReal_sq_div (r : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.exp (-((r : ℂ) ^ 2) / (4 * Complex.I * (t : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp, ← Real.exp_zero]
  congr 1
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hsplit : -((r : ℂ) ^ 2) / (4 * Complex.I * (t : ℂ)) =
      Complex.I * ((r ^ 2 / (4 * t) : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.I_ne_zero, ht_ne]
    rw [Complex.I_sq]
    ring
  rw [hsplit, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_exp_neg_rotated_sq {t : ℝ} (ht : 0 < t) (α ρ : ℝ) :
    ‖Complex.exp (-(((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2) /
        (4 * Complex.I * (t : ℂ)))‖ =
      Real.exp (-(ρ ^ 2 * Real.sin (2 * α)) / (4 * t)) := by
  rw [Complex.norm_exp]
  congr 1
  set z : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))
  have hz2 : z ^ 2 = (ρ : ℂ) ^ 2 * Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) := by
    dsimp only [z]
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hre_num : (Complex.I * z ^ 2).re = -(ρ ^ 2 * Real.sin (2 * α)) := by
    rw [hz2, mul_comm Complex.I ((2 * α : ℝ) : ℂ), Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hsplit : -(z ^ 2) / (4 * Complex.I * (t : ℂ)) =
      (Complex.I * z ^ 2) * (((4 * t)⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.I_ne_zero, ht_ne]
    rw [Complex.I_sq]
    ring
  rw [hsplit, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre_num]
  ring

/-- Exponential bound on the rotated contour $z = \rho e^{i\alpha}$ for $\alpha \in (0, \pi/2)$
and $\rho > 0$:
$\lvert G_{D,N}(t, \mathbf{x}, \rho e^{i\alpha}(\cos\theta, \sin\theta)) \rvert
  \le \frac{1}{2 \pi t} \exp\bigl(-\frac{\rho^2 \sin(2\alpha)}{4 t}
  + \frac{3 r \rho}{2 t}\bigr)$. -/
theorem norm_greenFunRad_rotated_le {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ halfPlaneOmega) {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) (bc : BoundaryCond) :
    ‖greenFunRad t x ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ bc‖ ≤
      1 / (2 * Real.pi * t) *
        Real.exp (-(ρ ^ 2 * Real.sin (2 * α)) / (4 * t) + 3 * polarRadius x * ρ / (2 * t)) := by
  set z : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))
  have hz_re : 0 < z.re := rotated_re_pos hα hρ
  have hz_norm : ‖z‖ = ρ := by
    rw [norm_mul, Complex.norm_of_nonneg hρ.le, mul_comm Complex.I (α : ℂ),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [greenFunRad_eq_exp_mul_greenFunRed ht.ne' x z θ bc, norm_mul,
    norm_exp_neg_rotated_sq ht α ρ]
  have hred := norm_greenFunRed_le ht hx hz_re θ bc
  rw [hz_norm] at hred
  calc Real.exp (-(ρ ^ 2 * Real.sin (2 * α)) / (4 * t)) * ‖greenFunRed t x z θ bc‖
      ≤ Real.exp (-(ρ ^ 2 * Real.sin (2 * α)) / (4 * t)) *
          (1 / (2 * Real.pi * t) * Real.exp (3 * polarRadius x * ρ / (2 * t))) :=
        mul_le_mul_of_nonneg_left hred (Real.exp_pos _).le
    _ = 1 / (2 * Real.pi * t) *
          (Real.exp (-(ρ ^ 2 * Real.sin (2 * α)) / (4 * t)) *
            Real.exp (3 * polarRadius x * ρ / (2 * t))) := by ring
    _ = 1 / (2 * Real.pi * t) *
          Real.exp (-(ρ ^ 2 * Real.sin (2 * α)) / (4 * t) +
            3 * polarRadius x * ρ / (2 * t)) := by rw [← Real.exp_add]

/-- Version of `norm_greenFunRad_rotated_le` valid for all $\rho \ge 0$. -/
theorem norm_greenFunRad_rotated_le_of_nonneg {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ)
    (bc : BoundaryCond) :
    ‖greenFunRad t x ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ bc‖ ≤
      1 / (2 * Real.pi * t) *
        Real.exp (-(ρ ^ 2 * Real.sin (2 * α)) / (4 * t) + 3 * polarRadius x * ρ / (2 * t)) := by
  rcases eq_or_lt_of_le hρ with rfl | hpos
  · simp only [Complex.ofReal_zero, zero_mul, sq, mul_zero, zero_div, neg_zero, zero_add,
      Real.exp_zero, mul_one]
    rw [greenFunRad_def]
    dsimp only
    have hlam0 : lambdaFun 0 = 1 := by rw [lambdaFun_eq_cexp_mul_erfc]; simp
    have hzero_cpow : (0 : ℂ) ^ ((1 : ℂ) / 2) = 0 := by apply Complex.zero_cpow; norm_num
    simp only [mul_zero, hzero_cpow, zero_div, zero_mul, neg_zero, add_zero, hlam0]
    have hnum : ‖(1 : ℂ) + bc.sign * 1‖ ≤ 2 := by
      calc ‖(1 : ℂ) + bc.sign * 1‖ ≤ ‖(1 : ℂ)‖ + ‖bc.sign * 1‖ := norm_add_le _ _
        _ = 2 := by simp; norm_num
    rw [norm_mul, norm_div, norm_exp_neg_ofReal_sq_div (polarRadius x) ht.ne',
      norm_eight_I_pi_mul ht]
    calc (1 / (8 * Real.pi * t)) * ‖(1 : ℂ) + bc.sign * 1‖
        ≤ (1 / (8 * Real.pi * t)) * 2 := mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = 1 / (4 * Real.pi * t) := by ring
      _ ≤ 1 / (2 * Real.pi * t) := by gcongr; norm_num
  · exact norm_greenFunRad_rotated_le ht hx hα hpos θ bc

/-- Exponential estimate for the unrotated Green's function $G_{D,N}(t, \mathbf{x}, \mathbf{y})$:
$\lvert G_{D,N}(t, \mathbf{x}, \mathbf{y}) \rvert \le \frac{1}{2 \pi t} e^{3 r \rho / (2 t)}$
for all $t > 0$ and $\mathbf{x}, \mathbf{y} \in \Omega$. -/
theorem norm_greenFun_le {t : ℝ} (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ halfPlaneOmega) (hy : y ∈ halfPlaneOmega) (bc : BoundaryCond) :
    ‖greenFun bc t x y‖ ≤
      1 / (2 * Real.pi * t) * Real.exp (3 * polarRadius x * polarRadius y / (2 * t)) := by
  rw [greenFun_def, greenFunRad_eq_exp_mul_greenFunRed ht.ne', norm_mul,
    norm_exp_neg_ofReal_sq_div (polarRadius y) ht.ne', one_mul]
  have hρ : 0 < ((polarRadius y : ℂ)).re := by simpa using polarRadius_pos hy
  have hred := norm_greenFunRed_le ht hx hρ (polarAngle y) bc
  have hρ_norm : ‖(polarRadius y : ℂ)‖ = polarRadius y :=
    Complex.norm_of_nonneg (polarRadius_pos hy).le
  rw [hρ_norm] at hred
  exact hred

/-- Joint continuity of $(t, \mathbf{x}, \mathbf{y}) \mapsto
G_{D,N}(t, \mathbf{x}, \mathbf{y})$ on $(0, \infty) \times \Omega \times \Omega$. -/
theorem continuousOn_greenFun_prod (bc : BoundaryCond) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        greenFun bc p.1 p.2.1 p.2.2)
      (Ioi (0 : ℝ) ×ˢ halfPlaneOmega ×ˢ halfPlaneOmega) := by
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      greenFun bc p.1 p.2.1 p.2.2) = fun p ↦
        greenFunRad p.1 p.2.1 (polarRadius p.2.2 : ℂ) (polarAngle p.2.2) bc from
    funext fun p ↦ greenFun_def bc p.1 p.2.1 p.2.2]
  let g : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℂ × ℝ) :=
    fun p ↦ ((p.1, p.2.1), ((polarRadius p.2.2 : ℂ), polarAngle p.2.2))
  have hg : ContinuousOn g (Ioi (0 : ℝ) ×ˢ halfPlaneOmega ×ˢ halfPlaneOmega) := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
    · refine ContinuousOn.prodMk ?_ ?_
      · exact (Complex.continuous_ofReal.comp
          (continuous_polarRadius.comp (continuous_snd.comp continuous_snd))).continuousOn
      · exact continuousOn_polarAngle.comp (continuous_snd.comp continuous_snd).continuousOn
          fun _ hp ↦ hp.2.2
  refine (continuousOn_greenFunRad_prod bc).comp hg fun p hp ↦ ?_
  refine ⟨⟨hp.1, hp.2.1⟩, ⟨?_, mem_univ _⟩⟩
  change 0 < (polarRadius p.2.2 : ℂ).re
  rw [Complex.ofReal_re]
  exact polarRadius_pos hp.2.2

/-- Continuity of $\mathbf{y} \mapsto G_{D,N}(t, \mathbf{x}, \mathbf{y})$ on $\Omega$ for fixed
$t > 0$ and $\mathbf{x} \in \Omega$. -/
theorem continuousOn_greenFun {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ halfPlaneOmega) (bc : BoundaryCond) :
    ContinuousOn (fun y ↦ greenFun bc t x y) halfPlaneOmega := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ (t, x, y)
  have hg : Continuous g := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact (continuousOn_greenFun_prod bc).comp hg.continuousOn fun y hy ↦ ⟨ht, hx, hy⟩

/-! ### Heat-Kernel Collapse at $\mathbf{e}_2 = (0, 1)$ -/

/-- The canonical reference point $\mathbf{e}_2 = (0, 1) \in \Omega$. -/
noncomputable def e₂ : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]

/-- Definitional unfolding of `e₂`. -/
theorem e₂_def : e₂ = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1] := by
  rw [e₂]

@[simp] theorem e₂_apply_zero : e₂ 0 = 0 := by rw [e₂_def]; rfl
@[simp] theorem e₂_apply_one : e₂ 1 = 1 := by rw [e₂_def]; rfl

/-- $\mathbf{e}_2 = (0, 1)$ belongs to the half-plane barrier complement $\Omega$. -/
theorem e₂_mem_halfPlaneOmega : e₂ ∈ halfPlaneOmega := by
  rw [mem_halfPlaneOmega_iff]
  rintro ⟨_, h1⟩
  simp only [e₂_apply_one] at h1
  linarith

/-- Polar radius of $\mathbf{e}_2 = (0, 1)$ is $1$. -/
@[simp]
theorem polarRadius_e₂ : polarRadius e₂ = 1 := by
  rw [polarRadius_def, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp

/-- Polar angle of $\mathbf{e}_2 = (0, 1)$ is $\pi / 2$. -/
@[simp]
theorem polarAngle_e₂ : polarAngle e₂ = Real.pi / 2 := by
  rw [polarAngle_def]
  simp [e₂_apply_zero, e₂_apply_one]

/-- At $\mathbf{x} = (0, 1)$, the Neumann Green's function $G_N(t, (0, 1), \mathbf{y})$
collapses to the free two-dimensional Schrödinger heat kernel
$\frac{1}{4 i \pi t} e^{-(y_1^2 + (y_2 - 1)^2) / (4 i t)}$. -/
theorem greenFun_neumann_at_e2 {t : ℝ} (ht : 0 < t)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ halfPlaneOmega) :
    greenFun .neumann t ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]) y =
      (4 * Complex.I * (Real.pi : ℂ) * (t : ℂ))⁻¹ *
        Complex.exp (-(((y 0 : ℂ) ^ 2 + ((y 1 : ℂ) - 1) ^ 2)) /
          (4 * Complex.I * (t : ℂ))) := by
  rw [← e₂_def, greenFun_def, greenFunRad_def]
  dsimp only
  rw [polarRadius_e₂, polarAngle_e₂, Complex.ofReal_one, one_mul]
  set ρ : ℝ := polarRadius y
  set θ : ℝ := polarAngle y
  have hy1 : y 1 = ρ * Real.sin θ := by
    rw [← polarPoint_polarRadius_polarAngle y, polarPoint_apply_one]
  have hy_sq : y 0 ^ 2 + y 1 ^ 2 = ρ ^ 2 := by
    have hn : ‖y‖ ^ 2 = ρ ^ 2 := by change ‖y‖ ^ 2 = polarRadius y ^ 2; rw [polarRadius_def]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hn
  set w : ℂ := (ρ : ℂ) ^ ((1 : ℂ) / 2) / (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2)
  have htrig_sin : Real.sin ((Real.pi / 2 + θ) / 2) = Real.cos ((Real.pi / 2 - θ) / 2) := by
    rw [show (Real.pi / 2 + θ) / 2 = Real.pi / 2 - (Real.pi / 2 - θ) / 2 by ring,
      Real.sin_pi_div_two_sub]
  rw [htrig_sin, BoundaryCond.sign_neumann, one_mul, lambdaFun_add_lambdaFun_neg]
  have hw_sq : w ^ 2 = (ρ : ℂ) / (Complex.I * (t : ℂ)) := by
    dsimp only [w]
    rw [div_pow]
    have hnum : ((ρ : ℂ) ^ ((1 : ℂ) / 2)) ^ 2 = (ρ : ℂ) := by
      have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (polarRadius_pos hy).ne'
      rw [← Complex.cpow_nat_mul, Complex.cpow_def_of_ne_zero hρ_ne]
      simp [Complex.exp_log hρ_ne]
    have hden : ((Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2)) ^ 2 = Complex.I * (t : ℂ) := by
      rw [← Complex.cpow_nat_mul]; simp
    rw [hnum, hden]
  have hcos_sq : (Real.cos ((Real.pi / 2 - θ) / 2) : ℂ) ^ 2 = ((1 + Real.sin θ) / 2 : ℝ) := by
    have hreal : Real.cos ((Real.pi / 2 - θ) / 2) ^ 2 = (1 + Real.sin θ) / 2 := by
      rw [Real.cos_sq, show 2 * ((Real.pi / 2 - θ) / 2) = Real.pi / 2 - θ by ring,
        Real.cos_pi_div_two_sub]
      ring
    exact_mod_cast hreal
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hu_sq : (w * (Real.cos ((Real.pi / 2 - θ) / 2) : ℂ)) ^ 2 =
      ((ρ : ℂ) + (y 1 : ℂ)) / (2 * Complex.I * (t : ℂ)) := by
    rw [mul_pow, hw_sq, hcos_sq, hy1]
    push_cast
    field_simp [Complex.I_ne_zero, ht_ne]
  have hpref : Complex.exp (-((1 : ℂ) + (ρ : ℂ)) ^ 2 / (4 * Complex.I * (t : ℂ))) /
        (8 * Complex.I * (Real.pi : ℂ) * (t : ℂ)) *
      (2 * Complex.exp ((w * (Real.cos ((Real.pi / 2 - θ) / 2) : ℂ)) ^ 2)) =
      (4 * Complex.I * (Real.pi : ℂ) * (t : ℂ))⁻¹ *
        (Complex.exp (-((1 : ℂ) + (ρ : ℂ)) ^ 2 / (4 * Complex.I * (t : ℂ))) *
          Complex.exp ((w * (Real.cos ((Real.pi / 2 - θ) / 2) : ℂ)) ^ 2)) := by
    field_simp [Complex.I_ne_zero, hpi_ne, ht_ne]; ring
  rw [hpref, ← Complex.exp_add, hu_sq]
  congr 2
  have hy_sq_c : (y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 = (ρ : ℂ) ^ 2 := by exact_mod_cast hy_sq
  have hnum_eq : -((1 : ℂ) + (ρ : ℂ)) ^ 2 + 2 * ((ρ : ℂ) + (y 1 : ℂ)) =
      -(((y 0 : ℂ) ^ 2 + ((y 1 : ℂ) - 1) ^ 2)) := by
    calc -((1 : ℂ) + (ρ : ℂ)) ^ 2 + 2 * ((ρ : ℂ) + (y 1 : ℂ))
        = -(ρ : ℂ) ^ 2 + 2 * (y 1 : ℂ) - 1 := by ring
      _ = -((y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2) + 2 * (y 1 : ℂ) - 1 := by rw [← hy_sq_c]
      _ = -(((y 0 : ℂ) ^ 2 + ((y 1 : ℂ) - 1) ^ 2)) := by ring
  calc -((1 : ℂ) + (ρ : ℂ)) ^ 2 / (4 * Complex.I * (t : ℂ)) +
        ((ρ : ℂ) + (y 1 : ℂ)) / (2 * Complex.I * (t : ℂ))
      = (-((1 : ℂ) + (ρ : ℂ)) ^ 2 + 2 * ((ρ : ℂ) + (y 1 : ℂ))) /
          (4 * Complex.I * (t : ℂ)) := by field_simp [Complex.I_ne_zero, ht_ne]; ring
    _ = -(((y 0 : ℂ) ^ 2 + ((y 1 : ℂ) - 1) ^ 2)) / (4 * Complex.I * (t : ℂ)) := by rw [hnum_eq]

end Papers.arxiv_2305_19715
