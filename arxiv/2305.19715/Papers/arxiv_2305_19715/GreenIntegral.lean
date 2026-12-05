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

public import Papers.arxiv_2305_19715.DerivBounds
public import Papers.arxiv_2305_19715.Fresnel
public import Papers.arxiv_2305_19715.GreenFun

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Fresnel Representation of $\Psi_{D,N}$ and Differential Coefficient Estimates

This module formalizes the contour-rotated Fresnel representation of the regularized Schrödinger
wave function $\Psi_{D,N}$ (`satz_Psi_Fresnel`, `Eq_Psi_Fresnel`), the resulting
$\alpha$-independence of the infinite-order differential coefficients $c_{n_1, n_2}(t, \mathbf{x})$
(`Eq_c`), and the Gamma-function coefficient estimate (`Eq_c_estimate`), all under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2305_19715.integrableOn_psiRegInt_integrand`: integrability on $\Omega$ of the
  $\varepsilon$-regularized Schrödinger integrand for $\varepsilon > 0$.
* `Papers.arxiv_2305_19715.integrableOn_psiFresnel_rotated`,
  `Papers.arxiv_2305_19715.intervalIntegrable_psiFresnel_rotated`,
  `Papers.arxiv_2305_19715.integrableOn_psiFresnel_rotated_radial`: joint and iterated
  integrability of the contour-rotated Fresnel integrand.
* `Papers.arxiv_2305_19715.tendsto_psiRegInt_fresnel`,
  `Papers.arxiv_2305_19715.psiWave_eq_fresnel`: contour rotation theorem `satz_Psi_Fresnel`
  expressing $\Psi_{D,N}(t, \mathbf{x}; F)$ as an absolutely convergent rotated polar integral.
* `Papers.arxiv_2305_19715.diffCoeffWith_eq_psiWave_monomial`,
  `Papers.arxiv_2305_19715.diffCoeffWith_eq_diffCoeff`: evaluation of $c_{n_1, n_2}$ on
  monomials and independence of the rotation angle $\alpha \in (0, \pi/2)$.
* `Papers.arxiv_2305_19715.norm_diffCoeffWith_le`,
  `Papers.arxiv_2305_19715.norm_diffCoeff_le`: Gamma-function upper bound `Eq_c_estimate` for
  $c_{n_1, n_2}(t, \mathbf{x})$.

## Source correspondence

* `main.tex` (`arXiv:2305.19715v1`, Section 2, L221–277;
  Section 3, L295, L360–368): `satz_Psi_Fresnel`, `Eq_Psi_Fresnel`, `Eq_c`, and `Eq_c_estimate`.

## Formalization Notes

* Uses `gamma_half_add_div_factorial_le` from `DerivBounds.lean` in place of the false general
  Gamma inequality at `main.tex:371` (Erratum #2) to prove `norm_diffCoeffWith_le` and
  `norm_diffCoeff_le`.
-/

public section

open scoped Real ENNReal Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2305_19715

/-! ### Elementary Decay, Rotated Bounds, and Polar Integrability Helpers -/

private lemma sin_two_mul_pos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    0 < Real.sin (2 * α) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])

private lemma pi_div_four_mem_Ioo : Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) :=
  ⟨by positivity, by linarith [Real.pi_pos]⟩

private lemma neg_pi_div_two_le_three_pi_div_two : -Real.pi / 2 ≤ 3 * Real.pi / 2 := by
  linarith [Real.pi_pos]

private lemma norm_exp_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm Complex.I (r : ℂ)]
  exact Complex.norm_exp_ofReal_mul_I r

private lemma quad_complete_square_le {c D ρ : ℝ} (hc : 0 < c) :
    -c * ρ ^ 2 + D * ρ ≤ -(c / 2) * ρ ^ 2 + D ^ 2 / (2 * c) := by
  have hsq : 0 ≤ (c / 2) * (ρ - D / c) ^ 2 := mul_nonneg (half_pos hc).le (sq_nonneg _)
  have hid : (c / 2) * (ρ - D / c) ^ 2 = (c / 2) * ρ ^ 2 - D * ρ + D ^ 2 / (2 * c) := by
    field_simp [hc.ne']
    ring
  linarith

private lemma integrableOn_Ioi_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun ρ : ℝ ↦ ρ ^ k * Real.exp (-c * ρ ^ 2)) (Ioi (0 : ℝ)) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h0 : Integrable (fun ρ : ℝ ↦ ρ ^ (k : ℝ) * Real.exp (-c * ρ ^ 2)) volume :=
    integrable_rpow_mul_exp_neg_mul_sq hc hk
  refine h0.integrableOn.congr_fun (fun ρ _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast]

private lemma integrableOn_polarDomain_pow_mul_exp {c D M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (k : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ M * (p.1 ^ k * Real.exp (-c * p.1 ^ 2 + D * p.1)))
      polarDomain := by
  let K : ℝ := M * Real.exp (D ^ 2 / (2 * c))
  let g₁ : ℝ → ℝ := fun ρ ↦ K * (ρ ^ k * Real.exp (-(c / 2) * ρ ^ 2))
  let g₂ : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hg₁ : Integrable g₁ (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_Ioi_pow_mul_exp_neg (half_pos hc) k).const_mul K
  have hg₂ : Integrable g₂ (volume.restrict (Ioo (-Real.pi / 2) (3 * Real.pi / 2))) :=
    (continuous_const.integrableOn_Icc (a := -Real.pi / 2)
      (b := 3 * Real.pi / 2)).mono_set Ioo_subset_Icc_self
  have hprod : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioo (-Real.pi / 2) (3 * Real.pi / 2)))) :=
    hg₁.mul_prod hg₂
  have hmeas_eq :
      (volume.restrict (Ioi (0 : ℝ))).prod
          (volume.restrict (Ioo (-Real.pi / 2) (3 * Real.pi / 2))) =
        volume.restrict polarDomain := by
    rw [polarDomain_def, Measure.volume_eq_prod, Measure.prod_restrict]
  rw [IntegrableOn, ← hmeas_eq]
  refine hprod.mono' (by fun_prop) ?_
  rw [hmeas_eq]
  filter_upwards [ae_restrict_mem measurableSet_polarDomain] with p hp
  have hp1 : 0 < p.1 := (mem_polarDomain_iff.mp hp).1
  have hnonneg : 0 ≤ M * (p.1 ^ k * Real.exp (-c * p.1 ^ 2 + D * p.1)) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  dsimp only [g₁, g₂, K]
  rw [mul_one]
  calc M * (p.1 ^ k * Real.exp (-c * p.1 ^ 2 + D * p.1))
      ≤ M * (p.1 ^ k * Real.exp (-(c / 2) * p.1 ^ 2 + D ^ 2 / (2 * c))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (quad_complete_square_le hc)) (by positivity)) hM
    _ = M * Real.exp (D ^ 2 / (2 * c)) * (p.1 ^ k * Real.exp (-(c / 2) * p.1 ^ 2)) := by
        rw [Real.exp_add]; ring

/-! ### Integrability of Regularized and Contour-Rotated Integrands -/

/-- For $\varepsilon > 0$, $t > 0$, $\mathbf{x} \in \Omega$, and
$F \in \mathcal{A}_1(\mathbb{C}^2)$, the $\varepsilon$-regularized Schrödinger integrand is
Lebesgue integrable on $\Omega$. -/
theorem integrableOn_psiRegInt_integrand (bc : BoundaryCond) {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 < t) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F) :
    IntegrableOn
      (fun y ↦ ((Real.exp (-ε * ‖y‖ ^ 2) : ℝ) : ℂ) * greenFun bc t x y * F (ofRealVec y))
      halfPlaneOmega := by
  obtain ⟨_, A, hA, B, hB, hbound⟩ := (isExpTypeA1_def F).mp hF
  let D : ℝ := 3 * polarRadius x / (2 * t) + B
  let M : ℝ := A / (2 * Real.pi * t) * Real.exp (D ^ 2 / (2 * ε))
  have hM : 0 ≤ M := by positivity
  let dom : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ M * Real.exp (-(ε / 2) * ‖y‖ ^ 2)
  have hdom_pol :
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • dom (polarPoint p.1 p.2)) polarDomain := by
    have hpol := integrableOn_polarDomain_pow_mul_exp (half_pos hε) hM 1 (D := 0)
    refine hpol.congr_fun (fun p hp ↦ ?_) measurableSet_polarDomain
    have hp1 : 0 < p.1 := (mem_polarDomain_iff.mp hp).1
    dsimp only [dom]
    rw [smul_eq_mul, norm_polarPoint hp1.le p.2, pow_one, zero_mul, add_zero]
    ring
  have hdom_half : IntegrableOn dom halfPlaneOmega :=
    (integrableOn_halfPlaneOmega_iff dom).mp hdom_pol
  have hcont : ContinuousOn
      (fun y ↦ ((Real.exp (-ε * ‖y‖ ^ 2) : ℝ) : ℂ) * greenFun bc t x y * F (ofRealVec y))
      halfPlaneOmega :=
    ((Continuous.continuousOn (by fun_prop)).mul (continuousOn_greenFun ht hx bc)).mul
      (hF.continuous.comp continuous_ofRealVec).continuousOn
  refine hdom_half.mono' (hcont.aestronglyMeasurable measurableSet_halfPlaneOmega) ?_
  filter_upwards [ae_restrict_mem measurableSet_halfPlaneOmega] with y hy
  have hG := norm_greenFun_le ht hx hy bc
  have hFy : ‖F (ofRealVec y)‖ ≤ A * Real.exp (B * ‖y‖) := by
    simpa only [norm_ofRealVec] using hbound (ofRealVec y)
  have hnorm_exp : ‖((Real.exp (-ε * ‖y‖ ^ 2) : ℝ) : ℂ)‖ = Real.exp (-ε * ‖y‖ ^ 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [norm_mul, norm_mul, hnorm_exp]
  calc Real.exp (-ε * ‖y‖ ^ 2) * ‖greenFun bc t x y‖ * ‖F (ofRealVec y)‖
      ≤ Real.exp (-ε * ‖y‖ ^ 2) *
          (1 / (2 * Real.pi * t) * Real.exp (3 * polarRadius x * polarRadius y / (2 * t))) *
          (A * Real.exp (B * ‖y‖)) := by gcongr
    _ = A / (2 * Real.pi * t) * Real.exp (-ε * ‖y‖ ^ 2 + D * ‖y‖) := by
        rw [polarRadius_def y]
        dsimp only [D]
        rw [Real.exp_add, add_mul, Real.exp_add]
        ring
    _ ≤ A / (2 * Real.pi * t) * Real.exp (-(ε / 2) * ‖y‖ ^ 2 + D ^ 2 / (2 * ε)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (quad_complete_square_le hε))
          (by positivity)
    _ = dom y := by dsimp only [dom, M]; rw [Real.exp_add]; ring

/-- For $t > 0$, $\mathbf{x} \in \Omega$, $\alpha \in (0, \pi/2)$, and
$F \in \mathcal{A}_1(\mathbb{C}^2)$, the rotated Fresnel integrand is jointly Lebesgue integrable
on `polarDomain`. -/
theorem integrableOn_psiFresnel_rotated (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F)
    {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        greenFunRad t x ((p.1 : ℂ) * Complex.exp (Complex.I * (α : ℂ))) p.2 bc *
          F (cPolarPoint ((p.1 : ℂ) * Complex.exp (Complex.I * (α : ℂ))) p.2) * (p.1 : ℂ))
      polarDomain := by
  obtain ⟨_, A, hA, B, hB, hbound⟩ := (isExpTypeA1_def F).mp hF
  let rot : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hnorm_rot : ‖rot‖ = 1 := norm_exp_I_mul_ofReal α
  have hc : 0 < Real.sin (2 * α) / (4 * t) := div_pos (sin_two_mul_pos hα) (by positivity)
  let D : ℝ := 3 * polarRadius x / (2 * t) + B
  let M : ℝ := A / (2 * Real.pi * t)
  have hM : 0 ≤ M := by positivity
  have hdom :
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          M * (p.1 ^ 1 * Real.exp (-(Real.sin (2 * α) / (4 * t)) * p.1 ^ 2 + D * p.1)))
        polarDomain :=
    integrableOn_polarDomain_pow_mul_exp hc hM 1
  have hcont_G :
      ContinuousOn (fun p : ℝ × ℝ ↦ greenFunRad t x ((p.1 : ℂ) * rot) p.2 bc) polarDomain := by
    refine (continuousOn_greenFunRad_rotated_polar ht hx hα bc).mono ?_
    rw [polarDomain_def]
    exact prod_mono le_rfl (subset_univ _)
  have hcont_F :
      Continuous (fun p : ℝ × ℝ ↦ F (cPolarPoint ((p.1 : ℂ) * rot) p.2)) :=
    hF.continuous.comp (continuous_cPolarPoint.comp
      (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).prodMk
        continuous_snd))
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦
        greenFunRad t x ((p.1 : ℂ) * rot) p.2 bc *
          F (cPolarPoint ((p.1 : ℂ) * rot) p.2) * (p.1 : ℂ))
      polarDomain :=
    (hcont_G.mul hcont_F.continuousOn).mul
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_polarDomain) ?_
  filter_upwards [ae_restrict_mem measurableSet_polarDomain] with p hp
  have hp1 : 0 < p.1 := (mem_polarDomain_iff.mp hp).1
  have hG := norm_greenFunRad_rotated_le ht hx hα hp1 p.2 bc
  have hnorm_z : ‖(p.1 : ℂ) * rot‖ = p.1 := by
    rw [norm_mul, hnorm_rot, mul_one, Complex.norm_of_nonneg hp1.le]
  have hFp : ‖F (cPolarPoint ((p.1 : ℂ) * rot) p.2)‖ ≤ A * Real.exp (B * p.1) := by
    have h1 := hbound (cPolarPoint ((p.1 : ℂ) * rot) p.2)
    rwa [norm_cPolarPoint, hnorm_z] at h1
  have hnorm_p1 : ‖(p.1 : ℂ)‖ = p.1 := Complex.norm_of_nonneg hp1.le
  rw [norm_mul, norm_mul, hnorm_p1]
  calc ‖greenFunRad t x ((p.1 : ℂ) * rot) p.2 bc‖ *
        ‖F (cPolarPoint ((p.1 : ℂ) * rot) p.2)‖ * p.1
      ≤ (1 / (2 * Real.pi * t) *
          Real.exp (-(p.1 ^ 2 * Real.sin (2 * α)) / (4 * t) + 3 * polarRadius x * p.1 / (2 * t))) *
          (A * Real.exp (B * p.1)) * p.1 := by gcongr
    _ = M * (p.1 ^ 1 * Real.exp (-(Real.sin (2 * α) / (4 * t)) * p.1 ^ 2 + D * p.1)) := by
        simp only [M, D, pow_one, add_mul, Real.exp_add]; ring

/-- For fixed $\rho > 0$, the angular slice of the rotated Fresnel integrand is
`IntervalIntegrable` on $[-\pi/2, 3\pi/2]$. -/
theorem intervalIntegrable_psiFresnel_rotated (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F)
    {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    IntervalIntegrable
      (fun θ : ℝ ↦
        greenFunRad t x ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ bc *
          F (cPolarPoint ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ) * (ρ : ℂ))
      volume (-Real.pi / 2) (3 * Real.pi / 2) := by
  let rot : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hcont_G :
      Continuous (fun θ : ℝ ↦ greenFunRad t x ((ρ : ℂ) * rot) θ bc) := by
    have hcomp : ContinuousOn
        (fun θ : ℝ ↦ greenFunRad t x ((ρ : ℂ) * rot) θ bc) univ :=
      (continuousOn_greenFunRad_rotated_polar ht hx hα bc).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun θ _ ↦ ⟨hρ, mem_univ θ⟩)
    exact continuousOn_univ.mp hcomp
  have hcont_F : Continuous (fun θ : ℝ ↦ F (cPolarPoint ((ρ : ℂ) * rot) θ)) :=
    hF.continuous.comp (continuous_cPolarPoint.comp (continuous_const.prodMk continuous_id))
  exact ((hcont_G.mul hcont_F).mul continuous_const).intervalIntegrable _ _

/-- The inner $\theta$-integral of the rotated Fresnel integrand is Lebesgue integrable with respect
to $\rho \in (0, \infty)$. -/
theorem integrableOn_psiFresnel_rotated_radial (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F)
    {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    IntegrableOn
      (fun ρ : ℝ ↦ ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
        greenFunRad t x ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ bc *
          F (cPolarPoint ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ) * (ρ : ℂ))
      (Ioi (0 : ℝ)) := by
  have hpol := integrableOn_psiFresnel_rotated bc ht hx hF hα
  rw [IntegrableOn, polarDomain_def, Measure.volume_eq_prod, ← Measure.prod_restrict] at hpol
  refine IntegrableOn.congr_fun hpol.integral_prod_left (fun ρ _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [intervalIntegral.integral_of_le neg_pi_div_two_le_three_pi_div_two,
    integral_Ioc_eq_integral_Ioo]

/-! ### Fresnel Contour Rotation for $\Psi_{D,N}$ (`satz_Psi_Fresnel`, `Eq_Psi_Fresnel`) -/

private noncomputable def thetaIntegralGreenFunRed (bc : BoundaryCond) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (F : EuclideanSpace ℂ (Fin 2) → ℂ) (z : ℂ) : ℂ :=
  ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
    greenFunRed t x z θ bc * F (cPolarPoint z θ) * z

private lemma differentiableOn_thetaIntegralGreenFunRed (bc : BoundaryCond) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F) :
    DifferentiableOn ℂ (thetaIntegralGreenFunRed bc t x F) {z : ℂ | 0 < z.re} := by
  let r : ℝ := polarRadius x
  let φx : ℝ := polarAngle x
  have hr : 0 < r := polarRadius_pos hx
  let e₀ : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![0, 1]
  let gRed : ℂ × ℂ → ℂ := fun q ↦
    let w := ((r : ℂ) * q.1) ^ ((1 : ℂ) / 2) / (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2)
    Complex.exp (-((r : ℂ) ^ 2 + 2 * (r : ℂ) * q.1) / (4 * Complex.I * (t : ℂ))) /
        (8 * Complex.I * (Real.pi : ℂ) * (t : ℂ)) *
      (lambdaFun (w * Complex.cos (((φx : ℂ) - q.2) / 2)) +
        bc.sign * lambdaFun (-(w * Complex.sin (((φx : ℂ) + q.2) / 2))))
  let fHol : ℂ × ℂ → ℂ := fun q ↦
    gRed q * F ((q.1 * Complex.cos q.2) • e₀ + (q.1 * Complex.sin q.2) • e₁) * q.1
  let S : Set (ℂ × ℂ) := {q : ℂ × ℂ | 0 < q.1.re}
  have hS_open : IsOpen S := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  have hfHol_diff : DifferentiableOn ℂ fHol S := by
    have hfst : Differentiable ℂ (fun q : ℂ × ℂ ↦ q.1) := differentiable_fst
    have hsnd : Differentiable ℂ (fun q : ℂ × ℂ ↦ q.2) := differentiable_snd
    have hw_slice : DifferentiableOn ℂ
        (fun z : ℂ ↦ ((r : ℂ) * z) ^ ((1 : ℂ) / 2) / (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2))
        {z : ℂ | 0 < z.re} := by
      refine ((differentiable_id.const_mul (r : ℂ)).differentiableOn.cpow_const ?_).div_const _
      intro z hz
      rw [Complex.mem_slitPlane_iff]
      left
      simpa [Complex.mul_re] using mul_pos hr hz
    have hw : DifferentiableOn ℂ
        (fun q : ℂ × ℂ ↦ ((r : ℂ) * q.1) ^ ((1 : ℂ) / 2) /
          (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2)) S :=
      hw_slice.comp hfst.differentiableOn (fun _ hq ↦ hq)
    have hexp : DifferentiableOn ℂ
        (fun q : ℂ × ℂ ↦
          Complex.exp (-((r : ℂ) ^ 2 + 2 * (r : ℂ) * q.1) / (4 * Complex.I * (t : ℂ))) /
            (8 * Complex.I * (Real.pi : ℂ) * (t : ℂ))) S := by
      have hexp_all : Differentiable ℂ (fun q : ℂ × ℂ ↦
          Complex.exp (-((r : ℂ) ^ 2 + 2 * (r : ℂ) * q.1) / (4 * Complex.I * (t : ℂ))) /
            (8 * Complex.I * (Real.pi : ℂ) * (t : ℂ))) := by
        fun_prop
      exact hexp_all.differentiableOn
    have hcos : Differentiable ℂ (fun q : ℂ × ℂ ↦ Complex.cos (((φx : ℂ) - q.2) / 2)) := by
      fun_prop
    have hsin : Differentiable ℂ (fun q : ℂ × ℂ ↦ Complex.sin (((φx : ℂ) + q.2) / 2)) := by
      fun_prop
    have hgRed : DifferentiableOn ℂ gRed S :=
      hexp.mul ((differentiable_lambdaFun.comp_differentiableOn (hw.mul hcos.differentiableOn)).add
        ((differentiable_lambdaFun.comp_differentiableOn
          (hw.mul hsin.differentiableOn).neg).const_mul bc.sign))
    have hvec : Differentiable ℂ
        (fun q : ℂ × ℂ ↦ (q.1 * Complex.cos q.2) • e₀ + (q.1 * Complex.sin q.2) • e₁) :=
      ((hfst.mul (Complex.differentiable_cos.comp hsnd)).smul_const e₀).add
        ((hfst.mul (Complex.differentiable_sin.comp hsnd)).smul_const e₁)
    exact (hgRed.mul (hF.differentiable.comp hvec).differentiableOn).mul hfst.differentiableOn
  have hfHol_eval : ∀ (z : ℂ) (θ : ℝ),
      fHol (z, (θ : ℂ)) = greenFunRed t x z θ bc * F (cPolarPoint z θ) * z := by
    intro z θ
    have hvec_eq :
        (z * Complex.cos (θ : ℂ)) • e₀ + (z * Complex.sin (θ : ℂ)) • e₁ = cPolarPoint z θ := by
      ext i
      fin_cases i <;> simp [e₀, e₁, PiLp.add_apply, PiLp.smul_apply]
    have hcos_eq : Complex.cos (((φx : ℂ) - (θ : ℂ)) / 2) =
        (Real.cos ((φx - θ) / 2) : ℂ) := by
      rw [← Complex.ofReal_sub, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div,
        Complex.ofReal_cos]
    have hsin_eq : Complex.sin (((φx : ℂ) + (θ : ℂ)) / 2) =
        (Real.sin ((φx + θ) / 2) : ℂ) := by
      rw [← Complex.ofReal_add, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div,
        Complex.ofReal_sin]
    dsimp only [fHol, gRed]
    rw [hvec_eq, greenFunRed_def, hcos_eq, hsin_eq]
  let K : Set ℂ := Complex.ofReal '' Icc (-Real.pi / 2) (3 * Real.pi / 2)
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  let φ : ℝ → ℂ := fun θ ↦ ((max (-Real.pi / 2) (min (3 * Real.pi / 2) θ) : ℝ) : ℂ)
  have hφ : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))
  have hφK : ∀ θ : ℝ, φ θ ∈ K := fun θ ↦ by
    refine ⟨max (-Real.pi / 2) (min (3 * Real.pi / 2) θ), ⟨le_max_left _ _, ?_⟩, rfl⟩
    exact max_le neg_pi_div_two_le_three_pi_div_two (min_le_left _ _)
  let μ : Measure ℝ := volume.restrict (Ioc (-Real.pi / 2) (3 * Real.pi / 2))
  have hg : Integrable (fun _ : ℝ ↦ (1 : ℂ)) μ :=
    (continuous_const.integrableOn_Icc (a := -Real.pi / 2)
      (b := 3 * Real.pi / 2)).mono_set Ioc_subset_Icc_self
  intro z₀ hz₀
  have hana_y : ∀ y ∈ K, AnalyticAt ℂ fHol (z₀, y) := fun y _ ↦
    hfHol_diff.analyticAt_of_finiteDimensional (hS_open.mem_nhds (by simpa [S] using hz₀))
  have hana := TauCeti.analyticAt_integral_smul hK hφ hφK hana_y hg
  have hfun_eq :
      (fun z ↦ ∫ θ, (1 : ℂ) • fHol (z, φ θ) ∂μ) = thetaIntegralGreenFunRed bc t x F := by
    ext z
    dsimp only [thetaIntegralGreenFunRed]
    rw [intervalIntegral.integral_of_le neg_pi_div_two_le_three_pi_div_two]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    have hθ_eq : max (-Real.pi / 2) (min (3 * Real.pi / 2) θ) = θ := by
      rw [min_eq_right hθ.2, max_eq_right hθ.1.le]
    dsimp only [φ]
    rw [hθ_eq, one_smul, hfHol_eval z θ]
  rw [hfun_eq] at hana
  exact hana.differentiableAt.differentiableWithinAt

private lemma norm_thetaIntegralGreenFunRed_le (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hbound : ∀ z, ‖F z‖ ≤ A * Real.exp (B * ‖z‖))
    {z : ℂ} (hz : 0 < z.re) :
    ‖thetaIntegralGreenFunRed bc t x F z‖ ≤
      (A / t) * Real.exp ((3 * polarRadius x / (2 * t) + B + 1) * ‖z‖) := by
  have hslice : ∀ θ ∈ uIoc (-Real.pi / 2) (3 * Real.pi / 2),
      ‖greenFunRed t x z θ bc * F (cPolarPoint z θ) * z‖ ≤
        A / (2 * Real.pi * t) * Real.exp ((3 * polarRadius x / (2 * t) + B + 1) * ‖z‖) := by
    intro θ _
    have hG := norm_greenFunRed_le ht hx hz θ bc
    have hFz : ‖F (cPolarPoint z θ)‖ ≤ A * Real.exp (B * ‖z‖) := by
      simpa only [norm_cPolarPoint] using hbound (cPolarPoint z θ)
    have hz_exp : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
    rw [norm_mul, norm_mul]
    calc ‖greenFunRed t x z θ bc‖ * ‖F (cPolarPoint z θ)‖ * ‖z‖
        ≤ (1 / (2 * Real.pi * t) * Real.exp (3 * polarRadius x * ‖z‖ / (2 * t))) *
            (A * Real.exp (B * ‖z‖)) * Real.exp ‖z‖ := by gcongr
      _ = A / (2 * Real.pi * t) * Real.exp ((3 * polarRadius x / (2 * t) + B + 1) * ‖z‖) := by
          rw [add_mul, add_mul, Real.exp_add, Real.exp_add]; ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hslice
  have hlen : |3 * Real.pi / 2 - (-Real.pi / 2)| = 2 * Real.pi := by
    rw [show 3 * Real.pi / 2 - (-Real.pi / 2) = 2 * Real.pi by ring,
      abs_of_pos Real.two_pi_pos]
  rw [hlen] at hint
  refine hint.trans_eq ?_
  field_simp [Real.pi_ne_zero, ht.ne']

private lemma psiRegInt_eq_fresnel_real (bc : BoundaryCond) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F) :
    psiRegInt bc t x F ε =
      ∫ ρ in Ioi (0 : ℝ),
        Complex.exp (-((ε : ℂ) * (ρ : ℂ) ^ 2)) *
          Complex.exp (Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (ρ : ℂ) ^ 2) *
          thetaIntegralGreenFunRed bc t x F (ρ : ℂ) := by
  rw [psiRegInt_def, integral_halfPlaneOmega_polar_iterated
    (integrableOn_psiRegInt_integrand bc hε ht hx hF)]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  have hρ_pos : 0 < ρ := hρ
  have hθ_eq :
      (∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
        ρ • (((Real.exp (-ε * ‖polarPoint ρ θ‖ ^ 2) : ℝ) : ℂ) *
          greenFun bc t x (polarPoint ρ θ) * F (ofRealVec (polarPoint ρ θ)))) =
        ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
          (Complex.exp (-((ε : ℂ) * (ρ : ℂ) ^ 2)) *
            Complex.exp (Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (ρ : ℂ) ^ 2)) *
            (greenFunRed t x (ρ : ℂ) θ bc * F (cPolarPoint (ρ : ℂ) θ) * (ρ : ℂ)) := by
    rw [intervalIntegral.integral_of_le neg_pi_div_two_le_three_pi_div_two,
      intervalIntegral.integral_of_le neg_pi_div_two_le_three_pi_div_two,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hexp1 : ((Real.exp (-ε * ‖polarPoint ρ θ‖ ^ 2) : ℝ) : ℂ) =
        Complex.exp (-((ε : ℂ) * (ρ : ℂ) ^ 2)) := by
      rw [norm_polarPoint hρ_pos.le θ, Complex.ofReal_exp]
      push_cast
      ring
    have hden : (4 * Complex.I * (t : ℂ)) ≠ 0 := by simp [Complex.I_ne_zero, ht.ne']
    have hexp2 : -((ρ : ℂ) ^ 2) / (4 * Complex.I * (t : ℂ)) =
        Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (ρ : ℂ) ^ 2 := by
      push_cast; field_simp [Complex.I_ne_zero, ht.ne']; rw [Complex.I_sq]; ring
    rw [Complex.real_smul, hexp1, greenFun_polarPoint bc t x hρ_pos hθ,
      greenFunRad_eq_exp_mul_greenFunRed ht.ne' x (ρ : ℂ) θ bc, hexp2,
      cPolarPoint_ofReal ρ θ]
    ring
  rw [hθ_eq, intervalIntegral.integral_const_mul]
  rfl

/-- **Fresnel contour representation** (`satz_Psi_Fresnel`, `Eq_Psi_Fresnel`, `main.tex:221-226`):
for $t > 0$, $\mathbf{x} \in \Omega$, $F \in \mathcal{A}_1(\mathbb{C}^2)$, and
$\alpha \in (0, \pi/2)$, the $\varepsilon$-regularized integral converges as $\varepsilon \to 0^+$
to the rotated polar integral along the ray $e^{i\alpha}(0, \infty)$. -/
theorem tendsto_psiRegInt_fresnel (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    Tendsto (psiRegInt bc t x F) (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.exp (2 * Complex.I * (α : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ), ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
          greenFunRad t x ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ bc *
            F (cPolarPoint ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ) * (ρ : ℂ))) := by
  obtain ⟨_, A, hA, B, hB, hbound⟩ := (isExpTypeA1_def F).mp hF
  have hr0 : 0 ≤ polarRadius x := (polarRadius_pos hx).le
  let a : ℝ := 1 / (4 * t)
  have ha : 0 < a := by positivity
  let A' : ℝ := A / t
  let B' : ℝ := 3 * polarRadius x / (2 * t) + B + 1
  have hA' : 0 ≤ A' := div_nonneg hA ht.le
  have hB' : 0 ≤ B' := by dsimp only [B']; positivity
  have hf_diff : DifferentiableOn ℂ (thetaIntegralGreenFunRed bc t x F) {z : ℂ | 0 < z.re} :=
    differentiableOn_thetaIntegralGreenFunRed bc t hx hF
  have hf_bd : ∀ z : ℂ, 0 < z.re →
      ‖thetaIntegralGreenFunRed bc t x F z‖ ≤ A' * Real.exp (B' * ‖z‖) := fun z hz ↦
    norm_thetaIntegralGreenFunRed_le bc ht hx hA hB hbound hz
  have hlim := tendsto_fresnel_integral ha hα hA' hB' hf_diff hf_bd
  let rot : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hrhs :
      rot * ∫ ρ in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (a : ℂ) * ((ρ : ℂ) * rot) ^ 2) *
          thetaIntegralGreenFunRed bc t x F ((ρ : ℂ) * rot) =
      Complex.exp (2 * Complex.I * (α : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ), ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
          greenFunRad t x ((ρ : ℂ) * rot) θ bc *
            F (cPolarPoint ((ρ : ℂ) * rot) θ) * (ρ : ℂ) := by
    have hinner : ∀ ρ : ℝ,
        Complex.exp (Complex.I * (a : ℂ) * ((ρ : ℂ) * rot) ^ 2) *
          thetaIntegralGreenFunRed bc t x F ((ρ : ℂ) * rot) =
        rot * ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
          greenFunRad t x ((ρ : ℂ) * rot) θ bc *
            F (cPolarPoint ((ρ : ℂ) * rot) θ) * (ρ : ℂ) := by
      intro ρ
      dsimp only [thetaIntegralGreenFunRed]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hexp : Complex.exp (Complex.I * (a : ℂ) * ((ρ : ℂ) * rot) ^ 2) =
          Complex.exp (-(((ρ : ℂ) * rot) ^ 2) / (4 * Complex.I * (t : ℂ))) := by
        congr 1; dsimp only [a]; push_cast
        field_simp [Complex.I_ne_zero, ht.ne']; rw [Complex.I_sq]; ring
      rw [hexp, greenFunRad_eq_exp_mul_greenFunRed ht.ne' x ((ρ : ℂ) * rot) θ bc]
      ring
    simp_rw [hinner]
    rw [integral_const_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [hrhs] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (psiRegInt_eq_fresnel_real bc hε ht hx hF).symm

/-- **Fresnel contour representation** (`satz_Psi_Fresnel`, `Eq_Psi_Fresnel`, `main.tex:221-226`)
stated for `psiWave`. -/
theorem psiWave_eq_fresnel (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    psiWave bc t x F =
      Complex.exp (2 * Complex.I * (α : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ), ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
          greenFunRad t x ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ bc *
            F (cPolarPoint ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ) * (ρ : ℂ) :=
  psiWave_eq_of_tendsto (tendsto_psiRegInt_fresnel bc ht hx hF hα)

/-! ### Differential Operator Coefficients: Monomial Evaluation & Bounds -/

/-- Evaluation of `diffCoeffWith` via `psiWave` applied to the monomial $z_1^{n_1} z_2^{n_2}$. -/
theorem diffCoeffWith_eq_psiWave_monomial (bc : BoundaryCond) {α t : ℝ}
    (hα : α ∈ Ioo 0 (Real.pi / 2)) (ht : 0 < t) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ halfPlaneOmega) (n₁ n₂ : ℕ) :
    diffCoeffWith bc α t x n₁ n₂ =
      psiWave bc t x (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0 ^ n₁ * z 1 ^ n₂) /
        ((n₁.factorial : ℂ) * (n₂.factorial : ℂ)) := by
  have hpsi := psiWave_eq_fresnel bc ht hx (isExpTypeA1_monomial n₁ n₂) hα
  rw [hpsi, diffCoeffWith_def]
  set rot : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hinner : ∀ ρ : ℝ,
      (∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
        greenFunRad t x ((ρ : ℂ) * rot) θ bc *
          (cPolarPoint ((ρ : ℂ) * rot) θ 0 ^ n₁ *
            cPolarPoint ((ρ : ℂ) * rot) θ 1 ^ n₂) * (ρ : ℂ)) =
      Complex.exp (((n₁ + n₂ : ℕ) : ℂ) * Complex.I * (α : ℂ)) *
        ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
          greenFunRad t x ((ρ : ℂ) * rot) θ bc *
            (Real.cos θ : ℂ) ^ n₁ * (Real.sin θ : ℂ) ^ n₂ * ((ρ : ℂ) ^ (n₁ + n₂ + 1)) := by
    intro ρ
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [cPolarPoint_apply_zero, cPolarPoint_apply_one, mul_pow]
    have hrot_pow : rot ^ n₁ * rot ^ n₂ =
        Complex.exp (((n₁ + n₂ : ℕ) : ℂ) * Complex.I * (α : ℂ)) := by
      dsimp only [rot]; rw [← pow_add, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hρ_pow : (ρ : ℂ) ^ n₁ * (ρ : ℂ) ^ n₂ * (ρ : ℂ) = (ρ : ℂ) ^ (n₁ + n₂ + 1) := by
      rw [← pow_add, ← pow_succ]
    calc greenFunRad t x ((ρ : ℂ) * rot) θ bc *
          ((ρ : ℂ) ^ n₁ * rot ^ n₁ * (Real.cos θ : ℂ) ^ n₁ *
            ((ρ : ℂ) ^ n₂ * rot ^ n₂ * (Real.sin θ : ℂ) ^ n₂)) * (ρ : ℂ)
        = (rot ^ n₁ * rot ^ n₂) * (greenFunRad t x ((ρ : ℂ) * rot) θ bc *
            (Real.cos θ : ℂ) ^ n₁ * (Real.sin θ : ℂ) ^ n₂ *
            ((ρ : ℂ) ^ n₁ * (ρ : ℂ) ^ n₂ * (ρ : ℂ))) := by ring
      _ = Complex.exp (((n₁ + n₂ : ℕ) : ℂ) * Complex.I * (α : ℂ)) *
            (greenFunRad t x ((ρ : ℂ) * rot) θ bc *
              (Real.cos θ : ℂ) ^ n₁ * (Real.sin θ : ℂ) ^ n₂ * ((ρ : ℂ) ^ (n₁ + n₂ + 1))) := by
          rw [hrot_pow, hρ_pow]
  simp_rw [hinner]
  rw [integral_const_mul]
  have hexp :
      Complex.exp (2 * Complex.I * (α : ℂ)) *
          Complex.exp (((n₁ + n₂ : ℕ) : ℂ) * Complex.I * (α : ℂ)) =
        Complex.exp (((n₁ + n₂ + 2 : ℕ) : ℂ) * Complex.I * (α : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hexp]
  ring

/-- The expansion coefficient `diffCoeffWith` is independent of the contour angle
$\alpha \in (0, \pi/2)$ and equals `diffCoeff` (`main.tex:295`). -/
theorem diffCoeffWith_eq_diffCoeff (bc : BoundaryCond) {α t : ℝ}
    (hα : α ∈ Ioo 0 (Real.pi / 2)) (ht : 0 < t) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ halfPlaneOmega) (n₁ n₂ : ℕ) :
    diffCoeffWith bc α t x n₁ n₂ = diffCoeff bc t x n₁ n₂ := by
  rw [diffCoeff_def, diffCoeffWith_eq_psiWave_monomial bc hα ht hx n₁ n₂,
    diffCoeffWith_eq_psiWave_monomial bc pi_div_four_mem_Ioo ht hx n₁ n₂]

/-- Coefficient bound (`Eq_c_estimate`, `main.tex:367`) for `diffCoeffWith` at any contour angle
$\alpha \in (0, \pi/2)$. -/
theorem norm_diffCoeffWith_le (bc : BoundaryCond) {α t : ℝ}
    (hα : α ∈ Ioo 0 (Real.pi / 2)) (ht : 0 < t) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ halfPlaneOmega) (n₁ n₂ : ℕ) :
    ‖diffCoeffWith bc α t x n₁ n₂‖ ≤
      Real.pi ^ 2 / (2 * t * Real.Gamma (((n₁ + 1 : ℕ) : ℝ) / 2) *
          Real.Gamma (((n₂ + 1 : ℕ) : ℝ) / 2)) *
        (16 * t / Real.sin (2 * α)) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) *
        Real.exp (9 * polarRadius x ^ 2 / (2 * t * Real.sin (2 * α))) := by
  rw [diffCoeffWith_def]
  set s : ℝ := Real.sin (2 * α)
  set r : ℝ := polarRadius x
  have hs : 0 < s := sin_two_mul_pos hα
  have hfac_pos : 0 < (n₁.factorial : ℝ) * (n₂.factorial : ℝ) := by positivity
  have hnorm_pref :
      ‖Complex.exp (((n₁ + n₂ + 2 : ℕ) : ℂ) * Complex.I * (α : ℂ)) /
          ((n₁.factorial : ℂ) * (n₂.factorial : ℂ))‖ =
        1 / ((n₁.factorial : ℝ) * (n₂.factorial : ℝ)) := by
    rw [norm_div]
    have hexp_norm : ‖Complex.exp (((n₁ + n₂ + 2 : ℕ) : ℂ) * Complex.I * (α : ℂ))‖ = 1 := by
      rw [show (((n₁ + n₂ + 2 : ℕ) : ℂ) * Complex.I * (α : ℂ)) =
          Complex.I * (((((n₁ + n₂ + 2 : ℕ) : ℝ) * α : ℝ) : ℂ)) by push_cast; ring]
      exact norm_exp_I_mul_ofReal _
    have hden_norm : ‖(n₁.factorial : ℂ) * (n₂.factorial : ℂ)‖ =
        (n₁.factorial : ℝ) * (n₂.factorial : ℝ) := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    rw [hexp_norm, hden_norm]
  let g : ℝ → ℂ := fun ρ ↦
    ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
      greenFunRad t x ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ bc *
        (Real.cos θ : ℂ) ^ n₁ * (Real.sin θ : ℂ) ^ n₂ * ((ρ : ℂ) ^ (n₁ + n₂ + 1))
  let dom : ℝ → ℝ := fun ρ ↦
    (1 / t * Real.exp (9 * r ^ 2 / (2 * t * s))) *
      (ρ ^ (n₁ + n₂ + 1) * Real.exp (-(s / (8 * t)) * ρ ^ 2))
  have hdom_int : IntegrableOn dom (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_pow_mul_exp_neg (by positivity : 0 < s / (8 * t))
      (n₁ + n₂ + 1)).const_mul _
  have hslice_le : ∀ ρ ∈ Ioi (0 : ℝ), ‖g ρ‖ ≤ dom ρ := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hρ
    have hθ_le : ∀ θ ∈ uIoc (-Real.pi / 2) (3 * Real.pi / 2),
        ‖greenFunRad t x ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ bc *
            (Real.cos θ : ℂ) ^ n₁ * (Real.sin θ : ℂ) ^ n₂ * ((ρ : ℂ) ^ (n₁ + n₂ + 1))‖ ≤
          1 / (2 * Real.pi * t) *
            Real.exp (-(ρ ^ 2 * s) / (4 * t) + 3 * r * ρ / (2 * t)) * ρ ^ (n₁ + n₂ + 1) := by
      intro θ _
      have hG := norm_greenFunRad_rotated_le ht hx hα hρ_pos θ bc
      have hcos : ‖(Real.cos θ : ℂ) ^ n₁‖ ≤ 1 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
      have hsin : ‖(Real.sin θ : ℂ) ^ n₂‖ ≤ 1 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
      have hpow : ‖(ρ : ℂ) ^ (n₁ + n₂ + 1)‖ = ρ ^ (n₁ + n₂ + 1) := by
        rw [norm_pow, Complex.norm_of_nonneg hρ_pos.le]
      rw [norm_mul, norm_mul, norm_mul, hpow]
      calc ‖greenFunRad t x ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ bc‖ *
            ‖(Real.cos θ : ℂ) ^ n₁‖ * ‖(Real.sin θ : ℂ) ^ n₂‖ * ρ ^ (n₁ + n₂ + 1)
          ≤ ‖greenFunRad t x ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ bc‖ *
              1 * 1 * ρ ^ (n₁ + n₂ + 1) := by gcongr
        _ = ‖greenFunRad t x ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ bc‖ *
              ρ ^ (n₁ + n₂ + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hG (by positivity)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hθ_le
    have hlen : |3 * Real.pi / 2 - (-Real.pi / 2)| = 2 * Real.pi := by
      rw [show 3 * Real.pi / 2 - (-Real.pi / 2) = 2 * Real.pi by ring,
        abs_of_pos Real.two_pi_pos]
    rw [hlen] at hint
    have hexp_sq :
        -(ρ ^ 2 * s) / (4 * t) + 3 * r * ρ / (2 * t) ≤
          -(s / (8 * t)) * ρ ^ 2 + 9 * r ^ 2 / (2 * t * s) := by
      have hsq : 0 ≤ (s * ρ - 6 * r) ^ 2 / (8 * t * s) := by positivity
      have hid :
          (-(s / (8 * t)) * ρ ^ 2 + 9 * r ^ 2 / (2 * t * s)) -
            (-(ρ ^ 2 * s) / (4 * t) + 3 * r * ρ / (2 * t)) =
            (s * ρ - 6 * r) ^ 2 / (8 * t * s) := by
        field_simp [ht.ne', hs.ne']; ring
      linarith
    calc ‖g ρ‖
        ≤ 1 / (2 * Real.pi * t) *
            Real.exp (-(ρ ^ 2 * s) / (4 * t) + 3 * r * ρ / (2 * t)) * ρ ^ (n₁ + n₂ + 1) *
            (2 * Real.pi) := hint
      _ = 1 / t * (ρ ^ (n₁ + n₂ + 1) *
            Real.exp (-(ρ ^ 2 * s) / (4 * t) + 3 * r * ρ / (2 * t))) := by
          field_simp [Real.pi_ne_zero, ht.ne']
      _ ≤ 1 / t * (ρ ^ (n₁ + n₂ + 1) *
            Real.exp (-(s / (8 * t)) * ρ ^ 2 + 9 * r ^ 2 / (2 * t * s))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr hexp_sq) (by positivity)) (by positivity)
      _ = dom ρ := by dsimp only [dom]; rw [Real.exp_add]; ring
  have hnorm_int : ‖∫ ρ in Ioi (0 : ℝ), g ρ‖ ≤ ∫ ρ in Ioi (0 : ℝ), dom ρ :=
    (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_of_nonneg (fun _ _ ↦ norm_nonneg _) hslice_le hdom_int)
  have hgamma_int :
      (∫ ρ in Ioi (0 : ℝ), ρ ^ (n₁ + n₂ + 1) * Real.exp (-(s / (8 * t)) * ρ ^ 2)) =
        (1 / 2) * (8 * t / s) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) *
          Real.Gamma (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) := by
    have hpow_eq :
        EqOn (fun ρ : ℝ ↦ ρ ^ (n₁ + n₂ + 1) * Real.exp (-(s / (8 * t)) * ρ ^ 2))
          (fun ρ : ℝ ↦ ρ ^ ((n₁ + n₂ + 1 : ℕ) : ℝ) * Real.exp (-(s / (8 * t)) * ρ ^ (2 : ℝ)))
          (Ioi (0 : ℝ)) := by
      intro ρ _; dsimp only; rw [Real.rpow_natCast, Real.rpow_two]
    rw [setIntegral_congr_fun measurableSet_Ioi hpow_eq]
    have hq_gt : (-1 : ℝ) < ((n₁ + n₂ + 1 : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (n₁ + n₂ + 1)]
    have hval := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((n₁ + n₂ + 1 : ℕ) : ℝ))
      (b := s / (8 * t)) (by norm_num) hq_gt (by positivity)
    have hq1 : ((n₁ + n₂ + 1 : ℕ) : ℝ) + 1 = ((n₁ + n₂ + 2 : ℕ) : ℝ) := by
      push_cast; ring
    have hbase : (s / (8 * t)) ^ (-((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) =
        (8 * t / s) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) := by
      rw [show -((n₁ + n₂ + 2 : ℕ) : ℝ) / 2 = -(((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) by ring,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [hq1, hbase] at hval
    rw [hval]; ring
  have hdom_eval :
      (∫ ρ in Ioi (0 : ℝ), dom ρ) =
        (1 / (2 * t)) * Real.exp (9 * r ^ 2 / (2 * t * s)) *
          (8 * t / s) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) *
          Real.Gamma (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) := by
    dsimp only [dom]
    rw [integral_const_mul, hgamma_int]
    ring
  have hgam_le := gamma_half_add_div_factorial_le n₁ n₂
  have hpow_comb :
      (2 : ℝ) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) *
          (8 * t / s) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) =
        (16 * t / s) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    ring
  have hG1 : 0 < Real.Gamma (((n₁ + 1 : ℕ) : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))
  have hG2 : 0 < Real.Gamma (((n₂ + 1 : ℕ) : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))
  rw [norm_mul, hnorm_pref]
  calc 1 / ((n₁.factorial : ℝ) * (n₂.factorial : ℝ)) * ‖∫ ρ in Ioi (0 : ℝ), g ρ‖
      ≤ 1 / ((n₁.factorial : ℝ) * (n₂.factorial : ℝ)) * ∫ ρ in Ioi (0 : ℝ), dom ρ :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = (Real.Gamma (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) / ((n₁.factorial : ℝ) * (n₂.factorial : ℝ))) *
          ((1 / (2 * t)) * (8 * t / s) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) *
            Real.exp (9 * r ^ 2 / (2 * t * s))) := by
        rw [hdom_eval]
        ring
    _ ≤ (Real.pi ^ 2 * (2 : ℝ) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) /
            (Real.Gamma (((n₁ + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((n₂ + 1 : ℕ) : ℝ) / 2))) *
          ((1 / (2 * t)) * (8 * t / s) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) *
            Real.exp (9 * r ^ 2 / (2 * t * s))) := by
        gcongr
    _ = Real.pi ^ 2 / (2 * t * Real.Gamma (((n₁ + 1 : ℕ) : ℝ) / 2) *
            Real.Gamma (((n₂ + 1 : ℕ) : ℝ) / 2)) *
          ((2 : ℝ) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) *
            (8 * t / s) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2)) *
          Real.exp (9 * r ^ 2 / (2 * t * s)) := by
        field_simp [ht.ne', hG1.ne', hG2.ne']
    _ = Real.pi ^ 2 / (2 * t * Real.Gamma (((n₁ + 1 : ℕ) : ℝ) / 2) *
            Real.Gamma (((n₂ + 1 : ℕ) : ℝ) / 2)) *
          (16 * t / s) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) *
          Real.exp (9 * r ^ 2 / (2 * t * s)) := by
        rw [hpow_comb]

/-- Coefficient bound (`Eq_c_estimate`, `main.tex:367`) for the canonical coefficient
`diffCoeff` (evaluated at $\alpha = \pi/4$). -/
theorem norm_diffCoeff_le (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega) (n₁ n₂ : ℕ) :
    ‖diffCoeff bc t x n₁ n₂‖ ≤
      Real.pi ^ 2 / (2 * t * Real.Gamma (((n₁ + 1 : ℕ) : ℝ) / 2) *
          Real.Gamma (((n₂ + 1 : ℕ) : ℝ) / 2)) *
        (16 * t) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) *
        Real.exp (9 * polarRadius x ^ 2 / (2 * t)) := by
  have h := norm_diffCoeffWith_le bc pi_div_four_mem_Ioo ht hx n₁ n₂
  have hsin : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [← diffCoeff_def, hsin, div_one, mul_one] at h
  exact h

end Papers.arxiv_2305_19715
