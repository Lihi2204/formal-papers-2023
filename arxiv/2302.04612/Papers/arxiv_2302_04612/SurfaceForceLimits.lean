module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Nöldner, Martin Burger, Harald Garcke, "Sharp interface analysis of a diffuse interface
model for cell blebbing with linker dynamics", arXiv:2302.04612 (v1),
https://arxiv.org/abs/2302.04612. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.04612/README.md. -/

public import Papers.arxiv_2302_04612.MomentumLimit
public import Papers.arxiv_2302_04612.WillmoreProfile

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Willmore Bending and Ginzburg–Landau Capillary Sharp-Interface Force Limits

Formalization under standard Lean axioms of Sections 4.2.3–4.2.4 of Nöldner–Burger–Garcke
(`arXiv:2302.04612v1`), proving the sharp-interface concentration limits of the diffuse Willmore
bending force (Lemma 4.2, with sharp prefactor $C_\beta = \frac{1}{2}\beta Z$) and the diffuse
Ginzburg–Landau capillary force (with sharp prefactor $C_\gamma = \gamma Z$), together with
unconditional curved 3D sphere witnesses on `sphereSignedDist (d := 3) R`.

## Main declarations

- **Tubular remainder vanishing**: `integrableOn_o_eps_and_profile`,
  `tendsto_tube_o_eps_and_profile`.
- **Willmore bending force concentration limit (Section 4.2.3, Lemma 4.2)**:
  `integral_mul_optimalProfileDeriv2_mul_optimalProfileDeriv`,
  `integral_wang_deriv_mul_optimalProfileDeriv`,
  `optimalProfileDeriv_third_sub_doubleWellDeriv2_eq_zero`,
  `integral_linearizedAllenCahnOp_mul_optimalProfileDeriv_eq_zero`,
  `tendsto_willmore_laplacian_term_tube`, `tendsto_willmore_cubic_curv_first_tube`,
  `tendsto_willmore_cubic_curv_second_tube`, `tendsto_willmore_aux_profile_tube`,
  `tendsto_willmore_wang_term_tube`, `l2GradWillmore_optimalProfile_eq`,
  `integral_inner_sharpWillmoreForce_eq`, `tendsto_willmore_force_tube`.
- **Ginzburg–Landau capillary force limit and curved 3D sphere witnesses (Section 4.2.4)**:
  `integral_inner_sharpSurfaceTensionForce_eq`, `tendsto_gl_force_tube`,
  `l2GradWillmore_optimalProfile_sphereSignedDist`,
  `integral_sharpWillmoreForce_sphereSignedDist_eq_zero`,
  `tendsto_gl_force_sphereSignedDist`, `tendsto_willmore_force_sphereSignedDist`.

## Source correspondence

`main_arxive.tex` (`arXiv:2302.04612v1`), Sections 4.2.3–4.2.4
(L6317–7703):
- Section 4.2.3 (Lemma 4.2, L6317–7650,
  `\label{lemma:formal asymptotics:singular limit:canham-helfrich force terms:approximation}`):
  `integral_mul_optimalProfileDeriv2_mul_optimalProfileDeriv`,
  `integral_wang_deriv_mul_optimalProfileDeriv`,
  `optimalProfileDeriv_third_sub_doubleWellDeriv2_eq_zero`,
  `integral_linearizedAllenCahnOp_mul_optimalProfileDeriv_eq_zero`,
  `tendsto_willmore_laplacian_term_tube`, `tendsto_willmore_cubic_curv_first_tube`,
  `tendsto_willmore_cubic_curv_second_tube`, `tendsto_willmore_aux_profile_tube`,
  `tendsto_willmore_wang_term_tube`, `l2GradWillmore_optimalProfile_eq`,
  `integral_inner_sharpWillmoreForce_eq`, `tendsto_willmore_force_tube`.
- Section 4.2.4 (`\subsubsection{Force terms of ...}`, L7651–7703):
  `integral_inner_sharpSurfaceTensionForce_eq`, `tendsto_gl_force_tube`,
  `l2GradWillmore_optimalProfile_sphereSignedDist`,
  `integral_sharpWillmoreForce_sphereSignedDist_eq_zero`,
  `tendsto_gl_force_sphereSignedDist`, `tendsto_willmore_force_sphereSignedDist`.

## Formalization notes

- In Section 4.2.4 (L7673), the intermediate formula for the chemical potential writes
  $\mu_\varepsilon(\vartheta) = \gamma \hat\vartheta_0' \bar H + O(\varepsilon)$ with an extra
  factor $\gamma$, although $\gamma$ was already factored out in
  $\nabla^{L^2}\mathcal{G}_\varepsilon = \gamma \mu_\varepsilon$ at L7654 and only a single factor
  $\gamma$ appears in the final limit at L7686–7698; `tendsto_gl_force_tube` proves the limit with
  the single sharp factor $\gamma Z$.
-/

public section

open Asymptotics EuclideanGeometry Filter MeasureTheory PhaseField Set
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2302_04612

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Tubular remainder vanishing helpers -/

section TubularRemainderHelpers

private lemma deriv_wangProfile_eq (z : ℝ) :
    deriv PhaseField.wangProfile z =
      (optimalProfileDeriv z + z * optimalProfileDeriv2 z) / 2 := by
  have h : HasDerivAt PhaseField.wangProfile
      ((optimalProfileDeriv z + z * optimalProfileDeriv2 z) / 2) z := by
    rw [show PhaseField.wangProfile = fun t ↦ t * optimalProfileDeriv t / 2 from
      funext PhaseField.wangProfile_def]
    exact (((hasDerivAt_id' z).fun_mul (hasDerivAt_optimalProfileDeriv z)).div_const 2)
      |>.congr_deriv (by ring)
  exact h.deriv

/-- Tubular integrability of a remainder $R(\varepsilon, x)$ dominated by
$C_1 |p(d(x)/\varepsilon)| + C_2 \varepsilon$ on `openTube d δ`. -/
theorem integrableOn_o_eps_and_profile {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) (hcomp : IsCompact (levelSet d 0))
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_int : Integrable p)
    {R : ℝ → E3 → ℝ} {C₁ C₂ ε : ℝ} (hε : 0 < ε)
    (hR_cont : ContinuousOn (R ε) (openTube d δ))
    (hR_le : ∀ x ∈ openTube d δ, |R ε x| ≤ C₁ * |p (d x / ε)| + C₂ * ε) :
    IntegrableOn (fun x ↦ |p (d x / ε)|) (openTube d δ) ∧
      IntegrableOn (R ε) (openTube d δ) := by
  have hUδ := isOpen_openTube hcont δ
  have hvol := volume_openTube_lt_top hδ hcont hC2 heik hcomp
  have hp_int_tube : IntegrableOn (fun x ↦ |p (d x / ε)|) (openTube d δ) := by
    have h := integrableOn_concentration_tube hδ hcont hC2 heik hcomp
      (continuous_abs.measurable.comp hp_meas) hp_int.norm (f := fun _ ↦ (1 : ℝ))
      continuousOn_const (M := 1) (fun _ _ ↦ by norm_num) hε
    simpa only [Function.comp_apply, mul_one] using h
  refine ⟨hp_int_tube, ((hp_int_tube.const_mul C₁).add (integrableOn_const hvol.ne)).mono'
    (hR_cont.aestronglyMeasurable hUδ.measurableSet)
    ((ae_restrict_mem hUδ.measurableSet).mono fun x hx ↦
      (Real.norm_eq_abs _).symm ▸ hR_le x hx)⟩

/-- Tubular $L^1$ remainder vanishing: if $|R(\varepsilon, x)| \le C_1 |p(d(x)/\varepsilon)| +
C_2 \varepsilon$ on `openTube d δ` for sufficiently small $\varepsilon > 0$ and an integrable
profile $p$, then $\int_{T_\delta(S)} R(\varepsilon, x)\,dx \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_tube_o_eps_and_profile {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) (hcomp : IsCompact (levelSet d 0))
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_int : Integrable p)
    {R : ℝ → E3 → ℝ} (hR_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (R ε) (openTube d δ))
    {C₁ C₂ : ℝ}
    (hR_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ x ∈ openTube d δ, |R ε x| ≤ C₁ * |p (d x / ε)| + C₂ * ε) :
    Tendsto (fun ε : ℝ ↦ ∫ x in openTube d δ, R ε x) (𝓝[>] 0) (𝓝 0) := by
  have hUδ := isOpen_openTube hcont δ
  have hvol := volume_openTube_lt_top hδ hcont hC2 heik hcomp
  have hp_lim := tendsto_concentration_integral_tube hδ hcont hC2 heik hcomp
    (continuous_abs.measurable.comp hp_meas) hp_int.norm
    (f_ε := fun _ _ ↦ (1 : ℝ)) (f := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ continuousOn_const) ⟨1, zero_le_one, fun _ _ _ _ ↦ by norm_num⟩
    (fun _ _ ↦ tendsto_const_nhds)
  have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp_zero : Tendsto (fun ε : ℝ ↦ ∫ x in openTube d δ, |p (d x / ε)|) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun ε : ℝ ↦
        ε * (ε⁻¹ * ∫ x in openTube d δ, |p (d x / ε)| * (1 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      simpa using h0.mul hp_lim
    refine hmul.congr' (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    simp only [mul_one]; rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  have hdom_lim : Tendsto
      (fun ε : ℝ ↦ C₁ * (∫ x in openTube d δ, |p (d x / ε)|) +
        C₂ * ε * (volume (openTube d δ)).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero, add_zero] using
      (hp_zero.const_mul C₁).add ((h0.const_mul C₂).mul_const (volume (openTube d δ)).toReal)
  refine squeeze_zero_norm' ?_ hdom_lim
  filter_upwards [self_mem_nhdsWithin, hR_cont, hR_le] with ε (hε : 0 < ε) hRc hRle
  obtain ⟨hp_int_tube, hR_int⟩ := integrableOn_o_eps_and_profile hδ hcont hC2 heik hcomp
    hp_meas hp_int hε hRc hRle
  rw [Real.norm_eq_abs]
  calc |∫ x in openTube d δ, R ε x| ≤ ∫ x in openTube d δ, |R ε x| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x in openTube d δ, (C₁ * |p (d x / ε)| + C₂ * ε) :=
      setIntegral_mono_on hR_int.abs
        ((hp_int_tube.const_mul C₁).add (integrableOn_const hvol.ne))
        hUδ.measurableSet fun x hx ↦ hRle x hx
    _ = C₁ * (∫ x in openTube d δ, |p (d x / ε)|) + C₂ * ε * (volume (openTube d δ)).toReal := by
      rw [integral_add (hp_int_tube.const_mul C₁) (integrableOn_const hvol.ne),
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real]; ring

end TubularRemainderHelpers

/-! ### 1. Willmore bending force concentration limit (Section 4.2.3, Lemma 4.2) -/

section WillmoreForceLimit

/-- First-moment integration-by-parts identity for the optimal profile:
$\int_{\mathbb{R}} z\, q''(z)\, q'(z)\,dz = -\frac{1}{2} Z$. -/
theorem integral_mul_optimalProfileDeriv2_mul_optimalProfileDeriv :
    ∫ z : ℝ, z * optimalProfileDeriv2 z * optimalProfileDeriv z =
      -(1 / 2 : ℝ) * PhaseField.surfaceTensionConst := by
  rw [PhaseField.integral_mul_optimalProfileDeriv2_deriv]; ring

/-- Wang-derivative inner-product identity against $q'$:
$\int_{\mathbb{R}} (z\, q''(z) + q'(z))\, q'(z)\,dz = \frac{1}{2} Z$, and equivalently
$\int_{\mathbb{R}} 2\, w'(z)\, q'(z)\,dz = \frac{1}{2} Z$ for `PhaseField.wangProfile`. -/
theorem integral_wang_deriv_mul_optimalProfileDeriv :
    (∫ z : ℝ, (z * optimalProfileDeriv2 z + optimalProfileDeriv z) * optimalProfileDeriv z =
        (1 / 2 : ℝ) * PhaseField.surfaceTensionConst) ∧
      (∫ z : ℝ, 2 * deriv PhaseField.wangProfile z * optimalProfileDeriv z =
        (1 / 2 : ℝ) * PhaseField.surfaceTensionConst) := by
  have h1 : ∫ z : ℝ, (z * optimalProfileDeriv2 z + optimalProfileDeriv z) *
      optimalProfileDeriv z = (1 / 2 : ℝ) * PhaseField.surfaceTensionConst := by
    rw [show (fun z : ℝ ↦ (z * optimalProfileDeriv2 z + optimalProfileDeriv z) *
        optimalProfileDeriv z) = fun z ↦
        z * optimalProfileDeriv2 z * optimalProfileDeriv z + optimalProfileDeriv z ^ 2 from
      funext fun z ↦ by ring, PhaseField.integral_willmoreWeight]
    ring
  refine ⟨h1, ?_⟩
  simpa only [show ∀ z : ℝ, 2 * deriv PhaseField.wangProfile z =
      z * optimalProfileDeriv2 z + optimalProfileDeriv z from fun z ↦ by
    rw [deriv_wangProfile_eq]; ring] using h1

/-- Third-order ODE satisfied by the optimal profile:
$q'''(z) - W''(q(z)) q'(z) = 0$. -/
theorem optimalProfileDeriv_third_sub_doubleWellDeriv2_eq_zero (z : ℝ) :
    deriv optimalProfileDeriv2 z - doubleWellDeriv2 (optimalProfile z) * optimalProfileDeriv z =
      0 := by
  rw [deriv_optimalProfileDeriv2, optimalProfile_deriv_ode, sub_self]

/-- Integration-by-parts orthogonality of the linearized Allen–Cahn operator against $q'$:
for any twice-differentiable profile $u : \mathbb{R} \to \mathbb{R}$ such that $u'' q', u' q'',
u' q', u q'', u q''', W''(q) u q'$ are integrable on $\mathbb{R}$,
$\int_{\mathbb{R}} (L u)(z)\, q'(z)\,dz = 0$. -/
theorem integral_linearizedAllenCahnOp_mul_optimalProfileDeriv_eq_zero {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hu''q' : Integrable (fun z ↦ deriv (deriv u) z * optimalProfileDeriv z))
    (hu'q'' : Integrable (fun z ↦ deriv u z * optimalProfileDeriv2 z))
    (hu'q' : Integrable (fun z ↦ deriv u z * optimalProfileDeriv z))
    (huq'' : Integrable (fun z ↦ u z * optimalProfileDeriv2 z))
    (huq''' : Integrable (fun z ↦ u z * optimalProfileDeriv3 z))
    (huWq' : Integrable (fun z ↦ doubleWellDeriv2 (optimalProfile z) * u z *
      optimalProfileDeriv z)) :
    ∫ z : ℝ, linearizedAllenCahnOp u z * optimalProfileDeriv z = 0 := by
  have hibp1 : ∫ z : ℝ, deriv (deriv u) z * optimalProfileDeriv z =
      -∫ z : ℝ, deriv u z * optimalProfileDeriv2 z := by
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := optimalProfileDeriv)
      (v := deriv u) (u' := optimalProfileDeriv2) (v' := deriv (deriv u))
      (fun z _ ↦ hasDerivAt_optimalProfileDeriv z) (fun z _ ↦ (hu' z).hasDerivAt)
      (by simpa [Pi.mul_def, mul_comm] using hu''q')
      (by simpa [Pi.mul_def, mul_comm] using hu'q'')
      (by simpa [Pi.mul_def, mul_comm] using hu'q')
    simpa only [mul_comm] using h
  have hibp2 : ∫ z : ℝ, deriv u z * optimalProfileDeriv2 z =
      -∫ z : ℝ, u z * optimalProfileDeriv3 z := by
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := optimalProfileDeriv2)
      (u' := deriv u) (v' := optimalProfileDeriv3)
      (fun z _ ↦ (hu z).hasDerivAt) (fun z _ ↦ hasDerivAt_optimalProfileDeriv2 z)
      huq''' hu'q'' huq''
    linarith
  have hrew : (fun z : ℝ ↦ linearizedAllenCahnOp u z * optimalProfileDeriv z) =
      fun z ↦ -(deriv (deriv u) z * optimalProfileDeriv z) +
        doubleWellDeriv2 (optimalProfile z) * u z * optimalProfileDeriv z :=
    funext fun z ↦ by simp [linearizedAllenCahnOp_def]; ring
  rw [hrew, integral_add (f := fun z ↦ -(deriv (deriv u) z * optimalProfileDeriv z))
    (g := fun z ↦ doubleWellDeriv2 (optimalProfile z) * u z * optimalProfileDeriv z)
    hu''q'.neg huWq', integral_neg, hibp1, hibp2]
  have heq : ∫ z : ℝ, doubleWellDeriv2 (optimalProfile z) * u z * optimalProfileDeriv z =
      ∫ z : ℝ, u z * optimalProfileDeriv3 z :=
    integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [optimalProfile_deriv_ode]; ring)
  rw [heq]; ring

private lemma continuousOn_tube_curv_terms {d : E3 → ℝ} {δ₀ : ℝ}
    (hcont : Continuous d) (hC4 : ContDiffOn ℝ 4 d (openTube d δ₀)) :
    ContinuousOn (extMeanCurv d) (openTube d δ₀) ∧
      ContinuousOn (extGaussCurv d) (openTube d δ₀) ∧
      ContinuousOn (surfaceLaplacian d (extMeanCurv d)) (openTube d δ₀) := by
  have hU₀ := isOpen_openTube hcont δ₀
  have hC2 : ContDiffOn ℝ 2 d (openTube d δ₀) := hC4.of_le (by norm_num)
  have hH_c2 : ContDiffOn ℝ 2 (extMeanCurv d) (openTube d δ₀) := by
    rw [show extMeanCurv d = fun x ↦ -(euclideanHessian d x).trace from
      funext (extMeanCurv_def d)]
    have htr (i : Fin 3) : ContDiffOn ℝ 2 (fun x ↦ euclideanHessian d x i i) (openTube d δ₀) :=
      contDiffOn_euclideanHessian_apply hU₀ hC4 i i
    rw [show (fun x ↦ -(euclideanHessian d x).trace) = fun x ↦
        -(euclideanHessian d x 0 0 + euclideanHessian d x 1 1 + euclideanHessian d x 2 2) from
      funext fun x ↦ by simp [Matrix.trace, Fin.sum_univ_three, add_assoc]]
    exact (((htr 0).add (htr 1)).add (htr 2)).neg
  have hgd := contDiffOn_gradient_of_contDiffOn (n := 1) hU₀ (hC4.of_le (by norm_num))
  have hgH := contDiffOn_gradient_of_contDiffOn (n := 1) hU₀ hH_c2
  have htan : ContDiffOn ℝ 1 (tangentialGrad d (extMeanCurv d)) (openTube d δ₀) := by
    rw [show tangentialGrad d (extMeanCurv d) = fun x ↦
        gradient (extMeanCurv d) x - ⟪gradient d x, gradient (extMeanCurv d) x⟫ • gradient d x
      from funext (tangentialGrad_eq_sub d (extMeanCurv d))]
    exact hgH.sub ((hgd.inner ℝ hgH).smul hgd)
  have hdiv : ContinuousOn (surfaceLaplacian d (extMeanCurv d)) (openTube d δ₀) := by
    rw [show surfaceLaplacian d (extMeanCurv d) = fun x ↦
        ∑ i : Fin 3, fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y i) x
          (EuclideanSpace.single i 1) from
      funext fun x ↦ by rw [surfaceLaplacian_def, euclideanDiv_def]]
    have hsum : (fun x ↦ ∑ i : Fin 3, fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y i) x
        (EuclideanSpace.single i 1)) = fun x ↦
        fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y 1) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y 2) x (EuclideanSpace.single 2 1) :=
      funext fun x ↦ by simp [Fin.sum_univ_three, add_assoc]
    have hcomp (i : Fin 3) : ContinuousOn
        (fun x ↦ fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y i) x
          (EuclideanSpace.single i 1)) (openTube d δ₀) :=
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp_contDiffOn
        htan).continuousOn_fderiv_of_isOpen hU₀ le_rfl).clm_apply continuousOn_const
    rw [hsum]; exact ((hcomp 0).add (hcomp 1)).add (hcomp 2)
  exact ⟨hH_c2.continuousOn, continuousOn_extGaussCurv hcont hC2, hdiv⟩

private lemma integrableOn_curv_pairing {d : E3 → ℝ} {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (heik : IsEikonalOn d (openTube d δ₀)) (hcomp : IsCompact (levelSet d 0))
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_int : Integrable p)
    {g : E3 → ℝ} (hg_cont : ContinuousOn g (openTube d δ₀))
    {ν : ℝ → E3 → E3} (hν_cont : ∀ ε > 0, ContinuousOn (ν ε) (openTube d δ))
    (hν_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ x ∈ openTube d δ, ‖ν ε x‖ ≤ Mν)
    {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube d δ)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x ↦ p (d x / ε) * (g x * ⟪ν ε x, ξ x⟫)) (openTube d δ) := by
  obtain ⟨Mν, hMν0, hMν⟩ := hν_bdd
  have hcl_sub := closedTube_subset_openTube_of_lt (d := d) hδ₀
  have hsub₀ := (openTube_subset_closedTube d δ).trans hcl_sub
  have hcomp_cl := isCompact_closedTube_of_lt hδ₀ hcont hC2 heik hcomp
  obtain ⟨Mg, hMg⟩ := hcomp_cl.exists_bound_of_continuousOn (hg_cont.mono hcl_sub)
  obtain ⟨Mξ, hMξ⟩ := hcomp_cl.exists_bound_of_continuousOn hξ
  refine integrableOn_concentration_tube hδ hcont (hC2.mono hsub₀) (heik.mono hsub₀) hcomp
    hp_meas hp_int ((hg_cont.mono hsub₀).mul ((hν_cont ε hε).inner
      (hξ.mono (openTube_subset_closedTube d δ)))) (M := max Mg 0 * Mν * max Mξ 0)
    (fun x hx ↦ ?_) hε
  have hx_cl := openTube_subset_closedTube d δ hx
  rw [abs_mul, mul_assoc]
  exact mul_le_mul ((Real.norm_eq_abs _ ▸ hMg x hx_cl).trans (le_max_left _ _))
    ((Real.norm_eq_abs _ ▸ norm_inner_le_norm (𝕜 := ℝ) (ν ε x) (ξ x)).trans
      (mul_le_mul (hMν ε hε x hx) ((hMξ x hx_cl).trans (le_max_left _ _))
        (norm_nonneg _) hMν0)) (abs_nonneg _) (le_max_right _ _)

private lemma tendsto_concentration_curv_pairing {d : E3 → ℝ} {δ δ₀ : ℝ}
    (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (heik : IsEikonalOn d (openTube d δ₀)) (hcomp : IsCompact (levelSet d 0))
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_int : Integrable p)
    {g : E3 → ℝ} (hg_cont : ContinuousOn g (openTube d δ₀))
    {ν : ℝ → E3 → E3} (hν_cont : ∀ ε > 0, ContinuousOn (ν ε) (openTube d δ))
    (hν_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ x ∈ openTube d δ, ‖ν ε x‖ ≤ Mν)
    (hν_lim : ∀ y ∈ levelSet d 0,
      Tendsto (fun q : ℝ × E3 ↦ ν q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝 (gradient d y)))
    {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube d δ)) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ x in openTube d δ, p (d x / ε) * (g x * ⟪ν ε x, ξ x⟫))
      (𝓝[>] 0)
      (𝓝 ((∫ s : ℝ, p s) * ∫ y in levelSet d 0, g y * ⟪gradient d y, ξ y⟫ ∂μHE[2])) := by
  obtain ⟨Mν, hMν0, hMν⟩ := hν_bdd
  have hcl_sub := closedTube_subset_openTube_of_lt (d := d) hδ₀
  have hsub₀ := (openTube_subset_closedTube d δ).trans hcl_sub
  have hUδ := isOpen_openTube hcont δ; have hU₀ := isOpen_openTube hcont δ₀
  have hcomp_cl := isCompact_closedTube_of_lt hδ₀ hcont hC2 heik hcomp
  obtain ⟨Mg, hMg⟩ := hcomp_cl.exists_bound_of_continuousOn (hg_cont.mono hcl_sub)
  obtain ⟨Mξ, hMξ⟩ := hcomp_cl.exists_bound_of_continuousOn hξ
  refine tendsto_concentration_integral_tube hδ hcont (hC2.mono hsub₀) (heik.mono hsub₀) hcomp
    hp_meas hp_int (fun ε hε ↦ (hg_cont.mono hsub₀).mul
      ((hν_cont ε hε).inner (hξ.mono (openTube_subset_closedTube d δ))))
    ⟨max Mg 0 * Mν * max Mξ 0, by positivity, fun ε hε x hx ↦ ?_⟩ fun y hy ↦ ?_
  · have hx_cl := openTube_subset_closedTube d δ hx
    rw [abs_mul, mul_assoc]
    exact mul_le_mul ((Real.norm_eq_abs _ ▸ hMg x hx_cl).trans (le_max_left _ _))
      ((Real.norm_eq_abs _ ▸ norm_inner_le_norm (𝕜 := ℝ) (ν ε x) (ξ x)).trans
        (mul_le_mul (hMν ε hε x hx) ((hMξ x hx_cl).trans (le_max_left _ _))
          (norm_nonneg _) hMν0)) (abs_nonneg _) (le_max_right _ _)
  · have hy_δ : y ∈ openTube d δ := levelSet_subset_openTube (by simpa using hδ) hy
    exact ((hg_cont.continuousAt (hU₀.mem_nhds (hsub₀ hy_δ))).tendsto.comp tendsto_snd).mul
      ((hν_lim y hy).inner
        (((hξ.mono (openTube_subset_closedTube d δ)).continuousAt
          (hUδ.mem_nhds hy_δ)).tendsto.comp tendsto_snd))

private lemma integrableOn_and_tendsto_curv_diff_cancel {d : E3 → ℝ} {δ δ₀ c : ℝ}
    (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (heik : IsEikonalOn d (openTube d δ₀)) (hcomp : IsCompact (levelSet d 0))
    {g : E3 → ℝ} (hg_cont : ContinuousOn g (openTube d δ₀))
    {ν : ℝ → E3 → E3} (hν_cont : ∀ ε > 0, ContinuousOn (ν ε) (openTube d δ))
    (hν_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ x ∈ openTube d δ, ‖ν ε x‖ ≤ Mν)
    (hν_lim : ∀ y ∈ levelSet d 0,
      Tendsto (fun q : ℝ × E3 ↦ ν q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝 (gradient d y)))
    {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube d δ)) :
    (∀ ε > 0, IntegrableOn (fun x ↦
        (c * optimalProfileDeriv (d x / ε) ^ 2 * g x +
          2 * c * (d x / ε) * optimalProfileDeriv2 (d x / ε) * optimalProfileDeriv (d x / ε) *
            g (closestPointMap d x)) * ⟪ν ε x, ξ x⟫) (openTube d δ)) ∧
      Tendsto
        (fun ε : ℝ ↦ ε⁻¹ * ∫ x in openTube d δ,
          (c * optimalProfileDeriv (d x / ε) ^ 2 * g x +
            2 * c * (d x / ε) * optimalProfileDeriv2 (d x / ε) * optimalProfileDeriv (d x / ε) *
              g (closestPointMap d x)) * ⟪ν ε x, ξ x⟫)
        (𝓝[>] 0) (𝓝 0) := by
  have hsub₀ := (openTube_subset_closedTube d δ).trans (closedTube_subset_openTube_of_lt hδ₀)
  have hUδ := isOpen_openTube hcont δ; have hU₀ := isOpen_openTube hcont δ₀
  have hS_sub : levelSet d 0 ⊆ openTube d δ := levelSet_subset_openTube (by simpa using hδ)
  let g₀ : E3 → ℝ := fun x ↦ g (closestPointMap d x)
  have hg₀_cont : ContinuousOn g₀ (openTube d δ₀) :=
    hg_cont.comp (contDiffOn_closestPointMap (n := 1) hU₀ hC2).continuousOn fun x hx ↦
      hsub₀ (hS_sub (closestPointMap_mem_levelSet_zero hcont hC2 heik hx))
  have hp1_m : Measurable (fun z : ℝ ↦ c * optimalProfileDeriv z ^ 2) :=
    (continuous_const.mul ((contDiff_optimalProfileDeriv (n := ⊤)).continuous.pow 2)).measurable
  have hp1_int : Integrable (fun z : ℝ ↦ c * optimalProfileDeriv z ^ 2) :=
    integrable_optimalProfileDeriv_sq.const_mul c
  have hp2_m : Measurable (fun z : ℝ ↦
      2 * c * z * optimalProfileDeriv2 z * optimalProfileDeriv z) :=
    (((continuous_const.mul continuous_id).mul
      (contDiff_optimalProfileDeriv2 (n := ⊤)).continuous).mul
      (contDiff_optimalProfileDeriv (n := ⊤)).continuous).measurable
  have hp2_int : Integrable (fun z : ℝ ↦
      2 * c * z * optimalProfileDeriv2 z * optimalProfileDeriv z) := by
    simpa only [mul_assoc] using integrable_mul_optimalProfileDeriv2_deriv.const_mul (2 * c)
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · exact ((integrableOn_curv_pairing hδ hδ₀ hcont hC2 heik hcomp hp1_m hp1_int hg_cont
      hν_cont hν_bdd hξ hε).add
      (integrableOn_curv_pairing hδ hδ₀ hcont hC2 heik hcomp hp2_m hp2_int hg₀_cont
        hν_cont hν_bdd hξ hε)).congr_fun
      (fun x _ ↦ by simp only [Pi.add_apply]; dsimp only [g₀]; ring) hUδ.measurableSet
  · have h1 := tendsto_concentration_curv_pairing hδ hδ₀ hcont hC2 heik hcomp hp1_m hp1_int
      hg_cont hν_cont hν_bdd hν_lim hξ
    have h2 := tendsto_concentration_curv_pairing hδ hδ₀ hcont hC2 heik hcomp hp2_m hp2_int
      hg₀_cont hν_cont hν_bdd hν_lim hξ
    have hsum : Tendsto (fun ε : ℝ ↦
        (ε⁻¹ * ∫ x in openTube d δ,
            (c * optimalProfileDeriv (d x / ε) ^ 2) * (g x * ⟪ν ε x, ξ x⟫)) +
        (ε⁻¹ * ∫ x in openTube d δ,
          (2 * c * (d x / ε) * optimalProfileDeriv2 (d x / ε) * optimalProfileDeriv (d x / ε)) *
            (g₀ x * ⟪ν ε x, ξ x⟫))) (𝓝[>] 0) (𝓝 0) := by
      have hs := h1.add h2
      have h1eq : ∫ s : ℝ, c * optimalProfileDeriv s ^ 2 = c * PhaseField.surfaceTensionConst := by
        rw [integral_const_mul, ← PhaseField.surfaceTensionConst_def]
      have h2eq : ∫ s : ℝ, 2 * c * s * optimalProfileDeriv2 s * optimalProfileDeriv s =
          -(c * PhaseField.surfaceTensionConst) := by
        rw [show (fun s : ℝ ↦ 2 * c * s * optimalProfileDeriv2 s * optimalProfileDeriv s) =
            fun s ↦ (2 * c) * (s * optimalProfileDeriv2 s * optimalProfileDeriv s) from
          funext fun s ↦ by ring, integral_const_mul,
          PhaseField.integral_mul_optimalProfileDeriv2_deriv]
        ring
      have hS_eq : ∫ y in levelSet d 0, g₀ y * ⟪gradient d y, ξ y⟫ ∂μHE[2] =
          ∫ y in levelSet d 0, g y * ⟪gradient d y, ξ y⟫ ∂μHE[2] :=
        setIntegral_congr_fun (isClosed_levelSet hcont 0).measurableSet fun y hy ↦ by
          dsimp only [g₀]; rw [closestPointMap_of_mem_levelSet_zero hy]
      rwa [h1eq, h2eq, hS_eq, show c * PhaseField.surfaceTensionConst *
          (∫ y in levelSet d 0, g y * ⟪gradient d y, ξ y⟫ ∂μHE[2]) +
        -(c * PhaseField.surfaceTensionConst) *
          (∫ y in levelSet d 0, g y * ⟪gradient d y, ξ y⟫ ∂μHE[2]) = 0 by ring] at hs
    refine hsum.congr' (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    have hi1 := integrableOn_curv_pairing hδ hδ₀ hcont hC2 heik hcomp hp1_m hp1_int hg_cont
      hν_cont hν_bdd hξ hε
    have hi2 := integrableOn_curv_pairing hδ hδ₀ hcont hC2 heik hcomp hp2_m hp2_int hg₀_cont
      hν_cont hν_bdd hξ hε
    rw [← mul_add, ← integral_add hi1 hi2]
    congr 1; refine setIntegral_congr_fun hUδ.measurableSet fun x _ ↦ ?_; dsimp only [g₀]; ring

/-- Concentration limit for the surface Laplacian of the mean curvature term:
$-\beta \varepsilon^{-1}\int_{T_\delta(S)} (q'(d/\varepsilon))^2 \Delta_{S_d}\bar H\,
\langle\nu_\varepsilon,\xi\rangle \to -\beta Z \int_S (\Delta_S H)\,\langle \nabla d,\xi\rangle\,
d\mathcal{H}^2$. -/
theorem tendsto_willmore_laplacian_term_tube {d : E3 → ℝ} {δ δ₀ β : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hcont : Continuous d) (hC4 : ContDiffOn ℝ 4 d (openTube d δ₀))
    (heik : IsEikonalOn d (openTube d δ₀)) (hcomp : IsCompact (levelSet d 0))
    {ν : ℝ → E3 → E3} (hν_cont : ∀ ε > 0, ContinuousOn (ν ε) (openTube d δ))
    (hν_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ x ∈ openTube d δ, ‖ν ε x‖ ≤ Mν)
    (hν_lim : ∀ y ∈ levelSet d 0,
      Tendsto (fun q : ℝ × E3 ↦ ν q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝 (gradient d y)))
    {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube d δ)) :
    Tendsto
      (fun ε : ℝ ↦ -β * (ε⁻¹ * ∫ x in openTube d δ,
        optimalProfileDeriv (d x / ε) ^ 2 *
          (surfaceLaplacian d (extMeanCurv d) x * ⟪ν ε x, ξ x⟫)))
      (𝓝[>] 0)
      (𝓝 (-(β * PhaseField.surfaceTensionConst) *
        ∫ y in levelSet d 0,
          surfaceLaplacian d (extMeanCurv d) y * ⟪gradient d y, ξ y⟫ ∂μHE[2])) := by
  have hp_meas : Measurable (fun z : ℝ ↦ optimalProfileDeriv z ^ 2) :=
    ((contDiff_optimalProfileDeriv (n := ⊤)).continuous.pow 2).measurable
  have hlim := tendsto_concentration_curv_pairing hδ hδ₀ hcont (hC4.of_le (by norm_num)) heik
    hcomp hp_meas integrable_optimalProfileDeriv_sq
    (continuousOn_tube_curv_terms hcont hC4).2.2 hν_cont hν_bdd hν_lim hξ
  rw [← PhaseField.surfaceTensionConst_def] at hlim
  simpa only [neg_mul, mul_assoc] using hlim.const_mul (-β)

/-- Concentration limit for the first cubic curvature combination:
$\varepsilon^{-1}\int_{T_\delta(S)} \bigl[(q'(d/\varepsilon))^2 \bar H(\bar H^2 - 2\bar K) +
2(d/\varepsilon) q''(d/\varepsilon) q'(d/\varepsilon) H_0(H_0^2 - 2K_0)\bigr]
\langle\nu_\varepsilon,\xi\rangle \to 0$. -/
theorem tendsto_willmore_cubic_curv_first_tube {d : E3 → ℝ} {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (heik : IsEikonalOn d (openTube d δ₀)) (hcomp : IsCompact (levelSet d 0))
    {ν : ℝ → E3 → E3} (hν_cont : ∀ ε > 0, ContinuousOn (ν ε) (openTube d δ))
    (hν_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ x ∈ openTube d δ, ‖ν ε x‖ ≤ Mν)
    (hν_lim : ∀ y ∈ levelSet d 0,
      Tendsto (fun q : ℝ × E3 ↦ ν q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝 (gradient d y)))
    {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube d δ)) :
    Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * ∫ x in openTube d δ,
        (optimalProfileDeriv (d x / ε) ^ 2 *
            (extMeanCurv d x * (extMeanCurv d x ^ 2 - 2 * extGaussCurv d x)) +
          2 * (d x / ε) * optimalProfileDeriv2 (d x / ε) * optimalProfileDeriv (d x / ε) *
            (extMeanCurv d (closestPointMap d x) *
              (extMeanCurv d (closestPointMap d x) ^ 2 -
                2 * extGaussCurv d (closestPointMap d x)))) *
          ⟪ν ε x, ξ x⟫)
      (𝓝[>] 0) (𝓝 0) := by
  have hg_cont : ContinuousOn (fun x ↦ extMeanCurv d x * (extMeanCurv d x ^ 2 -
      2 * extGaussCurv d x)) (openTube d δ₀) :=
    (continuousOn_extMeanCurv hcont hC2).mul (((continuousOn_extMeanCurv hcont hC2).pow 2).sub
      (continuousOn_const.mul (continuousOn_extGaussCurv hcont hC2)))
  simpa using (integrableOn_and_tendsto_curv_diff_cancel (c := 1) hδ hδ₀ hcont hC2 heik hcomp
    hg_cont hν_cont hν_bdd hν_lim hξ).2

/-- Concentration limit for the second cubic curvature combination:
$\varepsilon^{-1}\int_{T_\delta(S)} \bigl[-2(q'(d/\varepsilon))^2 (\bar H^3 - 3\bar H\bar K) -
4(d/\varepsilon) q''(d/\varepsilon) q'(d/\varepsilon) (H_0^3 - 3 H_0 K_0)\bigr]
\langle\nu_\varepsilon,\xi\rangle \to 0$. -/
theorem tendsto_willmore_cubic_curv_second_tube {d : E3 → ℝ} {δ δ₀ : ℝ}
    (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (heik : IsEikonalOn d (openTube d δ₀)) (hcomp : IsCompact (levelSet d 0))
    {ν : ℝ → E3 → E3} (hν_cont : ∀ ε > 0, ContinuousOn (ν ε) (openTube d δ))
    (hν_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ x ∈ openTube d δ, ‖ν ε x‖ ≤ Mν)
    (hν_lim : ∀ y ∈ levelSet d 0,
      Tendsto (fun q : ℝ × E3 ↦ ν q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝 (gradient d y)))
    {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube d δ)) :
    Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * ∫ x in openTube d δ,
        (-2 * optimalProfileDeriv (d x / ε) ^ 2 *
            (extMeanCurv d x ^ 3 - 3 * extMeanCurv d x * extGaussCurv d x) -
          4 * (d x / ε) * optimalProfileDeriv2 (d x / ε) * optimalProfileDeriv (d x / ε) *
            (extMeanCurv d (closestPointMap d x) ^ 3 -
              3 * extMeanCurv d (closestPointMap d x) *
                extGaussCurv d (closestPointMap d x))) *
          ⟪ν ε x, ξ x⟫)
      (𝓝[>] 0) (𝓝 0) := by
  have hg_cont : ContinuousOn (fun x ↦ extMeanCurv d x ^ 3 - 3 * extMeanCurv d x *
      extGaussCurv d x) (openTube d δ₀) :=
    ((continuousOn_extMeanCurv hcont hC2).pow 3).sub
      ((continuousOn_const.mul (continuousOn_extMeanCurv hcont hC2)).mul
        (continuousOn_extGaussCurv hcont hC2))
  refine (integrableOn_and_tendsto_curv_diff_cancel (c := -2) hδ hδ₀ hcont hC2 heik hcomp
    hg_cont hν_cont hν_bdd hν_lim hξ).2.congr'
    (eventually_of_mem self_mem_nhdsWithin fun ε _ ↦ ?_)
  congr 1
  exact setIntegral_congr_fun (isOpen_openTube hcont δ).measurableSet fun x _ ↦ by ring

/-- Auxiliary third-order profile cancellation limit: for any smooth profile $q_{aux}$ whose
fast linearized Allen–Cahn operator $-L_{z}(q_{aux})$ integrates to $0$ against $q'$,
$\varepsilon^{-1}\int_{T_\delta(S)} (-L_z q_{aux})(P_d(x), d(x)/\varepsilon)\,
q'(d(x)/\varepsilon)\, \langle \nu_\varepsilon, \xi \rangle \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_willmore_aux_profile_tube {d : E3 → ℝ} {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (heik : IsEikonalOn d (openTube d δ₀)) (hcomp : IsCompact (levelSet d 0))
    {q_aux : E3 × ℝ → ℝ}
    (hq_cont : ContinuousOn (fun p : E3 × ℝ ↦
      -(linearizedAllenCahnOp (fun s ↦ q_aux (p.1, s)) p.2) * optimalProfileDeriv p.2)
      (openTube d δ₀ ×ˢ univ))
    {p_dom : ℝ → ℝ} (hp_meas : Measurable p_dom) (hp_int : Integrable p_dom)
    (hq_le : ∀ y ∈ levelSet d 0, ∀ z : ℝ,
      |-(linearizedAllenCahnOp (fun s ↦ q_aux (y, s)) z) * optimalProfileDeriv z| ≤ p_dom z)
    (hq_int_eq_zero : ∀ y ∈ levelSet d 0,
      (∀ z : ℝ, DifferentiableAt ℝ (fun s ↦ q_aux (y, s)) z) ∧
        (∀ z : ℝ, DifferentiableAt ℝ (deriv (fun s ↦ q_aux (y, s))) z) ∧
        Integrable (fun z ↦ deriv (deriv (fun s ↦ q_aux (y, s))) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_aux (y, s)) z * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_aux (y, s)) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ q_aux (y, z) * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ q_aux (y, z) * optimalProfileDeriv3 z) ∧
        Integrable (fun z ↦ doubleWellDeriv2 (optimalProfile z) * q_aux (y, z) *
          optimalProfileDeriv z))
    {ν : ℝ → E3 → E3} (hν_cont : ∀ ε > 0, ContinuousOn (ν ε) (openTube d δ))
    (hν_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ x ∈ openTube d δ, ‖ν ε x‖ ≤ Mν)
    (hν_lim : ∀ y ∈ levelSet d 0,
      Tendsto (fun q : ℝ × E3 ↦ ν q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝 (gradient d y)))
    {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube d δ)) :
    Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * ∫ x in openTube d δ,
        -(linearizedAllenCahnOp (fun s ↦ q_aux (closestPointMap d x, s)) (d x / ε)) *
          optimalProfileDeriv (d x / ε) * ⟪ν ε x, ξ x⟫)
      (𝓝[>] 0) (𝓝 0) := by
  have hUδ := isOpen_openTube hcont δ
  have hS_sub : levelSet d 0 ⊆ openTube d δ := levelSet_subset_openTube (by simpa using hδ)
  obtain ⟨Mξ, hMξ⟩ := (isCompact_closedTube_of_lt hδ₀ hcont hC2 heik hcomp)
    |>.exists_bound_of_continuousOn hξ
  obtain ⟨Mν, hMν0, hMν⟩ := hν_bdd
  let K : E3 × ℝ → ℝ := fun q ↦
    -(linearizedAllenCahnOp (fun s ↦ q_aux (q.1, s)) q.2) * optimalProfileDeriv q.2
  let f_ε : ℝ → E3 → ℝ := fun ε x ↦ ⟪ν ε x, ξ x⟫
  let f : E3 → ℝ := fun y ↦ ⟪gradient d y, ξ y⟫
  have hlim := tendsto_interfacial_kernel_tube (V := ℝ) hδ hδ₀ hcont hC2 heik hcomp
    (K := K) hq_cont hp_meas hp_int
    (fun y hy z ↦ by simpa [K, Real.norm_eq_abs] using hq_le y hy z)
    (f_ε := f_ε) (f := f)
    (fun ε hε ↦ (hν_cont ε hε).inner (hξ.mono (openTube_subset_closedTube d δ)))
    ⟨Mν * max Mξ 0, by positivity, fun ε hε x hx ↦ by
      have hx_cl := openTube_subset_closedTube d δ hx
      simpa only [f_ε, Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) (ν ε x) (ξ x)).trans
        (mul_le_mul (hMν ε hε x hx) ((hMξ x hx_cl).trans (le_max_left _ _))
          (norm_nonneg _) hMν0)⟩
    fun y hy ↦ (hν_lim y hy).inner
      (((hξ.mono (openTube_subset_closedTube d δ)).continuousAt
        (hUδ.mem_nhds (hS_sub hy))).tendsto.comp tendsto_snd)
  have hzero : ∫ y in levelSet d 0, ⟪∫ z : ℝ, K (y, z), f y⟫ ∂μHE[2] = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    obtain ⟨hd1, hd2, hi1, hi2, hi3, hi4, hi5, hi6⟩ := hq_int_eq_zero y hy
    have hfib : ∫ z : ℝ, K (y, z) = 0 := by
      dsimp only [K]; simp_rw [neg_mul]
      rw [integral_neg, integral_linearizedAllenCahnOp_mul_optimalProfileDeriv_eq_zero
        (fun z ↦ hd1 z) (fun z ↦ hd2 z) hi1 hi2 hi3 hi4 hi5 hi6, neg_zero]
    rw [hfib, inner_zero_left]
  rw [hzero] at hlim
  refine hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun ε _ ↦ ?_)
  congr 1; refine setIntegral_congr_fun hUδ.measurableSet fun x _ ↦ ?_
  dsimp only [K, f_ε]; rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Wang's chemical-potential term concentration limit:
$\beta \varepsilon^{-1}\int_{T_\delta(S)} 2 \bar H(x)\, \hat\mu_1'(P_d(x), d(x)/\varepsilon)\,
q'(d(x)/\varepsilon)\, \langle \nu_\varepsilon, \xi \rangle \to
-\frac{\beta Z}{2} \int_S H(H^2 - 4K) \langle \nabla d, \xi \rangle\, d\mathcal{H}^2$,
where $\hat\mu_1(y, z) = -(H(y)^2 - 4K(y))\, w(z)$. -/
theorem tendsto_willmore_wang_term_tube {d : E3 → ℝ} {δ δ₀ β : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (heik : IsEikonalOn d (openTube d δ₀)) (hcomp : IsCompact (levelSet d 0))
    {ν : ℝ → E3 → E3} (hν_cont : ∀ ε > 0, ContinuousOn (ν ε) (openTube d δ))
    (hν_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ x ∈ openTube d δ, ‖ν ε x‖ ≤ Mν)
    (hν_lim : ∀ y ∈ levelSet d 0,
      Tendsto (fun q : ℝ × E3 ↦ ν q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝 (gradient d y)))
    {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube d δ)) :
    Tendsto
      (fun ε : ℝ ↦ β * (ε⁻¹ * ∫ x in openTube d δ,
        2 * extMeanCurv d x *
          deriv (fun s : ℝ ↦
            -(extMeanCurv d (closestPointMap d x) ^ 2 -
              4 * extGaussCurv d (closestPointMap d x)) * PhaseField.wangProfile s)
            (d x / ε) *
          optimalProfileDeriv (d x / ε) * ⟪ν ε x, ξ x⟫))
      (𝓝[>] 0)
      (𝓝 (-(β * PhaseField.surfaceTensionConst / 2) *
        ∫ y in levelSet d 0,
          extMeanCurv d y * (extMeanCurv d y ^ 2 - 4 * extGaussCurv d y) *
            ⟪gradient d y, ξ y⟫ ∂μHE[2])) := by
  have hsub₀ := (openTube_subset_closedTube d δ).trans (closedTube_subset_openTube_of_lt hδ₀)
  have hU₀ := isOpen_openTube hcont δ₀
  have hS_sub : levelSet d 0 ⊆ openTube d δ := levelSet_subset_openTube (by simpa using hδ)
  let g : E3 → ℝ := fun x ↦
    extMeanCurv d x * (extMeanCurv d (closestPointMap d x) ^ 2 -
      4 * extGaussCurv d (closestPointMap d x))
  have hg_cont : ContinuousOn g (openTube d δ₀) := by
    have hP_c := (contDiffOn_closestPointMap (n := 1) hU₀ hC2).continuousOn
    exact (continuousOn_extMeanCurv hcont hC2).mul
      ((((continuousOn_extMeanCurv hcont hC2).comp hP_c fun x hx ↦
          hsub₀ (hS_sub (closestPointMap_mem_levelSet_zero hcont hC2 heik hx))).pow 2).sub
        (continuousOn_const.mul ((continuousOn_extGaussCurv hcont hC2).comp hP_c fun x hx ↦
          hsub₀ (hS_sub (closestPointMap_mem_levelSet_zero hcont hC2 heik hx)))))
  let p : ℝ → ℝ := fun z ↦ -2 * deriv PhaseField.wangProfile z * optimalProfileDeriv z
  have hp_eq : p = fun z ↦ -(z * optimalProfileDeriv2 z * optimalProfileDeriv z +
      optimalProfileDeriv z ^ 2) := funext fun z ↦ by
    dsimp only [p]; rw [deriv_wangProfile_eq]; ring
  have hp_meas : Measurable p := by
    rw [hp_eq]
    exact (((continuous_id.mul (contDiff_optimalProfileDeriv2 (n := ⊤)).continuous).mul
      (contDiff_optimalProfileDeriv (n := ⊤)).continuous).add
      ((contDiff_optimalProfileDeriv (n := ⊤)).continuous.pow 2)).neg.measurable
  have hp_int : Integrable p := by rw [hp_eq]; exact integrable_willmoreWeight.neg
  have hp_val : ∫ s : ℝ, p s = -(PhaseField.surfaceTensionConst / 2) := by
    rw [hp_eq, integral_neg, PhaseField.integral_willmoreWeight]
  have hlim := tendsto_concentration_curv_pairing hδ hδ₀ hcont hC2 heik hcomp hp_meas hp_int
    hg_cont hν_cont hν_bdd hν_lim hξ
  have hS_eq : ∫ y in levelSet d 0, g y * ⟪gradient d y, ξ y⟫ ∂μHE[2] =
      ∫ y in levelSet d 0,
        extMeanCurv d y * (extMeanCurv d y ^ 2 - 4 * extGaussCurv d y) *
          ⟪gradient d y, ξ y⟫ ∂μHE[2] :=
    setIntegral_congr_fun (isClosed_levelSet hcont 0).measurableSet fun y hy ↦ by
      dsimp only [g]; rw [closestPointMap_of_mem_levelSet_zero hy]
  rw [hp_val, hS_eq] at hlim
  have hderiv_const (c z : ℝ) : deriv (fun s : ℝ ↦ c * PhaseField.wangProfile s) z =
      c * deriv PhaseField.wangProfile z :=
    ((((PhaseField.contDiff_wangProfile (n := 2)).differentiable (by norm_num) z).hasDerivAt)
      |>.const_mul c).deriv
  refine (hlim.const_mul β).congr' (eventually_of_mem self_mem_nhdsWithin fun ε _ ↦ ?_) |>.trans
    ?_
  · congr 2; refine setIntegral_congr_fun (isOpen_openTube hcont δ).measurableSet fun x _ ↦ ?_
    dsimp only [p, g]; rw [hderiv_const]; ring
  · rw [show β * (-(PhaseField.surfaceTensionConst / 2) *
        ∫ y in levelSet d 0,
          extMeanCurv d y * (extMeanCurv d y ^ 2 - 4 * extGaussCurv d y) *
            ⟪gradient d y, ξ y⟫ ∂μHE[2]) =
      -(β * PhaseField.surfaceTensionConst / 2) *
        ∫ y in levelSet d 0,
          extMeanCurv d y * (extMeanCurv d y ^ 2 - 4 * extGaussCurv d y) *
            ⟪gradient d y, ξ y⟫ ∂μHE[2] by ring]

/-- Order-$\varepsilon^0$ evaluation of the diffuse Willmore $L^2$-gradient in interfacial
coordinates using `willmoreCoeffZero_of_optimal`:
$\beta^{-1}\nabla^{L^2}\mathcal{W}_\varepsilon(\varphi_\varepsilon)(x) =
-\Delta_{S_d}\bar H + 2 \bar H \hat\mu_1'(P_d, z) - (L_z \hat q)(P_d, z)$ plus cubic curvature
and higher-order remainder terms. -/
theorem l2GradWillmore_optimalProfile_eq {φ₂ φ₃ q : ℝ → ℝ} (H lap0 z : ℝ)
    (hφ₂ : ContDiff ℝ 3 φ₂) (hq : ContDiff ℝ 2 q) :
    willmoreCoeffZero PhaseField.optimalProfile (fun _ ↦ 0) φ₂ φ₃
        (fun _ ↦ 0) (fun s ↦ PhaseField.optimalProfileDeriv s * H)
        (PhaseField.linearizedAllenCahnOp φ₂) (fun s ↦ deriv φ₂ s * H - q s) H lap0 z =
      -lap0 + 2 * H * deriv (PhaseField.linearizedAllenCahnOp φ₂) z -
        PhaseField.linearizedAllenCahnOp q z :=
  willmoreCoeffZero_of_optimal H lap0 hφ₂ hq z

/-- Explicit surface-integral representation of the sharp Willmore bending force tested against
$\xi$ on $\{d = 0\}$. -/
theorem integral_inner_sharpWillmoreForce_eq (C : ℝ) (d : E3 → ℝ) (ξ : E3 → E3) :
    ∫ y in levelSet d 0, ⟪sharpWillmoreForce C d y, ξ y⟫ ∂μHE[2] =
      -C * ∫ y in levelSet d 0,
        (2 * surfaceLaplacian d (extMeanCurv d) y +
          extMeanCurv d y * (extMeanCurv d y ^ 2 - 4 * extGaussCurv d y)) *
          ⟪gradient d y, ξ y⟫ ∂μHE[2] := by
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [sharpWillmoreForce_def, real_inner_smul_left]; ring

private lemma integrableOn_levelSet_zero_of_continuousOn {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) (hcomp : IsCompact (levelSet d 0))
    {f : E3 → ℝ} (hf : ContinuousOn f (levelSet d 0)) :
    IntegrableOn f (levelSet d 0) μHE[2] := by
  have hfin := levelSet_zero_hausdorffMeasure_lt_top hδ hcont hC2 heik hcomp
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hf
  exact (integrableOn_const (C := M) hfin.ne).mono'
    (hf.aestronglyMeasurable (isClosed_levelSet hcont 0).measurableSet)
    ((ae_restrict_mem (isClosed_levelSet hcont 0).measurableSet).mono fun y hy ↦
      by simpa using hM y hy)

/-- **Willmore bending force concentration limit** (Lemma 4.2): when the diffuse Willmore pairing
$\nabla^{L^2}\mathcal{W}_\varepsilon(\varphi_\varepsilon)\langle\nabla\varphi_\varepsilon,
\xi\rangle$ decomposes on `openTube d δ` into the five order-$\varepsilon^{-1}$ inner-expansion
contributions (surface Laplacian of mean curvature, Wang's chemical potential $\hat\mu_1$, two
cancelling cubic curvature combinations, and auxiliary profile $-L_z q_{\mathrm{aux}}$) plus an
$O(\varepsilon)$ tubular remainder `rem`, its integral over `openTube d δ` converges as
$\varepsilon \to 0^+$ to
$\int_{\{d=0\}} \langle \mathrm{sharpWillmoreForce}(\beta Z / 2, d), \xi \rangle\,
d\mathcal{H}^2$. -/
theorem tendsto_willmore_force_tube {d : E3 → ℝ} {δ δ₀ β : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hcont : Continuous d) (hC4 : ContDiffOn ℝ 4 d (openTube d δ₀))
    (heik : IsEikonalOn d (openTube d δ₀)) (hcomp : IsCompact (levelSet d 0))
    {φ : ℝ → E3 → ℝ} {q_aux : E3 × ℝ → ℝ}
    (hq_cont : ContinuousOn (fun p : E3 × ℝ ↦
      -(linearizedAllenCahnOp (fun s ↦ q_aux (p.1, s)) p.2) * optimalProfileDeriv p.2)
      (openTube d δ₀ ×ˢ univ))
    {p_dom : ℝ → ℝ} (hp_dom_meas : Measurable p_dom) (hp_dom_int : Integrable p_dom)
    (hq_le : ∀ y ∈ levelSet d 0, ∀ z : ℝ,
      |-(linearizedAllenCahnOp (fun s ↦ q_aux (y, s)) z) * optimalProfileDeriv z| ≤ p_dom z)
    (hq_int_eq_zero : ∀ y ∈ levelSet d 0,
      (∀ z : ℝ, DifferentiableAt ℝ (fun s ↦ q_aux (y, s)) z) ∧
        (∀ z : ℝ, DifferentiableAt ℝ (deriv (fun s ↦ q_aux (y, s))) z) ∧
        Integrable (fun z ↦ deriv (deriv (fun s ↦ q_aux (y, s))) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_aux (y, s)) z * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_aux (y, s)) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ q_aux (y, z) * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ q_aux (y, z) * optimalProfileDeriv3 z) ∧
        Integrable (fun z ↦ doubleWellDeriv2 (optimalProfile z) * q_aux (y, z) *
          optimalProfileDeriv z))
    {ν : ℝ → E3 → E3} (hν_cont : ∀ ε > 0, ContinuousOn (ν ε) (openTube d δ))
    (hν_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ x ∈ openTube d δ, ‖ν ε x‖ ≤ Mν)
    (hν_lim : ∀ y ∈ levelSet d 0,
      Tendsto (fun q : ℝ × E3 ↦ ν q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝 (gradient d y)))
    {rem : ℝ → E3 → ℝ} {p_rem : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hp_rem_meas : Measurable p_rem) (hp_rem_int : Integrable p_rem)
    (hrem_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (rem ε) (openTube d δ))
    (hrem_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ x ∈ openTube d δ, |rem ε x| ≤ C₁ * |p_rem (d x / ε)| + C₂ * ε)
    {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube d δ))
    (hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ openTube d δ,
      l2GradWillmore β ε (φ ε) x * ⟪gradient (φ ε) x, ξ x⟫ =
        β * ε⁻¹ *
          ((-optimalProfileDeriv (d x / ε) ^ 2 * surfaceLaplacian d (extMeanCurv d) x +
            2 * extMeanCurv d x *
              deriv (fun s : ℝ ↦
                -(extMeanCurv d (closestPointMap d x) ^ 2 -
                  4 * extGaussCurv d (closestPointMap d x)) * PhaseField.wangProfile s)
                (d x / ε) * optimalProfileDeriv (d x / ε) +
            (optimalProfileDeriv (d x / ε) ^ 2 *
                (extMeanCurv d x * (extMeanCurv d x ^ 2 - 2 * extGaussCurv d x)) +
              2 * (d x / ε) * optimalProfileDeriv2 (d x / ε) * optimalProfileDeriv (d x / ε) *
                (extMeanCurv d (closestPointMap d x) *
                  (extMeanCurv d (closestPointMap d x) ^ 2 -
                    2 * extGaussCurv d (closestPointMap d x)))) +
            (-2 * optimalProfileDeriv (d x / ε) ^ 2 *
                (extMeanCurv d x ^ 3 - 3 * extMeanCurv d x * extGaussCurv d x) -
              4 * (d x / ε) * optimalProfileDeriv2 (d x / ε) * optimalProfileDeriv (d x / ε) *
                (extMeanCurv d (closestPointMap d x) ^ 3 -
                  3 * extMeanCurv d (closestPointMap d x) *
                    extGaussCurv d (closestPointMap d x))) -
            linearizedAllenCahnOp (fun s ↦ q_aux (closestPointMap d x, s)) (d x / ε) *
              optimalProfileDeriv (d x / ε)) * ⟪ν ε x, ξ x⟫) +
          rem ε x) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x in openTube d δ, l2GradWillmore β ε (φ ε) x * ⟪gradient (φ ε) x, ξ x⟫)
      (𝓝[>] 0)
      (𝓝 (∫ y in levelSet d 0,
        ⟪sharpWillmoreForce (β * PhaseField.surfaceTensionConst / 2) d y, ξ y⟫ ∂μHE[2])) := by
  have hC2 : ContDiffOn ℝ 2 d (openTube d δ₀) := hC4.of_le (by norm_num)
  have hsub₀ := (openTube_subset_closedTube d δ).trans (closedTube_subset_openTube_of_lt hδ₀)
  have hC2δ := hC2.mono hsub₀; have heikδ := heik.mono hsub₀
  have hUδ := isOpen_openTube hcont δ; have hU₀ := isOpen_openTube hcont δ₀
  have hS_sub : levelSet d 0 ⊆ openTube d δ := levelSet_subset_openTube (by simpa using hδ)
  have hcurv_c := continuousOn_tube_curv_terms hcont hC4
  have hlim1 := tendsto_willmore_laplacian_term_tube (β := β) hδ hδ₀ hcont hC4 heik hcomp
    hν_cont hν_bdd hν_lim hξ
  have hlim2 := tendsto_willmore_wang_term_tube (β := β) hδ hδ₀ hcont hC2 heik hcomp
    hν_cont hν_bdd hν_lim hξ
  have hlim3 := (tendsto_willmore_cubic_curv_first_tube hδ hδ₀ hcont hC2 heik hcomp
    hν_cont hν_bdd hν_lim hξ).const_mul β
  have hlim4 := (tendsto_willmore_cubic_curv_second_tube hδ hδ₀ hcont hC2 heik hcomp
    hν_cont hν_bdd hν_lim hξ).const_mul β
  have hlim5 := (tendsto_willmore_aux_profile_tube hδ hδ₀ hcont hC2 heik hcomp
    hq_cont hp_dom_meas hp_dom_int hq_le hq_int_eq_zero hν_cont hν_bdd hν_lim hξ).const_mul β
  have hlim_rem := tendsto_tube_o_eps_and_profile hδ hcont hC2δ heikδ hcomp
    hp_rem_meas hp_rem_int hrem_cont hrem_le
  have hgd_c : ContinuousOn (gradient d) (levelSet d 0) :=
    ((contDiffOn_gradient_of_contDiffOn (n := 1) hUδ hC2δ).continuousOn).mono hS_sub
  have hξ_S : ContinuousOn ξ (levelSet d 0) :=
    hξ.mono (hS_sub.trans (openTube_subset_closedTube d δ))
  have hf1_int : IntegrableOn
      (fun y ↦ surfaceLaplacian d (extMeanCurv d) y * ⟪gradient d y, ξ y⟫)
      (levelSet d 0) μHE[2] :=
    integrableOn_levelSet_zero_of_continuousOn hδ hcont hC2δ heikδ hcomp
      ((hcurv_c.2.2.mono (hS_sub.trans hsub₀)).mul (hgd_c.inner hξ_S))
  have hf2_int : IntegrableOn
      (fun y ↦ extMeanCurv d y * (extMeanCurv d y ^ 2 - 4 * extGaussCurv d y) *
        ⟪gradient d y, ξ y⟫) (levelSet d 0) μHE[2] :=
    integrableOn_levelSet_zero_of_continuousOn hδ hcont hC2δ heikδ hcomp
      (((hcurv_c.1.mono (hS_sub.trans hsub₀)).mul
        (((hcurv_c.1.mono (hS_sub.trans hsub₀)).pow 2).sub
          (continuousOn_const.mul (hcurv_c.2.1.mono (hS_sub.trans hsub₀))))).mul
        (hgd_c.inner hξ_S))
  have hsum_lim := ((((hlim1.add hlim2).add hlim3).add hlim4).add hlim5).add hlim_rem
  have htarget_eq :
      (-(β * PhaseField.surfaceTensionConst) *
          ∫ y in levelSet d 0,
            surfaceLaplacian d (extMeanCurv d) y * ⟪gradient d y, ξ y⟫ ∂μHE[2] +
        -(β * PhaseField.surfaceTensionConst / 2) *
          ∫ y in levelSet d 0,
            extMeanCurv d y * (extMeanCurv d y ^ 2 - 4 * extGaussCurv d y) *
              ⟪gradient d y, ξ y⟫ ∂μHE[2] +
        β * 0 + β * 0 + β * 0 + 0) =
      ∫ y in levelSet d 0,
        ⟪sharpWillmoreForce (β * PhaseField.surfaceTensionConst / 2) d y, ξ y⟫ ∂μHE[2] := by
    rw [integral_inner_sharpWillmoreForce_eq]
    have hcomb : ∫ y in levelSet d 0,
          (2 * surfaceLaplacian d (extMeanCurv d) y +
            extMeanCurv d y * (extMeanCurv d y ^ 2 - 4 * extGaussCurv d y)) *
            ⟪gradient d y, ξ y⟫ ∂μHE[2] =
        2 * (∫ y in levelSet d 0,
          surfaceLaplacian d (extMeanCurv d) y * ⟪gradient d y, ξ y⟫ ∂μHE[2]) +
        ∫ y in levelSet d 0,
          extMeanCurv d y * (extMeanCurv d y ^ 2 - 4 * extGaussCurv d y) *
            ⟪gradient d y, ξ y⟫ ∂μHE[2] := by
      rw [← integral_const_mul, ← integral_add (hf1_int.const_mul 2) hf2_int]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
    rw [hcomb]; ring
  rw [htarget_eq] at hsum_lim
  obtain ⟨Mξ, hMξ⟩ := (isCompact_closedTube_of_lt hδ₀ hcont hC2 heik hcomp)
    |>.exists_bound_of_continuousOn hξ
  obtain ⟨Mν, hMν0, hMν⟩ := hν_bdd
  have hp_sq_m : Measurable (fun z : ℝ ↦ optimalProfileDeriv z ^ 2) :=
    ((contDiff_optimalProfileDeriv (n := ⊤)).continuous.pow 2).measurable
  have hp_w_eq : (fun z : ℝ ↦ -2 * deriv PhaseField.wangProfile z * optimalProfileDeriv z) =
      fun z ↦ -(z * optimalProfileDeriv2 z * optimalProfileDeriv z +
        optimalProfileDeriv z ^ 2) := funext fun z ↦ by rw [deriv_wangProfile_eq]; ring
  have hp_w_m : Measurable (fun z : ℝ ↦
      -2 * deriv PhaseField.wangProfile z * optimalProfileDeriv z) := by
    rw [hp_w_eq]
    exact (((continuous_id.mul (contDiff_optimalProfileDeriv2 (n := ⊤)).continuous).mul
      (contDiff_optimalProfileDeriv (n := ⊤)).continuous).add
      ((contDiff_optimalProfileDeriv (n := ⊤)).continuous.pow 2)).neg.measurable
  have hp_w_int : Integrable (fun z : ℝ ↦
      -2 * deriv PhaseField.wangProfile z * optimalProfileDeriv z) := by
    rw [hp_w_eq]; exact integrable_willmoreWeight.neg
  have hg_w_c : ContinuousOn (fun x ↦ extMeanCurv d x *
      (extMeanCurv d (closestPointMap d x) ^ 2 - 4 * extGaussCurv d (closestPointMap d x)))
      (openTube d δ₀) := by
    have hP_c := (contDiffOn_closestPointMap (n := 1) hU₀ hC2).continuousOn
    exact hcurv_c.1.mul ((((hcurv_c.1.comp hP_c fun x hx ↦
        hsub₀ (hS_sub (closestPointMap_mem_levelSet_zero hcont hC2 heik hx))).pow 2).sub
      (continuousOn_const.mul (hcurv_c.2.1.comp hP_c fun x hx ↦
        hsub₀ (hS_sub (closestPointMap_mem_levelSet_zero hcont hC2 heik hx))))))
  have hg_c1 : ContinuousOn (fun x ↦ extMeanCurv d x *
      (extMeanCurv d x ^ 2 - 2 * extGaussCurv d x)) (openTube d δ₀) :=
    hcurv_c.1.mul ((hcurv_c.1.pow 2).sub (continuousOn_const.mul hcurv_c.2.1))
  have hg_c2 : ContinuousOn (fun x ↦ extMeanCurv d x ^ 3 -
      3 * extMeanCurv d x * extGaussCurv d x) (openTube d δ₀) :=
    (hcurv_c.1.pow 3).sub ((continuousOn_const.mul hcurv_c.1).mul hcurv_c.2.1)
  have hderiv_w (c z : ℝ) : deriv (fun s : ℝ ↦ c * PhaseField.wangProfile s) z =
      c * deriv PhaseField.wangProfile z :=
    ((((PhaseField.contDiff_wangProfile (n := 2)).differentiable (by norm_num) z).hasDerivAt)
      |>.const_mul c).deriv
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hrem_cont, hrem_le, hdecomp] with ε (hε : 0 < ε)
    hrc hrle hdec
  let i1 : E3 → ℝ := fun x ↦ optimalProfileDeriv (d x / ε) ^ 2 *
    (surfaceLaplacian d (extMeanCurv d) x * ⟪ν ε x, ξ x⟫)
  let i2 : E3 → ℝ := fun x ↦ 2 * extMeanCurv d x *
    deriv (fun s : ℝ ↦ -(extMeanCurv d (closestPointMap d x) ^ 2 -
      4 * extGaussCurv d (closestPointMap d x)) * PhaseField.wangProfile s) (d x / ε) *
    optimalProfileDeriv (d x / ε) * ⟪ν ε x, ξ x⟫
  let i3 : E3 → ℝ := fun x ↦ (optimalProfileDeriv (d x / ε) ^ 2 *
      (extMeanCurv d x * (extMeanCurv d x ^ 2 - 2 * extGaussCurv d x)) +
    2 * (d x / ε) * optimalProfileDeriv2 (d x / ε) * optimalProfileDeriv (d x / ε) *
      (extMeanCurv d (closestPointMap d x) * (extMeanCurv d (closestPointMap d x) ^ 2 -
        2 * extGaussCurv d (closestPointMap d x)))) * ⟪ν ε x, ξ x⟫
  let i4 : E3 → ℝ := fun x ↦ (-2 * optimalProfileDeriv (d x / ε) ^ 2 *
      (extMeanCurv d x ^ 3 - 3 * extMeanCurv d x * extGaussCurv d x) -
    4 * (d x / ε) * optimalProfileDeriv2 (d x / ε) * optimalProfileDeriv (d x / ε) *
      (extMeanCurv d (closestPointMap d x) ^ 3 - 3 * extMeanCurv d (closestPointMap d x) *
        extGaussCurv d (closestPointMap d x))) * ⟪ν ε x, ξ x⟫
  let i5 : E3 → ℝ := fun x ↦
    -(linearizedAllenCahnOp (fun s ↦ q_aux (closestPointMap d x, s)) (d x / ε)) *
      optimalProfileDeriv (d x / ε) * ⟪ν ε x, ξ x⟫
  have hi1 : IntegrableOn i1 (openTube d δ) :=
    integrableOn_curv_pairing hδ hδ₀ hcont hC2 heik hcomp hp_sq_m
      integrable_optimalProfileDeriv_sq hcurv_c.2.2 hν_cont ⟨Mν, hMν0, hMν⟩ hξ hε
  have hi2 : IntegrableOn i2 (openTube d δ) :=
    (integrableOn_curv_pairing hδ hδ₀ hcont hC2 heik hcomp hp_w_m hp_w_int hg_w_c
      hν_cont ⟨Mν, hMν0, hMν⟩ hξ hε).congr_fun
      (fun x _ ↦ by dsimp only [i2]; rw [hderiv_w]; ring) hUδ.measurableSet
  have hi3 : IntegrableOn i3 (openTube d δ) :=
    ((integrableOn_and_tendsto_curv_diff_cancel (c := 1) hδ hδ₀ hcont hC2 heik hcomp hg_c1
      hν_cont ⟨Mν, hMν0, hMν⟩ hν_lim hξ).1 ε hε).congr_fun
      (fun x _ ↦ by dsimp only [i3]; ring) hUδ.measurableSet
  have hi4 : IntegrableOn i4 (openTube d δ) :=
    ((integrableOn_and_tendsto_curv_diff_cancel (c := -2) hδ hδ₀ hcont hC2 heik hcomp hg_c2
      hν_cont ⟨Mν, hMν0, hMν⟩ hν_lim hξ).1 ε hε).congr_fun
      (fun x _ ↦ by dsimp only [i4]; ring) hUδ.measurableSet
  have hi5 : IntegrableOn i5 (openTube d δ) :=
    (integrableOn_interfacial_kernel_tube (V := ℝ) hδ hδ₀ hcont hC2 heik hcomp hq_cont
      hp_dom_meas hp_dom_int
      (fun y hy z ↦ by simpa [Real.norm_eq_abs] using hq_le y hy z)
      (fun t ht ↦ (hν_cont t ht).inner (hξ.mono (openTube_subset_closedTube d δ)))
      (M := Mν * max Mξ 0) (by positivity)
      (fun t ht x hx ↦ by
        have hx_cl := openTube_subset_closedTube d δ hx
        simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) (ν t x) (ξ x)).trans
          (mul_le_mul (hMν t ht x hx) ((hMξ x hx_cl).trans (le_max_left _ _))
            (norm_nonneg _) hMν0)) hε).congr_fun
      (fun x _ ↦ by dsimp only [i5]; rw [RCLike.inner_apply, conj_trivial, mul_comm])
      hUδ.measurableSet
  have hirem : IntegrableOn (rem ε) (openTube d δ) :=
    (integrableOn_o_eps_and_profile hδ hcont hC2δ heikδ hcomp hp_rem_meas hp_rem_int hε
      hrc hrle).2
  have hmain_int : IntegrableOn
      (fun x ↦ β * ε⁻¹ * (-i1 x + i2 x + i3 x + i4 x + i5 x)) (openTube d δ) :=
    ((((hi1.neg.add hi2).add hi3).add hi4).add hi5).const_mul (β * ε⁻¹)
  have hcongr : ∫ x in openTube d δ, l2GradWillmore β ε (φ ε) x * ⟪gradient (φ ε) x, ξ x⟫ =
      ∫ x in openTube d δ,
        (β * ε⁻¹ * (-i1 x + i2 x + i3 x + i4 x + i5 x) + rem ε x) :=
    setIntegral_congr_fun hUδ.measurableSet fun x hx ↦ by
      rw [hdec x hx]; dsimp only [i1, i2, i3, i4, i5]; ring
  rw [hcongr, integral_add hmain_int hirem, integral_const_mul,
    integral_add (f := fun x ↦ -i1 x + i2 x + i3 x + i4 x) (g := i5)
      (((hi1.neg.add hi2).add hi3).add hi4) hi5,
    integral_add (f := fun x ↦ -i1 x + i2 x + i3 x) (g := i4)
      ((hi1.neg.add hi2).add hi3) hi4,
    integral_add (f := fun x ↦ -i1 x + i2 x) (g := i3) (hi1.neg.add hi2) hi3,
    integral_add (f := fun x ↦ -i1 x) (g := i2) hi1.neg hi2,
    integral_neg]
  dsimp only [i1, i2, i3, i4, i5]; ring

end WillmoreForceLimit

/-! ### 2. Ginzburg–Landau capillary force limit and curved 3D sphere witnesses -/

section GinzburgLandauAndSphereWitnesses

/-- Explicit surface-integral representation of the sharp Young–Laplace capillary force tested
against $\xi$ on $\{d = 0\}$. -/
theorem integral_inner_sharpSurfaceTensionForce_eq (Cγ : ℝ) (d : E3 → ℝ) (ξ : E3 → E3) :
    ∫ y in levelSet d 0, ⟪sharpSurfaceTensionForce Cγ d y, ξ y⟫ ∂μHE[2] =
      Cγ * ∫ y in levelSet d 0, extMeanCurv d y * ⟪gradient d y, ξ y⟫ ∂μHE[2] := by
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [sharpSurfaceTensionForce_def, real_inner_smul_left]; ring

/-- **Ginzburg–Landau capillary force concentration limit** (Section 4.2.4): when
$\nabla^{L^2}\mathcal{G}_\varepsilon(\varphi_\varepsilon)\langle\nabla\varphi_\varepsilon,
\xi\rangle = \varepsilon^{-1}(q'(d/\varepsilon))^2 \gamma \bar H \langle\nu_\varepsilon,\xi\rangle
+ r_\varepsilon$ on `openTube d δ` with
$|r_\varepsilon(x)| \le C_1 |p_{\mathrm{rem}}(d(x)/\varepsilon)| + C_2 \varepsilon$, the tubular
integral converges as $\varepsilon \to 0^+$ to
$\int_{\{d=0\}} \langle \mathrm{sharpSurfaceTensionForce}(\gamma Z, d), \xi \rangle\,
d\mathcal{H}^2$. -/
theorem tendsto_gl_force_tube {d : E3 → ℝ} {δ δ₀ γ : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (heik : IsEikonalOn d (openTube d δ₀)) (hcomp : IsCompact (levelSet d 0))
    {φ : ℝ → E3 → ℝ}
    {ν : ℝ → E3 → E3} (hν_cont : ∀ ε > 0, ContinuousOn (ν ε) (openTube d δ))
    (hν_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ x ∈ openTube d δ, ‖ν ε x‖ ≤ Mν)
    (hν_lim : ∀ y ∈ levelSet d 0,
      Tendsto (fun q : ℝ × E3 ↦ ν q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝 (gradient d y)))
    {rem : ℝ → E3 → ℝ} {p_rem : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hp_rem_meas : Measurable p_rem) (hp_rem_int : Integrable p_rem)
    (hrem_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (rem ε) (openTube d δ))
    (hrem_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ x ∈ openTube d δ, |rem ε x| ≤ C₁ * |p_rem (d x / ε)| + C₂ * ε)
    {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube d δ))
    (hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ openTube d δ,
      l2GradGL γ ε (φ ε) x * ⟪gradient (φ ε) x, ξ x⟫ =
        ε⁻¹ * optimalProfileDeriv (d x / ε) ^ 2 * (γ * extMeanCurv d x * ⟪ν ε x, ξ x⟫) +
          rem ε x) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x in openTube d δ, l2GradGL γ ε (φ ε) x * ⟪gradient (φ ε) x, ξ x⟫)
      (𝓝[>] 0)
      (𝓝 (∫ y in levelSet d 0,
        ⟪sharpSurfaceTensionForce (γ * PhaseField.surfaceTensionConst) d y, ξ y⟫ ∂μHE[2])) := by
  have hsub₀ := (openTube_subset_closedTube d δ).trans (closedTube_subset_openTube_of_lt hδ₀)
  have hC2δ := hC2.mono hsub₀; have heikδ := heik.mono hsub₀
  have hUδ := isOpen_openTube hcont δ
  have hp_meas : Measurable (fun z : ℝ ↦ optimalProfileDeriv z ^ 2) :=
    ((contDiff_optimalProfileDeriv (n := ⊤)).continuous.pow 2).measurable
  have hg_cont : ContinuousOn (fun x ↦ γ * extMeanCurv d x) (openTube d δ₀) :=
    continuousOn_const.mul (continuousOn_extMeanCurv hcont hC2)
  have hlead := tendsto_concentration_curv_pairing hδ hδ₀ hcont hC2 heik hcomp
    hp_meas integrable_optimalProfileDeriv_sq hg_cont hν_cont hν_bdd hν_lim hξ
  rw [← PhaseField.surfaceTensionConst_def] at hlead
  have hrem_lim := tendsto_tube_o_eps_and_profile hδ hcont hC2δ heikδ hcomp
    hp_rem_meas hp_rem_int hrem_cont hrem_le
  have hsum := hlead.add hrem_lim
  have htarget :
      PhaseField.surfaceTensionConst *
          (∫ y in levelSet d 0, (γ * extMeanCurv d y) * ⟪gradient d y, ξ y⟫ ∂μHE[2]) + 0 =
        ∫ y in levelSet d 0,
          ⟪sharpSurfaceTensionForce (γ * PhaseField.surfaceTensionConst) d y, ξ y⟫ ∂μHE[2] := by
    rw [add_zero, integral_inner_sharpSurfaceTensionForce_eq, ← integral_const_mul,
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
  rw [htarget] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hrem_cont, hrem_le, hdecomp] with ε (hε : 0 < ε)
    hrc hrle hdec
  have hi_lead := integrableOn_curv_pairing hδ hδ₀ hcont hC2 heik hcomp
    hp_meas integrable_optimalProfileDeriv_sq hg_cont hν_cont hν_bdd hξ hε
  have hi_rem := (integrableOn_o_eps_and_profile hδ hcont hC2δ heikδ hcomp
    hp_rem_meas hp_rem_int hε hrc hrle).2
  have hcongr : ∫ x in openTube d δ, l2GradGL γ ε (φ ε) x * ⟪gradient (φ ε) x, ξ x⟫ =
      ∫ x in openTube d δ,
        (ε⁻¹ * (optimalProfileDeriv (d x / ε) ^ 2 * (γ * extMeanCurv d x * ⟪ν ε x, ξ x⟫)) +
          rem ε x) :=
    setIntegral_congr_fun hUδ.measurableSet fun x hx ↦ by rw [hdec x hx]; ring
  rw [hcongr, integral_add (hi_lead.const_mul ε⁻¹) hi_rem, integral_const_mul]

/-! #### Curved 3D sphere helper identities -/

private lemma sphereSignedDist_ne_zero_of_mem_openTube {R δ₀ : ℝ} (hδ₀ : δ₀ < R)
    {x : E3} (hx : x ∈ openTube (sphereSignedDist (d := 3) R) δ₀) : x ≠ 0 := by
  intro h0; subst h0
  have h := mem_openTube_iff.mp hx
  simp only [sphereSignedDist_apply, norm_zero, zero_sub, abs_neg] at h
  linarith [le_abs_self R]

private lemma contDiffOn_sphereSignedDist_openTube {R δ₀ : ℝ} (hδ₀ : δ₀ < R) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (sphereSignedDist (d := 3) R)
      (openTube (sphereSignedDist (d := 3) R) δ₀) := fun _ hx ↦
  ((contDiffAt_norm ℝ (sphereSignedDist_ne_zero_of_mem_openTube hδ₀ hx)).sub
    contDiffAt_const).contDiffWithinAt

private lemma hasGradientAt_comp_hasDerivAt_local {g : ℝ → ℝ} {f : E3 → ℝ} {g' : ℝ} {f' x : E3}
    (hg : HasDerivAt g g' (f x)) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ g (f y)) (g' • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  refine (hg.hasFDerivAt.comp x hf).congr_fderiv ?_
  ext v; simp [map_smul, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]

private lemma euclideanDiv_congr_nhds_local {F G : E3 → E3} {x : E3} (h : F =ᶠ[𝓝 x] G) :
    euclideanDiv F x = euclideanDiv G x := by
  rw [euclideanDiv_def, euclideanDiv_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hi : (fun y ↦ F y i) =ᶠ[𝓝 x] fun y ↦ G y i :=
      h.mono fun y hy ↦ congrArg (fun v ↦ v i) hy
    rw [hi.fderiv_eq]

private lemma euclideanLaplacian_congr_nhds_local {f g : E3 → ℝ} {x : E3} (h : f =ᶠ[𝓝 x] g) :
    euclideanLaplacian f x = euclideanLaplacian g x := by
  rw [euclideanLaplacian_def, euclideanLaplacian_def]
  refine euclideanDiv_congr_nhds_local ?_
  obtain ⟨V, hVs, hVo, hxV⟩ := eventually_nhds_iff.mp h
  exact eventually_of_mem (hVo.mem_nhds hxV) fun y hy ↦
    Filter.EventuallyEq.gradient_eq (Filter.eventually_of_mem (hVo.mem_nhds hy) hVs)

private lemma gradient_optimalProfile_sphereSignedDist (R ε : ℝ) {x : E3} (hx : x ≠ 0) :
    gradient (fun w : E3 ↦ optimalProfile (sphereSignedDist (d := 3) R w / ε)) x =
      (ε⁻¹ * optimalProfileDeriv (sphereSignedDist (d := 3) R x / ε)) •
        gradient (sphereSignedDist (d := 3) R) x := by
  have hd : HasGradientAt (sphereSignedDist (d := 3) R)
      (gradient (sphereSignedDist (d := 3) R) x) x := by
    rw [gradient_sphereSignedDist R hx]; exact hasGradientAt_sphereSignedDist R hx
  have hdiv : HasDerivAt (fun r : ℝ ↦ r / ε) ε⁻¹ (sphereSignedDist (d := 3) R x) := by
    simpa using (hasDerivAt_id' (sphereSignedDist (d := 3) R x)).div_const ε
  have hg : HasDerivAt (fun r : ℝ ↦ optimalProfile (r / ε))
      (ε⁻¹ * optimalProfileDeriv (sphereSignedDist (d := 3) R x / ε))
      (sphereSignedDist (d := 3) R x) :=
    (HasDerivAt.comp (h₂ := optimalProfile) (sphereSignedDist (d := 3) R x)
      (hasDerivAt_optimalProfile (sphereSignedDist (d := 3) R x / ε)) hdiv).congr_deriv
      (mul_comm _ _)
  exact (hasGradientAt_comp_hasDerivAt_local hg hd).gradient

private lemma pfUnitNormal_optimalProfile_sphereSignedDist (R : ℝ) {ε : ℝ} (hε : 0 < ε)
    {x : E3} (hx : x ≠ 0) :
    pfUnitNormal (fun w : E3 ↦ optimalProfile (sphereSignedDist (d := 3) R w / ε)) x =
      gradient (sphereSignedDist (d := 3) R) x := by
  have hgrad := gradient_optimalProfile_sphereSignedDist R ε hx
  have hnorm_d : ‖gradient (sphereSignedDist (d := 3) R) x‖ = 1 :=
    (isEikonalOn_sphereSignedDist R).2 x hx
  have hc_pos : 0 < ε⁻¹ * optimalProfileDeriv (sphereSignedDist (d := 3) R x / ε) :=
    mul_pos (inv_pos.mpr hε) (optimalProfileDeriv_pos _)
  rw [pfUnitNormal_def, hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hnorm_d, mul_one,
    smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]

private lemma sphereSignedDist_pfUnitNormal_tube {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hδR : δ < R / 2) :
    (∀ ε > 0, ContinuousOn
      (pfUnitNormal (fun w : E3 ↦ optimalProfile (sphereSignedDist (d := 3) R w / ε)))
      (openTube (sphereSignedDist (d := 3) R) δ)) ∧
    (∃ Mν ≥ 0, ∀ ε > 0, ∀ x ∈ openTube (sphereSignedDist (d := 3) R) δ,
      ‖pfUnitNormal (fun w : E3 ↦ optimalProfile (sphereSignedDist (d := 3) R w / ε)) x‖ ≤ Mν) ∧
    (∀ y ∈ levelSet (sphereSignedDist (d := 3) R) 0,
      Tendsto (fun q : ℝ × E3 ↦
        pfUnitNormal (fun w : E3 ↦ optimalProfile (sphereSignedDist (d := 3) R w / q.1)) q.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝 (gradient (sphereSignedDist (d := 3) R) y))) := by
  let d : E3 → ℝ := sphereSignedDist (d := 3) R
  have hR2_lt : R / 2 < R := half_lt_self hR
  have hcont : Continuous d := continuous_sphereSignedDist R
  have hC2 : ContDiffOn ℝ 2 d (openTube d (R / 2)) := contDiffOn_sphereSignedDist_openTube hR2_lt 2
  have hsub₀ := (openTube_subset_closedTube d δ).trans (closedTube_subset_openTube_of_lt hδR)
  have hU₀ := isOpen_openTube hcont (R / 2)
  have hgd_cont : ContinuousOn (gradient d) (openTube d (R / 2)) :=
    (contDiffOn_gradient_of_contDiffOn (n := 1) hU₀ hC2).continuousOn
  have hS_sub : levelSet d 0 ⊆ openTube d δ := levelSet_subset_openTube (by simpa using hδ)
  refine ⟨fun ε hε ↦ (hgd_cont.mono hsub₀).congr fun x hx ↦
      pfUnitNormal_optimalProfile_sphereSignedDist R hε
        (sphereSignedDist_ne_zero_of_mem_openTube hR2_lt (hsub₀ hx)),
    ⟨1, zero_le_one, fun ε hε x hx ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have hx0 := sphereSignedDist_ne_zero_of_mem_openTube hR2_lt (hsub₀ hx)
    rw [pfUnitNormal_optimalProfile_sphereSignedDist R hε hx0,
      (isEikonalOn_sphereSignedDist R).2 x hx0]
  · refine ((hgd_cont.continuousAt (hU₀.mem_nhds (hsub₀ (hS_sub hy)))).tendsto.comp
      tendsto_snd).congr' ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin
      ((isOpen_openTube hcont δ).mem_nhds (hS_sub hy))] with q ⟨hq1, hq2⟩
    exact (pfUnitNormal_optimalProfile_sphereSignedDist R hq1
      (sphereSignedDist_ne_zero_of_mem_openTube hR2_lt (hsub₀ hq2))).symm

private lemma hasDerivAt_comp_affine {f : ℝ → ℝ} {f' : ℝ} (R ε r : ℝ)
    (hf : HasDerivAt f f' ((r - R) / ε)) :
    HasDerivAt (fun s ↦ f ((s - R) / ε)) (ε⁻¹ * f') r :=
  (HasDerivAt.comp (h₂ := f) r hf (((hasDerivAt_id' r).sub_const R).div_const ε)).congr_deriv
    (by ring)

private lemma euclideanLaplacian_comp_norm {g g' : ℝ → ℝ} {g'' : ℝ} {x : E3} (hx : x ≠ 0)
    (hg1 : ∀ r > 0, HasDerivAt g (g' r) r) (hg2 : HasDerivAt g' g'' ‖x‖) :
    euclideanLaplacian (fun y : E3 ↦ g ‖y‖) x = g'' + g' ‖x‖ * (2 / ‖x‖) := by
  let d0 : E3 → ℝ := sphereSignedDist (d := 3) 0
  have hd0_eq : ∀ y : E3, d0 y = ‖y‖ := fun y ↦ by simp [d0]
  have hgrad_ev : gradient (fun y : E3 ↦ g ‖y‖) =ᶠ[𝓝 x]
      fun y : E3 ↦ g' ‖y‖ • gradient d0 y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have hd : HasGradientAt d0 (gradient d0 y) y := by
      rw [gradient_sphereSignedDist 0 hy]; exact hasGradientAt_sphereSignedDist 0 hy
    have hg_at : HasDerivAt g (g' ‖y‖) (d0 y) := by
      rw [hd0_eq]; exact hg1 ‖y‖ (norm_pos_iff.mpr hy)
    simpa [hd0_eq] using (hasGradientAt_comp_hasDerivAt_local hg_at hd).gradient
  have hgrad_d0_diff : DifferentiableAt ℝ (gradient d0) x := by
    have hev : gradient d0 =ᶠ[𝓝 x] fun y : E3 ↦ ‖y‖⁻¹ • y := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact gradient_sphereSignedDist 0 hy
    exact (((differentiableAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul
      differentiableAt_id).congr_of_eventuallyEq hev
  have hg'_grad : HasGradientAt (fun y : E3 ↦ g' ‖y‖) (g'' • gradient d0 x) x := by
    have hd : HasGradientAt d0 (gradient d0 x) x := by
      rw [gradient_sphereSignedDist 0 hx]; exact hasGradientAt_sphereSignedDist 0 hx
    have hg2' : HasDerivAt g' g'' (d0 x) := by rwa [hd0_eq]
    simpa [hd0_eq] using hasGradientAt_comp_hasDerivAt_local hg2' hd
  have hnorm_d0 : ‖gradient d0 x‖ = 1 := (isEikonalOn_sphereSignedDist 0).2 x hx
  rw [euclideanLaplacian_def, euclideanDiv_congr_nhds_local hgrad_ev,
    euclideanDiv_smul hg'_grad.differentiableAt hgrad_d0_diff,
    hg'_grad.gradient, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm_d0,
    one_pow, mul_one, ← euclideanLaplacian_def, ← neg_neg (euclideanLaplacian d0 x),
    ← extMeanCurv_eq_neg_euclideanLaplacian, extMeanCurv_sphereSignedDist 0 hx]
  ring

private lemma glChemPot_optimalProfile_sphereSignedDist (R : ℝ) {ε : ℝ} (hε : 0 < ε)
    {x : E3} (hx : x ≠ 0) :
    glChemPot ε (fun w : E3 ↦ optimalProfile (sphereSignedDist (d := 3) R w / ε)) x =
      optimalProfileDeriv (sphereSignedDist (d := 3) R x / ε) * (-2 / ‖x‖) := by
  let g : ℝ → ℝ := fun r ↦ optimalProfile ((r - R) / ε)
  let g' : ℝ → ℝ := fun r ↦ ε⁻¹ * optimalProfileDeriv ((r - R) / ε)
  let g'' : ℝ := (ε⁻¹) ^ 2 * optimalProfileDeriv2 ((‖x‖ - R) / ε)
  have hg1 : ∀ r > 0, HasDerivAt g (g' r) r := fun r _ ↦
    hasDerivAt_comp_affine R ε r (hasDerivAt_optimalProfile ((r - R) / ε))
  have hg2 : HasDerivAt g' g'' ‖x‖ :=
    ((hasDerivAt_comp_affine R ε ‖x‖
      (hasDerivAt_optimalProfileDeriv ((‖x‖ - R) / ε))).const_mul ε⁻¹).congr_deriv
      (by dsimp only [g'']; ring)
  have hlap := euclideanLaplacian_comp_norm hx hg1 hg2
  rw [glChemPot_def]
  change -ε * euclideanLaplacian (fun y : E3 ↦ g ‖y‖) x +
      ε⁻¹ * doubleWellDeriv (optimalProfile (sphereSignedDist (d := 3) R x / ε)) = _
  rw [hlap]; dsimp only [g', g'']
  rw [sphereSignedDist_apply, optimalProfile_ode]
  field_simp [hε.ne']; ring

/-- On any 3D sphere signed-distance function `sphereSignedDist (d := 3) R` at $x \ne 0$ and
$\varepsilon > 0$, the diffuse Willmore $L^2$-gradient of the exact optimal-profile phase field
$w \mapsto q(d_R(w)/\varepsilon)$ vanishes identically, matching the umbilical vanishing of the
sharp Willmore bending force. -/
theorem l2GradWillmore_optimalProfile_sphereSignedDist (β R : ℝ) {ε : ℝ} (hε : 0 < ε)
    {x : E3} (hx : x ≠ 0) :
    l2GradWillmore β ε (fun w : E3 ↦ optimalProfile (sphereSignedDist (d := 3) R w / ε)) x =
      0 := by
  let φ : E3 → ℝ := fun w ↦ optimalProfile (sphereSignedDist (d := 3) R w / ε)
  let g : ℝ → ℝ := fun r ↦ optimalProfileDeriv ((r - R) / ε) * (-2 / r)
  let g' : ℝ → ℝ := fun r ↦
    ε⁻¹ * optimalProfileDeriv2 ((r - R) / ε) * (-2 / r) +
      optimalProfileDeriv ((r - R) / ε) * (2 / r ^ 2)
  let g'' : ℝ :=
    (ε⁻¹) ^ 2 * optimalProfileDeriv3 ((‖x‖ - R) / ε) * (-2 / ‖x‖) +
      2 * ε⁻¹ * optimalProfileDeriv2 ((‖x‖ - R) / ε) * (2 / ‖x‖ ^ 2) +
      optimalProfileDeriv ((‖x‖ - R) / ε) * (-4 / ‖x‖ ^ 3)
  have hμ_ev : glChemPot ε φ =ᶠ[𝓝 x] fun y : E3 ↦ g ‖y‖ := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simpa [φ, g, sphereSignedDist_apply] using glChemPot_optimalProfile_sphereSignedDist R hε hy
  have hg1 : ∀ r > 0, HasDerivAt g (g' r) r := fun r hr ↦ by
    have hd1 := hasDerivAt_comp_affine R ε r (hasDerivAt_optimalProfileDeriv ((r - R) / ε))
    have hd2 : HasDerivAt (fun s ↦ -2 / s) (2 / r ^ 2) r :=
      ((hasDerivAt_const r (-2 : ℝ)).fun_div (hasDerivAt_id' r) hr.ne').congr_deriv (by ring)
    exact hd1.fun_mul hd2
  have hg2 : HasDerivAt g' g'' ‖x‖ := by
    have hrx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hd_op1 := hasDerivAt_comp_affine R ε ‖x‖
      (hasDerivAt_optimalProfileDeriv ((‖x‖ - R) / ε))
    have hd_op2 : HasDerivAt (fun s ↦ ε⁻¹ * optimalProfileDeriv2 ((s - R) / ε))
        ((ε⁻¹) ^ 2 * optimalProfileDeriv3 ((‖x‖ - R) / ε)) ‖x‖ :=
      ((hasDerivAt_comp_affine R ε ‖x‖
        (hasDerivAt_optimalProfileDeriv2 ((‖x‖ - R) / ε))).const_mul ε⁻¹).congr_deriv (by ring)
    have hd_r1 : HasDerivAt (fun s ↦ -2 / s) (2 / ‖x‖ ^ 2) ‖x‖ :=
      ((hasDerivAt_const ‖x‖ (-2 : ℝ)).fun_div (hasDerivAt_id' ‖x‖) hrx).congr_deriv (by ring)
    have hd_r2 : HasDerivAt (fun s ↦ 2 / s ^ 2) (-4 / ‖x‖ ^ 3) ‖x‖ :=
      ((hasDerivAt_const ‖x‖ (2 : ℝ)).fun_div ((hasDerivAt_id' ‖x‖).fun_pow 2)
        (pow_ne_zero 2 hrx)).congr_deriv (by field_simp [hrx]; ring)
    exact ((hd_op2.fun_mul hd_r1).fun_add (hd_op1.fun_mul hd_r2)).congr_deriv
      (by dsimp only [g'']; ring)
  have hrx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hlap : euclideanLaplacian (glChemPot ε φ) x =
      (ε⁻¹) ^ 2 * optimalProfileDeriv3 ((‖x‖ - R) / ε) * (-2 / ‖x‖) := by
    rw [euclideanLaplacian_congr_nhds_local hμ_ev, euclideanLaplacian_comp_norm hx hg1 hg2]
    dsimp only [g', g'']; field_simp [hrx]; ring
  rw [l2GradWillmore_def, hlap, glChemPot_optimalProfile_sphereSignedDist R hε hx,
    sphereSignedDist_apply, optimalProfile_deriv_ode]
  ring

/-- The surface integral of `sharpWillmoreForce` over the sphere $\{d_R = 0\}$ ($R > 0$) vanishes
for every test vector field $\xi$. -/
theorem integral_sharpWillmoreForce_sphereSignedDist_eq_zero {R : ℝ} (hR : 0 < R) (C : ℝ)
    (ξ : E3 → E3) :
    ∫ y in levelSet (sphereSignedDist (d := 3) R) 0,
      ⟪sharpWillmoreForce C (sphereSignedDist (d := 3) R) y, ξ y⟫ ∂μHE[2] = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  have hy0 : y ≠ 0 := by
    intro h0; subst h0
    have h := mem_levelSet_iff.mp hy
    simp only [sphereSignedDist_apply, norm_zero, zero_sub] at h
    linarith
  rw [concentricSpheres_willmoreForce_zero C R hy0, inner_zero_left]

/-- **Curved 3D sphere Ginzburg–Landau capillary force witness**: on $d_R(x) = \|x\| - R$
($R > 0$, $0 < \delta < R / 2$) with the exact optimal-profile phase field
$\varphi_\varepsilon(x) = q(d_R(x)/\varepsilon)$, the diffuse Ginzburg–Landau capillary force
integral converges unconditionally as $\varepsilon \to 0^+$ to the sharp Young–Laplace surface
tension integral with prefactor $\gamma Z$ (specializing at $R = 2$ via
`concentricSpheres_pfUnitNormal` and `concentricSpheres_glChemPot`). -/
theorem tendsto_gl_force_sphereSignedDist {R δ γ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hδR : δ < R / 2) {ξ : E3 → E3}
    (hξ : ContinuousOn ξ (closedTube (sphereSignedDist (d := 3) R) δ)) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x in openTube (sphereSignedDist (d := 3) R) δ,
        l2GradGL γ ε (fun w ↦ optimalProfile (sphereSignedDist (d := 3) R w / ε)) x *
          ⟪gradient (fun w ↦ optimalProfile (sphereSignedDist (d := 3) R w / ε)) x, ξ x⟫)
      (𝓝[>] 0)
      (𝓝 (∫ y in levelSet (sphereSignedDist (d := 3) R) 0,
        ⟪sharpSurfaceTensionForce (γ * PhaseField.surfaceTensionConst)
          (sphereSignedDist (d := 3) R) y, ξ y⟫ ∂μHE[2])) := by
  let d : E3 → ℝ := sphereSignedDist (d := 3) R
  let φ : ℝ → E3 → ℝ := fun ε w ↦ optimalProfile (d w / ε)
  have hR2_lt : R / 2 < R := half_lt_self hR
  have hsub₀ := (openTube_subset_closedTube d δ).trans (closedTube_subset_openTube_of_lt hδR)
  obtain ⟨hν_c, hν_b, hν_l⟩ := sphereSignedDist_pfUnitNormal_tube hR hδ hδR
  refine tendsto_gl_force_tube (d := d) (δ := δ) (δ₀ := R / 2) (γ := γ) hδ hδR
    (continuous_sphereSignedDist R) (contDiffOn_sphereSignedDist_openTube hR2_lt 2)
    ((isEikonalOn_sphereSignedDist R).mono fun _ hx ↦
      sphereSignedDist_ne_zero_of_mem_openTube hR2_lt hx)
    (by dsimp only [d]; rw [levelSet_zero_sphereSignedDist]; exact isCompact_sphere 0 R)
    (φ := φ) (ν := fun ε ↦ pfUnitNormal (φ ε)) hν_c hν_b hν_l
    (rem := fun _ _ ↦ 0) (p_rem := fun _ ↦ 0) (C₁ := 0) (C₂ := 0)
    measurable_const (integrable_zero _ _ _) (.of_forall fun _ ↦ continuousOn_const)
    (.of_forall fun _ _ _ ↦ by simp) hξ ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x hx
  have hx0 : x ≠ 0 := sphereSignedDist_ne_zero_of_mem_openTube hR2_lt (hsub₀ hx)
  dsimp only [φ, d]
  rw [l2GradGL_def, glChemPot_optimalProfile_sphereSignedDist R hε hx0,
    gradient_optimalProfile_sphereSignedDist R ε hx0,
    pfUnitNormal_optimalProfile_sphereSignedDist R hε hx0,
    extMeanCurv_sphereSignedDist R hx0, real_inner_smul_left]
  ring

/-- **Curved 3D sphere Willmore bending force witness**: on $d_R(x) = \|x\| - R$ ($R > 0$,
$0 < \delta < R / 2$) with the exact optimal-profile phase field
$\varphi_\varepsilon(x) = q(d_R(x)/\varepsilon)$, all hypotheses of `tendsto_willmore_force_tube`
are jointly satisfied and the diffuse Willmore force integral converges unconditionally as
$\varepsilon \to 0^+$ to the sharp Willmore surface integral (which vanishes on the sphere by
`integral_sharpWillmoreForce_sphereSignedDist_eq_zero`). -/
theorem tendsto_willmore_force_sphereSignedDist {R δ β : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hδR : δ < R / 2) {ξ : E3 → E3}
    (hξ : ContinuousOn ξ (closedTube (sphereSignedDist (d := 3) R) δ)) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x in openTube (sphereSignedDist (d := 3) R) δ,
        l2GradWillmore β ε (fun w ↦ optimalProfile (sphereSignedDist (d := 3) R w / ε)) x *
          ⟪gradient (fun w ↦ optimalProfile (sphereSignedDist (d := 3) R w / ε)) x, ξ x⟫)
      (𝓝[>] 0)
      (𝓝 (∫ y in levelSet (sphereSignedDist (d := 3) R) 0,
        ⟪sharpWillmoreForce (β * PhaseField.surfaceTensionConst / 2)
          (sphereSignedDist (d := 3) R) y, ξ y⟫ ∂μHE[2])) := by
  let d : E3 → ℝ := sphereSignedDist (d := 3) R
  let φ : ℝ → E3 → ℝ := fun ε w ↦ optimalProfile (d w / ε)
  have hR2_lt : R / 2 < R := half_lt_self hR
  have hcont : Continuous d := continuous_sphereSignedDist R
  have hC4 : ContDiffOn ℝ 4 d (openTube d (R / 2)) := contDiffOn_sphereSignedDist_openTube hR2_lt 4
  have hC2 : ContDiffOn ℝ 2 d (openTube d (R / 2)) := hC4.of_le (by norm_num)
  have heik : IsEikonalOn d (openTube d (R / 2)) :=
    (isEikonalOn_sphereSignedDist R).mono fun _ hx ↦
      sphereSignedDist_ne_zero_of_mem_openTube hR2_lt hx
  have hsub₀ := (openTube_subset_closedTube d δ).trans (closedTube_subset_openTube_of_lt hδR)
  have hS_sub : levelSet d 0 ⊆ openTube d δ := levelSet_subset_openTube (by simpa using hδ)
  have hL0 : ∀ s : ℝ, linearizedAllenCahnOp (fun _ : ℝ ↦ (0 : ℝ)) s = 0 := fun s ↦ by
    simp [linearizedAllenCahnOp_def]
  have humb : ∀ z : E3, z ≠ 0 → extMeanCurv d z ^ 2 - 4 * extGaussCurv d z = 0 := fun z hz0 ↦ by
    have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    dsimp only [d]
    rw [extMeanCurv_sphereSignedDist R hz0, extGaussCurv_sphereSignedDist R hz0]
    field_simp [hnz]; ring
  have hlap_H_zero : ∀ z : E3, z ≠ 0 → surfaceLaplacian d (extMeanCurv d) z = 0 := fun z hz0 ↦ by
    have hw0 := concentricSpheres_willmoreForce_zero 1 R hz0
    rw [sharpWillmoreForce_def, smul_eq_zero] at hw0
    have hgd_ne : gradient d z ≠ 0 := fun hg0 ↦ by
      have hn1 := (isEikonalOn_sphereSignedDist R).2 z hz0
      dsimp only [d] at hg0; rw [hg0, norm_zero] at hn1; norm_num at hn1
    have hsc : -1 * (2 * surfaceLaplacian d (extMeanCurv d) z +
        extMeanCurv d z * (extMeanCurv d z ^ 2 - 4 * extGaussCurv d z)) = 0 :=
      hw0.resolve_right hgd_ne
    rw [humb z hz0, mul_zero, add_zero] at hsc; linarith
  obtain ⟨hν_c, hν_b, hν_l⟩ := sphereSignedDist_pfUnitNormal_tube hR hδ hδR
  refine tendsto_willmore_force_tube (d := d) (δ := δ) (δ₀ := R / 2) (β := β) hδ hδR hcont hC4
    heik (by dsimp only [d]; rw [levelSet_zero_sphereSignedDist]; exact isCompact_sphere 0 R)
    (φ := φ) (q_aux := fun _ ↦ 0)
    (by simpa [hL0] using (continuousOn_const : ContinuousOn (fun _ : E3 × ℝ ↦ (0 : ℝ)) _))
    (p_dom := fun _ ↦ 0) measurable_const (integrable_zero _ _ _)
    (fun _ _ z ↦ by simp [hL0 z])
    (fun _ _ ↦ ⟨fun _ ↦ differentiableAt_const 0, fun _ ↦ by simp,
      by simp, by simp, by simp, by simp, by simp, by simp⟩)
    (ν := fun ε ↦ pfUnitNormal (φ ε)) hν_c hν_b hν_l
    (rem := fun _ _ ↦ 0) (p_rem := fun _ ↦ 0) (C₁ := 0) (C₂ := 0)
    measurable_const (integrable_zero _ _ _) (.of_forall fun _ ↦ continuousOn_const)
    (.of_forall fun _ _ _ ↦ by simp) hξ ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x hx
  have hx0 : x ≠ 0 := sphereSignedDist_ne_zero_of_mem_openTube hR2_lt (hsub₀ hx)
  have hy_mem := closestPointMap_mem_levelSet_zero hcont hC2 heik (hsub₀ hx)
  have hy0 : closestPointMap d x ≠ 0 :=
    sphereSignedDist_ne_zero_of_mem_openTube hR2_lt (hsub₀ (hS_sub hy_mem))
  have hcub : ∀ z : E3, z ≠ 0 →
      extMeanCurv d z * (extMeanCurv d z ^ 2 - 2 * extGaussCurv d z) -
        2 * (extMeanCurv d z ^ 3 - 3 * extMeanCurv d z * extGaussCurv d z) = 0 := fun z hz0 ↦ by
    linear_combination -extMeanCurv d z * humb z hz0
  rw [show l2GradWillmore β ε (φ ε) x = 0 from
      l2GradWillmore_optimalProfile_sphereSignedDist β R hε hx0,
    zero_mul, hlap_H_zero x hx0, humb (closestPointMap d x) hy0, hL0 (d x / ε)]
  simp only [neg_zero, zero_mul, deriv_const, mul_zero, sub_zero, add_zero]
  linear_combination β * ε⁻¹ * ⟪pfUnitNormal (φ ε) x, ξ x⟫ *
    (-(optimalProfileDeriv (d x / ε) ^ 2 * hcub x hx0 +
      2 * (d x / ε) * optimalProfileDeriv2 (d x / ε) * optimalProfileDeriv (d x / ε) *
        hcub (closestPointMap d x) hy0))

end GinzburgLandauAndSphereWitnesses

end Papers.arxiv_2302_04612
