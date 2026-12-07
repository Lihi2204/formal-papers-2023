module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, Fredrik Ohlsson,
Xingjian Zhou, Ruth E. Baker, "Construction of integrable generalised travelling wave models and
analytical solutions using Lie symmetries", arXiv:2310.08296 (v2),
https://arxiv.org/abs/2310.08296. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_08296.FisherKPPModels
public import Papers.arxiv_2310_08296.SymmetryFlows

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Symmetry Action on General $C^2$ Solutions, Analytical Waves, and Figure 1

This module formalizes Section 3.3 (`eq:Gamma_z_param`, `eq:Gamma_G_param`), Figure 1
(`fig:Fisher`), and Supplementary Material Section 5.2 (lines 665–731) of Borgqvist, Ohlsson,
Zhou, and Baker (`arXiv:2310.08296v2`):

1. **Parameter actions and analytical solution equivariance**:
   Defines `translationParamAction` ($\Upsilon \mapsto \Upsilon\exp(-p\epsilon)$) and
   `generalisedParamAction` ($\Upsilon \mapsto \Upsilon - pK\epsilon$) and proves that
   $\Gamma_\epsilon^z$ and $\Gamma_\epsilon^G$ map `analyticalSolution K p omega Upsilon` to
   `analyticalSolution K p omega UpsilonHat`, preserving carrying capacity $(K\omega)^{-1/(Kp)}$
   and exponent $1/(Kp)$ (`translationSymmetryU_analyticalSolution_eq`,
   `generalisedSymmetryU_analyticalSolution_eq`).
2. **General $C^2$ ODE curve-invariance under $\Gamma_\epsilon^z$ and $\Gamma_\epsilon^G$**:
   Proves that transforming *any* $C^2$ positive curve $u$ near $z$ by the translation flow
   (`translationTransformedCurve`) or the generalised symmetry flow (`generalisedTransformedCurve`)
   preserves `invariantR1` and `invariantW` pointwise and preserves solution status under
   `SatisfiesAutonomousClassAt K p F_zG` (`satisfiesAutonomousClassAt_comp_translation`,
   `satisfiesAutonomousClassAt_comp_generalised`).
3. **Figure 1 (`fig:Fisher`) verification and joint non-vacuity witness**:
   Verifies both Panel (A) ($\epsilon = 2.00$), Panel (B) caption ($\epsilon = 0.05$,
   $\hat{\Upsilon} = -3/200 < 0$ with singularity in $(0, 20)$), and Panel (B) plotted solid light
   green curve ($\epsilon = -0.05$, $\hat{\Upsilon} = 7/200 > 0$), plus the joint intended-domain
   non-vacuity witness `intendedDomain_nonvacuity_witness`.

## Main declarations

* `Papers.«arxiv-2310.08296».translationParamAction`,
  `Papers.«arxiv-2310.08296».generalisedParamAction`,
  `Papers.«arxiv-2310.08296».translationSymmetryU_analyticalSolution_eq`,
  `Papers.«arxiv-2310.08296».generalisedSymmetryU_analyticalSolution_eq`: parameter actions and
  analytical curve equivariance.
* `Papers.«arxiv-2310.08296».translationTransformedCurve`,
  `Papers.«arxiv-2310.08296».generalisedTransformedCurve`,
  `Papers.«arxiv-2310.08296».invariantR1_generalisedTransformedCurve`,
  `Papers.«arxiv-2310.08296».invariantW_generalisedTransformedCurve`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClassAt_comp_translation`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClassAt_comp_generalised`: invariance of the
  autonomous ODE class on arbitrary $C^2$ positive solution curves under $\Gamma_\epsilon^z$ and
  $\Gamma_\epsilon^G$.
* `Papers.«arxiv-2310.08296».fisherKPP_translationParamAction_panelA`,
  `Papers.«arxiv-2310.08296».fisherKPP_generalisedParamAction_panelB`,
  `Papers.«arxiv-2310.08296».fisherKPP_generalisedSymmetry_panelB_plotted_curve`,
  `Papers.«arxiv-2310.08296».intendedDomain_nonvacuity_witness`: Figure 1 verification and joint
  intended-domain witness.

## Source correspondence

* Section 3.3, Eqs. `eq:Gamma_z_param`, `eq:Gamma_G_param` and Supplementary Material Section 5.2,
  Eqs. `eq:u_hat_trans`–`eq:Fisher_param_very_final`:
  `Papers.«arxiv-2310.08296».translationParamAction`,
  `Papers.«arxiv-2310.08296».generalisedParamAction`,
  `Papers.«arxiv-2310.08296».translationParam_eq_iff`,
  `Papers.«arxiv-2310.08296».generalisedParam_eq_iff`,
  `Papers.«arxiv-2310.08296».analyticalSolution_translationSymmetryZ`,
  `Papers.«arxiv-2310.08296».translationSymmetryU_analyticalSolution_eq`,
  `Papers.«arxiv-2310.08296».analyticalSolution_generalisedSymmetryZ_div`,
  `Papers.«arxiv-2310.08296».generalisedSymmetryU_analyticalSolution_eq`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClassAt_comp_translation`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClassAt_comp_generalised`.
* Supplementary Material Section 5.2, Figure 1 (`fig:Fisher`, lines 707–712) and
  Eqs. `eq:Fisher_KPP`, `eq:Fisher_param`:
  `Papers.«arxiv-2310.08296».fisherKPP_p_mul_K`,
  `Papers.«arxiv-2310.08296».fisherKPP_carryingCapacity`,
  `Papers.«arxiv-2310.08296».fisherKPP_translationParamAction_panelA`,
  `Papers.«arxiv-2310.08296».fisherKPP_translationParamAction_panelA_pos`,
  `Papers.«arxiv-2310.08296».fisherKPP_generalisedParamAction_panelB`,
  `Papers.«arxiv-2310.08296».fisherKPP_generalisedSymmetry_panelB_curve`,
  `Papers.«arxiv-2310.08296».fisherKPP_panelB_caption_at_zero_gt_one`,
  `Papers.«arxiv-2310.08296».fisherKPP_panelB_caption_singularity`,
  `Papers.«arxiv-2310.08296».fisherKPP_generalisedParamAction_panelB_plotted`,
  `Papers.«arxiv-2310.08296».fisherKPP_generalisedSymmetry_panelB_plotted_curve`,
  `Papers.«arxiv-2310.08296».fisherKPP_panelB_plotted_at_zero_order`,
  `Papers.«arxiv-2310.08296».intendedDomain_nonvacuity_witness`.

## Formalization notes

* In Supplementary Material Section 4.2, Figure 1 (`fig:Fisher`, caption at line 710 of
  `arXiv:2310.08296v2`), Panel (B) states $\epsilon = 0.05$, which gives
  $\hat{\Upsilon} = 0.01 - 0.5 \cdot 0.05 = -0.015 < 0$, $\hat{u}(0) = (200 / 197)^2 > 1$, and a
  vertical singularity at $z_0 = \sqrt{6}\ln(200 / 3) \in (0, 20)$
  (`Papers.«arxiv-2310.08296».fisherKPP_panelB_caption_at_zero_gt_one`,
  `Papers.«arxiv-2310.08296».fisherKPP_panelB_caption_singularity`). The plotted solid light green
  curve in Panel (B) on $[0, 20]$ instead corresponds to $\epsilon = -0.05$, yielding
  $\hat{\Upsilon} = 0.01 + 0.025 = 7 / 200 > 0$ and
  $0 < \hat{u}(0) = (200 / 207)^2 < u(0) < 1$
  (`Papers.«arxiv-2310.08296».fisherKPP_generalisedParamAction_panelB_plotted`,
  `Papers.«arxiv-2310.08296».fisherKPP_generalisedSymmetry_panelB_plotted_curve`,
  `Papers.«arxiv-2310.08296».fisherKPP_panelB_plotted_at_zero_order`).
-/

public section

namespace Papers.arxiv_2310_08296

/-! ### 1. Parameter Actions and Equivariance on Analytical Solutions -/

/-- The induced action $\Gamma_{\epsilon}^{z} : \Upsilon \mapsto \Upsilon\exp(-p\epsilon)$ of the
translation symmetry on the parameter $\Upsilon$ of the analytical travelling-wave solution
family. -/
noncomputable def translationParamAction (p ε Upsilon : ℝ) : ℝ :=
  Upsilon * Real.exp (-p * ε)

theorem translationParamAction_def (p ε Upsilon : ℝ) :
    translationParamAction p ε Upsilon = Upsilon * Real.exp (-p * ε) := by rfl

@[simp, grind =]
theorem translationParamAction_apply (p ε Upsilon : ℝ) :
    translationParamAction p ε Upsilon = Upsilon * Real.exp (-p * ε) := by rfl

theorem translationParamAction_zero (p Upsilon : ℝ) :
    translationParamAction p 0 Upsilon = Upsilon := by simp

theorem translationParamAction_add (p ε₁ ε₂ Upsilon : ℝ) :
    translationParamAction p (ε₁ + ε₂) Upsilon =
      translationParamAction p ε₁ (translationParamAction p ε₂ Upsilon) := by
  simp only [translationParamAction_def]
  have h : -p * (ε₁ + ε₂) = -p * ε₂ + -p * ε₁ := by ring
  rw [h, Real.exp_add, ← mul_assoc]

/-- Equivalence between the inverse parameter relation $\Upsilon = \hat{\Upsilon}\exp(p\epsilon)$
and the forward translation parameter action $\hat{\Upsilon} = \Upsilon\exp(-p\epsilon)$. -/
theorem translationParam_eq_iff (p ε Upsilon UpsilonHat : ℝ) :
    Upsilon = UpsilonHat * Real.exp (p * ε) ↔
      UpsilonHat = translationParamAction p ε Upsilon := by
  rw [translationParamAction_def]
  have hneg : -p * ε = -(p * ε) := by ring
  rw [hneg, Real.exp_neg]
  have hexp : Real.exp (p * ε) ≠ 0 := Real.exp_ne_zero (p * ε)
  constructor
  · intro h; rw [h]; field_simp
  · intro h; rw [h]; field_simp

/-- The induced action $\Gamma_{\epsilon}^{G} : \Upsilon \mapsto \Upsilon - pK\epsilon$ of the
generalised symmetry on the parameter $\Upsilon$ of the analytical travelling-wave solution
family. -/
def generalisedParamAction (K p ε Upsilon : ℝ) : ℝ :=
  Upsilon - p * K * ε

theorem generalisedParamAction_def (K p ε Upsilon : ℝ) :
    generalisedParamAction K p ε Upsilon = Upsilon - p * K * ε := by rfl

@[simp, grind =]
theorem generalisedParamAction_apply (K p ε Upsilon : ℝ) :
    generalisedParamAction K p ε Upsilon = Upsilon - p * K * ε := by rfl

theorem generalisedParamAction_zero (K p Upsilon : ℝ) :
    generalisedParamAction K p 0 Upsilon = Upsilon := by simp

theorem generalisedParamAction_add (K p ε₁ ε₂ Upsilon : ℝ) :
    generalisedParamAction K p (ε₁ + ε₂) Upsilon =
      generalisedParamAction K p ε₁ (generalisedParamAction K p ε₂ Upsilon) := by
  simp only [generalisedParamAction_def]
  ring

/-- Equivalence between the inverse parameter relation $\Upsilon = \hat{\Upsilon} + pK\epsilon$ and
the forward generalised parameter action $\hat{\Upsilon} = \Upsilon - pK\epsilon$. -/
theorem generalisedParam_eq_iff (K p ε Upsilon UpsilonHat : ℝ) :
    Upsilon = UpsilonHat + p * K * ε ↔
      UpsilonHat = generalisedParamAction K p ε Upsilon := by
  rw [generalisedParamAction_def]
  constructor <;> intro h <;> linarith

/-- Evaluating `analyticalSolution` at the translated coordinate $\hat{z}(\epsilon) = z + \epsilon$
with parameter $\hat{\Upsilon}$ is identical to evaluating `analyticalSolution` at $z$ with
rescaled parameter $\hat{\Upsilon}\exp(p\epsilon)$. -/
theorem analyticalSolution_translationSymmetryZ (K p omega UpsilonHat ε z : ℝ) :
    analyticalSolution K p omega UpsilonHat (translationSymmetryZ ε z) =
      analyticalSolution K p omega (UpsilonHat * Real.exp (p * ε)) z := by
  simp only [analyticalSolution_def, translationSymmetryZ_def]
  have h : p * (z + ε) = p * ε + p * z := by ring
  rw [h, Real.exp_add, ← mul_assoc]

/-- The translation symmetry $\Gamma_{\epsilon}^{z}$ maps the analytical travelling-wave solution
curve with parameter $\Upsilon$ to the analytical travelling-wave solution curve with parameter
$\hat{\Upsilon} = \Upsilon\exp(-p\epsilon)$, preserving the carrying capacity
$(K\omega)^{-1/(Kp)}$ and exponent $1/(Kp)$. -/
theorem translationSymmetryU_analyticalSolution_eq (K p omega Upsilon ε z : ℝ) :
    translationSymmetryU ε (analyticalSolution K p omega Upsilon z) =
      analyticalSolution K p omega
        (translationParamAction p ε Upsilon) (translationSymmetryZ ε z) := by
  rw [translationSymmetryU_def, analyticalSolution_translationSymmetryZ,
    translationParamAction_def]
  have h : Upsilon * Real.exp (-p * ε) * Real.exp (p * ε) = Upsilon := by
    rw [mul_assoc, ← Real.exp_add]
    have h0 : -p * ε + p * ε = 0 := by ring
    rw [h0, Real.exp_zero, mul_one]
  rw [h]

/-- Substituting $\hat{z}(\epsilon) = \mathrm{generalisedSymmetryZ}(K, p, \epsilon, z)$ into the
transformed analytical solution curve and dividing by $(1 + pK\epsilon\exp(pz))^{1/(pK)}$ yields
the analytical solution at $z$ with shifted parameter $\hat{\Upsilon} + pK\epsilon$. -/
theorem analyticalSolution_generalisedSymmetryZ_div {K p omega UpsilonHat ε z : ℝ}
    (hp : p ≠ 0)
    (hden : 0 < 1 + p * K * ε * Real.exp (p * z))
    (hUps : 0 < 1 + (UpsilonHat + p * K * ε) * Real.exp (p * z)) :
    analyticalSolution K p omega UpsilonHat (generalisedSymmetryZ K p ε z) /
        (1 + p * K * ε * Real.exp (p * z)) ^ (1 / (p * K)) =
      analyticalSolution K p omega (UpsilonHat + p * K * ε) z := by
  have hden_ne : 1 + p * K * ε * Real.exp (p * z) ≠ 0 := hden.ne'
  have hden_rpow_ne :
      (1 + p * K * ε * Real.exp (p * z)) ^ (1 / (K * p)) ≠ 0 :=
    (Real.rpow_pos_of_pos hden (1 / (K * p))).ne'
  rw [analyticalSolution_def, exp_mul_generalisedSymmetryZ hp hden, analyticalSolution_def]
  have hcomb :
      1 + UpsilonHat * (Real.exp (p * z) / (1 + p * K * ε * Real.exp (p * z))) =
        (1 + (UpsilonHat + p * K * ε) * Real.exp (p * z)) /
          (1 + p * K * ε * Real.exp (p * z)) := by
    rw [mul_div_assoc', one_add_div hden_ne]
    ring
  have hcomm : 1 / (p * K) = 1 / (K * p) := by rw [mul_comm]
  have hcancel (a b c : ℝ) (hc : c ≠ 0) :
      (1 / a) * (1 / (b / c)) / c = (1 / a) * (1 / b) := by
    field_simp
  rw [hcomb, hcomm, Real.div_rpow hUps.le hden.le]
  exact hcancel _ _ _ hden_rpow_ne

/-- The generalised symmetry $\Gamma_{\epsilon}^{G}$ maps the analytical travelling-wave solution
curve with parameter $\Upsilon$ to the analytical travelling-wave solution curve with shifted
parameter $\hat{\Upsilon} = \Upsilon - pK\epsilon$, preserving the carrying capacity
$(K\omega)^{-1/(Kp)}$ and exponent $1/(Kp)$. -/
theorem generalisedSymmetryU_analyticalSolution_eq {K p omega Upsilon ε z : ℝ}
    (hp : p ≠ 0)
    (hden : 0 < 1 + p * K * ε * Real.exp (p * z))
    (hUps : 0 < 1 + Upsilon * Real.exp (p * z)) :
    generalisedSymmetryU K p ε z (analyticalSolution K p omega Upsilon z) =
      analyticalSolution K p omega
        (generalisedParamAction K p ε Upsilon) (generalisedSymmetryZ K p ε z) := by
  have hden_rpow_ne :
      (1 + p * K * ε * Real.exp (p * z)) ^ (1 / (p * K)) ≠ 0 :=
    (Real.rpow_pos_of_pos hden (1 / (p * K))).ne'
  have hshift : generalisedParamAction K p ε Upsilon + p * K * ε = Upsilon := by
    rw [generalisedParamAction_def]; ring
  have hUps' : 0 < 1 + (generalisedParamAction K p ε Upsilon + p * K * ε) * Real.exp (p * z) := by
    rwa [hshift]
  have hdiv :=
    analyticalSolution_generalisedSymmetryZ_div (K := K) (p := p) (omega := omega)
      (UpsilonHat := generalisedParamAction K p ε Upsilon) (ε := ε) (z := z) hp hden hUps'
  rw [hshift] at hdiv
  rw [generalisedSymmetryU_def, ← hdiv, div_mul_cancel₀ _ hden_rpow_ne]

/-! ### 2. General $C^2$ ODE Invariance under $\Gamma_{\epsilon}^{z}$ and $\Gamma_{\epsilon}^{G}$ -/

/-- The curve $\hat{u}(\hat{z}) = u(\hat{z} - \epsilon)$ obtained by transporting the graph of
$u$ under the translation symmetry $\Gamma_{\epsilon}^{z} : (z, u) \mapsto (z + \epsilon, u)$. -/
def translationTransformedCurve (ε : ℝ) (u : ℝ → ℝ) (zHat : ℝ) : ℝ :=
  u (translationSymmetryZ (-ε) zHat)

theorem translationTransformedCurve_def (ε : ℝ) (u : ℝ → ℝ) (zHat : ℝ) :
    translationTransformedCurve ε u zHat = u (zHat - ε) := by
  rw [translationTransformedCurve, translationSymmetryZ_def, sub_eq_add_neg]

@[simp, grind =]
theorem translationTransformedCurve_apply (ε : ℝ) (u : ℝ → ℝ) (zHat : ℝ) :
    translationTransformedCurve ε u zHat = u (zHat - ε) := by
  exact translationTransformedCurve_def ε u zHat

/-- On the analytical solution family, `translationTransformedCurve` agrees globally with shifting
$\Upsilon \mapsto \Upsilon\exp(-p\epsilon)$. -/
theorem translationTransformedCurve_analyticalSolution (K p omega Upsilon ε zHat : ℝ) :
    translationTransformedCurve ε (analyticalSolution K p omega Upsilon) zHat =
      analyticalSolution K p omega (translationParamAction p ε Upsilon) zHat := by
  have h := translationSymmetryU_analyticalSolution_eq K p omega Upsilon ε (zHat - ε)
  have hz : translationSymmetryZ ε (zHat - ε) = zHat := by
    rw [translationSymmetryZ_def]; ring
  rw [translationSymmetryU_def, hz] at h
  rw [translationTransformedCurve_def, h]

/-- Pointwise invariance of the first-order invariant $r_1(u, u')$ under translation. -/
theorem invariantR1_translationTransformedCurve (K p ε : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    invariantR1 K p (translationTransformedCurve ε u (translationSymmetryZ ε z))
        (deriv (translationTransformedCurve ε u) (translationSymmetryZ ε z)) =
      invariantR1 K p (u z) (deriv u z) := by
  have hfn : translationTransformedCurve ε u = fun w ↦ u (w - ε) := by
    ext w; rw [translationTransformedCurve_def]
  have hz : translationSymmetryZ ε z - ε = z := by rw [translationSymmetryZ_def]; ring
  rw [hfn]
  dsimp only
  rw [deriv_comp_sub_const, hz]

/-- Pointwise invariance of the second-order invariant $w(u, u', u'')$ under translation. -/
theorem invariantW_translationTransformedCurve (K p ε : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    invariantW K p (translationTransformedCurve ε u (translationSymmetryZ ε z))
        (deriv (translationTransformedCurve ε u) (translationSymmetryZ ε z))
        (deriv (deriv (translationTransformedCurve ε u)) (translationSymmetryZ ε z)) =
      invariantW K p (u z) (deriv u z) (deriv (deriv u) z) := by
  have hfn : translationTransformedCurve ε u = fun w ↦ u (w - ε) := by
    ext w; rw [translationTransformedCurve_def]
  have hdf : deriv (fun w ↦ u (w - ε)) = fun w ↦ deriv u (w - ε) := by
    ext w; exact deriv_comp_sub_const u ε w
  have hz : translationSymmetryZ ε z - ε = z := by rw [translationSymmetryZ_def]; ring
  rw [hfn, hdf]
  dsimp only
  rw [deriv_comp_sub_const, hz]

/-- **Equivalence of ODE satisfaction under translation symmetry $\Gamma_{\epsilon}^{z}$**: for
*any* function $u : \mathbb{R} \to \mathbb{R}$, the translated curve
$\hat{u}(\hat{z}) = u(\hat{z} - \epsilon)$ satisfies the integrable autonomous ODE class at
$\hat{z} = z + \epsilon$ if and only if $u$ satisfies it at $z$. -/
theorem satisfiesAutonomousClassAt_translationTransformedCurve_iff
    {K p ε z : ℝ} {F_zG u : ℝ → ℝ} :
    SatisfiesAutonomousClassAt K p F_zG (translationTransformedCurve ε u)
        (translationSymmetryZ ε z) ↔
      SatisfiesAutonomousClassAt K p F_zG u z := by
  have hfn : translationTransformedCurve ε u = fun w ↦ u (w - ε) := by
    ext w; rw [translationTransformedCurve_def]
  have hdf : deriv (fun w ↦ u (w - ε)) = fun w ↦ deriv u (w - ε) := by
    ext w; exact deriv_comp_sub_const u ε w
  have hz : translationSymmetryZ ε z - ε = z := by rw [translationSymmetryZ_def]; ring
  rw [satisfiesAutonomousClassAt_iff, satisfiesAutonomousClassAt_iff, hfn, hdf]
  dsimp only
  rw [deriv_comp_sub_const, hz]

/-- Forward invariance under the translation symmetry $\Gamma_{\epsilon}^{z}$: any solution $u$ of
the autonomous ODE class at $z$ maps under $\Gamma_{\epsilon}^{z}$ to a solution
$\hat{u}(\hat{z}) = u(\hat{z} - \epsilon)$ at $\hat{z} = z + \epsilon$. -/
theorem satisfiesAutonomousClassAt_comp_translation {K p ε z : ℝ} {F_zG u : ℝ → ℝ}
    (hu : SatisfiesAutonomousClassAt K p F_zG u z) :
    SatisfiesAutonomousClassAt K p F_zG (translationTransformedCurve ε u)
      (translationSymmetryZ ε z) :=
  satisfiesAutonomousClassAt_translationTransformedCurve_iff.mpr hu

/-- The transformed curve $\hat{u}(\hat{z}) = \hat{u}(\epsilon, z'(\hat{z}), u(z'(\hat{z})))$ where
$z'(\hat{z}) = \mathrm{generalisedSymmetryZ}(K, p, -\epsilon, \hat{z})$ obtained by transporting
the graph of $u$ under the finite symmetry $\Gamma_{\epsilon}^{G}$. -/
noncomputable def generalisedTransformedCurve (K p ε : ℝ) (u : ℝ → ℝ) (zHat : ℝ) : ℝ :=
  generalisedSymmetryU K p ε (generalisedSymmetryZ K p (-ε) zHat)
    (u (generalisedSymmetryZ K p (-ε) zHat))

theorem generalisedTransformedCurve_def (K p ε : ℝ) (u : ℝ → ℝ) (zHat : ℝ) :
    generalisedTransformedCurve K p ε u zHat =
      generalisedSymmetryU K p ε (generalisedSymmetryZ K p (-ε) zHat)
        (u (generalisedSymmetryZ K p (-ε) zHat)) := by rfl

private lemma one_add_neg_exp_generalisedSymmetryZ {K p ε z : ℝ} (hp : p ≠ 0)
    (hden : 0 < 1 + p * K * ε * Real.exp (p * z)) :
    1 + p * K * (-ε) * Real.exp (p * generalisedSymmetryZ K p ε z) =
      1 / (1 + p * K * ε * Real.exp (p * z)) := by
  rw [exp_mul_generalisedSymmetryZ hp hden]
  have hden_ne : 1 + p * K * ε * Real.exp (p * z) ≠ 0 := hden.ne'
  field_simp
  ring

/-- Local inversion of `generalisedSymmetryZ`: applying parameter $-\epsilon$ after $\epsilon$
recovers $z$ whenever $p \neq 0$ and $1 + pK\epsilon\exp(pz) > 0$. -/
theorem generalisedSymmetryZ_neg_self {K p ε z : ℝ} (hp : p ≠ 0)
    (hden : 0 < 1 + p * K * ε * Real.exp (p * z)) :
    generalisedSymmetryZ K p (-ε) (generalisedSymmetryZ K p ε z) = z := by
  rw [generalisedSymmetryZ_add hp hden, neg_add_cancel, generalisedSymmetryZ_zero hp]

/-- On the analytical solution family, `generalisedTransformedCurve` agrees locally with shifting
$\Upsilon \mapsto \Upsilon - pK\epsilon$. -/
theorem generalisedTransformedCurve_analyticalSolution {K p omega Upsilon ε zHat : ℝ}
    (hp : p ≠ 0)
    (hden_inv : 0 < 1 + p * K * (-ε) * Real.exp (p * zHat))
    (hUps : 0 < 1 + Upsilon * Real.exp (p * generalisedSymmetryZ K p (-ε) zHat)) :
    generalisedTransformedCurve K p ε (analyticalSolution K p omega Upsilon) zHat =
      analyticalSolution K p omega (generalisedParamAction K p ε Upsilon) zHat := by
  have hden_fwd :
      0 < 1 + p * K * ε * Real.exp (p * generalisedSymmetryZ K p (-ε) zHat) := by
    have heq := one_add_neg_exp_generalisedSymmetryZ (K := K) (p := p) (ε := -ε) (z := zHat)
      hp hden_inv
    rw [neg_neg] at heq
    rw [heq]
    exact one_div_pos.mpr hden_inv
  have hinv_z :
      generalisedSymmetryZ K p ε (generalisedSymmetryZ K p (-ε) zHat) = zHat := by
    have h := generalisedSymmetryZ_neg_self (K := K) (p := p) (ε := -ε) (z := zHat) hp hden_inv
    rwa [neg_neg] at h
  rw [generalisedTransformedCurve_def, generalisedSymmetryU_analyticalSolution_eq hp hden_fwd hUps,
    hinv_z]

private lemma hasDerivAt_mul_rpow' {K p s₂ : ℝ} (q : ℝ) (hs : 0 < K * p * s₂) :
    HasDerivAt (fun s ↦ (K * p * s) ^ q) (q * (K * p) * (K * p * s₂) ^ (q - 1)) s₂ := by
  have hlin : HasDerivAt (fun s ↦ K * p * s) (K * p) s₂ := by
    simpa using (hasDerivAt_id s₂).const_mul (K * p)
  have hd := hlin.rpow_const (p := q) (Or.inl hs.ne')
  convert hd using 1
  ring

private lemma hasDerivAt_uzFromCanonical2' {K p s₂ : ℝ} {r₂ : ℝ → ℝ}
    (hr₂ : DifferentiableAt ℝ r₂ s₂) (hdr₂ : DifferentiableAt ℝ (deriv r₂) s₂)
    (hK : K ≠ 0) (hp : p ≠ 0) (hs : 0 < K * p * s₂) :
    HasDerivAt (uzFromCanonical2 K p r₂)
      (-(1 / K) *
        (deriv (deriv r₂) s₂ * (K * p * s₂) ^ (1 / (K * p) + 1) +
          (2 + K * p) * deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) +
          r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) - 1))) s₂ := by
  have hpow1 := hasDerivAt_mul_rpow' (1 / (K * p) + 1) hs
  have h_c1 : (1 / (K * p) + 1) * (K * p) * (K * p * s₂) ^ (1 / (K * p) + 1 - 1) =
      (1 + K * p) * (K * p * s₂) ^ (1 / (K * p)) := by
    rw [add_sub_cancel_right]; field_simp
  rw [h_c1] at hpow1
  have hterm1 := hdr₂.hasDerivAt.mul hpow1
  have hpow2 := hasDerivAt_mul_rpow' (1 / (K * p)) hs
  have h_c2 : (1 / (K * p)) * (K * p) * (K * p * s₂) ^ (1 / (K * p) - 1) =
      (K * p * s₂) ^ (1 / (K * p) - 1) := by
    field_simp
  rw [h_c2] at hpow2
  have hterm2 := hr₂.hasDerivAt.mul hpow2
  have hsum := (hterm1.add hterm2).const_mul (-(1 / K))
  have h_fn :
      (fun x ↦ -(1 / K) *
        (deriv r₂ x * (K * p * x) ^ (1 / (K * p) + 1) +
          r₂ x * (K * p * x) ^ (1 / (K * p)))) = uzFromCanonical2 K p r₂ := by
    ext x; rw [uzFromCanonical2_def]
  have h_val :
      -(1 / K) *
        ((deriv (deriv r₂) s₂ * (K * p * s₂) ^ (1 / (K * p) + 1) +
            deriv r₂ s₂ * ((1 + K * p) * (K * p * s₂) ^ (1 / (K * p)))) +
          (deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) +
            r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) - 1))) =
      -(1 / K) *
        (deriv (deriv r₂) s₂ * (K * p * s₂) ^ (1 / (K * p) + 1) +
          (2 + K * p) * deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) +
          r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) - 1)) := by ring
  change HasDerivAt
    (fun x ↦ -(1 / K) *
      (deriv r₂ x * (K * p * x) ^ (1 / (K * p) + 1) +
        r₂ x * (K * p * x) ^ (1 / (K * p)))) _ s₂ at hsum
  rw [h_fn, h_val] at hsum
  exact hsum

private lemma continuousAt_canonicalS2 (K p z : ℝ) : ContinuousAt (canonicalS2 K p) z := by
  have hfn : canonicalS2 K p = fun z' ↦ (1 / (K * p)) * Real.exp (-p * z') := by
    ext z'; rw [canonicalS2_def]
  rw [hfn]
  exact ((by fun_prop : Continuous fun z' ↦ (1 / (K * p)) * Real.exp (-p * z'))).continuousAt

private lemma hasDerivAt_canonicalS2' (K p z : ℝ) :
    HasDerivAt (canonicalS2 K p) (-p * canonicalS2 K p z) z := by
  have hfn : canonicalS2 K p = fun z' ↦ (1 / (K * p)) * Real.exp (-p * z') := by
    ext z'; rw [canonicalS2_def]
  have hlin : HasDerivAt (fun z' : ℝ ↦ -p * z') (-p) z := by
    simpa using (hasDerivAt_id z).const_mul (-p)
  have hexp := hlin.exp.const_mul (1 / (K * p))
  rw [← hfn] at hexp
  convert hexp using 1
  rw [canonicalS2_def]; ring

private lemma deriv2_uFromCanonical2_comp_canonicalS2_local {K p : ℝ} {r₂ : ℝ → ℝ} (z : ℝ)
    (hr₂_ev : ∀ᶠ s in nhds (canonicalS2 K p z), DifferentiableAt ℝ r₂ s)
    (hdr₂ : DifferentiableAt ℝ (deriv r₂) (canonicalS2 K p z))
    (hK : K ≠ 0) (hp : p ≠ 0) :
    deriv (deriv (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z'))) z =
      uzzFromCanonical2 K p r₂ (canonicalS2 K p z) := by
  have h1 : deriv (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z')) =ᶠ[nhds z]
      fun z' ↦ uzFromCanonical2 K p r₂ (canonicalS2 K p z') := by
    filter_upwards [(continuousAt_canonicalS2 K p z).preimage_mem_nhds hr₂_ev] with z' hz'
    exact deriv_uFromCanonical2_comp_canonicalS2 z' hz' hK hp
  rw [h1.deriv_eq]
  let s₂ := canonicalS2 K p z
  have hs : 0 < K * p * s₂ := mul_canonicalS2_pos z hK hp
  have hcomp := (hasDerivAt_uzFromCanonical2' hr₂_ev.self_of_nhds hdr₂ hK hp hs).comp z
    (hasDerivAt_canonicalS2' K p z)
  change HasDerivAt (fun z' ↦ uzFromCanonical2 K p r₂ (canonicalS2 K p z')) _ z at hcomp
  rw [hcomp.deriv, uzzFromCanonical2_def]
  have h_pow2 : (K * p * s₂) ^ (1 / (K * p) + 2) =
      (K * p * s₂) ^ (1 / (K * p) + 1) * (K * p * s₂) := by
    have h_add : 1 / (K * p) + 2 = (1 / (K * p) + 1) + 1 := by ring
    rw [h_add, Real.rpow_add hs, Real.rpow_one]
  have h_pow1 : (K * p * s₂) ^ (1 / (K * p) + 1) =
      (K * p * s₂) ^ (1 / (K * p)) * (K * p * s₂) := by
    rw [Real.rpow_add hs, Real.rpow_one]
  have h_pow0 : (K * p * s₂) ^ (1 / (K * p) - 1) * (K * p * s₂) =
      (K * p * s₂) ^ (1 / (K * p)) := by
    rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
  rw [h_pow2]
  nth_rw 3 [h_pow1]
  calc
    -(1 / K) *
        (deriv (deriv r₂) s₂ * (K * p * s₂) ^ (1 / (K * p) + 1) +
          (2 + K * p) * deriv r₂ s₂ * (K * p * s₂) ^ (1 / (K * p)) +
          r₂ s₂ * (K * p * s₂) ^ (1 / (K * p) - 1)) * (-p * s₂)
        = (1 / K ^ 2) *
          (deriv (deriv r₂) s₂ * ((K * p * s₂) ^ (1 / (K * p) + 1) * (K * p * s₂)) +
            (2 + K * p) * deriv r₂ s₂ * ((K * p * s₂) ^ (1 / (K * p)) * (K * p * s₂)) +
            r₂ s₂ * ((K * p * s₂) ^ (1 / (K * p) - 1) * (K * p * s₂))) := by
          field_simp
    _ = (1 / K ^ 2) *
          (deriv (deriv r₂) s₂ * ((K * p * s₂) ^ (1 / (K * p) + 1) * (K * p * s₂)) +
            (2 + K * p) * deriv r₂ s₂ * ((K * p * s₂) ^ (1 / (K * p)) * (K * p * s₂)) +
            r₂ s₂ * (K * p * s₂) ^ (1 / (K * p))) := by
          rw [h_pow0]

private lemma invariantW_uFromCanonical2_comp_canonicalS2_local {K p : ℝ} {r₂ : ℝ → ℝ} (z : ℝ)
    (hr₂_ev : ∀ᶠ s in nhds (canonicalS2 K p z), DifferentiableAt ℝ r₂ s)
    (hdr₂ : DifferentiableAt ℝ (deriv r₂) (canonicalS2 K p z))
    (hr₂_pos : 0 < r₂ (canonicalS2 K p z)) (hK : K ≠ 0) (hp : p ≠ 0) :
    invariantW K p (uFromCanonical2 K p r₂ (canonicalS2 K p z))
      (deriv (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z')) z)
      (deriv (deriv (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z'))) z) =
      canonicalW K p (r₂ (canonicalS2 K p z)) (deriv (deriv r₂) (canonicalS2 K p z)) := by
  rw [deriv_uFromCanonical2_comp_canonicalS2 z hr₂_ev.self_of_nhds hK hp,
    deriv2_uFromCanonical2_comp_canonicalS2_local z hr₂_ev hdr₂ hK hp]
  exact invariantW_uFromCanonical2_eq_canonicalW hr₂_pos (mul_canonicalS2_pos z hK hp) hK hp

private lemma invariantR2_generalisedTransformedCurve_local {K p ε : ℝ} (u : ℝ → ℝ) (w : ℝ)
    (hK : K ≠ 0) (hp : p ≠ 0)
    (hden_inv : 0 < 1 + p * K * (-ε) * Real.exp (p * w)) :
    let r₂ := fun s ↦ invariantR2 K (zFromS2 K p s) (u (zFromS2 K p s))
    generalisedTransformedCurve K p ε u w =
      uFromCanonical2 K p (fun s ↦ r₂ (s - ε)) (canonicalS2 K p w) := by
  intro r₂
  have hden_fwd :
      0 < 1 + p * K * ε * Real.exp (p * generalisedSymmetryZ K p (-ε) w) := by
    have heq := one_add_neg_exp_generalisedSymmetryZ (K := K) (p := p) (ε := -ε) (z := w)
      hp hden_inv
    rw [neg_neg] at heq
    rw [heq]
    exact one_div_pos.mpr hden_inv
  have hinv_z : generalisedSymmetryZ K p ε (generalisedSymmetryZ K p (-ε) w) = w := by
    have h := generalisedSymmetryZ_neg_self (K := K) (p := p) (ε := -ε) (z := w) hp hden_inv
    rwa [neg_neg] at h
  have hr2_eq :
      invariantR2 K w (generalisedTransformedCurve K p ε u w) =
        r₂ (canonicalS2 K p w - ε) := by
    rw [generalisedTransformedCurve_def]
    calc
      invariantR2 K w (generalisedSymmetryU K p ε (generalisedSymmetryZ K p (-ε) w)
          (u (generalisedSymmetryZ K p (-ε) w)))
        = invariantR2 K (generalisedSymmetryZ K p ε (generalisedSymmetryZ K p (-ε) w))
            (generalisedSymmetryU K p ε (generalisedSymmetryZ K p (-ε) w)
              (u (generalisedSymmetryZ K p (-ε) w))) := by rw [hinv_z]
      _ = invariantR2 K (generalisedSymmetryZ K p (-ε) w)
            (u (generalisedSymmetryZ K p (-ε) w)) :=
          invariantR2_generalisedSymmetry hK hp hden_fwd
      _ = r₂ (canonicalS2 K p (generalisedSymmetryZ K p (-ε) w)) := by
          dsimp only [r₂]
          rw [zFromS2_canonicalS2 _ hK hp]
      _ = r₂ (canonicalS2 K p w - ε) := by
          rw [canonicalS2_generalisedSymmetryZ hK hp hden_inv]
          ring_nf
  rw [uFromCanonical2_canonicalS2 (fun s ↦ r₂ (s - ε)) w hK hp, ← hr2_eq, invariantR2_def,
    mul_assoc, ← Real.exp_add]
  have h0 : w / K + -(1 / K) * w = 0 := by ring
  rw [h0, Real.exp_zero, mul_one]

private lemma r2_contDiffAt2 {K p z : ℝ} {u : ℝ → ℝ}
    (hK : K ≠ 0) (hp : p ≠ 0) (hu_cd : ContDiffAt ℝ 2 u z) :
    let r₂ := fun s ↦ invariantR2 K (zFromS2 K p s) (u (zFromS2 K p s))
    ContDiffAt ℝ 2 r₂ (canonicalS2 K p z) := by
  intro r₂
  set s₀ := canonicalS2 K p z
  have hs₀_pos : 0 < K * p * s₀ := mul_canonicalS2_pos z hK hp
  have hz_fn : zFromS2 K p = fun s ↦ -(1 / p) * Real.log (K * p * s) := by
    ext s; rw [zFromS2_def]
  have hz_cd : ContDiffAt ℝ 2 (zFromS2 K p) s₀ := by
    rw [hz_fn]
    exact contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).log hs₀_pos.ne')
  have hu_at : ContDiffAt ℝ 2 u (zFromS2 K p s₀) := by
    rwa [zFromS2_canonicalS2 z hK hp]
  have huz_cd : ContDiffAt ℝ 2 (fun s ↦ u (zFromS2 K p s)) s₀ := hu_at.comp s₀ hz_cd
  have hexp_cd : ContDiffAt ℝ 2 (fun s ↦ Real.exp (zFromS2 K p s / K)) s₀ :=
    (hz_cd.div_const K).exp
  have hr2_fn : r₂ = fun s ↦ u (zFromS2 K p s) * Real.exp (zFromS2 K p s / K) := by
    ext s; dsimp only [r₂]; rw [invariantR2_def]
  rw [hr2_fn]
  exact huz_cd.mul hexp_cd

private lemma r2_diff_data {K p ε z : ℝ} {u : ℝ → ℝ}
    (hK : K ≠ 0) (hp : p ≠ 0) (hden : 0 < 1 + p * K * ε * Real.exp (p * z))
    (hu_cd : ContDiffAt ℝ 2 u z) :
    let r₂ : ℝ → ℝ := fun s ↦ invariantR2 K (zFromS2 K p s) (u (zFromS2 K p s))
    let r₂Hat : ℝ → ℝ := fun s ↦ r₂ (s - ε)
    let zHat := generalisedSymmetryZ K p ε z
    (∀ᶠ s in nhds (canonicalS2 K p z), DifferentiableAt ℝ r₂ s) ∧
      DifferentiableAt ℝ (deriv r₂) (canonicalS2 K p z) ∧
      (∀ᶠ s in nhds (canonicalS2 K p zHat), DifferentiableAt ℝ r₂Hat s) ∧
      DifferentiableAt ℝ (deriv r₂Hat) (canonicalS2 K p zHat) := by
  intro r₂ r₂Hat zHat
  have hr2_cd : ContDiffAt ℝ 2 r₂ (canonicalS2 K p z) := r2_contDiffAt2 hK hp hu_cd
  obtain ⟨U, hU_mem, hU_cd⟩ := hr2_cd.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hs₀_V⟩ := mem_nhds_iff.mp hU_mem
  have hr2_ev : ∀ᶠ s in nhds (canonicalS2 K p z), DifferentiableAt ℝ r₂ s := by
    filter_upwards [hV_open.mem_nhds hs₀_V] with s hs
    exact ((hU_cd.mono hVU).differentiableOn (by norm_num) s hs).differentiableAt
      (hV_open.mem_nhds hs)
  have hdr2 : DifferentiableAt ℝ (deriv r₂) (canonicalS2 K p z) := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ r₂) (canonicalS2 K p z) :=
      (hr2_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h2 : DifferentiableAt ℝ (fun s ↦ fderiv ℝ r₂ s 1) (canonicalS2 K p z) :=
      h1.clm_apply (differentiableAt_const (1 : ℝ))
    simpa only [fderiv_apply_one_eq_deriv] using h2
  have hsHat_sub : canonicalS2 K p zHat - ε = canonicalS2 K p z := by
    dsimp only [zHat]
    rw [canonicalS2_generalisedSymmetryZ hK hp hden]
    ring
  have hr2Hat_ev : ∀ᶠ s in nhds (canonicalS2 K p zHat), DifferentiableAt ℝ r₂Hat s := by
    have h_tend :
        Filter.Tendsto (fun s : ℝ ↦ s - ε) (nhds (canonicalS2 K p zHat))
          (nhds (canonicalS2 K p z)) := by
      rw [← hsHat_sub]
      exact (continuous_sub_right ε).continuousAt
    filter_upwards [h_tend.eventually hr2_ev] with s hs
    exact hs.comp s ((hasDerivAt_id s).sub_const ε).differentiableAt
  have hdr2Hat_fn : deriv r₂Hat = fun s ↦ deriv r₂ (s - ε) := by
    ext s
    exact deriv_comp_sub_const r₂ ε s
  have hdr2Hat : DifferentiableAt ℝ (deriv r₂Hat) (canonicalS2 K p zHat) := by
    rw [hdr2Hat_fn]
    have hdr2_sub : DifferentiableAt ℝ (deriv r₂) (canonicalS2 K p zHat - ε) := by
      rwa [hsHat_sub]
    exact hdr2_sub.comp (canonicalS2 K p zHat)
      ((hasDerivAt_id (canonicalS2 K p zHat)).sub_const ε).differentiableAt
  exact ⟨hr2_ev, hdr2, hr2Hat_ev, hdr2Hat⟩

/-- **Pointwise invariance of $r_1$ along any $C^2$ positive curve transformed by
$\Gamma_{\epsilon}^{G}$**: whenever $K \neq 0$, $p \neq 0$, $1 + pK\epsilon\exp(pz) > 0$,
$u(z) > 0$, and $u$ is $C^2$ at $z$, the transformed curve $\hat{u}$ evaluates $r_1$ at
$\hat{z} = \Gamma_\epsilon^G(z)$ to the exact value $r_1(u(z), u'(z))$. -/
theorem invariantR1_generalisedTransformedCurve {K p ε z : ℝ} {u : ℝ → ℝ}
    (hK : K ≠ 0) (hp : p ≠ 0) (hden : 0 < 1 + p * K * ε * Real.exp (p * z))
    (hu_pos : 0 < u z) (hu_cd : ContDiffAt ℝ 2 u z) :
    let zHat := generalisedSymmetryZ K p ε z
    let uHat := generalisedTransformedCurve K p ε u
    invariantR1 K p (uHat zHat) (deriv uHat zHat) = invariantR1 K p (u z) (deriv u z) := by
  intro zHat uHat
  let r₂ : ℝ → ℝ := fun s ↦ invariantR2 K (zFromS2 K p s) (u (zFromS2 K p s))
  let r₂Hat : ℝ → ℝ := fun s ↦ r₂ (s - ε)
  obtain ⟨hr2_ev, _, hr2Hat_ev, _⟩ := r2_diff_data hK hp hden hu_cd
  have hsHat_sub : canonicalS2 K p zHat - ε = canonicalS2 K p z := by
    dsimp only [zHat]; rw [canonicalS2_generalisedSymmetryZ hK hp hden]; ring
  have hu_fn : (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z')) = u := by
    ext z'
    rw [uFromCanonical2_canonicalS2 r₂ z' hK hp]
    dsimp only [r₂]
    rw [zFromS2_canonicalS2 z' hK hp, invariantR2_def, mul_assoc, ← Real.exp_add]
    have h0 : z' / K + -(1 / K) * z' = 0 := by ring
    rw [h0, Real.exp_zero, mul_one]
  have hden_inv_at : 0 < 1 + p * K * (-ε) * Real.exp (p * zHat) := by
    dsimp only [zHat]
    rw [one_add_neg_exp_generalisedSymmetryZ hp hden]
    exact one_div_pos.mpr hden
  have hden_inv_ev : ∀ᶠ w in nhds zHat, 0 < 1 + p * K * (-ε) * Real.exp (p * w) :=
    ((by fun_prop : Continuous fun w ↦ 1 + p * K * (-ε) * Real.exp (p * w)).tendsto
      zHat).eventually (lt_mem_nhds hden_inv_at)
  have huHat_ev : uHat =ᶠ[nhds zHat] fun w ↦ uFromCanonical2 K p r₂Hat (canonicalS2 K p w) :=
    hden_inv_ev.mono fun w hw ↦ invariantR2_generalisedTransformedCurve_local u w hK hp hw
  have hr2_pos : 0 < r₂ (canonicalS2 K p z) := by
    dsimp only [r₂]
    rw [zFromS2_canonicalS2 z hK hp, invariantR2_def]
    exact mul_pos hu_pos (Real.exp_pos _)
  have hr2Hat_pos : 0 < r₂Hat (canonicalS2 K p zHat) := by
    dsimp only [r₂Hat]
    rwa [hsHat_sub]
  have hr1_u :
      invariantR1 K p (u z) (deriv u z) =
        canonicalV K p (r₂ (canonicalS2 K p z)) (deriv r₂ (canonicalS2 K p z)) := by
    have h1 := invariantR1_uFromCanonical2_comp_canonicalS2 z hr2_ev.self_of_nhds hr2_pos hK hp
    have hu_val : uFromCanonical2 K p r₂ (canonicalS2 K p z) = u z := congrFun hu_fn z
    have hdu_val : deriv (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z')) z = deriv u z := by
      rw [hu_fn]
    rwa [hu_val, hdu_val] at h1
  have hr1_uHat :
      invariantR1 K p (uHat zHat) (deriv uHat zHat) =
        canonicalV K p (r₂Hat (canonicalS2 K p zHat)) (deriv r₂Hat (canonicalS2 K p zHat)) := by
    have h1 := invariantR1_uFromCanonical2_comp_canonicalS2 zHat hr2Hat_ev.self_of_nhds
      hr2Hat_pos hK hp
    have huHat_val : uHat zHat = uFromCanonical2 K p r₂Hat (canonicalS2 K p zHat) :=
      huHat_ev.self_of_nhds
    have hduHat_val :
        deriv uHat zHat = deriv (fun w ↦ uFromCanonical2 K p r₂Hat (canonicalS2 K p w)) zHat :=
      huHat_ev.deriv_eq
    rw [huHat_val, hduHat_val]
    exact h1
  have hdr2Hat_val : deriv r₂Hat (canonicalS2 K p zHat) = deriv r₂ (canonicalS2 K p z) := by
    have hdr2_fn : deriv r₂Hat = fun s ↦ deriv r₂ (s - ε) := by
      ext s; exact deriv_comp_sub_const r₂ ε s
    rw [hdr2_fn]
    dsimp only
    rw [hsHat_sub]
  have hr2Hat_val : r₂Hat (canonicalS2 K p zHat) = r₂ (canonicalS2 K p z) := by
    dsimp only [r₂Hat]; rw [hsHat_sub]
  rw [hr1_uHat, hr1_u, hr2Hat_val, hdr2Hat_val]

/-- **Pointwise invariance of $w$ along any $C^2$ positive curve transformed by
$\Gamma_{\epsilon}^{G}$**: whenever $K \neq 0$, $p \neq 0$, $1 + pK\epsilon\exp(pz) > 0$,
$u(z) > 0$, and $u$ is $C^2$ at $z$, the transformed curve $\hat{u}$ evaluates $w$ at
$\hat{z} = \Gamma_\epsilon^G(z)$ to the exact value $w(u(z), u'(z), u''(z))$. -/
theorem invariantW_generalisedTransformedCurve {K p ε z : ℝ} {u : ℝ → ℝ}
    (hK : K ≠ 0) (hp : p ≠ 0) (hden : 0 < 1 + p * K * ε * Real.exp (p * z))
    (hu_pos : 0 < u z) (hu_cd : ContDiffAt ℝ 2 u z) :
    let zHat := generalisedSymmetryZ K p ε z
    let uHat := generalisedTransformedCurve K p ε u
    invariantW K p (uHat zHat) (deriv uHat zHat) (deriv (deriv uHat) zHat) =
      invariantW K p (u z) (deriv u z) (deriv (deriv u) z) := by
  intro zHat uHat
  let r₂ : ℝ → ℝ := fun s ↦ invariantR2 K (zFromS2 K p s) (u (zFromS2 K p s))
  let r₂Hat : ℝ → ℝ := fun s ↦ r₂ (s - ε)
  obtain ⟨hr2_ev, hdr2, hr2Hat_ev, hdr2Hat⟩ := r2_diff_data hK hp hden hu_cd
  have hsHat_sub : canonicalS2 K p zHat - ε = canonicalS2 K p z := by
    dsimp only [zHat]; rw [canonicalS2_generalisedSymmetryZ hK hp hden]; ring
  have hu_fn : (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z')) = u := by
    ext z'
    rw [uFromCanonical2_canonicalS2 r₂ z' hK hp]
    dsimp only [r₂]
    rw [zFromS2_canonicalS2 z' hK hp, invariantR2_def, mul_assoc, ← Real.exp_add]
    have h0 : z' / K + -(1 / K) * z' = 0 := by ring
    rw [h0, Real.exp_zero, mul_one]
  have hden_inv_at : 0 < 1 + p * K * (-ε) * Real.exp (p * zHat) := by
    dsimp only [zHat]
    rw [one_add_neg_exp_generalisedSymmetryZ hp hden]
    exact one_div_pos.mpr hden
  have hden_inv_ev : ∀ᶠ w in nhds zHat, 0 < 1 + p * K * (-ε) * Real.exp (p * w) :=
    ((by fun_prop : Continuous fun w ↦ 1 + p * K * (-ε) * Real.exp (p * w)).tendsto
      zHat).eventually (lt_mem_nhds hden_inv_at)
  have huHat_ev : uHat =ᶠ[nhds zHat] fun w ↦ uFromCanonical2 K p r₂Hat (canonicalS2 K p w) :=
    hden_inv_ev.mono fun w hw ↦ invariantR2_generalisedTransformedCurve_local u w hK hp hw
  have hduHat_ev :
      deriv uHat =ᶠ[nhds zHat]
        fun w ↦ deriv (fun w' ↦ uFromCanonical2 K p r₂Hat (canonicalS2 K p w')) w := by
    obtain ⟨W, hW_sub, hW_open, hzHat_W⟩ := mem_nhds_iff.mp huHat_ev
    filter_upwards [hW_open.mem_nhds hzHat_W] with w hw
    have hw_ev : uHat =ᶠ[nhds w]
        fun w' ↦ uFromCanonical2 K p r₂Hat (canonicalS2 K p w') :=
      Filter.eventually_of_mem (hW_open.mem_nhds hw) fun y hy ↦ hW_sub hy
    exact hw_ev.deriv_eq
  have hr2_pos : 0 < r₂ (canonicalS2 K p z) := by
    dsimp only [r₂]
    rw [zFromS2_canonicalS2 z hK hp, invariantR2_def]
    exact mul_pos hu_pos (Real.exp_pos _)
  have hr2Hat_pos : 0 < r₂Hat (canonicalS2 K p zHat) := by
    dsimp only [r₂Hat]
    rwa [hsHat_sub]
  have hW_u :
      invariantW K p (u z) (deriv u z) (deriv (deriv u) z) =
        canonicalW K p (r₂ (canonicalS2 K p z)) (deriv (deriv r₂) (canonicalS2 K p z)) := by
    have h1 := invariantW_uFromCanonical2_comp_canonicalS2_local z hr2_ev hdr2 hr2_pos hK hp
    have hu_val : uFromCanonical2 K p r₂ (canonicalS2 K p z) = u z := congrFun hu_fn z
    have hdu_val : deriv (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z')) z = deriv u z := by
      rw [hu_fn]
    have hd2u_val :
        deriv (deriv (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z'))) z =
          deriv (deriv u) z := by
      rw [hu_fn]
    rwa [hu_val, hdu_val, hd2u_val] at h1
  have hW_uHat :
      invariantW K p (uHat zHat) (deriv uHat zHat) (deriv (deriv uHat) zHat) =
        canonicalW K p (r₂Hat (canonicalS2 K p zHat))
          (deriv (deriv r₂Hat) (canonicalS2 K p zHat)) := by
    have h1 := invariantW_uFromCanonical2_comp_canonicalS2_local zHat hr2Hat_ev hdr2Hat
      hr2Hat_pos hK hp
    have huHat_val : uHat zHat = uFromCanonical2 K p r₂Hat (canonicalS2 K p zHat) :=
      huHat_ev.self_of_nhds
    have hduHat_val :
        deriv uHat zHat = deriv (fun w ↦ uFromCanonical2 K p r₂Hat (canonicalS2 K p w)) zHat :=
      huHat_ev.deriv_eq
    have hd2uHat_val :
        deriv (deriv uHat) zHat =
          deriv (deriv (fun w ↦ uFromCanonical2 K p r₂Hat (canonicalS2 K p w))) zHat :=
      hduHat_ev.deriv_eq
    rw [huHat_val, hduHat_val, hd2uHat_val]
    exact h1
  have hd2r2Hat_val :
      deriv (deriv r₂Hat) (canonicalS2 K p zHat) = deriv (deriv r₂) (canonicalS2 K p z) := by
    have hdr2_fn : deriv r₂Hat = fun s ↦ deriv r₂ (s - ε) := by
      ext s; exact deriv_comp_sub_const r₂ ε s
    rw [hdr2_fn, deriv_comp_sub_const, hsHat_sub]
  have hr2Hat_val : r₂Hat (canonicalS2 K p zHat) = r₂ (canonicalS2 K p z) := by
    dsimp only [r₂Hat]; rw [hsHat_sub]
  rw [hW_uHat, hW_u, hr2Hat_val, hd2r2Hat_val]

/-- **Equivalence of ODE satisfaction under the finite generalised symmetry
$\Gamma_{\epsilon}^{G}$**: whenever $K \neq 0$, $p \neq 0$, $1 + pK\epsilon\exp(pz) > 0$,
$u(z) > 0$, and $u$ is $C^2$ at $z$, the transformed curve
$\hat{u} = \mathrm{generalisedTransformedCurve}(K, p, \epsilon, u)$ satisfies
`SatisfiesAutonomousClassAt K p F_zG` at $\hat{z} = \Gamma_\epsilon^G(z)$ if and only if $u$
satisfies it at $z$. -/
theorem satisfiesAutonomousClassAt_generalisedTransformedCurve_iff
    {K p ε z : ℝ} {F_zG u : ℝ → ℝ}
    (hK : K ≠ 0) (hp : p ≠ 0) (hden : 0 < 1 + p * K * ε * Real.exp (p * z))
    (hu_pos : 0 < u z) (hu_cd : ContDiffAt ℝ 2 u z) :
    SatisfiesAutonomousClassAt K p F_zG (generalisedTransformedCurve K p ε u)
        (generalisedSymmetryZ K p ε z) ↔
      SatisfiesAutonomousClassAt K p F_zG u z := by
  set zHat := generalisedSymmetryZ K p ε z
  set uHat := generalisedTransformedCurve K p ε u
  have huHat_val : uHat zHat = generalisedSymmetryU K p ε z (u z) := by
    dsimp only [zHat, uHat]
    rw [generalisedTransformedCurve_def, generalisedSymmetryZ_neg_self hp hden]
  have huHat_pos : 0 < uHat zHat := by
    rw [huHat_val, generalisedSymmetryU_def]
    exact mul_pos hu_pos (Real.rpow_pos_of_pos hden _)
  rw [satisfiesAutonomousClassAt_iff_invariantW_eq F_zG uHat zHat huHat_pos,
    satisfiesAutonomousClassAt_iff_invariantW_eq F_zG u z hu_pos,
    invariantR1_generalisedTransformedCurve hK hp hden hu_pos hu_cd,
    invariantW_generalisedTransformedCurve hK hp hden hu_pos hu_cd]

/-- Forward invariance under the finite generalised symmetry $\Gamma_{\epsilon}^{G}$: any $C^2$
positive solution $u$ of the autonomous ODE class at $z$ maps under $\Gamma_{\epsilon}^{G}$ to a
solution $\hat{u}$ at $\hat{z} = \Gamma_\epsilon^G(z)$ whenever $1 + pK\epsilon\exp(pz) > 0$. -/
theorem satisfiesAutonomousClassAt_comp_generalised
    {K p ε z : ℝ} {F_zG u : ℝ → ℝ}
    (hK : K ≠ 0) (hp : p ≠ 0) (hden : 0 < 1 + p * K * ε * Real.exp (p * z))
    (hu_pos : 0 < u z) (hu_cd : ContDiffAt ℝ 2 u z)
    (hsol : SatisfiesAutonomousClassAt K p F_zG u z) :
    SatisfiesAutonomousClassAt K p F_zG (generalisedTransformedCurve K p ε u)
      (generalisedSymmetryZ K p ε z) :=
  (satisfiesAutonomousClassAt_generalisedTransformedCurve_iff
    hK hp hden hu_pos hu_cd).mpr hsol

/-! ### 3. Figure 1 Concrete Fisher--KPP Parameter Verification and Non-Vacuity Witness -/

/-- For the Fisher--KPP parameters $p = 1 / \sqrt{6}$ and $K = \sqrt{3 / 2}$, their product is
$pK = 1 / 2$. -/
theorem fisherKPP_p_mul_K :
    (1 / Real.sqrt 6) * Real.sqrt (3 / 2) = 1 / 2 := by
  have h6 : (6 : ℝ) = 2 ^ 2 * (3 / 2) := by norm_num
  have hsqrt6 : Real.sqrt 6 = 2 * Real.sqrt (3 / 2) := by
    rw [h6, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hne : Real.sqrt (3 / 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2)).ne'
  rw [hsqrt6]
  field_simp

/-- For the Fisher--KPP parameters $K = \sqrt{3 / 2}$, $p = 1 / \sqrt{6}$, and positive root
$\omega = \sqrt{2 / 3}$, the carrying capacity $(K\omega)^{-1/(Kp)}$ equals $1$. -/
theorem fisherKPP_carryingCapacity :
    carryingCapacity (Real.sqrt (3 / 2)) (1 / Real.sqrt 6) (Real.sqrt (2 / 3)) = 1 := by
  rw [carryingCapacity_def]
  have hKω : Real.sqrt (3 / 2) * Real.sqrt (2 / 3) = 1 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  rw [hKω, Real.one_rpow, div_one]

/-- Under the translation symmetry $\Gamma_{\epsilon}^{z}$ with $\epsilon = 2$ and initial
Fisher--KPP curve parameter $\Upsilon = 1 / 100$ ($0.01$), the transformed curve parameter is
$\hat{\Upsilon} = \frac{1}{100}\exp(-2 / \sqrt{6})$. -/
theorem fisherKPP_translationParamAction_panelA :
    translationParamAction (1 / Real.sqrt 6) 2 (1 / 100) =
      (1 / 100) * Real.exp (-2 / Real.sqrt 6) := by
  rw [translationParamAction_def]
  congr 2
  ring

theorem fisherKPP_translationParamAction_panelA_pos :
    0 < translationParamAction (1 / Real.sqrt 6) 2 (1 / 100) := by
  rw [fisherKPP_translationParamAction_panelA]
  exact mul_pos (by norm_num) (Real.exp_pos _)

/-- Under the generalised symmetry $\Gamma_{\epsilon}^{G}$ with
$K = \sqrt{3 / 2}$, $p = 1 / \sqrt{6}$, $\epsilon = 5 / 100$ ($0.05$), and initial curve parameter
$\Upsilon = 1 / 100$ ($0.01$), the transformed curve parameter is
$\hat{\Upsilon} = \Upsilon - pK\epsilon = -3 / 200$ ($-0.015$). -/
theorem fisherKPP_generalisedParamAction_panelB :
    generalisedParamAction (Real.sqrt (3 / 2)) (1 / Real.sqrt 6) (5 / 100) (1 / 100) =
      -3 / 200 := by
  rw [generalisedParamAction_def, fisherKPP_p_mul_K]
  norm_num

/-- Curve-level transformation under $\Gamma_{\epsilon}^{G}$ at $\epsilon = 5 / 100$ ($0.05$)
for the classical Fisher--KPP curve with initial parameter $\Upsilon = 1 / 100$ ($0.01$), mapping
the solution curve at every $z \in \mathbb{R}$ to the Fisher--KPP profile with negative parameter
$\hat{\Upsilon} = -3 / 200$ ($-0.015$). -/
theorem fisherKPP_generalisedSymmetry_panelB_curve (z : ℝ) :
    generalisedSymmetryU fisherK fisherP (5 / 100) z
        (analyticalSolution fisherK fisherP fisherOmega (1 / 100) z) =
      analyticalSolution fisherK fisherP fisherOmega (-3 / 200)
        (generalisedSymmetryZ fisherK fisherP (5 / 100) z) := by
  have hp : fisherP ≠ 0 := by
    rw [fisherP_def]
    positivity
  have hpk : fisherP * fisherK = 1 / 2 := by
    rw [mul_comm]
    exact fisherK_mul_fisherP
  have hden' : 0 < 1 + fisherP * fisherK * (5 / 100) * Real.exp (fisherP * z) := by
    rw [hpk]
    positivity
  have hUps : 0 < 1 + (1 / 100 : ℝ) * Real.exp (fisherP * z) := by
    positivity
  have hact : generalisedParamAction fisherK fisherP (5 / 100) (1 / 100) = -3 / 200 := by
    rw [generalisedParamAction_def, hpk]
    norm_num
  have h :=
    generalisedSymmetryU_analyticalSolution_eq (K := fisherK) (p := fisherP)
      (omega := fisherOmega) (Upsilon := 1 / 100) (ε := 5 / 100) (z := z) hp hden' hUps
  rwa [hact] at h

/-- At the caption's group parameter $\epsilon = 5 / 100$ ($\hat{\Upsilon} = -3 / 200$), the
transformed profile exceeds the carrying capacity $1$ already at $z = 0$
($u(0) = (200 / 197)^2 > 1$). -/
theorem fisherKPP_panelB_caption_at_zero_gt_one :
    1 < analyticalSolution fisherK fisherP fisherOmega (-3 / 200) 0 := by
  rw [analyticalSolution_fisher_eq, Real.rpow_two]
  norm_num

/-- At the caption's group parameter $\epsilon = 5 / 100$ ($\hat{\Upsilon} = -3 / 200$), the
denominator $1 - \frac{3}{200}\exp(z / \sqrt{6})$ vanishes at
$z_0 = \sqrt{6}\ln(200 / 3) \in (0, 20)$. -/
theorem fisherKPP_panelB_caption_singularity :
    ∃ z₀ ∈ Set.Ioo (0 : ℝ) 20, 1 + (-3 / 200 : ℝ) * Real.exp (fisherP * z₀) = 0 := by
  refine ⟨(1 / fisherP) * Real.log (200 / 3), ⟨?_, ?_⟩, ?_⟩
  · have hp : 0 < fisherP := by
      rw [fisherP_def]
      positivity
    have hlog : 0 < Real.log (200 / 3) := Real.log_pos (by norm_num)
    positivity
  · rw [fisherP_def, one_div_one_div]
    have h6 : Real.sqrt 6 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlog : Real.log (200 / 3) < 5 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have h5 : (5 / 2 : ℝ) ^ 5 ≤ Real.exp 5 := by
        calc
          (5 / 2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
          _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      norm_num at h5
      linarith
    have hlog_pos : 0 < Real.log (200 / 3) := Real.log_pos (by norm_num)
    nlinarith
  · have hp : fisherP ≠ 0 := by
      rw [fisherP_def]
      positivity
    have hmul : fisherP * ((1 / fisherP) * Real.log (200 / 3)) = Real.log (200 / 3) := by
      field_simp
    rw [hmul, Real.exp_log (by norm_num)]
    norm_num

/-- Under $\Gamma_{\epsilon}^{G}$ at $\epsilon = -5 / 100$ ($-0.05$, matching the plotted solid
light green curve in Panel (B) of Figure 1) for $K = \sqrt{3 / 2}$, $p = 1 / \sqrt{6}$, and
$\Upsilon = 1 / 100$, the transformed parameter is
$\hat{\Upsilon} = \Upsilon - pK\epsilon = 7 / 200$ ($0.035 > 0$). -/
theorem fisherKPP_generalisedParamAction_panelB_plotted :
    generalisedParamAction (Real.sqrt (3 / 2)) (1 / Real.sqrt 6) (-5 / 100) (1 / 100) =
      7 / 200 := by
  rw [generalisedParamAction_def, fisherKPP_p_mul_K]
  norm_num

/-- Curve-level transformation under $\Gamma_{\epsilon}^{G}$ at $\epsilon = -5 / 100$ ($-0.05$)
for the classical Fisher--KPP curve with initial parameter $\Upsilon = 1 / 100$ on the interval
$z < \sqrt{6}\ln 40$ (whose transformed image $\hat{z}$ covers $\mathbb{R} \supset [0, 20]$),
mapping the solution curve to the globally bounded light green Fisher--KPP front with
$\hat{\Upsilon} = 7 / 200$ ($0.035 > 0$). -/
theorem fisherKPP_generalisedSymmetry_panelB_plotted_curve (z : ℝ)
    (hz : z < Real.sqrt 6 * Real.log 40) :
    generalisedSymmetryU fisherK fisherP (-5 / 100) z
        (analyticalSolution fisherK fisherP fisherOmega (1 / 100) z) =
      analyticalSolution fisherK fisherP fisherOmega (7 / 200)
        (generalisedSymmetryZ fisherK fisherP (-5 / 100) z) := by
  have hp_pos : 0 < fisherP := by
    rw [fisherP_def]
    positivity
  have hpk : fisherP * fisherK = 1 / 2 := by
    rw [mul_comm]
    exact fisherK_mul_fisherP
  have harg : fisherP * z < Real.log 40 := by
    rw [fisherP_def]
    have hsqrt_pos : 0 < Real.sqrt 6 := by positivity
    rw [one_div_mul_eq_div, div_lt_iff₀ hsqrt_pos]
    linarith
  have hexp_lt : Real.exp (fisherP * z) < 40 := by
    calc
      Real.exp (fisherP * z) < Real.exp (Real.log 40) := Real.exp_lt_exp.mpr harg
      _ = 40 := Real.exp_log (by norm_num)
  have hden' : 0 < 1 + fisherP * fisherK * (-5 / 100) * Real.exp (fisherP * z) := by
    rw [hpk]
    linarith
  have hUps : 0 < 1 + (1 / 100 : ℝ) * Real.exp (fisherP * z) := by
    positivity
  have hact : generalisedParamAction fisherK fisherP (-5 / 100) (1 / 100) = 7 / 200 := by
    rw [generalisedParamAction_def, hpk]
    norm_num
  have h :=
    generalisedSymmetryU_analyticalSolution_eq (K := fisherK) (p := fisherP)
      (omega := fisherOmega) (Upsilon := 1 / 100) (ε := -5 / 100) (z := z) hp_pos.ne' hden' hUps
  rwa [hact] at h

/-- At $z = 0$, the plotted Panel (B) light green front with $\hat{\Upsilon} = 7 / 200$ lies
strictly in $(0, 1)$ and strictly below the untransformed dark green front with
$\Upsilon = 1 / 100$:
$0 < u_{7/200}(0) = (200 / 207)^2 < u_{1/100}(0) = (100 / 101)^2 < 1$. -/
theorem fisherKPP_panelB_plotted_at_zero_order :
    0 < analyticalSolution fisherK fisherP fisherOmega (7 / 200) 0 ∧
      analyticalSolution fisherK fisherP fisherOmega (7 / 200) 0 <
        analyticalSolution fisherK fisherP fisherOmega (1 / 100) 0 ∧
      analyticalSolution fisherK fisherP fisherOmega (1 / 100) 0 < 1 := by
  rw [analyticalSolution_fisher_eq, analyticalSolution_fisher_eq, Real.rpow_two, Real.rpow_two]
  norm_num

/-- Joint intended-domain non-vacuity witness: the classical Fisher--KPP travelling-wave model
($K = \sqrt{3/2}$, $p = 1/\sqrt{6}$, $\omega = \sqrt{2/3}$, $c = 5/\sqrt{6}$,
$F_{zG}(r_1) = 1$, $\Upsilon = 1/100$) simultaneously satisfies the positive parameter and root
conditions, prolongation invariance under $X_z$ and $X_G$, the autonomous second-order ODE class,
the reduced first-order canonical ODE, the reaction-diffusion PDE, the travelling-wave asymptotic
limits $1$ and $0$ with strict monotonicity, and both one-parameter Lie symmetry flow IVPs. -/
theorem intendedDomain_nonvacuity_witness :
    let u := analyticalSolution fisherK fisherP fisherOmega (1 / 100)
    0 < fisherK ∧ 0 < fisherP ∧ 0 < fisherOmega ∧ (0 : ℝ) < 1 / 100 ∧
      IsParameterRoot fisherK fisherP (fun _ ↦ 1) fisherOmega ∧
      (∀ z u' uz uzz, 0 < u' →
        prolongation2 translationGenerator
          (fun _ a b c ↦ invariantW fisherK fisherP a b c - 1) z u' uz uzz = 0) ∧
      (∀ z u' uz uzz, 0 < u' →
        prolongation2 (generalisedGenerator fisherK fisherP)
          (fun _ a b c ↦ invariantW fisherK fisherP a b c - 1) z u' uz uzz = 0) ∧
      SatisfiesAutonomousClass fisherK fisherP (fun _ ↦ 1) u Set.univ ∧
      (∀ z : ℝ,
        SatisfiesReducedFirstOrderODE fisherK fisherP (fun _ ↦ 1)
          (invariantR1 fisherK fisherP (u z) (deriv u z)) 0) ∧
      (∀ x t : ℝ,
        reactionDiffusionAdvectionPDE (fun _ ↦ 1) (fun _ ↦ 0) (fun v ↦ v * (1 - v))
          (fun x' t' ↦ u (x' - fisherSpeed * t')) x t) ∧
      Filter.Tendsto u Filter.atBot (nhds 1) ∧
      Filter.Tendsto u Filter.atTop (nhds 0) ∧
      StrictAnti u ∧
      (∀ z₀ u₀ : ℝ,
        SatisfiesFlowIVP translationGenerator z₀ u₀
          (fun ε ↦ translationSymmetryZ ε z₀) (fun ε ↦ translationSymmetryU ε u₀) Set.univ) ∧
      (∀ z₀ u₀ : ℝ,
        SatisfiesFlowIVP (generalisedGenerator fisherK fisherP) z₀ u₀
          (fun ε ↦ generalisedSymmetryZ fisherK fisherP ε z₀)
          (fun ε ↦ generalisedSymmetryU fisherK fisherP ε z₀ u₀)
          {ε | 0 < 1 + fisherP * fisherK * ε * Real.exp (fisherP * z₀)}) := by
  intro u
  have hK : 0 < fisherK := by
    rw [fisherK_def]
    positivity
  have hp : 0 < fisherP := by
    rw [fisherP_def]
    positivity
  have homega : 0 < fisherOmega := by
    rw [fisherOmega_def]
    positivity
  have hUps : (0 : ℝ) < 1 / 100 := by norm_num
  have hKomega : 0 < fisherK * fisherOmega := mul_pos hK homega
  have hKp : 0 < fisherK * fisherP + 1 := by linarith [mul_pos hK hp]
  have hroot : IsParameterRoot fisherK fisherP (fun _ ↦ 1) fisherOmega :=
    (isParameterRoot_const_iff hKp zero_le_one).mpr (Or.inl rdPositiveRoot_fisher.symm)
  refine ⟨hK, hp, homega, hUps, hroot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z u' uz uzz hu'
    exact prolongation2_autonomousClass_eq_zero_translation
      (differentiableAt_const (1 : ℝ)) hu'
  · intro z u' uz uzz hu'
    exact prolongation2_autonomousClass_eq_zero_generalised
      (differentiableAt_const (1 : ℝ)) hK.ne' hu'
  · exact satisfiesAutonomousClass_analyticalSolution_univ hroot hKomega hp.ne' hUps.le
  · intro z
    have hpos : 0 < 1 + (1 / 100 : ℝ) * Real.exp (fisherP * z) := by positivity
    rw [invariantR1_analyticalSolution hKomega hp.ne' hpos, satisfiesReducedFirstOrderODE_iff]
    linarith [eq_mul_sq_of_isParameterRoot hroot]
  · exact fun x t ↦ fisher_analyticalSolution_solves_pde (1 / 100) x t (by positivity)
  · have hbot := tendsto_analyticalSolution_atBot (K := fisherK) fisherOmega (1 / 100) hp
    rwa [carryingCapacity_fisher] at hbot
  · exact tendsto_analyticalSolution_atTop fisherOmega hK hp hUps
  · exact strictAnti_analyticalSolution hK hp homega hUps
  · intro z₀ u₀
    exact satisfiesFlowIVP_translationSymmetry z₀ u₀
  · intro z₀ u₀
    exact satisfiesFlowIVP_generalisedSymmetry hK.ne' hp.ne' (fun _ hε ↦ hε)

end Papers.arxiv_2310_08296
