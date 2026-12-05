module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Miodrag Mateljević,
   "Estimates of partial derivatives for harmonic functions on the unit disc", arXiv:2302.09623,
   https://arxiv.org/abs/2302.09623v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09623.HardyBoundaryRep
public import PaperLib.Analysis.HarmonicMapping.Elliptic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Integral Representations and Main $H^p$ / $h^p$ Derivative Theorems

This module proves Proposition 3.1, Lemma 2.1, Theorem 2.1, Corollary 2.2, and Theorem C from
Sections 2 and 3 of Adel Khalfallah and Miodrag Mateljević,
*Estimates of partial derivatives for harmonic functions on the unit disc* (`arXiv:2302.09623v1`):

* **Proposition 3.1** (`main.tex:574-587`): for
  absolutely continuous $F$ on $\mathbb{T}$ and $f = P[F]$, proves
  $f_z(z) = \frac{1}{2\pi i} \int_{\mathbb{T}} \frac{\dot{F}(w)}{w - z}\,|dw|$, the sign-repaired
  $f_{\bar{z}}(z) = -\frac{1}{2\pi i} \int_{\mathbb{T}} \frac{\dot{F}(w)}{\bar{w} - \bar{z}}\,|dw|$
  (together with `prop_integ_f_zbar_printed_sign_counterexample` refuting the omitted minus sign in
  `main.tex:582` on $F(w) = \bar{w}$ at $z = 0$), and the exact Riesz-projection identities
  $i z f_z(z) = P_+[\dot{F}](z)$ and $i z \overline{f_{\bar{z}}(z)} = P_+[\overline{\dot{F}}](z)$.
* **Lemma 2.1** (`main.tex:543-552`): for $1 \le p \le \infty$,
  $f_\theta = P[\dot{F}]$ on $\mathbb{D}$, $f_\theta \in h^p(\mathbb{D})$, and
  $\|f_\theta\|_p \le \|\dot{F}\|_{L^p}$ (with equality).
* **Theorem 2.1** (`main.tex:512-526`):
  (1) for $1 < p < \infty$, $f_z, \overline{f_{\bar{z}}} \in H^p(\mathbb{D})$ with universal
  bound $\max(\|f_z\|_p, \|\overline{f_{\bar{z}}}\|_p) \le A_p \|\dot{F}\|_{L^p}$;
  (2) for $p \in \{1, \infty\}$ (and more generally $1 \le p \le \infty$),
  $f_z, \overline{f_{\bar{z}}} \in H^p(\mathbb{D}) \iff H(\dot{F}) \in L^p(\mathbb{T})$, with
  $2 i z f_z(z) = P[\dot{F} + i H(\dot{F})](z)$ on $\mathbb{D}$.
* **Corollary 2.2** (`main.tex:557-565`): $r f_r \in h^p(\mathbb{D})$ for
  $1 < p < \infty$, and $r f_r \in h^p(\mathbb{D}) \iff H(\dot{F}) \in L^p(\mathbb{T})$ at
  $p \in \{1, \infty\}$.
* **Theorem C** (`main.tex:500-504`, citing Zhu and Chen--Ponnusamy--Wang): for
  $p \in [1, \infty]$ and $(K, K')$-elliptic $f = P[F]$ with absolutely continuous $F$ and
  $\dot{F} \in L^p(\mathbb{T})$, both $f_z$ and $\overline{f_{\bar{z}}}$ belong to
  $H^p(\mathbb{D})$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2302_09623

local instance instProbUnitCircleIRM :
    IsProbabilityMeasure Complex.unitCircleMeasure :=
  Complex.isProbabilityMeasure_unitCircleMeasure

/-! ### Basic properties of absolutely continuous boundary functions -/

/-- Every absolutely continuous boundary function $F$ on $\mathbb{T}$ is integrable with respect to
`Complex.unitCircleMeasure`. -/
theorem IsBoundaryAC.integrable_self {F : ℂ → ℂ} (hF : IsBoundaryAC F) :
    Integrable F Complex.unitCircleMeasure := by
  rw [isBoundaryAC_iff] at hF
  rw [Complex.integrable_unitCircleMeasure_iff]
  have hc : ContinuousOn (fun t : ℝ ↦ F (Complex.unitCircleParam t))
      (Icc 0 (2 * Real.pi)) := by
    simpa [Complex.unitCircleParam_def, uIcc_of_le Real.two_pi_pos.le] using hF.continuousOn
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- For every absolutely continuous boundary function $F$ on $\mathbb{T}$, its angular derivative
$\dot{F}$ is integrable on $\mathbb{T}$. -/
theorem IsBoundaryAC.integrable_boundaryAngularDeriv {F : ℂ → ℂ} (hF : IsBoundaryAC F) :
    Integrable (boundaryAngularDeriv F) Complex.unitCircleMeasure := by
  rw [isBoundaryAC_iff] at hF
  rw [Complex.integrable_unitCircleMeasure_iff]
  simp_rw [boundaryAngularDeriv_unitCircleParam]
  exact hF.integrableOn_deriv_Ioc

/-- The angular derivative $\dot{F}$ of any absolutely continuous boundary function $F : \mathbb{C}
\to \mathbb{C}$ has zero mean on $\mathbb{T}$. -/
theorem IsBoundaryAC.integral_boundaryAngularDeriv_eq_zero {F : ℂ → ℂ} (hF : IsBoundaryAC F) :
    ∫ w, boundaryAngularDeriv F w ∂Complex.unitCircleMeasure = 0 := by
  rw [isBoundaryAC_iff] at hF
  rw [Complex.integral_unitCircleMeasure_eq]
  simp_rw [boundaryAngularDeriv_unitCircleParam]
  rw [hF.integral_deriv_eq_sub_of_finiteDimensional]
  have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) := by
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_two_pi_mul_I]
    simp
  rw [h2pi, sub_self, smul_zero]

/-- Complex conjugation preserves `IsBoundaryAC`, with $\dot{(\bar{F})}(w) = \overline{\dot{F}(w)}$
everywhere. -/
theorem IsBoundaryAC.conj_comp {F : ℂ → ℂ} (hF : IsBoundaryAC F) :
    IsBoundaryAC (fun w ↦ conj (F w)) := by
  rw [isBoundaryAC_iff] at hF ⊢
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).lipschitzWith.comp_absolutelyContinuousOnInterval hF

theorem boundaryAngularDeriv_conj (F : ℂ → ℂ) (w : ℂ) :
    boundaryAngularDeriv (fun ζ ↦ conj (F ζ)) w = conj (boundaryAngularDeriv F w) := by
  rw [boundaryAngularDeriv_def, boundaryAngularDeriv_def]
  set g : ℝ → ℂ := fun t ↦ F (w * Complex.exp (Complex.I * (t : ℂ)))
  by_cases hd : DifferentiableAt ℝ g 0
  · exact (((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).comp_hasDerivAt 0 hd.hasDerivAt).deriv
  · have hdc : ¬ DifferentiableAt ℝ (fun t ↦ conj (g t)) 0 := fun h ↦ hd (by
      have hc : DifferentiableAt ℝ (conj : ℂ → ℂ) (conj (g 0)) :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt
      exact (hc.comp 0 h).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp))
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hdc, map_zero]

theorem complexPoissonIntegral_conj {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.complexPoissonIntegral (fun w ↦ conj (φ w)) z =
      conj (Complex.complexPoissonIntegral φ z) := by
  have hφc : Integrable (fun w ↦ conj (φ w)) Complex.unitCircleMeasure :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hφ
  rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hφc hz,
    complexPoissonIntegral_eq_integral_unitCircleMeasure hφ hz]
  have hint : Integrable (fun w ↦ (unitPoissonKernel (z * conj w) : ℂ) * φ w)
      Complex.unitCircleMeasure := by
    rw [integrable_unitCircleMeasure_iff_unitAddCircle]
    have hc := continuous_poissonKernel_toUnitCircle hz
    obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    have hg := integrable_unitCircleMeasure_iff_unitAddCircle.mp hφ
    refine (hg.norm.const_mul MK).mono'
      (((Complex.continuous_ofReal.comp hc).congr fun s ↦ by
          simp only [Function.comp_apply,
            unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)])
            |>.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ?_)
    rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s), norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _)
  have hcomm := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint).symm
  dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
  rw [hcomm]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ by simp)

/-! ### Proposition 3.1 (`\label{prop:integ}`, `main.tex:574-587`) -/

private lemma hasDerivAt_inv_one_sub_mul_exp_neg_I {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 - z * Complex.exp (-Complex.I * (u : ℂ)))⁻¹)
      (-(Complex.I * z * Complex.exp (-Complex.I * (t : ℂ)) /
        (1 - z * Complex.exp (-Complex.I * (t : ℂ))) ^ 2)) t := by
  have hne : 1 - z * Complex.exp (-Complex.I * (t : ℂ)) ≠ 0 := by
    intro h0
    have h1 : ‖z * Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
      rw [(sub_eq_zero.mp h0).symm, norm_one]
    have hexp : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
      rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-t)
    rw [norm_mul, hexp, mul_one] at h1
    exact (mem_ball_zero_iff.mp hz).ne h1
  have hlin : HasDerivAt (fun w : ℂ ↦ -Complex.I * w) (-Complex.I) (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul (-Complex.I)
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-Complex.I * w))
      (Complex.exp (-Complex.I * (t : ℂ)) * (-Complex.I)) (t : ℂ) :=
    (Complex.hasDerivAt_exp (-Complex.I * (t : ℂ))).comp (t : ℂ) hlin
  have hden : HasDerivAt (fun w : ℂ ↦ 1 - z * Complex.exp (-Complex.I * w))
      (-(z * (Complex.exp (-Complex.I * (t : ℂ)) * (-Complex.I)))) (t : ℂ) :=
    (hexp.const_mul z).const_sub (1 : ℂ)
  have hinv_c : HasDerivAt (fun w : ℂ ↦ (1 - z * Complex.exp (-Complex.I * w))⁻¹)
      (-(Complex.I * z * Complex.exp (-Complex.I * (t : ℂ)) /
        (1 - z * Complex.exp (-Complex.I * (t : ℂ))) ^ 2)) (t : ℂ) := by
    refine ((hasDerivAt_inv hne).comp (t : ℂ) hden).congr_deriv ?_
    field_simp [hne]
  exact hinv_c.comp_ofReal

private lemma absolutelyContinuousOnInterval_inv_one_sub_mul_exp_neg_I {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    AbsolutelyContinuousOnInterval
      (fun u : ℝ ↦ (1 - z * Complex.exp (-Complex.I * (u : ℂ)))⁻¹) 0 (2 * Real.pi) := by
  have hcd : ContDiff ℝ 1 (fun u : ℝ ↦ (1 - z * Complex.exp (-Complex.I * (u : ℂ)))⁻¹) := by
    refine ContDiff.inv ?_ fun u h0 ↦ ?_
    · exact contDiff_const.sub (contDiff_const.mul
        (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)))
    · have h1 : ‖z * Complex.exp (-Complex.I * (u : ℂ))‖ = 1 := by
        rw [(sub_eq_zero.mp h0).symm, norm_one]
      have hexp : ‖Complex.exp (-Complex.I * (u : ℂ))‖ = 1 := by
        rw [show -Complex.I * (u : ℂ) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I (-u)
      rw [norm_mul, hexp, mul_one] at h1
      exact (mem_ball_zero_iff.mp hz).ne h1
  exact hcd.contDiffOn.absolutelyContinuousOnInterval

private lemma integrable_rieszKernel_mul {φ : ℂ → ℂ} (hφ : Integrable φ Complex.unitCircleMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun w ↦ (1 - z * conj w)⁻¹ * φ w) Complex.unitCircleMeasure := by
  have hconj_cont : Continuous (conj : ℂ → ℂ) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous
  have hK : ContinuousOn (fun w : ℂ ↦ (1 - z * conj w)⁻¹) Complex.unitCircleSet := by
    rw [Complex.unitCircleSet_def]
    refine (continuousOn_const.sub
      (continuousOn_const.mul hconj_cont.continuousOn)).inv₀ fun w hw h0 ↦ ?_
    dsimp only [Pi.sub_apply, Pi.mul_apply] at h0
    have h1 : ‖z * conj w‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hw, mul_one] at h1
    exact (mem_ball_zero_iff.mp hz).ne h1
  obtain ⟨MK, hMK⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hK
  refine (hφ.norm.const_mul MK).mono'
    ((Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
      (hK.comp_continuous Complex.continuous_unitCircleParam
        Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable).mul
      hφ.aestronglyMeasurable) ?_
  filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hMK w hw) (norm_nonneg _)

private lemma planarWirtingerDeriv_conj_comp (g : ℂ → ℂ) (z : ℂ) :
    Complex.planarWirtingerDeriv (fun ζ ↦ conj (g ζ)) z =
      conj (Complex.planarWirtingerDerivBar g z) := by
  by_cases hg : DifferentiableAt ℝ g z
  · have hc : DifferentiableAt ℝ (conj : ℂ → ℂ) (g z) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt
    change Complex.planarWirtingerDeriv (conj ∘ g) z = _
    rw [Complex.planarWirtingerDeriv_comp hc hg,
      Complex.planarWirtingerDeriv_conj, Complex.planarWirtingerDerivBar_conj, zero_mul, zero_add,
      one_mul]
  · have hgc : ¬ DifferentiableAt ℝ (fun ζ ↦ conj (g ζ)) z := fun h ↦ hg (by
      have hc : DifferentiableAt ℝ (conj : ℂ → ℂ) (conj (g z)) :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt
      exact (hc.comp z h).congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ by simp))
    simp [Complex.planarWirtingerDeriv_eq_fderiv, Complex.planarWirtingerDerivBar_eq_fderiv,
      fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hgc]

/-- **Proposition 3.1** (`main.tex:574-587`): if $F$ is
absolutely continuous on $\mathbb{T}$ and $f = P[F]$, then for every $z \in \mathbb{D}$
(recalling $|dw| = 2\pi\,d\mu(w)$ so $\frac{1}{2\pi i}\int_{\mathbb{T}} \cdots |dw| =
\frac{1}{i} \int_{\mathbb{T}} \cdots d\mu(w)$):
1. $f_z(z) = \frac{1}{i} \int_{\mathbb{T}} \frac{\dot{F}(w)}{w - z}\,d\mu(w)$,
2. $f_{\bar{z}}(z) = -\frac{1}{i} \int_{\mathbb{T}} \frac{\dot{F}(w)}{\bar{w} - \bar{z}}\,d\mu(w)$
   (repairing the omitted minus sign in `main.tex:582`),
3. $i z f_z(z) = P_+[\dot{F}](z)$, and
4. $i z \overline{f_{\bar{z}}(z)} = P_+[\overline{\dot{F}}](z)$. -/
theorem prop_integral_rep_partials {F : ℂ → ℂ} (hF : IsBoundaryAC F) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    let f : ℂ → ℂ := Complex.complexPoissonIntegral F
    Complex.planarWirtingerDeriv f z =
        Complex.I⁻¹ * ∫ w, boundaryAngularDeriv F w / (w - z) ∂Complex.unitCircleMeasure ∧
      Complex.planarWirtingerDerivBar f z =
        -(Complex.I⁻¹ * ∫ w, boundaryAngularDeriv F w / (conj w - conj z)
          ∂Complex.unitCircleMeasure) ∧
      Complex.I * z * Complex.planarWirtingerDeriv f z =
        boundaryRieszProj (boundaryAngularDeriv F) z ∧
      Complex.I * z * conj (Complex.planarWirtingerDerivBar f z) =
        boundaryRieszProj (fun w ↦ conj (boundaryAngularDeriv F w)) z := by
  intro f
  have hconj_cont : Continuous (conj : ℂ → ℂ) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous
  have hfz_core : ∀ {G : ℂ → ℂ}, IsBoundaryAC G →
      Complex.I * z * Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G) z =
        boundaryRieszProj (boundaryAngularDeriv G) z ∧
      Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G) z =
        Complex.I⁻¹ * ∫ w, boundaryAngularDeriv G w / (w - z) ∂Complex.unitCircleMeasure := by
    intro G hG
    let γ : ℝ → ℂ := fun t ↦ G (Complex.exp (Complex.I * (t : ℂ)))
    let g : ℝ → ℂ := fun t ↦ (1 - z * Complex.exp (-Complex.I * (t : ℂ)))⁻¹
    let g' : ℝ → ℂ := fun t ↦
      -(Complex.I * z * Complex.exp (-Complex.I * (t : ℂ)) /
        (1 - z * Complex.exp (-Complex.I * (t : ℂ))) ^ 2)
    have hγ_ac : AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) := isBoundaryAC_iff.mp hG
    have hg_ac := absolutelyContinuousOnInterval_inv_one_sub_mul_exp_neg_I hz
    have hγ_ae : ∀ᵐ t, t ∈ uIoc 0 (2 * Real.pi) → HasDerivAt γ (deriv γ t) t := by
      filter_upwards [hγ_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
      exact (ht (uIoc_subset_uIcc hmem)).hasDerivAt
    have hg_ae : ∀ᵐ t, t ∈ uIoc 0 (2 * Real.pi) → HasDerivAt g (g' t) t :=
      Eventually.of_forall fun t _ ↦ hasDerivAt_inv_one_sub_mul_exp_neg_I hz t
    have hibp := hγ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg_ac hγ_ae hg_ae
    have hbdy : γ (2 * Real.pi) * g (2 * Real.pi) - γ 0 * g 0 = 0 := by
      have he1 : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.exp_two_pi_mul_I
      have he2 : Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        rw [show -Complex.I * ((2 * Real.pi : ℝ) : ℂ) = -((2 * Real.pi : ℂ) * Complex.I) by
          push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
      dsimp only [γ, g]
      rw [he1, he2]
      simp
    rw [hbdy, zero_sub] at hibp
    have hconj_exp : ∀ t : ℝ, conj (Complex.unitCircleParam t) =
        Complex.exp (-Complex.I * (t : ℂ)) := fun t ↦ by
      rw [Complex.unitCircleParam_def, ← Complex.exp_conj]
      simp
    have hlhs : (2 * Real.pi)⁻¹ • (∫ t in (0 : ℝ)..2 * Real.pi, γ t * g' t) =
        -(Complex.I * z * Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G) z) := by
      rw [planarWirtingerDeriv_complexPoissonIntegral hG.integrable_self hz,
        Complex.integral_unitCircleMeasure_eq]
      simp only [Complex.real_smul]
      rw [show -(Complex.I * z * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
            ∫ θ in (0 : ℝ)..2 * Real.pi,
              conj (Complex.unitCircleParam θ) /
                (1 - z * conj (Complex.unitCircleParam θ)) ^ 2 *
                  G (Complex.unitCircleParam θ))) =
          (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (-Complex.I * z *
            ∫ θ in (0 : ℝ)..2 * Real.pi,
              conj (Complex.unitCircleParam θ) /
                (1 - z * conj (Complex.unitCircleParam θ)) ^ 2 *
                  G (Complex.unitCircleParam θ)) by ring,
        ← intervalIntegral.integral_const_mul (-Complex.I * z)]
      refine congrArg ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ·)
        (intervalIntegral.integral_congr fun t _ ↦ ?_)
      dsimp only [γ, g']
      rw [hconj_exp t, Complex.unitCircleParam_def]
      ring
    have hrhs : (2 * Real.pi)⁻¹ • (-(∫ t in (0 : ℝ)..2 * Real.pi, deriv γ t * g t)) =
        -(boundaryRieszProj (boundaryAngularDeriv G) z) := by
      rw [smul_neg, neg_inj, boundaryRieszProj_def, Complex.integral_unitCircleMeasure_eq]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [boundaryAngularDeriv_unitCircleParam, hconj_exp t]
      dsimp only [γ, g]
      ring
    have hpart1 : Complex.I * z *
        Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G) z =
        boundaryRieszProj (boundaryAngularDeriv G) z := by
      have hsm := congrArg (fun x : ℂ ↦ (2 * Real.pi)⁻¹ • x) hibp
      rw [hlhs, hrhs, neg_inj] at hsm
      exact hsm
    refine ⟨hpart1, ?_⟩
    have hint_div : Integrable (fun w ↦ boundaryAngularDeriv G w / (w - z))
        Complex.unitCircleMeasure := by
      have hK : ContinuousOn (fun w : ℂ ↦ (w - z)⁻¹) Complex.unitCircleSet := by
        rw [Complex.unitCircleSet_def]
        refine (continuousOn_id.sub continuousOn_const).inv₀ fun w hw h0 ↦ ?_
        dsimp only [Pi.sub_apply, id_eq] at h0
        have h1 : ‖z‖ = 1 := by rw [← (sub_eq_zero.mp h0), mem_sphere_zero_iff_norm.mp hw]
        exact (mem_ball_zero_iff.mp hz).ne h1
      obtain ⟨MK, hMK⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hK
      have hGd := hG.integrable_boundaryAngularDeriv
      refine (hGd.norm.const_mul MK).mono'
        ((hGd.aestronglyMeasurable.fun_mul
          (Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
            (hK.comp_continuous Complex.continuous_unitCircleParam
              Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable)).congr
            (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)) ?_
      filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
      rw [div_eq_mul_inv, norm_mul, mul_comm MK]
      exact mul_le_mul_of_nonneg_left (hMK w hw) (norm_nonneg _)
    by_cases hz0 : z = 0
    · subst hz0
      rw [planarWirtingerDeriv_complexPoissonIntegral hG.integrable_self
          (mem_ball_self zero_lt_one),
        Complex.integral_unitCircleMeasure_eq, Complex.integral_unitCircleMeasure_eq,
        Complex.real_smul, Complex.real_smul, ← mul_assoc, mul_comm Complex.I⁻¹, mul_assoc]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      have hg0_ac : AbsolutelyContinuousOnInterval
          (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ))) 0 (2 * Real.pi) :=
        (Complex.contDiff_exp.comp
          (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffOn
            |>.absolutelyContinuousOnInterval
      have hg0_ae : ∀ᵐ t, t ∈ uIoc 0 (2 * Real.pi) →
          HasDerivAt (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ)))
            (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) t := by
        refine Eventually.of_forall fun t _ ↦ ?_
        have hlin : HasDerivAt (fun w : ℂ ↦ -Complex.I * w) (-Complex.I) (t : ℂ) := by
          simpa using (hasDerivAt_id (t : ℂ)).const_mul (-Complex.I)
        exact (((Complex.hasDerivAt_exp (-Complex.I * (t : ℂ))).comp (t : ℂ) hlin).congr_deriv
          (by ring)).comp_ofReal
      have hibp0 := hγ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg0_ac hγ_ae hg0_ae
      have hbdy0 : γ (2 * Real.pi) * Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) -
          γ 0 * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) = 0 := by
        have he1 : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
          rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.exp_two_pi_mul_I
        have he2 : Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
          rw [show -Complex.I * ((2 * Real.pi : ℝ) : ℂ) = -((2 * Real.pi : ℂ) * Complex.I) by
            push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
        dsimp only [γ]
        rw [he1, he2]
        simp
      rw [hbdy0, zero_sub] at hibp0
      have h1 : ∫ θ in (0 : ℝ)..2 * Real.pi,
          conj (Complex.unitCircleParam θ) /
            (1 - (0 : ℂ) * conj (Complex.unitCircleParam θ)) ^ 2 *
              G (Complex.unitCircleParam θ) =
          Complex.I⁻¹ * (-(∫ t in (0 : ℝ)..2 * Real.pi,
            γ t * (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))))) := by
        rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [γ]
        rw [hconj_exp t, Complex.unitCircleParam_def, zero_mul, sub_zero, one_pow, div_one,
          show Complex.I⁻¹ * -(G (Complex.exp (Complex.I * (t : ℂ))) *
              (-Complex.I * Complex.exp (-Complex.I * (t : ℂ)))) =
            (Complex.I⁻¹ * Complex.I) * Complex.exp (-Complex.I * (t : ℂ)) *
              G (Complex.exp (Complex.I * (t : ℂ))) by ring,
          inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
      rw [h1, hibp0, neg_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [boundaryAngularDeriv_unitCircleParam]
      have hexp_inv : (Complex.unitCircleParam t - 0)⁻¹ =
          Complex.exp (-Complex.I * (t : ℂ)) := by
        rw [sub_zero, Complex.unitCircleParam_def, ← Complex.exp_neg, neg_mul]
      rw [div_eq_mul_inv, hexp_inv]
    · have hriesz_sub : boundaryRieszProj (boundaryAngularDeriv G) z =
          z * ∫ w, boundaryAngularDeriv G w / (w - z) ∂Complex.unitCircleMeasure := by
        have hzero := hG.integral_boundaryAngularDeriv_eq_zero
        have hGd := hG.integrable_boundaryAngularDeriv
        have hcau := integrable_rieszKernel_mul hGd hz
        rw [boundaryRieszProj_def, ← sub_zero (∫ w, _ ∂Complex.unitCircleMeasure), ← hzero,
          ← integral_sub hcau hGd, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
        rw [Complex.unitCircleSet_def] at hw
        have hw_conj : w * conj w = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hw,
            one_pow, Complex.ofReal_one]
        have h1 : 1 - z * conj w ≠ 0 := fun h0 ↦ by
          have hn : ‖z * conj w‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
          rw [norm_mul, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hw, mul_one] at hn
          exact (mem_ball_zero_iff.mp hz).ne hn
        have h2 : w - z ≠ 0 := fun h0 ↦
          (mem_ball_zero_iff.mp hz).ne
            (by rw [← (sub_eq_zero.mp h0), mem_sphere_zero_iff_norm.mp hw])
        have hker : (1 - z * conj w)⁻¹ - 1 = z / (w - z) := by
          field_simp [h1, h2]
          linear_combination z * hw_conj
        calc
          (1 - z * conj w)⁻¹ * boundaryAngularDeriv G w - boundaryAngularDeriv G w
              = ((1 - z * conj w)⁻¹ - 1) * boundaryAngularDeriv G w := by ring
          _ = (z / (w - z)) * boundaryAngularDeriv G w := by rw [hker]
          _ = z * (boundaryAngularDeriv G w / (w - z)) := by ring
      rw [hriesz_sub] at hpart1
      exact mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hz0) (by
        calc
          (Complex.I * z) * Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G) z
              = z * ∫ w, boundaryAngularDeriv G w / (w - z) ∂Complex.unitCircleMeasure := hpart1
          _ = (Complex.I * z) *
                (Complex.I⁻¹ * ∫ w, boundaryAngularDeriv G w / (w - z)
                  ∂Complex.unitCircleMeasure) := by
                rw [mul_comm Complex.I z, mul_assoc, ← mul_assoc Complex.I,
                  mul_inv_cancel₀ Complex.I_ne_zero, one_mul])
  obtain ⟨hfz_riesz, hfz_int⟩ := hfz_core hF
  let Fc : ℂ → ℂ := fun w ↦ conj (F w)
  have hFc : IsBoundaryAC Fc := hF.conj_comp
  obtain ⟨hfc_riesz, hfc_int⟩ := hfz_core hFc
  have hbar_deriv : Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral Fc) z =
      conj (Complex.planarWirtingerDerivBar f z) := by
    have heq_nhds : Complex.complexPoissonIntegral Fc =ᶠ[𝓝 z] fun ζ ↦ conj (f ζ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      exact complexPoissonIntegral_conj hF.integrable_self hζ
    have hd1 : Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral Fc) z =
        Complex.planarWirtingerDeriv (fun ζ ↦ conj (f ζ)) z := by
      simp only [Complex.planarWirtingerDeriv_eq_fderiv, heq_nhds.fderiv_eq]
    rw [hd1, planarWirtingerDeriv_conj_comp]
  have hFc_ang : boundaryAngularDeriv Fc = fun w ↦ conj (boundaryAngularDeriv F w) :=
    funext (boundaryAngularDeriv_conj F)
  rw [hbar_deriv, hFc_ang] at hfc_riesz hfc_int
  refine ⟨hfz_int, ?_, hfz_riesz, hfc_riesz⟩
  have hint_c : Integrable (fun w ↦ conj (boundaryAngularDeriv F w) / (w - z))
      Complex.unitCircleMeasure := by
    have hK : ContinuousOn (fun w : ℂ ↦ (w - z)⁻¹) Complex.unitCircleSet := by
      rw [Complex.unitCircleSet_def]
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun w hw h0 ↦ ?_
      dsimp only [Pi.sub_apply, id_eq] at h0
      have h1 : ‖z‖ = 1 := by rw [← (sub_eq_zero.mp h0), mem_sphere_zero_iff_norm.mp hw]
      exact (mem_ball_zero_iff.mp hz).ne h1
    obtain ⟨MK, hMK⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hK
    have hFcd := hFc.integrable_boundaryAngularDeriv
    rw [hFc_ang] at hFcd
    refine (hFcd.norm.const_mul MK).mono'
      ((hFcd.aestronglyMeasurable.fun_mul
        (Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
          (hK.comp_continuous Complex.continuous_unitCircleParam
            Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable)).congr
          (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)) ?_
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    rw [div_eq_mul_inv, norm_mul, mul_comm MK]
    exact mul_le_mul_of_nonneg_left (hMK w hw) (norm_nonneg _)
  have hconj_both := congrArg conj hfc_int
  rw [RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul, map_inv₀, Complex.conj_I,
    inv_neg, neg_mul] at hconj_both
  rw [hconj_both]
  congr 2
  have hcomm := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint_c).symm
  dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
  rw [hcomm]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp

/-- Counterexample to the printed sign in `main.tex:582`: for the absolutely continuous boundary
function $F(w) = \bar{w}$ at $z = 0 \in \mathbb{D}$, $f(z) = P[F](z) = \bar{z}$ satisfies
$f_{\bar{z}}(0) = 1$, whereas the printed right-hand side
$\frac{1}{2\pi i} \int_{\mathbb{T}} \frac{\dot{F}(w)}{\bar{w} - \bar{0}}\,|dw|$ evaluates to
$-1 \ne f_{\bar{z}}(0)$. -/
theorem prop_integ_f_zbar_printed_sign_counterexample :
    let F : ℂ → ℂ := conj
    IsBoundaryAC F ∧
      Complex.planarWirtingerDerivBar (Complex.complexPoissonIntegral F) 0 = 1 ∧
      Complex.I⁻¹ * (∫ w, boundaryAngularDeriv F w / (conj w - conj (0 : ℂ))
        ∂Complex.unitCircleMeasure) = -1 ∧
      Complex.planarWirtingerDerivBar (Complex.complexPoissonIntegral F) 0 ≠
        Complex.I⁻¹ * ∫ w, boundaryAngularDeriv F w / (conj w - conj (0 : ℂ))
          ∂Complex.unitCircleMeasure := by
  intro F
  have hAC : IsBoundaryAC F := by
    rw [isBoundaryAC_iff]
    have hcd : ContDiff ℝ 1 (fun t : ℝ ↦ conj (Complex.exp (Complex.I * (t : ℂ)))) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp
        (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
    exact hcd.contDiffOn.absolutelyContinuousOnInterval
  have hP_eq : EqOn (Complex.complexPoissonIntegral F) conj (ball (0 : ℂ) 1) := by
    intro z hz
    have hharm : InnerProductSpace.HarmonicOnNhd conj (ball (0 : ℂ) 1) := by
      simpa using Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
        (analyticOnNhd_const (v := (0 : ℂ))) analyticOnNhd_id
    exact (eq_complexPoissonIntegral_of_harmonicOnNhd_of_continuousOn hharm
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.continuousOn (ball_subset_closedBall hz)).symm
  have hfzb0 : Complex.planarWirtingerDerivBar (Complex.complexPoissonIntegral F) 0 = 1 := by
    have heq_nhds : Complex.complexPoissonIntegral F =ᶠ[𝓝 (0 : ℂ)] conj := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      exact hP_eq hz
    have hd : Complex.planarWirtingerDerivBar (Complex.complexPoissonIntegral F) 0 =
        Complex.planarWirtingerDerivBar conj 0 := by
      simp only [Complex.planarWirtingerDerivBar_eq_fderiv, heq_nhds.fderiv_eq]
    rw [hd, Complex.planarWirtingerDerivBar_conj]
  have hrep := (prop_integral_rep_partials hAC (mem_ball_self zero_lt_one)).2.1
  rw [hfzb0] at hrep
  have hprinted : Complex.I⁻¹ * (∫ w, boundaryAngularDeriv F w / (conj w - conj (0 : ℂ))
      ∂Complex.unitCircleMeasure) = -1 := by
    linear_combination hrep
  refine ⟨hAC, hfzb0, hprinted, ?_⟩
  rw [hfzb0, hprinted]
  norm_num

/-! ### Shift isometry $\|z g\|_p = \|g\|_p$ on $H^p(\mathbb{D})$ (`main.tex:613`) -/

/-- Radial $L^p$ means ($1 \le p \le \infty$) of a harmonic function on $\mathbb{D}$ are
nondecreasing in the radius $r \in [0, 1)$. -/
theorem eLpNorm_radial_mono_of_harmonicOnNhd {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℂ → ℂ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1)) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    eLpNorm (fun w : ℂ ↦ u ((r₁ : ℂ) * w)) p Complex.unitCircleMeasure ≤
      eLpNorm (fun w : ℂ ↦ u ((r₂ : ℂ) * w)) p Complex.unitCircleMeasure := by
  rcases eq_or_lt_of_le hr₁₂ with rfl | hlt
  · exact le_rfl
  · have hr₂_pos : 0 < r₂ := hr₁.trans_lt hlt
    set ρ : ℝ := r₁ / r₂
    have hρ0 : 0 ≤ ρ := div_nonneg hr₁ hr₂_pos.le
    have hρ1 : ρ < 1 := (div_lt_one hr₂_pos).mpr hlt
    let v : ℂ → ℂ := fun z ↦ u ((r₂ : ℂ) * z)
    have hv_harm : InnerProductSpace.HarmonicOnNhd v (ball (0 : ℂ) 1) := by
      have hh := Complex.analyticOnNhd_harmonicAnalyticPart hu
      have hg := Complex.analyticOnNhd_harmonicCoanalyticPart hu
      have hh_d : AnalyticOnNhd ℂ
          (fun z ↦ Complex.harmonicAnalyticPart u ((r₂ : ℂ) * z)) (ball (0 : ℂ) 1) :=
        hh.comp (analyticOnNhd_const.mul analyticOnNhd_id) fun z hz ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr₂_pos.le]
          exact (mul_le_of_le_one_right hr₂_pos.le (mem_ball_zero_iff.mp hz).le).trans_lt hr₂
      have hg_d : AnalyticOnNhd ℂ (fun z ↦ Complex.harmonicCoanalyticPart u ((r₂ : ℂ) * z))
          (ball (0 : ℂ) 1) :=
        hg.comp (analyticOnNhd_const.mul analyticOnNhd_id) fun z hz ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr₂_pos.le]
          exact (mul_le_of_le_one_right hr₂_pos.le (mem_ball_zero_iff.mp hz).le).trans_lt hr₂
      have hsum := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hh_d hg_d
      intro z hz
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp (hsum z hz)
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      have hζ_r : (r₂ : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr₂_pos.le]
        exact (mul_le_of_le_one_right hr₂_pos.le (mem_ball_zero_iff.mp hζ).le).trans_lt hr₂
      exact Complex.harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hu hζ_r
    have hv_cont : ContinuousOn v (closedBall (0 : ℂ) 1) :=
      hu.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr₂_pos.le]
        exact (mul_le_of_le_one_right hr₂_pos.le (mem_closedBall_zero_iff.mp hz)).trans_lt hr₂
    have hv_mem : MemLp v p Complex.unitCircleMeasure :=
      memLp_radial_slice_of_continuousOn hu.continuousOn hr₂_pos.le hr₂
    have hae : (fun w : ℂ ↦ u ((r₁ : ℂ) * w)) =ᵐ[Complex.unitCircleMeasure]
        fun w : ℂ ↦ Complex.complexPoissonIntegral v ((ρ : ℂ) * w) := by
      filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
      rw [Complex.unitCircleSet_def] at hw
      have hz_ρ : (ρ : ℂ) * w ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
          Complex.norm_of_nonneg hρ0]
        exact hρ1.le
      rw [← eq_complexPoissonIntegral_of_harmonicOnNhd_of_continuousOn hv_harm hv_cont hz_ρ]
      dsimp only [v, ρ]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hr₂_pos.ne']
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_radial_complexPoissonIntegral_le hp hv_mem hρ0 hρ1

/-- Multiplication by $z$ is an exact isometry in `hardyENorm p` ($1 \le p \le \infty$) on functions
holomorphic on $\mathbb{D}$ (`main.tex:613`). -/
theorem hardyENorm_id_mul_eq {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    hardyENorm p (fun z ↦ z * g z) = hardyENorm p g := by
  have hg_harm : InnerProductSpace.HarmonicOnNhd g (ball (0 : ℂ) 1) := by
    simpa using Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
      (hg.analyticOnNhd isOpen_ball) (analyticOnNhd_const (v := (0 : ℂ)))
  refine le_antisymm ?_ ?_
  · by_cases htop : p = ⊤
    · subst htop
      rw [hardyENorm_top, hardyENorm_top]
      refine iSup_le fun ⟨z, hz⟩ ↦ ?_
      refine le_trans ?_ (le_iSup (fun ζ : ball (0 : ℂ) 1 ↦ (‖g ζ.1‖₊ : ℝ≥0∞)) ⟨z, hz⟩)
      simp only [← eNorm_eq_nnNorm, eNorm_mul]
      exact mul_le_of_le_one_left' (by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hz).le)
    · rw [hardyENorm_of_ne_top htop, hardyENorm_of_ne_top htop]
      refine iSup_le fun r ↦ ?_
      have hm_zg := (memLp_radial_slice_of_continuousOn (p := p)
        (differentiableOn_id.fun_mul hg).continuousOn r.2.1.le r.2.2).aestronglyMeasurable
      refine (eLpNorm_mono_ae hm_zg ?_).trans
        (le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
          eLpNorm (fun w ↦ g ((s.1 : ℂ) * w)) p Complex.unitCircleMeasure) r)
      filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
      rw [Complex.unitCircleSet_def] at hw
      rw [norm_mul, id_eq, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
        Complex.norm_of_nonneg r.2.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) r.2.2.le
  · by_cases htop : p = ⊤
    · subst htop
      by_cases hfin : hardyENorm ⊤ (fun z ↦ z * g z) = ⊤
      · rw [hfin]; exact le_top
      · set M : ℝ := (hardyENorm ⊤ (fun z ↦ z * g z)).toReal
        have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
        rw [hardyENorm_top]
        refine iSup_le fun ⟨z₀, hz₀⟩ ↦ ?_
        rw [← ENNReal.ofReal_toReal hfin, ← eNorm_eq_nnNorm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle_div : ∀ r ∈ Ioo ‖z₀‖ 1, ‖g z₀‖ ≤ M / r := by
          intro r ⟨hr_gt, hr1⟩
          have hr0 : 0 < r := (norm_nonneg z₀).trans_lt hr_gt
          let v : ℂ → ℂ := fun ζ ↦ g ((r : ℂ) * ζ)
          have hv_harm : InnerProductSpace.HarmonicOnNhd v (ball (0 : ℂ) 1) := by
            have hdil : AnalyticOnNhd ℂ v (ball (0 : ℂ) 1) :=
              (hg.analyticOnNhd isOpen_ball).comp (analyticOnNhd_const.mul analyticOnNhd_id)
                fun ζ hζ ↦ by
                  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
                  exact (mul_le_of_le_one_right hr0.le (mem_ball_zero_iff.mp hζ).le).trans_lt hr1
            simpa using Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hdil
              (analyticOnNhd_const (v := (0 : ℂ)))
          have hv_cont : ContinuousOn v (closedBall (0 : ℂ) 1) :=
            hg.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun ζ hζ ↦ by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
              exact (mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.mp hζ)).trans_lt hr1
          set ζ₀ : ℂ := z₀ / (r : ℂ)
          have hζ₀ : ζ₀ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hr0.le]
            exact (div_lt_one hr0).mpr hr_gt
          have heq_z₀ : g z₀ = Complex.complexPoissonIntegral v ζ₀ := by
            have h1 := eq_complexPoissonIntegral_of_harmonicOnNhd_of_continuousOn hv_harm hv_cont
              (ball_subset_closedBall hζ₀)
            dsimp only [v, ζ₀] at h1
            rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne')] at h1
          have hv_int : Integrable v Complex.unitCircleMeasure :=
            (memLp_radial_slice_of_continuousOn (p := 1) hg.continuousOn hr0.le hr1).integrable
              le_rfl
          rw [heq_z₀, complexPoissonIntegral_eq_integral_unitCircleMeasure hv_int hζ₀,
            integral_unitCircleMeasure_eq_unitAddCircle]
          have hv_bound : ∀ s : UnitAddCircle, ‖v (toUnitCircle s)‖ ≤ M / r := fun s ↦ by
            have hzs : (r : ℂ) * toUnitCircle s ∈ ball (0 : ℂ) 1 :=
              mul_toUnitCircle_mem_ball hr0.le hr1 s
            have hprod : r * ‖v (toUnitCircle s)‖ ≤ M := by
              have hle_sup : (‖((r : ℂ) * toUnitCircle s) * g ((r : ℂ) * toUnitCircle s)‖₊ :
                  ℝ≥0∞) ≤ hardyENorm ⊤ (fun z ↦ z * g z) := by
                rw [hardyENorm_top]
                exact le_iSup (fun ζ : ball (0 : ℂ) 1 ↦ (‖ζ.1 * g ζ.1‖₊ : ℝ≥0∞))
                  ⟨(r : ℂ) * toUnitCircle s, hzs⟩
              rw [← eNorm_eq_nnNorm, ← ofReal_norm, norm_mul, norm_mul,
                Complex.norm_of_nonneg hr0.le, norm_toUnitCircle, mul_one] at hle_sup
              exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle_sup
            exact (le_div_iff₀ hr0).mpr (by linarith)
          refine (norm_integral_le_integral_norm _).trans ?_
          have hc_k := continuous_poissonKernel_toUnitCircle hζ₀
          have hprod_le : ∀ s : UnitAddCircle,
              ‖(poissonKernel 0 ζ₀ (toUnitCircle s) : ℂ) * v (toUnitCircle s)‖ ≤
                poissonKernel 0 ζ₀ (toUnitCircle s) * (M / r) := fun s ↦ by
            rw [norm_mul, Complex.norm_of_nonneg
              (poissonKernel_toUnitCircle_nonneg (mem_ball_zero_iff.mp hζ₀).le s)]
            exact mul_le_mul_of_nonneg_left (hv_bound s)
              (poissonKernel_toUnitCircle_nonneg (mem_ball_zero_iff.mp hζ₀).le s)
          have hcongr_k : ∀ s : UnitAddCircle,
              ‖(unitPoissonKernel (ζ₀ * conj (toUnitCircle s)) : ℂ) * v (toUnitCircle s)‖ ≤
                poissonKernel 0 ζ₀ (toUnitCircle s) * (M / r) := fun s ↦ by
            rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]
            exact hprod_le s
          have hint_n : Integrable (fun s : UnitAddCircle ↦
              ‖(unitPoissonKernel (ζ₀ * conj (toUnitCircle s)) : ℂ) * v (toUnitCircle s)‖)
              volume := by
            have hcont_v : Continuous (fun s : UnitAddCircle ↦ v (toUnitCircle s)) :=
              hg.continuousOn.comp_continuous (continuous_const.mul continuous_toUnitCircle)
                (mul_toUnitCircle_mem_ball hr0.le hr1)
            have hcont_k : Continuous (fun s : UnitAddCircle ↦
                (unitPoissonKernel (ζ₀ * conj (toUnitCircle s)) : ℂ)) :=
              (Complex.continuous_ofReal.comp hc_k).congr fun s ↦ by
                simp only [Function.comp_apply,
                  unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]
            exact (hcont_k.mul hcont_v).norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          calc
            ∫ s : UnitAddCircle,
                ‖(unitPoissonKernel (ζ₀ * conj (toUnitCircle s)) : ℂ) * v (toUnitCircle s)‖
                ≤ ∫ s : UnitAddCircle, poissonKernel 0 ζ₀ (toUnitCircle s) * (M / r) :=
                  integral_mono hint_n
                    ((hc_k.integrable_of_hasCompactSupport
                      (HasCompactSupport.of_compactSpace _)).mul_const _) hcongr_k
            _ = M / r := by
                  rw [integral_mul_const, integral_poissonKernel_toUnitCircle hζ₀, one_mul]
        have htend : Tendsto (fun r : ℝ ↦ M / r) (𝓝[<] (1 : ℝ)) (𝓝 M) := by
          have hd : Tendsto (fun r : ℝ ↦ M / r) (𝓝 (1 : ℝ)) (𝓝 (M / 1)) :=
            (tendsto_const_nhds (x := M)).div tendsto_id one_ne_zero
          rw [div_one] at hd
          exact hd.mono_left nhdsWithin_le_nhds
        exact ge_of_tendsto htend
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz₀)) fun r hr ↦
            hle_div r hr)
    · rw [hardyENorm_of_ne_top htop]
      refine iSup_le fun ⟨r₀, hr₀_pos, hr₀_lt1⟩ ↦ ?_
      set S := hardyENorm p (fun z ↦ z * g z)
      by_cases hS : S = ⊤
      · exact hS ▸ le_top
      · set X := eLpNorm (fun w : ℂ ↦ g ((r₀ : ℂ) * w)) p Complex.unitCircleMeasure
        have hX_fin : X ≠ ⊤ :=
          (memLp_radial_slice_of_continuousOn hg.continuousOn hr₀_pos.le hr₀_lt1).eLpNorm_ne_top
        rw [← ENNReal.ofReal_toReal hX_fin, ← ENNReal.ofReal_toReal hS]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul_le : ∀ r ∈ Ioo r₀ 1, r * X.toReal ≤ S.toReal := by
          intro r ⟨hr_gt, hr1⟩
          have hr0 : 0 < r := hr₀_pos.trans hr_gt
          have hmono := eLpNorm_radial_mono_of_harmonicOnNhd hp hg_harm hr₀_pos.le hr_gt.le hr1
          have hslice_eq : ENNReal.ofReal r *
              eLpNorm (fun w : ℂ ↦ g ((r : ℂ) * w)) p Complex.unitCircleMeasure =
              eLpNorm (fun w : ℂ ↦ ((r : ℂ) * w) * g ((r : ℂ) * w))
                p Complex.unitCircleMeasure := by
            have hae : (fun w : ℂ ↦ ((r : ℂ) * w) * g ((r : ℂ) * w)) =ᵐ[Complex.unitCircleMeasure]
                (r : ℂ) • fun w : ℂ ↦ w * g ((r : ℂ) * w) := by
              filter_upwards with w
              simp [mul_assoc]
            have hnorm_w : eLpNorm (fun w : ℂ ↦ w * g ((r : ℂ) * w)) p Complex.unitCircleMeasure =
                eLpNorm (fun w : ℂ ↦ g ((r : ℂ) * w)) p Complex.unitCircleMeasure := by
              have hm_g := (memLp_radial_slice_of_continuousOn (p := p) hg.continuousOn
                hr0.le hr1).aestronglyMeasurable
              refine eLpNorm_congr_norm_ae (continuous_id.aestronglyMeasurable.mul hm_g) hm_g ?_
              filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
              rw [Complex.unitCircleSet_def] at hw
              rw [norm_mul, mem_sphere_zero_iff_norm.mp hw, one_mul]
            rw [eLpNorm_congr_ae hae, eLpNorm_const_smul, ← ofReal_norm,
              Complex.norm_of_nonneg hr0.le, hnorm_w]
          have hle_S : ENNReal.ofReal r * X ≤ S := by
            calc
              ENNReal.ofReal r * X
                  ≤ ENNReal.ofReal r *
                      eLpNorm (fun w : ℂ ↦ g ((r : ℂ) * w)) p Complex.unitCircleMeasure :=
                    mul_le_mul_right hmono _
              _ = eLpNorm (fun w : ℂ ↦ ((r : ℂ) * w) * g ((r : ℂ) * w))
                    p Complex.unitCircleMeasure := hslice_eq
              _ ≤ S := by
                    dsimp only [S]
                    rw [hardyENorm_of_ne_top htop]
                    exact le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
                      eLpNorm (fun w ↦ ((s.1 : ℂ) * w) * g ((s.1 : ℂ) * w))
                        p Complex.unitCircleMeasure) ⟨r, hr0, hr1⟩
          have ht := ENNReal.toReal_mono hS hle_S
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr0.le] at ht
        have htend : Tendsto (fun r : ℝ ↦ r * X.toReal) (𝓝[<] (1 : ℝ)) (𝓝 X.toReal) := by
          have hd : Tendsto (fun r : ℝ ↦ r * X.toReal) (𝓝 (1 : ℝ)) (𝓝 (1 * X.toReal)) :=
            tendsto_id.mul_const X.toReal
          rw [one_mul] at hd
          exact hd.mono_left nhdsWithin_le_nhds
        exact le_of_tendsto htend
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr₀_lt1) fun r hr ↦ hmul_le r hr)

theorem hardyNorm_id_mul_eq {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    hardyNorm p (fun z ↦ z * g z) = hardyNorm p g := by
  rw [hardyNorm_def, hardyNorm_def, hardyENorm_id_mul_eq hp hg]

theorem memAnalyticHardy_id_mul_iff {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    MemAnalyticHardy p (fun z ↦ z * g z) ↔ MemAnalyticHardy p g := by
  rw [memAnalyticHardy_iff, memAnalyticHardy_iff, hardyENorm_id_mul_eq hp hg]
  exact ⟨fun ⟨_, _, hfin⟩ ↦ ⟨hp, hg, hfin⟩,
    fun ⟨_, _, hfin⟩ ↦ ⟨hp, differentiableOn_id.mul hg, hfin⟩⟩

theorem hardyENorm_const_mul {p : ℝ≥0∞} (c : ℂ) (f : ℂ → ℂ) :
    hardyENorm p (fun z ↦ c * f z) = ‖c‖ₑ * hardyENorm p f := by
  by_cases htop : p = ⊤
  · subst htop
    rw [hardyENorm_top, hardyENorm_top, ENNReal.mul_iSup]
    refine iSup_congr fun z ↦ ?_
    simp [← eNorm_eq_nnNorm]
  · rw [hardyENorm_of_ne_top htop, hardyENorm_of_ne_top htop, ENNReal.mul_iSup]
    refine iSup_congr fun r ↦ ?_
    exact eLpNorm_const_smul (p := p) (μ := Complex.unitCircleMeasure) c
      (fun w : ℂ ↦ f ((r.1 : ℂ) * w))

/-! ### Lemma 2.1 (`\label{zhu:lem}`, `main.tex:543-552`) -/

/-- **Lemma 2.1** (`main.tex:543-552`, citing Zhu): for $1 \le p \le \infty$ and
$f = P[F]$ with absolutely continuous $F$ on $\mathbb{T}$ satisfying $\dot{F} \in L^p(\mathbb{T})$,
$f_\theta(z) = P[\dot{F}](z)$ for all $z \in \mathbb{D}$, $f_\theta \in h^p(\mathbb{D})$, and
$\|f_\theta\|_p = \|\dot{F}\|_{L^p}$ (in particular $\|f_\theta\|_p \le \|\dot{F}\|_{L^p}$). -/
theorem zhu_lemma_polarThetaDeriv {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ℂ → ℂ} (hF : IsBoundaryAC F)
    (hF' : MemLp (boundaryAngularDeriv F) p Complex.unitCircleMeasure) :
    let f : ℂ → ℂ := Complex.complexPoissonIntegral F
    (∀ z ∈ ball (0 : ℂ) 1,
        polarThetaDeriv f z = Complex.complexPoissonIntegral (boundaryAngularDeriv F) z) ∧
      MemHarmonicHardy p (polarThetaDeriv f) ∧
      hardyNorm p (polarThetaDeriv f) = circleLpNorm p (boundaryAngularDeriv F) ∧
      hardyNorm p (polarThetaDeriv f) ≤ circleLpNorm p (boundaryAngularDeriv F) := by
  intro f
  have hconj_cont : Continuous (conj : ℂ → ℂ) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous
  have hθ_eq : ∀ z ∈ ball (0 : ℂ) 1,
      polarThetaDeriv f z = Complex.complexPoissonIntegral (boundaryAngularDeriv F) z := by
    intro z hz
    obtain ⟨_, _, hfz, hfzb⟩ := prop_integral_rep_partials hF hz
    have hid_θ : polarThetaDeriv f z =
        (Complex.I * z * Complex.planarWirtingerDeriv f z) +
          conj (Complex.I * z * conj (Complex.planarWirtingerDerivBar f z)) := by
      rw [polarThetaDeriv_def]
      simp only [map_mul, Complex.conj_I, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    rw [hid_θ, hfz, hfzb]
    have hFd := hF.integrable_boundaryAngularDeriv
    have hFdc : Integrable (fun w ↦ conj (boundaryAngularDeriv F w)) Complex.unitCircleMeasure :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hFd
    have hc1 := integrable_rieszKernel_mul hFd hz
    have hc2 := integrable_rieszKernel_mul hFdc hz
    have hconj_c2 : conj (boundaryRieszProj (fun w ↦ conj (boundaryAngularDeriv F w)) z) =
        ∫ w, (1 - conj z * w)⁻¹ * boundaryAngularDeriv F w ∂Complex.unitCircleMeasure := by
      rw [boundaryRieszProj_def]
      have hcomm := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hc2).symm
      dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply] at hcomm
      rw [hcomm]
      exact integral_congr_ae (Eventually.of_forall fun w ↦ by simp)
    have hc2' : Integrable (fun w ↦ (1 - conj z * w)⁻¹ * boundaryAngularDeriv F w)
        Complex.unitCircleMeasure := by
      have heq : (fun w ↦ (1 - conj z * w)⁻¹ * boundaryAngularDeriv F w) =
          fun w ↦ conj ((1 - z * conj w)⁻¹ * conj (boundaryAngularDeriv F w)) := by
        ext w; simp
      rw [heq]
      exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hc2
    rw [hconj_c2, boundaryRieszProj_def, ← integral_add hc1 hc2',
      ← zero_add (Complex.complexPoissonIntegral (boundaryAngularDeriv F) z),
      ← hF.integral_boundaryAngularDeriv_eq_zero,
      complexPoissonIntegral_eq_integral_unitCircleMeasure hFd hz]
    have hint_P : Integrable
        (fun w ↦ (unitPoissonKernel (z * conj w) : ℂ) * boundaryAngularDeriv F w)
        Complex.unitCircleMeasure := by
      rw [integrable_unitCircleMeasure_iff_unitAddCircle]
      have hc := continuous_poissonKernel_toUnitCircle hz
      obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      have hg := integrable_unitCircleMeasure_iff_unitAddCircle.mp hFd
      refine (hg.norm.const_mul MK).mono'
        (((Complex.continuous_ofReal.comp hc).congr fun s ↦ by
            simp only [Function.comp_apply,
              unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)])
              |>.aestronglyMeasurable.mul hg.aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ ?_)
      rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s), norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _)
    rw [← integral_add hFd hint_P]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    rw [Complex.unitCircleSet_def] at hw
    set ζ : ℂ := z * conj w
    have hζ_bar : conj ζ = conj z * w := by simp [ζ]
    have h1ζ : 1 - ζ ≠ 0 := fun h0 ↦ by
      have h1 : ‖ζ‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      dsimp only [ζ] at h1
      rw [norm_mul, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hw, mul_one] at h1
      exact (mem_ball_zero_iff.mp hz).ne h1
    have h1ζc : 1 - conj ζ ≠ 0 := by
      intro h0
      apply h1ζ
      simpa using congrArg conj h0
    have hker_id : (1 - ζ)⁻¹ + (1 - conj ζ)⁻¹ = 1 + (unitPoissonKernel ζ : ℂ) := by
      have hden_eq : (1 - ζ) * (1 - conj ζ) = (‖1 - ζ‖ ^ 2 : ℂ) := by
        have h := Complex.mul_conj (1 - ζ)
        rw [map_sub, map_one, Complex.normSq_eq_norm_sq] at h
        exact_mod_cast h
      have hden_ne : (‖1 - ζ‖ ^ 2 : ℂ) ≠ 0 := by
        rw [← hden_eq]
        exact mul_ne_zero h1ζ h1ζc
      have hzz : ζ * conj ζ = (‖ζ‖ ^ 2 : ℂ) := by
        have h := Complex.mul_conj ζ
        rw [Complex.normSq_eq_norm_sq] at h
        exact_mod_cast h
      rw [unitPoissonKernel_def, Complex.ofReal_div]
      field_simp [h1ζ, h1ζc, hden_ne]
      push_cast
      rw [← hden_eq, ← hzz]
      ring
    rw [← hζ_bar, ← add_mul, hker_id, add_mul, one_mul]
  have hmem : MemHarmonicHardy p (polarThetaDeriv f) :=
    (memHarmonicHardy_congr_ball hθ_eq).mpr (memHarmonicHardy_complexPoissonIntegral hp hF')
  have hnorm : hardyNorm p (polarThetaDeriv f) = circleLpNorm p (boundaryAngularDeriv F) := by
    rw [hardyNorm_congr_ball hθ_eq, hardyNorm_complexPoissonIntegral hp hF']
  exact ⟨hθ_eq, hmem, hnorm, hnorm.le⟩

/-! ### Theorem 2.1 (`\label{main1}`, `main.tex:512-526`) and Corollary 2.2 -/

private lemma differentiableOn_partials_complexPoissonIntegral {F : ℂ → ℂ}
    (hF : Integrable F Complex.unitCircleMeasure) :
    DifferentiableOn ℂ (Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral F))
        (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ
        (fun z ↦ conj (Complex.planarWirtingerDerivBar (Complex.complexPoissonIntegral F) z))
        (ball (0 : ℂ) 1) := by
  have hf := harmonicOnNhd_complexPoissonIntegral_of_integrable hF
  refine ⟨?_, ?_⟩
  · exact ((Complex.analyticOnNhd_harmonicAnalyticPart hf).deriv.congr isOpen_ball fun z hz ↦
      Complex.deriv_harmonicAnalyticPart hf hz).differentiableOn
  · exact ((Complex.analyticOnNhd_harmonicCoanalyticPart hf).deriv.congr isOpen_ball fun z hz ↦
      Complex.deriv_harmonicCoanalyticPart hf hz).differentiableOn

/-- **Theorem 2.1 (1)** (`main.tex:516-518`): for every $p \in (1, \infty)$, there
exists a constant $A_p > 0$ depending only on $p$ such that for every absolutely continuous
$F$ on $\mathbb{T}$ with $\dot{F} \in L^p(\mathbb{T})$ and $f = P[F]$, both $f_z$ and
$\overline{f_{\bar{z}}}$ belong to $H^p(\mathbb{D})$ and
$\max(\|f_z\|_p, \|\overline{f_{\bar{z}}}\|_p) \le A_p \|\dot{F}\|_{L^p}$. -/
theorem main1_part1 {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p < ⊤) :
    ∃ A : ℝ, 0 < A ∧ ∀ F : ℂ → ℂ, IsBoundaryAC F →
      MemLp (boundaryAngularDeriv F) p Complex.unitCircleMeasure →
      let f : ℂ → ℂ := Complex.complexPoissonIntegral F
      MemAnalyticHardy p (Complex.planarWirtingerDeriv f) ∧
        MemAnalyticHardy p (fun z ↦ conj (Complex.planarWirtingerDerivBar f z)) ∧
        max (hardyNorm p (Complex.planarWirtingerDeriv f))
          (hardyNorm p (fun z ↦ conj (Complex.planarWirtingerDerivBar f z))) ≤
          A * circleLpNorm p (boundaryAngularDeriv F) := by
  obtain ⟨A, hA_pos, hA⟩ := rieszProjection_theorem hp1 hptop
  refine ⟨A, hA_pos, fun F hF hF' ↦ ?_⟩
  intro f
  have hconj_cont : Continuous (conj : ℂ → ℂ) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous
  obtain ⟨hdfz, hdfzb⟩ := differentiableOn_partials_complexPoissonIntegral hF.integrable_self
  have hFc' : MemLp (fun w ↦ conj (boundaryAngularDeriv F w)) p Complex.unitCircleMeasure :=
    MemLp.mono' hF'.norm (hconj_cont.comp_aestronglyMeasurable hF'.aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ by rw [RCLike.norm_conj])
  obtain ⟨hC1_mem, hC1_norm⟩ := hA (boundaryAngularDeriv F) hF'
  obtain ⟨hC2_mem, hC2_norm⟩ := hA (fun w ↦ conj (boundaryAngularDeriv F w)) hFc'
  have hFc'_norm : circleLpNorm p (fun w ↦ conj (boundaryAngularDeriv F w)) =
      circleLpNorm p (boundaryAngularDeriv F) := by
    rw [circleLpNorm_def, circleLpNorm_def]
    congr 1
    exact eLpNorm_congr_norm_ae hFc'.aestronglyMeasurable hF'.aestronglyMeasurable
      (Eventually.of_forall fun w ↦ RCLike.norm_conj _)
  rw [hFc'_norm] at hC2_norm
  have heq1 : EqOn (fun z ↦ Complex.I * (z * Complex.planarWirtingerDeriv f z))
      (boundaryRieszProj (boundaryAngularDeriv F)) (ball (0 : ℂ) 1) :=
    fun z hz ↦ by
      dsimp only
      rw [← mul_assoc]
      exact (prop_integral_rep_partials hF hz).2.2.1
  have heq2 : EqOn (fun z ↦ Complex.I * (z * conj (Complex.planarWirtingerDerivBar f z)))
      (boundaryRieszProj (fun w ↦ conj (boundaryAngularDeriv F w))) (ball (0 : ℂ) 1) :=
    fun z hz ↦ by
      dsimp only
      rw [← mul_assoc]
      exact (prop_integral_rep_partials hF hz).2.2.2
  have hnorm1 : hardyNorm p (Complex.planarWirtingerDeriv f) =
      hardyNorm p (boundaryRieszProj (boundaryAngularDeriv F)) := by
    rw [← hardyNorm_congr_ball heq1, hardyNorm_def, hardyNorm_def, hardyENorm_const_mul,
      ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul,
      hardyENorm_id_mul_eq hp1.le hdfz]
  have hnorm2 : hardyNorm p (fun z ↦ conj (Complex.planarWirtingerDerivBar f z)) =
      hardyNorm p (boundaryRieszProj (fun w ↦ conj (boundaryAngularDeriv F w))) := by
    rw [← hardyNorm_congr_ball heq2, hardyNorm_def, hardyNorm_def, hardyENorm_const_mul,
      ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul,
      hardyENorm_id_mul_eq hp1.le hdfzb]
  have hmem1 : MemAnalyticHardy p (Complex.planarWirtingerDeriv f) := by
    rw [← memAnalyticHardy_id_mul_iff hp1.le hdfz, memAnalyticHardy_iff]
    have hc := memAnalyticHardy_iff.mp ((memAnalyticHardy_congr_ball heq1).mpr hC1_mem)
    have hen := hardyENorm_const_mul (p := p) Complex.I
      (fun z ↦ z * Complex.planarWirtingerDeriv f z)
    rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul] at hen
    exact ⟨hp1.le, differentiableOn_id.mul hdfz, hen ▸ hc.2.2⟩
  have hmem2 : MemAnalyticHardy p (fun z ↦ conj (Complex.planarWirtingerDerivBar f z)) := by
    rw [← memAnalyticHardy_id_mul_iff hp1.le hdfzb, memAnalyticHardy_iff]
    have hc := memAnalyticHardy_iff.mp ((memAnalyticHardy_congr_ball heq2).mpr hC2_mem)
    have hen := hardyENorm_const_mul (p := p) Complex.I
      (fun z ↦ z * conj (Complex.planarWirtingerDerivBar f z))
    rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul] at hen
    exact ⟨hp1.le, differentiableOn_id.mul hdfzb, hen ▸ hc.2.2⟩
  exact ⟨hmem1, hmem2, max_le (hnorm1.trans_le hC1_norm) (hnorm2.trans_le hC2_norm)⟩

/-- Fundamental equivalence for $1 \le p \le \infty$ underlying **Theorem 2.1 (2)**
(`main.tex:520-525, 615-625`): for absolutely continuous $F$ on $\mathbb{T}$ with
$\dot{F} \in L^p(\mathbb{T})$ and $f = P[F]$:
1. $f_z \in H^p(\mathbb{D}) \iff H(\dot{F}) \in L^p(\mathbb{T})$,
2. $\overline{f_{\bar{z}}} \in H^p(\mathbb{D}) \iff H(\dot{F}) \in L^p(\mathbb{T})$,
3. $(f_z \in H^p(\mathbb{D}) \wedge \overline{f_{\bar{z}}} \in H^p(\mathbb{D})) \iff
   H(\dot{F}) \in L^p(\mathbb{T})$, and
4. whenever $H(\dot{F}) \in L^1(\mathbb{T})$ (in particular whenever either side of (3) holds),
   $2 i z f_z(z) = P[\dot{F} + i H(\dot{F})](z)$ for all $z \in \mathbb{D}$. -/
theorem main1_part2_general {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ℂ → ℂ} (hF : IsBoundaryAC F)
    (hF' : MemLp (boundaryAngularDeriv F) p Complex.unitCircleMeasure) :
    let f : ℂ → ℂ := Complex.complexPoissonIntegral F
    (MemAnalyticHardy p (Complex.planarWirtingerDeriv f) ↔
        MemLp (circleHilbertTransform (boundaryAngularDeriv F)) p Complex.unitCircleMeasure) ∧
      (MemAnalyticHardy p (fun z ↦ conj (Complex.planarWirtingerDerivBar f z)) ↔
        MemLp (circleHilbertTransform (boundaryAngularDeriv F)) p Complex.unitCircleMeasure) ∧
      ((MemAnalyticHardy p (Complex.planarWirtingerDeriv f) ∧
          MemAnalyticHardy p (fun z ↦ conj (Complex.planarWirtingerDerivBar f z))) ↔
        MemLp (circleHilbertTransform (boundaryAngularDeriv F)) p Complex.unitCircleMeasure) ∧
      (Integrable (circleHilbertTransform (boundaryAngularDeriv F)) Complex.unitCircleMeasure →
        ∀ z ∈ ball (0 : ℂ) 1,
          2 * Complex.I * z * Complex.planarWirtingerDeriv f z =
            Complex.complexPoissonIntegral
              (fun w ↦ boundaryAngularDeriv F w +
                Complex.I * circleHilbertTransform (boundaryAngularDeriv F) w) z) := by
  intro f
  have hconj_cont : Continuous (conj : ℂ → ℂ) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous
  obtain ⟨hdfz, hdfzb⟩ := differentiableOn_partials_complexPoissonIntegral hF.integrable_self
  have hFd_int := hF.integrable_boundaryAngularDeriv
  have hP0_zero : Complex.complexPoissonIntegral (boundaryAngularDeriv F) 0 = 0 := by
    rw [complexPoissonIntegral_zero hFd_int, hF.integral_boundaryAngularDeriv_eq_zero]
  have hfund : ∀ z ∈ ball (0 : ℂ) 1,
      2 * Complex.I * z * Complex.planarWirtingerDeriv f z =
        Complex.complexPoissonIntegral (boundaryAngularDeriv F) z +
          Complex.I * conjPoissonIntegral (boundaryAngularDeriv F) z := by
    intro z hz
    have h1 := (prop_integral_rep_partials hF hz).2.2.1
    have h2 := (complexPoissonIntegral_add_I_mul_conjPoissonIntegral hFd_int hz).symm
    rw [hP0_zero, neg_zero, zero_add] at h2
    calc
      2 * Complex.I * z * Complex.planarWirtingerDeriv f z
          = 2 * (Complex.I * z * Complex.planarWirtingerDeriv f z) := by ring
      _ = 2 * boundaryRieszProj (boundaryAngularDeriv F) z := by rw [h1]
      _ = Complex.complexPoissonIntegral (boundaryAngularDeriv F) z +
            Complex.I * conjPoissonIntegral (boundaryAngularDeriv F) z := h2
  have hpoisson_id : Integrable (circleHilbertTransform (boundaryAngularDeriv F))
      Complex.unitCircleMeasure →
      ∀ z ∈ ball (0 : ℂ) 1,
        2 * Complex.I * z * Complex.planarWirtingerDeriv f z =
          Complex.complexPoissonIntegral
            (fun w ↦ boundaryAngularDeriv F w +
              Complex.I * circleHilbertTransform (boundaryAngularDeriv F) w) z := by
    intro hH_int z hz
    rw [hfund z hz, ← mashreghi_theoremA hFd_int hH_int hz,
      ← complexPoissonIntegral_const_mul Complex.I hH_int hz,
      ← complexPoissonIntegral_add hFd_int (hH_int.const_mul Complex.I) hz]
  have hcore : ∀ {G : ℂ → ℂ} (hG : IsBoundaryAC G),
      MemLp (boundaryAngularDeriv G) p Complex.unitCircleMeasure →
      (MemAnalyticHardy p (Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G)) ↔
        MemLp (circleHilbertTransform (boundaryAngularDeriv G)) p Complex.unitCircleMeasure) := by
    intro G hG hG'
    obtain ⟨hdG, _⟩ := differentiableOn_partials_complexPoissonIntegral hG.integrable_self
    have hGd_int := hG.integrable_boundaryAngularDeriv
    have hGP0 : Complex.complexPoissonIntegral (boundaryAngularDeriv G) 0 = 0 := by
      rw [complexPoissonIntegral_zero hGd_int, hG.integral_boundaryAngularDeriv_eq_zero]
    have hGfund : ∀ z ∈ ball (0 : ℂ) 1,
        2 * Complex.I * z *
          Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G) z =
          Complex.complexPoissonIntegral (boundaryAngularDeriv G) z +
            Complex.I * conjPoissonIntegral (boundaryAngularDeriv G) z := by
      intro z hz
      have h1 := (prop_integral_rep_partials hG hz).2.2.1
      have h2 := (complexPoissonIntegral_add_I_mul_conjPoissonIntegral hGd_int hz).symm
      rw [hGP0, neg_zero, zero_add] at h2
      calc
        2 * Complex.I * z *
            Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G) z
            = 2 * (Complex.I * z *
                Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G) z) := by ring
        _ = 2 * boundaryRieszProj (boundaryAngularDeriv G) z := by rw [h1]
        _ = Complex.complexPoissonIntegral (boundaryAngularDeriv G) z +
              Complex.I * conjPoissonIntegral (boundaryAngularDeriv G) z := h2
    constructor
    · intro hmem
      have hzg : MemAnalyticHardy p
          (fun z ↦ z * Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G) z) :=
        (memAnalyticHardy_id_mul_iff hp hdG).mpr hmem
      have h2izg : MemAnalyticHardy p
          (fun z ↦ (2 * Complex.I) *
            (z * Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G) z)) := by
        rw [memAnalyticHardy_iff]
        have hz_iff := memAnalyticHardy_iff.mp hzg
        refine ⟨hp, hz_iff.2.1.const_mul _, ?_⟩
        rw [hardyENorm_const_mul]
        exact ENNReal.mul_lt_top (by simp [← ofReal_norm]) hz_iff.2.2
      obtain ⟨ψ, hψ_mem, hψ_eq⟩ := exists_complexPoissonIntegral_of_memAnalyticHardy h2izg
      have hψ_int := hψ_mem.integrable hp
      have hae_eq : circleHilbertTransform (boundaryAngularDeriv G) =ᵐ[Complex.unitCircleMeasure]
          fun w ↦ -Complex.I * (ψ w - boundaryAngularDeriv G w) := by
        filter_upwards [ae_tendsto_complexPoissonIntegral_radial hψ_int,
          ae_tendsto_complexPoissonIntegral_radial hGd_int,
          ae_tendsto_conjPoissonIntegral_radial hGd_int,
          Complex.ae_mem_unitCircleSet] with w hlim_ψ hlim_P hlim_Q hw
        rw [Complex.unitCircleSet_def] at hw
        have hlim2 : Tendsto
            (fun r : ℝ ↦ Complex.complexPoissonIntegral ψ ((r : ℂ) * w))
            (𝓝[<] (1 : ℝ))
            (𝓝 (boundaryAngularDeriv G w +
              Complex.I * circleHilbertTransform (boundaryAngularDeriv G) w)) := by
          refine (hlim_P.add (hlim_Q.const_mul Complex.I)).congr' ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
          have hz : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
              Complex.norm_of_nonneg hr0.le]
            exact hr1
          rw [← hGfund _ hz, ← hψ_eq _ hz]
          ring
        have hpt := tendsto_nhds_unique hlim_ψ hlim2
        calc
          circleHilbertTransform (boundaryAngularDeriv G) w
              = (-Complex.I * Complex.I) *
                  circleHilbertTransform (boundaryAngularDeriv G) w := by
                rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
          _ = -Complex.I * ((boundaryAngularDeriv G w +
                Complex.I * circleHilbertTransform (boundaryAngularDeriv G) w) -
                boundaryAngularDeriv G w) := by ring
          _ = -Complex.I * (ψ w - boundaryAngularDeriv G w) := by rw [hpt]
      have hrhs_mem : MemLp (fun w ↦ -Complex.I * (ψ w - boundaryAngularDeriv G w))
          p Complex.unitCircleMeasure :=
        (hψ_mem.sub hG').const_mul (-Complex.I)
      exact hrhs_mem.ae_eq hae_eq.symm
    · intro hH_mem
      have hH_int := hH_mem.integrable hp
      let φ : ℂ → ℂ := fun w ↦
        boundaryAngularDeriv G w + Complex.I * circleHilbertTransform (boundaryAngularDeriv G) w
      have hφ_mem : MemLp φ p Complex.unitCircleMeasure := by
        change MemLp (boundaryAngularDeriv G +
          fun w ↦ Complex.I * circleHilbertTransform (boundaryAngularDeriv G) w)
          p Complex.unitCircleMeasure
        exact hG'.add (hH_mem.const_mul Complex.I)
      have hPφ := memHarmonicHardy_complexPoissonIntegral hp hφ_mem
      have heq_ball : EqOn
          (fun z ↦ (2 * Complex.I) *
            (z * Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G) z))
          (Complex.complexPoissonIntegral φ) (ball (0 : ℂ) 1) := by
        intro z hz
        dsimp only
        rw [← mul_assoc, hGfund z hz, ← mashreghi_theoremA hGd_int hH_int hz,
          ← complexPoissonIntegral_const_mul Complex.I hH_int hz,
          ← complexPoissonIntegral_add hGd_int (hH_int.const_mul Complex.I) hz]
      have hfin_2iz : hardyENorm p
          (fun z ↦ (2 * Complex.I) *
            (z * Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G) z)) < ⊤ := by
        rw [hardyENorm_congr_ball heq_ball]
        exact (memHarmonicHardy_iff.mp hPφ).2.2
      rw [hardyENorm_const_mul, show ‖2 * Complex.I‖ₑ = (2 : ℝ≥0∞) by
        rw [← ofReal_norm, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          ENNReal.ofReal_ofNat]] at hfin_2iz
      have hfin_z : hardyENorm p
          (fun z ↦ z * Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G) z) < ⊤ := by
        by_contra htop_z
        rw [not_lt, top_le_iff] at htop_z
        rw [htop_z, ENNReal.mul_top two_ne_zero] at hfin_2iz
        exact lt_irrefl ⊤ hfin_2iz
      refine (memAnalyticHardy_id_mul_iff hp hdG).mp ?_
      rw [memAnalyticHardy_iff]
      exact ⟨hp, differentiableOn_id.mul hdG, hfin_z⟩
  have h1 := hcore hF hF'
  let Fc : ℂ → ℂ := fun w ↦ conj (F w)
  have hFc : IsBoundaryAC Fc := hF.conj_comp
  have hFc_ang : boundaryAngularDeriv Fc = fun w ↦ conj (boundaryAngularDeriv F w) :=
    funext (boundaryAngularDeriv_conj F)
  have hFc' : MemLp (boundaryAngularDeriv Fc) p Complex.unitCircleMeasure := by
    rw [hFc_ang]
    exact MemLp.mono' hF'.norm (hconj_cont.comp_aestronglyMeasurable hF'.aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ by rw [RCLike.norm_conj])
  have h2_Fc := hcore hFc hFc'
  have heq_fzb : EqOn (Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral Fc))
      (fun z ↦ conj (Complex.planarWirtingerDerivBar f z)) (ball (0 : ℂ) 1) := by
    intro z hz
    have heq_nhds : Complex.complexPoissonIntegral Fc =ᶠ[𝓝 z] fun ζ ↦ conj (f ζ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      exact complexPoissonIntegral_conj hF.integrable_self hζ
    have hd1 : Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral Fc) z =
        Complex.planarWirtingerDeriv (fun ζ ↦ conj (f ζ)) z := by
      simp only [Complex.planarWirtingerDeriv_eq_fderiv, heq_nhds.fderiv_eq]
    rw [hd1, planarWirtingerDeriv_conj_comp]
  have hH_conj_iff : MemLp (circleHilbertTransform (boundaryAngularDeriv Fc))
      p Complex.unitCircleMeasure ↔
      MemLp (circleHilbertTransform (boundaryAngularDeriv F)) p Complex.unitCircleMeasure := by
    rw [hFc_ang]
    have hae := ae_circleHilbertTransform_conj hFd_int
    constructor
    · intro hm
      have hmc := hm.ae_eq hae
      have h1_m := MemLp.mono' hmc.norm
        (hconj_cont.comp_aestronglyMeasurable hmc.aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ by rw [RCLike.norm_conj])
      simpa using h1_m
    · intro hm
      have hmc := MemLp.mono' hm.norm
        (hconj_cont.comp_aestronglyMeasurable hm.aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ by rw [RCLike.norm_conj])
      exact hmc.ae_eq hae.symm
  have h2 : MemAnalyticHardy p (fun z ↦ conj (Complex.planarWirtingerDerivBar f z)) ↔
      MemLp (circleHilbertTransform (boundaryAngularDeriv F)) p Complex.unitCircleMeasure := by
    rw [← memAnalyticHardy_congr_ball heq_fzb, h2_Fc, hH_conj_iff]
  exact ⟨h1, h2, ⟨fun h ↦ h1.mp h.1, fun hH ↦ ⟨h1.mpr hH, h2.mpr hH⟩⟩, hpoisson_id⟩

/-- **Theorem 2.1 (2)** (`main.tex:520-525`): at $p = 1$ or $p = \infty$, for
absolutely continuous $F$ on $\mathbb{T}$ with $\dot{F} \in L^p(\mathbb{T})$ and $f = P[F]$, both
$f_z$ and $\overline{f_{\bar{z}}}$ belong to $H^p(\mathbb{D})$ if and only if
$H(\dot{F}) \in L^p(\mathbb{T})$; moreover, under either equivalent condition,
$2 i z f_z(z) = P[\dot{F} + i H(\dot{F})](z)$ for all $z \in \mathbb{D}$. -/
theorem main1_part2 {p : ℝ≥0∞} (hp : p = 1 ∨ p = ⊤) {F : ℂ → ℂ} (hF : IsBoundaryAC F)
    (hF' : MemLp (boundaryAngularDeriv F) p Complex.unitCircleMeasure) :
    let f : ℂ → ℂ := Complex.complexPoissonIntegral F
    ((MemAnalyticHardy p (Complex.planarWirtingerDeriv f) ∧
        MemAnalyticHardy p (fun z ↦ conj (Complex.planarWirtingerDerivBar f z))) ↔
      MemLp (circleHilbertTransform (boundaryAngularDeriv F)) p Complex.unitCircleMeasure) ∧
      (MemLp (circleHilbertTransform (boundaryAngularDeriv F)) p Complex.unitCircleMeasure →
        ∀ z ∈ ball (0 : ℂ) 1,
          2 * Complex.I * z * Complex.planarWirtingerDeriv f z =
            Complex.complexPoissonIntegral
              (fun w ↦ boundaryAngularDeriv F w +
                Complex.I * circleHilbertTransform (boundaryAngularDeriv F) w) z) := by
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> simp
  obtain ⟨_, _, hiff, hid⟩ := main1_part2_general hp1 hF hF'
  exact ⟨hiff, fun hH ↦ hid (hH.integrable hp1)⟩

/-- **Corollary 2.2** (`main.tex:557-565`): for absolutely continuous $F$ on
$\mathbb{T}$ with $\dot{F} \in L^p(\mathbb{T})$ and $f = P[F]$:
1. if $1 < p < \infty$, then $r f_r \in h^p(\mathbb{D})$;
2. if $p = 1$ or $p = \infty$ (and in fact for every $1 \le p \le \infty$),
   $r f_r \in h^p(\mathbb{D}) \iff H(\dot{F}) \in L^p(\mathbb{T})$. -/
theorem main2_polarRadialDeriv {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ℂ → ℂ} (hF : IsBoundaryAC F)
    (hF' : MemLp (boundaryAngularDeriv F) p Complex.unitCircleMeasure) :
    let f : ℂ → ℂ := Complex.complexPoissonIntegral F
    ((1 < p ∧ p < ⊤) → MemHarmonicHardy p (scaledPolarRadialDeriv f)) ∧
      (MemHarmonicHardy p (scaledPolarRadialDeriv f) ↔
        MemLp (circleHilbertTransform (boundaryAngularDeriv F)) p Complex.unitCircleMeasure) := by
  intro f
  have hf_harm := harmonicOnNhd_complexPoissonIntegral_of_integrable hF.integrable_self
  obtain ⟨_, hr_harm, _⟩ := harmonicOnNhd_polarThetaDeriv_and_conjugate hf_harm
  obtain ⟨hdfz, _⟩ := differentiableOn_partials_complexPoissonIntegral hF.integrable_self
  obtain ⟨_, hθ_mem, _, _⟩ := zhu_lemma_polarThetaDeriv hp hF hF'
  obtain ⟨hfz_iff, _, _, _⟩ := main1_part2_general hp hF hF'
  have hr_iff_fz : MemHarmonicHardy p (scaledPolarRadialDeriv f) ↔
      MemAnalyticHardy p (Complex.planarWirtingerDeriv f) := by
    constructor
    · intro hr_mem
      have h2iz : hardyENorm p (fun z ↦ (2 * Complex.I) * (z * Complex.planarWirtingerDeriv f z)) <
          ⊤ := by
        have heq : EqOn (fun z ↦ (2 * Complex.I) * (z * Complex.planarWirtingerDeriv f z))
            (fun z ↦ polarThetaDeriv f z + Complex.I * scaledPolarRadialDeriv f z)
            (ball (0 : ℂ) 1) := fun z _ ↦ by
          dsimp only
          rw [← mul_assoc]
          exact two_mul_I_mul_planarWirtingerDeriv_eq f z
        rw [hardyENorm_congr_ball heq]
        have hθ_i := memHarmonicHardy_iff.mp hθ_mem
        have hr_i := memHarmonicHardy_iff.mp hr_mem
        by_cases htop : p = ⊤
        · subst htop
          rw [hardyENorm_top]
          refine lt_of_le_of_lt (b := hardyENorm ⊤ (polarThetaDeriv f) +
              hardyENorm ⊤ (scaledPolarRadialDeriv f)) (iSup_le fun ⟨z, hz⟩ ↦ ?_)
            (ENNReal.add_lt_top.mpr ⟨hθ_i.2.2, hr_i.2.2⟩)
          rw [← eNorm_eq_nnNorm]
          refine (eNorm_add_le _ _).trans ?_
          rw [eNorm_mul, show ‖Complex.I‖ₑ = 1 by simp [← ofReal_norm], one_mul,
            eNorm_eq_nnNorm, eNorm_eq_nnNorm, hardyENorm_top, hardyENorm_top]
          exact add_le_add
            (le_iSup (fun ζ : ball (0 : ℂ) 1 ↦ (‖polarThetaDeriv f ζ.1‖₊ : ℝ≥0∞)) ⟨z, hz⟩)
            (le_iSup (fun ζ : ball (0 : ℂ) 1 ↦ (‖scaledPolarRadialDeriv f ζ.1‖₊ : ℝ≥0∞)) ⟨z, hz⟩)
        · rw [hardyENorm_of_ne_top htop]
          refine lt_of_le_of_lt (b := hardyENorm p (polarThetaDeriv f) +
              hardyENorm p (scaledPolarRadialDeriv f)) (iSup_le fun r ↦ ?_)
            (ENNReal.add_lt_top.mpr ⟨hθ_i.2.2, hr_i.2.2⟩)
          have hae_s : (fun w ↦ polarThetaDeriv f ((r.1 : ℂ) * w) +
                Complex.I * scaledPolarRadialDeriv f ((r.1 : ℂ) * w)) =ᵐ[Complex.unitCircleMeasure]
              (fun w ↦ polarThetaDeriv f ((r.1 : ℂ) * w)) +
                Complex.I • fun w ↦ scaledPolarRadialDeriv f ((r.1 : ℂ) * w) :=
            Eventually.of_forall fun _ ↦ rfl
          rw [eLpNorm_congr_ae hae_s]
          refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
          · rw [hardyENorm_of_ne_top htop]
            exact le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
              eLpNorm (fun w ↦ polarThetaDeriv f ((s.1 : ℂ) * w)) p Complex.unitCircleMeasure) r
          · rw [eLpNorm_const_smul, show ‖Complex.I‖ₑ = 1 by simp [← ofReal_norm], one_mul,
              hardyENorm_of_ne_top htop]
            exact le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
              eLpNorm (fun w ↦ scaledPolarRadialDeriv f ((s.1 : ℂ) * w))
                p Complex.unitCircleMeasure) r
      rw [hardyENorm_const_mul, show ‖2 * Complex.I‖ₑ = (2 : ℝ≥0∞) by
        rw [← ofReal_norm, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          ENNReal.ofReal_ofNat]] at h2iz
      have hfin_z : hardyENorm p (fun z ↦ z * Complex.planarWirtingerDeriv f z) < ⊤ := by
        by_contra htop_z
        rw [not_lt, top_le_iff] at htop_z
        rw [htop_z, ENNReal.mul_top two_ne_zero] at h2iz
        exact lt_irrefl ⊤ h2iz
      refine (memAnalyticHardy_id_mul_iff hp hdfz).mp ?_
      rw [memAnalyticHardy_iff]
      exact ⟨hp, differentiableOn_id.mul hdfz, hfin_z⟩
    · intro hfz_mem
      have hzg_fin := (memAnalyticHardy_iff.mp
        ((memAnalyticHardy_id_mul_iff hp hdfz).mpr hfz_mem)).2.2
      have hθ_i := memHarmonicHardy_iff.mp hθ_mem
      rw [memHarmonicHardy_iff]
      refine ⟨hp, hr_harm, ?_⟩
      have heq_r : EqOn (scaledPolarRadialDeriv f)
          (fun z ↦ -Complex.I * ((2 * Complex.I) * (z * Complex.planarWirtingerDeriv f z) -
            polarThetaDeriv f z)) (ball (0 : ℂ) 1) := fun z _ ↦ by
        have hrel := two_mul_I_mul_planarWirtingerDeriv_eq f z
        exact mul_left_cancel₀ Complex.I_ne_zero (by
          calc
            Complex.I * scaledPolarRadialDeriv f z
                = 2 * Complex.I * z * Complex.planarWirtingerDeriv f z -
                    polarThetaDeriv f z := by linear_combination -hrel
            _ = (-(Complex.I * Complex.I)) *
                  ((2 * Complex.I) * (z * Complex.planarWirtingerDeriv f z) -
                    polarThetaDeriv f z) := by rw [Complex.I_mul_I]; ring
            _ = Complex.I * (-Complex.I *
                  ((2 * Complex.I) * (z * Complex.planarWirtingerDeriv f z) -
                    polarThetaDeriv f z)) := by ring)
      rw [hardyENorm_congr_ball heq_r, hardyENorm_const_mul,
        show ‖-Complex.I‖ₑ = 1 by simp [← ofReal_norm], one_mul]
      have h2iz_fin : hardyENorm p
          (fun z ↦ (2 * Complex.I) * (z * Complex.planarWirtingerDeriv f z)) < ⊤ := by
        rw [hardyENorm_const_mul]
        exact ENNReal.mul_lt_top (by simp [← ofReal_norm]) hzg_fin
      by_cases htop : p = ⊤
      · subst htop
        rw [hardyENorm_top]
        refine lt_of_le_of_lt
          (b := hardyENorm ⊤ (fun z ↦ (2 * Complex.I) * (z * Complex.planarWirtingerDeriv f z)) +
            hardyENorm ⊤ (polarThetaDeriv f))
          (iSup_le fun ⟨z, hz⟩ ↦ ?_) (ENNReal.add_lt_top.mpr ⟨h2iz_fin, hθ_i.2.2⟩)
        rw [← eNorm_eq_nnNorm, ← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
        rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
          eNorm_eq_nnNorm, eNorm_eq_nnNorm, hardyENorm_top, hardyENorm_top]
        exact add_le_add
          (le_iSup (fun ζ : ball (0 : ℂ) 1 ↦
            (‖(2 * Complex.I) * (ζ.1 * Complex.planarWirtingerDeriv f ζ.1)‖₊ : ℝ≥0∞)) ⟨z, hz⟩)
          (le_iSup (fun ζ : ball (0 : ℂ) 1 ↦ (‖polarThetaDeriv f ζ.1‖₊ : ℝ≥0∞)) ⟨z, hz⟩)
      · rw [hardyENorm_of_ne_top htop]
        refine lt_of_le_of_lt
          (b := hardyENorm p (fun z ↦ (2 * Complex.I) * (z * Complex.planarWirtingerDeriv f z)) +
            hardyENorm p (polarThetaDeriv f))
          (iSup_le fun r ↦ ?_) (ENNReal.add_lt_top.mpr ⟨h2iz_fin, hθ_i.2.2⟩)
        refine (eLpNorm_sub_le hp).trans (add_le_add ?_ ?_)
        · rw [hardyENorm_of_ne_top htop]
          exact le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
            eLpNorm (fun w ↦ (2 * Complex.I) *
              (((s.1 : ℂ) * w) * Complex.planarWirtingerDeriv f ((s.1 : ℂ) * w)))
              p Complex.unitCircleMeasure) r
        · rw [hardyENorm_of_ne_top htop]
          exact le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
            eLpNorm (fun w ↦ polarThetaDeriv f ((s.1 : ℂ) * w)) p Complex.unitCircleMeasure) r
  have hiff := hr_iff_fz.trans hfz_iff
  refine ⟨fun ⟨hp1, hptop⟩ ↦ ?_, hiff⟩
  obtain ⟨_, _, hm⟩ := main1_part1 hp1 hptop
  exact hr_iff_fz.mpr (hm F hF hF').1

/-! ### Theorem C (`\label{Zhu-2}`, `main.tex:500-504`) -/

private lemma hardyENorm_lt_top_of_linear_bound {p : ℝ≥0∞} (hp : 1 ≤ p) {u v : ℂ → ℂ}
    (hu : ContinuousOn u (ball (0 : ℂ) 1)) (hv : ContinuousOn v (ball (0 : ℂ) 1))
    (hv_fin : hardyENorm p v < ⊤) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpt : ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ ≤ a * ‖v z‖ + b) :
    hardyENorm p u < ⊤ := by
  by_cases htop : p = ⊤
  · subst htop
    rw [hardyENorm_top]
    refine lt_of_le_of_lt (b := ENNReal.ofReal a * hardyENorm ⊤ v + ENNReal.ofReal b)
      (iSup_le fun ⟨z, hz⟩ ↦ ?_)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv_fin,
        ENNReal.ofReal_lt_top⟩)
    rw [← eNorm_eq_nnNorm, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (hpt z hz)).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg ha (norm_nonneg _)) hb, ENNReal.ofReal_mul ha,
      ofReal_norm, eNorm_eq_nnNorm, hardyENorm_top]
    exact add_le_add_left
      (mul_le_mul_right (le_iSup (fun ζ : ball (0 : ℂ) 1 ↦ (‖v ζ.1‖₊ : ℝ≥0∞)) ⟨z, hz⟩) _) _
  · rw [hardyENorm_of_ne_top htop]
    refine lt_of_le_of_lt (b := ENNReal.ofReal a * hardyENorm p v + ENNReal.ofReal b)
      (iSup_le fun r ↦ ?_)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv_fin,
        ENNReal.ofReal_lt_top⟩)
    have hm_u := (memLp_radial_slice_of_continuousOn (p := p) hu
      r.2.1.le r.2.2).aestronglyMeasurable
    have hm_v := (memLp_radial_slice_of_continuousOn (p := p) hv
      r.2.1.le r.2.2).aestronglyMeasurable
    have hdom : eLpNorm (fun w ↦ u ((r.1 : ℂ) * w)) p Complex.unitCircleMeasure ≤
        eLpNorm (fun w : ℂ ↦ ((a * ‖v ((r.1 : ℂ) * w)‖ + b : ℝ) : ℂ))
          p Complex.unitCircleMeasure := by
      refine eLpNorm_mono_ae hm_u ?_
      filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
      rw [Complex.unitCircleSet_def] at hw
      have hz : (r.1 : ℂ) * w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
          Complex.norm_of_nonneg r.2.1.le]
        exact r.2.2
      rw [Complex.norm_of_nonneg (by positivity)]
      exact hpt _ hz
    have hsplit : (fun w : ℂ ↦ ((a * ‖v ((r.1 : ℂ) * w)‖ + b : ℝ) : ℂ)) =
        ((a : ℂ) • fun w : ℂ ↦ (‖v ((r.1 : ℂ) * w)‖ : ℂ)) + fun _ ↦ (b : ℂ) := by
      ext w; push_cast; simp
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    refine hdom.trans ?_
    rw [hsplit]
    refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_of_nonneg ha]
      have heq_n : eLpNorm (fun w : ℂ ↦ (‖v ((r.1 : ℂ) * w)‖ : ℂ)) p Complex.unitCircleMeasure =
          eLpNorm (fun w : ℂ ↦ v ((r.1 : ℂ) * w)) p Complex.unitCircleMeasure :=
        eLpNorm_congr_norm_ae
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hm_v.norm) hm_v
          (Eventually.of_forall fun _ ↦ Complex.norm_of_nonneg (norm_nonneg _))
      rw [heq_n, hardyENorm_of_ne_top htop]
      exact mul_le_mul_right
        (le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
          eLpNorm (fun w ↦ v ((s.1 : ℂ) * w)) p Complex.unitCircleMeasure) r) _
    · rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow,
        mul_one, ← ofReal_norm, Complex.norm_of_nonneg hb]

/-- **Theorem C** (`main.tex:500-504`, citing Zhu and Chen--Ponnusamy--Wang):
for every $p \in [1, \infty]$, if $F$ is absolutely continuous on $\mathbb{T}$ with
$\dot{F} \in L^p(\mathbb{T})$ and $f = P[F]$ is $(K, K')$-elliptic on $\mathbb{D}$ ($K \ge 1$,
$K' \ge 0$), then both $f_z$ and $\overline{f_{\bar{z}}}$ belong to $H^p(\mathbb{D})$. -/
theorem zhu_cpw_theoremC {p : ℝ≥0∞} (hp : 1 ≤ p) {K K' : ℝ} {F : ℂ → ℂ}
    (hF : IsBoundaryAC F) (hF' : MemLp (boundaryAngularDeriv F) p Complex.unitCircleMeasure)
    (hell : Complex.IsEllipticOn K K' (Complex.complexPoissonIntegral F) (ball (0 : ℂ) 1)) :
    let f : ℂ → ℂ := Complex.complexPoissonIntegral F
    MemAnalyticHardy p (Complex.planarWirtingerDeriv f) ∧
      MemAnalyticHardy p (fun z ↦ conj (Complex.planarWirtingerDerivBar f z)) := by
  intro f
  have hK1 : 1 ≤ K := hell.one_le
  have hK1_pos : 0 < K + 1 := by linarith
  have hf_harm := harmonicOnNhd_complexPoissonIntegral_of_integrable hF.integrable_self
  have hf_c1 : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1) :=
    fun z hz ↦ ((hf_harm z hz).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffWithinAt
  have hcp := hell.norm_planarWirtingerDerivBar_le_of_contDiffOn isOpen_ball hf_c1
  obtain ⟨hdfz, hdfzb⟩ := differentiableOn_partials_complexPoissonIntegral hF.integrable_self
  obtain ⟨_, hθ_mem, _, _⟩ := zhu_lemma_polarThetaDeriv hp hF hF'
  have hθ_iff := memHarmonicHardy_iff.mp hθ_mem
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hdfz.continuousOn.mono (closedBall_subset_ball (by norm_num)))
  set C₀ : ℝ := Real.sqrt K' / 2 + max M₀ 0
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hpt_fz : ∀ z ∈ ball (0 : ℂ) 1,
      ‖Complex.planarWirtingerDeriv f z‖ ≤ (K + 1) * ‖polarThetaDeriv f z‖ + C₀ := by
    intro z hz
    rcases le_or_gt ‖z‖ (1 / 2) with hsmall | hlarge
    · have hm0 : ‖Complex.planarWirtingerDeriv f z‖ ≤ max M₀ 0 :=
        (hM₀ z (mem_closedBall_zero_iff.mpr hsmall)).trans (le_max_left _ _)
      have hnn : 0 ≤ (K + 1) * ‖polarThetaDeriv f z‖ + Real.sqrt K' / 2 := by positivity
      dsimp only [C₀]
      linarith
    · have hθ_low : ‖z‖ * (‖Complex.planarWirtingerDeriv f z‖ -
          ‖Complex.planarWirtingerDerivBar f z‖) ≤ ‖polarThetaDeriv f z‖ := by
        rw [polarThetaDeriv_def, norm_mul, Complex.norm_I, one_mul]
        have htri := norm_sub_norm_le (z * Complex.planarWirtingerDeriv f z)
          (conj z * Complex.planarWirtingerDerivBar f z)
        rw [norm_mul, norm_mul, RCLike.norm_conj, ← mul_sub] at htri
        exact htri
      have hdiff_le : ‖Complex.planarWirtingerDeriv f z‖ -
          ‖Complex.planarWirtingerDerivBar f z‖ ≤ 2 * ‖polarThetaDeriv f z‖ := by
        have h1 : (1 / 2 : ℝ) * (‖Complex.planarWirtingerDeriv f z‖ -
            ‖Complex.planarWirtingerDerivBar f z‖) ≤ ‖polarThetaDeriv f z‖ := by
          rcases le_or_gt 0 (‖Complex.planarWirtingerDeriv f z‖ -
              ‖Complex.planarWirtingerDerivBar f z‖) with hnn | hneg
          · exact (mul_le_mul_of_nonneg_right hlarge.le hnn).trans hθ_low
          · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hneg.le).trans (norm_nonneg _)
        linarith
      have hbar_le := hcp z hz
      have hmul_bar := mul_le_mul_of_nonneg_left hbar_le hK1_pos.le
      field_simp [hK1_pos.ne'] at hmul_bar
      have hfz_bound : 2 * ‖Complex.planarWirtingerDeriv f z‖ ≤
          2 * (K + 1) * ‖polarThetaDeriv f z‖ + Real.sqrt K' := by
        have hm2 := mul_le_mul_of_nonneg_left hdiff_le hK1_pos.le
        nlinarith
      have hmax0 : 0 ≤ max M₀ 0 := le_max_right _ _
      dsimp only [C₀]
      linarith
  have hpt_fzb : ∀ z ∈ ball (0 : ℂ) 1,
      ‖conj (Complex.planarWirtingerDerivBar f z)‖ ≤
        1 * ‖Complex.planarWirtingerDeriv f z‖ + Real.sqrt K' / (K + 1) := by
    intro z hz
    rw [RCLike.norm_conj, one_mul]
    have hbar_le := hcp z hz
    have hk_le : (K - 1) / (K + 1) ≤ 1 := (div_le_one hK1_pos).mpr (by linarith)
    have hm := mul_le_of_le_one_left (norm_nonneg (Complex.planarWirtingerDeriv f z)) hk_le
    linarith
  have hfz_fin := hardyENorm_lt_top_of_linear_bound hp hdfz.continuousOn
    hθ_iff.2.1.continuousOn hθ_iff.2.2 hK1_pos.le hC₀_nn hpt_fz
  have hfzb_fin := hardyENorm_lt_top_of_linear_bound hp hdfzb.continuousOn
    hdfz.continuousOn hfz_fin zero_le_one (by positivity) hpt_fzb
  exact ⟨memAnalyticHardy_iff.mpr ⟨hp, hdfz, hfz_fin⟩,
    memAnalyticHardy_iff.mpr ⟨hp, hdfzb, hfzb_fin⟩⟩

end Papers.arxiv_2302_09623
