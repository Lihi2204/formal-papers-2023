module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloš Arsenović, Jelena Gajić,
   "Schwarz-Pick Lemma for $(\alpha, \beta)$-Harmonic Functions in the Unit Disc",
   arXiv:2312.06894, https://arxiv.org/abs/2312.06894. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06894.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.HarmonicMapping.Elliptic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2312_06894.KernelEstimates

/-!
# Differentiation Under the Integral, Harmonicity, and First-Order Derivative Formulas

This module proves `C^\infty(\mathbb{D})` regularity and term-by-term Wirtinger differentiation
under the integral sign for `(\alpha, \beta)`-Poisson integrals, deduces
`P_{\alpha,\beta}[f] \in h_{\alpha,\beta}(\mathbb{D})`, and establishes Proposition
`\ref{DPfformula}` (`\eqref{Dfz}`, `\eqref{Df0}`, `\eqref{Df0new}`), `\eqref{brisati}`, and
Lemma `\ref{Maxeta}` (`\eqref{maxeta}`), together with the mixed higher-order derivative
integral formula needed in Section 3.

## Main declarations

* `norm_fderiv_eq_planarWirtinger_add_bar`, `isGreatest_norm_fderiv_unitCircleSet`:
  equation `\eqref{normDf}` equating `\|Df(z)\|` with
  `\sup_{|\zeta|=1} |Df(z)\zeta| = |f_z(z)| + |f_{\bar z}(z)|`.
* `isAlphaBetaHarmonic_alphaBetaKernel_mul_star`, `contDiffOn_alphaBetaPoissonIntegral`,
  `isAlphaBetaHarmonic_alphaBetaPoissonIntegral`: `C^\infty(\mathbb{D})` regularity and
  `(\alpha, \beta)`-harmonicity of `P_{\alpha,\beta}[f]` for `f \in L^1(\mathbb{T})`.
* `mixedWirtingerDeriv_alphaBetaPoissonIntegral`: iterated differentiation under the integral sign
  for `\partial^k \overline{\partial}^l P_{\alpha,\beta}[f]`.
* `norm_fderiv_alphaBetaPoissonIntegral`, `norm_fderiv_alphaBetaPoissonIntegral_zero`,
  `norm_fderiv_alphaBetaPoissonIntegral_zero_eq_norm_mul_originFunc`: Proposition `\ref{DPfformula}`
  (`\eqref{Dfz}`, `\eqref{Df0}`, `\eqref{Df0new}`).
* `isGreatest_norm_mul_star_add_mul`, `isGreatest_alphaBetaOriginFunc_unitCircleMeasure`,
  `isGreatest_alphaBetaOriginFunc`: `\eqref{brisati}` and Lemma `\ref{Maxeta}` (`\eqref{maxeta}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.06894`):
* Section 1 (`main.tex:119-121`): `norm_fderiv_eq_planarWirtinger_add_bar`,
  `isGreatest_norm_fderiv_unitCircleSet` (`\eqref{normDf}`).
* Section 2 (`main.tex:225-229`, `262-301`, `311-352`):
  `isAlphaBetaHarmonic_alphaBetaPoissonIntegral`, `norm_fderiv_alphaBetaPoissonIntegral`
  (`\label{DPfformula}`, `\eqref{Dfz}`), `norm_fderiv_alphaBetaPoissonIntegral_zero`
  (`\eqref{Df0}`), `norm_fderiv_alphaBetaPoissonIntegral_zero_eq_norm_mul_originFunc`
  (`\eqref{Df0new}`), `isGreatest_norm_mul_star_add_mul` (`\eqref{brisati}`),
  `isGreatest_alphaBetaOriginFunc` (`\label{Maxeta}`, `\eqref{maxeta}`).
* Section 3 (`main.tex:617`): `mixedWirtingerDeriv_alphaBetaPoissonIntegral`.

## Formalization Notes

None in the declarations of this module.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff InnerProductSpace Real

namespace Papers.arxiv_2312_06894

/-! ### Operator Norm of the Derivative (`\eqref{normDf}`) -/

section DerivativeOperatorNorm

/-- **Equation `\eqref{normDf}` (Wirtinger formula)**: for any `f : ℂ → ℂ` and `z : ℂ`,
`\|Df(z)\| = |f_z(z)| + |f_{\bar z}(z)|`. -/
theorem norm_fderiv_eq_planarWirtinger_add_bar (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ = ‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖ := by
  rw [Complex.norm_fderiv_eq_maxDirectionalStretch, Complex.maxDirectionalStretch_apply]

/-- **Equation `\eqref{normDf}` (supremum on `\mathbb{T}`)**: `\|Df(z)\|` is the maximum of
`\|Df(z) \zeta\|` over `\zeta \in \mathbb{T}`. -/
theorem isGreatest_norm_fderiv_unitCircleSet (f : ℂ → ℂ) (z : ℂ) :
    IsGreatest ((fun ζ : ℂ ↦ ‖fderiv ℝ f z ζ‖) '' unitCircleSet) ‖fderiv ℝ f z‖ := by
  have hsp : unitCircleSet = Metric.sphere (0 : ℂ) 1 := by
    ext ζ
    simp [mem_unitCircleSet_iff]
  rw [hsp, Complex.norm_fderiv_eq_maxDirectionalStretch]
  exact Complex.isGreatest_norm_fderiv_sphere_one f z

end DerivativeOperatorNorm

/-! ### Differentiation Under the Integral Sign on `diskCircleProdSet` -/

section ParametricIntegralSmoothness

private def diskCircleProdSet : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | ‖p.1‖ * ‖p.2‖ < 1}

private lemma isOpen_diskCircleProdSet : IsOpen diskCircleProdSet :=
  isOpen_lt ((continuous_norm.comp continuous_fst).mul (continuous_norm.comp continuous_snd))
    continuous_const

private lemma mem_diskCircleProdSet_of_mem_unitCircle {z ζ : ℂ} (hz : z ∈ openUnitDisk)
    (hζ : ζ ∈ unitCircleSet) : (z, ζ) ∈ diskCircleProdSet := by
  rw [diskCircleProdSet, mem_ofPred_eq, mem_unitCircleSet_iff.mp hζ, mul_one]
  exact mem_openUnitDisk_iff.mp hz

private lemma isCompact_unitCircleSet : IsCompact unitCircleSet := by
  have hsp : unitCircleSet = Metric.sphere (0 : ℂ) 1 := by
    ext ζ
    simp [mem_unitCircleSet_iff]
  rw [hsp]
  exact isCompact_sphere (0 : ℂ) 1

private lemma closedBall_prod_unitCircle_subset {z₀ : ℂ} (hz₀ : z₀ ∈ openUnitDisk) :
    closedBall z₀ ((1 - ‖z₀‖) / 2) ×ˢ unitCircleSet ⊆ diskCircleProdSet := by
  rintro ⟨z, ζ⟩ ⟨hz, hζ⟩
  have hz1 : ‖z₀‖ < 1 := mem_openUnitDisk_iff.mp hz₀
  have hdist : ‖z - z₀‖ ≤ (1 - ‖z₀‖) / 2 := mem_closedBall_iff_norm.mp hz
  have hz_lt : ‖z‖ < 1 := by
    have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_le_norm_sub_add z z₀
    linarith
  rw [diskCircleProdSet, mem_ofPred_eq, mem_unitCircleSet_iff.mp hζ, mul_one]
  exact hz_lt

private lemma kernel_aestronglyMeasurable {K : ℂ → ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet) {z : ℂ} (hz : z ∈ openUnitDisk) :
    AEStronglyMeasurable (fun ζ ↦ K z ζ) unitCircleMeasure := by
  rw [Complex.aestronglyMeasurable_unitCircleMeasure_iff]
  have hcont : Continuous fun θ : ℝ ↦ K z (unitCircleParam θ) := by
    refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
    have hmem : (z, unitCircleParam θ) ∈ diskCircleProdSet := by
      rw [diskCircleProdSet, mem_ofPred_eq, Complex.norm_unitCircleParam, mul_one]
      exact mem_openUnitDisk_iff.mp hz
    have hK_at : ContinuousAt K.uncurry (z, unitCircleParam θ) :=
      hK.continuousOn.continuousAt (isOpen_diskCircleProdSet.mem_nhds hmem)
    have hpair : ContinuousAt (fun t : ℝ ↦ (z, unitCircleParam t)) θ :=
      continuousAt_const.prodMk Complex.continuous_unitCircleParam.continuousAt
    exact ContinuousAt.comp (g := K.uncurry) (f := fun t : ℝ ↦ (z, unitCircleParam t)) hK_at hpair
  exact hcont.aestronglyMeasurable

private lemma kernel_mul_integrable {K : ℂ → ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    Integrable (fun ζ ↦ K z ζ * φ ζ) unitCircleMeasure := by
  have hmeas : AEStronglyMeasurable (fun ζ ↦ K z ζ * φ ζ) unitCircleMeasure :=
    (kernel_aestronglyMeasurable hK hz).mul hφ.aestronglyMeasurable
  have hcomp : IsCompact (closedBall z ((1 - ‖z‖) / 2) ×ˢ unitCircleSet) :=
    (isCompact_closedBall z _).prod isCompact_unitCircleSet
  have hcont_K : ContinuousOn K.uncurry (closedBall z ((1 - ‖z‖) / 2) ×ˢ unitCircleSet) :=
    hK.continuousOn.mono (closedBall_prod_unitCircle_subset hz)
  obtain ⟨B, hB⟩ := hcomp.bddAbove_image hcont_K.norm
  set M : ℝ := max B 0
  have hae : ∀ᵐ ζ ∂unitCircleMeasure, ‖K z ζ * φ ζ‖ ≤ M * ‖φ ζ‖ := by
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hmem : (z, ζ) ∈ closedBall z ((1 - ‖z‖) / 2) ×ˢ unitCircleSet := by
      refine ⟨mem_closedBall_self ?_, hζ⟩
      have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
      linarith
    have hK_bd : ‖K z ζ‖ ≤ M :=
      le_trans (hB (mem_image_of_mem _ hmem)) (le_max_left _ _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hK_bd (norm_nonneg _)
  exact (hφ.norm.const_mul M).mono' hmeas hae

private lemma reCLM_opNorm_le_one : ‖Complex.reCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [Complex.reCLM_apply, Real.norm_eq_abs, one_mul]
  exact Complex.abs_re_le_norm z

private lemma imCLM_opNorm_le_one : ‖Complex.imCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [Complex.imCLM_apply, Real.norm_eq_abs, one_mul]
  exact Complex.abs_im_le_norm z

private lemma opNorm_smulRight_le_aux (c : ℂ →L[ℝ] ℝ) (w : ℂ) :
    ‖c.smulRight w‖ ≤ ‖c‖ * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul]
  calc ‖c v‖ * ‖w‖ ≤ (‖c‖ * ‖v‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (c.le_opNorm v) (norm_nonneg w)
    _ = ‖c‖ * ‖w‖ * ‖v‖ := by ring

private def kernelD1 (K : ℂ → ℂ → ℂ) (z ζ : ℂ) : ℂ :=
  fderiv ℝ K.uncurry (z, ζ) (1, 0)

private def kernelDI (K : ℂ → ℂ → ℂ) (z ζ : ℂ) : ℂ :=
  fderiv ℝ K.uncurry (z, ζ) (I, 0)

private def kernelDz (K : ℂ → ℂ → ℂ) (z ζ : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (kernelD1 K z ζ - I * kernelDI K z ζ)

private def kernelDzBar (K : ℂ → ℂ → ℂ) (z ζ : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (kernelD1 K z ζ + I * kernelDI K z ζ)

private lemma contDiffOn_kernelD1 {K : ℂ → ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet) :
    ContDiffOn ℝ ∞ (kernelD1 K).uncurry diskCircleProdSet := by
  rw [contDiffOn_infty]
  intro m
  have hm : (m : WithTop ℕ∞) + 1 ≤ ∞ := by exact_mod_cast le_top
  exact (hK.fderiv_of_isOpen isOpen_diskCircleProdSet hm).clm_apply contDiffOn_const

private lemma contDiffOn_kernelDI {K : ℂ → ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet) :
    ContDiffOn ℝ ∞ (kernelDI K).uncurry diskCircleProdSet := by
  rw [contDiffOn_infty]
  intro m
  have hm : (m : WithTop ℕ∞) + 1 ≤ ∞ := by exact_mod_cast le_top
  exact (hK.fderiv_of_isOpen isOpen_diskCircleProdSet hm).clm_apply contDiffOn_const

private lemma contDiffOn_kernelDz {K : ℂ → ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet) :
    ContDiffOn ℝ ∞ (kernelDz K).uncurry diskCircleProdSet :=
  contDiffOn_const.mul
    ((contDiffOn_kernelD1 hK).sub (contDiffOn_const.mul (contDiffOn_kernelDI hK)))

private lemma contDiffOn_kernelDzBar {K : ℂ → ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet) :
    ContDiffOn ℝ ∞ (kernelDzBar K).uncurry diskCircleProdSet :=
  contDiffOn_const.mul
    ((contDiffOn_kernelD1 hK).add (contDiffOn_const.mul (contDiffOn_kernelDI hK)))

private lemma hasFDerivAt_kernel_left {K : ℂ → ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet) {z ζ : ℂ}
    (hzζ : (z, ζ) ∈ diskCircleProdSet) :
    HasFDerivAt (fun y ↦ K y ζ)
      (Complex.reCLM.smulRight (kernelD1 K z ζ) +
        Complex.imCLM.smulRight (kernelDI K z ζ)) z := by
  have hKd : DifferentiableAt ℝ K.uncurry (z, ζ) :=
    (hK.differentiableOn (by simp)).differentiableAt (isOpen_diskCircleProdSet.mem_nhds hzζ)
  have hpair : HasFDerivAt (fun y : ℂ ↦ (y, ζ)) (ContinuousLinearMap.inl ℝ ℂ ℂ) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const ζ z)
  have hcomp := hKd.hasFDerivAt.comp z hpair
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply, real_smul]
  have hv : (v, (0 : ℂ)) = v.re • ((1 : ℂ), (0 : ℂ)) + v.im • (I, (0 : ℂ)) := by
    ext <;> simp [Complex.re_add_im]
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  simp only [real_smul, kernelD1, kernelDI]

private lemma planarWirtingerDeriv_kernel_left {K : ℂ → ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet) {z ζ : ℂ}
    (hzζ : (z, ζ) ∈ diskCircleProdSet) :
    planarWirtingerDeriv (fun y ↦ K y ζ) z = kernelDz K z ζ := by
  rw [planarWirtingerDeriv_eq_fderiv, (hasFDerivAt_kernel_left hK hzζ).fderiv]
  simp [kernelDz]

private lemma planarWirtingerDerivBar_kernel_left {K : ℂ → ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet) {z ζ : ℂ}
    (hzζ : (z, ζ) ∈ diskCircleProdSet) :
    planarWirtingerDerivBar (fun y ↦ K y ζ) z = kernelDzBar K z ζ := by
  rw [planarWirtingerDerivBar_eq_fderiv, (hasFDerivAt_kernel_left hK hzζ).fderiv]
  simp [kernelDzBar]

private lemma hasFDerivAt_integral_kernel_mul {K : ℂ → ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) {z₀ : ℂ} (hz₀ : z₀ ∈ openUnitDisk) :
    HasFDerivAt (fun z ↦ ∫ ζ, K z ζ * φ ζ ∂unitCircleMeasure)
      (Complex.reCLM.smulRight (∫ ζ, kernelD1 K z₀ ζ * φ ζ ∂unitCircleMeasure) +
        Complex.imCLM.smulRight (∫ ζ, kernelDI K z₀ ζ * φ ζ ∂unitCircleMeasure)) z₀ := by
  set r : ℝ := (1 - ‖z₀‖) / 2
  have hr : 0 < r := by
    have hz1 : ‖z₀‖ < 1 := mem_openUnitDisk_iff.mp hz₀
    dsimp only [r]
    linarith
  have hs_nhds : closedBall z₀ r ∈ 𝓝 z₀ := closedBall_mem_nhds z₀ hr
  have hs_sub := closedBall_prod_unitCircle_subset hz₀
  have hcomp : IsCompact (closedBall z₀ r ×ˢ unitCircleSet) :=
    (isCompact_closedBall z₀ r).prod isCompact_unitCircleSet
  have hK1 := contDiffOn_kernelD1 hK
  have hKI := contDiffOn_kernelDI hK
  obtain ⟨B₁, hB₁⟩ := hcomp.bddAbove_image (hK1.continuousOn.mono hs_sub).norm
  obtain ⟨BI, hBI⟩ := hcomp.bddAbove_image (hKI.continuousOn.mono hs_sub).norm
  set M : ℝ := max B₁ 0 + max BI 0
  let F' : ℂ → ℂ → (ℂ →L[ℝ] ℂ) := fun z ζ ↦
    Complex.reCLM.smulRight (kernelD1 K z ζ * φ ζ) +
      Complex.imCLM.smulRight (kernelDI K z ζ * φ ζ)
  have hF_meas : ∀ᶠ x in 𝓝 z₀,
      AEStronglyMeasurable (fun ζ ↦ K x ζ * φ ζ) unitCircleMeasure := by
    filter_upwards [isOpen_openUnitDisk.mem_nhds hz₀] with x hx
    exact (kernel_aestronglyMeasurable hK hx).mul hφ.aestronglyMeasurable
  have hF_int : Integrable (fun ζ ↦ K z₀ ζ * φ ζ) unitCircleMeasure :=
    kernel_mul_integrable hK hφ hz₀
  have hF'_meas : AEStronglyMeasurable (F' z₀) unitCircleMeasure := by
    have hm1 : AEStronglyMeasurable (fun ζ ↦ kernelD1 K z₀ ζ * φ ζ) unitCircleMeasure :=
      (kernel_aestronglyMeasurable hK1 hz₀).mul hφ.aestronglyMeasurable
    have hmI : AEStronglyMeasurable (fun ζ ↦ kernelDI K z₀ ζ * φ ζ) unitCircleMeasure :=
      (kernel_aestronglyMeasurable hKI hz₀).mul hφ.aestronglyMeasurable
    have hc1 : Continuous (fun w : ℂ ↦ Complex.reCLM.smulRight w) :=
      (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).continuous
    have hcI : Continuous (fun w : ℂ ↦ Complex.imCLM.smulRight w) :=
      (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).continuous
    exact (hc1.comp_aestronglyMeasurable hm1).add (hcI.comp_aestronglyMeasurable hmI)
  have h_bound : ∀ᵐ ζ ∂unitCircleMeasure, ∀ x ∈ closedBall z₀ r, ‖F' x ζ‖ ≤ M * ‖φ ζ‖ := by
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ x hx
    have hmem : (x, ζ) ∈ closedBall z₀ r ×ˢ unitCircleSet := ⟨hx, hζ⟩
    have hb1 : ‖kernelD1 K x ζ‖ ≤ max B₁ 0 :=
      le_trans (hB₁ (mem_image_of_mem _ hmem)) (le_max_left _ _)
    have hbI : ‖kernelDI K x ζ‖ ≤ max BI 0 :=
      le_trans (hBI (mem_image_of_mem _ hmem)) (le_max_left _ _)
    have h1 : ‖Complex.reCLM.smulRight (kernelD1 K x ζ * φ ζ)‖ ≤ max B₁ 0 * ‖φ ζ‖ := by
      refine (opNorm_smulRight_le_aux Complex.reCLM _).trans ?_
      calc ‖Complex.reCLM‖ * ‖kernelD1 K x ζ * φ ζ‖
          ≤ 1 * (max B₁ 0 * ‖φ ζ‖) := by
            refine mul_le_mul reCLM_opNorm_le_one ?_ (norm_nonneg _) zero_le_one
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
        _ = max B₁ 0 * ‖φ ζ‖ := one_mul _
    have hI : ‖Complex.imCLM.smulRight (kernelDI K x ζ * φ ζ)‖ ≤ max BI 0 * ‖φ ζ‖ := by
      refine (opNorm_smulRight_le_aux Complex.imCLM _).trans ?_
      calc ‖Complex.imCLM‖ * ‖kernelDI K x ζ * φ ζ‖
          ≤ 1 * (max BI 0 * ‖φ ζ‖) := by
            refine mul_le_mul imCLM_opNorm_le_one ?_ (norm_nonneg _) zero_le_one
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right hbI (norm_nonneg _)
        _ = max BI 0 * ‖φ ζ‖ := one_mul _
    calc ‖F' x ζ‖ ≤ ‖Complex.reCLM.smulRight (kernelD1 K x ζ * φ ζ)‖ +
          ‖Complex.imCLM.smulRight (kernelDI K x ζ * φ ζ)‖ := norm_add_le _ _
      _ ≤ max B₁ 0 * ‖φ ζ‖ + max BI 0 * ‖φ ζ‖ := add_le_add h1 hI
      _ = M * ‖φ ζ‖ := by simp only [M]; ring
  have h_diff : ∀ᵐ ζ ∂unitCircleMeasure, ∀ x ∈ closedBall z₀ r,
      HasFDerivAt (fun y ↦ K y ζ * φ ζ) (F' x ζ) x := by
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ x hx
    have hmem : (x, ζ) ∈ diskCircleProdSet := hs_sub ⟨hx, hζ⟩
    have hd := (hasFDerivAt_kernel_left hK hmem).mul_const (φ ζ)
    refine hd.congr_fderiv ?_
    ext v
    simp only [F', add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      real_smul, smul_eq_mul]
    ring
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le hs_nhds hF_meas hF_int hF'_meas
    h_bound (hφ.norm.const_mul M) h_diff
  refine hres.congr_fderiv ?_
  have hint1 : Integrable (fun ζ ↦ kernelD1 K z₀ ζ * φ ζ) unitCircleMeasure :=
    kernel_mul_integrable hK1 hφ hz₀
  have hintI : Integrable (fun ζ ↦ kernelDI K z₀ ζ * φ ζ) unitCircleMeasure :=
    kernel_mul_integrable hKI hφ hz₀
  have hF'_int : Integrable (F' z₀) unitCircleMeasure := by
    refine Integrable.mono' (hφ.norm.const_mul M) hF'_meas ?_
    filter_upwards [h_bound] with ζ hζ
    exact hζ z₀ (mem_closedBall_self hr.le)
  ext v
  rw [ContinuousLinearMap.integral_apply hF'_int]
  simp only [F', add_apply, ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
    Complex.imCLM_apply]
  have hint_a1 : Integrable (fun ζ ↦ v.re • (kernelD1 K z₀ ζ * φ ζ)) unitCircleMeasure :=
    hint1.smul (v.re)
  have hint_aI : Integrable (fun ζ ↦ v.im • (kernelDI K z₀ ζ * φ ζ)) unitCircleMeasure :=
    hintI.smul (v.im)
  rw [integral_add hint_a1 hint_aI, integral_smul, integral_smul]

private lemma contDiffOn_integral_kernel_mul_nat (n : ℕ) :
    ∀ (K : ℂ → ℂ → ℂ) (_ : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet)
      (φ : ℂ → ℂ) (_ : Integrable φ unitCircleMeasure),
      ContDiffOn ℝ (n : WithTop ℕ∞) (fun z ↦ ∫ ζ, K z ζ * φ ζ ∂unitCircleMeasure)
        openUnitDisk := by
  induction n with
  | zero =>
    intro K hK φ hφ
    rw [Nat.cast_zero, contDiffOn_zero]
    intro z₀ hz₀
    rw [continuousWithinAt_iff_continuousAt (isOpen_openUnitDisk.mem_nhds hz₀)]
    set r : ℝ := (1 - ‖z₀‖) / 2
    have hr : 0 < r := by
      have hz1 : ‖z₀‖ < 1 := mem_openUnitDisk_iff.mp hz₀
      dsimp only [r]
      linarith
    have hs_sub := closedBall_prod_unitCircle_subset hz₀
    have hcomp : IsCompact (closedBall z₀ r ×ˢ unitCircleSet) :=
      (isCompact_closedBall z₀ r).prod isCompact_unitCircleSet
    obtain ⟨B, hB⟩ := hcomp.bddAbove_image (hK.continuousOn.mono hs_sub).norm
    set M : ℝ := max B 0
    refine continuousAt_of_dominated (bound := fun ζ ↦ M * ‖φ ζ‖) ?_ ?_ (hφ.norm.const_mul M) ?_
    · filter_upwards [isOpen_openUnitDisk.mem_nhds hz₀] with z hz
      exact (kernel_aestronglyMeasurable hK hz).mul hφ.aestronglyMeasurable
    · filter_upwards [closedBall_mem_nhds z₀ hr] with z hz
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      have hmem : (z, ζ) ∈ closedBall z₀ r ×ˢ unitCircleSet := ⟨hz, hζ⟩
      have hbd : ‖K z ζ‖ ≤ M :=
        le_trans (hB (mem_image_of_mem _ hmem)) (le_max_left _ _)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
    · filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      have hcont_at : ContinuousAt (fun y ↦ K y ζ) z₀ := by
        have hmem := mem_diskCircleProdSet_of_mem_unitCircle hz₀ hζ
        have hK_at : ContinuousAt K.uncurry (z₀, ζ) :=
          hK.continuousOn.continuousAt (isOpen_diskCircleProdSet.mem_nhds hmem)
        exact ContinuousAt.comp (g := K.uncurry) (f := fun y : ℂ ↦ (y, ζ)) hK_at
          (continuousAt_id.prodMk continuousAt_const)
      exact hcont_at.mul continuousAt_const
  | succ n ih =>
    intro K hK φ hφ z₀ hz₀
    rw [Nat.cast_succ]
    refine ContDiffAt.contDiffWithinAt ?_
    rw [contDiffAt_succ_iff_hasFDerivAt]
    let Φ : ℂ → (ℂ →L[ℝ] ℂ) := fun z ↦
      Complex.reCLM.smulRight (∫ ζ, kernelD1 K z ζ * φ ζ ∂unitCircleMeasure) +
        Complex.imCLM.smulRight (∫ ζ, kernelDI K z ζ * φ ζ ∂unitCircleMeasure)
    refine ⟨Φ, ?_, ?_⟩
    · refine ⟨openUnitDisk, isOpen_openUnitDisk.mem_nhds hz₀, fun z hz ↦ ?_⟩
      exact hasFDerivAt_integral_kernel_mul hK hφ hz
    · have h1 := (ih (kernelD1 K) (contDiffOn_kernelD1 hK) φ hφ z₀ hz₀).contDiffAt
        (isOpen_openUnitDisk.mem_nhds hz₀)
      have hI := (ih (kernelDI K) (contDiffOn_kernelDI hK) φ hφ z₀ hz₀).contDiffAt
        (isOpen_openUnitDisk.mem_nhds hz₀)
      have hc1 : ContDiffAt ℝ (n : WithTop ℕ∞)
          (fun z ↦ Complex.reCLM.smulRight (∫ ζ, kernelD1 K z ζ * φ ζ ∂unitCircleMeasure)) z₀ :=
        (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).contDiff.contDiffAt.comp z₀ h1
      have hcI : ContDiffAt ℝ (n : WithTop ℕ∞)
          (fun z ↦ Complex.imCLM.smulRight (∫ ζ, kernelDI K z ζ * φ ζ ∂unitCircleMeasure)) z₀ :=
        (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).contDiff.contDiffAt.comp z₀ hI
      exact hc1.add hcI

private lemma contDiffOn_integral_kernel_mul {K : ℂ → ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) :
    ContDiffOn ℝ ∞ (fun z ↦ ∫ ζ, K z ζ * φ ζ ∂unitCircleMeasure) openUnitDisk :=
  contDiffOn_infty.mpr fun n ↦ contDiffOn_integral_kernel_mul_nat n K hK φ hφ

private lemma planarWirtingerDeriv_integral_kernel_mul {K : ℂ → ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDeriv (fun w ↦ ∫ ζ, K w ζ * φ ζ ∂unitCircleMeasure) z =
      ∫ ζ, kernelDz K z ζ * φ ζ ∂unitCircleMeasure := by
  rw [planarWirtingerDeriv_eq_fderiv, (hasFDerivAt_integral_kernel_mul hK hφ hz).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, one_re, one_im, I_re, I_im, zero_smul, one_smul, add_zero, zero_add]
  have hint1 : Integrable (fun ζ ↦ kernelD1 K z ζ * φ ζ) unitCircleMeasure :=
    kernel_mul_integrable (contDiffOn_kernelD1 hK) hφ hz
  have hintI : Integrable (fun ζ ↦ kernelDI K z ζ * φ ζ) unitCircleMeasure :=
    kernel_mul_integrable (contDiffOn_kernelDI hK) hφ hz
  rw [← integral_const_mul I (fun ζ ↦ kernelDI K z ζ * φ ζ),
    ← integral_sub hint1 (hintI.const_mul I), ← integral_const_mul (2 : ℂ)⁻¹]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  simp only [kernelDz]
  ring

private lemma planarWirtingerDerivBar_integral_kernel_mul {K : ℂ → ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDerivBar (fun w ↦ ∫ ζ, K w ζ * φ ζ ∂unitCircleMeasure) z =
      ∫ ζ, kernelDzBar K z ζ * φ ζ ∂unitCircleMeasure := by
  rw [planarWirtingerDerivBar_eq_fderiv, (hasFDerivAt_integral_kernel_mul hK hφ hz).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, one_re, one_im, I_re, I_im, zero_smul, one_smul, add_zero, zero_add]
  have hint1 : Integrable (fun ζ ↦ kernelD1 K z ζ * φ ζ) unitCircleMeasure :=
    kernel_mul_integrable (contDiffOn_kernelD1 hK) hφ hz
  have hintI : Integrable (fun ζ ↦ kernelDI K z ζ * φ ζ) unitCircleMeasure :=
    kernel_mul_integrable (contDiffOn_kernelDI hK) hφ hz
  rw [← integral_const_mul I (fun ζ ↦ kernelDI K z ζ * φ ζ),
    ← integral_add hint1 (hintI.const_mul I), ← integral_const_mul (2 : ℂ)⁻¹]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  simp only [kernelDzBar]
  ring

private lemma mixedWirtingerDeriv_zero_succ (l : ℕ) (u : ℂ → ℂ) :
    mixedWirtingerDeriv 0 (l + 1) u = planarWirtingerDerivBar (mixedWirtingerDeriv 0 l u) := by
  simp [mixedWirtingerDeriv_def, Function.iterate_succ_apply']

private lemma mixedWirtingerDeriv_integral_kernel_mul_step (k l : ℕ) :
    ∀ (K : ℂ → ℂ → ℂ) (_ : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet),
      ContDiffOn ℝ ∞ (kernelDz^[k] (kernelDzBar^[l] K)).uncurry diskCircleProdSet ∧
      (∀ (φ : ℂ → ℂ), Integrable φ unitCircleMeasure → ∀ z ∈ openUnitDisk,
        mixedWirtingerDeriv k l (fun w ↦ ∫ ζ, K w ζ * φ ζ ∂unitCircleMeasure) z =
          ∫ ζ, kernelDz^[k] (kernelDzBar^[l] K) z ζ * φ ζ ∂unitCircleMeasure) ∧
      (∀ z ζ, (z, ζ) ∈ diskCircleProdSet →
        mixedWirtingerDeriv k l (fun w ↦ K w ζ) z =
          kernelDz^[k] (kernelDzBar^[l] K) z ζ) := by
  induction k with
  | zero =>
    induction l with
    | zero =>
      intro K hK
      refine ⟨hK, fun φ _ z _ ↦ by simp, fun z ζ _ ↦ by simp⟩
    | succ l ihl =>
      intro K hK
      obtain ⟨hKl_cd, hKl_int, hKl_pt⟩ := ihl K hK
      have hKl_cd' : ContDiffOn ℝ ∞ (kernelDzBar^[l] K).uncurry diskCircleProdSet := by
        simpa only [Function.iterate_zero_apply] using hKl_cd
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Function.iterate_zero_apply, Function.iterate_succ_apply'] using
          contDiffOn_kernelDzBar hKl_cd'
      · intro φ hφ z hz
        have hev : mixedWirtingerDeriv 0 l (fun w ↦ ∫ ζ, K w ζ * φ ζ ∂unitCircleMeasure) =ᶠ[𝓝 z]
            fun w ↦ ∫ ζ, kernelDzBar^[l] K w ζ * φ ζ ∂unitCircleMeasure := by
          filter_upwards [isOpen_openUnitDisk.mem_nhds hz] with w hw
          exact hKl_int φ hφ w hw
        rw [mixedWirtingerDeriv_zero_succ, hev.planarWirtingerDerivBar,
          planarWirtingerDerivBar_integral_kernel_mul hKl_cd' hφ hz]
        simp only [Function.iterate_zero_apply, Function.iterate_succ_apply']
      · intro z ζ hzζ
        have hopen : IsOpen {w : ℂ | (w, ζ) ∈ diskCircleProdSet} :=
          isOpen_diskCircleProdSet.preimage (continuous_id.prodMk continuous_const)
        have hev : mixedWirtingerDeriv 0 l (fun w ↦ K w ζ) =ᶠ[𝓝 z]
            fun w ↦ kernelDzBar^[l] K w ζ := by
          filter_upwards [hopen.mem_nhds hzζ] with w hw
          exact hKl_pt w ζ hw
        rw [mixedWirtingerDeriv_zero_succ, hev.planarWirtingerDerivBar,
          planarWirtingerDerivBar_kernel_left hKl_cd' hzζ]
        simp only [Function.iterate_zero_apply, Function.iterate_succ_apply']
  | succ k ihk =>
    intro K hK
    obtain ⟨hKkl_cd, hKkl_int, hKkl_pt⟩ := ihk K hK
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Function.iterate_succ_apply'] using contDiffOn_kernelDz hKkl_cd
    · intro φ hφ z hz
      have hev : mixedWirtingerDeriv k l (fun w ↦ ∫ ζ, K w ζ * φ ζ ∂unitCircleMeasure) =ᶠ[𝓝 z]
          fun w ↦ ∫ ζ, (kernelDz^[k] (kernelDzBar^[l] K)) w ζ * φ ζ ∂unitCircleMeasure := by
        filter_upwards [isOpen_openUnitDisk.mem_nhds hz] with w hw
        exact hKkl_int φ hφ w hw
      rw [mixedWirtingerDeriv_succ_left, hev.planarWirtingerDeriv,
        planarWirtingerDeriv_integral_kernel_mul hKkl_cd hφ hz]
      simp only [Function.iterate_succ_apply']
    · intro z ζ hzζ
      have hopen : IsOpen {w : ℂ | (w, ζ) ∈ diskCircleProdSet} :=
        isOpen_diskCircleProdSet.preimage (continuous_id.prodMk continuous_const)
      have hev : mixedWirtingerDeriv k l (fun w ↦ K w ζ) =ᶠ[𝓝 z]
          fun w ↦ (kernelDz^[k] (kernelDzBar^[l] K)) w ζ := by
        filter_upwards [hopen.mem_nhds hzζ] with w hw
        exact hKkl_pt w ζ hw
      rw [mixedWirtingerDeriv_succ_left, hev.planarWirtingerDeriv,
        planarWirtingerDeriv_kernel_left hKkl_cd hzζ]
      simp only [Function.iterate_succ_apply']

private lemma mixedWirtingerDeriv_integral_kernel_mul {K : ℂ → ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K.uncurry diskCircleProdSet) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) (k l : ℕ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    mixedWirtingerDeriv k l (fun w ↦ ∫ ζ, K w ζ * φ ζ ∂unitCircleMeasure) z =
      ∫ ζ, mixedWirtingerDeriv k l (fun w ↦ K w ζ) z * φ ζ ∂unitCircleMeasure := by
  obtain ⟨_, hint, hpt⟩ := mixedWirtingerDeriv_integral_kernel_mul_step k l K hK
  rw [hint φ hφ z hz]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_unitCircleSet] with ζ hζ
  rw [hpt z ζ (mem_diskCircleProdSet_of_mem_unitCircle hz hζ)]

end ParametricIntegralSmoothness

/-! ### Smoothness, Harmonicity, and Derivatives of `P_{\alpha,\beta}[f]` -/

section PoissonRegularityAndHarmonicity

private lemma contDiffOn_alphaBetaKernel_mul_star (α β : ℂ) :
    ContDiffOn ℝ ∞ (Function.uncurry fun z ζ ↦ alphaBetaKernel α β (z * star ζ))
      diskCircleProdSet := by
  have hmul : ContDiffOn ℝ ⊤ (fun p : ℂ × ℂ ↦ p.1 * star p.2) diskCircleProdSet :=
    (contDiff_fst.mul (Complex.conjCLE.contDiff.comp contDiff_snd)).contDiffOn
  have hmaps : MapsTo (fun p : ℂ × ℂ ↦ p.1 * star p.2) diskCircleProdSet openUnitDisk := by
    intro p hp
    rw [mem_openUnitDisk_iff, norm_mul, norm_star]
    exact hp
  exact ((contDiffOn_alphaBetaKernel α β).comp hmul hmaps).of_le le_top

private lemma planarWirtingerDeriv_comp_mul_const {u : ℂ → ℂ} (c : ℂ) {z : ℂ}
    (hu : DifferentiableAt ℝ u (z * c)) :
    planarWirtingerDeriv (fun w ↦ u (w * c)) z = c * planarWirtingerDeriv u (z * c) := by
  have hmul : DifferentiableAt ℝ (fun w : ℂ ↦ w * c) z :=
    differentiableAt_id.mul (differentiableAt_const c)
  have hd : HasDerivAt (fun w : ℂ ↦ w * c) c z := by
    simpa using (hasDerivAt_id' z).mul_const c
  change planarWirtingerDeriv (u ∘ (fun w : ℂ ↦ w * c)) z = _
  rw [planarWirtingerDeriv_comp (g := u) (F := fun w : ℂ ↦ w * c) hu hmul,
    planarWirtingerDeriv_of_hasDerivAt hd,
    planarWirtingerDerivBar_of_hasDerivAt hd]
  simp [mul_comm]

private lemma planarWirtingerDerivBar_comp_mul_const {u : ℂ → ℂ} (c : ℂ) {z : ℂ}
    (hu : DifferentiableAt ℝ u (z * c)) :
    planarWirtingerDerivBar (fun w ↦ u (w * c)) z = star c * planarWirtingerDerivBar u (z * c) := by
  have hmul : DifferentiableAt ℝ (fun w : ℂ ↦ w * c) z :=
    differentiableAt_id.mul (differentiableAt_const c)
  have hd : HasDerivAt (fun w : ℂ ↦ w * c) c z := by
    simpa using (hasDerivAt_id' z).mul_const c
  change planarWirtingerDerivBar (u ∘ (fun w : ℂ ↦ w * c)) z = _
  rw [planarWirtingerDerivBar_comp (g := u) (F := fun w : ℂ ↦ w * c) hu hmul,
    planarWirtingerDeriv_of_hasDerivAt hd,
    planarWirtingerDerivBar_of_hasDerivAt hd]
  simp [mul_comm]

private lemma contDiffOn_iterated_planarWirtingerDerivBar (l : ℕ) :
    ∀ u : ℂ → ℂ, ContDiffOn ℝ ∞ u openUnitDisk →
      ContDiffOn ℝ ∞ (planarWirtingerDerivBar^[l] u) openUnitDisk := by
  induction l with
  | zero => intro u hu; simpa using hu
  | succ m ihm =>
    intro u hu
    rw [Function.iterate_succ_apply]
    refine ihm (planarWirtingerDerivBar u) fun y hy ↦ ?_
    exact (contDiffAt_planarWirtingerDerivBar
      (hu.contDiffAt (isOpen_openUnitDisk.mem_nhds hy)) (by simp)).contDiffWithinAt

private lemma contDiffOn_iterated_planarWirtingerDeriv (k : ℕ) :
    ∀ u : ℂ → ℂ, ContDiffOn ℝ ∞ u openUnitDisk →
      ContDiffOn ℝ ∞ (planarWirtingerDeriv^[k] u) openUnitDisk := by
  induction k with
  | zero => intro u hu; simpa using hu
  | succ m ihm =>
    intro u hu
    rw [Function.iterate_succ_apply]
    refine ihm (planarWirtingerDeriv u) fun y hy ↦ ?_
    exact (contDiffAt_planarWirtingerDeriv
      (hu.contDiffAt (isOpen_openUnitDisk.mem_nhds hy)) (by simp)).contDiffWithinAt

private lemma mixedWirtingerDeriv_comp_mul_unitCircle (k l : ℕ) :
    ∀ (u : ℂ → ℂ) (_ : ContDiffOn ℝ ∞ u openUnitDisk) {ζ z : ℂ} (_ : ζ ∈ unitCircleSet)
      (_ : z ∈ openUnitDisk),
      mixedWirtingerDeriv k l (fun w ↦ u (w * star ζ)) z =
        (star ζ) ^ k * ζ ^ l * mixedWirtingerDeriv k l u (z * star ζ) := by
  induction k with
  | zero =>
    induction l with
    | zero =>
      intro u _ ζ z _ _
      simp
    | succ l ihl =>
      intro u hu ζ z hζ hz
      have hζ1 : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
      have hloc : mixedWirtingerDeriv 0 l (fun w ↦ u (w * star ζ)) =ᶠ[𝓝 z]
          fun w ↦ (star ζ) ^ 0 * ζ ^ l * mixedWirtingerDeriv 0 l u (w * star ζ) := by
        filter_upwards [isOpen_openUnitDisk.mem_nhds hz] with w hw
        exact ihl u hu hζ hw
      have hw_mem : z * star ζ ∈ openUnitDisk := by
        rw [mem_openUnitDisk_iff, norm_mul, norm_star, hζ1, mul_one]
        exact mem_openUnitDisk_iff.mp hz
      have hu_bar := contDiffOn_iterated_planarWirtingerDerivBar l u hu
      have hdiff_l : DifferentiableAt ℝ (mixedWirtingerDeriv 0 l u) (z * star ζ) := by
        have hcd := hu_bar.contDiffAt (isOpen_openUnitDisk.mem_nhds hw_mem)
        simpa [mixedWirtingerDeriv_def] using hcd.differentiableAt (by simp)
      rw [mixedWirtingerDeriv_zero_succ, hloc.planarWirtingerDerivBar]
      have hconst : (fun w : ℂ ↦ (star ζ) ^ 0 * ζ ^ l * mixedWirtingerDeriv 0 l u (w * star ζ)) =
          ((star ζ) ^ 0 * ζ ^ l) • fun w ↦ mixedWirtingerDeriv 0 l u (w * star ζ) := rfl
      have hsmul : planarWirtingerDerivBar
            (fun w ↦ (star ζ) ^ 0 * ζ ^ l * mixedWirtingerDeriv 0 l u (w * star ζ)) z =
          ((star ζ) ^ 0 * ζ ^ l) *
            planarWirtingerDerivBar (fun w ↦ mixedWirtingerDeriv 0 l u (w * star ζ)) z := by
        rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hconst,
          fderiv_const_smul_field]
        simp [smul_eq_mul]
        ring
      rw [hsmul, planarWirtingerDerivBar_comp_mul_const (star ζ) hdiff_l, star_star,
        ← mixedWirtingerDeriv_zero_succ, pow_succ']
      ring
  | succ k ihk =>
    intro u hu ζ z hζ hz
    have hζ1 : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
    have hloc : mixedWirtingerDeriv k l (fun w ↦ u (w * star ζ)) =ᶠ[𝓝 z]
        fun w ↦ (star ζ) ^ k * ζ ^ l * mixedWirtingerDeriv k l u (w * star ζ) := by
      filter_upwards [isOpen_openUnitDisk.mem_nhds hz] with w hw
      exact ihk u hu hζ hw
    have hw_mem : z * star ζ ∈ openUnitDisk := by
      rw [mem_openUnitDisk_iff, norm_mul, norm_star, hζ1, mul_one]
      exact mem_openUnitDisk_iff.mp hz
    have hu_kl : ContDiffOn ℝ ∞ (mixedWirtingerDeriv k l u) openUnitDisk := by
      rw [mixedWirtingerDeriv_def]
      exact contDiffOn_iterated_planarWirtingerDeriv k _
        (contDiffOn_iterated_planarWirtingerDerivBar l u hu)
    have hdiff_kl : DifferentiableAt ℝ (mixedWirtingerDeriv k l u) (z * star ζ) :=
      (hu_kl.contDiffAt (isOpen_openUnitDisk.mem_nhds hw_mem)).differentiableAt (by simp)
    rw [mixedWirtingerDeriv_succ_left, hloc.planarWirtingerDeriv]
    have hconst : (fun w : ℂ ↦ (star ζ) ^ k * ζ ^ l * mixedWirtingerDeriv k l u (w * star ζ)) =
        ((star ζ) ^ k * ζ ^ l) • fun w ↦ mixedWirtingerDeriv k l u (w * star ζ) := rfl
    have hsmul : planarWirtingerDeriv
          (fun w ↦ (star ζ) ^ k * ζ ^ l * mixedWirtingerDeriv k l u (w * star ζ)) z =
        ((star ζ) ^ k * ζ ^ l) *
          planarWirtingerDeriv (fun w ↦ mixedWirtingerDeriv k l u (w * star ζ)) z := by
      rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hconst,
        fderiv_const_smul_field]
      simp [smul_eq_mul]
      ring
    rw [hsmul, planarWirtingerDeriv_comp_mul_const (star ζ) hdiff_kl, mixedWirtingerDeriv_succ_left,
      pow_succ']
    ring

private lemma star_mul_self_of_mem_unitCircleSet {ζ : ℂ} (hζ : ζ ∈ unitCircleSet) :
    star ζ * ζ = (1 : ℂ) := by
  have hζ1 : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
  rw [star_eq_inv_of_mem_unitCircleSet hζ, inv_mul_cancel₀]
  intro h0
  rw [h0, norm_zero] at hζ1
  exact zero_ne_one hζ1

private lemma mul_star_self_of_mem_unitCircleSet {ζ : ℂ} (hζ : ζ ∈ unitCircleSet) :
    ζ * star ζ = (1 : ℂ) := by
  rw [mul_comm, star_mul_self_of_mem_unitCircleSet hζ]

private lemma mul_star_mem_openUnitDisk {z ζ : ℂ} (hz : z ∈ openUnitDisk)
    (hζ : ζ ∈ unitCircleSet) : z * star ζ ∈ openUnitDisk := by
  rw [mem_openUnitDisk_iff, norm_mul, norm_star, mem_unitCircleSet_iff.mp hζ, mul_one]
  exact mem_openUnitDisk_iff.mp hz

private lemma norm_mul_star_of_mem_unitCircleSet (z : ℂ) {ζ : ℂ} (hζ : ζ ∈ unitCircleSet) :
    ‖z * star ζ‖ = ‖z‖ := by
  rw [norm_mul, norm_star, mem_unitCircleSet_iff.mp hζ, mul_one]

/-- For fixed `\zeta \in \mathbb{T}`, `z \mapsto u_{\alpha,\beta}(z \bar\zeta)` belongs to
`h_{\alpha,\beta}(\mathbb{D})`. -/
theorem isAlphaBetaHarmonic_alphaBetaKernel_mul_star (α β : ℂ) {ζ : ℂ} (hζ : ζ ∈ unitCircleSet) :
    IsAlphaBetaHarmonic α β (fun z ↦ alphaBetaKernel α β (z * star ζ)) := by
  rw [isAlphaBetaHarmonic_iff]
  have hζ_mul := star_mul_self_of_mem_unitCircleSet hζ
  have hu := contDiffOn_alphaBetaKernel α β
  have hu_inf : ContDiffOn ℝ ∞ (alphaBetaKernel α β) openUnitDisk := hu.of_le le_top
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have hmul : ContDiffOn ℝ ⊤ (fun w : ℂ ↦ w * star ζ) openUnitDisk :=
      (contDiff_id.mul contDiff_const).contDiffOn
    have hmaps : MapsTo (fun w : ℂ ↦ w * star ζ) openUnitDisk openUnitDisk :=
      fun _ hw ↦ mul_star_mem_openUnitDisk hw hζ
    exact (hu.comp hmul hmaps).of_le le_top
  · have hw_mem := mul_star_mem_openUnitDisk hz hζ
    have hp1 : planarWirtingerDeriv (fun w ↦ alphaBetaKernel α β (w * star ζ)) z =
        star ζ * planarWirtingerDeriv (alphaBetaKernel α β) (z * star ζ) := by
      simpa using mixedWirtingerDeriv_comp_mul_unitCircle 1 0 (alphaBetaKernel α β) hu_inf hζ hz
    have hp2 : planarWirtingerDerivBar (fun w ↦ alphaBetaKernel α β (w * star ζ)) z =
        ζ * planarWirtingerDerivBar (alphaBetaKernel α β) (z * star ζ) := by
      simpa using mixedWirtingerDeriv_comp_mul_unitCircle 0 1 (alphaBetaKernel α β) hu_inf hζ hz
    have hp12 : planarWirtingerDeriv
          (planarWirtingerDerivBar (fun w ↦ alphaBetaKernel α β (w * star ζ))) z =
        planarWirtingerDeriv (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) := by
      have hm := mixedWirtingerDeriv_comp_mul_unitCircle 1 1 (alphaBetaKernel α β) hu_inf hζ hz
      rw [mixedWirtingerDeriv_succ_left, mixedWirtingerDeriv_zero_one,
        mixedWirtingerDeriv_succ_left, mixedWirtingerDeriv_zero_one] at hm
      rw [hm, pow_one, pow_one, hζ_mul, one_mul]
    have hnorm : ‖z‖ = ‖z * star ζ‖ := (norm_mul_star_of_mem_unitCircleSet z hζ).symm
    have hlap0 := (isAlphaBetaHarmonic_alphaBetaKernel α β).laplacian_eq_zero hw_mem
    rw [alphaBetaLaplacian_apply, hp1, hp2, hp12]
    rw [alphaBetaLaplacian_apply] at hlap0
    calc ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
          (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
              planarWirtingerDeriv (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) +
            α * z * (star ζ * planarWirtingerDeriv (alphaBetaKernel α β) (z * star ζ)) +
            β * star z * (ζ * planarWirtingerDerivBar (alphaBetaKernel α β) (z * star ζ)) -
            α * β * alphaBetaKernel α β (z * star ζ))
        = ((1 - ‖z * star ζ‖ ^ 2 : ℝ) : ℂ) *
            (((1 - ‖z * star ζ‖ ^ 2 : ℝ) : ℂ) *
                planarWirtingerDeriv (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) +
              α * (z * star ζ) * planarWirtingerDeriv (alphaBetaKernel α β) (z * star ζ) +
              β * star (z * star ζ) * planarWirtingerDerivBar (alphaBetaKernel α β) (z * star ζ) -
              α * β * alphaBetaKernel α β (z * star ζ)) := by
          rw [← hnorm, star_mul, star_star]
          ring
      _ = 0 := hlap0

private lemma alphaBetaPoissonIntegral_eq_const_mul (α β : ℂ) (φ : ℂ → ℂ) :
    alphaBetaPoissonIntegral α β φ =
      fun z ↦ alphaBetaNormConst α β * ∫ ζ, alphaBetaKernel α β (z * star ζ) * φ ζ
        ∂unitCircleMeasure := by
  ext z
  simp only [alphaBetaPoissonIntegral_apply, alphaBetaPoissonKernel_apply]
  have hmul : (fun ζ ↦ alphaBetaNormConst α β * alphaBetaKernel α β (z * star ζ) * φ ζ) =
      fun ζ ↦ alphaBetaNormConst α β * (alphaBetaKernel α β (z * star ζ) * φ ζ) := by
    ext ζ; ring
  rw [hmul, integral_const_mul]

/-- For every `\varphi \in L^1(\mathbb{T})`, `P_{\alpha,\beta}[\varphi]` is `C^\infty` on
`\mathbb{D}`. -/
theorem contDiffOn_alphaBetaPoissonIntegral (α β : ℂ) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) :
    ContDiffOn ℝ ∞ (alphaBetaPoissonIntegral α β φ) openUnitDisk := by
  rw [alphaBetaPoissonIntegral_eq_const_mul]
  exact contDiffOn_const.mul
    (contDiffOn_integral_kernel_mul (contDiffOn_alphaBetaKernel_mul_star α β) hφ)

/-- **Mixed higher-order Wirtinger derivative under the Poisson integral (`main.tex:617`)**: for
`\varphi \in L^1(\mathbb{T})` and `z \in \mathbb{D}`,
`\partial^k \overline{\partial}^l P_{\alpha,\beta}[\varphi](z) = c_{\alpha,\beta}
\int_{\mathbb{T}} \bar\zeta^k \zeta^l (\partial^k \overline{\partial}^l u_{\alpha,\beta})
(z \bar\zeta) \varphi(\zeta) dm(\zeta)`. -/
theorem mixedWirtingerDeriv_alphaBetaPoissonIntegral (α β : ℂ) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) (k l : ℕ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    mixedWirtingerDeriv k l (alphaBetaPoissonIntegral α β φ) z =
      alphaBetaNormConst α β *
        ∫ ζ, (star ζ) ^ k * ζ ^ l *
          mixedWirtingerDeriv k l (alphaBetaKernel α β) (z * star ζ) * φ ζ
          ∂unitCircleMeasure := by
  have hK := contDiffOn_alphaBetaKernel_mul_star α β
  have hu : ContDiffOn ℝ ∞ (alphaBetaKernel α β) openUnitDisk :=
    (contDiffOn_alphaBetaKernel α β).of_le le_top
  have hsmul : ∀ (j m : ℕ) (g : ℂ → ℂ) (c : ℂ),
      mixedWirtingerDeriv j m (fun w ↦ c * g w) = fun w ↦ c * mixedWirtingerDeriv j m g w := by
    intro j m g c
    induction j with
    | zero =>
      induction m with
      | zero => simp
      | succ m ihm =>
        ext w
        rw [mixedWirtingerDeriv_zero_succ, mixedWirtingerDeriv_zero_succ, ihm]
        have h1 : (fun y ↦ c * mixedWirtingerDeriv 0 m g y) = c • mixedWirtingerDeriv 0 m g := rfl
        rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, h1,
          fderiv_const_smul_field]
        simp [smul_eq_mul]
        ring
    | succ j ihj =>
      ext w
      rw [mixedWirtingerDeriv_succ_left, ihj, mixedWirtingerDeriv_succ_left]
      have h1 : (fun y ↦ c * mixedWirtingerDeriv j m g y) = c • mixedWirtingerDeriv j m g := rfl
      rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, h1,
        fderiv_const_smul_field]
      simp [smul_eq_mul]
      ring
  rw [alphaBetaPoissonIntegral_eq_const_mul, hsmul k l _ (alphaBetaNormConst α β)]
  dsimp only
  congr 1
  rw [mixedWirtingerDeriv_integral_kernel_mul hK hφ k l hz]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_unitCircleSet] with ζ hζ
  rw [mixedWirtingerDeriv_comp_mul_unitCircle k l (alphaBetaKernel α β) hu hζ hz]

/-- **`P_{\alpha,\beta}[f] \in h_{\alpha,\beta}(\mathbb{D})` (`main.tex:225-229`)**: for every
`f \in L^1(\mathbb{T})`, the `(\alpha, \beta)`-Poisson integral `P_{\alpha,\beta}[f]` is
`(\alpha, \beta)`-harmonic on `\mathbb{D}`. -/
theorem isAlphaBetaHarmonic_alphaBetaPoissonIntegral (α β : ℂ) {f : ℂ → ℂ}
    (hf : Integrable f unitCircleMeasure) :
    IsAlphaBetaHarmonic α β (alphaBetaPoissonIntegral α β f) := by
  rw [isAlphaBetaHarmonic_iff]
  refine ⟨(contDiffOn_alphaBetaPoissonIntegral α β hf).of_le (by simp), fun z hz ↦ ?_⟩
  have h10 := mixedWirtingerDeriv_alphaBetaPoissonIntegral α β hf 1 0 hz
  have h01 := mixedWirtingerDeriv_alphaBetaPoissonIntegral α β hf 0 1 hz
  have h11 := mixedWirtingerDeriv_alphaBetaPoissonIntegral α β hf 1 1 hz
  simp only [mixedWirtingerDeriv_one_zero, mixedWirtingerDeriv_zero_one, pow_one, pow_zero,
    mul_one, one_mul] at h10 h01 h11
  simp only [mixedWirtingerDeriv_succ_left, mixedWirtingerDeriv_zero_one] at h11
  have hu : ContDiffOn ℝ ∞ (alphaBetaKernel α β) openUnitDisk :=
    (contDiffOn_alphaBetaKernel α β).of_le le_top
  have hK := contDiffOn_alphaBetaKernel_mul_star α β
  have hint_0 : Integrable (fun ζ ↦ alphaBetaKernel α β (z * star ζ) * f ζ) unitCircleMeasure :=
    kernel_mul_integrable hK hf hz
  have hint_10 : Integrable (fun ζ ↦ star ζ * planarWirtingerDeriv (alphaBetaKernel α β)
      (z * star ζ) * f ζ) unitCircleMeasure := by
    have hK' := contDiffOn_kernelDz hK
    refine (kernel_mul_integrable hK' hf hz).congr ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hmem := mem_diskCircleProdSet_of_mem_unitCircle hz hζ
    rw [← planarWirtingerDeriv_kernel_left hK hmem]
    have h1 := mixedWirtingerDeriv_comp_mul_unitCircle 1 0 (alphaBetaKernel α β) hu hζ hz
    simp only [mixedWirtingerDeriv_one_zero, pow_one, pow_zero, mul_one] at h1
    rw [h1]
  have hint_01 : Integrable (fun ζ ↦ ζ * planarWirtingerDerivBar (alphaBetaKernel α β)
      (z * star ζ) * f ζ) unitCircleMeasure := by
    have hK' := contDiffOn_kernelDzBar hK
    refine (kernel_mul_integrable hK' hf hz).congr ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hmem := mem_diskCircleProdSet_of_mem_unitCircle hz hζ
    rw [← planarWirtingerDerivBar_kernel_left hK hmem]
    have h1 := mixedWirtingerDeriv_comp_mul_unitCircle 0 1 (alphaBetaKernel α β) hu hζ hz
    simp only [mixedWirtingerDeriv_zero_one, pow_one, pow_zero, one_mul] at h1
    rw [h1]
  have hint_11 : Integrable (fun ζ ↦ star ζ * ζ *
      planarWirtingerDeriv (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) * f ζ)
      unitCircleMeasure := by
    have hK' := contDiffOn_kernelDz (contDiffOn_kernelDzBar hK)
    refine (kernel_mul_integrable hK' hf hz).congr ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hmem := mem_diskCircleProdSet_of_mem_unitCircle hz hζ
    have hstep : (kernelDz (kernelDzBar fun z ζ ↦ alphaBetaKernel α β (z * star ζ))) z ζ =
        mixedWirtingerDeriv 1 1 (fun w ↦ alphaBetaKernel α β (w * star ζ)) z := by
      have hst := (mixedWirtingerDeriv_integral_kernel_mul_step 1 1
        (fun z ζ ↦ alphaBetaKernel α β (z * star ζ)) hK).2.2 z ζ hmem
      simpa using hst.symm
    have h1 := mixedWirtingerDeriv_comp_mul_unitCircle 1 1 (alphaBetaKernel α β) hu hζ hz
    rw [hstep, h1]
    simp only [mixedWirtingerDeriv_succ_left, mixedWirtingerDeriv_zero_one, pow_one]
  rw [alphaBetaLaplacian_apply, h11, h10, h01, alphaBetaPoissonIntegral_eq_const_mul]
  dsimp only
  set r2 : ℂ := ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)
  set c : ℂ := alphaBetaNormConst α β
  have hsum : (c * r2 * ∫ ζ, star ζ * ζ * planarWirtingerDeriv
      (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) * f ζ ∂unitCircleMeasure) +
      (c * (α * z) * ∫ ζ, star ζ * planarWirtingerDeriv (alphaBetaKernel α β) (z * star ζ) *
        f ζ ∂unitCircleMeasure) +
      (c * (β * star z) * ∫ ζ, ζ * planarWirtingerDerivBar (alphaBetaKernel α β) (z * star ζ) *
        f ζ ∂unitCircleMeasure) -
      (c * (α * β) * ∫ ζ, alphaBetaKernel α β (z * star ζ) * f ζ ∂unitCircleMeasure) = 0 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    have hzero : (fun ζ ↦
        c * r2 * (star ζ * ζ * planarWirtingerDeriv
          (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) * f ζ) +
        c * (α * z) * (star ζ * planarWirtingerDeriv (alphaBetaKernel α β) (z * star ζ) * f ζ) +
        c * (β * star z) * (ζ * planarWirtingerDerivBar (alphaBetaKernel α β) (z * star ζ) *
          f ζ) -
        c * (α * β) * (alphaBetaKernel α β (z * star ζ) * f ζ)) =ᵐ[unitCircleMeasure] 0 := by
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      have hζ_mul := star_mul_self_of_mem_unitCircleSet hζ
      have hw_mem := mul_star_mem_openUnitDisk hz hζ
      have hlap := (isAlphaBetaHarmonic_alphaBetaKernel α β).laplacian_eq_zero hw_mem
      rw [alphaBetaLaplacian_apply] at hlap
      have hr2_ne : ((1 - ‖z * star ζ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        refine ofReal_ne_zero.mpr ?_
        have hlt : ‖z * star ζ‖ < 1 := mem_openUnitDisk_iff.mp hw_mem
        nlinarith [norm_nonneg (z * star ζ)]
      have hinner := (mul_eq_zero.mp hlap).resolve_left hr2_ne
      rw [norm_mul_star_of_mem_unitCircleSet z hζ] at hinner
      rw [add_assoc, add_sub_assoc] at hinner
      have hsub : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
            planarWirtingerDeriv (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) =
          -(α * (z * star ζ) * planarWirtingerDeriv (alphaBetaKernel α β) (z * star ζ) +
            β * star (z * star ζ) *
              planarWirtingerDerivBar (alphaBetaKernel α β) (z * star ζ) -
            α * β * alphaBetaKernel α β (z * star ζ)) :=
        eq_neg_of_add_eq_zero_left hinner
      change _ = (0 : ℂ)
      rw [hζ_mul, one_mul]
      calc c * r2 * (planarWirtingerDeriv
            (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) * f ζ) +
          c * (α * z) * (star ζ * planarWirtingerDeriv (alphaBetaKernel α β) (z * star ζ) * f ζ) +
          c * (β * star z) * (ζ * planarWirtingerDerivBar (alphaBetaKernel α β) (z * star ζ) *
            f ζ) -
          c * (α * β) * (alphaBetaKernel α β (z * star ζ) * f ζ)
          = c * f ζ * (r2 * planarWirtingerDeriv
              (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) +
            α * (z * star ζ) * planarWirtingerDeriv (alphaBetaKernel α β) (z * star ζ) +
            β * (star z * ζ) * planarWirtingerDerivBar (alphaBetaKernel α β) (z * star ζ) -
            α * β * alphaBetaKernel α β (z * star ζ)) := by ring
        _ = c * f ζ * 0 := by
            congr 1
            dsimp only [r2]
            rw [hsub, star_mul, star_star]
            ring
        _ = 0 := mul_zero _
    have hcomb :
        (∫ ζ, c * r2 * (star ζ * ζ * planarWirtingerDeriv
          (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) * f ζ)
          ∂unitCircleMeasure) +
        (∫ ζ, c * (α * z) * (star ζ * planarWirtingerDeriv (alphaBetaKernel α β) (z * star ζ) *
          f ζ) ∂unitCircleMeasure) +
        (∫ ζ, c * (β * star z) * (ζ * planarWirtingerDerivBar (alphaBetaKernel α β) (z * star ζ) *
          f ζ) ∂unitCircleMeasure) -
        (∫ ζ, c * (α * β) * (alphaBetaKernel α β (z * star ζ) * f ζ) ∂unitCircleMeasure) =
        ∫ ζ, (c * r2 * (star ζ * ζ * planarWirtingerDeriv
          (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) * f ζ) +
        c * (α * z) * (star ζ * planarWirtingerDeriv (alphaBetaKernel α β) (z * star ζ) * f ζ) +
        c * (β * star z) * (ζ * planarWirtingerDerivBar (alphaBetaKernel α β) (z * star ζ) *
          f ζ) -
        c * (α * β) * (alphaBetaKernel α β (z * star ζ) * f ζ)) ∂unitCircleMeasure := by
      let f11 : ℂ → ℂ := fun ζ ↦ c * r2 * (star ζ * ζ * planarWirtingerDeriv
        (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) * f ζ)
      let f10 : ℂ → ℂ := fun ζ ↦ c * (α * z) * (star ζ *
        planarWirtingerDeriv (alphaBetaKernel α β) (z * star ζ) * f ζ)
      let f01 : ℂ → ℂ := fun ζ ↦ c * (β * star z) * (ζ *
        planarWirtingerDerivBar (alphaBetaKernel α β) (z * star ζ) * f ζ)
      let f0 : ℂ → ℂ := fun ζ ↦ c * (α * β) * (alphaBetaKernel α β (z * star ζ) * f ζ)
      have hi11 : Integrable f11 unitCircleMeasure := hint_11.const_mul (c * r2)
      have hi10 : Integrable f10 unitCircleMeasure := hint_10.const_mul (c * (α * z))
      have hi01 : Integrable f01 unitCircleMeasure := hint_01.const_mul (c * (β * star z))
      have hi0 : Integrable f0 unitCircleMeasure := hint_0.const_mul (c * (α * β))
      have h12 := integral_add hi11 hi10
      have h123 := integral_add (hi11.add hi10) hi01
      have h1234 := integral_sub ((hi11.add hi10).add hi01) hi0
      simp only [Pi.add_apply] at h123 h1234
      simpa only [f11, f10, f01, f0] using (h1234.trans (by rw [h123, h12])).symm
    rw [hcomb, integral_congr_ae hzero]
    simp only [Pi.zero_apply, integral_zero]
  have hLHS : r2 * (r2 * (c * ∫ ζ, star ζ * ζ * planarWirtingerDeriv
        (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) * f ζ ∂unitCircleMeasure) +
      α * z * (c * ∫ ζ, star ζ * planarWirtingerDeriv (alphaBetaKernel α β) (z * star ζ) *
        f ζ ∂unitCircleMeasure) +
      β * star z * (c * ∫ ζ, ζ * planarWirtingerDerivBar (alphaBetaKernel α β) (z * star ζ) *
        f ζ ∂unitCircleMeasure) -
      α * β * (c * ∫ ζ, alphaBetaKernel α β (z * star ζ) * f ζ ∂unitCircleMeasure)) =
      r2 * ((c * r2 * ∫ ζ, star ζ * ζ * planarWirtingerDeriv
        (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) * f ζ ∂unitCircleMeasure) +
        (c * (α * z) * ∫ ζ, star ζ * planarWirtingerDeriv (alphaBetaKernel α β) (z * star ζ) *
          f ζ ∂unitCircleMeasure) +
        (c * (β * star z) * ∫ ζ, ζ * planarWirtingerDerivBar (alphaBetaKernel α β) (z * star ζ) *
          f ζ ∂unitCircleMeasure) -
        (c * (α * β) * ∫ ζ, alphaBetaKernel α β (z * star ζ) * f ζ ∂unitCircleMeasure)) := by ring
  change r2 * (r2 * (c * ∫ ζ, star ζ * ζ * planarWirtingerDeriv
        (planarWirtingerDerivBar (alphaBetaKernel α β)) (z * star ζ) * f ζ ∂unitCircleMeasure) +
      α * z * (c * ∫ ζ, star ζ * planarWirtingerDeriv (alphaBetaKernel α β) (z * star ζ) *
        f ζ ∂unitCircleMeasure) +
      β * star z * (c * ∫ ζ, ζ * planarWirtingerDerivBar (alphaBetaKernel α β) (z * star ζ) *
        f ζ ∂unitCircleMeasure) -
      α * β * (c * ∫ ζ, alphaBetaKernel α β (z * star ζ) * f ζ ∂unitCircleMeasure)) = 0
  rw [hLHS, hsum, mul_zero]

end PoissonRegularityAndHarmonicity

/-! ### Proposition `\ref{DPfformula}` (`\eqref{Dfz}`, `\eqref{Df0}`, `\eqref{Df0new}`) -/

section DerivativeFormulas

private lemma planarWirtingerDeriv_alphaBetaPoissonIntegral_formula (α β : ℂ) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDeriv (alphaBetaPoissonIntegral α β φ) z =
      alphaBetaNormConst α β *
        ∫ ζ, (-((α + β + 1) * star z) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) +
            (α + 1) / (1 - z * star ζ) * star ζ) *
            alphaBetaKernel α β (z * star ζ) * φ ζ ∂unitCircleMeasure := by
  have hm := mixedWirtingerDeriv_alphaBetaPoissonIntegral α β hφ 1 0 hz
  simp only [mixedWirtingerDeriv_one_zero, pow_one, pow_zero, mul_one] at hm
  rw [hm]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_unitCircleSet] with ζ hζ
  have hζ_mul := star_mul_self_of_mem_unitCircleSet hζ
  have hw_mem := mul_star_mem_openUnitDisk hz hζ
  rw [planarWirtingerDeriv_alphaBetaKernel α β hw_mem]
  rw [norm_mul_star_of_mem_unitCircleSet z hζ, star_mul, star_star]
  calc star ζ * ((-(α + β + 1) * (ζ * star z / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) +
          (α + 1) / (1 - z * star ζ)) * alphaBetaKernel α β (z * star ζ)) * φ ζ
      = (-(α + β + 1) * (star z * (star ζ * ζ)) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) +
          (α + 1) / (1 - z * star ζ) * star ζ) *
          alphaBetaKernel α β (z * star ζ) * φ ζ := by ring
    _ = (-((α + β + 1) * star z) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) +
          (α + 1) / (1 - z * star ζ) * star ζ) *
          alphaBetaKernel α β (z * star ζ) * φ ζ := by rw [hζ_mul, mul_one]; ring

private lemma planarWirtingerDerivBar_alphaBetaPoissonIntegral_formula (α β : ℂ) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDerivBar (alphaBetaPoissonIntegral α β φ) z =
      alphaBetaNormConst α β *
        ∫ ζ, (-((α + β + 1) * z) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) +
            (β + 1) / (1 - star z * ζ) * ζ) *
            alphaBetaKernel α β (z * star ζ) * φ ζ ∂unitCircleMeasure := by
  have hm := mixedWirtingerDeriv_alphaBetaPoissonIntegral α β hφ 0 1 hz
  simp only [mixedWirtingerDeriv_zero_one, pow_zero, pow_one, one_mul] at hm
  rw [hm]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_unitCircleSet] with ζ hζ
  have hζ_mul := mul_star_self_of_mem_unitCircleSet hζ
  have hw_mem := mul_star_mem_openUnitDisk hz hζ
  rw [planarWirtingerDerivBar_alphaBetaKernel α β hw_mem]
  rw [norm_mul_star_of_mem_unitCircleSet z hζ, star_mul, star_star, mul_comm ζ (star z)]
  calc ζ * ((-(α + β + 1) * (z * star ζ / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) +
          (β + 1) / (1 - star z * ζ)) * alphaBetaKernel α β (z * star ζ)) * φ ζ
      = (-(α + β + 1) * (z * (ζ * star ζ)) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) +
          (β + 1) / (1 - star z * ζ) * ζ) *
          alphaBetaKernel α β (z * star ζ) * φ ζ := by ring
    _ = (-((α + β + 1) * z) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) +
          (β + 1) / (1 - star z * ζ) * ζ) *
          alphaBetaKernel α β (z * star ζ) * φ ζ := by rw [hζ_mul, mul_one]; ring

/-- **Proposition `\ref{DPfformula}` (`\eqref{Dfz}`)**: for `\varphi \in L^1(\mathbb{T})` and
`z \in \mathbb{D}`, `\|D P_{\alpha,\beta}[\varphi](z)\|` equals the sum of the moduli of the
`\partial_z` and `\partial_{\bar z}` differentiated Poisson integrals. -/
theorem norm_fderiv_alphaBetaPoissonIntegral (α β : ℂ) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) z‖ =
      ‖alphaBetaNormConst α β‖ *
        (‖∫ ζ, (-((α + β + 1) * star z) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) +
              (α + 1) / (1 - z * star ζ) * star ζ) *
              alphaBetaKernel α β (z * star ζ) * φ ζ ∂unitCircleMeasure‖ +
         ‖∫ ζ, (-((α + β + 1) * z) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) +
              (β + 1) / (1 - star z * ζ) * ζ) *
              alphaBetaKernel α β (z * star ζ) * φ ζ ∂unitCircleMeasure‖) := by
  rw [norm_fderiv_eq_planarWirtinger_add_bar,
    planarWirtingerDeriv_alphaBetaPoissonIntegral_formula α β hφ hz,
    planarWirtingerDerivBar_alphaBetaPoissonIntegral_formula α β hφ hz,
    norm_mul, norm_mul]
  ring

/-- **Proposition `\ref{DPfformula}` (`\eqref{Df0}`)**: for `\varphi \in L^1(\mathbb{T})`,
`\|D P_{\alpha,\beta}[\varphi](0)\| = |c_{\alpha,\beta}| (|\int_{\mathbb{T}} (\alpha+1)\bar\zeta
\varphi(\zeta) dm(\zeta)| + |\int_{\mathbb{T}} (\beta+1)\zeta \varphi(\zeta) dm(\zeta)|)`. -/
theorem norm_fderiv_alphaBetaPoissonIntegral_zero (α β : ℂ) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) 0‖ =
      ‖alphaBetaNormConst α β‖ *
        (‖∫ ζ, (α + 1) * star ζ * φ ζ ∂unitCircleMeasure‖ +
         ‖∫ ζ, (β + 1) * ζ * φ ζ ∂unitCircleMeasure‖) := by
  have hz0 : (0 : ℂ) ∈ openUnitDisk := by simp [mem_openUnitDisk_iff]
  rw [norm_fderiv_alphaBetaPoissonIntegral α β hφ hz0]
  simp

/-- **Equation `\eqref{Df0new}`**: for `\varphi \in L^1(\mathbb{T})`,
`\|D P_{\alpha,\beta}[\varphi](0)\| = |c_{\alpha,\beta}| I(\varphi)`. -/
theorem norm_fderiv_alphaBetaPoissonIntegral_zero_eq_norm_mul_originFunc (α β : ℂ) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) 0‖ =
      ‖alphaBetaNormConst α β‖ * alphaBetaOriginFunc α β φ := by
  rw [norm_fderiv_alphaBetaPoissonIntegral_zero α β hφ, alphaBetaOriginFunc_def]
  have h1 : (fun ζ ↦ (α + 1) * star ζ * φ ζ) = fun ζ ↦ (α + 1) * (star ζ * φ ζ) := by
    ext ζ; ring
  have h2 : (fun ζ ↦ (β + 1) * ζ * φ ζ) = fun ζ ↦ (β + 1) * (ζ * φ ζ) := by
    ext ζ; ring
  rw [h1, h2, integral_const_mul, integral_const_mul, norm_mul, norm_mul]

end DerivativeFormulas

/-! ### Maximum over `\mathbb{T}` (`\eqref{brisati}`) and Lemma `\ref{Maxeta}` -/

section OriginMaxCharacterization

/-- **Equation `\eqref{brisati}`**: for all `z, w \in \mathbb{C}`,
`\max_{|\eta| = 1} |z \bar\eta + w \eta| = |z| + |w|`. -/
theorem isGreatest_norm_mul_star_add_mul (z w : ℂ) :
    IsGreatest ((fun η : ℂ ↦ ‖z * star η + w * η‖) '' unitCircleSet) (‖z‖ + ‖w‖) := by
  refine ⟨?_, ?_⟩
  · set θ : ℝ := (z.arg - w.arg) / 2
    set η : ℂ := Complex.exp (I * (θ : ℂ))
    have hη_norm : ‖η‖ = 1 := by
      dsimp only [η]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    refine ⟨η, mem_unitCircleSet_iff.mpr hη_norm, ?_⟩
    set φ : ℝ := (z.arg + w.arg) / 2
    have hη_star : star η = Complex.exp (I * (-(θ : ℂ))) := by
      dsimp only [η]
      change (starRingEnd ℂ) (Complex.exp (I * (θ : ℂ))) = _
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1; ring
    have hz_polar : ‖z‖ * Complex.exp (z.arg * I) = z := Complex.norm_mul_exp_arg_mul_I z
    have hw_polar : ‖w‖ * Complex.exp (w.arg * I) = w := Complex.norm_mul_exp_arg_mul_I w
    have h1 : Complex.exp ((z.arg : ℂ) * I) * Complex.exp (I * (-(θ : ℂ))) =
        Complex.exp ((φ : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp only [φ, θ]
      push_cast
      ring
    have h2 : Complex.exp ((w.arg : ℂ) * I) * Complex.exp (I * (θ : ℂ)) =
        Complex.exp ((φ : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp only [φ, θ]
      push_cast
      ring
    have hsum : z * star η + w * η =
        ((‖z‖ + ‖w‖ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I) := by
      calc z * star η + w * η
          = ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * I)) * Complex.exp (I * (-(θ : ℂ))) +
              ((‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * I)) * Complex.exp (I * (θ : ℂ)) := by
            rw [hz_polar, hw_polar, hη_star]
        _ = (‖z‖ : ℂ) * (Complex.exp ((z.arg : ℂ) * I) * Complex.exp (I * (-(θ : ℂ)))) +
            (‖w‖ : ℂ) * (Complex.exp ((w.arg : ℂ) * I) * Complex.exp (I * (θ : ℂ))) := by ring
        _ = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * I) +
            (‖w‖ : ℂ) * Complex.exp ((φ : ℂ) * I) := by rw [h1, h2]
        _ = ((‖z‖ + ‖w‖ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I) := by push_cast; ring
    dsimp only
    rw [hsum, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  · rintro _ ⟨η, hη, rfl⟩
    have hη1 : ‖η‖ = 1 := mem_unitCircleSet_iff.mp hη
    calc ‖z * star η + w * η‖ ≤ ‖z * star η‖ + ‖w * η‖ := norm_add_le _ _
      _ = ‖z‖ * ‖star η‖ + ‖w‖ * ‖η‖ := by rw [norm_mul, norm_mul]
      _ = ‖z‖ + ‖w‖ := by rw [norm_star, hη1, mul_one, mul_one]

/-- **Lemma `\ref{Maxeta}` (`unitCircleMeasure` form)**: for every `\varphi \in L^1(\mathbb{T})`,
`I(\varphi) = \max_{|\eta| = 1} \left| \int_{\mathbb{T}} \bar\zeta \varphi(\zeta)
(|\alpha+1| + |\beta+1| \frac{\bar\eta}{\eta} \zeta^2) dm(\zeta) \right|`. -/
theorem isGreatest_alphaBetaOriginFunc_unitCircleMeasure (α β : ℂ) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) :
    IsGreatest ((fun η : ℂ ↦
      ‖∫ ζ, star ζ * φ ζ *
        (((‖α + 1‖ : ℝ) : ℂ) + ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) * ζ ^ 2)
        ∂unitCircleMeasure‖) '' unitCircleSet)
      (alphaBetaOriginFunc α β φ) := by
  set z : ℂ := ((‖α + 1‖ : ℝ) : ℂ) * ∫ ζ, star ζ * φ ζ ∂unitCircleMeasure
  set w : ℂ := ((‖β + 1‖ : ℝ) : ℂ) * ∫ ζ, ζ * φ ζ ∂unitCircleMeasure
  have hI_eq : alphaBetaOriginFunc α β φ = ‖z‖ + ‖w‖ := by
    rw [alphaBetaOriginFunc_def]
    simp only [z, w, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hint1 : Integrable (fun ζ ↦ star ζ * φ ζ) unitCircleMeasure := by
    have hcont : Continuous (fun θ : ℝ ↦ star (unitCircleParam θ)) :=
      continuous_star.comp Complex.continuous_unitCircleParam
    have hm : AEStronglyMeasurable (fun ζ : ℂ ↦ star ζ) unitCircleMeasure :=
      (Complex.aestronglyMeasurable_unitCircleMeasure_iff).mpr hcont.aestronglyMeasurable
    refine (hφ.norm).mono' (hm.mul hφ.aestronglyMeasurable) ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    rw [norm_mul, norm_star, mem_unitCircleSet_iff.mp hζ, one_mul]
  have hint2 : Integrable (fun ζ ↦ ζ * φ ζ) unitCircleMeasure := by
    have hm : AEStronglyMeasurable (fun ζ : ℂ ↦ ζ) unitCircleMeasure :=
      (Complex.aestronglyMeasurable_unitCircleMeasure_iff).mpr
        Complex.continuous_unitCircleParam.aestronglyMeasurable
    refine (hφ.norm).mono' (hm.mul hφ.aestronglyMeasurable) ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    rw [norm_mul, mem_unitCircleSet_iff.mp hζ, one_mul]
  have hnorm_eq : ∀ η ∈ unitCircleSet,
      ‖∫ ζ, star ζ * φ ζ *
        (((‖α + 1‖ : ℝ) : ℂ) + ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) * ζ ^ 2)
        ∂unitCircleMeasure‖ =
      ‖z * η + w * star η‖ := by
    intro η hη
    have hη1 : ‖η‖ = 1 := mem_unitCircleSet_iff.mp hη
    have hη0 : η ≠ 0 := by intro h0; rw [h0, norm_zero] at hη1; exact zero_ne_one hη1
    have hae : (fun ζ ↦ η * (star ζ * φ ζ *
          (((‖α + 1‖ : ℝ) : ℂ) + ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) * ζ ^ 2))) =ᵐ[unitCircleMeasure]
        fun ζ ↦ ((‖α + 1‖ : ℝ) : ℂ) * η * (star ζ * φ ζ) +
          ((‖β + 1‖ : ℝ) : ℂ) * star η * (ζ * φ ζ) := by
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      have hζ_mul := star_mul_self_of_mem_unitCircleSet hζ
      calc η * (star ζ * φ ζ *
            (((‖α + 1‖ : ℝ) : ℂ) + ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) * ζ ^ 2))
          = ((‖α + 1‖ : ℝ) : ℂ) * η * (star ζ * φ ζ) +
            ((‖β + 1‖ : ℝ) : ℂ) * (η * (star η / η)) * ((star ζ * ζ) * (ζ * φ ζ)) := by ring
        _ = ((‖α + 1‖ : ℝ) : ℂ) * η * (star ζ * φ ζ) +
            ((‖β + 1‖ : ℝ) : ℂ) * star η * (ζ * φ ζ) := by
          rw [mul_div_cancel₀ _ hη0, hζ_mul, one_mul]
    calc ‖∫ ζ, star ζ * φ ζ *
            (((‖α + 1‖ : ℝ) : ℂ) + ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) * ζ ^ 2)
            ∂unitCircleMeasure‖
        = ‖η‖ * ‖∫ ζ, star ζ * φ ζ *
            (((‖α + 1‖ : ℝ) : ℂ) + ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) * ζ ^ 2)
            ∂unitCircleMeasure‖ := by rw [hη1, one_mul]
      _ = ‖η * ∫ ζ, star ζ * φ ζ *
            (((‖α + 1‖ : ℝ) : ℂ) + ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) * ζ ^ 2)
            ∂unitCircleMeasure‖ := (norm_mul _ _).symm
      _ = ‖∫ ζ, η * (star ζ * φ ζ *
            (((‖α + 1‖ : ℝ) : ℂ) + ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) * ζ ^ 2))
            ∂unitCircleMeasure‖ := by rw [← integral_const_mul]
      _ = ‖∫ ζ, (((‖α + 1‖ : ℝ) : ℂ) * η * (star ζ * φ ζ) +
            ((‖β + 1‖ : ℝ) : ℂ) * star η * (ζ * φ ζ)) ∂unitCircleMeasure‖ := by
          rw [integral_congr_ae hae]
      _ = ‖((‖α + 1‖ : ℝ) : ℂ) * η * (∫ ζ, star ζ * φ ζ ∂unitCircleMeasure) +
            ((‖β + 1‖ : ℝ) : ℂ) * star η * (∫ ζ, ζ * φ ζ ∂unitCircleMeasure)‖ := by
          rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = ‖z * η + w * star η‖ := by simp only [z, w]; ring_nf
  have hmax := isGreatest_norm_mul_star_add_mul z w
  rw [← hI_eq] at hmax
  refine ⟨?_, ?_⟩
  · obtain ⟨η', hη', heq⟩ := hmax.1
    refine ⟨star η', ?_, ?_⟩
    · simpa [mem_unitCircleSet_iff] using hη'
    · dsimp only
      rw [hnorm_eq (star η') (by simpa [mem_unitCircleSet_iff] using hη'), star_star]
      exact heq
  · rintro _ ⟨η, hη, rfl⟩
    dsimp only
    rw [hnorm_eq η hη]
    exact hmax.2 ⟨star η, by simpa [mem_unitCircleSet_iff] using hη, by dsimp only; rw [star_star]⟩

/-- **Lemma `\ref{Maxeta}` (`\eqref{maxeta}`)**: for every `\varphi \in L^1(\mathbb{T})`,
`I(\varphi) = \frac{1}{2\pi} \max_{|\eta| = 1} \left|\int_{-\pi}^{\pi} e^{-it} \varphi(e^{it})
(|\alpha+1| + |\beta+1| \frac{\bar\eta}{\eta} e^{2it}) dt\right|`. -/
theorem isGreatest_alphaBetaOriginFunc (α β : ℂ) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) :
    IsGreatest ((fun η : ℂ ↦
      (2 * π)⁻¹ * ‖∫ t in (-π)..π, Complex.exp (-(t : ℂ) * I) *
        φ (Complex.exp ((t : ℂ) * I)) *
        (((‖α + 1‖ : ℝ) : ℂ) +
          ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) * Complex.exp (2 * (t : ℂ) * I))‖) ''
        unitCircleSet)
      (alphaBetaOriginFunc α β φ) := by
  have hmax := isGreatest_alphaBetaOriginFunc_unitCircleMeasure α β hφ
  have heq : ∀ η : ℂ,
      ‖∫ ζ, star ζ * φ ζ *
        (((‖α + 1‖ : ℝ) : ℂ) + ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) * ζ ^ 2)
        ∂unitCircleMeasure‖ =
      (2 * π)⁻¹ * ‖∫ t in (-π)..π, Complex.exp (-(t : ℂ) * I) *
        φ (Complex.exp ((t : ℂ) * I)) *
        (((‖α + 1‖ : ℝ) : ℂ) +
          ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) * Complex.exp (2 * (t : ℂ) * I))‖ := by
    intro η
    rw [Complex.integral_unitCircleMeasure_eq]
    have hsmul : ‖(2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
          star (unitCircleParam θ) * φ (unitCircleParam θ) *
            (((‖α + 1‖ : ℝ) : ℂ) + ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) *
              (unitCircleParam θ) ^ 2)‖ =
        (2 * π)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * π),
          star (unitCircleParam θ) * φ (unitCircleParam θ) *
            (((‖α + 1‖ : ℝ) : ℂ) + ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) *
              (unitCircleParam θ) ^ 2)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hsmul]
    congr 2
    let g : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ) * I) *
      φ (Complex.exp ((t : ℂ) * I)) *
      (((‖α + 1‖ : ℝ) : ℂ) +
        ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) * Complex.exp (2 * (t : ℂ) * I))
    have hg_eq : (fun θ : ℝ ↦ star (unitCircleParam θ) * φ (unitCircleParam θ) *
          (((‖α + 1‖ : ℝ) : ℂ) + ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) *
            (unitCircleParam θ) ^ 2)) = g := by
      ext t
      dsimp only [g]
      have h1 : star (unitCircleParam t) = Complex.exp (-(t : ℂ) * I) := by
        rw [star_unitCircleParam, unitCircleParam_def]
        congr 1; push_cast; ring
      have h2 : unitCircleParam t = Complex.exp ((t : ℂ) * I) := by
        rw [unitCircleParam_def]; congr 1; ring
      have h3 : (unitCircleParam t) ^ 2 = Complex.exp (2 * (t : ℂ) * I) := by
        rw [h2, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [h1, h3, h2]
    have hper : Function.Periodic g (2 * π) := by
      intro t
      dsimp only [g]
      have harg1 : -(t + 2 * π : ℝ) * (I : ℂ) = -(t : ℂ) * I - 2 * π * I := by
        push_cast; ring
      have harg2 : ((t + 2 * π : ℝ) : ℂ) * I = (t : ℂ) * I + 2 * π * I := by
        push_cast; ring
      have harg3 : 2 * ((t + 2 * π : ℝ) : ℂ) * I =
          2 * (t : ℂ) * I + ((2 : ℕ) : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [harg1, harg2, harg3, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
        Complex.exp_two_pi_mul_I, inv_one, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I,
        mul_one, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    have hshift := hper.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at hshift
    rw [hg_eq, hshift]
  refine ⟨?_, ?_⟩
  · obtain ⟨η, hη, hval⟩ := hmax.1
    refine ⟨η, hη, ?_⟩
    dsimp only
    rw [← heq η]
    exact hval
  · rintro _ ⟨η, hη, rfl⟩
    dsimp only
    rw [← heq η]
    exact hmax.2 ⟨η, hη, rfl⟩

end OriginMaxCharacterization

end Papers.arxiv_2312_06894
