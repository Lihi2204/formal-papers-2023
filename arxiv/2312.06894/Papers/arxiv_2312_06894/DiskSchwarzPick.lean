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

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2312_06894.KernelEstimates
import Papers.arxiv_2312_06894.PoissonDifferentiation
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Disk Schwarz–Pick Estimates and Comparisons with Prior Bounds

This module formalizes the pointwise Schwarz–Pick estimates for `(\alpha, \beta)`-Poisson
integrals across the open unit disc `\mathbb{D}`, together with the `\alpha`-harmonic
specializations, Legendre duplication rewriting, Beta-function monotonicity, strict comparisons
with earlier bounds, and `Lemma \ref{dva rada}`. All proofs use standard Lean axioms.

## Main declarations

* `norm_fderiv_alphaBetaPoissonIntegral_le_integral`: `\eqref{estimateDPalphabeta}`.
* `norm_alphaBetaKernel_le_rpow_div`, `norm_alphaBetaKernel_le_two_rpow_div`:
  `\eqref{procenaualphabeta}` pointwise upper bounds on `|u_{\alpha,\beta}(z\bar\zeta)|`.
* `theorem_Dfzp_of_one_lt`, `theorem_Dfzp_one`, `theorem_Dfzp_one_uniform`, `theorem_Dfzp`:
  `Theorem \ref{Dfzp}` for `1 < p \le \infty`, `p = 1`, and unified `1 \le p \le \infty`.
* `theorem_Df0alpha`, `df0alpha_const_lt_theoremLI`: `\eqref{Df0alpha}` and its strict sharpness
  comparison with `Theorem \ref{Teorem LI}` for all `\alpha > -1`.
* `df0alpha_const_eq_legendre`, `df0alpha_const_eq_beta`, `theorem_Dfzalphainfty`,
  `theorem_Dfzalphainfty_beta`: Legendre duplication and `\eqref{Dfzalphainfty}` for `\alpha > 0`.
* `beta_div_pi_zero`, `strictAntiOn_beta_div_pi`, `dfzalphainfty_const_lt_dva_rada`:
  strict monotonicity of `B(\alpha/2 + 1/2, 1/2)/\pi` on `[0, \infty)` and strict comparison with
  the constant in `Lemma \ref{dva rada}`.
* `lemma_dva_rada_neg`, `lemma_dva_rada_nonneg`, `lemma_dva_rada`: `Lemma \ref{dva rada}` for
  `\alpha`-harmonic Poisson integrals (`-1 < \alpha < 0` and `\alpha \ge 0`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.06894`):
* Section 1 (`main.tex:151-159`): `lemma_dva_rada_neg`, `lemma_dva_rada_nonneg`, `lemma_dva_rada`.
* Section 3 (`main.tex:474-516`): `norm_fderiv_alphaBetaPoissonIntegral_le_integral`,
  `norm_alphaBetaKernel_le_rpow_div`, `norm_alphaBetaKernel_le_two_rpow_div`,
  `theorem_Dfzp_of_one_lt`, `theorem_Dfzp_one`, `theorem_Dfzp_one_uniform`, `theorem_Dfzp`.
* Section 3 (`main.tex:528-551`): `theorem_Df0alpha`, `df0alpha_const_lt_theoremLI`,
  `df0alpha_const_eq_legendre`, `df0alpha_const_eq_beta`, `theorem_Dfzalphainfty`,
  `theorem_Dfzalphainfty_beta`, `beta_div_pi_zero`, `strictAntiOn_beta_div_pi`,
  `dfzalphainfty_const_lt_dva_rada`.

## Formalization Notes

None in the declarations of this module.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2312_06894

/-! ### Auxiliary Measurability, Integrability, and $L^p$ Helpers -/

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ openUnitDisk) : 0 < 1 - ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  nlinarith [norm_nonneg z]

private lemma mul_star_mem_openUnitDisk {z ζ : ℂ} (hz : z ∈ openUnitDisk)
    (hζ : ζ ∈ unitCircleSet) : z * star ζ ∈ openUnitDisk := by
  rw [mem_openUnitDisk_iff, norm_mul, norm_star, mem_unitCircleSet_iff.mp hζ, mul_one]
  exact mem_openUnitDisk_iff.mp hz

private lemma norm_mul_star_eq (z : ℂ) {ζ : ℂ} (hζ : ζ ∈ unitCircleSet) : ‖z * star ζ‖ = ‖z‖ := by
  rw [norm_mul, norm_star, mem_unitCircleSet_iff.mp hζ, mul_one]

private lemma continuous_alphaBetaKernel_unitCircleParam (α β : ℂ) {z : ℂ}
    (hz : z ∈ openUnitDisk) :
    Continuous fun θ : ℝ ↦ alphaBetaKernel α β (z * star (unitCircleParam θ)) := by
  refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
  have hθ : z * star (unitCircleParam θ) ∈ openUnitDisk :=
    mul_star_mem_openUnitDisk hz (mem_unitCircleSet_iff.mpr (Complex.norm_unitCircleParam θ))
  have hlin : Continuous fun t : ℝ ↦ z * star (unitCircleParam t) :=
    continuous_const.mul (continuous_star.comp Complex.continuous_unitCircleParam)
  exact ContinuousAt.comp (g := alphaBetaKernel α β)
    (f := fun t : ℝ ↦ z * star (unitCircleParam t))
    ((contDiffOn_alphaBetaKernel α β).continuousOn.continuousAt
      (isOpen_openUnitDisk.mem_nhds hθ))
    hlin.continuousAt

private lemma exists_bound_norm_alphaBetaKernel (α β : ℂ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ ∈ unitCircleSet, ‖alphaBetaKernel α β (z * star ζ)‖ ≤ M := by
  have hsp : unitCircleSet = Metric.sphere (0 : ℂ) 1 := by
    ext ζ; simp [mem_unitCircleSet_iff]
  have hcomp : IsCompact unitCircleSet := by rw [hsp]; exact isCompact_sphere (0 : ℂ) 1
  have hcont : ContinuousOn (fun ζ : ℂ ↦ alphaBetaKernel α β (z * star ζ)) unitCircleSet :=
    (contDiffOn_alphaBetaKernel α β).continuousOn.comp
      (continuous_const.mul continuous_star).continuousOn
      (fun _ hζ ↦ mul_star_mem_openUnitDisk hz hζ)
  obtain ⟨B, hB⟩ := hcomp.bddAbove_image hcont.norm
  exact ⟨max B 0, le_max_right _ _, fun ζ hζ ↦
    le_trans (hB (mem_image_of_mem _ hζ)) (le_max_left _ _)⟩

private lemma integrable_norm_alphaBetaKernel_mul_norm (α β : ℂ) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    Integrable (fun ζ ↦ ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖) unitCircleMeasure := by
  obtain ⟨M, hM, hbd⟩ := exists_bound_norm_alphaBetaKernel α β hz
  have hmeas_u : AEStronglyMeasurable (fun ζ ↦ ‖alphaBetaKernel α β (z * star ζ)‖)
      unitCircleMeasure :=
    (Complex.aestronglyMeasurable_unitCircleMeasure_iff).mpr
      (continuous_alphaBetaKernel_unitCircleParam α β hz).norm.aestronglyMeasurable
  refine (hφ.norm.const_mul M).mono' (hmeas_u.mul hφ.norm.aestronglyMeasurable) ?_
  filter_upwards [ae_mem_unitCircleSet] with ζ hζ
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbd ζ hζ) (norm_nonneg _)

private lemma memLp_norm_alphaBetaKernel (α β : ℂ) {z : ℂ} (hz : z ∈ openUnitDisk) (q : ℝ≥0∞) :
    MemLp (fun ζ ↦ ‖alphaBetaKernel α β (z * star ζ)‖) q unitCircleMeasure := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  obtain ⟨M, _, hbd⟩ := exists_bound_norm_alphaBetaKernel α β hz
  have hmeas : AEStronglyMeasurable (fun ζ ↦ ‖alphaBetaKernel α β (z * star ζ)‖)
      unitCircleMeasure :=
    (Complex.aestronglyMeasurable_unitCircleMeasure_iff).mpr
      (continuous_alphaBetaKernel_unitCircleParam α β hz).norm.aestronglyMeasurable
  refine MemLp.of_bound hmeas M ?_
  filter_upwards [ae_mem_unitCircleSet] with ζ hζ
  simpa [Real.norm_of_nonneg (norm_nonneg _)] using hbd ζ hζ

private lemma eLpNorm_real_eq_ofReal_integral_rpow {g : ℂ → ℝ} {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hq_top : q ≠ ⊤) (hg : MemLp g q unitCircleMeasure)
    (hgnn : ∀ ζ, 0 ≤ g ζ) :
    eLpNorm g q unitCircleMeasure =
      ENNReal.ofReal ((∫ ζ, g ζ ^ q.toReal ∂unitCircleMeasure) ^ (1 / q.toReal)) := by
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hnorm_eq : (fun ζ ↦ ‖g ζ‖ ^ q.toReal) = fun ζ ↦ g ζ ^ q.toReal :=
    funext fun ζ ↦ by rw [Real.norm_of_nonneg (hgnn ζ)]
  have hint : Integrable (fun ζ ↦ g ζ ^ q.toReal) unitCircleMeasure := by
    rw [← hnorm_eq]
    simpa [ENNReal.toReal_ofReal hr.le] using ((ENNReal.ofReal_toReal hq_top).symm ▸ hg :
      MemLp g (ENNReal.ofReal q.toReal) unitCircleMeasure).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  have hlin : ∫⁻ ζ, ‖g ζ‖ₑ ^ q.toReal ∂unitCircleMeasure =
      ENNReal.ofReal (∫ ζ, g ζ ^ q.toReal ∂unitCircleMeasure) := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ζ ↦ Real.rpow_nonneg (hgnn ζ) _)
      hint.aestronglyMeasurable, ENNReal.ofReal_toReal ((hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun ζ ↦ Real.rpow_nonneg (hgnn ζ) _)).mp hint.2).ne]
    exact lintegral_congr fun ζ ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (hgnn ζ),
        ENNReal.ofReal_rpow_of_nonneg (hgnn ζ) hr.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hg.aestronglyMeasurable, hlin,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ζ ↦ Real.rpow_nonneg (hgnn ζ) _)
      (by positivity)]

private lemma integral_norm_eq_toReal_eLpNorm_one {φ : ℂ → ℂ}
    (hφ : MemLp φ 1 unitCircleMeasure) :
    ∫ ζ, ‖φ ζ‖ ∂unitCircleMeasure = (eLpNorm φ 1 unitCircleMeasure).toReal := by
  have hint : Integrable φ unitCircleMeasure := memLp_one_iff_integrable.mp hφ
  rw [eLpNorm_one_eq_lintegral_eNorm hφ.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hint.norm.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun ζ ↦ by rw [ofReal_norm]

/-! ### Equation `\eqref{estimateDPalphabeta}` and Kernel Bounds `\eqref{procenaualphabeta}` -/

section EstimateDPAndKernel

/-- **Equation `\eqref{estimateDPalphabeta}` (`main.tex:486-492`)**: for
`\varphi \in L^1(\mathbb{T})` and `z \in \mathbb{D}`,
`\|DP_{\alpha,\beta}[\varphi](z)\| \le |c_{\alpha,\beta}|
\frac{|\alpha+1|+|\beta+1|+|\alpha z|+|\beta z|}{1-|z|^2}
\int_{\mathbb{T}} |u_{\alpha,\beta}(z\bar\zeta)|\,|\varphi(\zeta)|\,dm(\zeta)`. -/
theorem norm_fderiv_alphaBetaPoissonIntegral_le_integral (α β : ℂ) {φ : ℂ → ℂ}
    (hφ : Integrable φ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) z‖ ≤
      ‖alphaBetaNormConst α β‖ *
        ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) / (1 - ‖z‖ ^ 2)) *
        ∫ ζ, ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖ ∂unitCircleMeasure := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1r : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hint_uφ : Integrable (fun ζ ↦ ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖)
      unitCircleMeasure := integrable_norm_alphaBetaKernel_mul_norm α β hφ hz
  let A : ℂ → ℂ := fun ζ ↦
    -((α + β + 1) * star z) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + (α + 1) / (1 - z * star ζ) * star ζ
  let B : ℂ → ℂ := fun ζ ↦
    -((α + β + 1) * z) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + (β + 1) / (1 - star z * ζ) * ζ
  have hcont_A : Continuous fun θ : ℝ ↦ A (unitCircleParam θ) := by
    refine continuous_const.add ((continuous_const.div ?_ fun θ ↦ ?_).mul
      (continuous_star.comp Complex.continuous_unitCircleParam))
    · exact continuous_const.sub
        (continuous_const.mul (continuous_star.comp Complex.continuous_unitCircleParam))
    · intro h0
      have h1 : ‖z * star (unitCircleParam θ)‖ = 1 := by
        rw [← sub_eq_zero.mp h0, norm_one]
      rw [norm_mul, norm_star, Complex.norm_unitCircleParam, mul_one] at h1
      linarith
  have hcont_B : Continuous fun θ : ℝ ↦ B (unitCircleParam θ) := by
    refine continuous_const.add ((continuous_const.div ?_ fun θ ↦ ?_).mul
      Complex.continuous_unitCircleParam)
    · exact continuous_const.sub (continuous_const.mul Complex.continuous_unitCircleParam)
    · intro h0
      have h1 : ‖star z * unitCircleParam θ‖ = 1 := by
        rw [← sub_eq_zero.mp h0, norm_one]
      rw [norm_mul, norm_star, Complex.norm_unitCircleParam, mul_one] at h1
      linarith
  have hmeas_A : AEStronglyMeasurable
      (fun ζ ↦ ‖A ζ * alphaBetaKernel α β (z * star ζ) * φ ζ‖) unitCircleMeasure := by
    have hm1 : AEStronglyMeasurable (fun ζ ↦ A ζ * alphaBetaKernel α β (z * star ζ))
        unitCircleMeasure :=
      (Complex.aestronglyMeasurable_unitCircleMeasure_iff).mpr
        (hcont_A.mul (continuous_alphaBetaKernel_unitCircleParam α β hz)).aestronglyMeasurable
    exact (hm1.mul hφ.aestronglyMeasurable).norm
  have hmeas_B : AEStronglyMeasurable
      (fun ζ ↦ ‖B ζ * alphaBetaKernel α β (z * star ζ) * φ ζ‖) unitCircleMeasure := by
    have hm1 : AEStronglyMeasurable (fun ζ ↦ B ζ * alphaBetaKernel α β (z * star ζ))
        unitCircleMeasure :=
      (Complex.aestronglyMeasurable_unitCircleMeasure_iff).mpr
        (hcont_B.mul (continuous_alphaBetaKernel_unitCircleParam α β hz)).aestronglyMeasurable
    exact (hm1.mul hφ.aestronglyMeasurable).norm
  set cA : ℝ := (‖α + 1‖ + ‖β * z‖) / (1 - ‖z‖ ^ 2)
  set cB : ℝ := (‖β + 1‖ + ‖α * z‖) / (1 - ‖z‖ ^ 2)
  have hpt_A : ∀ᵐ ζ ∂unitCircleMeasure,
      ‖A ζ * alphaBetaKernel α β (z * star ζ) * φ ζ‖ ≤
        cA * (‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖) := by
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hfac := norm_kernel_deriv_factor_le α β hz hζ
    have hβz : ‖β * star z‖ = ‖β * z‖ := by rw [norm_mul, norm_star, ← norm_mul]
    rw [hβz] at hfac
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hfac (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hpt_B : ∀ᵐ ζ ∂unitCircleMeasure,
      ‖B ζ * alphaBetaKernel α β (z * star ζ) * φ ζ‖ ≤
        cB * (‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖) := by
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hfac := norm_kernel_deriv_conj_factor_le α β hz hζ
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hfac (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hint_A : Integrable (fun ζ ↦ ‖A ζ * alphaBetaKernel α β (z * star ζ) * φ ζ‖)
      unitCircleMeasure := by
    refine (hint_uφ.const_mul cA).mono' hmeas_A ?_
    filter_upwards [hpt_A] with ζ hζ
    rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have hint_B : Integrable (fun ζ ↦ ‖B ζ * alphaBetaKernel α β (z * star ζ) * φ ζ‖)
      unitCircleMeasure := by
    refine (hint_uφ.const_mul cB).mono' hmeas_B ?_
    filter_upwards [hpt_B] with ζ hζ
    rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have hle_A : ‖∫ ζ, A ζ * alphaBetaKernel α β (z * star ζ) * φ ζ ∂unitCircleMeasure‖ ≤
      cA * ∫ ζ, ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖ ∂unitCircleMeasure := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_ae hint_A (hint_uφ.const_mul cA) hpt_A
  have hle_B : ‖∫ ζ, B ζ * alphaBetaKernel α β (z * star ζ) * φ ζ ∂unitCircleMeasure‖ ≤
      cB * ∫ ζ, ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖ ∂unitCircleMeasure := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_ae hint_B (hint_uφ.const_mul cB) hpt_B
  rw [norm_fderiv_alphaBetaPoissonIntegral α β hφ hz]
  change ‖alphaBetaNormConst α β‖ *
      (‖∫ ζ, A ζ * alphaBetaKernel α β (z * star ζ) * φ ζ ∂unitCircleMeasure‖ +
       ‖∫ ζ, B ζ * alphaBetaKernel α β (z * star ζ) * φ ζ ∂unitCircleMeasure‖) ≤ _
  calc ‖alphaBetaNormConst α β‖ *
        (‖∫ ζ, A ζ * alphaBetaKernel α β (z * star ζ) * φ ζ ∂unitCircleMeasure‖ +
         ‖∫ ζ, B ζ * alphaBetaKernel α β (z * star ζ) * φ ζ ∂unitCircleMeasure‖)
      ≤ ‖alphaBetaNormConst α β‖ *
          (cA * (∫ ζ, ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖ ∂unitCircleMeasure) +
           cB * (∫ ζ, ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖ ∂unitCircleMeasure)) :=
        mul_le_mul_of_nonneg_left (add_le_add hle_A hle_B) (norm_nonneg _)
    _ = ‖alphaBetaNormConst α β‖ *
          ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) / (1 - ‖z‖ ^ 2)) *
          ∫ ζ, ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖ ∂unitCircleMeasure := by
        dsimp only [cA, cB]; ring

/-- **Equation `\eqref{procenaualphabeta}` (first inequality, `main.tex:504-506`)**: for
`\Re\alpha + \Re\beta > -1`, `z \in \mathbb{D}`, and `\zeta \in \mathbb{T}`,
`|u_{\alpha,\beta}(z\bar\zeta)| \le e^{\frac{\pi}{2}|\Im\alpha - \Im\beta|}
\frac{(1 - |z|^2)^{\Re\alpha + \Re\beta + 1}}{(1 - |z|)^{\Re\alpha + \Re\beta + 2}}`. -/
theorem norm_alphaBetaKernel_le_rpow_div {α β : ℂ} (hre : -1 < α.re + β.re)
    {z ζ : ℂ} (hz : z ∈ openUnitDisk) (hζ : ζ ∈ unitCircleSet) :
    ‖alphaBetaKernel α β (z * star ζ)‖ ≤
      Real.exp (π / 2 * |α.im - β.im|) *
        ((1 - ‖z‖ ^ 2) ^ (α.re + β.re + 1) / (1 - ‖z‖) ^ (α.re + β.re + 2)) := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have h1r_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hw := mul_star_mem_openUnitDisk hz hζ
  have hle := norm_alphaBetaKernel_le α β hw
  rw [norm_mul_star_eq z hζ, mul_div_assoc] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have hrev : 1 - ‖z‖ ≤ ‖1 - z * star ζ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (z * star ζ)
    rwa [norm_one, norm_mul_star_eq z hζ] at h
  have hden : (1 - ‖z‖) ^ (α.re + β.re + 2) ≤ ‖1 - z * star ζ‖ ^ (α.re + β.re + 2) :=
    Real.rpow_le_rpow h1z_pos.le hrev (by linarith)
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg h1r_pos.le _)
    (Real.rpow_pos_of_pos h1z_pos _) hden

/-- **Equation `\eqref{procenaualphabeta}` (second inequality, `main.tex:504-509`)**: for
`\Re\alpha + \Re\beta > -1`, `z \in \mathbb{D}`, and `\zeta \in \mathbb{T}`,
`|u_{\alpha,\beta}(z\bar\zeta)| \le e^{\frac{\pi}{2}|\Im\alpha - \Im\beta|}
\frac{2^{\Re\alpha + \Re\beta + 2}}{1 - |z|^2}`. -/
theorem norm_alphaBetaKernel_le_two_rpow_div {α β : ℂ} (hre : -1 < α.re + β.re)
    {z ζ : ℂ} (hz : z ∈ openUnitDisk) (hζ : ζ ∈ unitCircleSet) :
    ‖alphaBetaKernel α β (z * star ζ)‖ ≤
      Real.exp (π / 2 * |α.im - β.im|) * (2 ^ (α.re + β.re + 2) / (1 - ‖z‖ ^ 2)) := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have h1pz_pos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have h1r_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  refine (norm_alphaBetaKernel_le_rpow_div hre hz hζ).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have hfac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
  have hrew : (1 - ‖z‖ ^ 2) ^ (α.re + β.re + 1) / (1 - ‖z‖) ^ (α.re + β.re + 2) =
      (1 + ‖z‖) ^ (α.re + β.re + 2) / (1 - ‖z‖ ^ 2) := by
    have h1 : (1 - ‖z‖) ^ (α.re + β.re + 2) =
        (1 - ‖z‖) ^ (α.re + β.re + 1) * (1 - ‖z‖) := by
      rw [show α.re + β.re + 2 = (α.re + β.re + 1) + 1 by ring,
        Real.rpow_add h1z_pos, Real.rpow_one]
    have h2 : (1 + ‖z‖) ^ (α.re + β.re + 2) =
        (1 + ‖z‖) ^ (α.re + β.re + 1) * (1 + ‖z‖) := by
      rw [show α.re + β.re + 2 = (α.re + β.re + 1) + 1 by ring,
        Real.rpow_add h1pz_pos, Real.rpow_one]
    rw [hfac, Real.mul_rpow h1z_pos.le h1pz_pos.le, h1, h2]
    have hne1 : (1 - ‖z‖) ^ (α.re + β.re + 1) ≠ 0 := (Real.rpow_pos_of_pos h1z_pos _).ne'
    field_simp [hne1, h1z_pos.ne', h1pz_pos.ne']
  rw [hrew]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow h1pz_pos.le (by linarith) (by linarith)) h1r_pos.le

end EstimateDPAndKernel

/-! ### `Theorem \ref{Dfzp}` (`main.tex:474-516`) -/

section TheoremDfzp

/-- **Theorem `\ref{Dfzp}` (`1 < p \le \infty`, explicit constant, `main.tex:494-500`)**: for
`\Re\alpha + \Re\beta > -1`, `1 < p \le \infty` with Hölder conjugate `q`,
`\varphi \in L^p(\mathbb{T})`, and `z \in \mathbb{D}`,
`\|DP_{\alpha,\beta}[\varphi](z)\| \le |c_{\alpha,\beta}|
e^{\frac{\pi}{2}|\Im\alpha - \Im\beta|}
\left(\frac{\Gamma(q(\Re\alpha + \Re\beta + 2) - 1)}{\Gamma^2(q(\Re\alpha + \Re\beta + 2)/2)}
\right)^{1/q} \frac{|\alpha+1|+|\beta+1|+|\alpha z|+|\beta z|}{(1-|z|^2)^{1 + 1/p}}
\|\varphi\|_{L^p(\mathbb{T})}`. -/
theorem theorem_Dfzp_of_one_lt {α β : ℂ} (hre : -1 < α.re + β.re) {p q : ℝ≥0∞}
    (hp : 1 < p) (hpq : p.HolderConjugate q) {φ : ℂ → ℂ} (hφ : MemLp φ p unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) z‖ ≤
      ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) *
        (Real.Gamma (q.toReal * (α.re + β.re + 2) - 1) /
          Real.Gamma (q.toReal * (α.re + β.re + 2) / 2) ^ 2) ^ (1 / q.toReal) *
        ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) /
          (1 - ‖z‖ ^ 2) ^ (1 + if p = ⊤ then (0 : ℝ) else 1 / p.toReal)) *
        (eLpNorm φ p unitCircleMeasure).toReal := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have := hpq
  have h1r : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hφ_int : Integrable φ unitCircleMeasure :=
    memLp_one_iff_integrable.mp (hφ.mono_exponent hp.le)
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hpq.symm.one_le).ne'
  have hq_top : q ≠ ⊤ := (hpq.symm.lt_top_iff_one_lt.mpr hp).ne
  have hq1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hpq.symm.one_le
  have hq_pos : 0 < q.toReal := by linarith
  let v : ℂ → ℝ := fun ζ ↦ ‖alphaBetaKernel α β (z * star ζ)‖
  have hv_lp : MemLp v q unitCircleMeasure := memLp_norm_alphaBetaKernel α β hz q
  have hhol := TauCeti.enorm_integral_mul_le (p := p) (q := q)
    (u := fun ζ ↦ ‖φ ζ‖) (v := v) (μ := unitCircleMeasure)
  have heLp_norm : eLpNorm (fun ζ ↦ ‖φ ζ‖) p unitCircleMeasure =
      eLpNorm φ p unitCircleMeasure := eLpNorm_norm φ hφ.aestronglyMeasurable
  have hv_eLp : eLpNorm v q unitCircleMeasure =
      ENNReal.ofReal ((∫ ζ, v ζ ^ q.toReal ∂unitCircleMeasure) ^ (1 / q.toReal)) :=
    eLpNorm_real_eq_ofReal_integral_rpow hq0 hq_top hv_lp (fun _ ↦ norm_nonneg _)
  have hint_nn : 0 ≤ ∫ ζ, ‖φ ζ‖ * v ζ ∂unitCircleMeasure :=
    integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hhol_real : ∫ ζ, v ζ * ‖φ ζ‖ ∂unitCircleMeasure ≤
      (eLpNorm φ p unitCircleMeasure).toReal *
        (∫ ζ, v ζ ^ q.toReal ∂unitCircleMeasure) ^ (1 / q.toReal) := by
    rw [heLp_norm, hv_eLp] at hhol
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hφ.eLpNorm_ne_top (by simp)) hhol
    rw [toReal_eNorm, Real.norm_of_nonneg hint_nn, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)] at htr
    simpa only [mul_comm (v _)] using htr
  have hest := lemma_estuabp hre hq1 hz
  set G : ℝ := Real.Gamma (q.toReal * (α.re + β.re + 2) - 1) /
      Real.Gamma (q.toReal * (α.re + β.re + 2) / 2) ^ 2
  have hG_nn : 0 ≤ G := div_nonneg
    (Real.Gamma_pos_of_pos (by nlinarith)).le (sq_nonneg _)
  have hpow_est : (∫ ζ, v ζ ^ q.toReal ∂unitCircleMeasure) ^ (1 / q.toReal) ≤
      Real.exp (π / 2 * |α.im - β.im|) * G ^ (1 / q.toReal) *
        (1 - ‖z‖ ^ 2) ^ ((1 - q.toReal) / q.toReal) := by
    have h1 := Real.rpow_le_rpow (z := 1 / q.toReal)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hest (by positivity)
    refine h1.trans_eq ?_
    have hmul_eq : Real.exp (q.toReal * π / 2 * |α.im - β.im|) *
          Real.Gamma (q.toReal * (α.re + β.re + 2) - 1) /
            Real.Gamma (q.toReal * (α.re + β.re + 2) / 2) ^ 2 *
          (1 - ‖z‖ ^ 2) ^ (1 - q.toReal) =
        (Real.exp (q.toReal * π / 2 * |α.im - β.im|) * G) * (1 - ‖z‖ ^ 2) ^ (1 - q.toReal) := by
      dsimp only [G]; ring
    rw [hmul_eq, Real.mul_rpow (mul_nonneg (Real.exp_pos _).le hG_nn) (Real.rpow_nonneg h1r.le _),
      Real.mul_rpow (Real.exp_pos _).le hG_nn, ← Real.exp_mul, ← Real.rpow_mul h1r.le]
    congr 2
    · congr 1; field_simp [hq_pos.ne']
    · congr 1; ring
  have hexp_eq : (1 - q.toReal) / q.toReal = -(if p = ⊤ then (0 : ℝ) else 1 / p.toReal) := by
    by_cases hp_top : p = ⊤
    · subst hp_top
      have hq_eq : q = 1 := hpq.eq_top_iff_eq_one.mp rfl
      simp [hq_eq]
    · simp only [hp_top, ↓reduceIte]
      have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
      have hp_ne : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp_top).ne'
      have htr := congr_arg ENNReal.toReal hpq.inv_add_inv_eq_one
      rw [ENNReal.toReal_add (by simp [hp0]) (by simp [hq0]), ENNReal.toReal_one,
        ENNReal.toReal_inv, ENNReal.toReal_inv] at htr
      field_simp [hp_ne, hq_pos.ne'] at htr ⊢
      linarith
  have hbase_le := norm_fderiv_alphaBetaPoissonIntegral_le_integral α β hφ_int hz
  have hcomb : (1 - ‖z‖ ^ 2) ^ ((1 - q.toReal) / q.toReal) / (1 - ‖z‖ ^ 2) =
      1 / (1 - ‖z‖ ^ 2) ^ (1 + if p = ⊤ then (0 : ℝ) else 1 / p.toReal) := by
    rw [hexp_eq, Real.rpow_add h1r, Real.rpow_one, Real.rpow_neg h1r.le]
    field_simp [h1r.ne', (Real.rpow_pos_of_pos h1r _).ne']
  have hfac_nn : 0 ≤ ‖alphaBetaNormConst α β‖ *
      ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) / (1 - ‖z‖ ^ 2)) :=
    mul_nonneg (norm_nonneg _) (div_nonneg (by positivity) h1r.le)
  have hint_le : ∫ ζ, v ζ * ‖φ ζ‖ ∂unitCircleMeasure ≤
      (eLpNorm φ p unitCircleMeasure).toReal *
        (Real.exp (π / 2 * |α.im - β.im|) * G ^ (1 / q.toReal) *
          (1 - ‖z‖ ^ 2) ^ ((1 - q.toReal) / q.toReal)) :=
    hhol_real.trans (mul_le_mul_of_nonneg_left hpow_est ENNReal.toReal_nonneg)
  calc ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) z‖
      ≤ ‖alphaBetaNormConst α β‖ *
          ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) / (1 - ‖z‖ ^ 2)) *
          ∫ ζ, v ζ * ‖φ ζ‖ ∂unitCircleMeasure := hbase_le
    _ ≤ ‖alphaBetaNormConst α β‖ *
          ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) / (1 - ‖z‖ ^ 2)) *
          ((eLpNorm φ p unitCircleMeasure).toReal *
            (Real.exp (π / 2 * |α.im - β.im|) * G ^ (1 / q.toReal) *
              (1 - ‖z‖ ^ 2) ^ ((1 - q.toReal) / q.toReal))) :=
        mul_le_mul_of_nonneg_left hint_le hfac_nn
    _ = ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) * G ^ (1 / q.toReal) *
          ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) *
            ((1 - ‖z‖ ^ 2) ^ ((1 - q.toReal) / q.toReal) / (1 - ‖z‖ ^ 2))) *
          (eLpNorm φ p unitCircleMeasure).toReal := by ring
    _ = ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) *
          (Real.Gamma (q.toReal * (α.re + β.re + 2) - 1) /
            Real.Gamma (q.toReal * (α.re + β.re + 2) / 2) ^ 2) ^ (1 / q.toReal) *
          ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) /
            (1 - ‖z‖ ^ 2) ^ (1 + if p = ⊤ then (0 : ℝ) else 1 / p.toReal)) *
          (eLpNorm φ p unitCircleMeasure).toReal := by
        rw [hcomb]; dsimp only [G]; ring

/-- **Theorem `\ref{Dfzp}` (`p = 1`, explicit constant, `main.tex:502-515`)**: for
`\Re\alpha + \Re\beta > -1`, `\varphi \in L^1(\mathbb{T})`, and `z \in \mathbb{D}`,
`\|DP_{\alpha,\beta}[\varphi](z)\| \le |c_{\alpha,\beta}|
e^{\frac{\pi}{2}|\Im\alpha - \Im\beta|} 2^{\Re\alpha + \Re\beta + 2}
\frac{|\alpha+1|+|\beta+1|+|\alpha z|+|\beta z|}{(1-|z|^2)^2} \|\varphi\|_{L^1(\mathbb{T})}`. -/
theorem theorem_Dfzp_one {α β : ℂ} (hre : -1 < α.re + β.re) {φ : ℂ → ℂ}
    (hφ : MemLp φ 1 unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) z‖ ≤
      ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) * 2 ^ (α.re + β.re + 2) *
        ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) / (1 - ‖z‖ ^ 2) ^ 2) *
        (eLpNorm φ 1 unitCircleMeasure).toReal := by
  have h1r : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hφ_int : Integrable φ unitCircleMeasure := memLp_one_iff_integrable.mp hφ
  set K : ℝ := Real.exp (π / 2 * |α.im - β.im|) * (2 ^ (α.re + β.re + 2) / (1 - ‖z‖ ^ 2))
  have hint_lhs : Integrable (fun ζ ↦ ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖)
      unitCircleMeasure := integrable_norm_alphaBetaKernel_mul_norm α β hφ_int hz
  have hpt : ∀ᵐ ζ ∂unitCircleMeasure,
      ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖ ≤ K * ‖φ ζ‖ := by
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    exact mul_le_mul_of_nonneg_right (norm_alphaBetaKernel_le_two_rpow_div hre hz hζ)
      (norm_nonneg _)
  have hint_le : ∫ ζ, ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖ ∂unitCircleMeasure ≤
      K * (eLpNorm φ 1 unitCircleMeasure).toReal := by
    rw [← integral_norm_eq_toReal_eLpNorm_one hφ, ← integral_const_mul]
    exact integral_mono_ae hint_lhs (hφ_int.norm.const_mul K) hpt
  have hfac_nn : 0 ≤ ‖alphaBetaNormConst α β‖ *
      ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) / (1 - ‖z‖ ^ 2)) :=
    mul_nonneg (norm_nonneg _) (div_nonneg (by positivity) h1r.le)
  calc ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) z‖
      ≤ ‖alphaBetaNormConst α β‖ *
          ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) / (1 - ‖z‖ ^ 2)) *
          ∫ ζ, ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖ ∂unitCircleMeasure :=
        norm_fderiv_alphaBetaPoissonIntegral_le_integral α β hφ_int hz
    _ ≤ ‖alphaBetaNormConst α β‖ *
          ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) / (1 - ‖z‖ ^ 2)) *
          (K * (eLpNorm φ 1 unitCircleMeasure).toReal) :=
        mul_le_mul_of_nonneg_left hint_le hfac_nn
    _ = ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) * 2 ^ (α.re + β.re + 2) *
          ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) / (1 - ‖z‖ ^ 2) ^ 2) *
          (eLpNorm φ 1 unitCircleMeasure).toReal := by
        dsimp only [K]; field_simp [h1r.ne']

/-- **Theorem `\ref{Dfzp}` (`p = 1`, uniform numerator form, `main.tex:511-514`)**: bounding
`|\alpha z| \le |\alpha|` and `|\beta z| \le |\beta|` for `z \in \mathbb{D}`. -/
theorem theorem_Dfzp_one_uniform {α β : ℂ} (hre : -1 < α.re + β.re) {φ : ℂ → ℂ}
    (hφ : MemLp φ 1 unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) z‖ ≤
      ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) * 2 ^ (α.re + β.re + 2) *
        (‖α + 1‖ + ‖β + 1‖ + ‖α‖ + ‖β‖) *
        ((eLpNorm φ 1 unitCircleMeasure).toReal / (1 - ‖z‖ ^ 2) ^ 2) := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1r : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hαz : ‖α * z‖ ≤ ‖α‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hz1.le
  have hβz : ‖β * z‖ ≤ ‖β‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hz1.le
  have hnum : ‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖ ≤ ‖α + 1‖ + ‖β + 1‖ + ‖α‖ + ‖β‖ := by
    linarith
  have hbase := theorem_Dfzp_one hre hφ hz
  refine hbase.trans ?_
  have hconst_nn : 0 ≤ ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) *
      2 ^ (α.re + β.re + 2) := by positivity
  calc ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) * 2 ^ (α.re + β.re + 2) *
        ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) / (1 - ‖z‖ ^ 2) ^ 2) *
        (eLpNorm φ 1 unitCircleMeasure).toReal
      ≤ ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) * 2 ^ (α.re + β.re + 2) *
          ((‖α + 1‖ + ‖β + 1‖ + ‖α‖ + ‖β‖) / (1 - ‖z‖ ^ 2) ^ 2) *
          (eLpNorm φ 1 unitCircleMeasure).toReal :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (sq_nonneg _)) hconst_nn)
          ENNReal.toReal_nonneg
    _ = ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) * 2 ^ (α.re + β.re + 2) *
          (‖α + 1‖ + ‖β + 1‖ + ‖α‖ + ‖β‖) *
          ((eLpNorm φ 1 unitCircleMeasure).toReal / (1 - ‖z‖ ^ 2) ^ 2) := by ring

/-- **Theorem `\ref{Dfzp}` (unified statement for all `1 \le p \le \infty`, `main.tex:474-479`)**:
for `\Re\alpha + \Re\beta > -1` and `1 \le p \le \infty`, there exists a nonnegative constant `C`
depending only on `\alpha, \beta, p` such that for all `\varphi \in L^p(\mathbb{T})` and
`z \in \mathbb{D}`,
`\|DP_{\alpha,\beta}[\varphi](z)\| \le C
\frac{|\alpha+1|+|\beta+1|+|\alpha z|+|\beta z|}{(1-|z|^2)^{1 + 1/p}}
\|\varphi\|_{L^p(\mathbb{T})}`. -/
theorem theorem_Dfzp {α β : ℂ} (hre : -1 < α.re + β.re) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {φ : ℂ → ℂ}, MemLp φ p unitCircleMeasure → ∀ {z : ℂ}, z ∈ openUnitDisk →
        ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) z‖ ≤
          C * ((‖α + 1‖ + ‖β + 1‖ + ‖α * z‖ + ‖β * z‖) /
            (1 - ‖z‖ ^ 2) ^ (1 + if p = ⊤ then (0 : ℝ) else 1 / p.toReal)) *
            (eLpNorm φ p unitCircleMeasure).toReal := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · refine ⟨‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) *
        2 ^ (α.re + β.re + 2), by positivity, fun {_} hφ {_} hz ↦ ?_⟩
    have h1 := theorem_Dfzp_one hre hφ hz
    have hexp : (1 : ℝ) + (if (1 : ℝ≥0∞) = ⊤ then (0 : ℝ) else 1 / (1 : ℝ≥0∞).toReal) = 2 := by
      simp; norm_num
    rw [hexp, Real.rpow_two]
    exact h1
  · set q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
    have hpq : p.HolderConjugate q := by
      rw [ENNReal.holderConjugate_iff]
      have hp_inv_le : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp1.le
      dsimp only [q]
      rw [inv_inv, add_tsub_cancel_of_le hp_inv_le]
    have hq_top : q ≠ ⊤ := (hpq.symm.lt_top_iff_one_lt.mpr hp1).ne
    have hq1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hpq.symm.one_le
    refine ⟨‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) *
        (Real.Gamma (q.toReal * (α.re + β.re + 2) - 1) /
          Real.Gamma (q.toReal * (α.re + β.re + 2) / 2) ^ 2) ^ (1 / q.toReal), ?_,
        fun {_} hφ {_} hz ↦ theorem_Dfzp_of_one_lt hre hp1 hpq hφ hz⟩
    have hG_nn : 0 ≤ Real.Gamma (q.toReal * (α.re + β.re + 2) - 1) /
        Real.Gamma (q.toReal * (α.re + β.re + 2) / 2) ^ 2 :=
      div_nonneg (Real.Gamma_pos_of_pos (by nlinarith)).le (sq_nonneg _)
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (Real.rpow_nonneg hG_nn _)

end TheoremDfzp

/-! ### `\alpha`-Harmonic Estimates `\eqref{Df0alpha}` and Legendre Duplication -/

section AlphaHarmonicAndComparisons

/-- **Equation `\eqref{Df0alpha}` (`main.tex:528-532`)**: for real `\alpha > -1`,
`\varphi \in L^\infty(\mathbb{T})`, and `z \in \mathbb{D}`,
`\|DP_{0,\alpha}[\varphi](z)\| \le (|\alpha| + \alpha + 2)
\frac{\Gamma(\alpha + 1)}{\Gamma^2(\alpha/2 + 1)} \frac{\|\varphi\|_\infty}{1 - |z|^2}`. -/
theorem theorem_Df0alpha {α : ℝ} (hα : -1 < α) {φ : ℂ → ℂ}
    (hφ : MemLp φ ⊤ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral 0 (α : ℂ) φ) z‖ ≤
      (|α| + α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) *
        ((eLpNorm φ ⊤ unitCircleMeasure).toReal / (1 - ‖z‖ ^ 2)) := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1r : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hre : -1 < (0 : ℂ).re + (α : ℂ).re := by simpa using hα
  have hbase := theorem_Dfzp_of_one_lt hre (p := ⊤) (q := 1) (by simp) inferInstance hφ hz
  rw [alphaBetaNormConst_zero_real hα, norm_one, one_mul] at hbase
  simp only [zero_im, ofReal_im, sub_self, abs_zero, mul_zero, Real.exp_zero, one_mul,
    ENNReal.toReal_one, one_mul, div_one, Real.rpow_one, ↓reduceIte, add_zero, zero_re, ofReal_re,
    zero_add, zero_mul, norm_zero, norm_one] at hbase
  have harg1 : α + 2 - 1 = α + 1 := by ring
  have harg2 : (α + 2) / 2 = α / 2 + 1 := by ring
  rw [harg1, harg2] at hbase
  have hα1_norm : ‖(α : ℂ) + 1‖ = α + 1 := by
    rw [show (α : ℂ) + 1 = ((α + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hαz_norm : ‖(α : ℂ) * z‖ ≤ |α| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg α) hz1.le
  have hnum : 1 + ‖(α : ℂ) + 1‖ + ‖(α : ℂ) * z‖ ≤ |α| + α + 2 := by
    rw [hα1_norm]; linarith
  have hG_nn : 0 ≤ Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2 :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (sq_nonneg _)
  refine hbase.trans ?_
  calc Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2 *
        ((1 + ‖(α : ℂ) + 1‖ + ‖(α : ℂ) * z‖) / (1 - ‖z‖ ^ 2)) *
        (eLpNorm φ ⊤ unitCircleMeasure).toReal
      ≤ Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2 *
          ((|α| + α + 2) / (1 - ‖z‖ ^ 2)) *
          (eLpNorm φ ⊤ unitCircleMeasure).toReal :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum h1r.le) hG_nn)
          ENNReal.toReal_nonneg
    _ = (|α| + α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) *
          ((eLpNorm φ ⊤ unitCircleMeasure).toReal / (1 - ‖z‖ ^ 2)) := by ring

/-- **Sharpness comparison with `Theorem \ref{Teorem LI}` (`main.tex:536`)**: for every real
`\alpha > -1`, the constant in `\eqref{Df0alpha}` is strictly smaller than
`2(\alpha + 2)\Gamma(\alpha + 1)/\Gamma^2(\alpha/2 + 1)`. -/
theorem df0alpha_const_lt_theoremLI {α : ℝ} (hα : -1 < α) :
    (|α| + α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) <
      2 * (α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) := by
  have hG_pos : 0 < Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2 :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)))
  have hlt : |α| + α + 2 < 2 * (α + 2) := by
    rcases le_or_gt 0 α with h0 | h0
    · rw [abs_of_nonneg h0]; linarith
    · rw [abs_of_neg h0]; linarith
  exact mul_lt_mul_of_pos_right hlt hG_pos

/-- **Asymptotic order-of-growth comparison (`main.tex:538`)**: for `-1 < \alpha < 0` (and in
fact any `\alpha < 0`), the ratio of the `\eqref{Df0alpha}` radial bound
`(|\alpha| + \alpha + 2) (\Gamma(\alpha + 1) / \Gamma^2(\alpha/2 + 1)) (1 - r^2)^{-1}` to the
`Lemma \ref{dva rada}` bound `2^{1 - \alpha} (1 - r^2)^{\alpha - 1}` vanishes as `r \to 1^-`. -/
theorem df0alpha_growth_littleo_dva_rada {α : ℝ} (hα0 : α < 0) :
    Tendsto
      (fun r : ℝ ↦
        ((|α| + α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) / (1 - r ^ 2)) /
          ((2 : ℝ) ^ (1 - α) * (1 - r ^ 2) ^ (α - 1)))
      (𝓝[<] 1) (𝓝 0) := by
  set K : ℝ :=
    (|α| + α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) / (2 : ℝ) ^ (1 - α)
  have hrad : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ 1 - r ^ 2) := by fun_prop
    simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun x : ℝ ↦ K * x ^ (-α)) (𝓝 0) (𝓝 (K * 0)) := by
    have hp : Tendsto (fun x : ℝ ↦ x ^ (-α)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (-α))) :=
      (Real.continuous_rpow_const (by linarith)).continuousAt.tendsto
    rw [Real.zero_rpow (by linarith)] at hp
    exact tendsto_const_nhds.mul hp
  rw [mul_zero] at hpow
  refine (hpow.comp hrad).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hrpow : (1 - r ^ 2) ^ (α - 1) = (1 - r ^ 2) ^ α / (1 - r ^ 2) := by
    rw [Real.rpow_sub hpos, Real.rpow_one]
  dsimp only [Function.comp_def]
  rw [hrpow, Real.rpow_neg hpos.le]
  dsimp only [K]
  have hne : (1 - r ^ 2) ≠ 0 := hpos.ne'
  have hpow_ne : (1 - r ^ 2) ^ α ≠ 0 := (Real.rpow_pos_of_pos hpos α).ne'
  field_simp [hne, hpow_ne]

/-- **Legendre duplication identity (`main.tex:540-544`)**: for real `\alpha > 0`,
`(|\alpha| + \alpha + 2) \frac{\Gamma(\alpha + 1)}{\Gamma^2(\alpha/2 + 1)} =
(\alpha + 1) 2^{\alpha + 1} \pi^{-1/2} \frac{\Gamma(\alpha/2 + 1/2)}{\Gamma(\alpha/2 + 1)}`. -/
theorem df0alpha_const_eq_legendre {α : ℝ} (hα : 0 < α) :
    (|α| + α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) =
      (α + 1) * (2 : ℝ) ^ (α + 1) * π ^ (-(1 / 2 : ℝ)) *
        Real.Gamma (α / 2 + 1 / 2) / Real.Gamma (α / 2 + 1) := by
  have hdup := Real.Gamma_mul_Gamma_add_half (α / 2 + 1 / 2)
  have h1 : α / 2 + 1 / 2 + 1 / 2 = α / 2 + 1 := by ring
  have h2 : 2 * (α / 2 + 1 / 2) = α + 1 := by ring
  have h3 : 1 - (α + 1) = -α := by ring
  rw [h1, h2, h3] at hdup
  have hΓ_ne : Real.Gamma (α / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsq_pi_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hΓ_eq : Real.Gamma (α + 1) =
      Real.Gamma (α / 2 + 1 / 2) * Real.Gamma (α / 2 + 1) *
        ((2 : ℝ) ^ α * (Real.sqrt π)⁻¹) := by
    have hmul := congr_arg (fun x ↦ x * ((2 : ℝ) ^ α * (Real.sqrt π)⁻¹)) hdup
    have h2cancel : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ α = 1 := by
      rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    calc Real.Gamma (α + 1)
        = Real.Gamma (α + 1) * ((2 : ℝ) ^ (-α) * (2 : ℝ) ^ α) *
            (Real.sqrt π * (Real.sqrt π)⁻¹) := by
          rw [h2cancel, mul_inv_cancel₀ hsq_pi_ne, mul_one, mul_one]
      _ = Real.Gamma (α + 1) * (2 : ℝ) ^ (-α) * Real.sqrt π *
            ((2 : ℝ) ^ α * (Real.sqrt π)⁻¹) := by ring
      _ = Real.Gamma (α / 2 + 1 / 2) * Real.Gamma (α / 2 + 1) *
            ((2 : ℝ) ^ α * (Real.sqrt π)⁻¹) := hmul.symm
  have hpi_pow : π ^ (-(1 / 2 : ℝ)) = (Real.sqrt π)⁻¹ := by
    rw [Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have h2pow : (2 : ℝ) ^ (α + 1) = 2 * (2 : ℝ) ^ α := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  rw [abs_of_pos hα, hΓ_eq, hpi_pow, h2pow]
  field_simp [hΓ_ne, hsq_pi_ne]
  ring

/-- **Beta-function form of `\eqref{Dfzalphainfty}` constant (`main.tex:544-545`)**: for real
`\alpha > 0`,
`(|\alpha| + \alpha + 2) \frac{\Gamma(\alpha + 1)}{\Gamma^2(\alpha/2 + 1)} =
(\alpha + 1) 2^{\alpha + 1} \frac{B(\alpha/2 + 1/2, 1/2)}{\pi}`. -/
theorem df0alpha_const_eq_beta {α : ℝ} (hα : 0 < α) :
    (|α| + α + 2) * (Real.Gamma (α + 1) / Real.Gamma (α / 2 + 1) ^ 2) =
      (α + 1) * (2 : ℝ) ^ (α + 1) *
        (Real.Gamma (α / 2 + 1 / 2) * Real.Gamma (1 / 2) / Real.Gamma (α / 2 + 1)) / π := by
  rw [df0alpha_const_eq_legendre hα, Real.Gamma_one_half_eq,
    Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have hΓ_ne : Real.Gamma (α / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsq_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hΓ_ne, hsq_ne, Real.pi_ne_zero]
  exact (Real.sq_sqrt Real.pi_pos.le).symm

/-- **Equation `\eqref{Dfzalphainfty}` (Gamma form, `main.tex:543-544`)**: for real `\alpha > 0`,
`\varphi \in L^\infty(\mathbb{T})`, and `z \in \mathbb{D}`,
`\|DP_{0,\alpha}[\varphi](z)\| \le
\frac{(\alpha + 1) 2^{\alpha + 1} \pi^{-1/2} \Gamma(\alpha/2 + 1/2)}{\Gamma(\alpha/2 + 1)}
\frac{\|\varphi\|_\infty}{1 - |z|^2}`. -/
theorem theorem_Dfzalphainfty {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : MemLp φ ⊤ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral 0 (α : ℂ) φ) z‖ ≤
      ((α + 1) * (2 : ℝ) ^ (α + 1) * π ^ (-(1 / 2 : ℝ)) *
        Real.Gamma (α / 2 + 1 / 2) / Real.Gamma (α / 2 + 1)) *
        ((eLpNorm φ ⊤ unitCircleMeasure).toReal / (1 - ‖z‖ ^ 2)) := by
  rw [← df0alpha_const_eq_legendre hα]
  exact theorem_Df0alpha (by linarith) hφ hz

/-- **Equation `\eqref{Dfzalphainfty}` (Beta form, `main.tex:545-546`)**: for real `\alpha > 0`,
`\varphi \in L^\infty(\mathbb{T})`, and `z \in \mathbb{D}`,
`\|DP_{0,\alpha}[\varphi](z)\| \le
\frac{(\alpha + 1) 2^{\alpha + 1} B(\alpha/2 + 1/2, 1/2)}{\pi}
\frac{\|\varphi\|_\infty}{1 - |z|^2}`. -/
theorem theorem_Dfzalphainfty_beta {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : MemLp φ ⊤ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral 0 (α : ℂ) φ) z‖ ≤
      ((α + 1) * (2 : ℝ) ^ (α + 1) *
        (Real.Gamma (α / 2 + 1 / 2) * Real.Gamma (1 / 2) / Real.Gamma (α / 2 + 1)) / π) *
        ((eLpNorm φ ⊤ unitCircleMeasure).toReal / (1 - ‖z‖ ^ 2)) := by
  rw [← df0alpha_const_eq_beta hα]
  exact theorem_Df0alpha (by linarith) hφ hz

/-- Value at `\alpha = 0` of `g(\alpha) = B(\alpha/2 + 1/2, 1/2)/\pi` (`main.tex:549`). -/
theorem beta_div_pi_zero :
    (Real.Gamma ((0 : ℝ) / 2 + 1 / 2) * Real.Gamma (1 / 2) /
      Real.Gamma ((0 : ℝ) / 2 + 1)) / π = 1 := by
  simp only [zero_div, zero_add, Real.Gamma_one, div_one, Real.Gamma_one_half_eq,
    Real.mul_self_sqrt Real.pi_pos.le]
  exact div_self Real.pi_ne_zero

private lemma beta_gamma_eq_intervalIntegral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) =
      ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  have h1 := TauCeti.integral_rpow_mul_one_sub_rpow ha hb
  have h2 := ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb
  have h3 := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ)
    (by simpa using ha) (by simpa using hb)
  rw [h1, h2, h3]
  have hof : (Complex.Gamma (a : ℂ) * Complex.Gamma (b : ℂ) / Complex.Gamma ((a : ℂ) + (b : ℂ))) =
      (((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : ℂ)) := by
    rw [show (a : ℂ) + (b : ℂ) = ((a + b : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast; rfl
  rw [hof, Complex.ofReal_re]

/-- **Strict monotonicity of `g(\alpha) = B(\alpha/2 + 1/2, 1/2)/\pi` (`main.tex:549`)**:
`g` is strictly decreasing on `[0, \infty)`. -/
theorem strictAntiOn_beta_div_pi :
    StrictAntiOn
      (fun α : ℝ ↦
        (Real.Gamma (α / 2 + 1 / 2) * Real.Gamma (1 / 2) / Real.Gamma (α / 2 + 1)) / π)
      (Set.Ici (0 : ℝ)) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have ha₁ : 0 < α₁ / 2 + 1 / 2 := by linarith [Set.mem_Ici.mp hα₁]
  have ha₂ : 0 < α₂ / 2 + 1 / 2 := by linarith [Set.mem_Ici.mp hα₂]
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum₁ : (α₁ / 2 + 1 / 2) + 1 / 2 = α₁ / 2 + 1 := by ring
  have hsum₂ : (α₂ / 2 + 1 / 2) + 1 / 2 = α₂ / 2 + 1 := by ring
  refine div_lt_div_of_pos_right ?_ Real.pi_pos
  rw [← hsum₁, ← hsum₂, beta_gamma_eq_intervalIntegral ha₁ hb,
    beta_gamma_eq_intervalIntegral ha₂ hb]
  have hi₁ : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α₁ / 2 + 1 / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha₁ hb
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hi₂ : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α₂ / 2 + 1 / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha₂ hb
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hpt_lt : ∀ t ∈ Ioo (0 : ℝ) 1,
      t ^ (α₂ / 2 + 1 / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) <
        t ^ (α₁ / 2 + 1 / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) := by
    intro t ht
    have hpow : t ^ (α₂ / 2 + 1 / 2 - 1) < t ^ (α₁ / 2 + 1 / 2 - 1) :=
      Real.rpow_lt_rpow_of_exponent_gt ht.1 ht.2 (by linarith)
    exact mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)
  refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
    zero_le_one hi₂ hi₁ ?_ ?_
  · change ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      t ^ (α₂ / 2 + 1 / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) ≤
        t ^ (α₁ / 2 + 1 / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t ht1 ht_ioc
    exact (hpt_lt t ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 ht1⟩).le
  · have hsub : Ioo (0 : ℝ) 1 ⊆
        {t : ℝ | t ^ (α₂ / 2 + 1 / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) <
          t ^ (α₁ / 2 + 1 / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)} ∩ Ioc (0 : ℝ) 1 :=
      fun t ht ↦ ⟨hpt_lt t ht, Ioo_subset_Ioc_self ht⟩
    rw [Measure.restrict_apply' measurableSet_Ioc]
    intro h0
    have hle0 : volume (Ioo (0 : ℝ) 1) ≤ 0 := h0 ▸ measure_mono hsub
    rw [Real.volume_Ioo] at hle0
    norm_num at hle0

/-- **Strict constant comparison with `Lemma \ref{dva rada}` (`main.tex:550-551`)**: for every
real `\alpha > 0`, the constant in `\eqref{Dfzalphainfty}` is strictly smaller than
`(\alpha + 1) 2^{\alpha + 1}`. -/
theorem dfzalphainfty_const_lt_dva_rada {α : ℝ} (hα : 0 < α) :
    π⁻¹ * (α + 1) * (2 : ℝ) ^ (α + 1) *
        (Real.Gamma (α / 2 + 1 / 2) * Real.Gamma (1 / 2) / Real.Gamma (α / 2 + 1)) <
      (α + 1) * (2 : ℝ) ^ (α + 1) := by
  have hlt := strictAntiOn_beta_div_pi (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hα.le) hα
  dsimp only at hlt
  rw [beta_div_pi_zero] at hlt
  have hpos : 0 < (α + 1) * (2 : ℝ) ^ (α + 1) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
  have hmul := mul_lt_mul_of_pos_left hlt hpos
  rw [mul_one] at hmul
  convert hmul using 1
  ring

end AlphaHarmonicAndComparisons

/-! ### `Lemma \ref{dva rada}` (`main.tex:151-159`) -/

section LemmaDvaRada

/-- **`Lemma \ref{dva rada}` for `-1 < \alpha < 0` (`main.tex:156`)**: for `-1 < \alpha < 0`,
`\varphi \in L^\infty(\mathbb{T})`, and `z \in \mathbb{D}`,
`\|DP_{0,\alpha}[\varphi](z)\| \le 2^{1 - \alpha} \|\varphi\|_\infty (1 - |z|^2)^{\alpha - 1}`. -/
theorem lemma_dva_rada_neg {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0) {φ : ℂ → ℂ}
    (hφ : MemLp φ ⊤ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral 0 (α : ℂ) φ) z‖ ≤
      (2 : ℝ) ^ (1 - α) * (eLpNorm φ ⊤ unitCircleMeasure).toReal *
        (1 - ‖z‖ ^ 2) ^ (α - 1) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1r : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hφ_int : Integrable φ unitCircleMeasure :=
    memLp_one_iff_integrable.mp (hφ.mono_exponent le_top)
  have hbase := norm_fderiv_alphaBetaPoissonIntegral_le_integral 0 (α : ℂ) hφ_int hz
  rw [alphaBetaNormConst_zero_real hα1, norm_one, one_mul] at hbase
  have hα1_norm : ‖(α : ℂ) + 1‖ = α + 1 := by
    rw [show (α : ℂ) + 1 = ((α + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hαz_norm : ‖(α : ℂ) * z‖ = -α * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hα0]
  have hnum : ‖(0 : ℂ) + 1‖ + ‖(α : ℂ) + 1‖ + ‖(0 : ℂ) * z‖ + ‖(α : ℂ) * z‖ ≤ 2 := by
    rw [zero_add, norm_one, hα1_norm, zero_mul, norm_zero, hαz_norm]
    nlinarith
  have hae_φ : ∀ᵐ ζ ∂unitCircleMeasure, ‖φ ζ‖ ≤ (eLpNorm φ ⊤ unitCircleMeasure).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := unitCircleMeasure)] with ζ hζ
    have htr := ENNReal.toReal_mono hφ.eLpNorm_lt_top.ne
      (hζ.trans (eLpNormEssSup_le_eLpNorm_top (f := φ) (μ := unitCircleMeasure)))
    rwa [toReal_eNorm] at htr
  have hint_uφ : Integrable (fun ζ ↦ ‖alphaBetaKernel 0 (α : ℂ) (z * star ζ)‖ * ‖φ ζ‖)
      unitCircleMeasure := integrable_norm_alphaBetaKernel_mul_norm 0 (α : ℂ) hφ_int hz
  have hker_pt : ∀ ζ ∈ unitCircleSet,
      ‖alphaBetaKernel 0 (α : ℂ) (z * star ζ)‖ ≤
        (2 : ℝ) ^ (-α) * (1 - ‖z‖ ^ 2) ^ α *
          ((1 - ‖z‖ ^ 2) ^ (1 : ℝ) / ‖1 - z * star ζ‖ ^ (2 * (1 : ℝ))) := by
    intro ζ hζ
    have hw := mul_star_mem_openUnitDisk hz hζ
    have hle := norm_alphaBetaKernel_le 0 (α : ℂ) hw
    simp only [zero_im, ofReal_im, sub_self, abs_zero, mul_zero, Real.exp_zero, one_mul,
      zero_re, ofReal_re, zero_add] at hle
    rw [norm_mul_star_eq z hζ] at hle
    have h1w_pos : 0 < ‖1 - z * star ζ‖ := by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
      have h1 : ‖z * star ζ‖ = 1 := by rw [← heq, norm_one]
      rw [norm_mul_star_eq z hζ] at h1
      linarith
    have h1w_le2 : ‖1 - z * star ζ‖ ≤ 2 := by
      have htri : ‖1 - z * star ζ‖ ≤ ‖(1 : ℂ)‖ + ‖z * star ζ‖ := norm_sub_le _ _
      rw [norm_one, norm_mul_star_eq z hζ] at htri
      linarith
    have hpow_le : ‖1 - z * star ζ‖ ^ (-α) ≤ (2 : ℝ) ^ (-α) :=
      Real.rpow_le_rpow h1w_pos.le h1w_le2 (by linarith)
    have hden_eq : ‖1 - z * star ζ‖ ^ (2 * (1 : ℝ)) =
        ‖1 - z * star ζ‖ ^ (α + 2) * ‖1 - z * star ζ‖ ^ (-α) := by
      rw [← Real.rpow_add h1w_pos]; congr 1; ring
    have hnum_eq : (1 - ‖z‖ ^ 2) ^ (α + 1) = (1 - ‖z‖ ^ 2) ^ α * (1 - ‖z‖ ^ 2) ^ (1 : ℝ) := by
      rw [← Real.rpow_add h1r]
    refine hle.trans ?_
    rw [hnum_eq, hden_eq]
    have hne1 : ‖1 - z * star ζ‖ ^ (α + 2) ≠ 0 := (Real.rpow_pos_of_pos h1w_pos _).ne'
    have hne2 : ‖1 - z * star ζ‖ ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos h1w_pos _).ne'
    have hrew : (1 - ‖z‖ ^ 2) ^ α * (1 - ‖z‖ ^ 2) ^ (1 : ℝ) / ‖1 - z * star ζ‖ ^ (α + 2) =
        ‖1 - z * star ζ‖ ^ (-α) * (1 - ‖z‖ ^ 2) ^ α *
          ((1 - ‖z‖ ^ 2) ^ (1 : ℝ) / (‖1 - z * star ζ‖ ^ (α + 2) * ‖1 - z * star ζ‖ ^ (-α))) := by
      field_simp [hne1, hne2]
    rw [hrew]
    gcongr
  have hint_ker : Integrable
      (fun ζ ↦ (1 - ‖z‖ ^ 2) ^ (1 : ℝ) / ‖1 - z * star ζ‖ ^ (2 * (1 : ℝ)))
      unitCircleMeasure := by
    rw [Complex.integrable_unitCircleMeasure_iff]
    have hlin : Continuous fun θ : ℝ ↦ 1 - z * star (unitCircleParam θ) :=
      continuous_const.sub
        (continuous_const.mul (continuous_star.comp Complex.continuous_unitCircleParam))
    have hcont : Continuous
        (fun θ : ℝ ↦ (1 - ‖z‖ ^ 2) ^ (1 : ℝ) /
          ‖1 - z * star (unitCircleParam θ)‖ ^ (2 * (1 : ℝ))) := by
      refine Continuous.div continuous_const
        (Continuous.rpow_const hlin.norm fun _ ↦ Or.inr (by norm_num)) fun θ ↦ ?_
      have hpos : 0 < ‖1 - z * star (unitCircleParam θ)‖ := by
        refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
        have h1 : ‖z * star (unitCircleParam θ)‖ = 1 := by rw [← heq, norm_one]
        rw [norm_mul, norm_star, Complex.norm_unitCircleParam, mul_one] at h1
        linarith
      exact (Real.rpow_pos_of_pos hpos _).ne'
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  set M : ℝ := (2 : ℝ) ^ (-α) * (1 - ‖z‖ ^ 2) ^ α * (eLpNorm φ ⊤ unitCircleMeasure).toReal
  have hM_nn : 0 ≤ M := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg h1r.le _))
    ENNReal.toReal_nonneg
  have hpt_prod : ∀ᵐ ζ ∂unitCircleMeasure,
      ‖alphaBetaKernel 0 (α : ℂ) (z * star ζ)‖ * ‖φ ζ‖ ≤
        M * ((1 - ‖z‖ ^ 2) ^ (1 : ℝ) / ‖1 - z * star ζ‖ ^ (2 * (1 : ℝ))) := by
    filter_upwards [ae_mem_unitCircleSet, hae_φ] with ζ hζ hφζ
    have hk := hker_pt ζ hζ
    calc ‖alphaBetaKernel 0 (α : ℂ) (z * star ζ)‖ * ‖φ ζ‖
        ≤ ((2 : ℝ) ^ (-α) * (1 - ‖z‖ ^ 2) ^ α *
            ((1 - ‖z‖ ^ 2) ^ (1 : ℝ) / ‖1 - z * star ζ‖ ^ (2 * (1 : ℝ)))) *
            (eLpNorm φ ⊤ unitCircleMeasure).toReal :=
          mul_le_mul hk hφζ (norm_nonneg _) (by positivity)
      _ = M * ((1 - ‖z‖ ^ 2) ^ (1 : ℝ) / ‖1 - z * star ζ‖ ^ (2 * (1 : ℝ))) := by
          dsimp only [M]; ring
  have hma := integral_unitCircleMeasure_inv_norm_one_sub_rpow (m := 1) (s := 1) (by norm_num) hz
  have hma1 : ∫ ζ, (1 - ‖z‖ ^ 2) ^ (1 : ℝ) / ‖1 - z * star ζ‖ ^ (2 * (1 : ℝ))
      ∂unitCircleMeasure ≤ 1 := by
    refine hma.trans_eq ?_
    norm_num [Real.Gamma_one]
  have hint_bound : ∫ ζ, ‖alphaBetaKernel 0 (α : ℂ) (z * star ζ)‖ * ‖φ ζ‖
      ∂unitCircleMeasure ≤ M := by
    calc ∫ ζ, ‖alphaBetaKernel 0 (α : ℂ) (z * star ζ)‖ * ‖φ ζ‖ ∂unitCircleMeasure
        ≤ ∫ ζ, M * ((1 - ‖z‖ ^ 2) ^ (1 : ℝ) / ‖1 - z * star ζ‖ ^ (2 * (1 : ℝ)))
            ∂unitCircleMeasure := integral_mono_ae hint_uφ (hint_ker.const_mul M) hpt_prod
      _ = M * ∫ ζ, (1 - ‖z‖ ^ 2) ^ (1 : ℝ) / ‖1 - z * star ζ‖ ^ (2 * (1 : ℝ))
            ∂unitCircleMeasure := integral_const_mul _ _
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hma1 hM_nn
      _ = M := mul_one _
  have hpow2 : (2 : ℝ) ^ (1 - α) = 2 * (2 : ℝ) ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
  have hpowr : (1 - ‖z‖ ^ 2) ^ (α - 1) = (1 - ‖z‖ ^ 2) ^ α / (1 - ‖z‖ ^ 2) := by
    rw [Real.rpow_sub h1r, Real.rpow_one]
  calc ‖fderiv ℝ (alphaBetaPoissonIntegral 0 (α : ℂ) φ) z‖
      ≤ ((‖(0 : ℂ) + 1‖ + ‖(α : ℂ) + 1‖ + ‖(0 : ℂ) * z‖ + ‖(α : ℂ) * z‖) / (1 - ‖z‖ ^ 2)) *
          ∫ ζ, ‖alphaBetaKernel 0 (α : ℂ) (z * star ζ)‖ * ‖φ ζ‖ ∂unitCircleMeasure := hbase
    _ ≤ (2 / (1 - ‖z‖ ^ 2)) * M :=
        mul_le_mul (div_le_div_of_nonneg_right hnum h1r.le) hint_bound
          (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (div_nonneg (by norm_num) h1r.le)
    _ = (2 : ℝ) ^ (1 - α) * (eLpNorm φ ⊤ unitCircleMeasure).toReal *
          (1 - ‖z‖ ^ 2) ^ (α - 1) := by
        dsimp only [M]; rw [hpow2, hpowr]; ring

/-- **`Lemma \ref{dva rada}` for `\alpha \ge 0` (`main.tex:157`)**: for `\alpha \ge 0`,
`\varphi \in L^\infty(\mathbb{T})`, and `z \in \mathbb{D}`,
`\|DP_{0,\alpha}[\varphi](z)\| \le (1 + \alpha) 2^{1 + \alpha} \|\varphi\|_\infty / (1 - |z|^2)`. -/
theorem lemma_dva_rada_nonneg {α : ℝ} (hα : 0 ≤ α) {φ : ℂ → ℂ}
    (hφ : MemLp φ ⊤ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral 0 (α : ℂ) φ) z‖ ≤
      (1 + α) * (2 : ℝ) ^ (1 + α) * (eLpNorm φ ⊤ unitCircleMeasure).toReal /
        (1 - ‖z‖ ^ 2) := by
  have h1r : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have h0 := theorem_Df0alpha (α := 0) (by norm_num) hφ hz
    refine h0.trans_eq ?_
    norm_num [Real.Gamma_one]
    ring
  · have hbase := theorem_Dfzalphainfty_beta hα_pos hφ hz
    have hlt := dfzalphainfty_const_lt_dva_rada hα_pos
    have hle_const : (α + 1) * (2 : ℝ) ^ (α + 1) *
        (Real.Gamma (α / 2 + 1 / 2) * Real.Gamma (1 / 2) / Real.Gamma (α / 2 + 1)) / π ≤
        (1 + α) * (2 : ℝ) ^ (1 + α) := by
      have hrew : (α + 1) * (2 : ℝ) ^ (α + 1) *
          (Real.Gamma (α / 2 + 1 / 2) * Real.Gamma (1 / 2) / Real.Gamma (α / 2 + 1)) / π =
          π⁻¹ * (α + 1) * (2 : ℝ) ^ (α + 1) *
            (Real.Gamma (α / 2 + 1 / 2) * Real.Gamma (1 / 2) / Real.Gamma (α / 2 + 1)) := by ring
      rw [hrew, add_comm 1 α]
      exact hlt.le
    refine hbase.trans ?_
    calc ((α + 1) * (2 : ℝ) ^ (α + 1) *
            (Real.Gamma (α / 2 + 1 / 2) * Real.Gamma (1 / 2) / Real.Gamma (α / 2 + 1)) / π) *
            ((eLpNorm φ ⊤ unitCircleMeasure).toReal / (1 - ‖z‖ ^ 2))
        ≤ ((1 + α) * (2 : ℝ) ^ (1 + α)) *
            ((eLpNorm φ ⊤ unitCircleMeasure).toReal / (1 - ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hle_const (div_nonneg ENNReal.toReal_nonneg h1r.le)
      _ = (1 + α) * (2 : ℝ) ^ (1 + α) * (eLpNorm φ ⊤ unitCircleMeasure).toReal /
            (1 - ‖z‖ ^ 2) := by ring

/-- **`Lemma \ref{dva rada}` (continuous boundary data, `main.tex:151-159`)**: for
`\varphi \in C(\mathbb{T})`, `\alpha > -1`, and `z \in \mathbb{D}`,
`\|DP_{0,\alpha}[\varphi](z)\| \le 2^{1 - \alpha} \|\varphi\|_\infty (1 - |z|^2)^{\alpha - 1}`
for `-1 < \alpha < 0`, and
`\|DP_{0,\alpha}[\varphi](z)\| \le (1 + \alpha) 2^{1 + \alpha} \|\varphi\|_\infty / (1 - |z|^2)`
for `\alpha \ge 0`. -/
theorem lemma_dva_rada {α : ℝ} (hα : -1 < α) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ unitCircleSet) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral 0 (α : ℂ) φ) z‖ ≤
      if α < 0 then
        (2 : ℝ) ^ (1 - α) * sSup ((fun ζ ↦ ‖φ ζ‖) '' unitCircleSet) *
          (1 - ‖z‖ ^ 2) ^ (α - 1)
      else
        (1 + α) * (2 : ℝ) ^ (1 + α) * sSup ((fun ζ ↦ ‖φ ζ‖) '' unitCircleSet) /
          (1 - ‖z‖ ^ 2) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have h1r : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hsp : unitCircleSet = Metric.sphere (0 : ℂ) 1 := by
    ext ζ; simp [mem_unitCircleSet_iff]
  have hcomp : IsCompact unitCircleSet := by rw [hsp]; exact isCompact_sphere (0 : ℂ) 1
  have hbdd : BddAbove ((fun ζ ↦ ‖φ ζ‖) '' unitCircleSet) := hcomp.bddAbove_image hφ.norm
  set M : ℝ := sSup ((fun ζ ↦ ‖φ ζ‖) '' unitCircleSet)
  have h1_mem : (1 : ℂ) ∈ unitCircleSet := by simp [mem_unitCircleSet_iff]
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (φ 1)) (le_csSup hbdd ⟨1, h1_mem, rfl⟩)
  have hmeas : AEStronglyMeasurable φ unitCircleMeasure := by
    rw [Complex.aestronglyMeasurable_unitCircleMeasure_iff]
    exact (hφ.comp_continuous Complex.continuous_unitCircleParam fun θ ↦
      mem_unitCircleSet_iff.mpr (Complex.norm_unitCircleParam θ)).aestronglyMeasurable
  have hae_bd : ∀ᵐ ζ ∂unitCircleMeasure, ‖φ ζ‖ ≤ M :=
    ae_mem_unitCircleSet.mono fun ζ hζ ↦ le_csSup hbdd ⟨ζ, hζ, rfl⟩
  have hmem : MemLp φ ⊤ unitCircleMeasure := MemLp.of_bound hmeas M hae_bd
  have heLp_le : (eLpNorm φ ⊤ unitCircleMeasure).toReal ≤ M := by
    have hle := eLpNorm_le_of_ae_bound (p := ⊤) hmeas hae_bd
    simp only [measure_univ, ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at hle
    simpa [ENNReal.toReal_ofReal hM_nn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  split_ifs with hneg
  · refine (lemma_dva_rada_neg hα hneg hmem hz).trans ?_
    gcongr
  · push Not at hneg
    refine (lemma_dva_rada_nonneg hneg hmem hz).trans ?_
    have hc_nn : 0 ≤ (1 + α) * (2 : ℝ) ^ (1 + α) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left heLp_le hc_nn) h1r.le

end LemmaDvaRada

end Papers.arxiv_2312_06894
