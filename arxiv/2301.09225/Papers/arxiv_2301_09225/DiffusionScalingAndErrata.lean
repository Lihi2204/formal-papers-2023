module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Daniele Rinaldo,
   "Skew-Normal Diffusions", arXiv:2301.09225 (v4), https://arxiv.org/abs/2301.09225. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.DoobTransform
public import PaperLib.Probability.Distributions.ExtendedSkewNormal
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2301_09225.ConstantAndExtendedSkew
public import Papers.arxiv_2301_09225.NoiseAndOrnsteinUhlenbeck
public import Papers.arxiv_2301_09225.TimeVaryingSkew
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.SkewNormal.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# General Doob Intertwining, Constant-Diffusion Scaling, Half-Space Marginals, and v4 Notes

Formalizes $\sigma > 0$ diffusion scaling, general 1D $(f, \sigma)$ Doob $h$-transform
intertwining (Sec. 2, Eqs. (3)–(7)), Proposition 2 & Corollary 2
(Sec. 3.1, Eqs. (24)–(26), Eq. (14)), and v4
discrepancy counterexamples plus repaired identities (Secs. 1–4) of Hongler & Rinaldo,
*Skew-Normal Diffusions* (`arXiv:2301.09225 (v4)`, 2025-11-19), under standard Lean axioms.

## Main declarations

- **Constant-diffusion scaling**: `kolmogorovForwardConstOp`, `scaledExtendedClassPDF`,
  `scaledExtendedClassDrift`, `scaledExtendedClassProcess`,
  `kolmogorovForwardConstOp_scaledExtendedClassPDF_eq_zero`,
  `existsUnique_solvesTimeInhomogAdditiveSDE_scaledExtendedClass`,
  `stronglyAdapted_scaledExtendedClassProcess`.
- **General $(f, \sigma)$ Doob intertwining (Sec. 2)**: `kolmogorovForwardOp`,
  `kolmogorovForwardOp_const_diffusivity`, `kolmogorovForwardOp_mul_eq_zero`,
  `kolmogorovForwardOp_div_const_mul_eq_zero`, `kolmogorovForwardOp_sq_div_const_mul_eq_zero`.
- **Prop. 2 & Cor. 2 (Sec. 3.1)**: `halfSkewZ`, `halfSkewMarginalPDF`, `halfSkewMarginalDrift`,
  `halfSkewMarginalPDF_neg_add_pos`, `halfSkewMarginalPDF_kfe_iff`,
  `halfSkewMarginalPDF_kfe_of_rhoprop`, `halfSkewMarginal_timeVar_cor2`.
- **v4 counterexamples & repairs (Secs. 1–4)**: `literalEsknPDF`, `literalTpdSkewPDF`,
  `literalMatchoPDF_ne_timeVarTPD`, `timeVarTPD_non_translation_invariant`, `literalBingauPDF`,
  `literalBinPDF`, `dynamicCorrelatedBM_moments`, `ndef_squared_corr_ne`, `literalTruncaIoi`,
  `literalTruncaIic`, `literalFormality_ne_lhs`, `literalFormalTrunca_counterexamples`,
  `ouNoiseLiteralMargo1PDF`, `ouNoiseRepairedMargo1PDF_eq_ouNoiseMarginalPDF`,
  `literalSuperpo_ne_gaussianPDFReal`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2301_09225

/-! ### General constant-diffusion $\sigma > 0$ scaling -/

section ConstantDiffusionScaling

/-- Fokker–Planck operator for constant diffusion $\sigma$ and drift $\mu(t, x)$. -/
@[expose] def kolmogorovForwardConstOp (σ : ℝ) (μ q : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ q s x) t + deriv (fun y ↦ μ t y * q t y) x -
    (σ ^ 2 / 2) * deriv (deriv (q t)) x

/-- Definitional formula for `kolmogorovForwardConstOp`. -/
theorem kolmogorovForwardConstOp_apply (σ : ℝ) (μ q : ℝ → ℝ → ℝ) (t x : ℝ) :
    kolmogorovForwardConstOp σ μ q t x =
      deriv (fun s ↦ q s x) t + deriv (fun y ↦ μ t y * q t y) x -
        (σ ^ 2 / 2) * deriv (deriv (q t)) x := rfl

/-- Unit-diffusion specialization: `kolmogorovForwardConstOp 1 = kolmogorovForwardUnitOp`. -/
theorem kolmogorovForwardConstOp_one (μ q : ℝ → ℝ → ℝ) (t x : ℝ) :
    kolmogorovForwardConstOp 1 μ q t x = kolmogorovForwardUnitOp μ q t x := by
  rw [kolmogorovForwardConstOp_apply, kolmogorovForwardUnitOp_apply, one_pow]

/-- Exact spatial scaling identity for `kolmogorovForwardConstOp` under $Y_t \mapsto \sigma Y_t$. -/
theorem kolmogorovForwardConstOp_scale {σ : ℝ} (hσ : σ ≠ 0) (μ q : ℝ → ℝ → ℝ) (t x : ℝ) :
    kolmogorovForwardConstOp σ (fun s y ↦ σ * μ s (y / σ)) (fun s y ↦ σ⁻¹ * q s (y / σ)) t x =
      σ⁻¹ * kolmogorovForwardUnitOp μ q t (x / σ) := by
  rw [kolmogorovForwardConstOp_apply, kolmogorovForwardUnitOp_apply]
  have htime : deriv (fun s ↦ σ⁻¹ * q s (x / σ)) t = σ⁻¹ * deriv (fun s ↦ q s (x / σ)) t :=
    deriv_const_mul_field σ⁻¹
  have hflux_fun : (fun y ↦ (σ * μ t (y / σ)) * (σ⁻¹ * q t (y / σ))) =
      fun y ↦ (fun z ↦ μ t z * q t z) (σ⁻¹ * y) :=
    funext fun y ↦ by rw [div_eq_inv_mul]; field_simp [hσ]
  have hflux : deriv (fun y ↦ (σ * μ t (y / σ)) * (σ⁻¹ * q t (y / σ))) x =
      σ⁻¹ * deriv (fun z ↦ μ t z * q t z) (x / σ) := by
    rw [hflux_fun, deriv_comp_mul_left (f := fun z ↦ μ t z * q t z) σ⁻¹ x, div_eq_inv_mul,
      smul_eq_mul]
  have hq1 : deriv (fun y ↦ σ⁻¹ * q t (y / σ)) = fun y ↦ (σ⁻¹ * σ⁻¹) * deriv (q t) (σ⁻¹ * y) :=
    funext fun y ↦ by
      rw [show (fun z ↦ σ⁻¹ * q t (z / σ)) = fun z ↦ σ⁻¹ * q t (σ⁻¹ * z) from
          funext fun z ↦ by rw [div_eq_inv_mul],
        deriv_const_mul_field σ⁻¹, deriv_comp_mul_left (f := q t) σ⁻¹ y, smul_eq_mul]; ring
  have hq2 : deriv (deriv (fun y ↦ σ⁻¹ * q t (y / σ))) x =
      (σ⁻¹ * σ⁻¹ * σ⁻¹) * deriv (deriv (q t)) (x / σ) := by
    rw [hq1, deriv_const_mul_field (σ⁻¹ * σ⁻¹),
      deriv_comp_mul_left (f := deriv (q t)) σ⁻¹ x, div_eq_inv_mul, smul_eq_mul]; ring
  rw [htime, hflux, hq2]; field_simp [hσ]

/-- Scaled extended-class skew-normal density $q_\sigma(t, x) = \sigma^{-1} Q_{\mathrm{ext}}(t,
x / \sigma)$. -/
@[expose] def scaledExtendedClassPDF (sgn σ : ℝ) (α : ℝ → ℝ) (t x : ℝ) : ℝ :=
  σ⁻¹ * extendedClassPDF sgn α t (x / σ)

/-- Definitional formula for `scaledExtendedClassPDF`. -/
theorem scaledExtendedClassPDF_def (sgn σ : ℝ) (α : ℝ → ℝ) (t x : ℝ) :
    scaledExtendedClassPDF sgn σ α t x = σ⁻¹ * extendedClassPDF sgn α t (x / σ) := rfl

/-- Scaled extended-class drift $\mu_\sigma(t, x) = \sigma\,\mu_{\mathrm{ext}}(t, x / \sigma)$. -/
@[expose] def scaledExtendedClassDrift (sgn σ : ℝ) (ψ α : ℝ → ℝ) (t x : ℝ) : ℝ :=
  σ * extendedClassDrift sgn ψ α t (x / σ)

/-- Definitional formula for `scaledExtendedClassDrift`. -/
theorem scaledExtendedClassDrift_def (sgn σ : ℝ) (ψ α : ℝ → ℝ) (t x : ℝ) :
    scaledExtendedClassDrift sgn σ ψ α t x = σ * extendedClassDrift sgn ψ α t (x / σ) := rfl

/-- Exact log-derivative identity for the $\sigma$-diffusion drift: prefactor $\sigma^2 \psi_t$. -/
theorem scaledExtendedClassDrift_eq_sq_mul_deriv_log {σ : ℝ} (hσ : σ ≠ 0) (sgn : ℝ)
    (ψ α : ℝ → ℝ) (t x : ℝ) :
    scaledExtendedClassDrift sgn σ ψ α t x =
      σ ^ 2 * ψ t * deriv (fun y ↦ Real.log (gaussianTailIntegral (sgn * α t * y / σ))) x := by
  have hd : HasDerivAt (fun y ↦ Real.log (gaussianTailIntegral (sgn * α t * y / σ)))
      ((sgn * α t / σ) * inverseMillsRatio (sgn * α t * x / σ)) x := by
    have hlin : HasDerivAt (fun y ↦ sgn * α t * y / σ) (sgn * α t / σ) x := by
      simpa only [mul_one, one_div] using ((hasDerivAt_id' x).const_mul (sgn * α t)).div_const σ
    have hcomp := (hasDerivAt_gaussianTailIntegral (sgn * α t * x / σ)).comp x hlin
    refine (hcomp.log (gaussianTailIntegral_ne_zero _)).congr_deriv ?_
    simp only [Function.comp_apply, inverseMillsRatio_eq_exp_div_gaussianTailIntegral]; ring
  rw [scaledExtendedClassDrift_def, extendedClassDrift_def, hd.deriv,
    show sgn * α t * (x / σ) = sgn * α t * x / σ by ring]; field_simp [hσ]

/-- `scaledExtendedClassPDF` is `skewNormalPDFReal 0 (σ * √t) (sgn * α t * √t)`
for $\sigma, t > 0$. -/
theorem scaledExtendedClassPDF_eq_skewNormalPDF {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (sgn : ℝ) (α : ℝ → ℝ) (x : ℝ) :
    scaledExtendedClassPDF sgn σ α t x =
      TauCeti.Probability.skewNormalPDFReal 0 (σ * √t) (sgn * α t * √t) x := by
  rw [scaledExtendedClassPDF_def, extendedClassPDF_eq_skewNormalPDF sgn α ht (x / σ),
    TauCeti.Probability.skewNormalPDFReal_of_pos (sqrt_pos.mpr ht),
    TauCeti.Probability.skewNormalPDFReal_of_pos (mul_pos hσ (sqrt_pos.mpr ht)),
    sub_zero, sub_zero, div_div, mul_comm σ (√t)]; ring

/-- Unit total mass $\int_{\mathbb{R}} q_\sigma(t, x)\,\mathrm{d}x = 1$ for $\sigma, t > 0$. -/
theorem integral_scaledExtendedClassPDF_eq_one {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (sgn : ℝ) (α : ℝ → ℝ) : ∫ x : ℝ, scaledExtendedClassPDF sgn σ α t x = 1 := by
  simp_rw [scaledExtendedClassPDF_eq_skewNormalPDF hσ ht sgn α]
  exact TauCeti.Probability.integral_skewNormalPDFReal (mul_pos hσ (sqrt_pos.mpr ht)) _ _

/-- Constant-diffusion KFE for `scaledExtendedClassPDF` under the extended-class skewness ODE. -/
theorem kolmogorovForwardConstOp_scaledExtendedClassPDF_eq_zero {sgn σ : ℝ} (hσ : 0 < σ)
    {ψ α : ℝ → ℝ} {t α' : ℝ} (ht : 0 < t) (hsgn : sgn = 1 ∨ sgn = -1) (hα : HasDerivAt α α' t)
    (hode : α' = (ψ t - 1 / 2) * α t ^ 3 + ((ψ t - 1) / t) * α t) (x : ℝ) :
    kolmogorovForwardConstOp σ (scaledExtendedClassDrift sgn σ ψ α)
      (scaledExtendedClassPDF sgn σ α) t x = 0 := by
  change kolmogorovForwardConstOp σ (fun s y ↦ σ * extendedClassDrift sgn ψ α s (y / σ))
    (fun s y ↦ σ⁻¹ * extendedClassPDF sgn α s (y / σ)) t x = 0
  rw [kolmogorovForwardConstOp_scale hσ.ne',
    kolmogorovForwardUnitOp_extendedClassPDF_eq_zero ht hsgn hα hode (x / σ), mul_zero]

private lemma lipschitzWith_extendedClassDrift_any {sgn : ℝ} {ψ α : ℝ → ℝ} {s : ℝ} {K : ℝ≥0}
    (hK : |ψ s| * (sgn * α s) ^ 2 ≤ (K : ℝ)) : LipschitzWith K (extendedClassDrift sgn ψ α s) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, extendedClassDrift_def, extendedClassDrift_def, ← mul_sub,
    abs_mul, show |sgn * ψ s * α s| = |ψ s| * |sgn * α s| by
      rw [show sgn * ψ s * α s = ψ s * (sgn * α s) by ring, abs_mul]]
  calc |ψ s| * |sgn * α s| *
        |inverseMillsRatio (sgn * α s * x) - inverseMillsRatio (sgn * α s * y)|
      ≤ (|ψ s| * |sgn * α s|) * (|sgn * α s| * |x - y|) :=
        mul_le_mul_of_nonneg_left ((abs_inverseMillsRatio_sub_le _ _).trans_eq
          (by rw [← mul_sub, abs_mul])) (by positivity)
    _ = |ψ s| * (sgn * α s) ^ 2 * |x - y| := by rw [← mul_assoc, mul_assoc |ψ s|, ← sq, sq_abs]
    _ ≤ (K : ℝ) * |x - y| := mul_le_mul_of_nonneg_right hK (abs_nonneg _)

/-- Spatial Lipschitz continuity of `scaledExtendedClassDrift sgn σ ψ α s` for $\sigma > 0$. -/
theorem lipschitzWith_scaledExtendedClassDrift {sgn σ : ℝ} (hσ : 0 < σ) {ψ α : ℝ → ℝ} {s : ℝ}
    {K : ℝ≥0} (hK : |ψ s| * (sgn * α s) ^ 2 ≤ (K : ℝ)) :
    LipschitzWith K (scaledExtendedClassDrift sgn σ ψ α s) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hbase := (lipschitzWith_extendedClassDrift_any hK).dist_le_mul (x / σ) (y / σ)
  rw [Real.dist_eq, Real.dist_eq] at hbase ⊢
  rw [scaledExtendedClassDrift_def, scaledExtendedClassDrift_def, ← mul_sub, abs_mul, abs_of_pos hσ]
  calc σ * |extendedClassDrift sgn ψ α s (x / σ) - extendedClassDrift sgn ψ α s (y / σ)|
      ≤ σ * ((K : ℝ) * |x / σ - y / σ|) := mul_le_mul_of_nonneg_left hbase hσ.le
    _ = (K : ℝ) * |x - y| := by
        rw [← mul_assoc, mul_comm σ (K : ℝ), mul_assoc, ← sub_div, abs_div, abs_of_pos hσ,
          mul_div_cancel₀ _ hσ.ne']

private lemma exists_lipschitzWith_extendedClassDrift_any_on (sgn : ℝ) {ψ α : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hψ : ContinuousOn ψ (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T)) :
    ∃ K : ℝ≥0, ∀ s ∈ Icc 0 T, |ψ s| * (sgn * α s) ^ 2 ≤ (K : ℝ) := by
  obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
    (hψ.abs.mul ((continuousOn_const.mul hα).pow 2))
  exact ⟨NNReal.mk (|ψ s₀| * (sgn * α s₀) ^ 2) (by positivity), fun s hs ↦ hmax hs⟩

private lemma continuousOn_uncurry_scaledExtendedClassDrift (sgn : ℝ) {σ : ℝ} {ψ α : ℝ → ℝ}
    {T : ℝ} (hψ : ContinuousOn ψ (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T)) :
    ContinuousOn (Function.uncurry (scaledExtendedClassDrift sgn σ ψ α)) (Icc 0 T ×ˢ univ) :=
  continuousOn_const.mul ((continuousOn_uncurry_extendedClassDrift sgn hψ hα).comp
    (continuous_fst.prodMk (continuous_snd.div_const σ)).continuousOn fun _ hp ↦ ⟨hp.1, mem_univ _⟩)

/-- Pathwise solution to the $\sigma$-diffusion extended-class SDE on $[0, T]$ from $0$. -/
@[expose] def scaledExtendedClassProcess (sgn σ : ℝ) (ψ α : ℝ → ℝ) (w : ℝ → ℝ) (T t : ℝ) : ℝ :=
  timeInhomogSDESolution (scaledExtendedClassDrift sgn σ ψ α) T 0 (fun r ↦ σ * w r) t

/-- Definitional formula for `scaledExtendedClassProcess`. -/
theorem scaledExtendedClassProcess_def (sgn σ : ℝ) (ψ α : ℝ → ℝ) (w : ℝ → ℝ) (T t : ℝ) :
    scaledExtendedClassProcess sgn σ ψ α w T t =
      timeInhomogSDESolution (scaledExtendedClassDrift sgn σ ψ α) T 0 (fun r ↦ σ * w r) t := rfl

/-- Exact pathwise scaling identity on $[0, T]$ for $\sigma > 0$. -/
theorem scaledExtendedClassProcess_eq_mul {sgn σ : ℝ} (hσ : 0 < σ) {ψ α w : ℝ → ℝ} {T t : ℝ}
    (hT : 0 ≤ T) (hψ : ContinuousOn ψ (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hw : ContinuousOn w (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    scaledExtendedClassProcess sgn σ ψ α w T t =
      σ * timeInhomogSDESolution (extendedClassDrift sgn ψ α) T 0 w t := by
  rcases exists_lipschitzWith_extendedClassDrift_any_on sgn hT hψ hα with ⟨K, hK⟩
  have hσw : ContinuousOn (fun r ↦ σ * w r) (Icc 0 T) := continuousOn_const.mul hw
  have hY := solvesTimeInhomogAdditiveSDE_timeInhomogSDESolution (y₀ := 0) hT
    (continuousOn_uncurry_extendedClassDrift sgn hψ hα)
    (fun s hs ↦ lipschitzWith_extendedClassDrift_any (hK s hs)) hw
  have hX := solvesTimeInhomogAdditiveSDE_timeInhomogSDESolution (y₀ := 0) hT
    (continuousOn_uncurry_scaledExtendedClassDrift sgn (σ := σ) hψ hα)
    (fun s hs ↦ lipschitzWith_scaledExtendedClassDrift hσ (hK s hs)) hσw
  have hσY : SolvesTimeInhomogAdditiveSDE (scaledExtendedClassDrift sgn σ ψ α) T 0
      (fun r ↦ σ * w r) (fun r ↦ σ * timeInhomogSDESolution (extendedClassDrift sgn ψ α) T 0 w r) :=
    solvesTimeInhomogAdditiveSDE_iff.mpr ⟨continuousOn_const.mul hY.continuousOn, fun r hr ↦ by
      have hint : (∫ s in (0 : ℝ)..r, scaledExtendedClassDrift sgn σ ψ α s
            (σ * timeInhomogSDESolution (extendedClassDrift sgn ψ α) T 0 w s)) =
          σ * ∫ s in (0 : ℝ)..r, extendedClassDrift sgn ψ α s
            (timeInhomogSDESolution (extendedClassDrift sgn ψ α) T 0 w s) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [scaledExtendedClassDrift_def, mul_div_cancel_left₀ _ hσ.ne']
      rw [hint, hY.eq_at hr]; ring⟩
  exact eqOn_of_solvesTimeInhomogAdditiveSDE hT
    (continuousOn_uncurry_scaledExtendedClassDrift sgn (σ := σ) hψ hα)
    (fun s hs ↦ lipschitzWith_scaledExtendedClassDrift hσ (hK s hs)) hX hσY ht

/-- Pathwise existence and uniqueness on $[0, T]$ for the $\sigma$-diffusion extended-class SDE. -/
theorem existsUnique_solvesTimeInhomogAdditiveSDE_scaledExtendedClass {sgn σ : ℝ} (hσ : 0 < σ)
    {ψ α : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hψ : ContinuousOn ψ (Icc 0 T))
    (hα : ContinuousOn α (Icc 0 T)) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T)) :
    SolvesTimeInhomogAdditiveSDE (scaledExtendedClassDrift sgn σ ψ α) T 0 (fun r ↦ σ * w r)
        (scaledExtendedClassProcess sgn σ ψ α w T) ∧
      ∀ X' : ℝ → ℝ, SolvesTimeInhomogAdditiveSDE (scaledExtendedClassDrift sgn σ ψ α) T 0
        (fun r ↦ σ * w r) X' → EqOn X' (scaledExtendedClassProcess sgn σ ψ α w T) (Icc 0 T) := by
  rcases exists_lipschitzWith_extendedClassDrift_any_on sgn hT hψ hα with ⟨K, hK⟩
  have hcont := continuousOn_uncurry_scaledExtendedClassDrift sgn (σ := σ) hψ hα
  have hlip : ∀ s ∈ Icc 0 T, LipschitzWith K (scaledExtendedClassDrift sgn σ ψ α s) :=
    fun s hs ↦ lipschitzWith_scaledExtendedClassDrift hσ (hK s hs)
  have hσw : ContinuousOn (fun r ↦ σ * w r) (Icc 0 T) := continuousOn_const.mul hw
  have hsol := solvesTimeInhomogAdditiveSDE_timeInhomogSDESolution (y₀ := 0) hT hcont hlip hσw
  exact ⟨hsol, fun _ hX' ↦ eqOn_of_solvesTimeInhomogAdditiveSDE hT hcont hlip hX' hsol⟩

/-- Strong filtration adaptedness on $[0, T]$ for `scaledExtendedClassProcess`. -/
theorem stronglyAdapted_scaledExtendedClassProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {sgn σ : ℝ} (hσ : 0 < σ) {ψ α : ℝ → ℝ} {T : ℝ≥0}
    (hψ : ContinuousOn ψ (Icc 0 (T : ℝ))) (hα : ContinuousOn α (Icc 0 (T : ℝ)))
    {w : ℝ≥0 → Ω → ℝ} (hw_adap : Adapted ℱ w)
    (hw_cont : ∀ ω, ContinuousOn (fun s : ℝ ↦ w s.toNNReal ω) (Icc 0 (T : ℝ)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (T : ℝ)) :
    Measurable[ℱ t.toNNReal]
      (fun ω ↦ scaledExtendedClassProcess sgn σ ψ α (fun s ↦ w s.toNNReal ω) (T : ℝ) t) := by
  rcases exists_lipschitzWith_extendedClassDrift_any_on sgn T.coe_nonneg hψ hα with ⟨K, hK⟩
  exact stronglyAdapted_timeInhomogSDESolution
    (continuousOn_uncurry_scaledExtendedClassDrift sgn (σ := σ) hψ hα)
    (fun s hs ↦ lipschitzWith_scaledExtendedClassDrift hσ (hK s hs))
    (fun s ↦ (hw_adap s).const_mul σ) (fun ω ↦ continuousOn_const.mul (hw_cont ω)) ht

end ConstantDiffusionScaling

/-! ### Section 2: General 1D $(f, \sigma)$ Doob $h$-transform intertwining -/

section GeneralDoobIntertwining

/-- General 1D space-time Kolmogorov forward operator with drift $f$ and diffusivity $a = \sigma^2$
(v4 Section 2, Eq. (4)). -/
@[expose] def kolmogorovForwardOp (f a q : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ q s x) t + deriv (fun y ↦ f t y * q t y) x -
    (1 / 2 : ℝ) * deriv (deriv (fun y ↦ a t y * q t y)) x

/-- Pointwise evaluation of `kolmogorovForwardOp`. -/
@[grind =]
theorem kolmogorovForwardOp_apply (f a q : ℝ → ℝ → ℝ) (t x : ℝ) :
    kolmogorovForwardOp f a q t x =
      deriv (fun s ↦ q s x) t + deriv (fun y ↦ f t y * q t y) x -
        (1 / 2 : ℝ) * deriv (deriv (fun y ↦ a t y * q t y)) x := rfl

/-- Constant-diffusivity specialization $a \equiv \sigma^2$. -/
theorem kolmogorovForwardOp_const_diffusivity (σ : ℝ) {f q : ℝ → ℝ → ℝ} {t x : ℝ}
    (hq_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (q t) y)
    (hqxx : DifferentiableAt ℝ (deriv (q t)) x) :
    kolmogorovForwardOp f (fun _ _ ↦ σ ^ 2) q t x = kolmogorovForwardConstOp σ f q t x := by
  have hd1 : deriv (fun y ↦ σ ^ 2 * q t y) =ᶠ[𝓝 x] fun y ↦ σ ^ 2 * deriv (q t) y :=
    hq_nhds.mono fun _ hy ↦ (hy.hasDerivAt.const_mul (σ ^ 2)).deriv
  rw [kolmogorovForwardOp_apply, kolmogorovForwardConstOp_apply, hd1.deriv_eq,
    (hqxx.hasDerivAt.const_mul (σ ^ 2)).deriv]; ring

/-- Unit-diffusivity specialization: `kolmogorovForwardOp f (fun _ _ ↦ 1) =
kolmogorovForwardUnitOp f`. -/
theorem kolmogorovForwardOp_one {f q : ℝ → ℝ → ℝ} {t x : ℝ} :
    kolmogorovForwardOp f (fun _ _ ↦ 1) q t x = kolmogorovForwardUnitOp f q t x := by
  simp only [kolmogorovForwardOp_apply, kolmogorovForwardUnitOp_apply, one_mul]

/-- Scaling a solution $q$ of `kolmogorovForwardOp f a q = 0` by $c$ preserves the PDE at $(t, x)$.
-/
theorem kolmogorovForwardOp_const_mul {f a q : ℝ → ℝ → ℝ} {t x : ℝ} (c : ℝ)
    (hqt : DifferentiableAt ℝ (fun s ↦ q s x) t)
    (hq_flux : DifferentiableAt ℝ (fun y ↦ f t y * q t y) x)
    (hap_d2 : DifferentiableAt ℝ (deriv (fun y ↦ a t y * q t y)) x)
    (hap_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ a t z * q t z) y)
    (hq_kfe : kolmogorovForwardOp f a q t x = 0) :
    kolmogorovForwardOp f a (fun s y ↦ c * q s y) t x = 0 := by
  have hflux_eq : deriv (fun y ↦ f t y * (c * q t y)) x = c * deriv (fun y ↦ f t y * q t y) x := by
    rw [show (fun y ↦ f t y * (c * q t y)) = fun y ↦ c * (f t y * q t y) from
      funext fun y ↦ by ring]
    exact (hq_flux.hasDerivAt.const_mul c).deriv
  have hap_eq : deriv (deriv (fun y ↦ a t y * (c * q t y))) x =
      c * deriv (deriv (fun y ↦ a t y * q t y)) x := by
    have h1 : deriv (fun y ↦ a t y * (c * q t y)) =ᶠ[𝓝 x]
        fun y ↦ c * deriv (fun z ↦ a t z * q t z) y := hap_nhds.mono fun y hy ↦ by
      rw [show (fun z ↦ a t z * (c * q t z)) = fun z ↦ c * (a t z * q t z) from
        funext fun z ↦ by ring]
      exact (hy.hasDerivAt.const_mul c).deriv
    rw [h1.deriv_eq]; exact (hap_d2.hasDerivAt.const_mul c).deriv
  rw [kolmogorovForwardOp_apply, (hqt.hasDerivAt.const_mul c).deriv, hflux_eq, hap_eq]
  rw [kolmogorovForwardOp_apply] at hq_kfe; linear_combination c * hq_kfe

private lemma kolmogorovForwardOp_mul_core {f a p h : ℝ → ℝ → ℝ} {t x : ℝ}
    {pt ht fpx apx apxx hx hxx : ℝ}
    (hpt : HasDerivAt (fun s ↦ p s x) pt t) (hht : HasDerivAt (fun s ↦ h s x) ht t)
    (hfpx : HasDerivAt (fun y ↦ f t y * p t y) fpx x)
    (hapx : HasDerivAt (fun y ↦ a t y * p t y) apx x)
    (hapxx : HasDerivAt (deriv (fun y ↦ a t y * p t y)) apxx x)
    (hap_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ a t z * p t z) y)
    (hhx : HasDerivAt (h t) hx x) (hhxx : HasDerivAt (deriv (h t)) hxx x)
    (hh_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (h t) y) (hh_ne : h t x ≠ 0)
    (hp_kfe : kolmogorovForwardOp f a p t x = 0)
    (hh_bke : backwardDiffusionOp f a h t x = 0) :
    kolmogorovForwardOp (fun s y ↦ f s y + a s y * deriv (fun z ↦ Real.log (h s z)) y) a
        (fun s y ↦ p s y * h s y) t x = 0 ∧
      DifferentiableAt ℝ (fun s ↦ p s x * h s x) t ∧
      DifferentiableAt ℝ (fun y ↦ (f t y + a t y * deriv (fun z ↦ Real.log (h t z)) y) *
        (p t y * h t y)) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ a t y * (p t y * h t y))) x ∧
      ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ a t z * (p t z * h t z)) y := by
  have hp_eq : pt + fpx - (1 / 2 : ℝ) * apxx = 0 := by
    rwa [kolmogorovForwardOp_apply, hpt.deriv, hfpx.deriv, hapxx.deriv] at hp_kfe
  have hh_eq : ht + f t x * hx + (1 / 2 : ℝ) * a t x * hxx = 0 := by
    rwa [backwardDiffusionOp_apply, hht.deriv, hhx.deriv, hhxx.deriv] at hh_bke
  have hqt : HasDerivAt (fun s ↦ p s x * h s x) (pt * h t x + p t x * ht) t := hpt.mul hht
  have hap_prod_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ a t z * (p t z * h t z)) y :=
    hap_nhds.mp (hh_nhds.mono fun _ hyh hyap ↦ by
      rw [show (fun z ↦ a t z * (p t z * h t z)) = fun z ↦ (a t z * p t z) * h t z from
        funext fun z ↦ by ring]; exact hyap.mul hyh)
  have hap_d1 : deriv (fun y ↦ a t y * (p t y * h t y)) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun z ↦ a t z * p t z) y * h t y + (a t y * p t y) * deriv (h t) y := by
    filter_upwards [hap_nhds, hh_nhds] with y hyap hyh
    rw [show (fun z ↦ a t z * (p t z * h t z)) = fun z ↦ (a t z * p t z) * h t z from
      funext fun z ↦ by ring]; exact deriv_fun_mul hyap hyh
  have hap_qxx : HasDerivAt (deriv (fun y ↦ a t y * (p t y * h t y)))
      (apxx * h t x + 2 * apx * hx + a t x * p t x * hxx) x := by
    refine (((hapxx.mul hhx).add (hapx.mul hhxx)).congr_of_eventuallyEq hap_d1).congr_deriv ?_
    rw [hapx.deriv, hhx.deriv]; ring
  have hdrift_eq :
      (fun y ↦ (f t y + a t y * deriv (fun z ↦ Real.log (h t z)) y) * (p t y * h t y)) =ᶠ[𝓝 x]
        fun y ↦ (f t y * p t y) * h t y + (a t y * p t y) * deriv (h t) y := by
    filter_upwards [hh_nhds, hhx.continuousAt.eventually_ne hh_ne] with y hyh hy_ne
    rw [(hyh.hasDerivAt.log hy_ne).deriv]; field_simp [hy_ne]
  have hflux : HasDerivAt
      (fun y ↦ (f t y + a t y * deriv (fun z ↦ Real.log (h t z)) y) * (p t y * h t y))
      ((fpx * h t x + f t x * p t x * hx) + (apx * hx + a t x * p t x * hxx)) x :=
    (((hfpx.mul hhx).add (hapx.mul hhxx)).congr_of_eventuallyEq hdrift_eq).congr_deriv
      (by rw [hhx.deriv])
  have hkfe : kolmogorovForwardOp (fun s y ↦ f s y + a s y * deriv (fun z ↦ Real.log (h s z)) y)
      a (fun s y ↦ p s y * h s y) t x = 0 := by
    rw [kolmogorovForwardOp_apply, hqt.deriv, hflux.deriv, hap_qxx.deriv]
    linear_combination h t x * hp_eq + p t x * hh_eq
  exact ⟨hkfe, hqt.differentiableAt, hflux.differentiableAt, hap_qxx.differentiableAt,
    hap_prod_nhds⟩

/-- **General 1D $(f, a)$ Doob $h$-transform intertwining (v4 Section 2, Eqs. (5)–(7))**:
$q = p h$ solves the KFE with diffusivity $a$ and drift
$f + a\,\partial_y \log h$. -/
theorem kolmogorovForwardOp_mul_eq_zero {f a p h : ℝ → ℝ → ℝ} {t x : ℝ}
    {pt ht fpx apx apxx hx hxx : ℝ}
    (hpt : HasDerivAt (fun s ↦ p s x) pt t) (hht : HasDerivAt (fun s ↦ h s x) ht t)
    (hfpx : HasDerivAt (fun y ↦ f t y * p t y) fpx x)
    (hapx : HasDerivAt (fun y ↦ a t y * p t y) apx x)
    (hapxx : HasDerivAt (deriv (fun y ↦ a t y * p t y)) apxx x)
    (hap_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ a t z * p t z) y)
    (hhx : HasDerivAt (h t) hx x) (hhxx : HasDerivAt (deriv (h t)) hxx x)
    (hh_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (h t) y) (hh_ne : h t x ≠ 0)
    (hp_kfe : kolmogorovForwardOp f a p t x = 0)
    (hh_bke : backwardDiffusionOp f a h t x = 0) :
    kolmogorovForwardOp (fun s y ↦ f s y + a s y * deriv (fun z ↦ Real.log (h s z)) y) a
      (fun s y ↦ p s y * h s y) t x = 0 :=
  (kolmogorovForwardOp_mul_core hpt hht hfpx hapx hapxx hap_nhds hhx hhxx hh_nhds hh_ne
    hp_kfe hh_bke).1

/-- Normalized Doob $h$-transform intertwining for $q(s, y) = p(s, y)\,(h(s, y) / h_0)$
(v4 Section 2, Eq. (7)). -/
theorem kolmogorovForwardOp_div_const_mul_eq_zero {f a p h : ℝ → ℝ → ℝ} {t x h₀ : ℝ}
    {pt ht fpx apx apxx hx hxx : ℝ}
    (hpt : HasDerivAt (fun s ↦ p s x) pt t) (hht : HasDerivAt (fun s ↦ h s x) ht t)
    (hfpx : HasDerivAt (fun y ↦ f t y * p t y) fpx x)
    (hapx : HasDerivAt (fun y ↦ a t y * p t y) apx x)
    (hapxx : HasDerivAt (deriv (fun y ↦ a t y * p t y)) apxx x)
    (hap_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ a t z * p t z) y)
    (hhx : HasDerivAt (h t) hx x) (hhxx : HasDerivAt (deriv (h t)) hxx x)
    (hh_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (h t) y) (hh_ne : h t x ≠ 0)
    (hp_kfe : kolmogorovForwardOp f a p t x = 0)
    (hh_bke : backwardDiffusionOp f a h t x = 0) :
    kolmogorovForwardOp (fun s y ↦ f s y + a s y * deriv (fun z ↦ Real.log (h s z)) y) a
      (fun s y ↦ p s y * (h s y / h₀)) t x = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := kolmogorovForwardOp_mul_core hpt hht hfpx hapx hapxx hap_nhds
    hhx hhxx hh_nhds hh_ne hp_kfe hh_bke
  rw [show (fun s y ↦ p s y * (h s y / h₀)) = fun s y ↦ h₀⁻¹ * (p s y * h s y) from
    funext fun s ↦ funext fun y ↦ by ring]
  exact kolmogorovForwardOp_const_mul h₀⁻¹ h2 h3 h4 h5 h1

/-- **General 1D $(f, \sigma)$ Doob $h$-transform intertwining (v4 Sec. 2, Eqs. (4)–(7))**:
with $a = \sigma^2$, $q = p\,(h / h_0)$ solves the KFE with drift
$f + \sigma^2 \partial_y \log h$. -/
theorem kolmogorovForwardOp_sq_div_const_mul_eq_zero {f σ p h : ℝ → ℝ → ℝ} {t x h₀ : ℝ}
    {pt ht fx σx σxx px pxx hx hxx : ℝ}
    (hpt : HasDerivAt (fun s ↦ p s x) pt t) (hht : HasDerivAt (fun s ↦ h s x) ht t)
    (hfx : HasDerivAt (f t) fx x) (hσx : HasDerivAt (σ t) σx x)
    (hσxx : HasDerivAt (deriv (σ t)) σxx x)
    (hpx : HasDerivAt (p t) px x) (hpxx : HasDerivAt (deriv (p t)) pxx x)
    (hhx : HasDerivAt (h t) hx x) (hhxx : HasDerivAt (deriv (h t)) hxx x)
    (hσ_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (σ t) y)
    (hp_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (p t) y)
    (hh_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (h t) y) (hh_ne : h t x ≠ 0)
    (hp_kfe : kolmogorovForwardOp f (fun s y ↦ σ s y ^ 2) p t x = 0)
    (hh_bke : backwardDiffusionOp f (fun s y ↦ σ s y ^ 2) h t x = 0) :
    kolmogorovForwardOp
      (fun s y ↦ f s y + σ s y ^ 2 * deriv (fun z ↦ Real.log (h s z)) y)
      (fun s y ↦ σ s y ^ 2) (fun s y ↦ p s y * (h s y / h₀)) t x = 0 := by
  have hσ2x : HasDerivAt (fun y ↦ σ t y ^ 2) (2 * σ t x * σx) x :=
    (hσx.pow 2).congr_deriv (by ring)
  have hap_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ σ t z ^ 2 * p t z) y :=
    (hσ_nhds.mono fun _ hy ↦ hy.pow 2).mp (hp_nhds.mono fun _ hyp hyσ ↦ hyσ.mul hyp)
  have hap_d1 : deriv (fun y ↦ σ t y ^ 2 * p t y) =ᶠ[𝓝 x]
      fun y ↦ 2 * σ t y * deriv (σ t) y * p t y + σ t y ^ 2 * deriv (p t) y := by
    filter_upwards [hσ_nhds, hp_nhds] with y hyσ hyp
    exact (((hyσ.hasDerivAt.pow 2).congr_deriv (by ring)).mul hyp.hasDerivAt).deriv
  have hσ2_d1 : HasDerivAt (fun y ↦ 2 * σ t y * deriv (σ t) y)
      (2 * σx * σx + 2 * σ t x * σxx) x :=
        ((hσx.const_mul 2).mul hσxx).congr_deriv (by rw [hσx.deriv])
  have hapxx : HasDerivAt (deriv (fun y ↦ σ t y ^ 2 * p t y))
      ((2 * σx * σx + 2 * σ t x * σxx) * p t x + (2 * σ t x * σx) * px +
        ((2 * σ t x * σx) * px + σ t x ^ 2 * pxx)) x :=
    (((hσ2_d1.mul hpx).add (hσ2x.mul hpxx)).congr_of_eventuallyEq hap_d1).congr_deriv
      (by rw [hσx.deriv, hpx.deriv])
  exact kolmogorovForwardOp_div_const_mul_eq_zero hpt hht (hfx.mul hpx) (hσ2x.mul hpx)
    hapxx hap_nhds hhx hhxx hh_nhds hh_ne hp_kfe hh_bke

end GeneralDoobIntertwining

/-! ### Section 3.1: Proposition 2 (Eqs. (25)–(26)) and Corollary 2 -/

section Prop2AndCor2HalfSpaceMarginal

/-- Time-dependent skewness slope $Z(t) = \rho(t) / \sqrt{2 t (1 - \rho(t)^2)}$ (Eq. (24)). -/
@[expose] def halfSkewZ (ρ : ℝ → ℝ) (t : ℝ) : ℝ := ρ t / √(2 * t * (1 - ρ t ^ 2))

/-- Half-space truncated bivariate Gaussian marginal density $\Pi^\pm(x, t)$ (Eq. (24)). -/
@[expose] def halfSkewMarginalPDF (sgn : ℝ) (ρ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (rexp (-x ^ 2 / (2 * t)) / (2 * √(2 * π * t))) *
    (1 + sgn * TauCeti.Real.erf (halfSkewZ ρ t * x))

/-- Nonlinear drift $f_\psi^\pm(x, t) = \psi(t)\,\partial_x \ln\{1 \pm \mathrm{Erf}[Z(t) x]\}$
(Proposition 2, Eq. (25)). -/
@[expose] def halfSkewMarginalDrift (sgn : ℝ) (ψ ρ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ψ t * deriv (fun y ↦ Real.log (1 + sgn * TauCeti.Real.erf (halfSkewZ ρ t * y))) x

/-- Sum of lower and upper half-space marginals recovers `gaussianPDFReal 0 t.toNNReal x` ($t > 0$).
-/
theorem halfSkewMarginalPDF_neg_add_pos (ρ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    halfSkewMarginalPDF (-1) ρ t x + halfSkewMarginalPDF 1 ρ t x =
      gaussianPDFReal 0 t.toNNReal x := by
  rw [halfSkewMarginalPDF, halfSkewMarginalPDF, gaussianPDFReal_def, Real.coe_toNNReal t ht.le]
  dsimp only; rw [sub_zero]; ring

private lemma sqrt_two_mul_halfSkewZ (ρ : ℝ → ℝ) (t : ℝ) :
    √2 * halfSkewZ ρ t = ρ t / √(t * (1 - ρ t ^ 2)) := by
  rw [halfSkewZ, show 2 * t * (1 - ρ t ^ 2) = 2 * (t * (1 - ρ t ^ 2)) by ring, sqrt_mul zero_le_two]
  field_simp [(sqrt_pos.mpr two_pos).ne']

private lemma gaussianTailIntegral_eq_sqrt_pi_div_two_mul_one_add_erf
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (u : ℝ) :
    gaussianTailIntegral (sgn * √2 * u) = √(π / 2) * (1 + sgn * TauCeti.Real.erf u) := by
  rw [gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF, stdGaussianCDF_eq_one_add_erf_div_two]
  have hs2 : √2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  have herf : TauCeti.Real.erf (sgn * u) = sgn * TauCeti.Real.erf u := by
    rcases hsgn with rfl | rfl <;> simp [TauCeti.Real.erf_neg]
  rw [show sgn * √2 * u / √2 = sgn * u by field_simp [hs2], herf, sqrt_mul zero_le_two π,
    sqrt_div pi_pos.le 2]; field_simp [hs2]; rw [sq_sqrt zero_le_two]; ring

/-- `halfSkewMarginalPDF` equals $\frac{1}{2}$ of `extendedClassPDF` for
$\alpha(s) = \rho(s) / \sqrt{s(1 - \rho(s)^2)}$ ($t > 0$). -/
theorem halfSkewMarginalPDF_eq_half_extendedClassPDF {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ρ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    halfSkewMarginalPDF sgn ρ t x =
      (1 / 2) * extendedClassPDF sgn (fun s ↦ ρ s / √(s * (1 - ρ s ^ 2))) t x := by
  rw [halfSkewMarginalPDF, extendedClassPDF_def,
    show sgn * (ρ t / √(t * (1 - ρ t ^ 2))) * x = sgn * √2 * (halfSkewZ ρ t * x) by
      rw [← sqrt_two_mul_halfSkewZ ρ t]; ring,
    gaussianTailIntegral_eq_sqrt_pi_div_two_mul_one_add_erf hsgn,
    sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) t, sqrt_mul zero_le_two π, sqrt_div pi_pos.le 2]
  field_simp [(sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr pi_pos).ne', (sqrt_pos.mpr ht).ne',
    pi_ne_zero]; rw [sq_sqrt pi_pos.le]; ring

/-- Identification with `skewNormalPDFReal` (Eq. (24) with $1/\sqrt{t}$ restored). -/
theorem halfSkewMarginalPDF_eq_half_skewNormalPDF {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ρ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (hρ : |ρ t| < 1) (x : ℝ) :
    halfSkewMarginalPDF sgn ρ t x =
      (1 / 2) * TauCeti.Probability.skewNormalPDFReal 0 (√t) (sgn * ρ t / √(1 - ρ t ^ 2)) x := by
  have h1ρ : 0 < 1 - ρ t ^ 2 := by nlinarith [(abs_lt.mp hρ).1, (abs_lt.mp hρ).2]
  rw [halfSkewMarginalPDF_eq_half_extendedClassPDF hsgn ρ ht x,
    extendedClassPDF_eq_skewNormalPDF sgn _ ht x,
    show sgn * (ρ t / √(t * (1 - ρ t ^ 2))) * √t = sgn * ρ t / √(1 - ρ t ^ 2) by
      rw [sqrt_mul ht.le]; field_simp [(sqrt_pos.mpr ht).ne', (sqrt_pos.mpr h1ρ).ne']]

/-- Each half-space marginal density $\Pi^\pm(\cdot, t)$ integrates to $1 / 2$ for $t > 0$. -/
theorem integral_halfSkewMarginalPDF_eq_half {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (ρ : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t) : ∫ x : ℝ, halfSkewMarginalPDF sgn ρ t x = 1 / 2 := by
  simp_rw [halfSkewMarginalPDF_eq_half_extendedClassPDF hsgn ρ ht]
  rw [integral_const_mul, integral_extendedClassPDF_eq_one sgn _ ht, mul_one]

/-- Bivariate Gaussian half-space integral representation (Eq. (24)). -/
theorem bivariateGaussian_halfSpace_eq_halfSkewMarginalPDF {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ρ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (hρ : |ρ t| < 1) (x : ℝ) :
    ∫ y in Set.Ici 0, bivariateGaussianPDF t (sgn * ρ t) x y =
      halfSkewMarginalPDF sgn ρ t x := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hρ' : |sgn * ρ t| < 1 := by rwa [abs_mul, hsgn_abs, one_mul]
  have h := (bivariateGaussian_hiddenTruncation_eq_skewNormalPDF ht hρ' x).2
  rw [mul_pow, hsgn2, one_mul, mul_div_assoc,
    show sgn * (ρ t / √(1 - ρ t ^ 2)) = sgn * ρ t / √(1 - ρ t ^ 2) by ring] at h
  rw [halfSkewMarginalPDF_eq_half_skewNormalPDF hsgn ρ ht hρ x, ← h]; ring

/-- Identification of `halfSkewMarginalDrift` with `extendedClassDrift`. -/
theorem halfSkewMarginalDrift_eq_extendedClassDrift {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ψ ρ : ℝ → ℝ) {t : ℝ} (x : ℝ) :
    halfSkewMarginalDrift sgn ψ ρ t x =
      extendedClassDrift sgn ψ (fun s ↦ ρ s / √(s * (1 - ρ s ^ 2))) t x := by
  let α : ℝ → ℝ := fun s ↦ ρ s / √(s * (1 - ρ s ^ 2))
  have hpos : ∀ y, 0 < 1 + sgn * TauCeti.Real.erf (halfSkewZ ρ t * y) := fun y ↦ by
    rcases hsgn with rfl | rfl
    · linarith [TauCeti.Real.neg_one_lt_erf (halfSkewZ ρ t * y)]
    · linarith [TauCeti.Real.erf_lt_one (halfSkewZ ρ t * y)]
  have hfun : (fun y ↦ Real.log (gaussianTailIntegral (sgn * α t * y))) =
      fun y ↦ Real.log (√(π / 2)) + Real.log (1 + sgn * TauCeti.Real.erf (halfSkewZ ρ t * y)) :=
    funext fun y ↦ by
      rw [show sgn * α t * y = sgn * √2 * (halfSkewZ ρ t * y) by
        dsimp only [α]; rw [← sqrt_two_mul_halfSkewZ ρ t]; ring,
        gaussianTailIntegral_eq_sqrt_pi_div_two_mul_one_add_erf hsgn,
        Real.log_mul (sqrt_pos.mpr (by positivity)).ne' (hpos y).ne']
  have hdiff : DifferentiableAt ℝ
      (fun y ↦ Real.log (1 + sgn * TauCeti.Real.erf (halfSkewZ ρ t * y))) x :=
    (((((TauCeti.Real.hasDerivAt_erf _).comp x
      (((hasDerivAt_id' x).const_mul (halfSkewZ ρ t)).congr_deriv (mul_one _))).const_mul sgn)
      |>.const_add 1).log (hpos x).ne').differentiableAt
  rw [halfSkewMarginalDrift, extendedClassDrift_eq_psi_mul_deriv_log, hfun,
    (hdiff.hasDerivAt.const_add _).deriv]

/-- **v4 Section 3.1, Proposition 2 (Eqs. (25)–(26)), equivalence**: for
$t > 0$, $|\rho(t)| < 1$, and $\dot{\rho}(t) = \rho'$, $\Pi^\pm(x, t)$ solves Eq. (25) at
$(t, x)$ iff $x = 0$ or $\rho' = \frac{\psi(t) - 1/2}{t}\,\rho(t)$. -/
theorem halfSkewMarginalPDF_kfe_iff {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (ψ ρ : ℝ → ℝ)
    {t ρ' : ℝ} (ht : 0 < t) (hρ_lt : |ρ t| < 1) (hρ : HasDerivAt ρ ρ' t) (x : ℝ) :
    kolmogorovForwardUnitOp (halfSkewMarginalDrift sgn ψ ρ) (halfSkewMarginalPDF sgn ρ) t x = 0 ↔
      x = 0 ∨ ρ' = ((ψ t - 1 / 2) / t) * ρ t := by
  let α : ℝ → ℝ := fun s ↦ ρ s / √(s * (1 - ρ s ^ 2))
  have h1ρ : 0 < 1 - ρ t ^ 2 := by nlinarith [(abs_lt.mp hρ_lt).1, (abs_lt.mp hρ_lt).2]
  have hD_deriv : HasDerivAt (fun s : ℝ ↦ s * (1 - ρ s ^ 2))
      ((1 - ρ t ^ 2) - 2 * t * ρ t * ρ') t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - ρ s ^ 2) (-(2 * ρ t * ρ')) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hρ.fun_pow 2)).congr_deriv (by ring)
    exact ((hasDerivAt_id' t).fun_mul h1).congr_deriv (by ring)
  set α' : ℝ := (ρ' * √(t * (1 - ρ t ^ 2)) - ρ t * (((1 - ρ t ^ 2) - 2 * t * ρ t * ρ') /
      (2 * √(t * (1 - ρ t ^ 2))))) / (√(t * (1 - ρ t ^ 2))) ^ 2
  have hα : HasDerivAt α α' t :=
    hρ.fun_div (hD_deriv.sqrt (mul_pos ht h1ρ).ne') (sqrt_pos.mpr (mul_pos ht h1ρ)).ne'
  have htime : deriv (fun s ↦ halfSkewMarginalPDF sgn ρ s x) t =
      (1 / 2) * deriv (fun s ↦ extendedClassPDF sgn α s x) t := by
    have h_ev : (fun s ↦ halfSkewMarginalPDF sgn ρ s x) =ᶠ[𝓝 t]
        fun s ↦ (1 / 2) * extendedClassPDF sgn α s x :=
      Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦
        halfSkewMarginalPDF_eq_half_extendedClassPDF hsgn ρ hs x
    rw [h_ev.deriv_eq, deriv_const_mul_field]
  have hflux : deriv (fun y ↦ halfSkewMarginalDrift sgn ψ ρ t y * halfSkewMarginalPDF sgn ρ t y) x =
      (1 / 2) * deriv (fun y ↦ extendedClassDrift sgn ψ α t y * extendedClassPDF sgn α t y) x := by
    rw [show (fun y ↦ halfSkewMarginalDrift sgn ψ ρ t y * halfSkewMarginalPDF sgn ρ t y) =
        fun y ↦ (1 / 2) * (extendedClassDrift sgn ψ α t y * extendedClassPDF sgn α t y) from
      funext fun y ↦ by rw [halfSkewMarginalDrift_eq_extendedClassDrift hsgn ψ ρ y,
        halfSkewMarginalPDF_eq_half_extendedClassPDF hsgn ρ ht y]; ring, deriv_const_mul_field]
  have hxx : deriv (deriv (halfSkewMarginalPDF sgn ρ t)) x =
      (1 / 2) * deriv (deriv (extendedClassPDF sgn α t)) x := by
    rw [show deriv (halfSkewMarginalPDF sgn ρ t) =
        fun y ↦ (1 / 2) * deriv (extendedClassPDF sgn α t) y from funext fun y ↦ by
      rw [show halfSkewMarginalPDF sgn ρ t = fun z ↦ (1 / 2) * extendedClassPDF sgn α t z from
        funext (halfSkewMarginalPDF_eq_half_extendedClassPDF hsgn ρ ht), deriv_const_mul_field],
      deriv_const_mul_field]
  have hkfe_half : kolmogorovForwardUnitOp (halfSkewMarginalDrift sgn ψ ρ)
        (halfSkewMarginalPDF sgn ρ) t x =
      (1 / 2) * kolmogorovForwardUnitOp (extendedClassDrift sgn ψ α)
        (extendedClassPDF sgn α) t x := by
    rw [kolmogorovForwardUnitOp_apply, kolmogorovForwardUnitOp_apply, htime, hflux, hxx]; ring
  have hiff := extendedClassODE_iff_lambda (ψ :=
    ψ) ht hρ_lt hρ (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hode_iff : α' = (ψ t - 1 / 2) * α t ^ 3 + ((ψ t - 1) / t) * α t ↔
      ρ' = ((ψ t - 1 / 2) / t) * ρ t :=
    ⟨fun heq ↦ hiff.mp (heq ▸ hα), fun heq ↦ hα.unique (hiff.mpr heq)⟩
  rw [hkfe_half, kolmogorovForwardUnitOp_extendedClassPDF_eq ht hsgn hα x]
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hpre_ne : (1 / 2 : ℝ) * (sgn * (Real.pi * √t)⁻¹ * rexp (-x ^ 2 / (2 * t)) *
      rexp (-(α t * x) ^ 2 / 2)) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero hsgn_ne
      (inv_ne_zero (mul_ne_zero Real.pi_ne_zero (sqrt_pos.mpr ht).ne'))) (exp_ne_zero _))
      (exp_ne_zero _))
  rw [show (1 / 2 : ℝ) * (sgn * x * (Real.pi * √t)⁻¹ * rexp (-x ^ 2 / (2 * t)) *
        rexp (-(α t * x) ^ 2 / 2) * (α' - ((ψ t - 1 / 2) * α t ^ 3 + ((ψ t - 1) / t) * α t))) =
      x * ((1 / 2 : ℝ) * (sgn * (Real.pi * √t)⁻¹ * rexp (-x ^ 2 / (2 * t)) *
        rexp (-(α t * x) ^ 2 / 2))) *
        (α' - ((ψ t - 1 / 2) * α t ^ 3 + ((ψ t - 1) / t) * α t)) by ring,
    mul_eq_zero, mul_eq_zero]
  simp only [hpre_ne, or_false, sub_eq_zero, hode_iff]

/-- **v4 Section 3.1, Proposition 2 (Eqs. (25)–(26))**: when
$\psi(t) = \frac{1}{2} + t\,\partial_t[\ln \rho(t)]$, `halfSkewMarginalPDF sgn ρ` solves
Eq. (25) with drift `halfSkewMarginalDrift sgn ψ ρ`. -/
theorem halfSkewMarginalPDF_kfe_of_rhoprop {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (ψ ρ : ℝ → ℝ)
    {t ρ' : ℝ} (ht : 0 < t) (hρ_lt : |ρ t| < 1) (hρ_ne : ρ t ≠ 0) (hρ : HasDerivAt ρ ρ' t)
    (hψ : ψ t = 1 / 2 + t * deriv (fun s ↦ Real.log (ρ s)) t) (x : ℝ) :
    kolmogorovForwardUnitOp (halfSkewMarginalDrift sgn ψ ρ) (halfSkewMarginalPDF sgn ρ) t x =
      0 := by
  rw [(hρ.log hρ_ne).deriv] at hψ
  exact (halfSkewMarginalPDF_kfe_iff hsgn ψ ρ ht hρ_lt hρ x).mpr
    (Or.inr (by rw [hψ]; field_simp [ht.ne', hρ_ne]; ring))

/-- **v4 Section 3.1, Corollary 2 (Eqs. (14), (2))**: $\rho(s) = \sqrt{s / T}$ on
$0 < t < T$ gives $\psi(t) = 1$, matching `halfSkewMarginalDrift`/`PDF` with
`timeVarDrift`/`timeVarTPD`. -/
theorem halfSkewMarginal_timeVar_cor2 {sgn T t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (x₀ x : ℝ) :
    let ρ : ℝ → ℝ := fun s ↦ √(s / T)
    1 / 2 + t * deriv (fun s ↦ Real.log (ρ s)) t = 1 ∧
      halfSkewMarginalDrift sgn (fun _ ↦ 1) ρ t x = timeVarDrift sgn T t x ∧
      halfSkewMarginalPDF sgn ρ t x = (1 / 2) * timeVarTPD sgn T 0 t x ∧
      kolmogorovForwardUnitOp (halfSkewMarginalDrift sgn (fun _ ↦ 1) ρ)
        (halfSkewMarginalPDF sgn ρ) t x = 0 ∧
      kolmogorovForwardUnitOp (timeVarDrift sgn T) (timeVarTPD sgn T x₀) t x = 0 ∧
      timeVarTPD sgn T x₀ t x = extendedSkewNormalPDF x₀ (√t) (sgn * √(t / (T - t)))
        (sgn * x₀ / √T) x := by
  intro ρ; have hT := lt_trans ht0 htT; have hTt := sub_pos.mpr htT
  have hρ_pos : 0 < ρ t := sqrt_pos.mpr (div_pos ht0 hT)
  have hρ_deriv : HasDerivAt ρ ((2 * t)⁻¹ * ρ t) t := by
    have hdiv : HasDerivAt (fun s : ℝ ↦ s / T) (1 / T) t := by
      simpa only [one_div] using (hasDerivAt_id' t).div_const T
    refine (hdiv.sqrt (div_pos ht0 hT).ne').congr_deriv ?_
    dsimp only [ρ]; have hsq := sq_sqrt (div_nonneg ht0.le hT.le)
    field_simp [ht0.ne', hT.ne', hρ_pos.ne']; rw [hsq]; field_simp [hT.ne']
  have hpsi : 1 / 2 + t * deriv (fun s ↦ Real.log (ρ s)) t = 1 := by
    rw [(hρ_deriv.log hρ_pos.ne').deriv]; field_simp [ht0.ne', hρ_pos.ne']; ring
  have hρ_lt : |ρ t| < 1 := by
    dsimp only [ρ]; rw [abs_of_pos hρ_pos, sqrt_lt' one_pos, one_pow]; exact (div_lt_one hT).mpr htT
  have hα : ρ t / √(t * (1 - ρ t ^ 2)) = timeVarSkewness T t := by
    have h1ρ : 1 - ρ t ^ 2 = (T - t) / T := by
      dsimp only [ρ]; rw [sq_sqrt (div_nonneg ht0.le hT.le)]; field_simp [hT.ne']
    rw [h1ρ, timeVarSkewness_def]; dsimp only [ρ]
    rw [sqrt_div ht0.le, sqrt_mul ht0.le, sqrt_div hTt.le]
    field_simp [(sqrt_pos.mpr ht0).ne', (sqrt_pos.mpr hT).ne', (sqrt_pos.mpr hTt).ne']
  have hdrift : halfSkewMarginalDrift sgn (fun _ ↦ 1) ρ t x = timeVarDrift sgn T t x := by
    rw [halfSkewMarginalDrift_eq_extendedClassDrift hsgn (fun _ ↦ 1) ρ x, extendedClassDrift_def,
      mul_one, hα, timeVarDrift_def]
  have hpdf : halfSkewMarginalPDF sgn ρ t x = (1 / 2) * timeVarTPD sgn T 0 t x := by
    rw [halfSkewMarginalPDF_eq_half_extendedClassPDF hsgn ρ ht0 x, extendedClassPDF_def, hα,
      timeVarTPD_zero_eq_tailIntegral sgn T ht0 x,
      show (1 / (π * √t) : ℝ) = (π * √t)⁻¹ from one_div _]
  exact ⟨hpsi, hdrift, hpdf,
    halfSkewMarginalPDF_kfe_of_rhoprop hsgn (fun _ ↦ 1) ρ ht0 hρ_lt hρ_pos.ne' hρ_deriv hpsi.symm x,
    timeVarTPD_kfe hsgn ht0 htT x, timeVarTPD_eq_extendedSkewNormalPDF hsgn ht0 htT x⟩

end Prop2AndCor2HalfSpaceMarginal

/-! ### Verified v4 source discrepancy counterexamples and repairs (Sections 1–4) -/

section V4DiscrepanciesAndRepairs

private lemma integral_stdGaussianPDF_mul_stdGaussianCDF_affine (a b : ℝ) :
    ∫ z : ℝ, stdGaussianPDF z * stdGaussianCDF (a * z + b) =
      stdGaussianCDF (b / √(1 + a ^ 2)) := by
  have h1 := integral_extendedSkewNormalPDF_eq_one (ξ := 0) (ω := 1) (α := a)
    (τ := b / √(1 + a ^ 2)) one_pos
  have hpt : ∀ z : ℝ, extendedSkewNormalPDF 0 1 a (b / √(1 + a ^ 2)) z =
      (stdGaussianCDF (b / √(1 + a ^ 2)))⁻¹ *
        (stdGaussianPDF z * stdGaussianCDF (a * z + b)) := fun z ↦ by
    rw [extendedSkewNormalPDF_of_pos one_pos, sub_zero, div_one, div_one, one_mul,
      div_mul_cancel₀ b (sqrt_pos.mpr (by positivity : 0 < 1 + a ^ 2)).ne']; ring
  simp_rw [hpt, integral_const_mul] at h1
  exact ((inv_mul_eq_one₀ (stdGaussianCDF_pos _).ne').mp h1).symm

/-! #### v4 Section 1 (Eq. (2)) -/

/-- Literal extended skew-normal formula printed in v4 Section 1, Eq. (2). -/
@[expose] def literalEsknPDF (η x₀ x : ℝ) : ℝ :=
  stdGaussianPDF (x - x₀) *
    (stdGaussianCDF (η * x / √2) / stdGaussianCDF (η * x₀ / √(2 * (1 + η ^ 2))))

/-- Exact total mass of `literalEsknPDF`. -/
theorem integral_literalEsknPDF_eq (η x₀ : ℝ) :
    ∫ x : ℝ, literalEsknPDF η x₀ x =
      stdGaussianCDF (η * x₀ / √(2 + η ^ 2)) /
        stdGaussianCDF (η * x₀ / √(2 * (1 + η ^ 2))) := by
  have hpt : ∀ x : ℝ, literalEsknPDF η x₀ x =
      (stdGaussianCDF (η * x₀ / √(2 * (1 + η ^ 2))))⁻¹ *
        (stdGaussianPDF (x - x₀) * stdGaussianCDF ((η / √2) * (x - x₀) + η * x₀ / √2)) :=
    fun x ↦ by
      rw [literalEsknPDF, show (η / √2) * (x - x₀) + η * x₀ / √2 = η * x / √2 by ring]; ring
  simp_rw [hpt, integral_const_mul,
    integral_sub_right_eq_self (fun z ↦ stdGaussianPDF z *
      stdGaussianCDF ((η / √2) * z + η * x₀ / √2)) x₀,
    integral_stdGaussianPDF_mul_stdGaussianCDF_affine]
  have hrad : √(1 + (η / √2) ^ 2) = √(2 + η ^ 2) / √2 := by
    rw [div_pow, sq_sqrt zero_le_two, show 1 + η ^ 2 / 2 = (2 + η ^ 2) / 2 by ring,
      sqrt_div (by positivity : (0 : ℝ) ≤ 2 + η ^ 2)]
  rw [show (η * x₀ / √2) / √(1 + (η / √2) ^ 2) = η * x₀ / √(2 + η ^ 2) by
    rw [hrad]; field_simp [(sqrt_pos.mpr two_pos).ne',
      (sqrt_pos.mpr (by positivity : 0 < 2 + η ^ 2)).ne'], div_eq_inv_mul]; ring

/-- **v4 Section 1 (Eq. (2)) counterexample**: for $\eta \ne 0, x_0 \ne 0$,
$\int \mathrm{literalEsknPDF} \ne 1$. -/
theorem integral_literalEsknPDF_ne_one {η x₀ : ℝ} (hη : η ≠ 0) (hx₀ : x₀ ≠ 0) :
    ∫ x : ℝ, literalEsknPDF η x₀ x ≠ 1 := by
  rw [integral_literalEsknPDF_eq]
  have hinv := inv_strictAnti₀ (sqrt_pos.mpr (by positivity : 0 < 2 + η ^ 2))
    (sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_iff.mpr hη] : 2 + η ^ 2 < 2 * (1 + η ^ 2)))
  rcases lt_or_gt_of_ne (mul_ne_zero hη hx₀) with hneg | hpos
  · exact ((div_lt_one (stdGaussianCDF_pos _)).mpr (strictMono_stdGaussianCDF (by
      simpa only [div_eq_mul_inv] using mul_lt_mul_of_neg_left hinv hneg))).ne
  · exact ((one_lt_div (stdGaussianCDF_pos _)).mpr (strictMono_stdGaussianCDF (by
      simpa only [div_eq_mul_inv] using mul_lt_mul_of_pos_left hinv hpos))).ne'

/-- At $x_0 = 0$, `literalEsknPDF η 0 x` equals `SK(η / √2; x)` rather than `SK(η; x)`. -/
theorem literalEsknPDF_zero_ne_skewNormalPDF {η x : ℝ} (hη : η ≠ 0) (hx : x ≠ 0) :
    literalEsknPDF η 0 x = TauCeti.Probability.skewNormalPDFReal 0 1 (η / √2) x ∧
      literalEsknPDF η 0 x ≠ TauCeti.Probability.skewNormalPDFReal 0 1 η x := by
  have heq : literalEsknPDF η 0 x = TauCeti.Probability.skewNormalPDFReal 0 1 (η / √2) x := by
    rw [literalEsknPDF, sub_zero, mul_zero, zero_div, stdGaussianCDF_zero,
      TauCeti.Probability.skewNormalPDFReal_of_pos one_pos]
    simp only [sub_zero, div_one, ← stdGaussianPDF_def, ← stdGaussianCDF_def]; ring
  refine ⟨heq, ?_⟩
  rw [heq, TauCeti.Probability.skewNormalPDFReal_of_pos one_pos,
    TauCeti.Probability.skewNormalPDFReal_of_pos one_pos]
  simp only [sub_zero, div_one, ← stdGaussianPDF_def, ← stdGaussianCDF_def]
  intro h
  have hcdf : stdGaussianCDF (η / √2 * x) = stdGaussianCDF (η * x) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero (stdGaussianPDF_ne_zero x)) (by linear_combination h)
  have h1 : (√2)⁻¹ = 1 := mul_right_cancel₀ (mul_ne_zero hη hx)
    (by linear_combination strictMono_stdGaussianCDF.injective hcdf)
  have hsq := congrArg (· ^ 2) (by simpa only [inv_inv, inv_one] using congrArg (·⁻¹) h1)
  rw [sq_sqrt zero_le_two, one_pow] at hsq; norm_num at hsq

/-- Repaired Eq. (2) without spurious $\sqrt{2}$ equals `extendedSkewNormalPDF`
with mass $1$. -/
theorem repairedEsknPDF_eq_extendedSkewNormalPDF (η x₀ : ℝ) :
    (∀ x : ℝ, stdGaussianPDF (x - x₀) *
        (stdGaussianCDF (η * x) / stdGaussianCDF (η * x₀ / √(1 + η ^ 2))) =
      extendedSkewNormalPDF x₀ 1 η (η * x₀ / √(1 + η ^ 2)) x) ∧
      ∫ x : ℝ, stdGaussianPDF (x - x₀) *
        (stdGaussianCDF (η * x) / stdGaussianCDF (η * x₀ / √(1 + η ^ 2))) = 1 := by
  have hpt : ∀ x : ℝ, stdGaussianPDF (x - x₀) *
      (stdGaussianCDF (η * x) / stdGaussianCDF (η * x₀ / √(1 + η ^ 2))) =
      extendedSkewNormalPDF x₀ 1 η (η * x₀ / √(1 + η ^ 2)) x := fun x ↦ by
    rw [extendedSkewNormalPDF_of_pos one_pos, div_one, div_one, one_mul,
      div_mul_cancel₀ (η * x₀) (sqrt_pos.mpr (by positivity : 0 < 1 + η ^ 2)).ne']; ring
  exact ⟨hpt, by simp_rw [hpt]; exact integral_extendedSkewNormalPDF_eq_one one_pos⟩

/-! #### v4 Section 2 (Eqs. (15), (17), (18)) -/

/-- Literal transition density in v4 Section 2, Eq. (15), omitting $1/\sqrt{t}$. -/
@[expose] def literalTpdSkewPDF (sgn T x₀ t x : ℝ) : ℝ :=
  stdGaussianPDF ((x - x₀) / √t) *
    (stdGaussianCDF (sgn * x / √(T - t)) / stdGaussianCDF (sgn * x₀ / √T))

private lemma literalTpdSkewPDF_eq_sqrt_mul {sgn T t : ℝ} (ht0 : 0 < t) (x₀ x : ℝ) :
    literalTpdSkewPDF sgn T x₀ t x = √t * timeVarTPD sgn T x₀ t x := by
  rw [literalTpdSkewPDF, timeVarTPD_def,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one, Real.coe_toNNReal t ht0.le,
    ← stdGaussianPDF_def, timeVarDoobH_def, timeVarDoobH_def, timeVarSkewness_def,
    timeVarSkewness_def, sub_zero, show sgn * (1 / √(T - t)) * x = sgn * x / √(T - t) by ring,
    show sgn * (1 / √T) * x₀ = sgn * x₀ / √T by ring]
  field_simp [(sqrt_pos.mpr ht0).ne']

/-- **v4 Section 2 (Eq. (15)) counterexample**: omitting $1/\sqrt{t}$ gives mass
$\sqrt{t} \ne 1$ for $0 < t < T, t \ne 1$. -/
theorem integral_literalTpdSkewPDF_eq_sqrt {sgn T t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (x₀ : ℝ) :
    ∫ x : ℝ, literalTpdSkewPDF sgn T x₀ t x = √t ∧
      (t ≠ 1 → ∫ x : ℝ, literalTpdSkewPDF sgn T x₀ t x ≠ 1) := by
  have hint : ∫ x : ℝ, literalTpdSkewPDF sgn T x₀ t x = √t := by
    simp_rw [literalTpdSkewPDF_eq_sqrt_mul ht0 x₀]
    rw [integral_const_mul, integral_timeVarTPD_eq_one hsgn ht0 htT, mul_one]
  refine ⟨hint, fun ht1 h1 ↦ ht1 ?_⟩
  have hsq := congrArg (· ^ 2) (hint ▸ h1); rwa [sq_sqrt ht0.le, one_pow] at hsq

/-- Repaired Eq. (15) matches `timeVarTPD` and `extendedSkewNormalPDF`. -/
theorem repairedTpdSkewPDF_eq_timeVarTPD {sgn T t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (x₀ x : ℝ) :
    (1 / √t) * literalTpdSkewPDF sgn T x₀ t x = timeVarTPD sgn T x₀ t x ∧
      (1 / √t) * extendedSkewNormalPDF (sgn * x₀ / √t) 1 (√(t / (T - t)))
        ((√(t / (T - t)) * (sgn * x₀ / √t)) / √(1 + (√(t / (T - t))) ^ 2))
        (sgn * x / √t) = timeVarTPD sgn T x₀ t x := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hT := lt_trans ht0 htT; have hTt := sub_pos.mpr htT
  have hst := (sqrt_pos.mpr ht0).ne'; have hsT := (sqrt_pos.mpr hT).ne'
  have hsTt := (sqrt_pos.mpr hTt).ne'
  have h1 : (1 / √t) * literalTpdSkewPDF sgn T x₀ t x = timeVarTPD sgn T x₀ t x := by
    rw [literalTpdSkewPDF_eq_sqrt_mul ht0]; field_simp [hst]
  refine ⟨h1, ?_⟩
  have h1a : 1 + (√(t / (T - t))) ^ 2 = T / (T - t) := by
    rw [sq_sqrt (div_nonneg ht0.le hTt.le)]; field_simp [hTt.ne']; ring
  have htau : (√(t / (T - t)) * (sgn * x₀ / √t)) / √(1 + (√(t / (T - t))) ^ 2) =
      sgn * x₀ / √T := by
    rw [h1a, sqrt_div ht0.le, sqrt_div hT.le]; field_simp [hst, hsT, hsTt]
  have hpdf : stdGaussianPDF (sgn * x / √t - sgn * x₀ / √t) = stdGaussianPDF ((x - x₀) / √t) := by
    rw [stdGaussianPDF_eq, stdGaussianPDF_eq,
      show (sgn * x / √t - sgn * x₀ / √t) ^ 2 = ((x - x₀) / √t) ^ 2 by
        rw [show sgn * x / √t - sgn * x₀ / √t = sgn * ((x - x₀) / √t) by ring, mul_pow, hsgn2,
          one_mul]]
  have hnum : √(t / (T - t)) * (sgn * x / √t - sgn * x₀ / √t) +
      (sgn * x₀ / √T) * √(1 + (√(t / (T - t))) ^ 2) = sgn * x / √(T - t) := by
    rw [h1a, sqrt_div ht0.le, sqrt_div hT.le]; field_simp [hst, hsT, hsTt]; ring
  rw [extendedSkewNormalPDF_of_pos one_pos, div_one, div_one, one_mul, htau, hpdf, hnum, ← h1,
    literalTpdSkewPDF]

/-- **v4 Section 2 (Eq. (17)) counterexample**: $SK(t / \sqrt{T - t}; \pm x / \sqrt{t})$
integrates to $\sqrt{t} \ne 1$ and, scaled by $1/\sqrt{t}$, differs from `timeVarTPD`. -/
theorem literalMatchoPDF_ne_timeVarTPD {sgn T t x : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (ht1 : t ≠ 1) (hx : x ≠ 0) :
    (∫ y : ℝ, TauCeti.Probability.skewNormalPDFReal 0 1 (t / √(T - t)) (sgn * y / √t) = √t ∧
      ∫ y : ℝ, TauCeti.Probability.skewNormalPDFReal 0 1 (t / √(T - t)) (sgn * y / √t) ≠ 1) ∧
    (1 / √t) * TauCeti.Probability.skewNormalPDFReal 0 1 (t / √(T - t)) (sgn * x / √t) ≠
      timeVarTPD sgn T 0 t x := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsabs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hst := sqrt_pos.mpr ht0; have hTt := sub_pos.mpr htT
  have hchange : ∫ y : ℝ, TauCeti.Probability.skewNormalPDFReal 0 1 (t / √(T - t)) (sgn * y / √t) =
      √t := by
    let g := TauCeti.Probability.skewNormalPDFReal 0 1 (t / √(T - t))
    rw [show (fun y : ℝ ↦ g (sgn * y / √t)) = fun y ↦ g ((sgn / √t) * y) from
      funext fun y ↦ by ring_nf, Measure.integral_comp_mul_left g (sgn / √t), smul_eq_mul,
      TauCeti.Probability.integral_skewNormalPDFReal one_pos, mul_one, abs_inv, abs_div,
      abs_of_pos hst, hsabs, one_div, inv_inv]
  refine ⟨⟨hchange, fun h ↦ ht1 (by
      have := congrArg (· ^ 2) (hchange ▸ h); rwa [sq_sqrt ht0.le, one_pow] at this)⟩, ?_⟩
  rw [timeVarTPD_zero_eq_skewNormalPDF hsgn ht0 htT x,
    TauCeti.Probability.skewNormalPDFReal_of_pos one_pos,
    TauCeti.Probability.skewNormalPDFReal_of_pos hst]
  simp only [sub_zero, div_one, ← stdGaussianPDF_def, ← stdGaussianCDF_def]
  rw [show stdGaussianPDF (sgn * x / √t) = stdGaussianPDF (x / √t) by
    rw [stdGaussianPDF_eq, stdGaussianPDF_eq, show (sgn * x / √t) ^ 2 = (x / √t) ^ 2 by
      rw [show sgn * x / √t = sgn * (x / √t) by ring, mul_pow, hsgn2, one_mul]]]
  intro heq
  have hcdf : stdGaussianCDF (t / √(T - t) * (sgn * x / √t)) =
      stdGaussianCDF (sgn * √(t / (T - t)) * (x / √t)) :=
    mul_left_cancel₀ (mul_ne_zero (by positivity : (2 * (1 / √t)) ≠ 0)
      (stdGaussianPDF_ne_zero (x / √t))) (by linear_combination heq)
  have hne : sgn * x / √t ≠ 0 :=
    div_ne_zero (mul_ne_zero (by rcases hsgn with rfl | rfl <;> norm_num) hx) hst.ne'
  have hlin : t / √(T - t) = √(t / (T - t)) :=
    mul_right_cancel₀ hne (by linear_combination strictMono_stdGaussianCDF.injective hcdf)
  have hsq := congrArg (· ^ 2) hlin
  rw [div_pow, sq_sqrt hTt.le, sq_sqrt (div_nonneg ht0.le hTt.le)] at hsq
  have h2 : t ^ 2 = t :=
    mul_right_cancel₀ (inv_ne_zero hTt.ne') (by simpa [div_eq_mul_inv] using hsq)
  rcases mul_eq_zero.mp (by linarith : t * (t - 1) = 0) with h0 | h1
  · exact ht0.ne' h0
  · exact ht1 (sub_eq_zero.mp h1)

/-- **v4 Section 2 (Eq. (18))**: `timeVarTPD` is not translation-invariant for
$x_0 \ne 0, 0 < t < T$. -/
theorem timeVarTPD_non_translation_invariant {sgn T x₀ t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hx₀ : x₀ ≠ 0) (ht0 : 0 < t) (htT : t < T) :
    timeVarTPD sgn T x₀ t x₀ ≠ timeVarTPD sgn T 0 t 0 := by
  have hT := lt_trans ht0 htT; have hTt := sub_pos.mpr htT
  rw [timeVarTPD_def, timeVarTPD_def, gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [sub_self, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, exp_zero, mul_one, timeVarDoobH_def, timeVarSkewness_def, mul_zero,
    stdGaussianCDF_zero]
  rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_one]
  intro heq
  have hpref_ne : (√(2 * π * (t.toNNReal : ℝ)))⁻¹ ≠ 0 := by
    rw [Real.coe_toNNReal t ht0.le]; exact inv_ne_zero (sqrt_pos.mpr (by positivity)).ne'
  have hdiv1 : stdGaussianCDF (sgn * (1 / √(T - t)) * x₀) /
      stdGaussianCDF (sgn * (1 / √T) * x₀) = 1 :=
    mul_left_cancel₀ hpref_ne (by linear_combination heq)
  have hcdf_eq := (div_eq_one_iff_eq (stdGaussianCDF_ne_zero _)).mp hdiv1
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsqrt_eq : 1 / √(T - t) = 1 / √T := mul_right_cancel₀ hx₀ (mul_left_cancel₀ hsgn_ne
    (by linear_combination strictMono_stdGaussianCDF.injective hcdf_eq))
  have hsq2 := congrArg (· ^ 2) (by simpa only [one_div, inv_inj] using hsqrt_eq)
  rw [sq_sqrt hTt.le, sq_sqrt hT.le] at hsq2; linarith

/-! #### v4 Section 3.1 (Eqs. (19), (23), (22)) -/

/-- Literal centered binormal formula printed in v4 Section 3.1, Eq. (19). -/
@[expose] def literalBingauPDF (σ₁ σ₂ ρ x y : ℝ) : ℝ :=
  (2 * π * σ₁ * σ₂ * √(1 - ρ ^ 2))⁻¹ *
    rexp (-((x / σ₁) ^ 2 + 2 * ρ * (x / σ₁) * (y / σ₂) - (y / σ₂) ^ 2) / (2 * (1 - ρ ^ 2)))

private lemma not_integrable_of_uniform_lower_bound_Ioo {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ y : ℝ, c ≤ f y) : ¬ Integrable f volume := by
  intro hint; obtain ⟨n, hn⟩ := exists_nat_gt ((∫ y : ℝ, f y) / c)
  have hcn : ∫ y : ℝ, f y < c * (n : ℝ) := by
    have := mul_lt_mul_of_pos_left hn hc; rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hmono : c * (n : ℝ) ≤ ∫ y : ℝ, f y := calc
    c * (n : ℝ) = ∫ _ in Ioo (0 : ℝ) n, c := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero,
        max_eq_left (Nat.cast_nonneg n), mul_comm]
    _ ≤ ∫ y in Ioo (0 : ℝ) n, f y := setIntegral_mono_on
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hint.integrableOn measurableSet_Ioo
        fun y _ ↦ hf y
    _ ≤ ∫ y : ℝ, f y := setIntegral_le_integral hint (ae_of_all _ fun y ↦ hc.le.trans (hf y))
  linarith

/-- **v4 Section 3.1 (Eq. (19)) counterexample**: `literalBingauPDF` is not integrable in
$y$ or on $\mathbb{R}^2$. -/
theorem not_integrable_literalBingauPDF {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) :
    ¬ Integrable (fun y : ℝ ↦ literalBingauPDF σ₁ σ₂ ρ 0 y) volume ∧
      ¬ Integrable (fun p : ℝ × ℝ ↦ literalBingauPDF σ₁ σ₂ ρ p.1 p.2) volume := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [(abs_lt.mp hρ).1, (abs_lt.mp hρ).2]
  set c : ℝ := (2 * π * σ₁ * σ₂ * √(1 - ρ ^ 2))⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  constructor
  · refine not_integrable_of_uniform_lower_bound_Ioo hc fun y ↦ ?_
    rw [literalBingauPDF, zero_div]
    have hexp : 0 ≤ -(0 ^ 2 + 2 * ρ * 0 * (y / σ₂) - (y / σ₂) ^ 2) / (2 * (1 - ρ ^ 2)) := by
      rw [show -(0 ^ 2 + 2 * ρ * 0 * (y / σ₂) - (y / σ₂) ^ 2) = (y / σ₂) ^ 2 by ring]; positivity
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_exp hexp) hc.le
  · intro hint; set c₀ : ℝ := c * rexp (-(1 + ρ ^ 2) / (2 * (1 - ρ ^ 2)))
    have hc₀ : 0 < c₀ := mul_pos hc (exp_pos _)
    obtain ⟨n, hn⟩ := exists_nat_gt ((∫ p : ℝ × ℝ, literalBingauPDF σ₁ σ₂ ρ p.1 p.2) / (c₀ * σ₁))
    have hcn : ∫ p : ℝ × ℝ, literalBingauPDF σ₁ σ₂ ρ p.1 p.2 < c₀ * σ₁ * (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hn (mul_pos hc₀ hσ₁)
      rwa [mul_div_cancel₀ _ (mul_pos hc₀ hσ₁).ne'] at this
    let S : Set (ℝ × ℝ) := Ioo 0 σ₁ ×ˢ Ioo 0 (n : ℝ)
    have hS_vol : (volume.prod volume).real S = σ₁ * (n : ℝ) := by
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, Real.volume_real_Ioo, Real.volume_real_Ioo, sub_zero, sub_zero,
        max_eq_left hσ₁.le, max_eq_left (Nat.cast_nonneg n)]
    have hS_ne_top : (volume.prod volume) S ≠ ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
    have hmono : c₀ * σ₁ * (n : ℝ) ≤ ∫ p : ℝ × ℝ, literalBingauPDF σ₁ σ₂ ρ p.1 p.2 := calc
      c₀ * σ₁ * (n : ℝ) = ∫ _ in S, c₀ := by
        change c₀ * σ₁ * (n : ℝ) = ∫ _ in S, c₀ ∂(volume.prod volume)
        rw [setIntegral_const, smul_eq_mul, hS_vol]; ring
      _ ≤ ∫ p in S, literalBingauPDF σ₁ σ₂ ρ p.1 p.2 := by
        refine setIntegral_mono_on (integrableOn_const (hs := hS_ne_top)) hint.integrableOn
          (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_
        have hsq : (p.1 / σ₁) ^ 2 ≤ 1 := by
          have := (div_le_one hσ₁).mpr hp.1.2.le; have := div_nonneg hp.1.1.le hσ₁.le; nlinarith
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (div_le_div_of_nonneg_right ?_
          (by positivity))) hc.le
        nlinarith [sq_nonneg (p.2 / σ₂ - ρ * (p.1 / σ₁))]
      _ ≤ ∫ p : ℝ × ℝ, literalBingauPDF σ₁ σ₂ ρ p.1 p.2 :=
        setIntegral_le_integral hint (ae_of_all _ fun p ↦ mul_nonneg hc.le (exp_pos _).le)
    linarith

/-- Literal bivariate Gaussian density printed in v4 Section 3.1, Eq. (23). -/
@[expose] def literalBinPDF (t σ₂ ρ x₀ y₀ x y : ℝ) : ℝ :=
  (2 * π * t * σ₂ * √(1 - ρ ^ 2))⁻¹ *
    rexp (-((x - x₀) ^ 2 / (2 * t) + 2 * ρ * (x - x₀ / √t) * ((y - y₀) / σ₂) -
      (y - y₀) ^ 2 / σ₂ ^ 2) / (2 * (1 - ρ ^ 2)))

/-- **v4 Section 3.1 (Eq. (23)) counterexample**: `literalBinPDF` is not integrable in $y$. -/
theorem not_integrable_literalBinPDF {t σ₂ ρ : ℝ} (ht : 0 < t) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (x₀ y₀ x : ℝ) :
    ¬ Integrable (fun y : ℝ ↦ literalBinPDF t σ₂ ρ x₀ y₀ x y) volume := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [(abs_lt.mp hρ).1, (abs_lt.mp hρ).2]
  set c : ℝ := (2 * π * t * σ₂ * √(1 - ρ ^ 2))⁻¹
  let b : ℝ := ρ * (x - x₀ / √t)
  let cₓ : ℝ := c * rexp (-(b ^ 2 + (x - x₀) ^ 2 / (2 * t)) / (2 * (1 - ρ ^ 2)))
  refine not_integrable_of_uniform_lower_bound_Ioo (c := cₓ)
    (mul_pos (inv_pos.mpr (by positivity)) (exp_pos _)) fun y ↦ ?_
  have hid : -((x - x₀) ^ 2 / (2 * t) + 2 * ρ * (x - x₀ / √t) * ((y - y₀) / σ₂) -
        (y - y₀) ^ 2 / σ₂ ^ 2) =
      -(b ^ 2 + (x - x₀) ^ 2 / (2 * t)) + ((y - y₀) / σ₂ - b) ^ 2 := by dsimp only [b]; ring
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    rw [hid]; exact div_le_div_of_nonneg_right (by linarith [sq_nonneg ((y - y₀) / σ₂ - b)])
      (by positivity))) (inv_pos.mpr (by positivity)).le

/-- Repaired bivariate Gaussian normalization: `bivariateGaussianPDF t ρ` integrates to $1$. -/
theorem integral_bivariateGaussianPDF_eq_one {t ρ : ℝ} (ht : 0 < t) (hρ : |ρ| < 1) :
    ∫ x : ℝ, ∫ y : ℝ, bivariateGaussianPDF t ρ x y = 1 := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [(abs_lt.mp hρ).1, (abs_lt.mp hρ).2]
  let v : ℝ≥0 := t.toNNReal
  have hv : v ≠ 0 := by rw [← NNReal.coe_ne_zero, Real.coe_toNNReal t ht.le]; exact ht.ne'
  let w : ℝ≥0 := NNReal.mk (t * (1 - ρ ^ 2)) (mul_nonneg ht.le h1ρ.le)
  have hw : w ≠ 0 := by rw [← NNReal.coe_ne_zero]; exact (mul_pos ht h1ρ).ne'
  have hsplit : ∀ x y : ℝ,
      bivariateGaussianPDF t ρ x y = gaussianPDFReal 0 v x * gaussianPDFReal (ρ * x) w y := by
    intro x y; rw [bivariateGaussianPDF_def, gaussianPDFReal_def, gaussianPDFReal_def]
    dsimp only; rw [sub_zero, show (v : ℝ) = t from Real.coe_toNNReal t ht.le]
    have hpref : (2 * π * t * √(1 - ρ ^ 2))⁻¹ = (√(2 * π * t))⁻¹ * (√(2 * π * (w : ℝ)))⁻¹ := by
      change _ = (√(2 * π * t))⁻¹ * (√(2 * π * (t * (1 - ρ ^ 2))))⁻¹
      rw [show 2 * π * (t * (1 - ρ ^ 2)) = (2 * π * t) * (1 - ρ ^ 2) by ring,
        sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π * t), ← mul_inv,
        ← mul_assoc (√(2 * π * t)), ← sq, sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π * t)]
    have hexp : -(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * t * (1 - ρ ^ 2)) =
        -(x ^ 2 / (2 * t)) + -((y - ρ * x) ^ 2 / (2 * (w : ℝ))) := by
      change _ = -(x ^ 2 / (2 * t)) + -((y - ρ * x) ^ 2 / (2 * (t * (1 - ρ ^ 2))))
      field_simp [ht.ne', h1ρ.ne']; ring
    rw [hpref, hexp, exp_add]; ring
  simp_rw [hsplit, integral_const_mul, integral_gaussianPDFReal_eq_one _ hw, mul_one]
  exact integral_gaussianPDFReal_eq_one 0 hv

/-- **Repaired correlation formula for v4 Section 3.1 (Eqs. (21)–(22))**:
$\rho^2(t) = a(t) / (a(t) + b(t))$ for $Y_t = \sqrt{a(t)} W_{1,t} + \sqrt{b(t)} W_{2,t}$. -/
theorem dynamicCorrelatedBM_moments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (t : ℝ≥0) (ht : 0 < t) (hind : IndepFun (W₁ t) (W₂ t) P)
    {a b : ℝ → ℝ} (ha : 0 ≤ a (t : ℝ)) (hb : 0 ≤ b (t : ℝ)) (hab : 0 < a (t : ℝ) + b (t : ℝ)) :
    let Y := fun ω ↦ √(a (t : ℝ)) * W₁ t ω + √(b (t : ℝ)) * W₂ t ω
    Var[W₁ t; P] = t ∧ Var[Y; P] = (t : ℝ) * (a (t : ℝ) + b (t : ℝ)) ∧
      cov[W₁ t, Y; P] = √(a (t : ℝ)) * t ∧
      (cov[W₁ t, Y; P] / √(Var[W₁ t; P] * Var[Y; P])) ^ 2 =
        a (t : ℝ) / (a (t : ℝ) + b (t : ℝ)) := by
  intro Y; have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  have hg₁ := hW₁.isGaussianProcess.hasGaussianLaw_eval t
  have hg₂ := hW₂.isGaussianProcess.hasGaussianLaw_eval t
  have hvar1 : Var[W₁ t; P] = t := by rw [(hW₁.hasLaw_eval t).variance_eq, variance_id_gaussianReal]
  have hvar2 : Var[W₂ t; P] = t := by rw [(hW₂.hasLaw_eval t).variance_eq, variance_id_gaussianReal]
  have hcov0 : cov[W₁ t, W₂ t; P] = 0 := hind.covariance_eq_zero hg₁.memLp_two hg₂.memLp_two
  have hcov_symm : cov[W₂ t, W₁ t; P] = 0 := covariance_comm (W₁ t) (W₂ t) ▸ hcov0
  have hcovY : cov[W₁ t, Y; P] = √(a (t : ℝ)) * t := by
    change cov[W₁ t, (fun ω ↦ √(a (t : ℝ)) * W₁ t ω) + (fun ω ↦ √(b (t : ℝ)) * W₂ t ω); P] = _
    rw [covariance_add_right hg₁.memLp_two (hg₁.memLp_two.const_mul _) (hg₂.memLp_two.const_mul _),
      covariance_const_mul_right, covariance_const_mul_right, covariance_self (hW₁.aemeasurable t),
      hvar1, hcov0]; ring
  have hvarY : Var[Y; P] = (t : ℝ) * (a (t : ℝ) + b (t : ℝ)) := by
    have hm1 := hg₁.memLp_two.const_mul (√(a (t : ℝ)))
    have hm2 := hg₂.memLp_two.const_mul (√(b (t : ℝ)))
    change Var[(fun ω ↦ √(a (t : ℝ)) * W₁ t ω) + (fun ω ↦ √(b (t : ℝ)) * W₂ t ω); P] = _
    rw [← covariance_self (hm1.aestronglyMeasurable.add hm2.aestronglyMeasurable).aemeasurable,
      covariance_add_left hm1 hm2 (hm1.add hm2), covariance_add_right hm1 hm1 hm2,
      covariance_add_right hm2 hm1 hm2, covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
      covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (hW₁.aemeasurable t), covariance_self (hW₂.aemeasurable t),
      hvar1, hvar2, hcov0, hcov_symm]
    simp only [mul_zero, zero_add, add_zero]
    rw [← mul_assoc, ← mul_assoc, mul_self_sqrt ha, mul_self_sqrt hb]; ring
  refine ⟨hvar1, hvarY, hcovY, ?_⟩
  rw [hcovY, hvar1, hvarY, div_pow, mul_pow, sq_sqrt ha,
    sq_sqrt (mul_nonneg t.coe_nonneg (mul_nonneg t.coe_nonneg hab.le))]
  field_simp [(NNReal.coe_pos.mpr ht).ne', hab.ne']

/-- **v4 Section 3.1 (Eq. (22)) counterexample**: for $a = b \equiv 1, t = 2$,
$\rho^2(2) = 1/2 \ne 2 = a(2) t$ (and $a(2) t > 1$). -/
theorem ndef_squared_corr_ne :
    (1 : ℝ) / ((1 : ℝ) + 1) ≠ (1 : ℝ) * 2 ∧ (1 : ℝ) < (1 : ℝ) * 2 := by norm_num

/-! #### v4 Section 3.2, Proposition 3 (Eqs. (27)–(29)) -/

/-- Literal $T_{[a_\downarrow]}(x) = 2\phi(x) / (1 - \mathrm{Erf}(a_\downarrow / \sqrt{2}))$
from Eq. (27). -/
@[expose] def literalTruncaIoi (a x : ℝ) : ℝ :=
  2 * stdGaussianPDF x / (1 - TauCeti.Real.erf (a / √2))

/-- Literal $T_{[a_\uparrow]}(x) = -2\phi(x) / (1 - \mathrm{Erf}(a_\uparrow / \sqrt{2}))$
from Eq. (27). -/
@[expose] def literalTruncaIic (a x : ℝ) : ℝ :=
  -(2 * stdGaussianPDF x / (1 - TauCeti.Real.erf (a / √2)))

/-- **v4 Section 3.2 (Eq. (27)) counterexample (tail probabilities vs. Mills ratios)**. -/
theorem literalTrunca_ne_prob :
    (∫ z in Set.Ioi (0 : ℝ), stdGaussianPDF z = 1 / 2 ∧
      literalTruncaIoi 0 0 = √(2 / π) ∧
      ∫ z in Set.Ioi (0 : ℝ), stdGaussianPDF z ≠ literalTruncaIoi 0 0) ∧
    (∫ z in Set.Iic (0 : ℝ), stdGaussianPDF z = 1 / 2 ∧
      literalTruncaIic 0 0 = -√(2 / π) ∧
      ∫ z in Set.Iic (0 : ℝ), stdGaussianPDF z ≠ literalTruncaIic 0 0) := by
  have hIic : ∫ z in Set.Iic (0 : ℝ), stdGaussianPDF z = 1 / 2 := by
    rw [← stdGaussianCDF_eq_integral_Iic, stdGaussianCDF_zero]
  have hIoi : ∫ z in Set.Ioi (0 : ℝ), stdGaussianPDF z = 1 / 2 := by
    have h := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic integrable_stdGaussianPDF
    rw [compl_Iic, hIic, integral_stdGaussianPDF] at h; linarith
  have hv_ioi : literalTruncaIoi 0 0 = √(2 / π) := by
    rw [literalTruncaIoi, zero_div, TauCeti.Real.erf_zero, sub_zero, div_one, stdGaussianPDF_zero,
      sqrt_div zero_le_two, sqrt_mul zero_le_two π]
    field_simp [(sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr pi_pos).ne']; rw [sq_sqrt zero_le_two]
  have hv_iic : literalTruncaIic 0 0 = -√(2 / π) := by
    rw [literalTruncaIic, ← literalTruncaIoi, hv_ioi]
  have hlt : (1 / 2 : ℝ) < √(2 / π) := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), sqrt_lt_sqrt_iff_of_pos (div_pos two_pos pi_pos),
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, div_lt_div_iff₀ four_pos pi_pos]
    linarith [pi_lt_four]
  exact ⟨⟨hIoi, hv_ioi, by rw [hIoi, hv_ioi]; exact hlt.ne⟩,
    ⟨hIic, hv_iic, by rw [hIic, hv_iic]; linarith⟩⟩

/-- **v4 Section 3.2 (Eq. (27)) counterexample (lower-branch denominator)**: at $a = x = 1$,
`literalTruncaIic 1 1 = -r(-1) ≠ -r(1) = E[Z | Z ≤ 1]`. -/
theorem literalTruncaIic_ne_inverseMillsRatio :
    literalTruncaIic 1 1 = -inverseMillsRatio (-1) ∧
      (∫ z in Set.Iic (1 : ℝ), z * stdGaussianPDF z) / stdGaussianCDF 1 =
        -inverseMillsRatio 1 ∧
      literalTruncaIic 1 1 ≠
        (∫ z in Set.Iic (1 : ℝ), z * stdGaussianPDF z) / stdGaussianCDF 1 := by
  have h1 : literalTruncaIic 1 1 = -inverseMillsRatio (-1) := by
    rw [literalTruncaIic, inverseMillsRatio_def, stdGaussianPDF_neg,
      stdGaussianCDF_eq_one_add_erf_div_two, neg_div, TauCeti.Real.erf_neg, ← sub_eq_add_neg]
    have hne : 1 - TauCeti.Real.erf (1 / √2) ≠ 0 := by linarith [TauCeti.Real.erf_lt_one (1 / √2)]
    rw [one_div] at hne ⊢; field_simp [hne]
  have h2 : (∫ z in Set.Iic (1 : ℝ), z * stdGaussianPDF z) / stdGaussianCDF 1 =
      -inverseMillsRatio 1 := by
    have h := setIntegral_id_mul_gaussianPDFReal_Iic_div_cdf 0 one_ne_zero 1
    simp only [NNReal.coe_one, sqrt_one, div_one, sub_zero, zero_sub, one_mul] at h
    simp_rw [← stdGaussianPDF_def, ← stdGaussianCDF_def] at h; exact h
  exact ⟨h1, h2, by
    rw [h1, h2]; exact (neg_lt_neg (strictAnti_inverseMillsRatio (by norm_num : (-1 : ℝ) < 1))).ne⟩

private lemma hasDerivAt_erf_div_sqrt_two (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ TauCeti.Real.erf (y / √2)) (2 * stdGaussianPDF x) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ y / √2) (√2)⁻¹ x := by
    simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).mul_const (√2)⁻¹
  refine ((TauCeti.Real.hasDerivAt_erf (x / √2)).comp x harg).congr_deriv ?_
  rw [stdGaussianPDF_eq, div_pow, sq_sqrt zero_le_two, sqrt_mul zero_le_two π]
  field_simp [(sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr pi_pos).ne']

/-- **v4 Section 3.2 (Eq. (28)) counterexample**: the RHS of Eq. (28) carries
an extraneous $\sqrt{2}$ relative to its LHS on both branches for every $x \in \mathbb{R}$. -/
theorem literalFormality_ne_lhs (x : ℝ) :
    (literalTruncaIoi (-x) x = inverseMillsRatio x ∧
      √2 * deriv (fun y ↦ Real.log (1 + TauCeti.Real.erf (y / √2))) x =
        √2 * inverseMillsRatio x ∧
      literalTruncaIoi (-x) x ≠
        √2 * deriv (fun y ↦ Real.log (1 + TauCeti.Real.erf (y / √2))) x) ∧
    (literalTruncaIic x x = -inverseMillsRatio (-x) ∧
      √2 * deriv (fun y ↦ Real.log (1 - TauCeti.Real.erf (y / √2))) x =
        -(√2 * inverseMillsRatio (-x)) ∧
      literalTruncaIic x x ≠
        √2 * deriv (fun y ↦ Real.log (1 - TauCeti.Real.erf (y / √2))) x) := by
  have hpos1 : 0 < 1 + TauCeti.Real.erf (x / √2) := by
    linarith [TauCeti.Real.neg_one_lt_erf (x / √2)]
  have hpos2 : 0 < 1 - TauCeti.Real.erf (x / √2) := by linarith [TauCeti.Real.erf_lt_one (x / √2)]
  rw [div_eq_mul_inv] at hpos1 hpos2
  have hd_sub : HasDerivAt (fun y : ℝ ↦ 1 -
    TauCeti.Real.erf (y / √2)) (-(2 * stdGaussianPDF x)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_erf_div_sqrt_two x)).congr_deriv (by ring)
  have hl1 : literalTruncaIoi (-x) x = inverseMillsRatio x := by
    rw [literalTruncaIoi, neg_div, TauCeti.Real.erf_neg, sub_neg_eq_add, inverseMillsRatio_def,
      stdGaussianCDF_eq_one_add_erf_div_two, div_eq_mul_inv]; field_simp [hpos1.ne']
  have hr1 : √2 * deriv (fun y ↦ Real.log (1 + TauCeti.Real.erf (y / √2))) x =
      √2 * inverseMillsRatio x := by
    rw [(((hasDerivAt_erf_div_sqrt_two x).const_add 1).log hpos1.ne').deriv, inverseMillsRatio_def,
      stdGaussianCDF_eq_one_add_erf_div_two, div_eq_mul_inv]; field_simp [hpos1.ne']
  have hl2 : literalTruncaIic x x = -inverseMillsRatio (-x) := by
    rw [literalTruncaIic, inverseMillsRatio_def, stdGaussianPDF_neg,
      stdGaussianCDF_eq_one_add_erf_div_two, show -x / √2 = -(x / √2) by ring, TauCeti.Real.erf_neg,
      div_eq_mul_inv]; field_simp [hpos2.ne']; ring
  have hr2 : √2 * deriv (fun y ↦ Real.log (1 - TauCeti.Real.erf (y / √2))) x =
      -(√2 * inverseMillsRatio (-x)) := by
    rw [(hd_sub.log hpos2.ne').deriv, inverseMillsRatio_def, stdGaussianPDF_neg,
      stdGaussianCDF_eq_one_add_erf_div_two, show -x / √2 = -(x / √2) by ring, TauCeti.Real.erf_neg,
      div_eq_mul_inv]; field_simp [hpos2.ne']; ring
  have hsq2_gt : 1 < √2 := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one one_lt_two
  exact ⟨⟨hl1, hr1, by rw [hl1, hr1]; exact (lt_mul_of_one_lt_left (inverseMillsRatio_pos x)
      hsq2_gt).ne⟩,
    ⟨hl2, hr2, by rw [hl2, hr2]; exact (neg_lt_neg (lt_mul_of_one_lt_left
      (inverseMillsRatio_pos (-x)) hsq2_gt)).ne'⟩⟩

/-- **v4 Section 3.2 (Eq. (29)) counterexample**: Proposition 3 swaps branches and
omits $\sqrt{2}\,Z(t)$ (verified at $\psi \equiv 1, Z \equiv 1, t = 1, x = 0$). -/
theorem literalFormalTrunca_counterexamples :
    (1 : ℝ) * literalTruncaIoi (-1 * 0) 0 ≠
        extendedClassDrift (-1) (fun _ ↦ 1) (fun _ ↦ √2) 1 0 ∧
      (1 : ℝ) * literalTruncaIic (1 * 0) 0 ≠
        extendedClassDrift 1 (fun _ ↦ 1) (fun _ ↦ √2) 1 0 ∧
      (1 : ℝ) * ((∫ z in Set.Ioi (-(1 * 0 : ℝ)), z * stdGaussianPDF z) /
          (1 - stdGaussianCDF (-(1 * 0)))) ≠
        extendedClassDrift 1 (fun _ ↦ 1) (fun _ ↦ √2) 1 0 := by
  have hr0 := inverseMillsRatio_pos 0
  have h1 : (1 : ℝ) * literalTruncaIoi (-1 * 0) 0 = inverseMillsRatio 0 := by
    rw [one_mul, neg_mul, mul_zero, neg_zero, literalTruncaIoi, zero_div, TauCeti.Real.erf_zero,
      sub_zero, div_one, inverseMillsRatio_def, stdGaussianCDF_zero]; ring
  have h2 : (1 : ℝ) * literalTruncaIic (1 * 0) 0 = -inverseMillsRatio 0 := by
    rw [one_mul, mul_zero, literalTruncaIic, zero_div, TauCeti.Real.erf_zero, sub_zero, div_one,
      inverseMillsRatio_def, stdGaussianCDF_zero]; ring
  have h3 : (1 : ℝ) * ((∫ z in Set.Ioi (-(1 * 0 : ℝ)), z * stdGaussianPDF z) /
      (1 - stdGaussianCDF (-(1 * 0)))) = inverseMillsRatio 0 := by
    simpa only [one_mul, neg_mul, mul_zero, neg_zero] using
      (inverseMillsRatio_eq_stdTruncatedGaussian_Ioi 1 0).symm
  have hm : extendedClassDrift (-1) (fun _ ↦ 1) (fun _ ↦ √2) 1 0 =
      -(√2 * inverseMillsRatio 0) := by
    rw [extendedClassDrift_def]; simp only [mul_one, neg_one_mul, mul_zero]; ring
  have hp : extendedClassDrift 1 (fun _ ↦ 1) (fun _ ↦ √2) 1 0 = √2 * inverseMillsRatio 0 := by
    rw [extendedClassDrift_def]; simp only [one_mul, mul_zero]
  have hsq2_gt : 1 < √2 := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one one_lt_two
  exact ⟨by rw [h1, hm]; nlinarith, by rw [h2, hp]; nlinarith,
    by rw [h3, hp]; exact (lt_mul_of_one_lt_left hr0 hsq2_gt).ne⟩

/-- **Repaired v4 Proposition 3 (upper branch)**:
$f^+_\psi(x, t) = \psi(t)\,\sqrt{2}\,Z(t)\,\mathbb{E}[\tilde{Z} \mid \tilde{Z} >
-\sqrt{2}\,Z(t)\,x]$. -/
theorem halfSkewMarginalDrift_eq_stdTruncatedGaussian_Ioi (ψ ρ : ℝ → ℝ) (t x : ℝ) :
    halfSkewMarginalDrift 1 ψ ρ t x =
      ψ t * (√2 * halfSkewZ ρ t) *
        ((∫ z in Set.Ioi (-(√2 * halfSkewZ ρ t * x)), z * stdGaussianPDF z) /
          (1 - stdGaussianCDF (-(√2 * halfSkewZ ρ t * x)))) := by
  rw [halfSkewMarginalDrift_eq_extendedClassDrift (Or.inl rfl) ψ ρ x,
    extendedClassDrift_eq_stdTruncatedGaussian_Ioi, one_mul, mul_one, ← sqrt_two_mul_halfSkewZ ρ t]

/-- **Repaired v4 Proposition 3 (lower branch)**:
$f^-_\psi(x, t) = \psi(t)\,\sqrt{2}\,Z(t)\,\mathbb{E}[\tilde{Z} \mid \tilde{Z} \le
-\sqrt{2}\,Z(t)\,x]$. -/
theorem halfSkewMarginalDrift_eq_stdTruncatedGaussian_Iic (ψ ρ : ℝ → ℝ) (t x : ℝ) :
    halfSkewMarginalDrift (-1) ψ ρ t x =
      ψ t * (√2 * halfSkewZ ρ t) *
        ((∫ z in Set.Iic (-(√2 * halfSkewZ ρ t * x)), z * stdGaussianPDF z) /
          stdGaussianCDF (-(√2 * halfSkewZ ρ t * x))) := by
  rw [halfSkewMarginalDrift_eq_extendedClassDrift (Or.inr rfl) ψ ρ x,
    extendedClassDrift_eq_stdTruncatedGaussian_Iic, ← sqrt_two_mul_halfSkewZ ρ t]
  simp only [mul_neg, neg_mul, one_mul, mul_one, neg_neg]

/-! #### v4 Section 4.2, Corollary 4 (Eq. (33)) -/

/-- Literal OU-skew-noise marginal density printed in v4 Section 4.2, Corollary 4
(Eq. (33)), retaining the spurious $e^{-4\lambda t}$ inside the radical. -/
@[expose] def ouNoiseLiteralMargo1PDF (lam T x₀ t x : ℝ) : ℝ :=
  let r := (1 - rexp (-2 * lam * t)) / (2 * lam)
  let s := (1 - rexp (-lam * t)) / lam
  (rexp (-(x - x₀ * rexp (-lam * t)) ^ 2 / (2 * r)) / √(2 * π * r)) *
    (1 + TauCeti.Real.erf
      (s * (x - x₀ * rexp (-lam * t)) / √(2 * (r ^ 2 * T - r * s ^ 2 * rexp (-4 * lam * t)))))

private lemma ouNoiseMargo1_det_eq {lam T t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (htT : t < T) :
    ouSkewVarPlus lam t * (T * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2) =
        rexp (4 * lam * t) * ((ouVarMinus lam t) ^ 2 * T - ouVarMinus lam t *
          (ouNoiseCov lam t) ^ 2) ∧
      0 < (ouVarMinus lam t) ^ 2 * T - ouVarMinus lam t * (ouNoiseCov lam t) ^ 2 := by
  have he2 : rexp (lam * t) ^ 2 = rexp (2 * lam * t) := by rw [← exp_nat_mul]; congr 1; ring
  have he4 : rexp (2 * lam * t) * rexp (2 * lam * t) = rexp (4 * lam * t) := by
    rw [← exp_add]; congr 1; ring
  have hprod : ouSkewVarPlus lam t * (T * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2) =
      rexp (4 * lam * t) *
        ((ouVarMinus lam t) ^ 2 * T - ouVarMinus lam t * (ouNoiseCov lam t) ^ 2) := by
    rw [ouSkewVarPlus_eq_exp_mul_ouVarMinus, show ouNoiseH lam t = -(-ouNoiseH lam t) by ring,
      neg_sq, show -ouNoiseH lam t = rexp (lam * t) * ouNoiseCov lam t by
        rw [ouNoiseCov_eq_exp_mul_neg_ouNoiseH, ← mul_assoc,
          show rexp (lam * t) * rexp (-lam * t) = 1 by
            rw [← exp_add, show lam * t + -lam * t = 0 by ring, exp_zero], one_mul],
      mul_pow, he2]
    linear_combination (T * ouVarMinus lam t ^ 2 - ouVarMinus lam t * ouNoiseCov lam t ^ 2) * he4
  exact ⟨hprod, pos_of_mul_pos_right (hprod ▸ mul_pos (ouSkewVarPlus_pos hlam ht)
    (mul_ouSkewVarPlus_sub_ouNoiseH_sq_pos hlam ht htT)) (exp_pos _).le⟩

/-- **Repaired v4 Section 4.2, Corollary 4 (Eq. (33))**: removing $e^{-4\lambda t}$ recovers
`ouNoiseMarginalPDF` and the `ouNoiseJointPDF` integral. -/
theorem ouNoiseRepairedMargo1PDF_eq_ouNoiseMarginalPDF {lam T x₀ t x : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) (htT : t < T) :
    let r := (1 - rexp (-2 * lam * t)) / (2 * lam)
    let s := (1 - rexp (-lam * t)) / lam
    let sTilde := (rexp (lam * t) - 1) / lam
    (rexp (-(x - x₀ * rexp (-lam * t)) ^ 2 / (2 * r)) / √(2 * π * r)) *
        (1 + TauCeti.Real.erf (s * (x - x₀ * rexp (-lam * t)) / √(2 * (r ^ 2 * T - r * s ^ 2)))) =
      ouNoiseMarginalPDF 1 lam T x₀ t x ∧
    (rexp (-(x - x₀ * rexp (-lam * t)) ^ 2 / (2 * r)) / √(2 * π * r)) *
        (1 + TauCeti.Real.erf (rexp (-lam * t) * sTilde * (x - x₀ * rexp (-lam * t)) /
          √(2 * (r ^ 2 * T - r * sTilde ^ 2 * rexp (-2 * lam * t))))) =
      ouNoiseMarginalPDF 1 lam T x₀ t x ∧
      ouNoiseMarginalPDF 1 lam T x₀ t x = ∫ z : ℝ, ouNoiseJointPDF 1 lam T x₀ t x z := by
  intro r s sTilde; obtain ⟨hprod_eq, hdet_pos⟩ := ouNoiseMargo1_det_eq hlam ht htT
  have hr_eq : ouVarMinus lam t = r := ouVarMinus_def lam t
  have hs_eq : ouNoiseCov lam t = s := ouNoiseCov_def lam t
  have hr_pos : 0 < r := hr_eq ▸ ouVarMinus_pos hlam ht
  have he2 : rexp (lam * t) ^ 2 = rexp (2 * lam * t) := by rw [← exp_nat_mul]; congr 1; ring
  have he_pos2 : 0 < rexp (2 * lam * t) := exp_pos _
  have he_pos4 : 0 < rexp (4 * lam * t) := exp_pos _
  have hnegH : -ouNoiseH lam t = rexp (lam * t) * s := by
    rw [← hs_eq, ouNoiseCov_eq_exp_mul_neg_ouNoiseH, ← mul_assoc,
      show rexp (lam * t) * rexp (-lam * t) = 1 by
        rw [← exp_add, show lam * t + -lam * t = 0 by ring, exp_zero], one_mul]
  have hdet_pos' : 0 < r ^ 2 * T - r * s ^ 2 := by rwa [hr_eq, hs_eq] at hdet_pos
  have hcoeff : ouNoiseSkewCoeff lam T t / √2 = s / √(2 * (r ^ 2 * T - r * s ^ 2)) := by
    rw [ouNoiseSkewCoeff_def, hprod_eq, hr_eq, hs_eq, sqrt_mul he_pos4.le,
      show rexp (4 * lam * t) = rexp (2 * lam * t) ^ 2 by
        rw [← exp_nat_mul]; congr 1; ring, sqrt_sq he_pos2.le, hnegH,
      show rexp (lam * t) * (rexp (lam * t) * s) = rexp (2 * lam * t) * s by
        rw [← mul_assoc, ← sq, he2], sqrt_mul zero_le_two]
    field_simp [he_pos2.ne', (sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr hdet_pos').ne']
  have hErf_eq : 1 + TauCeti.Real.erf (s * (x - x₀ * rexp (-lam * t)) /
      √(2 * (r ^ 2 * T - r * s ^ 2))) =
      2 * stdGaussianCDF (1 * ouNoiseSkewCoeff lam T t * (x - x₀ * rexp (-lam * t))) := by
    rw [stdGaussianCDF_eq_one_add_erf_div_two, one_mul,
      show ouNoiseSkewCoeff lam T t * (x - x₀ * rexp (-lam * t)) / √2 =
        (ouNoiseSkewCoeff lam T t / √2) * (x - x₀ * rexp (-lam * t)) by ring, hcoeff]; ring_nf
  have hs_tilde : rexp (-lam * t) * sTilde = s := by
    have hpm : rexp (-lam * t) * rexp (lam * t) = 1 := by
      rw [← exp_add, show -lam * t + lam * t = 0 by ring, exp_zero]
    calc rexp (-lam * t) * ((rexp (lam * t) - 1) / lam)
        = (rexp (-lam * t) * rexp (lam * t) - rexp (-lam * t)) / lam := by ring
      _ = (1 - rexp (-lam * t)) / lam := by rw [hpm]
  have hsq_tilde : sTilde ^ 2 * rexp (-2 * lam * t) = s ^ 2 := by
    rw [← hs_tilde, mul_pow, show rexp (-lam * t) ^ 2 = rexp (-2 * lam * t) by
      rw [← exp_nat_mul]; congr 1; ring, mul_comm]
  have h1 : (rexp (-(x - x₀ * rexp (-lam * t)) ^ 2 / (2 * r)) / √(2 * π * r)) *
      (1 + TauCeti.Real.erf (s * (x - x₀ * rexp (-lam * t)) /
        √(2 * (r ^ 2 * T - r * s ^ 2)))) = ouNoiseMarginalPDF 1 lam T x₀ t x := by
    rw [hErf_eq, ouNoiseMarginalPDF_def, hr_eq,
      gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF, sqrt_mul (by positivity) r]
    field_simp [(sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne', (sqrt_pos.mpr hr_pos).ne',
      pi_ne_zero]; rw [sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π)]
  refine ⟨h1, ?_, (integral_ouNoiseJointPDF_eq_ouNoiseMarginalPDF hlam ht htT (Or.inl rfl)).symm⟩
  rwa [hs_tilde, show r * sTilde ^ 2 * rexp (-2 * lam * t) = r * (sTilde ^ 2 * rexp (-2 * lam * t))
    by ring, hsq_tilde]

/-- **v4 Section 4.2, Corollary 4 (Eq. (33)) counterexample**: `ouNoiseLiteralMargo1PDF`
differs pointwise from `ouNoiseMarginalPDF` for $\lambda > 0, 0 < t < T,
  x \ne x_0 e^{-\lambda t}$. -/
theorem ouNoiseLiteralMargo1PDF_ne_ouNoiseMarginalPDF {lam T x₀ t x : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) (htT : t < T) (hx : x ≠ x₀ * rexp (-lam * t)) :
    ouNoiseLiteralMargo1PDF lam T x₀ t x ≠ ouNoiseMarginalPDF 1 lam T x₀ t x := by
  rw [← (ouNoiseRepairedMargo1PDF_eq_ouNoiseMarginalPDF (x₀ := x₀) (x := x) hlam ht htT).1]
  dsimp only [ouNoiseLiteralMargo1PDF]
  set r : ℝ := (1 - rexp (-2 * lam * t)) / (2 * lam)
  set s : ℝ := (1 - rexp (-lam * t)) / lam
  have hr_pos : 0 < r := by dsimp only [r]; rw [← ouVarMinus_def]; exact ouVarMinus_pos hlam ht
  have hs_pos : 0 < s := by dsimp only [s]; rw [← ouNoiseCov_def]; exact ouNoiseCov_pos hlam ht
  have hdet_pos : 0 < r ^ 2 * T - r * s ^ 2 := by
    simpa only [ouVarMinus_def, ouNoiseCov_def] using (ouNoiseMargo1_det_eq hlam ht htT).2
  have hdet_lt : r ^ 2 * T - r * s ^ 2 < r ^ 2 * T - r * s ^ 2 * rexp (-4 * lam * t) := by
    linarith [mul_lt_of_lt_one_right (mul_pos hr_pos (sq_pos_of_pos hs_pos))
      (exp_lt_one_iff.mpr (by nlinarith : -4 * lam * t < 0))]
  have hden_lt : √(2 * (r ^ 2 * T - r * s ^ 2)) <
      √(2 * (r ^ 2 * T - r * s ^ 2 * rexp (-4 * lam * t))) :=
    sqrt_lt_sqrt (by positivity) (by linarith)
  have hpre_ne : rexp (-(x - x₀ * rexp (-lam * t)) ^ 2 / (2 * r)) / √(2 * π * r) ≠ 0 :=
    div_ne_zero (exp_ne_zero _) (sqrt_pos.mpr (by positivity)).ne'
  intro heq
  have harg := TauCeti.Real.strictMono_erf.injective (by linarith [mul_left_cancel₀ hpre_ne heq] :
    TauCeti.Real.erf (s * (x - x₀ * rexp (-lam * t)) /
        √(2 * (r ^ 2 * T - r * s ^ 2 * rexp (-4 * lam * t)))) =
      TauCeti.Real.erf (s * (x - x₀ * rexp (-lam * t)) / √(2 * (r ^ 2 * T - r * s ^ 2))))
  exact hden_lt.ne' (inv_injective (mul_left_cancel₀ (mul_ne_zero hs_pos.ne' (sub_ne_zero.mpr hx))
    (by simpa only [div_eq_mul_inv] using harg)))

/-- Concrete witness for v4 Section 4.2, Corollary 4 (Eq. (33)):
`ouNoiseLiteralMargo1PDF 1 2 0 1 1 ≠ ouNoiseMarginalPDF 1 1 2 0 1 1`. -/
theorem ouNoiseLiteralMargo1PDF_one_two_ne :
    ouNoiseLiteralMargo1PDF 1 2 0 1 1 ≠ ouNoiseMarginalPDF 1 1 2 0 1 1 :=
  ouNoiseLiteralMargo1PDF_ne_ouNoiseMarginalPDF one_pos one_pos one_lt_two (by simp [one_ne_zero])

/-! #### v4 Section 4.3 (Eq. (35)) -/

/-- **v4 Section 4.3 (Eq. (35)) counterexample**: repeating `p_-` in both terms gives
`timeVarTPD (-1) T 0 t x`, differing from `gaussianPDFReal 0 ⟨t, ht0.le⟩ x` for $0 < t < T,
x \ne 0$. -/
theorem literalSuperpo_ne_gaussianPDFReal {T t x : ℝ} (ht0 : 0 < t) (htT : t < T) (hx : x ≠ 0) :
    timeVarBernoulliWeight (-1) T 0 * timeVarTPD (-1) T 0 t x +
        timeVarBernoulliWeight 1 T 0 * timeVarTPD (-1) T 0 t x ≠
      gaussianPDFReal 0 ⟨t, ht0.le⟩ x := by
  have hsum : timeVarBernoulliWeight (-1) T 0 * timeVarTPD (-1) T 0 t x +
      timeVarBernoulliWeight 1 T 0 * timeVarTPD (-1) T 0 t x = timeVarTPD (-1) T 0 t x := by
    rw [← add_mul, timeVarBernoulliWeight_neg_add_pos, one_mul]
  rw [hsum, timeVarTPD_def, show t.toNNReal = (⟨t, ht0.le⟩ : ℝ≥0) from
    NNReal.coe_injective (Real.coe_toNNReal t ht0.le), timeVarDoobH_def, timeVarDoobH_def,
    timeVarSkewness_def, mul_zero, stdGaussianCDF_zero]
  have hv : (⟨t, ht0.le⟩ : ℝ≥0) ≠ 0 := fun h ↦ ht0.ne' (congrArg NNReal.toReal h)
  have hgauss_ne : gaussianPDFReal 0 (⟨t, ht0.le⟩ : ℝ≥0) x ≠ 0 :=
    (gaussianPDFReal_pos 0 ⟨t, ht0.le⟩ x hv).ne'
  intro heq
  have hcdf : stdGaussianCDF (-1 * timeVarSkewness T t * x) = stdGaussianCDF 0 := by
    rw [stdGaussianCDF_zero, timeVarSkewness_def]
    exact (div_eq_one_iff_eq (by norm_num)).mp
      (mul_left_cancel₀ hgauss_ne (by linear_combination heq))
  exact hx (mul_left_cancel₀
    (mul_ne_zero (by norm_num : (-1 : ℝ) ≠ 0) (timeVarSkewness_pos htT).ne')
    (by simpa [mul_zero] using strictMono_stdGaussianCDF.injective hcdf))

/-- Concrete witness for v4 Section 4.3 (Eq. (35)) at $(T, x_0, t, x) = (2, 0, 1, 1)$. -/
theorem literalSuperpo_at_two_zero_one_one_ne :
    timeVarBernoulliWeight (-1) 2 0 * timeVarTPD (-1) 2 0 1 1 +
        timeVarBernoulliWeight 1 2 0 * timeVarTPD (-1) 2 0 1 1 ≠
      gaussianPDFReal 0 ⟨1, zero_le_one⟩ 1 :=
  literalSuperpo_ne_gaussianPDFReal one_pos one_lt_two one_ne_zero

end V4DiscrepanciesAndRepairs

end Papers.arxiv_2301_09225

end
