module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.FDDUniqueness

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2301_02015.LogAndDirichletLimits
import Papers.arxiv_2301_02015.RadialIntegrability
import Papers.arxiv_2301_02015.SpectralBounds

/-!
# Hyperbolic Dependence and Absence of Scaling Transition (Theorem 4)

Formalizes Theorem 4 (`\label{farimaLM}`) of Donatas Surgailis, *Scaling transition for singular
linear random fields on $\mathbb{Z}^2$: spectral approach* (`arXiv:2301.02015`): anisotropic partial
sum scaling limits for stationary linear random fields satisfying `AssumptionFHyp`, together with
the absence of scaling transition via convergence of types (`FDDUniqueness.lean`).

## Main declarations
- `hypH1`, `hypH2`, `hypGamma0`, `hypH`, `hypNorm`, `hypKappaSq`, `hypSpectralWeight`: hyperbolic
  Hurst exponents, critical ratio $|\upsilon_1|/|\upsilon_2|$, normalization, constants
  (`\eqref{Hhyp}`, `\eqref{kappahyp}`), and spectral limit weight (`\eqref{Vhyp}`).
- `integrable_hypSpectralWeight_sinc_bound`: spectral integrability for $V_{0,\mathrm{hyp}}$.
- `tendsto_scaledCov_fhyp`, `tendsto_linearWeightsSup_fhyp`: covariance and Lindeberg convergence.
- `tendstoFDD_of_FHyp_ne`, `tendstoFDD_of_FHyp_crit`, `not_exhibitsScalingTransition_of_FHyp`,
  `farimaLM`: Theorem 4 (`\label{farimaLM}`).

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `\eqref{fhyp}`–`\eqref{kappahyp}`,
  Theorem 4 (`\label{farimaLM}`).

## Formalization notes
- Uses `v₁ ≠ 0` and `v₂ ≠ 0` in `AssumptionFHyp` so $|\upsilon_1|/|\upsilon_2| > 0$ and the
  generalized invariance exponents $1/|\upsilon_i|$ are well-defined without division by zero.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate

local instance instIsProbabilityMeasureFbsHyp {H₁ H₂ : ℝ}
    (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1) (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) :
    IsProbabilityMeasure (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1) := by
  rw [fractionalBrownianSheetLaw_def]
  exact inferInstanceAs (IsProbabilityMeasure (gaussianProcessLaw 0 _ _))

local instance instIsProbabilityMeasureSpectralHyp {g : ℝ × ℝ → ℝ}
    (hg_nonneg : ∀ u : ℝ × ℝ, 0 ≤ g u)
    (hg_int : Integrable (fun u : ℝ × ℝ ↦ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * g u) volume) :
    IsProbabilityMeasure (spectralGaussianLaw hg_nonneg hg_int) := by
  rw [spectralGaussianLaw_def]
  exact inferInstanceAs (IsProbabilityMeasure (gaussianProcessLaw 0 _ _))

section HyperbolicDefinitions

/-- First hyperbolic Hurst parameter $H_1 := (1 + \upsilon_1) / 2$ (`\eqref{Hhyp}`). -/
noncomputable def hypH1 (v₁ : ℝ) : ℝ := (1 + v₁) / 2

theorem hypH1_def (v₁ : ℝ) : hypH1 v₁ = (1 + v₁) / 2 := by
  unfold hypH1; rfl

/-- Second hyperbolic Hurst parameter $H_2 := (1 + \upsilon_2) / 2$ (`\eqref{Hhyp}`). -/
noncomputable def hypH2 (v₂ : ℝ) : ℝ := (1 + v₂) / 2

theorem hypH2_def (v₂ : ℝ) : hypH2 v₂ = (1 + v₂) / 2 := by
  unfold hypH2; rfl

/-- Critical hyperbolic anisotropy ratio $\gamma_0 := |\upsilon_1| / |\upsilon_2|$. -/
noncomputable def hypGamma0 (v₁ v₂ : ℝ) : ℝ := |v₁| / |v₂|

theorem hypGamma0_def (v₁ v₂ : ℝ) : hypGamma0 v₁ v₂ = |v₁| / |v₂| := by
  unfold hypGamma0; rfl

/-- Hyperbolic scaling exponent $H(\gamma) := H_1 + \gamma H_2$ (Theorem 4). -/
noncomputable def hypH (v₁ v₂ gamma : ℝ) : ℝ := hypH1 v₁ + gamma * hypH2 v₂

theorem hypH_def (v₁ v₂ gamma : ℝ) : hypH v₁ v₂ gamma = hypH1 v₁ + gamma * hypH2 v₂ := by
  unfold hypH; rfl

/-- Hyperbolic normalization $d_{\lambda,\gamma} := \lambda^{H(\gamma)}$ (Theorem 4). -/
noncomputable def hypNorm (v₁ v₂ gamma lam : ℝ) : ℝ := lam ^ hypH v₁ v₂ gamma

theorem hypNorm_def (v₁ v₂ gamma lam : ℝ) :
    hypNorm v₁ v₂ gamma lam = lam ^ hypH v₁ v₂ gamma := by
  unfold hypNorm; rfl

/-- Squared hyperbolic asymptotic constant $\kappa_\gamma^2$ (`\eqref{kappahyp}`). -/
noncomputable def hypKappaSq (v₁ v₂ gamma : ℝ) (L : ℝ × ℝ → ℝ) : ℝ :=
  fbmSpectralConst (hypH1 v₁) * fbmSpectralConst (hypH2 v₂) *
    (if |v₁| / |v₂| < gamma then L (1, 0) else L (0, 1))

theorem hypKappaSq_def (v₁ v₂ gamma : ℝ) (L : ℝ × ℝ → ℝ) :
    hypKappaSq v₁ v₂ gamma L =
      fbmSpectralConst (hypH1 v₁) * fbmSpectralConst (hypH2 v₂) *
        (if |v₁| / |v₂| < gamma then L (1, 0) else L (0, 1)) := by
  unfold hypKappaSq; rfl

/-- Spectral limit weight $f_{0,\mathrm{hyp}}(\mathbf{u}) = L(\mathbf{u}) |u_1|^{-\upsilon_1}
|u_2|^{-\upsilon_2}$ for $V_{0,\mathrm{hyp}}$ (`\eqref{fhyp}`, `\eqref{Vhyp}`). -/
noncomputable def hypSpectralWeight (v₁ v₂ : ℝ) (L : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ :=
  L u * |u.1| ^ (-v₁) * |u.2| ^ (-v₂)

theorem hypSpectralWeight_def (v₁ v₂ : ℝ) (L : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    hypSpectralWeight v₁ v₂ L u = L u * |u.1| ^ (-v₁) * |u.2| ^ (-v₂) := by
  unfold hypSpectralWeight; rfl

theorem hypH1_pos {v₁ : ℝ} (hv₁ : -1 < v₁) : 0 < hypH1 v₁ := by
  rw [hypH1_def]; linarith

theorem hypH1_lt_one {v₁ : ℝ} (hv₁ : v₁ < 1) : hypH1 v₁ < 1 := by
  rw [hypH1_def]; linarith

theorem hypH2_pos {v₂ : ℝ} (hv₂ : -1 < v₂) : 0 < hypH2 v₂ := by
  rw [hypH2_def]; linarith

theorem hypH2_lt_one {v₂ : ℝ} (hv₂ : v₂ < 1) : hypH2 v₂ < 1 := by
  rw [hypH2_def]; linarith

theorem hypGamma0_pos {v₁ v₂ : ℝ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    0 < hypGamma0 v₁ v₂ := by
  rw [hypGamma0_def]
  exact div_pos (abs_pos.mpr hv₁) (abs_pos.mpr hv₂)

theorem hypH_pos {v₁ v₂ gamma : ℝ} (hv₁ : -1 < v₁) (hv₂ : -1 < v₂) (hgamma : 0 < gamma) :
    0 < hypH v₁ v₂ gamma := by
  rw [hypH_def]
  exact add_pos (hypH1_pos hv₁) (mul_pos hgamma (hypH2_pos hv₂))

theorem hypKappaSq_pos {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFHyp v₁ v₂ L f) : 0 < hypKappaSq v₁ v₂ gamma L := by
  rw [hypKappaSq_def]
  have hc1 := fbmSpectralConst_pos (hypH1_pos hF.v₁_gt_neg_one) (hypH1_lt_one hF.v₁_lt_one)
  have hc2 := fbmSpectralConst_pos (hypH2_pos hF.v₂_gt_neg_one) (hypH2_lt_one hF.v₂_lt_one)
  have hL : 0 < if |v₁| / |v₂| < gamma then L (1, 0) else L (0, 1) := by
    split_ifs
    · exact hF.pos_L (1, 0) (by simp)
    · exact hF.pos_L (0, 1) (by simp)
  positivity

theorem hypSpectralWeight_nonneg {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFHyp v₁ v₂ L f) (u : ℝ × ℝ) :
    0 ≤ hypSpectralWeight v₁ v₂ L u := by
  rw [hypSpectralWeight_def]
  by_cases hu : u = (0, 0)
  · subst hu
    have hne : -v₁ ≠ 0 := neg_ne_zero.mpr hF.v₁_ne_zero
    simp [Real.zero_rpow hne]
  · exact mul_nonneg (mul_nonneg (hF.pos_L u hu).le (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_nonneg (abs_nonneg _) _)

theorem integrable_hypSpectralWeight_sinc_bound {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFHyp v₁ v₂ L f) :
    Integrable (fun u : ℝ × ℝ ↦
      (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * hypSpectralWeight v₁ v₂ L u) volume := by
  obtain ⟨M, hM, hL_bd⟩ := abs_le_of_isGeneralizedInvariant
    (abs_pos.mpr hF.v₁_ne_zero) (abs_pos.mpr hF.v₂_ne_zero) hF.cont_L hF.inv_L
  have h1 : Integrable (fun u₁ : ℝ ↦ |u₁| ^ (-v₁) * (1 + u₁ ^ 2)⁻¹) volume :=
    integrable_rpow_mul_one_add_sq_inv (by linarith [hF.v₁_lt_one]) (by linarith [hF.v₁_gt_neg_one])
  have h2 : Integrable (fun u₂ : ℝ ↦ |u₂| ^ (-v₂) * (1 + u₂ ^ 2)⁻¹) volume :=
    integrable_rpow_mul_one_add_sq_inv (by linarith [hF.v₂_lt_one]) (by linarith [hF.v₂_gt_neg_one])
  have hprod : Integrable (fun u : ℝ × ℝ ↦
      (|u.1| ^ (-v₁) * (1 + u.1 ^ 2)⁻¹) * (|u.2| ^ (-v₂) * (1 + u.2 ^ 2)⁻¹)) volume := by
    rw [Measure.volume_eq_prod]
    exact h1.mul_prod h2
  have hL_meas : AEStronglyMeasurable L volume := by
    have hres : AEStronglyMeasurable L (volume.restrict {x : ℝ × ℝ | x ≠ (0, 0)}) :=
      hF.cont_L.aestronglyMeasurable isClosed_singleton.isOpen_compl.measurableSet
    have hae : ∀ᵐ x : ℝ × ℝ ∂volume, x ∈ {x : ℝ × ℝ | x ≠ (0, 0)} :=
      (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0 : ℝ))).mono
        fun x hx h0 ↦ hx (congrArg Prod.fst h0)
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at hres
  have hmeas : AEStronglyMeasurable (fun u : ℝ × ℝ ↦
      (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * hypSpectralWeight v₁ v₂ L u) volume := by
    simp_rw [hypSpectralWeight_def]
    exact (((measurable_const.add (measurable_fst.pow_const 2)).inv.mul
      (measurable_const.add (measurable_snd.pow_const 2)).inv).aestronglyMeasurable).mul
      ((hL_meas.mul
          (continuous_abs.measurable.comp measurable_fst |>.pow_const _).aestronglyMeasurable).mul
        (continuous_abs.measurable.comp measurable_snd |>.pow_const _).aestronglyMeasurable)
  refine (hprod.const_mul M).mono' hmeas (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, hypSpectralWeight_def]
  by_cases hu : u = (0, 0)
  · subst hu
    have hne : -v₁ ≠ 0 := neg_ne_zero.mpr hF.v₁_ne_zero
    simp only [abs_zero, Real.zero_rpow hne, mul_zero, zero_mul]
    positivity
  · have hu_nn : 0 ≤ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ *
        (L u * |u.1| ^ (-v₁) * |u.2| ^ (-v₂)) :=
      mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (hF.pos_L u hu).le
        (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _))
    rw [abs_of_nonneg hu_nn]
    have hLu : L u ≤ M := (le_abs_self _).trans (hL_bd u hu)
    calc (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (L u * |u.1| ^ (-v₁) * |u.2| ^ (-v₂))
        ≤ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (M * |u.1| ^ (-v₁) * |u.2| ^ (-v₂)) := by
          gcongr
      _ = M * ((|u.1| ^ (-v₁) * (1 + u.1 ^ 2)⁻¹) * (|u.2| ^ (-v₂) * (1 + u.2 ^ 2)⁻¹)) := by
          ring

end HyperbolicDefinitions

section SpectralBoundsAndSymmetry

private lemma l_axis_fst_eq {v₁ v₂ : ℝ} {L : ℝ × ℝ → ℝ}
    (hinv : IsGeneralizedInvariant |v₁| |v₂| L) (heven : IsEven2D L)
    (hv₁ : v₁ ≠ 0) {u₁ : ℝ} (hu₁ : u₁ ≠ 0) :
    L (u₁, 0) = L (1, 0) := by
  have ha1 : 0 < |v₁| := abs_pos.mpr hv₁
  have hm : 0 < |u₁| ^ (-|v₁|) := Real.rpow_pos_of_pos (abs_pos.mpr hu₁) _
  have hsc := hinv (|u₁| ^ (-|v₁|)) hm (u₁, 0) (fun h0 ↦ hu₁ (congrArg Prod.fst h0))
  have hpow : (|u₁| ^ (-|v₁|)) ^ (1 / |v₁|) = |u₁|⁻¹ := by
    rw [← Real.rpow_mul (abs_nonneg _), neg_mul, one_div, mul_inv_cancel₀ ha1.ne',
      Real.rpow_neg_one]
  rw [hpow, mul_zero] at hsc
  rcases lt_or_gt_of_ne hu₁ with hu_neg | hu_pos
  · have hdiv : |u₁|⁻¹ * u₁ = -1 := by
      rw [abs_of_neg hu_neg]; field_simp [hu₁]
    rw [hdiv] at hsc
    have hev := heven (1, 0)
    simp only [neg_zero] at hev
    exact hsc.symm.trans hev
  · have hdiv : |u₁|⁻¹ * u₁ = 1 := by
      rw [abs_of_pos hu_pos]; field_simp [hu₁]
    rw [hdiv] at hsc
    exact hsc.symm

private lemma l_axis_snd_eq {v₁ v₂ : ℝ} {L : ℝ × ℝ → ℝ}
    (hinv : IsGeneralizedInvariant |v₁| |v₂| L) (heven : IsEven2D L)
    (hv₂ : v₂ ≠ 0) {u₂ : ℝ} (hu₂ : u₂ ≠ 0) :
    L (0, u₂) = L (0, 1) := by
  have ha2 : 0 < |v₂| := abs_pos.mpr hv₂
  have hm : 0 < |u₂| ^ (-|v₂|) := Real.rpow_pos_of_pos (abs_pos.mpr hu₂) _
  have hsc := hinv (|u₂| ^ (-|v₂|)) hm (0, u₂) (fun h0 ↦ hu₂ (congrArg Prod.snd h0))
  have hpow : (|u₂| ^ (-|v₂|)) ^ (1 / |v₂|) = |u₂|⁻¹ := by
    rw [← Real.rpow_mul (abs_nonneg _), neg_mul, one_div, mul_inv_cancel₀ ha2.ne',
      Real.rpow_neg_one]
  rw [hpow, mul_zero] at hsc
  rcases lt_or_gt_of_ne hu₂ with hu_neg | hu_pos
  · have hdiv : |u₂|⁻¹ * u₂ = -1 := by
      rw [abs_of_neg hu_neg]; field_simp [hu₂]
    rw [hdiv] at hsc
    have hev := heven (0, 1)
    simp only [neg_zero] at hev
    exact hsc.symm.trans hev
  · have hdiv : |u₂|⁻¹ * u₂ = 1 := by
      rw [abs_of_pos hu_pos]; field_simp [hu₂]
    rw [hdiv] at hsc
    exact hsc.symm

private lemma exists_bound_fhyp {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFHyp v₁ v₂ L f) :
    ∃ M > 0, ∀ x ∈ piBox, x.1 ≠ 0 → x.2 ≠ 0 → f x ≤ M * |x.1| ^ (-v₁) * |x.2| ^ (-v₂) := by
  obtain ⟨M_L, hML_pos, hML⟩ := abs_le_of_isGeneralizedInvariant
    (abs_pos.mpr hF.v₁_ne_zero) (abs_pos.mpr hF.v₂_ne_zero) hF.cont_L hF.inv_L
  have hnhds := hF.asymp_f.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  rcases Metric.mem_nhdsWithin_iff.mp hnhds with ⟨δ, hδ_pos, hδ_sub⟩
  obtain ⟨M_out, hM_out⟩ := hF.bdd_axes (δ / 2) (by positivity)
  refine ⟨max (2 * M_L) (max M_out 1), by positivity, fun x hx hx1 hx2 ↦ ?_⟩
  by_cases hnorm : l1Norm2 x ≤ δ / 2
  · have hdist : dist x (0, 0) < δ := by
      have hle : dist x (0, 0) ≤ l1Norm2 x := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, l1Norm2_def]
        exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
      linarith
    have hlt2 := hδ_sub ⟨hdist, hx1, hx2⟩
    have hx_ne : x ≠ (0, 0) := fun h0 ↦ hx1 (congrArg Prod.fst h0)
    have hden_pos : 0 < L x * |x.1| ^ (-v₁) * |x.2| ^ (-v₂) :=
      mul_pos (mul_pos (hF.pos_L x hx_ne) (Real.rpow_pos_of_pos (abs_pos.mpr hx1) _))
        (Real.rpow_pos_of_pos (abs_pos.mpr hx2) _)
    have hfx : f x ≤ 2 * (L x * |x.1| ^ (-v₁) * |x.2| ^ (-v₂)) := (div_le_iff₀ hden_pos).mp hlt2.le
    have hLx : L x ≤ M_L := (le_abs_self _).trans (hML x hx_ne)
    calc f x ≤ 2 * (L x * |x.1| ^ (-v₁) * |x.2| ^ (-v₂)) := hfx
      _ ≤ 2 * (M_L * |x.1| ^ (-v₁) * |x.2| ^ (-v₂)) := by gcongr
      _ = (2 * M_L) * |x.1| ^ (-v₁) * |x.2| ^ (-v₂) := by ring
      _ ≤ max (2 * M_L) (max M_out 1) * |x.1| ^ (-v₁) * |x.2| ^ (-v₂) := by
          gcongr; exact le_max_left _ _
  · have hgt : δ / 2 < l1Norm2 x := lt_of_not_ge hnorm
    have hfx := hM_out x hx hx1 hx2 hgt
    calc f x ≤ M_out * |x.1| ^ (-v₁) * |x.2| ^ (-v₂) := hfx
      _ ≤ max (2 * M_L) (max M_out 1) * |x.1| ^ (-v₁) * |x.2| ^ (-v₂) := by
          gcongr; exact le_max_of_le_right (le_max_left _ _)

private lemma ae_axes_ne_zero :
    ∀ᵐ u : ℝ × ℝ ∂volume, u.1 ≠ 0 ∧ u.2 ≠ 0 := by
  have h1 : ∀ᵐ u : ℝ × ℝ ∂volume, u.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0 : ℝ))
  have h2 : ∀ᵐ u : ℝ × ℝ ∂volume, u.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0 : ℝ))
  exact h1.and h2

private lemma ae_bound_fhyp_piBox {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFHyp v₁ v₂ L f) :
    ∃ M > 0, ∀ᵐ v ∂volume.restrict piBox, f v ≤ M * |v.1| ^ (-v₁) * |v.2| ^ (-v₂) := by
  obtain ⟨M, hM, hbd⟩ := exists_bound_fhyp hF
  refine ⟨M, hM, ?_⟩
  rw [piBox_def, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
  filter_upwards [ae_axes_ne_zero] with v ⟨hv1, hv2⟩ hv_pi
  exact hbd v hv_pi hv1 hv2

private lemma map_rescale_piBox {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    Measure.map (fun u : ℝ × ℝ ↦ (u.1 / s₁, u.2 / s₂))
      (volume.restrict (Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
        Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi))) =
      ENNReal.ofReal (s₁ * s₂) • (volume.restrict piBox) := by
  let S : Set (ℝ × ℝ) :=
    Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi)
  let T : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun u ↦ (u.1 / s₁, u.2 / s₂)
      invFun := fun v ↦ (s₁ * v.1, s₂ * v.2)
      left_inv := fun u ↦ Prod.ext (div_mul_cancel₀ u.1 hs₁.ne' |>.symm ▸ by ring)
        (div_mul_cancel₀ u.2 hs₂.ne' |>.symm ▸ by ring)
      right_inv := fun v ↦ Prod.ext (mul_div_cancel_left₀ v.1 hs₁.ne')
        (mul_div_cancel_left₀ v.2 hs₂.ne')
      measurable_toFun := (measurable_fst.div_const s₁).prodMk (measurable_snd.div_const s₂)
      measurable_invFun := (measurable_const.mul measurable_fst).prodMk
        (measurable_const.mul measurable_snd) }
  have hT_map : Measure.map T (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (s₁ * s₂) • (volume : Measure (ℝ × ℝ)) := by
    have h1 : Measure.map (fun u₁ : ℝ ↦ u₁ / s₁) (volume : Measure ℝ) =
        ENNReal.ofReal s₁ • (volume : Measure ℝ) := by
      have hsm := Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hs₁.ne')
      simpa [div_eq_inv_mul, smul_eq_mul, abs_of_pos hs₁] using hsm
    have h2 : Measure.map (fun u₂ : ℝ ↦ u₂ / s₂) (volume : Measure ℝ) =
        ENNReal.ofReal s₂ • (volume : Measure ℝ) := by
      have hsm := Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hs₂.ne')
      simpa [div_eq_inv_mul, smul_eq_mul, abs_of_pos hs₂] using hsm
    have hm₁ : Measurable fun u₁ : ℝ ↦ u₁ / s₁ := measurable_id.div_const s₁
    have hm₂ : Measurable fun u₂ : ℝ ↦ u₂ / s₂ := measurable_id.div_const s₂
    have hmp : (Prod.map (fun u₁ : ℝ ↦ u₁ / s₁) (fun u₂ : ℝ ↦ u₂ / s₂) :
        ℝ × ℝ → ℝ × ℝ) = T := rfl
    rw [Measure.volume_eq_prod, ← hmp, ← Measure.map_prod_map volume volume hm₁ hm₂,
      h1, h2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul hs₁.le]
  have hT_pre : T ⁻¹' piBox = S := by
    ext u
    change (u.1 / s₁, u.2 / s₂) ∈ piBox ↔ u ∈ S
    simp only [S, piBox_def, Set.mem_prod, Set.mem_Icc, le_div_iff₀ hs₁, div_le_iff₀ hs₁,
      le_div_iff₀ hs₂, div_le_iff₀ hs₂]
    constructor <;> rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hpi_meas : MeasurableSet piBox := measurableSet_Icc.prod measurableSet_Icc
  change Measure.map T (volume.restrict S) = ENNReal.ofReal (s₁ * s₂) • (volume.restrict piBox)
  ext U hU
  rw [Measure.map_apply T.measurable hU, Measure.restrict_apply (T.measurable hU),
    ← hT_pre, ← Set.preimage_inter, ← Measure.map_apply T.measurable (hU.inter hpi_meas),
    hT_map, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply hU]

private lemma quasiMeasurePreserving_rescale_piBox {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    QuasiMeasurePreserving (fun u : ℝ × ℝ ↦ (u.1 / s₁, u.2 / s₂))
      (volume.restrict (Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
        Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi)))
      (volume.restrict piBox) := by
  refine ⟨((measurable_fst.div_const s₁).prodMk (measurable_snd.div_const s₂)).aemeasurable, ?_⟩
  change Measure.map (fun u : ℝ × ℝ ↦ (u.1 / s₁, u.2 / s₂))
      (volume.restrict (Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
        Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi))) ≪ volume.restrict piBox
  rw [map_rescale_piBox hs₁ hs₂]
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

private lemma integrableOn_rescale_piBox {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g piBox volume) :
    IntegrableOn (fun u : ℝ × ℝ ↦ g (u.1 / s₁, u.2 / s₂))
      (Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
        Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi)) volume := by
  have hm : Measurable (fun u : ℝ × ℝ ↦ (u.1 / s₁, u.2 / s₂)) :=
    (measurable_fst.div_const s₁).prodMk (measurable_snd.div_const s₂)
  have hg_smul : Integrable g (ENNReal.ofReal (s₁ * s₂) • volume.restrict piBox) :=
    hg.smul_measure ENNReal.ofReal_ne_top
  rw [← map_rescale_piBox hs₁ hs₂] at hg_smul
  exact (integrable_map_measure hg_smul.aestronglyMeasurable hm.aemeasurable).mp hg_smul

private lemma dirichlet_pair_bound_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ C > 0, ∀ {beta lam u : ℝ}, 0 < beta →
      max (max 1 (2 / x)) (max 1 (2 / y)) ≤ lam ^ beta → |u| ≤ lam ^ beta * Real.pi →
      ‖((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta) *
        starRingEnd ℂ
          (((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta))‖ ≤
        C * (1 + u ^ 2)⁻¹ := by
  obtain ⟨Cx, hCx, hbx⟩ := norm_dirichlet_pair_le hx
  obtain ⟨Cy, hCy, hby⟩ := norm_dirichlet_pair_le hy
  refine ⟨(Cx + Cy) / 2, by positivity, fun {beta lam u} hb hlam hu ↦ ?_⟩
  have h1 := hbx hb (le_trans (le_max_left _ _) hlam) hu
  have h2 := hby hb (le_trans (le_max_right _ _) hlam) hu
  rw [norm_mul, RCLike.norm_conj]
  set A := ‖((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta)‖
  set B := ‖((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta)‖
  have ham : A * B ≤ (A ^ 2 + B ^ 2) / 2 := by nlinarith [sq_nonneg (A - B)]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at ham
  calc A * B ≤ (Cx / (1 + u ^ 2) + Cy / (1 + u ^ 2)) / 2 :=
        ham.trans (div_le_div_of_nonneg_right (add_le_add h1 h2) zero_le_two)
    _ = ((Cx + Cy) / 2) * (1 + u ^ 2)⁻¹ := by ring

end SpectralBoundsAndSymmetry

section HyperbolicConvergence

private lemma tendsto_l_rescale_fhyp {v₁ v₂ : ℝ} (gamma : ℝ) {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFHyp v₁ v₂ L f) {u : ℝ × ℝ} (hu1 : u.1 ≠ 0) (hu2 : u.2 ≠ 0) :
    Tendsto (fun lam : ℝ ↦ L (u.1 / lam, u.2 / lam ^ gamma)) atTop
      (𝓝 (if |v₁| / |v₂| < gamma then L (1, 0)
        else if gamma < |v₁| / |v₂| then L (0, 1) else L u)) := by
  have ha1 : 0 < |v₁| := abs_pos.mpr hF.v₁_ne_zero
  have ha2 : 0 < |v₂| := abs_pos.mpr hF.v₂_ne_zero
  have hu_ne : u ≠ (0, 0) := fun h0 ↦ hu1 (congrArg Prod.fst h0)
  by_cases hgt : |v₁| / |v₂| < gamma
  · simp only [hgt, ↓reduceIte, ← l_axis_fst_eq hF.inv_L hF.even_L hF.v₁_ne_zero hu1]
    have hlim : Tendsto (fun lam : ℝ ↦ (u.1, lam ^ (|v₁| / |v₂| - gamma) * u.2)) atTop
        (𝓝 (u.1, 0)) := by
      rw [nhds_prod_eq]
      refine (tendsto_const_nhds (x := u.1)).prodMk ?_
      simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hgt)).mul_const u.2 |>.congr fun lam ↦ by
        rw [neg_sub]
    have hcont : ContinuousAt L (u.1, 0) :=
      hF.cont_L.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds
        fun h0 ↦ hu1 (congrArg Prod.fst h0))
    refine (hcont.tendsto.comp hlim).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hμ : 0 < lam ^ (-|v₁|) := Real.rpow_pos_of_pos hlam _
    have hsc := hF.inv_L (lam ^ (-|v₁|)) hμ (u.1, lam ^ (|v₁| / |v₂| - gamma) * u.2)
      (fun h0 ↦ hu1 (congrArg Prod.fst h0))
    have h1 : (lam ^ (-|v₁|)) ^ (1 / |v₁|) * u.1 = u.1 / lam := by
      rw [← Real.rpow_mul hlam.le, neg_mul, one_div, mul_inv_cancel₀ ha1.ne',
        Real.rpow_neg_one, inv_mul_eq_div]
    have h2 : (lam ^ (-|v₁|)) ^ (1 / |v₂|) * (lam ^ (|v₁| / |v₂| - gamma) * u.2) =
        u.2 / lam ^ gamma := by
      rw [← Real.rpow_mul hlam.le, ← mul_assoc, ← Real.rpow_add hlam,
        show -|v₁| * (1 / |v₂|) + (|v₁| / |v₂| - gamma) = -gamma by ring,
        Real.rpow_neg hlam.le, inv_mul_eq_div]
    dsimp only [Function.comp_apply]
    rw [← hsc, h1, h2]
  · by_cases hlt : gamma < |v₁| / |v₂|
    · simp only [hgt, hlt, ↓reduceIte, ← l_axis_snd_eq hF.inv_L hF.even_L hF.v₂_ne_zero hu2]
      have hhexp : 0 < 1 - gamma * |v₂| / |v₁| := by
        rw [sub_pos, div_lt_one ha1]
        exact (lt_div_iff₀ ha2).mp hlt
      have hlim : Tendsto (fun lam : ℝ ↦ (lam ^ (gamma * |v₂| / |v₁| - 1) * u.1, u.2)) atTop
          (𝓝 (0, u.2)) := by
        rw [nhds_prod_eq]
        refine Tendsto.prodMk ?_ (tendsto_const_nhds (x := u.2))
        simpa using (tendsto_rpow_neg_atTop hhexp).mul_const u.1 |>.congr fun lam ↦ by
          rw [neg_sub]
      have hcont : ContinuousAt L (0, u.2) :=
        hF.cont_L.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds
          fun h0 ↦ hu2 (congrArg Prod.snd h0))
      refine (hcont.tendsto.comp hlim).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hμ : 0 < lam ^ (-(gamma * |v₂|)) := Real.rpow_pos_of_pos hlam _
      have hsc := hF.inv_L (lam ^ (-(gamma * |v₂|))) hμ (lam ^ (gamma * |v₂| / |v₁| - 1) * u.1, u.2)
        (fun h0 ↦ hu2 (congrArg Prod.snd h0))
      have h1 : (lam ^ (-(gamma * |v₂|))) ^ (1 / |v₁|) * (lam ^ (gamma * |v₂| / |v₁| - 1) * u.1) =
          u.1 / lam := by
        rw [← Real.rpow_mul hlam.le, ← mul_assoc, ← Real.rpow_add hlam,
          show -(gamma * |v₂|) * (1 / |v₁|) + (gamma * |v₂| / |v₁| - 1) = -1 by ring,
          Real.rpow_neg_one, inv_mul_eq_div]
      have h2 : (lam ^ (-(gamma * |v₂|))) ^ (1 / |v₂|) * u.2 = u.2 / lam ^ gamma := by
        rw [← Real.rpow_mul hlam.le, neg_mul, mul_one_div, mul_div_cancel_right₀ gamma ha2.ne',
          Real.rpow_neg hlam.le, inv_mul_eq_div]
      dsimp only [Function.comp_apply]
      rw [← hsc, h1, h2]
    · have heq : gamma = |v₁| / |v₂| := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      simp only [hgt, hlt, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hμ : 0 < lam ^ (-|v₁|) := Real.rpow_pos_of_pos hlam _
      have hsc := hF.inv_L (lam ^ (-|v₁|)) hμ u hu_ne
      have h1 : (lam ^ (-|v₁|)) ^ (1 / |v₁|) * u.1 = u.1 / lam := by
        rw [← Real.rpow_mul hlam.le, neg_mul, one_div, mul_inv_cancel₀ ha1.ne',
          Real.rpow_neg_one, inv_mul_eq_div]
      have h2 : (lam ^ (-|v₁|)) ^ (1 / |v₂|) * u.2 = u.2 / lam ^ gamma := by
        rw [← Real.rpow_mul hlam.le, show -|v₁| * (1 / |v₂|) = -gamma by rw [heq]; ring,
          Real.rpow_neg hlam.le, inv_mul_eq_div]
      rw [← hsc, h1, h2]

private lemma tendsto_f_rescale_fhyp {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFHyp v₁ v₂ L f) (hgamma : 0 < gamma)
    {u : ℝ × ℝ} (hu1 : u.1 ≠ 0) (hu2 : u.2 ≠ 0) :
    Tendsto (fun lam : ℝ ↦ lam ^ (-v₁ - gamma * v₂) * f (u.1 / lam, u.2 / lam ^ gamma)) atTop
      (𝓝 ((if |v₁| / |v₂| < gamma then L (1, 0)
          else if gamma < |v₁| / |v₂| then L (0, 1) else L u) *
        |u.1| ^ (-v₁) * |u.2| ^ (-v₂))) := by
  have hdiv_zero : Tendsto (fun lam : ℝ ↦ (u.1 / lam, u.2 / lam ^ gamma)) atTop
      (nhdsWithin (0, 0) {x : ℝ × ℝ | x.1 ≠ 0 ∧ x.2 ≠ 0}) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [nhds_prod_eq]
      exact ((tendsto_const_nhds (x := u.1)).div_atTop tendsto_id).prodMk
        ((tendsto_const_nhds (x := u.2)).div_atTop (tendsto_rpow_atTop hgamma))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact ⟨div_ne_zero hu1 hlam.ne', div_ne_zero hu2 (Real.rpow_pos_of_pos hlam gamma).ne'⟩
  have h1 := hF.asymp_f.comp hdiv_zero
  have h2 := tendsto_l_rescale_fhyp gamma hF hu1 hu2
  have hprod := (h1.mul h2).mul_const (|u.1| ^ (-v₁) * |u.2| ^ (-v₂))
  rw [one_mul] at hprod
  refine (hprod.congr' ?_).trans_eq (congrArg 𝓝 (by ring))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have harg_ne : (u.1 / lam, u.2 / lam ^ gamma) ≠ (0, 0) :=
    fun h0 ↦ hu1 (div_eq_zero_iff.mp (congrArg Prod.fst h0) |>.resolve_right hlam.ne')
  have hL_ne : L (u.1 / lam, u.2 / lam ^ gamma) ≠ 0 := (hF.pos_L _ harg_ne).ne'
  have hpow1 : |u.1 / lam| ^ (-v₁) = lam ^ v₁ * |u.1| ^ (-v₁) := by
    rw [abs_div, abs_of_pos hlam, Real.div_rpow (abs_nonneg _) hlam.le,
      div_eq_mul_inv, ← Real.rpow_neg hlam.le, neg_neg, mul_comm]
  have hpow2 : |u.2 / lam ^ gamma| ^ (-v₂) = lam ^ (gamma * v₂) * |u.2| ^ (-v₂) := by
    have hlg := Real.rpow_pos_of_pos hlam gamma
    rw [abs_div, abs_of_pos hlg, Real.div_rpow (abs_nonneg _) hlg.le,
      div_eq_mul_inv, ← Real.rpow_neg hlg.le, ← Real.rpow_mul hlam.le,
      show gamma * -(-v₂) = gamma * v₂ by ring, mul_comm]
  have hinv_eq : (lam ^ v₁ * lam ^ (gamma * v₂))⁻¹ = lam ^ (-v₁ - gamma * v₂) := by
    rw [← Real.rpow_add hlam, ← Real.rpow_neg hlam.le]
    congr 1; ring
  have hu1p : |u.1| ^ (-v₁) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hu1) _).ne'
  have hu2p : |u.2| ^ (-v₂) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hu2) _).ne'
  have hl1p : lam ^ v₁ ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hl2p : lam ^ (gamma * v₂) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  dsimp only [Function.comp_apply]
  rw [hpow1, hpow2]
  calc (f (u.1 / lam, u.2 / lam ^ gamma) /
        (L (u.1 / lam, u.2 / lam ^ gamma) * (lam ^ v₁ * |u.1| ^ (-v₁)) *
          (lam ^ (gamma * v₂) * |u.2| ^ (-v₂)))) *
        L (u.1 / lam, u.2 / lam ^ gamma) * (|u.1| ^ (-v₁) * |u.2| ^ (-v₂))
      = f (u.1 / lam, u.2 / lam ^ gamma) * (lam ^ v₁ * lam ^ (gamma * v₂))⁻¹ := by
        field_simp [hL_ne, hu1p, hu2p, hl1p, hl2p]
    _ = lam ^ (-v₁ - gamma * v₂) * f (u.1 / lam, u.2 / lam ^ gamma) := by
        rw [hinv_eq, mul_comm]

/-- Covariance convergence (`\eqref{Rlim}`) for `AssumptionFHyp` across all $\gamma > 0$
(Theorem 4). -/
theorem tendsto_scaledCov_fhyp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) {v₁ v₂ gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFHyp v₁ v₂ L X.f) (hgamma : 0 < gamma) (x y : PosQuad) :
    Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ hypNorm v₁ v₂ gamma l) lam gamma x y) atTop
      (𝓝 (if gamma = hypGamma0 v₁ v₂ then
          spectralKernel2D (hypSpectralWeight v₁ v₂ L) x y
        else
          hypKappaSq v₁ v₂ gamma L * fbsKernel2D (hypH1 v₁) (hypH2 v₂) x y)) := by
  have hH₁0 := hypH1_pos hF.v₁_gt_neg_one
  have hH₁1 := hypH1_lt_one hF.v₁_lt_one
  have hH₂0 := hypH2_pos hF.v₂_gt_neg_one
  have hH₂1 := hypH2_lt_one hF.v₂_lt_one
  obtain ⟨M, hM, hM_ae⟩ := ae_bound_fhyp_piBox hF
  obtain ⟨C₁, hC₁, hbd1⟩ := dirichlet_pair_bound_sq x.2.1 y.2.1
  obtain ⟨C₂, hC₂, hbd2⟩ := dirichlet_pair_bound_sq x.2.2 y.2.2
  let D1 : ℝ → ℝ → ℂ := fun lam u₁ ↦
    (lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u₁ / lam) *
      starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u₁ / lam))
  let D2 : ℝ → ℝ → ℂ := fun lam u₂ ↦
    ((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u₂ / lam ^ gamma) *
      starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
        dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u₂ / lam ^ gamma))
  let S : ℝ → Set (ℝ × ℝ) := fun lam ↦
    Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
      Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi)
  let G : ℝ → (ℝ × ℝ) → ℝ := fun lam u ↦
    (S lam).indicator (fun u ↦ (D1 lam u.1 * D2 lam u.2).re *
      (lam ^ (-v₁ - gamma * v₂) * X.f (u.1 / lam, u.2 / lam ^ gamma))) u
  let bound : ℝ × ℝ → ℝ := fun u ↦
    (C₁ * C₂ * M) * ((|u.1| ^ (-v₁) * (1 + u.1 ^ 2)⁻¹) * (|u.2| ^ (-v₂) * (1 + u.2 ^ 2)⁻¹))
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (fun u₁ : ℝ ↦ |u₁| ^ (-v₁) * (1 + u₁ ^ 2)⁻¹) volume :=
      integrable_rpow_mul_one_add_sq_inv
        (by linarith [hF.v₁_lt_one]) (by linarith [hF.v₁_gt_neg_one])
    have h2 : Integrable (fun u₂ : ℝ ↦ |u₂| ^ (-v₂) * (1 + u₂ ^ 2)⁻¹) volume :=
      integrable_rpow_mul_one_add_sq_inv
        (by linarith [hF.v₂_lt_one]) (by linarith [hF.v₂_gt_neg_one])
    rw [Measure.volume_eq_prod]
    exact (h1.mul_prod h2).const_mul (C₁ * C₂ * M)
  have hG_meas : ∀ᶠ lam in atTop, AEStronglyMeasurable (G lam) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hf_int : IntegrableOn (fun u : ℝ × ℝ ↦ X.f (u.1 / lam, u.2 / lam ^ gamma))
        (S lam) volume :=
      integrableOn_rescale_piBox hlam (Real.rpow_pos_of_pos hlam gamma) X.integrable_f
    have hind_meas : AEStronglyMeasurable
        ((S lam).indicator (fun u : ℝ × ℝ ↦
          lam ^ (-v₁ - gamma * v₂) * X.f (u.1 / lam, u.2 / lam ^ gamma))) volume :=
      (IntegrableOn.integrable_indicator (hf_int.const_mul _)
        (measurableSet_Icc.prod measurableSet_Icc)).aestronglyMeasurable
    have hD1_meas : Measurable (D1 lam) := by
      let m1 : ℕ → ℝ → ℂ := fun n u₁ ↦
        ∑ t ∈ Finset.Icc (1 : ℤ) n, Complex.exp (Complex.I * (t : ℂ) * ((u₁ / lam : ℝ) : ℂ))
      have hm1 : ∀ n, Measurable (m1 n) := fun n ↦
        Finset.measurable_sum _ fun t _ ↦ (Complex.continuous_exp.comp (by fun_prop)).measurable
      have hD1_eq : D1 lam = fun u₁ ↦ (lam : ℂ)⁻¹ * m1 ⌊lam * x.1.1⌋.toNat u₁ *
          starRingEnd ℂ ((lam : ℂ)⁻¹ * m1 ⌊lam * y.1.1⌋.toNat u₁) := by
        ext u₁; simp only [D1, m1, dirichletSum_def]
      rw [hD1_eq]
      exact (measurable_const.mul (hm1 _)).mul
        (Complex.continuous_conj.measurable.comp (measurable_const.mul (hm1 _)))
    have hD2_meas : Measurable (D2 lam) := by
      let m2 : ℕ → ℝ → ℂ := fun n u₂ ↦
        ∑ t ∈ Finset.Icc (1 : ℤ) n,
          Complex.exp (Complex.I * (t : ℂ) * ((u₂ / lam ^ gamma : ℝ) : ℂ))
      have hm2 : ∀ n, Measurable (m2 n) := fun n ↦
        Finset.measurable_sum _ fun t _ ↦ (Complex.continuous_exp.comp (by fun_prop)).measurable
      have hD2_eq : D2 lam = fun u₂ ↦
          ((lam ^ gamma : ℝ) : ℂ)⁻¹ * m2 ⌊lam ^ gamma * x.1.2⌋.toNat u₂ *
            starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ * m2 ⌊lam ^ gamma * y.1.2⌋.toNat u₂) := by
        ext u₂; simp only [D2, m2, dirichletSum_def]
      rw [hD2_eq]
      exact (measurable_const.mul (hm2 _)).mul
        (Complex.continuous_conj.measurable.comp (measurable_const.mul (hm2 _)))
    have hprod_meas : Measurable (fun u : ℝ × ℝ ↦ (D1 lam u.1 * D2 lam u.2).re) :=
      Complex.continuous_re.measurable.comp
        ((hD1_meas.comp measurable_fst).mul (hD2_meas.comp measurable_snd))
    refine (hprod_meas.aestronglyMeasurable.mul hind_meas).congr (.of_forall fun u ↦ ?_)
    dsimp only [Pi.mul_apply, G]
    by_cases hu : u ∈ S lam
    · simp only [Set.indicator_of_mem hu]
    · simp only [Set.indicator_of_notMem hu, mul_zero]
  let L₁ : ℝ := max (max 1 (2 / x.1.1)) (max 1 (2 / y.1.1))
  let L₂ : ℝ := (max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2))) ^ gamma⁻¹
  have hG_bound : ∀ᶠ lam in atTop, ∀ᵐ u ∂volume, ‖G lam u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop (max 1 (max L₁ L₂))] with lam hlam
    have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
    have hL1 : L₁ ≤ lam ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlam)
    have hL2 : max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2)) ≤ lam ^ gamma := by
      have hle : L₂ ≤ lam := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlam)
      calc max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2))
          = L₂ ^ gamma := by
            dsimp only [L₂]
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hgamma.ne', Real.rpow_one]
        _ ≤ lam ^ gamma := Real.rpow_le_rpow (by positivity) hle hgamma.le
    have hqmp := quasiMeasurePreserving_rescale_piBox hlam_pos (Real.rpow_pos_of_pos hlam_pos gamma)
    have hM_S := hqmp.ae hM_ae
    filter_upwards [ae_axes_ne_zero, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)
      |>.mp hM_S] with u ⟨hu1, hu2⟩ hfu
    dsimp only [G]
    by_cases huS : u ∈ S lam
    · rw [Set.indicator_of_mem huS]
      have hu1_bd : |u.1| ≤ lam ^ (1 : ℝ) * Real.pi := by
        rw [Real.rpow_one, abs_le]
        exact ⟨by linarith [huS.1.1], by linarith [huS.1.2]⟩
      have hu2_bd : |u.2| ≤ lam ^ gamma * Real.pi := by
        rw [abs_le]
        exact ⟨by linarith [huS.2.1], by linarith [huS.2.2]⟩
      have hD1_bd : ‖D1 lam u.1‖ ≤ C₁ * (1 + u.1 ^ 2)⁻¹ := by
        simpa [D1, Real.rpow_one] using hbd1 zero_lt_one hL1 hu1_bd
      have hD2_bd : ‖D2 lam u.2‖ ≤ C₂ * (1 + u.2 ^ 2)⁻¹ := hbd2 hgamma hL2 hu2_bd
      have hre_bd : |(D1 lam u.1 * D2 lam u.2).re| ≤
          (C₁ * (1 + u.1 ^ 2)⁻¹) * (C₂ * (1 + u.2 ^ 2)⁻¹) :=
        (Complex.abs_re_le_norm _).trans ((norm_mul_le _ _).trans
          (mul_le_mul hD1_bd hD2_bd (norm_nonneg _) (by positivity)))
      have hpow1 : |u.1 / lam| ^ (-v₁) = lam ^ v₁ * |u.1| ^ (-v₁) := by
        rw [abs_div, abs_of_pos hlam_pos, Real.div_rpow (abs_nonneg _) hlam_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hlam_pos.le, neg_neg, mul_comm]
      have hpow2 : |u.2 / lam ^ gamma| ^ (-v₂) = lam ^ (gamma * v₂) * |u.2| ^ (-v₂) := by
        have hlg := Real.rpow_pos_of_pos hlam_pos gamma
        rw [abs_div, abs_of_pos hlg, Real.div_rpow (abs_nonneg _) hlg.le,
          div_eq_mul_inv, ← Real.rpow_neg hlg.le, ← Real.rpow_mul hlam_pos.le,
          show gamma * -(-v₂) = gamma * v₂ by ring, mul_comm]
      have hcancel : lam ^ (-v₁ - gamma * v₂) * (lam ^ v₁ * lam ^ (gamma * v₂)) = 1 := by
        rw [← Real.rpow_add hlam_pos, ← Real.rpow_add hlam_pos,
          show -v₁ - gamma * v₂ + (v₁ + gamma * v₂) = 0 by ring, Real.rpow_zero]
      have hf_bd : lam ^ (-v₁ - gamma * v₂) * X.f (u.1 / lam, u.2 / lam ^ gamma) ≤
          M * |u.1| ^ (-v₁) * |u.2| ^ (-v₂) := by
        calc lam ^ (-v₁ - gamma * v₂) * X.f (u.1 / lam, u.2 / lam ^ gamma)
            ≤ lam ^ (-v₁ - gamma * v₂) * (M * |u.1 / lam| ^ (-v₁) * |u.2 / lam ^ gamma| ^ (-v₂)) :=
              mul_le_mul_of_nonneg_left (hfu huS) (Real.rpow_nonneg hlam_pos.le _)
          _ = (lam ^ (-v₁ - gamma * v₂) * (lam ^ v₁ * lam ^ (gamma * v₂))) *
                (M * |u.1| ^ (-v₁) * |u.2| ^ (-v₂)) := by
              rw [hpow1, hpow2]; ring
          _ = M * |u.1| ^ (-v₁) * |u.2| ^ (-v₂) := by rw [hcancel, one_mul]
      have hf_nn : 0 ≤ lam ^ (-v₁ - gamma * v₂) * X.f (u.1 / lam, u.2 / lam ^ gamma) :=
        mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (X.nonneg_f _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
      calc |(D1 lam u.1 * D2 lam u.2).re| *
            (lam ^ (-v₁ - gamma * v₂) * X.f (u.1 / lam, u.2 / lam ^ gamma))
          ≤ ((C₁ * (1 + u.1 ^ 2)⁻¹) * (C₂ * (1 + u.2 ^ 2)⁻¹)) *
              (M * |u.1| ^ (-v₁) * |u.2| ^ (-v₂)) :=
            mul_le_mul hre_bd hf_bd hf_nn (by positivity)
        _ = bound u := by dsimp only [bound]; ring
    · rw [Set.indicator_of_notMem huS, norm_zero]
      dsimp only [bound]; positivity
  let limitVal : ℝ × ℝ → ℝ := fun u ↦
    (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
      ((if |v₁| / |v₂| < gamma then L (1, 0)
          else if gamma < |v₁| / |v₂| then L (0, 1) else L u) *
        |u.1| ^ (-v₁) * |u.2| ^ (-v₂))
  have hG_lim : ∀ᵐ u ∂volume, Tendsto (fun lam ↦ G lam u) atTop (𝓝 (limitVal u)) := by
    filter_upwards [ae_axes_ne_zero] with u ⟨hu1, hu2⟩
    have hD1_lim : Tendsto (fun lam ↦ D1 lam u.1) atTop (𝓝 (pairKernel1D x.1.1 y.1.1 u.1)) := by
      simpa only [D1, Real.rpow_one] using
        tendsto_dirichlet_pair_complex zero_lt_one x.2.1 y.2.1 hu1
    have hD2_lim : Tendsto (fun lam ↦ D2 lam u.2) atTop (𝓝 (pairKernel1D x.1.2 y.1.2 u.2)) :=
      tendsto_dirichlet_pair_complex hgamma x.2.2 y.2.2 hu2
    have hre_lim : Tendsto (fun lam ↦ (D1 lam u.1 * D2 lam u.2).re) atTop
        (𝓝 (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re) :=
      (Complex.continuous_re.tendsto _).comp (hD1_lim.mul hD2_lim)
    have h_ev_S : ∀ᶠ lam in atTop, u ∈ S lam := by
      have h1 : ∀ᶠ lam in atTop, |u.1| / Real.pi < lam := eventually_gt_atTop (|u.1| / Real.pi)
      have h2 : ∀ᶠ lam in atTop, |u.2| / Real.pi < lam ^ gamma :=
        (tendsto_rpow_atTop hgamma).eventually (eventually_gt_atTop (|u.2| / Real.pi))
      filter_upwards [h1, h2] with lam hlam1 hlam2
      have hpi1 : |u.1| ≤ lam * Real.pi := by
        have := (div_lt_iff₀ Real.pi_pos).mp hlam1; linarith
      have hpi2 : |u.2| ≤ lam ^ gamma * Real.pi := by
        have := (div_lt_iff₀ Real.pi_pos).mp hlam2; linarith
      exact ⟨⟨by linarith [abs_le.mp hpi1 |>.1], by linarith [abs_le.mp hpi1 |>.2]⟩,
        ⟨by linarith [abs_le.mp hpi2 |>.1], by linarith [abs_le.mp hpi2 |>.2]⟩⟩
    refine (hre_lim.mul (tendsto_f_rescale_fhyp hF hgamma hu1 hu2)).congr' ?_
    filter_upwards [h_ev_S] with lam huS
    dsimp only [G]
    rw [Set.indicator_of_mem huS]
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    bound hG_meas hG_bound hbound_int hG_lim
  have hcov_eq : (fun lam ↦ scaledCov X.f (fun l _ ↦ hypNorm v₁ v₂ gamma l) lam gamma x y) =ᶠ[atTop]
      fun lam ↦ ∫ u : ℝ × ℝ, G lam u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam gamma
    have hresc := integral_piBox_rescale hlam hlg fun v : ℝ × ℝ ↦
      (dirichletSum ⌊lam * x.1.1⌋.toNat v.1 *
        starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat v.1) *
        dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat v.2 *
        starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat v.2) *
        (X.f v : ℂ)).re
    rw [scaledCov_def, hypNorm_def]
    have hfac : (lam ^ hypH v₁ v₂ gamma) ^ (-2 : ℤ) * (lam * lam ^ gamma)⁻¹ =
        lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma)) * lam ^ (-v₁ - gamma * v₂) := by
      have hH_eq : hypH v₁ v₂ gamma = (1 + v₁) / 2 + gamma * ((1 + v₂) / 2) := by
        rw [hypH_def, hypH1_def, hypH2_def]
      have h1 : (lam ^ hypH v₁ v₂ gamma) ^ (-2 : ℤ) = lam ^ (-(2 * hypH v₁ v₂ gamma)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le]
        congr 1; push_cast; ring
      have h2 : (lam * lam ^ gamma)⁻¹ = lam ^ (-1 - gamma) := by
        rw [mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg hlam.le, ← Real.rpow_add hlam]; rfl
      rw [h1, h2, ← Real.rpow_add hlam, ← Real.rpow_add hlam, ← Real.rpow_add hlam, hH_eq]
      congr 1; ring
    have hint_eq : ∫ v in piBox,
          (dirichletSum ⌊lam * x.1.1⌋.toNat v.1 *
            starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat v.1) *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat v.2 *
            starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat v.2) *
            (X.f v : ℂ)).re =
        (lam * lam ^ gamma)⁻¹ * ∫ u in S lam,
          (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam) *
            starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)) *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma) *
            starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)) *
            (X.f (u.1 / lam, u.2 / lam ^ gamma) : ℂ)).re := by
      have hm_ne : lam * lam ^ gamma ≠ 0 := (mul_pos hlam hlg).ne'
      exact (eq_inv_mul_iff_mul_eq₀ hm_ne).mpr hresc
    rw [hint_eq, ← mul_assoc, hfac, ← integral_const_mul,
      ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [G]
    by_cases huS : u ∈ S lam
    · have huS' : u ∈ Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
          Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi) := huS
      rw [Set.indicator_of_mem huS', Set.indicator_of_mem huS]
      have hlamC1 : (((lam ^ (-2 : ℝ) : ℝ) : ℂ)) = (lam : ℂ)⁻¹ * (lam : ℂ)⁻¹ := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_cast, Real.rpow_intCast, zpow_neg, zpow_two,
          Complex.ofReal_inv, Complex.ofReal_mul, mul_inv]
      have hlamC2 : (((lam ^ (-(2 * gamma)) : ℝ) : ℂ)) =
          ((lam ^ gamma : ℝ) : ℂ)⁻¹ * ((lam ^ gamma : ℝ) : ℂ)⁻¹ := by
        rw [show -(2 * gamma) = gamma * (-2 : ℝ) by ring, Real.rpow_mul hlam.le,
          show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_cast, Real.rpow_intCast, zpow_neg, zpow_two,
          Complex.ofReal_inv, Complex.ofReal_mul, mul_inv]
      have hre_core : (lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma))) *
          (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam) *
            starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)) *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma) *
            starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)) *
            (X.f (u.1 / lam, u.2 / lam ^ gamma) : ℂ)).re =
          (D1 lam u.1 * D2 lam u.2).re * X.f (u.1 / lam, u.2 / lam ^ gamma) := by
        rw [← Complex.re_ofReal_mul]
        have hmulC : ((lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma)) : ℝ) : ℂ) *
            (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam) *
              starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)) *
              dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma) *
              starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)) *
              (X.f (u.1 / lam, u.2 / lam ^ gamma) : ℂ)) =
            D1 lam u.1 * D2 lam u.2 * (X.f (u.1 / lam, u.2 / lam ^ gamma) : ℂ) := by
          rw [Complex.ofReal_mul, hlamC1, hlamC2]
          dsimp only [D1, D2]
          rw [map_mul, map_mul, map_inv₀, map_inv₀, Complex.conj_ofReal, Complex.conj_ofReal]
          ring
        rw [hmulC, mul_comm (D1 lam u.1 * D2 lam u.2), Complex.re_ofReal_mul, mul_comm]
      calc lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma)) * lam ^ (-v₁ - gamma * v₂) *
            (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam) *
              starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)) *
              dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma) *
              starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)) *
              (X.f (u.1 / lam, u.2 / lam ^ gamma) : ℂ)).re
          = lam ^ (-v₁ - gamma * v₂) * ((lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma))) *
              (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam) *
                starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)) *
                dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma) *
                starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)) *
                (X.f (u.1 / lam, u.2 / lam ^ gamma) : ℂ)).re) := by ring
        _ = lam ^ (-v₁ - gamma * v₂) *
              ((D1 lam u.1 * D2 lam u.2).re * X.f (u.1 / lam, u.2 / lam ^ gamma)) := by
            rw [hre_core]
        _ = (D1 lam u.1 * D2 lam u.2).re *
              (lam ^ (-v₁ - gamma * v₂) * X.f (u.1 / lam, u.2 / lam ^ gamma)) := by ring
    · have huS' : u ∉ Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
          Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi) := huS
      rw [Set.indicator_of_notMem huS', Set.indicator_of_notMem huS]
  have hlim_eq : ∫ u : ℝ × ℝ, limitVal u =
      if gamma = hypGamma0 v₁ v₂ then spectralKernel2D (hypSpectralWeight v₁ v₂ L) x y
      else hypKappaSq v₁ v₂ gamma L * fbsKernel2D (hypH1 v₁) (hypH2 v₂) x y := by
    by_cases hcrit : gamma = hypGamma0 v₁ v₂
    · simp only [hcrit, ↓reduceIte, spectralKernel2D_def]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      have hgt_f : ¬ |v₁| / |v₂| < gamma := by rw [hcrit, hypGamma0_def]; exact lt_irrefl _
      have hlt_f : ¬ gamma < |v₁| / |v₂| := by rw [hcrit, hypGamma0_def]; exact lt_irrefl _
      simp only [limitVal, hgt_f, hlt_f, ↓reduceIte, hypSpectralWeight_def]
    · simp only [hcrit, ↓reduceIte]
      have hcrit' : gamma ≠ |v₁| / |v₂| := by simpa [hypGamma0_def] using hcrit
      have hL_eq : ∀ u : ℝ × ℝ,
          (if |v₁| / |v₂| < gamma then L (1, 0)
            else if gamma < |v₁| / |v₂| then L (0, 1) else L u) =
          (if |v₁| / |v₂| < gamma then L (1, 0) else L (0, 1)) := fun u ↦ by
        rcases lt_or_gt_of_ne hcrit' with hlt | hgt
        · simp [hlt, hlt.not_gt]
        · simp [hgt]
      have h_pull : (fun u : ℝ × ℝ ↦ limitVal u) = fun u ↦
          (if |v₁| / |v₂| < gamma then L (1, 0) else L (0, 1)) *
            ((pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
              (|u.1| ^ (1 - 2 * hypH1 v₁) * |u.2| ^ (1 - 2 * hypH2 v₂))) := by
        ext u
        dsimp only [limitVal]
        rw [hL_eq u, show 1 - 2 * hypH1 v₁ = -v₁ by rw [hypH1_def]; ring,
          show 1 - 2 * hypH2 v₂ = -v₂ by rw [hypH2_def]; ring]
        ring
      rw [h_pull, integral_const_mul, ← spectralKernel2D_def,
        spectralKernel2D_rpow_prod hH₁0 hH₁1 hH₂0 hH₂1, hypKappaSq_def]
      ring
  rw [hlim_eq] at hDCT
  exact hDCT.congr' hcov_eq.symm

end HyperbolicConvergence

section HyperbolicLindebergAndTheorem4

/-- Verification of the Lindeberg condition `\eqref{LindX}` under `AssumptionFHyp`
using `tendsto_linearWeightsSup_of_hyp`. -/
theorem tendsto_linearWeightsSup_fhyp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) {v₁ v₂ gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFHyp v₁ v₂ L X.f) (hgamma : 0 < gamma) (x : PosQuad) :
    Tendsto (fun lam ↦ (hypNorm v₁ v₂ gamma lam)⁻¹ * LinearWeightsSup X.a lam gamma x)
      atTop (𝓝 0) := by
  obtain ⟨M, _, hM_ae⟩ := ae_bound_fhyp_piBox hF
  have h1 : max 0 (v₁ / 2) < hypH1 v₁ := by
    rw [hypH1_def]
    rcases le_or_gt v₁ 0 with h | h
    · rw [max_eq_left (by linarith)]; linarith [hF.v₁_gt_neg_one]
    · rw [max_eq_right (by linarith)]; linarith
  have h2 : max 0 (v₂ / 2) < hypH2 v₂ := by
    rw [hypH2_def]
    rcases le_or_gt v₂ 0 with h | h
    · rw [max_eq_left (by linarith)]; linarith [hF.v₂_gt_neg_one]
    · rw [max_eq_right (by linarith)]; linarith
  have hH_gt : max 0 (v₁ / 2) + gamma * max 0 (v₂ / 2) < hypH v₁ v₂ gamma := by
    rw [hypH_def]
    nlinarith
  exact tendsto_linearWeightsSup_of_hyp X hgamma hF.v₁_gt_neg_one hF.v₁_lt_one
    hF.v₂_gt_neg_one hF.v₂_lt_one hM_ae hH_gt (.of_forall fun _ ↦ le_rfl) x

private lemma isGaussianProcess_smul_fbs {H₁ H₂ : ℝ}
    (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1) (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) (κ : ℝ) :
    IsGaussianProcess (fun x (ω : PosQuad → ℝ) ↦ κ * ω x)
      (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1) := by
  have hGP : IsGaussianProcess (fun x (ω : PosQuad → ℝ) ↦ ω x)
      (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1) :=
    isGaussianProcess_eval_gaussianProcessLaw 0 _ _
  simpa only [smul_eq_mul] using hGP.smul (fun _ ↦ κ)

private lemma isNontrivialRF_smul_fbs {H₁ H₂ κ : ℝ}
    (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1) (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) (hκ : 0 < κ) :
    IsNontrivialRF (fun x ω ↦ κ * ω x) (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1) := by
  let P_fbs := fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1
  let x₀ : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
  refine ⟨x₀, ?_⟩
  have hGP := isGaussianProcess_smul_fbs hH₁0 hH₁1 hH₂0 hH₂1 κ
  have hmean : ∫ ω : PosQuad → ℝ, κ * ω x₀ ∂P_fbs = 0 := by
    rw [integral_const_mul, show P_fbs = fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1 from rfl,
      fractionalBrownianSheetLaw_def, integral_eval_gaussianProcessLaw, Pi.zero_apply, mul_zero]
  have hcov : cov[fun ω : PosQuad → ℝ ↦ κ * ω x₀, fun ω ↦ κ * ω x₀; P_fbs] = κ ^ 2 := by
    rw [covariance_const_mul_left, covariance_const_mul_right,
      show P_fbs = fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1 from rfl,
      fractionalBrownianSheetLaw_def, covariance_eval_gaussianProcessLaw,
      fbsKernel2D_self hH₁0 hH₂0 x₀]
    simp only [x₀, mkPosQuad_fst, mkPosQuad_snd, Real.one_rpow, mul_one]
    ring
  have hvar : Var[fun ω : PosQuad → ℝ ↦ κ * ω x₀; P_fbs] = κ ^ 2 := by
    rw [← covariance_self (measurable_const.mul (measurable_pi_apply x₀)).aemeasurable]
    exact hcov
  rw [(hGP.hasGaussianLaw_eval x₀).map_eq_gaussianReal, hmean, hvar,
    ← gaussianReal_zero_var 0, ne_eq, gaussianReal_ext_iff]
  rintro ⟨_, hv⟩
  exact (pow_pos hκ 2).not_ge (Real.toNNReal_eq_zero.mp hv)

/-- Unbalanced FDD scaling limit in Theorem 4 (`\label{farimaLM}`) for
$\gamma \ne |\upsilon_1|/|\upsilon_2|$. -/
theorem tendstoFDD_of_FHyp_ne {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFHyp v₁ v₂ L X.f) (hgamma : 0 < gamma) (hne : gamma ≠ hypGamma0 v₁ v₂) :
    let hH₁0 := (hypH1_pos hF.v₁_gt_neg_one).le
    let hH₁1 := (hypH1_lt_one hF.v₁_lt_one).le
    let hH₂0 := (hypH2_pos hF.v₂_gt_neg_one).le
    let hH₂1 := (hypH2_lt_one hF.v₂_lt_one).le
    TendstoFDD (fun lam x ω ↦ (hypNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
      (fun x ω ↦ Real.sqrt (hypKappaSq v₁ v₂ gamma L) * ω x)
      (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1) := by
  intro hH₁0 hH₁1 hH₂0 hH₂1
  let κ : ℝ := Real.sqrt (hypKappaSq v₁ v₂ gamma L)
  have hκ_sq : κ ^ 2 = hypKappaSq v₁ v₂ gamma L :=
    Real.sq_sqrt (hypKappaSq_pos hF).le
  have hRlim : ∀ x y : PosQuad,
      Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ hypNorm v₁ v₂ gamma l) lam gamma x y) atTop
        (𝓝 (hypKappaSq v₁ v₂ gamma L * fbsKernel2D (hypH1 v₁) (hypH2 v₂) x y)) := fun x y ↦ by
    simpa only [hne, ↓reduceIte] using tendsto_scaledCov_fhyp X hF hgamma x y
  have hd_ne : ∀ᶠ lam in atTop, hypNorm v₁ v₂ gamma lam ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [hypNorm_def]
    exact (Real.rpow_pos_of_pos hlam _).ne'
  refine tendstoFDD_partialSum_of_cov_lindeberg_eq X hgamma hd_ne hRlim
    (tendsto_linearWeightsSup_fhyp X hF hgamma)
    (V := fun x (ω : PosQuad → ℝ) ↦ κ * ω x)
    (fun x ↦ measurable_const.mul (measurable_pi_apply x))
    (isGaussianProcess_smul_fbs hH₁0 hH₁1 hH₂0 hH₂1 κ)
    (fun x ↦ by
      rw [integral_const_mul, fractionalBrownianSheetLaw_def, integral_eval_gaussianProcessLaw,
        Pi.zero_apply, mul_zero])
    (fun x y ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, fractionalBrownianSheetLaw_def,
        covariance_eval_gaussianProcessLaw, ← mul_assoc, ← sq, hκ_sq])

/-- Well-balanced FDD scaling limit in Theorem 4 (`\label{farimaLM}`) at the critical exponent
$\gamma = |\upsilon_1|/|\upsilon_2|$. -/
theorem tendstoFDD_of_FHyp_crit {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFHyp v₁ v₂ L X.f) :
    TendstoFDD
      (fun lam x ω ↦ (hypNorm v₁ v₂ (hypGamma0 v₁ v₂) lam)⁻¹ *
        partialSum X.X lam (hypGamma0 v₁ v₂) x ω)
      P (fun x ω ↦ ω x)
      (spectralGaussianLaw (hypSpectralWeight_nonneg hF)
        (integrable_hypSpectralWeight_sinc_bound hF)) := by
  let gamma := hypGamma0 v₁ v₂
  have hgamma : 0 < gamma := hypGamma0_pos hF.v₁_ne_zero hF.v₂_ne_zero
  have hRlim : ∀ x y : PosQuad,
      Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ hypNorm v₁ v₂ gamma l) lam gamma x y) atTop
        (𝓝 (spectralKernel2D (hypSpectralWeight v₁ v₂ L) x y)) := fun x y ↦ by
    simpa only [gamma, ↓reduceIte] using tendsto_scaledCov_fhyp X hF hgamma x y
  have hd_ne : ∀ᶠ lam in atTop, hypNorm v₁ v₂ gamma lam ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [hypNorm_def]
    exact (Real.rpow_pos_of_pos hlam _).ne'
  refine tendstoFDD_partialSum_of_cov_lindeberg_eq X hgamma hd_ne hRlim
    (tendsto_linearWeightsSup_fhyp X hF hgamma)
    (fun x ↦ measurable_pi_apply x)
    (by rw [spectralGaussianLaw_def]; exact isGaussianProcess_eval_gaussianProcessLaw 0 _ _)
    (fun x ↦ by rw [spectralGaussianLaw_def]; exact integral_eval_gaussianProcessLaw 0 _ _ x)
    (fun x y ↦ by rw [spectralGaussianLaw_def]; exact covariance_eval_gaussianProcessLaw 0 _ _ x y)

/-- Absence of scaling transition (Theorem 4, `\label{farimaLM}`) under `AssumptionFHyp`, proved
via convergence of types (`eqFDD_of_tendstoFDD_gaussian`). -/
theorem not_exhibitsScalingTransition_of_FHyp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ : ℝ}
    {L : ℝ × ℝ → ℝ} (hF : AssumptionFHyp v₁ v₂ L X.f) :
    ¬ ExhibitsScalingTransition P X.X := by
  rintro ⟨_, gamma₀, Ωp, Ωm, mΩp, mΩm, Pp, Pm, hPp, hPm, Vp, Vm,
    hgamma₀, hVp_nt, hVm_nt, hgt, hlt, hne⟩
  let hH₁0 := (hypH1_pos hF.v₁_gt_neg_one).le
  let hH₁1 := (hypH1_lt_one hF.v₁_lt_one).le
  let hH₂0 := (hypH2_pos hF.v₂_gt_neg_one).le
  let hH₂1 := (hypH2_lt_one hF.v₂_lt_one).le
  let P_fbs := fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1
  let γ_crit := hypGamma0 v₁ v₂
  have hγ_crit : 0 < γ_crit := hypGamma0_pos hF.v₁_ne_zero hF.v₂_ne_zero
  let γ₁ : ℝ := min (gamma₀ / 2) (γ_crit / 2)
  let γ₂ : ℝ := max (gamma₀ + 1) (γ_crit + 1)
  have hγ₁_pos : 0 < γ₁ := lt_min (half_pos hgamma₀) (half_pos hγ_crit)
  have hγ₁_lt₀ : γ₁ < gamma₀ := (min_le_left _ _).trans_lt (half_lt_self hgamma₀)
  have hγ₁_ne : γ₁ ≠ γ_crit := ((min_le_right _ _).trans_lt (half_lt_self hγ_crit)).ne
  have hγ₂_gt₀ : gamma₀ < γ₂ := (lt_add_one gamma₀).trans_le (le_max_left _ _)
  have hγ₂_pos : 0 < γ₂ := lt_trans hgamma₀ hγ₂_gt₀
  have hγ₂_ne : γ₂ ≠ γ_crit := ((lt_add_one γ_crit).trans_le (le_max_right _ _)).ne'
  obtain ⟨dp, hTp⟩ := hgt γ₂ hγ₂_gt₀
  obtain ⟨dm, hTm⟩ := hlt γ₁ hγ₁_pos hγ₁_lt₀
  let κp : ℝ := Real.sqrt (hypKappaSq v₁ v₂ γ₂ L)
  let κm : ℝ := Real.sqrt (hypKappaSq v₁ v₂ γ₁ L)
  have hκp_pos : 0 < κp := Real.sqrt_pos.mpr (hypKappaSq_pos hF)
  have hκm_pos : 0 < κm := Real.sqrt_pos.mpr (hypKappaSq_pos hF)
  have hvar_pos : ∀ (κ : ℝ), 0 < κ → ∀ x : PosQuad,
      0 < Var[fun ω : PosQuad → ℝ ↦ κ * ω x; P_fbs] := fun κ hκ x ↦ by
    have hcov : cov[fun ω : PosQuad → ℝ ↦ κ * ω x, fun ω ↦ κ * ω x; P_fbs] =
        κ ^ 2 * (x.1.1 ^ (2 * hypH1 v₁) * x.1.2 ^ (2 * hypH2 v₂)) := by
      rw [covariance_const_mul_left, covariance_const_mul_right,
        show P_fbs = fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1 from rfl,
        fractionalBrownianSheetLaw_def, covariance_eval_gaussianProcessLaw,
        fbsKernel2D_self hH₁0 hH₂0 x]
      ring
    rw [← covariance_self (measurable_const.mul (measurable_pi_apply x)).aemeasurable, hcov]
    exact mul_pos (pow_pos hκ 2)
      (mul_pos (Real.rpow_pos_of_pos x.2.1 _) (Real.rpow_pos_of_pos x.2.2 _))
  obtain ⟨ap, hap, hEq_p⟩ := eqFDD_of_tendstoFDD_gaussian
    (tendstoFDD_of_FHyp_ne X hF hγ₂_pos hγ₂_ne) hTp
    (V₁ := fun x (ω : PosQuad → ℝ) ↦ κp * ω x)
    (fun x ↦ measurable_const.mul (measurable_pi_apply x))
    (isGaussianProcess_smul_fbs hH₁0 hH₁1 hH₂0 hH₂1 κp)
    (fun x ↦ by
      rw [integral_const_mul, fractionalBrownianSheetLaw_def, integral_eval_gaussianProcessLaw,
        Pi.zero_apply, mul_zero])
    (hvar_pos κp hκp_pos) hVp_nt
  obtain ⟨am, ham, hEq_m⟩ := eqFDD_of_tendstoFDD_gaussian
    (tendstoFDD_of_FHyp_ne X hF hγ₁_pos hγ₁_ne) hTm
    (V₁ := fun x (ω : PosQuad → ℝ) ↦ κm * ω x)
    (fun x ↦ measurable_const.mul (measurable_pi_apply x))
    (isGaussianProcess_smul_fbs hH₁0 hH₁1 hH₂0 hH₂1 κm)
    (fun x ↦ by
      rw [integral_const_mul, fractionalBrownianSheetLaw_def, integral_eval_gaussianProcessLaw,
        Pi.zero_apply, mul_zero])
    (hvar_pos κm hκm_pos) hVm_nt
  let a : ℝ := (ap * κp) / (am * κm)
  have ha : 0 < a := div_pos (mul_pos hap hκp_pos) (mul_pos ham hκm_pos)
  refine hne a ha fun I ↦ ?_
  let S : (I → ℝ) → (I → ℝ) := fun f i ↦ a * f i
  have hS : Measurable S :=
    (continuous_pi fun _ ↦ continuous_const.mul (continuous_apply _)).measurable
  have hm_Vm : AEMeasurable (fun ω ↦ I.restrict (Vm · ω)) Pm := (hTm I).aemeasurable_limit
  have hm_fbs : Measurable (fun ω : PosQuad → ℝ ↦ I.restrict fun x ↦ am * (κm * ω x)) :=
    measurable_pi_iff.mpr fun i ↦
      measurable_const.mul (measurable_const.mul (measurable_pi_apply i.1))
  have hmap_m := congrArg (Measure.map S) (hEq_m I)
  rw [AEMeasurable.map_map_of_aemeasurable hS.aemeasurable hm_Vm,
    Measure.map_map hS hm_fbs] at hmap_m
  have hc_lhs : S ∘ (fun ω ↦ I.restrict (Vm · ω)) = fun ω ↦ I.restrict fun x ↦ a * Vm x ω := by
    ext ω i; simp [S, Finset.restrict_def]
  have hc_rhs : S ∘ (fun ω : PosQuad → ℝ ↦ I.restrict fun x ↦ am * (κm * ω x)) =
      fun ω ↦ I.restrict fun x ↦ ap * (κp * ω x) := by
    ext ω i
    simp only [Function.comp_apply, S, Finset.restrict_def, a]
    field_simp [(mul_pos ham hκm_pos).ne']
  rw [hc_lhs, hc_rhs] at hmap_m
  exact (hEq_p I).trans hmap_m.symm

/-- Theorem 4 (`\label{farimaLM}`): under `AssumptionFHyp`, normalized partial sums converge in
finite-dimensional distributions for every $\gamma > 0$ to a non-trivial scaling limit (a multiple
of $B_{H_1, H_2}$ when $\gamma \ne |\upsilon_1|/|\upsilon_2|$, and $V_{0,\mathrm{hyp}}$ at
$\gamma = |\upsilon_1|/|\upsilon_2|$), and $X$ does not exhibit scaling transition. -/
theorem farimaLM {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (X : LinearRandomField2D P) {v₁ v₂ : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFHyp v₁ v₂ L X.f) :
    let hH₁0 := (hypH1_pos hF.v₁_gt_neg_one).le
    let hH₁1 := (hypH1_lt_one hF.v₁_lt_one).le
    let hH₂0 := (hypH2_pos hF.v₂_gt_neg_one).le
    let hH₂1 := (hypH2_lt_one hF.v₂_lt_one).le
    (∀ gamma : ℝ, 0 < gamma → gamma ≠ hypGamma0 v₁ v₂ →
      IsNontrivialRF (fun x ω ↦ Real.sqrt (hypKappaSq v₁ v₂ gamma L) * ω x)
        (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1) ∧
      TendstoFDD (fun lam x ω ↦ (hypNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
        (fun x ω ↦ Real.sqrt (hypKappaSq v₁ v₂ gamma L) * ω x)
        (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1)) ∧
    (IsNontrivialRF (fun x ω ↦ ω x)
      (spectralGaussianLaw (hypSpectralWeight_nonneg hF)
        (integrable_hypSpectralWeight_sinc_bound hF)) ∧
      TendstoFDD
        (fun lam x ω ↦ (hypNorm v₁ v₂ (hypGamma0 v₁ v₂) lam)⁻¹ *
          partialSum X.X lam (hypGamma0 v₁ v₂) x ω)
        P (fun x ω ↦ ω x)
        (spectralGaussianLaw (hypSpectralWeight_nonneg hF)
          (integrable_hypSpectralWeight_sinc_bound hF))) ∧
    ¬ ExhibitsScalingTransition P X.X := by
  intro hH₁0 hH₁1 hH₂0 hH₂1
  refine ⟨fun gamma hgamma hne ↦ ⟨isNontrivialRF_smul_fbs hH₁0 hH₁1 hH₂0 hH₂1
      (Real.sqrt_pos.mpr (hypKappaSq_pos hF)), tendstoFDD_of_FHyp_ne X hF hgamma hne⟩,
    ⟨isNontrivialRF_spectralGaussianLaw _ _ fun u hu ↦ by
      rw [hypSpectralWeight_def]
      have hu_ne : u ≠ (0, 0) := fun h0 ↦ by
        have := hu.1.1; rw [h0] at this; exact lt_irrefl 0 this
      exact mul_pos (mul_pos (hF.pos_L u hu_ne) (Real.rpow_pos_of_pos (abs_pos.mpr hu.1.1.ne') _))
        (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.1.ne') _),
    tendstoFDD_of_FHyp_crit X hF⟩,
    not_exhibitsScalingTransition_of_FHyp X hF⟩

end HyperbolicLindebergAndTheorem4

end Papers.arxiv_2301_02015
