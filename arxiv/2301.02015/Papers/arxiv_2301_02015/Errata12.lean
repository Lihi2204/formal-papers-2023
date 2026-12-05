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

public import Papers.arxiv_2301_02015.ErrataBase
public import Papers.arxiv_2301_02015.LongRangeDependence
public import Papers.arxiv_2301_02015.NegativeDependence
public import Papers.arxiv_2301_02015.Realization

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2301_02015.RadialIntegrability
import Papers.arxiv_2301_02015.SpectralLimits
import Papers.arxiv_2301_02015.WitnessesAndRemarks

/-!
# Counterexamples for Source-Paper Discrepancies (Notes 1--2) in `arXiv:2301.02015`

Constructs compiling counterexamples on concrete `canonicalLinearRandomField2D` realizations over
`canonicalGaussMeasure` refuting the first two literal discrepancies in Donatas Surgailis, *Scaling
transition for singular linear random fields on $\mathbb{Z}^2$: spectral approach*
(`arXiv:2301.02015`):

1. **Erratum 1** (`\eqref{kappa1}` at TeX line 962 and symmetric lines 978--979): refutes
   $\kappa_+^2 = 4\pi L(1,0)\gamma\upsilon_2$ (resp. $\kappa_-^2 = 4\pi L(0,1)\upsilon_1$), where
   the true asymptotic variances are $4\pi L(1,0)(\gamma\upsilon_2 - 1)$ and
   $4\pi L(0,1)(\upsilon_1 - \gamma)$.
2. **Erratum 2** (`\eqref{VgammaD}` at TeX line 1075 and `\eqref{V0neg}` at TeX line 1059): refutes
   the $(\log_+ \lambda)^{1/2}$ factor across all $H_1^+ = 0$ (resp. $H_2^- = 0$) regimes via a
   $(\upsilon_1, \upsilon_2) = (2, 2)$ realization whose literal normalization collapses to $0$, and
   refutes the two-term independent sum in `\eqref{V0neg}` when exactly one $\upsilon_i = 1$.

## Main declarations
- `erratum1_kappa1_counterexample`, `erratum1_kappa2_symm_counterexample`
- `erratum2_nd_log_locus_counterexample`, `erratum2_nd_crit_collapse_counterexample`

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: lines 962, 978--979, 1059, 1075.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

local instance instIsProbabilityMeasureCanonicalGaussErrata12 :
    IsProbabilityMeasure canonicalGaussMeasure :=
  isProbabilityMeasure_canonicalGaussMeasure

local instance instIsProbabilityMeasureFbsErrata12 {H₁ H₂ : ℝ}
    (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1) (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) :
    IsProbabilityMeasure (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1) := by
  rw [fractionalBrownianSheetLaw_def]
  exact inferInstanceAs (IsProbabilityMeasure (gaussianProcessLaw 0 _ _))

private lemma anisoRadial_continuous_errata12 (v₁ v₂ : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    Continuous (anisoRadial v₁ v₂) := by
  have h : anisoRadial v₁ v₂ = fun x : ℝ × ℝ ↦ |x.1| ^ v₁ + |x.2| ^ v₂ :=
    funext (anisoRadial_def _ _)
  rw [h]
  exact ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hv₁.le).add
    ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hv₂.le)

private lemma map_sqrt_mul_fbs_one {H₁ H₂ c : ℝ}
    (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1) (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) (hc : 0 ≤ c) :
    (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1).map
        (fun ω : PosQuad → ℝ ↦ Real.sqrt c * ω (mkPosQuad 1 1 zero_lt_one zero_lt_one)) =
      gaussianReal 0 c.toNNReal := by
  let one : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
  have heval : (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1).map (fun ω : PosQuad → ℝ ↦ ω one) =
      gaussianReal 0 (1 : ℝ).toNNReal := by
    rw [fractionalBrownianSheetLaw_def, map_eval_gaussianProcessLaw, fbsKernel2D_self hH₁0 hH₂0 one]
    simp [one]
  have hcomp : (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1).map
      (fun ω : PosQuad → ℝ ↦ Real.sqrt c * ω one) =
      ((fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1).map
        (fun ω : PosQuad → ℝ ↦ ω one)).map (fun r : ℝ ↦ Real.sqrt c * r) :=
    (Measure.map_map (measurable_const.mul measurable_id) (measurable_pi_apply one)).symm
  rw [hcomp, heval, gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp [Real.sq_sqrt hc, Real.coe_toNNReal c hc]

private lemma assumptionFLRD_inv_anisoRadial {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hup : 1 < anisoOrder v₁ v₂)
    (hf_nn : ∀ u, 0 ≤ (anisoRadial v₁ v₂ u)⁻¹)
    (hf_int : IntegrableOn (fun u ↦ (anisoRadial v₁ v₂ u)⁻¹) piBox volume)
    (hf_even : ∀ u ∈ piBox, (anisoRadial v₁ v₂ (-u.1, -u.2))⁻¹ = (anisoRadial v₁ v₂ u)⁻¹) :
    AssumptionFLRD v₁ v₂ (fun _ ↦ 1)
      (canonicalLinearRandomField2D (fun u ↦ (anisoRadial v₁ v₂ u)⁻¹)
        hf_nn hf_int hf_even).f :=
  { v₁_pos := hv₁
    v₂_pos := hv₂
    upsilon_gt_one := hup
    cont_L := continuousOn_const
    pos_L := fun _ _ ↦ zero_lt_one
    even_L := fun _ ↦ rfl
    inv_L := fun _ _ _ _ ↦ rfl
    asymp_f := tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ by
      have hρ := (anisoRadial_pos_of_ne_zero hv₁ hv₂ hx).ne'
      simp [canonicalLinearRandomField2D_f, inv_mul_cancel₀ hρ])
    bdd_away := fun delta hdelta ↦ by
      let c := min ((delta / 2) ^ v₁) ((delta / 2) ^ v₂)
      have hc : 0 < c := lt_min (by positivity) (by positivity)
      refine ⟨c⁻¹, fun x _ hx ↦ ?_⟩
      simpa [canonicalLinearRandomField2D_f] using
        inv_anti₀ hc (anisoRadial_ge_min_of_delta_lt hv₁ hv₂ hdelta hx) }

private lemma assumptionFND_anisoRadial {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hf_nn : ∀ u, 0 ≤ anisoRadial v₁ v₂ u)
    (hf_int : IntegrableOn (anisoRadial v₁ v₂) piBox volume)
    (hf_even : ∀ u ∈ piBox, anisoRadial v₁ v₂ (-u.1, -u.2) = anisoRadial v₁ v₂ u) :
    AssumptionFND v₁ v₂ (fun _ ↦ 1)
      (canonicalLinearRandomField2D (anisoRadial v₁ v₂) hf_nn hf_int hf_even).f :=
  { v₁_pos := hv₁
    v₂_pos := hv₂
    cont_f := by
      simpa only [canonicalLinearRandomField2D_f] using
        (anisoRadial_continuous_errata12 v₁ v₂ hv₁ hv₂).continuousOn
    cont_L := continuousOn_const
    pos_L := fun _ _ ↦ zero_lt_one
    even_L := fun _ ↦ rfl
    inv_L := fun _ _ _ _ ↦ rfl
    asymp_f := tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ by
      have hρ := (anisoRadial_pos_of_ne_zero hv₁ hv₂ hx).ne'
      simp [canonicalLinearRandomField2D_f, div_self hρ]) }

section Erratum1

/-- **Erratum 1(a)** (`\eqref{kappa1}`, TeX line 962): for $\upsilon_1 = 1$, $\upsilon_2 = 2$,
$L \equiv 1$, $f(\mathbf{u}) = (|u_1| + |u_2|^2)^{-1}$, and $\gamma = 1 > \gamma_0 = 1/2$, the
canonical realization satisfies `AssumptionFLRD` and its scaled variance at $(1, 1)$ converges to
$4\pi$ (`lrdKappaPlusSq 1 2 1 L`), refuting TeX `\eqref{kappa1}`'s literal value
$4\pi L(1, 0)\gamma\upsilon_2 = 8\pi$ both numerically and in FDD law. -/
theorem erratum1_kappa1_counterexample :
    let v₁ : ℝ := 1
    let v₂ : ℝ := 2
    let L : ℝ × ℝ → ℝ := fun _ ↦ 1
    let f : ℝ × ℝ → ℝ := fun u ↦ (anisoRadial v₁ v₂ u)⁻¹
    let gamma : ℝ := 1
    let one : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
    ∃ (hf_nn : ∀ u, 0 ≤ f u) (hf_int : IntegrableOn f piBox volume)
      (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u),
      let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
      ∃ _ : AssumptionFLRD v₁ v₂ L X.f,
        1 / v₂ < gamma ∧
        Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ lrdNorm v₁ v₂ gamma l) lam gamma one one)
          atTop (𝓝 (4 * Real.pi)) ∧
        4 * Real.pi ≠ 4 * Real.pi * L (1, 0) * (gamma * v₂) ∧
        ¬ TendstoFDD
          (fun lam x ω ↦ (lrdNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω)
          canonicalGaussMeasure
          (fun x ω ↦ Real.sqrt (4 * Real.pi * L (1, 0) * (gamma * v₂)) * ω x)
          (fractionalBrownianSheetLaw (H₁ := 1) (H₂ := 1 / 2)
            zero_le_one le_rfl (by norm_num) (by norm_num)) := by
  intro v₁ v₂ L f gamma one
  have hv₁ : (0 : ℝ) < v₁ := by norm_num [v₁]
  have hv₂ : (0 : ℝ) < v₂ := by norm_num [v₂]
  have hup : 1 < anisoOrder v₁ v₂ := by norm_num [anisoOrder_def, v₁, v₂]
  have hf_nn : ∀ u, 0 ≤ f u := fun u ↦ inv_nonneg.mpr (anisoRadial_nonneg v₁ v₂ u)
  have hf_int : IntegrableOn f piBox volume :=
    integrableOn_piBox_of_le_anisoRadial_inv hv₁ hv₂ hup
      (anisoRadial_continuous_errata12 v₁ v₂ hv₁ hv₂).measurable.inv.aestronglyMeasurable
      hf_nn fun _ _ ↦ le_rfl
  have hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u := fun u _ ↦ by
    simp [f, anisoRadial_def, abs_neg]
  refine ⟨hf_nn, hf_int, hf_even, ?_⟩
  let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
  have hF : AssumptionFLRD v₁ v₂ L X.f :=
    assumptionFLRD_inv_anisoRadial hv₁ hv₂ hup hf_nn hf_int hf_even
  have hgam : 1 / v₂ < gamma := by norm_num [v₂, gamma]
  have hcov_lim : Tendsto
      (fun lam ↦ scaledCov X.f (fun l _ ↦ lrdNorm v₁ v₂ gamma l) lam gamma one one)
      atTop (𝓝 (4 * Real.pi)) := by
    have h := tendsto_scaledCov_lrd_gt_of_eq_one hF X.nonneg_f X.integrable_f hgam one one
    have hval : lrdKappaPlusSq 1 v₂ gamma L * fbsKernel2D 1 (1 / 2) one one = 4 * Real.pi := by
      rw [lrdKappaPlusSq_def, fbsKernel2D_self zero_le_one (by norm_num) one]
      simp [L, v₂, gamma, one]
      ring
    simpa only [v₁, hval] using h
  have hne_val : 4 * Real.pi ≠ 4 * Real.pi * L (1, 0) * (gamma * v₂) := by
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    simp only [L, gamma, v₂]
    linarith
  have hnot_fdd : ¬ TendstoFDD
      (fun lam x ω ↦ (lrdNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω)
      canonicalGaussMeasure
      (fun x ω ↦ Real.sqrt (4 * Real.pi * L (1, 0) * (gamma * v₂)) * ω x)
      (fractionalBrownianSheetLaw (H₁ := 1) (H₂ := 1 / 2)
        zero_le_one le_rfl (by norm_num) (by norm_num)) := by
    have hT1 := tendstoFDD_of_FLRD_gt X hF hgam
    have hev1 : lrdHp1 v₁ = 1 := lrdHp1_of_one_le (by norm_num [v₁])
    have hev2 : lrdHp2 v₁ v₂ = 1 / 2 := lrdHp2_of_le_one (by norm_num [v₁]) v₂
    have hk_true : lrdKappaPlusSq v₁ v₂ gamma L = 4 * Real.pi := by
      rw [lrdKappaPlusSq_def]; simp [v₁, v₂, gamma, L]; ring
    let P_fbs := fractionalBrownianSheetLaw (H₁ := 1) (H₂ := 1 / 2)
      zero_le_one le_rfl (by norm_num) (by norm_num)
    have hT1' : TendstoFDD
        (fun lam x ω ↦ (lrdNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω)
        canonicalGaussMeasure (fun x ω ↦ Real.sqrt (4 * Real.pi) * ω x) P_fbs := by
      convert hT1 using 1
      · ext x ω; rw [hk_true]
      · simp [P_fbs, hev1, hev2]
    have h4pi : 0 ≤ 4 * Real.pi := by positivity
    have h8pi : 0 ≤ 4 * Real.pi * L (1, 0) * (gamma * v₂) := by norm_num [L, gamma, v₂]; positivity
    exact not_tendstoFDD_of_gaussian_var_ne one hT1'
      (map_sqrt_mul_fbs_one zero_le_one le_rfl (by norm_num) (by norm_num) h4pi)
      (map_sqrt_mul_fbs_one zero_le_one le_rfl (by norm_num) (by norm_num) h8pi)
      h4pi h8pi hne_val
  exact ⟨hF, hgam, hcov_lim, hne_val, hnot_fdd⟩

/-- **Erratum 1(b)** (symmetric `\eqref{VB}`--`\eqref{kappa2}`, TeX lines 978--979): for
$\upsilon_1 = 2$, $\upsilon_2 = 1$, $L \equiv 1$, $f(\mathbf{u}) = (|u_1|^2 + |u_2|)^{-1}$, and
$\gamma = 1 < \gamma_0 = 2$, the scaled variance under `lrdNorm` converges to
`lrdKappaMinusSq 2 1 1 L` $= 4\pi(\upsilon_1 - \gamma) = 4\pi$, refuting the unadjusted symmetric
constant $4\pi L(0, 1)\upsilon_1 = 8\pi$. -/
theorem erratum1_kappa2_symm_counterexample :
    let v₁ : ℝ := 2
    let v₂ : ℝ := 1
    let L : ℝ × ℝ → ℝ := fun _ ↦ 1
    let f : ℝ × ℝ → ℝ := fun u ↦ (anisoRadial v₁ v₂ u)⁻¹
    let gamma : ℝ := 1
    let one : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
    ∃ (hf_nn : ∀ u, 0 ≤ f u) (hf_int : IntegrableOn f piBox volume)
      (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u),
      let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
      ∃ _ : AssumptionFLRD v₁ v₂ L X.f,
        0 < gamma ∧ gamma < v₁ / v₂ ∧
        Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ lrdNorm v₁ v₂ gamma l) lam gamma one one)
          atTop (𝓝 (4 * Real.pi)) ∧
        4 * Real.pi ≠ 4 * Real.pi * L (0, 1) * v₁ ∧
        ¬ TendstoFDD
          (fun lam x ω ↦ (lrdNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω)
          canonicalGaussMeasure
          (fun x ω ↦ Real.sqrt (4 * Real.pi * L (0, 1) * v₁) * ω x)
          (fractionalBrownianSheetLaw (H₁ := 1 / 2) (H₂ := 1)
            (by norm_num) (by norm_num) zero_le_one le_rfl) := by
  intro v₁ v₂ L f gamma one
  have hv₁ : (0 : ℝ) < v₁ := by norm_num [v₁]
  have hv₂ : (0 : ℝ) < v₂ := by norm_num [v₂]
  have hup : 1 < anisoOrder v₁ v₂ := by norm_num [anisoOrder_def, v₁, v₂]
  have hf_nn : ∀ u, 0 ≤ f u := fun u ↦ inv_nonneg.mpr (anisoRadial_nonneg v₁ v₂ u)
  have hf_int : IntegrableOn f piBox volume :=
    integrableOn_piBox_of_le_anisoRadial_inv hv₁ hv₂ hup
      (anisoRadial_continuous_errata12 v₁ v₂ hv₁ hv₂).measurable.inv.aestronglyMeasurable
      hf_nn fun _ _ ↦ le_rfl
  have hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u := fun u _ ↦ by
    simp [f, anisoRadial_def, abs_neg]
  refine ⟨hf_nn, hf_int, hf_even, ?_⟩
  let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
  have hF : AssumptionFLRD v₁ v₂ L X.f :=
    assumptionFLRD_inv_anisoRadial hv₁ hv₂ hup hf_nn hf_int hf_even
  have hgam_pos : 0 < gamma := by norm_num [gamma]
  have hgam_lt : gamma < v₁ / v₂ := by norm_num [v₁, v₂, gamma]
  have hcov_lim : Tendsto
      (fun lam ↦ scaledCov X.f (fun l _ ↦ lrdNorm v₁ v₂ gamma l) lam gamma one one)
      atTop (𝓝 (4 * Real.pi)) := by
    have h := tendsto_scaledCov_lrd_lt hF X.nonneg_f X.integrable_f hgam_pos hgam_lt one one
    have hk : lrdKappaMinusSq v₁ 1 gamma L = 4 * Real.pi := by
      rw [lrdKappaMinusSq_eq_one v₁ gamma hgam_pos.ne']; simp [L, v₁, gamma]; ring
    have hker : fbsKernel2D (lrdHm1 v₁ v₂) (lrdHm2 v₂) one one = 1 := by
      rw [fbsKernel2D_self (by linarith [lrdHm1_ge_half (v₂ := v₂) hv₁])
        (by linarith [lrdHm2_pos_half_lt hv₂]) one]
      simp [one]
    simpa only [v₂, hk, hker, mul_one] using h
  have hne_val : 4 * Real.pi ≠ 4 * Real.pi * L (0, 1) * v₁ := by
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    simp only [L, v₁]; linarith
  have hnot_fdd : ¬ TendstoFDD
      (fun lam x ω ↦ (lrdNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω)
      canonicalGaussMeasure
      (fun x ω ↦ Real.sqrt (4 * Real.pi * L (0, 1) * v₁) * ω x)
      (fractionalBrownianSheetLaw (H₁ := 1 / 2) (H₂ := 1)
        (by norm_num) (by norm_num) zero_le_one le_rfl) := by
    have hT1 := tendstoFDD_of_FLRD_lt X hF hgam_pos hgam_lt
    have hev1 : lrdHm1 v₁ v₂ = 1 / 2 := lrdHm1_of_le_one v₁ (by norm_num [v₂])
    have hev2 : lrdHm2 v₂ = 1 := lrdHm2_of_one_le (by norm_num [v₂])
    have hk_true : lrdKappaMinusSq v₁ v₂ gamma L = 4 * Real.pi := by
      rw [show v₂ = 1 from rfl, lrdKappaMinusSq_eq_one v₁ gamma hgam_pos.ne']
      simp [L, v₁, gamma]; ring
    let P_fbs := fractionalBrownianSheetLaw (H₁ := 1 / 2) (H₂ := 1)
      (by norm_num) (by norm_num) zero_le_one le_rfl
    have hT1' : TendstoFDD
        (fun lam x ω ↦ (lrdNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω)
        canonicalGaussMeasure (fun x ω ↦ Real.sqrt (4 * Real.pi) * ω x) P_fbs := by
      convert hT1 using 1
      · ext x ω; rw [hk_true]
      · simp [P_fbs, hev1, hev2]
    have h4pi : 0 ≤ 4 * Real.pi := by positivity
    have h8pi : 0 ≤ 4 * Real.pi * L (0, 1) * v₁ := by norm_num [L, v₁]; positivity
    exact not_tendstoFDD_of_gaussian_var_ne one hT1'
      (map_sqrt_mul_fbs_one (by norm_num) (by norm_num) zero_le_one le_rfl h4pi)
      (map_sqrt_mul_fbs_one (by norm_num) (by norm_num) zero_le_one le_rfl h8pi)
      h4pi h8pi hne_val
  exact ⟨hF, hgam_pos, hgam_lt, hcov_lim, hne_val, hnot_fdd⟩

end Erratum1

section Erratum2

/-- **Erratum 2(a)** (Theorem 2, `\eqref{VgammaD}`, TeX line 1075): for $\upsilon_1 = 2$,
$\upsilon_2 = 2$, $L \equiv 1$, $f(\mathbf{u}) = |u_1|^2 + |u_2|^2$, and
$\gamma = 2 > \gamma_0 = 1$, we have $H_1^+ = 0$ yet TeX's literal logarithmic normalization
$d_{\mathrm{lit}}(\lambda, \gamma) = \lambda^{H(\gamma)} (\log_+ \lambda)^{1/2}$ drives
`scaledCov` to $0$ everywhere on $\mathbb{R}^2_+$ and cannot yield a non-trivial FDD limit. -/
theorem erratum2_nd_log_locus_counterexample :
    let v₁ : ℝ := 2
    let v₂ : ℝ := 2
    let L : ℝ × ℝ → ℝ := fun _ ↦ 1
    let f : ℝ × ℝ → ℝ := anisoRadial v₁ v₂
    let gamma : ℝ := 2
    let one : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
    let d_lit : ℝ → ℝ → ℝ := fun l g ↦ l ^ ndH v₁ v₂ g * Real.sqrt (max (Real.log l) 1)
    ∃ (hf_nn : ∀ u, 0 ≤ f u) (hf_int : IntegrableOn f piBox volume)
      (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u),
      let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
      ∃ _ : AssumptionFND v₁ v₂ L X.f,
        ndHp1 v₁ = 0 ∧ ndGamma0 v₁ v₂ < gamma ∧
        0 < ndKappaPlusSq v₁ L X.f ∧
        Tendsto (fun lam ↦ scaledCov X.f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma one one)
          atTop (𝓝 (ndKappaPlusSq v₁ L X.f)) ∧
        (∀ x : PosQuad, Tendsto (fun lam ↦ scaledCov X.f d_lit lam gamma x x) atTop (𝓝 0)) ∧
        (∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
          (V : PosQuad → Ω' → ℝ),
          TendstoFDD (fun lam x ω ↦ (d_lit lam gamma)⁻¹ * partialSum X.X lam gamma x ω)
            canonicalGaussMeasure V P' → ¬ IsNontrivialRF V P') := by
  intro v₁ v₂ L f gamma one d_lit
  have hv₁ : (0 : ℝ) < v₁ := by norm_num [v₁]
  have hv₂ : (0 : ℝ) < v₂ := by norm_num [v₂]
  have hf_nn : ∀ u, 0 ≤ f u := anisoRadial_nonneg v₁ v₂
  have hf_cont : Continuous f := anisoRadial_continuous_errata12 v₁ v₂ hv₁ hv₂
  have hf_int : IntegrableOn f piBox volume :=
    hf_cont.continuousOn.integrableOn_compact
      (by rw [piBox_def]; exact isCompact_Icc.prod isCompact_Icc)
  have hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u := fun u _ ↦ by
    simp [f, anisoRadial_def, abs_neg]
  refine ⟨hf_nn, hf_int, hf_even, ?_⟩
  let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
  have hF : AssumptionFND v₁ v₂ L X.f :=
    assumptionFND_anisoRadial hv₁ hv₂ hf_nn hf_int hf_even
  have hHp : ndHp1 v₁ = 0 := ndHp1_eq_zero_of_one_le (by norm_num [v₁])
  have hgam_gt : ndGamma0 v₁ v₂ < gamma := by
    rw [ndGamma0_def]; norm_num [v₁, v₂, gamma]
  have hgam_pos : 0 < gamma := by norm_num [gamma]
  have hκ_pos : 0 < ndKappaPlusSq v₁ L X.f :=
    ndKappaPlusSq_pos hF fun _ _ ↦ X.nonneg_f _
  have hcov_norm : ∀ x : PosQuad, Tendsto
      (fun lam ↦ scaledCov X.f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x x)
      atTop (𝓝 (ndKappaPlusSq v₁ L X.f * fbsKernel2D (ndHp1 v₁) (1 / 2) x x)) := fun x ↦ by
    have h := tendsto_scaledCov_nd hF hgam_pos x x
    have hne : gamma ≠ ndGamma0 v₁ v₂ := hgam_gt.ne'
    simpa only [hne, hgam_gt, ↓reduceIte] using h
  have hcov_one : Tendsto
      (fun lam ↦ scaledCov X.f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma one one)
      atTop (𝓝 (ndKappaPlusSq v₁ L X.f)) := by
    have hker : fbsKernel2D (ndHp1 v₁) (1 / 2) one one = 1 := by
      rw [fbsKernel2D_self (ndHp1_nonneg v₁) (by norm_num) one]
      simp [one]
    simpa only [hker, mul_one] using hcov_norm one
  have hcov_lit : ∀ x : PosQuad,
      Tendsto (fun lam ↦ scaledCov X.f d_lit lam gamma x x) atTop (𝓝 0) := by
    intro x
    have hratio : (fun lam ↦ scaledCov X.f d_lit lam gamma x x) =ᶠ[atTop]
        fun lam ↦ (max (Real.log lam) 1)⁻¹ *
          scaledCov X.f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
      have hcond : ¬ ((ndGamma0 v₁ v₂ ≤ gamma ∧ v₁ = 1) ∨
          (gamma ≤ ndGamma0 v₁ v₂ ∧ v₂ = 1)) := by norm_num [v₁, v₂, ndGamma0_def, gamma]
      rw [scaledCov_def, scaledCov_def, ndNorm_def]
      simp only [d_lit, hcond, ↓reduceIte, mul_one]
      rw [mul_zpow, zpow_neg, zpow_neg, zpow_two, zpow_two, ← sq, ← sq,
        Real.sq_sqrt (by positivity)]
      ring
    have hlog_inv : Tendsto (fun lam : ℝ ↦ (max (Real.log lam) 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun _ ↦ le_max_left _ _)
        Real.tendsto_log_atTop)
    simpa using (hlog_inv.mul (hcov_norm x)).congr' hratio.symm
  have hd_lit : ∀ᶠ lam in atTop, d_lit lam gamma ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    dsimp only [d_lit]
    exact mul_ne_zero (Real.rpow_pos_of_pos hlam _).ne'
      (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨hF, hHp, hgam_gt, hκ_pos, hcov_one, hcov_lit, ?_⟩
  exact not_nontrivial_of_scaledCov_tendsto_zero f hf_nn hf_int hf_even hgam_pos hd_lit
    fun x ↦ by simpa only [X, canonicalLinearRandomField2D_f, scaledCov_def] using hcov_lit x

/-- **Erratum 2(b)** (Theorem 2, `\eqref{V0neg}`, TeX line 1059): for $\upsilon_1 = 1$,
$\upsilon_2 = 1/2$, $L \equiv 1$, $f(\mathbf{u}) = |u_1| + |u_2|^{1/2}$, and
$\gamma = \gamma_0 = 2$, we have $H_1^+ \wedge H_2^- = 0 \wedge 1/4 = 0$, yet the true limit
under `ndNorm` is the single logarithmic boundary sheet $\kappa_+ B_{0, 1/2}$ of variance
$\kappa_+^2$ at $(1, 1)$, not the two-term independent sum
$\kappa_+ B_{0, 1/2} + \kappa_- B_{1/2, 1/4}$ of variance $\kappa_+^2 + \kappa_-^2$. -/
theorem erratum2_nd_crit_collapse_counterexample :
    let v₁ : ℝ := 1
    let v₂ : ℝ := 1 / 2
    let L : ℝ × ℝ → ℝ := fun _ ↦ 1
    let f : ℝ × ℝ → ℝ := anisoRadial v₁ v₂
    let gamma : ℝ := ndGamma0 v₁ v₂
    let hHp1_0 := ndHp1_nonneg v₁
    let hHp1_1 := le_trans (ndHp1_lt_half zero_lt_one).le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    let hH12_0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hH12_1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let hHm2_0 := ndHm2_nonneg v₂
    let hHm2_1 := le_trans (ndHm2_lt_half (by norm_num : (0 : ℝ) < v₂)).le
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    let Pp := fractionalBrownianSheetLaw hHp1_0 hHp1_1 hH12_0 hH12_1
    let Pm := fractionalBrownianSheetLaw hH12_0 hH12_1 hHm2_0 hHm2_1
    ∃ (hf_nn : ∀ u, 0 ≤ f u) (hf_int : IntegrableOn f piBox volume)
      (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u),
      let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
      ∃ _ : AssumptionFND v₁ v₂ L X.f,
        min (ndHp1 v₁) (ndHm2 v₂) = 0 ∧
        0 < ndKappaMinusSq v₂ L X.f ∧
        TendstoFDD
          (fun lam x ω ↦ (ndNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω)
          canonicalGaussMeasure
          (fun x ω ↦ Real.sqrt (ndKappaPlusSq v₁ L X.f) * ω x) Pp ∧
        ¬ TendstoFDD
          (fun lam x ω ↦ (ndNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω)
          canonicalGaussMeasure
          (fun x (ω : (PosQuad → ℝ) × (PosQuad → ℝ)) ↦
            Real.sqrt (ndKappaPlusSq v₁ L X.f) * ω.1 x +
              Real.sqrt (ndKappaMinusSq v₂ L X.f) * ω.2 x)
          (Pp.prod Pm) ∧
        ¬ EqFDD
          (fun x ω ↦ Real.sqrt (ndKappaPlusSq v₁ L X.f) * ω x) Pp
          (fun x (ω : (PosQuad → ℝ) × (PosQuad → ℝ)) ↦
            Real.sqrt (ndKappaPlusSq v₁ L X.f) * ω.1 x +
              Real.sqrt (ndKappaMinusSq v₂ L X.f) * ω.2 x)
          (Pp.prod Pm) := by
  intro v₁ v₂ L f gamma hHp1_0 hHp1_1 hH12_0 hH12_1 hHm2_0 hHm2_1 Pp Pm
  have hv₁ : (0 : ℝ) < v₁ := by norm_num [v₁]
  have hv₂ : (0 : ℝ) < v₂ := by norm_num [v₂]
  have hf_nn : ∀ u, 0 ≤ f u := anisoRadial_nonneg v₁ v₂
  have hf_cont : Continuous f := anisoRadial_continuous_errata12 v₁ v₂ hv₁ hv₂
  have hf_int : IntegrableOn f piBox volume :=
    hf_cont.continuousOn.integrableOn_compact
      (by rw [piBox_def]; exact isCompact_Icc.prod isCompact_Icc)
  have hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u := fun u _ ↦ by
    simp [f, anisoRadial_def, abs_neg]
  refine ⟨hf_nn, hf_int, hf_even, ?_⟩
  let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
  have hF : AssumptionFND v₁ v₂ L X.f :=
    assumptionFND_anisoRadial hv₁ hv₂ hf_nn hf_int hf_even
  have hmin : min (ndHp1 v₁) (ndHm2 v₂) = 0 := by
    rw [ndHp1_eq_zero_of_one_le (by norm_num [v₁])]
    exact min_eq_left (ndHm2_nonneg v₂)
  have hκp_pos : 0 < ndKappaPlusSq v₁ L X.f :=
    ndKappaPlusSq_pos hF fun _ _ ↦ X.nonneg_f _
  have hκm_pos : 0 < ndKappaMinusSq v₂ L X.f :=
    ndKappaMinusSq_pos hF fun _ _ ↦ X.nonneg_f _
  have hT_true : TendstoFDD
      (fun lam x ω ↦ (ndNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω)
      canonicalGaussMeasure
      (fun x ω ↦ Real.sqrt (ndKappaPlusSq v₁ L X.f) * ω x) Pp :=
    tendstoFDD_of_FND_crit_fst_eq_one X hF (by norm_num [v₂])
  let one : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
  let κp : ℝ := Real.sqrt (ndKappaPlusSq v₁ L X.f)
  let κm : ℝ := Real.sqrt (ndKappaMinusSq v₂ L X.f)
  have hLaw₁ : Pp.map (fun ω : PosQuad → ℝ ↦ κp * ω one) =
      gaussianReal 0 (ndKappaPlusSq v₁ L X.f).toNNReal :=
    map_sqrt_mul_fbs_one hHp1_0 hHp1_1 hH12_0 hH12_1 hκp_pos.le
  let V_sum : PosQuad → (PosQuad → ℝ) × (PosQuad → ℝ) → ℝ :=
    fun x ω ↦ κp * ω.1 x + κm * ω.2 x
  have hGPp : IsGaussianProcess (fun x (ω : PosQuad → ℝ) ↦ ω x) Pp :=
    isGaussianProcess_eval_gaussianProcessLaw 0 _ _
  have hGPm : IsGaussianProcess (fun x (ω : PosQuad → ℝ) ↦ ω x) Pm :=
    isGaussianProcess_eval_gaussianProcessLaw 0 _ _
  have hmp : ∀ x, ∫ ω : PosQuad → ℝ, ω x ∂Pp = 0 := integral_eval_gaussianProcessLaw 0 _ _
  have hmm : ∀ x, ∫ ω : PosQuad → ℝ, ω x ∂Pm = 0 := integral_eval_gaussianProcessLaw 0 _ _
  have hLaw₂ : (Pp.prod Pm).map (V_sum one) =
      gaussianReal 0 (ndKappaPlusSq v₁ L X.f + ndKappaMinusSq v₂ L X.f).toNNReal := by
    have hGP : IsGaussianProcess V_sum (Pp.prod Pm) :=
      isGaussianProcess_prod_linearComb (fun x ↦ measurable_pi_apply x)
        (fun x ↦ measurable_pi_apply x) hGPp hGPm κp κm
    have hmean : ∫ ω : (PosQuad → ℝ) × (PosQuad → ℝ), V_sum one ω ∂(Pp.prod Pm) = 0 :=
      integral_prod_linearComb (fun x ↦ (hGPp.hasGaussianLaw_eval x).integrable)
        (fun x ↦ (hGPm.hasGaussianLaw_eval x).integrable) hmp hmm κp κm one
    have hvar : Var[V_sum one; Pp.prod Pm] =
        ndKappaPlusSq v₁ L X.f + ndKappaMinusSq v₂ L X.f := by
      have hm_sum : Measurable (V_sum one) :=
        (measurable_const.mul ((measurable_pi_apply one).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply one).comp measurable_snd))
      rw [← covariance_self hm_sum.aemeasurable,
        covariance_prod_linearComb (fun x ↦ (hGPp.hasGaussianLaw_eval x).memLp_two)
          (fun x ↦ (hGPm.hasGaussianLaw_eval x).memLp_two) hmp hmm κp κm one one,
        show Pp = fractionalBrownianSheetLaw hHp1_0 hHp1_1 hH12_0 hH12_1 from rfl,
        show Pm = fractionalBrownianSheetLaw hH12_0 hH12_1 hHm2_0 hHm2_1 from rfl,
        fractionalBrownianSheetLaw_def, fractionalBrownianSheetLaw_def,
        covariance_eval_gaussianProcessLaw, covariance_eval_gaussianProcessLaw,
        fbsKernel2D_self hHp1_0 hH12_0 one, fbsKernel2D_self hH12_0 hHm2_0 one]
      simp only [one, mkPosQuad_fst, mkPosQuad_snd, Real.one_rpow, mul_one,
        κp, κm, Real.sq_sqrt hκp_pos.le, Real.sq_sqrt hκm_pos.le]
    rw [(hGP.hasGaussianLaw_eval one).map_eq_gaussianReal, hmean, hvar]
  have hnot_fdd : ¬ TendstoFDD
      (fun lam x ω ↦ (ndNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω)
      canonicalGaussMeasure V_sum (Pp.prod Pm) :=
    not_tendstoFDD_of_gaussian_var_ne one hT_true hLaw₁ hLaw₂ hκp_pos.le
      (add_pos hκp_pos hκm_pos).le (by linarith)
  have hnot_eq : ¬ EqFDD (fun x ω ↦ κp * ω x) Pp V_sum (Pp.prod Pm) := by
    intro hEq
    have h1 := congrArg
      (Measure.map (fun g : ({one} : Finset PosQuad) → ℝ ↦ g ⟨one, Finset.mem_singleton_self one⟩))
      (hEq {one})
    have hm₁ : Measurable (fun ω : PosQuad → ℝ ↦
        ({one} : Finset PosQuad).restrict fun x ↦ κp * ω x) :=
      measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i.1)
    have hm₂ : Measurable (fun ω : (PosQuad → ℝ) × (PosQuad → ℝ) ↦
        ({one} : Finset PosQuad).restrict fun x ↦ V_sum x ω) :=
      measurable_pi_iff.mpr fun i ↦
        (measurable_const.mul ((measurable_pi_apply i.1).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply i.1).comp measurable_snd))
    rw [Measure.map_map (measurable_pi_apply _) hm₁,
      Measure.map_map (measurable_pi_apply _) hm₂] at h1
    have h1' : Pp.map (fun ω : PosQuad → ℝ ↦ κp * ω one) = (Pp.prod Pm).map (V_sum one) := by
      simpa only [Function.comp_def, Finset.restrict_def] using h1
    rw [hLaw₁, hLaw₂, gaussianReal_ext_iff] at h1'
    have hnn := congrArg NNReal.toReal h1'.2
    rw [Real.coe_toNNReal _ hκp_pos.le, Real.coe_toNNReal _ (add_pos hκp_pos hκm_pos).le] at hnn
    linarith
  exact ⟨hF, hmin, hκm_pos, hT_true, hnot_fdd, hnot_eq⟩

end Erratum2

end Papers.arxiv_2301_02015
