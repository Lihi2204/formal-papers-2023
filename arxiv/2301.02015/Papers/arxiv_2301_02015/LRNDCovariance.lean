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

public import Papers.arxiv_2301_02015.LRNDCovarianceGt

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2301_02015.RadialIntegrability

/-!
# Long-Range Negative Dependence: Complete Covariance Convergence

Completes the partial-sum covariance limits `\eqref{Rlim}` for `AssumptionFLRND2` across the
critical ($\gamma = \gamma_0$) and subcritical ($0 < \gamma < \gamma_0$, both $\upsilon_2 < 1$ and
$\upsilon_2 > 1$) regimes, and unifies all five regimes into `tendsto_scaledCov_flrnd2` for
Theorem 3 (`\label{thmGaussLRND}`) in Donatas Surgailis, *Scaling transition for singular linear
random fields on $\mathbb{Z}^2$: spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `tendsto_scaledCov_flrnd2_crit`: well-balanced covariance limit at $\gamma = \gamma_0$.
- `tendsto_scaledCov_flrnd2_lt_lt`: subcritical covariance limit for $\gamma < \gamma_0$,
  $\upsilon_2 < 1$.
- `tendsto_scaledCov_flrnd2_lt_gt`: subcritical covariance limit for $\gamma < \gamma_0$,
  $\upsilon_2 > 1$.
- `tendsto_scaledCov_flrnd2_lt`, `tendsto_scaledCov_flrnd2_gt`, `tendsto_scaledCov_flrnd2`:
  unified covariance limit `\eqref{Rlim}` across all $\gamma > 0$.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Theorem 3 (`\label{thmGaussLRND}`),
  `\eqref{Rlim}`, `\eqref{V0G}`.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate

section LRNDCovarianceSubcritAndCrit

private lemma tendsto_f_rescale_flrnd2_rho {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) {u : ℝ × ℝ} (hu2 : u.2 ≠ 0) :
    Tendsto (fun lam : ℝ ↦ lam ^ (-v₁) * f (u.1 / lam, u.2 / lam ^ (v₁ / v₂))) atTop
      (𝓝 (L u / anisoRadial v₁ v₂ u)) := by
  have hγ₀_pos : 0 < v₁ / v₂ := div_pos hF.v₁_pos hF.v₂_pos
  have hdiv_zero : Tendsto (fun lam : ℝ ↦ (u.1 / lam, u.2 / lam ^ (v₁ / v₂)))
      atTop (nhdsWithin (0, 0) {x : ℝ × ℝ | x.2 ≠ 0}) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [nhds_prod_eq]
      exact ((tendsto_const_nhds (x := u.1)).div_atTop tendsto_id).prodMk
        ((tendsto_const_nhds (x := u.2)).div_atTop (tendsto_rpow_atTop hγ₀_pos))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact div_ne_zero hu2 (Real.rpow_pos_of_pos hlam _).ne'
  have h_ne : u ≠ (0, 0) := fun h0 ↦ hu2 (congrArg Prod.snd h0)
  have hL_pos : 0 < L u := hF.pos_L_off_axis u hu2
  have hrho_pos : 0 < anisoRadial v₁ v₂ u := anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos h_ne
  have hlim := (hF.asymp_f.comp hdiv_zero).mul_const (L u / anisoRadial v₁ v₂ u)
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  let v : ℝ × ℝ := (u.1 / lam, u.2 / lam ^ (v₁ / v₂))
  have hv2_ne : v.2 ≠ 0 := div_ne_zero hu2 (Real.rpow_pos_of_pos hlam _).ne'
  have hv_ne : v ≠ (0, 0) := fun h0 ↦ hv2_ne (congrArg Prod.snd h0)
  have hμ : 0 < lam ^ v₁ := Real.rpow_pos_of_pos hlam v₁
  have h1_mul : (lam ^ v₁) ^ (1 / v₁) * v.1 = u.1 := by
    rw [← Real.rpow_mul hlam.le, mul_one_div_cancel hF.v₁_pos.ne', Real.rpow_one]
    exact mul_div_cancel₀ u.1 hlam.ne'
  have h2_mul : (lam ^ v₁) ^ (1 / v₂) * v.2 = u.2 := by
    rw [← Real.rpow_mul hlam.le, mul_one_div]
    exact mul_div_cancel₀ u.2 (Real.rpow_pos_of_pos hlam _).ne'
  have hL_eq : L v = L u := by
    have hsc := hF.inv_L (lam ^ v₁) hμ v hv_ne
    rw [h1_mul, h2_mul] at hsc
    exact hsc.symm
  have hrho_eq : lam ^ v₁ * anisoRadial v₁ v₂ v = anisoRadial v₁ v₂ u := by
    have hsc := anisoRadial_scaling hF.v₁_pos hF.v₂_pos hμ v
    rw [h1_mul, h2_mul] at hsc
    exact hsc.symm
  dsimp only [Function.comp_apply]
  rw [hL_eq, ← hrho_eq]
  have h_inv_rpow : (lam ^ v₁)⁻¹ = lam ^ (-v₁) := (Real.rpow_neg hlam.le v₁).symm
  calc (f v * anisoRadial v₁ v₂ v / L u) * (L u / (lam ^ v₁ * anisoRadial v₁ v₂ v))
      = (lam ^ v₁)⁻¹ * f v := by
        field_simp [hL_pos.ne', hμ.ne',
          (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hv_ne).ne']
    _ = lam ^ (-v₁) * f v := by rw [h_inv_rpow]

private lemma ae_bound_flrnd2_rho {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) :
    ∃ K > 0, ∀ᵐ v ∂volume.restrict piBox, f v ≤ K * (anisoRadial v₁ v₂ v)⁻¹ := by
  obtain ⟨K, hK, hbd⟩ := exists_bound_flrnd2_rho hF
  refine ⟨K, hK, ?_⟩
  rw [piBox_def, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
  filter_upwards [ae_axes_ne_zero_lrnd] with v ⟨_, hv2⟩ hv_pi
  exact hbd v hv_pi hv2

private lemma flrnd2_rho_scale_bound {v₁ v₂ K lam : ℝ} {f : ℝ × ℝ → ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hlam_pos : 0 < lam) {u : ℝ × ℝ}
    (hfu : f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ (v₁ / v₂)) ≤
      K * (anisoRadial v₁ v₂ (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ (v₁ / v₂)))⁻¹) :
    lam ^ (-v₁) * f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ (v₁ / v₂)) ≤
      K * (anisoRadial v₁ v₂ u)⁻¹ := by
  rw [Real.rpow_one] at hfu ⊢
  let v : ℝ × ℝ := (u.1 / lam, u.2 / lam ^ (v₁ / v₂))
  have hμ_pos : 0 < lam ^ v₁ := Real.rpow_pos_of_pos hlam_pos v₁
  have hrho_rel : anisoRadial v₁ v₂ u = lam ^ v₁ * anisoRadial v₁ v₂ v := by
    have hsc := anisoRadial_scaling hv₁ hv₂ hμ_pos v
    have h1_mul : (lam ^ v₁) ^ (1 / v₁) * v.1 = u.1 := by
      rw [← Real.rpow_mul hlam_pos.le, mul_one_div_cancel hv₁.ne', Real.rpow_one]
      exact mul_div_cancel₀ u.1 hlam_pos.ne'
    have h2_mul : (lam ^ v₁) ^ (1 / v₂) * v.2 = u.2 := by
      rw [← Real.rpow_mul hlam_pos.le, mul_one_div]
      exact mul_div_cancel₀ u.2 (Real.rpow_pos_of_pos hlam_pos _).ne'
    rw [h1_mul, h2_mul] at hsc
    exact hsc
  have hrho_inv : (anisoRadial v₁ v₂ v)⁻¹ = lam ^ v₁ * (anisoRadial v₁ v₂ u)⁻¹ := by
    have h1 : (lam ^ v₁)⁻¹ * anisoRadial v₁ v₂ u = anisoRadial v₁ v₂ v := by
      rw [hrho_rel, inv_mul_cancel_left₀ hμ_pos.ne']
    rw [← h1, mul_inv, inv_inv]
  have hcancel : lam ^ (-v₁) * lam ^ v₁ = 1 := by
    rw [← Real.rpow_add hlam_pos, neg_add_cancel, Real.rpow_zero]
  calc lam ^ (-v₁) * f v
      ≤ lam ^ (-v₁) * (K * (anisoRadial v₁ v₂ v)⁻¹) :=
        mul_le_mul_of_nonneg_left hfu (Real.rpow_nonneg hlam_pos.le _)
    _ = (lam ^ (-v₁) * lam ^ v₁) * (K * (anisoRadial v₁ v₂ u)⁻¹) := by
        rw [hrho_inv]; ring
    _ = K * (anisoRadial v₁ v₂ u)⁻¹ := by rw [hcancel, one_mul]

private lemma tendsto_rescaleD1_one (x y : PosQuad) {u₁ : ℝ} (hu1 : u₁ ≠ 0) :
    Tendsto (fun lam ↦ rescaleD1 x y 1 lam u₁) atTop (𝓝 (pairKernel1D x.1.1 y.1.1 u₁)) := by
  simpa only [rescaleD1_def, Real.rpow_one] using
    tendsto_dirichlet_pair_complex zero_lt_one x.2.1 y.2.1 hu1

private lemma tendsto_rescale_re_diag (x y : PosQuad) {gamma : ℝ} (hgamma : 0 < gamma)
    {u : ℝ × ℝ} (hu1 : u.1 ≠ 0) (hu2 : u.2 ≠ 0) :
    Tendsto (fun lam ↦ (rescaleD1 x y 1 lam u.1 * rescaleD2 x y gamma gamma lam u.2).re) atTop
      (𝓝 (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re) :=
  (Complex.continuous_re.tendsto _).comp ((tendsto_rescaleD1_one x y hu1).mul
    (by simpa only [rescaleD2_def] using tendsto_dirichlet_pair_complex hgamma x.2.2 y.2.2 hu2))

/-- Well-balanced covariance limit `\eqref{Rlim}` at $\gamma = \gamma_0 = \upsilon_1 / \upsilon_2$
under `AssumptionFLRND2`. -/
theorem tendsto_scaledCov_flrnd2_crit {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) {v₁ v₂ mu ell : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f) (x y : PosQuad) :
    Tendsto
      (fun lam ↦ scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu (lrndGamma0 v₁ v₂) l)
        lam (lrndGamma0 v₁ v₂) x y)
      atTop (𝓝 (spectralKernel2D (lrndSpectralWeight v₁ v₂ L) x y)) := by
  let gamma : ℝ := lrndGamma0 v₁ v₂
  have hgamma_eq : gamma = v₁ / v₂ := lrndGamma0_def v₁ v₂
  have hgamma_pos : 0 < gamma := lrndGamma0_pos hF.v₁_pos hF.v₂_pos
  have hH_eq : lrndH v₁ v₂ mu gamma = (1 + v₁ + gamma) / 2 := by
    rw [show gamma = v₁ / v₂ from hgamma_eq, lrndH_crit_eq hF.v₁_pos hF.v₂_pos]
  let q : ℝ := -v₁
  have hq_eq : q = 2 + 2 * gamma - 2 * lrndH v₁ v₂ mu gamma - 1 - gamma := by
    rw [hH_eq]; dsimp only [q]; ring
  have hcov_eq := scaledCov_eq_integral_rescaleG (f := X.f)
    (fun l g ↦ lrndNorm v₁ v₂ mu g l) (H := lrndH v₁ v₂ mu gamma) (gamma := gamma)
    (alpha₁ := 1) (alpha₂ := gamma) (q := q)
    (fun lam _ ↦ by rw [lrndNorm_def]) hq_eq x y
  have hG_meas := aestronglyMeasurable_rescaleG X.integrable_f x y gamma 1 gamma q
  obtain ⟨K, _, hK_ae⟩ := ae_bound_flrnd2_rho hF
  obtain ⟨C₁, _, hbd1⟩ := dirichlet_pair_bound_sq x.2.1 y.2.1
  obtain ⟨C₂, _, hbd2⟩ := dirichlet_pair_bound_sq x.2.2 y.2.2
  let bound : ℝ × ℝ → ℝ := fun u ↦
    (C₁ * C₂ * K) * ((1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹)
  have hbound_int : Integrable bound volume :=
    (integrable_anisoRadial_inv_mul_sinc_bound hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one).const_mul
      (C₁ * C₂ * K)
  let L₁ : ℝ := max (max 1 (2 / x.1.1)) (max 1 (2 / y.1.1))
  let L₂ : ℝ := (max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2))) ^ gamma⁻¹
  have hG_bound : ∀ᶠ lam in atTop, ∀ᵐ u ∂volume,
      ‖rescaleG X.f x y gamma 1 gamma q lam u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop (max 1 (max L₁ L₂))] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlam)
    have hL1 : L₁ ≤ lam ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlam)
    have hL2 : max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2)) ≤ lam ^ gamma := by
      have hle : L₂ ≤ lam := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlam)
      calc max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2))
          = L₂ ^ gamma := by
            dsimp only [L₂]
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hgamma_pos.ne', Real.rpow_one]
        _ ≤ lam ^ gamma := Real.rpow_le_rpow (by positivity) hle hgamma_pos.le
    have hqmp := quasiMeasurePreserving_rescale_piBox
      (Real.rpow_pos_of_pos hlam_pos 1) (Real.rpow_pos_of_pos hlam_pos gamma)
    have hK_S := hqmp.ae hK_ae
    rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)] at hK_S
    filter_upwards [ae_axes_ne_zero_lrnd, hK_S] with u _ hfu
    rw [rescaleG_def]
    by_cases huS : u ∈ rescaleBox 1 gamma lam
    · rw [Set.indicator_of_mem huS]
      rw [rescaleBox_def] at huS
      have hu1_bd : |u.1| ≤ lam ^ (1 : ℝ) * Real.pi := by
        rw [Real.rpow_one] at huS ⊢
        rw [abs_le]; exact ⟨by linarith [huS.1.1], by linarith [huS.1.2]⟩
      have hu2_bd : |u.2| ≤ lam ^ gamma * Real.pi := by
        rw [abs_le]; exact ⟨by linarith [huS.2.1], by linarith [huS.2.2]⟩
      have hD1_bd : ‖rescaleD1 x y 1 lam u.1‖ ≤ C₁ * (1 + u.1 ^ 2)⁻¹ := by
        simpa [rescaleD1_def, Real.rpow_one] using hbd1 zero_lt_one hL1 hu1_bd
      have hD2_bd : ‖rescaleD2 x y gamma gamma lam u.2‖ ≤ C₂ * (1 + u.2 ^ 2)⁻¹ := by
        simpa [rescaleD2_def] using hbd2 hgamma_pos hL2 hu2_bd
      have hre_bd :
          |(rescaleD1 x y 1 lam u.1 * rescaleD2 x y gamma gamma lam u.2).re| ≤
            (C₁ * (1 + u.1 ^ 2)⁻¹) * (C₂ * (1 + u.2 ^ 2)⁻¹) :=
        (Complex.abs_re_le_norm _).trans ((norm_mul_le _ _).trans
          (mul_le_mul hD1_bd hD2_bd (norm_nonneg _) (by positivity)))
      have hf_bd : lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ gamma) ≤
          K * (anisoRadial v₁ v₂ u)⁻¹ := by
        dsimp only [q]
        have hfu' : X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ (v₁ / v₂)) ≤
            K * (anisoRadial v₁ v₂ (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ (v₁ / v₂)))⁻¹ := by
          simpa only [← hgamma_eq] using hfu huS
        simpa only [← hgamma_eq] using flrnd2_rho_scale_bound hF.v₁_pos hF.v₂_pos hlam_pos hfu'
      have hf_nn : 0 ≤ lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ gamma) :=
        mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (X.nonneg_f _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
      calc |(rescaleD1 x y 1 lam u.1 * rescaleD2 x y gamma gamma lam u.2).re| *
            (lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ gamma))
          ≤ ((C₁ * (1 + u.1 ^ 2)⁻¹) * (C₂ * (1 + u.2 ^ 2)⁻¹)) * (K * (anisoRadial v₁ v₂ u)⁻¹) :=
            mul_le_mul hre_bd hf_bd hf_nn (by positivity)
        _ = bound u := by dsimp only [bound]; ring
    · rw [Set.indicator_of_notMem huS, norm_zero]
      dsimp only [bound]
      have hρ_nn : 0 ≤ (anisoRadial v₁ v₂ u)⁻¹ := inv_nonneg.mpr (anisoRadial_nonneg v₁ v₂ u)
      positivity
  let limitVal : ℝ × ℝ → ℝ := fun u ↦
    (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
      lrndSpectralWeight v₁ v₂ L u
  have hG_lim : ∀ᵐ u ∂volume,
      Tendsto (fun lam ↦ rescaleG X.f x y gamma 1 gamma q lam u) atTop (𝓝 (limitVal u)) := by
    filter_upwards [ae_axes_ne_zero_lrnd] with u ⟨hu1, hu2⟩
    have hf_lim : Tendsto (fun lam : ℝ ↦
        lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ gamma)) atTop
        (𝓝 (lrndSpectralWeight v₁ v₂ L u)) := by
      simpa only [q, Real.rpow_one, hgamma_eq, lrndSpectralWeight_def] using
        tendsto_f_rescale_flrnd2_rho hF hu2
    refine ((tendsto_rescale_re_diag x y hgamma_pos hu1 hu2).mul hf_lim).congr' ?_
    filter_upwards [eventually_mem_rescaleBox zero_lt_one hgamma_pos u] with lam huS
    rw [rescaleG_def, Set.indicator_of_mem huS]
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    bound hG_meas hG_bound hbound_int hG_lim
  rw [← spectralKernel2D_def] at hDCT
  exact hDCT.congr' hcov_eq.symm

private lemma tendsto_f_rescale_flrnd2_lt_lt {v₁ v₂ mu ell gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) (hgamma_pos : 0 < gamma) (hgamma : gamma < v₁ / v₂)
    {u : ℝ × ℝ} (hu2 : u.2 ≠ 0) :
    Tendsto (fun lam : ℝ ↦
        lam ^ (-(gamma * v₂)) * f (u.1 / lam, u.2 / lam ^ gamma)) atTop
      (𝓝 (L (0, 1) * |u.2| ^ (-v₂))) := by
  have hdiv_zero : Tendsto (fun lam : ℝ ↦ (u.1 / lam, u.2 / lam ^ gamma))
      atTop (nhdsWithin (0, 0) {x : ℝ × ℝ | x.2 ≠ 0}) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [nhds_prod_eq]
      exact ((tendsto_const_nhds (x := u.1)).div_atTop tendsto_id).prodMk
        ((tendsto_const_nhds (x := u.2)).div_atTop (tendsto_rpow_atTop hgamma_pos))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact div_ne_zero hu2 (Real.rpow_pos_of_pos hlam gamma).ne'
  have h_f := hF.asymp_f.comp hdiv_zero
  let sgn : ℝ := if 0 < u.2 then 1 else -1
  let y₁ : ℝ → ℝ := fun lam ↦ sgn * (|u.2| ^ (-v₂ / v₁) * lam ^ (gamma * v₂ / v₁ - 1) * u.1)
  have hexp_neg : 0 < 1 - gamma * v₂ / v₁ := by
    have h1 : gamma * v₂ < v₁ := (lt_div_iff₀ hF.v₂_pos).mp hgamma
    have h2 : gamma * v₂ / v₁ < 1 := (div_lt_one hF.v₁_pos).mpr h1
    linarith
  have hy1_tend : Tendsto y₁ atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hexp_neg).const_mul
      (sgn * |u.2| ^ (-v₂ / v₁))).mul_const u.1
    rw [mul_zero, zero_mul] at h
    refine h.congr fun lam ↦ ?_
    dsimp only [y₁]
    rw [neg_sub]; ring
  have hL_cont : ContinuousAt L (0, 1) :=
    hF.cont_L.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds (by simp))
  have hL_lim : Tendsto (fun lam : ℝ ↦ L (u.1 / lam, u.2 / lam ^ gamma)) atTop (𝓝 (L (0, 1))) := by
    have hpair : Tendsto (fun lam : ℝ ↦ (y₁ lam, (1 : ℝ))) atTop (𝓝 ((0 : ℝ), (1 : ℝ))) := by
      rw [nhds_prod_eq]
      exact hy1_tend.prodMk (tendsto_const_nhds (x := (1 : ℝ)))
    have hcomp := hL_cont.tendsto.comp hpair
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have ha2 : 0 < |u.2| := abs_pos.mpr hu2
    have hμ_pos : 0 < (|u.2| / lam ^ gamma) ^ (-v₂) :=
      Real.rpow_pos_of_pos (div_pos ha2 (Real.rpow_pos_of_pos hlam gamma)) _
    have hsc := hF.inv_L ((|u.2| / lam ^ gamma) ^ (-v₂)) hμ_pos (u.1 / lam, u.2 / lam ^ gamma)
      (fun h0 ↦ hu2 (div_eq_zero_iff.mp (congrArg Prod.snd h0) |>.resolve_right
        (Real.rpow_pos_of_pos hlam gamma).ne'))
    have h2 : ((|u.2| / lam ^ gamma) ^ (-v₂)) ^ (1 / v₂) * (u.2 / lam ^ gamma) = sgn := by
      rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hlam.le _)), neg_mul,
        one_div, mul_inv_cancel₀ hF.v₂_pos.ne', Real.rpow_neg_one, inv_div]
      rcases lt_or_gt_of_ne hu2 with hn | hp
      · dsimp [sgn]; simp only [hn.not_gt, ↓reduceIte]; rw [abs_of_neg hn]
        field_simp [hu2, (Real.rpow_pos_of_pos hlam gamma).ne']
      · dsimp [sgn]; simp only [hp, ↓reduceIte]; rw [abs_of_pos hp]
        field_simp [hu2, (Real.rpow_pos_of_pos hlam gamma).ne']
    have h1 : ((|u.2| / lam ^ gamma) ^ (-v₂)) ^ (1 / v₁) * (u.1 / lam) = sgn * y₁ lam := by
      have h_pow : ((|u.2| / lam ^ gamma) ^ (-v₂)) ^ (1 / v₁) =
          |u.2| ^ (-v₂ / v₁) * lam ^ (gamma * v₂ / v₁) := by
        have hlg := Real.rpow_pos_of_pos hlam gamma
        rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hlg.le),
          Real.div_rpow (abs_nonneg _) hlg.le, div_eq_mul_inv, ← Real.rpow_neg hlg.le,
          ← Real.rpow_mul hlam.le,
          show -v₂ * (1 / v₁) = -v₂ / v₁ by ring,
          show gamma * -(-v₂ / v₁) = gamma * v₂ / v₁ by ring]
      have hs2 : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> ring
      rw [h_pow]
      dsimp only [y₁]
      calc |u.2| ^ (-v₂ / v₁) * lam ^ (gamma * v₂ / v₁) * (u.1 / lam)
          = |u.2| ^ (-v₂ / v₁) * (lam ^ (gamma * v₂ / v₁) * lam ^ (-1 : ℝ)) * u.1 := by
            rw [Real.rpow_neg_one]; ring
        _ = (sgn * sgn) * (|u.2| ^ (-v₂ / v₁) * lam ^ (gamma * v₂ / v₁ - 1) * u.1) := by
            rw [← Real.rpow_add hlam, ← sub_eq_add_neg, hs2, one_mul]
        _ = sgn * (sgn * (|u.2| ^ (-v₂ / v₁) * lam ^ (gamma * v₂ / v₁ - 1) * u.1)) := by ring
    dsimp only [Function.comp_apply]
    rw [← hsc, h1, h2]
    rcases lt_or_gt_of_ne hu2 with hn | hp
    · dsimp [sgn]; simp only [hn.not_gt, ↓reduceIte, neg_one_mul]
      exact (hF.even_L (y₁ lam, 1)).symm
    · dsimp [sgn]; simp only [hp, ↓reduceIte, one_mul]
  have hrho_lim : Tendsto (fun lam : ℝ ↦
      lam ^ (gamma * v₂) * anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma)) atTop
      (𝓝 (|u.2| ^ v₂)) := by
    have hexp : 0 < v₁ - gamma * v₂ := by
      have := (lt_div_iff₀ hF.v₂_pos).mp hgamma; linarith
    have h2 : Tendsto (fun lam : ℝ ↦ lam ^ (gamma * v₂ - v₁) * |u.1| ^ v₁ + |u.2| ^ v₂)
        atTop (𝓝 (0 + |u.2| ^ v₂)) := by
      refine (Tendsto.add ?_ tendsto_const_nhds)
      simpa using ((tendsto_rpow_neg_atTop hexp).mul_const (|u.1| ^ v₁)).congr fun lam ↦ by
        rw [neg_sub]
    rw [zero_add] at h2
    have h1_term : ∀ lam : ℝ, 0 < lam →
        lam ^ (gamma * v₂) * (|u.1| ^ v₁ / lam ^ v₁) =
          lam ^ (gamma * v₂ - v₁) * |u.1| ^ v₁ := fun lam hlam ↦ by
      rw [div_eq_mul_inv, ← Real.rpow_neg hlam.le, sub_eq_add_neg, Real.rpow_add hlam]
      ring
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hlg := Real.rpow_pos_of_pos hlam gamma
    rw [anisoRadial_def, abs_div, abs_div, abs_of_pos hlam, abs_of_pos hlg,
      Real.div_rpow (abs_nonneg _) hlam.le, Real.div_rpow (abs_nonneg _) hlg.le,
      ← Real.rpow_mul hlam.le, mul_add, h1_term lam hlam,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hlam (gamma * v₂)).ne']
  have ha2_ne : |u.2| ^ v₂ ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hu2) _).ne'
  have hlim_comb := (h_f.mul hL_lim).div hrho_lim ha2_ne
  rw [one_mul] at hlim_comb
  refine (hlim_comb.congr' ?_).trans_eq (congrArg 𝓝 ?_)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hv2_ne : u.2 / lam ^ gamma ≠ 0 := div_ne_zero hu2 (Real.rpow_pos_of_pos hlam gamma).ne'
    have h_ne : (u.1 / lam, u.2 / lam ^ gamma) ≠ (0, 0) := fun h0 ↦ hv2_ne (congrArg Prod.snd h0)
    have hL_ne : L (u.1 / lam, u.2 / lam ^ gamma) ≠ 0 :=
      (hF.pos_L_off_axis _ hv2_ne).ne'
    have hrho_ne : anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma) ≠ 0 :=
      (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos h_ne).ne'
    have hlam_ne : lam ^ (gamma * v₂) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    dsimp only [Function.comp_apply]
    calc (f (u.1 / lam, u.2 / lam ^ gamma) * anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma) /
          L (u.1 / lam, u.2 / lam ^ gamma)) * L (u.1 / lam, u.2 / lam ^ gamma) /
          (lam ^ (gamma * v₂) * anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma))
        = (lam ^ (gamma * v₂))⁻¹ * f (u.1 / lam, u.2 / lam ^ gamma) := by
          field_simp [hL_ne, hrho_ne, hlam_ne]
      _ = lam ^ (-(gamma * v₂)) * f (u.1 / lam, u.2 / lam ^ gamma) := by
          rw [Real.rpow_neg hlam.le]
  · rw [div_eq_mul_inv, Real.rpow_neg (abs_nonneg _)]

/-- Subcritical covariance limit `\eqref{Rlim}` for $0 < \gamma < \gamma_0$ and $\upsilon_2 < 1$
under `AssumptionFLRND2`. -/
theorem tendsto_scaledCov_flrnd2_lt_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) {v₁ v₂ mu ell gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f) (hgamma_pos : 0 < gamma)
    (hgamma : gamma < lrndGamma0 v₁ v₂) (hv₂_lt : v₂ < 1) (x y : PosQuad) :
    Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) lam gamma x y) atTop
      (𝓝 (lrndKappaMinusSq v₁ v₂ L * fbsKernel2D (lrndHm1 v₁ v₂) (lrndHm2 v₂) x y)) := by
  have hγ₀_gt : gamma < v₁ / v₂ := by simpa [lrndGamma0_def] using hgamma
  let q : ℝ := -(gamma * v₂)
  have hHm1_eq : lrndHm1 v₁ v₂ = 1 / 2 := by
    rw [lrndHm1_def, max_eq_right hv₂_lt.le, div_one]; ring
  have hHm2_eq : lrndHm2 v₂ = (1 + v₂) / 2 := by
    rw [lrndHm2_def, min_eq_left hv₂_lt.le]
  have hH_eq : lrndH v₁ v₂ mu gamma = 1 / 2 + gamma * ((1 + v₂) / 2) := by
    simp only [lrndH_def, hγ₀_gt.not_ge, ↓reduceIte, hHm1_eq, hHm2_eq]
  have hq_eq : q = 2 + 2 * gamma - 2 * lrndH v₁ v₂ mu gamma - 1 - gamma := by
    rw [hH_eq]; dsimp only [q]; ring
  have hcov_eq := scaledCov_eq_integral_rescaleG (f := X.f)
    (fun l g ↦ lrndNorm v₁ v₂ mu g l) (H := lrndH v₁ v₂ mu gamma) (gamma := gamma)
    (alpha₁ := 1) (alpha₂ := gamma) (q := q)
    (fun lam _ ↦ by rw [lrndNorm_def]) hq_eq x y
  have hG_meas := aestronglyMeasurable_rescaleG X.integrable_f x y gamma 1 gamma q
  obtain ⟨K, _, hK_ae⟩ := ae_bound_flrnd2_rho hF
  obtain ⟨C₁, _, hbd1⟩ := dirichlet_pair_bound_sq x.2.1 y.2.1
  obtain ⟨C₂, _, hbd2⟩ := dirichlet_pair_bound_sq x.2.2 y.2.2
  let bound : ℝ × ℝ → ℝ := fun u ↦ (C₁ * C₂ * K) *
    ((1 + u.1 ^ 2)⁻¹ * (|u.2| ^ (-v₂) * (1 + u.2 ^ 2)⁻¹))
  have hbound_int : Integrable bound volume := by
    have h1 := integrable_inv_one_add_sq
    have h2 := integrable_rpow_mul_one_add_sq_inv (p := -v₂) (by linarith) (by linarith [hF.v₂_pos])
    rw [Measure.volume_eq_prod]
    exact (h1.mul_prod h2).const_mul (C₁ * C₂ * K)
  let L₁ : ℝ := max (max 1 (2 / x.1.1)) (max 1 (2 / y.1.1))
  let L₂ : ℝ := (max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2))) ^ gamma⁻¹
  have hG_bound : ∀ᶠ lam in atTop, ∀ᵐ u ∂volume,
      ‖rescaleG X.f x y gamma 1 gamma q lam u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop (max 1 (max L₁ L₂))] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlam)
    have hL1 : L₁ ≤ lam ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlam)
    have hL2 : max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2)) ≤ lam ^ gamma := by
      have hle : L₂ ≤ lam := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlam)
      calc max (max 1 (2 / x.1.2)) (max 1 (2 / y.1.2))
          = L₂ ^ gamma := by
            dsimp only [L₂]
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hgamma_pos.ne', Real.rpow_one]
        _ ≤ lam ^ gamma := Real.rpow_le_rpow (by positivity) hle hgamma_pos.le
    have hqmp := quasiMeasurePreserving_rescale_piBox
      (Real.rpow_pos_of_pos hlam_pos 1) (Real.rpow_pos_of_pos hlam_pos gamma)
    have hK_S := hqmp.ae hK_ae
    rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)] at hK_S
    filter_upwards [ae_axes_ne_zero_lrnd, hK_S] with u ⟨_, hu2⟩ hfu
    rw [rescaleG_def]
    by_cases huS : u ∈ rescaleBox 1 gamma lam
    · rw [Set.indicator_of_mem huS]
      rw [rescaleBox_def] at huS
      have hu1_bd : |u.1| ≤ lam ^ (1 : ℝ) * Real.pi := by
        rw [Real.rpow_one] at huS ⊢
        rw [abs_le]; exact ⟨by linarith [huS.1.1], by linarith [huS.1.2]⟩
      have hu2_bd : |u.2| ≤ lam ^ gamma * Real.pi := by
        rw [abs_le]; exact ⟨by linarith [huS.2.1], by linarith [huS.2.2]⟩
      have hD1_bd : ‖rescaleD1 x y 1 lam u.1‖ ≤ C₁ * (1 + u.1 ^ 2)⁻¹ := by
        simpa [rescaleD1_def, Real.rpow_one] using hbd1 zero_lt_one hL1 hu1_bd
      have hD2_bd : ‖rescaleD2 x y gamma gamma lam u.2‖ ≤ C₂ * (1 + u.2 ^ 2)⁻¹ := by
        simpa [rescaleD2_def] using hbd2 hgamma_pos hL2 hu2_bd
      have hre_bd :
          |(rescaleD1 x y 1 lam u.1 * rescaleD2 x y gamma gamma lam u.2).re| ≤
            (C₁ * (1 + u.1 ^ 2)⁻¹) * (C₂ * (1 + u.2 ^ 2)⁻¹) :=
        (Complex.abs_re_le_norm _).trans ((norm_mul_le _ _).trans
          (mul_le_mul hD1_bd hD2_bd (norm_nonneg _) (by positivity)))
      have hfu' : X.f (u.1 / lam, u.2 / lam ^ gamma) ≤
          K * (anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma))⁻¹ := by
        simpa [Real.rpow_one] using hfu huS
      have ha2_pos : 0 < |u.2 / lam ^ gamma| :=
        abs_pos.mpr (div_ne_zero hu2 (Real.rpow_pos_of_pos hlam_pos gamma).ne')
      have hrho_le : (anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma))⁻¹ ≤
          |u.2 / lam ^ gamma| ^ (-v₂) := by
        have hle : |u.2 / lam ^ gamma| ^ v₂ ≤
            anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma) := by
          rw [anisoRadial_def]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
        rw [Real.rpow_neg ha2_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos ha2_pos _) hle
      have hpow2 : |u.2 / lam ^ gamma| ^ (-v₂) = lam ^ (gamma * v₂) * |u.2| ^ (-v₂) := by
        have hlg := Real.rpow_pos_of_pos hlam_pos gamma
        rw [abs_div, abs_of_pos hlg, Real.div_rpow (abs_nonneg _) hlg.le, div_eq_mul_inv,
          ← Real.rpow_neg hlg.le, neg_neg, ← Real.rpow_mul hlam_pos.le, mul_comm]
      have hcancel : lam ^ q * lam ^ (gamma * v₂) = 1 := by
        rw [← Real.rpow_add hlam_pos, show q + gamma * v₂ = 0 by dsimp [q]; ring, Real.rpow_zero]
      have hf_bd : lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ gamma) ≤
          K * |u.2| ^ (-v₂) := by
        rw [Real.rpow_one]
        calc lam ^ q * X.f (u.1 / lam, u.2 / lam ^ gamma)
            ≤ lam ^ q * (K * |u.2 / lam ^ gamma| ^ (-v₂)) := by
              refine mul_le_mul_of_nonneg_left (hfu'.trans ?_) (Real.rpow_nonneg hlam_pos.le _)
              gcongr
          _ = (lam ^ q * lam ^ (gamma * v₂)) * (K * |u.2| ^ (-v₂)) := by
              rw [hpow2]; ring
          _ = K * |u.2| ^ (-v₂) := by rw [hcancel, one_mul]
      have hf_nn : 0 ≤ lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ gamma) :=
        mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (X.nonneg_f _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
      calc |(rescaleD1 x y 1 lam u.1 * rescaleD2 x y gamma gamma lam u.2).re| *
            (lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ gamma))
          ≤ ((C₁ * (1 + u.1 ^ 2)⁻¹) * (C₂ * (1 + u.2 ^ 2)⁻¹)) * (K * |u.2| ^ (-v₂)) :=
            mul_le_mul hre_bd hf_bd hf_nn (by positivity)
        _ = bound u := by dsimp only [bound]; ring
    · rw [Set.indicator_of_notMem huS, norm_zero]
      dsimp only [bound]; positivity
  let limitVal : ℝ × ℝ → ℝ := fun u ↦
    (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
      (L (0, 1) * |u.2| ^ (1 - 2 * lrndHm2 v₂))
  have hG_lim : ∀ᵐ u ∂volume,
      Tendsto (fun lam ↦ rescaleG X.f x y gamma 1 gamma q lam u) atTop (𝓝 (limitVal u)) := by
    filter_upwards [ae_axes_ne_zero_lrnd] with u ⟨hu1, hu2⟩
    have hf_lim : Tendsto (fun lam : ℝ ↦
        lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ gamma)) atTop
        (𝓝 (L (0, 1) * |u.2| ^ (1 - 2 * lrndHm2 v₂))) := by
      have he : -v₂ = 1 - 2 * lrndHm2 v₂ := by rw [hHm2_eq]; ring
      rw [← he]
      exact (tendsto_f_rescale_flrnd2_lt_lt hF hgamma_pos hγ₀_gt hu2).congr fun lam ↦ by
        simp [q, Real.rpow_one]
    refine ((tendsto_rescale_re_diag x y hgamma_pos hu1 hu2).mul hf_lim).congr' ?_
    filter_upwards [eventually_mem_rescaleBox zero_lt_one hgamma_pos u] with lam huS
    rw [rescaleG_def, Set.indicator_of_mem huS]
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    bound hG_meas hG_bound hbound_int hG_lim
  have hlim_eq : ∫ u : ℝ × ℝ, limitVal u =
      lrndKappaMinusSq v₁ v₂ L * fbsKernel2D (lrndHm1 v₁ v₂) (lrndHm2 v₂) x y := by
    have h_pull : (fun u : ℝ × ℝ ↦ limitVal u) = fun u ↦ L (0, 1) *
        ((pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
          |u.2| ^ (1 - 2 * lrndHm2 v₂)) := by
      ext u; dsimp only [limitVal]; ring
    have hm2_0 : 0 < lrndHm2 v₂ := lt_trans (by norm_num) (lrndHm2_gt_half hF.v₂_pos)
    have hm2_1 := lrndHm2_lt_one_of_lt hv₂_lt
    rw [h_pull, integral_const_mul, ← spectralKernel2D_def,
      spectralKernel2D_rpow_half_left hm2_0 hm2_1, hHm1_eq, lrndKappaMinusSq_def]
    simp only [hv₂_lt, ↓reduceIte]; ring
  rw [hlim_eq] at hDCT
  exact hDCT.congr' hcov_eq.symm

/-- Subcritical covariance limit `\eqref{Rlim}` for $0 < \gamma < \gamma_0$ and $1 < \upsilon_2$
under `AssumptionFLRND2`. -/
theorem tendsto_scaledCov_flrnd2_lt_gt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) {v₁ v₂ mu ell gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f) (hgamma_pos : 0 < gamma)
    (hgamma : gamma < lrndGamma0 v₁ v₂) (hv₂_gt : 1 < v₂) (x y : PosQuad) :
    Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) lam gamma x y) atTop
      (𝓝 (lrndKappaMinusSq v₁ v₂ L * fbsKernel2D (lrndHm1 v₁ v₂) (lrndHm2 v₂) x y)) := by
  have hγ₀_gt : gamma < v₁ / v₂ := by simpa [lrndGamma0_def] using hgamma
  let alpha₂ : ℝ := v₁ / v₂
  have halpha₂_pos : 0 < alpha₂ := div_pos hF.v₁_pos hF.v₂_pos
  have hHm1_eq : lrndHm1 v₁ v₂ = (1 + v₁ - v₁ / v₂) / 2 := by
    rw [lrndHm1_def, max_eq_left hv₂_gt.le]
  have hHm2_eq : lrndHm2 v₂ = 1 := lrndHm2_eq_one_of_gt hv₂_gt.le
  have hH_eq : lrndH v₁ v₂ mu gamma = (1 + v₁ - v₁ / v₂) / 2 + gamma := by
    simp only [lrndH_def, hγ₀_gt.not_ge, ↓reduceIte, hHm1_eq, hHm2_eq, mul_one]
  let q : ℝ := -v₁
  have hq_eq : q = 2 + 2 * gamma - 2 * lrndH v₁ v₂ mu gamma - 1 - alpha₂ := by
    rw [hH_eq]; dsimp only [q, alpha₂]; ring
  have hcov_eq := scaledCov_eq_integral_rescaleG (f := X.f)
    (fun l g ↦ lrndNorm v₁ v₂ mu g l) (H := lrndH v₁ v₂ mu gamma) (gamma := gamma)
    (alpha₁ := 1) (alpha₂ := alpha₂) (q := q)
    (fun lam _ ↦ by rw [lrndNorm_def]) hq_eq x y
  have hG_meas := aestronglyMeasurable_rescaleG X.integrable_f x y gamma 1 alpha₂ q
  obtain ⟨K, hK_pos, hK_ae⟩ := ae_bound_flrnd2_rho hF
  obtain ⟨C₁, hC₁_pos, hbd1⟩ := dirichlet_pair_bound_sq x.2.1 y.2.1
  have hx2_pos : 0 < x.1.2 := x.2.2
  have hy2_pos : 0 < y.1.2 := y.2.2
  let bound : ℝ × ℝ → ℝ := fun u ↦ (C₁ * (x.1.2 * y.1.2) * K) *
    ((1 + u.1 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹)
  have hbound_int : Integrable bound volume :=
    (integrable_slice_bound_right hF.v₁_pos hv₂_gt hF.upsilon_gt_one).const_mul
      (C₁ * (x.1.2 * y.1.2) * K)
  let L₁ : ℝ := max (max 1 (2 / x.1.1)) (max 1 (2 / y.1.1))
  have hG_bound : ∀ᶠ lam in atTop, ∀ᵐ u ∂volume,
      ‖rescaleG X.f x y gamma 1 alpha₂ q lam u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop (max 1 L₁)] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlam)
    have hL1 : L₁ ≤ lam ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact le_trans (le_max_right _ _) hlam
    have hqmp := quasiMeasurePreserving_rescale_piBox
      (Real.rpow_pos_of_pos hlam_pos 1) (Real.rpow_pos_of_pos hlam_pos alpha₂)
    have hK_S := hqmp.ae hK_ae
    rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)] at hK_S
    filter_upwards [ae_axes_ne_zero_lrnd, hK_S] with u _ hfu
    rw [rescaleG_def]
    by_cases huS : u ∈ rescaleBox 1 alpha₂ lam
    · rw [Set.indicator_of_mem huS]
      rw [rescaleBox_def] at huS
      have hu1_bd : |u.1| ≤ lam ^ (1 : ℝ) * Real.pi := by
        rw [Real.rpow_one] at huS ⊢
        rw [abs_le]; exact ⟨by linarith [huS.1.1], by linarith [huS.1.2]⟩
      have hD1_bd : ‖rescaleD1 x y 1 lam u.1‖ ≤ C₁ * (1 + u.1 ^ 2)⁻¹ := by
        simpa [rescaleD1_def, Real.rpow_one] using hbd1 zero_lt_one hL1 hu1_bd
      have hD2_bd : ‖rescaleD2 x y gamma alpha₂ lam u.2‖ ≤ x.1.2 * y.1.2 := by
        rw [rescaleD2_def, norm_mul, RCLike.norm_conj]
        exact mul_le_mul (norm_dirichlet_super_le hlam_pos x.2.2 u.2)
          (norm_dirichlet_super_le hlam_pos y.2.2 u.2) (norm_nonneg _) x.2.2.le
      have hre_bd :
          |(rescaleD1 x y 1 lam u.1 * rescaleD2 x y gamma alpha₂ lam u.2).re| ≤
            (C₁ * (1 + u.1 ^ 2)⁻¹) * (x.1.2 * y.1.2) :=
        (Complex.abs_re_le_norm _).trans ((norm_mul_le _ _).trans
          (mul_le_mul hD1_bd hD2_bd (norm_nonneg _) (by positivity)))
      have hf_bd : lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ alpha₂) ≤
          K * (anisoRadial v₁ v₂ u)⁻¹ := by
        dsimp only [q]
        exact flrnd2_rho_scale_bound hF.v₁_pos hF.v₂_pos hlam_pos (hfu huS)
      have hf_nn : 0 ≤ lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ alpha₂) :=
        mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (X.nonneg_f _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
      calc |(rescaleD1 x y 1 lam u.1 * rescaleD2 x y gamma alpha₂ lam u.2).re| *
            (lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ alpha₂))
          ≤ ((C₁ * (1 + u.1 ^ 2)⁻¹) * (x.1.2 * y.1.2)) * (K * (anisoRadial v₁ v₂ u)⁻¹) :=
            mul_le_mul hre_bd hf_bd hf_nn (by positivity)
        _ = bound u := by dsimp only [bound]; ring
    · rw [Set.indicator_of_notMem huS, norm_zero]
      dsimp only [bound]
      have hρ_nn : 0 ≤ (anisoRadial v₁ v₂ u)⁻¹ := inv_nonneg.mpr (anisoRadial_nonneg v₁ v₂ u)
      positivity
  let limitVal : ℝ × ℝ → ℝ := fun u ↦
    ((pairKernel1D x.1.1 y.1.1 u.1).re * (x.1.2 * y.1.2)) * (L u / anisoRadial v₁ v₂ u)
  have hG_lim : ∀ᵐ u ∂volume,
      Tendsto (fun lam ↦ rescaleG X.f x y gamma 1 alpha₂ q lam u) atTop (𝓝 (limitVal u)) := by
    filter_upwards [ae_axes_ne_zero_lrnd] with u ⟨hu1, hu2⟩
    have hD1_lim := tendsto_rescaleD1_one x y hu1
    have hD2_lim : Tendsto (fun lam ↦ rescaleD2 x y gamma alpha₂ lam u.2) atTop
        (𝓝 ((x.1.2 * y.1.2 : ℝ) : ℂ)) := by
      simpa only [rescaleD2_def] using
        tendsto_dirichlet_super_pair hgamma_pos hγ₀_gt x.2.2 y.2.2 u.2
    have hre_lim : Tendsto (fun lam ↦
        (rescaleD1 x y 1 lam u.1 * rescaleD2 x y gamma alpha₂ lam u.2).re) atTop
        (𝓝 ((pairKernel1D x.1.1 y.1.1 u.1).re * (x.1.2 * y.1.2))) := by
      have h := (Complex.continuous_re.tendsto _).comp (hD1_lim.mul hD2_lim)
      rwa [mul_comm, Complex.re_ofReal_mul, mul_comm] at h
    have hf_lim : Tendsto (fun lam : ℝ ↦
        lam ^ q * X.f (u.1 / lam ^ (1 : ℝ), u.2 / lam ^ alpha₂)) atTop
        (𝓝 (L u / anisoRadial v₁ v₂ u)) := by
      simpa only [q, Real.rpow_one, alpha₂] using tendsto_f_rescale_flrnd2_rho hF hu2
    refine (hre_lim.mul hf_lim).congr' ?_
    filter_upwards [eventually_mem_rescaleBox zero_lt_one halpha₂_pos u] with lam huS
    rw [rescaleG_def, Set.indicator_of_mem huS]
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    bound hG_meas hG_bound hbound_int hG_lim
  have hint_limit : Integrable limitVal volume := by
    obtain ⟨M_L, hML_pos, hL_bd⟩ :=
      hF.inv_L.bdd_of_continuousOn hF.cont_L hF.v₁_pos hF.v₂_pos
    obtain ⟨C_k, hCk_pos, hK_bd⟩ := norm_pairKernel1D_le x.1.1 y.1.1
    have hL_meas : AEStronglyMeasurable L volume := by
      have hres : AEStronglyMeasurable L (volume.restrict {x : ℝ × ℝ | x ≠ (0, 0)}) :=
        hF.cont_L.aestronglyMeasurable isClosed_singleton.isOpen_compl.measurableSet
      have hae : ∀ᵐ z : ℝ × ℝ ∂volume, z ∈ {x : ℝ × ℝ | x ≠ (0, 0)} :=
        ae_axes_ne_zero_lrnd.mono fun z hz h0 ↦ hz.1 (congrArg Prod.fst h0)
      rwa [Measure.restrict_eq_self_of_ae_mem hae] at hres
    have hv₂_pos : 0 < v₂ := hF.v₂_pos
    have hrho_meas : Measurable (anisoRadial v₁ v₂) :=
      ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hF.v₁_pos.le).add
        ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hv₂_pos.le)
        |>.measurable
    have hker_meas : Measurable (fun u₁ : ℝ ↦ (pairKernel1D x.1.1 y.1.1 u₁).re) := by
      have hfun : pairKernel1D x.1.1 y.1.1 = fun u₁ : ℝ ↦
          (1 - Complex.exp (Complex.I * (x.1.1 : ℂ) * (u₁ : ℂ))) *
            (1 - Complex.exp (-Complex.I * (y.1.1 : ℂ) * (u₁ : ℂ))) / ((u₁ : ℂ) ^ 2) :=
        funext (pairKernel1D_def x.1.1 y.1.1)
      exact Complex.continuous_re.measurable.comp (by rw [hfun]; fun_prop)
    have hmeas : AEStronglyMeasurable limitVal volume :=
      ((hker_meas.comp measurable_fst).mul measurable_const).aestronglyMeasurable.mul
        (hL_meas.mul hrho_meas.inv.aestronglyMeasurable)
    have hmaj := (integrable_slice_bound_right hF.v₁_pos hv₂_gt hF.upsilon_gt_one).const_mul
      (C_k * (x.1.2 * y.1.2) * M_L)
    refine hmaj.mono' hmeas ?_
    filter_upwards [ae_axes_ne_zero_lrnd] with u ⟨_, hu2⟩
    have hu_ne : u ≠ (0, 0) := fun h0 ↦ hu2 (congrArg Prod.snd h0)
    have hρ_pos : 0 < anisoRadial v₁ v₂ u := anisoRadial_pos_of_ne_zero hF.v₁_pos hv₂_pos hu_ne
    have hker_abs : |(pairKernel1D x.1.1 y.1.1 u.1).re * (x.1.2 * y.1.2)| ≤
        C_k * (1 + u.1 ^ 2)⁻¹ * (x.1.2 * y.1.2) := by
      rw [abs_mul, abs_of_pos (mul_pos x.2.2 y.2.2)]
      exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hK_bd u.1))
        (mul_pos x.2.2 y.2.2).le
    have hL_div : |L u / anisoRadial v₁ v₂ u| ≤ M_L * (anisoRadial v₁ v₂ u)⁻¹ := by
      rw [abs_of_nonneg (div_nonneg (hF.nonneg_L u hu_ne) hρ_pos.le), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hL_bd u hu_ne))
        (inv_nonneg.mpr hρ_pos.le)
    rw [Real.norm_eq_abs, abs_mul]
    calc |(pairKernel1D x.1.1 y.1.1 u.1).re * (x.1.2 * y.1.2)| * |L u / anisoRadial v₁ v₂ u|
        ≤ (C_k * (1 + u.1 ^ 2)⁻¹ * (x.1.2 * y.1.2)) * (M_L * (anisoRadial v₁ v₂ u)⁻¹) :=
          mul_le_mul hker_abs hL_div (abs_nonneg _)
            (mul_nonneg (mul_nonneg hCk_pos.le (by positivity)) (mul_pos x.2.2 y.2.2).le)
      _ = (C_k * (x.1.2 * y.1.2) * M_L) * ((1 + u.1 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹) := by ring
  have hlim_eq : ∫ u : ℝ × ℝ, limitVal u =
      lrndKappaMinusSq v₁ v₂ L * fbsKernel2D (lrndHm1 v₁ v₂) (lrndHm2 v₂) x y := by
    have hint_prod : Integrable limitVal (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod]
    have hslice_ae : (fun u₁ : ℝ ↦ ∫ u₂ : ℝ, limitVal (u₁, u₂)) =ᵐ[volume] fun u₁ : ℝ ↦
        (x.1.2 * y.1.2 * ∫ w : ℝ, L (1, w) / (1 + |w| ^ v₂)) *
          ((pairKernel1D x.1.1 y.1.1 u₁).re * |u₁| ^ (1 - 2 * lrndHm1 v₁ v₂)) := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₁ hu1
      have he : v₁ / v₂ - v₁ = 1 - 2 * lrndHm1 v₁ v₂ := by
        rw [hHm1_eq]; ring
      dsimp only [limitVal]
      rw [integral_const_mul, integral_L_div_rho_slice_u2 hF hu1, he]
      ring
    have hm1_0 : 0 < lrndHm1 v₁ v₂ :=
      lt_of_lt_of_le (by norm_num) (lrndHm1_ge_half hF.v₁_pos hF.v₂_pos)
    have hm1_1 := lrndHm1_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one
    have h1d : ∫ u₁ : ℝ, (pairKernel1D x.1.1 y.1.1 u₁).re * |u₁| ^ (1 - 2 * lrndHm1 v₁ v₂) =
        fbmSpectralConst (lrndHm1 v₁ v₂) * fbsKernel1D (lrndHm1 v₁ v₂) x.1.1 y.1.1 := by
      simpa only [pairKernel1D_def] using
        integral_one_sub_exp_pair_rpow hm1_0 hm1_1 x.2.1 y.2.1
    rw [Measure.volume_eq_prod, integral_prod _ hint_prod, integral_congr_ae hslice_ae,
      integral_const_mul, h1d, fbsKernel2D_def, hHm2_eq, fbsKernel1D_one, lrndKappaMinusSq_def]
    simp only [hv₂_gt.not_gt, ↓reduceIte]; ring
  rw [hlim_eq] at hDCT
  exact hDCT.congr' hcov_eq.symm

/-- Unified subcritical covariance limit `\eqref{Rlim}` for $0 < \gamma < \gamma_0$ when
$\upsilon_2 \ne 1$. -/
theorem tendsto_scaledCov_flrnd2_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) {v₁ v₂ mu ell gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f) (hgamma_pos : 0 < gamma)
    (hgamma : gamma < lrndGamma0 v₁ v₂) (hv₂_ne : v₂ ≠ 1) (x y : PosQuad) :
    Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) lam gamma x y) atTop
      (𝓝 (lrndKappaMinusSq v₁ v₂ L * fbsKernel2D (lrndHm1 v₁ v₂) (lrndHm2 v₂) x y)) := by
  rcases lt_or_gt_of_ne hv₂_ne with hv₂_lt | hv₂_gt
  · exact tendsto_scaledCov_flrnd2_lt_lt X hF hgamma_pos hgamma hv₂_lt x y
  · exact tendsto_scaledCov_flrnd2_lt_gt X hF hgamma_pos hgamma hv₂_gt x y

/-- Unified supercritical covariance limit `\eqref{Rlim}` for $\gamma > \gamma_0$ when
$\upsilon_1 + \mu \upsilon_1 / \upsilon_2 \ne 1$. -/
theorem tendsto_scaledCov_flrnd2_gt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) {v₁ v₂ mu ell gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f) (hgamma : lrndGamma0 v₁ v₂ < gamma)
    (hcrit : v₁ + mu * v₁ / v₂ ≠ 1)
    (hf_axis : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu)
    (x y : PosQuad) :
    Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) lam gamma x y) atTop
      (𝓝 (lrndKappaPlusSq v₁ v₂ mu ell L *
        fbsKernel2D (lrndHp1 v₁ v₂ mu) (lrndHp2 v₁ v₂ mu) x y)) := by
  rcases lt_or_gt_of_ne hcrit with hlt | hgt
  · exact tendsto_scaledCov_flrnd2_gt_lt X hF hgamma hlt hf_axis x y
  · exact tendsto_scaledCov_flrnd2_gt_gt X hF hgamma hgt hf_axis x y

/-- Complete covariance limit `\eqref{Rlim}` across all $\gamma > 0$ under `AssumptionFLRND2`
and the errata-repaired conditions. -/
theorem tendsto_scaledCov_flrnd2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) {v₁ v₂ mu ell gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f) (hgamma : 0 < gamma)
    (hv₂_ne : v₂ ≠ 1) (hcrit : v₁ + mu * v₁ / v₂ ≠ 1)
    (hf_axis : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu)
    (x y : PosQuad) :
    Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) lam gamma x y) atTop
      (𝓝 (if lrndGamma0 v₁ v₂ < gamma then
          lrndKappaPlusSq v₁ v₂ mu ell L *
            fbsKernel2D (lrndHp1 v₁ v₂ mu) (lrndHp2 v₁ v₂ mu) x y
        else if gamma < lrndGamma0 v₁ v₂ then
          lrndKappaMinusSq v₁ v₂ L * fbsKernel2D (lrndHm1 v₁ v₂) (lrndHm2 v₂) x y
        else
          spectralKernel2D (lrndSpectralWeight v₁ v₂ L) x y)) := by
  rcases lt_trichotomy gamma (lrndGamma0 v₁ v₂) with hlt | heq | hgt
  · simp only [hlt.not_gt, hlt, ↓reduceIte]
    exact tendsto_scaledCov_flrnd2_lt X hF hgamma hlt hv₂_ne x y
  · simp only [heq, lt_irrefl, ↓reduceIte]
    exact tendsto_scaledCov_flrnd2_crit X hF x y
  · simp only [hgt, ↓reduceIte]
    exact tendsto_scaledCov_flrnd2_gt X hF hgt hcrit hf_axis x y

end LRNDCovarianceSubcritAndCrit

end Papers.arxiv_2301_02015
