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

public import Papers.arxiv_2301_02015.LRNDCovariance

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2301_02015.RadialIntegrability
import Papers.arxiv_2301_02015.SpectralBounds

/-!
# Long-Range Negative Dependence: Scaling Limits and Scaling Transition (Theorem 3)

Formalizes the Lindeberg condition `\eqref{LindX}`, finite-dimensional Gaussian scaling limits in
the supercritical ($\gamma > \gamma_0$), critical ($\gamma = \gamma_0$), and subcritical
($0 < \gamma < \gamma_0$) regimes, scaling transition (`\label{deftrans}`), and Theorem 3
(`\label{thmGaussLRND}`) under `AssumptionFLRND2` in Donatas Surgailis, *Scaling transition for
singular linear random fields on $\mathbb{Z}^2$: spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `tendsto_linearWeightsSup_flrnd2`: verification of the Lindeberg criterion `\eqref{LindX}` across
  all $\gamma > 0$ using the $\ell^2$ criterion for $\gamma \le \gamma_0$ and weighted AM--GM with
  the hyperbolic criterion for $\gamma > \gamma_0$.
- `tendstoFDD_of_FLRND2_gt`, `tendstoFDD_of_FLRND2_crit`, `tendstoFDD_of_FLRND2_lt`:
  finite-dimensional Gaussian convergence in the three anisotropy regimes.
- `exhibitsScalingTransition_of_FLRND2`: existence of scaling transition at
  $\gamma_0 = \upsilon_1/\upsilon_2$.
- `thmGaussLRND`: complete formalization of Theorem 3 (`\label{thmGaussLRND}`).

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Theorem 3 (`\label{thmGaussLRND}`),
  `\eqref{VLRND}`, `\eqref{V0G}`, `\eqref{HgammaLRDN}`.

## Formalization notes
- Excludes $\upsilon_2 = 1$ (which requires an extra logarithmic factor for $\gamma < \gamma_0$),
  corrects the critical condition $\upsilon_1 + \upsilon_2/\upsilon_1 \ne 1$ in the source
  statement to $\upsilon_1 + \mu \upsilon_1/\upsilon_2 \ne 1$, and assumes the off-origin axis-decay
  bound $f(\mathbf{u}) \le M |u_2|^\mu$ away from $\mathbf{0}$ on $\Pi^2$ needed for dominated
  convergence when $\gamma > \gamma_0$.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

local instance instIsProbabilityMeasureFbsLrnd {H₁ H₂ : ℝ}
    (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1) (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) :
    IsProbabilityMeasure (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1) := by
  rw [fractionalBrownianSheetLaw_def]
  exact inferInstanceAs (IsProbabilityMeasure (gaussianProcessLaw 0 _ _))

local instance instIsProbabilityMeasureSpectralLrnd {g : ℝ × ℝ → ℝ}
    (hg_nonneg : ∀ u : ℝ × ℝ, 0 ≤ g u)
    (hg_int : Integrable (fun u : ℝ × ℝ ↦ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * g u) volume) :
    IsProbabilityMeasure (spectralGaussianLaw hg_nonneg hg_int) := by
  rw [spectralGaussianLaw_def]
  exact inferInstanceAs (IsProbabilityMeasure (gaussianProcessLaw 0 _ _))

section LRNDLindeberg

private lemma rpow_weighted_am_gm {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    a ^ θ * b ^ (1 - θ) ≤ a + b := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp only [Real.rpow_zero, sub_zero, Real.rpow_one, one_mul]
    exact le_add_of_nonneg_left ha
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt
  · simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
    exact le_add_of_nonneg_right hb
  let m : ℝ := max a b
  have hm_nn : 0 ≤ m := le_trans ha (le_max_left _ _)
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · have ha0 : a = 0 := le_antisymm ((le_max_left a b).trans hm0.symm.le) ha
    have hb0 : b = 0 := le_antisymm ((le_max_right a b).trans hm0.symm.le) hb
    rw [ha0, hb0, Real.zero_rpow hθ_pos.ne', zero_mul, add_zero]
  · have ha_le : a ^ θ ≤ m ^ θ := Real.rpow_le_rpow ha (le_max_left _ _) hθ_pos.le
    have hb_le : b ^ (1 - θ) ≤ m ^ (1 - θ) :=
      Real.rpow_le_rpow hb (le_max_right _ _) (sub_nonneg.mpr hθ1)
    have hm_le : m ≤ a + b := max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)
    calc a ^ θ * b ^ (1 - θ) ≤ m ^ θ * m ^ (1 - θ) :=
          mul_le_mul ha_le hb_le (Real.rpow_nonneg hb _) (Real.rpow_nonneg hm_nn _)
      _ = m ^ (θ + (1 - θ)) := (Real.rpow_add hm_pos _ _).symm
      _ = m := by rw [add_sub_cancel, Real.rpow_one]
      _ ≤ a + b := hm_le

private lemma ae_bound_flrnd2_hyp_split {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f)
    (hf_axis : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → f u ≤ M * |u.2| ^ mu)
    {θ p₁ p₂ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp₁ : p₁ = θ * (v₁ + mu * v₁ / v₂))
    (hp₂ : p₂ = (1 - θ) * (v₂ + mu) - mu) :
    ∃ K > 0, ∀ᵐ u ∂volume.restrict piBox, f u ≤ K * |u.1| ^ (-p₁) * |u.2| ^ (-p₂) := by
  obtain ⟨K, hK_pos, hK_ae⟩ := ae_bound_flrnd2_mu hF hf_axis
  refine ⟨K, hK_pos, ?_⟩
  have hae_axes : ∀ᵐ u ∂volume.restrict piBox, u.1 ≠ 0 ∧ u.2 ≠ 0 :=
    ae_restrict_of_ae ae_axes_ne_zero_lrnd
  filter_upwards [hK_ae, hae_axes] with u hfu ⟨hu1, hu2⟩
  have ha1_pos : 0 < |u.1| := abs_pos.mpr hu1
  have ha2_pos : 0 < |u.2| := abs_pos.mpr hu2
  have ha_pos : 0 < |u.1| ^ v₁ := Real.rpow_pos_of_pos ha1_pos v₁
  have hb_pos : 0 < |u.2| ^ v₂ := Real.rpow_pos_of_pos ha2_pos v₂
  let w : ℝ := 1 + mu / v₂
  have hw_pos : 0 < w := by dsimp [w]; exact add_pos zero_lt_one (div_pos hF.mu_pos hF.v₂_pos)
  have ham : (|u.1| ^ v₁) ^ θ * (|u.2| ^ v₂) ^ (1 - θ) ≤ anisoRadial v₁ v₂ u := by
    rw [anisoRadial_def]
    exact rpow_weighted_am_gm ha_pos.le hb_pos.le hθ0 hθ1
  have hprod_pos : 0 < (|u.1| ^ v₁) ^ θ * (|u.2| ^ v₂) ^ (1 - θ) :=
    mul_pos (Real.rpow_pos_of_pos ha_pos θ) (Real.rpow_pos_of_pos hb_pos (1 - θ))
  have hrho_le : (anisoRadial v₁ v₂ u) ^ (-w) ≤
      (|u.1| ^ v₁) ^ (θ * (-w)) * (|u.2| ^ v₂) ^ ((1 - θ) * (-w)) := by
    calc (anisoRadial v₁ v₂ u) ^ (-w)
        ≤ ((|u.1| ^ v₁) ^ θ * (|u.2| ^ v₂) ^ (1 - θ)) ^ (-w) :=
          Real.rpow_le_rpow_of_nonpos hprod_pos ham (neg_nonpos.mpr hw_pos.le)
      _ = ((|u.1| ^ v₁) ^ θ) ^ (-w) * ((|u.2| ^ v₂) ^ (1 - θ)) ^ (-w) :=
          Real.mul_rpow (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg hb_pos.le _)
      _ = (|u.1| ^ v₁) ^ (θ * (-w)) * (|u.2| ^ v₂) ^ ((1 - θ) * (-w)) := by
          rw [← Real.rpow_mul ha_pos.le, ← Real.rpow_mul hb_pos.le]
  have hpow1 : (|u.1| ^ v₁) ^ (θ * (-w)) = |u.1| ^ (-p₁) := by
    rw [← Real.rpow_mul ha1_pos.le]
    congr 1
    rw [hp₁]
    dsimp only [w]
    field_simp [hF.v₂_pos.ne']
  have hpow2 : |u.2| ^ mu * (|u.2| ^ v₂) ^ ((1 - θ) * (-w)) = |u.2| ^ (-p₂) := by
    rw [← Real.rpow_mul ha2_pos.le, ← Real.rpow_add ha2_pos]
    congr 1
    rw [hp₂]
    dsimp only [w]
    field_simp [hF.v₂_pos.ne']
    ring
  calc f u ≤ K * |u.2| ^ mu * (anisoRadial v₁ v₂ u) ^ (-w) := hfu
    _ ≤ K * |u.2| ^ mu * ((|u.1| ^ v₁) ^ (θ * (-w)) * (|u.2| ^ v₂) ^ ((1 - θ) * (-w))) :=
        mul_le_mul_of_nonneg_left hrho_le (mul_nonneg hK_pos.le (Real.rpow_nonneg ha2_pos.le _))
    _ = K * (|u.1| ^ v₁) ^ (θ * (-w)) * (|u.2| ^ mu * (|u.2| ^ v₂) ^ ((1 - θ) * (-w))) := by
        ring
    _ = K * |u.1| ^ (-p₁) * |u.2| ^ (-p₂) := by rw [hpow1, hpow2]

/-- Verification of the Lindeberg criterion `\eqref{LindX}` for all $\gamma > 0$ under
`AssumptionFLRND2` and the off-origin axis decay bound. -/
theorem tendsto_linearWeightsSup_flrnd2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) {v₁ v₂ mu ell gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f) (hgamma : 0 < gamma)
    (hf_axis : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu)
    (x : PosQuad) :
    Tendsto (fun lam ↦ (lrndNorm v₁ v₂ mu gamma lam)⁻¹ * LinearWeightsSup X.a lam gamma x)
      atTop (𝓝 0) := by
  by_cases hle : gamma ≤ lrndGamma0 v₁ v₂
  · have hH := lrndH_gt_half_one_add_of_le (mu := mu) hF.v₁_pos hF.v₂_pos hgamma hle
    exact tendsto_linearWeightsSup_of_l2 X hgamma hH
      (.of_forall fun lam ↦ by rw [lrndNorm_def]) x
  · have hgt : lrndGamma0 v₁ v₂ < gamma := lt_of_not_ge hle
    have hγ₀_lt : v₁ / v₂ < gamma := by simpa [lrndGamma0_def] using hgt
    let W : ℝ := v₁ + mu * v₁ / v₂
    have hW_pos : 0 < W := by
      have := hF.v₁_pos; have := hF.v₂_pos; have := hF.mu_pos; dsimp [W]; positivity
    by_cases hW_lt : W < 1
    · obtain ⟨K, _, hK_ae⟩ := ae_bound_flrnd2_hyp_split hF hf_axis (θ := 1) (p₁ := W) (p₂ := -mu)
        zero_le_one le_rfl (by ring) (by ring)
      have hmu_le : mu ≤ v₂ / v₁ - v₂ := by
        have hm := mul_le_mul_of_nonneg_right hW_lt.le (div_pos hF.v₂_pos hF.v₁_pos).le
        have heq : W * (v₂ / v₁) = v₂ + mu := by
          dsimp [W]; field_simp [hF.v₁_pos.ne', hF.v₂_pos.ne']
        linarith
      have hH_eq : lrndH v₁ v₂ mu gamma = (1 + W) / 2 + gamma * ((1 - mu) / 2) := by
        simp only [lrndH_def, hγ₀_lt.le, ↓reduceIte, lrndHp1_def, lrndHp2_def, min_eq_left hW_lt.le,
          min_eq_left hmu_le, W]
      have hH_gt : max 0 (W / 2) + gamma * max 0 (-mu / 2) < lrndH v₁ v₂ mu gamma := by
        rw [max_eq_right (by positivity), max_eq_left (by linarith [hF.mu_pos]), mul_zero,
          add_zero, hH_eq]
        have : 0 < gamma * ((1 - mu) / 2) := mul_pos hgamma (by linarith [hF.mu_lt_one])
        linarith
      exact tendsto_linearWeightsSup_of_hyp X hgamma (by linarith) hW_lt
        (by linarith [hF.mu_lt_one]) (by linarith [hF.mu_pos]) hK_ae hH_gt
        (.of_forall fun _ ↦ by rw [lrndNorm_def]) x
    · have hW_ge : 1 ≤ W := le_of_not_gt hW_lt
      let r : ℝ := v₂ / v₁
      have hr_pos : 0 < r := div_pos hF.v₂_pos hF.v₁_pos
      let q₂ : ℝ := v₂ - r
      have hq2_ge_neg_mu : -mu ≤ q₂ := by
        have hm := mul_le_mul_of_nonneg_right hW_ge hr_pos.le
        have heq : W * r = v₂ + mu := by
          dsimp [W, r]; field_simp [hF.v₁_pos.ne', hF.v₂_pos.ne']
        dsimp only [q₂]
        linarith
      have hq2_gt_neg1 : -1 < q₂ := by linarith [hF.mu_lt_one]
      have hq2_lt_1 : q₂ < 1 := by
        have hup := hF.upsilon_gt_one
        rw [anisoOrder_def, one_div, one_div] at hup
        have hmul := mul_lt_mul_of_pos_left hup hF.v₂_pos
        rw [mul_one, mul_add, mul_inv_cancel₀ hF.v₂_pos.ne'] at hmul
        have hr_eq : r = v₂ * v₁⁻¹ := by dsimp [r]; ring
        dsimp only [q₂]; linarith
      let ε : ℝ := min (1 / 2) ((1 - q₂) / (2 * r))
      have hε_pos : 0 < ε := lt_min (by positivity) (div_pos (by linarith) (by positivity))
      have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
      have hε_r_le : ε * r ≤ (1 - q₂) / 2 := by
        calc ε * r ≤ ((1 - q₂) / (2 * r)) * r := mul_le_mul_of_nonneg_right (min_le_right _ _)
              hr_pos.le
          _ = (1 - q₂) / 2 := by field_simp [hr_pos.ne']
      let θ : ℝ := (1 - ε) / W
      have hθ_nn : 0 ≤ θ := div_nonneg (by linarith) hW_pos.le
      have hθ_le : θ ≤ 1 := (div_le_one hW_pos).mpr (by linarith)
      let p₁ : ℝ := 1 - ε
      let p₂ : ℝ := q₂ + ε * r
      have hp₁_eq : p₁ = θ * W := by dsimp only [p₁, θ]; field_simp [hW_pos.ne']
      have hp₂_eq : p₂ = (1 - θ) * (v₂ + mu) - mu := by
        have hv_eq : v₂ + mu = r * W := by
          dsimp [r, W]; field_simp [hF.v₁_pos.ne', hF.v₂_pos.ne']
        dsimp only [p₂, q₂]
        calc v₂ - r + ε * r = (v₂ + mu) - mu - (1 - ε) * r := by ring
          _ = r * W - mu - (θ * W) * r := by rw [hv_eq, ← hp₁_eq]
          _ = (1 - θ) * (r * W) - mu := by ring
          _ = (1 - θ) * (v₂ + mu) - mu := by rw [← hv_eq]
      obtain ⟨K, _, hK_ae⟩ := ae_bound_flrnd2_hyp_split hF hf_axis hθ_nn hθ_le hp₁_eq hp₂_eq
      have hp1_gt : -1 < p₁ := by dsimp [p₁]; linarith
      have hp1_lt : p₁ < 1 := by dsimp [p₁]; linarith
      have hp2_gt : -1 < p₂ := by dsimp [p₂]; nlinarith [mul_pos hε_pos hr_pos]
      have hp2_lt : p₂ < 1 := by dsimp [p₂]; linarith
      have hmu_ge : v₂ / v₁ - v₂ ≤ mu := by dsimp only [q₂, r] at hq2_ge_neg_mu; linarith
      have hW_ge' : 1 ≤ v₁ + mu * v₁ / v₂ := hW_ge
      have hH_eq : lrndH v₁ v₂ mu gamma = 1 + gamma * ((1 + q₂) / 2) := by
        rw [lrndH_def, ite_eq_left_iff.mpr (fun h ↦ absurd hγ₀_lt.le h), lrndHp1_def, lrndHp2_def,
          min_eq_right hW_ge', min_eq_right hmu_ge]
        dsimp only [q₂, r]
        ring
      have hm1 : max 0 (p₁ / 2) < 1 := max_lt zero_lt_one (by dsimp [p₁]; linarith)
      have hm2 : max 0 (p₂ / 2) ≤ (1 + q₂) / 2 :=
        max_le (by linarith) (by dsimp [p₂]; linarith)
      have hH_gt : max 0 (p₁ / 2) + gamma * max 0 (p₂ / 2) < lrndH v₁ v₂ mu gamma := by
        rw [hH_eq]
        nlinarith
      exact tendsto_linearWeightsSup_of_hyp X hgamma hp1_gt hp1_lt hp2_gt hp2_lt hK_ae hH_gt
        (.of_forall fun _ ↦ by rw [lrndNorm_def]) x

end LRNDLindeberg

section LRNDScalingLimits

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

private lemma eventually_lrndNorm_ne_zero (v₁ v₂ mu gamma : ℝ) :
    ∀ᶠ lam in atTop, lrndNorm v₁ v₂ mu gamma lam ≠ 0 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [lrndNorm_def]
  exact (Real.rpow_pos_of_pos hlam _).ne'

/-- Supercritical FDD scaling limit in Theorem 3 (`\label{thmGaussLRND}`) for
$\gamma > \gamma_0$. -/
theorem tendstoFDD_of_FLRND2_gt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ mu ell gamma : ℝ}
    {L : ℝ × ℝ → ℝ} (hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f) (hgamma : lrndGamma0 v₁ v₂ < gamma)
    (hcrit : v₁ + mu * v₁ / v₂ ≠ 1)
    (hf_axis : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu) :
    let hHp1_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (lrndHp1_gt_half hF.v₁_pos hF.v₂_pos hF.mu_pos).le
    let hHp1_1 := lrndHp1_le_one v₁ v₂ mu
    let hHp2_0 := (lrndHp2_pos hF.mu_lt_one).le
    let hHp2_1 := (lrndHp2_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one hF.mu_pos).le
    TendstoFDD
      (fun lam x ω ↦ (lrndNorm v₁ v₂ mu gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
      (fun x ω ↦ Real.sqrt (lrndKappaPlusSq v₁ v₂ mu ell L) * ω x)
      (fractionalBrownianSheetLaw hHp1_0 hHp1_1 hHp2_0 hHp2_1) := by
  intro hHp1_0 hHp1_1 hHp2_0 hHp2_1
  have hgamma_pos : 0 < gamma := (lrndGamma0_pos hF.v₁_pos hF.v₂_pos).trans hgamma
  let κ : ℝ := Real.sqrt (lrndKappaPlusSq v₁ v₂ mu ell L)
  have hκ_sq : κ ^ 2 = lrndKappaPlusSq v₁ v₂ mu ell L :=
    Real.sq_sqrt (lrndKappaPlusSq_pos hF hcrit).le
  refine tendstoFDD_partialSum_of_cov_lindeberg_eq X hgamma_pos
    (eventually_lrndNorm_ne_zero v₁ v₂ mu gamma)
    (tendsto_scaledCov_flrnd2_gt X hF hgamma hcrit hf_axis)
    (tendsto_linearWeightsSup_flrnd2 X hF hgamma_pos hf_axis)
    (V := fun x (ω : PosQuad → ℝ) ↦ κ * ω x)
    (fun x ↦ measurable_const.mul (measurable_pi_apply x))
    (isGaussianProcess_smul_fbs hHp1_0 hHp1_1 hHp2_0 hHp2_1 κ)
    (fun x ↦ by
      rw [integral_const_mul, fractionalBrownianSheetLaw_def, integral_eval_gaussianProcessLaw,
        Pi.zero_apply, mul_zero])
    (fun x y ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, fractionalBrownianSheetLaw_def,
        covariance_eval_gaussianProcessLaw, ← mul_assoc, ← sq, hκ_sq])

/-- Well-balanced FDD scaling limit in Theorem 3 (`\label{thmGaussLRND}`) at
$\gamma = \gamma_0 = \upsilon_1 / \upsilon_2$. -/
theorem tendstoFDD_of_FLRND2_crit {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ mu ell : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f)
    (hf_axis : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu) :
    TendstoFDD
      (fun lam x ω ↦ (lrndNorm v₁ v₂ mu (lrndGamma0 v₁ v₂) lam)⁻¹ *
        partialSum X.X lam (lrndGamma0 v₁ v₂) x ω)
      P (fun x ω ↦ ω x)
      (spectralGaussianLaw (lrndSpectralWeight_nonneg hF)
        (integrable_lrndSpectralWeight_sinc_bound hF)) := by
  let gamma := lrndGamma0 v₁ v₂
  have hgamma_pos : 0 < gamma := lrndGamma0_pos hF.v₁_pos hF.v₂_pos
  refine tendstoFDD_partialSum_of_cov_lindeberg_eq X hgamma_pos
    (eventually_lrndNorm_ne_zero v₁ v₂ mu gamma)
    (tendsto_scaledCov_flrnd2_crit X hF)
    (tendsto_linearWeightsSup_flrnd2 X hF hgamma_pos hf_axis)
    (fun x ↦ measurable_pi_apply x)
    (by rw [spectralGaussianLaw_def]; exact isGaussianProcess_eval_gaussianProcessLaw 0 _ _)
    (fun x ↦ by rw [spectralGaussianLaw_def]; exact integral_eval_gaussianProcessLaw 0 _ _ x)
    (fun x y ↦ by rw [spectralGaussianLaw_def]; exact covariance_eval_gaussianProcessLaw 0 _ _ x y)

/-- Subcritical FDD scaling limit in Theorem 3 (`\label{thmGaussLRND}`) for
$0 < \gamma < \gamma_0$. -/
theorem tendstoFDD_of_FLRND2_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ mu ell gamma : ℝ}
    {L : ℝ × ℝ → ℝ} (hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f) (hgamma_pos : 0 < gamma)
    (hgamma : gamma < lrndGamma0 v₁ v₂) (hv₂_ne : v₂ ≠ 1)
    (hf_axis : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu) :
    let hHm1_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrndHm1_ge_half hF.v₁_pos hF.v₂_pos)
    let hHm1_1 := (lrndHm1_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one).le
    let hHm2_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrndHm2_gt_half hF.v₂_pos).le
    let hHm2_1 := lrndHm2_le_one v₂
    TendstoFDD
      (fun lam x ω ↦ (lrndNorm v₁ v₂ mu gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
      (fun x ω ↦ Real.sqrt (lrndKappaMinusSq v₁ v₂ L) * ω x)
      (fractionalBrownianSheetLaw hHm1_0 hHm1_1 hHm2_0 hHm2_1) := by
  intro hHm1_0 hHm1_1 hHm2_0 hHm2_1
  let κ : ℝ := Real.sqrt (lrndKappaMinusSq v₁ v₂ L)
  have hκ_sq : κ ^ 2 = lrndKappaMinusSq v₁ v₂ L :=
    Real.sq_sqrt (lrndKappaMinusSq_pos hF hv₂_ne).le
  refine tendstoFDD_partialSum_of_cov_lindeberg_eq X hgamma_pos
    (eventually_lrndNorm_ne_zero v₁ v₂ mu gamma)
    (tendsto_scaledCov_flrnd2_lt X hF hgamma_pos hgamma hv₂_ne)
    (tendsto_linearWeightsSup_flrnd2 X hF hgamma_pos hf_axis)
    (V := fun x (ω : PosQuad → ℝ) ↦ κ * ω x)
    (fun x ↦ measurable_const.mul (measurable_pi_apply x))
    (isGaussianProcess_smul_fbs hHm1_0 hHm1_1 hHm2_0 hHm2_1 κ)
    (fun x ↦ by
      rw [integral_const_mul, fractionalBrownianSheetLaw_def, integral_eval_gaussianProcessLaw,
        Pi.zero_apply, mul_zero])
    (fun x y ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, fractionalBrownianSheetLaw_def,
        covariance_eval_gaussianProcessLaw, ← mul_assoc, ← sq, hκ_sq])

/-- Existence of scaling transition (`\label{deftrans}`) at $\gamma_0 = \upsilon_1 / \upsilon_2$
under `AssumptionFLRND2` and the errata-repaired hypotheses. -/
theorem exhibitsScalingTransition_of_FLRND2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ mu ell : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f) (hv₁_ne : v₁ ≠ 1) (hv₂_ne : v₂ ≠ 1)
    (hcrit : v₁ + mu * v₁ / v₂ ≠ 1)
    (hf_axis : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu) :
    ExhibitsScalingTransition P X.X := by
  let hHp1_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (lrndHp1_gt_half hF.v₁_pos hF.v₂_pos hF.mu_pos).le
  let hHp1_1 := lrndHp1_le_one v₁ v₂ mu
  let hHp2_0 := (lrndHp2_pos (v₁ := v₁) (v₂ := v₂) hF.mu_lt_one).le
  let hHp2_1 := (lrndHp2_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one hF.mu_pos).le
  let hHm1_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrndHm1_ge_half hF.v₁_pos hF.v₂_pos)
  let hHm1_1 := (lrndHm1_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one).le
  let hHm2_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrndHm2_gt_half hF.v₂_pos).le
  let hHm2_1 := lrndHm2_le_one v₂
  let Pp := fractionalBrownianSheetLaw hHp1_0 hHp1_1 hHp2_0 hHp2_1
  let Pm := fractionalBrownianSheetLaw hHm1_0 hHm1_1 hHm2_0 hHm2_1
  let P0 := spectralGaussianLaw (lrndSpectralWeight_nonneg hF)
    (integrable_lrndSpectralWeight_sinc_bound hF)
  let κp : ℝ := Real.sqrt (lrndKappaPlusSq v₁ v₂ mu ell L)
  let κm : ℝ := Real.sqrt (lrndKappaMinusSq v₁ v₂ L)
  have hκp_pos : 0 < κp := Real.sqrt_pos.mpr (lrndKappaPlusSq_pos hF hcrit)
  have hκm_pos : 0 < κm := Real.sqrt_pos.mpr (lrndKappaMinusSq_pos hF hv₂_ne)
  have hVp_nt : IsNontrivialRF (fun x (ω : PosQuad → ℝ) ↦ κp * ω x) Pp :=
    isNontrivialRF_smul_fbs hHp1_0 hHp1_1 hHp2_0 hHp2_1 hκp_pos
  have hVm_nt : IsNontrivialRF (fun x (ω : PosQuad → ℝ) ↦ κm * ω x) Pm :=
    isNontrivialRF_smul_fbs hHm1_0 hHm1_1 hHm2_0 hHm2_1 hκm_pos
  have hV0_nt : IsNontrivialRF (fun x (ω : PosQuad → ℝ) ↦ ω x) P0 :=
    isNontrivialRF_spectralGaussianLaw _ _ fun u hu ↦ by
      rw [lrndSpectralWeight_def]
      have hu2 : u.2 ≠ 0 := hu.2.1.ne'
      have hu_ne : u ≠ (0, 0) := fun h0 ↦ hu2 (congrArg Prod.snd h0)
      exact div_pos (hF.pos_L_off_axis u hu2)
        (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu_ne)
  refine ⟨fun gamma hgamma ↦ ?_, lrndGamma0 v₁ v₂, PosQuad → ℝ, PosQuad → ℝ, inferInstance,
    inferInstance, Pp, Pm, inferInstance, inferInstance,
    (fun x ω ↦ κp * ω x), (fun x ω ↦ κm * ω x),
    lrndGamma0_pos hF.v₁_pos hF.v₂_pos, hVp_nt, hVm_nt,
    fun gamma hgt ↦ ⟨lrndNorm v₁ v₂ mu gamma, tendstoFDD_of_FLRND2_gt X hF hgt hcrit hf_axis⟩,
    fun gamma hpos hlt ↦
      ⟨lrndNorm v₁ v₂ mu gamma, tendstoFDD_of_FLRND2_lt X hF hpos hlt hv₂_ne hf_axis⟩,
    fun a ha heq ↦ ?_⟩
  · rcases lt_trichotomy gamma (lrndGamma0 v₁ v₂) with hlt | rfl | hgt
    · exact ⟨lrndNorm v₁ v₂ mu gamma, PosQuad → ℝ, inferInstance, Pm, inferInstance,
        (fun x ω ↦ κm * ω x), hVm_nt, tendstoFDD_of_FLRND2_lt X hF hgamma hlt hv₂_ne hf_axis⟩
    · exact ⟨lrndNorm v₁ v₂ mu (lrndGamma0 v₁ v₂), PosQuad → ℝ, inferInstance, P0, inferInstance,
        (fun x ω ↦ ω x), hV0_nt, tendstoFDD_of_FLRND2_crit X hF hf_axis⟩
    · exact ⟨lrndNorm v₁ v₂ mu gamma, PosQuad → ℝ, inferInstance, Pp, inferInstance,
        (fun x ω ↦ κp * ω x), hVp_nt, tendstoFDD_of_FLRND2_gt X hF hgt hcrit hf_axis⟩
  · have hne := lrndH_pair_ne hF.v₁_pos hF.v₂_pos hv₁_ne hF.upsilon_gt_one hF.mu_pos
    have hnot := not_eqFDD_fbs_of_ne hHp1_0 hHp1_1 hHp2_0 hHp2_1 hHm1_0 hHm1_1 hHm2_0 hHm2_1
      (c₂ := a * κm) hκp_pos hne
    apply hnot
    simpa only [mul_assoc] using heq

/-- Theorem 3 (`\label{thmGaussLRND}`): under `AssumptionFLRND2` and the errata-repaired
conditions $\upsilon_1 \ne 1$, $\upsilon_2 \ne 1$, $\upsilon_1 + \mu \upsilon_1 / \upsilon_2 \ne 1$,
and off-origin axis decay $f(\mathbf{u}) \le M |u_2|^\mu$, normalized partial sums converge in
finite-dimensional distributions to $\kappa_+ B_{H_1^+, H_2^+}$ for $\gamma > \gamma_0$, to
$\kappa_- B_{H_1^-, H_2^-}$ for $0 < \gamma < \gamma_0$, and to $V_{0,1/\rho}$ at
$\gamma = \gamma_0 = \upsilon_1/\upsilon_2$, and $X$ exhibits scaling transition at $\gamma_0$. -/
theorem thmGaussLRND {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (X : LinearRandomField2D P) {v₁ v₂ mu ell : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f) (hv₁_ne : v₁ ≠ 1) (hv₂_ne : v₂ ≠ 1)
    (hcrit : v₁ + mu * v₁ / v₂ ≠ 1)
    (hf_axis : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu) :
    let hHp1_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (lrndHp1_gt_half hF.v₁_pos hF.v₂_pos hF.mu_pos).le
    let hHp1_1 := lrndHp1_le_one v₁ v₂ mu
    let hHp2_0 := (lrndHp2_pos hF.mu_lt_one).le
    let hHp2_1 := (lrndHp2_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one hF.mu_pos).le
    let hHm1_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrndHm1_ge_half hF.v₁_pos hF.v₂_pos)
    let hHm1_1 := (lrndHm1_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one).le
    let hHm2_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrndHm2_gt_half hF.v₂_pos).le
    let hHm2_1 := lrndHm2_le_one v₂
    (∀ gamma : ℝ, lrndGamma0 v₁ v₂ < gamma →
      IsNontrivialRF (fun x ω ↦ Real.sqrt (lrndKappaPlusSq v₁ v₂ mu ell L) * ω x)
        (fractionalBrownianSheetLaw hHp1_0 hHp1_1 hHp2_0 hHp2_1) ∧
      TendstoFDD
        (fun lam x ω ↦ (lrndNorm v₁ v₂ mu gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
        (fun x ω ↦ Real.sqrt (lrndKappaPlusSq v₁ v₂ mu ell L) * ω x)
        (fractionalBrownianSheetLaw hHp1_0 hHp1_1 hHp2_0 hHp2_1)) ∧
    (∀ gamma : ℝ, 0 < gamma → gamma < lrndGamma0 v₁ v₂ →
      IsNontrivialRF (fun x ω ↦ Real.sqrt (lrndKappaMinusSq v₁ v₂ L) * ω x)
        (fractionalBrownianSheetLaw hHm1_0 hHm1_1 hHm2_0 hHm2_1) ∧
      TendstoFDD
        (fun lam x ω ↦ (lrndNorm v₁ v₂ mu gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
        (fun x ω ↦ Real.sqrt (lrndKappaMinusSq v₁ v₂ L) * ω x)
        (fractionalBrownianSheetLaw hHm1_0 hHm1_1 hHm2_0 hHm2_1)) ∧
    (IsNontrivialRF (fun x ω ↦ ω x)
      (spectralGaussianLaw (lrndSpectralWeight_nonneg hF)
        (integrable_lrndSpectralWeight_sinc_bound hF)) ∧
      TendstoFDD
        (fun lam x ω ↦ (lrndNorm v₁ v₂ mu (lrndGamma0 v₁ v₂) lam)⁻¹ *
          partialSum X.X lam (lrndGamma0 v₁ v₂) x ω)
        P (fun x ω ↦ ω x)
        (spectralGaussianLaw (lrndSpectralWeight_nonneg hF)
          (integrable_lrndSpectralWeight_sinc_bound hF))) ∧
    ExhibitsScalingTransition P X.X := by
  intro hHp1_0 hHp1_1 hHp2_0 hHp2_1 hHm1_0 hHm1_1 hHm2_0 hHm2_1
  refine ⟨fun gamma hgt ↦ ⟨isNontrivialRF_smul_fbs hHp1_0 hHp1_1 hHp2_0 hHp2_1
      (Real.sqrt_pos.mpr (lrndKappaPlusSq_pos hF hcrit)),
      tendstoFDD_of_FLRND2_gt X hF hgt hcrit hf_axis⟩,
    fun gamma hpos hlt ↦ ⟨isNontrivialRF_smul_fbs hHm1_0 hHm1_1 hHm2_0 hHm2_1
      (Real.sqrt_pos.mpr (lrndKappaMinusSq_pos hF hv₂_ne)),
      tendstoFDD_of_FLRND2_lt X hF hpos hlt hv₂_ne hf_axis⟩,
    ⟨isNontrivialRF_spectralGaussianLaw _ _ fun u hu ↦ by
      rw [lrndSpectralWeight_def]
      have hu2 : u.2 ≠ 0 := hu.2.1.ne'
      have hu_ne : u ≠ (0, 0) := fun h0 ↦ hu2 (congrArg Prod.snd h0)
      exact div_pos (hF.pos_L_off_axis u hu2)
        (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu_ne),
    tendstoFDD_of_FLRND2_crit X hF hf_axis⟩,
    exhibitsScalingTransition_of_FLRND2 X hF hv₁_ne hv₂_ne hcrit hf_axis⟩

end LRNDScalingLimits

end Papers.arxiv_2301_02015
