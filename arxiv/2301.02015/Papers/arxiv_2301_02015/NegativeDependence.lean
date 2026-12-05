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

public import Papers.arxiv_2301_02015.NDPartII

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2301_02015.DirichletKernel
import Papers.arxiv_2301_02015.FDDUniqueness
import Papers.arxiv_2301_02015.OscillatoryIntegrals
import Papers.arxiv_2301_02015.RadialIntegrability
import Papers.arxiv_2301_02015.SpectralBounds

/-!
# Negative Dependence: Critical Spectral Weight, Lindeberg Condition, Theorem 2, and Remark 2

Formalizes the critical spectral weight $L(\mathbf{u}) \rho(\mathbf{u})$ for $V_{0,\rho}$
(`\eqref{V0neg}`), the Lindeberg criterion `\eqref{LindX}` under `AssumptionFND`, finite-dimensional
Gaussian scaling limits across all $(\upsilon_1, \upsilon_2) \in (0, \infty)^2$ and $\gamma > 0$,
scaling transition at $\gamma_0 = (\upsilon_1 \wedge 1)/(\upsilon_2 \wedge 1)$, Theorem 2
(`\label{thmGaussND}`), and Remark 2 (`\label{remND}`) in Donatas Surgailis, *Scaling transition
for singular linear random fields on $\mathbb{Z}^2$: spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `ndSpectralWeight`, `ndSpectralWeight_nonneg`, `integrable_ndSpectralWeight_sinc_bound`:
  spectral weight $L(\mathbf{u})\rho(\mathbf{u})$ for $V_{0,\rho}$ when
  $\upsilon_1, \upsilon_2 < 1$.
- `tendsto_linearWeightsSup_fnd`, `tendsto_linearWeightsSup_fnd_eff`: verification of
  `\eqref{LindX}` under `AssumptionFND`.
- `tendstoFDD_of_FND_gt`, `tendstoFDD_of_FND_lt`, `tendstoFDD_of_FND_eff_lt`,
  `tendstoFDD_of_FND_crit_lt`, `tendstoFDD_of_FND_crit_fst_eq_one`,
  `tendstoFDD_of_FND_crit_snd_eq_one`, `tendstoFDD_of_FND_crit_sum`: FDD scaling limits across
  all parameter regimes.
- `exhibitsScalingTransition_of_FND`, `thmGaussND`: Theorem 2 (`\label{thmGaussND}`) with the
  errata-repaired log-factor locus and `\eqref{V0neg}` critical classification.
- `remND`: Remark 2 (`\label{remND}`) on off-origin dependence in `\eqref{kappa4}` and
  `\eqref{kappa44}`, divergence for general bounded $f$, and spectral density continuity under
  $\ell^1$ covariance.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Theorem 2 (`\label{thmGaussND}`),
  Remark 2 (`\label{remND}`), `\eqref{VBneg}`, `\eqref{V0neg}`, `\eqref{H-}`, `\eqref{HgammaN}`.

## Formalization notes
- In `\eqref{VgammaD}` of Theorem 2 (TeX line 1075), the $(\log_+ \lambda)^{1/2}$ factor occurs
  when $(\gamma \ge \gamma_0 \land \upsilon_1 = 1) \lor (\gamma \le \gamma_0 \land \upsilon_2 = 1)$,
  not whenever $H_1^+ = 0$ ($\upsilon_1 \ge 1$) or $H_2^- = 0$ ($\upsilon_2 \ge 1$).
- In `\eqref{V0neg}` (TeX line 1059), when $H_1^+ \wedge H_2^- = 0$ and exactly one of
  $\upsilon_1 = 1$ or $\upsilon_2 = 1$ holds (while the other $\upsilon_i \ne 1$), the critical
  limit at $\gamma = \gamma_0$ collapses to the single logarithmic boundary sheet
  $\kappa_+ B_{0, 1/2}$ (when $\upsilon_1 = 1, \upsilon_2 \ne 1$) or
  $\gamma_0^{1/2} \kappa_- B_{1/2, 0}$ under `ndNorm` (resp. $\kappa_- B_{1/2, 0}$ under
  `ndEffNorm`) rather than the two-term independent sum.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

local instance instIsProbabilityMeasureFbsNd {H₁ H₂ : ℝ}
    (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1) (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) :
    IsProbabilityMeasure (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1) := by
  rw [fractionalBrownianSheetLaw_def]
  exact inferInstanceAs (IsProbabilityMeasure (gaussianProcessLaw 0 _ _))

local instance instIsProbabilityMeasureSpectralNd {g : ℝ × ℝ → ℝ}
    (hg_nonneg : ∀ u : ℝ × ℝ, 0 ≤ g u)
    (hg_int : Integrable (fun u : ℝ × ℝ ↦ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * g u) volume) :
    IsProbabilityMeasure (spectralGaussianLaw hg_nonneg hg_int) := by
  rw [spectralGaussianLaw_def]
  exact inferInstanceAs (IsProbabilityMeasure (gaussianProcessLaw 0 _ _))

section CriticalSpectralWeightAndLindeberg

/-- Critical spectral weight $L(\mathbf{u}) \rho(\mathbf{u})$ for $V_{0,\rho}$ (`\eqref{V0neg}`)
when $\upsilon_1 < 1$ and $\upsilon_2 < 1$. -/
noncomputable def ndSpectralWeight (v₁ v₂ : ℝ) (L : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ :=
  L u * anisoRadial v₁ v₂ u

/-- Definitional unfolding of `ndSpectralWeight`. -/
theorem ndSpectralWeight_def (v₁ v₂ : ℝ) (L : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    ndSpectralWeight v₁ v₂ L u = L u * anisoRadial v₁ v₂ u := by
  unfold ndSpectralWeight; rfl

/-- Nonnegativity of `ndSpectralWeight` under `AssumptionFND`. -/
theorem ndSpectralWeight_nonneg {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (u : ℝ × ℝ) :
    0 ≤ ndSpectralWeight v₁ v₂ L u := by
  rw [ndSpectralWeight_def]
  by_cases hu : u = (0, 0)
  · subst hu
    have hr : anisoRadial v₁ v₂ (0, 0) = 0 := by
      simp [anisoRadial_def, Real.zero_rpow hF.v₁_pos.ne', Real.zero_rpow hF.v₂_pos.ne']
    rw [hr, mul_zero]
  · exact mul_nonneg (hF.pos_L u hu).le (anisoRadial_nonneg v₁ v₂ u)

/-- Sinc-weighted integrability of `ndSpectralWeight` on $\mathbb{R}^2$ when
$\upsilon_1, \upsilon_2 \in (0, 1)$, proving existence of $V_{0,\rho}$ (`\eqref{V0neg}`). -/
theorem integrable_ndSpectralWeight_sinc_bound {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₁ : v₁ < 1) (hv₂ : v₂ < 1) :
    Integrable (fun u : ℝ × ℝ ↦
      (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * ndSpectralWeight v₁ v₂ L u) volume := by
  obtain ⟨_, M, _, _, hL_bd⟩ := hF.L_bounds
  have hrho := integrable_anisoRadial_mul_sinc_bound hF.v₁_pos hv₁ hF.v₂_pos hv₂
  have hL_meas : AEStronglyMeasurable L volume := by
    have hres : AEStronglyMeasurable L (volume.restrict {x : ℝ × ℝ | x ≠ (0, 0)}) :=
      hF.cont_L.aestronglyMeasurable isClosed_singleton.isOpen_compl.measurableSet
    have hae : ∀ᵐ x : ℝ × ℝ ∂volume, x ∈ {x : ℝ × ℝ | x ≠ (0, 0)} :=
      (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0 : ℝ))).mono
        fun x hx h0 ↦ hx (congrArg Prod.fst h0)
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at hres
  have hrho_meas : Measurable (anisoRadial v₁ v₂) :=
    ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hF.v₁_pos.le).add
      ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hF.v₂_pos.le)
      |>.measurable
  have hmeas : AEStronglyMeasurable (fun u : ℝ × ℝ ↦
      (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * ndSpectralWeight v₁ v₂ L u) volume := by
    simp_rw [ndSpectralWeight_def]
    exact (((measurable_const.add (measurable_fst.pow_const 2)).inv.mul
      (measurable_const.add (measurable_snd.pow_const 2)).inv).aestronglyMeasurable).mul
      (hL_meas.mul hrho_meas.aestronglyMeasurable)
  refine (hrho.const_mul M).mono' hmeas (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (ndSpectralWeight_nonneg hF u)),
    ndSpectralWeight_def]
  by_cases hu : u = (0, 0)
  · subst hu
    have hr : anisoRadial v₁ v₂ (0, 0) = 0 := by
      simp [anisoRadial_def, Real.zero_rpow hF.v₁_pos.ne', Real.zero_rpow hF.v₂_pos.ne']
    simp only [hr, mul_zero, le_refl]
  · have hLu : L u ≤ M := (hL_bd u hu).2
    have hr_nn : 0 ≤ anisoRadial v₁ v₂ u := anisoRadial_nonneg v₁ v₂ u
    calc (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (L u * anisoRadial v₁ v₂ u)
        ≤ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (M * anisoRadial v₁ v₂ u) := by gcongr
      _ = M * ((1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * anisoRadial v₁ v₂ u) := by ring

/-- Verification of the Lindeberg criterion `\eqref{LindX}` under `AssumptionFND` for `ndNorm`. -/
theorem tendsto_linearWeightsSup_fnd {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) {v₁ v₂ gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L X.f) (hgamma : 0 < gamma) (x : PosQuad) :
    Tendsto (fun lam ↦ (ndNorm v₁ v₂ gamma lam)⁻¹ * LinearWeightsSup X.a lam gamma x)
      atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := hF.bdd_f
  have hf_ae : ∀ᵐ v ∂volume.restrict piBox, X.f v ≤ M := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with v hv
    exact (le_abs_self _).trans (hM v (by simpa only [piBox_def] using hv))
  refine tendsto_linearWeightsSup_of_bdd_spectral X (H := ndH v₁ v₂ gamma) hgamma
    (ndH_pos hF.v₂_pos hgamma) hf_ae ?_ x
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact ndNorm_ge_rpow hlam

/-- Verification of the Lindeberg criterion `\eqref{LindX}` under `AssumptionFND` for
`ndEffNorm`. -/
theorem tendsto_linearWeightsSup_fnd_eff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) {v₁ v₂ gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L X.f) (hgamma : 0 < gamma) (x : PosQuad) :
    Tendsto (fun lam ↦ (ndEffNorm v₁ v₂ gamma lam)⁻¹ * LinearWeightsSup X.a lam gamma x)
      atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := hF.bdd_f
  have hf_ae : ∀ᵐ v ∂volume.restrict piBox, X.f v ≤ M := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with v hv
    exact (le_abs_self _).trans (hM v (by simpa only [piBox_def] using hv))
  exact tendsto_linearWeightsSup_of_bdd_spectral X (H := ndH v₁ v₂ gamma) hgamma
    (ndH_pos hF.v₂_pos hgamma) hf_ae (eventually_rpow_ndH_le_ndEffNorm hgamma) x

end CriticalSpectralWeightAndLindeberg

section NDScalingLimits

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

private lemma eventually_ndNorm_ne_zero (v₁ v₂ gamma : ℝ) :
    ∀ᶠ lam in atTop, ndNorm v₁ v₂ gamma lam ≠ 0 :=
  (eventually_gt_atTop (0 : ℝ)).mono fun _ hlam ↦ ndNorm_ne_zero hlam

private lemma eventually_ndEffNorm_ne_zero (v₁ v₂ gamma : ℝ) (hgamma : 0 < gamma) :
    ∀ᶠ lam in atTop, ndEffNorm v₁ v₂ gamma lam ≠ 0 :=
  (eventually_gt_atTop (0 : ℝ)).mono fun _ hlam ↦ ndEffNorm_ne_zero hgamma hlam

private lemma tendstoFDD_smul_fbs_of_cov_lindeberg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (X : LinearRandomField2D P)
    {gamma H₁ H₂ κSq : ℝ} (hgamma : 0 < gamma) (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1)
    (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) (hκ : 0 < κSq) {d : ℝ → ℝ}
    (hd : ∀ᶠ lam in atTop, d lam ≠ 0)
    (hcov : ∀ x y : PosQuad,
      Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ d l) lam gamma x y) atTop
        (𝓝 (κSq * fbsKernel2D H₁ H₂ x y)))
    (hLind : ∀ x : PosQuad,
      Tendsto (fun lam ↦ (d lam)⁻¹ * LinearWeightsSup X.a lam gamma x) atTop (𝓝 0)) :
    TendstoFDD (fun lam x ω ↦ (d lam)⁻¹ * partialSum X.X lam gamma x ω) P
      (fun x ω ↦ Real.sqrt κSq * ω x)
      (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1) := by
  let κ : ℝ := Real.sqrt κSq
  have hκ_sq : κ ^ 2 = κSq := Real.sq_sqrt hκ.le
  refine tendstoFDD_partialSum_of_cov_lindeberg_eq X hgamma hd hcov hLind
    (V := fun x (ω : PosQuad → ℝ) ↦ κ * ω x)
    (fun x ↦ measurable_const.mul (measurable_pi_apply x))
    (isGaussianProcess_smul_fbs hH₁0 hH₁1 hH₂0 hH₂1 κ)
    (fun x ↦ by
      rw [integral_const_mul, fractionalBrownianSheetLaw_def, integral_eval_gaussianProcessLaw,
        Pi.zero_apply, mul_zero])
    (fun x y ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, fractionalBrownianSheetLaw_def,
        covariance_eval_gaussianProcessLaw, ← mul_assoc, ← sq, hκ_sq])

/-- Supercritical FDD scaling limit in Theorem 2 (`\label{thmGaussND}`) for
$\gamma > \gamma_0 = (\upsilon_1 \wedge 1) / (\upsilon_2 \wedge 1)$. -/
theorem tendstoFDD_of_FND_gt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L X.f) (hgamma : ndGamma0 v₁ v₂ < gamma) :
    let hHp1_0 := ndHp1_nonneg v₁
    let hHp1_1 := le_trans (ndHp1_lt_half hF.v₁_pos).le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    let hH2_0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hH2_1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    TendstoFDD
      (fun lam x ω ↦ (ndNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
      (fun x ω ↦ Real.sqrt (ndKappaPlusSq v₁ L X.f) * ω x)
      (fractionalBrownianSheetLaw hHp1_0 hHp1_1 hH2_0 hH2_1) := by
  intro hHp1_0 hHp1_1 hH2_0 hH2_1
  have hgamma_pos : 0 < gamma := (ndGamma0_pos hF.v₁_pos hF.v₂_pos).trans hgamma
  have hκ_pos : 0 < ndKappaPlusSq v₁ L X.f :=
    ndKappaPlusSq_pos hF fun v _ ↦ X.nonneg_f (v, 0)
  have hcov : ∀ x y : PosQuad,
      Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ ndNorm v₁ v₂ gamma l) lam gamma x y)
        atTop (𝓝 (ndKappaPlusSq v₁ L X.f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y)) := fun x y ↦ by
    simpa only [hgamma.ne', hgamma, ↓reduceIte, scaledCov_def] using
      tendsto_scaledCov_nd hF hgamma_pos x y
  exact tendstoFDD_smul_fbs_of_cov_lindeberg X hgamma_pos hHp1_0 hHp1_1 hH2_0 hH2_1 hκ_pos
    (eventually_ndNorm_ne_zero v₁ v₂ gamma) hcov (tendsto_linearWeightsSup_fnd X hF hgamma_pos)

/-- Subcritical FDD scaling limit in Theorem 2 (`\label{thmGaussND}`) under `ndNorm` for
$0 < \gamma < \gamma_0$. Note the sharp factor $\gamma$ when $\upsilon_2 = 1$. -/
theorem tendstoFDD_of_FND_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L X.f) (hgamma_pos : 0 < gamma)
    (hgamma : gamma < ndGamma0 v₁ v₂) :
    let hH1_0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hH1_1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let hHm2_0 := ndHm2_nonneg v₂
    let hHm2_1 := le_trans (ndHm2_lt_half hF.v₂_pos).le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    TendstoFDD
      (fun lam x ω ↦ (ndNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
      (fun x ω ↦ Real.sqrt ((if v₂ = 1 then gamma else 1) * ndKappaMinusSq v₂ L X.f) * ω x)
      (fractionalBrownianSheetLaw hH1_0 hH1_1 hHm2_0 hHm2_1) := by
  intro hH1_0 hH1_1 hHm2_0 hHm2_1
  have hfac_pos : 0 < (if v₂ = 1 then gamma else 1) := by
    by_cases hv₂ : v₂ = 1
    · simp only [hv₂, ↓reduceIte]; exact hgamma_pos
    · simp only [hv₂, ↓reduceIte]; exact zero_lt_one
  have hκ_pos : 0 < (if v₂ = 1 then gamma else 1) * ndKappaMinusSq v₂ L X.f :=
    mul_pos hfac_pos (ndKappaMinusSq_pos hF fun v _ ↦ X.nonneg_f (0, v))
  have hcov : ∀ x y : PosQuad,
      Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ ndNorm v₁ v₂ gamma l) lam gamma x y)
        atTop (𝓝 ((if v₂ = 1 then gamma else 1) * ndKappaMinusSq v₂ L X.f *
          fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := fun x y ↦ by
    simpa only [hgamma.ne, hgamma.not_gt, ↓reduceIte, scaledCov_def] using
      tendsto_scaledCov_nd hF hgamma_pos x y
  exact tendstoFDD_smul_fbs_of_cov_lindeberg X hgamma_pos hH1_0 hH1_1 hHm2_0 hHm2_1 hκ_pos
    (eventually_ndNorm_ne_zero v₁ v₂ gamma) hcov (tendsto_linearWeightsSup_fnd X hF hgamma_pos)

/-- Subcritical FDD scaling limit in Theorem 2 (`\label{thmGaussND}`) under `ndEffNorm` for
$0 < \gamma < \gamma_0$, yielding the $\gamma$-independent limit $\kappa_- B_{1/2, H_2^-}$. -/
theorem tendstoFDD_of_FND_eff_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L X.f) (hgamma_pos : 0 < gamma)
    (hgamma : gamma < ndGamma0 v₁ v₂) :
    let hH1_0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hH1_1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let hHm2_0 := ndHm2_nonneg v₂
    let hHm2_1 := le_trans (ndHm2_lt_half hF.v₂_pos).le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    TendstoFDD
      (fun lam x ω ↦ (ndEffNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
      (fun x ω ↦ Real.sqrt (ndKappaMinusSq v₂ L X.f) * ω x)
      (fractionalBrownianSheetLaw hH1_0 hH1_1 hHm2_0 hHm2_1) := by
  intro hH1_0 hH1_1 hHm2_0 hHm2_1
  have hκ_pos : 0 < ndKappaMinusSq v₂ L X.f :=
    ndKappaMinusSq_pos hF fun v _ ↦ X.nonneg_f (0, v)
  have hcov : ∀ x y : PosQuad,
      Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ ndEffNorm v₁ v₂ gamma l) lam gamma x y)
        atTop (𝓝 (ndKappaMinusSq v₂ L X.f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := fun x y ↦ by
    simpa only [hgamma.ne, hgamma.not_gt, ↓reduceIte, scaledCov_def] using
      tendsto_scaledCov_nd_eff hF hgamma_pos x y
  exact tendstoFDD_smul_fbs_of_cov_lindeberg X hgamma_pos hH1_0 hH1_1 hHm2_0 hHm2_1 hκ_pos
    (eventually_ndEffNorm_ne_zero v₁ v₂ gamma hgamma_pos) hcov
    (tendsto_linearWeightsSup_fnd_eff X hF hgamma_pos)

/-- Critical FDD scaling limit in Theorem 2 (`\label{thmGaussND}`) when $\upsilon_1 < 1$ and
$\upsilon_2 < 1$ ($H_1^+ \wedge H_2^- > 0$): convergence to $V_{0,\rho}$ (`\eqref{V0neg}`). -/
theorem tendstoFDD_of_FND_crit_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L X.f) (hv₁ : v₁ < 1) (hv₂ : v₂ < 1) :
    TendstoFDD
      (fun lam x ω ↦ (ndNorm v₁ v₂ (ndGamma0 v₁ v₂) lam)⁻¹ *
        partialSum X.X lam (ndGamma0 v₁ v₂) x ω)
      P (fun x ω ↦ ω x)
      (spectralGaussianLaw (ndSpectralWeight_nonneg hF)
        (integrable_ndSpectralWeight_sinc_bound hF hv₁ hv₂)) := by
  let gamma := ndGamma0 v₁ v₂
  have hgamma_pos : 0 < gamma := ndGamma0_pos hF.v₁_pos hF.v₂_pos
  have hcov : ∀ x y : PosQuad,
      Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ ndNorm v₁ v₂ gamma l) lam gamma x y)
        atTop (𝓝 (spectralKernel2D (ndSpectralWeight v₁ v₂ L) x y)) := fun x y ↦ by
    have h := tendsto_scaledCov_nd hF hgamma_pos x y
    simpa only [gamma, hv₁, hv₂, and_self, ↓reduceIte, scaledCov_def,
      show (fun u ↦ L u * anisoRadial v₁ v₂ u) = ndSpectralWeight v₁ v₂ L from
        funext fun u ↦ (ndSpectralWeight_def v₁ v₂ L u).symm] using h
  refine tendstoFDD_partialSum_of_cov_lindeberg_eq X hgamma_pos
    (eventually_ndNorm_ne_zero v₁ v₂ gamma) hcov
    (tendsto_linearWeightsSup_fnd X hF hgamma_pos)
    (fun x ↦ measurable_pi_apply x)
    (by rw [spectralGaussianLaw_def]; exact isGaussianProcess_eval_gaussianProcessLaw 0 _ _)
    (fun x ↦ by rw [spectralGaussianLaw_def]; exact integral_eval_gaussianProcessLaw 0 _ _ x)
    (fun x y ↦ by rw [spectralGaussianLaw_def]; exact covariance_eval_gaussianProcessLaw 0 _ _ x y)

/-- Critical FDD scaling limit in Theorem 2 (`\label{thmGaussND}`) when $\upsilon_1 = 1$ and
$\upsilon_2 \ne 1$: collapse of `\eqref{V0neg}` to $\kappa_+ B_{0, 1/2}$. -/
theorem tendstoFDD_of_FND_crit_fst_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₂ : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFND 1 v₂ L X.f) (hv₂ : v₂ ≠ 1) :
    let hHp1_0 := ndHp1_nonneg 1
    let hHp1_1 := le_trans (ndHp1_lt_half hF.v₁_pos).le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    let hH2_0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hH2_1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    TendstoFDD
      (fun lam x ω ↦ (ndNorm 1 v₂ (ndGamma0 1 v₂) lam)⁻¹ *
        partialSum X.X lam (ndGamma0 1 v₂) x ω)
      P (fun x ω ↦ Real.sqrt (ndKappaPlusSq 1 L X.f) * ω x)
      (fractionalBrownianSheetLaw hHp1_0 hHp1_1 hH2_0 hH2_1) := by
  intro hHp1_0 hHp1_1 hH2_0 hH2_1
  let gamma := ndGamma0 1 v₂
  have hgamma_pos : 0 < gamma := ndGamma0_pos hF.v₁_pos hF.v₂_pos
  have hκ_pos : 0 < ndKappaPlusSq 1 L X.f :=
    ndKappaPlusSq_pos hF fun v _ ↦ X.nonneg_f (v, 0)
  have hcov : ∀ x y : PosQuad,
      Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ ndNorm 1 v₂ gamma l) lam gamma x y)
        atTop (𝓝 (ndKappaPlusSq 1 L X.f * fbsKernel2D (ndHp1 1) (1 / 2) x y)) := fun x y ↦ by
    have h := tendsto_scaledCov_nd hF hgamma_pos x y
    simpa only [gamma, lt_self_iff_false, false_and, true_and, ne_eq, hv₂,
      not_false_eq_true, ↓reduceIte, scaledCov_def] using h
  exact tendstoFDD_smul_fbs_of_cov_lindeberg X hgamma_pos hHp1_0 hHp1_1 hH2_0 hH2_1 hκ_pos
    (eventually_ndNorm_ne_zero 1 v₂ gamma) hcov (tendsto_linearWeightsSup_fnd X hF hgamma_pos)

/-- Critical FDD scaling limit in Theorem 2 (`\label{thmGaussND}`) when $\upsilon_2 = 1$ and
$\upsilon_1 \ne 1$: collapse of `\eqref{V0neg}` to $\gamma_0^{1/2} \kappa_- B_{1/2, 0}$ under
`ndNorm`. -/
theorem tendstoFDD_of_FND_crit_snd_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ 1 L X.f) (hv₁ : v₁ ≠ 1) :
    let hH1_0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hH1_1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let hHm2_0 := ndHm2_nonneg 1
    let hHm2_1 := le_trans (ndHm2_lt_half hF.v₂_pos).le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    TendstoFDD
      (fun lam x ω ↦ (ndNorm v₁ 1 (ndGamma0 v₁ 1) lam)⁻¹ *
        partialSum X.X lam (ndGamma0 v₁ 1) x ω)
      P (fun x ω ↦ Real.sqrt (ndGamma0 v₁ 1 * ndKappaMinusSq 1 L X.f) * ω x)
      (fractionalBrownianSheetLaw hH1_0 hH1_1 hHm2_0 hHm2_1) := by
  intro hH1_0 hH1_1 hHm2_0 hHm2_1
  let gamma := ndGamma0 v₁ 1
  have hgamma_pos : 0 < gamma := ndGamma0_pos hF.v₁_pos hF.v₂_pos
  have hκ_pos : 0 < gamma * ndKappaMinusSq 1 L X.f :=
    mul_pos hgamma_pos (ndKappaMinusSq_pos hF fun v _ ↦ X.nonneg_f (0, v))
  have hcov : ∀ x y : PosQuad,
      Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ ndNorm v₁ 1 gamma l) lam gamma x y)
        atTop (𝓝 (gamma * ndKappaMinusSq 1 L X.f *
          fbsKernel2D (1 / 2) (ndHm2 1) x y)) := fun x y ↦ by
    have h := tendsto_scaledCov_nd hF hgamma_pos x y
    simpa only [gamma, lt_self_iff_false, and_false, ne_eq, not_true_eq_false, true_and, hv₁,
      not_false_eq_true, ↓reduceIte, scaledCov_def] using h
  exact tendstoFDD_smul_fbs_of_cov_lindeberg X hgamma_pos hH1_0 hH1_1 hHm2_0 hHm2_1 hκ_pos
    (eventually_ndNorm_ne_zero v₁ 1 gamma) hcov (tendsto_linearWeightsSup_fnd X hF hgamma_pos)

/-- Critical FDD scaling limit in Theorem 2 (`\label{thmGaussND}`) for all remaining cases with
$H_1^+ \wedge H_2^- = 0$ (both $\upsilon_1, \upsilon_2 \ne 1$ with $\upsilon_1 \vee \upsilon_2 > 1$,
or $\upsilon_1 = \upsilon_2 = 1$): convergence to the independent sum
$\kappa_+ B_{H_1^+, 1/2} + \kappa_- B_{1/2, H_2^-}$ on the product probability space. -/
theorem tendstoFDD_of_FND_crit_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L X.f) (h_not_lt : ¬ (v₁ < 1 ∧ v₂ < 1))
    (h_not_1 : ¬ (v₁ = 1 ∧ v₂ ≠ 1)) (h_not_2 : ¬ (v₂ = 1 ∧ v₁ ≠ 1)) :
    let Pp := fractionalBrownianSheetLaw (ndHp1_nonneg v₁)
      (le_trans (ndHp1_lt_half hF.v₁_pos).le (by norm_num : (1 / 2 : ℝ) ≤ 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    let Pm := fractionalBrownianSheetLaw (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (ndHm2_nonneg v₂)
      (le_trans (ndHm2_lt_half hF.v₂_pos).le (by norm_num : (1 / 2 : ℝ) ≤ 1))
    TendstoFDD
      (fun lam x ω ↦ (ndNorm v₁ v₂ (ndGamma0 v₁ v₂) lam)⁻¹ *
        partialSum X.X lam (ndGamma0 v₁ v₂) x ω)
      P
      (fun x ω ↦ Real.sqrt (ndKappaPlusSq v₁ L X.f) * ω.1 x +
        Real.sqrt (ndKappaMinusSq v₂ L X.f) * ω.2 x)
      (Pp.prod Pm) := by
  intro Pp Pm
  let gamma := ndGamma0 v₁ v₂
  have hgamma_pos : 0 < gamma := ndGamma0_pos hF.v₁_pos hF.v₂_pos
  have hκp_pos : 0 < ndKappaPlusSq v₁ L X.f :=
    ndKappaPlusSq_pos hF fun v _ ↦ X.nonneg_f (v, 0)
  have hκm_pos : 0 < ndKappaMinusSq v₂ L X.f :=
    ndKappaMinusSq_pos hF fun v _ ↦ X.nonneg_f (0, v)
  let κp : ℝ := Real.sqrt (ndKappaPlusSq v₁ L X.f)
  let κm : ℝ := Real.sqrt (ndKappaMinusSq v₂ L X.f)
  have hκp_sq : κp ^ 2 = ndKappaPlusSq v₁ L X.f := Real.sq_sqrt hκp_pos.le
  have hκm_sq : κm ^ 2 = ndKappaMinusSq v₂ L X.f := Real.sq_sqrt hκm_pos.le
  have hGPp : IsGaussianProcess (fun x (ω : PosQuad → ℝ) ↦ ω x) Pp :=
    isGaussianProcess_eval_gaussianProcessLaw 0 _ _
  have hGPm : IsGaussianProcess (fun x (ω : PosQuad → ℝ) ↦ ω x) Pm :=
    isGaussianProcess_eval_gaussianProcessLaw 0 _ _
  have hmean_p : ∀ x, ∫ ω : PosQuad → ℝ, ω x ∂Pp = 0 := integral_eval_gaussianProcessLaw 0 _ _
  have hmean_m : ∀ x, ∫ ω : PosQuad → ℝ, ω x ∂Pm = 0 := integral_eval_gaussianProcessLaw 0 _ _
  have hcov : ∀ x y : PosQuad,
      Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ ndNorm v₁ v₂ gamma l) lam gamma x y)
        atTop (𝓝 (ndKappaPlusSq v₁ L X.f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y +
          ndKappaMinusSq v₂ L X.f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := fun x y ↦ by
    have h := tendsto_scaledCov_nd hF hgamma_pos x y
    simpa only [gamma, h_not_lt, h_not_1, h_not_2, ↓reduceIte, scaledCov_def] using h
  refine tendstoFDD_partialSum_of_cov_lindeberg_eq X hgamma_pos
    (eventually_ndNorm_ne_zero v₁ v₂ gamma) hcov
    (tendsto_linearWeightsSup_fnd X hF hgamma_pos)
    (V := fun x (ω : (PosQuad → ℝ) × (PosQuad → ℝ)) ↦ κp * ω.1 x + κm * ω.2 x)
    (fun x ↦ (measurable_const.mul ((measurable_pi_apply x).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply x).comp measurable_snd)))
    (isGaussianProcess_prod_linearComb (fun x ↦ measurable_pi_apply x)
      (fun x ↦ measurable_pi_apply x) hGPp hGPm κp κm)
    (integral_prod_linearComb (fun x ↦ (hGPp.hasGaussianLaw_eval x).integrable)
      (fun x ↦ (hGPm.hasGaussianLaw_eval x).integrable) hmean_p hmean_m κp κm)
    (fun x y ↦ by
      rw [covariance_prod_linearComb (fun x ↦ (hGPp.hasGaussianLaw_eval x).memLp_two)
        (fun x ↦ (hGPm.hasGaussianLaw_eval x).memLp_two) hmean_p hmean_m κp κm x y]
      dsimp only [Pp, Pm]
      rw [fractionalBrownianSheetLaw_def, fractionalBrownianSheetLaw_def,
        covariance_eval_gaussianProcessLaw, covariance_eval_gaussianProcessLaw,
        hκp_sq, hκm_sq])

private lemma var_eval_fbs_pos {H₁ H₂ : ℝ}
    (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1) (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) (x : PosQuad) :
    0 < Var[fun ω : PosQuad → ℝ ↦ ω x; fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1] := by
  let P_fbs := fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1
  have hcov : cov[fun ω : PosQuad → ℝ ↦ ω x, fun ω ↦ ω x; P_fbs] =
      x.1.1 ^ (2 * H₁) * x.1.2 ^ (2 * H₂) := by
    rw [show P_fbs = fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1 from rfl,
      fractionalBrownianSheetLaw_def, covariance_eval_gaussianProcessLaw,
      fbsKernel2D_self hH₁0 hH₂0 x]
  rw [← covariance_self (measurable_pi_apply x).aemeasurable, hcov]
  exact mul_pos (Real.rpow_pos_of_pos x.2.1 _) (Real.rpow_pos_of_pos x.2.2 _)

/-- Existence of scaling transition (`\label{deftrans}`) at
$\gamma_0 = (\upsilon_1 \wedge 1) / (\upsilon_2 \wedge 1)$ under `AssumptionFND`. -/
theorem exhibitsScalingTransition_of_FND {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L X.f) :
    ExhibitsScalingTransition P X.X := by
  have hHp1_0 := ndHp1_nonneg v₁
  have hHp1_1 : ndHp1 v₁ ≤ 1 := le_trans (ndHp1_lt_half hF.v₁_pos).le (by norm_num)
  have hH2_0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hH2_1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hHm2_0 := ndHm2_nonneg v₂
  have hHm2_1 : ndHm2 v₂ ≤ 1 := le_trans (ndHm2_lt_half hF.v₂_pos).le (by norm_num)
  let Pp := fractionalBrownianSheetLaw hHp1_0 hHp1_1 hH2_0 hH2_1
  let Pm := fractionalBrownianSheetLaw hH2_0 hH2_1 hHm2_0 hHm2_1
  let κp : ℝ := Real.sqrt (ndKappaPlusSq v₁ L X.f)
  let κm : ℝ := Real.sqrt (ndKappaMinusSq v₂ L X.f)
  have hκp_pos : 0 < κp := Real.sqrt_pos.mpr (ndKappaPlusSq_pos hF fun v _ ↦ X.nonneg_f (v, 0))
  have hκm_pos : 0 < κm := Real.sqrt_pos.mpr (ndKappaMinusSq_pos hF fun v _ ↦ X.nonneg_f (0, v))
  have hVp_nt : IsNontrivialRF (fun x (ω : PosQuad → ℝ) ↦ κp * ω x) Pp :=
    isNontrivialRF_smul_fbs hHp1_0 hHp1_1 hH2_0 hH2_1 hκp_pos
  have hVm_nt : IsNontrivialRF (fun x (ω : PosQuad → ℝ) ↦ κm * ω x) Pm :=
    isNontrivialRF_smul_fbs hH2_0 hH2_1 hHm2_0 hHm2_1 hκm_pos
  refine ⟨fun gamma hgamma ↦ ?_, ndGamma0 v₁ v₂, PosQuad → ℝ, PosQuad → ℝ, inferInstance,
    inferInstance, Pp, Pm, inferInstance, inferInstance,
    (fun x ω ↦ κp * ω x), (fun x ω ↦ κm * ω x),
    ndGamma0_pos hF.v₁_pos hF.v₂_pos, hVp_nt, hVm_nt,
    fun gamma hgt ↦ ⟨ndNorm v₁ v₂ gamma, tendstoFDD_of_FND_gt X hF hgt⟩,
    fun gamma hpos hlt ↦ ⟨ndEffNorm v₁ v₂ gamma, tendstoFDD_of_FND_eff_lt X hF hpos hlt⟩,
    fun a ha heq ↦ ?_⟩
  · rcases lt_trichotomy gamma (ndGamma0 v₁ v₂) with hlt | rfl | hgt
    · exact ⟨ndEffNorm v₁ v₂ gamma, PosQuad → ℝ, inferInstance, Pm, inferInstance,
        (fun x ω ↦ κm * ω x), hVm_nt, tendstoFDD_of_FND_eff_lt X hF hgamma hlt⟩
    · by_cases h12 : v₁ < 1 ∧ v₂ < 1
      · let P0 := spectralGaussianLaw (ndSpectralWeight_nonneg hF)
          (integrable_ndSpectralWeight_sinc_bound hF h12.1 h12.2)
        have hV0_nt : IsNontrivialRF (fun x (ω : PosQuad → ℝ) ↦ ω x) P0 :=
          isNontrivialRF_spectralGaussianLaw _ _ fun u hu ↦ by
            rw [ndSpectralWeight_def]
            have hu_ne : u ≠ (0, 0) := fun h0 ↦ hu.1.1.ne' (congrArg Prod.fst h0)
            exact mul_pos (hF.pos_L u hu_ne)
              (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu_ne)
        exact ⟨ndNorm v₁ v₂ (ndGamma0 v₁ v₂), PosQuad → ℝ, inferInstance, P0, inferInstance,
          (fun x ω ↦ ω x), hV0_nt, tendstoFDD_of_FND_crit_lt X hF h12.1 h12.2⟩
      · by_cases h1 : v₁ = 1 ∧ v₂ ≠ 1
        · rcases h1 with ⟨rfl, hv₂⟩
          exact ⟨ndNorm 1 v₂ (ndGamma0 1 v₂), PosQuad → ℝ, inferInstance, Pp, inferInstance,
            (fun x ω ↦ κp * ω x), hVp_nt, tendstoFDD_of_FND_crit_fst_eq_one X hF hv₂⟩
        · by_cases h2 : v₂ = 1 ∧ v₁ ≠ 1
          · rcases h2 with ⟨rfl, hv₁⟩
            let κ0 : ℝ := Real.sqrt (ndGamma0 v₁ 1 * ndKappaMinusSq 1 L X.f)
            have hκ0_pos : 0 < κ0 := Real.sqrt_pos.mpr
              (mul_pos (ndGamma0_pos hF.v₁_pos hF.v₂_pos)
                (ndKappaMinusSq_pos hF fun v _ ↦ X.nonneg_f (0, v)))
            exact ⟨ndNorm v₁ 1 (ndGamma0 v₁ 1), PosQuad → ℝ, inferInstance, Pm, inferInstance,
              (fun x ω ↦ κ0 * ω x),
              isNontrivialRF_smul_fbs hH2_0 hH2_1 hHm2_0 hHm2_1 hκ0_pos,
              tendstoFDD_of_FND_crit_snd_eq_one X hF hv₁⟩
          · have hVsum_nt : IsNontrivialRF
                (fun x (ω : (PosQuad → ℝ) × (PosQuad → ℝ)) ↦ κp * ω.1 x + κm * ω.2 x)
                (Pp.prod Pm) :=
              isNontrivialRF_prod_linearComb (fun x ↦ measurable_pi_apply x)
                (fun x ↦ measurable_pi_apply x)
                (isGaussianProcess_eval_gaussianProcessLaw 0 _ _)
                (isGaussianProcess_eval_gaussianProcessLaw 0 _ _)
                (integral_eval_gaussianProcessLaw 0 _ _)
                (integral_eval_gaussianProcessLaw 0 _ _)
                (Or.inl hκp_pos)
                (fun x ↦ ⟨var_eval_fbs_pos hHp1_0 hHp1_1 hH2_0 hH2_1 x,
                  var_eval_fbs_pos hH2_0 hH2_1 hHm2_0 hHm2_1 x⟩)
            exact ⟨ndNorm v₁ v₂ (ndGamma0 v₁ v₂), (PosQuad → ℝ) × (PosQuad → ℝ),
              inferInstance, Pp.prod Pm, inferInstance,
              (fun x ω ↦ κp * ω.1 x + κm * ω.2 x), hVsum_nt,
              tendstoFDD_of_FND_crit_sum X hF h12 h1 h2⟩
    · exact ⟨ndNorm v₁ v₂ gamma, PosQuad → ℝ, inferInstance, Pp, inferInstance,
        (fun x ω ↦ κp * ω x), hVp_nt, tendstoFDD_of_FND_gt X hF hgt⟩
  · have hne := ndHp1_pair_ne_ndHm2_pair (v₂ := v₂) hF.v₁_pos
    have hnot := not_eqFDD_fbs_of_ne hHp1_0 hHp1_1 hH2_0 hH2_1 hH2_0 hH2_1 hHm2_0 hHm2_1
      (c₂ := a * κm) hκp_pos hne
    apply hnot
    simpa only [mul_assoc] using heq

/-- Theorem 2 (`\label{thmGaussND}`): under `AssumptionFND`, normalized partial sums converge in
finite-dimensional distributions to $\kappa_+ B_{H_1^+, 1/2}$ for $\gamma > \gamma_0$, to
$(\gamma \text{ if } \upsilon_2 = 1 \text{ else } 1)^{1/2} \kappa_- B_{1/2, H_2^-}$ under
`ndNorm` (and $\kappa_- B_{1/2, H_2^-}$ under `ndEffNorm`) for $0 < \gamma < \gamma_0$, and to
the four-way repaired `\eqref{V0neg}` limit at $\gamma = \gamma_0$, and $X$ exhibits scaling
transition at $\gamma_0 = (\upsilon_1 \wedge 1) / (\upsilon_2 \wedge 1)$. -/
theorem thmGaussND {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (X : LinearRandomField2D P) {v₁ v₂ : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L X.f) :
    let hHp1_0 := ndHp1_nonneg v₁
    let hHp1_1 := le_trans (ndHp1_lt_half hF.v₁_pos).le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    let hH2_0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hH2_1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let hHm2_0 := ndHm2_nonneg v₂
    let hHm2_1 := le_trans (ndHm2_lt_half hF.v₂_pos).le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    let Pp := fractionalBrownianSheetLaw hHp1_0 hHp1_1 hH2_0 hH2_1
    let Pm := fractionalBrownianSheetLaw hH2_0 hH2_1 hHm2_0 hHm2_1
    (∀ gamma : ℝ, ndGamma0 v₁ v₂ < gamma →
      IsNontrivialRF (fun x ω ↦ Real.sqrt (ndKappaPlusSq v₁ L X.f) * ω x) Pp ∧
      TendstoFDD
        (fun lam x ω ↦ (ndNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
        (fun x ω ↦ Real.sqrt (ndKappaPlusSq v₁ L X.f) * ω x) Pp) ∧
    (∀ gamma : ℝ, 0 < gamma → gamma < ndGamma0 v₁ v₂ →
      IsNontrivialRF
        (fun x ω ↦ Real.sqrt ((if v₂ = 1 then gamma else 1) * ndKappaMinusSq v₂ L X.f) * ω x)
        Pm ∧
      TendstoFDD
        (fun lam x ω ↦ (ndNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
        (fun x ω ↦ Real.sqrt ((if v₂ = 1 then gamma else 1) * ndKappaMinusSq v₂ L X.f) * ω x)
        Pm ∧
      IsNontrivialRF (fun x ω ↦ Real.sqrt (ndKappaMinusSq v₂ L X.f) * ω x) Pm ∧
      TendstoFDD
        (fun lam x ω ↦ (ndEffNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
        (fun x ω ↦ Real.sqrt (ndKappaMinusSq v₂ L X.f) * ω x) Pm) ∧
    (∀ (hv₁ : v₁ < 1) (hv₂ : v₂ < 1),
      let P0 := spectralGaussianLaw (ndSpectralWeight_nonneg hF)
        (integrable_ndSpectralWeight_sinc_bound hF hv₁ hv₂)
      IsNontrivialRF (fun x ω ↦ ω x) P0 ∧
      TendstoFDD
        (fun lam x ω ↦ (ndNorm v₁ v₂ (ndGamma0 v₁ v₂) lam)⁻¹ *
          partialSum X.X lam (ndGamma0 v₁ v₂) x ω) P (fun x ω ↦ ω x) P0) ∧
    (v₁ = 1 → v₂ ≠ 1 →
      IsNontrivialRF (fun x ω ↦ Real.sqrt (ndKappaPlusSq v₁ L X.f) * ω x) Pp ∧
      TendstoFDD
        (fun lam x ω ↦ (ndNorm v₁ v₂ (ndGamma0 v₁ v₂) lam)⁻¹ *
          partialSum X.X lam (ndGamma0 v₁ v₂) x ω) P
        (fun x ω ↦ Real.sqrt (ndKappaPlusSq v₁ L X.f) * ω x) Pp) ∧
    (v₂ = 1 → v₁ ≠ 1 →
      IsNontrivialRF
        (fun x ω ↦ Real.sqrt (ndGamma0 v₁ v₂ * ndKappaMinusSq v₂ L X.f) * ω x) Pm ∧
      TendstoFDD
        (fun lam x ω ↦ (ndNorm v₁ v₂ (ndGamma0 v₁ v₂) lam)⁻¹ *
          partialSum X.X lam (ndGamma0 v₁ v₂) x ω) P
        (fun x ω ↦ Real.sqrt (ndGamma0 v₁ v₂ * ndKappaMinusSq v₂ L X.f) * ω x) Pm) ∧
    (¬ (v₁ < 1 ∧ v₂ < 1) → ¬ (v₁ = 1 ∧ v₂ ≠ 1) → ¬ (v₂ = 1 ∧ v₁ ≠ 1) →
      IsNontrivialRF
        (fun x (ω : (PosQuad → ℝ) × (PosQuad → ℝ)) ↦
          Real.sqrt (ndKappaPlusSq v₁ L X.f) * ω.1 x +
            Real.sqrt (ndKappaMinusSq v₂ L X.f) * ω.2 x)
        (Pp.prod Pm) ∧
      TendstoFDD
        (fun lam x ω ↦ (ndNorm v₁ v₂ (ndGamma0 v₁ v₂) lam)⁻¹ *
          partialSum X.X lam (ndGamma0 v₁ v₂) x ω) P
        (fun x (ω : (PosQuad → ℝ) × (PosQuad → ℝ)) ↦
          Real.sqrt (ndKappaPlusSq v₁ L X.f) * ω.1 x +
            Real.sqrt (ndKappaMinusSq v₂ L X.f) * ω.2 x)
        (Pp.prod Pm)) ∧
    ExhibitsScalingTransition P X.X := by
  intro hHp1_0 hHp1_1 hH2_0 hH2_1 hHm2_0 hHm2_1 Pp Pm
  have hκp_pos : 0 < ndKappaPlusSq v₁ L X.f :=
    ndKappaPlusSq_pos hF fun v _ ↦ X.nonneg_f (v, 0)
  have hκm_pos : 0 < ndKappaMinusSq v₂ L X.f :=
    ndKappaMinusSq_pos hF fun v _ ↦ X.nonneg_f (0, v)
  refine ⟨fun gamma hgt ↦ ⟨isNontrivialRF_smul_fbs hHp1_0 hHp1_1 hH2_0 hH2_1
      (Real.sqrt_pos.mpr hκp_pos), tendstoFDD_of_FND_gt X hF hgt⟩,
    fun gamma hpos hlt ↦ ?_, fun hv₁ hv₂ ↦ ?_, fun hv₁ hv₂ ↦ ?_, fun hv₂ hv₁ ↦ ?_,
    fun h12 h1 h2 ↦ ?_, exhibitsScalingTransition_of_FND X hF⟩
  · have hfac : 0 < (if v₂ = 1 then gamma else 1) := by
      by_cases hv₂ : v₂ = 1
      · simp only [hv₂, ↓reduceIte]; exact hpos
      · simp only [hv₂, ↓reduceIte]; exact zero_lt_one
    exact ⟨isNontrivialRF_smul_fbs hH2_0 hH2_1 hHm2_0 hHm2_1
        (Real.sqrt_pos.mpr (mul_pos hfac hκm_pos)),
      tendstoFDD_of_FND_lt X hF hpos hlt,
      isNontrivialRF_smul_fbs hH2_0 hH2_1 hHm2_0 hHm2_1 (Real.sqrt_pos.mpr hκm_pos),
      tendstoFDD_of_FND_eff_lt X hF hpos hlt⟩
  · refine ⟨isNontrivialRF_spectralGaussianLaw _ _ fun u hu ↦ ?_,
      tendstoFDD_of_FND_crit_lt X hF hv₁ hv₂⟩
    rw [ndSpectralWeight_def]
    have hu_ne : u ≠ (0, 0) := fun h0 ↦ hu.1.1.ne' (congrArg Prod.fst h0)
    exact mul_pos (hF.pos_L u hu_ne) (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu_ne)
  · subst hv₁
    exact ⟨isNontrivialRF_smul_fbs hHp1_0 hHp1_1 hH2_0 hH2_1 (Real.sqrt_pos.mpr hκp_pos),
      tendstoFDD_of_FND_crit_fst_eq_one X hF hv₂⟩
  · subst hv₂
    exact ⟨isNontrivialRF_smul_fbs hH2_0 hH2_1 hHm2_0 hHm2_1
        (Real.sqrt_pos.mpr (mul_pos (ndGamma0_pos hF.v₁_pos hF.v₂_pos) hκm_pos)),
      tendstoFDD_of_FND_crit_snd_eq_one X hF hv₁⟩
  · refine ⟨isNontrivialRF_prod_linearComb (fun x ↦ measurable_pi_apply x)
        (fun x ↦ measurable_pi_apply x) (isGaussianProcess_eval_gaussianProcessLaw 0 _ _)
        (isGaussianProcess_eval_gaussianProcessLaw 0 _ _) (integral_eval_gaussianProcessLaw 0 _ _)
        (integral_eval_gaussianProcessLaw 0 _ _) (Or.inl (Real.sqrt_pos.mpr hκp_pos))
        (fun x ↦ ⟨var_eval_fbs_pos hHp1_0 hHp1_1 hH2_0 hH2_1 x,
          var_eval_fbs_pos hH2_0 hH2_1 hHm2_0 hHm2_1 x⟩),
      tendstoFDD_of_FND_crit_sum X hF h12 h1 h2⟩

end NDScalingLimits

section Remark2

private lemma ndKappaPlusSq_strictMono_boundary {v₁ v₂ : ℝ} {L f₁ f₂ : ℝ × ℝ → ℝ}
    (hF₁ : AssumptionFND v₁ v₂ L f₁) (hF₂ : AssumptionFND v₁ v₂ L f₂) (hv₁ : 1 < v₁)
    (hle : ∀ v ∈ Set.Icc (-Real.pi) Real.pi, f₁ (v, 0) ≤ f₂ (v, 0))
    {v₀ : ℝ} (hv₀_mem : v₀ ∈ Set.Ioo (-Real.pi) Real.pi) (hv₀_ne : v₀ ≠ 0)
    (hlt : f₁ (v₀, 0) < f₂ (v₀, 0)) :
    ndKappaPlusSq v₁ L f₁ < ndKappaPlusSq v₁ L f₂ := by
  rw [ndKappaPlusSq_gt_one hv₁, ndKappaPlusSq_gt_one hv₁]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  let g : ℝ → ℝ := fun v ↦
    (f₂ (v, 0) - f₁ (v, 0)) / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ)))
  have hi1 := integrableOn_f_fst_div_normSq hF₁ hv₁
  have hi2 := integrableOn_f_fst_div_normSq hF₂ hv₁
  have hsub_int : Integrable g (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
    refine (hi2.sub hi1).congr (.of_forall fun v ↦ ?_)
    dsimp only [Pi.sub_apply, g]; ring
  have hsub_nn : 0 ≤ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact div_nonneg (sub_nonneg.mpr (hle v hv)) (Complex.normSq_nonneg _)
  have hcont_diff : ContinuousOn (fun v : ℝ ↦ f₂ (v, 0) - f₁ (v, 0))
      (Set.Icc (-Real.pi) Real.pi) :=
    (hF₂.cont_f.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦
        mem_piBox_iff.mpr ⟨hv, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩).sub
      (hF₁.cont_f.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦
        mem_piBox_iff.mpr ⟨hv, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩)
  have hv₀_pi : v₀ ∈ Set.Icc (-Real.pi) Real.pi := ⟨hv₀_mem.1.le, hv₀_mem.2.le⟩
  have hcont_at : ContinuousAt (fun v : ℝ ↦ f₂ (v, 0) - f₁ (v, 0)) v₀ :=
    hcont_diff.continuousAt (mem_nhds_iff.mpr ⟨Set.Ioo (-Real.pi) Real.pi,
      fun _ h ↦ ⟨h.1.le, h.2.le⟩, isOpen_Ioo, hv₀_mem⟩)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousAt_iff.mp hcont_at
    ((f₂ (v₀, 0) - f₁ (v₀, 0)) / 2) (half_pos (sub_pos.mpr hlt))
  let s : Set ℝ := (Set.Ioo (v₀ - δ) (v₀ + δ) ∩ Set.Ioo (-Real.pi) Real.pi) \ {0}
  have hs_open : IsOpen s :=
    ((isOpen_Ioo.inter isOpen_Ioo).sdiff isClosed_singleton)
  have hs_mem : v₀ ∈ s := ⟨⟨⟨by linarith, by linarith⟩, hv₀_mem⟩, hv₀_ne⟩
  have hsub_supp : s ⊆ Function.support g ∩ Set.Icc (-Real.pi) Real.pi := fun v hv ↦ by
    have hv_pi : v ∈ Set.Icc (-Real.pi) Real.pi := ⟨hv.1.2.1.le, hv.1.2.2.le⟩
    have hdist : dist v v₀ < δ := abs_lt.mpr ⟨by linarith [hv.1.1.1], by linarith [hv.1.1.2]⟩
    have hdiff_pos : 0 < f₂ (v, 0) - f₁ (v, 0) := by
      have habs := abs_lt.mp (by simpa [Real.dist_eq] using hδ_prop hdist)
      linarith
    have hden_pos : 0 < Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))) := by
      rw [Complex.normSq_eq_norm_sq]
      exact sq_pos_of_pos (lt_of_lt_of_le (mul_pos (by positivity) (abs_pos.mpr hv.2))
        (norm_one_sub_exp_I_mul_ge hv_pi))
    exact ⟨(div_pos hdiff_pos hden_pos).ne', hv_pi⟩
  have hvol_pos : 0 < volume (Function.support g ∩ Set.Icc (-Real.pi) Real.pi) :=
    lt_of_lt_of_le (hs_open.measure_pos volume ⟨v₀, hs_mem⟩) (measure_mono hsub_supp)
  have hpos_int : 0 < ∫ v in Set.Icc (-Real.pi) Real.pi, g v :=
    (setIntegral_pos_iff_support_of_nonneg_ae hsub_nn hsub_int).mpr hvol_pos
  have heq_int : ∫ v in Set.Icc (-Real.pi) Real.pi, g v =
      (∫ v in Set.Icc (-Real.pi) Real.pi,
        f₂ (v, 0) / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ)))) -
      (∫ v in Set.Icc (-Real.pi) Real.pi,
        f₁ (v, 0) / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ)))) := by
    rw [← integral_sub hi2 hi1]
    refine setIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
    dsimp only [g]; ring
  linarith

/-- Remark 2 (`\label{remND}`):
1. When $\upsilon_1 \le 1$ (resp. $\upsilon_2 \le 1$), $\kappa_+^2$ (resp. $\kappa_-^2$) depends
   only on $L$ at the origin direction and is independent of $f$.
2. When $\upsilon_1 > 1$ (resp. $\upsilon_2 > 1$), $\kappa_+^2$ (resp. $\kappa_-^2$) strictly
   depends on the global boundary profile $f(v, 0)$ (resp. $f(0, v)$) on $[-\pi, \pi]$.
3. For general bounded $f$ not vanishing at $0$ (e.g. $f \equiv 1$), the integral in
   `\eqref{kappa4}`/`\eqref{kappa44}` diverges on $[-\pi, \pi]$.
4. Continuity of the spectral density holds automatically whenever the autocovariance
   $\{r(\mathbf{h})\}_{\mathbf{h} \in \mathbb{Z}^2}$ is absolutely summable. -/
theorem remND :
    (∀ (v₁ : ℝ), v₁ ≤ 1 → ∀ (L f₁ f₂ : ℝ × ℝ → ℝ),
      ndKappaPlusSq v₁ L f₁ = ndKappaPlusSq v₁ L f₂) ∧
    (∀ (v₂ : ℝ), v₂ ≤ 1 → ∀ (L f₁ f₂ : ℝ × ℝ → ℝ),
      ndKappaMinusSq v₂ L f₁ = ndKappaMinusSq v₂ L f₂) ∧
    (∀ {v₁ v₂ : ℝ} {L f₁ f₂ : ℝ × ℝ → ℝ},
      AssumptionFND v₁ v₂ L f₁ → AssumptionFND v₁ v₂ L f₂ → 1 < v₁ →
      (∀ v ∈ Set.Icc (-Real.pi) Real.pi, f₁ (v, 0) ≤ f₂ (v, 0)) →
      (∃ v₀ ∈ Set.Ioo (-Real.pi) Real.pi, v₀ ≠ 0 ∧ f₁ (v₀, 0) < f₂ (v₀, 0)) →
      ndKappaPlusSq v₁ L f₁ < ndKappaPlusSq v₁ L f₂) ∧
    (∀ {v₁ v₂ : ℝ} {L f₁ f₂ : ℝ × ℝ → ℝ},
      AssumptionFND v₁ v₂ L f₁ → AssumptionFND v₁ v₂ L f₂ → 1 < v₂ →
      (∀ v ∈ Set.Icc (-Real.pi) Real.pi, f₁ (0, v) ≤ f₂ (0, v)) →
      (∃ v₀ ∈ Set.Ioo (-Real.pi) Real.pi, v₀ ≠ 0 ∧ f₁ (0, v₀) < f₂ (0, v₀)) →
      ndKappaMinusSq v₂ L f₁ < ndKappaMinusSq v₂ L f₂) ∧
    (¬ IntegrableOn (fun v : ℝ ↦
        (Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))))⁻¹)
      (Set.Icc (-Real.pi) Real.pi) volume) ∧
    (∀ r : ℤ × ℤ → ℝ, Summable (fun h ↦ |r h|) → Continuous fun u : ℝ × ℝ ↦
      (2 * Real.pi) ^ (-2 : ℝ) * ∑' h : ℤ × ℤ,
        (Complex.exp (-Complex.I * ((h.1 : ℂ) * (u.1 : ℂ) + (h.2 : ℂ) * (u.2 : ℂ))) *
          (r h : ℂ)).re) := by
  refine ⟨fun v₁ hv₁ L f₁ f₂ ↦ ?_, fun v₂ hv₂ L f₁ f₂ ↦ ?_,
    fun hF₁ hF₂ hv₁ hle ⟨v₀, hv₀, hv₀0, hlt⟩ ↦ ndKappaPlusSq_strictMono_boundary hF₁ hF₂ hv₁ hle
      hv₀ hv₀0 hlt,
    fun hF₁ hF₂ hv₂ hle ⟨v₀, hv₀, hv₀0, hlt⟩ ↦ ?_, ?_, fun r hr ↦ ?_⟩
  · rcases lt_or_eq_of_le hv₁ with hlt | rfl
    · rw [ndKappaPlusSq_lt_one hlt, ndKappaPlusSq_lt_one hlt]
    · rw [ndKappaPlusSq_eq_one, ndKappaPlusSq_eq_one]
  · rcases lt_or_eq_of_le hv₂ with hlt | rfl
    · rw [ndKappaMinusSq_lt_one hlt, ndKappaMinusSq_lt_one hlt]
    · rw [ndKappaMinusSq_eq_one, ndKappaMinusSq_eq_one]
  · rw [ndKappaMinusSq_def, ndKappaMinusSq_def]
    exact ndKappaPlusSq_strictMono_boundary hF₁.swap hF₂.swap hv₂
      (fun v hv ↦ by simpa using hle v hv) hv₀ hv₀0 hlt
  · intro hint
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc (-Real.pi) Real.pi := fun v hv ↦
      ⟨by linarith [hv.1, Real.pi_pos], hv.2.trans (by linarith [Real.two_le_pi])⟩
    have hIoc : IntegrableOn (fun v : ℝ ↦ v⁻¹) (Set.Ioc (0 : ℝ) 1) volume := by
      refine (hint.mono_set hsub).mono' (measurable_id.inv.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have h1 : ‖1 - Complex.exp (Complex.I * (v : ℂ))‖ ≤ v := by
        have hle := Real.norm_exp_I_mul_ofReal_sub_one_le (x := v)
        rw [norm_sub_rev]
        exact hle.trans_eq (by rw [Real.norm_eq_abs, abs_of_pos hv.1])
      have hsq : Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))) ≤ v := by
        rw [Complex.normSq_eq_norm_sq]
        have h2 : ‖1 - Complex.exp (Complex.I * (v : ℂ))‖ ^ 2 ≤ v ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        exact h2.trans (by nlinarith [hv.1, hv.2])
      have hden : 0 < Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))) := by
        rw [Complex.normSq_eq_norm_sq]
        exact sq_pos_of_pos (lt_of_lt_of_le (mul_pos (by positivity) (abs_pos.mpr hv.1.ne'))
          (norm_one_sub_exp_I_mul_ge (hsub hv)))
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv.1)]
      exact inv_anti₀ hden hsq
    have hiv : IntervalIntegrable (fun v : ℝ ↦ v⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hIoc
    rw [intervalIntegrable_inv_iff] at hiv
    rcases hiv with h01 | h0_not
    · norm_num at h01
    · exact h0_not (Set.left_mem_uIcc)
  · refine continuous_const.mul
        (continuous_tsum (u := fun h ↦ |r h|) (fun h ↦ ?_) hr fun h u ↦ ?_)
    · exact Complex.continuous_re.comp ((Complex.continuous_exp.comp
        (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
          continuous_fst)).add (continuous_const.mul (Complex.continuous_ofReal.comp
          continuous_snd))))).mul continuous_const)
    · rw [Real.norm_eq_abs]
      have hexp : ‖Complex.exp (-Complex.I * ((h.1 : ℂ) * (u.1 : ℂ) +
          (h.2 : ℂ) * (u.2 : ℂ)))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      calc |(Complex.exp (-Complex.I * ((h.1 : ℂ) * (u.1 : ℂ) +
              (h.2 : ℂ) * (u.2 : ℂ))) * (r h : ℂ)).re|
          ≤ ‖Complex.exp (-Complex.I * ((h.1 : ℂ) * (u.1 : ℂ) +
              (h.2 : ℂ) * (u.2 : ℂ))) * (r h : ℂ)‖ := Complex.abs_re_le_norm _
        _ = ‖Complex.exp _‖ * ‖(r h : ℂ)‖ := norm_mul _ _
        _ = |r h| := by rw [hexp, one_mul, Complex.norm_real, Real.norm_eq_abs]

end Remark2

end Papers.arxiv_2301_02015
