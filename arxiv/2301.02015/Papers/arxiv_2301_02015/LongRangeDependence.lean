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

public import Papers.arxiv_2301_02015.LRDCovariance

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2301_02015.FDDUniqueness
import Papers.arxiv_2301_02015.RadialIntegrability
import Papers.arxiv_2301_02015.SpectralBounds

/-!
# Long-Range Dependence: Remark 1, Subcritical Limits, and Theorem 1

Formalizes the symmetric subcritical variance constant $\kappa_-^2$, Remark 1 (`\label{kappa2}`),
the subcritical covariance limit (`\eqref{Rlim}` for $0 < \gamma < \gamma_0$) via coordinate-swap
symmetry, the well-balanced spectral weight $L(\mathbf{u})/\rho(\mathbf{u})$ and its sinc-weighted
integrability, the Lindeberg condition (`\eqref{LindX}`), finite-dimensional Gaussian scaling limits
in all three regimes, scaling transition (`\label{deftrans}`), and Theorem 1 (`\label{thmGaussLRD}`)
in Donatas Surgailis, *Scaling transition for singular linear random fields on $\mathbb{Z}^2$:
spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `lrdKappaMinusSq`, `lrdKappaMinusSq_pos`, `lrdKappaMinusSq_lt_one_eval`,
  `lrdKappaMinusSq_gt_one_eval`, `remLRD`: symmetric asymptotic constant $\kappa_-^2$ and
  Remark 1 (`\label{kappa2}`) with sharp repaired $\upsilon_2 = 1$ formula.
- `tendsto_scaledCov_lrd_lt`: subcritical covariance limit for
  $0 < \gamma < \upsilon_1 / \upsilon_2$.
- `lrdSpectralWeight`, `integrable_lrdSpectralWeight_sinc_bound`: well-balanced spectral weight
  $L(\mathbf{u}) / \rho(\mathbf{u})$ for $V_{0,1/\rho}$.
- `tendsto_linearWeightsSup_flrd`: verification of `\eqref{LindX}` for all $\gamma > 0$.
- `tendstoFDD_of_FLRD_gt`, `tendstoFDD_of_FLRD_eq`, `tendstoFDD_of_FLRD_lt`,
  `exhibitsScalingTransition_of_FLRD`, `thmGaussLRD`: Theorem 1 (`\label{thmGaussLRD}`).

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Theorem 1 (`\label{thmGaussLRD}`),
  Remark 1 (`\label{kappa2}`), `\eqref{VB}`, `\eqref{Hgamma}`, `\eqref{kappa1}`, `\eqref{kappa2}`.

## Formalization notes
- In `\eqref{kappa1}` (TeX line 962), the paper states $\kappa_+^2 = 4\pi L(1,0)\gamma\upsilon_2$
  for $\upsilon_1 = 1, \gamma > 1/\upsilon_2$ (and symmetrically
  $\kappa_-^2 = 4\pi L(0,1)\upsilon_1$ for $\upsilon_2 = 1, \gamma < \upsilon_1$); the sharp
  asymptotic values are $4\pi L(1,0)(\gamma \upsilon_2 - 1)$ and
  $4\pi L(0,1)(\upsilon_1 - \gamma)$.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

local instance instIsProbabilityMeasureFbsLrd {H₁ H₂ : ℝ}
    (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1) (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) :
    IsProbabilityMeasure (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1) := by
  rw [fractionalBrownianSheetLaw_def]
  exact inferInstanceAs (IsProbabilityMeasure (gaussianProcessLaw 0 _ _))

local instance instIsProbabilityMeasureSpectralLrd {g : ℝ × ℝ → ℝ}
    (hg_nonneg : ∀ u : ℝ × ℝ, 0 ≤ g u)
    (hg_int : Integrable (fun u : ℝ × ℝ ↦ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * g u) volume) :
    IsProbabilityMeasure (spectralGaussianLaw hg_nonneg hg_int) := by
  rw [spectralGaussianLaw_def]
  exact inferInstanceAs (IsProbabilityMeasure (gaussianProcessLaw 0 _ _))

section Remark1AndSubcriticalConstant

/-- Squared asymptotic variance constant $\kappa_-^2$ in Theorem 1 (`\eqref{kappa2}`, with the
sharp repaired value $4\pi L(0,1)(\upsilon_1 - \gamma)$ at $\upsilon_2 = 1$). -/
noncomputable def lrdKappaMinusSq (v₁ v₂ gamma : ℝ) (L : ℝ × ℝ → ℝ) : ℝ :=
  (if v₂ = 1 then gamma else 1) * lrdKappaPlusSq v₂ v₁ gamma⁻¹ (fun u ↦ L u.swap)

/-- Definitional unfolding of `lrdKappaMinusSq`. -/
theorem lrdKappaMinusSq_def (v₁ v₂ gamma : ℝ) (L : ℝ × ℝ → ℝ) :
    lrdKappaMinusSq v₁ v₂ gamma L =
      (if v₂ = 1 then gamma else 1) * lrdKappaPlusSq v₂ v₁ gamma⁻¹ (fun u ↦ L u.swap) := by
  unfold lrdKappaMinusSq; rfl

theorem lrdKappaMinusSq_indep_of_ne_one {v₁ v₂ gamma gamma' : ℝ} (hv₂ : v₂ ≠ 1)
    (L : ℝ × ℝ → ℝ) :
    lrdKappaMinusSq v₁ v₂ gamma L = lrdKappaMinusSq v₁ v₂ gamma' L := by
  simp only [lrdKappaMinusSq_def, hv₂, ↓reduceIte, one_mul]
  exact lrdKappaPlusSq_indep_of_ne_one hv₂ _

/-- Sharp repaired constant $\kappa_-^2 = 4\pi L(0, 1)(\upsilon_1 - \gamma)$ at $\upsilon_2 = 1$
and $\gamma \ne 0$. -/
theorem lrdKappaMinusSq_eq_one (v₁ gamma : ℝ) (hgamma : gamma ≠ 0) (L : ℝ × ℝ → ℝ) :
    lrdKappaMinusSq v₁ 1 gamma L = 4 * Real.pi * L (0, 1) * (v₁ - gamma) := by
  rw [lrdKappaMinusSq_def, lrdKappaPlusSq_def]
  simp only [↓reduceIte, lt_irrefl, Prod.swap_prod_mk]
  field_simp [hgamma]

/-- Positivity of $\kappa_-^2$ (`lrdKappaMinusSq`) under `AssumptionFLRD` and
$0 < \gamma < \gamma_0$. -/
theorem lrdKappaMinusSq_pos {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L f) (hgamma_pos : 0 < gamma) (hgamma : gamma < v₁ / v₂) :
    0 < lrdKappaMinusSq v₁ v₂ gamma L := by
  rw [lrdKappaMinusSq_def]
  have hfac : 0 < (if v₂ = 1 then gamma else 1) := by
    by_cases hv₂ : v₂ = 1
    · simp only [hv₂, ↓reduceIte]; exact hgamma_pos
    · simp only [hv₂, ↓reduceIte]; exact zero_lt_one
  have hgamma_inv : v₂ / v₁ < gamma⁻¹ := by
    rw [← inv_div v₁ v₂]
    exact (inv_lt_inv₀ (div_pos hF.v₁_pos hF.v₂_pos) hgamma_pos).mpr hgamma
  exact mul_pos hfac (lrdKappaPlusSq_pos hF.swap hgamma_inv)

private lemma measurePreserving_swap_volume :
    MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
  simpa only [Measure.volume_eq_prod] using
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))

/-- Remark 1 symmetric evaluation (`\eqref{kappa2}`) for $0 < \upsilon_2 < 1$. -/
theorem lrdKappaMinusSq_lt_one_eval {v₁ v₂ gamma : ℝ} (hv₂0 : 0 < v₂) (hv₂1 : v₂ < 1)
    (L : ℝ × ℝ → ℝ) :
    lrdKappaMinusSq v₁ v₂ gamma L =
      L (0, 1) * ((2 * Real.pi) ^ 2 /
        (Real.Gamma (2 + v₂) * Real.sin ((1 + v₂) * Real.pi / 2))) ∧
    lrdKappaMinusSq v₁ v₂ gamma L =
      L (0, 1) * ∫ u : ℝ × ℝ,
        ‖(1 - Complex.exp (Complex.I * (u.1 : ℂ))) / (u.1 : ℂ)‖ ^ 2 *
          ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 * |u.2| ^ (-v₂) := by
  have hk : lrdKappaMinusSq v₁ v₂ gamma L =
      lrdKappaPlusSq v₂ v₁ gamma⁻¹ (fun u ↦ L u.swap) := by
    simp only [lrdKappaMinusSq_def, hv₂1.ne, ↓reduceIte, one_mul]
  obtain ⟨h1, h2⟩ :=
    lrdKappaPlusSq_lt_one_eval (v₂ := v₁) (gamma := gamma⁻¹) hv₂0 hv₂1 (fun u ↦ L u.swap)
  have h1' : lrdKappaMinusSq v₁ v₂ gamma L =
      L (0, 1) * ((2 * Real.pi) ^ 2 /
        (Real.Gamma (2 + v₂) * Real.sin ((1 + v₂) * Real.pi / 2))) := by
    simpa only [Prod.swap_prod_mk] using hk.trans h1
  have hswap_int : (∫ u : ℝ × ℝ,
      ‖(1 - Complex.exp (Complex.I * (u.1 : ℂ))) / (u.1 : ℂ)‖ ^ 2 *
        ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 * |u.1| ^ (-v₂)) =
      ∫ u : ℝ × ℝ,
        ‖(1 - Complex.exp (Complex.I * (u.1 : ℂ))) / (u.1 : ℂ)‖ ^ 2 *
          ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 * |u.2| ^ (-v₂) := by
    let g : ℝ × ℝ → ℝ := fun u ↦
      ‖(1 - Complex.exp (Complex.I * (u.1 : ℂ))) / (u.1 : ℂ)‖ ^ 2 *
        ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 * |u.1| ^ (-v₂)
    have hcomp := (measurePreserving_swap_volume.integral_comp
      (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding g).symm
    refine hcomp.trans (integral_congr_ae (.of_forall fun u ↦ ?_))
    simp only [g, Prod.fst_swap, Prod.snd_swap]
    ring
  have h2' : lrdKappaMinusSq v₁ v₂ gamma L =
      L (0, 1) * ∫ u : ℝ × ℝ,
        ‖(1 - Complex.exp (Complex.I * (u.1 : ℂ))) / (u.1 : ℂ)‖ ^ 2 *
          ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 * |u.2| ^ (-v₂) := by
    rw [hk, h2, hswap_int]
    rfl
  exact ⟨h1', h2'⟩

/-- Remark 1 symmetric evaluation (`\eqref{kappa2}`) for $\upsilon_2 > 1$. -/
theorem lrdKappaMinusSq_gt_one_eval {v₁ v₂ gamma : ℝ} (hv₁ : 0 < v₁) (hv₂ : 1 < v₂)
    (hup : 1 < anisoOrder v₁ v₂) {L : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn L {x : ℝ × ℝ | x ≠ (0, 0)}) (heven : IsEven2D L)
    (hinv : IsGeneralizedInvariant v₁ v₂ L) :
    lrdKappaMinusSq v₁ v₂ gamma L =
      ∫ u : ℝ × ℝ,
        ‖(1 - Complex.exp (Complex.I * (u.1 : ℂ))) / (u.1 : ℂ)‖ ^ 2 *
          (L u / anisoRadial v₁ v₂ u) := by
  have hk : lrdKappaMinusSq v₁ v₂ gamma L =
      lrdKappaPlusSq v₂ v₁ gamma⁻¹ (fun u ↦ L u.swap) := by
    simp only [lrdKappaMinusSq_def, hv₂.ne', ↓reduceIte, one_mul]
  have hswap_ne : ∀ x : ℝ × ℝ, x ≠ (0, 0) → x.swap ≠ (0, 0) := fun x hx h0 ↦
    hx (Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0))
  have hup' : 1 < anisoOrder v₂ v₁ := by simpa only [anisoOrder_def, add_comm] using hup
  have hcont' : ContinuousOn (fun u : ℝ × ℝ ↦ L u.swap) {x : ℝ × ℝ | x ≠ (0, 0)} :=
    hcont.comp continuous_swap.continuousOn hswap_ne
  have heven' : IsEven2D (fun u : ℝ × ℝ ↦ L u.swap) := fun x ↦ heven x.swap
  have hinv' : IsGeneralizedInvariant v₂ v₁ (fun u : ℝ × ℝ ↦ L u.swap) :=
    fun lam hlam x hx ↦ by simpa only [Prod.swap] using hinv lam hlam x.swap (hswap_ne x hx)
  have heval := lrdKappaPlusSq_gt_one_eval (gamma := gamma⁻¹) hv₂ hv₁ hup' hcont' heven' hinv'
  let g : ℝ × ℝ → ℝ := fun u ↦
    ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 *
      (L u.swap / anisoRadial v₂ v₁ u)
  have hcomp := (measurePreserving_swap_volume.integral_comp
    (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding g).symm
  rw [hk, heval]
  refine hcomp.trans (integral_congr_ae (.of_forall fun u ↦ ?_))
  simp only [g, Prod.swap_swap, Prod.snd_swap,
    anisoRadial_def, Prod.fst_swap, add_comm]

/-- Remark 1 (`\label{kappa2}`): explicit formulas for $\kappa_+^2$ ($\upsilon_1 \ne 1$) and
$\kappa_-^2$ ($\upsilon_2 \ne 1$, plus the sharp repaired formula at $\upsilon_2 = 1$) under
`AssumptionFLRD`. -/
theorem remLRD {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFLRD v₁ v₂ L f) :
    (v₁ < 1 →
      lrdKappaPlusSq v₁ v₂ gamma L =
        L (1, 0) * ((2 * Real.pi) ^ 2 /
          (Real.Gamma (2 + v₁) * Real.sin ((1 + v₁) * Real.pi / 2))) ∧
      lrdKappaPlusSq v₁ v₂ gamma L =
        L (1, 0) * ∫ u : ℝ × ℝ,
          ‖(1 - Complex.exp (Complex.I * (u.1 : ℂ))) / (u.1 : ℂ)‖ ^ 2 *
            ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 * |u.1| ^ (-v₁)) ∧
    (1 < v₁ →
      lrdKappaPlusSq v₁ v₂ gamma L =
        ∫ u : ℝ × ℝ,
          ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 *
            (L u / anisoRadial v₁ v₂ u)) ∧
    (v₂ < 1 →
      lrdKappaMinusSq v₁ v₂ gamma L =
        L (0, 1) * ((2 * Real.pi) ^ 2 /
          (Real.Gamma (2 + v₂) * Real.sin ((1 + v₂) * Real.pi / 2))) ∧
      lrdKappaMinusSq v₁ v₂ gamma L =
        L (0, 1) * ∫ u : ℝ × ℝ,
          ‖(1 - Complex.exp (Complex.I * (u.1 : ℂ))) / (u.1 : ℂ)‖ ^ 2 *
            ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 * |u.2| ^ (-v₂)) ∧
    (1 < v₂ →
      lrdKappaMinusSq v₁ v₂ gamma L =
        ∫ u : ℝ × ℝ,
          ‖(1 - Complex.exp (Complex.I * (u.1 : ℂ))) / (u.1 : ℂ)‖ ^ 2 *
            (L u / anisoRadial v₁ v₂ u)) ∧
    (v₂ = 1 → gamma ≠ 0 →
      lrdKappaMinusSq v₁ v₂ gamma L = 4 * Real.pi * L (0, 1) * (v₁ - gamma)) := by
  refine ⟨fun hv₁ ↦ lrdKappaPlusSq_lt_one_eval hF.v₁_pos hv₁ L,
    fun hv₁ ↦ lrdKappaPlusSq_gt_one_eval hv₁ hF.v₂_pos hF.upsilon_gt_one
      hF.cont_L hF.even_L hF.inv_L,
    fun hv₂ ↦ lrdKappaMinusSq_lt_one_eval hF.v₂_pos hv₂ L,
    fun hv₂ ↦ lrdKappaMinusSq_gt_one_eval hF.v₁_pos hv₂ hF.upsilon_gt_one
      hF.cont_L hF.even_L hF.inv_L,
    fun hv₂ hgamma ↦ ?_⟩
  subst hv₂
  exact lrdKappaMinusSq_eq_one v₁ gamma hgamma L

end Remark1AndSubcriticalConstant

section SubcriticalCovariance

/-- Subcritical covariance limit (`\eqref{Rlim}` for $0 < \gamma < \gamma_0 = \upsilon_1 /
\upsilon_2$) in Theorem 1, proved via coordinate-swap symmetry from `tendsto_scaledCov_lrd_gt`. -/
theorem tendsto_scaledCov_lrd_lt {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L f) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hgamma_pos : 0 < gamma)
    (hgamma : gamma < v₁ / v₂) (x y : PosQuad) :
    Tendsto (fun lam ↦ scaledCov f (fun l _ ↦ lrdNorm v₁ v₂ gamma l) lam gamma x y) atTop
      (𝓝 (lrdKappaMinusSq v₁ v₂ gamma L * fbsKernel2D (lrdHm1 v₁ v₂) (lrdHm2 v₂) x y)) := by
  have hgamma_inv : v₂ / v₁ < gamma⁻¹ := by
    rw [← inv_div v₁ v₂]
    exact (inv_lt_inv₀ (div_pos hF.v₁_pos hF.v₂_pos) hgamma_pos).mpr hgamma
  have hf_swap_int : IntegrableOn (fun u : ℝ × ℝ ↦ f u.swap) piBox volume := by
    have hpre : (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' piBox = piBox := by
      ext u; simp only [Set.mem_preimage, mem_piBox_iff, Prod.fst_swap, Prod.snd_swap, and_comm]
    have h := (measurePreserving_swap_volume.integrableOn_comp_preimage
      (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding
      (f := f) (s := piBox)).mpr hf_int
    rwa [hpre] at h
  let x' : PosQuad := mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1
  let y' : PosQuad := mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1
  have hgt := (tendsto_scaledCov_lrd_gt hF.swap (fun u ↦ hf_nn u.swap) hf_swap_int
    hgamma_inv x' y').comp (tendsto_rpow_atTop hgamma_pos)
  let c : ℝ := if v₂ = 1 then Real.sqrt gamma else 1
  have hc_pos : 0 < c := by
    by_cases hv₂ : v₂ = 1
    · simp only [c, hv₂, ↓reduceIte, Real.sqrt_pos]; exact hgamma_pos
    · simp only [c, hv₂, ↓reduceIte]; exact zero_lt_one
  have hc_sq : c ^ 2 = if v₂ = 1 then gamma else 1 := by
    by_cases hv₂ : v₂ = 1
    · simp only [c, hv₂, ↓reduceIte, Real.sq_sqrt hgamma_pos.le]
    · simp only [c, hv₂, ↓reduceIte, one_pow]
  have hlim_eq : c ^ 2 * (lrdKappaPlusSq v₂ v₁ gamma⁻¹ (fun u ↦ L u.swap) *
      fbsKernel2D (lrdHp1 v₂) (lrdHp2 v₂ v₁) x' y') =
      lrdKappaMinusSq v₁ v₂ gamma L * fbsKernel2D (lrdHm1 v₁ v₂) (lrdHm2 v₂) x y := by
    rw [hc_sq, ← mul_assoc, ← lrdKappaMinusSq_def, fbsKernel2D_def, fbsKernel2D_def]
    simp only [x', y', mkPosQuad_fst, mkPosQuad_snd, ← lrdHm2_eq_lrdHp1, ← lrdHm1_eq_lrdHp2]
    ring
  rw [← hlim_eq]
  refine (hgt.const_mul (c ^ 2)).congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp (max 1 gamma⁻¹))] with lam hlam_exp
  have hlam : 0 < lam := lt_trans (Real.exp_pos _) hlam_exp
  have hlog_gt : max 1 gamma⁻¹ < Real.log lam := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlam_exp
  have hlog_ge1 : 1 ≤ Real.log lam := (le_max_left 1 gamma⁻¹).trans hlog_gt.le
  have hlog_gam_ge1 : 1 ≤ Real.log (lam ^ gamma) := by
    rw [Real.log_rpow hlam]
    have h1 : gamma⁻¹ < Real.log lam := lt_of_le_of_lt (le_max_right 1 gamma⁻¹) hlog_gt
    exact ((inv_lt_iff_one_lt_mul₀ hgamma_pos).mp h1).le.trans_eq (mul_comm _ _)
  have hpow_eq : (lam ^ gamma) ^ lrdH v₂ v₁ gamma⁻¹ = lam ^ lrdH v₁ v₂ gamma := by
    rw [← Real.rpow_mul hlam.le, lrdH_of_le hgamma_inv.le, lrdH_of_gt hgamma,
      ← lrdHm2_eq_lrdHp1, ← lrdHm1_eq_lrdHp2]
    congr 1
    field_simp [hgamma_pos.ne']
    ring
  have hd : lrdNorm v₂ v₁ gamma⁻¹ (lam ^ gamma) = c * lrdNorm v₁ v₂ gamma lam := by
    rw [lrdNorm_def, lrdNorm_def, hpow_eq]
    have hnot1 : ¬ (v₁ / v₂ < gamma ∧ v₁ = 1) := fun h ↦ hgamma.not_gt h.1
    have hnot2 : ¬ (gamma⁻¹ < v₂ / v₁ ∧ v₁ = 1) := fun h ↦ hgamma_inv.not_gt h.1
    simp only [hnot1, hgamma, true_and, false_or, hgamma_inv, hnot2, or_false]
    by_cases hv₂ : v₂ = 1
    · simp only [c, hv₂, ↓reduceIte]
      rw [max_eq_left hlog_gam_ge1, max_eq_left hlog_ge1, Real.log_rpow hlam,
        Real.sqrt_mul hgamma_pos.le]
      ring
    · simp only [c, hv₂, ↓reduceIte, mul_one, one_mul]
  dsimp only [Function.comp_apply]
  rw [scaledCov_swap f (fun l g ↦ c * lrdNorm v₁ v₂ g l)
    (fun l _ ↦ lrdNorm v₂ v₁ gamma⁻¹ l) hlam hgamma_pos hd x y, scaledCov_def, scaledCov_def]
  rw [mul_zpow, mul_assoc]
  have hcancel : c ^ 2 * c ^ (-2 : ℤ) = 1 := by
    rw [zpow_neg]
    exact mul_inv_cancel₀ (by positivity)
  rw [← mul_assoc (c ^ 2), hcancel, one_mul]

end SubcriticalCovariance

section CriticalSpectralWeightAndLindeberg

/-- Well-balanced spectral weight $L(\mathbf{u}) / \rho(\mathbf{u})$ for $V_{0, 1/\rho}$
(`\eqref{V0G}`). -/
noncomputable def lrdSpectralWeight (v₁ v₂ : ℝ) (L : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ :=
  L u / anisoRadial v₁ v₂ u

/-- Definitional unfolding of `lrdSpectralWeight`. -/
theorem lrdSpectralWeight_def (v₁ v₂ : ℝ) (L : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    lrdSpectralWeight v₁ v₂ L u = L u / anisoRadial v₁ v₂ u := by
  unfold lrdSpectralWeight; rfl

/-- Nonnegativity of `lrdSpectralWeight` under `AssumptionFLRD`. -/
theorem lrdSpectralWeight_nonneg {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L f) (u : ℝ × ℝ) :
    0 ≤ lrdSpectralWeight v₁ v₂ L u := by
  rw [lrdSpectralWeight_def]
  by_cases hu : u = (0, 0)
  · subst hu
    have hr : anisoRadial v₁ v₂ (0, 0) = 0 := by
      simp [anisoRadial_def, Real.zero_rpow hF.v₁_pos.ne', Real.zero_rpow hF.v₂_pos.ne']
    rw [hr, div_zero]
  · exact div_nonneg (hF.pos_L u hu).le
      (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu).le

/-- Sinc-weighted integrability of `lrdSpectralWeight` on $\mathbb{R}^2$, establishing existence
of the well-balanced Gaussian limit field $V_{0, 1/\rho}$ (`\eqref{V0G}`). -/
theorem integrable_lrdSpectralWeight_sinc_bound {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L f) :
    Integrable (fun u : ℝ × ℝ ↦
      (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * lrdSpectralWeight v₁ v₂ L u) volume := by
  obtain ⟨M, _, hL_bd⟩ :=
    IsGeneralizedInvariant.bdd_of_continuousOn hF.inv_L hF.cont_L hF.v₁_pos hF.v₂_pos
  have hrho := integrable_anisoRadial_inv_mul_sinc_bound hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one
  have hL_meas : AEStronglyMeasurable L volume := aesm_of_continuousOn_compl_zero hF.cont_L
  have hrho_meas : Measurable (anisoRadial v₁ v₂) :=
    ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hF.v₁_pos.le).add
      ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hF.v₂_pos.le)
      |>.measurable
  have hmeas : AEStronglyMeasurable (fun u : ℝ × ℝ ↦
      (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * lrdSpectralWeight v₁ v₂ L u) volume := by
    simp_rw [lrdSpectralWeight_def, div_eq_mul_inv]
    exact (((measurable_const.add (measurable_fst.pow_const 2)).inv.mul
      (measurable_const.add (measurable_snd.pow_const 2)).inv).aestronglyMeasurable).mul
      (hL_meas.mul hrho_meas.inv.aestronglyMeasurable)
  refine (hrho.const_mul M).mono' hmeas (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (lrdSpectralWeight_nonneg hF u)),
    lrdSpectralWeight_def]
  by_cases hu : u = (0, 0)
  · subst hu
    have hr : anisoRadial v₁ v₂ (0, 0) = 0 := by
      simp [anisoRadial_def, Real.zero_rpow hF.v₁_pos.ne', Real.zero_rpow hF.v₂_pos.ne']
    simp [hr]
  · have hLu : L u ≤ M := (le_abs_self _).trans (hL_bd u hu)
    have hr_nn : 0 ≤ (anisoRadial v₁ v₂ u)⁻¹ :=
      inv_nonneg.mpr (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu).le
    rw [div_eq_mul_inv]
    calc (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (L u * (anisoRadial v₁ v₂ u)⁻¹)
        ≤ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (M * (anisoRadial v₁ v₂ u)⁻¹) := by gcongr
      _ = M * ((1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹) := by ring

/-- Verification of the Lindeberg criterion `\eqref{LindX}` for all $\gamma > 0$ under
`AssumptionFLRD`. -/
theorem tendsto_linearWeightsSup_flrd {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) {v₁ v₂ gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L X.f) (hgamma : 0 < gamma) (x : PosQuad) :
    Tendsto (fun lam ↦ (lrdNorm v₁ v₂ gamma lam)⁻¹ * LinearWeightsSup X.a lam gamma x)
      atTop (𝓝 0) := by
  refine tendsto_linearWeightsSup_of_l2 X hgamma
    (lrdH_gt_half_one_add hF.v₁_pos hF.v₂_pos hgamma) ?_ x
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact rpow_lrdH_le_lrdNorm hlam

end CriticalSpectralWeightAndLindeberg

section LRDScalingLimits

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

private lemma eventually_lrdNorm_ne_zero (v₁ v₂ gamma : ℝ) :
    ∀ᶠ lam in atTop, lrdNorm v₁ v₂ gamma lam ≠ 0 :=
  (eventually_gt_atTop (0 : ℝ)).mono fun _ hlam ↦ lrdNorm_ne_zero hlam

private lemma tendstoFDD_rescale_inv {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℝ → PosQuad → Ω → ℝ} {d : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    {V : PosQuad → Ω' → ℝ}
    (hT : TendstoFDD (fun lam x ω ↦ (d lam)⁻¹ * Y lam x ω) P (fun x ω' ↦ κ * V x ω') P') :
    TendstoFDD (fun lam x ω ↦ (κ * d lam)⁻¹ * Y lam x ω) P V P' := by
  intro I
  let S : (I → ℝ) → (I → ℝ) := fun f i ↦ κ⁻¹ * f i
  have hS : Continuous S := continuous_pi fun _ ↦ continuous_const.mul (continuous_apply _)
  have hcomp := (hT I).continuous_comp hS
  have hlhs : (fun lam ω ↦ S (I.restrict fun x ↦ (d lam)⁻¹ * Y lam x ω)) =
      fun lam ω ↦ I.restrict fun x ↦ (κ * d lam)⁻¹ * Y lam x ω := by
    ext lam ω i
    simp only [S, Finset.restrict_def, mul_inv, mul_assoc]
  have hrhs : (fun ω' ↦ S (I.restrict fun x ↦ κ * V x ω')) =
      fun ω' ↦ I.restrict fun x ↦ V x ω' := by
    ext ω' i
    simp only [S, Finset.restrict_def, inv_mul_cancel_left₀ hκ.ne']
  change TendstoInDistribution (fun lam ω ↦ S (I.restrict fun x ↦ (d lam)⁻¹ * Y lam x ω)) atTop
    (fun ω' ↦ S (I.restrict fun x ↦ κ * V x ω')) (fun _ ↦ P) P' at hcomp
  rwa [hlhs, hrhs] at hcomp

/-- Supercritical FDD scaling limit in Theorem 1 (`\label{thmGaussLRD}`) for
$\gamma > \gamma_0 = \upsilon_1 / \upsilon_2$. -/
theorem tendstoFDD_of_FLRD_gt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L X.f) (hgamma : v₁ / v₂ < gamma) :
    let hHp1_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHp1_pos_half_lt hF.v₁_pos).le
    let hHp1_1 := lrdHp1_le_one v₁
    let hHp2_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHp2_ge_half (v₁ := v₁) hF.v₂_pos)
    let hHp2_1 := (lrdHp2_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one).le
    TendstoFDD
      (fun lam x ω ↦ (lrdNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
      (fun x ω ↦ Real.sqrt (lrdKappaPlusSq v₁ v₂ gamma L) * ω x)
      (fractionalBrownianSheetLaw hHp1_0 hHp1_1 hHp2_0 hHp2_1) := by
  intro hHp1_0 hHp1_1 hHp2_0 hHp2_1
  have hgamma_pos : 0 < gamma := (div_pos hF.v₁_pos hF.v₂_pos).trans hgamma
  let κ : ℝ := Real.sqrt (lrdKappaPlusSq v₁ v₂ gamma L)
  have hκ_sq : κ ^ 2 = lrdKappaPlusSq v₁ v₂ gamma L :=
    Real.sq_sqrt (lrdKappaPlusSq_pos hF hgamma).le
  refine tendstoFDD_partialSum_of_cov_lindeberg_eq X hgamma_pos
    (eventually_lrdNorm_ne_zero v₁ v₂ gamma)
    (tendsto_scaledCov_lrd_gt hF X.nonneg_f X.integrable_f hgamma)
    (tendsto_linearWeightsSup_flrd X hF hgamma_pos)
    (V := fun x (ω : PosQuad → ℝ) ↦ κ * ω x)
    (fun x ↦ measurable_const.mul (measurable_pi_apply x))
    (isGaussianProcess_smul_fbs hHp1_0 hHp1_1 hHp2_0 hHp2_1 κ)
    (fun x ↦ by
      rw [integral_const_mul, fractionalBrownianSheetLaw_def, integral_eval_gaussianProcessLaw,
        Pi.zero_apply, mul_zero])
    (fun x y ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, fractionalBrownianSheetLaw_def,
        covariance_eval_gaussianProcessLaw, ← mul_assoc, ← sq, hκ_sq])

/-- Well-balanced FDD scaling limit in Theorem 1 (`\label{thmGaussLRD}`) at
$\gamma = \gamma_0 = \upsilon_1 / \upsilon_2$. -/
theorem tendstoFDD_of_FLRD_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L X.f) :
    TendstoFDD
      (fun lam x ω ↦ (lrdNorm v₁ v₂ (v₁ / v₂) lam)⁻¹ * partialSum X.X lam (v₁ / v₂) x ω)
      P (fun x ω ↦ ω x)
      (spectralGaussianLaw (lrdSpectralWeight_nonneg hF)
        (integrable_lrdSpectralWeight_sinc_bound hF)) := by
  have hgamma_pos : 0 < v₁ / v₂ := div_pos hF.v₁_pos hF.v₂_pos
  have hcov : ∀ x y : PosQuad,
      Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ lrdNorm v₁ v₂ (v₁ / v₂) l) lam (v₁ / v₂) x y)
        atTop (𝓝 (spectralKernel2D (lrdSpectralWeight v₁ v₂ L) x y)) := fun x y ↦ by
    have h := tendsto_scaledCov_lrd_eq hF X.nonneg_f X.integrable_f x y
    rwa [show (fun u ↦ L u / anisoRadial v₁ v₂ u) = lrdSpectralWeight v₁ v₂ L from
      funext fun u ↦ (lrdSpectralWeight_def v₁ v₂ L u).symm] at h
  refine tendstoFDD_partialSum_of_cov_lindeberg_eq X hgamma_pos
    (eventually_lrdNorm_ne_zero v₁ v₂ (v₁ / v₂))
    hcov
    (tendsto_linearWeightsSup_flrd X hF hgamma_pos)
    (fun x ↦ measurable_pi_apply x)
    (by rw [spectralGaussianLaw_def]; exact isGaussianProcess_eval_gaussianProcessLaw 0 _ _)
    (fun x ↦ by rw [spectralGaussianLaw_def]; exact integral_eval_gaussianProcessLaw 0 _ _ x)
    (fun x y ↦ by rw [spectralGaussianLaw_def]; exact covariance_eval_gaussianProcessLaw 0 _ _ x y)

/-- Subcritical FDD scaling limit in Theorem 1 (`\label{thmGaussLRD}`) for
$0 < \gamma < \gamma_0 = \upsilon_1 / \upsilon_2$. -/
theorem tendstoFDD_of_FLRD_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ gamma : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L X.f) (hgamma_pos : 0 < gamma) (hgamma : gamma < v₁ / v₂) :
    let hHm1_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHm1_ge_half (v₂ := v₂) hF.v₁_pos)
    let hHm1_1 := (lrdHm1_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one).le
    let hHm2_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHm2_pos_half_lt hF.v₂_pos).le
    let hHm2_1 := lrdHm2_le_one v₂
    TendstoFDD
      (fun lam x ω ↦ (lrdNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
      (fun x ω ↦ Real.sqrt (lrdKappaMinusSq v₁ v₂ gamma L) * ω x)
      (fractionalBrownianSheetLaw hHm1_0 hHm1_1 hHm2_0 hHm2_1) := by
  intro hHm1_0 hHm1_1 hHm2_0 hHm2_1
  let κ : ℝ := Real.sqrt (lrdKappaMinusSq v₁ v₂ gamma L)
  have hκ_sq : κ ^ 2 = lrdKappaMinusSq v₁ v₂ gamma L :=
    Real.sq_sqrt (lrdKappaMinusSq_pos hF hgamma_pos hgamma).le
  refine tendstoFDD_partialSum_of_cov_lindeberg_eq X hgamma_pos
    (eventually_lrdNorm_ne_zero v₁ v₂ gamma)
    (tendsto_scaledCov_lrd_lt hF X.nonneg_f X.integrable_f hgamma_pos hgamma)
    (tendsto_linearWeightsSup_flrd X hF hgamma_pos)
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
under `AssumptionFLRD` across all $\upsilon_1, \upsilon_2 > 0$ with $\Upsilon > 1$. -/
theorem exhibitsScalingTransition_of_FLRD {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) {v₁ v₂ : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L X.f) :
    ExhibitsScalingTransition P X.X := by
  let hHp1_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHp1_pos_half_lt hF.v₁_pos).le
  let hHp1_1 := lrdHp1_le_one v₁
  let hHp2_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHp2_ge_half (v₁ := v₁) hF.v₂_pos)
  let hHp2_1 := (lrdHp2_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one).le
  let hHm1_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHm1_ge_half (v₂ := v₂) hF.v₁_pos)
  let hHm1_1 := (lrdHm1_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one).le
  let hHm2_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHm2_pos_half_lt hF.v₂_pos).le
  let hHm2_1 := lrdHm2_le_one v₂
  let Pp := fractionalBrownianSheetLaw hHp1_0 hHp1_1 hHp2_0 hHp2_1
  let Pm := fractionalBrownianSheetLaw hHm1_0 hHm1_1 hHm2_0 hHm2_1
  let P0 := spectralGaussianLaw (lrdSpectralWeight_nonneg hF)
    (integrable_lrdSpectralWeight_sinc_bound hF)
  have hVp_nt : IsNontrivialRF (fun x (ω : PosQuad → ℝ) ↦ ω x) Pp :=
    isNontrivialRF_fbs hHp1_0 hHp1_1 hHp2_0 hHp2_1
  have hVm_nt : IsNontrivialRF (fun x (ω : PosQuad → ℝ) ↦ ω x) Pm :=
    isNontrivialRF_fbs hHm1_0 hHm1_1 hHm2_0 hHm2_1
  have hV0_nt : IsNontrivialRF (fun x (ω : PosQuad → ℝ) ↦ ω x) P0 :=
    isNontrivialRF_spectralGaussianLaw _ _ fun u hu ↦ by
      rw [lrdSpectralWeight_def]
      have hu_ne : u ≠ (0, 0) := fun h0 ↦ hu.1.1.ne' (congrArg Prod.fst h0)
      exact div_pos (hF.pos_L u hu_ne) (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu_ne)
  refine ⟨fun gamma hgamma ↦ ?_, v₁ / v₂, PosQuad → ℝ, PosQuad → ℝ, inferInstance, inferInstance,
    Pp, Pm, inferInstance, inferInstance, (fun x ω ↦ ω x), (fun x ω ↦ ω x),
    div_pos hF.v₁_pos hF.v₂_pos, hVp_nt, hVm_nt, fun gamma hgt ↦ ?_, fun gamma hpos hlt ↦ ?_,
    fun a ha heq ↦ ?_⟩
  · rcases lt_trichotomy gamma (v₁ / v₂) with hlt | rfl | hgt
    · have hκ := Real.sqrt_pos.mpr (lrdKappaMinusSq_pos hF hgamma hlt)
      exact ⟨lrdNorm v₁ v₂ gamma, PosQuad → ℝ, inferInstance, Pm, inferInstance,
        (fun x ω ↦ Real.sqrt (lrdKappaMinusSq v₁ v₂ gamma L) * ω x),
        isNontrivialRF_smul_fbs hHm1_0 hHm1_1 hHm2_0 hHm2_1 hκ,
        tendstoFDD_of_FLRD_lt X hF hgamma hlt⟩
    · exact ⟨lrdNorm v₁ v₂ (v₁ / v₂), PosQuad → ℝ, inferInstance, P0, inferInstance,
        (fun x ω ↦ ω x), hV0_nt, tendstoFDD_of_FLRD_eq X hF⟩
    · have hκ := Real.sqrt_pos.mpr (lrdKappaPlusSq_pos hF hgt)
      exact ⟨lrdNorm v₁ v₂ gamma, PosQuad → ℝ, inferInstance, Pp, inferInstance,
        (fun x ω ↦ Real.sqrt (lrdKappaPlusSq v₁ v₂ gamma L) * ω x),
        isNontrivialRF_smul_fbs hHp1_0 hHp1_1 hHp2_0 hHp2_1 hκ,
        tendstoFDD_of_FLRD_gt X hF hgt⟩
  · let κp : ℝ := Real.sqrt (lrdKappaPlusSq v₁ v₂ gamma L)
    have hκp : 0 < κp := Real.sqrt_pos.mpr (lrdKappaPlusSq_pos hF hgt)
    exact ⟨fun lam ↦ κp * lrdNorm v₁ v₂ gamma lam,
      tendstoFDD_rescale_inv hκp (tendstoFDD_of_FLRD_gt X hF hgt)⟩
  · let κm : ℝ := Real.sqrt (lrdKappaMinusSq v₁ v₂ gamma L)
    have hκm : 0 < κm := Real.sqrt_pos.mpr (lrdKappaMinusSq_pos hF hpos hlt)
    exact ⟨fun lam ↦ κm * lrdNorm v₁ v₂ gamma lam,
      tendstoFDD_rescale_inv hκm (tendstoFDD_of_FLRD_lt X hF hpos hlt)⟩
  · have hne := lrdHp_ne_lrdHm hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one
    have hnot := not_eqFDD_fbs_of_ne hHp1_0 hHp1_1 hHp2_0 hHp2_1 hHm1_0 hHm1_1 hHm2_0 hHm2_1
      (c₁ := 1) (c₂ := a) zero_lt_one hne
    apply hnot
    simpa only [one_mul] using heq

/-- Theorem 1 (`\label{thmGaussLRD}`): under `AssumptionFLRD`, normalized partial sums converge in
finite-dimensional distributions to $\kappa_+ B_{H_1^+, H_2^+}$ for $\gamma > \gamma_0$, to
$\kappa_- B_{H_1^-, H_2^-}$ for $0 < \gamma < \gamma_0$, and to $V_{0, 1/\rho}$ at
$\gamma = \gamma_0 = \upsilon_1 / \upsilon_2$, and $X$ exhibits scaling transition at $\gamma_0$. -/
theorem thmGaussLRD {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (X : LinearRandomField2D P) {v₁ v₂ : ℝ} {L : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L X.f) :
    let hHp1_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHp1_pos_half_lt hF.v₁_pos).le
    let hHp1_1 := lrdHp1_le_one v₁
    let hHp2_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHp2_ge_half (v₁ := v₁) hF.v₂_pos)
    let hHp2_1 := (lrdHp2_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one).le
    let hHm1_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHm1_ge_half (v₂ := v₂) hF.v₁_pos)
    let hHm1_1 := (lrdHm1_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one).le
    let hHm2_0 := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (lrdHm2_pos_half_lt hF.v₂_pos).le
    let hHm2_1 := lrdHm2_le_one v₂
    (∀ gamma : ℝ, v₁ / v₂ < gamma →
      IsNontrivialRF (fun x ω ↦ Real.sqrt (lrdKappaPlusSq v₁ v₂ gamma L) * ω x)
        (fractionalBrownianSheetLaw hHp1_0 hHp1_1 hHp2_0 hHp2_1) ∧
      TendstoFDD
        (fun lam x ω ↦ (lrdNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
        (fun x ω ↦ Real.sqrt (lrdKappaPlusSq v₁ v₂ gamma L) * ω x)
        (fractionalBrownianSheetLaw hHp1_0 hHp1_1 hHp2_0 hHp2_1)) ∧
    (∀ gamma : ℝ, 0 < gamma → gamma < v₁ / v₂ →
      IsNontrivialRF (fun x ω ↦ Real.sqrt (lrdKappaMinusSq v₁ v₂ gamma L) * ω x)
        (fractionalBrownianSheetLaw hHm1_0 hHm1_1 hHm2_0 hHm2_1) ∧
      TendstoFDD
        (fun lam x ω ↦ (lrdNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω) P
        (fun x ω ↦ Real.sqrt (lrdKappaMinusSq v₁ v₂ gamma L) * ω x)
        (fractionalBrownianSheetLaw hHm1_0 hHm1_1 hHm2_0 hHm2_1)) ∧
    (IsNontrivialRF (fun x ω ↦ ω x)
      (spectralGaussianLaw (lrdSpectralWeight_nonneg hF)
        (integrable_lrdSpectralWeight_sinc_bound hF)) ∧
      TendstoFDD
        (fun lam x ω ↦ (lrdNorm v₁ v₂ (v₁ / v₂) lam)⁻¹ *
          partialSum X.X lam (v₁ / v₂) x ω)
        P (fun x ω ↦ ω x)
        (spectralGaussianLaw (lrdSpectralWeight_nonneg hF)
          (integrable_lrdSpectralWeight_sinc_bound hF))) ∧
    ExhibitsScalingTransition P X.X := by
  intro hHp1_0 hHp1_1 hHp2_0 hHp2_1 hHm1_0 hHm1_1 hHm2_0 hHm2_1
  refine ⟨fun gamma hgt ↦ ⟨isNontrivialRF_smul_fbs hHp1_0 hHp1_1 hHp2_0 hHp2_1
      (Real.sqrt_pos.mpr (lrdKappaPlusSq_pos hF hgt)),
      tendstoFDD_of_FLRD_gt X hF hgt⟩,
    fun gamma hpos hlt ↦ ⟨isNontrivialRF_smul_fbs hHm1_0 hHm1_1 hHm2_0 hHm2_1
      (Real.sqrt_pos.mpr (lrdKappaMinusSq_pos hF hpos hlt)),
      tendstoFDD_of_FLRD_lt X hF hpos hlt⟩,
    ⟨isNontrivialRF_spectralGaussianLaw _ _ fun u hu ↦ by
      rw [lrdSpectralWeight_def]
      have hu_ne : u ≠ (0, 0) := fun h0 ↦ hu.1.1.ne' (congrArg Prod.fst h0)
      exact div_pos (hF.pos_L u hu_ne) (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu_ne),
    tendstoFDD_of_FLRD_eq X hF⟩,
    exhibitsScalingTransition_of_FLRD X hF⟩

end LRDScalingLimits

end Papers.arxiv_2301_02015
