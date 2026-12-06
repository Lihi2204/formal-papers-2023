
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongci Hang, Xiang Li, Dunyan Yan, "Mixed
   radial-angular bounds for Hardy-type operators on Heisenberg groups", arXiv:2304.11792,
   https://arxiv.org/abs/2304.11792. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HeisenbergHeat.KoranyiMixedLp

import Papers.arxiv_2304_11792.Operators
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Radial Minkowski Scaling and Extremizer Family for Hardy-Type Operators

This module develops two shared analytic engines used across all four sharp bound theorems in
`arXiv:2304.11792v1`:

1. **Radial Minkowski scaling bound** (`radialKernel_mixedLp_bound`): combining the Korányi
   spherical-mean contraction $\|M_{\mathrm{S}} f\|_{L^p_{|x|_h} L^{\bar p_1}_\theta} \le
   \|f\|_{L^p_{|x|_h} L^{\bar p_1}_\theta}$ with Minkowski's integral inequality
   (`TauCeti.lintegral_Lp_lintegral_le`) in $L^p((0, \infty), r^{2n+1}\,dr)$ and dilation scaling
   $r \mapsto \lambda(y) r$ yields the sharp upper bound
   $$\|T f\|_{L^p_{|x|_h} L^{\bar p_2}_\theta} \le
     |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}
     \left(\int_Y K(y)\,\lambda(y)^{-Q/p}\,d\nu(y)\right)
     \|f\|_{L^p_{|x|_h} L^{\bar p_1}_\theta}.$$
2. **Extremizer family $f_\varepsilon$** (`extremizerProfile`, `extremizerFn`):
   for $0 < p < \infty$, $\varepsilon > 0$, and $1 \le \bar p < \infty$, the radial profile
   $f_\varepsilon(\eta) = \mathbf{1}_{(1, \infty)}(|\eta|_{\mathbf{H}_n})\,
   |\eta|_{\mathbf{H}_n}^{-(Q/p + \varepsilon)}$ satisfies
   $$\|f_\varepsilon\|_{L^p_{|x|_h} L^{\bar p}_\theta}
     = |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p} (p\varepsilon)^{-1/p} > 0,$$
   and its truncated tail norm over $r > \varepsilon^{-1}$ equals
   $\varepsilon^\varepsilon |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p} (p\varepsilon)^{-1/p}$.

## Main declarations

* `Papers.arxiv_2304_11792.radialKernel_mixedLp_bound`.
* `Papers.arxiv_2304_11792.extremizerProfile`, `Papers.arxiv_2304_11792.extremizerFn`,
  `Papers.arxiv_2304_11792.memKoranyiMixedLp_extremizerFn`,
  `Papers.arxiv_2304_11792.koranyiMixedLpNorm_extremizerFn`,
  `Papers.arxiv_2304_11792.koranyiMixedLpNorm_extremizerFn_ne_zero`,
  `Papers.arxiv_2304_11792.tailRadialNorm_rpow`.

## Source correspondence

* `main.tex` (`arXiv:2304.11792v1`):
  * Rotation + Minkowski reduction (`main.tex:205-243`, `303-328`):
    `radialKernel_mixedLp_bound`.
  * Extremizer family $f_\varepsilon$ (`main.tex:244-276`, `337-373`):
    `extremizerProfile`, `extremizerFn`, `memKoranyiMixedLp_extremizerFn`,
    `koranyiMixedLpNorm_extremizerFn`, `tailRadialNorm_rpow`.
-/

public section

open Filter Function HeisenbergGroupN MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_11792

/-! ### 1. Radial Minkowski Integral Scaling Bound -/

section RadialMinkowski

private lemma eLpNorm_comp_mul_volumeIoiPow (n : ℕ) {g : ℝ → ℝ}
    (hg : Measurable g) {c : ℝ} (hc : 0 < c) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ g (c * (r : ℝ))) (ENNReal.ofReal p)
        (Measure.volumeIoiPow (2 * n + 1)) =
      ENNReal.ofReal (c ^ (-((2 * n + 2 : ℝ) / p))) *
        eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ g (r : ℝ)) (ENNReal.ofReal p)
          (Measure.volumeIoiPow (2 * n + 1)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans_le hp).le
  have hcomp_meas : AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ g (c * (r : ℝ)))
      (Measure.volumeIoiPow (2 * n + 1)) :=
    (hg.comp (measurable_const.mul measurable_subtype_coe)).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ g (r : ℝ))
      (Measure.volumeIoiPow (2 * n + 1)) :=
    (hg.comp measurable_subtype_coe).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hcomp_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg_meas, htoReal,
    TauCeti.lintegral_volumeIoiPow (2 * n + 1) fun r : ℝ ↦ ‖g (c * r)‖ₑ ^ p,
    TauCeti.lintegral_volumeIoiPow (2 * n + 1) fun r : ℝ ↦ ‖g r‖ₑ ^ p]
  have hsub := TauCeti.setLIntegral_comp_mul_left_mul_rpow (fun r : ℝ ↦ ‖g r‖ₑ ^ p) hc
    (S := Set.Ioi (0 : ℝ)) (T := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    (fun s ↦ (mul_pos_iff_of_pos_left hc).symm) Set.Ioi_subset_Ici_self (2 * n + 1 : ℝ)
  have hcongr1 : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (2 * n + 1)) * ‖g (c * r)‖ₑ ^ p =
        ‖g (c * r)‖ₑ ^ p * ENNReal.ofReal (r ^ (2 * n + 1 : ℝ)) := fun r _ ↦ by
    rw [← Real.rpow_natCast r (2 * n + 1), mul_comm]; push_cast; rfl
  have hcongr2 : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (2 * n + 1)) * ‖g r‖ₑ ^ p =
        ‖g r‖ₑ ^ p * ENNReal.ofReal (r ^ (2 * n + 1 : ℝ)) := fun r _ ↦ by
    rw [← Real.rpow_natCast r (2 * n + 1), mul_comm]; push_cast; rfl
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr1,
    setLIntegral_congr_fun measurableSet_Ioi hcongr2, hsub,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr (zero_lt_one.trans_le hp).le),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc _), ← Real.rpow_mul hc.le]
  congr 3
  ring

private lemma radialKernel_eLpNorm_volumeIoiPow_le {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν]
    {p : ℝ} (hp : 1 ≤ p)
    {K lam : Y → ℝ} (hK_meas : Measurable K) (hK_nonneg : ∀ y, 0 ≤ K y)
    (hlam_meas : Measurable lam) (hlam_pos : ∀ y, 0 < lam y)
    (hK_int : Integrable (fun y ↦ K y * lam y ^ (-((2 * n + 2 : ℝ) / p))) ν)
    {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀) :
    eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ ∫ y, K y * |g₀ (lam y * (r : ℝ))| ∂ν)
        (ENNReal.ofReal p) (Measure.volumeIoiPow (2 * n + 1)) ≤
      ENNReal.ofReal (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
        eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (r : ℝ)) (ENNReal.ofReal p)
          (Measure.volumeIoiPow (2 * n + 1)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  let F : Set.Ioi (0 : ℝ) → Y → ℝ≥0∞ := fun r y ↦
    ENNReal.ofReal (K y) * ‖g₀ (lam y * (r : ℝ))‖ₑ
  have hF_meas : Measurable (uncurry F) := by
    have h1 : Measurable (fun q : Set.Ioi (0 : ℝ) × Y ↦ ENNReal.ofReal (K q.2)) :=
      (hK_meas.comp measurable_snd).ennreal_ofReal
    have h2 : Measurable (fun q : Set.Ioi (0 : ℝ) × Y ↦ ‖g₀ (lam q.2 * (q.1 : ℝ))‖ₑ) :=
      (hg₀_meas.comp ((hlam_meas.comp measurable_snd).mul
        (measurable_subtype_coe.comp measurable_fst))).eNorm
    exact h1.mul h2
  have hLHS_meas : AEStronglyMeasurable
      (fun r : Set.Ioi (0 : ℝ) ↦ ∫ y, K y * |g₀ (lam y * (r : ℝ))| ∂ν)
      (Measure.volumeIoiPow (2 * n + 1)) := by
    have hjoint : Measurable (fun q : Set.Ioi (0 : ℝ) × Y ↦ K q.2 * |g₀ (lam q.2 * (q.1 : ℝ))|) :=
      (hK_meas.comp measurable_snd).mul
        ((hg₀_meas.comp ((hlam_meas.comp measurable_snd).mul
          (measurable_subtype_coe.comp measurable_fst))).norm)
    exact hjoint.aestronglyMeasurable.integral_prod_right'
  have hpt_le : ∀ r : Set.Ioi (0 : ℝ),
      ‖∫ y, K y * |g₀ (lam y * (r : ℝ))| ∂ν‖ₑ ≤ ∫⁻ y, F r y ∂ν := fun r ↦ by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hK_nonneg y), abs_abs,
      ENNReal.ofReal_mul (hK_nonneg y), ← Real.eNorm_eq_ofReal_abs]
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := Measure.volumeIoiPow (2 * n + 1))
    (ν := ν) hF_meas.aemeasurable hp
  have hrhs_eq : (∫⁻ y, (∫⁻ r : Set.Ioi (0 : ℝ), F r y ^ p
      ∂(Measure.volumeIoiPow (2 * n + 1))) ^ (1 / p) ∂ν) =
      ENNReal.ofReal (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
        eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (r : ℝ)) (ENNReal.ofReal p)
          (Measure.volumeIoiPow (2 * n + 1)) := by
    have hinner : ∀ y : Y,
        (∫⁻ r : Set.Ioi (0 : ℝ), F r y ^ p ∂(Measure.volumeIoiPow (2 * n + 1))) ^ (1 / p) =
          ENNReal.ofReal (K y * lam y ^ (-((2 * n + 2 : ℝ) / p))) *
            eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (r : ℝ)) (ENNReal.ofReal p)
              (Measure.volumeIoiPow (2 * n + 1)) := fun y ↦ by
      have hpow : (fun r : Set.Ioi (0 : ℝ) ↦ F r y ^ p) =
          fun r : Set.Ioi (0 : ℝ) ↦
            ENNReal.ofReal (K y) ^ p * ‖g₀ (lam y * (r : ℝ))‖ₑ ^ p := by
        ext r; exact ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
      have hgm : Measurable (fun r : Set.Ioi (0 : ℝ) ↦ ‖g₀ (lam y * (r : ℝ))‖ₑ ^ p) :=
        ((hg₀_meas.comp (measurable_const.mul measurable_subtype_coe)).eNorm).pow_const p
      have hgm_aem : AEStronglyMeasurable
          (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (lam y * (r : ℝ)))
          (Measure.volumeIoiPow (2 * n + 1)) :=
        (hg₀_meas.comp (measurable_const.mul measurable_subtype_coe)).aestronglyMeasurable
      have hgm_norm :
          (∫⁻ r : Set.Ioi (0 : ℝ), ‖g₀ (lam y * (r : ℝ))‖ₑ ^ p
            ∂(Measure.volumeIoiPow (2 * n + 1))) ^ (1 / p) =
            eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (lam y * (r : ℝ))) (ENNReal.ofReal p)
              (Measure.volumeIoiPow (2 * n + 1)) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hgm_aem, htoReal]
      rw [hpow,
        lintegral_const_mul (ENNReal.ofReal (K y) ^ p) hgm,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
        hgm_norm,
        eLpNorm_comp_mul_volumeIoiPow n hg₀_meas (hlam_pos y) hp,
        ← mul_assoc, ← ENNReal.ofReal_mul (hK_nonneg y)]
    simp_rw [hinner]
    have hKm : Measurable (fun y : Y ↦ ENNReal.ofReal (K y * lam y ^ (-((2 * n + 2 : ℝ) / p)))) :=
      (hK_meas.mul (hlam_meas.pow_const _)).ennreal_ofReal
    rw [lintegral_mul_const
        (eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (r : ℝ)) (ENNReal.ofReal p)
          (Measure.volumeIoiPow (2 * n + 1))) hKm,
      ← ofReal_integral_eq_lintegral_ofReal hK_int (ae_of_all _ fun y ↦
        mul_nonneg (hK_nonneg y) (Real.rpow_nonneg (hlam_pos y).le _))]
  have hF_int_meas : AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ ∫⁻ y, F r y ∂ν)
      (Measure.volumeIoiPow (2 * n + 1)) :=
    hF_meas.lintegral_prod_right'.aemeasurable.aestronglyMeasurable
  calc eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ ∫ y, K y * |g₀ (lam y * (r : ℝ))| ∂ν)
        (ENNReal.ofReal p) (Measure.volumeIoiPow (2 * n + 1))
      ≤ eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ ∫⁻ y, F r y ∂ν)
          (ENNReal.ofReal p) (Measure.volumeIoiPow (2 * n + 1)) :=
        eLpNorm_mono_eNorm hLHS_meas hpt_le
    _ = (∫⁻ r : Set.Ioi (0 : ℝ), (∫⁻ y, F r y ∂ν) ^ p
          ∂(Measure.volumeIoiPow (2 * n + 1))) ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hF_int_meas, htoReal]
        simp only [eNorm_eq_self]
    _ ≤ ∫⁻ y, (∫⁻ r : Set.Ioi (0 : ℝ), F r y ^ p
          ∂(Measure.volumeIoiPow (2 * n + 1))) ^ (1 / p) ∂ν := hmink
    _ = ENNReal.ofReal (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
          eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (r : ℝ)) (ENNReal.ofReal p)
            (Measure.volumeIoiPow (2 * n + 1)) := hrhs_eq

/-- **Unified radial Minkowski scaling bound**: if $T$ agrees on $f$ with its action on the
Korányi spherical mean $M_{\mathrm{S}} \tilde{f}$ of a measurable representative $\tilde{f}$ and
is pointwise dominated on radial profiles by
$\int_Y K(y)\,|g_0(\lambda(y)|\eta|_{\mathbf{H}_n})|\,d\nu(y)$,
then $T f \in L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)$ and
$$\|T f\|_{L^p_{|x|_h} L^{\bar p_2}_\theta} \le
  |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}
  \left(\int_Y K(y)\,\lambda(y)^{-Q/p}\,d\nu(y)\right)
  \|f\|_{L^p_{|x|_h} L^{\bar p_1}_\theta}.$$ -/
theorem radialKernel_mixedLp_bound {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν]
    {p pBar₁ pBar₂ : ℝ} (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hpBar₂ : 1 ≤ pBar₂)
    {K lam : Y → ℝ} (hK_meas : Measurable K) (hK_nonneg : ∀ y, 0 ≤ K y)
    (hlam_meas : Measurable lam) (hlam_pos : ∀ y, 0 < lam y)
    (hK_int : Integrable (fun y ↦ K y * lam y ^ (-((2 * n + 2 : ℝ) / p))) ν)
    {T : (HeisenbergGroupN n → ℂ) → (HeisenbergGroupN n → ℂ)}
    {f : HeisenbergGroupN n → ℂ}
    (hf : MemKoranyiMixedLp f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁))
    (hTf_meas : AEStronglyMeasurable (T f) (volume : Measure (HeisenbergGroupN n)))
    (hrot : ∀ fm : HeisenbergGroupN n → ℂ, Measurable fm → f =ᵐ[volume] fm →
      T (koranyiSphericalMean fm) = T f)
    (hdom : ∀ (g₀ : ℝ → ℂ) (η : HeisenbergGroupN n),
      Measurable g₀ →
      ‖T (fun ζ ↦ g₀ (koranyiNorm ζ)) η‖ ≤
        ∫ y, K y * ‖g₀ (lam y * koranyiNorm η)‖ ∂ν) :
    MemKoranyiMixedLp (T f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ∧
    koranyiMixedLpNorm (T f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ≤
      koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
        koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ge1 : 1 ≤ p := hp.le
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hpBar₂_pos : 0 < pBar₂ := zero_lt_one.trans_le hpBar₂
  have hpBar₁_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal pBar₁ := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpBar₁
  have hpBar₁_ne0 : ENNReal.ofReal pBar₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₁_pos).ne'
  have hpBar₂_ne0 : ENNReal.ofReal pBar₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₂_pos).ne'
  let fm : HeisenbergGroupN n → ℂ := hf.aestronglyMeasurable.mk f
  have hfm_meas : Measurable fm := hf.aestronglyMeasurable.measurable_mk
  have hfm_ae : f =ᵐ[volume] fm := hf.aestronglyMeasurable.ae_eq_mk
  let g₀ : ℝ → ℂ := fun r ↦ (koranyiSphereArea n)⁻¹ •
    ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
      fm (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n
  have hg₀_meas : Measurable g₀ := by
    have hjoint : Measurable (fun q : ℝ × Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
        fm (dilation q.1 (q.2 : HeisenbergGroupN n))) :=
      hfm_meas.comp (continuous_dilation_prod.measurable.comp
        (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)))
    exact (hjoint.stronglyMeasurable.integral_prod_right'
      (ν := koranyiSurfaceMeasure n)).measurable.const_smul ((koranyiSphereArea n)⁻¹ : ℝ)
  have hg_eq : koranyiSphericalMean fm = fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η) := by
    ext η; simp [koranyiSphericalMean_def, g₀]
  have hTf_eq : T f = T (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η)) := by
    rw [← hrot fm hfm_meas hfm_ae, hg_eq]
  let H₀ : ℝ → ℝ := fun r ↦ ∫ y, K y * ‖g₀ (lam y * r)‖ ∂ν
  have hH₀_meas : Measurable H₀ := by
    have hjoint : Measurable (fun q : ℝ × Y ↦ K q.2 * ‖g₀ (lam q.2 * q.1)‖) :=
      (hK_meas.comp measurable_snd).mul
        ((hg₀_meas.comp ((hlam_meas.comp measurable_snd).mul measurable_fst)).norm)
    exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
  have hdom_norm : ∀ η : HeisenbergGroupN n, ‖T f η‖ ≤ ‖H₀ (koranyiNorm η)‖ := fun η ↦ by
    rw [hTf_eq, Real.norm_eq_abs]
    exact (hdom g₀ η hg₀_meas).trans (le_abs_self _)
  have he_le : eKoranyiMixedLpNorm (T f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ≤
      (koranyiSurfaceMeasure n Set.univ) ^ ((ENNReal.ofReal pBar₂)⁻¹).toReal *
        (ENNReal.ofReal (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
          eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (r : ℝ)) (ENNReal.ofReal p)
            (Measure.volumeIoiPow (2 * n + 1))) := by
    calc eKoranyiMixedLpNorm (T f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂)
        ≤ eKoranyiMixedLpNorm (fun η : HeisenbergGroupN n ↦ H₀ (koranyiNorm η))
            (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) :=
          eKoranyiMixedLpNorm_mono_ae hTf_meas (ae_of_all _ hdom_norm) _ _
      _ = (koranyiSurfaceMeasure n Set.univ) ^ ((ENNReal.ofReal pBar₂)⁻¹).toReal *
            eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ H₀ (r : ℝ)) (ENNReal.ofReal p)
              (Measure.volumeIoiPow (2 * n + 1)) :=
          eKoranyiMixedLpNorm_comp_koranyiNorm
            (hH₀_meas.comp measurable_subtype_coe).aestronglyMeasurable
            (ENNReal.ofReal p) hpBar₂_ne0
      _ ≤ _ := by
          gcongr
          have hbound := radialKernel_eLpNorm_volumeIoiPow_le hp_ge1 hK_meas hK_nonneg
            hlam_meas hlam_pos hK_int hg₀_meas.norm
          have hH₀_eq : (fun r : Set.Ioi (0 : ℝ) ↦
              ∫ y, K y * |‖g₀ (lam y * (r : ℝ))‖| ∂ν) =
              fun r : Set.Ioi (0 : ℝ) ↦ H₀ (r : ℝ) := by
            ext r; simp [H₀]
          rw [hH₀_eq, eLpNorm_norm] at hbound
          · exact hbound
          · exact (hg₀_meas.comp measurable_subtype_coe).aestronglyMeasurable
  have hcongr_fm := eKoranyiMixedLpNorm_congr_ae hfm_ae (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)
  have hg_mixed : (koranyiSurfaceMeasure n Set.univ) ^ ((ENNReal.ofReal pBar₁)⁻¹).toReal *
      eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (r : ℝ)) (ENNReal.ofReal p)
        (Measure.volumeIoiPow (2 * n + 1)) ≤
      eKoranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by
    rw [← eKoranyiMixedLpNorm_comp_koranyiNorm
          (hg₀_meas.comp measurable_subtype_coe).aestronglyMeasurable
          (ENNReal.ofReal p) hpBar₁_ne0,
        ← hg_eq, hcongr_fm]
    exact eKoranyiMixedLpNorm_koranyiSphericalMean_le hfm_meas.aestronglyMeasurable _ hpBar₁_ge1
  have hsurf_split : (koranyiSurfaceMeasure n Set.univ) ^ ((ENNReal.ofReal pBar₂)⁻¹).toReal =
      (koranyiSurfaceMeasure n Set.univ) ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        (koranyiSurfaceMeasure n Set.univ) ^ ((ENNReal.ofReal pBar₁)⁻¹).toReal := by
    have h1 : ((ENNReal.ofReal pBar₁)⁻¹).toReal = pBar₁⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpBar₁_pos.le]
    have h2 : ((ENNReal.ofReal pBar₂)⁻¹).toReal = pBar₂⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpBar₂_pos.le]
    rw [h1, h2, ← ENNReal.rpow_add _ _ (koranyiSurfaceMeasure_pos n).ne'
      (measure_ne_top (koranyiSurfaceMeasure n) Set.univ), sub_add_cancel]
  have he_final : eKoranyiMixedLpNorm (T f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ≤
      (koranyiSurfaceMeasure n Set.univ) ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        ENNReal.ofReal (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
        eKoranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by
    calc eKoranyiMixedLpNorm (T f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂)
        ≤ (koranyiSurfaceMeasure n Set.univ) ^ ((ENNReal.ofReal pBar₂)⁻¹).toReal *
            (ENNReal.ofReal (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
              eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (r : ℝ)) (ENNReal.ofReal p)
                (Measure.volumeIoiPow (2 * n + 1))) := he_le
      _ = (koranyiSurfaceMeasure n Set.univ) ^ (pBar₂⁻¹ - pBar₁⁻¹) *
            ENNReal.ofReal (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
            ((koranyiSurfaceMeasure n Set.univ) ^ ((ENNReal.ofReal pBar₁)⁻¹).toReal *
              eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (r : ℝ)) (ENNReal.ofReal p)
                (Measure.volumeIoiPow (2 * n + 1))) := by
          rw [hsurf_split]; ring
      _ ≤ (koranyiSurfaceMeasure n Set.univ) ^ (pBar₂⁻¹ - pBar₁⁻¹) *
            ENNReal.ofReal (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
            eKoranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by
          gcongr
  have hsurf_ne : (koranyiSurfaceMeasure n Set.univ) ^ (pBar₂⁻¹ - pBar₁⁻¹) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg' (koranyiSurfaceMeasure_pos n)
      (measure_ne_top (koranyiSurfaceMeasure n) Set.univ)
  have hmem_Tf : MemKoranyiMixedLp (T f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := by
    rw [memKoranyiMixedLp_iff]
    refine ⟨hTf_meas, he_final.trans_lt ?_⟩
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hsurf_ne.lt_top ENNReal.ofReal_lt_top)
      hf.eKoranyiMixedLpNorm_lt_top
  refine ⟨hmem_Tf, ?_⟩
  rw [koranyiMixedLpNorm_def, koranyiMixedLpNorm_def]
  have hint_nonneg : 0 ≤ ∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν :=
    integral_nonneg fun y ↦ mul_nonneg (hK_nonneg y) (Real.rpow_nonneg (hlam_pos y).le _)
  calc (eKoranyiMixedLpNorm (T f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂)).toReal
      ≤ ((koranyiSurfaceMeasure n Set.univ) ^ (pBar₂⁻¹ - pBar₁⁻¹) *
          ENNReal.ofReal (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
          eKoranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top hsurf_ne ENNReal.ofReal_ne_top)
            hf.eKoranyiMixedLpNorm_ne_top)
          he_final
    _ = koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
          (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
          (eKoranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
          ← Measure.real, ← koranyiSphereArea_def, ENNReal.toReal_ofReal hint_nonneg]

end RadialMinkowski

/-! ### 2. Extremizer Family $f_\varepsilon$ and Tail-Norm Identities -/

section ExtremizerFamily

/-- Radial extremizer profile
$$\varphi_\varepsilon(r) := \mathbf{1}_{(1, \infty)}(r)\,r^{-(Q/p + \varepsilon)}.$$ -/
@[expose] noncomputable def extremizerProfile (n : ℕ) (p ε : ℝ) (r : ℝ) : ℝ :=
  Set.indicator (Set.Ioi (1 : ℝ)) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p + ε))) r

/-- Definitional unfolding of `extremizerProfile`. -/
theorem extremizerProfile_def (n : ℕ) (p ε r : ℝ) :
    extremizerProfile n p ε r =
      Set.indicator (Set.Ioi (1 : ℝ)) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p + ε))) r := rfl

/-- Radial extremizer function on `HeisenbergGroupN n`:
$$f_\varepsilon(\eta) := \mathbf{1}_{(1, \infty)}(|\eta|_{\mathbf{H}_n})\,
  |\eta|_{\mathbf{H}_n}^{-(Q/p + \varepsilon)}.$$ -/
@[expose] noncomputable def extremizerFn (n : ℕ) (p ε : ℝ) (η : HeisenbergGroupN n) : ℝ :=
  extremizerProfile n p ε (koranyiNorm η)

/-- Definitional unfolding of `extremizerFn`. -/
theorem extremizerFn_def (n : ℕ) (p ε : ℝ) (η : HeisenbergGroupN n) :
    extremizerFn n p ε η = extremizerProfile n p ε (koranyiNorm η) := rfl

theorem measurable_extremizerProfile (n : ℕ) (p ε : ℝ) :
    Measurable (extremizerProfile n p ε) :=
  (measurable_id.pow_const _).indicator measurableSet_Ioi

theorem measurable_extremizerFn (n : ℕ) (p ε : ℝ) :
    Measurable (extremizerFn n p ε) :=
  (measurable_extremizerProfile n p ε).comp measurable_koranyiNorm

/-- Exact $L^p((0, \infty), r^{2n+1}\,dr)$ norm of the tail power
$r \mapsto \mathbf{1}_{(R, \infty)}(r)\,r^{-(Q/p + \varepsilon)}$ for any $R > 0$. -/
theorem eLpNorm_indicator_Ioi_rpow_volumeIoiPow (n : ℕ) {p ε R : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (hR : 0 < R) :
    eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦
        Set.indicator (Set.Ioi R) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p + ε))) (r : ℝ))
      (ENNReal.ofReal p) (Measure.volumeIoiPow (2 * n + 1)) =
      ENNReal.ofReal (R ^ (-ε) * (p * ε) ^ (-(1 / p))) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hmeas : AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦
      Set.indicator (Set.Ioi R) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p + ε))) (r : ℝ))
      (Measure.volumeIoiPow (2 * n + 1)) :=
    (((measurable_id.pow_const _).indicator measurableSet_Ioi).comp
      measurable_subtype_coe).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas, htoReal,
    TauCeti.lintegral_volumeIoiPow (2 * n + 1) fun r : ℝ ↦
      ‖Set.indicator (Set.Ioi R) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p + ε))) r‖ₑ ^ p]
  have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (2 * n + 1)) *
        ‖Set.indicator (Set.Ioi R) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p + ε))) r‖ₑ ^ p =
      (Set.Ioi R).indicator (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-1 - p * ε))) r := by
    intro r hr
    by_cases hRr : R < r
    · have hm : r ∈ Set.Ioi R := hRr
      have hrpos : 0 < r := hr
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (Real.rpow_pos_of_pos hrpos _),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hrpos _),
        ← Real.rpow_mul hrpos.le, ← ENNReal.ofReal_mul (pow_nonneg hrpos.le _),
        ← Real.rpow_natCast r (2 * n + 1), ← Real.rpow_add hrpos]
      congr 2
      have hp_ne : p ≠ 0 := hp.ne'
      push_cast
      field_simp [hp_ne]
      ring
    · have hm : r ∉ Set.Ioi R := hRr
      simp [hm, ENNReal.zero_rpow_of_pos hp]
  have hden : -R ^ (-1 - p * ε + 1) / (-1 - p * ε + 1) = R ^ (-p * ε) / (p * ε) := by
    have h1 : -1 - p * ε + 1 = -(p * ε) := by ring
    rw [h1, neg_div_neg_eq]
    congr 2
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, setLIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi hR.le),
    TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith [mul_pos hp hε]) hR,
    hden, ENNReal.ofReal_rpow_of_pos (div_pos (Real.rpow_pos_of_pos hR _) (mul_pos hp hε))]
  congr 1
  have hp_ne : p ≠ 0 := hp.ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hR.le _) (inv_nonneg.mpr (by positivity)),
    ← Real.rpow_mul hR.le, ← Real.rpow_neg_one (p * ε), ← Real.rpow_mul (by positivity)]
  congr 1
  · congr 1
    field_simp [hp_ne]
  · congr 1
    ring

/-- Membership $f_\varepsilon \in L^p_{|x|_h} L^{\bar p}_\theta(\mathbf{H}_n)$ for all
$p \in (0, \infty)$, $\varepsilon > 0$, and $\bar p \in [0, \infty]$. -/
theorem memKoranyiMixedLp_extremizerFn (n : ℕ) {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (pBar : ℝ≥0∞) :
    MemKoranyiMixedLp (extremizerFn n p ε) (ENNReal.ofReal p) pBar := by
  refine memKoranyiMixedLp_radial_of_memLp (measurable_extremizerProfile n p ε) ?_
  change eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦
      Set.indicator (Set.Ioi (1 : ℝ)) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p + ε))) (r : ℝ))
    (ENNReal.ofReal p) (Measure.volumeIoiPow (2 * n + 1)) < ∞
  rw [eLpNorm_indicator_Ioi_rpow_volumeIoiPow n hp hε zero_lt_one]
  exact ENNReal.ofReal_lt_top

/-- Exact mixed radial–angular norm of $f_\varepsilon$:
$$\|f_\varepsilon\|_{L^p_{|x|_h} L^{\bar p}_\theta(\mathbf{H}_n)}
  = |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p} (p\varepsilon)^{-1/p}.$$ -/
theorem koranyiMixedLpNorm_extremizerFn (n : ℕ) {p ε pBar : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (hpBar : 0 < pBar) :
    koranyiMixedLpNorm (extremizerFn n p ε) (ENNReal.ofReal p) (ENNReal.ofReal pBar) =
      koranyiSphereArea n ^ pBar⁻¹ * (p * ε) ^ (-(1 / p)) := by
  have hpBar_ne : ENNReal.ofReal pBar ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar).ne'
  unfold extremizerFn
  rw [koranyiMixedLpNorm_comp_koranyiNorm
        ((measurable_extremizerProfile n p ε).comp measurable_subtype_coe).aestronglyMeasurable
        (ENNReal.ofReal p) hpBar_ne]
  unfold extremizerProfile
  rw [eLpNorm_indicator_Ioi_rpow_volumeIoiPow n hp hε zero_lt_one,
      ENNReal.toReal_ofReal (by positivity), Real.one_rpow, one_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hpBar.le]

/-- Non-vanishing of $\|f_\varepsilon\|_{L^p_{|x|_h} L^{\bar p}_\theta(\mathbf{H}_n)}$. -/
theorem koranyiMixedLpNorm_extremizerFn_ne_zero (n : ℕ) {p ε pBar : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (hpBar : 0 < pBar) :
    koranyiMixedLpNorm (extremizerFn n p ε) (ENNReal.ofReal p) (ENNReal.ofReal pBar) ≠ 0 := by
  rw [koranyiMixedLpNorm_extremizerFn n hp hε hpBar]
  exact mul_ne_zero (Real.rpow_pos_of_pos (koranyiSphereArea_pos n) _).ne'
    (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- Truncated tail mixed norm over $r > \varepsilon^{-1}$ (`main.tex:261-263`, `355-363`):
$$\|\mathbf{1}_{|\eta| > \varepsilon^{-1}}
    |\eta|^{-(Q/p + \varepsilon)}\|_{L^p_{|x|_h} L^{\bar p_2}_\theta}
  = |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1} \varepsilon^\varepsilon
    \|f_\varepsilon\|_{L^p_{|x|_h} L^{\bar p_1}_\theta}.$$ -/
theorem tailRadialNorm_rpow (n : ℕ) {p ε pBar₁ pBar₂ : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (hpBar₁ : 0 < pBar₁) (hpBar₂ : 0 < pBar₂) :
    koranyiMixedLpNorm
        (fun η : HeisenbergGroupN n ↦
          Set.indicator (Set.Ioi ε⁻¹) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p + ε)))
            (koranyiNorm η))
        (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) =
      koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) * (ε ^ ε) *
        koranyiMixedLpNorm (extremizerFn n p ε) (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by
  have hpBar₂_ne : ENNReal.ofReal pBar₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₂).ne'
  rw [koranyiMixedLpNorm_comp_koranyiNorm
        (φ := fun r ↦
          Set.indicator (Set.Ioi ε⁻¹) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p + ε))) r)
        (((measurable_id.pow_const _).indicator measurableSet_Ioi).comp
          measurable_subtype_coe).aestronglyMeasurable
        (ENNReal.ofReal p) hpBar₂_ne,
      eLpNorm_indicator_Ioi_rpow_volumeIoiPow n hp hε (inv_pos.mpr hε),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hpBar₂.le, koranyiMixedLpNorm_extremizerFn n hp hε hpBar₁,
      Real.inv_rpow hε.le, ← Real.rpow_neg hε.le, neg_neg,
      Real.rpow_sub (koranyiSphereArea_pos n)]
  field_simp [(Real.rpow_pos_of_pos (koranyiSphereArea_pos n) _).ne']

end ExtremizerFamily

end Papers.arxiv_2304_11792
