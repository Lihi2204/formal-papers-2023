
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

public import Papers.arxiv_2304_11792.Operators
public import Papers.arxiv_2304_11792.RadialKernelEngine

import Papers.arxiv_2304_11792.HardyBounds
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Sharp Mixed Radial–Angular Bounds for Weighted Hardy and Cesàro Operators on $\mathbf{H}_n$

This module formalizes Theorems 3 and 4 (`main.tex:287-374`)
of Hang–Li–Yan (`arXiv:2304.11792v1`), establishing the sharp mixed radial–angular operator norms
of the weighted Heisenberg Hardy operator $\mathcal{H}_{hw}$ and the weighted Heisenberg Cesàro
operator $\mathcal{H}^*_{hw}$ from $L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n)$ to
$L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)$.

## Main declarations

* `Papers.arxiv_2304_11792.weightedHardyOp_mixedLp_le`,
  `Papers.arxiv_2304_11792.weightedHardyOp_radial_mixedLp_le`,
  `Papers.arxiv_2304_11792.weightedHardyOp_extremizer_lower`,
  `Papers.arxiv_2304_11792.weightedHardyOp_sharp_bound`,
  `Papers.arxiv_2304_11792.weightedHardyOp_sharp_bound_gamma` (Theorem 3).
* `Papers.arxiv_2304_11792.weightedCesaroOp_mixedLp_le`,
  `Papers.arxiv_2304_11792.weightedCesaroOp_radial_mixedLp_le`,
  `Papers.arxiv_2304_11792.weightedCesaroOp_extremizer_lower`,
  `Papers.arxiv_2304_11792.weightedCesaroOp_sharp_bound`,
  `Papers.arxiv_2304_11792.weightedCesaroOp_sharp_bound_gamma` (Theorem 4).

## Source correspondence

* `main.tex` (`arXiv:2304.11792v1`, Section 3):
  * Theorem 3 (`main.tex:287-293`): `weightedHardyOp_mixedLp_le`,
    `weightedHardyOp_extremizer_lower`, `weightedHardyOp_sharp_bound`,
    `weightedHardyOp_sharp_bound_gamma`.
  * Theorem 4 (`main.tex:294-374`): `weightedCesaroOp_mixedLp_le`,
    `weightedCesaroOp_extremizer_lower`, `weightedCesaroOp_sharp_bound`,
    `weightedCesaroOp_sharp_bound_gamma`.

## Formalization notes

* In `main.tex:288` and `295`, Theorems 3 and 4 omit the angular exponent ordering hypothesis
  $\bar p_2 \le \bar p_1$ because `main.tex:305` falsely asserts that the mixed norm of
  $\mathcal{H}^*_{hw} f$ equals that of its spherical average for non-radial $f$. Since
  $\mathcal{H}_{hw}$ and $\mathcal{H}^*_{hw}$ act purely radially and preserve angular factors
  $u(\theta)$, they are unbounded when $\bar p_2 > \bar p_1$ (see
  `Papers/arxiv_2304_11792/ErrataCounterexamples.lean` and `README.md#formalization-notes`), while
  for
  $1 \le \bar p_2 \le \bar p_1 < \infty$ the exact norm formulas of Theorems 3 and 4 hold (and for
  radial inputs $f(\eta) = g_0(|\eta|_{\mathbf{H}_n})$ they hold for all $1 \le \bar p_1,
  \bar p_2 < \infty$).
* In `main.tex:288` and `295`, `$n \le 2$` is a typographical error for $n \ge 1$ (and the
  sphere-area forms hold for all $n \in \mathbb{N}$).
* In `main.tex:290, 297, 315, 325`, substituting $\Omega_Q^{\text{paper}} = 2\,\Omega_Q$ into
  $(Q\,\Omega_Q)^{1/\bar p_2 - 1/\bar p_1} = |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 -
  1/\bar p_1}$ yields $(2\,|\mathbf{S}_{\mathbf{H}_n}|)^{1/\bar p_2 - 1/\bar p_1}$,
  introducing an extra factor of $2^{1/\bar p_2 - 1/\bar p_1}$ multiplying
  $|\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}$.
-/

public section

open Filter Function HeisenbergGroupN MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_11792

/-! ### 1. Shared Weighted Dilation-Integral Engine and Dominated Convergence Limits -/

section SharedWeightedEngine

private lemma weightedIntegral_ae_eq_measurable {n : ℕ} {f : HeisenbergGroupN n → ℂ}
    (hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n)))
    {k : ℝ → ℝ} (hk : Measurable k) {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
    (hlam_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < lam t) :
    ((fun η : HeisenbergGroupN n ↦
        ∫ t in Set.Ioo (0 : ℝ) 1, k t • f (dilation (lam t) η)) =ᵐ[volume]
      fun η : HeisenbergGroupN n ↦
        ∫ t in Set.Ioo (0 : ℝ) 1, k t • hf.mk f (dilation (lam t) η)) ∧
    Measurable (fun η : HeisenbergGroupN n ↦
      ∫ t in Set.Ioo (0 : ℝ) 1, k t • hf.mk f (dilation (lam t) η)) := by
  let fm : HeisenbergGroupN n → ℂ := hf.mk f
  have hfm_meas : Measurable fm := hf.measurable_mk
  have hfm_ae : f =ᵐ[volume] fm := hf.ae_eq_mk
  have hg_m_meas : Measurable (fun η : HeisenbergGroupN n ↦
      ∫ t in Set.Ioo (0 : ℝ) 1, k t • fm (dilation (lam t) η)) := by
    have hjoint : Measurable (fun q : HeisenbergGroupN n × ℝ ↦
        k q.2 • fm (dilation (lam q.2) q.1)) :=
      (hk.comp measurable_snd).smul
        (hfm_meas.comp (continuous_dilation_prod.measurable.comp
          ((hlam_meas.comp measurable_snd).prodMk measurable_fst)))
    exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
  let N : Set (HeisenbergGroupN n) := toMeasurable volume { ζ | f ζ ≠ fm ζ }
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_zero : volume N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hfm_ae
  let S : Set (HeisenbergGroupN n × ℝ) := { q | dilation (lam q.2) q.1 ∈ N }
  have hS_meas : MeasurableSet S :=
    hN_meas.preimage (continuous_dilation_prod.measurable.comp
      ((hlam_meas.comp measurable_snd).prodMk measurable_fst))
  have : SigmaFinite (volume : Measure (HeisenbergGroupN n)) := by
    rw [volume_def]
    exact measurableEquivProd.symm.measurableEmbedding.sigmaFinite_map
  have hS_zero : ((volume : Measure (HeisenbergGroupN n)).prod
      (volume.restrict (Set.Ioo (0 : ℝ) 1))) S = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    have hae0 : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        (volume : Measure (HeisenbergGroupN n)) ((fun η ↦ (η, t)) ⁻¹' S) = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun t ht ↦ ?_
      have hsec : (fun η : HeisenbergGroupN n ↦ (η, t)) ⁻¹' S =
          (HomogeneousGroup.dilationHomeomorph (lam t) (hlam_pos t ht)) ⁻¹' N := by
        ext η
        simp [S, HomogeneousGroup.dilationHomeomorph_apply, homogeneousGroup_dilation_eq]
      rw [hsec]
      have hmap : Measure.map (HomogeneousGroup.dilationHomeomorph (lam t) (hlam_pos t ht))
          (volume : Measure (HeisenbergGroupN n)) =
          ENNReal.ofReal (lam t ^ (-(2 * n + 2 : ℝ))) • volume := by
        change Measure.map (fun η ↦ HomogeneousGroup.dilation (lam t) η) volume = _
        simp_rw [homogeneousGroup_dilation_eq]
        exact map_dilation_volume (hlam_pos t ht)
      have hpre := Measure.map_apply (μ := (volume : Measure (HeisenbergGroupN n)))
        (HomogeneousGroup.dilationHomeomorph (lam t) (hlam_pos t ht)).continuous.measurable hN_meas
      rw [hmap, smul_apply, hN_zero, smul_zero] at hpre
      exact hpre.symm
    rw [lintegral_congr_ae hae0, lintegral_zero]
  have hae_S : ∀ᵐ q ∂((volume : Measure (HeisenbergGroupN n)).prod
      (volume.restrict (Set.Ioo (0 : ℝ) 1))), q ∉ S :=
    ae_iff.mpr (by simpa [S] using hS_zero)
  refine ⟨?_, hg_m_meas⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hae_S] with η hη
  refine setIntegral_congr_ae measurableSet_Ioo
    (((ae_restrict_iff' measurableSet_Ioo).mp hη).mono ?_)
  intro t himp ht
  have hnot : f (dilation (lam t) η) = fm (dilation (lam t) η) := by
    by_contra hne
    exact himp ht (subset_toMeasurable volume { ζ | f ζ ≠ fm ζ } hne)
  rw [hnot]

private lemma measurable_eLpNorm_dilation_sphere {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    {fm : HeisenbergGroupN n → ℂ} (hfm_meas : Measurable fm)
    {lam : Y → ℝ} (hlam_meas : Measurable lam) (pBar : ℝ≥0∞) :
    Measurable (fun q : Set.Ioi (0 : ℝ) × Y ↦
      eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
        fm (dilation (lam q.2 * (q.1 : ℝ)) (ω : HeisenbergGroupN n)))
        pBar (koranyiSurfaceMeasure n)) := by
  have hjoint : Measurable
      (fun q : (Set.Ioi (0 : ℝ) × Y) × Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
        ‖fm (dilation (lam q.1.2 * (q.1.1 : ℝ)) (q.2 : HeisenbergGroupN n))‖ₑ) :=
    (hfm_meas.comp (continuous_dilation_prod.measurable.comp
      (((hlam_meas.comp (measurable_snd.comp measurable_fst)).mul
        (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_subtype_coe.comp measurable_snd)))).eNorm
  have h1 := hjoint.eLpNorm_prod_right (p := pBar) (ν := koranyiSurfaceMeasure n)
  convert h1 using 1
  ext q
  exact (eLpNorm_eNorm _ (hfm_meas.comp (continuous_dilation_prod.measurable.comp
    (measurable_const.prodMk measurable_subtype_coe))).aestronglyMeasurable).symm

private lemma eLpNorm_dilation_sphere_le {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν]
    {pBar : ℝ} (hpBar : 1 ≤ pBar)
    {K lam : Y → ℝ} (hK_meas : Measurable K) (hK_nonneg : ∀ y, 0 ≤ K y)
    (hlam_meas : Measurable lam)
    {fm : HeisenbergGroupN n → ℂ} (hfm_meas : Measurable fm)
    {H : HeisenbergGroupN n → ℝ} (hH_meas : Measurable H)
    (hH_eq : ∀ η : HeisenbergGroupN n, H η = ∫ y, K y * ‖fm (dilation (lam y) η)‖ ∂ν)
    (r : Set.Ioi (0 : ℝ)) :
    eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
      koranyiPolarPullback H (ω, r)) (ENNReal.ofReal pBar) (koranyiSurfaceMeasure n) ≤
    ∫⁻ y, ENNReal.ofReal (K y) *
      eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
        fm (dilation (lam y * (r : ℝ)) (ω : HeisenbergGroupN n)))
        (ENNReal.ofReal pBar) (koranyiSurfaceMeasure n) ∂ν := by
  have hpBar_pos : 0 < pBar := zero_lt_one.trans_le hpBar
  have hpBar0 : ENNReal.ofReal pBar ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar_pos).ne'
  have hpBartop : ENNReal.ofReal pBar ≠ ∞ := ENNReal.ofReal_ne_top
  have hpBar_toReal : (ENNReal.ofReal pBar).toReal = pBar := ENNReal.toReal_ofReal hpBar_pos.le
  let F₁ : Metric.sphere (1 : HeisenbergGroupN n) 1 → Y → ℝ≥0∞ := fun ω y ↦
    ENNReal.ofReal (K y) * ‖fm (dilation (lam y * (r : ℝ)) (ω : HeisenbergGroupN n))‖ₑ
  have hF₁_meas : Measurable (uncurry F₁) := by
    have h1 : Measurable (fun q : Metric.sphere (1 : HeisenbergGroupN n) 1 × Y ↦
        ENNReal.ofReal (K q.2)) :=
      (hK_meas.comp measurable_snd).ennreal_ofReal
    have h2 : Measurable (fun q : Metric.sphere (1 : HeisenbergGroupN n) 1 × Y ↦
        ‖fm (dilation (lam q.2 * (r : ℝ)) (q.1 : HeisenbergGroupN n))‖ₑ) :=
      (hfm_meas.comp (continuous_dilation_prod.measurable.comp
        (((hlam_meas.comp measurable_snd).mul measurable_const).prodMk
          (measurable_subtype_coe.comp measurable_fst)))).eNorm
    exact h1.mul h2
  have hF₁_int_meas : Measurable (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
      ∫⁻ y, F₁ ω y ∂ν) :=
    hF₁_meas.lintegral_prod_right'
  have hω_meas : AEStronglyMeasurable
      (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦ koranyiPolarPullback H (ω, r))
      (koranyiSurfaceMeasure n) := by
    simp_rw [koranyiPolarPullback_apply]
    exact (hH_meas.comp (continuous_dilation_prod.measurable.comp
      (measurable_const.prodMk measurable_subtype_coe))).aestronglyMeasurable
  have hpt1 : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
      ‖koranyiPolarPullback H (ω, r)‖ₑ ≤ ∫⁻ y, F₁ ω y ∂ν := fun ω ↦ by
    rw [koranyiPolarPullback_apply, hH_eq]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    dsimp only [F₁]
    rw [dilation_dilation, eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hK_nonneg y),
      eNorm_norm]
  have hmink1 := TauCeti.lintegral_Lp_lintegral_le (μ := koranyiSurfaceMeasure n) (ν := ν)
    hF₁_meas.aemeasurable hpBar
  have hrhs1 : (∫⁻ y, (∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1, F₁ ω y ^ pBar
      ∂koranyiSurfaceMeasure n) ^ (1 / pBar) ∂ν) =
      ∫⁻ y, ENNReal.ofReal (K y) *
        eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
          fm (dilation (lam y * (r : ℝ)) (ω : HeisenbergGroupN n)))
          (ENNReal.ofReal pBar) (koranyiSurfaceMeasure n) ∂ν := by
    refine lintegral_congr fun y ↦ ?_
    have hpow : (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦ F₁ ω y ^ pBar) =
        fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦ ENNReal.ofReal (K y) ^ pBar *
          ‖fm (dilation (lam y * (r : ℝ)) (ω : HeisenbergGroupN n))‖ₑ ^ pBar := by
      ext ω; exact ENNReal.mul_rpow_of_nonneg _ _ hpBar_pos.le
    have hm1 : Measurable (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
        ‖fm (dilation (lam y * (r : ℝ)) (ω : HeisenbergGroupN n))‖ₑ ^ pBar) :=
      ((hfm_meas.comp (continuous_dilation_prod.measurable.comp
        (measurable_const.prodMk measurable_subtype_coe))).eNorm).pow_const pBar
    have hm2 : AEStronglyMeasurable (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
        fm (dilation (lam y * (r : ℝ)) (ω : HeisenbergGroupN n))) (koranyiSurfaceMeasure n) :=
      (hfm_meas.comp (continuous_dilation_prod.measurable.comp
        (measurable_const.prodMk measurable_subtype_coe))).aestronglyMeasurable
    rw [hpow, lintegral_const_mul (ENNReal.ofReal (K y) ^ pBar) hm1,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpBar_pos.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hpBar_pos.ne', ENNReal.rpow_one,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hpBar0 hpBartop hm2, hpBar_toReal]
  calc eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
        koranyiPolarPullback H (ω, r)) (ENNReal.ofReal pBar) (koranyiSurfaceMeasure n)
      ≤ eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦ ∫⁻ y, F₁ ω y ∂ν)
          (ENNReal.ofReal pBar) (koranyiSurfaceMeasure n) :=
        eLpNorm_mono_eNorm hω_meas hpt1
    _ = (∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1, (∫⁻ y, F₁ ω y ∂ν) ^ pBar
          ∂koranyiSurfaceMeasure n) ^ (1 / pBar) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpBar0 hpBartop
          hF₁_int_meas.aestronglyMeasurable, hpBar_toReal]
        simp only [eNorm_eq_self]
    _ ≤ ∫⁻ y, (∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1, F₁ ω y ^ pBar
          ∂koranyiSurfaceMeasure n) ^ (1 / pBar) ∂ν := hmink1
    _ = _ := hrhs1

private lemma weightedDilationIntegral_mixedLp_le {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν]
    {p pBar : ℝ} (hp : 1 < p) (hpBar : 1 ≤ pBar)
    {K lam : Y → ℝ} (hK_meas : Measurable K) (hK_nonneg : ∀ y, 0 ≤ K y)
    (hlam_meas : Measurable lam) (hlam_pos : ∀ y, 0 < lam y)
    (hK_int : Integrable (fun y ↦ K y * lam y ^ (-((2 * n + 2 : ℝ) / p))) ν)
    {Tf : HeisenbergGroupN n → ℂ} {f : HeisenbergGroupN n → ℂ}
    (hf : MemKoranyiMixedLp f (ENNReal.ofReal p) (ENNReal.ofReal pBar))
    (hTf_meas : AEStronglyMeasurable Tf (volume : Measure (HeisenbergGroupN n)))
    (hdom : ∀ η : HeisenbergGroupN n,
      ‖Tf η‖ ≤ ∫ y, K y * ‖hf.aestronglyMeasurable.mk f (dilation (lam y) η)‖ ∂ν) :
    MemKoranyiMixedLp Tf (ENNReal.ofReal p) (ENNReal.ofReal pBar) ∧
    koranyiMixedLpNorm Tf (ENNReal.ofReal p) (ENNReal.ofReal pBar) ≤
      (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
        koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  let fm : HeisenbergGroupN n → ℂ := hf.aestronglyMeasurable.mk f
  have hfm_meas : Measurable fm := hf.aestronglyMeasurable.measurable_mk
  have hfm_ae : f =ᵐ[volume] fm := hf.aestronglyMeasurable.ae_eq_mk
  let H : HeisenbergGroupN n → ℝ := fun η ↦ ∫ y, K y * ‖fm (dilation (lam y) η)‖ ∂ν
  have hH_meas : Measurable H := by
    have hjoint : Measurable (fun q : HeisenbergGroupN n × Y ↦
        K q.2 * ‖fm (dilation (lam q.2) q.1)‖) :=
      (hK_meas.comp measurable_snd).mul
        ((hfm_meas.comp (continuous_dilation_prod.measurable.comp
          ((hlam_meas.comp measurable_snd).prodMk measurable_fst))).norm)
    exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
  let G : Set.Ioi (0 : ℝ) → Y → ℝ≥0∞ := fun r y ↦
    ENNReal.ofReal (K y) *
      eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
        fm (dilation (lam y * (r : ℝ)) (ω : HeisenbergGroupN n)))
        (ENNReal.ofReal pBar) (koranyiSurfaceMeasure n)
  have hG_meas : Measurable (uncurry G) :=
    ((hK_meas.comp measurable_snd).ennreal_ofReal).mul
      (measurable_eLpNorm_dilation_sphere hfm_meas hlam_meas (ENNReal.ofReal pBar))
  have hG_int_meas : Measurable (fun r : Set.Ioi (0 : ℝ) ↦ ∫⁻ y, G r y ∂ν) :=
    hG_meas.lintegral_prod_right'
  have hmink2 := TauCeti.lintegral_Lp_lintegral_le (μ := Measure.volumeIoiPow (2 * n + 1))
    (ν := ν) hG_meas.aemeasurable hp.le
  have hrhs2 : (∫⁻ y, (∫⁻ r : Set.Ioi (0 : ℝ), G r y ^ p
      ∂(Measure.volumeIoiPow (2 * n + 1))) ^ (1 / p) ∂ν) =
      ENNReal.ofReal (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
        eKoranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar) := by
    have hinner : ∀ y : Y,
        (∫⁻ r : Set.Ioi (0 : ℝ), G r y ^ p ∂(Measure.volumeIoiPow (2 * n + 1))) ^ (1 / p) =
          ENNReal.ofReal (K y * lam y ^ (-((2 * n + 2 : ℝ) / p))) *
            eKoranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar) := fun y ↦ by
      have hsec_meas : Measurable (fun r : Set.Ioi (0 : ℝ) ↦
          eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
            fm (dilation (lam y * (r : ℝ)) (ω : HeisenbergGroupN n)))
            (ENNReal.ofReal pBar) (koranyiSurfaceMeasure n)) :=
        (measurable_eLpNorm_dilation_sphere hfm_meas hlam_meas (ENNReal.ofReal pBar)).comp
          (measurable_id.prodMk measurable_const)
      have hpow : (fun r : Set.Ioi (0 : ℝ) ↦ G r y ^ p) =
          fun r : Set.Ioi (0 : ℝ) ↦
            ENNReal.ofReal (K y) ^ p *
              eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
                fm (dilation (lam y * (r : ℝ)) (ω : HeisenbergGroupN n)))
                (ENNReal.ofReal pBar) (koranyiSurfaceMeasure n) ^ p := by
        ext r; exact ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
      have heq_dil : eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦
          eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
            fm (dilation (lam y * (r : ℝ)) (ω : HeisenbergGroupN n)))
            (ENNReal.ofReal pBar) (koranyiSurfaceMeasure n))
          (ENNReal.ofReal p) (Measure.volumeIoiPow (2 * n + 1)) =
          eKoranyiMixedLpNorm (fun ζ : HeisenbergGroupN n ↦ fm (dilation (lam y) ζ))
            (ENNReal.ofReal p) (ENNReal.ofReal pBar) := by
        rw [eKoranyiMixedLpNorm_def, eMixedLpNorm_def]
        congr 1; ext r; congr 1; ext ω
        change fm (dilation (lam y * (r : ℝ)) (ω : HeisenbergGroupN n)) =
          fm (dilation (lam y) (dilation (r : ℝ) (ω : HeisenbergGroupN n)))
        rw [dilation_dilation]
      rw [hpow, lintegral_const_mul (ENNReal.ofReal (K y) ^ p) (hsec_meas.pow_const p),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      have hsec_eq : (∫⁻ r : Set.Ioi (0 : ℝ),
          eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
            fm (dilation (lam y * (r : ℝ)) (ω : HeisenbergGroupN n)))
            (ENNReal.ofReal pBar) (koranyiSurfaceMeasure n) ^ p
          ∂Measure.volumeIoiPow (2 * n + 1)) ^ (1 / p) =
          eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦
            eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
              fm (dilation (lam y * (r : ℝ)) (ω : HeisenbergGroupN n)))
              (ENNReal.ofReal pBar) (koranyiSurfaceMeasure n))
            (ENNReal.ofReal p) (Measure.volumeIoiPow (2 * n + 1)) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hsec_meas.aestronglyMeasurable,
          hp_toReal]
        simp only [eNorm_eq_self]
      rw [hsec_eq, heq_dil,
        eKoranyiMixedLpNorm_comp_dilation fm (hlam_pos y) hp0 hptop (ENNReal.ofReal pBar),
        hp_toReal, ← mul_assoc, ← ENNReal.ofReal_mul (hK_nonneg y),
        eKoranyiMixedLpNorm_congr_ae hfm_ae.symm]
    simp_rw [hinner]
    have hKm : Measurable (fun y : Y ↦ ENNReal.ofReal (K y * lam y ^ (-((2 * n + 2 : ℝ) / p)))) :=
      (hK_meas.mul (hlam_meas.pow_const _)).ennreal_ofReal
    rw [lintegral_mul_const
        (eKoranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar)) hKm,
      ← ofReal_integral_eq_lintegral_ofReal hK_int (ae_of_all _ fun y ↦
        mul_nonneg (hK_nonneg y) (Real.rpow_nonneg (hlam_pos y).le _))]
  have he_le : eKoranyiMixedLpNorm Tf (ENNReal.ofReal p) (ENNReal.ofReal pBar) ≤
      ENNReal.ofReal (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
        eKoranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar) := by
    calc eKoranyiMixedLpNorm Tf (ENNReal.ofReal p) (ENNReal.ofReal pBar)
        ≤ eKoranyiMixedLpNorm H (ENNReal.ofReal p) (ENNReal.ofReal pBar) :=
          eKoranyiMixedLpNorm_mono_ae hTf_meas (ae_of_all _ fun η ↦
            (hdom η).trans (le_abs_self _)) _ _
      _ = eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦
            eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
              koranyiPolarPullback H (ω, r)) (ENNReal.ofReal pBar) (koranyiSurfaceMeasure n))
            (ENNReal.ofReal p) (Measure.volumeIoiPow (2 * n + 1)) := rfl
      _ ≤ eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ ∫⁻ y, G r y ∂ν)
            (ENNReal.ofReal p) (Measure.volumeIoiPow (2 * n + 1)) := by
          have hpb_meas : AEStronglyMeasurable
              (fun r : Set.Ioi (0 : ℝ) ↦ eLpNorm
                (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
                  koranyiPolarPullback H (ω, r))
                (ENNReal.ofReal pBar) (koranyiSurfaceMeasure n))
              (Measure.volumeIoiPow (2 * n + 1)) :=
            (aestronglyMeasurable_koranyiPolarPullback_iff.mpr
              hH_meas.aestronglyMeasurable).eLpNorm_prod_left
          exact eLpNorm_mono_eNorm hpb_meas fun r ↦ by
            simp only [eNorm_eq_self]
            exact eLpNorm_dilation_sphere_le hpBar hK_meas hK_nonneg hlam_meas
              hfm_meas hH_meas (fun _ ↦ rfl) r
      _ = (∫⁻ r : Set.Ioi (0 : ℝ), (∫⁻ y, G r y ∂ν) ^ p
            ∂(Measure.volumeIoiPow (2 * n + 1))) ^ (1 / p) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
            hG_int_meas.aestronglyMeasurable, hp_toReal]
          simp only [eNorm_eq_self]
      _ ≤ ∫⁻ y, (∫⁻ r : Set.Ioi (0 : ℝ), G r y ^ p
            ∂(Measure.volumeIoiPow (2 * n + 1))) ^ (1 / p) ∂ν := hmink2
      _ = ENNReal.ofReal (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
            eKoranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar) := hrhs2
  have hmem_Tf : MemKoranyiMixedLp Tf (ENNReal.ofReal p) (ENNReal.ofReal pBar) := by
    rw [memKoranyiMixedLp_iff]
    refine ⟨hTf_meas, he_le.trans_lt ?_⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eKoranyiMixedLpNorm_lt_top
  refine ⟨hmem_Tf, ?_⟩
  rw [koranyiMixedLpNorm_def, koranyiMixedLpNorm_def]
  have hint_nonneg : 0 ≤ ∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν :=
    integral_nonneg fun y ↦ mul_nonneg (hK_nonneg y) (Real.rpow_nonneg (hlam_pos y).le _)
  calc (eKoranyiMixedLpNorm Tf (ENNReal.ofReal p) (ENNReal.ofReal pBar)).toReal
      ≤ (ENNReal.ofReal (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
          eKoranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          hf.eKoranyiMixedLpNorm_ne_top) he_le
    _ = (∫ y, K y * lam y ^ (-((2 * n + 2 : ℝ) / p)) ∂ν) *
          (eKoranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hint_nonneg]

private lemma tendsto_rpow_self_mul_const_nhdsGT_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ ↦ (ε * t) ^ ε) (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun ε : ℝ ↦ (ε * t) ^ ε) =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ ε ^ ε * t ^ ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact Real.mul_rpow hε.le ht.le
  have ht0 : Tendsto (fun ε : ℝ ↦ t ^ ε) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ t ^ ε) 0 :=
      (Real.continuous_const_rpow ht.ne').continuousAt
    simpa [Real.rpow_zero] using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  exact Tendsto.congr' hev.symm (by simpa using tendsto_self_rpow_self_nhdsGT_zero.mul ht0)

private lemma tendsto_eps_rpow_integral_Ioo_rpow_mul {α : ℝ} {w : ℝ → ℝ}
    (hw_meas : Measurable w)
    (hw_int : IntegrableOn (fun t : ℝ ↦ t ^ α * w t) (Set.Ioo (0 : ℝ) 1) volume) :
    Tendsto (fun ε : ℝ ↦ ε ^ ε * ∫ t in Set.Ioo ε 1, t ^ (α - ε) * w t)
      (𝓝[>] 0) (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, t ^ α * w t)) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun ε t ↦
    Set.indicator (Set.Ioo ε 1) (fun t ↦ (ε / t) ^ ε * (t ^ α * w t)) t
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) ν := by
    refine Eventually.of_forall fun ε ↦ ?_
    exact ((((measurable_const.div measurable_id).pow_const ε).mul
      ((measurable_id.pow_const α).mul hw_meas)).indicator measurableSet_Ioo).aestronglyMeasurable
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂ν, ‖F ε t‖ ≤ ‖t ^ α * w t‖ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ fun t ht ↦ ?_
    dsimp only [F]
    by_cases hmt : t ∈ Set.Ioo ε 1
    · rw [Set.indicator_of_mem hmt, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hdiv_nn : 0 ≤ ε / t := div_nonneg hε.1.le (lt_trans hε.1 hmt.1).le
      have hdiv_le1 : ε / t ≤ 1 := (div_le_one (lt_trans hε.1 hmt.1)).mpr hmt.1.le
      have hrpow_nn : 0 ≤ (ε / t) ^ ε := Real.rpow_nonneg hdiv_nn _
      have hrpow_le1 : (ε / t) ^ ε ≤ 1 := Real.rpow_le_one hdiv_nn hdiv_le1 hε.1.le
      rw [abs_of_nonneg hrpow_nn]
      exact mul_le_of_le_one_left (abs_nonneg _) hrpow_le1
    · rw [Set.indicator_of_notMem hmt, norm_zero]
      exact norm_nonneg _
  have hlim : ∀ᵐ t ∂ν, Tendsto (fun ε : ℝ ↦ F ε t) (𝓝[>] 0) (𝓝 (t ^ α * w t)) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ fun t ht ↦ ?_
    have ht_pos : 0 < t := ht.1
    have htinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε t = (ε * t⁻¹) ^ ε * (t ^ α * w t) := by
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
      have hmt : t ∈ Set.Ioo ε 1 := ⟨hε.2, ht.2⟩
      simp only [F, Set.indicator_of_mem hmt, div_eq_mul_inv]
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    simpa using (tendsto_rpow_self_mul_const_nhdsGT_zero htinv_pos).mul tendsto_const_nhds
  have hdom_tendsto := tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖t ^ α * w t‖)
    hF_meas hbound hw_int.norm hlim
  have heq_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ t, F ε t ∂ν = ε ^ ε * ∫ t in Set.Ioo ε 1, t ^ (α - ε) * w t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    dsimp only [F, ν]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo_left hε.1.le),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans hε.1 ht.1
    rw [Real.div_rpow hε.1.le ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
    calc ε ^ ε * t ^ (-ε) * (t ^ α * w t)
        = ε ^ ε * ((t ^ α * t ^ (-ε)) * w t) := by ring
      _ = ε ^ ε * (t ^ (α - ε) * w t) := by
            rw [← Real.rpow_add ht_pos, ← sub_eq_add_neg]
  exact Tendsto.congr' heq_int hdom_tendsto

private lemma tendsto_eps_rpow_integral_Ioo_rpow_add_mul {α : ℝ} {w : ℝ → ℝ}
    (hw_meas : Measurable w)
    (hw_int : IntegrableOn (fun t : ℝ ↦ t ^ α * w t) (Set.Ioo (0 : ℝ) 1) volume) :
    Tendsto (fun ε : ℝ ↦ ε ^ ε * ∫ t in Set.Ioo ε 1, t ^ (α + ε) * w t)
      (𝓝[>] 0) (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, t ^ α * w t)) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun ε t ↦
    Set.indicator (Set.Ioo ε 1) (fun t ↦ (ε * t) ^ ε * (t ^ α * w t)) t
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) ν := by
    refine Eventually.of_forall fun ε ↦ ?_
    exact ((((measurable_const.mul measurable_id).pow_const ε).mul
      ((measurable_id.pow_const α).mul hw_meas)).indicator measurableSet_Ioo).aestronglyMeasurable
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂ν, ‖F ε t‖ ≤ ‖t ^ α * w t‖ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ fun t ht ↦ ?_
    dsimp only [F]
    by_cases hmt : t ∈ Set.Ioo ε 1
    · rw [Set.indicator_of_mem hmt, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hmul_nn : 0 ≤ ε * t := mul_nonneg hε.1.le (lt_trans hε.1 hmt.1).le
      have hmul_le1 : ε * t ≤ 1 := by nlinarith [hε.1, hε.2, hmt.1, hmt.2]
      have hrpow_nn : 0 ≤ (ε * t) ^ ε := Real.rpow_nonneg hmul_nn _
      have hrpow_le1 : (ε * t) ^ ε ≤ 1 := Real.rpow_le_one hmul_nn hmul_le1 hε.1.le
      rw [abs_of_nonneg hrpow_nn]
      exact mul_le_of_le_one_left (abs_nonneg _) hrpow_le1
    · rw [Set.indicator_of_notMem hmt, norm_zero]
      exact norm_nonneg _
  have hlim : ∀ᵐ t ∂ν, Tendsto (fun ε : ℝ ↦ F ε t) (𝓝[>] 0) (𝓝 (t ^ α * w t)) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ fun t ht ↦ ?_
    have ht_pos : 0 < t := ht.1
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε t = (ε * t) ^ ε * (t ^ α * w t) := by
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
      have hmt : t ∈ Set.Ioo ε 1 := ⟨hε.2, ht.2⟩
      simp only [F, Set.indicator_of_mem hmt]
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    simpa using (tendsto_rpow_self_mul_const_nhdsGT_zero ht_pos).mul tendsto_const_nhds
  have hdom_tendsto := tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖t ^ α * w t‖)
    hF_meas hbound hw_int.norm hlim
  have heq_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ t, F ε t ∂ν = ε ^ ε * ∫ t in Set.Ioo ε 1, t ^ (α + ε) * w t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    dsimp only [F, ν]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo_left hε.1.le),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans hε.1 ht.1
    rw [Real.mul_rpow hε.1.le ht_pos.le]
    calc ε ^ ε * t ^ ε * (t ^ α * w t)
        = ε ^ ε * ((t ^ α * t ^ ε) * w t) := by ring
      _ = ε ^ ε * (t ^ (α + ε) * w t) := by rw [← Real.rpow_add ht_pos]
  exact Tendsto.congr' heq_int hdom_tendsto

end SharedWeightedEngine

/-! ### 2. Sharp Mixed Radial–Angular Bound for $\mathcal{H}_{hw}$ (Theorem 3) -/

section WeightedHardyOperator

/-- **Upper bound for $\mathcal{H}_{hw}$ (`main.tex:289-292`)**: for $1 < p < \infty$,
$1 \le \bar p_2 \le \bar p_1 < \infty$, and a measurable weight $w \ge 0$ with
$\int_0^1 t^{-Q/p} w(t)\,dt < \infty$,
$$\|\mathcal{H}_{hw} f\|_{L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)} \le
  |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}
  \left(\int_0^1 t^{-Q/p} w(t)\,dt\right)
  \|f\|_{L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n)}.$$ -/
theorem weightedHardyOp_mixedLp_le {n : ℕ} {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    {p pBar₁ pBar₂ : ℝ} (hp : 1 < p) (hpBar₂ : 1 ≤ pBar₂) (hpBar₂_le : pBar₂ ≤ pBar₁)
    (hw_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) / p)) * w t)
      (Set.Ioo (0 : ℝ) 1) volume)
    {f : HeisenbergGroupN n → ℂ}
    (hf : MemKoranyiMixedLp f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) :
    MemKoranyiMixedLp (weightedHardyOp n w f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ∧
    koranyiMixedLpNorm (weightedHardyOp n w f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ≤
      koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) / p)) * w t) *
        koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by
  have hpBar₁ : 1 ≤ pBar₁ := le_trans hpBar₂ hpBar₂_le
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hpBar₂_pos : 0 < pBar₂ := zero_lt_one.trans_le hpBar₂
  have hf₂ : MemKoranyiMixedLp f (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) :=
    hf.mono_exponent_right (ENNReal.ofReal_le_ofReal hpBar₂_le)
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let K : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioo (0 : ℝ) 1 then w t else 0
  let lam : ℝ → ℝ := fun t ↦ if 0 < t then t else 1
  have hK_meas : Measurable K := hw_meas.ite measurableSet_Ioo measurable_const
  have hK_nonneg : ∀ t, 0 ≤ K t := fun t ↦ by
    dsimp only [K]; split_ifs with ht
    · exact hw_nonneg t ht
    · exact le_rfl
  have hlam_meas : Measurable lam := measurable_id.ite measurableSet_Ioi measurable_const
  have hlam_pos : ∀ t, 0 < lam t := fun t ↦ by
    dsimp only [lam]; split_ifs with ht
    · exact ht
    · exact zero_lt_one
  have hK_eq : Set.EqOn (fun t : ℝ ↦ K t * lam t ^ (-((2 * n + 2 : ℝ) / p)))
      (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) / p)) * w t) (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
    simp only [K, lam, ht, ht.1, ↓reduceIte]
    ring
  have hK_int : Integrable (fun t ↦ K t * lam t ^ (-((2 * n + 2 : ℝ) / p))) ν :=
    hw_int.congr_fun hK_eq.symm measurableSet_Ioo
  obtain ⟨hae_eq, hgm_meas⟩ := weightedIntegral_ae_eq_measurable hf₂.aestronglyMeasurable
    hw_meas hlam_meas (fun t ht ↦ by simp only [lam, ht.1, ↓reduceIte])
  let gm : HeisenbergGroupN n → ℂ := fun η ↦
    ∫ t in Set.Ioo (0 : ℝ) 1, w t • hf₂.aestronglyMeasurable.mk f (dilation (lam t) η)
  have hTf_eq : weightedHardyOp n w f =ᵐ[volume] gm := by
    filter_upwards [hae_eq] with η hη
    rw [weightedHardyOp_def]
    calc ∫ t in Set.Ioo (0 : ℝ) 1, w t • f (dilation t η)
        = ∫ t in Set.Ioo (0 : ℝ) 1, w t • f (dilation (lam t) η) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          simp only [lam, ht.1, ↓reduceIte]
      _ = gm η := hη
  have hdom : ∀ η : HeisenbergGroupN n,
      ‖gm η‖ ≤ ∫ t, K t * ‖hf₂.aestronglyMeasurable.mk f (dilation (lam t) η)‖ ∂ν := fun η ↦ by
    dsimp only [gm]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [K, lam, ht, ht.1, ↓reduceIte, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hw_nonneg t ht)]
  obtain ⟨hmem_gm, hle_gm⟩ := weightedDilationIntegral_mixedLp_le hp hpBar₂ hK_meas hK_nonneg
    hlam_meas hlam_pos hK_int hf₂ hgm_meas.aestronglyMeasurable hdom
  refine ⟨hmem_gm.congr_ae hTf_eq.symm, ?_⟩
  rw [koranyiMixedLpNorm_congr_ae hTf_eq]
  have hint_eq : ∫ t, K t * lam t ^ (-((2 * n + 2 : ℝ) / p)) ∂ν =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) / p)) * w t :=
    setIntegral_congr_fun measurableSet_Ioo hK_eq
  rw [hint_eq] at hle_gm
  have hexp_le := koranyiMixedLpNorm_le_of_le_exponent_right hf (ENNReal.ofReal_le_ofReal hpBar₂_le)
  have h1 : ((ENNReal.ofReal pBar₂)⁻¹).toReal = pBar₂⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpBar₂_pos.le]
  have h2 : ((ENNReal.ofReal pBar₁)⁻¹).toReal = pBar₁⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpBar₁_pos.le]
  rw [h1, h2] at hexp_le
  have hint_nonneg : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) / p)) * w t :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (hw_nonneg t ht)
  calc koranyiMixedLpNorm gm (ENNReal.ofReal p) (ENNReal.ofReal pBar₂)
      ≤ (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) / p)) * w t) *
          koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := hle_gm
    _ ≤ (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) / p)) * w t) *
          (koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
            koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) :=
        mul_le_mul_of_nonneg_left hexp_le hint_nonneg
    _ = koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
          (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) / p)) * w t) *
          koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by ring

/-- **Upper bound for $\mathcal{H}_{hw}$ on radial functions** for *all*
$1 \le \bar p_1, \bar p_2 < \infty$ (without requiring $\bar p_2 \le \bar p_1$). -/
theorem weightedHardyOp_radial_mixedLp_le {n : ℕ} {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    {p pBar₁ pBar₂ : ℝ} (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hpBar₂ : 1 ≤ pBar₂)
    (hw_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) / p)) * w t)
      (Set.Ioo (0 : ℝ) 1) volume)
    {g₀ : ℝ → ℂ} (hg₀ : Measurable g₀)
    (hf : MemKoranyiMixedLp (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η))
      (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) :
    MemKoranyiMixedLp (weightedHardyOp n w (fun η ↦ g₀ (koranyiNorm η)))
        (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ∧
    koranyiMixedLpNorm (weightedHardyOp n w (fun η ↦ g₀ (koranyiNorm η)))
        (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ≤
      koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) / p)) * w t) *
        koranyiMixedLpNorm (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η))
          (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hpBar₂_pos : 0 < pBar₂ := zero_lt_one.trans_le hpBar₂
  have hf_diag : MemKoranyiMixedLp (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η))
      (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := by
    have hpBar₁_ne : ENNReal.ofReal pBar₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₁_pos).ne'
    have hpBar₂_ne : ENNReal.ofReal pBar₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₂_pos).ne'
    have hrad_meas : AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (r : ℝ))
        (Measure.volumeIoiPow (2 * n + 1)) :=
      (hg₀.comp measurable_subtype_coe).aestronglyMeasurable
    rw [memKoranyiMixedLp_iff, eKoranyiMixedLpNorm_comp_koranyiNorm hrad_meas _ hpBar₂_ne]
    have h1 := hf.eKoranyiMixedLpNorm_lt_top
    rw [eKoranyiMixedLpNorm_comp_koranyiNorm hrad_meas _ hpBar₁_ne] at h1
    refine ⟨hf.aestronglyMeasurable, ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
        (measure_ne_top (koranyiSurfaceMeasure n) Set.univ)) ?_⟩
    rcases ENNReal.mul_lt_top_iff.mp h1 with ⟨_, h2⟩ | h0 | h0
    · exact h2
    · exact absurd h0 (ENNReal.rpow_pos (koranyiSurfaceMeasure_pos n)
        (measure_ne_top (koranyiSurfaceMeasure n) Set.univ)).ne'
    · rw [h0]; exact ENNReal.zero_lt_top
  obtain ⟨hmem, hle⟩ := weightedHardyOp_mixedLp_le hw_meas hw_nonneg hp hpBar₂ le_rfl hw_int hf_diag
  refine ⟨hmem, ?_⟩
  have hrad_meas : AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (r : ℝ))
      (Measure.volumeIoiPow (2 * n + 1)) :=
    (hg₀.comp measurable_subtype_coe).aestronglyMeasurable
  have hnorm_rel : koranyiMixedLpNorm (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η))
      (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) =
      koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        koranyiMixedLpNorm (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η))
          (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by
    have hpBar₁_ne : ENNReal.ofReal pBar₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₁_pos).ne'
    have hpBar₂_ne : ENNReal.ofReal pBar₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₂_pos).ne'
    rw [koranyiMixedLpNorm_comp_koranyiNorm hrad_meas _ hpBar₂_ne,
      koranyiMixedLpNorm_comp_koranyiNorm hrad_meas _ hpBar₁_ne,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hpBar₂_pos.le,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hpBar₁_pos.le,
      Real.rpow_sub (koranyiSphereArea_pos n)]
    have harea_ne : koranyiSphereArea n ^ pBar₁⁻¹ ≠ 0 :=
      (Real.rpow_pos_of_pos (koranyiSphereArea_pos n) _).ne'
    field_simp [harea_ne]
  have hint_nonneg : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) / p)) * w t :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (hw_nonneg t ht)
  rw [hnorm_rel] at hle
  calc koranyiMixedLpNorm (weightedHardyOp n w (fun η ↦ g₀ (koranyiNorm η)))
        (ENNReal.ofReal p) (ENNReal.ofReal pBar₂)
      ≤ 1 * (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) / p)) * w t) *
          (koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
            koranyiMixedLpNorm (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η))
              (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) := by
        simpa [sub_self, Real.rpow_zero] using hle
    _ = koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
          (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) / p)) * w t) *
          koranyiMixedLpNorm (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η))
            (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by ring

/-- **Extremizer lower bound for $\mathcal{H}_{hw}$ (`main.tex:290-292`)**: for
$0 < \varepsilon < 1$,
$$\|\mathcal{H}_{hw} f_\varepsilon\|_{L^p_{|x|_h} L^{\bar p_2}_\theta} \ge
  \left(\varepsilon^\varepsilon \int_\varepsilon^1 t^{-(Q/p + \varepsilon)} w(t)\,dt\right)
  |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}
  \|f_\varepsilon\|_{L^p_{|x|_h} L^{\bar p_1}_\theta}.$$ -/
theorem weightedHardyOp_extremizer_lower {n : ℕ} {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    {p pBar₁ pBar₂ ε : ℝ} (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hpBar₂ : 1 ≤ pBar₂)
    (hw_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) / p)) * w t)
      (Set.Ioo (0 : ℝ) 1) volume)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (ε ^ ε * ∫ t in Set.Ioo ε 1, t ^ (-((2 * n + 2 : ℝ) / p) - ε) * w t) *
        koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        koranyiMixedLpNorm (fun η ↦ (extremizerFn n p ε η : ℂ))
          (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) ≤
      koranyiMixedLpNorm (weightedHardyOp n w (fun η ↦ (extremizerFn n p ε η : ℂ)))
        (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hpBar₂_pos : 0 < pBar₂ := zero_lt_one.trans_le hpBar₂
  let c₀ : ℝ := ∫ t in Set.Ioo ε 1, t ^ (-((2 * n + 2 : ℝ) / p) - ε) * w t
  have hc₀_nonneg : 0 ≤ c₀ :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (lt_trans hε0 ht.1).le _)
        (hw_nonneg t ⟨lt_trans hε0 ht.1, ht.2⟩)
  let tailFn : HeisenbergGroupN n → ℝ := fun η ↦
    Set.indicator (Set.Ioi ε⁻¹) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p + ε))) (koranyiNorm η)
  have hpt : ∀ η : HeisenbergGroupN n,
      ‖(c₀ • tailFn) η‖ ≤ ‖weightedHardyOp n w (fun ζ ↦ (extremizerFn n p ε ζ : ℂ)) η‖ := by
    intro η
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hnorm : ε⁻¹ < koranyiNorm η
    · have hinv1 : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
      have hη_pos : 0 < koranyiNorm η := lt_trans (lt_trans zero_lt_one hinv1) hnorm
      have hm : koranyiNorm η ∈ Set.Ioi ε⁻¹ := hnorm
      have htail_val : tailFn η = koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε)) := by
        simp only [tailFn, Set.indicator_of_mem hm]
      let F_int : ℝ → ℝ := fun t ↦ extremizerFn n p ε (dilation t η) * w t
      have hF_int_on : IntegrableOn F_int (Set.Ioo (0 : ℝ) 1) volume := by
        have hdom_on : IntegrableOn
            (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) / p)) * w t) (Set.Ioo (0 : ℝ) 1) volume :=
          hw_int
        refine hdom_on.mono' ((measurable_extremizerFn n p ε).comp
          (continuous_dilation_prod.measurable.comp
            (measurable_id.prodMk measurable_const)) |>.mul hw_meas).aestronglyMeasurable ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine ae_of_all _ fun t ht ↦ ?_
        dsimp only [F_int]
        have hnn : 0 ≤ extremizerFn n p ε (dilation t η) * w t := by
          refine mul_nonneg ?_ (hw_nonneg t ht)
          rw [extremizerFn_def, extremizerProfile_def]
          exact Set.indicator_nonneg (fun r _ ↦ Real.rpow_nonneg (koranyiNorm_nonneg _) _) _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        refine mul_le_mul_of_nonneg_right ?_ (hw_nonneg t ht)
        rw [extremizerFn_def, extremizerProfile_def, koranyiNorm_dilation, abs_of_pos ht.1]
        by_cases hm1 : t * koranyiNorm η ∈ Set.Ioi (1 : ℝ)
        · rw [Set.indicator_of_mem hm1]
          have h1_lt : 1 < t * koranyiNorm η := hm1
          have hle1 : (t * koranyiNorm η) ^ (-((2 * n + 2 : ℝ) / p + ε)) ≤
              (t * koranyiNorm η) ^ (-((2 * n + 2 : ℝ) / p)) :=
            Real.rpow_le_rpow_of_exponent_le h1_lt.le (by linarith)
          refine hle1.trans ?_
          rw [Real.mul_rpow ht.1.le hη_pos.le]
          have hη_gt1 : 1 ≤ koranyiNorm η := (lt_trans hinv1 hnorm).le
          have hη_rpow : koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hη_gt1
              (by have := div_pos (by positivity : (0 : ℝ) < 2 * n + 2) hp_pos; linarith)
          exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) hη_rpow
        · rw [Set.indicator_of_notMem hm1]
          exact Real.rpow_nonneg ht.1.le _
      have hF_nonneg : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, F_int t :=
        setIntegral_nonneg measurableSet_Ioo fun t ht ↦ by
          dsimp only [F_int]
          refine mul_nonneg ?_ (hw_nonneg t ht)
          rw [extremizerFn_def, extremizerProfile_def]
          exact Set.indicator_nonneg (fun r _ ↦ Real.rpow_nonneg (koranyiNorm_nonneg _) _) _
      have hmono_set : ∫ t in Set.Ioo ε 1, F_int t ≤ ∫ t in Set.Ioo (0 : ℝ) 1, F_int t := by
        refine setIntegral_mono_set hF_int_on ?_
          (ae_of_all _ fun _ hx ↦ Set.Ioo_subset_Ioo_left hε0.le hx)
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
        exact ae_of_all _ fun t ht ↦ by
          dsimp only [F_int]
          refine mul_nonneg ?_ (hw_nonneg t ht)
          rw [extremizerFn_def, extremizerProfile_def]
          exact Set.indicator_nonneg (fun r _ ↦ Real.rpow_nonneg (koranyiNorm_nonneg _) _) _
      have hF_eq_Ioo : Set.EqOn F_int
          (fun t : ℝ ↦
            koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε)) *
              (t ^ (-((2 * n + 2 : ℝ) / p) - ε) * w t))
          (Set.Ioo ε 1) := fun t ht ↦ by
        have ht_pos : 0 < t := lt_trans hε0 ht.1
        have hprod1 : 1 < t * koranyiNorm η := by
          calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε0.ne').symm
            _ < t * koranyiNorm η := mul_lt_mul'' ht.1 hnorm hε0.le (inv_nonneg.mpr hε0.le)
        have hmem1 : t * koranyiNorm η ∈ Set.Ioi (1 : ℝ) := hprod1
        dsimp only [F_int]
        rw [extremizerFn_def, extremizerProfile_def, koranyiNorm_dilation, abs_of_pos ht_pos,
          Set.indicator_of_mem hmem1, Real.mul_rpow ht_pos.le hη_pos.le]
        have hexp_eq : -((2 * (n : ℝ) + 2) / p + ε) = -((2 * (n : ℝ) + 2) / p) - ε := by ring
        rw [hexp_eq]
        ring
      have hsub_int : c₀ * tailFn η = ∫ t in Set.Ioo ε 1, F_int t := by
        rw [setIntegral_congr_fun measurableSet_Ioo hF_eq_Ioo, integral_const_mul, htail_val,
          mul_comm]
      have hH_val : weightedHardyOp n w (fun ζ ↦ (extremizerFn n p ε ζ : ℂ)) η =
          ((∫ t in Set.Ioo (0 : ℝ) 1, F_int t : ℝ) : ℂ) := by
        rw [weightedHardyOp_def]
        have hcongr : ∀ t : ℝ,
            w t • (extremizerFn n p ε (dilation t η) : ℂ) = ((F_int t : ℝ) : ℂ) := fun t ↦ by
          dsimp only [F_int]
          rw [Complex.real_smul, Complex.ofReal_mul, mul_comm]
        simp_rw [hcongr]
        exact integral_ofReal
      have h0_le : 0 ≤ c₀ * tailFn η :=
        mul_nonneg hc₀_nonneg
          (Set.indicator_nonneg (fun r _ ↦ Real.rpow_nonneg (koranyiNorm_nonneg η) _) _)
      rw [hH_val, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0_le,
        abs_of_nonneg hF_nonneg, hsub_int]
      exact hmono_set
    · have hm : koranyiNorm η ∉ Set.Ioi ε⁻¹ := hnorm
      simp only [tailFn, Set.indicator_of_notMem hm, mul_zero, norm_zero, norm_nonneg]
  have htail_meas : AEStronglyMeasurable (c₀ • tailFn)
      (volume : Measure (HeisenbergGroupN n)) :=
    (measurable_const.mul (((measurable_id.pow_const _).indicator measurableSet_Ioi).comp
      measurable_koranyiNorm)).aestronglyMeasurable
  have hmem_H : MemKoranyiMixedLp (weightedHardyOp n w (fun η ↦ (extremizerFn n p ε η : ℂ)))
      (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) :=
    (weightedHardyOp_radial_mixedLp_le hw_meas hw_nonneg hp hpBar₁ hpBar₂ hw_int
      (Complex.continuous_ofReal.measurable.comp (measurable_extremizerProfile n p ε))
      ((memKoranyiMixedLp_ofReal_iff _ _ _).mpr
        (memKoranyiMixedLp_extremizerFn n hp_pos hε0 (ENNReal.ofReal pBar₁)))).1
  have hnorm_mono := koranyiMixedLpNorm_mono_ae
    (f := c₀ • tailFn) (g := weightedHardyOp n w (fun η ↦ (extremizerFn n p ε η : ℂ)))
    htail_meas (ae_of_all _ hpt) hmem_H.eKoranyiMixedLpNorm_ne_top
  have htail_norm : koranyiMixedLpNorm (c₀ • tailFn) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) =
      c₀ * (koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) * (ε ^ ε) *
        koranyiMixedLpNorm (extremizerFn n p ε) (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) := by
    dsimp only [tailFn]
    rw [koranyiMixedLpNorm_const_smul
      (f := fun η : HeisenbergGroupN n ↦
        Set.indicator (Set.Ioi ε⁻¹) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p + ε))) (koranyiNorm η))
      c₀ (((measurable_id.pow_const _).indicator measurableSet_Ioi).comp
        measurable_koranyiNorm).aestronglyMeasurable,
      Real.norm_eq_abs, abs_of_nonneg hc₀_nonneg]
    congr 1
    exact tailRadialNorm_rpow n hp_pos hε0 hpBar₁_pos hpBar₂_pos
  rw [htail_norm] at hnorm_mono
  rw [koranyiMixedLpNorm_ofReal]
  calc (ε ^ ε * c₀) * koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        koranyiMixedLpNorm (extremizerFn n p ε) (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)
      = c₀ * (koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) * (ε ^ ε) *
          koranyiMixedLpNorm (extremizerFn n p ε) (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) := by
        ring
    _ ≤ koranyiMixedLpNorm (weightedHardyOp n w (fun η ↦ (extremizerFn n p ε η : ℂ)))
          (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := hnorm_mono

/-- **Sharp mixed radial–angular operator norm of $\mathcal{H}_{hw}$ (Theorem 3, sphere-area
form)**: for $1 < p < \infty$, $1 \le \bar p_2 \le \bar p_1 < \infty$, and a measurable weight
$w \ge 0$ with $\int_0^1 t^{-Q/p} w(t)\,dt < \infty$,
$$\|\mathcal{H}_{hw}\|_{L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n) \to
    L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)}
  = |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}
    \int_0^1 t^{-Q/p} w(t)\,dt.$$ -/
theorem weightedHardyOp_sharp_bound {n : ℕ} {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    {p pBar₁ pBar₂ : ℝ} (hp : 1 < p) (hpBar₂ : 1 ≤ pBar₂) (hpBar₂_le : pBar₂ ≤ pBar₁)
    (hw_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) / p)) * w t)
      (Set.Ioo (0 : ℝ) 1) volume) :
    mixedOpNorm n (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) (ENNReal.ofReal pBar₂)
        (weightedHardyOp n w) =
      koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) / p)) * w t := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpBar₁ : 1 ≤ pBar₁ := le_trans hpBar₂ hpBar₂_le
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpBar₁_ne0 : ENNReal.ofReal pBar₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₁_pos).ne'
  let c : ℝ → ℝ := fun ε ↦
    (ε ^ ε * ∫ t in Set.Ioo ε 1, t ^ (-((2 * n + 2 : ℝ) / p) - ε) * w t) *
      koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹)
  have htend : Tendsto c (𝓝[>] 0)
      (𝓝 (koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) / p)) * w t)) := by
    have hlim := (tendsto_eps_rpow_integral_Ioo_rpow_mul hw_meas hw_int).mul
      (tendsto_const_nhds (x := koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹)))
    simpa [c, mul_comm] using hlim
  exact mixedOpNorm_eq_of_le_and_tendsto hp0 ENNReal.ofReal_ne_top hpBar₁_ne0
    (fun f hf ↦ (weightedHardyOp_mixedLp_le hw_meas hw_nonneg hp hpBar₂ hpBar₂_le hw_int hf).2)
    zero_lt_one (fun ε η ↦ (extremizerFn n p ε η : ℂ)) c
    (fun ε hε0' _ ↦ (memKoranyiMixedLp_ofReal_iff _ _ _).mpr
      (memKoranyiMixedLp_extremizerFn n hp_pos hε0' _))
    (fun ε hε0' _ ↦ by
      rw [koranyiMixedLpNorm_ofReal]
      exact koranyiMixedLpNorm_extremizerFn_ne_zero n hp_pos hε0' hpBar₁_pos)
    (fun ε hε0' hε1' ↦
      weightedHardyOp_extremizer_lower hw_meas hw_nonneg hp hpBar₁ hpBar₂ hw_int hε0' hε1')
    htend

/-- **Theorem 3 (`main.tex:287-293`)**: closed-form Gamma-function expression
for the sharp mixed radial–angular operator norm of $\mathcal{H}_{hw}$ for $n \ge 1$,
$1 < p < \infty$, $1 \le \bar p_2 \le \bar p_1 < \infty$, and a measurable weight $w \ge 0$
with $\int_0^1 t^{-Q/p} w(t)\,dt < \infty$:
$$\|\mathcal{H}_{hw}\|_{L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n) \to
    L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)}
  = \left(\frac{2\pi^{n+1/2}\Gamma(n/2)}{\Gamma(n)\Gamma((n+1)/2)}\right)^{1/\bar p_2 - 1/\bar p_1}
    \int_0^1 t^{-Q/p} w(t)\,dt.$$ -/
theorem weightedHardyOp_sharp_bound_gamma {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    {p pBar₁ pBar₂ : ℝ} (hp : 1 < p) (hpBar₂ : 1 ≤ pBar₂) (hpBar₂_le : pBar₂ ≤ pBar₁)
    (hw_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) / p)) * w t)
      (Set.Ioo (0 : ℝ) 1) volume) :
    mixedOpNorm n (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) (ENNReal.ofReal pBar₂)
        (weightedHardyOp n w) =
      ((2 * Real.pi ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) / 2)) /
        (Real.Gamma n * Real.Gamma (((n : ℝ) + 1) / 2))) ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) / p)) * w t := by
  rw [weightedHardyOp_sharp_bound hw_meas hw_nonneg hp hpBar₂ hpBar₂_le hw_int,
    koranyiSphereArea_eq_gamma hn]
  congr 2
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n2 : (2 * (n : ℝ) + 2) = 2 * ((n : ℝ) + 1) := by ring
  rw [h2n2]
  field_simp [hn1]

end WeightedHardyOperator

/-! ### 3. Sharp Mixed Radial–Angular Bound for $\mathcal{H}^*_{hw}$ (Theorem 4) -/

section WeightedCesaroOperator

/-- **Upper bound for $\mathcal{H}^*_{hw}$ (`main.tex:308-328`)**: for $1 < p < \infty$,
$1 \le \bar p_2 \le \bar p_1 < \infty$, and a measurable weight $w \ge 0$ with
$\int_0^1 t^{-Q(1 - 1/p)} w(t)\,dt < \infty$,
$$\|\mathcal{H}^*_{hw} f\|_{L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)} \le
  |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}
  \left(\int_0^1 t^{-Q(1 - 1/p)} w(t)\,dt\right)
  \|f\|_{L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n)}.$$ -/
theorem weightedCesaroOp_mixedLp_le {n : ℕ} {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    {p pBar₁ pBar₂ : ℝ} (hp : 1 < p) (hpBar₂ : 1 ≤ pBar₂) (hpBar₂_le : pBar₂ ≤ pBar₁)
    (hw_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t)
      (Set.Ioo (0 : ℝ) 1) volume)
    {f : HeisenbergGroupN n → ℂ}
    (hf : MemKoranyiMixedLp f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) :
    MemKoranyiMixedLp (weightedCesaroOp n w f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ∧
    koranyiMixedLpNorm (weightedCesaroOp n w f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ≤
      koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t) *
        koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by
  have hpBar₁ : 1 ≤ pBar₁ := le_trans hpBar₂ hpBar₂_le
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hpBar₂_pos : 0 < pBar₂ := zero_lt_one.trans_le hpBar₂
  have hf₂ : MemKoranyiMixedLp f (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) :=
    hf.mono_exponent_right (ENNReal.ofReal_le_ofReal hpBar₂_le)
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let k : ℝ → ℝ := fun t ↦ t ^ (-(2 * n + 2 : ℝ)) * w t
  let K : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioo (0 : ℝ) 1 then t ^ (-(2 * n + 2 : ℝ)) * w t else 0
  let lam : ℝ → ℝ := fun t ↦ if 0 < t then t⁻¹ else 1
  have hk_meas : Measurable k := (measurable_id.pow_const _).mul hw_meas
  have hK_meas : Measurable K := hk_meas.ite measurableSet_Ioo measurable_const
  have hK_nonneg : ∀ t, 0 ≤ K t := fun t ↦ by
    dsimp only [K]; split_ifs with ht
    · exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (hw_nonneg t ht)
    · exact le_rfl
  have hlam_meas : Measurable lam := measurable_id.inv.ite measurableSet_Ioi measurable_const
  have hlam_pos : ∀ t, 0 < lam t := fun t ↦ by
    dsimp only [lam]; split_ifs with ht
    · exact inv_pos.mpr ht
    · exact zero_lt_one
  have hK_eq : Set.EqOn (fun t : ℝ ↦ K t * lam t ^ (-((2 * n + 2 : ℝ) / p)))
      (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t)
      (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
    have ht_pos : 0 < t := ht.1
    simp only [K, lam, ht, ht_pos, ↓reduceIte]
    rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le, neg_neg]
    calc t ^ (-(2 * n + 2 : ℝ)) * w t * t ^ ((2 * n + 2 : ℝ) / p)
        = (t ^ (-(2 * n + 2 : ℝ)) * t ^ ((2 * n + 2 : ℝ) / p)) * w t := by ring
      _ = t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t := by
            rw [← Real.rpow_add ht_pos]
            congr 2
            ring
  have hK_int : Integrable (fun t ↦ K t * lam t ^ (-((2 * n + 2 : ℝ) / p))) ν :=
    hw_int.congr_fun hK_eq.symm measurableSet_Ioo
  obtain ⟨hae_eq, hgm_meas⟩ := weightedIntegral_ae_eq_measurable hf₂.aestronglyMeasurable
    hk_meas hlam_meas (fun t ht ↦ by simp only [lam, ht.1, ↓reduceIte]; exact inv_pos.mpr ht.1)
  let gm : HeisenbergGroupN n → ℂ := fun η ↦
    ∫ t in Set.Ioo (0 : ℝ) 1, k t • hf₂.aestronglyMeasurable.mk f (dilation (lam t) η)
  have hTf_eq : weightedCesaroOp n w f =ᵐ[volume] gm := by
    filter_upwards [hae_eq] with η hη
    rw [weightedCesaroOp_def]
    have hlhs : ∫ t in Set.Ioo (0 : ℝ) 1,
        (t ^ (-(2 * n + 2 : ℝ)) * w t) • f (dilation t⁻¹ η) =
        ∫ t in Set.Ioo (0 : ℝ) 1, k t • f (dilation (lam t) η) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      simp only [k, lam, ht.1, ↓reduceIte]
    rw [hlhs]
    exact hη
  have hdom : ∀ η : HeisenbergGroupN n,
      ‖gm η‖ ≤ ∫ t, K t * ‖hf₂.aestronglyMeasurable.mk f (dilation (lam t) η)‖ ∂ν := fun η ↦ by
    dsimp only [gm]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [K, k, ht, ↓reduceIte, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (hw_nonneg t ht))]
  obtain ⟨hmem_gm, hle_gm⟩ := weightedDilationIntegral_mixedLp_le hp hpBar₂ hK_meas hK_nonneg
    hlam_meas hlam_pos hK_int hf₂ hgm_meas.aestronglyMeasurable hdom
  refine ⟨hmem_gm.congr_ae hTf_eq.symm, ?_⟩
  rw [koranyiMixedLpNorm_congr_ae hTf_eq]
  have hint_eq : ∫ t, K t * lam t ^ (-((2 * n + 2 : ℝ) / p)) ∂ν =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t :=
    setIntegral_congr_fun measurableSet_Ioo hK_eq
  rw [hint_eq] at hle_gm
  have hexp_le := koranyiMixedLpNorm_le_of_le_exponent_right hf (ENNReal.ofReal_le_ofReal hpBar₂_le)
  have h1 : ((ENNReal.ofReal pBar₂)⁻¹).toReal = pBar₂⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpBar₂_pos.le]
  have h2 : ((ENNReal.ofReal pBar₁)⁻¹).toReal = pBar₁⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpBar₁_pos.le]
  rw [h1, h2] at hexp_le
  have hint_nonneg : 0 ≤
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (hw_nonneg t ht)
  calc koranyiMixedLpNorm gm (ENNReal.ofReal p) (ENNReal.ofReal pBar₂)
      ≤ (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t) *
          koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := hle_gm
    _ ≤ (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t) *
          (koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
            koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) :=
        mul_le_mul_of_nonneg_left hexp_le hint_nonneg
    _ = koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
          (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t) *
          koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by ring

/-- **Upper bound for $\mathcal{H}^*_{hw}$ on radial functions** for *all*
$1 \le \bar p_1, \bar p_2 < \infty$ (without requiring $\bar p_2 \le \bar p_1$). -/
theorem weightedCesaroOp_radial_mixedLp_le {n : ℕ} {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    {p pBar₁ pBar₂ : ℝ} (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hpBar₂ : 1 ≤ pBar₂)
    (hw_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t)
      (Set.Ioo (0 : ℝ) 1) volume)
    {g₀ : ℝ → ℂ} (hg₀ : Measurable g₀)
    (hf : MemKoranyiMixedLp (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η))
      (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) :
    MemKoranyiMixedLp (weightedCesaroOp n w (fun η ↦ g₀ (koranyiNorm η)))
        (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ∧
    koranyiMixedLpNorm (weightedCesaroOp n w (fun η ↦ g₀ (koranyiNorm η)))
        (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ≤
      koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t) *
        koranyiMixedLpNorm (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η))
          (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hpBar₂_pos : 0 < pBar₂ := zero_lt_one.trans_le hpBar₂
  have hf_diag : MemKoranyiMixedLp (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η))
      (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := by
    have hpBar₁_ne : ENNReal.ofReal pBar₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₁_pos).ne'
    have hpBar₂_ne : ENNReal.ofReal pBar₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₂_pos).ne'
    have hrad_meas : AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (r : ℝ))
        (Measure.volumeIoiPow (2 * n + 1)) :=
      (hg₀.comp measurable_subtype_coe).aestronglyMeasurable
    rw [memKoranyiMixedLp_iff, eKoranyiMixedLpNorm_comp_koranyiNorm hrad_meas _ hpBar₂_ne]
    have h1 := hf.eKoranyiMixedLpNorm_lt_top
    rw [eKoranyiMixedLpNorm_comp_koranyiNorm hrad_meas _ hpBar₁_ne] at h1
    refine ⟨hf.aestronglyMeasurable, ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
        (measure_ne_top (koranyiSurfaceMeasure n) Set.univ)) ?_⟩
    rcases ENNReal.mul_lt_top_iff.mp h1 with ⟨_, h2⟩ | h0 | h0
    · exact h2
    · exact absurd h0 (ENNReal.rpow_pos (koranyiSurfaceMeasure_pos n)
        (measure_ne_top (koranyiSurfaceMeasure n) Set.univ)).ne'
    · rw [h0]; exact ENNReal.zero_lt_top
  obtain ⟨hmem, hle⟩ := weightedCesaroOp_mixedLp_le hw_meas hw_nonneg hp hpBar₂ le_rfl
    hw_int hf_diag
  refine ⟨hmem, ?_⟩
  have hrad_meas : AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ g₀ (r : ℝ))
      (Measure.volumeIoiPow (2 * n + 1)) :=
    (hg₀.comp measurable_subtype_coe).aestronglyMeasurable
  have hnorm_rel : koranyiMixedLpNorm (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η))
      (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) =
      koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        koranyiMixedLpNorm (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η))
          (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by
    have hpBar₁_ne : ENNReal.ofReal pBar₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₁_pos).ne'
    have hpBar₂_ne : ENNReal.ofReal pBar₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₂_pos).ne'
    rw [koranyiMixedLpNorm_comp_koranyiNorm hrad_meas _ hpBar₂_ne,
      koranyiMixedLpNorm_comp_koranyiNorm hrad_meas _ hpBar₁_ne,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hpBar₂_pos.le,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hpBar₁_pos.le,
      Real.rpow_sub (koranyiSphereArea_pos n)]
    have harea_ne : koranyiSphereArea n ^ pBar₁⁻¹ ≠ 0 :=
      (Real.rpow_pos_of_pos (koranyiSphereArea_pos n) _).ne'
    field_simp [harea_ne]
  have hint_nonneg : 0 ≤
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (hw_nonneg t ht)
  rw [hnorm_rel] at hle
  calc koranyiMixedLpNorm (weightedCesaroOp n w (fun η ↦ g₀ (koranyiNorm η)))
        (ENNReal.ofReal p) (ENNReal.ofReal pBar₂)
      ≤ 1 * (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t) *
          (koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
            koranyiMixedLpNorm (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η))
              (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) := by
        simpa [sub_self, Real.rpow_zero] using hle
    _ = koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
          (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t) *
          koranyiMixedLpNorm (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η))
            (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by ring

/-- **Extremizer lower bound for $\mathcal{H}^*_{hw}$ (`main.tex:351-368`)**: for
$0 < \varepsilon < 1$,
$$\|\mathcal{H}^*_{hw} f_\varepsilon\|_{L^p_{|x|_h} L^{\bar p_2}_\theta} \ge
  \left(\varepsilon^\varepsilon \int_\varepsilon^1 t^{-Q(1 - 1/p) + \varepsilon} w(t)\,dt\right)
  |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}
  \|f_\varepsilon\|_{L^p_{|x|_h} L^{\bar p_1}_\theta}.$$ -/
theorem weightedCesaroOp_extremizer_lower {n : ℕ} {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    {p pBar₁ pBar₂ ε : ℝ} (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hpBar₂ : 1 ≤ pBar₂)
    (hw_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t)
      (Set.Ioo (0 : ℝ) 1) volume)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (ε ^ ε * ∫ t in Set.Ioo ε 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p)) + ε) * w t) *
        koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        koranyiMixedLpNorm (fun η ↦ (extremizerFn n p ε η : ℂ))
          (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) ≤
      koranyiMixedLpNorm (weightedCesaroOp n w (fun η ↦ (extremizerFn n p ε η : ℂ)))
        (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hpBar₂_pos : 0 < pBar₂ := zero_lt_one.trans_le hpBar₂
  let c₀ : ℝ := ∫ t in Set.Ioo ε 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p)) + ε) * w t
  have hc₀_nonneg : 0 ≤ c₀ :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (lt_trans hε0 ht.1).le _)
        (hw_nonneg t ⟨lt_trans hε0 ht.1, ht.2⟩)
  let tailFn : HeisenbergGroupN n → ℝ := fun η ↦
    Set.indicator (Set.Ioi ε⁻¹) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p + ε))) (koranyiNorm η)
  have hpt : ∀ η : HeisenbergGroupN n,
      ‖(c₀ • tailFn) η‖ ≤
        ‖weightedCesaroOp n w (fun ζ ↦ (extremizerFn n p ε ζ : ℂ)) η‖ := by
    intro η
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hnorm : ε⁻¹ < koranyiNorm η
    · have hinv1 : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
      have hη_pos : 0 < koranyiNorm η := lt_trans (lt_trans zero_lt_one hinv1) hnorm
      have hm : koranyiNorm η ∈ Set.Ioi ε⁻¹ := hnorm
      have htail_val : tailFn η = koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε)) := by
        simp only [tailFn, Set.indicator_of_mem hm]
      let F_int : ℝ → ℝ := fun t ↦
        t ^ (-(2 * n + 2 : ℝ)) * extremizerFn n p ε (dilation t⁻¹ η) * w t
      have hF_int_on : IntegrableOn F_int (Set.Ioo (0 : ℝ) 1) volume := by
        refine hw_int.mono' (((measurable_id.pow_const _).mul
          ((measurable_extremizerFn n p ε).comp (continuous_dilation_prod.measurable.comp
            (measurable_id.inv.prodMk measurable_const)))).mul hw_meas).aestronglyMeasurable ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine ae_of_all _ fun t ht ↦ ?_
        dsimp only [F_int]
        have hnn : 0 ≤ t ^ (-(2 * n + 2 : ℝ)) * extremizerFn n p ε (dilation t⁻¹ η) * w t := by
          refine mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) ?_) (hw_nonneg t ht)
          rw [extremizerFn_def, extremizerProfile_def]
          exact Set.indicator_nonneg (fun r _ ↦ Real.rpow_nonneg (koranyiNorm_nonneg _) _) _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have ht_pos : 0 < t := ht.1
        have htinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
        calc t ^ (-(2 * n + 2 : ℝ)) * extremizerFn n p ε (dilation t⁻¹ η) * w t
            ≤ t ^ (-(2 * n + 2 : ℝ)) * t ^ ((2 * n + 2 : ℝ) / p) * w t := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
                (Real.rpow_nonneg ht_pos.le _)) (hw_nonneg t ht)
              rw [extremizerFn_def, extremizerProfile_def, koranyiNorm_dilation,
                abs_of_pos htinv_pos]
              by_cases hm1 : t⁻¹ * koranyiNorm η ∈ Set.Ioi (1 : ℝ)
              · rw [Set.indicator_of_mem hm1]
                have h1_lt : 1 < t⁻¹ * koranyiNorm η := hm1
                have hle1 : (t⁻¹ * koranyiNorm η) ^ (-((2 * n + 2 : ℝ) / p + ε)) ≤
                    (t⁻¹ * koranyiNorm η) ^ (-((2 * n + 2 : ℝ) / p)) :=
                  Real.rpow_le_rpow_of_exponent_le h1_lt.le (by linarith)
                refine hle1.trans ?_
                rw [Real.mul_rpow htinv_pos.le hη_pos.le, Real.inv_rpow ht_pos.le,
                  ← Real.rpow_neg ht_pos.le, neg_neg]
                have hη_gt1 : 1 ≤ koranyiNorm η := (lt_trans hinv1 hnorm).le
                have hη_rpow : koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p)) ≤ 1 :=
                  Real.rpow_le_one_of_one_le_of_nonpos hη_gt1
                    (by have := div_pos (by positivity : (0 : ℝ) < 2 * n + 2) hp_pos; linarith)
                exact mul_le_of_le_one_right (Real.rpow_nonneg ht_pos.le _) hη_rpow
              · rw [Set.indicator_of_notMem hm1]
                exact Real.rpow_nonneg ht_pos.le _
          _ = t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t := by
              rw [← Real.rpow_add ht_pos]
              congr 2
              ring
      have hF_nonneg : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, F_int t :=
        setIntegral_nonneg measurableSet_Ioo fun t ht ↦ by
          dsimp only [F_int]
          refine mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) ?_) (hw_nonneg t ht)
          rw [extremizerFn_def, extremizerProfile_def]
          exact Set.indicator_nonneg (fun r _ ↦ Real.rpow_nonneg (koranyiNorm_nonneg _) _) _
      have hmono_set : ∫ t in Set.Ioo ε 1, F_int t ≤ ∫ t in Set.Ioo (0 : ℝ) 1, F_int t := by
        refine setIntegral_mono_set hF_int_on ?_
          (ae_of_all _ fun _ hx ↦ Set.Ioo_subset_Ioo_left hε0.le hx)
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
        exact ae_of_all _ fun t ht ↦ by
          dsimp only [F_int]
          refine mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) ?_) (hw_nonneg t ht)
          rw [extremizerFn_def, extremizerProfile_def]
          exact Set.indicator_nonneg (fun r _ ↦ Real.rpow_nonneg (koranyiNorm_nonneg _) _) _
      have hF_eq_Ioo : Set.EqOn F_int
          (fun t : ℝ ↦
            koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε)) *
              (t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p)) + ε) * w t))
          (Set.Ioo ε 1) := fun t ht ↦ by
        have ht_pos : 0 < t := lt_trans hε0 ht.1
        have htinv_gt1 : 1 < t⁻¹ := (one_lt_inv₀ ht_pos).mpr ht.2
        have hη_gt1 : 1 < koranyiNorm η := lt_trans hinv1 hnorm
        have hprod1 : 1 < t⁻¹ * koranyiNorm η := one_lt_mul_of_lt_of_le htinv_gt1 hη_gt1.le
        have hmem1 : t⁻¹ * koranyiNorm η ∈ Set.Ioi (1 : ℝ) := hprod1
        dsimp only [F_int]
        rw [extremizerFn_def, extremizerProfile_def, koranyiNorm_dilation,
          abs_of_pos (inv_pos.mpr ht_pos), Set.indicator_of_mem hmem1,
          Real.mul_rpow (inv_pos.mpr ht_pos).le hη_pos.le,
          Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le, neg_neg]
        calc t ^ (-(2 * n + 2 : ℝ)) *
              (t ^ ((2 * n + 2 : ℝ) / p + ε) *
                koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε))) * w t
            = koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε)) *
                ((t ^ (-(2 * n + 2 : ℝ)) * t ^ ((2 * n + 2 : ℝ) / p + ε)) * w t) := by ring
          _ = koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε)) *
                (t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p)) + ε) * w t) := by
                rw [← Real.rpow_add ht_pos]
                congr 3
                ring
      have hsub_int : c₀ * tailFn η = ∫ t in Set.Ioo ε 1, F_int t := by
        rw [setIntegral_congr_fun measurableSet_Ioo hF_eq_Ioo, integral_const_mul, htail_val,
          mul_comm]
      have hH_val : weightedCesaroOp n w (fun ζ ↦ (extremizerFn n p ε ζ : ℂ)) η =
          ((∫ t in Set.Ioo (0 : ℝ) 1, F_int t : ℝ) : ℂ) := by
        rw [weightedCesaroOp_def]
        have hcongr : ∀ t : ℝ,
            (t ^ (-(2 * n + 2 : ℝ)) * w t) • (extremizerFn n p ε (dilation t⁻¹ η) : ℂ) =
              ((F_int t : ℝ) : ℂ) := fun t ↦ by
          dsimp only [F_int]
          rw [Complex.real_smul, ← Complex.ofReal_mul]
          congr 1
          ring
        simp_rw [hcongr]
        exact integral_ofReal
      have h0_le : 0 ≤ c₀ * tailFn η :=
        mul_nonneg hc₀_nonneg
          (Set.indicator_nonneg (fun r _ ↦ Real.rpow_nonneg (koranyiNorm_nonneg η) _) _)
      rw [hH_val, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0_le,
        abs_of_nonneg hF_nonneg, hsub_int]
      exact hmono_set
    · have hm : koranyiNorm η ∉ Set.Ioi ε⁻¹ := hnorm
      simp only [tailFn, Set.indicator_of_notMem hm, mul_zero, norm_zero, norm_nonneg]
  have htail_meas : AEStronglyMeasurable (c₀ • tailFn)
      (volume : Measure (HeisenbergGroupN n)) :=
    (measurable_const.mul (((measurable_id.pow_const _).indicator measurableSet_Ioi).comp
      measurable_koranyiNorm)).aestronglyMeasurable
  have hmem_H : MemKoranyiMixedLp
      (weightedCesaroOp n w (fun η ↦ (extremizerFn n p ε η : ℂ)))
      (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) :=
    (weightedCesaroOp_radial_mixedLp_le hw_meas hw_nonneg hp hpBar₁ hpBar₂ hw_int
      (Complex.continuous_ofReal.measurable.comp (measurable_extremizerProfile n p ε))
      ((memKoranyiMixedLp_ofReal_iff _ _ _).mpr
        (memKoranyiMixedLp_extremizerFn n hp_pos hε0 (ENNReal.ofReal pBar₁)))).1
  have hnorm_mono := koranyiMixedLpNorm_mono_ae
    (f := c₀ • tailFn)
    (g := weightedCesaroOp n w (fun η ↦ (extremizerFn n p ε η : ℂ)))
    htail_meas (ae_of_all _ hpt) hmem_H.eKoranyiMixedLpNorm_ne_top
  have htail_norm : koranyiMixedLpNorm (c₀ • tailFn) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) =
      c₀ * (koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) * (ε ^ ε) *
        koranyiMixedLpNorm (extremizerFn n p ε) (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) := by
    dsimp only [tailFn]
    rw [koranyiMixedLpNorm_const_smul
      (f := fun η : HeisenbergGroupN n ↦
        Set.indicator (Set.Ioi ε⁻¹) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p + ε))) (koranyiNorm η))
      c₀ (((measurable_id.pow_const _).indicator measurableSet_Ioi).comp
        measurable_koranyiNorm).aestronglyMeasurable,
      Real.norm_eq_abs, abs_of_nonneg hc₀_nonneg]
    congr 1
    exact tailRadialNorm_rpow n hp_pos hε0 hpBar₁_pos hpBar₂_pos
  rw [htail_norm] at hnorm_mono
  rw [koranyiMixedLpNorm_ofReal]
  calc (ε ^ ε * c₀) * koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        koranyiMixedLpNorm (extremizerFn n p ε) (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)
      = c₀ * (koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) * (ε ^ ε) *
          koranyiMixedLpNorm (extremizerFn n p ε) (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) := by
        ring
    _ ≤ koranyiMixedLpNorm (weightedCesaroOp n w (fun η ↦ (extremizerFn n p ε η : ℂ)))
          (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := hnorm_mono

/-- **Sharp mixed radial–angular operator norm of $\mathcal{H}^*_{hw}$ (Theorem 4, sphere-area
form)**: for $1 < p < \infty$, $1 \le \bar p_2 \le \bar p_1 < \infty$, and a measurable weight
$w \ge 0$ with $\int_0^1 t^{-Q(1 - 1/p)} w(t)\,dt < \infty$,
$$\|\mathcal{H}^*_{hw}\|_{L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n) \to
    L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)}
  = |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}
    \int_0^1 t^{-Q(1 - 1/p)} w(t)\,dt.$$ -/
theorem weightedCesaroOp_sharp_bound {n : ℕ} {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    {p pBar₁ pBar₂ : ℝ} (hp : 1 < p) (hpBar₂ : 1 ≤ pBar₂) (hpBar₂_le : pBar₂ ≤ pBar₁)
    (hw_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t)
      (Set.Ioo (0 : ℝ) 1) volume) :
    mixedOpNorm n (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) (ENNReal.ofReal pBar₂)
        (weightedCesaroOp n w) =
      koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpBar₁ : 1 ≤ pBar₁ := le_trans hpBar₂ hpBar₂_le
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpBar₁_ne0 : ENNReal.ofReal pBar₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₁_pos).ne'
  let c : ℝ → ℝ := fun ε ↦
    (ε ^ ε * ∫ t in Set.Ioo ε 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p)) + ε) * w t) *
      koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹)
  have htend : Tendsto c (𝓝[>] 0)
      (𝓝 (koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t)) := by
    have hlim := (tendsto_eps_rpow_integral_Ioo_rpow_add_mul hw_meas hw_int).mul
      (tendsto_const_nhds (x := koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹)))
    simpa [c, mul_comm] using hlim
  exact mixedOpNorm_eq_of_le_and_tendsto hp0 ENNReal.ofReal_ne_top hpBar₁_ne0
    (fun f hf ↦ (weightedCesaroOp_mixedLp_le hw_meas hw_nonneg hp hpBar₂ hpBar₂_le hw_int hf).2)
    zero_lt_one (fun ε η ↦ (extremizerFn n p ε η : ℂ)) c
    (fun ε hε0' _ ↦ (memKoranyiMixedLp_ofReal_iff _ _ _).mpr
      (memKoranyiMixedLp_extremizerFn n hp_pos hε0' _))
    (fun ε hε0' _ ↦ by
      rw [koranyiMixedLpNorm_ofReal]
      exact koranyiMixedLpNorm_extremizerFn_ne_zero n hp_pos hε0' hpBar₁_pos)
    (fun ε hε0' hε1' ↦
      weightedCesaroOp_extremizer_lower hw_meas hw_nonneg hp hpBar₁ hpBar₂ hw_int hε0' hε1')
    htend

/-- **Theorem 4 (`main.tex:294-300`)**: closed-form Gamma-function expression
for the sharp mixed radial–angular operator norm of $\mathcal{H}^*_{hw}$ for $n \ge 1$,
$1 < p < \infty$, $1 \le \bar p_2 \le \bar p_1 < \infty$, and a measurable weight $w \ge 0$
with $\int_0^1 t^{-Q(1 - 1/p)} w(t)\,dt < \infty$:
$$\|\mathcal{H}^*_{hw}\|_{L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n) \to
    L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)}
  = \left(\frac{2\pi^{n+1/2}\Gamma(n/2)}{\Gamma(n)\Gamma((n+1)/2)}\right)^{1/\bar p_2 - 1/\bar p_1}
    \int_0^1 t^{-Q(1 - 1/p)} w(t)\,dt.$$ -/
theorem weightedCesaroOp_sharp_bound_gamma {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    {p pBar₁ pBar₂ : ℝ} (hp : 1 < p) (hpBar₂ : 1 ≤ pBar₂) (hpBar₂_le : pBar₂ ≤ pBar₁)
    (hw_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t)
      (Set.Ioo (0 : ℝ) 1) volume) :
    mixedOpNorm n (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) (ENNReal.ofReal pBar₂)
        (weightedCesaroOp n w) =
      ((2 * Real.pi ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) / 2)) /
        (Real.Gamma n * Real.Gamma (((n : ℝ) + 1) / 2))) ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t := by
  rw [weightedCesaroOp_sharp_bound hw_meas hw_nonneg hp hpBar₂ hpBar₂_le hw_int,
    koranyiSphereArea_eq_gamma hn]
  congr 2
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n2 : (2 * (n : ℝ) + 2) = 2 * ((n : ℝ) + 1) := by ring
  rw [h2n2]
  field_simp [hn1]

end WeightedCesaroOperator

end Papers.arxiv_2304_11792
