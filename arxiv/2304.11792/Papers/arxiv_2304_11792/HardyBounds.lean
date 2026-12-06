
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

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Sharp Mixed Radial–Angular Bounds for $\mathcal{H}_h$ and $\mathcal{H}^*_h$ (Theorems 1 & 2)

This module proves Theorems 1 and 2 (`main.tex:160-285`) of
`arXiv:2304.11792v1`:

* **Theorem 1** (`hardyOp_mixedLp_le`, `hardyOp_sharp_bound`, `hardyOp_sharp_bound_gamma`):
  for $n \ge 1$ and $1 < p, \bar p_1, \bar p_2 < \infty$, the $n$-dimensional Heisenberg Hardy
  operator $\mathcal{H}_h$ maps $L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n) \to
  L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)$ with sharp operator norm
  $$\|\mathcal{H}_h\|_{L^p_{|x|_h} L^{\bar p_1}_\theta \to L^p_{|x|_h} L^{\bar p_2}_\theta}
    = \frac{p}{p - 1}\,|\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}
    = \frac{p}{p - 1}
      \left(\frac{2\pi^{n+1/2}\Gamma(n/2)}{\Gamma(n)\Gamma((n+1)/2)}\right)^{1/\bar p_2
        - 1/\bar p_1}.$$
* **Theorem 2** (`dualHardyOp_mixedLp_le`, `dualHardyOp_sharp_bound`,
  `dualHardyOp_sharp_bound_gamma`): for $n \ge 1$ and $1 < p, \bar p_1, \bar p_2 < \infty$, the
  dual Heisenberg Hardy operator $\mathcal{H}^*_h$ maps
  $L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n) \to
  L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)$ with sharp operator norm
  $$\|\mathcal{H}^*_h\|_{L^p_{|x|_h} L^{\bar p_1}_\theta \to L^p_{|x|_h} L^{\bar p_2}_\theta}
    = p\,|\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}
    = p\left(\frac{2\pi^{n+1/2}\Gamma(n/2)}{\Gamma(n)\Gamma((n+1)/2)}\right)^{1/\bar p_2
      - 1/\bar p_1}.$$

## Main declarations

* `Papers.arxiv_2304_11792.tendsto_self_rpow_self_nhdsGT_zero`,
  `Papers.arxiv_2304_11792.integral_rpow_Ioo`,
  `Papers.arxiv_2304_11792.integral_rpow_Ioi_of_lt`,
  `Papers.arxiv_2304_11792.koranyiMixedLpNorm_mono_ae`.
* `Papers.arxiv_2304_11792.hardyOp_mixedLp_le`,
  `Papers.arxiv_2304_11792.hardyOp_extremizer_lower`,
  `Papers.arxiv_2304_11792.hardyOp_sharp_bound`,
  `Papers.arxiv_2304_11792.hardyOp_sharp_bound_gamma` (Theorem 1).
* `Papers.arxiv_2304_11792.dualHardyOp_mixedLp_le`,
  `Papers.arxiv_2304_11792.dualHardyOp_extremizer_lower`,
  `Papers.arxiv_2304_11792.dualHardyOp_sharp_bound`,
  `Papers.arxiv_2304_11792.dualHardyOp_sharp_bound_gamma` (Theorem 2).

## Formalization notes

* In `main.tex:115, 163, 169`, the Korányi unit-ball volume $\Omega_Q$ is written with an extra
  factor of $2$, which shifts $|\mathbf{S}_{\mathbf{H}_n}| = Q \Omega_Q$ by a factor of $2$;
  `hardyOp_sharp_bound_gamma` and `dualHardyOp_sharp_bound_gamma` state the exact constant
  $|\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}$ (matching the paper when
  $\bar p_1 = \bar p_2$).
-/

public section

open Filter Function HeisenbergGroupN MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_11792

/-! ### 1. Calculus and Mixed-Norm Helpers -/

section CalculusHelpers

/-- $\lim_{\varepsilon \to 0^+} \varepsilon^\varepsilon = 1$. -/
theorem tendsto_self_rpow_self_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ ε ^ ε) (𝓝[>] 0) (𝓝 1) := by
  have hcomp := tendsto_rpow_neg_div.comp tendsto_inv_nhdsGT_zero
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp_apply]
  have hε_ne : ε ≠ 0 := hε.ne'
  have hexp : -(1 : ℝ) / ε⁻¹ = -ε := by field_simp [hε_ne]
  rw [hexp, Real.inv_rpow hε.le, ← Real.rpow_neg hε.le, neg_neg]

/-- Exact Bochner integral $\int_0^a t^s\,dt = \frac{a^{s+1}}{s+1}$ for $s > -1$ and $a \ge 0$. -/
theorem integral_rpow_Ioo {s a : ℝ} (hs : -1 < s) (ha : 0 ≤ a) :
    ∫ t in Set.Ioo (0 : ℝ) a, t ^ s = a ^ (s + 1) / (s + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha,
    integral_rpow (Or.inl hs), Real.zero_rpow (by linarith), sub_zero]

/-- Exact Bochner integral $\int_c^\infty t^s\,dt = \frac{-c^{s+1}}{s+1}$ for $s < -1$ and
$c > 0$. -/
theorem integral_rpow_Ioi_of_lt {s c : ℝ} (hs : s < -1) (hc : 0 < c) :
    ∫ t in Set.Ioi c, t ^ s = -c ^ (s + 1) / (s + 1) := by
  have hnum : 0 ≤ -c ^ (s + 1) / (s + 1) :=
    div_nonneg_of_nonpos (Left.neg_nonpos_iff.mpr (Real.rpow_nonneg hc.le _)) (by linarith)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ s) (volume.restrict (Set.Ioi c)) :=
    (measurable_id.pow_const s).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae
    (by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun t ht ↦ Real.rpow_nonneg (lt_trans hc ht).le s)
    hmeas,
    TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hs hc,
    ENNReal.toReal_ofReal hnum]

/-- Monotonicity of `koranyiMixedLpNorm` under almost-everywhere pointwise norm bounds. -/
theorem koranyiMixedLpNorm_mono_ae {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : HeisenbergGroupN n → E} {g : HeisenbergGroupN n → F}
    (hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n)))
    (hfg : ∀ᵐ η ∂(volume : Measure (HeisenbergGroupN n)), ‖f η‖ ≤ ‖g η‖)
    {p pBar : ℝ≥0∞} (hg_top : eKoranyiMixedLpNorm g p pBar ≠ ∞) :
    koranyiMixedLpNorm f p pBar ≤ koranyiMixedLpNorm g p pBar :=
  ENNReal.toReal_mono hg_top (eKoranyiMixedLpNorm_mono_ae hf hfg p pBar)

end CalculusHelpers

/-! ### 2. Sharp Mixed Radial–Angular Bound for $\mathcal{H}_h$ (Theorem 1) -/

section HardyOperator

private lemma unitKoranyiBallVol_toReal_ne_zero (n : ℕ) :
    (unitKoranyiBallVol n).toReal ≠ 0 := by
  intro h
  have hpos := koranyiSphereArea_pos n
  rw [koranyiSphereArea_eq, h, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma integrableOn_ball_one_radial_iff {n : ℕ} {φ : ℝ → ℂ} (hφ : Measurable φ) :
    IntegrableOn (fun ζ : HeisenbergGroupN n ↦ φ (koranyiNorm ζ))
        (Metric.ball (1 : HeisenbergGroupN n) 1) volume ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (2 * n + 1) • φ r) (Set.Ioo (0 : ℝ) 1) volume := by
  have hmeas1 : AEStronglyMeasurable (fun ζ : HeisenbergGroupN n ↦ φ (koranyiNorm ζ))
      (volume.restrict (Metric.ball (1 : HeisenbergGroupN n) 1)) :=
    (hφ.comp measurable_koranyiNorm).aestronglyMeasurable
  have hmeas2 : AEStronglyMeasurable (fun r : ℝ ↦ r ^ (2 * n + 1) • φ r)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((measurable_id.pow_const _).smul hφ).aestronglyMeasurable
  rw [IntegrableOn, Integrable, and_iff_right hmeas1, hasFiniteIntegral_iff_eNorm,
    IntegrableOn, Integrable, and_iff_right hmeas2, hasFiniteIntegral_iff_eNorm]
  have hlin : ∫⁻ ζ in Metric.ball (1 : HeisenbergGroupN n) 1, ‖φ (koranyiNorm ζ)‖ₑ =
      ENNReal.ofReal (koranyiSphereArea n) *
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, ‖r ^ (2 * n + 1) • φ r‖ₑ := by
    have hmeas_enorm : Measurable (fun ζ : HeisenbergGroupN n ↦ ‖φ (koranyiNorm ζ)‖ₑ) :=
      (hφ.comp measurable_koranyiNorm).eNorm
    rw [setLIntegral_ball_eq_lintegral_Ioo hmeas_enorm 1]
    have hcongr : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r ^ (2 * n + 1)) *
          ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
            ‖φ (koranyiNorm (dilation r (ω : HeisenbergGroupN n)))‖ₑ
            ∂koranyiSurfaceMeasure n =
          ENNReal.ofReal (koranyiSphereArea n) * ‖r ^ (2 * n + 1) • φ r‖ₑ := by
      intro r hr
      have hr0 : 0 < r := hr.1
      have hconst : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          ‖φ (koranyiNorm (dilation r (ω : HeisenbergGroupN n)))‖ₑ = ‖φ r‖ₑ := fun ω ↦ by
        rw [koranyiNorm_dilation, abs_of_pos hr0, koranyiNorm_coe_sphere, mul_one]
      simp_rw [hconst, lintegral_const]
      rw [← ENNReal.ofReal_toReal (measure_ne_top (koranyiSurfaceMeasure n) Set.univ),
        ← Measure.real, ← koranyiSphereArea_def, eNorm_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (pow_pos hr0 _)]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
      lintegral_const_mul (f := fun r : ℝ ↦ ‖r ^ (2 * n + 1) • φ r‖ₑ) _
        ((measurable_id.pow_const _).smul hφ).eNorm]
  rw [hlin, ENNReal.mul_lt_top_iff]
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (koranyiSphereArea n) :=
    ENNReal.ofReal_pos.mpr (koranyiSphereArea_pos n)
  constructor
  · rintro (⟨_, hb⟩ | ha0 | hb0)
    · exact hb
    · exact absurd ha0 hpos.ne'
    · rw [hb0]; exact ENNReal.zero_lt_top
  · exact fun h ↦ Or.inl ⟨ENNReal.ofReal_lt_top, h⟩

private lemma hardyOp_radial_formula {n : ℕ} {g₀ : ℝ → ℂ} (hg₀ : Measurable g₀)
    {η : HeisenbergGroupN n} (hη : η ≠ 1) :
    hardyOp n (fun ζ ↦ g₀ (koranyiNorm ζ)) η =
      ∫ r in Set.Ioo (0 : ℝ) 1,
        ((2 * n + 2 : ℝ) * r ^ (2 * n + 1)) • g₀ (r * koranyiNorm η) := by
  rw [hardyOp_eq_integral_ball_one _ hη]
  by_cases hint : IntegrableOn (fun ζ : HeisenbergGroupN n ↦ g₀ (koranyiNorm η * koranyiNorm ζ))
      (Metric.ball (1 : HeisenbergGroupN n) 1) volume
  · have hint' : IntegrableOn
        (fun ζ : HeisenbergGroupN n ↦ g₀ (koranyiNorm (dilation (koranyiNorm η) ζ)))
        (Metric.ball (1 : HeisenbergGroupN n) 1) volume := by
      refine hint.congr_fun (fun ζ _ ↦ ?_) measurableSet_ball
      dsimp only
      rw [koranyiNorm_dilation, abs_of_pos (koranyiNorm_pos_of_ne_one hη)]
    rw [setIntegral_ball_eq_integral_Ioo hint']
    have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        r ^ (2 * n + 1) •
          (∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
            g₀ (koranyiNorm (dilation (koranyiNorm η) (dilation r (ω : HeisenbergGroupN n))))
              ∂koranyiSurfaceMeasure n) =
          koranyiSphereArea n • (r ^ (2 * n + 1) • g₀ (r * koranyiNorm η)) := fun r hr ↦ by
      have hconst : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          g₀ (koranyiNorm (dilation (koranyiNorm η) (dilation r (ω : HeisenbergGroupN n)))) =
            g₀ (r * koranyiNorm η) := fun ω ↦ by
        rw [koranyiNorm_dilation, koranyiNorm_dilation,
          abs_of_pos (koranyiNorm_pos_of_ne_one hη), abs_of_pos hr.1,
          koranyiNorm_coe_sphere, mul_one, mul_comm (koranyiNorm η)]
      simp_rw [hconst, integral_const, ← koranyiSphereArea_def, smul_smul]
      rw [mul_comm (r ^ (2 * n + 1))]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    rw [koranyiSphereArea_eq, smul_smul, smul_smul]
    congr 1
    have hvol_ne := unitKoranyiBallVol_toReal_ne_zero n
    field_simp [hvol_ne]
  · have hnot1 : ¬ IntegrableOn (fun ζ : HeisenbergGroupN n ↦
        g₀ (koranyiNorm (dilation (koranyiNorm η) ζ)))
        (Metric.ball (1 : HeisenbergGroupN n) 1) volume := by
      intro h1
      refine hint (h1.congr_fun (fun ζ _ ↦ ?_) measurableSet_ball)
      dsimp only
      rw [koranyiNorm_dilation, abs_of_pos (koranyiNorm_pos_of_ne_one hη)]
    have hnot2 : ¬ IntegrableOn
        (fun r : ℝ ↦ ((2 * n + 2 : ℝ) * r ^ (2 * n + 1)) • g₀ (r * koranyiNorm η))
        (Set.Ioo (0 : ℝ) 1) volume := by
      intro h2
      have hrad : Measurable (fun r : ℝ ↦ g₀ (koranyiNorm η * r)) :=
        hg₀.comp (measurable_const.mul measurable_id)
      refine hint ((integrableOn_ball_one_radial_iff hrad).mpr ?_)
      have hscaled : IntegrableOn
          (fun r : ℝ ↦
            (2 * n + 2 : ℝ)⁻¹ •
              (((2 * n + 2 : ℝ) * r ^ (2 * n + 1)) • g₀ (r * koranyiNorm η)))
          (Set.Ioo (0 : ℝ) 1) volume :=
        h2.smul ((2 * n + 2 : ℝ)⁻¹)
      refine hscaled.congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
      have hq_ne : (2 * n + 2 : ℝ) ≠ 0 := by positivity
      simp only [smul_smul, mul_comm (koranyiNorm η)]
      congr 1
      field_simp [hq_ne]
    rw [integral_undef hnot1, integral_undef hnot2, smul_zero]

private lemma aestronglyMeasurable_hardyOp {n : ℕ} {f : HeisenbergGroupN n → ℂ}
    {p pBar : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) (hpBar : 1 ≤ pBar)
    (hf : MemKoranyiMixedLp f p pBar) :
    AEStronglyMeasurable (hardyOp n f) (volume : Measure (HeisenbergGroupN n)) := by
  classical
  let fm : HeisenbergGroupN n → ℂ := hf.aestronglyMeasurable.mk f
  have hfm_meas : Measurable fm := hf.aestronglyMeasurable.measurable_mk
  have hfm_ae : f =ᵐ[volume] fm := hf.aestronglyMeasurable.ae_eq_mk
  have hfm_mem : MemKoranyiMixedLp fm p pBar := hf.congr_ae hfm_ae
  have hH_eq : hardyOp n f = hardyOp n fm := by
    ext η
    by_cases hη : η = 1
    · subst hη; simp
    · rw [hardyOp_of_ne_one _ hη, hardyOp_of_ne_one _ hη]
      congr 1
      exact setIntegral_congr_ae measurableSet_ball (hfm_ae.mono fun _ h _ ↦ h)
  rw [hH_eq, ← hardyOp_koranyiSphericalMean hp1 hp hpBar hfm_mem]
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
  rw [hg_eq]
  let F : ℝ → ℂ := fun s ↦
    ∫ r in Set.Ioo (0 : ℝ) 1, ((2 * n + 2 : ℝ) * r ^ (2 * n + 1)) • g₀ (r * s)
  have hF_meas : Measurable F := by
    have hjoint : Measurable (fun q : ℝ × ℝ ↦
        ((2 * n + 2 : ℝ) * q.2 ^ (2 * n + 1)) • g₀ (q.2 * q.1)) :=
      (measurable_const.mul (measurable_snd.pow_const (2 * n + 1))).smul
        (hg₀_meas.comp (measurable_snd.mul measurable_fst))
    exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
  have hfun : hardyOp n (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η)) =
      fun η : HeisenbergGroupN n ↦ if η = 1 then 0 else F (koranyiNorm η) := by
    ext η
    by_cases hη : η = 1
    · subst hη; simp
    · simp only [hη, ↓reduceIte, hardyOp_radial_formula hg₀_meas hη, F]
  rw [hfun]
  exact (measurable_const.ite (measurableSet_singleton 1)
    (hF_meas.comp measurable_koranyiNorm)).aestronglyMeasurable

/-- **Upper bound for $\mathcal{H}_h$ (`main.tex:241-243`)**: for $1 < p < \infty$ and
$1 \le \bar p_1, \bar p_2 < \infty$,
$$\|\mathcal{H}_h f\|_{L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)} \le
  \frac{p}{p - 1}\,|\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}\,
  \|f\|_{L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n)}.$$ -/
theorem hardyOp_mixedLp_le {n : ℕ} {p pBar₁ pBar₂ : ℝ}
    (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hpBar₂ : 1 ≤ pBar₂)
    {f : HeisenbergGroupN n → ℂ}
    (hf : MemKoranyiMixedLp f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) :
    MemKoranyiMixedLp (hardyOp n f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ∧
    koranyiMixedLpNorm (hardyOp n f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ≤
      (p / (p - 1)) * koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_lt : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hp
  have hpBar₁_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal pBar₁ := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpBar₁
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let K : ℝ → ℝ := fun r ↦ if 0 < r then (2 * n + 2 : ℝ) * r ^ (2 * n + 1) else 0
  let lam : ℝ → ℝ := fun r ↦ if 0 < r then r else 1
  have hK_meas : Measurable K :=
    (measurable_const.mul (measurable_id.pow_const (2 * n + 1))).ite
      measurableSet_Ioi measurable_const
  have hK_nonneg : ∀ r, 0 ≤ K r := fun r ↦ by
    dsimp only [K]; split_ifs with hr
    · exact mul_nonneg (by positivity) (pow_nonneg hr.le _)
    · exact le_rfl
  have hlam_meas : Measurable lam :=
    measurable_id.ite measurableSet_Ioi measurable_const
  have hlam_pos : ∀ r, 0 < lam r := fun r ↦ by
    dsimp only [lam]; split_ifs with hr
    · exact hr
    · exact zero_lt_one
  have hexp_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      K r * lam r ^ (-((2 * n + 2 : ℝ) / p)) =
        (2 * n + 2 : ℝ) * r ^ ((2 * n + 2 : ℝ) * (1 - 1 / p) - 1) := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    simp only [K, lam, hr0, ↓reduceIte]
    rw [mul_assoc, ← Real.rpow_natCast r (2 * n + 1), ← Real.rpow_add hr0]
    congr 2
    push_cast
    ring
  have hexp_gt : -1 < (2 * n + 2 : ℝ) * (1 - 1 / p) - 1 := by
    have h1 : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp_pos).mpr hp)
    linarith [mul_pos (by positivity : (0 : ℝ) < 2 * n + 2) h1]
  have hK_int : Integrable (fun r ↦ K r * lam r ^ (-((2 * n + 2 : ℝ) / p))) ν := by
    have hpow_int : IntegrableOn
        (fun r : ℝ ↦ (2 * n + 2 : ℝ) * r ^ ((2 * n + 2 : ℝ) * (1 - 1 / p) - 1))
        (Set.Ioo (0 : ℝ) 1) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hexp_gt).const_mul _
    exact hpow_int.congr_fun (fun r hr ↦ (hexp_eq r hr).symm) measurableSet_Ioo
  have hint_val : ∫ r, K r * lam r ^ (-((2 * n + 2 : ℝ) / p)) ∂ν = p / (p - 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioo hexp_eq, integral_const_mul,
      integral_rpow_Ioo hexp_gt zero_le_one, Real.one_rpow]
    have hp_ne : p ≠ 0 := hp_pos.ne'
    have hpm1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    have hq_ne : (2 * n + 2 : ℝ) ≠ 0 := by positivity
    field_simp [hp_ne, hpm1_ne, hq_ne]
    ring
  have hrot : ∀ fm : HeisenbergGroupN n → ℂ, Measurable fm → f =ᵐ[volume] fm →
      hardyOp n (koranyiSphericalMean fm) = hardyOp n f := fun fm _ hfm_ae ↦ by
    rw [hardyOp_koranyiSphericalMean hp1_lt ENNReal.ofReal_ne_top hpBar₁_ge1
      (hf.congr_ae hfm_ae)]
    ext η
    by_cases hη : η = 1
    · subst hη; simp
    · rw [hardyOp_of_ne_one _ hη, hardyOp_of_ne_one _ hη]
      congr 1
      exact setIntegral_congr_ae measurableSet_ball (hfm_ae.symm.mono fun _ h _ ↦ h)
  have hdom : ∀ (g₀ : ℝ → ℂ) (η : HeisenbergGroupN n), Measurable g₀ →
      ‖hardyOp n (fun ζ ↦ g₀ (koranyiNorm ζ)) η‖ ≤
        ∫ r, K r * ‖g₀ (lam r * koranyiNorm η)‖ ∂ν := fun g₀ η hg₀ ↦ by
    by_cases hη : η = 1
    · subst hη; simp only [hardyOp_one, norm_zero]
      exact integral_nonneg fun r ↦ mul_nonneg (hK_nonneg r) (norm_nonneg _)
    · rw [hardyOp_radial_formula hg₀ hη]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hr0 : 0 < r := hr.1
      simp only [K, lam, hr0, ↓reduceIte, norm_smul, Real.norm_eq_abs]
      rw [abs_of_pos (mul_pos (by positivity : (0 : ℝ) < 2 * n + 2) (pow_pos hr0 _))]
  obtain ⟨hmem, hle⟩ := radialKernel_mixedLp_bound hp hpBar₁ hpBar₂ hK_meas hK_nonneg
    hlam_meas hlam_pos hK_int hf (aestronglyMeasurable_hardyOp hp1_lt ENNReal.ofReal_ne_top
      hpBar₁_ge1 hf) hrot hdom
  refine ⟨hmem, ?_⟩
  rw [hint_val] at hle
  calc koranyiMixedLpNorm (hardyOp n f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂)
      ≤ koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) * (p / (p - 1)) *
          koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := hle
    _ = (p / (p - 1)) * koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
          koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by ring

private lemma extremizerProfile_nonneg {n : ℕ} {p ε r : ℝ} (hr : 0 ≤ r) :
    0 ≤ extremizerProfile n p ε r := by
  rw [extremizerProfile_def]
  by_cases h1 : 1 < r
  · have hm : r ∈ Set.Ioi (1 : ℝ) := h1
    rw [Set.indicator_of_mem hm]
    exact Real.rpow_nonneg hr _
  · have hm : r ∉ Set.Ioi (1 : ℝ) := h1
    rw [Set.indicator_of_notMem hm]

private lemma extremizerProfile_le_one {n : ℕ} {p ε r : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    extremizerProfile n p ε r ≤ 1 := by
  rw [extremizerProfile_def]
  by_cases h1 : 1 < r
  · have hm : r ∈ Set.Ioi (1 : ℝ) := h1
    rw [Set.indicator_of_mem hm]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1.le
      (by have := div_pos (by positivity : (0 : ℝ) < 2 * n + 2) hp; linarith)
  · have hm : r ∉ Set.Ioi (1 : ℝ) := h1
    rw [Set.indicator_of_notMem hm]
    exact zero_le_one

/-- **Extremizer lower bound for $\mathcal{H}_h$ (`main.tex:258-269`)**: for
$0 < \varepsilon < \min(1, Q(1 - 1/p))$,
$$\|\mathcal{H}_h f_\varepsilon\|_{L^p_{|x|_h} L^{\bar p_2}_\theta} \ge
  \varepsilon^\varepsilon \frac{1 - \varepsilon^{Q(1 - 1/p) - \varepsilon}}
    {1 - 1/p - \varepsilon/Q}\,
  |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}\,
  \|f_\varepsilon\|_{L^p_{|x|_h} L^{\bar p_1}_\theta}.$$ -/
theorem hardyOp_extremizer_lower {n : ℕ} {p pBar₁ pBar₂ ε : ℝ}
    (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hpBar₂ : 1 ≤ pBar₂)
    (hε0 : 0 < ε) (hε1 : ε < min 1 ((2 * n + 2 : ℝ) * (1 - 1 / p))) :
    (ε ^ ε) *
        ((1 - ε ^ ((2 * n + 2 : ℝ) * (1 - 1 / p) - ε)) /
          (1 - 1 / p - ε / (2 * n + 2 : ℝ))) *
        koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        koranyiMixedLpNorm (fun η ↦ (extremizerFn n p ε η : ℂ))
          (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) ≤
      koranyiMixedLpNorm (hardyOp n (fun η ↦ (extremizerFn n p ε η : ℂ)))
        (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hpBar₂_pos : 0 < pBar₂ := zero_lt_one.trans_le hpBar₂
  have hε_lt1 : ε < 1 := lt_of_lt_of_le hε1 (min_le_left _ _)
  have hε_ltQ : ε < (2 * n + 2 : ℝ) * (1 - 1 / p) := lt_of_lt_of_le hε1 (min_le_right _ _)
  have hden_pos : 0 < 1 - 1 / p - ε / (2 * n + 2 : ℝ) := by
    have hq_pos : (0 : ℝ) < 2 * n + 2 := by positivity
    have hdiv : ε / (2 * n + 2 : ℝ) < 1 - 1 / p :=
      (div_lt_iff₀ hq_pos).mpr (by linarith)
    linarith
  have hc₀_nonneg : 0 ≤ (1 - ε ^ ((2 * n + 2 : ℝ) * (1 - 1 / p) - ε)) /
      (1 - 1 / p - ε / (2 * n + 2 : ℝ)) :=
    div_nonneg (sub_nonneg.mpr (Real.rpow_le_one hε0.le hε_lt1.le (by linarith))) hden_pos.le
  let c₀ : ℝ := (1 - ε ^ ((2 * n + 2 : ℝ) * (1 - 1 / p) - ε)) /
    (1 - 1 / p - ε / (2 * n + 2 : ℝ))
  let tailFn : HeisenbergGroupN n → ℝ := fun η ↦
    Set.indicator (Set.Ioi ε⁻¹) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p + ε))) (koranyiNorm η)
  have hpt : ∀ η : HeisenbergGroupN n,
      ‖(c₀ • tailFn) η‖ ≤ ‖hardyOp n (fun ζ ↦ (extremizerFn n p ε ζ : ℂ)) η‖ := by
    intro η
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hnorm : ε⁻¹ < koranyiNorm η
    · let s : ℝ := (2 * n + 2 : ℝ) * (1 - 1 / p) - ε - 1
      have hinv1 : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε_lt1
      have hη_pos : 0 < koranyiNorm η := lt_trans (lt_trans zero_lt_one hinv1) hnorm
      have hη : η ≠ 1 := fun h ↦ by subst h; simp at hη_pos
      have hm : koranyiNorm η ∈ Set.Ioi ε⁻¹ := hnorm
      have htail_val : tailFn η = koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε)) := by
        simp only [tailFn, Set.indicator_of_mem hm]
      let F_int : ℝ → ℝ := fun r ↦
        (2 * n + 2 : ℝ) * r ^ (2 * n + 1) * extremizerProfile n p ε (r * koranyiNorm η)
      have hF_meas : Measurable F_int :=
        (measurable_const.mul (measurable_id.pow_const _)).mul
          ((measurable_extremizerProfile n p ε).comp (measurable_id.mul measurable_const))
      have hF_int_on : IntegrableOn F_int (Set.Ioo (0 : ℝ) 1) volume := by
        refine IntegrableOn.of_bound (by simp) hF_meas.aestronglyMeasurable (2 * n + 2 : ℝ) ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine ae_of_all _ fun r hr ↦ ?_
        have hnn : 0 ≤ F_int r :=
          mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr.1.le _))
            (extremizerProfile_nonneg (mul_nonneg hr.1.le hη_pos.le))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc F_int r
            ≤ (2 * n + 2 : ℝ) * 1 ^ (2 * n + 1) * 1 :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left
                  ((pow_le_one₀ hr.1.le hr.2.le).trans_eq (one_pow _).symm) (by positivity))
                (extremizerProfile_le_one hp_pos hε0)
                (extremizerProfile_nonneg (mul_nonneg hr.1.le hη_pos.le))
                (by positivity)
          _ = 2 * n + 2 := by ring
      have hF_nonneg : 0 ≤ ∫ r in Set.Ioo (0 : ℝ) 1, F_int r :=
        setIntegral_nonneg measurableSet_Ioo fun r hr ↦
          mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr.1.le _))
            (extremizerProfile_nonneg (mul_nonneg hr.1.le hη_pos.le))
      have hmono_set : ∫ r in Set.Ioo ε 1, F_int r ≤ ∫ r in Set.Ioo (0 : ℝ) 1, F_int r := by
        refine setIntegral_mono_set hF_int_on ?_
          (ae_of_all _ fun _ hx ↦ Set.Ioo_subset_Ioo_left hε0.le hx)
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
        exact ae_of_all _ fun r hr ↦
          mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr.1.le _))
            (extremizerProfile_nonneg (mul_nonneg hr.1.le hη_pos.le))
      have hF_eq_Ioo : Set.EqOn F_int
          (fun r : ℝ ↦
            ((2 * n + 2 : ℝ) * koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε))) * r ^ s)
          (Set.Ioo ε 1) := fun r hr ↦ by
        have hr_pos : 0 < r := lt_trans hε0 hr.1
        have hprod1 : 1 < r * koranyiNorm η := by
          calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε0.ne').symm
            _ < r * koranyiNorm η := mul_lt_mul'' hr.1 hnorm hε0.le (inv_nonneg.mpr hε0.le)
        have hmem1 : r * koranyiNorm η ∈ Set.Ioi (1 : ℝ) := hprod1
        dsimp only [F_int]
        rw [extremizerProfile_def, Set.indicator_of_mem hmem1,
          Real.mul_rpow hr_pos.le hη_pos.le, ← Real.rpow_natCast r (2 * n + 1)]
        calc (2 * n + 2 : ℝ) * r ^ ((2 * n + 1 : ℕ) : ℝ) *
              (r ^ (-((2 * n + 2 : ℝ) / p + ε)) *
                koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε)))
            = ((2 * n + 2 : ℝ) * koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε))) *
                (r ^ ((2 * n + 1 : ℕ) : ℝ) * r ^ (-((2 * n + 2 : ℝ) / p + ε))) := by ring
          _ = ((2 * n + 2 : ℝ) * koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε))) * r ^ s := by
                rw [← Real.rpow_add hr_pos]
                congr 2
                dsimp only [s]
                push_cast
                ring
      have hs_ne : s ≠ -1 := by
        dsimp only [s]; linarith
      have hzero : (0 : ℝ) ∉ Set.uIcc ε 1 := by
        rw [Set.uIcc_of_le hε_lt1.le]; simp [hε0.not_ge]
      have hsub_int : c₀ * tailFn η = ∫ r in Set.Ioo ε 1, F_int r := by
        rw [setIntegral_congr_fun measurableSet_Ioo hF_eq_Ioo, integral_const_mul, htail_val,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε_lt1.le,
          integral_rpow (Or.inr ⟨hs_ne, hzero⟩), Real.one_rpow]
        have hs_exp : s + 1 = (2 * (n : ℝ) + 2) * (1 - 1 / p) - ε := by dsimp only [s]; ring
        have hq_ne : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
        have hden_eq : (2 * (n : ℝ) + 2) * (1 - 1 / p - ε / (2 * (n : ℝ) + 2)) =
            (2 * (n : ℝ) + 2) * (1 - 1 / p) - ε := by
          field_simp [hq_ne]
        dsimp only [c₀]
        rw [hs_exp, ← hden_eq]
        field_simp [hq_ne, hden_pos.ne']
      have hH_val : hardyOp n (fun ζ ↦ (extremizerFn n p ε ζ : ℂ)) η =
          ((∫ r in Set.Ioo (0 : ℝ) 1, F_int r : ℝ) : ℂ) := by
        have hfn_eq : (fun ζ ↦ (extremizerFn n p ε ζ : ℂ)) =
            fun ζ ↦ (extremizerProfile n p ε (koranyiNorm ζ) : ℂ) := rfl
        rw [hfn_eq, hardyOp_radial_formula (g₀ := fun r : ℝ ↦ (extremizerProfile n p ε r : ℂ))
          (Complex.continuous_ofReal.measurable.comp (measurable_extremizerProfile n p ε)) hη]
        have hcongr : ∀ r : ℝ,
            ((2 * n + 2 : ℝ) * r ^ (2 * n + 1)) •
                (extremizerProfile n p ε (r * koranyiNorm η) : ℂ) =
              ((F_int r : ℝ) : ℂ) := fun r ↦ by
          dsimp only [F_int]
          rw [Complex.real_smul, ← Complex.ofReal_mul]
        simp_rw [hcongr]
        exact integral_ofReal
      have h0_le : 0 ≤ c₀ * tailFn η :=
        mul_nonneg hc₀_nonneg
          (Set.indicator_nonneg (fun r _hr ↦ Real.rpow_nonneg (koranyiNorm_nonneg η) _) _)
      rw [hH_val, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg h0_le, abs_of_nonneg hF_nonneg, hsub_int]
      exact hmono_set
    · have hm : koranyiNorm η ∉ Set.Ioi ε⁻¹ := hnorm
      simp only [tailFn, Set.indicator_of_notMem hm, mul_zero, norm_zero, norm_nonneg]
  have htail_meas : AEStronglyMeasurable (c₀ • tailFn)
      (volume : Measure (HeisenbergGroupN n)) :=
    (measurable_const.mul (((measurable_id.pow_const _).indicator measurableSet_Ioi).comp
      measurable_koranyiNorm)).aestronglyMeasurable
  have hmem_H : MemKoranyiMixedLp (hardyOp n (fun η ↦ (extremizerFn n p ε η : ℂ)))
      (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) :=
    (hardyOp_mixedLp_le hp hpBar₁ hpBar₂
      ((memKoranyiMixedLp_ofReal_iff _ _ _).mpr
        (memKoranyiMixedLp_extremizerFn n hp_pos hε0 (ENNReal.ofReal pBar₁)))).1
  have hnorm_mono := koranyiMixedLpNorm_mono_ae
    (f := c₀ • tailFn) (g := hardyOp n (fun η ↦ (extremizerFn n p ε η : ℂ)))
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
  calc (ε ^ ε) * c₀ * koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        koranyiMixedLpNorm (extremizerFn n p ε) (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)
      = c₀ * (koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) * (ε ^ ε) *
          koranyiMixedLpNorm (extremizerFn n p ε) (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) := by
        ring
    _ ≤ koranyiMixedLpNorm (hardyOp n (fun η ↦ (extremizerFn n p ε η : ℂ)))
          (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := hnorm_mono

/-- **Sharp mixed radial–angular operator norm of $\mathcal{H}_h$ (Theorem 1, sphere-area form)**:
for $1 < p < \infty$ and $1 \le \bar p_1, \bar p_2 < \infty$,
$$\|\mathcal{H}_h\|_{L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n) \to
    L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)}
  = \frac{p}{p - 1}\,|\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}.$$ -/
theorem hardyOp_sharp_bound {n : ℕ} {p pBar₁ pBar₂ : ℝ}
    (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hpBar₂ : 1 ≤ pBar₂) :
    mixedOpNorm n (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) (ENNReal.ofReal pBar₂) (hardyOp n) =
      (p / (p - 1)) * koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpBar₁_ne0 : ENNReal.ofReal pBar₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₁_pos).ne'
  have hε₀ : 0 < min 1 ((2 * n + 2 : ℝ) * (1 - 1 / p)) := by
    refine lt_min zero_lt_one (mul_pos (by positivity) ?_)
    exact sub_pos.mpr ((div_lt_one hp_pos).mpr hp)
  let c : ℝ → ℝ := fun ε ↦
    (ε ^ ε) *
      ((1 - ε ^ ((2 * n + 2 : ℝ) * (1 - 1 / p) - ε)) /
        (1 - 1 / p - ε / (2 * n + 2 : ℝ))) *
      koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹)
  have htend : Tendsto c (𝓝[>] 0)
      (𝓝 ((p / (p - 1)) * koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹))) := by
    have hα : 0 < (2 * n + 2 : ℝ) * (1 - 1 / p) :=
      mul_pos (by positivity) (sub_pos.mpr ((div_lt_one hp_pos).mpr hp))
    have hpow0 : Tendsto (fun ε : ℝ ↦ ε ^ ((2 * n + 2 : ℝ) * (1 - 1 / p) - ε)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 ^ q.2)
          (0, (2 * n + 2 : ℝ) * (1 - 1 / p)) :=
        Real.continuousAt_rpow (p := (0, (2 * n + 2 : ℝ) * (1 - 1 / p))) (Or.inr hα)
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hsub : Tendsto (fun ε : ℝ ↦ (2 * n + 2 : ℝ) * (1 - 1 / p) - ε) (𝓝[>] 0)
          (𝓝 ((2 * n + 2 : ℝ) * (1 - 1 / p))) := by
        simpa using (tendsto_const_nhds (x := (2 * n + 2 : ℝ) * (1 - 1 / p))).sub hid
      have hpair : Tendsto (fun ε : ℝ ↦ (ε, (2 * n + 2 : ℝ) * (1 - 1 / p) - ε)) (𝓝[>] 0)
          (𝓝 (0, (2 * n + 2 : ℝ) * (1 - 1 / p))) :=
        hid.prodMk_nhds hsub
      have hcomp : Tendsto (fun ε : ℝ ↦ ε ^ ((2 * n + 2 : ℝ) * (1 - 1 / p) - ε)) (𝓝[>] 0)
          (𝓝 (0 ^ ((2 * n + 2 : ℝ) * (1 - 1 / p)))) := hcont.tendsto.comp hpair
      rwa [Real.zero_rpow hα.ne'] at hcomp
    have hnum : Tendsto (fun ε : ℝ ↦ 1 - ε ^ ((2 * n + 2 : ℝ) * (1 - 1 / p) - ε))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hpow0
    have hden : Tendsto (fun ε : ℝ ↦ 1 - 1 / p - ε / (2 * n + 2 : ℝ))
        (𝓝[>] 0) (𝓝 (1 - 1 / p)) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hdiv0 : Tendsto (fun ε : ℝ ↦ ε / (2 * n + 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hid.div_const (2 * n + 2 : ℝ)
      simpa using tendsto_const_nhds.sub hdiv0
    have h1mp_ne : 1 - 1 / p ≠ 0 := (sub_pos.mpr ((div_lt_one hp_pos).mpr hp)).ne'
    have hquot : Tendsto (fun ε : ℝ ↦
        (1 - ε ^ ((2 * n + 2 : ℝ) * (1 - 1 / p) - ε)) /
          (1 - 1 / p - ε / (2 * n + 2 : ℝ))) (𝓝[>] 0) (𝓝 (p / (p - 1))) := by
      have hq := hnum.div hden h1mp_ne
      have heq : 1 / (1 - 1 / p) = p / (p - 1) := by
        have hp_ne : p ≠ 0 := hp_pos.ne'
        have hpm1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
        field_simp [hp_ne, hpm1_ne]
      rwa [heq] at hq
    simpa [c] using (tendsto_self_rpow_self_nhdsGT_zero.mul hquot).mul tendsto_const_nhds
  exact mixedOpNorm_eq_of_le_and_tendsto hp0 ENNReal.ofReal_ne_top hpBar₁_ne0
    (fun f hf ↦ (hardyOp_mixedLp_le hp hpBar₁ hpBar₂ hf).2)
    hε₀ (fun ε η ↦ (extremizerFn n p ε η : ℂ)) c
    (fun ε hε0' _ ↦ (memKoranyiMixedLp_ofReal_iff _ _ _).mpr
      (memKoranyiMixedLp_extremizerFn n hp_pos hε0' _))
    (fun ε hε0' _ ↦ by
      rw [koranyiMixedLpNorm_ofReal]
      exact koranyiMixedLpNorm_extremizerFn_ne_zero n hp_pos hε0' hpBar₁_pos)
    (fun ε hε0' hε1' ↦ hardyOp_extremizer_lower hp hpBar₁ hpBar₂ hε0' hε1')
    htend

/-- **Theorem 1 (`main.tex:160-165`)**: closed-form Gamma-function expression
for the sharp mixed radial–angular operator norm of $\mathcal{H}_h$ for $n \ge 1$ and
$1 < p, \bar p_1, \bar p_2 < \infty$:
$$\|\mathcal{H}_h\|_{L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n) \to
    L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)}
  = \frac{p}{p - 1}
    \left(\frac{2\pi^{n+1/2}\Gamma(n/2)}{\Gamma(n)\Gamma((n+1)/2)}\right)^{1/\bar p_2
      - 1/\bar p_1}.$$ -/
theorem hardyOp_sharp_bound_gamma {n : ℕ} (hn : 1 ≤ n) {p pBar₁ pBar₂ : ℝ}
    (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hpBar₂ : 1 ≤ pBar₂) :
    mixedOpNorm n (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) (ENNReal.ofReal pBar₂) (hardyOp n) =
      (p / (p - 1)) *
        ((2 * Real.pi ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) / 2)) /
          (Real.Gamma n * Real.Gamma (((n : ℝ) + 1) / 2))) ^ (pBar₂⁻¹ - pBar₁⁻¹) := by
  rw [hardyOp_sharp_bound hp hpBar₁ hpBar₂, koranyiSphereArea_eq_gamma hn]
  congr 2
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n2 : (2 * (n : ℝ) + 2) = 2 * ((n : ℝ) + 1) := by ring
  rw [h2n2]
  field_simp [hn1]

end HardyOperator

/-! ### 3. Sharp Mixed Radial–Angular Bound for $\mathcal{H}^*_h$ (Theorem 2) -/

section DualHardyOperator

private lemma setIntegral_compl_ball_one_eq_integral_Ioi {n : ℕ}
    {f : HeisenbergGroupN n → ℂ}
    (hf : IntegrableOn f (Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ volume) :
    ∫ ζ in (Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ, f ζ =
      ∫ r in Set.Ioi (1 : ℝ), r ^ (2 * n + 1) •
        ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          f (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n := by
  have hint : Integrable ((Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ.indicator f) volume :=
    hf.integrable_indicator measurableSet_ball.compl
  rw [← integral_indicator measurableSet_ball.compl,
    integral_eq_integral_Ioi_integral_koranyiSurface _ hint]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      r ^ (2 * n + 1) •
        ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          (Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ.indicator f
            (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n =
        (Set.Ici (1 : ℝ)).indicator (fun r : ℝ ↦ r ^ (2 * n + 1) •
          ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
            f (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n) r := by
    intro r hr
    have hmem : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
        dilation r (ω : HeisenbergGroupN n) ∈ (Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ ↔
          1 ≤ r := fun ω ↦ by
      rw [mem_compl_iff, Metric.mem_ball, dist_one_right, koranyiNorm_dilation, abs_of_pos hr,
        koranyiNorm_coe_sphere, mul_one, not_lt]
    by_cases hr1 : 1 ≤ r
    · rw [Set.indicator_of_mem (mem_Ici.mpr hr1)]
      simp_rw [Set.indicator_of_mem ((hmem _).mpr hr1)]
    · rw [Set.indicator_of_notMem (by simpa using hr1)]
      simp_rw [Set.indicator_of_notMem ((not_congr (hmem _)).mpr hr1)]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr zero_lt_one),
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

private lemma integrableOn_compl_ball_one_radial_iff {n : ℕ} {φ : ℝ → ℂ} (hφ : Measurable φ) :
    IntegrableOn (fun ζ : HeisenbergGroupN n ↦ φ (koranyiNorm ζ))
        (Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ volume ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (2 * n + 1) • φ r) (Set.Ioi (1 : ℝ)) volume := by
  have hmeas1 : AEStronglyMeasurable (fun ζ : HeisenbergGroupN n ↦ φ (koranyiNorm ζ))
      (volume.restrict (Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ) :=
    (hφ.comp measurable_koranyiNorm).aestronglyMeasurable
  have hmeas2 : AEStronglyMeasurable (fun r : ℝ ↦ r ^ (2 * n + 1) • φ r)
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    ((measurable_id.pow_const _).smul hφ).aestronglyMeasurable
  rw [IntegrableOn, Integrable, and_iff_right hmeas1, hasFiniteIntegral_iff_eNorm,
    IntegrableOn, Integrable, and_iff_right hmeas2, hasFiniteIntegral_iff_eNorm]
  have hlin : ∫⁻ ζ in (Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ,
        ‖φ (koranyiNorm ζ)‖ₑ =
      ENNReal.ofReal (koranyiSphereArea n) *
        ∫⁻ r in Set.Ioi (1 : ℝ), ‖r ^ (2 * n + 1) • φ r‖ₑ := by
    have hmeas_enorm : Measurable (fun ζ : HeisenbergGroupN n ↦ ‖φ (koranyiNorm ζ)‖ₑ) :=
      (hφ.comp measurable_koranyiNorm).eNorm
    rw [setLIntegral_compl_ball_eq_lintegral_Ioi hmeas_enorm zero_le_one]
    have hcongr : ∀ r ∈ Set.Ioi (1 : ℝ),
        ENNReal.ofReal (r ^ (2 * n + 1)) *
          ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
            ‖φ (koranyiNorm (dilation r (ω : HeisenbergGroupN n)))‖ₑ
            ∂koranyiSurfaceMeasure n =
          ENNReal.ofReal (koranyiSphereArea n) * ‖r ^ (2 * n + 1) • φ r‖ₑ := by
      intro r hr
      have hr0 : 0 < r := lt_trans zero_lt_one hr
      have hconst : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          ‖φ (koranyiNorm (dilation r (ω : HeisenbergGroupN n)))‖ₑ = ‖φ r‖ₑ := fun ω ↦ by
        rw [koranyiNorm_dilation, abs_of_pos hr0, koranyiNorm_coe_sphere, mul_one]
      simp_rw [hconst, lintegral_const]
      rw [← ENNReal.ofReal_toReal (measure_ne_top (koranyiSurfaceMeasure n) Set.univ),
        ← Measure.real, ← koranyiSphereArea_def, eNorm_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (pow_pos hr0 _)]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_const_mul (f := fun r : ℝ ↦ ‖r ^ (2 * n + 1) • φ r‖ₑ) _
        ((measurable_id.pow_const _).smul hφ).eNorm]
  rw [hlin, ENNReal.mul_lt_top_iff]
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (koranyiSphereArea n) :=
    ENNReal.ofReal_pos.mpr (koranyiSphereArea_pos n)
  constructor
  · rintro (⟨_, hb⟩ | ha0 | hb0)
    · exact hb
    · exact absurd ha0 hpos.ne'
    · rw [hb0]; exact ENNReal.zero_lt_top
  · exact fun h ↦ Or.inl ⟨ENNReal.ofReal_lt_top, h⟩

private lemma dualHardyOp_radial_formula {n : ℕ} {g₀ : ℝ → ℂ} (hg₀ : Measurable g₀)
    {η : HeisenbergGroupN n} (hη : η ≠ 1) :
    dualHardyOp n (fun ζ ↦ g₀ (koranyiNorm ζ)) η =
      ∫ r in Set.Ioi (1 : ℝ), ((2 * n + 2 : ℝ) * r⁻¹) • g₀ (r * koranyiNorm η) := by
  rw [dualHardyOp_eq_integral_compl_ball_one _ hη]
  let φ : ℝ → ℂ := fun r ↦ r ^ (-(2 * n + 2 : ℝ)) • g₀ (koranyiNorm η * r)
  have hφ : Measurable φ :=
    (measurable_id.pow_const _).smul (hg₀.comp (measurable_const.mul measurable_id))
  by_cases hint : IntegrableOn (fun ζ : HeisenbergGroupN n ↦ φ (koranyiNorm ζ))
      (Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ volume
  · have hint' : IntegrableOn
        (fun ζ : HeisenbergGroupN n ↦
          koranyiNorm ζ ^ (-(2 * n + 2 : ℝ)) • g₀ (koranyiNorm (dilation (koranyiNorm η) ζ)))
        (Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ volume := by
      refine hint.congr_fun (fun ζ _ ↦ ?_) measurableSet_ball.compl
      dsimp only [φ]
      rw [koranyiNorm_dilation, abs_of_pos (koranyiNorm_pos_of_ne_one hη)]
    rw [setIntegral_compl_ball_one_eq_integral_Ioi hint']
    have hinner : ∀ r ∈ Set.Ioi (1 : ℝ),
        r ^ (2 * n + 1) •
          ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
            koranyiNorm (dilation r (ω : HeisenbergGroupN n)) ^ (-(2 * n + 2 : ℝ)) •
              g₀ (koranyiNorm (dilation (koranyiNorm η) (dilation r (ω : HeisenbergGroupN n))))
            ∂koranyiSurfaceMeasure n =
          koranyiSphereArea n • (r⁻¹ • g₀ (r * koranyiNorm η)) := fun r hr ↦ by
      have hr0 : 0 < r := lt_trans zero_lt_one hr
      have hconst : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          koranyiNorm (dilation r (ω : HeisenbergGroupN n)) ^ (-(2 * n + 2 : ℝ)) •
            g₀ (koranyiNorm (dilation (koranyiNorm η) (dilation r (ω : HeisenbergGroupN n)))) =
            r ^ (-(2 * n + 2 : ℝ)) • g₀ (r * koranyiNorm η) := fun ω ↦ by
        rw [koranyiNorm_dilation, koranyiNorm_dilation, koranyiNorm_dilation,
          abs_of_pos (koranyiNorm_pos_of_ne_one hη), abs_of_pos hr0,
          koranyiNorm_coe_sphere, mul_one, mul_comm (koranyiNorm η) r]
      simp_rw [hconst, integral_const, ← koranyiSphereArea_def, smul_smul]
      have hpow : r ^ (2 * n + 1) * r ^ (-(2 * n + 2 : ℝ)) = r⁻¹ := by
        rw [← Real.rpow_natCast r (2 * n + 1), ← Real.rpow_add hr0, ← Real.rpow_neg_one r]
        congr 1
        push_cast
        ring
      congr 1
      calc r ^ (2 * n + 1) * (koranyiSphereArea n * r ^ (-(2 * n + 2 : ℝ)))
          = koranyiSphereArea n * (r ^ (2 * n + 1) * r ^ (-(2 * n + 2 : ℝ))) := by ring
        _ = koranyiSphereArea n * r⁻¹ := by rw [hpow]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [koranyiSphereArea_eq, smul_smul, smul_smul]
    congr 1
    have hvol_ne := unitKoranyiBallVol_toReal_ne_zero n
    field_simp [hvol_ne]
  · have hnot1 : ¬ IntegrableOn
        (fun ζ : HeisenbergGroupN n ↦
          koranyiNorm ζ ^ (-(2 * n + 2 : ℝ)) • g₀ (koranyiNorm (dilation (koranyiNorm η) ζ)))
        (Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ volume := by
      intro h1
      refine hint (h1.congr_fun (fun ζ _ ↦ ?_) measurableSet_ball.compl)
      dsimp only [φ]
      rw [koranyiNorm_dilation, abs_of_pos (koranyiNorm_pos_of_ne_one hη)]
    have hnot2 : ¬ IntegrableOn
        (fun r : ℝ ↦ ((2 * n + 2 : ℝ) * r⁻¹) • g₀ (r * koranyiNorm η))
        (Set.Ioi (1 : ℝ)) volume := by
      intro h2
      refine hint ((integrableOn_compl_ball_one_radial_iff hφ).mpr ?_)
      have hscaled : IntegrableOn
          (fun r : ℝ ↦
            (2 * n + 2 : ℝ)⁻¹ • (((2 * n + 2 : ℝ) * r⁻¹) • g₀ (r * koranyiNorm η)))
          (Set.Ioi (1 : ℝ)) volume :=
        h2.smul ((2 * n + 2 : ℝ)⁻¹)
      refine hscaled.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
      have hr0 : 0 < r := lt_trans zero_lt_one hr
      have hq_ne : (2 * n + 2 : ℝ) ≠ 0 := by positivity
      have hpow : r ^ (2 * n + 1) * r ^ (-(2 * n + 2 : ℝ)) = r⁻¹ := by
        rw [← Real.rpow_natCast r (2 * n + 1), ← Real.rpow_add hr0, ← Real.rpow_neg_one r]
        congr 1
        push_cast
        ring
      dsimp only [φ]
      rw [smul_smul, smul_smul, mul_comm (koranyiNorm η)]
      congr 1
      calc (2 * n + 2 : ℝ)⁻¹ * ((2 * n + 2 : ℝ) * r⁻¹)
          = r⁻¹ := by field_simp [hq_ne]
        _ = r ^ (2 * n + 1) * r ^ (-(2 * n + 2 : ℝ)) := hpow.symm
    rw [integral_undef hnot1, integral_undef hnot2, smul_zero]

private lemma aestronglyMeasurable_dualHardyOp {n : ℕ} {f : HeisenbergGroupN n → ℂ}
    {p pBar : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) (hpBar : 1 ≤ pBar)
    (hf : MemKoranyiMixedLp f p pBar) :
    AEStronglyMeasurable (dualHardyOp n f) (volume : Measure (HeisenbergGroupN n)) := by
  classical
  let fm : HeisenbergGroupN n → ℂ := hf.aestronglyMeasurable.mk f
  have hfm_meas : Measurable fm := hf.aestronglyMeasurable.measurable_mk
  have hfm_ae : f =ᵐ[volume] fm := hf.aestronglyMeasurable.ae_eq_mk
  have hfm_mem : MemKoranyiMixedLp fm p pBar := hf.congr_ae hfm_ae
  have hD_eq : dualHardyOp n f = dualHardyOp n fm := by
    ext η
    by_cases hη : η = 1
    · subst hη; simp
    · rw [dualHardyOp_of_ne_one _ hη, dualHardyOp_of_ne_one _ hη]
      exact setIntegral_congr_ae measurableSet_ball.compl
        (hfm_ae.mono fun ζ h _ ↦ by simp [h])
  rw [hD_eq, ← dualHardyOp_koranyiSphericalMean hp1 hp hpBar hfm_mem]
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
  rw [hg_eq]
  let F : ℝ → ℂ := fun s ↦
    ∫ r in Set.Ioi (1 : ℝ), ((2 * n + 2 : ℝ) * r⁻¹) • g₀ (r * s)
  have hF_meas : Measurable F := by
    have hjoint : Measurable (fun q : ℝ × ℝ ↦
        ((2 * n + 2 : ℝ) * q.2⁻¹) • g₀ (q.2 * q.1)) :=
      (measurable_const.mul measurable_snd.inv).smul
        (hg₀_meas.comp (measurable_snd.mul measurable_fst))
    exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
  have hfun : dualHardyOp n (fun η : HeisenbergGroupN n ↦ g₀ (koranyiNorm η)) =
      fun η : HeisenbergGroupN n ↦ if η = 1 then 0 else F (koranyiNorm η) := by
    ext η
    by_cases hη : η = 1
    · subst hη; simp
    · simp only [hη, ↓reduceIte, dualHardyOp_radial_formula hg₀_meas hη, F]
  rw [hfun]
  exact (measurable_const.ite (measurableSet_singleton 1)
    (hF_meas.comp measurable_koranyiNorm)).aestronglyMeasurable

/-- **Upper bound for $\mathcal{H}^*_h$ (`main.tex:169`)**: for $1 < p < \infty$ and
$1 \le \bar p_1, \bar p_2 < \infty$,
$$\|\mathcal{H}^*_h f\|_{L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)} \le
  p\,|\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}\,
  \|f\|_{L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n)}.$$ -/
theorem dualHardyOp_mixedLp_le {n : ℕ} {p pBar₁ pBar₂ : ℝ}
    (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hpBar₂ : 1 ≤ pBar₂)
    {f : HeisenbergGroupN n → ℂ}
    (hf : MemKoranyiMixedLp f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)) :
    MemKoranyiMixedLp (dualHardyOp n f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ∧
    koranyiMixedLpNorm (dualHardyOp n f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) ≤
      p * koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_lt : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hp
  have hpBar₁_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal pBar₁ := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpBar₁
  let ν : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  let K : ℝ → ℝ := fun r ↦ if 1 < r then (2 * n + 2 : ℝ) * r⁻¹ else 0
  let lam : ℝ → ℝ := fun r ↦ if 1 < r then r else 2
  have hK_meas : Measurable K :=
    (measurable_const.mul measurable_id.inv).ite measurableSet_Ioi measurable_const
  have hK_nonneg : ∀ r, 0 ≤ K r := fun r ↦ by
    dsimp only [K]; split_ifs with hr
    · exact mul_nonneg (by positivity) (inv_nonneg.mpr (lt_trans zero_lt_one hr).le)
    · exact le_rfl
  have hlam_meas : Measurable lam :=
    measurable_id.ite measurableSet_Ioi measurable_const
  have hlam_pos : ∀ r, 0 < lam r := fun r ↦ by
    dsimp only [lam]; split_ifs with hr
    · exact lt_trans zero_lt_one hr
    · exact zero_lt_two
  have hexp_eq : ∀ r ∈ Set.Ioi (1 : ℝ),
      K r * lam r ^ (-((2 * n + 2 : ℝ) / p)) =
        (2 * n + 2 : ℝ) * r ^ (-1 - (2 * n + 2 : ℝ) / p) := fun r hr ↦ by
    have hr1 : 1 < r := hr
    have hr0 : 0 < r := lt_trans zero_lt_one hr1
    simp only [K, lam, hr1, ↓reduceIte]
    rw [mul_assoc, ← Real.rpow_neg_one r, ← Real.rpow_add hr0]
    congr 2
  have hexp_lt : -1 - (2 * n + 2 : ℝ) / p < -1 := by
    linarith [div_pos (by positivity : (0 : ℝ) < 2 * n + 2) hp_pos]
  have hK_int : Integrable (fun r ↦ K r * lam r ^ (-((2 * n + 2 : ℝ) / p))) ν := by
    have hpow_int : IntegrableOn
        (fun r : ℝ ↦ (2 * n + 2 : ℝ) * r ^ (-1 - (2 * n + 2 : ℝ) / p))
        (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt hexp_lt zero_lt_one).const_mul _
    exact hpow_int.congr_fun (fun r hr ↦ (hexp_eq r hr).symm) measurableSet_Ioi
  have hint_val : ∫ r, K r * lam r ^ (-((2 * n + 2 : ℝ) / p)) ∂ν = p := by
    rw [setIntegral_congr_fun measurableSet_Ioi hexp_eq, integral_const_mul,
      integral_rpow_Ioi_of_lt hexp_lt zero_lt_one, Real.one_rpow]
    have hp_ne : p ≠ 0 := hp_pos.ne'
    have hq_ne : (2 * n + 2 : ℝ) ≠ 0 := by positivity
    have hexp1 : -1 - (2 * (n : ℝ) + 2) / p + 1 = -((2 * (n : ℝ) + 2) / p) := by ring
    rw [hexp1, neg_div_neg_eq]
    field_simp [hp_ne, hq_ne]
  have hrot : ∀ fm : HeisenbergGroupN n → ℂ, Measurable fm → f =ᵐ[volume] fm →
      dualHardyOp n (koranyiSphericalMean fm) = dualHardyOp n f := fun fm _ hfm_ae ↦ by
    rw [dualHardyOp_koranyiSphericalMean hp1_lt ENNReal.ofReal_ne_top hpBar₁_ge1
      (hf.congr_ae hfm_ae)]
    ext η
    by_cases hη : η = 1
    · subst hη; simp
    · rw [dualHardyOp_of_ne_one _ hη, dualHardyOp_of_ne_one _ hη]
      exact setIntegral_congr_ae measurableSet_ball.compl
        (hfm_ae.symm.mono fun ζ h _ ↦ by simp [h])
  have hdom : ∀ (g₀ : ℝ → ℂ) (η : HeisenbergGroupN n), Measurable g₀ →
      ‖dualHardyOp n (fun ζ ↦ g₀ (koranyiNorm ζ)) η‖ ≤
        ∫ r, K r * ‖g₀ (lam r * koranyiNorm η)‖ ∂ν := fun g₀ η hg₀ ↦ by
    by_cases hη : η = 1
    · subst hη; simp only [dualHardyOp_one, norm_zero]
      exact integral_nonneg fun r ↦ mul_nonneg (hK_nonneg r) (norm_nonneg _)
    · rw [dualHardyOp_radial_formula hg₀ hη]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr1 : 1 < r := hr
      have hr0 : 0 < r := lt_trans zero_lt_one hr1
      simp only [K, lam, hr1, ↓reduceIte, norm_smul, Real.norm_eq_abs]
      rw [abs_of_pos (mul_pos (by positivity : (0 : ℝ) < 2 * n + 2) (inv_pos.mpr hr0))]
  obtain ⟨hmem, hle⟩ := radialKernel_mixedLp_bound hp hpBar₁ hpBar₂ hK_meas hK_nonneg
    hlam_meas hlam_pos hK_int hf (aestronglyMeasurable_dualHardyOp hp1_lt ENNReal.ofReal_ne_top
      hpBar₁_ge1 hf) hrot hdom
  refine ⟨hmem, ?_⟩
  rw [hint_val] at hle
  calc koranyiMixedLpNorm (dualHardyOp n f) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂)
      ≤ koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) * p *
          koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := hle
    _ = p * koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
          koranyiMixedLpNorm f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) := by ring

/-- **Extremizer lower bound for $\mathcal{H}^*_h$ (`main.tex:284`)**: for every $\varepsilon > 0$,
$$\|\mathcal{H}^*_h f_\varepsilon\|_{L^p_{|x|_h} L^{\bar p_2}_\theta} \ge
  \frac{p}{1 + p\varepsilon / Q}\,
  |\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}\,
  \|f_\varepsilon\|_{L^p_{|x|_h} L^{\bar p_1}_\theta}.$$ -/
theorem dualHardyOp_extremizer_lower {n : ℕ} {p pBar₁ pBar₂ ε : ℝ}
    (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hpBar₂ : 1 ≤ pBar₂) (hε0 : 0 < ε) :
    (p / (1 + p * ε / (2 * n + 2 : ℝ))) *
        koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        koranyiMixedLpNorm (fun η ↦ (extremizerFn n p ε η : ℂ))
          (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) ≤
      koranyiMixedLpNorm (dualHardyOp n (fun η ↦ (extremizerFn n p ε η : ℂ)))
        (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hpBar₂_pos : 0 < pBar₂ := zero_lt_one.trans_le hpBar₂
  let c₀ : ℝ := p / (1 + p * ε / (2 * n + 2 : ℝ))
  have hc₀_nonneg : 0 ≤ c₀ := by
    dsimp only [c₀]; positivity
  have hpt : ∀ η : HeisenbergGroupN n,
      ‖(c₀ • extremizerFn n p ε) η‖ ≤
        ‖dualHardyOp n (fun ζ ↦ (extremizerFn n p ε ζ : ℂ)) η‖ := by
    intro η
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hnorm : 1 < koranyiNorm η
    · have hη_pos : 0 < koranyiNorm η := lt_trans zero_lt_one hnorm
      have hη : η ≠ 1 := fun h ↦ by subst h; simp at hη_pos
      have hm1 : koranyiNorm η ∈ Set.Ioi (1 : ℝ) := hnorm
      have hex_val : extremizerFn n p ε η = koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε)) := by
        rw [extremizerFn_def, extremizerProfile_def, Set.indicator_of_mem hm1]
      have hcongr : Set.EqOn
          (fun r : ℝ ↦
            (2 * n + 2 : ℝ) * r⁻¹ * extremizerProfile n p ε (r * koranyiNorm η))
          (fun r : ℝ ↦
            ((2 * n + 2 : ℝ) * koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε))) *
              r ^ (-1 - ((2 * n + 2 : ℝ) / p + ε)))
          (Set.Ioi (1 : ℝ)) := fun r hr ↦ by
        have hr1 : 1 < r := hr
        have hr0 : 0 < r := lt_trans zero_lt_one hr1
        have hprod1 : 1 < r * koranyiNorm η := one_lt_mul_of_lt_of_le hr1 hnorm.le
        have hmem1 : r * koranyiNorm η ∈ Set.Ioi (1 : ℝ) := hprod1
        dsimp only
        rw [extremizerProfile_def, Set.indicator_of_mem hmem1, Real.mul_rpow hr0.le hη_pos.le,
          ← Real.rpow_neg_one r]
        calc (2 * n + 2 : ℝ) * r ^ (-1 : ℝ) *
              (r ^ (-((2 * n + 2 : ℝ) / p + ε)) * koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε)))
            = ((2 * n + 2 : ℝ) * koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε))) *
                (r ^ (-1 : ℝ) * r ^ (-((2 * n + 2 : ℝ) / p + ε))) := by ring
          _ = ((2 * n + 2 : ℝ) * koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + ε))) *
                r ^ (-1 - ((2 * n + 2 : ℝ) / p + ε)) := by
              rw [← Real.rpow_add hr0]
              congr 2
      have hexp_lt : -1 - ((2 * n + 2 : ℝ) / p + ε) < -1 := by
        linarith [div_pos (by positivity : (0 : ℝ) < 2 * n + 2) hp_pos]
      have hD_eq : dualHardyOp n (fun ζ ↦ (extremizerFn n p ε ζ : ℂ)) η =
          ((c₀ * extremizerFn n p ε η : ℝ) : ℂ) := by
        have hrad_eq : dualHardyOp n (fun ζ ↦ (extremizerFn n p ε ζ : ℂ)) η =
            dualHardyOp n (fun ζ ↦ (extremizerProfile n p ε (koranyiNorm ζ) : ℂ)) η := rfl
        rw [hrad_eq, dualHardyOp_radial_formula (g₀ := fun r : ℝ ↦ (extremizerProfile n p ε r : ℂ))
          (Complex.continuous_ofReal.measurable.comp (measurable_extremizerProfile n p ε)) hη]
        have hsmul_eq : ∀ r : ℝ,
            ((2 * n + 2 : ℝ) * r⁻¹) • (extremizerProfile n p ε (r * koranyiNorm η) : ℂ) =
              (((2 * n + 2 : ℝ) * r⁻¹ * extremizerProfile n p ε (r * koranyiNorm η) : ℝ) : ℂ) :=
          fun r ↦ by rw [Complex.real_smul, ← Complex.ofReal_mul]
        simp_rw [hsmul_eq]
        rw [show (∫ r in Set.Ioi (1 : ℝ),
              (((2 * n + 2 : ℝ) * r⁻¹ * extremizerProfile n p ε (r * koranyiNorm η) : ℝ) : ℂ)) =
            ((∫ r in Set.Ioi (1 : ℝ),
              (2 * n + 2 : ℝ) * r⁻¹ * extremizerProfile n p ε (r * koranyiNorm η) : ℝ) : ℂ)
            from integral_ofReal]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
          integral_rpow_Ioi_of_lt hexp_lt zero_lt_one, Real.one_rpow, hex_val]
        congr 1
        have hp_ne : p ≠ 0 := hp_pos.ne'
        have hq_ne : (2 * n + 2 : ℝ) ≠ 0 := by positivity
        have hden_ne : 1 + p * ε / (2 * n + 2 : ℝ) ≠ 0 := by positivity
        have hexp1 : -1 - ((2 * (n : ℝ) + 2) / p + ε) + 1 =
            -((2 * (n : ℝ) + 2) / p + ε) := by ring
        rw [hexp1, neg_div_neg_eq]
        dsimp only [c₀]
        field_simp [hp_ne, hq_ne, hden_ne]
      rw [hD_eq, Complex.norm_real]
    · have hm1 : koranyiNorm η ∉ Set.Ioi (1 : ℝ) := hnorm
      rw [extremizerFn_def, extremizerProfile_def, Set.indicator_of_notMem hm1,
        mul_zero, norm_zero]
      exact norm_nonneg _
  have hmem_D : MemKoranyiMixedLp (dualHardyOp n (fun η ↦ (extremizerFn n p ε η : ℂ)))
      (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) :=
    (dualHardyOp_mixedLp_le hp hpBar₁ hpBar₂
      ((memKoranyiMixedLp_ofReal_iff _ _ _).mpr
        (memKoranyiMixedLp_extremizerFn n hp_pos hε0 (ENNReal.ofReal pBar₁)))).1
  have hnorm_mono := koranyiMixedLpNorm_mono_ae
    (f := c₀ • extremizerFn n p ε) (g := dualHardyOp n (fun η ↦ (extremizerFn n p ε η : ℂ)))
    ((measurable_const.mul (measurable_extremizerFn n p ε)).aestronglyMeasurable)
    (ae_of_all _ hpt) hmem_D.eKoranyiMixedLpNorm_ne_top
  rw [koranyiMixedLpNorm_const_smul c₀ (measurable_extremizerFn n p ε).aestronglyMeasurable,
    koranyiMixedLpNorm_extremizerFn n hp_pos hε0 hpBar₂_pos,
    Real.norm_eq_abs, abs_of_nonneg hc₀_nonneg] at hnorm_mono
  have harea_ne : koranyiSphereArea n ^ pBar₁⁻¹ ≠ 0 :=
    (Real.rpow_pos_of_pos (koranyiSphereArea_pos n) _).ne'
  rw [koranyiMixedLpNorm_ofReal]
  calc c₀ * koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
        koranyiMixedLpNorm (extremizerFn n p ε) (ENNReal.ofReal p) (ENNReal.ofReal pBar₁)
      = c₀ * koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) *
          (koranyiSphereArea n ^ pBar₁⁻¹ * (p * ε) ^ (-(1 / p))) := by
        rw [koranyiMixedLpNorm_extremizerFn n hp_pos hε0 hpBar₁_pos]
    _ = c₀ * (koranyiSphereArea n ^ pBar₂⁻¹ * (p * ε) ^ (-(1 / p))) := by
        rw [Real.rpow_sub (koranyiSphereArea_pos n)]
        field_simp [harea_ne]
    _ ≤ koranyiMixedLpNorm (dualHardyOp n (fun η ↦ (extremizerFn n p ε η : ℂ)))
          (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := hnorm_mono

/-- **Sharp mixed radial–angular operator norm of $\mathcal{H}^*_h$ (Theorem 2, sphere-area form)**:
for $1 < p < \infty$ and $1 \le \bar p_1, \bar p_2 < \infty$,
$$\|\mathcal{H}^*_h\|_{L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n) \to
    L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)}
  = p\,|\mathbf{S}_{\mathbf{H}_n}|^{1/\bar p_2 - 1/\bar p_1}.$$ -/
theorem dualHardyOp_sharp_bound {n : ℕ} {p pBar₁ pBar₂ : ℝ}
    (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hpBar₂ : 1 ≤ pBar₂) :
    mixedOpNorm n (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) (ENNReal.ofReal pBar₂)
        (dualHardyOp n) =
      p * koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpBar₁_ne0 : ENNReal.ofReal pBar₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hpBar₁_pos).ne'
  let c : ℝ → ℝ := fun ε ↦
    (p / (1 + p * ε / (2 * n + 2 : ℝ))) * koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹)
  have htend : Tendsto c (𝓝[>] 0) (𝓝 (p * koranyiSphereArea n ^ (pBar₂⁻¹ - pBar₁⁻¹))) := by
    have hden : Tendsto (fun ε : ℝ ↦ 1 + p * ε / (2 * n + 2 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have h0 : Tendsto (fun ε : ℝ ↦ p * ε / (2 * n + 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hid).div_const (2 * n + 2 : ℝ)
      simpa using tendsto_const_nhds.add h0
    have hquot : Tendsto (fun ε : ℝ ↦ p / (1 + p * ε / (2 * n + 2 : ℝ))) (𝓝[>] 0) (𝓝 p) := by
      simpa [Pi.div_def] using (tendsto_const_nhds (x := p)).div hden one_ne_zero
    exact hquot.mul tendsto_const_nhds
  exact mixedOpNorm_eq_of_le_and_tendsto hp0 ENNReal.ofReal_ne_top hpBar₁_ne0
    (fun f hf ↦ (dualHardyOp_mixedLp_le hp hpBar₁ hpBar₂ hf).2)
    zero_lt_one (fun ε η ↦ (extremizerFn n p ε η : ℂ)) c
    (fun ε hε0' _ ↦ (memKoranyiMixedLp_ofReal_iff _ _ _).mpr
      (memKoranyiMixedLp_extremizerFn n hp_pos hε0' _))
    (fun ε hε0' _ ↦ by
      rw [koranyiMixedLpNorm_ofReal]
      exact koranyiMixedLpNorm_extremizerFn_ne_zero n hp_pos hε0' hpBar₁_pos)
    (fun ε hε0' _ ↦ dualHardyOp_extremizer_lower hp hpBar₁ hpBar₂ hε0')
    htend

/-- **Theorem 2 (`main.tex:166-171`)**: closed-form Gamma-function expression
for the sharp mixed radial–angular operator norm of $\mathcal{H}^*_h$ for $n \ge 1$ and
$1 < p, \bar p_1, \bar p_2 < \infty$:
$$\|\mathcal{H}^*_h\|_{L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n) \to
    L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)}
  = p\left(\frac{2\pi^{n+1/2}\Gamma(n/2)}{\Gamma(n)\Gamma((n+1)/2)}\right)^{1/\bar p_2
    - 1/\bar p_1}.$$ -/
theorem dualHardyOp_sharp_bound_gamma {n : ℕ} (hn : 1 ≤ n) {p pBar₁ pBar₂ : ℝ}
    (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hpBar₂ : 1 ≤ pBar₂) :
    mixedOpNorm n (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) (ENNReal.ofReal pBar₂)
        (dualHardyOp n) =
      p * ((2 * Real.pi ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) / 2)) /
        (Real.Gamma n * Real.Gamma (((n : ℝ) + 1) / 2))) ^ (pBar₂⁻¹ - pBar₁⁻¹) := by
  rw [dualHardyOp_sharp_bound hp hpBar₁ hpBar₂, koranyiSphereArea_eq_gamma hn]
  congr 2
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n2 : (2 * (n : ℝ) + 2) = 2 * ((n : ℝ) + 1) := by ring
  rw [h2n2]
  field_simp [hn1]

end DualHardyOperator

end Papers.arxiv_2304_11792
