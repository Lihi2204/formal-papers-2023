module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2305_18634.Defs
public import Papers.arxiv_2305_18634.MomentsAndSelfDecomp
public import Papers.arxiv_2305_18634.ShotNoiseConvergence
public import Papers.arxiv_2305_18634.ShotNoiseRenewal
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Poisson Representation and Independent Increments for Shot Noise Series

Poisson random measure construction for the shot noise series `shotNoiseSeries`, BDLM scaling
and zero-atom restriction identities, strip characteristic-exponent integral evaluation, and
independent increments on `[0, T]`.

## Main declarations

- `Papers.«arxiv-2305.18634».bdlmMeasure_smul_eq`, `Papers.«arxiv-2305.18634».isFiniteBDLM_smul`,
  `Papers.«arxiv-2305.18634».isFiniteBDLM_smul_restrict_pos_of_lintegral`: BDLM scaling and
  zero-atom removal.
- `Papers.«arxiv-2305.18634».integrableOn_and_integral_strip_eq`: strip characteristic-exponent
  integral evaluation.
- `Papers.«arxiv-2305.18634».isPoissonRandomMeasure_shotNoise`,
  `Papers.«arxiv-2305.18634».ae_shotNoise_good`: marked renewal Poisson random measure and
  almost-sure regularity for shot noise series.
- `Papers.«arxiv-2305.18634».iIndepFun_shotNoiseSeries_sub`: independent increments on `[0, T]`.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 172–192 (`thrm: series rep gen Vervaat`,
  `eq: shot noise for Levy meas`, atom-at-zero remark).
- `GrabchakZhangArXiv.tex` lines 424–453 (Proof of Theorem 2).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

/-! ### 1. BDLM scaling, zero-atom restriction, and product-integral identity -/

/-- Scalar multiplication commutes with `bdlmMeasure`. -/
theorem bdlmMeasure_smul_eq {d : ℕ} (α c : ℝ) (ν : Measure (Vec d)) :
    bdlmMeasure α (ENNReal.ofReal c • ν) = ENNReal.ofReal c • bdlmMeasure α ν := by
  ext B hB
  simp only [smul_apply, smul_eq_mul, bdlmMeasure_apply α _ hB, lintegral_smul_measure]

/-- `IsBDLM α` is preserved under nonnegative scalar multiplication. -/
theorem isBDLM_smul {d : ℕ} {α c : ℝ} {ν : Measure (Vec d)} (hν : IsBDLM α ν) :
    IsBDLM α (ENNReal.ofReal c • ν) := by
  rw [isBDLM_iff] at hν ⊢
  refine ⟨by simp [hν.1], ?_⟩
  simp only [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_add]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.2

/-- `IsFiniteBDLM α` is preserved under nonnegative scalar multiplication. -/
theorem isFiniteBDLM_smul {d : ℕ} {α c : ℝ} {ν : Measure (Vec d)} (hν : IsFiniteBDLM α ν) :
    IsFiniteBDLM α (ENNReal.ofReal c • ν) := by
  rw [isFiniteBDLM_iff] at hν ⊢
  have _ : IsFiniteMeasure ν := hν.1
  exact ⟨Measure.smul_finite _ ENNReal.ofReal_ne_top, isBDLM_smul hν.2⟩

/-- Any finite measure `ν₁` with
$\int_{\|y\| > 2} (\log \|y\|)^\alpha\,\nu_1(\mathrm{d}y) < \infty$
yields a finite BDLM `ENNReal.ofReal θ • ν₁.restrict {y | 0 < ‖y‖}` even when `ν₁ {0} > 0`. -/
theorem isFiniteBDLM_smul_restrict_pos_of_lintegral {d : ℕ} {α : ℝ} (θ : ℝ)
    {ν₁ : Measure (Vec d)} [IsFiniteMeasure ν₁]
    (hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁) < ∞) :
    IsFiniteBDLM α (ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}) := by
  have hm2 : MeasurableSet {y : Vec d | ‖y‖ ≤ 2} :=
    measurableSet_le measurable_norm measurable_const
  have hm2' : MeasurableSet {y : Vec d | 2 < ‖y‖} :=
    measurableSet_lt measurable_const measurable_norm
  refine isFiniteBDLM_smul (isFiniteBDLM_iff.mpr ⟨inferInstance, isBDLM_iff.mpr ⟨?_, ?_⟩⟩)
  · rw [Measure.restrict_apply (measurableSet_singleton 0)]
    have hempty : ({0} : Set (Vec d)) ∩ {y : Vec d | 0 < ‖y‖} = ∅ := by ext x; simp
    rw [hempty, measure_empty]
  · have hsmall : (∫⁻ x in {x : Vec d | ‖x‖ ≤ 2}, ENNReal.ofReal (‖x‖ ^ 2)
        ∂(ν₁.restrict {y : Vec d | 0 < ‖y‖})) < ∞ := by
      calc (∫⁻ x in {x : Vec d | ‖x‖ ≤ 2}, ENNReal.ofReal (‖x‖ ^ 2)
              ∂(ν₁.restrict {y : Vec d | 0 < ‖y‖}))
          ≤ ∫⁻ _ in {x : Vec d | ‖x‖ ≤ 2}, ENNReal.ofReal 4
              ∂(ν₁.restrict {y : Vec d | 0 < ‖y‖}) :=
            setLIntegral_mono' hm2 fun x hx ↦ by
              have hle : ‖x‖ ≤ 2 := hx
              exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg x, hle])
        _ = ENNReal.ofReal 4 * (ν₁.restrict {y : Vec d | 0 < ‖y‖}) {x : Vec d | ‖x‖ ≤ 2} :=
            setLIntegral_const _ _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have hsub : {y : Vec d | 2 < ‖y‖} ∩ {y : Vec d | 0 < ‖y‖} = {y : Vec d | 2 < ‖y‖} := by
      ext y; simp only [mem_inter_iff, mem_ofPred_eq, and_iff_left_iff_imp]; intro hy; linarith
    have hlarge : (∫⁻ x in {x : Vec d | 2 < ‖x‖}, ENNReal.ofReal ((Real.log ‖x‖) ^ α)
        ∂(ν₁.restrict {y : Vec d | 0 < ‖y‖})) < ∞ := by
      rw [Measure.restrict_restrict hm2', hsub]
      exact hfin
    exact ENNReal.add_lt_top.mpr ⟨hsmall, hlarge⟩

/-- Conversely, `IsFiniteBDLM α (ENNReal.ofReal θ • ν₁.restrict {y | 0 < ‖y‖})` with `0 < θ`
forces $\int_{\|y\| > 2} (\log \|y\|)^\alpha\,\nu_1(\mathrm{d}y) < \infty$. -/
theorem lintegral_log_rpow_lt_top_of_isFiniteBDLM_smul_restrict_pos {d : ℕ} {α θ : ℝ}
    (hθ : 0 < θ) {ν₁ : Measure (Vec d)}
    (hν' : IsFiniteBDLM α (ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖})) :
    (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁) < ∞ := by
  have hm2' : MeasurableSet {y : Vec d | 2 < ‖y‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hlarge : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α)
      ∂(ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖})) < ∞ :=
    (ENNReal.add_lt_top.mp (isBDLM_iff.mp (isFiniteBDLM_iff.mp hν').2).2).2
  have hsub : {y : Vec d | 2 < ‖y‖} ∩ {y : Vec d | 0 < ‖y‖} = {y : Vec d | 2 < ‖y‖} := by
    ext y; simp only [mem_inter_iff, mem_ofPred_eq, and_iff_left_iff_imp]; intro hy; linarith
  rw [Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_restrict hm2', hsub,
    smul_eq_mul] at hlarge
  have hθ0 : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ).ne'
  rcases eq_or_ne (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁) ⊤
      with htop | hne
  · rw [htop, ENNReal.mul_top hθ0] at hlarge; exact absurd hlarge (lt_irrefl ⊤)
  · exact lt_top_iff_ne_top.mpr hne

private lemma map_restrict_stripPos_eq {d : ℕ} {α β T θ s t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (ν₁ : Measure (Vec d)) [IsProbabilityMeasure ν₁] :
    let Λ : Measure (ℝ≥0 × ℝ × Vec d) :=
      TauCeti.nnvolume.prod ((TauCeti.Probability.uniformMeasure 0 1).prod ν₁)
    let stripPos : Set (ℝ≥0 × ℝ × Vec d) :=
      {p | p.2.1 ∈ Ioc (s / T) (t / T) ∧ 0 < ‖p.2.2‖}
    let Φ : ℝ≥0 × ℝ × Vec d → Vec d :=
      fun p ↦ Real.exp (-((β * (p.1 : ℝ) / (T * θ)) ^ α⁻¹)) • p.2.2
    (Λ.restrict stripPos).map Φ =
      bdlmMeasure α (ENNReal.ofReal ((α / β) * (t - s)) •
        (ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖})) := by
  intro Λ stripPos Φ
  have hΦ_meas : Measurable Φ :=
    ((((measurable_coe_nnreal_real.comp measurable_fst).const_mul β).div_const (T * θ)).pow_const
      α⁻¹).neg.exp.smul (measurable_snd.comp measurable_snd)
  have hstrip_eq : stripPos =
      (Set.univ : Set ℝ≥0) ×ˢ (Ioc (s / T) (t / T) ×ˢ {y : Vec d | 0 < ‖y‖}) := by
    ext p; simp [stripPos]
  let μV : Measure ℝ := (TauCeti.Probability.uniformMeasure 0 1).restrict (Ioc (s / T) (t / T))
  let μY : Measure (Vec d) := ν₁.restrict {y : Vec d | 0 < ‖y‖}
  have hΛ_eq : Λ.restrict stripPos = TauCeti.nnvolume.prod (μV.prod μY) := by
    dsimp [Λ, μV, μY]
    rw [hstrip_eq, ← Measure.prod_restrict, Measure.restrict_univ, ← Measure.prod_restrict]
  have hμV_univ : μV Set.univ = ENNReal.ofReal ((t - s) / T) := by
    dsimp [μV]
    rw [Measure.restrict_apply_univ, TauCeti.Probability.uniformMeasure_apply]
    have hinter : Ioc (s / T) (t / T) ∩ Ioc (0 : ℝ) 1 = Ioc (s / T) (t / T) := by
      ext v; simp only [mem_inter_iff, mem_Ioc, and_iff_left_iff_imp]
      intro hv
      exact ⟨lt_of_le_of_lt (div_nonneg hs hT.le) hv.1,
        hv.2.trans ((div_le_one hT).mpr ht)⟩
    rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, inv_one, one_mul, sub_div]
  ext B hB
  rw [Measure.map_apply hΦ_meas hB, ← lintegral_indicator_one (hΦ_meas hB), hΛ_eq]
  have hind_eq : (Φ ⁻¹' B).indicator (1 : (ℝ≥0 × ℝ × Vec d) → ℝ≥0∞) =
      fun p ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ p) :=
    funext fun p ↦ by by_cases hp : Φ p ∈ B <;> simp [hp]
  rw [hind_eq]
  have hmeas_ind : Measurable (fun p : ℝ≥0 × ℝ × Vec d ↦
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ p)) :=
    (measurable_const.indicator hB).comp hΦ_meas
  rw [lintegral_prod _ hmeas_ind.aemeasurable]
  have hinner_r : ∀ r : ℝ≥0,
      (∫⁻ q : ℝ × Vec d, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ (r, q)) ∂(μV.prod μY)) =
        ENNReal.ofReal ((t - s) / T) * ∫⁻ y : Vec d,
          B.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (Real.exp (-((β * (r : ℝ) / (T * θ)) ^ α⁻¹)) • y) ∂μY := by
    intro r
    have hmq : Measurable (fun q : ℝ × Vec d ↦
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ (r, q))) :=
      (measurable_const.indicator hB).comp (hΦ_meas.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_prod _ hmq.aemeasurable]
    have hconst : ∀ v : ℝ,
        (∫⁻ y : Vec d, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ (r, v, y)) ∂μY) =
          ∫⁻ y : Vec d, B.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (Real.exp (-((β * (r : ℝ) / (T * θ)) ^ α⁻¹)) • y) ∂μY := fun _ ↦ rfl
    simp_rw [hconst, lintegral_const, hμV_univ, mul_comm]
  simp_rw [hinner_r, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeas_ry : Measurable (fun p : ℝ≥0 × Vec d ↦
      B.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (Real.exp (-((β * (p.1 : ℝ) / (T * θ)) ^ α⁻¹)) • p.2)) :=
    (measurable_const.indicator hB).comp
      (((((measurable_coe_nnreal_real.comp measurable_fst).const_mul β).div_const
        (T * θ)).pow_const α⁻¹).neg.exp.smul measurable_snd)
  rw [lintegral_lintegral_swap hmeas_ry.aemeasurable]
  have hnn_eq : ∀ y : Vec d,
      (∫⁻ r : ℝ≥0, B.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (Real.exp (-((β * (r : ℝ) / (T * θ)) ^ α⁻¹)) • y) ∂TauCeti.nnvolume) =
        ∫⁻ r in Ioi (0 : ℝ), B.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (Real.exp (-((β * r / (T * θ)) ^ α⁻¹)) • y) ∂volume := by
    intro y
    have hm_r : Measurable (fun r : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (Real.exp (-((β * r / (T * θ)) ^ α⁻¹)) • y)) :=
      (measurable_const.indicator hB).comp
        ((((measurable_id.const_mul β).div_const (T * θ)).pow_const α⁻¹).neg.exp.smul_const y)
    rw [← lintegral_map hm_r measurable_coe_nnreal_real, TauCeti.map_coe_nnvolume]
    exact setLIntegral_congr Ioi_ae_eq_Ici.symm
  simp_rw [hnn_eq]
  have hθ0_pos : 0 < α * T * θ / β := by positivity
  have hscaled := bdlmMeasure_eq_lintegral_scaled_exp hα hθ0_pos μY hB
  have hscaled_rw : (∫⁻ y : Vec d, ∫⁻ r in Ioi (0 : ℝ),
      B.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (Real.exp (-((β * r / (T * θ)) ^ α⁻¹)) • y) ∂volume ∂μY) =
      ENNReal.ofReal (α * T * θ / β) * bdlmMeasure α μY B := by
    have hmul : ENNReal.ofReal (α * T * θ / β) * bdlmMeasure α μY B =
        ENNReal.ofReal (α * T * θ / β) * ENNReal.ofReal (α * T * θ / β)⁻¹ *
          ∫⁻ y : Vec d, ∫⁻ r in Ioi (0 : ℝ),
            B.indicator 1 (Real.exp (-((α * r / (α * T * θ / β)) ^ α⁻¹)) • y) ∂volume ∂μY := by
      rw [hscaled]; exact (mul_assoc _ _ _).symm
    have h1 : ENNReal.ofReal (α * T * θ / β) * ENNReal.ofReal (α * T * θ / β)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hθ0_pos.le, mul_inv_cancel₀ hθ0_pos.ne', ENNReal.ofReal_one]
    rw [h1, one_mul] at hmul
    rw [hmul]
    refine lintegral_congr fun y ↦ setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have harg : α * r / (α * T * θ / β) = β * r / (T * θ) := by
      field_simp [hα.ne', hβ.ne', hT.ne', hθ.ne']
    rw [harg]; rfl
  rw [hscaled_rw, ← mul_assoc, bdlmMeasure_smul_eq, bdlmMeasure_smul_eq]
  simp only [smul_apply, smul_eq_mul]
  rw [← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr hst) hT.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_pos hα hβ).le (sub_nonneg.mpr hst))]
  congr 1
  field_simp [hβ.ne', hT.ne']

private lemma integrable_exp_sub_one_of_finVar' {d : ℕ} {M : Measure (Vec d)}
    (hM : HasFiniteVarLevyMeasure M) (z : Vec d) :
    Integrable (fun x : Vec d ↦ Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1) M := by
  have hmeas : AEMeasurable (fun x : Vec d ↦ Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1) M :=
    ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
        continuous_const)).sub continuous_const).aemeasurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hmin : ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂M < ∞ := (hasFiniteVarLevyMeasure_iff.mp hM).2
  have hc : ENNReal.ofReal (2 * (1 + ‖z‖)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hbound : ∀ x : Vec d, ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤
      2 * (1 + ‖z‖) * min ‖x‖ 1 := fun x ↦ by
    have h1 : ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
    have h2 : ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 * (‖z‖ * ‖x‖) := by
      rcases le_total ‖(⟪z, x⟫ : ℂ) * Complex.I‖ 1 with hle | hge
      · refine (Complex.norm_exp_sub_one_le hle).trans ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z x) (by norm_num)
      · have habs : 1 ≤ |⟪z, x⟫| := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hge
        calc ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 := h1
          _ ≤ 2 * |⟪z, x⟫| := by linarith
          _ ≤ 2 * (‖z‖ * ‖x‖) := by gcongr; exact abs_real_inner_le_norm z x
    rcases le_total ‖x‖ 1 with hx | hx
    · rw [min_eq_left hx]; nlinarith [norm_nonneg z, norm_nonneg x]
    · rw [min_eq_right hx]; nlinarith [norm_nonneg z]
  calc ∫⁻ x, ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ₑ ∂M
      ≤ ∫⁻ x, ENNReal.ofReal (2 * (1 + ‖z‖)) * ENNReal.ofReal (min ‖x‖ 1) ∂M := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hbound x)
    _ = ENNReal.ofReal (2 * (1 + ‖z‖)) * ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂M :=
        lintegral_const_mul' _ _ hc
    _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) hmin

/-- On a strip `s / T < V ≤ t / T`, the jump exponent integrand is integrable under the intensity
measure `Λ`, and `i * ⟪(t - s) • γ, z⟫ + ∫_{strip} (e^{i ⟪z, Φ p⟫} - 1) dΛ` equals
`finVarInfDivCgf (bdlmMeasure α (ENNReal.ofReal ((α / β) * (t - s)) • ν')) ((t - s) • γ) z`. -/
theorem integrableOn_and_integral_strip_eq {d : ℕ} {α β T θ s t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (γ z : Vec d) {ν₁ : Measure (Vec d)} [IsProbabilityMeasure ν₁]
    (hν' : IsFiniteBDLM α (ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖})) :
    let Λ : Measure (ℝ≥0 × ℝ × Vec d) :=
      TauCeti.nnvolume.prod ((TauCeti.Probability.uniformMeasure 0 1).prod ν₁)
    let strip : Set (ℝ≥0 × ℝ × Vec d) := {p | p.2.1 ∈ Ioc (s / T) (t / T)}
    let Φ : ℝ≥0 × ℝ × Vec d → Vec d :=
      fun p ↦ Real.exp (-((β * (p.1 : ℝ) / (T * θ)) ^ α⁻¹)) • p.2.2
    let ν' : Measure (Vec d) := ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}
    let M_param := bdlmMeasure α (ENNReal.ofReal ((α / β) * (t - s)) • ν')
    IntegrableOn (fun p ↦ Complex.exp ((⟪z, Φ p⟫ : ℂ) * Complex.I) - 1) strip Λ ∧
      ((⟪(t - s) • γ, z⟫ : ℂ) * Complex.I) +
        ∫ p in strip, (Complex.exp ((⟪z, Φ p⟫ : ℂ) * Complex.I) - 1) ∂Λ =
          finVarInfDivCgf M_param ((t - s) • γ) z := by
  intro Λ strip Φ ν' M_param
  let stripPos : Set (ℝ≥0 × ℝ × Vec d) := {p | p.2.1 ∈ Ioc (s / T) (t / T) ∧ 0 < ‖p.2.2‖}
  have hM : HasFiniteVarLevyMeasure M_param :=
    hasFiniteVarLevyMeasure_bdlmMeasure hα (isFiniteBDLM_smul hν')
  have hmap : (Λ.restrict stripPos).map Φ = M_param :=
    map_restrict_stripPos_eq hα hβ hT hθ hs hst ht ν₁
  have hΦ_meas : Measurable Φ :=
    ((((measurable_coe_nnreal_real.comp measurable_fst).const_mul β).div_const (T * θ)).pow_const
      α⁻¹).neg.exp.smul (measurable_snd.comp measurable_snd)
  have hg_cont : Continuous (fun x : Vec d ↦ Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1) := by
    fun_prop
  have hint_M : Integrable (fun x : Vec d ↦ Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1)
      ((Λ.restrict stripPos).map Φ) := by
    rw [hmap]; exact integrable_exp_sub_one_of_finVar' hM z
  have hint_pos :
      IntegrableOn (fun p ↦ Complex.exp ((⟪z, Φ p⟫ : ℂ) * Complex.I) - 1) stripPos Λ :=
    (integrable_map_measure hg_cont.aestronglyMeasurable hΦ_meas.aemeasurable).mp hint_M
  have hint_eq : ∫ p in stripPos, (Complex.exp ((⟪z, Φ p⟫ : ℂ) * Complex.I) - 1) ∂Λ =
      ∫ x, (Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1) ∂M_param := by
    rw [← hmap, integral_map hΦ_meas.aemeasurable hg_cont.aestronglyMeasurable]
  have hstrip_split : strip = stripPos ∪ {p ∈ strip | ‖p.2.2‖ = 0} := by
    ext p; simp only [strip, stripPos, mem_union, mem_ofPred_eq]
    constructor
    · intro hp
      rcases lt_or_eq_of_le (norm_nonneg p.2.2) with hpos | h0
      · exact Or.inl ⟨hp, hpos⟩
      · exact Or.inr ⟨hp, h0.symm⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hzero_on : ∀ p ∈ {p ∈ strip | ‖p.2.2‖ = 0},
      Complex.exp ((⟪z, Φ p⟫ : ℂ) * Complex.I) - 1 = 0 := by
    intro p hp
    have hp0 : p.2.2 = 0 := norm_eq_zero.mp hp.2
    simp [Φ, hp0]
  have hm_zero : MeasurableSet {p ∈ strip | ‖p.2.2‖ = 0} :=
    (measurableSet_Ioc.preimage (measurable_fst.comp measurable_snd)).inter
      (measurableSet_eq_fun (measurable_norm.comp (measurable_snd.comp measurable_snd))
        measurable_const)
  have hint_zero : IntegrableOn (fun p ↦ Complex.exp ((⟪z, Φ p⟫ : ℂ) * Complex.I) - 1)
      {p ∈ strip | ‖p.2.2‖ = 0} Λ :=
    (integrableOn_zero.congr_fun (fun p hp ↦ (hzero_on p hp).symm) hm_zero)
  have hdisj : Disjoint stripPos {p ∈ strip | ‖p.2.2‖ = 0} :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ h1.2.ne' h2.2
  have hint_strip : IntegrableOn (fun p ↦ Complex.exp ((⟪z, Φ p⟫ : ℂ) * Complex.I) - 1)
      strip Λ := by
    rw [hstrip_split]; exact hint_pos.union hint_zero
  refine ⟨hint_strip, ?_⟩
  rw [hstrip_split, setIntegral_union hdisj hm_zero hint_pos hint_zero,
    setIntegral_eq_zero_of_forall_eq_zero hzero_on, add_zero, hint_eq, finVarInfDivCgf_def]

/-! ### 2. Marked renewal Poisson measure and independent increments -/

private lemma iIndepFun_prod_of_indepFun {A B Ω : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → A} (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {T : ℕ → Ω → B} (hT_indep : iIndepFun T P) (hT_meas : ∀ i, AEMeasurable (T i) P)
    (hXT : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ T i ω) P) :
    iIndepFun (fun i ω ↦ (X i ω, T i ω)) P := by
  rw [iIndepFun_iff_finset]
  intro S
  have hm_prod : ∀ i : S, AEMeasurable (fun ω ↦ (X i.1 ω, T i.1 ω)) P := fun i ↦
    (hX_meas i.1).prodMk (hT_meas i.1)
  change iIndepFun (fun (i : S) ω ↦ (X i.1 ω, T i.1 ω)) P
  rw [iIndepFun_iff_map_fun_eq_pi_map hm_prod]
  let e : (S → A × B) → (S → A) × (S → B) := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
  let e_inv : (S → A) × (S → B) → (S → A × B) := fun p i ↦ (p.1 i, p.2 i)
  have he_meas : Measurable e :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have he_inv_meas : Measurable e_inv :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have he_inv_comp : e_inv ∘ e = id := by ext f i <;> rfl
  let μ₁ : Measure (S → A) := Measure.pi (fun i : S ↦ P.map (X i.1))
  let μ₂ : Measure (S → B) := Measure.pi (fun i : S ↦ P.map (T i.1))
  let μ_prod : Measure (S → A × B) := Measure.pi (fun i : S ↦ P.map (fun ω ↦ (X i.1 ω, T i.1 ω)))
  have hmap_X : P.map (fun ω (i : S) ↦ X i.1 ω) = μ₁ :=
    ((iIndepFun_iff_finset.mp hX_indep) S).map_fun_eq_pi_map (fun i ↦ hX_meas i.1)
  have hmap_T : P.map (fun ω (i : S) ↦ T i.1 ω) = μ₂ :=
    ((iIndepFun_iff_finset.mp hT_indep) S).map_fun_eq_pi_map (fun i ↦ hT_meas i.1)
  have hXT_S : IndepFun (fun ω (i : S) ↦ X i.1 ω) (fun ω (i : S) ↦ T i.1 ω) P :=
    hXT.comp (Measurable.of_eval fun (i : S) ↦ measurable_pi_apply i.1)
      (Measurable.of_eval fun (i : S) ↦ measurable_pi_apply i.1)
  have hmap_XT : P.map (fun ω ↦ (fun i : S ↦ X i.1 ω, fun i : S ↦ T i.1 ω)) = μ₁.prod μ₂ := by
    rw [← hmap_X, ← hmap_T]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (aemeasurable_pi_iff.mpr fun i : S ↦ hX_meas i.1)
      (aemeasurable_pi_iff.mpr fun i : S ↦ hT_meas i.1)).mp hXT_S
  have hXT_i : ∀ i : S,
      P.map (fun ω ↦ (X i.1 ω, T i.1 ω)) = (P.map (X i.1)).prod (P.map (T i.1)) :=
    fun i ↦ (indepFun_iff_map_prod_eq_prod_map_map (hX_meas i.1) (hT_meas i.1)).mp
      (hXT.comp (measurable_pi_apply i.1) (measurable_pi_apply i.1))
  have hprod_pi_rect : ∀ (U' : S → Set A) (V' : S → Set B),
      (∀ i, MeasurableSet (U' i)) → (∀ i, MeasurableSet (V' i)) →
      (μ_prod.map e) ((Set.univ.pi U') ×ˢ (Set.univ.pi V')) =
        μ₁ (Set.univ.pi U') * μ₂ (Set.univ.pi V') := by
    intro U' V' hU' hV'
    have hpre : e ⁻¹' ((Set.univ.pi U') ×ˢ (Set.univ.pi V')) =
        Set.univ.pi (fun i : S ↦ U' i ×ˢ V' i) := by
      ext f; simp [e, Set.mem_pi, Set.mem_prod]; grind
    rw [Measure.map_apply he_meas ((MeasurableSet.univ_pi hU').prod (MeasurableSet.univ_pi hV')),
      hpre, Measure.pi_pi _ _, Measure.pi_pi _ _, Measure.pi_pi _ _]
    simp_rw [hXT_i, Measure.prod_prod, Finset.prod_mul_distrib]
  have hprod_eq : μ₁.prod μ₂ = μ_prod.map e := by
    refine Measure.prod_eq fun U V hU hV ↦ ?_
    have hV_rect : ∀ (Bs : S → Set B), (∀ i, MeasurableSet (Bs i)) →
        (μ_prod.map e) (U ×ˢ Set.univ.pi Bs) = μ₁ U * μ₂ (Set.univ.pi Bs) := by
      intro Bs hBs
      let VB := Set.univ.pi Bs
      have hVB : MeasurableSet VB := MeasurableSet.univ_pi hBs
      by_cases h0 : μ₂ VB = 0
      · have h1 : (μ_prod.map e) (Set.univ ×ˢ VB) = μ₁ Set.univ * μ₂ VB := by
          simpa using hprod_pi_rect (fun _ ↦ Set.univ) Bs (fun _ ↦ MeasurableSet.univ) hBs
        rw [h0, mul_zero] at h1 ⊢
        exact le_antisymm
          ((measure_mono (Set.prod_mono_left (subset_univ U))).trans h1.le) zero_le
      · have hne_top : μ₂ VB ≠ ⊤ := measure_ne_top μ₂ VB
        let M_left : Measure (S → A) := Measure.ofMeasurable
          (fun W _ ↦ (μ₂ VB)⁻¹ * (μ_prod.map e) (W ×ˢ VB)) (by simp)
          (fun f hf hd ↦ by
            rw [Set.iUnion_prod_const, measure_iUnion (fun i j hij ↦
                Set.disjoint_left.mpr fun p h1 h2 ↦
                  Set.disjoint_left.mp (hd hij) (Set.mem_prod.mp h1).1 (Set.mem_prod.mp h2).1)
              (fun i ↦ (hf i).prod hVB), ENNReal.tsum_mul_left.symm])
        have hM_pi : μ₁ = M_left := Measure.pi_eq fun As hAs ↦ by
          rw [Measure.ofMeasurable_apply _ (MeasurableSet.univ_pi hAs),
            hprod_pi_rect As Bs hAs hBs, mul_comm (μ₁ _), ← mul_assoc,
            ENNReal.inv_mul_cancel h0 hne_top, one_mul, Measure.pi_pi]
        have hW := congrArg (fun m : Measure (S → A) ↦ m U) hM_pi
        rw [Measure.ofMeasurable_apply U hU] at hW
        rw [hW, mul_right_comm, ENNReal.inv_mul_cancel h0 hne_top, one_mul]
    by_cases h0 : μ₁ U = 0
    · have h1 : (μ_prod.map e) (U ×ˢ Set.univ) = μ₁ U * μ₂ Set.univ := by
        simpa using hV_rect (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
      rw [h0, zero_mul] at h1 ⊢
      exact le_antisymm ((measure_mono (Set.prod_mono_right (subset_univ V))).trans h1.le) zero_le
    · have hne_top : μ₁ U ≠ ⊤ := measure_ne_top μ₁ U
      let M_right : Measure (S → B) := Measure.ofMeasurable
        (fun W _ ↦ (μ₁ U)⁻¹ * (μ_prod.map e) (U ×ˢ W)) (by simp)
        (fun f hf hd ↦ by
          rw [Set.prod_iUnion, measure_iUnion (fun i j hij ↦ Set.disjoint_left.mpr fun p h1 h2 ↦
            Set.disjoint_left.mp (hd hij) (Set.mem_prod.mp h1).2 (Set.mem_prod.mp h2).2)
            (fun i ↦ hU.prod (hf i)), ENNReal.tsum_mul_left.symm])
      have hM_pi : μ₂ = M_right := Measure.pi_eq fun Bs hBs ↦ by
        rw [Measure.ofMeasurable_apply _ (MeasurableSet.univ_pi hBs),
          hV_rect Bs hBs, ← mul_assoc, ENNReal.inv_mul_cancel h0 hne_top, one_mul, Measure.pi_pi]
      have hV_eq := congrArg (fun m : Measure (S → B) ↦ m V) hM_pi
      rw [Measure.ofMeasurable_apply V hV] at hV_eq
      rw [hV_eq, ← mul_assoc, ENNReal.mul_inv_cancel h0 hne_top, one_mul]
  have he_map1 : P.map (fun ω (i : S) ↦ (X i.1 ω, T i.1 ω)) =
      (P.map (fun ω ↦ (fun i : S ↦ X i.1 ω, fun i : S ↦ T i.1 ω))).map e_inv := by
    rw [AEMeasurable.map_map_of_aemeasurable he_inv_meas.aemeasurable
      ((aemeasurable_pi_iff.mpr fun i ↦ hX_meas i.1).prodMk
        (aemeasurable_pi_iff.mpr fun i ↦ hT_meas i.1))]
    rfl
  rw [he_map1, hmap_XT, hprod_eq,
    Measure.map_map he_inv_meas he_meas, he_inv_comp, Measure.map_id]

/-- Marked renewal arrival measure with marks `(V_k, Y_k)` is a Poisson random measure with
intensity `nnvolume.prod ((uniformMeasure 0 1).prod ν₁)`. -/
theorem isPoissonRandomMeasure_shotNoise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν₁ : Measure (Vec d)} [IsProbabilityMeasure ν₁]
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) ν₁ P)
    (hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P)
    (hE_VY_indep : IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (markedArrivalMeasure (fun k ω ↦ Real.toNNReal (E k ω))
        (fun k ω ↦ (V k ω, Y k ω)))
      (TauCeti.nnvolume.prod ((TauCeti.Probability.uniformMeasure 0 1).prod ν₁)) := by
  have hP := hE_indep.isProbabilityMeasure
  let E' : ℕ → Ω → ℝ≥0 := fun k ω ↦ Real.toNNReal (E k ω)
  have hE'_meas : ∀ k, Measurable (E' k) := fun k ↦ measurable_real_toNNReal.comp (hE_meas k)
  have hE'_indep : iIndepFun E' P := hE_indep.comp (fun _ ↦ Real.toNNReal)
    (fun _ ↦ measurable_real_toNNReal)
  have hE'_law : ∀ k, HasLaw (fun ω ↦ (E' k ω : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ)) P := fun k ↦ by
    simpa only [NNReal.coe_one] using
      (hE_law k).congr ((TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hE_law k)).mono
        fun ω hω ↦ Real.coe_toNNReal _ hω.le)
  have hVY_meas : ∀ k, Measurable (fun ω ↦ (V k ω, Y k ω)) := fun k ↦
    (hV_meas k).prodMk (hY_meas k)
  have hVY_iindep : iIndepFun (fun k ω ↦ (V k ω, Y k ω)) P :=
    iIndepFun_prod_of_indepFun hV_indep (fun k ↦ (hV_meas k).aemeasurable)
      hY_indep (fun k ↦ (hY_meas k).aemeasurable) hVY_indep
  have hVY_law : ∀ k, HasLaw (fun ω ↦ (V k ω, Y k ω))
      ((TauCeti.Probability.uniformMeasure 0 1).prod ν₁) P := fun k ↦ by
    refine ⟨(hVY_meas k).aemeasurable, ?_⟩
    have hVkYk : IndepFun (V k) (Y k) P :=
      hVY_indep.comp (measurable_pi_apply k) (measurable_pi_apply k)
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hV_meas k).aemeasurable
      (hY_meas k).aemeasurable).mp hVkYk, (hV_law k).map_eq, (hY_law k).map_eq]
  have hE'_VY_indep : IndepFun (fun ω k ↦ E' k ω) (fun ω k ↦ (V k ω, Y k ω)) P :=
    hE_VY_indep.comp (measurable_pi_iff.mpr fun k ↦
      measurable_real_toNNReal.comp (measurable_pi_apply k)) measurable_id
  exact isPoissonRandomMeasure_markedArrival hE'_meas hE'_indep hE'_law
    hVY_meas hVY_iindep hVY_law hE'_VY_indep

/-- On a sample path with unbounded arrival times, restricting the marked renewal measure to a
time-bounded region `C ⊆ {p | p.1 ≤ R}` reduces to a finite sum of restricted Dirac atoms. -/
theorem markedRenewal_restrict_eq_finsetSum {d : ℕ} {Ω : Type*} {E' : ℕ → Ω → ℝ≥0}
    {V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d} {ω : Ω}
    (harr : Tendsto (fun m ↦ TauCeti.Probability.arrival E' m ω) atTop atTop)
    {C : Set (ℝ≥0 × ℝ × Vec d)} (hC_meas : MeasurableSet C) {R : ℕ}
    (hC_sub : ∀ p ∈ C, p.1 ≤ (R : ℝ≥0)) :
    ∃ M : ℕ,
      (∀ m, M ≤ m → (R : ℝ≥0) < TauCeti.Probability.arrival E' (m + 1) ω) ∧
      (markedArrivalMeasure E' (fun k ω' ↦ (V k ω', Y k ω')) ω).restrict C =
        ∑ m ∈ Finset.range M,
          (Measure.dirac
            (TauCeti.Probability.arrival E' (m + 1) ω, (V m ω, Y m ω))).restrict C := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp harr ((R : ℝ≥0) + 1))
  have hgt : ∀ m, M ≤ m → (R : ℝ≥0) < TauCeti.Probability.arrival E' (m + 1) ω := fun m hmM ↦
    ((lt_add_of_pos_right _ zero_lt_one).trans_le (hM m hmM)).trans_le
      (TauCeti.Probability.monotone_arrival E' ω (Nat.le_succ m))
  refine ⟨M, hgt, ?_⟩
  let q : ℕ → ℝ≥0 × ℝ × Vec d :=
    fun m ↦ (TauCeti.Probability.arrival E' (m + 1) ω, (V m ω, Y m ω))
  rw [markedArrivalMeasure_def, Measure.restrict_sum _ hC_meas]
  ext A hA
  rw [Measure.sum_apply _ hA, FunLike.coe_sum, Finset.sum_apply,
    tsum_eq_sum (s := Finset.range M)]
  intro m hm
  have hnot : q m ∉ C := fun hmem ↦ (hgt m (not_lt.mp (Finset.mem_range.not.mp hm))).not_ge
    (hC_sub (q m) hmem)
  rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter hC_meas)]
  have hnotAC : (TauCeti.Probability.arrival E' (m + 1) ω, (V m ω, Y m ω)) ∉ A ∩ C :=
    fun h ↦ hnot h.2
  rw [Set.indicator_of_notMem hnotAC]

/-- Almost-sure sample-path regularity for shot noise: positive `E_k`, `V_k ∈ (0, 1]`,
unbounded arrivals, and absolute summability of the shot noise series. -/
theorem ae_shotNoise_good {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β T θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ) {ν₁ : Measure (Vec d)}
    (hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁) < ∞)
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_law : ∀ i, HasLaw (Y i) ν₁ P) :
    ∀ᵐ ω ∂P,
      (∀ k, 0 < E k ω) ∧
      (∀ k, V k ω ∈ Ioc (0 : ℝ) 1) ∧
      Tendsto (fun m ↦ TauCeti.Probability.arrival (fun k ω' ↦ Real.toNNReal (E k ω')) m ω)
        atTop atTop ∧
      Summable (fun i : ℕ ↦
        Real.exp (-((β * max 0 (partialSumSeq E i ω) / (T * θ)) ^ α⁻¹)) * ‖Y i ω‖) := by
  have hP := hE_indep.isProbabilityMeasure
  let E' : ℕ → Ω → ℝ≥0 := fun k ω ↦ Real.toNNReal (E k ω)
  have hE'_indep : iIndepFun E' P :=
    hE_indep.comp (fun _ ↦ Real.toNNReal) (fun _ ↦ measurable_real_toNNReal)
  have hE'_law : ∀ k, HasLaw (fun ω ↦ (E' k ω : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ)) P := fun k ↦ by
    simpa only [NNReal.coe_one] using
      (hE_law k).congr ((TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hE_law k)).mono
        fun ω hω ↦ Real.coe_toNNReal _ hω.le)
  have hE_pos : ∀ᵐ ω ∂P, ∀ k, 0 < E k ω :=
    ae_all_iff.mpr fun k ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hE_law k)
  have hV_mem : ∀ᵐ ω ∂P, ∀ k, V k ω ∈ Ioc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun k ↦ (hV_law k).ae_iff measurableSet_Ioc.mem |>.mpr
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have harr := TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure (r := (1 : ℝ≥0))
    hE'_indep hE'_law
  have hsum := ae_summable_norm_shotNoiseTerm hα hβ hT hθ hfin hE_meas hE_indep hE_law hY_law
  filter_upwards [hE_pos, hV_mem, harr, hsum] with ω h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- When all `E k ω` are positive, `arrival (toNNReal ∘ E) (m + 1) ω` equals
`partialSumSeq E m ω`. -/
theorem arrival_toNNReal_eq_partialSum {Ω : Type*} {E : ℕ → Ω → ℝ} {ω : Ω}
    (hE_pos : ∀ k, 0 < E k ω) (m : ℕ) :
    (TauCeti.Probability.arrival (fun k ω' ↦ Real.toNNReal (E k ω')) (m + 1) ω : ℝ) =
      partialSumSeq E m ω := by
  rw [TauCeti.Probability.arrival_def, partialSumSeq_def, NNReal.coe_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Real.coe_toNNReal (E k ω) (hE_pos k).le

/-- Increment decomposition of a single shot noise summand over `(s, t]` when `0 < E k ω` and
`0 < V k ω`. -/
theorem shotNoiseTerm_sub_eq_Ioc {d : ℕ} {Ω : Type*} {α β T θ : ℝ} (hT : 0 < T)
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d} {ω : Ω}
    (hE_pos : ∀ k, 0 < E k ω) (hV_pos : ∀ k, 0 < V k ω) {s t : ℝ} (hst : s ≤ t) (m : ℕ) :
    shotNoiseTerm α β T θ (partialSumSeq E) V Y t m ω -
      shotNoiseTerm α β T θ (partialSumSeq E) V Y s m ω =
        if V m ω ∈ Ioc (s / T) (t / T) then
          Real.exp (-((β * (TauCeti.Probability.arrival (fun k ω' ↦ Real.toNNReal (E k ω'))
            (m + 1) ω : ℝ) / (T * θ)) ^ α⁻¹)) • Y m ω
        else 0 := by
  have hnn : 0 ≤ partialSumSeq E m ω := by
    rw [partialSumSeq_def]
    exact Finset.sum_nonneg fun k _ ↦ (hE_pos k).le
  have harr_eq := arrival_toNNReal_eq_partialSum hE_pos m
  simp only [shotNoiseTerm_def]
  rw [max_eq_right hnn, ← harr_eq]
  have hV0 := hV_pos m
  by_cases h1 : V m ω ≤ s / T
  · have h2 : V m ω ≤ t / T := h1.trans (div_le_div_of_nonneg_right hst hT.le)
    simp [hV0.le, h1, h2, not_lt.mpr h1]
  · push Not at h1
    by_cases h2 : V m ω ≤ t / T
    · simp [hV0.le, h1, h2, h1.not_ge]
    · simp [h1, h2]

/-- Summability of `shotNoiseTerm` at any `t` from absolute summability of the norm weights. -/
theorem summable_shotNoiseTerm {d : ℕ} {Ω : Type*} {α β T θ : ℝ}
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d} {ω : Ω}
    (hsum : Summable fun i : ℕ ↦
      Real.exp (-((β * max 0 (partialSumSeq E i ω) / (T * θ)) ^ α⁻¹)) * ‖Y i ω‖) (t : ℝ) :
    Summable fun i : ℕ ↦ shotNoiseTerm α β T θ (partialSumSeq E) V Y t i ω := by
  refine Summable.of_norm_bounded (g := fun i ↦
    Real.exp (-((β * max 0 (partialSumSeq E i ω) / (T * θ)) ^ α⁻¹)) * ‖Y i ω‖) hsum fun i ↦ ?_
  simp only [shotNoiseTerm_def]; split_ifs
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  · simp [mul_nonneg (Real.exp_pos _).le (norm_nonneg _)]

/-- Dominated convergence for arrival-time truncations of an increment of the shot noise series. -/
theorem tendsto_truncated_sub_series {d : ℕ} {Ω : Type*} {α β T θ : ℝ}
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d} {ω : Ω}
    (hsum : Summable fun i : ℕ ↦
      Real.exp (-((β * max 0 (partialSumSeq E i ω) / (T * θ)) ^ α⁻¹)) * ‖Y i ω‖) (s t : ℝ) :
    let E' : ℕ → Ω → ℝ≥0 := fun k ω' ↦ Real.toNNReal (E k ω')
    Tendsto (fun R : ℕ ↦ ∑' m : ℕ,
        if TauCeti.Probability.arrival E' (m + 1) ω ≤ (R : ℝ≥0) then
          shotNoiseTerm α β T θ (partialSumSeq E) V Y t m ω -
            shotNoiseTerm α β T θ (partialSumSeq E) V Y s m ω
        else 0)
      atTop
      (𝓝 (∑' m : ℕ, (shotNoiseTerm α β T θ (partialSumSeq E) V Y t m ω -
        shotNoiseTerm α β T θ (partialSumSeq E) V Y s m ω))) := by
  intro E'
  have hnorm : Summable fun i : ℕ ↦
      ‖shotNoiseTerm α β T θ (partialSumSeq E) V Y t i ω -
        shotNoiseTerm α β T θ (partialSumSeq E) V Y s i ω‖ :=
    ((summable_shotNoiseTerm hsum t).sub (summable_shotNoiseTerm hsum s)).norm
  refine tendsto_tsum_of_dominated_convergence hnorm (fun m ↦ ?_)
    (Eventually.of_forall fun R m ↦ ?_)
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨R₀, hR₀⟩ := exists_nat_ge (TauCeti.Probability.arrival E' (m + 1) ω : ℝ)
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hle : TauCeti.Probability.arrival E' (m + 1) ω ≤ (R : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact hR₀.trans (Nat.cast_le.mpr hR)
    simp [hle]
  · split_ifs
    · exact le_rfl
    · simp [norm_nonneg]

/-- **Independent increments** of `shotNoiseSeries` on `[0, T]`. -/
theorem iIndepFun_shotNoiseSeries_sub {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β T θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ) (γ : Vec d)
    {ν₁ : Measure (Vec d)} [IsProbabilityMeasure ν₁]
    (hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁) < ∞)
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) ν₁ P)
    (hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P)
    (hE_VY_indep : IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P)
    {n : ℕ} {t : Fin (n + 1) → ℝ} (ht_mono : Monotone t) :
    iIndepFun (fun j : Fin n ↦ fun ω ↦
      shotNoiseSeries α β T θ γ (partialSumSeq E) V Y (t j.succ) ω -
        shotNoiseSeries α β T θ γ (partialSumSeq E) V Y (t j.castSucc) ω) P := by
  have hP := hE_indep.isProbabilityMeasure
  let E' : ℕ → Ω → ℝ≥0 := fun k ω ↦ Real.toNNReal (E k ω)
  let N : Ω → Measure (ℝ≥0 × ℝ × Vec d) :=
    markedArrivalMeasure E' (fun k ω ↦ (V k ω, Y k ω))
  have hN := isPoissonRandomMeasure_shotNoise hE_meas hE_indep hE_law hV_meas hV_indep hV_law
    hY_meas hY_indep hY_law hVY_indep hE_VY_indep
  let B : Fin n → Set (ℝ≥0 × ℝ × Vec d) :=
    fun j ↦ {p | p.2.1 ∈ Ioc (t j.castSucc / T) (t j.succ / T)}
  have hB_meas : ∀ j, MeasurableSet (B j) := fun j ↦
    measurableSet_Ioc.preimage (measurable_fst.comp measurable_snd)
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro p hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      exact hpj.1.not_ge (hpi.2.trans (div_le_div_of_nonneg_right (ht_mono hle) hT.le))
    · have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
      exact hpi.1.not_ge (hpj.2.trans (div_le_div_of_nonneg_right (ht_mono hle) hT.le))
  have hN_ind := hN.iIndepFun_restrict hB_meas hB_disj
  let S_R : ℕ → Set (ℝ≥0 × ℝ × Vec d) := fun R ↦ {p | p.1 ≤ (R : ℝ≥0)}
  have hS_meas : ∀ R, MeasurableSet (S_R R) := fun R ↦
    measurableSet_le measurable_fst measurable_const
  let g : (ℝ≥0 × ℝ × Vec d) → Vec d :=
    fun p ↦ Real.exp (-((β * (p.1 : ℝ) / (T * θ)) ^ α⁻¹)) • p.2.2
  have hg_meas : Measurable g :=
    ((((measurable_coe_nnreal_real.comp measurable_fst).const_mul β).div_const (T * θ)).pow_const
      α⁻¹).neg.exp.smul (measurable_snd.comp measurable_snd)
  let Φ : ℕ → Measure (ℝ≥0 × ℝ × Vec d) → Vec d := fun R μ ↦
    WithLp.toLp 2 fun k : Fin d ↦
      (∫⁻ p in S_R R, ENNReal.ofReal (max (g p k) 0) ∂μ).toReal -
        (∫⁻ p in S_R R, ENNReal.ofReal (max (-g p k) 0) ∂μ).toReal
  have hΦ_meas : ∀ R, Measurable (Φ R) := fun R ↦ by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun k ↦ Measurable.sub ?_ ?_)
    · simp_rw [← lintegral_indicator (hS_meas R)]
      refine (Measure.measurable_lintegral ((ENNReal.measurable_ofReal.comp
        (((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hg_meas
          |>.max measurable_const)).indicator (hS_meas R))).ennreal_toReal
    · simp_rw [← lintegral_indicator (hS_meas R)]
      refine (Measure.measurable_lintegral ((ENNReal.measurable_ofReal.comp
        ((((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hg_meas).neg.max
          measurable_const)).indicator (hS_meas R))).ennreal_toReal
  let X := shotNoiseSeries α β T θ γ (partialSumSeq E) V Y
  let Z : Fin n → Ω → Vec d := fun j ω ↦ X (t j.succ) ω - X (t j.castSucc) ω
  let Z_R : ℕ → Fin n → Ω → Vec d :=
    fun R j ω ↦ (t j.succ - t j.castSucc) • γ + Φ R ((N ω).restrict (B j))
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦
    (measurable_shotNoiseSeries α β T θ γ (measurable_partialSumSeq hE_meas) hV_meas hY_meas
      (t j.succ)).sub
    (measurable_shotNoiseSeries α β T θ γ (measurable_partialSumSeq hE_meas) hV_meas hY_meas
      (t j.castSucc))
  have hZR_meas : ∀ R j, Measurable (Z_R R j) := fun R j ↦
    measurable_const.add ((hΦ_meas R).comp (hN.restrict (hB_meas j)).measurable)
  have hZR_ind : ∀ R, iIndepFun (Z_R R) P := fun R ↦
    hN_ind.comp (fun j μ ↦ (t j.succ - t j.castSucc) • γ + Φ R μ)
      (fun j ↦ measurable_const.add (hΦ_meas R))
  have hZR_tend : ∀ᵐ ω ∂P, ∀ j : Fin n, Tendsto (fun R : ℕ ↦ Z_R R j ω) atTop (𝓝 (Z j ω)) := by
    filter_upwards [ae_shotNoise_good hα hβ hT hθ hfin hE_meas hE_indep hE_law hV_law hY_law]
      with ω ⟨hE_pos, hV_mem, harr, hsum⟩ j
    have hV_pos : ∀ k, 0 < V k ω := fun k ↦ (hV_mem k).1
    have hdiff_eq : Z j ω = (t j.succ - t j.castSucc) • γ + ∑' m : ℕ,
        (shotNoiseTerm α β T θ (partialSumSeq E) V Y (t j.succ) m ω -
          shotNoiseTerm α β T θ (partialSumSeq E) V Y (t j.castSucc) m ω) := by
      dsimp only [Z, X]
      simp only [shotNoiseSeries_def]
      rw [sub_smul, (summable_shotNoiseTerm hsum (t j.succ)).tsum_sub
        (summable_shotNoiseTerm hsum (t j.castSucc))]
      abel
    have hΦ_eq : ∀ R : ℕ, Φ R ((N ω).restrict (B j)) = ∑' m : ℕ,
        if TauCeti.Probability.arrival E' (m + 1) ω ≤ (R : ℝ≥0) then
          shotNoiseTerm α β T θ (partialSumSeq E) V Y (t j.succ) m ω -
            shotNoiseTerm α β T θ (partialSumSeq E) V Y (t j.castSucc) m ω
        else 0 := fun R ↦ by
      let C : Set (ℝ≥0 × ℝ × Vec d) := {p | p.1 ≤ (R : ℝ≥0) ∧ p ∈ B j}
      have hC_meas : MeasurableSet C := (hS_meas R).inter (hB_meas j)
      obtain ⟨M, hM_gt, hM⟩ := markedRenewal_restrict_eq_finsetSum harr hC_meas (fun _ hp ↦ hp.1)
      have hrest : (((N ω).restrict (B j)).restrict (S_R R)) =
          ∑ m ∈ Finset.range M,
            (Measure.dirac (TauCeti.Probability.arrival E' (m + 1) ω, (V m ω, Y m ω))).restrict
              C := by
        rw [Measure.restrict_restrict (hS_meas R), ← hM]; rfl
      have hcoord : ∀ k : Fin d, Φ R ((N ω).restrict (B j)) k =
          (∑ m ∈ Finset.range M,
            if (TauCeti.Probability.arrival E' (m + 1) ω, (V m ω, Y m ω)) ∈ C then
              g (TauCeti.Probability.arrival E' (m + 1) ω, (V m ω, Y m ω)) k
            else 0) := fun k ↦ by
        let q := fun m : ℕ ↦ (TauCeti.Probability.arrival E' (m + 1) ω, (V m ω, Y m ω))
        have hint_pos :
            (∫⁻ p in S_R R, ENNReal.ofReal (max (g p k) 0) ∂((N ω).restrict (B j))) =
              ∑ m ∈ Finset.range M, ENNReal.ofReal
                (if q m ∈ C then max (g (q m) k) 0 else 0) := by
          rw [hrest, lintegral_finsetSum_measure]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [restrict_dirac' hC_meas]
          have hq : (TauCeti.Probability.arrival E' (m + 1) ω, (V m ω, Y m ω)) = q m := rfl
          rw [hq]
          by_cases hmC : q m ∈ C <;> simp [hmC]
        have hint_neg :
            (∫⁻ p in S_R R, ENNReal.ofReal (max (-g p k) 0) ∂((N ω).restrict (B j))) =
              ∑ m ∈ Finset.range M, ENNReal.ofReal
                (if q m ∈ C then max (-g (q m) k) 0 else 0) := by
          rw [hrest, lintegral_finsetSum_measure]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [restrict_dirac' hC_meas]
          have hq : (TauCeti.Probability.arrival E' (m + 1) ω, (V m ω, Y m ω)) = q m := rfl
          rw [hq]
          by_cases hmC : q m ∈ C <;> simp [hmC]
        have hnn_p : ∀ m, 0 ≤ if q m ∈ C then max (g (q m) k) 0 else 0 := fun m ↦ by
          split_ifs <;> simp
        have hnn_n : ∀ m, 0 ≤ if q m ∈ C then max (-g (q m) k) 0 else 0 := fun m ↦ by
          split_ifs <;> simp
        dsimp only [Φ]
        rw [hint_pos, hint_neg,
          ← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ hnn_p m),
          ← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ hnn_n m),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun m _ ↦ hnn_p m),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun m _ ↦ hnn_n m),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hq : (TauCeti.Probability.arrival E' (m + 1) ω, (V m ω, Y m ω)) = q m := rfl
        rw [hq]
        by_cases hmC : q m ∈ C
        · rcases le_total 0 (g (q m) k) with hg | hg <;> simp [hmC, hg]
        · simp [hmC]
      have hvec_eq : Φ R ((N ω).restrict (B j)) = ∑ m ∈ Finset.range M,
          if (TauCeti.Probability.arrival E' (m + 1) ω, (V m ω, Y m ω)) ∈ C then
            g (TauCeti.Probability.arrival E' (m + 1) ω, (V m ω, Y m ω))
          else 0 := by
        ext k
        rw [hcoord k]
        simp only [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> simp
      rw [hvec_eq, tsum_eq_sum (s := Finset.range M)]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [shotNoiseTerm_sub_eq_Ioc hT hE_pos hV_pos (ht_mono (Fin.castSucc_le_succ j)) m]
        have h1 : (TauCeti.Probability.arrival (fun k ω' ↦ Real.toNNReal (E k ω')) (m + 1) ω :
            ℝ≥0) = TauCeti.Probability.arrival E' (m + 1) ω := rfl
        have h2 : Real.exp (-((β * (TauCeti.Probability.arrival E' (m + 1) ω : ℝ) / (T * θ)) ^
            α⁻¹)) • Y m ω = g (TauCeti.Probability.arrival E' (m + 1) ω, (V m ω, Y m ω)) := rfl
        simp only [h1, h2]
        by_cases hR : TauCeti.Probability.arrival E' (m + 1) ω ≤ (R : ℝ≥0) <;>
          by_cases hB : V m ω ∈ Ioc (t j.castSucc / T) (t j.succ / T) <;>
          simp only [C, B, mem_ofPred_eq, hR, hB, and_true, and_false, ↓reduceIte]
      · intro m hm
        have hgt := hM_gt m (not_lt.mp (Finset.mem_range.not.mp hm))
        simp [E', hgt.not_ge]
    rw [hdiff_eq]
    simp_rw [Z_R, hΦ_eq]
    exact tendsto_const_nhds.add (tendsto_truncated_sub_series hsum (t j.castSucc) (t j.succ))
  refine (iIndepFun_iff_charFun_pi fun j ↦ (hZ_meas j).aemeasurable).mpr fun u ↦ ?_
  have hchar_R : ∀ R : ℕ, charFun (P.map (fun ω ↦ WithLp.toLp 2 (Z_R R · ω))) u =
      ∏ j : Fin n, charFun (P.map (Z_R R j)) (u j) := fun R ↦
    (iIndepFun_iff_charFun_pi fun j ↦ (hZR_meas R j).aemeasurable).mp (hZR_ind R) u
  let FR : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ Vec d) := fun R ω ↦ WithLp.toLp 2 (fun j ↦ Z_R R j ω)
  let F : Ω → PiLp 2 (fun _ : Fin n ↦ Vec d) := fun ω ↦ WithLp.toLp 2 (fun j ↦ Z j ω)
  have hFR_meas : ∀ R, Measurable (FR R) := fun R ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ Vec d)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦ hZR_meas R j)
  have hF_meas : Measurable F :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ Vec d)).measurable.comp
      (measurable_pi_iff.mpr hZ_meas)
  have hcont_pi : Continuous (fun x : PiLp 2 (fun _ : Fin n ↦ Vec d) ↦
      Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)
  have hLHS : Tendsto (fun R : ℕ ↦ charFun (P.map (FR R)) u) atTop
      (𝓝 (charFun (P.map F) u)) := by
    have heq_R : ∀ R, charFun (P.map (FR R)) u =
        ∫ ω, Complex.exp ((⟪FR R ω, u⟫ : ℂ) * Complex.I) ∂P := fun R ↦ by
      rw [charFun_apply, integral_map (hFR_meas R).aemeasurable hcont_pi.aestronglyMeasurable]
    have heq : charFun (P.map F) u = ∫ ω, Complex.exp ((⟪F ω, u⟫ : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply, integral_map hF_meas.aemeasurable hcont_pi.aestronglyMeasurable]
    simp_rw [heq_R, heq]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun R ↦ (hcont_pi.measurable.comp (hFR_meas R)).aestronglyMeasurable) (integrable_const 1)
      (fun R ↦ Eventually.of_forall fun ω ↦ by
        rw [Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [hZR_tend] with ω hω
    refine hcont_pi.continuousAt.tendsto.comp ?_
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ Vec d)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hω)
  have hRHS : Tendsto (fun R : ℕ ↦ ∏ j : Fin n, charFun (P.map (Z_R R j)) (u j)) atTop
      (𝓝 (∏ j : Fin n, charFun (P.map (Z j)) (u j))) := by
    refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
    have hcont_v : Continuous (fun x : Vec d ↦ Complex.exp ((⟪x, u j⟫ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)
    have heq_R : ∀ R, charFun (P.map (Z_R R j)) (u j) =
        ∫ ω, Complex.exp ((⟪Z_R R j ω, u j⟫ : ℂ) * Complex.I) ∂P := fun R ↦ by
      rw [charFun_apply, integral_map (hZR_meas R j).aemeasurable hcont_v.aestronglyMeasurable]
    have heq : charFun (P.map (Z j)) (u j) =
        ∫ ω, Complex.exp ((⟪Z j ω, u j⟫ : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply, integral_map (hZ_meas j).aemeasurable hcont_v.aestronglyMeasurable]
    simp_rw [heq_R, heq]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun R ↦ (hcont_v.measurable.comp (hZR_meas R j)).aestronglyMeasurable) (integrable_const 1)
      (fun R ↦ Eventually.of_forall fun ω ↦ by
        rw [Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [hZR_tend] with ω hω
    exact hcont_v.continuousAt.tendsto.comp (hω j)
  exact tendsto_nhds_unique hLHS (hRHS.congr fun R ↦ (hchar_R R).symm)

end

end Papers.arxiv_2305_18634
