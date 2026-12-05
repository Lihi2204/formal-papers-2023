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

public import Papers.arxiv_2305_18634.Defs
public import Papers.arxiv_2305_18634.MomentsAndSelfDecomp
public import Papers.arxiv_2305_18634.StochIntegral
public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.Probability.HasLaw

import PaperLib.Probability.LevyProcess.ConvSemigroup
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Integral Representation of $L^*_\alpha(\nu, \gamma)$

Formalization of Theorem 1 (`\label{thrm: integ rep}`) of Grabchak and Zhang
(`arXiv:2305.18634`), together with an explicit non-vacuity construction of a finite-variation
Lévy process for every admissible pair $(\nu', \gamma')$.

## Main declarations

- `Papers.«arxiv-2305.18634».hasFiniteVarLevyMeasure_smul_inv`,
  `Papers.«arxiv-2305.18634».integral_weibullExp_eq`,
  `Papers.«arxiv-2305.18634».bdlmMeasure_eq_map_prod`: auxiliary identities for the Weibull-type
  integrand $s \mapsto e^{-(\alpha s/\theta)^{1/\alpha}}$ and the BDLM $M_\alpha$.
- `Papers.«arxiv-2305.18634».isAbsolutelyDefinable_weibullExp`,
  `Papers.«arxiv-2305.18634».thrm_integ_rep`,
  `Papers.«arxiv-2305.18634».thrm_integ_rep_identDistrib`: Theorem 1 (`thrm: integ rep`).
- `Papers.«arxiv-2305.18634».exists_levyProcess_finVarInfDiv`,
  `Papers.«arxiv-2305.18634».thrm_integ_rep_witness`: explicit non-vacuity witnesses.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 162–168 (`\label{thrm: integ rep}`) and 406–422 (proof of
  Theorem 1).
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

private lemma continuous_cexp_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : E) : Continuous fun x : E ↦ Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)

private lemma norm_cexp_inner_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : E) : ‖Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I)‖ = 1 := by
  have hre : ((⟪x, z⟫ : ℂ) * Complex.I).re = 0 := by simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-! ### 1. Theorem 1: Stochastic Integral Representation of $L^*_\alpha(\nu, \gamma)$ -/

/-- Scaling a finite BDLM `ν` by `θ⁻¹` preserves finite-variation Lévy admissibility. -/
theorem hasFiniteVarLevyMeasure_smul_inv {d : ℕ} {α θ : ℝ} (_hθ : 0 < θ)
    {ν : Measure (Vec d)} (hν : IsFiniteBDLM α ν) :
    HasFiniteVarLevyMeasure (ENNReal.ofReal θ⁻¹ • ν) := by
  have := (isFiniteBDLM_iff.mp hν).1
  have : IsFiniteMeasure (ENNReal.ofReal θ⁻¹ • ν) :=
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)⟩
  exact hasFiniteVarLevyMeasure_of_isFiniteMeasure
    (by simp [(isBDLM_iff.mp (isFiniteBDLM_iff.mp hν).2).1])

private lemma continuous_weibullExp {α θ : ℝ} (hα : 0 < α) :
    Continuous (fun s : ℝ ↦ Real.exp (-((α * s / θ) ^ α⁻¹))) :=
  Real.continuous_exp.comp (((Real.continuous_rpow_const (inv_nonneg.mpr hα.le)).comp
    ((continuous_const.mul continuous_id).div_const θ)).neg)

/-- Integrability and value $\int_0^\infty e^{-(\alpha s/\theta)^{1/\alpha}}\,\mathrm{d}s
= \theta\Gamma(\alpha)$ (`GrabchakZhangArXiv.tex` line 421). -/
theorem integral_weibullExp_eq {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-((α * s / θ) ^ α⁻¹))) (Ioi 0) volume ∧
      ∫ s in Ioi (0 : ℝ), Real.exp (-((α * s / θ) ^ α⁻¹)) = θ * Real.Gamma α := by
  let f (s : ℝ) : ℝ := Real.exp (-((α * s / θ) ^ α⁻¹))
  let g (u : ℝ) : ℝ := θ * u ^ α / α
  have himg : g '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s; simp only [mem_image, mem_Ioi, g]
    refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ div_pos (mul_pos hθ (Real.rpow_pos_of_pos hu _)) hα,
      fun hs ↦ ⟨(α * s / θ) ^ α⁻¹, Real.rpow_pos_of_pos (div_pos (mul_pos hα hs) hθ) _, ?_⟩⟩
    rw [← Real.rpow_mul (div_pos (mul_pos hα hs) hθ).le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    field_simp [hα.ne', hθ.ne']
  have hinj : InjOn g (Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    have hr := congrArg (fun x : ℝ ↦ (α * x / θ) ^ α⁻¹) h; dsimp only [g] at hr
    rw [show α * (θ * u₁ ^ α / α) / θ = u₁ ^ α by field_simp [hα.ne', hθ.ne'],
      show α * (θ * u₂ ^ α / α) / θ = u₂ ^ α by field_simp [hα.ne', hθ.ne'],
      ← Real.rpow_mul hu₁.out.le, ← Real.rpow_mul hu₂.out.le,
      mul_inv_cancel₀ hα.ne', Real.rpow_one, Real.rpow_one] at hr; exact hr
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt g (θ * u ^ (α - 1)) (Ioi 0) u :=
    fun u hu ↦ (((Real.hasDerivAt_rpow_const (Or.inl hu.out.ne')).const_mul θ).div_const
      α).hasDerivWithinAt.congr_deriv (by field_simp [hα.ne'])
  have hlint : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (f s) = ENNReal.ofReal (θ * Real.Gamma α) := by
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj,
      Real.Gamma_eq_integral hα, ENNReal.ofReal_mul hθ.le,
      ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hα)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.out.le _)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hder_pos : 0 < θ * u ^ (α - 1) := mul_pos hθ (Real.rpow_pos_of_pos hu _)
    have hfg : f (g u) = Real.exp (-u) := by
      dsimp only [f, g]
      rw [show α * (θ * u ^ α / α) / θ = u ^ α by field_simp [hα.ne', hθ.ne'],
        ← Real.rpow_mul hu.out.le, mul_inv_cancel₀ hα.ne', Real.rpow_one]
    rw [abs_of_pos hder_pos, hfg, ← ENNReal.ofReal_mul hder_pos.le, ← ENNReal.ofReal_mul hθ.le]
    congr 1; ring
  have hnn : ∀ s : ℝ, 0 ≤ f s := fun _ ↦ (Real.exp_pos _).le
  have hint : IntegrableOn f (Ioi 0) volume := ⟨(continuous_weibullExp hα).aestronglyMeasurable, by
    rw [HasFiniteIntegral]; simpa only [Real.eNorm_eq_ofReal (hnn _)] using
      hlint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hnn) hint.aestronglyMeasurable, hlint,
    ENNReal.toReal_ofReal (mul_nonneg hθ.le (Real.Gamma_pos_of_pos hα).le)]

/-- Representation of $M_\alpha$ as the pushforward of
$(\theta^{-1}\nu) \otimes \mathrm{Leb}_{(0,\infty)}$ under
$(y, s) \mapsto e^{-(\alpha s/\theta)^{1/\alpha}} y$. -/
theorem bdlmMeasure_eq_map_prod {d : ℕ} {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    (ν : Measure (Vec d)) [IsFiniteMeasure ν] :
    bdlmMeasure α ν =
      ((ENNReal.ofReal θ⁻¹ • ν).prod (volume.restrict (Ioi (0 : ℝ)))).map
        (fun p : Vec d × ℝ ↦ Real.exp (-((α * p.2 / θ) ^ α⁻¹)) • p.1) := by
  have : IsFiniteMeasure (ENNReal.ofReal θ⁻¹ • ν) :=
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)⟩
  have hmeas : Measurable (fun p : Vec d × ℝ ↦ Real.exp (-((α * p.2 / θ) ^ α⁻¹)) • p.1) :=
    ((continuous_weibullExp hα).measurable.comp measurable_snd).smul measurable_fst
  refine (Measure.ext fun B hB ↦ ?_).symm
  rw [Measure.map_apply hmeas hB, Measure.prod_apply (hmeas hB), lintegral_smul_measure,
    bdlmMeasure_eq_lintegral_scaled_exp hα hθ ν hB]
  congr 1; refine lintegral_congr fun y ↦ ?_
  have hm_pre : MeasurableSet {s : ℝ | Real.exp (-((α * s / θ) ^ α⁻¹)) • y ∈ B} :=
    ((continuous_weibullExp hα).measurable.smul_const y) hB
  rw [show Prod.mk y ⁻¹' ((fun p : Vec d × ℝ ↦ Real.exp (-((α * p.2 / θ) ^ α⁻¹)) • p.1) ⁻¹' B) =
      {s : ℝ | Real.exp (-((α * s / θ) ^ α⁻¹)) • y ∈ B} from rfl,
    Measure.restrict_apply hm_pre, ← lintegral_indicator_one (hm_pre.inter measurableSet_Ioi),
    ← lintegral_indicator measurableSet_Ioi]
  exact lintegral_congr fun s ↦ by
    by_cases hs : s ∈ Ioi (0 : ℝ) <;>
      by_cases hb : Real.exp (-((α * s / θ) ^ α⁻¹)) • y ∈ B <;> simp [hs, hb]

/-- Sato's absolute definability for $f(s) = e^{-(\alpha s/\theta)^{1/\alpha}}$ and
$\nu' = \theta^{-1}\nu$, $\gamma' = (\theta\Gamma(\alpha))^{-1}\gamma$ (`GrabchakZhangArXiv.tex`
lines 167, 408–411). -/
theorem isAbsolutelyDefinable_weibullExp {d : ℕ} {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    {ν : Measure (Vec d)} (hν : IsFiniteBDLM α ν) (γ : Vec d) :
    IsAbsolutelyDefinable (fun s : ℝ ↦ Real.exp (-((α * s / θ) ^ α⁻¹)))
      (ENNReal.ofReal θ⁻¹ • ν) ((θ * Real.Gamma α)⁻¹ • γ) := by
  let f (s : ℝ) : ℝ := Real.exp (-((α * s / θ) ^ α⁻¹))
  let ν' : Measure (Vec d) := ENNReal.ofReal θ⁻¹ • ν
  let γ' : Vec d := (θ * Real.Gamma α)⁻¹ • γ
  have := (isFiniteBDLM_iff.mp hν).1
  have : IsFiniteMeasure ν' := ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)⟩
  have hm1 : Measurable (fun s : ℝ ↦ ENNReal.ofReal (|f s| * ‖γ'‖)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_abs.comp (continuous_weibullExp hα)).mul continuous_const).measurable
  have hm_joint : Measurable (fun p : Vec d × ℝ ↦ ENNReal.ofReal (min 1 (|f p.2| * ‖p.1‖))) :=
    ENNReal.measurable_ofReal.comp (continuous_const.min
      ((continuous_abs.comp ((continuous_weibullExp hα).comp continuous_snd)).mul
        (continuous_norm.comp continuous_fst))).measurable
  rw [isAbsolutelyDefinable_iff, lintegral_add_left hm1]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hpart1 : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (|f s| * ‖γ'‖) ∂volume) =
        ENNReal.ofReal ‖γ'‖ * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (f s) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        rw [abs_of_pos (Real.exp_pos _), mul_comm, ENNReal.ofReal_mul (norm_nonneg _)]
    have hf_fin := (integral_weibullExp_eq hα hθ).1.hasFiniteIntegral
    rw [HasFiniteIntegral] at hf_fin
    exact hpart1 ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by simpa only [Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hf_fin)
  · have hφ_meas : Measurable (fun p : Vec d × ℝ ↦ f p.2 • p.1) :=
      ((continuous_weibullExp hα).measurable.comp measurable_snd).smul measurable_fst
    have hprod : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (min 1 (|f s| * ‖x‖)) ∂ν' ∂volume) =
        ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂(bdlmMeasure α ν) := by
      rw [← lintegral_prod_symm _ hm_joint.aemeasurable, bdlmMeasure_eq_map_prod hα hθ ν,
        lintegral_map (f := fun x : Vec d ↦ ENNReal.ofReal (min ‖x‖ 1))
          (ENNReal.measurable_ofReal.comp (measurable_norm.min measurable_const)) hφ_meas]
      exact lintegral_congr fun p ↦ by rw [norm_smul, Real.norm_eq_abs, min_comm]
    exact hprod ▸ (hasFiniteVarLevyMeasure_iff.mp (hasFiniteVarLevyMeasure_bdlmMeasure hα hν)).2

/-- **Theorem 1 (`thrm: integ rep`)** of Grabchak and Zhang (`arXiv:2305.18634` lines 162–168):
the improper stochastic integral $\int_0^\infty e^{-(\alpha s/\theta)^{1/\alpha}}\,\mathrm{d}Y_s$
exists and has distribution $L^*_\alpha(\nu, \gamma)$. -/
theorem thrm_integ_rep {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → Vec d} {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d)
    (hY : ProbabilityTheory.IsLevyProcess P Y)
    {hν' : HasFiniteVarLevyMeasure (ENNReal.ofReal θ⁻¹ • ν)}
    (hY1 : ProbabilityTheory.HasLaw (Y 1)
      (finVarInfDivDist (ENNReal.ofReal θ⁻¹ • ν) hν' ((θ * Real.Gamma α)⁻¹ • γ)) P) :
    IsAbsolutelyDefinable (fun s : ℝ ↦ Real.exp (-((α * s / θ) ^ α⁻¹)))
        (ENNReal.ofReal θ⁻¹ • ν) ((θ * Real.Gamma α)⁻¹ • γ) ∧
      ∃ I : Ω → Vec d,
        HasImproperStochIntegral P Y (fun s : ℝ ↦ Real.exp (-((α * s / θ) ^ α⁻¹))) I ∧
          ProbabilityTheory.HasLaw I (alphaStarLaw α ν hM γ) P := by
  have hP := hY.isProbabilityMeasure
  let f (s : ℝ) : ℝ := Real.exp (-((α * s / θ) ^ α⁻¹))
  let ν' : Measure (Vec d) := ENNReal.ofReal θ⁻¹ • ν
  let γ' : Vec d := (θ * Real.Gamma α)⁻¹ • γ
  have := (isFiniteBDLM_iff.mp hν).1
  have : IsFiniteMeasure ν' := ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)⟩
  have hf_cont : ContinuousOn f (Ici 0) := (continuous_weibullExp hα).continuousOn
  have hf_abs : IsAbsolutelyDefinable f ν' γ' := isAbsolutelyDefinable_weibullExp hα hθ hν γ
  obtain ⟨I, hI⟩ :=
    exists_hasImproperStochIntegral_of_isAbsolutelyDefinable hY hν' hY1 hf_cont hf_abs
  have : IsProbabilityMeasure (P.map I) :=
    (Measure.isProbabilityMeasure_map_iff (hasImproperStochIntegral_iff.mp hI).1).mpr hP
  refine ⟨hf_abs, I, hI, (hasImproperStochIntegral_iff.mp hI).1, Measure.ext_of_charFun ?_⟩
  ext z; rw [charFun_hasImproperStochIntegral hY hν' hY1 hf_cont hf_abs hI z,
    charFun_alphaStarLaw_eq_exp]; congr 1
  let G (x : Vec d) : ℂ := Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I) - 1
  let H (p : Vec d × ℝ) : ℂ := G (f p.2 • p.1)
  have hφ_meas : Measurable (fun p : Vec d × ℝ ↦ f p.2 • p.1) :=
    ((continuous_weibullExp hα).measurable.comp measurable_snd).smul measurable_fst
  have hG_int : Integrable G (bdlmMeasure α ν) :=
    ((integrable_min_one_mul_norm hM 1).const_mul (2 * (1 + ‖z‖))).mono'
      ((continuous_cexp_inner z).sub continuous_const).aestronglyMeasurable
      (.of_forall fun x ↦ by dsimp only [G]; simpa only [abs_one, one_mul, min_comm,
        real_inner_comm] using norm_cexp_inner_sub_one_le z x)
  have hmap_H : Integrable H (ν'.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hG_map : Integrable G
        ((ν'.prod (volume.restrict (Ioi (0 : ℝ)))).map (fun p : Vec d × ℝ ↦ f p.2 • p.1)) := by
      rwa [← bdlmMeasure_eq_map_prod hα hθ ν]
    exact (integrable_map_measure hG_map.aestronglyMeasurable hφ_meas.aemeasurable).mp hG_map
  have h_drift_eq : (fun s : ℝ ↦ (⟪γ', f s • z⟫ : ℂ) * Complex.I) =
      fun s ↦ f s • ((⟪γ', z⟫ : ℂ) * Complex.I) := by
    funext s; simp only [real_inner_smul_right, Complex.ofReal_mul, Complex.real_smul]; ring
  have h_jump_eq : (fun s ↦ ∫ x, (Complex.exp ((⟪f s • z, x⟫ : ℂ) * Complex.I) - 1) ∂ν') =
      fun s ↦ ∫ x, H (x, s) ∂ν' := by
    funext s; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [H, G, real_inner_smul_left, real_inner_comm x z]
  have hdrift_val : (∫ s in Ioi (0 : ℝ), (⟪γ', f s • z⟫ : ℂ) * Complex.I) =
      (⟪γ, z⟫ : ℂ) * Complex.I := by
    rw [h_drift_eq, integral_smul_const, (integral_weibullExp_eq hα hθ).2, Complex.real_smul]
    have hne : (θ : ℂ) * (Real.Gamma α : ℂ) ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr hθ.ne')
      (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hα).ne')
    simp only [γ', real_inner_smul_left, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [← mul_assoc _ _ Complex.I, ← mul_assoc _ _ (⟪γ, z⟫ : ℂ), mul_inv_cancel₀ hne, one_mul]
  have hjump_val :
      (∫ s in Ioi (0 : ℝ), ∫ x, (Complex.exp ((⟪f s • z, x⟫ : ℂ) * Complex.I) - 1) ∂ν') =
        ∫ x, (Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1) ∂(bdlmMeasure α ν) := by
    have hG_aem : AEStronglyMeasurable G
        ((ν'.prod (volume.restrict (Ioi (0 : ℝ)))).map (fun p : Vec d × ℝ ↦ f p.2 • p.1)) :=
      (bdlmMeasure_eq_map_prod hα hθ ν) ▸ hG_int.aestronglyMeasurable
    rw [h_jump_eq, ← integral_prod_symm H hmap_H]
    exact (integral_map hφ_meas.aemeasurable hG_aem).symm.trans (by
      rw [← bdlmMeasure_eq_map_prod hα hθ ν]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [G, real_inner_comm]))
  simp_rw [finVarInfDivCgf_def]
  rw [integral_add (h_drift_eq ▸ (integral_weibullExp_eq hα hθ).1.smul_const _)
    (h_jump_eq ▸ hmap_H.integral_prod_right), hdrift_val, hjump_val]

/-- Identical-distribution corollary of Theorem 1 (`GrabchakZhangArXiv.tex` lines 162–168). -/
theorem thrm_integ_rep_identDistrib {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {Y : ℝ → Ω → Vec d} {X : Ω' → Vec d} {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    {ν : Measure (Vec d)} (hν : IsFiniteBDLM α ν)
    (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d)
    (hX : ProbabilityTheory.HasLaw X (alphaStarLaw α ν hM γ) P')
    (hY : ProbabilityTheory.IsLevyProcess P Y)
    {hν' : HasFiniteVarLevyMeasure (ENNReal.ofReal θ⁻¹ • ν)}
    (hY1 : ProbabilityTheory.HasLaw (Y 1)
      (finVarInfDivDist (ENNReal.ofReal θ⁻¹ • ν) hν' ((θ * Real.Gamma α)⁻¹ • γ)) P) :
    ∃ I : Ω → Vec d,
      HasImproperStochIntegral P Y (fun s : ℝ ↦ Real.exp (-((α * s / θ) ^ α⁻¹))) I ∧
        ProbabilityTheory.IdentDistrib X I P' P := by
  obtain ⟨_, I, hI, hI_law⟩ := thrm_integ_rep hα hθ hν hM γ hY hY1
  exact ⟨I, hI, hX.aemeasurable, hI_law.aemeasurable, hX.map_eq.trans hI_law.map_eq.symm⟩

/-! ### 2. Non-Vacuity Witnesses: Explicit Finite-Variation Lévy Processes -/

private lemma integral_pow_poissonMeasure {r : ℝ≥0} {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∫ k : ℕ, w ^ k ∂(ProbabilityTheory.poissonMeasure r) =
      Complex.exp (((r : ℝ) : ℂ) * (w - 1)) := by
  have hint : Integrable (fun k : ℕ ↦ w ^ k) (ProbabilityTheory.poissonMeasure r) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (.of_forall fun k ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw)
  have hsum := (NormedSpace.expSeries_div_hasSum_exp (((r : ℝ) : ℂ) * w)).mul_left
    (NormedSpace.exp (-(r : ℝ) : ℂ))
  simp only [← Complex.exp_eq_exp_ℂ] at hsum
  refine (ProbabilityTheory.hasSum_integral_poissonMeasure hint).unique ?_
  rw [show Complex.exp (((r : ℝ) : ℂ) * (w - 1)) =
      Complex.exp (-(r : ℝ) : ℂ) * Complex.exp (((r : ℝ) : ℂ) * w) by
    rw [← Complex.exp_add]; congr 1; ring]
  convert hsum using 1; funext k
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]; ring

private noncomputable def cpdPoissonJump {d : ℕ} (r : ℝ≥0) (t : ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → Vec d)) : Vec d :=
  ∑ k ∈ Finset.range (ProbabilityTheory.poissonCountingProcess r t.toNNReal ω.1), ω.2 k

private lemma measurable_cpdPoissonJump {d : ℕ} (r : ℝ≥0) (t : ℝ) :
    Measurable (cpdPoissonJump (d := d) r t) :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × (ℕ → Vec d) ↦ ∑ k ∈ Finset.range p.1, p.2 k) fun n ↦
      Finset.measurable_sum (Finset.range n) fun k _ ↦ measurable_pi_apply k).comp
    (((ProbabilityTheory.measurable_poissonCountingProcess r t.toNNReal).comp
      measurable_fst).prodMk measurable_snd)

private lemma integral_cpdPoissonJump_inner {d : ℕ} (r : ℝ≥0) (μ_jump : Measure (Vec d))
    [IsProbabilityMeasure μ_jump] (n : ℕ) (grid : Fin (n + 1) → ℝ≥0) (hgrid : Monotone grid)
    (u : Fin n → Vec d) (ω₁ : ℕ → ℝ≥0) :
    ∫ ω₂, Complex.exp ((∑ i : Fin n, ⟪cpdPoissonJump r (grid i.succ) (ω₁, ω₂) -
        cpdPoissonJump r (grid i.castSucc) (ω₁, ω₂), u i⟫ : ℂ) * Complex.I)
      ∂(Measure.infinitePi fun _ ↦ μ_jump) =
    ∏ i : Fin n, (charFun μ_jump (u i)) ^
      (ProbabilityTheory.poissonCountingProcess r (grid i.succ) ω₁ -
        ProbabilityTheory.poissonCountingProcess r (grid i.castSucc) ω₁) := by
  let a (i : Fin n) : ℕ := ProbabilityTheory.poissonCountingProcess r (grid i.castSucc) ω₁
  let b (i : Fin n) : ℕ := ProbabilityTheory.poissonCountingProcess r (grid i.succ) ω₁
  let M : ℕ := ProbabilityTheory.poissonCountingProcess r (grid (Fin.last n)) ω₁
  have hab (i : Fin n) : a i ≤ b i :=
    ProbabilityTheory.monotone_poissonCountingProcess r ω₁ (hgrid (Fin.castSucc_le_succ i))
  have hbM (i : Fin n) : b i ≤ M :=
    ProbabilityTheory.monotone_poissonCountingProcess r ω₁ (hgrid (Fin.le_last i.succ))
  let I (i : Fin n) : Finset ℕ := Finset.Ico (a i) (b i)
  have hI_disj : Pairwise (fun i j ↦ Disjoint (I i) (I j)) := fun i j hij ↦ by
    dsimp only [I]; rw [Finset.disjoint_left]; intro k hki hkj
    simp only [Finset.mem_Ico] at hki hkj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (lt_irrefl k) (hki.2.trans_le ((ProbabilityTheory.monotone_poissonCountingProcess r ω₁
        (hgrid (Fin.succ_le_castSucc_iff.mpr hlt))).trans hkj.1))
    · exact (lt_irrefl k) (hkj.2.trans_le ((ProbabilityTheory.monotone_poissonCountingProcess r ω₁
        (hgrid (Fin.succ_le_castSucc_iff.mpr hgt))).trans hki.1))
  let v (k : ℕ) : Vec d := ∑ i : Fin n, if k ∈ I i then u i else 0
  have hv_eq (i : Fin n) {k : ℕ} (hk : k ∈ I i) : v k = u i := by
    dsimp only [v]; rw [Finset.sum_eq_single i (fun j _ hji ↦ ite_eq_right_iff.mpr fun hkj ↦
      absurd hkj (Finset.disjoint_left.mp (hI_disj hji.symm) hk))
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  have hv_zero (k : ℕ) (hk : k ∉ Finset.univ.biUnion I) : v k = 0 :=
    Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hki ↦
      absurd (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hki⟩) hk
  have hexp_lhs (ω₂ : ℕ → Vec d) :
      Complex.exp ((∑ i : Fin n, ⟪cpdPoissonJump r (grid i.succ) (ω₁, ω₂) -
        cpdPoissonJump r (grid i.castSucc) (ω₁, ω₂), u i⟫ : ℂ) * Complex.I) =
      ∏ k : Fin M, Complex.exp ((⟪ω₂ k.1, v k.1⟫ : ℂ) * Complex.I) := by
    have h1 (i : Fin n) : cpdPoissonJump r (grid i.succ) (ω₁, ω₂) -
        cpdPoissonJump r (grid i.castSucc) (ω₁, ω₂) = ∑ k ∈ I i, ω₂ k := by
      dsimp only [cpdPoissonJump, I]; simp only [Real.toNNReal_coe]
      change ∑ k ∈ Finset.range (b i), ω₂ k - ∑ k ∈ Finset.range (a i), ω₂ k = _
      rw [← Finset.sum_range_add_sum_Ico ω₂ (hab i), add_sub_cancel_left]
    have hsum_eq :
        (∑ i : Fin n, ⟪cpdPoissonJump r (grid i.succ) (ω₁, ω₂) -
          cpdPoissonJump r (grid i.castSucc) (ω₁, ω₂), u i⟫) = ∑ k : Fin M, ⟪ω₂ k.1, v k.1⟫ := by
      simp_rw [h1, sum_inner]
      have h2 : ∑ i : Fin n, ∑ k ∈ I i, ⟪ω₂ k, u i⟫ = ∑ i : Fin n, ∑ k ∈ I i, ⟪ω₂ k, v k⟫ :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ by rw [hv_eq i hk]
      rw [h2, ← Finset.sum_biUnion (fun i _ j _ hij ↦ hI_disj hij),
        ← Finset.sum_range (fun k ↦ ⟪ω₂ k, v k⟫)]
      exact Finset.sum_subset (Finset.biUnion_subset.mpr fun i _ k hk ↦
        Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le (hbM i)))
        fun k _ hk ↦ by rw [hv_zero k hk, inner_zero_right]
    rw [← Complex.ofReal_sum, hsum_eq, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hexp_lhs]
  let Y₂ (k : Fin M) (ω₂ : ℕ → Vec d) : Vec d := ω₂ k.1
  have hind₂ : ProbabilityTheory.iIndepFun Y₂ (Measure.infinitePi fun _ ↦ μ_jump) :=
    (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ_jump)
      (X := fun _ (x : Vec d) ↦ x) fun _ ↦ measurable_id).precomp Fin.val_injective
  have hm₂ (k : Fin M) : AEMeasurable (Y₂ k) (Measure.infinitePi fun _ ↦ μ_jump) :=
    (measurable_pi_apply k.1).aemeasurable
  let g₂ (k : Fin M) (x : Vec d) : ℂ := Complex.exp ((⟪x, v k.1⟫ : ℂ) * Complex.I)
  have hg₂ (k : Fin M) : AEStronglyMeasurable (g₂ k)
      ((Measure.infinitePi fun _ ↦ μ_jump).map (Y₂ k)) :=
    (continuous_cexp_inner (v k.1)).aestronglyMeasurable
  rw [hind₂.integral_fun_prod_comp hm₂ hg₂]
  have hfac₂ (k : Fin M) : ∫ ω₂, g₂ k (Y₂ k ω₂) ∂(Measure.infinitePi fun _ ↦ μ_jump) =
      charFun μ_jump (v k.1) := by
    rw [← integral_map (hm₂ k) (hg₂ k),
      (_root_.measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ_jump) k.1).map_eq, charFun_apply]
  simp_rw [hfac₂]; rw [← Finset.prod_range (fun k ↦ charFun μ_jump (v k))]
  have hsub : Finset.univ.biUnion I ⊆ Finset.range M := Finset.biUnion_subset.mpr fun i _ k hk ↦
    Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le (hbM i))
  rw [← Finset.prod_subset hsub fun k _ hk ↦ by
      rw [hv_zero k hk, charFun_zero, measureReal_def, measure_univ, ENNReal.toReal_one,
        Complex.ofReal_one],
    Finset.prod_biUnion (fun i _ j _ hij ↦ hI_disj hij)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Finset.prod_congr rfl (fun k hk ↦ by rw [hv_eq i hk]), Finset.prod_const, Nat.card_Ico]

private lemma integral_poissonCountingProcess_outer (r : ℝ≥0) (m : ℕ)
    (grid : Fin (m + 1) → ℝ≥0) (hgrid : Monotone grid) (w : Fin m → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ∫ ω₁, ∏ i : Fin m, w i ^
        (ProbabilityTheory.poissonCountingProcess r (grid i.succ) ω₁ -
          ProbabilityTheory.poissonCountingProcess r (grid i.castSucc) ω₁)
      ∂ProbabilityTheory.unitExpSeqLaw =
    ∏ i : Fin m, Complex.exp (((r * (grid i.succ - grid i.castSucc) : ℝ≥0) : ℝ) * (w i - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Fin.prod_univ_castSucc]
    let s₀ : ℝ≥0 := grid (Fin.last m).castSucc; let t₀ : ℝ≥0 := grid (Fin.last m).succ
    have hst₀ : s₀ ≤ t₀ := hgrid (Fin.castSucc_le_succ (Fin.last m))
    have hle_succ (i : Fin m) : grid i.castSucc.succ ≤ s₀ := hgrid (Fin.le_def.mpr i.isLt)
    have hle_cast (i : Fin m) : grid i.castSucc.castSucc ≤ s₀ := hgrid (Fin.le_def.mpr i.isLt.le)
    let φ : (Set.Iic s₀ → ℕ) → ℂ := fun h ↦ ∏ i : Fin m, w i.castSucc ^
      (h ⟨grid i.castSucc.succ, hle_succ i⟩ - h ⟨grid i.castSucc.castSucc, hle_cast i⟩)
    have hφ_meas : Measurable φ := Finset.measurable_prod _ fun i _ ↦ Measurable.of_discrete.comp
      ((measurable_pi_apply (⟨grid i.castSucc.succ, hle_succ i⟩ : Set.Iic s₀)).sub
        (measurable_pi_apply (⟨grid i.castSucc.castSucc, hle_cast i⟩ : Set.Iic s₀)))
    let ψ (k : ℕ) : ℂ := w (Fin.last m) ^ k
    have hm_tail : Measurable (fun ω₁ ↦ ProbabilityTheory.poissonCountingProcess r t₀ ω₁ -
        ProbabilityTheory.poissonCountingProcess r s₀ ω₁) :=
      (ProbabilityTheory.measurable_poissonCountingProcess r t₀).sub
        (ProbabilityTheory.measurable_poissonCountingProcess r s₀)
    have hsplit := ((ProbabilityTheory.indepFun_poissonCountingProcess_sub_history r hst₀).symm.comp
      hφ_meas (Measurable.of_discrete (f := ψ))).integral_fun_mul_eq_mul_integral
      (hφ_meas.comp (measurable_pi_iff.mpr fun u ↦
        ProbabilityTheory.measurable_poissonCountingProcess r u.1)).aestronglyMeasurable
      (Measurable.of_discrete.comp hm_tail).aestronglyMeasurable
    have hih := ih (fun j : Fin (m + 1) ↦ grid j.castSucc)
      (fun _ _ hij ↦ hgrid hij) (fun i ↦ w i.castSucc) (fun i ↦ hw i.castSucc)
    simp only [Fin.castSucc_succ] at hih
    have htail_val : ∫ ω₁, ψ (ProbabilityTheory.poissonCountingProcess r t₀ ω₁ -
        ProbabilityTheory.poissonCountingProcess r s₀ ω₁) ∂ProbabilityTheory.unitExpSeqLaw =
        Complex.exp (((r * (t₀ - s₀) : ℝ≥0) : ℝ) * (w (Fin.last m) - 1)) := by
      rw [← integral_map hm_tail.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
        (ProbabilityTheory.hasLaw_poissonCountingProcess_sub r hst₀).map_eq]
      exact integral_pow_poissonMeasure (hw (Fin.last m))
    change ∫ ω₁, (φ ∘ fun ω₁ (u : Set.Iic s₀) ↦
        ProbabilityTheory.poissonCountingProcess r u.1 ω₁) ω₁ *
        (ψ ∘ fun ω₁ ↦ ProbabilityTheory.poissonCountingProcess r t₀ ω₁ -
          ProbabilityTheory.poissonCountingProcess r s₀ ω₁) ω₁
        ∂ProbabilityTheory.unitExpSeqLaw = _
    rw [hsplit]
    change (∫ ω₁, ∏ i : Fin m, w i.castSucc ^
        (ProbabilityTheory.poissonCountingProcess r (grid i.castSucc.succ) ω₁ -
          ProbabilityTheory.poissonCountingProcess r (grid i.castSucc.castSucc) ω₁)
        ∂ProbabilityTheory.unitExpSeqLaw) *
        (∫ ω₁, ψ (ProbabilityTheory.poissonCountingProcess r t₀ ω₁ -
          ProbabilityTheory.poissonCountingProcess r s₀ ω₁) ∂ProbabilityTheory.unitExpSeqLaw) = _
    rw [hih, htail_val]

private lemma charFun_cpdPoissonJump_joint {d : ℕ} (r : ℝ≥0) (μ_jump : Measure (Vec d))
    [IsProbabilityMeasure μ_jump] (n : ℕ) (grid : Fin (n + 1) → ℝ≥0) (hgrid : Monotone grid)
    (u : WithLp 2 (Fin n → Vec d)) :
    charFun ((ProbabilityTheory.unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ μ_jump)).map
      (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦
        cpdPoissonJump r (grid i.succ) ω - cpdPoissonJump r (grid i.castSucc) ω))) u =
      ∏ i : Fin n, Complex.exp (((r * (grid i.succ - grid i.castSucc) : ℝ≥0) : ℝ) *
        (charFun μ_jump (u.ofLp i) - 1)) := by
  let P : Measure ((ℕ → ℝ≥0) × (ℕ → Vec d)) :=
    ProbabilityTheory.unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ μ_jump)
  change charFun (P.map _) _ = _
  let Δ (i : Fin n) (ω : (ℕ → ℝ≥0) × (ℕ → Vec d)) : Vec d :=
    cpdPoissonJump r (grid i.succ) ω - cpdPoissonJump r (grid i.castSucc) ω
  have hΔ_meas (i : Fin n) : Measurable (Δ i) :=
    (measurable_cpdPoissonJump r (grid i.succ)).sub (measurable_cpdPoissonJump r (grid i.castSucc))
  have hto_meas : Measurable (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ Δ i ω)) :=
    (WithLp.measurable_toLp 2 (Fin n → Vec d)).comp (measurable_pi_iff.mpr hΔ_meas)
  let f_joint (ω : (ℕ → ℝ≥0) × (ℕ → Vec d)) : ℂ :=
    Complex.exp ((∑ i : Fin n, ⟪Δ i ω, u.ofLp i⟫ : ℂ) * Complex.I)
  have hf_meas : Measurable f_joint := (Complex.continuous_exp.comp
    (continuous_id.mul (continuous_const : Continuous fun _ : ℂ ↦ Complex.I))).measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ Complex.continuous_ofReal.measurable.comp
        ((continuous_id.inner
          (continuous_const : Continuous fun _ : Vec d ↦ u.ofLp i)).measurable.comp
            (hΔ_meas i)))
  have hf_int : Integrable f_joint P := Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (.of_forall fun ω ↦ by
      have hre : ((∑ i : Fin n, ⟪Δ i ω, u.ofLp i⟫ : ℂ) * Complex.I).re = 0 := by simp
      rw [Complex.norm_exp, hre, Real.exp_zero])
  rw [charFun_apply,
    integral_map hto_meas.aemeasurable (continuous_cexp_inner u).aestronglyMeasurable,
    show (fun ω ↦ Complex.exp
      ((⟪WithLp.toLp 2 (fun i : Fin n ↦ Δ i ω), u⟫ : ℂ) * Complex.I)) = f_joint by
        funext ω; simp [f_joint, PiLp.inner_apply, Δ],
    integral_prod f_joint hf_int]
  simp_rw [f_joint, Δ, integral_cpdPoissonJump_inner r μ_jump n grid hgrid u.ofLp]
  exact integral_poissonCountingProcess_outer r n grid hgrid
    (fun i ↦ charFun μ_jump (u.ofLp i)) (fun i ↦ norm_charFun_le_one _)

private lemma charFun_cpdPoissonJump_sub {d : ℕ} (r : ℝ≥0) (μ_jump : Measure (Vec d))
    [IsProbabilityMeasure μ_jump] {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (z : Vec d) :
    charFun ((ProbabilityTheory.unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ μ_jump)).map
      (fun ω ↦ cpdPoissonJump r t ω - cpdPoissonJump r s ω)) z =
      Complex.exp (((r : ℝ) * (t - s) : ℂ) * (charFun μ_jump z - 1)) := by
  let P : Measure ((ℕ → ℝ≥0) × (ℕ → Vec d)) :=
    ProbabilityTheory.unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ μ_jump)
  change charFun (P.map _) _ = _
  let grid : Fin 2 → ℝ≥0 := ![s.toNNReal, t.toNNReal]
  have hgrid : Monotone grid := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [grid, le_rfl]
    · exact Real.toNNReal_le_toNNReal hst
    · simp at hij
  have hmap1 : charFun (P.map (fun ω ↦ cpdPoissonJump r t ω - cpdPoissonJump r s ω)) z =
      charFun (P.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin 1 ↦
        cpdPoissonJump r (grid i.succ) ω - cpdPoissonJump r (grid i.castSucc) ω)))
        (WithLp.toLp 2 fun _ : Fin 1 ↦ z) := by
    rw [charFun_apply, charFun_apply,
      integral_map (φ := fun ω ↦ cpdPoissonJump r t ω - cpdPoissonJump r s ω)
        ((measurable_cpdPoissonJump r t).sub (measurable_cpdPoissonJump r s)).aemeasurable
        (continuous_cexp_inner z).aestronglyMeasurable,
      integral_map (φ := fun ω ↦ WithLp.toLp 2 (fun i : Fin 1 ↦
        cpdPoissonJump r (grid i.succ) ω - cpdPoissonJump r (grid i.castSucc) ω))
        ((WithLp.measurable_toLp 2 (Fin 1 → Vec d)).comp (measurable_pi_iff.mpr fun _ ↦
          (measurable_cpdPoissonJump r _).sub (measurable_cpdPoissonJump r _))).aemeasurable
        (continuous_cexp_inner (WithLp.toLp 2 fun _ : Fin 1 ↦ z)).aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      simp [PiLp.inner_apply, grid, Real.coe_toNNReal s hs, Real.coe_toNNReal t (hs.trans hst)])
  rw [hmap1, charFun_cpdPoissonJump_joint r μ_jump 1 grid hgrid (WithLp.toLp 2 fun _ : Fin 1 ↦ z)]
  simp only [Fin.prod_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one,
    Matrix.cons_val_zero, grid]
  congr 2; rw [NNReal.coe_mul, NNReal.coe_sub (Real.toNNReal_le_toNNReal hst),
    Real.coe_toNNReal t (hs.trans hst), Real.coe_toNNReal s hs]; push_cast; ring

private lemma hasIndepIncrements_cpdPoissonJump {d : ℕ} (r : ℝ≥0) (μ_jump : Measure (Vec d))
    [IsProbabilityMeasure μ_jump] :
    ProbabilityTheory.HasIndepIncrements (fun t : ℝ≥0 ↦ cpdPoissonJump (d := d) r t)
      (ProbabilityTheory.unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ μ_jump)) := by
  intro n grid hgrid
  rw [ProbabilityTheory.iIndepFun_iff_charFun_pi]
  · intro t'
    refine (charFun_cpdPoissonJump_joint r μ_jump n grid hgrid t').trans
      (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [charFun_cpdPoissonJump_sub r μ_jump (NNReal.coe_nonneg _)
      (NNReal.coe_le_coe.mpr (hgrid (Fin.castSucc_le_succ i))) (t'.ofLp i)]
    push_cast; rw [NNReal.coe_sub (hgrid (Fin.castSucc_le_succ i)), Complex.ofReal_sub]
  · exact fun i ↦ ((measurable_cpdPoissonJump r (grid i.succ)).sub
      (measurable_cpdPoissonJump r (grid i.castSucc))).aemeasurable

private lemma isLevyProcess_cpdPoissonJump {d : ℕ} (r : ℝ≥0) (μ_jump : Measure (Vec d))
    [IsProbabilityMeasure μ_jump] :
    ProbabilityTheory.IsLevyProcess
      (ProbabilityTheory.unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ μ_jump))
      (cpdPoissonJump (d := d) r) := by
  let Ω := (ℕ → ℝ≥0) × (ℕ → Vec d)
  let P : Measure Ω := ProbabilityTheory.unitExpSeqLaw.prod (Measure.infinitePi fun _ ↦ μ_jump)
  have hJ_zero (ω : Ω) : cpdPoissonJump r 0 ω = 0 := by
    simp [cpdPoissonJump, ProbabilityTheory.poissonCountingProcess_zero_time]
  have hJ_cadlag (ω : Ω) : IsCadlag (fun t : ℝ≥0 ↦ cpdPoissonJump r (t : ℝ) ω) := by
    rw [show (fun t : ℝ≥0 ↦ cpdPoissonJump r (t : ℝ) ω) =
        (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ω.2 k) ∘
          (fun t : ℝ≥0 ↦ ProbabilityTheory.poissonCountingProcess r t ω.1) from
      funext fun t ↦ by simp [cpdPoissonJump]]
    exact (ProbabilityTheory.isCadlag_poissonCountingProcess r ω.1).continuous_comp
      continuous_of_discreteTopology
  have hJ_stat : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      Measure.map (fun ω ↦ cpdPoissonJump r t ω - cpdPoissonJump r s ω) P =
        Measure.map (cpdPoissonJump r (t - s)) P := fun s t hs hst ↦
    Measure.ext_of_charFun (funext fun z ↦ by
      have h0 : charFun (P.map (cpdPoissonJump r (t - s))) z =
          charFun (P.map (fun ω ↦ cpdPoissonJump r (t - s) ω - cpdPoissonJump r 0 ω)) z := by
        congr 2; funext ω; rw [hJ_zero ω, sub_zero]
      rw [charFun_cpdPoissonJump_sub r μ_jump hs hst z, h0,
        charFun_cpdPoissonJump_sub r μ_jump le_rfl (sub_nonneg.mpr hst) z]
      simp only [Complex.ofReal_sub, Complex.ofReal_zero, sub_zero])
  have hJ_cont : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun s ↦ P {ω | ε < ‖cpdPoissonJump r s ω - cpdPoissonJump r t ω‖})
        (𝓝[Ici 0] t) (𝓝 0) := fun t ht ε hε ↦ by
    have hbd : ∀ s ∈ Ici (0 : ℝ), P {ω | ε < ‖cpdPoissonJump r s ω - cpdPoissonJump r t ω‖} ≤
        ENNReal.ofReal (1 - Real.exp (-((r : ℝ) * |s - t|))) := fun s hs ↦ by
      have h_aux (u : ℝ) (hu : 0 ≤ u) :
          P {ω | ε < ‖cpdPoissonJump r u ω‖} ≤ ENNReal.ofReal (1 - Real.exp (-((r : ℝ) * u))) := by
        let N (ω₁ : ℕ → ℝ≥0) : ℕ := ProbabilityTheory.poissonCountingProcess r u.toNNReal ω₁
        have hsub : {ω : Ω | ε < ‖cpdPoissonJump r u ω‖} ⊆ {ω : Ω | N ω.1 ≠ 0} :=
          fun ω hω hN0 ↦ by
            dsimp only [N] at hN0
            have h0' : cpdPoissonJump r u ω = 0 := by simp [cpdPoissonJump, hN0]
            change ε < ‖cpdPoissonJump r u ω‖ at hω; rw [h0', norm_zero] at hω
            exact hε.not_ge hω.le
        have h_fst : P {ω : Ω | N ω.1 ≠ 0} = ProbabilityTheory.unitExpSeqLaw {ω₁ | N ω₁ ≠ 0} :=
          (MeasureTheory.measurePreserving_fst (μ := ProbabilityTheory.unitExpSeqLaw)
            (ν := Measure.infinitePi fun _ : ℕ ↦ μ_jump)).measure_preimage
              ((MeasurableSet.compl (measurableSet_singleton 0)).preimage
                (ProbabilityTheory.measurable_poissonCountingProcess r
                  u.toNNReal)).nullMeasurableSet
        have h_pois : ProbabilityTheory.unitExpSeqLaw {ω₁ | N ω₁ ≠ 0} =
            ENNReal.ofReal (1 - Real.exp (-((r : ℝ) * u))) := by
          have hpre : ProbabilityTheory.unitExpSeqLaw {ω₁ | N ω₁ ≠ 0} =
              (ProbabilityTheory.poissonMeasure (r * u.toNNReal)) ({0}ᶜ) := by
            rw [← (ProbabilityTheory.hasLaw_poissonCountingProcess r u.toNNReal).map_eq,
              Measure.map_apply (ProbabilityTheory.measurable_poissonCountingProcess r u.toNNReal)
                (measurableSet_singleton 0).compl]; rfl
          rw [hpre, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ,
            ProbabilityTheory.poissonMeasure_singleton]
          simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, NNReal.coe_mul,
            Real.coe_toNNReal u hu, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
        exact (measure_mono hsub).trans (h_fst.trans h_pois).le
      let a := min s t; let b := max s t
      have hmset : MeasurableSet {x : Vec d | ε < ‖x‖} :=
        measurableSet_lt measurable_const measurable_norm
      have heq_set : P {ω | ε < ‖cpdPoissonJump r s ω - cpdPoissonJump r t ω‖} =
          P {ω | ε < ‖cpdPoissonJump r b ω - cpdPoissonJump r a ω‖} := by
        rcases le_total s t with h | h
        · simp only [a, b, min_eq_left h, max_eq_right h]; congr 1; ext ω; simp [norm_sub_rev]
        · simp only [a, b, min_eq_right h, max_eq_left h]
      rw [heq_set, show P {ω | ε < ‖cpdPoissonJump r b ω - cpdPoissonJump r a ω‖} =
          P ((fun ω ↦ cpdPoissonJump r b ω - cpdPoissonJump r a ω) ⁻¹' {x | ε < ‖x‖}) from rfl,
        ← Measure.map_apply (f := fun ω ↦ cpdPoissonJump r b ω - cpdPoissonJump r a ω)
          ((measurable_cpdPoissonJump r b).sub (measurable_cpdPoissonJump r a)) hmset,
        hJ_stat (le_min hs ht) min_le_max,
        Measure.map_apply (measurable_cpdPoissonJump r (b - a)) hmset,
        show b - a = |s - t| from (max_sub_min_eq_abs s t).trans (abs_sub_comm t s)]
      exact h_aux |s - t| (abs_nonneg _)
    have hc : Continuous (fun s : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-((r : ℝ) * |s - t|)))) :=
      ENNReal.continuous_ofReal.comp (continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const).abs).neg))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hc.tendsto t).mono_left nhdsWithin_le_nhds)
      (.of_forall fun _ ↦ zero_le) (eventually_nhdsWithin_of_forall hbd)
  rw [ProbabilityTheory.isLevyProcess_iff, ProbabilityTheory.isLevyProcessInProb_iff]
  exact ⟨⟨inferInstance, fun _ _ ↦ measurable_cpdPoissonJump r _, .of_forall hJ_zero,
    hasIndepIncrements_cpdPoissonJump r μ_jump, hJ_stat, hJ_cont⟩, hJ_cadlag, hJ_zero⟩

/-- Explicit construction of a càdlàg Lévy process `Y` with $Y_1 \sim \mathrm{ID}_0(\nu', \gamma')$
for any finite jump measure `ν'` with `ν' {0} = 0` and drift `γ'`. -/
theorem exists_levyProcess_finVarInfDiv {d : ℕ} (ν' : Measure (Vec d))
    [IsFiniteMeasure ν'] (h0 : ν' {0} = 0) (γ' : Vec d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : ℝ → Ω → Vec d),
      ProbabilityTheory.IsLevyProcess P Y ∧ ProbabilityTheory.HasLaw (Y 1)
        (finVarInfDivDist ν' (hasFiniteVarLevyMeasure_of_isFiniteMeasure h0) γ') P := by
  let r : ℝ≥0 := (ν' Set.univ).toNNReal
  let μ_jump : Measure (Vec d) :=
    if ν' Set.univ = 0 then Measure.dirac 0 else ProbabilityTheory.cond ν' Set.univ
  have : IsProbabilityMeasure μ_jump := by
    dsimp only [μ_jump]; split_ifs with h
    · infer_instance
    · exact ProbabilityTheory.cond_isProbabilityMeasure h
  let Ω := (ℕ → ℝ≥0) × (ℕ → Vec d)
  let P : Measure Ω := ProbabilityTheory.unitExpSeqLaw.prod (Measure.infinitePi fun _ ↦ μ_jump)
  let Y (t : ℝ) (ω : Ω) : Vec d := cpdPoissonJump r t ω + t • γ'
  have hY : ProbabilityTheory.IsLevyProcess P Y :=
    ProbabilityTheory.isLevyProcess_add_mul_const (isLevyProcess_cpdPoissonJump r μ_jump) γ'
  have h_rate_mul (v : Vec d) : ((r : ℝ) : ℂ) * (charFun μ_jump v - 1) =
      ∫ x, (Complex.exp ((⟪v, x⟫ : ℂ) * Complex.I) - 1) ∂ν' := by
    by_cases hν0 : ν' Set.univ = 0
    · simp [r, Measure.measure_univ_eq_zero.mp hν0]
    · have : IsProbabilityMeasure (ProbabilityTheory.cond ν' Set.univ) :=
        ProbabilityTheory.cond_isProbabilityMeasure hν0
      have hint_v : Integrable (fun x : Vec d ↦ Complex.exp ((⟪x, v⟫ : ℂ) * Complex.I))
          (ProbabilityTheory.cond ν' Set.univ) :=
        Integrable.of_bound (continuous_cexp_inner v).aestronglyMeasurable 1
          (.of_forall fun x ↦ (norm_cexp_inner_eq_one x v).le)
      dsimp only [μ_jump]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hν0, charFun_apply]
      calc ((r : ℝ) : ℂ) * ((∫ x, Complex.exp ((⟪x, v⟫ : ℂ) * Complex.I)
              ∂(ProbabilityTheory.cond ν' Set.univ)) - 1)
          = ((r : ℝ) : ℂ) * ∫ x, (Complex.exp ((⟪x, v⟫ : ℂ) * Complex.I) - 1)
              ∂(ProbabilityTheory.cond ν' Set.univ) := by
            rw [integral_sub hint_v (integrable_const (1 : ℂ)), integral_const]; simp
        _ = ∫ x, (Complex.exp ((⟪v, x⟫ : ℂ) * Complex.I) - 1) ∂ν' := by
            simp_rw [ProbabilityTheory.cond, Measure.restrict_univ, integral_smul_measure,
              ENNReal.toReal_inv, Complex.real_smul, real_inner_comm _ v]
            rw [show (r : ℝ) = (ν' Set.univ).toReal from rfl, Complex.ofReal_inv, ← mul_assoc,
              mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
                (ENNReal.toReal_pos hν0 (measure_ne_top _ _)).ne'), one_mul]
  refine ⟨Ω, inferInstance, P, Y, hY, (hY.measurable_eval zero_le_one).aemeasurable,
    finVarInfDivDist_eq_of_charFun (hasFiniteVarLevyMeasure_of_isFiniteMeasure h0) fun z ↦ ?_⟩
  have hsub1 : (fun ω : Ω ↦ cpdPoissonJump r 1 ω - cpdPoissonJump r 0 ω) = cpdPoissonJump r 1 :=
    funext fun ω ↦ by simp [cpdPoissonJump, ProbabilityTheory.poissonCountingProcess_zero_time]
  rw [show Y 1 = (· + γ') ∘ cpdPoissonJump r 1 by funext ω; simp [Y],
    ← Measure.map_map (by fun_prop) (measurable_cpdPoissonJump r 1), charFun_map_add_const,
    ← hsub1, charFun_cpdPoissonJump_sub r μ_jump le_rfl zero_le_one z]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, mul_one, h_rate_mul z,
    ← Complex.exp_add]
  congr 1; rw [finVarInfDivCgf_def, add_comm]

/-- Non-vacuity witness for Theorem 1 (`thrm_integ_rep`) with $\alpha = 1$, $\theta = 1$, $d = 1$,
$\nu = \delta_{e_0}$, and $\gamma = 0$. -/
theorem thrm_integ_rep_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : ℝ → Ω → Vec 1)
      (hM : HasFiniteVarLevyMeasure
        (bdlmMeasure 1 (Measure.dirac (EuclideanSpace.single 0 (1 : ℝ))))),
      ProbabilityTheory.IsLevyProcess P Y ∧ ∃ I : Ω → Vec 1,
        HasImproperStochIntegral P Y (fun s : ℝ ↦ Real.exp (-((1 * s / 1) ^ (1 : ℝ)⁻¹))) I ∧
          ProbabilityTheory.HasLaw I
            (alphaStarLaw 1 (Measure.dirac (EuclideanSpace.single 0 (1 : ℝ))) hM 0) P := by
  let x₀ : Vec 1 := EuclideanSpace.single 0 (1 : ℝ)
  let ν : Measure (Vec 1) := Measure.dirac x₀
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hx₀_ne : x₀ ≠ 0 := by rw [← norm_ne_zero_iff, hx₀_norm]; exact one_ne_zero
  have hbdlm : IsFiniteBDLM 1 ν := by
    rw [isFiniteBDLM_iff, isBDLM_iff]
    refine ⟨inferInstance, ⟨by simp [ν, hx₀_ne.symm], ENNReal.add_lt_top.mpr ⟨?_, ?_⟩⟩⟩
    · exact ((setLIntegral_le_lintegral _ _).trans_eq
        (lintegral_dirac' _ (by fun_prop))).trans_lt ENNReal.ofReal_lt_top
    · have hzero : ν.restrict {x : Vec 1 | 2 < ‖x‖} = 0 := by
        rw [Measure.restrict_eq_zero]; simp [ν, hx₀_norm]
      simp [hzero]
  have hM := hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one hbdlm
  let ν' : Measure (Vec 1) := ENNReal.ofReal (1 : ℝ)⁻¹ • ν
  have : IsFiniteMeasure ν' := ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)⟩
  have h0' : ν' {0} = 0 := by simp [ν', ν, hx₀_ne.symm]
  obtain ⟨Ω, _, P, Y, hY, hY1⟩ := exists_levyProcess_finVarInfDiv ν' h0' ((1 * Real.Gamma 1)⁻¹ • 0)
  obtain ⟨_, I, hI, hI_law⟩ := thrm_integ_rep zero_lt_one zero_lt_one hbdlm hM 0 hY hY1
  exact ⟨Ω, inferInstance, P, Y, hM, hY, I, hI, hI_law⟩

end

end Papers.arxiv_2305_18634
