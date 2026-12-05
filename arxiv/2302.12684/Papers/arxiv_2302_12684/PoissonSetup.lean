module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat V. Burnashev, "On Stein's lemma in
   hypotheses testing in general non-asymptotic case", arXiv:2302.12684 (v1),
   https://arxiv.org/abs/2302.12684v1, DOI: https://doi.org/10.1007/s11203-022-09278-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12684.MainBounds
public import TauCeti.Probability.PointProcess.Poisson.Construction
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance

/-!
# Example 1 Setup: Poisson Process Intensities, Laws, and Moments

Core definitions, measurability, and first and second moment formulas for inhomogeneous Poisson
processes on `(0, T]`, supporting `Papers.arxiv_2302_12684.PoissonExample` (Section 3,
Example 1 of Burnashev, 2022).

## Main declarations

* `Papers.arxiv_2302_12684.poissonIntensity`: Intensity measure on `ℝ` supported on `(0, T]` with
  Lebesgue density `p`.
* `Papers.arxiv_2302_12684.poissonProcessLaw`: Probability law on `Measure ℝ` of a Poisson point
  process with intensity `p` on `(0, T]`.
* `Papers.arxiv_2302_12684.intensityInner`: Inner product `(f, s) = ∫ t in (0, T], f(t) s(t) dt`
  (`\eqref{not1}`).
* `Papers.arxiv_2302_12684.pointProcessIntegral`: Stochastic integral `(f, dx) = ∫ t in (0, T],
  f(t) dx(t)` (`\eqref{not1}`).
* `Papers.arxiv_2302_12684.poissonLikelihoodRatio`: Radon--Nikodym density `dP_p / dP_q`
  (`\eqref{radnic}`).
* `Papers.arxiv_2302_12684.integral_pointProcessIntegral` and
  `Papers.arxiv_2302_12684.integral_pointProcessIntegral_sq`: First and second moment formulas
  `\eqref{radnic3}`.

## Source correspondence

* Section 3, Example 1:
  Poisson process laws, inner products, stochastic integrals, and moments (`arXiv:2302.12684v1`).

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_12684

section Definitions

/-- Intensity measure `Λ_p` on `ℝ` supported on `(0, T]` with Lebesgue density `p`. -/
@[expose] noncomputable def poissonIntensity (p : ℝ → ℝ) (T : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal (p t))

/-- Unfolding lemma for `poissonIntensity`. -/
theorem poissonIntensity_def (p : ℝ → ℝ) (T : ℝ) :
    poissonIntensity p T =
      (volume.restrict (Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal (p t)) :=
  rfl

/-- Every `poissonIntensity p T` is `SigmaFinite`, since `ENNReal.ofReal (p t) < ∞` everywhere. -/
instance instSigmaFinitePoissonIntensity (p : ℝ → ℝ) (T : ℝ) :
    SigmaFinite (poissonIntensity p T) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- Probability law `P_p` on `Measure ℝ` of a Poisson process on `(0, T]` with intensity `p`
(`\eqref{mod1a}`). -/
@[expose] noncomputable def poissonProcessLaw (p : ℝ → ℝ) (T : ℝ) : Measure (Measure ℝ) :=
  (poissonIntensity p T).poissonLaw

/-- Unfolding lemma for `poissonProcessLaw`. -/
theorem poissonProcessLaw_def (p : ℝ → ℝ) (T : ℝ) :
    poissonProcessLaw p T = (poissonIntensity p T).poissonLaw :=
  rfl

/-- Every `poissonProcessLaw p T` is a probability measure. -/
instance instIsProbabilityMeasurePoissonProcessLaw (p : ℝ → ℝ) (T : ℝ) :
    IsProbabilityMeasure (poissonProcessLaw p T) := by
  rw [poissonProcessLaw_def]
  infer_instance

/-- Deterministic `L²((0, T])` pairing `(f, s) = ∫ t in (0, T], f(t) s(t) dt` (`\eqref{not1}`). -/
@[expose] noncomputable def intensityInner (f s : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in Ioc 0 T, f t * s t

/-- Unfolding lemma for `intensityInner`. -/
theorem intensityInner_def (f s : ℝ → ℝ) (T : ℝ) :
    intensityInner f s T = ∫ t in Ioc 0 T, f t * s t :=
  rfl

/-- Stochastic integral `(f, dx) = ∫ t in (0, T], f(t) dx(t)` against a point measure `x`
(`\eqref{not1}`). -/
@[expose] noncomputable def pointProcessIntegral (f : ℝ → ℝ) (T : ℝ) (x : Measure ℝ) : ℝ :=
  ∫ t in Ioc 0 T, f t ∂x

/-- Unfolding lemma for `pointProcessIntegral`. -/
theorem pointProcessIntegral_def (f : ℝ → ℝ) (T : ℝ) (x : Measure ℝ) :
    pointProcessIntegral f T x = ∫ t in Ioc 0 T, f t ∂x :=
  rfl

/-- Likelihood ratio `dP_p / dP_q (x) = exp((ln(p/q), dx) - (p - q, 1))` between Poisson process
laws with intensities `p` and `q` on `(0, T]` (`\eqref{radnic}`). -/
@[expose] noncomputable def poissonLikelihoodRatio (p q : ℝ → ℝ) (T : ℝ) (x : Measure ℝ) : ℝ :=
  Real.exp
    (pointProcessIntegral (fun t ↦ Real.log (p t / q t)) T x -
      intensityInner (fun t ↦ p t - q t) (fun _ ↦ 1) T)

/-- Unfolding lemma for `poissonLikelihoodRatio`. -/
theorem poissonLikelihoodRatio_def (p q : ℝ → ℝ) (T : ℝ) (x : Measure ℝ) :
    poissonLikelihoodRatio p q T x =
      Real.exp
        (pointProcessIntegral (fun t ↦ Real.log (p t / q t)) T x -
          intensityInner (fun t ↦ p t - q t) (fun _ ↦ 1) T) :=
  rfl

/-- The likelihood ratio `poissonLikelihoodRatio p q T x` is strictly positive everywhere. -/
theorem poissonLikelihoodRatio_pos (p q : ℝ → ℝ) (T : ℝ) (x : Measure ℝ) :
    0 < poissonLikelihoodRatio p q T x :=
  Real.exp_pos _

end Definitions

section IntensityAndMeasurability

/-- Integrability with respect to `poissonIntensity p T` in terms of Lebesgue integrability
against `p` on `(0, T]`. -/
theorem integrable_poissonIntensity_iff {p g : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ p t) :
    Integrable g (poissonIntensity p T) ↔
      IntegrableOn (fun t ↦ g t * p t) (Ioc 0 T) volume := by
  rw [poissonIntensity_def,
    integrable_withDensity_iff hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp [ENNReal.toReal_ofReal (hp_nonneg t ht)]

/-- Integrability of `(Ioc 0 T).indicator f` with respect to `poissonIntensity p T`. -/
theorem integrable_indicator_poissonIntensity_iff {p f : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ p t) :
    Integrable ((Ioc 0 T).indicator f) (poissonIntensity p T) ↔
      IntegrableOn (fun t ↦ f t * p t) (Ioc 0 T) volume := by
  rw [integrable_poissonIntensity_iff hp_meas hp_nonneg]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp [ht]

/-- Integral with respect to `poissonIntensity p T` equals `intensityInner g p T`. -/
theorem integral_poissonIntensity {p g : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ p t) :
    ∫ t, g t ∂(poissonIntensity p T) = intensityInner g p T := by
  rw [poissonIntensity_def, intensityInner_def,
    integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  simp [ENNReal.toReal_ofReal (hp_nonneg t ht), mul_comm]

/-- Integral of `(Ioc 0 T).indicator f` with respect to `poissonIntensity p T`. -/
theorem integral_indicator_poissonIntensity {p f : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ p t) :
    ∫ t, (Ioc 0 T).indicator f t ∂(poissonIntensity p T) = intensityInner f p T := by
  rw [integral_poissonIntensity hp_meas hp_nonneg, intensityInner_def, intensityInner_def]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  simp [ht]

private lemma measurable_integral_measure {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable fun x : Measure ℝ ↦ ∫ t, g t ∂x := by
  let S : Set (Measure ℝ) := {x | ∫⁻ t, ‖g t‖ₑ ∂x < ∞}
  have hS : MeasurableSet S :=
    measurableSet_lt (Measure.measurable_lintegral hg.eNorm) measurable_const
  have h1 : Measurable fun x : Measure ℝ ↦
      (∫⁻ t, ENNReal.ofReal (g t) ∂x).toReal - (∫⁻ t, ENNReal.ofReal (-g t) ∂x).toReal :=
    ((Measure.measurable_lintegral hg.ennreal_ofReal).ennreal_toReal).sub
      ((Measure.measurable_lintegral hg.neg.ennreal_ofReal).ennreal_toReal)
  have heq :
      (fun x : Measure ℝ ↦ ∫ t, g t ∂x) =
        S.indicator fun x : Measure ℝ ↦
          (∫⁻ t, ENNReal.ofReal (g t) ∂x).toReal - (∫⁻ t, ENNReal.ofReal (-g t) ∂x).toReal := by
    ext x
    by_cases hx : x ∈ S
    · have hint : Integrable g x := ⟨hg.aestronglyMeasurable, hx⟩
      simp [hx, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
    · have hnot : ¬ Integrable g x := fun hint ↦ hx hint.2
      simp [hx, integral_undef hnot]
  rw [heq]
  exact h1.indicator hS

private lemma measurable_pointProcessIntegral {f : ℝ → ℝ} (hf : Measurable f) (T : ℝ) :
    Measurable (pointProcessIntegral f T) := by
  have heq : pointProcessIntegral f T = fun x : Measure ℝ ↦ ∫ t, (Ioc 0 T).indicator f t ∂x := by
    ext x
    rw [pointProcessIntegral_def, integral_indicator measurableSet_Ioc]
  rw [heq]
  exact measurable_integral_measure (hf.indicator measurableSet_Ioc)

/-- Measurability of the Poisson process likelihood ratio `poissonLikelihoodRatio p q T`. -/
theorem measurable_poissonLikelihoodRatio {p q : ℝ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q) (T : ℝ) :
    Measurable (poissonLikelihoodRatio p q T) := by
  have hlog_meas : Measurable fun t ↦ Real.log (p t / q t) :=
    (hp_meas.div hq_meas).log
  exact ((measurable_pointProcessIntegral hlog_meas T).sub measurable_const).exp

end IntensityAndMeasurability

section Moments

/-- First moment formula (`\eqref{radnic3}`): for a Poisson process `P_p` with intensity `p`
on `(0, T]`, `E_{P_p}[(f, dx)] = (f, p)`. -/
theorem integral_pointProcessIntegral
    {p f : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hf_meas : Measurable f)
    (hp_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ p t)
    (hfp_int : IntegrableOn (fun t ↦ f t * p t) (Ioc 0 T) volume) :
    ∫ x, pointProcessIntegral f T x ∂(poissonProcessLaw p T) = intensityInner f p T := by
  have hprm := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (poissonIntensity p T)
  let g : ℝ → ℝ := (Ioc 0 T).indicator f
  have hg_meas : Measurable g := hf_meas.indicator measurableSet_Ioc
  have hg_int : Integrable g (poissonIntensity p T) :=
    (integrable_indicator_poissonIntensity_iff hp_meas hp_nonneg).mpr hfp_int
  have hpoint :
      (fun x : Measure ℝ ↦ pointProcessIntegral f T x) = fun x ↦ ∫ t, g t ∂x := by
    ext x
    rw [pointProcessIntegral_def, integral_indicator measurableSet_Ioc]
  rw [poissonProcessLaw_def, hpoint]
  exact (hprm.integral_integral_eq hg_meas hg_int).trans
    (integral_indicator_poissonIntensity hp_meas hp_nonneg)

/-- Second moment formula (`\eqref{radnic3}`): for a Poisson process `P_p` with intensity `p`
on `(0, T]`, `E_{P_p}[(f, dx)²] = (f, p)² + (f², p)`. -/
theorem integral_pointProcessIntegral_sq
    {p f : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hf_meas : Measurable f)
    (hp_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ p t)
    (hfp_int : IntegrableOn (fun t ↦ f t * p t) (Ioc 0 T) volume)
    (hf2p_int : IntegrableOn (fun t ↦ (f t) ^ 2 * p t) (Ioc 0 T) volume) :
    ∫ x, (pointProcessIntegral f T x) ^ 2 ∂(poissonProcessLaw p T) =
      (intensityInner f p T) ^ 2 + intensityInner (fun t ↦ (f t) ^ 2) p T := by
  let Λ := poissonIntensity p T
  let P := poissonProcessLaw p T
  have hprm : TauCeti.Probability.IsPoissonRandomMeasure P id Λ := by
    dsimp [P]
    exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  let g : ℝ → ℝ := (Ioc 0 T).indicator f
  have hg_meas : Measurable g := hf_meas.indicator measurableSet_Ioc
  have hg_int : Integrable g Λ :=
    (integrable_indicator_poissonIntensity_iff hp_meas hp_nonneg).mpr hfp_int
  have hg2_int : Integrable (fun t ↦ g t ^ 2) Λ := by
    have heq : (fun t ↦ g t ^ 2) = (Ioc 0 T).indicator (fun t ↦ (f t) ^ 2) := by
      ext t
      by_cases ht : t ∈ Ioc 0 T <;> simp [g, ht]
    rw [heq]
    exact (integrable_indicator_poissonIntensity_iff hp_meas hp_nonneg).mpr hf2p_int
  have hcov := hprm.integral_sub_mul_sub hg_meas hg_meas hg_int hg_int hg2_int hg2_int
  have hmean : ∫ t, g t ∂Λ = intensityInner f p T :=
    integral_indicator_poissonIntensity hp_meas hp_nonneg
  have hmean2 : ∫ t, g t * g t ∂Λ = intensityInner (fun t ↦ (f t) ^ 2) p T := by
    have heq : (fun t ↦ g t * g t) = (Ioc 0 T).indicator (fun t ↦ (f t) ^ 2) := by
      ext t
      by_cases ht : t ∈ Ioc 0 T <;> simp [g, ht, sq]
    rw [heq]
    exact integral_indicator_poissonIntensity hp_meas hp_nonneg
  have hpoint :
      (fun x : Measure ℝ ↦ pointProcessIntegral f T x) = fun x ↦ ∫ t, g t ∂x := by
    ext x
    rw [pointProcessIntegral_def, integral_indicator measurableSet_Ioc]
  have hY_int : Integrable (fun x : Measure ℝ ↦ pointProcessIntegral f T x) P := by
    rw [hpoint]
    exact hprm.integrable_integral hg_meas hg_int
  have hcent_int :
      Integrable (fun x : Measure ℝ ↦ (pointProcessIntegral f T x - intensityInner f p T) ^ 2)
        P := by
    have hsub := hprm.integrable_sub_mul_sub hg_meas hg_meas hg_int hg_int hg2_int hg2_int
    refine hsub.congr (ae_of_all _ fun x ↦ ?_)
    change (∫ t, g t ∂x - ∫ t, g t ∂Λ) * (∫ t, g t ∂x - ∫ t, g t ∂Λ) =
      (pointProcessIntegral f T x - intensityInner f p T) ^ 2
    rw [hmean]
    have hx : ∫ t, g t ∂x = pointProcessIntegral f T x := by
      rw [pointProcessIntegral_def, integral_indicator measurableSet_Ioc]
    rw [hx]
    ring
  have hY_mean :
      ∫ x, pointProcessIntegral f T x ∂P = intensityInner f p T :=
    integral_pointProcessIntegral hp_meas hf_meas hp_nonneg hfp_int
  have hcent_eq :
      ∫ x, (pointProcessIntegral f T x - intensityInner f p T) ^ 2 ∂P =
        intensityInner (fun t ↦ (f t) ^ 2) p T := by
    have hsub :
        (fun x : Measure ℝ ↦ (pointProcessIntegral f T x - intensityInner f p T) ^ 2) =
          fun x ↦ (∫ t, g t ∂x - ∫ t, g t ∂Λ) * (∫ t, g t ∂x - ∫ t, g t ∂Λ) := by
      ext x
      have hx : pointProcessIntegral f T x = ∫ t, g t ∂x := by
        rw [pointProcessIntegral_def, integral_indicator measurableSet_Ioc]
      rw [hx, hmean]
      ring
    rw [hsub]
    exact hcov.trans hmean2
  have hexp :
      (fun x : Measure ℝ ↦ (pointProcessIntegral f T x) ^ 2) =
        fun x ↦
          (pointProcessIntegral f T x - intensityInner f p T) ^ 2 +
            (2 * intensityInner f p T * pointProcessIntegral f T x -
              (intensityInner f p T) ^ 2) := by
    ext x
    ring
  change ∫ x, (pointProcessIntegral f T x) ^ 2 ∂P = _
  rw [hexp,
    integral_add
      (f := fun x ↦ (pointProcessIntegral f T x - intensityInner f p T) ^ 2)
      (g := fun x ↦ 2 * intensityInner f p T * pointProcessIntegral f T x -
        (intensityInner f p T) ^ 2)
      hcent_int ((hY_int.const_mul _).sub (integrable_const _)),
    integral_sub
      (f := fun x ↦ 2 * intensityInner f p T * pointProcessIntegral f T x)
      (g := fun _ ↦ (intensityInner f p T) ^ 2)
      (hY_int.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, hcent_eq, hY_mean]
  ring

end Moments

end Papers.arxiv_2302_12684
