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

public import Papers.arxiv_2302_12684.PoissonSetup
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-!
# Example 1 Radon--Nikodym Derivative and Exponential Expectation Formula

Derivation of the Radon--Nikodym density formula `\eqref{radnic}` and the exponential
expectation identity `\eqref{radnic2}` for inhomogeneous Poisson processes on `(0, T]` in Section 3,
Example 1 of Burnashev (2022), building on `Papers.arxiv_2302_12684.PoissonSetup`.

## Main declarations

* `Papers.arxiv_2302_12684.poissonProcessLaw_eq_withDensity`: Radon--Nikodym identity
  `P_p = P_q.withDensity (ENNReal.ofReal ∘ poissonLikelihoodRatio p q T)` (`\eqref{radnic}`).
* `Papers.arxiv_2302_12684.integral_exp_pointProcessIntegral_log`: Exponential expectation
  formula `E_{P_p}[exp((ln f, dx))] = exp((f - 1, p))` (`\eqref{radnic2}`).
* `Papers.arxiv_2302_12684.log_integral_exp_pointProcessIntegral_log`: Logarithmic form
  `ln E_{P_p}[exp((ln f, dx))] = (f - 1, p)` (`\eqref{radnic2}`).

## Source correspondence

* Section 3, Example 1: Radon--Nikodym derivative between
  Poisson point process laws via Laplace functionals and the resulting exponential moment identity
  (`arXiv:2302.12684v1`).

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_12684

section RadonNikodym

private lemma poissonProcessLaw_eq_withDensity_of_le
    {p q : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ t ∈ Ioc 0 T, 0 < p t)
    (hq_int : IntegrableOn q (Ioc 0 T) volume)
    (hpq_le : ∀ t ∈ Ioc 0 T, p t ≤ q t)
    (hlog_q : IntegrableOn (fun t ↦ Real.log (p t / q t) * q t) (Ioc 0 T) volume) :
    poissonProcessLaw p T =
      (poissonProcessLaw q T).withDensity
        (fun x ↦ ENNReal.ofReal (poissonLikelihoodRatio p q T x)) := by
  have hq_pos : ∀ t ∈ Ioc 0 T, 0 < q t := fun t ht ↦ lt_of_lt_of_le (hp_pos t ht) (hpq_le t ht)
  have hp_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ p t := fun t ht ↦ le_of_lt (hp_pos t ht)
  have hq_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ q t := fun t ht ↦ le_of_lt (hq_pos t ht)
  have hp_int : IntegrableOn p (Ioc 0 T) volume := by
    refine Integrable.mono' hq_int hp_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (hp_nonneg t ht)]
    exact hpq_le t ht
  let Λp := poissonIntensity p T
  let Λq := poissonIntensity q T
  let P := poissonProcessLaw p T
  let Q := poissonProcessLaw q T
  let w : Measure ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (poissonLikelihoodRatio p q T x)
  let P' := Q.withDensity w
  have hw_meas : Measurable w :=
    (measurable_poissonLikelihoodRatio hp_meas hq_meas T).ennreal_ofReal
  have hprm_p' : TauCeti.Probability.IsPoissonRandomMeasure P' id Λp := by
    refine TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id ?_
    intro g hg
    rw [Measure.laplaceFunctional_def,
      lintegral_withDensity_eq_lintegral_mul _ hw_meas
        (Measure.measurable_expNeg_lintegral measurable_id hg)]
    simp only [Pi.mul_apply, id_eq]
    let u : ℝ → ℝ := (Ioc 0 T).indicator (fun t ↦ -Real.log (p t / q t))
    let h : ℝ → ℝ≥0∞ := (Ioc 0 T).indicator (fun t ↦ ENNReal.ofReal (-Real.log (p t / q t)))
    have hu_meas : Measurable u :=
      (((hp_meas.div hq_meas).log).neg).indicator measurableSet_Ioc
    have hh_meas : Measurable h :=
      ((((hp_meas.div hq_meas).log).neg).ennreal_ofReal).indicator measurableSet_Ioc
    have hu_nonneg : ∀ t, 0 ≤ u t := by
      intro t
      by_cases ht : t ∈ Ioc 0 T
      · simp only [u, ht, indicator_of_mem, Left.nonneg_neg_iff]
        exact Real.log_nonpos (le_of_lt (div_pos (hp_pos t ht) (hq_pos t ht)))
          ((div_le_one (hq_pos t ht)).mpr (hpq_le t ht))
      · simp [u, ht]
    have hu_int_Λq : Integrable u Λq := by
      rw [integrable_indicator_poissonIntensity_iff hq_meas hq_nonneg]
      have heq : (fun t ↦ (-Real.log (p t / q t)) * q t) =
          fun t ↦ -(Real.log (p t / q t) * q t) := by
        ext t
        ring
      rw [heq]
      exact hlog_q.neg
    have hq_prm := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λq
    have hae_u : ∀ᵐ x ∂Q, Integrable u x := by
      dsimp [Q]
      exact hq_prm.ae_integrable hu_meas hu_int_Λq
    let c : ℝ := intensityInner (fun t ↦ p t - q t) (fun _ ↦ 1) T
    have hc_nonpos : c ≤ 0 := by
      dsimp [c]
      rw [intensityInner_def]
      refine setIntegral_nonpos measurableSet_Ioc fun t ht ↦ ?_
      have : p t - q t ≤ 0 := sub_nonpos.mpr (hpq_le t ht)
      linarith
    have hae_integrand :
        (fun x ↦ w x * (ENNReal.expNeg (∫⁻ t, g t ∂x) : ℝ≥0∞)) =ᵐ[Q]
          fun x ↦
            ENNReal.ofReal (Real.exp (-c)) *
              (ENNReal.expNeg (∫⁻ t, (g t + h t) ∂x) : ℝ≥0∞) := by
      filter_upwards [hae_u] with x hux
      have hlint_h : ∫⁻ t, h t ∂x = ENNReal.ofReal (∫ t, u t ∂x) := by
        have hh_eq : h = fun t ↦ ENNReal.ofReal (u t) := by
          ext t
          by_cases ht : t ∈ Ioc 0 T <;> simp [h, u, ht]
        rw [hh_eq, ← ofReal_integral_eq_lintegral_ofReal hux (ae_of_all _ hu_nonneg)]
      have hint_u : ∫ t, u t ∂x = -pointProcessIntegral (fun t ↦ Real.log (p t / q t)) T x := by
        have hu_eq : u = fun t ↦ -((Ioc 0 T).indicator (fun t ↦ Real.log (p t / q t)) t) := by
          ext t
          by_cases ht : t ∈ Ioc 0 T <;> simp [u, ht]
        rw [hu_eq, integral_neg, pointProcessIntegral_def, integral_indicator measurableSet_Ioc]
      have hu_int_nonneg : 0 ≤ ∫ t, u t ∂x := integral_nonneg hu_nonneg
      have hwx :
          w x = ENNReal.ofReal (Real.exp (-c)) * (ENNReal.expNeg (∫⁻ t, h t ∂x) : ℝ≥0∞) := by
        dsimp [w]
        rw [poissonLikelihoodRatio_def, hlint_h]
        have harg :
            pointProcessIntegral (fun t ↦ Real.log (p t / q t)) T x - c =
              -c + (-(∫ t, u t ∂x)) := by
          linarith
        rw [harg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
        congr 1
        rw [ENNReal.ofReal_eq_coe_nnreal hu_int_nonneg, ENNReal.expNeg_coe]
        simp [ENNReal.ofReal]
      rw [hwx, mul_assoc]
      congr 1
      rw [lintegral_add_left hg, ENNReal.expNeg_add, ENNReal.coe_mul, mul_comm]
    have hlap := Measure.laplaceFunctional_poissonLaw Λq (hg.add hh_meas)
    rw [Measure.laplaceFunctional_def] at hlap
    simp only [id_eq, Pi.add_apply] at hlap
    rw [lintegral_congr_ae hae_integrand,
      lintegral_const_mul (ENNReal.ofReal (Real.exp (-c)))
        (f := fun a : Measure ℝ ↦ (ENNReal.expNeg (∫⁻ t, g t + h t ∂a) : ℝ≥0∞))
        (Measure.measurable_expNeg_lintegral measurable_id (hg.add hh_meas))]
    change ENNReal.ofReal (Real.exp (-c)) *
        ∫⁻ ω : Measure ℝ, (ENNReal.expNeg (∫⁻ x, g x + h x ∂ω) : ℝ≥0∞) ∂Λq.poissonLaw = _
    rw [hlap]
    have hexp_eq :
        ENNReal.ofReal (-c) + ∫⁻ t, 1 - (ENNReal.expNeg (g t) : ℝ≥0∞) ∂Λp =
          ∫⁻ t, 1 - (ENNReal.expNeg (g t + h t) : ℝ≥0∞) ∂Λq := by
      have hl1 :
          ∫⁻ t, 1 - (ENNReal.expNeg (g t) : ℝ≥0∞) ∂Λp =
            ∫⁻ t in Ioc 0 T,
              ENNReal.ofReal (p t) * (1 - (ENNReal.expNeg (g t) : ℝ≥0∞)) ∂volume := by
        dsimp [Λp]
        rw [poissonIntensity_def,
          lintegral_withDensity_eq_lintegral_mul
            (g := fun t ↦ 1 - (ENNReal.expNeg (g t) : ℝ≥0∞)) _ hp_meas.ennreal_ofReal
            (measurable_const.sub (measurable_coe_nnreal_ennreal.comp
              (ENNReal.measurable_expNeg.comp hg)))]
        simp only [Pi.mul_apply]
      have hl2 :
          ∫⁻ t, 1 - (ENNReal.expNeg (g t + h t) : ℝ≥0∞) ∂Λq =
            ∫⁻ t in Ioc 0 T,
              ENNReal.ofReal (q t) * (1 - (ENNReal.expNeg (g t + h t) : ℝ≥0∞)) ∂volume := by
        dsimp [Λq]
        rw [poissonIntensity_def,
          lintegral_withDensity_eq_lintegral_mul
            (g := fun t ↦ 1 - (ENNReal.expNeg (g t + h t) : ℝ≥0∞)) _ hq_meas.ennreal_ofReal
            (measurable_const.sub (measurable_coe_nnreal_ennreal.comp
              (ENNReal.measurable_expNeg.comp (hg.add hh_meas))))]
        simp only [Pi.mul_apply]
      rw [hl1, hl2]
      have hpt :
          ∀ t ∈ Ioc 0 T,
            ENNReal.ofReal (p t) +
                ENNReal.ofReal (q t) * (1 - (ENNReal.expNeg (g t + h t) : ℝ≥0∞)) =
              ENNReal.ofReal (q t) +
                ENNReal.ofReal (p t) * (1 - (ENNReal.expNeg (g t) : ℝ≥0∞)) := by
        intro t ht
        have hht : h t = ENNReal.ofReal (-Real.log (p t / q t)) := by simp [h, ht]
        have hneg_log : 0 ≤ -Real.log (p t / q t) :=
          neg_nonneg.mpr (Real.log_nonpos (le_of_lt (div_pos (hp_pos t ht) (hq_pos t ht)))
            ((div_le_one (hq_pos t ht)).mpr (hpq_le t ht)))
        have hexp_ht : (ENNReal.expNeg (h t) : ℝ≥0∞) = ENNReal.ofReal (p t / q t) := by
          rw [hht, ENNReal.ofReal_eq_coe_nnreal hneg_log, ENNReal.expNeg_coe]
          simp [ENNReal.ofReal, Real.exp_log (div_pos (hp_pos t ht) (hq_pos t ht))]
        have hexp_gh :
            (ENNReal.expNeg (g t + h t) : ℝ≥0∞) =
              (ENNReal.expNeg (g t) : ℝ≥0∞) * ENNReal.ofReal (p t / q t) := by
          rw [ENNReal.expNeg_add, ENNReal.coe_mul, hexp_ht]
        have hmul_qp :
            ENNReal.ofReal (p t / q t) * ENNReal.ofReal (q t) = ENNReal.ofReal (p t) := by
          rw [← ENNReal.ofReal_mul (div_nonneg (hp_nonneg t ht) (hq_nonneg t ht)),
            div_mul_cancel₀ _ (ne_of_gt (hq_pos t ht))]
        set r : ℝ := (ENNReal.expNeg (g t) : ℝ)
        have hr_nonneg : 0 ≤ r := NNReal.coe_nonneg _
        have hcoe_r : (ENNReal.expNeg (g t) : ℝ≥0∞) = ENNReal.ofReal r :=
          ENNReal.ofReal_coe_nnreal.symm
        rw [ENNReal.mul_sub (fun _ _ ↦ ENNReal.ofReal_ne_top), mul_one, hexp_gh,
          mul_comm (ENNReal.ofReal (q t))
            ((ENNReal.expNeg (g t) : ℝ≥0∞) * ENNReal.ofReal (p t / q t)),
          mul_assoc, hmul_qp, ENNReal.mul_sub (fun _ _ ↦ ENNReal.ofReal_ne_top), mul_one,
          hcoe_r, mul_comm (ENNReal.ofReal r) (ENNReal.ofReal (p t)),
          ← ENNReal.ofReal_mul (hp_nonneg t ht),
          ← ENNReal.ofReal_sub _ (mul_nonneg (hp_nonneg t ht) hr_nonneg),
          ← ENNReal.ofReal_sub _ (mul_nonneg (hp_nonneg t ht) hr_nonneg),
          ← ENNReal.ofReal_add (hp_nonneg t ht)
            (sub_nonneg.mpr ((mul_le_of_le_one_right (hp_nonneg t ht)
              (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))).trans (hpq_le t ht))),
          ← ENNReal.ofReal_add (hq_nonneg t ht)
            (sub_nonneg.mpr (mul_le_of_le_one_right (hp_nonneg t ht)
              (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))))]
        congr 1
        ring
      have hmeas_p : Measurable fun t ↦ ENNReal.ofReal (p t) := hp_meas.ennreal_ofReal
      have hmeas_q : Measurable fun t ↦ ENNReal.ofReal (q t) := hq_meas.ennreal_ofReal
      have hint_eq :
          (∫⁻ t in Ioc 0 T, ENNReal.ofReal (p t) ∂volume) +
              (∫⁻ t in Ioc 0 T,
                ENNReal.ofReal (q t) * (1 - (ENNReal.expNeg (g t + h t) : ℝ≥0∞)) ∂volume) =
            (∫⁻ t in Ioc 0 T, ENNReal.ofReal (q t) ∂volume) +
              (∫⁻ t in Ioc 0 T,
                ENNReal.ofReal (p t) * (1 - (ENNReal.expNeg (g t) : ℝ≥0∞)) ∂volume) := by
        rw [← lintegral_add_left hmeas_p, ← lintegral_add_left hmeas_q]
        exact setLIntegral_congr_fun measurableSet_Ioc hpt
      have hp_mass :
          ∫⁻ t in Ioc 0 T, ENNReal.ofReal (p t) ∂volume =
            ENNReal.ofReal (∫ t in Ioc 0 T, p t) :=
        (ofReal_integral_eq_lintegral_ofReal hp_int
          (ae_restrict_of_forall_mem measurableSet_Ioc hp_nonneg)).symm
      have hq_mass :
          ∫⁻ t in Ioc 0 T, ENNReal.ofReal (q t) ∂volume =
            ENNReal.ofReal (∫ t in Ioc 0 T, q t) :=
        (ofReal_integral_eq_lintegral_ofReal hq_int
          (ae_restrict_of_forall_mem measurableSet_Ioc hq_nonneg)).symm
      have hq_split :
          ENNReal.ofReal (∫ t in Ioc 0 T, q t) =
            ENNReal.ofReal (∫ t in Ioc 0 T, p t) + ENNReal.ofReal (-c) := by
        have hsum : ∫ t in Ioc 0 T, q t = (∫ t in Ioc 0 T, p t) + (-c) := by
          dsimp [c]
          rw [intensityInner_def]
          have heq : (fun t ↦ (p t - q t) * 1) = fun t ↦ p t - q t := by
            ext t
            ring
          rw [heq, integral_sub hp_int hq_int]
          ring
        rw [hsum, ENNReal.ofReal_add (setIntegral_nonneg measurableSet_Ioc hp_nonneg)
          (neg_nonneg.mpr hc_nonpos)]
      rw [hp_mass, hq_mass, hq_split, add_assoc] at hint_eq
      exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hint_eq).symm
    rw [← hexp_eq, ENNReal.expNeg_add, ENNReal.coe_mul, ← mul_assoc]
    have hcancel :
        ENNReal.ofReal (Real.exp (-c)) * (ENNReal.expNeg (ENNReal.ofReal (-c)) : ℝ≥0∞) = 1 := by
      rw [ENNReal.ofReal_eq_coe_nnreal (neg_nonneg.mpr hc_nonpos), ENNReal.expNeg_coe]
      simp only [ENNReal.ofReal]
      rw [← ENNReal.coe_mul, ← Real.toNNReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      simp
    rw [hcancel, one_mul]
  have hmap := hprm_p'.map_eq_poissonLaw
  rw [Measure.map_id] at hmap
  rw [poissonProcessLaw_def]
  exact hmap.symm

/-- Radon--Nikodym derivative formula (`\eqref{radnic}`): for positive measurable intensities
`p` and `q` on `(0, T]` with finite total mass and finite cross-entropies,
`P_p = P_q.withDensity (ENNReal.ofReal ∘ poissonLikelihoodRatio p q T)`. -/
theorem poissonProcessLaw_eq_withDensity
    {p q : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ t ∈ Ioc 0 T, 0 < p t) (hq_pos : ∀ t ∈ Ioc 0 T, 0 < q t)
    (hp_int : IntegrableOn p (Ioc 0 T) volume) (hq_int : IntegrableOn q (Ioc 0 T) volume)
    (hlog_p : IntegrableOn (fun t ↦ Real.log (p t / q t) * p t) (Ioc 0 T) volume)
    (hlog_q : IntegrableOn (fun t ↦ Real.log (p t / q t) * q t) (Ioc 0 T) volume) :
    poissonProcessLaw p T =
      (poissonProcessLaw q T).withDensity
        (fun x ↦ ENNReal.ofReal (poissonLikelihoodRatio p q T x)) := by
  let m : ℝ → ℝ := fun t ↦ max (p t) (q t)
  have hm_meas : Measurable m := hp_meas.max hq_meas
  have hm_pos : ∀ t ∈ Ioc 0 T, 0 < m t := fun t ht ↦ lt_of_lt_of_le (hp_pos t ht) (le_max_left _ _)
  have hm_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ m t := fun t ht ↦ le_of_lt (hm_pos t ht)
  have hm_int : IntegrableOn m (Ioc 0 T) volume := by
    refine Integrable.mono' (hp_int.add hq_int) hm_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (hm_nonneg t ht)]
    exact max_le (le_add_of_nonneg_right (le_of_lt (hq_pos t ht)))
      (le_add_of_nonneg_left (le_of_lt (hp_pos t ht)))
  have hlog_pm : IntegrableOn (fun t ↦ Real.log (p t / m t) * m t) (Ioc 0 T) volume := by
    refine Integrable.mono' hlog_q.norm
      (((hp_meas.div hm_meas).log).mul hm_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    by_cases hpq : p t ≤ q t
    · have hmt : m t = q t := max_eq_right hpq
      simp [hmt]
    · have hmt : m t = p t := max_eq_left (le_of_not_ge hpq)
      simp only [hmt, div_self (ne_of_gt (hp_pos t ht)), log_one, zero_mul, norm_zero]
      exact norm_nonneg _
  have hlog_qm : IntegrableOn (fun t ↦ Real.log (q t / m t) * m t) (Ioc 0 T) volume := by
    refine Integrable.mono' hlog_p.norm
      (((hq_meas.div hm_meas).log).mul hm_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    by_cases hqp : q t ≤ p t
    · have hmt : m t = p t := max_eq_left hqp
      have hdiv : Real.log (q t / p t) = -Real.log (p t / q t) := by
        rw [Real.log_div (ne_of_gt (hq_pos t ht)) (ne_of_gt (hp_pos t ht)),
          Real.log_div (ne_of_gt (hp_pos t ht)) (ne_of_gt (hq_pos t ht))]
        ring
      simp [hmt, hdiv]
    · have hmt : m t = q t := max_eq_right (le_of_not_ge hqp)
      simp only [hmt, div_self (ne_of_gt (hq_pos t ht)), log_one, zero_mul, norm_zero]
      exact norm_nonneg _
  have hPm := poissonProcessLaw_eq_withDensity_of_le hp_meas hm_meas hp_pos hm_int
    (fun _ _ ↦ le_max_left _ _) hlog_pm
  have hQm := poissonProcessLaw_eq_withDensity_of_le hq_meas hm_meas hq_pos hm_int
    (fun _ _ ↦ le_max_right _ _) hlog_qm
  let Λm := poissonIntensity m T
  let Pm := poissonProcessLaw m T
  let wpm : Measure ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (poissonLikelihoodRatio p m T x)
  let wqm : Measure ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (poissonLikelihoodRatio q m T x)
  let wpq : Measure ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (poissonLikelihoodRatio p q T x)
  have hwqm_meas : Measurable wqm :=
    (measurable_poissonLikelihoodRatio hq_meas hm_meas T).ennreal_ofReal
  have hwpq_meas : Measurable wpq :=
    (measurable_poissonLikelihoodRatio hp_meas hq_meas T).ennreal_ofReal
  rw [hPm, hQm]
  refine (withDensity_congr_ae ?_).trans (withDensity_mul Pm hwqm_meas hwpq_meas)
  let upm : ℝ → ℝ := (Ioc 0 T).indicator (fun t ↦ Real.log (p t / m t))
  let uqm : ℝ → ℝ := (Ioc 0 T).indicator (fun t ↦ Real.log (q t / m t))
  have hupm_meas : Measurable upm := ((hp_meas.div hm_meas).log).indicator measurableSet_Ioc
  have huqm_meas : Measurable uqm := ((hq_meas.div hm_meas).log).indicator measurableSet_Ioc
  have hupm_int : Integrable upm Λm :=
    (integrable_indicator_poissonIntensity_iff hm_meas hm_nonneg).mpr hlog_pm
  have huqm_int : Integrable uqm Λm :=
    (integrable_indicator_poissonIntensity_iff hm_meas hm_nonneg).mpr hlog_qm
  have hm_prm :
      TauCeti.Probability.IsPoissonRandomMeasure Pm id Λm := by
    dsimp [Pm]
    exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λm
  filter_upwards [hm_prm.ae_integrable hupm_meas hupm_int,
    hm_prm.ae_integrable huqm_meas huqm_int] with x hx_pm hx_qm
  change Integrable upm x at hx_pm
  change Integrable uqm x at hx_qm
  simp only [Pi.mul_apply]
  have hdiff_int :
      pointProcessIntegral (fun t ↦ Real.log (p t / m t)) T x -
        pointProcessIntegral (fun t ↦ Real.log (q t / m t)) T x =
          pointProcessIntegral (fun t ↦ Real.log (p t / q t)) T x := by
    rw [pointProcessIntegral_def, pointProcessIntegral_def, pointProcessIntegral_def,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc, ← integral_sub hx_pm hx_qm]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ Ioc 0 T
    · simp only [upm, uqm, ht, indicator_of_mem]
      rw [← Real.log_div (ne_of_gt (div_pos (hp_pos t ht) (hm_pos t ht)))
        (ne_of_gt (div_pos (hq_pos t ht) (hm_pos t ht))),
        div_div_div_cancel_right₀ (ne_of_gt (hm_pos t ht))]
    · simp [upm, uqm, ht]
  have hdiff_const :
      intensityInner (fun t ↦ p t - m t) (fun _ ↦ 1) T -
        intensityInner (fun t ↦ q t - m t) (fun _ ↦ 1) T =
          intensityInner (fun t ↦ p t - q t) (fun _ ↦ 1) T := by
    have h1 : Integrable (fun t ↦ (p t - m t) * 1) (volume.restrict (Ioc 0 T)) := by
      have h1' : Integrable (fun t ↦ p t - m t) (volume.restrict (Ioc 0 T)) :=
        hp_int.sub hm_int
      simpa only [mul_one] using h1'
    have h2 : Integrable (fun t ↦ (q t - m t) * 1) (volume.restrict (Ioc 0 T)) := by
      have h2' : Integrable (fun t ↦ q t - m t) (volume.restrict (Ioc 0 T)) :=
        hq_int.sub hm_int
      simpa only [mul_one] using h2'
    rw [intensityInner_def, intensityInner_def, intensityInner_def, ← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    ring
  rw [← ENNReal.ofReal_mul (le_of_lt (poissonLikelihoodRatio_pos q m T x))]
  congr 1
  rw [poissonLikelihoodRatio_def, poissonLikelihoodRatio_def, poissonLikelihoodRatio_def,
    ← Real.exp_add]
  congr 1
  linarith

/-- Exponential expectation formula (`\eqref{radnic2}`): for positive measurable `f` on `(0, T]`
such that `f * p`, `ln(f) * f * p`, and `ln(f) * p` are integrable on `(0, T]`,
`E_{P_p}[exp((ln f, dx))] = exp((f - 1, p))`. -/
theorem integral_exp_pointProcessIntegral_log
    {p f : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hf_meas : Measurable f)
    (hp_pos : ∀ t ∈ Ioc 0 T, 0 < p t) (hf_pos : ∀ t ∈ Ioc 0 T, 0 < f t)
    (hp_int : IntegrableOn p (Ioc 0 T) volume)
    (hfp_int : IntegrableOn (fun t ↦ f t * p t) (Ioc 0 T) volume)
    (hlog_fp : IntegrableOn (fun t ↦ Real.log (f t) * (f t * p t)) (Ioc 0 T) volume)
    (hlog_p : IntegrableOn (fun t ↦ Real.log (f t) * p t) (Ioc 0 T) volume) :
    ∫ x, Real.exp (pointProcessIntegral (fun t ↦ Real.log (f t)) T x) ∂(poissonProcessLaw p T) =
      Real.exp (intensityInner (fun t ↦ f t - 1) p T) := by
  let p' : ℝ → ℝ := fun t ↦ f t * p t
  have hp'_meas : Measurable p' := hf_meas.mul hp_meas
  have hp'_pos : ∀ t ∈ Ioc 0 T, 0 < p' t := fun t ht ↦ mul_pos (hf_pos t ht) (hp_pos t ht)
  have hlog_p'_eq :
      IntegrableOn (fun t ↦ Real.log (p' t / p t) * p' t) (Ioc 0 T) volume := by
    refine hlog_fp.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    simp [p', mul_div_cancel_right₀ _ (ne_of_gt (hp_pos t ht))]
  have hlog_p_eq :
      IntegrableOn (fun t ↦ Real.log (p' t / p t) * p t) (Ioc 0 T) volume := by
    refine hlog_p.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    simp [p', mul_div_cancel_right₀ _ (ne_of_gt (hp_pos t ht))]
  have hwd := poissonProcessLaw_eq_withDensity hp'_meas hp_meas hp'_pos hp_pos
    hfp_int hp_int hlog_p'_eq hlog_p_eq
  let w : Measure ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (poissonLikelihoodRatio p' p T x)
  have hmass : (poissonProcessLaw p' T) univ = 1 := measure_univ
  rw [hwd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
  have h_one : ∫ x, poissonLikelihoodRatio p' p T x ∂(poissonProcessLaw p T) = 1 := by
    have hnonneg : ∀ x, 0 ≤ poissonLikelihoodRatio p' p T x :=
      fun x ↦ le_of_lt (poissonLikelihoodRatio_pos p' p T x)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg)
      (measurable_poissonLikelihoodRatio hp'_meas hp_meas T).aestronglyMeasurable]
    change (∫⁻ x, w x ∂(poissonProcessLaw p T)).toReal = 1
    rw [hmass, ENNReal.toReal_one]
  let c : ℝ := intensityInner (fun t ↦ f t - 1) p T
  have hratio_eq :
      (fun x : Measure ℝ ↦ poissonLikelihoodRatio p' p T x) =
        fun x ↦ Real.exp (pointProcessIntegral (fun t ↦ Real.log (f t)) T x) * Real.exp (-c) := by
    ext x
    rw [poissonLikelihoodRatio_def, ← Real.exp_add]
    congr 1
    have hpt1 :
        pointProcessIntegral (fun t ↦ Real.log (p' t / p t)) T x =
          pointProcessIntegral (fun t ↦ Real.log (f t)) T x := by
      rw [pointProcessIntegral_def, pointProcessIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      simp [p', mul_div_cancel_right₀ _ (ne_of_gt (hp_pos t ht))]
    have hpt2 : intensityInner (fun t ↦ p' t - p t) (fun _ ↦ 1) T = c := by
      dsimp [c]
      rw [intensityInner_def, intensityInner_def]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      dsimp [p']
      ring
    rw [hpt1, hpt2]
    ring
  rw [hratio_eq, integral_mul_const] at h_one
  have hmul := congrArg (fun z : ℝ ↦ z * Real.exp c) h_one
  rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Logarithmic exponential expectation formula (`\eqref{radnic2}`):
`ln E_{P_p}[exp((ln f, dx))] = (f - 1, p)`. -/
theorem log_integral_exp_pointProcessIntegral_log
    {p f : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hf_meas : Measurable f)
    (hp_pos : ∀ t ∈ Ioc 0 T, 0 < p t) (hf_pos : ∀ t ∈ Ioc 0 T, 0 < f t)
    (hp_int : IntegrableOn p (Ioc 0 T) volume)
    (hfp_int : IntegrableOn (fun t ↦ f t * p t) (Ioc 0 T) volume)
    (hlog_fp : IntegrableOn (fun t ↦ Real.log (f t) * (f t * p t)) (Ioc 0 T) volume)
    (hlog_p : IntegrableOn (fun t ↦ Real.log (f t) * p t) (Ioc 0 T) volume) :
    Real.log
      (∫ x, Real.exp (pointProcessIntegral (fun t ↦ Real.log (f t)) T x)
        ∂(poissonProcessLaw p T)) =
      intensityInner (fun t ↦ f t - 1) p T := by
  rw [integral_exp_pointProcessIntegral_log hp_meas hf_meas hp_pos hf_pos hp_int hfp_int
    hlog_fp hlog_p, Real.log_exp]

end RadonNikodym

end Papers.arxiv_2302_12684
