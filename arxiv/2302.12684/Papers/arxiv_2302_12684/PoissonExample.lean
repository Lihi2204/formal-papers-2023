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

public import Papers.arxiv_2302_12684.PoissonRadonNikodym
import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance

/-!
# Example 1: Non-Asymptotic Hypothesis Testing Bounds for Poisson Processes

Formalization of Section 3, Example 1 (Poisson processes on `[0, T]`, equations `\eqref{mod1a}`–
`\eqref{remex1}`) of Burnashev (2022), deriving `EquivMeasures`, Kullback--Leibler divergence,
`r₁(P_p, P_q)`, non-asymptotic Stein bounds, and a concrete non-vacuity witness from
`Papers.arxiv_2302_12684.PoissonRadonNikodym`.

## Main declarations

* `Papers.arxiv_2302_12684.equivMeasures_poissonProcessLaw`: Assumption **I** (`EquivMeasures`)
  for Poisson process laws `P_p` and `P_q`.
* `Papers.arxiv_2302_12684.llr_poissonProcessLaw_ae`: Log-likelihood ratio `\eqref{radnic}`.
* `Papers.arxiv_2302_12684.klDivergence_poissonProcessLaw`: Explicit Kullback--Leibler divergence
  `D(P_p ‖ P_q) = (ln(p/q), p) - (p - q, 1)` (`\eqref{Stein1a00}`).
* `Papers.arxiv_2302_12684.llrStdDev_poissonProcessLaw`: Standard deviation
  `r₁(P_p, P_q) = (ln²(p/q), p)^{1/2}` (`\eqref{remex1}`).
* `Papers.arxiv_2302_12684.poissonProcessLaw_nonasymptotic_chebyshev_bounds`: Two-sided
  non-asymptotic bounds on `ln β(α)` for Poisson processes.
* `Papers.arxiv_2302_12684.poissonProcessLaw_nonasymptotic_example_nonvacuous`: Intended-domain
  joint satisfiability witness for constant intensities `p = 2`, `q = 1` on `(0, 1]`.

## Source correspondence

* Section 3, Example 1 (–): KL divergence, log-likelihood standard
  deviation, and non-asymptotic error bounds (`arXiv:2302.12684v1`).

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_12684

section DivergenceAndBounds

/-- Mutual absolute continuity and Radon--Nikodym regularity (`EquivMeasures`, Assumption **I**)
for Poisson process laws `P_p` and `P_q` on `(0, T]`. -/
theorem equivMeasures_poissonProcessLaw
    {p q : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ t ∈ Ioc 0 T, 0 < p t) (hq_pos : ∀ t ∈ Ioc 0 T, 0 < q t)
    (hp_int : IntegrableOn p (Ioc 0 T) volume) (hq_int : IntegrableOn q (Ioc 0 T) volume)
    (hlog_p : IntegrableOn (fun t ↦ Real.log (p t / q t) * p t) (Ioc 0 T) volume)
    (hlog_q : IntegrableOn (fun t ↦ Real.log (p t / q t) * q t) (Ioc 0 T) volume) :
    EquivMeasures (poissonProcessLaw p T) (poissonProcessLaw q T) := by
  let P := poissonProcessLaw p T
  let Q := poissonProcessLaw q T
  have hwd_pq := poissonProcessLaw_eq_withDensity hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  have hlog_qp_p : IntegrableOn (fun t ↦ Real.log (q t / p t) * p t) (Ioc 0 T) volume := by
    refine hlog_p.neg.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp
    rw [Real.log_div (ne_of_gt (hq_pos t ht)) (ne_of_gt (hp_pos t ht)),
      Real.log_div (ne_of_gt (hp_pos t ht)) (ne_of_gt (hq_pos t ht))]
    ring
  have hlog_qp_q : IntegrableOn (fun t ↦ Real.log (q t / p t) * q t) (Ioc 0 T) volume := by
    refine hlog_q.neg.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp
    rw [Real.log_div (ne_of_gt (hq_pos t ht)) (ne_of_gt (hp_pos t ht)),
      Real.log_div (ne_of_gt (hp_pos t ht)) (ne_of_gt (hq_pos t ht))]
    ring
  have hwd_qp := poissonProcessLaw_eq_withDensity hq_meas hp_meas hq_pos hp_pos
    hq_int hp_int hlog_qp_q hlog_qp_p
  have hac_pq : P ≪ Q := by
    dsimp [P, Q]
    rw [hwd_pq]
    exact withDensity_absolutelyContinuous _ _
  have hac_qp : Q ≪ P := by
    dsimp [P, Q]
    rw [hwd_qp]
    exact withDensity_absolutelyContinuous _ _
  let w : Measure ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (poissonLikelihoodRatio p q T x)
  have hw_meas : Measurable w :=
    (measurable_poissonLikelihoodRatio hp_meas hq_meas T).ennreal_ofReal
  have hrn : P.rnDeriv Q =ᵐ[Q] w := by
    have h := Measure.rnDeriv_withDensity Q hw_meas
    simpa only [P, Q, hwd_pq] using h
  have hllr_ae :
      llr P Q =ᵐ[P]
        fun x ↦
          pointProcessIntegral (fun t ↦ Real.log (p t / q t)) T x -
            intensityInner (fun t ↦ p t - q t) (fun _ ↦ 1) T := by
    filter_upwards [hac_pq.ae_eq hrn] with x hx
    change Real.log (P.rnDeriv Q x).toReal = _
    rw [hx]
    dsimp [w]
    rw [ENNReal.toReal_ofReal (le_of_lt (poissonLikelihoodRatio_pos p q T x)),
      poissonLikelihoodRatio_def, Real.log_exp]
  have hp_prm :
      TauCeti.Probability.IsPoissonRandomMeasure P id (poissonIntensity p T) := by
    dsimp [P]
    rw [poissonProcessLaw_def]
    exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (poissonIntensity p T)
  have hp_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ p t := fun t ht ↦ le_of_lt (hp_pos t ht)
  let g : ℝ → ℝ := (Ioc 0 T).indicator (fun t ↦ Real.log (p t / q t))
  have hg_meas : Measurable g := ((hp_meas.div hq_meas).log).indicator measurableSet_Ioc
  have hg_int : Integrable g (poissonIntensity p T) :=
    (integrable_indicator_poissonIntensity_iff hp_meas hp_nonneg).mpr hlog_p
  have hint_ppi :
      Integrable
        (fun x : Measure ℝ ↦ pointProcessIntegral (fun t ↦ Real.log (p t / q t)) T x) P := by
    have hpoint :
        (fun x : Measure ℝ ↦ pointProcessIntegral (fun t ↦ Real.log (p t / q t)) T x) =
          fun x ↦ ∫ t, g t ∂x := by
      ext x
      rw [pointProcessIntegral_def, integral_indicator measurableSet_Ioc]
    rw [hpoint]
    exact hp_prm.integrable_integral hg_meas hg_int
  refine
    { isProbP := inferInstance
      isProbQ := inferInstance
      acPQ := hac_pq
      acQP := hac_qp
      integrableLLR := (hint_ppi.sub (integrable_const _)).congr hllr_ae.symm }

/-- Almost-sure log-likelihood ratio formula for Poisson processes (`\eqref{radnic}`). -/
theorem llr_poissonProcessLaw_ae
    {p q : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ t ∈ Ioc 0 T, 0 < p t) (hq_pos : ∀ t ∈ Ioc 0 T, 0 < q t)
    (hp_int : IntegrableOn p (Ioc 0 T) volume) (hq_int : IntegrableOn q (Ioc 0 T) volume)
    (hlog_p : IntegrableOn (fun t ↦ Real.log (p t / q t) * p t) (Ioc 0 T) volume)
    (hlog_q : IntegrableOn (fun t ↦ Real.log (p t / q t) * q t) (Ioc 0 T) volume) :
    llr (poissonProcessLaw p T) (poissonProcessLaw q T) =ᵐ[poissonProcessLaw p T]
      fun x ↦
        pointProcessIntegral (fun t ↦ Real.log (p t / q t)) T x -
          intensityInner (fun t ↦ p t - q t) (fun _ ↦ 1) T := by
  have heq := equivMeasures_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  have hwd_pq := poissonProcessLaw_eq_withDensity hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  let w : Measure ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (poissonLikelihoodRatio p q T x)
  have hw_meas : Measurable w :=
    (measurable_poissonLikelihoodRatio hp_meas hq_meas T).ennreal_ofReal
  have hrn :
      (poissonProcessLaw p T).rnDeriv (poissonProcessLaw q T) =ᵐ[poissonProcessLaw q T] w := by
    have h := Measure.rnDeriv_withDensity (poissonProcessLaw q T) hw_meas
    simpa only [hwd_pq] using h
  filter_upwards [heq.acPQ.ae_eq hrn] with x hx
  change Real.log ((poissonProcessLaw p T).rnDeriv (poissonProcessLaw q T) x).toReal = _
  rw [hx]
  dsimp [w]
  rw [ENNReal.toReal_ofReal (le_of_lt (poissonLikelihoodRatio_pos p q T x)),
    poissonLikelihoodRatio_def, Real.log_exp]

/-- Kullback--Leibler divergence formula for Poisson processes (`\eqref{Stein1a00}`):
`D(P_p ‖ P_q) = (ln(p/q), p) - (p - q, 1)`. -/
theorem klDivergence_poissonProcessLaw
    {p q : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ t ∈ Ioc 0 T, 0 < p t) (hq_pos : ∀ t ∈ Ioc 0 T, 0 < q t)
    (hp_int : IntegrableOn p (Ioc 0 T) volume) (hq_int : IntegrableOn q (Ioc 0 T) volume)
    (hlog_p : IntegrableOn (fun t ↦ Real.log (p t / q t) * p t) (Ioc 0 T) volume)
    (hlog_q : IntegrableOn (fun t ↦ Real.log (p t / q t) * q t) (Ioc 0 T) volume) :
    klDivergence (poissonProcessLaw p T) (poissonProcessLaw q T) =
      intensityInner (fun t ↦ Real.log (p t / q t)) p T -
        intensityInner (fun t ↦ p t - q t) (fun _ ↦ 1) T := by
  have heq := equivMeasures_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  have hae := llr_poissonProcessLaw_ae hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  have hp_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ p t := fun t ht ↦ le_of_lt (hp_pos t ht)
  have hlog_meas : Measurable fun t ↦ Real.log (p t / q t) := (hp_meas.div hq_meas).log
  let g : ℝ → ℝ := (Ioc 0 T).indicator (fun t ↦ Real.log (p t / q t))
  have hg_meas : Measurable g := hlog_meas.indicator measurableSet_Ioc
  have hg_int : Integrable g (poissonIntensity p T) :=
    (integrable_indicator_poissonIntensity_iff hp_meas hp_nonneg).mpr hlog_p
  have hp_prm :
      TauCeti.Probability.IsPoissonRandomMeasure (poissonProcessLaw p T) id
        (poissonIntensity p T) := by
    rw [poissonProcessLaw_def]
    exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (poissonIntensity p T)
  have hint_ppi :
      Integrable (fun x : Measure ℝ ↦ pointProcessIntegral (fun t ↦ Real.log (p t / q t)) T x)
        (poissonProcessLaw p T) := by
    have hpoint :
        (fun x : Measure ℝ ↦ pointProcessIntegral (fun t ↦ Real.log (p t / q t)) T x) =
          fun x ↦ ∫ t, g t ∂x := by
      ext x
      rw [pointProcessIntegral_def, integral_indicator measurableSet_Ioc]
    rw [hpoint]
    exact hp_prm.integrable_integral hg_meas hg_int
  rw [klDivergence_eq_integral_llr _ _ heq.acPQ, integral_congr_ae hae,
    integral_sub hint_ppi (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_pointProcessIntegral hp_meas hlog_meas hp_nonneg hlog_p]

private lemma integrable_llr_sq_poissonProcessLaw
    {p q : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ t ∈ Ioc 0 T, 0 < p t) (hq_pos : ∀ t ∈ Ioc 0 T, 0 < q t)
    (hp_int : IntegrableOn p (Ioc 0 T) volume) (hq_int : IntegrableOn q (Ioc 0 T) volume)
    (hlog_p : IntegrableOn (fun t ↦ Real.log (p t / q t) * p t) (Ioc 0 T) volume)
    (hlog_q : IntegrableOn (fun t ↦ Real.log (p t / q t) * q t) (Ioc 0 T) volume)
    (hlog_sq_p : IntegrableOn (fun t ↦ (Real.log (p t / q t)) ^ 2 * p t) (Ioc 0 T) volume) :
    Integrable (fun x ↦ (llr (poissonProcessLaw p T) (poissonProcessLaw q T) x) ^ 2)
      (poissonProcessLaw p T) := by
  let P := poissonProcessLaw p T
  let Q := poissonProcessLaw q T
  have heq := equivMeasures_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  have hae := llr_poissonProcessLaw_ae hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  have hkl := klDivergence_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  have hp_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ p t := fun t ht ↦ le_of_lt (hp_pos t ht)
  let f : ℝ → ℝ := fun t ↦ Real.log (p t / q t)
  have hf_meas : Measurable f := (hp_meas.div hq_meas).log
  let g : ℝ → ℝ := (Ioc 0 T).indicator f
  have hg_meas : Measurable g := hf_meas.indicator measurableSet_Ioc
  have hg_int : Integrable g (poissonIntensity p T) :=
    (integrable_indicator_poissonIntensity_iff hp_meas hp_nonneg).mpr hlog_p
  have hg2_int : Integrable (fun t ↦ g t ^ 2) (poissonIntensity p T) := by
    have heq' : (fun t ↦ g t ^ 2) = (Ioc 0 T).indicator (fun t ↦ (f t) ^ 2) := by
      ext t
      by_cases ht : t ∈ Ioc 0 T <;> simp [g, ht]
    rw [heq']
    exact (integrable_indicator_poissonIntensity_iff hp_meas hp_nonneg).mpr hlog_sq_p
  have hp_prm :
      TauCeti.Probability.IsPoissonRandomMeasure P id (poissonIntensity p T) := by
    dsimp [P]
    rw [poissonProcessLaw_def]
    exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (poissonIntensity p T)
  have hmean : ∫ t, g t ∂(poissonIntensity p T) = intensityInner f p T :=
    integral_indicator_poissonIntensity hp_meas hp_nonneg
  have hcent_ae :
      (fun x : Measure ℝ ↦ (klDivergence P Q - llr P Q x) ^ 2) =ᵐ[P]
        fun x ↦ (∫ t, g t ∂x - ∫ t, g t ∂(poissonIntensity p T)) *
          (∫ t, g t ∂x - ∫ t, g t ∂(poissonIntensity p T)) := by
    filter_upwards [hae] with x hx
    rw [hkl, hx, hmean]
    have hx' : pointProcessIntegral f T x = ∫ t, g t ∂x := by
      rw [pointProcessIntegral_def, integral_indicator measurableSet_Ioc]
    rw [hx']
    ring
  have hcent_int :
      Integrable (fun x : Measure ℝ ↦ (klDivergence P Q - llr P Q x) ^ 2) P :=
    (hp_prm.integrable_sub_mul_sub hg_meas hg_meas hg_int hg_int hg2_int hg2_int).congr
      hcent_ae.symm
  have hexp :
      (fun x : Measure ℝ ↦ (llr P Q x) ^ 2) =
        fun x ↦
          (klDivergence P Q - llr P Q x) ^ 2 +
            (2 * klDivergence P Q * llr P Q x - (klDivergence P Q) ^ 2) := by
    ext x
    ring
  rw [hexp]
  exact hcent_int.add ((heq.integrableLLR.const_mul _).sub (integrable_const _))

/-- Log-likelihood standard deviation formula (`\eqref{remex1}`):
`r₁(P_p, P_q) = (ln²(p/q), p)^{1/2}`. -/
theorem llrStdDev_poissonProcessLaw
    {p q : ℝ → ℝ} {T : ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ t ∈ Ioc 0 T, 0 < p t) (hq_pos : ∀ t ∈ Ioc 0 T, 0 < q t)
    (hp_int : IntegrableOn p (Ioc 0 T) volume) (hq_int : IntegrableOn q (Ioc 0 T) volume)
    (hlog_p : IntegrableOn (fun t ↦ Real.log (p t / q t) * p t) (Ioc 0 T) volume)
    (hlog_q : IntegrableOn (fun t ↦ Real.log (p t / q t) * q t) (Ioc 0 T) volume)
    (hlog_sq_p : IntegrableOn (fun t ↦ (Real.log (p t / q t)) ^ 2 * p t) (Ioc 0 T) volume) :
    llrStdDev (poissonProcessLaw p T) (poissonProcessLaw q T) =
      Real.sqrt (intensityInner (fun t ↦ (Real.log (p t / q t)) ^ 2) p T) := by
  let P := poissonProcessLaw p T
  let Q := poissonProcessLaw q T
  have heq := equivMeasures_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  have hae := llr_poissonProcessLaw_ae hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  have hkl := klDivergence_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  have hsq_int := integrable_llr_sq_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q hlog_sq_p
  have hp_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ p t := fun t ht ↦ le_of_lt (hp_pos t ht)
  let f : ℝ → ℝ := fun t ↦ Real.log (p t / q t)
  have hf_meas : Measurable f := (hp_meas.div hq_meas).log
  let g : ℝ → ℝ := (Ioc 0 T).indicator f
  have hg_meas : Measurable g := hf_meas.indicator measurableSet_Ioc
  have hg_int : Integrable g (poissonIntensity p T) :=
    (integrable_indicator_poissonIntensity_iff hp_meas hp_nonneg).mpr hlog_p
  have hg2_int : Integrable (fun t ↦ g t ^ 2) (poissonIntensity p T) := by
    have heq' : (fun t ↦ g t ^ 2) = (Ioc 0 T).indicator (fun t ↦ (f t) ^ 2) := by
      ext t
      by_cases ht : t ∈ Ioc 0 T <;> simp [g, ht]
    rw [heq']
    exact (integrable_indicator_poissonIntensity_iff hp_meas hp_nonneg).mpr hlog_sq_p
  have hp_prm :
      TauCeti.Probability.IsPoissonRandomMeasure P id (poissonIntensity p T) := by
    dsimp [P]
    rw [poissonProcessLaw_def]
    exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (poissonIntensity p T)
  have hmean : ∫ t, g t ∂(poissonIntensity p T) = intensityInner f p T :=
    integral_indicator_poissonIntensity hp_meas hp_nonneg
  have hmean2 :
      ∫ t, g t * g t ∂(poissonIntensity p T) = intensityInner (fun t ↦ (f t) ^ 2) p T := by
    have heq' : (fun t ↦ g t * g t) = (Ioc 0 T).indicator (fun t ↦ (f t) ^ 2) := by
      ext t
      by_cases ht : t ∈ Ioc 0 T <;> simp [g, ht, sq]
    rw [heq']
    exact integral_indicator_poissonIntensity hp_meas hp_nonneg
  have hcent_ae :
      (fun x : Measure ℝ ↦ (klDivergence P Q - llr P Q x) ^ 2) =ᵐ[P]
        fun x ↦ (∫ t, g t ∂x - ∫ t, g t ∂(poissonIntensity p T)) *
          (∫ t, g t ∂x - ∫ t, g t ∂(poissonIntensity p T)) := by
    filter_upwards [hae] with x hx
    rw [hkl, hx, hmean]
    have hx' : pointProcessIntegral f T x = ∫ t, g t ∂x := by
      rw [pointProcessIntegral_def, integral_indicator measurableSet_Ioc]
    rw [hx']
    ring
  have hsq_eq :
      (llrStdDev P Q) ^ 2 = intensityInner (fun t ↦ (f t) ^ 2) p T := by
    rw [llrStdDev_sq P Q heq hsq_int, integral_congr_ae hcent_ae]
    exact (hp_prm.integral_sub_mul_sub hg_meas hg_meas hg_int hg_int hg2_int hg2_int).trans hmean2
  rw [← Real.sqrt_sq (llrStdDev_nonneg P Q), hsq_eq]

/-- Two-sided non-asymptotic bounds on `ln β(α)` for testing Poisson process hypotheses
`\eqref{mod1a}` (`\eqref{Stein11}`, `\eqref{Stein14}`, `\eqref{Stein1a00}`, `\eqref{remex1}`). -/
theorem poissonProcessLaw_nonasymptotic_chebyshev_bounds
    {p q : ℝ → ℝ} {T α : ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ t ∈ Ioc 0 T, 0 < p t) (hq_pos : ∀ t ∈ Ioc 0 T, 0 < q t)
    (hp_int : IntegrableOn p (Ioc 0 T) volume) (hq_int : IntegrableOn q (Ioc 0 T) volume)
    (hlog_p : IntegrableOn (fun t ↦ Real.log (p t / q t) * p t) (Ioc 0 T) volume)
    (hlog_q : IntegrableOn (fun t ↦ Real.log (p t / q t) * q t) (Ioc 0 T) volume)
    (hlog_sq_p : IntegrableOn (fun t ↦ (Real.log (p t / q t)) ^ 2 * p t) (Ioc 0 T) volume)
    (hα0 : 0 < α) (hα1 : α < 1) :
    -(intensityInner (fun t ↦ Real.log (p t / q t)) p T -
        intensityInner (fun t ↦ p t - q t) (fun _ ↦ 1) T + Real.binEntropy α) / (1 - α) ≤
      Real.log (minTypeIIError (poissonProcessLaw p T) (poissonProcessLaw q T) α) ∧
    Real.log (minTypeIIError (poissonProcessLaw p T) (poissonProcessLaw q T) α) ≤
      -(intensityInner (fun t ↦ Real.log (p t / q t)) p T -
        intensityInner (fun t ↦ p t - q t) (fun _ ↦ 1) T) +
        α ^ (-(1 : ℝ) / 2) *
          Real.sqrt (intensityInner (fun t ↦ (Real.log (p t / q t)) ^ 2) p T) := by
  have heq := equivMeasures_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  have hkl := klDivergence_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  have hr1 := llrStdDev_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q hlog_sq_p
  have hsq_int := integrable_llr_sq_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q hlog_sq_p
  have hb := stein_nonasymptotic_chebyshev_bounds
    (poissonProcessLaw p T) (poissonProcessLaw q T) heq hsq_int hα0 hα1
  rw [hkl, hr1] at hb
  exact hb

/-- Intended-domain joint satisfiability witness for
`poissonProcessLaw_nonasymptotic_chebyshev_bounds` with constant intensities `p = 2`, `q = 1`,
`T = 1`, and `α = 1 / 2`, giving strictly positive KL divergence `2 ln 2 - 1` and strictly
positive `r₁`. -/
theorem poissonProcessLaw_nonasymptotic_example_nonvacuous :
    let p : ℝ → ℝ := fun _ ↦ 2
    let q : ℝ → ℝ := fun _ ↦ 1
    EquivMeasures (poissonProcessLaw p 1) (poissonProcessLaw q 1) ∧
      0 < klDivergence (poissonProcessLaw p 1) (poissonProcessLaw q 1) ∧
      0 < llrStdDev (poissonProcessLaw p 1) (poissonProcessLaw q 1) ∧
      -(klDivergence (poissonProcessLaw p 1) (poissonProcessLaw q 1) +
          Real.binEntropy (1 / 2)) / (1 - 1 / 2) ≤
        Real.log (minTypeIIError (poissonProcessLaw p 1) (poissonProcessLaw q 1) (1 / 2)) ∧
      Real.log (minTypeIIError (poissonProcessLaw p 1) (poissonProcessLaw q 1) (1 / 2)) ≤
        -klDivergence (poissonProcessLaw p 1) (poissonProcessLaw q 1) +
          (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) *
            llrStdDev (poissonProcessLaw p 1) (poissonProcessLaw q 1) := by
  dsimp only
  let p : ℝ → ℝ := fun _ ↦ 2
  let q : ℝ → ℝ := fun _ ↦ 1
  have hp_meas : Measurable p := measurable_const
  have hq_meas : Measurable q := measurable_const
  have hp_pos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < p t := fun _ _ ↦ by norm_num [p]
  have hq_pos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < q t := fun _ _ ↦ by norm_num [q]
  have hp_int : IntegrableOn p (Ioc 0 1) volume := integrableOn_const (by simp)
  have hq_int : IntegrableOn q (Ioc 0 1) volume := integrableOn_const (by simp)
  have hlog_p : IntegrableOn (fun t ↦ Real.log (p t / q t) * p t) (Ioc 0 1) volume := by
    dsimp [p, q]
    exact integrableOn_const (by simp)
  have hlog_q : IntegrableOn (fun t ↦ Real.log (p t / q t) * q t) (Ioc 0 1) volume := by
    dsimp [p, q]
    exact integrableOn_const (by simp)
  have hlog_sq_p : IntegrableOn (fun t ↦ (Real.log (p t / q t)) ^ 2 * p t) (Ioc 0 1) volume := by
    dsimp [p, q]
    exact integrableOn_const (by simp)
  have heq := equivMeasures_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  have hkl := klDivergence_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q
  have hr1 := llrStdDev_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q hlog_sq_p
  have hsq_int := integrable_llr_sq_poissonProcessLaw hp_meas hq_meas hp_pos hq_pos
    hp_int hq_int hlog_p hlog_q hlog_sq_p
  have hb := stein_nonasymptotic_chebyshev_bounds
    (poissonProcessLaw p 1) (poissonProcessLaw q 1) heq hsq_int (α := 1 / 2)
    (by norm_num) (by norm_num)
  have h1 : intensityInner (fun t ↦ Real.log (p t / q t)) p 1 = 2 * Real.log 2 := by
    rw [intensityInner_def]
    simp [p, q, smul_eq_mul, mul_comm]
  have h2 : intensityInner (fun t ↦ p t - q t) (fun _ ↦ 1) 1 = 1 := by
    rw [intensityInner_def]
    simp [p, q, smul_eq_mul]
    norm_num
  have h3 : intensityInner (fun t ↦ (Real.log (p t / q t)) ^ 2) p 1 = 2 * (Real.log 2) ^ 2 := by
    rw [intensityInner_def]
    simp [p, q, smul_eq_mul, mul_comm]
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hkl_pos : 0 < klDivergence (poissonProcessLaw p 1) (poissonProcessLaw q 1) := by
    rw [hkl, h1, h2]
    linarith
  have hr1_pos : 0 < llrStdDev (poissonProcessLaw p 1) (poissonProcessLaw q 1) := by
    rw [hr1, h3]
    exact Real.sqrt_pos.mpr (by positivity)
  exact ⟨heq, hkl_pos, hr1_pos, hb.1, hb.2⟩

end DivergenceAndBounds

end Papers.arxiv_2302_12684
