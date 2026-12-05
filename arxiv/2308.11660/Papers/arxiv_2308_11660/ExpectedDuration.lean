module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. K. Anakha, V. M. Chacko, "Type I-Type II
   Mixture Censoring Scheme for Lifetime Data Analysis", arXiv:2308.11660 (v1),
   https://arxiv.org/abs/2308.11660, DOI: https://doi.org/10.1080/03610918.2025.2531153.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11660.FailureCountDistribution

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Cdf

/-!
# Expected Duration of Experiment, Layer-Cake Integral, Lemma 1, and Lemma 2

Formalizes the expected-duration formulas and scale lemmas of Section 3 of K. K. Anakha and
V. M. Chacko, *Type I-Type II Mixture Censoring Scheme for Lifetime Data Analysis*
(`arXiv:2308.11660v1`, `mixture.tex:162-201`):

1. **Expected experimental duration $E[T^*]$ (`mixture.tex:162-177`)**:
   - Two-regime decomposition `expectedDuration_eq_add_restrict` and exact conditional-expectation
     representation `expectedDuration_eq_cond_mul_prob` (`mixture.tex:164-166`).
   - Exact layer-cake tail-integral formulas `expectedDuration_eq_lintegral_tail` and
     `expectedDuration_eq_integral_tail` (`mixture.tex:172-173`).
   - Non-degenerate `Fin 2` strict-mixture (`m = 0, S = 1`) `weibullRateMeasure 1 1`
     counterexamples (`paperFactoredDurationLine174_fin2_ne_expectedDuration` and
     `paperFactoredDurationIntegral_fin2_ne_expectedDuration`) refuting `mixture.tex:174-175`.
2. **Lemma 1 and Lemma 2 (`mixture.tex:180-200`)**:
   - **Lemma 1**: scale invariance of $E[K]$ (`expectedObservedFailureCount_const_mul`),
     distributional invariance under Weibull rate rescaling $\delta' = \alpha^{-\gamma}\delta$
     (`expectedObservedFailureCount_weibull_scale`), and CDF scale invariance
     (`cdf_weibullRateMeasure_scale`, `paperExpectedFailures_weibull_scale`).
   - **Lemma 2**: positive scale homogeneity $E[T^+] = \alpha E[T^*]$ (`expectedDuration_const_mul`)
     with both set-integral (`expectedDuration_const_mul_eq_add_restrict`) and conditional
     `P[|A]` (`expectedDuration_const_mul_eq_cond_mul_prob`) two-regime decompositions.

## Main declarations

- `Papers.arxiv_2308_11660.expectedDuration_eq_add_restrict`,
  `Papers.arxiv_2308_11660.expectedDuration_eq_cond_mul_prob`,
  `Papers.arxiv_2308_11660.expectedDuration_eq_lintegral_tail`,
  `Papers.arxiv_2308_11660.expectedDuration_eq_integral_tail`
- `Papers.arxiv_2308_11660.paperFactoredDurationLine174_fin2_ne_expectedDuration`,
  `Papers.arxiv_2308_11660.paperFactoredDurationIntegral_fin2_ne_expectedDuration`
- `Papers.arxiv_2308_11660.expectedObservedFailureCount_const_mul`,
  `Papers.arxiv_2308_11660.expectedObservedFailureCount_weibull_scale`,
  `Papers.arxiv_2308_11660.cdf_weibullRateMeasure_scale`,
  `Papers.arxiv_2308_11660.paperExpectedFailures_weibull_scale`
- `Papers.arxiv_2308_11660.expectedDuration_const_mul`,
  `Papers.arxiv_2308_11660.expectedDuration_const_mul_eq_add_restrict`,
  `Papers.arxiv_2308_11660.expectedDuration_const_mul_eq_cond_mul_prob`

## Source correspondence

- `mixture.tex:163-176` (expected duration decompositions): `expectedDuration_eq_add_restrict`,
  `expectedDuration_eq_cond_mul_prob`, `expectedDuration_eq_lintegral_tail`,
  `expectedDuration_eq_integral_tail`, `paperFactoredDurationLine174_fin2_ne_expectedDuration`,
  `paperFactoredDurationIntegral_fin2_ne_expectedDuration`.
- `mixture.tex:180-186` (Lemma 1): `expectedObservedFailureCount_const_mul`,
  `expectedObservedFailureCount_weibull_scale`, `cdf_weibullRateMeasure_scale`,
  `paperExpectedFailures_weibull_scale`.
- `mixture.tex:188-200` (Lemma 2): `expectedDuration_const_mul`,
  `expectedDuration_const_mul_eq_add_restrict`, `expectedDuration_const_mul_eq_cond_mul_prob`.

## Formalization Notes

- `mixture.tex:174-175` (`README.md#formalization-notes` Item 2):
  `paperFactoredDurationLine174_fin2_ne_expectedDuration`,
  `paperFactoredDurationIntegral_fin2_ne_expectedDuration`.
-/

public section

namespace Papers.arxiv_2308_11660

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Expected Experimental Duration $E[T^*]$, Layer-Cake Integral, and Counterexample -/

section ExpectedDuration

private lemma cond_integral_mul_prob_eq_setIntegral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {A : Set Ω} (f : Ω → ℝ) :
    (∫ ω, f ω ∂P[|A]) * P.real A = ∫ ω in A, f ω ∂P := by
  by_cases hA0 : P A = 0
  · simp [Measure.real, hA0, Measure.restrict_eq_zero.mpr hA0]
  · have hpos : P.real A ≠ 0 := (ENNReal.toReal_pos hA0 (measure_ne_top P A)).ne'
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      ← Measure.real, mul_assoc, mul_comm (P.real A)⁻¹, mul_assoc,
      mul_inv_cancel₀ hpos, mul_one]

/-- **Two-regime decomposition of the expected duration $E[T^*]$ (`mixture.tex:164-166`)**:
for any integrable random sample $X : \Omega \to \mathrm{Fin}\;(n + 1) \to \mathbb{R}$,
$E[\min\{X_{n:n}, X_{m:n} + S\}]$ splits into the integral of $X_{m:n} + S$ over
$\{X_{m:n} + S \le X_{n:n}\}$ plus the integral of $X_{n:n}$ over $\{X_{n:n} < X_{m:n} + S\}$. -/
theorem expectedDuration_eq_add_restrict {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (m : Fin (n + 1)) (S : ℝ) {X : Ω → Fin (n + 1) → ℝ}
    (hX : Measurable X) (hint : Integrable (fun ω ↦ t1t2StoppingTime m S (X ω)) P) :
    ∫ ω, t1t2StoppingTime m S (X ω) ∂P =
      (∫ ω in {ω | orderStatistic m (X ω) + S ≤ orderStatistic (Fin.last n) (X ω)},
          (orderStatistic m (X ω) + S) ∂P) +
        (∫ ω in {ω | orderStatistic (Fin.last n) (X ω) < orderStatistic m (X ω) + S},
          orderStatistic (Fin.last n) (X ω) ∂P) := by
  set A : Set Ω := {ω | orderStatistic m (X ω) + S ≤ orderStatistic (Fin.last n) (X ω)}
  have hA : MeasurableSet A :=
    measurableSet_le (((measurable_orderStatistic m).comp hX).add_const S)
      ((measurable_orderStatistic (Fin.last n)).comp hX)
  have hAc : Aᶜ = {ω | orderStatistic (Fin.last n) (X ω) < orderStatistic m (X ω) + S} := by
    ext ω
    simp [A]
  rw [← integral_add_compl hA hint]
  congr 1
  · refine setIntegral_congr_fun hA fun ω hω ↦ min_eq_right hω
  · rw [← hAc]
    refine setIntegral_congr_fun hA.compl fun ω hω ↦ ?_
    rw [hAc] at hω
    exact min_eq_left (le_of_lt hω)

/-- **Two-regime conditional expectation decomposition (`mixture.tex:165-166`)**:
$E[T^*] = E[X_{m:n} + S \mid X_{m:n} + S \le X_{n:n}] P[X_{m:n} + S \le X_{n:n}] +
E[X_{n:n} \mid X_{n:n} < X_{m:n} + S] P[X_{n:n} < X_{m:n} + S]$
expressed directly with Mathlib's conditional probability measure `P[|·]`. -/
theorem expectedDuration_eq_cond_mul_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {n : ℕ} (m : Fin (n + 1)) (S : ℝ) {X : Ω → Fin (n + 1) → ℝ}
    (hX : Measurable X) (hint : Integrable (fun ω ↦ t1t2StoppingTime m S (X ω)) P) :
    ∫ ω, t1t2StoppingTime m S (X ω) ∂P =
      (∫ ω, (orderStatistic m (X ω) + S)
          ∂P[|{ω | orderStatistic m (X ω) + S ≤ orderStatistic (Fin.last n) (X ω)}]) *
        P.real {ω | orderStatistic m (X ω) + S ≤ orderStatistic (Fin.last n) (X ω)} +
      (∫ ω, orderStatistic (Fin.last n) (X ω)
          ∂P[|{ω | orderStatistic (Fin.last n) (X ω) < orderStatistic m (X ω) + S}]) *
        P.real {ω | orderStatistic (Fin.last n) (X ω) < orderStatistic m (X ω) + S} := by
  rw [cond_integral_mul_prob_eq_setIntegral, cond_integral_mul_prob_eq_setIntegral]
  exact expectedDuration_eq_add_restrict P m S hX hint

/-- **Layer-cake (tail-integral) representation of the expected duration $E[T^*]$
(`mixture.tex:172-173`)**: for any a.e.-nonnegative sample $X : \Omega \to \mathrm{Fin}\;(n + 1)
\to \mathbb{R}$ and $S \ge 0$, the Lebesgue integral of $T^* = \min\{X_{n:n}, X_{m:n} + S\}$ equals
$\int_0^\infty P(X_{n:n} \ge x \wedge X_{m:n} + S \ge x)\,dx$. -/
theorem expectedDuration_eq_lintegral_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (m : Fin (n + 1)) {S : ℝ} (hS : 0 ≤ S) {X : Ω → Fin (n + 1) → ℝ}
    (hX : Measurable X) (hnn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X ω i) :
    ∫⁻ ω, ENNReal.ofReal (t1t2StoppingTime m S (X ω)) ∂P =
      ∫⁻ x in Ioi (0 : ℝ),
        P {ω | x ≤ orderStatistic (Fin.last n) (X ω) ∧ x ≤ orderStatistic m (X ω) + S} := by
  have hT_meas : Measurable fun ω ↦ t1t2StoppingTime m S (X ω) :=
    (measurable_t1t2StoppingTime m S).comp hX
  have hT_nn : 0 ≤ᵐ[P] fun ω ↦ t1t2StoppingTime m S (X ω) :=
    hnn.mono fun ω hω ↦ t1t2StoppingTime_nonneg m hS hω
  rw [lintegral_eq_lintegral_meas_le P hT_nn hT_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  congr 1
  ext ω
  simp [t1t2StoppingTime_def]

/-- **Bochner real-valued layer-cake tail integral (`mixture.tex:172-173`)**:
when $T^*$ is integrable under a measure $P$ and a.e.-nonnegative,
$E[T^*] = \int_0^\infty P_{\mathrm{real}}(X_{n:n} \ge x \wedge X_{m:n} + S \ge x)\,dx$. -/
theorem expectedDuration_eq_integral_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (m : Fin (n + 1)) {S : ℝ} (hS : 0 ≤ S)
    {X : Ω → Fin (n + 1) → ℝ} (hX : Measurable X) (hnn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X ω i)
    (hint : Integrable (fun ω ↦ t1t2StoppingTime m S (X ω)) P) :
    ∫ ω, t1t2StoppingTime m S (X ω) ∂P =
      ∫ x in Ioi (0 : ℝ),
        P.real {ω | x ≤ orderStatistic (Fin.last n) (X ω) ∧ x ≤ orderStatistic m (X ω) + S} := by
  have hT_nn : 0 ≤ᵐ[P] fun ω ↦ t1t2StoppingTime m S (X ω) :=
    hnn.mono fun ω hω ↦ t1t2StoppingTime_nonneg m hS hω
  have hlint : ∫⁻ ω, ENNReal.ofReal (t1t2StoppingTime m S (X ω)) ∂P < ⊤ := by
    have heq : (fun ω ↦ ENNReal.ofReal (t1t2StoppingTime m S (X ω))) =ᵐ[P]
        fun ω ↦ ‖t1t2StoppingTime m S (X ω)‖ₑ := by
      filter_upwards [hT_nn] with ω hω
      rw [Real.eNorm_of_nonneg hω]
    rw [lintegral_congr_ae heq]
    exact hint.hasFiniteIntegral
  have htail_lt :
      ∫⁻ x in Ioi (0 : ℝ),
        P {ω | x ≤ orderStatistic (Fin.last n) (X ω) ∧ x ≤ orderStatistic m (X ω) + S} < ⊤ := by
    rwa [← expectedDuration_eq_lintegral_tail P m hS hX hnn]
  have hanti : Antitone (fun x : ℝ ↦
      P {ω | x ≤ orderStatistic (Fin.last n) (X ω) ∧ x ≤ orderStatistic m (X ω) + S}) :=
    fun _ _ hxy ↦ measure_mono fun _ hω ↦ ⟨hxy.trans hω.1, hxy.trans hω.2⟩
  rw [integral_eq_lintegral_of_nonneg_ae hT_nn hint.aestronglyMeasurable,
    expectedDuration_eq_lintegral_tail P m hS hX hnn,
    ← integral_toReal hanti.measurable.aemeasurable (ae_lt_top hanti.measurable htail_lt.ne)]
  rfl

/-- Exact evaluation of `∫ t in Ioc a b, exp (-c * t)` for `c ≠ 0` and `a ≤ b`. -/
private lemma integral_Ioc_exp_neg_mul {c a b : ℝ} (hc : c ≠ 0) (hab : a ≤ b) :
    ∫ t in Ioc a b, Real.exp (-c * t) =
      (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
  let F : ℝ → ℝ := fun t ↦ -(Real.exp (-c * t) / c)
  have hF : ∀ t ∈ uIcc a b, HasDerivAt F (Real.exp (-c * t)) t := fun t _ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    convert (hd.exp.div_const c).neg using 1
    field_simp [hc]
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-c * t)) (uIcc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
  dsimp [F]
  ring

/-- Exact evaluation of `∫ t in Ioi a, exp (-c * t) = exp (-c * a) / c` for `0 < c`. -/
private lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ t in Ioi a, Real.exp (-c * t) = Real.exp (-c * a) / c := by
  let F : ℝ → ℝ := fun t ↦ -(Real.exp (-c * t) / c)
  have hF : ∀ t ∈ Ici a, HasDerivAt F (Real.exp (-c * t)) t := fun t _ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    convert (hd.exp.div_const c).neg using 1
    field_simp [hc.ne']
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot := by
      simpa [neg_mul] using (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa [F] using (hexp.div_const c).neg
  simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' hF
    (integrableOn_exp_mul_Ioi (by linarith : -c < 0) a) hlim

/-- Exact expected duration $E[T^*] = 3 / 2 - e^{-1}$ for $N = 2$ i.i.d.
$\mathrm{Weibull}(1, 1)$ lifetimes under the strict mixture censoring scheme $m = 1$ (0-indexed
`0 : Fin 2`) and supplementary time $S = 1$. -/
private lemma expectedDuration_fin2_S1_eq :
    ∫ x : Fin 2 → ℝ, t1t2StoppingTime (0 : Fin 2) 1 x
        ∂(Measure.pi fun _ : Fin 2 ↦ weibullRateMeasure 1 1) =
      3 / 2 - Real.exp (-1) := by
  let μ₁ := weibullRateMeasure 1 1
  let P₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ₁
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_weibullRateMeasure one_pos one_pos
  have hX_meas : Measurable (fun x : Fin 2 → ℝ ↦ x) := measurable_id
  have hnn : ∀ᵐ x : Fin 2 → ℝ ∂P₂, ∀ i : Fin 2, 0 ≤ x i := by
    rw [ae_all_iff]
    intro i
    have hi : ∀ᵐ t ∂μ₁, 0 ≤ t := (ae_pos_weibullMeasure 1 _).mono fun _ h ↦ h.le
    exact (measurePreserving_eval (fun _ : Fin 2 ↦ μ₁) i).quasiMeasurePreserving.ae hi
  have hint : Integrable (fun x : Fin 2 → ℝ ↦ t1t2StoppingTime (0 : Fin 2) 1 x) P₂ := by
    have hle : ∀ᵐ x : Fin 2 → ℝ ∂P₂,
        ‖t1t2StoppingTime (0 : Fin 2) 1 x‖ ≤ |x 0| + |x 1| := by
      filter_upwards [hnn] with x hx
      have h0 : 0 ≤ t1t2StoppingTime (0 : Fin 2) 1 x := t1t2StoppingTime_nonneg 0 zero_le_one hx
      have hlast : t1t2StoppingTime (0 : Fin 2) 1 x ≤ max (x 0) (x 1) := by
        refine (t1t2StoppingTime_le_last 0 1 x).trans ?_
        rw [orderStatistic_last]
        exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
          fin_cases i <;> simp
      rw [Real.norm_of_nonneg h0]
      exact hlast.trans (max_le ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
        ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
    have hi0 : Integrable (fun x : Fin 2 → ℝ ↦ |x 0|) P₂ := by
      have hid : Integrable (fun t : ℝ ↦ |t|) μ₁ :=
        ((integrable_pow_weibullMeasure 1 _ 1).congr
          (ae_of_all _ fun t ↦ by simp)).norm
      exact (measurePreserving_eval (fun _ : Fin 2 ↦ μ₁) 0).integrable_comp_of_integrable hid
    have hi1 : Integrable (fun x : Fin 2 → ℝ ↦ |x 1|) P₂ := by
      have hid : Integrable (fun t : ℝ ↦ |t|) μ₁ :=
        ((integrable_pow_weibullMeasure 1 _ 1).congr
          (ae_of_all _ fun t ↦ by simp)).norm
      exact (measurePreserving_eval (fun _ : Fin 2 ↦ μ₁) 1).integrable_comp_of_integrable hid
    exact Integrable.mono' (hi0.add hi1) (measurable_t1t2StoppingTime 0 1).aestronglyMeasurable hle
  rw [expectedDuration_eq_integral_tail P₂ 0 zero_le_one hX_meas hnn hint]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hprob_calc : ∀ t : ℝ, 0 < t →
      P₂.real {x : Fin 2 → ℝ | t ≤ orderStatistic (Fin.last 1) x ∧ t ≤ orderStatistic 0 x + 1} =
        if t ≤ 1 then 2 * Real.exp (-t) - Real.exp (-2 * t)
        else (2 * Real.exp 1 - 1) * Real.exp (-2 * t) := by
    intro t ht
    have hsurv : ∀ s : ℝ, 0 < s → μ₁.real (Ici s) = Real.exp (-s) := fun s hs ↦ by
      have hsing : μ₁ {s} = 0 := (nullSingletonClass_weibullRateMeasure 1 1).measure_singleton s
      have hIci_eq : Ici s = {s} ∪ Ioi s := by
        ext u
        simp [le_iff_lt_or_eq]
      have hIci : μ₁ (Ici s) = μ₁ (Ioi s) := by
        rw [hIci_eq, measure_union (by simp) measurableSet_Ioi, hsing, zero_add]
      rw [Measure.real, hIci, ← Measure.real,
        Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_weibullRateMeasure_eq one_pos one_pos hs]
      simp [Real.rpow_one]
    have hlt_calc : ∀ s : ℝ, 0 < s → μ₁.real (Iio s) = 1 - Real.exp (-s) := fun s hs ↦ by
      rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ, hsurv s hs]
    have hmeas_ev : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
        P₂.real {x : Fin 2 → ℝ | x 0 ∈ A ∧ x 1 ∈ B} = μ₁.real A * μ₁.real B :=
      fun A B hA hB ↦ by
        have hpre : {x : Fin 2 → ℝ | x 0 ∈ A ∧ x 1 ∈ B} =
            (MeasurableEquiv.piFinTwo fun _ ↦ ℝ) ⁻¹' (A ×ˢ B) := by
          ext x; simp
        rw [hpre, Measure.real,
          (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ₁)).measure_preimage
            (hA.prod hB).nullMeasurableSet,
          Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
    have hlast_eq : ∀ x : Fin 2 → ℝ, orderStatistic (Fin.last 1) x = max (x 0) (x 1) := fun x ↦ by
      rw [orderStatistic_last]
      apply le_antisymm
      · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> simp
      · exact max_le (Finset.le_sup' x (Finset.mem_univ 0))
          (Finset.le_sup' x (Finset.mem_univ 1))
    have hzero_eq : ∀ x : Fin 2 → ℝ, orderStatistic (0 : Fin 2) x = min (x 0) (x 1) := fun x ↦ by
      rw [orderStatistic_zero]
      apply le_antisymm
      · exact le_min (Finset.inf'_le x (Finset.mem_univ 0))
          (Finset.inf'_le x (Finset.mem_univ 1))
      · exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> simp
    simp_rw [hlast_eq, hzero_eq]
    split_ifs with ht1
    · have hnn_pair : {x : Fin 2 → ℝ | t ≤ max (x 0) (x 1) ∧ t ≤ min (x 0) (x 1) + 1} =ᵐ[P₂]
          {x : Fin 2 → ℝ | ¬ (x 0 < t ∧ x 1 < t)} := by
        filter_upwards [hnn] with x hx
        have hmin : t ≤ min (x 0) (x 1) + 1 := by
          linarith [le_min (hx 0) (hx 1)]
        simp only [eq_true hmin, and_true, le_max_iff, not_and, not_lt]
        exact ⟨fun h h0 ↦ h.resolve_left (not_le.mpr h0), fun h ↦ (le_or_gt t (x 0)).imp_right h⟩
      rw [measureReal_congr hnn_pair]
      have hset : {x : Fin 2 → ℝ | ¬ (x 0 < t ∧ x 1 < t)} =
          ({x : Fin 2 → ℝ | x 0 < t} ∩ {x : Fin 2 → ℝ | x 1 < t})ᶜ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_inter_iff]
      have hset2 : ({x : Fin 2 → ℝ | x 0 < t} ∩ {x : Fin 2 → ℝ | x 1 < t}) =
          {x : Fin 2 → ℝ | x 0 ∈ Iio t ∧ x 1 ∈ Iio t} := rfl
      rw [hset, measureReal_compl ((measurableSet_lt (measurable_pi_apply 0) measurable_const).inter
          (measurableSet_lt (measurable_pi_apply 1) measurable_const)),
        hset2, hmeas_ev (Iio t) (Iio t) measurableSet_Iio measurableSet_Iio, hlt_calc t ht,
        probReal_univ]
      have hexp : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc 1 - (1 - Real.exp (-t)) * (1 - Real.exp (-t))
          = 2 * Real.exp (-t) - Real.exp (-t) ^ 2 := by ring
        _ = 2 * Real.exp (-t) - Real.exp (-2 * t) := by rw [hexp]
    · have ht1' : 0 < t - 1 := sub_pos.mpr (not_le.mp ht1)
      have hset : {x : Fin 2 → ℝ | t ≤ max (x 0) (x 1) ∧ t ≤ min (x 0) (x 1) + 1} =
          {x : Fin 2 → ℝ | x 0 ∈ Ici t ∧ x 1 ∈ Ici (t - 1)} ∪
            {x : Fin 2 → ℝ | x 0 ∈ Ici (t - 1) ∧ x 1 ∈ Ici t} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, le_max_iff]
        constructor
        · rintro ⟨(h0 | h1), hmin⟩
          · have hm1 : t ≤ x 1 + 1 := by linarith [min_le_right (x 0) (x 1)]
            left; exact ⟨h0, by linarith⟩
          · have hm0 : t ≤ x 0 + 1 := by linarith [min_le_left (x 0) (x 1)]
            right; exact ⟨by linarith, h1⟩
        · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
          · exact ⟨Or.inl h0, sub_le_iff_le_add.mp (le_min (by linarith) (by linarith))⟩
          · exact ⟨Or.inr h1, sub_le_iff_le_add.mp (le_min (by linarith) (by linarith))⟩
      have hinter : {x : Fin 2 → ℝ | x 0 ∈ Ici t ∧ x 1 ∈ Ici (t - 1)} ∩
          {x : Fin 2 → ℝ | x 0 ∈ Ici (t - 1) ∧ x 1 ∈ Ici t} =
          {x : Fin 2 → ℝ | x 0 ∈ Ici t ∧ x 1 ∈ Ici t} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici]
        constructor
        · rintro ⟨⟨h0, _⟩, ⟨_, h1⟩⟩; exact ⟨h0, h1⟩
        · rintro ⟨h0, h1⟩; exact ⟨⟨h0, by linarith⟩, ⟨by linarith, h1⟩⟩
      have hm2 : MeasurableSet {x : Fin 2 → ℝ | x 0 ∈ Ici (t - 1) ∧ x 1 ∈ Ici t} :=
        (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
          (measurableSet_le measurable_const (measurable_pi_apply 1))
      have hu := measure_union_add_inter (μ := P₂)
        {x : Fin 2 → ℝ | x 0 ∈ Ici t ∧ x 1 ∈ Ici (t - 1)} hm2
      have hreal : P₂.real ({x : Fin 2 → ℝ | x 0 ∈ Ici t ∧ x 1 ∈ Ici (t - 1)} ∪
            {x : Fin 2 → ℝ | x 0 ∈ Ici (t - 1) ∧ x 1 ∈ Ici t}) +
          P₂.real ({x : Fin 2 → ℝ | x 0 ∈ Ici t ∧ x 1 ∈ Ici (t - 1)} ∩
            {x : Fin 2 → ℝ | x 0 ∈ Ici (t - 1) ∧ x 1 ∈ Ici t}) =
          P₂.real {x : Fin 2 → ℝ | x 0 ∈ Ici t ∧ x 1 ∈ Ici (t - 1)} +
            P₂.real {x : Fin 2 → ℝ | x 0 ∈ Ici (t - 1) ∧ x 1 ∈ Ici t} := by
        simp only [Measure.real]
        rw [← ENNReal.toReal_add (measure_ne_top P₂ _) (measure_ne_top P₂ _), hu,
          ENNReal.toReal_add (measure_ne_top P₂ _) (measure_ne_top P₂ _)]
      rw [hset, eq_sub_of_add_eq hreal, hinter,
        hmeas_ev (Ici t) (Ici (t - 1)) measurableSet_Ici measurableSet_Ici,
        hmeas_ev (Ici (t - 1)) (Ici t) measurableSet_Ici measurableSet_Ici,
        hmeas_ev (Ici t) (Ici t) measurableSet_Ici measurableSet_Ici,
        hsurv t ht, hsurv (t - 1) ht1']
      have he1 : Real.exp (-t) * Real.exp (-(t - 1)) = Real.exp 1 * Real.exp (-2 * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he1, mul_comm (Real.exp (-(t - 1))), he1, he2]
      ring
  let f1 : ℝ → ℝ := fun t ↦ 2 * Real.exp (-t) - Real.exp (-2 * t)
  let f2 : ℝ → ℝ := fun t ↦ (2 * Real.exp 1 - 1) * Real.exp (-2 * t)
  have hf1_int : IntegrableOn f1 (Ioc 0 1) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hf2_int : IntegrableOn f2 (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 1).const_mul _
  have hmain_int : IntegrableOn (fun t ↦ P₂.real {x : Fin 2 → ℝ |
      t ≤ orderStatistic (Fin.last 1) x ∧ t ≤ orderStatistic 0 x + 1}) (Ioi 0) := by
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · refine hf1_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
      have ht1 : t ≤ 1 := ht.2
      rw [hprob_calc t ht.1]
      split_ifs
      rfl
    · refine hf2_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      rw [hprob_calc t (lt_trans one_pos ht)]
      split_ifs with hle
      · exact absurd hle (not_le.mpr ht)
      · rfl
  rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hmain_int.mono_set Set.Ioc_subset_Ioi_self)
      (hmain_int.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have hpart1 : (∫ t in Ioc (0 : ℝ) 1, P₂.real {x : Fin 2 → ℝ |
        t ≤ orderStatistic (Fin.last 1) x ∧ t ≤ orderStatistic 0 x + 1}) =
      3 / 2 - 2 * Real.exp (-1) + (1 / 2) * Real.exp (-2) := by
    have hcongr1 : EqOn (fun t ↦ P₂.real {x : Fin 2 → ℝ |
        t ≤ orderStatistic (Fin.last 1) x ∧ t ≤ orderStatistic 0 x + 1}) f1 (Ioc 0 1) :=
      fun t ht ↦ by
        dsimp only
        have ht1 : t ≤ 1 := ht.2
        rw [hprob_calc t ht.1]
        split_ifs
        rfl
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr1]
    have hi1 : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-t)) (Ioc 0 1) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t)) (Ioc 0 1) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [integral_sub hi1 hi2, integral_const_mul]
    have he1 : ∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) = 1 - Real.exp (-1) := by
      simpa using integral_Ioc_exp_neg_mul one_ne_zero zero_le_one
    have he2 : ∫ t in Ioc (0 : ℝ) 1, Real.exp (-2 * t) = (1 - Real.exp (-2)) / 2 := by
      simpa using integral_Ioc_exp_neg_mul (by norm_num : (2 : ℝ) ≠ 0) zero_le_one
    rw [he1, he2]
    ring
  have hpart2 : (∫ t in Ioi (1 : ℝ), P₂.real {x : Fin 2 → ℝ |
        t ≤ orderStatistic (Fin.last 1) x ∧ t ≤ orderStatistic 0 x + 1}) =
      Real.exp (-1) - (1 / 2) * Real.exp (-2) := by
    have hcongr2 : EqOn (fun t ↦ P₂.real {x : Fin 2 → ℝ |
        t ≤ orderStatistic (Fin.last 1) x ∧ t ≤ orderStatistic 0 x + 1}) f2 (Ioi 1) :=
      fun t ht ↦ by
        dsimp only
        rw [hprob_calc t (lt_trans one_pos ht)]
        split_ifs with hle
        · exact absurd hle (not_le.mpr ht)
        · rfl
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr2, integral_const_mul,
      integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 2) 1]
    have hexp_mul : Real.exp 1 * Real.exp (-2 * 1) = Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (2 * Real.exp 1 - 1) * (Real.exp (-2 * 1) / 2)
        = (Real.exp 1 * Real.exp (-2 * 1)) - (1 / 2) * Real.exp (-2 * 1) := by ring
      _ = Real.exp (-1) - (1 / 2) * Real.exp (-2) := by rw [hexp_mul, mul_one]
  rw [hpart1, hpart2]
  ring

/-- **Strict-mixture `Fin 2` counterexample to the final factored integral in `mixture.tex:175`
(`README.md#formalization-notes` Item 2)**: on `weibullRateMeasure 1 1` with $N = 2$ units, $m = 1$
(0-indexed
`0 : Fin 2`), and $S = 1$, the true expected duration is $3 / 2 - e^{-1}$, whereas the formula
$\int_0^\infty (1 - F_{2:2}(x))(1 - F_{1:2}(x + 1))\,dx$ in `mixture.tex:175` evaluates to
$(5 / 12) e^{-2} \ne 3 / 2 - e^{-1}$. -/
theorem paperFactoredDurationIntegral_fin2_ne_expectedDuration :
    (∫ x in Ioi (0 : ℝ),
        (1 - (cdf (weibullRateMeasure 1 1) x) ^ 2) *
          (1 - cdf (weibullRateMeasure 1 1) (x + 1)) ^ 2) ≠
      ∫ x : Fin 2 → ℝ, t1t2StoppingTime (0 : Fin 2) 1 x
        ∂(Measure.pi fun _ : Fin 2 ↦ weibullRateMeasure 1 1) := by
  have hcongr : EqOn
      (fun x ↦ (1 - (cdf (weibullRateMeasure 1 1) x) ^ 2) *
        (1 - cdf (weibullRateMeasure 1 1) (x + 1)) ^ 2)
      (fun x ↦ 2 * Real.exp (-2) * Real.exp (-3 * x) - Real.exp (-2) * Real.exp (-4 * x))
      (Ioi (0 : ℝ)) := by
    intro x hx
    dsimp only
    have hx0 : 0 < x := hx
    have hx1 : 0 < x + 1 := by linarith
    rw [cdf_weibullRateMeasure_eq one_pos one_pos hx0,
      cdf_weibullRateMeasure_eq one_pos one_pos hx1, Real.rpow_one, Real.rpow_one, sub_sub_cancel]
    have h1 : Real.exp (-1 * (x + 1)) ^ 2 = Real.exp (-2) * Real.exp (-2 * x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h2 : (1 - (1 - Real.exp (-1 * x)) ^ 2) = 2 * Real.exp (-x) - Real.exp (-2 * x) := by
      have hex : Real.exp (-1 * x) ^ 2 = Real.exp (-2 * x) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc 1 - (1 - Real.exp (-1 * x)) ^ 2
          = 2 * Real.exp (-1 * x) - Real.exp (-1 * x) ^ 2 := by ring
        _ = 2 * Real.exp (-x) - Real.exp (-2 * x) := by rw [hex, neg_one_mul]
    rw [h1, h2]
    have ha : Real.exp (-x) * Real.exp (-2 * x) = Real.exp (-3 * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb : Real.exp (-2 * x) * Real.exp (-2 * x) = Real.exp (-4 * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (2 * Real.exp (-x) - Real.exp (-2 * x)) * (Real.exp (-2) * Real.exp (-2 * x))
        = 2 * Real.exp (-2) * (Real.exp (-x) * Real.exp (-2 * x)) -
            Real.exp (-2) * (Real.exp (-2 * x) * Real.exp (-2 * x)) := by ring
      _ = 2 * Real.exp (-2) * Real.exp (-3 * x) - Real.exp (-2) * Real.exp (-4 * x) := by
          rw [ha, hb]
  have hi3 : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp (-2) * Real.exp (-3 * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) 0).const_mul _
  have hi4 : IntegrableOn (fun x : ℝ ↦ Real.exp (-2) * Real.exp (-4 * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) 0).const_mul _
  have hlhs : (∫ x in Ioi (0 : ℝ),
        (1 - (cdf (weibullRateMeasure 1 1) x) ^ 2) *
          (1 - cdf (weibullRateMeasure 1 1) (x + 1)) ^ 2) = (5 / 12 : ℝ) * Real.exp (-2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hi3 hi4,
      integral_const_mul, integral_const_mul,
      integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 3) 0,
      integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 4) 0]
    norm_num
    ring
  rw [hlhs, expectedDuration_fin2_S1_eq]
  have hexp_lt1 : Real.exp (-1) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using h2)
  have hexp_lt2 : Real.exp (-2) < 1 / 4 := by
    have hsq : Real.exp (-2) = Real.exp (-1) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsq]
    nlinarith [Real.exp_pos (-1)]
  linarith [Real.exp_pos (-2)]

/-- **Strict-mixture `Fin 2` counterexample to the intermediate factored line `mixture.tex:174`
(`README.md#formalization-notes` Item 2)**: on `weibullRateMeasure 1 1` with $N = 2$ units, $m = 1$,
and $S = 1$,
$\int_0^\infty P(X_{2:2} \ge x)\,P(X_{1:2} + 1 \ge x)\,dx = 3 / 2 - (4 / 3)e^{-1} + (1 / 4)e^{-2}
\ne 3 / 2 - e^{-1} = E[T^*]$. -/
theorem paperFactoredDurationLine174_fin2_ne_expectedDuration :
    (∫ x in Ioi (0 : ℝ),
        (1 - (cdf (weibullRateMeasure 1 1) x) ^ 2) *
          (1 - cdf (weibullRateMeasure 1 1) (x - 1)) ^ 2) ≠
      ∫ x : Fin 2 → ℝ, t1t2StoppingTime (0 : Fin 2) 1 x
        ∂(Measure.pi fun _ : Fin 2 ↦ weibullRateMeasure 1 1) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hcdf_nonpos : ∀ y : ℝ, y ≤ 0 → cdf (weibullRateMeasure 1 1) y = 0 := fun y hy ↦ by
    rw [weibullRateMeasure_def, cdf_weibullMeasure_eq one_pos (by norm_num)]
    split_ifs
    rfl
  have hcongr1 : EqOn
      (fun x ↦ (1 - (cdf (weibullRateMeasure 1 1) x) ^ 2) *
        (1 - cdf (weibullRateMeasure 1 1) (x - 1)) ^ 2)
      (fun x ↦ 2 * Real.exp (-x) - Real.exp (-2 * x)) (Ioc 0 1) := by
    intro x hx
    dsimp only
    rw [hcdf_nonpos (x - 1) (by linarith [hx.2]), sub_zero, one_pow, mul_one,
      cdf_weibullRateMeasure_eq one_pos one_pos hx.1, Real.rpow_one]
    have hexp : Real.exp (-1 * x) ^ 2 = Real.exp (-2 * x) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc 1 - (1 - Real.exp (-1 * x)) ^ 2
        = 2 * Real.exp (-1 * x) - Real.exp (-1 * x) ^ 2 := by ring
      _ = 2 * Real.exp (-x) - Real.exp (-2 * x) := by rw [hexp, neg_one_mul]
  have hcongr2 : EqOn
      (fun x ↦ (1 - (cdf (weibullRateMeasure 1 1) x) ^ 2) *
        (1 - cdf (weibullRateMeasure 1 1) (x - 1)) ^ 2)
      (fun x ↦ 2 * Real.exp 2 * Real.exp (-3 * x) - Real.exp 2 * Real.exp (-4 * x)) (Ioi 1) := by
    intro x hx
    dsimp only
    have hx0 : 0 < x := lt_trans one_pos hx
    have hx1 : 0 < x - 1 := sub_pos.mpr hx
    rw [cdf_weibullRateMeasure_eq one_pos one_pos hx0,
      cdf_weibullRateMeasure_eq one_pos one_pos hx1, Real.rpow_one, Real.rpow_one, sub_sub_cancel]
    have h1 : Real.exp (-1 * (x - 1)) ^ 2 = Real.exp 2 * Real.exp (-2 * x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h2 : 1 - (1 - Real.exp (-1 * x)) ^ 2 = 2 * Real.exp (-x) - Real.exp (-2 * x) := by
      have hex : Real.exp (-1 * x) ^ 2 = Real.exp (-2 * x) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc 1 - (1 - Real.exp (-1 * x)) ^ 2
          = 2 * Real.exp (-1 * x) - Real.exp (-1 * x) ^ 2 := by ring
        _ = 2 * Real.exp (-x) - Real.exp (-2 * x) := by rw [hex, neg_one_mul]
    rw [h1, h2]
    have ha : Real.exp (-x) * Real.exp (-2 * x) = Real.exp (-3 * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb : Real.exp (-2 * x) * Real.exp (-2 * x) = Real.exp (-4 * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (2 * Real.exp (-x) - Real.exp (-2 * x)) * (Real.exp 2 * Real.exp (-2 * x))
        = 2 * Real.exp 2 * (Real.exp (-x) * Real.exp (-2 * x)) -
            Real.exp 2 * (Real.exp (-2 * x) * Real.exp (-2 * x)) := by ring
      _ = 2 * Real.exp 2 * Real.exp (-3 * x) - Real.exp 2 * Real.exp (-4 * x) := by rw [ha, hb]
  have hi1a : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp (-x)) (Ioc 0 1) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi1b : IntegrableOn (fun x : ℝ ↦ Real.exp (-2 * x)) (Ioc 0 1) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi2a : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp 2 * Real.exp (-3 * x)) (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) 1).const_mul _
  have hi2b : IntegrableOn (fun x : ℝ ↦ Real.exp 2 * Real.exp (-4 * x)) (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) 1).const_mul _
  have hint1 : IntegrableOn
      (fun x ↦ (1 - (cdf (weibullRateMeasure 1 1) x) ^ 2) *
        (1 - cdf (weibullRateMeasure 1 1) (x - 1)) ^ 2) (Ioc 0 1) :=
    (hi1a.sub hi1b).congr_fun hcongr1.symm measurableSet_Ioc
  have hint2 : IntegrableOn
      (fun x ↦ (1 - (cdf (weibullRateMeasure 1 1) x) ^ 2) *
        (1 - cdf (weibullRateMeasure 1 1) (x - 1)) ^ 2) (Ioi 1) :=
    (hi2a.sub hi2b).congr_fun hcongr2.symm measurableSet_Ioi
  have hp1 : (∫ x in Ioc (0 : ℝ) 1,
        (1 - (cdf (weibullRateMeasure 1 1) x) ^ 2) *
          (1 - cdf (weibullRateMeasure 1 1) (x - 1)) ^ 2) =
      3 / 2 - 2 * Real.exp (-1) + (1 / 2) * Real.exp (-2) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr1, integral_sub hi1a hi1b,
      integral_const_mul]
    have ha : ∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) = 1 - Real.exp (-1) := by
      simpa using integral_Ioc_exp_neg_mul one_ne_zero zero_le_one
    have hb : ∫ t in Ioc (0 : ℝ) 1, Real.exp (-2 * t) = (1 - Real.exp (-2)) / 2 := by
      simpa using integral_Ioc_exp_neg_mul (by norm_num : (2 : ℝ) ≠ 0) zero_le_one
    rw [ha, hb]
    ring
  have hp2 : (∫ x in Ioi (1 : ℝ),
        (1 - (cdf (weibullRateMeasure 1 1) x) ^ 2) *
          (1 - cdf (weibullRateMeasure 1 1) (x - 1)) ^ 2) =
      (2 / 3 : ℝ) * Real.exp (-1) - (1 / 4) * Real.exp (-2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr2, integral_sub hi2a hi2b,
      integral_const_mul, integral_const_mul,
      integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 3) 1,
      integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 4) 1]
    have ha : Real.exp 2 * Real.exp (-3 * 1) = Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb : Real.exp 2 * Real.exp (-4 * 1) = Real.exp (-2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 2 * Real.exp 2 * (Real.exp (-3 * 1) / 3) - Real.exp 2 * (Real.exp (-4 * 1) / 4)
        = (2 / 3 : ℝ) * (Real.exp 2 * Real.exp (-3 * 1)) -
            (1 / 4) * (Real.exp 2 * Real.exp (-4 * 1)) := by ring
      _ = (2 / 3 : ℝ) * Real.exp (-1) - (1 / 4) * Real.exp (-2) := by rw [ha, hb]
  rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2,
    hp1, hp2, expectedDuration_fin2_S1_eq]
  intro heq
  have hsq : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; ring
  have hzero : Real.exp (-1) * ((1 / 4 : ℝ) * Real.exp (-1) - 1 / 3) = 0 := by
    calc Real.exp (-1) * ((1 / 4 : ℝ) * Real.exp (-1) - 1 / 3)
        = (1 / 4 : ℝ) * (Real.exp (-1) * Real.exp (-1)) - (1 / 3 : ℝ) * Real.exp (-1) := by ring
      _ = (1 / 4 : ℝ) * Real.exp (-2) - (1 / 3 : ℝ) * Real.exp (-1) := by rw [← hsq]
      _ = 0 := by linarith
  have hne : (1 / 4 : ℝ) * Real.exp (-1) - 1 / 3 ≠ 0 := by
    have hlt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact (mul_eq_zero.mp hzero).elim (fun h ↦ (Real.exp_pos (-1)).ne' h) hne

end ExpectedDuration

/-! ### 2. Lemma 1 and Lemma 2: Scale Invariance of $E[K]$ and Scale Homogeneity of $E[T^*]$ -/

section ScaleLemmas

/-- **Lemma 1 (expectation invariance of $E[K]$, `mixture.tex:180-186`)**: for any positive scale
factor $\alpha > 0$, the expected number of observed failures $E[K]$ is invariant under scaling all
lifetimes and the supplementary time by $\alpha$. -/
theorem expectedObservedFailureCount_const_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (m : Fin (n + 1)) (S : ℝ) {α : ℝ} (hα : 0 < α) (X : Ω → Fin (n + 1) → ℝ) :
    (∫ ω, (observedFailureCount m (α * S) (fun i ↦ α * X ω i) : ℝ) ∂P) =
      ∫ ω, (observedFailureCount m S (X ω) : ℝ) ∂P := by
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [observedFailureCount_const_mul m S hα (X ω)]

/-- **Lemma 1 (exact Weibull-rescaled expectation invariance)**: under an i.i.d. Weibull($\gamma,
\delta$) sample of size $n + 1$, scaling lifetimes and supplementary time by $\alpha > 0$ (or
equivalently keeping the raw sample and passing to rate $\alpha^{-\gamma} \delta$ with scaled
supplementary time $\alpha S$) leaves $E[K]$ invariant. -/
theorem expectedObservedFailureCount_weibull_scale {n : ℕ} (m : Fin (n + 1)) (S : ℝ)
    {α γ δ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) :
    (∫ x : Fin (n + 1) → ℝ, (observedFailureCount m (α * S) x : ℝ)
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ weibullRateMeasure γ (α ^ (-γ) * δ))) =
      ∫ x : Fin (n + 1) → ℝ, (observedFailureCount m S x : ℝ)
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ weibullRateMeasure γ δ) := by
  rw [← pi_weibullRateMeasure_map_const_mul (n + 1) hα hγ hδ]
  have hm : Measurable (fun x : Fin (n + 1) → ℝ ↦ fun i ↦ α * x i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_const_mul α).comp (measurable_pi_apply i)
  have hf : AEStronglyMeasurable (fun x : Fin (n + 1) → ℝ ↦ (observedFailureCount m (α * S) x : ℝ))
      ((Measure.pi fun _ : Fin (n + 1) ↦ weibullRateMeasure γ δ).map (fun x i ↦ α * x i)) := by
    have hcount_meas : Measurable (fun x : Fin (n + 1) → ℝ ↦
        (observedFailureCount m (α * S) x : ℝ)) := by
      have heq_sum : (fun x : Fin (n + 1) → ℝ ↦
          (observedFailureCount m (α * S) x : ℝ)) =
          fun x ↦ ∑ i : Fin (n + 1),
            if x i ≤ t1t2StoppingTime m (α * S) x then (1 : ℝ) else 0 := by
        ext x
        simp only [observedFailureCount_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero]
      rw [heq_sum]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact Measurable.ite
        (measurableSet_le (measurable_pi_apply i) (measurable_t1t2StoppingTime m (α * S)))
        measurable_const measurable_const
    exact hcount_meas.aestronglyMeasurable
  rw [integral_map hm.aemeasurable hf]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [observedFailureCount_const_mul m S hα x]

/-- **Lemma 1 (Weibull CDF scale invariance, `mixture.tex:184-185`)**: under the induced Weibull
rate transformation $\delta' = \alpha^{-\gamma} \delta$ for $\alpha > 0$, the Weibull CDF is
invariant under scalar multiplication $t \mapsto \alpha t$:
$F(\alpha t; \gamma, \alpha^{-\gamma} \delta) = F(t; \gamma, \delta)$. -/
theorem cdf_weibullRateMeasure_scale {γ δ t α : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (ht : 0 < t)
    (hα : 0 < α) :
    cdf (weibullRateMeasure γ (α ^ (-γ) * δ)) (α * t) = cdf (weibullRateMeasure γ δ) t := by
  have hδ' : 0 < α ^ (-γ) * δ := mul_pos (Real.rpow_pos_of_pos hα (-γ)) hδ
  have hαt : 0 < α * t := mul_pos hα ht
  rw [cdf_weibullRateMeasure_eq hγ hδ' hαt, cdf_weibullRateMeasure_eq hγ hδ ht]
  congr 2
  rw [Real.mul_rpow hα.le ht.le, neg_mul, neg_mul]
  congr 1
  calc α ^ (-γ) * δ * (α ^ γ * t ^ γ)
      = (α ^ (-γ) * α ^ γ) * (δ * t ^ γ) := by ring
    _ = δ * t ^ γ := by rw [← Real.rpow_add hα, neg_add_cancel, Real.rpow_zero, one_mul]

/-- **Lemma 1 (invariance of `paperExpectedFailures` under Weibull scaling,
`mixture.tex:180-186`)**: for any $\alpha > 0$, `paperExpectedFailures` evaluated at the scaled
threshold $\alpha t$ and induced Weibull rate $\alpha^{-\gamma} \delta$ equals
`paperExpectedFailures` at $(t, \delta)$. -/
theorem paperExpectedFailures_weibull_scale (n m : ℕ) {γ δ t α : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (ht : 0 < t) (hα : 0 < α) :
    paperExpectedFailures n m (cdf (weibullRateMeasure γ (α ^ (-γ) * δ)) (α * t)) =
      paperExpectedFailures n m (cdf (weibullRateMeasure γ δ) t) := by
  rw [cdf_weibullRateMeasure_scale hγ hδ ht hα]

/-- **Lemma 2 (`mixture.tex:188-200`)**: if $T^+$ denotes the censoring time obtained by
multiplying lifetimes and supplementary time by $\alpha \ge 0$, then $E[T^+] = \alpha E[T^*]$. -/
theorem expectedDuration_const_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (m : Fin (n + 1)) (S : ℝ) {α : ℝ} (hα : 0 ≤ α) (X : Ω → Fin (n + 1) → ℝ) :
    (∫ ω, t1t2StoppingTime m (α * S) (fun i ↦ α * X ω i) ∂P) =
      α * ∫ ω, t1t2StoppingTime m S (X ω) ∂P := by
  simp_rw [t1t2StoppingTime_const_mul m S hα]
  exact integral_const_mul α _

/-- **Lemma 2 two-regime set-integral decomposition (`mixture.tex:193-199`)**: for $\alpha > 0$,
the scaled expected duration $E[T^+]$ decomposes across the two events into $\alpha$ times the
corresponding two-regime decomposition of $E[T^*]$. -/
theorem expectedDuration_const_mul_eq_add_restrict {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (m : Fin (n + 1)) (S : ℝ) {α : ℝ} (hα : 0 < α) {X : Ω → Fin (n + 1) → ℝ}
    (hX : Measurable X) (hint : Integrable (fun ω ↦ t1t2StoppingTime m S (X ω)) P) :
    (∫ ω, t1t2StoppingTime m (α * S) (fun i ↦ α * X ω i) ∂P) =
      α * (∫ ω in {ω | orderStatistic m (X ω) + S ≤ orderStatistic (Fin.last n) (X ω)},
          (orderStatistic m (X ω) + S) ∂P) +
        α * (∫ ω in {ω | orderStatistic (Fin.last n) (X ω) < orderStatistic m (X ω) + S},
          orderStatistic (Fin.last n) (X ω) ∂P) := by
  rw [expectedDuration_const_mul P m S hα.le X,
    expectedDuration_eq_add_restrict P m S hX hint, mul_add]

/-- **Lemma 2 conditional `P[|A]` proof decomposition (`mixture.tex:194-198`)**:
$E[T^+] = \alpha E[X_{m:n} + S \mid X_{m:n} + S \le X_{n:n}] P[X_{m:n} + S \le X_{n:n}] +
\alpha E[X_{n:n} \mid X_{n:n} < X_{m:n} + S] P[X_{n:n} < X_{m:n} + S] = \alpha E[T^*]$. -/
theorem expectedDuration_const_mul_eq_cond_mul_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {n : ℕ} (m : Fin (n + 1)) (S : ℝ) {α : ℝ} (hα : 0 < α)
    {X : Ω → Fin (n + 1) → ℝ} (hX : Measurable X)
    (hint : Integrable (fun ω ↦ t1t2StoppingTime m S (X ω)) P) :
    (∫ ω, t1t2StoppingTime m (α * S) (fun i ↦ α * X ω i) ∂P) =
      α * ((∫ ω, (orderStatistic m (X ω) + S)
            ∂P[|{ω | orderStatistic m (X ω) + S ≤ orderStatistic (Fin.last n) (X ω)}]) *
          P.real {ω | orderStatistic m (X ω) + S ≤ orderStatistic (Fin.last n) (X ω)}) +
        α * ((∫ ω, orderStatistic (Fin.last n) (X ω)
            ∂P[|{ω | orderStatistic (Fin.last n) (X ω) < orderStatistic m (X ω) + S}]) *
          P.real {ω | orderStatistic (Fin.last n) (X ω) < orderStatistic m (X ω) + S}) := by
  rw [expectedDuration_const_mul P m S hα.le X,
    expectedDuration_eq_cond_mul_prob P m S hX hint, mul_add]

end ScaleLemmas

end Papers.arxiv_2308_11660
