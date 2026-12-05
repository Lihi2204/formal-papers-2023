module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Jasper C. H. Lee, Maoyuan Song,
   Paul Valiant, "Optimality in Mean Estimation: Beyond Worst-Case, Beyond Sub-Gaussian, and
   Beyond $1+\alpha$ Moments", arXiv:2311.12784, https://arxiv.org/abs/2311.12784. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12784.PairConstruction
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Partner Mean-Shift and Instance Error Bounds for Neighborhood Containment

Formalization of Appendix E (`\label{app:proof_lem_MoMopt}`, `arXiv-main.tex:1081-1364`) from
Dang–Lee–Song–Valiant (`arXiv:2311.12784`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* `caseOnePartner_mean_shift_le` (`\label{lem:q-shift-upper-bound-large-case}`, `L1094-1103`),
  `caseTwoPartner_mean_shift_le`, `caseTwoPartner_mean_shift_le_quarter_radius`
  (`\label{lem:q-shift-upper-bound-small-case}`, `L1105-1122`), and
  `indistinguishablePartner_mean_shift_le`: upper bounds on `|μ_q - μ_p|`.
* `q_one_interval_vs_true_interval_subset`, `q_one_interval_vs_true_interval_not_subset`, and
  `tq`-parametric variants (`\label{lem:q-one-interval-vs-true-interval}`, `L1137-1182`).
* `normalizedSkewMeasure_outside_integral_le`, `caseTwoPartner_outside_integral_le`
  (`\label{lem:q-mean-shift-outside-sigma-bound}`, `L1185-1218`), and
  `caseOnePartner_outside_integral_le` (`\label{lem:q-mean-shift-outside-mean-bound}`,
  `L1220-1236`): exterior tail integral bounds outside `[-1, 1]`.
* `q_mean_shift_bound_unit` and `q_mean_shift_bound` (`\label{lem:q-mean-shift-bound}`,
  `L1238-1276`): upper bound `|μ_q - μ_{q^*_{n/3}}| ≤ 50 ε_{n,δ}(p)`.
* `sigma_q_star_bound_eight` and `sigma_q_star_bound` (`\label{lem:sigma-q-star-bound}`,
  `L1278-1349`): upper bounds on `σ_{q^*_{n/3}}`.
* `realErrorFn_div_three_indistinguishablePartner_le` and
  `errorFn_div_three_indistinguishablePartner_le` (`L1353-1363`): partner instance error bound
  `ε_{n/3,δ}(q) ≤ 100 ε_{n,δ}(p)`.
-/

public section

namespace Papers.arxiv_2311_12784

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private theorem measureReal_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ] (s : Set ℝ) :
    μ.real s ≤ 1 := (measureReal_mono (subset_univ s)).trans_eq probReal_univ

/-! ### 1. Upper Bounding `|μ_q - μ_p|` -/

/-- Mean-shift upper bounds for the Case 1 partner distribution against both a quarter of the
trimming radius and a quarter of the instance error function. -/
theorem caseOnePartner_mean_shift_le {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (ht : stdTrimLevel n δ ∈ Ioo 0 1) :
    |distMean (caseOnePartner p n δ) - distMean p| ≤ trimmingRadius p (stdTrimLevel n δ) / 4 ∧
      |distMean (caseOnePartner p n δ) - distMean p| ≤ (1 / 4 : ℝ) * errorFn n δ p := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  rw [distMean_caseOnePartner_sub hp.integrable_id n δ]
  have hrad : |distMean (stdTrimmed n δ p) - distMean p| ≤
      trimmingRadius p (stdTrimLevel n δ) := by
    rw [stdTrimmed_def]; exact distMean_trimmedDist_sub_le_trimmingRadius ht
  have herr : |distMean (stdTrimmed n δ p) - distMean p| ≤ errorFn n δ p := by
    rw [errorFn_def, abs_sub_comm]
    linarith [mul_nonneg (distStdDev_nonneg (stdTrimmed n δ p))
      (Real.sqrt_nonneg (4.5 * Real.log (1 / δ) / (n : ℝ)))]
  exact ⟨by linarith, by linarith⟩

/-- Mean-shift upper bounds for the Case 2 partner distribution against the target multiple of
the trimmed standard deviation term and against the instance error function. -/
theorem caseTwoPartner_mean_shift_le {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht_le : stdTrimLevel n δ ≤ 1 / 2) (htgt : target ∈ Ioc 0 (1 / 3)) :
    |distMean (caseTwoPartner p n δ target) - distMean p| ≤
        target * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) ∧
      |distMean (caseTwoPartner p n δ target) - distMean p| ≤ errorFn n δ p := by
  have h1 := caseTwoPartner_mean_sub_le hp hn hδ0 hδ1 ht_le htgt.1 (by linarith [htgt.2])
  refine ⟨h1, h1.trans ?_⟩
  have hlog : 0 ≤ Real.log (1 / δ) := (Real.log_pos (one_lt_one_div hδ0 hδ1)).le
  have hsq : Real.sqrt (Real.log (1 / δ) / (n : ℝ)) ≤
      Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  have hsd := distStdDev_nonneg (stdTrimmed n δ p)
  have hmul : target * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) ≤
      distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) := by
    calc target * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ))
        ≤ 1 * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith [htgt.2]) hsd) (Real.sqrt_nonneg _)
      _ = distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) := by ring
      _ ≤ distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq hsd
  rw [errorFn_def]; linarith [abs_nonneg (distMean p - distMean (stdTrimmed n δ p))]

/-- When `log (1 / δ) / n ≤ 9 / 16`, the Case 2 partner mean shift is at most one quarter of the
trimming radius. -/
theorem caseTwoPartner_mean_shift_le_quarter_radius {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 9 / 16)
    (htgt : target ∈ Ioc 0 (1 / 3)) :
    |distMean (caseTwoPartner p n δ target) - distMean p| ≤
      trimmingRadius p (stdTrimLevel n δ) / 4 := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have ht_le : stdTrimLevel n δ ≤ 1 / 2 := by rw [stdTrimLevel_def, mul_div_assoc]; linarith
  have ht : stdTrimLevel n δ ∈ Ioo 0 1 := ⟨stdTrimLevel_pos hn hδ0 hδ1, by linarith⟩
  have h1 := (caseTwoPartner_mean_shift_le hp hn hδ0 hδ1 ht_le htgt).1
  have hsd : distStdDev (stdTrimmed n δ p) ≤ trimmingRadius p (stdTrimLevel n δ) := by
    rw [stdTrimmed_def]; exact distStdDev_trimmedDist_le_trimmingRadius ht
  have hsq : Real.sqrt (Real.log (1 / δ) / (n : ℝ)) ≤ 3 / 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hr0 := trimmingRadius_nonneg p (stdTrimLevel n δ)
  exact (h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul htgt.2 hsd (distStdDev_nonneg _) (by norm_num)) (Real.sqrt_nonneg _))).trans
    ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring))

/-- Combined mean-shift upper bounds for `indistinguishablePartner`: bounded by `errorFn n δ p`
and, when `log (1 / δ) / n ≤ 9 / 16`, by `trimmingRadius p (stdTrimLevel n δ) / 4`. -/
theorem indistinguishablePartner_mean_shift_le {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 9 / 16) (htgt : target ∈ Ioc 0 (1 / 3)) :
    |distMean (indistinguishablePartner p n δ target) - distMean p| ≤
        trimmingRadius p (stdTrimLevel n δ) / 4 ∧
      |distMean (indistinguishablePartner p n δ target) - distMean p| ≤ errorFn n δ p := by
  have ht_le : stdTrimLevel n δ ≤ 1 / 2 := by rw [stdTrimLevel_def, mul_div_assoc]; linarith
  have ht : stdTrimLevel n δ ∈ Ioo 0 1 := ⟨stdTrimLevel_pos hn hδ0 hδ1, by linarith⟩
  rw [indistinguishablePartner_def]; split_ifs
  · obtain ⟨h1, h2⟩ := caseOnePartner_mean_shift_le hp ht
    exact ⟨h1, h2.trans (by linarith [errorFn_nonneg n δ p])⟩
  · exact ⟨caseTwoPartner_mean_shift_le_quarter_radius hp hn hδ0 hδ1 hld htgt,
      (caseTwoPartner_mean_shift_le hp hn hδ0 hδ1 ht_le htgt).2⟩

/-! ### 2. Interval Comparison -/

private theorem real_le_two_mul_of_le_two_smul {p q : Measure ℝ} [IsFiniteMeasure p]
    (hq : q ≤ ENNReal.ofReal 2 • p) (s : Set ℝ) : q.real s ≤ 2 * p.real s := by
  have hfin : (ENNReal.ofReal 2 • p) s ≠ ⊤ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top p s)
  have hle := ENNReal.toReal_mono hfin (hq s)
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hle
  rwa [measureReal_def, measureReal_def]
private theorem setIntegral_nonneg_le_two_mul {p q : Measure ℝ}
    (hq : q ≤ ENNReal.ofReal 2 • p) {s : Set ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f s p)
    (hnn : ∀ x, 0 ≤ f x) : ∫ x in s, f x ∂q ≤ 2 * ∫ x in s, f x ∂p := by
  have hr : q.restrict s ≤ (ENNReal.ofReal 2 • p).restrict s :=
    Measure.restrict_mono subset_rfl hq
  have hint : Integrable f ((ENNReal.ofReal 2 • p).restrict s) := by
    rw [Measure.restrict_smul]; exact hf.smul_measure ENNReal.ofReal_ne_top
  refine (integral_mono_measure hr (Filter.Eventually.of_forall hnn) hint).trans_eq ?_
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul]
private theorem integrableOn_sq_Icc (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2) (Icc a b) μ := by
  refine IntegrableOn.of_bound (measure_lt_top μ _) (by fun_prop) ((max |a| |b|) ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_sq]
  have hle : |x| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
      by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
  exact (sq_abs x).symm.trans_le (pow_le_pow_left₀ (abs_nonneg x) hle 2)
private theorem setIntegral_sq_trimmedInterval {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∫ x in trimmedInterval p t, x ^ 2 ∂p =
      (1 - t) * (distStdDev (trimmedDist p t) ^ 2 + distMean (trimmedDist p t) ^ 2) := by
  have : IsProbabilityMeasure (trimmedDist p t) := isProbabilityMeasure_trimmedDist ht
  have h1t : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
  have hv := variance_eq_sub (memLp_id_trimmedDist p t)
  simp only [Pi.pow_apply, id_eq] at hv
  have hsq : ∫ x, x ^ 2 ∂trimmedDist p t =
      distStdDev (trimmedDist p t) ^ 2 + distMean (trimmedDist p t) ^ 2 := by
    rw [distStdDev_sq, distMean_def]; linarith
  have h := integral_trimmedDist (p := p) ht (fun x : ℝ ↦ x ^ 2)
  rw [hsq, smul_eq_mul] at h
  calc ∫ x in trimmedInterval p t, x ^ 2 ∂p
      = (1 - t) * ((1 - t)⁻¹ * ∫ x in trimmedInterval p t, x ^ 2 ∂p) := by
        rw [← mul_assoc, mul_inv_cancel₀ h1t, one_mul]
    _ = (1 - t) * (distStdDev (trimmedDist p t) ^ 2 + distMean (trimmedDist p t) ^ 2) := by
        rw [← h]
private theorem setIntegral_abs_le_of_sq {q : Measure ℝ} [IsFiniteMeasure q] {s : Set ℝ}
    (hs : MeasurableSet s) (hq1 : IntegrableOn (fun x : ℝ ↦ |x|) s q)
    (hq2 : IntegrableOn (fun x : ℝ ↦ x ^ 2) s q) {B M : ℝ} (hB : 0 < B) (hM : 0 < M)
    (hsq : ∫ x in s, x ^ 2 ∂q ≤ B ^ 2) (hmass : q.real s ≤ M ^ 2) :
    ∫ x in s, |x| ∂q ≤ B * M := by
  set c := B / M; have hc : 0 < c := div_pos hB hM
  have hpt : ∀ x ∈ s, |x| ≤ (2 * c)⁻¹ * x ^ 2 + c / 2 := fun x _ ↦ by
    rw [inv_mul_eq_div, div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|x| - c), sq_abs x]
  have hrhs : IntegrableOn (fun x : ℝ ↦ (2 * c)⁻¹ * x ^ 2 + c / 2) s q :=
    (hq2.const_mul _).add (integrableOn_const (hs := measure_ne_top q s))
  calc ∫ x in s, |x| ∂q
      ≤ ∫ x in s, ((2 * c)⁻¹ * x ^ 2 + c / 2) ∂q := setIntegral_mono_on hq1 hrhs hs hpt
    _ = (2 * c)⁻¹ * (∫ x in s, x ^ 2 ∂q) + q.real s * (c / 2) := by
        rw [integral_add (hq2.const_mul _) (integrableOn_const (hs := measure_ne_top q s)),
          integral_const_mul, setIntegral_const, smul_eq_mul]
    _ ≤ (2 * c)⁻¹ * B ^ 2 + M ^ 2 * (c / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity))
          (mul_le_mul_of_nonneg_right hmass (by positivity))
    _ = B * M := by dsimp [c]; field_simp [hB.ne', hM.ne']; ring

/-- General `tq`-parametric interval comparison when `[μ_q - r_q, μ_q + r_q] ⊆ [-1, 1]`. -/
theorem q_one_interval_vs_true_interval_subset_of_tq {p q : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) (hμ : distMean p = 0) {n : ℕ} {δ tq : ℝ}
    (hr : trimmingRadius p (stdTrimLevel n δ) = 1) (hq : IsAtomlessFiniteMeanDist q)
    (hq_dom : q ≤ ENNReal.ofReal 2 • p) (ht : stdTrimLevel n δ ∈ Ioo 0 1) (htq : tq ∈ Ioo 0 1)
    (hsub : Icc (distMean q - trimmingRadius q tq) (distMean q + trimmingRadius q tq) ⊆
      Icc (-1) 1) :
    |(∫ x in Icc (-1) 1, (x - distMean q) ∂q) -
        (∫ x in Icc (distMean q - trimmingRadius q tq) (distMean q + trimmingRadius q tq),
          (x - distMean q) ∂q)| ≤
      |distMean p - distMean q| +
        (distStdDev (stdTrimmed n δ p) + |distMean p - distMean (stdTrimmed n δ p)|) *
          Real.sqrt (2 * tq) := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have := hq.isProbabilityMeasure; have := hq.nullSingletonClass
  set t := stdTrimLevel n δ; set rq := trimmingRadius q tq
  set Iq := Icc (distMean q - rq) (distMean q + rq); set S := Icc (-1) 1 \ Iq
  have hS_meas : MeasurableSet S := measurableSet_Icc.diff measurableSet_Icc
  have hq_x : Integrable (fun x : ℝ ↦ x) q := hq.integrable_id
  have hfg : Integrable (fun x : ℝ ↦ x - distMean q) q := hq_x.sub (integrable_const _)
  have hdiff : (∫ x in Icc (-1) 1, (x - distMean q) ∂q) - (∫ x in Iq, (x - distMean q) ∂q) =
      ∫ x in S, (x - distMean q) ∂q := by
    rw [← union_sdiff_cancel hsub,
      setIntegral_union disjoint_sdiff_self_right hS_meas hfg.integrableOn hfg.integrableOn]
    ring
  rw [hdiff]
  have hsplit : (∫ x in S, (x - distMean q) ∂q) =
      (∫ x in S, (distMean p - distMean q) ∂q) + ∫ x in S, (x - distMean p) ∂q := by
    rw [setIntegral_congr_fun hS_meas fun x _ ↦
      show x - distMean q = (distMean p - distMean q) + (x - distMean p) by ring]
    exact integral_add (integrableOn_const (hs := measure_ne_top q S))
      (hq_x.sub (integrable_const _)).integrableOn
  have hterm1 : |∫ x in S, (distMean p - distMean q) ∂q| ≤ |distMean p - distMean q| := by
    rw [setIntegral_const, smul_eq_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) (measureReal_le_one S)
  have hmass : q.real S ≤ (Real.sqrt tq) ^ 2 := by
    rw [Real.sq_sqrt htq.1.le, ← measureReal_compl_trimmedInterval (p := q) htq,
      trimmedInterval_def]
    exact measureReal_mono fun _ hx ↦ hx.2
  have hIp_eq : trimmedInterval p t = Icc (-1) 1 := by
    rw [trimmedInterval_def, hμ, hr, zero_sub, zero_add]
  set σ := distStdDev (stdTrimmed n δ p)
  set Δ := |distMean p - distMean (stdTrimmed n δ p)|
  have hσ_pos : 0 < σ := by dsimp [σ]; rw [stdTrimmed_def]; exact distStdDev_pos_trimmedDist ht
  have hB_pos : 0 < Real.sqrt 2 * (σ + Δ) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (by linarith [abs_nonneg (distMean p - distMean (stdTrimmed n δ p))])
  have hsq_S : ∫ x in S, x ^ 2 ∂q ≤ (Real.sqrt 2 * (σ + Δ)) ^ 2 := by
    have h1 : ∫ x in S, x ^ 2 ∂q ≤ ∫ x in Icc (-1) 1, x ^ 2 ∂q :=
      setIntegral_mono_set (integrableOn_sq_Icc q (-1) 1)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hx ↦ hx.1)
    have h2 : ∫ x in Icc (-1) 1, x ^ 2 ∂q ≤ 2 * ∫ x in Icc (-1) 1, x ^ 2 ∂p :=
      setIntegral_nonneg_le_two_mul hq_dom (integrableOn_sq_Icc p (-1) 1) fun _ ↦ sq_nonneg _
    have h3 : ∫ x in Icc (-1) 1, x ^ 2 ∂p ≤ (σ + Δ) ^ 2 := by
      rw [← hIp_eq, setIntegral_sq_trimmedInterval ht, ← stdTrimmed_def]
      have hΔ : distMean (stdTrimmed n δ p) ^ 2 = Δ ^ 2 := by
        dsimp [Δ]; rw [hμ, zero_sub, abs_neg, sq_abs]
      rw [hΔ]
      have h1t_le : (1 - t) * (σ ^ 2 + Δ ^ 2) ≤ 1 * (σ ^ 2 + Δ ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith [ht.1]) (by positivity)
      nlinarith [mul_nonneg hσ_pos.le (abs_nonneg (distMean p - distMean (stdTrimmed n δ p)))]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  have hterm2 : |∫ x in S, (x - distMean p) ∂q| ≤ (σ + Δ) * Real.sqrt (2 * tq) := by
    rw [hμ]; simp only [sub_zero]
    refine abs_integral_le_integral_abs.trans ((setIntegral_abs_le_of_sq hS_meas
      hq_x.abs.integrableOn ((integrableOn_sq_Icc q (-1) 1).mono_set sdiff_subset)
      hB_pos (Real.sqrt_pos.mpr htq.1) hsq_S hmass).trans_eq ?_)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- First bullet of the interval comparison lemma at `realTrimLevel ((n : ℝ) / 3) δ`: when
`[μ_q - r_q, μ_q + r_q] ⊆ [-1, 1]`, the centered integral difference is bounded by
`|μ_p - μ_q| + √(3 / 5) * (σ_{p^*} + |μ_p - μ_{p^*}|) * √(4.5 log (1 / δ) / n)`. -/
theorem q_one_interval_vs_true_interval_subset {p q : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) (hμ : distMean p = 0) {n : ℕ} {δ : ℝ}
    (hr : trimmingRadius p (stdTrimLevel n δ) = 1) (hq : IsAtomlessFiniteMeanDist q)
    (hq_dom : q ≤ ENNReal.ofReal 2 • p) (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45)
    (hsub : Icc (distMean q - trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ))
        (distMean q + trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ)) ⊆ Icc (-1) 1) :
    |(∫ x in Icc (-1) 1, (x - distMean q) ∂q) -
        (∫ x in Icc (distMean q - trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ))
          (distMean q + trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ)),
          (x - distMean q) ∂q)| ≤
      |distMean p - distMean q| +
        Real.sqrt (3 / 5) *
          (distStdDev (stdTrimmed n δ p) + |distMean p - distMean (stdTrimmed n δ p)|) *
          Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) := by
  have ht : stdTrimLevel n δ ∈ Ioo 0 1 :=
    ⟨stdTrimLevel_pos hn hδ0 hδ1, by rw [stdTrimLevel_def, mul_div_assoc]; linarith⟩
  have htq : realTrimLevel ((n : ℝ) / 3) δ ∈ Ioo 0 1 :=
    ⟨realTrimLevel_pos (by positivity) hδ0 hδ1,
      by rw [realTrimLevel_div_three, mul_div_assoc]; linarith⟩
  refine (q_one_interval_vs_true_interval_subset_of_tq hp hμ hr hq hq_dom ht htq hsub).trans_eq ?_
  have heq : 2 * realTrimLevel ((n : ℝ) / 3) δ =
      (3 / 5 : ℝ) * (4.5 * Real.log (1 / δ) / (n : ℝ)) := by rw [realTrimLevel_div_three]; ring
  rw [heq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 5)]; ring

private theorem trimmed_diff_mass_ge {p q : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {t tq : ℝ} (hr : trimmingRadius p t = 1)
    (hq : IsAtomlessFiniteMeanDist q) (hq_dom : q ≤ ENNReal.ofReal 2 • p)
    (ht : t ∈ Ioo 0 1) (htq : tq ∈ Ioo 0 1) (htq_ge : 3 * t ≤ tq) :
    t / 2 ≤ p.real (Icc (-1) 1 \
        Icc (distMean q - trimmingRadius q tq) (distMean q + trimmingRadius q tq)) ∧
      (Icc (-1) 1 \
        Icc (distMean q - trimmingRadius q tq) (distMean q + trimmingRadius q tq)).Nonempty := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have := hq.isProbabilityMeasure; have := hq.nullSingletonClass
  set Iq := Icc (distMean q - trimmingRadius q tq) (distMean q + trimmingRadius q tq)
  set S := Icc (-1) 1 \ Iq
  have hIp : trimmedInterval p t = Icc (-1) 1 := by
    rw [trimmedInterval_def, hμ, hr, zero_sub, zero_add]
  have hcov : Iqᶜ ⊆ (Icc (-1) 1)ᶜ ∪ S := fun x hx ↦
    if hx1 : x ∈ Icc (-1 : ℝ) 1 then Or.inr ⟨hx1, hx⟩ else Or.inl hx1
  have hq_Iq : q.real Iqᶜ = tq := by
    dsimp [Iq]; rw [← trimmedInterval_def, measureReal_compl_trimmedInterval htq]
  have hq_compl : tq ≤ q.real (Icc (-1) 1)ᶜ + q.real S :=
    hq_Iq.symm.trans_le ((measureReal_mono hcov).trans (measureReal_union_le _ _))
  have hq_out : q.real (Icc (-1) 1)ᶜ ≤ 2 * t :=
    (real_le_two_mul_of_le_two_smul hq_dom _).trans_eq
      (by rw [← hIp, measureReal_compl_trimmedInterval ht])
  have hp_S : t / 2 ≤ p.real S := by
    have := real_le_two_mul_of_le_two_smul hq_dom S; linarith
  refine ⟨hp_S, ?_⟩
  by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hp_S
  linarith [ht.1]
private theorem right_overflow_bounds {p q : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {t tq : ℝ} (hr : trimmingRadius p t = 1)
    (hq : IsAtomlessFiniteMeanDist q) (hq_dom : q ≤ ENNReal.ofReal 2 • p)
    (ht : t ∈ Ioo 0 1) (htq : tq ∈ Ioo 0 1) (htq_ge : 3 * t ≤ tq)
    (hμq_hi : distMean q ≤ 1 / 4) (hover : 1 < distMean q + trimmingRadius q tq) :
    -1 < distMean q - trimmingRadius q tq ∧ trimmingRadius q tq < 5 / 4 ∧
      (1 / 8 : ℝ) * t ≤ distStdDev (trimmedDist p t) ^ 2 + distMean (trimmedDist p t) ^ 2 := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  set rq := trimmingRadius q tq
  set Iq := Icc (distMean q - rq) (distMean q + rq); set S := Icc (-1) 1 \ Iq
  obtain ⟨hp_S, ⟨x₀, hx₀⟩⟩ := trimmed_diff_mass_ge hp hμ hr hq hq_dom ht htq htq_ge
  have hleft : -1 < distMean q - rq := by
    by_contra hle; push Not at hle; exact hx₀.2 ⟨hle.trans hx₀.1.1, hx₀.1.2.trans hover.le⟩
  have hS_meas : MeasurableSet S := measurableSet_Icc.diff measurableSet_Icc
  have hIp : trimmedInterval p t = Icc (-1) 1 := by
    rw [trimmedInterval_def, hμ, hr, zero_sub, zero_add]
  have hpt : ∀ x ∈ S, (1 / 4 : ℝ) ≤ x ^ 2 := fun x hx ↦ by
    have hlt : x < distMean q - rq := by
      by_contra hge; push Not at hge; exact hx.2 ⟨hge, hx.1.2.trans hover.le⟩
    nlinarith
  have hsq_p := integrableOn_sq_Icc p (-1) 1
  have hint_S : (1 / 4 : ℝ) * p.real S ≤ ∫ x in S, x ^ 2 ∂p := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top p S))
      (hsq_p.mono_set sdiff_subset) hS_meas hpt
  have hint_Ip : ∫ x in S, x ^ 2 ∂p ≤ ∫ x in Icc (-1) 1, x ^ 2 ∂p :=
    setIntegral_mono_set hsq_p (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hx ↦ hx.1)
  have hsec := setIntegral_sq_trimmedInterval (p := p) ht; rw [hIp] at hsec
  have h1t_le : (1 - t) * (distStdDev (trimmedDist p t) ^ 2 + distMean (trimmedDist p t) ^ 2) ≤
      1 * (distStdDev (trimmedDist p t) ^ 2 + distMean (trimmedDist p t) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith [ht.1]) (by positivity)
  exact ⟨hleft, by linarith, by linarith⟩
private theorem not_subset_bound_nonneg {p q : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {n : ℕ} {δ tq : ℝ} (hr : trimmingRadius p (stdTrimLevel n δ) = 1)
    (hq : IsAtomlessFiniteMeanDist q) (hq_dom : q ≤ ENNReal.ofReal 2 • p)
    (hμq0 : 0 ≤ distMean q) (hμq1 : distMean q ≤ 1 / 4)
    (ht : stdTrimLevel n δ ∈ Ioo 0 1) (htq : tq ∈ Ioo 0 1) (htq_ge : 3 * stdTrimLevel n δ ≤ tq)
    (hnotsub : ¬ (Icc (distMean q - trimmingRadius q tq) (distMean q + trimmingRadius q tq) ⊆
      Icc (-1) 1)) :
    |(∫ x in Icc (-1) 1, (x - distMean q) ∂q) -
        (∫ x in Icc (distMean q - trimmingRadius q tq) (distMean q + trimmingRadius q tq),
          (x - distMean q) ∂q)| ≤
      (5 / 4 : ℝ) * (tq + 2 * stdTrimLevel n δ) ∧
      (1 / 8 : ℝ) * stdTrimLevel n δ ≤
        distStdDev (stdTrimmed n δ p) ^ 2 + distMean (stdTrimmed n δ p) ^ 2 := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have := hq.isProbabilityMeasure; have := hq.nullSingletonClass
  set t := stdTrimLevel n δ; set rq := trimmingRadius q tq
  set Iq := Icc (distMean q - rq) (distMean q + rq)
  have hover : 1 < distMean q + rq := by
    by_contra hle; push Not at hle
    have : distMean q - rq < -1 := by
      by_contra hge; push Not at hge; exact hnotsub fun _ hx ↦ ⟨hge.trans hx.1, hx.2.trans hle⟩
    linarith
  obtain ⟨hleft, hrq_hi, hM2⟩ :=
    right_overflow_bounds hp hμ hr hq hq_dom ht htq htq_ge hμq1 hover
  rw [← stdTrimmed_def] at hM2
  set A := Icc (-1) 1 ∩ Iq; set S := Icc (-1) 1 \ Iq; set T := Iq \ Icc (-1) 1
  have hq_x : Integrable (fun x : ℝ ↦ x) q := hq.integrable_id
  have hfg : Integrable (fun x : ℝ ↦ x - distMean q) q := hq_x.sub (integrable_const _)
  have hS_meas : MeasurableSet S := measurableSet_Icc.diff measurableSet_Icc
  have hT_meas : MeasurableSet T := measurableSet_Icc.diff measurableSet_Icc
  have hu2 : A ∪ T = Iq := by
    change (Icc (-1) 1 ∩ Iq) ∪ T = Iq; rw [inter_comm]; exact inter_union_sdiff _ _
  have hd1 : Disjoint A S := disjoint_sdiff_self_right.mono_left inter_subset_right
  have hd2 : Disjoint A T := disjoint_sdiff_self_right.mono_left inter_subset_left
  have hi1 : (∫ x in Icc (-1) 1, (x - distMean q) ∂q) =
      (∫ x in A, (x - distMean q) ∂q) + ∫ x in S, (x - distMean q) ∂q := by
    rw [← inter_union_sdiff (Icc (-1) 1) Iq]
    exact setIntegral_union hd1 hS_meas hfg.integrableOn hfg.integrableOn
  have hi2 : (∫ x in Iq, (x - distMean q) ∂q) =
      (∫ x in A, (x - distMean q) ∂q) + ∫ x in T, (x - distMean q) ∂q := by
    rw [← hu2]; exact setIntegral_union hd2 hT_meas hfg.integrableOn hfg.integrableOn
  have hdiff : (∫ x in Icc (-1) 1, (x - distMean q) ∂q) - (∫ x in Iq, (x - distMean q) ∂q) =
      (∫ x in S, (x - distMean q) ∂q) - ∫ x in T, (x - distMean q) ∂q := by linarith
  have hIp_eq : trimmedInterval p t = Icc (-1) 1 := by
    rw [trimmedInterval_def, hμ, hr, zero_sub, zero_add]
  have hS_bd : |∫ x in S, (x - distMean q) ∂q| ≤ (5 / 4 : ℝ) * tq := by
    have hpt : ∀ x ∈ S, |x - distMean q| ≤ 5 / 4 := fun _ hx ↦
      abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    have hm : q.real S ≤ tq := by
      rw [← measureReal_compl_trimmedInterval (p := q) htq, trimmedInterval_def]
      exact measureReal_mono fun _ (hx : _ ∈ S) ↦ hx.2
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hfg.abs.integrableOn
      (integrableOn_const (hs := measure_ne_top q S)) hS_meas hpt).trans ?_)
    rw [setIntegral_const, smul_eq_mul, mul_comm]; gcongr
  have hT_bd : |∫ x in T, (x - distMean q) ∂q| ≤ (5 / 4 : ℝ) * (2 * t) := by
    have hpt : ∀ x ∈ T, |x - distMean q| ≤ 5 / 4 := fun _ hx ↦
      abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    have hsubT : T ⊆ (Icc (-1) 1)ᶜ := fun _ hx ↦ hx.2
    have hm : q.real T ≤ 2 * t := (measureReal_mono hsubT).trans
      ((real_le_two_mul_of_le_two_smul hq_dom _).trans_eq
        (by rw [← hIp_eq, measureReal_compl_trimmedInterval ht]))
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hfg.abs.integrableOn
      (integrableOn_const (hs := measure_ne_top q T)) hT_meas hpt).trans ?_)
    rw [setIntegral_const, smul_eq_mul, mul_comm]; gcongr
  refine ⟨?_, hM2⟩
  rw [hdiff]; linarith [abs_sub (∫ x in S, (x - distMean q) ∂q) (∫ x in T, (x - distMean q) ∂q)]
private theorem setIntegral_Icc_sub_distMean_map_neg (q : Measure ℝ) (a b : ℝ) :
    (∫ y in Icc a b, (y - distMean (q.map (- ·))) ∂q.map (- ·)) =
      -∫ x in Icc (-b) (-a), (x - distMean q) ∂q := by
  rw [setIntegral_map measurableSet_Icc (by fun_prop) measurable_neg.aemeasurable,
    distMean_map_neg]
  have hpre : (- ·) ⁻¹' Icc a b = Icc (-b) (-a) := by
    ext x; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hpre, ← integral_neg]; exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
private theorem neg_unit_setup {p q : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {t : ℝ} (hr : trimmingRadius p t = 1)
    (hq : IsAtomlessFiniteMeanDist q) (hq_dom : q ≤ ENNReal.ofReal 2 • p)
    (hμq : |distMean q| ≤ 1 / 4) (hneg : distMean q ≤ 0) :
    IsAtomlessFiniteMeanDist (p.map (- ·)) ∧ distMean (p.map (- ·)) = 0 ∧
      trimmingRadius (p.map (- ·)) t = 1 ∧ IsAtomlessFiniteMeanDist (q.map (- ·)) ∧
      q.map (- ·) ≤ ENNReal.ofReal 2 • p.map (- ·) ∧
      0 ≤ distMean (q.map (- ·)) ∧ distMean (q.map (- ·)) ≤ 1 / 4 := by
  have hdom' : q.map (- ·) ≤ ENNReal.ofReal 2 • p.map (- ·) := by
    have hm := Measure.map_mono hq_dom measurable_neg
    rwa [Measure.map_smul _ measurable_neg.aemeasurable] at hm
  exact ⟨isAtomlessFiniteMeanDist_map_neg hp, by rw [distMean_map_neg, hμ, neg_zero],
    by rw [trimmingRadius_map_neg, hr], isAtomlessFiniteMeanDist_map_neg hq, hdom',
    by rw [distMean_map_neg]; linarith, by rw [distMean_map_neg]; linarith [(abs_le.mp hμq).1]⟩

/-- General `tq`-parametric interval comparison when `[μ_q - r_q, μ_q + r_q]` is not contained
in `[-1, 1]`. -/
theorem q_one_interval_vs_true_interval_not_subset_of_tq {p q : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) (hμ : distMean p = 0) {n : ℕ} {δ tq : ℝ}
    (hr : trimmingRadius p (stdTrimLevel n δ) = 1) (hq : IsAtomlessFiniteMeanDist q)
    (hq_dom : q ≤ ENNReal.ofReal 2 • p) (hμq : |distMean q| ≤ 1 / 4)
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45)
    (htq_ge : 3 * stdTrimLevel n δ ≤ tq) (htq_le : tq ≤ (10 / 3 : ℝ) * stdTrimLevel n δ)
    (hnotsub : ¬ (Icc (distMean q - trimmingRadius q tq) (distMean q + trimmingRadius q tq) ⊆
      Icc (-1) 1)) :
    |(∫ x in Icc (-1) 1, (x - distMean q) ∂q) -
        (∫ x in Icc (distMean q - trimmingRadius q tq) (distMean q + trimmingRadius q tq),
          (x - distMean q) ∂q)| ≤
      (5 / 4 : ℝ) * (tq + 2 * stdTrimLevel n δ) ∧
      Real.log (1 / δ) / (n : ℝ) ≤ 2 * errorFn n δ p ∧
      |(∫ x in Icc (-1) 1, (x - distMean q) ∂q) -
          (∫ x in Icc (distMean q - trimmingRadius q tq) (distMean q + trimmingRadius q tq),
            (x - distMean q) ∂q)| ≤
        7 * errorFn n δ p := by
  have ht_100 : stdTrimLevel n δ ≤ 1 / 100 := by rw [stdTrimLevel_def, mul_div_assoc]; linarith
  have ht : stdTrimLevel n δ ∈ Ioo 0 1 := ⟨stdTrimLevel_pos hn hδ0 hδ1, by linarith⟩
  have htq : tq ∈ Ioo 0 1 := ⟨by linarith [ht.1], by linarith⟩
  have hcore : |(∫ x in Icc (-1) 1, (x - distMean q) ∂q) -
        (∫ x in Icc (distMean q - trimmingRadius q tq) (distMean q + trimmingRadius q tq),
          (x - distMean q) ∂q)| ≤
      (5 / 4 : ℝ) * (tq + 2 * stdTrimLevel n δ) ∧
      (1 / 8 : ℝ) * stdTrimLevel n δ ≤
        distStdDev (stdTrimmed n δ p) ^ 2 + distMean (stdTrimmed n δ p) ^ 2 := by
    rcases le_total 0 (distMean q) with hnn | hneg
    · exact not_subset_bound_nonneg hp hμ hr hq hq_dom hnn (abs_le.mp hμq).2
        ht htq htq_ge hnotsub
    · obtain ⟨hp', hμ', hr', hq', hdom', hμq0', hμq1'⟩ :=
        neg_unit_setup hp hμ hr hq hq_dom hμq hneg
      have hnotsub' : ¬ (Icc (distMean (q.map (- ·)) - trimmingRadius (q.map (- ·)) tq)
          (distMean (q.map (- ·)) + trimmingRadius (q.map (- ·)) tq) ⊆ Icc (-1) 1) := by
        rw [distMean_map_neg, trimmingRadius_map_neg]; intro hsub'; refine hnotsub fun x hx ↦ ?_
        have hnx := @hsub' (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        exact ⟨by linarith [hnx.2], by linarith [hnx.1]⟩
      obtain ⟨hb1, hb2⟩ := not_subset_bound_nonneg hp' hμ' hr' hq' hdom' hμq0' hμq1'
        ht htq htq_ge hnotsub'
      have hlhs : |(∫ x in Icc (-1) 1, (x - distMean (q.map (- ·))) ∂q.map (- ·)) -
          (∫ x in Icc (distMean (q.map (- ·)) - trimmingRadius (q.map (- ·)) tq)
            (distMean (q.map (- ·)) + trimmingRadius (q.map (- ·)) tq),
            (x - distMean (q.map (- ·))) ∂q.map (- ·))| =
          |(∫ x in Icc (-1) 1, (x - distMean q) ∂q) -
            (∫ x in Icc (distMean q - trimmingRadius q tq)
              (distMean q + trimmingRadius q tq), (x - distMean q) ∂q)| := by
        rw [setIntegral_Icc_sub_distMean_map_neg, setIntegral_Icc_sub_distMean_map_neg,
          distMean_map_neg, trimmingRadius_map_neg]
        have he0 : - -1 = (1 : ℝ) := by norm_num
        have he1 : -(-distMean q + trimmingRadius q tq) = distMean q - trimmingRadius q tq := by
          ring
        have he2 : -(-distMean q - trimmingRadius q tq) = distMean q + trimmingRadius q tq := by
          ring
        rw [he0, he1, he2, ← abs_neg]; congr 1; ring
      have hrhs : distStdDev (stdTrimmed n δ (p.map (- ·))) ^ 2 +
            distMean (stdTrimmed n δ (p.map (- ·))) ^ 2 =
          distStdDev (stdTrimmed n δ p) ^ 2 + distMean (stdTrimmed n δ p) ^ 2 := by
        rw [stdTrimmed_def, trimmedDist_map_neg, distStdDev_map_neg, distMean_map_neg, neg_sq,
          ← stdTrimmed_def]
      exact ⟨hlhs ▸ hb1, hrhs ▸ hb2⟩
  obtain ⟨hb1, hb2⟩ := hcore
  have herr_lo : Real.log (1 / δ) / (n : ℝ) ≤ 2 * errorFn n δ p := by
    set ld_n := Real.log (1 / δ) / (n : ℝ)
    have hld_pos : 0 < ld_n :=
      div_pos (Real.log_pos (one_lt_one_div hδ0 hδ1)) (Nat.cast_pos.mpr hn)
    set u := Real.sqrt (4.5 * ld_n)
    have hu_le : u ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hu_sq : u ^ 2 = (9 / 2 : ℝ) * ld_n := by
      dsimp [u]; rw [Real.sq_sqrt (by positivity)]; ring
    set σ := distStdDev (stdTrimmed n δ p)
    set m := |distMean p - distMean (stdTrimmed n δ p)|
    have hsum_sq : (9 / 160 : ℝ) * ld_n ≤ (σ + m) ^ 2 := by
      have ht_eq : stdTrimLevel n δ = (9 / 20 : ℝ) * ld_n := by
        rw [stdTrimLevel_def, mul_div_assoc]; ring
      have hm_sq : distMean (stdTrimmed n δ p) ^ 2 = m ^ 2 := by
        dsimp [m]; rw [hμ, zero_sub, abs_neg, sq_abs]
      rw [ht_eq, hm_sq] at hb2
      nlinarith [distStdDev_nonneg (stdTrimmed n δ p),
        abs_nonneg (distMean p - distMean (stdTrimmed n δ p))]
    have herr_ge : (σ + m) * u ≤ errorFn n δ p := by
      rw [errorFn_def]
      have hm_u : m * u ≤ m * 1 := mul_le_mul_of_nonneg_left hu_le (abs_nonneg _)
      dsimp [σ, m, u, ld_n] at hm_u ⊢; rw [mul_div_assoc]; linarith
    have hprod_nn : 0 ≤ (σ + m) * u :=
      mul_nonneg (add_nonneg (distStdDev_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _)
    have herr_sq : (81 / 320 : ℝ) * ld_n ^ 2 ≤ errorFn n δ p ^ 2 := by
      calc (81 / 320 : ℝ) * ld_n ^ 2
          = ((9 / 160 : ℝ) * ld_n) * u ^ 2 := by rw [hu_sq]; ring
        _ ≤ ((σ + m) * u) ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg u)
        _ ≤ errorFn n δ p ^ 2 := pow_le_pow_left₀ hprod_nn herr_ge 2
    nlinarith [errorFn_nonneg n δ p]
  refine ⟨hb1, herr_lo, ?_⟩
  have ht_eq : stdTrimLevel n δ = 0.45 * (Real.log (1 / δ) / (n : ℝ)) := by
    rw [stdTrimLevel_def, mul_div_assoc]
  linarith [errorFn_nonneg n δ p]

/-- Second bullet of the interval comparison lemma at `realTrimLevel ((n : ℝ) / 3) δ`: when
`[μ_q - r_q, μ_q + r_q]` extends outside `[-1, 1]`, the centered integral difference is at most
`2.8125 * log (1 / δ) / n`, which is in turn at most `6 * errorFn n δ p`. -/
theorem q_one_interval_vs_true_interval_not_subset {p q : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) (hμ : distMean p = 0) {n : ℕ} {δ : ℝ}
    (hr : trimmingRadius p (stdTrimLevel n δ) = 1) (hq : IsAtomlessFiniteMeanDist q)
    (hq_dom : q ≤ ENNReal.ofReal 2 • p) (hμq : |distMean q| ≤ 1 / 4)
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45)
    (hnotsub : ¬ (Icc (distMean q - trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ))
        (distMean q + trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ)) ⊆ Icc (-1) 1)) :
    |(∫ x in Icc (-1) 1, (x - distMean q) ∂q) -
        (∫ x in Icc (distMean q - trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ))
          (distMean q + trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ)),
          (x - distMean q) ∂q)| ≤
      2.8125 * Real.log (1 / δ) / (n : ℝ) ∧
      2.8125 * Real.log (1 / δ) / (n : ℝ) ≤ 6 * errorFn n δ p := by
  have htq_eq : realTrimLevel ((n : ℝ) / 3) δ = 3 * stdTrimLevel n δ := by
    rw [realTrimLevel_div_three, stdTrimLevel_def]; ring
  have hlog : 0 ≤ stdTrimLevel n δ := (stdTrimLevel_pos hn hδ0 hδ1).le
  obtain ⟨hb1, herr_lo, _⟩ := q_one_interval_vs_true_interval_not_subset_of_tq hp hμ hr hq
    hq_dom hμq hn hδ0 hδ1 hld (by linarith) (by linarith) hnotsub
  have hexact : (5 / 4 : ℝ) * (realTrimLevel ((n : ℝ) / 3) δ + 2 * stdTrimLevel n δ) =
      2.8125 * Real.log (1 / δ) / (n : ℝ) := by
    rw [realTrimLevel_div_three, stdTrimLevel_def]; ring
  exact ⟨hb1.trans_eq hexact, by rw [mul_div_assoc]; linarith [errorFn_nonneg n δ p]⟩

/-! ### 3. Exterior Tail Integral Bounds -/

private theorem clamp_mul_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    0 ≤ x * min 1 (max (-1) (a * x)) := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx (le_min zero_le_one ((mul_nonneg ha hx).trans (le_max_right (-1) _)))
  · exact mul_nonneg_of_nonpos_of_nonpos hx
      ((min_le_right _ _).trans (max_le (by norm_num) (mul_nonpos_of_nonneg_of_nonpos ha hx)))
private theorem clamp_neg_param (a x : ℝ) :
    x * min 1 (max (-1) ((-a) * x)) = -(x * min 1 (max (-1) (a * x))) := by
  rw [neg_mul]; rcases le_total (a * x) (-1) with h1 | h1
  · rw [max_eq_left h1, min_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      max_eq_right (by linarith : (-1 : ℝ) ≤ -(a * x)), min_eq_left (by linarith)]; ring
  · rcases le_total (a * x) 1 with h2 | h2
    · rw [max_eq_right h1, min_eq_right h2, max_eq_right (by linarith),
        min_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith : -(a * x) ≤ -1),
        min_eq_right (by norm_num : (-1 : ℝ) ≤ 1), max_eq_right h1, min_eq_left h2]; ring
private theorem integrable_clamp_mul {p : Measure ℝ} (hp : Integrable id p) (b : ℝ) :
    Integrable (fun x : ℝ ↦ x * min 1 (max (-1) (b * x))) p :=
  hp.mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, id_eq]
    exact mul_le_of_le_one_right (abs_nonneg x)
      (abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩))
private theorem measurable_tiltWeight_local (b : ℝ) : Measurable (tiltWeight b) := by
  rw [funext (tiltWeight_def b)]; fun_prop
private theorem isAtomlessFiniteMeanDist_normalizedSkewMeasure {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) (a : ℝ) :
    IsAtomlessFiniteMeanDist (normalizedSkewMeasure p a) := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have hle := normalizedSkewMeasure_le_two_smul p a
  exact (isAtomlessFiniteMeanDist_iff _).mpr ⟨isProbabilityMeasure_normalizedSkewMeasure p a,
    ⟨fun x ↦ le_antisymm ((hle {x}).trans (by simp [measure_singleton x])) bot_le⟩,
    (hp.integrable_id.smul_measure ENNReal.ofReal_ne_top).mono_measure hle⟩
private theorem abs_distMean_normalizedSkewMeasure_le {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) (hμ : distMean p = 0) (a : ℝ) :
    |distMean (normalizedSkewMeasure p a)| ≤ |skewFirstMomentShift p a| := by
  have := hp.isProbabilityMeasure; set q₀ := chosenSkewMeasure p a
  have hpos : 0 < q₀.real univ :=
    lt_of_lt_of_le zero_lt_one (chosenSkewMeasure_real_univ_ge_one p a)
  have h1 : distMean (normalizedSkewMeasure p a) = (q₀.real univ)⁻¹ * distMean q₀ := by
    rw [distMean_def, normalizedSkewMeasure_def, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul, ← distMean_def]
  have h2 : |distMean q₀| = |skewFirstMomentShift p a| := by
    dsimp [q₀]; rw [chosenSkewMeasure_def]; split_ifs
    · have h := distMean_skewedMeasure_sub hp.integrable_id a; rw [hμ, sub_zero] at h; rw [h]
    · have h := distMean_skewedMeasure_sub hp.integrable_id (-a)
      rw [hμ, sub_zero, skewFirstMomentShift_neg] at h; rw [h, abs_neg]
  rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hpos), h2]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ (chosenSkewMeasure_real_univ_ge_one p a))

/-- Parametric Case 2 exterior tail integral bound for `normalizedSkewMeasure p a` whenever
`a > 0` realizes the target first-moment shift. -/
theorem normalizedSkewMeasure_outside_integral_le {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) (hμ : distMean p = 0) {n : ℕ} {δ target a : ℝ}
    (hr : trimmingRadius p (stdTrimLevel n δ) = 1) (hcase : ¬ isLargeMeanShiftCase p n δ)
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht_le : stdTrimLevel n δ ≤ 1 / 2)
    (htgt : target ∈ Ioc 0 (1 / 3)) (ha : 0 < a)
    (ha_eq : skewFirstMomentShift p a =
      target * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ))) :
    |∫ x in (Icc (-1) 1)ᶜ, (x - distMean (normalizedSkewMeasure p a))
        ∂normalizedSkewMeasure p a| ≤
      5 * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  set q := normalizedSkewMeasure p a; set q₀ := chosenSkewMeasure p a
  set E := (Icc (-1 : ℝ) 1)ᶜ
  set σ := distStdDev (stdTrimmed n δ p); set s := Real.sqrt (Real.log (1 / δ) / (n : ℝ))
  have hE_meas : MeasurableSet E := measurableSet_Icc.compl
  have : IsProbabilityMeasure q := isProbabilityMeasure_normalizedSkewMeasure p a
  have hp_x : IntegrableOn (fun x : ℝ ↦ x) E p :=
    hp.integrable_id.integrableOn.congr_fun (fun _ _ ↦ rfl) hE_meas
  have hq_int : IntegrableOn (fun x : ℝ ↦ x) E q :=
    (isAtomlessFiniteMeanDist_normalizedSkewMeasure hp a).integrable_id.integrableOn.congr_fun
      (fun _ _ ↦ rfl) hE_meas
  have ht : stdTrimLevel n δ ∈ Ioo 0 1 := ⟨stdTrimLevel_pos hn hδ0 hδ1, by linarith⟩
  have hpos_mass : 0 < q₀.real univ :=
    lt_of_lt_of_le zero_lt_one (chosenSkewMeasure_real_univ_ge_one p a)
  have hinv_le : (q₀.real univ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (chosenSkewMeasure_real_univ_ge_one p a)
  have hT_nn : 0 ≤ target * σ * s :=
    mul_nonneg (mul_nonneg htgt.1.le (distStdDev_nonneg _)) (Real.sqrt_nonneg _)
  have hμq_le : |distMean q| ≤ target * σ * s :=
    (abs_distMean_normalizedSkewMeasure_le hp hμ a).trans_eq (by rw [ha_eq, abs_of_nonneg hT_nn])
  have hskew_E : ∀ b : ℝ, |b| = a → |∫ x in E, x ∂skewedMeasure p b| ≤
      |∫ x in E, x ∂p| + target * σ * s := fun b hb ↦ by
    rw [skewedMeasure_def, restrict_withDensity hE_meas,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_tiltWeight_local b).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hfun : (fun x : ℝ ↦ (ENNReal.ofReal (tiltWeight b x)).toReal • x) =
        fun x : ℝ ↦ x + x * min 1 (max (-1) (b * x)) := funext fun x ↦ by
      rw [ENNReal.toReal_ofReal (tiltWeight_nonneg b x), smul_eq_mul, tiltWeight_def]; ring
    rw [hfun, integral_add hp_x (integrable_clamp_mul hp.integrable_id b).integrableOn]
    have ha_E : |∫ x in E, x * min 1 (max (-1) (a * x)) ∂p| ≤ target * σ * s := by
      have hnn : 0 ≤ ∫ x in E, x * min 1 (max (-1) (a * x)) ∂p :=
        setIntegral_nonneg hE_meas fun x _ ↦ clamp_mul_nonneg ha.le x
      have hle_univ : ∫ x in E, x * min 1 (max (-1) (a * x)) ∂p ≤ skewFirstMomentShift p a := by
        rw [skewFirstMomentShift_def, ← setIntegral_univ (μ := p)]
        exact setIntegral_mono_set (integrable_clamp_mul hp.integrable_id a).integrableOn
          (Filter.Eventually.of_forall (clamp_mul_nonneg ha.le))
          (Filter.Eventually.of_forall fun _ _ ↦ mem_univ _)
      rw [abs_of_nonneg hnn]; exact hle_univ.trans_eq ha_eq
    have hclamp_E : |∫ x in E, x * min 1 (max (-1) (b * x)) ∂p| ≤ target * σ * s := by
      rcases eq_or_eq_neg_of_abs_eq hb with rfl | rfl
      · exact ha_E
      · simp_rw [clamp_neg_param]; rw [integral_neg, abs_neg]; exact ha_E
    exact (abs_add_le _ _).trans (add_le_add le_rfl hclamp_E)
  have hq_E : |∫ x in E, x ∂q| ≤ |∫ x in E, x ∂p| + target * σ * s := by
    have hsm : ∫ x in E, x ∂q = (q₀.real univ)⁻¹ * ∫ x in E, x ∂q₀ := by
      dsimp [q]; rw [normalizedSkewMeasure_def, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hpos_mass.le), smul_eq_mul]
    rw [hsm, abs_mul, abs_of_pos (inv_pos.mpr hpos_mass)]
    refine (mul_le_of_le_one_left (abs_nonneg _) hinv_le).trans ?_
    dsimp [q₀]; rw [chosenSkewMeasure_def]; split_ifs
    · exact hskew_E a (abs_of_pos ha)
    · exact hskew_E (-a) (by rw [abs_neg, abs_of_pos ha])
  have hp_E : |∫ x in E, x ∂p| ≤ (9 / 4 : ℝ) * σ * s := by
    have hIp : trimmedInterval p (stdTrimLevel n δ) = Icc (-1) 1 := by
      rw [trimmedInterval_def, hμ, hr, zero_sub, zero_add]
    have hid := distMean_sub_trimmedDist_eq_setIntegral hp.integrable_id ht
    rw [hIp, hμ, ← stdTrimmed_def] at hid; simp only [sub_zero] at hid
    have h1 : |∫ x in E, x ∂p| ≤ |distMean p - distMean (stdTrimmed n δ p)| := by
      dsimp [E]; rw [← hid, hμ, abs_mul]
      rw [abs_of_pos (by linarith [ht.2] : 0 < 1 - stdTrimLevel n δ)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])
    rw [isLargeMeanShiftCase_iff, not_lt] at hcase
    have hsq45 : Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) ≤ (9 / 4 : ℝ) * s := by
      dsimp [s]; rw [show (4.5 : ℝ) * Real.log (1 / δ) / (n : ℝ) =
        4.5 * (Real.log (1 / δ) / (n : ℝ)) by ring, Real.sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
    exact (h1.trans hcase).trans ((mul_le_mul_of_nonneg_left hsq45 (distStdDev_nonneg _)).trans_eq
      (by ring))
  have hconst_E : |∫ _ in E, distMean q ∂q| ≤ |distMean q| := by
    rw [setIntegral_const, smul_eq_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) (measureReal_le_one E)
  have ht_mul : target * σ * s ≤ (1 / 3 : ℝ) * (σ * s) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right htgt.2
      (mul_nonneg (distStdDev_nonneg _) (Real.sqrt_nonneg _))
  rw [integral_sub hq_int (integrableOn_const (hs := measure_ne_top q E))]
  linarith [abs_sub (∫ x in E, x ∂q) (∫ _ in E, distMean q ∂q), hq_E, hconst_E, hμq_le, hp_E,
    mul_nonneg (distStdDev_nonneg (stdTrimmed n δ p)) (Real.sqrt_nonneg
      (Real.log (1 / δ) / (n : ℝ)))]

/-- Exterior tail integral bound for `caseTwoPartner` outside `[-1, 1]` when `p` has mean zero
and unit trimming radius. -/
theorem caseTwoPartner_outside_integral_le {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {n : ℕ} {δ target : ℝ}
    (hr : trimmingRadius p (stdTrimLevel n δ) = 1) (hcase : ¬ isLargeMeanShiftCase p n δ)
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht_le : stdTrimLevel n δ ≤ 1 / 2)
    (htgt : target ∈ Ioc 0 (1 / 3)) :
    |∫ x in (Icc (-1) 1)ᶜ, (x - distMean (caseTwoPartner p n δ target))
        ∂caseTwoPartner p n δ target| ≤
      5 * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) := by
  have hcent : centeredMeasure p = p := by rw [centeredMeasure_def, hμ]; simp [sub_zero]
  have hq_eq : caseTwoPartner p n δ target =
      normalizedSkewMeasure p (skewParam p n δ target) := by
    rw [caseTwoPartner_def, hcent, hμ]; simp [add_zero]
  have ha_pos := skewParam_pos hp hn hδ0 hδ1 ht_le htgt.1 (by linarith [htgt.2])
  have ha_eq := skewParam_eq hp hn hδ0 hδ1 ht_le htgt.1 (by linarith [htgt.2])
  rw [hcent] at ha_eq; rw [hq_eq]
  exact normalizedSkewMeasure_outside_integral_le hp hμ hr hcase
    hn hδ0 hδ1 ht_le htgt ha_pos ha_eq

/-- Exterior tail integral bound for `caseOnePartner` outside `[-1, 1]` when `p` has mean zero
and unit trimming radius. -/
theorem caseOnePartner_outside_integral_le {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {n : ℕ} {δ : ℝ} (hr : trimmingRadius p (stdTrimLevel n δ) = 1)
    (ht : stdTrimLevel n δ ∈ Ioo 0 1) :
    |∫ x in (Icc (-1) 1)ᶜ, (x - distMean (caseOnePartner p n δ)) ∂caseOnePartner p n δ| ≤
      5 * |distMean (stdTrimmed n δ p) - distMean p| := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  set q := caseOnePartner p n δ; set E := (Icc (-1 : ℝ) 1)ᶜ
  have hE_meas : MeasurableSet E := measurableSet_Icc.compl
  have hIp : trimmedInterval p (stdTrimLevel n δ) = Icc (-1) 1 := by
    rw [trimmedInterval_def, hμ, hr, zero_sub, zero_add]
  have hrest_trim : (stdTrimmed n δ p).restrict E = 0 := by
    rw [stdTrimmed_def, trimmedDist_eq_smul_restrict ht, Measure.restrict_smul,
      Measure.restrict_restrict hE_meas, hIp, compl_inter_self, Measure.restrict_empty, smul_zero]
  have hrest_q : q.restrict E = ENNReal.ofReal (3 / 4 : ℝ) • p.restrict E := by
    dsimp [q]; rw [caseOnePartner_def, Measure.restrict_add, Measure.restrict_smul,
      Measure.restrict_smul, hrest_trim, smul_zero, add_zero]
  have heq1 : (∫ x in E, (x - distMean q) ∂q) =
      (3 / 4 : ℝ) * ∫ x in E, (x - distMean q) ∂p := by
    rw [hrest_q, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  have hp_x : Integrable (fun x : ℝ ↦ x) p := hp.integrable_id
  have hsplit : (∫ x in E, (x - distMean q) ∂p) =
      (∫ x in E, (x - distMean p) ∂p) + ∫ _ in E, (distMean p - distMean q) ∂p := by
    rw [setIntegral_congr_fun hE_meas fun x _ ↦
      show x - distMean q = (x - distMean p) + (distMean p - distMean q) by ring]
    exact integral_add (hp_x.sub (integrable_const _)).integrableOn
      (integrableOn_const (hs := measure_ne_top p E))
  have hid := distMean_sub_trimmedDist_eq_setIntegral hp.integrable_id ht
  rw [hIp, ← stdTrimmed_def] at hid
  have hp_tail :
      |∫ x in E, (x - distMean p) ∂p| ≤ |distMean (stdTrimmed n δ p) - distMean p| := by
    dsimp [E]; rw [← hid, abs_mul, abs_of_pos (by linarith [ht.2] : 0 < 1 - stdTrimLevel n δ),
      abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])
  have hp_const : |∫ _ in E, (distMean p - distMean q) ∂p| ≤
      (1 / 4 : ℝ) * |distMean (stdTrimmed n δ p) - distMean p| := by
    rw [setIntegral_const, smul_eq_mul, abs_mul, abs_of_nonneg measureReal_nonneg, abs_sub_comm,
      distMean_caseOnePartner_sub hp.integrable_id n δ]
    exact mul_le_of_le_one_left (by positivity) (measureReal_le_one E)
  rw [heq1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), hsplit]
  have hsum := (abs_add_le _ _).trans (add_le_add hp_tail hp_const)
  linarith [abs_nonneg (distMean (stdTrimmed n δ p) - distMean p)]

/-! ### 4. Shift-Scale Reduction and Trimmed Mean Shift of `q` (`lem:q-mean-shift-bound`) -/

private theorem tiltWeight_const_mul {r : ℝ} (hr : 0 < r) (b x : ℝ) :
    tiltWeight (b * r) (r⁻¹ * x) = tiltWeight b x := by
  rw [tiltWeight_def, tiltWeight_def]; congr 3; field_simp [hr.ne']
private theorem skewedMeasure_map_inv_mul (p₀ : Measure ℝ) {r : ℝ} (hr : 0 < r) (b : ℝ) :
    (skewedMeasure p₀ b).map (r⁻¹ * ·) = skewedMeasure (p₀.map (r⁻¹ * ·)) (b * r) := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, skewedMeasure_def,
    withDensity_apply _ (hs.preimage (by fun_prop)), skewedMeasure_def, withDensity_apply _ hs,
    setLIntegral_map hs (measurable_tiltWeight_local (b * r)).ennreal_ofReal (by fun_prop)]
  exact setLIntegral_congr_fun (hs.preimage (by fun_prop)) fun _ _ ↦ by
    simp only [tiltWeight_const_mul hr]
private theorem chosenSkewMeasure_map_inv_mul (p₀ : Measure ℝ) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (chosenSkewMeasure p₀ a).map (r⁻¹ * ·) = chosenSkewMeasure (p₀.map (r⁻¹ * ·)) (a * r) := by
  have hum : (skewedMeasure (p₀.map (r⁻¹ * ·)) (a * r)).real univ =
      (skewedMeasure p₀ a).real univ := by
    rw [← skewedMeasure_map_inv_mul p₀ hr a,
      map_measureReal_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
  rw [chosenSkewMeasure_def, chosenSkewMeasure_def, hum]; split_ifs
  · exact skewedMeasure_map_inv_mul p₀ hr a
  · rw [show -(a * r) = (-a) * r by ring]; exact skewedMeasure_map_inv_mul p₀ hr (-a)
private theorem normalizedSkewMeasure_map_inv_mul (p₀ : Measure ℝ) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (normalizedSkewMeasure p₀ a).map (r⁻¹ * ·) =
      normalizedSkewMeasure (p₀.map (r⁻¹ * ·)) (a * r) := by
  have hum : (chosenSkewMeasure (p₀.map (r⁻¹ * ·)) (a * r)).real univ =
      (chosenSkewMeasure p₀ a).real univ := by
    rw [← chosenSkewMeasure_map_inv_mul p₀ hr a,
      map_measureReal_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
  rw [normalizedSkewMeasure_def, normalizedSkewMeasure_def, Measure.map_smul _ (by fun_prop),
    chosenSkewMeasure_map_inv_mul p₀ hr a, hum]
private theorem skewFirstMomentShift_map_inv_mul (p₀ : Measure ℝ) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    skewFirstMomentShift (p₀.map (r⁻¹ * ·)) (a * r) = r⁻¹ * skewFirstMomentShift p₀ a := by
  rw [skewFirstMomentShift_def, skewFirstMomentShift_def,
    integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hmul : (a * r) * (r⁻¹ * x) = a * x := by field_simp [hr.ne']
  dsimp only; rw [hmul]; ring

private theorem unit_partner_props_and_mean_shift {p q : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) (hμ : distMean p = 0) {n : ℕ} {δ target tq : ℝ}
    (hr : trimmingRadius p (stdTrimLevel n δ) = 1)
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45)
    (htgt : target ∈ Ioc 0 (1 / 3))
    (htq_ge : 3 * stdTrimLevel n δ ≤ tq) (htq_le : tq ≤ (10 / 3 : ℝ) * stdTrimLevel n δ)
    (hq_form : (isLargeMeanShiftCase p n δ ∧ q = caseOnePartner p n δ) ∨
      (¬ isLargeMeanShiftCase p n δ ∧ ∃ a > 0,
        skewFirstMomentShift p a =
          target * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) ∧
        q = normalizedSkewMeasure p a)) :
    IsAtomlessFiniteMeanDist q ∧ q ≤ ENNReal.ofReal 2 • p ∧ |distMean q| ≤ 1 / 4 ∧
      |distMean q - distMean (trimmedDist q tq)| ≤ 50 * errorFn n δ p := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have ht_le_100 : stdTrimLevel n δ ≤ 1 / 100 := by rw [stdTrimLevel_def, mul_div_assoc]; linarith
  have ht : stdTrimLevel n δ ∈ Ioo 0 1 := ⟨stdTrimLevel_pos hn hδ0 hδ1, by linarith⟩
  have htq : tq ∈ Ioo 0 1 := ⟨by linarith [ht.1], by linarith⟩
  have hlog : 0 ≤ Real.log (1 / δ) := (Real.log_pos (one_lt_one_div hδ0 hδ1)).le
  have hbase : IsAtomlessFiniteMeanDist q ∧ q ≤ ENNReal.ofReal 2 • p ∧ |distMean q| ≤ 1 / 4 ∧
      |distMean q| ≤ errorFn n δ p ∧
      |∫ x in (Icc (-1) 1)ᶜ, (x - distMean q) ∂q| ≤ 5 * errorFn n δ p := by
    rcases hq_form with ⟨_, rfl⟩ | ⟨hcase, a, ha, ha_eq, rfl⟩
    · obtain ⟨hm1, hm2⟩ := caseOnePartner_mean_shift_le hp ht
      rw [hμ, sub_zero, hr] at hm1; rw [hμ, sub_zero] at hm2
      have herr_sub : |distMean (stdTrimmed n δ p) - distMean p| ≤ errorFn n δ p := by
        rw [errorFn_def, abs_sub_comm]
        linarith [mul_nonneg (distStdDev_nonneg (stdTrimmed n δ p))
          (Real.sqrt_nonneg (4.5 * Real.log (1 / δ) / (n : ℝ)))]
      exact ⟨isAtomlessFiniteMeanDist_caseOnePartner hp ht,
        caseOnePartner_le_two_smul ht.1 (by linarith), hm1,
        hm2.trans (by linarith [errorFn_nonneg n δ p]),
        (caseOnePartner_outside_integral_le hp hμ hr ht).trans (by linarith)⟩
    · set σ := distStdDev (stdTrimmed n δ p)
      set s := Real.sqrt (Real.log (1 / δ) / (n : ℝ))
      have hT_nn : 0 ≤ target * σ * s :=
        mul_nonneg (mul_nonneg htgt.1.le (distStdDev_nonneg _)) (Real.sqrt_nonneg _)
      have hμ_bd : |distMean (normalizedSkewMeasure p a)| ≤ target * σ * s :=
        (abs_distMean_normalizedSkewMeasure_le hp hμ a).trans_eq
          (by rw [ha_eq, abs_of_nonneg hT_nn])
      have hσ_le_one : σ ≤ 1 := by
        dsimp [σ]; rw [stdTrimmed_def, ← hr]; exact distStdDev_trimmedDist_le_trimmingRadius ht
      have hs_le : s ≤ 3 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      have hquarter : target * σ * s ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul htgt.2 hσ_le_one (distStdDev_nonneg _)
          (by norm_num)) (Real.sqrt_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left hs_le (by norm_num)).trans_eq (by ring))
      have hsq : s ≤ Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
      have hss_err : σ * s ≤ errorFn n δ p := by
        rw [errorFn_def]
        linarith [mul_le_mul_of_nonneg_left hsq (distStdDev_nonneg (stdTrimmed n δ p)),
          abs_nonneg (distMean p - distMean (stdTrimmed n δ p))]
      have h_err : target * σ * s ≤ errorFn n δ p := by
        have h1 : target * σ * s ≤ 1 * (σ * s) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith [htgt.2])
            (mul_nonneg (distStdDev_nonneg _) (Real.sqrt_nonneg _))
        linarith
      have hout := normalizedSkewMeasure_outside_integral_le hp hμ hr hcase hn hδ0 hδ1
        (by linarith) htgt ha ha_eq
      exact ⟨isAtomlessFiniteMeanDist_normalizedSkewMeasure hp a,
        normalizedSkewMeasure_le_two_smul p a, hμ_bd.trans hquarter, hμ_bd.trans h_err,
        hout.trans (by rw [mul_assoc]; linarith)⟩
  obtain ⟨hq, hq_dom, hμq_qtr, hμq_err, hext⟩ := hbase
  have := hq.isProbabilityMeasure; have := hq.nullSingletonClass
  set Iq := Icc (distMean q - trimmingRadius q tq) (distMean q + trimmingRadius q tq)
  have hint_cmp : |(∫ x in Icc (-1) 1, (x - distMean q) ∂q) -
      (∫ x in Iq, (x - distMean q) ∂q)| ≤ 7 * errorFn n δ p := by
    by_cases hsub : Iq ⊆ Icc (-1) 1
    · have hb := q_one_interval_vs_true_interval_subset_of_tq hp hμ hr hq hq_dom ht htq hsub
      have h2tq : Real.sqrt (2 * tq) ≤ Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) :=
        Real.sqrt_le_sqrt (by
          have hld0 : 0 ≤ Real.log (1 / δ) / (n : ℝ) := div_nonneg hlog (Nat.cast_nonneg n)
          rw [stdTrimLevel_def, mul_div_assoc] at htq_le; rw [mul_div_assoc]; linarith)
      have hsq_le_one : Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by rw [mul_div_assoc]; linarith⟩
      have hprod : (distStdDev (stdTrimmed n δ p) + |distMean p - distMean (stdTrimmed n δ p)|) *
          Real.sqrt (2 * tq) ≤ errorFn n δ p := by
        have hm1 := mul_le_mul_of_nonneg_left h2tq
          (add_nonneg (distStdDev_nonneg (stdTrimmed n δ p))
            (abs_nonneg (distMean p - distMean (stdTrimmed n δ p))))
        have hm2 := mul_le_mul_of_nonneg_left hsq_le_one
          (abs_nonneg (distMean p - distMean (stdTrimmed n δ p)))
        rw [errorFn_def]; linarith
      have hμ_eq : |distMean p - distMean q| = |distMean q| := by rw [hμ, zero_sub, abs_neg]
      linarith [errorFn_nonneg n δ p]
    · exact (q_one_interval_vs_true_interval_not_subset_of_tq hp hμ hr hq hq_dom hμq_qtr
        hn hδ0 hδ1 hld htq_ge htq_le hsub).2.2
  have hq_x : Integrable (fun x : ℝ ↦ x) q := hq.integrable_id
  have hfg : Integrable (fun x : ℝ ↦ x - distMean q) q := hq_x.sub (integrable_const _)
  have hc1 := integral_add_compl (measurableSet_Icc (a := (-1 : ℝ)) (b := 1)) hfg
  have hc2 := integral_add_compl (measurableSet_Icc (a := distMean q - trimmingRadius q tq)
    (b := distMean q + trimmingRadius q tq)) hfg
  have hcompl_eq : (∫ x in Iqᶜ, (x - distMean q) ∂q) =
      (∫ x in (Icc (-1) 1)ᶜ, (x - distMean q) ∂q) +
        ((∫ x in Icc (-1) 1, (x - distMean q) ∂q) - ∫ x in Iq, (x - distMean q) ∂q) := by
    dsimp [Iq] at hc2 ⊢; linarith
  have hid_q := distMean_sub_trimmedDist_eq_setIntegral hq.integrable_id htq
  rw [trimmedInterval_def] at hid_q
  have hcompl_bd : |∫ x in Iqᶜ, (x - distMean q) ∂q| ≤ 12 * errorFn n δ p := by
    rw [hcompl_eq]
    exact (abs_add_le _ _).trans ((add_le_add hext hint_cmp).trans_eq (by ring))
  have heq : (1 - tq) * |distMean q - distMean (trimmedDist q tq)| =
      |∫ x in Iqᶜ, (x - distMean q) ∂q| := by
    dsimp [Iq]; rw [← hid_q, abs_mul, abs_of_pos (by linarith : 0 < 1 - tq)]
  have hmul_bd : (1 / 2 : ℝ) * |distMean q - distMean (trimmedDist q tq)| ≤ 12 * errorFn n δ p :=
    by nlinarith [abs_nonneg (distMean q - distMean (trimmedDist q tq))]
  exact ⟨hq, hq_dom, hμq_qtr, by linarith [errorFn_nonneg n δ p]⟩

/-- Unit-normalized `tq`-parametric trimmed mean shift bound for `indistinguishablePartner`. -/
theorem q_mean_shift_bound_unit_of_tq {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {n : ℕ} {δ target tq : ℝ}
    (hr : trimmingRadius p (stdTrimLevel n δ) = 1)
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45)
    (htgt : target ∈ Ioc 0 (1 / 3))
    (htq_ge : 3 * stdTrimLevel n δ ≤ tq) (htq_le : tq ≤ (10 / 3 : ℝ) * stdTrimLevel n δ) :
    |distMean (indistinguishablePartner p n δ target) -
        distMean (trimmedDist (indistinguishablePartner p n δ target) tq)| ≤
      50 * errorFn n δ p := by
  have ht_le : stdTrimLevel n δ ≤ 1 / 2 := by rw [stdTrimLevel_def, mul_div_assoc]; linarith
  have hform : (isLargeMeanShiftCase p n δ ∧
        indistinguishablePartner p n δ target = caseOnePartner p n δ) ∨
      (¬ isLargeMeanShiftCase p n δ ∧ ∃ a > 0,
        skewFirstMomentShift p a =
          target * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) ∧
        indistinguishablePartner p n δ target = normalizedSkewMeasure p a) := by
    rw [indistinguishablePartner_def]; split_ifs with hcase
    · exact Or.inl ⟨hcase, rfl⟩
    · have hcent : centeredMeasure p = p := by rw [centeredMeasure_def, hμ]; simp [sub_zero]
      refine Or.inr ⟨hcase, skewParam p n δ target,
        skewParam_pos hp hn hδ0 hδ1 ht_le htgt.1 (by linarith [htgt.2]), ?_, ?_⟩
      · have h := skewParam_eq hp hn hδ0 hδ1 ht_le htgt.1 (by linarith [htgt.2])
        rwa [hcent] at h
      · rw [caseTwoPartner_def, hcent, hμ]; simp [add_zero]
  exact (unit_partner_props_and_mean_shift hp hμ hr hn hδ0 hδ1 hld htgt htq_ge htq_le hform).2.2.2

/-- Unit-normalized trimmed mean shift bound `|μ_q - μ_{q^*_{n/3}}| ≤ 50 ε_{n,δ}(p)` at
`realTrimLevel ((n : ℝ) / 3) δ`. -/
theorem q_mean_shift_bound_unit {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {n : ℕ} {δ target : ℝ} (hr : trimmingRadius p (stdTrimLevel n δ) = 1)
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45)
    (htgt : target ∈ Ioc 0 (1 / 3)) :
    |distMean (indistinguishablePartner p n δ target) -
        distMean (trimmedDist (indistinguishablePartner p n δ target)
          (realTrimLevel ((n : ℝ) / 3) δ))| ≤
      50 * errorFn n δ p := by
  have htq_eq : realTrimLevel ((n : ℝ) / 3) δ = 3 * stdTrimLevel n δ := by
    rw [realTrimLevel_div_three, stdTrimLevel_def]; ring
  have ht0 := (stdTrimLevel_pos hn hδ0 hδ1).le
  exact q_mean_shift_bound_unit_of_tq hp hμ hr hn hδ0 hδ1 hld htgt (by linarith) (by linarith)

private theorem shift_scale_partner_setup {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) (htgt : target ∈ Ioc 0 (1 / 3)) :
    let r := trimmingRadius p (stdTrimLevel n δ)
    let p₁ := (centeredMeasure p).map (r⁻¹ * ·)
    let q₁ := ((indistinguishablePartner p n δ target).map (· + (-distMean p))).map (r⁻¹ * ·)
    0 < r ∧ IsAtomlessFiniteMeanDist p₁ ∧ distMean p₁ = 0 ∧
      trimmingRadius p₁ (stdTrimLevel n δ) = 1 ∧ errorFn n δ p₁ = r⁻¹ * errorFn n δ p ∧
      ((isLargeMeanShiftCase p₁ n δ ∧ q₁ = caseOnePartner p₁ n δ) ∨
        (¬ isLargeMeanShiftCase p₁ n δ ∧ ∃ a' > 0,
          skewFirstMomentShift p₁ a' =
            target * distStdDev (stdTrimmed n δ p₁) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) ∧
          q₁ = normalizedSkewMeasure p₁ a')) := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have ht_le : stdTrimLevel n δ ≤ 1 / 2 := by rw [stdTrimLevel_def, mul_div_assoc]; linarith
  have ht : stdTrimLevel n δ ∈ Ioo 0 1 := ⟨stdTrimLevel_pos hn hδ0 hδ1, by linarith⟩
  set r := trimmingRadius p (stdTrimLevel n δ)
  have hr : 0 < r := trimmingRadius_pos ht
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
  set p₀ := centeredMeasure p
  have hp₀_eq : p₀ = p.map (· + (-distMean p)) := by dsimp [p₀]; rw [centeredMeasure_def]; rfl
  have hp₀ : IsAtomlessFiniteMeanDist p₀ := isAtomlessFiniteMeanDist_centeredMeasure hp
  have := hp₀.isProbabilityMeasure; have := hp₀.nullSingletonClass
  set p₁ := p₀.map (r⁻¹ * ·)
  have hp₁ : IsAtomlessFiniteMeanDist p₁ := isAtomlessFiniteMeanDist_map_const_mul hp₀ hrinv.ne'
  have hμ₁ : distMean p₁ = 0 := by
    dsimp [p₁, p₀]
    rw [distMean_map_const_mul, distMean_centeredMeasure hp.integrable_id, mul_zero]
  have hr₁ : trimmingRadius p₁ (stdTrimLevel n δ) = 1 := by
    dsimp [p₁]; rw [trimmingRadius_map_const_mul _ _ hrinv, hp₀_eq,
      trimmingRadius_map_add_const hp.integrable_id, inv_mul_cancel₀ hr.ne']
  have herr₁ : errorFn n δ p₁ = r⁻¹ * errorFn n δ p := by
    dsimp [p₁, p₀]; rw [errorFn_map_const_mul _ _ _ hrinv]
    exact congrArg (r⁻¹ * ·) (errorFn_centeredMeasure hp.integrable_id hn hδ0 hδ1 ht.2)
  have hstd₁ : stdTrimmed n δ p₁ =
      ((stdTrimmed n δ p).map (· + (-distMean p))).map (r⁻¹ * ·) := by
    dsimp [p₁]; rw [stdTrimmed_def, trimmedDist_map_const_mul _ _ hrinv, ← stdTrimmed_def,
      stdTrimmed_centeredMeasure hp.integrable_id]; rfl
  have hσ₁ : distStdDev (stdTrimmed n δ p₁) = r⁻¹ * distStdDev (stdTrimmed n δ p) := by
    dsimp [p₁]; rw [stdTrimmed_def, trimmedDist_map_const_mul _ _ hrinv,
      distStdDev_map_const_mul _ hrinv.le, ← stdTrimmed_def,
      distStdDev_stdTrimmed_centeredMeasure hp.integrable_id ht]
  have hcase_iff : isLargeMeanShiftCase p₁ n δ ↔ isLargeMeanShiftCase p n δ := by
    have : IsProbabilityMeasure (stdTrimmed n δ p) := by
      rw [stdTrimmed_def]; exact isProbabilityMeasure_trimmedDist ht
    have hsub₁ : |distMean p₁ - distMean (stdTrimmed n δ p₁)| =
        r⁻¹ * |distMean p - distMean (stdTrimmed n δ p)| := by
      rw [hμ₁, zero_sub, abs_neg, hstd₁, distMean_map_const_mul,
        distMean_map_add_const (by rw [stdTrimmed_def]; exact integrable_id_trimmedDist p _) _,
        abs_mul, abs_of_pos hrinv, abs_sub_comm]; rfl
    rw [isLargeMeanShiftCase_iff, isLargeMeanShiftCase_iff, hσ₁, hsub₁, mul_assoc]
    exact mul_lt_mul_iff_right₀ hrinv
  refine ⟨hr, hp₁, hμ₁, hr₁, herr₁, ?_⟩
  rw [indistinguishablePartner_def]; split_ifs with hcase
  · refine Or.inl ⟨hcase_iff.mpr hcase, ?_⟩
    rw [caseOnePartner_def, caseOnePartner_def, Measure.map_add _ _ (by fun_prop),
      Measure.map_add _ _ (by fun_prop), Measure.map_smul _ (by fun_prop),
      Measure.map_smul _ (by fun_prop), Measure.map_smul _ (by fun_prop),
      Measure.map_smul _ (by fun_prop), ← hp₀_eq, hstd₁]
  · refine Or.inr ⟨mt hcase_iff.mp hcase, skewParam p n δ target * r,
      mul_pos (skewParam_pos hp hn hδ0 hδ1 ht_le htgt.1 (by linarith [htgt.2])) hr, ?_, ?_⟩
    · rw [skewFirstMomentShift_map_inv_mul p₀ hr,
        skewParam_eq hp hn hδ0 hδ1 ht_le htgt.1 (by linarith [htgt.2]), hσ₁]; ring
    · have hmid : (caseTwoPartner p n δ target).map (· + -distMean p) =
          normalizedSkewMeasure p₀ (skewParam p n δ target) := by
        rw [caseTwoPartner_def, Measure.map_map (by fun_prop) (by fun_prop),
          show ((· + -distMean p) ∘ (· + distMean p)) = (id : ℝ → ℝ) from funext fun x ↦ by simp,
          Measure.map_id]
      rw [hmid, normalizedSkewMeasure_map_inv_mul p₀ hr]

/-- General `tq`-parametric trimmed mean shift bound for `indistinguishablePartner` on any
atomless finite-mean distribution `p`. -/
theorem q_mean_shift_bound_of_tq {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ target tq : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) (htgt : target ∈ Ioc 0 (1 / 3))
    (htq_ge : 3 * stdTrimLevel n δ ≤ tq) (htq_le : tq ≤ (10 / 3 : ℝ) * stdTrimLevel n δ) :
    |distMean (indistinguishablePartner p n δ target) -
        distMean (trimmedDist (indistinguishablePartner p n δ target) tq)| ≤
      50 * errorFn n δ p := by
  have ht_100 : stdTrimLevel n δ ≤ 1 / 100 := by rw [stdTrimLevel_def, mul_div_assoc]; linarith
  have ht : stdTrimLevel n δ ∈ Ioo 0 1 := ⟨stdTrimLevel_pos hn hδ0 hδ1, by linarith⟩
  have htq : tq ∈ Ioo 0 1 := ⟨by linarith [ht.1], by linarith⟩
  obtain ⟨hr, hp₁, hμ₁, hr₁, herr₁, hform⟩ :=
    shift_scale_partner_setup hp hn hδ0 hδ1 hld htgt
  set r := trimmingRadius p (stdTrimLevel n δ)
  set q := indistinguishablePartner p n δ target
  set q₁ := (q.map (· + (-distMean p))).map (r⁻¹ * ·)
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
  have hq : IsAtomlessFiniteMeanDist q :=
    isAtomlessFiniteMeanDist_indistinguishablePartner hp ht _
  have := hq.isProbabilityMeasure; have := hq.nullSingletonClass
  have : IsProbabilityMeasure (trimmedDist q tq) := isProbabilityMeasure_trimmedDist htq
  have hub := (unit_partner_props_and_mean_shift hp₁ hμ₁ hr₁ hn hδ0 hδ1 hld htgt htq_ge htq_le
    hform).2.2.2
  have hlhs : |distMean q₁ - distMean (trimmedDist q₁ tq)| =
      r⁻¹ * |distMean q - distMean (trimmedDist q tq)| := by
    dsimp [q₁]
    rw [trimmedDist_map_const_mul _ _ hrinv, trimmedDist_map_add_const hq.integrable_id,
      distMean_map_const_mul, distMean_map_const_mul, distMean_map_add_const hq.integrable_id,
      distMean_map_add_const (integrable_id_trimmedDist q tq), ← mul_sub, abs_mul,
      abs_of_pos hrinv]
    congr 2; ring
  rw [hlhs, herr₁, ← mul_left_comm] at hub
  exact (mul_le_mul_iff_right₀ hrinv).mp hub

/-- General trimmed mean shift bound `|μ_q - μ_{q^*_{n/3}}| ≤ 50 ε_{n,δ}(p)` for any atomless
finite-mean distribution `p`. -/
theorem q_mean_shift_bound {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) (htgt : target ∈ Ioc 0 (1 / 3)) :
    |distMean (indistinguishablePartner p n δ target) -
        distMean (trimmedDist (indistinguishablePartner p n δ target)
          (realTrimLevel ((n : ℝ) / 3) δ))| ≤
      50 * errorFn n δ p := by
  have htq_eq : realTrimLevel ((n : ℝ) / 3) δ = 3 * stdTrimLevel n δ := by
    rw [realTrimLevel_div_three, stdTrimLevel_def]; ring
  have ht0 := (stdTrimLevel_pos hn hδ0 hδ1).le
  exact q_mean_shift_bound_of_tq hp hn hδ0 hδ1 hld htgt (by linarith) (by linarith)

/-! ### 5. Trimmed Standard Deviation of `q` -/

private theorem sigma_q_star_bound_nonneg {p q : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {n : ℕ} {δ tq : ℝ} (hr : trimmingRadius p (stdTrimLevel n δ) = 1)
    (hq : IsAtomlessFiniteMeanDist q) (hq_dom : q ≤ ENNReal.ofReal 2 • p)
    (hμq0 : 0 ≤ distMean q) (hμq1 : distMean q ≤ 1 / 4)
    (ht : stdTrimLevel n δ ∈ Ioo 0 1) (htq : tq ∈ Ioo 0 1)
    (htq_ge : 3 * stdTrimLevel n δ ≤ tq) (htq_third : tq ≤ 1 / 3) :
    distStdDev (trimmedDist q tq) ≤
      8 * (distStdDev (stdTrimmed n δ p) + |distMean p - distMean (stdTrimmed n δ p)|) := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have := hq.isProbabilityMeasure; have := hq.nullSingletonClass
  set t := stdTrimLevel n δ; set rq := trimmingRadius q tq
  set Iq := Icc (distMean q - rq) (distMean q + rq)
  set M₂ := distStdDev (stdTrimmed n δ p) ^ 2 + distMean (stdTrimmed n δ p) ^ 2
  obtain ⟨_, ⟨x₀, hx₀⟩⟩ := trimmed_diff_mass_ge hp hμ hr hq hq_dom ht htq htq_ge
  have hleft : -1 < distMean q - rq := by
    by_contra hle; push Not at hle
    exact hx₀.2 ⟨hle.trans hx₀.1.1, hx₀.1.2.trans (by linarith)⟩
  have hIp : trimmedInterval p t = Icc (-1) 1 := by
    rw [trimmedInterval_def, hμ, hr, zero_sub, zero_add]
  have hM_nn : 0 ≤ M₂ := by dsimp [M₂]; positivity
  have hIp_sq : ∫ x in Icc (-1) 1, x ^ 2 ∂p ≤ M₂ := by
    have hsec := setIntegral_sq_trimmedInterval (p := p) ht; rw [hIp, ← stdTrimmed_def] at hsec
    exact hsec.trans_le ((mul_le_mul_of_nonneg_right (by linarith [ht.1]) hM_nn).trans_eq
      (one_mul _))
  have hIq_sq : ∫ x in Iq, x ^ 2 ∂p ≤ 19 * M₂ := by
    rcases le_or_gt (distMean q + rq) 1 with hhi | hover
    · have hsub : Iq ⊆ Icc (-1) 1 := fun _ hx ↦ ⟨hleft.le.trans hx.1, hx.2.trans hhi⟩
      have hm := setIntegral_mono_set (integrableOn_sq_Icc p (-1) 1)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hx ↦ hsub hx)
      linarith
    · obtain ⟨_, hrq_hi, hM2_lo⟩ :=
        right_overflow_bounds hp hμ hr hq hq_dom ht htq htq_ge hμq1 hover
      rw [← stdTrimmed_def] at hM2_lo
      set A := Iq ∩ Icc (-1) 1; set B := Ioc 1 (distMean q + rq)
      have hIq_eq_u : A ∪ B = Iq := by
        ext x; simp only [A, B, Iq, mem_union, mem_inter_iff, mem_Icc, mem_Ioc]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ ⟨by linarith, h2.2⟩),
          fun hx ↦ (le_or_gt x 1).imp (fun hx1 ↦ ⟨hx, by linarith, hx1⟩)
            (fun hx1 ↦ ⟨hx1, hx.2⟩)⟩
      have hdAB : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB ↦ not_lt_of_ge hA.2.2 hB.1
      have hB_int : IntegrableOn (fun x : ℝ ↦ x ^ 2) B p :=
        (integrableOn_sq_Icc p 1 (distMean q + rq)).mono_set Ioc_subset_Icc_self
      have hsplit : (∫ x in Iq, x ^ 2 ∂p) = (∫ x in A, x ^ 2 ∂p) + ∫ x in B, x ^ 2 ∂p := by
        rw [← hIq_eq_u]; exact setIntegral_union hdAB measurableSet_Ioc
          ((integrableOn_sq_Icc p _ _).mono_set inter_subset_left) hB_int
      have hA_le : ∫ x in A, x ^ 2 ∂p ≤ M₂ :=
        (setIntegral_mono_set (integrableOn_sq_Icc p (-1) 1)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall fun _ (hx : _ ∈ A) ↦ hx.2)).trans hIp_sq
      have hB_le : ∫ x in B, x ^ 2 ∂p ≤ (9 / 4 : ℝ) * t := by
        have hpt : ∀ x ∈ B, x ^ 2 ≤ 9 / 4 := fun x hx ↦ by
          have : x ≤ 3 / 2 := by linarith [hx.2]
          nlinarith [hx.1]
        have hm : p.real B ≤ t := by
          rw [← measureReal_compl_trimmedInterval (p := p) ht, hIp]
          exact measureReal_mono fun _ (hx : _ ∈ B) hxI ↦ not_lt_of_ge hxI.2 hx.1
        refine (setIntegral_mono_on hB_int
          (integrableOn_const (hs := measure_ne_top p B)) measurableSet_Ioc hpt).trans ?_
        rw [setIntegral_const, smul_eq_mul, mul_comm]; gcongr
      linarith
  have : IsProbabilityMeasure (trimmedDist q tq) := isProbabilityMeasure_trimmedDist htq
  have hvar := variance_id_le_integral_sub_sq (memLp_id_trimmedDist q tq) 0
  simp only [sub_zero] at hvar
  have h1tq : 0 < 1 - tq := by linarith [htq.2]
  have h2_div : (1 - tq)⁻¹ * 2 ≤ 3 := by rw [inv_mul_eq_div, div_le_iff₀ h1tq]; linarith
  have hq_sq : ∫ x in Iq, x ^ 2 ∂q ≤ 2 * ∫ x in Iq, x ^ 2 ∂p :=
    setIntegral_nonneg_le_two_mul hq_dom (integrableOn_sq_Icc p _ _) fun _ ↦ sq_nonneg _
  have hIp_nn : 0 ≤ ∫ x in Iq, x ^ 2 ∂p :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have h57 : distStdDev (trimmedDist q tq) ^ 2 ≤ 57 * M₂ := by
    rw [distStdDev_sq]; refine hvar.trans ?_
    rw [integral_trimmedDist htq, smul_eq_mul, trimmedInterval_def]
    exact (mul_le_mul_of_nonneg_left hq_sq (inv_nonneg.mpr h1tq.le)).trans
      ((by ring_nf; exact le_rfl : (1 - tq)⁻¹ * (2 * ∫ x in Iq, x ^ 2 ∂p) ≤
        ((1 - tq)⁻¹ * 2) * ∫ x in Iq, x ^ 2 ∂p).trans
        ((mul_le_mul h2_div hIq_sq hIp_nn (by norm_num)).trans_eq (by ring)))
  set σ := distStdDev (stdTrimmed n δ p)
  set Δ := |distMean p - distMean (stdTrimmed n δ p)|
  have hM_le : M₂ ≤ (σ + Δ) ^ 2 := by
    have hΔ : distMean (stdTrimmed n δ p) ^ 2 = Δ ^ 2 := by
      dsimp [Δ]; rw [hμ, zero_sub, abs_neg, sq_abs]
    dsimp [M₂]; rw [hΔ]
    nlinarith [distStdDev_nonneg (stdTrimmed n δ p),
      abs_nonneg (distMean p - distMean (stdTrimmed n δ p))]
  have h64 : distStdDev (trimmedDist q tq) ^ 2 ≤ (8 * (σ + Δ)) ^ 2 := by nlinarith
  have hrhs_nn : 0 ≤ 8 * (σ + Δ) :=
    mul_nonneg (by norm_num) (add_nonneg (distStdDev_nonneg _) (abs_nonneg _))
  nlinarith [distStdDev_nonneg (trimmedDist q tq)]

/-- Tight `tq`-parametric upper bound `σ_{q^*} ≤ 8 (σ_{p^*} + |μ_p - μ_{p^*}|)`. -/
theorem sigma_q_star_bound_eight_of_tq {p q : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {n : ℕ} {δ tq : ℝ} (hr : trimmingRadius p (stdTrimLevel n δ) = 1)
    (hq : IsAtomlessFiniteMeanDist q) (hq_dom : q ≤ ENNReal.ofReal 2 • p)
    (hμq : |distMean q| ≤ 1 / 4) (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45)
    (htq_ge : 3 * stdTrimLevel n δ ≤ tq) (htq_le : tq ≤ (10 / 3 : ℝ) * stdTrimLevel n δ) :
    distStdDev (trimmedDist q tq) ≤
      8 * (distStdDev (stdTrimmed n δ p) + |distMean p - distMean (stdTrimmed n δ p)|) := by
  have ht_100 : stdTrimLevel n δ ≤ 1 / 100 := by rw [stdTrimLevel_def, mul_div_assoc]; linarith
  have ht : stdTrimLevel n δ ∈ Ioo 0 1 := ⟨stdTrimLevel_pos hn hδ0 hδ1, by linarith⟩
  have htq : tq ∈ Ioo 0 1 := ⟨by linarith [ht.1], by linarith⟩
  rcases le_total 0 (distMean q) with hnn | hneg
  · exact sigma_q_star_bound_nonneg hp hμ hr hq hq_dom hnn (abs_le.mp hμq).2
      ht htq htq_ge (by linarith)
  · obtain ⟨hp', hμ', hr', hq', hdom', hμq0', hμq1'⟩ :=
      neg_unit_setup hp hμ hr hq hq_dom hμq hneg
    have hb := sigma_q_star_bound_nonneg hp' hμ' hr' hq' hdom' hμq0' hμq1'
      ht htq htq_ge (by linarith)
    rw [trimmedDist_map_neg, distStdDev_map_neg, stdTrimmed_def, trimmedDist_map_neg,
      distStdDev_map_neg, distMean_map_neg, distMean_map_neg, ← stdTrimmed_def,
      show |-distMean p - -distMean (stdTrimmed n δ p)| =
        |distMean p - distMean (stdTrimmed n δ p)| by rw [← abs_neg]; congr 1; ring] at hb
    exact hb

/-- Tight trimmed standard deviation bound `σ_{q^*_{n/3}} ≤ 8 (σ_{p^*} + |μ_p - μ_{p^*}|)` at
`realTrimLevel ((n : ℝ) / 3) δ`. -/
theorem sigma_q_star_bound_eight {p q : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {n : ℕ} {δ : ℝ} (hr : trimmingRadius p (stdTrimLevel n δ) = 1)
    (hq : IsAtomlessFiniteMeanDist q) (hq_dom : q ≤ ENNReal.ofReal 2 • p)
    (hμq : |distMean q| ≤ 1 / 4) (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) :
    distStdDev (trimmedDist q (realTrimLevel ((n : ℝ) / 3) δ)) ≤
      8 * (distStdDev (stdTrimmed n δ p) + |distMean p - distMean (stdTrimmed n δ p)|) := by
  have htq_eq : realTrimLevel ((n : ℝ) / 3) δ = 3 * stdTrimLevel n δ := by
    rw [realTrimLevel_div_three, stdTrimLevel_def]; ring
  have ht0 := (stdTrimLevel_pos hn hδ0 hδ1).le
  exact sigma_q_star_bound_eight_of_tq hp hμ hr hq hq_dom hμq hn hδ0 hδ1 hld
    (by linarith) (by linarith)

/-- Trimmed standard deviation bound `σ_{q^*_{n/3}} ≤ 50 (σ_{p^*} + |μ_p - μ_{p^*}|)` at
`realTrimLevel ((n : ℝ) / 3) δ`. -/
theorem sigma_q_star_bound {p q : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {n : ℕ} {δ : ℝ} (hr : trimmingRadius p (stdTrimLevel n δ) = 1)
    (hq : IsAtomlessFiniteMeanDist q) (hq_dom : q ≤ ENNReal.ofReal 2 • p)
    (hμq : |distMean q| ≤ 1 / 4) (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) :
    distStdDev (trimmedDist q (realTrimLevel ((n : ℝ) / 3) δ)) ≤
      50 * (distStdDev (stdTrimmed n δ p) + |distMean p - distMean (stdTrimmed n δ p)|) :=
  (sigma_q_star_bound_eight hp hμ hr hq hq_dom hμq hn hδ0 hδ1 hld).trans
    (by linarith [distStdDev_nonneg (stdTrimmed n δ p),
      abs_nonneg (distMean p - distMean (stdTrimmed n δ p))])

/-! ### 6. Partner Instance Error Bound (`arXiv-main.tex:1353-1363`) -/

private theorem realErrorFn_partner_le_of_ratio {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ target m : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) (htgt : target ∈ Ioc 0 (1 / 3))
    (hm : 0 < m) (hm_ge : 3 ≤ (n : ℝ) / m) (hm_le : (n : ℝ) / m ≤ 10 / 3) :
    realErrorFn m δ (indistinguishablePartner p n δ target) ≤ 100 * errorFn n δ p := by
  have ht_100 : stdTrimLevel n δ ≤ 1 / 100 := by rw [stdTrimLevel_def, mul_div_assoc]; linarith
  have ht : stdTrimLevel n δ ∈ Ioo 0 1 := ⟨stdTrimLevel_pos hn hδ0 hδ1, by linarith⟩
  have htq_ratio : realTrimLevel m δ = ((n : ℝ) / m) * stdTrimLevel n δ := by
    rw [realTrimLevel_def, stdTrimLevel_def]; field_simp [hm.ne', (Nat.cast_pos.mpr hn).ne']
  have htq_ge : 3 * stdTrimLevel n δ ≤ realTrimLevel m δ := by
    rw [htq_ratio]; exact mul_le_mul_of_nonneg_right hm_ge ht.1.le
  have htq_le : realTrimLevel m δ ≤ (10 / 3 : ℝ) * stdTrimLevel n δ := by
    rw [htq_ratio]; exact mul_le_mul_of_nonneg_right hm_le ht.1.le
  obtain ⟨hr, hp₁, hμ₁, hr₁, herr₁, hform⟩ :=
    shift_scale_partner_setup hp hn hδ0 hδ1 hld htgt
  set r := trimmingRadius p (stdTrimLevel n δ)
  set p₁ := (centeredMeasure p).map (r⁻¹ * ·)
  set q := indistinguishablePartner p n δ target
  set q₁ := (q.map (· + (-distMean p))).map (r⁻¹ * ·)
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
  obtain ⟨hq₁, hq₁_dom, hμq₁, hmean_bd⟩ :=
    unit_partner_props_and_mean_shift hp₁ hμ₁ hr₁ hn hδ0 hδ1 hld htgt htq_ge htq_le hform
  have hsig := sigma_q_star_bound_eight_of_tq hp₁ hμ₁ hr₁ hq₁ hq₁_dom hμq₁ hn hδ0 hδ1 hld
    htq_ge htq_le
  have hlog : 0 ≤ Real.log (1 / δ) := (Real.log_pos (one_lt_one_div hδ0 hδ1)).le
  have hsq_m : Real.sqrt (4.5 * Real.log (1 / δ) / m) ≤
      2 * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) := by
    have h4 : 4.5 * Real.log (1 / δ) / m ≤ 4 * (4.5 * Real.log (1 / δ) / (n : ℝ)) := by
      have heq : 4.5 * Real.log (1 / δ) / m =
          ((n : ℝ) / m) * (4.5 * Real.log (1 / δ) / (n : ℝ)) := by
        field_simp [hm.ne', (Nat.cast_pos.mpr hn).ne']
      rw [heq]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (Real.sqrt_le_sqrt h4).trans_eq (by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
  have hsq_one : Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by rw [mul_div_assoc]; linarith⟩
  have hsum_err :
      (distStdDev (stdTrimmed n δ p₁) + |distMean p₁ - distMean (stdTrimmed n δ p₁)|) *
        Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) ≤ errorFn n δ p₁ := by
    rw [errorFn_def]
    linarith [mul_le_mul_of_nonneg_left hsq_one
      (abs_nonneg (distMean p₁ - distMean (stdTrimmed n δ p₁)))]
  have hterm2 : distStdDev (trimmedDist q₁ (realTrimLevel m δ)) *
      Real.sqrt (4.5 * Real.log (1 / δ) / m) ≤ 16 * errorFn n δ p₁ := by
    calc distStdDev (trimmedDist q₁ (realTrimLevel m δ)) * Real.sqrt (4.5 * Real.log (1 / δ) / m)
        ≤ (8 * (distStdDev (stdTrimmed n δ p₁) + |distMean p₁ - distMean (stdTrimmed n δ p₁)|)) *
            (2 * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ))) :=
          mul_le_mul hsig hsq_m (Real.sqrt_nonneg _)
            (mul_nonneg (by norm_num) (add_nonneg (distStdDev_nonneg _) (abs_nonneg _)))
      _ ≤ 16 * errorFn n δ p₁ := by linarith
  have hub : realErrorFn m δ q₁ ≤ 100 * errorFn n δ p₁ := by
    rw [realErrorFn_def]; linarith [errorFn_nonneg n δ p₁]
  have hq : IsAtomlessFiniteMeanDist q :=
    isAtomlessFiniteMeanDist_indistinguishablePartner hp ht _
  have := hq.isProbabilityMeasure; have := hq.nullSingletonClass
  have hlhs : realErrorFn m δ q₁ = r⁻¹ * realErrorFn m δ q := by
    dsimp [q₁]
    rw [realErrorFn_map_const_mul _ _ _ hrinv,
      realErrorFn_map_add_const hq.integrable_id hm hδ0 hδ1 (by linarith)]
  rw [hlhs, herr₁, ← mul_left_comm] at hub
  exact (mul_le_mul_iff_right₀ hrinv).mp hub

/-- Instance error bound `realErrorFn ((n : ℝ) / 3) δ q ≤ 100 * errorFn n δ p` for the partner
distribution `q = indistinguishablePartner p n δ target` on any atomless finite-mean `p`. -/
theorem realErrorFn_div_three_indistinguishablePartner_le {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ target : ℝ}
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) (htgt : target ∈ Ioc 0 (1 / 3)) :
    realErrorFn ((n : ℝ) / 3) δ (indistinguishablePartner p n δ target) ≤
      100 * errorFn n δ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_eq : (n : ℝ) / ((n : ℝ) / 3) = 3 := by field_simp [hn_pos.ne']
  exact realErrorFn_partner_le_of_ratio hp hn hδ0 hδ1 hld htgt (by positivity)
    (by linarith) (by linarith)

/-- Integer-indexed instance error bound `errorFn (n / 3) δ q ≤ 100 * errorFn n δ p` for
`q = indistinguishablePartner p n δ target` whenever `30 ≤ n` and `log (1 / δ) / n ≤ 1 / 45`. -/
theorem errorFn_div_three_indistinguishablePartner_le {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ target : ℝ}
    (hn30 : 30 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) (htgt : target ∈ Ioc 0 (1 / 3)) :
    errorFn (n / 3) δ (indistinguishablePartner p n δ target) ≤ 100 * errorFn n δ p := by
  set k := n / 3
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3k_le : (3 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 * k ≤ n by omega)
  have h3n_le : (3 : ℝ) * (n : ℝ) ≤ 10 * (k : ℝ) := by
    exact_mod_cast (show 3 * n ≤ 10 * k by omega)
  rw [errorFn_eq_realErrorFn]
  exact realErrorFn_partner_le_of_ratio hp (by omega) hδ0 hδ1 hld htgt hk_pos
    ((le_div_iff₀ hk_pos).mpr h3k_le)
    (by rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith)

/-- When `δ ≤ exp (-1)` and `log (1 / δ) / n ≤ 1 / 60`, `30 ≤ n` holds automatically and
`errorFn (n / 3) δ (indistinguishablePartner p n δ target) ≤ 100 * errorFn n δ p`. -/
theorem errorFn_div_three_indistinguishablePartner_le_of_le_exp_neg_one {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ target : ℝ}
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ_exp : δ ≤ Real.exp (-1))
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 60) (htgt : target ∈ Ioc 0 (1 / 3)) :
    errorFn (n / 3) δ (indistinguishablePartner p n δ target) ≤ 100 * errorFn n δ p := by
  have hδ1 : δ < 1 := hδ_exp.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hge : Real.exp 1 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    exact (mul_le_mul_of_nonneg_left hδ_exp (Real.exp_pos 1).le).trans_eq
      (by rw [← Real.exp_add]; simp)
  have hlog1 : 1 ≤ Real.log (1 / δ) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hge)
  have hn60 : (60 : ℝ) ≤ (n : ℝ) := by
    have := (div_le_div_iff₀ (Nat.cast_pos.mpr hn) (by norm_num : (0 : ℝ) < 60)).mp hld
    linarith
  have hn30 : 30 ≤ n := by have : 60 ≤ n := Nat.cast_le.mp hn60; omega
  exact errorFn_div_three_indistinguishablePartner_le hp hn30 hδ0 hδ1 (by linarith) htgt

/-! ### 7. Non-Vacuity Witness -/

/-- Non-vacuity witness verifying all partner mean-shift and instance error bounds on
`TauCeti.Probability.uniformMeasure 0 1` at `n = 120`, `δ = Real.exp (-2)` for both
`target = 1 / 8` and `target = 1 / 3`. -/
theorem exists_neighborhoodContainment_witness :
    ∃ p : Measure ℝ, IsAtomlessFiniteMeanDist p ∧
      |distMean (indistinguishablePartner p 120 (Real.exp (-2)) (1 / 8)) - distMean p| ≤
        errorFn 120 (Real.exp (-2)) p ∧
      |distMean (indistinguishablePartner p 120 (Real.exp (-2)) (1 / 3)) - distMean p| ≤
        errorFn 120 (Real.exp (-2)) p ∧
      realErrorFn ((120 : ℝ) / 3) (Real.exp (-2))
          (indistinguishablePartner p 120 (Real.exp (-2)) (1 / 8)) ≤
        100 * errorFn 120 (Real.exp (-2)) p ∧
      errorFn (120 / 3) (Real.exp (-2))
          (indistinguishablePartner p 120 (Real.exp (-2)) (1 / 3)) ≤
        100 * errorFn 120 (Real.exp (-2)) p := by
  have hp := isAtomlessFiniteMeanDist_uniformMeasure_zero_one
  have hlog : Real.log (1 / Real.exp (-2)) = 2 := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hδ0 : (0 : ℝ) < Real.exp (-2) := Real.exp_pos _
  have hδ1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hld : Real.log (1 / Real.exp (-2)) / (120 : ℝ) ≤ 1 / 60 := by rw [hlog]; norm_num
  exact ⟨TauCeti.Probability.uniformMeasure 0 1, hp,
    (indistinguishablePartner_mean_shift_le hp (by norm_num) hδ0 hδ1 (by linarith)
      ⟨by norm_num, by norm_num⟩).2,
    (indistinguishablePartner_mean_shift_le hp (by norm_num) hδ0 hδ1 (by linarith)
      ⟨by norm_num, by norm_num⟩).2,
    realErrorFn_div_three_indistinguishablePartner_le hp (by norm_num) hδ0 hδ1 (by linarith)
      ⟨by norm_num, by norm_num⟩,
    errorFn_div_three_indistinguishablePartner_le hp (by norm_num) hδ0 hδ1 (by linarith)
      ⟨by norm_num, by norm_num⟩⟩

end Papers.arxiv_2311_12784
