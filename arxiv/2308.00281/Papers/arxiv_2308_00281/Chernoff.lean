module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang, Wang Chi Cheung, "Online
   Stochastic Allocation of Reusable Resources", arXiv:2308.00281,
   https://arxiv.org/abs/2308.00281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Moments.Basic

/-!
# `[0, B]`-Scaled Multiplicative Chernoff Bounds (Appendix Lemma)

Formalizes the `[0, B]`-scaled multiplicative Chernoff inequalities stated in the Appendix of
Zhang and Cheung (`arXiv:2308.00281`, lines 606–640), together with the sharp upper-tail quadratic
domain `[0, 3]` and the linear Bennett rate lower bound for `u \ge 3`.

## Main declarations

- `chernoff_lower_tail_of_mem_Icc`, `chernoff_lower_tail_quantile_of_mem_Icc`: lower-tail
  multiplicative Chernoff inequalities for independent `[0, B]`-valued random variables.
- `chernoff_upper_tail_bennett_of_mem_Icc`, `chernoff_upper_tail_div_four_of_mem_Icc`,
  `chernoff_upper_tail_div_three_of_mem_Icc`, `chernoff_upper_tail_quantile_of_mem_Icc`,
  `linear_le_bennettRate_of_three_le`, `chernoff_upper_tail_pow_two_of_mem_Icc`: upper-tail
  multiplicative Chernoff inequalities across moderate (`\epsilon \in [0, 3]`) and large-deviation
  (`\epsilon \ge 3`, `\epsilon \ge 2e - 1`) regimes.

## Source correspondence

- `ieee_revision.tex`, Appendix Lemma (lines 606–640):
  `chernoff_lower_tail_of_mem_Icc`, `chernoff_lower_tail_quantile_of_mem_Icc`,
  `chernoff_upper_tail_bennett_of_mem_Icc`, `chernoff_upper_tail_div_four_of_mem_Icc`,
  `chernoff_upper_tail_quantile_of_mem_Icc`, `chernoff_upper_tail_pow_two_of_mem_Icc`.

## Formalization Notes

- Appendix Lemma (lines 622–633) states `Pr(X > \mu (1 + \epsilon)) < \exp(-\epsilon^2 \mu / (4B))`
  for all `\epsilon \in [0, 2e - 1]`, which fails on `\epsilon \in (4.1157\dots, 2e - 1]` (where
  the Bennett exponent `(1 + \epsilon) \ln(1 + \epsilon) - \epsilon` falls below `\epsilon^2 / 4`,
  reaching `2e \ln 2 + 1 \approx 4.768 < 4.921` at `\epsilon = 2e - 1`, refutable for i.i.d.
  Bernoulli sums at `\mu = 50`). We formalize non-strict `\le` on `\epsilon \in [0, 3]` (matching
  `Bennett` rate API and covering equality at `\epsilon = 0`), exact Bennett/exponential
  rates for `\epsilon > 3`, quantile bounds restricted to `\delta \in (0, 1]`, and the
  `[0, 2e - 1]` boundary counterexample in `ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory

section ScaledChernoff

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma nullMeasurableSet_le_sum {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (c : ℝ) :
    NullMeasurableSet {ω | ∑ i ∈ s, X i ω ≤ c} P := by
  have hmeas : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
    Finset.aemeasurable_fun_sum s hX
  exact hmeas.nullMeasurable measurableSet_Iic

private lemma nullMeasurableSet_ge_sum {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (c : ℝ) :
    NullMeasurableSet {ω | c ≤ ∑ i ∈ s, X i ω} P := by
  have hmeas : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
    Finset.aemeasurable_fun_sum s hX
  exact hmeas.nullMeasurable measurableSet_Ici

private lemma rescaled_unit_props
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {B : ℝ}
    (hB : 0 < B) (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h0B : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) :
    iIndepFun (fun i ω ↦ X i ω / B) P ∧
      (∀ i ∈ s, AEMeasurable (fun ω ↦ X i ω / B) P) ∧
      (∀ i ∈ s, ∀ᵐ ω ∂P, X i ω / B ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i ∈ s, P[fun ω ↦ X i ω / B] = (∑ i ∈ s, P[X i]) / B := by
  refine ⟨h_indep.comp (fun _ x ↦ x / B) (fun _ ↦ measurable_id.div_const B),
    fun i hi ↦ (hX i hi).div_const B, fun i hi ↦ ?_, ?_⟩
  · filter_upwards [h0B i hi] with ω hω
    exact ⟨div_nonneg hω.1 hB.le, (div_le_one hB).mpr hω.2⟩
  · simp only [integral_div, ← Finset.sum_div]

private lemma unit_exp_mul_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Real.exp (t * x) ≤ 1 + x * (Real.exp t - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  calc Real.exp (t * x) = Real.exp (x * t) := by ring_nf
    _ ≤ 1 - x + x * Real.exp t := h
    _ = 1 + x * (Real.exp t - 1) := by ring

private lemma integrable_exp_mul_of_mem_Icc [IsFiniteMeasure P] {Y : Ω → ℝ} {M : ℝ}
    (hY : AEMeasurable Y P) (hY_Icc : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) M) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * Y ω)) P := by
  refine Integrable.of_mem_Icc 0 (Real.exp (|t| * M)) (hY.const_mul t).exp ?_
  filter_upwards [hY_Icc] with ω hω
  refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
  calc t * Y ω ≤ |t| * Y ω := mul_le_mul_of_nonneg_right (le_abs_self t) hω.1
    _ ≤ |t| * M := mul_le_mul_of_nonneg_left hω.2 (abs_nonneg t)

private lemma unit_mgf_sum_le {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ Real.exp ((∑ i ∈ s, P[X i]) * (Real.exp t - 1)) := by
  have hP : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rw [h_indep.mgf_sum_of_aemeasurable hX, Finset.sum_mul, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i hi ↦ ?_
  have hint_X : Integrable (X i) P := Integrable.of_mem_Icc 0 1 (hX i hi) (h01 i hi)
  have hint_exp : Integrable (fun ω ↦ Real.exp (t * X i ω)) P :=
    integrable_exp_mul_of_mem_Icc (hX i hi) (h01 i hi) t
  have hint_rhs : Integrable (fun ω ↦ 1 + X i ω * (Real.exp t - 1)) P :=
    (integrable_const (1 : ℝ)).add (hint_X.mul_const (Real.exp t - 1))
  have hle : mgf (X i) P t ≤ 1 + P[X i] * (Real.exp t - 1) := by
    calc mgf (X i) P t = ∫ ω, Real.exp (t * X i ω) ∂P := rfl
      _ ≤ ∫ ω, (1 + X i ω * (Real.exp t - 1)) ∂P := by
          refine integral_mono_ae hint_exp hint_rhs ?_
          filter_upwards [h01 i hi] with ω hω using unit_exp_mul_le hω t
      _ = (∫ _ω, (1 : ℝ) ∂P) + ∫ ω, X i ω * (Real.exp t - 1) ∂P :=
          integral_add (integrable_const 1) (hint_X.mul_const _)
      _ = 1 + P[X i] * (Real.exp t - 1) := by
          simp [integral_mul_const]
  exact hle.trans (by simpa [add_comm] using Real.add_one_le_exp (P[X i] * (Real.exp t - 1)))

private lemma unit_upper_tail_bennett {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    {δ : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * ∑ i ∈ s, P[X i] ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * bennettRate δ) := by
  have hP : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set μ : ℝ := ∑ i ∈ s, P[X i]
  set t : ℝ := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P := Finset.aemeasurable_fun_sum s hX
  have hS_Icc : ∀ᵐ ω ∂P, ∑ i ∈ s, X i ω ∈ Set.Icc (0 : ℝ) (s.card : ℝ) := by
    filter_upwards [(Filter.eventually_all_finset s).2 h01] with ω hω
    exact ⟨Finset.sum_nonneg fun i hi ↦ (hω i hi).1, by
      simpa using Finset.sum_le_card_nsmul s (fun i ↦ X i ω) 1 fun i hi ↦ (hω i hi).2⟩
  calc P.real {ω | (1 + δ) * μ ≤ ∑ i ∈ s, X i ω}
      ≤ Real.exp (-t * ((1 + δ) * μ)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t :=
        measure_ge_le_exp_mul_mgf ((1 + δ) * μ) ht (integrable_exp_mul_of_mem_Icc hS_meas hS_Icc t)
    _ ≤ Real.exp (-t * ((1 + δ) * μ)) * Real.exp (μ * (Real.exp t - 1)) := by
        gcongr
        exact unit_mgf_sum_le h_indep hX h01 t
    _ = Real.exp (-μ * bennettRate δ) := by
        rw [← Real.exp_add]
        congr 1
        have hexp : Real.exp t = 1 + δ := Real.exp_log (by linarith)
        rw [hexp, bennettRate_def]
        dsimp only [t]
        ring

private lemma unit_upper_tail_bernstein {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    {δ : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * ∑ i ∈ s, P[X i] ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  refine (unit_upper_tail_bennett h_indep hX h01 hδ).trans (Real.exp_le_exp.mpr ?_)
  have hμ : 0 ≤ ∑ i ∈ s, P[X i] := by
    refine Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ?_
    filter_upwards [h01 i hi] with ω hω using hω.1
  have hrate := bernstein_rate_le_bennettRate hδ
  have hmul : (∑ i ∈ s, P[X i]) * (δ ^ 2 / (2 * (1 + δ / 3))) ≤
      (∑ i ∈ s, P[X i]) * bennettRate δ := mul_le_mul_of_nonneg_left hrate hμ
  have halg : -(∑ i ∈ s, P[X i]) * δ ^ 2 / (2 + 2 * δ / 3) =
      -((∑ i ∈ s, P[X i]) * (δ ^ 2 / (2 * (1 + δ / 3)))) := by ring
  linarith

private lemma unit_upper_tail_div_three {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    {δ : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * ∑ i ∈ s, P[X i] ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * δ ^ 2 / 3) := by
  refine (unit_upper_tail_bernstein h_indep hX h01 hδ0).trans (Real.exp_le_exp.mpr ?_)
  have hμ : 0 ≤ ∑ i ∈ s, P[X i] := by
    refine Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ?_
    filter_upwards [h01 i hi] with ω hω using hω.1
  have hden : 2 + 2 * δ / 3 ≤ 3 := by linarith
  have hdiv : (∑ i ∈ s, P[X i]) * δ ^ 2 / 3 ≤ (∑ i ∈ s, P[X i]) * δ ^ 2 / (2 + 2 * δ / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have halg1 : -(∑ i ∈ s, P[X i]) * δ ^ 2 / (2 + 2 * δ / 3) =
      -((∑ i ∈ s, P[X i]) * δ ^ 2 / (2 + 2 * δ / 3)) := by ring
  have halg2 : -(∑ i ∈ s, P[X i]) * δ ^ 2 / 3 = -((∑ i ∈ s, P[X i]) * δ ^ 2 / 3) := by ring
  linarith

private lemma unit_lower_tail {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * ∑ i ∈ s, P[X i]} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * δ ^ 2 / 2) := by
  have hP : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set μ : ℝ := ∑ i ∈ s, P[X i]
  have hμ : 0 ≤ μ := by
    refine Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ?_
    filter_upwards [h01 i hi] with ω hω using hω.1
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P := Finset.aemeasurable_fun_sum s hX
  have hS_Icc : ∀ᵐ ω ∂P, ∑ i ∈ s, X i ω ∈ Set.Icc (0 : ℝ) (s.card : ℝ) := by
    filter_upwards [(Filter.eventually_all_finset s).2 h01] with ω hω
    exact ⟨Finset.sum_nonneg fun i hi ↦ (hω i hi).1, by
      simpa using Finset.sum_le_card_nsmul s (fun i ↦ X i ω) 1 fun i hi ↦ (hω i hi).2⟩
  rcases hμ.eq_or_lt with hμ0 | hμ_pos
  · rw [← hμ0]
    simp
  · rcases lt_trichotomy δ 1 with hδ1 | rfl | hδ1
    · set t : ℝ := Real.log (1 - δ)
      have ht : t ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      calc P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * μ}
          ≤ Real.exp (-t * ((1 - δ) * μ)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t :=
            measure_le_le_exp_mul_mgf ((1 - δ) * μ) ht
              (integrable_exp_mul_of_mem_Icc hS_meas hS_Icc t)
        _ ≤ Real.exp (-t * ((1 - δ) * μ)) * Real.exp (μ * (Real.exp t - 1)) := by
            gcongr
            exact unit_mgf_sum_le h_indep hX h01 t
        _ = Real.exp (-μ * bennettRate (-δ)) := by
            rw [← Real.exp_add]
            congr 1
            have hexp : Real.exp t = 1 - δ := Real.exp_log (by linarith)
            rw [hexp, bennettRate_def]
            dsimp only [t]
            have hsub : 1 + -δ = 1 - δ := by ring
            rw [hsub]
            ring
        _ ≤ Real.exp (-μ * δ ^ 2 / 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hrate := sq_div_two_le_bennettRate_neg hδ hδ1
            have hmul : μ * (δ ^ 2 / 2) ≤ μ * bennettRate (-δ) :=
              mul_le_mul_of_nonneg_left hrate hμ_pos.le
            linarith
    · set t : ℝ := -Real.log 2
      have ht : t ≤ 0 := neg_nonpos.mpr (Real.log_nonneg (by norm_num))
      have hset : {ω | ∑ i ∈ s, X i ω ≤ (1 - 1) * μ} = {ω | ∑ i ∈ s, X i ω ≤ 0} := by
        simp
      rw [hset]
      calc P.real {ω | ∑ i ∈ s, X i ω ≤ 0}
          ≤ Real.exp (-t * 0) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t :=
            measure_le_le_exp_mul_mgf 0 ht (integrable_exp_mul_of_mem_Icc hS_meas hS_Icc t)
        _ ≤ Real.exp (-t * 0) * Real.exp (μ * (Real.exp t - 1)) := by
            gcongr
            exact unit_mgf_sum_le h_indep hX h01 t
        _ = Real.exp (-μ * 1 ^ 2 / 2) := by
            rw [mul_zero, Real.exp_zero, one_mul]
            congr 1
            have hexp : Real.exp t = (2 : ℝ)⁻¹ := by
              dsimp only [t]
              rw [Real.exp_neg, Real.exp_log (by norm_num)]
            rw [hexp]
            ring
    · have hneg : (1 - δ) * μ < 0 := mul_neg_of_neg_of_pos (by linarith) hμ_pos
      have hm0 : P {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * μ} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hS_Icc.mono fun _ h ↦ h.1))
        simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
        linarith
      rw [measureReal_def, hm0]
      simp [(Real.exp_pos _).le]

/-- Lower-tail multiplicative Chernoff inequality for independent random variables in `[0, B]`
(`B > 0`): `P(\sum_{i \in s} X_i \le (1 - \epsilon) \mu) \le \exp(-\epsilon^2 \mu / (2 B))`
for all `\epsilon \ge 0`, where `\mu = \sum_{i \in s} \mathbb{E}[X_i]`. -/
theorem chernoff_lower_tail_of_mem_Icc
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {B ε : ℝ}
    (hB : 0 < B) (hε : 0 ≤ ε)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h0B : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - ε) * ∑ i ∈ s, P[X i]} ≤
      Real.exp (-(ε ^ 2 * ∑ i ∈ s, P[X i]) / (2 * B)) := by
  obtain ⟨hY_indep, hY_meas, hY_Icc, hmean⟩ := rescaled_unit_props h_indep hB hX h0B
  have hbound := unit_lower_tail hY_indep hY_meas hY_Icc hε
  have hset : {ω | ∑ i ∈ s, X i ω ≤ (1 - ε) * ∑ i ∈ s, P[X i]} =
      {ω | ∑ i ∈ s, X i ω / B ≤ (1 - ε) * ∑ i ∈ s, P[fun ω ↦ X i ω / B]} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← Finset.sum_div, hmean, mul_div_assoc',
      div_le_div_iff_of_pos_right hB]
  rw [hset]
  refine hbound.trans_eq ?_
  rw [hmean]
  congr 1
  field_simp [hB.ne']

/-- Lower-tail quantile form of the `[0, B]` Chernoff bound: for `0 < \delta \le 1`, with
probability at least `1 - \delta`, `\sum_{i \in s} X_i \ge \mu - \sqrt{2 \mu B \ln(1/\delta)}`. -/
theorem chernoff_lower_tail_quantile_of_mem_Icc
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {B δ : ℝ}
    (hB : 0 < B) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h0B : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) :
    1 - δ ≤ P.real {ω | ∑ i ∈ s, P[X i] -
        Real.sqrt (2 * (∑ i ∈ s, P[X i]) * B * Real.log (1 / δ)) ≤
      ∑ i ∈ s, X i ω} := by
  have hP : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set μ : ℝ := ∑ i ∈ s, P[X i]
  have hμ : 0 ≤ μ := by
    refine Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ?_
    filter_upwards [h0B i hi] with ω hω using hω.1
  rcases hμ.eq_or_lt with hμ0 | hμ_pos
  · have hae : ∀ᵐ ω ∂P, 0 ≤ ∑ i ∈ s, X i ω := by
      filter_upwards [(Filter.eventually_all_finset s).2 h0B] with ω hω
      exact Finset.sum_nonneg fun i hi ↦ (hω i hi).1
    have hge1 : P.real {ω | μ - Real.sqrt (2 * μ * B * Real.log (1 / δ)) ≤
        ∑ i ∈ s, X i ω} = 1 := by
      have hset : {ω | μ - Real.sqrt (2 * μ * B * Real.log (1 / δ)) ≤ ∑ i ∈ s, X i ω} =
          {ω | (0 : ℝ) ≤ ∑ i ∈ s, X i ω} := by
        rw [← hμ0]
        ext ω
        simp
      rw [hset]
      have hnull : P.real {ω | ∑ i ∈ s, X i ω < 0} = 0 := by
        rw [measureReal_def]
        have hm0 : P {ω | ∑ i ∈ s, X i ω < 0} = 0 := by
          rw [ae_iff] at hae
          convert hae using 2
          ext ω; simp
        simp [hm0]
      have hcompl : {ω | (0 : ℝ) ≤ ∑ i ∈ s, X i ω} = {ω | ∑ i ∈ s, X i ω < 0}ᶜ := by
        ext ω; simp [Set.mem_compl_iff]
      have hlt_null : NullMeasurableSet {ω | ∑ i ∈ s, X i ω < 0} P := by
        have : {ω | ∑ i ∈ s, X i ω < 0} = {ω | (0 : ℝ) ≤ ∑ i ∈ s, X i ω}ᶜ := by
          ext ω; simp [Set.mem_compl_iff]
        rw [this]
        exact (nullMeasurableSet_ge_sum hX 0).compl
      rw [hcompl, measureReal_compl₀ hlt_null, probReal_univ, hnull, sub_zero]
    linarith
  · set ε : ℝ := Real.sqrt (2 * B * Real.log (1 / δ) / μ)
    have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have hε : 0 ≤ ε := Real.sqrt_nonneg _
    have htail := chernoff_lower_tail_of_mem_Icc h_indep hB hε hX h0B
    have hε_sq : ε ^ 2 = 2 * B * Real.log (1 / δ) / μ :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hB.le) hlog) hμ_pos.le)
    have hexp_eq : Real.exp (-(ε ^ 2 * μ) / (2 * B)) = δ := by
      have harg : -(ε ^ 2 * μ) / (2 * B) = Real.log δ := by
        rw [hε_sq, div_mul_cancel₀ _ hμ_pos.ne']
        have : -(2 * B * Real.log (1 / δ)) / (2 * B) = -Real.log (1 / δ) := by
          field_simp [hB.ne']
        rw [this, one_div, Real.log_inv, neg_neg]
      rw [harg, Real.exp_log hδ0]
    have hthr : μ - Real.sqrt (2 * μ * B * Real.log (1 / δ)) = (1 - ε) * μ := by
      have hsq : Real.sqrt (2 * μ * B * Real.log (1 / δ)) = ε * μ := by
        rw [← Real.sqrt_sq (mul_nonneg hε hμ_pos.le), mul_pow, hε_sq]
        congr 1
        field_simp [hμ_pos.ne']
      rw [hsq]; ring
    have hbad : P.real {ω | ∑ i ∈ s, X i ω < μ -
        Real.sqrt (2 * μ * B * Real.log (1 / δ))} ≤ δ := by
      refine (measureReal_mono ?_).trans (htail.trans_eq hexp_eq)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith [hthr]
    have hcompl : {ω | μ - Real.sqrt (2 * μ * B * Real.log (1 / δ)) ≤ ∑ i ∈ s, X i ω} =
        {ω | ∑ i ∈ s, X i ω < μ - Real.sqrt (2 * μ * B * Real.log (1 / δ))}ᶜ := by
      ext ω; simp [Set.mem_compl_iff]
    have hnull_compl : NullMeasurableSet {ω | ∑ i ∈ s, X i ω < μ -
        Real.sqrt (2 * μ * B * Real.log (1 / δ))} P := by
      have : {ω | ∑ i ∈ s, X i ω < μ - Real.sqrt (2 * μ * B * Real.log (1 / δ))} =
          {ω | μ - Real.sqrt (2 * μ * B * Real.log (1 / δ)) ≤ ∑ i ∈ s, X i ω}ᶜ := by
        rw [hcompl, compl_compl]
      rw [this]
      exact (nullMeasurableSet_ge_sum hX _).compl
    rw [hcompl, measureReal_compl₀ hnull_compl, probReal_univ]
    linarith

/-- Upper-tail Bennett-rate multiplicative Chernoff inequality for `[0, B]`-valued independent
variables (`B > 0`): `P(\sum_{i \in s} X_i \ge (1 + \epsilon) \mu) \le
\exp(-\mu \cdot \mathrm{bennettRate} \epsilon / B)`. -/
theorem chernoff_upper_tail_bennett_of_mem_Icc
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {B ε : ℝ}
    (hB : 0 < B) (hε : 0 ≤ ε)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h0B : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) :
    P.real {ω | (1 + ε) * ∑ i ∈ s, P[X i] ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-((∑ i ∈ s, P[X i]) * bennettRate ε) / B) := by
  obtain ⟨hY_indep, hY_meas, hY_Icc, hmean⟩ := rescaled_unit_props h_indep hB hX h0B
  have hbound := unit_upper_tail_bennett hY_indep hY_meas hY_Icc hε
  have hset : {ω | (1 + ε) * ∑ i ∈ s, P[X i] ≤ ∑ i ∈ s, X i ω} =
      {ω | (1 + ε) * ∑ i ∈ s, P[fun ω ↦ X i ω / B] ≤ ∑ i ∈ s, X i ω / B} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← Finset.sum_div, hmean, mul_div_assoc',
      div_le_div_iff_of_pos_right hB]
  rw [hset]
  refine hbound.trans_eq ?_
  rw [hmean]
  congr 1
  ring

/-- Upper-tail `/ (4 B)` multiplicative Chernoff inequality on the exact valid interval
`\epsilon \in [0, 3]` (where `2 + 2 \epsilon / 3 \le 4`):
`P(\sum X_i \ge (1 + \epsilon) \mu) \le \exp(-\epsilon^2 \mu / (4 B))`. -/
theorem chernoff_upper_tail_div_four_of_mem_Icc
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {B ε : ℝ}
    (hB : 0 < B) (hε0 : 0 ≤ ε) (hε3 : ε ≤ 3)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h0B : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) :
    P.real {ω | (1 + ε) * ∑ i ∈ s, P[X i] ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(ε ^ 2 * ∑ i ∈ s, P[X i]) / (4 * B)) := by
  obtain ⟨hY_indep, hY_meas, hY_Icc, hmean⟩ := rescaled_unit_props h_indep hB hX h0B
  have hbound := unit_upper_tail_bernstein hY_indep hY_meas hY_Icc hε0
  have hset : {ω | (1 + ε) * ∑ i ∈ s, P[X i] ≤ ∑ i ∈ s, X i ω} =
      {ω | (1 + ε) * ∑ i ∈ s, P[fun ω ↦ X i ω / B] ≤ ∑ i ∈ s, X i ω / B} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← Finset.sum_div, hmean, mul_div_assoc',
      div_le_div_iff_of_pos_right hB]
  rw [hset]
  refine hbound.trans ?_
  rw [hmean]
  refine Real.exp_le_exp.mpr ?_
  have hμ : 0 ≤ ∑ i ∈ s, P[X i] := by
    refine Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ?_
    filter_upwards [h0B i hi] with ω hω using hω.1
  have hden : 2 + 2 * ε / 3 ≤ 4 := by linarith
  have hdiv : (∑ i ∈ s, P[X i]) / B * ε ^ 2 / 4 ≤
      (∑ i ∈ s, P[X i]) / B * ε ^ 2 / (2 + 2 * ε / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have halg1 : -((∑ i ∈ s, P[X i]) / B) * ε ^ 2 / (2 + 2 * ε / 3) =
      -((∑ i ∈ s, P[X i]) / B * ε ^ 2 / (2 + 2 * ε / 3)) := by ring
  have halg2 : -(ε ^ 2 * ∑ i ∈ s, P[X i]) / (4 * B) =
      -((∑ i ∈ s, P[X i]) / B * ε ^ 2 / 4) := by field_simp [hB.ne']
  linarith

/-- Upper-tail `/ (3 B)` multiplicative Chernoff inequality for `\epsilon \in [0, 1]`. -/
theorem chernoff_upper_tail_div_three_of_mem_Icc
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {B ε : ℝ}
    (hB : 0 < B) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h0B : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) :
    P.real {ω | (1 + ε) * ∑ i ∈ s, P[X i] ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(ε ^ 2 * ∑ i ∈ s, P[X i]) / (3 * B)) := by
  obtain ⟨hY_indep, hY_meas, hY_Icc, hmean⟩ := rescaled_unit_props h_indep hB hX h0B
  have hbound := unit_upper_tail_div_three hY_indep hY_meas hY_Icc hε0 hε1
  have hset : {ω | (1 + ε) * ∑ i ∈ s, P[X i] ≤ ∑ i ∈ s, X i ω} =
      {ω | (1 + ε) * ∑ i ∈ s, P[fun ω ↦ X i ω / B] ≤ ∑ i ∈ s, X i ω / B} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← Finset.sum_div, hmean, mul_div_assoc',
      div_le_div_iff_of_pos_right hB]
  rw [hset]
  refine hbound.trans_eq ?_
  rw [hmean]
  congr 1
  field_simp [hB.ne']

/-- Upper-tail quantile form of the `[0, B]` Chernoff bound on the valid quadratic regime
`\exp(-9 \mu / (4 B)) \le \delta \le 1`. -/
theorem chernoff_upper_tail_quantile_of_mem_Icc
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {B δ : ℝ}
    (hB : 0 < B) (hδ0 : Real.exp (-9 * (∑ i ∈ s, P[X i]) / (4 * B)) ≤ δ) (hδ1 : δ ≤ 1)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h0B : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) :
    1 - δ ≤ P.real {ω | ∑ i ∈ s, X i ω ≤ ∑ i ∈ s, P[X i] +
        Real.sqrt (4 * (∑ i ∈ s, P[X i]) * B * Real.log (1 / δ))} := by
  have hP : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hδ_pos : 0 < δ := lt_of_lt_of_le (Real.exp_pos _) hδ0
  set μ : ℝ := ∑ i ∈ s, P[X i]
  have hμ : 0 ≤ μ := by
    refine Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ?_
    filter_upwards [h0B i hi] with ω hω using hω.1
  rcases hμ.eq_or_lt with hμ0 | hμ_pos
  · have hμ_zero : μ = 0 := hμ0.symm
    have hae0 : ∀ᵐ ω ∂P, ∑ i ∈ s, X i ω ≤ 0 := by
      have hae_nn : ∀ᵐ ω ∂P, 0 ≤ ∑ i ∈ s, X i ω := by
        filter_upwards [(Filter.eventually_all_finset s).2 h0B] with ω hω
        exact Finset.sum_nonneg fun i hi ↦ (hω i hi).1
      have hXint : ∀ i ∈ s, Integrable (X i) P :=
        fun i hi ↦ Integrable.of_mem_Icc 0 B (hX i hi) (h0B i hi)
      have hint_zero : P[fun ω ↦ ∑ i ∈ s, X i ω] = 0 := by
        rw [integral_finsetSum s hXint]
        exact hμ_zero
      have hae_eq0 : ∀ᵐ ω ∂P, ∑ i ∈ s, X i ω = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hae_nn (integrable_finsetSum s hXint)).mp hint_zero
      exact hae_eq0.mono fun _ hω ↦ hω.le
    have hnull : P.real {ω | 0 < ∑ i ∈ s, X i ω} = 0 := by
      rw [measureReal_def]
      have hm0 : P {ω | 0 < ∑ i ∈ s, X i ω} = 0 := by
        rw [ae_iff] at hae0
        convert hae0 using 2
        ext ω; simp
      simp [hm0]
    have hcompl : {ω | ∑ i ∈ s, X i ω ≤ μ + Real.sqrt (4 * μ * B * Real.log (1 / δ))} =
        {ω | 0 < ∑ i ∈ s, X i ω}ᶜ := by
      rw [hμ_zero]
      ext ω
      simp
    have hcompl_null : NullMeasurableSet {ω | 0 < ∑ i ∈ s, X i ω} P := by
      have : {ω | 0 < ∑ i ∈ s, X i ω} = {ω | ∑ i ∈ s, X i ω ≤ 0}ᶜ := by
        ext ω; simp [Set.mem_compl_iff]
      rw [this]
      exact (nullMeasurableSet_le_sum hX 0).compl
    rw [hcompl, measureReal_compl₀ hcompl_null, probReal_univ, hnull]
    linarith
  · set ε : ℝ := Real.sqrt (4 * B * Real.log (1 / δ) / μ)
    have hlog_pos : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ_pos).mpr hδ1)
    have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
    have hlog_le : Real.log (1 / δ) ≤ 9 * μ / (4 * B) := by
      rw [one_div, Real.log_inv]
      have hlog_exp : -9 * μ / (4 * B) ≤ Real.log δ := (Real.le_log_iff_exp_le hδ_pos).mpr hδ0
      have : -(9 * μ / (4 * B)) = -9 * μ / (4 * B) := by ring
      linarith
    have hε3 : ε ≤ 3 := by
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
      rw [div_le_iff₀ hμ_pos]
      calc 4 * B * Real.log (1 / δ) ≤ 4 * B * (9 * μ / (4 * B)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 3 ^ 2 * μ := by field_simp [hB.ne']; ring
    have htail := chernoff_upper_tail_div_four_of_mem_Icc h_indep hB hε0 hε3 hX h0B
    have hε_sq : ε ^ 2 = 4 * B * Real.log (1 / δ) / μ :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hB.le) hlog_pos) hμ_pos.le)
    have hexp_eq : Real.exp (-(ε ^ 2 * μ) / (4 * B)) = δ := by
      have harg : -(ε ^ 2 * μ) / (4 * B) = Real.log δ := by
        rw [hε_sq, div_mul_cancel₀ _ hμ_pos.ne']
        have : -(4 * B * Real.log (1 / δ)) / (4 * B) = -Real.log (1 / δ) := by
          field_simp [hB.ne']
        rw [this, one_div, Real.log_inv, neg_neg]
      rw [harg, Real.exp_log hδ_pos]
    have hthr : μ + Real.sqrt (4 * μ * B * Real.log (1 / δ)) = (1 + ε) * μ := by
      have hsq : Real.sqrt (4 * μ * B * Real.log (1 / δ)) = ε * μ := by
        rw [← Real.sqrt_sq (mul_nonneg hε0 hμ_pos.le), mul_pow, hε_sq]
        congr 1
        field_simp [hμ_pos.ne']
      rw [hsq]; ring
    have hbad : P.real {ω | μ + Real.sqrt (4 * μ * B * Real.log (1 / δ)) <
        ∑ i ∈ s, X i ω} ≤ δ := by
      refine (measureReal_mono ?_).trans (htail.trans_eq hexp_eq)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith [hthr]
    have hcompl : {ω | ∑ i ∈ s, X i ω ≤ μ + Real.sqrt (4 * μ * B * Real.log (1 / δ))} =
        {ω | μ + Real.sqrt (4 * μ * B * Real.log (1 / δ)) < ∑ i ∈ s, X i ω}ᶜ := by
      ext ω; simp [Set.mem_compl_iff]
    have hnull_compl : NullMeasurableSet {ω | μ + Real.sqrt (4 * μ * B * Real.log (1 / δ)) <
        ∑ i ∈ s, X i ω} P := by
      have : {ω | μ + Real.sqrt (4 * μ * B * Real.log (1 / δ)) < ∑ i ∈ s, X i ω} =
          {ω | ∑ i ∈ s, X i ω ≤ μ + Real.sqrt (4 * μ * B * Real.log (1 / δ))}ᶜ := by
        ext ω; simp [Set.mem_compl_iff]
      rw [this]
      exact (nullMeasurableSet_le_sum hX _).compl
    rw [hcompl, measureReal_compl₀ hnull_compl, probReal_univ]
    linarith

/-- Lower bound `bennettRate u \ge (\ln 4 - 1) u` for all `u \ge 3`, used in the large-deviation
regime without dividing by `2e - 1`. -/
lemma linear_le_bennettRate_of_three_le {u : ℝ} (hu : 3 ≤ u) :
    (Real.log 4 - 1) * u ≤ bennettRate u := by
  have hlog : Real.log 4 ≤ Real.log (1 + u) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [bennettRate_def]
  have h1 : (1 + u) * Real.log 4 ≤ (1 + u) * Real.log (1 + u) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  linarith

/-- Exponential base-2 tail bound for `\epsilon \ge 2e - 1` (`P(\sum X_i \ge (1 + \epsilon)\mu)
\le 2^{- (1 + \epsilon) \mu / B}`). -/
theorem chernoff_upper_tail_pow_two_of_mem_Icc
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {B ε : ℝ}
    (hB : 0 < B) (hε : 2 * Real.exp 1 - 1 ≤ ε)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h0B : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) :
    P.real {ω | (1 + ε) * ∑ i ∈ s, P[X i] ≤ ∑ i ∈ s, X i ω} ≤
      (2 : ℝ) ^ (-((1 + ε) * ∑ i ∈ s, P[X i]) / B) := by
  refine (chernoff_upper_tail_bennett_of_mem_Icc h_indep hB (by linarith [Real.add_one_le_exp 1])
    hX h0B).trans ?_
  have hμ : 0 ≤ ∑ i ∈ s, P[X i] := by
    refine Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ?_
    filter_upwards [h0B i hi] with ω hω using hω.1
  have hlog2e : Real.log (2 * Real.exp 1) ≤ Real.log (1 + ε) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog_eq : Real.log (2 * Real.exp 1) = Real.log 2 + 1 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
  have hrate : (1 + ε) * Real.log 2 ≤ bennettRate ε := by
    rw [bennettRate_def]
    have hmul : (1 + ε) * (Real.log 2 + 1) ≤ (1 + ε) * Real.log (1 + ε) :=
      mul_le_mul_of_nonneg_left (hlog_eq ▸ hlog2e) (by linarith [Real.add_one_le_exp 1])
    linarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.mpr ?_
  have hdiv : (∑ i ∈ s, P[X i]) * ((1 + ε) * Real.log 2) / B ≤
      (∑ i ∈ s, P[X i]) * bennettRate ε / B :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrate hμ) hB.le
  have halg1 : -((∑ i ∈ s, P[X i]) * bennettRate ε) / B =
      -((∑ i ∈ s, P[X i]) * bennettRate ε / B) := by ring
  have halg2 : Real.log 2 * (-((1 + ε) * ∑ i ∈ s, P[X i]) / B) =
      -((∑ i ∈ s, P[X i]) * ((1 + ε) * Real.log 2) / B) := by ring
  linarith

end ScaledChernoff

end Papers.arxiv_2308_00281
