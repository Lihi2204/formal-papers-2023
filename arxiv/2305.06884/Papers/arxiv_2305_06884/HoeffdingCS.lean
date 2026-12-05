module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar, Ziyu Xu, Zachary C. Lipton, Pierre J. Liang, and Aaditya Ramdas,
"Risk-limiting Financial Audits via Weighted Sampling without Replacement", arXiv:2305.06884 (v1),
https://arxiv.org/abs/2305.06884. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Statistics.Sequential.ConfidenceSequence
public import Papers.arxiv_2305_06884.AnalyticFoundations
public import Papers.arxiv_2305_06884.WoRSpaceModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.FinCases

/-!
# Closed-Form Hoeffding Confidence Sequences and Waudby-Smith–Ramdas Recovery

This module formalizes the closed-form Hoeffding confidence sequence and the uniform unweighted
sampling recovery from `arXiv:2305.06884v1` under standard Lean axioms:

1. **Cumulative WoR estimators**: `worMeanEst`, `worWeightedMeanEst`,
   `worMeanEst_stronglyMeasurable`, `worWeightedMeanEst_stronglyMeasurable`, and
   `worWeightedMeanEst_const_one`.
2. **Hoeffding nonnegative supermartingale**: `hoeffdingNSM`, `hoeffdingNSM_eq_stepEst`,
   `prop_hoeffding_nsm` (proved via predictable truncation and monotone convergence without
   boundedness or integrability assumptions on `lam` or `c`), and
   `hoeffdingNSM_neg_isTestSupermartingale`.
3. **Closed-form Hoeffding CS**: `hoeffdingCS`, `mem_hoeffdingCS_iff`,
   `hoeffdingCS_isAuditConfidenceSeq`, and `hoeffdingCS_isRLFA`.
4. **Uniform unweighted recovery (Waudby-Smith and Ramdas 2020)**: `wsrHoeffdingNSM`,
   `wsrHoeffdingCenter`, `wsrHoeffdingCS`, `wsr_hoeffdingNSM_eq`, `wsr_hoeffdingCenter_eq`,
   `wsr_hoeffdingCS_eq`, and `wsrHoeffdingCS_isAuditConfidenceSeq`.
5. **Non-vacuity witness on `WoRSpace 3`**: `propMScaleBound` and
   `benchmarkHoeffdingCS_nonvacuity` on `benchmarkPropMMeasure` for `benchmarkAuditPop3`.

## Main declarations

- `Papers.arxiv_2305_06884.worMeanEst`, `Papers.arxiv_2305_06884.worWeightedMeanEst`,
  `Papers.arxiv_2305_06884.worWeightedMeanEst_const_one`.
- `Papers.arxiv_2305_06884.hoeffdingNSM`, `Papers.arxiv_2305_06884.prop_hoeffding_nsm`,
  `Papers.arxiv_2305_06884.hoeffdingNSM_neg_isTestSupermartingale`.
- `Papers.arxiv_2305_06884.hoeffdingCS`, `Papers.arxiv_2305_06884.mem_hoeffdingCS_iff`,
  `Papers.arxiv_2305_06884.hoeffdingCS_isAuditConfidenceSeq`,
  `Papers.arxiv_2305_06884.hoeffdingCS_isRLFA`.
- `Papers.arxiv_2305_06884.wsrHoeffdingNSM`, `Papers.arxiv_2305_06884.wsrHoeffdingCenter`,
  `Papers.arxiv_2305_06884.wsrHoeffdingCS`, `Papers.arxiv_2305_06884.wsr_hoeffdingNSM_eq`,
  `Papers.arxiv_2305_06884.wsr_hoeffdingCenter_eq`,
  `Papers.arxiv_2305_06884.wsr_hoeffdingCS_eq`,
  `Papers.arxiv_2305_06884.wsrHoeffdingCS_isAuditConfidenceSeq`.
- `Papers.arxiv_2305_06884.propMScaleBound`,
  `Papers.arxiv_2305_06884.benchmarkHoeffdingCS_nonvacuity`.

## Source correspondence

From `tex/appendix.tex`:

- Section D (`\label{sec:hoeffding-empirical-bernstein}`, lines 94–100): `worMeanEst`,
  `worWeightedMeanEst`, `worWeightedMeanEst_const_one`.
- Section D.1 (`\label{subsec:hoeffding-cs}`, lines 100–124): `hoeffdingNSM`,
  `prop_hoeffding_nsm`, `hoeffdingCS`,
  `hoeffdingCS_isAuditConfidenceSeq`, `hoeffdingCS_isRLFA`.
- Section E (`\label{sec:HoefEBComparison}`, lines 192–214): `wsrHoeffdingNSM`,
  `wsrHoeffdingCenter`, `wsrHoeffdingCS`, `wsr_hoeffdingNSM_eq`, `wsr_hoeffdingCenter_eq`,
  `wsr_hoeffdingCS_eq`, `wsrHoeffdingCS_isAuditConfidenceSeq`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_06884

noncomputable section

/-! ### 1. Cumulative WoR mean estimators -/

section CumulativeEstimators

/-- Unweighted cumulative step estimator `\widehat{\mu}_t = (\sum_{i=1}^t \widehat{m}_i) / t`. -/
def worMeanEst {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.Icc 1 t, worStepEst pop I q i ω) / (t : ℝ)

/-- Definitional equality for `worMeanEst`. -/
@[grind =]
lemma worMeanEst_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (t : ℕ) (ω : Ω) :
    worMeanEst pop I q t ω = (∑ i ∈ Finset.Icc 1 t, worStepEst pop I q i ω) / (t : ℝ) := rfl

@[simp, grind =]
lemma worMeanEst_zero {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (ω : Ω) : worMeanEst pop I q 0 ω = 0 := by simp [worMeanEst_def]

/-- Weighted cumulative step estimator `\widehat{\mu}_t(\lambda_1^t)`. -/
def worWeightedMeanEst {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.Icc 1 t, lam i ω * worStepEst pop I q i ω) / (∑ i ∈ Finset.Icc 1 t, lam i ω)

/-- Definitional equality for `worWeightedMeanEst`. -/
@[grind =]
lemma worWeightedMeanEst_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    worWeightedMeanEst pop I q lam t ω =
      (∑ i ∈ Finset.Icc 1 t, lam i ω * worStepEst pop I q i ω) /
        (∑ i ∈ Finset.Icc 1 t, lam i ω) := rfl

@[simp, grind =]
lemma worWeightedMeanEst_zero {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam : ℕ → Ω → ℝ) (ω : Ω) :
    worWeightedMeanEst pop I q lam 0 ω = 0 := by simp [worWeightedMeanEst_def]

/-- Setting `lam _ _ = 1` specializes `worWeightedMeanEst` to `worMeanEst` for all `t : ℕ`. -/
theorem worWeightedMeanEst_const_one {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (t : ℕ) (ω : Ω) :
    worWeightedMeanEst pop I q (fun _ _ ↦ 1) t ω = worMeanEst pop I q t ω := by
  simp only [worWeightedMeanEst_def, worMeanEst_def, one_mul, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul, mul_one]
  cases t <;> simp

/-- Under `IsSequentialWoRSampling`, `worMeanEst` is `ℱ t`-strongly measurable for `t ≤ N`. -/
theorem worMeanEst_stronglyMeasurable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} (hWoR : IsSequentialWoRSampling ℱ P I q) {t : ℕ} (ht : t ≤ N) :
    StronglyMeasurable[ℱ t] (worMeanEst pop I q t) := by
  refine (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_).div stronglyMeasurable_const
  exact (worStepEst_stronglyMeasurable hWoR (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans ht⟩)).mono
      (ℱ.mono (Finset.mem_Icc.mp hi).2)

/-- Under `IsSequentialWoRSampling` and predictable `lam`, `worWeightedMeanEst` is
`ℱ t`-strongly measurable for `t ≤ N`. -/
theorem worWeightedMeanEst_stronglyMeasurable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {lam : ℕ → Ω → ℝ} (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    {t : ℕ} (ht : t ≤ N) : StronglyMeasurable[ℱ t] (worWeightedMeanEst pop I q lam t) := by
  have hlam_t (i : ℕ) (hi : i ∈ Finset.Icc 1 t) : StronglyMeasurable[ℱ t] (lam i) :=
    (hlam_meas i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans ht⟩)).mono
      (ℱ.mono ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2))
  refine (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ (hlam_t i hi).mul ?_).div
    (Finset.stronglyMeasurable_fun_sum _ hlam_t)
  exact (worStepEst_stronglyMeasurable hWoR (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans ht⟩)).mono
      (ℱ.mono (Finset.mem_Icc.mp hi).2)

end CumulativeEstimators

/-! ### 2. Hoeffding nonnegative supermartingale -/

section HoeffdingNSM

/-- The Hoeffding nonnegative supermartingale `M_t^H(m)`, frozen for `t ≥ N`. -/
def hoeffdingNSM {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  if t = 0 then 1 else Real.exp (∑ i ∈ Finset.Icc 1 (min t N),
    (lam i ω * (worObs pop I q i ω - worRemMean pop I i ω m) - psiH (c i ω) (lam i ω)))

/-- Definitional equality for `hoeffdingNSM`. -/
@[grind =]
lemma hoeffdingNSM_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    hoeffdingNSM pop I q lam c m t ω = if t = 0 then 1 else Real.exp (∑ i ∈ Finset.Icc 1
      (min t N), (lam i ω * (worObs pop I q i ω - worRemMean pop I i ω m) -
        psiH (c i ω) (lam i ω))) := rfl

@[simp, grind =]
lemma hoeffdingNSM_zero {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (m : ℝ) (ω : Ω) :
    hoeffdingNSM pop I q lam c m 0 ω = 1 := rfl

/-- `hoeffdingNSM` is strictly positive everywhere. -/
theorem hoeffdingNSM_pos {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    0 < hoeffdingNSM pop I q lam c m t ω := by
  rw [hoeffdingNSM_def]; split_ifs <;> [exact zero_lt_one; exact Real.exp_pos _]

/-- `hoeffdingNSM` is nonnegative everywhere. -/
theorem hoeffdingNSM_nonneg {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ hoeffdingNSM pop I q lam c m t ω := (hoeffdingNSM_pos pop I q lam c m t ω).le

/-- One-step multiplicative update for `hoeffdingNSM` when `t < N`. -/
theorem hoeffdingNSM_succ_of_le {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (m : ℝ) {t : ℕ} (ht : t < N) (ω : Ω) :
    hoeffdingNSM pop I q lam c m (t + 1) ω = hoeffdingNSM pop I q lam c m t ω * Real.exp
      (lam (t + 1) ω * (worObs pop I q (t + 1) ω - worRemMean pop I (t + 1) ω m) -
        psiH (c (t + 1) ω) (lam (t + 1) ω)) := by
  rw [hoeffdingNSM_def, hoeffdingNSM_def, min_eq_left ht, min_eq_left ht.le]
  cases t with
  | zero => simp
  | succ k =>
    have hsplit : Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [hsplit, Finset.sum_insert (by simp : k + 1 + 1 ∉ Finset.Icc 1 (k + 1)),
      Real.exp_add, mul_comm]

/-- For `N ≤ t`, `hoeffdingNSM` stays constant from `t` to `t + 1`. -/
theorem hoeffdingNSM_succ_of_ge {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (m : ℝ) {t : ℕ} (ht : N ≤ t) (ω : Ω) :
    hoeffdingNSM pop I q lam c m (t + 1) ω = hoeffdingNSM pop I q lam c m t ω := by
  rw [hoeffdingNSM_def, hoeffdingNSM_def, min_eq_right (ht.trans (Nat.le_succ t)),
    min_eq_right ht]
  cases t with | zero => have hN : N = 0 := Nat.le_zero.mp ht; subst hN; simp | succ k => simp

/-- For every `t ≤ N`, `hoeffdingNSM` matches the cumulative-estimator representation. -/
theorem hoeffdingNSM_eq_stepEst {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (m : ℝ) {t : ℕ} (ht : t ≤ N) (ω : Ω) :
    hoeffdingNSM pop I q lam c m t ω = Real.exp (∑ i ∈ Finset.Icc 1 t,
      (lam i ω * (worStepEst pop I q i ω - m) - psiH (c i ω) (lam i ω))) := by
  rw [hoeffdingNSM_def, min_eq_left ht]
  cases t with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ by rw [worObs_sub_worRemMean])

/-- Under `IsSequentialWoRSampling` and predictable `lam`, `c`, `hoeffdingNSM` is strongly
`ℱ`-adapted. -/
theorem stronglyAdapted_hoeffdingNSM {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (pop : AuditPopulation N) {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {lam c : ℕ → Ω → ℝ} (m : ℝ)
    (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t)) :
    StronglyAdapted ℱ (hoeffdingNSM pop I q lam c m) := fun t ↦ by
  cases t with
  | zero => exact stronglyMeasurable_const
  | succ k =>
    rw [show hoeffdingNSM pop I q lam c m (k + 1) = fun ω ↦ Real.exp (∑ i ∈ Finset.Icc 1
        (min (k + 1) N), (lam i ω * (worObs pop I q i ω - worRemMean pop I i ω m) -
          psiH (c i ω) (lam i ω))) from funext fun ω ↦ by simp [hoeffdingNSM_def]]
    refine Real.continuous_exp.comp_stronglyMeasurable (Finset.stronglyMeasurable_fun_sum _
      fun i hi ↦ ?_)
    have hi_mem : i ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (min_le_right _ _)⟩
    have hik : i ≤ k + 1 := (Finset.mem_Icc.mp hi).2.trans (min_le_left _ _)
    have hl := (hlam_meas i hi_mem).mono (ℱ.mono ((Nat.sub_le i 1).trans hik))
    have hc := (hc_meas i hi_mem).mono (ℱ.mono ((Nat.sub_le i 1).trans hik))
    have hZ := (worObs_stronglyMeasurable (pop := pop) hWoR hi_mem).mono (ℱ.mono hik)
    have hμ := (worRemMean_stronglyMeasurable (pop := pop) hWoR hi_mem m).mono
      (ℱ.mono ((Nat.sub_le i 1).trans hik))
    have hpsi : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ psiH (c i ω) (lam i ω)) := by
      simp_rw [psiH_def]; exact ((hl.pow 2).mul (hc.pow 2)).div stronglyMeasurable_const
    exact (hl.mul (hZ.sub hμ)).sub hpsi

section HoeffdingNSMProof

private def hoeffdingTruncSet {N : ℕ} {Ω : Type*} (s : Set Ω) (M_prev lam_step c_step : Ω → ℝ)
    (q_step : Ω → Fin N → ℝ) (k : ℕ) : Set Ω :=
  s ∩ {ω' | |M_prev ω'| ≤ k ∧ |lam_step ω'| ≤ k ∧ |c_step ω'| ≤ k ∧
    ∀ i : Fin N, q_step ω' i = 0 ∨ 1 / ((k : ℝ) + 1) ≤ q_step ω' i}

private lemma hoeffdingTruncSet_measurable {N : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {s : Set Ω} {M_prev lam_step c_step : Ω → ℝ} {q_step : Ω → Fin N → ℝ}
    (hs : MeasurableSet[m] s) (hM_m : StronglyMeasurable[m] M_prev)
    (hlam_m : StronglyMeasurable[m] lam_step) (hc_m : StronglyMeasurable[m] c_step)
    (hq_m : ∀ i : Fin N, StronglyMeasurable[m] (fun ω ↦ q_step ω i)) (k : ℕ) :
    MeasurableSet[m] (hoeffdingTruncSet s M_prev lam_step c_step q_step k) := by
  have h_abs {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) :
      MeasurableSet[m] {ω' | |f ω'| ≤ (k : ℝ)} :=
    (continuous_abs.measurable.comp hf.measurable :
      Measurable[m] fun ω' ↦ |f ω'|) measurableSet_Iic
  have hq_set : MeasurableSet[m]
      {ω' | ∀ i : Fin N, q_step ω' i = 0 ∨ 1 / ((k : ℝ) + 1) ≤ q_step ω' i} := by
    rw [show {ω' | ∀ i : Fin N, q_step ω' i = 0 ∨ 1 / ((k : ℝ) + 1) ≤ q_step ω' i} =
        ⋂ i : Fin N, ({ω' | q_step ω' i = 0} ∪ {ω' | 1 / ((k : ℝ) + 1) ≤ q_step ω' i}) by
      ext ω'; simp]
    exact MeasurableSet.iInter fun i ↦ ((hq_m i).measurable (MeasurableSet.singleton 0)).union
      (measurableSet_le measurable_const (hq_m i).measurable)
  exact hs.inter ((h_abs hM_m).inter ((h_abs hlam_m).inter ((h_abs hc_m).inter hq_set)))

private lemma lintegral_ofReal_indicator_hoeffding {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {M_prev lam_step c_step F : Ω → ℝ} {q_step : Ω → Fin N → ℝ}
    (hM_m : StronglyMeasurable[m] M_prev) (hlam_m : StronglyMeasurable[m] lam_step)
    (hc_m : StronglyMeasurable[m] c_step)
    (hq_m : ∀ i : Fin N, StronglyMeasurable[m] (fun ω ↦ q_step ω i))
    (hq_nn : ∀ ω i, 0 ≤ q_step ω i) (hF_m : StronglyMeasurable[mΩ] F)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω, ENNReal.ofReal (s.indicator F ω) ∂P = ⨆ k : ℕ, ∫⁻ ω, ENNReal.ofReal
      ((hoeffdingTruncSet s M_prev lam_step c_step q_step k).indicator F ω) ∂P := by
  let A := hoeffdingTruncSet s M_prev lam_step c_step q_step
  have hmeas (k : ℕ) : Measurable[mΩ] fun ω ↦ ENNReal.ofReal ((A k).indicator F ω) :=
    (hF_m.indicator (hm _
      (hoeffdingTruncSet_measurable hs hM_m hlam_m hc_m hq_m k))).measurable.ennreal_ofReal
  have hmono : Monotone fun (k : ℕ) ω ↦ ENNReal.ofReal ((A k).indicator F ω) := by
    intro i j hij ω; dsimp only
    have hij_r : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    have hdiv_le : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hsub : A i ⊆ A j := fun x hx ↦ ⟨hx.1, hx.2.1.trans hij_r, hx.2.2.1.trans hij_r,
      hx.2.2.2.1.trans hij_r, fun r ↦ (hx.2.2.2.2 r).elim Or.inl fun h ↦ Or.inr (hdiv_le.trans h)⟩
    by_cases hxi : ω ∈ A i
    · rw [Set.indicator_of_mem hxi, Set.indicator_of_mem (hsub hxi)]
    · rw [Set.indicator_of_notMem hxi, ENNReal.ofReal_zero]; exact bot_le
  have hsup : (fun ω ↦ ENNReal.ofReal (s.indicator F ω)) =
      fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal ((A k).indicator F ω) := by
    ext ω; by_cases hω : ω ∈ s
    · obtain ⟨k₁, hk₁⟩ := exists_nat_ge (max (max |M_prev ω| |lam_step ω|) |c_step ω|)
      have hq_ex (i : Fin N) : ∃ k : ℕ, q_step ω i = 0 ∨ 1 / ((k : ℝ) + 1) ≤ q_step ω i := by
        by_cases hq0 : q_step ω i = 0
        · exact ⟨0, Or.inl hq0⟩
        · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (hq_nn ω i) (Ne.symm hq0))
          exact ⟨k, Or.inr hk.le⟩
      let kf : Fin N → ℕ := fun i ↦ Classical.choose (hq_ex i)
      let k₀ : ℕ := max k₁ (Finset.univ.sup kf)
      have hk₁_le : k₁ ≤ k₀ := le_max_left _ _
      have hmem₀ : ω ∈ A k₀ := by
        refine ⟨hω, ((le_max_left _ _).trans (le_max_left _ _) |>.trans hk₁).trans
            (Nat.cast_le.mpr hk₁_le),
          ((le_max_right _ _).trans (le_max_left _ _) |>.trans hk₁).trans
            (Nat.cast_le.mpr hk₁_le),
          ((le_max_right _ _).trans hk₁).trans (Nat.cast_le.mpr hk₁_le), fun i ↦ ?_⟩
        refine (Classical.choose_spec (hq_ex i)).elim Or.inl fun hle ↦ Or.inr ?_
        have hkf_le : kf i ≤ k₀ := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
        exact (one_div_le_one_div_of_le (by positivity) (by
          have hk_le : (kf i : ℝ) ≤ k₀ := Nat.cast_le.mpr hkf_le; linarith)).trans hle
      rw [Set.indicator_of_mem hω]
      refine le_antisymm (Set.indicator_of_mem hmem₀ F ▸
        le_iSup (fun k : ℕ ↦ ENNReal.ofReal ((A k).indicator F ω)) k₀) (iSup_le fun k ↦ ?_)
      by_cases hxk : ω ∈ A k
      · rw [Set.indicator_of_mem hxk]
      · rw [Set.indicator_of_notMem hxk, ENNReal.ofReal_zero]; exact bot_le
    · simp [A, hoeffdingTruncSet, hω]
  rw [hsup]; exact lintegral_iSup hmeas hmono

private lemma hoeffdingNSM_step_le {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] [NeZero N]
    {pop : AuditPopulation N} {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ} {lam c : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t))
    (hc_ge : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i / q t ω i ≤ c t ω)
    (n : ℕ) (hMn_int : Integrable (hoeffdingNSM pop I q lam c pop.mStar n) P) :
    Integrable (hoeffdingNSM pop I q lam c pop.mStar (n + 1)) P ∧
      ∀ s : Set Ω, MeasurableSet[ℱ n] s →
        ∫ ω in s, hoeffdingNSM pop I q lam c pop.mStar (n + 1) ω ∂P ≤
          ∫ ω in s, hoeffdingNSM pop I q lam c pop.mStar n ω ∂P := by
  let M := hoeffdingNSM pop I q lam c pop.mStar
  have hadp := stronglyAdapted_hoeffdingNSM pop pop.mStar hWoR hlam_meas hc_meas
  by_cases hnN : N ≤ n
  · rw [show hoeffdingNSM pop I q lam c pop.mStar (n + 1) = M n from
      funext fun ω ↦ hoeffdingNSM_succ_of_ge pop I q lam c pop.mStar hnN ω]
    exact ⟨hMn_int, fun _ _ ↦ le_rfl⟩
  · push Not at hnN
    let t : ℕ := n + 1
    have ht : t ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos n, hnN⟩
    have ht_sub : t - 1 = n := Nat.succ_sub_one n
    have hlam_n : StronglyMeasurable[ℱ n] (lam t) := ht_sub ▸ hlam_meas t ht
    have hc_n : StronglyMeasurable[ℱ n] (c t) := ht_sub ▸ hc_meas t ht
    have hq_n (i : Fin N) : StronglyMeasurable[ℱ n] (fun ω ↦ q t ω i) :=
      ht_sub ▸ (hWoR t ht).2.1 i
    have hμ_n : StronglyMeasurable[ℱ n] (fun ω ↦ worRemMean pop I t ω pop.mStar) :=
      ht_sub ▸ worRemMean_stronglyMeasurable hWoR ht pop.mStar
    let stepFactor : Fin N → Ω → ℝ := fun i ω ↦ Real.exp (lam t ω *
      (stepObs pop.weight pop.f (q t ω) i - worRemMean pop I t ω pop.mStar) -
        psiH (c t ω) (lam t ω))
    have hsf_m (i : Fin N) : StronglyMeasurable[ℱ n] (stepFactor i) := by
      have hobs : StronglyMeasurable[ℱ n] (fun ω ↦ stepObs pop.weight pop.f (q t ω) i) := by
        simp_rw [stepObs_def]
        exact stronglyMeasurable_const.mul (stronglyMeasurable_const.div (hq_n i))
      have hpsi : StronglyMeasurable[ℱ n] (fun ω ↦ psiH (c t ω) (lam t ω)) := by
        simp_rw [psiH_def]; exact ((hlam_n.pow 2).mul (hc_n.pow 2)).div stronglyMeasurable_const
      exact Real.continuous_exp.comp_stronglyMeasurable ((hlam_n.mul (hobs.sub hμ_n)).sub hpsi)
    have hrem_bdd (ω : Ω) : |worRemMean pop I t ω pop.mStar| ≤ 1 + (t : ℝ) := by
      rw [worRemMean_def]
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 1 t, pop.weight (I j ω) * pop.f (I j ω) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (pop.isWeightDist.nonneg _) (pop.f_mem _).1
      have hsum_le : ∑ j ∈ Finset.Ico 1 t, pop.weight (I j ω) * pop.f (I j ω) ≤ (t : ℝ) :=
        (Finset.sum_le_sum fun j _ ↦ (mul_le_mul (pop.isWeightDist.le_one _) (pop.f_mem _).2
          (pop.f_mem _).1 zero_le_one).trans_eq (one_mul 1)).trans (by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
            exact_mod_cast Nat.sub_le t 1)
      rw [abs_le]; exact ⟨by linarith [pop.mStar_mem_Icc.1], by linarith [pop.mStar_mem_Icc.2]⟩
    have htrunc_step (s : Set Ω) (hs : MeasurableSet[ℱ n] s) (k : ℕ) :
        let A := hoeffdingTruncSet s (M n) (lam t) (c t) (q t) k
        Integrable (A.indicator (M (n + 1))) P ∧
          ∫ ω, A.indicator (M (n + 1)) ω ∂P ≤ ∫ ω, s.indicator (M n) ω ∂P := by
      intro A
      have hA_m := hoeffdingTruncSet_measurable hs (hadp n) hlam_n hc_n hq_n k
      let g : Fin N → Ω → ℝ := fun i ω ↦ A.indicator (M n) ω * stepFactor i ω
      have hg_m (i : Fin N) : StronglyMeasurable[ℱ (t - 1)] (g i) :=
        ht_sub ▸ ((hadp n).indicator hA_m).mul (hsf_m i)
      have hg_bdd (i : Fin N) (ω : Ω) :
          ‖g i ω‖ ≤ (k : ℝ) * Real.exp ((k : ℝ) * (((k : ℝ) + 1) + (1 + (t : ℝ)))) := by
        by_cases hω : ω ∈ A
        · have hobs_nn := stepObs_nonneg (pop.isWeightDist.nonneg i) (pop.f_mem i).1
            (((hWoR t ht).2.2.1 ω).nonneg i)
          have hobs_le : stepObs pop.weight pop.f (q t ω) i ≤ (k : ℝ) + 1 := by
            rcases hω.2.2.2.2 i with hq0 | hq_lb
            · simp only [stepObs_def, hq0, div_zero, mul_zero]; positivity
            · have hqpos : 0 < q t ω i := lt_of_lt_of_le (by positivity) hq_lb
              have hinv : (q t ω i)⁻¹ ≤ (k : ℝ) + 1 := by
                simpa using one_div_le_one_div_of_le (by positivity) hq_lb
              have hw_le : pop.weight i / q t ω i ≤ (k : ℝ) + 1 := by
                rw [div_eq_mul_inv]
                exact (mul_le_mul (pop.isWeightDist.le_one i) hinv
                  (inv_nonneg.mpr hqpos.le) zero_le_one).trans_eq (one_mul _)
              rw [stepObs_def]; exact (mul_le_mul (pop.f_mem i).2 hw_le
                (div_nonneg (pop.isWeightDist.nonneg i) hqpos.le) zero_le_one).trans_eq
                  (one_mul _)
          have hdiff_abs : |stepObs pop.weight pop.f (q t ω) i -
              worRemMean pop I t ω pop.mStar| ≤ ((k : ℝ) + 1) + (1 + (t : ℝ)) :=
            (abs_sub _ _).trans (add_le_add ((abs_of_nonneg hobs_nn).symm ▸ hobs_le) (hrem_bdd ω))
          have hprod_le : lam t ω * (stepObs pop.weight pop.f (q t ω) i -
              worRemMean pop I t ω pop.mStar) ≤ (k : ℝ) * (((k : ℝ) + 1) + (1 + (t : ℝ))) := by
            refine (le_abs_self _).trans ?_; rw [abs_mul]
            exact mul_le_mul hω.2.2.1 hdiff_abs (abs_nonneg _) (Nat.cast_nonneg k)
          have hsf_le : stepFactor i ω ≤
              Real.exp ((k : ℝ) * (((k : ℝ) + 1) + (1 + (t : ℝ)))) := by
            dsimp only [stepFactor]
            exact Real.exp_le_exp.mpr (by linarith [hprod_le, psiH_nonneg (c t ω) (lam t ω)])
          have hM_nn : 0 ≤ M n ω := hoeffdingNSM_nonneg pop I q lam c pop.mStar n ω
          have hsf_nn : 0 ≤ stepFactor i ω := (Real.exp_pos _).le
          dsimp only [g]; rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hM_nn, abs_of_nonneg hsf_nn]
          exact mul_le_mul ((le_abs_self (M n ω)).trans hω.2.1) hsf_le hsf_nn (Nat.cast_nonneg k)
        · simp only [g, Set.indicator_of_notMem hω, zero_mul, norm_zero]; positivity
      have hg_int (i : Fin N) : Integrable (g i) P :=
        Integrable.of_bound ((hg_m i).mono (ℱ.le (t - 1))).aestronglyMeasurable _
          (Eventually.of_forall (hg_bdd i))
      have hAM_eq : A.indicator (M (n + 1)) = fun ω ↦ g (I t ω) ω := by
        ext ω; by_cases hω : ω ∈ A
        · dsimp only [M, g, stepFactor]
          rw [Set.indicator_of_mem hω, hoeffdingNSM_succ_of_le pop I q lam c pop.mStar hnN ω,
            Set.indicator_of_mem hω, worObs_def]
        · simp [g, hω]
      refine ⟨Integrable.of_bound
          (((hadp (n + 1)).mono (ℱ.le (n + 1))).indicator (ℱ.le n A hA_m)).aestronglyMeasurable
          _ (Eventually.of_forall fun ω ↦ by rw [congrFun hAM_eq ω]; exact hg_bdd (I t ω) ω), ?_⟩
      have hce := condExp_apply_index_eq hWoR ht hg_m hg_int
      rw [ht_sub] at hce
      rw [show ∫ ω, A.indicator (M (n + 1)) ω ∂P = ∫ ω, (∑ i : Fin N, q t ω i * g i ω) ∂P by
        rw [← integral_condExp (ℱ.le n), hAM_eq]; exact integral_congr_ae hce]
      refine integral_mono_ae (integrable_condExp.congr hce) (hMn_int.indicator (ℱ.le n s hs)) ?_
      filter_upwards [hsupp t ht, hc_ge t ht, hWoR.ae_pairwise_ne] with ω hsuppω hcω hpw
      let S : Finset (Fin N) := remainingIndices I t ω
      have hq_dist := (hWoR t ht).2.2.1 ω
      have hS_ne : S.Nonempty := by
        by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
        have hsum1 : ∑ i ∈ S, q t ω i = 1 := hq_dist.sum_eq_one
        rw [h_empty, Finset.sum_empty] at hsum1; exact zero_ne_one hsum1
      obtain ⟨i₀, hi₀⟩ := hS_ne
      have hc_nn : 0 ≤ c t ω :=
        (div_nonneg (pop.isWeightDist.nonneg i₀) (hq_dist.nonneg i₀)).trans (hcω i₀ hi₀)
      have hX_mem (i : Fin N) (hi : i ∈ S) :
          stepObs pop.weight pop.f (q t ω) i ∈ Set.Icc 0 (c t ω) :=
        ⟨stepObs_nonneg (pop.isWeightDist.nonneg i) (pop.f_mem i).1 (hq_dist.nonneg i),
          stepObs_def _ _ _ _ ▸ ((mul_le_mul_of_nonneg_right (pop.f_mem i).2
            (div_nonneg (pop.isWeightDist.nonneg i) (hq_dist.nonneg i))).trans_eq
              (one_mul _)).trans (hcω i hi)⟩
      have hinj : ∀ j₁ ∈ Finset.Ico 1 t, ∀ j₂ ∈ Finset.Ico 1 t, j₁ ≠ j₂ → I j₁ ω ≠ I j₂ ω :=
        fun j₁ hj₁ j₂ hj₂ ↦ hpw j₁ (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj₁).1,
          (Finset.mem_Ico.mp hj₁).2.le.trans hnN⟩) j₂ (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Ico.mp hj₂).1, (Finset.mem_Ico.mp hj₂).2.le.trans hnN⟩)
      have hrem_eq : worRemMean pop I t ω pop.mStar =
          ∑ j ∈ S, q t ω j * stepObs pop.weight pop.f (q t ω) j := by
        rw [worRemMean_mStar_eq_stepTrueMean pop I hinj,
          ← stepExpectedObs_eq_stepTrueMean hsuppω, stepExpectedObs_def]
      have hsum_sf : ∑ i : Fin N, q t ω i * stepFactor i ω ≤ 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ S)
          (fun i _ hiS ↦ by rw [hq_dist.eq_zero_of_notMem hiS, zero_mul])]
        simpa only [stepFactor, hrem_eq, sub_zero] using finite_hoeffding_mgf_sub_psiH_le_one S
          (q t ω) (stepObs pop.weight pop.f (q t ω)) hc_nn le_rfl (fun i _ ↦ hq_dist.nonneg i)
          hq_dist.sum_eq_one hX_mem (lam t ω)
      have hAMn_nn : 0 ≤ A.indicator (M n) ω :=
        Set.indicator_nonneg (fun ω' _ ↦ hoeffdingNSM_nonneg pop I q lam c pop.mStar n ω') ω
      have hAMn_le : A.indicator (M n) ω ≤ s.indicator (M n) ω := by
        by_cases hω : ω ∈ A
        · simp [hω, hω.1]
        · rw [Set.indicator_of_notMem hω]
          exact Set.indicator_nonneg
            (fun ω' _ ↦ hoeffdingNSM_nonneg pop I q lam c pop.mStar n ω') ω
      rw [show ∑ i : Fin N, q t ω i * g i ω =
          A.indicator (M n) ω * ∑ i : Fin N, q t ω i * stepFactor i ω by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [g]; ring]
      exact (mul_le_mul_of_nonneg_left hsum_sf hAMn_nn).trans
        ((mul_one (A.indicator (M n) ω)).symm ▸ hAMn_le)
    have hM'_m : StronglyMeasurable[mΩ] (M (n + 1)) := (hadp (n + 1)).mono (ℱ.le (n + 1))
    have hM'_nn : 0 ≤ᵐ[P] M (n + 1) :=
      Eventually.of_forall (hoeffdingNSM_nonneg pop I q lam c pop.mStar (n + 1))
    have hbound (s : Set Ω) (hs : MeasurableSet[ℱ n] s) :
        ∫⁻ ω, ENNReal.ofReal (s.indicator (M (n + 1)) ω) ∂P ≤
          ENNReal.ofReal (∫ ω, s.indicator (M n) ω ∂P) := by
      rw [lintegral_ofReal_indicator_hoeffding (P := P) (ℱ.le n) (hadp n) hlam_n hc_n hq_n
        (fun ω i ↦ ((hWoR t ht).2.2.1 ω).nonneg i) hM'_m hs]
      refine iSup_le fun k ↦ ?_; obtain ⟨hAM'_int, hle_k⟩ := htrunc_step s hs k
      rw [← ofReal_integral_eq_lintegral_ofReal hAM'_int (Eventually.of_forall fun ω ↦
        Set.indicator_nonneg (fun ω' _ ↦ hoeffdingNSM_nonneg pop I q lam c pop.mStar (n + 1) ω')
          ω)]
      exact ENNReal.ofReal_le_ofReal hle_k
    have hM'_int : Integrable (M (n + 1)) P :=
      ⟨hM'_m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hM'_nn).mpr <| by
        simpa only [Set.indicator_univ] using
          (hbound Set.univ MeasurableSet.univ).trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hM'_int, fun s hs ↦ ?_⟩
    have hof := hbound s hs
    rw [← ofReal_integral_eq_lintegral_ofReal (hM'_int.indicator (ℱ.le n s hs))
        (Eventually.of_forall fun ω ↦ Set.indicator_nonneg
          (fun ω' _ ↦ hoeffdingNSM_nonneg pop I q lam c pop.mStar (n + 1) ω') ω),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (Eventually.of_forall fun ω ↦
        Set.indicator_nonneg (fun ω' _ ↦ hoeffdingNSM_nonneg pop I q lam c pop.mStar n ω') ω)),
      integral_indicator (ℱ.le n s hs), integral_indicator (ℱ.le n s hs)] at hof
    exact hof

end HoeffdingNSMProof

/-- Hoeffding nonnegative supermartingale: under `IsSequentialWoRSampling ℱ P I q`, support
`pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0` on `remainingIndices I t ω`, and predictable
`lam`, `c` with `pop.weight i / q t ω i ≤ c t ω`, `hoeffdingNSM pop I q lam c pop.mStar` is a
test supermartingale without boundedness or integrability assumptions on `lam` or `c`. -/
theorem prop_hoeffding_nsm {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] [NeZero N]
    {pop : AuditPopulation N} {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ} {lam c : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t))
    (hc_ge : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i / q t ω i ≤ c t ω) :
    IsTestSupermartingale (hoeffdingNSM pop I q lam c pop.mStar) ℱ P := by
  have hadp := stronglyAdapted_hoeffdingNSM pop pop.mStar hWoR hlam_meas hc_meas
  have hint : ∀ n, Integrable (hoeffdingNSM pop I q lam c pop.mStar n) P := fun n ↦ by
    induction n with
    | zero => exact integrable_const 1
    | succ k ih => exact (hoeffdingNSM_step_le hWoR hsupp hlam_meas hc_meas hc_ge k ih).1
  refine ⟨supermartingale_of_setIntegral_succ_le hadp hint fun n s hs ↦
    (hoeffdingNSM_step_le hWoR hsupp hlam_meas hc_meas hc_ge n (hint n)).2 s hs,
    fun n ↦ Eventually.of_forall (hoeffdingNSM_nonneg pop I q lam c pop.mStar n), by simp⟩

/-- Negating `lam` in `hoeffdingNSM` yields a second test supermartingale under the same
hypotheses. -/
theorem hoeffdingNSM_neg_isTestSupermartingale {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] [NeZero N]
    {pop : AuditPopulation N} {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ} {lam c : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t))
    (hc_ge : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i / q t ω i ≤ c t ω) :
    IsTestSupermartingale (hoeffdingNSM pop I q (-lam) c pop.mStar) ℱ P :=
  prop_hoeffding_nsm hWoR hsupp (fun t ht ↦ (hlam_meas t ht).neg) hc_meas hc_ge

end HoeffdingNSM

/-! ### 3. Closed-form Hoeffding confidence sequence -/

section HoeffdingCS

/-- Closed-form Hoeffding confidence sequence `C_t^H` intersected with `[0, 1]` (defaulting to
`[0, 1]` when `∑ i ∈ [1, t], lam i ω ≤ 0`). -/
def hoeffdingCS {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) : Set ℝ :=
  let center := worWeightedMeanEst pop I q lam t ω
  let rad := (Real.log (2 / α) + ∑ i ∈ Finset.Icc 1 t, psiH (c i ω) (lam i ω)) /
    (∑ i ∈ Finset.Icc 1 t, lam i ω)
  if 0 < ∑ i ∈ Finset.Icc 1 t, lam i ω then
    Set.Ioo (center - rad) (center + rad) ∩ Set.Icc 0 1
  else Set.Icc 0 1

/-- Definitional equality for `hoeffdingCS`. -/
@[grind =]
lemma hoeffdingCS_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) :
    hoeffdingCS pop I q lam c α t ω =
      let center := worWeightedMeanEst pop I q lam t ω
      let rad := (Real.log (2 / α) + ∑ i ∈ Finset.Icc 1 t, psiH (c i ω) (lam i ω)) /
        (∑ i ∈ Finset.Icc 1 t, lam i ω)
      if 0 < ∑ i ∈ Finset.Icc 1 t, lam i ω then
        Set.Ioo (center - rad) (center + rad) ∩ Set.Icc 0 1
      else Set.Icc 0 1 := rfl

@[simp, grind =]
lemma hoeffdingCS_zero {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    hoeffdingCS pop I q lam c α 0 ω = Set.Icc 0 1 := by simp [hoeffdingCS_def]

/-- `hoeffdingCS` is always contained in `Set.Icc 0 1`. -/
theorem hoeffdingCS_subset_Icc {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) :
    hoeffdingCS pop I q lam c α t ω ⊆ Set.Icc 0 1 := by
  rw [hoeffdingCS_def]; split_ifs <;> [exact Set.inter_subset_right; exact Subset.rfl]

/-- The width of `hoeffdingCS` is always at most `1`. -/
theorem setWidth_hoeffdingCS_le_one {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) :
    setWidth (hoeffdingCS pop I q lam c α t ω) ≤ 1 :=
  (setWidth_mono_of_subset_Icc zero_le_one (hoeffdingCS_subset_Icc pop I q lam c α t ω)
    Subset.rfl).2.trans (by norm_num)

/-- When `0 < ∑ i ∈ [1, t], lam i ω` and `rad ≥ 0`, `setWidth (hoeffdingCS)` is at most
`2 * rad`. -/
theorem setWidth_hoeffdingCS_le {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) (ω : Ω)
    (hden : 0 < ∑ i ∈ Finset.Icc 1 t, lam i ω)
    (hrad : 0 ≤ (Real.log (2 / α) + ∑ i ∈ Finset.Icc 1 t, psiH (c i ω) (lam i ω)) /
      (∑ i ∈ Finset.Icc 1 t, lam i ω)) :
    setWidth (hoeffdingCS pop I q lam c α t ω) ≤ 2 * ((Real.log (2 / α) +
      ∑ i ∈ Finset.Icc 1 t, psiH (c i ω) (lam i ω)) / (∑ i ∈ Finset.Icc 1 t, lam i ω)) := by
  let center := worWeightedMeanEst pop I q lam t ω
  let rad := (Real.log (2 / α) + ∑ i ∈ Finset.Icc 1 t, psiH (c i ω) (lam i ω)) /
    (∑ i ∈ Finset.Icc 1 t, lam i ω)
  have hsub : hoeffdingCS pop I q lam c α t ω ⊆ Set.Ioo (center - rad) (center + rad) := by
    simp only [hoeffdingCS_def, hden, ↓reduceIte]; exact Set.inter_subset_left
  calc setWidth (hoeffdingCS pop I q lam c α t ω)
      ≤ setWidth (Set.Ioo (center - rad) (center + rad)) :=
        Metric.diam_mono hsub (Metric.isBounded_Ioo _ _)
    _ = (center + rad) - (center - rad) := setWidth_Ioo (by linarith)
    _ = 2 * rad := by ring

/-- Equivalence between `m ∈ hoeffdingCS` and both two-sided Hoeffding NSMs staying strictly
below `2 / α` alongside `m ∈ [0, 1]` when `t ≤ N`, `0 < α`, and `0 < ∑ i ∈ [1, t], lam i ω`. -/
theorem mem_hoeffdingCS_iff {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) {α : ℝ} (hα : 0 < α) {t : ℕ} (ht : t ≤ N)
    {ω : Ω} (hden : 0 < ∑ i ∈ Finset.Icc 1 t, lam i ω) (m : ℝ) :
    m ∈ hoeffdingCS pop I q lam c α t ω ↔ hoeffdingNSM pop I q lam c m t ω < 2 / α ∧
      hoeffdingNSM pop I q (-lam) c m t ω < 2 / α ∧ m ∈ Set.Icc 0 1 := by
  have h2α : 0 < 2 / α := by positivity
  simp only [hoeffdingCS_def, hden, ↓reduceIte, Set.mem_inter_iff, Set.mem_Ioo]
  rw [hoeffdingNSM_eq_stepEst pop I q lam c m ht ω,
    hoeffdingNSM_eq_stepEst pop I q (-lam) c m ht ω]
  let S_lam := ∑ i ∈ Finset.Icc 1 t, lam i ω
  let S_wm := ∑ i ∈ Finset.Icc 1 t, lam i ω * worStepEst pop I q i ω
  let S_psi := ∑ i ∈ Finset.Icc 1 t, psiH (c i ω) (lam i ω)
  have hsum_pos : (∑ i ∈ Finset.Icc 1 t,
      (lam i ω * (worStepEst pop I q i ω - m) - psiH (c i ω) (lam i ω))) =
      S_wm - S_lam * m - S_psi := by
    simp only [S_wm, S_lam, S_psi, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsum_neg : (∑ i ∈ Finset.Icc 1 t,
      ((-lam) i ω * (worStepEst pop I q i ω - m) - psiH (c i ω) ((-lam) i ω))) =
      -S_wm + S_lam * m - S_psi := by
    simp only [Pi.neg_apply, neg_mul, psiH_neg, S_wm, S_lam, S_psi, mul_sub,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
  rw [hsum_pos, hsum_neg, ← Real.lt_log_iff_exp_lt h2α, ← Real.lt_log_iff_exp_lt h2α]
  have hlo : S_wm / S_lam - (Real.log (2 / α) + S_psi) / S_lam < m ↔
      S_wm - S_lam * m - S_psi < Real.log (2 / α) := by
    rw [← sub_div, div_lt_iff₀ hden]; constructor <;> intro h <;> linarith
  have hhi : m < S_wm / S_lam + (Real.log (2 / α) + S_psi) / S_lam ↔
      -S_wm + S_lam * m - S_psi < Real.log (2 / α) := by
    rw [← add_div, lt_div_iff₀ hden]; constructor <;> intro h <;> linarith
  change (S_wm / S_lam - (Real.log (2 / α) + S_psi) / S_lam < m ∧
      m < S_wm / S_lam + (Real.log (2 / α) + S_psi) / S_lam) ∧ m ∈ Set.Icc 0 1 ↔
    S_wm - S_lam * m - S_psi < Real.log (2 / α) ∧
      -S_wm + S_lam * m - S_psi < Real.log (2 / α) ∧ m ∈ Set.Icc 0 1
  rw [hlo, hhi]; tauto

/-- For every `t ≤ N`, `{ω | m ∈ hoeffdingCS pop I q lam c α t ω}` is `ℱ t`-measurable. -/
theorem hoeffdingCS_measurableSet_mem {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (pop : AuditPopulation N) {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {lam c : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t))
    (α m : ℝ) {t : ℕ} (ht : t ≤ N) :
    MeasurableSet[ℱ t] {ω | m ∈ hoeffdingCS pop I q lam c α t ω} := by
  have hconst (r : ℝ) : Measurable[ℱ t] (fun _ : Ω ↦ r) := measurable_const
  let S_lam : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.Icc 1 t, lam i ω
  let center : Ω → ℝ := worWeightedMeanEst pop I q lam t
  let rad : Ω → ℝ := fun ω ↦
    (Real.log (2 / α) + ∑ i ∈ Finset.Icc 1 t, psiH (c i ω) (lam i ω)) / S_lam ω
  have hS_lam : StronglyMeasurable[ℱ t] S_lam := Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
    (hlam_meas i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans ht⟩)).mono
      (ℱ.mono ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2))
  have hcenter : StronglyMeasurable[ℱ t] center :=
    worWeightedMeanEst_stronglyMeasurable hWoR hlam_meas ht
  have hS_psi : StronglyMeasurable[ℱ t] (fun ω ↦ ∑ i ∈ Finset.Icc 1 t, psiH (c i ω) (lam i ω)) :=
    Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ by
      have hiN : i ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans ht⟩
      have hl := (hlam_meas i hiN).mono (ℱ.mono ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2))
      have hc := (hc_meas i hiN).mono (ℱ.mono ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2))
      simp_rw [psiH_def]; exact ((hl.pow 2).mul (hc.pow 2)).div stronglyMeasurable_const
  have hrad : StronglyMeasurable[ℱ t] rad := (stronglyMeasurable_const.add hS_psi).div hS_lam
  have hpos_m : MeasurableSet[ℱ t] {ω | 0 < S_lam ω} :=
    measurableSet_lt (hconst 0) hS_lam.measurable
  by_cases hm : m ∈ Set.Icc 0 1
  · have heq : {ω | m ∈ hoeffdingCS pop I q lam c α t ω} =
        ({ω | 0 < S_lam ω} ∩ ({ω | center ω - rad ω < m} ∩ {ω | m < center ω + rad ω})) ∪
          {ω | 0 < S_lam ω}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      by_cases hden : 0 < ∑ i ∈ Finset.Icc 1 t, lam i ω
      · simp [hoeffdingCS_def, hden, hm, S_lam, center, rad]
      · simp [hoeffdingCS_def, hden, hm, S_lam]
    rw [heq]
    exact (hpos_m.inter ((measurableSet_lt (hcenter.sub hrad).measurable (hconst m)).inter
      (measurableSet_lt (hconst m) (hcenter.add hrad).measurable))).union hpos_m.compl
  · have heq : {ω | m ∈ hoeffdingCS pop I q lam c α t ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hmem ↦ hm (hoeffdingCS_subset_Icc pop I q lam c α t ω hmem)
    rw [heq]; exact @MeasurableSet.empty _ (ℱ t)

/-- Closed-form Hoeffding confidence sequence: under the hypotheses of `prop_hoeffding_nsm` and
`0 < α`, `hoeffdingCS pop I q lam c α` is an `IsAuditConfidenceSeq` for `pop.mStar` at error level
`α`. -/
theorem hoeffdingCS_isAuditConfidenceSeq {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] [NeZero N]
    {pop : AuditPopulation N} {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ} {lam c : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t))
    (hc_ge : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i / q t ω i ≤ c t ω)
    {α : ℝ} (hα : 0 < α) :
    IsAuditConfidenceSeq ℱ P N (hoeffdingCS pop I q lam c α) pop.mStar α := by
  refine ⟨fun t ht ↦ hoeffdingCS_measurableSet_mem pop hWoR hlam_meas hc_meas α pop.mStar
    (Finset.mem_Icc.mp ht).2, ?_⟩
  have hM_pos := prop_hoeffding_nsm hWoR hsupp hlam_meas hc_meas hc_ge
  have hM_neg := hoeffdingNSM_neg_isTestSupermartingale hWoR hsupp hlam_meas hc_meas hc_ge
  have hv_pos := ville_inequality_Icc hM_pos.supermartingale hM_pos.ae_nonneg
    hM_pos.integral_zero_le_one N (half_pos hα)
  have hv_neg := ville_inequality_Icc hM_neg.supermartingale hM_neg.ae_nonneg
    hM_neg.integral_zero_le_one N (half_pos hα)
  have hsub : {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ hoeffdingCS pop I q lam c α t ω} ⊆
      {ω | ∃ t ∈ Finset.Icc 1 N, 1 / (α / 2) ≤ hoeffdingNSM pop I q lam c pop.mStar t ω} ∪
        {ω | ∃ t ∈ Finset.Icc 1 N, 1 / (α / 2) ≤
          hoeffdingNSM pop I q (-lam) c pop.mStar t ω} := by
    rintro ω ⟨t, ht, hnot⟩; have hm_mem := pop.mStar_mem_Icc
    have hden : 0 < ∑ i ∈ Finset.Icc 1 t, lam i ω := by
      by_contra hle; simp only [hoeffdingCS_def, hle, ↓reduceIte] at hnot; exact hnot hm_mem
    rw [mem_hoeffdingCS_iff pop I q lam c hα (Finset.mem_Icc.mp ht).2 hden] at hnot
    rw [show (1 : ℝ) / (α / 2) = 2 / α by ring]
    by_cases hlt1 : hoeffdingNSM pop I q lam c pop.mStar t ω < 2 / α
    · exact Or.inr ⟨t, ht, not_lt.mp fun hlt2 ↦ hnot ⟨hlt1, hlt2, hm_mem⟩⟩
    · exact Or.inl ⟨t, ht, not_lt.mp hlt1⟩
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hv_pos hv_neg).trans_eq (add_halves α))

/-- Stopping `hoeffdingCS` at `auditStoppingTime` yields an `(ε, α)`-RLFA whenever the interval
width reaches at most `ε` within horizon `N`. -/
theorem hoeffdingCS_isRLFA {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] [NeZero N]
    {pop : AuditPopulation N} {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ} {lam c : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t))
    (hc_ge : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i / q t ω i ≤ c t ω)
    {α ε : ℝ} (hα : 0 < α)
    (hterm : ∀ ω, ∃ t ∈ Finset.Icc 1 N, setWidth (hoeffdingCS pop I q lam c α t ω) ≤ ε) :
    IsRLFA P (fun ω ↦ hoeffdingCS pop I q lam c α
      (auditStoppingTime N (hoeffdingCS pop I q lam c α) ε ω) ω) pop.mStar ε α :=
  isRLFA_stopped_of_isAuditConfidenceSeq
    (hoeffdingCS_isAuditConfidenceSeq hWoR hsupp hlam_meas hc_meas hc_ge hα) hterm

end HoeffdingCS

/-! ### 4. Waudby-Smith and Ramdas Hoeffding recovery -/

section WSRRecovery

/-- Waudby-Smith–Ramdas Hoeffding nonnegative supermartingale `M_t^{WSR}(m)`. -/
def wsrHoeffdingNSM {N : ℕ} {Ω : Type*} (X : Fin N → ℝ) (I : ℕ → Ω → Fin N)
    (lam : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  Real.exp (∑ i ∈ Finset.Icc 1 t, (lam i ω * (X (I i ω) - m +
    (1 / ((N : ℝ) - (i : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 i, (X (I j ω) - m)) - psiH 1 (lam i ω)))

/-- Definitional equality for `wsrHoeffdingNSM`. -/
@[grind =]
lemma wsrHoeffdingNSM_def {N : ℕ} {Ω : Type*} (X : Fin N → ℝ) (I : ℕ → Ω → Fin N)
    (lam : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    wsrHoeffdingNSM X I lam m t ω = Real.exp (∑ i ∈ Finset.Icc 1 t, (lam i ω * (X (I i ω) - m +
      (1 / ((N : ℝ) - (i : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 i, (X (I j ω) - m)) -
        psiH 1 (lam i ω))) := rfl

@[simp, grind =]
lemma wsrHoeffdingNSM_zero {N : ℕ} {Ω : Type*} (X : Fin N → ℝ) (I : ℕ → Ω → Fin N)
    (lam : ℕ → Ω → ℝ) (m : ℝ) (ω : Ω) : wsrHoeffdingNSM X I lam m 0 ω = 1 := by
  simp [wsrHoeffdingNSM_def]

/-- Waudby-Smith–Ramdas Hoeffding confidence-sequence center. -/
def wsrHoeffdingCenter {N : ℕ} {Ω : Type*} (X : Fin N → ℝ) (I : ℕ → Ω → Fin N)
    (lam : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.Icc 1 t,
    lam i ω * (X (I i ω) + (1 / ((N : ℝ) - (i : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 i, X (I j ω))) /
    (∑ i ∈ Finset.Icc 1 t, lam i ω * (1 + ((i : ℝ) - 1) / ((N : ℝ) - (i : ℝ) + 1)))

/-- Definitional equality for `wsrHoeffdingCenter`. -/
@[grind =]
lemma wsrHoeffdingCenter_def {N : ℕ} {Ω : Type*} (X : Fin N → ℝ) (I : ℕ → Ω → Fin N)
    (lam : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    wsrHoeffdingCenter X I lam t ω =
      (∑ i ∈ Finset.Icc 1 t, lam i ω * (X (I i ω) +
        (1 / ((N : ℝ) - (i : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 i, X (I j ω))) /
        (∑ i ∈ Finset.Icc 1 t, lam i ω * (1 + ((i : ℝ) - 1) / ((N : ℝ) - (i : ℝ) + 1))) := rfl

@[simp, grind =]
lemma wsrHoeffdingCenter_zero {N : ℕ} {Ω : Type*} (X : Fin N → ℝ) (I : ℕ → Ω → Fin N)
    (lam : ℕ → Ω → ℝ) (ω : Ω) : wsrHoeffdingCenter X I lam 0 ω = 0 := by
  simp [wsrHoeffdingCenter_def]

/-- Waudby-Smith–Ramdas Hoeffding confidence sequence `C_t^{WSR}` (defaulting to `Set.univ`
when the weighted denominator is nonpositive). -/
def wsrHoeffdingCS {N : ℕ} {Ω : Type*} (X : Fin N → ℝ) (I : ℕ → Ω → Fin N)
    (lam : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) : Set ℝ :=
  let denom := ∑ i ∈ Finset.Icc 1 t, lam i ω * (1 + ((i : ℝ) - 1) / ((N : ℝ) - (i : ℝ) + 1))
  let center := wsrHoeffdingCenter X I lam t ω
  let rad := (Real.log (2 / α) + ∑ i ∈ Finset.Icc 1 t, psiH 1 (lam i ω)) / denom
  if 0 < denom then Set.Ioo (center - rad) (center + rad) else Set.univ

/-- Definitional equality for `wsrHoeffdingCS`. -/
@[grind =]
lemma wsrHoeffdingCS_def {N : ℕ} {Ω : Type*} (X : Fin N → ℝ) (I : ℕ → Ω → Fin N)
    (lam : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) :
    wsrHoeffdingCS X I lam α t ω =
      let denom := ∑ i ∈ Finset.Icc 1 t, lam i ω * (1 + ((i : ℝ) - 1) / ((N : ℝ) - (i : ℝ) + 1))
      let center := wsrHoeffdingCenter X I lam t ω
      let rad := (Real.log (2 / α) + ∑ i ∈ Finset.Icc 1 t, psiH 1 (lam i ω)) / denom
      if 0 < denom then Set.Ioo (center - rad) (center + rad) else Set.univ := rfl

@[simp, grind =]
lemma wsrHoeffdingCS_zero {N : ℕ} {Ω : Type*} (X : Fin N → ℝ) (I : ℕ → Ω → Fin N)
    (lam : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) : wsrHoeffdingCS X I lam α 0 ω = Set.univ := by
  simp [wsrHoeffdingCS_def]

private lemma uniformAuditPop_weight {N : ℕ} {pop : AuditPopulation N} (hM : pop.M = fun _ ↦ 1)
    (i : Fin N) : pop.weight i = 1 / (N : ℝ) := by
  simp [AuditPopulation.weight_def, txWeight_def, totalMonetaryValue_def, hM]

private lemma wsr_step_ne_zero {N t i : ℕ} (ht : t ≤ N) (hi : i ∈ Finset.Icc 1 t) :
    (N : ℝ) ≠ 0 ∧ (N : ℝ) - (i : ℝ) + 1 ≠ 0 := by
  have hi1 := (Finset.mem_Icc.mp hi).1; have hiN := (Finset.mem_Icc.mp hi).2.trans ht
  exact ⟨Nat.cast_ne_zero.mpr (by omega), by
    have : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hiN; linarith⟩

private lemma card_remainingIndices_of_pairwise_ne {N : ℕ} {Ω : Type*} {I : ℕ → Ω → Fin N}
    {t : ℕ} (ht : t ≤ N) {ω : Ω}
    (hinj : ∀ j₁ ∈ Finset.Icc 1 t, ∀ j₂ ∈ Finset.Icc 1 t, j₁ ≠ j₂ → I j₁ ω ≠ I j₂ ω)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 t) :
    I i ω ∈ remainingIndices I i ω ∧
      ((remainingIndices I i ω).card : ℝ) = (N : ℝ) - (i : ℝ) + 1 := by
  have hi1 := (Finset.mem_Icc.mp hi).1; have hit := (Finset.mem_Icc.mp hi).2
  have hmem : I i ω ∈ remainingIndices I i ω := by
    rw [mem_remainingIndices_iff]; intro j hj
    exact hinj j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
      (Finset.mem_Ico.mp hj).2.le.trans hit⟩) i hi (Finset.mem_Ico.mp hj).2.ne
  refine ⟨hmem, ?_⟩
  rw [remainingIndices_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  have hinj_on : Set.InjOn (fun j ↦ I j ω) (Finset.Ico 1 i) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    by_contra hne
    exact hinj j₁ (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj₁).1,
      (Finset.mem_Ico.mp hj₁).2.le.trans hit⟩) j₂ (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Ico.mp hj₂).1, (Finset.mem_Ico.mp hj₂).2.le.trans hit⟩) hne heq
  rw [Finset.card_image_of_injOn hinj_on, Nat.card_Ico,
    Nat.cast_sub ((Nat.sub_le i 1).trans (hit.trans ht)), Nat.cast_sub hi1, Nat.cast_one]
  ring

private lemma uniform_worStepEst_eq {N : ℕ} {Ω : Type*} {pop : AuditPopulation N}
    {X : Fin N → ℝ} {I : ℕ → Ω → Fin N} (hM : pop.M = fun _ ↦ 1) (hf : pop.f = X)
    {t : ℕ} (ht : t ≤ N) {ω : Ω}
    (hinj : ∀ j₁ ∈ Finset.Icc 1 t, ∀ j₂ ∈ Finset.Icc 1 t, j₁ ≠ j₂ → I j₁ ω ≠ I j₂ ω)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 t) :
    worStepEst pop I (fun s ω' ↦ uniformRemainingDist (remainingIndices I s ω')) i ω =
      (((N : ℝ) - (i : ℝ) + 1) / (N : ℝ)) * X (I i ω) +
        (1 / (N : ℝ)) * ∑ j ∈ Finset.Ico 1 i, X (I j ω) := by
  obtain ⟨hmem, hcard⟩ := card_remainingIndices_of_pairwise_ne ht hinj hi
  obtain ⟨hN_ne, hden_ne⟩ := wsr_step_ne_zero ht hi
  rw [worStepEst_def, worObs_def, stepObs_def, uniformRemainingDist_of_mem hmem, hcard]
  simp_rw [uniformAuditPop_weight hM, hf]; rw [← Finset.mul_sum]; field_simp [hN_ne, hden_ne]

/-- NSM specialization: under `M ≡ 1`, `f = X`, uniform `q_t`, `c'_t = (N - t + 1) / N`, and
`λ'_t = λ_t N / (N - t + 1)`, `hoeffdingNSM` equals `wsrHoeffdingNSM` for `t ≤ N`. -/
theorem wsr_hoeffdingNSM_eq {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (X : Fin N → ℝ) (I : ℕ → Ω → Fin N) (lam : ℕ → Ω → ℝ)
    (hM : pop.M = fun _ ↦ 1) (hf : pop.f = X) {t : ℕ} (ht : t ≤ N) {ω : Ω}
    (hinj : ∀ j₁ ∈ Finset.Icc 1 t, ∀ j₂ ∈ Finset.Icc 1 t, j₁ ≠ j₂ → I j₁ ω ≠ I j₂ ω)
    (m : ℝ) :
    hoeffdingNSM pop I (fun s ω' ↦ uniformRemainingDist (remainingIndices I s ω'))
      (fun s ω' ↦ lam s ω' * ((N : ℝ) / ((N : ℝ) - (s : ℝ) + 1)))
      (fun s _ ↦ ((N : ℝ) - (s : ℝ) + 1) / (N : ℝ)) m t ω = wsrHoeffdingNSM X I lam m t ω := by
  rw [hoeffdingNSM_eq_stepEst pop I _ _ _ m ht ω, wsrHoeffdingNSM_def]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hN_ne, hden_ne⟩ := wsr_step_ne_zero ht hi
  have hsum_sub : ∑ j ∈ Finset.Ico 1 i, (X (I j ω) - m) =
      (∑ j ∈ Finset.Ico 1 i, X (I j ω)) - ((i : ℝ) - 1) * m := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub (Finset.mem_Icc.mp hi).1, Nat.cast_one]
  have hpsi : psiH (((N : ℝ) - (i : ℝ) + 1) / (N : ℝ))
      (lam i ω * ((N : ℝ) / ((N : ℝ) - (i : ℝ) + 1))) = psiH 1 (lam i ω) := by
    simp only [psiH_def]; field_simp [hN_ne, hden_ne]
  rw [uniform_worStepEst_eq hM hf ht hinj hi, hsum_sub, hpsi]
  congr 1; field_simp [hN_ne, hden_ne]; ring

/-- Center specialization: under `M ≡ 1`, `f = X`, uniform `q_t`, and
`λ'_t = λ_t N / (N - t + 1)`, `worWeightedMeanEst` equals `wsrHoeffdingCenter` for `t ≤ N`. -/
theorem wsr_hoeffdingCenter_eq {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (X : Fin N → ℝ) (I : ℕ → Ω → Fin N) (lam : ℕ → Ω → ℝ)
    (hM : pop.M = fun _ ↦ 1) (hf : pop.f = X) {t : ℕ} (ht : t ≤ N) {ω : Ω}
    (hinj : ∀ j₁ ∈ Finset.Icc 1 t, ∀ j₂ ∈ Finset.Icc 1 t, j₁ ≠ j₂ → I j₁ ω ≠ I j₂ ω) :
    worWeightedMeanEst pop I (fun s ω' ↦ uniformRemainingDist (remainingIndices I s ω'))
      (fun s ω' ↦ lam s ω' * ((N : ℝ) / ((N : ℝ) - (s : ℝ) + 1))) t ω =
      wsrHoeffdingCenter X I lam t ω := by
  rw [worWeightedMeanEst_def, wsrHoeffdingCenter_def]
  congr 1 <;> refine Finset.sum_congr rfl fun i hi ↦ ?_
  · obtain ⟨hN_ne, hden_ne⟩ := wsr_step_ne_zero ht hi
    rw [uniform_worStepEst_eq hM hf ht hinj hi]; field_simp [hN_ne, hden_ne]
  · obtain ⟨_, hden_ne⟩ := wsr_step_ne_zero ht hi; field_simp [hden_ne]; ring

/-- Confidence-sequence specialization: under `M ≡ 1`, `f = X`, uniform `q_t`,
`c'_t = (N - t + 1) / N`, and `λ'_t = λ_t N / (N - t + 1)`,
`hoeffdingCS = wsrHoeffdingCS ∩ Set.Icc 0 1` for all `t ≤ N`. -/
theorem wsr_hoeffdingCS_eq {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (X : Fin N → ℝ) (I : ℕ → Ω → Fin N) (lam : ℕ → Ω → ℝ)
    (hM : pop.M = fun _ ↦ 1) (hf : pop.f = X) {t : ℕ} (ht : t ≤ N) {ω : Ω}
    (hinj : ∀ j₁ ∈ Finset.Icc 1 t, ∀ j₂ ∈ Finset.Icc 1 t, j₁ ≠ j₂ → I j₁ ω ≠ I j₂ ω)
    (α : ℝ) :
    hoeffdingCS pop I (fun s ω' ↦ uniformRemainingDist (remainingIndices I s ω'))
      (fun s ω' ↦ lam s ω' * ((N : ℝ) / ((N : ℝ) - (s : ℝ) + 1)))
      (fun s _ ↦ ((N : ℝ) - (s : ℝ) + 1) / (N : ℝ)) α t ω =
      wsrHoeffdingCS X I lam α t ω ∩ Set.Icc 0 1 := by
  have hden_eq : (∑ i ∈ Finset.Icc 1 t, lam i ω * ((N : ℝ) / ((N : ℝ) - (i : ℝ) + 1))) =
      ∑ i ∈ Finset.Icc 1 t, lam i ω * (1 + ((i : ℝ) - 1) / ((N : ℝ) - (i : ℝ) + 1)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      obtain ⟨_, hden_ne⟩ := wsr_step_ne_zero ht hi; field_simp [hden_ne]; ring
  have hpsi_eq : (∑ i ∈ Finset.Icc 1 t, psiH (((N : ℝ) - (i : ℝ) + 1) / (N : ℝ))
      (lam i ω * ((N : ℝ) / ((N : ℝ) - (i : ℝ) + 1)))) =
      ∑ i ∈ Finset.Icc 1 t, psiH 1 (lam i ω) :=
    Finset.sum_congr rfl fun i hi ↦ by
      obtain ⟨hN_ne, hden_ne⟩ := wsr_step_ne_zero ht hi
      simp only [psiH_def]; field_simp [hN_ne, hden_ne]
  rw [hoeffdingCS_def, wsrHoeffdingCS_def, hden_eq, hpsi_eq,
    wsr_hoeffdingCenter_eq pop X I lam hM hf ht hinj]
  split_ifs with hden <;> simp [hden]

/-- Under uniform sequential WoR sampling with values `X i ∈ [0, 1]`, `wsrHoeffdingCS` is an
`IsAuditConfidenceSeq` for `∑ i, (1 / N) * X i`. -/
theorem wsrHoeffdingCS_isAuditConfidenceSeq {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] [NeZero N]
    {X : Fin N → ℝ} (hX : ∀ i, X i ∈ Set.Icc 0 1) {I : ℕ → Ω → Fin N} {lam : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I
      (fun s ω ↦ uniformRemainingDist (remainingIndices I s ω)))
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    {α : ℝ} (hα : 0 < α) :
    IsAuditConfidenceSeq ℱ P N (wsrHoeffdingCS X I lam α)
      (trueMisstatedFrac (fun _ ↦ 1 / (N : ℝ)) X) α := by
  let pop : AuditPopulation N := ⟨fun _ ↦ 1, X, fun _ ↦ zero_lt_one, hX⟩
  let q : ℕ → Ω → Fin N → ℝ := fun s ω ↦ uniformRemainingDist (remainingIndices I s ω)
  let lam' : ℕ → Ω → ℝ := fun s ω ↦ lam s ω * ((N : ℝ) / ((N : ℝ) - (s : ℝ) + 1))
  let c' : ℕ → Ω → ℝ := fun s _ ↦ ((N : ℝ) - (s : ℝ) + 1) / (N : ℝ)
  have hmStar_eq : pop.mStar = trueMisstatedFrac (fun _ ↦ 1 / (N : ℝ)) X := by
    rw [AuditPopulation.mStar_def]; congr 1; ext i; exact uniformAuditPop_weight rfl i
  have hcard_ae {t : ℕ} (ht : t ∈ Finset.Icc 1 N) : ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω,
      q t ω i = 1 / ((N : ℝ) - (t : ℝ) + 1) := by
    filter_upwards [hWoR.ae_pairwise_ne] with ω hpw i hi
    have hinj : ∀ j₁ ∈ Finset.Icc 1 t, ∀ j₂ ∈ Finset.Icc 1 t, j₁ ≠ j₂ → I j₁ ω ≠ I j₂ ω :=
      fun j₁ hj₁ j₂ hj₂ ↦ hpw j₁ (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp ht).2 hj₁)
        j₂ (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp ht).2 hj₂)
    obtain ⟨_, hcard⟩ := card_remainingIndices_of_pairwise_ne (Finset.mem_Icc.mp ht).2 hinj
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, le_rfl⟩)
    simp only [q, uniformRemainingDist_of_mem hi, hcard]
  have hsupp : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0 := fun t ht ↦ by
    filter_upwards [hcard_ae ht] with ω hω i hi _
    have hden_pos : 0 < (N : ℝ) - (t : ℝ) + 1 := by
      have : (t : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2; linarith
    rw [hω i hi]; exact div_ne_zero one_ne_zero hden_pos.ne'
  have hc_ge : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i / q t ω i ≤ c' t ω := fun t ht ↦ by
    filter_upwards [hcard_ae ht] with ω hω i hi
    have hden_ne : (N : ℝ) - (t : ℝ) + 1 ≠ 0 := by
      have : (t : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2; linarith
    rw [uniformAuditPop_weight rfl i, hω i hi]; simp only [c']; field_simp [hden_ne]; rfl
  have hCS := hoeffdingCS_isAuditConfidenceSeq (lam := lam') (c := c') hWoR hsupp
    (fun t ht ↦ (hlam_meas t ht).mul_const _) (fun _ _ ↦ stronglyMeasurable_const) hc_ge hα
  rw [hmStar_eq] at hCS
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have htN := (Finset.mem_Icc.mp ht).2
    have hconst (r : ℝ) : Measurable[ℱ t] (fun _ : Ω ↦ r) := measurable_const
    let denom : Ω → ℝ := fun ω ↦
      ∑ i ∈ Finset.Icc 1 t, lam i ω * (1 + ((i : ℝ) - 1) / ((N : ℝ) - (i : ℝ) + 1))
    let center : Ω → ℝ := wsrHoeffdingCenter X I lam t
    let rad : Ω → ℝ := fun ω ↦
      (Real.log (2 / α) + ∑ i ∈ Finset.Icc 1 t, psiH 1 (lam i ω)) / denom ω
    have hlam_t (i : ℕ) (hi : i ∈ Finset.Icc 1 t) : StronglyMeasurable[ℱ t] (lam i) :=
      (hlam_meas i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
        (Finset.mem_Icc.mp hi).2.trans htN⟩)).mono
        (ℱ.mono ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2))
    have hdenom_m : StronglyMeasurable[ℱ t] denom :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ (hlam_t i hi).mul_const _
    have hcenter_m : StronglyMeasurable[ℱ t] center := by
      refine (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_).div hdenom_m
      have hI_sum : StronglyMeasurable[ℱ t] (fun ω ↦ ∑ j ∈ Finset.Ico 1 i, X (I j ω)) :=
        Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ((measurable_of_finite X).comp
          ((hWoR j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
            (Finset.mem_Ico.mp hj).2.le.trans ((Finset.mem_Icc.mp hi).2.trans htN)⟩)).1.mono
              (ℱ.mono ((Finset.mem_Ico.mp hj).2.le.trans (Finset.mem_Icc.mp hi).2))
              le_rfl)).stronglyMeasurable
      have hiN : i ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans htN⟩
      exact (hlam_t i hi).mul (((measurable_of_finite X).comp ((hWoR i hiN).1.mono
        (ℱ.mono (Finset.mem_Icc.mp hi).2) le_rfl)).stronglyMeasurable.add (hI_sum.const_mul _))
    have hrad_m : StronglyMeasurable[ℱ t] rad := (stronglyMeasurable_const.add
      (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ by
        simp_rw [psiH_def]
        exact (((hlam_t i hi).pow 2).mul_const _).div stronglyMeasurable_const)).div hdenom_m
    let μ := trueMisstatedFrac (fun _ ↦ 1 / (N : ℝ)) X
    have heq : {ω | μ ∈ wsrHoeffdingCS X I lam α t ω} = ({ω | 0 < denom ω} ∩
        ({ω | center ω - rad ω < μ} ∩ {ω | μ < center ω + rad ω})) ∪ {ω | 0 < denom ω}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      by_cases hden : 0 < ∑ i ∈ Finset.Icc 1 t,
          lam i ω * (1 + ((i : ℝ) - 1) / ((N : ℝ) - (i : ℝ) + 1))
      · simp [wsrHoeffdingCS_def, hden, denom, center, rad]
      · simp [wsrHoeffdingCS_def, hden, denom]
    rw [heq]
    exact ((measurableSet_lt (hconst 0) hdenom_m.measurable).inter
      ((measurableSet_lt (hcenter_m.sub hrad_m).measurable (hconst μ)).inter
        (measurableSet_lt (hconst μ) (hcenter_m.add hrad_m).measurable))).union
      (measurableSet_lt (hconst 0) hdenom_m.measurable).compl
  · have hae_sub : ∀ᵐ ω ∂P,
        (∃ t ∈ Finset.Icc 1 N,
          trueMisstatedFrac (fun _ ↦ 1 / (N : ℝ)) X ∉ wsrHoeffdingCS X I lam α t ω) →
        (∃ t ∈ Finset.Icc 1 N,
          trueMisstatedFrac (fun _ ↦ 1 / (N : ℝ)) X ∉ hoeffdingCS pop I q lam' c' α t ω) := by
      filter_upwards [hWoR.ae_pairwise_ne] with ω hpw ⟨t, ht, hnot⟩
      refine ⟨t, ht, fun hmem ↦ hnot ?_⟩
      have hinj : ∀ j₁ ∈ Finset.Icc 1 t, ∀ j₂ ∈ Finset.Icc 1 t, j₁ ≠ j₂ → I j₁ ω ≠ I j₂ ω :=
        fun j₁ hj₁ j₂ hj₂ ↦ hpw j₁ (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp ht).2 hj₁)
          j₂ (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp ht).2 hj₂)
      have heq := wsr_hoeffdingCS_eq pop X I lam rfl rfl (Finset.mem_Icc.mp ht).2 hinj α
      change trueMisstatedFrac (fun _ ↦ 1 / (N : ℝ)) X ∈
        hoeffdingCS pop I q lam' c' α t ω at hmem
      rw [heq] at hmem; exact hmem.1
    have hle_real : P.real {ω | ∃ t ∈ Finset.Icc 1 N,
        trueMisstatedFrac (fun _ ↦ 1 / (N : ℝ)) X ∉ wsrHoeffdingCS X I lam α t ω} ≤
        P.real {ω | ∃ t ∈ Finset.Icc 1 N,
          trueMisstatedFrac (fun _ ↦ 1 / (N : ℝ)) X ∉ hoeffdingCS pop I q lam' c' α t ω} := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
    exact hle_real.trans hCS.2

end WSRRecovery

/-! ### 5. Non-vacuity witness on `WoRSpace 3` and `benchmarkPropMMeasure` -/

section NonVacuityWitness

/-- The predictable minimax `prop-M` scale bound `c_t = ∑ i ∈ \mathcal{N}_t, \pi(i)`. -/
def propMScaleBound {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ remainingIndices I t ω, pop.weight i

/-- Definitional equality for `propMScaleBound`. -/
@[grind =]
lemma propMScaleBound_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (t : ℕ) (ω : Ω) :
    propMScaleBound pop I t ω = ∑ i ∈ remainingIndices I t ω, pop.weight i := rfl

/-- Under `IsSequentialWoRSampling`, `propMScaleBound pop I t` is `ℱ (t - 1)`-strongly measurable
for every `t ∈ Finset.Icc 1 N`. -/
theorem propMScaleBound_stronglyMeasurable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (pop : AuditPopulation N) {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} (hWoR : IsSequentialWoRSampling ℱ P I q)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    StronglyMeasurable[ℱ (t - 1)] (propMScaleBound pop I t) := by
  have heq : propMScaleBound pop I t = fun ω ↦
      ∑ i : Fin N, {ω' | i ∈ remainingIndices I t ω'}.indicator (fun _ ↦ pop.weight i) ω := by
    ext ω; rw [propMScaleBound_def]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter]
    exact congrArg (fun s ↦ ∑ i ∈ s, pop.weight i) (by ext i; simp)
  rw [heq]
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ stronglyMeasurable_const.indicator ?_
  have hmem : {ω' | i ∈ remainingIndices I t ω'} =
      (⋃ j ∈ Finset.Ico 1 t, {ω' | I j ω' = i})ᶜ := by ext ω'; simp [mem_remainingIndices_iff]
  rw [hmem]; refine (Finset.measurableSet_biUnion _ fun j hj ↦ ?_).compl
  have hjt : j ≤ t - 1 := Nat.le_pred_of_lt (Finset.mem_Ico.mp hj).2
  have hjN : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
    hjt.trans ((Nat.sub_le t 1).trans (Finset.mem_Icc.mp ht).2)⟩
  exact ℱ.mono hjt _ ((hWoR j hjN).1 (MeasurableSet.singleton i))

private lemma benchmarkAuditPop3_weight (i : Fin 3) :
    benchmarkAuditPop3.weight i = ![1 / 10, 3 / 10, 3 / 5] i := by
  have hM : benchmarkAuditPop3.M = ![100, 300, 600] := rfl
  rw [AuditPopulation.weight_def, txWeight_def, totalMonetaryValue_def, hM, Fin.sum_univ_three]
  fin_cases i <;> norm_num

private lemma propMScaleBound_benchmark_sq_sum (ω : WoRSpace 3) :
    (propMScaleBound benchmarkAuditPop3 (worSpaceIndex 3) 1 ω) ^ 2 +
      (propMScaleBound benchmarkAuditPop3 (worSpaceIndex 3) 2 ω) ^ 2 +
      (propMScaleBound benchmarkAuditPop3 (worSpaceIndex 3) 3 ω) ^ 2 ≤ 217 / 100 := by
  have hc1 : propMScaleBound benchmarkAuditPop3 (worSpaceIndex 3) 1 ω = 1 := by
    simp [propMScaleBound_def, benchmarkAuditPop3.isWeightDist.sum_eq_one]
  have h2_le : propMScaleBound benchmarkAuditPop3 (worSpaceIndex 3) 2 ω ≤ 9 / 10 := by
    have hrem2 : remainingIndices (worSpaceIndex 3) 2 ω =
        Finset.univ \ {worSpaceIndex 3 1 ω} := by
      ext i; simp only [mem_remainingIndices_iff, Finset.mem_Ico, Finset.mem_sdiff,
        Finset.mem_univ, Finset.mem_singleton, true_and]
      exact ⟨fun h ↦ (h 1 ⟨le_rfl, by norm_num⟩).symm, fun h j ⟨hj1, hj2⟩ ↦
        (show j = 1 by omega) ▸ Ne.symm h⟩
    have hw_ge (i : Fin 3) : 1 / 10 ≤ benchmarkAuditPop3.weight i := by
      fin_cases i <;> rw [benchmarkAuditPop3_weight] <;> norm_num
    rw [propMScaleBound_def, hrem2, Finset.sum_sdiff_eq_sub (Finset.subset_univ _),
      Finset.sum_singleton, benchmarkAuditPop3.isWeightDist.sum_eq_one]
    linarith [hw_ge (worSpaceIndex 3 1 ω)]
  have h2_nn : 0 ≤ propMScaleBound benchmarkAuditPop3 (worSpaceIndex 3) 2 ω :=
    Finset.sum_nonneg fun i _ ↦ benchmarkAuditPop3.isWeightDist.nonneg i
  have h3_le : propMScaleBound benchmarkAuditPop3 (worSpaceIndex 3) 3 ω ≤ 3 / 5 := by
    obtain ⟨_, hc⟩ := card_remainingIndices_of_pairwise_ne (N := 3) le_rfl
      (fun j₁ hj₁ j₂ hj₂ ↦ worSpaceIndex_pairwise_ne ω hj₁ hj₂)
      (Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
      (Nat.cast_injective (by rw [hc]; norm_num :
        ((remainingIndices (worSpaceIndex 3) 3 ω).card : ℝ) = (1 : ℕ)))
    rw [propMScaleBound_def, ha, Finset.sum_singleton]
    fin_cases a <;> rw [benchmarkAuditPop3_weight] <;> norm_num
  have h3_nn : 0 ≤ propMScaleBound benchmarkAuditPop3 (worSpaceIndex 3) 3 ω :=
    Finset.sum_nonneg fun i _ ↦ benchmarkAuditPop3.isWeightDist.nonneg i
  rw [hc1]
  nlinarith [sq_nonneg (9 / 10 - propMScaleBound benchmarkAuditPop3 (worSpaceIndex 3) 2 ω),
    sq_nonneg (3 / 5 - propMScaleBound benchmarkAuditPop3 (worSpaceIndex 3) 3 ω)]

/-- **Concrete `WoRSpace 3` / `benchmarkPropMMeasure` non-vacuity witness**: under adaptive
`prop-M` sampling on `benchmarkAuditPop3` (`m* = 16 / 25`) with `λ ≡ 2`, `propMScaleBound`, and
`α = 1 / 2`, `hoeffdingCS` is an `IsAuditConfidenceSeq`, has width `≤ 9 / 10` everywhere, yields a
`(9 / 10, 1 / 2)`-RLFA, and contains `m*` at `Equiv.refl (Fin 3)`. -/
theorem benchmarkHoeffdingCS_nonvacuity :
    let pop := benchmarkAuditPop3
    let I := worSpaceIndex 3
    let ℱ := worSpaceFiltration 3
    let P := benchmarkPropMMeasure
    let q := worSpaceStrategy 3 (propMAdaptiveRule pop)
    let lam : ℕ → WoRSpace 3 → ℝ := fun _ _ ↦ 2
    let c := propMScaleBound pop I
    let α : ℝ := 1 / 2
    let C := hoeffdingCS pop I q lam c α
    let ω₀ : WoRSpace 3 := ⟨Equiv.refl (Fin 3), (Equiv.refl (Fin 3)).injective⟩
    IsAuditConfidenceSeq ℱ P 3 C pop.mStar α ∧
      (∀ ω : WoRSpace 3, setWidth (C 3 ω) ≤ 9 / 10 ∧ C 3 ω ≠ Set.Icc 0 1) ∧
      IsRLFA P (fun ω ↦ C (auditStoppingTime 3 C (9 / 10) ω) ω) pop.mStar (9 / 10) α ∧
      pop.mStar ∈ C 3 ω₀ := by
  dsimp only
  let pop := benchmarkAuditPop3; let I := worSpaceIndex 3; let ℱ := worSpaceFiltration 3
  let q := worSpaceStrategy 3 (propMAdaptiveRule pop); let lam : ℕ → WoRSpace 3 → ℝ := fun _ _ ↦ 2
  let c := propMScaleBound pop I; let α : ℝ := 1 / 2; let C := hoeffdingCS pop I q lam c α
  let ω₀ : WoRSpace 3 := ⟨Equiv.refl (Fin 3), (Equiv.refl (Fin 3)).injective⟩
  have hProb : IsProbabilityMeasure benchmarkPropMMeasure := inferInstanceAs
    (IsProbabilityMeasure (worSpaceMeasure (propMAdaptiveRule benchmarkAuditPop3)
      (isAdaptiveWoRRule_propMAdaptiveRule benchmarkAuditPop3)))
  have hWoR : IsSequentialWoRSampling ℱ benchmarkPropMMeasure I q :=
    isSequentialWoRSampling_benchmarkPropMMeasure
  have hq_eq {t : ℕ} (ht : t ∈ Finset.Icc 1 3) (ω : WoRSpace 3) :
      q t ω = propMDist (remainingIndices I t ω) pop.weight := by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hq0 : q t ω =
        propMDist (Finset.univ \ Finset.univ.image (worSpacePrefix 3 (t - 1) ω)) pop.weight := rfl
    rw [hq0, remainingIndices_def]; congr 2; ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ico, worSpacePrefix_def]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1 + 1, ⟨Nat.succ_pos _, by omega⟩, hj⟩,
      fun ⟨j, ⟨hj1, hjt⟩, hj⟩ ↦ ⟨⟨j - 1, by omega⟩, by simpa [show j - 1 + 1 = j by omega]⟩⟩
  have hsupp : ∀ t ∈ Finset.Icc 1 3, ∀ᵐ ω ∂benchmarkPropMMeasure,
      ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0 := fun t ht ↦
    Eventually.of_forall fun ω i hi _ ↦ by
      rw [hq_eq ht ω, propMDist_of_mem pop.weight hi]
      exact div_ne_zero (txWeight_pos pop.m_pos i).ne'
        (Finset.sum_pos (fun j _ ↦ txWeight_pos pop.m_pos j) ⟨i, hi⟩).ne'
  have hc_ge : ∀ t ∈ Finset.Icc 1 3, ∀ᵐ ω ∂benchmarkPropMMeasure,
      ∀ i ∈ remainingIndices I t ω, pop.weight i / q t ω i ≤ c t ω := fun t ht ↦
    Eventually.of_forall fun ω i hi ↦ by
      rw [hq_eq ht ω, propMDist_of_mem pop.weight hi, div_div_eq_mul_div, mul_div_cancel_left₀ _
        (by rw [AuditPopulation.weight_def]; exact (txWeight_pos pop.m_pos i).ne')]
      exact le_rfl
  have hCS := @hoeffdingCS_isAuditConfidenceSeq 3 (WoRSpace 3) _ ℱ benchmarkPropMMeasure hProb _
    pop I q lam c hWoR hsupp (fun _ _ ↦ stronglyMeasurable_const)
    (fun t ht ↦ propMScaleBound_stronglyMeasurable pop hWoR ht) hc_ge α (by norm_num)
  have hIcc13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hden_val (ω : WoRSpace 3) : ∑ i ∈ Finset.Icc 1 3, lam i ω = 6 := by
    rw [hIcc13]; norm_num [lam]
  have hpsi_val (ω : WoRSpace 3) : ∑ i ∈ Finset.Icc 1 3, psiH (c i ω) (lam i ω) =
      ((c 1 ω) ^ 2 + (c 2 ω) ^ 2 + (c 3 ω) ^ 2) / 2 := by
    rw [hIcc13, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; simp only [lam, psiH_def]; ring
  have hlog4_eq : Real.log (2 / α) = 2 * Real.log 2 := by
    rw [show (2 : ℝ) / α = 2 * 2 by norm_num [α], Real.log_mul two_ne_zero two_ne_zero]; ring
  have hwidth (ω : WoRSpace 3) : setWidth (C 3 ω) ≤ 9 / 10 ∧ C 3 ω ≠ Set.Icc 0 1 := by
    have hden_pos : 0 < ∑ i ∈ Finset.Icc 1 3, lam i ω := by rw [hden_val ω]; norm_num
    have hlog4_pos : 0 < Real.log (2 / α) := by rw [hlog4_eq]; linarith [Real.log_two_gt_d9]
    have hle := setWidth_hoeffdingCS_le pop I q lam c α 3 ω hden_pos
      (div_nonneg (add_nonneg hlog4_pos.le (Finset.sum_nonneg fun _ _ ↦ psiH_nonneg _ _))
        hden_pos.le)
    have hsum_sq := propMScaleBound_benchmark_sq_sum ω
    have hlog_lt : Real.log (2 / α) < 139 / 100 := by rw [hlog4_eq]; linarith [Real.log_two_lt_d9]
    have hw_le : setWidth (C 3 ω) ≤ 9 / 10 := by
      refine hle.trans ?_; rw [hden_val ω, hpsi_val ω]
      change 2 * ((Real.log (2 / α) + ((c 1 ω) ^ 2 + (c 2 ω) ^ 2 + (c 3 ω) ^ 2) / 2) / 6) ≤
        9 / 10; linarith
    refine ⟨hw_le, fun heq ↦ ?_⟩
    have h1 : setWidth (C 3 ω) = 1 := by rw [heq, setWidth_Icc zero_le_one]; norm_num
    linarith
  have hRLFA := @hoeffdingCS_isRLFA 3 (WoRSpace 3) _ ℱ benchmarkPropMMeasure hProb _
    pop I q lam c hWoR hsupp (fun _ _ ↦ stronglyMeasurable_const)
    (fun t ht ↦ propMScaleBound_stronglyMeasurable pop hWoR ht) hc_ge α (9 / 10) (by norm_num)
    fun ω ↦ ⟨3, by simp, (hwidth ω).1⟩
  have hm_mem : pop.mStar ∈ C 3 ω₀ := by
    have hI1 : I 1 ω₀ = 0 := by simp [I, worSpaceIndex_of_mem, ω₀]
    have hI2 : I 2 ω₀ = 1 := by simp [I, worSpaceIndex_of_mem, ω₀]
    have hI3 : I 3 ω₀ = 2 := by simp [I, worSpaceIndex_of_mem, ω₀]
    have hrem1 : remainingIndices I 1 ω₀ = Finset.univ := remainingIndices_one I ω₀
    have hrem2 : remainingIndices I 2 ω₀ = {1, 2} := by
      ext i; simp only [mem_remainingIndices_iff, Finset.mem_Ico, Finset.mem_insert,
        Finset.mem_singleton]; refine ⟨fun h ↦ ?_, ?_⟩
      · have h1 := h 1 ⟨le_rfl, by norm_num⟩; rw [hI1] at h1; fin_cases i <;> simp_all
      · rintro (rfl | rfl) j ⟨hj1, hj2⟩ <;>
          (have hj : j = 1 := by omega
           subst hj; rw [hI1]; decide)
    have hrem3 : remainingIndices I 3 ω₀ = {2} := by
      ext i; simp only [mem_remainingIndices_iff, Finset.mem_Ico, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, ?_⟩
      · have h1 := h 1 ⟨le_rfl, by norm_num⟩; have h2 := h 2 ⟨by norm_num, by norm_num⟩
        rw [hI1] at h1; rw [hI2] at h2; fin_cases i <;> simp_all
      · rintro rfl j ⟨hj1, hj2⟩
        rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> [rw [hI1]; rw [hI2]] <;> decide
    have hc1 : c 1 ω₀ = 1 := by
      dsimp only [c]; simp [propMScaleBound_def, hrem1, pop.isWeightDist.sum_eq_one]
    have hc2 : c 2 ω₀ = 9 / 10 := by
      dsimp only [c]; rw [propMScaleBound_def, hrem2, Finset.sum_pair (by decide),
        benchmarkAuditPop3_weight 1, benchmarkAuditPop3_weight 2]; norm_num
    have hc3 : c 3 ω₀ = 3 / 5 := by
      dsimp only [c]; rw [propMScaleBound_def, hrem3, Finset.sum_singleton,
        benchmarkAuditPop3_weight 2]; norm_num
    have hf_val (i : Fin 3) : pop.f i = ![1 / 10, 1 / 2, 4 / 5] i := by fin_cases i <;> rfl
    have hstep1 : worStepEst pop I q 1 ω₀ = 1 / 10 := by
      rw [worStepEst_def, worObs_def, stepObs_def, hI1, hq_eq (by simp) ω₀,
        propMDist_of_mem pop.weight (by simp [hrem1])]
      change pop.f 0 * (pop.weight 0 / (pop.weight 0 / c 1 ω₀)) +
        ∑ j ∈ Finset.Ico 1 1, pop.weight (I j ω₀) * pop.f (I j ω₀) = 1 / 10
      rw [hc1, benchmarkAuditPop3_weight 0, hf_val 0]; simp
    have hstep2 : worStepEst pop I q 2 ω₀ = 46 / 100 := by
      rw [worStepEst_def, worObs_def, stepObs_def, hI2, hq_eq (by simp) ω₀,
        propMDist_of_mem pop.weight (by simp [hrem2])]
      change pop.f 1 * (pop.weight 1 / (pop.weight 1 / c 2 ω₀)) +
        ∑ j ∈ Finset.Ico 1 2, pop.weight (I j ω₀) * pop.f (I j ω₀) = 46 / 100
      rw [hc2, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, hI1,
        benchmarkAuditPop3_weight 0, benchmarkAuditPop3_weight 1, hf_val 0, hf_val 1]; norm_num
    have hstep3 : worStepEst pop I q 3 ω₀ = 16 / 25 := by
      rw [worStepEst_def, worObs_def, stepObs_def, hI3, hq_eq (by simp) ω₀,
        propMDist_of_mem pop.weight (by simp [hrem3])]
      change pop.f 2 * (pop.weight 2 / (pop.weight 2 / c 3 ω₀)) +
        ∑ j ∈ Finset.Ico 1 3, pop.weight (I j ω₀) * pop.f (I j ω₀) = 16 / 25
      rw [hc3, show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide), hI1, hI2,
        benchmarkAuditPop3_weight 0, benchmarkAuditPop3_weight 1, benchmarkAuditPop3_weight 2,
        hf_val 0, hf_val 1, hf_val 2]; norm_num
    have hcenter : worWeightedMeanEst pop I q lam 3 ω₀ = 2 / 5 := by
      rw [worWeightedMeanEst_def, hden_val ω₀, hIcc13, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [lam]; rw [hstep1, hstep2, hstep3]; norm_num
    have hpsi0 : ∑ i ∈ Finset.Icc 1 3, psiH (c i ω₀) (lam i ω₀) = 217 / 200 := by
      rw [hpsi_val ω₀, hc1, hc2, hc3]; norm_num
    have hlog_gt : 138 / 100 < Real.log (2 / α) := by rw [hlog4_eq]; linarith [Real.log_two_gt_d9]
    change pop.mStar ∈ hoeffdingCS pop I q lam c α 3 ω₀
    rw [hoeffdingCS_def, hcenter, hpsi0, hden_val ω₀,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (0 : ℝ) < 6) h),
      Set.mem_inter_iff, Set.mem_Ioo, benchmarkAuditPop3_mStar]
    exact ⟨⟨by linarith, by linarith⟩, by norm_num⟩
  exact ⟨hCS, hwidth, hRLFA, hm_mem⟩

end NonVacuityWitness

end

end Papers.arxiv_2305_06884
