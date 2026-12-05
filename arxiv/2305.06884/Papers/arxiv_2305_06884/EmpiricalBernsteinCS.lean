module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar, Ziyu Xu, Zachary C. Lipton, Pierre J. Liang, and Aaditya Ramdas,
"Risk-limiting Financial Audits via Weighted Sampling without Replacement", arXiv:2305.06884 (v1),
https://arxiv.org/abs/2305.06884. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_06884.HoeffdingCS

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.FinCases

/-!
# Empirical-Bernstein Confidence Sequences and Population Mirroring

Formalizes Appendix D.2 of `arXiv:2305.06884v1` under standard Lean axioms:
1. **Population mirroring (`1 - f`)**: `AuditPopulation.mirror` preserving `M` and weights `π`.
2. **Empirical-Bernstein NSMs (`M_t^{EB}`, `{M'}_t^{EB}`)**: `ebNSM`, `mirroredEbNSM`, positivity,
   one-step updates, cumulative-estimator formulas, and `ℱ`-adaptedness.
3. **Test supermartingale (`prop:EBNSM`)**: `prop_ebNSM_left`, `prop_ebNSM_mirrored`, `prop_EBNSM`
   via predictable truncation (`ebTruncSet`) without boundedness/integrability on `λ`, `c`, `1/q`.
4. **Closed-form CS (`C_t^{EB}`)**: `empiricalBernsteinCS`, `mem_empiricalBernsteinCS_iff`,
   `empiricalBernsteinCS_isAuditConfidenceSeq`, `empiricalBernsteinCS_isRLFA`.
5. **Non-vacuity witness on `WoRSpace 3`**: `benchmarkEmpiricalBernsteinCS_nonvacuity`.

## Main declarations

- `Papers.arxiv_2305_06884.AuditPopulation.mirror`, `Papers.arxiv_2305_06884.ebNSM`,
  `Papers.arxiv_2305_06884.mirroredEbNSM`, `Papers.arxiv_2305_06884.prop_ebNSM_left`,
  `Papers.arxiv_2305_06884.prop_ebNSM_mirrored`, `Papers.arxiv_2305_06884.prop_EBNSM`.
- `Papers.arxiv_2305_06884.empiricalBernsteinCS`,
  `Papers.arxiv_2305_06884.mem_empiricalBernsteinCS_iff`,
  `Papers.arxiv_2305_06884.empiricalBernsteinCS_isAuditConfidenceSeq`,
  `Papers.arxiv_2305_06884.empiricalBernsteinCS_isRLFA`,
  `Papers.arxiv_2305_06884.benchmarkEmpiricalBernsteinCS_nonvacuity`.

## Source correspondence

From `tex/appendix.tex`, Section D.2 (lines 125–191):

- `\label{prop:EBNSM}` and `\label{eqn:EBIncrement}` (lines 130–188): `AuditPopulation.mirror`,
  `ebNSM`, `mirroredEbNSM`, `prop_ebNSM_left`, `prop_ebNSM_mirrored`, `prop_EBNSM`,
  `empiricalBernsteinCS`, `empiricalBernsteinCS_isAuditConfidenceSeq`,
  `empiricalBernsteinCS_isRLFA`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2305_06884

noncomputable section

/-! ### 1. Population mirroring (`1 - f`) -/

section PopulationMirroring

/-- Mirrored audit population replacing `f(i)` with `1 - f(i)` while preserving `M(i)`. -/
def AuditPopulation.mirror {N : ℕ} (pop : AuditPopulation N) : AuditPopulation N :=
  ⟨pop.M, fun i ↦ 1 - pop.f i, pop.m_pos,
    fun i ↦ ⟨sub_nonneg.mpr (pop.f_mem i).2, sub_le_self _ (pop.f_mem i).1⟩⟩

/-- Definitional equality for `AuditPopulation.mirror`. -/
@[grind =] lemma AuditPopulation.mirror_def {N : ℕ} (pop : AuditPopulation N) :
    pop.mirror = ⟨pop.M, fun i ↦ 1 - pop.f i, pop.m_pos,
      fun i ↦ ⟨sub_nonneg.mpr (pop.f_mem i).2, sub_le_self _ (pop.f_mem i).1⟩⟩ := rfl

/-- Population mirroring preserves reported monetary values `pop.M`. -/
@[simp, grind =] lemma AuditPopulation.mirror_M {N : ℕ} (pop : AuditPopulation N) :
    pop.mirror.M = pop.M := rfl

/-- Population mirroring maps each transaction fraction `pop.f i` to `1 - pop.f i`. -/
@[simp, grind =] lemma AuditPopulation.mirror_f {N : ℕ} (pop : AuditPopulation N) (i : Fin N) :
    pop.mirror.f i = 1 - pop.f i := rfl

/-- Population mirroring preserves normalized transaction weights `pop.weight`. -/
@[simp, grind =] theorem AuditPopulation.mirror_weight {N : ℕ} (pop : AuditPopulation N) :
    pop.mirror.weight = pop.weight := rfl

/-- For a nonempty audit population, `pop.mirror.mStar = 1 - pop.mStar`. -/
@[simp, grind =] theorem AuditPopulation.mirror_mStar {N : ℕ} [NeZero N]
    (pop : AuditPopulation N) : pop.mirror.mStar = 1 - pop.mStar := by
  simp_rw [AuditPopulation.mStar_def, trueMisstatedFrac_def, AuditPopulation.mirror_weight,
    AuditPopulation.mirror_f, mul_sub, mul_one, Finset.sum_sub_distrib,
    pop.isWeightDist.sum_eq_one]

/-- Population mirroring is an involution: `pop.mirror.mirror = pop`. -/
@[simp, grind =] theorem AuditPopulation.mirror_mirror {N : ℕ} (pop : AuditPopulation N) :
    pop.mirror.mirror = pop := by ext i <;> [rfl; exact sub_sub_cancel 1 (pop.f i)]

end PopulationMirroring

/-! ### 2. Empirical-Bernstein nonnegative supermartingales (`M_t^{EB}` and `{M'}_t^{EB}`) -/

section EmpiricalBernsteinNSM

variable {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
  (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) (m : ℝ)

/-- The empirical-Bernstein nonnegative supermartingale `M_t^{EB}(m)`, frozen for `t ≥ N`. -/
def ebNSM (t : ℕ) (ω : Ω) : ℝ :=
  if t = 0 then 1 else Real.exp (∑ i ∈ Finset.Icc 1 (min t N),
    (lam i ω * (worObs pop I q i ω - worRemMean pop I i ω m) -
      (worObs pop I q i ω - worMeanEst pop I q (i - 1) ω) ^ 2 * psiE (c i ω) (lam i ω)))

/-- Definitional equality for `ebNSM`. -/
@[grind =] lemma ebNSM_def (t : ℕ) (ω : Ω) :
    ebNSM pop I q lam c m t ω = if t = 0 then 1 else Real.exp (∑ i ∈ Finset.Icc 1 (min t N),
      (lam i ω * (worObs pop I q i ω - worRemMean pop I i ω m) -
        (worObs pop I q i ω - worMeanEst pop I q (i - 1) ω) ^ 2 * psiE (c i ω) (lam i ω))) := rfl

/-- At time `0`, `ebNSM` equals `1`. -/
@[simp, grind =] lemma ebNSM_zero (ω : Ω) : ebNSM pop I q lam c m 0 ω = 1 := rfl

/-- `ebNSM` is strictly positive everywhere. -/
theorem ebNSM_pos (t : ℕ) (ω : Ω) : 0 < ebNSM pop I q lam c m t ω := by
  rw [ebNSM_def]; split_ifs <;> [exact zero_lt_one; exact Real.exp_pos _]

/-- `ebNSM` is nonnegative everywhere. -/
theorem ebNSM_nonneg (t : ℕ) (ω : Ω) : 0 ≤ ebNSM pop I q lam c m t ω :=
  (ebNSM_pos pop I q lam c m t ω).le

/-- One-step multiplicative update for `ebNSM` when `t < N`. -/
theorem ebNSM_succ_of_le {t : ℕ} (ht : t < N) (ω : Ω) :
    ebNSM pop I q lam c m (t + 1) ω = ebNSM pop I q lam c m t ω * Real.exp
      (lam (t + 1) ω * (worObs pop I q (t + 1) ω - worRemMean pop I (t + 1) ω m) -
        (worObs pop I q (t + 1) ω - worMeanEst pop I q t ω) ^ 2 *
          psiE (c (t + 1) ω) (lam (t + 1) ω)) := by
  rw [ebNSM_def, ebNSM_def, min_eq_left ht, min_eq_left ht.le]
  cases t with
  | zero => simp
  | succ k =>
    have hsp : Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [hsp, Finset.sum_insert (by simp), Real.exp_add, mul_comm, Nat.add_sub_cancel]

/-- For `N ≤ t`, `ebNSM` stays constant from `t` to `t + 1`. -/
theorem ebNSM_succ_of_ge {t : ℕ} (ht : N ≤ t) (ω : Ω) :
    ebNSM pop I q lam c m (t + 1) ω = ebNSM pop I q lam c m t ω := by
  rw [ebNSM_def, ebNSM_def, min_eq_right (ht.trans (Nat.le_succ t)), min_eq_right ht]
  cases t with | zero => have hN : N = 0 := Nat.le_zero.mp ht; subst hN; simp | succ _ => simp

/-- For every `t ≤ N`, `ebNSM` matches the cumulative-estimator representation. -/
theorem ebNSM_eq_stepEst {t : ℕ} (ht : t ≤ N) (ω : Ω) :
    ebNSM pop I q lam c m t ω = Real.exp (∑ i ∈ Finset.Icc 1 t,
      (lam i ω * (worStepEst pop I q i ω - m) -
        (worObs pop I q i ω - worMeanEst pop I q (i - 1) ω) ^ 2 * psiE (c i ω) (lam i ω))) := by
  rw [ebNSM_def, min_eq_left ht]; cases t with
  | zero => simp
  | succ _ => simpa only [Nat.succ_ne_zero, ↓reduceIte] using
      congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ by rw [worObs_sub_worRemMean])

/-- The mirrored empirical-Bernstein nonnegative supermartingale `{M'}_t^{EB}(m)`. -/
def mirroredEbNSM (t : ℕ) (ω : Ω) : ℝ := ebNSM pop.mirror I q lam c (1 - m) t ω

/-- Definitional equality for `mirroredEbNSM`. -/
@[grind =] lemma mirroredEbNSM_def (t : ℕ) (ω : Ω) :
    mirroredEbNSM pop I q lam c m t ω = ebNSM pop.mirror I q lam c (1 - m) t ω := rfl

/-- At time `0`, `mirroredEbNSM` equals `1`. -/
@[simp, grind =] lemma mirroredEbNSM_zero (ω : Ω) : mirroredEbNSM pop I q lam c m 0 ω = 1 := rfl

/-- `mirroredEbNSM` is strictly positive everywhere. -/
theorem mirroredEbNSM_pos (t : ℕ) (ω : Ω) : 0 < mirroredEbNSM pop I q lam c m t ω :=
  ebNSM_pos pop.mirror I q lam c (1 - m) t ω

/-- `mirroredEbNSM` is nonnegative everywhere. -/
theorem mirroredEbNSM_nonneg (t : ℕ) (ω : Ω) : 0 ≤ mirroredEbNSM pop I q lam c m t ω :=
  (mirroredEbNSM_pos pop I q lam c m t ω).le

/-- One-step multiplicative update for `mirroredEbNSM` when `t < N`. -/
theorem mirroredEbNSM_succ_of_le {t : ℕ} (ht : t < N) (ω : Ω) :
    mirroredEbNSM pop I q lam c m (t + 1) ω = mirroredEbNSM pop I q lam c m t ω * Real.exp
      (lam (t + 1) ω *
          (worObs pop.mirror I q (t + 1) ω - worRemMean pop.mirror I (t + 1) ω (1 - m)) -
        (worObs pop.mirror I q (t + 1) ω - worMeanEst pop.mirror I q t ω) ^ 2 *
          psiE (c (t + 1) ω) (lam (t + 1) ω)) :=
  ebNSM_succ_of_le pop.mirror I q lam c (1 - m) ht ω

/-- For `N ≤ t`, `mirroredEbNSM` stays constant from `t` to `t + 1`. -/
theorem mirroredEbNSM_succ_of_ge {t : ℕ} (ht : N ≤ t) (ω : Ω) :
    mirroredEbNSM pop I q lam c m (t + 1) ω = mirroredEbNSM pop I q lam c m t ω :=
  ebNSM_succ_of_ge pop.mirror I q lam c (1 - m) ht ω

/-- For every `t ≤ N`, `mirroredEbNSM` matches the cumulative-estimator representation. -/
theorem mirroredEbNSM_eq_stepEst {t : ℕ} (ht : t ≤ N) (ω : Ω) :
    mirroredEbNSM pop I q lam c m t ω = Real.exp (∑ i ∈ Finset.Icc 1 t,
      (lam i ω * (worStepEst pop.mirror I q i ω - (1 - m)) -
        (worObs pop.mirror I q i ω - worMeanEst pop.mirror I q (i - 1) ω) ^ 2 *
          psiE (c i ω) (lam i ω))) :=
  ebNSM_eq_stepEst pop.mirror I q lam c (1 - m) ht ω

/-- At `m = pop.mStar`, `mirroredEbNSM` equals `ebNSM` for `pop.mirror` at `pop.mirror.mStar`. -/
theorem mirroredEbNSM_mStar_eq [NeZero N] (t : ℕ) (ω : Ω) :
    mirroredEbNSM pop I q lam c pop.mStar t ω =
      ebNSM pop.mirror I q lam c pop.mirror.mStar t ω := by
  rw [mirroredEbNSM_def, AuditPopulation.mirror_mStar]

end EmpiricalBernsteinNSM

private lemma stronglyMeasurable_psiE {Ω : Type*} {m : MeasurableSpace Ω} {c lam : Ω → ℝ}
    (hc : StronglyMeasurable[m] c) (hlam : StronglyMeasurable[m] lam) :
    StronglyMeasurable[m] (fun ω ↦ psiE (c ω) (lam ω)) := by
  simp_rw [psiE_def]
  exact (((Real.measurable_log.comp (stronglyMeasurable_const.sub (hc.mul hlam)).measurable
    : Measurable[m] _).stronglyMeasurable).neg.sub (hc.mul hlam)).div (hc.pow 2)

/-- Under `IsSequentialWoRSampling` and predictable `lam`, `c`, `ebNSM` is `ℱ`-adapted. -/
theorem stronglyAdapted_ebNSM {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} (pop : AuditPopulation N) {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}
    {lam c : ℕ → Ω → ℝ} (m : ℝ) (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t)) :
    StronglyAdapted ℱ (ebNSM pop I q lam c m) := fun t ↦ by
  cases t with
  | zero => exact stronglyMeasurable_const
  | succ k =>
    rw [show ebNSM pop I q lam c m (k + 1) = fun ω ↦ Real.exp (∑ i ∈ Finset.Icc 1
        (min (k + 1) N), (lam i ω * (worObs pop I q i ω - worRemMean pop I i ω m) -
          (worObs pop I q i ω - worMeanEst pop I q (i - 1) ω) ^ 2 * psiE (c i ω) (lam i ω)))
      from funext fun ω ↦ by simp only [ebNSM_def, Nat.add_one_ne_zero, ↓reduceIte]]
    refine Real.continuous_exp.comp_stronglyMeasurable (Finset.stronglyMeasurable_fun_sum _
      fun i hi ↦ ?_)
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    have hiN := Finset.mem_Icc.mpr ⟨hi1, hik.trans (min_le_right _ _)⟩
    have hk := hik.trans (min_le_left _ _); have hp := (Nat.sub_le i 1).trans hk
    have hl := (hlam_meas i hiN).mono (ℱ.mono hp)
    have hZ := (worObs_stronglyMeasurable (pop := pop) hWoR hiN).mono (ℱ.mono hk)
    have hmu := (worMeanEst_stronglyMeasurable (pop := pop) hWoR
      ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hiN).2)).mono (ℱ.mono hp)
    exact (hl.mul (hZ.sub ((worRemMean_stronglyMeasurable (pop := pop) hWoR hiN m).mono
      (ℱ.mono hp)))).sub (((hZ.sub hmu).pow 2).mul
      (stronglyMeasurable_psiE ((hc_meas i hiN).mono (ℱ.mono hp)) hl))

/-- Under `IsSequentialWoRSampling` and predictable `lam`, `c`, `mirroredEbNSM` is `ℱ`-adapted. -/
theorem stronglyAdapted_mirroredEbNSM {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (pop : AuditPopulation N) {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {lam c : ℕ → Ω → ℝ} (m : ℝ) (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t)) :
    StronglyAdapted ℱ (mirroredEbNSM pop I q lam c m) :=
  stronglyAdapted_ebNSM pop.mirror (1 - m) hWoR hlam_meas hc_meas

/-! ### 3. Empirical-Bernstein test supermartingale theorem (`prop:EBNSM`) -/

section EbNSMProof

private def ebTruncSet {N : ℕ} {Ω : Type*} (s : Set Ω) (M_prev lam_step c_step : Ω → ℝ)
    (q_step : Ω → Fin N → ℝ) (k : ℕ) : Set Ω :=
  s ∩ {ω' | |M_prev ω'| ≤ k ∧ 0 ≤ lam_step ω' ∧ lam_step ω' ≤ k ∧
    1 / ((k : ℝ) + 1) ≤ c_step ω' ∧ 1 / ((k : ℝ) + 1) ≤ 1 - c_step ω' * lam_step ω' ∧
    ∀ i : Fin N, q_step ω' i = 0 ∨ 1 / ((k : ℝ) + 1) ≤ q_step ω' i}

private lemma ebTruncSet_measurable {N : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {s : Set Ω} {M_prev lam_step c_step : Ω → ℝ} {q_step : Ω → Fin N → ℝ}
    (hs : MeasurableSet[m] s) (hM_m : StronglyMeasurable[m] M_prev)
    (hlam_m : StronglyMeasurable[m] lam_step) (hc_m : StronglyMeasurable[m] c_step)
    (hq_m : ∀ i : Fin N, StronglyMeasurable[m] (fun ω ↦ q_step ω i)) (k : ℕ) :
    MeasurableSet[m] (ebTruncSet s M_prev lam_step c_step q_step k) := by
  have hq : MeasurableSet[m]
      {ω' | ∀ i : Fin N, q_step ω' i = 0 ∨ 1 / ((k : ℝ) + 1) ≤ q_step ω' i} := by
    rw [show {ω' | ∀ i : Fin N, q_step ω' i = 0 ∨ 1 / ((k : ℝ) + 1) ≤ q_step ω' i} =
      ⋂ i : Fin N, ({ω' | q_step ω' i = 0} ∪ {ω' | 1 / ((k : ℝ) + 1) ≤ q_step ω' i}) by ext; simp]
    exact MeasurableSet.iInter fun i ↦ ((hq_m i).measurable (MeasurableSet.singleton 0)).union
      (measurableSet_le measurable_const (hq_m i).measurable)
  exact hs.inter (((continuous_abs.measurable.comp hM_m.measurable : Measurable[m] _)
      measurableSet_Iic).inter ((measurableSet_le measurable_const hlam_m.measurable).inter
    ((measurableSet_le hlam_m.measurable measurable_const).inter ((measurableSet_le
      measurable_const hc_m.measurable).inter ((measurableSet_le measurable_const
        (stronglyMeasurable_const.sub (hc_m.mul hlam_m)).measurable).inter hq)))))

private lemma lintegral_ofReal_indicator_eb {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {M_prev lam_step c_step F : Ω → ℝ} {q_step : Ω → Fin N → ℝ}
    (hM_m : StronglyMeasurable[m] M_prev) (hlam_m : StronglyMeasurable[m] lam_step)
    (hc_m : StronglyMeasurable[m] c_step)
    (hq_m : ∀ i : Fin N, StronglyMeasurable[m] (fun ω ↦ q_step ω i))
    (hc_pos : ∀ᵐ ω ∂P, 0 < c_step ω) (hlam_mem : ∀ᵐ ω ∂P, lam_step ω ∈ Set.Ico 0 (1 / c_step ω))
    (hq_nn : ∀ ω i, 0 ≤ q_step ω i) (hF_m : StronglyMeasurable[mΩ] F)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω, ENNReal.ofReal (s.indicator F ω) ∂P = ⨆ k : ℕ, ∫⁻ ω, ENNReal.ofReal
      ((ebTruncSet s M_prev lam_step c_step q_step k).indicator F ω) ∂P := by
  let A := ebTruncSet s M_prev lam_step c_step q_step
  have hmeas (k : ℕ) : Measurable[mΩ] fun ω ↦ ENNReal.ofReal ((A k).indicator F ω) :=
    (hF_m.indicator
      (hm _ (ebTruncSet_measurable hs hM_m hlam_m hc_m hq_m k))).measurable.ennreal_ofReal
  have hmono : Monotone fun (k : ℕ) ω ↦ ENNReal.ofReal ((A k).indicator F ω) := fun i j hij ω ↦ by
    have hd : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hsub : A i ⊆ A j := fun x h ↦ ⟨h.1, h.2.1.trans (Nat.cast_le.mpr hij), h.2.2.1,
      h.2.2.2.1.trans (Nat.cast_le.mpr hij), hd.trans h.2.2.2.2.1, hd.trans h.2.2.2.2.2.1,
      fun r ↦ (h.2.2.2.2.2.2 r).elim Or.inl (Or.inr ∘ hd.trans)⟩
    by_cases hxi : ω ∈ A i <;> simp [hxi, (fun h ↦ hsub h : ω ∈ A i → ω ∈ A j)]
  have hae_sup : (fun ω ↦ ENNReal.ofReal (s.indicator F ω)) =ᵐ[P]
      fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal ((A k).indicator F ω) := by
    filter_upwards [hc_pos, hlam_mem] with ω hcω hlamω
    by_cases hω : ω ∈ s
    · obtain ⟨k₁, hk₁⟩ := exists_nat_ge (max |M_prev ω| |lam_step ω|)
      obtain ⟨kc, hkc⟩ := exists_nat_one_div_lt hcω
      obtain ⟨kr, hkr⟩ := exists_nat_one_div_lt (sub_pos.mpr
        ((mul_lt_mul_of_pos_left hlamω.2 hcω).trans_eq (mul_one_div_cancel hcω.ne')))
      let qk (i : Fin N) : ℕ := if hq0 : q_step ω i = 0 then 0 else
        Classical.choose (exists_nat_one_div_lt (lt_of_le_of_ne (hq_nn ω i) (Ne.symm hq0)))
      let k₀ := max (max k₁ kc) (max kr (Finset.univ.sup qk))
      have hdiv {n : ℕ} (hn : n ≤ k₀) : (1 : ℝ) / ((k₀ : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hmem₀ : ω ∈ A k₀ := ⟨hω, ((le_max_left _ _).trans hk₁).trans
        (Nat.cast_le.mpr (by omega)), hlamω.1, ((le_abs_self _).trans ((le_max_right _ _).trans
        hk₁)).trans (Nat.cast_le.mpr (by omega)), (hdiv (by omega)).trans hkc.le,
        (hdiv (by omega)).trans hkr.le, fun i ↦ if hq0 : q_step ω i = 0 then Or.inl hq0 else
          Or.inr <| (hdiv ((Finset.le_sup (f := qk) (Finset.mem_univ i)).trans
            (by omega))).trans (by simpa [qk, hq0] using (Classical.choose_spec
              (exists_nat_one_div_lt (lt_of_le_of_ne (hq_nn ω i) (Ne.symm hq0)))).le)⟩
      rw [Set.indicator_of_mem hω]; exact le_antisymm (Set.indicator_of_mem hmem₀ F ▸
        le_iSup (fun k ↦ ENNReal.ofReal ((A k).indicator F ω)) k₀)
        (iSup_le fun k ↦ by by_cases hxk : ω ∈ A k <;> simp [hxk])
    · simp [A, ebTruncSet, hω]
  rw [lintegral_congr_ae hae_sup]; exact lintegral_iSup hmeas hmono

private lemma ebNSM_step_le {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] [NeZero N]
    {pop : AuditPopulation N} {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ} {lam c : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q) (hsupp : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t))
    (hc_pos : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, 0 < c t ω)
    (hc_ge : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, worMeanEst pop I q (t - 1) ω ≤ c t ω)
    (hlam_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, lam t ω ∈ Set.Ico 0 (1 / c t ω))
    (n : ℕ) (hMn_int : Integrable (ebNSM pop I q lam c pop.mStar n) P) :
    Integrable (ebNSM pop I q lam c pop.mStar (n + 1)) P ∧
      ∀ s : Set Ω, MeasurableSet[ℱ n] s →
        ∫ ω in s, ebNSM pop I q lam c pop.mStar (n + 1) ω ∂P ≤
          ∫ ω in s, ebNSM pop I q lam c pop.mStar n ω ∂P := by
  let M := ebNSM pop I q lam c pop.mStar
  have hadp := stronglyAdapted_ebNSM pop pop.mStar hWoR hlam_meas hc_meas
  by_cases hnN : N ≤ n
  · rw [show ebNSM pop I q lam c pop.mStar (n + 1) = M n from
      funext fun ω ↦ ebNSM_succ_of_ge pop I q lam c pop.mStar hnN ω]
    exact ⟨hMn_int, fun _ _ ↦ le_rfl⟩
  · push Not at hnN; let t : ℕ := n + 1
    have ht : t ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos n, hnN⟩
    have ht_sub : t - 1 = n := Nat.succ_sub_one n
    have hlam_n := ht_sub ▸ hlam_meas t ht; have hc_n := ht_sub ▸ hc_meas t ht
    have hq_n (i : Fin N) := ht_sub ▸ (hWoR t ht).2.1 i
    have hμ_n := ht_sub ▸ worRemMean_stronglyMeasurable (pop := pop) hWoR ht pop.mStar
    have hmu_n := worMeanEst_stronglyMeasurable (pop := pop) hWoR hnN.le
    let stepFactor : Fin N → Ω → ℝ := fun i ω ↦ Real.exp
      (lam t ω * (stepObs pop.weight pop.f (q t ω) i - worRemMean pop I t ω pop.mStar) -
        (stepObs pop.weight pop.f (q t ω) i - worMeanEst pop I q n ω) ^ 2 *
          psiE (c t ω) (lam t ω))
    have hsf_m (i : Fin N) : StronglyMeasurable[ℱ n] (stepFactor i) := by
      have hobs : StronglyMeasurable[ℱ n] (fun ω ↦ stepObs pop.weight pop.f (q t ω) i) := by
        simp_rw [stepObs_def]; exact stronglyMeasurable_const.mul
          (stronglyMeasurable_const.div (hq_n i))
      exact Real.continuous_exp.comp_stronglyMeasurable ((hlam_n.mul (hobs.sub hμ_n)).sub
        (((hobs.sub hmu_n).pow 2).mul (stronglyMeasurable_psiE hc_n hlam_n)))
    have hrem_bdd (ω : Ω) : |worRemMean pop I t ω pop.mStar| ≤ 1 + (t : ℝ) := by
      rw [worRemMean_def, abs_le]
      have hnn := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ico 1 t) ↦
        mul_nonneg (pop.isWeightDist.nonneg (I j ω)) (pop.f_mem (I j ω)).1
      have hle : ∑ j ∈ Finset.Ico 1 t, pop.weight (I j ω) * pop.f (I j ω) ≤ (t : ℝ) :=
        (Finset.sum_le_sum fun j _ ↦ (mul_le_mul (pop.isWeightDist.le_one _) (pop.f_mem _).2
          (pop.f_mem _).1 zero_le_one).trans_eq (one_mul 1)).trans (by simp [Nat.card_Ico])
      exact ⟨by linarith [pop.mStar_mem_Icc.1], by linarith [pop.mStar_mem_Icc.2]⟩
    have htrunc_step (s : Set Ω) (hs : MeasurableSet[ℱ n] s) (k : ℕ) :
        let A := ebTruncSet s (M n) (lam t) (c t) (q t) k
        Integrable (A.indicator (M (n + 1))) P ∧
          ∫ ω, A.indicator (M (n + 1)) ω ∂P ≤ ∫ ω, s.indicator (M n) ω ∂P := by
      intro A; have hA_m := ebTruncSet_measurable hs (hadp n) hlam_n hc_n hq_n k
      let g : Fin N → Ω → ℝ := fun i ω ↦ A.indicator (M n) ω * stepFactor i ω
      have hg_m (i : Fin N) : StronglyMeasurable[ℱ (t - 1)] (g i) :=
        ht_sub ▸ ((hadp n).indicator hA_m).mul (hsf_m i)
      have hg_bdd (i : Fin N) (ω : Ω) :
          ‖g i ω‖ ≤ (k : ℝ) * Real.exp ((k : ℝ) * (((k : ℝ) + 1) + (1 + (t : ℝ)))) := by
        by_cases hω : ω ∈ A
        · have hωA := hω; rcases hω with ⟨_, hMb, hlnn, hlb, hclb, hcllb, hqb⟩
          have hobs_le : stepObs pop.weight pop.f (q t ω) i ≤ (k : ℝ) + 1 := by
            rcases hqb i with hq0 | hq_lb
            · simp only [stepObs_def, hq0, div_zero, mul_zero]; positivity
            · rw [stepObs_def, mul_div_assoc', div_le_iff₀ (lt_of_lt_of_le (by positivity) hq_lb)]
              exact ((mul_le_mul (pop.f_mem i).2 (pop.isWeightDist.le_one i)
                (pop.isWeightDist.nonneg i) zero_le_one).trans_eq (one_mul 1)).trans (by
                simpa [mul_comm] using
                  (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hq_lb)
          have hprod_le : lam t ω * (stepObs pop.weight pop.f (q t ω) i -
              worRemMean pop I t ω pop.mStar) ≤ (k : ℝ) * (((k : ℝ) + 1) + (1 + (t : ℝ))) :=
            (le_abs_self _).trans <| by
              rw [abs_mul, abs_of_nonneg hlnn]; exact mul_le_mul hlb ((abs_sub _ _).trans
                (add_le_add ((abs_of_nonneg (stepObs_nonneg (pop.isWeightDist.nonneg i)
                  (pop.f_mem i).1 (((hWoR t ht).2.2.1 ω).nonneg i))).symm ▸ hobs_le)
                  (hrem_bdd ω))) (abs_nonneg _) (Nat.cast_nonneg k)
          have hpen_nn : 0 ≤ (stepObs pop.weight pop.f (q t ω) i - worMeanEst pop I q n ω) ^ 2 *
              psiE (c t ω) (lam t ω) := mul_nonneg (sq_nonneg _) (psiE_nonneg
            (lt_of_lt_of_le (by positivity) hclb) ⟨hlnn, (lt_div_iff₀ (lt_of_lt_of_le
              (by positivity) hclb)).mpr (by linarith [hcllb,
                show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩)
          dsimp only [g]; rw [Set.indicator_of_mem hωA, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (ebNSM_nonneg pop I q lam c pop.mStar n ω),
            abs_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul ((le_abs_self (M n ω)).trans hMb)
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Nat.cast_nonneg k)
        · simp only [g, Set.indicator_of_notMem hω, zero_mul, norm_zero]; positivity
      have hAM_eq : A.indicator (M (n + 1)) = fun ω ↦ g (I t ω) ω := funext fun ω ↦ by
        by_cases hω : ω ∈ A
        · dsimp only [M, g, stepFactor]; rw [Set.indicator_of_mem hω,
            ebNSM_succ_of_le pop I q lam c pop.mStar hnN ω, Set.indicator_of_mem hω, worObs_def]
        · simp [g, hω]
      refine ⟨Integrable.of_bound (((hadp (n + 1)).mono (ℱ.le (n + 1))).indicator
        (ℱ.le n A hA_m)).aestronglyMeasurable _ (Eventually.of_forall fun ω ↦ by
          rw [congrFun hAM_eq ω]; exact hg_bdd (I t ω) ω), ?_⟩
      have hce := ht_sub ▸ condExp_apply_index_eq hWoR ht hg_m fun i ↦ Integrable.of_bound
        ((hg_m i).mono (ℱ.le (t - 1))).aestronglyMeasurable _ (Eventually.of_forall (hg_bdd i))
      rw [show ∫ ω, A.indicator (M (n + 1)) ω ∂P = ∫ ω, (∑ i : Fin N, q t ω i * g i ω) ∂P by
        rw [← integral_condExp (ℱ.le n), hAM_eq]; exact integral_congr_ae hce]
      refine integral_mono_ae (integrable_condExp.congr hce) (hMn_int.indicator (ℱ.le n s hs)) ?_
      filter_upwards [hsupp t ht, hc_pos t ht, hc_ge t ht, hlam_mem t ht, hWoR.ae_pairwise_ne]
        with ω hsuppω hcposω hcgeω hlamω hpw
      let S := remainingIndices I t ω; have hq_dist := (hWoR t ht).2.2.1 ω
      have hrem_eq : worRemMean pop I t ω pop.mStar =
          ∑ j ∈ S, q t ω j * stepObs pop.weight pop.f (q t ω) j := by
        have hmI {j} (hj : j ∈ Finset.Ico 1 t) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le.trans hnN⟩
        rw [worRemMean_mStar_eq_stepTrueMean pop I (fun _ h₁ _ h₂ ↦ hpw _ (hmI h₁) _ (hmI h₂)),
          ← stepExpectedObs_eq_stepTrueMean hsuppω, stepExpectedObs_def]
      have hsum_sf : ∑ i : Fin N, q t ω i * stepFactor i ω ≤ 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ S)
          (fun i _ hiS ↦ by rw [hq_dist.eq_zero_of_notMem hiS, zero_mul])]
        simpa only [stepFactor, hrem_eq] using finite_eb_mgf_le_one S (q t ω)
          (stepObs pop.weight pop.f (q t ω)) hcposω (ht_sub ▸ hcgeω) hlamω.1 hlamω.2
          (fun i _ ↦ hq_dist.nonneg i) hq_dist.sum_eq_one (fun i _ ↦ stepObs_nonneg
            (pop.isWeightDist.nonneg i) (pop.f_mem i).1 (hq_dist.nonneg i))
      have hAMn_le : A.indicator (M n) ω ≤ s.indicator (M n) ω := by
        by_cases hω : ω ∈ A
        · simp [hω, Set.indicator_of_mem hω.1]
        · simp only [hω, not_false_eq_true, Set.indicator_of_notMem]
          exact Set.indicator_nonneg (fun ω' _ ↦ ebNSM_nonneg pop I q lam c pop.mStar n ω') ω
      rw [show ∑ i : Fin N, q t ω i * g i ω =
          A.indicator (M n) ω * ∑ i : Fin N, q t ω i * stepFactor i ω by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [g]; ring]
      exact (mul_le_mul_of_nonneg_left hsum_sf
        (Set.indicator_nonneg (fun ω' _ ↦ ebNSM_nonneg pop I q lam c pop.mStar n ω') ω)).trans
        ((mul_one (A.indicator (M n) ω)).symm ▸ hAMn_le)
    have hM'_m : StronglyMeasurable[mΩ] (M (n + 1)) := (hadp (n + 1)).mono (ℱ.le (n + 1))
    have hnn (k : ℕ) (s : Set Ω) : ∀ᵐ ω ∂P, 0 ≤ s.indicator (M k) ω := Eventually.of_forall
      fun ω ↦ Set.indicator_nonneg (fun ω' _ ↦ ebNSM_nonneg pop I q lam c pop.mStar k ω') ω
    have hbound (s : Set Ω) (hs : MeasurableSet[ℱ n] s) :
        ∫⁻ ω, ENNReal.ofReal (s.indicator (M (n + 1)) ω) ∂P ≤
          ENNReal.ofReal (∫ ω, s.indicator (M n) ω ∂P) := by
      rw [lintegral_ofReal_indicator_eb (P := P) (ℱ.le n) (hadp n) hlam_n hc_n hq_n (hc_pos t ht)
        (hlam_mem t ht) (fun ω i ↦ ((hWoR t ht).2.2.1 ω).nonneg i) hM'_m hs]
      exact iSup_le fun k ↦ by
        obtain ⟨hAM'_int, hle_k⟩ := htrunc_step s hs k
        rw [← ofReal_integral_eq_lintegral_ofReal hAM'_int (hnn (n + 1) _)]
        exact ENNReal.ofReal_le_ofReal hle_k
    have hM'_int : Integrable (M (n + 1)) P :=
      ⟨hM'_m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall (ebNSM_nonneg pop I q lam c pop.mStar (n + 1)))).mpr <| by
        simpa only [Set.indicator_univ] using
          (hbound Set.univ MeasurableSet.univ).trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hM'_int, fun s hs ↦ ?_⟩; have hof := hbound s hs
    rw [← ofReal_integral_eq_lintegral_ofReal (hM'_int.indicator (ℱ.le n s hs)) (hnn (n + 1) s),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (hnn n s)),
      integral_indicator (ℱ.le n s hs), integral_indicator (ℱ.le n s hs)] at hof
    exact hof

end EbNSMProof

/-- Empirical-Bernstein test supermartingale (`prop:EBNSM`, lower process `M_t^{EB}`). -/
theorem prop_ebNSM_left {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero N] {pop : AuditPopulation N}
    {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ} {lam c : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q) (hsupp : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t))
    (hc_pos : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, 0 < c t ω)
    (hc_ge : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, worMeanEst pop I q (t - 1) ω ≤ c t ω)
    (hlam_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, lam t ω ∈ Set.Ico 0 (1 / c t ω)) :
    IsTestSupermartingale (ebNSM pop I q lam c pop.mStar) ℱ P := by
  have hint : ∀ n, Integrable (ebNSM pop I q lam c pop.mStar n) P := fun n ↦ by
    induction n with
    | zero => exact integrable_const 1
    | succ k ih => exact (ebNSM_step_le hWoR hsupp hlam_meas hc_meas hc_pos hc_ge hlam_mem k ih).1
  refine ⟨supermartingale_of_setIntegral_succ_le
    (stronglyAdapted_ebNSM pop pop.mStar hWoR hlam_meas hc_meas) hint fun n s hs ↦
      (ebNSM_step_le hWoR hsupp hlam_meas hc_meas hc_pos hc_ge hlam_mem n (hint n)).2 s hs,
    fun n ↦ Eventually.of_forall (ebNSM_nonneg pop I q lam c pop.mStar n), by simp⟩

/-- Mirrored empirical-Bernstein test supermartingale (`prop:EBNSM`, upper `{M'}_t^{EB}`). -/
theorem prop_ebNSM_mirrored {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero N] {pop : AuditPopulation N}
    {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ} {lam c : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q) (hsupp_mir : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i * (1 - pop.f i) ≠ 0 → q t ω i ≠ 0)
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t))
    (hc_pos : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, 0 < c t ω)
    (hc_ge_mir : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, worMeanEst pop.mirror I q (t - 1) ω ≤ c t ω)
    (hlam_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, lam t ω ∈ Set.Ico 0 (1 / c t ω)) :
    IsTestSupermartingale (mirroredEbNSM pop I q lam c pop.mStar) ℱ P := by
  rw [show mirroredEbNSM pop I q lam c pop.mStar = ebNSM pop.mirror I q lam c pop.mirror.mStar
    from funext fun t ↦ funext fun ω ↦ mirroredEbNSM_mStar_eq pop I q lam c t ω]
  exact prop_ebNSM_left (pop := pop.mirror) hWoR hsupp_mir hlam_meas hc_meas hc_pos hc_ge_mir
    hlam_mem

/-- Proposition `prop:EBNSM`: both `ebNSM pop I q lam c pop.mStar` and
`mirroredEbNSM pop I q lam c pop.mStar` are test supermartingales. -/
theorem prop_EBNSM {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero N] {pop : AuditPopulation N}
    {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ} {lam c : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q) (hsupp : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hsupp_mir : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, pop.weight i * (1 - pop.f i) ≠ 0 → q t ω i ≠ 0)
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t))
    (hc_pos : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, 0 < c t ω)
    (hc_ge : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, worMeanEst pop I q (t - 1) ω ≤ c t ω)
    (hc_ge_mir : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, worMeanEst pop.mirror I q (t - 1) ω ≤ c t ω)
    (hlam_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, lam t ω ∈ Set.Ico 0 (1 / c t ω)) :
    IsTestSupermartingale (ebNSM pop I q lam c pop.mStar) ℱ P ∧
      IsTestSupermartingale (mirroredEbNSM pop I q lam c pop.mStar) ℱ P :=
  ⟨prop_ebNSM_left hWoR hsupp hlam_meas hc_meas hc_pos hc_ge hlam_mem,
    prop_ebNSM_mirrored hWoR hsupp_mir hlam_meas hc_meas hc_pos hc_ge_mir hlam_mem⟩

/-! ### 4. Closed-form empirical-Bernstein confidence sequence (`C_t^{EB}`) -/

section EmpiricalBernsteinCS

section BasicCS

variable {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
  (q : ℕ → Ω → Fin N → ℝ) (lam' c' lam c : ℕ → Ω → ℝ) (α : ℝ)

/-- Closed-form empirical-Bernstein confidence sequence `C_t^{EB}` intersected with `[0, 1]`
(defaulting to one-sided or `[0, 1]` bounds when either cumulative stake sum is nonpositive). -/
def empiricalBernsteinCS (t : ℕ) (ω : Ω) : Set ℝ :=
  let denLo := ∑ i ∈ Finset.Icc 1 t, lam' i ω
  let denHi := ∑ i ∈ Finset.Icc 1 t, lam i ω
  let lo := worWeightedMeanEst pop I q lam' t ω - (Real.log (2 / α) + ∑ i ∈ Finset.Icc 1 t,
    (worObs pop I q i ω - worMeanEst pop I q (i - 1) ω) ^ 2 * psiE (c' i ω) (lam' i ω)) / denLo
  let hi := 1 - worWeightedMeanEst pop.mirror I q lam t ω + (Real.log (2 / α) +
    ∑ i ∈ Finset.Icc 1 t, (worObs pop.mirror I q i ω - worMeanEst pop.mirror I q (i - 1) ω) ^ 2 *
      psiE (c i ω) (lam i ω)) / denHi
  (if 0 < denLo then Set.Ioi lo else Set.univ) ∩
    (if 0 < denHi then Set.Iio hi else Set.univ) ∩ Set.Icc 0 1

/-- Definitional equality for `empiricalBernsteinCS`. -/
@[grind =] lemma empiricalBernsteinCS_def (t : ℕ) (ω : Ω) :
    empiricalBernsteinCS pop I q lam' c' lam c α t ω =
      let denLo := ∑ i ∈ Finset.Icc 1 t, lam' i ω
      let denHi := ∑ i ∈ Finset.Icc 1 t, lam i ω
      let lo := worWeightedMeanEst pop I q lam' t ω - (Real.log (2 / α) + ∑ i ∈ Finset.Icc 1 t,
        (worObs pop I q i ω - worMeanEst pop I q (i - 1) ω) ^ 2 * psiE (c' i ω) (lam' i ω)) /
        denLo
      let hi := 1 - worWeightedMeanEst pop.mirror I q lam t ω + (Real.log (2 / α) +
        ∑ i ∈ Finset.Icc 1 t, (worObs pop.mirror I q i ω -
          worMeanEst pop.mirror I q (i - 1) ω) ^ 2 * psiE (c i ω) (lam i ω)) / denHi
      (if 0 < denLo then Set.Ioi lo else Set.univ) ∩
        (if 0 < denHi then Set.Iio hi else Set.univ) ∩ Set.Icc 0 1 := rfl

/-- At time `0`, `empiricalBernsteinCS` defaults to `Set.Icc 0 1`. -/
@[simp, grind =] lemma empiricalBernsteinCS_zero (ω : Ω) :
    empiricalBernsteinCS pop I q lam' c' lam c α 0 ω = Set.Icc 0 1 := by
  simp [empiricalBernsteinCS_def]

/-- `empiricalBernsteinCS` is always contained in `Set.Icc 0 1`. -/
theorem empiricalBernsteinCS_subset_Icc (t : ℕ) (ω : Ω) :
    empiricalBernsteinCS pop I q lam' c' lam c α t ω ⊆ Set.Icc 0 1 := by
  rw [empiricalBernsteinCS_def]; exact Set.inter_subset_right

/-- The width of `empiricalBernsteinCS` is always at most `1`. -/
theorem setWidth_empiricalBernsteinCS_le_one (t : ℕ) (ω : Ω) :
    setWidth (empiricalBernsteinCS pop I q lam' c' lam c α t ω) ≤ 1 :=
  (setWidth_mono_of_subset_Icc zero_le_one
    (empiricalBernsteinCS_subset_Icc pop I q lam' c' lam c α t ω) Subset.rfl).2.trans
      (by norm_num)

/-- When both cumulative weight sums are strictly positive, `empiricalBernsteinCS` equals
`Set.Ioo lo hi ∩ Set.Icc 0 1`. -/
theorem empiricalBernsteinCS_eq_Ioo_inter_Icc (t : ℕ) {ω : Ω}
    (hdenLo : 0 < ∑ i ∈ Finset.Icc 1 t, lam' i ω) (hdenHi : 0 < ∑ i ∈ Finset.Icc 1 t, lam i ω) :
    empiricalBernsteinCS pop I q lam' c' lam c α t ω = Set.Ioo
      (worWeightedMeanEst pop I q lam' t ω - (Real.log (2 / α) + ∑ i ∈ Finset.Icc 1 t,
        (worObs pop I q i ω - worMeanEst pop I q (i - 1) ω) ^ 2 * psiE (c' i ω) (lam' i ω)) /
        (∑ i ∈ Finset.Icc 1 t, lam' i ω))
      (1 - worWeightedMeanEst pop.mirror I q lam t ω + (Real.log (2 / α) + ∑ i ∈ Finset.Icc 1 t,
        (worObs pop.mirror I q i ω - worMeanEst pop.mirror I q (i - 1) ω) ^ 2 *
          psiE (c i ω) (lam i ω)) / (∑ i ∈ Finset.Icc 1 t, lam i ω)) ∩ Set.Icc 0 1 := by
  simp only [empiricalBernsteinCS_def, hdenLo, ↓reduceIte, hdenHi, Set.Ioi_inter_Iio]

end BasicCS

private lemma lo_lt_iff_ebNSM_lt {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (lam' c' : ℕ → Ω → ℝ) {α : ℝ} (hα : 0 < α) {t : ℕ} (ht : t ≤ N)
    {ω : Ω} (hdenLo : 0 < ∑ i ∈ Finset.Icc 1 t, lam' i ω) (m : ℝ) :
    worWeightedMeanEst pop I q lam' t ω - (Real.log (2 / α) + ∑ i ∈ Finset.Icc 1 t,
      (worObs pop I q i ω - worMeanEst pop I q (i - 1) ω) ^ 2 * psiE (c' i ω) (lam' i ω)) /
      (∑ i ∈ Finset.Icc 1 t, lam' i ω) < m ↔ ebNSM pop I q lam' c' m t ω < 2 / α := by
  rw [ebNSM_eq_stepEst pop I q lam' c' m ht ω,
    ← Real.lt_log_iff_exp_lt (by positivity : 0 < 2 / α), worWeightedMeanEst_def,
    ← sub_div, div_lt_iff₀ hdenLo]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  constructor <;> intro h <;> linarith

private lemma lt_hi_iff_mirroredEbNSM_lt {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (lam c : ℕ → Ω → ℝ) {α : ℝ} (hα : 0 < α)
    {t : ℕ} (ht : t ≤ N) {ω : Ω} (hdenHi : 0 < ∑ i ∈ Finset.Icc 1 t, lam i ω) (m : ℝ) :
    m < 1 - worWeightedMeanEst pop.mirror I q lam t ω + (Real.log (2 / α) +
      ∑ i ∈ Finset.Icc 1 t, (worObs pop.mirror I q i ω -
        worMeanEst pop.mirror I q (i - 1) ω) ^ 2 * psiE (c i ω) (lam i ω)) /
      (∑ i ∈ Finset.Icc 1 t, lam i ω) ↔ mirroredEbNSM pop I q lam c m t ω < 2 / α := by
  rw [mirroredEbNSM_def, ← lo_lt_iff_ebNSM_lt pop.mirror I q lam c hα ht hdenHi (1 - m)]
  constructor <;> intro h <;> linarith

/-- Equivalence between `m ∈ empiricalBernsteinCS` and both empirical-Bernstein NSMs staying
strictly below `2 / α` alongside `m ∈ [0, 1]` when `t ≤ N`, `0 < α`, and both stake sums are
strictly positive. -/
theorem mem_empiricalBernsteinCS_iff {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (lam' c' lam c : ℕ → Ω → ℝ) {α : ℝ}
    (hα : 0 < α) {t : ℕ} (ht : t ≤ N) {ω : Ω}
    (hdenLo : 0 < ∑ i ∈ Finset.Icc 1 t, lam' i ω) (hdenHi : 0 < ∑ i ∈ Finset.Icc 1 t, lam i ω)
    (m : ℝ) : m ∈ empiricalBernsteinCS pop I q lam' c' lam c α t ω ↔
      ebNSM pop I q lam' c' m t ω < 2 / α ∧ mirroredEbNSM pop I q lam c m t ω < 2 / α ∧
        m ∈ Set.Icc 0 1 := by
  rw [empiricalBernsteinCS_eq_Ioo_inter_Icc pop I q lam' c' lam c α t hdenLo hdenHi,
    Set.mem_inter_iff, Set.mem_Ioo, lo_lt_iff_ebNSM_lt pop I q lam' c' hα ht hdenLo m,
    lt_hi_iff_mirroredEbNSM_lt pop I q lam c hα ht hdenHi m]; tauto

/-- For every `t ≤ N`, `{ω | m ∈ empiricalBernsteinCS pop I q lam' c' lam c α t ω}` is
`ℱ t`-measurable. -/
theorem empiricalBernsteinCS_measurableSet_mem {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (pop : AuditPopulation N) {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {lam' c' lam c : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hlam'_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam' t))
    (hc'_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c' t))
    (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
    (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t))
    (α m : ℝ) {t : ℕ} (ht : t ≤ N) :
    MeasurableSet[ℱ t] {ω | m ∈ empiricalBernsteinCS pop I q lam' c' lam c α t ω} := by
  have hsum_sm {f : ℕ → Ω → ℝ} (hf : ∀ s ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (s - 1)] (f s)) :
      StronglyMeasurable[ℱ t] (fun ω ↦ ∑ i ∈ Finset.Icc 1 t, f i ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ (hf i (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans ht⟩)).mono
        (ℱ.mono ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2))
  let side (p : AuditPopulation N) (u v : ℕ → Ω → ℝ) (ω : Ω) :=
    (Real.log (2 / α) + ∑ i ∈ Finset.Icc 1 t, (worObs p I q i ω -
      worMeanEst p I q (i - 1) ω) ^ 2 * psiE (v i ω) (u i ω)) / (∑ i ∈ Finset.Icc 1 t, u i ω)
  have hside_sm (p : AuditPopulation N) {u v : ℕ → Ω → ℝ}
      (hu : ∀ s ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (s - 1)] (u s))
      (hv : ∀ s ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (s - 1)] (v s)) :
      StronglyMeasurable[ℱ t] (side p u v) :=
    (stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ by
      have hiN := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans ht⟩
      have hit := (Finset.mem_Icc.mp hi).2; have hp := (Nat.sub_le i 1).trans hit
      exact (((worObs_stronglyMeasurable (pop := p) hWoR hiN).mono (ℱ.mono hit)).sub
        ((worMeanEst_stronglyMeasurable (pop := p) hWoR ((Nat.sub_le i 1).trans
          (Finset.mem_Icc.mp hiN).2)).mono (ℱ.mono hp)) |>.pow 2).mul
        (stronglyMeasurable_psiE ((hv i hiN).mono (ℱ.mono hp))
          ((hu i hiN).mono (ℱ.mono hp))))).div (hsum_sm hu)
  let lo := fun ω ↦ worWeightedMeanEst pop I q lam' t ω - side pop lam' c' ω
  let hi := fun ω ↦ 1 - worWeightedMeanEst pop.mirror I q lam t ω + side pop.mirror lam c ω
  have hlo_m := (worWeightedMeanEst_stronglyMeasurable (pop := pop) hWoR hlam'_meas ht).sub
    (hside_sm pop hlam'_meas hc'_meas)
  have hhi_m := ((stronglyMeasurable_const : StronglyMeasurable[ℱ t] fun _ ↦ (1 : ℝ)).sub
    (worWeightedMeanEst_stronglyMeasurable (pop := pop.mirror) hWoR hlam_meas ht)).add
      (hside_sm pop.mirror hlam_meas hc_meas)
  rw [show {ω | m ∈ empiricalBernsteinCS pop I q lam' c' lam c α t ω} =
      ({ω | 0 < ∑ i ∈ Finset.Icc 1 t, lam' i ω}ᶜ ∪ {ω | lo ω < m}) ∩
        ({ω | 0 < ∑ i ∈ Finset.Icc 1 t, lam i ω}ᶜ ∪ {ω | m < hi ω}) ∩
        {ω | m ∈ Set.Icc 0 1} from Set.ext fun ω ↦ by
    simp only [empiricalBernsteinCS_def, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
    by_cases h1 : 0 < ∑ i ∈ Finset.Icc 1 t, lam' i ω <;>
      by_cases h2 : 0 < ∑ i ∈ Finset.Icc 1 t, lam i ω <;> simp [lo, hi, side, h1, h2]]
  exact (((measurableSet_lt measurable_const (hsum_sm hlam'_meas).measurable).compl.union
      (measurableSet_lt hlo_m.measurable measurable_const)).inter
    ((measurableSet_lt measurable_const (hsum_sm hlam_meas).measurable).compl.union
      (measurableSet_lt measurable_const hhi_m.measurable))).inter (MeasurableSet.const _)

section AuditCS

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] [NeZero N] {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
  {q : ℕ → Ω → Fin N → ℝ} {lam' c' lam c : ℕ → Ω → ℝ} (hWoR : IsSequentialWoRSampling ℱ P I q)
  (hsupp : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω,
    pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
  (hsupp_mir : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω,
    pop.weight i * (1 - pop.f i) ≠ 0 → q t ω i ≠ 0)
  (hlam'_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam' t))
  (hc'_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c' t))
  (hc'_pos : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, 0 < c' t ω)
  (hc'_ge : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, worMeanEst pop I q (t - 1) ω ≤ c' t ω)
  (hlam'_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, lam' t ω ∈ Set.Ico 0 (1 / c' t ω))
  (hlam_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (lam t))
  (hc_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (c t))
  (hc_pos : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, 0 < c t ω)
  (hc_ge : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, worMeanEst pop.mirror I q (t - 1) ω ≤ c t ω)
  (hlam_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, lam t ω ∈ Set.Ico 0 (1 / c t ω))

include hWoR hsupp hsupp_mir hlam'_meas hc'_meas hc'_pos hc'_ge hlam'_mem hlam_meas hc_meas
  hc_pos hc_ge hlam_mem

/-- Closed-form empirical-Bernstein confidence sequence (`IsAuditConfidenceSeq` for `pop.mStar`).
-/
theorem empiricalBernsteinCS_isAuditConfidenceSeq {α : ℝ} (hα : 0 < α) :
    IsAuditConfidenceSeq ℱ P N (empiricalBernsteinCS pop I q lam' c' lam c α) pop.mStar α := by
  refine ⟨fun t ht ↦ empiricalBernsteinCS_measurableSet_mem pop hWoR hlam'_meas hc'_meas
    hlam_meas hc_meas α pop.mStar (Finset.mem_Icc.mp ht).2, ?_⟩
  have hM_lo := prop_ebNSM_left hWoR hsupp hlam'_meas hc'_meas hc'_pos hc'_ge hlam'_mem
  have hM_hi := prop_ebNSM_mirrored hWoR hsupp_mir hlam_meas hc_meas hc_pos hc_ge hlam_mem
  have hsub : {ω | ∃ t ∈ Finset.Icc 1 N,
        pop.mStar ∉ empiricalBernsteinCS pop I q lam' c' lam c α t ω} ⊆
      {ω | ∃ t ∈ Finset.Icc 1 N, 1 / (α / 2) ≤ ebNSM pop I q lam' c' pop.mStar t ω} ∪
        {ω | ∃ t ∈ Finset.Icc 1 N, 1 / (α / 2) ≤ mirroredEbNSM pop I q lam c pop.mStar t ω} := by
    rintro ω ⟨t, ht, hnot⟩
    have htN := (Finset.mem_Icc.mp ht).2; have hm_mem := pop.mStar_mem_Icc
    rw [show (1 : ℝ) / (α / 2) = 2 / α by ring]
    by_cases h1 : 0 < ∑ i ∈ Finset.Icc 1 t, lam' i ω <;>
      by_cases h2 : 0 < ∑ i ∈ Finset.Icc 1 t, lam i ω
    · rw [mem_empiricalBernsteinCS_iff pop I q lam' c' lam c hα htN h1 h2] at hnot
      exact (lt_or_ge (ebNSM pop I q lam' c' pop.mStar t ω) (2 / α)).elim
        (fun hlt ↦ Or.inr ⟨t, ht, not_lt.mp fun h2 ↦ hnot ⟨hlt, h2, hm_mem⟩⟩)
        (fun hge ↦ Or.inl ⟨t, ht, hge⟩)
    · simp only [empiricalBernsteinCS_def, h1, h2, ↓reduceIte, Set.mem_inter_iff, Set.mem_univ,
        and_true, hm_mem, Set.mem_Ioi] at hnot
      exact Or.inl ⟨t, ht, not_lt.mp ((lo_lt_iff_ebNSM_lt pop I q lam' c' hα htN h1 _).not.mp
        hnot)⟩
    · simp only [empiricalBernsteinCS_def, h1, h2, ↓reduceIte, Set.mem_inter_iff, Set.mem_univ,
        true_and, and_true, hm_mem, Set.mem_Iio] at hnot
      exact Or.inr ⟨t, ht, not_lt.mp ((lt_hi_iff_mirroredEbNSM_lt pop I q lam c hα htN
        h2 _).not.mp hnot)⟩
    · simp [empiricalBernsteinCS_def, h1, h2, hm_mem] at hnot
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans ((add_le_add
    (ville_inequality_Icc hM_lo.supermartingale hM_lo.ae_nonneg hM_lo.integral_zero_le_one N
      (half_pos hα)) (ville_inequality_Icc hM_hi.supermartingale hM_hi.ae_nonneg
      hM_hi.integral_zero_le_one N (half_pos hα))).trans_eq (add_halves α))

/-- Stopping `empiricalBernsteinCS` at `auditStoppingTime` yields an `(ε, α)`-RLFA whenever the
interval width reaches at most `ε` within horizon `N`. -/
theorem empiricalBernsteinCS_isRLFA {α ε : ℝ} (hα : 0 < α) (hterm : ∀ ω, ∃ t ∈ Finset.Icc 1 N,
      setWidth (empiricalBernsteinCS pop I q lam' c' lam c α t ω) ≤ ε) :
    IsRLFA P (fun ω ↦ empiricalBernsteinCS pop I q lam' c' lam c α
      (auditStoppingTime N (empiricalBernsteinCS pop I q lam' c' lam c α) ε ω) ω)
      pop.mStar ε α :=
  isRLFA_stopped_of_isAuditConfidenceSeq
    (empiricalBernsteinCS_isAuditConfidenceSeq hWoR hsupp hsupp_mir hlam'_meas hc'_meas hc'_pos
      hc'_ge hlam'_mem hlam_meas hc_meas hc_pos hc_ge hlam_mem hα) hterm

end AuditCS

end EmpiricalBernsteinCS

/-! ### 5. Non-vacuity witness on `WoRSpace 3` and `benchmarkPropMMeasure` -/

section NonVacuityWitness

private lemma benchmarkAuditPop3_weight (i : Fin 3) :
    benchmarkAuditPop3.weight i = ![1 / 10, 3 / 10, 3 / 5] i := by
  rw [AuditPopulation.weight_def, txWeight_def, totalMonetaryValue_def,
    show benchmarkAuditPop3.M = ![100, 300, 600] from rfl, Fin.sum_univ_three]
  fin_cases i <;> norm_num

private lemma psiE_half_div (r : ℝ) (hr : r ≠ 0) :
    psiE r (1 / (2 * r)) = (Real.log 2 - 1 / 2) / r ^ 2 := by
  rw [psiE_def, show r * (1 / (2 * r)) = 1 / 2 by field_simp [hr],
    show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]

private lemma fin3_univ_eq {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | decide

private lemma worSpace3_propM_q_eq (t : ℕ) (ω : WoRSpace 3) :
    worSpaceStrategy 3 (propMAdaptiveRule benchmarkAuditPop3) t ω =
      propMDist (remainingIndices (worSpaceIndex 3) t ω) benchmarkAuditPop3.weight := by
  rw [show worSpaceStrategy 3 (propMAdaptiveRule benchmarkAuditPop3) t ω =
      propMDist (Finset.univ \ Finset.univ.image (worSpacePrefix 3 (t - 1) ω))
        benchmarkAuditPop3.weight from rfl, remainingIndices_def]
  congr 2; ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ico, worSpacePrefix_def]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1 + 1, ⟨Nat.succ_pos _, by omega⟩, hj⟩,
    fun ⟨j, ⟨hj1, hjt⟩, hj⟩ ↦ ⟨⟨j - 1, by omega⟩, by simpa [show j - 1 + 1 = j by omega]⟩⟩

private lemma worSpace3_propM_vals (pop : AuditPopulation 3) (ω : WoRSpace 3)
    (hM : pop.M = benchmarkAuditPop3.M) :
    let q := worSpaceStrategy 3 (propMAdaptiveRule benchmarkAuditPop3)
    let x₀ := worSpaceIndex 3 1 ω; let x₁ := worSpaceIndex 3 2 ω
    let x₂ := worSpaceIndex 3 3 ω
    worObs pop (worSpaceIndex 3) q 1 ω = pop.f x₀ ∧
      worObs pop (worSpaceIndex 3) q 2 ω = pop.f x₁ * (1 - pop.weight x₀) ∧
      worObs pop (worSpaceIndex 3) q 3 ω = pop.f x₂ * pop.weight x₂ ∧
      worStepEst pop (worSpaceIndex 3) q 1 ω = pop.f x₀ ∧
      worStepEst pop (worSpaceIndex 3) q 2 ω =
        pop.f x₁ * (1 - pop.weight x₀) + pop.weight x₀ * pop.f x₀ ∧
      worStepEst pop (worSpaceIndex 3) q 3 ω = pop.mStar := by
  intro q x₀ x₁ x₂
  have h01 : x₀ ≠ x₁ := worSpaceIndex_pairwise_ne ω (by simp) (by simp) (by decide)
  have h02 : x₀ ≠ x₂ := worSpaceIndex_pairwise_ne ω (by simp) (by simp) (by decide)
  have h12 : x₁ ≠ x₂ := worSpaceIndex_pairwise_ne ω (by simp) (by simp) (by decide)
  have huniv := fin3_univ_eq h01 h02 h12
  have hw_eq : pop.weight = benchmarkAuditPop3.weight := by
    rw [AuditPopulation.weight_def, AuditPopulation.weight_def, hM]
  have hmem (i : Fin 3) : i = x₀ ∨ i = x₁ ∨ i = x₂ := by simpa [huniv] using Finset.mem_univ i
  have hrem1 := remainingIndices_one (worSpaceIndex 3) ω
  have hrem2 : remainingIndices (worSpaceIndex 3) 2 ω = {x₁, x₂} := by
    ext i; simp only [mem_remainingIndices_iff, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun h ↦ (hmem i).elim (fun h0 ↦ absurd h0.symm (h 1 (by omega))) id, fun hi j hj ↦ by
      obtain rfl : j = 1 := (by omega)
      rcases hi with rfl | rfl <;> [exact h01; exact h02]⟩
  have hrem3 : remainingIndices (worSpaceIndex 3) 3 ω = {x₂} := by
    ext i; simp only [mem_remainingIndices_iff, Finset.mem_Ico, Finset.mem_singleton]
    exact ⟨fun h ↦ (hmem i).elim (fun h0 ↦ absurd h0.symm (h 1 (by omega))) fun h' ↦
      h'.elim (fun h1 ↦ absurd h1.symm (h 2 (by omega))) id, fun hi j hj ↦ by
      rw [hi]; rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> [exact h02; exact h12]⟩
  have hsum_rem2 : ∑ j ∈ remainingIndices (worSpaceIndex 3) 2 ω, benchmarkAuditPop3.weight j =
      1 - pop.weight x₀ := by
    rw [hrem2, Finset.sum_pair h12, ← hw_eq]; have hsum1 := pop.isWeightDist.sum_eq_one
    rw [huniv, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12] at hsum1; linarith
  have hw_ne (i : Fin 3) : benchmarkAuditPop3.weight i ≠ 0 :=
    (txWeight_pos benchmarkAuditPop3.m_pos i).ne'
  have hZ1 : worObs pop (worSpaceIndex 3) q 1 ω = pop.f x₀ := by
    dsimp only [q]; rw [worObs_def, stepObs_def, worSpace3_propM_q_eq,
      propMDist_of_mem benchmarkAuditPop3.weight (hrem1 ▸ Finset.mem_univ _), hrem1,
      benchmarkAuditPop3.isWeightDist.sum_eq_one, div_one, hw_eq, div_self (hw_ne _), mul_one]
  have hZ2 : worObs pop (worSpaceIndex 3) q 2 ω = pop.f x₁ * (1 - pop.weight x₀) := by
    dsimp only [q]; rw [worObs_def, stepObs_def, worSpace3_propM_q_eq,
      propMDist_of_mem benchmarkAuditPop3.weight (hrem2 ▸ Finset.mem_insert_self _ _), hsum_rem2,
      hw_eq, div_div_eq_mul_div, mul_div_cancel_left₀ _ (hw_ne _)]
  have hZ3 : worObs pop (worSpaceIndex 3) q 3 ω = pop.f x₂ * pop.weight x₂ := by
    dsimp only [q]; rw [worObs_def, stepObs_def, worSpace3_propM_q_eq,
      propMDist_of_mem benchmarkAuditPop3.weight (hrem3 ▸ Finset.mem_singleton_self _), hrem3,
      Finset.sum_singleton, hw_eq, div_self (hw_ne _), div_one]
  refine ⟨hZ1, hZ2, hZ3, by simp [worStepEst_def, hZ1],
    by rw [worStepEst_def, hZ2, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton], ?_⟩
  rw [worStepEst_def, hZ3, show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide),
    AuditPopulation.mStar_def, trueMisstatedFrac_def, huniv,
    Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]; ring

private lemma eb3_side_eval (p : AuditPopulation 3) (hp : p.M = benchmarkAuditPop3.M)
    (ω : WoRSpace 3) :
    let I := worSpaceIndex 3; let q := worSpaceStrategy 3 (propMAdaptiveRule benchmarkAuditPop3)
    let c : ℕ → WoRSpace 3 → ℝ := fun t ω ↦ max (1 / 3 : ℝ) (worMeanEst p I q (t - 1) ω)
    let lam : ℕ → WoRSpace 3 → ℝ := fun t ω ↦ 1 / (2 * c t ω)
    let x₀ := I 1 ω; let x₁ := I 2 ω; let x₂ := I 3 ω
    let z₁ := p.f x₀; let z₂ := p.f x₁ * (1 - p.weight x₀); let z₃ := p.f x₂ * p.weight x₂
    let s₂ := z₂ + p.weight x₀ * p.f x₀; let c₁ : ℝ := 1 / 3
    let c₂ := max (1 / 3 : ℝ) z₁; let c₃ := max (1 / 3 : ℝ) ((z₁ + s₂) / 2)
    let l₁ := 1 / (2 * c₁); let l₂ := 1 / (2 * c₂); let l₃ := 1 / (2 * c₃)
    worWeightedMeanEst p I q lam 3 ω - (Real.log (2 / (4 / 5 : ℝ)) + ∑ i ∈ Finset.Icc 1 3,
      (worObs p I q i ω - worMeanEst p I q (i - 1) ω) ^ 2 * psiE (c i ω) (lam i ω)) /
      (∑ i ∈ Finset.Icc 1 3, lam i ω) =
      (l₁ * z₁ + l₂ * s₂ + l₃ * p.mStar) / (l₁ + l₂ + l₃) - (Real.log (5 / 2 : ℝ) +
        z₁ ^ 2 * ((Real.log 2 - 1 / 2) / c₁ ^ 2) +
        (z₂ - z₁) ^ 2 * ((Real.log 2 - 1 / 2) / c₂ ^ 2) +
        (z₃ - (z₁ + s₂) / 2) ^ 2 * ((Real.log 2 - 1 / 2) / c₃ ^ 2)) / (l₁ + l₂ + l₃) := by
  intro I q c lam x₀ x₁ x₂ z₁ z₂ z₃ s₂ c₁ c₂ c₃ l₁ l₂ l₃
  have hcpos (t : ℕ) : c t ω ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 3).trans_le (le_max_left _ _)).ne'
  obtain ⟨hZ1, hZ2, hZ3, hS1, hS2, hS3⟩ := worSpace3_propM_vals p ω hp
  have hmu1 : worMeanEst p I q 1 ω = z₁ := by simp [worMeanEst_def, I, q, hS1, z₁, x₀]
  have hmu2 : worMeanEst p I q 2 ω = (z₁ + s₂) / 2 := by
    rw [worMeanEst_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp [I, q, hS1, hS2, s₂, z₁, z₂, x₀, x₁]
  have hsum13 (f : ℕ → ℝ) : ∑ i ∈ Finset.Icc 1 3, f i = f 1 + f 2 + f 3 := by
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]; simp [Finset.sum_insert, add_assoc]
  rw [worWeightedMeanEst_def]; simp_rw [hsum13]; dsimp only [lam]
  simp only [Nat.reduceSub, psiE_half_div (c 1 ω) (hcpos 1), psiE_half_div (c 2 ω) (hcpos 2),
    psiE_half_div (c 3 ω) (hcpos 3)]
  dsimp only [c]; simp only [Nat.reduceSub, worMeanEst_zero, hmu1, hmu2, I, q, hZ1, hZ2, hZ3,
    hS1, hS2, hS3, show (2 : ℝ) / (4 / 5) = 5 / 2 by norm_num,
    show max (1 / 3 : ℝ) 0 = 1 / 3 by norm_num]
  dsimp only [l₁, l₂, l₃, c₁, c₂, c₃, s₂, z₁, z₂, z₃, x₀, x₁, x₂, I]; ring

private lemma width_le_of_Ioo_inter_Icc {S : Set ℝ} {lo hi : ℝ}
    (hS : S = Set.Ioo lo hi ∩ Set.Icc 0 1) (h : 1 / 20 ≤ lo ∨ hi ≤ 19 / 20) :
    setWidth S ≤ 19 / 20 := by
  rcases h with hlo | hhi
  · have hsub : S ⊆ Set.Icc (1 / 20) 1 := hS ▸ fun _ hx ↦ ⟨hlo.trans hx.1.1.le, hx.2.2⟩
    exact (setWidth_mono_of_subset_Icc (by norm_num) hsub Subset.rfl).2.trans (by norm_num)
  · have hsub : S ⊆ Set.Icc 0 (19 / 20) := hS ▸ fun _ hx ↦ ⟨hx.2.1, hx.1.2.le.trans hhi⟩
    exact (setWidth_mono_of_subset_Icc (by norm_num) hsub Subset.rfl).2.trans (by norm_num)

/-- **Concrete `WoRSpace 3` / `benchmarkPropMMeasure` non-vacuity witness**: under adaptive
`prop-M` sampling on `benchmarkAuditPop3` (`m* = 16 / 25`) with data-dependent predictable scales
`c'_t = max (1 / 3) \widehat{\mu}_{t-1}`, `c_t = max (1 / 3) \widetilde{\mu}_{t-1}`, bets
`λ'_t = 1 / (2 c'_t)`, `λ_t = 1 / (2 c_t)`, and `α = 4 / 5`, `empiricalBernsteinCS` satisfies all
NSM hypotheses, is an `IsAuditConfidenceSeq`, has width `≤ 19 / 20` everywhere (never
collapsing to `[0, 1]`), yields a `(19 / 20, 4 / 5)`-RLFA, and contains `m*` at
`Equiv.refl (Fin 3)`. -/
theorem benchmarkEmpiricalBernsteinCS_nonvacuity :
    let pop := benchmarkAuditPop3; let I := worSpaceIndex 3
    let ℱ := worSpaceFiltration 3; let P := benchmarkPropMMeasure
    let q := worSpaceStrategy 3 (propMAdaptiveRule pop)
    let c' : ℕ → WoRSpace 3 → ℝ := fun t ω ↦ max (1 / 3 : ℝ) (worMeanEst pop I q (t - 1) ω)
    let lam' : ℕ → WoRSpace 3 → ℝ := fun t ω ↦ 1 / (2 * c' t ω)
    let c : ℕ → WoRSpace 3 → ℝ := fun t ω ↦ max (1 / 3 : ℝ) (worMeanEst pop.mirror I q (t - 1) ω)
    let lam : ℕ → WoRSpace 3 → ℝ := fun t ω ↦ 1 / (2 * c t ω)
    let α : ℝ := 4 / 5; let C := empiricalBernsteinCS pop I q lam' c' lam c α
    let ω₀ : WoRSpace 3 := ⟨Equiv.refl (Fin 3), (Equiv.refl (Fin 3)).injective⟩
    (∀ t ∈ Finset.Icc 1 3, ∀ ω, 0 < c' t ω ∧ worMeanEst pop I q (t - 1) ω ≤ c' t ω ∧
        lam' t ω ∈ Set.Ico 0 (1 / c' t ω)) ∧
      (∀ t ∈ Finset.Icc 1 3, ∀ ω, 0 < c t ω ∧ worMeanEst pop.mirror I q (t - 1) ω ≤ c t ω ∧
        lam t ω ∈ Set.Ico 0 (1 / c t ω)) ∧
      (∀ ω, 0 < ∑ i ∈ Finset.Icc 1 3, lam' i ω ∧ 0 < ∑ i ∈ Finset.Icc 1 3, lam i ω) ∧
      IsAuditConfidenceSeq ℱ P 3 C pop.mStar α ∧
      (∀ ω : WoRSpace 3, setWidth (C 3 ω) ≤ 19 / 20 ∧ C 3 ω ≠ Set.Icc 0 1) ∧
      IsRLFA P (fun ω ↦ C (auditStoppingTime 3 C (19 / 20) ω) ω) pop.mStar (19 / 20) α ∧
      pop.mStar ∈ C 3 ω₀ := by
  intro pop I ℱ P q c' lam' c lam α C ω₀
  have hProb : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (worSpaceMeasure
    (propMAdaptiveRule benchmarkAuditPop3) (isAdaptiveWoRRule_propMAdaptiveRule _)))
  have hWoR : IsSequentialWoRSampling ℱ P I q := isSequentialWoRSampling_benchmarkPropMMeasure
  have hc_help (f : ℕ → WoRSpace 3 → ℝ) t (_ : t ∈ Finset.Icc 1 3) ω :
      0 < max (1 / 3 : ℝ) (f (t - 1) ω) ∧ f (t - 1) ω ≤ max (1 / 3 : ℝ) (f (t - 1) ω) ∧
        1 / (2 * max (1 / 3 : ℝ) (f (t - 1) ω)) ∈
          Set.Ico 0 (1 / max (1 / 3 : ℝ) (f (t - 1) ω)) := by
    have hpos : 0 < max (1 / 3 : ℝ) (f (t - 1) ω) :=
      (by norm_num : (0 : ℝ) < 1 / 3).trans_le (le_max_left _ _)
    exact ⟨hpos, le_max_right _ _, div_nonneg zero_le_one (by linarith),
      (div_lt_div_iff₀ (mul_pos zero_lt_two hpos) hpos).mpr (by linarith)⟩
  have hc'_cond := hc_help (worMeanEst pop I q)
  have hc_cond := hc_help (worMeanEst pop.mirror I q)
  have hden_pos ω : 0 < ∑ i ∈ Finset.Icc 1 3, lam' i ω ∧ 0 < ∑ i ∈ Finset.Icc 1 3, lam i ω :=
    ⟨Finset.sum_pos (fun i hi ↦ div_pos zero_lt_one (mul_pos zero_lt_two
      (hc'_cond i hi ω).1)) ⟨1, by decide⟩, Finset.sum_pos (fun i hi ↦ div_pos zero_lt_one
      (mul_pos zero_lt_two (hc_cond i hi ω).1)) ⟨1, by decide⟩⟩
  have hsupp_gen (p : AuditPopulation 3) t (_ : t ∈ Finset.Icc 1 3) : ∀ᵐ ω ∂P,
      ∀ i ∈ remainingIndices I t ω, p.weight i * p.f i ≠ 0 → q t ω i ≠ 0 :=
    Eventually.of_forall fun ω i hi _ ↦ by
      rw [show q = worSpaceStrategy 3 (propMAdaptiveRule benchmarkAuditPop3) from rfl,
        worSpace3_propM_q_eq t ω, propMDist_of_mem pop.weight hi]
      exact div_ne_zero (txWeight_pos pop.m_pos i).ne'
        (Finset.sum_pos (fun j _ ↦ txWeight_pos pop.m_pos j) ⟨i, hi⟩).ne'
  have hc_sm (p : AuditPopulation 3) t (ht : t ∈ Finset.Icc 1 3) : StronglyMeasurable[ℱ (t - 1)]
      (fun ω ↦ max (1 / 3 : ℝ) (worMeanEst p I q (t - 1) ω)) :=
    (measurable_const.max (worMeanEst_stronglyMeasurable hWoR
      ((Nat.sub_le t 1).trans (Finset.mem_Icc.mp ht).2)).measurable).stronglyMeasurable
  have hl_sm (p : AuditPopulation 3) t (ht : t ∈ Finset.Icc 1 3) : StronglyMeasurable[ℱ (t - 1)]
      (fun ω ↦ 1 / (2 * max (1 / 3 : ℝ) (worMeanEst p I q (t - 1) ω))) :=
    stronglyMeasurable_const.div (stronglyMeasurable_const.mul (hc_sm p t ht))
  have hCS := empiricalBernsteinCS_isAuditConfidenceSeq hWoR (hsupp_gen pop)
    (hsupp_gen pop.mirror) (hl_sm pop) (hc_sm pop)
    (fun t ht ↦ Eventually.of_forall fun ω ↦ (hc'_cond t ht ω).1)
    (fun t ht ↦ Eventually.of_forall fun ω ↦ (hc'_cond t ht ω).2.1)
    (fun t ht ↦ Eventually.of_forall fun ω ↦ (hc'_cond t ht ω).2.2) (hl_sm pop.mirror)
    (hc_sm pop.mirror) (fun t ht ↦ Eventually.of_forall fun ω ↦ (hc_cond t ht ω).1)
    (fun t ht ↦ Eventually.of_forall fun ω ↦ (hc_cond t ht ω).2.1)
    (fun t ht ↦ Eventually.of_forall fun ω ↦ (hc_cond t ht ω).2.2) (by norm_num : (0 : ℝ) < α)
  have hlog2_ub : Real.log 2 < 6932 / 10000 := by linarith [Real.log_two_lt_d9]
  have hlog2_lb : 6931 / 10000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h52 : Real.log (5 / 2 : ℝ) = Real.log 2 + Real.log (5 / 4 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 2 * (5 / 4) by norm_num, Real.log_mul two_ne_zero (by norm_num)]
  have hlog52_ub : Real.log (5 / 2 : ℝ) < 9432 / 10000 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
  have hlog52_lb : 893 / 1000 < Real.log (5 / 2 : ℝ) := by
    have h45 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)
    rw [show (5 / 4 : ℝ) = (4 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv] at h52; linarith
  have hf_val (i : Fin 3) : benchmarkAuditPop3.f i = ![1 / 10, 1 / 2, 4 / 5] i := by
    fin_cases i <;> rfl
  have hhi_rw (A B : ℝ) : 1 - A + B = 1 - (A - B) := by ring
  have hwidth (ω : WoRSpace 3) : setWidth (C 3 ω) ≤ 19 / 20 ∧ C 3 ω ≠ Set.Icc 0 1 := by
    have hw_le : setWidth (C 3 ω) ≤ 19 / 20 := by
      refine width_le_of_Ioo_inter_Icc (empiricalBernsteinCS_eq_Ioo_inter_Icc pop I q lam' c'
        lam c α 3 (hden_pos ω).1 (hden_pos ω).2) ?_
      have hpw12 := worSpaceIndex_pairwise_ne ω (by simp) (by simp) (by decide : (1 : ℕ) ≠ 2)
      have hpw13 := worSpaceIndex_pairwise_ne ω (by simp) (by simp) (by decide : (1 : ℕ) ≠ 3)
      have hpw23 := worSpaceIndex_pairwise_ne ω (by simp) (by simp) (by decide : (2 : ℕ) ≠ 3)
      rw [hhi_rw, eb3_side_eval pop rfl ω, eb3_side_eval pop.mirror rfl ω,
        AuditPopulation.mirror_mStar, benchmarkAuditPop3_mStar, AuditPopulation.mirror_weight]
      dsimp only [pop, I] at hpw12 hpw13 hpw23 ⊢
      generalize worSpaceIndex 3 1 ω = x0 at hpw12 hpw13 ⊢
      generalize worSpaceIndex 3 2 ω = x1 at hpw12 hpw23 ⊢
      generalize worSpaceIndex 3 3 ω = x2 at hpw13 hpw23 ⊢
      fin_cases x0 <;> [left; left; right] <;> fin_cases x1 <;> fin_cases x2 <;> (first
        | exact absurd rfl hpw12 | exact absurd rfl hpw13 | exact absurd rfl hpw23
        | (simp only [AuditPopulation.mirror_f, benchmarkAuditPop3_weight, hf_val];
           norm_num; ring_nf; linarith))
    exact ⟨hw_le, fun heq ↦ by
      have h1 : setWidth (C 3 ω) = 1 := by rw [heq, setWidth_Icc zero_le_one]; norm_num
      linarith⟩
  have hRLFA := isRLFA_stopped_of_isAuditConfidenceSeq hCS fun ω ↦ ⟨3, by simp, (hwidth ω).1⟩
  have hm_mem : pop.mStar ∈ C 3 ω₀ := by
    rw [show C 3 ω₀ = empiricalBernsteinCS pop I q lam' c' lam c α 3 ω₀ from rfl,
      empiricalBernsteinCS_eq_Ioo_inter_Icc pop I q lam' c' lam c α 3
        (hden_pos ω₀).1 (hden_pos ω₀).2]
    have hI : worSpaceIndex 3 1 ω₀ = 0 ∧ worSpaceIndex 3 2 ω₀ = 1 ∧
        worSpaceIndex 3 3 ω₀ = 2 := by simp [worSpaceIndex_of_mem, ω₀]
    refine ⟨⟨?_, ?_⟩, by simp [pop, benchmarkAuditPop3_mStar]; norm_num⟩
    · rw [eb3_side_eval pop rfl ω₀, benchmarkAuditPop3_mStar]
      simp only [pop, hI.1, hI.2.1, hI.2.2, benchmarkAuditPop3_weight, hf_val]
      norm_num; ring_nf; linarith
    · rw [hhi_rw, eb3_side_eval pop.mirror rfl ω₀, AuditPopulation.mirror_mStar,
        AuditPopulation.mirror_weight, benchmarkAuditPop3_mStar]
      simp only [pop, hI.1, hI.2.1, hI.2.2, AuditPopulation.mirror_f, benchmarkAuditPop3_weight,
        hf_val]; norm_num; ring_nf; linarith
  exact ⟨hc'_cond, hc_cond, hden_pos, hCS, hwidth, hRLFA, hm_mem⟩

end NonVacuityWitness

end

end Papers.arxiv_2305_06884
