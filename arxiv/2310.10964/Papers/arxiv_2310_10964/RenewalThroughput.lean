module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Feng, Zheng Shi, Yaru Fu, Hong Wang,
   Guanghua Yang, Shaodan Ma, "Spectral-Efficiency and Energy-Efficiency of Variable-Length
   XP-HARQ", arXiv:2310.10964 (v1), https://arxiv.org/abs/2310.10964. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2310_10964.ChannelModel
import Mathlib.Probability.StrongLaw

/-!
# Renewal-Reward Throughput, Energy Efficiency, and Cycle Random Variables for VL-XP-HARQ

This module formalizes the renewal-reward performance metrics, concrete per-cycle random variables
on the multi-round Rayleigh channel-gain product space, pointwise stopping-round identities, and
deterministic and almost-sure strong-law-of-large-numbers (SLLN) renewal-reward limit theorems for
variable-length cross-packet hybrid automatic repeat request (VL-XP-HARQ) from
`arXiv:2310.10964v1` under standard Lean axioms.

HARQ transmission rounds $1, \dots, K$ are indexed `0`-based in Lean by `k : ℕ`, so round $k + 1$
introduces `b k` information bits across `N k` channel uses at transmit power `P k`, and
`p_out k` denotes the outage probability after `k` rounds (`pOut b N P σ_sq 0 = 1`).

## Main Declarations

* `pSuc`, `expectedRewardFromSuc`, `expectedReward`, `expectedRewardFromSuc_eq_expectedReward`,
  `expectedTime`, `spectralEfficiency`, `spectralEfficiency_const_blocklength`,
  `expectedReward_vl_ir_harq`, `spectralEfficiency_vl_ir_harq`: renewal-reward cycle metrics, Abel
  summation identity, and fixed-length / VL-IR-HARQ reductions.
* `expectedEnergy`, `energyEfficiency`, `expectedEnergy_const_power`,
  `energyEfficiency_const_power`: expected cycle energy, energy efficiency, and equal-power forms.
* `prefixGainProj`, `measurePreserving_prefixGainProj`, `roundTransmittedEvent`,
  `measurableSet_roundTransmittedEvent`, `outageEvent_subset_roundTransmittedEvent`,
  `measureReal_roundTransmittedEvent`: prefix gain projections and round-transmission events.
* `cycleRoundsRV`, `cycleTimeRV`, `integral_cycleTimeRV`, `cycleEnergyRV`, `integral_cycleEnergyRV`,
  `cycleRewardRV`, `integral_cycleRewardRV`, `cycleRewardRV_eq_zero_of_mem_outageEvent`,
  `cycleRewardRV_eq_accumBits_of_stopsAt`, `cycleRewardRV_le_stoppedMutualInfo`: per-cycle random
  variables on `Fin K → ℝ`, expectations, and stopping-round / mutual-information bounds.
* `ae_tendsto_iid_cycleRatio_spectralEfficiency`,
  `ae_tendsto_iid_cycleEnergyRatio_energyEfficiency`, `slotCursor`, `slotDeliveredBits`,
  `slotSymbols`, `slotEnergy`, `ae_tendsto_iid_slotRatio_spectralEfficiency`,
  `ae_tendsto_iid_slotEnergyRatio_energyEfficiency`: cycle-level and slot-level almost-sure
  renewal-reward SLLN limits.

## Source Correspondence

* Section III intro: Eqs. `\eqref{eqn:LTAT_infinity0}`, `\eqref{eqn:LTAT_infinity}`,
  `\eqref{eqn:er}`, `\eqref{eqn:et}`, `\eqref{eqn:LTAT_FIN}`, `\eqref{eqn:out_for}`.
* Section III.A: Eq. `\eqref{ineqn:C1}`.
* Section IV intro and Section IV.A: Eqs. `\eqref{eqn:EE}`, `\eqref{eqn:EEsame}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_10964

/-! ### Section III & Section IV: Algebraic Renewal-Reward Cycle Metrics -/

/-- Probability `p_out k - p_out (k + 1)` of successful decoding at HARQ round `k + 1`. -/
def pSuc (p_out : ℕ → ℝ) (k : ℕ) : ℝ := p_out k - p_out (k + 1)
/-- Definitional expansion of `pSuc`. -/
theorem pSuc_def (p_out : ℕ → ℝ) (k : ℕ) : pSuc p_out k = p_out k - p_out (k + 1) := by rfl
/-- Non-negativity of `pSuc` for an antitone outage probability sequence `p_out`. -/
theorem pSuc_nonneg {p_out : ℕ → ℝ} (hant : Antitone p_out) (k : ℕ) : 0 ≤ pSuc p_out k :=
  sub_nonneg.mpr (hant (Nat.le_succ k))

/-- Expected cycle reward defined by summing `accumBits b (k + 1) * pSuc p_out k` over rounds. -/
def expectedRewardFromSuc (b p_out : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, accumBits b (k + 1) * pSuc p_out k
/-- Definitional expansion of `expectedRewardFromSuc`. -/
theorem expectedRewardFromSuc_def (b p_out : ℕ → ℝ) (K : ℕ) :
    expectedRewardFromSuc b p_out K =
      ∑ k ∈ Finset.range K, accumBits b (k + 1) * pSuc p_out k := by rfl

/-- Expected cycle reward `∑ k ∈ Finset.range K, b k * (p_out k - p_out K)` after Abel summation. -/
def expectedReward (b p_out : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, b k * (p_out k - p_out K)
/-- Definitional expansion of `expectedReward`. -/
theorem expectedReward_def (b p_out : ℕ → ℝ) (K : ℕ) :
    expectedReward b p_out K = ∑ k ∈ Finset.range K, b k * (p_out k - p_out K) := by rfl
/-- With zero maximum rounds (`K = 0`), the expected cycle reward is `0`. -/
@[simp] theorem expectedReward_zero (b p_out : ℕ → ℝ) : expectedReward b p_out 0 = 0 := by
  simp [expectedReward]

/-- Abel summation-by-parts identity equating `expectedRewardFromSuc` and `expectedReward`. -/
theorem expectedRewardFromSuc_eq_expectedReward (b p_out : ℕ → ℝ) (K : ℕ) :
    expectedRewardFromSuc b p_out K = expectedReward b p_out K := by
  induction K with
  | zero => simp [expectedRewardFromSuc, expectedReward]
  | succ K ih =>
    rw [expectedRewardFromSuc, Finset.sum_range_succ, ← expectedRewardFromSuc, ih,
      accumBits_succ, accumBits_def, pSuc, add_mul, Finset.sum_mul, expectedReward,
      ← add_assoc, ← Finset.sum_add_distrib, expectedReward, Finset.sum_range_succ]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Non-negativity of `expectedReward` when `0 ≤ b k` and `p_out K ≤ p_out k` for `k < K`. -/
theorem expectedReward_nonneg {b p_out : ℕ → ℝ} {K : ℕ}
    (hb : ∀ k < K, 0 ≤ b k) (hp : ∀ k < K, p_out K ≤ p_out k) :
    0 ≤ expectedReward b p_out K :=
  Finset.sum_nonneg fun k hk ↦
    mul_nonneg (hb k (Finset.mem_range.mp hk)) (sub_nonneg.mpr (hp k (Finset.mem_range.mp hk)))

/-- Expected transmission time `∑ k ∈ Finset.range K, N k * p_out k` (in symbol uses) per cycle. -/
def expectedTime (N p_out : ℕ → ℝ) (K : ℕ) : ℝ := ∑ k ∈ Finset.range K, N k * p_out k
/-- Definitional expansion of `expectedTime`. -/
theorem expectedTime_def (N p_out : ℕ → ℝ) (K : ℕ) :
    expectedTime N p_out K = ∑ k ∈ Finset.range K, N k * p_out k := by rfl
/-- With zero maximum rounds (`K = 0`), the expected cycle time is `0`. -/
@[simp] theorem expectedTime_zero (N p_out : ℕ → ℝ) : expectedTime N p_out 0 = 0 := by
  simp [expectedTime]
/-- Stepwise recurrence for `expectedTime` when increasing the round cap from `K` to `K + 1`. -/
theorem expectedTime_succ (N p_out : ℕ → ℝ) (K : ℕ) :
    expectedTime N p_out (K + 1) = expectedTime N p_out K + N K * p_out K :=
  Finset.sum_range_succ (fun k ↦ N k * p_out k) K

/-- Non-negativity of `expectedTime` for non-negative blocklengths and outage probabilities. -/
theorem expectedTime_nonneg {N p_out : ℕ → ℝ} {K : ℕ}
    (hN : ∀ k < K, 0 ≤ N k) (hp : ∀ k < K, 0 ≤ p_out k) : 0 ≤ expectedTime N p_out K :=
  Finset.sum_nonneg fun k hk ↦
    mul_nonneg (hN k (Finset.mem_range.mp hk)) (hp k (Finset.mem_range.mp hk))

/-- Strict positivity of `expectedTime` when `0 < K`, `0 < N 0`, `0 < p_out 0`, and all terms are
non-negative. -/
theorem expectedTime_pos {N p_out : ℕ → ℝ} {K : ℕ} (hK : 0 < K)
    (hN0 : 0 < N 0) (hp0 : 0 < p_out 0)
    (hN : ∀ k < K, 0 ≤ N k) (hp : ∀ k < K, 0 ≤ p_out k) : 0 < expectedTime N p_out K :=
  Finset.sum_pos'
    (fun k hk ↦ mul_nonneg (hN k (Finset.mem_range.mp hk)) (hp k (Finset.mem_range.mp hk)))
    ⟨0, Finset.mem_range.mpr hK, mul_pos hN0 hp0⟩

/-- Spectral efficiency (long-term average throughput) of VL-XP-HARQ with maximum `K` rounds. -/
def spectralEfficiency (b N p_out : ℕ → ℝ) (K : ℕ) : ℝ :=
  expectedReward b p_out K / expectedTime N p_out K
/-- Definitional expansion of `spectralEfficiency`. -/
theorem spectralEfficiency_def (b N p_out : ℕ → ℝ) (K : ℕ) :
    spectralEfficiency b N p_out K = expectedReward b p_out K / expectedTime N p_out K := by rfl
/-- Representation of `spectralEfficiency` in terms of `expectedRewardFromSuc`. -/
theorem spectralEfficiency_eq_fromSuc (b N p_out : ℕ → ℝ) (K : ℕ) :
    spectralEfficiency b N p_out K =
      expectedRewardFromSuc b p_out K / expectedTime N p_out K := by
  rw [spectralEfficiency, expectedRewardFromSuc_eq_expectedReward]

/-- Reduction of VL-XP-HARQ spectral efficiency to fixed-length XP-HARQ (`N k = N_const`). -/
theorem spectralEfficiency_const_blocklength (b p_out : ℕ → ℝ) (N_const : ℝ) (K : ℕ) :
    spectralEfficiency b (fun _ ↦ N_const) p_out K =
      (∑ k ∈ Finset.range K, (b k / N_const) * (p_out k - p_out K)) /
        (∑ k ∈ Finset.range K, p_out k) := by
  rw [spectralEfficiency, expectedReward, expectedTime, ← Finset.mul_sum]
  have hnum : (∑ k ∈ Finset.range K, (b k / N_const) * (p_out k - p_out K)) =
      (∑ k ∈ Finset.range K, b k * (p_out k - p_out K)) / N_const := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hnum, div_div, mul_comm N_const]

/-- Reduction of `expectedReward` to single-packet VL-IR-HARQ (`b k = 0` for `k > 0`). -/
theorem expectedReward_vl_ir_harq {b : ℕ → ℝ} (p_out : ℕ → ℝ) {K : ℕ} (hK : 0 < K)
    (hb : ∀ k < K, k ≠ 0 → b k = 0) :
    expectedReward b p_out K = b 0 * (p_out 0 - p_out K) := by
  rw [expectedReward, Finset.sum_eq_single 0]
  · intro k hk hk0; rw [hb k (Finset.mem_range.mp hk) hk0, zero_mul]
  · intro h0; exact absurd (Finset.mem_range.mpr hK) h0

/-- Reduction of VL-XP-HARQ spectral efficiency to single-packet VL-IR-HARQ (`b k = 0` for `k > 0`).
-/
theorem spectralEfficiency_vl_ir_harq {b N p_out : ℕ → ℝ} {K : ℕ} (hK : 0 < K)
    (hb : ∀ k < K, k ≠ 0 → b k = 0) :
    spectralEfficiency b N p_out K = (b 0 * (p_out 0 - p_out K)) / expectedTime N p_out K := by
  rw [spectralEfficiency, expectedReward_vl_ir_harq p_out hK hb]

/-- Expected energy consumption `∑ k ∈ Finset.range K, N k * P k * p_out k` in one HARQ cycle. -/
def expectedEnergy (N P p_out : ℕ → ℝ) (K : ℕ) : ℝ := ∑ k ∈ Finset.range K, N k * P k * p_out k
/-- Definitional expansion of `expectedEnergy`. -/
theorem expectedEnergy_def (N P p_out : ℕ → ℝ) (K : ℕ) :
    expectedEnergy N P p_out K = ∑ k ∈ Finset.range K, N k * P k * p_out k := by rfl
/-- With zero maximum rounds (`K = 0`), the expected cycle energy is `0`. -/
@[simp] theorem expectedEnergy_zero (N P p_out : ℕ → ℝ) : expectedEnergy N P p_out 0 = 0 := by
  simp [expectedEnergy]
/-- Stepwise recurrence for `expectedEnergy` when increasing the round cap from `K` to `K + 1`. -/
theorem expectedEnergy_succ (N P p_out : ℕ → ℝ) (K : ℕ) :
    expectedEnergy N P p_out (K + 1) = expectedEnergy N P p_out K + N K * P K * p_out K :=
  Finset.sum_range_succ (fun k ↦ N k * P k * p_out k) K

/-- Non-negativity of `expectedEnergy` for non-negative blocklengths, powers, and outage
probabilities. -/
theorem expectedEnergy_nonneg {N P p_out : ℕ → ℝ} {K : ℕ}
    (hN : ∀ k < K, 0 ≤ N k) (hP : ∀ k < K, 0 ≤ P k) (hp : ∀ k < K, 0 ≤ p_out k) :
    0 ≤ expectedEnergy N P p_out K :=
  Finset.sum_nonneg fun k hk ↦ mul_nonneg
    (mul_nonneg (hN k (Finset.mem_range.mp hk)) (hP k (Finset.mem_range.mp hk)))
    (hp k (Finset.mem_range.mp hk))

/-- Strict positivity of `expectedEnergy` when `0 < K`, `0 < N 0`, `0 < P 0`, `0 < p_out 0`, and
all summands are non-negative. -/
theorem expectedEnergy_pos {N P p_out : ℕ → ℝ} {K : ℕ} (hK : 0 < K)
    (hN0 : 0 < N 0) (hP0 : 0 < P 0) (hp0 : 0 < p_out 0)
    (hN : ∀ k < K, 0 ≤ N k) (hP : ∀ k < K, 0 ≤ P k) (hp : ∀ k < K, 0 ≤ p_out k) :
    0 < expectedEnergy N P p_out K :=
  Finset.sum_pos' (fun k hk ↦ mul_nonneg
    (mul_nonneg (hN k (Finset.mem_range.mp hk)) (hP k (Finset.mem_range.mp hk)))
    (hp k (Finset.mem_range.mp hk))) ⟨0, Finset.mem_range.mpr hK, mul_pos (mul_pos hN0 hP0) hp0⟩

/-- Energy efficiency `expectedReward b p_out K / expectedEnergy N P p_out K` of VL-XP-HARQ. -/
def energyEfficiency (b N P p_out : ℕ → ℝ) (K : ℕ) : ℝ :=
  expectedReward b p_out K / expectedEnergy N P p_out K
/-- Definitional expansion of `energyEfficiency`. -/
theorem energyEfficiency_def (b N P p_out : ℕ → ℝ) (K : ℕ) :
    energyEfficiency b N P p_out K = expectedReward b p_out K / expectedEnergy N P p_out K := by rfl

/-- Under equal power allocation `P k = P_const`, expected cycle energy equals
`P_const * expectedTime N p_out K`. -/
theorem expectedEnergy_const_power (N p_out : ℕ → ℝ) (P_const : ℝ) (K : ℕ) :
    expectedEnergy N (fun _ ↦ P_const) p_out K = P_const * expectedTime N p_out K := by
  rw [expectedEnergy, expectedTime, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Under equal power allocation `P k = P_const`, energy efficiency reduces to
`spectralEfficiency b N p_out K / P_const`. -/
theorem energyEfficiency_const_power (b N p_out : ℕ → ℝ) (P_const : ℝ) (K : ℕ) :
    energyEfficiency b N (fun _ ↦ P_const) p_out K = spectralEfficiency b N p_out K / P_const := by
  rw [energyEfficiency, expectedEnergy_const_power, spectralEfficiency, div_div, mul_comm P_const]

/-! ### Concrete Per-Cycle Random Variables on Channel-Gain Product Space -/

/-- Prefix projection from `K`-round channel gains `Fin K → ℝ` onto the first `m ≤ K` rounds. -/
def prefixGainProj {K : ℕ} (m : ℕ) (hm : m ≤ K) (g : Fin K → ℝ) : Fin m → ℝ :=
  fun j ↦ g ⟨j, j.isLt.trans_le hm⟩
/-- Definitional expansion of `prefixGainProj`. -/
theorem prefixGainProj_def {K : ℕ} (m : ℕ) (hm : m ≤ K) (g : Fin K → ℝ) :
    prefixGainProj m hm g = fun (j : Fin m) ↦ g ⟨j, j.isLt.trans_le hm⟩ := by rfl
/-- Coordinate evaluation of `prefixGainProj`. -/
@[simp, grind =]
theorem prefixGainProj_apply {K : ℕ} (m : ℕ) (hm : m ≤ K) (g : Fin K → ℝ) (j : Fin m) :
    prefixGainProj m hm g j = g ⟨j, j.isLt.trans_le hm⟩ := by rfl
/-- Measurability of `prefixGainProj`. -/
@[fun_prop]
theorem measurable_prefixGainProj {K : ℕ} (m : ℕ) (hm : m ≤ K) :
    Measurable (prefixGainProj m hm) := by unfold prefixGainProj; fun_prop

/-- Projecting i.i.d. unit-rate exponential channel gains `Fin K → ℝ` onto the first `m ≤ K`
coordinates preserves the product exponential measure. -/
theorem measurePreserving_prefixGainProj {K : ℕ} (m : ℕ) (hm : m ≤ K) :
    MeasurePreserving (prefixGainProj m hm)
      (Measure.pi (fun _ : Fin K ↦ expMeasure 1))
      (Measure.pi (fun _ : Fin m ↦ expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction K with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hm
    have hid : prefixGainProj 0 le_rfl = (id : (Fin 0 → ℝ) → (Fin 0 → ℝ)) := by
      ext _ j; exact Fin.elim0 j
    rw [hid]; exact MeasurePreserving.id _
  | succ K ih =>
    rcases Nat.of_le_succ hm with hmK | rfl
    · let init : (Fin (K + 1) → ℝ) → (Fin K → ℝ) := fun g j ↦ g (Fin.castSucc j)
      have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ expMeasure 1) (Fin.last K)
      have h2 := MeasureTheory.measurePreserving_snd
        (μ := expMeasure 1) (ν := Measure.pi (fun _ : Fin K ↦ expMeasure 1))
      have hinit : MeasurePreserving init
          (Measure.pi (fun _ : Fin (K + 1) ↦ expMeasure 1))
          (Measure.pi (fun _ : Fin K ↦ expMeasure 1)) := by
        convert h2.comp h1 using 1
        ext g j; simp [init, MeasurableEquiv.piFinSuccAbove, Fin.init]
      have hcomp : (prefixGainProj m hmK).comp init = prefixGainProj m hm := by
        ext g j; simp [prefixGainProj, init]
      rw [← hcomp]; exact (ih hmK).comp hinit
    · have hid :
          prefixGainProj (K + 1) le_rfl = (id : (Fin (K + 1) → ℝ) → (Fin (K + 1) → ℝ)) := by
        ext _ _; rfl
      rw [hid]; exact MeasurePreserving.id _

private theorem sum_fin_prefix_ite_le_eq {K n r : ℕ} (hn : n ≤ K) (hr : r < n) (φ : Fin K → ℝ) :
    (∑ l : Fin n, if (l : ℕ) ≤ r then φ ⟨l, l.isLt.trans_le hn⟩ else 0) =
      ∑ l : Fin K, if (l : ℕ) ≤ r then φ l else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun (l : Fin n) _ ↦ (⟨l, l.isLt.trans_le hn⟩ : Fin K))
    (fun l hl ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun l hl ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact ⟨⟨l, hl.trans_lt hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, Fin.ext rfl⟩

private theorem sum_fin_ite_le_eq_accumBits (b : ℕ → ℝ) {K : ℕ} (κ : Fin K) :
    (∑ k : Fin K, if (k : ℕ) ≤ (κ : ℕ) then b k else 0) = accumBits b ((κ : ℕ) + 1) := by
  rw [accumBits_def, ← Finset.sum_filter]
  refine Finset.sum_bij (fun (k : Fin K) _ ↦ (k : ℕ))
    (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) (fun l hl ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  · have hl_le : l ≤ (κ : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    exact ⟨⟨l, hl_le.trans_lt κ.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl_le⟩, rfl⟩

/-- Event in `Fin K → ℝ` that HARQ round `k + 1` (`k : Fin K`) is transmitted, i.e., decoding has
remained in outage across all preceding rounds `0, ..., k - 1`. -/
def roundTransmittedEvent (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (k : Fin K) : Set (Fin K → ℝ) :=
  prefixGainProj (k : ℕ) k.isLt.le ⁻¹' outageEvent b N P σ_sq (k : ℕ)
/-- Definitional expansion of `roundTransmittedEvent`. -/
theorem roundTransmittedEvent_def (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (k : Fin K) :
    roundTransmittedEvent b N P σ_sq K k =
      prefixGainProj (k : ℕ) k.isLt.le ⁻¹' outageEvent b N P σ_sq (k : ℕ) := by rfl
/-- Membership characterization for `roundTransmittedEvent`. -/
theorem mem_roundTransmittedEvent_iff (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (k : Fin K)
    (g : Fin K → ℝ) :
    g ∈ roundTransmittedEvent b N P σ_sq K k ↔
      prefixGainProj (k : ℕ) k.isLt.le g ∈ outageEvent b N P σ_sq (k : ℕ) := Iff.rfl

private theorem mem_roundTransmittedEvent_iff_prefixSums
    (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (k : Fin K) (g : Fin K → ℝ) :
    g ∈ roundTransmittedEvent b N P σ_sq K k ↔
      (∀ l : Fin (k : ℕ), 0 ≤ g ⟨l, l.isLt.trans k.isLt⟩) ∧
        ∀ m : Fin (k : ℕ),
          (∑ l : Fin K, if (l : ℕ) ≤ (m : ℕ) then
            roundMutualInfo (N l) (roundSNR (P l) σ_sq (g l)) else 0) <
            accumBits b ((m : ℕ) + 1) := by
  rw [roundTransmittedEvent_def, mem_preimage, mem_outageEvent_iff]
  refine and_congr (forall_congr' fun _ ↦ Iff.rfl) (forall_congr' fun m ↦ ?_)
  have hsum := sum_fin_prefix_ite_le_eq k.isLt.le m.isLt
    (fun l : Fin K ↦ roundMutualInfo (N l) (roundSNR (P l) σ_sq (g l)))
  simp only [prefixGainProj_apply]; rw [hsum]

/-- Measurability of `roundTransmittedEvent b N P σ_sq K k`. -/
theorem measurableSet_roundTransmittedEvent (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (k : Fin K) :
    MeasurableSet (roundTransmittedEvent b N P σ_sq K k) :=
  (measurableSet_outageEvent b N P σ_sq (k : ℕ)).preimage
    (measurable_prefixGainProj (k : ℕ) k.isLt.le)

/-- Full-cycle outage implies that every round `k : Fin K` was transmitted during the cycle. -/
theorem outageEvent_subset_roundTransmittedEvent (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (k : Fin K) :
    outageEvent b N P σ_sq K ⊆ roundTransmittedEvent b N P σ_sq K k := by
  intro g hg; rw [mem_outageEvent_iff] at hg; rw [mem_roundTransmittedEvent_iff_prefixSums]
  exact ⟨fun l ↦ hg.1 ⟨l, l.isLt.trans k.isLt⟩, fun m ↦ hg.2 ⟨m, m.isLt.trans k.isLt⟩⟩

/-- Under i.i.d. unit-rate exponential channel gains, the probability that round `k + 1` is
transmitted equals `pOut b N P σ_sq k`. -/
theorem measureReal_roundTransmittedEvent (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (k : Fin K) :
    (Measure.pi (fun _ : Fin K ↦ expMeasure 1)).real (roundTransmittedEvent b N P σ_sq K k) =
      pOut b N P σ_sq (k : ℕ) := by
  have hmp := measurePreserving_prefixGainProj (k : ℕ) k.isLt.le
  rw [roundTransmittedEvent_def, pOut_def, ← hmp.map_eq,
    map_measureReal_apply hmp.measurable (measurableSet_outageEvent b N P σ_sq (k : ℕ))]

/-- The first HARQ round (`k = 0`) is always transmitted in every cycle (`0 < K`). -/
@[simp] theorem roundTransmittedEvent_zero (b N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ} (hK : 0 < K) :
    roundTransmittedEvent b N P σ_sq K ⟨0, hK⟩ = Set.univ := by
  rw [roundTransmittedEvent_def, outageEvent_zero, Set.preimage_univ]

/-- Downward monotonicity of `roundTransmittedEvent`: if round `k` is transmitted and `j ≤ k`,
then round `j` was also transmitted. -/
theorem roundTransmittedEvent_anti (b N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ} {j k : Fin K}
    (hjk : (j : ℕ) ≤ (k : ℕ)) :
    roundTransmittedEvent b N P σ_sq K k ⊆ roundTransmittedEvent b N P σ_sq K j := by
  intro g hg
  rw [mem_roundTransmittedEvent_iff_prefixSums] at hg ⊢
  exact ⟨fun l ↦ hg.1 ⟨l, l.isLt.trans_le hjk⟩, fun m ↦ hg.2 ⟨m, m.isLt.trans_le hjk⟩⟩

/-- Number of HARQ rounds $\mathcal{K}(g) \in \{1, \dots, K\}$ transmitted during a single cycle
with gain vector `g : Fin K → ℝ`. -/
noncomputable def cycleRoundsRV (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (g : Fin K → ℝ) : ℕ :=
  (@Finset.filter (Fin K) (fun k ↦ g ∈ roundTransmittedEvent b N P σ_sq K k)
    (Classical.decPred _) Finset.univ).card

/-- Definitional expansion of `cycleRoundsRV`. -/
theorem cycleRoundsRV_def (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (g : Fin K → ℝ) :
    cycleRoundsRV b N P σ_sq K g =
      (@Finset.filter (Fin K) (fun k ↦ g ∈ roundTransmittedEvent b N P σ_sq K k)
        (Classical.decPred _) Finset.univ).card := by rfl

/-- In any non-empty cycle (`0 < K`), `1 ≤ cycleRoundsRV ≤ K`. -/
theorem cycleRoundsRV_bounds (b N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ} (hK : 0 < K) (g : Fin K → ℝ) :
    1 ≤ cycleRoundsRV b N P σ_sq K g ∧ cycleRoundsRV b N P σ_sq K g ≤ K := by
  classical
  rw [cycleRoundsRV_def]
  refine ⟨Finset.one_le_card.mpr ⟨⟨0, hK⟩, ?_⟩, ?_⟩
  · simp [roundTransmittedEvent_zero b N P σ_sq hK]
  · exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Round `k : Fin K` is transmitted in cycle `g` iff `(k : ℕ) < cycleRoundsRV b N P σ_sq K g`. -/
theorem mem_roundTransmittedEvent_iff_lt_cycleRoundsRV
    (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (k : Fin K) (g : Fin K → ℝ) :
    g ∈ roundTransmittedEvent b N P σ_sq K k ↔ (k : ℕ) < cycleRoundsRV b N P σ_sq K g := by
  classical
  let S : Finset (Fin K) :=
    (Finset.univ : Finset (Fin K)).filter (fun j ↦ g ∈ roundTransmittedEvent b N P σ_sq K j)
  change g ∈ roundTransmittedEvent b N P σ_sq K k ↔ (k : ℕ) < S.card
  constructor
  · intro hk
    have hsub :
        ((Finset.univ : Finset (Fin K)).filter (fun j : Fin K ↦ (j : ℕ) ≤ (k : ℕ))) ⊆ S := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        roundTransmittedEvent_anti b N P σ_sq (Finset.mem_filter.mp hj).2 hk⟩
    have hcard : (k : ℕ) + 1 ≤ S.card := by
      refine (?_ : (k : ℕ) + 1 =
          ((Finset.univ : Finset (Fin K)).filter (fun j : Fin K ↦ (j : ℕ) ≤ (k : ℕ))).card).le.trans
        (Finset.card_le_card hsub)
      rw [← Finset.card_range ((k : ℕ) + 1)]
      refine Finset.card_bij (fun (m : ℕ) (hm : m ∈ Finset.range ((k : ℕ) + 1)) ↦
          (⟨m, (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans_lt k.isLt⟩ : Fin K))
        (fun m hm ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩)
        (fun _ _ _ _ h ↦ Fin.mk.inj h) (fun j hj ↦ ⟨(j : ℕ),
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2), rfl⟩)
    omega
  · intro hlt
    by_contra hk_not
    have hsub : S ⊆ (Finset.univ : Finset (Fin K)).filter (fun j : Fin K ↦ (j : ℕ) < (k : ℕ)) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge fun hkj ↦ hk_not ?_⟩
      exact roundTransmittedEvent_anti b N P σ_sq hkj (Finset.mem_filter.mp hj).2
    have hcard_eq :
        ((Finset.univ : Finset (Fin K)).filter (fun j : Fin K ↦ (j : ℕ) < (k : ℕ))).card =
          (k : ℕ) := by
      conv_rhs => rw [← Finset.card_range (k : ℕ)]
      exact Finset.card_bij (fun (j : Fin K) _ ↦ (j : ℕ))
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans k.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    have hcard : S.card ≤ (k : ℕ) := (Finset.card_le_card hsub).trans_eq hcard_eq
    omega

/-- Per-cycle total transmitted symbol count (duration) random variable on `Fin K → ℝ`. -/
def cycleTimeRV (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (g : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (roundTransmittedEvent b N P σ_sq K k).indicator (fun _ ↦ N k) g
/-- Definitional expansion of `cycleTimeRV`. -/
theorem cycleTimeRV_def (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (g : Fin K → ℝ) :
    cycleTimeRV b N P σ_sq K g =
      ∑ k : Fin K, (roundTransmittedEvent b N P σ_sq K k).indicator (fun _ ↦ N k) g := by rfl
/-- Measurability of `cycleTimeRV`. -/
@[fun_prop] theorem measurable_cycleTimeRV (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) :
    Measurable (cycleTimeRV b N P σ_sq K) :=
  Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.indicator (measurableSet_roundTransmittedEvent b N P σ_sq K k)
/-- Non-negativity of `cycleTimeRV` for non-negative blocklengths. -/
theorem cycleTimeRV_nonneg (b : ℕ → ℝ) {N : ℕ → ℝ} (P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ}
    (hN : ∀ k < K, 0 ≤ N k) (g : Fin K → ℝ) : 0 ≤ cycleTimeRV b N P σ_sq K g :=
  Finset.sum_nonneg fun k _ ↦ Set.indicator_apply_nonneg fun _ ↦ hN k k.isLt

/-- Integrability of `cycleTimeRV` under i.i.d. unit-rate exponential channel gains. -/
theorem integrable_cycleTimeRV (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) :
    Integrable (cycleTimeRV b N P σ_sq K) (Measure.pi (fun _ : Fin K ↦ expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold cycleTimeRV
  exact integrable_finsetSum Finset.univ fun k _ ↦
    (integrable_const (N k)).indicator (measurableSet_roundTransmittedEvent b N P σ_sq K k)

/-- Expectation of `cycleTimeRV` under i.i.d. unit-rate exponential channel gains equals
`expectedTime N (pOut b N P σ_sq) K`. -/
theorem integral_cycleTimeRV (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) :
    ∫ g, cycleTimeRV b N P σ_sq K g ∂(Measure.pi (fun _ : Fin K ↦ expMeasure 1)) =
      expectedTime N (pOut b N P σ_sq) K := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold cycleTimeRV
  rw [integral_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
      (integrable_const (N k)).indicator (measurableSet_roundTransmittedEvent b N P σ_sq K k),
    expectedTime_def, ← Fin.sum_univ_eq_sum_range (fun k ↦ N k * pOut b N P σ_sq k) K]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_indicator (measurableSet_roundTransmittedEvent b N P σ_sq K k), setIntegral_const,
    smul_eq_mul, mul_comm, measureReal_roundTransmittedEvent]

/-- Per-cycle total consumed energy random variable on `Fin K → ℝ`. -/
def cycleEnergyRV (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (g : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (roundTransmittedEvent b N P σ_sq K k).indicator (fun _ ↦ N k * P k) g
/-- Definitional expansion of `cycleEnergyRV`. -/
theorem cycleEnergyRV_def (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (g : Fin K → ℝ) :
    cycleEnergyRV b N P σ_sq K g =
      ∑ k : Fin K, (roundTransmittedEvent b N P σ_sq K k).indicator (fun _ ↦ N k * P k) g := by
  rfl
/-- Measurability of `cycleEnergyRV`. -/
@[fun_prop] theorem measurable_cycleEnergyRV (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) :
    Measurable (cycleEnergyRV b N P σ_sq K) :=
  Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.indicator (measurableSet_roundTransmittedEvent b N P σ_sq K k)
/-- Non-negativity of `cycleEnergyRV` for non-negative blocklengths and transmit powers. -/
theorem cycleEnergyRV_nonneg (b : ℕ → ℝ) {N P : ℕ → ℝ} (σ_sq : ℝ) {K : ℕ}
    (hN : ∀ k < K, 0 ≤ N k) (hP : ∀ k < K, 0 ≤ P k) (g : Fin K → ℝ) :
    0 ≤ cycleEnergyRV b N P σ_sq K g :=
  Finset.sum_nonneg fun k _ ↦
    Set.indicator_apply_nonneg fun _ ↦ mul_nonneg (hN k k.isLt) (hP k k.isLt)

/-- Integrability of `cycleEnergyRV` under i.i.d. unit-rate exponential channel gains. -/
theorem integrable_cycleEnergyRV (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) :
    Integrable (cycleEnergyRV b N P σ_sq K) (Measure.pi (fun _ : Fin K ↦ expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold cycleEnergyRV
  exact integrable_finsetSum Finset.univ fun k _ ↦
    (integrable_const (N k * P k)).indicator (measurableSet_roundTransmittedEvent b N P σ_sq K k)

/-- Expectation of `cycleEnergyRV` under i.i.d. unit-rate exponential channel gains equals
`expectedEnergy N P (pOut b N P σ_sq) K`. -/
theorem integral_cycleEnergyRV (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) :
    ∫ g, cycleEnergyRV b N P σ_sq K g ∂(Measure.pi (fun _ : Fin K ↦ expMeasure 1)) =
      expectedEnergy N P (pOut b N P σ_sq) K := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold cycleEnergyRV
  rw [integral_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
      (integrable_const (N k * P k)).indicator (measurableSet_roundTransmittedEvent b N P σ_sq K k),
    expectedEnergy_def, ← Fin.sum_univ_eq_sum_range (fun k ↦ N k * P k * pOut b N P σ_sq k) K]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_indicator (measurableSet_roundTransmittedEvent b N P σ_sq K k), setIntegral_const,
    smul_eq_mul, mul_comm, measureReal_roundTransmittedEvent]

/-- Per-cycle successfully decoded information bits (reward) random variable on `Fin K → ℝ`. -/
def cycleRewardRV (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (g : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K,
    (roundTransmittedEvent b N P σ_sq K k \ outageEvent b N P σ_sq K).indicator (fun _ ↦ b k) g
/-- Definitional expansion of `cycleRewardRV`. -/
theorem cycleRewardRV_def (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (g : Fin K → ℝ) :
    cycleRewardRV b N P σ_sq K g =
      ∑ k : Fin K,
        (roundTransmittedEvent b N P σ_sq K k \ outageEvent b N P σ_sq K).indicator
          (fun _ ↦ b k) g := by rfl
/-- Measurability of `cycleRewardRV`. -/
@[fun_prop] theorem measurable_cycleRewardRV (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) :
    Measurable (cycleRewardRV b N P σ_sq K) :=
  Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.indicator
      ((measurableSet_roundTransmittedEvent b N P σ_sq K k).diff
        (measurableSet_outageEvent b N P σ_sq K))
/-- Non-negativity of `cycleRewardRV` for non-negative per-round bit counts. -/
theorem cycleRewardRV_nonneg {b : ℕ → ℝ} (N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ}
    (hb : ∀ l < K, 0 ≤ b l) (g : Fin K → ℝ) : 0 ≤ cycleRewardRV b N P σ_sq K g :=
  Finset.sum_nonneg fun k _ ↦ Set.indicator_apply_nonneg fun _ ↦ hb k k.isLt

/-- Integrability of `cycleRewardRV` under i.i.d. unit-rate exponential channel gains. -/
theorem integrable_cycleRewardRV (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) :
    Integrable (cycleRewardRV b N P σ_sq K) (Measure.pi (fun _ : Fin K ↦ expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold cycleRewardRV
  exact integrable_finsetSum Finset.univ fun k _ ↦ (integrable_const (b k)).indicator
    ((measurableSet_roundTransmittedEvent b N P σ_sq K k).diff
      (measurableSet_outageEvent b N P σ_sq K))

/-- Expectation of `cycleRewardRV` under i.i.d. unit-rate exponential channel gains equals
`expectedReward b (pOut b N P σ_sq) K`. -/
theorem integral_cycleRewardRV (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) :
    ∫ g, cycleRewardRV b N P σ_sq K g ∂(Measure.pi (fun _ : Fin K ↦ expMeasure 1)) =
      expectedReward b (pOut b N P σ_sq) K := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold cycleRewardRV
  rw [integral_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
      (integrable_const (b k)).indicator ((measurableSet_roundTransmittedEvent b N P σ_sq K k).diff
        (measurableSet_outageEvent b N P σ_sq K)),
    expectedReward_def,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ b k * (pOut b N P σ_sq k - pOut b N P σ_sq K)) K]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmeas : MeasurableSet (roundTransmittedEvent b N P σ_sq K k \ outageEvent b N P σ_sq K) :=
    (measurableSet_roundTransmittedEvent b N P σ_sq K k).diff
      (measurableSet_outageEvent b N P σ_sq K)
  rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_comm,
    measureReal_sdiff (outageEvent_subset_roundTransmittedEvent b N P σ_sq K k)
      (measurableSet_outageEvent b N P σ_sq K) (measure_ne_top _ _),
    measureReal_roundTransmittedEvent, ← pOut_def]

/-- When all `K` rounds end in outage (`g ∈ outageEvent b N P σ_sq K`), zero bits are decoded. -/
theorem cycleRewardRV_eq_zero_of_mem_outageEvent {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    {g : Fin K → ℝ} (hg : g ∈ outageEvent b N P σ_sq K) : cycleRewardRV b N P σ_sq K g = 0 := by
  rw [cycleRewardRV_def]; refine Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem ?_ _
  intro h; exact h.2 hg

/-- If non-negative channel gains `g` first meet the accumulated-bit threshold at round `κ : Fin K`,
then `cycleRewardRV` equals `accumBits b ((κ : ℕ) + 1)` and the sum of transmitted per-round mutual
informations equals the prefix mutual information through `κ`. -/
theorem cycleRewardRV_eq_accumBits_of_stopsAt {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    {g : Fin K → ℝ} (hg : ∀ l : Fin K, 0 ≤ g l) (κ : Fin K)
    (hbefore : ∀ m < (κ : ℕ),
      (∑ l : Fin K, if (l : ℕ) ≤ m then roundMutualInfo (N l) (roundSNR (P l) σ_sq (g l)) else 0) <
        accumBits b (m + 1))
    (hat : accumBits b ((κ : ℕ) + 1) ≤ ∑ l : Fin K,
      if (l : ℕ) ≤ (κ : ℕ) then roundMutualInfo (N l) (roundSNR (P l) σ_sq (g l)) else 0) :
    cycleRewardRV b N P σ_sq K g = accumBits b ((κ : ℕ) + 1) ∧
      (∑ k : Fin K, (roundTransmittedEvent b N P σ_sq K k).indicator
        (fun g' ↦ roundMutualInfo (N k) (roundSNR (P k) σ_sq (g' k))) g) = ∑ l : Fin K,
          if (l : ℕ) ≤ (κ : ℕ) then roundMutualInfo (N l) (roundSNR (P l) σ_sq (g l)) else 0 := by
  have hg_nout : g ∉ outageEvent b N P σ_sq K := by
    intro hout; rw [mem_outageEvent_iff] at hout; exact not_lt_of_ge hat (hout.2 κ)
  have hmem : ∀ k : Fin K, g ∈ roundTransmittedEvent b N P σ_sq K k ↔ (k : ℕ) ≤ (κ : ℕ) := by
    intro k; rw [mem_roundTransmittedEvent_iff_prefixSums]
    refine ⟨fun ⟨_, hm⟩ ↦ ?_, fun hk ↦
      ⟨fun l ↦ hg ⟨l, l.isLt.trans k.isLt⟩, fun m ↦ hbefore m (m.isLt.trans_le hk)⟩⟩
    by_contra! hk; exact not_lt_of_ge hat (hm ⟨κ, hk⟩)
  constructor
  · rw [cycleRewardRV_def, ← sum_fin_ite_le_eq_accumBits b κ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : (k : ℕ) ≤ (κ : ℕ)
    · have hmem_sdiff : g ∈ roundTransmittedEvent b N P σ_sq K k \ outageEvent b N P σ_sq K :=
        ⟨(hmem k).mpr hk, hg_nout⟩
      rw [Set.indicator_of_mem hmem_sdiff, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    · have hnot_sdiff : g ∉ roundTransmittedEvent b N P σ_sq K k \ outageEvent b N P σ_sq K :=
        fun h ↦ hk ((hmem k).mp h.1)
      rw [Set.indicator_of_notMem hnot_sdiff, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : (k : ℕ) ≤ (κ : ℕ)
    · rw [Set.indicator_of_mem ((hmem k).mpr hk), ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    · rw [Set.indicator_of_notMem (mt (hmem k).mp hk), ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

/-- Pointwise upper bound dominating `cycleRewardRV` by the sum of mutual informations accumulated
across all rounds actually transmitted in the HARQ cycle. -/
theorem cycleRewardRV_le_stoppedMutualInfo {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    (hN : ∀ l < K, 0 ≤ N l) (hP : ∀ l < K, 0 ≤ P l) (hσ : 0 ≤ σ_sq)
    {g : Fin K → ℝ} (hg : ∀ l : Fin K, 0 ≤ g l) :
    cycleRewardRV b N P σ_sq K g ≤ ∑ k : Fin K, (roundTransmittedEvent b N P σ_sq K k).indicator
      (fun g' ↦ roundMutualInfo (N k) (roundSNR (P k) σ_sq (g' k))) g := by
  classical
  by_cases hout : g ∈ outageEvent b N P σ_sq K
  · rw [cycleRewardRV_eq_zero_of_mem_outageEvent hout]
    exact Finset.sum_nonneg fun k _ ↦ Set.indicator_apply_nonneg fun _ ↦
      roundMutualInfo_nonneg (hN k k.isLt) (roundSNR_nonneg (hP k k.isLt) hσ (hg k))
  · have hex : ∃ m : Fin K, accumBits b ((m : ℕ) + 1) ≤ ∑ l : Fin K,
        if (l : ℕ) ≤ (m : ℕ) then roundMutualInfo (N l) (roundSNR (P l) σ_sq (g l)) else 0 := by
      by_contra! hall; exact hout ((mem_outageEvent_iff b N P σ_sq K g).mpr ⟨hg, hall⟩)
    obtain ⟨m₀, hm₀⟩ := hex
    let S : Finset (Fin K) := Finset.univ.filter fun m : Fin K ↦ accumBits b ((m : ℕ) + 1) ≤
      ∑ l : Fin K,
        if (l : ℕ) ≤ (m : ℕ) then roundMutualInfo (N l) (roundSNR (P l) σ_sq (g l)) else 0
    have hS_ne : S.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀⟩⟩
    let κ : Fin K := S.min' hS_ne
    have hat : accumBits b ((κ : ℕ) + 1) ≤ ∑ l : Fin K,
        if (l : ℕ) ≤ (κ : ℕ) then roundMutualInfo (N l) (roundSNR (P l) σ_sq (g l)) else 0 :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hbefore : ∀ m < (κ : ℕ), (∑ l : Fin K,
        if (l : ℕ) ≤ m then roundMutualInfo (N l) (roundSNR (P l) σ_sq (g l)) else 0) <
        accumBits b (m + 1) := by
      intro m hm
      have hm'_notMem : (⟨m, hm.trans κ.isLt⟩ : Fin K) ∉ S :=
        fun hm'S ↦ not_le_of_gt hm (Finset.min'_le S _ hm'S)
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hm'_notMem
    obtain ⟨hrew, hinfo⟩ := cycleRewardRV_eq_accumBits_of_stopsAt hg κ hbefore hat
    rw [hrew, hinfo]; exact hat

/-! ### Renewal-Reward Long-Term Average Throughput and Energy Efficiency Limit Theorems -/

private theorem tendsto_slotRatio_eq_spectralEfficiency {R T b N p_out : ℕ → ℝ} {K : ℕ}
    (hR : Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, R j) / (m : ℝ)) atTop
      (𝓝 (expectedReward b p_out K)))
    (hT : Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, T j) / (m : ℝ)) atTop
      (𝓝 (expectedTime N p_out K)))
    (hT_ne : expectedTime N p_out K ≠ 0) :
    Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, R j) / (∑ j ∈ Finset.range m, T j)) atTop
      (𝓝 (spectralEfficiency b N p_out K)) := by
  refine (hR.div hT hT_ne).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hm.ne') _ _

private theorem tendsto_slotEnergyRatio_eq_energyEfficiency {R E b N P p_out : ℕ → ℝ} {K : ℕ}
    (hR : Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, R j) / (m : ℝ)) atTop
      (𝓝 (expectedReward b p_out K)))
    (hE : Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, E j) / (m : ℝ)) atTop
      (𝓝 (expectedEnergy N P p_out K)))
    (hE_ne : expectedEnergy N P p_out K ≠ 0) :
    Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, R j) / (∑ j ∈ Finset.range m, E j)) atTop
      (𝓝 (energyEfficiency b N P p_out K)) := by
  refine (hR.div hE hE_ne).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hm.ne') _ _

private theorem ae_tendsto_iid_comp_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}
    {G : ℕ → Ω → (Fin K → ℝ)} (hG_indep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) G))
    (hG_ident : ∀ i, IdentDistrib (G i) id μ (Measure.pi (fun _ : Fin K ↦ expMeasure 1)))
    {φ : (Fin K → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : Integrable φ (Measure.pi (fun _ : Fin K ↦ expMeasure 1))) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, φ (G j ω)) / (m : ℝ)) atTop
      (𝓝 (∫ g, φ g ∂(Measure.pi (fun _ : Fin K ↦ expMeasure 1)))) := by
  let X : ℕ → Ω → ℝ := fun j ↦ φ ∘ G j
  have hX0_id : IdentDistrib (X 0) φ μ (Measure.pi (fun _ : Fin K ↦ expMeasure 1)) :=
    (hG_ident 0).comp hφ_meas
  have hX0_int : Integrable (X 0) μ := hX0_id.symm.integrable_snd hφ_int
  have hX_indep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) X) :=
    fun _ _ hij ↦ (hG_indep hij).comp hφ_meas hφ_meas
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ :=
    fun i ↦ ((hG_ident i).trans (hG_ident 0).symm).comp hφ_meas
  have hslln := ProbabilityTheory.strong_law_ae X hX0_int hX_indep hX_ident
  rw [hX0_id.integral_eq] at hslln
  filter_upwards [hslln] with ω hω
  exact hω.congr fun m ↦ by simp only [X, Function.comp_apply, smul_eq_mul, inv_mul_eq_div]

/-- Almost-sure strong-law renewal-reward limit theorem for VL-XP-HARQ throughput over pairwise
independent HARQ cycles with i.i.d. unit-rate exponential channel gains. -/
theorem ae_tendsto_iid_cycleRatio_spectralEfficiency
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    {G : ℕ → Ω → (Fin K → ℝ)} (hG_indep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) G))
    (hG_ident : ∀ i, IdentDistrib (G i) id μ (Measure.pi (fun _ : Fin K ↦ expMeasure 1)))
    (hT_ne : expectedTime N (pOut b N P σ_sq) K ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, cycleRewardRV b N P σ_sq K (G j ω)) /
      (∑ j ∈ Finset.range m, cycleTimeRV b N P σ_sq K (G j ω)))
      atTop (𝓝 (spectralEfficiency b N (pOut b N P σ_sq) K)) := by
  have hR := ae_tendsto_iid_comp_avg hG_indep hG_ident
    (measurable_cycleRewardRV b N P σ_sq K) (integrable_cycleRewardRV b N P σ_sq K)
  rw [integral_cycleRewardRV] at hR
  have hT := ae_tendsto_iid_comp_avg hG_indep hG_ident
    (measurable_cycleTimeRV b N P σ_sq K) (integrable_cycleTimeRV b N P σ_sq K)
  rw [integral_cycleTimeRV] at hT
  filter_upwards [hR, hT] with ω hRω hTω
  exact tendsto_slotRatio_eq_spectralEfficiency hRω hTω hT_ne

/-- Almost-sure strong-law renewal-reward limit theorem for VL-XP-HARQ energy efficiency over
pairwise independent HARQ cycles with i.i.d. unit-rate exponential channel gains. -/
theorem ae_tendsto_iid_cycleEnergyRatio_energyEfficiency
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    {G : ℕ → Ω → (Fin K → ℝ)} (hG_indep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) G))
    (hG_ident : ∀ i, IdentDistrib (G i) id μ (Measure.pi (fun _ : Fin K ↦ expMeasure 1)))
    (hE_ne : expectedEnergy N P (pOut b N P σ_sq) K ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, cycleRewardRV b N P σ_sq K (G j ω)) /
      (∑ j ∈ Finset.range m, cycleEnergyRV b N P σ_sq K (G j ω)))
      atTop (𝓝 (energyEfficiency b N P (pOut b N P σ_sq) K)) := by
  have hR := ae_tendsto_iid_comp_avg hG_indep hG_ident
    (measurable_cycleRewardRV b N P σ_sq K) (integrable_cycleRewardRV b N P σ_sq K)
  rw [integral_cycleRewardRV] at hR
  have hE := ae_tendsto_iid_comp_avg hG_indep hG_ident
    (measurable_cycleEnergyRV b N P σ_sq K) (integrable_cycleEnergyRV b N P σ_sq K)
  rw [integral_cycleEnergyRV] at hE
  filter_upwards [hR, hE] with ω hRω hEω
  exact tendsto_slotEnergyRatio_eq_energyEfficiency hRω hEω hE_ne

private theorem cycleTimeRV_eq_sum_range_cycleRoundsRV
    (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (g : Fin K → ℝ) :
    cycleTimeRV b N P σ_sq K g = ∑ k ∈ Finset.range (cycleRoundsRV b N P σ_sq K g), N k := by
  classical
  have hle : cycleRoundsRV b N P σ_sq K g ≤ K := by
    rcases eq_zero_or_pos K with rfl | hK
    · simp [cycleRoundsRV_def]
    · exact (cycleRoundsRV_bounds b N P σ_sq hK g).2
  rw [cycleTimeRV_def]
  have hfilter : (∑ k : Fin K, (roundTransmittedEvent b N P σ_sq K k).indicator (fun _ ↦ N k) g) =
      ∑ k ∈ (Finset.univ : Finset (Fin K)).filter
        (fun (k : Fin K) ↦ (k : ℕ) < cycleRoundsRV b N P σ_sq K g), N k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : g ∈ roundTransmittedEvent b N P σ_sq K k
    · rw [Set.indicator_of_mem hk,
        ite_eq_left ((mem_roundTransmittedEvent_iff_lt_cycleRoundsRV b N P σ_sq K k g).mp hk)]
    · rw [Set.indicator_of_notMem hk,
        ite_eq_right (mt (mem_roundTransmittedEvent_iff_lt_cycleRoundsRV b N P σ_sq K k g).mpr hk)]
  rw [hfilter]
  exact Finset.sum_bij (fun (k : Fin K) _ ↦ (k : ℕ))
    (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hle⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem cycleEnergyRV_eq_sum_range_cycleRoundsRV
    (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) (g : Fin K → ℝ) :
    cycleEnergyRV b N P σ_sq K g =
      ∑ k ∈ Finset.range (cycleRoundsRV b N P σ_sq K g), N k * P k := by
  classical
  have hle : cycleRoundsRV b N P σ_sq K g ≤ K := by
    rcases eq_zero_or_pos K with rfl | hK
    · simp [cycleRoundsRV_def]
    · exact (cycleRoundsRV_bounds b N P σ_sq hK g).2
  rw [cycleEnergyRV_def]
  have hfilter :
      (∑ k : Fin K, (roundTransmittedEvent b N P σ_sq K k).indicator (fun _ ↦ N k * P k) g) =
        ∑ k ∈ (Finset.univ : Finset (Fin K)).filter
          (fun (k : Fin K) ↦ (k : ℕ) < cycleRoundsRV b N P σ_sq K g), N k * P k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : g ∈ roundTransmittedEvent b N P σ_sq K k
    · rw [Set.indicator_of_mem hk,
        ite_eq_left ((mem_roundTransmittedEvent_iff_lt_cycleRoundsRV b N P σ_sq K k g).mp hk)]
    · rw [Set.indicator_of_notMem hk,
        ite_eq_right (mt (mem_roundTransmittedEvent_iff_lt_cycleRoundsRV b N P σ_sq K k g).mpr hk)]
  rw [hfilter]
  exact Finset.sum_bij (fun (k : Fin K) _ ↦ (k : ℕ))
    (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hle⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Recursive slot-to-(cycle, round) cursor `(m(t), r(t))` mapping HARQ slot index `t : ℕ` to its
active cycle index `m(t)` and within-cycle round index `r(t) < len(m(t))`. -/
def slotCursor (len : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
    let p := slotCursor len t
    if p.2 + 1 < len p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

private theorem slotCursor_spec {len : ℕ → ℕ} (hlen : ∀ m, 1 ≤ len m) (t : ℕ) :
    (slotCursor len t).2 < len (slotCursor len t).1 ∧
      (∑ j ∈ Finset.range (slotCursor len t).1, len j) + (slotCursor len t).2 = t := by
  induction t with
  | zero => exact ⟨hlen 0, by simp [slotCursor]⟩
  | succ t ih =>
    dsimp only [slotCursor]
    split_ifs with hlt
    · exact ⟨hlt, by dsimp only; omega⟩
    · have heq : (slotCursor len t).2 + 1 = len (slotCursor len t).1 := by omega
      refine ⟨hlen _, ?_⟩
      dsimp only
      rw [Finset.sum_range_succ, add_zero, ← heq]; omega

private theorem sum_slot_delivered_eq {len : ℕ → ℕ} (R : ℕ → ℝ) (t : ℕ) :
    (∑ s ∈ Finset.range t,
      if (slotCursor len s).2 + 1 < len (slotCursor len s).1 then 0 else R (slotCursor len s).1) =
      ∑ j ∈ Finset.range (slotCursor len t).1, R j := by
  induction t with
  | zero => simp [slotCursor]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]; simp only [slotCursor]
    split_ifs <;> simp [Finset.sum_range_succ]

private theorem sum_slot_cost_eq {len : ℕ → ℕ} (hlen : ∀ m, 1 ≤ len m) (w : ℕ → ℝ) (t : ℕ) :
    (∑ s ∈ Finset.range t, w (slotCursor len s).2) =
      (∑ j ∈ Finset.range (slotCursor len t).1, ∑ u ∈ Finset.range (len j), w u) +
        ∑ u ∈ Finset.range (slotCursor len t).2, w u := by
  induction t with
  | zero => simp [slotCursor]
  | succ t ih =>
    have hlt_cur := (slotCursor_spec hlen t).1
    rw [Finset.sum_range_succ, ih]; simp only [slotCursor]
    split_ifs with hlt
    · rw [Finset.sum_range_succ]; ring
    · have heq : (slotCursor len t).2 + 1 = len (slotCursor len t).1 := by omega
      rw [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, ← heq, Finset.sum_range_succ]
      ring

private theorem tendsto_slotCursor_fst_atTop {len : ℕ → ℕ} {K : ℕ}
    (hlen1 : ∀ m, 1 ≤ len m) (hlenK : ∀ m, len m ≤ K) :
    Tendsto (fun t ↦ (slotCursor len t).1) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨M * K, fun t ht ↦ ?_⟩
  obtain ⟨hr, hsum⟩ := slotCursor_spec hlen1 t
  by_contra hlt
  have hm_lt : (slotCursor len t).1 < M := Nat.lt_of_not_ge hlt
  have hsum_le : (∑ j ∈ Finset.range (slotCursor len t).1, len j) ≤
      (slotCursor len t).1 * K := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.range (slotCursor len t).1) ↦ hlenK j
  have hr_lt : (slotCursor len t).2 < K := hr.trans_le (hlenK _)
  have hmul_le : ((slotCursor len t).1 + 1) * K ≤ M * K :=
    Nat.mul_le_mul_right K (Nat.succ_le_of_lt hm_lt)
  have : t < ((slotCursor len t).1 + 1) * K := by
    calc t = (∑ j ∈ Finset.range (slotCursor len t).1, len j) + (slotCursor len t).2 := hsum.symm
      _ < (slotCursor len t).1 * K + K := Nat.add_lt_add_of_le_of_lt hsum_le hr_lt
      _ = ((slotCursor len t).1 + 1) * K := by ring
  omega

private theorem tendsto_slot_sandwiched_ratio {len : ℕ → ℕ} {R C : ℕ → ℝ} {K : ℕ}
    {μR μC : ℝ} (hlen1 : ∀ m, 1 ≤ len m) (hlenK : ∀ m, len m ≤ K)
    (hR_nonneg : ∀ m, 0 ≤ R m) (hC_pos : 0 < μC)
    (hR : Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, R j) / (m : ℝ)) atTop (𝓝 μR))
    (hC : Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, C j) / (m : ℝ)) atTop (𝓝 μC))
    {S_rew S_cost : ℕ → ℝ}
    (hrew_eq : ∀ t, S_rew t = ∑ j ∈ Finset.range (slotCursor len t).1, R j)
    (hcost_bounds : ∀ t, (∑ j ∈ Finset.range (slotCursor len t).1, C j) ≤ S_cost t ∧
      S_cost t ≤ ∑ j ∈ Finset.range ((slotCursor len t).1 + 1), C j) :
    Tendsto (fun t ↦ S_rew t / S_cost t) atTop (𝓝 (μR / μC)) := by
  have hm_top := tendsto_slotCursor_fst_atTop hlen1 hlenK
  have h_upper_seq : Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, R j) /
      (∑ j ∈ Finset.range m, C j)) atTop (𝓝 (μR / μC)) := by
    refine (hR.div hC hC_pos.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hm.ne') _ _
  have h_succ_div : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 + 1 / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast; field_simp [hm0]
  have hC_succ : Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range (m + 1), C j) / (m : ℝ))
      atTop (𝓝 μC) := by
    have hmul := (hC.comp (tendsto_add_atTop_nat 1)).mul h_succ_div
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m _
    dsimp only [Function.comp_def]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm1]
  have h_lower_seq : Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, R j) /
      (∑ j ∈ Finset.range (m + 1), C j)) atTop (𝓝 (μR / μC)) := by
    refine (hR.div hC_succ hC_pos.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hm.ne') _ _
  have hC_ev_pos : ∀ᶠ m in atTop, 0 < ∑ j ∈ Finset.range m, C j := by
    filter_upwards [eventually_gt_atTop 0, hC.eventually (lt_mem_nhds hC_pos)] with m hm hCm
    have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
    exact (div_pos_iff_of_pos_right hm_pos).mp hCm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h_lower_seq.comp hm_top) (h_upper_seq.comp hm_top) ?_ ?_
  · filter_upwards [hm_top.eventually hC_ev_pos] with t hCt_pos
    dsimp only [Function.comp_def]
    have hR_sum_nonneg : 0 ≤ ∑ j ∈ Finset.range (slotCursor len t).1, R j :=
      Finset.sum_nonneg fun j _ ↦ hR_nonneg j
    have hSc_pos : 0 < S_cost t := hCt_pos.trans_le (hcost_bounds t).1
    rw [hrew_eq t]
    exact div_le_div_of_nonneg_left hR_sum_nonneg hSc_pos (hcost_bounds t).2
  · filter_upwards [hm_top.eventually hC_ev_pos] with t hCt_pos
    dsimp only [Function.comp_def]
    have hR_sum_nonneg : 0 ≤ ∑ j ∈ Finset.range (slotCursor len t).1, R j :=
      Finset.sum_nonneg fun j _ ↦ hR_nonneg j
    rw [hrew_eq t]
    exact div_le_div_of_nonneg_left hR_sum_nonneg hCt_pos (hcost_bounds t).1

/-- Information bits $b(t)$ successfully decoded at the end of HARQ slot `t` across recurrent
HARQ cycles `G : ℕ → Ω → (Fin K → ℝ)` (equal to the cycle reward on the final slot of a successful
cycle and `0` on intermediate or failed slots). -/
noncomputable def slotDeliveredBits {Ω : Type*} (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ)
    (G : ℕ → Ω → (Fin K → ℝ)) (ω : Ω) (t : ℕ) : ℝ :=
  let len : ℕ → ℕ := fun m ↦ cycleRoundsRV b N P σ_sq K (G m ω)
  let p := slotCursor len t
  if p.2 + 1 < len p.1 then 0 else cycleRewardRV b N P σ_sq K (G p.1 ω)

/-- Number of symbols $N(t)$ transmitted in HARQ slot `t` across recurrent HARQ cycles `G`. -/
noncomputable def slotSymbols {Ω : Type*} (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ)
    (G : ℕ → Ω → (Fin K → ℝ)) (ω : Ω) (t : ℕ) : ℝ :=
  N (slotCursor (fun m ↦ cycleRoundsRV b N P σ_sq K (G m ω)) t).2

/-- Energy $N(t) P(t)$ consumed in HARQ slot `t` across recurrent HARQ cycles `G`. -/
noncomputable def slotEnergy {Ω : Type*} (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ)
    (G : ℕ → Ω → (Fin K → ℝ)) (ω : Ω) (t : ℕ) : ℝ :=
  let r := (slotCursor (fun m ↦ cycleRoundsRV b N P σ_sq K (G m ω)) t).2
  N r * P r

/-- Slot-indexed almost-sure LTAT renewal-reward limit (`Eq. \eqref{eqn:LTAT_infinity0}`):
$\lim_{t \to \infty} (\sum_{s < t} b(s)) / (\sum_{s < t} N(s)) = \mathcal{T}_K$. -/
theorem ae_tendsto_iid_slotRatio_spectralEfficiency
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    (hK : 0 < K) (hb : ∀ l < K, 0 ≤ b l) (hN : ∀ l < K, 0 ≤ N l)
    {G : ℕ → Ω → (Fin K → ℝ)} (hG_indep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) G))
    (hG_ident : ∀ i, IdentDistrib (G i) id μ (Measure.pi (fun _ : Fin K ↦ expMeasure 1)))
    (hT_pos : 0 < expectedTime N (pOut b N P σ_sq) K) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦
      (∑ s ∈ Finset.range t, slotDeliveredBits b N P σ_sq K G ω s) /
        (∑ s ∈ Finset.range t, slotSymbols b N P σ_sq K G ω s))
      atTop (𝓝 (spectralEfficiency b N (pOut b N P σ_sq) K)) := by
  have hR := ae_tendsto_iid_comp_avg hG_indep hG_ident
    (measurable_cycleRewardRV b N P σ_sq K) (integrable_cycleRewardRV b N P σ_sq K)
  rw [integral_cycleRewardRV] at hR
  have hT := ae_tendsto_iid_comp_avg hG_indep hG_ident
    (measurable_cycleTimeRV b N P σ_sq K) (integrable_cycleTimeRV b N P σ_sq K)
  rw [integral_cycleTimeRV] at hT
  filter_upwards [hR, hT] with ω hRω hTω
  let len : ℕ → ℕ := fun m ↦ cycleRoundsRV b N P σ_sq K (G m ω)
  have hlen1 : ∀ m, 1 ≤ len m := fun m ↦ (cycleRoundsRV_bounds b N P σ_sq hK (G m ω)).1
  have hlenK : ∀ m, len m ≤ K := fun m ↦ (cycleRoundsRV_bounds b N P σ_sq hK (G m ω)).2
  rw [spectralEfficiency_def]
  refine tendsto_slot_sandwiched_ratio hlen1 hlenK
    (fun m ↦ cycleRewardRV_nonneg N P σ_sq hb (G m ω)) hT_pos hRω hTω
    (fun t ↦ sum_slot_delivered_eq (fun m ↦ cycleRewardRV b N P σ_sq K (G m ω)) t) (fun t ↦ ?_)
  have hcost := sum_slot_cost_eq hlen1 N t
  have hsum_eq : ∀ m, (∑ j ∈ Finset.range m, ∑ u ∈ Finset.range (len j), N u) =
      ∑ j ∈ Finset.range m, cycleTimeRV b N P σ_sq K (G j ω) := fun m ↦
    Finset.sum_congr rfl fun j _ ↦
      (cycleTimeRV_eq_sum_range_cycleRoundsRV b N P σ_sq K (G j ω)).symm
  have hr_lt := (slotCursor_spec hlen1 t).1
  have hrem_nonneg : 0 ≤ ∑ u ∈ Finset.range (slotCursor len t).2, N u :=
    Finset.sum_nonneg fun u hu ↦
      hN u (((Finset.mem_range.mp hu).trans hr_lt).trans_le (hlenK _))
  have hrem_le : (∑ u ∈ Finset.range (slotCursor len t).2, N u) ≤
      cycleTimeRV b N P σ_sq K (G (slotCursor len t).1 ω) := by
    rw [cycleTimeRV_eq_sum_range_cycleRoundsRV]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr_lt.le) fun u hu _ ↦
      hN u ((Finset.mem_range.mp hu).trans_le (hlenK _))
  change (∑ j ∈ Finset.range (slotCursor len t).1, cycleTimeRV b N P σ_sq K (G j ω)) ≤
      ∑ s ∈ Finset.range t, N (slotCursor len s).2 ∧
    (∑ s ∈ Finset.range t, N (slotCursor len s).2) ≤
      ∑ j ∈ Finset.range ((slotCursor len t).1 + 1), cycleTimeRV b N P σ_sq K (G j ω)
  rw [hcost, hsum_eq, Finset.sum_range_succ]
  exact ⟨by linarith, by linarith⟩

/-- Slot-indexed almost-sure energy-efficiency renewal-reward limit (`Eq. \eqref{eqn:EE}`):
$\lim_{t \to \infty} (\sum_{s < t} b(s)) / (\sum_{s < t} N(s) P(s)) = \eta_K$. -/
theorem ae_tendsto_iid_slotEnergyRatio_energyEfficiency
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    (hK : 0 < K) (hb : ∀ l < K, 0 ≤ b l) (hN : ∀ l < K, 0 ≤ N l) (hP : ∀ l < K, 0 ≤ P l)
    {G : ℕ → Ω → (Fin K → ℝ)} (hG_indep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) G))
    (hG_ident : ∀ i, IdentDistrib (G i) id μ (Measure.pi (fun _ : Fin K ↦ expMeasure 1)))
    (hE_pos : 0 < expectedEnergy N P (pOut b N P σ_sq) K) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦
      (∑ s ∈ Finset.range t, slotDeliveredBits b N P σ_sq K G ω s) /
        (∑ s ∈ Finset.range t, slotEnergy b N P σ_sq K G ω s))
      atTop (𝓝 (energyEfficiency b N P (pOut b N P σ_sq) K)) := by
  have hR := ae_tendsto_iid_comp_avg hG_indep hG_ident
    (measurable_cycleRewardRV b N P σ_sq K) (integrable_cycleRewardRV b N P σ_sq K)
  rw [integral_cycleRewardRV] at hR
  have hE := ae_tendsto_iid_comp_avg hG_indep hG_ident
    (measurable_cycleEnergyRV b N P σ_sq K) (integrable_cycleEnergyRV b N P σ_sq K)
  rw [integral_cycleEnergyRV] at hE
  filter_upwards [hR, hE] with ω hRω hEω
  let len : ℕ → ℕ := fun m ↦ cycleRoundsRV b N P σ_sq K (G m ω)
  have hlen1 : ∀ m, 1 ≤ len m := fun m ↦ (cycleRoundsRV_bounds b N P σ_sq hK (G m ω)).1
  have hlenK : ∀ m, len m ≤ K := fun m ↦ (cycleRoundsRV_bounds b N P σ_sq hK (G m ω)).2
  rw [energyEfficiency_def]
  refine tendsto_slot_sandwiched_ratio hlen1 hlenK
    (fun m ↦ cycleRewardRV_nonneg N P σ_sq hb (G m ω)) hE_pos hRω hEω
    (fun t ↦ sum_slot_delivered_eq (fun m ↦ cycleRewardRV b N P σ_sq K (G m ω)) t) (fun t ↦ ?_)
  have hcost := sum_slot_cost_eq hlen1 (fun r ↦ N r * P r) t
  have hsum_eq : ∀ m, (∑ j ∈ Finset.range m, ∑ u ∈ Finset.range (len j), N u * P u) =
      ∑ j ∈ Finset.range m, cycleEnergyRV b N P σ_sq K (G j ω) := fun m ↦
    Finset.sum_congr rfl fun j _ ↦
      (cycleEnergyRV_eq_sum_range_cycleRoundsRV b N P σ_sq K (G j ω)).symm
  have hr_lt := (slotCursor_spec hlen1 t).1
  have hNP_nonneg : ∀ u < K, 0 ≤ N u * P u := fun u hu ↦ mul_nonneg (hN u hu) (hP u hu)
  have hrem_nonneg : 0 ≤ ∑ u ∈ Finset.range (slotCursor len t).2, N u * P u :=
    Finset.sum_nonneg fun u hu ↦
      hNP_nonneg u (((Finset.mem_range.mp hu).trans hr_lt).trans_le (hlenK _))
  have hrem_le : (∑ u ∈ Finset.range (slotCursor len t).2, N u * P u) ≤
      cycleEnergyRV b N P σ_sq K (G (slotCursor len t).1 ω) := by
    rw [cycleEnergyRV_eq_sum_range_cycleRoundsRV]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr_lt.le) fun u hu _ ↦
      hNP_nonneg u ((Finset.mem_range.mp hu).trans_le (hlenK _))
  change (∑ j ∈ Finset.range (slotCursor len t).1, cycleEnergyRV b N P σ_sq K (G j ω)) ≤
      ∑ s ∈ Finset.range t, N (slotCursor len s).2 * P (slotCursor len s).2 ∧
    (∑ s ∈ Finset.range t, N (slotCursor len s).2 * P (slotCursor len s).2) ≤
      ∑ j ∈ Finset.range ((slotCursor len t).1 + 1), cycleEnergyRV b N P σ_sq K (G j ω)
  rw [hcost, hsum_eq, Finset.sum_range_succ]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2310_10964
