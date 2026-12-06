module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Shixiang Chen, Jingwei
   Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "FedLALR: Client-Specific Adaptive Learning Rates
   Achieve Linear Speedup for Non-IID Data", arXiv:2309.09719 (v1),
   https://arxiv.org/abs/2309.09719. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09719.Defs
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# FedLALR Logarithmic Schedule Asymptotics and Lambert-$W$ Communication Complexity

Formalizes the asymptotic dominance of the leading `1 / √(N ∑_{t=0}^{T-1} K_t)` convergence term
under logarithmic adaptive local-step schedules `K_t = O(log t)`, the fixed-interval iteration and
communication complexity bounds, and the discrete logarithmic sum lower bounds together with the
exact principal-branch Lambert-$W$ iteration and communication complexity formulas of Hao Sun,
Li Shen, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, and Dacheng Tao, *"FedLALR:
Client-Specific Adaptive Learning Rates Achieve Linear Speedup for Non-IID Data"*
(`arXiv:2309.09719v1`), under standard Lean axioms.

## Main declarations

- **Logarithmic adaptive schedule asymptotics**:
  `maxStepsBefore`, `maxStepsBefore_def`, `maxStepsBefore_zero`, `maxStepsBefore_succ`,
  `le_maxStepsBefore`, `maxStepsBefore_mono`, `maxStepsBefore_eq_last_of_mono`,
  `maxStepsBefore_const`, `le_cumSteps_of_pos`, `cumSteps_le_mul_maxStepsBefore`,
  `maxStepsBefore_isBigO_log`, `cumSteps_isBigO_mul_log`,
  `div_cumSteps_mul_pow_maxStepsBefore_isBigO`, `div_cumSteps_mul_pow_maxStepsBefore_isLittleO`,
  `rpow_three_halves_div_cumSteps_mul_pow_maxStepsBefore_isBigO`,
  `rpow_three_halves_div_cumSteps_mul_pow_maxStepsBefore_isLittleO`,
  `adaptive_bound_isBigO_inv_sqrt`, `adaptive_bound_eventually_le_inv_sqrt`,
  `const_bound_isBigO_inv_sqrt`, `const_bound_eventually_le_inv_sqrt`.
- **Fixed-interval iteration & communication complexity**:
  `fixedIntervalRounds`, `fixedIntervalRounds_def`, `fixed_interval_accuracy_of_ge`,
  `fixed_interval_comm_complexity_le`, `fixed_interval_comm_complexity_le_of_le`,
  `fixed_interval_comm_complexity_isBigO`.
- **Logarithmic schedule sum & Lambert-$W$ communication complexity**:
  `mul_log_sub_add_one_le_sum_Icc_log`, `half_mul_log_le_sum_Icc_log`,
  `inv_sqrt_mul_sum_Icc_log_isBigO`, `sum_Icc_log_le_cumSteps_succ`,
  `inv_sqrt_mul_cumSteps_succ_isBigO_mul_log`, `inv_sqrt_mul_cumSteps_le_sqrt8_mul_log`,
  `inv_sqrt_mul_cumSteps_isBigO_mul_log`, `adaptiveContinuousRounds`,
  `adaptiveContinuousRounds_def`, `one_lt_adaptiveContinuousRounds`,
  `lambertW_rate_eq_iff`, `lambertW_rate_le_iff`, `adaptive_comm_complexity_eq`,
  `adaptiveDiscreteRounds`, `adaptiveDiscreteRounds_def`, `adaptive_discrete_accuracy_of_ge`,
  `adaptive_discrete_comm_complexity_le`, `adaptive_discrete_comm_complexity_eventually_le`,
  `adaptive_discrete_comm_complexity_isBigO`.

## Source correspondence

- `4-Analysis.tex:63-66` (Remark 3): `fixedIntervalRounds`, `fixed_interval_accuracy_of_ge`,
  `fixed_interval_comm_complexity_le`, `fixed_interval_comm_complexity_isBigO`.
- `4-Analysis.tex:117-125`, `6-Appendix-3.tex:138-159`: `maxStepsBefore`,
  `maxStepsBefore_isBigO_log`,
  `cumSteps_isBigO_mul_log`, `div_cumSteps_mul_pow_maxStepsBefore_isBigO`,
  `rpow_three_halves_div_cumSteps_mul_pow_maxStepsBefore_isBigO`,
  `adaptive_bound_isBigO_inv_sqrt`, `const_bound_isBigO_inv_sqrt`.
- `4-Analysis.tex:127-133`, `6-Appendix-3.tex:414-423`:
  `mul_log_sub_add_one_le_sum_Icc_log`, `half_mul_log_le_sum_Icc_log`,
  `inv_sqrt_mul_sum_Icc_log_isBigO`, `inv_sqrt_mul_cumSteps_isBigO_mul_log`,
  `adaptiveContinuousRounds`, `lambertW_rate_eq_iff`, `lambertW_rate_le_iff`,
  `adaptive_comm_complexity_eq`, `adaptiveDiscreteRounds`, `adaptive_discrete_accuracy_of_ge`,
  `adaptive_discrete_comm_complexity_isBigO`.

## Formalization Notes

- In `6-Appendix-3.tex:141-158`, replacing arbitrary prior-round
  step counts `K_t` (`t < T`) by `K_{T-1}` assumes `Monotone K`; using `maxStepsBefore K T`
  handles general positive schedules `K_t = O(log t)` without assuming monotonicity, and reduces
  to `K (T - 1)` when `Monotone K` via `maxStepsBefore_eq_last_of_mono`.
-/

public section

namespace Papers.arxiv_2309_09719

open Asymptotics Filter
open scoped Topology

/-! ### 1. Asymptotic Dominance for Logarithmic Adaptive Schedules -/

/-- Maximum local step count `max_{0 ≤ t < T} K_t` over the first `T` communication rounds. -/
@[expose] def maxStepsBefore (K : ℕ → ℕ) (T : ℕ) : ℕ := (Finset.range T).sup K

/-- Definitional unfolding of `maxStepsBefore`. -/
theorem maxStepsBefore_def (K : ℕ → ℕ) (T : ℕ) :
    maxStepsBefore K T = (Finset.range T).sup K := rfl

/-- Base value `maxStepsBefore K 0 = 0`. -/
@[simp, grind =]
theorem maxStepsBefore_zero (K : ℕ → ℕ) : maxStepsBefore K 0 = 0 := by
  simp [maxStepsBefore]

/-- One-step recursion `maxStepsBefore K (T + 1) = maxStepsBefore K T ⊔ K T`. -/
@[simp, grind =]
theorem maxStepsBefore_succ (K : ℕ → ℕ) (T : ℕ) :
    maxStepsBefore K (T + 1) = maxStepsBefore K T ⊔ K T := by
  simp [maxStepsBefore, Finset.range_add_one, sup_comm]

/-- Every local interval length `K t` for `t < T` is bounded above by `maxStepsBefore K T`. -/
theorem le_maxStepsBefore {K : ℕ → ℕ} {T t : ℕ} (ht : t < T) :
    K t ≤ maxStepsBefore K T :=
  Finset.le_sup (f := K) (Finset.mem_range.mpr ht)

/-- Monotonicity of `maxStepsBefore K` in the round horizon `T`. -/
theorem maxStepsBefore_mono (K : ℕ → ℕ) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    maxStepsBefore K T₁ ≤ maxStepsBefore K T₂ :=
  Finset.sup_mono (Finset.range_mono hT)

/-- For a monotone schedule `K` and `0 < T`, `maxStepsBefore K T` equals the final step count
`K (T - 1)`. -/
theorem maxStepsBefore_eq_last_of_mono {K : ℕ → ℕ} (hmono : Monotone K) {T : ℕ} (hT : 0 < T) :
    maxStepsBefore K T = K (T - 1) := by
  refine le_antisymm ?_ (le_maxStepsBefore (by omega))
  exact Finset.sup_le fun t ht ↦ hmono (by rw [Finset.mem_range] at ht; omega)

/-- For a constant schedule `fun _ ↦ K₀` and `0 < T`, `maxStepsBefore` equals `K₀`. -/
theorem maxStepsBefore_const (K₀ : ℕ) {T : ℕ} (hT : 0 < T) :
    maxStepsBefore (fun _ ↦ K₀) T = K₀ :=
  maxStepsBefore_eq_last_of_mono monotone_const hT

/-- When every round performs at least one local step (`0 < K t`), the cumulative step count after
`T` rounds is at least `T`. -/
theorem le_cumSteps_of_pos {K : ℕ → ℕ} (hK : ∀ t, 0 < K t) (T : ℕ) :
    T ≤ cumSteps K T := by
  calc
    T = ∑ _t ∈ Finset.range T, 1 := by simp
    _ ≤ ∑ t ∈ Finset.range T, K t := Finset.sum_le_sum fun t _ ↦ hK t
    _ = cumSteps K T := rfl

/-- Cumulative local steps up to round `T` are bounded by `T * maxStepsBefore K T`. -/
theorem cumSteps_le_mul_maxStepsBefore (K : ℕ → ℕ) (T : ℕ) :
    cumSteps K T ≤ T * maxStepsBefore K T := by
  calc
    cumSteps K T = ∑ t ∈ Finset.range T, K t := rfl
    _ ≤ ∑ _t ∈ Finset.range T, maxStepsBefore K T :=
      Finset.sum_le_sum fun t ht ↦ le_maxStepsBefore (Finset.mem_range.mp ht)
    _ = T * maxStepsBefore K T := by simp

/-- If `K t = O(log t)` as `t → ∞`, then the running maximum `maxStepsBefore K T` also satisfies
`maxStepsBefore K T = O(log T)` as `T → ∞`. -/
theorem maxStepsBefore_isBigO_log {K : ℕ → ℕ}
    (hK_log : (fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ))) :
    (fun T : ℕ ↦ (maxStepsBefore K T : ℝ)) =O[Filter.atTop]
      (fun T : ℕ ↦ Real.log (T : ℝ)) := by
  obtain ⟨C, hC_pos, hC_ev⟩ := isBigO_iff'.mp hK_log
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hC_ev
  set T₀ : ℕ := max t₀ 3
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  set M : ℝ := (maxStepsBefore K T₀ : ℝ) / Real.log (3 : ℝ) + C
  refine isBigO_iff.mpr ⟨M, eventually_atTop.mpr ⟨T₀, fun T hT ↦ ?_⟩⟩
  have hT3 : 3 ≤ T := (le_max_right t₀ 3).trans hT
  have hT1_real : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hT3_real : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT3
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos hT1_real
  have hlog3_le : Real.log (3 : ℝ) ≤ Real.log (T : ℝ) := Real.log_le_log (by norm_num) hT3_real
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogT_pos.le]
  obtain ⟨t, ht_mem, ht_sup⟩ :=
    Finset.exists_mem_eq_sup (Finset.range T) (Finset.nonempty_range_iff.mpr (by omega)) K
  have ht_lt : t < T := Finset.mem_range.mp ht_mem
  rw [maxStepsBefore_def, ht_sup]
  by_cases ht_small : t < T₀
  · have hKt_le : (K t : ℝ) ≤ (maxStepsBefore K T₀ : ℝ) :=
      Nat.cast_le.mpr (le_maxStepsBefore ht_small)
    have hdiv_mul :
        (maxStepsBefore K T₀ : ℝ) ≤
          ((maxStepsBefore K T₀ : ℝ) / Real.log (3 : ℝ)) * Real.log (T : ℝ) := by
      calc
        (maxStepsBefore K T₀ : ℝ)
            = ((maxStepsBefore K T₀ : ℝ) / Real.log (3 : ℝ)) * Real.log (3 : ℝ) := by
          field_simp [hlog3.ne']
        _ ≤ ((maxStepsBefore K T₀ : ℝ) / Real.log (3 : ℝ)) * Real.log (T : ℝ) :=
          mul_le_mul_of_nonneg_left hlog3_le (div_nonneg (Nat.cast_nonneg _) hlog3.le)
    have hC_nonneg : 0 ≤ C * Real.log (T : ℝ) := mul_nonneg hC_pos.le hlogT_pos.le
    dsimp only [M]
    linarith
  · push Not at ht_small
    have ht_t₀ : t₀ ≤ t := (le_max_left t₀ 3).trans ht_small
    have ht3 : 3 ≤ t := (le_max_right t₀ 3).trans ht_small
    have ht1_real : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
    have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos ht1_real
    have hlogt_le : Real.log (t : ℝ) ≤ Real.log (T : ℝ) :=
      Real.log_le_log (by positivity) (Nat.cast_le.mpr ht_lt.le)
    have hKt : (K t : ℝ) ≤ C * Real.log (t : ℝ) := by
      have h := ht₀ t ht_t₀
      rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogt_pos.le] at h
    have hKt' : (K t : ℝ) ≤ C * Real.log (T : ℝ) :=
      hKt.trans (mul_le_mul_of_nonneg_left hlogt_le hC_pos.le)
    have hM0_nonneg :
        0 ≤ ((maxStepsBefore K T₀ : ℝ) / Real.log (3 : ℝ)) * Real.log (T : ℝ) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hlog3.le) hlogT_pos.le
    dsimp only [M]
    linarith

/-- If `K t = O(log t)` as `t → ∞`, then the cumulative step count satisfies
`cumSteps K T = O(T * log T)` as `T → ∞`. -/
theorem cumSteps_isBigO_mul_log {K : ℕ → ℕ}
    (hK_log : (fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ))) :
    (fun T : ℕ ↦ (cumSteps K T : ℝ)) =O[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ) * Real.log (T : ℝ)) := by
  have hdom :
      (fun T : ℕ ↦ (cumSteps K T : ℝ)) =O[Filter.atTop]
        (fun T : ℕ ↦ (T : ℝ) * (maxStepsBefore K T : ℝ)) := by
    refine isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun T ↦ ?_⟩
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact_mod_cast cumSteps_le_mul_maxStepsBefore K T
  exact hdom.trans ((isBigO_refl (fun T : ℕ ↦ (T : ℝ)) Filter.atTop).mul
    (maxStepsBefore_isBigO_log hK_log))

section LogarithmicDominance
variable {N : ℕ} {K : ℕ → ℕ}

/-- Under `0 < N`, `∀ t, 0 < K t`, and `K t = O(log t)`, every remainder term
`(maxStepsBefore K T)^p / cumSteps K T` is `O(1 / √(N * cumSteps K T))` as `T → ∞`. -/
theorem div_cumSteps_mul_pow_maxStepsBefore_isBigO (hN : 0 < N) (hK : ∀ t, 0 < K t)
    (hK_log : (fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ)))
    (p : ℕ) :
    (fun T : ℕ ↦ ((maxStepsBefore K T : ℝ) ^ p) / (cumSteps K T : ℝ)) =O[Filter.atTop]
      (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨C, hC_pos, hC_ev⟩ := isBigO_iff'.mp (maxStepsBefore_isBigO_log hK_log)
  have hlog_little :
      (fun T : ℕ ↦ Real.log (T : ℝ) ^ (p : ℝ)) =o[Filter.atTop]
        (fun T : ℕ ↦ (T : ℝ) ^ (1 / 2 : ℝ)) :=
    (isLittleO_log_rpow_rpow_atTop (p : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hlog_ev := hlog_little.bound zero_lt_one
  refine isBigO_iff.mpr ⟨C ^ p * Real.sqrt (N : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop 3, hC_ev, hlog_ev] with T hT3 hM hlog_le
  have hT1_real : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := zero_lt_one.trans hT1_real
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos hT1_real
  have hS_ge_T : (T : ℝ) ≤ (cumSteps K T : ℝ) := Nat.cast_le.mpr (le_cumSteps_of_pos hK T)
  have hS_pos : 0 < (cumSteps K T : ℝ) := hT_pos.trans_le hS_ge_T
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogT_pos.le] at hM
  rw [one_mul, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (pow_nonneg hlogT_pos.le p),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hlog_le
  have hpow_le : (maxStepsBefore K T : ℝ) ^ p ≤ C ^ p * Real.sqrt (cumSteps K T : ℝ) := by
    calc
      (maxStepsBefore K T : ℝ) ^ p ≤ (C * Real.log (T : ℝ)) ^ p :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hM p
      _ = C ^ p * Real.log (T : ℝ) ^ p := mul_pow C (Real.log (T : ℝ)) p
      _ ≤ C ^ p * Real.sqrt (T : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (pow_nonneg hC_pos.le p)
      _ ≤ C ^ p * Real.sqrt (cumSteps K T : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS_ge_T) (pow_nonneg hC_pos.le p)
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg _) p) hS_pos.le),
    Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))]
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsqrtS_pos : 0 < Real.sqrt (cumSteps K T : ℝ) := Real.sqrt_pos.mpr hS_pos
  calc
    (maxStepsBefore K T : ℝ) ^ p / (cumSteps K T : ℝ)
        ≤ (C ^ p * Real.sqrt (cumSteps K T : ℝ)) / (cumSteps K T : ℝ) :=
      div_le_div_of_nonneg_right hpow_le hS_pos.le
    _ = (C ^ p * Real.sqrt (N : ℝ)) * (1 / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ))) := by
      have hsqS : Real.sqrt (cumSteps K T : ℝ) ^ 2 = (cumSteps K T : ℝ) := Real.sq_sqrt hS_pos.le
      rw [Real.sqrt_mul hNpos.le]
      field_simp [hsqrtN_pos.ne', hsqrtS_pos.ne', hS_pos.ne']
      rw [hsqS]

/-- Under `0 < N`, `∀ t, 0 < K t`, and `K t = O(log t)`, every remainder term
`(N / cumSteps K T)^(3/2) * (maxStepsBefore K T)^p` is `O(1 / √(N * cumSteps K T))` as `T → ∞`. -/
theorem rpow_three_halves_div_cumSteps_mul_pow_maxStepsBefore_isBigO
    (hN : 0 < N) (hK : ∀ t, 0 < K t)
    (hK_log : (fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ)))
    (p : ℕ) :
    (fun T : ℕ ↦ ((N : ℝ) / (cumSteps K T : ℝ)) ^ (3 / 2 : ℝ) *
      ((maxStepsBefore K T : ℝ) ^ p)) =O[Filter.atTop]
      (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ))) := by
  have hdom :
      (fun T : ℕ ↦ ((N : ℝ) / (cumSteps K T : ℝ)) ^ (3 / 2 : ℝ) *
        ((maxStepsBefore K T : ℝ) ^ p)) =O[Filter.atTop]
        (fun T : ℕ ↦ (N : ℝ) ^ (3 / 2 : ℝ) *
          (((maxStepsBefore K T : ℝ) ^ p) / (cumSteps K T : ℝ))) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with T hT1
    have hS1 : (1 : ℝ) ≤ (cumSteps K T : ℝ) := by
      exact_mod_cast hT1.trans (le_cumSteps_of_pos hK T)
    have hS_pos : 0 < (cumSteps K T : ℝ) := zero_lt_one.trans_le hS1
    have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hS_rpow : (cumSteps K T : ℝ) ≤ (cumSteps K T : ℝ) ^ (3 / 2 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hdiv_le :
        ((N : ℝ) / (cumSteps K T : ℝ)) ^ (3 / 2 : ℝ) ≤
          (N : ℝ) ^ (3 / 2 : ℝ) / (cumSteps K T : ℝ) := by
      rw [Real.div_rpow hN_nonneg hS_pos.le]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hN_nonneg _) hS_pos hS_rpow
    rw [one_mul,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg hN_nonneg hS_pos.le) _)
        (pow_nonneg (Nat.cast_nonneg _) p)),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hN_nonneg _)
        (div_nonneg (pow_nonneg (Nat.cast_nonneg _) p) hS_pos.le))]
    exact (mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg (Nat.cast_nonneg _) p)).trans_eq
      (by ring)
  exact hdom.trans
    ((div_cumSteps_mul_pow_maxStepsBefore_isBigO hN hK hK_log p).const_mul_left
      ((N : ℝ) ^ (3 / 2 : ℝ)))

/-- Master asymptotic dominance lemma for logarithmic adaptive schedules: any eventually
nonnegative sequence `R` bounded above by the multi-term adaptive convergence bound is
`O(1 / √(N * cumSteps K T))` as `T → ∞`. -/
theorem adaptive_bound_isBigO_inv_sqrt (hN : 0 < N) (hK : ∀ t, 0 < K t)
    (hK_log : (fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ)))
    {R : ℕ → ℝ} {C₁ C₂₁ C₂₂ C₂₃ C₃₁ C₃₂ C₄₁ C₄₂ : ℝ}
    (hR_nonneg : ∀ᶠ T in Filter.atTop, 0 ≤ R T)
    (hR_le : ∀ᶠ T in Filter.atTop,
      R T ≤ C₁ / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ)) +
        ((N : ℝ) / (cumSteps K T : ℝ)) *
          (C₂₁ + C₂₂ * (maxStepsBefore K T : ℝ) ^ 2 + C₂₃ * (maxStepsBefore K T : ℝ) ^ 4) +
        (1 / (cumSteps K T : ℝ)) * (C₃₁ * (maxStepsBefore K T : ℝ) + C₃₂) +
        ((N : ℝ) / (cumSteps K T : ℝ)) ^ (3 / 2 : ℝ) *
          (C₄₁ + C₄₂ * (maxStepsBefore K T : ℝ))) :
    R =O[Filter.atTop] (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ))) := by
  let g : ℕ → ℝ := fun T ↦ 1 / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ))
  let U : ℕ → ℝ := fun T ↦
    C₁ * g T +
      ((N : ℝ) * C₂₁) * (((maxStepsBefore K T : ℝ) ^ 0) / (cumSteps K T : ℝ)) +
      ((N : ℝ) * C₂₂) * (((maxStepsBefore K T : ℝ) ^ 2) / (cumSteps K T : ℝ)) +
      ((N : ℝ) * C₂₃) * (((maxStepsBefore K T : ℝ) ^ 4) / (cumSteps K T : ℝ)) +
      C₃₁ * (((maxStepsBefore K T : ℝ) ^ 1) / (cumSteps K T : ℝ)) +
      C₃₂ * (((maxStepsBefore K T : ℝ) ^ 0) / (cumSteps K T : ℝ)) +
      C₄₁ * (((N : ℝ) / (cumSteps K T : ℝ)) ^ (3 / 2 : ℝ) * ((maxStepsBefore K T : ℝ) ^ 0)) +
      C₄₂ * (((N : ℝ) / (cumSteps K T : ℝ)) ^ (3 / 2 : ℝ) * ((maxStepsBefore K T : ℝ) ^ 1))
  have hRU : R =O[Filter.atTop] U := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [hR_nonneg, hR_le] with T hR0 hRT
    have hU_eq : U T =
        C₁ / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ)) +
          ((N : ℝ) / (cumSteps K T : ℝ)) *
            (C₂₁ + C₂₂ * (maxStepsBefore K T : ℝ) ^ 2 + C₂₃ * (maxStepsBefore K T : ℝ) ^ 4) +
          (1 / (cumSteps K T : ℝ)) * (C₃₁ * (maxStepsBefore K T : ℝ) + C₃₂) +
          ((N : ℝ) / (cumSteps K T : ℝ)) ^ (3 / 2 : ℝ) *
            (C₄₁ + C₄₂ * (maxStepsBefore K T : ℝ)) := by
      dsimp only [U, g]; ring
    rw [one_mul, Real.norm_of_nonneg hR0, Real.norm_eq_abs, hU_eq]
    exact hRT.trans (le_abs_self _)
  have h1 : (fun T ↦ C₁ * g T) =O[Filter.atTop] g :=
    (isBigO_refl g Filter.atTop).const_mul_left C₁
  have h21 := (div_cumSteps_mul_pow_maxStepsBefore_isBigO hN hK hK_log 0).const_mul_left
    ((N : ℝ) * C₂₁)
  have h22 := (div_cumSteps_mul_pow_maxStepsBefore_isBigO hN hK hK_log 2).const_mul_left
    ((N : ℝ) * C₂₂)
  have h23 := (div_cumSteps_mul_pow_maxStepsBefore_isBigO hN hK hK_log 4).const_mul_left
    ((N : ℝ) * C₂₃)
  have h31 := (div_cumSteps_mul_pow_maxStepsBefore_isBigO hN hK hK_log 1).const_mul_left C₃₁
  have h32 := (div_cumSteps_mul_pow_maxStepsBefore_isBigO hN hK hK_log 0).const_mul_left C₃₂
  have h41 :=
    (rpow_three_halves_div_cumSteps_mul_pow_maxStepsBefore_isBigO hN hK hK_log 0).const_mul_left
      C₄₁
  have h42 :=
    (rpow_three_halves_div_cumSteps_mul_pow_maxStepsBefore_isBigO hN hK hK_log 1).const_mul_left
      C₄₂
  have hUg : U =O[Filter.atTop] g :=
    ((((((h1.add h21).add h22).add h23).add h31).add h32).add h41).add h42
  exact hRU.trans hUg

/-- Under `0 < N`, `∀ t, 0 < K t`, and `K t = O(log t)`, every remainder term
`(maxStepsBefore K T)^p / cumSteps K T` is `o(1 / √(N * cumSteps K T))` as `T → ∞`. -/
theorem div_cumSteps_mul_pow_maxStepsBefore_isLittleO (hN : 0 < N) (hK : ∀ t, 0 < K t)
    (hK_log : (fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ)))
    (p : ℕ) :
    (fun T : ℕ ↦ ((maxStepsBefore K T : ℝ) ^ p) / (cumSteps K T : ℝ)) =o[Filter.atTop]
      (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨C, hC_pos, hC_ev⟩ := isBigO_iff'.mp (maxStepsBefore_isBigO_log hK_log)
  have hlog_little :
      (fun T : ℕ ↦ Real.log (T : ℝ) ^ (p : ℝ)) =o[Filter.atTop]
        (fun T : ℕ ↦ (T : ℝ) ^ (1 / 2 : ℝ)) :=
    (isLittleO_log_rpow_rpow_atTop (p : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop
  refine isLittleO_iff.mpr fun c hc ↦ ?_
  have hc' : 0 < c / (C ^ p * Real.sqrt (N : ℝ)) := by positivity
  filter_upwards [eventually_ge_atTop 3, hC_ev, hlog_little.bound hc'] with T hT3 hM hlog_le
  have hT1_real : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := zero_lt_one.trans hT1_real
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos hT1_real
  have hS_ge_T : (T : ℝ) ≤ (cumSteps K T : ℝ) := Nat.cast_le.mpr (le_cumSteps_of_pos hK T)
  have hS_pos : 0 < (cumSteps K T : ℝ) := hT_pos.trans_le hS_ge_T
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogT_pos.le] at hM
  rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (pow_nonneg hlogT_pos.le p),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hlog_le
  have hpow_le : (maxStepsBefore K T : ℝ) ^ p ≤ (c / Real.sqrt (N : ℝ)) * Real.sqrt (T : ℝ) := by
    calc
      (maxStepsBefore K T : ℝ) ^ p ≤ (C * Real.log (T : ℝ)) ^ p :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hM p
      _ = C ^ p * Real.log (T : ℝ) ^ p := mul_pow C (Real.log (T : ℝ)) p
      _ ≤ C ^ p * ((c / (C ^ p * Real.sqrt (N : ℝ))) * Real.sqrt (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (pow_nonneg hC_pos.le p)
      _ = (c / Real.sqrt (N : ℝ)) * Real.sqrt (T : ℝ) := by
        have hCp_ne : C ^ p ≠ 0 := pow_ne_zero p hC_pos.ne'
        have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
        field_simp [hCp_ne, hsqN_ne]
  have hpow_le' :
      (maxStepsBefore K T : ℝ) ^ p ≤ (c / Real.sqrt (N : ℝ)) * Real.sqrt (cumSteps K T : ℝ) :=
    hpow_le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS_ge_T) (by positivity))
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg _) p) hS_pos.le),
    Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))]
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsqrtS_pos : 0 < Real.sqrt (cumSteps K T : ℝ) := Real.sqrt_pos.mpr hS_pos
  calc
    (maxStepsBefore K T : ℝ) ^ p / (cumSteps K T : ℝ)
        ≤ ((c / Real.sqrt (N : ℝ)) * Real.sqrt (cumSteps K T : ℝ)) / (cumSteps K T : ℝ) :=
      div_le_div_of_nonneg_right hpow_le' hS_pos.le
    _ = c * (1 / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ))) := by
      have hsqS : Real.sqrt (cumSteps K T : ℝ) ^ 2 = (cumSteps K T : ℝ) := Real.sq_sqrt hS_pos.le
      rw [Real.sqrt_mul hNpos.le]
      field_simp [hsqrtN_pos.ne', hsqrtS_pos.ne', hS_pos.ne']
      rw [hsqS]

/-- Under `0 < N`, `∀ t, 0 < K t`, and `K t = O(log t)`, every remainder term
`(N / cumSteps K T)^(3/2) * (maxStepsBefore K T)^p` is `o(1 / √(N * cumSteps K T))`. -/
theorem rpow_three_halves_div_cumSteps_mul_pow_maxStepsBefore_isLittleO
    (hN : 0 < N) (hK : ∀ t, 0 < K t)
    (hK_log : (fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ)))
    (p : ℕ) :
    (fun T : ℕ ↦ ((N : ℝ) / (cumSteps K T : ℝ)) ^ (3 / 2 : ℝ) *
      ((maxStepsBefore K T : ℝ) ^ p)) =o[Filter.atTop]
      (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ))) := by
  have hdom :
      (fun T : ℕ ↦ ((N : ℝ) / (cumSteps K T : ℝ)) ^ (3 / 2 : ℝ) *
        ((maxStepsBefore K T : ℝ) ^ p)) =O[Filter.atTop]
        (fun T : ℕ ↦ (N : ℝ) ^ (3 / 2 : ℝ) *
          (((maxStepsBefore K T : ℝ) ^ p) / (cumSteps K T : ℝ))) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with T hT1
    have hS1 : (1 : ℝ) ≤ (cumSteps K T : ℝ) := by
      exact_mod_cast hT1.trans (le_cumSteps_of_pos hK T)
    have hS_pos : 0 < (cumSteps K T : ℝ) := zero_lt_one.trans_le hS1
    have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hS_rpow : (cumSteps K T : ℝ) ≤ (cumSteps K T : ℝ) ^ (3 / 2 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hdiv_le :
        ((N : ℝ) / (cumSteps K T : ℝ)) ^ (3 / 2 : ℝ) ≤
          (N : ℝ) ^ (3 / 2 : ℝ) / (cumSteps K T : ℝ) := by
      rw [Real.div_rpow hN_nonneg hS_pos.le]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hN_nonneg _) hS_pos hS_rpow
    rw [one_mul,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg hN_nonneg hS_pos.le) _)
        (pow_nonneg (Nat.cast_nonneg _) p)),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hN_nonneg _)
        (div_nonneg (pow_nonneg (Nat.cast_nonneg _) p) hS_pos.le))]
    exact (mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg (Nat.cast_nonneg _) p)).trans_eq
      (by ring)
  exact hdom.trans_isLittleO
    ((div_cumSteps_mul_pow_maxStepsBefore_isLittleO hN hK hK_log p).const_mul_left
      ((N : ℝ) ^ (3 / 2 : ℝ)))

/-- Eventual explicit-constant dominance for logarithmic adaptive schedules: for any `δ > 0`,
all lower-order remainder terms are eventually absorbed into `δ / √(N * cumSteps K T)`, leaving
leading constant `C₁ + δ` independent of `N`, `K`, and `T`. -/
theorem adaptive_bound_eventually_le_inv_sqrt (hN : 0 < N) (hK : ∀ t, 0 < K t)
    (hK_log : (fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ)))
    {R : ℕ → ℝ} {C₁ C₂₁ C₂₂ C₂₃ C₃₁ C₃₂ C₄₁ C₄₂ : ℝ}
    (hR_le : ∀ᶠ T in Filter.atTop,
      R T ≤ C₁ / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ)) +
        ((N : ℝ) / (cumSteps K T : ℝ)) *
          (C₂₁ + C₂₂ * (maxStepsBefore K T : ℝ) ^ 2 + C₂₃ * (maxStepsBefore K T : ℝ) ^ 4) +
        (1 / (cumSteps K T : ℝ)) * (C₃₁ * (maxStepsBefore K T : ℝ) + C₃₂) +
        ((N : ℝ) / (cumSteps K T : ℝ)) ^ (3 / 2 : ℝ) *
          (C₄₁ + C₄₂ * (maxStepsBefore K T : ℝ)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in Filter.atTop,
      R T ≤ (C₁ + δ) / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ)) := by
  let g : ℕ → ℝ := fun T ↦ 1 / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ))
  let Rem : ℕ → ℝ := fun T ↦
    ((N : ℝ) * C₂₁) * (((maxStepsBefore K T : ℝ) ^ 0) / (cumSteps K T : ℝ)) +
      ((N : ℝ) * C₂₂) * (((maxStepsBefore K T : ℝ) ^ 2) / (cumSteps K T : ℝ)) +
      ((N : ℝ) * C₂₃) * (((maxStepsBefore K T : ℝ) ^ 4) / (cumSteps K T : ℝ)) +
      C₃₁ * (((maxStepsBefore K T : ℝ) ^ 1) / (cumSteps K T : ℝ)) +
      C₃₂ * (((maxStepsBefore K T : ℝ) ^ 0) / (cumSteps K T : ℝ)) +
      C₄₁ * (((N : ℝ) / (cumSteps K T : ℝ)) ^ (3 / 2 : ℝ) * ((maxStepsBefore K T : ℝ) ^ 0)) +
      C₄₂ * (((N : ℝ) / (cumSteps K T : ℝ)) ^ (3 / 2 : ℝ) * ((maxStepsBefore K T : ℝ) ^ 1))
  have h21 := (div_cumSteps_mul_pow_maxStepsBefore_isLittleO hN hK hK_log 0).const_mul_left
    ((N : ℝ) * C₂₁)
  have h22 := (div_cumSteps_mul_pow_maxStepsBefore_isLittleO hN hK hK_log 2).const_mul_left
    ((N : ℝ) * C₂₂)
  have h23 := (div_cumSteps_mul_pow_maxStepsBefore_isLittleO hN hK hK_log 4).const_mul_left
    ((N : ℝ) * C₂₃)
  have h31 := (div_cumSteps_mul_pow_maxStepsBefore_isLittleO hN hK hK_log 1).const_mul_left C₃₁
  have h32 := (div_cumSteps_mul_pow_maxStepsBefore_isLittleO hN hK hK_log 0).const_mul_left C₃₂
  have h41 :=
    (rpow_three_halves_div_cumSteps_mul_pow_maxStepsBefore_isLittleO hN hK hK_log 0).const_mul_left
      C₄₁
  have h42 :=
    (rpow_three_halves_div_cumSteps_mul_pow_maxStepsBefore_isLittleO hN hK hK_log 1).const_mul_left
      C₄₂
  have hRem : Rem =o[Filter.atTop] g :=
    (((((h21.add h22).add h23).add h31).add h32).add h41).add h42
  filter_upwards [hR_le, hRem.bound hδ] with T hRT hRemT
  have hRem_eq :
      Rem T =
        ((N : ℝ) / (cumSteps K T : ℝ)) *
            (C₂₁ + C₂₂ * (maxStepsBefore K T : ℝ) ^ 2 + C₂₃ * (maxStepsBefore K T : ℝ) ^ 4) +
          (1 / (cumSteps K T : ℝ)) * (C₃₁ * (maxStepsBefore K T : ℝ) + C₃₂) +
          ((N : ℝ) / (cumSteps K T : ℝ)) ^ (3 / 2 : ℝ) *
            (C₄₁ + C₄₂ * (maxStepsBefore K T : ℝ)) := by
    dsimp only [Rem]; ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hRemT
  have hRem_le : Rem T ≤ δ * g T := (le_abs_self _).trans hRemT
  calc
    R T ≤ C₁ * g T + Rem T := by
      refine hRT.trans_eq ?_
      dsimp only [g]; rw [hRem_eq]; ring
    _ ≤ C₁ * g T + δ * g T := add_le_add le_rfl hRem_le
    _ = (C₁ + δ) / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ)) := by
      dsimp only [g]; ring

end LogarithmicDominance

private theorem const_isBigO_log (K₀ : ℕ) :
    (fun _t : ℕ ↦ (K₀ : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ)) := by
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  refine isBigO_iff.mpr ⟨(K₀ : ℝ) / Real.log (3 : ℝ), eventually_atTop.mpr ⟨3, fun t ht ↦ ?_⟩⟩
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
  have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos ht1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogt.le]
  calc
    (K₀ : ℝ) = ((K₀ : ℝ) / Real.log (3 : ℝ)) * Real.log (3 : ℝ) := by field_simp [hlog3.ne']
    _ ≤ ((K₀ : ℝ) / Real.log (3 : ℝ)) * Real.log (t : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) ht3)
        (div_nonneg (Nat.cast_nonneg _) hlog3.le)

/-- Constant-schedule (`K_t = K₀ > 0`) specialization of `adaptive_bound_isBigO_inv_sqrt`: any
eventually nonnegative sequence `R` bounded by `C₁ / √(N K₀ T) + C₂ N / (K₀ T) + C₃ / (K₀ T) +
C₄ (N / (K₀ T))^(3/2)` satisfies `R = O(1 / √(N K₀ T))` as `T → ∞`. -/
theorem const_bound_isBigO_inv_sqrt {N K₀ : ℕ} (hN : 0 < N) (hK₀ : 0 < K₀)
    {R : ℕ → ℝ} {C₁ C₂ C₃ C₄ : ℝ}
    (hR_nonneg : ∀ᶠ T in Filter.atTop, 0 ≤ R T)
    (hR_le : ∀ᶠ T in Filter.atTop,
      R T ≤ C₁ / Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ)) +
        C₂ * ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ))) +
        C₃ / ((K₀ : ℝ) * (T : ℝ)) +
        C₄ * ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ))) ^ (3 / 2 : ℝ)) :
    R =O[Filter.atTop] (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ))) := by
  have hadap := adaptive_bound_isBigO_inv_sqrt (K := fun _ ↦ K₀) hN (fun _ ↦ hK₀)
    (const_isBigO_log K₀) (C₁ := C₁) (C₂₁ := C₂) (C₂₂ := 0) (C₂₃ := 0) (C₃₁ := 0) (C₃₂ := C₃)
    (C₄₁ := C₄) (C₄₂ := 0) hR_nonneg ?_
  · refine hadap.congr' EventuallyEq.rfl ?_
    refine Eventually.of_forall fun T ↦ ?_
    simp only [cumSteps_const, Nat.cast_mul]; ring_nf
  · filter_upwards [hR_le] with T hRT
    refine hRT.trans_eq ?_
    simp only [cumSteps_const, Nat.cast_mul]; ring_nf

/-- Eventual explicit-constant dominance for constant local intervals `K_t = K₀ > 0`: for any
`δ > 0`, `R T ≤ (C₁ + δ) / √(N K₀ T)` holds eventually as `T → ∞`, with `C₁ + δ` independent of
`N`, `K₀`, and `T`. -/
theorem const_bound_eventually_le_inv_sqrt {N K₀ : ℕ} (hN : 0 < N) (hK₀ : 0 < K₀)
    {R : ℕ → ℝ} {C₁ C₂ C₃ C₄ : ℝ}
    (hR_le : ∀ᶠ T in Filter.atTop,
      R T ≤ C₁ / Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ)) +
        C₂ * ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ))) +
        C₃ / ((K₀ : ℝ) * (T : ℝ)) +
        C₄ * ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ))) ^ (3 / 2 : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in Filter.atTop,
      R T ≤ (C₁ + δ) / Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ)) := by
  have hadap := adaptive_bound_eventually_le_inv_sqrt (K := fun _ ↦ K₀) hN (fun _ ↦ hK₀)
    (const_isBigO_log K₀) (R := R) (C₁ := C₁) (C₂₁ := C₂) (C₂₂ := 0) (C₂₃ := 0) (C₃₁ := 0)
    (C₃₂ := C₃) (C₄₁ := C₄) (C₄₂ := 0) (by
      filter_upwards [hR_le] with T hRT
      refine hRT.trans_eq ?_
      simp only [cumSteps_const, Nat.cast_mul]; ring_nf) hδ
  filter_upwards [hadap] with T hT
  refine hT.trans_eq ?_
  simp only [cumSteps_const, Nat.cast_mul]; ring_nf

/-! ### 2. Fixed-Interval Iteration and Communication Complexity -/

/-- Number of global synchronization rounds `⌈C^2 / (N K₀ ε_acc^2)⌉₊` sufficient to reach accuracy
`ε_acc` under fixed local interval length `K₀`. -/
@[expose] noncomputable def fixedIntervalRounds (C : ℝ) (N K₀ : ℕ) (ε_acc : ℝ) : ℕ :=
  ⌈C ^ 2 / ((N : ℝ) * (K₀ : ℝ) * ε_acc ^ 2)⌉₊

/-- Definitional unfolding of `fixedIntervalRounds`. -/
theorem fixedIntervalRounds_def (C : ℝ) (N K₀ : ℕ) (ε_acc : ℝ) :
    fixedIntervalRounds C N K₀ ε_acc = ⌈C ^ 2 / ((N : ℝ) * (K₀ : ℝ) * ε_acc ^ 2)⌉₊ := rfl

/-- For `0 ≤ C`, `0 < N`, `0 < K₀`, `0 < ε_acc`, and any round count
`T ≥ max 1 (fixedIntervalRounds C N K₀ ε_acc)`, the fixed-interval rate satisfies
`C / √(N K₀ T) ≤ ε_acc`. -/
theorem fixed_interval_accuracy_of_ge {C : ℝ} {N K₀ : ℕ} {ε_acc : ℝ}
    (hC : 0 ≤ C) (hN : 0 < N) (hK₀ : 0 < K₀) (hε : 0 < ε_acc) {T : ℕ}
    (hT : max 1 (fixedIntervalRounds C N K₀ ε_acc) ≤ T) :
    C / Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ)) ≤ ε_acc := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hK₀_pos : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr ((le_max_left 1 _).trans hT)
  have hT_ge : (fixedIntervalRounds C N K₀ ε_acc : ℝ) ≤ (T : ℝ) :=
    Nat.cast_le.mpr ((le_max_right 1 _).trans hT)
  have hceil : C ^ 2 / ((N : ℝ) * (K₀ : ℝ) * ε_acc ^ 2) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans hT_ge
  have hden_pos : 0 < (N : ℝ) * (K₀ : ℝ) * ε_acc ^ 2 := by positivity
  have hsq_le : C ^ 2 ≤ (ε_acc * Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ))) ^ 2 := by
    have hmul := (div_le_iff₀ hden_pos).mp hceil
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ)) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ hsqrt_pos]
  have habs := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq hC, Real.sqrt_sq (by positivity)] at habs

/-- Explicit upper bound on total client-server messages `N * fixedIntervalRounds C N K₀ ε_acc`
under fixed-interval synchronization. -/
theorem fixed_interval_comm_complexity_le (C : ℝ) (N K₀ : ℕ) (ε_acc : ℝ) :
    (N : ℝ) * (fixedIntervalRounds C N K₀ ε_acc : ℝ) ≤
      C ^ 2 / ((K₀ : ℝ) * ε_acc ^ 2) + (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, zero_mul, add_zero]
    positivity
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hceil :
        (fixedIntervalRounds C N K₀ ε_acc : ℝ) ≤
          C ^ 2 / ((N : ℝ) * (K₀ : ℝ) * ε_acc ^ 2) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    calc
      (N : ℝ) * (fixedIntervalRounds C N K₀ ε_acc : ℝ)
          ≤ (N : ℝ) * (C ^ 2 / ((N : ℝ) * (K₀ : ℝ) * ε_acc ^ 2) + 1) :=
        mul_le_mul_of_nonneg_left hceil hN_pos.le
      _ = (N : ℝ) * (C ^ 2 / ((N : ℝ) * ((K₀ : ℝ) * ε_acc ^ 2))) + (N : ℝ) := by ring
      _ = C ^ 2 / ((K₀ : ℝ) * ε_acc ^ 2) + (N : ℝ) := by
        rw [← mul_div_assoc, mul_div_mul_left (C ^ 2) _ hN_pos.ne']

/-- Explicit `N, K₀`-independent communication complexity bound for `0 < ε_acc ≤ 1 / √(N K₀)`:
`N * fixedIntervalRounds C N K₀ ε_acc ≤ (C ^ 2 + 1) / (K₀ * ε_acc ^ 2)`. -/
theorem fixed_interval_comm_complexity_le_of_le {C : ℝ} {N K₀ : ℕ} {ε_acc : ℝ}
    (hN : 0 < N) (hK₀ : 0 < K₀) (hε : 0 < ε_acc)
    (hε_le : ε_acc ≤ 1 / Real.sqrt ((N : ℝ) * (K₀ : ℝ))) :
    (N : ℝ) * (fixedIntervalRounds C N K₀ ε_acc : ℝ) ≤
      (C ^ 2 + 1) / ((K₀ : ℝ) * ε_acc ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hK₀_pos : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀
  have hsq : ε_acc ^ 2 ≤ 1 / ((N : ℝ) * (K₀ : ℝ)) := by
    have hpow := pow_le_pow_left₀ hε.le hε_le 2
    rwa [one_div_pow, Real.sq_sqrt (by positivity)] at hpow
  have hden_pos : 0 < (K₀ : ℝ) * ε_acc ^ 2 := by positivity
  have hN_le : (N : ℝ) ≤ 1 / ((K₀ : ℝ) * ε_acc ^ 2) := by
    rw [le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (N : ℝ) * (K₀ : ℝ))
    have hrhs : (N : ℝ) * (K₀ : ℝ) * (1 / ((N : ℝ) * (K₀ : ℝ))) = 1 := by
      field_simp [hN_pos.ne', hK₀_pos.ne']
    linarith
  have hcomm := fixed_interval_comm_complexity_le C N K₀ ε_acc
  linarith [show C ^ 2 / ((K₀ : ℝ) * ε_acc ^ 2) + 1 / ((K₀ : ℝ) * ε_acc ^ 2) =
    (C ^ 2 + 1) / ((K₀ : ℝ) * ε_acc ^ 2) by ring]

/-- As `ε_acc → 0⁺`, total fixed-interval communication complexity satisfies
`N * fixedIntervalRounds C N K₀ ε_acc = O(1 / (K₀ * ε_acc^2))` with explicit `N, K₀`-independent
constant `C ^ 2 + 1`. -/
theorem fixed_interval_comm_complexity_isBigO (C : ℝ) (N K₀ : ℕ) :
    (fun ε_acc : ℝ ↦ (N : ℝ) * (fixedIntervalRounds C N K₀ ε_acc : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε_acc : ℝ ↦ 1 / ((K₀ : ℝ) * ε_acc ^ 2)) := by
  rcases Nat.eq_zero_or_pos K₀ with rfl | hK₀
  · simp only [fixedIntervalRounds, Nat.cast_zero, mul_zero, zero_mul, div_zero, Nat.ceil_zero]
    exact isBigO_zero _ _
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.cast_zero, zero_mul]
      exact isBigO_zero _ _
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hK₀_pos : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀
      have hδ_pos : 0 < 1 / Real.sqrt ((N : ℝ) * (K₀ : ℝ)) := by positivity
      refine isBigO_iff.mpr ⟨C ^ 2 + 1, ?_⟩
      filter_upwards [Ioc_mem_nhdsGT hδ_pos] with ε_acc hε
      obtain ⟨hε_pos, hε_le⟩ := hε
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact (fixed_interval_comm_complexity_le_of_le hN hK₀ hε_pos hε_le).trans_eq (by ring)

/-! ### 3. Logarithmic Schedule Sum and Lambert-$W$ Communication Complexity -/

/-- Integral comparison lower bound for the discrete logarithmic sum: for every `T ≥ 1`,
`T * log T - T + 1 ≤ ∑_{t=1}^T log t`. -/
theorem mul_log_sub_add_one_le_sum_Icc_log {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ) * Real.log (T : ℝ) - (T : ℝ) + 1 ≤ ∑ t ∈ Finset.Icc 1 T, Real.log (t : ℝ) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ T hT1 ih =>
    have hIcc : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
      ext t; simp [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), Nat.cast_add, Nat.cast_one]
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
    have hratio_pos : 0 < ((T : ℝ) + 1) / (T : ℝ) := by positivity
    have hlog_step :
        (T : ℝ) * (Real.log ((T : ℝ) + 1) - Real.log (T : ℝ)) ≤ 1 := by
      rw [← Real.log_div (by positivity) hT_pos.ne']
      have hle := Real.log_le_sub_one_of_pos hratio_pos
      have hmul := mul_le_mul_of_nonneg_left hle hT_pos.le
      have hrhs : (T : ℝ) * (((T : ℝ) + 1) / (T : ℝ) - 1) = 1 := by
        field_simp [hT_pos.ne']
        ring
      linarith
    linarith

private theorem two_lt_log_nine : (2 : ℝ) < Real.log (9 : ℝ) := by
  have h1 : (5 / 6 : ℝ) < Real.exp (-1 / 6 : ℝ) := by
    have h := Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)
    linarith
  have h2 : Real.exp (1 / 6 : ℝ) < (6 / 5 : ℝ) := by
    have hinv : (Real.exp (-1 / 6 : ℝ))⁻¹ < (5 / 6 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) h1
    rw [← Real.exp_neg, neg_div, neg_neg] at hinv
    linarith
  have hexp2 : Real.exp 2 < (9 : ℝ) := by
    have hpow : (Real.exp (1 / 6 : ℝ)) ^ (12 : ℕ) < (6 / 5 : ℝ) ^ (12 : ℕ) :=
      pow_lt_pow_left₀ h2 (Real.exp_pos _).le (by omega)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos 2) hexp2
  rwa [Real.log_exp] at hlog

/-- For `T ≥ 9`, `(1 / 2) * T * log T ≤ ∑_{t=1}^T log t`. -/
theorem half_mul_log_le_sum_Icc_log {T : ℕ} (hT : 9 ≤ T) :
    (1 / 2 : ℝ) * (T : ℝ) * Real.log (T : ℝ) ≤ ∑ t ∈ Finset.Icc 1 T, Real.log (t : ℝ) := by
  have hbase := mul_log_sub_add_one_le_sum_Icc_log (by omega : 1 ≤ T)
  have hlog_ge : (2 : ℝ) ≤ Real.log (T : ℝ) := by
    refine two_lt_log_nine.le.trans (Real.log_le_log (by norm_num) ?_)
    exact_mod_cast hT
  have hT_nonneg : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  nlinarith

/-- For `0 < N`, `1 / √(N * ∑_{t=1}^T log t) = O(1 / √(N * T * log T))` as `T → ∞`. -/
theorem inv_sqrt_mul_sum_Icc_log_isBigO {N : ℕ} (hN : 0 < N) :
    (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * ∑ t ∈ Finset.Icc 1 T, Real.log (t : ℝ)))
      =O[Filter.atTop]
      (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine isBigO_iff.mpr ⟨Real.sqrt 2, ?_⟩
  filter_upwards [eventually_ge_atTop 9] with T hT9
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hlog_pos : 0 < Real.log (T : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hsum_ge := half_mul_log_le_sum_Icc_log hT9
  have hprod_le :
      ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ)) / 2 ≤
        (N : ℝ) * ∑ t ∈ Finset.Icc 1 T, Real.log (t : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hN_pos.le
    linarith
  have hlhs_pos : 0 < ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ)) / 2 := by positivity
  have hdiv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hlhs_pos) (Real.sqrt_le_sqrt hprod_le)
  rw [Real.sqrt_div (by positivity)] at hdiv
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine hdiv.trans_eq ?_
  have hsqrt_prod_ne : Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hsqrt_prod_ne, hsqrt2_ne]

/-- For any integer schedule `K` satisfying `log t ≤ K t` for all `t ≥ 1`, the cumulative step
count `cumSteps K (T + 1)` dominates `∑_{t=1}^T log t`. -/
theorem sum_Icc_log_le_cumSteps_succ {K : ℕ → ℕ}
    (hK_ge : ∀ t : ℕ, 1 ≤ t → Real.log (t : ℝ) ≤ (K t : ℝ)) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, Real.log (t : ℝ) ≤ (cumSteps K (T + 1) : ℝ) := by
  calc
    ∑ t ∈ Finset.Icc 1 T, Real.log (t : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 T, (K t : ℝ) :=
      Finset.sum_le_sum fun t ht ↦ hK_ge t (Finset.mem_Icc.mp ht).1
    _ ≤ ∑ t ∈ Finset.range (T + 1), (K t : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun t ht ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp ht).2; omega))
        (fun _ _ _ ↦ Nat.cast_nonneg _)
    _ = (cumSteps K (T + 1) : ℝ) := by rw [cumSteps_def, Nat.cast_sum]

/-- For `0 < N` and any integer schedule `K` with `log t ≤ K t` for `t ≥ 1`,
`1 / √(N * cumSteps K (T + 1)) = O(1 / √(N * T * log T))` as `T → ∞`. -/
theorem inv_sqrt_mul_cumSteps_succ_isBigO_mul_log {N : ℕ} {K : ℕ → ℕ} (hN : 0 < N)
    (hK_ge : ∀ t : ℕ, 1 ≤ t → Real.log (t : ℝ) ≤ (K t : ℝ)) :
    (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (cumSteps K (T + 1) : ℝ))) =O[Filter.atTop]
      (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ))) := by
  have hdom :
      (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (cumSteps K (T + 1) : ℝ))) =O[Filter.atTop]
        (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * ∑ t ∈ Finset.Icc 1 T, Real.log (t : ℝ))) := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 9] with T hT9
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have hlog_pos : 0 < Real.log (T : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < T by omega))
    have hsum_pos : 0 < ∑ t ∈ Finset.Icc 1 T, Real.log (t : ℝ) :=
      lt_of_lt_of_le (by positivity) (half_mul_log_le_sum_Icc_log hT9)
    have hle := mul_le_mul_of_nonneg_left (sum_Icc_log_le_cumSteps_succ hK_ge T) hN_pos.le
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hN_pos hsum_pos))
      (Real.sqrt_le_sqrt hle)
  exact hdom.trans (inv_sqrt_mul_sum_Icc_log_isBigO hN)

/-- For `0 < N`, `log t ≤ K t` (`t ≥ 1`), and `10 ≤ T`,
`1 / √(N * cumSteps K T) ≤ √8 / √(N * T * log T)`. -/
theorem inv_sqrt_mul_cumSteps_le_sqrt8_mul_log {N : ℕ} {K : ℕ → ℕ} (hN : 0 < N)
    (hK_ge : ∀ t : ℕ, 1 ≤ t → Real.log (t : ℝ) ≤ (K t : ℝ)) {T : ℕ} (hT10 : 10 ≤ T) :
    1 / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ)) ≤
      Real.sqrt 8 / Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hTm1_ge9 : 9 ≤ T - 1 := by omega
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hTm1_pos : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < T - 1 by omega)
  have hlogT_pos : 0 < Real.log (T : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hTm1_half : (1 / 2 : ℝ) * (T : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 2 ≤ T by omega)
    linarith
  have hlog_half : (1 / 2 : ℝ) * Real.log (T : ℝ) ≤ Real.log ((T - 1 : ℕ) : ℝ) := by
    have hsq : (T : ℝ) ≤ ((T - 1 : ℕ) : ℝ) ^ 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
      have : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 3 ≤ T by omega)
      nlinarith
    have hle := Real.log_le_log hT_pos hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hle
    linarith
  have hcum_ge : ((T : ℝ) * Real.log (T : ℝ)) / 8 ≤ (cumSteps K T : ℝ) := by
    have hsucc : cumSteps K T = cumSteps K ((T - 1) + 1) :=
      congrArg (cumSteps K) (by omega)
    rw [hsucc]
    have h1 := half_mul_log_le_sum_Icc_log hTm1_ge9
    have h2 := sum_Icc_log_le_cumSteps_succ hK_ge (T - 1)
    have hprod :
        ((1 / 2 : ℝ) * (T : ℝ)) * ((1 / 2 : ℝ) * Real.log (T : ℝ)) ≤
          ((T - 1 : ℕ) : ℝ) * Real.log ((T - 1 : ℕ) : ℝ) :=
      mul_le_mul hTm1_half hlog_half (by positivity) (by positivity)
    linarith
  have hprod_le :
      ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ)) / 8 ≤ (N : ℝ) * (cumSteps K T : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hcum_ge hN_pos.le
    linarith
  have hlhs_pos : 0 < ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ)) / 8 := by positivity
  have hdiv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hlhs_pos) (Real.sqrt_le_sqrt hprod_le)
  rw [Real.sqrt_div (by positivity)] at hdiv
  refine hdiv.trans_eq ?_
  have hsqrt_prod_ne : Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt8_ne : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsqrt_prod_ne, hsqrt8_ne]

/-- For `0 < N` and any integer schedule `K` with `log t ≤ K t` for `t ≥ 1`,
`1 / √(N * cumSteps K T) = O(1 / √(N * T * log T))` as `T → ∞`. -/
theorem inv_sqrt_mul_cumSteps_isBigO_mul_log {N : ℕ} {K : ℕ → ℕ} (hN : 0 < N)
    (hK_ge : ∀ t : ℕ, 1 ≤ t → Real.log (t : ℝ) ≤ (K t : ℝ)) :
    (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ))) =O[Filter.atTop]
      (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ))) := by
  refine isBigO_iff.mpr ⟨Real.sqrt 8, ?_⟩
  filter_upwards [eventually_ge_atTop 10] with T hT10
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hlogT_pos : 0 < Real.log (T : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact (inv_sqrt_mul_cumSteps_le_sqrt8_mul_log hN hK_ge hT10).trans_eq (mul_one_div _ _).symm

/-- Continuous-relaxation synchronization round threshold
`(1 / (N ε_acc^2)) / W₀(1 / (N ε_acc^2))` solving `1 / √(N T log T) = ε_acc` for `T > 1`. -/
@[expose] noncomputable def adaptiveContinuousRounds (N : ℕ) (ε_acc : ℝ) : ℝ :=
  (1 / ((N : ℝ) * ε_acc ^ 2)) / Real.lambertW (1 / ((N : ℝ) * ε_acc ^ 2))

/-- Definitional unfolding of `adaptiveContinuousRounds`. -/
theorem adaptiveContinuousRounds_def (N : ℕ) (ε_acc : ℝ) :
    adaptiveContinuousRounds N ε_acc =
      (1 / ((N : ℝ) * ε_acc ^ 2)) / Real.lambertW (1 / ((N : ℝ) * ε_acc ^ 2)) := rfl

/-- For `0 < N` and `0 < ε_acc`, `1 < adaptiveContinuousRounds N ε_acc`. -/
theorem one_lt_adaptiveContinuousRounds {N : ℕ} {ε_acc : ℝ} (hN : 0 < N) (hε : 0 < ε_acc) :
    1 < adaptiveContinuousRounds N ε_acc := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact Real.one_lt_div_lambertW (by positivity)

/-- Exact Lambert-$W$ root characterization: for `0 < N`, `0 < ε_acc`, and `1 < T_real`,
`1 / √(N * T_real * log T_real) = ε_acc` iff `T_real = adaptiveContinuousRounds N ε_acc`. -/
theorem lambertW_rate_eq_iff {N : ℕ} {ε_acc T_real : ℝ}
    (hN : 0 < N) (hε : 0 < ε_acc) (hT : 1 < T_real) :
    1 / Real.sqrt ((N : ℝ) * T_real * Real.log T_real) = ε_acc ↔
      T_real = adaptiveContinuousRounds N ε_acc := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT_pos : 0 < T_real := zero_lt_one.trans hT
  have hlog_pos : 0 < Real.log T_real := Real.log_pos hT
  set S : ℝ := (N : ℝ) * T_real * Real.log T_real
  have hS_pos : 0 < S := by positivity
  set x : ℝ := 1 / ((N : ℝ) * ε_acc ^ 2)
  have hx_pos : 0 < x := by positivity
  rw [adaptiveContinuousRounds_def, ← Real.mulLog_eq_iff_eq_div_lambertW hx_pos hT]
  constructor
  · intro h
    have hsqrt_eq : Real.sqrt S = 1 / ε_acc := by
      have hne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
      rw [div_eq_iff hne] at h
      exact eq_div_of_mul_eq hε.ne' (by linarith)
    have hS_eq : S = 1 / ε_acc ^ 2 := by
      have hsq := congrArg (· ^ 2) hsqrt_eq
      rwa [Real.sq_sqrt hS_pos.le, one_div_pow] at hsq
    dsimp only [S, x] at hS_eq ⊢
    field_simp [hN_pos.ne', hε.ne'] at hS_eq ⊢
    linarith
  · intro h
    have hS_eq : S = (1 / ε_acc) ^ 2 := by
      dsimp only [S, x] at h ⊢
      have hmul : (N : ℝ) * (T_real * Real.log T_real) = (N : ℝ) * (1 / ((N : ℝ) * ε_acc ^ 2)) :=
        congrArg ((N : ℝ) * ·) h
      field_simp [hN_pos.ne', hε.ne'] at hmul ⊢
      linarith
    rw [hS_eq, Real.sqrt_sq (by positivity)]
    field_simp [hε.ne']

/-- Exact Lambert-$W$ sublevel characterization: for `0 < N`, `0 < ε_acc`, and `1 < T_real`,
`1 / √(N * T_real * log T_real) ≤ ε_acc` iff `adaptiveContinuousRounds N ε_acc ≤ T_real`. -/
theorem lambertW_rate_le_iff {N : ℕ} {ε_acc T_real : ℝ}
    (hN : 0 < N) (hε : 0 < ε_acc) (hT : 1 < T_real) :
    1 / Real.sqrt ((N : ℝ) * T_real * Real.log T_real) ≤ ε_acc ↔
      adaptiveContinuousRounds N ε_acc ≤ T_real := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT_pos : 0 < T_real := zero_lt_one.trans hT
  have hlog_pos : 0 < Real.log T_real := Real.log_pos hT
  set S : ℝ := (N : ℝ) * T_real * Real.log T_real
  have hS_pos : 0 < S := by positivity
  set x : ℝ := 1 / ((N : ℝ) * ε_acc ^ 2)
  have hx_pos : 0 < x := by positivity
  have hTstar_gt : 1 < adaptiveContinuousRounds N ε_acc := one_lt_adaptiveContinuousRounds hN hε
  have hmono_iff :
      adaptiveContinuousRounds N ε_acc ≤ T_real ↔ x ≤ T_real * Real.log T_real := by
    rw [← Real.strictMonoOn_mulLog.le_iff_le hTstar_gt.le hT.le, Real.mulLog_apply,
      Real.mulLog_apply, adaptiveContinuousRounds_def, Real.div_lambertW_mul_log hx_pos]
  rw [hmono_iff]
  have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
  constructor
  · intro h
    have h1 : 1 / ε_acc ≤ Real.sqrt S := by
      rw [div_le_iff₀ hsqrt_pos] at h
      exact (div_le_iff₀ hε).mpr (by linarith)
    have hsq : (1 / ε_acc) ^ 2 ≤ S := by
      have hpow := pow_le_pow_left₀ (by positivity) h1 2
      rwa [Real.sq_sqrt hS_pos.le] at hpow
    dsimp only [S, x] at hsq ⊢
    rw [one_div_pow, div_le_iff₀ (by positivity)] at hsq
    rw [div_le_iff₀ (by positivity)]
    linarith
  · intro h
    have hsq : (1 / ε_acc) ^ 2 ≤ S := by
      dsimp only [S, x] at h ⊢
      rw [div_le_iff₀ (by positivity)] at h
      rw [one_div_pow, div_le_iff₀ (by positivity)]
      linarith
    have h1 : 1 / ε_acc ≤ Real.sqrt S := by
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at hsqrt
    rw [div_le_iff₀ hsqrt_pos]
    have hmul := (div_le_iff₀ hε).mp h1
    linarith

/-- Exact continuous-relaxation communication complexity identity: for `0 < N` and `0 < ε_acc`,
`N * adaptiveContinuousRounds N ε_acc = 1 / (ε_acc^2 * W₀(1 / (N * ε_acc^2)))`. -/
theorem adaptive_comm_complexity_eq {N : ℕ} {ε_acc : ℝ} (hN : 0 < N) (hε : 0 < ε_acc) :
    (N : ℝ) * adaptiveContinuousRounds N ε_acc =
      1 / (ε_acc ^ 2 * Real.lambertW (1 / ((N : ℝ) * ε_acc ^ 2))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hW_pos : 0 < Real.lambertW (1 / ((N : ℝ) * ε_acc ^ 2)) :=
    Real.lambertW_pos (by positivity)
  rw [adaptiveContinuousRounds_def]
  field_simp [hN_pos.ne', hε.ne', hW_pos.ne']

/-- Discrete integer synchronization round threshold
`⌈(C^2 / (N ε_acc^2)) / W₀(C^2 / (N ε_acc^2))⌉₊` for the logarithmic schedule rate
`C / √(N T log T)`. -/
@[expose] noncomputable def adaptiveDiscreteRounds (C : ℝ) (N : ℕ) (ε_acc : ℝ) : ℕ :=
  ⌈(C ^ 2 / ((N : ℝ) * ε_acc ^ 2)) / Real.lambertW (C ^ 2 / ((N : ℝ) * ε_acc ^ 2))⌉₊

/-- Definitional unfolding of `adaptiveDiscreteRounds`. -/
theorem adaptiveDiscreteRounds_def (C : ℝ) (N : ℕ) (ε_acc : ℝ) :
    adaptiveDiscreteRounds C N ε_acc =
      ⌈(C ^ 2 / ((N : ℝ) * ε_acc ^ 2)) / Real.lambertW (C ^ 2 / ((N : ℝ) * ε_acc ^ 2))⌉₊ := rfl

/-- For `0 < C`, `0 < N`, `0 < ε_acc`, and any integer round count
`T ≥ max 2 (adaptiveDiscreteRounds C N ε_acc)`, the logarithmic rate satisfies
`C / √(N * T * log T) ≤ ε_acc`. -/
theorem adaptive_discrete_accuracy_of_ge {C : ℝ} {N : ℕ} {ε_acc : ℝ}
    (hC : 0 < C) (hN : 0 < N) (hε : 0 < ε_acc) {T : ℕ}
    (hT : max 2 (adaptiveDiscreteRounds C N ε_acc) ≤ T) :
    C / Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ)) ≤ ε_acc := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT2 : 2 ≤ T := (le_max_left 2 _).trans hT
  have hT1_real : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := zero_lt_one.trans hT1_real
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos hT1_real
  have harg_eq : 1 / ((N : ℝ) * (ε_acc / C) ^ 2) = C ^ 2 / ((N : ℝ) * ε_acc ^ 2) := by
    field_simp [hN_pos.ne', hC.ne', hε.ne']
  have hcont_le : adaptiveContinuousRounds N (ε_acc / C) ≤ (T : ℝ) := by
    rw [adaptiveContinuousRounds_def, harg_eq]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 2 _).trans hT))
  have hrate := (lambertW_rate_le_iff hN (div_pos hε hC) hT1_real).mpr hcont_le
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ)) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ hsqrt_pos, div_mul_eq_mul_div] at hrate
  rw [div_le_iff₀ hsqrt_pos]
  linarith [(le_div_iff₀ hC).mp hrate]

/-- Explicit upper bound on total client-server messages `N * adaptiveDiscreteRounds C N ε_acc`
for `0 < C`, `0 < N`, and `0 < ε_acc`. -/
theorem adaptive_discrete_comm_complexity_le {C : ℝ} {N : ℕ} {ε_acc : ℝ}
    (hC : 0 < C) (hN : 0 < N) (hε : 0 < ε_acc) :
    (N : ℝ) * (adaptiveDiscreteRounds C N ε_acc : ℝ) ≤
      C ^ 2 / (ε_acc ^ 2 * Real.lambertW (C ^ 2 / ((N : ℝ) * ε_acc ^ 2))) + (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set z : ℝ := C ^ 2 / ((N : ℝ) * ε_acc ^ 2)
  have hz_pos : 0 < z := by positivity
  have hW_pos : 0 < Real.lambertW z := Real.lambertW_pos hz_pos
  have hceil : (adaptiveDiscreteRounds C N ε_acc : ℝ) ≤ z / Real.lambertW z + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hz_pos.le hW_pos.le)).le
  calc
    (N : ℝ) * (adaptiveDiscreteRounds C N ε_acc : ℝ)
        ≤ (N : ℝ) * (z / Real.lambertW z + 1) :=
      mul_le_mul_of_nonneg_left hceil hN_pos.le
    _ = C ^ 2 / (ε_acc ^ 2 * Real.lambertW z) + (N : ℝ) := by
      dsimp only [z]
      field_simp [hN_pos.ne', hε.ne', hW_pos.ne']

/-- Explicit `N`-independent communication complexity bound for sufficiently small `ε_acc > 0`:
there exists `δ > 0` such that for all `0 < ε_acc ≤ δ`,
`N * adaptiveDiscreteRounds C N ε_acc ≤ (2 * C ^ 2 + 1) / (ε_acc^2 * W₀(1 / (N * ε_acc^2)))`. -/
theorem adaptive_discrete_comm_complexity_eventually_le {C : ℝ} {N : ℕ}
    (hC : 0 < C) (hN : 0 < N) :
    ∃ δ > (0 : ℝ), ∀ ε_acc : ℝ, 0 < ε_acc → ε_acc ≤ δ →
      (N : ℝ) * (adaptiveDiscreteRounds C N ε_acc : ℝ) ≤
        (2 * C ^ 2 + 1) / (ε_acc ^ 2 * Real.lambertW (1 / ((N : ℝ) * ε_acc ^ 2))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hneg_e : -Real.exp (-1) < 0 := neg_lt_zero.mpr (Real.exp_pos (-1))
  set M : ℝ := max 0 (2 * Real.log (1 / (2 * C ^ 2)))
  have hM_nonneg : 0 ≤ M := le_max_left _ _
  set X₀ : ℝ := max 1 (M * Real.exp M)
  have hX₀_pos : 0 < X₀ := zero_lt_one.trans_le (le_max_left _ _)
  set δ : ℝ := 1 / Real.sqrt ((N : ℝ) * X₀)
  refine ⟨δ, by positivity, fun ε_acc hε hε_le ↦ ?_⟩
  set x : ℝ := 1 / ((N : ℝ) * ε_acc ^ 2)
  have hx_pos : 0 < x := by positivity
  have hCx_pos : 0 < C ^ 2 * x := by positivity
  have hW_pos : 0 < Real.lambertW x := Real.lambertW_pos hx_pos
  have hWCx_pos : 0 < Real.lambertW (C ^ 2 * x) := Real.lambertW_pos hCx_pos
  have hx_ge_X₀ : X₀ ≤ x := by
    have hsq : ε_acc ^ 2 ≤ 1 / ((N : ℝ) * X₀) := by
      have hpow := pow_le_pow_left₀ hε.le hε_le 2
      rwa [one_div_pow, Real.sq_sqrt (by positivity)] at hpow
    have hmul : (N : ℝ) * ε_acc ^ 2 ≤ 1 / X₀ := by
      have h := mul_le_mul_of_nonneg_left hsq hN_pos.le
      have hrhs : (N : ℝ) * (1 / ((N : ℝ) * X₀)) = 1 / X₀ := by
        field_simp [hN_pos.ne', hX₀_pos.ne']
      linarith
    dsimp only [x]
    rw [le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ hX₀_pos).mp hmul]
  have hM_le_W : M ≤ Real.lambertW x := by
    rw [Real.le_lambertW_iff (hneg_e.le.trans hx_pos.le) (by linarith)]
    exact (le_max_right 1 (M * Real.exp M)).trans hx_ge_X₀
  have hhalfW_le : Real.lambertW x / 2 ≤ Real.lambertW (C ^ 2 * x) := by
    rw [Real.le_lambertW_iff (hneg_e.le.trans hCx_pos.le) (by linarith)]
    have hlog_le : Real.log (1 / (2 * C ^ 2)) ≤ Real.lambertW x / 2 := by
      have h := (le_max_right 0 _).trans hM_le_W
      linarith
    have hexp_ge : 1 / (2 * C ^ 2) ≤ Real.exp (Real.lambertW x / 2) := by
      simpa only [Real.exp_log (by positivity : 0 < 1 / (2 * C ^ 2))] using
        Real.exp_le_exp.mpr hlog_le
    have hmul_one : 1 ≤ 2 * C ^ 2 * Real.exp (Real.lambertW x / 2) := by
      have h := (div_le_iff₀ (by positivity : 0 < 2 * C ^ 2)).mp hexp_ge
      linarith
    have hx_eq : x = Real.lambertW x * (Real.exp (Real.lambertW x / 2) *
        Real.exp (Real.lambertW x / 2)) := by
      have h := (Real.lambertW_mul_exp (hneg_e.le.trans hx_pos.le)).symm
      have hexp_split :
          Real.exp (Real.lambertW x) =
            Real.exp (Real.lambertW x / 2) * Real.exp (Real.lambertW x / 2) := by
        rw [← Real.exp_add]; ring_nf
      rwa [hexp_split] at h
    calc
      (Real.lambertW x / 2) * Real.exp (Real.lambertW x / 2)
          ≤ (2 * C ^ 2 * Real.exp (Real.lambertW x / 2)) *
              ((Real.lambertW x / 2) * Real.exp (Real.lambertW x / 2)) :=
        le_mul_of_one_le_left (by positivity) hmul_one
      _ = C ^ 2 * (Real.lambertW x *
            (Real.exp (Real.lambertW x / 2) * Real.exp (Real.lambertW x / 2))) := by ring
      _ = C ^ 2 * x := by rw [← hx_eq]
  have hCx_eq : C ^ 2 / ((N : ℝ) * ε_acc ^ 2) = C ^ 2 * x := by dsimp only [x]; ring
  have hcomm_le := adaptive_discrete_comm_complexity_le hC hN hε
  rw [hCx_eq] at hcomm_le
  have hterm1 :
      C ^ 2 / (ε_acc ^ 2 * Real.lambertW (C ^ 2 * x)) ≤
        (2 * C ^ 2) * (1 / (ε_acc ^ 2 * Real.lambertW x)) := by
    have hden : ε_acc ^ 2 * (Real.lambertW x / 2) ≤ ε_acc ^ 2 * Real.lambertW (C ^ 2 * x) :=
      mul_le_mul_of_nonneg_left hhalfW_le (by positivity)
    calc
      C ^ 2 / (ε_acc ^ 2 * Real.lambertW (C ^ 2 * x))
          ≤ C ^ 2 / (ε_acc ^ 2 * (Real.lambertW x / 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (2 * C ^ 2) * (1 / (ε_acc ^ 2 * Real.lambertW x)) := by
        field_simp [hε.ne', hW_pos.ne']
  have hterm2 : (N : ℝ) ≤ 1 / (ε_acc ^ 2 * Real.lambertW x) := by
    have h1 : 1 ≤ x / Real.lambertW x := (Real.one_lt_div_lambertW hx_pos).le
    calc
      (N : ℝ) ≤ (N : ℝ) * (x / Real.lambertW x) := le_mul_of_one_le_right hN_pos.le h1
      _ = 1 / (ε_acc ^ 2 * Real.lambertW x) := by
        dsimp only [x]; field_simp [hN_pos.ne', hε.ne', hW_pos.ne']
  calc
    (N : ℝ) * (adaptiveDiscreteRounds C N ε_acc : ℝ)
        ≤ C ^ 2 / (ε_acc ^ 2 * Real.lambertW (C ^ 2 * x)) + (N : ℝ) := hcomm_le
    _ ≤ (2 * C ^ 2 + 1) * (1 / (ε_acc ^ 2 * Real.lambertW x)) := by linarith
    _ = (2 * C ^ 2 + 1) / (ε_acc ^ 2 * Real.lambertW (1 / ((N : ℝ) * ε_acc ^ 2))) := by
      dsimp only [x]; ring

/-- As `ε_acc → 0⁺`, the discrete adaptive communication complexity satisfies
`N * adaptiveDiscreteRounds C N ε_acc = O(1 / (ε_acc^2 * W₀(1 / (N * ε_acc^2))))` for `0 < C`
and `0 < N`. -/
theorem adaptive_discrete_comm_complexity_isBigO {C : ℝ} {N : ℕ} (hC : 0 < C) (hN : 0 < N) :
    (fun ε_acc : ℝ ↦ (N : ℝ) * (adaptiveDiscreteRounds C N ε_acc : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε_acc : ℝ ↦ 1 / (ε_acc ^ 2 * Real.lambertW (1 / ((N : ℝ) * ε_acc ^ 2)))) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := adaptive_discrete_comm_complexity_eventually_le hC hN
  refine isBigO_iff.mpr ⟨2 * C ^ 2 + 1, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hδ_pos] with ε_acc hε_mem
  obtain ⟨hε, hε_le⟩ := hε_mem
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hW_pos : 0 < Real.lambertW (1 / ((N : ℝ) * ε_acc ^ 2)) :=
    Real.lambertW_pos (by positivity)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact (hδ ε_acc hε hε_le).trans_eq (mul_one_div _ _).symm

end Papers.arxiv_2309_09719
