module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04430.TypesAndErgodicity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact

/-!
# Asymptotic Stationary Policy Optimality and Expected Wall-Clock Proxy Approximation

Sample-path optimal wall-clock time `optPathWallClockTime`, stationary-policy reduction of
sample-path infima, finite-prefix measurability and Bochner integrability of stopping-time
wall-clock observables, existence of offline proxy minimizers, asymptotic accuracy of `wctProxy`,
and asymptotic optimality of stationary policies from `arXiv:2301.04430v1` under standard Lean
axioms.

## Main declarations

- **Sample-path wall-clock & integrability**: `optPathWallClockTime`, `policyWallClockTime_mem_Icc`,
  `measurable_policyWallClockTime`, `integrable_policyWallClockTime`,
  `optPathWallClockTime_eq_sInf_stationaryPolicy`, `optPathWallClockTime_congr_prefix`,
  `optPathWallClockTime_mem_Icc`, `measurable_optPathWallClockTime`,
  `integrable_optPathWallClockTime`, `integral_optPathWallClockTime_le_policyWallClockTime`.
- **Offline proxy & typical-path bounds**: `tildeR_mem_Icc`, `tildeD_mem_Icc`, `wctProxy_mem_Icc`,
  `wctProxy_pos`, `continuousOn_wctProxy`, `exists_isMinOn_wctProxy`,
  `policyWallClockTime_ge_on_typical`, `optPathWallClockTime_ge_on_typical`,
  `policyWallClockTime_le_on_typical`, `integral_policyWallClockTime_ge`,
  `integral_optPathWallClockTime_ge`, `integral_policyWallClockTime_le`.
- **Asymptotic proxy & stationary optimality**: `expected_policyWallClockTime_approx`,
  `tendsto_expected_policyWallClockTime_div_wctProxy`, `asymptotically_optimal_stationaryPolicy`,
  `tendsto_inf_stationaryPolicy_optRatio_nhds_one`.

## Source correspondence

- `lm:stationary_q`, `eq:lower_bound`, `eq:offline_opt0`, `eq:upper_bound`, `eq:et_ub`, `eq:et_lb`,
  `eq:et_optimal` (`main.tex` L429–435, L486–492, L1437–1500): `optPathWallClockTime`,
  `optPathWallClockTime_eq_sInf_stationaryPolicy`, `exists_isMinOn_wctProxy`,
  `optPathWallClockTime_ge_on_typical`, `integral_optPathWallClockTime_ge`,
  `asymptotically_optimal_stationaryPolicy`, `tendsto_inf_stationaryPolicy_optRatio_nhds_one`.
- `lm:exp_time`, `eq:lm2_lower_bound`, `eq:lm_2_upper_bound`, `eq:lm2_et_lb`, `eq:lm2_et_ub`
  (`main.tex` L442–474, L1561–1642): `policyWallClockTime_ge_on_typical`,
  `policyWallClockTime_le_on_typical`, `integral_policyWallClockTime_ge`,
  `integral_policyWallClockTime_le`, `expected_policyWallClockTime_approx`,
  `tendsto_expected_policyWallClockTime_div_wctProxy`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2301_04430

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Sample-Path Wall-Clock Bounds, Optimal Wall-Clock Time, and Integrability -/

private lemma measurable_of_congr_prefix {C : Type*} [Countable C] [MeasurableSpace C]
    [MeasurableSingletonClass C] {F : (ℕ → C) → ℝ} (R : ℕ)
    (hcongr : ∀ {ω₁ ω₂ : ℕ → C}, (∀ k ≤ R, ω₁ k = ω₂ k) → F ω₁ = F ω₂) : Measurable F := by
  let proj : (ℕ → C) → Fin (R + 1) → C := fun ω i ↦ ω i.1
  let extW : (Fin (R + 1) → C) → ℕ → C :=
    fun w k ↦ w ⟨min k R, Nat.lt_succ_of_le (Nat.min_le_right k R)⟩
  have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have heq : F = (F ∘ extW) ∘ proj := funext fun ω ↦
    hcongr fun k hk ↦ by simp [extW, proj, Nat.min_eq_left hk]
  rw [heq]; exact (measurable_of_countable (F ∘ extW)).comp hproj

private lemma integrable_of_congr_prefix_mem_Icc {C : Type*} [Countable C] [MeasurableSpace C]
    [MeasurableSingletonClass C] {P : Measure (ℕ → C)} [IsFiniteMeasure P] {F : (ℕ → C) → ℝ}
    (R : ℕ) (hcongr : ∀ {ω₁ ω₂ : ℕ → C}, (∀ k ≤ R, ω₁ k = ω₂ k) → F ω₁ = F ω₂)
    {a b : ℝ} (ha : 0 ≤ a) (hbnd : ∀ ω, F ω ∈ Set.Icc a b) : Integrable F P :=
  Integrable.of_bound (measurable_of_congr_prefix R hcongr).aestronglyMeasurable b
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ha.trans (hbnd ω).1)]; exact (hbnd ω).2)

/-- Sample-path sandwich on cumulative wall-clock time up to `minConvRound N h q_seq`. -/
theorem wallClockTimeFixed_minConvRound_mem_Icc {C : Type*} {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) {d_min d_max : ℝ} (hd_pos : 0 < d_min)
    (hd_le : d_min ≤ d_max) (hdb : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_min d_max)
    {q_seq : ℕ → Fin m → ℝ} (hq : ∀ k, q_seq k ∈ CompVecSet m q_max) (ω : ℕ → C) :
    wallClockTimeFixed d_dur q_seq ω (minConvRound N h q_seq) ∈
      Set.Icc (rMin N h * d_min) ((rMax N h q_max + 1) * d_max) := by
  set r_ε := minConvRound N h q_seq
  have hlo : (r_ε : ℝ) * d_min ≤ ∑ k ∈ Finset.range r_ε, d_dur (q_seq k) (ω k) := by
    rw [show (r_ε : ℝ) * d_min = ∑ _k ∈ Finset.range r_ε, d_min by simp]
    exact Finset.sum_le_sum fun k _ ↦ (hdb (q_seq k) (hq k) (ω k)).1
  have hhi : ∑ k ∈ Finset.range r_ε, d_dur (q_seq k) (ω k) ≤ (r_ε : ℝ) * d_max :=
    (Finset.sum_le_sum fun k _ ↦ (hdb (q_seq k) (hq k) (ω k)).2).trans_eq (by simp)
  exact ⟨(mul_le_mul_of_nonneg_right (hass.rMin_lt_minConvRound hq).le hd_pos.le).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (hass.minConvRound_le_rMax_add_one hq)
      (hd_pos.trans_le hd_le).le)⟩

/-- Sample-path sandwich on `policyWallClockTime` for any stationary policy `π`. -/
theorem policyWallClockTime_mem_Icc {C : Type*} {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ}
    {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} (hass : ErrorSuffStatAssump m q_max N h)
    {d_min d_max : ℝ} (hd_pos : 0 < d_min) (hd_le : d_min ≤ d_max)
    (hdb : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_min d_max)
    {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) (ω : ℕ → C) :
    policyWallClockTime N h d_dur π ω ∈
      Set.Icc (rMin N h * d_min) ((rMax N h q_max + 1) * d_max) :=
  wallClockTimeFixed_minConvRound_mem_Icc hass hd_pos hd_le hdb (fun k ↦ hπ (ω k)) ω
/-- Stationary-policy wall-clock time is strictly positive on every sample path. -/
theorem policyWallClockTime_pos {C : Type*} {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ}
    {d_dur : (Fin m → ℝ) → C → ℝ} (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π)
    (ω : ℕ → C) : 0 < policyWallClockTime N h d_dur π ω := by
  obtain ⟨d_min, d_max, hd_pos, hd_le, hdb⟩ := hd.bounded_pos
  exact (mul_pos hass.rMin_pos hd_pos).trans_le
    (policyWallClockTime_mem_Icc hass hd_pos hd_le hdb hπ ω).1
/-- Measurability of `ω ↦ policyWallClockTime N h d_dur π ω` on a countable discrete state space. -/
theorem measurable_policyWallClockTime {C : Type*} [Countable C] [MeasurableSpace C]
    [MeasurableSingletonClass C] {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) (d_dur : (Fin m → ℝ) → C → ℝ)
    {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) :
    Measurable (policyWallClockTime N h d_dur π) :=
  measurable_of_congr_prefix (⌊rMax N h q_max⌋₊ + 1) fun heq ↦
    policyWallClockTime_congr_prefix hass d_dur hπ heq
/-- Bochner integrability of `policyWallClockTime` under any finite path measure. -/
theorem integrable_policyWallClockTime {C : Type*} [Countable C] [MeasurableSpace C]
    [MeasurableSingletonClass C] {P : Measure (ℕ → C)} [IsFiniteMeasure P] {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) (hd : CommDelayAssump m q_max h d_dur)
    {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) :
    Integrable (policyWallClockTime N h d_dur π) P := by
  obtain ⟨d_min, d_max, hd_pos, hd_le, hdb⟩ := hd.bounded_pos
  exact integrable_of_congr_prefix_mem_Icc (⌊rMax N h q_max⌋₊ + 1)
    (fun heq ↦ policyWallClockTime_congr_prefix hass d_dur hπ heq)
    (mul_pos hass.rMin_pos hd_pos).le (policyWallClockTime_mem_Icc hass hd_pos hd_le hdb hπ)

/-- Optimal sample-path wall-clock time `inf_{q_seq ⊆ [0, q_max]^m} T_ε(q_seq, ω)` along `ω`. -/
def optPathWallClockTime {C : Type*} {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (q_max : ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (ω : ℕ → C) : ℝ :=
  sInf ((fun q_seq : ℕ → Fin m → ℝ ↦ wallClockTimeFixed d_dur q_seq ω (minConvRound N h q_seq)) ''
    {q_seq | ∀ k, q_seq k ∈ CompVecSet m q_max})
/-- Unfolded definition of `optPathWallClockTime`. -/
theorem optPathWallClockTime_def {C : Type*} {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (q_max : ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (ω : ℕ → C) :
    optPathWallClockTime N h q_max d_dur ω = sInf
      ((fun q_seq : ℕ → Fin m → ℝ ↦ wallClockTimeFixed d_dur q_seq ω (minConvRound N h q_seq)) ''
        {q_seq | ∀ k, q_seq k ∈ CompVecSet m q_max}) := rfl
private lemma bddBelow_wallClockTimeFixed_image {C : Type*} {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) (hd : CommDelayAssump m q_max h d_dur) (ω : ℕ → C) :
    BddBelow ((fun q_seq : ℕ → Fin m → ℝ ↦
      wallClockTimeFixed d_dur q_seq ω (minConvRound N h q_seq)) ''
      {q_seq | ∀ k, q_seq k ∈ CompVecSet m q_max}) := by
  obtain ⟨d_min, d_max, hd_pos, hd_le, hdb⟩ := hd.bounded_pos
  exact ⟨rMin N h * d_min, Set.forall_mem_image.2 fun _ hq ↦
    (wallClockTimeFixed_minConvRound_mem_Icc hass hd_pos hd_le hdb hq ω).1⟩
/-- `optPathWallClockTime` is bounded above by the wall-clock time of any valid `q_seq`. -/
theorem optPathWallClockTime_le_wallClockTimeFixed {C : Type*} {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) (hd : CommDelayAssump m q_max h d_dur)
    {q_seq : ℕ → Fin m → ℝ} (hq : ∀ k, q_seq k ∈ CompVecSet m q_max) (ω : ℕ → C) :
    optPathWallClockTime N h q_max d_dur ω ≤
      wallClockTimeFixed d_dur q_seq ω (minConvRound N h q_seq) :=
  csInf_le (bddBelow_wallClockTimeFixed_image hass hd ω) ⟨q_seq, hq, rfl⟩
/-- `optPathWallClockTime` is bounded above by `policyWallClockTime` for any stationary `π`. -/
theorem optPathWallClockTime_le_policyWallClockTime {C : Type*} {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) (hd : CommDelayAssump m q_max h d_dur)
    {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) (ω : ℕ → C) :
    optPathWallClockTime N h q_max d_dur ω ≤ policyWallClockTime N h d_dur π ω :=
  optPathWallClockTime_le_wallClockTimeFixed hass hd (fun k ↦ hπ (ω k)) ω
/-- Sample-path infimum over arbitrary compression sequences equals infimum over stationary
policies. -/
theorem optPathWallClockTime_eq_sInf_stationaryPolicy {C : Type*} {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) (hd : CommDelayAssump m q_max h d_dur) (ω : ℕ → C) :
    optPathWallClockTime N h q_max d_dur ω =
      sInf ((fun π ↦ policyWallClockTime N h d_dur π ω) '' {π | IsStationaryPolicy q_max π}) := by
  obtain ⟨d_min, d_max, hd_pos, hd_le, hdb⟩ := hd.bounded_pos
  have hstat_ne := (stationaryPolicySet_nonempty (C := C) (m := m) hass.hq_max.le).image
    (fun π ↦ policyWallClockTime N h d_dur π ω)
  have hstat_bdd : BddBelow ((fun π ↦ policyWallClockTime N h d_dur π ω) ''
      {π : C → Fin m → ℝ | IsStationaryPolicy q_max π}) :=
    ⟨rMin N h * d_min, Set.forall_mem_image.2 fun _ hπ ↦
      (policyWallClockTime_mem_Icc hass hd_pos hd_le hdb hπ ω).1⟩
  have hseq_ne : ((fun q_seq : ℕ → Fin m → ℝ ↦
      wallClockTimeFixed d_dur q_seq ω (minConvRound N h q_seq)) ''
      {q_seq | ∀ k, q_seq k ∈ CompVecSet m q_max}).Nonempty :=
    ⟨_, ⟨fun _ ↦ 0, fun _ ↦ zero_mem_compVecSet hass.hq_max.le, rfl⟩⟩
  refine le_antisymm
    (le_csInf hstat_ne (Set.forall_mem_image.2 fun _ hπ ↦
      optPathWallClockTime_le_policyWallClockTime hass hd hπ ω))
    (le_csInf hseq_ne (Set.forall_mem_image.2 fun q_seq hq ↦ ?_))
  obtain ⟨π, hπ, _, hle⟩ := exists_stationaryPolicy_policyWallClockTime_le hass hd ω hq
  exact (csInf_le hstat_bdd ⟨π, hπ, rfl⟩).trans hle
/-- `optPathWallClockTime` depends only on the prefix up to round `⌊rMax N h q_max⌋₊ + 1`. -/
theorem optPathWallClockTime_congr_prefix {C : Type*} {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ}
    {h : ℝ → ℝ} (hass : ErrorSuffStatAssump m q_max N h) (d_dur : (Fin m → ℝ) → C → ℝ)
    {ω₁ ω₂ : ℕ → C} (heq : ∀ k ≤ ⌊rMax N h q_max⌋₊ + 1, ω₁ k = ω₂ k) :
    optPathWallClockTime N h q_max d_dur ω₁ = optPathWallClockTime N h q_max d_dur ω₂ := by
  rw [optPathWallClockTime_def, optPathWallClockTime_def]; congr 1; ext y
  refine exists_congr fun q_seq ↦ and_congr_right fun hq ↦ ?_
  have hle := hass.minConvRound_le_floor_rMax_add_one hq
  dsimp only; rw [wallClockTimeFixed_def, wallClockTimeFixed_def,
    Finset.sum_congr rfl fun k hk ↦ by rw [heq k ((Finset.mem_range.mp hk).le.trans hle)]]
/-- Sample-path sandwich on `optPathWallClockTime`. -/
theorem optPathWallClockTime_mem_Icc {C : Type*} {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ}
    {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} (hass : ErrorSuffStatAssump m q_max N h)
    {d_min d_max : ℝ} (hd_pos : 0 < d_min) (hd_le : d_min ≤ d_max)
    (hdb : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_min d_max) (ω : ℕ → C) :
    optPathWallClockTime N h q_max d_dur ω ∈
      Set.Icc (rMin N h * d_min) ((rMax N h q_max + 1) * d_max) := by
  have h0 : ∀ _k : ℕ, (0 : Fin m → ℝ) ∈ CompVecSet m q_max :=
    fun _ ↦ zero_mem_compVecSet hass.hq_max.le
  have hbdd : BddBelow ((fun q_seq : ℕ → Fin m → ℝ ↦
      wallClockTimeFixed d_dur q_seq ω (minConvRound N h q_seq)) ''
      {q_seq | ∀ k, q_seq k ∈ CompVecSet m q_max}) :=
    ⟨rMin N h * d_min, Set.forall_mem_image.2 fun _ hq ↦
      (wallClockTimeFixed_minConvRound_mem_Icc hass hd_pos hd_le hdb hq ω).1⟩
  exact ⟨le_csInf ⟨_, ⟨fun _ ↦ 0, h0, rfl⟩⟩ (Set.forall_mem_image.2 fun _ hq ↦
    (wallClockTimeFixed_minConvRound_mem_Icc hass hd_pos hd_le hdb hq ω).1),
    (csInf_le hbdd ⟨fun _ ↦ 0, h0, rfl⟩).trans
      (wallClockTimeFixed_minConvRound_mem_Icc hass hd_pos hd_le hdb h0 ω).2⟩
/-- Optimal sample-path wall-clock time is strictly positive on every trajectory. -/
theorem optPathWallClockTime_pos {C : Type*} {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ}
    {d_dur : (Fin m → ℝ) → C → ℝ} (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (ω : ℕ → C) :
    0 < optPathWallClockTime N h q_max d_dur ω := by
  obtain ⟨d_min, d_max, hd_pos, hd_le, hdb⟩ := hd.bounded_pos
  exact (mul_pos hass.rMin_pos hd_pos).trans_le
    (optPathWallClockTime_mem_Icc hass hd_pos hd_le hdb ω).1
/-- Measurability of `ω ↦ optPathWallClockTime N h q_max d_dur ω` on a countable discrete space. -/
theorem measurable_optPathWallClockTime {C : Type*} [Countable C] [MeasurableSpace C]
    [MeasurableSingletonClass C] {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) (d_dur : (Fin m → ℝ) → C → ℝ) :
    Measurable (optPathWallClockTime N h q_max d_dur) :=
  measurable_of_congr_prefix (⌊rMax N h q_max⌋₊ + 1) fun heq ↦
    optPathWallClockTime_congr_prefix hass d_dur heq
/-- Bochner integrability of `optPathWallClockTime` under any finite path measure. -/
theorem integrable_optPathWallClockTime {C : Type*} [Countable C] [MeasurableSpace C]
    [MeasurableSingletonClass C] {P : Measure (ℕ → C)} [IsFiniteMeasure P] {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) (hd : CommDelayAssump m q_max h d_dur) :
    Integrable (optPathWallClockTime N h q_max d_dur) P := by
  obtain ⟨d_min, d_max, hd_pos, hd_le, hdb⟩ := hd.bounded_pos
  exact integrable_of_congr_prefix_mem_Icc (⌊rMax N h q_max⌋₊ + 1)
    (fun heq ↦ optPathWallClockTime_congr_prefix hass d_dur heq)
    (mul_pos hass.rMin_pos hd_pos).le (optPathWallClockTime_mem_Icc hass hd_pos hd_le hdb)
/-- Expected optimal sample-path wall-clock time is at most that of any stationary policy. -/
theorem integral_optPathWallClockTime_le_policyWallClockTime {C : Type*} [Countable C]
    [MeasurableSpace C] [MeasurableSingletonClass C] {P : Measure (ℕ → C)} [IsFiniteMeasure P]
    {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) (hd : CommDelayAssump m q_max h d_dur)
    {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) :
    ∫ ω, optPathWallClockTime N h q_max d_dur ω ∂P ≤
      ∫ ω, policyWallClockTime N h d_dur π ω ∂P :=
  integral_mono (integrable_optPathWallClockTime hass hd)
    (integrable_policyWallClockTime hass hd hπ)
    (optPathWallClockTime_le_policyWallClockTime hass hd hπ)
/-- Expected optimal sample-path wall-clock time is strictly positive under any probability law. -/
theorem integral_optPathWallClockTime_pos {C : Type*} [Countable C] [MeasurableSpace C]
    [MeasurableSingletonClass C] {P : Measure (ℕ → C)} [IsProbabilityMeasure P] {m : ℕ}
    {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) (hd : CommDelayAssump m q_max h d_dur) :
    0 < ∫ ω, optPathWallClockTime N h q_max d_dur ω ∂P := by
  obtain ⟨d_min, d_max, hd_pos, hd_le, hdb⟩ := hd.bounded_pos
  refine (mul_pos hass.rMin_pos hd_pos).trans_le ((by simp : rMin N h * d_min =
      ∫ _ω, rMin N h * d_min ∂P).trans_le
    (integral_mono (integrable_const _) (integrable_optPathWallClockTime hass hd) fun ω ↦
      (optPathWallClockTime_mem_Icc hass hd_pos hd_le hdb ω).1))

/-! ### 2. Offline Proxy Regularity and Existence of Optimal Stationary Policy -/

private lemma continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {t : Set α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section OfflineProxy
variable {C : Type*} [Fintype C] {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ}
  {d_dur : (Fin m → ℝ) → C → ℝ} {μ : C → ℝ}
/-- Stationary expected per-round norm `tildeR N h μ π` lies in `[rMin N h, rMax N h q_max]`. -/
theorem tildeR_mem_Icc (hass : ErrorSuffStatAssump m q_max N h)
    (hμ : ProbabilityTheory.IsProbDist μ) {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) :
    tildeR N h μ π ∈ Set.Icc (rMin N h) (rMax N h q_max) := by
  rw [tildeR_def]; refine ⟨?_, ?_⟩
  · exact (by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul] : rMin N h = _).trans_le
      (Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_left (hass.norm_vecMap_mem_Icc (hπ c)).1 (hμ.nonneg c))
  · exact (Finset.sum_le_sum fun c _ ↦
      mul_le_mul_of_nonneg_left (hass.norm_vecMap_mem_Icc (hπ c)).2 (hμ.nonneg c)).trans_eq
        (by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul])
/-- Stationary expected round duration `tildeD d_dur μ π` lies in `[d_min, d_max]`. -/
theorem tildeD_mem_Icc (hμ : ProbabilityTheory.IsProbDist μ) {d_min d_max : ℝ}
    (hdb : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_min d_max)
    {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) :
    tildeD d_dur μ π ∈ Set.Icc d_min d_max := by
  rw [tildeD_def]; refine ⟨?_, ?_⟩
  · exact (by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul] : d_min = _).trans_le
      (Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_left (hdb (π c) (hπ c) c).1 (hμ.nonneg c))
  · exact (Finset.sum_le_sum fun c _ ↦
      mul_le_mul_of_nonneg_left (hdb (π c) (hπ c) c).2 (hμ.nonneg c)).trans_eq
        (by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul])
/-- Offline proxy `wctProxy N h d_dur μ π` lies in `[rMin N h * d_min, rMax N h q_max * d_max]`. -/
theorem wctProxy_mem_Icc (hass : ErrorSuffStatAssump m q_max N h)
    (hμ : ProbabilityTheory.IsProbDist μ) {d_min d_max : ℝ} (hd_pos : 0 < d_min)
    (hdb : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_min d_max)
    {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) :
    wctProxy N h d_dur μ π ∈ Set.Icc (rMin N h * d_min) (rMax N h q_max * d_max) := by
  have hR := tildeR_mem_Icc hass hμ hπ; have hD := tildeD_mem_Icc hμ hdb hπ
  exact ⟨mul_le_mul hR.1 hD.1 hd_pos.le (hass.rMin_pos.le.trans hR.1),
    mul_le_mul hR.2 hD.2 (hd_pos.le.trans hD.1) hass.rMax_pos.le⟩
/-- Offline proxy `wctProxy N h d_dur μ π` is strictly positive for any stationary `π`. -/
theorem wctProxy_pos (hass : ErrorSuffStatAssump m q_max N h) (hd : CommDelayAssump m q_max h d_dur)
    (hμ : ProbabilityTheory.IsProbDist μ) {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) :
    0 < wctProxy N h d_dur μ π := by
  obtain ⟨d_min, _, hd_pos, _, hdb⟩ := hd.bounded_pos
  exact (mul_pos hass.rMin_pos hd_pos).trans_le (wctProxy_mem_Icc hass hμ hd_pos hdb hπ).1
/-- Coordinatewise error map `vecMap h` is continuous on `CompVecSet m q_max`. -/
theorem continuousOn_vecMap (hass : ErrorSuffStatAssump m q_max N h) :
    ContinuousOn (vecMap (m := m) h) (CompVecSet m q_max) :=
  continuousOn_pi.mpr fun j ↦ hass.h_cont.comp (continuous_apply j).continuousOn fun _ hq ↦ hq j
/-- Continuity of `tildeR N h μ` on `{π | IsStationaryPolicy q_max π}`. -/
theorem continuousOn_tildeR (hass : ErrorSuffStatAssump m q_max N h) (μ : C → ℝ) :
    ContinuousOn (tildeR N h μ) {π : C → Fin m → ℝ | IsStationaryPolicy q_max π} :=
  continuousOn_sum_finset Finset.univ fun c _ ↦ continuousOn_const.mul <|
    hass.hN.continuous.comp_continuousOn <|
      (continuousOn_vecMap hass).comp (continuous_apply c).continuousOn fun _ hπ ↦ hπ c
/-- Continuity of `tildeD d_dur μ` on `{π | IsStationaryPolicy q_max π}`. -/
theorem continuousOn_tildeD (hd : CommDelayAssump m q_max h d_dur) (μ : C → ℝ) :
    ContinuousOn (tildeD d_dur μ) {π : C → Fin m → ℝ | IsStationaryPolicy q_max π} :=
  continuousOn_sum_finset Finset.univ fun c _ ↦ continuousOn_const.mul <|
    (hd.cont c).comp (continuous_apply c).continuousOn fun _ hπ ↦ hπ c
/-- Continuity of `wctProxy N h d_dur μ` on `{π | IsStationaryPolicy q_max π}`. -/
theorem continuousOn_wctProxy (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (μ : C → ℝ) :
    ContinuousOn (wctProxy N h d_dur μ) {π : C → Fin m → ℝ | IsStationaryPolicy q_max π} :=
  (continuousOn_tildeR hass μ).mul (continuousOn_tildeD hd μ)
/-- Existence of a stationary policy minimizing `wctProxy` for any probability distribution `μ`. -/
theorem exists_isMinOn_wctProxy_of_isProbDist (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hμ : ProbabilityTheory.IsProbDist μ) :
    ∃ π_star : C → Fin m → ℝ, IsStationaryPolicy q_max π_star ∧
      IsMinOn (wctProxy N h d_dur μ) {π | IsStationaryPolicy q_max π} π_star ∧
      0 < wctProxy N h d_dur μ π_star := by
  obtain ⟨π_star, hπ, hmin⟩ := (isCompact_stationaryPolicySet q_max).exists_isMinOn
    (stationaryPolicySet_nonempty hass.hq_max.le) (continuousOn_wctProxy hass hd μ)
  exact ⟨π_star, hπ, hmin, wctProxy_pos hass hd hμ hπ⟩
/-- Existence of a stationary policy minimizing `wctProxy` under a stationary Markov network. -/
theorem exists_isMinOn_wctProxy [DecidableEq C] {M : Matrix C C ℝ}
    (hass : ErrorSuffStatAssump m q_max N h) (hd : CommDelayAssump m q_max h d_dur)
    (hM : MarkovNetworkAssump C M μ) :
    ∃ π_star : C → Fin m → ℝ, IsStationaryPolicy q_max π_star ∧
      IsMinOn (wctProxy N h d_dur μ) {π | IsStationaryPolicy q_max π} π_star ∧
      0 < wctProxy N h d_dur μ π_star :=
  exists_isMinOn_wctProxy_of_isProbDist hass hd hM.prob
end OfflineProxy

/-! ### 3. Typical Sample-Path Bounds and Expectation Sandwich -/

section TypicalAndExpectationSandwich
variable {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ} {q_max : ℝ}
  {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {μ : C → ℝ}
/-- On any trajectory whose stopping prefix is `ν`-typical (`ν ∈ [0, 1]`), `policyWallClockTime` is
at least `(1 - ν)^2 * wctProxy N h d_dur μ π`. -/
theorem policyWallClockTime_ge_on_typical (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hμ : ∀ c, 0 ≤ μ c) {ν : ℝ} (hν : ν ∈ Set.Icc 0 1)
    {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) {ω : ℕ → C}
    (htyp : IsTypicalPrefix μ ν (minConvRound N h (fun k ↦ π (ω k))) ω) :
    (1 - ν) ^ 2 * wctProxy N h d_dur μ π ≤ policyWallClockTime N h d_dur π ω := by
  set r_ε := minConvRound N h (fun k ↦ π (ω k))
  have hr_pos : 0 < (r_ε : ℝ) := Nat.cast_pos.mpr (hass.one_le_minConvRound fun k ↦ hπ (ω k))
  have hd_sum : (1 - ν) * tildeD d_dur μ π * (r_ε : ℝ) ≤ policyWallClockTime N h d_dur π ω :=
    (le_div_iff₀ hr_pos).mp
      (typical_averaging_bounds (g := fun c ↦ d_dur (π c) c) (fun c ↦ (hd.pos (hπ c) c).le) htyp).1
  have hr_ge : (1 - ν) * tildeR N h μ π ≤ (r_ε : ℝ) :=
    (typical_averaging_bounds (g := fun c ↦ N (vecMap h (π c))) (fun _ ↦ hass.hN.nonneg _)
      htyp).1.trans (hass.hasConvergedByRound_minConvRound fun k ↦ hπ (ω k)).2.le
  have hD0 : 0 ≤ tildeD d_dur μ π :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (hμ c) (hd.pos (hπ c) c).le
  calc (1 - ν) ^ 2 * wctProxy N h d_dur μ π
      = ((1 - ν) * tildeD d_dur μ π) * ((1 - ν) * tildeR N h μ π) := by rw [wctProxy_def]; ring
    _ ≤ ((1 - ν) * tildeD d_dur μ π) * (r_ε : ℝ) :=
      mul_le_mul_of_nonneg_left hr_ge (mul_nonneg (sub_nonneg.mpr hν.2) hD0)
    _ ≤ policyWallClockTime N h d_dur π ω := hd_sum
/-- When all prefixes of length `≥ ⌈rMin N h⌉₊` are `ν`-typical (`ν ∈ [0, 1]`),
`optPathWallClockTime` is at least `(1 - ν)^2 * wctProxy N h d_dur μ π_star`. -/
theorem optPathWallClockTime_ge_on_typical (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hμ : ∀ c, 0 ≤ μ c) {ν : ℝ} (hν : ν ∈ Set.Icc 0 1)
    {π_star : C → Fin m → ℝ}
    (hmin : IsMinOn (wctProxy N h d_dur μ) {π | IsStationaryPolicy q_max π} π_star) {ω : ℕ → C}
    (htyp : ∀ r' ≥ ⌈rMin N h⌉₊, IsTypicalPrefix μ ν r' ω) :
    (1 - ν) ^ 2 * wctProxy N h d_dur μ π_star ≤ optPathWallClockTime N h q_max d_dur ω := by
  rw [optPathWallClockTime_eq_sInf_stationaryPolicy hass hd ω]
  refine le_csInf ((stationaryPolicySet_nonempty hass.hq_max.le).image _)
    (Set.forall_mem_image.2 fun π hπ ↦ ?_)
  have hr_ge : ⌈rMin N h⌉₊ ≤ minConvRound N h (fun k ↦ π (ω k)) :=
    Nat.ceil_le.mpr (hass.rMin_lt_minConvRound fun k ↦ hπ (ω k)).le
  exact (mul_le_mul_of_nonneg_left (hmin hπ) (sq_nonneg _)).trans
    (policyWallClockTime_ge_on_typical hass hd hμ hν hπ (htyp _ hr_ge))
/-- When `2 * (1 + ν) / ν < rMin N h` and the stopping prefix is `ν`-typical,
`policyWallClockTime ≤ (1 + ν)^3 * wctProxy N h d_dur μ π`. -/
theorem policyWallClockTime_le_on_typical (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hμ : ∀ c, 0 ≤ μ c) {ν : ℝ} (hν : 0 < ν)
    (hr_min : 2 * (1 + ν) / ν < rMin N h) {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π)
    {ω : ℕ → C} (htyp : IsTypicalPrefix μ ν (minConvRound N h (fun k ↦ π (ω k))) ω) :
    policyWallClockTime N h d_dur π ω ≤ (1 + ν) ^ 3 * wctProxy N h d_dur μ π := by
  set r_ε := minConvRound N h (fun k ↦ π (ω k))
  have hr_pos : 0 < (r_ε : ℝ) := Nat.cast_pos.mpr (hass.one_le_minConvRound fun k ↦ hπ (ω k))
  have hd_sum : policyWallClockTime N h d_dur π ω ≤ (1 + ν) * tildeD d_dur μ π * (r_ε : ℝ) :=
    (div_le_iff₀ hr_pos).mp
      (typical_averaging_bounds (g := fun c ↦ d_dur (π c) c) (fun c ↦ (hd.pos (hπ c) c).le) htyp).2
  have hN_avg := (typical_averaging_bounds (g := fun c ↦ N (vecMap h (π c)))
    (fun _ ↦ hass.hN.nonneg _) htyp).2
  have hr_le : (r_ε : ℝ) ≤ (1 + ν) ^ 2 * tildeR N h μ π :=
    ((minConvRound_stationaryPolicy_le_one_add_mul_avg hass hν hr_min hπ ω).trans
      (mul_le_mul_of_nonneg_left hN_avg (by positivity))).trans_eq (by rw [tildeR_def]; ring)
  have hD0 : 0 ≤ tildeD d_dur μ π :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (hμ c) (hd.pos (hπ c) c).le
  exact (hd_sum.trans (mul_le_mul_of_nonneg_left hr_le (mul_nonneg (by positivity) hD0))).trans_eq
    (by rw [wctProxy_def]; ring)
omit [Fintype C] in
private def badSuffixSet (μ : C → ℝ) (ν : ℝ) (r₀ : ℕ) : Set (ℕ → C) :=
  {ω | ∃ r' ≥ r₀, ¬ IsTypicalPrefix μ ν r' ω}
omit [Fintype C] in
private lemma measurableSet_badSuffixSet [Finite C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : C → ℝ) (ν : ℝ) (r₀ : ℕ) : MeasurableSet (badSuffixSet μ ν r₀) := by
  have heq : badSuffixSet μ ν r₀ =
      ⋃ r' : ℕ, ⋃ (_ : r₀ ≤ r'), {ω | ¬ IsTypicalPrefix μ ν r' ω} := by ext ω; simp [badSuffixSet]
  rw [heq]; refine MeasurableSet.iUnion fun r' ↦ MeasurableSet.iUnion fun _ ↦ ?_
  let proj : (ℕ → C) → Fin r' → C := fun ω i ↦ ω i.1
  have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  exact hproj (Set.toFinite {x : Fin r' → C | ¬ ProbabilityTheory.IsTypicalSeq μ ν x}
    |>.countable.measurableSet)
omit [Fintype C] [DecidableEq C] in
private lemma integral_ge_of_compl_bound [MeasurableSpace C] {P : Measure (ℕ → C)}
    [IsProbabilityMeasure P] {S : Set (ℕ → C)} (hS : MeasurableSet S) {B L : ℝ}
    (hB : P.real S ≤ B) (hL : 0 ≤ L) {F : (ℕ → C) → ℝ} (hF_int : Integrable F P)
    (hF_nn : ∀ ω, 0 ≤ F ω) (hF_lo : ∀ ω ∈ Sᶜ, L ≤ F ω) :
    (1 - B) * L ≤ ∫ ω, F ω ∂P := by
  have hind_le : ∀ ω, Sᶜ.indicator (fun _ ↦ L) ω ≤ F ω := fun ω ↦ by
    by_cases hω : ω ∈ Sᶜ
    · rw [Set.indicator_of_mem hω]; exact hF_lo ω hω
    · rw [Set.indicator_of_notMem hω]; exact hF_nn ω
  calc (1 - B) * L ≤ (1 - P.real S) * L := mul_le_mul_of_nonneg_right (sub_le_sub_left hB 1) hL
    _ = ∫ ω, Sᶜ.indicator (fun _ ↦ L) ω ∂P := by
        rw [integral_indicator_const L hS.compl, probReal_compl_eq_one_sub hS, smul_eq_mul]
    _ ≤ ∫ ω, F ω ∂P := integral_mono ((integrable_const L).indicator hS.compl) hF_int hind_le
/-- Non-asymptotic expectation lower bound on `policyWallClockTime` given a tail bound `B`. -/
theorem integral_policyWallClockTime_ge [MeasurableSpace C] [MeasurableSingletonClass C]
    {P : Measure (ℕ → C)} [IsProbabilityMeasure P] (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hμ : ProbabilityTheory.IsProbDist μ) {ν B : ℝ}
    (hν : ν ∈ Set.Icc 0 1)
    (hB : P.real {ω | ∃ r' ≥ ⌈rMin N h⌉₊, ¬ IsTypicalPrefix μ ν r' ω} ≤ B)
    {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) :
    (1 - B) * (1 - ν) ^ 2 * wctProxy N h d_dur μ π ≤
      ∫ ω, policyWallClockTime N h d_dur π ω ∂P := by
  rw [mul_assoc]
  refine integral_ge_of_compl_bound (measurableSet_badSuffixSet μ ν ⌈rMin N h⌉₊) hB
    (mul_nonneg (sq_nonneg _) (wctProxy_pos hass hd hμ hπ).le)
    (integrable_policyWallClockTime hass hd hπ)
    (fun ω ↦ (policyWallClockTime_pos hass hd hπ ω).le) fun ω hω ↦ ?_
  have hr_ge : ⌈rMin N h⌉₊ ≤ minConvRound N h (fun k ↦ π (ω k)) :=
    Nat.ceil_le.mpr (hass.rMin_lt_minConvRound fun k ↦ hπ (ω k)).le
  exact policyWallClockTime_ge_on_typical hass hd hμ.nonneg hν hπ
    (by_contra fun hnot ↦ hω ⟨_, hr_ge, hnot⟩)
/-- Non-asymptotic expectation lower bound on `optPathWallClockTime` given a tail bound `B`. -/
theorem integral_optPathWallClockTime_ge [MeasurableSpace C] [MeasurableSingletonClass C]
    {P : Measure (ℕ → C)} [IsProbabilityMeasure P] (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hμ : ProbabilityTheory.IsProbDist μ) {ν B : ℝ}
    (hν : ν ∈ Set.Icc 0 1)
    (hB : P.real {ω | ∃ r' ≥ ⌈rMin N h⌉₊, ¬ IsTypicalPrefix μ ν r' ω} ≤ B)
    {π_star : C → Fin m → ℝ} (hπ_star : IsStationaryPolicy q_max π_star)
    (hmin : IsMinOn (wctProxy N h d_dur μ) {π | IsStationaryPolicy q_max π} π_star) :
    (1 - B) * (1 - ν) ^ 2 * wctProxy N h d_dur μ π_star ≤
      ∫ ω, optPathWallClockTime N h q_max d_dur ω ∂P := by
  rw [mul_assoc]
  exact integral_ge_of_compl_bound (measurableSet_badSuffixSet μ ν ⌈rMin N h⌉₊) hB
    (mul_nonneg (sq_nonneg _) (wctProxy_pos hass hd hμ hπ_star).le)
    (integrable_optPathWallClockTime hass hd) (fun ω ↦ (optPathWallClockTime_pos hass hd ω).le)
    fun ω hω ↦ optPathWallClockTime_ge_on_typical hass hd hμ.nonneg hν hmin fun r' hr' ↦
      by_contra fun hnot ↦ hω ⟨r', hr', hnot⟩
/-- Non-asymptotic expectation upper bound on `policyWallClockTime` given a tail bound `B`. -/
theorem integral_policyWallClockTime_le [MeasurableSpace C] [MeasurableSingletonClass C]
    {P : Measure (ℕ → C)} [IsProbabilityMeasure P] (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hμ : ProbabilityTheory.IsProbDist μ)
    {d_min d_max : ℝ} (hd_pos : 0 < d_min) (hd_le : d_min ≤ d_max)
    (hdb : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_min d_max)
    {ν B : ℝ} (hν : 0 < ν) (hr_min : 2 * (1 + ν) / ν < rMin N h)
    (hB : P.real {ω | ∃ r' ≥ ⌈rMin N h⌉₊, ¬ IsTypicalPrefix μ ν r' ω} ≤ B)
    {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) :
    ∫ ω, policyWallClockTime N h d_dur π ω ∂P ≤
      (1 + ν) ^ 3 * wctProxy N h d_dur μ π + B * ((rMax N h q_max + 1) * d_max) := by
  set S := badSuffixSet μ ν ⌈rMin N h⌉₊
  have hS_meas : MeasurableSet S := measurableSet_badSuffixSet μ ν ⌈rMin N h⌉₊
  set U := (rMax N h q_max + 1) * d_max
  have hU_pos : 0 < U := mul_pos (by linarith [hass.rMax_pos]) (hd_pos.trans_le hd_le)
  have hW_pos : 0 < (1 + ν) ^ 3 * wctProxy N h d_dur μ π :=
    mul_pos (by positivity) (wctProxy_pos hass hd hμ hπ)
  have hpt : ∀ ω, policyWallClockTime N h d_dur π ω ≤
      (1 + ν) ^ 3 * wctProxy N h d_dur μ π + S.indicator (fun _ ↦ U) ω := fun ω ↦ by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      linarith [(policyWallClockTime_mem_Icc hass hd_pos hd_le hdb hπ ω).2, hW_pos.le]
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hr_ge : ⌈rMin N h⌉₊ ≤ minConvRound N h (fun k ↦ π (ω k)) :=
        Nat.ceil_le.mpr (hass.rMin_lt_minConvRound fun k ↦ hπ (ω k)).le
      exact policyWallClockTime_le_on_typical hass hd hμ.nonneg hν hr_min hπ
        (by_contra fun hnot ↦ hω ⟨_, hr_ge, hnot⟩)
  have hint_rhs : Integrable (fun ω ↦ (1 + ν) ^ 3 * wctProxy N h d_dur μ π +
      S.indicator (fun _ ↦ U) ω) P :=
    (integrable_const _).add ((integrable_const U).indicator hS_meas)
  have h1 : ∫ ω, policyWallClockTime N h d_dur π ω ∂P ≤
      (1 + ν) ^ 3 * wctProxy N h d_dur μ π + P.real S * U :=
    (integral_mono (integrable_policyWallClockTime hass hd hπ) hint_rhs hpt).trans_eq
      (by rw [integral_add (integrable_const _) ((integrable_const U).indicator hS_meas),
        integral_const, probReal_univ, one_smul, integral_indicator_const U hS_meas, smul_eq_mul])
  have hSU : P.real S * U ≤ B * U := mul_le_mul_of_nonneg_right hB hU_pos.le
  linarith
end TypicalAndExpectationSandwich

/-! ### 4. Asymptotic Proxy Accuracy and Stationary Policy Optimality -/

private lemma pow_mul_exp_neg_le {α z : ℝ} (hα : 0 < α) (hz : 0 < z) (n : ℕ) :
    z ^ n * Real.exp (-α * z) ≤ (((n + 1 : ℕ) : ℝ) / α) ^ (n + 1) / z := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hstep : (α * z / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) ≤ Real.exp (α * z) :=
    (pow_le_pow_left₀ (by positivity) ((by linarith : α * z / ((n + 1 : ℕ) : ℝ) ≤
        α * z / ((n + 1 : ℕ) : ℝ) + 1).trans (Real.add_one_le_exp _)) (n + 1)).trans_eq
      (by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne'])
  rw [le_div_iff₀ hz]
  have hmul := mul_le_mul_of_nonneg_left hstep
    (mul_nonneg (pow_nonneg (div_nonneg hn_pos.le hα.le) (n + 1)) (Real.exp_pos (-α * z)).le)
  have hlhs : (((n + 1 : ℕ) : ℝ) / α) ^ (n + 1) * Real.exp (-α * z) *
      (α * z / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) = z ^ n * Real.exp (-α * z) * z := by
    rw [mul_right_comm, ← mul_pow, show (((n + 1 : ℕ) : ℝ) / α) * (α * z / ((n + 1 : ℕ) : ℝ)) = z by
      field_simp [hα.ne', hn_pos.ne'], pow_succ]; ring
  have hrhs : (((n + 1 : ℕ) : ℝ) / α) ^ (n + 1) * Real.exp (-α * z) * Real.exp (α * z) =
      (((n + 1 : ℕ) : ℝ) / α) ^ (n + 1) := by
    rw [mul_assoc, ← Real.exp_add, show -α * z + α * z = 0 by ring, Real.exp_zero, mul_one]
  linarith
private lemma lo_factor_bound {δ δ₀ B : ℝ} (hδ : δ₀ ≤ δ) (hhalf : δ₀ ≤ 1 / 2)
    (hB0 : 0 ≤ B) (hB : B ≤ δ₀ / 2) : 1 - δ ≤ (1 - B) * (1 - δ₀ / 16) ^ 2 := by
  nlinarith [sq_nonneg (δ₀ / 16)]
private lemma up_cubic_bound {δ₀ : ℝ} (h0 : 0 ≤ δ₀) (hhalf : δ₀ ≤ 1 / 2) :
    (1 + δ₀ / 16) ^ 3 ≤ 1 + δ₀ / 2 := by
  set ν := δ₀ / 16; have hν0 : 0 ≤ ν := by positivity
  have hν1 : ν ≤ 1 := by dsimp only [ν]; linarith
  have hν2 : ν ^ 2 ≤ ν := by nlinarith
  have hν3 : ν ^ 3 ≤ ν := by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hν2 hν0]
  have heq : 16 * ν = δ₀ := by dsimp only [ν]; ring
  nlinarith [show (1 + ν) ^ 3 = 1 + 3 * ν + 3 * ν ^ 2 + ν ^ 3 by ring]
private lemma exists_rpow_inv_threshold {p₁ : ℝ} (hp₁ : 0 < p₁) (Z₁ Z₂ Z₃ : ℝ) :
    ∃ ε_z > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_z →
      Z₁ ≤ 1 / ε ^ p₁ ∧ Z₂ ≤ 1 / ε ^ p₁ ∧ Z₃ ≤ 1 / ε ^ p₁ ∧ 1 ≤ 1 / ε ^ p₁ := by
  set Z_th := max (max Z₁ Z₂) (max Z₃ 1)
  have hZ_pos : 0 < Z_th := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  set ε_z := (1 / Z_th) ^ (1 / p₁)
  refine ⟨ε_z, Real.rpow_pos_of_pos (div_pos zero_lt_one hZ_pos) _, fun {ε} hε hle ↦ ?_⟩
  have hZ_le : Z_th ≤ 1 / ε ^ p₁ := (le_one_div hZ_pos (Real.rpow_pos_of_pos hε p₁)).mpr <|
    (Real.rpow_le_rpow hε.le hle hp₁.le).trans_eq
      (by rw [← Real.rpow_mul (div_nonneg zero_le_one hZ_pos.le), one_div_mul_cancel hp₁.ne',
        Real.rpow_one])
  exact ⟨((le_max_left Z₁ Z₂).trans (le_max_left _ _)).trans hZ_le,
    ((le_max_right Z₁ Z₂).trans (le_max_left _ _)).trans hZ_le,
    ((le_max_left Z₃ 1).trans (le_max_right _ _)).trans hZ_le,
    ((le_max_right Z₃ 1).trans (le_max_right _ _)).trans hZ_le⟩
private lemma tail_ratio_algebra {κ₁ c₁ c₂ d_min d_max α δ₀ r_min r_max z M_K B : ℝ} {K : ℕ}
    (hκ₁ : 0 < κ₁) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd_pos : 0 < d_min) (hd_max_pos : 0 < d_max)
    (hδ₀ : 0 < δ₀) (hz_pos : 0 < z) (hz1 : 1 ≤ z) (hr_min : c₁ * z ≤ r_min) (hr_max : 0 < r_max)
    (hr_max_zK : r_max + 1 ≤ (c₂ + 1) * z ^ K) (hB_exp : B ≤ κ₁ * Real.exp (-α * z))
    (hK_bound : z ^ K * Real.exp (-α * z) ≤ M_K / z)
    (hz₃ : 2 * κ₁ * ((c₂ + 1) * d_max / (c₁ * d_min)) * M_K / δ₀ + 1 ≤ z) :
    B * ((r_max + 1) * d_max) ≤ (δ₀ / 2) * (r_min * d_min) := by
  set C_r := (c₂ + 1) * d_max / (c₁ * d_min); have hCr_pos : 0 < C_r := by positivity
  have hrMin_c₁ : c₁ * d_min ≤ r_min * d_min :=
    mul_le_mul_of_nonneg_right ((by nlinarith : c₁ ≤ c₁ * z).trans hr_min) hd_pos.le
  have hnum_le : B * ((r_max + 1) * d_max) ≤ (κ₁ * C_r * M_K / z) * (c₁ * d_min) := by
    calc B * ((r_max + 1) * d_max)
        ≤ (κ₁ * Real.exp (-α * z)) * ((c₂ + 1) * z ^ K * d_max) :=
          mul_le_mul hB_exp (mul_le_mul_of_nonneg_right hr_max_zK hd_max_pos.le)
            (mul_pos (by linarith) hd_max_pos).le (by positivity)
      _ = κ₁ * ((c₂ + 1) * d_max) * (z ^ K * Real.exp (-α * z)) := by ring
      _ ≤ κ₁ * ((c₂ + 1) * d_max) * (M_K / z) :=
          mul_le_mul_of_nonneg_left hK_bound (by positivity)
      _ = (κ₁ * C_r * M_K / z) * (c₁ * d_min) := by
          dsimp only [C_r]; field_simp [hc₁.ne', hd_pos.ne', hz_pos.ne']
  have hcoef_le : κ₁ * C_r * M_K / z ≤ δ₀ / 2 := by
    rw [div_le_iff₀ hz_pos]
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 2 * κ₁ * C_r * M_K / δ₀ ≤ z)
      (half_pos hδ₀).le
    rwa [show δ₀ / 2 * (2 * κ₁ * C_r * M_K / δ₀) = κ₁ * C_r * M_K by field_simp [hδ₀.ne']] at hmul
  have hMK_nn : 0 ≤ M_K := by
    have h := mul_le_mul_of_nonneg_right
      ((mul_nonneg (pow_nonneg hz_pos.le K) (Real.exp_pos _).le).trans hK_bound) hz_pos.le
    rwa [zero_mul, div_mul_cancel₀ _ hz_pos.ne'] at h
  exact hnum_le.trans (mul_le_mul hcoef_le hrMin_c₁ (by positivity) (by positivity))

section AsymptoticMain
variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
  {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h_fam : ℝ → ℝ → ℝ}
  {d_dur : (Fin m → ℝ) → C → ℝ} {M : Matrix C C ℝ} {μ : C → ℝ}
private lemma exists_asymptotic_wct_sandwich (hasymp : AsymptoticConvAssump m q_max N h_fam)
    {ε_d : ℝ} (hε_d : 0 < ε_d) (hd : ∀ ε ∈ Set.Ioc 0 ε_d, CommDelayAssump m q_max (h_fam ε) d_dur)
    (hM : MarkovNetworkAssump C M μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε_th > 0, ∀ ε ∈ Set.Ioc 0 ε_th,
      ErrorSuffStatAssump m q_max N (h_fam ε) ∧ CommDelayAssump m q_max (h_fam ε) d_dur ∧
      (∀ {π : C → Fin m → ℝ}, IsStationaryPolicy q_max π →
        (1 - δ) * wctProxy N (h_fam ε) d_dur μ π ≤
          ∫ ω, policyWallClockTime N (h_fam ε) d_dur π ω ∂hM.networkChainLaw ∧
        ∫ ω, policyWallClockTime N (h_fam ε) d_dur π ω ∂hM.networkChainLaw ≤
          (1 + δ) * wctProxy N (h_fam ε) d_dur μ π) ∧
      (∀ {π_star : C → Fin m → ℝ}, IsStationaryPolicy q_max π_star →
        IsMinOn (wctProxy N (h_fam ε) d_dur μ) {π | IsStationaryPolicy q_max π} π_star →
        (1 - δ) * wctProxy N (h_fam ε) d_dur μ π_star ≤
          ∫ ω, optPathWallClockTime N (h_fam ε) q_max d_dur ω ∂hM.networkChainLaw) := by
  obtain ⟨p₁, p₂, c₁, c₂, ε₀, hp₁, hp₂, hc₁, hc₂, hε₀, hb⟩ := hasymp.exists_bounds
  obtain ⟨d_min, d_max, hd_pos, hd_le, hdb⟩ := (hd ε_d ⟨hε_d, le_rfl⟩).bounded_pos
  have hd_max_pos : 0 < d_max := hd_pos.trans_le hd_le
  obtain ⟨κ₁, hκ₁, κ₂, hκ₂, herg⟩ := ergodicity_uniform_typical_tail hM
  set δ₀ := min δ (1 / 2); have hδ₀_pos : 0 < δ₀ := lt_min hδ (by norm_num)
  have hν_pos : 0 < δ₀ / 16 := by positivity
  have hν_mem : δ₀ / 16 ∈ Set.Icc 0 1 := ⟨hν_pos.le, by linarith [min_le_right δ (1 / 2)]⟩
  have hα_pos : 0 < κ₂ * (δ₀ / 16) ^ 2 * c₁ := by positivity
  obtain ⟨ε_z, hε_z_pos, hz_bounds⟩ := exists_rpow_inv_threshold hp₁
    (2 * (1 + δ₀ / 16) / (δ₀ / 16 * c₁) + 1) (2 * κ₁ * (1 / (κ₂ * (δ₀ / 16) ^ 2 * c₁)) / δ₀ + 1)
    (2 * κ₁ * ((c₂ + 1) * d_max / (c₁ * d_min)) *
      ((((⌈p₂ / p₁⌉₊ + 1 : ℕ) : ℝ) / (κ₂ * (δ₀ / 16) ^ 2 * c₁)) ^ (⌈p₂ / p₁⌉₊ + 1)) / δ₀ + 1)
  refine ⟨min (min ε₀ ε_d) (min 1 ε_z),
    lt_min (lt_min hε₀ hε_d) (lt_min zero_lt_one hε_z_pos), fun ε hε ↦ ?_⟩
  obtain ⟨hass, hr_lo, hr_hi⟩ := hb ε ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hd_ε := hd ε ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hε_1 : ε ≤ 1 := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hz₁, hz₂, hz₃, hz1⟩ :=
    hz_bounds hε.1 (hε.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hz_pos : 0 < 1 / ε ^ p₁ := one_div_pos.mpr (Real.rpow_pos_of_pos hε.1 p₁)
  have hrMin_ge : c₁ * (1 / ε ^ p₁) ≤ rMin N (h_fam ε) := by simpa [div_eq_mul_inv] using hr_lo
  have hrMin_gt_thr : 2 * (1 + δ₀ / 16) / (δ₀ / 16) < rMin N (h_fam ε) := by
    have h := mul_lt_mul_of_pos_left (by linarith : 2 * (1 + δ₀ / 16) / (δ₀ / 16 * c₁) <
      1 / ε ^ p₁) hc₁
    rw [show c₁ * (2 * (1 + δ₀ / 16) / (δ₀ / 16 * c₁)) = 2 * (1 + δ₀ / 16) / (δ₀ / 16) by
      field_simp [hν_pos.ne', hc₁.ne']] at h
    exact h.trans_le hrMin_ge
  set B := κ₁ * Real.exp (-κ₂ * (δ₀ / 16) ^ 2 * rMin N (h_fam ε))
  have htail_le_B : (hM.networkChainLaw).real
      {ω | ∃ r' ≥ ⌈rMin N (h_fam ε)⌉₊, ¬ IsTypicalPrefix μ (δ₀ / 16) r' ω} ≤ B :=
    (herg hν_pos ⌈rMin N (h_fam ε)⌉₊).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by
        nlinarith [Nat.le_ceil (rMin N (h_fam ε)), show 0 ≤ κ₂ * (δ₀ / 16) ^ 2 by positivity]))
      hκ₁.le)
  have hB_exp : B ≤ κ₁ * Real.exp (-(κ₂ * (δ₀ / 16) ^ 2 * c₁) * (1 / ε ^ p₁)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [hrMin_ge, show 0 ≤ κ₂ * (δ₀ / 16) ^ 2 by positivity])) hκ₁.le
  have hB_half : B ≤ δ₀ / 2 := by
    have h0 := pow_mul_exp_neg_le hα_pos hz_pos 0
    simp only [pow_zero, one_mul, Nat.zero_add, Nat.cast_one, pow_one] at h0
    refine ((hB_exp.trans (mul_le_mul_of_nonneg_left h0 hκ₁.le)).trans_eq
      (mul_div_assoc _ _ _).symm).trans ((div_le_iff₀ hz_pos).mpr ?_)
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : 2 * κ₁ * (1 / (κ₂ * (δ₀ / 16) ^ 2 * c₁)) / δ₀ ≤ 1 / ε ^ p₁)
      (half_pos hδ₀_pos).le
    rwa [show δ₀ / 2 * (2 * κ₁ * (1 / (κ₂ * (δ₀ / 16) ^ 2 * c₁)) / δ₀) =
      κ₁ * (1 / (κ₂ * (δ₀ / 16) ^ 2 * c₁)) by field_simp [hδ₀_pos.ne']] at hmul
  have hlo_f : 1 - δ ≤ (1 - B) * (1 - δ₀ / 16) ^ 2 :=
    lo_factor_bound (min_le_left _ _) (min_le_right _ _) (by positivity) hB_half
  have hrMax_zK : rMax N (h_fam ε) q_max + 1 ≤ (c₂ + 1) * (1 / ε ^ p₁) ^ ⌈p₂ / p₁⌉₊ := by
    have h1_le : 1 ≤ 1 / ε ^ p₂ := (one_le_div (Real.rpow_pos_of_pos hε.1 p₂)).mpr
      (Real.rpow_le_one hε.1.le hε_1 hp₂.le)
    have hinv_le : 1 / ε ^ p₂ ≤ (1 / ε ^ p₁) ^ ⌈p₂ / p₁⌉₊ := by
      have hdiv := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hε.1 ((⌈p₂ / p₁⌉₊ : ℝ) * p₁))
        (Real.rpow_le_rpow_of_exponent_ge hε.1 hε_1 ((div_le_iff₀ hp₁).mp (Nat.le_ceil (p₂ / p₁))))
      rwa [mul_comm (⌈p₂ / p₁⌉₊ : ℝ) p₁, Real.rpow_mul hε.1.le, Real.rpow_natCast,
        ← _root_.one_div_pow] at hdiv
    exact (add_le_add hr_hi h1_le).trans ((by ring : _ = (c₂ + 1) * (1 / ε ^ p₂)).trans_le
      (mul_le_mul_of_nonneg_left hinv_le (by positivity)))
  have htail_ratio := tail_ratio_algebra hκ₁ hc₁ hc₂ hd_pos hd_max_pos hδ₀_pos hz_pos hz1
    hrMin_ge hass.rMax_pos hrMax_zK hB_exp (pow_mul_exp_neg_le hα_pos hz_pos ⌈p₂ / p₁⌉₊) hz₃
  have hup_c := up_cubic_bound hδ₀_pos.le (min_le_right _ _)
  refine ⟨hass, hd_ε, fun {π} hπ ↦ ⟨?_, ?_⟩, fun {π_star} hπ_star hmin ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_right hlo_f (wctProxy_pos hass hd_ε hM.prob hπ).le).trans
      (integral_policyWallClockTime_ge hass hd_ε hM.prob hν_mem htail_le_B hπ)
  · have htail_w := htail_ratio.trans (mul_le_mul_of_nonneg_left
      (wctProxy_mem_Icc hass hM.prob hd_pos hdb hπ).1 (by positivity))
    refine (integral_policyWallClockTime_le hass hd_ε hM.prob hd_pos hd_le hdb hν_pos
      hrMin_gt_thr htail_le_B hπ).trans ?_
    have hw_nn := (wctProxy_pos hass hd_ε hM.prob hπ).le
    linarith [mul_le_mul_of_nonneg_right hup_c hw_nn,
      mul_le_mul_of_nonneg_right (min_le_left δ (1 / 2)) hw_nn]
  · exact (mul_le_mul_of_nonneg_right hlo_f (wctProxy_pos hass hd_ε hM.prob hπ_star).le).trans
      (integral_optPathWallClockTime_ge hass hd_ε hM.prob hν_mem htail_le_B hπ_star hmin)
/-- Uniform asymptotic accuracy of `wctProxy` over `(0, ε_th]` and all stationary policies `π`. -/
theorem expected_policyWallClockTime_approx (hasymp : AsymptoticConvAssump m q_max N h_fam)
    {ε_d : ℝ} (hε_d : 0 < ε_d) (hd : ∀ ε ∈ Set.Ioc 0 ε_d, CommDelayAssump m q_max (h_fam ε) d_dur)
    (hM : MarkovNetworkAssump C M μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε_th > 0, ∀ ε ∈ Set.Ioc 0 ε_th, ∀ {π : C → Fin m → ℝ}, IsStationaryPolicy q_max π →
      1 - δ ≤ (∫ ω, policyWallClockTime N (h_fam ε) d_dur π ω ∂hM.networkChainLaw) /
          wctProxy N (h_fam ε) d_dur μ π ∧
        (∫ ω, policyWallClockTime N (h_fam ε) d_dur π ω ∂hM.networkChainLaw) /
          wctProxy N (h_fam ε) d_dur μ π ≤ 1 + δ := by
  obtain ⟨ε_th, hε_th, hmain⟩ := exists_asymptotic_wct_sandwich hasymp hε_d hd hM hδ
  refine ⟨ε_th, hε_th, fun ε hε {π} hπ ↦ ?_⟩; obtain ⟨hass, hd_ε, hpol, _⟩ := hmain ε hε
  have hw_pos := wctProxy_pos hass hd_ε hM.prob hπ
  exact ⟨(le_div_iff₀ hw_pos).mpr (hpol hπ).1, (div_le_iff₀ hw_pos).mpr (hpol hπ).2⟩
/-- As `ε → 0⁺`, `(∫ policyWallClockTime) / wctProxy → 1` along any stationary policy family. -/
theorem tendsto_expected_policyWallClockTime_div_wctProxy
    (hasymp : AsymptoticConvAssump m q_max N h_fam) {ε_d : ℝ} (hε_d : 0 < ε_d)
    (hd : ∀ ε ∈ Set.Ioc 0 ε_d, CommDelayAssump m q_max (h_fam ε) d_dur)
    (hM : MarkovNetworkAssump C M μ) {π_fam : ℝ → C → Fin m → ℝ}
    (hπ : ∀ ε > 0, IsStationaryPolicy q_max (π_fam ε)) :
    Tendsto (fun ε ↦ (∫ ω, policyWallClockTime N (h_fam ε) d_dur (π_fam ε) ω ∂hM.networkChainLaw) /
      wctProxy N (h_fam ε) d_dur μ (π_fam ε)) (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨ε_th, hε_th, happrox⟩ :=
    expected_policyWallClockTime_approx hasymp hε_d hd hM (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT hε_th] with ε hε
  obtain ⟨hlo, hhi⟩ := happrox ε ⟨hε.1, hε.2.le⟩ (hπ ε hε.1)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
/-- Asymptotic optimality of stationary policies: on `(0, ε_th]`, a proxy-minimizing stationary
`π_star` achieves expected wall-clock time within `1 + δ` of `∫ optPathWallClockTime`. -/
theorem asymptotically_optimal_stationaryPolicy (hasymp : AsymptoticConvAssump m q_max N h_fam)
    {ε_d : ℝ} (hε_d : 0 < ε_d) (hd : ∀ ε ∈ Set.Ioc 0 ε_d, CommDelayAssump m q_max (h_fam ε) d_dur)
    (hM : MarkovNetworkAssump C M μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε_th > 0, ∀ ε ∈ Set.Ioc 0 ε_th, ∃ π_star : C → Fin m → ℝ,
      IsStationaryPolicy q_max π_star ∧
      IsMinOn (wctProxy N (h_fam ε) d_dur μ) {π | IsStationaryPolicy q_max π} π_star ∧
      (1 - δ) * wctProxy N (h_fam ε) d_dur μ π_star ≤
        ∫ ω, optPathWallClockTime N (h_fam ε) q_max d_dur ω ∂hM.networkChainLaw ∧
      ∫ ω, optPathWallClockTime N (h_fam ε) q_max d_dur ω ∂hM.networkChainLaw ≤
        ∫ ω, policyWallClockTime N (h_fam ε) d_dur π_star ω ∂hM.networkChainLaw ∧
      ∫ ω, policyWallClockTime N (h_fam ε) d_dur π_star ω ∂hM.networkChainLaw ≤
        (1 + δ) * wctProxy N (h_fam ε) d_dur μ π_star ∧
      (∫ ω, policyWallClockTime N (h_fam ε) d_dur π_star ω ∂hM.networkChainLaw) /
        (∫ ω, optPathWallClockTime N (h_fam ε) q_max d_dur ω ∂hM.networkChainLaw) ≤ 1 + δ := by
  set δ₁ := min (δ / 4) (1 / 2); have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by norm_num)
  have hδ₁_le_qtr : δ₁ ≤ δ / 4 := min_le_left _ _; have hδ₁_le_half : δ₁ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨ε_th, hε_th, hmain⟩ := exists_asymptotic_wct_sandwich hasymp hε_d hd hM hδ₁_pos
  refine ⟨ε_th, hε_th, fun ε hε ↦ ?_⟩; obtain ⟨hass, hd_ε, hpol, hopt⟩ := hmain ε hε
  obtain ⟨π_star, hπ_star, hmin, hw_pos⟩ := exists_isMinOn_wctProxy hass hd_ε hM
  have hopt_lo₁ := hopt hπ_star hmin; have hpol_hi₁ := (hpol hπ_star).2
  have hopt_pos := integral_optPathWallClockTime_pos (P := hM.networkChainLaw) hass hd_ε
  have hratio_le : (∫ ω, policyWallClockTime N (h_fam ε) d_dur π_star ω ∂hM.networkChainLaw) /
      (∫ ω, optPathWallClockTime N (h_fam ε) q_max d_dur ω ∂hM.networkChainLaw) ≤ 1 + δ := by
    rw [div_le_iff₀ hopt_pos]
    have hcoef : 1 + δ₁ ≤ (1 + δ) * (1 - δ₁) :=
      (by nlinarith [sq_nonneg δ₁] : 1 + δ₁ ≤ (1 + 4 * δ₁) * (1 - δ₁)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    exact hpol_hi₁.trans (((mul_le_mul_of_nonneg_right hcoef hw_pos.le).trans_eq
      (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left hopt_lo₁ (by positivity)))
  exact ⟨π_star, hπ_star, hmin,
    (mul_le_mul_of_nonneg_right (by linarith) hw_pos.le).trans hopt_lo₁,
    integral_optPathWallClockTime_le_policyWallClockTime hass hd_ε hπ_star,
    hpol_hi₁.trans (mul_le_mul_of_nonneg_right (by linarith) hw_pos.le), hratio_le⟩
/-- As `ε → 0⁺`, the ratio of minimum stationary expected wall-clock time to
`∫ optPathWallClockTime` converges to `1`. -/
theorem tendsto_inf_stationaryPolicy_optRatio_nhds_one
    (hasymp : AsymptoticConvAssump m q_max N h_fam) {ε_d : ℝ} (hε_d : 0 < ε_d)
    (hd : ∀ ε ∈ Set.Ioc 0 ε_d, CommDelayAssump m q_max (h_fam ε) d_dur)
    (hM : MarkovNetworkAssump C M μ) :
    Tendsto (fun ε ↦
      sInf ((fun π ↦ ∫ ω, policyWallClockTime N (h_fam ε) d_dur π ω ∂hM.networkChainLaw) ''
        {π | IsStationaryPolicy q_max π}) /
      (∫ ω, optPathWallClockTime N (h_fam ε) q_max d_dur ω ∂hM.networkChainLaw))
      (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro δ hδ; obtain ⟨ε₀, hε₀, hass_only⟩ := hasymp.exists_rMin_gt 0
  obtain ⟨ε_th, hε_th, hopt_thm⟩ :=
    asymptotically_optimal_stationaryPolicy hasymp hε_d hd hM (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hε₀ hε_d) hε_th)] with ε hε
  have hass := (hass_only ε ⟨hε.1, hε.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩).1
  have hd_ε := hd ε ⟨hε.1, hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨π_star, hπ_star, _, _, _, _, hratio_hi⟩ :=
    hopt_thm ε ⟨hε.1, hε.2.le.trans (min_le_right _ _)⟩
  set E_opt := ∫ ω, optPathWallClockTime N (h_fam ε) q_max d_dur ω ∂hM.networkChainLaw
  have hE_pos : 0 < E_opt := integral_optPathWallClockTime_pos hass hd_ε
  set S_img := (fun π ↦ ∫ ω, policyWallClockTime N (h_fam ε) d_dur π ω ∂hM.networkChainLaw) ''
    {π | IsStationaryPolicy q_max π}
  have hbdd : BddBelow S_img := ⟨E_opt, Set.forall_mem_image.2 fun _ hπ ↦
    integral_optPathWallClockTime_le_policyWallClockTime hass hd_ε hπ⟩
  have h1_le : 1 ≤ sInf S_img / E_opt := (one_le_div hE_pos).mpr
    (le_csInf ⟨_, ⟨π_star, hπ_star, rfl⟩⟩ (Set.forall_mem_image.2 fun _ hπ ↦
      integral_optPathWallClockTime_le_policyWallClockTime hass hd_ε hπ))
  have hle_hi : sInf S_img / E_opt ≤ 1 + δ / 2 :=
    (div_le_div_of_nonneg_right (csInf_le hbdd ⟨π_star, hπ_star, rfl⟩) hE_pos.le).trans hratio_hi
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
end AsymptoticMain
end Papers.arxiv_2301_04430
