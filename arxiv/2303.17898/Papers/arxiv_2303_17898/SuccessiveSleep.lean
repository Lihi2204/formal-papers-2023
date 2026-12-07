module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Rottenberg, "Information-Theoretic Study of Time-Domain Energy-Saving Techniques in
Radio Access", arXiv:2303.17898 (v2), https://arxiv.org/abs/2303.17898v2. Original paper
copyright (c) 2023 François Rottenberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_17898.SingleUserAsymptotics

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Optimal Allocation for Piecewise-Constant Successive Sleep Modes

Formalization of `Section/Reducing_P_sleep.tex` (`section:successive_sleep`,
`theor:successive_sleep_mode`) and `Section/Appendix.tex`
(`Appendix:proof_theorem_successive_sleep_mode`) of `arXiv:2303.17898v2`, under standard Lean
axioms.

## Main declarations
- `modeSlotCapFloor`, `modeSlotCapCeil`, `le_modeSlotCapCeil_iff`, `feasibleModes`,
  `zero_mem_feasibleModes`, `feasibleModes_nonempty`, `feasibleModesTrunc`, `modeCharRate`,
  `modeTildeRate`, `modeActiveSlots`, `modeAlloc`, `modeConsPower`, `bestModePower`,
  `optSuccessiveSleepPower`, `avgConsPower_modeAffineEnergy_eq`.
- `avgConsPower_ge_mode_lower_bound`, `bestModePower_sub_optSuccessiveSleepPower_isBigO`,
  `theor_successive_sleep_mode`, `theor_successive_sleep_mode_fixedFrame`,
  `fixedFrame_mode_feasibility`, `table2_fixedFrame_isBigO`.
- `feasibleModesTrunc_excludes_constSleep`, `feasibleModesTrunc_suboptimal_counterexample`.

## Source correspondence
`Section/Reducing_P_sleep.tex` (`modeSlotCapFloor`, `feasibleModes`, `feasibleModesTrunc`,
`modeCharRate`, `modeTildeRate`, `modeActiveSlots`, `modeAlloc`, `modeConsPower`,
`theor_successive_sleep_mode`) and `Section/Appendix.tex` (`avgConsPower_modeAffineEnergy_eq`,
`avgConsPower_ge_mode_lower_bound`).

## Formalization Notes
In `Section/Reducing_P_sleep.tex` (`arXiv:2303.17898v2`), `\mathcal{S}_R` restricts `s` to
`{0, ..., S - 1}`, omitting mode `s = S` (`feasibleModesTrunc_excludes_constSleep`,
`feasibleModesTrunc_suboptimal_counterexample`); `feasibleModes` (`0, ..., S`) restores `O(1 / N)`
optimality (`theor_successive_sleep_mode`).
-/

public section
noncomputable section

namespace Papers.arxiv_2303_17898

open Asymptotics Filter Finset Set
open scoped Topology

/-! ### Mode Slot Caps and Feasible Sleep Mode Sets (`section:successive_sleep`) -/
/-- Slot cap `N - ⌊t_s / T⌋₊` (`N_{a,s}^+`) for entering a sleep mode of threshold `ts`. -/
@[nolint defsWithUnderscore]
def modeSlotCapFloor (N : ℕ) (T ts : ℝ) : ℕ := N - ⌊ts / T⌋₊
/-- At zero threshold `ts = 0`, `modeSlotCapFloor N T 0 = N`. -/
@[simp] theorem modeSlotCapFloor_zero_right (N : ℕ) (T : ℝ) : modeSlotCapFloor N T 0 = N := by
  simp [modeSlotCapFloor]
/-- `modeSlotCapFloor N T ts` never exceeds `N`. -/
theorem modeSlotCapFloor_le (N : ℕ) (T ts : ℝ) : modeSlotCapFloor N T ts ≤ N := Nat.sub_le N _
/-- Exact integer active-slot cap `N - ⌈t_s / T⌉₊` characterizing `t_s ≤ (N - k) T`. -/
@[nolint defsWithUnderscore]
def modeSlotCapCeil (N : ℕ) (T ts : ℝ) : ℕ := N - ⌈ts / T⌉₊
/-- `modeSlotCapCeil N T ts` never exceeds `N`. -/
theorem modeSlotCapCeil_le (N : ℕ) (T ts : ℝ) : modeSlotCapCeil N T ts ≤ N := Nat.sub_le N _
/-- Ordering `modeSlotCapCeil N T ts ≤ modeSlotCapFloor N T ts`. -/
theorem modeSlotCapCeil_le_floor (N : ℕ) (T ts : ℝ) :
    modeSlotCapCeil N T ts ≤ modeSlotCapFloor N T ts := by
  rw [modeSlotCapCeil, modeSlotCapFloor]; rcases le_or_gt (ts / T) 0 with hnp | _
  · rw [Nat.floor_of_nonpos hnp, Nat.ceil_eq_zero.mpr hnp]
  · exact Nat.sub_le_sub_left (Nat.floor_le_ceil (ts / T)) N
/-- `modeSlotCapFloor N T ts` exceeds `modeSlotCapCeil N T ts` by at most one slot. -/
theorem modeSlotCapFloor_le_ceil_add_one (N : ℕ) (T ts : ℝ) :
    modeSlotCapFloor N T ts ≤ modeSlotCapCeil N T ts + 1 := by
  rw [modeSlotCapCeil, modeSlotCapFloor]; have hcf : ⌈ts / T⌉₊ ≤ ⌊ts / T⌋₊ + 1 := by
    rcases le_or_gt (ts / T) 0 with hnp | _
    · simp [Nat.ceil_eq_zero.mpr hnp]
    · exact Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one (ts / T)).le)
  omega
/-- Exact integer characterization of `ts ≤ (N - k) T` for `0 < T` and `k ≤ N`. -/
theorem le_modeSlotCapCeil_iff {N k : ℕ} {T ts : ℝ} (hT : 0 < T) (hk : k ≤ N) :
    ts ≤ ((N - k : ℕ) : ℝ) * T ↔ ⌈ts / T⌉₊ ≤ N ∧ k ≤ modeSlotCapCeil N T ts := by
  rw [modeSlotCapCeil, ← div_le_iff₀ hT, ← Nat.ceil_le]; set c := ⌈ts / T⌉₊; omega
/-- Real-slot form `(k : ℝ) ≤ N - ts / T ↔ ⌈ts / T⌉₊ ≤ N ∧ k ≤ modeSlotCapCeil N T ts`. -/
theorem sub_div_ge_iff_le_modeSlotCapCeil {N k : ℕ} {T ts : ℝ} (hT : 0 < T) (hk : k ≤ N) :
    (k : ℝ) ≤ (N : ℝ) - ts / T ↔ ⌈ts / T⌉₊ ≤ N ∧ k ≤ modeSlotCapCeil N T ts := by
  rw [← le_modeSlotCapCeil_iff hT hk, Nat.cast_sub hk, ← div_le_iff₀ hT]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Repaired feasible sleep-mode set over all `S + 1` modes `0, ..., S`. -/
@[nolint defsWithUnderscore]
def feasibleModes (S N : ℕ) (T σSq pMax R : ℝ) (thresh : Fin (S + 1) → ℝ) :
    Finset (Fin (S + 1)) :=
  univ.filter fun s ↦ (N : ℝ) * R / maxSlotRate σSq pMax ≤ (modeSlotCapFloor N T (thresh s) : ℝ)
/-- Membership in `feasibleModes`. -/
@[simp] theorem mem_feasibleModes {S N : ℕ} {T σSq pMax R : ℝ} {thresh : Fin (S + 1) → ℝ}
    {s : Fin (S + 1)} : s ∈ feasibleModes S N T σSq pMax R thresh ↔
      (N : ℝ) * R / maxSlotRate σSq pMax ≤ (modeSlotCapFloor N T (thresh s) : ℝ) := by
  simp [feasibleModes]
/-- Mode `0` (`thresh 0 = 0`) is feasible whenever `0 ≤ R ≤ maxSlotRate σSq pMax`. -/
theorem zero_mem_feasibleModes {S : ℕ} (N : ℕ) (T : ℝ) {σSq pMax R : ℝ} {thresh : Fin (S + 1) → ℝ}
    (h0 : thresh 0 = 0) (hσ : 0 < σSq) (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R)
    (hRMax : R ≤ maxSlotRate σSq pMax) : 0 ∈ feasibleModes S N T σSq pMax R thresh := by
  rw [mem_feasibleModes, h0, modeSlotCapFloor_zero_right]
  rcases eq_or_lt_of_le hpMax with rfl | hp
  · rw [maxSlotRate_zero] at hRMax ⊢; rw [le_antisymm hRMax hR0, mul_zero, zero_div]; positivity
  · exact (div_le_iff₀ (maxSlotRate_pos hσ hp)).mpr
      (mul_le_mul_of_nonneg_left hRMax N.cast_nonneg)
/-- Nonemptiness of `feasibleModes` whenever `thresh 0 = 0` and `0 ≤ R ≤ maxSlotRate σSq pMax`. -/
theorem feasibleModes_nonempty {S : ℕ} (N : ℕ) (T : ℝ) {σSq pMax R : ℝ} {thresh : Fin (S + 1) → ℝ}
    (h0 : thresh 0 = 0) (hσ : 0 < σSq) (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R)
    (hRMax : R ≤ maxSlotRate σSq pMax) : (feasibleModes S N T σSq pMax R thresh).Nonempty :=
  ⟨0, zero_mem_feasibleModes N T h0 hσ hpMax hR0 hRMax⟩
/-- Literal truncated mode set restricting `feasibleModes` to indices `s < S`. -/
@[nolint defsWithUnderscore]
def feasibleModesTrunc (S N : ℕ) (T σSq pMax R : ℝ) (thresh : Fin (S + 1) → ℝ) :
    Finset (Fin (S + 1)) := (feasibleModes S N T σSq pMax R thresh).filter fun s ↦ s.1 < S
/-- Membership in `feasibleModesTrunc`. -/
@[simp] theorem mem_feasibleModesTrunc {S N : ℕ} {T σSq pMax R : ℝ} {thresh : Fin (S + 1) → ℝ}
    {s : Fin (S + 1)} : s ∈ feasibleModesTrunc S N T σSq pMax R thresh ↔
      s ∈ feasibleModes S N T σSq pMax R thresh ∧ s.1 < S := by simp [feasibleModesTrunc]

/-! ### Mode-Specific Rates, Candidate Allocations, and Sleep Energy Decomposition -/
/-- Characteristic per-slot rate `R_a(s)` associated with sleep mode `s` and power `power s`. -/
@[nolint defsWithUnderscore]
def modeCharRate {S : ℕ} (p0 γ σSq alpha : ℝ) (power : Fin (S + 1) → ℝ) (s : Fin (S + 1)) : ℝ :=
  charRate p0 (power s) γ σSq alpha
/-- Peak-clamped characteristic rate `\tilde{R}_s = min(R_a(s), R_max)` for sleep mode `s`. -/
@[nolint defsWithUnderscore]
def modeTildeRate {S : ℕ} (p0 γ σSq alpha pMax : ℝ) (power : Fin (S + 1) → ℝ)
    (s : Fin (S + 1)) : ℝ := tildeRate p0 (power s) γ σSq alpha pMax
/-- Candidate active slot count `N_{a,s} = round(min(N R / \tilde{R}_s, N_{a,s}^+))`. -/
@[nolint defsWithUnderscore]
def modeActiveSlots (S N : ℕ) (T p0 γ σSq alpha pMax R : ℝ) (thresh power : Fin (S + 1) → ℝ)
    (s : Fin (S + 1)) : ℕ :=
  if R ≤ 0 then 0 else if modeTildeRate p0 γ σSq alpha pMax power s = 0 then
    modeSlotCapFloor N T (thresh s) else roundNat (min ((N : ℝ) * R /
    modeTildeRate p0 γ σSq alpha pMax power s) (modeSlotCapFloor N T (thresh s) : ℝ))
/-- At nonpositive target rate `R ≤ 0`, `modeActiveSlots` activates zero slots. -/
@[simp] theorem modeActiveSlots_of_nonpos {S N : ℕ} {T p0 γ σSq alpha pMax R : ℝ} (hR : R ≤ 0)
    (thresh power : Fin (S + 1) → ℝ) (s : Fin (S + 1)) :
    modeActiveSlots S N T p0 γ σSq alpha pMax R thresh power s = 0 := by
  rw [modeActiveSlots, ite_eq_left_iff.mpr fun h ↦ absurd hR h]
/-- `modeActiveSlots` never exceeds `modeSlotCapFloor`. -/
theorem modeActiveSlots_le_floor (S N : ℕ) (T p0 γ σSq alpha pMax R : ℝ)
    (thresh power : Fin (S + 1) → ℝ) (s : Fin (S + 1)) : modeActiveSlots S N T p0 γ σSq alpha pMax
    R thresh power s ≤ modeSlotCapFloor N T (thresh s) := by
  rw [modeActiveSlots]; split_ifs <;> [exact Nat.zero_le _; exact le_rfl; exact
    roundNat_le_of_le (min_le_right _ _)]
/-- `modeActiveSlots` never exceeds `N`. -/
theorem modeActiveSlots_le (S N : ℕ) (T p0 γ σSq alpha pMax R : ℝ) (thresh power : Fin (S + 1) →
    ℝ) (s : Fin (S + 1)) : modeActiveSlots S N T p0 γ σSq alpha pMax R thresh power s ≤ N :=
  (modeActiveSlots_le_floor ..).trans (modeSlotCapFloor_le N T (thresh s))
/-- Candidate uniform slot-power allocation `(2^{R N / N_{a,s}} - 1) σ²` on active slots. -/
@[nolint defsWithUnderscore]
def modeAlloc (S N : ℕ) (T p0 γ σSq alpha pMax R : ℝ) (thresh power : Fin (S + 1) → ℝ)
    (s : Fin (S + 1)) : Fin N → ℝ :=
  let k := modeActiveSlots S N T p0 γ σSq alpha pMax R thresh power s
  fun n ↦ if n.1 < k then (if k = 0 then 0 else (2 ^ (R * N / k) - 1) * σSq) else 0
/-- Candidate average consumed power of sleep mode `s` under `piecewiseSleepEnergy`. -/
@[nolint defsWithUnderscore]
def modeConsPower (S N : ℕ) (T p0 γ σSq alpha pMax R : ℝ) (thresh power : Fin (S + 1) → ℝ)
    (s : Fin (S + 1)) : ℝ := avgConsPower N T p0 γ alpha (piecewiseSleepEnergy S thresh power)
  (modeActiveSlots S N T p0 γ σSq alpha pMax R thresh power s)
  (modeAlloc S N T p0 γ σSq alpha pMax R thresh power s)
/-- Minimal candidate consumed power `min_{s ∈ feasibleModes} modeConsPower ... s`. -/
@[nolint defsWithUnderscore]
def bestModePower (S N : ℕ) (T p0 γ σSq alpha pMax R : ℝ) (thresh power : Fin (S + 1) → ℝ) : ℝ :=
  if h : (feasibleModes S N T σSq pMax R thresh).Nonempty then (feasibleModes S N T σSq pMax R
    thresh).inf' h (modeConsPower S N T p0 γ σSq alpha pMax R thresh power) else 0
/-- Evaluation of `bestModePower` as `Finset.inf'` when `feasibleModes` is nonempty. -/
@[simp] theorem bestModePower_eq_inf' {S N : ℕ} {T p0 γ σSq alpha pMax R : ℝ} {thresh power : Fin
    (S + 1) → ℝ} (h : (feasibleModes S N T σSq pMax R thresh).Nonempty) : bestModePower S N T p0 γ
    σSq alpha pMax R thresh power = (feasibleModes S N T σSq pMax R thresh).inf' h (modeConsPower
    S N T p0 γ σSq alpha pMax R thresh power) := by rw [bestModePower]; split_ifs; rfl
/-- Optimal average consumed power over constrained-feasible allocations under
`piecewiseSleepEnergy`. -/
@[nolint defsWithUnderscore]
def optSuccessiveSleepPower (S N : ℕ) (T p0 γ σSq alpha pMax R : ℝ) (thresh power : Fin (S + 1) →
    ℝ) : ℝ := sInf {v : ℝ | ∃ k p, IsConstrainedFeasible N σSq pMax R k p ∧ v = avgConsPower N T
  p0 γ alpha (piecewiseSleepEnergy S thresh power) k p}
/-- Agreement of `avgConsPower` under `piecewiseSleepEnergy` and the integral sleep model. -/
theorem avgConsPower_sleepEnergy_piecewiseSleepPower_eq {S : ℕ} (N : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (p0 γ alpha : ℝ) {thresh power : Fin (S + 1) → ℝ} (hsched : IsSuccessiveSleep S thresh power)
    (k : ℕ) (p : Fin N → ℝ) : avgConsPower N T p0 γ alpha (sleepEnergy (piecewiseSleepPower S
    thresh power)) k p = avgConsPower N T p0 γ alpha (piecewiseSleepEnergy S thresh power) k p :=
  by rw [avgConsPower_def, avgConsPower_def, sleepEnergy_piecewiseSleepPower_eq hsched
    (mul_nonneg (Nat.cast_nonneg _) hT)]
/-- Consistency of `optSuccessiveSleepPower` with `sleepEnergy (piecewiseSleepPower ...)`. -/
theorem optSuccessiveSleepPower_eq_integral {S : ℕ} (N : ℕ) {T : ℝ} (hT : 0 ≤ T) (p0 γ σSq alpha
    pMax R : ℝ) {thresh power : Fin (S + 1) → ℝ} (hsched : IsSuccessiveSleep S thresh power) :
    optSuccessiveSleepPower S N T p0 γ σSq alpha pMax R thresh power = sInf {v : ℝ | ∃ k p,
    IsConstrainedFeasible N σSq pMax R k p ∧ v = avgConsPower N T p0 γ alpha (sleepEnergy
    (piecewiseSleepPower S thresh power)) k p} := by
  simp_rw [avgConsPower_sleepEnergy_piecewiseSleepPower_eq N hT p0 γ alpha hsched,
    optSuccessiveSleepPower]
private lemma pos_pMax_of_rate_le {σSq pMax R : ℝ} (hpMax : 0 ≤ pMax) (hRpos : 0 < R) (hRMax : R ≤
    maxSlotRate σSq pMax) : 0 < pMax :=
  lt_of_le_of_ne hpMax fun h ↦ by rw [← h, maxSlotRate_zero] at hRMax; linarith
private lemma piecewiseSleepEnergy_mono {S : ℕ} {thresh power : Fin (S + 1) → ℝ}
    (hnn : ∀ s, 0 ≤ power s) : Monotone (piecewiseSleepEnergy S thresh power) := fun t₁ t₂ ht ↦ by
  rw [piecewiseSleepEnergy_def (t := t₂)]; refine le_inf' univ_nonempty _ fun s _ ↦
    (piecewiseSleepEnergy_le S thresh power s t₁).trans ?_
  rw [modeAffineEnergy_eq_residual, modeAffineEnergy_eq_residual]
  linarith [mul_le_mul_of_nonneg_right ht (hnn s)]
private lemma piecewiseSleepEnergy_nonneg {S : ℕ} {thresh power : Fin (S + 1) → ℝ} (hsched :
    IsSuccessiveSleep S thresh power) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ piecewiseSleepEnergy S thresh
    power t := by
  have h0 : piecewiseSleepEnergy S thresh power 0 = 0 := by
    rw [← sleepEnergy_piecewiseSleepPower_eq hsched le_rfl, sleepEnergy_zero]
  exact h0 ▸ piecewiseSleepEnergy_mono ((isSuccessiveSleep_iff ..).mp hsched).2.2.2 ht
/-- Affine tangent decomposition of `avgConsPower` in mode `s`. -/
theorem avgConsPower_modeAffineEnergy_eq {S N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (p0 γ alpha :
    ℝ) (thresh power : Fin (S + 1) → ℝ) (s : Fin (S + 1)) (k : ℕ) (p : Fin N → ℝ) : avgConsPower N
    T p0 γ alpha (modeAffineEnergy S thresh power s) k p = residualSleepEnergy S thresh power s /
    (N * T) + avgConsPowerConstSleep N p0 (power s) γ alpha k p := by
  rw [avgConsPower_def, modeAffineEnergy_eq_residual, avgConsPowerConstSleep_def]
  field_simp [(Nat.cast_pos.mpr hN).ne', hT.ne']; ring
/-- Upper bound comparing `avgConsPower` under `piecewiseSleepEnergy` to the mode-`s` tangent. -/
theorem avgConsPower_piecewiseSleepEnergy_le_modeAffine (S N : ℕ) {T : ℝ} (hT : 0 ≤ T) (p0 γ alpha
    : ℝ) (thresh power : Fin (S + 1) → ℝ) (s : Fin (S + 1)) (k : ℕ) (p : Fin N → ℝ) : avgConsPower
    N T p0 γ alpha (piecewiseSleepEnergy S thresh power) k p ≤ avgConsPower N T p0 γ alpha
    (modeAffineEnergy S thresh power s) k p := by
  rw [avgConsPower_def, avgConsPower_def]; linarith [div_le_div_of_nonneg_right
    (piecewiseSleepEnergy_le S thresh power s (((N - k : ℕ) : ℝ) * T)) (mul_nonneg N.cast_nonneg
    hT)]
/-- Mode-`s` tangent equality of `avgConsPower` on `[thresh s, thresh (s + 1)]`. -/
theorem avgConsPower_piecewiseSleepEnergy_eq_of_mem {S : ℕ} (N : ℕ) (T p0 γ alpha : ℝ) {thresh
    power : Fin (S + 1) → ℝ} (hmono : Monotone thresh) (hanti : Antitone power) {s : Fin (S + 1)}
    {k : ℕ} (p : Fin N → ℝ) (hlo : thresh s ≤ ((N - k : ℕ) : ℝ) * T) (hhi : ∀ h : s.1 + 1 < S + 1,
    ((N - k : ℕ) : ℝ) * T ≤ thresh ⟨s.1 + 1, h⟩) : avgConsPower N T p0 γ alpha
    (piecewiseSleepEnergy S thresh power) k p = avgConsPower N T p0 γ alpha (modeAffineEnergy S
    thresh power s) k p := by
  rw [avgConsPower_def, avgConsPower_def, piecewiseSleepEnergy_eq_of_mem hmono hanti hlo hhi]
/-- Upper bound on `optSuccessiveSleepPower` from any feasible allocation under a successive-sleep
schedule. -/
theorem optSuccessiveSleepPower_le {S N activeCount : ℕ} {T p0 γ σSq alpha pMax R : ℝ} {thresh
    power : Fin (S + 1) → ℝ} (hsched : IsSuccessiveSleep S thresh power) (hT : 0 ≤ T) (hγ : 0 ≤ γ)
    {p : Fin N → ℝ} (hf : IsConstrainedFeasible N σSq pMax R activeCount p) :
    optSuccessiveSleepPower S N T p0 γ σSq alpha pMax R thresh power ≤ avgConsPower N T p0 γ alpha
    (piecewiseSleepEnergy S thresh power) activeCount p := by
  refine csInf_le ⟨min p0 0, fun v ⟨k, q, hq, hv⟩ ↦ ?_⟩ ⟨activeCount, p, hf, rfl⟩
  rw [isConstrainedFeasible_iff] at hq; rw [hv, avgConsPower_def]
  have hld : 0 ≤ loadDepPower N γ alpha q := loadDepPower_def N γ alpha q ▸ mul_nonneg (div_nonneg
    hγ N.cast_nonneg) (sum_nonneg fun n _ ↦ Real.rpow_nonneg (hq.2.1 n) alpha)
  have hpe : 0 ≤ piecewiseSleepEnergy S thresh power (((N - k : ℕ) : ℝ) * T) / (N * T) :=
    div_nonneg (piecewiseSleepEnergy_nonneg hsched (mul_nonneg (Nat.cast_nonneg _) hT))
    (mul_nonneg N.cast_nonneg hT)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [hld]
  · have hk1 : (k : ℝ) / N ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hq.1)
    rcases le_or_gt 0 p0 with hp0 | hp0
    · linarith [min_le_right p0 0, show 0 ≤ (k : ℝ) / N * p0 by positivity]
    · linarith [min_le_left p0 0, show p0 ≤ (k : ℝ) / N * p0 by nlinarith]
/-- Lower bound on `optSuccessiveSleepPower` from any universal lower bound on feasible points. -/
theorem le_optSuccessiveSleepPower {S N : ℕ} {T p0 γ σSq alpha pMax R b : ℝ} {thresh power : Fin
    (S + 1) → ℝ} (hne : ∃ k p, IsConstrainedFeasible N σSq pMax R k p) (hb : ∀ k p,
    IsConstrainedFeasible N σSq pMax R k p → b ≤ avgConsPower N T p0 γ alpha (piecewiseSleepEnergy
    S thresh power) k p) : b ≤ optSuccessiveSleepPower S N T p0 γ σSq alpha pMax R thresh power :=
  hne.elim fun _ ⟨_, hf⟩ ↦ le_csInf ⟨_, _, _, hf, rfl⟩ fun _ ⟨_, _, hq, h⟩ ↦ h ▸ hb _ _ hq
section ModeAllocationProps
variable {S N : ℕ} {T p0 γ σSq alpha pMax R : ℝ} {thresh power : Fin (S + 1) → ℝ}
local notation "mSlots" => modeActiveSlots S N T p0 γ σSq alpha pMax R thresh power
local notation "mAlloc" => modeAlloc S N T p0 γ σSq alpha pMax R thresh power
private lemma modeAlloc_eq_of_pos {s : Fin (S + 1)} (hk : 0 < mSlots s) : mAlloc s = fun n : Fin N
    ↦ if n.1 < mSlots s then ((2 : ℝ) ^ (R * N / mSlots s) - 1) * σSq else 0 := by
  ext n; simp only [modeAlloc]; split_ifs with _ hk0 <;> [exact absurd hk0 hk.ne'; rfl; rfl]
private lemma sub_half_le_modeActiveSlots {s : Fin (S + 1)} (hσ : 0 < σSq) (hpMax : 0 ≤ pMax)
    (hRpos : 0 < R) (hs : s ∈ feasibleModes S N T σSq pMax R thresh) : (N : ℝ) * R / maxSlotRate
    σSq pMax - 1 / 2 ≤ (mSlots s : ℝ) := by
  have hcap := mem_feasibleModes.mp hs
  rw [modeActiveSlots, ite_eq_right_iff.mpr fun h ↦ absurd h hRpos.not_ge]; split_ifs with hrT0
  · linarith
  · have hrT_pos := lt_of_le_of_ne (tildeRate_nonneg p0 (power s) γ hσ hpMax alpha) (Ne.symm hrT0)
    have hx := le_min (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ N * R) hrT_pos
      (tildeRate_le_maxSlotRate ..)) hcap
    have hnn := div_nonneg (by positivity : (0 : ℝ) ≤ N * R) (maxSlotRate_nonneg hσ hpMax)
    dsimp only [modeTildeRate]; linarith [(abs_le.mp (abs_roundNat_sub_le (hnn.trans hx))).1]
private lemma modeActiveSlots_pos_of_one_le {s : Fin (S + 1)} (hσ : 0 < σSq) (hpMax : 0 ≤ pMax)
    (hRpos : 0 < R) (hs : s ∈ feasibleModes S N T σSq pMax R thresh) (hNR1 : 1 ≤ (N : ℝ) * R /
    maxSlotRate σSq pMax) : 0 < mSlots s := by
  have hge := sub_half_le_modeActiveSlots (p0 := p0) (γ := γ) (alpha := alpha) (power := power) hσ
    hpMax hRpos hs; by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hge; linarith
end ModeAllocationProps
/-- Closed-form evaluation of `modeConsPower` when `0 < modeActiveSlots`. -/
theorem modeConsPower_eq_of_pos {S N : ℕ} (T p0 γ : ℝ) {σSq alpha : ℝ} (pMax : ℝ) {R : ℝ}
    (hσ : 0 < σSq) (hα0 : 0 < alpha) (hR0 : 0 ≤ R) (thresh power : Fin (S + 1) → ℝ)
    (s : Fin (S + 1)) (hk : 0 < modeActiveSlots S N T p0 γ σSq alpha pMax R thresh power s) :
    let k := modeActiveSlots S N T p0 γ σSq alpha pMax R thresh power s
    modeConsPower S N T p0 γ σSq alpha pMax R thresh power s = (k : ℝ) / N * (p0 + γ * σSq ^ alpha
      * (2 ^ (R * N / k) - 1) ^ alpha) + piecewiseSleepEnergy S thresh power ((N - k : ℕ) * T) /
      (N * T) := by
  intro k; have hk_le : k ≤ N := modeActiveSlots_le ..; have hN : 0 < N := lt_of_lt_of_le hk hk_le
  have hu := avgConsPowerConstSleep_uniform hN hk_le hα0 (p0 := p0) (pSleep := 0) (γ := γ) (q :=
    ((2 : ℝ) ^ (R * N / k) - 1) * σSq)
  rw [avgConsPowerConstSleep_def, mul_zero, add_zero, sub_zero, zero_add, Real.mul_rpow
    (sub_nonneg.mpr (Real.one_le_rpow one_le_two (by positivity))) hσ.le] at hu
  rw [modeConsPower, modeAlloc_eq_of_pos hk, avgConsPower_def, hu]; ring
/-- Exact rate satisfaction `avgRate N σSq (modeAlloc ... s) = R` (`R = 0` or `0 < N_{a,s}`). -/
theorem avgRate_modeAlloc_eq {S N : ℕ} (hN : 0 < N) (T p0 γ : ℝ) {σSq : ℝ} (alpha pMax : ℝ) {R :
    ℝ} (hσ : 0 < σSq) (hR0 : 0 ≤ R) (thresh power : Fin (S + 1) → ℝ) (s : Fin (S + 1)) (hk : R = 0
    ∨ 0 < modeActiveSlots S N T p0 γ σSq alpha pMax R thresh power s) : avgRate N σSq (modeAlloc S
    N T p0 γ σSq alpha pMax R thresh power s) = R := by
  rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · rw [show modeAlloc S N T p0 γ σSq alpha pMax 0 thresh power s = 0 by ext; simp [modeAlloc],
      avgRate_def]; simp
  · have hk_pos := hk.resolve_left hRpos.ne'; have hq_nn : 0 ≤ ((2 : ℝ) ^ (R * N / modeActiveSlots
      S N T p0 γ σSq alpha pMax R thresh power s) - 1) * σSq := mul_nonneg (sub_nonneg.mpr
      (Real.one_le_rpow one_le_two (by positivity))) hσ.le
    rw [modeAlloc_eq_of_pos hk_pos, avgRate_uniform (modeActiveSlots_le ..), (slotRate_eq_iff hσ
      hq_nn).mpr rfl]; field_simp [(Nat.cast_pos.mpr hN).ne', (Nat.cast_pos.mpr hk_pos).ne']

/-! ### Repaired Successive-Sleep Optimality (`theor:successive_sleep_mode`) -/
private lemma sum_lt_restrict_eq {M N k : ℕ} (hkM : k ≤ M) (hMN : M ≤ N) (g : Fin N → ℝ) : (∑ m :
    Fin M with m.1 < k, g ⟨m.1, m.2.trans_le hMN⟩) = ∑ n : Fin N with n.1 < k, g n := sum_bij (fun
    m _ ↦ ⟨m.1, m.2.trans_le hMN⟩) (fun _ hm ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun n hn ↦ ⟨⟨n.1, (mem_filter.mp hn).2.trans_le
    hkM⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hn).2⟩, rfl⟩) (fun _ _ ↦ rfl)
/-- Universal mode-`s` lower bound on any feasible `(k, p)` satisfying `k ≤ M` (`M ≤ N`). -/
theorem avgConsPower_ge_mode_lower_bound {S N M k : ℕ} (hN : 0 < N) (hMN : M ≤ N) (hkM : k ≤ M) {T
    p0 γ σSq alpha pMax R : ℝ} {thresh power : Fin (S + 1) → ℝ} (hT : 0 < T) (hpSleep : ∀ s, power
    s ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hpMax : 0 ≤ pMax)
    (hRpos : 0 < R) (hRMax : R ≤ maxSlotRate σSq pMax) (s : Fin (S + 1)) {p : Fin N → ℝ} (hf :
    IsConstrainedFeasible N σSq pMax R k p) : 0 < M ∧ (N : ℝ) * R / maxSlotRate σSq pMax ≤ M ∧
    residualSleepEnergy S thresh power s / (N * T) + power s + R * rateCostFn p0 (power s) γ σSq
    alpha (max (modeTildeRate p0 γ σSq alpha pMax power s) ((N : ℝ) * R / M)) ≤ avgConsPower N T
    p0 γ alpha (modeAffineEnergy S thresh power s) k p := by
  have hfr := (isConstrainedFeasible_iff ..).mp hf; have hk_pos : 0 < k := by
    by_contra hk0; have hr0 : avgRate N σSq p = 0 := by rw [avgRate_def]; simp [fun n : Fin N ↦
      hfr.2.2.2.1 n (by omega)]
    linarith [hfr.2.2.2.2]
  have hM_pos := lt_of_lt_of_le hk_pos hkM; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  let p' : Fin M → ℝ := fun m ↦ p ⟨m.1, m.2.trans_le hMN⟩
  have hp'0 : ∀ m : Fin M, k ≤ m.1 → p' m = 0 := fun m hm ↦ hfr.2.2.2.1 ⟨m.1, m.2.trans_le hMN⟩ hm
  set rM := (N : ℝ) * R / M; have hf' : IsConstrainedFeasible M σSq pMax rM k p' := by
    rw [isConstrainedFeasible_iff]; refine ⟨hkM, fun m ↦ hfr.2.1 ⟨m.1, m.2.trans_le hMN⟩,
      fun m ↦ hfr.2.2.1 ⟨m.1, m.2.trans_le hMN⟩, hp'0, ?_⟩
    rw [avgRate_eq_sum_lt hp'0, sum_lt_restrict_eq hkM hMN fun n ↦ slotRate σSq (p n), (div_eq_iff
      hNpos.ne').mp ((avgRate_eq_sum_lt hfr.2.2.2.1).symm.trans hfr.2.2.2.2), mul_comm R (N : ℝ)]
  have hrM_mem := (isConstrainedFeasible_iff_rate_mem_Icc hM_pos hσ hpMax).mp ⟨k, p', hf'⟩
  refine ⟨hM_pos, (div_le_iff₀ (maxSlotRate_pos hσ (pos_pMax_of_rate_le hpMax hRpos hRMax))).mpr
    ((div_le_iff₀ hMpos).mp hrM_mem.2 |>.trans_eq (mul_comm _ _)), ?_⟩
  rw [avgConsPower_modeAffineEnergy_eq hN hT, add_assoc, add_le_add_iff_left]
  rcases le_or_gt rM (modeTildeRate p0 γ σSq alpha pMax power s) with hle | hgt
  · rw [max_eq_left hle]
    exact linear_lower_bound_of_feasible hN (hpSleep s) hγ hσ hα0 hα1 hpMax hRpos.le hRMax hf
  · rw [max_eq_right hgt.le]
    have hexp := exp_lower_bound_of_feasible hM_pos (hpSleep s) hγ hσ hα0 hα1 hgt hrM_mem.2 hf'
    set cFn := fun n : Fin N ↦ p0 - power s + γ * (p n) ^ alpha
    set cM := p0 - power s + γ * σSq ^ alpha * ((2 : ℝ) ^ rM - 1) ^ alpha
    rw [avgConsPowerConstSleep_eq_pSleep_add_sum_lt hM_pos hkM hα0 hp'0, sum_lt_restrict_eq hkM
      hMN cFn] at hexp; rw [avgConsPowerConstSleep_eq_pSleep_add_sum_lt hN hfr.1 hα0 hfr.2.2.2.1,
      add_le_add_iff_left, rateCostFn_def, le_div_iff₀ hNpos]
    have hsub : (M : ℝ) * cM ≤ ∑ n : Fin N with n.1 < k, cFn n := by
      rw [mul_comm (M : ℝ)]; exact (le_div_iff₀ hMpos).mp (by dsimp [cM]; linarith)
    have hrM_pos : 0 < rM := by positivity
    exact (by dsimp [rM]; field_simp [hMpos.ne', hNpos.ne', hRpos.ne', hrM_pos.ne'] :
      R * (cM / rM) * N = (M : ℝ) * cM).trans_le hsub
private def convexSecantLip (f : ℝ → ℝ) (a b : ℝ) : ℝ := max 0 (max (|f (a / 2) - f (a / 4)| / (a
    / 4)) (|f (3 * b) - f (2 * b)| / b))
private lemma convexOn_lipschitz_Icc {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f) {a b x y : ℝ} (ha : 0
    < a) (hab : a ≤ b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : |f x - f y| ≤ convexSecantLip f a b
    * |x - y| := by
  have hb : 0 < b := lt_of_lt_of_le ha hab; rcases eq_or_ne x y with rfl | hne; · simp
  wlog hlt : x < y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx hne.symm (lt_of_le_of_ne (not_lt.mp hlt)
      hne.symm)
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le ha hx.1; have hy0 : (0 : ℝ) < y := lt_trans hx0 hlt
  have hyx : 0 < y - x := sub_pos.mpr hlt; have ha4 : (0 : ℝ) < a / 4 := by positivity
  have h3b : (0 : ℝ) < 3 * b := by positivity
  have hlo : (f (a / 2) - f (a / 4)) / (a / 4) ≤ (f y - f x) / (y - x) := (by ring : (f (a / 2) -
    f (a / 4)) / (a / 4) = (f (a / 2) - f (a / 4)) / (a / 2 - a / 4)) |>.trans_le
    ((hf.secant_mono_aux2 ha4 hy0 (by linarith) (by linarith [hx.1])).trans (hf.secant_mono_aux3
    ha4 hy0 (by linarith [hx.1]) hlt))
  have hhi : (f y - f x) / (y - x) ≤ (f (3 * b) - f (2 * b)) / b := ((hf.secant_mono_aux2 hx0 h3b
    hlt (by linarith [hy.2])).trans (hf.secant_mono_aux3 (y := 2 * b) hx0 h3b (by linarith [hy.2])
    (by linarith))).trans_eq (by ring)
  have habs : |(f y - f x) / (y - x)| ≤ convexSecantLip f a b := (abs_le.mpr ⟨(neg_le_neg
    (le_max_left _ _)).trans ((neg_div _ _).symm.trans_le ((div_le_div_of_nonneg_right (neg_abs_le
    _) ha4.le).trans hlo)), hhi.trans ((div_le_div_of_nonneg_right (le_abs_self _) hb.le).trans
    (le_max_right _ _))⟩).trans (le_max_right 0 _)
  rw [abs_div, abs_of_pos hyx] at habs; rw [abs_sub_comm, abs_sub_comm x y, abs_of_pos hyx]
  exact (div_le_iff₀ hyx).mp habs
section SandwichBounds
variable {S N : ℕ} {T p0 γ σSq alpha pMax R : ℝ} {thresh power : Fin (S + 1) → ℝ}
local notation "fModes" => feasibleModes S N T σSq pMax R thresh
local notation "pEnergy" => piecewiseSleepEnergy S thresh power
local notation "mAffine" => modeAffineEnergy S thresh power
local notation "rSleep" => residualSleepEnergy S thresh power
local notation "rMax" => maxSlotRate σSq pMax
local notation "mSlots" => modeActiveSlots S N T p0 γ σSq alpha pMax R thresh power
local notation "mAlloc" => modeAlloc S N T p0 γ σSq alpha pMax R thresh power
local notation "mCons" => modeConsPower S N T p0 γ σSq alpha pMax R thresh power
local notation "bMode" => bestModePower S N T p0 γ σSq alpha pMax R thresh power
local notation "oSleep" => optSuccessiveSleepPower S N T p0 γ σSq alpha pMax R thresh power
private lemma piecewiseSleepEnergy_le_add_mul (hp0 : ∀ s, power s ≤ p0) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    : pEnergy t₂ ≤ pEnergy t₁ + (t₂ - t₁) * p0 := by
  obtain ⟨s, _, hs⟩ := exists_mem_eq_inf' univ_nonempty fun s ↦ mAffine s t₁
  rw [← piecewiseSleepEnergy_def] at hs; have h1 := piecewiseSleepEnergy_le S thresh power s t₂
  have h2 : mAffine s t₂ = mAffine s t₁ + (t₂ - t₁) * power s := by
    rw [modeAffineEnergy_eq_residual, modeAffineEnergy_eq_residual]; ring
  linarith [mul_le_mul_of_nonneg_left (hp0 s) (sub_nonneg.mpr ht)]
private def modeLipConst (p0 γ σSq alpha pMax : ℝ) (power : Fin (S + 1) → ℝ) (s : Fin (S + 1)) : ℝ
    := let rT := modeTildeRate p0 γ σSq alpha pMax power s
  if rT = 0 then 0 else convexSecantLip (rateCostFn p0 (power s) γ σSq alpha) (rT / 2) (max rT (2
    * maxSlotRate σSq pMax))
private def maxModeLipConst (S : ℕ) (p0 γ σSq alpha pMax : ℝ) (power : Fin (S + 1) → ℝ) : ℝ :=
    univ.sup' univ_nonempty (modeLipConst p0 γ σSq alpha pMax power)
local notation "mLip" => maxModeLipConst S p0 γ σSq alpha pMax power
private lemma maxModeLipConst_nonneg : 0 ≤ mLip := by
  refine le_trans ?_ (le_sup' (modeLipConst p0 γ σSq alpha pMax power) (mem_univ 0))
  dsimp [modeLipConst]; split_ifs <;> [exact le_rfl; exact le_max_left 0 _]
private lemma optSuccessiveSleepPower_le_modeConsPower_add (hN : 0 < N) (hT : 0 < T) (hsched :
    IsSuccessiveSleep S thresh power) (hp0 : power 0 ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq) (hα0 : 0 <
    alpha) (hpMax : 0 ≤ pMax) (hRpos : 0 < R) (hRMax : R ≤ rMax) (hNR1 : 1 ≤ (N : ℝ) * R / rMax)
    {s : Fin (S + 1)} (hs : s ∈ fModes) : oSleep ≤ mCons s + (p0 + γ * pMax ^ alpha) / N := by
  have hraw := (isSuccessiveSleep_iff ..).mp hsched; have hp0_nn := (hraw.2.2.2 0).trans hp0
  have hNpos : (0 : ℝ) < N := by positivity
  have hpMax_pos := pos_pMax_of_rate_le hpMax hRpos hRMax; set cMax := p0 + γ * pMax ^ alpha
  set k := mSlots s; set kc := max k ⌈(N : ℝ) * R / rMax⌉₊
  have hk_pos : 0 < k := modeActiveSlots_pos_of_one_le hσ hpMax hRpos hs hNR1
  have hkc_le : kc ≤ N := (max_le (modeActiveSlots_le_floor ..) (Nat.ceil_le.mpr
    (mem_feasibleModes.mp hs))).trans (modeSlotCapFloor_le ..)
  have hkc_pos : 0 < kc := lt_of_lt_of_le hk_pos (le_max_left _ _)
  have hrc_le : R * (N : ℝ) / kc ≤ rMax := by
    rw [mul_comm R (N : ℝ)]; exact (div_le_iff₀ (Nat.cast_pos.mpr hkc_pos)).mpr ((div_le_iff₀
      (maxSlotRate_pos hσ hpMax_pos)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr
      (le_max_right _ _))) |>.trans_eq (mul_comm _ _))
  set qc := ((2 : ℝ) ^ (R * N / kc) - 1) * σSq; have hqc_max := (le_maxSlotRate_iff hσ hpMax).mp
    hrc_le; have hqc_nn : 0 ≤ qc := mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow one_le_two (by
    positivity))) hσ.le; let pc : Fin N → ℝ := fun n ↦ if n.1 < kc then qc else 0
  have hfeasc : IsConstrainedFeasible N σSq pMax R kc pc := by
    rw [isConstrainedFeasible_iff]; refine ⟨hkc_le, fun _ ↦ by dsimp [pc]; split_ifs <;> [exact
      hqc_nn; exact le_rfl], fun _ ↦ by dsimp [pc]; split_ifs <;> [exact hqc_max; exact hpMax],
      fun _ hn ↦ by dsimp [pc]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hn), ?_⟩
    rw [avgRate_uniform hkc_le, (slotRate_eq_iff hσ hqc_nn).mpr rfl]
    field_simp [hNpos.ne', (Nat.cast_pos.mpr hkc_pos).ne']
  have hopt_le := optSuccessiveSleepPower_le (p0 := p0) (alpha := alpha) hsched hT.le hγ hfeasc
  rcases le_or_gt ⌈(N : ℝ) * R / rMax⌉₊ k with hle | hlt
  · have hkc_eq : kc = k := max_eq_left hle
    have hpc_eq : pc = mAlloc s := by
      ext n; rw [modeAlloc_eq_of_pos hk_pos]; simp [pc, qc, hkc_eq, k]
    rw [hpc_eq, hkc_eq, ← modeConsPower] at hopt_le; linarith [div_nonneg (add_nonneg hp0_nn
      (mul_nonneg hγ (Real.rpow_nonneg hpMax alpha))) hNpos.le]
  · have hk_lt : (k : ℝ) < (N : ℝ) * R / rMax := by
      by_contra hge; exact hlt.not_ge (Nat.ceil_le.mpr (not_lt.mp hge))
    have hk_lb := sub_half_le_modeActiveSlots (p0 := p0) (γ := γ) (alpha := alpha) (power :=
      power) hσ hpMax hRpos hs
    have hkc_eq : kc = k + 1 := by
      have hkc_lt := max_eq_right hlt.le ▸ Nat.ceil_lt_add_one (zero_le_one.trans hNR1)
      have : kc < k + 2 := by exact_mod_cast (by linarith : (kc : ℝ) < (k : ℝ) + 2)
      omega
    have hu := avgConsPowerConstSleep_uniform hN hkc_le hα0 (p0 := p0) (pSleep := 0) (γ := γ) (q
      := qc); rw [avgConsPowerConstSleep_def, mul_zero, add_zero, sub_zero, zero_add] at hu
    have hact_c : (kc : ℝ) / N * p0 + loadDepPower N γ alpha pc ≤ ((k : ℝ) + 1) / N * cMax := by
      dsimp [cMax]; rw [show pc = fun n : Fin N ↦ if n.1 < kc then qc else 0 from rfl, hu,
        show (kc : ℝ) = (k : ℝ) + 1 by exact_mod_cast hkc_eq]; gcongr
    have hrs_gt : rMax < R * (N : ℝ) / k := by
      rw [mul_comm R (N : ℝ)]
      exact (lt_div_iff₀ (Nat.cast_pos.mpr hk_pos)).mpr (mul_comm (k : ℝ) rMax ▸ (lt_div_iff₀
        (maxSlotRate_pos hσ hpMax_pos)).mp hk_lt)
    have hqs_gt : pMax ≤ ((2 : ℝ) ^ (R * N / k) - 1) * σSq := by
      by_contra hlt'; exact hrs_gt.not_ge ((le_maxSlotRate_iff hσ hpMax).mpr (not_le.mp hlt').le)
    have hqs_rpow : pMax ^ alpha ≤ σSq ^ alpha * ((2 : ℝ) ^ (R * N / k) - 1) ^ alpha := by
      rw [← Real.mul_rpow hσ.le (sub_nonneg.mpr (Real.one_le_rpow one_le_two (by positivity))),
        mul_comm σSq]; exact Real.rpow_le_rpow hpMax hqs_gt hα0.le
    have hsleep_le := div_le_div_of_nonneg_right (piecewiseSleepEnergy_mono (thresh := thresh)
      hraw.2.2.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : N - kc ≤ N - k)) hT.le))
      (by positivity : 0 ≤ (N : ℝ) * T)
    rw [modeConsPower_eq_of_pos T p0 γ pMax hσ hα0 hRpos.le thresh power s hk_pos]
    rw [avgConsPower_def] at hopt_le
    have hact_s : (k : ℝ) / N * cMax ≤ (k : ℝ) / N *
        (p0 + γ * σSq ^ alpha * ((2 : ℝ) ^ (R * N / k) - 1) ^ alpha) :=
      mul_le_mul_of_nonneg_left (by dsimp [cMax]; nlinarith) (div_nonneg k.cast_nonneg hNpos.le)
    linarith [show ((k : ℝ) + 1) / N * cMax = (k : ℝ) / N * cMax + cMax / N by ring]
private lemma bestModePower_le_optSuccessiveSleepPower_add (hN : 0 < N) (hT : 0 < T) (hsched :
    IsSuccessiveSleep S thresh power) (hp0 : power 0 ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq) (hα0 : 0 <
    alpha) (hα1 : alpha ≤ 1) (hpMax : 0 ≤ pMax) (hRpos : 0 < R) (hRMax : R ≤ rMax) (hNR2 : 2 ≤ (N
    : ℝ) * R / rMax) : bMode ≤ oSleep + 3 * mLip * rMax ^ 2 / N := by
  have hraw := (isSuccessiveSleep_iff ..).mp hsched; have hNpos : (0 : ℝ) < N := by positivity
  have hpSleep : ∀ s, power s ≤ p0 := fun s ↦ (hraw.2.2.1 (Fin.zero_le s)).trans hp0
  have hpMax_pos := pos_pMax_of_rate_le hpMax hRpos hRMax; set E := 3 * mLip * rMax ^ 2 / N
  suffices h : bMode - E ≤ oSleep by linarith
  refine le_optSuccessiveSleepPower ((isConstrainedFeasible_iff_rate_mem_Icc hN hσ hpMax).mpr
    ⟨hRpos.le, hRMax⟩) fun kStar pStar hf ↦ ?_
  have hfr := (isConstrainedFeasible_iff ..).mp hf; set tStar := ((N - kStar : ℕ) : ℝ) * T
  let entered : Finset (Fin (S + 1)) := univ.filter fun s ↦ thresh s ≤ tStar
  have hent_ne : entered.Nonempty := ⟨0, mem_filter.mpr ⟨mem_univ 0, hraw.1 ▸ mul_nonneg
    (Nat.cast_nonneg _) hT.le⟩⟩
  set s := entered.max' hent_ne; have hs_lo := (mem_filter.mp (max'_mem entered hent_ne)).2
  have hs_hi : ∀ h : s.1 + 1 < S + 1, tStar ≤ thresh ⟨s.1 + 1, h⟩ := fun h ↦ by
    by_contra hgt; exact Nat.not_succ_le_self s.1 (Fin.le_def.mp (le_max' entered ⟨s.1 + 1, h⟩
      (mem_filter.mpr ⟨mem_univ _, (not_le.mp hgt).le⟩)))
  set M := modeSlotCapCeil N T (thresh s); set F := modeSlotCapFloor N T (thresh s)
  have hMF : M ≤ F := modeSlotCapCeil_le_floor N T (thresh s)
  obtain ⟨hM_pos, hcap_M, hlb⟩ := avgConsPower_ge_mode_lower_bound hN (modeSlotCapCeil_le N T
    (thresh s)) (((le_modeSlotCapCeil_iff hT hfr.1).mp hs_lo).2) hT hpSleep hγ hσ hα0 hα1 hpMax
    hRpos hRMax s hf
  have hs_feas : s ∈ fModes := mem_feasibleModes.mpr (hcap_M.trans (Nat.cast_le.mpr hMF))
  have hbest_le : bMode ≤ mCons s := (bestModePower_eq_inf' (feasibleModes_nonempty N T hraw.1 hσ
    hpMax hRpos.le hRMax)).trans_le (inf'_le _ hs_feas)
  rw [← avgConsPower_piecewiseSleepEnergy_eq_of_mem N T p0 γ alpha hraw.2.1 hraw.2.2.1 pStar hs_lo
    hs_hi] at hlb; set ks := mSlots s; set gs := rateCostFn p0 (power s) γ σSq alpha
  set rT := modeTildeRate p0 γ σSq alpha pMax power s
  have hks_pos : 0 < ks := modeActiveSlots_pos_of_one_le hσ hpMax hRpos hs_feas ((by norm_num : (1
    : ℝ) ≤ 2).trans hNR2)
  have hks_pos_r : (0 : ℝ) < ks := Nat.cast_pos.mpr hks_pos
  have hMpos_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hmode_ub : mCons s ≤ rSleep s / (N * T) + power s + R * gs ((N : ℝ) * R / ks) := by
    refine (avgConsPower_piecewiseSleepEnergy_le_modeAffine S N hT.le p0 γ alpha thresh power s ks
      _).trans ?_
    rw [avgConsPower_modeAffineEnergy_eq hN hT p0 γ alpha thresh power s ks _, modeAlloc_eq_of_pos
      hks_pos, avgConsPowerConstSleep_uniform hN (modeActiveSlots_le ..) hα0, Real.mul_rpow
      (sub_nonneg.mpr (Real.one_le_rpow one_le_two (by positivity))) hσ.le]
    dsimp [gs]; rw [rateCostFn_def, mul_comm R (N : ℝ)]
    exact le_of_eq (by field_simp [hNpos.ne', hks_pos_r.ne', hRpos.ne']; ring)
  suffices hgap : R * (gs ((N : ℝ) * R / ks) - gs (max rT ((N : ℝ) * R / M))) ≤ E by linarith
  have hL_nn : 0 ≤ mLip := maxModeLipConst_nonneg (power := power)
  rcases eq_or_lt_of_le (tildeRate_nonneg p0 (power s) γ hσ hpMax alpha) with hrT0 | hrT_pos
  · have hrT0' : rT = 0 := hrT0.symm; have hks_F : ks = F := by
      dsimp [ks]; rw [modeActiveSlots, ite_eq_right_iff.mpr fun h ↦ absurd h hRpos.not_ge,
        ite_eq_left_iff.mpr fun h ↦ absurd hrT0' h]
    have hrs_le : (N : ℝ) * R / ks ≤ max rT ((N : ℝ) * R / M) := by
      rw [hrT0', hks_F, max_eq_right (div_nonneg (mul_nonneg hNpos.le hRpos.le) hMpos_r.le)]
      exact div_le_div_of_nonneg_left (by positivity) hMpos_r (Nat.cast_le.mpr hMF)
    have hgs_le : gs ((N : ℝ) * R / ks) ≤ gs (max rT ((N : ℝ) * R / M)) := by
      rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · rcases eq_or_lt_of_le (hpSleep s) with heq | hlt_p
        · simp [gs, rateCostFn_def, heq]
        · linarith [tildeRate_of_zero_lt hlt_p σSq alpha pMax, maxSlotRate_pos hσ hpMax_pos]
      · by_cases hcase : alpha < 1 ∨ power s < p0
        · linarith [tildeRate_pos (hpSleep s) hγ hσ hpMax_pos hα0 hα1 hcase (Or.inl hγ_pos)]
        · push Not at hcase; obtain rfl : alpha = 1 := le_antisymm hα1 hcase.1
          have hrs_pos : 0 < (N : ℝ) * R / ks := by positivity
          rw [show gs = rateCostFn p0 p0 γ σSq 1 by simp [gs, le_antisymm hcase.2 (hpSleep s)]]
          exact (rateCostFn_strictMonoOn_of_eq_one p0 hγ_pos hσ).monotoneOn (mem_Ioi.mpr hrs_pos)
            (mem_Ioi.mpr (hrs_pos.trans_le hrs_le)) hrs_le
    linarith [mul_nonpos_of_nonneg_of_nonpos hRpos.le (sub_nonpos.mpr hgs_le), div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hL_nn) (sq_nonneg rMax)) hNpos.le]
  · change 0 < rT at hrT_pos; set xM := min ((N : ℝ) * R / rT) (M : ℝ)
    set xF := min ((N : ℝ) * R / rT) (F : ℝ)
    have hxM_ge : (N : ℝ) * R / rMax ≤ xM := le_min (div_le_div_of_nonneg_left (by positivity)
      hrT_pos (tildeRate_le_maxSlotRate ..)) hcap_M
    have hxM_ge2 : 2 ≤ xM := hNR2.trans hxM_ge; have hxM_pos : 0 < xM := by linarith
    have hMF_r : (M : ℝ) ≤ (F : ℝ) := Nat.cast_le.mpr hMF
    have hxM_le_xF : xM ≤ xF := min_le_min_left _ hMF_r; have hFM1_r : (F : ℝ) ≤ (M : ℝ) + 1 := by
      exact_mod_cast modeSlotCapFloor_le_ceil_add_one N T (thresh s)
    set rOpt := (N : ℝ) * R / xM; have hrMax_pos : 0 < rMax := maxSlotRate_pos hσ hpMax_pos
    obtain ⟨hxF_le_xM1, hrOpt_eq⟩ : xF ≤ xM + 1 ∧ rOpt = max rT ((N : ℝ) * R / M) := by
      dsimp [rOpt, xM, xF]; rcases le_total ((N : ℝ) * R / rT) (M : ℝ) with h1 | h1
      · rw [min_eq_left h1, min_eq_left (h1.trans hMF_r), div_div_cancel₀ (by positivity : (N : ℝ)
          * R ≠ 0)]; exact ⟨by linarith, (max_eq_left ((div_le_iff₀ hMpos_r).mpr ((div_le_iff₀
          hrT_pos).mp h1 |>.trans_eq (mul_comm _ _)))).symm⟩
      · rw [min_eq_right h1]; exact ⟨(min_le_right _ _).trans hFM1_r, (max_eq_right
          ((le_div_iff₀ hMpos_r).mpr (mul_comm (M : ℝ) rT ▸ (le_div_iff₀ hrT_pos).mp h1))).symm⟩
    have hks_eq : ks = roundNat xF := by dsimp [ks, xF]; rw [modeActiveSlots, ite_eq_right_iff.mpr
      fun h ↦ absurd h hRpos.not_ge, ite_eq_right_iff.mpr fun h ↦ absurd h hrT_pos.ne']
    have habs := abs_roundNat_sub_le (hxM_pos.le.trans hxM_le_xF)
    have hks_lb : xM - 1 / 2 ≤ (ks : ℝ) := by rw [hks_eq]; linarith [(abs_le.mp habs).1]
    have habs_k : |xM - (ks : ℝ)| ≤ 3 / 2 := by rw [hks_eq]; exact abs_le.mpr ⟨by linarith
      [(abs_le.mp habs).2], by linarith [(abs_le.mp habs).1]⟩
    have hks_ub : (ks : ℝ) ≤ 2 * xM := by linarith [(abs_le.mp habs_k).1]
    rw [← hrOpt_eq]; have hrOpt_lo : rT ≤ rOpt := (le_div_iff₀ hxM_pos).mpr (mul_comm xM rT ▸
      (le_div_iff₀ hrT_pos).mp (min_le_left _ _)); have hrOpt_hi : rOpt ≤ rMax := (div_le_iff₀
      hxM_pos).mpr ((div_le_iff₀ hrMax_pos).mp hxM_ge |>.trans_eq (mul_comm _ _))
    set rs := (N : ℝ) * R / ks; set a := rT / 2; set b := max rT (2 * rMax)
    have hrs_lo : rT / 2 ≤ rs := (by linarith : rT / 2 ≤ rOpt / 2).trans ((by dsimp [rOpt]; ring :
      rOpt / 2 = (N : ℝ) * R / (2 * xM)).trans_le (div_le_div_of_nonneg_left (by positivity)
      hks_pos_r hks_ub))
    have hrs_hi : rs ≤ 2 * rMax := (div_le_div_of_nonneg_left (by positivity) (half_pos hxM_pos)
      (by linarith)).trans ((by dsimp [rOpt]; ring : (N : ℝ) * R / (xM / 2) = 2 * rOpt).trans_le
      (by linarith))
    have hlip := convexOn_lipschitz_Icc (rateCostFn_convexOn (hpSleep s) hγ hσ hα0 hα1) (a := a)
      (b := b) (half_pos hrT_pos) ((half_le_self hrT_pos.le).trans (le_max_left _ _)) ⟨hrs_lo,
      hrs_hi.trans (le_max_right _ _)⟩ ⟨(half_le_self hrT_pos.le).trans hrOpt_lo, (hrOpt_hi.trans
      (by linarith)).trans (le_max_right _ _)⟩
    have hL_le : convexSecantLip gs a b ≤ mLip := by
      refine (?_ : convexSecantLip gs a b = modeLipConst p0 γ σSq alpha pMax power s).trans_le
        (le_sup' (modeLipConst p0 γ σSq alpha pMax power) (mem_univ s))
      dsimp [modeLipConst, gs, a, b, rT]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrT_pos.ne']
    have hr_diff : |rs - rOpt| ≤ 3 * rMax ^ 2 / ((N : ℝ) * R) := by
      rw [show rs - rOpt = rOpt * (xM - ks) / ks by dsimp [rs, rOpt]; field_simp [hxM_pos.ne',
        hks_pos_r.ne'], abs_div, abs_mul, abs_of_pos (hrT_pos.trans_le hrOpt_lo), abs_of_pos
        hks_pos_r]
      exact (div_le_div₀ (by positivity) (mul_le_mul hrOpt_hi habs_k (abs_nonneg _) hrMax_pos.le)
        (by positivity) (by linarith : ((N : ℝ) * R / rMax) / 2 ≤ ks)).trans_eq
        (by field_simp [hrMax_pos.ne', hNpos.ne', hRpos.ne'])
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hlip.trans
      (mul_le_mul_of_nonneg_right hL_le (abs_nonneg _))).trans (mul_le_mul_of_nonneg_left hr_diff
      hL_nn))) hRpos.le).trans_eq (by dsimp [E]; field_simp [hNpos.ne', hRpos.ne'])
private lemma optSuccessiveSleepPower_zero_rate (hN : 0 < N) (hT : 0 < T) (hsched :
    IsSuccessiveSleep S thresh power) (hp0 : power 0 ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq) (hα0 : 0 <
    alpha) (hpMax : 0 ≤ pMax) (hR0 : R = 0) :
    oSleep = pEnergy (N * T) / (N * T) ∧ bMode = pEnergy (N * T) / (N * T) := by
  have hraw := (isSuccessiveSleep_iff ..).mp hsched; have hNpos : (0 : ℝ) < N := by positivity
  have h0_feas : IsConstrainedFeasible N σSq pMax R 0 0 := hR0 ▸ (isConstrainedFeasible_iff
    ..).mpr ⟨Nat.zero_le N, fun _ ↦ le_rfl, fun _ ↦ hpMax, fun _ _ ↦ rfl, by
      rw [avgRate_def]; simp⟩
  have hval0 : avgConsPower N T p0 γ alpha pEnergy 0 0 = pEnergy (N * T) / (N * T) := by
    rw [avgConsPower_def, loadDepPower_def, Nat.sub_zero]; simp [Real.zero_rpow hα0.ne']
  refine ⟨le_antisymm (hval0 ▸ optSuccessiveSleepPower_le hsched hT.le hγ h0_feas) ?_, ?_⟩
  · refine le_optSuccessiveSleepPower ⟨0, 0, h0_feas⟩ fun k p hf ↦ ?_
    have hfr := (isConstrainedFeasible_iff ..).mp hf; have hld : 0 ≤ loadDepPower N γ alpha p :=
      loadDepPower_def N γ alpha p ▸ mul_nonneg (div_nonneg hγ hNpos.le) (sum_nonneg fun n _ ↦
        Real.rpow_nonneg (hfr.2.1 n) alpha)
    have hpe_ub := piecewiseSleepEnergy_le_add_mul (thresh := thresh) (fun s ↦ (hraw.2.2.1
      (Fin.zero_le s)).trans hp0) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N k))
      hT.le); rw [Nat.cast_sub hfr.1, show ((N : ℝ) * T - ((N : ℝ) - k) * T) * p0 = (k : ℝ) * T *
      p0 by ring] at hpe_ub; have hdiv := div_le_div_of_nonneg_right hpe_ub (mul_pos hNpos hT).le
    rw [add_div, show (k : ℝ) * T * p0 / (N * T) = (k : ℝ) / N * p0 by field_simp [hNpos.ne',
      hT.ne'], ← Nat.cast_sub hfr.1] at hdiv; rw [avgConsPower_def]; linarith
  · have hne := feasibleModes_nonempty N T hraw.1 hσ hpMax le_rfl (maxSlotRate_nonneg hσ hpMax)
    have heval : ∀ s, mCons s = pEnergy (N * T) / (N * T) := fun s ↦ by rw [modeConsPower,
      modeActiveSlots_of_nonpos hR0.le, show mAlloc s = 0 by ext; simp [modeAlloc, hR0], hval0]
    rw [bestModePower_eq_inf' (hR0 ▸ hne)]; exact le_antisymm ((inf'_le _ (hR0 ▸
      zero_mem_feasibleModes N T hraw.1 hσ hpMax le_rfl (maxSlotRate_nonneg hσ hpMax))).trans_eq
      (heval 0)) (le_inf' (hR0 ▸ hne) _ fun s _ ↦ (heval s).ge)
private def successiveSleepErrorConst (S : ℕ) (p0 γ σSq alpha pMax : ℝ)
    (power : Fin (S + 1) → ℝ) : ℝ := max (p0 + γ * pMax ^ alpha)
  (3 * maxModeLipConst S p0 γ σSq alpha pMax power * maxSlotRate σSq pMax ^ 2)
private lemma abs_bestModePower_sub_optSuccessiveSleepPower_le (hN : 0 < N) (hT : 0 < T) (hsched :
    IsSuccessiveSleep S thresh power) (hp0 : power 0 ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq) (hα0 : 0 <
    alpha) (hα1 : alpha ≤ 1) (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R) (hRMax : R ≤ rMax) (hNR : R = 0 ∨ 2
    ≤ (N : ℝ) * R / rMax) :
    |bMode - oSleep| ≤ successiveSleepErrorConst S p0 γ σSq alpha pMax power / N := by
  have hraw := (isSuccessiveSleep_iff ..).mp hsched; have hNpos : (0 : ℝ) < N := by positivity
  rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · obtain ⟨hopt0, hbest0⟩ := optSuccessiveSleepPower_zero_rate hN hT hsched hp0 hγ hσ hα0 hpMax
      rfl
    rw [hopt0, hbest0, sub_self, abs_zero]; exact div_nonneg ((add_nonneg ((hraw.2.2.2 0).trans
      hp0) (mul_nonneg hγ (Real.rpow_nonneg hpMax alpha))).trans (le_max_left _ _)) hNpos.le
  · have hNR2 := hNR.resolve_left hRpos.ne'; have hne := feasibleModes_nonempty N T hraw.1 hσ
      hpMax hRpos.le hRMax; obtain ⟨sStar, hsStar, heq⟩ := exists_mem_eq_inf' hne mCons
    have h1 := optSuccessiveSleepPower_le_modeConsPower_add hN hT hsched hp0 hγ hσ hα0 hpMax
      hRpos hRMax ((by norm_num : (1 : ℝ) ≤ 2).trans hNR2) hsStar
    rw [← heq, ← bestModePower_eq_inf' hne] at h1
    have h2 := bestModePower_le_optSuccessiveSleepPower_add hN hT hsched hp0 hγ hσ hα0 hα1 hpMax
      hRpos hRMax hNR2; dsimp [successiveSleepErrorConst]
    exact abs_le.mpr ⟨by linarith [div_le_div_of_nonneg_right (le_max_left (p0 + γ * pMax ^ alpha)
      (3 * mLip * rMax ^ 2)) hNpos.le], by linarith [div_le_div_of_nonneg_right (le_max_right
        (p0 + γ * pMax ^ alpha) (3 * mLip * rMax ^ 2)) hNpos.le]⟩
private lemma eventually_rate_ratio_ge (hσ : 0 < σSq) (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R) (hRMax : R
    ≤ rMax) : ∀ᶠ N : ℕ in atTop, 0 < N ∧ (R = 0 ∨ 2 ≤ (N : ℝ) * R / rMax) := by
  rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · exact (eventually_ge_atTop 1).mono fun _ hN ↦ ⟨hN, Or.inl rfl⟩
  · have hrMax_pos := maxSlotRate_pos hσ (pos_pMax_of_rate_le hpMax hRpos hRMax)
    refine (eventually_ge_atTop (max 1 ⌈2 * rMax / R⌉₊)).mono fun N hN ↦ ⟨(le_max_left _ _).trans
      hN, Or.inr ((le_div_iff₀ hrMax_pos).mpr ((div_le_iff₀ hRpos).mp ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right 1 _).trans hN)))))⟩
end SandwichBounds
/-- Asymptotic `O(1 / N)` optimality of `bestModePower` for any positive slot-duration sequence `T
: ℕ → ℝ` (`∀ᶠ N in atTop, 0 < T N`), covering both fixed `T` and fixed frame `N * T(N)`. -/
theorem bestModePower_sub_optSuccessiveSleepPower_isBigO {S : ℕ} {T : ℕ → ℝ} (hT : ∀ᶠ N in atTop,
    0 < T N) {p0 γ σSq alpha pMax R : ℝ} {thresh power : Fin (S + 1) → ℝ} (hsched :
    IsSuccessiveSleep S thresh power) (hp0 : power 0 ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq) (hα0 : 0 <
    alpha) (hα1 : alpha ≤ 1) (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R) (hRMax : R ≤ maxSlotRate σSq pMax) :
    (fun N : ℕ ↦ bestModePower S N (T N) p0 γ σSq alpha pMax R thresh power -
    optSuccessiveSleepPower S N (T N) p0 γ σSq alpha pMax R thresh power) =O[atTop] fun N : ℕ ↦ (1
    : ℝ) / N := by
  refine IsBigO.of_bound (successiveSleepErrorConst S p0 γ σSq alpha pMax power) ?_
  filter_upwards [hT, eventually_rate_ratio_ge hσ hpMax hR0 hRMax] with N hTN ⟨hN, hNR⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_one_div]
  exact abs_bestModePower_sub_optSuccessiveSleepPower_le hN hTN hsched hp0 hγ hσ hα0 hα1 hpMax hR0
    hRMax hNR
/-- Repaired successive-sleep optimality: minimizing `modeConsPower` across all feasible sleep
modes `feasibleModes` (`0, ..., S`) achieves `optSuccessiveSleepPower` within `O(1 / N)`. -/
theorem theor_successive_sleep_mode {S : ℕ} {T p0 γ σSq alpha pMax R : ℝ} (hT : 0 < T)
    {thresh power : Fin (S + 1) → ℝ} (hsched : IsSuccessiveSleep S thresh power)
    (hp0 : power 0 ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R) (hRMax : R ≤ maxSlotRate σSq pMax) :
    let hne : ∀ N, (feasibleModes S N T σSq pMax R thresh).Nonempty := fun N ↦
      feasibleModes_nonempty N T ((isSuccessiveSleep_iff ..).mp hsched).1 hσ hpMax hR0 hRMax
    ((fun N : ℕ ↦ (feasibleModes S N T σSq pMax R thresh).inf' (hne N) (modeConsPower S N T p0 γ
      σSq alpha pMax R thresh power) - optSuccessiveSleepPower S N T p0 γ σSq alpha pMax R thresh
      power) =O[atTop] fun N : ℕ ↦ (1 : ℝ) / N) ∧
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ feasibleModes S N T σSq pMax R thresh, modeActiveSlots S N T p0 γ σSq
      alpha pMax R thresh power s ≤ modeSlotCapFloor N T (thresh s) ∧ avgRate N σSq (modeAlloc S N
      T p0 γ σSq alpha pMax R thresh power s) = R := by
  intro hne; refine ⟨(bestModePower_sub_optSuccessiveSleepPower_isBigO
      (Eventually.of_forall fun _ ↦ hT) hsched hp0 hγ hσ hα0 hα1 hpMax hR0 hRMax).congr'
    (Eventually.of_forall fun N ↦ by dsimp only; rw [bestModePower_eq_inf' (hne N)])
    (Eventually.of_forall fun _ ↦ rfl), ?_⟩
  filter_upwards [eventually_rate_ratio_ge hσ hpMax hR0 hRMax] with N ⟨hN, hNR⟩ s hs
  refine ⟨modeActiveSlots_le_floor .., avgRate_modeAlloc_eq hN T p0 γ alpha pMax hσ hR0 thresh
    power s (hNR.imp id fun h2 ↦ modeActiveSlots_pos_of_one_le hσ hpMax (lt_of_le_of_ne hR0 fun h0
    ↦ by rw [← h0, mul_zero, zero_div] at h2; norm_num at h2) hs ((by norm_num : (1 : ℝ) ≤
    2).trans h2))⟩
/-- Fixed-frame-duration specialization (`N * T_N = tFrame` with `T_N = tFrame / N`). -/
theorem theor_successive_sleep_mode_fixedFrame {S : ℕ} {tFrame p0 γ σSq alpha pMax R : ℝ} (htFrame
    : 0 < tFrame) {thresh power : Fin (S + 1) → ℝ} (hsched : IsSuccessiveSleep S thresh power)
    (hp0 : power 0 ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hpMax :
    0 ≤ pMax) (hR0 : 0 ≤ R) (hRMax : R ≤ maxSlotRate σSq pMax) : (fun N : ℕ ↦ bestModePower S N
    (tFrame / N) p0 γ σSq alpha pMax R thresh power - optSuccessiveSleepPower S N (tFrame / N) p0
    γ σSq alpha pMax R thresh power) =O[atTop] fun N : ℕ ↦ (1 : ℝ) / N :=
  bestModePower_sub_optSuccessiveSleepPower_isBigO (Eventually.mono (eventually_ge_atTop 1) fun
    _ hN ↦ div_pos htFrame (Nat.cast_pos.mpr hN)) hsched hp0 hγ hσ hα0 hα1 hpMax hR0 hRMax
/-- Fixed-frame mode-feasibility criterion (`N * T_N = tFrame`) for `thresh s ≤ c * tFrame` versus
`tFrame ≤ thresh s`. -/
theorem fixedFrame_mode_feasibility {S N : ℕ} (hN : 0 < N) {tFrame σSq pMax R : ℝ} (htFrame : 0 <
    tFrame) (hσ : 0 < σSq) (hpMax : 0 < pMax) (thresh : Fin (S + 1) → ℝ) : (∀ {s : Fin (S + 1)} {c
    : ℝ}, 0 ≤ c → c ≤ 1 → thresh s ≤ c * tFrame → R ≤ (1 - c) * maxSlotRate σSq pMax → s ∈
    feasibleModes S N (tFrame / N) σSq pMax R thresh) ∧ (∀ {s : Fin (S + 1)}, tFrame ≤ thresh s →
    0 < R → s ∉ feasibleModes S N (tFrame / N) σSq pMax R thresh) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hrMax_pos := maxSlotRate_pos hσ hpMax
  refine ⟨fun {s c} hc0 hc1 hts hR ↦ ?_, fun {s} hts hRpos ↦ ?_⟩
  · rw [mem_feasibleModes, modeSlotCapFloor]
    have hdiv_le : thresh s / (tFrame / N) ≤ c * N := (div_le_div_of_nonneg_right hts (div_pos
      htFrame hNpos).le).trans_eq (by field_simp [htFrame.ne', hNpos.ne'])
    have hfl_r : (⌊thresh s / (tFrame / N)⌋₊ : ℝ) ≤ c * N := by
      rcases lt_or_ge (thresh s / (tFrame / N)) 0 with hneg | hnn
      · rw [Nat.floor_of_nonpos hneg.le, Nat.cast_zero]; positivity
      · exact (Nat.floor_le hnn).trans hdiv_le
    rw [Nat.cast_sub (Nat.cast_le.mp (hfl_r.trans (by nlinarith)))]
    linarith [(div_le_iff₀ hrMax_pos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hR hNpos.le] :
      (N : ℝ) * R ≤ (1 - c) * N * maxSlotRate σSq pMax)]
  · rw [mem_feasibleModes, modeSlotCapFloor]
    have hge_N : (N : ℝ) ≤ thresh s / (tFrame / N) := (by field_simp [htFrame.ne', hNpos.ne'] :
      (N : ℝ) = tFrame / (tFrame / N)).trans_le (div_le_div_of_nonneg_right hts (div_pos htFrame
      hNpos).le)
    rw [Nat.sub_eq_zero_of_le (Nat.le_floor hge_N), Nat.cast_zero]
    exact not_le.mpr (by positivity)
/-- Instantiation on the five-mode 3GPP sleep schedule (`table2Thresh`, `table2Power`). -/
theorem table2_fixedFrame_isBigO {tFrame γ σSq alpha pMax R : ℝ} (htFrame : 0 < tFrame) (hγ : 0 ≤
    γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R) (hRMax
    : R ≤ maxSlotRate σSq pMax) : (fun N : ℕ ↦ bestModePower 4 N (tFrame / N) (table2Power 0) γ
    σSq alpha pMax R table2Thresh table2Power - optSuccessiveSleepPower 4 N (tFrame / N)
    (table2Power 0) γ σSq alpha pMax R table2Thresh table2Power) =O[atTop] fun N : ℕ ↦ (1 : ℝ) / N
    := theor_successive_sleep_mode_fixedFrame htFrame table2_isSuccessiveSleep le_rfl hγ hσ hα0
    hα1 hpMax hR0 hRMax
/-! ### Counterexamples to Truncated Mode Set `{0, ..., S - 1}` (`section:successive_sleep`) -/
/-- For `S = 1` (single sleep mode), `feasibleModesTrunc` contains only `0` and excludes `1`. -/
theorem feasibleModesTrunc_excludes_constSleep (N : ℕ) (T : ℝ) {σSq pMax R : ℝ} {thresh : Fin 2 →
    ℝ} (h0 : thresh 0 = 0) (hσ : 0 < σSq) (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R) (hRMax : R ≤
    maxSlotRate σSq pMax) : feasibleModesTrunc 1 N T σSq pMax R thresh = {0} ∧ (1 : Fin 2) ∉
    feasibleModesTrunc 1 N T σSq pMax R thresh := by
  refine ⟨?_, by simp [mem_feasibleModesTrunc]⟩; ext s; rw [mem_feasibleModesTrunc,
    Finset.mem_singleton]
  exact ⟨fun ⟨_, hs⟩ ↦ Fin.ext (Nat.lt_one_iff.mp hs), fun h ↦ h ▸ ⟨zero_mem_feasibleModes N T h0
    hσ hpMax hR0 hRMax, Nat.zero_lt_one⟩⟩
section Counterexample
local notation "ceT" => (![0, 0, 1] : Fin 3 → ℝ)
local notation "ceP" => (![2, 1, 0] : Fin 3 → ℝ)
local notation "ceG" => rateCostFn 2 0 1 1 (1 / 2)
local notation "ceR" p:max => charRate 2 p 1 1 (1 / 2)
local notation "ceCons" N:max s:max => modeConsPower 2 N 1 2 1 1 (1 / 2) 100 1 ceT ceP s
local notation "ceSlots" N:max s:max => modeActiveSlots 2 N 1 2 1 1 (1 / 2) 100 1 ceT ceP s
private lemma counterexample_isSuccessiveSleep : IsSuccessiveSleep 2 ceT ceP := by
  rw [isSuccessiveSleep_iff]; refine ⟨rfl, fun i j _ ↦ ?_, fun i j _ ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> simp
private lemma rpow_half_lt_of_lt_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a < b ^ (2 : ℝ)) :
    a ^ (1 / 2 : ℝ) < b :=
  (Real.rpow_lt_rpow ha h (by norm_num)).trans_eq (by rw [← Real.rpow_mul hb]; norm_num)
private lemma charRate_counterexample_bounds :
    1 < ceR 2 ∧ ceR 2 < ceR 1 ∧ ceR 1 < ceR 0 ∧ ceR 0 < 6 := by
  have h1half : ((1 : ℝ) ^ (1 / 2 : ℝ)) = 1 := Real.one_rpow _
  have hr01 : ceR 2 < ceR 1 := by
    rw [charRate_def, charRate_def, h1half, mul_one, sub_self, zero_div, div_one]
    exact charRateAux_strictMono_delta (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hr12 : ceR 1 < ceR 0 := by
    rw [charRate_def, charRate_def, h1half, mul_one, div_one, div_one]
    exact charRateAux_strictMono_delta (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hgt1 : 1 < ceR 2 := by
    by_contra hle; push Not at hle; have hlt := rateCostFn_strictMonoOn_Ici_charRate (le_rfl : (2
      : ℝ) ≤ 2) zero_lt_one zero_lt_one (by norm_num) (by norm_num) (Or.inl (by norm_num)) hle
      (hle.trans one_le_two) one_lt_two
    rw [rateCostFn_def, rateCostFn_def, h1half] at hlt; norm_num at hlt
    linarith [rpow_half_lt_of_lt_sq (by norm_num : (0 : ℝ) ≤ 3) zero_le_two (by norm_num)]
  have hlt6 : ceR 0 < 6 := by
    by_contra hge; push Not at hge
    have hlt := rateCostFn_strictAntiOn_Ioc_charRate (by norm_num : (0 : ℝ) ≤ 2) zero_lt_one
      zero_lt_one (by norm_num) (by norm_num) ⟨by norm_num, by linarith⟩ ⟨by norm_num, hge⟩
      (by norm_num : (4 : ℝ) < 6)
    have h63 : 7 < (63 : ℝ) ^ (1 / 2 : ℝ) := (by norm_num : (7 : ℝ) = (49 : ℝ) ^ (1 / 2 : ℝ)
      ).trans_lt (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num))
    rw [rateCostFn_def, rateCostFn_def, h1half] at hlt; norm_num at hlt
    linarith [rpow_half_lt_of_lt_sq (by norm_num : (0 : ℝ) ≤ 15) (by norm_num : (0 : ℝ) ≤ 4)
      (by norm_num)]
  exact ⟨hgt1, hr01, hr12, hlt6⟩
private lemma tendsto_counterexample_slotCost {rs : ℝ} (hrs : 0 < rs) :
    Tendsto (fun N : ℕ ↦ ceG ((N : ℝ) / roundNat ((N : ℝ) / rs))) atTop (𝓝 (ceG rs)) := by
  have hdiff0 : Tendsto (fun N : ℕ ↦ (roundNat ((N : ℝ) / rs) : ℝ) / N - 1 / rs) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a :=
      (1 / 2 : ℝ)))
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1; rw [Real.norm_eq_abs, show (roundNat ((N :
      ℝ) / rs) : ℝ) / N - 1 / rs = ((roundNat ((N : ℝ) / rs) : ℝ) - (N : ℝ) / rs) / N by
      field_simp [hNpos.ne', hrs.ne'], abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right (abs_roundNat_sub_le (by positivity)) hNpos.le
  have hinv := (by simpa using hdiff0.add_const (1 / rs) : Tendsto (fun N : ℕ ↦ (roundNat ((N : ℝ)
    / rs) : ℝ) / N) atTop (𝓝 (1 / rs))).inv₀ (one_div_ne_zero hrs.ne')
  rw [one_div, inv_inv] at hinv; exact ((rateCostFn_continuousOn 2 0 1 1 (1 / 2)).continuousAt
    (Ioi_mem_nhds hrs)).tendsto.comp (hinv.congr fun N ↦ inv_div _ (N : ℝ))
private lemma tendsto_counterexample_modeConsPower (s : Fin 3) :
    Tendsto (fun N : ℕ ↦ ceCons N s) atTop (𝓝 (ceG (ceR (ceP s)))) := by
  set rs := ceR (ceP s); obtain ⟨hgt1, hr01, hr12, hlt6⟩ := charRate_counterexample_bounds
  have hrs_gt1 : 1 < rs := by
    fin_cases s <;> [simpa [rs] using hgt1; exact lt_trans hgt1 (by simpa [rs] using hr01);
      exact lt_trans (lt_trans hgt1 hr01) (by simpa [rs] using hr12)]
  have hrs_lt6 : rs < 6 := by
    fin_cases s <;> [exact lt_trans (lt_trans hr01 hr12) hlt6;
      exact lt_trans (by simpa [rs] using hr12) hlt6; simpa [rs] using hlt6]
  have hrs_pos : 0 < rs := zero_lt_one.trans hrs_gt1
  have htilde : modeTildeRate 2 1 1 (1 / 2) 100 ceP s = rs := by
    rw [modeTildeRate, tildeRate_of_pos _ _ zero_lt_one]; exact min_eq_left (hrs_lt6.le.trans
      ((le_maxSlotRate_iff zero_lt_one (by norm_num)).mpr (by norm_num)))
  have hrem : Tendsto (fun N : ℕ ↦ ceCons N s - ceG ((N : ℝ) / roundNat ((N : ℝ) / rs)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a :=
      |residualSleepEnergy 2 ceT ceP 2|))
    filter_upwards [eventually_ge_atTop (max ⌈rs⌉₊ ⌈2 * rs / (rs - 1)⌉₊ + 2)] with N hN
    have hN_ge := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ⌈rs⌉₊ _).trans
      (Nat.le_of_add_right_le hN))); have hN_rs := (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_left _ ⌈2 * rs / (rs - 1)⌉₊).trans (Nat.le_of_add_right_le hN)))
    have hdiv_le : (N : ℝ) / rs ≤ (modeSlotCapFloor N 1 (ceT s) : ℝ) := by
      have hd : (N : ℝ) / rs ≤ (N : ℝ) - 2 :=
        (div_le_iff₀ hrs_pos).mpr (by nlinarith [(div_le_iff₀ (sub_pos.mpr hrs_gt1)).mp hN_ge])
      have hts_le1 : ⌊ceT s / (1 : ℝ)⌋₊ ≤ 1 := by fin_cases s <;> simp
      have hc : ((N - 1 : ℕ) : ℝ) ≤ (modeSlotCapFloor N 1 (ceT s) : ℝ) :=
        Nat.cast_le.mpr (by rw [modeSlotCapFloor]; omega)
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hc; linarith
    have hk_eq : ceSlots N s = roundNat ((N : ℝ) / rs) := by
      rw [modeActiveSlots, ite_eq_right_iff.mpr fun h ↦ by norm_num at h,
        ite_eq_right_iff.mpr fun h ↦ absurd (htilde ▸ h) hrs_pos.ne', htilde, mul_one,
        min_eq_left hdiv_le]
    have habs := abs_roundNat_sub_le (zero_le_one.trans ((one_le_div hrs_pos).mpr hN_rs))
    have hk_pos : 0 < roundNat ((N : ℝ) / rs) := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at habs
      linarith [(abs_le.mp habs).1, (one_le_div hrs_pos).mpr hN_rs]
    have heq : ceCons N s = ceG ((N : ℝ) / roundNat ((N : ℝ) / rs)) + piecewiseSleepEnergy 2 ceT
      ceP ((N - roundNat ((N : ℝ) / rs) : ℕ) * 1) / N := by
      rw [modeConsPower_eq_of_pos 1 2 1 100 zero_lt_one (by norm_num) zero_le_one ceT ceP s (hk_eq
        ▸ hk_pos), hk_eq, rateCostFn_def, one_mul, mul_one]
      field_simp [(Nat.cast_pos.mpr (by omega : 0 < N)).ne', (Nat.cast_pos.mpr hk_pos).ne']; ring
    rw [heq, add_sub_cancel_left, Real.norm_of_nonneg (div_nonneg (piecewiseSleepEnergy_nonneg
      counterexample_isSuccessiveSleep (by positivity)) N.cast_nonneg)]
    exact div_le_div_of_nonneg_right (((piecewiseSleepEnergy_le 2 ceT ceP 2 _).trans_eq (by rw
      [modeAffineEnergy_eq_residual, show ceP 2 = 0 from rfl, mul_zero, add_zero])).trans
      (le_abs_self _)) N.cast_nonneg
  simpa using (tendsto_counterexample_slotCost hrs_pos).add hrem
/-- Compiling counterexample to `{0, ..., S - 1}`: on `thresh = ![0, 0, 1]`, `power = ![2, 1, 0]`
satisfying `IsSuccessiveSleep 2` and positive-parameter feasibility, every mode in
`feasibleModesTrunc` exceeds `optSuccessiveSleepPower` by at least `c > 0` for all `N ≥ N₀`. -/
theorem feasibleModesTrunc_suboptimal_counterexample :
    let thresh : Fin 3 → ℝ := ![0, 0, 1]; let power : Fin 3 → ℝ := ![2, 1, 0]
    IsSuccessiveSleep 2 thresh power ∧ power 0 = 2 ∧ (1 : ℝ) ≤ maxSlotRate 1 100 ∧ ∃ c > 0, ∃ N₀ :
      ℕ, ∀ N ≥ N₀, ∀ s ∈ feasibleModesTrunc 2 N 1 1 100 1 thresh, optSuccessiveSleepPower 2 N 1 2
      1 1 (1 / 2) 100 1 thresh power + c ≤ modeConsPower 2 N 1 2 1 1 (1 / 2) 100 1 thresh power s
      := by
  intro thresh power; have hsched := counterexample_isSuccessiveSleep; have hmax6 : 6 ≤
    maxSlotRate 1 100 := (le_maxSlotRate_iff zero_lt_one (by norm_num)).mpr (by norm_num)
  obtain ⟨hgt1, hr01, hr12, _⟩ := charRate_counterexample_bounds; set r0 := ceR 2; set r1 := ceR 1
  set r2 := ceR 0; have hr0_pos := zero_lt_one.trans hgt1; have hr1_pos := hr0_pos.trans hr01
  have hg0 : ceG r2 < ceG r0 := rateCostFn_charRate_lt (by norm_num) zero_lt_one zero_lt_one (by
    norm_num) (by norm_num) (Or.inl (by norm_num)) hr0_pos (hr01.trans hr12).ne
  have hg1 : ceG r2 < ceG r1 := rateCostFn_charRate_lt (by norm_num) zero_lt_one zero_lt_one (by
    norm_num) (by norm_num) (Or.inl (by norm_num)) hr1_pos hr12.ne
  set c := (min (ceG r0) (ceG r1) - ceG r2) / 3; set K := (2 : ℝ) + 1 * (100 : ℝ) ^ (1 / 2 : ℝ)
  have hc_pos : 0 < c := div_pos (sub_pos.mpr (lt_min hg0 hg1)) (by norm_num)
  have t0 : Tendsto (fun N ↦ ceCons N 0) atTop (𝓝 (ceG r0)) := by
    simpa [r0] using tendsto_counterexample_modeConsPower 0
  have t1 : Tendsto (fun N ↦ ceCons N 1) atTop (𝓝 (ceG r1)) := by
    simpa [r1] using tendsto_counterexample_modeConsPower 1
  have t2 : Tendsto (fun N : ℕ ↦ ceCons N 2 + K / N) atTop (𝓝 (ceG r2)) := by
    simpa [r2, add_zero] using (tendsto_counterexample_modeConsPower 2).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := K))
  have hc0 : ceG r2 + 2 * c < ceG r0 := by dsimp [c]; linarith [min_le_left (ceG r0) (ceG r1)]
  have hc1 : ceG r2 + 2 * c < ceG r1 := by dsimp [c]; linarith [min_le_right (ceG r0) (ceG r1)]
  have hev := (t0.eventually (Ioi_mem_nhds hc0)).and ((t1.eventually (Ioi_mem_nhds hc1)).and
    ((t2.eventually (Iio_mem_nhds (by linarith : ceG r2 < ceG r2 + c))).and
      (eventually_ge_atTop (⌈maxSlotRate 1 100⌉₊ + 2))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev; refine ⟨hsched, rfl, (by norm_num : (1 : ℝ) ≤ 6
    ).trans hmax6, c, hc_pos, N₀, fun N hN s hs ↦ ?_⟩
  obtain ⟨h0N, h1N, h2N, hNbig⟩ := hN₀ N hN
  have hN_rm := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_of_add_right_le hNbig))
  have hs2 : (2 : Fin 3) ∈ feasibleModes 2 N 1 1 100 1 ceT := by
    rw [mem_feasibleModes, modeSlotCapFloor, show ceT 2 = 1 from rfl, div_one, Nat.floor_one,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, mul_one]
    linarith [div_le_div_of_nonneg_left N.cast_nonneg (by norm_num : (0 : ℝ) < 6) hmax6,
      (show (2 : ℝ) ≤ N by exact_mod_cast (by omega : 2 ≤ N))]
  have h1 : optSuccessiveSleepPower 2 N 1 2 1 1 (1 / 2) 100 1 ceT ceP ≤ ceCons N 2 + K / N :=
    optSuccessiveSleepPower_le_modeConsPower_add (by omega : 0 < N) zero_lt_one hsched (p0 := 2)
      (alpha := 1 / 2) (pMax := 100) (by norm_num) zero_le_one zero_lt_one (by norm_num)
      (by norm_num) zero_lt_one ((by norm_num : (1 : ℝ) ≤ 6).trans hmax6)
      (by rw [mul_one]; exact (one_le_div (by linarith)).mpr hN_rm) hs2
  have hs_lt : s.1 < 2 := (mem_feasibleModesTrunc.mp hs).2
  rcases s with ⟨_ | _ | _, _⟩ <;> [change _ ≤ ceCons N 0; change _ ≤ ceCons N 1;
    simp at hs_lt] <;> linarith
end Counterexample
end Papers.arxiv_2303_17898
end
