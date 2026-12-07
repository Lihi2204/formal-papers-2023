module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Rottenberg, "Information-Theoretic Study of Time-Domain Energy-Saving Techniques in
Radio Access", arXiv:2303.17898 (v2), https://arxiv.org/abs/2303.17898v2. Original paper
copyright (c) 2023 François Rottenberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2303_17898.CharRate

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Unconstrained Optimal Time-Slot and Power Allocation

Formalization of the unconstrained single-user power and active-slot optimization problem
(`eq:basic_problem` with `P_max → +∞`) for François Rottenberg, *Information-Theoretic Study of
Time-Domain Energy-Saving Techniques in Radio Access* (`arXiv:2303.17898v2`), under standard
Lean axioms.

## Main declarations

- **Feasibility and uniform slot allocation**: `IsRateFeasible`, `uniformActivePower`,
  `avgRate_uniformActivePower`, `isRateFeasible_uniformActivePower`, `unconstrainedSlotCost`,
  and `avgConsPower_uniformActivePower_eq`.
- **Ceil-floor selection**: `ceilfloor`, `ceilfloor_mem_Icc`, `ceilfloor_le_floor`,
  `ceilfloor_le_ceil`, `ceilfloor_le_of_eq`, and `ceilfloor_isMin_of_unimodal`.
- **General `(As1)`–`(As2)` solution (`lemma:no_max_problem`, Part A)**:
  `unconstrainedOptSlots` and `lemma_no_max_problem_general`.
- **Constant sleep power specialization (`(As3)`–`(As4)`, `lemma:no_max_problem`, Part B)**:
  `lemma_no_max_problem_constSleep_rate_zero`, `lemma_no_max_problem_constSleep`,
  `lemma_no_max_problem_constSleep_slotCost`, `lemma_no_max_problem_constSleep_eq_one`, and
  `lemma_no_max_problem_constSleep_gamma_zero`.
- **Load-dependent specialization (`lemma:PA_var_problem`)**: `lemma_PA_var_problem_rate_zero`,
  `lemma_PA_var_problem`, and `lemma_PA_var_problem_alpha_one`.

## Source correspondence

- `Section/Opt_allocation.tex` (`lemma:PA_var_problem`): `lemma_PA_var_problem_rate_zero`,
  `lemma_PA_var_problem`, `lemma_PA_var_problem_alpha_one`.
- `Section/Opt_allocation.tex` (`lemma:no_max_problem`, `eq:opt_p_n`, `eq:theor_no_max_problem`)
  and `Section/Appendix.tex` (`Appendix:proof_lemma_no_max_problem`):
  `unconstrainedOptSlots`, `lemma_no_max_problem_general`, `lemma_no_max_problem_constSleep`,
  `lemma_no_max_problem_constSleep_slotCost`, `lemma_no_max_problem_constSleep_eq_one`,
  `lemma_no_max_problem_constSleep_gamma_zero`.
-/

public section

noncomputable section

open Finset Set MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2303_17898

/-! ### Feasibility and Uniform Active-Slot Allocation (`eq:basic_problem`, `eq:opt_p_n`) -/

/-- Feasibility of active-slot count `activeCount` and slot powers `p` for target rate `R`
without a peak power constraint (`eq:basic_problem`). -/
@[nolint defsWithUnderscore]
def IsRateFeasible (N : ℕ) (σSq R : ℝ) (activeCount : ℕ) (p : Fin N → ℝ) : Prop :=
  activeCount ≤ N ∧ (∀ n, 0 ≤ p n) ∧ (∀ n : Fin N, activeCount ≤ n.1 → p n = 0) ∧
    avgRate N σSq p = R

/-- Characterization of `IsRateFeasible`. -/
theorem isRateFeasible_iff (N : ℕ) (σSq R : ℝ) (activeCount : ℕ) (p : Fin N → ℝ) :
    IsRateFeasible N σSq R activeCount p ↔
      activeCount ≤ N ∧ (∀ n, 0 ≤ p n) ∧ (∀ n : Fin N, activeCount ≤ n.1 → p n = 0) ∧
        avgRate N σSq p = R := by
  rfl

/-- Zero active slots and zero slot powers are rate-feasible for target rate `R = 0`. -/
theorem isRateFeasible_zero (N : ℕ) (σSq : ℝ) : IsRateFeasible N σSq 0 0 (fun _ ↦ 0) :=
  ⟨Nat.zero_le N, fun _ ↦ le_rfl, fun _ _ ↦ rfl, by simp [avgRate_def]⟩

/-- A strictly positive target rate requires at least one active slot. -/
theorem IsRateFeasible.pos_activeCount {N activeCount : ℕ} {σSq R : ℝ} {p : Fin N → ℝ}
    (hR : 0 < R) (hfeas : IsRateFeasible N σSq R activeCount p) : 0 < activeCount := by
  by_contra hzero
  obtain rfl : activeCount = 0 := Nat.eq_zero_of_not_pos hzero
  have hp0 : ∀ n : Fin N, p n = 0 := fun n ↦ hfeas.2.2.1 n (Nat.zero_le n.1)
  have hr0 : avgRate N σSq p = 0 := by simp [avgRate_def, hp0]
  linarith [hfeas.2.2.2]

/-- If the target rate is `0` and `σ² > 0`, any feasible allocation vanishes identically. -/
theorem IsRateFeasible.eq_zero_of_rate_zero {N activeCount : ℕ} {σSq : ℝ} {p : Fin N → ℝ}
    (hσ : 0 < σSq) (hfeas : IsRateFeasible N σSq 0 activeCount p) (n : Fin N) : p n = 0 := by
  by_cases hN : N = 0
  · subst hN; exact Fin.elim0 n
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hsum : ∑ m : Fin N, slotRate σSq (p m) = 0 := by
    have h := hfeas.2.2.2; rw [avgRate_def, div_eq_zero_iff] at h
    exact h.resolve_right hNpos.ne'
  have hslot : slotRate σSq (p n) = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
    slotRate_nonneg hσ (hfeas.2.1 m)).mp hsum n (Finset.mem_univ n)
  simpa using (slotRate_eq_iff hσ (hfeas.2.1 n)).mp hslot

/-- Uniform active-slot power allocation `pₙ = (2^{R N / N_a} - 1) σ²` for `n < N_a` and `0`
otherwise (`eq:opt_p_n`). -/
@[nolint defsWithUnderscore]
def uniformActivePower (N activeCount : ℕ) (σSq R : ℝ) : Fin N → ℝ :=
  fun n ↦ if n.1 < activeCount then (2 ^ (R * N / activeCount) - 1) * σSq else 0

/-- Definitional unfolding of `uniformActivePower`. -/
theorem uniformActivePower_def (N activeCount : ℕ) (σSq R : ℝ) :
    uniformActivePower N activeCount σSq R =
      fun n ↦ if n.1 < activeCount then (2 ^ (R * N / activeCount) - 1) * σSq else 0 := by
  rfl

/-- Pointwise evaluation of `uniformActivePower`. -/
@[simp]
theorem uniformActivePower_apply (N activeCount : ℕ) (σSq R : ℝ) (n : Fin N) :
    uniformActivePower N activeCount σSq R n =
      if n.1 < activeCount then (2 ^ (R * N / activeCount) - 1) * σSq else 0 := by
  rfl

/-- Non-negativity of `uniformActivePower` whenever `σ² ≥ 0` and `R ≥ 0`. -/
theorem uniformActivePower_nonneg (N activeCount : ℕ) {σSq R : ℝ} (hσ : 0 ≤ σSq) (hR : 0 ≤ R)
    (n : Fin N) : 0 ≤ uniformActivePower N activeCount σSq R n := by
  rw [uniformActivePower_apply]; split_ifs
  · exact mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow one_le_two (by positivity))) hσ
  · exact le_rfl

/-- At `R = 0`, `uniformActivePower` vanishes identically. -/
theorem uniformActivePower_rate_zero (N activeCount : ℕ) (σSq : ℝ) (n : Fin N) :
    uniformActivePower N activeCount σSq 0 n = 0 := by
  simp [uniformActivePower_apply]

/-- The uniform active-slot allocation achieves average rate `R` when `1 ≤ activeCount ≤ N`,
`σ² > 0`, and `R ≥ 0`. -/
theorem avgRate_uniformActivePower {N activeCount : ℕ} (hk : 1 ≤ activeCount)
    (hle : activeCount ≤ N) {σSq R : ℝ} (hσ : 0 < σSq) (hR : 0 ≤ R) :
    avgRate N σSq (uniformActivePower N activeCount σSq R) = R := by
  have hkpos : (0 : ℝ) < activeCount := Nat.cast_pos.mpr hk
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le hk hle)
  have hq0 : 0 ≤ ((2 : ℝ) ^ (R * (N : ℝ) / activeCount) - 1) * σSq :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow one_le_two (by positivity))) hσ.le
  rw [uniformActivePower_def, avgRate_uniform hle, (slotRate_eq_iff hσ hq0).mpr rfl]
  field_simp [hkpos.ne', hNpos.ne']

/-- Feasibility of `uniformActivePower` for `1 ≤ activeCount ≤ N`, `σ² > 0`, and `R ≥ 0`. -/
theorem isRateFeasible_uniformActivePower {N activeCount : ℕ} (hk : 1 ≤ activeCount)
    (hle : activeCount ≤ N) {σSq R : ℝ} (hσ : 0 < σSq) (hR : 0 ≤ R) :
    IsRateFeasible N σSq R activeCount (uniformActivePower N activeCount σSq R) :=
  ⟨hle, uniformActivePower_nonneg N activeCount hσ.le hR,
    fun n hn ↦ by simp [uniformActivePower_apply, not_lt.mpr hn],
    avgRate_uniformActivePower hk hle hσ hR⟩

/-- Feasibility of `uniformActivePower N 0 σSq 0` at zero target rate. -/
theorem isRateFeasible_uniformActivePower_zero (N : ℕ) (σSq : ℝ) :
    IsRateFeasible N σSq 0 0 (uniformActivePower N 0 σSq 0) := by
  have h : uniformActivePower N 0 σSq 0 = fun _ ↦ 0 := by ext n; simp [uniformActivePower_apply]
  rw [h]; exact isRateFeasible_zero N σSq

/-- Unconstrained active-slot objective in `k` active slots (`eq:theor_no_max_problem`):
`(k / N) (P₀ + γ σ^{2α} (2^{R N / k} - 1)^α) + E_sleep((N - k) T) / (N T)`. -/
@[nolint defsWithUnderscore]
def unconstrainedSlotCost (N : ℕ) (T p0 γ σSq alpha R : ℝ) (eSleep : ℝ → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) / N * (p0 + γ * σSq ^ alpha * (2 ^ (R * N / k) - 1) ^ alpha) +
    eSleep (((N - k : ℕ) : ℝ) * T) / (N * T)

/-- Definitional unfolding of `unconstrainedSlotCost`. -/
theorem unconstrainedSlotCost_def (N : ℕ) (T p0 γ σSq alpha R : ℝ) (eSleep : ℝ → ℝ) (k : ℕ) :
    unconstrainedSlotCost N T p0 γ σSq alpha R eSleep k =
      (k : ℝ) / N * (p0 + γ * σSq ^ alpha * (2 ^ (R * N / k) - 1) ^ alpha) +
        eSleep (((N - k : ℕ) : ℝ) * T) / (N * T) := by
  rfl

/-- At `k = 0`, `unconstrainedSlotCost` reduces to the pure sleep-mode average power. -/
theorem unconstrainedSlotCost_zero (N : ℕ) (T p0 γ σSq alpha R : ℝ) (eSleep : ℝ → ℝ) :
    unconstrainedSlotCost N T p0 γ σSq alpha R eSleep 0 = eSleep ((N : ℝ) * T) / (N * T) := by
  simp [unconstrainedSlotCost_def]

private lemma sum_fin_lt_const {N k : ℕ} (hk : k ≤ N) (c : ℝ) :
    ∑ _n : Fin N with _n.1 < k, c = (k : ℝ) * c := by
  let e : {n : Fin N // n.1 < k} ≃ Fin k :=
    { toFun := fun n ↦ ⟨n.1.1, n.2⟩
      invFun := fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩, i.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard : (Finset.univ.filter fun n : Fin N ↦ n.1 < k).card = k := by
    rw [← Fintype.card_coe]; simpa using Fintype.card_congr e
  rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- Average consumed power evaluated on `uniformActivePower N k σSq R` equals
`unconstrainedSlotCost ... k` for all `k ≤ N`. -/
theorem avgConsPower_uniformActivePower_eq {N k : ℕ} (hk : k ≤ N)
    {T p0 γ σSq alpha R : ℝ} (hσ : 0 ≤ σSq) (hα : 0 < alpha) (hR : 0 ≤ R) (eSleep : ℝ → ℝ) :
    avgConsPower N T p0 γ alpha eSleep k (uniformActivePower N k σSq R) =
      unconstrainedSlotCost N T p0 γ σSq alpha R eSleep k := by
  rw [avgConsPower_def, unconstrainedSlotCost_def, loadDepPower_def]
  rcases Nat.eq_zero_or_pos k with rfl | _hk_pos
  · rw [Finset.sum_eq_zero fun n _ ↦ by simp [Real.zero_rpow hα.ne']]; simp
  · have hzero : ∀ n : Fin N, k ≤ n.1 → uniformActivePower N k σSq R n = 0 := fun n hn ↦ by
      simp [not_lt.mpr hn]
    have hpow_nn : 0 ≤ (2 : ℝ) ^ (R * (N : ℝ) / k) - 1 :=
      sub_nonneg.mpr (Real.one_le_rpow one_le_two (by positivity))
    have hsum : ∑ n : Fin N, (uniformActivePower N k σSq R n) ^ alpha =
        (k : ℝ) * (((2 : ℝ) ^ (R * (N : ℝ) / k) - 1) ^ alpha * σSq ^ alpha) := by
      rw [sum_rpow_eq_sum_lt (activeCount := k) hα hzero]
      calc ∑ n : Fin N with n.1 < k, (uniformActivePower N k σSq R n) ^ alpha
          = ∑ _n : Fin N with _n.1 < k, (((2 : ℝ) ^ (R * (N : ℝ) / k) - 1) * σSq) ^ alpha :=
              Finset.sum_congr rfl fun n hn ↦ by
                rw [uniformActivePower_apply, ite_eq_left_iff.mpr fun h ↦
                  False.elim (h (Finset.mem_filter.mp hn).2)]
        _ = (k : ℝ) * (((2 : ℝ) ^ (R * (N : ℝ) / k) - 1) * σSq) ^ alpha := sum_fin_lt_const hk _
        _ = (k : ℝ) * (((2 : ℝ) ^ (R * (N : ℝ) / k) - 1) ^ alpha * σSq ^ alpha) := by
              rw [Real.mul_rpow hpow_nn hσ]
    rw [hsum]; ring

/-- Constant-sleep power evaluated on `uniformActivePower N k σSq R` agrees with
`unconstrainedSlotCost ... (fun t ↦ pSleep * t) k` for `T > 0` and `k ≤ N`. -/
theorem avgConsPowerConstSleep_uniformActivePower_eq {N k : ℕ} (hk : k ≤ N)
    {T p0 pSleep γ σSq alpha R : ℝ} (hT : 0 < T) (hσ : 0 ≤ σSq) (hα : 0 < alpha) (hR : 0 ≤ R) :
    avgConsPowerConstSleep N p0 pSleep γ alpha k (uniformActivePower N k σSq R) =
      unconstrainedSlotCost N T p0 γ σSq alpha R (fun t ↦ pSleep * t) k := by
  rw [← avgConsPower_constSleep_eq N hT, avgConsPower_uniformActivePower_eq hk hσ hα hR]

/-! ### Ceil-Floor Operator (`ceilfloor`) -/

/-- Ceil-floor operator selecting among the clamped lower integer `min hi (max lo ⌊x⌋₊)` and
upper integer `min hi (max lo ⌈x⌉₊)` the one minimizing cost `f`. -/
@[nolint defsWithUnderscore]
def ceilfloor (f : ℕ → ℝ) (lo hi : ℕ) (x : ℝ) : ℕ :=
  if f (min hi (max lo ⌊x⌋₊)) ≤ f (min hi (max lo ⌈x⌉₊)) then
    min hi (max lo ⌊x⌋₊)
  else
    min hi (max lo ⌈x⌉₊)

/-- Definitional unfolding of `ceilfloor`. -/
theorem ceilfloor_def (f : ℕ → ℝ) (lo hi : ℕ) (x : ℝ) :
    ceilfloor f lo hi x =
      if f (min hi (max lo ⌊x⌋₊)) ≤ f (min hi (max lo ⌈x⌉₊)) then
        min hi (max lo ⌊x⌋₊)
      else
        min hi (max lo ⌈x⌉₊) := by
  rfl

/-- `ceilfloor` always returns one of the two clamped bounding integers. -/
theorem ceilfloor_eq_left_or_right (f : ℕ → ℝ) (lo hi : ℕ) (x : ℝ) :
    ceilfloor f lo hi x = min hi (max lo ⌊x⌋₊) ∨
      ceilfloor f lo hi x = min hi (max lo ⌈x⌉₊) := by
  rw [ceilfloor_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- When `lo ≤ hi`, `ceilfloor` lies in `[lo, hi]`. -/
theorem ceilfloor_mem_Icc (f : ℕ → ℝ) {lo hi : ℕ} (h : lo ≤ hi) (x : ℝ) :
    ceilfloor f lo hi x ∈ Set.Icc lo hi := by
  rcases ceilfloor_eq_left_or_right f lo hi x with heq | heq <;> rw [heq] <;>
    exact ⟨le_min h (le_max_left _ _), min_le_left _ _⟩

/-- `ceilfloor` improves on the clamped floor `min hi (max lo ⌊x⌋₊)`. -/
theorem ceilfloor_le_floor (f : ℕ → ℝ) (lo hi : ℕ) (x : ℝ) :
    f (ceilfloor f lo hi x) ≤ f (min hi (max lo ⌊x⌋₊)) := by
  rw [ceilfloor_def]; split_ifs with h <;> [exact le_rfl; exact (not_le.mp h).le]

/-- `ceilfloor` improves on the clamped ceiling `min hi (max lo ⌈x⌉₊)`. -/
theorem ceilfloor_le_ceil (f : ℕ → ℝ) (lo hi : ℕ) (x : ℝ) :
    f (ceilfloor f lo hi x) ≤ f (min hi (max lo ⌈x⌉₊)) := by
  rw [ceilfloor_def]; split_ifs with h <;> [exact h; exact le_rfl]

/-- `ceilfloor` achieves cost at most that of either clamped bounding integer. -/
theorem ceilfloor_le_of_eq {f : ℕ → ℝ} {lo hi : ℕ} {x : ℝ} {k : ℕ}
    (hk : k = min hi (max lo ⌊x⌋₊) ∨ k = min hi (max lo ⌈x⌉₊)) :
    f (ceilfloor f lo hi x) ≤ f k := by
  rcases hk with rfl | rfl <;> [exact ceilfloor_le_floor ..; exact ceilfloor_le_ceil ..]

/-- When `hi ≤ x`, `ceilfloor` saturates at `hi`. -/
theorem ceilfloor_eq_hi_of_le (f : ℕ → ℝ) (lo : ℕ) {hi : ℕ} {x : ℝ} (hx : (hi : ℝ) ≤ x) :
    ceilfloor f lo hi x = hi := by
  have hf : hi ≤ ⌊x⌋₊ := Nat.le_floor hx
  have h1 : min hi (max lo ⌊x⌋₊) = hi := min_eq_left (le_trans hf (le_max_right _ _))
  have h2 : min hi (max lo ⌈x⌉₊) = hi :=
    min_eq_left (le_trans (le_trans hf (Nat.floor_le_ceil x)) (le_max_right _ _))
  rcases ceilfloor_eq_left_or_right f lo hi x with heq | heq <;>
    [rwa [h1] at heq; rwa [h2] at heq]

/-- When `x ≤ lo`, `ceilfloor` saturates at `lo`. -/
theorem ceilfloor_eq_lo_of_le (f : ℕ → ℝ) {lo hi : ℕ} (h : lo ≤ hi) {x : ℝ}
    (hx : x ≤ (lo : ℝ)) : ceilfloor f lo hi x = lo := by
  have h1 : min hi (max lo ⌊x⌋₊) = lo := by
    rw [max_eq_left (Nat.floor_le_of_le hx), min_eq_right h]
  have h2 : min hi (max lo ⌈x⌉₊) = lo := by
    rw [max_eq_left (Nat.ceil_le.mpr hx), min_eq_right h]
  rcases ceilfloor_eq_left_or_right f lo hi x with heq | heq <;>
    [rwa [h1] at heq; rwa [h2] at heq]

/-- Clamping the continuous argument by `min x hi` preserves `ceilfloor`. -/
theorem ceilfloor_min_right (f : ℕ → ℝ) (lo hi : ℕ) (x : ℝ) :
    ceilfloor f lo hi (min x (hi : ℝ)) = ceilfloor f lo hi x := by
  rcases le_total x hi with hle | hge
  · rw [min_eq_left hle]
  · rw [min_eq_right hge, ceilfloor_eq_hi_of_le f lo le_rfl, ceilfloor_eq_hi_of_le f lo hge]

/-- Congruence of `ceilfloor` under pointwise agreement on `[lo, hi]`. -/
theorem ceilfloor_congr {f g : ℕ → ℝ} {lo hi : ℕ} (h : lo ≤ hi)
    (hfg : ∀ k ∈ Set.Icc lo hi, f k = g k) (x : ℝ) :
    ceilfloor f lo hi x = ceilfloor g lo hi x := by
  rw [ceilfloor_def, ceilfloor_def,
    hfg _ ⟨le_min h (le_max_left _ _), min_le_left _ _⟩,
    hfg _ ⟨le_min h (le_max_left _ _), min_le_left _ _⟩]

/-- Discrete unimodal minimization: if `f` is non-increasing on `[lo, hi] ∩ (-∞, xStar]` and
non-decreasing on `[lo, hi] ∩ [xStar, ∞)`, then `ceilfloor f lo hi xStar` minimizes `f` over
`[lo, hi]`. -/
theorem ceilfloor_isMin_of_unimodal {f : ℕ → ℝ} {lo hi : ℕ} (h : lo ≤ hi) {xStar : ℝ}
    (hx : 0 ≤ xStar)
    (hLeft : ∀ k₁ k₂ : ℕ, lo ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ hi → (k₂ : ℝ) ≤ xStar → f k₂ ≤ f k₁)
    (hRight : ∀ k₁ k₂ : ℕ, lo ≤ k₁ → xStar ≤ (k₁ : ℝ) → k₁ ≤ k₂ → k₂ ≤ hi → f k₁ ≤ f k₂)
    {k : ℕ} (hk : k ∈ Set.Icc lo hi) :
    f (ceilfloor f lo hi xStar) ≤ f k := by
  let c₁ := min hi (max lo ⌊xStar⌋₊)
  let c₂ := min hi (max lo ⌈xStar⌉₊)
  have hceil_le : ⌈xStar⌉₊ ≤ ⌊xStar⌋₊ + 1 :=
    Nat.ceil_le.mpr (by exact_mod_cast (Nat.lt_floor_add_one xStar).le)
  have hmax_le : max lo ⌈xStar⌉₊ ≤ max lo ⌊xStar⌋₊ + 1 :=
    max_le (Nat.le_succ_of_le (le_max_left _ _))
      (le_trans hceil_le (Nat.add_le_add_right (le_max_right _ _) 1))
  have hc₂_le : c₂ ≤ c₁ + 1 := by
    dsimp [c₁, c₂]; rcases le_total hi (max lo ⌊xStar⌋₊) with hle | hle
    · rw [min_eq_left hle]; exact le_trans (min_le_left _ _) (Nat.le_succ _)
    · rw [min_eq_right hle]; exact le_trans (min_le_right _ _) hmax_le
  rcases le_or_gt k c₁ with hk1 | hk1
  · refine le_trans (ceilfloor_le_floor f lo hi xStar) ?_
    by_cases hclo : c₁ = lo
    · have hkeq : k = c₁ := by have := hk.1; omega
      rw [hkeq]
    · have hlt : lo < c₁ := lt_of_le_of_ne (le_min h (le_max_left _ _)) (Ne.symm hclo)
      have hlo_lt_fl : lo < ⌊xStar⌋₊ := by
        by_contra hle; push Not at hle
        have hlt' := hlt; dsimp [c₁] at hlt'; rw [max_eq_left hle] at hlt'; omega
      have hc1_le_fl : c₁ ≤ ⌊xStar⌋₊ := by
        dsimp [c₁]; rw [max_eq_right hlo_lt_fl.le]; exact min_le_right _ _
      exact hLeft k c₁ hk.1 hk1 (min_le_left _ _)
        (le_trans (Nat.cast_le.mpr hc1_le_fl) (Nat.floor_le hx))
  · have hk2 : c₂ ≤ k := by omega
    refine le_trans (ceilfloor_le_ceil f lo hi xStar) ?_
    by_cases hchi : c₂ = hi
    · have hkeq : k = c₂ := by have := hk.2; omega
      rw [hkeq]
    · have hlt_max : max lo ⌈xStar⌉₊ < hi := by
        by_contra hle; push Not at hle; exact hchi (min_eq_left hle)
      have hc2_eq : c₂ = max lo ⌈xStar⌉₊ := min_eq_right hlt_max.le
      exact hRight c₂ k (le_min h (le_max_left _ _))
        (le_trans (Nat.le_ceil xStar) (Nat.cast_le.mpr (hc2_eq ▸ le_max_right _ _))) hk2 hk.2

/-! ### General `(As1)`–`(As2)` Optimality (`lemma:no_max_problem`, Part A) -/

/-- Optimal active-slot count `N_a ∈ {1, ..., N}` minimizing `unconstrainedSlotCost` when
`R > 0`, and `0` when `R ≤ 0` (`eq:theor_no_max_problem`). -/
@[nolint defsWithUnderscore]
def unconstrainedOptSlots (N : ℕ) (T p0 γ σSq alpha R : ℝ) (eSleep : ℝ → ℝ) : ℕ :=
  if hN : 0 < N then
    if 0 < R then
      Classical.choose
        ((Finset.Icc 1 N).exists_min_image
          (unconstrainedSlotCost N T p0 γ σSq alpha R eSleep) (Finset.nonempty_Icc.mpr hN))
    else 0
  else 0

/-- At `R = 0`, `unconstrainedOptSlots` returns `0`. -/
theorem unconstrainedOptSlots_rate_zero (N : ℕ) (T p0 γ σSq alpha : ℝ) (eSleep : ℝ → ℝ) :
    unconstrainedOptSlots N T p0 γ σSq alpha 0 eSleep = 0 := by
  rw [unconstrainedOptSlots]; split_ifs with hN hR <;> [linarith; rfl; rfl]

/-- For `N > 0` and `R > 0`, `unconstrainedOptSlots` lies in `[1, N]`. -/
theorem unconstrainedOptSlots_mem_Icc {N : ℕ} (hN : 0 < N) {T p0 γ σSq alpha R : ℝ}
    (hR : 0 < R) (eSleep : ℝ → ℝ) :
    unconstrainedOptSlots N T p0 γ σSq alpha R eSleep ∈ Set.Icc 1 N := by
  rw [unconstrainedOptSlots]; split_ifs
  exact Finset.mem_Icc.mp (Classical.choose_spec
    ((Finset.Icc 1 N).exists_min_image
      (unconstrainedSlotCost N T p0 γ σSq alpha R eSleep) (Finset.nonempty_Icc.mpr hN))).1

/-- For `N > 0` and `R > 0`, `unconstrainedOptSlots` minimizes `unconstrainedSlotCost` over
`[1, N]`. -/
theorem unconstrainedSlotCost_optSlots_le {N : ℕ} (hN : 0 < N) {T p0 γ σSq alpha R : ℝ}
    (hR : 0 < R) (eSleep : ℝ → ℝ) {k : ℕ} (hk : k ∈ Set.Icc 1 N) :
    unconstrainedSlotCost N T p0 γ σSq alpha R eSleep
      (unconstrainedOptSlots N T p0 γ σSq alpha R eSleep) ≤
      unconstrainedSlotCost N T p0 γ σSq alpha R eSleep k := by
  rw [unconstrainedOptSlots]; split_ifs
  exact (Classical.choose_spec
    ((Finset.Icc 1 N).exists_min_image
      (unconstrainedSlotCost N T p0 γ σSq alpha R eSleep)
      (Finset.nonempty_Icc.mpr hN))).2 k (Finset.mem_Icc.mpr hk)

/-- If `kStar ∈ [1, N]` strictly minimizes `unconstrainedSlotCost` over `[1, N]`, then
`unconstrainedOptSlots` equals `kStar`. -/
theorem eq_unconstrainedOptSlots_of_unique_min {N kStar : ℕ} (hN : 0 < N)
    {T p0 γ σSq alpha R : ℝ} (hR : 0 < R) (eSleep : ℝ → ℝ) (hk : kStar ∈ Set.Icc 1 N)
    (hstrict : ∀ k ∈ Set.Icc 1 N, k ≠ kStar →
      unconstrainedSlotCost N T p0 γ σSq alpha R eSleep kStar <
        unconstrainedSlotCost N T p0 γ σSq alpha R eSleep k) :
    unconstrainedOptSlots N T p0 γ σSq alpha R eSleep = kStar := by
  by_contra hne
  have hopt_mem := unconstrainedOptSlots_mem_Icc (T := T) (p0 := p0) (γ := γ) (σSq := σSq)
    (alpha := alpha) hN hR eSleep
  have hle := unconstrainedSlotCost_optSlots_le (T := T) (p0 := p0) (γ := γ) (σSq := σSq)
    (alpha := alpha) hN hR eSleep hk
  linarith [hstrict _ hopt_mem hne]

/-- Feasibility of `uniformActivePower` at `unconstrainedOptSlots`. -/
theorem isRateFeasible_unconstrainedOptSlots {N : ℕ} (hN : 0 < N) {T p0 γ σSq alpha R : ℝ}
    (hσ : 0 < σSq) (hR : 0 ≤ R) (eSleep : ℝ → ℝ) :
    IsRateFeasible N σSq R (unconstrainedOptSlots N T p0 γ σSq alpha R eSleep)
      (uniformActivePower N (unconstrainedOptSlots N T p0 γ σSq alpha R eSleep) σSq R) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · rw [unconstrainedOptSlots_rate_zero]; exact isRateFeasible_uniformActivePower_zero N σSq
  · have hmem := unconstrainedOptSlots_mem_Icc (T := T) (p0 := p0) (γ := γ) (σSq := σSq)
      (alpha := alpha) hN hRpos eSleep
    exact isRateFeasible_uniformActivePower hmem.1 hmem.2 hσ hR

private lemma sleepEnergy_mono_active_slot {N k m : ℕ} (hN : 0 < N) {T p0 : ℝ} (hT : 0 < T)
    {pSleep : ℝ → ℝ} (hanti : AntitoneOn pSleep (Set.Ici 0)) (hp0 : pSleep 0 ≤ p0)
    (hkm : k ≤ m) (hmN : m ≤ N) :
    (k : ℝ) / N * p0 + sleepEnergy pSleep (((N - k : ℕ) : ℝ) * T) / (N * T) ≤
      (m : ℝ) / N * p0 + sleepEnergy pSleep (((N - m : ℕ) : ℝ) * T) / (N * T) := by
  let t₁ : ℝ := ((N - m : ℕ) : ℝ) * T
  let t₂ : ℝ := ((N - k : ℕ) : ℝ) * T
  have ht₁_nn : 0 ≤ t₁ := by dsimp [t₁]; positivity
  have ht₁₂ : t₁ ≤ t₂ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hkm N)) hT.le
  have hint1 : IntervalIntegrable pSleep volume 0 t₁ := (hanti.mono fun t ht ↦ by
    rw [Set.uIcc_of_le ht₁_nn] at ht; exact ht.1).intervalIntegrable
  have hint2 : IntervalIntegrable pSleep volume t₁ t₂ := (hanti.mono fun t ht ↦ by
    rw [Set.uIcc_of_le ht₁₂] at ht; exact le_trans ht₁_nn ht.1).intervalIntegrable
  have hsplit : sleepEnergy pSleep t₂ - sleepEnergy pSleep t₁ = ∫ x in t₁..t₂, pSleep x := by
    rw [sleepEnergy_def, sleepEnergy_def,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; ring
  have hint_ub : ∫ x in t₁..t₂, pSleep x ≤ (t₂ - t₁) * p0 := by
    have hconst : ∫ _x in t₁..t₂, p0 = (t₂ - t₁) * p0 := by simp [smul_eq_mul]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on ht₁₂ hint2 intervalIntegrable_const fun x hx ↦
      le_trans (hanti le_rfl (le_trans ht₁_nn hx.1) (le_trans ht₁_nn hx.1)) hp0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiv :=
    div_le_div_of_nonneg_right (le_trans (le_of_eq hsplit) hint_ub) (mul_pos hNpos hT).le
  have hdiff_t : (t₂ - t₁) * p0 / ((N : ℝ) * T) = (m : ℝ) / N * p0 - (k : ℝ) / N * p0 := by
    dsimp [t₁, t₂]; rw [Nat.cast_sub (le_trans hkm hmN), Nat.cast_sub hmN]
    field_simp [hNpos.ne', hT.ne']; ring
  rw [hdiff_t, sub_div] at hdiv; dsimp [t₁, t₂] at hdiv; linarith

private lemma sum_fin_lt_eq {N m : ℕ} (hmN : m ≤ N) (f : Fin N → ℝ)
    (hf : ∀ n : Fin N, m ≤ n.1 → f n = 0) :
    ∑ n : Fin N, f n = ∑ i : Fin m, f ⟨i.1, lt_of_lt_of_le i.2 hmN⟩ := by
  have hsub : ∑ n : Fin N, f n = ∑ n : Fin N with n.1 < m, f n := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hn ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hn; exact hf n hn
  rw [hsub]; symm
  exact Finset.sum_bij (fun (i : Fin m) _ ↦ (⟨i.1, lt_of_lt_of_le i.2 hmN⟩ : Fin N))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
    (fun n hn ↦ ⟨⟨n.1, (Finset.mem_filter.mp hn).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma exists_uniform_le_loadDepPower {N m : ℕ} (hN : 0 < N) {σSq γ alpha R : ℝ}
    (hσ : 0 < σSq) (hγ : 0 < γ) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hR : 0 < R)
    {p : Fin N → ℝ} (hfeas : IsRateFeasible N σSq R m p) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧
      loadDepPower N γ alpha (uniformActivePower N k σSq R) ≤ loadDepPower N γ alpha p := by
  have hm_pos : 0 < m := hfeas.pos_activeCount hR
  have hmN : m ≤ N := hfeas.1
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let pRestr : Fin m → ℝ := fun i ↦ p ⟨i.1, lt_of_lt_of_le i.2 hmN⟩
  have hsum_rate : ∑ i : Fin m, slotRate σSq (pRestr i) = ∑ n : Fin N, slotRate σSq (p n) :=
    (sum_fin_lt_eq hmN (fun n ↦ slotRate σSq (p n)) fun n hn ↦ by
      rw [hfeas.2.2.1 n hn, slotRate_zero]).symm
  have hsum_rpow : ∑ i : Fin m, (pRestr i) ^ alpha = ∑ n : Fin N, (p n) ^ alpha :=
    (sum_fin_lt_eq hmN (fun n ↦ (p n) ^ alpha) fun n hn ↦ by
      rw [hfeas.2.2.1 n hn, Real.zero_rpow hα0.ne']).symm
  have havg_pRestr : avgRate m σSq pRestr = R * N / m := by
    rw [avgRate_def, hsum_rate]
    have h := hfeas.2.2.2; rw [avgRate_def] at h; rw [(div_eq_iff hN_real.ne').mp h]
  let B : ℝ := (2 ^ (R * N) - 1) * σSq
  let K0 : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 B
  let C : Set (Fin m → ℝ) := K0 ∩ (avgRate m σSq) ⁻¹' {R * N / m}
  have hbound : ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) → avgRate m σSq q = R * N / m → q ∈ K0 := by
    intro q hq hqr i _
    refine ⟨hq i, (slotRate_le_iff hσ (hq i)).mp ?_⟩
    have hsingle := Finset.single_le_sum (fun j _ ↦ slotRate_nonneg hσ (hq j))
      (Finset.mem_univ i)
    rw [avgRate_def] at hqr
    have hsum_q : ∑ j : Fin m, slotRate σSq (q j) = R * N := by
      calc ∑ j : Fin m, slotRate σSq (q j) = R * N / m * m := (div_eq_iff hm_real.ne').mp hqr
        _ = R * N := div_mul_cancel₀ _ hm_real.ne'
    linarith
  have hp_memC : pRestr ∈ C := ⟨hbound pRestr (fun i ↦ hfeas.2.1 _) havg_pRestr, havg_pRestr⟩
  have hK0_compact : IsCompact K0 := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have havg_cont : ContinuousOn (avgRate m σSq) K0 := by
    have hfn : avgRate m σSq =
        fun q : Fin m → ℝ ↦ (∑ i : Fin m, Real.log (1 + q i / σSq) / Real.log 2) / m := by
      ext q; simp [avgRate_def, slotRate_def, Real.logb]
    rw [hfn]
    refine (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_).div_const (m : ℝ)
    refine ContinuousOn.div_const (ContinuousOn.log ?_ fun q hq ↦ ?_) (Real.log 2)
    · exact (continuous_const.add
        ((continuous_apply i : Continuous fun q : Fin m → ℝ ↦ q i).div_const σSq)).continuousOn
    · exact ne_of_gt (by linarith [div_nonneg (hq i (Set.mem_univ i)).1 hσ.le])
  have hC_compact : IsCompact C := hK0_compact.of_isClosed_subset
    (havg_cont.preimage_isClosed_of_isClosed hK0_compact.isClosed isClosed_singleton)
    Set.inter_subset_left
  have hld_cont : ContinuousOn (loadDepPower m γ alpha) C := by
    rw [show loadDepPower m γ alpha = fun q : Fin m → ℝ ↦ (γ / m) * ∑ i : Fin m, (q i) ^ alpha
      from funext fun q ↦ loadDepPower_def m γ alpha q]
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).continuousOn.rpow_const fun _ _ ↦ Or.inr hα0.le)
  obtain ⟨qStar, hqStar_mem, hqStar_min⟩ :=
    hC_compact.exists_isMinOn ⟨pRestr, hp_memC⟩ hld_cont
  have hqStar_nn : ∀ i, 0 ≤ qStar i := fun i ↦ (hqStar_mem.1 i (Set.mem_univ i)).1
  have hqStar_rate : avgRate m σSq qStar = R * N / m := hqStar_mem.2
  have hqStar_unif : ∀ i j : Fin m, 0 < qStar i → 0 < qStar j → qStar i = qStar j :=
    (uniform_active_of_optimal hm_pos hσ hγ hα0 hα1 hqStar_nn hqStar_rate fun q hq hqr ↦
      hqStar_min ⟨hbound q hq hqr, hqr⟩).1
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < qStar i
  obtain ⟨i0, hi0⟩ : S.Nonempty := by
    by_contra hS_empty; rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hq_zero : ∀ i : Fin m, qStar i = 0 := fun i ↦ by
      by_contra hne
      have hmem : i ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, lt_of_le_of_ne (hqStar_nn i) (Ne.symm hne)⟩
      rw [hS_empty] at hmem; exact Finset.notMem_empty i hmem
    have hr0 : avgRate m σSq qStar = 0 := by simp [avgRate_def, hq_zero]
    have hrpos : 0 < R * N / m := by positivity
    linarith [hqStar_rate]
  let c : ℝ := qStar i0
  have hc_pos : 0 < c := (Finset.mem_filter.mp hi0).2
  have hqStar_eq_c : ∀ i ∈ S, qStar i = c := fun i hi ↦
    hqStar_unif i i0 (Finset.mem_filter.mp hi).2 hc_pos
  have hqStar_zero : ∀ i ∉ S, qStar i = 0 := fun i hi ↦ le_antisymm (by
    by_contra hgt; push Not at hgt
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)) (hqStar_nn i)
  let k : ℕ := S.card
  have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨i0, hi0⟩
  have hkm : k ≤ m := le_trans (Finset.card_le_univ S) (Finset.card_fin m).le
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hsum_S : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ i : Fin m, f (qStar i) = (k : ℝ) * f c := by
    intro f hf0
    have hsub : ∑ i : Fin m, f (qStar i) = ∑ i ∈ S, f (qStar i) := by
      symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
        rw [hqStar_zero i hi, hf0]
    rw [hsub]
    calc ∑ i ∈ S, f (qStar i) = ∑ _i ∈ S, f c :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hqStar_eq_c i hi]
      _ = (k : ℝ) * f c := by rw [Finset.sum_const, nsmul_eq_mul]
  have hc_val : c = (2 ^ (R * N / k) - 1) * σSq := by
    have havg := hqStar_rate
    rw [avgRate_def, hsum_S (slotRate σSq) (slotRate_zero σSq), div_eq_iff hm_real.ne'] at havg
    have h1 : (k : ℝ) * slotRate σSq c = R * N := by
      calc (k : ℝ) * slotRate σSq c = R * N / m * m := havg
        _ = R * N := div_mul_cancel₀ _ hm_real.ne'
    exact (slotRate_eq_iff hσ hc_pos.le).mp ((eq_div_iff hk_real.ne').mpr (by linarith))
  have hld_unif : loadDepPower N γ alpha (uniformActivePower N k σSq R) =
      (m : ℝ) / N * loadDepPower m γ alpha qStar := by
    have hkN : k ≤ N := le_trans hkm hmN
    have hsum_unif :
        ∑ n : Fin N, (uniformActivePower N k σSq R n) ^ alpha = (k : ℝ) * c ^ alpha := by
      rw [sum_rpow_eq_sum_lt (activeCount := k) hα0 fun n hn ↦ by simp [not_lt.mpr hn]]
      calc ∑ n : Fin N with n.1 < k, (uniformActivePower N k σSq R n) ^ alpha
          = ∑ _n : Fin N with _n.1 < k, c ^ alpha := Finset.sum_congr rfl fun n hn ↦ by
              rw [uniformActivePower_apply, ite_eq_left_iff.mpr fun h ↦
                False.elim (h (Finset.mem_filter.mp hn).2), hc_val]
        _ = (k : ℝ) * c ^ alpha := sum_fin_lt_const hkN _
    rw [loadDepPower_def, loadDepPower_def, hsum_unif,
      hsum_S (fun t : ℝ ↦ t ^ alpha) (Real.zero_rpow hα0.ne')]
    field_simp [hm_real.ne', hN_real.ne']
  have hld_p : (m : ℝ) / N * loadDepPower m γ alpha pRestr = loadDepPower N γ alpha p := by
    rw [loadDepPower_def, loadDepPower_def, hsum_rpow]; field_simp [hm_real.ne', hN_real.ne']
  refine ⟨k, hk1, hkm, ?_⟩
  rw [hld_unif, ← hld_p]; exact mul_le_mul_of_nonneg_left (hqStar_min hp_memC) (by positivity)

/-- **General `(As1)`–`(As2)` optimal allocation** (`lemma:no_max_problem`, Part A):
for any `R ≥ 0` and `(As2)` sleep power with `P_sleep(0) ≤ P_0`, `k* = unconstrainedOptSlots`
and `uniformActivePower N k* σSq R` are rate-feasible, minimize `unconstrainedSlotCost`, and
minimize `avgConsPower` over all rate-feasible allocations. -/
theorem lemma_no_max_problem_general {N : ℕ} (hN : 0 < N) {T p0 γ σSq alpha R : ℝ}
    (hT : 0 < T) (hσ : 0 < σSq) (hγ : 0 ≤ γ) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hR : 0 ≤ R)
    {pSleep : ℝ → ℝ} (hanti : AntitoneOn pSleep (Set.Ici 0)) (hp0 : pSleep 0 ≤ p0) :
    let kStar := unconstrainedOptSlots N T p0 γ σSq alpha R (sleepEnergy pSleep)
    IsRateFeasible N σSq R kStar (uniformActivePower N kStar σSq R) ∧
      (∀ k : ℕ, (0 < R → 1 ≤ k) → k ≤ N →
        unconstrainedSlotCost N T p0 γ σSq alpha R (sleepEnergy pSleep) kStar ≤
          unconstrainedSlotCost N T p0 γ σSq alpha R (sleepEnergy pSleep) k) ∧
      (∀ (activeCount : ℕ) (p : Fin N → ℝ), IsRateFeasible N σSq R activeCount p →
        avgConsPower N T p0 γ alpha (sleepEnergy pSleep) kStar
            (uniformActivePower N kStar σSq R) ≤
          avgConsPower N T p0 γ alpha (sleepEnergy pSleep) activeCount p) := by
  intro kStar
  refine ⟨isRateFeasible_unconstrainedOptSlots hN hσ hR (sleepEnergy pSleep), ?_, ?_⟩
  · intro k hk1 hkN
    rcases eq_or_lt_of_le hR with rfl | hRpos
    · dsimp only [kStar]
      rw [unconstrainedOptSlots_rate_zero, unconstrainedSlotCost_zero, unconstrainedSlotCost_def,
        zero_mul, zero_div, Real.rpow_zero, sub_self, Real.zero_rpow hα0.ne', mul_zero, add_zero]
      have hmono := sleepEnergy_mono_active_slot hN hT hanti hp0 (Nat.zero_le k) hkN
      simpa [Nat.cast_zero, zero_div, zero_mul, zero_add, Nat.sub_zero] using hmono
    · exact unconstrainedSlotCost_optSlots_le hN hRpos _ ⟨hk1 hRpos, hkN⟩
  · intro activeCount p hfeas
    rcases eq_or_lt_of_le hR with rfl | hRpos
    · dsimp only [kStar]
      rw [unconstrainedOptSlots_rate_zero,
        avgConsPower_uniformActivePower_eq (Nat.zero_le N) hσ.le hα0 le_rfl,
        unconstrainedSlotCost_zero, avgConsPower_def]
      have hld_zero : loadDepPower N γ alpha p = 0 := by
        rw [loadDepPower_def, Finset.sum_eq_zero fun n _ ↦ by
          rw [hfeas.eq_zero_of_rate_zero hσ n, Real.zero_rpow hα0.ne'], mul_zero]
      have hmono := sleepEnergy_mono_active_slot hN hT hanti hp0 (Nat.zero_le activeCount) hfeas.1
      simp only [Nat.cast_zero, zero_div, zero_mul, zero_add, Nat.sub_zero] at hmono
      linarith
    · obtain ⟨k, hk1, hkm, hld_le⟩ : ∃ k : ℕ, 1 ≤ k ∧ k ≤ activeCount ∧
          loadDepPower N γ alpha (uniformActivePower N k σSq R) ≤ loadDepPower N γ alpha p := by
        rcases eq_or_lt_of_le hγ with rfl | hγ_pos
        · exact ⟨1, le_rfl, hfeas.pos_activeCount hRpos, by simp [loadDepPower_def]⟩
        · exact exists_uniform_le_loadDepPower hN hσ hγ_pos hα0 hα1 hRpos hfeas
      have hkN : k ≤ N := le_trans hkm hfeas.1
      have hsleep_le := sleepEnergy_mono_active_slot hN hT hanti hp0 hkm hfeas.1
      have hk_cost_le :
          unconstrainedSlotCost N T p0 γ σSq alpha R (sleepEnergy pSleep) k ≤
            avgConsPower N T p0 γ alpha (sleepEnergy pSleep) activeCount p := by
        rw [← avgConsPower_uniformActivePower_eq hkN hσ.le hα0 hRpos.le, avgConsPower_def,
          avgConsPower_def]; linarith
      have hkStar_mem := unconstrainedOptSlots_mem_Icc (T := T) (p0 := p0) (γ := γ) (σSq := σSq)
        (alpha := alpha) hN hRpos (sleepEnergy pSleep)
      rw [avgConsPower_uniformActivePower_eq hkStar_mem.2 hσ.le hα0 hRpos.le]
      exact le_trans
        (unconstrainedSlotCost_optSlots_le hN hRpos (sleepEnergy pSleep) ⟨hk1, hkN⟩) hk_cost_le

/-! ### Constant Sleep Power Specialization (`(As3)`–`(As4)`, `lemma:no_max_problem`, Part B) -/

/-- Under constant sleep power `P_sleep`, `sleepEnergy (fun _ ↦ pSleep) t = pSleep * t`. -/
theorem sleepEnergy_const (pSleep t : ℝ) : sleepEnergy (fun _ ↦ pSleep) t = pSleep * t := by
  rw [sleepEnergy_def]; simp [smul_eq_mul, mul_comm]

/-- Relating `unconstrainedSlotCost` under constant sleep power to `rateCostFn` when
`1 ≤ k ≤ N`, `N > 0`, `T > 0`, and `R > 0`. -/
theorem unconstrainedSlotCost_constSleep_eq_rateCostFn {N k : ℕ} (hN : 0 < N) (hk1 : 1 ≤ k)
    (hkN : k ≤ N) {T p0 pSleep γ σSq alpha R : ℝ} (hT : 0 < T) (hR : 0 < R) :
    unconstrainedSlotCost N T p0 γ σSq alpha R (fun t ↦ pSleep * t) k =
      pSleep + R * rateCostFn p0 pSleep γ σSq alpha (R * N / k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [unconstrainedSlotCost_def, rateCostFn_def, Nat.cast_sub hkN]
  field_simp [hk_pos.ne', hN_pos.ne', hT.ne', hR.ne']; ring

/-- Constant sleep power `(As4)` at zero target rate `R = 0`: `N_a = 0` is optimal. -/
theorem lemma_no_max_problem_constSleep_rate_zero {N : ℕ} (hN : 0 < N)
    {p0 pSleep γ σSq alpha : ℝ} (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq)
    (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) :
    IsRateFeasible N σSq 0 0 (uniformActivePower N 0 σSq 0) ∧
      ∀ (activeCount : ℕ) (p : Fin N → ℝ), IsRateFeasible N σSq 0 activeCount p →
        avgConsPowerConstSleep N p0 pSleep γ alpha 0 (uniformActivePower N 0 σSq 0) ≤
          avgConsPowerConstSleep N p0 pSleep γ alpha activeCount p := by
  refine ⟨isRateFeasible_uniformActivePower_zero N σSq, fun activeCount p hfeas ↦ ?_⟩
  have hgen := (lemma_no_max_problem_general hN (T := 1) zero_lt_one hσ hγ hα0 hα1 le_rfl
    (antitoneOn_const (c := pSleep)) hpSleep).2.2 activeCount p hfeas
  have hfun : sleepEnergy (fun _ ↦ pSleep) = fun t ↦ pSleep * t :=
    funext (sleepEnergy_const pSleep)
  rwa [unconstrainedOptSlots_rate_zero, hfun, avgConsPower_constSleep_eq N zero_lt_one,
    avgConsPower_constSleep_eq N zero_lt_one] at hgen

/-- Constant sleep power `(As3)`–`(As4)` optimal allocation (`lemma:no_max_problem`, Part B)
when `R > 0`, `γ > 0`, `0 < α ≤ 1`, `P_sleep ≤ P₀`, and `α < 1 ∨ P_sleep < P₀`:
`N_a = ceilfloor ... 1 N (N * R / R_a)` minimizes `avgConsPowerConstSleep`. -/
theorem lemma_no_max_problem_constSleep {N : ℕ} (hN : 0 < N) {p0 pSleep γ σSq alpha R : ℝ}
    (hpSleep : pSleep ≤ p0) (hγ : 0 < γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hcase : alpha < 1 ∨ pSleep < p0) (hR : 0 < R) :
    let R_a := charRate p0 pSleep γ σSq alpha
    let costFn : ℕ → ℝ :=
      fun k ↦ avgConsPowerConstSleep N p0 pSleep γ alpha k (uniformActivePower N k σSq R)
    let kOpt := ceilfloor costFn 1 N (N * R / R_a)
    kOpt ∈ Set.Icc 1 N ∧
      IsRateFeasible N σSq R kOpt (uniformActivePower N kOpt σSq R) ∧
      (∀ (activeCount : ℕ) (p : Fin N → ℝ), IsRateFeasible N σSq R activeCount p →
        avgConsPowerConstSleep N p0 pSleep γ alpha kOpt (uniformActivePower N kOpt σSq R) ≤
          avgConsPowerConstSleep N p0 pSleep γ alpha activeCount p) := by
  intro R_a costFn kOpt
  have hRa_pos : 0 < R_a := charRate_pos hpSleep hγ hσ hα0 hα1 hcase
  have hkOpt_mem : kOpt ∈ Set.Icc 1 N := ceilfloor_mem_Icc costFn hN (N * R / R_a)
  have hcost_eq : ∀ k ∈ Set.Icc 1 N,
      costFn k = pSleep + R * rateCostFn p0 pSleep γ σSq alpha (R * N / k) := fun k hk ↦ by
    dsimp [costFn]
    rw [avgConsPowerConstSleep_uniformActivePower_eq hk.2 zero_lt_one hσ.le hα0 hR.le,
      unconstrainedSlotCost_constSleep_eq_rateCostFn hN hk.1 hk.2 zero_lt_one hR]
  have hLeft : ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ N → (k₂ : ℝ) ≤ N * R / R_a →
      costFn k₂ ≤ costFn k₁ := by
    intro k₁ k₂ hk₁ h₁₂ hk₂N hk₂_le
    rw [hcost_eq k₁ ⟨hk₁, le_trans h₁₂ hk₂N⟩, hcost_eq k₂ ⟨le_trans hk₁ h₁₂, hk₂N⟩]
    have hk₁_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁
    have hk₂_pos : (0 : ℝ) < k₂ := Nat.cast_pos.mpr (lt_of_lt_of_le hk₁ h₁₂)
    have hr₂_ge : R_a ≤ R * N / k₂ := (le_div_iff₀ hk₂_pos).mpr
      (by linarith [(le_div_iff₀ hRa_pos).mp hk₂_le])
    have hr₂_le_r₁ : R * N / k₂ ≤ R * N / k₁ :=
      div_le_div_of_nonneg_left (by positivity) hk₁_pos (Nat.cast_le.mpr h₁₂)
    have hmono := (rateCostFn_strictMonoOn_Ici_charRate hpSleep hγ hσ hα0 hα1 hcase).monotoneOn
      hr₂_ge (le_trans hr₂_ge hr₂_le_r₁) hr₂_le_r₁
    linarith [mul_le_mul_of_nonneg_left hmono hR.le]
  have hRight : ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → N * R / R_a ≤ (k₁ : ℝ) → k₁ ≤ k₂ → k₂ ≤ N →
      costFn k₁ ≤ costFn k₂ := by
    intro k₁ k₂ hk₁ hk₁_ge h₁₂ hk₂N
    rw [hcost_eq k₁ ⟨hk₁, le_trans h₁₂ hk₂N⟩, hcost_eq k₂ ⟨le_trans hk₁ h₁₂, hk₂N⟩]
    have hk₁_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁
    have hk₂_pos : (0 : ℝ) < k₂ := Nat.cast_pos.mpr (lt_of_lt_of_le hk₁ h₁₂)
    have hr₁_le : R * N / k₁ ≤ R_a := (div_le_iff₀ hk₁_pos).mpr
      (by linarith [(div_le_iff₀ hRa_pos).mp hk₁_ge])
    have hr₂_pos : 0 < R * N / k₂ := by positivity
    have hr₂_le_r₁ : R * N / k₂ ≤ R * N / k₁ :=
      div_le_div_of_nonneg_left (by positivity) hk₁_pos (Nat.cast_le.mpr h₁₂)
    have hanti := (rateCostFn_strictAntiOn_Ioc_charRate hpSleep hγ hσ hα0 hα1).antitoneOn
      ⟨hr₂_pos, le_trans hr₂_le_r₁ hr₁_le⟩ ⟨lt_of_lt_of_le hr₂_pos hr₂_le_r₁, hr₁_le⟩ hr₂_le_r₁
    linarith [mul_le_mul_of_nonneg_left hanti hR.le]
  refine ⟨hkOpt_mem, isRateFeasible_uniformActivePower hkOpt_mem.1 hkOpt_mem.2 hσ hR.le, ?_⟩
  intro activeCount p hfeas
  have hgen := (lemma_no_max_problem_general hN (T := 1) zero_lt_one hσ hγ.le hα0 hα1 hR.le
    (antitoneOn_const (c := pSleep)) hpSleep).2.2 activeCount p hfeas
  have hfun : sleepEnergy (fun _ ↦ pSleep) = fun t ↦ pSleep * t :=
    funext (sleepEnergy_const pSleep)
  rw [hfun, avgConsPower_constSleep_eq N zero_lt_one, avgConsPower_constSleep_eq N zero_lt_one]
    at hgen
  have hkStar_mem := unconstrainedOptSlots_mem_Icc (T := 1) (p0 := p0) (γ := γ) (σSq := σSq)
    (alpha := alpha) hN hR (sleepEnergy (fun _ ↦ pSleep))
  rw [hfun] at hkStar_mem
  exact le_trans (ceilfloor_isMin_of_unimodal hN (by positivity) hLeft hRight hkStar_mem) hgen

/-- Equivalence of `ceilfloor` on `unconstrainedSlotCost ... (fun t ↦ pSleep * t)` with the
minimum over `1 ≤ k ≤ N` (`unconstrainedOptSlots`) under `(As3)`–`(As4)`. -/
theorem lemma_no_max_problem_constSleep_slotCost {N : ℕ} (hN : 0 < N)
    {T p0 pSleep γ σSq alpha R : ℝ} (hT : 0 < T) (hpSleep : pSleep ≤ p0) (hγ : 0 < γ)
    (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hcase : alpha < 1 ∨ pSleep < p0)
    (hR : 0 < R) :
    let R_a := charRate p0 pSleep γ σSq alpha
    let slotCost : ℕ → ℝ := unconstrainedSlotCost N T p0 γ σSq alpha R (fun t ↦ pSleep * t)
    let kOpt := ceilfloor slotCost 1 N (N * R / R_a)
    kOpt ∈ Set.Icc 1 N ∧
      (∀ k ∈ Set.Icc 1 N, slotCost kOpt ≤ slotCost k) ∧
      slotCost kOpt =
        slotCost (unconstrainedOptSlots N T p0 γ σSq alpha R (fun t ↦ pSleep * t)) := by
  intro R_a slotCost kOpt
  let costFn : ℕ → ℝ :=
    fun k ↦ avgConsPowerConstSleep N p0 pSleep γ alpha k (uniformActivePower N k σSq R)
  have hcongr : ∀ k ∈ Set.Icc 1 N, slotCost k = costFn k := fun k hk ↦
    (avgConsPowerConstSleep_uniformActivePower_eq hk.2 hT hσ.le hα0 hR.le).symm
  have hkOpt_eq : kOpt = ceilfloor costFn 1 N (N * R / R_a) :=
    ceilfloor_congr hN hcongr (N * R / R_a)
  have hpart := lemma_no_max_problem_constSleep hN hpSleep hγ hσ hα0 hα1 hcase hR
  have hkOpt_mem : kOpt ∈ Set.Icc 1 N := ceilfloor_mem_Icc slotCost hN (N * R / R_a)
  refine ⟨hkOpt_mem, fun k hk ↦ ?_, ?_⟩
  · rw [hcongr kOpt hkOpt_mem, hcongr k hk, hkOpt_eq]
    exact hpart.2.2 k _ (isRateFeasible_uniformActivePower hk.1 hk.2 hσ hR.le)
  · have hopt_mem := unconstrainedOptSlots_mem_Icc (T := T) (p0 := p0) (γ := γ) (σSq := σSq)
      (alpha := alpha) hN hR (fun t ↦ pSleep * t)
    refine le_antisymm ?_ (unconstrainedSlotCost_optSlots_le hN hR _ hkOpt_mem)
    rw [hcongr kOpt hkOpt_mem, hcongr _ hopt_mem, hkOpt_eq]
    exact hpart.2.2 _ _ (isRateFeasible_uniformActivePower hopt_mem.1 hopt_mem.2 hσ hR.le)

/-- Constant sleep power `(As3)`–`(As4)` boundary case `α = 1`, `P_sleep = P₀`:
all `N` slots are active (`N_a = N`) and `unconstrainedOptSlots` equals `N`. -/
theorem lemma_no_max_problem_constSleep_eq_one {N : ℕ} (hN : 0 < N) {T p0 γ σSq R : ℝ}
    (hT : 0 < T) (hγ : 0 < γ) (hσ : 0 < σSq) (hR : 0 < R) :
    IsRateFeasible N σSq R N (uniformActivePower N N σSq R) ∧
      unconstrainedOptSlots N T p0 γ σSq 1 R (fun t ↦ p0 * t) = N ∧
      (∀ (activeCount : ℕ) (p : Fin N → ℝ), IsRateFeasible N σSq R activeCount p →
        avgConsPowerConstSleep N p0 p0 γ 1 N (uniformActivePower N N σSq R) ≤
          avgConsPowerConstSleep N p0 p0 γ 1 activeCount p) := by
  have hslot_strict : ∀ k ∈ Set.Icc 1 N, k ≠ N →
      unconstrainedSlotCost N T p0 γ σSq 1 R (fun t ↦ p0 * t) N <
        unconstrainedSlotCost N T p0 γ σSq 1 R (fun t ↦ p0 * t) k := by
    intro k hk hkN
    rw [unconstrainedSlotCost_constSleep_eq_rateCostFn hN hk.1 hk.2 hT hR,
      unconstrainedSlotCost_constSleep_eq_rateCostFn hN hN le_rfl hT hR]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlt_r : R * N / N < R * N / k := div_lt_div_of_pos_left (by positivity)
      hk_pos (by exact_mod_cast lt_of_le_of_ne hk.2 hkN)
    have hmono := rateCostFn_strictMonoOn_of_eq_one p0 hγ hσ
      (by positivity : 0 < R * N / N) (by positivity : 0 < R * N / k) hlt_r
    linarith [mul_lt_mul_of_pos_left hmono hR]
  have hopt_eq : unconstrainedOptSlots N T p0 γ σSq 1 R (fun t ↦ p0 * t) = N :=
    eq_unconstrainedOptSlots_of_unique_min hN hR (fun t ↦ p0 * t) ⟨hN, le_rfl⟩ hslot_strict
  refine ⟨isRateFeasible_uniformActivePower hN le_rfl hσ hR.le, hopt_eq, ?_⟩
  intro activeCount p hfeas
  have hgen := (lemma_no_max_problem_general hN hT hσ hγ.le zero_lt_one le_rfl hR.le
    (antitoneOn_const (c := p0)) le_rfl).2.2 activeCount p hfeas
  have hfun : sleepEnergy (fun _ ↦ p0) = fun t ↦ p0 * t := funext (sleepEnergy_const p0)
  rwa [hfun, hopt_eq, avgConsPower_constSleep_eq N hT, avgConsPower_constSleep_eq N hT] at hgen

/-- Constant sleep power `(As3)`–`(As4)` load-independent case `γ = 0`:
activating a single slot (`N_a = 1`) is optimal whenever `P_sleep ≤ P₀`, and is uniquely optimal
(`unconstrainedOptSlots = 1`) when `P_sleep < P₀`. -/
theorem lemma_no_max_problem_constSleep_gamma_zero {N : ℕ} (hN : 0 < N)
    {T p0 pSleep σSq alpha R : ℝ} (hT : 0 < T) (hpSleep : pSleep ≤ p0) (hσ : 0 < σSq)
    (hR : 0 < R) :
    IsRateFeasible N σSq R 1 (uniformActivePower N 1 σSq R) ∧
      (pSleep < p0 → unconstrainedOptSlots N T p0 0 σSq alpha R (fun t ↦ pSleep * t) = 1) ∧
      (∀ (activeCount : ℕ) (p : Fin N → ℝ), IsRateFeasible N σSq R activeCount p →
        avgConsPowerConstSleep N p0 pSleep 0 alpha 1 (uniformActivePower N 1 σSq R) ≤
          avgConsPowerConstSleep N p0 pSleep 0 alpha activeCount p) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hconst_formula : ∀ m ≤ N, ∀ q : Fin N → ℝ,
      avgConsPowerConstSleep N p0 pSleep 0 alpha m q = pSleep + (m : ℝ) / N * (p0 - pSleep) := by
    intro m hm q
    rw [avgConsPowerConstSleep_def, loadDepPower_def, zero_div, zero_mul, add_zero,
      Nat.cast_sub hm]
    field_simp [hN_pos.ne']; ring
  have hslot_formula : ∀ m ≤ N,
      unconstrainedSlotCost N T p0 0 σSq alpha R (fun t ↦ pSleep * t) m =
        pSleep + (m : ℝ) / N * (p0 - pSleep) := fun m hm ↦ by
    rw [unconstrainedSlotCost_def, zero_mul, zero_mul, add_zero, Nat.cast_sub hm]
    field_simp [hN_pos.ne', hT.ne']; ring
  refine ⟨isRateFeasible_uniformActivePower le_rfl hN hσ hR.le, ?_, ?_⟩
  · intro hp_lt
    refine eq_unconstrainedOptSlots_of_unique_min hN hR _ ⟨le_rfl, hN⟩ fun k hk hk1 ↦ ?_
    rw [hslot_formula 1 hN, hslot_formula k hk.2]
    have hquot : (1 : ℝ) / N < (k : ℝ) / N :=
      div_lt_div_of_pos_right (by exact_mod_cast lt_of_le_of_ne hk.1 hk1.symm) hN_pos
    nlinarith [sub_pos.mpr hp_lt]
  · intro activeCount p hfeas
    rw [hconst_formula 1 hN _, hconst_formula activeCount hfeas.1 _]
    have h1_le : (1 : ℝ) ≤ activeCount := by exact_mod_cast hfeas.pos_activeCount hR
    have hdiv : (1 : ℝ) / N ≤ (activeCount : ℝ) / N := div_le_div_of_nonneg_right h1_le hN_pos.le
    nlinarith [sub_nonneg.mpr hpSleep]

/-! ### Load-Dependent Power Specialization (`lemma:PA_var_problem`) -/

/-- When `P_0 = 0` and `E_sleep = 0`, `avgConsPower` equals `loadDepPower`. -/
theorem avgConsPower_zero_eq_loadDepPower (N : ℕ) (T γ α : ℝ) (activeCount : ℕ)
    (p : Fin N → ℝ) :
    avgConsPower N T 0 γ α (fun _ ↦ 0) activeCount p = loadDepPower N γ α p := by
  simp [avgConsPower_def]

/-- When `P_0 = 0` and `P_sleep = 0`, `avgConsPowerConstSleep` equals `loadDepPower`. -/
theorem avgConsPowerConstSleep_zero_eq_loadDepPower (N : ℕ) (γ α : ℝ) (activeCount : ℕ)
    (p : Fin N → ℝ) :
    avgConsPowerConstSleep N 0 0 γ α activeCount p = loadDepPower N γ α p := by
  simp [avgConsPowerConstSleep_def]

/-- Load-dependent optimal allocation (`lemma:PA_var_problem`) at zero target rate `R = 0`:
`N_a = 0` and `p = 0` achieve zero consumed power. -/
theorem lemma_PA_var_problem_rate_zero {N : ℕ} (hN : 0 < N) {γ σSq alpha : ℝ} (hγ : 0 ≤ γ)
    (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) :
    IsRateFeasible N σSq 0 0 (uniformActivePower N 0 σSq 0) ∧
      ∀ (activeCount : ℕ) (p : Fin N → ℝ), IsRateFeasible N σSq 0 activeCount p →
        loadDepPower N γ alpha (uniformActivePower N 0 σSq 0) ≤ loadDepPower N γ alpha p := by
  have h := lemma_no_max_problem_constSleep_rate_zero hN (p0 := 0) (pSleep := 0) le_rfl hγ hσ
    hα0 hα1
  refine ⟨h.1, fun activeCount p hfeas ↦ ?_⟩
  have h2 := h.2 activeCount p hfeas
  rwa [avgConsPowerConstSleep_zero_eq_loadDepPower, avgConsPowerConstSleep_zero_eq_loadDepPower]
    at h2

/-- Load-dependent optimal allocation (`lemma:PA_var_problem`) for `R > 0`, `γ > 0`, `σ² > 0`,
and `0 < α < 1`: with `R_a = charRate 0 0 γ σSq alpha = (W(-α⁻¹ e^{-α⁻¹}) + α⁻¹) / log 2`,
`N_a = ceilfloor ... 1 N (N * R / R_a)` and `uniformActivePower N N_a σSq R` minimize
`loadDepPower` over all rate-feasible allocations. -/
theorem lemma_PA_var_problem {N : ℕ} (hN : 0 < N) {γ σSq alpha R : ℝ} (hγ : 0 < γ)
    (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha < 1) (hR : 0 < R) :
    let R_a := charRate 0 0 γ σSq alpha
    let costFn : ℕ → ℝ := fun k ↦ loadDepPower N γ alpha (uniformActivePower N k σSq R)
    let kOpt := ceilfloor costFn 1 N (N * R / R_a)
    R_a = (Real.lambertW (-alpha⁻¹ * Real.exp (-alpha⁻¹)) + alpha⁻¹) / Real.log 2 ∧
      kOpt ∈ Set.Icc 1 N ∧
      IsRateFeasible N σSq R kOpt (uniformActivePower N kOpt σSq R) ∧
      (∀ (activeCount : ℕ) (p : Fin N → ℝ), IsRateFeasible N σSq R activeCount p →
        loadDepPower N γ alpha (uniformActivePower N kOpt σSq R) ≤ loadDepPower N γ alpha p) := by
  intro R_a costFn kOpt
  have h := lemma_no_max_problem_constSleep hN (p0 := 0) (pSleep := 0) le_rfl hγ hσ hα0 hα1.le
    (Or.inl hα1) hR
  have hcongr :
      (fun k ↦ avgConsPowerConstSleep N 0 0 γ alpha k (uniformActivePower N k σSq R)) =
        costFn := funext fun k ↦ avgConsPowerConstSleep_zero_eq_loadDepPower N γ alpha k _
  have hlam : R_a = (Real.lambertW (-alpha⁻¹ * Real.exp (-alpha⁻¹)) + alpha⁻¹) / Real.log 2 :=
    charRate_eq_lambertW 0 hγ hσ hα0 hα1
  rw [hcongr] at h
  refine ⟨hlam, h.1, h.2.1, fun activeCount p hfeas ↦ ?_⟩
  have h2 := h.2.2 activeCount p hfeas
  rwa [avgConsPowerConstSleep_zero_eq_loadDepPower, avgConsPowerConstSleep_zero_eq_loadDepPower]
    at h2

/-- Load-dependent optimal allocation (`lemma:PA_var_problem`) in the linear case `α = 1`:
all `N` slots are active (`N_a = N`) with uniform power `(2^R - 1) σ²`. -/
theorem lemma_PA_var_problem_alpha_one {N : ℕ} (hN : 0 < N) {γ σSq R : ℝ} (hγ : 0 < γ)
    (hσ : 0 < σSq) (hR : 0 < R) :
    IsRateFeasible N σSq R N (uniformActivePower N N σSq R) ∧
      (∀ (activeCount : ℕ) (p : Fin N → ℝ), IsRateFeasible N σSq R activeCount p →
        loadDepPower N γ 1 (uniformActivePower N N σSq R) ≤ loadDepPower N γ 1 p) := by
  have h := lemma_no_max_problem_constSleep_eq_one hN (T := 1) (p0 := 0) zero_lt_one hγ hσ hR
  refine ⟨h.1, fun activeCount p hfeas ↦ ?_⟩
  have h2 := h.2.2 activeCount p hfeas
  rwa [avgConsPowerConstSleep_zero_eq_loadDepPower, avgConsPowerConstSleep_zero_eq_loadDepPower]
    at h2

end Papers.arxiv_2303_17898

end
