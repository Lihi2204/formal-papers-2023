module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Rottenberg, "Information-Theoretic Study of Time-Domain Energy-Saving Techniques in
Radio Access", arXiv:2303.17898 (v2), https://arxiv.org/abs/2303.17898v2. Original paper
copyright (c) 2023 François Rottenberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2303_17898.SingleUserAsymptotics

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Multi-User TDMA Optimal Allocation and Linear-Regime Asymptotics

Formalization of `Section/TDMA.tex` and the TDMA proof in `Section/Appendix.tex` of François
Rottenberg, *Information-Theoretic Study of Time-Domain Energy-Saving Techniques in Radio Access*
(`arXiv:2303.17898v2`), under standard Lean axioms. Main declarations cover the multi-user TDMA
model (`eq:tdma_problem`, `(As6)`), universal linear lower bound, rounded allocation asymptotics,
and exact-feasible asymptotic optimality (`theor:TDMA_not_binding`).
-/

public section

noncomputable section

open Asymptotics Filter Finset

namespace Papers.arxiv_2303_17898

private lemma card_filter_lt {N m : ℕ} (hmN : m ≤ N) :
    (univ.filter fun n : Fin N ↦ n.1 < m).card = m := by
  rw [← Fintype.card_coe]; simpa using Fintype.card_congr (⟨fun n ↦ ⟨n.1.1, n.2⟩,
    fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hmN⟩, i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ : _ ≃ Fin m)

private lemma sum_rpow_uniform_lt {N m : ℕ} (hmN : m ≤ N) {alpha q : ℝ} (hα0 : 0 < alpha) :
    ∑ n : Fin N, (if n.1 < m then q else 0) ^ alpha = (m : ℝ) * q ^ alpha := by
  rw [sum_rpow_eq_sum_lt (activeCount := m) hα0 (fun _ hn ↦ ite_eq_right_iff.mpr fun h ↦
    absurd h (Nat.not_lt.mpr hn)), sum_congr (s₁ := univ.filter fun n : Fin N ↦ n.1 < m) rfl
    fun (n : Fin N) hn ↦ show (if n.1 < m then q else 0) ^ alpha = q ^ alpha by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_filter.mp hn).2 h],
    sum_const, card_filter_lt hmN, nsmul_eq_mul]

/-! ### Multi-User TDMA System Model (`Section/TDMA.tex`) -/

/-- Total active slots `N_a = ∑ k, N_k` across `K` TDMA users. -/
@[nolint defsWithUnderscore]
def tdmaActiveSlots (K : ℕ) (slotCount : Fin K → ℕ) : ℕ := ∑ k : Fin K, slotCount k
/-- Definitional unfolding of `tdmaActiveSlots`. -/
theorem tdmaActiveSlots_def (K : ℕ) (slotCount : Fin K → ℕ) :
    tdmaActiveSlots K slotCount = ∑ k : Fin K, slotCount k := by rfl
/-- Each user's slot count is bounded by `tdmaActiveSlots`. -/
theorem slotCount_le_tdmaActiveSlots {K : ℕ} (slotCount : Fin K → ℕ) (k : Fin K) :
    slotCount k ≤ tdmaActiveSlots K slotCount :=
  single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ k)

/-- Multi-user TDMA frame-averaged consumed power under constant sleep power `(As4)`. -/
@[nolint defsWithUnderscore]
def tdmaConsPower (N K : ℕ) (p0 pSleep γ alpha : ℝ) (slotCount : Fin K → ℕ)
    (p : Fin K → Fin N → ℝ) : ℝ :=
  (tdmaActiveSlots K slotCount : ℝ) / N * p0 + (γ / N) * ∑ k : Fin K, ∑ n : Fin N,
    (p k n) ^ alpha + ((N - tdmaActiveSlots K slotCount : ℕ) : ℝ) / N * pSleep
/-- Definitional unfolding of `tdmaConsPower`. -/
theorem tdmaConsPower_def (N K : ℕ) (p0 pSleep γ alpha : ℝ) (slotCount : Fin K → ℕ)
    (p : Fin K → Fin N → ℝ) : tdmaConsPower N K p0 pSleep γ alpha slotCount p =
      (tdmaActiveSlots K slotCount : ℝ) / N * p0 + (γ / N) * ∑ k : Fin K, ∑ n : Fin N,
        (p k n) ^ alpha + ((N - tdmaActiveSlots K slotCount : ℕ) : ℝ) / N * pSleep := by rfl
/-- Per-user decomposition of `tdmaConsPower` around `P_sleep` (`N ≥ 1`, `N_a ≤ N`). -/
theorem tdmaConsPower_eq_pSleep_add {N K : ℕ} (hN : 0 < N) (p0 pSleep γ alpha : ℝ)
    {slotCount : Fin K → ℕ} (hslots : tdmaActiveSlots K slotCount ≤ N) (p : Fin K → Fin N → ℝ) :
    tdmaConsPower N K p0 pSleep γ alpha slotCount p = pSleep + ∑ k : Fin K,
      ((slotCount k : ℝ) / N * (p0 - pSleep) + (γ / N) * ∑ n : Fin N, (p k n) ^ alpha) := by
  rw [tdmaConsPower_def, Nat.cast_sub hslots, tdmaActiveSlots_def, Nat.cast_sum, sum_add_distrib,
    ← mul_sum, ← sum_mul, ← sum_div]; field_simp [(Nat.cast_pos.mpr hN).ne']; ring
/-- Universal sleep-power floor `P_sleep ≤ P_cons^TDMA` under `(As1)`–`(As4)` (`N ≥ 1`). -/
theorem pSleep_le_tdmaConsPower {N K : ℕ} (hN : 0 < N) {p0 pSleep γ : ℝ} (hpSleep : pSleep ≤ p0)
    (hγ : 0 ≤ γ) (alpha : ℝ) {slotCount : Fin K → ℕ} (hslots : tdmaActiveSlots K slotCount ≤ N)
    {p : Fin K → Fin N → ℝ} (hp : ∀ k n, 0 ≤ p k n) :
    pSleep ≤ tdmaConsPower N K p0 pSleep γ alpha slotCount p := by
  rw [tdmaConsPower_eq_pSleep_add hN p0 pSleep γ alpha hslots p]
  exact le_add_of_nonneg_right (sum_nonneg fun k _ ↦ add_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr hpSleep))
    (mul_nonneg (by positivity) (sum_nonneg fun n _ ↦ Real.rpow_nonneg (hp k n) alpha)))

private lemma tdmaConsPower_uniform_sub_eq {N K : ℕ} (hN : 0 < N) (p0 pSleep γ alpha : ℝ)
    (hα0 : 0 < alpha) {sc : Fin K → ℕ} (h_le : ∀ k, sc k ≤ N) (q : Fin K → ℝ) (L : ℝ) :
    tdmaConsPower N K p0 pSleep γ alpha sc (fun k n ↦ if n.1 < sc k then q k else 0) - L =
      (∑ k : Fin K, (sc k : ℝ) / N * (p0 - pSleep + γ * (q k) ^ alpha) + pSleep - L) +
        (((N - tdmaActiveSlots K sc : ℕ) : ℝ) - ((N : ℝ) - tdmaActiveSlots K sc)) / N *
          pSleep := by
  rw [tdmaConsPower_def, show ∑ k : Fin K, (sc k : ℝ) / N * (p0 - pSleep + γ * (q k) ^ alpha) =
      (tdmaActiveSlots K sc : ℝ) / N * (p0 - pSleep) + (γ / N) * ∑ k : Fin K, (sc k : ℝ) *
        (q k) ^ alpha by simp_rw [show ∀ k : Fin K, (sc k : ℝ) / N * (p0 - pSleep + γ *
          (q k) ^ alpha) = (sc k : ℝ) / N * (p0 - pSleep) + (γ / N) * ((sc k : ℝ) * (q k) ^ alpha)
          from fun _ ↦ by ring, sum_add_distrib, ← sum_mul, ← sum_div, ← mul_sum, ← Nat.cast_sum,
          ← tdmaActiveSlots_def]]
  simp_rw [fun k ↦ sum_rpow_uniform_lt (h_le k) hα0]; field_simp [(Nat.cast_pos.mpr hN).ne']; ring

/-- Feasibility predicate for the multi-user TDMA problem (`eq:tdma_problem`). -/
@[nolint defsWithUnderscore]
def IsTdmaFeasible (N K : ℕ) (σSq R : Fin K → ℝ) (pMax : ℝ) (slotCount : Fin K → ℕ)
    (p : Fin K → Fin N → ℝ) : Prop :=
  tdmaActiveSlots K slotCount ≤ N ∧ ∀ k : Fin K, (∀ n, 0 ≤ p k n) ∧ (∀ n, p k n ≤ pMax) ∧
    (∀ n : Fin N, slotCount k ≤ n.1 → p k n = 0) ∧ avgRate N (σSq k) (p k) = R k
/-- Unfolding equivalence for `IsTdmaFeasible`. -/
theorem isTdmaFeasible_iff (N K : ℕ) (σSq R : Fin K → ℝ) (pMax : ℝ) (slotCount : Fin K → ℕ)
    (p : Fin K → Fin N → ℝ) : IsTdmaFeasible N K σSq R pMax slotCount p ↔
      tdmaActiveSlots K slotCount ≤ N ∧ ∀ k : Fin K, (∀ n, 0 ≤ p k n) ∧ (∀ n, p k n ≤ pMax) ∧
        (∀ n : Fin N, slotCount k ≤ n.1 → p k n = 0) ∧ avgRate N (σSq k) (p k) = R k := by rfl
/-- Any feasible TDMA allocation has non-negative target rates `0 ≤ R k` when `0 < σSq k`. -/
theorem isTdmaFeasible_rate_nonneg {N K : ℕ} {σSq R : Fin K → ℝ} {pMax : ℝ}
    (hσ : ∀ k, 0 < σSq k) {slotCount : Fin K → ℕ} {p : Fin K → Fin N → ℝ}
    (hfeas : IsTdmaFeasible N K σSq R pMax slotCount p) (k : Fin K) : 0 ≤ R k :=
  (hfeas.2 k).2.2.2 ▸ avgRate_nonneg (hσ k) (hfeas.2 k).1

/-- TDMA feasibility assumption `(As6)` (`Section/TDMA.tex`): `∑ k, ⌈N R_k / R_{k,max}⌉ ≤ N`. -/
@[nolint defsWithUnderscore]
def IsTdmaFeasibleAssump (N K : ℕ) (σSq R : Fin K → ℝ) (pMax : ℝ) : Prop :=
  ∑ k : Fin K, Nat.ceil ((N : ℝ) * R k / maxSlotRate (σSq k) pMax) ≤ N
/-- Definitional unfolding of `IsTdmaFeasibleAssump`. -/
theorem isTdmaFeasibleAssump_def (N K : ℕ) (σSq R : Fin K → ℝ) (pMax : ℝ) :
    IsTdmaFeasibleAssump N K σSq R pMax =
      (∑ k : Fin K, Nat.ceil ((N : ℝ) * R k / maxSlotRate (σSq k) pMax) ≤ N) := by rfl
/-- Necessity of `(As6)`: feasible TDMA allocations imply `IsTdmaFeasibleAssump`. -/
theorem isTdmaFeasibleAssump_of_isTdmaFeasible {N K : ℕ} (hN : 0 < N) {σSq R : Fin K → ℝ}
    (hσ : ∀ k, 0 < σSq k) {pMax : ℝ} (hpMax : 0 < pMax) {slotCount : Fin K → ℕ}
    {p : Fin K → Fin N → ℝ} (hfeas : IsTdmaFeasible N K σSq R pMax slotCount p) :
    IsTdmaFeasibleAssump N K σSq R pMax := by
  refine le_trans (sum_le_sum fun k _ ↦ Nat.ceil_le.mpr
    ((div_le_iff₀ (maxSlotRate_pos (hσ k) hpMax)).mpr ?_)) hfeas.1
  have hk := hfeas.2 k; have hk_le := le_trans (slotCount_le_tdmaActiveSlots slotCount k) hfeas.1
  have h1 := sum_le_sum (s := univ.filter fun n : Fin N ↦ n.1 < slotCount k) fun n _ ↦
    show slotRate (σSq k) (p k n) ≤ maxSlotRate (σSq k) pMax from by
      rw [maxSlotRate_def]; exact (slotRate_strictMonoOn (hσ k)).monotoneOn (hk.1 n) hpMax.le
        (hk.2.1 n)
  rw [sum_const, card_filter_lt hk_le, nsmul_eq_mul] at h1
  rwa [← hk.2.2.2, avgRate_eq_sum_lt hk.2.2.1, mul_div_cancel₀ _ (Nat.cast_pos.mpr hN).ne']

private lemma uniform_slot_feasible_of_ceil_le {N : ℕ} (hN : 0 < N) {σSq R pMax : ℝ}
    (hσ : 0 < σSq) (hR : 0 ≤ R) (hpMax : 0 < pMax) {m : ℕ} (hmN : m ≤ N)
    (hm_ceil : Nat.ceil ((N : ℝ) * R / maxSlotRate σSq pMax) ≤ m) :
    let q : ℝ := if m = 0 then 0 else (2 ^ (R * N / m) - 1) * σSq
    let p : Fin N → ℝ := fun n ↦ if n.1 < m then q else 0
    (∀ n, 0 ≤ p n) ∧ (∀ n, p n ≤ pMax) ∧ (∀ n : Fin N, m ≤ n.1 → p n = 0) ∧
      avgRate N σSq p = R := by
  intro q p; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hRmax := maxSlotRate_pos hσ hpMax; have hle_rate := Nat.ceil_le.mp hm_ceil
  have hq_nn : 0 ≤ q := by
    dsimp [q]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow one_le_two (by positivity))) hσ.le
  have hq_le : q ≤ pMax := by
    dsimp [q]; split_ifs with hm0
    · exact hpMax.le
    exact (le_maxSlotRate_iff hσ hpMax.le).mp ((div_le_iff₀ (Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero hm0))).mpr (by linarith [(div_le_iff₀ hRmax).mp hle_rate]))
  refine ⟨fun n ↦ by dsimp [p]; split_ifs <;> [exact hq_nn; exact le_rfl],
    fun n ↦ by dsimp [p]; split_ifs <;> [exact hq_le; exact hpMax.le],
    fun n hn ↦ by dsimp [p]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), ?_⟩
  dsimp [p]; rw [avgRate_uniform hmN]; by_cases hm0 : m = 0
  · subst hm0; have h2 : (N : ℝ) * R ≤ 0 := (div_nonpos_iff.mp (by simpa using hle_rate)).elim
      (fun h ↦ absurd h.2 (not_le.mpr hRmax)) (fun h ↦ h.1)
    simp [le_antisymm (nonpos_of_mul_nonpos_right h2 hNpos) hR]
  · rw [(slotRate_eq_iff hσ hq_nn).mpr (ite_eq_right_iff.mpr fun h ↦ absurd h hm0)]
    field_simp [hNpos.ne', (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)).ne']

/-- Sufficiency of `(As6)`: `IsTdmaFeasibleAssump` yields an explicit feasible TDMA allocation. -/
theorem exists_tdmaFeasible_of_as6 {N K : ℕ} (hN : 0 < N) {σSq R : Fin K → ℝ}
    (hσ : ∀ k, 0 < σSq k) (hR : ∀ k, 0 ≤ R k) {pMax : ℝ} (hpMax : 0 < pMax)
    (has6 : IsTdmaFeasibleAssump N K σSq R pMax) :
    ∃ slotCount p, IsTdmaFeasible N K σSq R pMax slotCount p :=
  let sc : Fin K → ℕ := fun k ↦ Nat.ceil ((N : ℝ) * R k / maxSlotRate (σSq k) pMax)
  ⟨sc, fun k n ↦ if n.1 < sc k then
    if sc k = 0 then 0 else (2 ^ (R k * N / sc k) - 1) * σSq k else 0, has6,
    fun k ↦ uniform_slot_feasible_of_ceil_le hN (hσ k) (hR k) hpMax
      (le_trans (slotCount_le_tdmaActiveSlots sc k) has6) le_rfl⟩
/-- Exact equivalence between TDMA feasibility and `(As6)` (`IsTdmaFeasibleAssump`). -/
theorem exists_isTdmaFeasible_iff_as6 {N K : ℕ} (hN : 0 < N) {σSq R : Fin K → ℝ}
    (hσ : ∀ k, 0 < σSq k) (hR : ∀ k, 0 ≤ R k) {pMax : ℝ} (hpMax : 0 < pMax) :
    (∃ slotCount p, IsTdmaFeasible N K σSq R pMax slotCount p) ↔
      IsTdmaFeasibleAssump N K σSq R pMax :=
  ⟨fun ⟨_, _, h⟩ ↦ isTdmaFeasibleAssump_of_isTdmaFeasible hN hσ hpMax h,
   exists_tdmaFeasible_of_as6 hN hσ hR hpMax⟩

/-- Optimal TDMA consumed power `inf tdmaConsPower` over `IsTdmaFeasible` (`eq:tdma_problem`). -/
@[nolint defsWithUnderscore]
def optTdmaConsPower (N K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (σSq R : Fin K → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ slotCount p, IsTdmaFeasible N K σSq R pMax slotCount p ∧
    v = tdmaConsPower N K p0 pSleep γ alpha slotCount p}
/-- Definitional unfolding of `optTdmaConsPower`. -/
theorem optTdmaConsPower_def (N K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (σSq R : Fin K → ℝ) :
    optTdmaConsPower N K p0 pSleep γ alpha pMax σSq R =
      sInf {v : ℝ | ∃ slotCount p, IsTdmaFeasible N K σSq R pMax slotCount p ∧
        v = tdmaConsPower N K p0 pSleep γ alpha slotCount p} := by rfl
/-- Under `(As1)`–`(As4)` and `N ≥ 1`, feasible TDMA power is bounded below by `P_sleep`. -/
theorem optTdmaConsPower_bddBelow {N K : ℕ} (hN : 0 < N) {p0 pSleep γ : ℝ} (hpSleep : pSleep ≤ p0)
    (hγ : 0 ≤ γ) (alpha pMax : ℝ) (σSq R : Fin K → ℝ) :
    BddBelow {v : ℝ | ∃ slotCount p, IsTdmaFeasible N K σSq R pMax slotCount p ∧
      v = tdmaConsPower N K p0 pSleep γ alpha slotCount p} :=
  ⟨pSleep, fun _ ⟨_, _, hfeas, hv⟩ ↦ hv ▸
    pSleep_le_tdmaConsPower hN hpSleep hγ alpha hfeas.1 fun k ↦ (hfeas.2 k).1⟩
/-- Any feasible TDMA allocation gives an upper bound on `optTdmaConsPower`. -/
theorem optTdmaConsPower_le_of_feasible {N K : ℕ} (hN : 0 < N) {p0 pSleep γ : ℝ}
    (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (alpha pMax : ℝ) {σSq R : Fin K → ℝ}
    {slotCount : Fin K → ℕ} {p : Fin K → Fin N → ℝ}
    (hfeas : IsTdmaFeasible N K σSq R pMax slotCount p) :
    optTdmaConsPower N K p0 pSleep γ alpha pMax σSq R ≤
      tdmaConsPower N K p0 pSleep γ alpha slotCount p :=
  csInf_le (optTdmaConsPower_bddBelow hN hpSleep hγ alpha pMax σSq R) ⟨slotCount, p, hfeas, rfl⟩

/-! ### Universal TDMA Linear Lower Bound (All `N ≥ 1`, All Feasible Allocations) -/

private lemma rateCostFn_tildeRate_le_general {p0 pSleep γ σSq alpha pMax x : ℝ}
    (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hpMax : 0 ≤ pMax) (hRhat : 0 < tildeRate p0 pSleep γ σSq alpha pMax)
    (hx : 0 < x) (hxMax : x ≤ maxSlotRate σSq pMax) :
    rateCostFn p0 pSleep γ σSq alpha (tildeRate p0 pSleep γ σSq alpha pMax) ≤
      rateCostFn p0 pSleep γ σSq alpha x := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · by_cases hp : pSleep < p0
    · rw [tildeRate_of_zero_lt hp, rateCostFn_def, rateCostFn_def]; simp only [zero_mul, add_zero]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hpSleep) hx hxMax
    · rw [rateCostFn_def, rateCostFn_def, show p0 - pSleep = 0 by linarith]; simp
  · refine rateCostFn_tildeRate_le hpSleep hγ_pos hσ hα0 hα1 ?_ hx hxMax
    by_contra h; push Not at h; obtain rfl := le_antisymm hα1 h.1
    obtain rfl := le_antisymm h.2 hpSleep
    rw [tildeRate_eq_zero_of_eq_one p0 hγ_pos hσ hpMax] at hRhat; exact lt_irrefl 0 hRhat

private lemma single_user_linear_lower_bound {N : ℕ} (hN : 0 < N)
    {p0 pSleep γ σSq alpha pMax R : ℝ} (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq)
    (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hpMax : 0 < pMax)
    (hpos : R = 0 ∨ 0 < tildeRate p0 pSleep γ σSq alpha pMax) {m : ℕ} {p : Fin N → ℝ}
    (hp0 : ∀ n, 0 ≤ p n) (hpM : ∀ n, p n ≤ pMax) (hzero : ∀ n : Fin N, m ≤ n.1 → p n = 0)
    (hrate : avgRate N σSq p = R) :
    R * rateCostFn p0 pSleep γ σSq alpha (tildeRate p0 pSleep γ σSq alpha pMax) ≤
      (m : ℝ) / N * (p0 - pSleep) + (γ / N) * ∑ n : Fin N, (p n) ^ alpha := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le (hrate ▸ avgRate_nonneg hσ hp0) with rfl | hRpos
  · rw [zero_mul]; exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hpSleep))
      (mul_nonneg (by positivity) (sum_nonneg fun n _ ↦ Real.rpow_nonneg (hp0 n) _))
  have hRhat_pos := hpos.resolve_left hRpos.ne'; let S := univ.filter fun n : Fin N ↦ 0 < p n
  have hS_le : S.card ≤ m := by
    simpa [S, Fintype.card_subtype] using Fintype.card_le_of_injective
      (fun n : {n : Fin N // 0 < p n} ↦ (⟨n.1.1, lt_of_not_ge fun h ↦ n.2.ne' (hzero n.1 h)⟩ :
        Fin m)) fun _ _ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))
  have hp_off : ∀ n ∉ S, p n = 0 := fun n hn ↦ le_antisymm (by simpa [S] using hn) (hp0 n)
  have hslot_le : ∀ n ∈ S, slotRate σSq (p n) * rateCostFn p0 pSleep γ σSq alpha
      (tildeRate p0 pSleep γ σSq alpha pMax) ≤ (p0 - pSleep) + γ * (p n) ^ alpha := fun n hn ↦ by
    have hpn : 0 < p n := (mem_filter.mp hn).2; have hx_pos := slotRate_pos hσ hpn
    have hmul := mul_le_mul_of_nonneg_left (rateCostFn_tildeRate_le_general hpSleep hγ hσ hα0 hα1
      hpMax.le hRhat_pos hx_pos (by rw [maxSlotRate_def]; exact
        (slotRate_strictMonoOn hσ).monotoneOn hpn.le hpMax.le (hpM n))) hx_pos.le
    have hx_eq : slotRate σSq (p n) * rateCostFn p0 pSleep γ σSq alpha (slotRate σSq (p n)) =
        (p0 - pSleep) + γ * (p n) ^ alpha := by
      rw [rateCostFn_def, mul_div_cancel₀ _ hx_pos.ne']
      conv_rhs => rw [(slotRate_eq_iff hσ hpn.le).mp rfl, Real.mul_rpow (sub_nonneg.mpr
        (Real.one_le_rpow one_le_two hx_pos.le)) hσ.le, mul_comm _ (σSq ^ alpha), ← mul_assoc]
    linarith
  have := sub_nonneg.mpr hpSleep
  have hsum_le : (R * N) * rateCostFn p0 pSleep γ σSq alpha (tildeRate p0 pSleep γ σSq alpha
      pMax) ≤ (m : ℝ) * (p0 - pSleep) + γ * ∑ n : Fin N, (p n) ^ alpha := by
    rw [← hrate, avgRate_def, div_mul_cancel₀ _ hNpos.ne', (sum_subset (filter_subset
        (fun n : Fin N ↦ 0 < p n) univ) fun n _ hn ↦ by rw [hp_off n hn, slotRate_zero]).symm,
      (sum_subset (filter_subset (fun n : Fin N ↦ 0 < p n) univ) fun n _ hn ↦ by
        rw [hp_off n hn, Real.zero_rpow hα0.ne']).symm, sum_mul]
    refine le_trans (sum_le_sum hslot_le) ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]; gcongr
  have hdiv := div_le_div_of_nonneg_right hsum_le hNpos.le
  rwa [show R * (N : ℝ) * rateCostFn p0 pSleep γ σSq alpha (tildeRate p0 pSleep γ σSq alpha pMax)
      / N = R * rateCostFn p0 pSleep γ σSq alpha (tildeRate p0 pSleep γ σSq alpha pMax) by
    field_simp [hNpos.ne'], show ((m : ℝ) * (p0 - pSleep) + γ * ∑ n : Fin N, (p n) ^ alpha) / N
      = (m : ℝ) / N * (p0 - pSleep) + (γ / N) * ∑ n : Fin N, (p n) ^ alpha by ring] at hdiv
/-- **Universal TDMA linear lower bound** (all `N ≥ 1`, all `IsTdmaFeasible`). -/
theorem tdmaConsPower_linear_lower_bound {N K : ℕ} (hN : 0 < N) {p0 pSleep γ alpha pMax : ℝ}
    (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hpMax : 0 < pMax)
    {σSq R : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k)
    (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax) {slotCount : Fin K → ℕ}
    {p : Fin K → Fin N → ℝ} (hfeas : IsTdmaFeasible N K σSq R pMax slotCount p) :
    pSleep + ∑ k : Fin K, R k * rateCostFn p0 pSleep γ (σSq k) alpha
        (tildeRate p0 pSleep γ (σSq k) alpha pMax) ≤
      tdmaConsPower N K p0 pSleep γ alpha slotCount p := by
  rw [tdmaConsPower_eq_pSleep_add hN p0 pSleep γ alpha hfeas.1 p]
  exact add_le_add_right (Finset.sum_le_sum fun k _ ↦ single_user_linear_lower_bound hN hpSleep hγ
    (hσ k) hα0 hα1 hpMax (hpos k) (hfeas.2 k).1 (hfeas.2 k).2.1 (hfeas.2 k).2.2.1
    (hfeas.2 k).2.2.2) pSleep
/-- Rewriting `R_k * rateCostFn ... (R_hat_k)` in terms of `P_hat_k`. -/
theorem sum_rate_mul_rateCostFn_tildeRate_eq {K : ℕ} {p0 pSleep γ alpha pMax : ℝ}
    (hpMax : 0 ≤ pMax) {σSq R : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k)
    (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax) :
    ∑ k : Fin K, R k * rateCostFn p0 pSleep γ (σSq k) alpha
        (tildeRate p0 pSleep γ (σSq k) alpha pMax) =
      ∑ k : Fin K, R k * (p0 - pSleep + γ * (tildePower p0 pSleep γ (σSq k) alpha pMax) ^ alpha) /
        tildeRate p0 pSleep γ (σSq k) alpha pMax :=
  Finset.sum_congr rfl fun k _ ↦ (hpos k).elim (fun h ↦ by simp [h]) fun h ↦ by
    rw [rateCostFn_tildeRate_eq (hσ k) hpMax h, mul_div_assoc']
/-- Universal TDMA linear lower bound expressed explicitly in terms of `(R_hat_k, P_hat_k)`. -/
theorem tdmaConsPower_linear_lower_bound_tildePower {N K : ℕ} (hN : 0 < N)
    {p0 pSleep γ alpha pMax : ℝ} (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hα0 : 0 < alpha)
    (hα1 : alpha ≤ 1) (hpMax : 0 < pMax) {σSq R : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k)
    (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax) {slotCount : Fin K → ℕ}
    {p : Fin K → Fin N → ℝ} (hfeas : IsTdmaFeasible N K σSq R pMax slotCount p) :
    pSleep + ∑ k : Fin K, R k * (p0 - pSleep + γ * (tildePower p0 pSleep γ (σSq k) alpha pMax) ^
        alpha) / tildeRate p0 pSleep γ (σSq k) alpha pMax ≤
      tdmaConsPower N K p0 pSleep γ alpha slotCount p :=
  sum_rate_mul_rateCostFn_tildeRate_eq hpMax.le hσ hpos ▸
    tdmaConsPower_linear_lower_bound hN hpSleep hγ hα0 hα1 hpMax hσ hpos hfeas
/-- Universal lower bound on `optTdmaConsPower` under `(As1)`–`(As4)` and `(As6)` (`N ≥ 1`). -/
theorem optTdmaConsPower_linear_lower_bound {N K : ℕ} (hN : 0 < N)
    {p0 pSleep γ alpha pMax : ℝ} (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hα0 : 0 < alpha)
    (hα1 : alpha ≤ 1) (hpMax : 0 < pMax) {σSq R : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k)
    (hR : ∀ k, 0 ≤ R k) (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax)
    (has6 : IsTdmaFeasibleAssump N K σSq R pMax) :
    pSleep + ∑ k : Fin K, R k * (p0 - pSleep + γ * (tildePower p0 pSleep γ (σSq k) alpha pMax) ^
        alpha) / tildeRate p0 pSleep γ (σSq k) alpha pMax ≤
      optTdmaConsPower N K p0 pSleep γ alpha pMax σSq R := by
  obtain ⟨slotCount, p, hfeas⟩ := exists_tdmaFeasible_of_as6 hN hσ hR hpMax has6
  exact le_csInf ⟨_, ⟨slotCount, p, hfeas, rfl⟩⟩ fun _ ⟨_, _, hfeas', hv⟩ ↦
    hv ▸ tdmaConsPower_linear_lower_bound_tildePower hN hpSleep hγ hα0 hα1 hpMax hσ hpos hfeas'

/-! ### Nearest-Integer Rounding and Literal Rounded Allocation (`theor:TDMA_not_binding`) -/

/-- Literal rounded slot allocation `N_k = [N R_k / R_hat_k]` (`theor:TDMA_not_binding`). -/
@[nolint defsWithUnderscore]
def tdmaRoundSlotCount (N K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (σSq R : Fin K → ℝ) (k : Fin K) :
    ℕ := roundNat ((N : ℝ) * R k / tildeRate p0 pSleep γ (σSq k) alpha pMax)
/-- Definitional unfolding of `tdmaRoundSlotCount`. -/
theorem tdmaRoundSlotCount_def (N K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (σSq R : Fin K → ℝ)
    (k : Fin K) : tdmaRoundSlotCount N K p0 pSleep γ alpha pMax σSq R k =
      roundNat ((N : ℝ) * R k / tildeRate p0 pSleep γ (σSq k) alpha pMax) := by rfl
/-- Literal rounded power allocation `p_{k,n} = P_hat_k` for `n < N_k` and `0` otherwise. -/
@[nolint defsWithUnderscore]
def tdmaRoundPower (N K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (σSq R : Fin K → ℝ) (k : Fin K)
    (n : Fin N) : ℝ := if n.1 < tdmaRoundSlotCount N K p0 pSleep γ alpha pMax σSq R k then
  tildePower p0 pSleep γ (σSq k) alpha pMax else 0
/-- Definitional unfolding of `tdmaRoundPower`. -/
theorem tdmaRoundPower_def (N K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (σSq R : Fin K → ℝ)
    (k : Fin K) (n : Fin N) : tdmaRoundPower N K p0 pSleep γ alpha pMax σSq R k n =
      if n.1 < tdmaRoundSlotCount N K p0 pSleep γ alpha pMax σSq R k then
        tildePower p0 pSleep γ (σSq k) alpha pMax else 0 := by rfl

private lemma isBigO_inv_nat_of_eventually_abs_le {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ N : ℕ in atTop, |f N| ≤ C / (N : ℝ)) : f =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) :=
  (IsBigOWith.of_bound (c := C) (hf.mono fun _ hN ↦ by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]; simpa [← div_eq_mul_inv] using hN)
  ).isBigO

private lemma div_nat_sub_isBigO_of_abs_le {f : ℕ → ℝ} {c C : ℝ}
    (hf : ∀ᶠ N : ℕ in atTop, |f N - (N : ℝ) * c| ≤ C) :
    (fun N : ℕ ↦ f N / N - c) =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) :=
  isBigO_inv_nat_of_eventually_abs_le (C := C) <| hf.mp <|
    (Filter.eventually_ge_atTop 1).mono fun N hN1 hN ↦ by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      rw [show f N / N - c = (f N - (N : ℝ) * c) / N by field_simp [hNpos.ne'], abs_div,
        abs_of_pos hNpos]
      exact div_le_div_of_nonneg_right hN hNpos.le

/-- When `∑ k, R_k / R_hat_k ≤ 1`, every user's rounded slot count satisfies `N_k ≤ N`. -/
theorem tdmaRoundSlotCount_le_N (N K : ℕ) (p0 pSleep γ alpha pMax : ℝ) {σSq R : Fin K → ℝ}
    (hσ : ∀ k, 0 < σSq k) (hpMax : 0 ≤ pMax) (hR : ∀ k, 0 ≤ R k)
    (hsum : ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax ≤ 1) (k : Fin K) :
    tdmaRoundSlotCount N K p0 pSleep γ alpha pMax σSq R k ≤ N := by
  refine roundNat_le_of_le ?_; rw [mul_div_assoc]
  exact mul_le_of_le_one_right (Nat.cast_nonneg N) (le_trans (single_le_sum (fun j _ ↦
    div_nonneg (hR j) (tildeRate_nonneg p0 pSleep γ (hσ j) hpMax alpha)) (mem_univ k)) hsum)
/-- Real-valued overshoot bound `tdmaActiveSlots K (tdmaRoundSlotCount ...) ≤ N + K / 2`. -/
theorem tdmaActiveSlots_round_cast_le (N K : ℕ) (p0 pSleep γ alpha pMax : ℝ)
    {σSq R : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) (hpMax : 0 ≤ pMax) (hR : ∀ k, 0 ≤ R k)
    (hsum : ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax ≤ 1) :
    (tdmaActiveSlots K (tdmaRoundSlotCount N K p0 pSleep γ alpha pMax σSq R) : ℝ) ≤
      (N : ℝ) + (K : ℝ) / 2 := by
  have h1 : ∑ k : Fin K, (tdmaRoundSlotCount N K p0 pSleep γ alpha pMax σSq R k : ℝ) ≤
      ∑ k : Fin K, ((N : ℝ) * (R k / tildeRate p0 pSleep γ (σSq k) alpha pMax) + 1 / 2) :=
    sum_le_sum fun k _ ↦ by
      have hx := div_nonneg (mul_nonneg (Nat.cast_nonneg N) (hR k))
        (tildeRate_nonneg p0 pSleep γ (hσ k) hpMax alpha)
      dsimp [tdmaRoundSlotCount]; rw [← mul_div_assoc]
      linarith [(abs_sub_le_iff.mp (abs_roundNat_sub_le hx)).1]
  rw [tdmaActiveSlots_def, Nat.cast_sum]
  rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, ← mul_sum] at h1
  nlinarith [Nat.cast_nonneg (α := ℝ) N]
/-- Per-user rounded slot fraction error `N_k / N - R_k / R_hat_k = O(1/N)`. -/
theorem tdmaRoundSlotCount_ratio_isBigO (K : ℕ) (p0 pSleep γ alpha pMax : ℝ) {σSq R : Fin K → ℝ}
    (hσ : ∀ k, 0 < σSq k) (hpMax : 0 ≤ pMax) (hR : ∀ k, 0 ≤ R k) (k : Fin K) :
    (fun N : ℕ ↦ (tdmaRoundSlotCount N K p0 pSleep γ alpha pMax σSq R k : ℝ) / N -
        R k / tildeRate p0 pSleep γ (σSq k) alpha pMax) =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) :=
  div_nat_sub_isBigO_of_abs_le (C := 1 / 2) (Eventually.of_forall fun N ↦ by
    rw [← mul_div_assoc]; exact abs_roundNat_sub_le (div_nonneg
      (mul_nonneg (Nat.cast_nonneg N) (hR k)) (tildeRate_nonneg p0 pSleep γ (hσ k) hpMax alpha)))
/-- Total rounded active-slot fraction error `N_a / N - ∑ k, R_k / R_hat_k = O(1/N)`. -/
theorem tdmaActiveSlots_round_ratio_isBigO (K : ℕ) (p0 pSleep γ alpha pMax : ℝ)
    {σSq R : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) (hpMax : 0 ≤ pMax) (hR : ∀ k, 0 ≤ R k) :
    (fun N : ℕ ↦ (tdmaActiveSlots K (tdmaRoundSlotCount N K p0 pSleep γ alpha pMax σSq R) : ℝ) /
      N - ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax) =O[atTop]
      (fun N : ℕ ↦ 1 / (N : ℝ)) :=
  (IsBigO.sum (s := univ) fun k _ ↦ tdmaRoundSlotCount_ratio_isBigO K p0 pSleep γ alpha pMax hσ
    hpMax hR k).congr' (Eventually.of_forall fun _ ↦ by
    simp [tdmaActiveSlots_def, Nat.cast_sum, sum_sub_distrib, ← sum_div]) EventuallyEq.rfl
/-- Per-user rounded rate error `avgRate N σ_k² (p_round N k) - R_k = O(1/N)`. -/
theorem tdmaRoundPower_avgRate_isBigO (K : ℕ) (p0 pSleep γ alpha pMax : ℝ) {σSq R : Fin K → ℝ}
    (hσ : ∀ k, 0 < σSq k) (hpMax : 0 ≤ pMax) (hR : ∀ k, 0 ≤ R k)
    (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax)
    (hsum : ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax ≤ 1) (k : Fin K) :
    (fun N : ℕ ↦ avgRate N (σSq k) (tdmaRoundPower N K p0 pSleep γ alpha pMax σSq R k) - R k)
      =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) := by
  rcases hpos k with hRk0 | hRhat_pos
  · exact (isBigO_zero _ atTop).congr' (Eventually.of_forall fun _ ↦ by
      simp [tdmaRoundPower, tdmaRoundSlotCount, avgRate_def, hRk0]) EventuallyEq.rfl
  · refine ((tdmaRoundSlotCount_ratio_isBigO K p0 pSleep γ alpha pMax hσ hpMax hR
        k).const_mul_left (tildeRate p0 pSleep γ (σSq k) alpha pMax)).congr'
        (Eventually.of_forall fun N ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [show tdmaRoundPower N K p0 pSleep γ alpha pMax σSq R k = fun n : Fin N ↦
        if n.1 < tdmaRoundSlotCount N K p0 pSleep γ alpha pMax σSq R k then
          tildePower p0 pSleep γ (σSq k) alpha pMax else 0 from rfl,
      avgRate_uniform (tdmaRoundSlotCount_le_N N K p0 pSleep γ alpha pMax hσ hpMax hR hsum k),
      slotRate_tildePower p0 pSleep γ (hσ k) hpMax alpha]; field_simp [hRhat_pos.ne']

/-- Literal rounded-allocation power consumption satisfies
`P_cons^TDMA(N_k^round, p^round) = P_sleep + ∑ k, R_k (P_0 - P_sleep + γ P_hat_k^α) / R_hat_k`
`+ O(1/N)` whenever `∑ k, R_k / R_hat_k ≤ 1`. -/
theorem tdmaConsPower_round_isBigO (K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (hα0 : 0 < alpha)
    {σSq R : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) (hpMax : 0 ≤ pMax) (hR : ∀ k, 0 ≤ R k)
    (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax)
    (hsum : ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax ≤ 1) :
    (fun N : ℕ ↦ tdmaConsPower N K p0 pSleep γ alpha
        (tdmaRoundSlotCount N K p0 pSleep γ alpha pMax σSq R)
        (tdmaRoundPower N K p0 pSleep γ alpha pMax σSq R) - (pSleep + ∑ k : Fin K, R k *
          (p0 - pSleep + γ * (tildePower p0 pSleep γ (σSq k) alpha pMax) ^ alpha) /
          tildeRate p0 pSleep γ (σSq k) alpha pMax)) =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) := by
  let Rhat := fun k ↦ tildeRate p0 pSleep γ (σSq k) alpha pMax
  let Phat := fun k ↦ tildePower p0 pSleep γ (σSq k) alpha pMax
  let c := fun k ↦ p0 - pSleep + γ * (Phat k) ^ alpha
  let sc := fun N ↦ tdmaRoundSlotCount N K p0 pSleep γ alpha pMax σSq R
  have h1 : (fun N : ℕ ↦ ∑ k : Fin K, c k * ((sc N k : ℝ) / N - R k / Rhat k)) =O[atTop]
      (fun N : ℕ ↦ 1 / (N : ℝ)) := (IsBigO.sum (s := univ) fun k _ ↦
    (tdmaRoundSlotCount_ratio_isBigO K p0 pSleep γ alpha pMax hσ hpMax hR k).const_mul_left
      (c k)).congr' (Eventually.of_forall fun _ ↦ by rw [Finset.sum_apply]) EventuallyEq.rfl
  have h2 : (fun N : ℕ ↦ (((N - tdmaActiveSlots K (sc N) : ℕ) : ℝ) -
      ((N : ℝ) - tdmaActiveSlots K (sc N))) / N * pSleep) =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) :=
    isBigO_inv_nat_of_eventually_abs_le (C := (K : ℝ) / 2 * |pSleep|)
      ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ by
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hsleep : |((N - tdmaActiveSlots K (sc N) : ℕ) : ℝ) -
            ((N : ℝ) - tdmaActiveSlots K (sc N))| ≤ (K : ℝ) / 2 := by
          by_cases hAN : tdmaActiveSlots K (sc N) ≤ N
          · rw [Nat.cast_sub hAN, sub_self, abs_zero]; positivity
          · rw [Nat.sub_eq_zero_of_le (lt_of_not_ge hAN).le, Nat.cast_zero, zero_sub, abs_neg,
              abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr (lt_of_not_ge hAN)))]
            linarith [tdmaActiveSlots_round_cast_le N K p0 pSleep γ alpha pMax hσ hpMax hR hsum]
        rw [abs_mul, abs_div, abs_of_pos hNpos, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsleep (abs_nonneg _)) hNpos.le)
  refine (h1.add h2).congr' ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [show tdmaRoundPower N K p0 pSleep γ alpha pMax σSq R = fun k n ↦
    if n.1 < sc N k then Phat k else 0 from rfl, tdmaConsPower_uniform_sub_eq hN p0 pSleep γ alpha
    hα0 (tdmaRoundSlotCount_le_N N K p0 pSleep γ alpha pMax hσ hpMax hR hsum) Phat (pSleep +
    ∑ k : Fin K, R k * c k / Rhat k), show ∑ k : Fin K, (sc N k : ℝ) / N * c k + pSleep -
    (pSleep + ∑ k : Fin K, R k * c k / Rhat k) = ∑ k : Fin K, ((sc N k : ℝ) / N * c k -
    R k * c k / Rhat k) by rw [sum_sub_distrib]; ring]
  exact congrArg (· + _) (sum_congr rfl fun k _ ↦ (hpos k).elim
    (fun h ↦ by simp [sc, tdmaRoundSlotCount, h]) fun _ ↦ by ring)

/-- Rush-to-sleep characterization (`Remark [rush-to-sleep - TDMA]`): whenever
`R_{k,max} ≤ R_{k,a}` (or `γ = 0 ∧ P_sleep < P₀`), active rounded slots transmit at `P_max`. -/
theorem tdmaRoundPower_eq_pMax_of_maxSlotRate_le {N K : ℕ} {p0 pSleep γ alpha pMax : ℝ}
    (hpMax : 0 ≤ pMax) {σSq R : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) {k : Fin K}
    (hle : maxSlotRate (σSq k) pMax ≤ charRate p0 pSleep γ (σSq k) alpha)
    {n : Fin N} (hn : n.1 < tdmaRoundSlotCount N K p0 pSleep γ alpha pMax σSq R k) :
    tdmaRoundPower N K p0 pSleep γ alpha pMax σSq R k n = pMax := by
  rw [tdmaRoundPower, ite_eq_left_iff.mpr (fun h ↦ absurd hn h), tildePower_def]
  split_ifs; · rfl
  · refine min_eq_right ?_; rw [charPower_def]; exact (maxSlotRate_le_iff (hσ k) hpMax).mp hle

/-! ### Exact-Feasible Adjusted Allocation and Asymptotic Optimality (`theor:TDMA_not_binding`) -/

private lemma sum_nat_mul_div_add_one {K : ℕ} (N : ℕ) (f g : Fin K → ℝ) :
    ∑ k : Fin K, ((N : ℝ) * f k / g k + 1) = (N : ℝ) * (∑ k : Fin K, f k / g k) + (K : ℝ) := by
  rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, mul_one, mul_sum]; simp [mul_div_assoc]
/-- When `∑ k, R_k / R_hat_k < 1` strictly, `(As6)` holds for all sufficiently large `N`. -/
theorem isTdmaFeasibleAssump_eventually_of_sum_lt_one {K : ℕ} {p0 pSleep γ alpha pMax : ℝ}
    (hpMax : 0 < pMax) {σSq R : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) (hR : ∀ k, 0 ≤ R k)
    (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax)
    (hsum : ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax < 1) :
    ∀ᶠ N : ℕ in atTop, IsTdmaFeasibleAssump N K σSq R pMax := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt
    ((K : ℝ) / (1 - ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax))
  refine (Filter.eventually_ge_atTop N₀).mono fun N hN ↦ ?_
  rw [isTdmaFeasibleAssump_def, ← Nat.cast_le (α := ℝ), Nat.cast_sum]
  have hKN := ((div_lt_iff₀ (sub_pos.mpr hsum)).mp (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN))).le
  have hceil := Finset.sum_le_sum (s := univ) fun k _ ↦
    show ((Nat.ceil ((N : ℝ) * R k / maxSlotRate (σSq k) pMax) : ℕ) : ℝ) ≤
        (N : ℝ) * R k / tildeRate p0 pSleep γ (σSq k) alpha pMax + 1 from by
      have hy : (N : ℝ) * R k / maxSlotRate (σSq k) pMax ≤ (N : ℝ) * R k /
          tildeRate p0 pSleep γ (σSq k) alpha pMax := (hpos k).elim (fun h ↦ by simp [h]) fun h ↦
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg N) (hR k)) h
          (tildeRate_le_maxSlotRate ..)
      linarith [Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg N) (hR k))
        (maxSlotRate_pos (hσ k) hpMax).le)]
  rw [sum_nat_mul_div_add_one] at hceil; linarith
/-- Strictly feasible adjusted slot counts `tdmaFeasSlotCount`, projecting
`max(s_k, ⌊N R_k / R_hat_k⌋)` into `{N_k ≥ s_k | ∑ k N_k ≤ N}` via a prefix cap. -/
@[nolint defsWithUnderscore]
def tdmaFeasSlotCount (N K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (σSq R : Fin K → ℝ) (k : Fin K) :
    ℕ :=
  let s : Fin K → ℕ := fun j ↦ Nat.ceil ((N : ℝ) * R j / maxSlotRate (σSq j) pMax)
  let t : Fin K → ℕ := fun j ↦ max (s j) (Nat.floor ((N : ℝ) * R j /
    tildeRate p0 pSleep γ (σSq j) alpha pMax))
  s k + min (t k - s k) ((N - ∑ j : Fin K, s j) - ∑ j : Fin K with j.1 < k.1, (t j - s j))
/-- Definitional unfolding of `tdmaFeasSlotCount`. -/
theorem tdmaFeasSlotCount_def (N K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (σSq R : Fin K → ℝ)
    (k : Fin K) : tdmaFeasSlotCount N K p0 pSleep γ alpha pMax σSq R k =
      let s : Fin K → ℕ := fun j ↦ Nat.ceil ((N : ℝ) * R j / maxSlotRate (σSq j) pMax)
      let t : Fin K → ℕ := fun j ↦ max (s j) (Nat.floor ((N : ℝ) * R j /
        tildeRate p0 pSleep γ (σSq j) alpha pMax))
      s k + min (t k - s k) ((N - ∑ j : Fin K, s j) -
        ∑ j : Fin K with j.1 < k.1, (t j - s j)) := by rfl
/-- Active-slot transmit power `(2^{R_k N / N_k^feas} - 1) σ_k²` (`0` when `N_k^feas = 0`). -/
@[nolint defsWithUnderscore]
def tdmaFeasSlotPower (N K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (σSq R : Fin K → ℝ) (k : Fin K) :
    ℝ := let m := tdmaFeasSlotCount N K p0 pSleep γ alpha pMax σSq R k
  if m = 0 then 0 else (2 ^ (R k * N / m) - 1) * σSq k
/-- Definitional unfolding of `tdmaFeasSlotPower`. -/
theorem tdmaFeasSlotPower_def (N K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (σSq R : Fin K → ℝ)
    (k : Fin K) : tdmaFeasSlotPower N K p0 pSleep γ alpha pMax σSq R k =
      if tdmaFeasSlotCount N K p0 pSleep γ alpha pMax σSq R k = 0 then 0 else
      (2 ^ (R k * N / tdmaFeasSlotCount N K p0 pSleep γ alpha pMax σSq R k) - 1) * σSq k := by rfl
/-- Strictly feasible TDMA power allocation `tdmaFeasPower`. -/
@[nolint defsWithUnderscore]
def tdmaFeasPower (N K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (σSq R : Fin K → ℝ) (k : Fin K)
    (n : Fin N) : ℝ := if n.1 < tdmaFeasSlotCount N K p0 pSleep γ alpha pMax σSq R k then
  tdmaFeasSlotPower N K p0 pSleep γ alpha pMax σSq R k else 0
/-- Definitional unfolding of `tdmaFeasPower`. -/
theorem tdmaFeasPower_def (N K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (σSq R : Fin K → ℝ) (k : Fin K)
    (n : Fin N) : tdmaFeasPower N K p0 pSleep γ alpha pMax σSq R k n =
      if n.1 < tdmaFeasSlotCount N K p0 pSleep γ alpha pMax σSq R k then
        tdmaFeasSlotPower N K p0 pSleep γ alpha pMax σSq R k else 0 := by rfl

private lemma sum_min_prefix_cap {K : ℕ} (d : Fin K → ℕ) (rem : ℕ) : ∀ n : ℕ, n ≤ K →
    ∑ j : Fin K with j.1 < n, min (d j) (rem - ∑ i : Fin K with i.1 < j.1, d i) =
    min rem (∑ j : Fin K with j.1 < n, d j)
  | 0, _ => by simp
  | n + 1, hn => by
    have hnK := Nat.lt_of_succ_le hn; let k : Fin K := ⟨n, hnK⟩
    have hsub : (univ.filter fun j : Fin K ↦ j.1 < n + 1) =
        insert k (univ.filter fun j : Fin K ↦ j.1 < n) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, k]; omega
    rw [hsub, sum_insert (by simp [k]), sum_insert (by simp [k]),
      sum_min_prefix_cap d rem n hnK.le]; dsimp [k]; omega

private lemma tdmaFeasSlotCount_props {N K : ℕ} {p0 pSleep γ alpha pMax : ℝ} (hpMax : 0 < pMax)
    {σSq R : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) (hR : ∀ k, 0 ≤ R k)
    (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax)
    (hsum : ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax ≤ 1)
    (has6 : IsTdmaFeasibleAssump N K σSq R pMax) :
    let m := tdmaFeasSlotCount N K p0 pSleep γ alpha pMax σSq R
    tdmaActiveSlots K m ≤ N ∧ (∀ k : Fin K, Nat.ceil ((N : ℝ) * R k / maxSlotRate (σSq k) pMax)
      ≤ m k) ∧ (∀ k : Fin K, R k = 0 → m k = 0) ∧ (∀ k : Fin K, |(m k : ℝ) - (N : ℝ) * R k /
        tildeRate p0 pSleep γ (σSq k) alpha pMax| ≤ (K : ℝ) + 1) := by
  intro m; let s : Fin K → ℕ := fun j ↦ Nat.ceil ((N : ℝ) * R j / maxSlotRate (σSq j) pMax)
  let t : Fin K → ℕ := fun j ↦ max (s j) (Nat.floor ((N : ℝ) * R j /
    tildeRate p0 pSleep γ (σSq j) alpha pMax))
  let d : Fin K → ℕ := fun j ↦ t j - s j; let rem : ℕ := N - ∑ j : Fin K, s j
  have hcap := sum_min_prefix_cap d rem K le_rfl
  rw [show (univ.filter fun j : Fin K ↦ j.1 < K) = univ by ext j; simp] at hcap
  have hm_sum : ∑ j : Fin K, m j = (∑ j : Fin K, s j) + min rem (∑ j : Fin K, d j) := by
    change ∑ j : Fin K, (s j + min (d j) (rem - ∑ i : Fin K with i.1 < j.1, d i)) = _
    rw [sum_add_distrib, hcap]
  have hslots : tdmaActiveSlots K m ≤ N := by
    rw [tdmaActiveSlots_def, hm_sum]
    have := min_le_left rem (∑ j : Fin K, d j); have : ∑ j : Fin K, s j ≤ N := has6; omega
  have hm_le_t : ∀ k, m k ≤ t k := fun k ↦ le_trans (Nat.add_le_add_left (min_le_left _ _) (s k))
    (Nat.add_sub_of_le (le_max_left _ _)).le
  have ht_x : ∀ j : Fin K, |(t j : ℝ) - (N : ℝ) * R j / tildeRate p0 pSleep γ (σSq j) alpha
      pMax| ≤ 1 := fun j ↦ by
    let x := (N : ℝ) * R j / tildeRate p0 pSleep γ (σSq j) alpha pMax
    have hy : (N : ℝ) * R j / maxSlotRate (σSq j) pMax ≤ x := (hpos j).elim (fun h ↦ by
      simp [x, h]) fun h ↦ div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg N) (hR j)) h
      (tildeRate_le_maxSlotRate ..)
    have := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg N) (hR j))
      (maxSlotRate_pos (hσ j) hpMax).le)
    have := Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg N) (hR j))
      (tildeRate_nonneg p0 pSleep γ (hσ j) hpMax.le alpha))
    exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x,
      (Nat.cast_le (α := ℝ)).mpr (le_max_right (s j) (Nat.floor x))], by
      dsimp [t, s]; rw [Nat.cast_max, sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)⟩
  have hsum_tm : ∑ j : Fin K, (t j - m j) ≤ K := by
    have ht_sum : ∑ j : Fin K, t j ≤ N + K := by
      refine (Nat.cast_le (α := ℝ)).mp ?_; rw [Nat.cast_sum]; push_cast
      have h1 := Finset.sum_le_sum (s := univ) fun j _ ↦ show (t j : ℝ) ≤ (N : ℝ) * R j /
        tildeRate p0 pSleep γ (σSq j) alpha pMax + 1 from
          by linarith [(abs_sub_le_iff.mp (ht_x j)).1]
      rw [sum_nat_mul_div_add_one] at h1; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have h1 : (∑ j : Fin K, (t j - m j)) + (∑ j : Fin K, m j) = ∑ j : Fin K, t j := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hm_le_t j)
    have h2 : ∑ j : Fin K, t j = (∑ j : Fin K, s j) + ∑ j : Fin K, d j := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ (Nat.add_sub_of_le (le_max_left _ _)).symm
    rw [hm_sum, h2] at h1; dsimp [rem] at h1; have : ∑ j : Fin K, s j ≤ N := has6; omega
  refine ⟨hslots, fun _ ↦ Nat.le_add_right _ _, fun k hk0 ↦ Nat.eq_zero_of_le_zero
    ((by simp [t, s, hk0] : t k = 0) ▸ hm_le_t k), fun k ↦ le_trans (abs_sub_le _ (t k : ℝ) _)
    (add_le_add ?_ (ht_x k))⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hm_le_t k))),
    ← Nat.cast_sub (hm_le_t k)]
  exact Nat.cast_le.mpr (le_trans (single_le_sum (f := fun j ↦ t j - m j)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ k)) hsum_tm)

/-- For `N ≥ 1` with `(As6)` and `∑ k, R_k / R_hat_k ≤ 1`, `(tdmaFeasSlotCount, tdmaFeasPower)`
is strictly `IsTdmaFeasible`. -/
theorem tdmaFeas_isTdmaFeasible {N K : ℕ} (hN : 0 < N) {p0 pSleep γ alpha pMax : ℝ}
    (hpMax : 0 < pMax) {σSq R : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) (hR : ∀ k, 0 ≤ R k)
    (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax)
    (hsum : ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax ≤ 1)
    (has6 : IsTdmaFeasibleAssump N K σSq R pMax) :
    IsTdmaFeasible N K σSq R pMax (tdmaFeasSlotCount N K p0 pSleep γ alpha pMax σSq R)
      (tdmaFeasPower N K p0 pSleep γ alpha pMax σSq R) := by
  obtain ⟨hslots, hs_le_m, _, _⟩ := tdmaFeasSlotCount_props hpMax hσ hR hpos hsum has6
  exact ⟨hslots, fun k ↦ uniform_slot_feasible_of_ceil_le hN (hσ k) (hR k) hpMax
    (le_trans (slotCount_le_tdmaActiveSlots _ k) hslots) (hs_le_m k)⟩

private lemma abs_two_rpow_sub_le {σSq a b M : ℝ} (hσ : 0 < σSq) (ha : a ≤ M) (hb : b ≤ M) :
    |(2 ^ a - 1) * σSq - (2 ^ b - 1) * σSq| ≤
      σSq * Real.log 2 * Real.exp (Real.log 2 * M) * |a - b| := by
  have hlog2 := Real.log_pos one_lt_two
  have hexp : ∀ {u v : ℝ}, u ≤ Real.log 2 * M → v ≤ Real.log 2 * M →
      |Real.exp u - Real.exp v| ≤ Real.exp (Real.log 2 * M) * |u - v| := by
    intro u v hu hv; wlog huv : u ≤ v generalizing u v
    · rw [abs_sub_comm u v, abs_sub_comm (Real.exp u)]; exact this hv hu (le_of_not_ge huv)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr huv), show Real.exp v - Real.exp u = Real.exp v *
        (1 - Real.exp (u - v)) by rw [mul_sub, mul_one, ← Real.exp_add]; simp]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u - v)])
      (Real.exp_pos v).le)
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) (sub_nonneg.mpr huv))
  rw [show (2 ^ a - 1) * σSq - (2 ^ b - 1) * σSq = σSq * (Real.exp (Real.log 2 * a) -
      Real.exp (Real.log 2 * b)) by rw [Real.rpow_def_of_pos zero_lt_two,
      Real.rpow_def_of_pos zero_lt_two]; ring, abs_mul, abs_of_pos hσ]
  have h := hexp (mul_le_mul_of_nonneg_left ha hlog2.le) (mul_le_mul_of_nonneg_left hb hlog2.le)
  rw [← mul_sub, abs_mul, abs_of_pos hlog2] at h; nlinarith [hσ.le]

private lemma abs_rpow_sub_rpow_le {u v c alpha : ℝ} (hc : 0 < c) (hu : c ≤ u) (hv : c ≤ v)
    (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) :
    |u ^ alpha - v ^ alpha| ≤ (1 / c ^ (1 - alpha)) * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm (u ^ alpha), abs_sub_comm u v]; exact this hv hu (le_of_not_ge huv)
  have hu0 := lt_of_lt_of_le hc hu; have hv0 := lt_of_lt_of_le hc hv
  have hdiv_pow : 1 / u ^ (1 - alpha) = u ^ alpha / u := by
    conv_rhs => rhs; rw [show u = u ^ alpha * u ^ (1 - alpha) by
      rw [← Real.rpow_add hu0, show alpha + (1 - alpha) = 1 by ring, Real.rpow_one]]
    field_simp [(Real.rpow_pos_of_pos hu0 alpha).ne', (Real.rpow_pos_of_pos hu0 (1 - alpha)).ne']
  rw [abs_sub_comm (u ^ alpha), abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hu0.le huv
      hα0.le)), abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv),
    show v ^ alpha - u ^ alpha = u ^ alpha * ((v / u) ^ alpha - 1) by rw [mul_sub, mul_one,
      Real.div_rpow hv0.le hu0.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hu0 _).ne']]
  have hstep1 : u ^ alpha * ((v / u) ^ alpha - 1) ≤ (1 / u ^ (1 - alpha)) * (v - u) := by
    rw [hdiv_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right
      (le_trans (Real.rpow_le_rpow_of_exponent_le ((one_le_div hu0).mpr huv) hα1)
        (Real.rpow_one _).le) 1) (Real.rpow_pos_of_pos hu0 alpha).le)
      (by field_simp [hu0.ne']; rfl)
  exact le_trans hstep1 (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
    (Real.rpow_pos_of_pos hc _) (Real.rpow_le_rpow hc.le hu (sub_nonneg.mpr hα1)))
    (sub_nonneg.mpr huv))

private lemma tdmaFeas_user_asymptotic_bounds {K : ℕ} {p0 pSleep γ alpha pMax : ℝ}
    (hpMax : 0 < pMax) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) {σSq R : Fin K → ℝ}
    (hσ : ∀ k, 0 < σSq k) (hR : ∀ k, 0 ≤ R k)
    (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax)
    (hsum : ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax ≤ 1)
    (has6_ev : ∀ᶠ N : ℕ in atTop, IsTdmaFeasibleAssump N K σSq R pMax) (k : Fin K) :
    (0 < R k → (fun N : ℕ ↦ tdmaFeasSlotPower N K p0 pSleep γ alpha pMax σSq R k -
        tildePower p0 pSleep γ (σSq k) alpha pMax) =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ))) ∧
    (∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ n : Fin N,
        n.1 < tdmaFeasSlotCount N K p0 pSleep γ alpha pMax σSq R k → |tdmaFeasPower N K p0
          pSleep γ alpha pMax σSq R k n - tildePower p0 pSleep γ (σSq k) alpha pMax| ≤ C / N) ∧
    ((fun N : ℕ ↦ (tdmaFeasSlotCount N K p0 pSleep γ alpha pMax σSq R k : ℝ) / N *
          (p0 - pSleep + γ * (tdmaFeasSlotPower N K p0 pSleep γ alpha pMax σSq R k) ^ alpha) -
          R k * (p0 - pSleep + γ * (tildePower p0 pSleep γ (σSq k) alpha pMax) ^ alpha) /
            tildeRate p0 pSleep γ (σSq k) alpha pMax) =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ))) := by
  let sc := fun N ↦ tdmaFeasSlotCount N K p0 pSleep γ alpha pMax σSq R
  let sp := fun N ↦ tdmaFeasSlotPower N K p0 pSleep γ alpha pMax σSq R
  let Rhat := tildeRate p0 pSleep γ (σSq k) alpha pMax
  let Phat := tildePower p0 pSleep γ (σSq k) alpha pMax
  rcases eq_or_lt_of_le (hR k) with hRk0 | hRk_pos
  · have hm0 : ∀ᶠ N in atTop, sc N k = 0 :=
      has6_ev.mono fun N h ↦ (tdmaFeasSlotCount_props hpMax hσ hR hpos hsum h).2.2.1 k hRk0.symm
    exact ⟨fun h ↦ absurd hRk0.symm h.ne', ⟨0, hm0.mono fun _ h _ hn ↦ by dsimp [sc] at h; omega⟩,
      (isBigO_zero _ atTop).congr'
        (hm0.mono fun _ h ↦ by dsimp [sc] at h; simp [h, ← hRk0]) EventuallyEq.rfl⟩
  have hRhat_pos : 0 < Rhat := (hpos k).resolve_left hRk_pos.ne'
  have hPhat_pos : 0 < Phat := by
    dsimp [Phat]; rw [tildePower_eq_rpow p0 pSleep γ (hσ k) alpha hpMax.le]
    exact mul_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two hRhat_pos)) (hσ k)
  let x₀ := R k / Rhat; let C_rate := 2 * ((K : ℝ) + 1) * Rhat / x₀
  let L_exp := σSq k * Real.log 2 * Real.exp (Real.log 2 * maxSlotRate (σSq k) pMax)
  let C_pow := L_exp * C_rate; have hx₀_pos := div_pos hRk_pos hRhat_pos
  have hL_nn : 0 ≤ L_exp := mul_nonneg (mul_nonneg (hσ k).le (Real.log_nonneg one_le_two))
    (Real.exp_nonneg _)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * ((K : ℝ) + 1) / x₀)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * C_pow / Phat)
  have h_pow_ev : ∀ᶠ N : ℕ in atTop, |sp N k - Phat| ≤ C_pow / (N : ℝ) := by
    filter_upwards [has6_ev, Filter.eventually_ge_atTop (max 1 N₁)] with N has6 hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hN)
    obtain ⟨_, hs_le_m, _, habs_m⟩ := tdmaFeasSlotCount_props hpMax hσ hR hpos hsum has6
    let m := sc N k
    have hm_abs : |(m : ℝ) - (N : ℝ) * x₀| ≤ (K : ℝ) + 1 := by
      simpa [m, sc, x₀, mul_div_assoc] using habs_m k
    have hm_lo : (N : ℝ) * x₀ / 2 < (m : ℝ) := by
      linarith [(div_lt_iff₀ hx₀_pos).mp (lt_of_lt_of_le hN₁
        (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN))), (abs_sub_le_iff.mp hm_abs).2]
    have hm_pos : 0 < m := Nat.cast_pos.mp (lt_trans (by positivity) hm_lo)
    have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hrate_err : |R k * N / m - Rhat| ≤ C_rate / (N : ℝ) := by
      rw [show R k * (N : ℝ) / m - Rhat = Rhat * ((N : ℝ) * x₀ - (m : ℝ)) / m by
        dsimp [x₀]; field_simp [hRhat_pos.ne', hm_pos_r.ne'], abs_div, abs_mul,
        abs_of_pos hRhat_pos, abs_of_pos hm_pos_r, abs_sub_comm]
      exact le_trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hm_abs hRhat_pos.le)
        (by positivity) hm_lo.le) (by dsimp [C_rate]; field_simp [hNpos.ne', hx₀_pos.ne']; rfl)
    have hsp_eq : sp N k = (2 ^ (R k * N / m) - 1) * σSq k :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hm_pos.ne'
    have hPhat_eq : Phat = (2 ^ Rhat - 1) * σSq k :=
      tildePower_eq_rpow p0 pSleep γ (hσ k) alpha hpMax.le
    have hceil_m := (div_le_iff₀ (maxSlotRate_pos (hσ k) hpMax)).mp (Nat.ceil_le.mp (hs_le_m k))
    rw [hsp_eq, hPhat_eq, show C_pow / (N : ℝ) = L_exp * (C_rate / N) by dsimp [C_pow]; ring]
    exact le_trans (abs_two_rpow_sub_le (hσ k) ((div_le_iff₀ hm_pos_r).mpr (by linarith))
      (tildeRate_le_maxSlotRate ..)) (mul_le_mul_of_nonneg_left hrate_err hL_nn)
  refine ⟨fun _ ↦ isBigO_inv_nat_of_eventually_abs_le h_pow_ev,
    ⟨C_pow, h_pow_ev.mono fun N hN n hn ↦ by simpa [tdmaFeasPower, sp, sc, hn] using hN⟩, ?_⟩
  have h_slot_ev : (fun N : ℕ ↦ (sc N k : ℝ) / N - R k / Rhat) =O[atTop]
      (fun N : ℕ ↦ 1 / (N : ℝ)) := div_nat_sub_isBigO_of_abs_le (C := (K : ℝ) + 1)
    (has6_ev.mono fun N has6 ↦ by simpa [sc, mul_div_assoc] using
      (tdmaFeasSlotCount_props hpMax hσ hR hpos hsum has6).2.2.2 k)
  have h_rpow_ev : (fun N : ℕ ↦ ((sc N k : ℝ) / N) * γ * ((sp N k) ^ alpha - Phat ^ alpha))
      =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) := isBigO_inv_nat_of_eventually_abs_le
    (C := |γ| * ((1 / (Phat / 2) ^ (1 - alpha)) * C_pow)) (by
      filter_upwards [has6_ev, h_pow_ev, Filter.eventually_ge_atTop (max 1 N₂)] with
        N has6 hpow hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hN)
      have hN₂_lt := (div_lt_iff₀ hPhat_pos).mp
        (lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN)))
      have hC_le : C_pow / (N : ℝ) ≤ Phat / 2 := (div_le_iff₀ hNpos).mpr (by linarith)
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le),
        mul_div_assoc]
      exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg γ) ((div_le_one hNpos).mpr
        (Nat.cast_le.mpr (le_trans (slotCount_le_tdmaActiveSlots (sc N) k)
          (tdmaFeasSlotCount_props hpMax hσ hR hpos hsum has6).1))))
        ((abs_rpow_sub_rpow_le (half_pos hPhat_pos) (by linarith [(abs_sub_le_iff.mp hpow).2])
          (by linarith) hα0 hα1).trans (by
            rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hpow (by positivity)))
        (abs_nonneg _) (abs_nonneg γ))
  exact ((h_slot_ev.const_mul_left (p0 - pSleep + γ * Phat ^ alpha)).add h_rpow_ev).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

/-- Uniform `O(1/N)` error between `tdmaFeasPower` and `P_hat_k` across active slots. -/
theorem tdmaFeasPower_active_sub_tildePower_bound {K : ℕ} {p0 pSleep γ alpha pMax : ℝ}
    (hpMax : 0 < pMax) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) {σSq R : Fin K → ℝ}
    (hσ : ∀ k, 0 < σSq k) (hR : ∀ k, 0 ≤ R k)
    (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax)
    (hsum : ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax ≤ 1)
    (has6_ev : ∀ᶠ N : ℕ in atTop, IsTdmaFeasibleAssump N K σSq R pMax) (k : Fin K) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ n : Fin N, n.1 < tdmaFeasSlotCount N K p0 pSleep γ alpha pMax
      σSq R k → |tdmaFeasPower N K p0 pSleep γ alpha pMax σSq R k n -
        tildePower p0 pSleep γ (σSq k) alpha pMax| ≤ C / N :=
  (tdmaFeas_user_asymptotic_bounds hpMax hα0 hα1 hσ hR hpos hsum has6_ev k).2.1

/-- Per-user active-slot power `tdmaFeasSlotPower N ... k - P_hat_k = O(1/N)` (`R_k > 0`). -/
theorem tdmaFeasSlotPower_sub_tildePower_isBigO {K : ℕ} {p0 pSleep γ alpha pMax : ℝ}
    (hpMax : 0 < pMax) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) {σSq R : Fin K → ℝ}
    (hσ : ∀ k, 0 < σSq k) (hR : ∀ k, 0 ≤ R k)
    (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax)
    (hsum : ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax ≤ 1)
    (has6_ev : ∀ᶠ N : ℕ in atTop, IsTdmaFeasibleAssump N K σSq R pMax) {k : Fin K}
    (hRk : 0 < R k) : (fun N : ℕ ↦ tdmaFeasSlotPower N K p0 pSleep γ alpha pMax σSq R k -
      tildePower p0 pSleep γ (σSq k) alpha pMax) =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) :=
  (tdmaFeas_user_asymptotic_bounds hpMax hα0 hα1 hσ hR hpos hsum has6_ev k).1 hRk

/-- Consumed power of `tdmaFeasPower` is `P_sleep + ∑ k, R_k c_k / R_hat_k + O(1/N)`. -/
theorem tdmaConsPower_feas_isBigO (K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (hpMax : 0 < pMax)
    (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) {σSq R : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k)
    (hR : ∀ k, 0 ≤ R k) (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax)
    (hsum : ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax ≤ 1)
    (has6_ev : ∀ᶠ N : ℕ in atTop, IsTdmaFeasibleAssump N K σSq R pMax) :
    (fun N : ℕ ↦ tdmaConsPower N K p0 pSleep γ alpha (tdmaFeasSlotCount N K p0 pSleep γ alpha
        pMax σSq R) (tdmaFeasPower N K p0 pSleep γ alpha pMax σSq R) - (pSleep + ∑ k : Fin K, R k
          * (p0 - pSleep + γ * (tildePower p0 pSleep γ (σSq k) alpha pMax) ^ alpha) /
          tildeRate p0 pSleep γ (σSq k) alpha pMax)) =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) := by
  refine (IsBigO.sum (s := univ) fun k _ ↦ (tdmaFeas_user_asymptotic_bounds hpMax hα0 hα1 hσ hR
    hpos hsum has6_ev k).2.2).congr' ?_ EventuallyEq.rfl
  filter_upwards [has6_ev, Filter.eventually_ge_atTop 1] with N has6 hN1
  have hslots := (tdmaFeasSlotCount_props hpMax hσ hR hpos hsum has6).1
  rw [Finset.sum_apply, show tdmaFeasPower N K p0 pSleep γ alpha pMax σSq R = fun k n ↦
    if n.1 < tdmaFeasSlotCount N K p0 pSleep γ alpha pMax σSq R k then
      tdmaFeasSlotPower N K p0 pSleep γ alpha pMax σSq R k else 0 from rfl,
    tdmaConsPower_uniform_sub_eq hN1 p0 pSleep γ alpha hα0 (fun k ↦ le_trans
      (slotCount_le_tdmaActiveSlots _ k) hslots), Nat.cast_sub hslots, sub_self, zero_div,
    zero_mul, add_zero, sum_sub_distrib]; ring

/-- Exact optimal power `optTdmaConsPower` is `P_sleep + ∑ k, R_k c_k / R_hat_k + O(1/N)`. -/
theorem optTdmaConsPower_linear_asymptotics (K : ℕ) (p0 pSleep γ alpha pMax : ℝ)
    (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hpMax : 0 < pMax)
    {σSq R : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) (hR : ∀ k, 0 ≤ R k)
    (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax)
    (hsum : ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax ≤ 1)
    (has6_ev : ∀ᶠ N : ℕ in atTop, IsTdmaFeasibleAssump N K σSq R pMax) :
    (fun N : ℕ ↦ optTdmaConsPower N K p0 pSleep γ alpha pMax σSq R - (pSleep + ∑ k : Fin K,
        R k * (p0 - pSleep + γ * (tildePower p0 pSleep γ (σSq k) alpha pMax) ^ alpha) /
          tildeRate p0 pSleep γ (σSq k) alpha pMax)) =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) := by
  refine Eventually.trans_isBigO ?_ (tdmaConsPower_feas_isBigO K p0 pSleep γ alpha pMax hpMax hα0
    hα1 hσ hR hpos hsum has6_ev)
  filter_upwards [has6_ev, Filter.eventually_ge_atTop 1] with N has6 hN1
  have hlo := optTdmaConsPower_linear_lower_bound hN1 hpSleep hγ hα0 hα1 hpMax hσ hR hpos has6
  have hhi := optTdmaConsPower_le_of_feasible hN1 hpSleep hγ alpha pMax
    (tdmaFeas_isTdmaFeasible hN1 hpMax hσ hR hpos hsum has6)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo),
    abs_of_nonneg (sub_nonneg.mpr (le_trans hlo hhi))]; exact sub_le_sub_right hhi _

/-- Asymptotic linear-regime conclusion of `theor:TDMA_not_binding`. -/
structure IsTdmaLinearRegimeAsymptotics (K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (σSq R : Fin K → ℝ) :
    Prop where
  /-- Per-user rounded rate error is `O(1/N)`. -/
  round_avgRate_isBigO : ∀ k : Fin K, (fun N : ℕ ↦ avgRate N (σSq k)
    (tdmaRoundPower N K p0 pSleep γ alpha pMax σSq R k) - R k) =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ))
  /-- Rounded active-slot fraction error is `O(1/N)`. -/
  round_activeSlots_isBigO : (fun N : ℕ ↦ (tdmaActiveSlots K (tdmaRoundSlotCount N K p0 pSleep γ
    alpha pMax σSq R) : ℝ) / N - ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax)
      =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ))
  /-- Rounded-allocation power error relative to the linear limit is `O(1/N)`. -/
  round_consPower_isBigO : (fun N : ℕ ↦ tdmaConsPower N K p0 pSleep γ alpha (tdmaRoundSlotCount
    N K p0 pSleep γ alpha pMax σSq R) (tdmaRoundPower N K p0 pSleep γ alpha pMax σSq R) - (pSleep
      + ∑ k : Fin K, R k * (p0 - pSleep + γ * (tildePower p0 pSleep γ (σSq k) alpha pMax) ^ alpha)
        / tildeRate p0 pSleep γ (σSq k) alpha pMax)) =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ))
  /-- Adjusted allocation `(N_k^feas, p^feas)` is eventually strictly `IsTdmaFeasible`. -/
  feas_eventually : ∀ᶠ N : ℕ in atTop, IsTdmaFeasible N K σSq R pMax
    (tdmaFeasSlotCount N K p0 pSleep γ alpha pMax σSq R)
    (tdmaFeasPower N K p0 pSleep γ alpha pMax σSq R)
  /-- Active-slot transmit power of `tdmaFeasPower` is `P_hat_k + O(1/N)`. -/
  feas_slotPower_bound : ∀ k : Fin K, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ n : Fin N,
    n.1 < tdmaFeasSlotCount N K p0 pSleep γ alpha pMax σSq R k → |tdmaFeasPower N K p0 pSleep γ
      alpha pMax σSq R k n - tildePower p0 pSleep γ (σSq k) alpha pMax| ≤ C / (N : ℝ)
  /-- Optimal TDMA power `optTdmaConsPower` matches the linear limit up to `O(1/N)`. -/
  opt_consPower_isBigO : (fun N : ℕ ↦ optTdmaConsPower N K p0 pSleep γ alpha pMax σSq R -
    (pSleep + ∑ k : Fin K, R k * (p0 - pSleep + γ * (tildePower p0 pSleep γ (σSq k) alpha pMax) ^
      alpha) / tildeRate p0 pSleep γ (σSq k) alpha pMax)) =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ))
  /-- Suboptimality gap between rounded allocation and `optTdmaConsPower` is `O(1/N)`. -/
  round_sub_opt_isBigO : (fun N : ℕ ↦ tdmaConsPower N K p0 pSleep γ alpha (tdmaRoundSlotCount N K
    p0 pSleep γ alpha pMax σSq R) (tdmaRoundPower N K p0 pSleep γ alpha pMax σSq R) -
      optTdmaConsPower N K p0 pSleep γ alpha pMax σSq R) =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ))

/-- **TDMA linear-regime theorem** (`theor:TDMA_not_binding`, `Section/TDMA.tex`). -/
theorem theor_TDMA_not_binding (K : ℕ) (p0 pSleep γ alpha pMax : ℝ) (hpSleep : pSleep ≤ p0)
    (hγ : 0 ≤ γ) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hpMax : 0 < pMax) {σSq R : Fin K → ℝ}
    (hσ : ∀ k, 0 < σSq k) (hR : ∀ k, 0 ≤ R k)
    (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax)
    (hsum : ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax ≤ 1)
    (has6_ev : ∀ᶠ N : ℕ in atTop, IsTdmaFeasibleAssump N K σSq R pMax) :
    IsTdmaLinearRegimeAsymptotics K p0 pSleep γ alpha pMax σSq R := by
  have hround := tdmaConsPower_round_isBigO K p0 pSleep γ alpha pMax hα0 hσ hpMax.le hR hpos hsum
  have hopt := optTdmaConsPower_linear_asymptotics K p0 pSleep γ alpha pMax hpSleep hγ hα0 hα1
    hpMax hσ hR hpos hsum has6_ev
  exact ⟨fun k ↦ tdmaRoundPower_avgRate_isBigO K p0 pSleep γ alpha pMax hσ hpMax.le hR hpos hsum
    k, tdmaActiveSlots_round_ratio_isBigO K p0 pSleep γ alpha pMax hσ hpMax.le hR, hround,
    (has6_ev.and (Filter.eventually_ge_atTop 1)).mono fun _ ⟨has6, hN1⟩ ↦
      tdmaFeas_isTdmaFeasible hN1 hpMax hσ hR hpos hsum has6,
    fun k ↦ tdmaFeasPower_active_sub_tildePower_bound hpMax hα0 hα1 hσ hR hpos hsum has6_ev k,
    hopt, (hround.sub hopt).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl⟩

/-- Strict-interior TDMA linear-regime theorem (`∑ k, R_k / R_hat_k < 1`). -/
theorem theor_TDMA_not_binding_of_sum_lt_one (K : ℕ) (p0 pSleep γ alpha pMax : ℝ)
    (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hpMax : 0 < pMax)
    {σSq R : Fin K → ℝ} (hσ : ∀ k, 0 < σSq k) (hR : ∀ k, 0 ≤ R k)
    (hpos : ∀ k, R k = 0 ∨ 0 < tildeRate p0 pSleep γ (σSq k) alpha pMax)
    (hsum : ∑ k : Fin K, R k / tildeRate p0 pSleep γ (σSq k) alpha pMax < 1) :
    IsTdmaLinearRegimeAsymptotics K p0 pSleep γ alpha pMax σSq R :=
  theor_TDMA_not_binding K p0 pSleep γ alpha pMax hpSleep hγ hα0 hα1 hpMax hσ hR hpos hsum.le
    (isTdmaFeasibleAssump_eventually_of_sum_lt_one hpMax hσ hR hpos hsum)

/-- Concrete `K = 2` non-vacuity witness for `theor_TDMA_not_binding`
(`IsTdmaLinearRegimeAsymptotics` with `p₀ = 10`, `P_sleep = 1`, `γ = 1`, `α = 1`, `P_max = 3`,
`σ_k² = 1`, and `R_k = 1 / 2`). -/
theorem tdma_not_binding_witness :
    let σSq : Fin 2 → ℝ := fun _ ↦ 1
    let R : Fin 2 → ℝ := fun _ ↦ 1 / 2
    (∀ k, R k = 0 ∨ 0 < tildeRate 10 1 1 (σSq k) 1 3) ∧
      (∑ k : Fin 2, R k / tildeRate 10 1 1 (σSq k) 1 3 < 1) ∧
      IsTdmaLinearRegimeAsymptotics 2 10 1 1 1 3 σSq R := by
  intro σSq R
  have hmax2 : maxSlotRate 1 3 = 2 := by
    rw [maxSlotRate_def, slotRate_eq_iff zero_lt_one (by norm_num)]; norm_num
  have hlt_char : (2 : ℝ) < charRate 10 1 1 1 1 := by
    by_contra hle; push Not at hle
    have hmono := rateCostFn_strictMonoOn_Ici_charRate (p0 := 10) (pSleep := 1) (γ := 1)
      (σSq := 1) (alpha := 1) (by norm_num) zero_lt_one zero_lt_one zero_lt_one le_rfl
      (Or.inr (by norm_num)) hle (hle.trans (by norm_num)) (by norm_num : (2 : ℝ) < 3)
    rw [rateCostFn_def, rateCostFn_def] at hmono; norm_num at hmono
  have htilde2 : tildeRate 10 1 1 1 1 3 = 2 := by
    rw [tildeRate_of_pos _ _ zero_lt_one, hmax2]; exact min_eq_right hlt_char.le
  have hpos : ∀ k : Fin 2, R k = 0 ∨ 0 < tildeRate 10 1 1 (σSq k) 1 3 := fun _ ↦
    Or.inr (by dsimp [σSq]; rw [htilde2]; norm_num)
  have hsum : ∑ k : Fin 2, R k / tildeRate 10 1 1 (σSq k) 1 3 < 1 := by
    simp only [σSq, R, htilde2]; norm_num
  exact ⟨hpos, hsum, theor_TDMA_not_binding_of_sum_lt_one 2 10 1 1 1 3 (by norm_num) zero_le_one
    zero_lt_one le_rfl (by norm_num) (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num) hpos hsum⟩

end Papers.arxiv_2303_17898

end
