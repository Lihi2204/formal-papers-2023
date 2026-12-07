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
public import Papers.arxiv_2303_17898.CharRate

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Single-User Peak-Constrained Asymptotics and Energy–Spectral Efficiency Trade-off

Formalization of `Section/Opt_allocation.tex` (`theor:main_SU_result`, `corol:EE_SE_trade_off`,
`corol:max_EE`) and `Section/Appendix.tex` of François Rottenberg (`arXiv:2303.17898v2`), under
standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_17898

open Asymptotics Filter Finset Set

/-! ### Peak-Power Constrained Problem `(As5)` (`eq:basic_problem`) -/

/-- Feasibility for `eq:basic_problem` (`activeCount ≤ N`, `p n ∈ [0, pMax]`, avg rate `R`). -/
@[nolint defsWithUnderscore]
def IsConstrainedFeasible (N : ℕ) (σSq pMax R : ℝ) (activeCount : ℕ) (p : Fin N → ℝ) : Prop :=
  activeCount ≤ N ∧ (∀ n, 0 ≤ p n) ∧ (∀ n, p n ≤ pMax) ∧
    (∀ n : Fin N, activeCount ≤ n.1 → p n = 0) ∧ avgRate N σSq p = R

/-- Definitional unfolding of `IsConstrainedFeasible`. -/
theorem isConstrainedFeasible_iff (N : ℕ) (σSq pMax R : ℝ) (k : ℕ) (p : Fin N → ℝ) :
    IsConstrainedFeasible N σSq pMax R k p ↔ k ≤ N ∧ (∀ n, 0 ≤ p n) ∧
      (∀ n, p n ≤ pMax) ∧ (∀ n : Fin N, k ≤ n.1 → p n = 0) ∧ avgRate N σSq p = R := by rfl

private lemma uniform_feasible {N : ℕ} (hN : 0 < N) {σSq pMax R : ℝ} (hσ : 0 < σSq)
    (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R) (hRMax : R ≤ maxSlotRate σSq pMax) :
    IsConstrainedFeasible N σSq pMax R N (fun _ ↦ (2 ^ R - 1) * σSq) :=
  ⟨le_rfl, fun _ ↦ mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow one_le_two hR0)) hσ.le,
    fun _ ↦ (le_maxSlotRate_iff hσ hpMax).mp hRMax,
    fun n hn ↦ False.elim (Nat.not_le.mpr n.2 hn), (idealConsPower_uniform_eq hN hσ hR0).1⟩

/-- Assumption `(As5)`: `eq:basic_problem` is feasible iff `0 ≤ R ≤ maxSlotRate σSq pMax`. -/
theorem isConstrainedFeasible_iff_rate_mem_Icc {N : ℕ} (hN : 0 < N) {σSq pMax R : ℝ}
    (hσ : 0 < σSq) (hpMax : 0 ≤ pMax) :
    (∃ k p, IsConstrainedFeasible N σSq pMax R k p) ↔ 0 ≤ R ∧ R ≤ maxSlotRate σSq pMax := by
  refine ⟨fun ⟨_, p, hf⟩ ↦ ⟨hf.2.2.2.2 ▸ avgRate_nonneg hσ hf.2.1, ?_⟩,
    fun ⟨hR0, hRMax⟩ ↦ ⟨N, _, uniform_feasible hN hσ hpMax hR0 hRMax⟩⟩
  rw [← hf.2.2.2.2, avgRate_def, div_le_iff₀ (Nat.cast_pos.mpr hN), maxSlotRate_def]
  exact (Finset.sum_le_sum fun n _ ↦ (slotRate_strictMonoOn hσ).monotoneOn
    (hf.2.1 n) hpMax (hf.2.2.1 n)).trans_eq (by simp [mul_comm])

/-- Optimal average consumed power `P_cons^*` for `eq:basic_problem` under `(As4)`. -/
@[nolint defsWithUnderscore]
def optConstrainedPower (N : ℕ) (p0 pSleep γ σSq alpha pMax R : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ k p, IsConstrainedFeasible N σSq pMax R k p ∧
    v = avgConsPowerConstSleep N p0 pSleep γ alpha k p}

/-- Definitional unfolding of `optConstrainedPower`. -/
theorem optConstrainedPower_def (N : ℕ) (p0 pSleep γ σSq alpha pMax R : ℝ) :
    optConstrainedPower N p0 pSleep γ σSq alpha pMax R = sInf {v : ℝ | ∃ k p,
      IsConstrainedFeasible N σSq pMax R k p ∧
      v = avgConsPowerConstSleep N p0 pSleep γ alpha k p} := by rfl

/-- Upper bound on `optConstrainedPower` from any feasible allocation (`γ ≥ 0`). -/
theorem optConstrainedPower_le {N activeCount : ℕ} {p0 pSleep γ σSq alpha pMax R : ℝ}
    (hγ : 0 ≤ γ) {p : Fin N → ℝ} (hf : IsConstrainedFeasible N σSq pMax R activeCount p) :
    optConstrainedPower N p0 pSleep γ σSq alpha pMax R ≤
      avgConsPowerConstSleep N p0 pSleep γ alpha activeCount p := by
  refine csInf_le ⟨min (min p0 pSleep) 0, fun v ⟨k, q, hq, hv⟩ ↦ ?_⟩ ⟨activeCount, p, hf, rfl⟩
  rw [hv, avgConsPowerConstSleep_def]
  have hld : 0 ≤ loadDepPower N γ alpha q := loadDepPower_def N γ alpha q ▸ mul_nonneg
    (div_nonneg hγ (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (hq.2.1 n) alpha)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [hld]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    linarith [min_le_left (min p0 pSleep) 0,
      mul_le_mul_of_nonneg_left (min_le_left p0 pSleep) (div_nonneg (Nat.cast_nonneg k) hNpos.le),
      mul_le_mul_of_nonneg_left (min_le_right p0 pSleep)
        (div_nonneg (Nat.cast_nonneg (N - k)) hNpos.le),
      show ((k : ℝ) / N + ((N - k : ℕ) : ℝ) / N) * min p0 pSleep = min p0 pSleep by
        rw [Nat.cast_sub hq.1]; field_simp [hNpos.ne']; ring]

/-- Lower bound on `optConstrainedPower` from any universal lower bound on feasible points. -/
theorem le_optConstrainedPower {N : ℕ} {p0 pSleep γ σSq alpha pMax R b : ℝ}
    (hne : ∃ k p, IsConstrainedFeasible N σSq pMax R k p)
    (hb : ∀ k p, IsConstrainedFeasible N σSq pMax R k p →
      b ≤ avgConsPowerConstSleep N p0 pSleep γ alpha k p) :
    b ≤ optConstrainedPower N p0 pSleep γ σSq alpha pMax R :=
  hne.elim fun _ ⟨_, hf⟩ ↦ le_csInf ⟨_, _, _, hf, rfl⟩ fun _ ⟨_, _, hq, h⟩ ↦ h ▸ hb _ _ hq

/-! ### Universal Lower Bounds (Direct Proof Without `prop:optimal`) -/

private lemma card_filter_lt_eq {N activeCount : ℕ} (hle : activeCount ≤ N) :
    (Finset.univ.filter fun n : Fin N ↦ n.1 < activeCount).card = activeCount := by
  let e : {n : Fin N // n.1 < activeCount} ≃ Fin activeCount :=
    ⟨fun n ↦ ⟨n.1.1, n.2⟩, fun i ↦ ⟨⟨i.1, i.2.trans_le hle⟩, i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_coe]; simpa using Fintype.card_congr e

/-- Decomposition of `avgConsPowerConstSleep` over active slots `n < activeCount`. -/
theorem avgConsPowerConstSleep_eq_pSleep_add_sum_lt {N activeCount : ℕ} (hN : 0 < N)
    (hle : activeCount ≤ N) {p0 pSleep γ alpha : ℝ} (hα0 : 0 < alpha) {p : Fin N → ℝ}
    (hzero : ∀ n : Fin N, activeCount ≤ n.1 → p n = 0) :
    avgConsPowerConstSleep N p0 pSleep γ alpha activeCount p =
      pSleep + (∑ n : Fin N with n.1 < activeCount, (p0 - pSleep + γ * (p n) ^ alpha)) / N := by
  rw [avgConsPowerConstSleep_def, loadDepPower_def, sum_rpow_eq_sum_lt hα0 hzero,
    Finset.sum_add_distrib, Finset.sum_const, card_filter_lt_eq hle, nsmul_eq_mul,
    ← Finset.mul_sum, Nat.cast_sub hle]; field_simp [(Nat.cast_pos.mpr hN).ne']; ring

/-- Evaluation of `avgConsPowerConstSleep` for uniform power `q` on `activeCount ≤ N` slots. -/
theorem avgConsPowerConstSleep_uniform {N activeCount : ℕ} (hN : 0 < N) (hle : activeCount ≤ N)
    {p0 pSleep γ alpha q : ℝ} (hα0 : 0 < alpha) :
    avgConsPowerConstSleep N p0 pSleep γ alpha activeCount
        (fun n : Fin N ↦ if n.1 < activeCount then q else 0) =
      pSleep + (activeCount : ℝ) / N * (p0 - pSleep + γ * q ^ alpha) := by
  rw [avgConsPowerConstSleep_eq_pSleep_add_sum_lt hN hle hα0
    fun n hn ↦ by split_ifs <;> [omega; rfl]]
  have hcongr : ∀ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.1 < activeCount),
      p0 - pSleep + γ * (if n.1 < activeCount then q else 0) ^ alpha =
        p0 - pSleep + γ * q ^ alpha := fun n hn ↦ by simp [(Finset.mem_filter.mp hn).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_filter_lt_eq hle, nsmul_eq_mul]; ring

private lemma p0_sub_add_rpow_eq_slotRate {p0 pSleep γ σSq alpha q : ℝ}
    (hσ : 0 < σSq) (hq : 0 ≤ q) :
    p0 - pSleep + γ * σSq ^ alpha * (2 ^ slotRate σSq q - 1) ^ alpha =
      p0 - pSleep + γ * q ^ alpha := by
  conv_rhs => rw [(slotRate_eq_iff hσ hq).mp rfl]
  rw [Real.mul_rpow (sub_nonneg.mpr (Real.one_le_rpow one_le_two (slotRate_nonneg hσ hq))) hσ.le]
  ring

/-- Universal linear-regime lower bound (`theor:main_SU_result`), proved directly slot-by-slot. -/
theorem linear_lower_bound_of_feasible {N activeCount : ℕ} (hN : 0 < N)
    {p0 pSleep γ σSq alpha pMax R : ℝ} (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq)
    (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R)
    (hRMax : R ≤ maxSlotRate σSq pMax) {p : Fin N → ℝ}
    (hf : IsConstrainedFeasible N σSq pMax R activeCount p) :
    pSleep + R * rateCostFn p0 pSleep γ σSq alpha (tildeRate p0 pSleep γ σSq alpha pMax) ≤
      avgConsPowerConstSleep N p0 pSleep γ alpha activeCount p := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [avgConsPowerConstSleep_eq_pSleep_add_sum_lt hN hf.1 hα0 hf.2.2.2.1]
  rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · simp only [zero_mul, add_zero, le_add_iff_nonneg_right]
    exact div_nonneg (Finset.sum_nonneg fun n _ ↦ add_nonneg (sub_nonneg.mpr hpSleep)
      (mul_nonneg hγ (Real.rpow_nonneg (hf.2.1 n) alpha))) hNpos.le
  · have hpMax_pos : 0 < pMax := lt_of_le_of_ne hpMax fun h ↦ by
      rw [← h, maxSlotRate_zero] at hRMax; linarith
    have hrate_sum : (∑ n : Fin N with n.1 < activeCount, slotRate σSq (p n)) / N = R :=
      (avgRate_eq_sum_lt hf.2.2.2.1).symm.trans hf.2.2.2.2
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · rcases eq_or_lt_of_le hpSleep with rfl | hp_lt
      · simp [rateCostFn_def]
      · rw [tildeRate_of_zero_lt hp_lt, rateCostFn_def, zero_mul, zero_mul, add_zero]
        have hrate_le : (N : ℝ) * R ≤ (activeCount : ℝ) * maxSlotRate σSq pMax := by
          rw [mul_comm (N : ℝ) R, ← (div_eq_iff hNpos.ne').mp hrate_sum, maxSlotRate_def]
          exact (Finset.sum_le_sum fun n _ ↦ (slotRate_strictMonoOn hσ).monotoneOn (hf.2.1 n)
            hpMax (hf.2.2.1 n)).trans_eq (by simp [card_filter_lt_eq hf.1])
        have h1 := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ (maxSlotRate_pos hσ hpMax_pos)).mpr hrate_le) (sub_nonneg.mpr hpSleep)
        simp only [zero_mul, add_zero, Finset.sum_const, card_filter_lt_eq hf.1, nsmul_eq_mul,
          add_le_add_iff_left, le_div_iff₀ hNpos]
        linarith [show R * ((p0 - pSleep) / maxSlotRate σSq pMax) * N =
          (N : ℝ) * R / maxSlotRate σSq pMax * (p0 - pSleep) by ring]
    · by_cases hcase : alpha < 1 ∨ pSleep < p0
      · rw [add_le_add_iff_left, ← hrate_sum, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hNpos.le
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun n _ ↦ ?_
        rcases eq_or_lt_of_le (hf.2.1 n) with h0 | hp
        · rw [← h0, slotRate_zero, zero_mul, Real.zero_rpow hα0.ne', mul_zero, add_zero]
          exact sub_nonneg.mpr hpSleep
        · have hrn := slotRate_pos hσ hp
          refine (mul_le_mul_of_nonneg_left (rateCostFn_tildeRate_le hpSleep hγ_pos hσ hα0 hα1
            hcase hrn (maxSlotRate_def σSq pMax ▸ (slotRate_strictMonoOn hσ).monotoneOn
              (hf.2.1 n) hpMax (hf.2.2.1 n))) hrn.le).trans_eq ?_
          rw [rateCostFn_def, mul_div_cancel₀ _ hrn.ne',
            p0_sub_add_rpow_eq_slotRate hσ (hf.2.1 n)]
      · push Not at hcase
        obtain rfl := le_antisymm hα1 hcase.1; obtain rfl := le_antisymm hcase.2 hpSleep
        rw [tildeRate_eq_zero_of_eq_one p0 hγ_pos hσ hpMax, rateCostFn_def, div_zero, mul_zero,
          add_zero]; simp only [sub_self, zero_add, Real.rpow_one, le_add_iff_nonneg_right]
        exact div_nonneg (Finset.sum_nonneg fun n _ ↦ mul_nonneg hγ_pos.le (hf.2.1 n)) hNpos.le

private lemma differentiableAt_rateCostFn {p0 pSleep γ σSq alpha x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (rateCostFn p0 pSleep γ σSq alpha) x :=
  (((differentiableAt_const (p0 - pSleep)).fun_add
    ((differentiableAt_const (γ * σSq ^ alpha)).fun_mul
      ((((differentiableAt_const (2 : ℝ)).rpow (hasDerivAt_id' x).differentiableAt
        (by norm_num)).sub_const 1).rpow_const (p := alpha)
        (Or.inl (sub_pos.mpr (Real.one_lt_rpow one_lt_two hx)).ne')))).fun_div
    (hasDerivAt_id' x).differentiableAt hx.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by rw [rateCostFn_def])

/-- Universal exponential-regime lower bound (`tildeRate < R ≤ maxSlotRate`) via convexity. -/
theorem exp_lower_bound_of_feasible {N activeCount : ℕ} (hN : 0 < N)
    {p0 pSleep γ σSq alpha pMax R : ℝ} (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq)
    (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hR_gt : tildeRate p0 pSleep γ σSq alpha pMax < R) (hRMax : R ≤ maxSlotRate σSq pMax)
    {p : Fin N → ℝ} (hf : IsConstrainedFeasible N σSq pMax R activeCount p) :
    p0 + γ * σSq ^ alpha * (2 ^ R - 1) ^ alpha ≤
      avgConsPowerConstSleep N p0 pSleep γ alpha activeCount p := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · by_cases hp_lt : pSleep < p0
    · rw [tildeRate_of_zero_lt hp_lt] at hR_gt; linarith
    · rw [avgConsPowerConstSleep_eq_pSleep_add_sum_lt hN hf.1 hα0 hf.2.2.2.1,
        le_antisymm (not_lt.mp hp_lt) hpSleep]; simp
  · rw [tildeRate_of_pos _ _ hγ_pos] at hR_gt
    have hRa_lt_R := (min_lt_iff.mp hR_gt).resolve_right (not_lt.mpr hRMax)
    have hRpos : 0 < R := lt_of_le_of_lt (charRate_nonneg ..) hRa_lt_R
    set f := rateCostFn p0 pSleep γ σSq alpha; set s := deriv f R
    have hf_conv : ConvexOn ℝ (Ioi 0) f := rateCostFn_convexOn hpSleep hγ_pos.le hσ hα0 hα1
    have hf_diff : DifferentiableAt ℝ f R := differentiableAt_rateCostFn hRpos
    have hs_nn : 0 ≤ s := by
      let rMid := (charRate p0 pSleep γ σSq alpha + R) / 2
      have hchar_lt : charRate p0 pSleep γ σSq alpha < rMid := by dsimp [rMid]; linarith
      have hrMid_pos : 0 < rMid := (charRate_nonneg ..).trans_lt hchar_lt
      have hrMid_lt : rMid < R := by dsimp [rMid]; linarith
      have hf_mid : f rMid ≤ f R := by
        by_cases hcase : alpha < 1 ∨ pSleep < p0
        · exact (rateCostFn_strictMonoOn_Ici_charRate hpSleep hγ_pos hσ hα0 hα1 hcase).monotoneOn
            hchar_lt.le (hchar_lt.le.trans hrMid_lt.le) hrMid_lt.le
        · push Not at hcase; rw [show f = rateCostFn p0 p0 γ σSq 1 by
            simp [f, le_antisymm hcase.2 hpSleep, le_antisymm hα1 hcase.1]]
          exact (rateCostFn_strictMonoOn_of_eq_one p0 hγ_pos hσ).monotoneOn
            hrMid_pos hRpos hrMid_lt.le
      exact le_trans (div_nonneg (sub_nonneg.mpr hf_mid) (sub_pos.mpr hrMid_lt).le)
        (by simpa [slope_def_field] using hf_conv.slope_le_deriv hrMid_pos hRpos hrMid_lt hf_diff)
    let c : ℝ → ℝ := fun r ↦
      if r = 0 then 0 else p0 - pSleep + γ * σSq ^ alpha * (2 ^ r - 1) ^ alpha
    have hcn : ∀ {r : ℝ}, 0 < r → c r = r * f r := fun hr ↦ by
      dsimp [c, f]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr.ne', rateCostFn_def,
        mul_div_cancel₀ _ hr.ne']
    have hc_tan : ∀ {r : ℝ}, 0 ≤ r → c R + (f R + R * s) * (r - R) ≤ c r := fun {r} hr ↦ by
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · rw [show c 0 = 0 by simp [c], hcn hRpos]; nlinarith [mul_nonneg hs_nn (sq_nonneg R)]
      · have htan : s * (r - R) ≤ f r - f R := by
          rcases lt_trichotomy r R with hlt | rfl | hgt
          · linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp (by
              simpa [slope_def_field] using hf_conv.slope_le_deriv hr_pos hRpos hlt hf_diff)]
          · simp
          · exact (le_div_iff₀ (sub_pos.mpr hgt)).mp (by
              simpa [slope_def_field] using hf_conv.deriv_le_slope hRpos hr_pos hgt hf_diff)
        rw [hcn hr_pos, hcn hRpos]
        nlinarith [mul_le_mul_of_nonneg_left htan hr_pos.le, mul_nonneg hs_nn (sq_nonneg (r - R))]
    have hslot_le : ∀ n : Fin N, c (slotRate σSq (p n)) ≤
        if n.1 < activeCount then p0 - pSleep + γ * (p n) ^ alpha else 0 := fun n ↦ by
      split_ifs with hlt
      · rcases eq_or_lt_of_le (hf.2.1 n) with h0 | hp
        · rw [← h0, slotRate_zero]; simp [c]
          linarith [sub_nonneg.mpr hpSleep, mul_nonneg hγ_pos.le (Real.rpow_nonneg le_rfl alpha)]
        · dsimp [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (slotRate_pos hσ hp).ne',
            p0_sub_add_rpow_eq_slotRate hσ (hf.2.1 n)]
      · rw [hf.2.2.2.1 n (not_lt.mp hlt), slotRate_zero]; simp [c]
    have h1 : (N : ℝ) * c R ≤ ∑ n : Fin N, c (slotRate σSq (p n)) := by
      have hsum_r : ∑ n : Fin N, slotRate σSq (p n) = (N : ℝ) * R := by
        rw [← hf.2.2.2.2, avgRate_def]; field_simp [hNpos.ne']
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_r] using
        Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hc_tan (slotRate_nonneg hσ (hf.2.1 n))
    have h2 := (Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hslot_le n).trans_eq
      (Finset.sum_filter _ _).symm
    have hdiv : c R ≤
        (∑ n : Fin N with n.1 < activeCount, (p0 - pSleep + γ * (p n) ^ alpha)) / N :=
      (le_div_iff₀ hNpos).mpr (by linarith [h1, h2])
    dsimp [c] at hdiv; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hRpos.ne'] at hdiv
    rw [avgConsPowerConstSleep_eq_pSleep_add_sum_lt hN hf.1 hα0 hf.2.2.2.1]; linarith

/-! ### Exact-Feasible and Rounded Linear-Regime Constructions (`theor:main_SU_result`) -/

/-- Nearest-integer rounding operator `⌊x + 1/2⌋₊` on non-negative reals (`\round{x}`). -/
@[nolint defsWithUnderscore]
def roundNat (x : ℝ) : ℕ := ⌊x + 1 / 2⌋₊

/-- Definitional unfolding of `roundNat`. -/
theorem roundNat_def (x : ℝ) : roundNat x = ⌊x + 1 / 2⌋₊ := by rfl

/-- `roundNat 0 = 0`. -/
@[simp] theorem roundNat_zero : roundNat 0 = 0 := by
  rw [roundNat_def, zero_add]; exact Nat.floor_eq_zero.mpr (by norm_num)

/-- Rounding error bound `|roundNat x - x| ≤ 1 / 2` for `x ≥ 0`. -/
theorem abs_roundNat_sub_le {x : ℝ} (hx : 0 ≤ x) : |(roundNat x : ℝ) - x| ≤ 1 / 2 := by
  rw [roundNat_def, abs_le]; exact ⟨by linarith [Nat.lt_floor_add_one (x + 1 / 2)],
    by linarith [Nat.floor_le (by linarith : 0 ≤ x + 1 / 2)]⟩

/-- Monotonicity bound `x ≤ N → roundNat x ≤ N`. -/
theorem roundNat_le_of_le {x : ℝ} {N : ℕ} (hx : x ≤ N) : roundNat x ≤ N := by
  rw [roundNat_def]; rcases lt_or_ge (x + 1 / 2) 0 with hneg | hnn
  · rw [Nat.floor_of_nonpos hneg.le]; exact Nat.zero_le N
  · exact Nat.le_of_lt_succ ((Nat.floor_lt hnn).mpr (by push_cast; linarith))

/-- Exact-feasible active slot count `⌈N R / R_tilde⌉₊` (or `0` when `R = 0`). -/
@[nolint defsWithUnderscore]
def linearFeasCount (N : ℕ) (p0 pSleep γ σSq alpha pMax R : ℝ) : ℕ :=
  if R = 0 then 0 else ⌈(N : ℝ) * R / tildeRate p0 pSleep γ σSq alpha pMax⌉₊

/-- Exact-feasible uniform slot power allocation for `linearFeasCount`. -/
@[nolint defsWithUnderscore]
def linearFeasAlloc (N : ℕ) (p0 pSleep γ σSq alpha pMax R : ℝ) : Fin N → ℝ := fun n ↦
  let k := linearFeasCount N p0 pSleep γ σSq alpha pMax R
  if n.1 < k then (if R = 0 then 0 else (2 ^ ((N : ℝ) * R / k) - 1) * σSq) else 0

private lemma linearFeas_props {N : ℕ} (hN : 0 < N) {p0 pSleep γ σSq alpha pMax R : ℝ}
    (hRpos : 0 < R) (hR_le : R ≤ tildeRate p0 pSleep γ σSq alpha pMax) :
    let rTilde := tildeRate p0 pSleep γ σSq alpha pMax
    let k := linearFeasCount N p0 pSleep γ σSq alpha pMax R
    let rSlot := (N : ℝ) * R / k
    k = ⌈(N : ℝ) * R / rTilde⌉₊ ∧ 0 < k ∧ k ≤ N ∧ 0 < rSlot ∧ rSlot ≤ rTilde ∧
      linearFeasAlloc N p0 pSleep γ σSq alpha pMax R =
        fun n : Fin N ↦ if n.1 < k then (2 ^ rSlot - 1) * σSq else 0 := by
  intro rTilde k rSlot; have hrT_pos : 0 < rTilde := lt_of_lt_of_le hRpos hR_le
  have hk_eq : k = ⌈(N : ℝ) * R / rTilde⌉₊ := ite_eq_right_iff.mpr fun h ↦ absurd h hRpos.ne'
  have hk_pos : 0 < k := by rw [hk_eq, Nat.ceil_pos]; positivity
  refine ⟨hk_eq, hk_pos, hk_eq ▸ Nat.ceil_le.mpr
      ((div_le_iff₀ hrT_pos).mpr (mul_le_mul_of_nonneg_left hR_le (Nat.cast_nonneg N))),
    by positivity, (div_le_iff₀ (Nat.cast_pos.mpr hk_pos)).mpr (by
      rw [mul_comm rTilde]; exact (div_le_iff₀ hrT_pos).mp (hk_eq ▸ Nat.le_ceil _)),
    by ext n; simp [linearFeasAlloc, k, rSlot, hRpos.ne']⟩

/-- Exact peak-constrained feasibility of `(linearFeasCount, linearFeasAlloc)` (`R ≤ R_tilde`). -/
theorem linearFeasAlloc_feasible {N : ℕ} (hN : 0 < N) {p0 pSleep γ σSq alpha pMax R : ℝ}
    (hσ : 0 < σSq) (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R)
    (hR_le : R ≤ tildeRate p0 pSleep γ σSq alpha pMax) :
    IsConstrainedFeasible N σSq pMax R (linearFeasCount N p0 pSleep γ σSq alpha pMax R)
      (linearFeasAlloc N p0 pSleep γ σSq alpha pMax R) := by
  rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · simp [IsConstrainedFeasible, linearFeasCount, linearFeasAlloc, hpMax, avgRate_def]
  · obtain ⟨_, hk_pos, hk_le, hrSlot_pos, hrSlot_le, halloc⟩ := linearFeas_props hN hRpos hR_le
    set k := linearFeasCount N p0 pSleep γ σSq alpha pMax R; set rSlot := (N : ℝ) * R / k
    have hq_nn := mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow one_le_two hrSlot_pos.le)) hσ.le
    rw [halloc]; refine ⟨hk_le, fun _ ↦ by dsimp only; split_ifs <;> [exact hq_nn; exact le_rfl],
      fun _ ↦ by dsimp only; split_ifs <;>
        [exact (le_maxSlotRate_iff hσ hpMax).mp (hrSlot_le.trans (tildeRate_le_maxSlotRate ..));
          exact hpMax],
      fun _ hn ↦ by dsimp only; split_ifs with hlt <;> [omega; rfl], ?_⟩
    rw [avgRate_uniform hk_le, (slotRate_eq_iff hσ hq_nn).mpr rfl]
    dsimp [rSlot]; field_simp [(Nat.cast_pos.mpr hN).ne', (Nat.cast_pos.mpr hk_pos).ne']

/-- Asymptotic `O(1 / N)` gap of `(linearFeasCount, linearFeasAlloc)` from the linear target. -/
theorem linearFeasAlloc_gap_isBigO {p0 pSleep γ σSq alpha pMax R : ℝ}
    (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R) (hR_le : R ≤ tildeRate p0 pSleep γ σSq alpha pMax) :
    (fun N : ℕ ↦ avgConsPowerConstSleep N p0 pSleep γ alpha
        (linearFeasCount N p0 pSleep γ σSq alpha pMax R)
        (linearFeasAlloc N p0 pSleep γ σSq alpha pMax R) -
      (pSleep + R * (p0 - pSleep + γ * (tildePower p0 pSleep γ σSq alpha pMax) ^ alpha) /
        tildeRate p0 pSleep γ σSq alpha pMax)) =O[atTop] fun N : ℕ ↦ (1 : ℝ) / N := by
  rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · exact IsBigO.of_bound 0 (Eventually.mono (eventually_ge_atTop 1) fun N hN ↦ by
      rw [show linearFeasCount N p0 pSleep γ σSq alpha pMax 0 = 0 by simp [linearFeasCount],
        avgConsPowerConstSleep_eq_pSleep_add_sum_lt hN (Nat.zero_le N) hα0
          fun _ _ ↦ by simp [linearFeasAlloc, linearFeasCount]]; simp)
  · set rTilde := tildeRate p0 pSleep γ σSq alpha pMax; set g := rateCostFn p0 pSleep γ σSq alpha
    have hrT_pos : 0 < rTilde := lt_of_lt_of_le hRpos hR_le
    have hg_anti : AntitoneOn g (Ioc 0 rTilde) := fun x hx y hy hxy ↦ by
      rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · simpa [g, rateCostFn_def] using
          div_le_div_of_nonneg_left (sub_nonneg.mpr hpSleep) hx.1 hxy
      · exact (rateCostFn_strictAntiOn_Ioc_charRate hpSleep hγ_pos hσ hα0 hα1).antitoneOn
          ⟨hx.1, hx.2.trans (tildeRate_le_charRate _ _ hγ_pos ..)⟩
          ⟨hy.1, hy.2.trans (tildeRate_le_charRate _ _ hγ_pos ..)⟩ hxy
    set M := (g (rTilde / 2) - g rTilde) / (rTilde / 2)
    have hM_nn : 0 ≤ M := div_nonneg (sub_nonneg.mpr (hg_anti
      ⟨half_pos hrT_pos, half_le_self hrT_pos.le⟩ ⟨hrT_pos, le_rfl⟩ (half_le_self hrT_pos.le)))
      (half_pos hrT_pos).le
    refine IsBigO.of_bound (M * rTilde ^ 2) ?_
    filter_upwards [eventually_ge_atTop (max 1 ⌈2 * rTilde / R⌉₊)] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    obtain ⟨hk_eq, hk_pos, hk_le, hrSlot_pos, hrSlot_le, halloc_eq⟩ :=
      linearFeas_props hN1 hRpos hR_le
    set k := linearFeasCount N p0 pSleep γ σSq alpha pMax R; set rSlot := (N : ℝ) * R / k
    have hkpos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hceil_lt : (k : ℝ) < (N : ℝ) * R / rTilde + 1 :=
      hk_eq ▸ Nat.ceil_lt_add_one (by positivity)
    have hrSlot_ge_half : rTilde / 2 ≤ rSlot := (div_le_div_iff₀ zero_lt_two hkpos_r).mpr (by
      have hNR := (le_div_iff₀ hrT_pos).mpr ((div_le_iff₀ hRpos).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN))))
      nlinarith [hceil_lt, hNR,
        show (N : ℝ) * R / rTilde * rTilde = (N : ℝ) * R by field_simp [hrT_pos.ne']])
    have havg_eq : avgConsPowerConstSleep N p0 pSleep γ alpha k
        (linearFeasAlloc N p0 pSleep γ σSq alpha pMax R) = pSleep + R * g rSlot := by
      rw [halloc_eq, avgConsPowerConstSleep_uniform hN1 hk_le hα0,
        Real.mul_rpow (sub_nonneg.mpr (Real.one_le_rpow one_le_two hrSlot_pos.le)) hσ.le]
      dsimp [g, rSlot]; rw [rateCostFn_def]; field_simp [hNpos.ne', hkpos_r.ne', hRpos.ne']
    rw [havg_eq, show pSleep + R * (p0 - pSleep + γ *
          (tildePower p0 pSleep γ σSq alpha pMax) ^ alpha) / rTilde = pSleep + R * g rTilde by
        dsimp [g, rTilde]; rw [rateCostFn_tildeRate_eq hσ hpMax hrT_pos]; ring,
      show pSleep + R * g rSlot - (pSleep + R * g rTilde) = R * (g rSlot - g rTilde) by ring]
    have hdiff_ub : g rSlot - g rTilde ≤ M * (rTilde - rSlot) := by
      rcases eq_or_lt_of_le hrSlot_le with heq | hlt
      · rw [heq, sub_self, sub_self, mul_zero]
      · have h2 := (rateCostFn_convexOn hpSleep hγ hσ hα0 hα1).secant_mono hrT_pos
          (half_pos hrT_pos) hrSlot_pos (half_lt_self hrT_pos).ne hlt.ne hrSlot_ge_half
        rw [show rTilde / 2 - rTilde = -(rTilde / 2) by ring, div_neg,
          show rSlot - rTilde = -(rTilde - rSlot) by ring, div_neg, neg_le_neg_iff] at h2
        exact (div_le_iff₀ (sub_pos.mpr hlt)).mp h2
    have hgap_r : rTilde - rSlot ≤ rTilde ^ 2 / ((N : ℝ) * R) := by
      rw [show rTilde - rSlot = rTilde * ((k : ℝ) - (N : ℝ) * R / rTilde) / k by
        dsimp [rSlot]; field_simp [hrT_pos.ne', hkpos_r.ne']]
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (by linarith : (k : ℝ) - (N : ℝ) * R / rTilde ≤ 1) hrT_pos.le)
        (by positivity) (hk_eq ▸ Nat.le_ceil _)).trans_eq ?_
      rw [mul_one, div_div_eq_mul_div, sq]
    rw [Real.norm_of_nonneg (mul_nonneg hRpos.le
        (sub_nonneg.mpr (hg_anti ⟨hrSlot_pos, hrSlot_le⟩ ⟨hrT_pos, le_rfl⟩ hrSlot_le))),
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hdiff_ub.trans (mul_le_mul_of_nonneg_left hgap_r hM_nn))
      hRpos.le).trans_eq (by field_simp [hRpos.ne', hNpos.ne'])

/-- Asymptotic optimality of `optConstrainedPower` in `0 ≤ R ≤ tildeRate` (`O(1/N)`). -/
theorem optConstrainedPower_linear_isBigO {p0 pSleep γ σSq alpha pMax R : ℝ}
    (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R) (hR_le : R ≤ tildeRate p0 pSleep γ σSq alpha pMax) :
    (fun N : ℕ ↦ optConstrainedPower N p0 pSleep γ σSq alpha pMax R -
      (pSleep + R * (p0 - pSleep + γ * (tildePower p0 pSleep γ σSq alpha pMax) ^ alpha) /
        tildeRate p0 pSleep γ σSq alpha pMax)) =O[atTop] fun N : ℕ ↦ (1 : ℝ) / N := by
  obtain ⟨C, hC⟩ := (linearFeasAlloc_gap_isBigO hpSleep hγ hσ hα0 hα1 hpMax hR0 hR_le).bound
  refine IsBigO.of_bound C ?_; filter_upwards [hC, eventually_ge_atTop 1] with N hCN hN
  have hRMax : R ≤ maxSlotRate σSq pMax := hR_le.trans (tildeRate_le_maxSlotRate ..)
  have hL_le : pSleep + R * (p0 - pSleep + γ * (tildePower p0 pSleep γ σSq alpha pMax) ^ alpha) /
      tildeRate p0 pSleep γ σSq alpha pMax ≤
        optConstrainedPower N p0 pSleep γ σSq alpha pMax R := by
    refine le_optConstrainedPower ((isConstrainedFeasible_iff_rate_mem_Icc hN hσ hpMax).mpr
      ⟨hR0, hRMax⟩) fun _ _ hf ↦ ?_
    have hlb := linear_lower_bound_of_feasible hN hpSleep hγ hσ hα0 hα1 hpMax hR0 hRMax hf
    rcases eq_or_lt_of_le hR0 with rfl | hRpos
    · simpa using hlb
    · rwa [rateCostFn_tildeRate_eq hσ hpMax (lt_of_lt_of_le hRpos hR_le), ← mul_div_assoc] at hlb
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hL_le)]
  exact (le_trans (sub_le_sub_right (optConstrainedPower_le hγ
    (linearFeasAlloc_feasible hN hσ hpMax hR0 hR_le)) _) (le_abs_self _)).trans hCN

/-- Rounded active slot count `roundNat (N R / R_tilde)` (`theor:main_SU_result` literal). -/
@[nolint defsWithUnderscore]
def linearRoundCount (N : ℕ) (p0 pSleep γ σSq alpha pMax R : ℝ) : ℕ :=
  roundNat ((N : ℝ) * R / tildeRate p0 pSleep γ σSq alpha pMax)

/-- Rounded power allocation (`P_tilde` on the first `linearRoundCount` slots, `0` otherwise). -/
@[nolint defsWithUnderscore]
def linearRoundAlloc (N : ℕ) (p0 pSleep γ σSq alpha pMax R : ℝ) : Fin N → ℝ :=
  let k := linearRoundCount N p0 pSleep γ σSq alpha pMax R
  fun n ↦ if n.1 < k then tildePower p0 pSleep γ σSq alpha pMax else 0

/-- Slot-count bound `linearRoundCount ≤ N` for `0 ≤ R ≤ tildeRate`. -/
theorem linearRoundCount_le (N : ℕ) {p0 pSleep γ σSq alpha pMax R : ℝ}
    (hR0 : 0 ≤ R) (hR_le : R ≤ tildeRate p0 pSleep γ σSq alpha pMax) :
    linearRoundCount N p0 pSleep γ σSq alpha pMax R ≤ N := by
  dsimp [linearRoundCount]; rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · simp
  · exact roundNat_le_of_le ((div_le_iff₀ (lt_of_lt_of_le hRpos hR_le)).mpr
      (mul_le_mul_of_nonneg_left hR_le (Nat.cast_nonneg N)))

/-- Power bounds `0 ≤ linearRoundAlloc n ≤ pMax` and inactive zeroing. -/
theorem linearRoundAlloc_bounds (N : ℕ) {p0 pSleep γ σSq alpha pMax R : ℝ}
    (hσ : 0 < σSq) (hpMax : 0 ≤ pMax) :
    (∀ n, 0 ≤ linearRoundAlloc N p0 pSleep γ σSq alpha pMax R n) ∧
    (∀ n, linearRoundAlloc N p0 pSleep γ σSq alpha pMax R n ≤ pMax) ∧
    (∀ n, linearRoundCount N p0 pSleep γ σSq alpha pMax R ≤ n.1 →
      linearRoundAlloc N p0 pSleep γ σSq alpha pMax R n = 0) :=
  ⟨fun _ ↦ by dsimp [linearRoundAlloc]; split_ifs <;>
      [exact tildePower_nonneg _ _ _ hσ.le hpMax _; exact le_rfl],
    fun _ ↦ by dsimp [linearRoundAlloc]; split_ifs <;> [exact tildePower_le_pMax ..; exact hpMax],
    fun _ hn ↦ by dsimp [linearRoundAlloc]; split_ifs with hlt <;> [omega; rfl]⟩

private lemma roundRatio_isBigO {p0 pSleep γ σSq alpha pMax R : ℝ}
    (hR0 : 0 ≤ R) (hR_le : R ≤ tildeRate p0 pSleep γ σSq alpha pMax) :
    (fun N ↦ (linearRoundCount N p0 pSleep γ σSq alpha pMax R : ℝ) / N -
      R / tildeRate p0 pSleep γ σSq alpha pMax) =O[atTop] fun N : ℕ ↦ (1 : ℝ) / N := by
  rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · exact IsBigO.of_bound 0 (Eventually.of_forall fun _ ↦ by simp [linearRoundCount])
  · have hrT := lt_of_lt_of_le hRpos hR_le
    refine IsBigO.of_bound (1 / 2) (Eventually.mono (eventually_ge_atTop 1) fun N hN ↦ ?_)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    set x := (N : ℝ) * R / tildeRate p0 pSleep γ σSq alpha pMax
    rw [linearRoundCount, show (roundNat x : ℝ) / N - R / tildeRate p0 pSleep γ σSq alpha pMax =
        ((roundNat x : ℝ) - x) / N by dsimp [x]; field_simp [hNpos.ne', hrT.ne'],
      Real.norm_eq_abs, abs_div, abs_of_pos hNpos, Real.norm_of_nonneg (by positivity),
      div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (abs_roundNat_sub_le (by positivity)) (by positivity)

/-- Asymptotic rate feasibility of `linearRoundAlloc`: `avgRate - R = O(1 / N)`. -/
theorem linearRoundAlloc_rate_isBigO {p0 pSleep γ σSq alpha pMax R : ℝ} (hσ : 0 < σSq)
    (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R) (hR_le : R ≤ tildeRate p0 pSleep γ σSq alpha pMax) :
    (fun N ↦ avgRate N σSq (linearRoundAlloc N p0 pSleep γ σSq alpha pMax R) - R) =O[atTop]
      fun N : ℕ ↦ (1 : ℝ) / N := by
  rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · exact IsBigO.of_bound 0 (Eventually.of_forall fun _ ↦ by
      simp [linearRoundAlloc, linearRoundCount, avgRate_def])
  · have hrT := lt_of_lt_of_le hRpos hR_le; set rT := tildeRate p0 pSleep γ σSq alpha pMax
    refine ((roundRatio_isBigO hR0 hR_le).const_mul_left rT).congr'
      (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp [linearRoundAlloc, rT]; rw [avgRate_uniform (linearRoundCount_le N hR0 hR_le),
      slotRate_tildePower _ _ _ hσ hpMax, mul_sub, mul_div_cancel₀ _ hrT.ne']; ring

/-- Asymptotic power evaluation of `(linearRoundCount, linearRoundAlloc)` in `O(1 / N)`. -/
theorem linearRoundAlloc_power_isBigO {p0 pSleep γ σSq alpha pMax R : ℝ}
    (hα0 : 0 < alpha) (hR0 : 0 ≤ R) (hR_le : R ≤ tildeRate p0 pSleep γ σSq alpha pMax) :
    (fun N ↦ avgConsPowerConstSleep N p0 pSleep γ alpha
        (linearRoundCount N p0 pSleep γ σSq alpha pMax R)
        (linearRoundAlloc N p0 pSleep γ σSq alpha pMax R) -
      (pSleep + R * (p0 - pSleep + γ * (tildePower p0 pSleep γ σSq alpha pMax) ^ alpha) /
        tildeRate p0 pSleep γ σSq alpha pMax)) =O[atTop] fun N : ℕ ↦ (1 : ℝ) / N :=
  ((roundRatio_isBigO hR0 hR_le).const_mul_left
      (p0 - pSleep + γ * (tildePower p0 pSleep γ σSq alpha pMax) ^ alpha)).congr'
    (Eventually.mono (eventually_ge_atTop 1) fun N hN ↦ by
      dsimp [linearRoundAlloc]
      rw [avgConsPowerConstSleep_uniform hN (linearRoundCount_le N hR0 hR_le) hα0]; ring)
    (Eventually.of_forall fun _ ↦ rfl)

/-- **Theorem (`theor:main_SU_result`, exponential regime)**: Uniform transmission optimality. -/
theorem theor_main_SU_result_exp {N : ℕ} (hN : 0 < N) {p0 pSleep γ σSq alpha pMax R : ℝ}
    (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hpMax : 0 ≤ pMax) (hR_gt : tildeRate p0 pSleep γ σSq alpha pMax < R)
    (hRMax : R ≤ maxSlotRate σSq pMax) :
    let pStar : Fin N → ℝ := fun _ ↦ (2 ^ R - 1) * σSq
    IsConstrainedFeasible N σSq pMax R N pStar ∧
      avgConsPowerConstSleep N p0 pSleep γ alpha N pStar =
        p0 + γ * σSq ^ alpha * (2 ^ R - 1) ^ alpha ∧
      optConstrainedPower N p0 pSleep γ σSq alpha pMax R =
        p0 + γ * σSq ^ alpha * (2 ^ R - 1) ^ alpha := by
  intro pStar; have hR0 : 0 ≤ R := le_trans (tildeRate_nonneg _ _ _ hσ hpMax _) hR_gt.le
  have hfeas := uniform_feasible hN hσ hpMax hR0 hRMax
  have heval : avgConsPowerConstSleep N p0 pSleep γ alpha N pStar =
      p0 + γ * σSq ^ alpha * (2 ^ R - 1) ^ alpha := by
    rw [show pStar = fun n : Fin N ↦ if n.1 < N then (2 ^ R - 1) * σSq else 0 by
        ext n; simp [pStar, n.2],
      avgConsPowerConstSleep_uniform hN le_rfl hα0, div_self (Nat.cast_pos.mpr hN).ne',
      one_mul, Real.mul_rpow (sub_nonneg.mpr (Real.one_le_rpow one_le_two hR0)) hσ.le]; ring
  exact ⟨hfeas, heval, le_antisymm (heval ▸ optConstrainedPower_le hγ hfeas)
    (le_optConstrainedPower ⟨N, pStar, hfeas⟩ fun _ _ ↦
      exp_lower_bound_of_feasible hN hpSleep hγ hσ hα0 hα1 hR_gt hRMax)⟩

/-- **Theorem (`theor:main_SU_result`)**: Single-user peak-constrained scaling theorem. -/
theorem theor_main_SU_result {p0 pSleep γ σSq alpha pMax R : ℝ}
    (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R) (hRMax : R ≤ maxSlotRate σSq pMax) :
    let kR : ℕ → ℕ := fun N ↦ linearRoundCount N p0 pSleep γ σSq alpha pMax R
    let pR : (N : ℕ) → Fin N → ℝ := fun N ↦ linearRoundAlloc N p0 pSleep γ σSq alpha pMax R
    let pLin := pSleep + R * (p0 - pSleep + γ * (tildePower p0 pSleep γ σSq alpha pMax) ^ alpha) /
      tildeRate p0 pSleep γ σSq alpha pMax
    (R ≤ tildeRate p0 pSleep γ σSq alpha pMax → (∀ N, kR N ≤ N) ∧
      (∀ N n, 0 ≤ pR N n ∧ pR N n ≤ pMax) ∧
      ((fun N ↦ avgRate N σSq (pR N) - R) =O[atTop] fun N : ℕ ↦ (1 : ℝ) / N) ∧
      ((fun N ↦ avgConsPowerConstSleep N p0 pSleep γ alpha (kR N) (pR N) - pLin) =O[atTop]
        fun N : ℕ ↦ (1 : ℝ) / N) ∧
      ((fun N ↦ avgConsPowerConstSleep N p0 pSleep γ alpha (kR N) (pR N) -
        optConstrainedPower N p0 pSleep γ σSq alpha pMax R) =O[atTop] fun N : ℕ ↦ (1 : ℝ) / N) ∧
      ((fun N ↦ optConstrainedPower N p0 pSleep γ σSq alpha pMax R - pLin) =O[atTop]
        fun N : ℕ ↦ (1 : ℝ) / N)) ∧
    (tildeRate p0 pSleep γ σSq alpha pMax < R → ∀ {N : ℕ}, 0 < N →
      let pStar : Fin N → ℝ := fun _ ↦ (2 ^ R - 1) * σSq
      IsConstrainedFeasible N σSq pMax R N pStar ∧
        avgConsPowerConstSleep N p0 pSleep γ alpha N pStar =
          p0 + γ * σSq ^ alpha * (2 ^ R - 1) ^ alpha ∧
        optConstrainedPower N p0 pSleep γ σSq alpha pMax R =
          p0 + γ * σSq ^ alpha * (2 ^ R - 1) ^ alpha) := by
  refine ⟨fun hR_le ↦ ?_, fun hR_gt _ hN ↦
    theor_main_SU_result_exp hN hpSleep hγ hσ hα0 hα1 hpMax hR_gt hRMax⟩
  have h4 := linearRoundAlloc_power_isBigO hα0 hR0 hR_le
  have h6 := optConstrainedPower_linear_isBigO hpSleep hγ hσ hα0 hα1 hpMax hR0 hR_le
  exact ⟨fun N ↦ linearRoundCount_le N hR0 hR_le,
    fun N n ↦ ⟨(linearRoundAlloc_bounds N hσ hpMax).1 n,
      (linearRoundAlloc_bounds N hσ hpMax).2.1 n⟩,
    linearRoundAlloc_rate_isBigO hσ hpMax hR0 hR_le, h4,
    by simpa [sub_sub_sub_cancel_right] using h4.sub h6, h6⟩

/-! ### Energy–Spectral Efficiency Trade-off (`corol:EE_SE_trade_off`, `corol:max_EE`) -/

/-- Occupied bandwidth `B = (1 + α_rol) / T` (`eq:definition_EE`). -/
@[nolint defsWithUnderscore]
def bandwidth (alphaRol T : ℝ) : ℝ := (1 + alphaRol) / T

/-- Definitional unfolding of `bandwidth`. -/
theorem bandwidth_def (alphaRol T : ℝ) : bandwidth alphaRol T = (1 + alphaRol) / T := by rfl

/-- Spectral efficiency `SE = R / (1 + α_rol)` (`eq:definition_EE`). -/
@[nolint defsWithUnderscore]
def spectralEff (alphaRol R : ℝ) : ℝ := R / (1 + alphaRol)

/-- Definitional unfolding of `spectralEff`. -/
theorem spectralEff_def (alphaRol R : ℝ) : spectralEff alphaRol R = R / (1 + alphaRol) := by rfl

/-- Energy efficiency `EE = R / (T * P_cons)` (`eq:definition_EE`). -/
@[nolint defsWithUnderscore]
def energyEff (R T pCons : ℝ) : ℝ := R / (T * pCons)

/-- Definitional unfolding of `energyEff`. -/
theorem energyEff_def (R T pCons : ℝ) : energyEff R T pCons = R / (T * pCons) := by rfl

/-- Identity `SE = R / (T * B)` for `T ≠ 0`. -/
theorem spectralEff_eq_div_bandwidth {alphaRol T : ℝ} (hT : T ≠ 0) (R : ℝ) :
    spectralEff alphaRol R = R / (T * bandwidth alphaRol T) := by
  rw [spectralEff_def, bandwidth_def]; field_simp [hT]

/-- Identity `EE = B * SE / P_cons` for `T ≠ 0` and `1 + α_rol ≠ 0`. -/
theorem energyEff_eq_bandwidth_mul_spectralEff {alphaRol T : ℝ} (hT : T ≠ 0)
    (hRol : 1 + alphaRol ≠ 0) (R pCons : ℝ) :
    energyEff R T pCons = bandwidth alphaRol T * spectralEff alphaRol R / pCons := by
  rw [energyEff_def, bandwidth_def, spectralEff_def]; field_simp [hT, hRol]

/-- Optimal finite-frame energy efficiency `optEnergyEff` at target rate `R`. -/
@[nolint defsWithUnderscore]
def optEnergyEff (N : ℕ) (T p0 pSleep γ σSq alpha pMax R : ℝ) : ℝ :=
  energyEff R T (optConstrainedPower N p0 pSleep γ σSq alpha pMax R)

/-- Definitional unfolding of `optEnergyEff`. -/
theorem optEnergyEff_def (N : ℕ) (T p0 pSleep γ σSq alpha pMax R : ℝ) :
    optEnergyEff N T p0 pSleep γ σSq alpha pMax R =
      energyEff R T (optConstrainedPower N p0 pSleep γ σSq alpha pMax R) := by rfl

/-- Asymptotic optimal EE as a function of spectral efficiency `SE` (`corol:EE_SE_trade_off`). -/
@[nolint defsWithUnderscore]
def asymptOptEE (T p0 pSleep γ σSq alpha pMax alphaRol SE : ℝ) : ℝ :=
  let rTilde := tildeRate p0 pSleep γ σSq alpha pMax
  let pTilde := tildePower p0 pSleep γ σSq alpha pMax
  if SE ≤ rTilde / (1 + alphaRol) then bandwidth alphaRol T * SE /
    (pSleep + SE * ((1 + alphaRol) / rTilde) * (p0 - pSleep + γ * pTilde ^ alpha))
  else bandwidth alphaRol T * SE /
    (p0 + γ * σSq ^ alpha * (2 ^ (SE * (1 + alphaRol)) - 1) ^ alpha)

/-- Value of `asymptOptEE` in the linear regime `SE ≤ tildeRate / (1 + α_rol)`. -/
theorem asymptOptEE_eq_of_le {T p0 pSleep γ σSq alpha pMax alphaRol SE : ℝ}
    (hSE : SE ≤ tildeRate p0 pSleep γ σSq alpha pMax / (1 + alphaRol)) :
    asymptOptEE T p0 pSleep γ σSq alpha pMax alphaRol SE = bandwidth alphaRol T * SE /
      (pSleep + SE * ((1 + alphaRol) / tildeRate p0 pSleep γ σSq alpha pMax) *
        (p0 - pSleep + γ * (tildePower p0 pSleep γ σSq alpha pMax) ^ alpha)) := by
  rw [asymptOptEE, ite_eq_left_iff.mpr fun h ↦ absurd hSE h]

/-- Value of `asymptOptEE` in the exponential regime `tildeRate / (1 + α_rol) < SE`. -/
theorem asymptOptEE_eq_of_gt {T p0 pSleep γ σSq alpha pMax alphaRol SE : ℝ}
    (hSE : tildeRate p0 pSleep γ σSq alpha pMax / (1 + alphaRol) < SE) :
    asymptOptEE T p0 pSleep γ σSq alpha pMax alphaRol SE = bandwidth alphaRol T * SE /
      (p0 + γ * σSq ^ alpha * (2 ^ (SE * (1 + alphaRol)) - 1) ^ alpha) := by
  rw [asymptOptEE, ite_eq_right_iff.mpr fun h ↦ absurd h hSE.not_ge]

/-- Continuity at the boundary `SE = tildeRate / (1 + α_rol)`. -/
theorem asymptOptEE_at_tildeRate {T p0 pSleep γ σSq alpha pMax alphaRol : ℝ}
    (hσ : 0 < σSq) (hpMax : 0 ≤ pMax) (hRol : 1 + alphaRol ≠ 0)
    (hrTilde : 0 < tildeRate p0 pSleep γ σSq alpha pMax) :
    let seTilde := tildeRate p0 pSleep γ σSq alpha pMax / (1 + alphaRol)
    asymptOptEE T p0 pSleep γ σSq alpha pMax alphaRol seTilde = bandwidth alphaRol T * seTilde /
      (p0 + γ * σSq ^ alpha * (2 ^ tildeRate p0 pSleep γ σSq alpha pMax - 1) ^ alpha) := by
  intro seTilde; rw [asymptOptEE_eq_of_le le_rfl,
    show seTilde * ((1 + alphaRol) / tildeRate p0 pSleep γ σSq alpha pMax) = 1 by
      dsimp [seTilde]; field_simp [hRol, hrTilde.ne'],
    one_mul, tildePower_eq_rpow _ _ _ hσ _ hpMax,
    Real.mul_rpow (sub_nonneg.mpr (Real.one_le_rpow one_le_two hrTilde.le)) hσ.le]; ring

private lemma isBigO_div_of_sub_isBigO {f : ℕ → ℝ} {c d : ℝ} (hd : 0 < d)
    (hf : (fun N : ℕ ↦ f N - d) =O[atTop] fun N : ℕ ↦ (1 : ℝ) / N) :
    (fun N : ℕ ↦ c / f N - c / d) =O[atTop] fun N : ℕ ↦ (1 : ℝ) / N := by
  obtain ⟨K, hK⟩ := hf.bound; refine IsBigO.of_bound (2 * |c| * K / d ^ 2) ?_
  filter_upwards [hK, eventually_ge_atTop (max 1 ⌈2 * K / d⌉₊)] with N hKN hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hN)
  have hKN' : |f N - d| ≤ K / N := by
    simpa [Real.norm_eq_abs, abs_of_pos hNpos, div_eq_mul_inv] using hKN
  have hK_div : K / N ≤ d / 2 := (div_le_iff₀ hNpos).mpr (by
    nlinarith [(Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN)),
      show 2 * K / d * (d / 2) = K by field_simp [hd.ne']])
  have hf_pos : 0 < f N := by linarith [(abs_le.mp hKN').1]
  have hKN_nn : 0 ≤ K / N := (abs_nonneg _).trans hKN'
  rw [show c / f N - c / d = c * (d - f N) / (f N * d) by field_simp [hf_pos.ne', hd.ne'],
    Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hf_pos, abs_of_pos hd, abs_sub_comm,
    Real.norm_of_nonneg (by positivity)]
  calc |c| * |f N - d| / (f N * d) ≤ |c| * (K / N) / ((d / 2) * d) := by
          gcongr; linarith [(abs_le.mp hKN').1]
    _ = (2 * |c| * K / d ^ 2) * (1 / N) := by field_simp [hd.ne', hNpos.ne']

private lemma linear_denom_pos {p0 pSleep γ σSq alpha pMax R : ℝ} (hpSleep0 : 0 ≤ pSleep)
    (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ) (hp0γ : 0 < p0 ∨ 0 < γ) (hσ : 0 < σSq)
    (hpMax : 0 ≤ pMax) (hRpos : 0 < R) (hR_le : R ≤ tildeRate p0 pSleep γ σSq alpha pMax) :
    0 < pSleep + R / tildeRate p0 pSleep γ σSq alpha pMax *
      (p0 - pSleep + γ * (tildePower p0 pSleep γ σSq alpha pMax) ^ alpha) := by
  have hrT := lt_of_lt_of_le hRpos hR_le
  have hpT_nn := tildePower_nonneg p0 pSleep γ hσ.le hpMax alpha
  rcases eq_or_lt_of_le hpSleep0 with rfl | _
  · rw [zero_add, sub_zero]; refine mul_pos (div_pos hRpos hrT) ?_
    rcases hp0γ with _ | hγ_pos
    · linarith [mul_nonneg hγ (Real.rpow_nonneg hpT_nn alpha)]
    · have hpT_pos : 0 < tildePower p0 0 γ σSq alpha pMax := tildePower_eq_rpow _ _ _ hσ _ hpMax ▸
        mul_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two hrT)) hσ
      linarith [mul_pos hγ_pos (Real.rpow_pos_of_pos hpT_pos alpha)]
  · linarith [mul_nonneg (div_pos hRpos hrT).le
      (add_nonneg (sub_nonneg.mpr hpSleep) (mul_nonneg hγ (Real.rpow_nonneg hpT_nn alpha)))]

/-- **Corollary (`corol:EE_SE_trade_off`)**: Asymptotic and exact EE–SE trade-off formulas. -/
theorem corol_EE_SE_trade_off {T p0 pSleep γ σSq alpha pMax alphaRol SE : ℝ}
    (hT : 0 < T) (hpSleep0 : 0 ≤ pSleep) (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ)
    (hp0γ : 0 < p0 ∨ 0 < γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hpMax : 0 ≤ pMax) (hRol : -1 < alphaRol) (hSE0 : 0 ≤ SE)
    (hSEMax : SE ≤ maxSlotRate σSq pMax / (1 + alphaRol)) :
    (SE ≤ tildeRate p0 pSleep γ σSq alpha pMax / (1 + alphaRol) →
      (fun N : ℕ ↦ optEnergyEff N T p0 pSleep γ σSq alpha pMax (SE * (1 + alphaRol)) -
        bandwidth alphaRol T * SE /
          (pSleep + SE * ((1 + alphaRol) / tildeRate p0 pSleep γ σSq alpha pMax) *
            (p0 - pSleep + γ * (tildePower p0 pSleep γ σSq alpha pMax) ^ alpha))) =O[atTop]
        fun N : ℕ ↦ (1 : ℝ) / N) ∧
    (tildeRate p0 pSleep γ σSq alpha pMax / (1 + alphaRol) < SE → ∀ {N : ℕ}, 0 < N →
      optEnergyEff N T p0 pSleep γ σSq alpha pMax (SE * (1 + alphaRol)) =
        bandwidth alphaRol T * SE /
          (p0 + γ * σSq ^ alpha * (2 ^ (SE * (1 + alphaRol)) - 1) ^ alpha)) := by
  have h1Rol : 0 < 1 + alphaRol := by linarith
  set R := SE * (1 + alphaRol)
  have hSE_eq : spectralEff alphaRol R = SE :=
    (spectralEff_def ..).trans (mul_div_cancel_right₀ SE h1Rol.ne')
  refine ⟨fun hSE_le ↦ ?_, fun hSE_gt N hN ↦ ?_⟩
  · have hR_le : R ≤ tildeRate p0 pSleep γ σSq alpha pMax := (le_div_iff₀ h1Rol).mp hSE_le
    rcases eq_or_lt_of_le hSE0 with rfl | hSE_pos
    · exact IsBigO.of_bound 0 (Eventually.of_forall fun N ↦ by
        simp [R, optEnergyEff_def, energyEff_def])
    · set denom := pSleep + SE * ((1 + alphaRol) / tildeRate p0 pSleep γ σSq alpha pMax) *
        (p0 - pSleep + γ * (tildePower p0 pSleep γ σSq alpha pMax) ^ alpha)
      have hdenom_pos : 0 < denom := by
        simpa [denom, R, mul_div_assoc, div_eq_mul_inv, mul_assoc] using
          linear_denom_pos hpSleep0 hpSleep hγ hp0γ hσ hpMax (mul_pos hSE_pos h1Rol) hR_le
      have hopt_O := optConstrainedPower_linear_isBigO hpSleep hγ hσ hα0 hα1 hpMax
        (mul_nonneg hSE0 h1Rol.le) hR_le
      rw [show pSleep + R * (p0 - pSleep + γ * (tildePower p0 pSleep γ σSq alpha pMax) ^ alpha) /
          tildeRate p0 pSleep γ σSq alpha pMax = denom by dsimp [denom, R]; ring] at hopt_O
      exact (isBigO_div_of_sub_isBigO (c := bandwidth alphaRol T * SE) hdenom_pos hopt_O).congr'
        (Eventually.of_forall fun N ↦ by dsimp only; rw [optEnergyEff_def,
          energyEff_eq_bandwidth_mul_spectralEff hT.ne' h1Rol.ne', hSE_eq])
        (Eventually.of_forall fun _ ↦ rfl)
  · rw [optEnergyEff_def, energyEff_eq_bandwidth_mul_spectralEff hT.ne' h1Rol.ne', hSE_eq,
      (theor_main_SU_result_exp hN hpSleep hγ hσ hα0 hα1 hpMax
        ((div_lt_iff₀ h1Rol).mp hSE_gt) ((le_div_iff₀ h1Rol).mp hSEMax)).2.2]

/-- Closed-form maximizer rate `min (charRate p0 0 ...) (maxSlotRate ...)` for `corol:max_EE`. -/
@[nolint defsWithUnderscore]
def optEERate (p0 γ σSq alpha pMax : ℝ) : ℝ :=
  min (charRate p0 0 γ σSq alpha) (maxSlotRate σSq pMax)

/-- Definitional unfolding of `optEERate`. -/
theorem optEERate_def (p0 γ σSq alpha pMax : ℝ) :
    optEERate p0 γ σSq alpha pMax =
      min (charRate p0 0 γ σSq alpha) (maxSlotRate σSq pMax) := by rfl

/-- Unique minimizer `optEERate` of `rateCostFn p0 0 γ σSq alpha` on `[R_a, R_max] ∩ (0, ∞)`. -/
theorem optEERate_isMinOn {p0 pSleep γ σSq alpha pMax : ℝ} (hpSleep0 : 0 ≤ pSleep)
    (hpSleep : pSleep ≤ p0) (hγ : 0 < γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hp0α : 0 < p0 ∨ alpha < 1)
    (hRa_lt : charRate p0 pSleep γ σSq alpha < maxSlotRate σSq pMax) :
    let rA := charRate p0 pSleep γ σSq alpha; let rMax := maxSlotRate σSq pMax
    let rBar := optEERate p0 γ σSq alpha pMax
    rBar ∈ Icc rA rMax ∩ Ioi 0 ∧ IsMinOn (rateCostFn p0 0 γ σSq alpha) (Ioc 0 rMax) rBar ∧
      (∀ r ∈ Icc rA rMax ∩ Ioi 0,
        IsMinOn (rateCostFn p0 0 γ σSq alpha) (Icc rA rMax ∩ Ioi 0) r → r = rBar) := by
  intro rA rMax rBar; have hp0_nn : 0 ≤ p0 := hpSleep0.trans hpSleep
  set r0 := charRate p0 0 γ σSq alpha
  have hc : 0 < γ * σSq ^ alpha := mul_pos hγ (Real.rpow_pos_of_pos hσ alpha)
  have hrA_le_r0 : rA ≤ r0 := (charRate_def ..).trans_le ((charRateAux_mono_delta hα0 hα1
    (div_nonneg (sub_nonneg.mpr hpSleep) hc.le)
    (div_le_div_of_nonneg_right (by linarith) hc.le)).trans_eq (charRate_def ..).symm)
  have hrMax_pos : 0 < rMax := lt_of_le_of_lt (charRate_nonneg ..) hRa_lt
  have hrBar_mem : rBar ∈ Icc rA rMax ∩ Ioi 0 := ⟨⟨le_min hrA_le_r0 hRa_lt.le, min_le_right _ _⟩,
    lt_min (charRate_pos hp0_nn hγ hσ hα0 hα1 hp0α.symm) hrMax_pos⟩
  refine ⟨hrBar_mem, fun r hr ↦ ?_, fun r hr hmin ↦ by_contra fun hne ↦ not_le.mpr ?_
    (hmin hrBar_mem)⟩
  · rcases le_or_gt r0 rMax with hle | hgt
    · rw [show rBar = r0 from min_eq_left hle]
      exact rateCostFn_charRate_le hp0_nn hγ hσ hα0 hα1 hp0α.symm hr.1
    · rw [show rBar = rMax from min_eq_right hgt.le]
      exact (rateCostFn_strictAntiOn_Ioc_charRate hp0_nn hγ hσ hα0 hα1).antitoneOn
        ⟨hr.1, hr.2.trans hgt.le⟩ ⟨hrMax_pos, hgt.le⟩ hr.2
  · rcases le_or_gt r0 rMax with hle | hgt
    · rw [show rBar = r0 from min_eq_left hle] at hne ⊢
      exact rateCostFn_charRate_lt hp0_nn hγ hσ hα0 hα1 hp0α.symm hr.2 hne
    · rw [show rBar = rMax from min_eq_right hgt.le] at hne ⊢
      exact rateCostFn_strictAntiOn_Ioc_charRate hp0_nn hγ hσ hα0 hα1
        ⟨hr.2, hr.1.2.trans hgt.le⟩ ⟨hrMax_pos, hgt.le⟩ (lt_of_le_of_ne hr.1.2 hne)

private lemma asymptOptEE_monoOn_linear {T p0 pSleep γ σSq alpha pMax alphaRol r1 r2 : ℝ}
    (hT : 0 < T) (hpSleep0 : 0 ≤ pSleep) (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ)
    (hp0γ : 0 < p0 ∨ 0 < γ) (hσ : 0 < σSq) (hpMax : 0 ≤ pMax) (h1Rol : 0 < 1 + alphaRol)
    (hr1 : 0 < r1) (hr12 : r1 ≤ r2) (hr2_le : r2 ≤ tildeRate p0 pSleep γ σSq alpha pMax) :
    asymptOptEE T p0 pSleep γ σSq alpha pMax alphaRol (r1 / (1 + alphaRol)) ≤
      asymptOptEE T p0 pSleep γ σSq alpha pMax alphaRol (r2 / (1 + alphaRol)) := by
  have hrT_pos := lt_of_lt_of_le (lt_of_lt_of_le hr1 hr12) hr2_le
  set c := (p0 - pSleep + γ * (tildePower p0 pSleep γ σSq alpha pMax) ^ alpha) /
    tildeRate p0 pSleep γ σSq alpha pMax
  have hval : ∀ {r : ℝ}, 0 < r → r ≤ tildeRate p0 pSleep γ σSq alpha pMax →
      asymptOptEE T p0 pSleep γ σSq alpha pMax alphaRol (r / (1 + alphaRol)) =
        (r / T) / (pSleep + r * c) ∧ 0 < pSleep + r * c := fun {r} hr hle ↦ by
    rw [asymptOptEE_eq_of_le (div_le_div_of_nonneg_right hle h1Rol.le), bandwidth_def]
    exact ⟨by dsimp [c]; field_simp [h1Rol.ne', hT.ne', hrT_pos.ne'], by
      simpa [c, mul_div_assoc', div_eq_mul_inv, mul_comm, mul_left_comm] using
        linear_denom_pos hpSleep0 hpSleep hγ hp0γ hσ hpMax hr hle⟩
  obtain ⟨he1, hd1⟩ := hval hr1 (hr12.trans hr2_le)
  obtain ⟨he2, hd2⟩ := hval (hr1.trans_le hr12) hr2_le
  rw [he1, he2, div_le_div_iff₀ hd1 hd2]
  linarith [show (r2 / T) * (pSleep + r1 * c) - (r1 / T) * (pSleep + r2 * c) =
      (r2 - r1) * pSleep / T by ring,
    div_nonneg (mul_nonneg (sub_nonneg.mpr hr12) hpSleep0) hT.le]

private lemma asymptOptEE_eq_inv_rc {T p0 pSleep γ σSq alpha pMax alphaRol r : ℝ}
    (hT : T ≠ 0) (h1Rol : 0 < 1 + alphaRol) (hσ : 0 < σSq) (hpMax : 0 ≤ pMax)
    (hr : 0 < r) (hge : tildeRate p0 pSleep γ σSq alpha pMax ≤ r) :
    asymptOptEE T p0 pSleep γ σSq alpha pMax alphaRol (r / (1 + alphaRol)) =
      1 / (T * rateCostFn p0 0 γ σSq alpha r) := by
  have hrc : bandwidth alphaRol T * (r / (1 + alphaRol)) /
      (p0 + γ * σSq ^ alpha * (2 ^ r - 1) ^ alpha) = 1 / (T * rateCostFn p0 0 γ σSq alpha r) := by
    rw [rateCostFn_def, sub_zero, bandwidth_def]; field_simp [h1Rol.ne', hT, hr.ne']
  rcases eq_or_lt_of_le hge with hEq | hLt
  · rwa [← hEq, asymptOptEE_at_tildeRate hσ hpMax h1Rol.ne' (hEq ▸ hr), hEq]
  · rwa [asymptOptEE_eq_of_gt (div_lt_div_of_pos_right hLt h1Rol),
      show r / (1 + alphaRol) * (1 + alphaRol) = r by field_simp [h1Rol.ne']]

/-- **Corollary (`corol:max_EE`)**: Optimal spectral efficiency maximizing `asymptOptEE`. -/
theorem corol_max_EE {T p0 pSleep γ σSq alpha pMax alphaRol : ℝ}
    (hT : 0 < T) (hpSleep0 : 0 ≤ pSleep) (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ)
    (hp0γ : 0 < p0 ∨ 0 < γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hpMax : 0 < pMax) (hRol : -1 < alphaRol) :
    let rA := charRate p0 pSleep γ σSq alpha; let rMax := maxSlotRate σSq pMax
    let seMax := rMax / (1 + alphaRol); let B := bandwidth alphaRol T
    ((rMax ≤ rA ∨ γ = 0) → seMax ∈ Ioc 0 seMax ∧
      IsMaxOn (asymptOptEE T p0 pSleep γ σSq alpha pMax alphaRol) (Icc 0 seMax) seMax ∧
      asymptOptEE T p0 pSleep γ σSq alpha pMax alphaRol seMax =
        B * seMax / (p0 + γ * pMax ^ alpha)) ∧
    ((0 < γ ∧ rA < rMax ∧ (0 < p0 ∨ alpha < 1)) →
      let rBar := optEERate p0 γ σSq alpha pMax; let seBar := rBar / (1 + alphaRol)
      rBar ∈ Icc rA rMax ∩ Ioi 0 ∧
        IsMinOn (rateCostFn p0 0 γ σSq alpha) (Icc rA rMax ∩ Ioi 0) rBar ∧
        (∀ r ∈ Icc rA rMax ∩ Ioi 0,
          IsMinOn (rateCostFn p0 0 γ σSq alpha) (Icc rA rMax ∩ Ioi 0) r → r = rBar) ∧
        seBar ∈ Ioc 0 seMax ∧
        IsMaxOn (asymptOptEE T p0 pSleep γ σSq alpha pMax alphaRol) (Icc 0 seMax) seBar ∧
        asymptOptEE T p0 pSleep γ σSq alpha pMax alphaRol seBar =
          B * seBar / (p0 + γ * σSq ^ alpha * (2 ^ rBar - 1) ^ alpha)) := by
  intro rA rMax seMax B; have h1Rol : 0 < 1 + alphaRol := by linarith
  have hrMax_pos : 0 < rMax := maxSlotRate_pos hσ hpMax
  have hseMax_pos : 0 < seMax := div_pos hrMax_pos h1Rol
  have hB_pos : 0 < B := div_pos h1Rol hT; have hp0_nn : 0 ≤ p0 := hpSleep0.trans hpSleep
  have h0_eval : asymptOptEE T p0 pSleep γ σSq alpha pMax alphaRol 0 = 0 := by
    rw [asymptOptEE_eq_of_le (div_nonneg (tildeRate_nonneg _ _ _ hσ hpMax.le _) h1Rol.le),
      mul_zero, zero_div]
  constructor
  · intro hcase1; by_cases hflat : γ = 0 ∧ pSleep = p0
    · obtain ⟨rfl, rfl⟩ := hflat; have hpS_pos := hp0γ.resolve_right (lt_irrefl 0)
      have hval : ∀ SE : ℝ, asymptOptEE T pSleep pSleep 0 σSq alpha pMax alphaRol SE =
          B * SE / pSleep := fun SE ↦ by
        by_cases h : SE ≤ tildeRate pSleep pSleep 0 σSq alpha pMax / (1 + alphaRol) <;>
          [rw [asymptOptEE_eq_of_le h]; rw [asymptOptEE_eq_of_gt (not_le.mp h)]] <;> simp [B]
      exact ⟨⟨hseMax_pos, le_rfl⟩, isMaxOn_iff.mpr fun SE hSE ↦ by
        rw [hval, hval]; gcongr; exact hSE.2, by simp [hval]⟩
    · have hrTilde_eq : tildeRate p0 pSleep γ σSq alpha pMax = rMax := by
        rcases eq_or_lt_of_le hγ with rfl | hγ_pos
        · exact tildeRate_of_zero_lt (lt_of_le_of_ne hpSleep fun h ↦ hflat ⟨rfl, h⟩) ..
        · rw [tildeRate_of_pos _ _ hγ_pos]; exact min_eq_right (hcase1.resolve_right hγ_pos.ne')
      have heval : asymptOptEE T p0 pSleep γ σSq alpha pMax alphaRol seMax =
          B * seMax / (p0 + γ * pMax ^ alpha) := by
        have h := asymptOptEE_at_tildeRate (T := T) hσ hpMax.le h1Rol.ne' (hrTilde_eq ▸ hrMax_pos)
        rwa [hrTilde_eq, mul_assoc, ← Real.mul_rpow hσ.le (sub_nonneg.mpr
          (Real.one_le_rpow one_le_two hrMax_pos.le)), mul_comm σSq,
          ← (maxSlotRate_eq_iff hσ hpMax.le).mp rfl] at h
      refine ⟨⟨hseMax_pos, le_rfl⟩, isMaxOn_iff.mpr fun SE hSE ↦ ?_, heval⟩
      rcases eq_or_lt_of_le hSE.1 with rfl | hSE_pos
      · rw [h0_eval, heval]; positivity
      · rw [show SE = (SE * (1 + alphaRol)) / (1 + alphaRol) by field_simp [h1Rol.ne']]
        exact asymptOptEE_monoOn_linear hT hpSleep0 hpSleep hγ hp0γ hσ hpMax.le h1Rol
          (mul_pos hSE_pos h1Rol) ((le_div_iff₀ h1Rol).mp hSE.2) (by rw [hrTilde_eq])
  · rintro ⟨hγ_pos, hRa_lt, hp0α⟩
    set rBar := optEERate p0 γ σSq alpha pMax; set seBar := rBar / (1 + alphaRol)
    have hmin := optEERate_isMinOn hpSleep0 hpSleep hγ_pos hσ hα0 hα1 hp0α hRa_lt
    have hrBar_pos : 0 < rBar := hmin.1.2
    have hrc_pos : ∀ {r : ℝ}, 0 < r → 0 < rateCostFn p0 0 γ σSq alpha r := fun hr ↦ by
      have := sub_pos.mpr (Real.one_lt_rpow one_lt_two hr); rw [rateCostFn_def, sub_zero]
      positivity
    have hrTilde_eq : tildeRate p0 pSleep γ σSq alpha pMax = rA := by
      rw [tildeRate_of_pos _ _ hγ_pos]; exact min_eq_left hRa_lt.le
    have hrBar_eval := asymptOptEE_eq_inv_rc hT.ne' h1Rol hσ hpMax.le hrBar_pos
      (by rw [hrTilde_eq]; exact hmin.1.1.1)
    refine ⟨hmin.1, fun r hr ↦ hmin.2.1 ⟨hr.2, hr.1.2⟩, hmin.2.2,
      ⟨div_pos hrBar_pos h1Rol, div_le_div_of_nonneg_right hmin.1.1.2 h1Rol.le⟩,
      isMaxOn_iff.mpr fun SE hSE ↦ ?_, by
        rw [hrBar_eval, rateCostFn_def, sub_zero, show B = bandwidth alphaRol T from rfl,
          bandwidth_def]; field_simp [h1Rol.ne', hT.ne', hrBar_pos.ne']⟩
    rcases eq_or_lt_of_le hSE.1 with rfl | hSE_pos
    · rw [h0_eval, hrBar_eval]; have := hrc_pos hrBar_pos; positivity
    · set R := SE * (1 + alphaRol); set r' := max rA R
      have hr'_pos : 0 < r' := lt_of_lt_of_le (mul_pos hSE_pos h1Rol) (le_max_right _ _)
      rw [hrBar_eval]; refine le_trans ?_ (one_div_le_one_div_of_le
        (mul_pos hT (hrc_pos hrBar_pos)) (mul_le_mul_of_nonneg_left
          (hmin.2.1 ⟨hr'_pos, max_le hRa_lt.le ((le_div_iff₀ h1Rol).mp hSE.2)⟩) hT.le))
      rw [← asymptOptEE_eq_inv_rc hT.ne' h1Rol hσ hpMax.le hr'_pos
        (by rw [hrTilde_eq]; exact le_max_left _ _),
        show SE = R / (1 + alphaRol) by dsimp [R]; field_simp [h1Rol.ne']]
      rcases le_or_gt R rA with hlin | hexp
      · rw [show r' = rA from max_eq_left hlin]
        exact asymptOptEE_monoOn_linear hT hpSleep0 hpSleep hγ hp0γ hσ hpMax.le h1Rol
          (mul_pos hSE_pos h1Rol) hlin (by rw [hrTilde_eq])
      · rw [show r' = R from max_eq_right hexp.le]

end Papers.arxiv_2303_17898
end
