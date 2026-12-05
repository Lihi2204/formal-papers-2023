module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lewis-Pye, Ittai Abraham, "Fever:
   Optimal Responsive View Synchronisation", arXiv:2301.09881, https://arxiv.org/abs/2301.09881.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09881.Complexity
public import Papers.arxiv_2301_09881.Responsiveness
public import Papers.arxiv_2301_09881.Extensions

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fever: Non-Degenerate Joint Non-Vacuity Witnesses

This module constructs concrete, non-degenerate intended-domain instances inhabiting the main
structures and joint hypotheses of the Fever formalization (`Papers.arxiv_2301_09881`):

## Main definitions

* `params4`: Non-degenerate Fever parameters `n = 4, t = 1, k = 3, Δ = 1, x = 2` (`Γ = 2`).
* `params4Fast`: Non-degenerate optimistic-delay Fever parameters `n = 4, t = 1, k = 3, Δ = 10,
  x = 2` (`Γ = 20`), supporting executions with `δ = 1 ≪ Δ = 10`.
* `byzantineExecution`: Concrete `FeverExecution params4` with `f = 1` Byzantine processor
  (`byzantine = {3}`), `gst = 2`, `δ = 1`.
* `optimisticExecution`: Concrete `FeverExecution params4Fast` with `f = 0` Byzantine processors,
  `gst = 20`, and `δ = 1 < 10 = Δ`.
* `boundedDriftWitness`: Concrete `BoundedDriftModel params4` with `f = 1` Byzantine processor and
  Section 5.2 atomic-clock drift parameters (`u = 10⁻²`, `ρ = 1 / (10⁸ yr)`, `T_max = 10⁵ yr`).

## Main results

* `nonvacuity_theorem1_byzantine`: Jointly inhabits `FeverExecution`, `actualFaults = 1`,
  `HasStartedByGST`, `theorem1_fever`, `lemma5_latency_pos_faults`, and
  `section5_1_consecutive_honest_leaders` (across a Byzantine leader, `f* = 1`).
* `nonvacuity_theorem1_optimistic`: Jointly inhabits `FeverExecution`, `actualFaults = 0`,
  `δ < Δ`, `HasStartedByGST`, `theorem1_f_zero`, and `lemma5_latency_zero_faults`.
* `nonvacuity_bounded_drift`: Jointly inhabits `BoundedDriftModel` with `f = 1`,
  `partialClockSync_forever`, and `atomic_clock_drift_budget`.
-/

public section

namespace Papers.arxiv_2301_09881

/-! ### Shared Non-Degenerate Parameters and Arithmetic Helpers -/

/-- Non-degenerate Fever parameter instance with `n = 4, t = 1, k = 3, Δ = 1, x = 2` (`Γ = 2`). -/
@[expose] def params4 : FeverParams where
  n := 4
  k := 3
  Δ := 1
  x := 2
  hn := by omega
  hk := by omega
  hΔ := by norm_num
  hx := by norm_num

/-- Non-degenerate Fever parameter instance with `n = 4, t = 1, k = 3, Δ = 10, x = 2` (`Γ = 20`),
separating `δ = 1` strictly from `Δ = 10`. -/
@[expose] def params4Fast : FeverParams where
  n := 4
  k := 3
  Δ := 10
  x := 2
  hn := by omega
  hk := by omega
  hΔ := by norm_num
  hx := by norm_num

theorem params4_n : params4.n = 4 := by rfl
theorem params4_k : params4.k = 3 := by rfl
theorem params4_Δ : params4.Δ = 1 := by rfl
theorem params4_x : params4.x = 2 := by rfl

instance instNeZeroParams4 : NeZero params4.n := ⟨by rw [params4_n]; omega⟩

theorem params4_t : params4.t = 1 := by
  have h1 := params4.three_mul_t_lt
  have h2 := params4.n_le_three_mul_t_succ
  rw [params4_n] at h1 h2
  omega

theorem params4_Γ : params4.Γ = 2 := by
  rw [params4.Γ_eq, params4_x, params4_Δ]
  norm_num

theorem params4_viewClock (v : ℕ) : params4.viewClock v = 2 * (v : ℝ) := by
  have h := params4.viewClock_add 0 v
  rw [zero_add, params4.viewClock_zero, zero_add, params4_Γ] at h
  linarith

theorem params4_isInitial_iff (v : ℕ) : params4.IsInitial v ↔ 3 ∣ v := by
  rw [params4.isInitial_iff_dvd, params4_k]

theorem params4Fast_n : params4Fast.n = 4 := by rfl
theorem params4Fast_k : params4Fast.k = 3 := by rfl
theorem params4Fast_Δ : params4Fast.Δ = 10 := by rfl
theorem params4Fast_x : params4Fast.x = 2 := by rfl

instance instNeZeroParams4Fast : NeZero params4Fast.n := ⟨by rw [params4Fast_n]; omega⟩

theorem params4Fast_t : params4Fast.t = 1 := by
  have h1 := params4Fast.three_mul_t_lt
  have h2 := params4Fast.n_le_three_mul_t_succ
  rw [params4Fast_n] at h1 h2
  omega

theorem params4Fast_Γ : params4Fast.Γ = 20 := by
  rw [params4Fast.Γ_eq, params4Fast_x, params4Fast_Δ]
  norm_num

theorem params4Fast_viewClock (v : ℕ) : params4Fast.viewClock v = 20 * (v : ℝ) := by
  have h := params4Fast.viewClock_add 0 v
  rw [zero_add, params4Fast.viewClock_zero, zero_add, params4Fast_Γ] at h
  linarith

theorem params4Fast_isInitial_iff (v : ℕ) : params4Fast.IsInitial v ↔ 3 ∣ v := by
  rw [params4Fast.isInitial_iff_dvd, params4Fast_k]

/-- Shared `nonZeno` helper: any affine lower bound `a * v - b` with `a > 0` eventually exceeds `τ`.
-/
theorem exists_nat_gt_affine {a b τ : ℝ} (ha : 0 < a) :
    ∃ V : ℕ, ∀ v : ℕ, V ≤ v → τ < a * (v : ℝ) - b := by
  obtain ⟨V, hV⟩ := exists_nat_gt ((τ + b) / a)
  refine ⟨V, fun v hv => ?_⟩
  have hv' : (V : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have h1 : τ + b < (V : ℝ) * a := (div_lt_iff₀ ha).mp hV
  nlinarith

/-! ### Witness 1: Byzantine Execution (`n = 4, t = 1, f = 1, B = {3}, Δ = 1, δ = 1, GST = 2`) -/

private noncomputable def byzRawTrace : RawTrace params4 where
  byzantine := {3}
  gst := 2
  δ := 1
  initClock := fun _ => 0
  viewMsgSent := fun _ v => if params4.IsInitial v then some (2 * (v : ℝ)) else none
  viewMsgRecv := fun _ v =>
    if params4.IsInitial v ∧ params4.lead v ≠ 3 then some (2 * (v : ℝ) + 1 / 4) else none
  vcSent := fun v =>
    if params4.IsInitial v ∧ params4.lead v ≠ 3 then some (2 * (v : ℝ) + 1 / 4) else none
  vcRecv := fun _ v =>
    if params4.IsInitial v ∧ params4.lead v ≠ 3 then some (2 * (v : ℝ) + 1 / 2) else none
  qcProd := fun v => if params4.lead v ≠ 3 then some (2 * (v : ℝ) + 3 / 2) else none
  qcRecv := fun _ v => if params4.lead v ≠ 3 then some (2 * (v : ℝ) + 2) else none
  nonZeno := fun τ => by
    obtain ⟨V, hV⟩ := exists_nat_gt_affine (a := (2 : ℝ)) (b := 0) (τ := τ) (by norm_num)
    refine ⟨V, ?_, ?_, ?_⟩
    · intro p v hv r hr
      split_ifs at hr with h
      · injection hr with hr; have := hV v hv; linarith
    · intro p v hv r hr
      split_ifs at hr with h
      · injection hr with hr; have := hV v hv; linarith
    · intro v hv r hr
      split_ifs at hr with h
      · injection hr with hr; have := hV v hv; linarith

private theorem byzRawTrace_clock (p : Fin params4.n) (τ : ℝ) :
    byzRawTrace.clock p τ = τ := by
  apply le_antisymm
  · rcases byzRawTrace.clock_attained p τ with h | ⟨u, r, hvc, _, h⟩ | ⟨u, r, hqc, _, h⟩
    · change byzRawTrace.clock p τ = 0 + τ at h; linarith
    · change (if params4.IsInitial u ∧ params4.lead u ≠ 3 then some (2 * (u : ℝ) + 1 / 2)
        else none) = some r at hvc
      split_ifs at hvc with hcond
      · injection hvc with hr
        rw [params4_viewClock, ← hr] at h
        linarith
    · change (if params4.lead u ≠ 3 then some (2 * (u : ℝ) + 2) else none) = some r at hqc
      split_ifs at hqc with hcond
      · injection hqc with hr
        rw [params4_viewClock, ← hr] at h
        push_cast at h
        linarith
  · have h := byzRawTrace.initClock_add_le_clock p τ
    change 0 + τ ≤ byzRawTrace.clock p τ at h
    linarith

private theorem byzRawTrace_reachTime (p : Fin params4.n) (v : ℕ) :
    byzRawTrace.reachTime p v = 2 * (v : ℝ) := by
  apply le_antisymm
  · refine byzRawTrace.reachTime_le_of_clock_ge (by positivity) ?_
    rw [byzRawTrace_clock, params4_viewClock]
  · have h := byzRawTrace.viewClock_le_clock_reachTime p v
    rw [byzRawTrace_clock, params4_viewClock] at h
    exact h

private theorem byzRawTrace_view_init (p : Fin params4.n) {v : ℕ} (hv : params4.IsInitial v) :
    byzRawTrace.view p (2 * (v : ℝ)) = some v := by
  have hclk : params4.viewClock v ≤ byzRawTrace.clock p (2 * (v : ℝ)) := by
    rw [byzRawTrace_clock, params4_viewClock]
  obtain ⟨w, hw, hvw⟩ := byzRawTrace.le_view_of_isInitial_clock_le hv hclk
  have hge := byzRawTrace.view_eq_some_clock_ge hw
  rw [byzRawTrace_clock, params4_viewClock] at hge
  have hw_le : w ≤ v := by exact_mod_cast (show (w : ℝ) ≤ (v : ℝ) by linarith)
  have hweq : w = v := le_antisymm hw_le hvw
  rwa [hweq] at hw

private theorem byzRawTrace_view_honest (p : Fin params4.n) {v : ℕ} (hlead : params4.lead v ≠ 3)
    {τ : ℝ} (hlo : 2 * (v : ℝ) ≤ τ) (hhi : τ < 2 * (v : ℝ) + 2) :
    byzRawTrace.view p τ = some v := by
  by_cases hv : params4.IsInitial v
  · have hclk : params4.viewClock v ≤ byzRawTrace.clock p τ := by
      rw [byzRawTrace_clock, params4_viewClock]; exact hlo
    obtain ⟨w, hw, hvw⟩ := byzRawTrace.le_view_of_isInitial_clock_le hv hclk
    have hge := byzRawTrace.view_eq_some_clock_ge hw
    rw [byzRawTrace_clock, params4_viewClock] at hge
    have hw_lt : w < v + 1 := by
      exact_mod_cast (show (w : ℝ) < ((v + 1 : ℕ) : ℝ) by push_cast; linarith)
    have hweq : w = v := by omega
    rwa [hweq] at hw
  · have hv_pos : 0 < v := by
      by_contra h0
      have hv0 : v = 0 := by omega
      subst hv0
      exact hv params4.isInitial_zero
    have hlead_pred : params4.lead (v - 1) ≠ 3 := by
      have hsame : params4.lead (v - 1) = params4.lead v := by
        ext
        rw [params4.lead_val, params4.lead_val]
        rw [params4_isInitial_iff] at hv
        rw [params4_k]
        have hdiv : (v - 1) / 3 = v / 3 := by omega
        rw [hdiv]
      rwa [hsame]
    have hqc : byzRawTrace.qcRecv p (v - 1) = some (2 * ((v - 1 : ℕ) : ℝ) + 2) := by
      change (if params4.lead (v - 1) ≠ 3 then some (2 * ((v - 1 : ℕ) : ℝ) + 2) else none) = _
      simp [hlead_pred]
    have hr_le : 2 * ((v - 1 : ℕ) : ℝ) + 2 ≤ τ := by
      have hcast : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by
        exact_mod_cast (show v - 1 + 1 = v by omega)
      linarith
    obtain ⟨w, hw, hvw⟩ := byzRawTrace.le_view_of_qcRecv hqc hr_le
    have hge := byzRawTrace.view_eq_some_clock_ge hw
    rw [byzRawTrace_clock, params4_viewClock] at hge
    have hw_lt : w < v + 1 := by
      exact_mod_cast (show (w : ℝ) < ((v + 1 : ℕ) : ℝ) by push_cast; linarith)
    have hweq : w = v := by omega
    rwa [hweq] at hw

/-- Concrete non-degenerate Byzantine `FeverExecution` with `n = 4, t = 1, f = 1`
(`byzantine = {3}`), `k = 3, Δ = 1, x = 2, δ = 1, gst = 2`. -/
noncomputable def byzantineExecution : FeverExecution params4 where
  toRawTrace := byzRawTrace
  hbyz := by
    change ({3} : Finset (Fin params4.n)).card ≤ params4.t
    rw [Finset.card_singleton, params4_t]
  hgst := by change (0 : ℝ) ≤ 2; norm_num
  hδ_pos := by change (0 : ℝ) < 1; norm_num
  hδ_le := by change (1 : ℝ) ≤ params4.Δ; rw [params4_Δ]
  hinit_le := fun _ _ => by change (0 : ℝ) ≤ 0; norm_num
  hinit_zero := ⟨0, by decide, rfl⟩
  hinit_sync := by
    rw [partialClockSync_iff]
    intro p _
    have hsub : ({0, 1} : Finset (Fin params4.n)) ⊆
        Finset.univ.filter fun q =>
          q ∉ byzRawTrace.byzantine ∧
            byzRawTrace.initClock p - params4.Γ ≤ byzRawTrace.initClock q := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, params4_Γ]
      rcases hq with rfl | rfl
      · exact ⟨by decide, by change (0 : ℝ) - 2 ≤ 0; norm_num⟩
      · exact ⟨by decide, by change (0 : ℝ) - 2 ≤ 0; norm_num⟩
    have hcard := Finset.card_le_card hsub
    have h2 : ({0, 1} : Finset (Fin params4.n)).card = 2 := by decide
    rw [params4_t]; omega
  hviewMsgSent_valid := fun _ v ts h => by
    change (if params4.IsInitial v then some (2 * (v : ℝ)) else none) = some ts at h
    split_ifs at h with hv
    · injection h with hts; exact ⟨by rw [← hts]; positivity, hv⟩
  hvcSent_valid := fun v ts h => by
    change (if params4.IsInitial v ∧ params4.lead v ≠ 3 then some (2 * (v : ℝ) + 1 / 4)
      else none) = some ts at h
    split_ifs at h with hv
    · injection h with hts; exact ⟨by rw [← hts]; positivity, hv.1⟩
  hvcRecv_valid := fun _ v r h => by
    change (if params4.IsInitial v ∧ params4.lead v ≠ 3 then some (2 * (v : ℝ) + 1 / 2)
      else none) = some r at h
    split_ifs at h with hv
    · injection h with hr; exact ⟨by rw [← hr]; positivity, hv.1⟩
  hqcProd_nonneg := fun v tp h => by
    change (if params4.lead v ≠ 3 then some (2 * (v : ℝ) + 3 / 2) else none) = some tp at h
    split_ifs at h with hv
    · injection h with htp; rw [← htp]; positivity
  hqcRecv_nonneg := fun _ v r h => by
    change (if params4.lead v ≠ 3 then some (2 * (v : ℝ) + 2) else none) = some r at h
    split_ifs at h with hv
    · injection h with hr; rw [← hr]; positivity
  hviewMsg_rule := fun p v ts _ => by
    constructor
    · intro h
      change (if params4.IsInitial v then some (2 * (v : ℝ)) else none) = some ts at h
      split_ifs at h with hv
      · injection h with hts
        refine ⟨hv, ?_, ?_⟩
        · rw [byzRawTrace_reachTime, hts]
        · rw [← hts]; exact byzRawTrace_view_init p hv
    · rintro ⟨hv, hts, _⟩
      rw [byzRawTrace_reachTime] at hts
      change (if params4.IsInitial v then some (2 * (v : ℝ)) else none) = some ts
      simp [hv, hts]
  hviewMsg_delivery := fun p v ts _ hlead hsent => by
    change params4.lead v ∉ ({3} : Finset (Fin params4.n)) at hlead
    rw [Finset.mem_singleton] at hlead
    change (if params4.IsInitial v then some (2 * (v : ℝ)) else none) = some ts at hsent
    split_ifs at hsent with hv
    · injection hsent with hts
      refine ⟨2 * (v : ℝ) + 1 / 4, ?_, by linarith, ?_⟩
      · change (if params4.IsInitial v ∧ params4.lead v ≠ 3 then some (2 * (v : ℝ) + 1 / 4)
          else none) = _
        simp [hv, hlead]
      · change 2 * (v : ℝ) + 1 / 4 ≤ max 2 ts + 1
        have := le_max_right (2 : ℝ) ts; linarith
  hviewMsg_auth := fun p v trv _ hlead hrecv => by
    change params4.lead v ∉ ({3} : Finset (Fin params4.n)) at hlead
    rw [Finset.mem_singleton] at hlead
    change (if params4.IsInitial v ∧ params4.lead v ≠ 3 then some (2 * (v : ℝ) + 1 / 4)
      else none) = some trv at hrecv
    split_ifs at hrecv with hcond
    · injection hrecv with htrv
      refine ⟨2 * (v : ℝ), ?_, by linarith⟩
      change (if params4.IsInitial v then some (2 * (v : ℝ)) else none) = _
      simp [hcond.1]
  hvc_form := fun v S τ hv hlead hSc hS => by
    change params4.lead v ∉ ({3} : Finset (Fin params4.n)) at hlead
    rw [Finset.mem_singleton] at hlead
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [params4_t] at hSc; omega)
    obtain ⟨q, hqS⟩ := hSne
    obtain ⟨trv, hrecv, htrv_le⟩ := hS q hqS
    change (if params4.IsInitial v ∧ params4.lead v ≠ 3 then some (2 * (v : ℝ) + 1 / 4)
      else none) = some trv at hrecv
    split_ifs at hrecv with hcond
    · injection hrecv with htrv
      refine ⟨2 * (v : ℝ) + 1 / 4, ?_, by linarith⟩
      change (if params4.IsInitial v ∧ params4.lead v ≠ 3 then some (2 * (v : ℝ) + 1 / 4)
        else none) = _
      simp [hv, hlead]
  hvc_broadcast := fun v ts hlead hvc => by
    change params4.lead v ∉ ({3} : Finset (Fin params4.n)) at hlead
    rw [Finset.mem_singleton] at hlead
    change (if params4.IsInitial v ∧ params4.lead v ≠ 3 then some (2 * (v : ℝ) + 1 / 4)
      else none) = some ts at hvc
    split_ifs at hvc with hcond
    · injection hvc with hts
      refine ⟨⟨Finset.univ,
        by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
        fun q _ => ⟨2 * (v : ℝ) + 1 / 4, by
          change (if params4.IsInitial v ∧ params4.lead v ≠ 3 then some (2 * (v : ℝ) + 1 / 4)
            else none) = _
          simp [hcond], by linarith⟩⟩,
        fun q _ => ⟨2 * (v : ℝ) + 1 / 2, by
          change (if params4.IsInitial v ∧ params4.lead v ≠ 3 then some (2 * (v : ℝ) + 1 / 2)
            else none) = _
          simp [hcond], ?_⟩⟩
      change 2 * (v : ℝ) + 1 / 2 ≤ max 2 ts + 1
      have := le_max_right (2 : ℝ) ts; linarith
  hvc_unforgeable := fun p v r _ hvc => by
    change (if params4.IsInitial v ∧ params4.lead v ≠ 3 then some (2 * (v : ℝ) + 1 / 2)
      else none) = some r at hvc
    split_ifs at hvc with hcond
    · injection hvc with hr
      refine ⟨Finset.univ,
        by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
        fun q _ _ => ⟨2 * (v : ℝ), by positivity, by linarith, byzRawTrace_view_init q hcond.1⟩⟩
  hqc_unforgeable := fun p v r _ hqc => by
    change (if params4.lead v ≠ 3 then some (2 * (v : ℝ) + 2) else none) = some r at hqc
    split_ifs at hqc with hlead
    · injection hqc with hr
      refine ⟨Finset.univ,
        by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
        fun q _ _ => ⟨2 * (v : ℝ) + 1, by positivity, by linarith,
          byzRawTrace_view_honest q hlead (by linarith) (by linarith)⟩⟩
  hqc_honest_origin := fun p v r _ hlead hqc => by
    change params4.lead v ∉ ({3} : Finset (Fin params4.n)) at hlead
    rw [Finset.mem_singleton] at hlead
    change (if params4.lead v ≠ 3 then some (2 * (v : ℝ) + 2) else none) = some r at hqc
    split_ifs at hqc with hcond
    · injection hqc with hr
      refine ⟨2 * (v : ℝ) + 3 / 2, ?_, by linarith⟩
      change (if params4.lead v ≠ 3 then some (2 * (v : ℝ) + 3 / 2) else none) = _
      simp [hcond]
    · exact absurd hlead hcond
  hqc_prod_valid := fun v tp hlead hprod => by
    change params4.lead v ∉ ({3} : Finset (Fin params4.n)) at hlead
    rw [Finset.mem_singleton] at hlead
    change (if params4.lead v ≠ 3 then some (2 * (v : ℝ) + 3 / 2) else none) = some tp at hprod
    split_ifs at hprod with hcond
    · injection hprod with htp
      refine ⟨⟨Finset.univ,
        by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
        fun q _ _ => ⟨2 * (v : ℝ) + 1, by positivity, by linarith,
          byzRawTrace_view_honest q hcond (by linarith) (by linarith)⟩⟩,
        fun q _ => ⟨2 * (v : ℝ) + 2, by
          change (if params4.lead v ≠ 3 then some (2 * (v : ℝ) + 2) else none) = _
          simp [hcond], by linarith, ?_⟩⟩
      change 2 * (v : ℝ) + 2 ≤ max 2 tp + 1
      have := le_max_right (2 : ℝ) tp; linarith
    · exact absurd hlead hcond
  hview_completion := fun v τ Q hlead hτ_gst hQc _ hstay => by
    change params4.lead v ∉ ({3} : Finset (Fin params4.n)) at hlead
    rw [Finset.mem_singleton] at hlead
    have hbound : 2 * (v : ℝ) + 2 ≤ τ + params4.x * byzRawTrace.δ := by
      by_cases hle : 2 * (v : ℝ) + 2 ≤ τ
      · rw [params4_x]; change 2 * (v : ℝ) + 2 ≤ τ + 2 * 1; linarith
      · push Not at hle
        have hQne : Q.Nonempty := Finset.card_pos.mp
          (by change 4 - params4.t ≤ Q.card at hQc; rw [params4_t] at hQc; omega)
        obtain ⟨q, hqQ⟩ := hQne
        have hvq := hstay q hqQ τ (le_refl _)
          (by rw [params4_x]; change τ < τ + 2 * 1; linarith)
          (fun r hr => by
            change (if params4.lead v ≠ 3 then some (2 * (v : ℝ) + 2) else none) = some r at hr
            split_ifs at hr with hcond
            · injection hr with hreq; linarith
            · exact absurd hlead hcond)
        have hclk := byzRawTrace.view_eq_some_clock_ge hvq
        rw [byzRawTrace_clock, params4_viewClock] at hclk
        rw [params4_x]; change 2 * (v : ℝ) + 2 ≤ τ + 2 * 1; linarith
    refine ⟨2 * (v : ℝ) + 3 / 2, ?_, by linarith, fun q _ => ⟨2 * (v : ℝ) + 2, ?_, hbound⟩⟩
    · change (if params4.lead v ≠ 3 then some (2 * (v : ℝ) + 3 / 2) else none) = _; simp [hlead]
    · change (if params4.lead v ≠ 3 then some (2 * (v : ℝ) + 2) else none) = _; simp [hlead]

/-- Joint non-vacuity theorem for Byzantine Fever executions (`f = 1 > 0`): simultaneously inhabits
`FeverExecution`, `HasStartedByGST`, `theorem1_fever`, `lemma5_latency_pos_faults`, and
`section5_1_consecutive_honest_leaders` across a Byzantine leader (`f* = 1`). -/
theorem nonvacuity_theorem1_byzantine :
    byzantineExecution.toRawTrace.actualFaults = 1 ∧
    byzantineExecution.HasStartedByGST ∧
    (byzantineExecution.tStar - byzantineExecution.gst ≤
      3 * (params4.k : ℝ) * params4.x * params4.Δ *
        (byzantineExecution.toRawTrace.actualFaults : ℝ) +
      (3 * params4.x + 6) * byzantineExecution.δ) ∧
    (∃ tp tp', byzantineExecution.qcProd 6 = some tp ∧
      byzantineExecution.qcProd 12 = some tp' ∧
      ∀ V, byzantineExecution.toRawTrace.feverWordCount (tp + byzantineExecution.δ) tp' V ≤
        5 * params4.n) := by
  have hf1 : byzantineExecution.toRawTrace.actualFaults = 1 := by
    rw [byzantineExecution.toRawTrace.actualFaults_eq]
    change ({3} : Finset (Fin params4.n)).card = 1
    exact Finset.card_singleton 3
  have hstart : byzantineExecution.HasStartedByGST :=
    byzantineExecution.hasStartedByGST_of_Γ_le_gst (by rw [params4_Γ]; change (2 : ℝ) ≤ 2; rfl)
  have ht1 := byzantineExecution.theorem1_fever hstart
  have h3val : (3 : Fin params4.n).val = 3 := by decide
  have h6_init : params4.IsInitial 6 := by rw [params4_isInitial_iff]; norm_num
  have h6_lead : params4.lead 6 ∉ byzantineExecution.byzantine := by
    change params4.lead 6 ∉ ({3} : Finset (Fin params4.n))
    rw [Finset.mem_singleton]
    intro h
    have hv := congrArg Fin.val h
    rw [params4.lead_val, h3val] at hv
    change 6 / 3 % 4 = 3 at hv
    norm_num at hv
  have h9_byz : ∀ j, 1 ≤ j → j ≤ 1 →
      params4.lead (6 + j * params4.k) ∈ byzantineExecution.byzantine := by
    intro j hj1 hj2
    have hj : j = 1 := by omega
    subst hj
    change params4.lead (6 + 1 * params4.k) ∈ ({3} : Finset (Fin params4.n))
    rw [Finset.mem_singleton]
    ext
    rw [params4.lead_val, h3val]
    change (6 + 1 * 3) / 3 % 4 = 3
    norm_num
  have h12_lead : params4.lead (6 + (1 + 1) * params4.k) ∉ byzantineExecution.byzantine := by
    change params4.lead (6 + (1 + 1) * params4.k) ∉ ({3} : Finset (Fin params4.n))
    rw [Finset.mem_singleton]
    intro h
    have hv := congrArg Fin.val h
    rw [params4.lead_val, h3val] at hv
    change (6 + (1 + 1) * 3) / 3 % 4 = 3 at hv
    norm_num at hv
  have hgst6 : byzantineExecution.gst ≤ byzantineExecution.tView 6 := by
    obtain ⟨p, _, hp⟩ := byzantineExecution.exists_correct_reachTime_eq_tView 6
    rw [← hp]
    change (2 : ℝ) ≤ byzRawTrace.reachTime p 6
    rw [byzRawTrace_reachTime]
    norm_num
  obtain ⟨tp, tp', hprod6, hprod12, _, hwc⟩ :=
    byzantineExecution.section5_1_consecutive_honest_leaders h6_init h6_lead hgst6 h12_lead h9_byz
  have h12 : 6 + (1 + 1) * params4.k = 12 := by rw [params4_k]
  rw [h12] at hprod12
  exact ⟨hf1, hstart, ht1.2.2.2.2, tp, tp', hprod6, hprod12, hwc⟩

/-! ### Witness 2: Optimistic-Delay Execution (`n = 4, f = 0, Δ = 10, δ = 1 ≪ Δ, GST = 20`) -/

private noncomputable def optRawTrace : RawTrace params4Fast where
  byzantine := ∅
  gst := 20
  δ := 1
  initClock := fun _ => 0
  viewMsgSent := fun _ v => if params4Fast.IsInitial v then some (2 * (v : ℝ)) else none
  viewMsgRecv := fun _ v => if params4Fast.IsInitial v then some (2 * (v : ℝ) + 1 / 4) else none
  vcSent := fun v => if params4Fast.IsInitial v then some (2 * (v : ℝ) + 1 / 4) else none
  vcRecv := fun _ v => if params4Fast.IsInitial v then some (2 * (v : ℝ) + 1 / 2) else none
  qcProd := fun v => some (2 * (v : ℝ) + 3 / 2)
  qcRecv := fun _ v => some (2 * (v : ℝ) + 2)
  nonZeno := fun τ => by
    obtain ⟨V, hV⟩ := exists_nat_gt_affine (a := (2 : ℝ)) (b := 0) (τ := τ) (by norm_num)
    refine ⟨V, ?_, ?_, ?_⟩
    · intro p v hv r hr
      split_ifs at hr with h
      · injection hr with hr; have := hV v hv; linarith
    · intro p v hv r hr
      injection hr with hr; have := hV v hv; linarith
    · intro v hv r hr
      injection hr with hr; have := hV v hv; linarith

private theorem optRawTrace_clock_interval (p : Fin params4Fast.n) {v : ℕ} {τ : ℝ}
    (hlo : 2 * (v : ℝ) ≤ τ) (hhi : τ < 2 * (v : ℝ) + 2) :
    optRawTrace.clock p τ = 18 * (v : ℝ) + τ := by
  apply le_antisymm
  · rcases optRawTrace.clock_attained p τ with h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
    · change optRawTrace.clock p τ = 0 + τ at h
      have hv0 : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      linarith
    · change (if params4Fast.IsInitial u then some (2 * (u : ℝ) + 1 / 2) else none) = some r at hvc
      split_ifs at hvc with hcond
      · injection hvc with hreq
        rw [params4Fast_viewClock, ← hreq] at h
        have hu_le : u ≤ v := by
          have : (u : ℝ) < ((v + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hlt : u < v + 1 := by exact_mod_cast this
          omega
        have hu_r : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast hu_le
        linarith
    · change some (2 * (u : ℝ) + 2) = some r at hqc
      injection hqc with hreq
      rw [params4Fast_viewClock, ← hreq] at h
      have hu_le : u + 1 ≤ v := by
        have : ((u + 1 : ℕ) : ℝ) < ((v + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hlt : u + 1 < v + 1 := by exact_mod_cast this
        omega
      have hu_r : ((u + 1 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hu_le
      push_cast at h hu_r
      linarith
  · rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · have h := optRawTrace.initClock_add_le_clock p τ
      change 0 + τ ≤ optRawTrace.clock p τ at h
      simp only [Nat.cast_zero, mul_zero, zero_add]; linarith
    · have hqc : optRawTrace.qcRecv p (v - 1) = some (2 * ((v - 1 : ℕ) : ℝ) + 2) := rfl
      have hcast : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by
        exact_mod_cast (show v - 1 + 1 = v by omega)
      have h := optRawTrace.qc_le_clock hqc (by linarith)
      rw [params4Fast_viewClock] at h
      push_cast at h
      linarith

private theorem optRawTrace_clock_lt (p : Fin params4Fast.n) {v : ℕ} {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hlt : τ < 2 * (v : ℝ)) :
    optRawTrace.clock p τ < params4Fast.viewClock v := by
  set m := Nat.floor (τ / 2)
  have hm_le : (m : ℝ) ≤ τ / 2 := Nat.floor_le (by linarith)
  have hm_lt : τ / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (τ / 2)
  have hclk := optRawTrace_clock_interval p (v := m) (by linarith) (by linarith)
  have hm_lt_v : m < v := by
    have : (m : ℝ) < (v : ℝ) := by linarith
    exact_mod_cast this
  have hmv : (m : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast (show m + 1 ≤ v by omega)
  rw [hclk, params4Fast_viewClock]
  linarith

private theorem optRawTrace_reachTime (p : Fin params4Fast.n) (v : ℕ) :
    optRawTrace.reachTime p v = 2 * (v : ℝ) := by
  apply le_antisymm
  · refine optRawTrace.reachTime_le_of_clock_ge (by positivity) ?_
    rw [optRawTrace_clock_interval p (le_refl _) (by linarith), params4Fast_viewClock]
    linarith
  · by_contra hlt
    push Not at hlt
    have h1 := optRawTrace.viewClock_le_clock_reachTime p v
    have h2 := optRawTrace_clock_lt p (optRawTrace.reachTime_nonneg p v) hlt
    linarith

private theorem optRawTrace_view_interval (p : Fin params4Fast.n) {v : ℕ} {τ : ℝ}
    (hlo : 2 * (v : ℝ) ≤ τ) (hhi : τ < 2 * (v : ℝ) + 2) :
    optRawTrace.view p τ = some v := by
  have hclk_eq := optRawTrace_clock_interval p hlo hhi
  have hge_v : ∃ w, optRawTrace.view p τ = some w ∧ v ≤ w := by
    rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · exact optRawTrace.le_view_of_isInitial_clock_le params4Fast.isInitial_zero
        (by rw [hclk_eq, params4Fast.viewClock_zero]; linarith)
    · have hqc : optRawTrace.qcRecv p (v - 1) = some (2 * ((v - 1 : ℕ) : ℝ) + 2) := rfl
      have hcast : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by
        exact_mod_cast (show v - 1 + 1 = v by omega)
      have h := optRawTrace.le_view_of_qcRecv (τ := τ) hqc (by linarith)
      have heq : v - 1 + 1 = v := by omega
      rwa [heq] at h
  obtain ⟨w, hw, hvw⟩ := hge_v
  have hw_clk := optRawTrace.view_eq_some_clock_ge hw
  rw [hclk_eq, params4Fast_viewClock] at hw_clk
  have hw_lt : w < v + 1 := by
    have : (w : ℝ) < ((v + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hweq : w = v := by omega
  rwa [hweq] at hw

/-- Concrete non-degenerate optimistic-delay `FeverExecution` with `n = 4, t = 1, f = 0`,
`k = 3, Δ = 10, x = 2, δ = 1 ≪ Δ, gst = 20`. -/
noncomputable def optimisticExecution : FeverExecution params4Fast where
  toRawTrace := optRawTrace
  hbyz := by change (∅ : Finset (Fin params4Fast.n)).card ≤ params4Fast.t; simp
  hgst := by change (0 : ℝ) ≤ 20; norm_num
  hδ_pos := by change (0 : ℝ) < 1; norm_num
  hδ_le := by change (1 : ℝ) ≤ params4Fast.Δ; rw [params4Fast_Δ]; norm_num
  hinit_le := fun _ _ => by change (0 : ℝ) ≤ 0; norm_num
  hinit_zero := ⟨0, by change (0 : Fin params4Fast.n) ∉ (∅ : Finset _); simp, rfl⟩
  hinit_sync := by
    rw [partialClockSync_iff]
    intro p _
    have heq : (Finset.univ.filter fun q : Fin params4Fast.n =>
        q ∉ optRawTrace.byzantine ∧
          optRawTrace.initClock p - params4Fast.Γ ≤ optRawTrace.initClock q) = Finset.univ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, params4Fast_Γ, iff_true]
      exact ⟨by change q ∉ (∅ : Finset _); simp, by change (0 : ℝ) - 20 ≤ 0; norm_num⟩
    rw [heq, Finset.card_univ, Fintype.card_fin, params4Fast_n, params4Fast_t]; omega
  hviewMsgSent_valid := fun _ v ts h => by
    change (if params4Fast.IsInitial v then some (2 * (v : ℝ)) else none) = some ts at h
    split_ifs at h with hv
    · injection h with hts; exact ⟨by rw [← hts]; positivity, hv⟩
  hvcSent_valid := fun v ts h => by
    change (if params4Fast.IsInitial v then some (2 * (v : ℝ) + 1 / 4) else none) = some ts at h
    split_ifs at h with hv
    · injection h with hts; exact ⟨by rw [← hts]; positivity, hv⟩
  hvcRecv_valid := fun _ v r h => by
    change (if params4Fast.IsInitial v then some (2 * (v : ℝ) + 1 / 2) else none) = some r at h
    split_ifs at h with hv
    · injection h with hr; exact ⟨by rw [← hr]; positivity, hv⟩
  hqcProd_nonneg := fun v tp h => by
    change some (2 * (v : ℝ) + 3 / 2) = some tp at h
    injection h with htp; rw [← htp]; positivity
  hqcRecv_nonneg := fun _ v r h => by
    change some (2 * (v : ℝ) + 2) = some r at h
    injection h with hr; rw [← hr]; positivity
  hviewMsg_rule := fun p v ts _ => by
    constructor
    · intro h
      change (if params4Fast.IsInitial v then some (2 * (v : ℝ)) else none) = some ts at h
      split_ifs at h with hv
      · injection h with hts
        refine ⟨hv, ?_, ?_⟩
        · rw [optRawTrace_reachTime, hts]
        · rw [← hts]; exact optRawTrace_view_interval p (le_refl _) (by linarith)
    · rintro ⟨hv, hts, _⟩
      rw [optRawTrace_reachTime] at hts
      change (if params4Fast.IsInitial v then some (2 * (v : ℝ)) else none) = some ts
      simp [hv, hts]
  hviewMsg_delivery := fun p v ts _ _ hsent => by
    change (if params4Fast.IsInitial v then some (2 * (v : ℝ)) else none) = some ts at hsent
    split_ifs at hsent with hv
    · injection hsent with hts
      refine ⟨2 * (v : ℝ) + 1 / 4, ?_, by linarith, ?_⟩
      · change (if params4Fast.IsInitial v then some (2 * (v : ℝ) + 1 / 4) else none) = _
        simp [hv]
      · change 2 * (v : ℝ) + 1 / 4 ≤ max 20 ts + 1
        have := le_max_right (20 : ℝ) ts; linarith
  hviewMsg_auth := fun p v trv _ _ hrecv => by
    change (if params4Fast.IsInitial v then some (2 * (v : ℝ) + 1 / 4) else none) =
      some trv at hrecv
    split_ifs at hrecv with hv
    · injection hrecv with htrv
      refine ⟨2 * (v : ℝ), ?_, by linarith⟩
      change (if params4Fast.IsInitial v then some (2 * (v : ℝ)) else none) = _
      simp [hv]
  hvc_form := fun v S τ hv _ hSc hS => by
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [params4Fast_t] at hSc; omega)
    obtain ⟨q, hqS⟩ := hSne
    obtain ⟨trv, hrecv, htrv_le⟩ := hS q hqS
    change (if params4Fast.IsInitial v then some (2 * (v : ℝ) + 1 / 4) else none) =
      some trv at hrecv
    simp only [hv, ite_true, Option.some.injEq] at hrecv
    refine ⟨2 * (v : ℝ) + 1 / 4, ?_, by linarith⟩
    change (if params4Fast.IsInitial v then some (2 * (v : ℝ) + 1 / 4) else none) = _
    simp [hv]
  hvc_broadcast := fun v ts _ hvc => by
    change (if params4Fast.IsInitial v then some (2 * (v : ℝ) + 1 / 4) else none) = some ts at hvc
    split_ifs at hvc with hv
    · injection hvc with hts
      refine ⟨⟨Finset.univ,
        by rw [Finset.card_univ, Fintype.card_fin, params4Fast_n, params4Fast_t]; omega,
        fun q _ => ⟨2 * (v : ℝ) + 1 / 4, by
          change (if params4Fast.IsInitial v then some (2 * (v : ℝ) + 1 / 4) else none) = _
          simp [hv], by linarith⟩⟩,
        fun q _ => ⟨2 * (v : ℝ) + 1 / 2, by
          change (if params4Fast.IsInitial v then some (2 * (v : ℝ) + 1 / 2) else none) = _
          simp [hv], ?_⟩⟩
      change 2 * (v : ℝ) + 1 / 2 ≤ max 20 ts + 1
      have := le_max_right (20 : ℝ) ts; linarith
  hvc_unforgeable := fun p v r _ hvc => by
    change (if params4Fast.IsInitial v then some (2 * (v : ℝ) + 1 / 2) else none) = some r at hvc
    split_ifs at hvc with hv
    · injection hvc with hr
      refine ⟨Finset.univ,
        by rw [Finset.card_univ, Fintype.card_fin, params4Fast_n, params4Fast_t]; omega,
        fun q _ _ => ⟨2 * (v : ℝ), by positivity, by linarith,
          optRawTrace_view_interval q (le_refl _) (by linarith)⟩⟩
  hqc_unforgeable := fun p v r _ hqc => by
    change some (2 * (v : ℝ) + 2) = some r at hqc
    injection hqc with hr
    refine ⟨Finset.univ,
      by rw [Finset.card_univ, Fintype.card_fin, params4Fast_n, params4Fast_t]; omega,
      fun q _ _ => ⟨2 * (v : ℝ) + 1, by positivity, by linarith,
        optRawTrace_view_interval q (by linarith) (by linarith)⟩⟩
  hqc_honest_origin := fun p v r _ _ hqc => by
    change some (2 * (v : ℝ) + 2) = some r at hqc
    injection hqc with hr
    exact ⟨2 * (v : ℝ) + 3 / 2, rfl, by linarith⟩
  hqc_prod_valid := fun v tp _ hprod => by
    change some (2 * (v : ℝ) + 3 / 2) = some tp at hprod
    injection hprod with htp
    refine ⟨⟨Finset.univ,
      by rw [Finset.card_univ, Fintype.card_fin, params4Fast_n, params4Fast_t]; omega,
      fun q _ _ => ⟨2 * (v : ℝ) + 1, by positivity, by linarith,
        optRawTrace_view_interval q (by linarith) (by linarith)⟩⟩,
      fun q _ => ⟨2 * (v : ℝ) + 2, rfl, by linarith, ?_⟩⟩
    change 2 * (v : ℝ) + 2 ≤ max 20 tp + 1
    have := le_max_right (20 : ℝ) tp; linarith
  hview_completion := fun v τ Q _ hτ_gst hQc _ hstay => by
    have hbound : 2 * (v : ℝ) + 2 ≤ τ + params4Fast.x * optRawTrace.δ := by
      by_cases hle : 2 * (v : ℝ) + 2 ≤ τ
      · rw [params4Fast_x]; change 2 * (v : ℝ) + 2 ≤ τ + 2 * 1; linarith
      · push Not at hle
        have hQne : Q.Nonempty := Finset.card_pos.mp
          (by change 4 - params4Fast.t ≤ Q.card at hQc; rw [params4Fast_t] at hQc; omega)
        obtain ⟨q, hqQ⟩ := hQne
        have hvq := hstay q hqQ τ (le_refl _)
          (by rw [params4Fast_x]; change τ < τ + 2 * 1; linarith)
          (fun r hr => by
            change some (2 * (v : ℝ) + 2) = some r at hr
            injection hr with hreq; linarith)
        have hclk := optRawTrace.view_eq_some_clock_ge hvq
        have h2v_le : 2 * (v : ℝ) ≤ τ := by
          by_contra hlt; push Not at hlt
          have hτ0 : 0 ≤ τ := by change (20 : ℝ) ≤ τ at hτ_gst; linarith
          have hlt' := optRawTrace_clock_lt q hτ0 hlt
          linarith
        rw [params4Fast_x]; change 2 * (v : ℝ) + 2 ≤ τ + 2 * 1; linarith
    refine ⟨2 * (v : ℝ) + 3 / 2, rfl, by linarith, fun q _ => ⟨2 * (v : ℝ) + 2, rfl, hbound⟩⟩

/-- Joint non-vacuity theorem for optimistic responsiveness (`f = 0`, `δ = 1 ≪ Δ = 10`):
simultaneously inhabits `FeverExecution`, `actualFaults = 0`, `δ < Δ`, `HasStartedByGST`,
`theorem1_f_zero`, and `t* - GST ≤ 3 / 2 < Δ`. -/
theorem nonvacuity_theorem1_optimistic :
    optimisticExecution.toRawTrace.actualFaults = 0 ∧
    optimisticExecution.δ < params4Fast.Δ ∧
    optimisticExecution.HasStartedByGST ∧
    (∀ V, optimisticExecution.toRawTrace.feverWordCount
      (optimisticExecution.gst + 2 * params4Fast.Δ) optimisticExecution.tStar V ≤
      6 * params4Fast.n) ∧
    optimisticExecution.tStar - optimisticExecution.gst ≤ 3 / 2 := by
  have hf0 : optimisticExecution.toRawTrace.actualFaults = 0 := by
    rw [optimisticExecution.toRawTrace.actualFaults_eq]
    change (∅ : Finset (Fin params4Fast.n)).card = 0; rfl
  have hstart : optimisticExecution.HasStartedByGST :=
    optimisticExecution.hasStartedByGST_of_Γ_le_gst
      (by rw [params4Fast_Γ]; change (20 : ℝ) ≤ 20; rfl)
  have htf0 := optimisticExecution.theorem1_f_zero hf0 hstart
  have hle10 : optimisticExecution.tStar ≤ 21.5 := by
    have hprod10 : optimisticExecution.qcProd 10 = some 21.5 := by
      change some (2 * (10 : ℝ) + 3 / 2) = some 21.5; norm_num
    exact optimisticExecution.tStar_le_of_qcProd (v := 10)
      (by change params4Fast.lead 10 ∉ (∅ : Finset _); simp) hprod10
      (by change (20 : ℝ) < 21.5; norm_num)
  refine ⟨hf0, by rw [params4Fast_Δ]; change (1 : ℝ) < 10; norm_num, hstart, htf0.1, ?_⟩
  change optimisticExecution.tStar - 20 ≤ 3 / 2
  linarith

/-! ### Witness 3: Section 5.2 Bounded Clock Drift Model (`n = 4, t = 1, f = 1`) -/

/-- Non-degenerate Section 5.2 bounded clock drift instance with `n = 4, t = 1, f = 1`
(`byzantine = {3}`) and the paper's exact atomic-clock parameters (`Δ₀ = 1`, `Γ = 2`, `u = 10⁻²`,
`ρ = 1 / (10⁸ years)`, `T_max = 10⁵ years`). -/
noncomputable def boundedDriftWitness : BoundedDriftModel params4 where
  byzantine := {3}
  hbyz := by
    rw [Finset.card_singleton, params4_t]
  clock := fun _ τ => τ
  ρ := 1 / (100000000 * 31557600)
  hρ_nonneg := by norm_num
  hρ_lt_one := by norm_num
  Δ₀ := 1
  hΔ₀_le := by rw [params4_Δ]
  u := 1 / 100
  hu_pos := by norm_num
  ℓ := 24
  hℓ_nonneg := by norm_num
  T_max := 100000 * 31557600
  hT_pos := by norm_num
  syncStart := fun i => (i : ℝ) * (10000 * 31557600)
  hsync_zero_nonneg := by norm_num
  hsync_zero_lt := by norm_num
  hsync_step_ge := fun i => by push_cast; linarith
  hsync_step_lt := fun i => by push_cast; linarith
  hsync_unbounded := fun τ => by
    obtain ⟨i, hi⟩ := exists_nat_gt_affine (a := (10000 * 31557600 : ℝ)) (b := 0) (τ := τ)
      (by norm_num)
    exact ⟨i, by have := hi i (le_refl i); linarith⟩
  hinit_tight := by
    rw [partialClockSync_iff]
    intro p _
    have hsub : ({0, 1} : Finset (Fin params4.n)) ⊆
        Finset.univ.filter fun q => q ∉ ({3} : Finset (Fin params4.n)) ∧ (0 : ℝ) - 1 ≤ 0 := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hq with rfl | rfl <;> exact ⟨by decide, by norm_num⟩
    have hcard := Finset.card_le_card hsub
    have h2 : ({0, 1} : Finset (Fin params4.n)).card = 2 := by decide
    rw [params4_t]; omega
  hsync_restore := fun i _ => by
    refine ⟨(i : ℝ) * (10000 * 31557600), le_refl _, by linarith, ?_⟩
    rw [partialClockSync_iff]
    intro p _
    have hsub : ({0, 1} : Finset (Fin params4.n)) ⊆
        Finset.univ.filter fun q =>
          q ∉ ({3} : Finset (Fin params4.n)) ∧
            (i : ℝ) * (10000 * 31557600) - 1 ≤ (i : ℝ) * (10000 * 31557600) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hq with rfl | rfl <;> exact ⟨by decide, by linarith⟩
    have hcard := Finset.card_le_card hsub
    have h2 : ({0, 1} : Finset (Fin params4.n)).card = 2 := by decide
    rw [params4_t]; omega
  hspread_evolution := fun τ₀ τ Γ₀ _ hle _ => by
    rw [partialClockSync_iff]
    intro p _
    have hΓu : 0 ≤ params4.Γ - (1 - 1 / (100000000 * 31557600 : ℝ)) * (1 / 100) := by
      rw [params4_Γ]; norm_num
    have hdrift : 0 ≤ 2 * (1 / (100000000 * 31557600 : ℝ)) * (τ - τ₀) := by linarith
    have hsub : ({0, 1} : Finset (Fin params4.n)) ⊆
        Finset.univ.filter fun q =>
          q ∉ ({3} : Finset (Fin params4.n)) ∧
            τ - (max Γ₀ (params4.Γ - (1 - 1 / (100000000 * 31557600 : ℝ)) * (1 / 100)) +
              2 * (1 / (100000000 * 31557600 : ℝ)) * (τ - τ₀)) ≤ τ := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmax0 : 0 ≤ max Γ₀ (params4.Γ - (1 - 1 / (100000000 * 31557600 : ℝ)) * (1 / 100)) :=
        le_trans hΓu (le_max_right _ _)
      rcases hq with rfl | rfl <;> exact ⟨by decide, by linarith⟩
    have hcard := Finset.card_le_card hsub
    have h2 : ({0, 1} : Finset (Fin params4.n)).card = 2 := by decide
    rw [params4_t]; omega

/-- Joint non-vacuity theorem for Section 5.2 bounded clock drift: `boundedDriftWitness` has
`f = 1` Byzantine processor, satisfies both atomic-clock drift budget inequalities via
`atomic_clock_drift_budget`, and maintains `PartialClockSync params4 {3} params4.Γ (clock · τ)`
for every `τ ≥ 0`. -/
theorem nonvacuity_bounded_drift :
    boundedDriftWitness.byzantine.card = 1 ∧
    ∀ τ, 0 ≤ τ →
      PartialClockSync params4 boundedDriftWitness.byzantine params4.Γ
        (fun p => boundedDriftWitness.clock p τ) := by
  have hbud := atomic_clock_drift_budget
  refine ⟨by change ({3} : Finset (Fin params4.n)).card = 1; exact Finset.card_singleton 3, ?_⟩
  exact boundedDriftWitness.partialClockSync_forever
    (by rw [params4_Γ]; exact hbud.1) (by exact hbud.2)

end Papers.arxiv_2301_09881
