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

public import Papers.arxiv_2301_09881.Witnesses

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fever: Non-Degenerate Witnesses for Random Leader Schedules and Bounded Clock Drift

This module constructs concrete, non-degenerate intended-domain witnesses for the two Section 4/5.2
trace-level extensions formalized in `Extensions.lean` and `DriftingTrace.lean` /
`DriftingExecution.lean`:

## Main definitions

* `params6`: Non-degenerate Fever parameters `n = 4, t = 1, k = 3, Δ = 1, x = 6` (`Γ = 6`),
  satisfying `(1 + ρ)/(1 - ρ) * Γ + (1 + ρ) * (x_vc + 3) * Δ < k * Γ` for `x_vc = 2`.
* `randomLeaderWitness`: Concrete `ObliviousRandomLeaderExecutions params4` coupling random
  permutation schedules `permLead3 σ` to valid `ScheduledFeverExecution` traces.
* `driftingFeverWitness`: Concrete `DriftingFeverExecution params6` with `f = 1` Byzantine
  processor (`{3}`), genuinely asymmetric hardware clock drift (`1 - ρ` vs `1 + ρ`), and
  non-vacuous VC and QC broadcasts (`qcProd` and `qcRecv` populated for every view with minimum
  QC latency `u = 1 / 2`).

## Main results

* `nonvacuity_random_leader`: Jointly inhabits `ObliviousRandomLeaderExecutions params4`,
  `expected_random_leader_latency`, and `expected_random_leader_word_complexity`.
* `nonvacuity_drifting_fever`: Jointly inhabits `DriftingFeverExecution params6` with genuine
  asymmetric drift, non-vacuous QCs (`∃ p r, qcRecv p 0 = some r`), derived `spread_evolution`,
  derived `sync_restore`, and derived global `partialClockSync_forever`.
-/

public section

namespace Papers.arxiv_2301_09881

/-! ### Witness 4: Oblivious Random-Permutation Leader Executions (`n = 4, f = 1`) -/

private noncomputable def schedRawTrace (leadFn : ℕ → Fin params4.n) : RawTrace params4 where
  byzantine := {3}
  gst := 24
  δ := 1
  initClock := fun _ => 0
  viewMsgSent := fun _ v => if params4.IsInitial v then some (2 * (v : ℝ)) else none
  viewMsgRecv := fun _ v =>
    if params4.IsInitial v ∧ leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 1 / 4) else none
  vcSent := fun v =>
    if params4.IsInitial v ∧ leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 1 / 4) else none
  vcRecv := fun _ v =>
    if params4.IsInitial v ∧ leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 1 / 2) else none
  qcProd := fun v => if leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 3 / 2) else none
  qcRecv := fun _ v => if leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 2) else none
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

private theorem schedRawTrace_clock (leadFn : ℕ → Fin params4.n) (p : Fin params4.n) (τ : ℝ) :
    (schedRawTrace leadFn).clock p τ = τ := by
  apply le_antisymm
  · rcases (schedRawTrace leadFn).clock_attained p τ with
        h | ⟨u, r, hvc, _, h⟩ | ⟨u, r, hqc, _, h⟩
    · change (schedRawTrace leadFn).clock p τ = 0 + τ at h; linarith
    · change (if params4.IsInitial u ∧ leadFn (u / 3) ≠ 3 then some (2 * (u : ℝ) + 1 / 2)
        else none) = some r at hvc
      split_ifs at hvc with hcond
      · injection hvc with hr; rw [params4_viewClock, ← hr] at h; linarith
    · change (if leadFn (u / 3) ≠ 3 then some (2 * (u : ℝ) + 2) else none) = some r at hqc
      split_ifs at hqc with hcond
      · injection hqc with hr; rw [params4_viewClock, ← hr] at h; push_cast at h; linarith
  · have h := (schedRawTrace leadFn).initClock_add_le_clock p τ
    change 0 + τ ≤ (schedRawTrace leadFn).clock p τ at h
    linarith

private theorem schedRawTrace_reachTime (leadFn : ℕ → Fin params4.n)
    (p : Fin params4.n) (v : ℕ) :
    (schedRawTrace leadFn).reachTime p v = 2 * (v : ℝ) := by
  apply le_antisymm
  · refine (schedRawTrace leadFn).reachTime_le_of_clock_ge (by positivity) ?_
    rw [schedRawTrace_clock, params4_viewClock]
  · have h := (schedRawTrace leadFn).viewClock_le_clock_reachTime p v
    rw [schedRawTrace_clock, params4_viewClock] at h
    exact h

private theorem schedRawTrace_view_init (leadFn : ℕ → Fin params4.n)
    (p : Fin params4.n) {v : ℕ} (hv : params4.IsInitial v) :
    (schedRawTrace leadFn).view p (2 * (v : ℝ)) = some v := by
  have hclk : params4.viewClock v ≤ (schedRawTrace leadFn).clock p (2 * (v : ℝ)) := by
    rw [schedRawTrace_clock, params4_viewClock]
  obtain ⟨w, hw, hvw⟩ := (schedRawTrace leadFn).le_view_of_isInitial_clock_le hv hclk
  have hge := (schedRawTrace leadFn).view_eq_some_clock_ge hw
  rw [schedRawTrace_clock, params4_viewClock] at hge
  have hw_le : w ≤ v := by exact_mod_cast (show (w : ℝ) ≤ (v : ℝ) by linarith)
  have hweq : w = v := le_antisymm hw_le hvw
  rwa [hweq] at hw

private theorem schedRawTrace_view_honest (leadFn : ℕ → Fin params4.n)
    (p : Fin params4.n) {v : ℕ} (hlead : leadFn (v / 3) ≠ 3)
    {τ : ℝ} (hlo : 2 * (v : ℝ) ≤ τ) (hhi : τ < 2 * (v : ℝ) + 2) :
    (schedRawTrace leadFn).view p τ = some v := by
  by_cases hv : params4.IsInitial v
  · have hclk : params4.viewClock v ≤ (schedRawTrace leadFn).clock p τ := by
      rw [schedRawTrace_clock, params4_viewClock]; exact hlo
    obtain ⟨w, hw, hvw⟩ := (schedRawTrace leadFn).le_view_of_isInitial_clock_le hv hclk
    have hge := (schedRawTrace leadFn).view_eq_some_clock_ge hw
    rw [schedRawTrace_clock, params4_viewClock] at hge
    have hw_lt : w < v + 1 := by
      exact_mod_cast (show (w : ℝ) < ((v + 1 : ℕ) : ℝ) by push_cast; linarith)
    have hweq : w = v := by omega
    rwa [hweq] at hw
  · have hv_pos : 0 < v := by
      by_contra h0
      have hv0 : v = 0 := by omega
      subst hv0; exact hv params4.isInitial_zero
    have hdiv : (v - 1) / 3 = v / 3 := by
      rw [params4_isInitial_iff] at hv; omega
    have hqc : (schedRawTrace leadFn).qcRecv p (v - 1) =
        some (2 * ((v - 1 : ℕ) : ℝ) + 2) := by
      change (if leadFn ((v - 1) / 3) ≠ 3 then some (2 * ((v - 1 : ℕ) : ℝ) + 2) else none) = _
      rw [hdiv]; simp [hlead]
    have hr_le : 2 * ((v - 1 : ℕ) : ℝ) + 2 ≤ τ := by
      have hcast : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by
        exact_mod_cast (show v - 1 + 1 = v by omega)
      linarith
    obtain ⟨w, hw, hvw⟩ := (schedRawTrace leadFn).le_view_of_qcRecv hqc hr_le
    have hge := (schedRawTrace leadFn).view_eq_some_clock_ge hw
    rw [schedRawTrace_clock, params4_viewClock] at hge
    have hw_lt : w < v + 1 := by
      exact_mod_cast (show (w : ℝ) < ((v + 1 : ℕ) : ℝ) by push_cast; linarith)
    have hweq : w = v := by omega
    rwa [hweq] at hw

private noncomputable def schedExecution (leadFn : ℕ → Fin params4.n) :
    ScheduledFeverExecution params4 leadFn where
  toRawTrace := schedRawTrace leadFn
  hbyz := by
    change ({3} : Finset (Fin params4.n)).card ≤ params4.t
    rw [Finset.card_singleton, params4_t]
  hgst := by change (0 : ℝ) ≤ 24; norm_num
  hδ_pos := by change (0 : ℝ) < 1; norm_num
  hδ_le := by change (1 : ℝ) ≤ params4.Δ; rw [params4_Δ]
  hinit_le := fun _ _ => by change (0 : ℝ) ≤ 0; norm_num
  hinit_zero := ⟨0, by change (0 : Fin params4.n) ∉ ({3} : Finset _); decide, rfl⟩
  hinit_sync := by
    rw [partialClockSync_iff]
    intro p _
    have hsub : ({0, 1} : Finset (Fin params4.n)) ⊆
        Finset.univ.filter fun q =>
          q ∉ (schedRawTrace leadFn).byzantine ∧
            (schedRawTrace leadFn).initClock p - params4.Γ ≤
              (schedRawTrace leadFn).initClock q := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, params4_Γ]
      change q ∉ ({3} : Finset (Fin params4.n)) ∧ (0 : ℝ) - 2 ≤ 0
      rcases hq with rfl | rfl <;> exact ⟨by decide, by norm_num⟩
    have hcard := Finset.card_le_card hsub
    have h2 : ({0, 1} : Finset (Fin params4.n)).card = 2 := by decide
    rw [params4_t]; omega
  hviewMsgSent_valid := fun _ v ts h => by
    change (if params4.IsInitial v then some (2 * (v : ℝ)) else none) = some ts at h
    split_ifs at h with hv
    · injection h with hts; exact ⟨by rw [← hts]; positivity, hv⟩
  hvcSent_valid := fun v ts h => by
    change (if params4.IsInitial v ∧ leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 1 / 4)
      else none) = some ts at h
    split_ifs at h with hv
    · injection h with hts; exact ⟨by rw [← hts]; positivity, hv.1⟩
  hvcRecv_valid := fun _ v r h => by
    change (if params4.IsInitial v ∧ leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 1 / 2)
      else none) = some r at h
    split_ifs at h with hv
    · injection h with hr; exact ⟨by rw [← hr]; positivity, hv.1⟩
  hqcProd_nonneg := fun v tp h => by
    change (if leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 3 / 2) else none) = some tp at h
    split_ifs at h with hv
    · injection h with htp; rw [← htp]; positivity
  hqcRecv_nonneg := fun _ v r h => by
    change (if leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 2) else none) = some r at h
    split_ifs at h with hv
    · injection h with hr; rw [← hr]; positivity
  hviewMsg_rule := fun p v ts _ => by
    constructor
    · intro h
      change (if params4.IsInitial v then some (2 * (v : ℝ)) else none) = some ts at h
      split_ifs at h with hv
      · injection h with hts
        refine ⟨hv, ?_, ?_⟩
        · rw [schedRawTrace_reachTime, hts]
        · rw [← hts]; exact schedRawTrace_view_init leadFn p hv
    · rintro ⟨hv, hts, _⟩
      rw [schedRawTrace_reachTime] at hts
      change (if params4.IsInitial v then some (2 * (v : ℝ)) else none) = some ts
      simp [hv, hts]
  hviewMsg_delivery := fun p v ts _ hlead hsent => by
    rw [params4_k] at hlead
    change leadFn (v / 3) ∉ ({3} : Finset (Fin params4.n)) at hlead
    rw [Finset.mem_singleton] at hlead
    change (if params4.IsInitial v then some (2 * (v : ℝ)) else none) = some ts at hsent
    split_ifs at hsent with hv
    · injection hsent with hts
      refine ⟨2 * (v : ℝ) + 1 / 4, ?_, by linarith, ?_⟩
      · change (if params4.IsInitial v ∧ leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 1 / 4)
          else none) = _
        simp [hv, hlead]
      · change 2 * (v : ℝ) + 1 / 4 ≤ max 24 ts + 1
        have := le_max_right (24 : ℝ) ts; linarith
  hviewMsg_auth := fun p v trv _ hlead hrecv => by
    rw [params4_k] at hlead
    change leadFn (v / 3) ∉ ({3} : Finset (Fin params4.n)) at hlead
    rw [Finset.mem_singleton] at hlead
    change (if params4.IsInitial v ∧ leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 1 / 4)
      else none) = some trv at hrecv
    split_ifs at hrecv with hcond
    · injection hrecv with htrv
      refine ⟨2 * (v : ℝ), ?_, by linarith⟩
      change (if params4.IsInitial v then some (2 * (v : ℝ)) else none) = _
      simp [hcond.1]
  hvc_form := fun v S τ hv hlead hSc hS => by
    rw [params4_k] at hlead
    change leadFn (v / 3) ∉ ({3} : Finset (Fin params4.n)) at hlead
    rw [Finset.mem_singleton] at hlead
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [params4_t] at hSc; omega)
    obtain ⟨q, hqS⟩ := hSne
    obtain ⟨trv, hrecv, htrv_le⟩ := hS q hqS
    change (if params4.IsInitial v ∧ leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 1 / 4)
      else none) = some trv at hrecv
    split_ifs at hrecv with hcond
    · injection hrecv with htrv
      refine ⟨2 * (v : ℝ) + 1 / 4, ?_, by linarith⟩
      change (if params4.IsInitial v ∧ leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 1 / 4)
        else none) = _
      simp [hv, hlead]
  hvc_broadcast := fun v ts hlead hvc => by
    rw [params4_k] at hlead
    change leadFn (v / 3) ∉ ({3} : Finset (Fin params4.n)) at hlead
    rw [Finset.mem_singleton] at hlead
    change (if params4.IsInitial v ∧ leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 1 / 4)
      else none) = some ts at hvc
    split_ifs at hvc with hcond
    · injection hvc with hts
      refine ⟨⟨Finset.univ,
        by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
        fun q _ => ⟨2 * (v : ℝ) + 1 / 4, by
          change (if params4.IsInitial v ∧ leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 1 / 4)
            else none) = _
          simp [hcond], by linarith⟩⟩,
        fun q _ => ⟨2 * (v : ℝ) + 1 / 2, by
          change (if params4.IsInitial v ∧ leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 1 / 2)
            else none) = _
          simp [hcond], ?_⟩⟩
      change 2 * (v : ℝ) + 1 / 2 ≤ max 24 ts + 1
      have := le_max_right (24 : ℝ) ts; linarith
  hvc_unforgeable := fun p v r _ hvc => by
    change (if params4.IsInitial v ∧ leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 1 / 2)
      else none) = some r at hvc
    split_ifs at hvc with hcond
    · injection hvc with hr
      refine ⟨Finset.univ,
        by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
        fun q _ _ => ⟨2 * (v : ℝ), by positivity, by linarith,
          schedRawTrace_view_init leadFn q hcond.1⟩⟩
  hqc_unforgeable := fun p v r _ hqc => by
    change (if leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 2) else none) = some r at hqc
    split_ifs at hqc with hlead
    · injection hqc with hr
      refine ⟨Finset.univ,
        by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
        fun q _ _ => ⟨2 * (v : ℝ) + 1, by positivity, by linarith,
          schedRawTrace_view_honest leadFn q hlead (by linarith) (by linarith)⟩⟩
  hqc_honest_origin := fun p v r _ hlead hqc => by
    rw [params4_k] at hlead
    change leadFn (v / 3) ∉ ({3} : Finset (Fin params4.n)) at hlead
    rw [Finset.mem_singleton] at hlead
    change (if leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 2) else none) = some r at hqc
    split_ifs at hqc with hcond
    · injection hqc with hr
      refine ⟨2 * (v : ℝ) + 3 / 2, ?_, by linarith⟩
      change (if leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 3 / 2) else none) = _
      simp [hcond]
    · exact absurd hlead hcond
  hqc_prod_valid := fun v tp hlead hprod => by
    rw [params4_k] at hlead
    change leadFn (v / 3) ∉ ({3} : Finset (Fin params4.n)) at hlead
    rw [Finset.mem_singleton] at hlead
    change (if leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 3 / 2) else none) = some tp at hprod
    split_ifs at hprod with hcond
    · injection hprod with htp
      refine ⟨⟨Finset.univ,
        by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
        fun q _ _ => ⟨2 * (v : ℝ) + 1, by positivity, by linarith,
          schedRawTrace_view_honest leadFn q hcond (by linarith) (by linarith)⟩⟩,
        fun q _ => ⟨2 * (v : ℝ) + 2, by
          change (if leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 2) else none) = _
          simp [hcond], by linarith, ?_⟩⟩
      change 2 * (v : ℝ) + 2 ≤ max 24 tp + 1
      have := le_max_right (24 : ℝ) tp; linarith
    · exact absurd hlead hcond
  hview_completion := fun v τ Q hlead _ hQc _ hstay => by
    rw [params4_k] at hlead
    change leadFn (v / 3) ∉ ({3} : Finset (Fin params4.n)) at hlead
    rw [Finset.mem_singleton] at hlead
    have hbound : 2 * (v : ℝ) + 2 ≤ τ + params4.x * (schedRawTrace leadFn).δ := by
      by_cases hle : 2 * (v : ℝ) + 2 ≤ τ
      · rw [params4_x]; change 2 * (v : ℝ) + 2 ≤ τ + 2 * 1; linarith
      · push Not at hle
        have hQne : Q.Nonempty := Finset.card_pos.mp
          (by change 4 - params4.t ≤ Q.card at hQc; rw [params4_t] at hQc; omega)
        obtain ⟨q, hqQ⟩ := hQne
        have hvq := hstay q hqQ τ (le_refl _)
          (by rw [params4_x]; change τ < τ + 2 * 1; linarith)
          (fun r hr => by
            change (if leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 2) else none) = some r at hr
            split_ifs at hr with hcond
            · injection hr with hreq; linarith
            · exact absurd hlead hcond)
        have hclk := (schedRawTrace leadFn).view_eq_some_clock_ge hvq
        rw [schedRawTrace_clock, params4_viewClock] at hclk
        rw [params4_x]; change 2 * (v : ℝ) + 2 ≤ τ + 2 * 1; linarith
    refine ⟨2 * (v : ℝ) + 3 / 2, ?_, by linarith, fun q _ => ⟨2 * (v : ℝ) + 2, ?_, hbound⟩⟩
    · change (if leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 3 / 2) else none) = _; simp [hlead]
    · change (if leadFn (v / 3) ≠ 3 then some (2 * (v : ℝ) + 2) else none) = _; simp [hlead]

/-- Non-degenerate `ObliviousRandomLeaderExecutions params4` witness (`byzantine = {3}`,
`gst = 24`, `e_cur = 4 ∈ [4, 8)`). -/
noncomputable def randomLeaderWitness : ObliviousRandomLeaderExecutions params4 where
  byzantine := {3}
  hbyz := by rw [Finset.card_singleton, params4_t]
  gst := 24
  hgst := by norm_num
  eCur := 4
  he_cur_lo := by rw [params4_n]
  he_cur_hi := by rw [params4_n]; omega
  exec := fun σ => schedExecution (permLead3 σ)
  hbyz_eq := fun _ => rfl
  hgst_eq := fun _ => rfl
  hgst_epoch := fun σ => by
    refine ⟨0, 12, by decide, ?_, ?_, by rw [params4_k]⟩
    · intro q _; simp [schedExecution, schedRawTrace_clock]
    · dsimp only [schedExecution]
      rw [show (24 : ℝ) = 2 * ((12 : ℕ) : ℝ) by norm_num]
      exact schedRawTrace_view_init (permLead3 σ) 0 (by rw [params4_isInitial_iff]; norm_num)

/-- Joint non-vacuity theorem for Table 1 / Section 4.1 oblivious random-permutation leader
executions: `randomLeaderWitness` has `f = 1` Byzantine processor, strict expected latency
`< 3 * k * Γ`, and strict expected word complexity `< 8 * n` over uniform random `permLead3 σ`. -/
theorem nonvacuity_random_leader :
    randomLeaderWitness.byzantine.card = 1 ∧
    (∑ σ : Fin 3 → Equiv.Perm (Fin params4.n),
        ((randomLeaderWitness.exec σ).tStar
            (by rw [randomLeaderWitness.hbyz_eq]
                exact permLead3_future _ randomLeaderWitness.hbyz σ) -
          randomLeaderWitness.gst)) /
      (Fintype.card (Fin 3 → Equiv.Perm (Fin params4.n)) : ℝ) <
      3 * (params4.k : ℝ) * params4.Γ ∧
    ∀ V,
      (∑ σ : Fin 3 → Equiv.Perm (Fin params4.n),
          ((randomLeaderWitness.exec σ).toRawTrace.scheduledFeverWordCount
            (permLead3 σ) (randomLeaderWitness.gst + 2 * params4.Δ)
            ((randomLeaderWitness.exec σ).tStar
              (by rw [randomLeaderWitness.hbyz_eq]
                  exact permLead3_future _ randomLeaderWitness.hbyz σ))
            V : ℝ)) /
        (Fintype.card (Fin 3 → Equiv.Perm (Fin params4.n)) : ℝ) <
        8 * (params4.n : ℝ) :=
  ⟨Finset.card_singleton 3, expected_random_leader_latency randomLeaderWitness,
    fun V => expected_random_leader_word_complexity randomLeaderWitness V⟩

/-! ### Witness 5: Section 5.2 Drifting Fever Execution (`n = 4, f = 1`, non-vacuous QCs) -/

/-- Non-degenerate Fever parameter instance with `n = 4, t = 1, k = 3, Δ = 1, x = 6` (`Γ = 6`),
satisfying `(x_vc + 3) * Δ < Γ` for `x_vc = 2` and `(1 + ρ)/(1 - ρ) * Γ + (1 + ρ) * (x_vc + 3) * Δ
< k * Γ`. -/
@[expose] def params6 : FeverParams where
  n := 4
  k := 3
  Δ := 1
  x := 6
  hn := by omega
  hk := by omega
  hΔ := by norm_num
  hx := by norm_num

private theorem params6_n : params6.n = 4 := rfl
private theorem params6_k : params6.k = 3 := rfl
private theorem params6_Δ : params6.Δ = 1 := rfl
private theorem params6_x : params6.x = 6 := rfl

instance instNeZeroParams6 : NeZero params6.n := ⟨by rw [params6_n]; omega⟩

private theorem params6_t : params6.t = 1 := by
  have h1 := params6.three_mul_t_lt
  have h2 := params6.n_le_three_mul_t_succ
  rw [params6_n] at h1 h2
  omega

private theorem params6_Γ : params6.Γ = 6 := by
  rw [params6.Γ_eq, params6_x, params6_Δ]
  norm_num

private theorem params6_viewClock (v : ℕ) : params6.viewClock v = 6 * (v : ℝ) := by
  have h := params6.viewClock_add 0 v
  rw [zero_add, params6.viewClock_zero, zero_add, params6_Γ] at h
  linarith

private theorem params6_isInitial_iff (v : ℕ) : params6.IsInitial v ↔ 3 ∣ v := by
  rw [params6.isInitial_iff_dvd, params6_k]

private noncomputable def driftRate : ℝ := 1 / 10000

private noncomputable def driftHwRate (p : Fin params6.n) : ℝ :=
  if p = 0 then 1 - driftRate else if p = 3 then 0 else 1 + driftRate

private theorem driftHwRate_bounds {p : Fin params6.n} (hp : p ≠ 3) :
    1 - driftRate ≤ driftHwRate p ∧ driftHwRate p ≤ 1 + driftRate := by
  unfold driftHwRate driftRate
  by_cases hp0 : p = 0
  · rw [ite_eq_left hp0]; constructor <;> norm_num
  · rw [ite_eq_right hp0, ite_eq_right hp]; constructor <;> norm_num

private theorem driftHwRate_pos {p : Fin params6.n} (hp : p ≠ 3) : 0 < driftHwRate p := by
  have h := (driftHwRate_bounds hp).1
  unfold driftRate at h; linarith

private theorem driftHwRate_le_two {p : Fin params6.n} (hp : p ≠ 3) : driftHwRate p ≤ 2 := by
  have h := (driftHwRate_bounds hp).2
  unfold driftRate at h; linarith

private noncomputable def drReachTimeVal (v : ℕ) : ℝ :=
  if v = 0 then 0 else 2 * (v : ℝ) - 1 / 4

private noncomputable def drViewMsgRecvVal (v : ℕ) : ℝ :=
  if v = 0 then 1 / 4 else 2 * (v : ℝ)

private noncomputable def drVcRecvVal (v : ℕ) : ℝ :=
  if v = 0 then 1 / 2 else 2 * (v : ℝ) + 1 / 4

private noncomputable def driftingTraceWitness : DriftingTrace params6 where
  byzantine := {3}
  hwClock := fun p τ => driftHwRate p * τ
  viewMsgSent := fun p v =>
    if 3 ∣ v ∧ p ≠ 3 then some (drReachTimeVal v) else none
  viewMsgRecv := fun p v =>
    if 3 ∣ v ∧ p ≠ 3 then some (drViewMsgRecvVal v) else none
  vcSent := fun v =>
    if 3 ∣ v then some (drViewMsgRecvVal v) else none
  vcRecv := fun _ v =>
    if 3 ∣ v then some (drVcRecvVal v) else none
  qcProd := fun v => some (2 * (v : ℝ) + 3 / 2)
  qcRecv := fun _ v => some (2 * (v : ℝ) + 7 / 4)
  nonZeno := fun τ => by
    obtain ⟨V, hV⟩ := exists_nat_gt_affine (a := (2 : ℝ)) (b := 0) (τ := τ) (by norm_num)
    refine ⟨V, ?_, ?_, ?_⟩
    · intro p u hu r hr
      split_ifs at hr with hdiv
      · injection hr with hr_eq
        have h1 := hV u hu
        unfold drVcRecvVal at hr_eq
        split_ifs at hr_eq with hu0
        · rw [hu0] at h1; norm_num at h1; linarith
        · linarith
    · intro p u hu r hr
      injection hr with hr_eq
      have h1 := hV u hu
      linarith
    · intro u hu r hr
      injection hr with hr_eq
      have h1 := hV u hu
      linarith

private theorem driftingTraceWitness_hwClock_drift (p : Fin params6.n)
    (hp : p ∉ ({3} : Finset _)) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    (1 - driftRate) * (τ₂ - τ₁) ≤
        driftingTraceWitness.hwClock p τ₂ - driftingTraceWitness.hwClock p τ₁ ∧
      driftingTraceWitness.hwClock p τ₂ - driftingTraceWitness.hwClock p τ₁ ≤
        (1 + driftRate) * (τ₂ - τ₁) := by
  rw [Finset.mem_singleton] at hp
  have hb := driftHwRate_bounds hp
  have hsub : driftingTraceWitness.hwClock p τ₂ - driftingTraceWitness.hwClock p τ₁ =
      driftHwRate p * (τ₂ - τ₁) := by
    change driftHwRate p * τ₂ - driftHwRate p * τ₁ = driftHwRate p * (τ₂ - τ₁); ring
  rw [hsub]
  have hdiff : 0 ≤ τ₂ - τ₁ := sub_nonneg.mpr hτ
  exact ⟨mul_le_mul_of_nonneg_right hb.1 hdiff, mul_le_mul_of_nonneg_right hb.2 hdiff⟩

private theorem driftingTraceWitness_clock_ge_of_view (p : Fin params6.n)
    (hp : p ≠ 3) {v : ℕ} {τ : ℝ} (hτ : drReachTimeVal v ≤ τ) :
    params6.viewClock v ≤ driftingTraceWitness.clock p τ := by
  rcases Nat.eq_zero_or_pos v with rfl | hv_pos
  · rw [params6_viewClock, Nat.cast_zero, mul_zero]
    unfold drReachTimeVal at hτ
    simp only [↓reduceIte] at hτ
    have hhw := driftingTraceWitness.hwClock_le_clock p τ
    have hr_pos := driftHwRate_pos hp
    have hhw0 : 0 ≤ driftingTraceWitness.hwClock p τ := by
      change 0 ≤ driftHwRate p * τ; positivity
    linarith
  · have hqc : driftingTraceWitness.qcRecv p (v - 1) =
        some (2 * ((v - 1 : ℕ) : ℝ) + 7 / 4) := rfl
    have hv_ne : v ≠ 0 := by omega
    unfold drReachTimeVal at hτ
    rw [ite_eq_right hv_ne] at hτ
    have hcast : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by
      exact_mod_cast (show v - 1 + 1 = v by omega)
    have hr_eq : 2 * ((v - 1 : ℕ) : ℝ) + 7 / 4 = 2 * (v : ℝ) - 1 / 4 := by linarith
    have hqc_le := driftingTraceWitness.qc_le_clock hqc
      (by linarith : 2 * ((v - 1 : ℕ) : ℝ) + 7 / 4 ≤ τ)
    have hclk_eq : params6.viewClock ((v - 1) + 1) = params6.viewClock v := by
      rw [show v - 1 + 1 = v by omega]
    have hhw_diff := (driftingTraceWitness_hwClock_drift p (by simpa)
      (by linarith : 2 * ((v - 1 : ℕ) : ℝ) + 7 / 4 ≤ τ)).1
    have hrate : 0 ≤ 1 - driftRate := by unfold driftRate; norm_num
    have hnonneg : 0 ≤ (1 - driftRate) * (τ - (2 * ((v - 1 : ℕ) : ℝ) + 7 / 4)) :=
      mul_nonneg hrate (by linarith)
    rw [hclk_eq] at hqc_le
    linarith

private theorem driftingTraceWitness_clock_lt_of_lt_reach (p : Fin params6.n)
    (hp : p ≠ 3) {v : ℕ} {τ : ℝ} (hv_pos : 0 < v) (_hτ0 : 0 ≤ τ)
    (hτ : τ < drReachTimeVal v) :
    driftingTraceWitness.clock p τ < params6.viewClock v := by
  have hv_ne : v ≠ 0 := by omega
  unfold drReachTimeVal at hτ
  rw [ite_eq_right hv_ne] at hτ
  rcases driftingTraceWitness.clock_attained p τ with
      h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
  · have hr2 := driftHwRate_le_two hp
    have hhw : driftingTraceWitness.hwClock p τ ≤ 2 * τ := by
      change driftHwRate p * τ ≤ 2 * τ; nlinarith
    have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_pos
    rw [h, params6_viewClock]
    linarith
  · dsimp only [driftingTraceWitness] at hvc
    split_ifs at hvc with hu_div
    injection hvc with hr_eq
    have hdiff := (driftingTraceWitness_hwClock_drift p (by simpa) hr).2
    have hlt : driftingTraceWitness.hwClock p τ - driftingTraceWitness.hwClock p r ≤
        2 * (τ - r) := by
      have hdr : 1 + driftRate ≤ 2 := by unfold driftRate; norm_num
      nlinarith
    unfold drVcRecvVal at hr_eq
    split_ifs at hr_eq with hu0
    · rw [hu0, params6_viewClock, Nat.cast_zero, mul_zero] at h
      have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_pos
      rw [params6_viewClock]
      linarith
    · have hu_lt : u < v := by
        have hlt_r : 2 * (u : ℝ) + 1 / 4 < 2 * (v : ℝ) - 1 / 4 := by linarith
        exact_mod_cast (show (u : ℝ) < (v : ℝ) by linarith)
      have hu_le : (u : ℝ) ≤ (v : ℝ) - 1 := by
        have h1 : ((u + 1 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show u + 1 ≤ v by omega)
        push_cast at h1; linarith
      rw [h, params6_viewClock] at *
      rw [params6_viewClock]
      linarith
  · change some (2 * (u : ℝ) + 7 / 4) = some r at hqc
    injection hqc with hr_eq
    have hdiff := (driftingTraceWitness_hwClock_drift p (by simpa) hr).2
    have hlt : driftingTraceWitness.hwClock p τ - driftingTraceWitness.hwClock p r ≤
        2 * (τ - r) := by
      have hdr : 1 + driftRate ≤ 2 := by unfold driftRate; norm_num
      nlinarith
    have hu1_lt : u + 1 < v := by
      have hlt_r : 2 * (u : ℝ) + 7 / 4 < 2 * (v : ℝ) - 1 / 4 := by linarith
      have hlt_real : ((u + 1 : ℕ) : ℝ) < (v : ℝ) := by push_cast; linarith
      exact_mod_cast hlt_real
    have hu_le : (u : ℝ) ≤ (v : ℝ) - 2 := by
      have h2 : ((u + 2 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show u + 2 ≤ v by omega)
      push_cast at h2; linarith
    rw [h, params6_viewClock] at *
    rw [params6_viewClock]
    push_cast at *
    linarith

private theorem driftingTraceWitness_reachTime (p : Fin params6.n) (hp : p ≠ 3) (v : ℕ) :
    driftingTraceWitness.reachTime p v = drReachTimeVal v := by
  have h0 : 0 ≤ drReachTimeVal v := by
    rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · unfold drReachTimeVal; simp
    · unfold drReachTimeVal
      rw [ite_eq_right (by omega)]
      have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_pos
      linarith
  apply le_antisymm
  · exact driftingTraceWitness.reachTime_le_of_clock_ge h0
      (driftingTraceWitness_clock_ge_of_view p hp (le_refl _))
  · refine driftingTraceWitness.le_reachTime_of_forall_lt
        ⟨drReachTimeVal v, h0, driftingTraceWitness_clock_ge_of_view p hp (le_refl _)⟩ ?_
    intro τ hτ0 hc
    by_contra hlt
    push Not at hlt
    rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · unfold drReachTimeVal at hlt; simp at hlt; linarith
    · have hbad := driftingTraceWitness_clock_lt_of_lt_reach p hp hv_pos hτ0 hlt
      linarith

private theorem driftingTraceWitness_view_eq (p : Fin params6.n) (hp : p ≠ 3) (v : ℕ)
    {τ : ℝ} (hlo : drReachTimeVal v ≤ τ) (hhi : τ < 2 * (v : ℝ) + 7 / 4) :
    driftingTraceWitness.view p τ = some v := by
  have hge_w : ∃ w, driftingTraceWitness.view p τ = some w ∧ v ≤ w := by
    rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · refine driftingTraceWitness.le_view_of_isInitial_clock_le params6.isInitial_zero ?_
      exact driftingTraceWitness_clock_ge_of_view p hp hlo
    · have hqc : driftingTraceWitness.qcRecv p (v - 1) =
          some (2 * ((v - 1 : ℕ) : ℝ) + 7 / 4) := rfl
      have hv_ne : v ≠ 0 := by omega
      unfold drReachTimeVal at hlo
      rw [ite_eq_right hv_ne] at hlo
      have hcast : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by
        exact_mod_cast (show v - 1 + 1 = v by omega)
      have hr_le : 2 * ((v - 1 : ℕ) : ℝ) + 7 / 4 ≤ τ := by linarith
      have hclk : params6.viewClock ((v - 1) + 1) ≤ driftingTraceWitness.clock p τ := by
        rw [show v - 1 + 1 = v by omega]
        exact driftingTraceWitness_clock_ge_of_view p hp
          (by unfold drReachTimeVal; rw [ite_eq_right hv_ne]; exact hlo)
      have hres := driftingTraceWitness.le_view_of_qcRecv_clock hqc hr_le hclk
      rwa [show v - 1 + 1 = v by omega] at hres
  obtain ⟨w, hw, hvw⟩ := hge_w
  have hw_le : w ≤ v := by
    by_contra hgt
    push Not at hgt
    have hτ0 : 0 ≤ τ := by
      rcases Nat.eq_zero_or_pos v with rfl | hv_pos
      · unfold drReachTimeVal at hlo; rw [ite_eq_left rfl] at hlo; exact hlo
      · unfold drReachTimeVal at hlo; rw [ite_eq_right (by omega)] at hlo
        have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_pos
        linarith
    have hv1_reach : 2 * (v : ℝ) + 7 / 4 = drReachTimeVal (v + 1) := by
      unfold drReachTimeVal
      rw [ite_eq_right (by omega)]
      push_cast; ring
    have hτ_lt : τ < drReachTimeVal (v + 1) := by linarith
    have hclk_lt := driftingTraceWitness_clock_lt_of_lt_reach p hp (by omega) hτ0 hτ_lt
    rcases driftingTraceWitness.view_eq_some_cases hw with ⟨_, hcw⟩ | ⟨u, r, hwu, hqc, hr⟩
    · have hle_real : params6.viewClock (v + 1) ≤ params6.viewClock w := by
        rw [params6_viewClock, params6_viewClock]
        have : ((v + 1 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show v + 1 ≤ w by omega)
        linarith
      linarith
    · change some (2 * (u : ℝ) + 7 / 4) = some r at hqc
      injection hqc with hr_eq
      have huv : v ≤ u := by omega
      have hru : 2 * (v : ℝ) + 7 / 4 ≤ 2 * (u : ℝ) + 7 / 4 := by
        have : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast huv
        linarith
      linarith
  rwa [le_antisymm hw_le hvw] at hw

/-- Non-degenerate `DriftingFeverExecution params6` with `f = 1` Byzantine processor (`{3}`),
asymmetric hardware drift (`1 - ρ` on node `0`, `1 + ρ` on nodes `1, 2`, `ρ = 1 / 10000`),
minimum QC latency `u = 1 / 2` (with **non-vacuous** QCs produced and received in every view),
and oscillating synchronous intervals `[100i, 100i + 60]`. -/
noncomputable def driftingFeverWitness : DriftingFeverExecution params6 where
  toDriftingTrace := driftingTraceWitness
  hbyz := by
    change ({3} : Finset (Fin params6.n)).card ≤ params6.t
    rw [Finset.card_singleton, params6_t]
  ρ := driftRate
  hρ_nonneg := by unfold driftRate; norm_num
  hρ_lt_one := by unfold driftRate; norm_num
  u := 1 / 2
  hu_pos := by norm_num
  xVc := 2
  hx_vc := by norm_num
  ℓ := 60
  hℓ_nonneg := by norm_num
  tMax := 110
  hT_pos := by norm_num
  syncStart := fun i => (i : ℝ) * 100
  hsync_zero_nonneg := by norm_num
  hsync_zero_lt := by norm_num
  hsync_step_ge := fun i => by push_cast; linarith
  hsync_step_lt := fun i => by push_cast; linarith
  hsync_unbounded := fun τ => by
    obtain ⟨i, hi⟩ := exists_nat_gt_affine (a := (100 : ℝ)) (b := 0) (τ := τ) (by norm_num)
    exact ⟨i, by linarith [hi i (le_refl i)]⟩
  hinit_le := fun _ _ => by change driftHwRate _ * 0 ≤ 0; rw [mul_zero]
  hinit_zero := ⟨0, by change (0 : Fin params6.n) ∉ ({3} : Finset _); decide,
    by change driftHwRate 0 * 0 = 0; ring⟩
  hviewMsgSent_valid := fun _ v ts h => by
    dsimp only [driftingTraceWitness] at h
    split_ifs at h with hv
    · injection h with hts
      have hv_nonneg : 0 ≤ drReachTimeVal v := by
        rcases Nat.eq_zero_or_pos v with rfl | hpos
        · unfold drReachTimeVal; simp
        · unfold drReachTimeVal; rw [ite_eq_right (by omega)]
          have : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hpos
          linarith
      exact ⟨by linarith, (params6_isInitial_iff v).mpr hv.1⟩
  hvcSent_valid := fun v ts h => by
    dsimp only [driftingTraceWitness] at h
    split_ifs at h with hv
    · injection h with hts
      have hv_nonneg : 0 ≤ drViewMsgRecvVal v := by
        unfold drViewMsgRecvVal; split_ifs <;> positivity
      exact ⟨by linarith, (params6_isInitial_iff v).mpr hv⟩
  hvcRecv_valid := fun _ v r h => by
    dsimp only [driftingTraceWitness] at h
    split_ifs at h with hv
    · injection h with hr
      have hr_nonneg : 0 ≤ drVcRecvVal v := by
        unfold drVcRecvVal; split_ifs <;> positivity
      exact ⟨by linarith, (params6_isInitial_iff v).mpr hv⟩
  hqcProd_nonneg := fun v tp h => by
    dsimp only [driftingTraceWitness] at h
    injection h with htp; rw [← htp]; positivity
  hqcRecv_nonneg := fun _ v r h => by
    dsimp only [driftingTraceWitness] at h
    injection h with hr; rw [← hr]; positivity
  hhwClock_drift := fun p hp _ _ _ hτ => driftingTraceWitness_hwClock_drift p hp hτ
  hinit_tight := by
    rw [partialClockSync_iff]
    intro p hp
    have hp3 : p ≠ 3 := by
      change p ∉ ({3} : Finset (Fin params6.n)) at hp
      simpa using hp
    have hclk0 : driftingTraceWitness.clock p 0 = 0 := by
      apply le_antisymm
      · apply driftingTraceWitness.clock_le_of_bounds
        · change driftHwRate p * 0 ≤ 0; rw [mul_zero]
        · intro u r hvc hr
          dsimp only [driftingTraceWitness] at hvc
          split_ifs at hvc with hmod
          · injection hvc with hr_eq
            exfalso; unfold drVcRecvVal at hr_eq; split_ifs at hr_eq <;> linarith
        · intro u r hqc hr
          change some (2 * (u : ℝ) + 7 / 4) = some r at hqc
          injection hqc with hr_eq
          have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
          linarith
      · have := driftingTraceWitness.hwClock_le_clock p 0
        change driftHwRate p * 0 ≤ _ at this; linarith
    have hsub : ({0, 1, 2} : Finset (Fin params6.n)) ⊆
        Finset.univ.filter fun q =>
          q ∉ driftingTraceWitness.byzantine ∧
            driftingTraceWitness.clock p 0 - (1 + driftRate) * params6.Δ ≤
              driftingTraceWitness.clock q 0 := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hq3 : q ≠ 3 := by rcases hq with rfl | rfl | rfl <;> decide
      have hq_corr : q ∉ driftingTraceWitness.byzantine := by
        change q ∉ ({3} : Finset (Fin params6.n)); simpa using hq3
      have hq0 : 0 ≤ driftingTraceWitness.clock q 0 := by
        have := driftingTraceWitness.hwClock_le_clock q 0
        change driftHwRate q * 0 ≤ _ at this; linarith
      have hΔ : (0 : ℝ) ≤ (1 + driftRate) * params6.Δ := by
        rw [params6_Δ]; unfold driftRate; norm_num
      exact ⟨hq_corr, by linarith⟩
    have hcard := Finset.card_le_card hsub
    have h3 : ({0, 1, 2} : Finset (Fin params6.n)).card = 3 := by decide
    rw [params6_t]; omega
  hviewMsg_rule := fun p v ts hp => by
    have hp3 : p ≠ 3 := by
      change p ∉ ({3} : Finset (Fin params6.n)) at hp
      simpa using hp
    constructor
    · intro h
      dsimp only [driftingTraceWitness] at h
      split_ifs at h with hcond
      · injection h with hts
        refine ⟨(params6_isInitial_iff v).mpr hcond.1, ?_, ?_⟩
        · rw [driftingTraceWitness_reachTime p hp3 v, hts]
        · rw [← hts]
          apply driftingTraceWitness_view_eq p hp3 v (le_refl _)
          rcases Nat.eq_zero_or_pos v with rfl | hpos
          · unfold drReachTimeVal; norm_num
          · unfold drReachTimeVal; rw [ite_eq_right (by omega)]; linarith
    · rintro ⟨hv, hts, _⟩
      rw [params6_isInitial_iff] at hv
      rw [driftingTraceWitness_reachTime p hp3 v] at hts
      dsimp only [driftingTraceWitness]
      simp [hv, hp3, hts]
  hviewMsg_auth := fun p v trv hp _ hrecv => by
    have hp3 : p ≠ 3 := by
      change p ∉ ({3} : Finset (Fin params6.n)) at hp
      simpa using hp
    dsimp only [driftingTraceWitness] at hrecv
    split_ifs at hrecv with hcond
    · injection hrecv with htrv
      refine ⟨drReachTimeVal v, ?_, ?_⟩
      · dsimp only [driftingTraceWitness]; simp [hcond.1, hp3]
      · rw [← htrv]
        rcases Nat.eq_zero_or_pos v with rfl | hpos
        · unfold drReachTimeVal drViewMsgRecvVal; norm_num
        · unfold drReachTimeVal drViewMsgRecvVal
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; linarith
  hvc_form := fun v S τ hv _ hSc hS => by
    rw [params6_isInitial_iff] at hv
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [params6_t] at hSc; omega)
    obtain ⟨q, hqS⟩ := hSne
    obtain ⟨trv, hrecv, htrv⟩ := hS q hqS
    dsimp only [driftingTraceWitness] at hrecv
    split_ifs at hrecv with hcond
    · injection hrecv with htrv_eq
      refine ⟨drViewMsgRecvVal v, ?_, by linarith⟩
      dsimp only [driftingTraceWitness]; simp [hv]
  hvc_sent_auth := fun v ts _ hvc => by
    dsimp only [driftingTraceWitness] at hvc
    split_ifs at hvc with hmod
    · injection hvc with hts
      refine ⟨{1, 2}, by rw [params6_t]; decide, fun q hqS => ?_⟩
      have hq3 : q ≠ 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
        rcases hqS with rfl | rfl <;> decide
      refine ⟨drViewMsgRecvVal v, ?_, by linarith⟩
      dsimp only [driftingTraceWitness]; simp [hmod, hq3]
  hvc_unforgeable := fun p v r _ hvc => by
    dsimp only [driftingTraceWitness] at hvc
    split_ifs at hvc with hmod
    · injection hvc with hr
      refine ⟨{0, 1}, by rw [params6_t]; decide, fun q _ hq_corr => ?_⟩
      have hq3 : q ≠ 3 := by
        change q ∉ ({3} : Finset (Fin params6.n)) at hq_corr
        simpa using hq_corr
      refine ⟨drReachTimeVal v, ?_, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos v with rfl | hpos
        · unfold drReachTimeVal; norm_num
        · unfold drReachTimeVal; rw [ite_eq_right (by omega)]
          have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hpos
          linarith
      · rw [← hr]
        rcases Nat.eq_zero_or_pos v with rfl | hpos
        · unfold drReachTimeVal drVcRecvVal; norm_num
        · unfold drReachTimeVal drVcRecvVal
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; linarith
      · apply driftingTraceWitness_view_eq q hq3 v (le_refl _)
        rcases Nat.eq_zero_or_pos v with rfl | hpos
        · unfold drReachTimeVal; norm_num
        · unfold drReachTimeVal; rw [ite_eq_right (by omega)]; linarith
  hqc_unforgeable := fun p v r _ hqc => by
    change some (2 * (v : ℝ) + 7 / 4) = some r at hqc
    injection hqc with hr
    refine ⟨{0, 1, 2}, by
        have hn := params6_n
        have ht := params6_t
        have h3 : ({0, 1, 2} : Finset (Fin params6.n)).card = 3 := by decide
        omega, fun q _ hq_corr => ?_⟩
    have hq3 : q ≠ 3 := by
      change q ∉ ({3} : Finset (Fin params6.n)) at hq_corr
      simpa using hq_corr
    refine ⟨2 * (v : ℝ) + 1 / 2, by positivity, by linarith, ?_⟩
    apply driftingTraceWitness_view_eq q hq3 v
    · rcases Nat.eq_zero_or_pos v with rfl | hpos
      · unfold drReachTimeVal; norm_num
      · unfold drReachTimeVal; rw [ite_eq_right (by omega)]; linarith
    · linarith
  hqc_min_formation_time := fun p v r _ hqc => by
    change some (2 * (v : ℝ) + 7 / 4) = some r at hqc
    injection hqc with hr
    refine ⟨2 * (v : ℝ) + 1 / 2, by positivity, by linarith, {0, 1},
      by rw [params6_t]; decide, fun q hqQ => ?_⟩
    have hq3 : q ≠ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqQ
      rcases hqQ with rfl | rfl <;> decide
    have hq_corr : q ∈ driftingTraceWitness.byzantine → False := by
      change q ∈ ({3} : Finset (Fin params6.n)) → False; simpa using hq3
    refine ⟨hq_corr, driftingTraceWitness_view_eq q hq3 v ?_ (by linarith)⟩
    rcases Nat.eq_zero_or_pos v with rfl | hpos
    · unfold drReachTimeVal; norm_num
    · unfold drReachTimeVal; rw [ite_eq_right (by omega)]; linarith
  hqc_honest_origin := fun p v r _ _ hqc => by
    change some (2 * (v : ℝ) + 7 / 4) = some r at hqc
    injection hqc with hr
    exact ⟨2 * (v : ℝ) + 3 / 2, rfl, by linarith⟩
  hqc_prod_auth := fun v tp _ hprod => by
    change some (2 * (v : ℝ) + 3 / 2) = some tp at hprod
    injection hprod with htp
    refine ⟨{0, 1, 2}, by
        have hn := params6_n
        have ht := params6_t
        have h3 : ({0, 1, 2} : Finset (Fin params6.n)).card = 3 := by decide
        omega, fun q _ hq_corr => ?_⟩
    have hq3 : q ≠ 3 := by
      change q ∉ ({3} : Finset (Fin params6.n)) at hq_corr
      simpa using hq_corr
    refine ⟨2 * (v : ℝ) + 1 / 2, by positivity, by linarith, ?_⟩
    apply driftingTraceWitness_view_eq q hq3 v
    · rcases Nat.eq_zero_or_pos v with rfl | hpos
      · unfold drReachTimeVal; norm_num
      · unfold drReachTimeVal; rw [ite_eq_right (by omega)]; linarith
    · linarith
  hviewMsg_delivery_sync := fun i p v ts hp _ hsent _ _ => by
    have hp3 : p ≠ 3 := by
      change p ∉ ({3} : Finset (Fin params6.n)) at hp
      simpa using hp
    dsimp only [driftingTraceWitness] at hsent
    split_ifs at hsent with hcond
    · injection hsent with hts
      refine ⟨drViewMsgRecvVal v, ?_, ?_, ?_⟩
      · dsimp only [driftingTraceWitness]; simp [hcond.1, hp3]
      · rw [← hts]
        rcases Nat.eq_zero_or_pos v with rfl | hpos
        · unfold drReachTimeVal drViewMsgRecvVal; norm_num
        · unfold drReachTimeVal drViewMsgRecvVal
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; linarith
      · rw [← hts, params6_Δ]
        rcases Nat.eq_zero_or_pos v with rfl | hpos
        · unfold drReachTimeVal drViewMsgRecvVal; norm_num
        · unfold drReachTimeVal drViewMsgRecvVal
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; linarith
  hvc_broadcast_sync := fun i v ts _ hvc _ _ q _ => by
    dsimp only [driftingTraceWitness] at hvc
    split_ifs at hvc with hmod
    · injection hvc with hts
      refine ⟨drVcRecvVal v, ?_, ?_, ?_⟩
      · dsimp only [driftingTraceWitness]; simp [hmod]
      · rw [← hts]
        rcases Nat.eq_zero_or_pos v with rfl | hpos
        · unfold drViewMsgRecvVal drVcRecvVal; norm_num
        · unfold drViewMsgRecvVal drVcRecvVal
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; linarith
      · rw [← hts, params6_Δ]
        rcases Nat.eq_zero_or_pos v with rfl | hpos
        · unfold drViewMsgRecvVal drVcRecvVal; norm_num
        · unfold drViewMsgRecvVal drVcRecvVal
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; linarith
  hqc_prod_delivery_sync := fun i v tp _ hprod _ _ q _ => by
    change some (2 * (v : ℝ) + 3 / 2) = some tp at hprod
    injection hprod with htp
    refine ⟨2 * (v : ℝ) + 7 / 4, rfl, by linarith, by rw [params6_Δ]; linarith⟩
  hview_completion_sync := fun i v τ Q _ hτ_ge _ hQc hQcorr hstay => by
    have hQne : Q.Nonempty := Finset.card_pos.mp
      (by have := params6.three_mul_t_lt; omega)
    obtain ⟨q, hqQ⟩ := hQne
    have hq_corr : q ∉ driftingTraceWitness.byzantine := hQcorr q hqQ
    have hq3 : q ≠ 3 := by
      change q ∉ ({3} : Finset (Fin params6.n)) at hq_corr
      simpa using hq_corr
    have h0_le_τ : 0 ≤ τ := by
      have hi0 : (0 : ℝ) ≤ (i : ℝ) * 100 := by positivity
      linarith
    have hbound : 2 * (v : ℝ) + 7 / 4 ≤ τ + 2 * params6.Δ := by
      by_contra hlt
      push Not at hlt
      rw [params6_Δ] at hlt
      have hvq := hstay q hqQ τ (le_refl _) (by rw [params6_Δ]; linarith)
        (fun r hr => by
          change some (2 * (v : ℝ) + 7 / 4) = some r at hr
          injection hr with hr_eq
          linarith)
      rcases Nat.eq_zero_or_pos v with rfl | hv_pos
      · simp at hlt; linarith
      · have hτ_ge_reach : drReachTimeVal v ≤ τ := by
          rcases driftingTraceWitness.view_eq_some_cases hvq with ⟨_, hcw⟩ | ⟨u, r, hvu, hqc, hr⟩
          · by_contra hlt_r
            push Not at hlt_r
            have hbad := driftingTraceWitness_clock_lt_of_lt_reach q hq3 hv_pos h0_le_τ hlt_r
            linarith
          · change some (2 * (u : ℝ) + 7 / 4) = some r at hqc
            injection hqc with hr_eq
            have hcast : (u : ℝ) + 1 = (v : ℝ) := by exact_mod_cast hvu.symm
            unfold drReachTimeVal; rw [ite_eq_right (by omega)]
            linarith
        unfold drReachTimeVal at hτ_ge_reach
        rw [ite_eq_right (by omega)] at hτ_ge_reach
        linarith
    refine ⟨2 * (v : ℝ) + 3 / 2, rfl, by linarith, fun p _ => ⟨2 * (v : ℝ) + 7 / 4, rfl, hbound⟩⟩

/-- Joint non-vacuity theorem for Section 5.2 `DriftingFeverExecution`: `driftingFeverWitness`
has `f = 1` Byzantine processor, genuinely asymmetric clock drift
(`clock 0 (1 / 4) ≠ clock 1 (1 / 4)`), non-vacuous QCs (`∃ p r, qcRecv p 0 = some r`), and derives
`sync_restore`, `spread_evolution`, and global `PartialClockSync params6 {3} params6.Γ` for every
`τ ≥ 0`. -/
theorem nonvacuity_drifting_fever :
    driftingFeverWitness.byzantine.card = 1 ∧
    driftingFeverWitness.toDriftingTrace.clock 0 (1 / 4) ≠
      driftingFeverWitness.toDriftingTrace.clock 1 (1 / 4) ∧
    (∃ p r, driftingFeverWitness.toDriftingTrace.qcRecv p 0 = some r) ∧
    ∀ τ, 0 ≤ τ →
      PartialClockSync params6 driftingFeverWitness.byzantine params6.Γ
        (fun p => driftingFeverWitness.toDriftingTrace.clock p τ) := by
  have hdiff : driftingFeverWitness.toDriftingTrace.clock 0 (1 / 4) ≠
      driftingFeverWitness.toDriftingTrace.clock 1 (1 / 4) := by
    have hlo : (1 + driftRate) * (1 / 4) ≤
        driftingFeverWitness.toDriftingTrace.clock 1 (1 / 4) := by
      have hhw := driftingFeverWitness.toDriftingTrace.hwClock_le_clock 1 (1 / 4)
      have h10 : (1 : Fin params6.n) ≠ 0 := by decide
      have h13 : (1 : Fin params6.n) ≠ 3 := by decide
      change driftHwRate 1 * (1 / 4) ≤ _ at hhw
      unfold driftHwRate at hhw
      rw [ite_eq_right h10, ite_eq_right h13] at hhw
      linarith
    have hhi : driftingFeverWitness.toDriftingTrace.clock 0 (1 / 4) ≤
        (1 - driftRate) * (1 / 4) := by
      apply driftingFeverWitness.toDriftingTrace.clock_le_of_bounds
      · change driftHwRate 0 * (1 / 4) ≤ _
        unfold driftHwRate; simp
      · intro u r hvc hr
        dsimp only [driftingFeverWitness, driftingTraceWitness] at hvc
        split_ifs at hvc with hmod
        · injection hvc with hr_eq
          unfold drVcRecvVal at hr_eq
          split_ifs at hr_eq with hu0
          · exfalso; linarith
          · exfalso
            have hu3 : 3 ≤ u := by omega
            have hu_r : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
            linarith
      · intro u r hqc hr
        change some (2 * (u : ℝ) + 7 / 4) = some r at hqc
        injection hqc with hr_eq
        exfalso
        have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
        linarith
    intro heq
    unfold driftRate at hlo hhi
    linarith
  have hρ : driftingFeverWitness.ρ = driftRate := rfl
  have hx : driftingFeverWitness.xVc = 2 := rfl
  have hℓ_val : driftingFeverWitness.ℓ = 60 := rfl
  have hT : driftingFeverWitness.tMax = 110 := rfl
  have hu_val : driftingFeverWitness.u = 1 / 2 := rfl
  have hgap : (1 + driftingFeverWitness.ρ) / (1 - driftingFeverWitness.ρ) * params6.Γ +
      (1 + driftingFeverWitness.ρ) * (driftingFeverWitness.xVc + 3) * params6.Δ <
      (params6.k : ℝ) * params6.Γ := by
    rw [params6_k, params6_Γ, params6_Δ, hρ, hx]
    push_cast; unfold driftRate; norm_num
  have hℓ : ((params6.t + 1 : ℝ) * (params6.k : ℝ) + 1) * params6.Γ /
      (1 - driftingFeverWitness.ρ) + (driftingFeverWitness.xVc + 3) * params6.Δ ≤
      driftingFeverWitness.ℓ := by
    rw [params6_t, params6_k, params6_Γ, params6_Δ, hρ, hx, hℓ_val]
    push_cast; unfold driftRate; norm_num
  have hbud_Δ : syncRestoredSpread params6 driftingFeverWitness.ρ driftingFeverWitness.xVc +
      2 * driftingFeverWitness.ρ * (2 * driftingFeverWitness.tMax) ≤ params6.Γ := by
    have hsr : syncRestoredSpread params6 driftRate 2 =
        max ((1 + driftRate) * params6.Δ)
          ((2 * driftRate / (1 - driftRate)) * params6.Γ +
            (1 + driftRate) * (2 + 3) * params6.Δ) := rfl
    rw [hρ, hx, hT, hsr, params6_Δ, params6_Γ]
    unfold driftRate; norm_num
  have hbud_u : 2 * driftingFeverWitness.ρ * (2 * driftingFeverWitness.tMax) ≤
      (1 - driftingFeverWitness.ρ) * driftingFeverWitness.u := by
    rw [hρ, hT, hu_val]
    unfold driftRate; norm_num
  have hqc0 : ∃ p r, driftingFeverWitness.toDriftingTrace.qcRecv p 0 = some r :=
    ⟨0, 7 / 4, by change some (2 * ((0 : ℕ) : ℝ) + 7 / 4) = some (7 / 4); norm_num⟩
  exact ⟨Finset.card_singleton 3, hdiff, hqc0,
    driftingFeverWitness.partialClockSync_forever hgap hℓ hbud_Δ hbud_u⟩

end Papers.arxiv_2301_09881
