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

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fever: Fast-Quorum and Startup-Condition Counterexamples

Compiling `sorry`-free counterexamples on `n = 4, t = 1, f = 0, k = 3` executions supporting
`Papers/arxiv_2301_09881/README.md` (`## Formalization Notes`):

## Main results

* `counterexample_lemma4_fast_quorum`: Fast-quorum race refuting the literal "before any correct
  processor reaches view `v + k`" reading of Lemma 4 (`main.tex` L479–484) and literal Condition 2
  (`main.tex` L302).
* `counterexample_f_zero_latency_before_startup`: For every `0 < δ ≤ Δ = 1`, constructs an `f = 0`
  `FeverExecution` with `GST = 0` and `(†_{Γ, 0})` (without `HasStartedByGST`) whose latency is
  at least `Γ = 2 * Δ` (`main.tex` L492).
-/

public section

namespace Papers.arxiv_2301_09881

private theorem fin4_eq_three_of_not_lt {p : Fin params4.n} (h : ¬ p.val < 3) : p = 3 := by
  have hlt : p.val < 4 := p.isLt
  have h3val : (3 : Fin params4.n).val = 3 := by decide
  ext; rw [h3val]; omega

private theorem fin4_card_ge_two_exists_lt_three {S : Finset (Fin params4.n)} (hS : 2 ≤ S.card) :
    ∃ q ∈ S, q.val < 3 := by
  by_contra h
  push Not at h
  have hsub : S ⊆ ({3} : Finset (Fin params4.n)) := fun q hq =>
    Finset.mem_singleton.mpr (fin4_eq_three_of_not_lt (not_lt.mpr (h q hq)))
  have hle := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hle
  omega

private theorem fin4_card_ge_two_exists_ne_zero {S : Finset (Fin params4.n)} (hS : 2 ≤ S.card) :
    ∃ q ∈ S, q ≠ 0 := by
  by_contra h
  push Not at h
  have hsub : S ⊆ ({0} : Finset (Fin params4.n)) := fun q hq =>
    Finset.mem_singleton.mpr (h q hq)
  have hle := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hle
  omega

/-! ### Counterexample 1: Fast-Quorum Race (Lemma 4 L479–484 & Condition 2 L302) -/

private noncomputable def fastQuorumTrace : RawTrace params4 where
  byzantine := ∅
  gst := 0
  δ := 1
  initClock := fun _ => 0
  viewMsgSent := fun p v =>
    if params4.IsInitial v then
      some (if p.val < 3 then (v : ℝ) / 20 else if v = 0 then 0 else (v : ℝ) / 20 + 1 / 50)
    else none
  viewMsgRecv := fun p v =>
    if params4.IsInitial v then
      some (if p.val < 3 then (v : ℝ) / 20 + 1 / 100
        else if v = 0 then 1 / 100 else (v : ℝ) / 20 + 1 / 25)
    else none
  vcSent := fun v => if params4.IsInitial v then some ((v : ℝ) / 20 + 1 / 100) else none
  vcRecv := fun _ v => if params4.IsInitial v then some ((v : ℝ) / 20 + 1 / 50) else none
  qcProd := fun v => some ((v : ℝ) / 20 + 1 / 25)
  qcRecv := fun p v =>
    some (if p.val < 3 then ((v + 1 : ℕ) : ℝ) / 20 else (v : ℝ) / 20 + 1)
  nonZeno := fun τ => by
    obtain ⟨V, hV⟩ := exists_nat_gt_affine (a := (1 / 20 : ℝ)) (b := 0) (τ := τ) (by norm_num)
    refine ⟨V, ?_, ?_, ?_⟩
    · intro p v hv r hr
      split_ifs at hr with h
      · injection hr with hr; have := hV v hv; linarith
    · intro p v hv r hr
      injection hr with hr; have := hV v hv
      split_ifs at hr <;> (push_cast at hr; linarith)
    · intro v hv r hr
      injection hr with hr; have := hV v hv; linarith

private theorem fq_init (p : Fin params4.n) : fastQuorumTrace.initClock p = 0 := rfl
private theorem fq_vcRecv (p : Fin params4.n) (u : ℕ) :
    fastQuorumTrace.vcRecv p u =
      if params4.IsInitial u then some ((u : ℝ) / 20 + 1 / 50) else none :=
  rfl
private theorem fq_qcRecv (p : Fin params4.n) (u : ℕ) :
    fastQuorumTrace.qcRecv p u =
      some (if p.val < 3 then ((u + 1 : ℕ) : ℝ) / 20 else (u : ℝ) / 20 + 1) :=
  rfl

private theorem fastQuorumTrace_fast_clock {p : Fin params4.n} (hp : p.val < 3) {v : ℕ} {τ : ℝ}
    (hlo : (v : ℝ) / 20 ≤ τ) (hhi : τ < ((v + 1 : ℕ) : ℝ) / 20) :
    fastQuorumTrace.clock p τ = 39 / 20 * (v : ℝ) + τ := by
  apply le_antisymm
  · rcases fastQuorumTrace.clock_attained p τ with h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
    · rw [fq_init, zero_add] at h
      have hv0 : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      linarith
    · rw [fq_vcRecv] at hvc
      split_ifs at hvc with hu
      · injection hvc with hreq
        rw [params4_viewClock, ← hreq] at h
        have hu_le : u ≤ v := by
          have : (u : ℝ) < ((v + 1 : ℕ) : ℝ) := by push_cast at hhi ⊢; linarith
          have hlt : u < v + 1 := by exact_mod_cast this
          omega
        have hu_r : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast hu_le
        linarith
    · rw [fq_qcRecv, ite_eq_left hp] at hqc
      injection hqc with hreq
      rw [params4_viewClock, ← hreq] at h
      rw [← hreq] at hr
      have hu_le : u + 1 ≤ v := by
        have : ((u + 1 : ℕ) : ℝ) < ((v + 1 : ℕ) : ℝ) := by push_cast at hr hhi ⊢; linarith
        have hlt : u + 1 < v + 1 := by exact_mod_cast this
        omega
      have hu_r : ((u + 1 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hu_le
      push_cast at h hu_r
      linarith
  · rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · have h := fastQuorumTrace.initClock_add_le_clock p τ
      rw [fq_init, zero_add] at h
      simp only [Nat.cast_zero, mul_zero, zero_add]; exact h
    · have hqc : fastQuorumTrace.qcRecv p (v - 1) = some ((v : ℝ) / 20) := by
        rw [fq_qcRecv, ite_eq_left hp, show v - 1 + 1 = v by omega]
      have h := fastQuorumTrace.qc_le_clock hqc hlo
      have heq : v - 1 + 1 = v := by omega
      rw [heq, params4_viewClock] at h
      linarith

private theorem fastQuorumTrace_fast_clock_lt {p : Fin params4.n} (hp : p.val < 3) {v : ℕ} {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hlt : τ < (v : ℝ) / 20) :
    fastQuorumTrace.clock p τ < params4.viewClock v := by
  set m := Nat.floor (20 * τ)
  have hm_le : (m : ℝ) ≤ 20 * τ := Nat.floor_le (by linarith)
  have hm_lt : 20 * τ < (m : ℝ) + 1 := Nat.lt_floor_add_one (20 * τ)
  have hclk := fastQuorumTrace_fast_clock hp (v := m) (τ := τ) (by linarith)
    (by push_cast; linarith)
  have hm_lt_v : m < v := by
    have : (m : ℝ) < (v : ℝ) := by linarith
    exact_mod_cast this
  have hmv : (m : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast (show m + 1 ≤ v by omega)
  rw [hclk, params4_viewClock]
  linarith

private theorem fastQuorumTrace_fast_reachTime {p : Fin params4.n} (hp : p.val < 3) (v : ℕ) :
    fastQuorumTrace.reachTime p v = (v : ℝ) / 20 := by
  apply le_antisymm
  · refine fastQuorumTrace.reachTime_le_of_clock_ge (by positivity) ?_
    rw [fastQuorumTrace_fast_clock hp (le_refl _) (by push_cast; linarith), params4_viewClock]
    linarith
  · by_contra hlt; push Not at hlt
    have h1 := fastQuorumTrace.viewClock_le_clock_reachTime p v
    have h2 := fastQuorumTrace_fast_clock_lt hp (fastQuorumTrace.reachTime_nonneg p v) hlt
    linarith

private theorem fastQuorumTrace_fast_view {p : Fin params4.n} (hp : p.val < 3) {v : ℕ} {τ : ℝ}
    (hlo : (v : ℝ) / 20 ≤ τ) (hhi : τ < ((v + 1 : ℕ) : ℝ) / 20) :
    fastQuorumTrace.view p τ = some v := by
  have hclk_eq := fastQuorumTrace_fast_clock hp hlo hhi
  have hge_v : ∃ w, fastQuorumTrace.view p τ = some w ∧ v ≤ w := by
    rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · exact fastQuorumTrace.le_view_of_isInitial_clock_le params4.isInitial_zero
        (by rw [hclk_eq, params4.viewClock_zero]; linarith)
    · have hqc : fastQuorumTrace.qcRecv p (v - 1) = some ((v : ℝ) / 20) := by
        rw [fq_qcRecv, ite_eq_left hp, show v - 1 + 1 = v by omega]
      have h := fastQuorumTrace.le_view_of_qcRecv (τ := τ) hqc hlo
      have heq : v - 1 + 1 = v := by omega
      rwa [heq] at h
  obtain ⟨w, hw, hvw⟩ := hge_v
  have hw_clk := fastQuorumTrace.view_eq_some_clock_ge hw
  rw [hclk_eq, params4_viewClock] at hw_clk
  have hw_lt : w < v + 1 := by
    have : (w : ℝ) < ((v + 1 : ℕ) : ℝ) := by push_cast at hhi ⊢; linarith
    exact_mod_cast this
  have hweq : w = v := by omega
  rwa [hweq] at hw

private theorem fastQuorumTrace_slow_clock_zero : fastQuorumTrace.clock 3 0 = 0 := by
  have h3not : ¬ ((3 : Fin params4.n).val < 3) := by decide
  apply le_antisymm
  · rcases fastQuorumTrace.clock_attained 3 0 with h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
    · rw [fq_init, zero_add] at h; linarith
    · rw [fq_vcRecv] at hvc
      split_ifs at hvc with hu
      · injection hvc with hreq; have : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u; linarith
    · rw [fq_qcRecv, ite_eq_right h3not] at hqc
      injection hqc with hreq; have : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u; linarith
  · have h := fastQuorumTrace.initClock_add_le_clock 3 0
    rw [fq_init, zero_add] at h; exact h

private theorem fastQuorumTrace_slow_clock_init_pos {v : ℕ} (hv : params4.IsInitial v)
    (hvpos : 0 < v) :
    fastQuorumTrace.clock 3 ((v : ℝ) / 20 + 1 / 50) = params4.viewClock v := by
  have h3not : ¬ ((3 : Fin params4.n).val < 3) := by decide
  have hv3 : 3 ≤ v := by
    rw [params4_isInitial_iff] at hv
    rcases hv with ⟨m, rfl⟩
    omega
  have hv3_r : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv3
  apply le_antisymm
  · rcases fastQuorumTrace.clock_attained 3 ((v : ℝ) / 20 + 1 / 50) with
        h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
    · rw [fq_init, zero_add] at h; rw [params4_viewClock]; linarith
    · rw [fq_vcRecv] at hvc
      split_ifs at hvc with hu
      · injection hvc with hreq
        rw [params4_viewClock, ← hreq] at h
        rw [params4_viewClock]; linarith
    · rw [fq_qcRecv, ite_eq_right h3not] at hqc
      injection hqc with hreq
      rw [params4_viewClock, ← hreq] at h
      rw [params4_viewClock]; push_cast at h; linarith
  · have hvc : fastQuorumTrace.vcRecv 3 v = some ((v : ℝ) / 20 + 1 / 50) := by
      rw [fq_vcRecv, ite_eq_left hv]
    have h := fastQuorumTrace.vc_le_clock hvc (le_refl _)
    linarith

private theorem fastQuorumTrace_slow_clock_lt_init_pos {v : ℕ} (hv : params4.IsInitial v)
    (hvpos : 0 < v) {τ : ℝ} (hlt : τ < (v : ℝ) / 20 + 1 / 50) :
    fastQuorumTrace.clock 3 τ < params4.viewClock v := by
  have h3not : ¬ ((3 : Fin params4.n).val < 3) := by decide
  have hv3 : 3 ≤ v := by
    rw [params4_isInitial_iff] at hv
    rcases hv with ⟨m, rfl⟩
    omega
  have hv3_r : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv3
  rcases fastQuorumTrace.clock_attained 3 τ with h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
  · rw [fq_init, zero_add] at h; rw [params4_viewClock]; linarith
  · rw [fq_vcRecv] at hvc
    split_ifs at hvc with hu
    · injection hvc with hreq
      rw [params4_viewClock, ← hreq] at h
      rw [params4_viewClock]; linarith
  · rw [fq_qcRecv, ite_eq_right h3not] at hqc
    injection hqc with hreq
    rw [params4_viewClock, ← hreq] at h
    rw [params4_viewClock]; push_cast at h; linarith

private theorem fastQuorumTrace_slow_reachTime_init {v : ℕ} (hv : params4.IsInitial v) :
    fastQuorumTrace.reachTime 3 v = if v = 0 then 0 else (v : ℝ) / 20 + 1 / 50 := by
  split_ifs with hv0
  · subst hv0
    apply le_antisymm
    · refine fastQuorumTrace.reachTime_le_of_clock_ge (le_refl _) ?_
      rw [fastQuorumTrace_slow_clock_zero, params4.viewClock_zero]
    · exact fastQuorumTrace.reachTime_nonneg 3 0
  · have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
    apply le_antisymm
    · refine fastQuorumTrace.reachTime_le_of_clock_ge (by positivity) ?_
      rw [fastQuorumTrace_slow_clock_init_pos hv hvpos]
    · by_contra hlt; push Not at hlt
      have h1 := fastQuorumTrace.viewClock_le_clock_reachTime 3 v
      have h2 := fastQuorumTrace_slow_clock_lt_init_pos hv hvpos hlt
      linarith

private noncomputable def fastQuorumExecution : FeverExecution params4 where
  toRawTrace := fastQuorumTrace
  hbyz := by change (∅ : Finset (Fin params4.n)).card ≤ params4.t; simp
  hgst := by change (0 : ℝ) ≤ 0; norm_num
  hδ_pos := by change (0 : ℝ) < 1; norm_num
  hδ_le := by change (1 : ℝ) ≤ params4.Δ; rw [params4_Δ]
  hinit_le := fun _ _ => by change (0 : ℝ) ≤ 0; norm_num
  hinit_zero := ⟨0, by change (0 : Fin params4.n) ∉ (∅ : Finset _); simp, rfl⟩
  hinit_sync := by
    rw [partialClockSync_iff]
    intro p _
    have heq : (Finset.univ.filter fun q : Fin params4.n =>
        q ∉ fastQuorumTrace.byzantine ∧
          fastQuorumTrace.initClock p - params4.Γ ≤ fastQuorumTrace.initClock q) = Finset.univ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, params4_Γ, iff_true]
      exact ⟨by change q ∉ (∅ : Finset _); simp, by change (0 : ℝ) - 2 ≤ 0; norm_num⟩
    rw [heq, Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega
  hviewMsgSent_valid := fun p v ts h => by
    change (if params4.IsInitial v then
      some (if p.val < 3 then (v : ℝ) / 20 else if v = 0 then 0 else (v : ℝ) / 20 + 1 / 50)
      else none) = some ts at h
    by_cases hv : params4.IsInitial v
    · rw [ite_eq_left hv] at h; injection h with hts
      refine ⟨?_, hv⟩; rw [← hts]; split_ifs <;> positivity
    · rw [ite_eq_right hv] at h; cases h
  hvcSent_valid := fun v ts h => by
    change (if params4.IsInitial v then some ((v : ℝ) / 20 + 1 / 100) else none) = some ts at h
    split_ifs at h with hv
    · injection h with hts; exact ⟨by rw [← hts]; positivity, hv⟩
  hvcRecv_valid := fun _ v r h => by
    rw [fq_vcRecv] at h
    split_ifs at h with hv
    · injection h with hr; exact ⟨by rw [← hr]; positivity, hv⟩
  hqcProd_nonneg := fun v tp h => by
    change some ((v : ℝ) / 20 + 1 / 25) = some tp at h
    injection h with htp; rw [← htp]; positivity
  hqcRecv_nonneg := fun p v r h => by
    rw [fq_qcRecv] at h; injection h with hr
    rw [← hr]; split_ifs <;> positivity
  hviewMsg_rule := fun p v ts _ => by
    constructor
    · intro h
      change (if params4.IsInitial v then
        some (if p.val < 3 then (v : ℝ) / 20 else if v = 0 then 0 else (v : ℝ) / 20 + 1 / 50)
        else none) = some ts at h
      by_cases hv : params4.IsInitial v
      · rw [ite_eq_left hv] at h; injection h with hts
        refine ⟨hv, ?_, ?_⟩
        · by_cases hp : p.val < 3
          · rw [ite_eq_left hp] at hts
            rw [fastQuorumTrace_fast_reachTime hp]; exact hts.symm
          · have hp3 : p = 3 := fin4_eq_three_of_not_lt hp
            subst hp3
            rw [fastQuorumTrace_slow_reachTime_init hv]
            rw [ite_eq_right hp] at hts; exact hts.symm
        · by_cases hp : p.val < 3
          · rw [ite_eq_left hp] at hts; rw [← hts]
            exact fastQuorumTrace_fast_view hp (le_refl _) (by push_cast; linarith)
          · have hp3 : p = 3 := fin4_eq_three_of_not_lt hp
            subst hp3
            rw [ite_eq_right hp] at hts; rw [← hts]
            by_cases hv0 : v = 0
            · subst hv0
              rw [ite_eq_left rfl]
              have hclk : params4.viewClock 0 ≤ fastQuorumTrace.clock 3 0 := by
                rw [fastQuorumTrace_slow_clock_zero, params4.viewClock_zero]
              obtain ⟨w, hw, _⟩ := fastQuorumTrace.le_view_of_isInitial_clock_le hv hclk
              have hge := fastQuorumTrace.view_eq_some_clock_ge hw
              rw [fastQuorumTrace_slow_clock_zero, params4_viewClock] at hge
              have hw0 : w = 0 := by
                have : (w : ℝ) ≤ 0 := by linarith
                have : w ≤ 0 := by exact_mod_cast this
                omega
              rwa [hw0] at hw
            · rw [ite_eq_right hv0]
              have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
              have hclk := fastQuorumTrace_slow_clock_init_pos hv hvpos
              obtain ⟨w, hw, hvw⟩ :=
                fastQuorumTrace.le_view_of_isInitial_clock_le hv (le_of_eq hclk.symm)
              have hge := fastQuorumTrace.view_eq_some_clock_ge hw
              rw [hclk, params4_viewClock, params4_viewClock] at hge
              have hwle : w ≤ v := by exact_mod_cast (show (w : ℝ) ≤ (v : ℝ) by linarith)
              have hweq : w = v := le_antisymm hwle hvw
              rwa [hweq] at hw
      · rw [ite_eq_right hv] at h; cases h
    · rintro ⟨hv, hts, _⟩
      change (if params4.IsInitial v then
        some (if p.val < 3 then (v : ℝ) / 20 else if v = 0 then 0 else (v : ℝ) / 20 + 1 / 50)
        else none) = some ts
      rw [ite_eq_left hv]
      by_cases hp : p.val < 3
      · rw [fastQuorumTrace_fast_reachTime hp] at hts
        rw [ite_eq_left hp, hts]
      · have hp3 : p = 3 := fin4_eq_three_of_not_lt hp
        subst hp3
        rw [fastQuorumTrace_slow_reachTime_init hv] at hts
        rw [ite_eq_right hp, hts]
  hviewMsg_delivery := fun p v ts _ _ hsent => by
    change (if params4.IsInitial v then
      some (if p.val < 3 then (v : ℝ) / 20 else if v = 0 then 0 else (v : ℝ) / 20 + 1 / 50)
      else none) = some ts at hsent
    by_cases hv : params4.IsInitial v
    · rw [ite_eq_left hv] at hsent; injection hsent with hts
      by_cases hp : p.val < 3
      · rw [ite_eq_left hp] at hts
        refine ⟨(v : ℝ) / 20 + 1 / 100, ?_, by linarith, ?_⟩
        · change (if params4.IsInitial v then
            some (if p.val < 3 then (v : ℝ) / 20 + 1 / 100
              else if v = 0 then 1 / 100 else (v : ℝ) / 20 + 1 / 25) else none) = _
          rw [ite_eq_left hv, ite_eq_left hp]
        · change (v : ℝ) / 20 + 1 / 100 ≤ max 0 ts + 1
          have := le_max_right (0 : ℝ) ts; linarith
      · rw [ite_eq_right hp] at hts
        by_cases hv0 : v = 0
        · rw [ite_eq_left hv0] at hts
          refine ⟨1 / 100, ?_, by linarith, ?_⟩
          · change (if params4.IsInitial v then
              some (if p.val < 3 then (v : ℝ) / 20 + 1 / 100
                else if v = 0 then 1 / 100 else (v : ℝ) / 20 + 1 / 25) else none) = _
            rw [ite_eq_left hv, ite_eq_right hp, ite_eq_left hv0]
          · change (1 / 100 : ℝ) ≤ max 0 ts + 1
            have := le_max_right (0 : ℝ) ts; linarith
        · rw [ite_eq_right hv0] at hts
          refine ⟨(v : ℝ) / 20 + 1 / 25, ?_, by linarith, ?_⟩
          · change (if params4.IsInitial v then
              some (if p.val < 3 then (v : ℝ) / 20 + 1 / 100
                else if v = 0 then 1 / 100 else (v : ℝ) / 20 + 1 / 25) else none) = _
            rw [ite_eq_left hv, ite_eq_right hp, ite_eq_right hv0]
          · change (v : ℝ) / 20 + 1 / 25 ≤ max 0 ts + 1
            have := le_max_right (0 : ℝ) ts; linarith
    · rw [ite_eq_right hv] at hsent; cases hsent
  hviewMsg_auth := fun p v trv _ _ hrecv => by
    change (if params4.IsInitial v then
      some (if p.val < 3 then (v : ℝ) / 20 + 1 / 100
        else if v = 0 then 1 / 100 else (v : ℝ) / 20 + 1 / 25) else none) = some trv at hrecv
    by_cases hv : params4.IsInitial v
    · rw [ite_eq_left hv] at hrecv; injection hrecv with htrv
      by_cases hp : p.val < 3
      · rw [ite_eq_left hp] at htrv
        refine ⟨(v : ℝ) / 20, ?_, by linarith⟩
        change (if params4.IsInitial v then
          some (if p.val < 3 then (v : ℝ) / 20 else if v = 0 then 0 else (v : ℝ) / 20 + 1 / 50)
          else none) = _
        rw [ite_eq_left hv, ite_eq_left hp]
      · rw [ite_eq_right hp] at htrv
        by_cases hv0 : v = 0
        · rw [ite_eq_left hv0] at htrv
          refine ⟨0, ?_, by linarith⟩
          change (if params4.IsInitial v then
            some (if p.val < 3 then (v : ℝ) / 20 else if v = 0 then 0 else (v : ℝ) / 20 + 1 / 50)
            else none) = _
          rw [ite_eq_left hv, ite_eq_right hp, ite_eq_left hv0]
        · rw [ite_eq_right hv0] at htrv
          refine ⟨(v : ℝ) / 20 + 1 / 50, ?_, by linarith⟩
          change (if params4.IsInitial v then
            some (if p.val < 3 then (v : ℝ) / 20 else if v = 0 then 0 else (v : ℝ) / 20 + 1 / 50)
            else none) = _
          rw [ite_eq_left hv, ite_eq_right hp, ite_eq_right hv0]
    · rw [ite_eq_right hv] at hrecv; cases hrecv
  hvc_form := fun v S τ hv _ hSc hS => by
    rw [params4_t] at hSc
    obtain ⟨q, hqS, hq3⟩ := fin4_card_ge_two_exists_lt_three hSc
    obtain ⟨trv, hrecv, htrv_le⟩ := hS q hqS
    change (if params4.IsInitial v then
      some (if q.val < 3 then (v : ℝ) / 20 + 1 / 100
        else if v = 0 then 1 / 100 else (v : ℝ) / 20 + 1 / 25) else none) = some trv at hrecv
    rw [ite_eq_left hv, ite_eq_left hq3] at hrecv; injection hrecv with htrv
    refine ⟨(v : ℝ) / 20 + 1 / 100, ?_, by linarith⟩
    change (if params4.IsInitial v then some ((v : ℝ) / 20 + 1 / 100) else none) = _
    rw [ite_eq_left hv]
  hvc_broadcast := fun v ts _ hvc => by
    change (if params4.IsInitial v then some ((v : ℝ) / 20 + 1 / 100) else none) = some ts at hvc
    split_ifs at hvc with hv
    · injection hvc with hts
      refine ⟨⟨({0, 1, 2} : Finset (Fin params4.n)),
        by rw [params4_t]; decide, fun q hq => ?_⟩,
        fun q _ => ⟨(v : ℝ) / 20 + 1 / 50, by rw [fq_vcRecv, ite_eq_left hv], ?_⟩⟩
      · have hq3 : q.val < 3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> decide
        refine ⟨(v : ℝ) / 20 + 1 / 100, ?_, by linarith⟩
        change (if params4.IsInitial v then
          some (if q.val < 3 then (v : ℝ) / 20 + 1 / 100
            else if v = 0 then 1 / 100 else (v : ℝ) / 20 + 1 / 25) else none) = _
        rw [ite_eq_left hv, ite_eq_left hq3]
      · change (v : ℝ) / 20 + 1 / 50 ≤ max 0 ts + 1
        have := le_max_right (0 : ℝ) ts; linarith
  hvc_unforgeable := fun p v r _ hvc => by
    rw [fq_vcRecv] at hvc
    split_ifs at hvc with hv
    · injection hvc with hr
      refine ⟨({0, 1, 2} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q hq _ => ?_⟩
      have hq3 : q.val < 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> decide
      exact ⟨(v : ℝ) / 20, by positivity, by linarith,
        fastQuorumTrace_fast_view hq3 (le_refl _) (by push_cast; linarith)⟩
  hqc_unforgeable := fun p v r _ hqc => by
    rw [fq_qcRecv] at hqc; injection hqc with hr
    refine ⟨({0, 1, 2} : Finset (Fin params4.n)),
      by change 4 - params4.t ≤ _; rw [params4_t]; decide, fun q hq _ => ?_⟩
    have hq3 : q.val < 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> decide
    refine ⟨(v : ℝ) / 20 + 1 / 50, by positivity, ?_,
      fastQuorumTrace_fast_view hq3 (by linarith) (by push_cast; linarith)⟩
    split_ifs at hr <;> (push_cast at hr; linarith)
  hqc_honest_origin := fun p v r _ _ hqc => by
    rw [fq_qcRecv] at hqc; injection hqc with hr
    refine ⟨(v : ℝ) / 20 + 1 / 25, rfl, ?_⟩
    split_ifs at hr <;> (push_cast at hr; linarith)
  hqc_prod_valid := fun v tp _ hprod => by
    change some ((v : ℝ) / 20 + 1 / 25) = some tp at hprod; injection hprod with htp
    refine ⟨⟨({0, 1, 2} : Finset (Fin params4.n)),
      by change 4 - params4.t ≤ _; rw [params4_t]; decide, fun q hq _ => ?_⟩, fun q _ => ?_⟩
    · have hq3 : q.val < 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> decide
      exact ⟨(v : ℝ) / 20 + 1 / 50, by positivity, by linarith,
        fastQuorumTrace_fast_view hq3 (by linarith) (by push_cast; linarith)⟩
    · refine ⟨if q.val < 3 then ((v + 1 : ℕ) : ℝ) / 20 else (v : ℝ) / 20 + 1, rfl, ?_, ?_⟩
      · split_ifs <;> (push_cast; linarith)
      · change (if q.val < 3 then ((v + 1 : ℕ) : ℝ) / 20 else (v : ℝ) / 20 + 1) ≤ max 0 tp + 1
        have := le_max_right (0 : ℝ) tp
        split_ifs <;> (push_cast; linarith)
  hview_completion := fun v τ Q _ hτ_gst hQc _ hstay => by
    have hbound : (v : ℝ) / 20 + 1 ≤ τ + params4.x * fastQuorumTrace.δ := by
      by_cases hle : ((v + 1 : ℕ) : ℝ) / 20 ≤ τ
      · rw [params4_x]; change (v : ℝ) / 20 + 1 ≤ τ + 2 * 1; push_cast at hle; linarith
      · push Not at hle
        have hQ3 : 3 ≤ Q.card := by
          change 4 - params4.t ≤ Q.card at hQc; rw [params4_t] at hQc; omega
        obtain ⟨q, hqQ, hq3⟩ := fin4_card_ge_two_exists_lt_three (S := Q) (by omega)
        have hvq := hstay q hqQ τ (le_refl _)
          (by rw [params4_x]; change τ < τ + 2 * 1; linarith)
          (fun r hr => by rw [fq_qcRecv, ite_eq_left hq3] at hr; injection hr with hreq; linarith)
        have hclk := fastQuorumTrace.view_eq_some_clock_ge hvq
        have hv20 : (v : ℝ) / 20 ≤ τ := by
          by_contra hlt; push Not at hlt
          have hτ0 : 0 ≤ τ := hτ_gst
          have hlt' := fastQuorumTrace_fast_clock_lt hq3 hτ0 hlt
          linarith
        rw [params4_x]; change (v : ℝ) / 20 + 1 ≤ τ + 2 * 1; linarith
    refine ⟨(v : ℝ) / 20 + 1 / 25, rfl, by linarith, fun q _ =>
      ⟨if q.val < 3 then ((v + 1 : ℕ) : ℝ) / 20 else (v : ℝ) / 20 + 1, rfl, ?_⟩⟩
    split_ifs <;> (push_cast; linarith)

/-- **Counterexample 1 (Fast-quorum race vs. literal Lemma 4 L479–484 & Condition 2 L302)**:
There exists a valid `f = 0`, `GST = 0` `FeverExecution params4` such that for EVERY initial view
`v`, all four correct processors enter view `v + k` strictly before processor `3` receives a QC
for view `v` (and strictly before `t(v) + Γ`). -/
theorem counterexample_lemma4_fast_quorum :
    ∃ E : FeverExecution params4,
      E.toRawTrace.actualFaults = 0 ∧ E.gst = 0 ∧ E.HasStartedByGST ∧
      ∀ v, params4.IsInitial v →
        ∃ r, E.qcRecv 3 v = some r ∧
          (∀ p : Fin params4.n, E.toRawTrace.reachTime p (v + params4.k) < r) ∧
          E.toRawTrace.reachTime 3 (v + params4.k) < E.tView v + params4.Γ := by
  refine ⟨fastQuorumExecution, ?_, rfl, ?_, fun v hv => ?_⟩
  · rw [fastQuorumExecution.toRawTrace.actualFaults_eq]
    change (∅ : Finset (Fin params4.n)).card = 0; rfl
  · exact fastQuorumExecution.hasStartedByGST_of_sync_start (fun _ _ => rfl)
  · have h3not : ¬ ((3 : Fin params4.n).val < 3) := by decide
    refine ⟨(v : ℝ) / 20 + 1,
      by change fastQuorumTrace.qcRecv 3 v = _; rw [fq_qcRecv, ite_eq_right h3not],
      fun p => ?_, ?_⟩
    · by_cases hp : p.val < 3
      · change fastQuorumTrace.reachTime p (v + params4.k) < (v : ℝ) / 20 + 1
        rw [fastQuorumTrace_fast_reachTime hp, params4_k]
        push_cast; linarith
      · have hp3 : p = 3 := fin4_eq_three_of_not_lt hp
        subst hp3
        change fastQuorumTrace.reachTime 3 (v + params4.k) < (v : ℝ) / 20 + 1
        rw [fastQuorumTrace_slow_reachTime_init (params4.isInitial_add_k hv)]
        have hne : v + params4.k ≠ 0 := by rw [params4_k]; omega
        rw [ite_eq_right hne, params4_k]
        push_cast; linarith
    · have htv : fastQuorumExecution.tView v = (v : ℝ) / 20 := by
        apply le_antisymm
        · have h0 := fastQuorumExecution.tView_le (p := 0)
            (by change (0 : Fin params4.n) ∉ (∅ : Finset _); simp) v
          have hr0 : fastQuorumTrace.reachTime 0 v = (v : ℝ) / 20 :=
            fastQuorumTrace_fast_reachTime (by decide) v
          exact le_trans h0 (le_of_eq hr0)
        · obtain ⟨p, _, hp⟩ := fastQuorumExecution.exists_correct_reachTime_eq_tView v
          rw [← hp]
          by_cases hp3 : p.val < 3
          · change (v : ℝ) / 20 ≤ fastQuorumTrace.reachTime p v
            rw [fastQuorumTrace_fast_reachTime hp3]
          · have hpeq : p = 3 := fin4_eq_three_of_not_lt hp3
            subst hpeq
            change (v : ℝ) / 20 ≤ fastQuorumTrace.reachTime 3 v
            rw [fastQuorumTrace_slow_reachTime_init hv]
            split_ifs with hv0
            · subst hv0; norm_num
            · linarith
      change fastQuorumTrace.reachTime 3 (v + params4.k) < fastQuorumExecution.tView v + params4.Γ
      rw [fastQuorumTrace_slow_reachTime_init (params4.isInitial_add_k hv), htv, params4_Γ]
      have hne : v + params4.k ≠ 0 := by rw [params4_k]; omega
      rw [ite_eq_right hne, params4_k]
      push_cast; linarith

/-! ### Counterexample 2: `f = 0` Latency Without Startup (`main.tex` L492) -/

private noncomputable def lateStartTrace (δ : ℝ) (hδ0 : 0 < δ) : RawTrace params4 where
  byzantine := ∅
  gst := 0
  δ := δ
  initClock := fun p => if p = 0 then 0 else -2
  viewMsgSent := fun p v =>
    if v = 0 then some (if p = 0 then 0 else 2)
    else if params4.IsInitial v then some (2 + (v : ℝ) * δ) else none
  viewMsgRecv := fun p v =>
    if v = 0 then some (if p = 0 then δ / 4 else 2 + δ / 4)
    else if params4.IsInitial v then some (2 + (v : ℝ) * δ + δ / 4) else none
  vcSent := fun v => if params4.IsInitial v then some (2 + (v : ℝ) * δ + δ / 4) else none
  vcRecv := fun _ v => if params4.IsInitial v then some (2 + (v : ℝ) * δ + δ / 2) else none
  qcProd := fun v => some (2 + (v : ℝ) * δ + 3 * δ / 4)
  qcRecv := fun _ v => some (2 + ((v + 1 : ℕ) : ℝ) * δ)
  nonZeno := fun τ => by
    obtain ⟨V, hV⟩ := exists_nat_gt_affine (a := δ) (b := 0) (τ := τ) hδ0
    refine ⟨V, ?_, ?_, ?_⟩
    · intro p v hv r hr
      split_ifs at hr with h
      · injection hr with hr; have := hV v hv; nlinarith
    · intro p v hv r hr
      injection hr with hr; have := hV v hv; push_cast at hr; nlinarith
    · intro v hv r hr
      injection hr with hr; have := hV v hv; nlinarith

private theorem ls_init (δ : ℝ) (hδ0 : 0 < δ) (p : Fin params4.n) :
    (lateStartTrace δ hδ0).initClock p = if p = 0 then 0 else -2 := rfl
private theorem ls_vcRecv (δ : ℝ) (hδ0 : 0 < δ) (p : Fin params4.n) (u : ℕ) :
    (lateStartTrace δ hδ0).vcRecv p u =
      if params4.IsInitial u then some (2 + (u : ℝ) * δ + δ / 2) else none := rfl
private theorem ls_qcRecv (δ : ℝ) (hδ0 : 0 < δ) (p : Fin params4.n) (u : ℕ) :
    (lateStartTrace δ hδ0).qcRecv p u = some (2 + ((u + 1 : ℕ) : ℝ) * δ) := rfl

private theorem lateStartTrace_clock_before_two {δ : ℝ} (hδ0 : 0 < δ) (p : Fin params4.n)
    {τ : ℝ} (hτ : τ < 2) :
    (lateStartTrace δ hδ0).clock p τ = (if p = 0 then 0 else -2) + τ := by
  apply le_antisymm
  · rcases (lateStartTrace δ hδ0).clock_attained p τ with
        h | ⟨u, r, hvc, hr, _⟩ | ⟨u, r, hqc, hr, _⟩
    · rw [ls_init] at h; exact le_of_eq h
    · rw [ls_vcRecv] at hvc
      split_ifs at hvc with hu
      · injection hvc with hreq
        have : 0 ≤ (u : ℝ) * δ := mul_nonneg (Nat.cast_nonneg u) (le_of_lt hδ0)
        linarith
    · rw [ls_qcRecv] at hqc; injection hqc with hreq
      have : 0 ≤ ((u + 1 : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hδ0)
      linarith
  · have h := (lateStartTrace δ hδ0).initClock_add_le_clock p τ
    rw [ls_init] at h; exact h

private theorem lateStartTrace_clock_ge_two_upper {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (p : Fin params4.n) {v : ℕ} {τ : ℝ}
    (hhi : τ < 2 + ((v + 1 : ℕ) : ℝ) * δ) :
    (lateStartTrace δ hδ0).clock p τ ≤ max ((if p = 0 then 0 else -2) + τ)
      (2 * (v : ℝ) + (τ - (2 + (v : ℝ) * δ))) := by
  rcases (lateStartTrace δ hδ0).clock_attained p τ with
      h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
  · rw [ls_init] at h; rw [h]; exact le_max_left _ _
  · rw [ls_vcRecv] at hvc
    split_ifs at hvc with hu
    · injection hvc with hreq
      rw [params4_viewClock, ← hreq] at h
      have hu_le : u ≤ v := by
        have hlt : (u : ℝ) * δ < ((v + 1 : ℕ) : ℝ) * δ := by linarith
        have hlt' : (u : ℝ) < ((v + 1 : ℕ) : ℝ) := lt_of_mul_lt_mul_right hlt (le_of_lt hδ0)
        have hlt_n : u < v + 1 := by exact_mod_cast hlt'
        omega
      have hu_r : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast hu_le
      have h2δ : 0 ≤ (2 - δ) * ((v : ℝ) - (u : ℝ)) := mul_nonneg (by linarith) (by linarith)
      exact le_trans (by linarith) (le_max_right _ _)
  · rw [ls_qcRecv] at hqc; injection hqc with hreq
    rw [params4_viewClock, ← hreq] at h
    have hu_le : u + 1 ≤ v := by
      have hlt : ((u + 1 : ℕ) : ℝ) * δ < ((v + 1 : ℕ) : ℝ) * δ := by linarith
      have hlt' : ((u + 1 : ℕ) : ℝ) < ((v + 1 : ℕ) : ℝ) :=
        lt_of_mul_lt_mul_right hlt (le_of_lt hδ0)
      have hlt_n : u + 1 < v + 1 := by exact_mod_cast hlt'
      omega
    have hu_r : ((u + 1 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hu_le
    have h2δ : 0 ≤ (2 - δ) * ((v : ℝ) - ((u + 1 : ℕ) : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    exact le_trans (by linarith) (le_max_right _ _)

private theorem lateStartTrace_clock_lt_ge_two {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (p : Fin params4.n) {v : ℕ} (hv : 2 ≤ v ∨ (1 ≤ v ∧ p ≠ 0)) {τ : ℝ}
    (hlt : τ < 2 + (v : ℝ) * δ) :
    (lateStartTrace δ hδ0).clock p τ < params4.viewClock v := by
  have hvpos : 1 ≤ v := by omega
  have hcast_eq : ((v - 1 + 1 : ℕ) : ℝ) = (v : ℝ) := by
    exact_mod_cast (show v - 1 + 1 = v by omega)
  have hup := lateStartTrace_clock_ge_two_upper hδ0 hδ1 p (v := v - 1) (by rwa [hcast_eq])
  rw [params4_viewClock]
  have hcast : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by
    exact_mod_cast (show v - 1 + 1 = v by omega)
  have hright : 2 * ((v - 1 : ℕ) : ℝ) + (τ - (2 + ((v - 1 : ℕ) : ℝ) * δ)) < 2 * (v : ℝ) := by
    nlinarith
  have hleft : (if p = 0 then (0 : ℝ) else -2) + τ < 2 * (v : ℝ) := by
    rcases hv with hv2 | ⟨hv1, hpne⟩
    · have hv2_r : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv2
      split_ifs <;> nlinarith
    · rw [ite_eq_right hpne]
      have hv1_r : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
      nlinarith
  exact lt_of_le_of_lt hup (max_lt hleft hright)

private theorem lateStartTrace_reachTime_zero {δ : ℝ} (hδ0 : 0 < δ) (p : Fin params4.n) :
    (lateStartTrace δ hδ0).reachTime p 0 = if p = 0 then 0 else 2 := by
  split_ifs with hp0
  · subst hp0
    apply le_antisymm
    · refine (lateStartTrace δ hδ0).reachTime_le_of_clock_ge (le_refl _) ?_
      rw [lateStartTrace_clock_before_two hδ0 0 (by norm_num), params4.viewClock_zero]; simp
    · exact (lateStartTrace δ hδ0).reachTime_nonneg 0 0
  · apply le_antisymm
    · refine (lateStartTrace δ hδ0).reachTime_le_of_clock_ge (by norm_num) ?_
      have h := (lateStartTrace δ hδ0).initClock_add_le_clock p 2
      rw [ls_init, ite_eq_right hp0] at h
      rw [params4.viewClock_zero]; linarith
    · by_contra hlt; push Not at hlt
      have h1 := (lateStartTrace δ hδ0).viewClock_le_clock_reachTime p 0
      rw [lateStartTrace_clock_before_two hδ0 p hlt, params4.viewClock_zero, ite_eq_right hp0] at h1
      linarith

private theorem lateStartTrace_reachTime_init_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (p : Fin params4.n) {v : ℕ} (hv : params4.IsInitial v) (hvpos : 0 < v) :
    (lateStartTrace δ hδ0).reachTime p v = 2 + (v : ℝ) * δ := by
  have hv3 : 3 ≤ v := by
    rw [params4_isInitial_iff] at hv; rcases hv with ⟨m, rfl⟩; omega
  apply le_antisymm
  · refine (lateStartTrace δ hδ0).reachTime_le_of_clock_ge (by positivity) ?_
    have hqc : (lateStartTrace δ hδ0).qcRecv p (v - 1) = some (2 + (v : ℝ) * δ) := by
      rw [ls_qcRecv, show v - 1 + 1 = v by omega]
    have h := (lateStartTrace δ hδ0).qc_le_clock hqc (le_refl _)
    have heq : v - 1 + 1 = v := by omega
    rw [heq] at h; linarith
  · by_contra hlt; push Not at hlt
    have h1 := (lateStartTrace δ hδ0).viewClock_le_clock_reachTime p v
    have h2 := lateStartTrace_clock_lt_ge_two hδ0 hδ1 p (Or.inl (by omega)) hlt
    linarith

private theorem lateStartTrace_view_at {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (p : Fin params4.n) {v : ℕ} {τ : ℝ}
    (hlo : (if v = 0 then (if p = 0 then (0 : ℝ) else 2) else 2 + (v : ℝ) * δ) ≤ τ)
    (hhi : τ < 2 + ((v + 1 : ℕ) : ℝ) * δ) :
    (lateStartTrace δ hδ0).view p τ = some v := by
  rcases Nat.eq_zero_or_pos v with rfl | hvpos
  · rw [ite_eq_left rfl] at hlo
    have hclk0 : 0 ≤ (lateStartTrace δ hδ0).clock p τ := by
      have h := (lateStartTrace δ hδ0).initClock_add_le_clock p τ
      rw [ls_init] at h
      split_ifs at h hlo <;> linarith
    obtain ⟨w, hw, _⟩ := (lateStartTrace δ hδ0).le_view_of_isInitial_clock_le params4.isInitial_zero
      (by rwa [params4.viewClock_zero])
    have hw0 : w ≤ 0 := by
      refine (lateStartTrace δ hδ0).view_le_of_bounds hw (fun u hu hcu => ?_) (fun u r hqc hr => ?_)
      · by_contra hgt; push Not at hgt
        have hu3 : 3 ≤ u := by
          rw [params4_isInitial_iff] at hu; rcases hu with ⟨m, rfl⟩; omega
        have hup := lateStartTrace_clock_ge_two_upper hδ0 hδ1 p (v := 0) hhi
        rw [params4_viewClock] at hcu
        have hu3_r : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
        have hlt6 : (lateStartTrace δ hδ0).clock p τ < 6 := by
          refine lt_of_le_of_lt hup (max_lt ?_ ?_)
          · split_ifs <;> (push_cast at hhi; linarith)
          · simp only [Nat.cast_zero, mul_zero, zero_add]; push_cast at hhi; linarith
        linarith
      · exfalso
        rw [ls_qcRecv] at hqc; injection hqc with hreq
        have : (1 : ℝ) ≤ ((u + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos u)
        push_cast at hhi
        nlinarith
    have hweq : w = 0 := by omega
    rwa [hweq] at hw
  · have hne0 : v ≠ 0 := by omega
    rw [ite_eq_right hne0] at hlo
    have hqc : (lateStartTrace δ hδ0).qcRecv p (v - 1) = some (2 + (v : ℝ) * δ) := by
      rw [ls_qcRecv, show v - 1 + 1 = v by omega]
    obtain ⟨w, hw, hvw⟩ := (lateStartTrace δ hδ0).le_view_of_qcRecv (τ := τ) hqc hlo
    have hup := lateStartTrace_clock_ge_two_upper hδ0 hδ1 p (v := v) hhi
    have hw_clk := (lateStartTrace δ hδ0).view_eq_some_clock_ge hw
    rw [params4_viewClock] at hw_clk
    have hlt_next : (lateStartTrace δ hδ0).clock p τ < 2 * ((v + 1 : ℕ) : ℝ) := by
      refine lt_of_le_of_lt hup (max_lt ?_ ?_)
      · have hv1_r : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hvpos
        split_ifs <;> (push_cast at hhi ⊢; nlinarith)
      · push_cast at hhi ⊢; nlinarith
    have hw_lt : w < v + 1 := by
      have : (w : ℝ) < ((v + 1 : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have hweq : w = v := by omega
    rwa [hweq] at hw

private noncomputable def lateStartExecution (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    FeverExecution params4 where
  toRawTrace := lateStartTrace δ hδ0
  hbyz := by change (∅ : Finset (Fin params4.n)).card ≤ params4.t; simp
  hgst := by change (0 : ℝ) ≤ 0; norm_num
  hδ_pos := hδ0
  hδ_le := by change δ ≤ params4.Δ; rw [params4_Δ]; exact hδ1
  hinit_le := fun p _ => by rw [ls_init]; split_ifs <;> norm_num
  hinit_zero := ⟨0, by change (0 : Fin params4.n) ∉ (∅ : Finset _); simp,
    by rw [ls_init, ite_eq_left rfl]⟩
  hinit_sync := by
    rw [partialClockSync_iff]
    intro p _
    have heq : (Finset.univ.filter fun q : Fin params4.n =>
        q ∉ (lateStartTrace δ hδ0).byzantine ∧
          (lateStartTrace δ hδ0).initClock p - params4.Γ ≤
            (lateStartTrace δ hδ0).initClock q) = Finset.univ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, params4_Γ, iff_true]
      refine ⟨by change q ∉ (∅ : Finset _); simp, ?_⟩
      rw [ls_init, ls_init]; split_ifs <;> norm_num
    rw [heq, Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega
  hviewMsgSent_valid := fun p v ts h => by
    change (if v = 0 then some (if p = 0 then 0 else 2)
      else if params4.IsInitial v then some (2 + (v : ℝ) * δ) else none) = some ts at h
    by_cases hv0 : v = 0
    · subst hv0; rw [ite_eq_left rfl] at h; injection h with hts
      exact ⟨by rw [← hts]; split_ifs <;> norm_num, params4.isInitial_zero⟩
    · rw [ite_eq_right hv0] at h
      by_cases hv : params4.IsInitial v
      · rw [ite_eq_left hv] at h; injection h with hts
        exact ⟨by rw [← hts]; positivity, hv⟩
      · rw [ite_eq_right hv] at h; cases h
  hvcSent_valid := fun v ts h => by
    change (if params4.IsInitial v then some (2 + (v : ℝ) * δ + δ / 4) else none) = some ts at h
    split_ifs at h with hv
    · injection h with hts; exact ⟨by rw [← hts]; positivity, hv⟩
  hvcRecv_valid := fun p v r h => by
    rw [ls_vcRecv] at h
    split_ifs at h with hv
    · injection h with hr; exact ⟨by rw [← hr]; positivity, hv⟩
  hqcProd_nonneg := fun v tp h => by
    change some (2 + (v : ℝ) * δ + 3 * δ / 4) = some tp at h
    injection h with htp; rw [← htp]; positivity
  hqcRecv_nonneg := fun p v r h => by
    rw [ls_qcRecv] at h; injection h with hr; rw [← hr]; positivity
  hviewMsg_rule := fun p v ts _ => by
    constructor
    · intro h
      change (if v = 0 then some (if p = 0 then 0 else 2)
        else if params4.IsInitial v then some (2 + (v : ℝ) * δ) else none) = some ts at h
      by_cases hv0 : v = 0
      · subst hv0; rw [ite_eq_left rfl] at h; injection h with hts
        refine ⟨params4.isInitial_zero, ?_, ?_⟩
        · rw [lateStartTrace_reachTime_zero hδ0 p, hts]
        · rw [← hts]
          exact lateStartTrace_view_at hδ0 hδ1 p (v := 0) (by rw [ite_eq_left rfl])
            (by push_cast; split_ifs <;> linarith)
      · rw [ite_eq_right hv0] at h
        by_cases hv : params4.IsInitial v
        · rw [ite_eq_left hv] at h; injection h with hts
          have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
          refine ⟨hv, ?_, ?_⟩
          · rw [lateStartTrace_reachTime_init_pos hδ0 hδ1 p hv hvpos, hts]
          · rw [← hts]
            exact lateStartTrace_view_at hδ0 hδ1 p (v := v) (by rw [ite_eq_right hv0])
              (by push_cast; linarith)
        · rw [ite_eq_right hv] at h; cases h
    · rintro ⟨hv, hts, _⟩
      change (if v = 0 then some (if p = 0 then 0 else 2)
        else if params4.IsInitial v then some (2 + (v : ℝ) * δ) else none) = some ts
      by_cases hv0 : v = 0
      · subst hv0; rw [lateStartTrace_reachTime_zero hδ0 p] at hts
        rw [ite_eq_left rfl, hts]
      · have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
        rw [lateStartTrace_reachTime_init_pos hδ0 hδ1 p hv hvpos] at hts
        rw [ite_eq_right hv0, ite_eq_left hv, hts]
  hviewMsg_delivery := fun p v ts _ _ hsent => by
    change (if v = 0 then some (if p = 0 then 0 else 2)
      else if params4.IsInitial v then some (2 + (v : ℝ) * δ) else none) = some ts at hsent
    by_cases hv0 : v = 0
    · subst hv0; rw [ite_eq_left rfl] at hsent; injection hsent with hts
      refine ⟨if p = 0 then δ / 4 else 2 + δ / 4, ?_, ?_, ?_⟩
      · dsimp only [lateStartTrace]; rw [ite_eq_left rfl]
      · split_ifs at hts ⊢ <;> linarith
      · change (if p = 0 then δ / 4 else 2 + δ / 4) ≤ max 0 ts + δ
        have := le_max_right (0 : ℝ) ts
        split_ifs at hts ⊢ <;> linarith
    · rw [ite_eq_right hv0] at hsent
      by_cases hv : params4.IsInitial v
      · rw [ite_eq_left hv] at hsent; injection hsent with hts
        refine ⟨2 + (v : ℝ) * δ + δ / 4, ?_, by linarith, ?_⟩
        · change (if v = 0 then _ else if params4.IsInitial v then
            some (2 + (v : ℝ) * δ + δ / 4) else none) = _
          rw [ite_eq_right hv0, ite_eq_left hv]
        · change 2 + (v : ℝ) * δ + δ / 4 ≤ max 0 ts + δ
          have := le_max_right (0 : ℝ) ts; linarith
      · rw [ite_eq_right hv] at hsent; cases hsent
  hviewMsg_auth := fun p v trv _ _ hrecv => by
    change (if v = 0 then some (if p = 0 then δ / 4 else 2 + δ / 4)
      else if params4.IsInitial v then some (2 + (v : ℝ) * δ + δ / 4) else none) = some trv at hrecv
    by_cases hv0 : v = 0
    · subst hv0; rw [ite_eq_left rfl] at hrecv; injection hrecv with htrv
      refine ⟨if p = 0 then 0 else 2, ?_, ?_⟩
      · dsimp only [lateStartTrace]; rw [ite_eq_left rfl]
      · split_ifs at htrv ⊢ <;> linarith
    · rw [ite_eq_right hv0] at hrecv
      by_cases hv : params4.IsInitial v
      · rw [ite_eq_left hv] at hrecv; injection hrecv with htrv
        refine ⟨2 + (v : ℝ) * δ, ?_, by linarith⟩
        dsimp only [lateStartTrace]
        rw [ite_eq_right hv0, ite_eq_left hv]
      · rw [ite_eq_right hv] at hrecv; cases hrecv
  hvc_form := fun v S τ hv _ hSc hS => by
    rw [params4_t] at hSc
    by_cases hv0 : v = 0
    · subst hv0
      obtain ⟨q, hqS, hqne⟩ := fin4_card_ge_two_exists_ne_zero hSc
      obtain ⟨trv, hrecv, htrv_le⟩ := hS q hqS
      dsimp only [lateStartTrace] at hrecv
      rw [ite_eq_left rfl, ite_eq_right hqne] at hrecv; injection hrecv with htrv
      refine ⟨2 + δ / 4, ?_, by linarith⟩
      dsimp only [lateStartTrace]
      rw [ite_eq_left params4.isInitial_zero]; simp
    · obtain ⟨q, hqS, _⟩ := fin4_card_ge_two_exists_ne_zero hSc
      obtain ⟨trv, hrecv, htrv_le⟩ := hS q hqS
      dsimp only [lateStartTrace] at hrecv
      rw [ite_eq_right hv0, ite_eq_left hv] at hrecv; injection hrecv with htrv
      refine ⟨2 + (v : ℝ) * δ + δ / 4, ?_, by linarith⟩
      dsimp only [lateStartTrace]
      rw [ite_eq_left hv]
  hvc_broadcast := fun v ts _ hvc => by
    change (if params4.IsInitial v then some (2 + (v : ℝ) * δ + δ / 4) else none) = some ts at hvc
    split_ifs at hvc with hv
    · injection hvc with hts
      refine ⟨⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q _ => ?_⟩,
        fun q _ => ⟨2 + (v : ℝ) * δ + δ / 2, by rw [ls_vcRecv, ite_eq_left hv], ?_⟩⟩
      · by_cases hv0 : v = 0
        · subst hv0
          refine ⟨if q = 0 then δ / 4 else 2 + δ / 4, ?_, ?_⟩
          · dsimp only [lateStartTrace]; rw [ite_eq_left rfl]
          · simp only [Nat.cast_zero, zero_mul, add_zero] at hts
            split_ifs <;> linarith
        · refine ⟨2 + (v : ℝ) * δ + δ / 4, ?_, by linarith⟩
          dsimp only [lateStartTrace]
          rw [ite_eq_right hv0, ite_eq_left hv]
      · change 2 + (v : ℝ) * δ + δ / 2 ≤ max 0 ts + δ
        have := le_max_right (0 : ℝ) ts; linarith
  hvc_unforgeable := fun p v r _ hvc => by
    rw [ls_vcRecv] at hvc
    split_ifs at hvc with hv
    · injection hvc with hr
      refine ⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q _ _ => ?_⟩
      by_cases hv0 : v = 0
      · subst hv0
        refine ⟨if q = 0 then 0 else 2, by split_ifs <;> norm_num, ?_,
          lateStartTrace_view_at hδ0 hδ1 q (v := 0) (by rw [ite_eq_left rfl])
            (by push_cast; split_ifs <;> linarith)⟩
        simp only [Nat.cast_zero, zero_mul, add_zero] at hr
        split_ifs <;> linarith
      · exact ⟨2 + (v : ℝ) * δ, by positivity, by linarith,
          lateStartTrace_view_at hδ0 hδ1 q (v := v) (by rw [ite_eq_right hv0])
            (by push_cast; linarith)⟩
  hqc_unforgeable := fun p v r _ hqc => by
    rw [ls_qcRecv] at hqc; injection hqc with hr
    refine ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
      fun q _ _ => ⟨2 + (v : ℝ) * δ + δ / 2, by positivity, by push_cast at hr; linarith,
        lateStartTrace_view_at hδ0 hδ1 q (v := v)
          (by split_ifs with hv0 hq0 <;> (try subst hv0; simp) <;> linarith)
          (by push_cast; linarith)⟩⟩
  hqc_honest_origin := fun p v r _ _ hqc => by
    rw [ls_qcRecv] at hqc; injection hqc with hr
    exact ⟨2 + (v : ℝ) * δ + 3 * δ / 4, rfl, by push_cast at hr; linarith⟩
  hqc_prod_valid := fun v tp _ hprod => by
    change some (2 + (v : ℝ) * δ + 3 * δ / 4) = some tp at hprod; injection hprod with htp
    refine ⟨⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
      fun q _ _ => ⟨2 + (v : ℝ) * δ + δ / 2, by positivity, by linarith,
        lateStartTrace_view_at hδ0 hδ1 q (v := v)
          (by split_ifs with hv0 hq0 <;> (try subst hv0; simp) <;> linarith)
          (by push_cast; linarith)⟩⟩,
      fun q _ => ⟨2 + ((v + 1 : ℕ) : ℝ) * δ, rfl, by push_cast; linarith, ?_⟩⟩
    change 2 + ((v + 1 : ℕ) : ℝ) * δ ≤ max 0 tp + δ
    have := le_max_right (0 : ℝ) tp; push_cast; linarith
  hview_completion := fun v τ Q _ _ hQc _ hstay => by
    have hbound : 2 + ((v + 1 : ℕ) : ℝ) * δ ≤ τ + params4.x * (lateStartTrace δ hδ0).δ := by
      by_cases hle : 2 + ((v + 1 : ℕ) : ℝ) * δ ≤ τ
      · rw [params4_x]; change 2 + ((v + 1 : ℕ) : ℝ) * δ ≤ τ + 2 * δ; linarith
      · push Not at hle
        have hQ3 : 3 ≤ Q.card := by
          change 4 - params4.t ≤ Q.card at hQc; rw [params4_t] at hQc; omega
        obtain ⟨q, hqQ, hqne⟩ := fin4_card_ge_two_exists_ne_zero (S := Q) (by omega)
        have hvq := hstay q hqQ τ (le_refl _)
          (by rw [params4_x]; change τ < τ + 2 * δ; linarith)
          (fun r hr => by rw [ls_qcRecv] at hr; injection hr with hreq; linarith)
        have hclk := (lateStartTrace δ hδ0).view_eq_some_clock_ge hvq
        have hlo : 2 + (v : ℝ) * δ ≤ τ := by
          rcases Nat.eq_zero_or_pos v with rfl | hvpos
          · by_contra hlt; push Not at hlt
            simp only [Nat.cast_zero, zero_mul, add_zero] at hlt
            rw [lateStartTrace_clock_before_two hδ0 q hlt, params4.viewClock_zero,
              ite_eq_right hqne] at hclk
            linarith
          · by_contra hlt; push Not at hlt
            have hlt' := lateStartTrace_clock_lt_ge_two hδ0 hδ1 q (Or.inr ⟨hvpos, hqne⟩) hlt
            linarith
        rw [params4_x]; change 2 + ((v + 1 : ℕ) : ℝ) * δ ≤ τ + 2 * δ; push_cast; linarith
    refine ⟨2 + (v : ℝ) * δ + 3 * δ / 4, rfl, by push_cast at hbound; linarith,
      fun q _ => ⟨2 + ((v + 1 : ℕ) : ℝ) * δ, rfl, hbound⟩⟩

/-- **Counterexample 2 (`f = 0` latency without `HasStartedByGST`, `main.tex` L492)**:
For EVERY `0 < δ ≤ Δ = 1`, there exists a valid `f = 0` `FeverExecution params4` with `GST = 0`
satisfying `(†_{Γ, 0})` whose latency is `t* - GST ≥ Γ = 2 * Δ` (strictly violating `O(δ)` as
`δ → 0`). -/
theorem counterexample_f_zero_latency_before_startup {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ params4.Δ) :
    ∃ E : FeverExecution params4,
      E.toRawTrace.actualFaults = 0 ∧ E.gst = 0 ∧ E.δ = δ ∧
      ¬ E.HasStartedByGST ∧
      params4.Γ ≤ E.tStar - E.gst := by
  have hδ1' : δ ≤ 1 := by rwa [params4_Δ] at hδ1
  refine ⟨lateStartExecution δ hδ0 hδ1', ?_, rfl, rfl, ?_, ?_⟩
  · rw [(lateStartExecution δ hδ0 hδ1').toRawTrace.actualFaults_eq]
    change (∅ : Finset (Fin params4.n)).card = 0; rfl
  · rw [FeverExecution.hasStartedByGST_iff]
    rintro ⟨S, hSc, hSclk⟩
    rw [params4_t] at hSc
    obtain ⟨q, hqS, hqne⟩ := fin4_card_ge_two_exists_ne_zero hSc
    have h0 := (hSclk q hqS).2
    change 0 ≤ (lateStartTrace δ hδ0).clock q 0 at h0
    rw [lateStartTrace_clock_before_two hδ0 q (by norm_num), ite_eq_right hqne] at h0
    linarith
  · obtain ⟨v, _, hprod, _⟩ := (lateStartExecution δ hδ0 hδ1').tStar_attained
    change some (2 + (v : ℝ) * δ + 3 * δ / 4) = some (lateStartExecution δ hδ0 hδ1').tStar at hprod
    injection hprod with htp
    rw [params4_Γ]
    change 2 ≤ (lateStartExecution δ hδ0 hδ1').tStar - 0
    have : 0 ≤ (v : ℝ) * δ := mul_nonneg (Nat.cast_nonneg v) (le_of_lt hδ0)
    linarith

end Papers.arxiv_2301_09881
