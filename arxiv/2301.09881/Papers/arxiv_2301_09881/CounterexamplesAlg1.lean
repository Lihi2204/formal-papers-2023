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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fever: Algorithm 1 `v' ≥ v` Guard Counterexample

Compiling `sorry`-free counterexample supporting `Papers/arxiv_2301_09881/README.md`
(`## Formalization Notes`):

## Main definitions

* `Alg1GuardedExecution`: Continuous-time Fever execution obeying every rule of `FeverExecution`
  except with VC formation restricted by Algorithm 1's literal `v' ≥ v` guard (`main.tex` L393).

## Main results

* `counterexample_alg1_view_guard_latency`: For every `0 < δ ≤ Δ = 1`, constructs a valid `f = 0`
  `Alg1GuardedExecution params4` with `Γ ≤ GST` in which no QC is produced before
  `GST + Γ = GST + 2 * Δ`, proving Algorithm 1's literal `v' ≥ v` guard (`main.tex` L393)
  breaks `O(δ)` optimistic responsiveness and must be omitted as in Section 3 prose (`L332`).
-/

public section

namespace Papers.arxiv_2301_09881

private theorem fin4_card_ge_three_exists_ge_two {Q : Finset (Fin params4.n)} (hQ : 3 ≤ Q.card) :
    ∃ q ∈ Q, 2 ≤ q.val := by
  by_contra h
  push Not at h
  have hsub : Q ⊆ ({0, 1} : Finset (Fin params4.n)) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hlt := h q hq
    have h0v : (0 : Fin params4.n).val = 0 := by decide
    have h1v : (1 : Fin params4.n).val = 1 := by decide
    have hval : q.val = 0 ∨ q.val = 1 := by omega
    rcases hval with h0 | h1
    · left; ext; rw [h0v]; exact h0
    · right; ext; rw [h1v]; exact h1
  have hle := Finset.card_le_card hsub
  have h01 : ({0, 1} : Finset (Fin params4.n)).card ≤ 2 := Finset.card_le_two
  omega

private theorem fin4_card_ge_three_mem_zero_and_two_or_one {Q : Finset (Fin params4.n)}
    (hQ : 3 ≤ Q.card) :
    (1 : Fin params4.n) ∈ Q ∨ ((0 : Fin params4.n) ∈ Q ∧ (2 : Fin params4.n) ∈ Q) := by
  by_cases h1 : (1 : Fin params4.n) ∈ Q
  · exact Or.inl h1
  · right
    have hsub : Q ⊆ ({0, 2, 3} : Finset (Fin params4.n)) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hne : q ≠ 1 := fun heq => h1 (heq ▸ hq)
      have hlt : q.val < 4 := q.isLt
      have h0v : (0 : Fin params4.n).val = 0 := by decide
      have h1v : (1 : Fin params4.n).val = 1 := by decide
      have h2v : (2 : Fin params4.n).val = 2 := by decide
      have h3v : (3 : Fin params4.n).val = 3 := by decide
      have hval_ne : q.val ≠ 1 := fun hv => hne (Fin.ext (by rw [h1v]; exact hv))
      have hval : q.val = 0 ∨ q.val = 2 ∨ q.val = 3 := by omega
      rcases hval with h0 | h2 | h3
      · left; ext; rw [h0v]; exact h0
      · right; left; ext; rw [h2v]; exact h2
      · right; right; ext; rw [h3v]; exact h3
    have hcard023 : ({0, 2, 3} : Finset (Fin params4.n)).card = 3 := by decide
    have heq : Q = ({0, 2, 3} : Finset (Fin params4.n)) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq]
    exact ⟨by decide, by decide⟩

/-! ### Counterexample 4: Algorithm 1 `v' ≥ v` Guard (`main.tex` L393 vs. Section 3 L332) -/

/-- A continuous-time Fever execution obeying every rule of `FeverExecution` EXCEPT that VC
formation is restricted by Algorithm 1's literal `v' ≥ v` guard (`main.tex` line 393): a correct
leader `lead(v')` forms a VC for `v'` only when its own view at message receipt is `≤ v'`. -/
structure Alg1GuardedExecution (P : FeverParams) extends RawTrace P where
  /-- At most `t` processors are Byzantine. -/
  hbyz : byzantine.card ≤ P.t
  /-- Global Stabilisation Time is non-negative. -/
  hgst : 0 ≤ gst
  /-- Actual post-GST message delay is strictly positive. -/
  hδ_pos : 0 < δ
  /-- Actual post-GST message delay is at most `Δ`. -/
  hδ_le : δ ≤ P.Δ
  /-- Correct initial clocks are `≤ 0`. -/
  hinit_le : ∀ p, p ∉ byzantine → initClock p ≤ 0
  /-- Some correct processor starts at clock `0`. -/
  hinit_zero : ∃ p, p ∉ byzantine ∧ initClock p = 0
  /-- Partial initial clock synchronisation `(†_{Γ, 0})`. -/
  hinit_sync : PartialClockSync P byzantine P.Γ initClock
  /-- Non-negativity and initiality of `viewMsgSent`. -/
  hviewMsgSent_valid : ∀ p v ts, viewMsgSent p v = some ts → 0 ≤ ts ∧ P.IsInitial v
  /-- Non-negativity and initiality of `vcSent`. -/
  hvcSent_valid : ∀ v ts, vcSent v = some ts → 0 ≤ ts ∧ P.IsInitial v
  /-- Non-negativity and initiality of `vcRecv`. -/
  hvcRecv_valid : ∀ p v r, vcRecv p v = some r → 0 ≤ r ∧ P.IsInitial v
  /-- Non-negativity of `qcProd`. -/
  hqcProd_nonneg : ∀ v tp, qcProd v = some tp → 0 ≤ tp
  /-- Non-negativity of `qcRecv`. -/
  hqcRecv_nonneg : ∀ p v r, qcRecv p v = some r → 0 ≤ r
  /-- `view` message emission rule (Algorithm 1 lines 371–374). -/
  hviewMsg_rule : ∀ p v ts, p ∉ byzantine →
    (viewMsgSent p v = some ts ↔
      P.IsInitial v ∧ ts = toRawTrace.reachTime p v ∧ toRawTrace.view p ts = some v)
  /-- Partial synchrony delivery of `view` messages. -/
  hviewMsg_delivery : ∀ p v ts, p ∉ byzantine → P.lead v ∉ byzantine →
    viewMsgSent p v = some ts →
    ∃ trv, viewMsgRecv p v = some trv ∧ ts < trv ∧ trv ≤ max gst ts + δ
  /-- Authentication of `view` messages. -/
  hviewMsg_auth : ∀ p v trv, p ∉ byzantine → P.lead v ∉ byzantine →
    viewMsgRecv p v = some trv →
    ∃ ts, viewMsgSent p v = some ts ∧ ts < trv
  /-- Literal Algorithm 1 line 393 guarded VC formation rule (`for v' ≥ v`). -/
  hvc_form_alg1 : ∀ v (S : Finset (Fin P.n)) (τ : ℝ), P.IsInitial v → P.lead v ∉ byzantine →
    P.t + 1 ≤ S.card →
    (∀ q ∈ S, ∃ trv, viewMsgRecv q v = some trv ∧ trv ≤ τ ∧
      ∀ w, toRawTrace.view (P.lead v) trv = some w → w ≤ v) →
    ∃ ts, vcSent v = some ts ∧ ts ≤ τ
  /-- Soundness and broadcast of VCs. -/
  hvc_broadcast : ∀ v ts, P.lead v ∉ byzantine → vcSent v = some ts →
    (∃ S : Finset (Fin P.n), P.t + 1 ≤ S.card ∧
      ∀ q ∈ S, ∃ trv, viewMsgRecv q v = some trv ∧ trv ≤ ts) ∧
    (∀ q, q ∉ byzantine → ∃ r, vcRecv q v = some r ∧ r ≤ max gst ts + δ)
  /-- Unforgeability of VCs. -/
  hvc_unforgeable : ∀ p v r, p ∉ byzantine → vcRecv p v = some r →
    ∃ S : Finset (Fin P.n), P.t + 1 ≤ S.card ∧
      ∀ q ∈ S, q ∉ byzantine → ∃ ts, 0 ≤ ts ∧ ts < r ∧ toRawTrace.view q ts = some v
  /-- Unforgeability of QCs. -/
  hqc_unforgeable : ∀ p v r, p ∉ byzantine → qcRecv p v = some r →
    ∃ S : Finset (Fin P.n), P.n - P.t ≤ S.card ∧
      ∀ q ∈ S, q ∉ byzantine → ∃ ts, 0 ≤ ts ∧ ts < r ∧ toRawTrace.view q ts = some v
  /-- Honest-leader QC origin. -/
  hqc_honest_origin : ∀ p v r, p ∉ byzantine → P.lead v ∉ byzantine →
    qcRecv p v = some r → ∃ tp, qcProd v = some tp ∧ tp ≤ r
  /-- Honest-leader QC production validity and broadcast. -/
  hqc_prod_valid : ∀ v tp, P.lead v ∉ byzantine → qcProd v = some tp →
    (∃ S : Finset (Fin P.n), P.n - P.t ≤ S.card ∧
      ∀ q ∈ S, q ∉ byzantine → ∃ ts, 0 ≤ ts ∧ ts < tp ∧ toRawTrace.view q ts = some v) ∧
    (∀ q, q ∉ byzantine → ∃ r, qcRecv q v = some r ∧ tp ≤ r ∧ r ≤ max gst tp + δ)
  /-- Underlying protocol view completion (Section 2, line 290). -/
  hview_completion : ∀ v (τ : ℝ) (Q : Finset (Fin P.n)),
    P.lead v ∉ byzantine → gst ≤ τ →
    P.n - P.t ≤ Q.card → (∀ q ∈ Q, q ∉ byzantine) →
    (∀ q ∈ Q, ∀ τ', τ ≤ τ' → τ' < τ + P.x * δ →
      (∀ r, qcRecv q v = some r → τ' < r) → toRawTrace.view q τ' = some v) →
    ∃ tp, qcProd v = some tp ∧ tp ≤ τ + P.x * δ ∧
      ∀ q, q ∉ byzantine → ∃ r, qcRecv q v = some r ∧ r ≤ τ + P.x * δ

private def alg1InitClock (p : Fin params4.n) : ℝ :=
  if p = 1 then 0 else if p = 0 then -2 else -8

private noncomputable def alg1Trace (δ : ℝ) (hδ0 : 0 < δ) : RawTrace params4 where
  byzantine := ∅
  gst := 12
  δ := δ
  initClock := alg1InitClock
  viewMsgSent := fun p v =>
    if v = 0 then some (if p = 1 then 0 else if p = 0 then 2 else 8)
    else if v = 3 then some (if p = 1 then 6 else if p = 0 then 8 else 14)
    else if v = 6 then some (if p = 1 then 12 else if p = 0 then 14 else 14 + δ / 2)
    else if 7 ≤ v ∧ params4.IsInitial v then some (14 + ((v - 6 : ℕ) : ℝ) * δ)
    else none
  viewMsgRecv := fun p v =>
    if v = 0 then some (12 + δ / 2)
    else if v = 3 then some (if p = 1 ∨ p = 0 then 12 + δ / 2 else 14 + δ / 4)
    else if v = 6 then some (if p = 1 then 12 + δ / 4
      else if p = 0 then 14 + δ / 4 else 14 + 3 * δ / 4)
    else if 7 ≤ v ∧ params4.IsInitial v then some (14 + ((v - 6 : ℕ) : ℝ) * δ + δ / 4)
    else none
  vcSent := fun v =>
    if v = 6 then some (14 + δ / 4)
    else if 7 ≤ v ∧ params4.IsInitial v then some (14 + ((v - 6 : ℕ) : ℝ) * δ + δ / 4)
    else none
  vcRecv := fun _ v =>
    if v = 6 then some (14 + δ / 2)
    else if 7 ≤ v ∧ params4.IsInitial v then some (14 + ((v - 6 : ℕ) : ℝ) * δ + δ / 2)
    else none
  qcProd := fun v =>
    if v < 6 then none else some (14 + ((v - 6 : ℕ) : ℝ) * δ + 3 * δ / 4)
  qcRecv := fun _ v =>
    if v < 6 then none else some (14 + ((v - 5 : ℕ) : ℝ) * δ)
  nonZeno := fun τ => by
    obtain ⟨V₀, hV₀⟩ := exists_nat_gt_affine (a := δ) (b := 6 * δ) (τ := τ) hδ0
    refine ⟨max V₀ 7, ?_, ?_, ?_⟩
    · intro p v hv r hr
      have hne6 : v ≠ 6 := by omega
      rw [ite_eq_right hne6] at hr
      split_ifs at hr with h
      · injection hr with hr
        have h1 := hV₀ v (by omega)
        have hcast : ((v - 6 : ℕ) : ℝ) = (v : ℝ) - 6 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hcast] at hr; nlinarith
    · intro p v hv r hr
      rw [ite_eq_right (by omega : ¬ v < 6)] at hr; injection hr with hr
      have h1 := hV₀ v (by omega)
      have hcast : ((v - 5 : ℕ) : ℝ) = (v : ℝ) - 5 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcast] at hr; nlinarith
    · intro v hv r hr
      rw [ite_eq_right (by omega : ¬ v < 6)] at hr; injection hr with hr
      have h1 := hV₀ v (by omega)
      have hcast : ((v - 6 : ℕ) : ℝ) = (v : ℝ) - 6 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcast] at hr; nlinarith

private theorem a1_init (δ : ℝ) (hδ0 : 0 < δ) (p : Fin params4.n) :
    (alg1Trace δ hδ0).initClock p = alg1InitClock p := rfl

private theorem a1_vcRecv_cases {δ : ℝ} {hδ0 : 0 < δ} {p : Fin params4.n} {u : ℕ} {r : ℝ}
    (h : (alg1Trace δ hδ0).vcRecv p u = some r) :
    (u = 6 ∧ r = 14 + δ / 2) ∨
      (7 ≤ u ∧ params4.IsInitial u ∧ r = 14 + ((u - 6 : ℕ) : ℝ) * δ + δ / 2) := by
  change (if u = 6 then some (14 + δ / 2)
    else if 7 ≤ u ∧ params4.IsInitial u then some (14 + ((u - 6 : ℕ) : ℝ) * δ + δ / 2)
    else none) = some r at h
  by_cases h6 : u = 6
  · rw [ite_eq_left h6] at h; injection h with hr; exact Or.inl ⟨h6, hr.symm⟩
  · rw [ite_eq_right h6] at h
    by_cases h7 : 7 ≤ u ∧ params4.IsInitial u
    · rw [ite_eq_left h7] at h; injection h with hr; exact Or.inr ⟨h7.1, h7.2, hr.symm⟩
    · rw [ite_eq_right h7] at h; cases h

private theorem a1_qcRecv_cases {δ : ℝ} {hδ0 : 0 < δ} {p : Fin params4.n} {u : ℕ} {r : ℝ}
    (h : (alg1Trace δ hδ0).qcRecv p u = some r) :
    6 ≤ u ∧ r = 14 + ((u - 5 : ℕ) : ℝ) * δ := by
  change (if u < 6 then none else some (14 + ((u - 5 : ℕ) : ℝ) * δ)) = some r at h
  by_cases hlt : u < 6
  · rw [ite_eq_left hlt] at h; cases h
  · rw [ite_eq_right hlt] at h; injection h with hr; exact ⟨by omega, hr.symm⟩

private theorem alg1Trace_clock_before_14h {δ : ℝ} (hδ0 : 0 < δ) (p : Fin params4.n)
    {τ : ℝ} (hτ : τ < 14 + δ / 2) :
    (alg1Trace δ hδ0).clock p τ = alg1InitClock p + τ := by
  apply le_antisymm
  · rcases (alg1Trace δ hδ0).clock_attained p τ with
        h | ⟨u, r, hvc, hr, _⟩ | ⟨u, r, hqc, hr, _⟩
    · rw [a1_init] at h; exact le_of_eq h
    · rcases a1_vcRecv_cases hvc with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · linarith
      · have : 0 ≤ ((u - 6 : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hδ0)
        linarith
    · obtain ⟨hu6, rfl⟩ := a1_qcRecv_cases hqc
      have h1 : (1 : ℝ) ≤ ((u - 5 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ u - 5 by omega)
      nlinarith
  · have h := (alg1Trace δ hδ0).initClock_add_le_clock p τ
    rw [a1_init] at h; exact h

private theorem alg1Trace_clock_upper {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (p : Fin params4.n) {v : ℕ} (hv6 : 6 ≤ v) {τ : ℝ}
    (hhi : τ < 14 + ((v - 5 : ℕ) : ℝ) * δ) :
    (alg1Trace δ hδ0).clock p τ ≤
      max (alg1InitClock p + τ) (2 * (v : ℝ) + (τ - (14 + ((v - 6 : ℕ) : ℝ) * δ))) := by
  rcases (alg1Trace δ hδ0).clock_attained p τ with
      h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
  · rw [a1_init] at h; rw [h]; exact le_max_left _ _
  · rcases a1_vcRecv_cases hvc with ⟨rfl, rfl⟩ | ⟨hu7, _, rfl⟩
    · rw [params4_viewClock] at h
      have hcast : ((v - 6 : ℕ) : ℝ) = (v : ℝ) - 6 := by rw [Nat.cast_sub hv6]; norm_num
      have hv6_r : (6 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv6
      rw [hcast]
      exact le_trans (by nlinarith) (le_max_right _ _)
    · rw [params4_viewClock] at h
      have hu_le : u ≤ v := by
        have hlt : ((u - 6 : ℕ) : ℝ) * δ < ((v - 5 : ℕ) : ℝ) * δ := by linarith
        have hlt' : ((u - 6 : ℕ) : ℝ) < ((v - 5 : ℕ) : ℝ) :=
          lt_of_mul_lt_mul_right hlt (le_of_lt hδ0)
        have hlt_n : u - 6 < v - 5 := by exact_mod_cast hlt'
        omega
      have hc1 : ((u - 6 : ℕ) : ℝ) = (u : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hc2 : ((v - 6 : ℕ) : ℝ) = (v : ℝ) - 6 := by rw [Nat.cast_sub hv6]; norm_num
      have hu_r : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast hu_le
      rw [hc1] at h; rw [hc2]
      exact le_trans (by nlinarith) (le_max_right _ _)
  · obtain ⟨hu6, rfl⟩ := a1_qcRecv_cases hqc
    rw [params4_viewClock] at h
    have hu_le : u + 1 ≤ v := by
      have hlt' : ((u - 5 : ℕ) : ℝ) * δ < ((v - 5 : ℕ) : ℝ) * δ := by linarith
      have hlt'' : ((u - 5 : ℕ) : ℝ) < ((v - 5 : ℕ) : ℝ) :=
        lt_of_mul_lt_mul_right hlt' (le_of_lt hδ0)
      have hlt_n : u - 5 < v - 5 := by exact_mod_cast hlt''
      omega
    have hc1 : ((u - 5 : ℕ) : ℝ) = ((u + 1 : ℕ) : ℝ) - 6 := by
      have : u - 5 = (u + 1) - 6 := by omega
      rw [this, Nat.cast_sub (by omega)]; norm_num
    have hc2 : ((v - 6 : ℕ) : ℝ) = (v : ℝ) - 6 := by rw [Nat.cast_sub hv6]; norm_num
    have hu_r : ((u + 1 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hu_le
    rw [hc1] at h; rw [hc2]
    exact le_trans (by nlinarith) (le_max_right _ _)

private theorem alg1Trace_clock_lt_ge7 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (p : Fin params4.n) {v : ℕ} (hv : 8 ≤ v ∨ (7 ≤ v ∧ 2 ≤ p.val)) {τ : ℝ}
    (hlt : τ < 14 + ((v - 6 : ℕ) : ℝ) * δ) :
    (alg1Trace δ hδ0).clock p τ < params4.viewClock v := by
  have hv7 : 7 ≤ v := by omega
  have hup := alg1Trace_clock_upper hδ0 hδ1 p (v := v - 1) (by omega) (τ := τ)
    (by
      have hsub : v - 1 - 5 = v - 6 := by omega
      rwa [hsub])
  rw [params4_viewClock]
  have hc1 : ((v - 1 : ℕ) : ℝ) = (v : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc2 : ((v - 1 - 6 : ℕ) : ℝ) = (v : ℝ) - 7 := by
    have hsub : v - 1 - 6 = v - 7 := by omega
    rw [hsub, Nat.cast_sub (by omega)]; norm_num
  have hc3 : ((v - 6 : ℕ) : ℝ) = (v : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hc1, hc2] at hup; rw [hc3] at hlt
  have hright : 2 * ((v : ℝ) - 1) + (τ - (14 + ((v : ℝ) - 7) * δ)) < 2 * (v : ℝ) := by nlinarith
  have hleft : alg1InitClock p + τ < 2 * (v : ℝ) := by
    unfold alg1InitClock
    rcases hv with hv8 | ⟨hv7', hp2⟩
    · have hv8_r : (8 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv8
      split_ifs <;> nlinarith
    · have hne1 : p ≠ 1 := fun h => by
        subst h
        have hval : (1 : Fin params4.n).val = 1 := by decide
        omega
      have hne0 : p ≠ 0 := fun h => by
        subst h
        have hval : (0 : Fin params4.n).val = 0 := by decide
        omega
      have hv7_r : (7 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv7'
      rw [ite_eq_right hne1, ite_eq_right hne0]; nlinarith
  exact lt_of_le_of_lt hup (max_lt hleft hright)

private theorem alg1Trace_view_before_14h {δ : ℝ} (hδ0 : 0 < δ) (p : Fin params4.n)
    {v : ℕ} (hv : params4.IsInitial v) {τ : ℝ} (hτ : τ < 14 + δ / 2)
    (hlo : params4.viewClock v ≤ alg1InitClock p + τ)
    (hhi : alg1InitClock p + τ < params4.viewClock (v + 3)) :
    (alg1Trace δ hδ0).view p τ = some v := by
  have hclk := alg1Trace_clock_before_14h hδ0 p hτ
  obtain ⟨w, hw, hvw⟩ :=
    (alg1Trace δ hδ0).le_view_of_isInitial_clock_le hv (by rw [hclk]; exact hlo)
  have hw_le : w ≤ v := by
    refine (alg1Trace δ hδ0).view_le_of_bounds hw (fun u hu hcu => ?_) (fun u r hqc hr => ?_)
    · rw [hclk] at hcu
      have hlt : u < v + 3 := params4.viewClock_lt_iff.mp (lt_of_le_of_lt hcu hhi)
      exact params4.le_of_isInitial_lt_add_k hv hu (by rw [params4_k]; exact hlt)
    · exfalso
      obtain ⟨hu6, rfl⟩ := a1_qcRecv_cases hqc
      have h1 : (1 : ℝ) ≤ ((u - 5 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ u - 5 by omega)
      nlinarith
  have hweq : w = v := le_antisymm hw_le hvw
  rwa [hweq] at hw

private theorem alg1Trace_view_ge6 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (p : Fin params4.n)
    {v : ℕ} (hv6 : 6 ≤ v) {τ : ℝ}
    (hlo : (if v = 6 then 14 + δ / 2 else 14 + ((v - 6 : ℕ) : ℝ) * δ) ≤ τ)
    (hhi : τ < 14 + ((v - 5 : ℕ) : ℝ) * δ) :
    (alg1Trace δ hδ0).view p τ = some v := by
  by_cases h6 : v = 6
  · subst h6
    rw [ite_eq_left rfl] at hlo
    have hinit6 : params4.IsInitial 6 := by rw [params4_isInitial_iff]; norm_num
    have hvc : (alg1Trace δ hδ0).vcRecv p 6 = some (14 + δ / 2) := by
      dsimp only [alg1Trace]; rw [ite_eq_left rfl]
    have hclk_ge : params4.viewClock 6 ≤ (alg1Trace δ hδ0).clock p τ := by
      have := (alg1Trace δ hδ0).vc_le_clock hvc hlo; linarith
    obtain ⟨w, hw, hvw⟩ := (alg1Trace δ hδ0).le_view_of_isInitial_clock_le hinit6 hclk_ge
    have hup := alg1Trace_clock_upper hδ0 hδ1 p (v := 6) (le_refl _) hhi
    have hw_le : w ≤ 6 := by
      refine (alg1Trace δ hδ0).view_le_of_bounds hw (fun u hu hcu => ?_) (fun u r hqc hr => ?_)
      · have hhi' : τ < 14 + δ := by simpa using hhi
        have hlt18 : (alg1Trace δ hδ0).clock p τ < 18 := by
          refine lt_of_le_of_lt hup (max_lt ?_ ?_)
          · unfold alg1InitClock; split_ifs <;> linarith
          · norm_num; linarith
        have hu_lt9 : u < 9 := by
          rw [params4_viewClock] at hcu
          have : (u : ℝ) < 9 := by linarith
          exact_mod_cast this
        exact params4.le_of_isInitial_lt_add_k hinit6 hu (by rw [params4_k]; exact hu_lt9)
      · exfalso
        obtain ⟨hu6, rfl⟩ := a1_qcRecv_cases hqc
        have h1 : (1 : ℝ) ≤ ((u - 5 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ u - 5 by omega)
        have hhi' : τ < 14 + δ := by simpa using hhi
        nlinarith
    have hweq : w = 6 := le_antisymm hw_le hvw
    rwa [hweq] at hw
  · rw [ite_eq_right h6] at hlo
    have hv7 : 7 ≤ v := by omega
    have hqc : (alg1Trace δ hδ0).qcRecv p (v - 1) = some (14 + ((v - 6 : ℕ) : ℝ) * δ) := by
      change (if v - 1 < 6 then none else some (14 + ((v - 1 - 5 : ℕ) : ℝ) * δ)) = _
      rw [ite_eq_right (by omega), show v - 1 - 5 = v - 6 by omega]
    obtain ⟨w, hw, hvw⟩ := (alg1Trace δ hδ0).le_view_of_qcRecv (τ := τ) hqc hlo
    have hup := alg1Trace_clock_upper hδ0 hδ1 p hv6 hhi
    have hw_clk := (alg1Trace δ hδ0).view_eq_some_clock_ge hw
    rw [params4_viewClock] at hw_clk
    have hc1 : ((v - 6 : ℕ) : ℝ) = (v : ℝ) - 6 := by rw [Nat.cast_sub hv6]; norm_num
    have hc2 : ((v - 5 : ℕ) : ℝ) = (v : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc1] at hup; rw [hc2] at hhi
    have hlt_next : (alg1Trace δ hδ0).clock p τ < 2 * ((v + 1 : ℕ) : ℝ) := by
      refine lt_of_le_of_lt hup (max_lt ?_ ?_)
      · have hv7_r : (7 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv7
        unfold alg1InitClock; split_ifs <;> (push_cast; nlinarith)
      · push_cast; nlinarith
    have hw_lt : w < v + 1 := by
      have : (w : ℝ) < ((v + 1 : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have hweq : w = v := by omega
    rwa [hweq] at hw

private theorem alg1Trace_reachTime_init {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (p : Fin params4.n)
    {v : ℕ} (hv : params4.IsInitial v) :
    (alg1Trace δ hδ0).reachTime p v =
      if v = 0 then (if p = 1 then 0 else if p = 0 then 2 else 8)
      else if v = 3 then (if p = 1 then 6 else if p = 0 then 8 else 14)
      else if v = 6 then (if p = 1 then 12 else if p = 0 then 14 else 14 + δ / 2)
      else 14 + ((v - 6 : ℕ) : ℝ) * δ := by
  by_cases h0 : v = 0
  · subst h0; rw [ite_eq_left rfl]
    apply le_antisymm
    · refine (alg1Trace δ hδ0).reachTime_le_of_clock_ge (by split_ifs <;> norm_num) ?_
      rw [alg1Trace_clock_before_14h hδ0 p (by split_ifs <;> linarith), params4.viewClock_zero]
      unfold alg1InitClock; split_ifs <;> norm_num
    · by_contra hlt; push Not at hlt
      have h1 := (alg1Trace δ hδ0).viewClock_le_clock_reachTime p 0
      rw [alg1Trace_clock_before_14h hδ0 p (by split_ifs at hlt <;> linarith),
        params4.viewClock_zero] at h1
      unfold alg1InitClock at h1; split_ifs at h1 hlt <;> linarith
  · rw [ite_eq_right h0]
    by_cases h3 : v = 3
    · subst h3; rw [ite_eq_left rfl]
      apply le_antisymm
      · refine (alg1Trace δ hδ0).reachTime_le_of_clock_ge (by split_ifs <;> norm_num) ?_
        rw [alg1Trace_clock_before_14h hδ0 p (by split_ifs <;> linarith), params4_viewClock]
        unfold alg1InitClock; split_ifs <;> norm_num
      · by_contra hlt; push Not at hlt
        have h1 := (alg1Trace δ hδ0).viewClock_le_clock_reachTime p 3
        rw [alg1Trace_clock_before_14h hδ0 p (by split_ifs at hlt <;> linarith),
          params4_viewClock] at h1
        unfold alg1InitClock at h1; norm_num at h1; split_ifs at h1 hlt <;> linarith
    · rw [ite_eq_right h3]
      by_cases h6 : v = 6
      · subst h6; rw [ite_eq_left rfl]
        apply le_antisymm
        · refine (alg1Trace δ hδ0).reachTime_le_of_clock_ge (by split_ifs <;> positivity) ?_
          split_ifs with hp1 hp0
          · rw [alg1Trace_clock_before_14h hδ0 p (by linarith), params4_viewClock]
            unfold alg1InitClock; rw [ite_eq_left hp1]; norm_num
          · rw [alg1Trace_clock_before_14h hδ0 p (by linarith), params4_viewClock]
            unfold alg1InitClock; rw [ite_eq_right hp1, ite_eq_left hp0]; norm_num
          · have hvc : (alg1Trace δ hδ0).vcRecv p 6 = some (14 + δ / 2) := by
              dsimp only [alg1Trace]; rw [ite_eq_left rfl]
            have := (alg1Trace δ hδ0).vc_le_clock hvc (le_refl _); linarith
        · by_contra hlt; push Not at hlt
          have h1 := (alg1Trace δ hδ0).viewClock_le_clock_reachTime p 6
          rw [alg1Trace_clock_before_14h hδ0 p (by split_ifs at hlt <;> linarith),
            params4_viewClock] at h1
          unfold alg1InitClock at h1; norm_num at h1; split_ifs at h1 hlt <;> linarith
      · rw [ite_eq_right h6]
        have hv9 : 9 ≤ v := by
          rw [params4_isInitial_iff] at hv; rcases hv with ⟨m, rfl⟩; omega
        apply le_antisymm
        · refine (alg1Trace δ hδ0).reachTime_le_of_clock_ge (by positivity) ?_
          have hqc : (alg1Trace δ hδ0).qcRecv p (v - 1) = some (14 + ((v - 6 : ℕ) : ℝ) * δ) := by
            change (if v - 1 < 6 then none else some (14 + ((v - 1 - 5 : ℕ) : ℝ) * δ)) = _
            rw [ite_eq_right (by omega), show v - 1 - 5 = v - 6 by omega]
          have h := (alg1Trace δ hδ0).qc_le_clock hqc (le_refl _)
          have heq : v - 1 + 1 = v := by omega
          rw [heq] at h; linarith
        · by_contra hlt; push Not at hlt
          have h1 := (alg1Trace δ hδ0).viewClock_le_clock_reachTime p v
          have h2 := alg1Trace_clock_lt_ge7 hδ0 hδ1 p (Or.inl (by omega)) hlt
          linarith

private noncomputable def alg1Execution (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Alg1GuardedExecution params4 where
  toRawTrace := alg1Trace δ hδ0
  hbyz := by change (∅ : Finset (Fin params4.n)).card ≤ params4.t; simp
  hgst := by change (0 : ℝ) ≤ 12; norm_num
  hδ_pos := hδ0
  hδ_le := by change δ ≤ params4.Δ; rw [params4_Δ]; exact hδ1
  hinit_le := fun p _ => by rw [a1_init]; unfold alg1InitClock; split_ifs <;> norm_num
  hinit_zero := ⟨1, by change (1 : Fin params4.n) ∉ (∅ : Finset _); simp,
    by rw [a1_init]; unfold alg1InitClock; rw [ite_eq_left rfl]⟩
  hinit_sync := by
    rw [partialClockSync_iff]
    intro p _
    have hsub : ({0, 1} : Finset (Fin params4.n)) ⊆
        Finset.univ.filter fun q =>
          q ∉ (alg1Trace δ hδ0).byzantine ∧
            (alg1Trace δ hδ0).initClock p - params4.Γ ≤ (alg1Trace δ hδ0).initClock q := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, params4_Γ]
      refine ⟨by change q ∉ (∅ : Finset _); simp, ?_⟩
      have h01 : (0 : Fin params4.n) ≠ 1 := by decide
      rw [a1_init, a1_init]; unfold alg1InitClock
      rcases hq with rfl | rfl
      · rw [ite_eq_right h01, ite_eq_left rfl]; split_ifs <;> norm_num
      · rw [ite_eq_left rfl]; split_ifs <;> norm_num
    have hcard := Finset.card_le_card hsub
    have h2 : ({0, 1} : Finset (Fin params4.n)).card = 2 := by decide
    rw [params4_t]; omega
  hviewMsgSent_valid := fun p v ts h => by
    change (if v = 0 then some (if p = 1 then 0 else if p = 0 then 2 else 8)
      else if v = 3 then some (if p = 1 then 6 else if p = 0 then 8 else 14)
      else if v = 6 then some (if p = 1 then 12 else if p = 0 then 14 else 14 + δ / 2)
      else if 7 ≤ v ∧ params4.IsInitial v then some (14 + ((v - 6 : ℕ) : ℝ) * δ)
      else none) = some ts at h
    by_cases h0 : v = 0
    · subst h0; rw [ite_eq_left rfl] at h; injection h with hts
      exact ⟨by rw [← hts]; split_ifs <;> norm_num, params4.isInitial_zero⟩
    · rw [ite_eq_right h0] at h
      by_cases h3 : v = 3
      · subst h3; rw [ite_eq_left rfl] at h; injection h with hts
        exact ⟨by rw [← hts]; split_ifs <;> norm_num, (params4_isInitial_iff 3).mpr (dvd_refl 3)⟩
      · rw [ite_eq_right h3] at h
        by_cases h6 : v = 6
        · subst h6; rw [ite_eq_left rfl] at h; injection h with hts
          exact ⟨by rw [← hts]; split_ifs <;> positivity, by rw [params4_isInitial_iff]; norm_num⟩
        · rw [ite_eq_right h6] at h
          by_cases h7 : 7 ≤ v ∧ params4.IsInitial v
          · rw [ite_eq_left h7] at h; injection h with hts
            exact ⟨by rw [← hts]; positivity, h7.2⟩
          · rw [ite_eq_right h7] at h; cases h
  hvcSent_valid := fun v ts h => by
    change (if v = 6 then some (14 + δ / 4)
      else if 7 ≤ v ∧ params4.IsInitial v then some (14 + ((v - 6 : ℕ) : ℝ) * δ + δ / 4)
      else none) = some ts at h
    by_cases h6 : v = 6
    · subst h6; rw [ite_eq_left rfl] at h; injection h with hts
      exact ⟨by rw [← hts]; positivity, by rw [params4_isInitial_iff]; norm_num⟩
    · rw [ite_eq_right h6] at h
      by_cases h7 : 7 ≤ v ∧ params4.IsInitial v
      · rw [ite_eq_left h7] at h; injection h with hts; exact ⟨by rw [← hts]; positivity, h7.2⟩
      · rw [ite_eq_right h7] at h; cases h
  hvcRecv_valid := fun p v r h => by
    rcases a1_vcRecv_cases h with ⟨rfl, rfl⟩ | ⟨_, hv, rfl⟩
    · exact ⟨by positivity, by rw [params4_isInitial_iff]; norm_num⟩
    · exact ⟨by positivity, hv⟩
  hqcProd_nonneg := fun v tp h => by
    change (if v < 6 then none else some (14 + ((v - 6 : ℕ) : ℝ) * δ + 3 * δ / 4)) = some tp at h
    by_cases hlt : v < 6
    · rw [ite_eq_left hlt] at h; cases h
    · rw [ite_eq_right hlt] at h; injection h with htp; rw [← htp]; positivity
  hqcRecv_nonneg := fun p v r h => by
    obtain ⟨_, rfl⟩ := a1_qcRecv_cases h; positivity
  hviewMsg_rule := fun p v ts _ => by
    constructor
    · intro h
      change (if v = 0 then some (if p = 1 then 0 else if p = 0 then 2 else 8)
        else if v = 3 then some (if p = 1 then 6 else if p = 0 then 8 else 14)
        else if v = 6 then some (if p = 1 then 12 else if p = 0 then 14 else 14 + δ / 2)
        else if 7 ≤ v ∧ params4.IsInitial v then some (14 + ((v - 6 : ℕ) : ℝ) * δ)
        else none) = some ts at h
      by_cases h0 : v = 0
      · subst h0; rw [ite_eq_left rfl] at h; injection h with hts
        refine ⟨params4.isInitial_zero, ?_, ?_⟩
        · rw [alg1Trace_reachTime_init hδ0 hδ1 p params4.isInitial_zero, ite_eq_left rfl, hts]
        · rw [← hts]
          exact alg1Trace_view_before_14h hδ0 p params4.isInitial_zero (by split_ifs <;> linarith)
            (by rw [params4.viewClock_zero]; unfold alg1InitClock; split_ifs <;> norm_num)
            (by rw [params4_viewClock]; unfold alg1InitClock; split_ifs <;> norm_num)
      · rw [ite_eq_right h0] at h
        by_cases h3 : v = 3
        · subst h3; rw [ite_eq_left rfl] at h; injection h with hts
          have hinit3 : params4.IsInitial 3 := (params4_isInitial_iff 3).mpr (dvd_refl 3)
          refine ⟨hinit3, ?_, ?_⟩
          · rw [alg1Trace_reachTime_init hδ0 hδ1 p hinit3, ite_eq_right (by omega),
              ite_eq_left rfl, hts]
          · rw [← hts]
            exact alg1Trace_view_before_14h hδ0 p hinit3 (by split_ifs <;> linarith)
              (by rw [params4_viewClock]; unfold alg1InitClock; split_ifs <;> norm_num)
              (by rw [params4_viewClock]; unfold alg1InitClock; split_ifs <;> norm_num)
        · rw [ite_eq_right h3] at h
          by_cases h6 : v = 6
          · subst h6; rw [ite_eq_left rfl] at h; injection h with hts
            have hinit6 : params4.IsInitial 6 := by rw [params4_isInitial_iff]; norm_num
            refine ⟨hinit6, ?_, ?_⟩
            · rw [alg1Trace_reachTime_init hδ0 hδ1 p hinit6, ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_left rfl, hts]
            · rw [← hts]
              split_ifs with hp1 hp0
              · exact alg1Trace_view_before_14h hδ0 p hinit6 (by linarith)
                  (by rw [params4_viewClock]; unfold alg1InitClock; rw [ite_eq_left hp1]; norm_num)
                  (by rw [params4_viewClock]; unfold alg1InitClock; rw [ite_eq_left hp1]; norm_num)
              · exact alg1Trace_view_before_14h hδ0 p hinit6 (by linarith)
                  (by rw [params4_viewClock]; unfold alg1InitClock
                      rw [ite_eq_right hp1, ite_eq_left hp0]; norm_num)
                  (by rw [params4_viewClock]; unfold alg1InitClock
                      rw [ite_eq_right hp1, ite_eq_left hp0]; norm_num)
              · exact alg1Trace_view_ge6 hδ0 hδ1 p (le_refl _) (by rw [ite_eq_left rfl])
                  (by simp; linarith)
          · rw [ite_eq_right h6] at h
            by_cases h7 : 7 ≤ v ∧ params4.IsInitial v
            · rw [ite_eq_left h7] at h; injection h with hts
              refine ⟨h7.2, ?_, ?_⟩
              · rw [alg1Trace_reachTime_init hδ0 hδ1 p h7.2, ite_eq_right h0, ite_eq_right h3,
                  ite_eq_right h6, hts]
              · rw [← hts]
                have hsub : ((v - 6 : ℕ) : ℝ) + 1 = ((v - 5 : ℕ) : ℝ) := by
                  exact_mod_cast (show v - 6 + 1 = v - 5 by omega)
                exact alg1Trace_view_ge6 hδ0 hδ1 p (by omega)
                  (by rw [ite_eq_right h6]) (by nlinarith)
            · rw [ite_eq_right h7] at h; cases h
    · rintro ⟨hv, hts, _⟩
      rw [alg1Trace_reachTime_init hδ0 hδ1 p hv] at hts
      change (if v = 0 then some (if p = 1 then 0 else if p = 0 then 2 else 8)
        else if v = 3 then some (if p = 1 then 6 else if p = 0 then 8 else 14)
        else if v = 6 then some (if p = 1 then 12 else if p = 0 then 14 else 14 + δ / 2)
        else if 7 ≤ v ∧ params4.IsInitial v then some (14 + ((v - 6 : ℕ) : ℝ) * δ)
        else none) = some ts
      by_cases h0 : v = 0
      · subst h0; rw [ite_eq_left rfl] at hts ⊢; exact congrArg some hts.symm
      · rw [ite_eq_right h0] at hts ⊢
        by_cases h3 : v = 3
        · subst h3; rw [ite_eq_left rfl] at hts ⊢; exact congrArg some hts.symm
        · rw [ite_eq_right h3] at hts ⊢
          by_cases h6 : v = 6
          · subst h6; rw [ite_eq_left rfl] at hts ⊢; exact congrArg some hts.symm
          · rw [ite_eq_right h6] at hts ⊢
            have hv7 : 7 ≤ v := by
              rw [params4_isInitial_iff] at hv; rcases hv with ⟨m, rfl⟩; omega
            rw [ite_eq_left ⟨hv7, hv⟩]; exact congrArg some hts.symm
  hviewMsg_delivery := fun p v ts _ _ hsent => by
    change (if v = 0 then some (if p = 1 then 0 else if p = 0 then 2 else 8)
      else if v = 3 then some (if p = 1 then 6 else if p = 0 then 8 else 14)
      else if v = 6 then some (if p = 1 then 12 else if p = 0 then 14 else 14 + δ / 2)
      else if 7 ≤ v ∧ params4.IsInitial v then some (14 + ((v - 6 : ℕ) : ℝ) * δ)
      else none) = some ts at hsent
    have hmaxL := le_max_left (12 : ℝ) ts
    have hmaxR := le_max_right (12 : ℝ) ts
    by_cases h0 : v = 0
    · subst h0; rw [ite_eq_left rfl] at hsent; injection hsent with hts
      refine ⟨12 + δ / 2, (by dsimp only [alg1Trace]; rw [ite_eq_left rfl]),
        by split_ifs at hts <;> linarith, by change _ ≤ max 12 ts + δ; linarith⟩
    · rw [ite_eq_right h0] at hsent
      by_cases h3 : v = 3
      · subst h3; rw [ite_eq_left rfl] at hsent; injection hsent with hts
        refine ⟨if p = 1 ∨ p = 0 then 12 + δ / 2 else 14 + δ / 4,
          (by dsimp only [alg1Trace]; rw [ite_eq_right (by omega), ite_eq_left rfl]), ?_, ?_⟩
        · by_cases hp1 : p = 1
          · rw [ite_eq_left hp1] at hts; rw [ite_eq_left (Or.inl hp1)]; linarith
          · by_cases hp0 : p = 0
            · rw [ite_eq_right hp1, ite_eq_left hp0] at hts; rw [ite_eq_left (Or.inr hp0)]; linarith
            · rw [ite_eq_right hp1, ite_eq_right hp0] at hts; rw [ite_eq_right (by tauto)]; linarith
        · change (if p = 1 ∨ p = 0 then 12 + δ / 2 else 14 + δ / 4) ≤ max 12 ts + δ
          by_cases hp1 : p = 1
          · rw [ite_eq_left hp1] at hts; rw [ite_eq_left (Or.inl hp1)]; linarith
          · by_cases hp0 : p = 0
            · rw [ite_eq_right hp1, ite_eq_left hp0] at hts; rw [ite_eq_left (Or.inr hp0)]; linarith
            · rw [ite_eq_right hp1, ite_eq_right hp0] at hts; rw [ite_eq_right (by tauto)]; linarith
      · rw [ite_eq_right h3] at hsent
        by_cases h6 : v = 6
        · subst h6; rw [ite_eq_left rfl] at hsent; injection hsent with hts
          refine ⟨if p = 1 then 12 + δ / 4 else if p = 0 then 14 + δ / 4 else 14 + 3 * δ / 4,
            (by dsimp only [alg1Trace]
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]),
            by split_ifs at hts ⊢ <;> linarith,
            by change _ ≤ max 12 ts + δ; split_ifs at hts ⊢ <;> linarith⟩
        · rw [ite_eq_right h6] at hsent
          by_cases h7 : 7 ≤ v ∧ params4.IsInitial v
          · rw [ite_eq_left h7] at hsent; injection hsent with hts
            refine ⟨14 + ((v - 6 : ℕ) : ℝ) * δ + δ / 4, ?_, by linarith,
              by change _ ≤ max 12 ts + δ; linarith⟩
            dsimp only [alg1Trace]
            rw [ite_eq_right h0, ite_eq_right h3, ite_eq_right h6, ite_eq_left h7]
          · rw [ite_eq_right h7] at hsent; cases hsent
  hviewMsg_auth := fun p v trv _ _ hrecv => by
    change (if v = 0 then some (12 + δ / 2)
      else if v = 3 then some (if p = 1 ∨ p = 0 then 12 + δ / 2 else 14 + δ / 4)
      else if v = 6 then some (if p = 1 then 12 + δ / 4
        else if p = 0 then 14 + δ / 4 else 14 + 3 * δ / 4)
      else if 7 ≤ v ∧ params4.IsInitial v then some (14 + ((v - 6 : ℕ) : ℝ) * δ + δ / 4)
      else none) = some trv at hrecv
    by_cases h0 : v = 0
    · subst h0; rw [ite_eq_left rfl] at hrecv; injection hrecv with htrv
      refine ⟨if p = 1 then 0 else if p = 0 then 2 else 8,
        (by dsimp only [alg1Trace]; rw [ite_eq_left rfl]),
        by split_ifs <;> linarith⟩
    · rw [ite_eq_right h0] at hrecv
      by_cases h3 : v = 3
      · subst h3; rw [ite_eq_left rfl] at hrecv; injection hrecv with htrv
        refine ⟨if p = 1 then 6 else if p = 0 then 8 else 14,
          (by dsimp only [alg1Trace]; rw [ite_eq_right (by omega), ite_eq_left rfl]), ?_⟩
        by_cases hp1 : p = 1
        · rw [ite_eq_left (Or.inl hp1)] at htrv; rw [ite_eq_left hp1]; linarith
        · by_cases hp0 : p = 0
          · rw [ite_eq_left (Or.inr hp0)] at htrv; rw [ite_eq_right hp1, ite_eq_left hp0]; linarith
          · rw [ite_eq_right (by tauto)] at htrv; rw [ite_eq_right hp1, ite_eq_right hp0]; linarith
      · rw [ite_eq_right h3] at hrecv
        by_cases h6 : v = 6
        · subst h6; rw [ite_eq_left rfl] at hrecv; injection hrecv with htrv
          refine ⟨if p = 1 then 12 else if p = 0 then 14 else 14 + δ / 2,
            (by dsimp only [alg1Trace]
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]),
            by split_ifs at htrv ⊢ <;> linarith⟩
        · rw [ite_eq_right h6] at hrecv
          by_cases h7 : 7 ≤ v ∧ params4.IsInitial v
          · rw [ite_eq_left h7] at hrecv; injection hrecv with htrv
            refine ⟨14 + ((v - 6 : ℕ) : ℝ) * δ, ?_, by linarith⟩
            dsimp only [alg1Trace]
            rw [ite_eq_right h0, ite_eq_right h3, ite_eq_right h6, ite_eq_left h7]
          · rw [ite_eq_right h7] at hrecv; cases hrecv
  hvc_form_alg1 := fun v S τ hv _ hSc hS => by
    rw [params4_t] at hSc
    by_cases h0 : v = 0
    · subst h0
      obtain ⟨q, hqS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨trv, hrecv, _, hguard⟩ := hS q hqS
      dsimp only [alg1Trace] at hrecv
      rw [ite_eq_left rfl] at hrecv; injection hrecv with htrv
      have hlead0 : params4.lead 0 = 0 := by
        ext; rw [params4.lead_val]; change 0 / 3 % 4 = (0 : Fin params4.n).val; decide
      rw [hlead0, ← htrv] at hguard
      have hv3 := alg1Trace_view_before_14h hδ0 0 (v := 3) (τ := 12 + δ / 2)
        ((params4_isInitial_iff 3).mpr (dvd_refl 3)) (by linarith)
        (by rw [params4_viewClock]; unfold alg1InitClock
            rw [ite_eq_right (by decide), ite_eq_left rfl]; norm_num; linarith)
        (by rw [params4_viewClock]; unfold alg1InitClock
            rw [ite_eq_right (by decide), ite_eq_left rfl]; norm_num; linarith)
      have := hguard 3 hv3
      omega
    · by_cases h3 : v = 3
      · subst h3
        obtain ⟨q, hqS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        obtain ⟨trv, hrecv, _, hguard⟩ := hS q hqS
        dsimp only [alg1Trace] at hrecv
        rw [ite_eq_right (by omega), ite_eq_left rfl] at hrecv; injection hrecv with htrv
        have hlead3 : params4.lead 3 = 1 := by
          ext; rw [params4.lead_val]; change 3 / 3 % 4 = (1 : Fin params4.n).val; decide
        rw [hlead3] at hguard
        have htrv_ge : 12 ≤ trv := by split_ifs at htrv <;> linarith
        have hclk1 : params4.viewClock 6 ≤ (alg1Trace δ hδ0).clock 1 trv := by
          have := (alg1Trace δ hδ0).initClock_add_le_clock 1 trv
          rw [a1_init] at this; unfold alg1InitClock at this; rw [ite_eq_left rfl] at this
          rw [params4_viewClock]; norm_num at *; linarith
        obtain ⟨w, hw, hw6⟩ := (alg1Trace δ hδ0).le_view_of_isInitial_clock_le
          (by rw [params4_isInitial_iff]; norm_num) hclk1
        have := hguard w hw
        omega
      · by_cases h6 : v = 6
        · subst h6
          have hex : ∃ q ∈ S, q ≠ 1 := by
            by_contra hall; push Not at hall
            have hsub : S ⊆ ({1} : Finset (Fin params4.n)) := fun q hq =>
              Finset.mem_singleton.mpr (hall q hq)
            have := Finset.card_le_card hsub; simp at this; omega
          obtain ⟨q, hqS, hqne1⟩ := hex
          obtain ⟨trv, hrecv, htrv_le, _⟩ := hS q hqS
          dsimp only [alg1Trace] at hrecv
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
            ite_eq_right hqne1] at hrecv
          injection hrecv with htrv
          refine ⟨14 + δ / 4, (by dsimp only [alg1Trace]; rw [ite_eq_left rfl]), ?_⟩
          split_ifs at htrv <;> linarith
        · have hv7 : 7 ≤ v := by
            rw [params4_isInitial_iff] at hv; rcases hv with ⟨m, rfl⟩; omega
          obtain ⟨q, hqS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          obtain ⟨trv, hrecv, htrv_le, _⟩ := hS q hqS
          dsimp only [alg1Trace] at hrecv
          rw [ite_eq_right h0, ite_eq_right h3, ite_eq_right h6, ite_eq_left ⟨hv7, hv⟩] at hrecv
          injection hrecv with htrv
          refine ⟨14 + ((v - 6 : ℕ) : ℝ) * δ + δ / 4, ?_, by linarith⟩
          dsimp only [alg1Trace]
          rw [ite_eq_right h6, ite_eq_left ⟨hv7, hv⟩]
  hvc_broadcast := fun v ts _ hvc => by
    change (if v = 6 then some (14 + δ / 4)
      else if 7 ≤ v ∧ params4.IsInitial v then some (14 + ((v - 6 : ℕ) : ℝ) * δ + δ / 4)
      else none) = some ts at hvc
    by_cases h6 : v = 6
    · subst h6; rw [ite_eq_left rfl] at hvc; injection hvc with hts
      refine ⟨⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q hq => ?_⟩,
        fun q _ => ⟨14 + δ / 2,
          (by dsimp only [alg1Trace]; rw [ite_eq_left rfl]), ?_⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · refine ⟨14 + δ / 4, ?_, by linarith⟩
          dsimp only [alg1Trace]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
            ite_eq_right (by decide), ite_eq_left rfl]
        · refine ⟨12 + δ / 4, ?_, by linarith⟩
          dsimp only [alg1Trace]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl]
      · change 14 + δ / 2 ≤ max 12 ts + δ
        have := le_max_right (12 : ℝ) ts; linarith
    · rw [ite_eq_right h6] at hvc
      by_cases h7 : 7 ≤ v ∧ params4.IsInitial v
      · rw [ite_eq_left h7] at hvc; injection hvc with hts
        have hne0 : v ≠ 0 := by omega
        have hne3 : v ≠ 3 := by omega
        refine ⟨⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q _ =>
          ⟨14 + ((v - 6 : ℕ) : ℝ) * δ + δ / 4, ?_, by linarith⟩⟩,
          fun q _ => ⟨14 + ((v - 6 : ℕ) : ℝ) * δ + δ / 2, ?_, ?_⟩⟩
        · change (if v = 0 then _ else if v = 3 then _ else if v = 6 then _
            else if 7 ≤ v ∧ params4.IsInitial v then some _ else none) = _
          rw [ite_eq_right hne0, ite_eq_right hne3, ite_eq_right h6, ite_eq_left h7]
        · change (if v = 6 then _ else if 7 ≤ v ∧ params4.IsInitial v then some _ else none) = _
          rw [ite_eq_right h6, ite_eq_left h7]
        · change 14 + ((v - 6 : ℕ) : ℝ) * δ + δ / 2 ≤ max 12 ts + δ
          have := le_max_right (12 : ℝ) ts; linarith
      · rw [ite_eq_right h7] at hvc; cases hvc
  hvc_unforgeable := fun p v r _ hvc => by
    rcases a1_vcRecv_cases hvc with ⟨rfl, rfl⟩ | ⟨hv7, hv, rfl⟩
    · refine ⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q hq _ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hinit6 : params4.IsInitial 6 := by rw [params4_isInitial_iff]; norm_num
      rcases hq with rfl | rfl
      · exact ⟨14, by norm_num, by linarith,
          alg1Trace_view_before_14h hδ0 0 hinit6 (by linarith)
            (by rw [params4_viewClock]; unfold alg1InitClock
                rw [ite_eq_right (by decide), ite_eq_left rfl]; norm_num)
            (by rw [params4_viewClock]; unfold alg1InitClock
                rw [ite_eq_right (by decide), ite_eq_left rfl]; norm_num)⟩
      · exact ⟨12, by norm_num, by linarith,
          alg1Trace_view_before_14h hδ0 1 hinit6 (by linarith)
            (by rw [params4_viewClock]; unfold alg1InitClock; rw [ite_eq_left rfl]; norm_num)
            (by rw [params4_viewClock]; unfold alg1InitClock; rw [ite_eq_left rfl]; norm_num)⟩
    · have hne6 : v ≠ 6 := by omega
      have hsub : ((v - 6 : ℕ) : ℝ) + 1 = ((v - 5 : ℕ) : ℝ) := by
        exact_mod_cast (show v - 6 + 1 = v - 5 by omega)
      refine ⟨({0, 1} : Finset (Fin params4.n)), by rw [params4_t]; decide, fun q _ _ =>
        ⟨14 + ((v - 6 : ℕ) : ℝ) * δ, by positivity, by linarith,
          alg1Trace_view_ge6 hδ0 hδ1 q (by omega) (by rw [ite_eq_right hne6]) (by nlinarith)⟩⟩
  hqc_unforgeable := fun p v r _ hqc => by
    obtain ⟨hv6, rfl⟩ := a1_qcRecv_cases hqc
    have hsub : ((v - 6 : ℕ) : ℝ) + 1 = ((v - 5 : ℕ) : ℝ) := by
      exact_mod_cast (show v - 6 + 1 = v - 5 by omega)
    refine ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
      fun q _ _ => ⟨14 + ((v - 6 : ℕ) : ℝ) * δ + δ / 2, by positivity, by nlinarith,
        alg1Trace_view_ge6 hδ0 hδ1 q hv6
          (by by_cases h6 : v = 6
              · subst h6; rw [ite_eq_left rfl]; simp
              · rw [ite_eq_right h6]; linarith)
          (by nlinarith)⟩⟩
  hqc_honest_origin := fun p v r _ _ hqc => by
    obtain ⟨hv6, rfl⟩ := a1_qcRecv_cases hqc
    have hsub : ((v - 6 : ℕ) : ℝ) + 1 = ((v - 5 : ℕ) : ℝ) := by
      exact_mod_cast (show v - 6 + 1 = v - 5 by omega)
    refine ⟨14 + ((v - 6 : ℕ) : ℝ) * δ + 3 * δ / 4, ?_, by nlinarith⟩
    change (if v < 6 then none else some _) = _; rw [ite_eq_right (by omega)]
  hqc_prod_valid := fun v tp _ hprod => by
    change (if v < 6 then none
      else some (14 + ((v - 6 : ℕ) : ℝ) * δ + 3 * δ / 4)) = some tp at hprod
    by_cases hlt6 : v < 6
    · rw [ite_eq_left hlt6] at hprod; cases hprod
    · rw [ite_eq_right hlt6] at hprod; injection hprod with htp
      have hv6 : 6 ≤ v := by omega
      have hsub : ((v - 6 : ℕ) : ℝ) + 1 = ((v - 5 : ℕ) : ℝ) := by
        exact_mod_cast (show v - 6 + 1 = v - 5 by omega)
      refine ⟨⟨Finset.univ,
        by rw [Finset.card_univ, Fintype.card_fin, params4_n, params4_t]; omega,
        fun q _ _ => ⟨14 + ((v - 6 : ℕ) : ℝ) * δ + δ / 2, by positivity, by linarith,
          alg1Trace_view_ge6 hδ0 hδ1 q hv6
            (by by_cases h6 : v = 6
                · subst h6; rw [ite_eq_left rfl]; simp
                · rw [ite_eq_right h6]; linarith)
            (by nlinarith)⟩⟩,
        fun q _ => ⟨14 + ((v - 5 : ℕ) : ℝ) * δ,
          by change (if v < 6 then none else some _) = _; rw [ite_eq_right hlt6],
          by nlinarith, ?_⟩⟩
      change 14 + ((v - 5 : ℕ) : ℝ) * δ ≤ max 12 tp + δ
      have := le_max_right (12 : ℝ) tp; nlinarith
  hview_completion := fun v τ Q _ hτ_gst hQc _ hstay => by
    have hτ12 : 12 ≤ τ := hτ_gst
    have hQ3 : 3 ≤ Q.card := by
      change 4 - params4.t ≤ Q.card at hQc; rw [params4_t] at hQc; omega
    by_cases hlt6 : v < 6
    · exfalso
      rcases fin4_card_ge_three_mem_zero_and_two_or_one hQ3 with h1Q | ⟨h0Q, h2Q⟩
      · have hv1 := hstay 1 h1Q τ (le_refl _)
          (by rw [params4_x]; change τ < τ + 2 * δ; linarith)
          (fun r hr => by obtain ⟨hv6, _⟩ := a1_qcRecv_cases hr; omega)
        have hclk1 : params4.viewClock 6 ≤ (alg1Trace δ hδ0).clock 1 τ := by
          have := (alg1Trace δ hδ0).initClock_add_le_clock 1 τ
          rw [a1_init] at this; unfold alg1InitClock at this; rw [ite_eq_left rfl] at this
          rw [params4_viewClock]; norm_num at *; linarith
        obtain ⟨w, hw, hw6⟩ := (alg1Trace δ hδ0).le_view_of_isInitial_clock_le
          (by rw [params4_isInitial_iff]; norm_num) hclk1
        rw [hv1] at hw; injection hw with hweq; omega
      · have hv0 := hstay 0 h0Q τ (le_refl _)
          (by rw [params4_x]; change τ < τ + 2 * δ; linarith)
          (fun r hr => by obtain ⟨hv6, _⟩ := a1_qcRecv_cases hr; omega)
        have hv2 := hstay 2 h2Q τ (le_refl _)
          (by rw [params4_x]; change τ < τ + 2 * δ; linarith)
          (fun r hr => by obtain ⟨hv6, _⟩ := a1_qcRecv_cases hr; omega)
        by_cases h14 : τ < 14
        · have hclk0 : params4.viewClock 3 ≤ (alg1Trace δ hδ0).clock 0 τ := by
            have := (alg1Trace δ hδ0).initClock_add_le_clock 0 τ
            rw [a1_init] at this; unfold alg1InitClock at this
            rw [ite_eq_right (by decide), ite_eq_left rfl] at this
            rw [params4_viewClock]; norm_num at *; linarith
          obtain ⟨w0, hw0, hw0_ge⟩ := (alg1Trace δ hδ0).le_view_of_isInitial_clock_le
            ((params4_isInitial_iff 3).mpr (dvd_refl 3)) hclk0
          rw [hv0] at hw0; injection hw0 with h0eq
          have hclk2 := (alg1Trace δ hδ0).view_eq_some_clock_ge hv2
          rw [alg1Trace_clock_before_14h hδ0 2 (by linarith), params4_viewClock] at hclk2
          unfold alg1InitClock at hclk2
          rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hclk2
          have hv3_r : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 3 ≤ v by omega)
          linarith
        · push Not at h14
          have hclk0 : params4.viewClock 6 ≤ (alg1Trace δ hδ0).clock 0 τ := by
            have := (alg1Trace δ hδ0).initClock_add_le_clock 0 τ
            rw [a1_init] at this; unfold alg1InitClock at this
            rw [ite_eq_right (by decide), ite_eq_left rfl] at this
            rw [params4_viewClock]; norm_num at *; linarith
          obtain ⟨w0, hw0, hw0_ge⟩ := (alg1Trace δ hδ0).le_view_of_isInitial_clock_le
            (by rw [params4_isInitial_iff]; norm_num) hclk0
          rw [hv0] at hw0; injection hw0 with h0eq; omega
    · have hv6 : 6 ≤ v := by omega
      have hsub : ((v - 6 : ℕ) : ℝ) + 1 = ((v - 5 : ℕ) : ℝ) := by
        exact_mod_cast (show v - 6 + 1 = v - 5 by omega)
      have hbound : 14 + ((v - 5 : ℕ) : ℝ) * δ ≤ τ + params4.x * (alg1Trace δ hδ0).δ := by
        by_cases hle : 14 + ((v - 5 : ℕ) : ℝ) * δ ≤ τ
        · rw [params4_x]; change 14 + ((v - 5 : ℕ) : ℝ) * δ ≤ τ + 2 * δ; linarith
        · push Not at hle
          obtain ⟨q, hqQ, hq2⟩ := fin4_card_ge_three_exists_ge_two hQ3
          have hvq := hstay q hqQ τ (le_refl _)
            (by rw [params4_x]; change τ < τ + 2 * δ; linarith)
            (fun r hr => by obtain ⟨_, rfl⟩ := a1_qcRecv_cases hr; linarith)
          have hclk := (alg1Trace δ hδ0).view_eq_some_clock_ge hvq
          by_cases h6 : v = 6
          · subst h6
            have hlo : 14 + δ / 2 ≤ τ := by
              by_contra hlt; push Not at hlt
              rw [alg1Trace_clock_before_14h hδ0 q hlt, params4_viewClock] at hclk
              have hne1 : q ≠ 1 := fun h => by
                subst h
                have hval : (1 : Fin params4.n).val = 1 := by decide
                omega
              have hne0 : q ≠ 0 := fun h => by
                subst h
                have hval : (0 : Fin params4.n).val = 0 := by decide
                omega
              unfold alg1InitClock at hclk
              rw [ite_eq_right hne1, ite_eq_right hne0] at hclk; norm_num at hclk; linarith
            rw [params4_x]; change 14 + ((6 - 5 : ℕ) : ℝ) * δ ≤ τ + 2 * δ; norm_num; linarith
          · have hlo : 14 + ((v - 6 : ℕ) : ℝ) * δ ≤ τ := by
              by_contra hlt; push Not at hlt
              have hlt' := alg1Trace_clock_lt_ge7 hδ0 hδ1 q (Or.inr ⟨by omega, hq2⟩) hlt
              linarith
            rw [params4_x]; change 14 + ((v - 5 : ℕ) : ℝ) * δ ≤ τ + 2 * δ; nlinarith
      refine ⟨14 + ((v - 6 : ℕ) : ℝ) * δ + 3 * δ / 4,
        by change (if v < 6 then none else some _) = _; rw [ite_eq_right hlt6],
        by nlinarith, fun q _ => ⟨14 + ((v - 5 : ℕ) : ℝ) * δ,
          by change (if v < 6 then none else some _) = _; rw [ite_eq_right hlt6], hbound⟩⟩

/-- **Counterexample 4 (Algorithm 1's `v' ≥ v` guard breaks `O(δ)` responsiveness,
`main.tex` L393)**: For EVERY `0 < δ ≤ Δ = 1`, there exists a valid `f = 0`
`Alg1GuardedExecution params4` with `Γ ≤ GST` (so all processors are active well before `GST`)
that produces post-GST QCs (starting at view `6`), yet NO QC is produced before
`GST + Γ = GST + 2 * Δ`. -/
theorem counterexample_alg1_view_guard_latency {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ params4.Δ) :
    ∃ E : Alg1GuardedExecution params4,
      E.toRawTrace.actualFaults = 0 ∧
      E.δ = δ ∧
      params4.Γ ≤ E.gst ∧
      E.qcProd 6 = some (E.gst + 2 + 3 * δ / 4) ∧
      ∀ v tp, E.qcProd v = some tp → E.gst + params4.Γ ≤ tp := by
  have hδ1' : δ ≤ 1 := by rwa [params4_Δ] at hδ1
  refine ⟨alg1Execution δ hδ0 hδ1', ?_, by rfl, ?_, ?_, fun v tp hprod => ?_⟩
  · rw [(alg1Execution δ hδ0 hδ1').toRawTrace.actualFaults_eq]
    change (∅ : Finset (Fin params4.n)).card = 0; rfl
  · rw [params4_Γ]; change (2 : ℝ) ≤ 12; norm_num
  · change (if (6 : ℕ) < 6 then none else some (14 + ((6 - 6 : ℕ) : ℝ) * δ + 3 * δ / 4)) =
      some (12 + 2 + 3 * δ / 4)
    rw [ite_eq_right (lt_irrefl _)]; congr 1; simp; ring
  · change (if v < 6 then none
      else some (14 + ((v - 6 : ℕ) : ℝ) * δ + 3 * δ / 4)) = some tp at hprod
    rw [params4_Γ]; change 12 + 2 ≤ tp
    by_cases hlt6 : v < 6
    · rw [ite_eq_left hlt6] at hprod; cases hprod
    · rw [ite_eq_right hlt6] at hprod; injection hprod with htp
      have : 0 ≤ ((v - 6 : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hδ0)
      linarith

end Papers.arxiv_2301_09881
