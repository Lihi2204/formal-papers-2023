module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Zsolt Fazekas, Shinnosuke Seki,
   "Freezing 1-Tag Systems with States", arXiv:2309.02753, https://arxiv.org/abs/2309.02753,
   DOI: https://doi.org/10.4204/EPTCS.386.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02753.DPDANorm
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Binary-Push DPDA Traces and Excursion Pumping

This module develops stack-height geometry, discrete intermediate-value and hit-time lemmas,
push/pop iteration primitives, and the excursion pumping lemma for binary-push deterministic
pushdown automata (`Cslib.Automata.DPDA`). These results form the core combinatorial engine
underlying our unconditional proof of Yu's DCFL pumping lemma (`DCFLPumping.lean`).

## Main definitions

* `RunTrace`: indexed trace of a finite `dpdaRun` computation.
* `mkRunTrace`: construct a `RunTrace` from `dpdaRun M T c₀ = some cT`.
* `excBound`: recursive length bound for height-bounded excursions without horizontal repeats.
* `IsExcPump`: existence of a bounded pumpable sub-excursion inside an interval `[a, b]`.

## Main results

* `excursion_pump_of_large`: every excursion reading more than `excBound P P₂` input symbols
  contains a pumpable sub-excursion of length at most `excBound P (P₂ + 1)`.

## References

* S. Yu, *A pumping lemma for deterministic context-free languages*, Information Processing Letters
  31 (1989), 47–51.
* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

open Cslib.Automata

/-! ### Binary-push trace abstraction and stack-height geometry -/

/-- A step of a binary-push DPDA changes stack height by at most `1`, and every height increase
replaces the top symbol `γ` by exactly two symbols `γ_top :: γ_bot` above the unchanged tail. -/
theorem binPush_step_height {Q α Γ : Type*} {M : DPDA Q α Γ}
    (hbin : ∀ s g opt mv, M.transition s g opt = some mv → mv.replacement.length ≤ 2)
    {c₁ c₂ : DPDA.Config Q α Γ} (h : M.step? c₁ = some c₂) :
    c₁.stack.length ≤ c₂.stack.length + 1 ∧
    c₂.stack.length ≤ c₁.stack.length + 1 ∧
    (c₂.stack.length = c₁.stack.length + 1 →
      ∃ γ γ_top γ_bot tail, c₁.stack = γ :: tail ∧ c₂.stack = γ_top :: γ_bot :: tail) := by
  rcases c₁ with ⟨q, inp, stk⟩
  cases stk with
  | nil => simp [DPDA.step?] at h
  | cons γ tail =>
    have hmv : ∃ mv : DPDA.Move Q Γ, mv.replacement.length ≤ 2 ∧
        c₂.stack = mv.replacement ++ tail := by
      simp only [DPDA.step?] at h
      cases he : M.transition q γ none with
      | some mv =>
        simp only [he, Option.some.injEq] at h
        subst h
        exact ⟨mv, hbin q γ none mv he, rfl⟩
      | none =>
        rw [he] at h
        cases inp with
        | nil => simp at h
        | cons a rest =>
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨mv, hm, rfl⟩
          exact ⟨mv, hbin q γ (some a) mv hm, rfl⟩
    obtain ⟨mv, hle, hstk⟩ := hmv
    rw [hstk, List.length_append, List.length_cons]
    refine ⟨by omega, by omega, fun hgrow => ?_⟩
    have hr2 : mv.replacement.length = 2 := by omega
    cases hr : mv.replacement with
    | nil => simp [hr] at hr2
    | cons g₁ r₁ =>
      cases r₁ with
      | nil => simp [hr] at hr2
      | cons g₂ r₂ =>
        cases r₂ with
        | nil =>
          exact ⟨γ, g₁, g₂, tail, rfl, rfl⟩
        | cons _ _ => simp [hr] at hr2

/-- An indexed finite computation trace of a `DPDA`. -/
structure RunTrace {Q α Γ : Type*} (M : DPDA Q α Γ) where
  /-- Number of steps in the trace. -/
  len : ℕ
  /-- Configuration at time `t` (meaningful for `t ≤ len`). -/
  cfg : ℕ → DPDA.Config Q α Γ
  /-- Each consecutive pair `t < len` is a valid `M.step?`. -/
  step_at : ∀ t < len, M.step? (cfg t) = some (cfg (t + 1))

/-- Construct a `RunTrace` from a terminating `dpdaRun`. -/
def mkRunTrace {Q α Γ : Type*} {M : DPDA Q α Γ} {T : ℕ} {c₀ cT : DPDA.Config Q α Γ}
    (h : dpdaRun M T c₀ = some cT) : RunTrace M where
  len := T
  cfg t := (dpdaRun M (min t T) c₀).getD cT
  step_at t ht := by
    obtain ⟨e, he, _⟩ := dpdaRun_le_isSome h (Nat.le_of_lt ht)
    obtain ⟨e', he', _⟩ := dpdaRun_le_isSome h (Nat.succ_le_of_lt ht)
    have hmin1 : min t T = t := Nat.min_eq_left (Nat.le_of_lt ht)
    have hmin2 : min (t + 1) T = t + 1 := Nat.min_eq_left (Nat.succ_le_of_lt ht)
    rw [hmin1, hmin2, he, he', Option.getD_some, Option.getD_some]
    rw [dpdaRun_succ', he, Option.bind_some] at he'
    exact he'

theorem mkRunTrace_len {Q α Γ : Type*} {M : DPDA Q α Γ} {T : ℕ} {c₀ cT : DPDA.Config Q α Γ}
    (h : dpdaRun M T c₀ = some cT) : (mkRunTrace h).len = T := by rfl

theorem mkRunTrace_cfg_eq {Q α Γ : Type*} {M : DPDA Q α Γ} {T : ℕ}
    {c₀ cT : DPDA.Config Q α Γ} (h : dpdaRun M T c₀ = some cT) {t : ℕ} (ht : t ≤ T) :
    dpdaRun M t c₀ = some ((mkRunTrace h).cfg t) := by
  obtain ⟨e, he, _⟩ := dpdaRun_le_isSome h ht
  simp [mkRunTrace, Nat.min_eq_left ht, he]

/-- Stack height of `tr` at time `t`. -/
def RunTrace.ht {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M) (t : ℕ) : ℕ :=
  (tr.cfg t).stack.length

theorem RunTrace.ht_eq {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M) (t : ℕ) :
    tr.ht t = (tr.cfg t).stack.length := by rfl

/-- Input segment consumed by `tr` between times `a` and `b`. -/
def RunTrace.seg {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M) (a b : ℕ) : List α :=
  (tr.cfg a).input.take ((tr.cfg a).input.length - (tr.cfg b).input.length)

theorem RunTrace.seg_self {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M) (t : ℕ) :
    tr.seg t t = [] := by
  simp [RunTrace.seg]

theorem RunTrace.run_sub {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ tr.len) :
    dpdaRun M (b - a) (tr.cfg a) = some (tr.cfg b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  simp only [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp [dpdaRun_zero]
  | succ d ih =>
    have h1 : a + (d + 1) = (a + d) + 1 := (Nat.add_assoc a d 1).symm
    rw [h1, dpdaRun_succ', ih (by omega), Option.bind_some, tr.step_at (a + d) (by omega)]

theorem RunTrace.seg_append_input {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ tr.len) :
    tr.seg a b ++ (tr.cfg b).input = (tr.cfg a).input := by
  obtain ⟨u, hu, _⟩ := dpdaRun_input_suffix (tr.run_sub hab hb)
  have hlen : (tr.cfg a).input.length - (tr.cfg b).input.length = u.length := by
    rw [hu, List.length_append]; omega
  rw [RunTrace.seg, hlen, hu, List.take_left]

theorem RunTrace.seg_length {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ tr.len) :
    (tr.seg a b).length = (tr.cfg a).input.length - (tr.cfg b).input.length := by
  have h := congrArg List.length (tr.seg_append_input hab hb)
  rw [List.length_append] at h
  omega

theorem RunTrace.seg_append {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ tr.len) :
    tr.seg a b ++ tr.seg b c = tr.seg a c := by
  exact List.append_cancel_right (by
    rw [List.append_assoc, tr.seg_append_input hbc hc,
      tr.seg_append_input hab (le_trans hbc hc),
      tr.seg_append_input (le_trans hab hbc) hc])

theorem RunTrace.seg_step_le {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M)
    {t : ℕ} (ht : t < tr.len) :
    (tr.seg t (t + 1)).length ≤ 1 := by
  rw [tr.seg_length (by omega : t ≤ t + 1) (by omega : t + 1 ≤ tr.len)]
  rcases dpdaStep_input_suffix (tr.step_at t ht) with heq | ⟨a, ha⟩
  · rw [heq]; omega
  · rw [ha, List.length_cons]; omega

theorem RunTrace.run_above_bot {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ tr.len) {top bot : List Γ}
    (hstk : (tr.cfg a).stack = top ++ bot)
    (hdeep : ∀ t, a ≤ t → t < b → bot.length < tr.ht t) :
    ∃ top' : List Γ, (tr.cfg b).stack = top' ++ bot ∧
      dpdaRun M (b - a) ⟨(tr.cfg a).state, tr.seg a b, top⟩ =
        some ⟨(tr.cfg b).state, [], top'⟩ := by
  have hrun : dpdaRun M (b - a) ⟨(tr.cfg a).state, tr.seg a b ++ (tr.cfg b).input, top ++ bot⟩ =
      some ⟨(tr.cfg b).state, (tr.cfg b).input, (tr.cfg b).stack⟩ := by
    rw [tr.seg_append_input hab hb, ← hstk]
    exact tr.run_sub hab hb
  exact dpdaRun_drop_suffix hrun fun j hj c hc => by
    have heq : dpdaRun M j (tr.cfg a) = some (tr.cfg (a + j)) := by
      simpa using tr.run_sub (Nat.le_add_right a j) (by omega)
    rw [tr.seg_append_input hab hb, ← hstk] at hc
    have hceq : c = tr.cfg (a + j) := Option.some.inj (hc.symm.trans heq)
    subst hceq
    exact hdeep (a + j) (Nat.le_add_right a j) (by omega)

/-! ### Discrete intermediate-value, first-hit, and last-hit lemmas -/

theorem RunTrace.exists_hit_up {Q α Γ : Type*} {M : DPDA Q α Γ}
    (hbin : ∀ s g opt mv, M.transition s g opt = some mv → mv.replacement.length ≤ 2)
    (tr : RunTrace M) {a b d : ℕ} (hab : a ≤ b) (hb : b ≤ tr.len)
    (h1 : tr.ht a ≤ d) (h2 : d ≤ tr.ht b) :
    ∃ u, a ≤ u ∧ u ≤ b ∧ tr.ht u = d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero =>
    simp only [Nat.add_zero] at h2 ⊢
    exact ⟨a, le_rfl, le_rfl, by omega⟩
  | succ k ih =>
    by_cases hle : d ≤ tr.ht (a + k)
    · obtain ⟨u, hu1, hu2, hud⟩ := ih (by omega) hle
      exact ⟨u, hu1, by omega, hud⟩
    · have hstep := binPush_step_height hbin (tr.step_at (a + k) (by omega))
      have hgt : tr.ht (a + k) < d := Nat.lt_of_not_ge hle
      have hle2 : tr.ht (a + k + 1) ≤ tr.ht (a + k) + 1 := hstep.2.1
      have hassoc : a + (k + 1) = a + k + 1 := (Nat.add_assoc a k 1).symm
      rw [hassoc] at h2 ⊢
      exact ⟨a + k + 1, by omega, le_rfl, by omega⟩

theorem RunTrace.exists_hit_down {Q α Γ : Type*} {M : DPDA Q α Γ}
    (hbin : ∀ s g opt mv, M.transition s g opt = some mv → mv.replacement.length ≤ 2)
    (tr : RunTrace M) {a b d : ℕ} (hab : a ≤ b) (hb : b ≤ tr.len)
    (h1 : tr.ht b ≤ d) (h2 : d ≤ tr.ht a) :
    ∃ v, a ≤ v ∧ v ≤ b ∧ tr.ht v = d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero =>
    simp only [Nat.add_zero] at h1 ⊢
    exact ⟨a, le_rfl, le_rfl, by omega⟩
  | succ k ih =>
    by_cases hle : tr.ht (a + k) ≤ d
    · obtain ⟨v, hv1, hv2, hvd⟩ := ih (by omega) hle
      exact ⟨v, hv1, by omega, hvd⟩
    · have hstep := binPush_step_height hbin (tr.step_at (a + k) (by omega))
      have hgt : d < tr.ht (a + k) := Nat.lt_of_not_ge hle
      have hle1 : tr.ht (a + k) ≤ tr.ht (a + k + 1) + 1 := hstep.1
      have hassoc : a + (k + 1) = a + k + 1 := (Nat.add_assoc a k 1).symm
      rw [hassoc] at h1 ⊢
      exact ⟨a + k + 1, by omega, le_rfl, by omega⟩

theorem RunTrace.exists_last_hit {Q α Γ : Type*} {M : DPDA Q α Γ}
    (hbin : ∀ s g opt mv, M.transition s g opt = some mv → mv.replacement.length ≤ 2)
    (tr : RunTrace M) {a b d : ℕ} (hab : a ≤ b) (hb : b ≤ tr.len)
    (h1 : tr.ht a ≤ d) (h2 : d ≤ tr.ht b) :
    ∃ u, a ≤ u ∧ u ≤ b ∧ tr.ht u = d ∧ ∀ t, u < t → t ≤ b → d < tr.ht t := by
  obtain ⟨u₀, hu₀a, hu₀b, hu₀d⟩ := tr.exists_hit_up hbin hab hb h1 h2
  let S := (Finset.Icc a b).filter (fun t => tr.ht t = d)
  have hne : S.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu₀a, hu₀b⟩, hu₀d⟩⟩
  let u := S.max' hne
  have hu_mem := Finset.mem_filter.mp (Finset.max'_mem S hne)
  have hua : a ≤ u := (Finset.mem_Icc.mp hu_mem.1).1
  have hub : u ≤ b := (Finset.mem_Icc.mp hu_mem.1).2
  have hud : tr.ht u = d := hu_mem.2
  refine ⟨u, hua, hub, hud, fun t htu htb => ?_⟩
  by_contra hle
  have hle' : tr.ht t ≤ d := Nat.le_of_not_lt hle
  obtain ⟨w, hwt, hwb, hwd⟩ := tr.exists_hit_up hbin htb hb hle' h2
  have hw_mem : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hwb⟩, hwd⟩
  have hw_le : w ≤ u := Finset.le_max' S w hw_mem
  omega

theorem RunTrace.exists_first_hit {Q α Γ : Type*} {M : DPDA Q α Γ}
    (hbin : ∀ s g opt mv, M.transition s g opt = some mv → mv.replacement.length ≤ 2)
    (tr : RunTrace M) {a b d : ℕ} (hab : a ≤ b) (hb : b ≤ tr.len)
    (h1 : tr.ht b ≤ d) (h2 : d ≤ tr.ht a) :
    ∃ v, a ≤ v ∧ v ≤ b ∧ tr.ht v = d ∧ ∀ t, a ≤ t → t < v → d < tr.ht t := by
  obtain ⟨v₀, hv₀a, hv₀b, hv₀d⟩ := tr.exists_hit_down hbin hab hb h1 h2
  let S := (Finset.Icc a b).filter (fun t => tr.ht t = d)
  have hne : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv₀a, hv₀b⟩, hv₀d⟩⟩
  let v := S.min' hne
  have hv_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
  have hva : a ≤ v := (Finset.mem_Icc.mp hv_mem.1).1
  have hvb : v ≤ b := (Finset.mem_Icc.mp hv_mem.1).2
  have hvd : tr.ht v = d := hv_mem.2
  refine ⟨v, hva, hvb, hvd, fun t hat htv => ?_⟩
  by_contra hle
  have hle' : tr.ht t ≤ d := Nat.le_of_not_lt hle
  obtain ⟨w, hwa, hwt, hwd⟩ := tr.exists_hit_down hbin hat (by omega) hle' h2
  have hw_mem : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hwa, by omega⟩, hwd⟩
  have hv_le : v ≤ w := Finset.min'_le S w hw_mem
  omega

/-! ### Reusable push/pop iteration primitives -/

theorem dpdaRun_iter_push {Q α Γ : Type*} {M : DPDA Q α Γ}
    {q : Q} {γ : Γ} {u : List α} {pushSeg : List Γ} {k : ℕ}
    (hstep : dpdaRun M k ⟨q, u, [γ]⟩ = some ⟨q, [], γ :: pushSeg⟩) (i : ℕ)
    (rem : List α) (bot : List Γ) :
    dpdaRun M (i * k) ⟨q, (List.replicate i u).flatten ++ rem, γ :: bot⟩ =
      some ⟨q, rem, γ :: ((List.replicate i pushSeg).flatten ++ bot)⟩ := by
  induction i generalizing rem with
  | zero => simp [dpdaRun_zero]
  | succ i ih =>
    have hmul : (i + 1) * k = i * k + k := Nat.succ_mul i k
    have hrep_u : (List.replicate (i + 1) u).flatten ++ rem =
        (List.replicate i u).flatten ++ (u ++ rem) := by
      rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc]
    rw [hmul, dpdaRun_add, hrep_u, ih (u ++ rem), Option.bind_some]
    have h1 := dpdaRun_append_invariant (suf := rem)
      (bot := (List.replicate i pushSeg).flatten ++ bot) hstep
    simpa [List.replicate_succ, List.flatten_cons, List.append_assoc] using h1

theorem dpdaRun_iter_pop {Q α Γ : Type*} {M : DPDA Q α Γ}
    {r : Q} {u : List α} {popSeg : List Γ} {k : ℕ}
    (hstep : dpdaRun M k ⟨r, u, popSeg⟩ = some ⟨r, [], []⟩) (i : ℕ)
    (rem : List α) (bot : List Γ) :
    dpdaRun M (i * k) ⟨r, (List.replicate i u).flatten ++ rem,
        (List.replicate i popSeg).flatten ++ bot⟩ =
      some ⟨r, rem, bot⟩ := by
  induction i with
  | zero => simp [dpdaRun_zero]
  | succ i ih =>
    have hmul : (i + 1) * k = k + i * k := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul, dpdaRun_add, List.replicate_succ, List.flatten_cons, List.append_assoc,
      List.replicate_succ, List.flatten_cons, List.append_assoc]
    have h1 := dpdaRun_append_invariant (suf := (List.replicate i u).flatten ++ rem)
      (bot := (List.replicate i popSeg).flatten ++ bot) hstep
    rw [h1, Option.bind_some, List.nil_append, List.nil_append]
    exact ih

theorem cons_flatten_append_eq {Γ : Type*} (β : Γ) (Δ S : List Γ) (i : ℕ) :
    β :: ((List.replicate i (Δ ++ [β])).flatten ++ S) =
      (List.replicate i (β :: Δ)).flatten ++ β :: S := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [← ih]

/-! ### Stack-drop helper at last-hit push boundaries -/

theorem RunTrace.last_hit_push_bottom {Q α Γ : Type*} {M : DPDA Q α Γ}
    (hbin : ∀ s g opt mv, M.transition s g opt = some mv → mv.replacement.length ≤ 2)
    (tr : RunTrace M) {u b : ℕ} (hub : u < b) (hb : b ≤ tr.len)
    (habove : ∀ t, u < t → t ≤ b → tr.ht u < tr.ht t) :
    ∃ γ γ_top β tail top_b,
      (tr.cfg u).stack = γ :: tail ∧
      tail.length + 1 = tr.ht u ∧
      (tr.cfg (u + 1)).stack = γ_top :: β :: tail ∧
      (tr.cfg b).stack = top_b ++ β :: tail ∧
      top_b.length = tr.ht b - tr.ht u := by
  have h1 := binPush_step_height hbin (tr.step_at u (by omega))
  have hgt : tr.ht u < tr.ht (u + 1) := habove (u + 1) (by omega) (by omega)
  have heq : (tr.cfg (u + 1)).stack.length = (tr.cfg u).stack.length + 1 := by
    have hle := h1.2.1
    rw [RunTrace.ht_eq, RunTrace.ht_eq] at hgt
    omega
  obtain ⟨γ, γ_top, β, tail, hstku, hstku1⟩ := h1.2.2 heq
  have htlen : tail.length + 1 = tr.ht u := by
    rw [RunTrace.ht_eq, hstku, List.length_cons]
  obtain ⟨top_b, hstkb, _⟩ := tr.run_above_bot (by omega : u + 1 ≤ b) hb
    (top := [γ_top]) (bot := β :: tail) hstku1 (fun t ht1 ht2 => by
      have := habove t (by omega) (by omega)
      simp only [List.length_cons]; omega)
  have htoplen : top_b.length = tr.ht b - tr.ht u := by
    have := congrArg List.length hstkb
    rw [List.length_append, List.length_cons] at this
    rw [RunTrace.ht_eq]
    omega
  exact ⟨γ, γ_top, β, tail, top_b, hstku, htlen, hstku1, hstkb, htoplen⟩

/-! ### Excursion pumping lemma -/

/-- Recursive length bound for excursions without horizontal repeats or deep nesting. -/
def excBound (P : ℕ) : ℕ → ℕ
  | 0 => P
  | H + 1 => P * (excBound P H + 2)

theorem excBound_succ (P H : ℕ) : excBound P (H + 1) = P * (excBound P H + 2) := by rfl

theorem excBound_mono {P : ℕ} (hP : 1 ≤ P) {H₁ H₂ : ℕ} (h : H₁ ≤ H₂) :
    excBound P H₁ ≤ excBound P H₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have h1 : excBound P m ≤ P * (excBound P m + 2) := by
      have : 1 * excBound P m ≤ P * excBound P m := Nat.mul_le_mul_right _ hP
      have : P * excBound P m ≤ P * (excBound P m + 2) := Nat.mul_le_mul_left P (by omega)
      omega
    exact le_trans ih h1

/-- A pumpable interval `(s₁, s₂, t₂, t₁)` inside `[a, b]` that leaves the state and stack at
`t₁` invariant under pumping `v₂^i v₃ v₄^i` for all `i : ℕ` and arbitrary input suffix `rem`. -/
def IsExcPump {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M)
    (a b Bmax : ℕ) : Prop :=
  ∃ s₁ s₂ t₂ t₁, a ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ t₂ ∧ t₂ ≤ t₁ ∧ t₁ ≤ b ∧
    1 ≤ (tr.seg s₁ s₂).length ∧
    (tr.seg s₁ t₁).length ≤ Bmax ∧
    ∀ (i : ℕ) (rem : List α), ∃ k,
      dpdaRun M k ⟨(tr.cfg s₁).state,
        (List.replicate i (tr.seg s₁ s₂)).flatten ++ tr.seg s₂ t₂ ++
          (List.replicate i (tr.seg t₂ t₁)).flatten ++ rem,
        (tr.cfg s₁).stack⟩ =
      some ⟨(tr.cfg t₁).state, rem, (tr.cfg t₁).stack⟩

theorem isExcPump_iff {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M) (a b Bmax : ℕ) :
    IsExcPump tr a b Bmax ↔
      ∃ s₁ s₂ t₂ t₁, a ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ t₂ ∧ t₂ ≤ t₁ ∧ t₁ ≤ b ∧
        1 ≤ (tr.seg s₁ s₂).length ∧
        (tr.seg s₁ t₁).length ≤ Bmax ∧
        ∀ (i : ℕ) (rem : List α), ∃ k,
          dpdaRun M k ⟨(tr.cfg s₁).state,
            (List.replicate i (tr.seg s₁ s₂)).flatten ++ tr.seg s₂ t₂ ++
              (List.replicate i (tr.seg t₂ t₁)).flatten ++ rem,
            (tr.cfg s₁).stack⟩ =
          some ⟨(tr.cfg t₁).state, rem, (tr.cfg t₁).stack⟩ := Iff.rfl

private theorem flatten_replicate_nil {α : Type*} (i : ℕ) :
    (List.replicate i ([] : List α)).flatten = [] := by
  induction i with
  | zero => rfl
  | succ i ih => simp [List.replicate_succ, ih]

/-- Horizontal repeat inside `[a, b]` yields `IsExcPump` with `t₂ = t₁ = s₂`. -/
private theorem RunTrace.pump_of_horiz {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M)
    {a b s₁ s₂ Bmax : ℕ} (ha : a ≤ s₁) (hs : s₁ < s₂) (hb : s₂ ≤ b) (hblen : b ≤ tr.len)
    (hht1 : 1 ≤ tr.ht s₁) (hht : tr.ht s₁ = tr.ht s₂)
    (hmin : ∀ t, s₁ ≤ t → t ≤ s₂ → tr.ht s₁ ≤ tr.ht t)
    (hq : (tr.cfg s₁).state = (tr.cfg s₂).state)
    (hhead : (tr.cfg s₁).stack.head? = (tr.cfg s₂).stack.head?)
    (hinp_end : (tr.cfg tr.len).input = []) (hinp_b : (tr.cfg b).input ≠ [])
    (hlen : (tr.seg s₁ s₂).length ≤ Bmax) :
    IsExcPump tr a b Bmax := by
  cases hstk1 : (tr.cfg s₁).stack with
  | nil => rw [RunTrace.ht_eq, hstk1] at hht1; simp at hht1
  | cons γ bot =>
    have hbotlen : bot.length + 1 = tr.ht s₁ := by rw [RunTrace.ht_eq, hstk1, List.length_cons]
    obtain ⟨top', hstk2, hrun⟩ := tr.run_above_bot (Nat.le_of_lt hs) (le_trans hb hblen)
      (top := [γ]) (bot := bot) hstk1 (fun t ht1 ht2 => by
        have := hmin t ht1 (Nat.le_of_lt ht2); omega)
    have htop'len : top'.length = 1 := by
      have := congrArg List.length hstk2
      rw [List.length_append] at this
      have h1 : (tr.cfg s₂).stack.length = tr.ht s₂ := (RunTrace.ht_eq tr s₂).symm
      omega
    cases top' with
    | nil => simp at htop'len
    | cons γ' rest' =>
      cases rest' with
      | cons _ _ => simp at htop'len
      | nil =>
        have hγγ' : γ = γ' := by
          rw [hstk1, hstk2] at hhead
          simp only [List.singleton_append, List.head?_cons, Option.some.injEq] at hhead
          exact hhead
        subst hγγ'
        have hrun' : dpdaRun M (s₂ - s₁) ⟨(tr.cfg s₁).state, tr.seg s₁ s₂, [γ]⟩ =
            some ⟨(tr.cfg s₁).state, [], [γ]⟩ := by
          rw [← hq] at hrun
          exact hrun
        have hpos : 1 ≤ (tr.seg s₁ s₂).length := by
          by_contra h0
          have hnil : tr.seg s₁ s₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hnil] at hrun'
          have hsuf_ne : (tr.cfg s₁).input ≠ [] := by
            intro h
            have hle := dpdaRun_input_length_le (tr.run_sub (le_trans (Nat.le_of_lt hs) hb) hblen)
            rw [h, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hle
            exact hinp_b hle
          have hto_end : dpdaRun M (tr.len - s₁) ⟨(tr.cfg s₁).state, (tr.cfg s₁).input, γ :: bot⟩ =
              some ⟨(tr.cfg tr.len).state, [], (tr.cfg tr.len).stack⟩ := by
            rw [← hinp_end, ← hstk1]
            exact tr.run_sub (by omega) le_rfl
          exact dpda_no_eps_push_cycle (extra := []) (Nat.sub_pos_of_lt hs) hsuf_ne hrun'
            (tr.len - s₁) (tr.cfg tr.len).state (tr.cfg tr.len).stack hto_end
        refine ⟨s₁, s₂, s₂, s₂, ha, Nat.le_of_lt hs, le_rfl, le_rfl, hb, hpos, hlen,
          fun i rem => ⟨i * (s₂ - s₁), ?_⟩⟩
        have hstkeq : (tr.cfg s₂).stack = γ :: bot := hstk2
        rw [tr.seg_self s₂, flatten_replicate_nil, List.append_nil, List.append_nil,
          hstk1, hstkeq, ← hq]
        have := dpdaRun_iter_push (pushSeg := []) hrun' i rem bot
        simpa [flatten_replicate_nil, List.append_assoc] using this

/-- Nested excursion pair `(s₁, s₂, t₂, t₁)` with matching `(q, γ, β, r)` yields `IsExcPump`. -/
private theorem RunTrace.pump_of_nested {Q α Γ : Type*} {M : DPDA Q α Γ}
    (hbin : ∀ s g opt mv, M.transition s g opt = some mv → mv.replacement.length ≤ 2)
    (tr : RunTrace M) {a b s₁ s₂ t₂ t₁ Bmax : ℕ}
    (ha : a ≤ s₁) (hs : s₁ < s₂) (hmid : s₂ < t₂) (ht : t₂ < t₁) (hb : t₁ ≤ b)
    (hblen : b ≤ tr.len)
    (hh1 : tr.ht s₁ = tr.ht t₁) (hh2 : tr.ht s₂ = tr.ht t₂)
    (h12 : tr.ht s₁ < tr.ht s₂)
    (hdeep1 : ∀ t, s₁ < t → t < t₁ → tr.ht s₁ < tr.ht t)
    (hdeep2 : ∀ t, s₂ < t → t < t₂ → tr.ht s₂ < tr.ht t)
    (hq : (tr.cfg s₁).state = (tr.cfg s₂).state)
    (hr : (tr.cfg t₁).state = (tr.cfg t₂).state)
    (hhead_s : (tr.cfg s₁).stack.head? = (tr.cfg s₂).stack.head?)
    (hhead_t : (tr.cfg t₁).stack.head? = (tr.cfg t₂).stack.head?)
    (hinp_end : (tr.cfg tr.len).input = []) (hinp_b : (tr.cfg b).input ≠ [])
    (hlen : (tr.seg s₁ t₁).length ≤ Bmax) :
    IsExcPump tr a b Bmax := by
  -- Extract push structure at s₁ → s₂
  obtain ⟨γ, γ_top1, β, S, top_s₂, hstks1, hSlen, hstks1_next, hstks2, htop_s2_len⟩ :=
    tr.last_hit_push_bottom hbin hs (by omega) (fun t h1 h2 => hdeep1 t h1 (by omega))
  -- top_s₂ has length ht s₂ - ht s₁ ≥ 1, so top_s₂ = γ :: Δ
  cases top_s₂ with
  | nil => simp at htop_s2_len; omega
  | cons γ' Δ =>
    have hγγ' : γ = γ' := by
      rw [hstks1, hstks2] at hhead_s
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead_s
      exact hhead_s
    subst hγγ'
    -- Stack at t₁ is β :: S (since ht stays > ht s₁ on [s₁ + 1, t₁)!)
    obtain ⟨top_t1, hstkt1, _⟩ := tr.run_above_bot (by omega : s₁ + 1 ≤ t₁) (by omega)
      (top := [γ_top1]) (bot := β :: S) hstks1_next
      (fun t ht1 ht2 => by have := hdeep1 t (by omega) ht2; simp only [List.length_cons]; omega)
    have htop_t1_nil : top_t1 = [] := by
      have := congrArg List.length hstkt1
      rw [List.length_append, List.length_cons] at this
      have ht1_eq : (tr.cfg t₁).stack.length = tr.ht t₁ := (RunTrace.ht_eq tr t₁).symm
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst htop_t1_nil
    simp only [List.nil_append] at hstkt1
    -- Extract the 3 modular sub-runs!
    -- 1. s₁ → s₂: `[γ] ↦ γ :: (Δ ++ [β])`
    obtain ⟨top_v2, hstk_v2, hv2⟩ := tr.run_above_bot (Nat.le_of_lt hs) (by omega)
      (top := [γ]) (bot := S) hstks1
      (fun t ht1 ht2 => by
        by_cases heq : t = s₁
        · subst heq; omega
        · have := hdeep1 t (by omega) (by omega); omega)
    have htop_v2_eq : top_v2 = γ :: (Δ ++ [β]) := by
      rw [hstks2] at hstk_v2
      have hrew : γ :: Δ ++ β :: S = (γ :: (Δ ++ [β])) ++ S := by simp [List.append_assoc]
      rw [hrew] at hstk_v2
      exact List.append_cancel_right hstk_v2.symm
    rw [htop_v2_eq, ← hq] at hv2
    -- 2. s₂ → t₂: stays > ht s₂ on (s₂, t₂), so leaves `[β] ++ (Δ ++ β :: S)`!
    obtain ⟨top_v3, hstk_v3, hv3⟩ := tr.run_above_bot (Nat.le_of_lt hmid) (by omega)
      (top := [γ]) (bot := Δ ++ β :: S) hstks2
      (fun t ht1 ht2 => by
        have hlen_bot : (Δ ++ β :: S).length + 1 = tr.ht s₂ := by
          rw [RunTrace.ht_eq, hstks2]; simp
        by_cases heq : t = s₂
        · subst heq; omega
        · have := hdeep2 t (by omega) ht2; omega)
    have htop_v3_len : top_v3.length = 1 := by
      have := congrArg List.length hstk_v3
      have hlen_bot : (Δ ++ β :: S).length + 1 = tr.ht s₂ := by
        rw [RunTrace.ht_eq, hstks2]; simp
      rw [List.length_append] at this
      have ht2_eq : (tr.cfg t₂).stack.length = tr.ht t₂ := (RunTrace.ht_eq tr t₂).symm
      omega
    cases top_v3 with
    | nil => simp at htop_v3_len
    | cons β₂ rest_v3 =>
      cases rest_v3 with
      | cons _ _ => simp at htop_v3_len
      | nil =>
        have hstkt2 : (tr.cfg t₂).stack = β₂ :: (Δ ++ β :: S) := by
          simpa using hstk_v3
        have hβeq : β = β₂ := by
          rw [hstkt1, hstkt2] at hhead_t
          simp only [List.head?_cons, Option.some.injEq] at hhead_t
          exact hhead_t
        subst hβeq
        rw [← hq, ← hr] at hv3
        -- 3. t₂ → t₁: `β :: Δ ↦ []`
        obtain ⟨top_v4, hstk_v4, hv4⟩ := tr.run_above_bot (Nat.le_of_lt ht) (by omega)
          (top := β :: Δ) (bot := β :: S) (by simpa [List.append_assoc] using hstkt2)
          (fun t ht1 ht2 => by
            have := hdeep1 t (by omega) ht2
            simp only [List.length_cons]; omega)
        have htop_v4_eq : top_v4 = [] := by
          rw [hstkt1] at hstk_v4
          have := congrArg List.length hstk_v4
          rw [List.length_append] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        rw [htop_v4_eq, ← hr] at hv4
        -- Prove `1 ≤ (tr.seg s₁ s₂).length` by DPDA determinism!
        have hv2_pos : 1 ≤ (tr.seg s₁ s₂).length := by
          by_contra h0
          have hnil : tr.seg s₁ s₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hnil] at hv2
          have hsuf_ne : (tr.cfg s₁).input ≠ [] := by
            intro h
            have hle := dpdaRun_input_length_le (tr.run_sub (by omega : s₁ ≤ b) hblen)
            rw [h, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hle
            exact hinp_b hle
          have hto_end : dpdaRun M (tr.len - s₁) ⟨(tr.cfg s₁).state, (tr.cfg s₁).input, γ :: S⟩ =
              some ⟨(tr.cfg tr.len).state, [], (tr.cfg tr.len).stack⟩ := by
            rw [← hinp_end, ← hstks1]
            exact tr.run_sub (by omega) le_rfl
          exact dpda_no_eps_push_cycle (extra := Δ ++ [β]) (Nat.sub_pos_of_lt hs) hsuf_ne hv2
            (tr.len - s₁) (tr.cfg tr.len).state (tr.cfg tr.len).stack hto_end
        refine ⟨s₁, s₂, t₂, t₁, ha, Nat.le_of_lt hs, Nat.le_of_lt hmid, Nat.le_of_lt ht, hb,
          hv2_pos, hlen, fun i rem => ⟨i * (s₂ - s₁) + (t₂ - s₂) + i * (t₁ - t₂), ?_⟩⟩
        rw [hstks1, hstkt1, dpdaRun_add, dpdaRun_add]
        have hp1 := dpdaRun_iter_push hv2 i
          (tr.seg s₂ t₂ ++ (List.replicate i (tr.seg t₂ t₁)).flatten ++ rem) S
        have hp2 := dpdaRun_append_invariant
          (suf := (List.replicate i (tr.seg t₂ t₁)).flatten ++ rem)
          (bot := (List.replicate i (Δ ++ [β])).flatten ++ S) hv3
        have hp3 := dpdaRun_iter_pop hv4 i rem (β :: S)
        have hsplit1 : (List.replicate i (tr.seg s₁ s₂)).flatten ++ tr.seg s₂ t₂ ++
            (List.replicate i (tr.seg t₂ t₁)).flatten ++ rem =
            (List.replicate i (tr.seg s₁ s₂)).flatten ++
              (tr.seg s₂ t₂ ++ (List.replicate i (tr.seg t₂ t₁)).flatten ++ rem) := by
          simp [List.append_assoc]
        have hsplit2 : tr.seg s₂ t₂ ++ (List.replicate i (tr.seg t₂ t₁)).flatten ++ rem =
            tr.seg s₂ t₂ ++ ((List.replicate i (tr.seg t₂ t₁)).flatten ++ rem) := by
          simp [List.append_assoc]
        rw [hsplit1, hp1, Option.bind_some, hsplit2]
        change (dpdaRun M (t₂ - s₂) ⟨(tr.cfg s₁).state,
            tr.seg s₂ t₂ ++ ((List.replicate i (tr.seg t₂ t₁)).flatten ++ rem),
            [γ] ++ ((List.replicate i (Δ ++ [β])).flatten ++ S)⟩).bind _ = _
        rw [hp2, Option.bind_some, List.nil_append, List.singleton_append,
          cons_flatten_append_eq β Δ S i, hp3]

/-- Helper: decompose `seg a b` along a sorted list of intermediate times starting at `a` and
ending at `b`. -/
private theorem seg_length_le_of_chain {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M)
    {l : List ℕ} {a b B : ℕ} (hb : b ≤ tr.len)
    (hne : l ≠ []) (hhead : l.head hne = a) (hlast : l.getLast hne = b)
    (hsort : l.Pairwise (· ≤ ·))
    (hstep : ∀ i (hi : i + 1 < l.length), (tr.seg l[i] l[i + 1]).length ≤ B) :
    (tr.seg a b).length ≤ (l.length - 1) * B := by
  induction l generalizing a with
  | nil => exact absurd rfl hne
  | cons t₀ rest ih =>
    cases rest with
    | nil =>
      simp only [List.head_cons] at hhead
      simp only [List.getLast_singleton] at hlast
      subst hhead hlast
      rw [tr.seg_self]
      simp
    | cons t₁ rest' =>
      simp only [List.head_cons] at hhead
      subst hhead
      have h01 : t₀ ≤ t₁ := (List.pairwise_cons.mp hsort).1 t₁ (List.mem_cons_self ..)
      have h1b : t₁ ≤ b := by
        have hmem : b ∈ t₁ :: rest' := by
          rw [← hlast]; exact List.getLast_mem _
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact le_rfl
        · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 b hmem'
      have hseg01 : (tr.seg t₀ t₁).length ≤ B := hstep 0 (by simp)
      have hih := ih (List.cons_ne_nil t₁ rest') rfl
        (by simpa [List.getLast_cons (List.cons_ne_nil t₁ rest')] using hlast)
        (List.pairwise_cons.mp hsort).2
        (fun i hi => hstep (i + 1) (Nat.succ_lt_succ hi))
      have happ := tr.seg_append h01 h1b hb
      have hlen := congrArg List.length happ
      rw [List.length_append] at hlen
      simp only [List.head_cons, List.length_cons, Nat.add_sub_cancel] at hih ⊢
      have hmul : (rest'.length + 1) * B = B + rest'.length * B := by
        rw [Nat.succ_mul, Nat.add_comm]
      omega

/-- Extract sorted hit list `{t ∈ Icc a b | tr.ht t = h₀}` with its key structural properties. -/
private theorem hitList_spec {Q α Γ : Type*} {M : DPDA Q α Γ} (tr : RunTrace M)
    {a b h₀ : ℕ} (hab : a ≤ b) (ha : tr.ht a = h₀) (hb : tr.ht b = h₀) :
    ∃ l : List ℕ, ∃ hne : l ≠ [],
      l.head hne = a ∧ l.getLast hne = b ∧
      l.Pairwise (· < ·) ∧
      (∀ t ∈ l, a ≤ t ∧ t ≤ b ∧ tr.ht t = h₀) ∧
      (∀ i (hi : i + 1 < l.length), ∀ t, l[i] < t → t < l[i + 1] → tr.ht t ≠ h₀) := by
  let S := (Finset.Icc a b).filter (fun t => tr.ht t = h₀)
  let l := S.sort (· ≤ ·)
  have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, ha⟩
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hab, le_rfl⟩, hb⟩
  have hmem_l : ∀ t, t ∈ l ↔ t ∈ S := fun t => Finset.mem_sort _
  have hne : l ≠ [] := fun h => by
    have : a ∈ l := (hmem_l a).mpr haS
    rw [h] at this; exact nomatch this
  have hpw_le : l.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : l.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hpw_lt : l.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hpw_le ⊢
    intro i j hi hj hij
    have hle := hpw_le i j hi hj hij
    have hne_ij : l[i] ≠ l[j] := fun h => by
      have hfin : (⟨i, hi⟩ : Fin l.length) = ⟨j, hj⟩ :=
        (List.nodup_iff_injective_getElem.mp hnd) h
      exact Nat.ne_of_lt hij (congrArg Fin.val hfin)
    exact lt_of_le_of_ne hle hne_ij
  have hhead : l.head hne = a := by
    have hm := (hmem_l (l.head hne)).mp (List.head_mem hne)
    have hge : a ≤ l.head hne := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hle : l.head hne ≤ a := by
      have ha_in : a ∈ l := (hmem_l a).mpr haS
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ha_in
      have hhead_eq : l.head hne = l[0]'(List.length_pos_of_ne_nil hne) :=
        List.head_eq_getElem hne
      rw [hhead_eq, ← hget]
      by_cases heq : idx = 0
      · subst heq; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hpw_le) 0 idx (List.length_pos_of_ne_nil hne) hidx
          (by omega)
    exact le_antisymm hle hge
  have hlast : l.getLast hne = b := by
    have hm := (hmem_l (l.getLast hne)).mp (List.getLast_mem hne)
    have hle : l.getLast hne ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have hge : b ≤ l.getLast hne := by
      have hb_in : b ∈ l := (hmem_l b).mpr hbS
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hb_in
      have hlast_eq : l.getLast hne = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
          Nat.one_pos) := List.getLast_eq_getElem hne
      rw [hlast_eq, ← hget]
      by_cases heq : idx = l.length - 1
      · subst heq; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hpw_le) idx (l.length - 1) hidx
          (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) (by omega)
    exact le_antisymm hle hge
  refine ⟨l, hne, hhead, hlast, hpw_lt, ?_, ?_⟩
  · intro t ht
    have hm := Finset.mem_filter.mp ((hmem_l t).mp ht)
    exact ⟨(Finset.mem_Icc.mp hm.1).1, (Finset.mem_Icc.mp hm.1).2, hm.2⟩
  · intro i hi t ht1 ht2 hht
    have hi_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp ((hmem_l l[i]).mp
      (List.getElem_mem (by omega : i < l.length)))).1
    have hi1_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp ((hmem_l l[i + 1]).mp
      (List.getElem_mem hi))).1
    have ht_in : t ∈ l := (hmem_l t).mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hht⟩)
    obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem ht_in
    have hpw := List.pairwise_iff_getElem.mp hpw_lt
    by_cases hji : j ≤ i
    · have : l[j] ≤ l[i] := by
        rcases lt_or_eq_of_le hji with hlt | rfl
        · exact Nat.le_of_lt (hpw j i hj (by omega) hlt)
        · exact le_rfl
      omega
    · have : l[i + 1] ≤ l[j] := by
        rcases lt_or_eq_of_le (show i + 1 ≤ j by omega) with hlt | rfl
        · exact Nat.le_of_lt (hpw (i + 1) j hi hj hlt)
        · exact le_rfl
      omega

/-- Any excursion `[a, b]` with max excess height `≤ H` and no horizontal `(q, γ)` repeat at any
sub-level reads at most `excBound P H` input symbols. -/
private theorem excursion_bound_of_no_horiz {Q α Γ : Type*} [Fintype Q] [Fintype Γ]
    {M : DPDA Q α Γ}
    (hbin : ∀ s g opt mv, M.transition s g opt = some mv → mv.replacement.length ≤ 2)
    (tr : RunTrace M) :
    ∀ H a b h₀, a ≤ b → b ≤ tr.len → 1 ≤ h₀ →
      tr.ht a = h₀ → tr.ht b = h₀ →
      (∀ t, a ≤ t → t ≤ b → h₀ ≤ tr.ht t ∧ tr.ht t ≤ h₀ + H) →
      (∀ s₁ s₂, a ≤ s₁ → s₁ < s₂ → s₂ ≤ b → tr.ht s₁ = tr.ht s₂ →
        (∀ t, s₁ ≤ t → t ≤ s₂ → tr.ht s₁ ≤ tr.ht t) →
        (tr.cfg s₁).state = (tr.cfg s₂).state →
        (tr.cfg s₁).stack.head? ≠ (tr.cfg s₂).stack.head?) →
      (tr.seg a b).length ≤ excBound (Fintype.card Q * Fintype.card Γ) H := by
  intro H
  let P := Fintype.card Q * Fintype.card Γ
  induction H with
  | zero =>
    intro a b h₀ hab hb hpos ha_ht hb_ht hrange hno
    have hlt_P : b - a < P := by
      by_contra hge
      have hge' : P ≤ b - a := Nat.le_of_not_lt hge
      have hstack_ne : ∀ i : Fin (P + 1), (tr.cfg (a + i.val)).stack ≠ [] := by
        intro i hnil
        have := (hrange (a + i.val) (by omega) (by omega)).1
        rw [RunTrace.ht_eq, hnil] at this; simp at this; omega
      let f : Fin (P + 1) → Q × Γ := fun i =>
        ((tr.cfg (a + i.val)).state, (tr.cfg (a + i.val)).stack.head (hstack_ne i))
      have hcard : Fintype.card (Q × Γ) < Fintype.card (Fin (P + 1)) := by
        simp [P]
      obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij.symm hfeq.symm (by omega)
      have hq : (tr.cfg (a + i.val)).state = (tr.cfg (a + j.val)).state := congrArg Prod.fst hfeq
      have hhd : (tr.cfg (a + i.val)).stack.head? = (tr.cfg (a + j.val)).stack.head? := by
        rw [List.head?_eq_some_head (hstack_ne i), List.head?_eq_some_head (hstack_ne j)]
        exact congrArg some (congrArg Prod.snd hfeq)
      have hhi := hrange (a + i.val) (by omega) (by omega)
      have hhj := hrange (a + j.val) (by omega) (by omega)
      exact hno (a + i.val) (a + j.val) (by omega) (by omega) (by omega) (by omega)
        (fun t ht1 ht2 => by have := (hrange t (by omega) (by omega)).1; omega) hq hhd
    have hlen : (tr.seg a b).length ≤ b - a := by
      obtain ⟨u, hu, hule⟩ := dpdaRun_input_suffix (tr.run_sub hab hb)
      rw [tr.seg_length hab hb, hu, List.length_append]
      omega
    exact le_trans hlen (Nat.le_of_lt hlt_P)
  | succ H ih =>
    intro a b h₀ hab hb hpos ha_ht hb_ht hrange hno
    obtain ⟨l, hne, hhead, hlast, hpw, hmem, hgap⟩ := hitList_spec tr hab ha_ht hb_ht
    have hl_le : l.length ≤ P := by
      by_contra hgt
      have hP1 : P + 1 ≤ l.length := by omega
      have hstack_ne : ∀ i : Fin (P + 1), (tr.cfg (l[i.val]'(by omega))).stack ≠ [] := by
        intro i hnil
        have := (hmem _ (List.getElem_mem (by omega : i.val < l.length))).2.2
        rw [RunTrace.ht_eq, hnil] at this; simp at this; omega
      let f : Fin (P + 1) → Q × Γ := fun i =>
        ((tr.cfg (l[i.val]'(by omega))).state,
         (tr.cfg (l[i.val]'(by omega))).stack.head (hstack_ne i))
      have hcard : Fintype.card (Q × Γ) < Fintype.card (Fin (P + 1)) := by simp [P]
      obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij.symm hfeq.symm (by omega)
      have hij_lt : l[i.val]'(by omega) < l[j.val]'(by omega) :=
        (List.pairwise_iff_getElem.mp hpw) i.val j.val (by omega) (by omega) hlt
      have hi_mem := hmem _ (List.getElem_mem (by omega : i.val < l.length))
      have hj_mem := hmem _ (List.getElem_mem (by omega : j.val < l.length))
      have hq : (tr.cfg (l[i.val]'(by omega))).state = (tr.cfg (l[j.val]'(by omega))).state :=
        congrArg Prod.fst hfeq
      have hhd : (tr.cfg (l[i.val]'(by omega))).stack.head? =
          (tr.cfg (l[j.val]'(by omega))).stack.head? := by
        rw [List.head?_eq_some_head (hstack_ne i), List.head?_eq_some_head (hstack_ne j)]
        exact congrArg some (congrArg Prod.snd hfeq)
      exact hno _ _ hi_mem.1 hij_lt hj_mem.2.1 (hi_mem.2.2.trans hj_mem.2.2.symm)
        (fun t ht1 ht2 => by have := (hrange t (by omega) (by omega)).1; omega) hq hhd
    have hstep_le : ∀ i (hi : i + 1 < l.length),
        (tr.seg l[i] l[i + 1]).length ≤ excBound P H + 2 := by
      intro i hi
      have hlt_i : l[i] < l[i + 1] :=
        (List.pairwise_iff_getElem.mp hpw) i (i + 1) (by omega) hi (Nat.lt_succ_self i)
      have hm1 := hmem _ (List.getElem_mem (by omega : i < l.length))
      have hm2 := hmem _ (List.getElem_mem hi)
      by_cases hadj : l[i] + 1 = l[i + 1]
      · rw [← hadj]
        have := tr.seg_step_le (t := l[i]) (by omega)
        omega
      · have hle_in : l[i] + 1 ≤ l[i + 1] - 1 := by omega
        have hht_in : ∀ t, l[i] + 1 ≤ t → t ≤ l[i + 1] - 1 →
            h₀ + 1 ≤ tr.ht t ∧ tr.ht t ≤ h₀ + 1 + H := by
          intro t ht1 ht2
          have hr := hrange t (by omega) (by omega)
          have hne0 := hgap i hi t (by omega) (by omega)
          omega
        have hht_start : tr.ht (l[i] + 1) = h₀ + 1 := by
          have hstep := binPush_step_height hbin (tr.step_at l[i] (by omega))
          have h1 := (hht_in (l[i] + 1) le_rfl hle_in).1
          have h2 : tr.ht (l[i] + 1) ≤ tr.ht l[i] + 1 := hstep.2.1
          omega
        have hht_end : tr.ht (l[i + 1] - 1) = h₀ + 1 := by
          have hstep := binPush_step_height hbin (tr.step_at (l[i + 1] - 1) (by omega))
          have h1 := (hht_in (l[i + 1] - 1) hle_in le_rfl).1
          have h2 : tr.ht (l[i + 1] - 1) ≤ tr.ht (l[i + 1] - 1 + 1) + 1 := hstep.1
          have heq : l[i + 1] - 1 + 1 = l[i + 1] := by omega
          rw [heq] at h2
          omega
        have hsub : (tr.seg (l[i] + 1) (l[i + 1] - 1)).length ≤ excBound P H :=
          ih (l[i] + 1) (l[i + 1] - 1) (h₀ + 1) hle_in (by omega) (by omega)
            hht_start hht_end hht_in
            (fun s₁ s₂ hs1 hs12 hs2 => hno s₁ s₂ (by omega) hs12 (by omega))
        have hs1 := tr.seg_step_le (t := l[i]) (by omega)
        have hs2 := tr.seg_step_le (t := l[i + 1] - 1) (by omega)
        have heq2 : l[i + 1] - 1 + 1 = l[i + 1] := by omega
        rw [heq2] at hs2
        have happ1 := tr.seg_append (by omega : l[i] ≤ l[i] + 1) hle_in (by omega)
        have happ2 := tr.seg_append (by omega : l[i] ≤ l[i + 1] - 1)
          (by omega : l[i + 1] - 1 ≤ l[i + 1]) (by omega)
        have hlen1 := congrArg List.length happ1
        have hlen2 := congrArg List.length happ2
        rw [List.length_append] at hlen1 hlen2
        omega
    have hpw_le : l.Pairwise (· ≤ ·) := hpw.imp Nat.le_of_lt
    have hchain := seg_length_le_of_chain tr hb hne hhead hlast hpw_le hstep_le
    have hmul : (l.length - 1) * (excBound P H + 2) ≤ P * (excBound P H + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans hchain hmul

/-- **Excursion Pumping Lemma**: Any excursion `[a, b]` reading more than `excBound P P₂` input
symbols contains a pumpable sub-excursion of length at most `excBound P (P₂ + 1)`. -/
theorem excursion_pump_of_large {Q α Γ : Type*} [Fintype Q] [Fintype Γ]
    {M : DPDA Q α Γ}
    (hbin : ∀ s g opt mv, M.transition s g opt = some mv → mv.replacement.length ≤ 2)
    (tr : RunTrace M) (hinp_end : (tr.cfg tr.len).input = []) :
    let P := Fintype.card Q * Fintype.card Γ
    let P₂ := Fintype.card Q * Fintype.card Γ * Fintype.card Γ * Fintype.card Q
    ∀ d a b h₀, b - a = d → a ≤ b → b ≤ tr.len → 1 ≤ h₀ →
      tr.ht a = h₀ → tr.ht b = h₀ → (∀ t, a ≤ t → t ≤ b → h₀ ≤ tr.ht t) →
      (tr.cfg b).input ≠ [] →
      excBound P P₂ < (tr.seg a b).length →
      IsExcPump tr a b (excBound P (P₂ + 1)) := by
  intro P P₂ d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a b h₀ hd hab hb hpos ha_ht hb_ht hmin hinp_b hlarge
    obtain ⟨l, hne, hhead, hlast, hpw, hmem, hgap⟩ := hitList_spec tr hab ha_ht hb_ht
    by_cases hsub_big : ∃ i, ∃ hi : i + 1 < l.length,
        l[i] + 1 ≤ l[i + 1] - 1 ∧ excBound P P₂ < (tr.seg (l[i] + 1) (l[i + 1] - 1)).length
    · obtain ⟨i, hi, hle_in, hbig⟩ := hsub_big
      have hm1 := hmem _ (List.getElem_mem (by omega : i < l.length))
      have hm2 := hmem _ (List.getElem_mem hi)
      have hht_in : ∀ t, l[i] + 1 ≤ t → t ≤ l[i + 1] - 1 → h₀ + 1 ≤ tr.ht t := by
        intro t ht1 ht2
        have h1 := hmin t (by omega) (by omega)
        have hne0 := hgap i hi t (by omega) (by omega)
        omega
      have hht_start : tr.ht (l[i] + 1) = h₀ + 1 := by
        have hstep := binPush_step_height hbin (tr.step_at l[i] (by omega))
        have h1 := hht_in (l[i] + 1) le_rfl hle_in
        have h2 : tr.ht (l[i] + 1) ≤ tr.ht l[i] + 1 := hstep.2.1
        omega
      have hht_end : tr.ht (l[i + 1] - 1) = h₀ + 1 := by
        have hstep := binPush_step_height hbin (tr.step_at (l[i + 1] - 1) (by omega))
        have h1 := hht_in (l[i + 1] - 1) hle_in le_rfl
        have h2 : tr.ht (l[i + 1] - 1) ≤ tr.ht (l[i + 1] - 1 + 1) + 1 := hstep.1
        have heq : l[i + 1] - 1 + 1 = l[i + 1] := by omega
        rw [heq] at h2
        omega
      have hinp_end_sub : (tr.cfg (l[i + 1] - 1)).input ≠ [] := by
        intro hnil
        have hle := dpdaRun_input_length_le (tr.run_sub (by omega : l[i + 1] - 1 ≤ b) hb)
        rw [hnil, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hle
        exact hinp_b hle
      obtain ⟨s₁, s₂, t₂, t₁, h1, h2, h3, h4, h5, hpos2, hlen2, hpump⟩ :=
        ih (l[i + 1] - 1 - (l[i] + 1)) (by omega) (l[i] + 1) (l[i + 1] - 1) (h₀ + 1) rfl
          hle_in (by omega) (by omega) hht_start hht_end hht_in hinp_end_sub hbig
      exact ⟨s₁, s₂, t₂, t₁, by omega, h2, h3, h4, by omega, hpos2, hlen2, hpump⟩
    · push Not at hsub_big
      have hinterval_le : ∀ i (hi : i + 1 < l.length),
          (tr.seg l[i] l[i + 1]).length ≤ excBound P P₂ + 2 := by
        intro i hi
        have hlt_i : l[i] < l[i + 1] :=
          (List.pairwise_iff_getElem.mp hpw) i (i + 1) (by omega) hi (Nat.lt_succ_self i)
        have hm1 := hmem _ (List.getElem_mem (by omega : i < l.length))
        have hm2 := hmem _ (List.getElem_mem hi)
        by_cases hadj : l[i] + 1 = l[i + 1]
        · rw [← hadj]
          have := tr.seg_step_le (t := l[i]) (by omega)
          omega
        · have hle_in : l[i] + 1 ≤ l[i + 1] - 1 := by omega
          have hsub_le := hsub_big i hi hle_in
          have hs1 := tr.seg_step_le (t := l[i]) (by omega)
          have hs2 := tr.seg_step_le (t := l[i + 1] - 1) (by omega)
          have heq2 : l[i + 1] - 1 + 1 = l[i + 1] := by omega
          rw [heq2] at hs2
          have happ1 := tr.seg_append (by omega : l[i] ≤ l[i] + 1) hle_in (by omega)
          have happ2 := tr.seg_append (by omega : l[i] ≤ l[i + 1] - 1)
            (by omega : l[i + 1] - 1 ≤ l[i + 1]) (by omega)
          have hlen1 := congrArg List.length happ1
          have hlen2 := congrArg List.length happ2
          rw [List.length_append] at hlen1 hlen2
          omega
      by_cases hl_big : P + 1 ≤ l.length
      · have hstack_ne : ∀ i : Fin (P + 1), (tr.cfg (l[i.val]'(by omega))).stack ≠ [] := by
          intro i hnil
          have := (hmem _ (List.getElem_mem (by omega : i.val < l.length))).2.2
          rw [RunTrace.ht_eq, hnil] at this; simp at this; omega
        let f : Fin (P + 1) → Q × Γ := fun i =>
          ((tr.cfg (l[i.val]'(by omega))).state,
           (tr.cfg (l[i.val]'(by omega))).stack.head (hstack_ne i))
        have hcard : Fintype.card (Q × Γ) < Fintype.card (Fin (P + 1)) := by simp [P]
        obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        wlog hlt : i.val < j.val generalizing i j
        · exact this j i hij.symm hfeq.symm (by omega)
        have hij_lt : l[i.val]'(by omega) < l[j.val]'(by omega) :=
          (List.pairwise_iff_getElem.mp hpw) i.val j.val (by omega) (by omega) hlt
        have hi_mem := hmem _ (List.getElem_mem (by omega : i.val < l.length))
        have hj_mem := hmem _ (List.getElem_mem (by omega : j.val < l.length))
        have hseg_ij : (tr.seg (l[i.val]'(by omega)) (l[j.val]'(by omega))).length ≤
            excBound P (P₂ + 1) := by
          have hslice : ∀ m (hm : i.val + m ≤ j.val),
              (tr.seg (l[i.val]'(by omega)) (l[i.val + m]'(by omega))).length ≤
                m * (excBound P P₂ + 2) := by
            intro m
            induction m with
            | zero =>
              intro _
              simp [tr.seg_self]
            | succ m ihm =>
              intro hm
              have h1 := ihm (by omega)
              have h2 := hinterval_le (i.val + m) (by omega)
              have hlt1 : l[i.val]'(by omega) ≤ l[i.val + m]'(by omega) := by
                rcases Nat.eq_zero_or_pos m with rfl | hmpos
                · exact le_rfl
                · exact Nat.le_of_lt ((List.pairwise_iff_getElem.mp hpw) i.val (i.val + m)
                    (by omega) (by omega) (by omega))
              have hlt2 : l[i.val + m]'(by omega) ≤ l[i.val + m + 1]'(by omega) :=
                Nat.le_of_lt ((List.pairwise_iff_getElem.mp hpw) (i.val + m) (i.val + m + 1)
                  (by omega) (by omega) (Nat.lt_succ_self _))
              have hm_end := hmem _ (List.getElem_mem (by omega : i.val + m + 1 < l.length))
              have happ := tr.seg_append hlt1 hlt2 (by omega)
              have hl := congrArg List.length happ
              rw [List.length_append] at hl
              rw [Nat.succ_mul]
              have hassoc : i.val + (m + 1) = i.val + m + 1 := (Nat.add_assoc i.val m 1).symm
              simp only [hassoc]
              omega
          have hres := hslice (j.val - i.val) (by omega)
          have heq : i.val + (j.val - i.val) = j.val := by omega
          have hres' : (tr.seg (l[i.val]'(by omega)) (l[j.val]'(by omega))).length ≤
              (j.val - i.val) * (excBound P P₂ + 2) := by
            simpa [heq] using hres
          have hmul : (j.val - i.val) * (excBound P P₂ + 2) ≤ P * (excBound P P₂ + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          exact le_trans hres' hmul
        exact tr.pump_of_horiz hi_mem.1 hij_lt hj_mem.2.1 hb (by omega)
          (hi_mem.2.2.trans hj_mem.2.2.symm)
          (fun t ht1 ht2 => by have := hmin t (by omega) (by omega); omega)
          (congrArg Prod.fst hfeq)
          (by rw [List.head?_eq_some_head (hstack_ne i), List.head?_eq_some_head (hstack_ne j)]
              exact congrArg some (congrArg Prod.snd hfeq))
          hinp_end hinp_b hseg_ij
      · have htotal_le : (tr.seg a b).length ≤ excBound P (P₂ + 1) := by
          have hpw_le : l.Pairwise (· ≤ ·) := hpw.imp Nat.le_of_lt
          have hchain := seg_length_le_of_chain tr hb hne hhead hlast hpw_le hinterval_le
          have hmul : (l.length - 1) * (excBound P P₂ + 2) ≤ P * (excBound P P₂ + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          exact le_trans hchain hmul
        have hseg_sub_le : ∀ s₁ t₁, a ≤ s₁ → s₁ ≤ t₁ → t₁ ≤ b →
            (tr.seg s₁ t₁).length ≤ excBound P (P₂ + 1) := by
          intro s₁ t₁ hs1 hst ht1
          have happ1 := tr.seg_append hs1 hst (by omega)
          have happ2 := tr.seg_append (le_trans hs1 hst) ht1 hb
          have hl1 := congrArg List.length happ1
          have hl2 := congrArg List.length happ2
          rw [List.length_append] at hl1 hl2
          omega
        by_cases hhoriz : ∃ s₁ s₂, a ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ b ∧ tr.ht s₁ = tr.ht s₂ ∧
            (∀ t, s₁ ≤ t → t ≤ s₂ → tr.ht s₁ ≤ tr.ht t) ∧
            (tr.cfg s₁).state = (tr.cfg s₂).state ∧
            (tr.cfg s₁).stack.head? = (tr.cfg s₂).stack.head?
        · obtain ⟨s₁, s₂, hs1, hs12, hs2, hht, hmin12, hq, hhd⟩ := hhoriz
          have hpos1 : 1 ≤ tr.ht s₁ := by have := hmin s₁ hs1 (by omega); omega
          exact tr.pump_of_horiz hs1 hs12 hs2 hb hpos1 hht hmin12 hq hhd hinp_end hinp_b
            (hseg_sub_le s₁ s₂ hs1 (Nat.le_of_lt hs12) hs2)
        · have hdeep : ∃ tstar, a ≤ tstar ∧ tstar ≤ b ∧ h₀ + P₂ < tr.ht tstar := by
            by_contra hno_deep
            push Not at hno_deep
            have hle : (tr.seg a b).length ≤ excBound P P₂ :=
              excursion_bound_of_no_horiz hbin tr P₂ a b h₀ hab hb hpos ha_ht hb_ht
                (fun t ht1 ht2 => ⟨hmin t ht1 ht2, hno_deep t ht1 ht2⟩)
                (fun s₁ s₂ hs1 hs12 hs2 hht hm hq hhd =>
                  hhoriz ⟨s₁, s₂, hs1, hs12, hs2, hht, hm, hq, hhd⟩)
            omega
          obtain ⟨tstar, hta, htb, htstar⟩ := hdeep
          have hpair : ∀ i : Fin (P₂ + 1), ∃ u v,
              a ≤ u ∧ u < tstar ∧ tstar < v ∧ v ≤ b ∧
              tr.ht u = h₀ + i.val ∧ tr.ht v = h₀ + i.val ∧
              (∀ t, u < t → t ≤ tstar → h₀ + i.val < tr.ht t) ∧
              (∀ t, tstar ≤ t → t < v → h₀ + i.val < tr.ht t) := by
            intro i
            obtain ⟨u, hua, hut, hud, hulast⟩ := tr.exists_last_hit hbin hta (by omega)
              (by omega : tr.ht a ≤ h₀ + i.val) (by omega : h₀ + i.val ≤ tr.ht tstar)
            obtain ⟨v, htv, hvb, hvd, hvfirst⟩ := tr.exists_first_hit hbin htb hb
              (by omega : tr.ht b ≤ h₀ + i.val) (by omega : h₀ + i.val ≤ tr.ht tstar)
            have hut_lt : u < tstar := by
              rcases lt_or_eq_of_le hut with hlt | rfl
              · exact hlt
              · omega
            have htv_lt : tstar < v := by
              rcases lt_or_eq_of_le htv with hlt | rfl
              · exact hlt
              · omega
            exact ⟨u, v, hua, hut_lt, htv_lt, hvb, hud, hvd, hulast, hvfirst⟩
          choose uf vf hspec using hpair
          have hne_u : ∀ i : Fin (P₂ + 1), (tr.cfg (uf i)).stack ≠ [] := by
            intro i hnil
            have := (hspec i).2.2.2.2.1
            rw [RunTrace.ht_eq, hnil] at this; simp at this; omega
          have hne_v : ∀ i : Fin (P₂ + 1), (tr.cfg (vf i)).stack ≠ [] := by
            intro i hnil
            have := (hspec i).2.2.2.2.2.1
            rw [RunTrace.ht_eq, hnil] at this; simp at this; omega
          let sig : Fin (P₂ + 1) → Q × Γ × Γ × Q := fun i =>
            ((tr.cfg (uf i)).state,
             (tr.cfg (uf i)).stack.head (hne_u i),
             (tr.cfg (vf i)).stack.head (hne_v i),
             (tr.cfg (vf i)).state)
          have hcard : Fintype.card (Q × Γ × Γ × Q) < Fintype.card (Fin (P₂ + 1)) := by
            simp [P₂, Nat.mul_assoc]
          obtain ⟨i, j, hij, hsigeq⟩ := Fintype.exists_ne_map_eq_of_card_lt sig hcard
          wlog hlt : i.val < j.val generalizing i j
          · exact this j i hij.symm hsigeq.symm (by omega)
          have hi := hspec i
          have hj := hspec j
          have hu_lt : uf i < uf j := by
            by_contra hge
            have h1 : uf j ≤ uf i := Nat.le_of_not_lt hge
            rcases lt_or_eq_of_le h1 with hlt' | heq'
            · have := hj.2.2.2.2.2.2.1 (uf i) hlt' (Nat.le_of_lt hi.2.1)
              omega
            · have hhi := hi.2.2.2.2.1
              have hhj := hj.2.2.2.2.1
              rw [heq'] at hhj; omega
          have hv_lt : vf j < vf i := by
            by_contra hge
            have h1 : vf i ≤ vf j := Nat.le_of_not_lt hge
            rcases lt_or_eq_of_le h1 with hlt' | heq'
            · have := hj.2.2.2.2.2.2.2 (vf i) (Nat.le_of_lt hi.2.2.1) hlt'
              omega
            · have hhi := hi.2.2.2.2.2.1
              have hhj := hj.2.2.2.2.2.1
              rw [heq'] at hhi; omega
          have hdeep_i : ∀ t, uf i < t → t < vf i → tr.ht (uf i) < tr.ht t := by
            intro t ht1 ht2
            by_cases hle : t ≤ tstar
            · have := hi.2.2.2.2.2.2.1 t ht1 hle; omega
            · have := hi.2.2.2.2.2.2.2 t (by omega) ht2; omega
          have hdeep_j : ∀ t, uf j < t → t < vf j → tr.ht (uf j) < tr.ht t := by
            intro t ht1 ht2
            by_cases hle : t ≤ tstar
            · have := hj.2.2.2.2.2.2.1 t ht1 hle; omega
            · have := hj.2.2.2.2.2.2.2 t (by omega) ht2; omega
          have hq_eq : (tr.cfg (uf i)).state = (tr.cfg (uf j)).state := congrArg Prod.fst hsigeq
          have hr_eq : (tr.cfg (vf i)).state = (tr.cfg (vf j)).state :=
            congrArg (fun p => p.2.2.2) hsigeq
          have hhs : (tr.cfg (uf i)).stack.head? = (tr.cfg (uf j)).stack.head? := by
            rw [List.head?_eq_some_head (hne_u i), List.head?_eq_some_head (hne_u j)]
            exact congrArg (fun p => some p.2.1) hsigeq
          have hht : (tr.cfg (vf i)).stack.head? = (tr.cfg (vf j)).stack.head? := by
            rw [List.head?_eq_some_head (hne_v i), List.head?_eq_some_head (hne_v j)]
            exact congrArg (fun p => some p.2.2.1) hsigeq
          exact tr.pump_of_nested hbin hi.1 hu_lt (lt_trans hj.2.1 hj.2.2.1) hv_lt hi.2.2.2.1 hb
            (by omega) (by omega) (by omega) hdeep_i hdeep_j hq_eq hr_eq hhs hht
            hinp_end hinp_b (hseg_sub_le (uf i) (vf i) hi.1 (by omega) hi.2.2.2.1)

end Papers.arxiv_2309_02753
