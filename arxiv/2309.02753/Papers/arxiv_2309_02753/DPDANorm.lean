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

public import CslibFrontier.Computability.Automata.DPDA.Basic
public import CslibFrontier.Computability.Languages.DeterministicContextFree
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Deterministic Pushdown Automaton Run API and Binary-Push Normalization

This module provides deterministic multi-step run lemmas, input-suffix / stack-bottom invariance,
`ε`-cycle divergence, and binary-push sentinel-bottom normalization for `Cslib.Automata.DPDA`,
supporting the unconditional proof of Yu's DCFL pumping lemma (`main.tex:407-421`) in
`Papers/arxiv_2309_02753/DCFLPumping.lean`.

## Main definitions

* `dpdaRun`: Deterministic `n`-step execution of a `Cslib.Automata.DPDA`.
* `BinState`, `toBinPush`: Language-preserving normalization of any finite `DPDA` to a finite
  `DPDA` whose every move has `replacement.length ≤ 2` and which never pops its bottom sentinel
  `none : Option Γ`.

## Main results

* `dpdaRun_append_invariant` and `dpdaRun_drop_suffix`: Stack-bottom and input-suffix invariance
  for bounded-depth DPDA subcomputations.
* `dpda_no_eps_push_cycle`: An `ε`-run returning to the same `(state, top)` on a taller stack
  cannot occur before an unread input symbol is consumed.
* `toBinPush_language`, `toBinPush_binary`, `toBinPush_sentinel`: Correctness and structural
  invariants of binary-push normalization.

## References

* S. Yu, *A pumping lemma for deterministic context-free languages*, Information Processing Letters
  31 (1989), 47–51.
* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

open Cslib.Automata

/-! ### Multi-step deterministic DPDA runs -/

/-- Execute a `DPDA` deterministically for `n` steps from configuration `c`. -/
def dpdaRun {Q α Γ : Type*} (M : DPDA Q α Γ) : ℕ → DPDA.Config Q α Γ → Option (DPDA.Config Q α Γ)
  | 0, c => some c
  | n + 1, c => (M.step? c).bind (dpdaRun M n)

theorem dpdaRun_zero {Q α Γ : Type*} (M : DPDA Q α Γ) (c : DPDA.Config Q α Γ) :
    dpdaRun M 0 c = some c := by rfl

theorem dpdaRun_succ {Q α Γ : Type*} (M : DPDA Q α Γ) (n : ℕ) (c : DPDA.Config Q α Γ) :
    dpdaRun M (n + 1) c = (M.step? c).bind (dpdaRun M n) := by rfl

theorem dpdaRun_add {Q α Γ : Type*} (M : DPDA Q α Γ) (m n : ℕ) (c : DPDA.Config Q α Γ) :
    dpdaRun M (m + n) c = (dpdaRun M m c).bind (dpdaRun M n) := by
  induction m generalizing c with
  | zero => simp [dpdaRun_zero]
  | succ m ih =>
    rw [Nat.succ_add, dpdaRun_succ, dpdaRun_succ]
    cases h : M.step? c with
    | none => simp
    | some c₁ => simp [ih]

theorem dpdaRun_succ' {Q α Γ : Type*} (M : DPDA Q α Γ) (n : ℕ) (c : DPDA.Config Q α Γ) :
    dpdaRun M (n + 1) c = (dpdaRun M n c).bind M.step? := by
  rw [dpdaRun_add]
  cases dpdaRun M n c <;> simp [dpdaRun]

theorem dpdaRun_le_isSome {Q α Γ : Type*} {M : DPDA Q α Γ} {c d : DPDA.Config Q α Γ} {n j : ℕ}
    (hn : dpdaRun M n c = some d) (hj : j ≤ n) :
    ∃ e, dpdaRun M j c = some e ∧ dpdaRun M (n - j) e = some d := by
  have heq : n = j + (n - j) := by omega
  rw [heq, dpdaRun_add] at hn
  cases h : dpdaRun M j c with
  | none => simp [h] at hn
  | some e =>
    rw [h, Option.bind_some] at hn
    exact ⟨e, rfl, hn⟩

theorem dpdaSteps_of_run {Q α Γ : Type*} {M : DPDA Q α Γ} {n : ℕ} {c d : DPDA.Config Q α Γ}
    (h : dpdaRun M n c = some d) :
    Relation.ReflTransGen M.Step c d := by
  induction n generalizing c with
  | zero =>
    simp only [dpdaRun_zero, Option.some.injEq] at h
    subst h
    exact .refl
  | succ n ih =>
    rw [dpdaRun_succ] at h
    cases hs : M.step? c with
    | none => simp [hs] at h
    | some c₁ =>
      rw [hs, Option.bind_some] at h
      exact .head hs (ih h)

theorem exists_dpdaRun_of_steps {Q α Γ : Type*} {M : DPDA Q α Γ} {c d : DPDA.Config Q α Γ}
    (h : Relation.ReflTransGen M.Step c d) :
    ∃ n, dpdaRun M n c = some d := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | @head c₁ c₂ hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [dpdaRun_succ, hs, Option.bind_some, hn]⟩

theorem dpdaStep_input_suffix {Q α Γ : Type*} {M : DPDA Q α Γ} {c d : DPDA.Config Q α Γ}
    (h : M.step? c = some d) :
    d.input = c.input ∨ ∃ a, c.input = a :: d.input := by
  rcases c with ⟨q, inp, stk⟩
  cases stk with
  | nil => simp [DPDA.step?] at h
  | cons γ tail =>
    simp only [DPDA.step?] at h
    cases he : M.transition q γ none with
    | some mv =>
      simp only [he, Option.some.injEq] at h
      subst h
      exact Or.inl rfl
    | none =>
      rw [he] at h
      cases inp with
      | nil => simp at h
      | cons a rest =>
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨mv, _, rfl⟩
        exact Or.inr ⟨a, rfl⟩

theorem dpdaRun_input_suffix {Q α Γ : Type*} {M : DPDA Q α Γ} {n : ℕ} {c d : DPDA.Config Q α Γ}
    (h : dpdaRun M n c = some d) :
    ∃ u : List α, c.input = u ++ d.input ∧ u.length ≤ n := by
  induction n generalizing c with
  | zero =>
    simp only [dpdaRun_zero, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, le_rfl⟩
  | succ n ih =>
    rw [dpdaRun_succ] at h
    cases hs : M.step? c with
    | none => simp [hs] at h
    | some c₁ =>
      rw [hs, Option.bind_some] at h
      obtain ⟨u, hu, hlen⟩ := ih h
      rcases dpdaStep_input_suffix hs with heq | ⟨a, ha⟩
      · exact ⟨u, by rw [← heq, hu], by omega⟩
      · exact ⟨a :: u, by rw [ha, hu, List.cons_append], by simpa using Nat.succ_le_succ hlen⟩

theorem dpdaRun_input_length_le {Q α Γ : Type*} {M : DPDA Q α Γ} {n : ℕ}
    {c d : DPDA.Config Q α Γ} (h : dpdaRun M n c = some d) :
    d.input.length ≤ c.input.length := by
  obtain ⟨u, hu, _⟩ := dpdaRun_input_suffix h
  rw [hu, List.length_append]
  omega

/-! ### Stack-bottom and input-suffix invariance -/

theorem dpdaStep_append_invariant {Q α Γ : Type*} {M : DPDA Q α Γ}
    {q q' : Q} {u u' suf : List α} {top top' bot : List Γ}
    (h : M.step? ⟨q, u, top⟩ = some ⟨q', u', top'⟩) :
    M.step? ⟨q, u ++ suf, top ++ bot⟩ = some ⟨q', u' ++ suf, top' ++ bot⟩ := by
  cases top with
  | nil => simp [DPDA.step?] at h
  | cons γ tail =>
    simp only [DPDA.step?] at h
    cases he : M.transition q γ none with
    | some mv =>
      simp only [he, Option.some.injEq, DPDA.Config.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp [DPDA.step?, he, List.append_assoc]
    | none =>
      rw [he] at h
      cases u with
      | nil => simp at h
      | cons a rest =>
        simp only [Option.map_eq_some_iff, DPDA.Config.mk.injEq] at h
        rcases h with ⟨mv, hmv, rfl, rfl, rfl⟩
        simp [DPDA.step?, he, hmv, List.append_assoc]

/-- Any DPDA run from `⟨q, u, top⟩` to `⟨q', u', top'⟩` remains valid when arbitrary unread input
suffix `suf` and arbitrary lower stack `bot` are appended. -/
theorem dpdaRun_append_invariant {Q α Γ : Type*} {M : DPDA Q α Γ} {n : ℕ}
    {q q' : Q} {u u' suf : List α} {top top' bot : List Γ}
    (h : dpdaRun M n ⟨q, u, top⟩ = some ⟨q', u', top'⟩) :
    dpdaRun M n ⟨q, u ++ suf, top ++ bot⟩ = some ⟨q', u' ++ suf, top' ++ bot⟩ := by
  induction n generalizing q u top with
  | zero =>
    simp only [dpdaRun_zero, Option.some.injEq, DPDA.Config.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  | succ n ih =>
    rw [dpdaRun_succ] at h
    cases hs : M.step? ⟨q, u, top⟩ with
    | none => simp [hs] at h
    | some c₁ =>
      rcases c₁ with ⟨q₁, u₁, top₁⟩
      rw [hs, Option.bind_some] at h
      rw [dpdaRun_succ, dpdaStep_append_invariant hs, Option.bind_some]
      exact ih h

/-- Prefix extraction: if a DPDA run consumes `u` (leaving `suf`) while staying strictly taller
than `bot` before every step, then the exact same `n` steps execute on `⟨q, u, top⟩` alone,
leaving `top'` with `s' = top' ++ bot`. -/
theorem dpdaRun_drop_suffix {Q α Γ : Type*} {M : DPDA Q α Γ} {n : ℕ}
    {q q' : Q} {u suf : List α} {top bot s' : List Γ}
    (h : dpdaRun M n ⟨q, u ++ suf, top ++ bot⟩ = some ⟨q', suf, s'⟩)
    (hdeep : ∀ j < n, ∀ c, dpdaRun M j ⟨q, u ++ suf, top ++ bot⟩ = some c →
      bot.length < c.stack.length) :
    ∃ top' : List Γ, s' = top' ++ bot ∧ dpdaRun M n ⟨q, u, top⟩ = some ⟨q', [], top'⟩ := by
  induction n generalizing q u top with
  | zero =>
    simp only [dpdaRun_zero, Option.some.injEq, DPDA.Config.mk.injEq] at h
    rcases h with ⟨rfl, hu, rfl⟩
    have hunil : u = [] := by
      have := congrArg List.length hu
      simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hunil
    exact ⟨top, rfl, rfl⟩
  | succ n ih =>
    have htop_ne : top ≠ [] := by
      have h0 := hdeep 0 (Nat.zero_lt_succ n) ⟨q, u ++ suf, top ++ bot⟩ rfl
      simp only [List.length_append] at h0
      intro hnil
      simp [hnil] at h0
    cases top with
    | nil => exact absurd rfl htop_ne
    | cons γ rest =>
      rw [dpdaRun_succ] at h
      simp only [List.cons_append, DPDA.step?] at h
      cases he : M.transition q γ none with
      | some mv =>
        simp only [he, Option.bind_some] at h
        have hstep0 : M.step? ⟨q, u, γ :: rest⟩ = some ⟨mv.state, u, mv.replacement ++ rest⟩ := by
          simp [DPDA.step?, he]
        have hdeep' : ∀ j < n, ∀ c,
            dpdaRun M j ⟨mv.state, u ++ suf, (mv.replacement ++ rest) ++ bot⟩ = some c →
            bot.length < c.stack.length := by
          intro j hj c hc
          apply hdeep (j + 1) (Nat.succ_lt_succ hj) c
          rw [dpdaRun_succ, List.cons_append]
          simp only [DPDA.step?, he, Option.bind_some]
          simpa [List.append_assoc] using hc
        obtain ⟨top', hs', hrun'⟩ := ih (by simpa [List.append_assoc] using h) hdeep'
        exact ⟨top', hs', by rw [dpdaRun_succ, hstep0, Option.bind_some, hrun']⟩
      | none =>
        rw [he] at h
        cases u with
        | nil =>
          exfalso
          simp only [List.nil_append] at h
          cases suf with
          | nil => simp at h
          | cons a suf' =>
            cases hm : M.transition q γ (some a) with
            | none => simp [hm] at h
            | some mv =>
              simp only [hm, Option.map_some, Option.bind_some] at h
              have hle := dpdaRun_input_length_le h
              simp only [List.length_cons] at hle
              omega
        | cons a u₁ =>
          simp only [List.cons_append] at h
          cases hm : M.transition q γ (some a) with
          | none => simp [hm] at h
          | some mv =>
            simp only [hm, Option.map_some, Option.bind_some] at h
            have hstep0 : M.step? ⟨q, a :: u₁, γ :: rest⟩ =
                some ⟨mv.state, u₁, mv.replacement ++ rest⟩ := by
              simp [DPDA.step?, he, hm]
            have hdeep' : ∀ j < n, ∀ c,
                dpdaRun M j ⟨mv.state, u₁ ++ suf, (mv.replacement ++ rest) ++ bot⟩ = some c →
                bot.length < c.stack.length := by
              intro j hj c hc
              apply hdeep (j + 1) (Nat.succ_lt_succ hj) c
              rw [dpdaRun_succ, List.cons_append, List.cons_append]
              simp only [DPDA.step?, he, hm, Option.map_some, Option.bind_some]
              simpa [List.append_assoc] using hc
            obtain ⟨top', hs', hrun'⟩ := ih (by simpa [List.append_assoc] using h) hdeep'
            exact ⟨top', hs', by rw [dpdaRun_succ, hstep0, Option.bind_some, hrun']⟩

/-- Iterated `ε`-loop divergence: if `M` performs `k ≥ 1` `ε`-steps from `⟨q, [], [γ]⟩` to
`⟨q, [], γ :: extra⟩`, then starting from `⟨q, suf, γ :: bot⟩` it never consumes any symbol of
`suf`. Consequently, if `suf ≠ []`, no run from `⟨q, suf, γ :: bot⟩` can reach `input = []`. -/
theorem dpda_no_eps_push_cycle {Q α Γ : Type*} {M : DPDA Q α Γ}
    {q : Q} {γ : Γ} {extra bot : List Γ} {suf : List α} {k : ℕ} (hk : 0 < k) (hsuf : suf ≠ [])
    (hcyc : dpdaRun M k ⟨q, [], [γ]⟩ = some ⟨q, [], γ :: extra⟩) :
    ∀ t qf sf, dpdaRun M t ⟨q, suf, γ :: bot⟩ ≠ some ⟨qf, [], sf⟩ := by
  have hiter : ∀ m : ℕ, ∃ acc : List Γ,
      dpdaRun M (m * k) ⟨q, suf, γ :: bot⟩ = some ⟨q, suf, γ :: acc⟩ := by
    intro m
    induction m with
    | zero => exact ⟨bot, by simp [dpdaRun]⟩
    | succ m ih =>
      obtain ⟨acc, hacc⟩ := ih
      have hstep := dpdaRun_append_invariant (suf := suf) (bot := acc) hcyc
      refine ⟨extra ++ acc, ?_⟩
      rw [Nat.succ_mul, dpdaRun_add, hacc, Option.bind_some]
      simpa [List.cons_append] using hstep
  intro t qf sf ht
  let m := t / k
  let r := t % k
  have hr : r < k := Nat.mod_lt t hk
  have htr : t = m * k + r := by
    have hdiv := Nat.div_add_mod t k
    rw [Nat.mul_comm] at hdiv
    exact hdiv.symm
  obtain ⟨acc, hacc⟩ := hiter m
  rw [htr, dpdaRun_add, hacc, Option.bind_some] at ht
  have hstep := dpdaRun_append_invariant (suf := suf) (bot := acc) hcyc
  obtain ⟨c_r, hcr, hrem⟩ := dpdaRun_le_isSome hstep (Nat.le_of_lt hr)
  have heq : c_r = ⟨qf, [], sf⟩ := Option.some.inj (hcr.symm.trans ht)
  have hrem' : dpdaRun M (k - r) c_r = some ⟨q, suf, γ :: (extra ++ acc)⟩ := by
    simpa [List.cons_append] using hrem
  rw [heq] at hrem'
  have hle := dpdaRun_input_length_le hrem'
  simp only [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hle
  exact hsuf hle

/-! ### Binary-push, sentinel-bottom DPDA normalization -/

/-- State space of the binary-push sentinel-bottom normalization of a finite `DPDA`. -/
inductive BinState (Q Γ : Type*) (K : ℕ) where
  | start0
  | ready (q : Q)
  | push (q : Q) (buf : { l : List Γ // 1 ≤ l.length ∧ l.length ≤ K })

/-- Helper embedding showing `{ l : List Γ // 1 ≤ l.length ∧ l.length ≤ K }` is finite. -/
private def boundedListEmbed (Γ : Type*) (K : ℕ) :
    { l : List Γ // 1 ≤ l.length ∧ l.length ≤ K } ↪ Σ n : Fin (K + 1), Fin n.val → Γ where
  toFun s := ⟨⟨s.1.length, Nat.lt_succ_of_le s.2.2⟩, fun i => s.1[i]⟩
  inj' a b h := by
    rcases a with ⟨la, ha1, ha2⟩
    rcases b with ⟨lb, hb1, hb2⟩
    apply Subtype.ext
    dsimp only at h
    have hlen : la.length = lb.length := by
      have hfst := congrArg Sigma.fst h
      exact congrArg Fin.val hfst
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have hf : ∀ (n₁ n₂ : Fin (K + 1)) (f₁ : Fin n₁.val → Γ) (f₂ : Fin n₂.val → Γ),
        (⟨n₁, f₁⟩ : Σ n : Fin (K + 1), Fin n.val → Γ) = ⟨n₂, f₂⟩ →
        ∀ (i : ℕ) (h1 : i < n₁.val) (h2 : i < n₂.val), f₁ ⟨i, h1⟩ = f₂ ⟨i, h2⟩ := by
      intro n₁ n₂ f₁ f₂ heq i h1 h2
      cases heq
      rfl
    exact hf _ _ _ _ h i hi1 hi2

instance {Q Γ : Type*} {K : ℕ} [Finite Q] [Finite Γ] : Finite (BinState Q Γ K) := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype Γ := Fintype.ofFinite Γ
  let e : BinState Q Γ K ↪ Unit ⊕ Q ⊕ (Q × (Σ n : Fin (K + 1), Fin n.val → Γ)) :=
    { toFun := fun
        | .start0 => Sum.inl ()
        | .ready q => Sum.inr (Sum.inl q)
        | .push q b => Sum.inr (Sum.inr (q, boundedListEmbed Γ K b))
      inj' := fun a b h => by
        cases a <;> cases b <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
          reduceCtorEq] at h
        · rfl
        · exact congrArg BinState.ready h
        · rcases h with ⟨rfl, hb⟩
          exact congrArg (BinState.push _) ((boundedListEmbed Γ K).injective hb) }
  exact Finite.of_injective e e.injective

/-- Maximum replacement length across all transitions of a finite `DPDA`. -/
noncomputable def maxReplLen {Q α Γ : Type*} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : DPDA Q α Γ) : ℕ :=
  (Finset.univ : Finset (Q × Γ × Option α)).sup fun p =>
    match M.transition p.1 p.2.1 p.2.2 with
    | none => 0
    | some mv => mv.replacement.length

private theorem repl_length_le_maxReplLen {Q α Γ : Type*} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : DPDA Q α Γ) {q : Q} {γ : Γ} {opt : Option α} {mv : DPDA.Move Q Γ}
    (h : M.transition q γ opt = some mv) :
    mv.replacement.length ≤ maxReplLen M := by
  have hle : (match M.transition q γ opt with | none => 0 | some m => m.replacement.length) ≤
      maxReplLen M :=
    Finset.le_sup (f := fun p : Q × Γ × Option α =>
      match M.transition p.1 p.2.1 p.2.2 with | none => 0 | some m => m.replacement.length)
      (Finset.mem_univ (q, γ, opt))
  simpa [h] using hle

/-- Binary-push sentinel-bottom normalization of a finite `DPDA`. Every transition has
`replacement.length ≤ 2`, and `none : Option Γ` acts as a never-popped bottom sentinel. -/
noncomputable def toBinPush {Q α Γ : Type*} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : DPDA Q α Γ) : DPDA (BinState Q Γ (maxReplLen M)) α (Option Γ) where
  start := .start0
  bottom := none
  accept := { s | ∃ q ∈ M.accept, s = .ready q }
  transition s g opt :=
    match s, g, opt with
    | .start0, none, none => some ⟨.ready M.start, [some M.bottom, none]⟩
    | .ready q, some γ, opt =>
      match M.transition q γ opt with
      | none => none
      | some mv =>
        if mv.replacement.length ≤ 2 then
          some ⟨.ready mv.state, mv.replacement.map some⟩
        else
          match mv.replacement.reverse with
          | [] => none
          | last :: rest =>
            if hrest : 1 ≤ rest.length ∧ rest.length ≤ maxReplLen M then
              some ⟨.push mv.state ⟨rest, hrest⟩, [some last]⟩
            else
              none
    | .push q ⟨buf, hbuf⟩, some γ, none =>
      match buf with
      | [] => none
      | [g₀] => some ⟨.ready q, [some g₀, some γ]⟩
      | g₀ :: g₁ :: rest =>
        some ⟨.push q ⟨g₁ :: rest, ⟨by simp, by
          have := hbuf.2; simp only [List.length_cons] at this ⊢; omega⟩⟩,
          [some g₀, some γ]⟩
    | _, _, _ => none
  epsilon_exclusive := by
    intro s g a hsome
    cases s with
    | start0 =>
      cases g <;> rfl
    | push q b =>
      rcases b with ⟨buf, hbuf⟩
      cases g <;> rfl
    | ready q =>
      cases g with
      | none => simp at hsome
      | some γ =>
        have hM : (M.transition q γ none).isSome := by
          cases hd : M.transition q γ none with
          | none => simp [hd] at hsome
          | some _ => rfl
        have hnone := M.epsilon_exclusive q γ a hM
        simp [hnone]

theorem toBinPush_binary {Q α Γ : Type*} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : DPDA Q α Γ) {s : BinState Q Γ (maxReplLen M)} {g : Option Γ} {opt : Option α}
    {mv : DPDA.Move (BinState Q Γ (maxReplLen M)) (Option Γ)}
    (h : (toBinPush M).transition s g opt = some mv) :
    mv.replacement.length ≤ 2 := by
  cases s with
  | start0 =>
    cases g <;> cases opt <;> simp only [toBinPush, Option.some.injEq, reduceCtorEq] at h
    subst h
    simp
  | ready q =>
    cases g with
    | none => simp [toBinPush] at h
    | some γ =>
      simp only [toBinPush] at h
      cases hd : M.transition q γ opt with
      | none => simp [hd] at h
      | some m =>
        rw [hd] at h
        dsimp only at h
        by_cases hle : m.replacement.length ≤ 2
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          subst h
          simpa using hle
        · simp only [hle, ↓reduceIte] at h
          cases hrev : m.replacement.reverse with
          | nil => simp [hrev] at h
          | cons last rest =>
            rw [hrev] at h
            dsimp only at h
            by_cases hr : 1 ≤ rest.length ∧ rest.length ≤ maxReplLen M
            · simp only [hr.1, hr.2, and_self, ↓reduceDIte, Option.some.injEq] at h
              subst h
              simp
            · simp [hr] at h
  | push q b =>
    rcases b with ⟨buf, hbuf⟩
    cases g with
    | none => cases opt <;> simp [toBinPush] at h
    | some γ =>
      cases opt with
      | some _ => simp [toBinPush] at h
      | none =>
        cases buf with
        | nil => simp [toBinPush] at h
        | cons g₀ gs =>
          cases gs with
          | nil =>
            simp only [toBinPush, Option.some.injEq] at h
            subst h; simp
          | cons g₁ rest =>
            simp only [toBinPush, Option.some.injEq] at h
            subst h; simp

theorem toBinPush_sentinel {Q α Γ : Type*} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : DPDA Q α Γ) {s : BinState Q Γ (maxReplLen M)} {g : Option Γ} {opt : Option α}
    {mv : DPDA.Move (BinState Q Γ (maxReplLen M)) (Option Γ)}
    (hs : s ≠ .start0)
    (h : (toBinPush M).transition s g opt = some mv) :
    g ≠ none ∧ mv.state ≠ .start0 ∧ ∀ x ∈ mv.replacement, x ≠ none := by
  cases s with
  | start0 => exact absurd rfl hs
  | ready q =>
    cases g with
    | none => simp [toBinPush] at h
    | some γ =>
      simp only [toBinPush] at h
      cases hd : M.transition q γ opt with
      | none => simp [hd] at h
      | some m =>
        rw [hd] at h
        dsimp only at h
        by_cases hle : m.replacement.length ≤ 2
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          subst h
          refine ⟨by simp, (fun h' => by cases h'), fun x hx => ?_⟩
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
          simp
        · simp only [hle, ↓reduceIte] at h
          cases hrev : m.replacement.reverse with
          | nil => simp [hrev] at h
          | cons last rest =>
            rw [hrev] at h
            dsimp only at h
            by_cases hr : 1 ≤ rest.length ∧ rest.length ≤ maxReplLen M
            · simp only [hr.1, hr.2, and_self, ↓reduceDIte, Option.some.injEq] at h
              subst h
              exact ⟨by simp, (fun h' => by cases h'), fun x hx => by simp at hx; simp [hx]⟩
            · simp [hr] at h
  | push q b =>
    rcases b with ⟨buf, hbuf⟩
    cases g with
    | none => cases opt <;> simp [toBinPush] at h
    | some γ =>
      cases opt with
      | some _ => simp [toBinPush] at h
      | none =>
        cases buf with
        | nil => simp [toBinPush] at h
        | cons g₀ gs =>
          cases gs with
          | nil =>
            simp only [toBinPush, Option.some.injEq] at h
            subst h
            exact ⟨by simp, (fun h' => by cases h'), fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> simp⟩
          | cons g₁ rest =>
            simp only [toBinPush, Option.some.injEq] at h
            subst h
            exact ⟨by simp, (fun h' => by cases h'), fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> simp⟩

private theorem toBinPush_drain {Q α Γ : Type*} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : DPDA Q α Γ) (q : Q) (buf : List Γ) (h1 : 1 ≤ buf.length)
    (h2 : buf.length ≤ maxReplLen M) (inp : List α) (top : Γ) (tail : List (Option Γ)) :
    dpdaRun (toBinPush M) buf.length
      ⟨.push q ⟨buf, h1, h2⟩, inp, some top :: tail⟩ =
      some ⟨.ready q, inp, buf.reverse.map some ++ some top :: tail⟩ ∧
    ∀ j < buf.length, ∀ c,
      dpdaRun (toBinPush M) j ⟨.push q ⟨buf, h1, h2⟩, inp, some top :: tail⟩ = some c →
        ∀ r, c.state ≠ .ready r := by
  induction buf generalizing top tail with
  | nil => simp at h1
  | cons g₀ gs ih =>
    cases gs with
    | nil =>
      refine ⟨?_, ?_⟩
      · simp [dpdaRun, DPDA.step?, toBinPush]
      · intro j hj c hc r
        have hj0 : j = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hj; exact hj
        subst hj0
        simp only [dpdaRun_zero, Option.some.injEq] at hc
        subst hc
        intro h; cases h
    | cons g₁ rest =>
      have h1' : 1 ≤ (g₁ :: rest).length := by simp
      have h2' : (g₁ :: rest).length ≤ maxReplLen M := by
        simp only [List.length_cons] at h2 ⊢; omega
      have hstep : (toBinPush M).step?
          ⟨.push q ⟨g₀ :: g₁ :: rest, h1, h2⟩, inp, some top :: tail⟩ =
          some ⟨.push q ⟨g₁ :: rest, h1', h2'⟩, inp, some g₀ :: some top :: tail⟩ := by
        simp [DPDA.step?, toBinPush]
      obtain ⟨hrun, hne⟩ := ih h1' h2' g₀ (some top :: tail)
      constructor
      · change dpdaRun (toBinPush M) ((g₁ :: rest).length + 1) _ = _
        rw [dpdaRun_succ, hstep, Option.bind_some, hrun]
        simp [List.reverse_cons, List.append_assoc]
      · intro j hj c hc r
        cases j with
        | zero =>
          simp only [dpdaRun_zero, Option.some.injEq] at hc
          subst hc; intro h; cases h
        | succ j' =>
          rw [dpdaRun_succ, hstep, Option.bind_some] at hc
          exact hne j' (Nat.lt_of_succ_lt_succ hj) c hc r

private theorem toBinPush_sim_step {Q α Γ : Type*} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : DPDA Q α Γ) {q q' : Q} {inp inp' : List α} {stk stk' : List Γ}
    (h : M.Step ⟨q, inp, stk⟩ ⟨q', inp', stk'⟩) :
    ∃ k ≥ 1,
      dpdaRun (toBinPush M) k ⟨.ready q, inp, stk.map some ++ [none]⟩ =
        some ⟨.ready q', inp', stk'.map some ++ [none]⟩ ∧
      ∀ j, 0 < j → j < k → ∀ c,
        dpdaRun (toBinPush M) j ⟨.ready q, inp, stk.map some ++ [none]⟩ = some c →
          ∀ r, c.state ≠ .ready r := by
  cases stk with
  | nil => simp [DPDA.Step, DPDA.step?] at h
  | cons γ tail =>
    have hcase : ∀ (opt : Option α) (inp₁ : List α) (mv : DPDA.Move Q Γ),
        M.transition q γ opt = some mv →
        (opt = none → inp₁ = inp) →
        (∀ a, opt = some a → inp = a :: inp₁ ∧ M.transition q γ none = none) →
        q' = mv.state → inp' = inp₁ → stk' = mv.replacement ++ tail →
        ∃ k ≥ 1,
          dpdaRun (toBinPush M) k ⟨.ready q, inp, some γ :: (tail.map some ++ [none])⟩ =
            some ⟨.ready q', inp', stk'.map some ++ [none]⟩ ∧
          ∀ j, 0 < j → j < k → ∀ c,
            dpdaRun (toBinPush M) j ⟨.ready q, inp, some γ :: (tail.map some ++ [none])⟩ = some c →
              ∀ r, c.state ≠ .ready r := by
      intro opt inp₁ mv htr hopt_none hopt_some rfl rfl rfl
      have hstep_bin : ∀ (mvB : DPDA.Move (BinState Q Γ (maxReplLen M)) (Option Γ)),
          (toBinPush M).transition (.ready q) (some γ) opt = some mvB →
          (toBinPush M).step? ⟨.ready q, inp, some γ :: (tail.map some ++ [none])⟩ =
            some ⟨mvB.state, inp', mvB.replacement ++ (tail.map some ++ [none])⟩ := by
        intro mvB hmvB
        cases opt with
        | none =>
          have := hopt_none rfl
          subst this
          exact DPDA.step_of_epsilon hmvB
        | some a =>
          obtain ⟨rfl, _⟩ := hopt_some a rfl
          exact DPDA.step_of_symbol hmvB
      by_cases hle : mv.replacement.length ≤ 2
      · have hmvB : (toBinPush M).transition (.ready q) (some γ) opt =
            some ⟨.ready mv.state, mv.replacement.map some⟩ := by
          simp [toBinPush, htr, hle]
        refine ⟨1, le_rfl, ?_, fun j hj1 hj2 => by omega⟩
        rw [dpdaRun_succ, hstep_bin _ hmvB, Option.bind_some, dpdaRun_zero]
        simp [List.map_append, List.append_assoc]
      · cases hrev : mv.replacement.reverse with
        | nil =>
          have := congrArg List.length hrev
          simp only [List.length_reverse, List.length_nil] at this
          omega
        | cons last rest =>
          have hrevlen : rest.length + 1 = mv.replacement.length := by
            have := congrArg List.length hrev
            simpa using this.symm
          have hK := repl_length_le_maxReplLen M htr
          have hrest : 1 ≤ rest.length ∧ rest.length ≤ maxReplLen M := ⟨by omega, by omega⟩
          have hmvB : (toBinPush M).transition (.ready q) (some γ) opt =
              some ⟨.push mv.state ⟨rest, hrest⟩, [some last]⟩ := by
            simp [toBinPush, htr, hle, hrev, hrest]
          have hs1 := hstep_bin _ hmvB
          obtain ⟨hdrain, hne⟩ := toBinPush_drain M mv.state rest hrest.1 hrest.2 inp' last
            (tail.map some ++ [none])
          refine ⟨rest.length + 1, by omega, ?_, ?_⟩
          · rw [dpdaRun_succ, hs1, Option.bind_some]
            simp only [List.singleton_append]
            rw [hdrain]
            congr 1
            congr 1
            have hrev' : rest.reverse ++ [last] = mv.replacement := by
              have := congrArg List.reverse hrev
              simpa [List.reverse_cons] using this.symm
            rw [← hrev', List.map_append, List.map_append]
            simp [List.append_assoc]
          · intro j hj1 hj2 c hc r
            cases j with
            | zero => omega
            | succ j' =>
              rw [dpdaRun_succ, hs1, Option.bind_some] at hc
              exact hne j' (Nat.lt_of_succ_lt_succ hj2) c (by simpa using hc) r
    simp only [DPDA.Step, DPDA.step?] at h
    cases he : M.transition q γ none with
    | some mv =>
      simp only [he, Option.some.injEq, DPDA.Config.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simpa using hcase none inp mv he (fun _ => rfl) (fun _ h => nomatch h) rfl rfl rfl
    | none =>
      rw [he] at h
      cases inp with
      | nil => simp at h
      | cons a rest =>
        simp only [Option.map_eq_some_iff, DPDA.Config.mk.injEq] at h
        rcases h with ⟨mv, hmv, rfl, rfl, rfl⟩
        simpa using hcase (some a) rest mv hmv (fun h => nomatch h)
          (fun _ h => ⟨by cases h; rfl, he⟩) rfl rfl rfl

theorem toBinPush_language {Q α Γ : Type*} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : DPDA Q α Γ) :
    Acceptor.language (toBinPush M) = Acceptor.language M := by
  refine Language.ext fun w => ?_
  rw [Acceptor.mem_language, Acceptor.mem_language, DPDA.accepts_iff, DPDA.accepts_iff]
  have hstep0 : (toBinPush M).step? ((toBinPush M).initial w) =
      some ⟨.ready M.start, w, [some M.bottom, none]⟩ := by
    simp [DPDA.initial, DPDA.step?, toBinPush]
  constructor
  · rintro ⟨sf, ⟨qf, hqf, rfl⟩, stk_f, hsteps⟩
    obtain ⟨T, hT⟩ := exists_dpdaRun_of_steps hsteps
    cases T with
    | zero =>
      simp only [dpdaRun_zero, Option.some.injEq] at hT
      have hst := congrArg DPDA.Config.state hT
      simp [DPDA.initial, toBinPush] at hst
    | succ T' =>
      rw [dpdaRun_succ, hstep0, Option.bind_some] at hT
      -- Strong induction on T' from any ready config `⟨.ready q, inp, stk.map some ++ [none]⟩`
      have hback : ∀ n (q : Q) (inp : List α) (stk : List Γ),
          dpdaRun (toBinPush M) n ⟨.ready q, inp, stk.map some ++ [none]⟩ =
            some ⟨.ready qf, [], stk_f⟩ →
          ∃ s', Relation.ReflTransGen M.Step ⟨q, inp, stk⟩ ⟨qf, [], s'⟩ := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro q inp stk hrun
          cases n with
          | zero =>
            simp only [dpdaRun_zero, Option.some.injEq, DPDA.Config.mk.injEq] at hrun
            rcases hrun with ⟨hq, hinp, _⟩
            cases hq
            subst hinp
            exact ⟨stk, .refl⟩
          | succ n' =>
            cases stk with
            | nil =>
              rw [dpdaRun_succ] at hrun
              cases inp <;> simp [DPDA.step?, toBinPush] at hrun
            | cons γ tail =>
              -- Show M must have a valid step from ⟨q, inp, γ :: tail⟩
              have hMstep : ∃ d, M.Step ⟨q, inp, γ :: tail⟩ d := by
                rw [dpdaRun_succ] at hrun
                cases hs : (toBinPush M).step? ⟨.ready q, inp, some γ :: (tail.map some ++ [none])⟩
                  with
                | none => simp [hs] at hrun
                | some c₁ =>
                  simp only [DPDA.step?] at hs
                  cases he : (toBinPush M).transition (.ready q) (some γ) none with
                  | some mvB =>
                    cases hMe : M.transition q γ none with
                    | none => simp [toBinPush, hMe] at he
                    | some mv => exact ⟨_, DPDA.step_of_epsilon hMe⟩
                  | none =>
                    rw [he] at hs
                    cases inp with
                    | nil => simp at hs
                    | cons a rest =>
                      cases ha : (toBinPush M).transition (.ready q) (some γ) (some a) with
                      | none => simp [ha] at hs
                      | some mvB =>
                        cases hMa : M.transition q γ (some a) with
                        | none => simp [toBinPush, hMa] at ha
                        | some mv => exact ⟨_, DPDA.step_of_symbol hMa⟩
              obtain ⟨⟨q₁, inp₁, stk₁⟩, hst⟩ := hMstep
              obtain ⟨k, hk1, hkrun, hkne⟩ := toBinPush_sim_step M hst
              have hk_le : k ≤ n' + 1 := by
                by_contra hlt
                have hlt' : n' + 1 < k := by omega
                obtain ⟨e, he, _⟩ := dpdaRun_le_isSome hkrun (Nat.le_of_lt hlt')
                have heq : e = ⟨.ready qf, [], stk_f⟩ := Option.some.inj (he.symm.trans hrun)
                exact hkne (n' + 1) (Nat.zero_lt_succ n') hlt' e he qf
                  (congrArg DPDA.Config.state heq)
              have hrem : dpdaRun (toBinPush M) (n' + 1 - k)
                  ⟨.ready q₁, inp₁, stk₁.map some ++ [none]⟩ = some ⟨.ready qf, [], stk_f⟩ := by
                have heq : n' + 1 = k + (n' + 1 - k) := by omega
                rw [heq, dpdaRun_add, hkrun, Option.bind_some] at hrun
                exact hrun
              obtain ⟨s', hs'⟩ := ih (n' + 1 - k) (by omega) q₁ inp₁ stk₁ hrem
              exact ⟨s', .head hst hs'⟩
      obtain ⟨s', hs'⟩ := hback T' M.start w [M.bottom] (by simpa using hT)
      exact ⟨qf, hqf, s', hs'⟩
  · rintro ⟨qf, hqf, stk_f, hsteps⟩
    have hfwd : ∀ {c : DPDA.Config Q α Γ},
        Relation.ReflTransGen M.Step c ⟨qf, [], stk_f⟩ →
        Relation.ReflTransGen (toBinPush M).Step
          ⟨.ready c.state, c.input, c.stack.map some ++ [none]⟩
          ⟨.ready qf, [], stk_f.map some ++ [none]⟩ := by
      intro c hst
      induction hst using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head c₁ c₂ hstep _ ih =>
        obtain ⟨k, _, hkrun, _⟩ := toBinPush_sim_step M hstep
        exact (dpdaSteps_of_run hkrun).trans ih
    have hrun := hfwd hsteps
    refine ⟨.ready qf, ⟨qf, hqf, rfl⟩, stk_f.map some ++ [none], ?_⟩
    exact Relation.ReflTransGen.head hstep0 (by simpa [DPDA.initial] using hrun)

theorem toBinPush_step_initial {Q α Γ : Type*} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : DPDA Q α Γ) (w : List α) :
    (toBinPush M).step? ((toBinPush M).initial w) =
      some ⟨.ready M.start, w, [some M.bottom, none]⟩ := by
  simp [DPDA.initial, DPDA.step?, toBinPush]

end Papers.arxiv_2309_02753
