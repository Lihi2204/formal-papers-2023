module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Forgetting 1-Limited Automata", arXiv:2307.16700, https://arxiv.org/abs/2307.16700, DOI:
   https://doi.org/10.4204/EPTCS.388.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2307_16700.Defs
public import Papers.arxiv_2307_16700.Landau

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import Papers.arxiv_2307_16700.DetPeriod
import Papers.arxiv_2307_16700.TransTable
import Papers.arxiv_2307_16700.UnaryTwoWay

/-!
# Converting Forgetting 1-Limited Automata to One-Way Automata

This module proves the two conversion upper-bound theorems of `arXiv:2307.16700`:

- **Theorem 1 (`th:upperBoundF-LA`, lines 407–412)**: every `n`-state `ForgettingLA` can be
  simulated by a `1NFA` (with a single start state) having at most `n * (5 * n ^ 2 + landau n) + 1`
  states (`fla_to_oneWayNFA`), and by a complete `1DFA` having at most
  `(2 ^ n - 1) * (5 * n ^ 2 + landau n) + 2` states (`fla_to_oneWayDFA`).
- **Theorem 7 (`th:upperBoundDF-LA`, lines 866–870)**: every deterministic `n`-state
  `ForgettingLA` (`M.IsDeterministic`) can be simulated by a complete `1DFA` having at most
  `n * (n + landau n) + 2` states (`dfla_to_oneWayDFA`).

## Main results

- `fla_to_oneWayNFA`: Theorem 1 (NFA upper bound).
- `fla_to_oneWayDFA`: Theorem 1 (DFA upper bound).
- `dfla_to_oneWayDFA`: Theorem 7 (deterministic DFA upper bound).
-/

public section

namespace Papers.arxiv_2307_16700

universe u v

variable {α : Type u} {Q : Type v}

/-! ### Helper index folding for ultimately periodic transition tables -/

private def foldIdx (B ℓ : ℕ) (m : ℕ) : ℕ :=
  if m ≤ B then m else B + 1 + (m - (B + 1)) % ℓ

private lemma foldIdx_bounds {B ℓ m : ℕ} (hℓ : 0 < ℓ) (hm : 1 ≤ m) :
    1 ≤ foldIdx B ℓ m ∧ foldIdx B ℓ m ≤ B + ℓ := by
  unfold foldIdx
  split_ifs with h
  · exact ⟨hm, by omega⟩
  · have hmod := Nat.mod_lt (m - (B + 1)) hℓ
    exact ⟨by omega, by omega⟩

private def foldFin (B ℓ : ℕ) (hℓ : 0 < ℓ) (m : ℕ) (hm : 1 ≤ m) : Fin (B + ℓ) :=
  ⟨foldIdx B ℓ m - 1, by have := foldIdx_bounds (B := B) hℓ hm; omega⟩

private def stepFin (B ℓ : ℕ) (hℓ : 0 < ℓ) (k : Fin (B + ℓ)) : Fin (B + ℓ) :=
  if h : k.val + 1 < B + ℓ then ⟨k.val + 1, h⟩ else ⟨B, by omega⟩

private lemma foldFin_one {B ℓ : ℕ} (hℓ : 0 < ℓ) :
    foldFin B ℓ hℓ 1 le_rfl = ⟨0, by omega⟩ := by
  apply Fin.ext
  change foldIdx B ℓ 1 - 1 = 0
  unfold foldIdx
  split_ifs with h
  · rfl
  · have hB0 : B = 0 := by omega
    subst hB0
    simp

private lemma stepFin_foldFin {B ℓ m : ℕ} (hℓ : 0 < ℓ) (hm : 1 ≤ m) :
    stepFin B ℓ hℓ (foldFin B ℓ hℓ m hm) = foldFin B ℓ hℓ (m + 1) (by omega) := by
  apply Fin.ext
  change (stepFin B ℓ hℓ (foldFin B ℓ hℓ m hm)).val = foldIdx B ℓ (m + 1) - 1
  unfold stepFin foldFin foldIdx
  by_cases hltB : m < B
  · have hmB : m ≤ B := by omega
    have hm1B : m + 1 ≤ B := by omega
    have hlt : m - 1 + 1 < B + ℓ := by omega
    simp only [hmB, hm1B, ↓reduceIte, hlt, ↓reduceDIte]
    omega
  · by_cases heqB : m = B
    · subst heqB
      have hnot : ¬ m + 1 ≤ m := by omega
      have hlt : m - 1 + 1 < m + ℓ := by omega
      simp only [le_rfl, ↓reduceIte, hnot, hlt, ↓reduceDIte, Nat.sub_self, Nat.zero_mod]
      omega
    · have hnot1 : ¬ m ≤ B := by omega
      have hnot2 : ¬ m + 1 ≤ B := by omega
      simp only [hnot1, hnot2, ↓reduceIte]
      set r := (m - (B + 1)) % ℓ
      have hr : r < ℓ := Nat.mod_lt _ hℓ
      have hsub : m + 1 - (B + 1) = (m - (B + 1)) + 1 := by omega
      rw [hsub]
      by_cases hlast : r + 1 < ℓ
      · have hlt : B + 1 + r - 1 + 1 < B + ℓ := by omega
        rw [dite_eq_left hlt]
        have hmod : (m - (B + 1) + 1) % ℓ = r + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
          exact Nat.mod_eq_of_lt hlast
        dsimp only
        omega
      · have hreq : r + 1 = ℓ := by omega
        have hge : ¬ B + 1 + r - 1 + 1 < B + ℓ := by omega
        rw [dite_eq_right hge]
        have hmod : (m - (B + 1) + 1) % ℓ = 0 := by
          rw [Nat.add_mod, Nat.add_mod_mod]
          change (r + 1) % ℓ = 0
          rw [hreq, Nat.mod_self]
        dsimp only
        omega

private lemma transTable_foldIdx {M : ForgettingLA α Q} {B ℓ : ℕ}
    (hper : ∀ m > B, transTable M m = transTable M (m + ℓ)) (m : ℕ) :
    transTable M (foldIdx B ℓ m) = transTable M m := by
  unfold foldIdx
  split_ifs with h
  · rfl
  · have haux : ∀ q, ∀ a > B, transTable M a = transTable M (a + q * ℓ) := by
      intro q
      induction q with
      | zero => intro a _; simp
      | succ q ih =>
        intro a ha
        have hstep : a + (q + 1) * ℓ = (a + q * ℓ) + ℓ := by ring
        rw [hstep, ← hper (a + q * ℓ) (by omega)]
        exact ih a ha
    have hdiv : B + 1 + (m - (B + 1)) % ℓ + (m - (B + 1)) / ℓ * ℓ = m := by
      have := Nat.div_add_mod (m - (B + 1)) ℓ
      rw [Nat.mul_comm] at this
      omega
    have hgt : B + 1 + (m - (B + 1)) % ℓ > B := by omega
    have h := haux ((m - (B + 1)) / ℓ) (B + 1 + (m - (B + 1)) % ℓ) hgt
    rwa [hdiv] at h

private lemma transTable_foldFin {M : ForgettingLA α Q} {B ℓ : ℕ} (hℓ : 0 < ℓ)
    (hper : ∀ m > B, transTable M m = transTable M (m + ℓ)) (m : ℕ) (hm : 1 ≤ m) :
    transTable M ((foldFin B ℓ hℓ m hm).val + 1) = transTable M m := by
  have h1 := (foldIdx_bounds (B := B) hℓ hm).1
  have heq : (foldFin B ℓ hℓ m hm).val + 1 = foldIdx B ℓ m := by
    change foldIdx B ℓ m - 1 + 1 = foldIdx B ℓ m; omega
  rw [heq]
  exact transTable_foldIdx hper m

/-! ### Theorem 1: Conversion of `ForgettingLA` to `1NFA` and complete `1DFA` -/

/-- **Theorem 1 (NFA upper bound, `th:upperBoundF-LA`, lines 407–412 of `arXiv:2307.16700`)**:
Every `n`-state forgetting 1-limited automaton can be simulated by a `1NFA` (with a single start
state) having at most `n * (5 * n ^ 2 + landau n) + 1` states. -/
theorem fla_to_oneWayNFA [Fintype Q] (M : ForgettingLA α Q) :
    ∃ (Q' : Type v) (_ : Fintype Q') (A : NFA α Q'),
      A.start.Subsingleton ∧
      Fintype.card Q' ≤ Fintype.card Q * (5 * (Fintype.card Q) ^ 2 + landau (Fintype.card Q)) + 1 ∧
      A.accepts = M.accepts := by
  classical
  let n := Fintype.card Q
  let B := 5 * n ^ 2
  obtain ⟨ℓ, hℓ_pos, hℓ_le, hper⟩ := transTable_periodic M
  change ℓ ≤ landau n at hℓ_le
  let Q' : Type v := PUnit.{v + 1} ⊕ (Fin (B + ℓ) × Q)
  let A : NFA α Q' :=
    { step := fun s a => match s with
        | .inl .unit =>
          { t | ∃ q, t = .inr (⟨0, by omega⟩, q) ∧ cellAdvance M (transTable M 0) a M.start q }
        | .inr (k, p) =>
          { t | ∃ q, t = .inr (stepFin B ℓ hℓ_pos k, q) ∧
            cellAdvance M (transTable M (k.val + 1)) a p q }
      start := { .inl .unit }
      accept := { s | match s with
        | .inl .unit => acceptsFromRend M (transTable M 0) M.start
        | .inr (k, q) => acceptsFromRend M (transTable M (k.val + 1)) q } }
  have hcard : Fintype.card Q' ≤ n * (5 * n ^ 2 + landau n) + 1 := by
    simp only [Q', Fintype.card_sum, Fintype.card_punit, Fintype.card_prod, Fintype.card_fin]
    change 1 + (B + ℓ) * n ≤ n * (5 * n ^ 2 + landau n) + 1
    have hmul : (B + ℓ) * n ≤ (B + landau n) * n := Nat.mul_le_mul_right n (by omega)
    have hcomm : (B + landau n) * n = n * (5 * n ^ 2 + landau n) := by ring
    omega
  have heval : ∀ w : List α,
      (w = [] → A.eval w = { .inl .unit }) ∧
      (∀ (hw : 1 ≤ w.length) (s : Q'),
        s ∈ A.eval w ↔ ∃ q, s = .inr (foldFin B ℓ hℓ_pos w.length hw, q) ∧
          FirstReaches M w w.length q) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨fun _ => rfl, fun hw => by simp at hw⟩
    | append_singleton w a ih =>
      refine ⟨fun h => by simp at h, fun hw s => ?_⟩
      have hstep_app : A.eval (w ++ [a]) = A.stepSet (A.eval w) a := by
        simp [NFA.eval, NFA.evalFrom, List.foldl_append]
      rw [hstep_app, NFA.mem_stepSet]
      by_cases hw0 : w = []
      · subst hw0
        rw [ih.1 rfl]
        simp only [Set.mem_singleton_iff, exists_eq_left, List.nil_append]
        change (∃ q, s = .inr (⟨0, by omega⟩, q) ∧ cellAdvance M (transTable M 0) a M.start q) ↔ _
        have hlen : ([a] : List α).length = 1 := rfl
        have hfin : foldFin B ℓ hℓ_pos ([a] : List α).length hw = ⟨0, by omega⟩ := by
          simpa [hlen] using foldFin_one (B := B) hℓ_pos
        rw [hfin]
        apply exists_congr; intro q
        apply and_congr Iff.rfl
        have hfr := firstReaches_append_singleton (M := M) (u := []) (a := a) (q := q)
        simp only [List.nil_append, List.length_nil, Nat.zero_add] at hfr
        rw [hlen, hfr]
        constructor
        · intro hca; exact ⟨M.start, firstReaches_zero.mpr rfl, hca⟩
        · rintro ⟨p, hp, hca⟩
          rw [firstReaches_zero.mp hp] at hca
          exact hca
      · have hw_pos : 1 ≤ w.length := List.length_pos_of_ne_nil hw0
        have hlen : (w ++ [a]).length = w.length + 1 := by simp
        have hstep_fin : stepFin B ℓ hℓ_pos (foldFin B ℓ hℓ_pos w.length hw_pos) =
            foldFin B ℓ hℓ_pos (w ++ [a]).length hw := by
          rw [stepFin_foldFin hℓ_pos hw_pos]; exact Fin.ext (by simp [foldFin, hlen])
        constructor
        · rintro ⟨t, ht, hstep⟩
          rw [ih.2 hw_pos t] at ht
          obtain ⟨p, rfl, hfr_p⟩ := ht
          obtain ⟨q, rfl, hca⟩ := hstep
          rw [transTable_foldFin hℓ_pos hper w.length hw_pos] at hca
          refine ⟨q, ?_, ?_⟩
          · congr 1; exact Prod.ext hstep_fin rfl
          · rw [hlen]
            exact firstReaches_append_singleton.mpr ⟨p, hfr_p, hca⟩
        · rintro ⟨q, rfl, hfr_q⟩
          rw [hlen] at hfr_q
          obtain ⟨p, hfr_p, hca⟩ := firstReaches_append_singleton.mp hfr_q
          refine ⟨.inr (foldFin B ℓ hℓ_pos w.length hw_pos, p),
            (ih.2 hw_pos _).mpr ⟨p, rfl, hfr_p⟩, ?_⟩
          refine ⟨q, ?_, ?_⟩
          · congr 1; exact Prod.ext hstep_fin.symm rfl
          · rwa [transTable_foldFin hℓ_pos hper w.length hw_pos]
  refine ⟨Q', inferInstance, A, Set.subsingleton_singleton, hcard, ?_⟩
  ext w
  rw [NFA.mem_accepts, mem_accepts_iff_firstReaches]
  change (∃ S ∈ A.accept, S ∈ A.eval w) ↔ _
  by_cases hw0 : w = []
  · subst hw0
    rw [(heval []).1 rfl]
    simp only [Set.mem_singleton_iff, exists_eq_right, List.length_nil]
    constructor
    · intro hacc; exact ⟨M.start, firstReaches_zero.mpr rfl, hacc⟩
    · rintro ⟨q, hq, hacc⟩; rwa [firstReaches_zero.mp hq] at hacc
  · have hw_pos : 1 ≤ w.length := List.length_pos_of_ne_nil hw0
    constructor
    · rintro ⟨s, hs_acc, hs_eval⟩
      rw [(heval w).2 hw_pos s] at hs_eval
      obtain ⟨q, rfl, hfr⟩ := hs_eval
      change acceptsFromRend M (transTable M ((foldFin B ℓ hℓ_pos w.length hw_pos).val + 1)) q
        at hs_acc
      rw [transTable_foldFin hℓ_pos hper w.length hw_pos] at hs_acc
      exact ⟨q, hfr, hs_acc⟩
    · rintro ⟨q, hfr, hacc⟩
      refine ⟨.inr (foldFin B ℓ hℓ_pos w.length hw_pos, q), ?_,
        ((heval w).2 hw_pos _).mpr ⟨q, rfl, hfr⟩⟩
      change acceptsFromRend M (transTable M ((foldFin B ℓ hℓ_pos w.length hw_pos).val + 1)) q
      rwa [transTable_foldFin hℓ_pos hper w.length hw_pos]

/-- **Theorem 1 (DFA upper bound, `th:upperBoundF-LA`, lines 407–412 of `arXiv:2307.16700`)**:
Every `n`-state forgetting 1-limited automaton can be simulated by a complete `1DFA` having at most
`(2 ^ n - 1) * (5 * n ^ 2 + landau n) + 2` states. -/
theorem fla_to_oneWayDFA [Fintype Q] (M : ForgettingLA α Q) :
    ∃ (Q' : Type v) (_ : Fintype Q') (A : DFA α Q'),
      Fintype.card Q' ≤
        (2 ^ (Fintype.card Q) - 1) * (5 * (Fintype.card Q) ^ 2 + landau (Fintype.card Q)) + 2 ∧
      A.accepts = M.accepts := by
  classical
  let n := Fintype.card Q
  let B := 5 * n ^ 2
  obtain ⟨ℓ, hℓ_pos, hℓ_le, hper⟩ := transTable_periodic M
  change ℓ ≤ landau n at hℓ_le
  let NE : Type v := { S : Finset Q // S.Nonempty }
  let Q' : Type v := PUnit.{v + 1} ⊕ PUnit.{v + 1} ⊕ (Fin (B + ℓ) × NE)
  let nextSet (m : ℕ) (S : Finset Q) (a : α) : Finset Q :=
    Finset.univ.filter fun q => ∃ p ∈ S, cellAdvance M (transTable M m) a p q
  let A : DFA α Q' :=
    { step := fun s a => match s with
        | .inl .unit =>
          let S' := nextSet 0 {M.start} a
          if h : S'.Nonempty then .inr (.inr (⟨0, by omega⟩, ⟨S', h⟩)) else .inr (.inl .unit)
        | .inr (.inl .unit) => .inr (.inl .unit)
        | .inr (.inr (k, S)) =>
          let S' := nextSet (k.val + 1) S.val a
          if h : S'.Nonempty then .inr (.inr (stepFin B ℓ hℓ_pos k, ⟨S', h⟩))
          else .inr (.inl .unit)
      start := .inl .unit
      accept := { s | match s with
        | .inl .unit => acceptsFromRend M (transTable M 0) M.start
        | .inr (.inl .unit) => False
        | .inr (.inr (k, S)) => ∃ q ∈ S.val, acceptsFromRend M (transTable M (k.val + 1)) q } }
  have hcard_NE : Fintype.card NE = 2 ^ n - 1 := by
    have h1 := Fintype.card_subtype_compl (fun S : Finset Q => S.Nonempty)
    have hle := Fintype.card_subtype_le (fun S : Finset Q => S.Nonempty)
    have h2 : Fintype.card { S : Finset Q // ¬ S.Nonempty } = 1 := by
      have huniq : Unique { S : Finset Q // ¬ S.Nonempty } :=
        { default := ⟨∅, Finset.not_nonempty_empty⟩
          uniq := fun ⟨S, hS⟩ => Subtype.ext (Finset.not_nonempty_iff_eq_empty.mp hS) }
      exact Fintype.card_unique
    rw [Fintype.card_finset] at h1 hle
    change Fintype.card { S : Finset Q // ¬ S.Nonempty } = 2 ^ n - Fintype.card NE at h1
    change Fintype.card NE ≤ 2 ^ n at hle
    omega
  have hcard : Fintype.card Q' ≤ (2 ^ n - 1) * (5 * n ^ 2 + landau n) + 2 := by
    simp only [Q', Fintype.card_sum, Fintype.card_punit, Fintype.card_prod, Fintype.card_fin,
      hcard_NE]
    have hmul : (B + ℓ) * (2 ^ n - 1) ≤ (B + landau n) * (2 ^ n - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hcomm : (B + landau n) * (2 ^ n - 1) = (2 ^ n - 1) * (5 * n ^ 2 + landau n) := by ring
    omega
  let reachSet (w : List α) : Finset Q := Finset.univ.filter (FirstReaches M w w.length)
  have heval : ∀ w : List α,
      (w = [] → A.eval w = .inl .unit) ∧
      (∀ (hw : 1 ≤ w.length),
        if h : (reachSet w).Nonempty then
          A.eval w = .inr (.inr (foldFin B ℓ hℓ_pos w.length hw, ⟨reachSet w, h⟩))
        else A.eval w = .inr (.inl .unit)) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨fun _ => rfl, fun hw => by simp at hw⟩
    | append_singleton w a ih =>
      refine ⟨fun h => by simp at h, fun hw => ?_⟩
      rw [DFA.eval_append_singleton]
      have hlen : (w ++ [a]).length = w.length + 1 := by simp
      have hreach_eq : reachSet (w ++ [a]) = nextSet w.length (reachSet w) a := by
        ext q
        simp only [reachSet, nextSet, Finset.mem_filter, Finset.mem_univ, true_and, hlen,
          firstReaches_append_singleton]
      by_cases hw0 : w = []
      · subst hw0
        rw [ih.1 rfl]
        simp only [List.nil_append] at hreach_eq ⊢
        have hr0 : reachSet [] = {M.start} := by
          ext q; simp [reachSet, firstReaches_zero]
        rw [hr0] at hreach_eq
        have hreach_eq' : reachSet [a] = nextSet 0 {M.start} a := hreach_eq
        have hfin : foldFin B ℓ hℓ_pos ([a] : List α).length hw = ⟨0, by omega⟩ := by
          simpa using foldFin_one (B := B) hℓ_pos
        dsimp only [A]
        rw [hfin]
        by_cases hne1 : (reachSet [a]).Nonempty
        · have hne2 : (nextSet 0 {M.start} a).Nonempty := hreach_eq' ▸ hne1
          rw [dite_eq_left hne1, dite_eq_left hne2]
          congr 1; congr 1; congr 1; exact Subtype.ext hreach_eq'.symm
        · have hne2 : ¬ (nextSet 0 {M.start} a).Nonempty := hreach_eq' ▸ hne1
          rw [dite_eq_right hne1, dite_eq_right hne2]
      · have hw_pos : 1 ≤ w.length := List.length_pos_of_ne_nil hw0
        have hprev := ih.2 hw_pos
        by_cases hne : (reachSet w).Nonempty
        · rw [dite_eq_left hne] at hprev
          rw [hprev]
          have hstep_next : nextSet ((foldFin B ℓ hℓ_pos w.length hw_pos).val + 1) (reachSet w) a =
              reachSet (w ++ [a]) := by
            rw [hreach_eq]
            dsimp only [nextSet]
            rw [transTable_foldFin hℓ_pos hper w.length hw_pos]
          have hfin : stepFin B ℓ hℓ_pos (foldFin B ℓ hℓ_pos w.length hw_pos) =
              foldFin B ℓ hℓ_pos (w ++ [a]).length hw := by
            rw [stepFin_foldFin hℓ_pos hw_pos]
            exact Fin.ext (by simp [foldFin, hlen])
          dsimp only [A]
          rw [hfin]
          by_cases hne1 : (reachSet (w ++ [a])).Nonempty
          · have hne2 :
                (nextSet ((foldFin B ℓ hℓ_pos w.length hw_pos).val + 1)
                  (reachSet w) a).Nonempty :=
              hstep_next.symm ▸ hne1
            rw [dite_eq_left hne1, dite_eq_left hne2]
            congr 1; congr 1; congr 1; exact Subtype.ext hstep_next
          · have hne2 :
                ¬ (nextSet ((foldFin B ℓ hℓ_pos w.length hw_pos).val + 1)
                  (reachSet w) a).Nonempty :=
              hstep_next.symm ▸ hne1
            rw [dite_eq_right hne1, dite_eq_right hne2]
        · rw [dite_eq_right hne] at hprev
          rw [hprev]
          have hmt : ¬ (reachSet (w ++ [a])).Nonempty := by
            rw [hreach_eq]
            rintro ⟨q, hq⟩
            simp only [nextSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            obtain ⟨p, hp, -⟩ := hq
            exact hne ⟨p, hp⟩
          rw [dite_eq_right hmt]
  refine ⟨Q', inferInstance, A, hcard, ?_⟩
  ext w
  rw [DFA.mem_accepts, mem_accepts_iff_firstReaches]
  by_cases hw0 : w = []
  · subst hw0
    rw [(heval []).1 rfl]
    change acceptsFromRend M (transTable M 0) M.start ↔ _
    simp only [List.length_nil]
    constructor
    · intro hacc; exact ⟨M.start, firstReaches_zero.mpr rfl, hacc⟩
    · rintro ⟨q, hq, hacc⟩; rwa [firstReaches_zero.mp hq] at hacc
  · have hw_pos : 1 ≤ w.length := List.length_pos_of_ne_nil hw0
    have hev := (heval w).2 hw_pos
    by_cases hne : (reachSet w).Nonempty
    · rw [dite_eq_left hne] at hev
      rw [hev]
      change (∃ q ∈ reachSet w,
        acceptsFromRend M (transTable M ((foldFin B ℓ hℓ_pos w.length hw_pos).val + 1)) q) ↔ _
      rw [transTable_foldFin hℓ_pos hper w.length hw_pos]
      simp [reachSet]
    · rw [dite_eq_right hne] at hev
      rw [hev]
      change False ↔ _
      simp only [false_iff, not_exists, not_and]
      intro q hfr _
      exact hne ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hfr⟩⟩

/-! ### Theorem 7: Conversion of deterministic `ForgettingLA` to complete `1DFA` -/

/-- **Theorem 7 (`th:upperBoundDF-LA`, lines 866–870 of `arXiv:2307.16700`)**:
Every deterministic `n`-state forgetting 1-limited automaton can be simulated by a complete `1DFA`
having at most `n * (n + landau n) + 2` states. -/
theorem dfla_to_oneWayDFA [Fintype Q] {M : ForgettingLA α Q} (hdet : M.IsDeterministic) :
    ∃ (Q' : Type v) (_ : Fintype Q') (A : DFA α Q'),
      Fintype.card Q' ≤ Fintype.card Q * (Fintype.card Q + landau (Fintype.card Q)) + 2 ∧
      A.accepts = M.accepts := by
  classical
  let n := Fintype.card Q
  obtain ⟨ℓ, hℓ_pos, hℓ_le, hper⟩ := transTable_periodic_of_deterministic hdet
  change ℓ ≤ landau n at hℓ_le
  let Q' : Type v := PUnit.{v + 1} ⊕ PUnit.{v + 1} ⊕ (Fin (n + ℓ) × Q)
  let nextState (m : ℕ) (p : Q) (a : α) : Option Q :=
    if h : ∃ q, cellAdvance M (transTable M m) a p q then some h.choose else none
  have hnext_some : ∀ {m p a q},
      nextState m p a = some q ↔ cellAdvance M (transTable M m) a p q := by
    intro m p a q
    unfold nextState
    split_ifs with h
    · constructor
      · intro heq
        have : h.choose = q := Option.some.inj heq
        rw [← this]; exact h.choose_spec
      · intro hca
        exact congrArg some (cellAdvance_deterministic hdet h.choose_spec hca)
    · constructor
      · intro heq; cases heq
      · intro hca; exact (h ⟨q, hca⟩).elim
  let A : DFA α Q' :=
    { step := fun s a => match s with
        | .inl .unit =>
          match nextState 0 M.start a with
          | some q => .inr (.inr (⟨0, by omega⟩, q))
          | none => .inr (.inl .unit)
        | .inr (.inl .unit) => .inr (.inl .unit)
        | .inr (.inr (k, p)) =>
          match nextState (k.val + 1) p a with
          | some q => .inr (.inr (stepFin n ℓ hℓ_pos k, q))
          | none => .inr (.inl .unit)
      start := .inl .unit
      accept := { s | match s with
        | .inl .unit => acceptsFromRend M (transTable M 0) M.start
        | .inr (.inl .unit) => False
        | .inr (.inr (k, q)) => acceptsFromRend M (transTable M (k.val + 1)) q } }
  have hcard : Fintype.card Q' ≤ n * (n + landau n) + 2 := by
    simp only [Q', Fintype.card_sum, Fintype.card_punit, Fintype.card_prod, Fintype.card_fin]
    change 1 + (1 + (n + ℓ) * n) ≤ n * (n + landau n) + 2
    have hmul : (n + ℓ) * n ≤ (n + landau n) * n := Nat.mul_le_mul_right n (by omega)
    have hcomm : (n + landau n) * n = n * (n + landau n) := by ring
    omega
  have heval : ∀ w : List α,
      (w = [] → A.eval w = .inl .unit) ∧
      (∀ (hw : 1 ≤ w.length),
        (∀ q, FirstReaches M w w.length q →
          A.eval w = .inr (.inr (foldFin n ℓ hℓ_pos w.length hw, q))) ∧
        ((¬ ∃ q, FirstReaches M w w.length q) → A.eval w = .inr (.inl .unit))) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨fun _ => rfl, fun hw => by simp at hw⟩
    | append_singleton w a ih =>
      refine ⟨fun h => by simp at h, fun hw => ?_⟩
      rw [DFA.eval_append_singleton]
      have hlen : (w ++ [a]).length = w.length + 1 := by simp
      by_cases hw0 : w = []
      · subst hw0
        rw [ih.1 rfl]
        simp only [List.nil_append]
        have hfin : foldFin n ℓ hℓ_pos ([a] : List α).length hw = ⟨0, by omega⟩ := by
          simpa using foldFin_one (B := n) hℓ_pos
        rw [hfin]
        constructor
        · intro q hfr
          have hfr_eq := firstReaches_append_singleton (M := M) (u := []) (a := a) (q := q)
          simp only [List.nil_append, List.length_nil] at hfr_eq
          obtain ⟨p, hp, hca⟩ := hfr_eq.mp (by simpa using hfr)
          rw [firstReaches_zero.mp hp] at hca
          change (match nextState 0 M.start a with | some q => _ | none => _) = _
          rw [hnext_some.mpr hca]
        · intro hno
          change (match nextState 0 M.start a with | some q => _ | none => _) = _
          cases hns : nextState 0 M.start a with
          | none => rfl
          | some q =>
            have hca := hnext_some.mp hns
            have hfr_eq := firstReaches_append_singleton (M := M) (u := []) (a := a) (q := q)
            simp only [List.nil_append, List.length_nil] at hfr_eq
            have hfr : FirstReaches M [a] [a].length q := by
              simpa using hfr_eq.mpr ⟨M.start, firstReaches_zero.mpr rfl, hca⟩
            exact (hno ⟨q, hfr⟩).elim
      · have hw_pos : 1 ≤ w.length := List.length_pos_of_ne_nil hw0
        have hfin : stepFin n ℓ hℓ_pos (foldFin n ℓ hℓ_pos w.length hw_pos) =
            foldFin n ℓ hℓ_pos (w ++ [a]).length hw := by
          rw [stepFin_foldFin hℓ_pos hw_pos]
          exact Fin.ext (by simp [foldFin, hlen])
        constructor
        · intro q hfr
          rw [hlen] at hfr
          obtain ⟨p, hfr_p, hca⟩ := firstReaches_append_singleton.mp hfr
          rw [(ih.2 hw_pos).1 p hfr_p]
          change (match nextState ((foldFin n ℓ hℓ_pos w.length hw_pos).val + 1) p a with
            | some q => _ | none => _) = _
          have hca' : cellAdvance M (transTable M ((foldFin n ℓ hℓ_pos w.length hw_pos).val + 1))
              a p q := by rwa [transTable_foldFin hℓ_pos hper w.length hw_pos]
          rw [hnext_some.mpr hca', hfin]
        · intro hno
          by_cases hex_p : ∃ p, FirstReaches M w w.length p
          · obtain ⟨p, hfr_p⟩ := hex_p
            rw [(ih.2 hw_pos).1 p hfr_p]
            change (match nextState ((foldFin n ℓ hℓ_pos w.length hw_pos).val + 1) p a with
              | some q => _ | none => _) = _
            cases hns : nextState ((foldFin n ℓ hℓ_pos w.length hw_pos).val + 1) p a with
            | none => rfl
            | some q =>
              have hca := hnext_some.mp hns
              rw [transTable_foldFin hℓ_pos hper w.length hw_pos] at hca
              have hfr : FirstReaches M (w ++ [a]) (w ++ [a]).length q := by
                rw [hlen]; exact firstReaches_append_singleton.mpr ⟨p, hfr_p, hca⟩
              exact (hno ⟨q, hfr⟩).elim
          · rw [(ih.2 hw_pos).2 hex_p]
  refine ⟨Q', inferInstance, A, hcard, ?_⟩
  ext w
  rw [DFA.mem_accepts, mem_accepts_iff_firstReaches]
  by_cases hw0 : w = []
  · subst hw0
    rw [(heval []).1 rfl]
    change acceptsFromRend M (transTable M 0) M.start ↔ _
    simp only [List.length_nil]
    constructor
    · intro hacc; exact ⟨M.start, firstReaches_zero.mpr rfl, hacc⟩
    · rintro ⟨q, hq, hacc⟩; rwa [firstReaches_zero.mp hq] at hacc
  · have hw_pos : 1 ≤ w.length := List.length_pos_of_ne_nil hw0
    by_cases hex : ∃ q, FirstReaches M w w.length q
    · obtain ⟨q, hfr⟩ := hex
      rw [((heval w).2 hw_pos).1 q hfr]
      change acceptsFromRend M (transTable M ((foldFin n ℓ hℓ_pos w.length hw_pos).val + 1)) q ↔ _
      rw [transTable_foldFin hℓ_pos hper w.length hw_pos]
      constructor
      · intro hacc; exact ⟨q, hfr, hacc⟩
      · rintro ⟨q', hfr', hacc⟩
        rw [firstReaches_deterministic hdet hfr hfr']
        exact hacc
    · rw [((heval w).2 hw_pos).2 hex]
      change False ↔ _
      simp only [false_iff, not_exists, not_and]
      intro q hfr _
      exact hex ⟨q, hfr⟩

end Papers.arxiv_2307_16700
