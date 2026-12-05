module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galina Jirásková, "Operations on Boolean
   and Alternating Finite Automata", arXiv:2309.02748, https://arxiv.org/abs/2309.02748, DOI:
   https://doi.org/10.4204/EPTCS.386.1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02748.ConcatWitness

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Concatenation Tightness for Theorem 10 (All `1 ≤ m`, `1 ≤ n`)

Completes the binary tightness lower bound for concatenation on BFAs (`main.tex:430-436`):

* For `2 ≤ m` and `1 ≤ n`, `thm_concat_afa_tight` in `ConcatWitness.lean` already supplies binary
  witnesses `K, L` requiring at least `2^m + n` BFA states for `K * L`.
* For `m = 1` and `1 ≤ n`, pairing a `2^n`-state single-accept counter DFA with a `2`-state
  toggle/reset DFA yields `3 * 2^n - 1 > 2^(n + 1)` reachable pairwise distinguishable states in
  `concatDFA`, proving `thm_concat_bfa_tight` for all `1 ≤ m` and `1 ≤ n`.
-/

public section

namespace Papers.arxiv_2309_02748

universe u

section ConcatOneStateWitness

variable {α : Type u}

private theorem dfa_eval_append_one {σ : Type*} (M : DFA α σ) (u v : List α) :
    M.eval (u ++ v) = M.evalFrom (M.eval u) v := by
  rw [DFA.eval, DFA.evalFrom_of_append, ← DFA.eval]

/-- Cyclic `M`-state DFA (`M ≥ 2`) with single accepting state `M - 1`. -/
private noncomputable def cycSingleDFA (a : α) (M : ℕ) (hM : 2 ≤ M) : DFA α (Fin M) where
  step q sym := by
    classical
    exact if sym = a then ⟨(q.val + 1) % M, Nat.mod_lt _ (by omega)⟩ else q
  start := ⟨0, by omega⟩
  accept := {⟨M - 1, by omega⟩}

/-- Two-state DFA where `a` toggles `Bool` and every other letter resets to `true`. -/
private noncomputable def toggleResetDFA (a : α) : DFA α Bool where
  step q sym := by
    classical
    exact if sym = a then !q else true
  start := false
  accept := {true}

/-- Tightness witness for Theorem 10 at `m = 1` and all `1 ≤ n` over a binary alphabet (`|Σ| ≥ 2`):
`HasBFA K 1`, `HasBFA L n`, and `concatDFA` for `(K * L).reverse` has `3 * 2^n - 1 > 2^(n + 1)`
reachable pairwise distinguishable states. -/
private theorem thm_concat_bfa_tight_one {α : Type u} [Fintype α] (hα : 2 ≤ Fintype.card α)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ K L : Language α, HasBFA K 1 ∧ HasBFA L n ∧ ∀ k, HasBFA (K * L) k → 2 ^ 1 + n ≤ k := by
  classical
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab'⟩ := exists_pair_ne α
  have hab : b ≠ a := Ne.symm hab'
  let M := 2 ^ n
  have hM : 2 ≤ M := by
    dsimp [M]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  let A := cycSingleDFA a M hM
  let B := toggleResetDFA a
  let K : Language α := B.accepts.reverse
  let L : Language α := A.accepts.reverse
  have hK : HasBFA K 1 := by
    have hdfa : HasDFA K.reverse (2 ^ 1) := by
      rw [Language.reverse_reverse]
      exact hasDFA_iff.mpr ⟨Bool, inferInstance, inferInstance, B, by simp, rfl⟩
    simpa only [Language.reverse_reverse] using co_dfa_to_bfa (le_refl 1) hdfa
  have hL : HasBFA L n := by
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (by omega)
    have hdfa : HasDFA L.reverse (2 ^ n) := by
      rw [Language.reverse_reverse]
      exact hasDFA_iff.mpr ⟨Fin M, inferInstance, inferInstance, A, Fintype.card_fin M, rfl⟩
    simpa only [Language.reverse_reverse] using co_dfa_to_bfa hn hdfa
  let D := concatDFA A B
  have hKL_rev : (K * L).reverse = D.accepts := by
    rw [Language.reverse_mul, Language.reverse_reverse, Language.reverse_reverse]
    exact (concatDFA_accepts A B).symm
  have hA_a : ∀ q : Fin M, A.step q a = ⟨(q.val + 1) % M, Nat.mod_lt _ (by omega)⟩ := by
    intro q; simp [A, cycSingleDFA]
  have hA_b : ∀ q : Fin M, A.step q b = q := by
    intro q; simp [A, cycSingleDFA, hab]
  have hB_a : ∀ r : Bool, B.step r a = !r := by
    intro r; simp [B, toggleResetDFA]
  have hB_b : ∀ r : Bool, B.step r b = true := by
    intro r; simp [B, toggleResetDFA, hab]
  have hD_step_a : ∀ st r, r ∈ (D.step st a).1.2 ↔
      ((!r) ∈ st.1.2) ∨ ((st.1.1.val + 1) % M = M - 1 ∧ r = false) := by
    intro st r
    rw [concatDFA_step_snd]
    simp only [hA_a, hB_a]
    change (∃ s ∈ st.1.2, (!s) = r) ∨
      ((⟨(st.1.1.val + 1) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨M - 1, by omega⟩ ∧
        r = false) ↔ _
    rw [Fin.ext_iff]
    constructor
    · rintro (⟨s, hs, rfl⟩ | h)
      · left; simpa using hs
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl ⟨!r, h, Bool.not_not r⟩
      · exact Or.inr h
  have hD_step_b : ∀ st r, r ∈ (D.step st b).1.2 ↔
      (st.1.2.Nonempty ∧ r = true) ∨ (st.1.1.val = M - 1 ∧ r = false) := by
    intro st r
    rw [concatDFA_step_snd]
    simp only [hA_b, hB_b]
    change (∃ s ∈ st.1.2, true = r) ∨ (st.1.1 = ⟨M - 1, by omega⟩ ∧ r = false) ↔ _
    rw [Fin.ext_iff]
    constructor
    · rintro (⟨s, hs, rfl⟩ | h)
      · exact Or.inl ⟨⟨s, hs⟩, rfl⟩
      · exact Or.inr h
    · rintro (⟨⟨s, hs⟩, rfl⟩ | h)
      · exact Or.inl ⟨s, hs, rfl⟩
      · exact Or.inr h
  let Reach (q : Fin M) (S : Set Bool) : Prop := ∃ w : List α, (D.eval w).1 = (q, S)
  have hFam1 : ∀ (k : ℕ), (hk : k < M - 1) → Reach ⟨k, by omega⟩ ∅ := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨[], ?_⟩
      apply Prod.ext
      · rw [DFA.eval_nil, concatDFA_start_fst]; rfl
      · ext r
        rw [DFA.eval_nil, concatDFA_start_snd]
        simp only [Set.mem_empty_iff_false, iff_false, not_and]
        intro hacc
        have hv : (0 : ℕ) = M - 1 := congrArg Fin.val hacc
        omega
    | succ k ih =>
      rcases ih (by omega) with ⟨w, hw⟩
      refine ⟨w ++ [a], ?_⟩
      rw [DFA.eval_append_singleton]
      have hfst : (D.eval w).1.1 = ⟨k, by omega⟩ := congrArg Prod.fst hw
      have hsnd : (D.eval w).1.2 = ∅ := congrArg Prod.snd hw
      apply Prod.ext
      · rw [concatDFA_step_fst, hfst, hA_a]
        ext; change (k + 1) % M = k + 1; exact Nat.mod_eq_of_lt (by omega)
      · ext r
        rw [hD_step_a, hfst, hsnd]
        simp only [Set.mem_empty_iff_false, false_or, iff_false, not_and]
        intro hEq
        change (k + 1) % M = M - 1 at hEq
        rw [Nat.mod_eq_of_lt (by omega)] at hEq; omega
  have hLastFalse : Reach ⟨M - 1, by omega⟩ {false} := by
    rcases hFam1 (M - 2) (by omega) with ⟨w, hw⟩
    refine ⟨w ++ [a], ?_⟩
    rw [DFA.eval_append_singleton]
    have hfst : (D.eval w).1.1 = ⟨M - 2, by omega⟩ := congrArg Prod.fst hw
    have hsnd : (D.eval w).1.2 = ∅ := congrArg Prod.snd hw
    apply Prod.ext
    · rw [concatDFA_step_fst, hfst, hA_a]
      ext; change (M - 2 + 1) % M = M - 1
      rw [show M - 2 + 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · ext r
      rw [hD_step_a, hfst, hsnd]
      simp only [Set.mem_empty_iff_false, false_or, Set.mem_singleton_iff]
      rw [show M - 2 + 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      simp
  have hFam2 : ∀ (k : ℕ), (hk : k < M - 1) → Reach ⟨k, by omega⟩ {true} := by
    intro k hk
    induction k with
    | zero =>
      rcases hLastFalse with ⟨w, hw⟩
      refine ⟨w ++ [a], ?_⟩
      rw [DFA.eval_append_singleton]
      have hfst : (D.eval w).1.1 = ⟨M - 1, by omega⟩ := congrArg Prod.fst hw
      have hsnd : (D.eval w).1.2 = {false} := congrArg Prod.snd hw
      apply Prod.ext
      · rw [concatDFA_step_fst, hfst, hA_a]
        ext; change (M - 1 + 1) % M = 0
        rw [show M - 1 + 1 = M by omega, Nat.mod_self]
      · ext r
        rw [hD_step_a, hfst, hsnd]
        change ((!r) ∈ ({false} : Set Bool) ∨ (M - 1 + 1) % M = M - 1 ∧ r = false) ↔
          r ∈ ({true} : Set Bool)
        rw [show M - 1 + 1 = M by omega, Nat.mod_self]
        cases r <;> simp [show (0 : ℕ) ≠ M - 1 by omega]
    | succ k ih =>
      rcases ih (by omega) with ⟨w, hw⟩
      refine ⟨w ++ [a, b], ?_⟩
      rw [dfa_eval_append_one, DFA.evalFrom_cons, DFA.evalFrom_singleton]
      have hfst : (D.eval w).1.1 = ⟨k, by omega⟩ := congrArg Prod.fst hw
      have hsnd : (D.eval w).1.2 = {true} := congrArg Prod.snd hw
      set st1 := D.step (D.eval w) a
      have hst1_fst : st1.1.1 = ⟨k + 1, by omega⟩ := by
        rw [concatDFA_step_fst, hfst, hA_a]
        ext; change (k + 1) % M = k + 1; exact Nat.mod_eq_of_lt (by omega)
      have hst1_snd : st1.1.2 = {false} := by
        ext r
        rw [hD_step_a, hfst, hsnd]
        change ((!r) ∈ ({true} : Set Bool) ∨ (k + 1) % M = M - 1 ∧ r = false) ↔
          r ∈ ({false} : Set Bool)
        rw [Nat.mod_eq_of_lt (by omega)]
        cases r <;> simp [show k + 1 ≠ M - 1 by omega]
      apply Prod.ext
      · rw [concatDFA_step_fst, hst1_fst, hA_b]
      · ext r
        rw [hD_step_b, hst1_fst, hst1_snd]
        change (({false} : Set Bool).Nonempty ∧ r = true ∨ k + 1 = M - 1 ∧ r = false) ↔
          r ∈ ({true} : Set Bool)
        cases r <;> simp [show k + 1 ≠ M - 1 by omega]
  have hFam3 : ∀ q : Fin M, 1 ≤ q.val → Reach q {false} := by
    intro q hq
    by_cases hlast : q.val = M - 1
    · rw [show q = ⟨M - 1, by omega⟩ from Fin.ext hlast]; exact hLastFalse
    · have hqlt := q.isLt
      rcases hFam2 (q.val - 1) (by omega) with ⟨w, hw⟩
      refine ⟨w ++ [a], ?_⟩
      rw [DFA.eval_append_singleton]
      have hfst : (D.eval w).1.1 = ⟨q.val - 1, by omega⟩ := congrArg Prod.fst hw
      have hsnd : (D.eval w).1.2 = {true} := congrArg Prod.snd hw
      apply Prod.ext
      · rw [concatDFA_step_fst, hfst, hA_a]
        ext; change (q.val - 1 + 1) % M = q.val
        rw [show q.val - 1 + 1 = q.val by omega, Nat.mod_eq_of_lt hqlt]
      · ext r
        rw [hD_step_a, hfst, hsnd]
        change ((!r) ∈ ({true} : Set Bool) ∨ (q.val - 1 + 1) % M = M - 1 ∧ r = false) ↔
          r ∈ ({false} : Set Bool)
        rw [show q.val - 1 + 1 = q.val by omega, Nat.mod_eq_of_lt hqlt]
        cases r <;> simp [hlast]
  have hBothLast : Reach ⟨M - 1, by omega⟩ Set.univ := by
    rcases hLastFalse with ⟨w, hw⟩
    refine ⟨w ++ [b], ?_⟩
    rw [DFA.eval_append_singleton]
    have hfst : (D.eval w).1.1 = ⟨M - 1, by omega⟩ := congrArg Prod.fst hw
    have hsnd : (D.eval w).1.2 = {false} := congrArg Prod.snd hw
    apply Prod.ext
    · rw [concatDFA_step_fst, hfst, hA_b]
    · ext r
      rw [hD_step_b, hfst, hsnd]
      cases r <;> simp
  have hBothZero : Reach ⟨0, by omega⟩ Set.univ := by
    rcases hBothLast with ⟨w, hw⟩
    refine ⟨w ++ [a], ?_⟩
    rw [DFA.eval_append_singleton]
    have hfst : (D.eval w).1.1 = ⟨M - 1, by omega⟩ := congrArg Prod.fst hw
    have hsnd : (D.eval w).1.2 = Set.univ := congrArg Prod.snd hw
    apply Prod.ext
    · rw [concatDFA_step_fst, hfst, hA_a]
      ext; change (M - 1 + 1) % M = 0
      rw [show M - 1 + 1 = M by omega, Nat.mod_self]
    · ext r
      rw [hD_step_a, hfst, hsnd]
      simp
  have hdist_states : ∀ st₁ st₂ : { p : Fin M × Set Bool // p.1 ∈ A.accept → B.start ∈ p.2 },
      st₁ ≠ st₂ → ∃ u : List α,
        (D.evalFrom st₁ u ∈ D.accept) ↔ (D.evalFrom st₂ u ∉ D.accept) := by
    intro st₁ st₂ hne
    have hacc_nil : ∀ st, D.evalFrom st [] ∈ D.accept ↔ true ∈ st.1.2 := by
      intro st
      rw [DFA.evalFrom_nil, concatDFA_mem_accept]
      change (∃ r ∈ st.1.2, r = true) ↔ true ∈ st.1.2
      exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ hr, fun h ↦ ⟨true, h, rfl⟩⟩
    have hacc_a : ∀ st, D.evalFrom st [a] ∈ D.accept ↔ false ∈ st.1.2 := by
      intro st
      rw [DFA.evalFrom_singleton, concatDFA_mem_accept]
      change (∃ r ∈ (D.step st a).1.2, r = true) ↔ false ∈ st.1.2
      constructor
      · rintro ⟨r, hr, rfl⟩
        rw [hD_step_a] at hr
        rcases hr with h | ⟨_, h⟩
        · exact h
        · exact absurd h (by decide)
      · intro h
        exact ⟨true, (hD_step_a st true).mpr (Or.inl h), rfl⟩
    by_cases ht : (true ∈ st₁.1.2) ↔ (true ∈ st₂.1.2)
    · by_cases hf : (false ∈ st₁.1.2) ↔ (false ∈ st₂.1.2)
      · have hS : st₁.1.2 = st₂.1.2 := by
          ext r; cases r <;> [exact hf; exact ht]
        have hqne : st₁.1.1 ≠ st₂.1.1 := fun hq ↦ hne (Subtype.ext (Prod.ext hq hS))
        let r := (M - 1 + M - st₁.1.1.val) % M
        have hfst_rep : ∀ (st : { p : Fin M × Set Bool // p.1 ∈ A.accept → B.start ∈ p.2 })
            (k : ℕ), (D.evalFrom st (List.replicate k a)).1.1 =
              ⟨(st.1.1.val + k) % M, Nat.mod_lt _ (by omega)⟩ := by
          intro st k
          induction k generalizing st with
          | zero => ext; simp [Nat.mod_eq_of_lt st.1.1.isLt]
          | succ k ih =>
            rw [List.replicate_succ, DFA.evalFrom_cons, ih, concatDFA_step_fst, hA_a]
            ext; change ((st.1.1.val + 1) % M + k) % M = (st.1.1.val + (k + 1)) % M
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        have hu : ∀ st, D.evalFrom st (List.replicate r a ++ [b, a]) ∈ D.accept ↔
            (st.1.1.val + r) % M = M - 1 := by
          intro st
          rw [DFA.evalFrom_of_append, DFA.evalFrom_cons, hacc_a, hD_step_b]
          simp only [Bool.false_eq_true, and_false, false_or, and_true]
          rw [hfst_rep]
        have hr1 : (st₁.1.1.val + r) % M = M - 1 := by
          dsimp [r]
          have h1 := st₁.1.1.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show st₁.1.1.val + (M - 1 + M - st₁.1.1.val) = (M - 1) + M by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hr2 : (st₂.1.1.val + r) % M ≠ M - 1 := by
          intro heq
          apply hqne; ext
          have h1 := st₁.1.1.isLt; have h2 := st₂.1.1.isLt
          have hmod : (st₁.1.1.val + r) % M = (st₂.1.1.val + r) % M := hr1.trans heq.symm
          have hrlt : r < M := Nat.mod_lt _ (by omega)
          by_cases c1 : st₁.1.1.val + r < M <;> by_cases c2 : st₂.1.1.val + r < M
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
          · have hsub : st₂.1.1.val + r = (st₂.1.1.val + r - M) + M := by omega
            rw [Nat.mod_eq_of_lt c1, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
            omega
          · have hsub : st₁.1.1.val + r = (st₁.1.1.val + r - M) + M := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at hmod
            omega
          · have s1 : st₁.1.1.val + r = (st₁.1.1.val + r - M) + M := by omega
            have s2 : st₂.1.1.val + r = (st₂.1.1.val + r - M) + M := by omega
            rw [s1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
              s2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
            omega
        refine ⟨List.replicate r a ++ [b, a], ?_⟩
        rw [hu st₁, hu st₂]
        exact ⟨fun _ ↦ hr2, fun _ ↦ hr1⟩
      · refine ⟨[a], ?_⟩
        rw [hacc_a, hacc_a]
        by_cases h1 : false ∈ st₁.1.2 <;> by_cases h2 : false ∈ st₂.1.2 <;> simp_all
    · refine ⟨[], ?_⟩
      rw [hacc_nil, hacc_nil]
      by_cases h1 : true ∈ st₁.1.2 <;> by_cases h2 : true ∈ st₂.1.2 <;> simp_all
  let Idx := Fin (M - 1) ⊕ Fin (M - 1) ⊕ Fin (M - 1) ⊕ Bool
  let target : Idx → Fin M × Set Bool
    | Sum.inl i => (⟨i.val, by have := i.isLt; omega⟩, ∅)
    | Sum.inr (Sum.inl i) => (⟨i.val, by have := i.isLt; omega⟩, {true})
    | Sum.inr (Sum.inr (Sum.inl i)) => (⟨i.val + 1, by have := i.isLt; omega⟩, {false})
    | Sum.inr (Sum.inr (Sum.inr false)) => (⟨M - 1, by omega⟩, Set.univ)
    | Sum.inr (Sum.inr (Sum.inr true)) => (⟨0, by omega⟩, Set.univ)
  have htarget_inj : Function.Injective target := by
    intro x y hxy
    rcases x with i | (i | (i | b₁)) <;> rcases y with j | (j | (j | b₂)) <;>
      simp only [target, Prod.mk.injEq] at hxy
    · congr 1; exact Fin.ext (by simpa using congrArg Fin.val hxy.1)
    · exfalso; have : true ∈ (∅ : Set Bool) := hxy.2 ▸ Set.mem_singleton true; exact this
    · exfalso; have : false ∈ (∅ : Set Bool) := hxy.2 ▸ Set.mem_singleton false; exact this
    · exfalso; cases b₂ <;>
        (simp only [Prod.mk.injEq] at hxy
         have : true ∈ (∅ : Set Bool) := hxy.2 ▸ Set.mem_univ true; exact this)
    · exfalso; have : true ∈ (∅ : Set Bool) := hxy.2.symm ▸ Set.mem_singleton true; exact this
    · congr 2; exact Fin.ext (by simpa using congrArg Fin.val hxy.1)
    · exfalso; have : true ∈ ({false} : Set Bool) := hxy.2 ▸ Set.mem_singleton true
      exact absurd this (by simp)
    · exfalso; cases b₂ <;>
        (simp only [Prod.mk.injEq] at hxy
         have : false ∈ ({true} : Set Bool) := hxy.2 ▸ Set.mem_univ false
         exact absurd this (by simp))
    · exfalso; have : false ∈ (∅ : Set Bool) := hxy.2.symm ▸ Set.mem_singleton false; exact this
    · exfalso; have : false ∈ ({true} : Set Bool) := hxy.2 ▸ Set.mem_singleton false
      exact absurd this (by simp)
    · congr 3; ext; have := congrArg Fin.val hxy.1; dsimp at this; omega
    · exfalso; cases b₂ <;>
        (simp only [Prod.mk.injEq] at hxy
         have : true ∈ ({false} : Set Bool) := hxy.2 ▸ Set.mem_univ true
         exact absurd this (by simp))
    · exfalso; cases b₁ <;>
        (simp only [Prod.mk.injEq] at hxy
         have : true ∈ (∅ : Set Bool) := hxy.2.symm ▸ Set.mem_univ true; exact this)
    · exfalso; cases b₁ <;>
        (simp only [Prod.mk.injEq] at hxy
         have : false ∈ ({true} : Set Bool) := hxy.2.symm ▸ Set.mem_univ false
         exact absurd this (by simp))
    · exfalso; cases b₁ <;>
        (simp only [Prod.mk.injEq] at hxy
         have : true ∈ ({false} : Set Bool) := hxy.2.symm ▸ Set.mem_univ true
         exact absurd this (by simp))
    · cases b₁ <;> cases b₂
      · rfl
      · exfalso; simp only [Prod.mk.injEq] at hxy
        have hv : M - 1 = 0 := congrArg Fin.val hxy.1; omega
      · exfalso; simp only [Prod.mk.injEq] at hxy
        have hv : (0 : ℕ) = M - 1 := congrArg Fin.val hxy.1; omega
      · rfl
  have hreach_idx : ∀ x : Idx, ∃ w : List α, (D.eval w).1 = target x := by
    rintro (i | (i | (i | b₁)))
    · exact hFam1 i.val i.isLt
    · exact hFam2 i.val i.isLt
    · exact hFam3 ⟨i.val + 1, by have := i.isLt; omega⟩ (by dsimp; omega)
    · cases b₁
      · exact hBothLast
      · exact hBothZero
  choose ws hws using hreach_idx
  have hdist : Pairwise fun x y : Idx ↦
      (K * L).reverse.leftQuotient (ws x) ≠ (K * L).reverse.leftQuotient (ws y) := by
    intro x y hne heq
    have hst_ne : D.eval (ws x) ≠ D.eval (ws y) := fun h ↦
      hne (htarget_inj (by rw [← hws x, ← hws y, h]))
    rcases hdist_states (D.eval (ws x)) (D.eval (ws y)) hst_ne with ⟨u, hu⟩
    have hiff : u ∈ (K * L).reverse.leftQuotient (ws x) ↔
        u ∈ (K * L).reverse.leftQuotient (ws y) := by rw [heq]
    simp only [Language.mem_leftQuotient, hKL_rev, DFA.mem_accepts, dfa_eval_append_one] at hiff
    by_cases hx : D.evalFrom (D.eval (ws x)) u ∈ D.accept
    · exact hu.mp hx (hiff.mp hx)
    · exact hx (hu.mpr fun hy ↦ hx (hiff.mpr hy))
  have hcard_gt : 2 ^ (2 ^ 1 + n - 1) < Fintype.card Idx := by
    dsimp [Idx]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    have hpow : 2 ^ (2 + n - 1) = 2 * M := by
      dsimp [M]
      rw [show 2 + n - 1 = n + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    omega
  refine ⟨K, L, hK, hL, fun k hk ↦ ?_⟩
  rcases hasBFA_iff.mp hk with ⟨σ, _, _, M_bfa, hMcard, hMacc⟩
  rw [← hMcard]
  exact bfa_card_ge_of_rev_leftQuotient (by omega) M_bfa hMacc ws hdist hcard_gt

/-- **Theorem 10 (tightness, all `1 ≤ m`, `1 ≤ n`)** (`main.tex:430-436`): over any binary alphabet
(`|Σ| ≥ 2`), for all `1 ≤ m` and `1 ≤ n`, there exist an `m`-state BFA language `K` and an
`n`-state BFA language `L` such that every BFA accepting `K * L` has at least `2^m + n` states. -/
theorem thm_concat_bfa_tight {α : Type u} [Fintype α] (hα : 2 ≤ Fintype.card α)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ K L : Language α, HasBFA K m ∧ HasBFA L n ∧ ∀ k, HasBFA (K * L) k → 2 ^ m + n ≤ k := by
  by_cases hm2 : 2 ≤ m
  · obtain ⟨K, L, hK, hL, _, hbfa⟩ := thm_concat_afa_tight hα hm2 hn
    exact ⟨K, L, hK.hasBFA, hL.hasBFA, hbfa⟩
  · have hm1 : m = 1 := by omega
    subst hm1
    exact thm_concat_bfa_tight_one hα hn

end ConcatOneStateWitness

end Papers.arxiv_2309_02748
