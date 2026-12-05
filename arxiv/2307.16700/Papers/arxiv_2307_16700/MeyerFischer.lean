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
public import Mathlib.Data.Nat.Factors
public import Papers.arxiv_2307_16700.Defs
public import Papers.arxiv_2307_16700.Landau

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Relation
import Papers.arxiv_2307_16700.SweepDivisibility
import Papers.arxiv_2307_16700.SweepFLA

/-!
# Meyer–Fischer Witness Family `L_{n, ℓ}` and Upper Bounds (Section 4)

This module defines the Meyer–Fischer `n`-state `1NFA` `meyerFischerNFA` (Figure 1 of
`arXiv:2307.16700`) over the binary alphabet `BinSym = {a, b}`, its language `meyerFischerLang`,
and the length-restricted language `langL n ℓ = L_{MF_n} ∩ ({a, b}^ℓ)^*`, together with its
`2n`-state reversal `1DFA` (`meyerFischerRevDFA`) and all state upper bounds of Section 4:

- `langL_oneWayDFA` & `langL_oneWayNFA`: **Theorem 2 (`th:Lnl-upperbound1`)** — complete `1DFA` of
  size `(2^n - 1) * ℓ + 1` and `1NFA` of size `n * ℓ`.
- `langL_sweeping_twnfa`: **Theorem 3 Item 1 (`th:Lnl-upperbound2`)** — sweeping `2NFA`
  (`NondetOnlyFirstSweep`) of size `n + primePowSum ℓ + r % 2`.
- `langL_sweeping_fla_repaired`: **Theorem 3 Item 2 (`th:Lnl-upperbound2`, sharp repair)** —
  sweeping `ForgettingLA` (`NondetOnlyFirstSweep`) of size
  `max (n + (r + 1) / 2) (primePowSum ℓ + r % 2)`.
- `langL_sweeping_twdfa` & `langL_sweeping_twdfa_all`: **Theorem 3 Item 3 (`th:Lnl-upperbound2`)**
  — sweeping `2DFA` of size `2 * n + primePowSum ℓ + r % 2` (for `1 < ℓ`) and
  `2 * n + primePowSum ℓ + 2 - r % 2` (for all `0 < ℓ`, matching line 662).
- `langL_landau_fla_repaired`: **Corollary 1 (`cor:Lnl-upperbound3`, sharp repair)** — sweeping
  `ForgettingLA` for `langL n (landau n)` with at most `n + ((landau n).primeFactors.card + 1) / 2`
  states.
-/

public section

namespace Papers.arxiv_2307_16700

/-! ### 1. The Meyer–Fischer automaton `A_{MF_n}` (Figure 1) -/

/-- The `n`-state `1NFA` `A_{MF_n}` of Meyer and Fischer (Figure 1 of `arXiv:2307.16700`):
start and unique accepting state `q_0`, deterministic cycle `q_i --a--> q_{(i+1) mod n}`, and
`q_i --b--> {q_0, q_i}` for `i > 0` (`∅` from `q_0`). -/
def meyerFischerNFA (n : ℕ) (hn : 0 < n) : NFA BinSym (Fin n) where
  start := {⟨0, hn⟩}
  accept := {⟨0, hn⟩}
  step q s := match s with
    | .a => {⟨(q.val + 1) % n, Nat.mod_lt _ hn⟩}
    | .b => if q.val = 0 then ∅ else {⟨0, hn⟩, q}

/-- Language `L_{MF_n}` accepted by `meyerFischerNFA n hn`. -/
def meyerFischerLang (n : ℕ) (hn : 0 < n) : Language BinSym :=
  (meyerFischerNFA n hn).accepts

/-- Membership characterization for `meyerFischerLang n hn`. -/
theorem mem_meyerFischerLang_iff {n : ℕ} (hn : 0 < n) {w : List BinSym} :
    w ∈ meyerFischerLang n hn ↔ w ∈ (meyerFischerNFA n hn).accepts :=
  Iff.rfl

/-- Witness language `L_{n, ℓ} = L_{MF_n} ∩ ({a, b}^ℓ)^*` of Section 4. -/
def langL (n ℓ : ℕ) (hn : 0 < n) : Language BinSym :=
  { w | w ∈ meyerFischerLang n hn ∧ ℓ ∣ w.length }

theorem meyerFischerNFA_start (n : ℕ) (hn : 0 < n) :
    (meyerFischerNFA n hn).start = {⟨0, hn⟩} := by
  unfold meyerFischerNFA; rfl

theorem meyerFischerNFA_accept (n : ℕ) (hn : 0 < n) :
    (meyerFischerNFA n hn).accept = {⟨0, hn⟩} := by
  unfold meyerFischerNFA; rfl

theorem meyerFischerNFA_step_a {n : ℕ} (hn : 0 < n) (q : Fin n) :
    (meyerFischerNFA n hn).step q .a = {⟨(q.val + 1) % n, Nat.mod_lt _ hn⟩} := by
  unfold meyerFischerNFA; rfl

theorem meyerFischerNFA_step_b {n : ℕ} (hn : 0 < n) (q : Fin n) :
    (meyerFischerNFA n hn).step q .b = if q.val = 0 then ∅ else {⟨0, hn⟩, q} := by
  unfold meyerFischerNFA; rfl

theorem mem_langL_iff {n ℓ : ℕ} (hn : 0 < n) {w : List BinSym} :
    w ∈ langL n ℓ hn ↔ ⟨0, hn⟩ ∈ (meyerFischerNFA n hn).eval w ∧ ℓ ∣ w.length := by
  change w ∈ (meyerFischerNFA n hn).accepts ∧ ℓ ∣ w.length ↔ _
  rw [NFA.mem_accepts, meyerFischerNFA_accept]
  simp only [Set.mem_singleton_iff, exists_eq_left, NFA.eval]

/-! ### 2. Basic transition lemmas for `A_{MF_n}` -/

theorem mf_evalFrom_a_pow {n : ℕ} (hn : 0 < n) (S : Set (Fin n)) (k : ℕ) (q : Fin n) :
    q ∈ (meyerFischerNFA n hn).evalFrom S (List.replicate k .a) ↔
      ∃ p ∈ S, q.val = (p.val + k) % n := by
  induction k generalizing S with
  | zero =>
    simp only [List.replicate_zero, NFA.evalFrom_nil, Nat.add_zero]
    constructor
    · intro hq; exact ⟨q, hq, (Nat.mod_eq_of_lt q.isLt).symm⟩
    · rintro ⟨p, hp, hq⟩
      have : p = q := Fin.ext (by rw [hq, Nat.mod_eq_of_lt p.isLt])
      exact this ▸ hp
  | succ k ih =>
    rw [List.replicate_succ, NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨r, hr, hq⟩
      rw [NFA.mem_stepSet] at hr
      obtain ⟨p, hp, hstep⟩ := hr
      rw [meyerFischerNFA_step_a, Set.mem_singleton_iff] at hstep
      refine ⟨p, hp, ?_⟩
      rw [hq, hstep]
      dsimp only
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]
    · rintro ⟨p, hp, hq⟩
      refine ⟨⟨(p.val + 1) % n, Nat.mod_lt _ hn⟩, ?_, ?_⟩
      · rw [NFA.mem_stepSet]; exact ⟨p, hp, by simp [meyerFischerNFA_step_a]⟩
      · dsimp only
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k, ← hq]

theorem mf_eval_a_pow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (meyerFischerNFA n hn).eval (List.replicate k .a) = {⟨k % n, Nat.mod_lt _ hn⟩} := by
  ext q
  rw [NFA.eval, mf_evalFrom_a_pow, meyerFischerNFA_start]
  simp only [Set.mem_singleton_iff, exists_eq_left, Nat.zero_add]
  exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

theorem mf_stepSet_b {n : ℕ} (hn : 0 < n) (S : Set (Fin n)) (q : Fin n) :
    q ∈ (meyerFischerNFA n hn).stepSet S .b ↔
      (q.val = 0 ∧ ∃ p ∈ S, p.val ≠ 0) ∨ (q.val ≠ 0 ∧ q ∈ S) := by
  rw [NFA.mem_stepSet]
  constructor
  · rintro ⟨p, hp, hstep⟩
    rw [meyerFischerNFA_step_b] at hstep
    split_ifs at hstep with hp0
    · exact hstep.elim
    · rcases hstep with rfl | rfl
      · exact Or.inl ⟨rfl, p, hp, hp0⟩
      · exact Or.inr ⟨hp0, hp⟩
  · rintro (⟨hq0, p, hp, hp0⟩ | ⟨hq0, hq⟩)
    · refine ⟨p, hp, ?_⟩
      rw [meyerFischerNFA_step_b, ite_eq_right hp0]
      exact Or.inl (Fin.ext hq0)
    · refine ⟨q, hq, ?_⟩
      rw [meyerFischerNFA_step_b, ite_eq_right hq0]
      exact Or.inr rfl

theorem mf_evalFrom_b_pow {n : ℕ} (hn : 0 < n) (S : Set (Fin n)) {k : ℕ} (hk : 0 < k) :
    (meyerFischerNFA n hn).evalFrom S (List.replicate k .b) =
      (meyerFischerNFA n hn).stepSet S .b := by
  induction k generalizing S with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [NFA.evalFrom]
    | succ k' =>
      rw [List.replicate_succ, NFA.evalFrom_cons, ih _ (Nat.succ_pos _)]
      ext q
      rw [mf_stepSet_b, mf_stepSet_b]
      constructor
      · rintro (⟨hq0, p, hp, hp0⟩ | ⟨hq0, hq⟩)
        · rw [mf_stepSet_b] at hp
          rcases hp with ⟨h0, -⟩ | ⟨-, hpS⟩
          · exact (hp0 h0).elim
          · exact Or.inl ⟨hq0, p, hpS, hp0⟩
        · rcases hq with ⟨h0, -⟩ | ⟨-, hqS⟩
          · exact (hq0 h0).elim
          · exact Or.inr ⟨hq0, hqS⟩
      · rintro (⟨hq0, p, hp, hp0⟩ | ⟨hq0, hq⟩)
        · exact Or.inl ⟨hq0, p, (mf_stepSet_b hn S p).mpr (Or.inr ⟨hp0, hp⟩), hp0⟩
        · exact Or.inr ⟨hq0, Or.inr ⟨hq0, hq⟩⟩

theorem mf_eval_b_cons {n : ℕ} (hn : 0 < n) (w : List BinSym) :
    (meyerFischerNFA n hn).eval (.b :: w) = ∅ := by
  rw [NFA.eval, NFA.evalFrom_cons]
  have hempty : (meyerFischerNFA n hn).stepSet (meyerFischerNFA n hn).start .b = ∅ := by
    ext q
    rw [mf_stepSet_b, meyerFischerNFA_start]
    simp [Fin.ext_iff]
  rw [hempty]
  induction w with
  | nil => simp [NFA.evalFrom]
  | cons c t ih =>
    rw [NFA.evalFrom_cons]
    have h0 : (meyerFischerNFA n hn).stepSet ∅ c = ∅ := by
      ext x; simp only [NFA.mem_stepSet, Set.mem_empty_iff_false, false_and, exists_false]
    rw [h0]
    exact ih

theorem mf_not_mem_b_cons {n ℓ : ℕ} (hn : 0 < n) (w : List BinSym) :
    (.b :: w) ∉ langL n ℓ hn := by
  rw [mem_langL_iff, mf_eval_b_cons]
  simp

/-! ### 3. The `2n`-state reversal `1DFA` for `L_{MF_n}^R` (`[PPS22]`, Theorem 3 Item 3) -/

/-- The `2n`-state `1DFA` accepting `(meyerFischerLang n hn).reverse`:
`(false, i)` represents the singleton `{q_i}` and `(true, i)` represents the complement
`Q_n \ {q_i}` in the subset construction of the reversed NFA `A_{MF_n}^R`. -/
def meyerFischerRevDFA (n : ℕ) (hn : 0 < n) : DFA BinSym (Bool × Fin n) where
  start := (false, ⟨0, hn⟩)
  accept := { s | match s with | (false, i) => i.val = 0 | (true, i) => i.val ≠ 0 }
  step s sym := match s, sym with
    | (b, i), .a => (b, ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩)
    | (false, i), .b => if i.val = 0 then (true, ⟨0, hn⟩) else (false, i)
    | (true, _), .b => (true, ⟨0, hn⟩)

private def revDecode {n : ℕ} : Bool × Fin n → Set (Fin n)
  | (false, i) => {i}
  | (true, i) => { q | q ≠ i }

private lemma revDecode_step {n : ℕ} (hn : 0 < n) (s : Bool × Fin n) (sym : BinSym)
    (q : Fin n) :
    q ∈ revDecode ((meyerFischerRevDFA n hn).step s sym) ↔
      ∃ p ∈ revDecode s, p ∈ (meyerFischerNFA n hn).step q sym := by
  rcases s with ⟨b, i⟩
  cases sym with
  | a =>
    have hprev : ∀ x y : Fin n, (x.val + 1) % n = y.val ↔ x.val = (y.val + n - 1) % n := by
      intro x y
      have hx := x.isLt; have hy := y.isLt
      constructor
      · intro h
        by_cases h1 : x.val + 1 < n
        · rw [Nat.mod_eq_of_lt h1] at h
          have heq : y.val + n - 1 = n + x.val := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hx]
        · have hxlast : x.val = n - 1 := by omega
          have hy0 : y.val = 0 := by rw [← h, hxlast, show n - 1 + 1 = n by omega, Nat.mod_self]
          rw [hy0, Nat.zero_add, Nat.mod_eq_of_lt (by omega), hxlast]
      · intro h
        by_cases hy0 : y.val = 0
        · rw [hy0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h
          rw [h, show n - 1 + 1 = n by omega, Nat.mod_self, hy0]
        · have heq : y.val + n - 1 = n + (y.val - 1) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
          rw [h, show y.val - 1 + 1 = y.val by omega, Nat.mod_eq_of_lt hy]
    cases b with
    | false =>
      simp only [meyerFischerRevDFA, revDecode, Set.mem_singleton_iff, meyerFischerNFA_step_a,
        exists_eq_left]
      exact ⟨fun h => Fin.ext ((hprev q i).mpr (congrArg Fin.val h)).symm,
        fun h => Fin.ext ((hprev q i).mp (congrArg Fin.val h).symm)⟩
    | true =>
      simp only [meyerFischerRevDFA, revDecode, meyerFischerNFA_step_a, Set.mem_singleton_iff]
      change q ≠ ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩ ↔
        ∃ p : Fin n, p ≠ i ∧ p = ⟨(q.val + 1) % n, Nat.mod_lt _ hn⟩
      simp only [exists_eq_right]
      constructor
      · intro hne heq
        exact hne (Fin.ext ((hprev q i).mp (congrArg Fin.val heq)))
      · intro hne heq
        exact hne (Fin.ext ((hprev q i).mpr (congrArg Fin.val heq)))
  | b =>
    cases b with
    | false =>
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
        simp only [meyerFischerRevDFA, hi0, ↓reduceIte, revDecode, Set.mem_singleton_iff,
          exists_eq_left, meyerFischerNFA_step_b]
        change q ≠ ⟨0, hn⟩ ↔ _
        by_cases hq0 : q.val = 0
        · simp [hq0, Fin.ext_iff]
        · simp only [hq0, ↓reduceIte, ne_eq, Fin.ext_iff, hi_eq, Set.mem_insert_iff,
            Set.mem_singleton_iff, true_or, iff_true]
          exact not_false
      · simp only [meyerFischerRevDFA, hi0, ↓reduceIte, revDecode, Set.mem_singleton_iff,
          exists_eq_left, meyerFischerNFA_step_b]
        by_cases hq0 : q.val = 0
        · simp only [hq0, ↓reduceIte, Set.mem_empty_iff_false, iff_false]
          intro h; exact hi0 (by rw [← h, hq0])
        · simp only [hq0, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro rfl; exact Or.inr rfl
          · rintro (h | h)
            · exact (hi0 (congrArg Fin.val h)).elim
            · exact h.symm
    | true =>
      simp only [meyerFischerRevDFA, revDecode, meyerFischerNFA_step_b]
      change q ≠ ⟨0, hn⟩ ↔
        ∃ p : Fin n, p ≠ i ∧ p ∈ (if q.val = 0 then (∅ : Set (Fin n)) else {⟨0, hn⟩, q})
      by_cases hq0 : q.val = 0
      · simp [hq0, Fin.ext_iff]
      · simp only [hq0, ↓reduceIte, ne_eq, Fin.ext_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        refine ⟨fun _ => ?_, fun _ => not_false⟩
        by_cases hi0 : i.val = 0
        · exact ⟨q, fun h => hq0 (by rw [h, hi0]), Or.inr rfl⟩
        · exact ⟨⟨0, hn⟩, fun h => hi0 h.symm, Or.inl rfl⟩

/-- `meyerFischerRevDFA n hn` accepts `w` iff `w.reverse ∈ meyerFischerLang n hn`. -/
theorem meyerFischerRevDFA_accepts {n : ℕ} (hn : 0 < n) (w : List BinSym) :
    w ∈ (meyerFischerRevDFA n hn).accepts ↔ w.reverse ∈ meyerFischerLang n hn := by
  have heval : ∀ (u : List BinSym) (q : Fin n),
      q ∈ revDecode ((meyerFischerRevDFA n hn).eval u) ↔
        ⟨0, hn⟩ ∈ (meyerFischerNFA n hn).evalFrom {q} u.reverse := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro q
      simp [DFA.eval, DFA.evalFrom, meyerFischerRevDFA, revDecode, NFA.evalFrom, eq_comm]
    | append_singleton u c ih =>
      intro q
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, NFA.evalFrom_cons]
      have hstep_dfa : (meyerFischerRevDFA n hn).eval (u ++ [c]) =
          (meyerFischerRevDFA n hn).step ((meyerFischerRevDFA n hn).eval u) c := by
        simp [DFA.eval, DFA.evalFrom]
      rw [hstep_dfa, revDecode_step]
      have hstep_nfa : (meyerFischerNFA n hn).stepSet {q} c = (meyerFischerNFA n hn).step q c := by
        ext r; simp only [NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left]
      rw [hstep_nfa]
      have hfold_mem : ∀ (S : Set (Fin n)) (v : List BinSym) (t : Fin n),
          t ∈ (meyerFischerNFA n hn).evalFrom S v ↔
            ∃ p ∈ S, t ∈ (meyerFischerNFA n hn).evalFrom {p} v := by
        intro S v
        induction v generalizing S with
        | nil => intro t; simp [NFA.evalFrom]
        | cons x xs ihv =>
          intro t
          rw [NFA.evalFrom_cons, ihv]
          constructor
          · rintro ⟨r, hr, hrx⟩
            rw [NFA.mem_stepSet] at hr
            obtain ⟨p, hp, hpr⟩ := hr
            exact ⟨p, hp, by
              rw [NFA.evalFrom_cons, ihv]
              exact ⟨r, by rw [NFA.mem_stepSet]; exact ⟨p, rfl, hpr⟩, hrx⟩⟩
          · rintro ⟨p, hp, hpx⟩
            rw [NFA.evalFrom_cons, ihv] at hpx
            obtain ⟨r, hr, hrx⟩ := hpx
            simp only [NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left] at hr
            exact ⟨r, by rw [NFA.mem_stepSet]; exact ⟨p, hp, hr⟩, hrx⟩
      rw [hfold_mem]
      constructor
      · rintro ⟨p, hp, hqp⟩; exact ⟨p, hqp, (ih p).mp hp⟩
      · rintro ⟨p, hqp, hp⟩; exact ⟨p, (ih p).mpr hp, hqp⟩
  rw [DFA.mem_accepts, meyerFischerLang, NFA.mem_accepts, meyerFischerNFA_accept]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  rw [meyerFischerNFA_start, ← heval w ⟨0, hn⟩]
  cases h : (meyerFischerRevDFA n hn).eval w with
  | mk b i =>
    cases b with
    | false => simp [meyerFischerRevDFA, revDecode, Fin.ext_iff, eq_comm]
    | true => simp [meyerFischerRevDFA, revDecode, Fin.ext_iff, ne_comm]

/-! ### 4. Theorem 2 (`th:Lnl-upperbound1`): One-way DFA and NFA upper bounds -/

/-- **Theorem 2 (`th:Lnl-upperbound1`, DFA part)**: for every `n, ℓ > 0`, there is a complete
`1DFA` with `(2 ^ n - 1) * ℓ + 1` states accepting `langL n ℓ hn`. -/
theorem langL_oneWayDFA {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) :
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA BinSym Q),
      Fintype.card Q = (2 ^ n - 1) * ℓ + 1 ∧ D.accepts = langL n ℓ hn := by
  classical
  let NonEmptySub := { S : Finset (Fin n) // S.Nonempty }
  let Q := Option (NonEmptySub × Fin ℓ)
  let stepFinset (S : Finset (Fin n)) (c : BinSym) : Finset (Fin n) :=
    Finset.univ.filter (fun q => q ∈ (meyerFischerNFA n hn).stepSet (S : Set (Fin n)) c)
  have hstep_coe : ∀ S c, (stepFinset S c : Set (Fin n)) =
      (meyerFischerNFA n hn).stepSet (S : Set (Fin n)) c := by
    intro S c; ext q; simp [stepFinset]
  let startS : NonEmptySub := ⟨{⟨0, hn⟩}, Finset.singleton_nonempty _⟩
  let D : DFA BinSym Q :=
    { start := some (startS, ⟨0, hℓ⟩)
      accept := { s | match s with
        | none => False
        | some (S, r) => ⟨0, hn⟩ ∈ S.val ∧ r.val = 0 }
      step := fun s c => match s with
        | none => none
        | some (S, r) =>
          let S' := stepFinset S.val c
          if hne : S'.Nonempty then
            some (⟨S', hne⟩, ⟨(r.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩)
          else none }
  have hcard : Fintype.card Q = (2 ^ n - 1) * ℓ + 1 := by
    change Fintype.card (Option (NonEmptySub × Fin ℓ)) = _
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hne_card : Fintype.card NonEmptySub = 2 ^ n - 1 := by
      have h1 := Fintype.card_subtype_compl (fun S : Finset (Fin n) => S = ∅)
      have h2 : Fintype.card { S : Finset (Fin n) // S = ∅ } = 1 :=
        Fintype.card_unique
      have h3 : Fintype.card (Finset (Fin n)) = 2 ^ n := by simp
      have h4 : Fintype.card NonEmptySub = Fintype.card { S : Finset (Fin n) // ¬ S = ∅ } :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun S => Finset.nonempty_iff_ne_empty)
      omega
    rw [hne_card]
  have heval : ∀ w : List BinSym,
      match D.eval w with
      | none => (meyerFischerNFA n hn).eval w = ∅
      | some (S, r) => (S.val : Set (Fin n)) = (meyerFischerNFA n hn).eval w ∧
          r.val = w.length % ℓ := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      simp [D, startS, DFA.eval, DFA.evalFrom, NFA.eval, NFA.evalFrom, meyerFischerNFA_start]
    | append_singleton w c ih =>
      have hd : D.eval (w ++ [c]) = D.step (D.eval w) c := by simp [DFA.eval, DFA.evalFrom]
      have hnfa : (meyerFischerNFA n hn).eval (w ++ [c]) =
          (meyerFischerNFA n hn).stepSet ((meyerFischerNFA n hn).eval w) c := by
        rw [NFA.eval, NFA.evalFrom, List.foldl_append]; rfl
      rw [hd, hnfa]
      cases hdw : D.eval w with
      | none =>
        rw [hdw] at ih
        simp only [D, ih]
        ext q; simp only [NFA.mem_stepSet, Set.mem_empty_iff_false, false_and, exists_false]
      | some Sr =>
        rcases Sr with ⟨S, r⟩
        rw [hdw] at ih
        dsimp only [D]
        split_ifs with hne
        · refine ⟨?_, ?_⟩
          · rw [hstep_coe, ih.1]
          · simp only [List.length_append, List.length_singleton, ih.2, Nat.mod_add_mod]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [← ih.1, ← hstep_coe, hne]; simp
  refine ⟨Q, inferInstance, D, hcard, ?_⟩
  ext w
  rw [DFA.mem_accepts, mem_langL_iff]
  have h := heval w
  cases hdw : D.eval w with
  | none =>
    rw [hdw] at h
    simp [D, h]
  | some Sr =>
    rcases Sr with ⟨S, r⟩
    rw [hdw] at h
    change (⟨0, hn⟩ ∈ S.val ∧ r.val = 0) ↔ _
    rw [← Finset.mem_coe, h.1, h.2, Nat.dvd_iff_mod_eq_zero]

/-- **Theorem 2 (`th:Lnl-upperbound1`, NFA part)**: for every `n, ℓ > 0`, there is a `1NFA` with
`n * ℓ` states accepting `langL n ℓ hn`. -/
theorem langL_oneWayNFA {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) :
    ∃ (Q : Type) (_ : Fintype Q) (N : NFA BinSym Q),
      Fintype.card Q = n * ℓ ∧ N.accepts = langL n ℓ hn := by
  let N : NFA BinSym (Fin n × Fin ℓ) :=
    { start := {(⟨0, hn⟩, ⟨0, hℓ⟩)}
      accept := {(⟨0, hn⟩, ⟨0, hℓ⟩)}
      step := fun ⟨q, r⟩ c =>
        { p | p.1 ∈ (meyerFischerNFA n hn).step q c ∧ p.2.val = (r.val + 1) % ℓ } }
  have hcard : Fintype.card (Fin n × Fin ℓ) = n * ℓ := by simp
  have heval : ∀ (w : List BinSym) (p : Fin n × Fin ℓ),
      p ∈ N.eval w ↔ p.1 ∈ (meyerFischerNFA n hn).eval w ∧ p.2.val = w.length % ℓ := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro ⟨q, r⟩
      simp [N, NFA.eval, NFA.evalFrom, meyerFischerNFA_start, Prod.ext_iff, Fin.ext_iff]
    | append_singleton w c ih =>
      intro ⟨q, r⟩
      have h1 : N.eval (w ++ [c]) = N.stepSet (N.eval w) c := by
        rw [NFA.eval, NFA.evalFrom, List.foldl_append]; rfl
      have h2 : (meyerFischerNFA n hn).eval (w ++ [c]) =
          (meyerFischerNFA n hn).stepSet ((meyerFischerNFA n hn).eval w) c := by
        rw [NFA.eval, NFA.evalFrom, List.foldl_append]; rfl
      rw [h1, h2, NFA.mem_stepSet, NFA.mem_stepSet]
      constructor
      · rintro ⟨⟨q₀, r₀⟩, hp0, hstep⟩
        obtain ⟨hq0, hr0⟩ := (ih (q₀, r₀)).mp hp0
        refine ⟨⟨q₀, hq0, hstep.1⟩, ?_⟩
        rw [hstep.2, hr0, List.length_append, List.length_singleton, Nat.mod_add_mod]
      · rintro ⟨⟨q₀, hq0, hstep⟩, hlen⟩
        refine ⟨(q₀, ⟨w.length % ℓ, Nat.mod_lt _ hℓ⟩), (ih _).mpr ⟨hq0, rfl⟩, hstep, ?_⟩
        rw [hlen, List.length_append, List.length_singleton, Nat.mod_add_mod]
  refine ⟨Fin n × Fin ℓ, inferInstance, N, hcard, ?_⟩
  ext w
  rw [NFA.mem_accepts, mem_langL_iff]
  simp only [N, Set.mem_singleton_iff, exists_eq_left]
  change (⟨0, hn⟩, ⟨0, hℓ⟩) ∈ N.eval w ↔ _
  rw [heval, Nat.dvd_iff_mod_eq_zero]
  simp only [eq_comm]

/-! ### 5. Theorem 3 (`th:Lnl-upperbound2`) and Corollary 1 (`cor:Lnl-upperbound3`) -/

/-- **Theorem 3 Item 1 (`th:Lnl-upperbound2`)**: `langL n ℓ hn` is accepted by a sweeping `2NFA`
with `n + primePowSum ℓ + ℓ.primeFactors.card % 2` states using nondeterminism only in the first
sweep. -/
theorem langL_sweeping_twnfa {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) :
    ∃ (Q : Type) (_ : Fintype Q) (M : TwoWayFA BinSym Q),
      Fintype.card Q = n + primePowSum ℓ + ℓ.primeFactors.card % 2 ∧
      M.IsSweeping ∧
      M.NondetOnlyFirstSweep ∧
      M.accepts = langL n ℓ hn := by
  obtain ⟨Q, hF, M, hcard, hsweep, hnondet, -, hacc⟩ :=
    twoWay_nfa_inter_len hn hℓ (meyerFischerNFA n hn)
      (meyerFischerNFA_start n hn) (meyerFischerNFA_accept n hn)
  exact ⟨Q, hF, M, hcard, hsweep, hnondet, hacc⟩

/-- **Theorem 3 Item 2 (`th:Lnl-upperbound2`, sharp repair)**: `langL n ℓ hn` is accepted by a
sweeping `ForgettingLA` with `max (n + (r + 1) / 2) (primePowSum ℓ + r % 2)` states (where
`r = ℓ.primeFactors.card`) using nondeterminism only in the first sweep. -/
theorem langL_sweeping_fla_repaired {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) :
    ∃ (Q : Type) (_ : Fintype Q) (M : ForgettingLA BinSym Q),
      Fintype.card Q =
        max (n + (ℓ.primeFactors.card + 1) / 2) (primePowSum ℓ + ℓ.primeFactors.card % 2) ∧
      M.IsSweeping ∧
      M.NondetOnlyFirstSweep ∧
      M.accepts = langL n ℓ hn := by
  obtain ⟨Q, hF, M, hcard, hsweep, hnondet, -, hacc⟩ :=
    fla_inter_len_repaired hn hℓ (meyerFischerNFA n hn)
      (meyerFischerNFA_start n hn) (meyerFischerNFA_accept n hn)
  exact ⟨Q, hF, M, hcard, hsweep, hnondet, hacc⟩

/-- **Corollary 1 (`cor:Lnl-upperbound3`, sharp repair)**: for every `n > 0`,
`langL n (landau n) hn` is accepted by a sweeping `ForgettingLA` with at most
`n + ((landau n).primeFactors.card + 1) / 2` states (matching `n + 1` whenever
`(landau n).primeFactors.card ≤ 2`, i.e., for all `1 ≤ n ≤ 11`). -/
theorem langL_landau_fla_repaired {n : ℕ} (hn : 0 < n) :
    ∃ (Q : Type) (_ : Fintype Q) (M : ForgettingLA BinSym Q),
      Fintype.card Q ≤ n + ((landau n).primeFactors.card + 1) / 2 ∧
      M.IsSweeping ∧
      M.NondetOnlyFirstSweep ∧
      M.accepts = langL n (landau n) hn := by
  obtain ⟨Q, hF, M, hcard, hsweep, hnondet, hacc⟩ :=
    langL_sweeping_fla_repaired hn (landau_pos n)
  have hsum : primePowSum (landau n) ≤ n := primePowSum_landau_le n
  have hle : Fintype.card Q ≤ n + ((landau n).primeFactors.card + 1) / 2 := by
    rw [hcard]
    apply max_le le_rfl
    omega
  exact ⟨Q, hF, M, hle, hsweep, hnondet, hacc⟩

/-- **Theorem 3 Item 3 (`th:Lnl-upperbound2`, `1 < ℓ`)**: for every `n > 0` and `1 < ℓ`,
`langL n ℓ hn` is accepted by a sweeping `2DFA` with
`2 * n + primePowSum ℓ + ℓ.primeFactors.card % 2` states (following lines 662–669 of
`arXiv:2307.16700`: sweep 1 checks `p_1^{k_1}`, sweep 2 simulates `meyerFischerRevDFA` right-to-left
and sweeps `2 .. r` check `p_2^{k_2}, ..., p_r^{k_r}`). -/
theorem langL_sweeping_twdfa {n ℓ : ℕ} (hn : 0 < n) (hℓ : 1 < ℓ) :
    ∃ (Q : Type) (_ : Fintype Q) (M : TwoWayFA BinSym Q),
      Fintype.card Q = 2 * n + primePowSum ℓ + ℓ.primeFactors.card % 2 ∧
      M.IsSweeping ∧
      M.IsDeterministic ∧
      M.accepts = langL n ℓ hn := by
  classical
  have hℓ_pos : 0 < ℓ := by omega
  let ds := primePowerList ℓ
  let r := ds.length
  have hr_eq : r = ℓ.primeFactors.card := primePowerList_length ℓ
  have hr_pos : 0 < r := by
    rw [hr_eq, Finset.card_pos]
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : ℓ ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
  have hds_pos : ∀ i : Fin r, 0 < ds[i.val] := fun i =>
    lt_trans Nat.zero_lt_one (primePowerList_gt_one (List.getElem_mem i.isLt))
  let nextMod (i : Fin r) (j : Fin ds[i.val]) : Fin ds[i.val] :=
    ⟨(j.val + 1) % ds[i.val], Nat.mod_lt _ (hds_pos i)⟩
  let zeroFin (i : Fin r) : Fin ds[i.val] := ⟨0, hds_pos i⟩
  let revD := meyerFischerRevDFA n hn
  let Q' := (Bool × Fin n) ⊕ SweepTailState ds
  -- Sweep 0 (L→R): `.inr (.inl ⟨0, j⟩)` checks `ds[0]`, then at `◁` enters `.inl revD.start` (R→L).
  -- Sweep 1 (R→L): `.inl s` runs `revD`, at `▷` enters `.inr (.inl ⟨1, 0⟩)` (or `.inr (.inr 0)`).
  -- Sweeps `1 ≤ i < r`: `i` odd is L→R, `i` even is R→L.
  let M : TwoWayFA BinSym Q' :=
    { start := .inr (.inl ⟨⟨0, hr_pos⟩, zeroFin ⟨0, hr_pos⟩⟩)
      accept := { s | match s with
        | .inl _ => False
        | .inr (.inl ⟨i, j⟩) => i.val + 1 = r ∧ i.val % 2 = 1 ∧ j.val = 0
        | .inr (.inr _) => True }
      δ := fun s sym => match s, sym with
        | .inr (.inl ⟨i, j⟩), .input _ =>
          if i.val = 0 ∨ i.val % 2 = 1 then { (.inr (.inl ⟨i, nextMod i j⟩), .right) }
          else { (.inr (.inl ⟨i, nextMod i j⟩), .left) }
        | .inr (.inl ⟨i, j⟩), .rend =>
          if i.val = 0 ∧ j.val = 0 then { (.inl revD.start, .left) }
          else if i.val % 2 = 1 ∧ j.val = 0 then
            if hnext : i.val + 1 < r then
              { (.inr (.inl ⟨⟨i.val + 1, hnext⟩, zeroFin ⟨i.val + 1, hnext⟩⟩), .left) }
            else { (.inr (.inl ⟨i, j⟩), .right) }
          else ∅
        | .inr (.inl ⟨i, j⟩), .lend =>
          if hcond : i.val ≠ 0 ∧ i.val % 2 = 0 ∧ j.val = 0 then
            if hnext : i.val + 1 < r then
              { (.inr (.inl ⟨⟨i.val + 1, hnext⟩, zeroFin ⟨i.val + 1, hnext⟩⟩), .right) }
            else { (.inr (.inr ⟨0, by have := i.isLt; have := hcond.2.1; omega⟩), .right) }
          else ∅
        | .inl q, .input c => { (.inl (revD.step q c), .left) }
        | .inl q, .lend =>
          if q ∈ revD.accept then
            if h1 : 1 < r then
              { (.inr (.inl ⟨⟨1, h1⟩, zeroFin ⟨1, h1⟩⟩), .right) }
            else { (.inr (.inr ⟨0, by omega⟩), .right) }
          else ∅
        | .inl _, .rend => ∅
        | .inr (.inr k), .input _ => { (.inr (.inr k), .right) }
        | .inr (.inr k), .rend => { (.inr (.inr k), .right) }
        | .inr (.inr _), .lend => ∅ }
  have hcard : Fintype.card Q' = 2 * n + primePowSum ℓ + ℓ.primeFactors.card % 2 := by
    change Fintype.card ((Bool × Fin n) ⊕ SweepTailState ds) = _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      card_sweepTailState, primePowerList_sum, primePowerList_length]
    omega
  have hdet : M.IsDeterministic := by
    rw [TwoWayFA.isDeterministic_iff]
    intro s sym
    cases s with
    | inl q =>
      cases sym <;> dsimp only [M] <;> (try split_ifs) <;>
        first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
    | inr t =>
      cases t with
      | inl ij =>
        rcases ij with ⟨i, j⟩
        cases sym <;> dsimp only [M] <;> split_ifs <;>
          first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
      | inr k =>
        cases sym <;> dsimp only [M] <;>
          first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
  have hdir_in : ∀ (s : Q') (c : BinSym) (s' : Q') (d : Dir),
      (s', d) ∈ M.δ s (.input c) →
      (match s with
        | .inl _ => d = .left ∧ ∃ q', s' = .inl q'
        | .inr (.inl ⟨i, _⟩) =>
          ((i.val = 0 ∨ i.val % 2 = 1) → d = .right ∧ ∃ j', s' = .inr (.inl ⟨i, j'⟩)) ∧
          ((i.val ≠ 0 ∧ i.val % 2 = 0) → d = .left ∧ ∃ j', s' = .inr (.inl ⟨i, j'⟩))
        | .inr (.inr k) => d = .right ∧ s' = .inr (.inr k)) := by
    intro s c s' d hmem
    cases s with
    | inl q =>
      simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      exact ⟨hmem.2, revD.step q c, hmem.1⟩
    | inr t =>
      cases t with
      | inl ij =>
        rcases ij with ⟨i, j⟩
        dsimp only [M] at hmem
        split_ifs at hmem with hlr
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          exact ⟨fun _ => ⟨hmem.2, nextMod i j, hmem.1⟩, fun h => by omega⟩
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          exact ⟨fun h => (hlr h).elim, fun _ => ⟨hmem.2, nextMod i j, hmem.1⟩⟩
      | inr k =>
        simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        exact ⟨hmem.2, hmem.1⟩
  have hsweep : M.IsSweeping := by
    rw [TwoWayFA.isSweeping_iff]
    intro w c₁ c₂ c₃ d₁ d₂ _ h12 h23 hpos1 hpos2
    rw [TwoWayFA.stepDir_iff] at h12 h23
    rw [twoWayTape_of_le w hpos1 hpos2] at h23
    have hd2 := hdir_in c₂.state _ c₃.state d₂ h23.2.1
    by_cases h1_zero : c₁.pos = 0
    · have hd1 : d₁ = .right := by
        cases d₁ <;> (try rfl); have := h12.2.2; dsimp only at this; omega
      subst hd1
      rw [h1_zero, twoWayTape_zero] at h12
      have hmem := h12.2.1
      cases hc1 : c₁.state with
      | inl q =>
        rw [hc1] at hmem; dsimp only [M] at hmem
        split_ifs at hmem
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rw [hmem.1] at hd2; exact (hd2.1 (Or.inr rfl)).1.symm
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rw [hmem.1] at hd2; exact hd2.1.symm
        · exact hmem.elim
      | inr t =>
        cases t with
        | inl ij =>
          rcases ij with ⟨i, j⟩
          rw [hc1] at hmem; dsimp only [M] at hmem
          split_ifs at hmem with hcond hnext
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rw [hmem.1] at hd2; exact (hd2.1 (Or.inr (by dsimp only; omega))).1.symm
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rw [hmem.1] at hd2; exact hd2.1.symm
          · exact hmem.elim
        | inr _ => rw [hc1] at hmem; exact hmem.elim
    · by_cases h1_rend : c₁.pos = w.length + 1
      · have hd1 : d₁ = .left := by
          cases d₁ <;> (try rfl); have := h12.2.2; dsimp only at this; omega
        subst hd1
        rw [h1_rend, twoWayTape_rend w (by omega)] at h12
        have hmem := h12.2.1
        cases hc1 : c₁.state with
        | inl _ => rw [hc1] at hmem; exact hmem.elim
        | inr t =>
          cases t with
          | inl ij =>
            rcases ij with ⟨i, j⟩
            rw [hc1] at hmem; dsimp only [M] at hmem
            split_ifs at hmem with h0 h1 hnext
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
              rw [hmem.1] at hd2; exact hd2.1.symm
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
              rw [hmem.1] at hd2; exact (hd2.2 ⟨by dsimp only; omega, by dsimp only; omega⟩).1.symm
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem; cases hmem.2
            · exact hmem.elim
          | inr _ =>
            rw [hc1] at hmem
            simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            cases hmem.2
      · rw [twoWayTape_of_le w (by omega) (by omega)] at h12
        have hd1 := hdir_in c₁.state _ c₂.state d₁ h12.2.1
        cases hc1 : c₁.state with
        | inl _ =>
          rw [hc1] at hd1; obtain ⟨rfl, q', hq'⟩ := hd1; rw [hq'] at hd2; exact hd2.1.symm
        | inr t =>
          cases t with
          | inl ij =>
            rcases ij with ⟨i, j⟩
            rw [hc1] at hd1
            by_cases hlr : i.val = 0 ∨ i.val % 2 = 1
            · obtain ⟨rfl, j', hj'⟩ := hd1.1 hlr; rw [hj'] at hd2; exact (hd2.1 hlr).1.symm
            · have hrl : i.val ≠ 0 ∧ i.val % 2 = 0 := by omega
              obtain ⟨rfl, j', hj'⟩ := hd1.2 hrl; rw [hj'] at hd2; exact (hd2.2 hrl).1.symm
          | inr _ =>
            rw [hc1] at hd1; obtain ⟨rfl, hk⟩ := hd1; rw [hk] at hd2; exact hd2.1.symm
  have hdet_step : ∀ {w : List BinSym} {c c₁ c₂ : TWConfig Q'},
      M.Step w c c₁ → M.Step w c c₂ → c₁ = c₂ := by
    intro w c c₁ c₂ h1 h2
    obtain ⟨d₁, hsd1⟩ := TwoWayFA.step_iff.mp h1
    obtain ⟨d₂, hsd2⟩ := TwoWayFA.step_iff.mp h2
    rw [TwoWayFA.stepDir_iff] at hsd1 hsd2
    have heq := TwoWayFA.isDeterministic_iff.mp hdet c.state (twoWayTape w c.pos) hsd1.2.1 hsd2.2.1
    have hst := (Prod.mk.inj heq).1
    have hd := (Prod.mk.inj heq).2
    subst hd
    have hpos : c₁.pos = c₂.pos := by cases d₁ <;> dsimp only at hsd1 hsd2 <;> omega
    exact TWConfig.ext hst hpos
  have hdet_acc_iff : ∀ {w : List BinSym} {c₁ c₂ : TWConfig Q'},
      M.Reaches w c₁ c₂ → c₂.pos ≤ w.length + 1 →
      ((∃ c, M.Reaches w c₁ c ∧ M.IsAccepting w c) ↔
        (∃ c, M.Reaches w c₂ c ∧ M.IsAccepting w c)) := by
    intro w c₁ c₂ h12 hp2
    constructor
    · rintro ⟨c, h1c, hacc_c⟩
      have hpos_acc : c.pos = w.length + 2 := (TwoWayFA.isAccepting_iff.mp hacc_c).1
      suffices h : ∀ a b, M.Reaches w a b → M.Reaches w a c → b.pos ≤ w.length + 1 →
          M.Reaches w b c from ⟨c, h c₁ c₂ h12 h1c hp2, hacc_c⟩
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => intro hac _; exact hac
      | @head a a' hstep hrest ih =>
        intro hac hb_le
        rcases Relation.ReflTransGen.cases_head hac with rfl | ⟨a_mid, hstep', hrest'⟩
        · obtain ⟨_, hsd⟩ := TwoWayFA.step_iff.mp hstep
          rw [TwoWayFA.stepDir_iff] at hsd; omega
        · have heq := hdet_step hstep hstep'; subst heq; exact ih hrest' hb_le
    · rintro ⟨c, h2c, hacc_c⟩; exact ⟨c, h12.trans h2c, hacc_c⟩
  have hlr_sweep : ∀ (w : List BinSym) (i : Fin r) (hlr : i.val = 0 ∨ i.val % 2 = 1)
      (k : ℕ) (hk : k ≤ w.length),
      M.Reaches w ⟨.inr (.inl ⟨i, zeroFin i⟩), 1⟩
        ⟨.inr (.inl ⟨i, ⟨k % ds[i.val], Nat.mod_lt _ (hds_pos i)⟩⟩), k + 1⟩ := by
    intro w i hlr k
    induction k with
    | zero => intro _; simpa [zeroFin] using Relation.ReflTransGen.refl
    | succ k ihk =>
      intro hk
      refine .tail (ihk (by omega)) (TwoWayFA.step_iff.mpr ⟨.right, TwoWayFA.stepDir_iff.mpr
        ⟨by dsimp only; omega, ?_, rfl⟩⟩)
      dsimp only; rw [twoWayTape_of_le w (by omega) (by omega)]
      dsimp only [M]; rw [ite_eq_left hlr, Set.mem_singleton_iff]
      refine Prod.ext (congrArg Sum.inr (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq ?_)))) rfl
      apply Fin.ext; simp [nextMod, Nat.add_mod]
  have hrl_sweep : ∀ (w : List BinSym) (i : Fin r) (hrl : i.val ≠ 0 ∧ i.val % 2 = 0)
      (k : ℕ) (hk : k ≤ w.length),
      M.Reaches w ⟨.inr (.inl ⟨i, zeroFin i⟩), w.length⟩
        ⟨.inr (.inl ⟨i, ⟨k % ds[i.val], Nat.mod_lt _ (hds_pos i)⟩⟩), w.length - k⟩ := by
    intro w i hrl k
    induction k with
    | zero => intro _; simpa [zeroFin] using Relation.ReflTransGen.refl
    | succ k ihk =>
      intro hk
      refine .tail (ihk (by omega)) (TwoWayFA.step_iff.mpr ⟨.left, TwoWayFA.stepDir_iff.mpr
        ⟨by dsimp only; omega, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩)
      dsimp only; rw [twoWayTape_of_le w (by omega) (by omega)]
      dsimp only [M]; rw [ite_eq_right (by omega : ¬ (i.val = 0 ∨ i.val % 2 = 1)),
        Set.mem_singleton_iff]
      refine Prod.ext (congrArg Sum.inr (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq ?_)))) rfl
      apply Fin.ext; simp [nextMod, Nat.add_mod]
  have hextra_sweep : ∀ (w : List BinSym) (k : Fin (r % 2)) (m : ℕ) (hm : m ≤ w.length),
      M.Reaches w ⟨.inr (.inr k), 1⟩ ⟨.inr (.inr k), m + 1⟩ := by
    intro w k m
    induction m with
    | zero => intro _; exact .refl
    | succ m ihm =>
      intro hm
      refine .tail (ihm (by omega)) (TwoWayFA.step_iff.mpr ⟨.right, TwoWayFA.stepDir_iff.mpr
        ⟨by dsimp only; omega, ?_, rfl⟩⟩)
      dsimp only; rw [twoWayTape_of_le w (by omega) (by omega)]; simp [M]
  have hrev_sweep : ∀ (w : List BinSym) (k : ℕ) (hk : k ≤ w.length),
      M.Reaches w ⟨.inl revD.start, w.length⟩
        ⟨.inl (revD.eval ((w.drop (w.length - k)).reverse)), w.length - k⟩ := by
    intro w k
    induction k with
    | zero =>
      intro _; simp only [Nat.sub_zero, List.drop_length, List.reverse_nil, DFA.eval,
        DFA.evalFrom_nil]; exact .refl
    | succ k ihk =>
      intro hk
      refine .tail (ihk (by omega)) (TwoWayFA.step_iff.mpr ⟨.left, TwoWayFA.stepDir_iff.mpr
        ⟨by dsimp only; omega, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩)
      dsimp only; rw [twoWayTape_of_le w (by omega) (by omega)]
      simp only [M, Set.mem_singleton_iff, Prod.mk.injEq, and_true]
      have hdrop : w.drop (w.length - (k + 1)) =
          w[w.length - k - 1]'(by omega) :: w.drop (w.length - k) := by
        have hidx : w.length - (k + 1) = w.length - k - 1 := by omega
        rw [hidx, List.drop_eq_getElem_cons (by omega)]
        congr 2; omega
      rw [hdrop, List.reverse_cons]
      simp [DFA.eval, DFA.evalFrom]
  have htail_iff : ∀ (w : List BinSym) (i : ℕ) (hi1 : 1 ≤ i) (hi : i < r),
      (∃ c, M.Reaches w
        ⟨.inr (.inl ⟨⟨i, hi⟩, zeroFin ⟨i, hi⟩⟩), if i % 2 = 1 then 1 else w.length⟩ c ∧
        M.IsAccepting w c) ↔
      ∀ k : Fin r, i ≤ k.val → ds[k.val] ∣ w.length := by
    intro w i hi1 hi
    suffices hdesc : ∀ (d i : ℕ) (hi1 : 1 ≤ i) (hi : i < r), r - 1 - i = d →
        ((∃ c, M.Reaches w
          ⟨.inr (.inl ⟨⟨i, hi⟩, zeroFin ⟨i, hi⟩⟩), if i % 2 = 1 then 1 else w.length⟩ c ∧
          M.IsAccepting w c) ↔
        ∀ k : Fin r, i ≤ k.val → ds[k.val] ∣ w.length) from
      hdesc (r - 1 - i) i hi1 hi rfl
    intro d
    induction d with
    | zero =>
      intro i hi1 hi hlast_i
      rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
      · rw [ite_eq_right (by omega : ¬ i % 2 = 1)]
        have hsw := hrl_sweep w ⟨i, hi⟩ ⟨by dsimp only; omega, hev⟩ w.length le_rfl
        rw [Nat.sub_self] at hsw
        rw [hdet_acc_iff hsw (Nat.zero_le _)]
        constructor
        · rintro ⟨c, hreach, hacc_c⟩
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, _⟩
          · have := (TwoWayFA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
          · obtain ⟨d', hsd⟩ := TwoWayFA.step_iff.mp hstep
            rw [TwoWayFA.stepDir_iff] at hsd; dsimp only at hsd
            rw [twoWayTape_zero] at hsd
            have hδ := hsd.2.1; dsimp only [M] at hδ
            split_ifs at hδ with hcond hnext
            · omega
            · intro k hk
              have hkeq : k.val = i := by omega
              have hds_eq : ds[k.val] = ds[i] := by simp [hkeq]
              rw [hds_eq]; exact Nat.dvd_of_mod_eq_zero hcond.2.2
            · exact hδ.elim
        · intro hall
          have hmod0 : w.length % ds[i] = 0 := Nat.mod_eq_zero_of_dvd (hall ⟨i, hi⟩ le_rfl)
          have hstep1 : M.Step w
              ⟨.inr (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩), 0⟩
              ⟨.inr (.inr ⟨0, by omega⟩), 1⟩ := by
            rw [TwoWayFA.step_iff]
            refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl⟩⟩
            dsimp only; rw [twoWayTape_zero]; dsimp only [M]
            have hcond : i ≠ 0 ∧ i % 2 = 0 ∧ w.length % ds[i] = 0 := ⟨by omega, hev, hmod0⟩
            have hnot : ¬ i + 1 < r := by omega
            simp [hcond, hnot]
          have hsw2 := hextra_sweep w ⟨0, by omega⟩ w.length le_rfl
          have hstep2 : M.Step w ⟨.inr (.inr ⟨0, by omega⟩), w.length + 1⟩
              ⟨.inr (.inr ⟨0, by omega⟩), w.length + 2⟩ := by
            rw [TwoWayFA.step_iff]; refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨le_rfl, ?_, rfl⟩⟩
            dsimp only; rw [twoWayTape_rend w (by omega)]; simp [M]
          exact ⟨_, (Relation.ReflTransGen.single hstep1).trans
            (hsw2.trans (Relation.ReflTransGen.single hstep2)),
            TwoWayFA.isAccepting_iff.mpr ⟨rfl, trivial⟩⟩
      · rw [ite_eq_left hodd]
        have hsw := hlr_sweep w ⟨i, hi⟩ (Or.inr hodd) w.length le_rfl
        rw [hdet_acc_iff hsw le_rfl]
        constructor
        · rintro ⟨c, hreach, hacc_c⟩
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, _⟩
          · have := (TwoWayFA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
          · obtain ⟨d', hsd⟩ := TwoWayFA.step_iff.mp hstep
            rw [TwoWayFA.stepDir_iff] at hsd; dsimp only at hsd
            rw [twoWayTape_rend w (by omega)] at hsd
            have hδ := hsd.2.1; dsimp only [M] at hδ
            split_ifs at hδ with h0 hcond hnext
            · omega
            · omega
            · intro k hk
              have hkeq : k.val = i := by omega
              have hds_eq : ds[k.val] = ds[i] := by simp [hkeq]
              rw [hds_eq]; exact Nat.dvd_of_mod_eq_zero hcond.2
            · exact hδ.elim
        · intro hall
          have hmod0 : w.length % ds[i] = 0 := Nat.mod_eq_zero_of_dvd (hall ⟨i, hi⟩ le_rfl)
          have hstep1 : M.Step w
              ⟨.inr (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
                w.length + 1⟩
              ⟨.inr (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
                w.length + 2⟩ := by
            rw [TwoWayFA.step_iff]; refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨le_rfl, ?_, rfl⟩⟩
            dsimp only; rw [twoWayTape_rend w (by omega)]; dsimp only [M]
            have h0 : ¬ (i = 0 ∧ w.length % ds[i] = 0) := by omega
            have hcond : i % 2 = 1 ∧ w.length % ds[i] = 0 := ⟨hodd, hmod0⟩
            have hnot : ¬ i + 1 < r := by omega
            rw [ite_eq_right h0, ite_eq_left hcond, dite_eq_right hnot]
            exact Set.mem_singleton _
          exact ⟨_, Relation.ReflTransGen.single hstep1,
            TwoWayFA.isAccepting_iff.mpr ⟨rfl, ⟨by dsimp only; omega, hodd, hmod0⟩⟩⟩
    | succ d ih =>
      intro i hi1 hi hdist
      have hi_lt : i + 1 < r := by omega
      have hih := ih (i + 1) (by omega) hi_lt (by omega)
      rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
      · rw [ite_eq_right (by omega : ¬ i % 2 = 1)]
        have hsw := hrl_sweep w ⟨i, hi⟩ ⟨by dsimp only; omega, hev⟩ w.length le_rfl
        rw [Nat.sub_self] at hsw
        rw [hdet_acc_iff hsw (Nat.zero_le _)]
        constructor
        · rintro ⟨c, hreach, hacc_c⟩
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, hrest⟩
          · have := (TwoWayFA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
          · obtain ⟨d', hsd⟩ := TwoWayFA.step_iff.mp hstep
            rw [TwoWayFA.stepDir_iff] at hsd; dsimp only at hsd
            rw [twoWayTape_zero] at hsd
            have hδ := hsd.2.1; have hmv := hsd.2.2; dsimp only [M] at hδ
            split_ifs at hδ with hcond
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ
              rcases hδ with ⟨hmid_s, rfl⟩
              have hmid_eq : c_mid =
                  ⟨.inr (.inl ⟨⟨i + 1, hi_lt⟩, zeroFin ⟨i + 1, hi_lt⟩⟩), 1⟩ :=
                TWConfig.ext hmid_s (by dsimp only at hmv; omega)
              rw [hmid_eq] at hrest
              have hrest_all := hih.mp (by
                rw [ite_eq_left (by omega : (i + 1) % 2 = 1)]; exact ⟨c, hrest, hacc_c⟩)
              intro k hk
              by_cases hki : k.val = i
              · have hds_eq : ds[k.val] = ds[i] := by simp [hki]
                rw [hds_eq]; exact Nat.dvd_of_mod_eq_zero hcond.2.2
              · exact hrest_all k (by omega)
            · exact hδ.elim
        · intro hall
          have hmod0 : w.length % ds[i] = 0 := Nat.mod_eq_zero_of_dvd (hall ⟨i, hi⟩ le_rfl)
          have hstep1 : M.Step w
              ⟨.inr (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩), 0⟩
              ⟨.inr (.inl ⟨⟨i + 1, hi_lt⟩, zeroFin ⟨i + 1, hi_lt⟩⟩), 1⟩ := by
            rw [TwoWayFA.step_iff]
            refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl⟩⟩
            dsimp only; rw [twoWayTape_zero]; dsimp only [M]
            have hcond : i ≠ 0 ∧ i % 2 = 0 ∧ w.length % ds[i] = 0 := ⟨by omega, hev, hmod0⟩
            simp [hcond, hi_lt]
          obtain ⟨c, hrc, hacc_c⟩ := hih.mpr (fun k hk => hall k (by omega))
          rw [ite_eq_left (by omega : (i + 1) % 2 = 1)] at hrc
          exact ⟨c, (Relation.ReflTransGen.single hstep1).trans hrc, hacc_c⟩
      · rw [ite_eq_left hodd]
        have hsw := hlr_sweep w ⟨i, hi⟩ (Or.inr hodd) w.length le_rfl
        rw [hdet_acc_iff hsw le_rfl]
        constructor
        · rintro ⟨c, hreach, hacc_c⟩
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, hrest⟩
          · have := (TwoWayFA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
          · obtain ⟨d', hsd⟩ := TwoWayFA.step_iff.mp hstep
            rw [TwoWayFA.stepDir_iff] at hsd; dsimp only at hsd
            rw [twoWayTape_rend w (by omega)] at hsd
            have hδ := hsd.2.1; have hmv := hsd.2.2; dsimp only [M] at hδ
            split_ifs at hδ with h0 hcond
            · omega
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ
              rcases hδ with ⟨hmid_s, rfl⟩
              have hmid_eq : c_mid =
                  ⟨.inr (.inl ⟨⟨i + 1, hi_lt⟩, zeroFin ⟨i + 1, hi_lt⟩⟩), w.length⟩ :=
                TWConfig.ext hmid_s (by dsimp only at hmv; dsimp only; omega)
              rw [hmid_eq] at hrest
              have hrest_all := hih.mp (by
                rw [ite_eq_right (by omega : ¬ (i + 1) % 2 = 1)]; exact ⟨c, hrest, hacc_c⟩)
              intro k hk
              by_cases hki : k.val = i
              · have hds_eq : ds[k.val] = ds[i] := by simp [hki]
                rw [hds_eq]; exact Nat.dvd_of_mod_eq_zero hcond.2
              · exact hrest_all k (by omega)
            · exact hδ.elim
        · intro hall
          have hmod0 : w.length % ds[i] = 0 := Nat.mod_eq_zero_of_dvd (hall ⟨i, hi⟩ le_rfl)
          have hstep1 : M.Step w
              ⟨.inr (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
                w.length + 1⟩
              ⟨.inr (.inl ⟨⟨i + 1, hi_lt⟩, zeroFin ⟨i + 1, hi_lt⟩⟩), w.length⟩ := by
            rw [TwoWayFA.step_iff]
            refine ⟨.left, TwoWayFA.stepDir_iff.mpr
              ⟨le_rfl, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩
            dsimp only; rw [twoWayTape_rend w (by omega)]; dsimp only [M]
            have h0 : ¬ (i = 0 ∧ w.length % ds[i] = 0) := by omega
            have hcond : i % 2 = 1 ∧ w.length % ds[i] = 0 := ⟨hodd, hmod0⟩
            rw [ite_eq_right h0, ite_eq_left hcond, dite_eq_left hi_lt]
            exact Set.mem_singleton _
          obtain ⟨c, hrc, hacc_c⟩ := hih.mpr (fun k hk => hall k (by omega))
          rw [ite_eq_right (by omega : ¬ (i + 1) % 2 = 1)] at hrc
          exact ⟨c, (Relation.ReflTransGen.single hstep1).trans hrc, hacc_c⟩
  refine ⟨Q', inferInstance, M, hcard, hsweep, hdet, ?_⟩
  ext w
  rw [TwoWayFA.mem_accepts]
  change (∃ c, M.Reaches w M.initCfg c ∧ M.IsAccepting w c) ↔
    w ∈ meyerFischerLang n hn ∧ ℓ ∣ w.length
  rw [dvd_iff_forall_mem_primePowerList hℓ_pos]
  have hmem_iff : (∀ d ∈ primePowerList ℓ, d ∣ w.length) ↔ ∀ k : Fin r, ds[k.val] ∣ w.length := by
    constructor
    · intro h k; exact h ds[k.val] (List.getElem_mem k.isLt)
    · intro h d hd; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd; exact h ⟨k, hk⟩
  rw [hmem_iff]
  have hsw0 : M.Reaches w M.initCfg
      ⟨.inr (.inl ⟨⟨0, hr_pos⟩, ⟨w.length % ds[0], Nat.mod_lt _ (hds_pos ⟨0, hr_pos⟩)⟩⟩),
        w.length + 1⟩ := by
    have h := hlr_sweep w ⟨0, hr_pos⟩ (Or.inl rfl) w.length le_rfl
    have hinit : (⟨.inr (.inl ⟨⟨0, hr_pos⟩, zeroFin ⟨0, hr_pos⟩⟩), 1⟩ : TWConfig Q') = M.initCfg :=
      TWConfig.ext (TwoWayFA.initCfg_state M).symm (TwoWayFA.initCfg_pos M).symm
    rw [hinit] at h; exact h
  rw [hdet_acc_iff hsw0 le_rfl]
  have hrev_mem : w ∈ meyerFischerLang n hn ↔ revD.eval w.reverse ∈ revD.accept := by
    rw [← DFA.mem_accepts, meyerFischerRevDFA_accepts hn w.reverse, List.reverse_reverse]
  rw [hrev_mem]
  constructor
  · rintro ⟨c, hreach, hacc_c⟩
    rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, hrest⟩
    · have := (TwoWayFA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
    · obtain ⟨d', hsd⟩ := TwoWayFA.step_iff.mp hstep
      rw [TwoWayFA.stepDir_iff] at hsd; dsimp only at hsd
      rw [twoWayTape_rend w (by omega)] at hsd
      have hδ := hsd.2.1; have hmv := hsd.2.2; dsimp only [M] at hδ
      split_ifs at hδ with h0 h1 hnext
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ
        rcases hδ with ⟨hmid_s, rfl⟩
        have hmid_eq : c_mid = ⟨.inl revD.start, w.length⟩ :=
          TWConfig.ext hmid_s (by dsimp only at hmv; dsimp only; omega)
        rw [hmid_eq] at hrest
        have hsw1 := hrev_sweep w w.length le_rfl
        rw [Nat.sub_self, List.drop_zero] at hsw1
        have ⟨c₂, hreach2, hacc2⟩ := (hdet_acc_iff hsw1 (Nat.zero_le _)).mp ⟨c, hrest, hacc_c⟩
        rcases Relation.ReflTransGen.cases_head hreach2 with rfl | ⟨c_mid2, hstep2, hrest2⟩
        · have := (TwoWayFA.isAccepting_iff.mp hacc2).1; dsimp only at this; omega
        · obtain ⟨d2, hsd2⟩ := TwoWayFA.step_iff.mp hstep2
          rw [TwoWayFA.stepDir_iff] at hsd2; dsimp only at hsd2
          rw [twoWayTape_zero] at hsd2
          have hδ2 := hsd2.2.1; have hmv2 := hsd2.2.2; dsimp only [M] at hδ2
          split_ifs at hδ2 with hacc_rev h1r
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ2
            rcases hδ2 with ⟨hs2, rfl⟩
            have hmid2_eq : c_mid2 = ⟨.inr (.inl ⟨⟨1, h1r⟩, zeroFin ⟨1, h1r⟩⟩), 1⟩ :=
              TWConfig.ext hs2 (by dsimp only at hmv2; omega)
            rw [hmid2_eq] at hrest2
            have htail := (htail_iff w 1 le_rfl h1r).mp (by simpa using ⟨c₂, hrest2, hacc2⟩)
            refine ⟨hacc_rev, fun k => ?_⟩
            by_cases hk0 : k.val = 0
            · have hds_eq : ds[k.val] = ds[0] := by simp [hk0]
              rw [hds_eq]; exact Nat.dvd_of_mod_eq_zero h0.2
            · exact htail k (by omega)
          · refine ⟨hacc_rev, fun k => ?_⟩
            have hk0 : k.val = 0 := by have := k.isLt; omega
            have hds_eq : ds[k.val] = ds[0] := by simp [hk0]
            rw [hds_eq]; exact Nat.dvd_of_mod_eq_zero h0.2
          · exact hδ2.elim
      · exact h1.1.elim
      · exact h1.1.elim
      · exact hδ.elim
  · rintro ⟨hacc_rev, hall⟩
    have hmod0 : w.length % ds[0] = 0 := Nat.mod_eq_zero_of_dvd (hall ⟨0, hr_pos⟩)
    have hstep0 : M.Step w
        ⟨.inr (.inl ⟨⟨0, hr_pos⟩, ⟨w.length % ds[0], Nat.mod_lt _ (hds_pos ⟨0, hr_pos⟩)⟩⟩),
          w.length + 1⟩
        ⟨.inl revD.start, w.length⟩ := by
      rw [TwoWayFA.step_iff]
      refine ⟨.left, TwoWayFA.stepDir_iff.mpr
        ⟨le_rfl, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩
      dsimp only; rw [twoWayTape_rend w (by omega)]; dsimp only [M]; simp [hmod0]
    have hsw1 := hrev_sweep w w.length le_rfl
    rw [Nat.sub_self, List.drop_zero] at hsw1
    by_cases h1r : 1 < r
    · have hstep1 : M.Step w ⟨.inl (revD.eval w.reverse), 0⟩
          ⟨.inr (.inl ⟨⟨1, h1r⟩, zeroFin ⟨1, h1r⟩⟩), 1⟩ := by
        rw [TwoWayFA.step_iff]; refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl⟩⟩
        dsimp only; rw [twoWayTape_zero]; dsimp only [M]; simp [hacc_rev, h1r]
      obtain ⟨c, hrc, hacc_c⟩ := (htail_iff w 1 le_rfl h1r).mpr (fun k _ => hall k)
      simp only [Nat.one_mod, ↓reduceIte] at hrc
      exact ⟨c, (Relation.ReflTransGen.single hstep0).trans
        (hsw1.trans ((Relation.ReflTransGen.single hstep1).trans hrc)), hacc_c⟩
    · have hr1 : r = 1 := by omega
      have hstep1 : M.Step w ⟨.inl (revD.eval w.reverse), 0⟩ ⟨.inr (.inr ⟨0, by omega⟩), 1⟩ := by
        rw [TwoWayFA.step_iff]; refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl⟩⟩
        dsimp only; rw [twoWayTape_zero]; dsimp only [M]; simp [hacc_rev, h1r]
      have hsw2 := hextra_sweep w ⟨0, by omega⟩ w.length le_rfl
      have hstep2 : M.Step w ⟨.inr (.inr ⟨0, by omega⟩), w.length + 1⟩
          ⟨.inr (.inr ⟨0, by omega⟩), w.length + 2⟩ := by
        rw [TwoWayFA.step_iff]; refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨le_rfl, ?_, rfl⟩⟩
        dsimp only; rw [twoWayTape_rend w (by omega)]; simp [M]
      exact ⟨_, (Relation.ReflTransGen.single hstep0).trans
        (hsw1.trans ((Relation.ReflTransGen.single hstep1).trans
          (hsw2.trans (Relation.ReflTransGen.single hstep2)))),
        TwoWayFA.isAccepting_iff.mpr ⟨rfl, trivial⟩⟩

/-- **Theorem 3 Item 3 (`th:Lnl-upperbound2`, all `0 < ℓ`, line 662)**: for every `n, ℓ > 0`,
`langL n ℓ hn` is accepted by a sweeping `2DFA` with
`2 * n + primePowSum ℓ + 2 - ℓ.primeFactors.card % 2` states (including `ℓ = 1`, where
`2 * n + 2` states suffice). -/
theorem langL_sweeping_twdfa_all {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) :
    ∃ (Q : Type) (_ : Fintype Q) (M : TwoWayFA BinSym Q),
      Fintype.card Q ≤ 2 * n + primePowSum ℓ + 2 - ℓ.primeFactors.card % 2 ∧
      M.IsSweeping ∧
      M.IsDeterministic ∧
      M.accepts = langL n ℓ hn := by
  by_cases hgt : 1 < ℓ
  · obtain ⟨Q, hF, M, hcard, hsweep, hdet, hacc⟩ := langL_sweeping_twdfa hn hgt
    have hle : Fintype.card Q ≤ 2 * n + primePowSum ℓ + 2 - ℓ.primeFactors.card % 2 := by
      rw [hcard]
      have : ℓ.primeFactors.card % 2 ≤ 1 := by omega
      omega
    exact ⟨Q, hF, M, hle, hsweep, hdet, hacc⟩
  · classical
    have hℓ1 : ℓ = 1 := by omega
    subst hℓ1
    let revD := meyerFischerRevDFA n hn
    let Q' := Bool ⊕ (Bool × Fin n)
    -- `.inl false` walks L→R to `◁`, turns `.left` into `.inr revD.start`;
    -- `.inr s` runs `revD` R→L to `▷`, turns `.right` into `.inl true` if accepting;
    -- `.inl true` walks L→R to `◁` and accepts.
    let M : TwoWayFA BinSym Q' :=
      { start := .inl false
        accept := { s | s = .inl true }
        δ := fun s sym => match s, sym with
          | .inl false, .input _ => { (.inl false, .right) }
          | .inl false, .rend => { (.inr revD.start, .left) }
          | .inl false, .lend => ∅
          | .inr q, .input c => { (.inr (revD.step q c), .left) }
          | .inr q, .lend => if q ∈ revD.accept then { (.inl true, .right) } else ∅
          | .inr _, .rend => ∅
          | .inl true, .input _ => { (.inl true, .right) }
          | .inl true, .rend => { (.inl true, .right) }
          | .inl true, .lend => ∅ }
    have hcard : Fintype.card Q' ≤ 2 * n + primePowSum 1 + 2 - (1 : ℕ).primeFactors.card % 2 := by
      change Fintype.card (Bool ⊕ (Bool × Fin n)) ≤ _
      have hpf1 : (1 : ℕ).primeFactors = ∅ := by simp
      have hps1 : primePowSum 1 = 0 := by rw [primePowSum_eq, hpf1]; simp
      rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, hps1, hpf1, Finset.card_empty]
      omega
    have hdet : M.IsDeterministic := by
      rw [TwoWayFA.isDeterministic_iff]
      intro s sym
      cases s with
      | inl b =>
        cases b <;> cases sym <;> dsimp only [M] <;>
          first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
      | inr q =>
        cases sym <;> dsimp only [M] <;> (try split_ifs) <;>
          first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
    have hsweep : M.IsSweeping := by
      rw [TwoWayFA.isSweeping_iff]
      intro w c₁ c₂ c₃ d₁ d₂ _ h12 h23 hpos1 hpos2
      rw [TwoWayFA.stepDir_iff] at h12 h23
      rw [twoWayTape_of_le w hpos1 hpos2] at h23
      have hd2 := h23.2.1
      have hd1 := h12.2.1
      cases hc1 : c₁.state with
      | inl b =>
        rw [hc1] at hd1
        cases b with
        | false =>
          by_cases hz : c₁.pos = 0
          · rw [hz, twoWayTape_zero] at hd1; exact hd1.elim
          · by_cases hr : c₁.pos = w.length + 1
            · rw [hr, twoWayTape_rend w (by omega)] at hd1
              simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at hd1
              rw [hd1.1] at hd2
              simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at hd2
              exact hd1.2.trans hd2.2.symm
            · rw [twoWayTape_of_le w (by omega) (by omega)] at hd1
              simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at hd1
              rw [hd1.1] at hd2
              simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at hd2
              exact hd1.2.trans hd2.2.symm
        | true =>
          by_cases hz : c₁.pos = 0
          · rw [hz, twoWayTape_zero] at hd1; exact hd1.elim
          · by_cases hr : c₁.pos = w.length + 1
            · rw [hr, twoWayTape_rend w (by omega)] at hd1
              simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at hd1
              have := h12.2.2; rw [hd1.2] at this; dsimp only at this; omega
            · rw [twoWayTape_of_le w (by omega) (by omega)] at hd1
              simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at hd1
              rw [hd1.1] at hd2
              simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at hd2
              exact hd1.2.trans hd2.2.symm
      | inr q =>
        rw [hc1] at hd1
        by_cases hz : c₁.pos = 0
        · rw [hz, twoWayTape_zero] at hd1; dsimp only [M] at hd1
          split_ifs at hd1
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hd1
            rw [hd1.1] at hd2
            simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at hd2
            exact hd1.2.trans hd2.2.symm
          · exact hd1.elim
        · by_cases hr : c₁.pos = w.length + 1
          · rw [hr, twoWayTape_rend w (by omega)] at hd1; exact hd1.elim
          · rw [twoWayTape_of_le w (by omega) (by omega)] at hd1
            simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at hd1
            rw [hd1.1] at hd2
            simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at hd2
            exact hd1.2.trans hd2.2.symm
    have hdet_step : ∀ {w : List BinSym} {c c₁ c₂ : TWConfig Q'},
        M.Step w c c₁ → M.Step w c c₂ → c₁ = c₂ := by
      intro w c c₁ c₂ h1 h2
      obtain ⟨d₁, hsd1⟩ := TwoWayFA.step_iff.mp h1
      obtain ⟨d₂, hsd2⟩ := TwoWayFA.step_iff.mp h2
      rw [TwoWayFA.stepDir_iff] at hsd1 hsd2
      have heq := TwoWayFA.isDeterministic_iff.mp hdet c.state (twoWayTape w c.pos)
        hsd1.2.1 hsd2.2.1
      have hst := (Prod.mk.inj heq).1
      have hd := (Prod.mk.inj heq).2
      subst hd
      have hpos : c₁.pos = c₂.pos := by cases d₁ <;> dsimp only at hsd1 hsd2 <;> omega
      exact TWConfig.ext hst hpos
    have hdet_acc_iff : ∀ {w : List BinSym} {c₁ c₂ : TWConfig Q'},
        M.Reaches w c₁ c₂ → c₂.pos ≤ w.length + 1 →
        ((∃ c, M.Reaches w c₁ c ∧ M.IsAccepting w c) ↔
          (∃ c, M.Reaches w c₂ c ∧ M.IsAccepting w c)) := by
      intro w c₁ c₂ h12 hp2
      constructor
      · rintro ⟨c, h1c, hacc_c⟩
        have hpos_acc : c.pos = w.length + 2 := (TwoWayFA.isAccepting_iff.mp hacc_c).1
        suffices h : ∀ a b, M.Reaches w a b → M.Reaches w a c → b.pos ≤ w.length + 1 →
            M.Reaches w b c from ⟨c, h c₁ c₂ h12 h1c hp2, hacc_c⟩
        intro a b hab
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl => intro hac _; exact hac
        | @head a a' hstep hrest ih =>
          intro hac hb_le
          rcases Relation.ReflTransGen.cases_head hac with rfl | ⟨a_mid, hstep', hrest'⟩
          · obtain ⟨_, hsd⟩ := TwoWayFA.step_iff.mp hstep
            rw [TwoWayFA.stepDir_iff] at hsd; omega
          · have heq := hdet_step hstep hstep'; subst heq; exact ih hrest' hb_le
      · rintro ⟨c, h2c, hacc_c⟩; exact ⟨c, h12.trans h2c, hacc_c⟩
    have hwalk : ∀ (w : List BinSym) (b : Bool) (k : ℕ) (hk : k ≤ w.length),
        M.Reaches w ⟨.inl b, 1⟩ ⟨.inl b, k + 1⟩ := by
      intro w b k
      induction k with
      | zero => intro _; exact .refl
      | succ k ihk =>
        intro hk
        refine .tail (ihk (by omega)) (TwoWayFA.step_iff.mpr ⟨.right, TwoWayFA.stepDir_iff.mpr
          ⟨by dsimp only; omega, ?_, rfl⟩⟩)
        dsimp only; rw [twoWayTape_of_le w (by omega) (by omega)]; cases b <;> simp [M]
    have hrev_sw : ∀ (w : List BinSym) (k : ℕ) (hk : k ≤ w.length),
        M.Reaches w ⟨.inr revD.start, w.length⟩
          ⟨.inr (revD.eval ((w.drop (w.length - k)).reverse)), w.length - k⟩ := by
      intro w k
      induction k with
      | zero =>
        intro _
        simp only [Nat.sub_zero, List.drop_length, List.reverse_nil, DFA.eval, DFA.evalFrom_nil]
        exact .refl
      | succ k ihk =>
        intro hk
        refine .tail (ihk (by omega)) (TwoWayFA.step_iff.mpr ⟨.left, TwoWayFA.stepDir_iff.mpr
          ⟨by dsimp only; omega, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩)
        dsimp only; rw [twoWayTape_of_le w (by omega) (by omega)]
        simp only [M, Set.mem_singleton_iff, Prod.mk.injEq, and_true]
        have hdrop : w.drop (w.length - (k + 1)) =
            w[w.length - k - 1]'(by omega) :: w.drop (w.length - k) := by
          have hidx : w.length - (k + 1) = w.length - k - 1 := by omega
          rw [hidx, List.drop_eq_getElem_cons (by omega)]
          congr 2; omega
        rw [hdrop, List.reverse_cons]; simp [DFA.eval, DFA.evalFrom]
    refine ⟨Q', inferInstance, M, hcard, hsweep, hdet, ?_⟩
    ext w
    rw [TwoWayFA.mem_accepts]
    change (∃ c, M.Reaches w M.initCfg c ∧ M.IsAccepting w c) ↔
      w ∈ meyerFischerLang n hn ∧ 1 ∣ w.length
    simp only [one_dvd, and_true]
    have hrev_mem : w ∈ meyerFischerLang n hn ↔ revD.eval w.reverse ∈ revD.accept := by
      rw [← DFA.mem_accepts, meyerFischerRevDFA_accepts hn w.reverse, List.reverse_reverse]
    rw [hrev_mem]
    have hsw0 : M.Reaches w M.initCfg ⟨.inl false, w.length + 1⟩ := by
      have h := hwalk w false w.length le_rfl
      have hinit : (⟨.inl false, 1⟩ : TWConfig Q') = M.initCfg :=
        TWConfig.ext (TwoWayFA.initCfg_state M).symm (TwoWayFA.initCfg_pos M).symm
      rw [hinit] at h; exact h
    have hstep0 : M.Step w ⟨.inl false, w.length + 1⟩ ⟨.inr revD.start, w.length⟩ := by
      rw [TwoWayFA.step_iff]
      refine ⟨.left, TwoWayFA.stepDir_iff.mpr
        ⟨le_rfl, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩
      dsimp only; rw [twoWayTape_rend w (by omega)]; simp [M]
    have hsw1 := hrev_sw w w.length le_rfl
    rw [Nat.sub_self, List.drop_zero] at hsw1
    rw [hdet_acc_iff (hsw0.trans ((Relation.ReflTransGen.single hstep0).trans hsw1))
      (Nat.zero_le _)]
    constructor
    · rintro ⟨c, hreach, hacc_c⟩
      rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨_, hstep, _⟩
      · have := (TwoWayFA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
      · obtain ⟨_, hsd⟩ := TwoWayFA.step_iff.mp hstep
        rw [TwoWayFA.stepDir_iff] at hsd; dsimp only at hsd
        rw [twoWayTape_zero] at hsd
        have hδ := hsd.2.1; dsimp only [M] at hδ
        split_ifs at hδ with hacc_rev
        · exact hacc_rev
        · exact hδ.elim
    · intro hacc_rev
      have hstep1 : M.Step w ⟨.inr (revD.eval w.reverse), 0⟩ ⟨.inl true, 1⟩ := by
        rw [TwoWayFA.step_iff]; refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl⟩⟩
        dsimp only; rw [twoWayTape_zero]; dsimp only [M]; simp [hacc_rev]
      have hsw2 := hwalk w true w.length le_rfl
      have hstep2 : M.Step w ⟨.inl true, w.length + 1⟩ ⟨.inl true, w.length + 2⟩ := by
        rw [TwoWayFA.step_iff]; refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨le_rfl, ?_, rfl⟩⟩
        dsimp only; rw [twoWayTape_rend w (by omega)]; simp [M]
      exact ⟨_, (Relation.ReflTransGen.single hstep1).trans
        (hsw2.trans (Relation.ReflTransGen.single hstep2)),
        TwoWayFA.isAccepting_iff.mpr ⟨rfl, rfl⟩⟩

end Papers.arxiv_2307_16700
