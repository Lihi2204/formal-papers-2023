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
public import Papers.arxiv_2307_16700.MeyerFischer

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Papers.arxiv_2307_16700.CaseOneDisproof
import Papers.arxiv_2307_16700.Fooling
import Papers.arxiv_2307_16700.MarkedSweep
import Papers.arxiv_2307_16700.SweepDivisibility
import Papers.arxiv_2307_16700.SweepFLA

/-!
# Deterministic Optimality Witness `J_{n, ℓ}` (Section 5)

This module formalizes the witness language family
`langJ n ℓ = { w ∈ {a, b}* | n ∣ w.count .a ∧ ℓ ∣ w.length }` and all results of Section 5
(`Optimality: The Language J_{n, ℓ}`) of `arXiv:2307.16700`:

- `langJ_oneWayDFA`: remark (line 903) — `n * ℓ`-state complete `1DFA` accepting `langJ n ℓ`.
- `langJ_oneWayNFA_lowerbound` & `langJ_oneWayDFA_lowerbound`: **Theorem 8 (`th:lbJ`, line 910)**
  — every `1NFA` (and `1DFA`) accepting `langJ n ℓ` has at least `n * ℓ` states (`n, ℓ > 0`).
- `langJ_sweeping_twdfa`: **Theorem 9 (`th:Jnl-LF`, line 934, `2DFA` part)** — sweeping `2DFA`
  with `n + primePowSum ℓ + ℓ.primeFactors.card % 2` states.
- `not_exists_fla_langJ_of_le` & `not_exists_fla_langJ_three_two`: unconditional disproof of the
  literal `max(n, ∑ p_i^{k_i} + o)` bound for `D-F-1-LA` in Theorem 9 (every `F-1-LA` accepting
  `langJ n ℓ` with `ℓ ≥ 2` requires strictly more than `n` states; in particular, `n = 3, ℓ = 2`
  refutes the literal `max(3, 2 + 1) = 3` bound).
- `langJ_sweeping_dfla_repaired`: sharp repair of Theorem 9 — sweeping `D-F-1-LA` with
  `max (n + (r + 1) / 2) (primePowSum ℓ + r % 2)` states.
- `not_exists_fla_langJ_landau_twelve`: unconditional disproof of the literal `n + 1` bound in
  Corollary 3 (`cor:Jnl-LF`, line 958) at `n = 12` (`landau 12 = 60`).
- `langJ_landau_dfla_repaired`: sharp repair of Corollary 3 — sweeping `D-F-1-LA` for
  `langJ n (landau n)` with at most `n + ((landau n).primeFactors.card + 1) / 2` states.
- `corollary_four_dfla_optimal`: **Corollary 4 (line 968, true as stated)** — for every `n > 0`,
  there exists a language accepted by a `D-F-1-LA` with at most `n + 1` states such that every
  equivalent `1DFA` and `1NFA` requires at least `n * landau n` states.
-/

public section

namespace Papers.arxiv_2307_16700

/-! ### 1. Definition of `J_{n, ℓ}` and the deterministic mod-`n` counter NFA -/

/-- Witness language `J_{n, ℓ} = { w ∈ {a, b}* | |w|_a mod n = 0 ∧ |w| mod ℓ = 0 }`
of Section 5 of `arXiv:2307.16700`. -/
def langJ (n ℓ : ℕ) : Language BinSym :=
  { w | n ∣ w.count .a ∧ ℓ ∣ w.length }

theorem mem_langJ_iff {n ℓ : ℕ} {w : List BinSym} :
    w ∈ langJ n ℓ ↔ n ∣ w.count .a ∧ ℓ ∣ w.length := Iff.rfl

/-- Deterministic `n`-state `1NFA` counting occurrences of `BinSym.a` modulo `n`. -/
def countModNFA (n : ℕ) (hn : 0 < n) : NFA BinSym (Fin n) where
  start := {⟨0, hn⟩}
  accept := {⟨0, hn⟩}
  step q s := match s with
    | .a => {⟨(q.val + 1) % n, Nat.mod_lt _ hn⟩}
    | .b => {q}

theorem countModNFA_start (n : ℕ) (hn : 0 < n) : (countModNFA n hn).start = {⟨0, hn⟩} := by
  unfold countModNFA; rfl

theorem countModNFA_accept (n : ℕ) (hn : 0 < n) : (countModNFA n hn).accept = {⟨0, hn⟩} := by
  unfold countModNFA; rfl

theorem countModNFA_det {n : ℕ} (hn : 0 < n) (q : Fin n) (s : BinSym) :
    ((countModNFA n hn).step q s).Subsingleton := by
  cases s <;> exact Set.subsingleton_singleton

theorem countModNFA_eval {n : ℕ} (hn : 0 < n) (w : List BinSym) :
    (countModNFA n hn).eval w = {⟨w.count .a % n, Nat.mod_lt _ hn⟩} := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [NFA.eval, NFA.evalFrom, countModNFA]
  | append_singleton w s ih =>
    have hstep : (countModNFA n hn).eval (w ++ [s]) =
        (countModNFA n hn).stepSet ((countModNFA n hn).eval w) s := by
      rw [NFA.eval, NFA.evalFrom, List.foldl_append]; rfl
    rw [hstep, ih]
    cases s with
    | a =>
      ext q
      simp only [NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left, countModNFA,
        List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]
      simp only [Fin.ext_iff]
      rw [Nat.mod_add_mod]
    | b =>
      ext q
      have hba : (BinSym.b == BinSym.a) = false := rfl
      simp only [NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left, countModNFA,
        List.count_append, List.count_singleton, hba, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero]

theorem countModNFA_accepts {n : ℕ} (hn : 0 < n) :
    (countModNFA n hn).accepts = { w | n ∣ w.count .a } := by
  ext w
  rw [NFA.mem_accepts, countModNFA_accept]
  change (∃ q ∈ ({⟨0, hn⟩} : Set (Fin n)), q ∈ (countModNFA n hn).eval w) ↔ n ∣ w.count .a
  rw [countModNFA_eval]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  simp only [Fin.ext_iff, Nat.dvd_iff_mod_eq_zero]
  exact eq_comm

/-! ### 2. Remark (line 903): `n * ℓ`-state complete `1DFA` for `J_{n, ℓ}` -/

/-- **Remark (line 903)**: for every `n, ℓ > 0`, `langJ n ℓ` is accepted by a complete `1DFA`
with `n * ℓ` states. -/
theorem langJ_oneWayDFA {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) :
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA BinSym Q),
      Fintype.card Q = n * ℓ ∧ D.accepts = langJ n ℓ := by
  let D : DFA BinSym (Fin n × Fin ℓ) :=
    { start := (⟨0, hn⟩, ⟨0, hℓ⟩)
      accept := {(⟨0, hn⟩, ⟨0, hℓ⟩)}
      step := fun ⟨q, r⟩ s =>
        match s with
        | .a => (⟨(q.val + 1) % n, Nat.mod_lt _ hn⟩, ⟨(r.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩)
        | .b => (q, ⟨(r.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩) }
  have heval : ∀ w : List BinSym,
      D.eval w = (⟨w.count .a % n, Nat.mod_lt _ hn⟩, ⟨w.length % ℓ, Nat.mod_lt _ hℓ⟩) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simp [D, DFA.eval, DFA.evalFrom]
    | append_singleton w s ih =>
      have hstep : D.eval (w ++ [s]) = D.step (D.eval w) s := by simp [DFA.eval, DFA.evalFrom]
      rw [hstep, ih]
      cases s with
      | a =>
        apply Prod.ext <;> apply Fin.ext <;>
          simp [D, List.count_append, Nat.mod_add_mod]
      | b =>
        apply Prod.ext <;> apply Fin.ext <;>
          simp [D, List.count_append, Nat.mod_add_mod]
  refine ⟨Fin n × Fin ℓ, inferInstance, D, by simp, ?_⟩
  ext w
  rw [DFA.mem_accepts, mem_langJ_iff, heval]
  simp [D, Prod.ext_iff, Fin.ext_iff, Nat.dvd_iff_mod_eq_zero]

/-! ### 3. Theorem 8 (`th:lbJ`, line 910): `n * ℓ` lower bound for `1NFA` and `1DFA` -/

/-- Extended fooling set of size `n * ℓ` for `langJ n ℓ` (Theorem 8, lines 915–929 of
`arXiv:2307.16700`, valid for all `n : ℕ` and `ℓ > 0` without coprimality). -/
theorem langJ_fooling_family {n ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ x y : Fin ℓ × Fin n → List BinSym,
      (∀ p, x p ++ y p ∈ langJ n ℓ) ∧
      (∀ p₁ p₂, p₁ ≠ p₂ → x p₁ ++ y p₂ ∉ langJ n ℓ ∨ x p₂ ++ y p₁ ∉ langJ n ℓ) := by
  let H : ℕ := (n + 2) * ℓ
  have hH_ge : ℓ + n ≤ H := by
    have : 1 * (n + 2) ≤ ℓ * (n + 2) := Nat.mul_le_mul_right (n + 2) hℓ
    have : n + 2 ≤ H := by simpa [H, Nat.mul_comm] using this
    have : ℓ + ℓ * n ≤ H := by
      have h1 : ℓ + ℓ * n = ℓ * (n + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      have h2 : ℓ * (n + 1) ≤ ℓ * (n + 2) := Nat.mul_le_mul_left ℓ (by omega)
      have h3 : ℓ * (n + 2) = H := Nat.mul_comm _ _
      omega
    have hln : n ≤ ℓ * n := Nat.le_mul_of_pos_left n hℓ
    omega
  have hH_dvd : ℓ ∣ H := ⟨n + 2, Nat.mul_comm _ _⟩
  let x : Fin ℓ × Fin n → List BinSym := fun p =>
    List.replicate p.2.val .a ++ List.replicate (H + (p.1.val + 1) - p.2.val) .b
  let y : Fin ℓ × Fin n → List BinSym := fun p =>
    List.replicate (H - (p.1.val + 1) - n + p.2.val) .b ++ List.replicate (n - p.2.val) .a
  have hba : (BinSym.b == BinSym.a) = false := rfl
  have hcount : ∀ (p₁ p₂ : Fin ℓ × Fin n),
      (x p₁ ++ y p₂).count .a = p₁.2.val + (n - p₂.2.val) := by
    intro p₁ p₂
    simp only [x, y, List.count_append, List.count_replicate, beq_self_eq_true, hba,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
  have hlen : ∀ (p₁ p₂ : Fin ℓ × Fin n),
      (x p₁ ++ y p₂).length =
        p₁.2.val + (H + (p₁.1.val + 1) - p₁.2.val) +
          (H - (p₂.1.val + 1) - n + p₂.2.val) + (n - p₂.2.val) := by
    intro p₁ p₂
    simp only [x, y, List.length_append, List.length_replicate]
    omega
  refine ⟨x, y, ?_, ?_⟩
  · intro ⟨i, j⟩
    rw [mem_langJ_iff, hcount (i, j) (i, j), hlen (i, j) (i, j)]
    have hi := i.isLt; have hj := j.isLt
    refine ⟨?_, ?_⟩
    · rw [show j.val + (n - j.val) = n by omega]
    · have h2H : j.val + (H + (i.val + 1) - j.val) + (H - (i.val + 1) - n + j.val) + (n - j.val) =
          2 * H := by omega
      rw [h2H]
      exact dvd_mul_of_dvd_right hH_dvd 2
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    have hj1 := j₁.isLt; have hj2 := j₂.isLt
    have hi1 := i₁.isLt; have hi2 := i₂.isLt
    by_cases hj_eq : j₁ = j₂
    · subst hj_eq
      have hi_ne : i₁.val ≠ i₂.val := fun h => hne (Prod.ext (Fin.ext h) rfl)
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · right
        intro hmem
        have hdvd := (mem_langJ_iff.mp hmem).2
        rw [hlen (i₂, j₁) (i₁, j₁)] at hdvd
        have heq : j₁.val + (H + (i₂.val + 1) - j₁.val) + (H - (i₁.val + 1) - n + j₁.val) +
            (n - j₁.val) = 2 * H + (i₂.val - i₁.val) := by omega
        rw [heq] at hdvd
        have hdiff_dvd : ℓ ∣ (i₂.val - i₁.val) := by
          have := Nat.dvd_sub hdvd (dvd_mul_of_dvd_right hH_dvd 2)
          simpa using this
        have := Nat.le_of_dvd (by omega) hdiff_dvd
        omega
      · left
        intro hmem
        have hdvd := (mem_langJ_iff.mp hmem).2
        rw [hlen (i₁, j₁) (i₂, j₁)] at hdvd
        have heq : j₁.val + (H + (i₁.val + 1) - j₁.val) + (H - (i₂.val + 1) - n + j₁.val) +
            (n - j₁.val) = 2 * H + (i₁.val - i₂.val) := by omega
        rw [heq] at hdvd
        have hdiff_dvd : ℓ ∣ (i₁.val - i₂.val) := by
          have := Nat.dvd_sub hdvd (dvd_mul_of_dvd_right hH_dvd 2)
          simpa using this
        have := Nat.le_of_dvd (by omega) hdiff_dvd
        omega
    · have hj_ne : j₁.val ≠ j₂.val := fun h => hj_eq (Fin.ext h)
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · left
        intro hmem
        have hdvd := (mem_langJ_iff.mp hmem).1
        rw [hcount (i₁, j₁) (i₂, j₂)] at hdvd
        dsimp only at hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      · right
        intro hmem
        have hdvd := (mem_langJ_iff.mp hmem).1
        rw [hcount (i₂, j₂) (i₁, j₁)] at hdvd
        dsimp only at hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega

/-- **Theorem 8 (`th:lbJ`, line 910)**: for every `n : ℕ` and `ℓ > 0`, every `1NFA` accepting
`langJ n ℓ` has at least `n * ℓ` states. -/
theorem langJ_oneWayNFA_lowerbound {Q : Type*} [Fintype Q] {n ℓ : ℕ}
    (hℓ : 0 < ℓ) (N : NFA BinSym Q) (hN : N.accepts = langJ n ℓ) :
    n * ℓ ≤ Fintype.card Q := by
  obtain ⟨x, y, hmem, hfool⟩ := langJ_fooling_family hℓ
  have hle := nfa_card_ge_of_foolingSet N hN x y hmem hfool
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm] at hle
  exact hle

private lemma dfa_toNFA_accepts {α Q : Type*} (D : DFA α Q) : D.toNFA.accepts = D.accepts := by
  have hev : ∀ w : List α, D.toNFA.eval w = {D.eval w} := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w s ih =>
      have h1 : D.toNFA.eval (w ++ [s]) = D.toNFA.stepSet (D.toNFA.eval w) s := by
        rw [NFA.eval, NFA.evalFrom, List.foldl_append]; rfl
      have h2 : D.eval (w ++ [s]) = D.step (D.eval w) s := by
        simp [DFA.eval, DFA.evalFrom]
      rw [h1, h2, ih]
      ext q
      simp [DFA.toNFA]
  ext w
  rw [NFA.mem_accepts, DFA.mem_accepts]
  change (∃ q ∈ D.toNFA.accept, q ∈ D.toNFA.eval w) ↔ D.eval w ∈ D.accept
  rw [hev]
  simp [DFA.toNFA]

/-- Corollary of Theorem 8 for `1DFA`s: every `1DFA` accepting `langJ n ℓ` has at least `n * ℓ`
states. -/
theorem langJ_oneWayDFA_lowerbound {Q : Type*} [Fintype Q] {n ℓ : ℕ}
    (hℓ : 0 < ℓ) (D : DFA BinSym Q) (hD : D.accepts = langJ n ℓ) :
    n * ℓ ≤ Fintype.card Q :=
  langJ_oneWayNFA_lowerbound hℓ D.toNFA (by rw [dfa_toNFA_accepts, hD])

/-! ### 4. Theorem 9 (`th:Jnl-LF`), Corollary 3 (`cor:Jnl-LF`), disproofs, and Corollary 4 -/

/-- **Theorem 9 (`th:Jnl-LF`, line 934, `2DFA` part)**: for every `n, ℓ > 0`, `langJ n ℓ` is
accepted by a sweeping `2DFA` with `n + primePowSum ℓ + ℓ.primeFactors.card % 2` states. -/
theorem langJ_sweeping_twdfa {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) :
    ∃ (Q : Type) (_ : Fintype Q) (M : TwoWayFA BinSym Q),
      Fintype.card Q = n + primePowSum ℓ + ℓ.primeFactors.card % 2 ∧
      M.IsSweeping ∧
      M.IsDeterministic ∧
      M.accepts = langJ n ℓ := by
  obtain ⟨Q, hF, M, hcard, hsweep, -, hdet_imp, hacc⟩ :=
    twoWay_nfa_inter_len hn hℓ (countModNFA n hn)
      (countModNFA_start n hn) (countModNFA_accept n hn)
  rw [countModNFA_accepts hn] at hacc
  exact ⟨Q, hF, M, hcard, hsweep, hdet_imp (countModNFA_det hn), hacc⟩

/-- **Theorem 9 (`th:Jnl-LF`, sharp repair for `D-F-1-LA`)**: for every `n, ℓ > 0`, `langJ n ℓ` is
accepted by a sweeping `D-F-1-LA` with
`max (n + (ℓ.primeFactors.card + 1) / 2) (primePowSum ℓ + ℓ.primeFactors.card % 2)` states. -/
theorem langJ_sweeping_dfla_repaired {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) :
    ∃ (Q : Type) (_ : Fintype Q) (M : ForgettingLA BinSym Q),
      Fintype.card Q =
        max (n + (ℓ.primeFactors.card + 1) / 2) (primePowSum ℓ + ℓ.primeFactors.card % 2) ∧
      M.IsSweeping ∧
      M.IsDeterministic ∧
      M.accepts = langJ n ℓ := by
  obtain ⟨Q, hF, M, hcard, hsweep, -, hdet_imp, hacc⟩ :=
    fla_inter_len_repaired hn hℓ (countModNFA n hn)
      (countModNFA_start n hn) (countModNFA_accept n hn)
  rw [countModNFA_accepts hn] at hacc
  exact ⟨Q, hF, M, hcard, hsweep, hdet_imp (countModNFA_det hn), hacc⟩

/-- Equal-length fooling family of size `n` at any length `m ≥ n` for `langJ n ℓ`. -/
private lemma langJ_eqlen_fooling {n ℓ m : ℕ} (hℓ : 0 < ℓ) (hm : n ≤ m) :
    ∃ f g : Fin n → List BinSym,
      (∀ j, (f j).length = m) ∧
      (∀ j, f j ++ g j ∈ langJ n ℓ) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → f j₁ ++ g j₂ ∉ langJ n ℓ ∨ f j₂ ++ g j₁ ∉ langJ n ℓ) := by
  let L : ℕ := (m + n) * ℓ
  have hL_ge : m + n ≤ L := Nat.le_mul_of_pos_right (m + n) hℓ
  have hL_dvd : ℓ ∣ L := ⟨m + n, Nat.mul_comm _ _⟩
  let f : Fin n → List BinSym := fun j =>
    List.replicate j.val .a ++ List.replicate (m - j.val) .b
  let g : Fin n → List BinSym := fun j =>
    List.replicate (n - j.val) .a ++ List.replicate (L - m - (n - j.val)) .b
  have hba : (BinSym.b == BinSym.a) = false := rfl
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro j; have := j.isLt; simp [f]; omega
  · intro j
    have := j.isLt
    rw [mem_langJ_iff]
    refine ⟨?_, ?_⟩
    · simp only [f, g, List.count_append, List.count_replicate, beq_self_eq_true, hba,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [show j.val + (n - j.val) = n by omega]
    · simp only [f, g, List.length_append, List.length_replicate]
      rw [show j.val + (m - j.val) + (n - j.val + (L - m - (n - j.val))) = L by omega]
      exact hL_dvd
  · intro j₁ j₂ hne
    have hj1 := j₁.isLt; have hj2 := j₂.isLt
    have hval_ne : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · left
      intro hmem
      have hdvd := (mem_langJ_iff.mp hmem).1
      simp only [f, g, List.count_append, List.count_replicate, beq_self_eq_true, hba,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · right
      intro hmem
      have hdvd := (mem_langJ_iff.mp hmem).1
      simp only [f, g, List.count_append, List.count_replicate, beq_self_eq_true, hba,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega

/-- **General unconditional disproof of Theorem 9 (`th:Jnl-LF`, line 938)**: for every `n : ℕ`
and `ℓ ≥ 2`, NO `ForgettingLA` (even nondeterministic and non-sweeping) with `≤ n` states accepts
`langJ n ℓ`. -/
theorem not_exists_fla_langJ_of_le {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (M : ForgettingLA BinSym Q),
      Fintype.card Q ≤ n ∧ M.accepts = langJ n ℓ := by
  rintro ⟨Q, _, M, hcard, hacc⟩
  have hnil : ([] : List BinSym) ∈ M.accepts := by
    rw [hacc, mem_langJ_iff]; exact ⟨dvd_zero n, dvd_zero ℓ⟩
  let m : ℕ := n * ℓ + 1
  have hm_ge : n ≤ m := by
    have : n ≤ n * ℓ := Nat.le_mul_of_pos_right n (by omega)
    omega
  have hm_ndvd : ¬ ℓ ∣ m := by
    intro hdvd
    have h1 : ℓ ∣ m - n * ℓ := Nat.dvd_sub hdvd (dvd_mul_left ℓ n)
    have hsub : m - n * ℓ = 1 := by omega
    rw [hsub] at h1
    have := Nat.le_of_dvd Nat.zero_lt_one h1
    omega
  obtain ⟨f, g, hflen, hfmem, hffool⟩ :=
    langJ_eqlen_fooling (n := n) (ℓ := ℓ) (m := m) (by omega) hm_ge
  have hgt : n < Fintype.card Q :=
    fla_card_gt_of_eqlen_fooling_nonmem M hnil f g hflen
      (fun i => by rw [hacc]; exact hfmem i)
      (fun i j hij => by rw [hacc]; exact hffool i j hij)
      (fun i hmem => by
        rw [hacc, mem_langJ_iff, hflen i] at hmem
        exact hm_ndvd hmem.2)
  omega

/-- Concrete counterexample to the literal `max(n, ∑ p_i^{k_i} + o)` bound of Theorem 9 at
`n = 3, ℓ = 2` (where `max(3, 2 + 1) = 3`, yet no `≤ 3`-state `F-1-LA` accepts `langJ 3 2`). -/
theorem not_exists_fla_langJ_three_two :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (M : ForgettingLA BinSym Q),
      Fintype.card Q ≤ 3 ∧ M.accepts = langJ 3 2 :=
  not_exists_fla_langJ_of_le (by decide)

/-- **Corollary 3 (`cor:Jnl-LF`, sharp repair)**: for every `n > 0`, `langJ n (landau n)` is
accepted by a sweeping `D-F-1-LA` with at most `n + ((landau n).primeFactors.card + 1) / 2`
states. -/
theorem langJ_landau_dfla_repaired {n : ℕ} (hn : 0 < n) :
    ∃ (Q : Type) (_ : Fintype Q) (M : ForgettingLA BinSym Q),
      Fintype.card Q ≤ n + ((landau n).primeFactors.card + 1) / 2 ∧
      M.IsSweeping ∧
      M.IsDeterministic ∧
      M.accepts = langJ n (landau n) := by
  obtain ⟨Q, hF, M, hcard, hsweep, hdet, hacc⟩ :=
    langJ_sweeping_dfla_repaired hn (landau_pos n)
  have hsum : primePowSum (landau n) ≤ n := primePowSum_landau_le n
  have hle : Fintype.card Q ≤ n + ((landau n).primeFactors.card + 1) / 2 := by
    rw [hcard]
    apply max_le le_rfl
    omega
  exact ⟨Q, hF, M, hle, hsweep, hdet, hacc⟩

/-- **Unconditional disproof of Corollary 3 (`cor:Jnl-LF`, line 958)**: at `n = 12`,
`landau 12 = 60 = 3 * 4 * 5`, so the paper's literal `n + 1` bound evaluates to `13`. Yet no
`ForgettingLA` (even nondeterministic and non-sweeping) with `≤ 13` states accepts
`langJ 12 (landau 12)`. -/
theorem not_exists_fla_langJ_landau_twelve :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (M : ForgettingLA BinSym Q),
      Fintype.card Q ≤ 13 ∧ M.accepts = langJ 12 (landau 12) := by
  rw [landau_twelve]
  rintro ⟨Q, _, M, hcard, hacc⟩
  have hrep : List.replicate 600 BinSym.b ∈ M.accepts := by
    rw [hacc, mem_langJ_iff]
    have hba : (BinSym.b == BinSym.a) = false := rfl
    refine ⟨?_, ?_⟩
    · simp only [List.count_replicate, hba, Bool.false_eq_true, ↓reduceIte, dvd_zero]
    · rw [List.length_replicate]; exact ⟨10, rfl⟩
  have hgt : 12 + 1 < Fintype.card Q :=
    fla_card_gt_succ_of_eqlen_fooling_and_period (n := 12) (ℓ := 60) (k := 600) M .b
      (by decide) (by decide) (by decide) (by decide)
      (fun w hw => (mem_langJ_iff.mp (by rw [← hacc]; exact hw)).2)
      hrep
      (fun m hm _ => by
        obtain ⟨f, g, hflen, hfmem, hffool⟩ :=
          langJ_eqlen_fooling (n := 12) (ℓ := 60) (m := m) (by decide) (by omega)
        exact ⟨f, g, hflen, fun i => by rw [hacc]; exact hfmem i,
          fun i j hij => by rw [hacc]; exact hffool i j hij⟩)
  omega

/-- **Corollary 4 (line 968, true as stated)**: for every integer `n > 0`, there exists a finite
alphabet `α` and a language `L : Language α` accepted by a `D-F-1-LA` with at most `n + 1` states
such that every equivalent `1DFA` and every equivalent `1NFA` requires at least `n * landau n`
states. -/
theorem corollary_four_dfla_optimal {n : ℕ} (hn : 0 < n) :
    ∃ (α : Type) (_ : Fintype α) (L : Language α),
      (∃ (Q : Type) (_ : Fintype Q) (M : ForgettingLA α Q),
        Fintype.card Q ≤ n + 1 ∧ M.IsDeterministic ∧ M.accepts = L) ∧
      (∀ (Q : Type*) [Fintype Q] (D : DFA α Q),
        D.accepts = L → n * landau n ≤ Fintype.card Q) ∧
      (∀ (Q : Type*) [Fintype Q] (A : NFA α Q),
        A.accepts = L → n * landau n ≤ Fintype.card Q) := by
  obtain ⟨M, hdet_imp, hagree⟩ := fla_marked_inter_len hn (landau_pos n) (primePowSum_landau_le n)
    (countModNFA n hn) (countModNFA_start n hn) (countModNFA_accept n hn)
  have hagreeJ : ∀ w : List BinSym,
      (w.map some ++ [none]) ∈ M.accepts ↔ w ∈ langJ n (landau n) := by
    intro w; rw [hagree, countModNFA_accepts hn]; rfl
  obtain ⟨x, y, hmem, hfool⟩ := langJ_fooling_family (n := n) (landau_pos n)
  refine ⟨Option BinSym, inferInstance, M.accepts,
    ⟨Fin (n + 1), inferInstance, M, by simp, hdet_imp (countModNFA_det hn), rfl⟩, ?_, ?_⟩
  · intro Q _ D hD
    have h := marked_nfa_card_ge hagreeJ D.toNFA (by rw [dfa_toNFA_accepts, hD]) x y hmem hfool
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm] at h
    exact h
  · intro Q _ A hA
    have h := marked_nfa_card_ge hagreeJ A hA x y hmem hfool
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm] at h
    exact h

end Papers.arxiv_2307_16700
