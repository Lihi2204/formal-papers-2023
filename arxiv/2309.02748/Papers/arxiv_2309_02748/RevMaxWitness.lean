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

public import Papers.arxiv_2309_02748.Simulations

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Maximal Reversal Complexity Witness (`2^m` Deterministic States)

Constructs for every even `m ≥ 2` and binary alphabet (`a ≠ b`) an `m`-state DFA `revMaxDFA`
having exactly `m / 2` final states whose reversal requires all `2^m` deterministic states.
This yields zero-axiom proofs of:

* **Proposition 8 (tightness)** (`main.tex:314-338`): for `1 ≤ n` and `|Σ| ≥ 2`, there is an
  `n`-state AFA (hence BFA) language requiring at least `2^(2^n)` DFA states.
* **Reversal (tightness)** (`main.tex:666-676`): for `1 ≤ n` and `|Σ| ≥ 2`, there is an
  `n`-state AFA language `L` such that every BFA accepting `L^R` has at least `2^n` states.
-/

public section

namespace Papers.arxiv_2309_02748

universe u

section RevMaxWitness

variable {α : Type u}

/-- A binary `m`-state DFA (`m ≥ 2`) with even states accepting (`m / 2` final states when `m` is
even) whose reverse NFA reaches all `2^m` subsets and has `2^m` pairwise distinct left quotients.
-/
noncomputable def revMaxDFA (a : α) (m : ℕ) (hm : 2 ≤ m) : DFA α (Fin m) where
  step q sym := by
    classical
    exact if sym = a then ⟨(q.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      else if q.val = m - 1 then ⟨1, by omega⟩
      else ⟨(q.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  start := ⟨0, by omega⟩
  accept := { q | q.val % 2 = 0 }

private theorem revMaxDFA_accept_card {a : α} {m : ℕ} (hm : 2 ≤ m) (heven : m % 2 = 0) :
    Nat.card (revMaxDFA a m hm).accept = m / 2 := by
  classical
  rw [Nat.card_eq_fintype_card]
  let e : (revMaxDFA a m hm).accept ≃ Fin (m / 2) :=
    { toFun := fun q ↦ ⟨q.1.val / 2, by have := q.1.isLt; omega⟩
      invFun := fun i ↦ ⟨⟨2 * i.val, by have := i.isLt; omega⟩, by
        change (2 * i.val) % 2 = 0; omega⟩
      left_inv := fun ⟨⟨q, hq⟩, hpar⟩ ↦ by
        ext
        change 2 * (q / 2) = q
        change q % 2 = 0 at hpar
        omega
      right_inv := fun ⟨i, hi⟩ ↦ by
        ext
        change (2 * i) / 2 = i
        omega }
  rw [Fintype.card_congr e, Fintype.card_fin]

private def opL {m : ℕ} (hm : 2 ≤ m) (S : Set (Fin m)) : Set (Fin m) :=
  { j | (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ S }

private def opR {m : ℕ} (hm : 2 ≤ m) (S : Set (Fin m)) : Set (Fin m) :=
  { j | (⟨(j.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ S }

private def opT {m : ℕ} (hm : 2 ≤ m) (S : Set (Fin m)) : Set (Fin m) :=
  { j | (if j.val = 0 then ⟨1, by omega⟩ else j) ∈ S }

private theorem revMax_step_a {a : α} {m : ℕ} (hm : 2 ≤ m) (S : Set (Fin m)) :
    (revMaxDFA a m hm).toNFA.reverse.stepSet S a = opL hm S := by
  classical
  ext j
  simp only [NFA.mem_stepSet, NFA.reverse_step, DFA.toNFA_step, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, exists_eq_right, revMaxDFA, ↓reduceIte, opL]

private theorem revMax_eval_a_rep {a : α} {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (S : Set (Fin m)) :
    (revMaxDFA a m hm).toNFA.reverse.evalFrom S (List.replicate k a) =
      { j | (⟨(j.val + k) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ S } := by
  induction k generalizing S with
  | zero =>
    ext j
    simp only [List.replicate_zero, NFA.evalFrom_nil, Set.mem_ofPred_eq, Nat.add_zero,
      Nat.mod_eq_of_lt j.isLt, Fin.eta]
  | succ k ih =>
    rw [List.replicate_succ, NFA.evalFrom_cons, revMax_step_a, ih]
    ext j
    simp only [Set.mem_ofPred_eq, opL]
    have hfin : (⟨((j.val + k) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        ⟨(j.val + (k + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
      ext
      change ((j.val + k) % m + 1) % m = (j.val + (k + 1)) % m
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [hfin]

private theorem revMax_eval_opR {a : α} {m : ℕ} (hm : 2 ≤ m) (S : Set (Fin m)) :
    (revMaxDFA a m hm).toNFA.reverse.evalFrom S (List.replicate (m - 1) a) = opR hm S :=
  revMax_eval_a_rep hm (m - 1) S

private theorem revMax_eval_opT {a b : α} (hab : b ≠ a) {m : ℕ} (hm : 2 ≤ m) (S : Set (Fin m)) :
    (revMaxDFA a m hm).toNFA.reverse.evalFrom S (b :: List.replicate (m - 1) a) = opT hm S := by
  classical
  rw [NFA.evalFrom_cons, revMax_eval_opR]
  ext j
  simp only [opR, opT, NFA.mem_stepSet, NFA.reverse_step, DFA.toNFA_step, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, exists_eq_right, revMaxDFA, hab, ↓reduceIte]
  by_cases hj : j.val = 0
  · have h1 : (j.val + (m - 1)) % m = m - 1 := by
      rw [hj, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hj] at h1
    simp only [hj, ↓reduceIte]
    split_ifs
    rfl
  · have h1 : (j.val + (m - 1)) % m = j.val - 1 := by
      have hlt : j.val < m := j.isLt
      have hsum : j.val + (m - 1) = (j.val - 1) + m := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hne : j.val - 1 ≠ m - 1 := by have := j.isLt; omega
    have hfin : (⟨((j.val + (m - 1)) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
      ext
      change ((j.val + (m - 1)) % m + 1) % m = j.val
      have := j.isLt
      rw [h1, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt this]
    simp only [h1, hne, ↓reduceIte, hj]
    rw [show (⟨(j.val - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j from by
      ext; change (j.val - 1 + 1) % m = j.val
      have := j.isLt; rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt this]]

private def memBlocks (par : Bool) : List ℕ → ℕ → Bool
  | [], _ => false
  | c :: cs, i => if i < c then par else memBlocks (!par) cs (i - c)

private theorem memBlocks_replicate_one (k : ℕ) (par : Bool) (i : ℕ) (hi : i < k) :
    memBlocks par (List.replicate k 1) i = if i % 2 = 0 then par else !par := by
  induction k generalizing par i with
  | zero => omega
  | succ k ih =>
    rw [List.replicate_succ]
    cases i with
    | zero => simp [memBlocks]
    | succ i =>
      simp only [memBlocks, Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le i)), ↓reduceIte,
        Nat.add_sub_cancel]
      rw [ih (!par) i (by omega)]
      by_cases hpar : i % 2 = 0
      · have : (i + 1) % 2 ≠ 0 := by omega
        simp [hpar, this]
      · have : (i + 1) % 2 = 0 := by omega
        simp [hpar, this]

private theorem memBlocks_append_left (par : Bool) (L₁ L₂ : List ℕ) (i : ℕ) (hi : i < L₁.sum) :
    memBlocks par (L₁ ++ L₂) i = memBlocks par L₁ i := by
  induction L₁ generalizing par i with
  | nil => simp at hi
  | cons c cs ih =>
    simp only [List.cons_append, memBlocks]
    split_ifs with h
    · rfl
    · exact ih (!par) (i - c) (by simp only [List.sum_cons] at hi; omega)

private theorem memBlocks_append_right (par : Bool) (L₁ L₂ : List ℕ) (i : ℕ) (hi : L₁.sum ≤ i) :
    memBlocks par (L₁ ++ L₂) i =
      memBlocks (if L₁.length % 2 = 0 then par else !par) L₂ (i - L₁.sum) := by
  induction L₁ generalizing par i with
  | nil => simp
  | cons c cs ih =>
    simp only [List.cons_append, memBlocks, List.sum_cons, List.length_cons] at hi ⊢
    have hnot : ¬(i < c) := by omega
    simp only [hnot, ↓reduceIte]
    rw [ih (!par) (i - c) (by omega), Nat.sub_sub, Nat.add_comm c cs.sum]
    by_cases hlen : cs.length % 2 = 0
    · have h1 : (cs.length + 1) % 2 ≠ 0 := by omega
      simp [hlen, h1]
    · have h1 : (cs.length + 1) % 2 = 0 := by omega
      simp [hlen, h1]

private def RevReach (a : α) (m : ℕ) (hm : 2 ≤ m) (S : Set (Fin m)) : Prop :=
  ∃ w : List α, (revMaxDFA a m hm).toNFA.reverse.evalFrom (revMaxDFA a m hm).accept w = S

private theorem revReach_start {a : α} {m : ℕ} (hm : 2 ≤ m) :
    RevReach a m hm (revMaxDFA a m hm).accept :=
  ⟨[], NFA.evalFrom_nil _ _⟩

private theorem revReach_opL_pow {a : α} {m : ℕ} (hm : 2 ≤ m) (k : ℕ) {S : Set (Fin m)}
    (h : RevReach a m hm S) :
    RevReach a m hm { j | (⟨(j.val + k) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ S } := by
  rcases h with ⟨w, hw⟩
  refine ⟨w ++ List.replicate k a, ?_⟩
  rw [NFA.evalFrom_append, hw, revMax_eval_a_rep]

private theorem revReach_opR {a : α} {m : ℕ} (hm : 2 ≤ m) {S : Set (Fin m)}
    (h : RevReach a m hm S) : RevReach a m hm (opR hm S) := by
  rcases h with ⟨w, hw⟩
  refine ⟨w ++ List.replicate (m - 1) a, ?_⟩
  rw [NFA.evalFrom_append, hw, revMax_eval_opR]

private theorem revReach_opT {a b : α} (hab : b ≠ a) {m : ℕ} (hm : 2 ≤ m) {S : Set (Fin m)}
    (h : RevReach a m hm S) : RevReach a m hm (opT hm S) := by
  rcases h with ⟨w, hw⟩
  refine ⟨w ++ (b :: List.replicate (m - 1) a), ?_⟩
  rw [NFA.evalFrom_append, hw, revMax_eval_opT hab]

/-- Flip bit `p` of `S` to match `(p + 1) % m`. -/
private theorem revReach_copy_next {a b : α} (hab : b ≠ a) {m : ℕ} (hm : 2 ≤ m)
    {S : Set (Fin m)} (h : RevReach a m hm S) (p : Fin m) :
    RevReach a m hm
      { j | (if j = p then ⟨(p.val + 1) % m, Nat.mod_lt _ (by omega)⟩ else j) ∈ S } := by
  have h1 := revReach_opL_pow hm p.val h
  have h2 := revReach_opT hab hm h1
  have h3 := revReach_opL_pow hm (m - p.val) h2
  convert h3 using 1
  ext j
  simp only [opT, Set.mem_ofPred_eq]
  have hjp : (j.val + (m - p.val)) % m = 0 ↔ j = p := by
    have hj := j.isLt
    have hp := p.isLt
    constructor
    · intro hmod
      ext
      by_cases hle : p.val ≤ j.val
      · have hsum : j.val + (m - p.val) = (j.val - p.val) + m := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    · rintro rfl
      rw [show j.val + (m - j.val) = m by omega, Nat.mod_self]
  by_cases hEq : j = p
  · subst hEq
    have hz : (j.val + (m - j.val)) % m = 0 := hjp.mpr rfl
    simp only [hz, ↓reduceIte]
    have hfin : (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        ⟨(1 + j.val) % m, Nat.mod_lt _ (by omega)⟩ := by
      ext; change (j.val + 1) % m = (1 + j.val) % m; rw [Nat.add_comm]
    rw [hfin]
  · have hnz : (j.val + (m - p.val)) % m ≠ 0 := fun h0 ↦ hEq (hjp.mp h0)
    simp only [hEq, hnz, ↓reduceIte]
    have hback : ((j.val + (m - p.val)) % m + p.val) % m = j.val := by
      have hj := j.isLt
      have hp := p.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show j.val + (m - p.val) + p.val = j.val + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    have hfin : (⟨((j.val + (m - p.val)) % m + p.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        j := Fin.ext hback
    rw [hfin]

private def setOfBlocks {m : ℕ} (L : List ℕ) : Set (Fin m) :=
  { j | memBlocks true L j.val = true }

private theorem revReach_base_blocks {a b : α} (hab : b ≠ a) {m : ℕ} (hm : 2 ≤ m)
    (heven : m % 2 = 0) :
    ∀ k : ℕ, 1 ≤ k → 2 * k ≤ m →
      RevReach a m hm (setOfBlocks (List.replicate (2 * k - 1) 1 ++ [m - (2 * k - 1)])) := by
  intro k hk h2k
  have hmain : ∀ d : ℕ, d < m / 2 →
      RevReach a m hm (setOfBlocks (List.replicate (2 * (m / 2 - d) - 1) 1 ++
        [m - (2 * (m / 2 - d) - 1)])) := by
    intro d hd
    induction d with
    | zero =>
      have hstart := revReach_start (a := a) hm
      convert hstart using 1
      ext j
      simp only [setOfBlocks, Set.mem_ofPred_eq, Nat.sub_zero, revMaxDFA]
      have hm2 : 2 * (m / 2) = m := by omega
      rw [hm2]
      by_cases hj : j.val < m - 1
      · rw [memBlocks_append_left _ _ _ _ (by simp; omega),
          memBlocks_replicate_one _ _ _ hj]
        simp
      · have hjEq : j.val = m - 1 := by have := j.isLt; omega
        rw [memBlocks_append_right _ _ _ _ (by simp; omega)]
        have hlen : (List.replicate (m - 1) 1).length % 2 ≠ 0 := by simp; omega
        have hsum_rep : (List.replicate (m - 1) 1).sum = m - 1 := by simp
        simp only [hlen, ↓reduceIte, Bool.not_true, hsum_rep, hjEq, Nat.sub_self, memBlocks,
          show 0 < m - (m - 1) by omega, Bool.false_eq_true, false_iff]
        omega
    | succ d ih =>
      have hprev := ih (by omega)
      have h1 := revReach_opT hab hm hprev
      have h2 := revReach_opL_pow hm 2 h1
      convert h2 using 1
      ext j
      set k' := m / 2 - d
      have hk'_ge : 2 ≤ k' := by omega
      have hsub : m / 2 - (d + 1) = k' - 1 := by omega
      rw [hsub]
      simp only [setOfBlocks, opT, Set.mem_ofPred_eq]
      have hsum1 : (List.replicate (2 * (k' - 1) - 1) 1).sum = 2 * k' - 3 := by simp; omega
      have hsum2 : (List.replicate (2 * k' - 1) 1).sum = 2 * k' - 1 := by simp
      have hlen1 : (List.replicate (2 * (k' - 1) - 1) 1).length % 2 ≠ 0 := by simp; omega
      have hlen2 : (List.replicate (2 * k' - 1) 1).length % 2 ≠ 0 := by simp; omega
      have hj := j.isLt
      by_cases hjlt : j.val < 2 * k' - 3
      · rw [memBlocks_append_left _ _ _ _ (by omega),
          memBlocks_replicate_one _ _ _ (by omega)]
        have hmod : (j.val + 2) % m = j.val + 2 := Nat.mod_eq_of_lt (by omega)
        have hnz : j.val + 2 ≠ 0 := by omega
        simp only [hmod, hnz, ↓reduceIte]
        rw [memBlocks_append_left _ _ _ _ (by omega),
          memBlocks_replicate_one _ _ _ (by omega)]
        have hp : (j.val + 2) % 2 = j.val % 2 := by omega
        simp [hp]
      · rw [memBlocks_append_right _ _ _ _ (by omega)]
        simp only [hlen1, ↓reduceIte, Bool.not_true, hsum1, memBlocks,
          show j.val - (2 * k' - 3) < m - (2 * (k' - 1) - 1) by omega, Bool.false_eq_true,
          false_iff]
        by_cases hwrap : j.val + 2 < m
        · have hmod : (j.val + 2) % m = j.val + 2 := Nat.mod_eq_of_lt hwrap
          have hnz : j.val + 2 ≠ 0 := by omega
          simp only [hmod, hnz, ↓reduceIte]
          rw [memBlocks_append_right _ _ _ _ (by omega)]
          simp only [hlen2, ↓reduceIte, Bool.not_true, hsum2, memBlocks,
            show j.val + 2 - (2 * k' - 1) < m - (2 * k' - 1) by omega, Bool.false_eq_true,
            not_false_eq_true]
        · by_cases hj1 : j.val + 2 = m
          · have hmod : (j.val + 2) % m = 0 := by rw [hj1, Nat.mod_self]
            simp only [hmod, ↓reduceIte]
            rw [memBlocks_append_left _ _ _ _ (by omega),
              memBlocks_replicate_one _ _ _ (by omega)]
            decide
          · have hj2 : j.val + 2 = m + 1 := by omega
            have hmod : (j.val + 2) % m = 1 := by
              rw [hj2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            simp only [hmod, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
            rw [memBlocks_append_left _ _ _ _ (by omega),
              memBlocks_replicate_one _ _ _ (by omega)]
            decide
  have hd : m / 2 - k < m / 2 := by omega
  have hres := hmain (m / 2 - k) hd
  rwa [show m / 2 - (m / 2 - k) = k by omega] at hres

private theorem list_sum_set (L : List ℕ) (i : ℕ) (hi : i < L.length) (a : ℕ) :
    (L.set i a).sum + L[i] = L.sum + a := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.sum_cons, List.getElem_cons_zero]
      omega
    | succ i =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have h := ih i (by simp at hi; omega)
      omega

private theorem list_length_le_sum_of_pos (L : List ℕ) (h : ∀ c ∈ L, 1 ≤ c) :
    L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih fun c hc ↦ h c (List.mem_cons_of_mem _ hc)
    omega

private theorem list_sum_le_length_of_le_one (L : List ℕ) (h : ∀ c ∈ L, c ≤ 1) :
    L.sum ≤ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih fun c hc ↦ h c (List.mem_cons_of_mem _ hc)
    omega

private theorem revReach_transfer_adj {a b : α} (hab : b ≠ a) {m : ℕ} (hm : 2 ≤ m)
    (L : List ℕ) (hsum : L.sum = m) (j : ℕ) (hj : j + 1 < L.length)
    (hpos : 2 ≤ L[j]) (hd : 1 ≤ L[j + 1]) (hL : RevReach a m hm (setOfBlocks L)) :
    RevReach a m hm (setOfBlocks ((L.set j (L[j] - 1)).set (j + 1) (L[j + 1] + 1))) := by
  let L₁ := L.take j
  let c := L[j]
  let d := L[j + 1]
  let L₂ := L.drop (j + 2)
  have hlen1 : L₁.length = j := List.length_take_of_le (by omega)
  have hsplit : L = L₁ ++ (c :: d :: L₂) := by
    have h1 : L = L.take j ++ L.drop j := (List.take_append_drop j L).symm
    have h2 : L.drop j = c :: L.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
    have h3 : L.drop (j + 1) = d :: L.drop (j + 2) := List.drop_eq_getElem_cons hj
    rw [h1, h2, h3]
  have hset : (L.set j (c - 1)).set (j + 1) (d + 1) = L₁ ++ ((c - 1) :: (d + 1) :: L₂) := by
    apply List.ext_getElem
    · simp [hsplit]
    · intro k hk1 hk2
      by_cases hklt : k < j
      · have hne1 : k ≠ j + 1 := by omega
        have hne2 : k ≠ j := by omega
        rw [List.getElem_set_ne hne1.symm, List.getElem_set_ne hne2.symm,
          List.getElem_append_left (by omega)]
        simp [L₁]
      · by_cases hkj : k = j
        · subst hkj
          have hne1 : k ≠ k + 1 := by omega
          rw [List.getElem_set_ne hne1.symm, List.getElem_set_self,
            List.getElem_append_right (by omega)]
          simp [hlen1]
        · by_cases hkj1 : k = j + 1
          · subst hkj1
            rw [List.getElem_set_self, List.getElem_append_right (by omega)]
            simp [hlen1]
          · have hne1 : k ≠ j + 1 := hkj1
            have hne2 : k ≠ j := hkj
            rw [List.getElem_set_ne hne1.symm, List.getElem_set_ne hne2.symm,
              List.getElem_append_right (by omega)]
            have hsub : k - L₁.length = (k - (j + 2)) + 2 := by omega
            simp only [hsub, List.getElem_cons_succ, L₂, List.getElem_drop]
            congr 1; omega
  rw [hset]
  have hsum' : L₁.sum + c + d + L₂.sum = m := by
    have := congrArg List.sum hsplit
    simp only [List.sum_append, List.sum_cons] at this
    omega
  let p : Fin m := ⟨L₁.sum + c - 1, by omega⟩
  have hcopy := revReach_copy_next hab hm hL p
  convert hcopy using 1
  ext i
  have hi := i.isLt
  simp only [setOfBlocks, Set.mem_ofPred_eq]
  rw [hsplit]
  by_cases hlt1 : i.val < L₁.sum
  · have hne : i ≠ p := fun h ↦ by have := congrArg Fin.val h; dsimp [p] at this; omega
    simp only [hne, ↓reduceIte]
    rw [memBlocks_append_left _ _ _ _ hlt1, memBlocks_append_left _ _ _ _ hlt1]
  · rw [memBlocks_append_right _ _ _ _ (by omega)]
    set par := if L₁.length % 2 = 0 then true else !true
    by_cases hEq : i = p
    · subst hEq
      simp only [↓reduceIte]
      have hp1 : (p.val + 1) % m = L₁.sum + c := by
        dsimp [p]
        rw [show L₁.sum + c - 1 + 1 = L₁.sum + c by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hp1, memBlocks_append_right _ _ _ _ (by omega)]
      change (memBlocks par ((c - 1) :: (d + 1) :: L₂) (p.val - L₁.sum) = true) ↔
        (memBlocks par (c :: d :: L₂) (L₁.sum + c - L₁.sum) = true)
      have h1 : ¬(p.val - L₁.sum < c - 1) := by dsimp [p]; omega
      have h2 : p.val - L₁.sum - (c - 1) < d + 1 := by dsimp [p]; omega
      have h3 : ¬(L₁.sum + c - L₁.sum < c) := by omega
      have h4 : L₁.sum + c - L₁.sum - c < d := by omega
      simp only [memBlocks, h1, h2, h3, h4, ↓reduceIte]
    · simp only [hEq, ↓reduceIte]
      rw [memBlocks_append_right _ _ _ _ (by omega)]
      change (memBlocks par ((c - 1) :: (d + 1) :: L₂) (i.val - L₁.sum) = true) ↔
        (memBlocks par (c :: d :: L₂) (i.val - L₁.sum) = true)
      by_cases hltc : i.val < L₁.sum + (c - 1)
      · have h1 : i.val - L₁.sum < c - 1 := by omega
        have h2 : i.val - L₁.sum < c := by omega
        simp only [memBlocks, h1, h2, ↓reduceIte]
      · have hgt : L₁.sum + c ≤ i.val := by
          have : i.val ≠ L₁.sum + c - 1 := fun h ↦ hEq (Fin.ext h)
          omega
        by_cases hltd : i.val < L₁.sum + c + d
        · have h1 : ¬(i.val - L₁.sum < c - 1) := by omega
          have h2 : i.val - L₁.sum - (c - 1) < d + 1 := by omega
          have h3 : ¬(i.val - L₁.sum < c) := by omega
          have h4 : i.val - L₁.sum - c < d := by omega
          simp only [memBlocks, h1, h2, h3, h4, ↓reduceIte]
        · have h1 : ¬(i.val - L₁.sum < c - 1) := by omega
          have h2 : ¬(i.val - L₁.sum - (c - 1) < d + 1) := by omega
          have h3 : ¬(i.val - L₁.sum < c) := by omega
          have h4 : ¬(i.val - L₁.sum - c < d) := by omega
          have heqsub : i.val - L₁.sum - (c - 1) - (d + 1) = i.val - L₁.sum - c - d := by omega
          simp only [memBlocks, h1, h2, h3, h4, ↓reduceIte, heqsub]

private theorem revReach_transfer_wrap {a b : α} (hab : b ≠ a) {m : ℕ} (hm : 2 ≤ m)
    (L : List ℕ) (hsum : L.sum = m) (hlen : 2 ≤ L.length) (hevenL : L.length % 2 = 0)
    (hfirst : 1 ≤ L[0]) (hlast : 2 ≤ L[L.length - 1])
    (hL : RevReach a m hm (setOfBlocks L)) :
    RevReach a m hm
      (setOfBlocks ((L.set 0 (L[0] + 1)).set (L.length - 1) (L[L.length - 1] - 1))) := by
  let c := L[0]
  let d := L[L.length - 1]
  let mid := (L.tail).dropLast
  have hsplit : L = c :: (mid ++ [d]) := by
    have hne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have h1 : L = c :: L.tail := by
      have hh := (List.cons_head_tail hne).symm
      rwa [List.head_eq_getElem_zero hne] at hh
    have htail_ne : L.tail ≠ [] := by
      intro h; have := congrArg List.length h1; rw [h] at this; simp at this; omega
    have h2 : L.tail = mid ++ [L.tail.getLast htail_ne] :=
      (List.dropLast_append_getLast htail_ne).symm
    have hlast_eq : L.tail.getLast htail_ne = d := by
      rw [List.getLast_eq_getElem]
      have htl : L.tail.length = L.length - 1 := List.length_tail
      simp only [List.getElem_tail, htl, d]
      congr 1; omega
    rw [h1, h2, hlast_eq]
  have hmid_len : mid.length = L.length - 2 := by
    simp only [mid, List.length_dropLast, List.length_tail]
    omega
  have hset : (L.set 0 (c + 1)).set (L.length - 1) (d - 1) = (c + 1) :: (mid ++ [d - 1]) := by
    have hidx : L.length - 1 = mid.length + 1 := by omega
    rw [hidx]
    conv_lhs => rw [hsplit]
    simp only [List.set_cons_zero, List.set_cons_succ]
    congr 1
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      by_cases hkm : k < mid.length
      · have hne : k ≠ mid.length := by omega
        rw [List.getElem_set_ne hne.symm, List.getElem_append_left hkm,
          List.getElem_append_left hkm]
      · have hkeq : k = mid.length := by simp at hk2; omega
        subst hkeq
        rw [List.getElem_set_self, List.getElem_append_right (le_refl _)]
        simp
  rw [hset]
  have hsum' : c + mid.sum + d = m := by
    have := congrArg List.sum hsplit
    simp only [List.sum_cons, List.sum_append, List.sum_nil, add_zero] at this
    omega
  let p : Fin m := ⟨m - 1, by omega⟩
  have h1 := revReach_copy_next hab hm hL p
  have h2 := revReach_opR hm h1
  convert h2 using 1
  ext i
  have hi := i.isLt
  simp only [setOfBlocks, opR, Set.mem_ofPred_eq]
  rw [hsplit]
  by_cases hi0 : i.val = 0
  · have hmod : (i.val + (m - 1)) % m = m - 1 := by
      rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hEqp : (⟨(i.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = p := Fin.ext hmod
    have hp1 : (p.val + 1) % m = 0 := by
      dsimp [p]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    rw [hEqp]
    simp only [↓reduceIte]
    rw [hi0, hp1]
    simp only [memBlocks, show 0 < c + 1 by omega, show 0 < c by omega, ↓reduceIte]
  · have hmod : (i.val + (m - 1)) % m = i.val - 1 := by
      have hsum_i : i.val + (m - 1) = (i.val - 1) + m := by omega
      rw [hsum_i, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hnep : (⟨(i.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ p := by
      intro h; have := congrArg Fin.val h; dsimp [p] at this; omega
    simp only [hnep, ↓reduceIte]
    rw [hmod]
    by_cases hltc : i.val < c + 1
    · simp only [memBlocks, hltc, show i.val - 1 < c by omega, ↓reduceIte]
    · have h1' : ¬(i.val < c + 1) := hltc
      have h2' : ¬(i.val - 1 < c) := by omega
      simp only [memBlocks, h1', h2', ↓reduceIte]
      have hsub : i.val - (c + 1) = i.val - 1 - c := by omega
      rw [hsub]
      by_cases hmid : i.val - 1 - c < mid.sum
      · rw [memBlocks_append_left _ _ _ _ hmid, memBlocks_append_left _ _ _ _ hmid]
      · rw [memBlocks_append_right _ _ _ _ (by omega),
          memBlocks_append_right _ _ _ _ (by omega)]
        have hlen_mid : mid.length % 2 = 0 := by omega
        simp only [hlen_mid, ↓reduceIte, memBlocks,
          show i.val - 1 - c - mid.sum < d - 1 by omega,
          show i.val - 1 - c - mid.sum < d by omega]

private theorem revReach_transfer_from_last {a b : α} (hab : b ≠ a) {m : ℕ} (hm : 2 ≤ m)
    (L : List ℕ) (hsum : L.sum = m) (hlen : 2 ≤ L.length) (hevenL : L.length % 2 = 0)
    (hpos : ∀ c ∈ L, 1 ≤ c) (hlast : 2 ≤ L[L.length - 1])
    (hL : RevReach a m hm (setOfBlocks L)) :
    ∀ t : ℕ, (ht : t + 1 < L.length) →
      RevReach a m hm
        (setOfBlocks ((L.set t (L[t] + 1)).set (L.length - 1) (L[L.length - 1] - 1))) := by
  intro t ht
  induction t with
  | zero =>
    exact revReach_transfer_wrap hab hm L hsum hlen hevenL (hpos _ (List.getElem_mem _)) hlast hL
  | succ t ih =>
    have hstep1 := ih (by omega)
    let L1 := (L.set t (L[t] + 1)).set (L.length - 1) (L[L.length - 1] - 1)
    have hL1_len : L1.length = L.length := by simp [L1]
    have ht_ne_last : t ≠ L.length - 1 := by omega
    have ht1_ne_last : t + 1 ≠ L.length - 1 := by omega
    have ht1_ne_t : t + 1 ≠ t := by omega
    have hL1_t : L1[t]'(by omega) = L[t] + 1 := by
      simp [L1, List.getElem_set_ne ht_ne_last.symm]
    have hL1_t1 : L1[t + 1]'(by omega) = L[t + 1] := by
      simp [L1, List.getElem_set_ne ht1_ne_last.symm, List.getElem_set_ne ht1_ne_t.symm]
    have hL1_sum : L1.sum = m := by
      have h1 : (L.set t (L[t] + 1)).sum = L.sum + 1 := by
        have := list_sum_set L t (by omega) (L[t] + 1)
        omega
      have hlt' : L.length - 1 < (L.set t (L[t] + 1)).length := by simp; omega
      have h2 := list_sum_set (L.set t (L[t] + 1)) (L.length - 1) hlt' (L[L.length - 1] - 1)
      have hget : (L.set t (L[t] + 1))[L.length - 1] = L[L.length - 1] :=
        List.getElem_set_ne ht_ne_last hlt'
      have hlt_last : L.length - 1 < L.length := by omega
      rw [hget] at h2
      change L1.sum + L[L.length - 1] = (L.set t (L[t] + 1)).sum + (L[L.length - 1] - 1) at h2
      have hsub : L[L.length - 1] - 1 + 1 = L[L.length - 1] := Nat.sub_add_cancel (by omega)
      have h3 : L1.sum + L[L.length - 1] = m + L[L.length - 1] := by
        rw [h2, h1, hsum]; linarith
      exact Nat.add_right_cancel h3
    have hL1_pos_t : 2 ≤ L1[t]'(by omega) := by
      rw [hL1_t]; have := hpos _ (List.getElem_mem (show t < L.length by omega)); omega
    have hL1_pos_t1 : 1 ≤ L1[t + 1]'(by omega) := by
      rw [hL1_t1]; exact hpos _ (List.getElem_mem (show t + 1 < L.length by omega))
    have hstep2 := revReach_transfer_adj hab hm L1 hL1_sum t (by omega) hL1_pos_t hL1_pos_t1 hstep1
    convert hstep2 using 2
    rw [hL1_t, hL1_t1, Nat.add_sub_cancel]
    apply List.ext_getElem
    · simp [L1]
    · intro i hi1 hi2
      by_cases hi_last : i = L.length - 1
      · subst hi_last
        have hne1 : L.length - 1 ≠ t + 1 := by omega
        have hne2 : L.length - 1 ≠ t := by omega
        simp [L1, List.getElem_set_ne hne1.symm, List.getElem_set_ne hne2.symm]
      · by_cases hi_t1 : i = t + 1
        · subst hi_t1
          simp [L1, List.getElem_set_ne ht1_ne_last.symm]
        · by_cases hi_t : i = t
          · subst hi_t
            simp [L1, List.getElem_set_ne ht_ne_last.symm, List.getElem_set_ne ht1_ne_t]
          · simp [L1, List.getElem_set_ne (Ne.symm hi_last),
              List.getElem_set_ne (Ne.symm hi_t1), List.getElem_set_ne (Ne.symm hi_t)]

private theorem revReach_of_blocks {a b : α} (hab : b ≠ a) {m : ℕ} (hm : 2 ≤ m)
    (heven : m % 2 = 0) :
    ∀ (s : ℕ) (L : List ℕ),
      L.sum = m → 2 ≤ L.length → L.length % 2 = 0 → (∀ c ∈ L, 1 ≤ c) →
      (L.take (L.length - 1)).sum - (L.length - 1) = s →
      RevReach a m hm (setOfBlocks L) := by
  intro s
  induction s with
  | zero =>
    intro L hsum hlen hevenL hpos hs
    have htake_ge : L.length - 1 ≤ (L.take (L.length - 1)).sum := by
      have hlen_take : (L.take (L.length - 1)).length = L.length - 1 :=
        List.length_take_of_le (by omega)
      have hall : ∀ c ∈ L.take (L.length - 1), 1 ≤ c :=
        fun c hc ↦ hpos c (List.mem_of_mem_take hc)
      have hle := list_length_le_sum_of_pos (L.take (L.length - 1)) hall
      omega
    have htake_eq : (L.take (L.length - 1)).sum = L.length - 1 := by omega
    have hprefix : L.take (L.length - 1) = List.replicate (L.length - 1) 1 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_replicate]
        have hge : 1 ≤ (L.take (L.length - 1))[i] :=
          hpos _ (List.mem_of_mem_take (List.getElem_mem hi1))
        by_contra hne
        have hgt : 2 ≤ (L.take (L.length - 1))[i] := by omega
        have hsum_gt : L.length - 1 < (L.take (L.length - 1)).sum := by
          let T := L.take (L.length - 1)
          have hT : T = T.take i ++ T[i] :: T.drop (i + 1) := by
            rw [← List.drop_eq_getElem_cons hi1, List.take_append_drop]
          have h1 : (T.take i).length ≤ (T.take i).sum :=
            list_length_le_sum_of_pos _
              (fun c hc ↦ hpos c (List.mem_of_mem_take (List.mem_of_mem_take hc)))
          have h2 : (T.drop (i + 1)).length ≤ (T.drop (i + 1)).sum :=
            list_length_le_sum_of_pos _
              (fun c hc ↦ hpos c (List.mem_of_mem_take (List.mem_of_mem_drop hc)))
          have hsumT : T.sum = (T.take i).sum + T[i] + (T.drop (i + 1)).sum := by
            conv_lhs => rw [hT]
            simp only [List.sum_append, List.sum_cons]
            omega
          have hlenT : T.length = (T.take i).length + 1 + (T.drop (i + 1)).length := by
            conv_lhs => rw [hT]
            simp only [List.length_append, List.length_cons]
            omega
          have hTlen : T.length = L.length - 1 := List.length_take_of_le (by omega)
          have hTi : 2 ≤ T[i] := hgt
          change L.length - 1 < T.sum
          omega
        omega
    have hL_eq : L = List.replicate (L.length - 1) 1 ++ [m - (L.length - 1)] := by
      have h1 : L = L.take (L.length - 1) ++ L.drop (L.length - 1) :=
        (List.take_append_drop (L.length - 1) L).symm
      have hdrop : L.drop (L.length - 1) = [L[L.length - 1]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega)]
        have hnil : L.drop (L.length - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil]
      have hlast_eq : L[L.length - 1]'(by omega) = m - (L.length - 1) := by
        have := congrArg List.sum h1
        rw [hprefix, hdrop] at this
        have hrep : (List.replicate (L.length - 1) 1).sum = L.length - 1 := by simp
        simp only [List.sum_append, hrep, List.sum_singleton] at this
        omega
      conv_lhs => rw [h1, hprefix, hdrop, hlast_eq]
    have hlen_le_m : L.length ≤ m := by
      have := list_length_le_sum_of_pos L hpos
      omega
    let k := L.length / 2
    have hk : 1 ≤ k := by omega
    have h2k : 2 * k = L.length := by omega
    rw [hL_eq, ← h2k]
    exact revReach_base_blocks hab hm heven k hk (by omega)
  | succ s ih =>
    intro L hsum hlen hevenL hpos hs
    have hex : ∃ t : ℕ, ∃ (ht : t + 1 < L.length), 2 ≤ L[t] := by
      by_contra hno
      push Not at hno
      have hle1 : (L.take (L.length - 1)).sum ≤ L.length - 1 := by
        have hall : ∀ c ∈ L.take (L.length - 1), c ≤ 1 := by
          intro c hc
          rw [List.mem_iff_getElem] at hc
          rcases hc with ⟨i, hi, rfl⟩
          rw [List.getElem_take]
          have hlt : i + 1 < L.length := by
            have hlen_t : (L.take (L.length - 1)).length = L.length - 1 :=
              List.length_take_of_le (by omega)
            omega
          have := hno i hlt
          omega
        have hle := list_sum_le_length_of_le_one (L.take (L.length - 1)) hall
        rw [List.length_take_of_le (by omega)] at hle
        exact hle
      omega
    rcases hex with ⟨t, ht, ht2⟩
    let L' := (L.set t (L[t] - 1)).set (L.length - 1) (L[L.length - 1] + 1)
    have hL'_len : L'.length = L.length := by simp [L']
    have ht_ne_last : t ≠ L.length - 1 := by omega
    have hL'_t : L'[t]'(by omega) = L[t] - 1 := by
      simp [L', List.getElem_set_ne ht_ne_last.symm]
    have hL'_last : L'[L.length - 1]'(by omega) = L[L.length - 1] + 1 := by
      simp [L']
    have hL'_pos : ∀ c ∈ L', 1 ≤ c := by
      intro c hc
      rw [List.mem_iff_getElem] at hc
      rcases hc with ⟨i, hi, rfl⟩
      by_cases hi1 : i = L.length - 1
      · subst hi1; rw [hL'_last]; omega
      · by_cases hi2 : i = t
        · subst hi2; rw [hL'_t]; omega
        · have : L'[i] = L[i]'(by omega) := by
            simp [L', List.getElem_set_ne (Ne.symm hi1), List.getElem_set_ne (Ne.symm hi2)]
          rw [this]; exact hpos _ (List.getElem_mem _)
    have hL'_sum : L'.sum = m := by
      have h1 : (L.set t (L[t] - 1)).sum = L.sum - 1 := by
        have := list_sum_set L t (by omega) (L[t] - 1)
        omega
      have h2 : L'.sum = (L.set t (L[t] - 1)).sum + 1 := by
        have hlt' : L.length - 1 < (L.set t (L[t] - 1)).length := by simp; omega
        have := list_sum_set (L.set t (L[t] - 1)) (L.length - 1) hlt' (L[L.length - 1] + 1)
        have hget : (L.set t (L[t] - 1))[L.length - 1] = L[L.length - 1] :=
          List.getElem_set_ne ht_ne_last hlt'
        rw [hget] at this
        change ((L.set t (L[t] - 1)).set (L.length - 1) (L[L.length - 1] + 1)).sum = _
        omega
      omega
    have hL'_take : L'.take (L'.length - 1) = (L.take (L.length - 1)).set t (L[t] - 1) := by
      apply List.ext_getElem
      · simp [L']
      · intro i hi1 hi2
        have hilt : i < L.length - 1 := by
          have : (L'.take (L'.length - 1)).length = L.length - 1 := by
            rw [List.length_take_of_le (by omega), hL'_len]
          omega
        have hi_ne : i ≠ L.length - 1 := by omega
        rw [List.getElem_take]
        by_cases hit : i = t
        · subst hit
          simp [L', List.getElem_set_ne ht_ne_last.symm]
        · simp [L', List.getElem_set_ne (Ne.symm hi_ne), List.getElem_set_ne (Ne.symm hit)]
    have hL'_s : (L'.take (L'.length - 1)).sum - (L'.length - 1) = s := by
      rw [hL'_take, hL'_len]
      have hlt_t : t < (L.take (L.length - 1)).length := by
        rw [List.length_take_of_le (by omega)]; omega
      have := list_sum_set (L.take (L.length - 1)) t hlt_t (L[t] - 1)
      simp only [List.getElem_take] at this
      omega
    have hreach' := ih L' hL'_sum (by omega) (by omega) hL'_pos hL'_s
    have hL'_last2 : 2 ≤ L'[L'.length - 1]'(by omega) := by
      simp only [hL'_len, hL'_last]
      have := hpos _ (List.getElem_mem (show L.length - 1 < L.length by omega)); omega
    have htrans := revReach_transfer_from_last hab hm L' hL'_sum (by omega) (by omega) hL'_pos
      hL'_last2 hreach' t (by omega)
    convert htrans using 2
    apply List.ext_getElem
    · simp [L']
    · intro i hi1 hi2
      simp only [hL'_len, hL'_t, hL'_last, Nat.add_sub_cancel]
      by_cases hi_last : i = L.length - 1
      · subst hi_last; simp [L']
      · by_cases hi_t : i = t
        · subst hi_t
          rw [List.getElem_set_ne ht_ne_last.symm, List.getElem_set_self]
          omega
        · simp [L', List.getElem_set_ne (Ne.symm hi_last), List.getElem_set_ne (Ne.symm hi_t)]

private def runLengthsAux (par : Bool) (acc : ℕ) : List Bool → List ℕ
  | [] => [acc]
  | x :: xs =>
    if x = par then runLengthsAux par (acc + 1) xs
    else acc :: runLengthsAux (!par) 1 xs

private theorem runLengthsAux_sum (par : Bool) (acc : ℕ) (bs : List Bool) :
    (runLengthsAux par acc bs).sum = acc + bs.length := by
  induction bs generalizing par acc with
  | nil => simp [runLengthsAux]
  | cons x xs ih =>
    simp only [runLengthsAux, List.length_cons]
    split_ifs with h
    · rw [ih]; omega
    · simp only [List.sum_cons, ih]; omega

private theorem runLengthsAux_pos (par : Bool) (acc : ℕ) (hacc : 1 ≤ acc) (bs : List Bool) :
    ∀ c ∈ runLengthsAux par acc bs, 1 ≤ c := by
  induction bs generalizing par acc with
  | nil =>
    intro c hc; simp only [runLengthsAux, List.mem_singleton] at hc; omega
  | cons x xs ih =>
    simp only [runLengthsAux]
    split_ifs with h
    · exact ih par (acc + 1) (by omega)
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact hacc
      · exact ih (!par) 1 (by omega) c hmem

private theorem runLengthsAux_len_mod_two (par : Bool) (acc : ℕ) (bs : List Bool) :
    (runLengthsAux par acc bs).length % 2 =
      if h : bs = [] then 1
      else if bs.getLast h = par then 1 else 0 := by
  induction bs generalizing par acc with
  | nil => simp [runLengthsAux]
  | cons x xs ih =>
    simp only [runLengthsAux]
    cases xs with
    | nil =>
      simp only [List.cons_ne_nil, ↓reduceDIte, List.getLast_singleton]
      by_cases h : x = par <;> simp [runLengthsAux, h]
    | cons y ys =>
      have hgl : (x :: y :: ys).getLast (List.cons_ne_nil _ _) =
          (y :: ys).getLast (List.cons_ne_nil _ _) := List.getLast_cons _
      simp only [List.cons_ne_nil, ↓reduceDIte, hgl]
      by_cases h : x = par
      · simp only [h, ↓reduceIte]
        have hih := ih par (acc + 1)
        simp only [List.cons_ne_nil, ↓reduceDIte] at hih
        exact hih
      · simp only [h, ↓reduceIte, List.length_cons]
        have hih := ih (!par) 1
        simp only [List.cons_ne_nil, ↓reduceDIte] at hih
        cases hpar : par <;> cases hlast : (y :: ys).getLast (List.cons_ne_nil y ys) <;>
          simp only [hpar, hlast, Bool.not_true, Bool.not_false, Bool.false_eq_true,
            Bool.true_eq_false, ↓reduceIte] at hih ⊢ <;> omega

private theorem memBlocks_runLengthsAux (par : Bool) (acc : ℕ) (bs : List Bool) (i : ℕ)
    (hi : i < acc + bs.length) :
    memBlocks par (runLengthsAux par acc bs) i =
      if h : i < acc then par else bs[i - acc]'(by omega) := by
  induction bs generalizing par acc i with
  | nil =>
    simp only [runLengthsAux, memBlocks, List.length_nil, add_zero] at hi ⊢
    simp [hi]
  | cons x xs ih =>
    simp only [runLengthsAux, List.length_cons] at hi ⊢
    by_cases h : x = par
    · simp only [h, ↓reduceIte]
      rw [ih par (acc + 1) i (by omega)]
      by_cases h1 : i < acc
      · have h2 : i < acc + 1 := by omega
        simp only [h1, h2, ↓reduceDIte]
      · by_cases h2 : i < acc + 1
        · have heq : i - acc = 0 := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hget : (par :: xs)[i - acc]'(by simp; omega) = (par :: xs)[0]'(by simp) := by congr 1
          rw [hget, List.getElem_cons_zero]
        · have heq : i - acc = (i - (acc + 1)) + 1 := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hget : (par :: xs)[i - acc]'(by simp; omega) =
              (par :: xs)[(i - (acc + 1)) + 1]'(by simp; omega) := by congr 1
          rw [hget, List.getElem_cons_succ]
    · simp only [h, ↓reduceIte, memBlocks]
      by_cases h1 : i < acc
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        rw [ih (!par) 1 (i - acc) (by omega)]
        by_cases h2 : i - acc < 1
        · have heq : i - acc = 0 := by omega
          have hx : x = !par := by cases par <;> cases x <;> simp_all
          simp only [h2, ↓reduceDIte]
          have hget : (x :: xs)[i - acc]'(by simp; omega) = (x :: xs)[0]'(by simp) := by congr 1
          rw [hget, List.getElem_cons_zero, hx]
        · have heq : i - acc = (i - acc - 1) + 1 := by omega
          simp only [h2, ↓reduceDIte]
          have hget : (x :: xs)[i - acc]'(by simp; omega) =
              (x :: xs)[(i - acc - 1) + 1]'(by simp; omega) := by congr 1
          rw [hget, List.getElem_cons_succ]

private theorem revReach_compl {a : α} {m : ℕ} (hm : 2 ≤ m) (heven : m % 2 = 0) {S : Set (Fin m)}
    (h : RevReach a m hm S) : RevReach a m hm Sᶜ := by
  rcases h with ⟨w, hw⟩
  have hstep_compl : ∀ (T : Set (Fin m)) (c : α),
      (revMaxDFA a m hm).toNFA.reverse.stepSet Tᶜ c =
        ((revMaxDFA a m hm).toNFA.reverse.stepSet T c)ᶜ := by
    intro T c
    ext j
    simp only [NFA.mem_stepSet, NFA.reverse_step, DFA.toNFA_step, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, exists_eq_right, Set.mem_compl_iff]
  have heval_compl : ∀ (T : Set (Fin m)) (u : List α),
      (revMaxDFA a m hm).toNFA.reverse.evalFrom Tᶜ u =
        ((revMaxDFA a m hm).toNFA.reverse.evalFrom T u)ᶜ := by
    intro T u
    induction u generalizing T with
    | nil => simp only [NFA.evalFrom_nil]
    | cons c u ih => rw [NFA.evalFrom_cons, NFA.evalFrom_cons, hstep_compl, ih]
  refine ⟨a :: w, ?_⟩
  rw [NFA.evalFrom_cons, revMax_step_a]
  have hopL : opL hm (revMaxDFA a m hm).accept = (revMaxDFA a m hm).acceptᶜ := by
    ext j
    simp only [opL, revMaxDFA, Set.mem_ofPred_eq, Set.mem_compl_iff]
    have hj := j.isLt
    by_cases hj1 : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt hj1]; omega
    · have : j.val + 1 = m := by omega
      rw [this, Nat.mod_self]
      omega
  rw [hopL, heval_compl, hw]

private theorem revReach_empty {a b : α} (hab : b ≠ a) {m : ℕ} (hm : 2 ≤ m) (heven : m % 2 = 0) :
    RevReach a m hm (∅ : Set (Fin m)) := by
  have hbase := revReach_base_blocks hab hm heven 1 (by omega) hm
  have hT := revReach_opT hab hm hbase
  convert hT using 1
  ext j
  simp only [Set.mem_empty_iff_false, opT, setOfBlocks, Set.mem_ofPred_eq, false_iff]
  split_ifs with h0
  · simp only [show 2 * 1 - 1 = 1 by omega, List.replicate_one, List.singleton_append,
      memBlocks, show ¬(1 < 1) by omega, ↓reduceIte, Bool.not_true, Nat.sub_self,
      show 0 < m - 1 by omega, Bool.false_eq_true, not_false_eq_true]
  · simp only [show 2 * 1 - 1 = 1 by omega, List.replicate_one, List.singleton_append,
      memBlocks, show ¬(j.val < 1) by omega, ↓reduceIte, Bool.not_true,
      show j.val - 1 < m - 1 by have := j.isLt; omega, Bool.false_eq_true, not_false_eq_true]

/-- Every subset `S : Set (Fin m)` (`m` even, `2 ≤ m`) is reachable in `(revMaxDFA a m hm)^R`. -/
private theorem revReach_all {a b : α} (hab : b ≠ a) {m : ℕ} (hm : 2 ≤ m) (heven : m % 2 = 0)
    (S : Set (Fin m)) : RevReach a m hm S := by
  classical
  by_cases hEmpty : S = ∅
  · subst hEmpty; exact revReach_empty hab hm heven
  · by_cases hUniv : S = Set.univ
    · subst hUniv
      simpa only [Set.compl_empty] using revReach_compl hm heven (revReach_empty hab hm heven)
    · have hne : ∃ x : Fin m, x ∈ S := Set.nonempty_iff_ne_empty.mpr hEmpty
      have hnc : ∃ y : Fin m, y ∉ S := by
        by_contra hall
        push Not at hall
        exact hUniv (Set.eq_univ_of_forall hall)
      have hbound : ∃ r : Fin m, r ∈ S ∧
          (⟨(r.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∉ S := by
        rcases hne with ⟨x, hx⟩
        rcases hnc with ⟨y, hy⟩
        let d := (x.val + m - y.val) % m
        have hex_k : ∃ k : ℕ, (⟨(y.val + k) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ S := by
          refine ⟨d, ?_⟩
          have hd : (y.val + d) % m = x.val := by
            have hxlt := x.isLt; have hylt := y.isLt
            dsimp [d]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show y.val + (x.val + m - y.val) = x.val + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hxlt]
          have hfin : (⟨(y.val + d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = x := Fin.ext hd
          rwa [hfin]
        let k := Nat.find hex_k
        have hk_in : (⟨(y.val + k) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ S :=
          Nat.find_spec hex_k
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hkz : k = 0 := by omega
          have hfin : (⟨(y.val + k) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = y := by
            ext; change (y.val + k) % m = y.val
            rw [hkz, Nat.add_zero, Nat.mod_eq_of_lt y.isLt]
          rw [hfin] at hk_in
          exact hy hk_in
        have hk_prev : (⟨(y.val + (k - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∉ S :=
          Nat.find_min hex_k (by omega)
        refine ⟨⟨(y.val + k) % m, Nat.mod_lt _ (by omega)⟩, hk_in, ?_⟩
        have hprev_eq :
            ((y.val + k) % m + (m - 1)) % m = (y.val + (k - 1)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show y.val + k + (m - 1) = y.val + (k - 1) + m by omega, Nat.add_mod_right]
        have hfin : (⟨((y.val + k) % m + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨(y.val + (k - 1)) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hprev_eq
        rwa [hfin]
      rcases hbound with ⟨r, hr_in, hr_prev⟩
      let S' : Set (Fin m) :=
        { j | (⟨(j.val + r.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ S }
      let bs : List Bool := List.ofFn fun i : Fin (m - 1) ↦
        decide ((⟨i.val + 1, by omega⟩ : Fin m) ∈ S')
      let L := runLengthsAux true 1 bs
      have hbs_len : bs.length = m - 1 := List.length_ofFn
      have hbs_ne : bs ≠ [] := by intro h; rw [h] at hbs_len; simp at hbs_len; omega
      have hbs_last : bs.getLast hbs_ne = false := by
        rw [List.getLast_eq_getElem]
        simp only [hbs_len]
        simp only [bs, List.getElem_ofFn, decide_eq_false_iff_not, S', Set.mem_ofPred_eq]
        have hval : (m - 1 - 1 + 1 + r.val) % m = (r.val + (m - 1)) % m := by
          rw [show m - 1 - 1 + 1 + r.val = r.val + (m - 1) by omega]
        have hfin : (⟨(m - 1 - 1 + 1 + r.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨(r.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hval
        rwa [hfin]
      have hL_sum : L.sum = m := by
        have h := runLengthsAux_sum true 1 bs
        change (runLengthsAux true 1 bs).sum = m
        omega
      have hL_even : L.length % 2 = 0 := by
        have hpar := runLengthsAux_len_mod_two true 1 bs
        simp only [hbs_ne, ↓reduceDIte, hbs_last, Bool.false_eq_true, ↓reduceIte] at hpar
        exact hpar
      have hL_pos : ∀ c ∈ L, 1 ≤ c := runLengthsAux_pos true 1 (by omega) bs
      have hL_len2 : 2 ≤ L.length := by
        have hneL : L ≠ [] := by
          intro h; rw [h] at hL_sum; simp at hL_sum; omega
        have h1 : 1 ≤ L.length := List.length_pos_iff.mpr hneL
        omega
      have hS'_eq : setOfBlocks L = S' := by
        ext j
        simp only [setOfBlocks, Set.mem_ofPred_eq, L]
        rw [memBlocks_runLengthsAux true 1 bs j.val (by omega)]
        by_cases hj0 : j.val < 1
        · have hjz : j.val = 0 := by omega
          simp only [hj0, ↓reduceDIte]
          simp only [true_iff, S', Set.mem_ofPred_eq, hjz, Nat.zero_add,
            Nat.mod_eq_of_lt r.isLt, Fin.eta]
          exact hr_in
        · simp only [hj0, ↓reduceDIte]
          simp only [bs, List.getElem_ofFn, decide_eq_true_eq]
          have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := by
            ext; change j.val - 1 + 1 = j.val; omega
          rw [hfin]
      have hreach_S' : RevReach a m hm S' := by
        rw [← hS'_eq]
        exact revReach_of_blocks hab hm heven ((L.take (L.length - 1)).sum - (L.length - 1))
          L hL_sum hL_len2 hL_even hL_pos rfl
      have hshift := revReach_opL_pow hm (m - r.val) hreach_S'
      convert hshift using 1
      ext j
      simp only [S', Set.mem_ofPred_eq]
      have hback : ((j.val + (m - r.val)) % m + r.val) % m = j.val := by
        have hj := j.isLt; have hr := r.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show j.val + (m - r.val) + r.val = j.val + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]
      have hfin : (⟨((j.val + (m - r.val)) % m + r.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          j := Fin.ext hback
      rw [hfin]

/-- Every DFA accepting `(revMaxDFA a m hm)^R` (`m` even, `2 ≤ m`, `b ≠ a`) has at least `2^m`
states. -/
theorem revMaxDFA_rev_card_ge {a b : α} (hab : b ≠ a) {m : ℕ} (hm : 2 ≤ m) (heven : m % 2 = 0)
    {σ : Type*} [Fintype σ] (D : DFA α σ) (hD : D.accepts = (revMaxDFA a m hm).accepts.reverse) :
    2 ^ m ≤ Fintype.card σ := by
  classical
  have hreach := fun S : Set (Fin m) ↦ revReach_all hab hm heven S
  choose w hw using hreach
  have hdist : Pairwise fun S T : Set (Fin m) ↦
      (revMaxDFA a m hm).accepts.reverse.leftQuotient (w S) ≠
      (revMaxDFA a m hm).accepts.reverse.leftQuotient (w T) := by
    intro S T hne heq
    apply hne
    ext i
    have hmem : ∀ U : Set (Fin m),
        List.replicate i.val a ∈ (revMaxDFA a m hm).accepts.reverse.leftQuotient (w U) ↔
          i ∈ U := by
      intro U
      rw [Language.mem_leftQuotient, Language.mem_reverse, ← DFA.toNFA_correct,
        ← NFA.mem_accepts_reverse, NFA.mem_accepts, NFA.evalFrom_append]
      have hstart : (revMaxDFA a m hm).toNFA.reverse.start = (revMaxDFA a m hm).accept := rfl
      have hacc : (revMaxDFA a m hm).toNFA.reverse.accept = {(⟨0, by omega⟩ : Fin m)} := rfl
      rw [hstart, hw U, hacc, revMax_eval_a_rep]
      simp only [Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq, Nat.zero_add,
        Nat.mod_eq_of_lt i.isLt, Fin.eta]
    have hiff : List.replicate i.val a ∈ (revMaxDFA a m hm).accepts.reverse.leftQuotient (w S) ↔
        List.replicate i.val a ∈ (revMaxDFA a m hm).accepts.reverse.leftQuotient (w T) := by
      rw [heq]
    rwa [hmem S, hmem T] at hiff
  have hle := dfa_card_ge_of_pairwise_leftQuotient D hD w hdist
  simpa only [Fintype.card_set, Fintype.card_fin] using hle

/-- `(revMaxDFA a (2^n))^R` is accepted by an `n`-state AFA for every `1 ≤ n`. -/
theorem hasAFA_revMaxDFA_reverse {a : α} {n : ℕ} (hn : 1 ≤ n) :
    HasAFA (revMaxDFA a (2 ^ n) (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn)).accepts.reverse n := by
  have hm : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have heven : 2 ^ n % 2 = 0 := by
    have h1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ, Nat.mul_comm]
    omega
  have : Nonempty (Fin (2 ^ n)) := Fin.pos_iff_nonempty.mp (by omega)
  apply co_dfa_to_afa hn
  refine hasDFAWithFinal_iff.mpr
    ⟨Fin (2 ^ n), inferInstance, inferInstance, revMaxDFA a (2 ^ n) hm,
      Fintype.card_fin _, ?_, rfl⟩
  rw [revMaxDFA_accept_card hm heven]
  have h1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ, Nat.mul_comm]
  omega

end RevMaxWitness

/-- **Proposition 8 (tightness)** (`main.tex:314-338`): if `|Σ| ≥ 2` and `1 ≤ n`, there exists
a language `L` accepted by an `n`-state AFA (hence an `n`-state BFA) such that every DFA accepting
`L` has at least `2^(2^n)` states. -/
theorem prop_bfa_to_dfa_tight {α : Type u} [Fintype α] (hα : 2 ≤ Fintype.card α)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : Language α, HasAFA L n ∧
      ∀ {σ : Type*} [Fintype σ] (D : DFA α σ), D.accepts = L → 2 ^ (2 ^ n) ≤ Fintype.card σ := by
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hm : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have heven : 2 ^ n % 2 = 0 := by
    have h1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ, Nat.mul_comm]
    omega
  refine ⟨(revMaxDFA a (2 ^ n) hm).accepts.reverse, hasAFA_revMaxDFA_reverse hn, ?_⟩
  intro σ _ D hD
  exact revMaxDFA_rev_card_ge (Ne.symm hab) hm heven D hD

/-- **Reversal on BFAs and AFAs (tightness)** (`main.tex:666-676`): for `|Σ| ≥ 2` and `1 ≤ n`,
there exists a language `L` accepted by an `n`-state AFA such that every BFA accepting `L^R` has
at least `2^n` states. -/
theorem thm_reversal_afa_to_bfa_tight {α : Type u} [Fintype α] (hα : 2 ≤ Fintype.card α)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : Language α, HasAFA L n ∧
      ∀ {σ : Type*} [Fintype σ] [Nonempty σ] (M : BFA α σ),
        M.accepts = L.reverse → 2 ^ n ≤ Fintype.card σ := by
  classical
  rcases prop_bfa_to_dfa_tight hα hn with ⟨L, hAFA, hlower⟩
  refine ⟨L, hAFA, fun {σ} _ _ M hM ↦ ?_⟩
  have hD := hlower M.toRevDFA (by rw [M.toRevDFA_accepts, hM, Language.reverse_reverse])
  rw [Fintype.card_fun, Fintype.card_bool] at hD
  by_contra hlt
  push Not at hlt
  have hlt2 : 2 ^ Fintype.card σ < 2 ^ (2 ^ n) := Nat.pow_lt_pow_right (by omega) hlt
  omega

end Papers.arxiv_2309_02748
