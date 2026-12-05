module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, Rachel Yun Zhang, "A New
   Upper Bound on the Maximal Error Resilience of Interactive Error-Correcting Codes",
   arXiv:2305.04376, https://arxiv.org/abs/2305.04376. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2305_04376.Attack1
public import Papers.arxiv_2305_04376.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_04376.Preliminaries

/-!
# Attack 2: Random-Feedback Triple-Confusion Attack

This module formalizes Section 4.2 (`claim:14`, `lem:14-12`, and `lem:attack2`) of Gupta and
Zhang (`arXiv:2305.04376`).

## Main definitions

* `Papers.arxiv_2305_04376.causalCenter3`: the causal majority-then-switch center string
  `a(y₁, y₂, y₃; b)` for three binary strings of length `A`.

## Main results

* `Papers.arxiv_2305_04376.claim14_max_dist_le` (`claim:14`): if three strings have pairwise
  diameter at most `(1 / 2 + ε) * A`, then `causalCenter3` lies within Hamming distance
  `(1 / 4 + ε / 2) * A + 1` of all three.
* `Papers.arxiv_2305_04376.exists_attack_quarter_half` (repaired `lem:14-12`): for
  `0 < ε ≤ 1 / 10`, `2 / ε^2 ≤ |X|`, and `3 * log(1 / ε) / (2 * ε^3) < A + B`, there exist
  three distinct inputs and a transcript `T` achievable with at most
  `(1 / 4 + 3 * ε / 2) * A + (1 / 2 + ε) * B + 1` corruptions for all three.
* `Papers.arxiv_2305_04376.attack2_succeeds` (`lem:attack2`): for `0 < ε < 1 / 10`,
  `141 * log(1 / ε) / (21 * ε^3) ≤ k`, and `k ≤ A₁ + A₂`, Attack 2 succeeds with at most
  `(1 / 4 + 3 * ε / 2) * A₁ + (1 / 2 + ε) * B₁ + (1 / 3) * A₂ + 2` corruptions.
-/

public section

namespace Papers.arxiv_2305_04376

open Finset

/-! ### Claim `claim:14`: Causal center of three close strings -/

/-- Exact majority-disagreement identity for three bits: for any two distinct indices among
three bits, their disagreements with the majority sum to their pairwise disagreement. -/
private theorem maj3_fin3_ne_add_ne (f : Fin 3 → Bool) {i j : Fin 3} (hij : i ≠ j) :
    (if f i ≠ maj3 (f 0) (f 1) (f 2) then 1 else 0) +
      (if f j ≠ maj3 (f 0) (f 1) (f 2) then 1 else 0) =
      if f i ≠ f j then 1 else 0 := by
  have hne_sym : ∀ a b : Bool, (if a ≠ b then 1 else 0) = if b ≠ a then 1 else 0 := by
    intro a b; cases a <;> cases b <;> rfl
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
  · exact (hij rfl).elim
  · exact maj3_ne_add_ne (f 0) (f 1) (f 2)
  · rw [maj3_comm_right]
    exact maj3_ne_add_ne (f 0) (f 2) (f 1)
  · rw [add_comm, hne_sym (f 1) (f 0)]
    exact maj3_ne_add_ne (f 0) (f 1) (f 2)
  · exact (hij rfl).elim
  · rw [maj3_cycle]
    exact maj3_ne_add_ne (f 1) (f 2) (f 0)
  · rw [add_comm, maj3_comm_right, hne_sym (f 2) (f 0)]
    exact maj3_ne_add_ne (f 0) (f 2) (f 1)
  · rw [add_comm, maj3_cycle, hne_sym (f 2) (f 1)]
    exact maj3_ne_add_ne (f 1) (f 2) (f 0)
  · exact (hij rfl).elim

/-- Prefix state for constructing `causalCenter3`: `(z, d, sw)`. -/
private def causalCenter3State {A : ℕ} (s : Fin 3 → Fin A → Bool) (M : ℕ) :
    (m : ℕ) → m ≤ A → (Fin A → Bool) × (Fin 3 → ℕ) × Option (Fin 3)
  | 0, _ => (fun _ ↦ false, fun _ ↦ 0, none)
  | m + 1, hm =>
    let st := causalCenter3State s M m (Nat.le_of_succ_le hm)
    let z := st.1
    let d := st.2.1
    let sw := st.2.2
    let t : Fin A := ⟨m, hm⟩
    let b : Bool := match sw with
      | some j₀ => s j₀ t
      | none => maj3 (s 0 t) (s 1 t) (s 2 t)
    let z' := Function.update z t b
    let d' : Fin 3 → ℕ := fun i ↦ d i + if s i t ≠ b then 1 else 0
    let sw' : Option (Fin 3) := match sw with
      | some j₀ => some j₀
      | none =>
        if M ≤ d' 0 then some 0
        else if M ≤ d' 1 then some 1
        else if M ≤ d' 2 then some 2
        else none
    (z', d', sw')

/-- Causal majority-then-switch center string `a(y₁, y₂, y₃; b)` for three binary strings of
length `A` with switching threshold `M` (`arXiv:2305.04376`, Section 4.2). -/
def causalCenter3 {A : ℕ} (s : Fin 3 → Fin A → Bool) (M : ℕ) : Fin A → Bool :=
  (causalCenter3State s M A le_rfl).1

private theorem causalCenter3State_z_eq_of_le {A : ℕ} (s : Fin 3 → Fin A → Bool) (M : ℕ)
    {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ A) (r : Fin A) (hr : r.1 < m₁) :
    (causalCenter3State s M m₂ hm₂).1 r =
      (causalCenter3State s M m₁ (Nat.le_trans h12 hm₂)).1 r := by
  induction m₂ with
  | zero => omega
  | succ k ih =>
    by_cases hlt : m₁ ≤ k
    · have hne : r ≠ ⟨k, hm₂⟩ := fun h ↦ by have : r.1 = k := congrArg Fin.val h; omega
      simp only [causalCenter3State, Function.update_of_ne hne]
      exact ih hlt (Nat.le_of_succ_le hm₂)
    · have heq : m₁ = k + 1 := by omega
      subst heq
      rfl

private theorem causalCenter3State_congr {A : ℕ} {s₁ s₂ : Fin 3 → Fin A → Bool} (M : ℕ)
    {m : ℕ} (hm : m ≤ A)
    (hs : ∀ (i : Fin 3) (r : Fin A), r.1 < m → s₁ i r = s₂ i r) :
    (∀ r : Fin A, r.1 < m → (causalCenter3State s₁ M m hm).1 r =
      (causalCenter3State s₂ M m hm).1 r) ∧
    (causalCenter3State s₁ M m hm).2 = (causalCenter3State s₂ M m hm).2 := by
  induction m with
  | zero =>
    exact ⟨fun r hr ↦ by omega, rfl⟩
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hm) fun i r hr ↦ hs i r (Nat.lt_succ_of_lt hr)
    have h2 : (causalCenter3State s₁ M k (Nat.le_of_succ_le hm)).2 =
        (causalCenter3State s₂ M k (Nat.le_of_succ_le hm)).2 := hprev.2
    have hd : (causalCenter3State s₁ M k (Nat.le_of_succ_le hm)).2.1 =
        (causalCenter3State s₂ M k (Nat.le_of_succ_le hm)).2.1 := congrArg Prod.fst h2
    have hsw : (causalCenter3State s₁ M k (Nat.le_of_succ_le hm)).2.2 =
        (causalCenter3State s₂ M k (Nat.le_of_succ_le hm)).2.2 := congrArg Prod.snd h2
    have hsk : ∀ i : Fin 3, s₁ i ⟨k, hm⟩ = s₂ i ⟨k, hm⟩ := fun i ↦ hs i ⟨k, hm⟩ (Nat.lt_succ_self k)
    have hb : (match (causalCenter3State s₁ M k (Nat.le_of_succ_le hm)).2.2 with
          | some j₀ => s₁ j₀ ⟨k, hm⟩
          | none => maj3 (s₁ 0 ⟨k, hm⟩) (s₁ 1 ⟨k, hm⟩) (s₁ 2 ⟨k, hm⟩)) =
        (match (causalCenter3State s₂ M k (Nat.le_of_succ_le hm)).2.2 with
          | some j₀ => s₂ j₀ ⟨k, hm⟩
          | none => maj3 (s₂ 0 ⟨k, hm⟩) (s₂ 1 ⟨k, hm⟩) (s₂ 2 ⟨k, hm⟩)) := by
      rw [hsw]
      cases (causalCenter3State s₂ M k (Nat.le_of_succ_le hm)).2.2
      · rw [hsk 0, hsk 1, hsk 2]
      · rename_i j₀; exact hsk j₀
    refine ⟨?_, ?_⟩
    · intro r hr
      by_cases hrk : r.1 < k
      · have hne : r ≠ ⟨k, hm⟩ := fun h ↦ by have : r.1 = k := congrArg Fin.val h; omega
        simp only [causalCenter3State, Function.update_of_ne hne]
        exact hprev.1 r hrk
      · have hreq : r = ⟨k, hm⟩ := Fin.ext (by dsimp only; omega)
        subst hreq
        simp only [causalCenter3State, Function.update_self]
        exact hb
    · dsimp only [causalCenter3State]
      have hd' : (fun i ↦ (causalCenter3State s₁ M k (Nat.le_of_succ_le hm)).2.1 i +
            if s₁ i ⟨k, hm⟩ ≠ (match (causalCenter3State s₁ M k (Nat.le_of_succ_le hm)).2.2 with
              | some j₀ => s₁ j₀ ⟨k, hm⟩
              | none => maj3 (s₁ 0 ⟨k, hm⟩) (s₁ 1 ⟨k, hm⟩) (s₁ 2 ⟨k, hm⟩)) then 1 else 0) =
          (fun i ↦ (causalCenter3State s₂ M k (Nat.le_of_succ_le hm)).2.1 i +
            if s₂ i ⟨k, hm⟩ ≠ (match (causalCenter3State s₂ M k (Nat.le_of_succ_le hm)).2.2 with
              | some j₀ => s₂ j₀ ⟨k, hm⟩
              | none => maj3 (s₂ 0 ⟨k, hm⟩) (s₂ 1 ⟨k, hm⟩) (s₂ 2 ⟨k, hm⟩)) then 1 else 0) := by
        funext i
        rw [hd, hsk i, hb]
      refine Prod.ext hd' ?_
      rw [hsw]
      cases (causalCenter3State s₂ M k (Nat.le_of_succ_le hm)).2.2
      · simp only [hd, hsk 0, hsk 1, hsk 2]
      · rfl

/-- `causalCenter3` is causal: coordinate `t` depends only on input coordinates `r ≤ t`. -/
theorem causalCenter3_causal {A : ℕ} {s₁ s₂ : Fin 3 → Fin A → Bool} (M : ℕ) {t : Fin A}
    (hs : ∀ (i : Fin 3) (r : Fin A), r.1 ≤ t.1 → s₁ i r = s₂ i r) :
    causalCenter3 s₁ M t = causalCenter3 s₂ M t := by
  rw [causalCenter3, causalCenter3,
    causalCenter3State_z_eq_of_le s₁ M t.2 le_rfl t (Nat.lt_succ_self t.1),
    causalCenter3State_z_eq_of_le s₂ M t.2 le_rfl t (Nat.lt_succ_self t.1)]
  exact (causalCenter3State_congr M t.2 fun i r hr ↦ hs i r (Nat.le_of_lt_succ hr)).1 t
    (Nat.lt_succ_self t.1)

/-- Invariant satisfied by `causalCenter3State` at every step `m ≤ A` when `1 ≤ M`. -/
private theorem causalCenter3State_inv {A : ℕ} (s : Fin 3 → Fin A → Bool) {M : ℕ} (hM : 1 ≤ M) :
    ∀ (m : ℕ) (hm : m ≤ A),
      let st := causalCenter3State s M m hm
      (∀ i : Fin 3, st.2.1 i = #{r : Fin A | r.1 < m ∧ s i r ≠ st.1 r}) ∧
      (match st.2.2 with
       | none =>
         (∀ i : Fin 3, st.2.1 i < M) ∧
         (∀ i j : Fin 3, i ≠ j → st.2.1 i + st.2.1 j = #{r : Fin A | r.1 < m ∧ s i r ≠ s j r})
       | some j₀ =>
         st.2.1 j₀ = M ∧
         (∀ i : Fin 3, i ≠ j₀ → st.2.1 i + M = #{r : Fin A | r.1 < m ∧ s i r ≠ s j₀ r})) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun i ↦ ?_, fun _ ↦ hM, fun i j _ ↦ ?_⟩
    · refine Eq.symm (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_))
      intro r _ h; omega
    · refine Eq.symm (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_))
      intro r _ h; omega
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    set st := causalCenter3State s M k (Nat.le_of_succ_le hk)
    set z := st.1
    set d := st.2.1
    set sw := st.2.2
    let t : Fin A := ⟨k, hk⟩
    let b : Bool := match sw with
      | some j₀ => s j₀ t
      | none => maj3 (s 0 t) (s 1 t) (s 2 t)
    let z' := Function.update z t b
    let d' : Fin 3 → ℕ := fun i ↦ d i + if s i t ≠ b then 1 else 0
    have hd_step : ∀ i : Fin 3, d' i = #{r : Fin A | r.1 < k + 1 ∧ s i r ≠ z' r} := by
      intro i
      have hdisj : Disjoint
          (univ.filter fun r : Fin A ↦ r.1 < k ∧ s i r ≠ z' r)
          (univ.filter fun r : Fin A ↦ r.1 = k ∧ s i r ≠ z' r) := by
        rw [Finset.disjoint_filter]; intro r _ ha hb; omega
      have hunion :
          (univ.filter fun r : Fin A ↦ r.1 < k + 1 ∧ s i r ≠ z' r) =
          (univ.filter fun r : Fin A ↦ r.1 < k ∧ s i r ≠ z' r) ∪
          (univ.filter fun r : Fin A ↦ r.1 = k ∧ s i r ≠ z' r) := by
        ext r; simp only [mem_filter, mem_univ, true_and, mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hrk : r.1 < k
          · exact Or.inl ⟨hrk, h2⟩
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hleft : #{r : Fin A | r.1 < k ∧ s i r ≠ z' r} = d i := by
        dsimp only [d]
        rw [hprev.1 i]
        congr 1; ext r; simp only [mem_filter, mem_univ, true_and]
        by_cases hrk : r.1 < k
        · have hne : r ≠ t := fun h ↦ by have : r.1 = k := congrArg Fin.val h; omega
          simp only [hrk, true_and, z', z, Function.update_of_ne hne]
        · simp [hrk]
      have hright : #{r : Fin A | r.1 = k ∧ s i r ≠ z' r} = if s i t ≠ b then 1 else 0 := by
        have hzt : z' t = b := Function.update_self t b z
        split_ifs with hc
        · have hsing : (univ.filter fun r : Fin A ↦ r.1 = k ∧ s i r ≠ z' r) = {t} := by
            ext r; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · intro ⟨h1, _⟩; exact Fin.ext h1
            · rintro rfl; exact ⟨rfl, by rw [hzt]; exact hc⟩
          rw [hsing, Finset.card_singleton]
        · have hemp : (univ.filter fun r : Fin A ↦ r.1 = k ∧ s i r ≠ z' r) = ∅ := by
            ext r; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            rintro ⟨h1, h2⟩
            have hreq : r = t := Fin.ext h1
            subst hreq
            rw [hzt] at h2
            exact hc h2
          rw [hemp, Finset.card_empty]
      rw [hleft, hright]
    have hpair_step : ∀ i j : Fin 3,
        #{r : Fin A | r.1 < k + 1 ∧ s i r ≠ s j r} =
          #{r : Fin A | r.1 < k ∧ s i r ≠ s j r} + if s i t ≠ s j t then 1 else 0 := by
      intro i j
      have hdisj : Disjoint
          (univ.filter fun r : Fin A ↦ r.1 < k ∧ s i r ≠ s j r)
          (univ.filter fun r : Fin A ↦ r.1 = k ∧ s i r ≠ s j r) := by
        rw [Finset.disjoint_filter]; intro r _ ha hb; omega
      have hunion :
          (univ.filter fun r : Fin A ↦ r.1 < k + 1 ∧ s i r ≠ s j r) =
          (univ.filter fun r : Fin A ↦ r.1 < k ∧ s i r ≠ s j r) ∪
          (univ.filter fun r : Fin A ↦ r.1 = k ∧ s i r ≠ s j r) := by
        ext r; simp only [mem_filter, mem_univ, true_and, mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hrk : r.1 < k
          · exact Or.inl ⟨hrk, h2⟩
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      split_ifs with hc
      · have hsing : (univ.filter fun r : Fin A ↦ r.1 = k ∧ s i r ≠ s j r) = {t} := by
          ext r; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro ⟨h1, _⟩; exact Fin.ext h1
          · rintro rfl; exact ⟨rfl, hc⟩
        rw [hsing, Finset.card_singleton]
      · have hemp : (univ.filter fun r : Fin A ↦ r.1 = k ∧ s i r ≠ s j r) = ∅ := by
          ext r; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨h1, h2⟩
          have hreq : r = t := Fin.ext h1
          subst hreq
          exact hc h2
        rw [hemp, Finset.card_empty]
    refine ⟨hd_step, ?_⟩
    change match (match sw with
      | some j₀ => some j₀
      | none => if M ≤ d' 0 then some 0 else if M ≤ d' 1 then some 1
          else if M ≤ d' 2 then some 2 else none) with
      | none => (∀ i : Fin 3, d' i < M) ∧
          (∀ i j : Fin 3, i ≠ j → d' i + d' j = #{r : Fin A | r.1 < k + 1 ∧ s i r ≠ s j r})
      | some j₀ => d' j₀ = M ∧
          (∀ i : Fin 3, i ≠ j₀ → d' i + M = #{r : Fin A | r.1 < k + 1 ∧ s i r ≠ s j₀ r})
    have hmode : match sw with
      | none => (∀ i : Fin 3, d i < M) ∧
          (∀ i j : Fin 3, i ≠ j → d i + d j = #{r : Fin A | r.1 < k ∧ s i r ≠ s j r})
      | some j₀ => d j₀ = M ∧
          (∀ i : Fin 3, i ≠ j₀ → d i + M = #{r : Fin A | r.1 < k ∧ s i r ≠ s j₀ r}) := hprev.2
    cases hsw_eq : sw with
    | some j₀ =>
      rw [hsw_eq] at hmode
      rcases hmode with ⟨hdj₀, hpair⟩
      have hb_eq : b = s j₀ t := by simp only [b, hsw_eq]
      refine ⟨?_, ?_⟩
      · simp only [d', hb_eq, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
        exact hdj₀
      · intro i hi
        rw [hpair_step i j₀, ← hpair i hi]
        simp only [d', hb_eq]
        omega
    | none =>
      rw [hsw_eq] at hmode
      rcases hmode with ⟨hltM, hpair⟩
      have hb_eq : b = maj3 (s 0 t) (s 1 t) (s 2 t) := by simp only [b, hsw_eq]
      have hpair' : ∀ i j : Fin 3, i ≠ j →
          d' i + d' j = #{r : Fin A | r.1 < k + 1 ∧ s i r ≠ s j r} := by
        intro i j hij
        rw [hpair_step i j, ← hpair i j hij]
        have hmaj := maj3_fin3_ne_add_ne (fun idx ↦ s idx t) hij
        dsimp only [d']
        rw [hb_eq]
        omega
      have hleM : ∀ i : Fin 3, d' i ≤ M := by
        intro i
        have h1 : d i < M := hltM i
        dsimp only [d']; split_ifs <;> omega
      by_cases h0 : M ≤ d' 0
      · simp only [h0, ↓reduceIte]
        have hd0 : d' 0 = M := le_antisymm (hleM 0) h0
        refine ⟨hd0, fun i hi ↦ ?_⟩
        rw [← hd0]
        exact hpair' i 0 hi
      · by_cases h1 : M ≤ d' 1
        · simp only [h0, h1, ↓reduceIte]
          have hd1 : d' 1 = M := le_antisymm (hleM 1) h1
          refine ⟨hd1, fun i hi ↦ ?_⟩
          rw [← hd1]
          exact hpair' i 1 hi
        · by_cases h2 : M ≤ d' 2
          · simp only [h0, h1, h2, ↓reduceIte]
            have hd2 : d' 2 = M := le_antisymm (hleM 2) h2
            refine ⟨hd2, fun i hi ↦ ?_⟩
            rw [← hd2]
            exact hpair' i 2 hi
          · simp only [h0, h1, h2, ↓reduceIte]
            refine ⟨fun i ↦ ?_, hpair'⟩
            fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- Claim `claim:14` (`arXiv:2305.04376`, main.tex:512): if three binary strings of length `A`
have pairwise diameter at most `(1 / 2 + ε) * A` (with `0 ≤ ε`), then `causalCenter3` with
threshold `⌈(1 / 4 + ε / 2) * A⌉₊` lies within Hamming distance `(1 / 4 + ε / 2) * A + 1` of
each of the three strings. -/
theorem claim14_max_dist_le {A : ℕ} (s : Fin 3 → Fin A → Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiam : (diam3 (s 0) (s 1) (s 2) : ℝ) ≤ (1 / 2 + ε) * A) :
    ∀ i : Fin 3,
      (hammingDist (s i) (causalCenter3 s ⌈(1 / 4 + ε / 2) * A⌉₊) : ℝ) ≤
        (1 / 4 + ε / 2) * A + 1 := by
  by_cases hA0 : A = 0
  · subst hA0
    intro i
    have h0 : hammingDist (s i) (causalCenter3 s ⌈(1 / 4 + ε / 2) * (0 : ℕ)⌉₊) = 0 := by
      simp [hammingDist]
    rw [h0, Nat.cast_zero]
    norm_num
  · set M := ⌈(1 / 4 + ε / 2) * A⌉₊
    have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr (by omega)
    have hMpos : 1 ≤ M := Nat.ceil_pos.mpr (by nlinarith)
    have hM_ge : (1 / 4 + ε / 2) * A ≤ (M : ℝ) := Nat.le_ceil _
    have hM_lt : (M : ℝ) < (1 / 4 + ε / 2) * A + 1 := Nat.ceil_lt_add_one (by nlinarith)
    have hinv := causalCenter3State_inv s hMpos A le_rfl
    have hdist_eq : ∀ i : Fin 3,
        hammingDist (s i) (causalCenter3 s M) = (causalCenter3State s M A le_rfl).2.1 i := by
      intro i
      rw [hinv.1 i, causalCenter3, hammingDist]
      congr 1; ext r; simp
    have hpair_le : ∀ i j : Fin 3, (hammingDist (s i) (s j) : ℝ) ≤ (1 / 2 + ε) * A := by
      intro i j
      have h12 : (hammingDist (s 0) (s 1) : ℝ) ≤ (1 / 2 + ε) * A :=
        (Nat.cast_le.mpr (hammingDist_le_diam3_12 (s 0) (s 1) (s 2))).trans hdiam
      have h23 : (hammingDist (s 1) (s 2) : ℝ) ≤ (1 / 2 + ε) * A :=
        (Nat.cast_le.mpr (hammingDist_le_diam3_23 (s 0) (s 1) (s 2))).trans hdiam
      have h31 : (hammingDist (s 2) (s 0) : ℝ) ≤ (1 / 2 + ε) * A :=
        (Nat.cast_le.mpr (hammingDist_le_diam3_31 (s 0) (s 1) (s 2))).trans hdiam
      fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] at *
      · simp only [hammingDist_self, Nat.cast_zero]; nlinarith
      · exact h12
      · rw [hammingDist_comm]; exact h31
      · rw [hammingDist_comm]; exact h12
      · simp only [hammingDist_self, Nat.cast_zero]; nlinarith
      · exact h23
      · exact h31
      · rw [hammingDist_comm]; exact h23
      · simp only [hammingDist_self, Nat.cast_zero]; nlinarith
    intro i
    rw [hdist_eq i]
    have hmode := hinv.2
    cases hsw : (causalCenter3State s M A le_rfl).2.2 with
    | none =>
      rw [hsw] at hmode
      have hlt : (causalCenter3State s M A le_rfl).2.1 i < M := hmode.1 i
      have hle : ((causalCenter3State s M A le_rfl).2.1 i : ℝ) ≤ (M : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_lt hlt)
      linarith
    | some j₀ =>
      rw [hsw] at hmode
      by_cases hij : i = j₀
      · subst hij
        rw [hmode.1]
        linarith
      · have heq := hmode.2 i hij
        have hhd : #{r : Fin A | r.1 < A ∧ s i r ≠ s j₀ r} = hammingDist (s i) (s j₀) := by
          rw [hammingDist]; congr 1; ext r; simp
        rw [hhd] at heq
        have heqR : ((causalCenter3State s M A le_rfl).2.1 i : ℝ) + (M : ℝ) =
            (hammingDist (s i) (s j₀) : ℝ) := by exact_mod_cast heq
        have hle := hpair_le i j₀
        linarith

/-! ### Lemma `lem:14-12` (repaired): Section-1 triple confusion attack -/

/-- `6 * K.choose 3 ≤ K ^ 3` for every `K : ℕ`. -/
private theorem six_mul_choose_three_le (K : ℕ) : 6 * K.choose 3 ≤ K ^ 3 := by
  have h1 : K.choose 3 * 6 = K * (K - 1) * (K - 2) := by
    have hdesc : K.descFactorial 3 = K * (K - 1) * (K - 2) := by
      rcases K with _ | _ | _ | k
      · decide
      · decide
      · decide
      · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
        have h1 : k + 3 - 1 = k + 2 := by omega
        have h2 : k + 3 - 2 = k + 1 := by omega
        rw [h1, h2]
        ring
    have hfact : Nat.factorial 3 = 6 := by decide
    rw [Nat.choose_eq_descFactorial_div_factorial, hfact, ← hdesc]
    exact Nat.div_mul_cancel (by rw [← hfact]; exact Nat.factorial_dvd_descFactorial K 3)
  have hle1 : K - 1 ≤ K := Nat.sub_le K 1
  have hle2 : K - 2 ≤ K := Nat.sub_le K 2
  have hprod : K * (K - 1) * (K - 2) ≤ K * K * K :=
    Nat.mul_le_mul (Nat.mul_le_mul_left K hle1) hle2
  have hpow : K * K * K = K ^ 3 := by ring
  omega

/-- Lemma `lem:14-12` (`arXiv:2305.04376`, main.tex:489 — repaired with `2 / ε^2 ≤ |X|`,
and sharper length threshold `3 * log(1 / ε) / (2 * ε^3) < A + B`): for `0 < ε ≤ 1 / 10`,
there exist three distinct inputs `x₁, x₂, x₃` and a transcript `T` such that
`OnlineAdversary.ofTarget T` corrupts at most `(1 / 4 + 3 * ε / 2) * A + (1 / 2 + ε) * B + 1`
bits for all three inputs. -/
theorem exists_attack_quarter_half {X : Type*} [Fintype X] {n : ℕ}
    (P : InteractiveProtocol X n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hK : 2 / ε ^ 2 ≤ (Fintype.card X : ℝ))
    (hn : 3 * Real.log (1 / ε) / (2 * ε ^ 3) < (n : ℝ)) :
    ∃ x₁ x₂ x₃ : X, x₁ ≠ x₂ ∧ x₂ ≠ x₃ ∧ x₁ ≠ x₃ ∧
      ∃ T : Fin n → Bool,
        ∀ y : X, (y = x₁ ∨ y = x₂ ∨ y = x₃) →
          (corruptions P (OnlineAdversary.ofTarget T) y : ℝ) ≤
            (1 / 4 + 3 * ε / 2) * aliceCount P.speaker + (1 / 2 + ε) * bobCount P.speaker + 1 := by
  classical
  set A := aliceCount P.speaker
  set B := bobCount P.speaker
  have hAB : A + B = n := aliceCount_add_bobCount P.speaker
  have hABR : (A : ℝ) + (B : ℝ) = (n : ℝ) := by exact_mod_cast hAB
  set M := ⌈(1 / 4 + ε / 2) * A⌉₊
  by_cases hBsmall : (B : ℝ) ≤ ε * (n : ℝ)
  · -- Case 1: `B ≤ ε * (A + B)`. Fix `b₀ = 0` and take any close triple from `cor:shearer`.
    let b₀ : Fin B → Bool := fun _ ↦ false
    let s : X → Fin A → Bool := fun x ↦ aliceString P x b₀
    have htri := card_close_triples_ge s hε0 hε1 hK
    have hKpos : (0 : ℝ) < (Fintype.card X : ℝ) := lt_of_lt_of_le (by positivity) hK
    have hpos : (0 : ℝ) < (((closeGraph s ε).cliqueFinset 3).card : ℝ) :=
      lt_of_lt_of_le (by positivity) htri
    have hne : ((closeGraph s ε).cliqueFinset 3).Nonempty :=
      Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    obtain ⟨t, ht⟩ := hne
    rw [SimpleGraph.mem_cliqueFinset_iff] at ht
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, ht_eq⟩ := Finset.card_eq_three.mp ht.2
    have hdiam : (diam3 (s x₁) (s x₂) (s x₃) : ℝ) ≤ (1 / 2 + ε) * A := by
      rw [diam3_cast_le_iff]
      have hx1 : x₁ ∈ t := by rw [ht_eq]; simp
      have hx2 : x₂ ∈ t := by rw [ht_eq]; simp
      have hx3 : x₃ ∈ t := by rw [ht_eq]; simp
      exact ⟨((closeGraph_adj s ε).mp (ht.1 hx1 hx2 h12)).2,
        ((closeGraph_adj s ε).mp (ht.1 hx2 hx3 h23)).2,
        ((closeGraph_adj s ε).mp (ht.1 hx3 hx1 h13.symm)).2⟩
    let a := causalCenter3 ![s x₁, s x₂, s x₃] M
    let T := combineTranscript P.speaker a b₀
    have hclaim := claim14_max_dist_le ![s x₁, s x₂, s x₃] (le_of_lt hε0) hdiam
    refine ⟨x₁, x₂, x₃, h12, h23, h13, T, fun y hy ↦ ?_⟩
    rw [corruptions_ofTarget_combineTranscript P a b₀ y, Nat.cast_add]
    have hbob_le : (hammingDist b₀ (bobString P a) : ℝ) ≤ (B : ℝ) := by
      have h1 : hammingDist b₀ (bobString P a) ≤ Fintype.card (Fin B) := hammingDist_le_card_fintype
      rw [Fintype.card_fin] at h1
      exact Nat.cast_le.mpr h1
    have halice_le : (hammingDist (aliceString P y b₀) a : ℝ) ≤ (1 / 4 + ε / 2) * A + 1 := by
      rcases hy with rfl | rfl | rfl
      · simpa only [s, a, M, A, Matrix.cons_val_zero] using hclaim 0
      · simpa only [s, a, M, A, Matrix.cons_val_one, Matrix.cons_val_zero] using hclaim 1
      · simpa only [s, a, M, A, Matrix.cons_val] using hclaim 2
    have hB_nonneg : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    nlinarith
  · -- Case 2: `B > ε * (A + B)`. Average over `b : Fin B → Bool` and use Hoeffding concentration.
    push Not at hBsmall
    set K := Fintype.card X
    have hK_ge3 : 3 ≤ K := by
      have h200 : (200 : ℝ) ≤ (K : ℝ) := by
        have : (200 : ℝ) ≤ 2 / ε ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hε0)]
          nlinarith
        linarith
      have : (3 : ℝ) ≤ (K : ℝ) := by linarith
      exact_mod_cast this
    let G : (Fin B → Bool) → SimpleGraph X := fun b ↦ closeGraph (fun x ↦ aliceString P x b) ε
    have hsum_ge :
        (2 : ℝ) ^ B * (ε ^ 3 * (K : ℝ) ^ 3 / 6) ≤
          ∑ b : Fin B → Bool, (((G b).cliqueFinset 3).card : ℝ) := by
      have hpt : ∀ b : Fin B → Bool,
          ε ^ 3 * (K : ℝ) ^ 3 / 6 ≤ (((G b).cliqueFinset 3).card : ℝ) :=
        fun b ↦ card_close_triples_ge (fun x ↦ aliceString P x b) hε0 hε1 hK
      calc
        (2 : ℝ) ^ B * (ε ^ 3 * (K : ℝ) ^ 3 / 6)
            = ∑ _b : Fin B → Bool, (ε ^ 3 * (K : ℝ) ^ 3 / 6) := by
              rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ∑ b : Fin B → Bool, (((G b).cliqueFinset 3).card : ℝ) :=
              Finset.sum_le_sum fun b _ ↦ hpt b
    have hdouble :
        (∑ b : Fin B → Bool, (((G b).cliqueFinset 3).card : ℝ)) =
          ∑ t ∈ (univ : Finset X).powersetCard 3,
            (#{b : Fin B → Bool | t ∈ (G b).cliqueFinset 3} : ℝ) := by
      have hnat : (∑ b : Fin B → Bool, ((G b).cliqueFinset 3).card) =
          ∑ t ∈ (univ : Finset X).powersetCard 3,
            #{b : Fin B → Bool | t ∈ (G b).cliqueFinset 3} := by
        calc
          (∑ b : Fin B → Bool, ((G b).cliqueFinset 3).card)
              = ∑ b : Fin B → Bool,
                  ∑ t ∈ (univ : Finset X).powersetCard 3,
                    if t ∈ (G b).cliqueFinset 3 then 1 else 0 := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [← Finset.card_filter]
                congr 1; ext t
                simp only [mem_filter, mem_powersetCard, subset_univ, true_and,
                  SimpleGraph.mem_cliqueFinset_iff]
                exact ⟨fun h ↦ ⟨h.2, h⟩, fun h ↦ h.2⟩
          _ = ∑ t ∈ (univ : Finset X).powersetCard 3,
                ∑ b : Fin B → Bool, if t ∈ (G b).cliqueFinset 3 then 1 else 0 := Finset.sum_comm
          _ = ∑ t ∈ (univ : Finset X).powersetCard 3,
                #{b : Fin B → Bool | t ∈ (G b).cliqueFinset 3} := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [← Finset.card_filter]
      exact_mod_cast hnat
    have hcard_p3 : ((univ : Finset X).powersetCard 3).card = K.choose 3 := by
      rw [Finset.card_powersetCard, card_univ]
    have hp3_ne : ((univ : Finset X).powersetCard 3).Nonempty := by
      rw [← Finset.card_pos, hcard_p3]
      exact Nat.choose_pos hK_ge3
    have hex_t : ∃ t ∈ (univ : Finset X).powersetCard 3,
        ε ^ 3 * (2 : ℝ) ^ B ≤ (#{b : Fin B → Bool | t ∈ (G b).cliqueFinset 3} : ℝ) := by
      by_contra hno
      push Not at hno
      have hlt := Finset.sum_lt_sum_of_nonempty hp3_ne hno
      rw [Finset.sum_const, nsmul_eq_mul, hcard_p3] at hlt
      have hch : (K.choose 3 : ℝ) ≤ (K : ℝ) ^ 3 / 6 := by
        have hnat := six_mul_choose_three_le K
        have hR : (6 : ℝ) * (K.choose 3 : ℝ) ≤ (K : ℝ) ^ 3 := by exact_mod_cast hnat
        linarith
      have hbound : (K.choose 3 : ℝ) * (ε ^ 3 * (2 : ℝ) ^ B) ≤
          (2 : ℝ) ^ B * (ε ^ 3 * (K : ℝ) ^ 3 / 6) := by
        have hpos2 : (0 : ℝ) ≤ ε ^ 3 * (2 : ℝ) ^ B := by positivity
        nlinarith
      linarith
    obtain ⟨t, ht_p3, ht_cnt⟩ := hex_t
    rw [Finset.mem_powersetCard] at ht_p3
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, ht_eq⟩ := Finset.card_eq_three.mp ht_p3.2
    let aFn : (Fin B → Bool) → Fin A → Bool :=
      fun b ↦ causalCenter3 ![aliceString P x₁ b, aliceString P x₂ b, aliceString P x₃ b] M
    let β : (Fin B → Bool) → Fin B → Bool := fun b ↦ bobString P (aFn b)
    have haFn_causal : ∀ (b₁ b₂ : Fin B → Bool) (i : Fin A),
        (∀ j : Fin B, (bobRound P.speaker j).1 < (aliceRound P.speaker i).1 → b₁ j = b₂ j) →
        aFn b₁ i = aFn b₂ i := by
      intro b₁ b₂ i hb
      refine causalCenter3_causal M fun idx r hr ↦ ?_
      have hr_round : (aliceRound P.speaker r).1 ≤ (aliceRound P.speaker i).1 := by
        have hle := (aliceRound_strictMono P.speaker).monotone (show r ≤ i from hr)
        exact hle
      fin_cases idx <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · exact aliceString_causal P x₁ fun j hj ↦ hb j (lt_of_lt_of_le hj hr_round)
      · exact aliceString_causal P x₂ fun j hj ↦ hb j (lt_of_lt_of_le hj hr_round)
      · exact aliceString_causal P x₃ fun j hj ↦ hb j (lt_of_lt_of_le hj hr_round)
    have hβ_causal := bobString_causal P aFn haFn_causal
    have hhoeff := card_causal_hammingDist_gt_le_exp β hβ_causal (le_of_lt hε0)
    have hexp_lt : Real.exp (-2 * (B : ℝ) * ε ^ 2) < ε ^ 3 := by
      have hB_gt : 3 * Real.log (1 / ε) / (2 * ε ^ 2) < (B : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hn hε0
        have h1 : ε * (3 * Real.log (1 / ε) / (2 * ε ^ 3)) =
            3 * Real.log (1 / ε) / (2 * ε ^ 2) := by field_simp
        linarith
      have harg : -2 * (B : ℝ) * ε ^ 2 < Real.log (ε ^ 3) := by
        have hmul : 3 * Real.log (1 / ε) < 2 * (B : ℝ) * ε ^ 2 := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε ^ 2)).mp hB_gt
          linarith
        have hlog1 : Real.log (1 / ε) = -Real.log ε := by
          rw [one_div, Real.log_inv]
        have hlog3 : Real.log (ε ^ 3) = 3 * Real.log ε := by
          rw [Real.log_pow]; norm_num
        linarith
      calc
        Real.exp (-2 * (B : ℝ) * ε ^ 2) < Real.exp (Real.log (ε ^ 3)) := Real.exp_lt_exp.mpr harg
        _ = ε ^ 3 := Real.exp_log (pow_pos hε0 3)
    have hbad_lt_good :
        #{b : Fin B → Bool | ((1 / 2 + ε) * B : ℝ) < (hammingDist b (β b) : ℝ)} <
          #{b : Fin B → Bool | t ∈ (G b).cliqueFinset 3} := by
      have hR : (#{b : Fin B → Bool | ((1 / 2 + ε) * B : ℝ) < (hammingDist b (β b) : ℝ)} : ℝ) <
          (#{b : Fin B → Bool | t ∈ (G b).cliqueFinset 3} : ℝ) := by
        have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
        have h1 : Real.exp (-2 * (B : ℝ) * ε ^ 2) * (2 : ℝ) ^ B < ε ^ 3 * (2 : ℝ) ^ B :=
          mul_lt_mul_of_pos_right hexp_lt h2B
        linarith
      exact_mod_cast hR
    have hex_good_b : ∃ b : Fin B → Bool,
        t ∈ (G b).cliqueFinset 3 ∧ (hammingDist b (β b) : ℝ) ≤ (1 / 2 + ε) * B := by
      by_contra hno
      push Not at hno
      have hsub : (univ.filter fun b : Fin B → Bool ↦ t ∈ (G b).cliqueFinset 3) ⊆
          (univ.filter fun b : Fin B → Bool ↦
            ((1 / 2 + ε) * B : ℝ) < (hammingDist b (β b) : ℝ)) := by
        intro b hb
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨Finset.mem_univ _, hno b hb.2⟩
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨b, hb_tri, hb_dist⟩ := hex_good_b
    rw [SimpleGraph.mem_cliqueFinset_iff] at hb_tri
    have hdiam : (diam3 (aliceString P x₁ b) (aliceString P x₂ b) (aliceString P x₃ b) : ℝ) ≤
        (1 / 2 + ε) * A := by
      rw [diam3_cast_le_iff]
      have hx1 : x₁ ∈ t := by rw [ht_eq]; simp
      have hx2 : x₂ ∈ t := by rw [ht_eq]; simp
      have hx3 : x₃ ∈ t := by rw [ht_eq]; simp
      exact ⟨((closeGraph_adj _ ε).mp (hb_tri.1 hx1 hx2 h12)).2,
        ((closeGraph_adj _ ε).mp (hb_tri.1 hx2 hx3 h23)).2,
        ((closeGraph_adj _ ε).mp (hb_tri.1 hx3 hx1 h13.symm)).2⟩
    have hclaim := claim14_max_dist_le
      ![aliceString P x₁ b, aliceString P x₂ b, aliceString P x₃ b] (le_of_lt hε0) hdiam
    let T := combineTranscript P.speaker (aFn b) b
    refine ⟨x₁, x₂, x₃, h12, h23, h13, T, fun y hy ↦ ?_⟩
    rw [corruptions_ofTarget_combineTranscript P (aFn b) b y, Nat.cast_add]
    have halice_le : (hammingDist (aliceString P y b) (aFn b) : ℝ) ≤ (1 / 4 + ε / 2) * A + 1 := by
      rcases hy with rfl | rfl | rfl
      · simpa only [aFn, M, A, Matrix.cons_val_zero] using hclaim 0
      · simpa only [aFn, M, A, Matrix.cons_val_one, Matrix.cons_val_zero] using hclaim 1
      · simpa only [aFn, M, A, Matrix.cons_val] using hclaim 2
    have hA_nonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    have hB_dist' : (hammingDist b (bobString P (aFn b)) : ℝ) ≤ (1 / 2 + ε) * B := hb_dist
    nlinarith

/-! ### Lemma `lem:attack2`: Combining Section 1 (`lem:14-12`) and Section 2 (`lem:13`) -/

/-- Elementary lower bound `2 ≤ Real.log 10` (from `e^2 < 10`, using `e < 3`). -/
private theorem two_le_log_ten : (2 : ℝ) ≤ Real.log 10 := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 < 10 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  rw [← Real.log_exp 2]
  exact le_of_lt (Real.log_lt_log (Real.exp_pos 2) h2)

/-- Elementary inequality `x ≤ 2 ^ x` for natural `x` (cast to `ℝ`). -/
private theorem nat_le_two_pow_real (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  have hnat : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
  exact_mod_cast hnat

/-- Lemma `lem:attack2` (`arXiv:2305.04376`, main.tex:593): for `0 < ε < 1 / 10`,
`k ≥ 141 * log(1 / ε) / (21 * ε^3)`, and any protocol with `k ≤ A₁ + A₂` split at
`n₁ = 21 * n / 47`, Attack 2 succeeds with corrupting at most
`(1 / 4 + 3 * ε / 2) * A₁ + (1 / 2 + ε) * B₁ + (1 / 3) * A₂ + 2` bits. -/
theorem attack2_succeeds {k n : ℕ} (P : InteractiveProtocol (Fin k → Bool) n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hk : 141 * Real.log (1 / ε) / (21 * ε ^ 3) ≤ (k : ℝ))
    (hA : k ≤ aliceCount P.speaker) :
    let n₁ := 21 * n / 47
    let hsplit : n₁ ≤ n := by omega
    let A₁ := aliceCount (splitFirst P hsplit).speaker
    let B₁ := bobCount (splitFirst P hsplit).speaker
    let A₂ := aliceCount (splitSecond P hsplit (fun _ _ ↦ false) (fun _ ↦ false)).speaker
    AttackSucceedsWithBits P
      ((1 / 4 + 3 * ε / 2) * A₁ + (1 / 2 + ε) * B₁ + (1 / 3 : ℝ) * A₂ + 2) := by
  intro n₁ hsplit A₁ B₁ A₂
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (1 / ε) := by
    have h10 : (10 : ℝ) < 1 / ε := by
      rw [lt_div_iff₀ hε0]; linarith
    exact two_le_log_ten.trans (le_of_lt (Real.log_lt_log (by norm_num) h10))
  have hn_ge_k : k ≤ n := by
    have htot := aliceCount_add_bobCount P.speaker
    omega
  have hK_bound : 2 / ε ^ 2 ≤ (Fintype.card (Fin k → Bool) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have h1 : 2 / ε ^ 2 ≤ (k : ℝ) := by
      have h2 : 2 / ε ^ 2 ≤ 141 * Real.log (1 / ε) / (21 * ε ^ 3) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hε0) (by positivity)]
        have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
        have h141 : 42 * ε ≤ 141 * Real.log (1 / ε) := by nlinarith
        have hrew : 2 * (21 * ε ^ 3) = (42 * ε) * ε ^ 2 := by ring
        rw [hrew]
        nlinarith
      linarith
    exact h1.trans (nat_le_two_pow_real k)
  have hn₁_gt : 3 * Real.log (1 / ε) / (2 * ε ^ 3) < (n₁ : ℝ) := by
    have hfloor : (21 : ℝ) * n / 47 - 1 < (n₁ : ℝ) := by
      have hdiv : 21 * n < 47 * (n₁ + 1) := by
        dsimp only [n₁]; omega
      have hdivR : (21 : ℝ) * n < 47 * ((n₁ : ℝ) + 1) := by exact_mod_cast hdiv
      linarith
    have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge_k
    have h21k : 3 * Real.log (1 / ε) / ε ^ 3 ≤ (21 : ℝ) * n / 47 := by
      have h1 : (21 : ℝ) * (141 * Real.log (1 / ε) / (21 * ε ^ 3)) / 47 =
          3 * Real.log (1 / ε) / ε ^ 3 := by field_simp; ring
      nlinarith
    have hbig : (1 : ℝ) < 3 * Real.log (1 / ε) / (2 * ε ^ 3) := by
      rw [lt_div_iff₀ (by positivity)]
      have hε3 : ε ^ 3 < 1 / 1000 := by
        have h1 : ε ^ 2 < 1 / 100 := by nlinarith
        nlinarith
      nlinarith
    have hhalf : 3 * Real.log (1 / ε) / (2 * ε ^ 3) + 3 * Real.log (1 / ε) / (2 * ε ^ 3) =
        3 * Real.log (1 / ε) / ε ^ 3 := by ring
    linarith
  let P₁ := splitFirst P hsplit
  obtain ⟨x₁, x₂, x₃, h12, h23, h13, T₁, hT₁⟩ :=
    exists_attack_quarter_half P₁ hε0 (le_of_lt hε1) hK_bound hn₁_gt
  let P₂ := splitSecond P hsplit (fun _ ↦ T₁) T₁
  obtain ⟨y₁, y₂, hyne, hy₁, hy₂, T₂, hT₂₁, hT₂₂⟩ :=
    exists_attack_one_third P₂ h12 h23 h13
  have hA₂_eq : aliceCount P₂.speaker = A₂ := by
    rw [splitSecond_speaker_eq P hsplit (fun _ ↦ T₁) (fun _ _ ↦ false) T₁ (fun _ ↦ false)]
  rw [hA₂_eq] at hT₂₁ hT₂₂
  let adv := concatAdversary hsplit (OnlineAdversary.ofTarget T₁) (OnlineAdversary.ofTarget T₂)
  have hA_cond : ∀ y : Fin k → Bool, ∀ r : Fin n₁,
      (splitFirst P hsplit).speaker r = .bob →
      transcript (splitFirst P hsplit) (OnlineAdversary.ofTarget T₁) y r = T₁ r := by
    intro y r _
    rw [transcript_ofTarget]
  have hB_cond : ∀ y : Fin k → Bool, ∀ r : Fin n₁,
      (splitFirst P hsplit).speaker r = .alice →
      transcript (splitFirst P hsplit) (OnlineAdversary.ofTarget T₁) y r = T₁ r := by
    intro y r _
    rw [transcript_ofTarget]
  rw [attackSucceedsWithBits_iff]
  refine ⟨y₁, y₂, hyne, adv, adv, ?_, ?_, ?_⟩
  · rw [corruptions_concatAdversary P hsplit (fun _ ↦ T₁) T₁
      (OnlineAdversary.ofTarget T₁) (OnlineAdversary.ofTarget T₂) y₁ (hA_cond y₁) (hB_cond y₁),
      Nat.cast_add]
    have h1 := hT₁ y₁ hy₁
    linarith
  · rw [corruptions_concatAdversary P hsplit (fun _ ↦ T₁) T₁
      (OnlineAdversary.ofTarget T₁) (OnlineAdversary.ofTarget T₂) y₂ (hA_cond y₂) (hB_cond y₂),
      Nat.cast_add]
    have h2 := hT₁ y₂ hy₂
    linarith
  · exact bobView_concatAdversary_eq P hsplit (fun _ ↦ T₁) T₁
      (hA_cond y₁) (hB_cond y₁) (hA_cond y₂) (hB_cond y₂)
      (bobView_ofTarget_eq_of_alice_eq P₁ y₁ y₂ fun _ _ ↦ rfl)
      (bobView_ofTarget_eq_of_alice_eq P₂ y₁ y₂ fun _ _ ↦ rfl)

end Papers.arxiv_2305_04376

end
