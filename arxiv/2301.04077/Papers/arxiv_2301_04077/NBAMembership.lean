module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nevin George, "ALMA: Automata Learner using
   Modulo 2 Multiplicity Automata", arXiv:2301.04077, https://arxiv.org/abs/2301.04077. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2301_04077.Defs
public import Papers.arxiv_2301_04077.DollarLanguage
public import Papers.arxiv_2301_04077.M2MA
import Cslib.Foundations.Semantics.LTS.Basic
import Cslib.Foundations.Semantics.LTS.Execution
import Mathlib.Tactic.Ring

/-!
# Appendix A: Algorithm 1 and `O(n^3 m l)` Runtime Analysis

This module formalizes Appendix A (Algorithm 1 and its `O(n^3 m l)`
runtime analysis, `main.tex:261-296`) of Nevin George, *ALMA: Automata Learner using Modulo 2
Multiplicity Automata* (`arXiv:2301.04077`):

* Executable fixed-point implementation of `stepWord`, `reachable`, `reachableFinal`, and `nbaMQ`;
* Exact soundness and completeness (`nbaMQ_eq_true_iff`, `nbaMQ_decides_dollarLanguage`);
* Operational transition-inspection cost model matching `main.tex:295` line-by-line, proving
  `stepWordCost ≤ n m |w|` (`O(n m l)`), `reachableCost ≤ 2 n^2 m |v|` (`O(n^2 m l)`),
  `reachableFinalCost ≤ 6 n^2 m |v|` (`O(n^2 m l)`), and `nbaMQCost ≤ 8 n^3 m l` (`O(n^3 m l)`);
* Full operational cost model (`nbaMQFullCost`) accounting also for set-union, subset-check,
  filter-scan, and membership-check overhead (`≤ 32 n^3 (m + 1) l`, and `≤ 64 n^3 m l` when
  `1 ≤ m`);
* Concrete execution witness on the canonical nondeterministic 2-state NBA for `(a + b)^* b^ω`.

## Main definitions

* `nbaTransitions`, `numTransitions`: transition set `Δ` and its size `m = |Δ|`.
* `stepChar`, `stepWord`, `reachableLoop`, `reachable`: Algorithm 1 reachability subroutine.
* `stepCharFinal`, `stepWordFinal`, `reachableFinalLoop`, `reachableFinal`: final-state-tracking
  reachability subroutine for Algorithm 1 lines 4–5 (`main.tex:271-272`).
* `nbaMQ`: Algorithm 1 `main(u, v)` (`main.tex:268-277`).
* `stepWordCost`, `reachableCost`, `reachableFinalCost`, `nbaMQCost`: transition-scan costs.
* `stepWordFullCost`, `reachableFullCost`, `reachableFinalFullCost`, `nbaMQFullCost`: full
  operational costs including set unions, subset checks, filters, and membership tests.
* `nondetNBAWitness`: canonical nondeterministic 2-state NBA for `(a + b)^* b^ω`.

## Main results

* `mem_stepWord_iff`, `mem_reachable_iff`, `mem_reachableFinal_iff`: exact specifications of the
  subroutines of Algorithm 1.
* `nbaMQ_eq_true_iff`, `nbaMQ_decides_dollarLanguage`: exact correctness of Algorithm 1
  (`main.tex:265-293`).
* `stepWordCost_le`, `reachableCost_le`, `reachableFinalCost_le`, `nbaMQCost_le`,
  `nbaMQFullCost_le`, `nbaMQFullCost_le_of_pos_transitions`: exact `O(n m l)`, `O(n^2 m l)`, and
  `O(n^3 m l)` runtime bounds (`main.tex:295`).
-/

public section

namespace Papers.arxiv_2301_04077

open Cslib Cslib.Automata

/-! ### Algorithm 1: Executable Subroutines and Correctness -/

section NBAMQAlgorithm

variable {Q Sym : Type*} [Fintype Q]

/-- The finite set of transitions `Δ = {(q, a, q') | A.Tr q a q'}` of a finite NBA `A`
(`main.tex:62,295`). -/
def nbaTransitions [Fintype Sym] (A : NA.Buchi Q Sym) [∀ p a, DecidablePred (A.Tr p a)] :
    Finset (Q × Sym × Q) :=
  Finset.univ.filter fun t => A.Tr t.1 t.2.1 t.2.2

/-- Number of transitions `m = |Δ|` of a finite NBA `A` (`main.tex:295`). -/
def numTransitions [Fintype Sym] (A : NA.Buchi Q Sym) [∀ p a, DecidablePred (A.Tr p a)] : ℕ :=
  (nbaTransitions A).card

/-- Single-character image: states reachable from `S` on reading letter `a`. -/
def stepChar (A : NA.Buchi Q Sym) [∀ p a, DecidablePred (A.Tr p a)]
    (S : Finset Q) (a : Sym) : Finset Q :=
  Finset.univ.filter fun q' => ∃ q ∈ S, A.Tr q a q'

/-- Multi-character image: states reachable from `S` on reading finite word `w`
(Algorithm 1 line 1, `main.tex:269,280`). -/
def stepWord (A : NA.Buchi Q Sym) [∀ p a, DecidablePred (A.Tr p a)] :
    Finset Q → List Sym → Finset Q
  | S, [] => S
  | S, a :: w => stepWord A (stepChar A S a) w

/-- Membership characterization for `stepChar`. -/
theorem mem_stepChar_iff (A : NA.Buchi Q Sym) [∀ p a, DecidablePred (A.Tr p a)]
    (S : Finset Q) (a : Sym) (q' : Q) :
    q' ∈ stepChar A S a ↔ ∃ q ∈ S, A.Tr q a q' := by
  simp [stepChar]

/-- Membership characterization for `stepWord`: `q' ∈ stepWord A S w` iff `q'` is reachable from
some `q ∈ S` along `w`. -/
theorem mem_stepWord_iff (A : NA.Buchi Q Sym) [∀ p a, DecidablePred (A.Tr p a)]
    (S : Finset Q) (w : List Sym) (q' : Q) :
    q' ∈ stepWord A S w ↔ ∃ q ∈ S, A.MTr q w q' := by
  induction w generalizing S with
  | nil =>
    simp only [stepWord, LTS.MTr.nil_iff]
    constructor
    · intro h; exact ⟨q', h, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact hq
  | cons a w ih =>
    simp only [stepWord, ih, mem_stepChar_iff, LTS.MTr.cons_iff]
    constructor
    · rintro ⟨mid, ⟨q, hq, htr⟩, hmtr⟩
      exact ⟨q, hq, mid, htr, hmtr⟩
    · rintro ⟨q, hq, mid, htr, hmtr⟩
      exact ⟨mid, ⟨q, hq, htr⟩, hmtr⟩

private theorem stepWord_empty (A : NA.Buchi Q Sym) [∀ p a, DecidablePred (A.Tr p a)]
    (w : List Sym) : stepWord A ∅ w = ∅ := by
  ext q
  simp [mem_stepWord_iff]

private theorem card_lt_card_union_of_not_subset {α : Type*} [DecidableEq α]
    {s t : Finset α} (h : ¬ t ⊆ s) : s.card < (s ∪ t).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩)
  intro heq
  exact h (heq ▸ Finset.subset_union_right)

/-- The `repeat ... until S_v' ⊆ S_v` fixed-point loop of `reachable` in Algorithm 1
(lines 12–15, `main.tex:282-285`). -/
def reachableLoop [DecidableEq Q] (A : NA.Buchi Q Sym) [∀ p a, DecidablePred (A.Tr p a)]
    (v : List Sym) (Sv : Finset Q) : Finset Q :=
  if stepWord A Sv v ⊆ Sv then Sv
  else reachableLoop A v (Sv ∪ stepWord A Sv v)
termination_by Fintype.card Q - Sv.card
decreasing_by
  have hnot : ¬ stepWord A Sv v ⊆ Sv := by assumption
  have hlt := card_lt_card_union_of_not_subset hnot
  have hle : (Sv ∪ stepWord A Sv v).card ≤ Fintype.card Q := Finset.card_le_univ _
  omega

/-- Algorithm 1 `reachable(S, v)`: computes all states reachable from `S` on reading a positive
number of copies of `v` (`main.tex:279-287,291`). -/
def reachable [DecidableEq Q] (A : NA.Buchi Q Sym) [∀ p a, DecidablePred (A.Tr p a)]
    (S : Finset Q) (v : List Sym) : Finset Q :=
  reachableLoop A v (stepWord A S v)

private theorem subset_reachableLoop [DecidableEq Q] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] (v : List Sym) (Sv : Finset Q) :
    Sv ⊆ reachableLoop A v Sv := by
  unfold reachableLoop
  split_ifs with h
  · exact Finset.Subset.rfl
  · exact Finset.subset_union_left.trans (subset_reachableLoop A v (Sv ∪ stepWord A Sv v))
termination_by Fintype.card Q - Sv.card
decreasing_by
  have hlt := card_lt_card_union_of_not_subset h
  have hle : (Sv ∪ stepWord A Sv v).card ≤ Fintype.card Q := Finset.card_le_univ _
  omega

private theorem stepWord_reachableLoop_subset [DecidableEq Q] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] (v : List Sym) (Sv : Finset Q) :
    stepWord A (reachableLoop A v Sv) v ⊆ reachableLoop A v Sv := by
  unfold reachableLoop
  split_ifs with h
  · exact h
  · exact stepWord_reachableLoop_subset A v (Sv ∪ stepWord A Sv v)
termination_by Fintype.card Q - Sv.card
decreasing_by
  have hlt := card_lt_card_union_of_not_subset h
  have hle : (Sv ∪ stepWord A Sv v).card ≤ Fintype.card Q := Finset.card_le_univ _
  omega

private theorem reachableLoop_sound [DecidableEq Q] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] (S : Finset Q) (v : List Sym) (Sv : Finset Q)
    (hinv : ∀ q ∈ Sv, ∃ k ≥ 1, ∃ p ∈ S, A.MTr p (repeatWord v k) q) :
    ∀ q ∈ reachableLoop A v Sv, ∃ k ≥ 1, ∃ p ∈ S, A.MTr p (repeatWord v k) q := by
  unfold reachableLoop
  split_ifs with h
  · exact hinv
  · refine reachableLoop_sound A S v (Sv ∪ stepWord A Sv v) ?_
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact hinv q h1
    · obtain ⟨mid, hmid, hmv⟩ := (mem_stepWord_iff A Sv v q).mp h2
      obtain ⟨k, hk, p, hp, hmk⟩ := hinv mid hmid
      refine ⟨k + 1, by omega, p, hp, ?_⟩
      have hrep : repeatWord v (k + 1) = repeatWord v k ++ v := by
        simpa using (repeatWord_append v k 1).symm
      rw [hrep]
      exact LTS.MTr.comp A.toLTS hmk hmv
termination_by Fintype.card Q - Sv.card
decreasing_by
  have hlt := card_lt_card_union_of_not_subset h
  have hle : (Sv ∪ stepWord A Sv v).card ≤ Fintype.card Q := Finset.card_le_univ _
  omega

/-- Exact specification of Algorithm 1 `reachable(S, v)` (`main.tex:291`): `q ∈ reachable A S v`
iff `q` is reachable from some `p ∈ S` on reading `v^k` for some `k ≥ 1`. -/
theorem mem_reachable_iff [DecidableEq Q] (A : NA.Buchi Q Sym) [∀ p a, DecidablePred (A.Tr p a)]
    (S : Finset Q) (v : List Sym) (q : Q) :
    q ∈ reachable A S v ↔ ∃ k ≥ 1, ∃ p ∈ S, A.MTr p (repeatWord v k) q := by
  constructor
  · intro hq
    refine reachableLoop_sound A S v (stepWord A S v) ?_ q hq
    intro x hx
    obtain ⟨p, hp, hmtr⟩ := (mem_stepWord_iff A S v x).mp hx
    exact ⟨1, le_rfl, p, hp, by simpa using hmtr⟩
  · rintro ⟨k, hk, p, hp, hmtr⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    clear hk
    induction m generalizing q with
    | zero =>
      have hq1 : q ∈ stepWord A S v := (mem_stepWord_iff A S v q).mpr
        ⟨p, hp, by simpa using hmtr⟩
      exact subset_reachableLoop A v (stepWord A S v) hq1
    | succ m ih =>
      have hrep : repeatWord v (m + 1 + 1) = repeatWord v (m + 1) ++ v := by
        simpa using (repeatWord_append v (m + 1) 1).symm
      rw [hrep] at hmtr
      obtain ⟨mid, hmid1, hmid2⟩ := LTS.MTr.split hmtr
      have hmid_mem : mid ∈ reachable A S v := ih mid hmid1
      have hq_step : q ∈ stepWord A (reachable A S v) v :=
        (mem_stepWord_iff A _ v q).mpr ⟨mid, hmid_mem, hmid2⟩
      exact stepWord_reachableLoop_subset A v (stepWord A S v) hq_step

/-- Single-character image tracking whether a final state in `A.accept` has been visited
(Algorithm 1 line 5, `main.tex:272`). -/
def stepCharFinal (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (P : Finset (Q × Bool)) (a : Sym) : Finset (Q × Bool) :=
  Finset.univ.filter fun p' =>
    ∃ p ∈ P, A.Tr p.1 a p'.1 ∧ p'.2 = (p.2 || decide (p'.1 ∈ A.accept))

/-- Multi-character image tracking whether a final state has been visited along `w`. -/
def stepWordFinal (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)] :
    Finset (Q × Bool) → List Sym → Finset (Q × Bool)
  | P, [] => P
  | P, a :: w => stepWordFinal A (stepCharFinal A P a) w

private theorem mem_stepCharFinal_iff (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (P : Finset (Q × Bool)) (a : Sym) (p' : Q × Bool) :
    p' ∈ stepCharFinal A P a ↔
      ∃ p ∈ P, A.Tr p.1 a p'.1 ∧ p'.2 = (p.2 || decide (p'.1 ∈ A.accept)) := by
  simp [stepCharFinal]

private theorem mem_stepWordFinal_iff (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (P : Finset (Q × Bool)) (w : List Sym) (p' : Q × Bool) :
    p' ∈ stepWordFinal A P w ↔
      ∃ p ∈ P, ∃ ss, A.Execution p.1 w p'.1 ss ∧
        (p'.2 = true ↔ p.2 = true ∨ ∃ r ∈ ss.tail, r ∈ A.accept) := by
  induction w generalizing P with
  | nil =>
    simp only [stepWordFinal]
    constructor
    · intro hp'
      exact ⟨p', hp', [p'.1], LTS.Execution.refl p'.1, by simp⟩
    · rintro ⟨⟨q, b⟩, hp, ss, hex, hb⟩
      rcases p' with ⟨q', b'⟩
      cases hex
      simp only [List.tail_cons, List.not_mem_nil, false_and, exists_false, or_false] at hb
      have hbeq : b' = b := Bool.eq_iff_iff.mpr hb
      subst hbeq
      exact hp
  | cons a w ih =>
    simp only [stepWordFinal, ih, mem_stepCharFinal_iff]
    constructor
    · rintro ⟨mid, ⟨p, hp, htr, hmidb⟩, ss', hex', hb⟩
      refine ⟨p, hp, p.1 :: ss', LTS.Execution.stepL htr hex', ?_⟩
      rw [hb, hmidb, Bool.or_eq_true, decide_eq_true_eq]
      simp only [List.tail_cons]
      obtain ⟨t, ts, hss'⟩ := List.exists_cons_of_ne_nil hex'.ss_ne_nil
      have ht : t = mid.1 := by simpa [hss'] using hex'.head
      subst ht
      rw [hss']
      simp only [List.tail_cons, List.mem_cons]
      constructor
      · rintro ((hb1 | hm1) | ⟨r, hr, hacc⟩)
        · exact Or.inl hb1
        · exact Or.inr ⟨mid.1, Or.inl rfl, hm1⟩
        · exact Or.inr ⟨r, Or.inr hr, hacc⟩
      · rintro (hb1 | ⟨r, rfl | hr, hacc⟩)
        · exact Or.inl (Or.inl hb1)
        · exact Or.inl (Or.inr hacc)
        · exact Or.inr ⟨r, hr, hacc⟩
    · rintro ⟨p, hp, ss, hex, hb⟩
      cases hex with
      | @stepL _ mid _ _ _ ss' htr hex' =>
        let bmid : Bool := p.2 || decide (mid ∈ A.accept)
        refine ⟨(mid, bmid), ⟨p, hp, htr, rfl⟩, ss', hex', ?_⟩
        rw [hb]
        simp only [bmid, Bool.or_eq_true, decide_eq_true_eq, List.tail_cons]
        obtain ⟨t, ts, hss'⟩ := List.exists_cons_of_ne_nil hex'.ss_ne_nil
        have ht : t = mid := by simpa [hss'] using hex'.head
        subst ht
        rw [hss']
        simp only [List.tail_cons, List.mem_cons]
        constructor
        · rintro (hb1 | ⟨r, rfl | hr, hacc⟩)
          · exact Or.inl (Or.inl hb1)
          · exact Or.inl (Or.inr hacc)
          · exact Or.inr ⟨r, hr, hacc⟩
        · rintro ((hb1 | hm1) | ⟨r, hr, hacc⟩)
          · exact Or.inl hb1
          · exact Or.inr ⟨_, Or.inl rfl, hm1⟩
          · exact Or.inr ⟨r, Or.inr hr, hacc⟩

private theorem stepWordFinal_empty (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)] (w : List Sym) :
    stepWordFinal A ∅ w = ∅ := by
  ext p
  simp [mem_stepWordFinal_iff]

/-- Fixed-point loop tracking both reachability and final-state visitation (Algorithm 1 lines 4–5,
`main.tex:271-272`). -/
def reachableFinalLoop [DecidableEq Q] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (v : List Sym) (Pv : Finset (Q × Bool)) : Finset (Q × Bool) :=
  if stepWordFinal A Pv v ⊆ Pv then Pv
  else reachableFinalLoop A v (Pv ∪ stepWordFinal A Pv v)
termination_by Fintype.card (Q × Bool) - Pv.card
decreasing_by
  have hnot : ¬ stepWordFinal A Pv v ⊆ Pv := by assumption
  have hlt := card_lt_card_union_of_not_subset hnot
  have hle : (Pv ∪ stepWordFinal A Pv v).card ≤ Fintype.card (Q × Bool) := Finset.card_le_univ _
  omega

/-- Final-state-aware `reachable` routine used in lines 4–5 of Algorithm 1
(`main.tex:271-272`). -/
def reachableFinal [DecidableEq Q] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (P : Finset (Q × Bool)) (v : List Sym) : Finset (Q × Bool) :=
  reachableFinalLoop A v (stepWordFinal A P v)

private theorem subset_reachableFinalLoop [DecidableEq Q] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (v : List Sym) (Pv : Finset (Q × Bool)) : Pv ⊆ reachableFinalLoop A v Pv := by
  unfold reachableFinalLoop
  split_ifs with h
  · exact Finset.Subset.rfl
  · exact Finset.subset_union_left.trans
      (subset_reachableFinalLoop A v (Pv ∪ stepWordFinal A Pv v))
termination_by Fintype.card (Q × Bool) - Pv.card
decreasing_by
  have hlt := card_lt_card_union_of_not_subset h
  have hle : (Pv ∪ stepWordFinal A Pv v).card ≤ Fintype.card (Q × Bool) := Finset.card_le_univ _
  omega

private theorem stepWordFinal_reachableFinalLoop_subset [DecidableEq Q] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (v : List Sym) (Pv : Finset (Q × Bool)) :
    stepWordFinal A (reachableFinalLoop A v Pv) v ⊆ reachableFinalLoop A v Pv := by
  unfold reachableFinalLoop
  split_ifs with h
  · exact h
  · exact stepWordFinal_reachableFinalLoop_subset A v (Pv ∪ stepWordFinal A Pv v)
termination_by Fintype.card (Q × Bool) - Pv.card
decreasing_by
  have hlt := card_lt_card_union_of_not_subset h
  have hle : (Pv ∪ stepWordFinal A Pv v).card ≤ Fintype.card (Q × Bool) := Finset.card_le_univ _
  omega

private theorem execution_comp_tail_mem_aux {S L : Type*} {A : NA.Buchi S L} {q₁ q₂ : S}
    {w₁ : List L} {ss₁ ss₂ : List S} {r : S}
    (h₁ : A.Execution q₁ w₁ q₂ ss₁) :
    r ∈ (ss₁ ++ ss₂.tail).tail ↔ r ∈ ss₁.tail ∨ r ∈ ss₂.tail := by
  obtain ⟨t, ts, hss₁⟩ := List.exists_cons_of_ne_nil h₁.ss_ne_nil
  rw [hss₁]
  simp

private theorem reachableFinalLoop_sound [DecidableEq Q] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (s : Q) (v : List Sym) (Pv : Finset (Q × Bool))
    (hinv : ∀ p ∈ Pv, ∃ k ≥ 1, ∃ ss, A.Execution s (repeatWord v k) p.1 ss ∧
      (p.2 = true ↔ ∃ r ∈ ss.tail, r ∈ A.accept)) :
    ∀ p ∈ reachableFinalLoop A v Pv, ∃ k ≥ 1, ∃ ss, A.Execution s (repeatWord v k) p.1 ss ∧
      (p.2 = true ↔ ∃ r ∈ ss.tail, r ∈ A.accept) := by
  unfold reachableFinalLoop
  split_ifs with h
  · exact hinv
  · refine reachableFinalLoop_sound A s v (Pv ∪ stepWordFinal A Pv v) ?_
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact hinv p h1
    · obtain ⟨mid, hmid, ss₂, hex₂, hb₂⟩ := (mem_stepWordFinal_iff A Pv v p).mp h2
      obtain ⟨k, hk, ss₁, hex₁, hb₁⟩ := hinv mid hmid
      refine ⟨k + 1, by omega, ss₁ ++ ss₂.tail, ?_, ?_⟩
      · have hrep : repeatWord v (k + 1) = repeatWord v k ++ v := by
          simpa using (repeatWord_append v k 1).symm
        rw [hrep]
        exact hex₁.comp hex₂
      · rw [hb₂, hb₁]
        constructor
        · rintro (⟨r, hr, hacc⟩ | ⟨r, hr, hacc⟩)
          · exact ⟨r, (execution_comp_tail_mem_aux (ss₂ := ss₂) hex₁).mpr (Or.inl hr), hacc⟩
          · exact ⟨r, (execution_comp_tail_mem_aux (ss₂ := ss₂) hex₁).mpr (Or.inr hr), hacc⟩
        · rintro ⟨r, hr, hacc⟩
          rcases (execution_comp_tail_mem_aux (ss₂ := ss₂) hex₁).mp hr with h1 | h2
          · exact Or.inl ⟨r, h1, hacc⟩
          · exact Or.inr ⟨r, h2, hacc⟩
termination_by Fintype.card (Q × Bool) - Pv.card
decreasing_by
  have hlt := card_lt_card_union_of_not_subset h
  have hle : (Pv ∪ stepWordFinal A Pv v).card ≤ Fintype.card (Q × Bool) := Finset.card_le_univ _
  omega

/-- Exact specification of `reachableFinal A {(s, false)} v`: `(q, true)` is returned iff there
exists a positive power `v^k` (`k ≥ 1`) with an execution from `s` to `q` visiting `A.accept`
in its tail (`main.tex:271-272`). -/
theorem mem_reachableFinal_iff [DecidableEq Q] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (s : Q) (v : List Sym) (q : Q) :
    (q, true) ∈ reachableFinal A {(s, false)} v ↔
      ∃ k ≥ 1, ∃ ss, A.Execution s (repeatWord v k) q ss ∧ ∃ r ∈ ss.tail, r ∈ A.accept := by
  constructor
  · intro hq
    have hinv : ∀ p ∈ stepWordFinal A {(s, false)} v,
        ∃ k ≥ 1, ∃ ss, A.Execution s (repeatWord v k) p.1 ss ∧
          (p.2 = true ↔ ∃ r ∈ ss.tail, r ∈ A.accept) := by
      intro p hp
      obtain ⟨p₀, hp₀, ss, hex, hb⟩ := (mem_stepWordFinal_iff A {(s, false)} v p).mp hp
      rw [Finset.mem_singleton] at hp₀
      subst hp₀
      refine ⟨1, le_rfl, ss, by simpa using hex, ?_⟩
      simpa using hb
    obtain ⟨k, hk, ss, hex, hb⟩ := reachableFinalLoop_sound A s v _ hinv (q, true) hq
    exact ⟨k, hk, ss, hex, hb.mp rfl⟩
  · rintro ⟨k, hk, ss, hex, hacc⟩
    have hgen : ∀ (m : ℕ) (t : Q) (b : Bool) (ss : List Q),
        A.Execution s (repeatWord v (m + 1)) t ss →
        (b = true ↔ ∃ r ∈ ss.tail, r ∈ A.accept) →
        (t, b) ∈ reachableFinal A {(s, false)} v := by
      intro m
      induction m with
      | zero =>
        intro t b ss hex hb
        have hmem : (t, b) ∈ stepWordFinal A {(s, false)} v := by
          rw [mem_stepWordFinal_iff]
          refine ⟨(s, false), Finset.mem_singleton_self _, ss, ?_, ?_⟩
          · simpa using hex
          · simpa using hb
        exact subset_reachableFinalLoop A v _ hmem
      | succ m ih =>
        intro t b ss hex hb
        have hrep : repeatWord v (m + 1 + 1) = repeatWord v (m + 1) ++ v := by
          simpa using (repeatWord_append v (m + 1) 1).symm
        rw [hrep] at hex
        have hlen_le : (repeatWord v (m + 1)).length < ss.length := by
          have := hex.length
          rw [List.length_append] at this
          omega
        obtain ⟨hex₁, hex₂⟩ := hex.split hlen_le
        have htake : (repeatWord v (m + 1) ++ v).take (repeatWord v (m + 1)).length =
            repeatWord v (m + 1) := List.take_left
        have hdrop : (repeatWord v (m + 1) ++ v).drop (repeatWord v (m + 1)).length = v :=
          List.drop_left
        rw [htake] at hex₁
        rw [hdrop] at hex₂
        let mid := ss[(repeatWord v (m + 1)).length]'hlen_le
        let b₁ : Bool := decide (∃ r ∈ (ss.take ((repeatWord v (m + 1)).length + 1)).tail,
          r ∈ A.accept)
        have hmid_mem : (mid, b₁) ∈ reachableFinal A {(s, false)} v :=
          ih mid b₁ _ hex₁ (by simp [b₁])
        have hstep : (t, b) ∈ stepWordFinal A (reachableFinal A {(s, false)} v) v := by
          rw [mem_stepWordFinal_iff]
          refine ⟨(mid, b₁), hmid_mem, ss.drop (repeatWord v (m + 1)).length, hex₂, ?_⟩
          rw [hb]
          simp only [b₁, decide_eq_true_eq]
          have hss_eq : ss = ss.take ((repeatWord v (m + 1)).length + 1) ++
              (ss.drop (repeatWord v (m + 1)).length).tail := by
            have h1 := List.take_append_drop ((repeatWord v (m + 1)).length + 1) ss
            have h2 : (ss.drop (repeatWord v (m + 1)).length).tail =
                ss.drop ((repeatWord v (m + 1)).length + 1) := by
              rw [List.tail_drop]
            rw [h2]
            exact h1.symm
          constructor
          · rintro ⟨r, hr, hacc⟩
            rw [hss_eq] at hr
            rcases (execution_comp_tail_mem_aux
              (ss₂ := ss.drop (repeatWord v (m + 1)).length) hex₁).mp hr with h1 | h2
            · exact Or.inl ⟨r, h1, hacc⟩
            · exact Or.inr ⟨r, h2, hacc⟩
          · rintro (⟨r, hr, hacc⟩ | ⟨r, hr, hacc⟩)
            · refine ⟨r, ?_, hacc⟩
              rw [hss_eq]
              exact (execution_comp_tail_mem_aux
                (ss₂ := ss.drop (repeatWord v (m + 1)).length) hex₁).mpr (Or.inl hr)
            · refine ⟨r, ?_, hacc⟩
              rw [hss_eq]
              exact (execution_comp_tail_mem_aux
                (ss₂ := ss.drop (repeatWord v (m + 1)).length) hex₁).mpr (Or.inr hr)
        exact stepWordFinal_reachableFinalLoop_subset A v _ hstep
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact hgen m q true ss hex (by simpa using hacc)

/-- **Algorithm 1 (`main.tex:268-277`)**: executable membership query
function for an NBA `A` on an `$L_\$$` word `u $ v`. -/
def nbaMQ [DecidableEq Q] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ p a, DecidablePred (A.Tr p a)] (u v : List Sym) : Bool :=
  let Su := stepWord A (Finset.univ.filter (· ∈ A.start)) u
  let Suv := Su ∪ reachable A Su v
  decide (∃ s ∈ Suv, (s, true) ∈ reachableFinal A {(s, false)} v)

/-- **Correctness of Algorithm 1 (`main.tex:265-293`)**: for every finite
NBA `A` and every `u, v ∈ Σ*` with `v ≠ []`, `nbaMQ A u v = true` iff `A` accepts `u v^ω`. -/
theorem nbaMQ_eq_true_iff [DecidableEq Q] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ p a, DecidablePred (A.Tr p a)] (u v : List Sym) (hv : v ≠ []) :
    nbaMQ A u v = true ↔ ultimatelyPeriodic u v hv ∈ ωAcceptor.language A := by
  rw [buchi_accepts_ultimatelyPeriodic_iff_lasso A u v hv]
  simp only [nbaMQ, decide_eq_true_eq, Finset.mem_union,
    mem_stepWord_iff, mem_reachable_iff, mem_reachableFinal_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, ⟨q₀, hq₀, hU⟩ | ⟨k, hk, mid, ⟨q₀, hq₀, hU⟩, hvk⟩, m, hm1, ss, hex, hacc⟩
    · exact ⟨s, 0, m, hm1, ⟨q₀, hq₀, by simpa using hU⟩, ss, hex, hacc⟩
    · exact ⟨s, k, m, hm1, ⟨q₀, hq₀, LTS.MTr.comp A.toLTS hU hvk⟩, ss, hex, hacc⟩
  · rintro ⟨s, k, m, hm1, ⟨q₀, hq₀, hmtr⟩, ss, hex, hacc⟩
    refine ⟨s, ?_, m, hm1, ss, hex, hacc⟩
    cases k with
    | zero =>
      left
      exact ⟨q₀, hq₀, by simpa using hmtr⟩
    | succ k =>
      right
      obtain ⟨mid, hU, hvk⟩ := LTS.MTr.split hmtr
      exact ⟨k + 1, Nat.succ_pos k, mid, ⟨q₀, hq₀, hU⟩, hvk⟩

/-- Algorithm 1 decides membership in `dollarLanguage (ωAcceptor.language A)` on `u $ v`
(`v ≠ []`) (`main.tex:263`). -/
theorem nbaMQ_decides_dollarLanguage [DecidableEq Q] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ p a, DecidablePred (A.Tr p a)] (u v : List Sym) (hv : v ≠ []) :
    nbaMQ A u v = true ↔ dollarWord u v ∈ dollarLanguage (ωAcceptor.language A) := by
  rw [nbaMQ_eq_true_iff A u v hv, mem_dollarLanguage_dollarWord_iff]
  exact ⟨fun h => ⟨hv, h⟩, fun ⟨_, h⟩ => h⟩

/-! ### Runtime Analysis of Algorithm 1 (`O(n^3 m l)`, `main.tex:295`) -/

/-- Exact operational transition-inspection cost of `stepWord A S w`: each character scans
`m = numTransitions A` transitions from each of the `|S|` active states (`main.tex:295`). -/
def stepWordCost [Fintype Sym] (A : NA.Buchi Q Sym) [∀ p a, DecidablePred (A.Tr p a)] :
    Finset Q → List Sym → ℕ
  | _, [] => 0
  | S, a :: w => S.card * numTransitions A + stepWordCost A (stepChar A S a) w

/-- `stepWordCost` on the empty set is `0`. -/
theorem stepWordCost_empty [Fintype Sym] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] (w : List Sym) :
    stepWordCost A ∅ w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hstep : stepChar A ∅ a = ∅ := by ext q; simp [stepChar]
    simp [stepWordCost, hstep, ih]

/-- **Line 1 / Line 14 runtime bound (`O(n m l)`, `main.tex:295`)**: `stepWordCost A S w` is at
most `n * m * |w|`. -/
theorem stepWordCost_le [Fintype Sym] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] (S : Finset Q) (w : List Sym) :
    stepWordCost A S w ≤ Fintype.card Q * numTransitions A * w.length := by
  induction w generalizing S with
  | nil => simp [stepWordCost]
  | cons a w ih =>
    simp only [stepWordCost, List.length_cons]
    have hcard : S.card ≤ Fintype.card Q := Finset.card_le_univ S
    have h1 : S.card * numTransitions A ≤ Fintype.card Q * numTransitions A :=
      Nat.mul_le_mul_right _ hcard
    have h2 := ih (stepChar A S a)
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Operational transition-inspection cost of `reachableLoop A v Sv` (`main.tex:295`). -/
def reachableLoopCost [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] (v : List Sym) (Sv : Finset Q) : ℕ :=
  if stepWord A Sv v ⊆ Sv then stepWordCost A Sv v
  else stepWordCost A Sv v + reachableLoopCost A v (Sv ∪ stepWord A Sv v)
termination_by Fintype.card Q - Sv.card
decreasing_by
  have hnot : ¬ stepWord A Sv v ⊆ Sv := by assumption
  have hlt := card_lt_card_union_of_not_subset hnot
  have hle : (Sv ∪ stepWord A Sv v).card ≤ Fintype.card Q := Finset.card_le_univ _
  omega

/-- Operational cost of `reachable A S v` (`main.tex:295`). -/
def reachableCost [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] (S : Finset Q) (v : List Sym) : ℕ :=
  stepWordCost A S v + reachableLoopCost A v (stepWord A S v)

private theorem reachableLoopCost_le [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] (v : List Sym) (Sv : Finset Q) :
    reachableLoopCost A v Sv ≤
      (Fintype.card Q - Sv.card + 1) * (Fintype.card Q * numTransitions A * v.length) := by
  unfold reachableLoopCost
  split_ifs with h
  · have hc := stepWordCost_le A Sv v
    have h1 : 1 ≤ Fintype.card Q - Sv.card + 1 := Nat.succ_pos _
    calc
      stepWordCost A Sv v ≤ 1 * (Fintype.card Q * numTransitions A * v.length) := by simpa using hc
      _ ≤ (Fintype.card Q - Sv.card + 1) * (Fintype.card Q * numTransitions A * v.length) :=
        Nat.mul_le_mul_right _ h1
  · have hlt := card_lt_card_union_of_not_subset h
    have hle : (Sv ∪ stepWord A Sv v).card ≤ Fintype.card Q := Finset.card_le_univ _
    have ih := reachableLoopCost_le A v (Sv ∪ stepWord A Sv v)
    have hc := stepWordCost_le A Sv v
    have hdec : Fintype.card Q - (Sv ∪ stepWord A Sv v).card + 1 ≤ Fintype.card Q - Sv.card := by
      omega
    have hih2 : reachableLoopCost A v (Sv ∪ stepWord A Sv v) ≤
        (Fintype.card Q - Sv.card) * (Fintype.card Q * numTransitions A * v.length) :=
      ih.trans (Nat.mul_le_mul_right _ hdec)
    rw [Nat.add_mul, Nat.one_mul]
    omega
termination_by Fintype.card Q - Sv.card
decreasing_by
  omega

/-- **`reachable` runtime bound (`O(n^2 m l)`, `main.tex:295`)**: `reachableCost A S v` is at most
`2 * n^2 * m * |v|`. -/
theorem reachableCost_le [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] (S : Finset Q) (v : List Sym) :
    reachableCost A S v ≤ 2 * (Fintype.card Q) ^ 2 * numTransitions A * v.length := by
  unfold reachableCost
  by_cases hn : Fintype.card Q = 0
  · have h1 := stepWordCost_le A S v
    have h2 := reachableLoopCost_le A v (stepWord A S v)
    simp [hn] at h1 h2 ⊢
    omega
  · by_cases hempty : stepWord A S v = ∅
    · have hloop0 : reachableLoopCost A v ∅ = 0 := by
        unfold reachableLoopCost
        simp [stepWord_empty, stepWordCost_empty]
      rw [hempty, hloop0, Nat.add_zero]
      have h1 := stepWordCost_le A S v
      have hsq : Fintype.card Q ≤ 2 * (Fintype.card Q) ^ 2 := by
        calc
          Fintype.card Q = 1 * Fintype.card Q := (Nat.one_mul _).symm
          _ ≤ (2 * Fintype.card Q) * Fintype.card Q := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (Fintype.card Q) ^ 2 := by ring
      calc
        stepWordCost A S v ≤ Fintype.card Q * numTransitions A * v.length := h1
        _ ≤ (2 * (Fintype.card Q) ^ 2) * numTransitions A * v.length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsq)
    · have hpos : 1 ≤ (stepWord A S v).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
      have h1 := stepWordCost_le A S v
      have h2 := reachableLoopCost_le A v (stepWord A S v)
      have hsub : Fintype.card Q - (stepWord A S v).card + 1 ≤ Fintype.card Q := by omega
      have h2' : reachableLoopCost A v (stepWord A S v) ≤
          Fintype.card Q * (Fintype.card Q * numTransitions A * v.length) :=
        h2.trans (Nat.mul_le_mul_right _ hsub)
      have hsum : stepWordCost A S v + reachableLoopCost A v (stepWord A S v) ≤
          (Fintype.card Q + 1) * (Fintype.card Q * numTransitions A * v.length) := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have hle2n : Fintype.card Q + 1 ≤ 2 * Fintype.card Q := by omega
      calc
        stepWordCost A S v + reachableLoopCost A v (stepWord A S v)
          ≤ (Fintype.card Q + 1) * (Fintype.card Q * numTransitions A * v.length) := hsum
        _ ≤ (2 * Fintype.card Q) * (Fintype.card Q * numTransitions A * v.length) :=
          Nat.mul_le_mul_right _ hle2n
        _ = 2 * (Fintype.card Q) ^ 2 * numTransitions A * v.length := by ring

/-- Operational transition-inspection cost of `stepWordFinal A P w`. -/
def stepWordFinalCost [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)] :
    Finset (Q × Bool) → List Sym → ℕ
  | _, [] => 0
  | P, a :: w => P.card * numTransitions A + stepWordFinalCost A (stepCharFinal A P a) w

private theorem stepWordFinalCost_empty [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)] (w : List Sym) :
    stepWordFinalCost A ∅ w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hstep : stepCharFinal A ∅ a = ∅ := by ext p; simp [stepCharFinal]
    simp [stepWordFinalCost, hstep, ih]

private theorem stepWordFinalCost_le [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (P : Finset (Q × Bool)) (w : List Sym) :
    stepWordFinalCost A P w ≤ (2 * Fintype.card Q) * numTransitions A * w.length := by
  induction w generalizing P with
  | nil => simp [stepWordFinalCost]
  | cons a w ih =>
    simp only [stepWordFinalCost, List.length_cons]
    have hcard : P.card ≤ 2 * Fintype.card Q := by
      have := Finset.card_le_univ P
      simpa [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm] using this
    have h1 : P.card * numTransitions A ≤ (2 * Fintype.card Q) * numTransitions A :=
      Nat.mul_le_mul_right _ hcard
    have h2 := ih (stepCharFinal A P a)
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Operational transition-inspection cost of `reachableFinalLoop A v Pv`. -/
def reachableFinalLoopCost [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (v : List Sym) (Pv : Finset (Q × Bool)) : ℕ :=
  if stepWordFinal A Pv v ⊆ Pv then stepWordFinalCost A Pv v
  else stepWordFinalCost A Pv v + reachableFinalLoopCost A v (Pv ∪ stepWordFinal A Pv v)
termination_by Fintype.card (Q × Bool) - Pv.card
decreasing_by
  have hnot : ¬ stepWordFinal A Pv v ⊆ Pv := by assumption
  have hlt := card_lt_card_union_of_not_subset hnot
  have hle : (Pv ∪ stepWordFinal A Pv v).card ≤ Fintype.card (Q × Bool) := Finset.card_le_univ _
  omega

/-- Operational cost of `reachableFinal A P v`. -/
def reachableFinalCost [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (P : Finset (Q × Bool)) (v : List Sym) : ℕ :=
  stepWordFinalCost A P v + reachableFinalLoopCost A v (stepWordFinal A P v)

private theorem reachableFinalLoopCost_le [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (v : List Sym) (Pv : Finset (Q × Bool)) :
    reachableFinalLoopCost A v Pv ≤
      (2 * Fintype.card Q - Pv.card + 1) *
        ((2 * Fintype.card Q) * numTransitions A * v.length) := by
  have hcard2 : Fintype.card (Q × Bool) = 2 * Fintype.card Q := by
    simp [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
  unfold reachableFinalLoopCost
  split_ifs with h
  · have hc := stepWordFinalCost_le A Pv v
    have h1 : 1 ≤ 2 * Fintype.card Q - Pv.card + 1 := Nat.succ_pos _
    calc
      stepWordFinalCost A Pv v
        ≤ 1 * ((2 * Fintype.card Q) * numTransitions A * v.length) := by simpa using hc
      _ ≤ (2 * Fintype.card Q - Pv.card + 1) *
            ((2 * Fintype.card Q) * numTransitions A * v.length) :=
        Nat.mul_le_mul_right _ h1
  · have hlt := card_lt_card_union_of_not_subset h
    have hle : (Pv ∪ stepWordFinal A Pv v).card ≤ 2 * Fintype.card Q :=
      hcard2 ▸ Finset.card_le_univ _
    have ih := reachableFinalLoopCost_le A v (Pv ∪ stepWordFinal A Pv v)
    have hc := stepWordFinalCost_le A Pv v
    have hdec : 2 * Fintype.card Q - (Pv ∪ stepWordFinal A Pv v).card + 1 ≤
        2 * Fintype.card Q - Pv.card := by omega
    have hih2 := ih.trans (Nat.mul_le_mul_right _ hdec)
    rw [Nat.add_mul, Nat.one_mul]
    omega
termination_by Fintype.card (Q × Bool) - Pv.card
decreasing_by
  omega

/-- Final-state-tracking `reachableFinal` runtime bound (`O(n^2 m l)`, `main.tex:295`):
`reachableFinalCost A P v ≤ 6 * n^2 * m * |v|`. -/
theorem reachableFinalCost_le [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (P : Finset (Q × Bool)) (v : List Sym) :
    reachableFinalCost A P v ≤ 6 * (Fintype.card Q) ^ 2 * numTransitions A * v.length := by
  unfold reachableFinalCost
  by_cases hn : Fintype.card Q = 0
  · have h1 := stepWordFinalCost_le A P v
    have h2 := reachableFinalLoopCost_le A v (stepWordFinal A P v)
    simp [hn] at h1 h2 ⊢
    omega
  · by_cases hempty : stepWordFinal A P v = ∅
    · have hloop0 : reachableFinalLoopCost A v ∅ = 0 := by
        unfold reachableFinalLoopCost
        simp [stepWordFinal_empty, stepWordFinalCost_empty]
      rw [hempty, hloop0, Nat.add_zero]
      have h1 := stepWordFinalCost_le A P v
      have hsq : 2 * Fintype.card Q ≤ 6 * (Fintype.card Q) ^ 2 := by
        calc
          2 * Fintype.card Q = 2 * Fintype.card Q * 1 := (Nat.mul_one _).symm
          _ ≤ (6 * Fintype.card Q) * Fintype.card Q := Nat.mul_le_mul (by omega) (by omega)
          _ = 6 * (Fintype.card Q) ^ 2 := by ring
      calc
        stepWordFinalCost A P v ≤ (2 * Fintype.card Q) * numTransitions A * v.length := h1
        _ ≤ (6 * (Fintype.card Q) ^ 2) * numTransitions A * v.length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsq)
    · have hpos : 1 ≤ (stepWordFinal A P v).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
      have h1 := stepWordFinalCost_le A P v
      have h2 := reachableFinalLoopCost_le A v (stepWordFinal A P v)
      have hsub : 2 * Fintype.card Q - (stepWordFinal A P v).card + 1 ≤ 2 * Fintype.card Q := by
        omega
      have h2' := h2.trans (Nat.mul_le_mul_right _ hsub)
      have hsum : stepWordFinalCost A P v + reachableFinalLoopCost A v (stepWordFinal A P v) ≤
          (2 * Fintype.card Q + 1) * ((2 * Fintype.card Q) * numTransitions A * v.length) := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have hle3n : 2 * Fintype.card Q + 1 ≤ 3 * Fintype.card Q := by omega
      calc
        stepWordFinalCost A P v + reachableFinalLoopCost A v (stepWordFinal A P v)
          ≤ (2 * Fintype.card Q + 1) * ((2 * Fintype.card Q) * numTransitions A * v.length) := hsum
        _ ≤ (3 * Fintype.card Q) * ((2 * Fintype.card Q) * numTransitions A * v.length) :=
          Nat.mul_le_mul_right _ hle3n
        _ = 6 * (Fintype.card Q) ^ 2 * numTransitions A * v.length := by ring

/-- Total operational transition-inspection cost of Algorithm 1 `nbaMQ A u v` (`main.tex:295`). -/
def nbaMQCost [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ p a, DecidablePred (A.Tr p a)] (u v : List Sym) : ℕ :=
  let init := Finset.univ.filter (· ∈ A.start)
  let Su := stepWord A init u
  let Suv := Su ∪ reachable A Su v
  stepWordCost A init u + reachableCost A Su v +
    ∑ s ∈ Suv, reachableFinalCost A {(s, false)} v

/-- **Algorithm 1 runtime theorem (`O(n^3 m l)`, `main.tex:295`)**: letting `n = |Q|`,
`m = numTransitions A`, and `l = (dollarWord u v).length = |u| + 1 + |v|`, the total
transition-inspection cost of Algorithm 1 satisfies `nbaMQCost A u v ≤ 8 * n^3 * m * l`. -/
theorem nbaMQCost_le [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ p a, DecidablePred (A.Tr p a)] (u v : List Sym) :
    nbaMQCost A u v ≤
      8 * (Fintype.card Q) ^ 3 * numTransitions A * (dollarWord u v).length := by
  set n := Fintype.card Q
  set m := numTransitions A
  set l := (dollarWord u v).length
  have hl : u.length + v.length ≤ l := by
    simp [l, dollarWord_eq_append_cons]
  unfold nbaMQCost
  dsimp only
  set init := Finset.univ.filter (· ∈ A.start)
  set Su := stepWord A init u
  set Suv := Su ∪ reachable A Su v
  have h1 : stepWordCost A init u ≤ n * m * u.length := stepWordCost_le A init u
  have h2 : reachableCost A Su v ≤ 2 * n ^ 2 * m * v.length := reachableCost_le A Su v
  have h3 : ∑ s ∈ Suv, reachableFinalCost A {(s, false)} v ≤
      Suv.card * (6 * n ^ 2 * m * v.length) := by
    calc
      ∑ s ∈ Suv, reachableFinalCost A {(s, false)} v
        ≤ ∑ _s ∈ Suv, (6 * n ^ 2 * m * v.length) :=
          Finset.sum_le_sum fun s _ => reachableFinalCost_le A {(s, false)} v
      _ = Suv.card * (6 * n ^ 2 * m * v.length) := by simp
  have hSuv : Suv.card ≤ n := Finset.card_le_univ Suv
  have h3' : ∑ s ∈ Suv, reachableFinalCost A {(s, false)} v ≤ 6 * n ^ 3 * m * v.length := by
    calc
      ∑ s ∈ Suv, reachableFinalCost A {(s, false)} v
        ≤ Suv.card * (6 * n ^ 2 * m * v.length) := h3
      _ ≤ n * (6 * n ^ 2 * m * v.length) := Nat.mul_le_mul_right _ hSuv
      _ = 6 * n ^ 3 * m * v.length := by ring
  by_cases hn : n = 0
  · rw [hn] at h1 h2 h3' ⊢
    simp only [zero_mul, zero_pow (show 2 ≠ 0 by decide), zero_pow (show 3 ≠ 0 by decide),
      mul_zero, Nat.le_zero] at h1 h2 h3' ⊢
    omega
  · have hn1 : 1 ≤ n := by omega
    have hpow1 : n ≤ 8 * n ^ 3 := by
      have h1le : 1 ≤ 8 * n ^ 2 := by
        have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn1
        omega
      calc
        n = 1 * n := (Nat.one_mul n).symm
        _ ≤ (8 * n ^ 2) * n := Nat.mul_le_mul_right n h1le
        _ = 8 * n ^ 3 := by ring
    have hpow2 : 2 * n ^ 2 ≤ 2 * n ^ 3 := by
      have : n ^ 2 ≤ n ^ 3 := by
        calc
          n ^ 2 = n ^ 2 * 1 := (Nat.mul_one _).symm
          _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn1
          _ = n ^ 3 := by ring
      omega
    have h1' : stepWordCost A init u ≤ 8 * n ^ 3 * m * u.length :=
      h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow1))
    have h2' : reachableCost A Su v ≤ 2 * n ^ 3 * m * v.length :=
      h2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow2))
    calc
      stepWordCost A init u + reachableCost A Su v +
          ∑ s ∈ Suv, reachableFinalCost A {(s, false)} v
        ≤ 8 * n ^ 3 * m * u.length + 2 * n ^ 3 * m * v.length + 6 * n ^ 3 * m * v.length := by
          omega
      _ = 8 * n ^ 3 * m * (u.length + v.length) := by ring
      _ ≤ 8 * n ^ 3 * m * l := Nat.mul_le_mul_left _ hl

/-! ### Full Operational Cost Model (Including Set Union & Subset-Check Overhead) -/

/-- Full operational cost of `stepWord A S w`, charging both `S.card * numTransitions A`
transition inspections and `Fintype.card Q` filter-scan operations per character
(`main.tex:295`). -/
def stepWordFullCost [Fintype Sym] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] : Finset Q → List Sym → ℕ
  | _, [] => 0
  | S, a :: w =>
      S.card * numTransitions A + Fintype.card Q + stepWordFullCost A (stepChar A S a) w

/-- Full operational bound for `stepWord`: `stepWordFullCost A S w ≤ n * (m + 1) * |w|`. -/
theorem stepWordFullCost_le [Fintype Sym] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] (S : Finset Q) (w : List Sym) :
    stepWordFullCost A S w ≤ Fintype.card Q * (numTransitions A + 1) * w.length := by
  induction w generalizing S with
  | nil => simp [stepWordFullCost]
  | cons a w ih =>
    simp only [stepWordFullCost, List.length_cons]
    have hcard : S.card ≤ Fintype.card Q := Finset.card_le_univ S
    have h1 : S.card * numTransitions A ≤ Fintype.card Q * numTransitions A :=
      Nat.mul_le_mul_right _ hcard
    have h2 := ih (stepChar A S a)
    have hrhs : Fintype.card Q * (numTransitions A + 1) * (w.length + 1) =
        Fintype.card Q * numTransitions A + Fintype.card Q +
          Fintype.card Q * (numTransitions A + 1) * w.length := by ring
    omega

/-- Full operational cost of `reachableLoop A v Sv`, charging `stepWordFullCost`, the subset check
`sv' ⊆ Sv` (`sv'.card`), and the set union `Sv ∪ sv'` (`Sv.card + sv'.card`) on continuing
iterations (`main.tex:282-285,295`). -/
def reachableLoopFullCost [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] (v : List Sym) (Sv : Finset Q) : ℕ :=
  let sv' := stepWord A Sv v
  if sv' ⊆ Sv then stepWordFullCost A Sv v + sv'.card
  else
    stepWordFullCost A Sv v + sv'.card + (Sv.card + sv'.card) +
      reachableLoopFullCost A v (Sv ∪ sv')
termination_by Fintype.card Q - Sv.card
decreasing_by
  have hnot : ¬ stepWord A Sv v ⊆ Sv := by assumption
  have hlt := card_lt_card_union_of_not_subset hnot
  have hle : (Sv ∪ stepWord A Sv v).card ≤ Fintype.card Q := Finset.card_le_univ _
  omega

/-- Full operational cost of `reachable A S v`. -/
def reachableFullCost [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] (S : Finset Q) (v : List Sym) : ℕ :=
  stepWordFullCost A S v + reachableLoopFullCost A v (stepWord A S v)

private theorem reachableLoopFullCost_le [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] {v : List Sym} (hv : v ≠ []) (Sv : Finset Q) :
    reachableLoopFullCost A v Sv ≤
      (Fintype.card Q - Sv.card + 1) *
        (4 * Fintype.card Q * (numTransitions A + 1) * v.length) := by
  have hvpos : 1 ≤ v.length := List.length_pos_iff.mpr hv
  have h3n : 3 * Fintype.card Q ≤ 3 * Fintype.card Q * (numTransitions A + 1) * v.length := by
    have hmul1 : 1 ≤ (numTransitions A + 1) * v.length := by nlinarith
    calc
      3 * Fintype.card Q = (3 * Fintype.card Q) * 1 := (Nat.mul_one _).symm
      _ ≤ (3 * Fintype.card Q) * ((numTransitions A + 1) * v.length) :=
        Nat.mul_le_mul_left _ hmul1
      _ = 3 * Fintype.card Q * (numTransitions A + 1) * v.length := by ring
  unfold reachableLoopFullCost
  dsimp only
  split_ifs with h
  · have hc := stepWordFullCost_le A Sv v
    have hsv' : (stepWord A Sv v).card ≤ Fintype.card Q := Finset.card_le_univ _
    have h1 : 1 ≤ Fintype.card Q - Sv.card + 1 := Nat.succ_pos _
    have hstep : stepWordFullCost A Sv v + (stepWord A Sv v).card ≤
        4 * Fintype.card Q * (numTransitions A + 1) * v.length := by
      calc
        stepWordFullCost A Sv v + (stepWord A Sv v).card
          ≤ Fintype.card Q * (numTransitions A + 1) * v.length + 3 * Fintype.card Q := by omega
        _ ≤ Fintype.card Q * (numTransitions A + 1) * v.length +
              3 * Fintype.card Q * (numTransitions A + 1) * v.length := Nat.add_le_add_left h3n _
        _ = 4 * Fintype.card Q * (numTransitions A + 1) * v.length := by ring
    calc
      stepWordFullCost A Sv v + (stepWord A Sv v).card
        ≤ 1 * (4 * Fintype.card Q * (numTransitions A + 1) * v.length) := by simpa using hstep
      _ ≤ (Fintype.card Q - Sv.card + 1) *
            (4 * Fintype.card Q * (numTransitions A + 1) * v.length) :=
        Nat.mul_le_mul_right _ h1
  · have hlt := card_lt_card_union_of_not_subset h
    have hle : (Sv ∪ stepWord A Sv v).card ≤ Fintype.card Q := Finset.card_le_univ _
    have ih := reachableLoopFullCost_le A hv (Sv ∪ stepWord A Sv v)
    have hc := stepWordFullCost_le A Sv v
    have hSv : Sv.card ≤ Fintype.card Q := Finset.card_le_univ _
    have hsv' : (stepWord A Sv v).card ≤ Fintype.card Q := Finset.card_le_univ _
    have hdec : Fintype.card Q - (Sv ∪ stepWord A Sv v).card + 1 ≤ Fintype.card Q - Sv.card := by
      omega
    have hih2 : reachableLoopFullCost A v (Sv ∪ stepWord A Sv v) ≤
        (Fintype.card Q - Sv.card) *
          (4 * Fintype.card Q * (numTransitions A + 1) * v.length) :=
      ih.trans (Nat.mul_le_mul_right _ hdec)
    have hstep : stepWordFullCost A Sv v + (stepWord A Sv v).card +
          (Sv.card + (stepWord A Sv v).card) ≤
        4 * Fintype.card Q * (numTransitions A + 1) * v.length := by
      calc
        stepWordFullCost A Sv v + (stepWord A Sv v).card + (Sv.card + (stepWord A Sv v).card)
          ≤ Fintype.card Q * (numTransitions A + 1) * v.length + 3 * Fintype.card Q := by omega
        _ ≤ Fintype.card Q * (numTransitions A + 1) * v.length +
              3 * Fintype.card Q * (numTransitions A + 1) * v.length := Nat.add_le_add_left h3n _
        _ = 4 * Fintype.card Q * (numTransitions A + 1) * v.length := by ring
    rw [Nat.add_mul, Nat.one_mul]
    omega
termination_by Fintype.card Q - Sv.card
decreasing_by
  omega

/-- Full operational bound for `reachable`: `reachableFullCost A S v ≤ 8 * n^2 * (m + 1) * |v|`
when `v ≠ []`. -/
theorem reachableFullCost_le [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [∀ p a, DecidablePred (A.Tr p a)] (S : Finset Q) {v : List Sym} (hv : v ≠ []) :
    reachableFullCost A S v ≤
      8 * (Fintype.card Q) ^ 2 * (numTransitions A + 1) * v.length := by
  unfold reachableFullCost
  by_cases hn : Fintype.card Q = 0
  · have h1 := stepWordFullCost_le A S v
    have h2 := reachableLoopFullCost_le A hv (stepWord A S v)
    simp [hn] at h1 h2 ⊢
    omega
  · have hn1 : 1 ≤ Fintype.card Q := by omega
    by_cases hempty : stepWord A S v = ∅
    · have hloop0 : reachableLoopFullCost A v ∅ = stepWordFullCost A ∅ v := by
        unfold reachableLoopFullCost
        simp [stepWord_empty]
      rw [hempty, hloop0]
      have h1 := stepWordFullCost_le A S v
      have h2 := stepWordFullCost_le A ∅ v
      have hsq : 2 * Fintype.card Q ≤ 8 * (Fintype.card Q) ^ 2 := by
        calc
          2 * Fintype.card Q = 2 * Fintype.card Q * 1 := (Nat.mul_one _).symm
          _ ≤ (8 * Fintype.card Q) * Fintype.card Q := Nat.mul_le_mul (by omega) hn1
          _ = 8 * (Fintype.card Q) ^ 2 := by ring
      calc
        stepWordFullCost A S v + stepWordFullCost A ∅ v
          ≤ 2 * Fintype.card Q * (numTransitions A + 1) * v.length := by
            have := Nat.add_le_add h1 h2
            linarith
        _ ≤ 8 * (Fintype.card Q) ^ 2 * (numTransitions A + 1) * v.length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsq)
    · have hpos : 1 ≤ (stepWord A S v).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
      have h1 := stepWordFullCost_le A S v
      have h2 := reachableLoopFullCost_le A hv (stepWord A S v)
      have hsub : Fintype.card Q - (stepWord A S v).card + 1 ≤ Fintype.card Q := by omega
      have h2' : reachableLoopFullCost A v (stepWord A S v) ≤
          Fintype.card Q * (4 * Fintype.card Q * (numTransitions A + 1) * v.length) :=
        h2.trans (Nat.mul_le_mul_right _ hsub)
      have h1' : stepWordFullCost A S v ≤
          1 * (4 * Fintype.card Q * (numTransitions A + 1) * v.length) := by
        have : Fintype.card Q * (numTransitions A + 1) * v.length ≤
            4 * Fintype.card Q * (numTransitions A + 1) * v.length := by nlinarith
        omega
      have hle2n : Fintype.card Q + 1 ≤ 2 * Fintype.card Q := by omega
      calc
        stepWordFullCost A S v + reachableLoopFullCost A v (stepWord A S v)
          ≤ (Fintype.card Q + 1) * (4 * Fintype.card Q * (numTransitions A + 1) * v.length) := by
            rw [Nat.add_mul]
            omega
        _ ≤ (2 * Fintype.card Q) * (4 * Fintype.card Q * (numTransitions A + 1) * v.length) :=
            Nat.mul_le_mul_right _ hle2n
        _ = 8 * (Fintype.card Q) ^ 2 * (numTransitions A + 1) * v.length := by ring

/-- Full operational cost of `stepWordFinal A P w`, including `2 * |Q|` filter-scan overhead per
character (`main.tex:295`). -/
def stepWordFinalFullCost [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)] :
    Finset (Q × Bool) → List Sym → ℕ
  | _, [] => 0
  | P, a :: w =>
      P.card * numTransitions A + 2 * Fintype.card Q +
        stepWordFinalFullCost A (stepCharFinal A P a) w

private theorem stepWordFinalFullCost_le [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (P : Finset (Q × Bool)) (w : List Sym) :
    stepWordFinalFullCost A P w ≤ (2 * Fintype.card Q) * (numTransitions A + 1) * w.length := by
  induction w generalizing P with
  | nil => simp [stepWordFinalFullCost]
  | cons a w ih =>
    simp only [stepWordFinalFullCost, List.length_cons]
    have hcard : P.card ≤ 2 * Fintype.card Q := by
      have := Finset.card_le_univ P
      simpa [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm] using this
    have h1 : P.card * numTransitions A ≤ (2 * Fintype.card Q) * numTransitions A :=
      Nat.mul_le_mul_right _ hcard
    have h2 := ih (stepCharFinal A P a)
    have hrhs : (2 * Fintype.card Q) * (numTransitions A + 1) * (w.length + 1) =
        (2 * Fintype.card Q) * numTransitions A + 2 * Fintype.card Q +
          (2 * Fintype.card Q) * (numTransitions A + 1) * w.length := by ring
    omega

/-- Full operational cost of `reachableFinalLoop A v Pv`, charging `stepWordFinalFullCost`, subset
check `pv' ⊆ Pv`, and set union `Pv ∪ pv'`. -/
def reachableFinalLoopFullCost [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (v : List Sym) (Pv : Finset (Q × Bool)) : ℕ :=
  let pv' := stepWordFinal A Pv v
  if pv' ⊆ Pv then stepWordFinalFullCost A Pv v + pv'.card
  else
    stepWordFinalFullCost A Pv v + pv'.card + (Pv.card + pv'.card) +
      reachableFinalLoopFullCost A v (Pv ∪ pv')
termination_by Fintype.card (Q × Bool) - Pv.card
decreasing_by
  have hnot : ¬ stepWordFinal A Pv v ⊆ Pv := by assumption
  have hlt := card_lt_card_union_of_not_subset hnot
  have hle : (Pv ∪ stepWordFinal A Pv v).card ≤ Fintype.card (Q × Bool) := Finset.card_le_univ _
  omega

/-- Full operational cost of `reachableFinal A P v`. -/
def reachableFinalFullCost [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (P : Finset (Q × Bool)) (v : List Sym) : ℕ :=
  stepWordFinalFullCost A P v + reachableFinalLoopFullCost A v (stepWordFinal A P v)

private theorem reachableFinalLoopFullCost_le [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    {v : List Sym} (hv : v ≠ []) (Pv : Finset (Q × Bool)) :
    reachableFinalLoopFullCost A v Pv ≤
      (2 * Fintype.card Q - Pv.card + 1) *
        (8 * Fintype.card Q * (numTransitions A + 1) * v.length) := by
  have hcard2 : Fintype.card (Q × Bool) = 2 * Fintype.card Q := by
    simp [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
  have hvpos : 1 ≤ v.length := List.length_pos_iff.mpr hv
  have h6n : 6 * Fintype.card Q ≤ 6 * Fintype.card Q * (numTransitions A + 1) * v.length := by
    have hmul1 : 1 ≤ (numTransitions A + 1) * v.length := by nlinarith
    calc
      6 * Fintype.card Q = (6 * Fintype.card Q) * 1 := (Nat.mul_one _).symm
      _ ≤ (6 * Fintype.card Q) * ((numTransitions A + 1) * v.length) :=
        Nat.mul_le_mul_left _ hmul1
      _ = 6 * Fintype.card Q * (numTransitions A + 1) * v.length := by ring
  unfold reachableFinalLoopFullCost
  dsimp only
  split_ifs with h
  · have hc := stepWordFinalFullCost_le A Pv v
    have hpv' : (stepWordFinal A Pv v).card ≤ 2 * Fintype.card Q :=
      hcard2 ▸ Finset.card_le_univ _
    have h1 : 1 ≤ 2 * Fintype.card Q - Pv.card + 1 := Nat.succ_pos _
    have hstep : stepWordFinalFullCost A Pv v + (stepWordFinal A Pv v).card ≤
        8 * Fintype.card Q * (numTransitions A + 1) * v.length := by
      calc
        stepWordFinalFullCost A Pv v + (stepWordFinal A Pv v).card
          ≤ 2 * Fintype.card Q * (numTransitions A + 1) * v.length + 6 * Fintype.card Q := by omega
        _ ≤ 2 * Fintype.card Q * (numTransitions A + 1) * v.length +
              6 * Fintype.card Q * (numTransitions A + 1) * v.length := Nat.add_le_add_left h6n _
        _ = 8 * Fintype.card Q * (numTransitions A + 1) * v.length := by ring
    calc
      stepWordFinalFullCost A Pv v + (stepWordFinal A Pv v).card
        ≤ 1 * (8 * Fintype.card Q * (numTransitions A + 1) * v.length) := by simpa using hstep
      _ ≤ (2 * Fintype.card Q - Pv.card + 1) *
            (8 * Fintype.card Q * (numTransitions A + 1) * v.length) :=
        Nat.mul_le_mul_right _ h1
  · have hlt := card_lt_card_union_of_not_subset h
    have hle : (Pv ∪ stepWordFinal A Pv v).card ≤ 2 * Fintype.card Q :=
      hcard2 ▸ Finset.card_le_univ _
    have ih := reachableFinalLoopFullCost_le A hv (Pv ∪ stepWordFinal A Pv v)
    have hc := stepWordFinalFullCost_le A Pv v
    have hPv : Pv.card ≤ 2 * Fintype.card Q := hcard2 ▸ Finset.card_le_univ _
    have hpv' : (stepWordFinal A Pv v).card ≤ 2 * Fintype.card Q :=
      hcard2 ▸ Finset.card_le_univ _
    have hdec : 2 * Fintype.card Q - (Pv ∪ stepWordFinal A Pv v).card + 1 ≤
        2 * Fintype.card Q - Pv.card := by omega
    have hih2 : reachableFinalLoopFullCost A v (Pv ∪ stepWordFinal A Pv v) ≤
        (2 * Fintype.card Q - Pv.card) *
          (8 * Fintype.card Q * (numTransitions A + 1) * v.length) :=
      ih.trans (Nat.mul_le_mul_right _ hdec)
    have hstep : stepWordFinalFullCost A Pv v + (stepWordFinal A Pv v).card +
          (Pv.card + (stepWordFinal A Pv v).card) ≤
        8 * Fintype.card Q * (numTransitions A + 1) * v.length := by
      calc
        stepWordFinalFullCost A Pv v + (stepWordFinal A Pv v).card +
            (Pv.card + (stepWordFinal A Pv v).card)
          ≤ 2 * Fintype.card Q * (numTransitions A + 1) * v.length + 6 * Fintype.card Q := by omega
        _ ≤ 2 * Fintype.card Q * (numTransitions A + 1) * v.length +
              6 * Fintype.card Q * (numTransitions A + 1) * v.length := Nat.add_le_add_left h6n _
        _ = 8 * Fintype.card Q * (numTransitions A + 1) * v.length := by ring
    rw [Nat.add_mul, Nat.one_mul]
    omega
termination_by Fintype.card (Q × Bool) - Pv.card
decreasing_by
  omega

/-- Full operational bound for `reachableFinal`:
`reachableFinalFullCost A P v ≤ 24 * n^2 * (m + 1) * |v|` when `v ≠ []`. -/
theorem reachableFinalFullCost_le [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.accept)] [∀ p a, DecidablePred (A.Tr p a)]
    (P : Finset (Q × Bool)) {v : List Sym} (hv : v ≠ []) :
    reachableFinalFullCost A P v ≤
      24 * (Fintype.card Q) ^ 2 * (numTransitions A + 1) * v.length := by
  unfold reachableFinalFullCost
  by_cases hn : Fintype.card Q = 0
  · have h1 := stepWordFinalFullCost_le A P v
    have h2 := reachableFinalLoopFullCost_le A hv (stepWordFinal A P v)
    simp [hn] at h1 h2 ⊢
    omega
  · have hn1 : 1 ≤ Fintype.card Q := by omega
    by_cases hempty : stepWordFinal A P v = ∅
    · have hloop0 : reachableFinalLoopFullCost A v ∅ = stepWordFinalFullCost A ∅ v := by
        unfold reachableFinalLoopFullCost
        simp [stepWordFinal_empty]
      rw [hempty, hloop0]
      have h1 := stepWordFinalFullCost_le A P v
      have h2 := stepWordFinalFullCost_le A ∅ v
      have hsq : 4 * Fintype.card Q ≤ 24 * (Fintype.card Q) ^ 2 := by
        calc
          4 * Fintype.card Q = 4 * Fintype.card Q * 1 := (Nat.mul_one _).symm
          _ ≤ (24 * Fintype.card Q) * Fintype.card Q := Nat.mul_le_mul (by omega) hn1
          _ = 24 * (Fintype.card Q) ^ 2 := by ring
      calc
        stepWordFinalFullCost A P v + stepWordFinalFullCost A ∅ v
          ≤ 4 * Fintype.card Q * (numTransitions A + 1) * v.length := by
            have := Nat.add_le_add h1 h2
            linarith
        _ ≤ 24 * (Fintype.card Q) ^ 2 * (numTransitions A + 1) * v.length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsq)
    · have hpos : 1 ≤ (stepWordFinal A P v).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
      have h1 := stepWordFinalFullCost_le A P v
      have h2 := reachableFinalLoopFullCost_le A hv (stepWordFinal A P v)
      have hsub : 2 * Fintype.card Q - (stepWordFinal A P v).card + 1 ≤ 2 * Fintype.card Q := by
        omega
      have h2' : reachableFinalLoopFullCost A v (stepWordFinal A P v) ≤
          (2 * Fintype.card Q) * (8 * Fintype.card Q * (numTransitions A + 1) * v.length) :=
        h2.trans (Nat.mul_le_mul_right _ hsub)
      have h1' : stepWordFinalFullCost A P v ≤
          1 * (8 * Fintype.card Q * (numTransitions A + 1) * v.length) := by
        have : (2 * Fintype.card Q) * (numTransitions A + 1) * v.length ≤
            8 * Fintype.card Q * (numTransitions A + 1) * v.length := by nlinarith
        omega
      have hle3n : 2 * Fintype.card Q + 1 ≤ 3 * Fintype.card Q := by omega
      calc
        stepWordFinalFullCost A P v + reachableFinalLoopFullCost A v (stepWordFinal A P v)
          ≤ (2 * Fintype.card Q + 1) *
              (8 * Fintype.card Q * (numTransitions A + 1) * v.length) := by
            rw [Nat.add_mul]
            omega
        _ ≤ (3 * Fintype.card Q) * (8 * Fintype.card Q * (numTransitions A + 1) * v.length) :=
            Nat.mul_le_mul_right _ hle3n
        _ = 24 * (Fintype.card Q) ^ 2 * (numTransitions A + 1) * v.length := by ring

/-- Full operational cost of Algorithm 1 `nbaMQ A u v`, accounting for initial filter scan,
transition inspections, `stepChar`/`stepCharFinal` filter scans, subset checks `⊆`, set unions
`∪`, and outer-loop membership tests (`main.tex:268-295`). -/
def nbaMQFullCost [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ p a, DecidablePred (A.Tr p a)] (u v : List Sym) : ℕ :=
  let init := Finset.univ.filter (· ∈ A.start)
  let Su := stepWord A init u
  let R := reachable A Su v
  let Suv := Su ∪ R
  Fintype.card Q + stepWordFullCost A init u + reachableFullCost A Su v +
    (Su.card + R.card) +
    ∑ s ∈ Suv, (reachableFinalFullCost A {(s, false)} v + 2 * Fintype.card Q)

/-- **Full operational runtime bound for Algorithm 1 (`main.tex:295`)**: letting `n = |Q|`,
`m = numTransitions A`, and `l = (dollarWord u v).length = |u| + 1 + |v|`, the full operational
cost (including set unions, subset checks, filters, and membership tests) satisfies
`nbaMQFullCost A u v ≤ 32 * n^3 * (m + 1) * l`. -/
theorem nbaMQFullCost_le [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ p a, DecidablePred (A.Tr p a)] (u v : List Sym) :
    nbaMQFullCost A u v ≤
      32 * (Fintype.card Q) ^ 3 * (numTransitions A + 1) * (dollarWord u v).length := by
  set n := Fintype.card Q
  set m := numTransitions A
  set l := (dollarWord u v).length
  have hl_eq : l = u.length + 1 + v.length := by
    simp [l, dollarWord_eq_append_cons]
    omega
  unfold nbaMQFullCost
  dsimp only
  set init := Finset.univ.filter (· ∈ A.start)
  set Su := stepWord A init u
  set R := reachable A Su v
  set Suv := Su ∪ R
  have hSu : Su.card ≤ n := Finset.card_le_univ Su
  have hR : R.card ≤ n := Finset.card_le_univ R
  have hSuv : Suv.card ≤ n := Finset.card_le_univ Suv
  have h1 : stepWordFullCost A init u ≤ n * (m + 1) * u.length := stepWordFullCost_le A init u
  by_cases hn : n = 0
  · have hQ0 : IsEmpty Q := Fintype.card_eq_zero_iff.mp hn
    have hSu0 : Su = ∅ := Finset.eq_empty_of_isEmpty Su
    have hR0 : R = ∅ := Finset.eq_empty_of_isEmpty R
    have hSuv0 : Suv = ∅ := Finset.eq_empty_of_isEmpty Suv
    have hstep1 : stepWordFullCost A init u = 0 := by
      have : n * (m + 1) * u.length = 0 := by simp [hn]
      omega
    have hr0 : reachableFullCost A Su v = 0 := by
      unfold reachableFullCost
      have hs0 := stepWordFullCost_le A Su v
      have hloop : reachableLoopFullCost A v (stepWord A Su v) = 0 := by
        have hstep0 : stepWord A Su v = ∅ := Finset.eq_empty_of_isEmpty _
        rw [hstep0]
        simp only [reachableLoopFullCost, stepWord_empty, Finset.card_empty,
          le_of_subsingleton, ↓reduceIte]
        have hs0' := stepWordFullCost_le A ∅ v
        have hmul0 : Fintype.card Q * (numTransitions A + 1) * v.length = 0 := by
          change n * (m + 1) * v.length = 0
          simp [hn]
        omega
      have hmul0 : Fintype.card Q * (numTransitions A + 1) * v.length = 0 := by
        change n * (m + 1) * v.length = 0
        simp [hn]
      omega
    have hr0' : reachableFullCost A ∅ v = 0 := hSu0 ▸ hr0
    simp [hstep1, hr0', hSu0, hR0, hSuv0]
  · have hn1 : 1 ≤ n := by omega
    have hn2 : n ≤ n ^ 2 := by nlinarith
    have hn3 : n ^ 2 ≤ n ^ 3 := by nlinarith
    have hn1_3 : n ≤ n ^ 3 := le_trans hn2 hn3
    have h1' : stepWordFullCost A init u ≤ 32 * n ^ 3 * (m + 1) * u.length := by
      calc
        stepWordFullCost A init u ≤ n * (m + 1) * u.length := h1
        _ ≤ 32 * n ^ 3 * (m + 1) * u.length := by nlinarith
    by_cases hv : v = []
    · subst hv
      have hreach0 : reachableFullCost A Su [] = Su.card := by
        unfold reachableFullCost reachableLoopFullCost
        simp [stepWord, stepWordFullCost]
      have hrfinal0 : ∀ s : Q, reachableFinalFullCost A {(s, false)} [] = 1 := by
        intro s
        unfold reachableFinalFullCost reachableFinalLoopFullCost
        simp [stepWordFinal, stepWordFinalFullCost]
      have hsum : ∑ s ∈ Suv, (reachableFinalFullCost A {(s, false)} [] + 2 * n) ≤
          n * (1 + 2 * n) := by
        calc
          ∑ s ∈ Suv, (reachableFinalFullCost A {(s, false)} [] + 2 * n)
            = ∑ _s ∈ Suv, (1 + 2 * n) := Finset.sum_congr rfl fun s _ => by rw [hrfinal0 s]
          _ = Suv.card * (1 + 2 * n) := by simp
          _ ≤ n * (1 + 2 * n) := Nat.mul_le_mul_right _ hSuv
      have hconst : n + Su.card + (Su.card + R.card) + n * (1 + 2 * n) ≤
          32 * n ^ 3 * (m + 1) * 1 := by
        have : n + Su.card + (Su.card + R.card) + n * (1 + 2 * n) ≤ 5 * n + 2 * n ^ 2 := by
          nlinarith
        nlinarith
      calc
        n + stepWordFullCost A init u + reachableFullCost A Su [] + (Su.card + R.card) +
            ∑ s ∈ Suv, (reachableFinalFullCost A {(s, false)} [] + 2 * n)
          ≤ 32 * n ^ 3 * (m + 1) * u.length + 32 * n ^ 3 * (m + 1) * 1 := by
            rw [hreach0]
            omega
        _ = 32 * n ^ 3 * (m + 1) * (u.length + 1) := by ring
        _ = 32 * n ^ 3 * (m + 1) * l := by rw [hl_eq, List.length_nil, Nat.add_zero]
    · have h2 : reachableFullCost A Su v ≤ 8 * n ^ 2 * (m + 1) * v.length :=
        reachableFullCost_le A Su hv
      have h2' : reachableFullCost A Su v ≤ 8 * n ^ 3 * (m + 1) * v.length := by
        calc
          reachableFullCost A Su v ≤ 8 * n ^ 2 * (m + 1) * v.length := h2
          _ ≤ 8 * n ^ 3 * (m + 1) * v.length := by nlinarith
      have h3 : ∑ s ∈ Suv, (reachableFinalFullCost A {(s, false)} v + 2 * n) ≤
          n * (24 * n ^ 2 * (m + 1) * v.length + 2 * n) := by
        calc
          ∑ s ∈ Suv, (reachableFinalFullCost A {(s, false)} v + 2 * n)
            ≤ ∑ _s ∈ Suv, (24 * n ^ 2 * (m + 1) * v.length + 2 * n) :=
              Finset.sum_le_sum fun s _ =>
                Nat.add_le_add_right (reachableFinalFullCost_le A {(s, false)} hv) _
          _ = Suv.card * (24 * n ^ 2 * (m + 1) * v.length + 2 * n) := by simp
          _ ≤ n * (24 * n ^ 2 * (m + 1) * v.length + 2 * n) := Nat.mul_le_mul_right _ hSuv
      have hconst : n + Su.card + R.card + 2 * n ^ 2 ≤ 32 * n ^ 3 * (m + 1) * 1 := by
        have : n + Su.card + R.card + 2 * n ^ 2 ≤ 3 * n + 2 * n ^ 2 := by omega
        nlinarith
      calc
        n + stepWordFullCost A init u + reachableFullCost A Su v + (Su.card + R.card) +
            ∑ s ∈ Suv, (reachableFinalFullCost A {(s, false)} v + 2 * n)
          ≤ 32 * n ^ 3 * (m + 1) * u.length + 8 * n ^ 3 * (m + 1) * v.length +
              (24 * n ^ 3 * (m + 1) * v.length + 2 * n ^ 2) + (n + Su.card + R.card) := by
            have h3' : n * (24 * n ^ 2 * (m + 1) * v.length + 2 * n) =
                24 * n ^ 3 * (m + 1) * v.length + 2 * n ^ 2 := by ring
            omega
        _ ≤ 32 * n ^ 3 * (m + 1) * u.length + 32 * n ^ 3 * (m + 1) * v.length +
              32 * n ^ 3 * (m + 1) * 1 := by
            have : (8 * n ^ 3 * (m + 1) * v.length + 24 * n ^ 3 * (m + 1) * v.length) =
                32 * n ^ 3 * (m + 1) * v.length := by ring
            omega
        _ = 32 * n ^ 3 * (m + 1) * (u.length + 1 + v.length) := by ring
        _ = 32 * n ^ 3 * (m + 1) * l := by rw [hl_eq]

/-- **Exact `O(n^3 m l)` full operational bound when `1 ≤ numTransitions A` (`main.tex:295`)**:
`nbaMQFullCost A u v ≤ 64 * n^3 * m * l`. -/
theorem nbaMQFullCost_le_of_pos_transitions [DecidableEq Q] [Fintype Sym] (A : NA.Buchi Q Sym)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ p a, DecidablePred (A.Tr p a)] (hm : 1 ≤ numTransitions A) (u v : List Sym) :
    nbaMQFullCost A u v ≤
      64 * (Fintype.card Q) ^ 3 * numTransitions A * (dollarWord u v).length := by
  have h := nbaMQFullCost_le A u v
  have hm2 : numTransitions A + 1 ≤ 2 * numTransitions A := by omega
  calc
    nbaMQFullCost A u v
      ≤ 32 * (Fintype.card Q) ^ 3 * (numTransitions A + 1) * (dollarWord u v).length := h
    _ ≤ 32 * (Fintype.card Q) ^ 3 * (2 * numTransitions A) * (dollarWord u v).length := by
        gcongr
    _ = 64 * (Fintype.card Q) ^ 3 * numTransitions A * (dollarWord u v).length := by ring

end NBAMQAlgorithm

/-! ### Concrete Non-Degenerate Witness: Nondeterministic NBA for `(a + b)^* b^ω` -/

section NBAWitness

/-- The canonical 2-state nondeterministic Büchi automaton for `(a + b)^* b^ω` (not recognizable
by any DBA): `0 --a--> 0`, `0 --b--> 0`, `0 --b--> 1`, `1 --b--> 1`, `start = {0}`,
`accept = {1}`. -/
def nondetNBAWitness : NA.Buchi (Fin 2) ExampleSym where
  Tr q x q' :=
    (q = 0 ∧ x = .a ∧ q' = 0) ∨ (q = 0 ∧ x = .b) ∨ (q = 1 ∧ x = .b ∧ q' = 1)
  start := {0}
  accept := {1}

/-- Decidability of `nondetNBAWitness.start`. -/
local instance instDecidableStartWitness : DecidablePred (· ∈ nondetNBAWitness.start) :=
  fun q => inferInstanceAs (Decidable (q = 0))

/-- Decidability of `nondetNBAWitness.accept`. -/
local instance instDecidableAcceptWitness : DecidablePred (· ∈ nondetNBAWitness.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- Decidability of `nondetNBAWitness.Tr`. -/
local instance instDecidableTrWitness (q : Fin 2) (x : ExampleSym) :
    DecidablePred (nondetNBAWitness.Tr q x) :=
  fun q' => inferInstanceAs (Decidable
    ((q = 0 ∧ x = .a ∧ q' = 0) ∨ (q = 0 ∧ x = .b) ∨ (q = 1 ∧ x = .b ∧ q' = 1)))

/-- `nondetNBAWitness` is genuinely nondeterministic (`0` has both `0` and `1` as
`b`-successors). -/
theorem nondetNBAWitness_not_deterministic : ¬ nondetNBAWitness.Deterministic := by
  intro hdet
  have h0 : nondetNBAWitness.Tr 0 .b 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h1 : nondetNBAWitness.Tr 0 .b 1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have heq : (0 : Fin 2) = 1 := LTS.Deterministic.eq_of_tr h0 h1
  exact absurd heq (by decide)

private theorem nondetNBAWitness_exec_from_one {s q : Fin 2} {w : List ExampleSym}
    {ss : List (Fin 2)} (hex : nondetNBAWitness.Execution s w q ss) (hs : s = 1) : q = 1 := by
  induction hex with
  | refl => exact hs
  | stepL htr _ ih =>
    subst hs
    rcases htr with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, rfl⟩
    · simp at h0
    · simp at h0
    · exact ih rfl

private theorem nondetNBAWitness_one_mem_imp_end {s q : Fin 2} {w : List ExampleSym}
    {ss : List (Fin 2)} (hex : nondetNBAWitness.Execution s w q ss) (h : (1 : Fin 2) ∈ ss) :
    q = 1 := by
  induction hex with
  | refl =>
    simpa [eq_comm] using h
  | stepL htr hex' ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · rcases htr with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, rfl⟩
      · simp at h0
      · simp at h0
      · exact nondetNBAWitness_exec_from_one hex' rfl
    · exact ih hmem

/-- Concrete execution witness of Algorithm 1 on `nondetNBAWitness`: `nbaMQ` accepts `a $ b`
(certifying `a b^ω ∈ language nondetNBAWitness`), rejects `a $ ab` (certifying
`a (ab)^ω ∉ language nondetNBAWitness`), and counts `m = 4` transitions. -/
theorem nondetNBAWitness_algorithm1_demo :
    nbaMQ nondetNBAWitness [ExampleSym.a] [ExampleSym.b] = true ∧
    ultimatelyPeriodic [ExampleSym.a] [ExampleSym.b] (by simp) ∈
      ωAcceptor.language nondetNBAWitness ∧
    nbaMQ nondetNBAWitness [ExampleSym.a] [ExampleSym.a, ExampleSym.b] = false ∧
    ultimatelyPeriodic [ExampleSym.a] [ExampleSym.a, ExampleSym.b] (by simp) ∉
      ωAcceptor.language nondetNBAWitness ∧
    numTransitions nondetNBAWitness = 4 := by
  have hacc : ultimatelyPeriodic [ExampleSym.a] [ExampleSym.b] (by simp) ∈
      ωAcceptor.language nondetNBAWitness := by
    rw [buchi_accepts_ultimatelyPeriodic_iff_lasso]
    refine ⟨1, 1, 1, le_rfl, ⟨0, rfl, ?_⟩, [1, 1], ?_, 1, by simp, rfl⟩
    · simp only [repeatWord_succ, repeatWord_zero, List.append_nil, List.cons_append,
        List.nil_append]
      exact LTS.MTr.stepL (Or.inl ⟨rfl, rfl, rfl⟩)
        (LTS.MTr.stepL (Or.inr (Or.inl ⟨rfl, rfl⟩)) LTS.MTr.refl)
    · simp only [repeatWord_succ, repeatWord_zero, List.append_nil]
      exact LTS.Execution.stepL (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (LTS.Execution.refl 1)
  have hrej : ultimatelyPeriodic [ExampleSym.a] [ExampleSym.a, ExampleSym.b] (by simp) ∉
      ωAcceptor.language nondetNBAWitness := by
    rw [buchi_accepts_ultimatelyPeriodic_iff_lasso]
    rintro ⟨s, k, m, hm1, _, ss, hex, r, hr, haccr⟩
    have hr1 : r = 1 := haccr
    subst hr1
    have hs1 : s = 1 := nondetNBAWitness_one_mem_imp_end hex (List.mem_of_mem_tail hr)
    subst hs1
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [repeatWord_succ, List.cons_append] at hex
    cases hex with
    | stepL htr _ =>
      rcases htr with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hba, _⟩
      · simp at h0
      · simp at h0
      · cases hba
  have hmq_acc : nbaMQ nondetNBAWitness [ExampleSym.a] [ExampleSym.b] = true :=
    (nbaMQ_eq_true_iff nondetNBAWitness [ExampleSym.a] [ExampleSym.b] (by simp)).mpr hacc
  have hmq_rej : nbaMQ nondetNBAWitness [ExampleSym.a] [ExampleSym.a, ExampleSym.b] = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    exact hrej ((nbaMQ_eq_true_iff nondetNBAWitness [ExampleSym.a]
      [ExampleSym.a, ExampleSym.b] (by simp)).mp htrue)
  exact ⟨hmq_acc, hacc, hmq_rej, hrej, by decide⟩

end NBAWitness

attribute [nolint defsWithUnderscore]
  nbaTransitions numTransitions stepChar stepWord reachableLoop reachable
  stepCharFinal stepWordFinal reachableFinalLoop reachableFinal nbaMQ
  stepWordCost reachableLoopCost reachableCost
  stepWordFinalCost reachableFinalLoopCost reachableFinalCost nbaMQCost
  stepWordFullCost reachableLoopFullCost reachableFullCost
  stepWordFinalFullCost reachableFinalLoopFullCost reachableFinalFullCost nbaMQFullCost
  nondetNBAWitness instDecidableStartWitness instDecidableAcceptWitness instDecidableTrWitness

end Papers.arxiv_2301_04077
