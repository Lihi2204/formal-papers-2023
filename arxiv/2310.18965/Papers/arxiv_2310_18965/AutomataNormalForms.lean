module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Yamakami, "Power of Counting by
   Nonuniform Families of Polynomial-Size Finite Automata", arXiv:2310.18965,
   https://arxiv.org/abs/2310.18965, DOI: https://doi.org/10.1016/j.ic.2025.105372. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18965.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Automata Normal Forms

This module formalizes the foundational 1nfa normal-form transformations from Section 2.2 of
`arXiv:2310.18965`:

* Delayed-halting normal form preserving both `#M(x)` and `#M̄(x)`.
* **Lemma 2.1 (`lemma_2_1_branching_normal_form`)**: branching normal form for solving any promise
  problem with `sc(N) ≤ 3 * sc(M) + 1`.
* Counting-preserving power-of-two branching normal form (`toCountingBranchingNormalForm`) and
  even-factor gap-doubling branching normal form (`toGapDoublingBNF`).
-/

public section

open Finset

namespace Papers.arxiv_2310_18965

/-! ### 1. Helper for exact-cardinality Finset padding -/

private def padFinset {α : Type*} [DecidableEq α] (s : Finset α) (c : ℕ) :
    Finset (α ⊕ Fin c) :=
  s.image Sum.inl ∪ (Finset.univ.filter fun i : Fin c ↦ i.val < c - s.card).image Sum.inr

private lemma card_padFinset {α : Type*} [DecidableEq α] (s : Finset α) {c : ℕ}
    (hs : s.card ≤ c) : (padFinset s c).card = c := by
  have hdisj : Disjoint (s.image Sum.inl)
      ((Finset.univ.filter fun i : Fin c ↦ i.val < c - s.card).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    cases h
  rw [padFinset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]
  have hflt : (Finset.univ.filter fun i : Fin c ↦ i.val < c - s.card).card = c - s.card := by
    conv_rhs => rw [← Finset.card_range (c - s.card)]
    refine Finset.card_bij (fun (i : Fin c) _ ↦ i.val) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij; exact Fin.ext hij
    · intro k hk
      have hkc : k < c - s.card := Finset.mem_range.mp hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkc⟩, rfl⟩
  rw [hflt]
  omega

private lemma mem_padFinset_inl {α : Type*} [DecidableEq α] {s : Finset α} {c : ℕ} {a : α} :
    Sum.inl a ∈ padFinset s c ↔ a ∈ s := by
  simp [padFinset]

private lemma mem_padFinset_inr {α : Type*} [DecidableEq α] {s : Finset α} {c : ℕ} {i : Fin c} :
    Sum.inr i ∈ padFinset s c ↔ i.val < c - s.card := by
  simp [padFinset]

/-! ### 2. Delayed-halting normal form -/

private def delayedDelta {Sym : Type*} (M : OneNFA Sym) :
    Fin M.numStates ⊕ Fin M.numStates → Endmarked Sym →
      Finset (Fin M.numStates ⊕ Fin M.numStates) := fun s a ↦
  match s with
  | Sum.inr _ => ∅
  | Sum.inl q =>
    if q ∈ M.acc ∨ q ∈ M.rej then
      match a with
      | .right => {Sum.inr q}
      | _ => {Sum.inl q}
    else
      match a with
      | .right => ((M.delta q .right).filter (fun q' ↦ q' ∈ M.acc ∨ q' ∈ M.rej)).image Sum.inr
      | _ => (M.delta q a).image Sum.inl

/-- Delayed-halting normal form of a 1nfa `M`: all computation paths wait until reading the right
endmarker `◁` before entering a halting state, while preserving both `acceptCount` and
`rejectCount` on every input `x`. -/
noncomputable def OneNFA.toDelayedHalting {Sym : Type*} (M : OneNFA Sym) : OneNFA Sym :=
  OneNFA.ofFintype (Sum.inl M.start)
    (M.acc.image Sum.inr) (M.rej.image Sum.inr)
    (by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨q1, hq1, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨q2, hq2, heq⟩
      have h := Sum.inr.inj heq; subst h
      exact Finset.disjoint_left.mp M.disjoint_acc_rej hq1 hq2)
    (delayedDelta M)

lemma OneNFA.sc_toDelayedHalting {Sym : Type*} (M : OneNFA Sym) :
    M.toDelayedHalting.sc = 2 * M.sc := by
  rw [toDelayedHalting, OneNFA.sc_ofFintype, OneNFA.sc_eq_numStates, Fintype.card_sum,
    Fintype.card_fin]
  ring

private lemma nfaCountFrom_delayed_aux {Sym : Type*} (M : OneNFA Sym)
    (target : Finset (Fin M.numStates)) (w : List (Endmarked Sym))
    (hw_ne : w ≠ []) (hw_last : w.getLast hw_ne = Endmarked.right)
    (hw_init : ∀ a ∈ w.dropLast, a ≠ Endmarked.right) (q : Fin M.numStates) :
    nfaCountFrom (M.acc.image Sum.inr) (M.rej.image Sum.inr)
      (fun s a ↦ match s with
        | Sum.inr _ => ∅
        | Sum.inl q =>
          if q ∈ M.acc ∨ q ∈ M.rej then
            match a with
            | .right => {Sum.inr q}
            | _ => {Sum.inl q}
          else
            match a with
            | .right =>
              ((M.delta q .right).filter (fun q' ↦ q' ∈ M.acc ∨ q' ∈ M.rej)).image Sum.inr
            | _ => (M.delta q a).image Sum.inl)
      (target.image Sum.inr) (Sum.inl q) w =
    nfaCountFrom M.acc M.rej M.delta target q w := by
  induction w generalizing q with
  | nil => exact absurd rfl hw_ne
  | cons a ws ih =>
    have hnot_halt : (Sum.inl q : Fin M.numStates ⊕ Fin M.numStates) ∉ M.acc.image Sum.inr ∧
        (Sum.inl q : Fin M.numStates ⊕ Fin M.numStates) ∉ M.rej.image Sum.inr := by
      simp
    rw [nfaCountFrom_cons_of_not_halt hnot_halt.1 hnot_halt.2]
    cases ws with
    | nil =>
      have ha : a = Endmarked.right := by simpa using hw_last
      subst ha
      by_cases hq : q ∈ M.acc ∨ q ∈ M.rej
      · simp only [hq, ↓reduceIte, Finset.sum_singleton]
        have hmem : (Sum.inr q : Fin M.numStates ⊕ Fin M.numStates) ∈ M.acc.image Sum.inr ∨
            (Sum.inr q : Fin M.numStates ⊕ Fin M.numStates) ∈ M.rej.image Sum.inr := by
          simpa using hq
        rw [nfaCountFrom_of_mem_halt hmem, nfaCountFrom_of_mem_halt hq]
        simp
      · simp only [hq, ↓reduceIte]
        rw [Finset.sum_image (by intro x _ y _ h; exact Sum.inr.inj h)]
        rw [nfaCountFrom_cons_of_not_halt (fun h ↦ hq (Or.inl h)) (fun h ↦ hq (Or.inr h))]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [nfaCountFrom_nil_eq, nfaCountFrom_nil_eq]
        by_cases hq' : q' ∈ M.acc ∨ q' ∈ M.rej
        · simp [hq']
        · simp [hq']
    | cons b bs =>
      have ha : a ≠ Endmarked.right := hw_init a (by simp)
      have hws_ne : b :: bs ≠ [] := List.cons_ne_nil b bs
      have hws_last : (b :: bs).getLast hws_ne = Endmarked.right := by
        simpa [List.getLast_cons hws_ne] using hw_last
      have hws_init : ∀ x ∈ (b :: bs).dropLast, x ≠ Endmarked.right := by
        intro x hx
        exact hw_init x (by simp [hx])
      by_cases hq : q ∈ M.acc ∨ q ∈ M.rej
      · simp only [hq, ↓reduceIte, Finset.sum_singleton]
        rw [ih hws_ne hws_last hws_init q]
        rcases hq with hqa | hqr
        · rw [nfaCountFrom_of_mem_acc hqa, nfaCountFrom_of_mem_acc hqa]
        · rw [nfaCountFrom_of_mem_rej hqr, nfaCountFrom_of_mem_rej hqr]
      · simp only [hq, ↓reduceIte]
        rw [Finset.sum_image (by intro x _ y _ h; exact Sum.inl.inj h)]
        rw [nfaCountFrom_cons_of_not_halt (fun h ↦ hq (Or.inl h)) (fun h ↦ hq (Or.inr h))]
        exact Finset.sum_congr rfl fun q' _ ↦ ih hws_ne hws_last hws_init q'

lemma OneNFA.acceptCount_toDelayedHalting {Sym : Type*} (M : OneNFA Sym) (x : List Sym) :
    M.toDelayedHalting.acceptCount x = M.acceptCount x := by
  rw [toDelayedHalting, acceptCount_ofFintype, OneNFA.acceptCount_eq_nfaCountFrom]
  exact nfaCountFrom_delayed_aux M M.acc
    (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
    (fun _ ha ↦ endmarked_dropLast_ne_right x ha) M.start

lemma OneNFA.rejectCount_toDelayedHalting {Sym : Type*} (M : OneNFA Sym) (x : List Sym) :
    M.toDelayedHalting.rejectCount x = M.rejectCount x := by
  rw [toDelayedHalting, rejectCount_ofFintype, OneNFA.rejectCount_eq_nfaCountFrom]
  exact nfaCountFrom_delayed_aux M M.rej
    (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
    (fun _ ha ↦ endmarked_dropLast_ne_right x ha) M.start

lemma OneNFA.toDelayedHalting_start_not_halt {Sym : Type*} (M : OneNFA Sym) :
    M.toDelayedHalting.start ∉ M.toDelayedHalting.acc ∧
    M.toDelayedHalting.start ∉ M.toDelayedHalting.rej := by
  rw [toDelayedHalting, start_ofFintype]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (mem_acc_ofFintype_iff _ _ _ _ _ _).mp h
    simp at h'
  · have h' := (mem_rej_ofFintype_iff _ _ _ _ _ _).mp h
    simp at h'

lemma OneNFA.toDelayedHalting_delta_left_not_halt {Sym : Type*} (M : OneNFA Sym)
    {r : Fin M.toDelayedHalting.numStates}
    (hr : r ∈ M.toDelayedHalting.delta M.toDelayedHalting.start .left) :
    r ∉ M.toDelayedHalting.acc ∧ r ∉ M.toDelayedHalting.rej := by
  revert r hr
  rw [toDelayedHalting]
  intro r hr
  rw [start_ofFintype] at hr
  have hr' := (mem_delta_ofFintype_iff _ _ _ _ _ _ _ _).mp hr
  simp only [Equiv.symm_apply_apply, delayedDelta] at hr'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (mem_acc_ofFintype_iff _ _ _ _ _ _).mp h
    split_ifs at hr'
    · simp only [Finset.mem_singleton] at hr'; rw [hr'] at h'; simp at h'
    · rcases Finset.mem_image.mp hr' with ⟨q', _, hq'⟩; rw [← hq'] at h'; simp at h'
  · have h' := (mem_rej_ofFintype_iff _ _ _ _ _ _).mp h
    split_ifs at hr'
    · simp only [Finset.mem_singleton] at hr'; rw [hr'] at h'; simp at h'
    · rcases Finset.mem_image.mp hr' with ⟨q', _, hq'⟩; rw [← hq'] at h'; simp at h'

lemma OneNFA.toDelayedHalting_delta_sym_not_halt {Sym : Type*} (M : OneNFA Sym)
    {q r : Fin M.toDelayedHalting.numStates}
    (a : Sym) (hr : r ∈ M.toDelayedHalting.delta q (.sym a)) :
    r ∉ M.toDelayedHalting.acc ∧ r ∉ M.toDelayedHalting.rej := by
  revert q r hr
  rw [toDelayedHalting]
  intro q r hr
  have hr' := (mem_delta_ofFintype_iff _ _ _ _ _ _ _ _).mp hr
  cases hq : (Fintype.equivFin (Fin M.numStates ⊕ Fin M.numStates)).symm q with
  | inr _ => simp [delayedDelta, hq] at hr'
  | inl q₀ =>
    rw [hq] at hr'
    dsimp only [delayedDelta] at hr'
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := (mem_acc_ofFintype_iff _ _ _ _ _ _).mp h
      split_ifs at hr'
      · simp only [Finset.mem_singleton] at hr'; rw [hr'] at h'; simp at h'
      · rcases Finset.mem_image.mp hr' with ⟨q', _, hq'⟩; rw [← hq'] at h'; simp at h'
    · have h' := (mem_rej_ofFintype_iff _ _ _ _ _ _).mp h
      split_ifs at hr'
      · simp only [Finset.mem_singleton] at hr'; rw [hr'] at h'; simp at h'
      · rcases Finset.mem_image.mp hr' with ⟨q', _, hq'⟩; rw [← hq'] at h'; simp at h'

/-! ### 3. Lemma 2.1: Branching Normal Form -/

/-- **Lemma 2.1 (`\label{branching-normal-form}`, line 646)**: Every 1nfa `M` solving a promise
problem `Q` admits an equivalent 1nfa `N` in branching normal form with
`sc(N) ≤ 3 * sc(M) + 1`. -/
theorem lemma_2_1_branching_normal_form {Sym : Type*} (M : OneNFA Sym)
    (Q : Cslib.Complexity.PromiseProblem (List Sym)) (hM : M.Solves Q) :
    ∃ (N : OneNFA Sym) (c : ℕ), N.InBranchingNormalForm c ∧ N.Solves Q ∧ N.sc ≤ 3 * M.sc + 1 := by
  have hsc_pos : 1 ≤ M.numStates := Fin.pos M.start
  by_cases hacc : M.acc = ∅
  · -- When M has no accepting states, #M(x) = 0 for all x, so Q.yes = ∅; a 2-state c=1 BNF works.
    let N : OneNFA Sym :=
      { numStates := 2
        start := 0
        acc := ∅
        rej := {1}
        disjoint_acc_rej := Finset.disjoint_empty_left _
        delta := fun q a ↦
          if q = 0 then match a with | .right => {1} | _ => {0}
          else ∅ }
    have hN_bnf : N.InBranchingNormalForm 1 := by
      refine ⟨Nat.one_pos, ?_, ?_⟩
      · intro q _ hqr a
        have hq0 : q = 0 := by
          fin_cases q
          · rfl
          · exact absurd (Finset.mem_singleton_self _) hqr
        subst hq0; cases a <;> simp [N]
      · intro x
        have hcnt : ∀ (w : List (Endmarked Sym)) (hw : w ≠ []),
            w.getLast hw = Endmarked.right →
            (∀ a ∈ w.dropLast, a ≠ Endmarked.right) →
            nfaCountFrom N.acc N.rej N.delta N.acc 0 w = 0 ∧
            nfaCountFrom N.acc N.rej N.delta N.rej 0 w = 1 := by
          intro w
          induction w with
          | nil => intro h; exact absurd rfl h
          | cons a ws ih =>
            intro _ hlast hinit
            cases ws with
            | nil =>
              have ha : a = Endmarked.right := by simpa using hlast
              subst ha
              have h0acc : (0 : Fin 2) ∉ N.acc := by simp [N]
              have h0rej : (0 : Fin 2) ∉ N.rej := by simp [N]
              rw [nfaCountFrom_cons_of_not_halt h0acc h0rej,
                nfaCountFrom_cons_of_not_halt h0acc h0rej]
              simp only [N, ↓reduceIte, Finset.sum_singleton, nfaCountFrom_nil_eq]
              simp
            | cons b bs =>
              have ha : a ≠ Endmarked.right := hinit a (by simp)
              have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
              have hlast' : (b :: bs).getLast hne = Endmarked.right := by
                simpa [List.getLast_cons hne] using hlast
              have hinit' : ∀ y ∈ (b :: bs).dropLast, y ≠ Endmarked.right := fun y hy ↦
                hinit y (by simp [hy])
              have h0acc : (0 : Fin 2) ∉ N.acc := by simp [N]
              have h0rej : (0 : Fin 2) ∉ N.rej := by simp [N]
              rw [nfaCountFrom_cons_of_not_halt h0acc h0rej,
                nfaCountFrom_cons_of_not_halt h0acc h0rej]
              simp only [N, ↓reduceIte, Finset.sum_singleton]
              exact ih hne hlast' hinit'
        have hr := hcnt (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
          (fun _ ha ↦ endmarked_dropLast_ne_right x ha)
        rw [OneNFA.acceptCount_eq_nfaCountFrom, OneNFA.rejectCount_eq_nfaCountFrom]
        change nfaCountFrom N.acc N.rej N.delta N.acc 0 (endmarked x) +
            nfaCountFrom N.acc N.rej N.delta N.rej 0 (endmarked x) = 1 ^ (x.length + 2)
        rw [hr.1, hr.2, zero_add, one_pow]
    have hM0 : ∀ x, M.acceptCount x = 0 := by
      intro x
      rw [OneNFA.acceptCount_eq_nfaCountFrom, hacc]
      exact nfaCountFrom_eq_zero_of_target_empty ∅ M.rej M.delta M.start (endmarked x)
    refine ⟨N, 1, hN_bnf, ⟨fun x hx ↦ ?_, fun x _ ↦ ?_⟩, ?_⟩
    · have := hM.1 x hx; rw [hM0 x] at this; omega
    · rw [OneNFA.acceptCount_eq_nfaCountFrom]
      exact nfaCountFrom_eq_zero_of_target_empty N.acc N.rej N.delta N.start (endmarked x)
    · rw [OneNFA.sc_eq_numStates, OneNFA.sc_eq_numStates]
      change 2 ≤ 3 * M.numStates + 1; omega
  · -- Main case: M.acc is nonempty, so |Q_int| ≤ |Q| - 1.
    let Qint : Finset (Fin M.numStates) :=
      Finset.univ.filter fun q ↦ q ∉ M.acc ∧ q ∉ M.rej
    obtain ⟨qa0, hqa0⟩ := Finset.nonempty_iff_ne_empty.mpr hacc
    have hQint_le : Qint.card + 1 ≤ M.numStates := by
      have hsub : insert qa0 Qint ⊆ Finset.univ := Finset.subset_univ _
      have hnot : qa0 ∉ Qint := by simp [Qint, hqa0]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    let c : ℕ := M.numStates
    have hc_pos : 0 < c := hsc_pos
    have hdelta_le : ∀ q ∈ Qint, ∀ a, (M.delta q a).card ≤ c := fun q _ a ↦
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    -- State type: (Q_int ⊕ Unit) ⊕ Fin c (dead wait) ⊕ (Unit ⊕ Fin c) (halting)
    let NonHalt := (Subtype (· ∈ Qint) ⊕ Unit) ⊕ Fin c
    let Halt := Unit ⊕ Fin c
    let QN := NonHalt ⊕ Halt
    let pAccWait : QN := Sum.inl (Sum.inl (Sum.inr ()))
    let pDead : Fin c → QN := fun i ↦ Sum.inl (Sum.inr i)
    let pAcc : QN := Sum.inr (Sum.inl ())
    let pRej : Fin c → QN := fun i ↦ Sum.inr (Sum.inr i)
    let startN : QN :=
      if h : M.start ∈ Qint then Sum.inl (Sum.inl (Sum.inl ⟨M.start, h⟩))
      else if M.start ∈ M.acc then pAccWait
      else pDead ⟨0, hc_pos⟩
    let liveNext (q : Fin M.numStates) (a : Endmarked Sym) : Finset (Subtype (· ∈ Qint) ⊕ Unit) :=
      ((M.delta q a).filter (· ∈ Qint)).attach.image (fun x ↦
        Sum.inl ⟨x.1, (Finset.mem_filter.mp x.2).2⟩) ∪
      if ((M.delta q a) ∩ M.acc).Nonempty then {Sum.inr ()} else ∅
    have hlive_le : ∀ q ∈ Qint, ∀ a, (liveNext q a).card ≤ c := by
      intro q hq a
      have h1 : (liveNext q a).card ≤
          ((M.delta q a).filter (· ∈ Qint)).card +
            (if ((M.delta q a) ∩ M.acc).Nonempty then 1 else 0) := by
        refine (Finset.card_union_le _ _).trans ?_
        have hca : (((M.delta q a).filter (· ∈ Qint)).attach.image
            (fun x ↦ (Sum.inl ⟨x.1, (Finset.mem_filter.mp x.2).2⟩ :
              Subtype (· ∈ Qint) ⊕ Unit))).card ≤
            ((M.delta q a).filter (· ∈ Qint)).card := by
          refine (Finset.card_image_le).trans ?_
          rw [Finset.card_attach]
        have hcb : (if ((M.delta q a) ∩ M.acc).Nonempty then ({Sum.inr ()} :
            Finset (Subtype (· ∈ Qint) ⊕ Unit)) else ∅).card ≤
            (if ((M.delta q a) ∩ M.acc).Nonempty then 1 else 0) := by
          split_ifs <;> simp
        exact Nat.add_le_add hca hcb
      have h2 : ((M.delta q a).filter (· ∈ Qint)).card +
          (if ((M.delta q a) ∩ M.acc).Nonempty then 1 else 0) ≤ (M.delta q a).card := by
        split_ifs with hne
        · obtain ⟨r, hr⟩ := hne
          rcases Finset.mem_inter.mp hr with ⟨hrd, hra⟩
          have hsub : insert r ((M.delta q a).filter (· ∈ Qint)) ⊆ M.delta q a := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzf
            · exact hrd
            · exact (Finset.mem_filter.mp hzf).1
          have hnot : r ∉ (M.delta q a).filter (· ∈ Qint) := by
            simp [Qint, hra]
          have hle := Finset.card_le_card hsub
          rwa [Finset.card_insert_of_notMem hnot] at hle
        · rw [add_zero]; exact Finset.card_filter_le _ _
      exact (h1.trans h2).trans (hdelta_le q hq a)
    let deltaN : QN → Endmarked Sym → Finset QN := fun s a ↦
      match s with
      | Sum.inr _ => ∅
      | Sum.inl nh =>
        match a with
        | .right =>
          match nh with
          | Sum.inl (Sum.inl q) =>
            let s0 : Finset Unit := if ((M.delta q.1 .right) ∩ M.acc).Nonempty then {()} else ∅
            (padFinset s0 c).map ⟨Sum.inr, Sum.inr_injective⟩
          | Sum.inl (Sum.inr ()) =>
            (padFinset ({()} : Finset Unit) c).map ⟨Sum.inr, Sum.inr_injective⟩
          | Sum.inr _ =>
            (padFinset (∅ : Finset Unit) c).map ⟨Sum.inr, Sum.inr_injective⟩
        | _ =>
          match nh with
          | Sum.inl (Sum.inl q) =>
            (padFinset (liveNext q.1 a) c).map ⟨Sum.inl, Sum.inl_injective⟩
          | Sum.inl (Sum.inr ()) =>
            (padFinset ({Sum.inr ()} : Finset (Subtype (· ∈ Qint) ⊕ Unit)) c).map
              ⟨Sum.inl, Sum.inl_injective⟩
          | Sum.inr _ =>
            (padFinset (∅ : Finset (Subtype (· ∈ Qint) ⊕ Unit)) c).map
              ⟨Sum.inl, Sum.inl_injective⟩
    let accN : Finset QN := {pAcc}
    let rejN : Finset QN := Finset.univ.image pRej
    have hdisjN : Disjoint accN rejN := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hx1' : x = pAcc := Finset.mem_singleton.mp hx1
      subst hx1'
      rcases Finset.mem_image.mp hx2 with ⟨i, _, hi⟩
      have hi' := Sum.inr.inj hi
      cases hi'
    let N := OneNFA.ofFintype startN accN rejN hdisjN deltaN
    have hcard_deltaN : ∀ nh : NonHalt, ∀ a : Endmarked Sym, (deltaN (Sum.inl nh) a).card = c := by
      intro nh a
      cases a with
      | right =>
        rcases nh with (q | ⟨⟩) | i
        · simp only [deltaN, Finset.card_map]
          exact card_padFinset _ (by
            split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty] <;> omega)
        · simp only [deltaN, Finset.card_map]
          exact card_padFinset _ (by simp only [Finset.card_singleton]; omega)
        · simp only [deltaN, Finset.card_map]
          exact card_padFinset _ (by simp)
      | left =>
        rcases nh with (q | ⟨⟩) | i
        · simp only [deltaN, Finset.card_map]
          exact card_padFinset _ (hlive_le q.1 q.2 .left)
        · simp only [deltaN, Finset.card_map]
          exact card_padFinset _ (by simp only [Finset.card_singleton]; omega)
        · simp only [deltaN, Finset.card_map]
          exact card_padFinset _ (by simp)
      | sym s =>
        rcases nh with (q | ⟨⟩) | i
        · simp only [deltaN, Finset.card_map]
          exact card_padFinset _ (hlive_le q.1 q.2 (.sym s))
        · simp only [deltaN, Finset.card_map]
          exact card_padFinset _ (by simp only [Finset.card_singleton]; omega)
        · simp only [deltaN, Finset.card_map]
          exact card_padFinset _ (by simp)
    -- Step-by-step invariant for N: total paths = c^{|w|}, acc > 0 ↔ M accepts.
    have hN_paths : ∀ (w : List (Endmarked Sym)) (hw : w ≠ []),
        w.getLast hw = Endmarked.right →
        (∀ a ∈ w.dropLast, a ≠ Endmarked.right) →
        (∀ nh : NonHalt,
          nfaCountFrom accN rejN deltaN accN (Sum.inl nh) w +
          nfaCountFrom accN rejN deltaN rejN (Sum.inl nh) w = c ^ w.length) ∧
        (∀ q : Subtype (· ∈ Qint),
          0 < nfaCountFrom accN rejN deltaN accN (Sum.inl (Sum.inl (Sum.inl q))) w ↔
            0 < nfaCountFrom M.acc M.rej M.delta M.acc q.1 w) ∧
        (0 < nfaCountFrom accN rejN deltaN accN pAccWait w) ∧
        (∀ i : Fin c, nfaCountFrom accN rejN deltaN accN (pDead i) w = 0) := by
      intro w
      induction w with
      | nil => intro h; exact absurd rfl h
      | cons a ws ih =>
        intro _ hlast hinit
        have hnh_not_halt : ∀ nh : NonHalt,
            (Sum.inl nh : QN) ∉ accN ∧ (Sum.inl nh : QN) ∉ rejN := by
          intro nh
          refine ⟨?_, ?_⟩
          · simp [accN, pAcc]
          · simp only [rejN, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            intro i hi; cases hi
        cases ws with
        | nil =>
          have ha : a = Endmarked.right := by simpa using hlast
          subst ha
          have h_tot : ∀ nh : NonHalt,
              nfaCountFrom accN rejN deltaN accN (Sum.inl nh) [.right] +
              nfaCountFrom accN rejN deltaN rejN (Sum.inl nh) [.right] = c ^ 1 := by
            intro nh
            rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt nh).1 (hnh_not_halt nh).2,
              nfaCountFrom_cons_of_not_halt (hnh_not_halt nh).1 (hnh_not_halt nh).2,
              ← Finset.sum_add_distrib, pow_one]
            have h1 : ∀ x ∈ deltaN (Sum.inl nh) .right,
                nfaCountFrom accN rejN deltaN accN x [] +
                nfaCountFrom accN rejN deltaN rejN x [] = 1 := by
              intro x hx
              have hxr : ∃ h : Halt, x = Sum.inr h := by
                rcases nh with (q | ⟨⟩) | i <;>
                  simp only [deltaN, Finset.mem_map, Function.Embedding.coeFn_mk] at hx <;>
                  rcases hx with ⟨h, _, rfl⟩ <;> exact ⟨h, rfl⟩
              rcases hxr with ⟨h, rfl⟩
              rcases h with ⟨⟩ | j
              · have hma : pAcc ∈ accN := Finset.mem_singleton_self _
                have hmr : pAcc ∉ rejN := Finset.disjoint_left.mp hdisjN hma
                rw [nfaCountFrom_nil_eq, nfaCountFrom_nil_eq]
                dsimp only [pAcc] at hma hmr; simp [hma, hmr]
              · have hmr : pRej j ∈ rejN := Finset.mem_image_of_mem _ (Finset.mem_univ j)
                have hma : pRej j ∉ accN := Finset.disjoint_right.mp hdisjN hmr
                rw [nfaCountFrom_nil_eq, nfaCountFrom_nil_eq]
                dsimp only [pRej] at hma hmr; simp [hma, hmr]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
              hcard_deltaN nh .right]
          refine ⟨h_tot, ?_, ?_, ?_⟩
          · intro q
            rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt _).1 (hnh_not_halt _).2]
            have hqa : q.1 ∉ M.acc := (Finset.mem_filter.mp q.2).2.1
            have hqr : q.1 ∉ M.rej := (Finset.mem_filter.mp q.2).2.2
            rw [nfaCountFrom_cons_of_not_halt hqa hqr]
            constructor
            · intro hpos
              obtain ⟨x, hx, hxpos⟩ :=
                Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
              simp only [deltaN, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
              rcases hx with ⟨h, hh, rfl⟩
              rcases h with ⟨⟩ | j
              · rw [mem_padFinset_inl] at hh
                split_ifs at hh with hne
                · obtain ⟨r, hr⟩ := hne
                  rcases Finset.mem_inter.mp hr with ⟨hrd, hra⟩
                  refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨r, hrd, ?_⟩
                  rw [nfaCountFrom_of_mem_acc hra]; simp [hra]
                · simp at hh
              · exfalso
                have hmr : pRej j ∈ rejN := Finset.mem_image_of_mem _ (Finset.mem_univ j)
                have hma : pRej j ∉ accN := Finset.disjoint_right.mp hdisjN hmr
                rw [nfaCountFrom_of_mem_rej hmr] at hxpos
                simp [hma] at hxpos
            · intro hpos
              obtain ⟨r, hr, hrpos⟩ :=
                Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
              have hra : r ∈ M.acc := by
                by_contra hna
                rw [nfaCountFrom_nil_eq] at hrpos
                by_cases hrr : r ∈ M.rej <;> simp [hna, hrr] at hrpos
              have hne : ((M.delta q.1 .right) ∩ M.acc).Nonempty :=
                ⟨r, Finset.mem_inter.mpr ⟨hr, hra⟩⟩
              have hmem : pAcc ∈ deltaN (Sum.inl (Sum.inl (Sum.inl q))) .right := by
                simp only [deltaN, Finset.mem_map, Function.Embedding.coeFn_mk]
                exact ⟨Sum.inl (), mem_padFinset_inl.mpr (by simp [hne]), rfl⟩
              refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨pAcc, hmem, ?_⟩
              have hma : pAcc ∈ accN := Finset.mem_singleton_self _
              rw [nfaCountFrom_of_mem_acc hma]
              simp [hma]
          · rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt _).1 (hnh_not_halt _).2]
            have hmem : pAcc ∈ deltaN pAccWait .right := by
              simp only [deltaN, pAccWait, Finset.mem_map, Function.Embedding.coeFn_mk]
              exact ⟨Sum.inl (), mem_padFinset_inl.mpr (Finset.mem_singleton_self _), rfl⟩
            refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨pAcc, hmem, ?_⟩
            have hma : pAcc ∈ accN := Finset.mem_singleton_self _
            rw [nfaCountFrom_of_mem_acc hma]
            simp [hma]
          · intro i
            rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt _).1 (hnh_not_halt _).2]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            simp only [deltaN, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
            rcases hx with ⟨h, hh, rfl⟩
            rcases h with ⟨⟩ | j
            · rw [mem_padFinset_inl] at hh; simp at hh
            · have hmr : pRej j ∈ rejN := Finset.mem_image_of_mem _ (Finset.mem_univ j)
              have hma : pRej j ∉ accN := Finset.disjoint_right.mp hdisjN hmr
              rw [nfaCountFrom_of_mem_rej hmr]; simp [hma]
        | cons b bs =>
          have ha : a ≠ Endmarked.right := hinit a (by simp)
          have hda : ∀ nh : NonHalt, deltaN (Sum.inl nh) a =
              match nh with
              | Sum.inl (Sum.inl q) =>
                (padFinset (liveNext q.1 a) c).map ⟨Sum.inl, Sum.inl_injective⟩
              | Sum.inl (Sum.inr ()) =>
                (padFinset ({Sum.inr ()} : Finset (Subtype (· ∈ Qint) ⊕ Unit)) c).map
                  ⟨Sum.inl, Sum.inl_injective⟩
              | Sum.inr _ =>
                (padFinset (∅ : Finset (Subtype (· ∈ Qint) ⊕ Unit)) c).map
                  ⟨Sum.inl, Sum.inl_injective⟩ := by
            intro nh; cases a with | right => exact absurd rfl ha | left => rfl | sym _ => rfl
          have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
          have hlast' : (b :: bs).getLast hne = Endmarked.right := by
            simpa [List.getLast_cons hne] using hlast
          have hinit' : ∀ y ∈ (b :: bs).dropLast, y ≠ Endmarked.right := fun y hy ↦
            hinit y (by simp [hy])
          rcases ih hne hlast' hinit' with ⟨ih_tot, ih_q, ih_wait, ih_dead⟩
          have h_tot : ∀ nh : NonHalt,
              nfaCountFrom accN rejN deltaN accN (Sum.inl nh) (a :: b :: bs) +
              nfaCountFrom accN rejN deltaN rejN (Sum.inl nh) (a :: b :: bs) =
                c ^ (a :: b :: bs).length := by
            intro nh
            rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt nh).1 (hnh_not_halt nh).2,
              nfaCountFrom_cons_of_not_halt (hnh_not_halt nh).1 (hnh_not_halt nh).2,
              ← Finset.sum_add_distrib]
            have h1 : ∀ x ∈ deltaN (Sum.inl nh) a,
                nfaCountFrom accN rejN deltaN accN x (b :: bs) +
                nfaCountFrom accN rejN deltaN rejN x (b :: bs) = c ^ (b :: bs).length := by
              intro x hx
              have hxnh : ∃ nh' : NonHalt, x = Sum.inl nh' := by
                rw [hda] at hx
                rcases nh with (q | ⟨⟩) | i <;>
                  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx <;>
                  rcases hx with ⟨nh', _, rfl⟩ <;> exact ⟨nh', rfl⟩
              rcases hxnh with ⟨nh', rfl⟩
              exact ih_tot nh'
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hcard_deltaN nh a]
            exact (pow_succ' c (b :: bs).length).symm
          refine ⟨h_tot, ?_, ?_, ?_⟩
          · intro q
            rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt _).1 (hnh_not_halt _).2]
            have hqa : q.1 ∉ M.acc := (Finset.mem_filter.mp q.2).2.1
            have hqr : q.1 ∉ M.rej := (Finset.mem_filter.mp q.2).2.2
            rw [nfaCountFrom_cons_of_not_halt hqa hqr]
            constructor
            · intro hpos
              obtain ⟨x, hx, hxpos⟩ :=
                Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
              rw [hda (Sum.inl (Sum.inl q))] at hx
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
              rcases hx with ⟨nh', hnh', rfl⟩
              rcases nh' with y | j
              · rcases y with r | ⟨⟩
                · rw [mem_padFinset_inl] at hnh'
                  simp only [liveNext, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
                    true_and, Subtype.exists] at hnh'
                  rcases hnh' with ⟨z, hz, heq⟩ | hbad
                  · have hr : z = r.1 := congrArg Subtype.val (Sum.inl.inj heq)
                    subst hr
                    have hzm : r.1 ∈ M.delta q.1 a := (Finset.mem_filter.mp hz).1
                    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨r.1, hzm, ?_⟩
                    exact (ih_q r).mp (Nat.pos_of_ne_zero hxpos)
                  · exfalso; split_ifs at hbad <;> simp at hbad
                · rw [mem_padFinset_inl] at hnh'
                  simp only [liveNext, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
                    true_and, Subtype.exists] at hnh'
                  rcases hnh' with ⟨z, _, heq⟩ | hacc_ne
                  · cases heq
                  · split_ifs at hacc_ne with hne
                    · obtain ⟨r, hr⟩ := hne
                      rcases Finset.mem_inter.mp hr with ⟨hrd, hra⟩
                      refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨r, hrd, ?_⟩
                      rw [nfaCountFrom_of_mem_acc hra]; simp [hra]
                    · simp at hacc_ne
              · exfalso; exact hxpos (ih_dead j)
            · intro hpos
              obtain ⟨r, hr, hrpos⟩ :=
                Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
              by_cases hra : r ∈ M.acc
              · have hne : ((M.delta q.1 a) ∩ M.acc).Nonempty := ⟨r, Finset.mem_inter.mpr ⟨hr, hra⟩⟩
                have hmem : pAccWait ∈ deltaN (Sum.inl (Sum.inl (Sum.inl q))) a := by
                  rw [hda (Sum.inl (Sum.inl q))]
                  simp only [pAccWait, Finset.mem_map, Function.Embedding.coeFn_mk]
                  refine ⟨Sum.inl (Sum.inr ()), mem_padFinset_inl.mpr ?_, rfl⟩
                  simp [liveNext, hne]
                exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨pAccWait, hmem, ih_wait⟩
              · by_cases hrr : r ∈ M.rej
                · exfalso; rw [nfaCountFrom_of_mem_rej hrr] at hrpos; simp [hra] at hrpos
                · have hrQ : r ∈ Qint := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hra, hrr⟩
                  have hmem : Sum.inl (Sum.inl (Sum.inl ⟨r, hrQ⟩)) ∈
                      deltaN (Sum.inl (Sum.inl (Sum.inl q))) a := by
                    rw [hda (Sum.inl (Sum.inl q))]
                    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
                    refine ⟨Sum.inl (Sum.inl ⟨r, hrQ⟩), mem_padFinset_inl.mpr ?_, rfl⟩
                    simp only [liveNext, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
                      true_and, Subtype.exists]
                    exact Or.inl ⟨r, Finset.mem_filter.mpr ⟨hr, hrQ⟩, rfl⟩
                  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
                    ⟨_, hmem, (ih_q ⟨r, hrQ⟩).mpr (Nat.pos_of_ne_zero hrpos)⟩
          · rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt _).1 (hnh_not_halt _).2]
            have hmem : pAccWait ∈ deltaN pAccWait a := by
              dsimp only [pAccWait]
              rw [hda (Sum.inl (Sum.inr ()))]
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
              exact ⟨Sum.inl (Sum.inr ()), mem_padFinset_inl.mpr (Finset.mem_singleton_self _), rfl⟩
            exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨pAccWait, hmem, ih_wait⟩
          · intro i
            rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt _).1 (hnh_not_halt _).2]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            rw [hda (Sum.inr i)] at hx
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
            rcases hx with ⟨nh', hnh', rfl⟩
            rcases nh' with y | j
            · rw [mem_padFinset_inl] at hnh'; simp at hnh'
            · exact ih_dead j
    have hN_bnf : N.InBranchingNormalForm c := by
      refine ⟨hc_pos, ?_, ?_⟩
      · intro q hqa hqr a
        refine OneNFA.card_delta_ofFintype_eq startN accN rejN hdisjN deltaN c ?_ q hqa hqr a
        intro s hsa hsr _
        rcases s with nh | h
        · exact hcard_deltaN nh _
        · exfalso
          rcases h with ⟨⟩ | j
          · exact hsa (Finset.mem_singleton_self _)
          · exact hsr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      · intro x
        rcases hN_paths (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
            (fun _ ha ↦ endmarked_dropLast_ne_right x ha) with ⟨h_tot, _, _, _⟩
        rw [OneNFA.acceptCount_ofFintype, OneNFA.rejectCount_ofFintype]
        have hstart_nh : ∃ nh : NonHalt, startN = Sum.inl nh := by
          dsimp only [startN]
          split_ifs
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        rcases hstart_nh with ⟨nh, hnh⟩
        rw [hnh, h_tot nh, length_endmarked]
    have hN_solves : N.Solves Q := by
      have hiff : ∀ x, 0 < N.acceptCount x ↔ 0 < M.acceptCount x := by
        intro x
        rcases hN_paths (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
            (fun _ ha ↦ endmarked_dropLast_ne_right x ha) with ⟨_, h_q, h_wait, h_dead⟩
        rw [OneNFA.acceptCount_ofFintype]
        dsimp only [startN]
        split_ifs with h1 h2
        · rw [OneNFA.acceptCount_eq_nfaCountFrom]
          exact h_q ⟨M.start, h1⟩
        · simp only [h_wait, true_iff]
          rw [OneNFA.acceptCount_eq_nfaCountFrom, nfaCountFrom_of_mem_acc h2]; simp [h2]
        · have hmr : M.start ∈ M.rej := by
            by_contra hnr; exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hnr⟩)
          rw [h_dead ⟨0, hc_pos⟩, OneNFA.acceptCount_eq_nfaCountFrom,
            nfaCountFrom_of_mem_rej hmr]
          simp [h2]
      refine ⟨fun x hx ↦ (hiff x).mpr (hM.1 x hx), fun x hx ↦ ?_⟩
      by_contra hne0
      have := (hiff x).mp (Nat.pos_of_ne_zero hne0)
      have := hM.2 x hx
      omega
    have hN_sc : N.sc ≤ 3 * M.sc + 1 := by
      rw [OneNFA.sc_ofFintype, OneNFA.sc_eq_numStates]
      simp only [QN, NonHalt, Halt, Fintype.card_sum, Fintype.card_coe, Fintype.card_unit,
        Fintype.card_fin]
      omega
    exact ⟨N, c, hN_bnf, hN_solves, hN_sc⟩

/-! ### 4. Counting-preserving power-of-two branching normal form -/

/-- Counting-preserving power-of-two branching normal form: for any 1nfa `M`, there is a 1nfa `N`
with branching factor `c = 2 ^ k` (`M.sc ≤ c ≤ 2 * M.sc`), `N.acceptCount x = M.acceptCount x`
for all `x`, and `N.sc ≤ 7 * M.sc`. -/
theorem OneNFA.exists_counting_pow2_bnf {Sym : Type*} (M : OneNFA Sym) :
    ∃ (N : OneNFA Sym) (k : ℕ),
      N.InBranchingNormalForm (2 ^ k) ∧
      (∀ x, N.acceptCount x = M.acceptCount x) ∧
      2 ^ k ≤ 2 * M.sc ∧
      N.sc ≤ 7 * M.sc := by
  have hsc_pos : 1 ≤ M.numStates := Fin.pos M.start
  let k : ℕ := Nat.clog 2 M.numStates
  let c : ℕ := 2 ^ k
  have hc_pos : 0 < c := pow_pos (by norm_num) k
  have hM_le_c : M.numStates ≤ c := Nat.le_pow_clog (by norm_num) M.numStates
  have hc_le_2M : c ≤ 2 * M.numStates := by
    by_cases h1 : M.numStates ≤ 1
    · have hm : M.numStates = 1 := by omega
      simp [c, k, hm]
    · have hgt : 1 < M.numStates := by omega
      have hpos : 0 < k := Nat.clog_pos (by norm_num) hgt
      have hlt : 2 ^ (k - 1) < M.numStates := by
        by_contra hge
        have hle : k ≤ k - 1 :=
          (Nat.clog_le_iff_le_pow (by norm_num)).mpr (not_lt.mp hge)
        omega
      have hpow : c = 2 * 2 ^ (k - 1) := by
        dsimp only [c]
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      omega
  -- States: (Q_int ⊕ Q_acc_wait) ⊕ p_dead (Fin c) ⊕ (Q_acc_done ⊕ p_rej)
  let NonHalt := (Fin M.numStates ⊕ Fin M.numStates) ⊕ Fin c
  let Halt := Fin M.numStates ⊕ Fin c
  let QN := NonHalt ⊕ Halt
  let qInt : Fin M.numStates → QN := fun q ↦ Sum.inl (Sum.inl (Sum.inl q))
  let qAccWait : Fin M.numStates → QN := fun q ↦ Sum.inl (Sum.inl (Sum.inr q))
  let pDead : Fin c → QN := fun i ↦ Sum.inl (Sum.inr i)
  let qAccDone : Fin M.numStates → QN := fun q ↦ Sum.inr (Sum.inl q)
  let pRej : Fin c → QN := fun i ↦ Sum.inr (Sum.inr i)
  let startN : QN :=
    if M.start ∈ M.acc then qAccWait M.start
    else if M.start ∈ M.rej then pDead ⟨0, hc_pos⟩
    else qInt M.start
  let liveNext (q : Fin M.numStates) (a : Endmarked Sym) :
      Finset (Fin M.numStates ⊕ Fin M.numStates) :=
    ((M.delta q a).filter (fun r ↦ r ∉ M.acc ∧ r ∉ M.rej)).image Sum.inl ∪
    ((M.delta q a).filter (fun r ↦ r ∈ M.acc)).image Sum.inr
  have hlive_le : ∀ q a, (liveNext q a).card ≤ c := by
    intro q a
    have hdisj : Disjoint
        (((M.delta q a).filter (fun r ↦ r ∉ M.acc ∧ r ∉ M.rej)).image Sum.inl)
        (((M.delta q a).filter (fun r ↦ r ∈ M.acc)).image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
      cases h
    dsimp only [liveNext]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
    have hdisj2 : Disjoint ((M.delta q a).filter (fun r ↦ r ∉ M.acc ∧ r ∉ M.rej))
        ((M.delta q a).filter (fun r ↦ r ∈ M.acc)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      exact (Finset.mem_filter.mp hr1).2.1 (Finset.mem_filter.mp hr2).2
    rw [← Finset.card_union_of_disjoint hdisj2]
    have hsub : (M.delta q a).filter (fun r ↦ r ∉ M.acc ∧ r ∉ M.rej) ∪
        (M.delta q a).filter (fun r ↦ r ∈ M.acc) ⊆ M.delta q a :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact ((Finset.card_le_card hsub).trans (Finset.card_le_univ _)).trans
      ((Fintype.card_fin _).le.trans hM_le_c)
  let deltaN : QN → Endmarked Sym → Finset QN := fun s a ↦
    match s with
    | Sum.inr _ => ∅
    | Sum.inl nh =>
      match a with
      | .right =>
        match nh with
        | Sum.inl (Sum.inl q) =>
          (padFinset ((M.delta q .right).filter (· ∈ M.acc)) c).map ⟨Sum.inr, Sum.inr_injective⟩
        | Sum.inl (Sum.inr q) =>
          (padFinset ({q} : Finset (Fin M.numStates)) c).map ⟨Sum.inr, Sum.inr_injective⟩
        | Sum.inr _ =>
          (padFinset (∅ : Finset (Fin M.numStates)) c).map ⟨Sum.inr, Sum.inr_injective⟩
      | _ =>
        match nh with
        | Sum.inl (Sum.inl q) =>
          (padFinset (liveNext q a) c).map ⟨Sum.inl, Sum.inl_injective⟩
        | Sum.inl (Sum.inr q) =>
          (padFinset ({Sum.inr q} : Finset (Fin M.numStates ⊕ Fin M.numStates)) c).map
            ⟨Sum.inl, Sum.inl_injective⟩
        | Sum.inr _ =>
          (padFinset (∅ : Finset (Fin M.numStates ⊕ Fin M.numStates)) c).map
            ⟨Sum.inl, Sum.inl_injective⟩
  let accN : Finset QN := Finset.univ.image qAccDone
  let rejN : Finset QN := Finset.univ.image pRej
  have hdisjN : Disjoint accN rejN := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨q, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨i, _, hi⟩
    have hi' := Sum.inr.inj hi
    cases hi'
  let N := OneNFA.ofFintype startN accN rejN hdisjN deltaN
  have hcard_deltaN : ∀ nh : NonHalt, ∀ a : Endmarked Sym, (deltaN (Sum.inl nh) a).card = c := by
    intro nh a
    cases a with
    | right =>
      rcases nh with (q | q) | i
      · simp only [deltaN, Finset.card_map]
        exact card_padFinset _ (((Finset.card_filter_le _ _).trans (Finset.card_le_univ _)).trans
          ((Fintype.card_fin _).le.trans hM_le_c))
      · simp only [deltaN, Finset.card_map]
        exact card_padFinset _ (by simp only [Finset.card_singleton]; omega)
      · simp only [deltaN, Finset.card_map]
        exact card_padFinset _ (by simp)
    | left =>
      rcases nh with (q | q) | i
      · simp only [deltaN, Finset.card_map]; exact card_padFinset _ (hlive_le q .left)
      · simp only [deltaN, Finset.card_map]
        exact card_padFinset _ (by simp only [Finset.card_singleton]; omega)
      · simp only [deltaN, Finset.card_map]; exact card_padFinset _ (by simp)
    | sym s =>
      rcases nh with (q | q) | i
      · simp only [deltaN, Finset.card_map]; exact card_padFinset _ (hlive_le q (.sym s))
      · simp only [deltaN, Finset.card_map]
        exact card_padFinset _ (by simp only [Finset.card_singleton]; omega)
      · simp only [deltaN, Finset.card_map]; exact card_padFinset _ (by simp)
  have hN_paths : ∀ (w : List (Endmarked Sym)) (hw : w ≠ []),
      w.getLast hw = Endmarked.right →
      (∀ a ∈ w.dropLast, a ≠ Endmarked.right) →
      (∀ nh : NonHalt,
        nfaCountFrom accN rejN deltaN accN (Sum.inl nh) w +
        nfaCountFrom accN rejN deltaN rejN (Sum.inl nh) w = c ^ w.length) ∧
      (∀ q, q ∉ M.acc → q ∉ M.rej →
        nfaCountFrom accN rejN deltaN accN (qInt q) w =
          nfaCountFrom M.acc M.rej M.delta M.acc q w) ∧
      (∀ q, nfaCountFrom accN rejN deltaN accN (qAccWait q) w = 1) ∧
      (∀ i, nfaCountFrom accN rejN deltaN accN (pDead i) w = 0) := by
    intro w
    induction w with
    | nil => intro h; exact absurd rfl h
    | cons a ws ih =>
      intro _ hlast hinit
      have hnh_not_halt : ∀ nh : NonHalt,
          (Sum.inl nh : QN) ∉ accN ∧ (Sum.inl nh : QN) ∉ rejN := by
        intro nh
        refine ⟨?_, ?_⟩
        · simp only [accN, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro q hq; cases hq
        · simp only [rejN, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro i hi; cases hi
      cases ws with
      | nil =>
        have ha : a = Endmarked.right := by simpa using hlast
        subst ha
        have h_tot : ∀ nh : NonHalt,
            nfaCountFrom accN rejN deltaN accN (Sum.inl nh) [.right] +
            nfaCountFrom accN rejN deltaN rejN (Sum.inl nh) [.right] = c ^ 1 := by
          intro nh
          rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt nh).1 (hnh_not_halt nh).2,
            nfaCountFrom_cons_of_not_halt (hnh_not_halt nh).1 (hnh_not_halt nh).2,
            ← Finset.sum_add_distrib, pow_one]
          have h1 : ∀ x ∈ deltaN (Sum.inl nh) .right,
              nfaCountFrom accN rejN deltaN accN x [] +
              nfaCountFrom accN rejN deltaN rejN x [] = 1 := by
            intro x hx
            have hxr : ∃ h : Halt, x = Sum.inr h := by
              rcases nh with (q | q) | i <;>
                simp only [deltaN, Finset.mem_map, Function.Embedding.coeFn_mk] at hx <;>
                rcases hx with ⟨h, _, rfl⟩ <;> exact ⟨h, rfl⟩
            rcases hxr with ⟨h, rfl⟩
            rcases h with q | j
            · have hma : qAccDone q ∈ accN := Finset.mem_image_of_mem _ (Finset.mem_univ q)
              have hmr : qAccDone q ∉ rejN := Finset.disjoint_left.mp hdisjN hma
              rw [nfaCountFrom_nil_eq, nfaCountFrom_nil_eq]
              dsimp only [qAccDone] at hma hmr; simp [hma, hmr]
            · have hmr : pRej j ∈ rejN := Finset.mem_image_of_mem _ (Finset.mem_univ j)
              have hma : pRej j ∉ accN := Finset.disjoint_right.mp hdisjN hmr
              rw [nfaCountFrom_nil_eq, nfaCountFrom_nil_eq]
              dsimp only [pRej] at hma hmr; simp [hma, hmr]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
            hcard_deltaN nh .right]
        refine ⟨h_tot, ?_, ?_, ?_⟩
        · intro q hqa hqr
          rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt _).1 (hnh_not_halt _).2,
            nfaCountFrom_cons_of_not_halt hqa hqr]
          simp only [deltaN, Finset.sum_map, Function.Embedding.coeFn_mk]
          rw [padFinset, Finset.sum_union (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
            cases h)]
          rw [Finset.sum_image (by intro x _ y _ h; exact Sum.inl.inj h),
            Finset.sum_image (by intro x _ y _ h; exact Sum.inr.inj h)]
          have hrej_zero : ∑ i ∈ Finset.univ.filter (fun i : Fin c ↦
              i.val < c - ((M.delta q .right).filter (· ∈ M.acc)).card),
              nfaCountFrom accN rejN deltaN accN (pRej i) [] = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hmr : pRej i ∈ rejN := Finset.mem_image_of_mem _ (Finset.mem_univ i)
            have hma : pRej i ∉ accN := Finset.disjoint_right.mp hdisjN hmr
            rw [nfaCountFrom_of_mem_rej hmr]; simp [hma]
          rw [hrej_zero, add_zero, Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [nfaCountFrom_nil_eq, nfaCountFrom_nil_eq]
          by_cases hra : r ∈ M.acc
          · have hma : qAccDone r ∈ accN := Finset.mem_image_of_mem _ (Finset.mem_univ r)
            dsimp only [qAccDone] at hma; simp [hra, hma]
          · by_cases hrr : r ∈ M.rej <;> simp [hra, hrr]
        · intro q
          rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt _).1 (hnh_not_halt _).2]
          simp only [deltaN, Finset.sum_map, Function.Embedding.coeFn_mk]
          rw [padFinset, Finset.sum_union (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
            cases h)]
          rw [Finset.sum_image (by intro x _ y _ h; exact Sum.inl.inj h),
            Finset.sum_image (by intro x _ y _ h; exact Sum.inr.inj h),
            Finset.sum_singleton]
          have hrej_zero : ∑ i ∈ Finset.univ.filter (fun i : Fin c ↦
              i.val < c - ({q} : Finset (Fin M.numStates)).card),
              nfaCountFrom accN rejN deltaN accN (pRej i) [] = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hmr : pRej i ∈ rejN := Finset.mem_image_of_mem _ (Finset.mem_univ i)
            have hma : pRej i ∉ accN := Finset.disjoint_right.mp hdisjN hmr
            rw [nfaCountFrom_of_mem_rej hmr]; simp [hma]
          rw [hrej_zero, add_zero]
          have hma : qAccDone q ∈ accN := Finset.mem_image_of_mem _ (Finset.mem_univ q)
          rw [nfaCountFrom_of_mem_acc hma]; simp [hma]
        · intro i
          rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt _).1 (hnh_not_halt _).2]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          simp only [deltaN, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
          rcases hx with ⟨h, hh, rfl⟩
          rcases h with q | j
          · rw [mem_padFinset_inl] at hh; simp at hh
          · have hmr : pRej j ∈ rejN := Finset.mem_image_of_mem _ (Finset.mem_univ j)
            have hma : pRej j ∉ accN := Finset.disjoint_right.mp hdisjN hmr
            rw [nfaCountFrom_of_mem_rej hmr]; simp [hma]
      | cons b bs =>
        have ha : a ≠ Endmarked.right := hinit a (by simp)
        have hda : ∀ nh : NonHalt, deltaN (Sum.inl nh) a =
            match nh with
            | Sum.inl (Sum.inl q) =>
              (padFinset (liveNext q a) c).map ⟨Sum.inl, Sum.inl_injective⟩
            | Sum.inl (Sum.inr q) =>
              (padFinset ({Sum.inr q} : Finset (Fin M.numStates ⊕ Fin M.numStates)) c).map
                ⟨Sum.inl, Sum.inl_injective⟩
            | Sum.inr _ =>
              (padFinset (∅ : Finset (Fin M.numStates ⊕ Fin M.numStates)) c).map
                ⟨Sum.inl, Sum.inl_injective⟩ := by
          intro nh; cases a with | right => exact absurd rfl ha | left => rfl | sym _ => rfl
        have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
        have hlast' : (b :: bs).getLast hne = Endmarked.right := by
          simpa [List.getLast_cons hne] using hlast
        have hinit' : ∀ y ∈ (b :: bs).dropLast, y ≠ Endmarked.right := fun y hy ↦
          hinit y (by simp [hy])
        rcases ih hne hlast' hinit' with ⟨ih_tot, ih_q, ih_wait, ih_dead⟩
        have h_tot : ∀ nh : NonHalt,
            nfaCountFrom accN rejN deltaN accN (Sum.inl nh) (a :: b :: bs) +
            nfaCountFrom accN rejN deltaN rejN (Sum.inl nh) (a :: b :: bs) =
              c ^ (a :: b :: bs).length := by
          intro nh
          rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt nh).1 (hnh_not_halt nh).2,
            nfaCountFrom_cons_of_not_halt (hnh_not_halt nh).1 (hnh_not_halt nh).2,
            ← Finset.sum_add_distrib]
          have h1 : ∀ x ∈ deltaN (Sum.inl nh) a,
              nfaCountFrom accN rejN deltaN accN x (b :: bs) +
              nfaCountFrom accN rejN deltaN rejN x (b :: bs) = c ^ (b :: bs).length := by
            intro x hx
            have hxnh : ∃ nh' : NonHalt, x = Sum.inl nh' := by
              rw [hda] at hx
              rcases nh with (q | q) | i <;>
                simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx <;>
                rcases hx with ⟨nh', _, rfl⟩ <;> exact ⟨nh', rfl⟩
            rcases hxnh with ⟨nh', rfl⟩
            exact ih_tot nh'
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hcard_deltaN nh a]
          exact (pow_succ' c (b :: bs).length).symm
        refine ⟨h_tot, ?_, ?_, ?_⟩
        · intro q hqa hqr
          rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt _).1 (hnh_not_halt _).2,
            nfaCountFrom_cons_of_not_halt hqa hqr]
          rw [hda (Sum.inl (Sum.inl q))]
          simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
          rw [padFinset, Finset.sum_union (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
            cases h)]
          rw [Finset.sum_image (by intro x _ y _ h; exact Sum.inl.inj h),
            Finset.sum_image (by intro x _ y _ h; exact Sum.inr.inj h)]
          have hdead_zero : ∑ i ∈ Finset.univ.filter (fun i : Fin c ↦
              i.val < c - (liveNext q a).card),
              nfaCountFrom accN rejN deltaN accN (pDead i) (b :: bs) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ ih_dead i
          rw [hdead_zero, add_zero]
          dsimp only [liveNext]
          rw [Finset.sum_union (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
            cases h)]
          rw [Finset.sum_image (by intro x _ y _ h; exact Sum.inl.inj h),
            Finset.sum_image (by intro x _ y _ h; exact Sum.inr.inj h)]
          have h1 : ∑ r ∈ (M.delta q a).filter (fun r ↦ r ∉ M.acc ∧ r ∉ M.rej),
              nfaCountFrom accN rejN deltaN accN (qInt r) (b :: bs) =
            ∑ r ∈ M.delta q a, if r ∉ M.acc ∧ r ∉ M.rej then
              nfaCountFrom M.acc M.rej M.delta M.acc r (b :: bs) else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            split_ifs with hr
            · exact ih_q r hr.1 hr.2
            · rfl
          have h2 : ∑ r ∈ (M.delta q a).filter (fun r ↦ r ∈ M.acc),
              nfaCountFrom accN rejN deltaN accN (qAccWait r) (b :: bs) =
            ∑ r ∈ M.delta q a, if r ∈ M.acc then
              nfaCountFrom M.acc M.rej M.delta M.acc r (b :: bs) else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            split_ifs with hr
            · rw [ih_wait r, nfaCountFrom_of_mem_acc hr]; simp [hr]
            · rfl
          rw [h1, h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hra : r ∈ M.acc
          · simp [hra]
          · by_cases hrr : r ∈ M.rej
            · rw [nfaCountFrom_of_mem_rej hrr]; simp [hra, hrr]
            · simp [hra, hrr]
        · intro q
          rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt _).1 (hnh_not_halt _).2]
          rw [hda (Sum.inl (Sum.inr q))]
          simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
          rw [padFinset, Finset.sum_union (by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
            cases h)]
          rw [Finset.sum_image (by intro x _ y _ h; exact Sum.inl.inj h),
            Finset.sum_image (by intro x _ y _ h; exact Sum.inr.inj h),
            Finset.sum_singleton, ih_wait q]
          have hdead_zero : ∑ i ∈ Finset.univ.filter (fun i : Fin c ↦
              i.val < c - ({Sum.inr q} : Finset (Fin M.numStates ⊕ Fin M.numStates)).card),
              nfaCountFrom accN rejN deltaN accN (pDead i) (b :: bs) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ ih_dead i
          rw [hdead_zero, add_zero]
        · intro i
          rw [nfaCountFrom_cons_of_not_halt (hnh_not_halt _).1 (hnh_not_halt _).2]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [hda (Sum.inr i)] at hx
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
          rcases hx with ⟨nh', hnh', rfl⟩
          rcases nh' with y | j
          · rw [mem_padFinset_inl] at hnh'; simp at hnh'
          · exact ih_dead j
  have hN_bnf : N.InBranchingNormalForm c := by
    refine ⟨hc_pos, ?_, ?_⟩
    · intro q hqa hqr a
      refine OneNFA.card_delta_ofFintype_eq startN accN rejN hdisjN deltaN c ?_ q hqa hqr a
      intro s hsa hsr _
      rcases s with nh | h
      · exact hcard_deltaN nh _
      · exfalso
        rcases h with q0 | j
        · exact hsa (Finset.mem_image_of_mem _ (Finset.mem_univ q0))
        · exact hsr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · intro x
      rcases hN_paths (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
          (fun _ ha ↦ endmarked_dropLast_ne_right x ha) with ⟨h_tot, _, _, _⟩
      rw [OneNFA.acceptCount_ofFintype, OneNFA.rejectCount_ofFintype]
      have hstart_nh : ∃ nh : NonHalt, startN = Sum.inl nh := by
        dsimp only [startN]; split_ifs <;> exact ⟨_, rfl⟩
      rcases hstart_nh with ⟨nh, hnh⟩
      rw [hnh, h_tot nh, length_endmarked]
  have hN_acc : ∀ x, N.acceptCount x = M.acceptCount x := by
    intro x
    rcases hN_paths (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
        (fun _ ha ↦ endmarked_dropLast_ne_right x ha) with ⟨_, h_q, h_wait, h_dead⟩
    rw [OneNFA.acceptCount_ofFintype]
    dsimp only [startN]
    split_ifs with h1 h2
    · rw [h_wait M.start, OneNFA.acceptCount_eq_nfaCountFrom, nfaCountFrom_of_mem_acc h1]
      simp [h1]
    · rw [h_dead ⟨0, hc_pos⟩, OneNFA.acceptCount_eq_nfaCountFrom, nfaCountFrom_of_mem_rej h2]
      simp [h1]
    · rw [OneNFA.acceptCount_eq_nfaCountFrom]
      exact h_q M.start h1 h2
  have hN_sc : N.sc ≤ 7 * M.sc := by
    rw [OneNFA.sc_ofFintype, OneNFA.sc_eq_numStates]
    simp only [QN, NonHalt, Halt, Fintype.card_sum, Fintype.card_fin]
    omega
  exact ⟨N, k, hN_bnf, hN_acc, by rw [OneNFA.sc_eq_numStates]; exact hc_le_2M, hN_sc⟩

end Papers.arxiv_2310_18965
