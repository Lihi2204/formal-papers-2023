module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Murali, Ashutosh Trivedi, Majid
   Zamani, "Co-Buchi Barrier Certificates for Discrete-time Dynamical Systems",
   arXiv:2311.07695v1, https://arxiv.org/abs/2311.07695. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07695.Automata

import Mathlib.Tactic.Linarith

/-!
# Discrete-Time Dynamical Systems, Barrier Certificates, and Co-Büchi Barrier Certificates

This module formalizes Sections 2.2–2.4 and Section 3 of Murali, Trivedi, and Zamani,
*Co-Büchi Barrier Certificates for Discrete-time Dynamical Systems* (`arXiv:2311.07695v1`,
`main.tex:200-322`), together with the nondeterministic transition-system generalization used in
Section 4 (`main.tex:355-397`).

## Main definitions

- `Papers.arxiv_2311_07695.DiscreteSystem`: discrete-time dynamical system
  `\Sys = (\Xx, \Xx_0, f)` with state set `stateSet`, initial states `init ⊆ stateSet`, and
  transition map `step` preserving `stateSet`.
- `Papers.arxiv_2311_07695.DiscreteSystem.traces`: the trace language `TR(\Sys, \Ll)` under a
  labeling map `\Ll`.
- `Papers.arxiv_2311_07695.DiscreteSystem.IsSafe`: safety with respect to an unsafe region
  `\Xx_u`.
- `Papers.arxiv_2311_07695.IsBarrierCertificate`: standard barrier certificate
  (Definition 2.1, `def:bar`, `main.tex:217-225`).
- `Papers.arxiv_2311_07695.counterSystem`: counter-extended system `\Sys' = (\Xx', \Xx'_0, f')`
  (`eq:counter_trans`, `main.tex:270-282`).
- `Papers.arxiv_2311_07695.IsCoBuchiBarrier`: co-Büchi barrier certificate (CBBC) for a
  deterministic system (Definition 3.1, `def:cbar`, `main.tex:288-301`).
- `Papers.arxiv_2311_07695.NondetSystem` and
  `Papers.arxiv_2311_07695.NondetSystem.IsCoBuchiBarrier`: nondeterministic transition-system
  formulation of CBBCs used in the synchronous product proof of Theorem 3 (`main.tex:361-397`).

## Main results

- `Papers.arxiv_2311_07695.isSafe_of_isBarrierCertificate`: Theorem 1 (Barriers imply safety,
  `main.tex:226-228`).
- `Papers.arxiv_2311_07695.traces_le_uca_of_le_boundedUCA`: Corollary 1 (`cor:kUCA_UCA`,
  `main.tex:250-253`).
- `Papers.arxiv_2311_07695.traces_disjoint_buchi_of_le_uca`: Corollary 2 (`cor:UCA_NBA`,
  `main.tex:255-258`).
- `Papers.arxiv_2311_07695.visitsAtMost_iff_counterSystem_isSafe`: exact reduction of bounded
  visits in `\Sys` to safety of `\Sys'` w.r.t. `\Xx_{VF} × {k + 1}` (`main.tex:283-285`).
- `Papers.arxiv_2311_07695.visitsAtMost_of_isCoBuchiBarrier`: Theorem 2 (CBBC imply bounded
  visits, `thm_fin_visit`, `main.tex:302-318`).
- `Papers.arxiv_2311_07695.IsBarrierCertificate.toCoBuchiBarrier`: remark (`main.tex:320-321`)
  that a standard barrier certificate yields a `k = 0` CBBC.
-/

public section

open Set
open Cslib Cslib.Automata Cslib.Automata.NA Cslib.Automata.ωAcceptor

namespace Papers.arxiv_2311_07695

/-! ### Discrete-time dynamical systems and traces (Section 2.2) -/

/-- A discrete-time dynamical system `\Sys = (\Xx, \Xx_0, f)` (`main.tex:202`), where `stateSet`
is the state space `\Xx`, `init ⊆ stateSet` is the initial set `\Xx_0`, and `step` is the
transition function `f : \Xx → \Xx`. -/
@[ext]
structure DiscreteSystem (X : Type*) where
  /-- The state set `\Xx`. -/
  stateSet : Set X
  /-- The set of initial states `\Xx_0`. -/
  init : Set X
  /-- Initial states lie in the state set (`\Xx_0 ⊆ \Xx`). -/
  init_subset : init ⊆ stateSet
  /-- The state transition function `f`. -/
  step : X → X
  /-- The transition function preserves the state set (`f(\Xx) ⊆ \Xx`). -/
  step_mapsTo : Set.MapsTo step stateSet stateSet

namespace DiscreteSystem

variable {X Symbol : Type*} (S : DiscreteSystem X)

/-- An infinite sequence `xs : ωSequence X` is a state sequence of `S` if `xs 0 ∈ S.init` and
`xs (t + 1) = S.step (xs t)` for all `t : ℕ` (`main.tex:209`). -/
structure IsStateSeq (xs : ωSequence X) : Prop where
  /-- The initial state belongs to `\Xx_0`. -/
  init_mem : xs 0 ∈ S.init
  /-- Each successor is obtained by applying `step`. -/
  step_eq : ∀ t : ℕ, xs (t + 1) = S.step (xs t)

/-- The canonical state sequence starting at `x₀`. -/
def stateSeq (x₀ : X) : ωSequence X :=
  ωSequence.iterate S.step x₀

/-- Initial element of `stateSeq`. -/
@[simp]
theorem stateSeq_zero (x₀ : X) : S.stateSeq x₀ 0 = x₀ := by rfl

/-- Every initial state `x₀ ∈ S.init` generates a state sequence via iteration of `S.step`. -/
theorem isStateSeq_stateSeq {x₀ : X} (hx₀ : x₀ ∈ S.init) : S.IsStateSeq (S.stateSeq x₀) where
  init_mem := hx₀
  step_eq t := Function.iterate_succ_apply' S.step t x₀

/-- Every state sequence agrees with iteration of `S.step` from its initial state. -/
theorem IsStateSeq.eq_iterate {S : DiscreteSystem X} {xs : ωSequence X} (h : S.IsStateSeq xs)
    (t : ℕ) : xs t = S.step^[t] (xs 0) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [h.step_eq t, ih, Function.iterate_succ_apply']

/-- Every state visited by a state sequence remains in `S.stateSet`. -/
theorem IsStateSeq.mem_stateSet {S : DiscreteSystem X} {xs : ωSequence X} (h : S.IsStateSeq xs)
    (t : ℕ) : xs t ∈ S.stateSet := by
  induction t with
  | zero => exact S.init_subset h.init_mem
  | succ t ih => rw [h.step_eq t]; exact S.step_mapsTo ih

/-- The `ωLanguage` of all traces `TR(\Sys, \Ll)` of system `S` under labeling map
`L : X → Symbol` (`main.tex:210-212`). -/
def traces (L : X → Symbol) : ωLanguage Symbol :=
  ωLanguage.ofSet { w : ωSequence Symbol | ∃ xs : ωSequence X, S.IsStateSeq xs ∧ xs.map L = w }

/-- Membership characterization for `DiscreteSystem.traces`. -/
theorem mem_traces_iff (L : X → Symbol) (w : ωSequence Symbol) :
    w ∈ S.traces L ↔ ∃ xs : ωSequence X, S.IsStateSeq xs ∧ xs.map L = w :=
  Iff.rfl

/-- A system `S` is safe with respect to an unsafe set `unsafeSet` if no state sequence ever enters
`unsafeSet` (`main.tex:216`). -/
def IsSafe (unsafeSet : Set X) : Prop :=
  ∀ xs : ωSequence X, S.IsStateSeq xs → ∀ t : ℕ, xs t ∉ unsafeSet

end DiscreteSystem

/-! ### Standard barrier certificates and safety (Section 2.3) -/

/-- Definition 2.1 (`def:bar`, `main.tex:217-225`): a function `B : X → ℝ` is a barrier certificate
for `S` with respect to `unsafeSet` if `B ≤ 0` on `S.init`, `B > 0` on `unsafeSet`, and
`B (S.step x) - B x ≤ 0` for all `x ∈ S.stateSet`. -/
structure IsBarrierCertificate {X : Type*} (S : DiscreteSystem X) (unsafeSet : Set X)
    (B : X → ℝ) : Prop where
  /-- Condition (2) (`eq:bar_cond_1`): `B x ≤ 0` for all `x ∈ \Xx_0`. -/
  init_nonpos : ∀ x ∈ S.init, B x ≤ 0
  /-- Condition (3) (`eq:bar_cond_2`): `B x > 0` for all `x ∈ \Xx_u`. -/
  unsafe_pos : ∀ x ∈ unsafeSet, 0 < B x
  /-- Condition (4) (`eq:bar_cond_3`): `B (f x) - B x ≤ 0` for all `x ∈ \Xx`. -/
  step_noninc : ∀ x ∈ S.stateSet, B (S.step x) - B x ≤ 0

/-- Along any state sequence of `S`, a barrier certificate remains non-positive at every step. -/
theorem IsBarrierCertificate.eval_nonpos {X : Type*} {S : DiscreteSystem X} {unsafeSet : Set X}
    {B : X → ℝ} (hB : IsBarrierCertificate S unsafeSet B) {xs : ωSequence X}
    (hxs : S.IsStateSeq xs) (t : ℕ) : B (xs t) ≤ 0 := by
  induction t with
  | zero => exact hB.init_nonpos (xs 0) hxs.init_mem
  | succ t ih =>
    rw [hxs.step_eq t]
    have hstep := hB.step_noninc (xs t) (hxs.mem_stateSet t)
    linarith

/-- Theorem 1 (Barriers imply safety, `main.tex:226-228`): the existence of a barrier certificate
implies that `S` is safe with respect to `unsafeSet`. -/
theorem isSafe_of_isBarrierCertificate {X : Type*} {S : DiscreteSystem X} {unsafeSet : Set X}
    {B : X → ℝ} (hB : IsBarrierCertificate S unsafeSet B) : S.IsSafe unsafeSet := by
  intro xs hxs t hmem
  have hle : B (xs t) ≤ 0 := hB.eval_nonpos hxs t
  have hgt : 0 < B (xs t) := hB.unsafe_pos (xs t) hmem
  linarith

/-! ### Automata-theoretic verification corollaries (Section 2.4) -/

/-- Corollary 1 (`cor:kUCA_UCA`, `main.tex:250-253`): if `TR(\Sys, \Ll) ⊆ L(\Aa_{c,k})`, then
`TR(\Sys, \Ll) ⊆ L(\Aa_c)`. -/
theorem traces_le_uca_of_le_boundedUCA {X Q Symbol : Type*} (S : DiscreteSystem X)
    (L : X → Symbol) (A : NA.Buchi Q Symbol) (k : ℕ)
    (h : S.traces L ≤ language (toBoundedUCA A k)) :
    S.traces L ≤ language (toUCA A) :=
  fun _ hw ↦ language_boundedUCA_le_uca A k (h (show _ ∈ S.traces L from hw))

/-- Corollary 2 (`cor:UCA_NBA`, `main.tex:255-258`): if `TR(\Sys, \Ll) ⊆ L(\Aa_c)`, then no trace
of `\Sys` belongs to the language of the NBA `\Aa_b`. -/
theorem traces_disjoint_buchi_of_le_uca {X Q Symbol : Type*} [Finite Q] (S : DiscreteSystem X)
    (L : X → Symbol) (A : NA.Buchi Q Symbol) (h : S.traces L ≤ language (toUCA A)) :
    ∀ w ∈ S.traces L, w ∉ language A := by
  intro w hw hmem
  have huca : w ∈ language (toUCA A) := h (show w ∈ S.traces L from hw)
  rw [language_buchi_eq_compl_uca] at hmem
  exact hmem huca

/-! ### Counter-extended system and finite-visit counting (Section 3) -/

/-- Prefix visit counter for an infinite sequence `s : ωSequence α` and region `B : Set α`:
`visitCount s B t` counts how many indices `j ≤ t` satisfy `s j ∈ B`. -/
noncomputable def visitCount {α : Type*} (s : ωSequence α) (B : Set α) (t : ℕ) : ℕ := by
  classical
  exact ((Finset.range (t + 1)).filter (fun j ↦ s j ∈ B)).card

/-- Initial value of `visitCount`: `1` if `s 0 ∈ B`, else `0`. -/
theorem visitCount_zero {α : Type*} (s : ωSequence α) (B : Set α) :
    visitCount s B 0 = by classical exact if s 0 ∈ B then 1 else 0 := by
  classical
  unfold visitCount
  rw [Finset.range_one, Finset.filter_singleton]
  split_ifs <;> rfl

/-- Recursive step of `visitCount`: increments by `1` if `s (t + 1) ∈ B`, else stays unchanged. -/
theorem visitCount_succ {α : Type*} (s : ωSequence α) (B : Set α) (t : ℕ) :
    visitCount s B (t + 1) =
      by classical exact if s (t + 1) ∈ B then visitCount s B t + 1 else visitCount s B t := by
  classical
  unfold visitCount
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : s (t + 1) ∈ B
  · simp [h, Finset.card_insert_of_notMem]
  · simp [h]

/-- `visitCount` is monotone in the time index `t`. -/
theorem visitCount_mono {α : Type*} (s : ωSequence α) (B : Set α) :
    Monotone (visitCount s B) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  classical
  rw [visitCount_succ]
  split_ifs <;> omega

/-- An infinite sequence visits `B` at most `k` times iff its prefix visit count is always `≤ k`. -/
theorem visitsAtMost_iff_forall_visitCount_le {α : Type*} {s : ωSequence α} {B : Set α} {k : ℕ} :
    VisitsAtMost s B k ↔ ∀ t : ℕ, visitCount s B t ≤ k := by
  classical
  rw [visitsAtMost_iff_exists_finset]
  constructor
  · rintro ⟨I, hcard, hsub⟩ t
    unfold visitCount
    have hle : (Finset.range (t + 1)).filter (fun j ↦ s j ∈ B) ⊆ I := by
      intro j hj
      exact hsub j (Finset.mem_filter.mp hj).2
    exact (Finset.card_le_card hle).trans hcard
  · intro hbound
    have hfin : { j : ℕ | s j ∈ B }.Finite := by
      by_contra hinf
      obtain ⟨I, hIsub, hIcard⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
      let M : ℕ := I.sup id
      have hsub : I ⊆ (Finset.range (M + 1)).filter (fun j ↦ s j ∈ B) := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hIsub hj⟩
        have hle : j ≤ M := Finset.le_sup (f := id) hj
        omega
      have h1 : k + 1 ≤ visitCount s B M := by
        unfold visitCount
        rw [← hIcard]
        exact Finset.card_le_card hsub
      have h2 := hbound M
      omega
    refine ⟨hfin.toFinset, ?_, fun t ht ↦ hfin.mem_toFinset.mpr ht⟩
    let M : ℕ := hfin.toFinset.sup id
    have hsub : hfin.toFinset ⊆ (Finset.range (M + 1)).filter (fun j ↦ s j ∈ B) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hfin.mem_toFinset.mp hj⟩
      have hle : j ≤ M := Finset.le_sup (f := id) hj
      omega
    exact (Finset.card_le_card hsub).trans (hbound M)

/-- If a sequence does not visit `B` at most `k` times, there is a least index `t` where
`visitCount s B t = k + 1`, and at this index `s t ∈ B` and `visitCount s B j ≤ k` for all `j < t`.
-/
theorem exists_first_exceed_visitCount {α : Type*} {s : ωSequence α} {B : Set α} {k : ℕ}
    (h : ¬ VisitsAtMost s B k) :
    ∃ t : ℕ, visitCount s B t = k + 1 ∧ s t ∈ B ∧ ∀ j < t, visitCount s B j ≤ k := by
  classical
  rw [visitsAtMost_iff_forall_visitCount_le, not_forall] at h
  have hex : ∃ t : ℕ, k < visitCount s B t := by
    obtain ⟨t, ht⟩ := h
    exact ⟨t, Nat.lt_of_not_le ht⟩
  have ht_gt : k < visitCount s B (Nat.find hex) := Nat.find_spec hex
  have hlt : ∀ j < Nat.find hex, visitCount s B j ≤ k := fun j hj ↦
    Nat.le_of_not_lt (Nat.find_min hex hj)
  generalize ht_eq : Nat.find hex = t at ht_gt hlt
  cases t with
  | zero =>
    rw [visitCount_zero] at ht_gt
    split_ifs at ht_gt with h0
    · refine ⟨0, ?_, h0, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
      rw [visitCount_zero]
      simp [h0]
      omega
    · omega
  | succ m =>
    have hm : visitCount s B m ≤ k := hlt m (Nat.lt_succ_self m)
    have hstep := visitCount_succ s B m
    split_ifs at hstep with hs
    · refine ⟨m + 1, ?_, hs, hlt⟩
      omega
    · omega

/-- Counter-extended transition function `f'` (`eq:counter_trans`, `main.tex:275-282`). -/
noncomputable def counterStep {X : Type*} (f : X → X) (visitSet : Set X) : X × ℕ → X × ℕ := by
  classical
  exact fun p ↦ if f p.1 ∈ visitSet then (f p.1, p.2 + 1) else (f p.1, p.2)

/-- Counter-extended discrete-time dynamical system `\Sys' = (\Xx', \Xx'_0, f')`
(`main.tex:270-282`). -/
noncomputable def counterSystem {X : Type*} (S : DiscreteSystem X) (visitSet : Set X) :
    DiscreteSystem (X × ℕ) where
  stateSet := S.stateSet ×ˢ Set.univ
  init := ((S.init \ visitSet) ×ˢ {0}) ∪ ((S.init ∩ visitSet) ×ˢ {1})
  init_subset := by
    rintro ⟨x, i⟩ (⟨hx, _⟩ | ⟨hx, _⟩)
    · exact ⟨S.init_subset hx.1, trivial⟩
    · exact ⟨S.init_subset hx.1, trivial⟩
  step := counterStep S.step visitSet
  step_mapsTo := by
    classical
    rintro ⟨x, i⟩ ⟨hx, _⟩
    unfold counterStep
    split_ifs <;> exact ⟨S.step_mapsTo hx, trivial⟩

/-- Every state sequence `xs` of `S` lifts uniquely to a state sequence of `counterSystem S B`
tracking `visitCount xs B`. -/
theorem isStateSeq_counterLift {X : Type*} (S : DiscreteSystem X) (visitSet : Set X)
    {xs : ωSequence X} (hxs : S.IsStateSeq xs) :
    (counterSystem S visitSet).IsStateSeq
      (⟨fun t ↦ (xs t, visitCount xs visitSet t)⟩ : ωSequence (X × ℕ)) := by
  classical
  constructor
  · change (xs 0, visitCount xs visitSet 0) ∈
      ((S.init \ visitSet) ×ˢ {0}) ∪ ((S.init ∩ visitSet) ×ˢ {1})
    rw [visitCount_zero]
    by_cases h0 : xs 0 ∈ visitSet
    · right
      simp [h0, hxs.init_mem]
    · left
      simp [h0, hxs.init_mem]
  · intro t
    change (xs (t + 1), visitCount xs visitSet (t + 1)) =
      counterStep S.step visitSet (xs t, visitCount xs visitSet t)
    unfold counterStep
    rw [visitCount_succ, hxs.step_eq t]
    split_ifs <;> rfl

/-- Conversely, every state sequence of `counterSystem S visitSet` is the counter lift of its
first-coordinate projection. -/
theorem counterSystem_stateSeq_eq {X : Type*} (S : DiscreteSystem X) (visitSet : Set X)
    {ys : ωSequence (X × ℕ)} (hys : (counterSystem S visitSet).IsStateSeq ys) :
    S.IsStateSeq (ys.map Prod.fst) ∧
      ∀ t : ℕ, (ys t).2 = visitCount (ys.map Prod.fst) visitSet t := by
  classical
  have hxs : S.IsStateSeq (ys.map Prod.fst) := by
    constructor
    · rcases hys.init_mem with ⟨hx, _⟩ | ⟨hx, _⟩
      · exact hx.1
      · exact hx.1
    · intro t
      change (ys (t + 1)).1 = S.step (ys t).1
      rw [hys.step_eq t]
      unfold counterSystem counterStep
      dsimp only
      split_ifs <;> rfl
  refine ⟨hxs, fun t ↦ ?_⟩
  induction t with
  | zero =>
    rw [visitCount_zero]
    rcases hys.init_mem with ⟨hx, hi⟩ | ⟨hx, hi⟩
    · have hnot : (ys.map Prod.fst) 0 ∉ visitSet := hx.2
      simp only [hnot, ↓reduceIte]
      exact hi
    · have hmem : (ys.map Prod.fst) 0 ∈ visitSet := hx.2
      simp only [hmem, ↓reduceIte]
      exact hi
  | succ t ih =>
    rw [visitCount_succ]
    have hstep := hys.step_eq t
    have hfst : (ys.map Prod.fst) (t + 1) = S.step (ys t).1 := hxs.step_eq t
    rw [hfst, hstep]
    unfold counterSystem counterStep
    by_cases hmem : S.step (ys t).1 ∈ visitSet
    · simp [hmem, ih]
    · simp [hmem, ih]

/-- Reduction of bounded visits in `S` to safety in `counterSystem S visitSet` (`main.tex:283-285`):
every state sequence of `S` visits `visitSet` at most `k` times if and only if
`counterSystem S visitSet` is safe with respect to `visitSet × {k + 1}`. -/
theorem visitsAtMost_iff_counterSystem_isSafe {X : Type*} (S : DiscreteSystem X)
    (visitSet : Set X) (k : ℕ) :
    (∀ xs : ωSequence X, S.IsStateSeq xs → VisitsAtMost xs visitSet k) ↔
      (counterSystem S visitSet).IsSafe (visitSet ×ˢ {k + 1}) := by
  constructor
  · intro h ys hys t ⟨hmem, hcnt⟩
    obtain ⟨hxs, hproj⟩ := counterSystem_stateSeq_eq S visitSet hys
    have hle : visitCount (ys.map Prod.fst) visitSet t ≤ k :=
      visitsAtMost_iff_forall_visitCount_le.mp (h _ hxs) t
    have heq : (ys t).2 = k + 1 := hcnt
    rw [hproj t] at heq
    omega
  · intro hsafe xs hxs
    by_contra hnot
    obtain ⟨t, htcnt, htmem, _⟩ := exists_first_exceed_visitCount hnot
    have hlift := isStateSeq_counterLift S visitSet hxs
    exact hsafe _ hlift t ⟨htmem, htcnt⟩

/-! ### Nondeterministic transition systems (used for Sections 3–4) -/

/-- A nondeterministic discrete-time transition system `(\hX, \hX_0, \hf)` (`main.tex:359-364`),
generalizing `DiscreteSystem` to a transition relation `rel : Set (X × X)`. -/
@[ext]
structure NondetSystem (X : Type*) where
  /-- The state set `\hX`. -/
  stateSet : Set X
  /-- The set of initial states `\hX_0`. -/
  init : Set X
  /-- Initial states lie in the state set. -/
  init_subset : init ⊆ stateSet
  /-- The nondeterministic one-step transition relation. -/
  rel : Set (X × X)
  /-- Transitions preserve the state set. -/
  rel_mapsTo : ∀ {x y : X}, x ∈ stateSet → (x, y) ∈ rel → y ∈ stateSet

namespace NondetSystem

variable {X : Type*} (S : NondetSystem X)

/-- A state sequence of a nondeterministic transition system `S`. -/
structure IsStateSeq (xs : ωSequence X) : Prop where
  /-- The initial state lies in `S.init`. -/
  init_mem : xs 0 ∈ S.init
  /-- Consecutive states are related by `S.rel`. -/
  rel_step : ∀ t : ℕ, (xs t, xs (t + 1)) ∈ S.rel

/-- Every state in a state sequence of `S` belongs to `S.stateSet`. -/
theorem IsStateSeq.mem_stateSet {S : NondetSystem X} {xs : ωSequence X} (h : S.IsStateSeq xs)
    (t : ℕ) : xs t ∈ S.stateSet := by
  induction t with
  | zero => exact S.init_subset h.init_mem
  | succ t ih => exact S.rel_mapsTo ih (h.rel_step t)

/-- A co-Büchi barrier certificate for a nondeterministic transition system `S`, target region
`visitSet`, and visit bound `k`. -/
structure IsCoBuchiBarrier (visitSet : Set X) (k : ℕ) (B : X → ℕ → ℝ) : Prop where
  /-- Non-positive at initial states outside `visitSet` with counter `0`. -/
  init_not_mem : ∀ x ∈ S.init \ visitSet, B x 0 ≤ 0
  /-- Non-positive at initial states inside `visitSet` with counter `1`. -/
  init_mem : ∀ x ∈ S.init ∩ visitSet, B x 1 ≤ 0
  /-- Strictly positive on `visitSet` at counter `k + 1`. -/
  exceed_pos : ∀ x ∈ visitSet, 0 < B x (k + 1)
  /-- Non-increasing on transitions landing outside `visitSet`. -/
  step_not_mem : ∀ x ∈ S.stateSet, ∀ y, (x, y) ∈ S.rel → ∀ i ≤ k, y ∉ visitSet → B y i - B x i ≤ 0
  /-- Non-increasing (with counter increment) on transitions landing inside `visitSet`. -/
  step_mem : ∀ x ∈ S.stateSet, ∀ y, (x, y) ∈ S.rel → ∀ i ≤ k, y ∈ visitSet → B y (i + 1) - B x i ≤ 0

/-- Nondeterministic version of Theorem 2 (`main.tex:302-318`, `main.tex:395-396`): a CBBC on a
nondeterministic system `S` guarantees that every state sequence visits `visitSet` at most `k`
times. -/
theorem visitsAtMost_of_isCoBuchiBarrier {S : NondetSystem X} {visitSet : Set X} {k : ℕ}
    {B : X → ℕ → ℝ} (hB : S.IsCoBuchiBarrier visitSet k B) {xs : ωSequence X}
    (hxs : S.IsStateSeq xs) : VisitsAtMost xs visitSet k := by
  by_contra hnot
  obtain ⟨t, htcnt, htmem, hlt⟩ := exists_first_exceed_visitCount hnot
  have hle : ∀ j ≤ t, B (xs j) (visitCount xs visitSet j) ≤ 0 := by
    intro j hj
    induction j with
    | zero =>
      classical
      rw [visitCount_zero]
      by_cases h0 : xs 0 ∈ visitSet
      · simp only [h0, ↓reduceIte]
        exact hB.init_mem (xs 0) ⟨hxs.init_mem, h0⟩
      · simp only [h0, ↓reduceIte]
        exact hB.init_not_mem (xs 0) ⟨hxs.init_mem, h0⟩
    | succ m ih =>
      have hm_lt : m < t := Nat.lt_of_succ_le hj
      have hcnt_m : visitCount xs visitSet m ≤ k := hlt m hm_lt
      have hBm : B (xs m) (visitCount xs visitSet m) ≤ 0 := ih (Nat.le_of_lt hm_lt)
      classical
      rw [visitCount_succ]
      by_cases hstep : xs (m + 1) ∈ visitSet
      · simp only [hstep, ↓reduceIte]
        have hd := hB.step_mem (xs m) (hxs.mem_stateSet m) (xs (m + 1)) (hxs.rel_step m)
          (visitCount xs visitSet m) hcnt_m hstep
        linarith
      · simp only [hstep, ↓reduceIte]
        have hd := hB.step_not_mem (xs m) (hxs.mem_stateSet m) (xs (m + 1)) (hxs.rel_step m)
          (visitCount xs visitSet m) hcnt_m hstep
        linarith
  have hBt : B (xs t) (k + 1) ≤ 0 := htcnt ▸ hle t le_rfl
  have hgt : 0 < B (xs t) (k + 1) := hB.exceed_pos (xs t) htmem
  linarith

end NondetSystem

/-- View a deterministic `DiscreteSystem` as a `NondetSystem` with graph transition relation. -/
def DiscreteSystem.toNondetSystem {X : Type*} (S : DiscreteSystem X) : NondetSystem X where
  stateSet := S.stateSet
  init := S.init
  init_subset := S.init_subset
  rel := { p : X × X | p.2 = S.step p.1 }
  rel_mapsTo hx hxy := Eq.subst (motive := (· ∈ S.stateSet)) hxy.symm (S.step_mapsTo hx)

/-! ### Co-Büchi Barrier Certificates (Definition 3.1 and Theorem 2) -/

/-- Definition 3.1 (`def:cbar`, `main.tex:288-301`): a function `B : X → ℕ → ℝ` is a co-Büchi
barrier certificate (CBBC) for `S`, region `visitSet`, and bound `k : ℕ`. -/
structure IsCoBuchiBarrier {X : Type*} (S : DiscreteSystem X) (visitSet : Set X) (k : ℕ)
    (B : X → ℕ → ℝ) : Prop where
  /-- Condition (6) (`eq:cbar_cond_1`): `B x 0 ≤ 0` for all `x ∈ \Xx_0 \ \Xx_{VF}`. -/
  init_not_mem : ∀ x ∈ S.init \ visitSet, B x 0 ≤ 0
  /-- Condition (7) (`eq:cbar_cond_2`): `B x 1 ≤ 0` for all `x ∈ \Xx_0 ∩ \Xx_{VF}`. -/
  init_mem : ∀ x ∈ S.init ∩ visitSet, B x 1 ≤ 0
  /-- Condition (8) (`eq:cbar_cond_3`): `B x (k + 1) > 0` for all `x ∈ \Xx_{VF}`. -/
  exceed_pos : ∀ x ∈ visitSet, 0 < B x (k + 1)
  /-- Condition (9) (`eq:cbar_cond_4`): `B (f x) i - B x i ≤ 0` when `f x ∉ \Xx_{VF}` and
  `i ≤ k`. -/
  step_not_mem : ∀ x ∈ S.stateSet, ∀ i ≤ k, S.step x ∉ visitSet → B (S.step x) i - B x i ≤ 0
  /-- Condition (10) (`eq:cbar_cond_5`): `B (f x) (i + 1) - B x i ≤ 0` when `f x ∈ \Xx_{VF}` and
  `i ≤ k`. -/
  step_mem : ∀ x ∈ S.stateSet, ∀ i ≤ k, S.step x ∈ visitSet → B (S.step x) (i + 1) - B x i ≤ 0

/-- Theorem 2 (CBBC imply bounded visits, `thm_fin_visit`, `main.tex:302-318`): if there exists a
CBBC `B` with bound `k`, then every state sequence of `S` visits `visitSet` at most `k` times. -/
theorem visitsAtMost_of_isCoBuchiBarrier {X : Type*} {S : DiscreteSystem X} {visitSet : Set X}
    {k : ℕ} {B : X → ℕ → ℝ} (hB : IsCoBuchiBarrier S visitSet k B)
    {xs : ωSequence X} (hxs : S.IsStateSeq xs) :
    VisitsAtMost xs visitSet k := by
  have hBn : S.toNondetSystem.IsCoBuchiBarrier visitSet k B :=
    { init_not_mem := hB.init_not_mem
      init_mem := hB.init_mem
      exceed_pos := hB.exceed_pos
      step_not_mem := fun x hx y hxy i hi hnot ↦ by
        have hy : y = S.step x := hxy
        rw [hy] at hnot ⊢
        exact hB.step_not_mem x hx i hi hnot
      step_mem := fun x hx y hxy i hi hmem ↦ by
        have hy : y = S.step x := hxy
        rw [hy] at hmem ⊢
        exact hB.step_mem x hx i hi hmem }
  have hxsn : S.toNondetSystem.IsStateSeq xs := ⟨hxs.init_mem, hxs.step_eq⟩
  exact NondetSystem.visitsAtMost_of_isCoBuchiBarrier hBn hxsn

/-- Remark (`main.tex:320-321`): a standard barrier certificate `B` for `S` with respect to
`unsafeSet` yields a CBBC for `S` and `unsafeSet` with bound `k = 0`. -/
theorem IsBarrierCertificate.toCoBuchiBarrier {X : Type*} {S : DiscreteSystem X}
    {unsafeSet : Set X} {B : X → ℝ} (hB : IsBarrierCertificate S unsafeSet B) :
    IsCoBuchiBarrier S unsafeSet 0 (fun x _ ↦ B x) where
  init_not_mem x hx := hB.init_nonpos x hx.1
  init_mem x hx := hB.init_nonpos x hx.1
  exceed_pos x hx := hB.unsafe_pos x hx
  step_not_mem x hx _ _ _ := hB.step_noninc x hx
  step_mem x hx _ _ _ := hB.step_noninc x hx

end Papers.arxiv_2311_07695
