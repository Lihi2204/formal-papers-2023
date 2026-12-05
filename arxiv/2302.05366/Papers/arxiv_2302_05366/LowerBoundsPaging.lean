module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Emek, Yuval Gil, Maciej Pacut, Stefan
   Schmid, "Online Algorithms with Randomly Infused Advice", arXiv:2302.05366,
   https://arxiv.org/abs/2302.05366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05366.PagingDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6.2: Refutation of Paging Lower Bounds (`thm:lblazy`, `thm:lb_paging`)

This module proves that the literal paging lower bounds claimed in Section 6.2 and Section 1.1 of
`arXiv:2302.05366` — Theorem `thm:lblazy` (`main.tex:979-983`), Theorem
`intro-theorem:paging-lazy-lower-bound` (`main.tex:294-300`), Theorem `thm:lb_paging`
(`main.tex:929-933`), and Theorem `intro-theorem:paging-lower-bound` (`main.tex:305-311`) — are
FALSE at cache size `k = 2` and infusion parameter `α = 1 / 3`.

The paper's proofs (`main.tex:953-966` and `main.tex:995-1006`) split on whether advice arrives
during a phase and apply the reversed Jensen inequality `E[min(X, G)] ≥ min(E[X], E[G])`.
In reality, for `k = 2` and `α = 1 / 3` (where `min H_2 (1 / α) = min H_2 (1 / (2 * α)) = 3 / 2`),
we construct an explicit, 1-bit, `α`-oblivious, lazy, randomness-oblivious work-function algorithm
`flip2Alg` with oracle `flip2Oracle` (`BitBufferRIAAlg` with `bufLen = 1`) and prove:

1. `flip2Alg` + `flip2Oracle` is 100% lazy and valid (`isValidPagingRIA_flip2`).
2. `flip2Alg` + `flip2Oracle` is **strictly `4 / 3`-competitive (`b = 0`) at `α = 1 / 3`** against
   BOTH the lazy demand-paging game `pagingGame P 2 s₀` (`flip2_strictly_competitive_pagingGame`)
   and the general non-lazy paging game `pagingGameGeneral P 2 s₀`
   (`flip2_strictly_competitive_pagingGameGeneral`).
3. Since `4 / 3 < 3 / 2`, this yields 0-sorry refutations under standard Lean axioms of both the
   lazy lower bound (`not_paging_lazy_lower_bound`) and the non-lazy lower bound
   (`not_paging_lower_bound`), already on the `n = k + 1 = 3` instance `Fin 3`
   (`paging_lowerBounds_refutation_nonvacuous`).
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2302_05366

open Cslib.DataStructure.Online
open Cslib.DataStructure.Paging
open Cslib.Probability.PMF

/-! ### General (non-lazy) paging game (`main.tex:972-975`) -/

section GeneralPagingGame

variable {P : Type} [DecidableEq P]

/-- Validity of a general (possibly non-lazy) paging schedule: every cache has size `k` and
contains the requested page. -/
@[expose]
def ValidGeneralSchedule (k : ℕ) : List P → List (Finset P) → Prop
  | [], [] => True
  | p :: ps, s :: ss => ValidCache k s ∧ p ∈ s ∧ ValidGeneralSchedule k ps ss
  | _, _ => False

/-- Total fetch cost of a general (possibly non-lazy) paging schedule from `s₀`: each transition
`s → s'` pays `(s' \ s).card`. -/
@[expose]
def generalScheduleCost : Finset P → List (Finset P) → ℕ
  | _, [] => 0
  | s, s' :: ss => (s' \ s).card + generalScheduleCost s' ss

end GeneralPagingGame

/-- General (non-lazy) paging request-answer minimization game (`main.tex:972-975`). -/
noncomputable abbrev pagingGameGeneral (P : Type) [DecidableEq P] (k : ℕ) (s₀ : Finset P) :
    RAGame where
  Req := P
  Ans := Finset P
  cost σ ans := by
    classical
    exact if ValidGeneralSchedule k σ ans then (generalScheduleCost s₀ ans : ℝ≥0∞) else ⊤

section GeneralPagingGameLemmas

variable {P : Type} [DecidableEq P]

/-- Every valid lazy paging step has fetch cost `(s' \ s).card` equal to `stepCost s p s'`. -/
theorem card_sdiff_eq_stepCost {k : ℕ} {s s' : Finset P} {p : P} (h : ValidStep k s p s') :
    (s' \ s).card = stepCost s p s' := by
  by_cases hp : p ∈ s
  · have heq : s' = s := validStep_hit_eq h hp
    subst heq
    simp [stepCost, hp]
  · have hsub : s' ⊆ insert p s := by simpa [hp] using h.2.2.2
    have hsdiff : s' \ s = {p} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hxs', hxns⟩
        rcases Finset.mem_insert.mp (hsub hxs') with rfl | hxs
        · rfl
        · exact absurd hxs hxns
      · rintro rfl
        exact ⟨h.2.2.1, hp⟩
    rw [hsdiff, Finset.card_singleton]
    simp [stepCost, hp]

/-- Every valid lazy paging schedule is a valid general paging schedule with identical cost. -/
theorem validSchedule_to_general {k : ℕ} :
    ∀ (s₀ : Finset P) (σ : List P) (ans : List (Finset P)),
      (problem P k).ValidSchedule s₀ σ ans →
      ValidGeneralSchedule k σ ans ∧
        generalScheduleCost s₀ ans = (problem P k).scheduleCost s₀ σ ans := by
  intro s₀ σ ans
  induction σ generalizing s₀ ans with
  | nil =>
    intro hv
    cases ans with
    | nil => exact ⟨trivial, rfl⟩
    | cons _ _ => exact absurd hv.length_eq (by simp)
  | cons p ps ih =>
    intro hv
    cases ans with
    | nil => exact absurd hv.length_eq (by simp)
    | cons s ss =>
      rcases hv with ⟨hstep, hrest⟩
      obtain ⟨hgen, hcost⟩ := ih s ss hrest
      refine ⟨⟨hstep.2.1, hstep.2.2.1, hgen⟩, ?_⟩
      change (s \ s₀).card + generalScheduleCost s ss =
        stepCost s₀ p s + (problem P k).scheduleCost s ps ss
      rw [card_sdiff_eq_stepCost hstep, hcost]

private theorem validSchedule_append_singleton {k : ℕ} :
    ∀ (s₀ : Finset P) (rs : List P) (as : List (Finset P)) (p : P) (s' : Finset P),
      (problem P k).ValidSchedule s₀ rs as →
      ValidStep k (as.getLastD s₀) p s' →
      (problem P k).ValidSchedule s₀ (rs ++ [p]) (as ++ [s']) := by
  intro s₀ rs
  induction rs generalizing s₀ with
  | nil =>
    intro as p s' hv hstep
    cases as with
    | nil => exact ⟨hstep, trivial⟩
    | cons _ _ => exact absurd hv.length_eq (by simp)
  | cons r rs ih =>
    intro as p s' hv hstep
    cases as with
    | nil => exact absurd hv.length_eq (by simp)
    | cons a as =>
      rcases hv with ⟨h1, hrest⟩
      refine ⟨h1, ih a as p s' hrest ?_⟩
      simpa only [List.getLastD_cons] using hstep

/-- Every valid lazy paging RIA algorithm has the exact same expected cost in `pagingGameGeneral`
as in `pagingGame`. -/
theorem expectedCost_pagingGameGeneral_eq {k : ℕ} {s₀ : Finset P}
    {A : PMFRIAAlg P (Finset P)} {O : PMFOracle P (Finset P)}
    (hvalid : IsValidPagingRIA k s₀ A O) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (σ : List P) :
    expectedCost (pagingGameGeneral P k s₀) A O α hα0 hα1 σ =
      expectedCost (pagingGame P k s₀) A O α hα0 hα1 σ := by
  have hsup_valid : ∀ (remReqs pastReqs : List P) (pastAns ans : List (Finset P)),
      (problem P k).ValidSchedule s₀ pastReqs pastAns →
      ans ∈ (runFrom A O α hα0 hα1 pastReqs remReqs pastAns).support →
      (problem P k).ValidSchedule s₀ (pastReqs ++ remReqs) ans := by
    intro remReqs
    induction remReqs with
    | nil =>
      intro pastReqs pastAns ans hv hsup
      simp only [runFrom_nil, PMF.support_pure, Set.mem_singleton_iff] at hsup
      subst hsup; simpa using hv
    | cons p rest ih =>
      intro pastReqs pastAns ans hv hsup
      simp only [runFrom_cons, PMF.mem_support_bind_iff] at hsup
      rcases hsup with ⟨s', hs'_sup, hrest_sup⟩
      have hstep : ValidStep k (pastAns.getLastD s₀) p s' := by
        have hspec := hvalid pastReqs p rest pastAns hv
        have hm := mem_support_mixPMF_subset hs'_sup
        rcases hm with hO | hA
        · exact hspec.2 s' hO
        · exact hspec.1 s' hA
      have hv' : (problem P k).ValidSchedule s₀ (pastReqs ++ [p]) (pastAns ++ [s']) :=
        validSchedule_append_singleton s₀ pastReqs pastAns p s' hv hstep
      simpa [List.append_assoc] using ih (pastReqs ++ [p]) (pastAns ++ [s']) ans hv' hrest_sup
  rw [expectedCost_eq_tsum, expectedCost_eq_tsum]
  refine tsum_congr fun ans => ?_
  by_cases h0 : runDist A O α hα0 hα1 σ ans = 0
  · simp [h0]
  · have hsup : ans ∈ (runFrom A O α hα0 hα1 [] σ []).support := by
      rw [← runDist_eq_runFrom]; exact (PMF.mem_support_iff _ _).mpr h0
    have hv : (problem P k).ValidSchedule s₀ σ ans := hsup_valid σ [] [] ans trivial hsup
    obtain ⟨hgen, hcost⟩ := validSchedule_to_general s₀ σ ans hv
    congr 1
    rw [pagingGame_cost_of_valid hv]
    classical
    simp only [hgen, ↓reduceIte, hcost]

end GeneralPagingGameLemmas

/-! ### Exact 2-paging work-function tracker and general lower bound on `OPT` -/

section WorkFunction2

variable {P : Type} [DecidableEq P]

/-- Compact state of the exact 2-paging work function: either `init s₀` before any request, or
`active r L` after a request sequence ending in `r`, where `{ {r, y} | y ∈ L }` is the family of
min-cost 2-element caches (`r ∉ L`, `L.Nonempty`). -/
inductive WF2State (P : Type) where
  | init (s₀ : Finset P)
  | active (r : P) (L : Finset P)

/-- Set of pages appearing in the min-cost caches of `st`. -/
@[expose]
def wfPages : WF2State P → Finset P
  | .init s₀ => s₀
  | .active r L => insert r L

/-- Structural invariant on `WF2State`. -/
@[expose]
def WF2State.WellFormed : WF2State P → Prop
  | .init s₀ => s₀.card = 2
  | .active r L => r ∉ L ∧ L.Nonempty

/-- Single work-function transition `(st', Δw)` on request `p`, where `Δw ∈ {0, 1}` is the exact
increment of the minimum work-function value `w*`. -/
@[expose]
def wfStep (st : WF2State P) (p : P) : WF2State P × ℕ :=
  match st with
  | .init s₀ =>
      if p ∈ s₀ then (.active p (s₀.erase p), 0)
      else (.active p s₀, 1)
  | .active r L =>
      if p = r then (.active r L, 0)
      else if p ∈ L then (.active p {r}, 0)
      else (.active p (insert r L), 1)

/-- Runs `wfStep` over a request prefix `pastReqs` from `init s₀`. -/
@[expose]
def wfRun (s₀ : Finset P) (pastReqs : List P) : WF2State P :=
  pastReqs.foldl (fun st p => (wfStep st p).1) (.init s₀)

/-- Total work-function optimum increment `Δw` over `remReqs` starting from `st`. -/
@[expose]
def wfRemOpt : WF2State P → List P → ℕ
  | _, [] => 0
  | st, p :: ps => (wfStep st p).2 + wfRemOpt (wfStep st p).1 ps

private theorem wfRun_append_singleton (s₀ : Finset P) (pastReqs : List P) (p : P) :
    wfRun s₀ (pastReqs ++ [p]) = (wfStep (wfRun s₀ pastReqs) p).1 := by
  simp [wfRun]

private theorem wfStep_wellFormed {st : WF2State P} (hwf : st.WellFormed) (p : P) :
    (wfStep st p).1.WellFormed := by
  cases st with
  | init s₀ =>
    simp only [WF2State.WellFormed] at hwf
    simp only [wfStep]
    split_ifs with hp
    · refine ⟨Finset.notMem_erase p s₀, ?_⟩
      rw [← Finset.card_pos, Finset.card_erase_of_mem hp]; omega
    · exact ⟨hp, Finset.card_pos.mp (by omega)⟩
  | active r L =>
    rcases hwf with ⟨hrL, hLne⟩
    simp only [wfStep]
    split_ifs with hpr hpL
    · exact ⟨hrL, hLne⟩
    · refine ⟨?_, Finset.singleton_nonempty r⟩
      simp [hpr]
    · exact ⟨by simp [hpr, hpL], Finset.insert_nonempty r L⟩

private theorem wfRun_wellFormed {s₀ : Finset P} (hs₀ : s₀.card = 2) (pastReqs : List P) :
    (wfRun s₀ pastReqs).WellFormed := by
  have hfold : ∀ (l : List P) (st : WF2State P), st.WellFormed →
      (l.foldl (fun s p => (wfStep s p).1) st).WellFormed := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons p ps ih => intro st h; exact ih _ (wfStep_wellFormed h p)
  exact hfold pastReqs (.init s₀) hs₀

private theorem wfRun_active_mem_of_validSchedule {s₀ : Finset P} (hs₀ : ValidCache 2 s₀)
    (pastReqs : List P) (pastAns : List (Finset P))
    (hv : (problem P 2).ValidSchedule s₀ pastReqs pastAns) :
    ValidCache 2 (pastAns.getLastD s₀) ∧
      ∀ r L, wfRun s₀ pastReqs = .active r L → r ∈ pastAns.getLastD s₀ := by
  have hcard : ValidCache 2 (pastAns.getLastD s₀) := by
    induction pastReqs generalizing s₀ pastAns with
    | nil =>
      cases pastAns with
      | nil => exact hs₀
      | cons _ _ => exact absurd hv.length_eq (by simp)
    | cons p ps ih =>
      cases pastAns with
      | nil => exact absurd hv.length_eq (by simp)
      | cons s ss =>
        rcases hv with ⟨hstep, hrest⟩
        have hrec := ih hstep.2.1 ss hrest
        simpa only [List.getLastD_cons] using hrec
  refine ⟨hcard, ?_⟩
  cases hrev : pastReqs.reverse with
  | nil =>
    have hnil : pastReqs = [] := List.reverse_eq_nil_iff.mp hrev
    subst hnil; simp [wfRun]
  | cons last initRev =>
    have hreqs : pastReqs = initRev.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    have hlen : pastAns.length = pastReqs.length := hv.length_eq
    cases hrevA : pastAns.reverse with
    | nil =>
      have hnilA : pastAns = [] := List.reverse_eq_nil_iff.mp hrevA
      rw [hnilA, hreqs] at hlen; simp at hlen
    | cons lastAns initRevA =>
      set initAns := initRevA.reverse
      have hans : pastAns = initAns ++ [lastAns] := by
        have := congrArg List.reverse hrevA
        simpa [initAns] using this
      have hlen_init : initAns.length = initRev.reverse.length := by
        rw [hans, hreqs] at hlen
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      have hlast_step : ValidStep 2 (initAns.getLastD s₀) last lastAns := by
        rw [hreqs, hans] at hv
        have hsplit : ∀ (r1 r2 : List P) (a1 a2 : List (Finset P)) (s : Finset P),
            a1.length = r1.length → (problem P 2).ValidSchedule s (r1 ++ r2) (a1 ++ a2) →
            (problem P 2).ValidSchedule (a1.getLastD s) r2 a2 := by
          intro r1
          induction r1 with
          | nil =>
            intro r2 a1 a2 s hl h
            cases a1 with
            | nil => simpa using h
            | cons _ _ => simp at hl
          | cons x xs ih =>
            intro r2 a1 a2 s hl h
            cases a1 with
            | nil => simp at hl
            | cons y ys =>
              simp only [List.length_cons, Nat.succ.injEq] at hl
              simp only [List.cons_append] at h
              simpa only [List.getLastD_cons] using ih r2 ys a2 y hl h.2
        have hsingle := hsplit initRev.reverse [last] initAns [lastAns] s₀ hlen_init hv
        exact hsingle.1
      intro r L hwf
      rw [hreqs, wfRun_append_singleton] at hwf
      have hreq_eq : r = last := by
        cases hst : wfRun s₀ initRev.reverse with
        | init s =>
          rw [hst] at hwf; simp only [wfStep] at hwf
          split_ifs at hwf <;> cases hwf <;> rfl
        | active r' L' =>
          rw [hst] at hwf; simp only [wfStep] at hwf
          split_ifs at hwf with heq
          · cases hwf; exact heq.symm
          · cases hwf; rfl
          · cases hwf; rfl
      rw [hans, List.getLastD_concat, hreq_eq]
      exact hlast_step.2.2.1

/-- Lower-bound potential `lb(st, S)` measuring distance of a 2-element cache `S` from the min-cost
caches of `st`. -/
private def wfLB (st : WF2State P) (S : Finset P) : ℕ :=
  match st with
  | .init s₀ => (S \ s₀).card
  | .active r L =>
      2 - (if r ∈ S then 1 else 0) - (if (S ∩ L).Nonempty then 1 else 0)

private theorem wfLB_step {st : WF2State P} (hwf : st.WellFormed) {S S' : Finset P}
    (hS : S.card = 2) (hS' : S'.card = 2) {p : P} (hpS' : p ∈ S') :
    (wfStep st p).2 + wfLB (wfStep st p).1 S' ≤ wfLB st S + (S' \ S).card := by
  cases st with
  | init s₀ =>
    simp only [WF2State.WellFormed] at hwf
    have htri : (S' \ s₀).card ≤ (S \ s₀).card + (S' \ S).card := by
      have hsub : S' \ s₀ ⊆ (S \ s₀) ∪ (S' \ S) := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxS', hxns₀⟩
        by_cases hxS : x ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxS, hxns₀⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxS', hxS⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [wfStep, wfLB]
    split_ifs with hps₀
    · simp only [hpS', ↓reduceIte, zero_add]
      by_cases hne : (S' ∩ s₀.erase p).Nonempty
      · simp [hne]
      · simp only [hne, ↓reduceIte]
        have hex : ∃ z ∈ S', z ∉ s₀ := by
          have hcard1 : (S'.erase p).card = 1 := by rw [Finset.card_erase_of_mem hpS', hS']
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (S'.erase p).card)
          have hzp : z ≠ p := (Finset.mem_erase.mp hz).1
          have hzS' : z ∈ S' := (Finset.mem_erase.mp hz).2
          refine ⟨z, hzS', fun hzs₀ => hne ⟨z, Finset.mem_inter.mpr
            ⟨hzS', Finset.mem_erase.mpr ⟨hzp, hzs₀⟩⟩⟩⟩
        obtain ⟨z, hzS', hzns₀⟩ := hex
        have h1 : 1 ≤ (S' \ s₀).card := Finset.card_pos.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hzS', hzns₀⟩⟩
        omega
    · simp only [hpS', ↓reduceIte]
      by_cases hne : (S' ∩ s₀).Nonempty
      · simp only [hne, ↓reduceIte]
        have h1 : 1 ≤ (S' \ s₀).card := Finset.card_pos.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpS', hps₀⟩⟩
        omega
      · simp only [hne, ↓reduceIte]
        have hdisj : Disjoint S' s₀ := Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.not_nonempty_iff_eq_empty.mp hne)
        have h2 : (S' \ s₀).card = 2 := by rw [hdisj.sdiff_eq_left, hS']
        omega
  | active r L =>
    rcases hwf with ⟨hrL, _⟩
    simp only [wfStep]
    by_cases hpr : p = r
    · subst hpr
      simp only [↓reduceIte, wfLB, hpS', zero_add]
      by_cases hne' : (S' ∩ L).Nonempty
      · simp [hne']
      · simp only [hne', ↓reduceIte]
        by_cases h0 : (S' \ S).card = 0
        · have hsub : S' ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
          have heq : S' = S := Finset.eq_of_subset_of_card_le hsub (by omega)
          subst heq
          simp only [hne', ↓reduceIte]
          split_ifs; omega
        · split_ifs <;> omega
    · simp only [hpr, ↓reduceIte]
      by_cases hpL : p ∈ L
      · simp only [hpL, ↓reduceIte, wfLB, hpS', zero_add]
        by_cases hne' : (S' ∩ {r}).Nonempty
        · simp [hne']
        · simp only [hne', ↓reduceIte]
          have hrnS' : r ∉ S' := fun hrS' => hne' ⟨r, Finset.mem_inter.mpr ⟨hrS', by simp⟩⟩
          by_cases h0 : (S' \ S).card = 0
          · have hsub : S' ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
            have heq : S' = S := Finset.eq_of_subset_of_card_le hsub (by omega)
            subst heq
            simp only [hrnS', ↓reduceIte]
            split_ifs <;> omega
          · split_ifs <;> omega
      · simp only [hpL, ↓reduceIte, wfLB, hpS']
        by_cases hne' : (S' ∩ insert r L).Nonempty
        · simp only [hne', ↓reduceIte]
          by_cases h0 : (S' \ S).card = 0
          · have hsub : S' ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
            have heq : S' = S := Finset.eq_of_subset_of_card_le hsub (by omega)
            subst heq
            by_cases hrS : r ∈ S'
            · by_cases hSL : (S' ∩ L).Nonempty
              · exfalso
                obtain ⟨y, hy⟩ := hSL
                have hyS' : y ∈ S' := (Finset.mem_inter.mp hy).1
                have hyL : y ∈ L := (Finset.mem_inter.mp hy).2
                have hne_ry : r ≠ y := fun h => hrL (h ▸ hyL)
                have hsub2 : ({r, y} : Finset P) ⊆ S' := by
                  intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxy
                  · exact hrS
                  · rw [Finset.mem_singleton.mp hxy]; exact hyS'
                have hcard2 : ({r, y} : Finset P).card = 2 := Finset.card_pair hne_ry
                have hEq : ({r, y} : Finset P) = S' :=
                  Finset.eq_of_subset_of_card_le hsub2 (by omega)
                have hp2 : p ∈ ({r, y} : Finset P) := hEq ▸ hpS'
                rcases Finset.mem_insert.mp hp2 with rfl | hpy
                · exact hpr rfl
                · rw [Finset.mem_singleton.mp hpy] at hpL; exact hpL hyL
              · simp [hrS, hSL]
            · simp only [hrS, ↓reduceIte]; split_ifs <;> omega
          · split_ifs <;> omega
        · simp only [hne', ↓reduceIte]
          have hdisj : Disjoint S' (insert r L) := Finset.disjoint_iff_inter_eq_empty.mpr
            (Finset.not_nonempty_iff_eq_empty.mp hne')
          have hsub : S ∩ insert r L ⊆ S \ S' := by
            intro x hx
            exact Finset.mem_sdiff.mpr
              ⟨(Finset.mem_inter.mp hx).1, fun hxS' =>
                Finset.disjoint_left.mp hdisj hxS' (Finset.mem_inter.mp hx).2⟩
          have hcard_eq : (S \ S').card = (S' \ S).card := by
            have h1 := Finset.card_sdiff_add_card_inter S S'
            have h2 := Finset.card_sdiff_add_card_inter S' S
            rw [Finset.inter_comm] at h2
            omega
          have hge : (if r ∈ S then 1 else 0) + (if (S ∩ L).Nonempty then 1 else 0) ≤
              (S ∩ insert r L).card := by
            by_cases hrS : r ∈ S
            · have hdecomp : S ∩ insert r L = insert r (S ∩ L) := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                constructor
                · rintro ⟨hxS, rfl | hxL⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hxS, hxL⟩
                · rintro (rfl | ⟨hxS, hxL⟩)
                  · exact ⟨hrS, Or.inl rfl⟩
                  · exact ⟨hxS, Or.inr hxL⟩
              have hrnot : r ∉ S ∩ L := fun h => hrL (Finset.mem_inter.mp h).2
              rw [hdecomp, Finset.card_insert_of_notMem hrnot]
              by_cases hSL : (S ∩ L).Nonempty
              · have := Finset.card_pos.mpr hSL; simp [hrS, hSL]
              · simp [hrS, hSL]
            · simp only [hrS, ↓reduceIte, zero_add]
              by_cases hSL : (S ∩ L).Nonempty
              · have hsubL : S ∩ L ⊆ S ∩ insert r L :=
                  Finset.inter_subset_inter_left (Finset.subset_insert r L)
                have hpos1 := Finset.card_pos.mpr hSL
                have hle2 := Finset.card_le_card hsubL
                simp only [hSL, ↓reduceIte]; omega
              · simp [hSL]
          have hle := Finset.card_le_card hsub
          omega

/-- Any valid general 2-paging schedule (caches of size `≤ 2`) can be padded to a schedule whose
caches all have exact size `2` without increasing the total fetch cost. -/
private theorem exists_card_two_generalSchedule :
    ∀ (l : List P) (a : List (Finset P)) (S T : Finset P),
      S ⊆ T → T.card = 2 → ValidGeneralSchedule 2 l a →
      ∃ b : List (Finset P),
        (∀ x ∈ b, x.card = 2) ∧ ValidGeneralSchedule 2 l b ∧
        generalScheduleCost T b ≤ generalScheduleCost S a := by
  intro l
  induction l with
  | nil =>
    intro a S T _ _ hv
    cases a with
    | nil => exact ⟨[], by simp, trivial, le_rfl⟩
    | cons _ _ => exact absurd hv id
  | cons p ps ih =>
    intro a S T hST hT hv
    cases a with
    | nil => exact absurd hv id
    | cons S' ss =>
      rcases hv with ⟨hS', hpS', hrest⟩
      have hpad : ∃ T' : Finset P, T'.card = 2 ∧ S' ⊆ T' ∧ (T' \ T).card ≤ (S' \ S).card := by
        have hle2 : S'.card ≤ 2 := hS'
        by_cases h2 : S'.card = 2
        · refine ⟨S', h2, Finset.Subset.refl _, Finset.card_le_card ?_⟩
          exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hST
        · have hcard1 : S'.card = 1 := by
            have := Finset.card_pos.mpr ⟨p, hpS'⟩; omega
          have hS'eq : S' = {p} := by
            have hsub : ({p} : Finset P) ⊆ S' := Finset.singleton_subset_iff.mpr hpS'
            exact (Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])).symm
          have her_pos : 0 < (T.erase p).card := by
            by_cases hpT : p ∈ T
            · rw [Finset.card_erase_of_mem hpT, hT]; omega
            · rw [Finset.erase_eq_of_notMem hpT, hT]; omega
          obtain ⟨q, hq_er⟩ := Finset.card_pos.mp her_pos
          have hqp : q ≠ p := (Finset.mem_erase.mp hq_er).1
          have hqT : q ∈ T := (Finset.mem_erase.mp hq_er).2
          refine ⟨{p, q}, Finset.card_pair hqp.symm, by rw [hS'eq]; simp, ?_⟩
          refine Finset.card_le_card fun x hx => ?_
          rcases Finset.mem_sdiff.mp hx with ⟨hxpair, hxnT⟩
          rcases Finset.mem_insert.mp hxpair with rfl | hxq
          · exact Finset.mem_sdiff.mpr ⟨hpS', fun hpS => hxnT (hST hpS)⟩
          · rw [Finset.mem_singleton.mp hxq] at hxnT; exact absurd hqT hxnT
      obtain ⟨T', hT'card, hS'T', hstep_le⟩ := hpad
      obtain ⟨bs, hbs_card, hbs_v, hbs_cost⟩ := ih ss S' T' hS'T' hT'card hrest
      refine ⟨T' :: bs, ?_, ⟨by simp [ValidCache, hT'card], hS'T' hpS', hbs_v⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxb
        · exact hT'card
        · exact hbs_card x hxb
      · simp only [generalScheduleCost]; omega

/-- Exact lower bound: `wfRemOpt (.init s₀) σ` lower-bounds the fetch cost of EVERY valid general
(possibly non-lazy) 2-paging schedule on `σ`. -/
theorem wfOpt_le_generalScheduleCost {s₀ : Finset P} (hs₀ : s₀.card = 2)
    (σ : List P) (ans : List (Finset P)) (hv : ValidGeneralSchedule 2 σ ans) :
    wfRemOpt (.init s₀) σ ≤ generalScheduleCost s₀ ans := by
  obtain ⟨b, hb_card, hb_v, hb_cost⟩ :=
    exists_card_two_generalSchedule σ ans s₀ s₀ (Finset.Subset.refl s₀) hs₀ hv
  have hgo : ∀ (l : List P) (a : List (Finset P)) (st : WF2State P) (S : Finset P),
      st.WellFormed → S.card = 2 → (∀ x ∈ a, x.card = 2) → ValidGeneralSchedule 2 l a →
      wfRemOpt st l ≤ wfLB st S + generalScheduleCost S a := by
    intro l
    induction l with
    | nil =>
      intro a st S _ _ _ _
      simp [wfRemOpt]
    | cons p ps ih =>
      intro a st S hwf hS ha_card hga
      cases a with
      | nil => exact absurd hga id
      | cons S' ss =>
        rcases hga with ⟨_, hpS', hrest⟩
        have hS' : S'.card = 2 := ha_card S' List.mem_cons_self
        have hstep := wfLB_step hwf hS hS' hpS'
        have hrec := ih ss (wfStep st p).1 S' (wfStep_wellFormed hwf p) hS'
          (fun x hx => ha_card x (List.mem_cons_of_mem S' hx)) hrest
        simp only [wfRemOpt, generalScheduleCost]
        omega
  have h0 := hgo σ b (.init s₀) s₀ hs₀ hs₀ hb_card hb_v
  simp only [wfLB, Finset.sdiff_self, Finset.card_empty, zero_add] at h0
  exact h0.trans hb_cost

/-- `wfRemOpt (.init s₀) σ` lower-bounds `(pagingGameGeneral P 2 s₀).optCost σ`. -/
theorem wfOpt_le_pagingGameGeneral_optCost {s₀ : Finset P} (hs₀ : s₀.card = 2) (σ : List P) :
    (wfRemOpt (.init s₀) σ : ℝ≥0∞) ≤ (pagingGameGeneral P 2 s₀).optCost σ := by
  refine RAGame.le_optCost _ fun ans _ => ?_
  dsimp only [pagingGameGeneral]
  by_cases hv : ValidGeneralSchedule 2 σ ans
  · simp only [hv, ↓reduceIte]
    exact Nat.cast_le.mpr (wfOpt_le_generalScheduleCost hs₀ σ ans hv)
  · simp only [hv, ↓reduceIte]; exact le_top

/-- `wfRemOpt (.init s₀) σ` lower-bounds `(pagingGame P 2 s₀).optCost σ`. -/
theorem wfOpt_le_pagingGame_optCost {s₀ : Finset P} (hs₀ : s₀.card = 2) (σ : List P) :
    (wfRemOpt (.init s₀) σ : ℝ≥0∞) ≤ (pagingGame P 2 s₀).optCost σ := by
  refine le_pagingGame_optCost fun ans hv => ?_
  obtain ⟨hgen, hcost⟩ := validSchedule_to_general s₀ σ ans hv
  rw [← hcost]
  exact Nat.cast_le.mpr (wfOpt_le_generalScheduleCost hs₀ σ ans hgen)

end WorkFunction2

/-! ### The 1-bit lazy randomness-oblivious algorithm `flip2Alg` and oracle `flip2Oracle` -/

section Flip2Counterexample

variable {P : Type} [DecidableEq P]

/-- Canonical extraction of the two distinct pages `(u, v)` of a 2-element cache `C`. -/
private noncomputable def cachePair (C : Finset P) : Option (P × P) :=
  if h : C.card = 2 then
    let u := (Finset.card_pos.mp (by omega : 0 < C.card)).choose
    have hu : u ∈ C := (Finset.card_pos.mp (by omega : 0 < C.card)).choose_spec
    let v := (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega :
      0 < (C.erase u).card)).choose
    some (u, v)
  else
    none

private theorem cachePair_spec {C : Finset P} (hC : C.card = 2) :
    ∃ u v : P, cachePair C = some (u, v) ∧ u ≠ v ∧ C = {u, v} := by
  unfold cachePair
  simp only [hC, ↓reduceDIte]
  set u := (Finset.card_pos.mp (by omega : 0 < C.card)).choose
  have hu : u ∈ C := (Finset.card_pos.mp (by omega : 0 < C.card)).choose_spec
  set v := (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega :
    0 < (C.erase u).card)).choose
  have hv_er : v ∈ C.erase u :=
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega :
      0 < (C.erase u).card)).choose_spec
  have hvu : v ≠ u := (Finset.mem_erase.mp hv_er).1
  have hv : v ∈ C := (Finset.mem_erase.mp hv_er).2
  have hsub : ({u, v} : Finset P) ⊆ C := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxv
    · exact hu
    · rw [Finset.mem_singleton.mp hxv]; exact hv
  have hEq : ({u, v} : Finset P) = C :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hvu.symm, hC])
  exact ⟨u, v, rfl, hvu.symm, hEq.symm⟩

/-- Lookahead to the next work-function reset from `st` along `futReqs`: returns `(s, optQ)` where
`s` is the number of growth steps (`Δw = 1`) before the first reset (or end of sequence), and
`optQ = some q` if a reset occurs at page `q` (else `none`). -/
@[expose]
def nextResetInfo : WF2State P → List P → ℕ × Option P
  | _, [] => (0, none)
  | .init s₀, p :: ps =>
      if p ∈ s₀ then nextResetInfo (.active p (s₀.erase p)) ps
      else
        let res := nextResetInfo (.active p s₀) ps
        (res.1 + 1, res.2)
  | .active r L, p :: ps =>
      if p = r then nextResetInfo (.active r L) ps
      else if p ∈ L then (0, some p)
      else
        let res := nextResetInfo (.active p (insert r L)) ps
        (res.1 + 1, res.2)

/-- **1-bit, `α`-oblivious, lazy, randomness-oblivious 2-paging algorithm `flip2Alg`**:
- On a hit (`p ∈ C`): stays in `C` (100% lazy).
- On a work-function reset miss (`st = active r L`, `p ∈ L`, `p ∉ C`): deterministically evicts
  the non-`r` page, transitioning to `{p, r}`.
- On a work-function growth miss (`p ∉ wfPages st`): reads 1 bit `buf 0` (`false` keeps the first
  page of `C`, `true` keeps the second). -/
noncomputable def flip2Alg (s₀ : Finset P) : BitBufferRIAAlg P (Finset P) where
  bufLen := 1
  step pastReqs p pastAns buf :=
    let C := pastAns.getLastD s₀
    if p ∈ C then C
    else
      match wfRun s₀ pastReqs with
      | .active r L =>
          if p ∈ L ∧ r ∈ C then {p, r}
          else
            match cachePair C with
            | some (u, v) => if buf 0 then {p, v} else {p, u}
            | none => insert p C
      | .init _ =>
          match cachePair C with
          | some (u, v) => if buf 0 then {p, v} else {p, u}
          | none => insert p C

/-- **Omniscient 1-bit oracle `flip2Oracle`** for `flip2Alg`: on any growth miss, peeks ahead to
the next reset page `q*` (via `nextResetInfo`) and advises the bit that keeps `q*` in cache. -/
noncomputable def flip2Oracle (s₀ : Finset P) :
    BitBufferOracle P (Finset P) (flip2Alg s₀).bufLen where
  advice pastReqs p futReqs pastAns :=
    let C := pastAns.getLastD s₀
    let st := wfRun s₀ pastReqs
    let optQ := (nextResetInfo (wfStep st p).1 futReqs).2
    match cachePair C with
    | some (u, _) => fun _ => decide (optQ ≠ some u)
    | none => fun _ => false

/-- Every step of `flip2Alg` (for ANY 1-bit buffer `buf`) is a valid lazy 2-paging transition. -/
private theorem flip2Alg_validStep {s₀ : Finset P} (hs₀ : ValidCache 2 s₀)
    (pastReqs : List P) (p : P) (pastAns : List (Finset P))
    (hv : (problem P 2).ValidSchedule s₀ pastReqs pastAns)
    (buf : Fin (flip2Alg s₀).bufLen → Bool) :
    ValidStep 2 (pastAns.getLastD s₀) p ((flip2Alg s₀).step pastReqs p pastAns buf) := by
  obtain ⟨hC, _⟩ := wfRun_active_mem_of_validSchedule hs₀ pastReqs pastAns hv
  set C := pastAns.getLastD s₀
  have hkeep : ∀ w ∈ C, p ∉ C → ValidStep 2 C p {p, w} := by
    intro w hwC hpC
    have hpne : p ≠ w := fun h => hpC (h ▸ hwC)
    refine ⟨hC, by rw [Finset.card_pair hpne], Finset.mem_insert_self p {w}, ?_⟩
    simp only [hpC, ↓reduceIte]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxw
    · exact Finset.mem_insert_self _ C
    · rw [Finset.mem_singleton.mp hxw]; exact Finset.mem_insert_of_mem hwC
  have hsmall : C.card ≠ 2 → p ∉ C → ValidStep 2 C p (insert p C) := by
    intro hne hpC
    have hlt : C.card ≤ 1 := by have : C.card ≤ 2 := hC; omega
    refine ⟨hC, ?_, Finset.mem_insert_self p C, by simp [hpC]⟩
    have := Finset.card_insert_le p C
    exact Nat.le_trans this (by omega)
  by_cases hpC : p ∈ C
  · have hEq : (flip2Alg s₀).step pastReqs p pastAns buf = C := by
      dsimp only [flip2Alg]; simp only [C, hpC, ↓reduceIte]
    rw [hEq]
    exact ⟨hC, hC, hpC, by simp [hpC]⟩
  · dsimp only [flip2Alg]
    change ValidStep 2 C p (if p ∈ C then C else
      match wfRun s₀ pastReqs with
      | .active r L =>
          if p ∈ L ∧ r ∈ C then {p, r}
          else
            match cachePair C with
            | some (u, v) => if buf ⟨0, Nat.zero_lt_one⟩ then {p, v} else {p, u}
            | none => insert p C
      | .init _ =>
          match cachePair C with
          | some (u, v) => if buf ⟨0, Nat.zero_lt_one⟩ then {p, v} else {p, u}
          | none => insert p C)
    simp only [hpC, ↓reduceIte]
    by_cases hC2 : C.card = 2
    · obtain ⟨u, v, hpair, _, hCeq⟩ := cachePair_spec hC2
      cases wfRun s₀ pastReqs with
      | init s =>
        dsimp only
        simp only [hpair]
        cases buf ⟨0, Nat.zero_lt_one⟩
        · exact hkeep u (by rw [hCeq]; simp) hpC
        · exact hkeep v (by rw [hCeq]; simp) hpC
      | active r L =>
        dsimp only
        by_cases hres : p ∈ L ∧ r ∈ C
        · simp only [hres]
          exact hkeep r hres.2 hpC
        · simp only [hres, ↓reduceIte, hpair]
          cases buf ⟨0, Nat.zero_lt_one⟩
          · exact hkeep u (by rw [hCeq]; simp) hpC
          · exact hkeep v (by rw [hCeq]; simp) hpC
    · have hpair : cachePair C = none := by unfold cachePair; simp [hC2]
      cases wfRun s₀ pastReqs with
      | init s => dsimp only; simp only [hpair]; exact hsmall hC2 hpC
      | active r L =>
        dsimp only
        by_cases hres : p ∈ L ∧ r ∈ C
        · simp only [hres]
          exact hkeep r hres.2 hpC
        · simp only [hres, ↓reduceIte, hpair]; exact hsmall hC2 hpC

/-- `flip2Alg` with `flip2Oracle` is a valid lazy 2-paging RIA algorithm. -/
theorem isValidPagingRIA_flip2 {s₀ : Finset P} (hs₀ : ValidCache 2 s₀) :
    IsValidPagingRIA 2 s₀ (flip2Alg s₀).toPMF ((flip2Oracle s₀).toPMF (flip2Alg s₀)) := by
  intro pastReqs p futReqs pastAns hv
  refine ⟨fun s' hs' => ?_, fun s' hs' => ?_⟩
  · rw [BitBufferRIAAlg.mem_support_toPMF_randStep] at hs'
    rcases hs' with ⟨buf, rfl⟩
    exact flip2Alg_validStep hs₀ pastReqs p pastAns hv buf
  · rw [BitBufferOracle.toPMF_oracleStep, PMF.support_pure, Set.mem_singleton_iff] at hs'
    subst hs'
    exact flip2Alg_validStep hs₀ pastReqs p pastAns hv _

/-- Exact rational lookahead potential `flip2Bonus` certifying strict `4 / 3`-competitiveness of
`flip2Alg` at `α = 1 / 3`. -/
private noncomputable def flip2Bonus (st : WF2State P) (C : Finset P)
    (s_rem : ℕ) (optQ : Option P) : ℝ≥0∞ :=
  match optQ with
  | none => 0
  | some q =>
      if q ∈ C ∨ q ∉ wfPages st then 0
      else if s_rem = 0 then 1
      else if s_rem = 1 then (2 : ℝ≥0∞) / 3
      else if s_rem = 2 then (1 : ℝ≥0∞) / 3
      else 0

/-- Cache compatibility invariant for `flip2Alg`: `C` is always a min-cost cache of `st`. -/
private def Flip2Inv (st : WF2State P) (C : Finset P) : Prop :=
  C.card = 2 ∧ C ⊆ wfPages st ∧
    match st with
    | .init s₀ => C = s₀
    | .active r _ => r ∈ C

private theorem flip2Bonus_zero_of_eq {st : WF2State P} {C : Finset P}
    (heq : wfPages st = C) (s_rem : ℕ) (optQ : Option P) :
    flip2Bonus st C s_rem optQ = 0 := by
  cases optQ with
  | none => rfl
  | some q =>
    simp only [flip2Bonus, heq]
    by_cases h : q ∈ C <;> simp [h]

private theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℝ≥0∞) :
    (∑ buf : Fin 1 → Bool, f buf) = f (fun _ => false) + f (fun _ => true) := by
  have heq : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
    ext buf
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : buf 0
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h0
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h => by
    have := congrFun h 0; simp at this
  rw [heq, Finset.sum_pair hne]

private theorem flip2_sum_buf (s₀ : Finset P)
    (f : (Fin (flip2Alg s₀).bufLen → Bool) → ℝ≥0∞) :
    (∑ buf : Fin (flip2Alg s₀).bufLen → Bool, f buf) =
      f (fun _ => false) + f (fun _ => true) :=
  sum_fin1_bool f

private theorem tsum_pure_mul_lb {α : Type} (a : α) (f : α → ℝ≥0∞) :
    (∑' x, PMF.pure a x * f x) = f a := by
  rw [tsum_eq_single a (fun b hb => by simp [PMF.pure_apply, hb])]
  simp [PMF.pure_apply]

private theorem flip2_expectedAdditive_le {s₀ : Finset P} (hs₀ : s₀.card = 2) :
    ∀ (remReqs pastReqs : List P) (pastAns : List (Finset P)),
      Flip2Inv (wfRun s₀ pastReqs) (pastAns.getLastD s₀) →
      expectedAdditiveFrom (pagingStepCostFn s₀) (flip2Alg s₀).toPMF
          ((flip2Oracle s₀).toPMF (flip2Alg s₀)) (1 / 3) (by norm_num) (by norm_num)
          pastReqs remReqs pastAns ≤
        ((4 : ℝ≥0∞) / 3) * (wfRemOpt (wfRun s₀ pastReqs) remReqs : ℝ≥0∞) +
          flip2Bonus (wfRun s₀ pastReqs) (pastAns.getLastD s₀)
            (nextResetInfo (wfRun s₀ pastReqs) remReqs).1
            (nextResetInfo (wfRun s₀ pastReqs) remReqs).2 := by
  intro remReqs
  induction remReqs with
  | nil =>
    intro pastReqs pastAns _
    simp [expectedAdditiveFrom_nil]
  | cons p rest ih =>
    intro pastReqs pastAns hinv
    set C := pastAns.getLastD s₀
    set st := wfRun s₀ pastReqs
    have hCcard : C.card = 2 := hinv.1
    have hCsub : C ⊆ wfPages st := hinv.2.1
    have hwf : st.WellFormed := wfRun_wellFormed hs₀ pastReqs
    have h13 : ENNReal.ofReal (1 / 3 : ℝ) = (1 : ℝ≥0∞) / 3 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    have h23 : ENNReal.ofReal (1 - (1 / 3 : ℝ)) = (2 : ℝ≥0∞) / 3 := by
      rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
        ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    have hstep_run : ∀ s', wfRun s₀ (pastReqs ++ [p]) = (wfStep st p).1 ∧
        (pastAns ++ [s']).getLastD s₀ = s' := fun s' =>
      ⟨wfRun_append_singleton s₀ pastReqs p, List.getLastD_concat⟩
    rw [expectedAdditiveFrom_cons, tsum_mixPMF_mul, BitBufferOracle.toPMF_oracleStep,
      tsum_pure_mul_lb, BitBufferRIAAlg.tsum_toPMF_randStep_mul, flip2_sum_buf, h13, h23]
    have hinv_const : ∀ s', (∀ buf, (flip2Alg s₀).step pastReqs p pastAns buf = s') →
        (1 : ℝ≥0∞) / 3 * (pagingStepCostFn s₀ pastReqs p pastAns s' +
            expectedAdditiveFrom (pagingStepCostFn s₀) (flip2Alg s₀).toPMF
              ((flip2Oracle s₀).toPMF (flip2Alg s₀)) (1 / 3) (by norm_num) (by norm_num)
              (pastReqs ++ [p]) rest (pastAns ++ [s'])) +
          (2 : ℝ≥0∞) / 3 * (((2 ^ (flip2Alg s₀).bufLen : ℕ) : ℝ≥0∞)⁻¹ *
            ((pagingStepCostFn s₀ pastReqs p pastAns s' +
              expectedAdditiveFrom (pagingStepCostFn s₀) (flip2Alg s₀).toPMF
                ((flip2Oracle s₀).toPMF (flip2Alg s₀)) (1 / 3) (by norm_num) (by norm_num)
                (pastReqs ++ [p]) rest (pastAns ++ [s'])) +
            (pagingStepCostFn s₀ pastReqs p pastAns s' +
              expectedAdditiveFrom (pagingStepCostFn s₀) (flip2Alg s₀).toPMF
                ((flip2Oracle s₀).toPMF (flip2Alg s₀)) (1 / 3) (by norm_num) (by norm_num)
                (pastReqs ++ [p]) rest (pastAns ++ [s'])))) =
        pagingStepCostFn s₀ pastReqs p pastAns s' +
          expectedAdditiveFrom (pagingStepCostFn s₀) (flip2Alg s₀).toPMF
            ((flip2Oracle s₀).toPMF (flip2Alg s₀)) (1 / 3) (by norm_num) (by norm_num)
            (pastReqs ++ [p]) rest (pastAns ++ [s']) := by
      intro s' _
      set X := pagingStepCostFn s₀ pastReqs p pastAns s' +
        expectedAdditiveFrom (pagingStepCostFn s₀) (flip2Alg s₀).toPMF
          ((flip2Oracle s₀).toPMF (flip2Alg s₀)) (1 / 3) (by norm_num) (by norm_num)
          (pastReqs ++ [p]) rest (pastAns ++ [s'])
      have h2inv : (((2 ^ (flip2Alg s₀).bufLen : ℕ) : ℝ≥0∞)⁻¹) = (1 : ℝ≥0∞) / 2 := by
        simp [flip2Alg, one_div]
      rw [h2inv]
      have h2x : (1 : ℝ≥0∞) / 2 * (X + X) = X := by
        rw [← two_mul, ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
          one_mul]
      rw [h2x, ← add_mul, ← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num), one_mul]
    by_cases hpC : p ∈ C
    · -- Case 1: HIT (`p ∈ C`, cost `0`, deterministic `C`)
      have hstep_eq : ∀ buf, (flip2Alg s₀).step pastReqs p pastAns buf = C := fun buf => by
        dsimp only [flip2Alg]; simp only [C, hpC, ↓reduceIte]
      simp_rw [hstep_eq]
      rw [hinv_const C hstep_eq]
      have hcost0 : pagingStepCostFn s₀ pastReqs p pastAns C = 0 :=
        pagingStepCostFn_of_mem hpC
      rw [hcost0, zero_add]
      cases hst : st with
      | init s =>
        have hCs : C = s := by simpa [hst, Flip2Inv] using hinv.2.2
        have hps : p ∈ s := hCs ▸ hpC
        have hinv' : Flip2Inv (wfRun s₀ (pastReqs ++ [p])) ((pastAns ++ [C]).getLastD s₀) := by
          rw [(hstep_run C).1, (hstep_run C).2, hst]
          simp only [wfStep, hps, ↓reduceIte, Flip2Inv, wfPages]
          refine ⟨hCcard, ?_, hpC⟩
          rw [Finset.insert_erase hps, hCs]
        have hrec := ih (pastReqs ++ [p]) (pastAns ++ [C]) hinv'
        rw [(hstep_run C).1, (hstep_run C).2, hst] at hrec
        simp only [wfStep, hps, ↓reduceIte] at hrec
        have hwfEq : wfPages (WF2State.active p (s.erase p)) = C := by
          simp [wfPages, Finset.insert_erase hps, hCs]
        have hb0 := flip2Bonus_zero_of_eq hwfEq
          (nextResetInfo (.active p (s.erase p)) rest).1
          (nextResetInfo (.active p (s.erase p)) rest).2
        rw [hb0, add_zero] at hrec
        calc _ ≤ (4 : ℝ≥0∞) / 3 * (wfRemOpt (.active p (s.erase p)) rest : ℝ≥0∞) := hrec
          _ ≤ _ := by
              simp only [wfRemOpt, wfStep, hps, ↓reduceIte, zero_add]
              exact le_self_add
      | active r L =>
        have hrC : r ∈ C := by simpa [hst, Flip2Inv] using hinv.2.2
        by_cases hpr : p = r
        · subst hpr
          have hinv' : Flip2Inv (wfRun s₀ (pastReqs ++ [p])) ((pastAns ++ [C]).getLastD s₀) := by
            rw [(hstep_run C).1, (hstep_run C).2, hst]
            simp only [wfStep, ↓reduceIte]
            exact hst ▸ hinv
          have hrec := ih (pastReqs ++ [p]) (pastAns ++ [C]) hinv'
          rw [(hstep_run C).1, (hstep_run C).2, hst] at hrec
          simpa [wfRemOpt, wfStep, nextResetInfo] using hrec
        · have hpL : p ∈ L := by
            have hpW : p ∈ insert r L := by
              have := hCsub hpC; rwa [hst, wfPages] at this
            exact (Finset.mem_insert.mp hpW).resolve_left hpr
          have hCeq : C = {p, r} := by
            have hsub : ({p, r} : Finset P) ⊆ C := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxr
              · exact hpC
              · rw [Finset.mem_singleton.mp hxr]; exact hrC
            exact (Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_pair hpr, hCcard])).symm
          have hinv' : Flip2Inv (wfRun s₀ (pastReqs ++ [p])) ((pastAns ++ [C]).getLastD s₀) := by
            rw [(hstep_run C).1, (hstep_run C).2, hst]
            simp only [wfStep, hpr, hpL, ↓reduceIte, Flip2Inv, wfPages]
            exact ⟨hCcard, by rw [hCeq], hpC⟩
          have hrec := ih (pastReqs ++ [p]) (pastAns ++ [C]) hinv'
          rw [(hstep_run C).1, (hstep_run C).2, hst] at hrec
          simp only [wfStep, hpr, hpL, ↓reduceIte] at hrec
          have hwfEq : wfPages (WF2State.active p {r}) = C := by simp [wfPages, hCeq]
          rw [flip2Bonus_zero_of_eq hwfEq, add_zero] at hrec
          calc _ ≤ (4 : ℝ≥0∞) / 3 * (wfRemOpt (.active p {r}) rest : ℝ≥0∞) := hrec
            _ ≤ _ := by
                simp only [wfRemOpt, wfStep, hpr, hpL, ↓reduceIte, zero_add]
                exact le_self_add
    · -- Case 2: MISS (`p ∉ C`, cost `1`)
      by_cases hreset : ∃ r L, st = .active r L ∧ p ∈ L
      · -- Subcase 2A: RESET miss (`st = active r L`, `p ∈ L`, `p ∉ C`)
        rcases hreset with ⟨r, L, hst, hpL⟩
        have hrC : r ∈ C := by simpa [hst, Flip2Inv] using hinv.2.2
        have hpr : p ≠ r := fun h => hpC (h ▸ hrC)
        have hstep_eq : ∀ buf, (flip2Alg s₀).step pastReqs p pastAns buf = {p, r} := fun buf => by
          dsimp only [flip2Alg]
          rw [show pastAns.getLastD s₀ = C from rfl, show wfRun s₀ pastReqs = st from rfl, hst]
          simp only [hpC, ↓reduceIte, hpL, hrC, and_self]
        simp_rw [hstep_eq]
        rw [hinv_const {p, r} hstep_eq]
        have hcost1 : pagingStepCostFn s₀ pastReqs p pastAns {p, r} = 1 :=
          pagingStepCostFn_of_notMem hpC
        rw [hcost1]
        have hinv' : Flip2Inv (wfRun s₀ (pastReqs ++ [p]))
            ((pastAns ++ [{p, r}]).getLastD s₀) := by
          rw [(hstep_run {p, r}).1, (hstep_run {p, r}).2, hst]
          simp only [wfStep, hpr, hpL, ↓reduceIte, Flip2Inv, wfPages]
          exact ⟨Finset.card_pair hpr, Finset.Subset.refl _, Finset.mem_insert_self p {r}⟩
        have hrec := ih (pastReqs ++ [p]) (pastAns ++ [{p, r}]) hinv'
        rw [(hstep_run {p, r}).1, (hstep_run {p, r}).2, hst] at hrec
        simp only [wfStep, hpr, hpL, ↓reduceIte] at hrec
        have hwfEq : wfPages (WF2State.active p {r}) = {p, r} := rfl
        rw [flip2Bonus_zero_of_eq hwfEq, add_zero] at hrec
        have hb1 : flip2Bonus (.active r L) C
            (nextResetInfo (.active r L) (p :: rest)).1
            (nextResetInfo (.active r L) (p :: rest)).2 = 1 := by
          simp only [nextResetInfo, hpr, hpL, ↓reduceIte, flip2Bonus, wfPages]
          have hpW : p ∈ insert r L := Finset.mem_insert_of_mem hpL
          simp [hpC, hpW]
        rw [hst]
        calc 1 + expectedAdditiveFrom (pagingStepCostFn s₀) (flip2Alg s₀).toPMF
                ((flip2Oracle s₀).toPMF (flip2Alg s₀)) (1 / 3) (by norm_num) (by norm_num)
                (pastReqs ++ [p]) rest (pastAns ++ [{p, r}])
            ≤ 1 + (4 : ℝ≥0∞) / 3 * (wfRemOpt (.active p {r}) rest : ℝ≥0∞) :=
              add_le_add_right hrec 1
          _ = (4 : ℝ≥0∞) / 3 * (wfRemOpt (.active r L) (p :: rest) : ℝ≥0∞) +
                flip2Bonus (.active r L) C (nextResetInfo (.active r L) (p :: rest)).1
                  (nextResetInfo (.active r L) (p :: rest)).2 := by
              rw [hb1]; simp only [wfRemOpt, wfStep, hpr, hpL, ↓reduceIte, zero_add]; ring
      · -- Subcase 2B: GROWTH miss (`p ∉ wfPages st`, `Δw = 1`)
        have hpNotW : p ∉ wfPages st := by
          cases hst : st with
          | init s =>
            have hCs : C = s := by simpa [hst, Flip2Inv] using hinv.2.2
            simpa [wfPages, hCs] using hpC
          | active r L =>
            have hrC : r ∈ C := by simpa [hst, Flip2Inv] using hinv.2.2
            have hpr : p ≠ r := fun h => hpC (h ▸ hrC)
            have hpnotL : p ∉ L := fun hpL => hreset ⟨r, L, hst, hpL⟩
            simp [wfPages, hpr, hpnotL]
        have hstep_wf : wfStep st p = (.active p (wfPages st), 1) := by
          cases hst : st with
          | init s =>
            have hps : p ∉ s := by simpa [wfPages, hst] using hpNotW
            simp [wfStep, wfPages, hps]
          | active r L =>
            have hpr : p ≠ r := fun h => hpNotW (by simp [wfPages, hst, h])
            have hpL : p ∉ L := fun h => hpNotW (by simp [wfPages, hst, h])
            simp [wfStep, wfPages, hpr, hpL]
        have hnext_eq : nextResetInfo st (p :: rest) =
            ((nextResetInfo (.active p (wfPages st)) rest).1 + 1,
             (nextResetInfo (.active p (wfPages st)) rest).2) := by
          cases hst : st with
          | init s =>
            have hps : p ∉ s := by simpa [wfPages, hst] using hpNotW
            simp [nextResetInfo, wfPages, hps]
          | active r L =>
            have hpr : p ≠ r := fun h => hpNotW (by simp [wfPages, hst, h])
            have hpL : p ∉ L := fun h => hpNotW (by simp [wfPages, hst, h])
            simp [nextResetInfo, wfPages, hpr, hpL]
        obtain ⟨u, v, hpair, huv, hCeq⟩ := cachePair_spec hCcard
        have huC : u ∈ C := by rw [hCeq]; simp
        have hvC : v ∈ C := by rw [hCeq]; simp
        have hpu : p ≠ u := fun h => hpC (h ▸ huC)
        have hpv : p ≠ v := fun h => hpC (h ▸ hvC)
        have hstep_buf : ∀ buf : Fin (flip2Alg s₀).bufLen → Bool,
            (flip2Alg s₀).step pastReqs p pastAns buf =
              if buf ⟨0, Nat.zero_lt_one⟩ then {p, v} else {p, u} := by
          intro buf
          dsimp only [flip2Alg]
          rw [show pastAns.getLastD s₀ = C from rfl, show wfRun s₀ pastReqs = st from rfl]
          simp only [hpC, ↓reduceIte]
          cases hst : st with
          | init s =>
            dsimp only
            simp only [hpair]
            rfl
          | active r L =>
            dsimp only
            have hpnotL : p ∉ L := fun hpL => hreset ⟨r, L, hst, hpL⟩
            have hnotres : ¬ (p ∈ L ∧ r ∈ C) := fun h => hpnotL h.1
            simp only [hnotres, ↓reduceIte, hpair]
            rfl
        have hinv_u : Flip2Inv (wfRun s₀ (pastReqs ++ [p]))
            ((pastAns ++ [{p, u}]).getLastD s₀) := by
          rw [(hstep_run {p, u}).1, (hstep_run {p, u}).2, hstep_wf]
          refine ⟨Finset.card_pair hpu, ?_, Finset.mem_insert_self p {u}⟩
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxu
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hxu]; exact Finset.mem_insert_of_mem (hCsub huC)
        have hinv_v : Flip2Inv (wfRun s₀ (pastReqs ++ [p]))
            ((pastAns ++ [{p, v}]).getLastD s₀) := by
          rw [(hstep_run {p, v}).1, (hstep_run {p, v}).2, hstep_wf]
          refine ⟨Finset.card_pair hpv, ?_, Finset.mem_insert_self p {v}⟩
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxv
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hxv]; exact Finset.mem_insert_of_mem (hCsub hvC)
        set s' := (nextResetInfo (.active p (wfPages st)) rest).1
        set optQ' := (nextResetInfo (.active p (wfPages st)) rest).2
        set W : ℝ≥0∞ := (4 : ℝ≥0∞) / 3 * (wfRemOpt (.active p (wfPages st)) rest : ℝ≥0∞)
        have hrec_u : pagingStepCostFn s₀ pastReqs p pastAns {p, u} +
            expectedAdditiveFrom (pagingStepCostFn s₀) (flip2Alg s₀).toPMF
              ((flip2Oracle s₀).toPMF (flip2Alg s₀)) (1 / 3) (by norm_num) (by norm_num)
              (pastReqs ++ [p]) rest (pastAns ++ [{p, u}]) ≤
            1 + W + flip2Bonus (.active p (wfPages st)) {p, u} s' optQ' := by
          have hc1 : pagingStepCostFn s₀ pastReqs p pastAns {p, u} = 1 :=
            pagingStepCostFn_of_notMem hpC
          have hr := ih (pastReqs ++ [p]) (pastAns ++ [{p, u}]) hinv_u
          rw [(hstep_run {p, u}).1, (hstep_run {p, u}).2, hstep_wf] at hr
          rw [hc1, add_assoc]
          exact add_le_add_right hr 1
        have hrec_v : pagingStepCostFn s₀ pastReqs p pastAns {p, v} +
            expectedAdditiveFrom (pagingStepCostFn s₀) (flip2Alg s₀).toPMF
              ((flip2Oracle s₀).toPMF (flip2Alg s₀)) (1 / 3) (by norm_num) (by norm_num)
              (pastReqs ++ [p]) rest (pastAns ++ [{p, v}]) ≤
            1 + W + flip2Bonus (.active p (wfPages st)) {p, v} s' optQ' := by
          have hc1 : pagingStepCostFn s₀ pastReqs p pastAns {p, v} = 1 :=
            pagingStepCostFn_of_notMem hpC
          have hr := ih (pastReqs ++ [p]) (pastAns ++ [{p, v}]) hinv_v
          rw [(hstep_run {p, v}).1, (hstep_run {p, v}).2, hstep_wf] at hr
          rw [hc1, add_assoc]
          exact add_le_add_right hr 1
        have horc_bit : (flip2Oracle s₀).advice pastReqs p rest pastAns ⟨0, Nat.zero_lt_one⟩ =
            decide (optQ' ≠ some u) := by
          dsimp only [flip2Oracle]
          rw [show pastAns.getLastD s₀ = C from rfl, hpair]
          simp only [st, hstep_wf, optQ']
        have hstep_f : (flip2Alg s₀).step pastReqs p pastAns (fun _ => false) = {p, u} := by
          rw [hstep_buf]; rfl
        have hstep_t : (flip2Alg s₀).step pastReqs p pastAns (fun _ => true) = {p, v} := by
          rw [hstep_buf]; rfl
        have hstep_o : (flip2Alg s₀).step pastReqs p pastAns
            ((flip2Oracle s₀).advice pastReqs p rest pastAns) =
            if optQ' = some u then {p, u} else {p, v} := by
          rw [hstep_buf, horc_bit]
          by_cases h : optQ' = some u <;> simp [h]
        rw [hstep_f, hstep_t, hstep_o]
        have h2inv : (((2 ^ (flip2Alg s₀).bufLen : ℕ) : ℝ≥0∞)⁻¹) = (1 : ℝ≥0∞) / 2 := by
          simp [flip2Alg, one_div]
        rw [h2inv]
        have hgoal_rhs : ((4 : ℝ≥0∞) / 3) * (wfRemOpt st (p :: rest) : ℝ≥0∞) +
            flip2Bonus st C (nextResetInfo st (p :: rest)).1 (nextResetInfo st (p :: rest)).2 =
            (4 : ℝ≥0∞) / 3 + W + flip2Bonus st C (s' + 1) optQ' := by
          rw [hnext_eq]
          simp only [wfRemOpt, hstep_wf, Nat.cast_add, Nat.cast_one, mul_add, mul_one, W]
        rw [hgoal_rhs]
        set Bu := flip2Bonus (.active p (wfPages st)) {p, u} s' optQ'
        set Bv := flip2Bonus (.active p (wfPages st)) {p, v} s' optQ'
        have hcomb : (1 : ℝ≥0∞) / 3 * (if optQ' = some u then 1 + W + Bu else 1 + W + Bv) +
            (2 : ℝ≥0∞) / 3 * ((1 : ℝ≥0∞) / 2 * ((1 + W + Bu) + (1 + W + Bv))) ≤
            (4 : ℝ≥0∞) / 3 + W + flip2Bonus st C (s' + 1) optQ' := by
          have h23_12 : (2 : ℝ≥0∞) / 3 * ((1 : ℝ≥0∞) / 2) = (1 : ℝ≥0∞) / 3 := by
            rw [show (2 : ℝ≥0∞) / 3 = ENNReal.ofReal (2 / 3 : ℝ) by
                rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
              show (1 : ℝ≥0∞) / 2 = ENNReal.ofReal (1 / 2 : ℝ) by
                rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
              ← ENNReal.ofReal_mul (by norm_num), show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by norm_num,
              ENNReal.ofReal_div_of_pos (by norm_num)]
            norm_num
          have hsimp_u : (1 : ℝ≥0∞) / 3 * (1 + W + Bu) +
              (2 : ℝ≥0∞) / 3 * ((1 : ℝ≥0∞) / 2 * ((1 + W + Bu) + (1 + W + Bv))) =
              1 + W + ((2 : ℝ≥0∞) / 3 * Bu + (1 : ℝ≥0∞) / 3 * Bv) := by
            rw [← mul_assoc, h23_12]
            have hsum3 : (1 : ℝ≥0∞) / 3 * (1 + W) + (1 : ℝ≥0∞) / 3 * (1 + W) +
                (1 : ℝ≥0∞) / 3 * (1 + W) = 1 + W := by
              rw [← add_mul, ← add_mul, ← ENNReal.add_div, ← ENNReal.add_div,
                show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num,
                ENNReal.div_self (by norm_num) (by norm_num), one_mul]
            have h23b : (1 : ℝ≥0∞) / 3 * Bu + (1 : ℝ≥0∞) / 3 * Bu = (2 : ℝ≥0∞) / 3 * Bu := by
              rw [← add_mul, ← ENNReal.add_div]; norm_num
            calc (1 : ℝ≥0∞) / 3 * (1 + W + Bu) +
                  (1 : ℝ≥0∞) / 3 * ((1 + W + Bu) + (1 + W + Bv))
                = ((1 : ℝ≥0∞) / 3 * (1 + W) + (1 : ℝ≥0∞) / 3 * (1 + W) +
                    (1 : ℝ≥0∞) / 3 * (1 + W)) +
                  (((1 : ℝ≥0∞) / 3 * Bu + (1 : ℝ≥0∞) / 3 * Bu) + (1 : ℝ≥0∞) / 3 * Bv) := by ring
              _ = 1 + W + ((2 : ℝ≥0∞) / 3 * Bu + (1 : ℝ≥0∞) / 3 * Bv) := by rw [hsum3, h23b]
          have hsimp_v : (1 : ℝ≥0∞) / 3 * (1 + W + Bv) +
              (2 : ℝ≥0∞) / 3 * ((1 : ℝ≥0∞) / 2 * ((1 + W + Bu) + (1 + W + Bv))) =
              1 + W + ((1 : ℝ≥0∞) / 3 * Bu + (2 : ℝ≥0∞) / 3 * Bv) := by
            rw [← mul_assoc, h23_12]
            have hsum3 : (1 : ℝ≥0∞) / 3 * (1 + W) + (1 : ℝ≥0∞) / 3 * (1 + W) +
                (1 : ℝ≥0∞) / 3 * (1 + W) = 1 + W := by
              rw [← add_mul, ← add_mul, ← ENNReal.add_div, ← ENNReal.add_div,
                show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num,
                ENNReal.div_self (by norm_num) (by norm_num), one_mul]
            have h23b : (1 : ℝ≥0∞) / 3 * Bv + (1 : ℝ≥0∞) / 3 * Bv = (2 : ℝ≥0∞) / 3 * Bv := by
              rw [← add_mul, ← ENNReal.add_div]; norm_num
            calc (1 : ℝ≥0∞) / 3 * (1 + W + Bv) +
                  (1 : ℝ≥0∞) / 3 * ((1 + W + Bu) + (1 + W + Bv))
                = ((1 : ℝ≥0∞) / 3 * (1 + W) + (1 : ℝ≥0∞) / 3 * (1 + W) +
                    (1 : ℝ≥0∞) / 3 * (1 + W)) +
                  ((1 : ℝ≥0∞) / 3 * Bu + ((1 : ℝ≥0∞) / 3 * Bv + (1 : ℝ≥0∞) / 3 * Bv)) := by ring
              _ = 1 + W + ((1 : ℝ≥0∞) / 3 * Bu + (2 : ℝ≥0∞) / 3 * Bv) := by rw [hsum3, h23b]
          have h13_add : (1 : ℝ≥0∞) + (1 : ℝ≥0∞) / 3 = (4 : ℝ≥0∞) / 3 := by
            rw [show (1 : ℝ≥0∞) + (1 : ℝ≥0∞) / 3 = ENNReal.ofReal (1 + 1 / 3 : ℝ) by
                rw [ENNReal.ofReal_add zero_le_one (by norm_num),
                  ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
              show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num,
              ENNReal.ofReal_div_of_pos (by norm_num)]
            norm_num
          have h13_le : ∀ x : ℝ≥0∞, x ≤ 1 → (1 : ℝ≥0∞) / 3 * x ≤ (1 : ℝ≥0∞) / 3 := fun x hx =>
            (mul_le_mul_right hx _).trans (by rw [mul_one])
          have hbon_le_one : ∀ S, flip2Bonus (.active p (wfPages st)) S s' optQ' ≤ 1 := by
            intro S; cases optQ' with
            | none => simp [flip2Bonus]
            | some q =>
              simp only [flip2Bonus]
              split_ifs
              · exact zero_le
              · exact le_rfl
              · exact ENNReal.div_le_of_le_mul (by norm_num)
              · exact ENNReal.div_le_of_le_mul (by norm_num)
              · exact zero_le
          cases hq : optQ' with
          | none =>
            have hBu0 : Bu = 0 := by simp [Bu, hq, flip2Bonus]
            have hBv0 : Bv = 0 := by simp [Bv, hq, flip2Bonus]
            simp only [reduceCtorEq, ↓reduceIte]
            rw [hsimp_v, hBu0, hBv0, mul_zero, mul_zero, add_zero, add_zero]
            simp only [flip2Bonus, add_zero]
            rw [← h13_add, add_right_comm 1]
            exact le_self_add
          | some q =>
            by_cases hqu : q = u
            · subst hqu
              have hBu0 : Bu = 0 := by simp [Bu, hq, flip2Bonus]
              have hBv1 : Bv ≤ 1 := hbon_le_one {p, v}
              simp only [↓reduceIte]
              rw [hsimp_u, hBu0, mul_zero, zero_add]
              calc 1 + W + (1 : ℝ≥0∞) / 3 * Bv
                  ≤ 1 + W + (1 : ℝ≥0∞) / 3 := add_le_add_right (h13_le Bv hBv1) _
                _ = (4 : ℝ≥0∞) / 3 + W := by rw [← h13_add]; ring
                _ ≤ (4 : ℝ≥0∞) / 3 + W + flip2Bonus st C (s' + 1) (some q) := le_self_add
            · simp only [Option.some.injEq, hqu, ↓reduceIte]
              rw [hsimp_v]
              by_cases hqv : q = v
              · subst hqv
                have hBv0 : Bv = 0 := by simp [Bv, hq, flip2Bonus]
                have hBu1 : Bu ≤ 1 := hbon_le_one {p, u}
                rw [hBv0, mul_zero, add_zero]
                calc 1 + W + (1 : ℝ≥0∞) / 3 * Bu
                    ≤ 1 + W + (1 : ℝ≥0∞) / 3 := add_le_add_right (h13_le Bu hBu1) _
                  _ = (4 : ℝ≥0∞) / 3 + W := by rw [← h13_add]; ring
                  _ ≤ (4 : ℝ≥0∞) / 3 + W + flip2Bonus st C (s' + 1) (some q) := le_self_add
              · by_cases hqp : q = p
                · subst hqp
                  have hBu0 : Bu = 0 := by simp [Bu, hq, flip2Bonus]
                  have hBv0 : Bv = 0 := by simp [Bv, hq, flip2Bonus]
                  rw [hBu0, hBv0, mul_zero, mul_zero, add_zero, add_zero, ← h13_add]
                  calc (1 : ℝ≥0∞) + W
                      ≤ 1 + W + ((1 : ℝ≥0∞) / 3 + flip2Bonus st C (s' + 1) (some q)) := le_self_add
                    _ = 1 + 1 / 3 + W + flip2Bonus st C (s' + 1) (some q) := by ring
                · by_cases hqW : q ∈ wfPages st
                  · have hqnC : q ∉ C := by rw [hCeq]; simp [hqu, hqv]
                    have hqnW' : q ∈ wfPages (.active p (wfPages st)) :=
                      Finset.mem_insert_of_mem hqW
                    have hqnu : q ∉ ({p, u} : Finset P) := by simp [hqp, hqu]
                    have hqnv : q ∉ ({p, v} : Finset P) := by simp [hqp, hqv]
                    have hBueq : Bu = Bv := by
                      simp [Bu, Bv, hq, flip2Bonus, hqnu, hqnv, hqnW']
                    rw [hBueq, ← add_mul, ← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
                      ENNReal.div_self (by norm_num) (by norm_num), one_mul]
                    have hstep_b : (1 : ℝ≥0∞) + Bv ≤
                        (4 : ℝ≥0∞) / 3 + flip2Bonus st C (s' + 1) (some q) := by
                      dsimp only [Bv]
                      simp only [hq, flip2Bonus, hqnv, hqnW', not_true_eq_false, or_self,
                        ↓reduceIte, hqnC, hqW]
                      rcases s' with _ | _ | _ | k
                      · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
                        rw [← ENNReal.add_div, show (4 : ℝ≥0∞) + 2 = 2 * 3 by norm_num,
                          ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
                        norm_num
                      · simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.reduceAdd, one_ne_zero]
                        rw [show (1 : ℝ≥0∞) + (2 : ℝ≥0∞) / 3 = ENNReal.ofReal (1 + 2 / 3 : ℝ) by
                            rw [ENNReal.ofReal_add zero_le_one (by norm_num),
                              ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
                          show (4 : ℝ≥0∞) / 3 + (1 : ℝ≥0∞) / 3 =
                              ENNReal.ofReal (4 / 3 + 1 / 3 : ℝ) by
                            rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
                              ENNReal.ofReal_div_of_pos (by norm_num),
                              ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
                        norm_num
                      · simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.reduceAdd, add_zero, h13_add,
                          le_rfl]
                      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                          add_zero, (show k + 3 ≠ 1 by omega), (show k + 3 ≠ 2 by omega),
                          (show k + 3 + 1 ≠ 1 by omega), (show k + 3 + 1 ≠ 2 by omega)]
                        rw [← h13_add]; exact le_self_add
                    calc 1 + W + Bv = (1 + Bv) + W := by ring
                      _ ≤ ((4 : ℝ≥0∞) / 3 + flip2Bonus st C (s' + 1) (some q)) + W :=
                          add_le_add_left hstep_b W
                      _ = (4 : ℝ≥0∞) / 3 + W + flip2Bonus st C (s' + 1) (some q) := by ring
                  · have hqnW' : q ∉ wfPages (.active p (wfPages st)) := by
                      intro hmem
                      rcases Finset.mem_insert.mp hmem with rfl | hmem'
                      · exact hqp rfl
                      · exact hqW hmem'
                    have hBu0 : Bu = 0 := by simp [Bu, hq, flip2Bonus, hqnW']
                    have hBv0 : Bv = 0 := by simp [Bv, hq, flip2Bonus, hqnW']
                    rw [hBu0, hBv0, mul_zero, mul_zero, add_zero, add_zero, ← h13_add]
                    calc (1 : ℝ≥0∞) + W
                        ≤ 1 + W + ((1 : ℝ≥0∞) / 3 + flip2Bonus st C (s' + 1) (some q)) :=
                          le_self_add
                      _ = 1 + 1 / 3 + W + flip2Bonus st C (s' + 1) (some q) := by ring
        refine le_trans ?_ hcomb
        refine add_le_add ?_ ?_
        · split_ifs
          · exact mul_le_mul_right hrec_u _
          · exact mul_le_mul_right hrec_v _
        · exact mul_le_mul_right (mul_le_mul_right (add_le_add hrec_u hrec_v) _) _

/-- `flip2Alg` with `flip2Oracle` is **strictly `4 / 3`-competitive** (`b = 0`) at `α = 1 / 3` in
the lazy paging game `pagingGame P 2 s₀`. -/
theorem flip2_strictly_competitive_pagingGame {s₀ : Finset P} (hs₀ : s₀.card = 2) :
    (flip2Alg s₀).IsStrictlyCompetitive (pagingGame P 2 s₀) (flip2Oracle s₀)
      (1 / 3) (by norm_num) (by norm_num) ((4 : ℝ≥0∞) / 3) := by
  intro σ
  have hv0 : ValidCache 2 s₀ := by simp [ValidCache, hs₀]
  change expectedCost (pagingGame P 2 s₀) (flip2Alg s₀).toPMF
      ((flip2Oracle s₀).toPMF (flip2Alg s₀)) (1 / 3) (by norm_num) (by norm_num) σ ≤ _
  rw [pagingGame_expectedCost_eq (isValidPagingRIA_flip2 hv0)]
  have hinv0 : Flip2Inv (wfRun s₀ []) (([] : List (Finset P)).getLastD s₀) := by
    simp [wfRun, Flip2Inv, wfPages, hs₀]
  have hle := flip2_expectedAdditive_le hs₀ σ [] [] hinv0
  have hb0 : flip2Bonus (wfRun s₀ []) (([] : List (Finset P)).getLastD s₀)
      (nextResetInfo (wfRun s₀ []) σ).1 (nextResetInfo (wfRun s₀ []) σ).2 = 0 :=
    flip2Bonus_zero_of_eq rfl _ _
  rw [hb0, add_zero] at hle
  exact hle.trans (mul_le_mul_right (wfOpt_le_pagingGame_optCost hs₀ σ) _)

/-- `flip2Alg` with `flip2Oracle` is **strictly `4 / 3`-competitive** (`b = 0`) at `α = 1 / 3` in
the general (non-lazy) paging game `pagingGameGeneral P 2 s₀`. -/
theorem flip2_strictly_competitive_pagingGameGeneral {s₀ : Finset P} (hs₀ : s₀.card = 2) :
    (flip2Alg s₀).IsStrictlyCompetitive (pagingGameGeneral P 2 s₀) (flip2Oracle s₀)
      (1 / 3) (by norm_num) (by norm_num) ((4 : ℝ≥0∞) / 3) := by
  intro σ
  have hv0 : ValidCache 2 s₀ := by simp [ValidCache, hs₀]
  change expectedCost (pagingGameGeneral P 2 s₀) (flip2Alg s₀).toPMF
      ((flip2Oracle s₀).toPMF (flip2Alg s₀)) (1 / 3) (by norm_num) (by norm_num) σ ≤ _
  rw [expectedCost_pagingGameGeneral_eq (isValidPagingRIA_flip2 hv0),
    pagingGame_expectedCost_eq (isValidPagingRIA_flip2 hv0)]
  have hinv0 : Flip2Inv (wfRun s₀ []) (([] : List (Finset P)).getLastD s₀) := by
    simp [wfRun, Flip2Inv, wfPages, hs₀]
  have hle := flip2_expectedAdditive_le hs₀ σ [] [] hinv0
  have hb0 : flip2Bonus (wfRun s₀ []) (([] : List (Finset P)).getLastD s₀)
      (nextResetInfo (wfRun s₀ []) σ).1 (nextResetInfo (wfRun s₀ []) σ).2 = 0 :=
    flip2Bonus_zero_of_eq rfl _ _
  rw [hb0, add_zero] at hle
  exact hle.trans (mul_le_mul_right (wfOpt_le_pagingGameGeneral_optCost hs₀ σ) _)

private theorem four_thirds_lt_three_halves : ((4 : ℝ≥0∞) / 3) < ((3 : ℝ≥0∞) / 2) := by
  rw [show (4 : ℝ≥0∞) / 3 = ENNReal.ofReal (4 / 3 : ℝ) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
    show (3 : ℝ≥0∞) / 2 = ENNReal.ofReal (3 / 2 : ℝ) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)

private theorem min_H2_inv_one_third :
    min (ENNReal.ofReal (harmonic 2)) (1 / ENNReal.ofReal (1 / 3 : ℝ)) = (3 : ℝ≥0∞) / 2 := by
  have hh2 : ENNReal.ofReal (harmonic 2) = (3 : ℝ≥0∞) / 2 := by
    have hq : (harmonic 2 : ℚ) = 3 / 2 := by simp [harmonic]; norm_num
    have hr : ((harmonic 2 : ℚ) : ℝ) = 3 / 2 := by rw [hq]; norm_num
    rw [hr, ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hinv : (1 : ℝ≥0∞) / ENNReal.ofReal (1 / 3 : ℝ) = 3 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [hh2, hinv]
  exact min_eq_left (ENNReal.div_le_of_le_mul (by norm_num))

private theorem min_H2_inv_two_one_third :
    min (ENNReal.ofReal (harmonic 2)) (1 / (2 * ENNReal.ofReal (1 / 3 : ℝ))) = (3 : ℝ≥0∞) / 2 := by
  have hh2 : ENNReal.ofReal (harmonic 2) = (3 : ℝ≥0∞) / 2 := by
    have hq : (harmonic 2 : ℚ) = 3 / 2 := by simp [harmonic]; norm_num
    have hr : ((harmonic 2 : ℚ) : ℝ) = 3 / 2 := by rw [hq]; norm_num
    rw [hr, ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hinv : (1 : ℝ≥0∞) / (2 * ENNReal.ofReal (1 / 3 : ℝ)) = (3 : ℝ≥0∞) / 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num),
      show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num),
      show (1 : ℝ) / (2 * (1 / 3)) = 3 / 2 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [hh2, hinv, min_self]

/-- **Case-2 Refutation of Theorem `thm:lblazy` (`main.tex:979-983`) and Theorem
`intro-theorem:paging-lazy-lower-bound` (`main.tex:294-300`)**:
For any page universe `P` and any full 2-element initial cache `s₀` (including `n = k + 1 = 3`
pages), it is FALSE that every lazy, randomness-oblivious 2-paging algorithm with RIA at
`α = 1 / 3` has competitive ratio at least `min H_2 (1 / α) = 3 / 2`: `flip2Alg s₀` with
`flip2Oracle s₀` is lazy, 1-bit randomness-oblivious, and strictly `4 / 3`-competitive (`b = 0`)
in BOTH `pagingGame` and `pagingGameGeneral`. -/
theorem not_paging_lazy_lower_bound {s₀ : Finset P} (hs₀ : s₀.card = 2) :
    ¬ (∀ (A : BitBufferRIAAlg P (Finset P)) (O : BitBufferOracle P (Finset P) A.bufLen)
        (c : ℝ≥0∞),
        IsValidPagingRIA 2 s₀ A.toPMF (O.toPMF A) →
        A.IsCompetitive (pagingGame P 2 s₀) O (1 / 3) (by norm_num) (by norm_num) c →
        min (ENNReal.ofReal (harmonic 2)) (1 / ENNReal.ofReal (1 / 3 : ℝ)) ≤ c) ∧
    ¬ (∀ (A : BitBufferRIAAlg P (Finset P)) (O : BitBufferOracle P (Finset P) A.bufLen)
        (c : ℝ≥0∞),
        IsValidPagingRIA 2 s₀ A.toPMF (O.toPMF A) →
        A.IsCompetitive (pagingGameGeneral P 2 s₀) O (1 / 3) (by norm_num) (by norm_num) c →
        min (ENNReal.ofReal (harmonic 2)) (1 / ENNReal.ofReal (1 / 3 : ℝ)) ≤ c) := by
  have hv0 : ValidCache 2 s₀ := by simp [ValidCache, hs₀]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hle := h (flip2Alg s₀) (flip2Oracle s₀) ((4 : ℝ≥0∞) / 3)
      (isValidPagingRIA_flip2 hv0) (flip2_strictly_competitive_pagingGame hs₀).isCompetitive
    rw [min_H2_inv_one_third] at hle
    exact not_lt_of_ge hle four_thirds_lt_three_halves
  · have hle := h (flip2Alg s₀) (flip2Oracle s₀) ((4 : ℝ≥0∞) / 3)
      (isValidPagingRIA_flip2 hv0)
      (flip2_strictly_competitive_pagingGameGeneral hs₀).isCompetitive
    rw [min_H2_inv_one_third] at hle
    exact not_lt_of_ge hle four_thirds_lt_three_halves

/-- **Case-2 Refutation of Theorem `thm:lb_paging` (`main.tex:929-933`) and Theorem
`intro-theorem:paging-lower-bound` (`main.tex:305-311`)**:
For any page universe `P` and any full 2-element initial cache `s₀` (including `n = k + 1 = 3`
pages), it is FALSE that every randomness-oblivious 2-paging algorithm with RIA at `α = 1 / 3`
has competitive ratio at least `min H_2 (1 / (2 * α)) = 3 / 2`: `flip2Alg s₀` with `flip2Oracle s₀`
achieves strict competitive ratio `4 / 3 < 3 / 2` in BOTH `pagingGame` and `pagingGameGeneral`. -/
theorem not_paging_lower_bound {s₀ : Finset P} (hs₀ : s₀.card = 2) :
    ¬ (∀ (A : BitBufferRIAAlg P (Finset P)) (O : BitBufferOracle P (Finset P) A.bufLen)
        (c : ℝ≥0∞),
        IsValidPagingRIA 2 s₀ A.toPMF (O.toPMF A) →
        A.IsCompetitive (pagingGame P 2 s₀) O (1 / 3) (by norm_num) (by norm_num) c →
        min (ENNReal.ofReal (harmonic 2)) (1 / (2 * ENNReal.ofReal (1 / 3 : ℝ))) ≤ c) ∧
    ¬ (∀ (A : BitBufferRIAAlg P (Finset P)) (O : BitBufferOracle P (Finset P) A.bufLen)
        (c : ℝ≥0∞),
        IsValidPagingRIA 2 s₀ A.toPMF (O.toPMF A) →
        A.IsCompetitive (pagingGameGeneral P 2 s₀) O (1 / 3) (by norm_num) (by norm_num) c →
        min (ENNReal.ofReal (harmonic 2)) (1 / (2 * ENNReal.ofReal (1 / 3 : ℝ))) ≤ c) := by
  have hv0 : ValidCache 2 s₀ := by simp [ValidCache, hs₀]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hle := h (flip2Alg s₀) (flip2Oracle s₀) ((4 : ℝ≥0∞) / 3)
      (isValidPagingRIA_flip2 hv0) (flip2_strictly_competitive_pagingGame hs₀).isCompetitive
    rw [min_H2_inv_two_one_third] at hle
    exact not_lt_of_ge hle four_thirds_lt_three_halves
  · have hle := h (flip2Alg s₀) (flip2Oracle s₀) ((4 : ℝ≥0∞) / 3)
      (isValidPagingRIA_flip2 hv0)
      (flip2_strictly_competitive_pagingGameGeneral hs₀).isCompetitive
    rw [min_H2_inv_two_one_third] at hle
    exact not_lt_of_ge hle four_thirds_lt_three_halves

/-- Non-vacuity witness for the Section 6.2 paging refutations on the `n = k + 1 = 3` page
universe `Fin 3` (`main.tex:940`) with initial cache `s₀ = {0, 1}`. -/
theorem paging_lowerBounds_refutation_nonvacuous :
    let s₀ : Finset (Fin 3) := {0, 1}
    Fintype.card (Fin 3) = 2 + 1 ∧
      s₀.card = 2 ∧
      ValidCache 2 s₀ ∧
      IsValidPagingRIA 2 s₀ (flip2Alg s₀).toPMF ((flip2Oracle s₀).toPMF (flip2Alg s₀)) ∧
      (flip2Alg s₀).IsStrictlyCompetitive (pagingGame (Fin 3) 2 s₀) (flip2Oracle s₀)
        (1 / 3) (by norm_num) (by norm_num) ((4 : ℝ≥0∞) / 3) ∧
      (flip2Alg s₀).IsStrictlyCompetitive (pagingGameGeneral (Fin 3) 2 s₀) (flip2Oracle s₀)
        (1 / 3) (by norm_num) (by norm_num) ((4 : ℝ≥0∞) / 3) := by
  have hs₀ : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hv₀ : ValidCache 2 ({0, 1} : Finset (Fin 3)) := by simp [ValidCache, hs₀]
  exact ⟨by decide, hs₀, hv₀, isValidPagingRIA_flip2 hv₀,
    flip2_strictly_competitive_pagingGame hs₀,
    flip2_strictly_competitive_pagingGameGeneral hs₀⟩

end Flip2Counterexample

end Papers.arxiv_2302_05366
