module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Once-Marking and Always-Marking 1-Limited Automata", arXiv:2309.02763,
   https://arxiv.org/abs/2309.02763, DOI: https://doi.org/10.4204/EPTCS.386.17. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2309_02763.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Transition-Table Simulations for `1`-Limited and Always-Marking Automata

This module formalizes the transition-table conversion of general `1`-limited automata into
one-way automata (Pighizzini–Pisoni 2014, Theorem 2) and proves Theorem 6 (`th:upperNonDetAM`,
`main.tex:1011-1073`) of Giovanni Pighizzini and Luca Prigioniero, *"Once-Marking and
Always-Marking 1-Limited Automata"* (`arXiv:2309.02763`).

## Main definitions and results

- `oneLAToNFA`, `accepts_oneLAToNFA`, `oneLA_to_nfa_bound`, `oneLA_to_twoWayNFA_bound`,
  `oneLA_to_dfa_bound`: conversion of any `n`-state `1-LA` to an equivalent `1NFA` (and `2NFA`)
  with `n · 2^{n^2}` states and a complete `1DFA` with `2^{n · 2^{n^2}}` states.
- `am_to_nfa_and_complete_dfa_bound`: **Theorem 6 (`th:upperNonDetAM`)** — every `n`-state
  `AM-1-LA` is simulated by a `1NFA` with `n · 2^{n^2}` states and by a complete `1DFA` with
  `(2^n - 1) · 2^{n^2} + 1` states.
-/

public section

namespace Papers.arxiv_2309_02763

/-! ### Transition Tables for Frozen Tape Prefixes -/

section Tables

variable {Q α Γ : Type*}

/-- Initial transition table `τ_ε ⊆ Q × Q` for the empty frozen prefix containing only `⊳`. -/
def initTable (M : OneLimitedAutomaton Q α Γ) : Set (Q × Q) :=
  { pq | ∃ γ', (pq.2, γ', Dir.right) ∈ M.step pq.1 .lend }

/-- Membership characterization for `initTable`. -/
lemma mem_initTable_iff (M : OneLimitedAutomaton Q α Γ) (p q : Q) :
    (p, q) ∈ initTable M ↔ ∃ γ', (q, γ', Dir.right) ∈ M.step p .lend := by
  rfl

/-- Update a transition table `τ` upon extending a frozen prefix by one frozen cell holding `s`. -/
def nextTable (M : OneLimitedAutomaton Q α Γ) (τ : Set (Q × Q)) (s : TapeSym Γ) : Set (Q × Q) :=
  let loop : Q → Q → Prop := fun q₁ q₂ =>
    ∃ p₁ γ', (p₁, γ', Dir.left) ∈ M.step q₁ s ∧ (p₁, q₂) ∈ τ
  { pq | ∃ r γ', Relation.ReflTransGen loop pq.1 r ∧ (pq.2, γ', Dir.right) ∈ M.step r s }

/-- Membership characterization for `nextTable`. -/
lemma mem_nextTable_iff (M : OneLimitedAutomaton Q α Γ) (τ : Set (Q × Q)) (s : TapeSym Γ)
    (p q : Q) :
    (p, q) ∈ nextTable M τ s ↔
      ∃ r γ',
        Relation.ReflTransGen
          (fun q₁ q₂ => ∃ p₁ γ₁, (p₁, γ₁, Dir.left) ∈ M.step q₁ s ∧ (p₁, q₂) ∈ τ) p r ∧
        (q, γ', Dir.right) ∈ M.step r s := by
  rfl

/-- Transition table `τ_z ⊆ Q × Q` associated with a frozen tape segment `⊳ z` (`main.tex:1027`). -/
def tableOfPrefix (M : OneLimitedAutomaton Q α Γ) (z : List Γ) : Set (Q × Q) :=
  z.foldl (fun τ γ => nextTable M τ (.sym γ)) (initTable M)

@[simp]
lemma tableOfPrefix_nil (M : OneLimitedAutomaton Q α Γ) :
    tableOfPrefix M [] = initTable M := by
  rfl

@[simp]
lemma tableOfPrefix_append_singleton (M : OneLimitedAutomaton Q α Γ) (z : List Γ) (γ : Γ) :
    tableOfPrefix M (z ++ [γ]) = nextTable M (tableOfPrefix M z) (.sym γ) := by
  simp [tableOfPrefix, List.foldl_append]

/-- Multi-step path of length `m` in a relation `R`. -/
private inductive PathN {β : Type*} (R : β → β → Prop) : ℕ → β → β → Prop
  | zero (x : β) : PathN R 0 x x
  | succ {m : ℕ} {x y z : β} : R x y → PathN R m y z → PathN R (m + 1) x z

private lemma rtg_iff_exists_pathN {β : Type*} {R : β → β → Prop} {x y : β} :
    Relation.ReflTransGen R x y ↔ ∃ m, PathN R m x y := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, PathN.zero _⟩
    | head hxy _ ih =>
      rcases ih with ⟨m, hm⟩
      exact ⟨m + 1, PathN.succ hxy hm⟩
  · rintro ⟨m, hm⟩
    induction hm with
    | zero => exact Relation.ReflTransGen.refl
    | succ hxy _ ih => exact Relation.ReflTransGen.head hxy ih

private lemma rtg_mono' {β : Type*} {R₁ R₂ : β → β → Prop}
    (himp : ∀ a b, R₁ a b → R₂ a b) {x y : β} (h : Relation.ReflTransGen R₁ x y) :
    Relation.ReflTransGen R₂ x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (himp _ _ hs)

private lemma pathN_first_hit {β : Type*} {R : β → β → Prop} (P : β → Prop)
    {m : ℕ} {x z : β} (h : PathN R m x z) (hz : P z) :
    ∃ (m₁ m₂ : ℕ) (y : β), m₁ + m₂ = m ∧ P y ∧
      PathN (fun a b => R a b ∧ ¬ P a) m₁ x y ∧ PathN R m₂ y z := by
  classical
  induction h with
  | zero x => exact ⟨0, 0, x, rfl, hz, PathN.zero x, PathN.zero x⟩
  | @succ m x y z hxy hrest ih =>
    by_cases hx : P x
    · exact ⟨0, m + 1, x, by omega, hx, PathN.zero x, PathN.succ hxy hrest⟩
    · rcases ih hz with ⟨m₁, m₂, w, hsum, hw, hpre, hpost⟩
      exact ⟨m₁ + 1, m₂, w, by omega, hw, PathN.succ ⟨hxy, hx⟩ hpre, hpost⟩

private lemma oneLA_step_pos_diff (M : OneLimitedAutomaton Q α Γ) (w : List α)
    {c c' : OneLimitedAutomaton.Cfg Q Γ w} (h : M.Step w c c') :
    c'.pos.val = c.pos.val + 1 ∨ (1 ≤ c.pos.val ∧ c'.pos.val + 1 = c.pos.val) := by
  by_cases h0 : c.pos.val = 0
  · rw [OneLimitedAutomaton.step_lend_iff M h0] at h
    rcases h with ⟨_, _, hp, _, _⟩
    left; omega
  · by_cases h1 : c.pos.val ≤ w.length
    · rw [OneLimitedAutomaton.step_cell_iff M (by omega) h1] at h
      rcases h with ⟨_, d, _, hp, _, _⟩
      cases d
      · right; simp at hp; omega
      · left; simp at hp; omega
    · by_cases h2 : c.pos.val = w.length + 1
      · rw [OneLimitedAutomaton.step_rend_iff M h2] at h
        rcases h with ⟨_, d, _, hp, _, _⟩
        cases d
        · right; simp at hp; omega
        · left; simp at hp; omega
      · exact False.elim (OneLimitedAutomaton.not_step_halted M (by omega) h)

/-- Step relation of `M` restricted to positions `≤ k` where all cells `0..k-1` are frozen. -/
private def FStepLe (M : OneLimitedAutomaton Q α Γ) (w : List α) (k : ℕ)
    (c c' : OneLimitedAutomaton.Cfg Q Γ w) : Prop :=
  M.Step w c c' ∧ c.pos.val ≤ k ∧ c'.pos.val ≤ k

/-- On a configuration whose cells `< k` are all visited, any step at position `≤ k` preserves
`tape` and `visited`. -/
private lemma step_preserves_frozen (M : OneLimitedAutomaton Q α Γ) {w : List α} {k : ℕ}
    {c c' : OneLimitedAutomaton.Cfg Q Γ w}
    (hstep : M.Step w c c') (hcpos : c.pos.val ≤ k)
    (hvis : ∀ i : Fin w.length, i.val < k → c.visited i = true) :
    c'.tape = c.tape ∧ c'.visited = c.visited := by
  by_cases h0 : c.pos.val = 0
  · rw [OneLimitedAutomaton.step_lend_iff M h0] at hstep
    rcases hstep with ⟨_, _, _, ht, hv⟩
    exact ⟨ht, hv⟩
  · by_cases h1 : c.pos.val ≤ w.length
    · rw [OneLimitedAutomaton.step_cell_iff M (by omega) h1] at hstep
      rcases hstep with ⟨_, _, _, _, ht, hv⟩
      have hvi : c.visited ⟨c.pos.val - 1, by omega⟩ = true := hvis ⟨c.pos.val - 1, by omega⟩
        (by simp; omega)
      rw [hvi] at ht
      simp only [ite_true] at ht
      refine ⟨ht, ?_⟩
      funext j
      rw [hv]
      by_cases hj : j = ⟨c.pos.val - 1, by omega⟩
      · rw [hj, Function.update_self, hvi]
      · rw [Function.update_of_ne hj]
    · by_cases h2 : c.pos.val = w.length + 1
      · rw [OneLimitedAutomaton.step_rend_iff M h2] at hstep
        rcases hstep with ⟨_, _, _, _, ht, hv⟩
        exact ⟨ht, hv⟩
      · exact False.elim (OneLimitedAutomaton.not_step_halted M (by omega) hstep)

private lemma fStepLe_preserves_frozen (M : OneLimitedAutomaton Q α Γ) {w : List α} {k : ℕ}
    {c c' : OneLimitedAutomaton.Cfg Q Γ w}
    (hrt : Relation.ReflTransGen (FStepLe M w k) c c')
    (hvis : ∀ i : Fin w.length, i.val < k → c.visited i = true) :
    c'.tape = c.tape ∧ c'.visited = c.visited := by
  induction hrt with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨ht1, hv1⟩
    have h2 := step_preserves_frozen M hstep.1 hstep.2.1 (by rw [hv1]; exact hvis)
    exact ⟨h2.1.trans ht1, h2.2.trans hv1⟩

/-- `M` starts at `(p, k)` on frozen tape `(tape, vis)` (with cells `< k` visited), stays in
positions `≤ k`, and exits right to `(q, k + 1)`. -/
private def FrozenExitsRight (M : OneLimitedAutomaton Q α Γ) (w : List α)
    (tape : Fin w.length → Γ) (vis : Fin w.length → Bool)
    (k : ℕ) (hk : k ≤ w.length + 1) (p q : Q) : Prop :=
  ∃ r,
    Relation.ReflTransGen (FStepLe M w k)
      ⟨p, ⟨k, by omega⟩, tape, vis⟩ ⟨r, ⟨k, by omega⟩, tape, vis⟩ ∧
    M.Step w ⟨r, ⟨k, by omega⟩, tape, vis⟩ ⟨q, ⟨k + 1, by omega⟩, tape, vis⟩

private lemma frozenExitsRight_zero (M : OneLimitedAutomaton Q α Γ) (w : List α)
    (tape : Fin w.length → Γ) (vis : Fin w.length → Bool) (p q : Q) :
    FrozenExitsRight M w tape vis 0 (by omega) p q ↔ (p, q) ∈ initTable M := by
  constructor
  · rintro ⟨r, hrt, hstep⟩
    have hr : r = p := by
      rcases Relation.ReflTransGen.cases_head hrt with heq | ⟨c₁, hle, _⟩
      · exact (congrArg OneLimitedAutomaton.Cfg.state heq).symm
      · rcases hle with ⟨hs, -, hp'⟩
        rw [OneLimitedAutomaton.step_lend_iff M rfl] at hs
        rcases hs with ⟨_, _, hp1, _, _⟩
        omega
    subst hr
    rw [OneLimitedAutomaton.step_lend_iff M rfl] at hstep
    rcases hstep with ⟨γ', htr, _, _, _⟩
    exact ⟨γ', htr⟩
  · rintro ⟨γ', htr⟩
    refine ⟨p, Relation.ReflTransGen.refl, ?_⟩
    rw [OneLimitedAutomaton.step_lend_iff M rfl]
    exact ⟨γ', htr, rfl, rfl, rfl⟩

private lemma fStepLe_succ_return_iff (M : OneLimitedAutomaton Q α Γ) (w : List α)
    (tape : Fin w.length → Γ) (vis : Fin w.length → Bool)
    (k : ℕ) (hk : k + 1 ≤ w.length + 1)
    (hvis : ∀ i : Fin w.length, i.val < k + 1 → vis i = true) (p r : Q) :
    Relation.ReflTransGen (FStepLe M w (k + 1))
      ⟨p, ⟨k + 1, by omega⟩, tape, vis⟩ ⟨r, ⟨k + 1, by omega⟩, tape, vis⟩ ↔
    Relation.ReflTransGen
      (fun q₁ q₂ => ∃ p₁,
        M.Step w ⟨q₁, ⟨k + 1, by omega⟩, tape, vis⟩ ⟨p₁, ⟨k, by omega⟩, tape, vis⟩ ∧
        FrozenExitsRight M w tape vis k (by omega) p₁ q₂) p r := by
  constructor
  · intro hrt
    rw [rtg_iff_exists_pathN] at hrt
    rcases hrt with ⟨m, hm⟩
    revert p
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro p hm
      cases hm with
      | zero => exact Relation.ReflTransGen.refl
      | @succ m' _ c₁ _ hle hrest =>
        rcases hle with ⟨hstep, _, hc₁_le⟩
        have hpres := step_preserves_frozen M hstep (by simp) hvis
        have hc₁_pos : c₁.pos.val = k := by
          rcases oneLA_step_pos_diff M w hstep with hup | hdn
          · simp at hup; omega
          · simp at hdn; omega
        have hc₁_eq : c₁ = ⟨c₁.state, ⟨k, by omega⟩, tape, vis⟩ := by
          ext
          · rfl
          · exact hc₁_pos
          · exact congrFun hpres.1 _
          · exact congrFun hpres.2 _
        rw [hc₁_eq] at hstep hrest
        rcases pathN_first_hit (fun c : OneLimitedAutomaton.Cfg Q Γ w => c.pos.val = k + 1)
            hrest rfl with ⟨m₁, m₂, c₂, hsum, hc₂_pos, hpre, hpost⟩
        have hpre_rt : Relation.ReflTransGen (FStepLe M w (k + 1))
            ⟨c₁.state, ⟨k, by omega⟩, tape, vis⟩ c₂ :=
          rtg_mono' (fun _ _ h => h.1) (rtg_iff_exists_pathN.mpr ⟨m₁, hpre⟩)
        have hpres2 := fStepLe_preserves_frozen M hpre_rt hvis
        have hc₂_eq : c₂ = ⟨c₂.state, ⟨k + 1, by omega⟩, tape, vis⟩ := by
          ext
          · rfl
          · exact hc₂_pos
          · exact congrFun hpres2.1 _
          · exact congrFun hpres2.2 _
        rw [hc₂_eq] at hpre hpost
        have hexit : FrozenExitsRight M w tape vis k (by omega) c₁.state c₂.state := by
          have hrt_pre : Relation.ReflTransGen
              (fun a b => FStepLe M w (k + 1) a b ∧ a.pos.val ≠ k + 1)
              ⟨c₁.state, ⟨k, by omega⟩, tape, vis⟩ ⟨c₂.state, ⟨k + 1, by omega⟩, tape, vis⟩ :=
            rtg_iff_exists_pathN.mpr ⟨m₁, hpre⟩
          rcases Relation.ReflTransGen.cases_tail hrt_pre with heq | ⟨c_last, hpre', hlast⟩
          · have hp := congrArg (fun c => c.pos.val) heq
            simp at hp
          · have hlast_pos : c_last.pos.val = k := by
              rcases oneLA_step_pos_diff M w hlast.1.1 with hup | hdn
              · simp at hup; omega
              · have := hlast.1.2.1; have := hlast.2; simp at hdn; omega
            have hpres_last := fStepLe_preserves_frozen M
              (rtg_mono' (fun _ _ h => h.1) hpre') hvis
            have hcl_eq : c_last = ⟨c_last.state, ⟨k, by omega⟩, tape, vis⟩ := by
              ext
              · rfl
              · exact hlast_pos
              · exact congrFun hpres_last.1 _
              · exact congrFun hpres_last.2 _
            rw [hcl_eq] at hpre' hlast
            refine ⟨c_last.state, ?_, hlast.1.1⟩
            have hmono : ∀ a b, Relation.ReflTransGen
                (fun u v => FStepLe M w (k + 1) u v ∧ u.pos.val ≠ k + 1) a b →
                b.pos.val ≤ k → Relation.ReflTransGen (FStepLe M w k) a b := by
              intro a b hab hb
              induction hab using Relation.ReflTransGen.head_induction_on with
              | refl => exact Relation.ReflTransGen.refl
              | @head u v huv hrest_uv ih_uv =>
                have hu_le : u.pos.val ≤ k := by have := huv.1.2.1; have := huv.2; omega
                have hv_le : v.pos.val ≤ k := by
                  cases hrest_uv using Relation.ReflTransGen.head_induction_on with
                  | refl => exact hb
                  | head hvw _ => have := hvw.1.2.1; have := hvw.2; omega
                exact Relation.ReflTransGen.head ⟨huv.1.1, hu_le, hv_le⟩ ih_uv
            exact hmono _ _ hpre' (by simp)
        exact Relation.ReflTransGen.head ⟨c₁.state, hstep, hexit⟩
          (ih m₂ (by omega) c₂.state hpost)
  · intro hrt
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head q₁ q₂ hstep _ ih =>
      rcases hstep with ⟨p₁, hleft, r₁, hstay, hright⟩
      have h1 : FStepLe M w (k + 1)
          ⟨q₁, ⟨k + 1, by omega⟩, tape, vis⟩ ⟨p₁, ⟨k, by omega⟩, tape, vis⟩ :=
        ⟨hleft, by simp, by simp⟩
      have h2 : Relation.ReflTransGen (FStepLe M w (k + 1))
          ⟨p₁, ⟨k, by omega⟩, tape, vis⟩ ⟨r₁, ⟨k, by omega⟩, tape, vis⟩ :=
        rtg_mono' (fun _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩) hstay
      have h3 : FStepLe M w (k + 1)
          ⟨r₁, ⟨k, by omega⟩, tape, vis⟩ ⟨q₂, ⟨k + 1, by omega⟩, tape, vis⟩ :=
        ⟨hright, by simp, by simp⟩
      exact Relation.ReflTransGen.head h1 (h2.trans (Relation.ReflTransGen.head h3 ih))

private lemma frozenExitsRight_succ_cell (M : OneLimitedAutomaton Q α Γ) (w : List α)
    (tape : Fin w.length → Γ) (vis : Fin w.length → Bool)
    (k : ℕ) (hk : k < w.length)
    (hvis : ∀ i : Fin w.length, i.val < k + 1 → vis i = true) (p q : Q) :
    FrozenExitsRight M w tape vis (k + 1) (by omega) p q ↔
    (p, q) ∈ nextTable M { uv | FrozenExitsRight M w tape vis k (by omega) uv.1 uv.2 }
      (.sym (tape ⟨k, hk⟩)) := by
  have hvk : vis ⟨k, hk⟩ = true := hvis ⟨k, hk⟩ (by simp)
  have hupd_vis : Function.update vis ⟨k, hk⟩ true = vis := by
    funext j
    by_cases hj : j = ⟨k, hk⟩
    · rw [hj, Function.update_self, hvk]
    · rw [Function.update_of_ne hj]
  unfold FrozenExitsRight nextTable
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hrt, hstep⟩
    rw [fStepLe_succ_return_iff M w tape vis k (by omega) hvis] at hrt
    rw [OneLimitedAutomaton.step_cell_iff M (by simp) (by simp; omega)] at hstep
    rcases hstep with ⟨γ', d, htr, hp, -, -⟩
    have hd : d = Dir.right := by
      cases d
      · simp at hp; omega
      · rfl
    subst hd
    refine ⟨r, γ', ?_, by simpa using htr⟩
    refine rtg_mono' ?_ hrt
    rintro q₁ q₂ ⟨p₁, hleft, hex⟩
    rw [OneLimitedAutomaton.step_cell_iff M (by simp) (by simp; omega)] at hleft
    rcases hleft with ⟨γ₁, d₁, htr₁, hp₁, -, -⟩
    have hd₁ : d₁ = Dir.left := by
      cases d₁
      · rfl
      · simp at hp₁; omega
    subst hd₁
    exact ⟨p₁, γ₁, by simpa using htr₁, hex⟩
  · rintro ⟨r, γ', hrt, htr⟩
    refine ⟨r, ?_, ?_⟩
    · rw [fStepLe_succ_return_iff M w tape vis k (by omega) hvis]
      refine rtg_mono' ?_ hrt
      rintro q₁ q₂ ⟨p₁, γ₁, htr₁, hex⟩
      refine ⟨p₁, ?_, hex⟩
      rw [OneLimitedAutomaton.step_cell_iff M (by simp) (by simp; omega)]
      refine ⟨γ₁, Dir.left, by simpa using htr₁, by simp, ?_, ?_⟩
      · simp [hvk]
      · simpa using hupd_vis.symm
    · rw [OneLimitedAutomaton.step_cell_iff M (by simp) (by simp; omega)]
      refine ⟨γ', Dir.right, by simpa using htr, by simp, ?_, ?_⟩
      · simp [hvk]
      · simpa using hupd_vis.symm

private lemma frozenExitsRight_rend (M : OneLimitedAutomaton Q α Γ) (w : List α)
    (tape : Fin w.length → Γ) (vis : Fin w.length → Bool)
    (hvis : ∀ i : Fin w.length, vis i = true) (p q : Q) :
    FrozenExitsRight M w tape vis (w.length + 1) le_rfl p q ↔
    (p, q) ∈ nextTable M { uv | FrozenExitsRight M w tape vis w.length (by omega) uv.1 uv.2 }
      .rend := by
  unfold FrozenExitsRight nextTable
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hrt, hstep⟩
    rw [fStepLe_succ_return_iff M w tape vis w.length le_rfl (fun i _ => hvis i)] at hrt
    rw [OneLimitedAutomaton.step_rend_iff M (by simp)] at hstep
    rcases hstep with ⟨γ', d, htr, hp, -, -⟩
    have hd : d = Dir.right := by
      cases d
      · simp at hp; omega
      · rfl
    subst hd
    refine ⟨r, γ', ?_, htr⟩
    refine rtg_mono' ?_ hrt
    rintro q₁ q₂ ⟨p₁, hleft, hex⟩
    rw [OneLimitedAutomaton.step_rend_iff M (by simp)] at hleft
    rcases hleft with ⟨γ₁, d₁, htr₁, hp₁, -, -⟩
    have hd₁ : d₁ = Dir.left := by
      cases d₁
      · rfl
      · simp at hp₁; omega
    subst hd₁
    exact ⟨p₁, γ₁, htr₁, hex⟩
  · rintro ⟨r, γ', hrt, htr⟩
    refine ⟨r, ?_, ?_⟩
    · rw [fStepLe_succ_return_iff M w tape vis w.length le_rfl (fun i _ => hvis i)]
      refine rtg_mono' ?_ hrt
      rintro q₁ q₂ ⟨p₁, γ₁, htr₁, hex⟩
      refine ⟨p₁, ?_, hex⟩
      rw [OneLimitedAutomaton.step_rend_iff M (by simp)]
      exact ⟨γ₁, Dir.left, htr₁, by simp, rfl, rfl⟩
    · rw [OneLimitedAutomaton.step_rend_iff M (by simp)]
      exact ⟨γ', Dir.right, htr, by simp, rfl, rfl⟩

/-- Exact characterization of `FrozenExitsRight` by `tableOfPrefix`. -/
private lemma frozenExitsRight_eq_tableOfPrefix (M : OneLimitedAutomaton Q α Γ) (w : List α)
    (tape : Fin w.length → Γ) (vis : Fin w.length → Bool) :
    ∀ k (hk : k ≤ w.length),
      (∀ i : Fin w.length, i.val < k → vis i = true) →
      { pq | FrozenExitsRight M w tape vis k (by omega) pq.1 pq.2 } =
        tableOfPrefix M (List.ofFn (fun i : Fin k => tape ⟨i.val, by omega⟩)) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    ext ⟨p, q⟩
    simp only [Set.mem_ofPred_eq, List.ofFn_zero, tableOfPrefix_nil]
    exact frozenExitsRight_zero M w tape vis p q
  | succ k ih =>
    intro hk hvis
    have hof :
        List.ofFn (fun i : Fin (k + 1) => tape ⟨i.val, by omega⟩) =
        List.ofFn (fun i : Fin k => tape ⟨i.val, by omega⟩) ++ [tape ⟨k, hk⟩] := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.length_ofFn] at hj1
        by_cases hjk : j < k
        · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hjk]), List.getElem_ofFn]
        · have hjeq : j = k := by omega
          subst hjeq
          rw [List.getElem_ofFn]
          simp [List.getElem_append_right]
    rw [hof, tableOfPrefix_append_singleton,
      ← ih (by omega) (fun i hi => hvis i (by omega))]
    ext ⟨p, q⟩
    exact frozenExitsRight_succ_cell M w tape vis k hk hvis p q

/-! ### General `1-LA` to `1NFA` Conversion (`n · 2^{n^2}` States, Pighizzini–Pisoni 2014) -/

/-- The `1NFA` simulating a `1-LA` `M` via frozen-prefix transition tables (`main.tex:1036-1045`,
[PP14, Thm. 2]), with state space `Q × Set (Q × Q)` of cardinality `n · 2^{n^2}`. -/
def oneLAToNFA (M : OneLimitedAutomaton Q α Γ) : NFA α (Q × Set (Q × Q)) where
  step qt a :=
    { qt' | ∃ p' γ d, (p', γ, d) ∈ M.step qt.1 (.sym (M.ofInput a)) ∧
        qt'.2 = nextTable M qt.2 (.sym γ) ∧
        match d with
        | .right => qt'.1 = p'
        | .left => ∃ r, (p', r) ∈ qt.2 ∧ (r, qt'.1) ∈ qt'.2 }
  start := {(M.start, initTable M)}
  accept := { qt | ∃ q' ∈ M.accept, (qt.1, q') ∈ nextTable M qt.2 .rend }

/-- Start state set of `oneLAToNFA M`. -/
@[simp]
lemma oneLAToNFA_start (M : OneLimitedAutomaton Q α Γ) :
    (oneLAToNFA M).start = {(M.start, initTable M)} := by
  rfl

/-- Transition characterization for `oneLAToNFA M`. -/
lemma mem_oneLAToNFA_step_iff (M : OneLimitedAutomaton Q α Γ)
    (qt qt' : Q × Set (Q × Q)) (a : α) :
    qt' ∈ (oneLAToNFA M).step qt a ↔
      ∃ p' γ d, (p', γ, d) ∈ M.step qt.1 (.sym (M.ofInput a)) ∧
        qt'.2 = nextTable M qt.2 (.sym γ) ∧
        match d with
        | .right => qt'.1 = p'
        | .left => ∃ r, (p', r) ∈ qt.2 ∧ (r, qt'.1) ∈ qt'.2 := by
  rfl

/-- Accepting-state characterization for `oneLAToNFA M`. -/
lemma mem_oneLAToNFA_accept_iff (M : OneLimitedAutomaton Q α Γ) (qt : Q × Set (Q × Q)) :
    qt ∈ (oneLAToNFA M).accept ↔
      ∃ q' ∈ M.accept, (qt.1, q') ∈ nextTable M qt.2 .rend := by
  rfl

/-- `M` reaches `(q, k + 1)` on tape `tape` with visited cells `{0, ..., k - 1}`, visiting only
positions `≤ k` before the final crossing into `k + 1`. -/
private def FirstVisitAt (M : OneLimitedAutomaton Q α Γ) (w : List α)
    (k : ℕ) (hk : k ≤ w.length) (q : Q) (tape : Fin w.length → Γ) : Prop :=
  let vis : Fin w.length → Bool := fun i => decide (i.val < k)
  (∀ i : Fin w.length, k ≤ i.val → tape i = M.ofInput w[i]) ∧
  if k = 0 then
    q = M.start
  else
    ∃ c, Relation.ReflTransGen (FStepLe M w k) (M.initCfg w) c ∧
      c.pos.val = k ∧ M.Step w c ⟨q, ⟨k + 1, by omega⟩, tape, vis⟩

private lemma firstVisitAt_reachable (M : OneLimitedAutomaton Q α Γ) {w : List α}
    {k : ℕ} {hk : k ≤ w.length} {q : Q} {tape : Fin w.length → Γ}
    (h : FirstVisitAt M w k hk q tape) :
    M.Reachable w ⟨q, ⟨k + 1, by omega⟩, tape, fun i => decide (i.val < k)⟩ := by
  rcases h with ⟨hunvis, hrest⟩
  by_cases hk0 : k = 0
  · subst hk0
    simp only [ite_true] at hrest
    subst hrest
    have hcfg : (⟨M.start, ⟨0 + 1, by omega⟩, tape, fun i => decide (i.val < 0)⟩ :
        OneLimitedAutomaton.Cfg Q Γ w) = M.initCfg w := by
      ext
      · simp
      · simp
      · simp [hunvis _ (Nat.zero_le _)]
      · simp
    rw [hcfg, OneLimitedAutomaton.reachable_iff]
  · simp only [hk0, ite_false] at hrest
    rcases hrest with ⟨c, hrt, _, hstep⟩
    rw [OneLimitedAutomaton.reachable_iff]
    exact (rtg_mono' (fun _ _ h => h.1) hrt).tail hstep

private lemma firstVisitAt_succ_iff (M : OneLimitedAutomaton Q α Γ) (w : List α)
    (k : ℕ) (hk : k < w.length) (q' : Q) (tape' : Fin w.length → Γ) :
    FirstVisitAt M w (k + 1) (by omega) q' tape' ↔
    ∃ q tape p' γ d,
      FirstVisitAt M w k (by omega) q tape ∧
      (p', γ, d) ∈ M.step q (.sym (M.ofInput w[k])) ∧
      tape' = Function.update tape ⟨k, hk⟩ γ ∧
      match d with
      | .right => q' = p'
      | .left =>
        let vis' : Fin w.length → Bool := fun i => decide (i.val < k + 1)
        ∃ r, FrozenExitsRight M w tape' vis' k (by omega) p' r ∧
          FrozenExitsRight M w tape' vis' (k + 1) (by omega) r q' := by
  let vis : Fin w.length → Bool := fun i => decide (i.val < k)
  let vis' : Fin w.length → Bool := fun i => decide (i.val < k + 1)
  have hvis_upd : Function.update vis ⟨k, hk⟩ true = vis' := by
    funext i
    by_cases hi : i = ⟨k, hk⟩
    · rw [hi, Function.update_self]; simp [vis']
    · rw [Function.update_of_ne hi]
      have hne : i.val ≠ k := fun h => hi (Fin.ext h)
      simp only [vis, vis']
      by_cases hlt : i.val < k
      · simp [hlt, show i.val < k + 1 by omega]
      · simp [hlt, show ¬ i.val < k + 1 by omega]
  have hvis_k_false : vis ⟨k, hk⟩ = false := by simp [vis]
  constructor
  · rintro ⟨hunvis', hrest⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] at hrest
    rcases hrest with ⟨c_last, hrt_last, hcl_pos, hstep_last⟩
    -- Take the first hitting time of position `k + 1` along `(M.initCfg w) →* c_last`.
    rw [rtg_iff_exists_pathN] at hrt_last
    rcases hrt_last with ⟨m, hm⟩
    rcases pathN_first_hit (fun x : OneLimitedAutomaton.Cfg Q Γ w => x.pos.val = k + 1)
        hm hcl_pos with ⟨m₁, m₂, c₁, _, hc₁_pos, hpre, hpost⟩
    have hpre_reach : M.Reachable w c₁ := by
      rw [OneLimitedAutomaton.reachable_iff]
      exact rtg_mono' (fun _ _ h => h.1.1) (rtg_iff_exists_pathN.mpr ⟨m₁, hpre⟩)
    -- Every cell `≥ k` is unvisited at `c₁` because all steps before `c₁` had `pos ≤ k`!
    have hc₁_vis : ∀ i : Fin w.length, c₁.visited i = vis i := by
      have hsub : ∀ i : Fin w.length, c₁.visited i = true → i.val < k := by
        have hinv : ∀ (t : ℕ) (a b : OneLimitedAutomaton.Cfg Q Γ w),
            PathN (fun u v => FStepLe M w (k + 1) u v ∧ u.pos.val ≠ k + 1) t a b →
            (∀ i : Fin w.length, a.visited i = true → i.val < k) →
            (∀ i : Fin w.length, b.visited i = true → i.val < k) := by
          intro t
          induction t with
          | zero => intro a _ hp ha; cases hp; exact ha
          | succ t iht =>
            intro a b hp ha
            cases hp with
            | @succ _ _ mid _ ham hmb =>
              refine iht mid b hmb ?_
              intro i hi
              by_cases h0 : a.pos.val = 0
              · have hst := ham.1.1
                rw [OneLimitedAutomaton.step_lend_iff M h0] at hst
                rcases hst with ⟨_, _, _, _, hv⟩
                rw [hv] at hi; exact ha i hi
              · by_cases h1 : a.pos.val ≤ w.length
                · have hst := ham.1.1
                  rw [OneLimitedAutomaton.step_cell_iff M (by omega) h1] at hst
                  rcases hst with ⟨_, _, _, _, _, hv⟩
                  rw [hv] at hi
                  by_cases heq : i = ⟨a.pos.val - 1, by omega⟩
                  · have := ham.1.2.1; have := ham.2; rw [heq]; dsimp; omega
                  · rw [Function.update_of_ne heq] at hi; exact ha i hi
                · by_cases h2 : a.pos.val = w.length + 1
                  · have := ham.1.2.1; have := ham.2; omega
                  · exact False.elim (OneLimitedAutomaton.not_step_halted M (by omega) ham.1.1)
        exact hinv m₁ (M.initCfg w) c₁ hpre (fun i hi => by simp at hi)
      intro i
      simp only [vis]
      by_cases hlt : i.val < k
      · simp only [hlt, decide_true]
        exact (M.visited_prefix_invariant hpre_reach).1 i (by omega)
      · simp only [hlt, decide_false]
        exact Bool.eq_false_iff.mpr (fun ht => hlt (hsub i ht))
    have hc₁_unvis : ∀ i : Fin w.length, k ≤ i.val → c₁.tape i = M.ofInput w[i] := by
      intro i hi
      apply M.tape_eq_of_not_visited hpre_reach
      rw [hc₁_vis i]
      simp [vis, show ¬ i.val < k by omega]
    have hfv1 : FirstVisitAt M w k (by omega) c₁.state c₁.tape := by
      refine ⟨hc₁_unvis, ?_⟩
      by_cases hk0 : k = 0
      · subst hk0
        simp only [ite_true]
        cases hpre with
        | zero => simp
        | @succ _ _ _ _ hbad _ => exact False.elim (hbad.2 (by simp))
      · simp only [hk0, ite_false]
        have hrt_pre : Relation.ReflTransGen
            (fun a b => FStepLe M w (k + 1) a b ∧ a.pos.val ≠ k + 1) (M.initCfg w) c₁ :=
          rtg_iff_exists_pathN.mpr ⟨m₁, hpre⟩
        rcases Relation.ReflTransGen.cases_tail hrt_pre with heq | ⟨c_prev, hpre', hlast⟩
        · have hp := congrArg (fun x => x.pos.val) heq
          simp at hp; omega
        · have hprev_pos : c_prev.pos.val = k := by
            rcases oneLA_step_pos_diff M w hlast.1.1 with hup | hdn
            · omega
            · have := hlast.1.2.1; have := hlast.2; omega
          have hmono : ∀ a b, Relation.ReflTransGen
              (fun u v => FStepLe M w (k + 1) u v ∧ u.pos.val ≠ k + 1) a b →
              b.pos.val ≤ k → Relation.ReflTransGen (FStepLe M w k) a b := by
            intro a b hab hb
            induction hab using Relation.ReflTransGen.head_induction_on with
            | refl => exact Relation.ReflTransGen.refl
            | @head u v huv hrest_uv ih_uv =>
              have hu_le : u.pos.val ≤ k := by have := huv.1.2.1; have := huv.2; omega
              have hv_le : v.pos.val ≤ k := by
                cases hrest_uv using Relation.ReflTransGen.head_induction_on with
                | refl => exact hb
                | head hvw _ => have := hvw.1.2.1; have := hvw.2; omega
              exact Relation.ReflTransGen.head ⟨huv.1.1, hu_le, hv_le⟩ ih_uv
          have hc₁_eq : c₁ = ⟨c₁.state, ⟨k + 1, by omega⟩, c₁.tape, vis⟩ := by
            ext
            · rfl
            · exact hc₁_pos
            · rfl
            · exact hc₁_vis _
          rw [hc₁_eq] at hlast
          exact ⟨c_prev, hmono _ _ hpre' (by omega), hprev_pos, hlast.1.1⟩
    -- Now examine the very first step OUT of `c₁` (which is at unvisited cell `k`, pos `k + 1`)!
    cases hpost with
    | zero =>
      -- `c₁ = c_last`, so `hstep_last` IS the step out of `c_last` (moving right to `k + 2`).
      rw [OneLimitedAutomaton.step_cell_iff M (by omega) (by omega)] at hstep_last
      rcases hstep_last with ⟨γ, d, htr, hp, ht, hv⟩
      have hd : d = Dir.right := by
        cases d
        · simp at hp; omega
        · rfl
      subst hd
      have hidx : (⟨c_last.pos.val - 1, by omega⟩ : Fin w.length) = ⟨k, hk⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at htr ht hv
      rw [hc₁_unvis ⟨k, hk⟩ le_rfl] at htr
      have hvk_f : c_last.visited ⟨k, hk⟩ = false := by rw [hc₁_vis]; exact hvis_k_false
      rw [hvk_f] at ht
      simp only [Bool.false_eq_true, ite_false] at ht
      exact ⟨c_last.state, c_last.tape, q', γ, Dir.right, hfv1, htr, ht, rfl⟩
    | @succ m₂' _ c₂ _ hstep1 hpost' =>
      -- First step from `c₁` to `c₂` stays in `≤ k + 1`, so it MUST move LEFT to `k`!
      have hstep1_cell := hstep1.1
      rw [OneLimitedAutomaton.step_cell_iff M (by omega) (by omega)] at hstep1_cell
      rcases hstep1_cell with ⟨γ, d, htr, hp, ht, hv⟩
      have hd : d = Dir.left := by
        cases d
        · rfl
        · have := hstep1.2.2; simp at hp; omega
      subst hd
      have hidx : (⟨c₁.pos.val - 1, by omega⟩ : Fin w.length) = ⟨k, hk⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at htr ht hv
      rw [hc₁_unvis ⟨k, hk⟩ le_rfl] at htr
      have hvk_f : c₁.visited ⟨k, hk⟩ = false := by rw [hc₁_vis]; exact hvis_k_false
      rw [hvk_f] at ht
      simp only [Bool.false_eq_true, ite_false] at ht
      have hc₂_vis : c₂.visited = vis' := by
        rw [hv, show c₁.visited = vis from funext hc₁_vis, hvis_upd]
      have hvis'_all : ∀ i : Fin w.length, i.val < k + 1 → c₂.visited i = true := by
        intro i hi; rw [hc₂_vis]; simp [vis', hi]
      have hpost'_rt : Relation.ReflTransGen (FStepLe M w (k + 1)) c₂ c_last :=
        rtg_iff_exists_pathN.mpr ⟨m₂', hpost'⟩
      have hpres_post := fStepLe_preserves_frozen M hpost'_rt hvis'_all
      have hpres_last := step_preserves_frozen M (k := k + 1) hstep_last (by omega)
        (by rw [hpres_post.2]; exact hvis'_all)
      have htape'_eq : tape' = Function.update c₁.tape ⟨k, hk⟩ γ := by
        have := hpres_last.1.trans (hpres_post.1.trans ht)
        exact this
      have hc₂_pos : c₂.pos.val = k := by simp at hp; omega
      have hc₂_eq : c₂ = ⟨c₂.state, ⟨k, by omega⟩, tape', vis'⟩ := by
        ext
        · rfl
        · exact hc₂_pos
        · exact congrFun (htape'_eq.trans ht.symm).symm _
        · exact congrFun hc₂_vis _
      -- Now split `hpost'` at the FIRST return to position `k + 1`!
      rcases pathN_first_hit (fun x : OneLimitedAutomaton.Cfg Q Γ w => x.pos.val = k + 1)
          hpost' hcl_pos with ⟨m₂a, m₂b, c₃, _, hc₃_pos, hret_pre, hret_post⟩
      have hret_rt : Relation.ReflTransGen (FStepLe M w (k + 1)) c₂ c₃ :=
        rtg_mono' (fun _ _ h => h.1) (rtg_iff_exists_pathN.mpr ⟨m₂a, hret_pre⟩)
      have hpres3 := fStepLe_preserves_frozen M hret_rt hvis'_all
      have hc₃_eq : c₃ = ⟨c₃.state, ⟨k + 1, by omega⟩, tape', vis'⟩ := by
        ext
        · rfl
        · exact hc₃_pos
        · exact congrFun (hpres3.1.trans (ht.trans htape'_eq.symm)) _
        · exact congrFun (hpres3.2.trans hc₂_vis) _
      have hcl_eq : c_last = ⟨c_last.state, ⟨k + 1, by omega⟩, tape', vis'⟩ := by
        ext
        · rfl
        · exact hcl_pos
        · exact congrFun (hpres_post.1.trans (ht.trans htape'_eq.symm)) _
        · exact congrFun (hpres_post.2.trans hc₂_vis) _
      rw [hc₂_eq] at hret_pre
      have hret_pre' : PathN (fun a b => FStepLe M w (k + 1) a b ∧ a.pos.val ≠ k + 1) m₂a
          ⟨c₂.state, ⟨k, by omega⟩, tape', vis'⟩ ⟨c₃.state, ⟨k + 1, by omega⟩, tape', vis'⟩ := by
        simpa [← hc₃_eq] using hret_pre
      have hret_post' : PathN (FStepLe M w (k + 1)) m₂b
          ⟨c₃.state, ⟨k + 1, by omega⟩, tape', vis'⟩
          ⟨c_last.state, ⟨k + 1, by omega⟩, tape', vis'⟩ := by
        simpa [← hc₃_eq, ← hcl_eq] using hret_post
      have hstep_last' : M.Step w ⟨c_last.state, ⟨k + 1, by omega⟩, tape', vis'⟩
          ⟨q', ⟨k + 1 + 1, by omega⟩, tape', vis'⟩ := by
        simpa [← hcl_eq] using hstep_last
      have hex1 : FrozenExitsRight M w tape' vis' k (by omega) c₂.state c₃.state := by
        have hrt_ret : Relation.ReflTransGen
            (fun a b => FStepLe M w (k + 1) a b ∧ a.pos.val ≠ k + 1)
            ⟨c₂.state, ⟨k, by omega⟩, tape', vis'⟩
            ⟨c₃.state, ⟨k + 1, by omega⟩, tape', vis'⟩ :=
          rtg_iff_exists_pathN.mpr ⟨m₂a, hret_pre'⟩
        rcases Relation.ReflTransGen.cases_tail hrt_ret with heq | ⟨c_r, hstay_r, hcross_r⟩
        · have hp' := congrArg (fun x => x.pos.val) heq
          simp at hp'
        · have hcr_pos : c_r.pos.val = k := by
            rcases oneLA_step_pos_diff M w hcross_r.1.1 with hup | hdn
            · simp at hup; omega
            · have := hcross_r.1.2.1; have := hcross_r.2; simp at hdn; omega
          have hpres_r := fStepLe_preserves_frozen M
            (rtg_mono' (fun _ _ h => h.1) hstay_r) (fun i hi => by simp [vis', hi])
          have hcr_eq : c_r = ⟨c_r.state, ⟨k, by omega⟩, tape', vis'⟩ := by
            ext
            · rfl
            · exact hcr_pos
            · exact congrFun hpres_r.1 _
            · exact congrFun hpres_r.2 _
          rw [hcr_eq] at hstay_r hcross_r
          refine ⟨c_r.state, ?_, hcross_r.1.1⟩
          have hmono : ∀ a b, Relation.ReflTransGen
              (fun u v => FStepLe M w (k + 1) u v ∧ u.pos.val ≠ k + 1) a b →
              b.pos.val ≤ k → Relation.ReflTransGen (FStepLe M w k) a b := by
            intro a b hab hb
            induction hab using Relation.ReflTransGen.head_induction_on with
            | refl => exact Relation.ReflTransGen.refl
            | @head u v huv hrest_uv ih_uv =>
              have hu_le : u.pos.val ≤ k := by have := huv.1.2.1; have := huv.2; omega
              have hv_le : v.pos.val ≤ k := by
                cases hrest_uv using Relation.ReflTransGen.head_induction_on with
                | refl => exact hb
                | head hvw _ => have := hvw.1.2.1; have := hvw.2; omega
              exact Relation.ReflTransGen.head ⟨huv.1.1, hu_le, hv_le⟩ ih_uv
          exact hmono _ _ hstay_r (by simp)
      have hex2 : FrozenExitsRight M w tape' vis' (k + 1) (by omega) c₃.state q' :=
        ⟨c_last.state, rtg_iff_exists_pathN.mpr ⟨m₂b, hret_post'⟩, hstep_last'⟩
      exact ⟨c₁.state, c₁.tape, c₂.state, γ, Dir.left, hfv1, htr, htape'_eq, c₃.state, hex1, hex2⟩
  · rintro ⟨q, tape, p', γ, d, hfv, htr, rfl, hd⟩
    rcases hfv with ⟨hunvis, hpre_fv⟩
    have hunvis' : ∀ i : Fin w.length, k + 1 ≤ i.val →
        Function.update tape ⟨k, hk⟩ γ i = M.ofInput w[i] := by
      intro i hi
      have hne : i ≠ ⟨k, hk⟩ := fun heq => by rw [heq] at hi; simp at hi
      rw [Function.update_of_ne hne]
      exact hunvis i (by omega)
    have hreach_k : Relation.ReflTransGen (FStepLe M w (k + 1)) (M.initCfg w)
        ⟨q, ⟨k + 1, by omega⟩, tape, vis⟩ := by
      by_cases hk0 : k = 0
      · subst hk0
        simp only [ite_true] at hpre_fv
        subst hpre_fv
        have hcfg : (⟨M.start, ⟨0 + 1, by omega⟩, tape, vis⟩ :
            OneLimitedAutomaton.Cfg Q Γ w) = M.initCfg w := by
          ext
          · simp
          · simp
          · simp [hunvis _ (Nat.zero_le _)]
          · simp [vis]
        rw [hcfg]
      · simp only [hk0, ite_false] at hpre_fv
        rcases hpre_fv with ⟨c, hrt, hcpos, hstep⟩
        have h1 : Relation.ReflTransGen (FStepLe M w (k + 1)) (M.initCfg w) c :=
          rtg_mono' (fun _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩) hrt
        exact h1.tail ⟨hstep, by omega, by simp⟩
    refine ⟨hunvis', ?_⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    cases d with
    | right =>
      subst hd
      refine ⟨⟨q, ⟨k + 1, by omega⟩, tape, vis⟩, hreach_k, rfl, ?_⟩
      rw [OneLimitedAutomaton.step_cell_iff M (by simp) (by simp; omega)]
      refine ⟨γ, Dir.right, ?_, by simp, ?_, ?_⟩
      · simpa [hunvis ⟨k, hk⟩ le_rfl] using htr
      · simp [hvis_k_false]
      · simpa using hvis_upd.symm
    | left =>
      rcases hd with ⟨r, ⟨r₁, hstay1, hcross1⟩, ⟨r₂, hstay2, hcross2⟩⟩
      have hstep_left : FStepLe M w (k + 1)
          ⟨q, ⟨k + 1, by omega⟩, tape, vis⟩
          ⟨p', ⟨k, by omega⟩, Function.update tape ⟨k, hk⟩ γ, vis'⟩ := by
        refine ⟨?_, by simp, by simp⟩
        rw [OneLimitedAutomaton.step_cell_iff M (by simp) (by simp; omega)]
        refine ⟨γ, Dir.left, ?_, by simp, ?_, ?_⟩
        · simpa [hunvis ⟨k, hk⟩ le_rfl] using htr
        · simp [hvis_k_false]
        · simpa using hvis_upd.symm
      have hstay1' : Relation.ReflTransGen (FStepLe M w (k + 1))
          ⟨p', ⟨k, by omega⟩, Function.update tape ⟨k, hk⟩ γ, vis'⟩
          ⟨r₁, ⟨k, by omega⟩, Function.update tape ⟨k, hk⟩ γ, vis'⟩ :=
        rtg_mono' (fun _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩) hstay1
      have hcross1' : FStepLe M w (k + 1)
          ⟨r₁, ⟨k, by omega⟩, Function.update tape ⟨k, hk⟩ γ, vis'⟩
          ⟨r, ⟨k + 1, by omega⟩, Function.update tape ⟨k, hk⟩ γ, vis'⟩ :=
        ⟨hcross1, by simp, by simp⟩
      exact ⟨⟨r₂, ⟨k + 1, by omega⟩, Function.update tape ⟨k, hk⟩ γ, vis'⟩,
        ((hreach_k.tail hstep_left).trans (hstay1'.tail hcross1')).trans hstay2, rfl, hcross2⟩

private lemma oneLAToNFA_evalFrom_take (M : OneLimitedAutomaton Q α Γ) (w : List α) :
    ∀ k (hk : k ≤ w.length) (q : Q) (τ : Set (Q × Q)),
      (q, τ) ∈ (oneLAToNFA M).evalFrom {(M.start, initTable M)} (w.take k) ↔
      ∃ tape : Fin w.length → Γ,
        FirstVisitAt M w k hk q tape ∧
        τ = tableOfPrefix M (List.ofFn (fun i : Fin k => tape ⟨i.val, by omega⟩)) := by
  intro k
  induction k with
  | zero =>
    intro _ q τ
    simp only [List.take_zero, NFA.evalFrom_nil, Set.mem_singleton_iff, Prod.mk.injEq,
      List.ofFn_zero, tableOfPrefix_nil]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun i => M.ofInput w[i], ⟨fun _ _ => rfl, rfl⟩, rfl⟩
    · rintro ⟨tape, ⟨_, hq⟩, rfl⟩
      exact ⟨hq, rfl⟩
  | succ k ih =>
    intro hk q' τ'
    have htake : w.take (k + 1) = w.take k ++ [w[k]] := List.take_succ_eq_append_getElem (by omega)
    rw [htake, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
    constructor
    · rintro ⟨⟨q, τ⟩, hmem, hstep⟩
      rcases (ih (by omega) q τ).mp hmem with ⟨tape, hfv, rfl⟩
      rcases hstep with ⟨p', γ, d, htr, rfl, hd⟩
      let tape' := Function.update tape ⟨k, hk⟩ γ
      let vis' : Fin w.length → Bool := fun i => decide (i.val < k + 1)
      have hprefix_eq :
          List.ofFn (fun i : Fin k => tape' ⟨i.val, by omega⟩) =
          List.ofFn (fun i : Fin k => tape ⟨i.val, by omega⟩) := by
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          simp only [List.length_ofFn] at hj1
          rw [List.getElem_ofFn, List.getElem_ofFn]
          exact Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            _ _
      have hprefix_succ :
          List.ofFn (fun i : Fin (k + 1) => tape' ⟨i.val, by omega⟩) =
          List.ofFn (fun i : Fin k => tape ⟨i.val, by omega⟩) ++ [γ] := by
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          simp only [List.length_ofFn] at hj1
          by_cases hjk : j < k
          · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hjk]), List.getElem_ofFn]
            exact Function.update_of_ne
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega) _ _
          · have hjeq : j = k := by omega
            subst hjeq
            rw [List.getElem_ofFn]
            simp [List.getElem_append_right, tape']
      refine ⟨tape', ?_, by rw [hprefix_succ, tableOfPrefix_append_singleton]⟩
      rw [firstVisitAt_succ_iff M w k hk q' tape']
      refine ⟨q, tape, p', γ, d, hfv, htr, rfl, ?_⟩
      cases d with
      | right => exact hd
      | left =>
        rcases hd with ⟨r, hr1, hr2⟩
        have htab1 := frozenExitsRight_eq_tableOfPrefix M w tape' vis' k (by omega)
          (fun i hi => by simp [vis']; omega)
        have htab2 := frozenExitsRight_eq_tableOfPrefix M w tape' vis' (k + 1) hk
          (fun i hi => by simp [vis', hi])
        refine ⟨r, ?_, ?_⟩
        · have : (p', r) ∈ { pq | FrozenExitsRight M w tape' vis' k (by omega) pq.1 pq.2 } := by
            rw [htab1, hprefix_eq]; exact hr1
          exact this
        · have : (r, q') ∈
              { pq | FrozenExitsRight M w tape' vis' (k + 1) (by omega) pq.1 pq.2 } := by
            rw [htab2, hprefix_succ, tableOfPrefix_append_singleton]; exact hr2
          exact this
    · rintro ⟨tape', hfv', rfl⟩
      rw [firstVisitAt_succ_iff M w k hk q' tape'] at hfv'
      rcases hfv' with ⟨q, tape, p', γ, d, hfv, htr, rfl, hd⟩
      let vis' : Fin w.length → Bool := fun i => decide (i.val < k + 1)
      have hprefix_eq :
          List.ofFn (fun i : Fin k => Function.update tape ⟨k, hk⟩ γ ⟨i.val, by omega⟩) =
          List.ofFn (fun i : Fin k => tape ⟨i.val, by omega⟩) := by
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          simp only [List.length_ofFn] at hj1
          rw [List.getElem_ofFn, List.getElem_ofFn]
          exact Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            _ _
      have hprefix_succ :
          List.ofFn (fun i : Fin (k + 1) => Function.update tape ⟨k, hk⟩ γ ⟨i.val, by omega⟩) =
          List.ofFn (fun i : Fin k => tape ⟨i.val, by omega⟩) ++ [γ] := by
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          simp only [List.length_ofFn] at hj1
          by_cases hjk : j < k
          · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hjk]), List.getElem_ofFn]
            exact Function.update_of_ne
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega) _ _
          · have hjeq : j = k := by omega
            subst hjeq
            rw [List.getElem_ofFn]
            simp [List.getElem_append_right]
      refine ⟨(q, tableOfPrefix M (List.ofFn (fun i : Fin k => tape ⟨i.val, by omega⟩))),
        (ih (by omega) q _).mpr ⟨tape, hfv, rfl⟩, ?_⟩
      refine ⟨p', γ, d, htr, by rw [hprefix_succ, tableOfPrefix_append_singleton], ?_⟩
      cases d with
      | right => exact hd
      | left =>
        rcases hd with ⟨r, hr1, hr2⟩
        have htab1 := frozenExitsRight_eq_tableOfPrefix M w (Function.update tape ⟨k, hk⟩ γ)
          vis' k (by omega) (fun i hi => by simp [vis']; omega)
        have htab2 := frozenExitsRight_eq_tableOfPrefix M w (Function.update tape ⟨k, hk⟩ γ)
          vis' (k + 1) hk (fun i hi => by simp [vis', hi])
        refine ⟨r, ?_, ?_⟩
        · rw [← hprefix_eq, ← htab1]; exact hr1
        · rw [← htab2]; exact hr2

/-- The transition-table `1NFA` accepts the exact language of `M : OneLimitedAutomaton Q α Γ`. -/
theorem accepts_oneLAToNFA (M : OneLimitedAutomaton Q α Γ) :
    (oneLAToNFA M).accepts = M.language := by
  ext w
  rw [NFA.mem_accepts, OneLimitedAutomaton.mem_language_iff, OneLimitedAutomaton.accepts_iff]
  change (∃ qt ∈ (oneLAToNFA M).accept,
      qt ∈ (oneLAToNFA M).evalFrom {(M.start, initTable M)} w) ↔ _
  have htake_all : w.take w.length = w := List.take_length
  let visAll : Fin w.length → Bool := fun i => decide (i.val < w.length)
  have hvisAll_true : ∀ i : Fin w.length, visAll i = true := fun i => by simp [visAll]
  constructor
  · rintro ⟨⟨q, τ⟩, ⟨q', hacc, hrend⟩, heval⟩
    rw [← htake_all] at heval
    rcases (oneLAToNFA_evalFrom_take M w w.length le_rfl q τ).mp heval with ⟨tape, hfv, rfl⟩
    have htab := frozenExitsRight_eq_tableOfPrefix M w tape visAll w.length le_rfl
      (fun i _ => hvisAll_true i)
    rw [← htab] at hrend
    have hex_rend := (frozenExitsRight_rend M w tape visAll hvisAll_true q q').mpr hrend
    rcases hex_rend with ⟨r, hstay, hstep⟩
    have hreach_q := firstVisitAt_reachable M hfv
    rw [OneLimitedAutomaton.reachable_iff] at hreach_q
    have hstay' : Relation.ReflTransGen (M.Step w)
        ⟨q, ⟨w.length + 1, by omega⟩, tape, visAll⟩
        ⟨r, ⟨w.length + 1, by omega⟩, tape, visAll⟩ :=
      rtg_mono' (fun _ _ h => h.1) hstay
    exact ⟨⟨q', ⟨w.length + 2, by omega⟩, tape, visAll⟩,
      (OneLimitedAutomaton.reachable_iff M w _).mpr ((hreach_q.trans hstay').tail hstep),
      (OneLimitedAutomaton.isAcceptingCfg_iff M _).mpr ⟨rfl, hacc⟩⟩
  · rintro ⟨c, hreach, hacc_cfg⟩
    rw [OneLimitedAutomaton.reachable_iff] at hreach
    rw [OneLimitedAutomaton.isAcceptingCfg_iff] at hacc_cfg
    rcases hacc_cfg with ⟨hcpos, hacc⟩
    rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨c_last, hpre, hstep_last⟩
    · have hp := congrArg (fun x => x.pos.val) heq
      simp at hp; omega
    · have hcl_pos : c_last.pos.val = w.length + 1 := by
        rcases oneLA_step_pos_diff M w hstep_last with hup | hdn
        · omega
        · omega
      have hpre_le : Relation.ReflTransGen (FStepLe M w (w.length + 1)) (M.initCfg w) c_last := by
        have hmono : ∀ a b, Relation.ReflTransGen (M.Step w) a b →
            b.pos.val ≤ w.length + 1 →
            Relation.ReflTransGen (FStepLe M w (w.length + 1)) a b := by
          intro a b hab hb
          induction hab using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | @head u v huv hrest ih =>
            have hu : u.pos.val ≤ w.length + 1 := by
              by_contra hgt
              exact OneLimitedAutomaton.not_step_halted M (by omega) huv
            have hv : v.pos.val ≤ w.length + 1 := by
              cases hrest using Relation.ReflTransGen.head_induction_on with
              | refl => exact hb
              | head hvw _ =>
                by_contra hgt
                exact OneLimitedAutomaton.not_step_halted M (by omega) hvw
            exact Relation.ReflTransGen.head ⟨huv, hu, hv⟩ ih
        exact hmono _ _ hpre (by omega)
      -- First hitting time of `pos = w.length + 1` along `hpre_le`:
      rw [rtg_iff_exists_pathN] at hpre_le
      rcases hpre_le with ⟨m, hm⟩
      rcases pathN_first_hit (fun x : OneLimitedAutomaton.Cfg Q Γ w => x.pos.val = w.length + 1)
          hm hcl_pos with ⟨m₁, m₂, c₁, _, hc₁_pos, hfirst, htail⟩
      have hreach_c1 : M.Reachable w c₁ := by
        rw [OneLimitedAutomaton.reachable_iff]
        exact rtg_mono' (fun _ _ h => h.1.1) (rtg_iff_exists_pathN.mpr ⟨m₁, hfirst⟩)
      have hc₁_vis : c₁.visited = visAll := by
        funext i
        rw [hvisAll_true i]
        exact (M.visited_prefix_invariant hreach_c1).1 i (by omega)
      have hfv1 : FirstVisitAt M w w.length le_rfl c₁.state c₁.tape := by
        refine ⟨fun i hi => by omega, ?_⟩
        by_cases hlen0 : w.length = 0
        · simp only [hlen0, ite_true]
          cases hfirst with
          | zero => simp
          | @succ _ _ _ _ hbad _ => exact False.elim (hbad.2 (by simp [hlen0]))
        · simp only [hlen0, ite_false]
          have hrt_first : Relation.ReflTransGen
              (fun a b => FStepLe M w (w.length + 1) a b ∧ a.pos.val ≠ w.length + 1)
              (M.initCfg w) c₁ :=
            rtg_iff_exists_pathN.mpr ⟨m₁, hfirst⟩
          rcases Relation.ReflTransGen.cases_tail hrt_first with heq | ⟨c_prev, hstay0, hcross0⟩
          · have hp := congrArg (fun x => x.pos.val) heq
            simp at hp; omega
          · have hprev_pos : c_prev.pos.val = w.length := by
              rcases oneLA_step_pos_diff M w hcross0.1.1 with hup | hdn
              · omega
              · have := hcross0.1.2.1; have := hcross0.2; omega
            have hmono : ∀ a b, Relation.ReflTransGen
                (fun u v => FStepLe M w (w.length + 1) u v ∧ u.pos.val ≠ w.length + 1) a b →
                b.pos.val ≤ w.length → Relation.ReflTransGen (FStepLe M w w.length) a b := by
              intro a b hab hb
              induction hab using Relation.ReflTransGen.head_induction_on with
              | refl => exact Relation.ReflTransGen.refl
              | @head u v huv hrest_uv ih_uv =>
                have hu_le : u.pos.val ≤ w.length := by have := huv.1.2.1; have := huv.2; omega
                have hv_le : v.pos.val ≤ w.length := by
                  cases hrest_uv using Relation.ReflTransGen.head_induction_on with
                  | refl => exact hb
                  | head hvw _ => have := hvw.1.2.1; have := hvw.2; omega
                exact Relation.ReflTransGen.head ⟨huv.1.1, hu_le, hv_le⟩ ih_uv
            have hc₁_eq : c₁ = ⟨c₁.state, ⟨w.length + 1, by omega⟩, c₁.tape, visAll⟩ := by
              ext
              · rfl
              · exact hc₁_pos
              · rfl
              · exact congrFun hc₁_vis _
            rw [hc₁_eq] at hcross0
            exact ⟨c_prev, hmono _ _ hstay0 (by omega), hprev_pos, hcross0.1.1⟩
      have htail_rt : Relation.ReflTransGen (FStepLe M w (w.length + 1)) c₁ c_last :=
        rtg_iff_exists_pathN.mpr ⟨m₂, htail⟩
      have hpres_tail := fStepLe_preserves_frozen M htail_rt
        (fun i _ => by rw [hc₁_vis]; exact hvisAll_true i)
      have hpres_last := step_preserves_frozen M (k := w.length + 1) hstep_last (by omega)
        (fun i _ => by rw [hpres_tail.2, hc₁_vis]; exact hvisAll_true i)
      have hc₁_eq : c₁ = ⟨c₁.state, ⟨w.length + 1, by omega⟩, c₁.tape, visAll⟩ := by
        ext
        · rfl
        · exact hc₁_pos
        · rfl
        · exact congrFun hc₁_vis _
      have hcl_eq : c_last = ⟨c_last.state, ⟨w.length + 1, by omega⟩, c₁.tape, visAll⟩ := by
        ext
        · rfl
        · exact hcl_pos
        · exact congrFun hpres_tail.1 _
        · exact congrFun (hpres_tail.2.trans hc₁_vis) _
      have hc_eq : c = ⟨c.state, ⟨w.length + 2, by omega⟩, c₁.tape, visAll⟩ := by
        ext
        · rfl
        · exact hcpos
        · exact congrFun (hpres_last.1.trans hpres_tail.1) _
        · exact congrFun (hpres_last.2.trans (hpres_tail.2.trans hc₁_vis)) _
      rw [hc₁_eq, hcl_eq] at htail_rt
      rw [hcl_eq, hc_eq] at hstep_last
      have hex_rend : FrozenExitsRight M w c₁.tape visAll (w.length + 1) le_rfl c₁.state c.state :=
        ⟨c_last.state, htail_rt, hstep_last⟩
      rw [frozenExitsRight_rend M w c₁.tape visAll hvisAll_true,
        frozenExitsRight_eq_tableOfPrefix M w c₁.tape visAll w.length le_rfl
          (fun i _ => hvisAll_true i)] at hex_rend
      refine ⟨(c₁.state, tableOfPrefix M (List.ofFn (fun i : Fin w.length => c₁.tape i))),
        ⟨c.state, hacc, hex_rend⟩, ?_⟩
      have hmem := (oneLAToNFA_evalFrom_take M w w.length le_rfl c₁.state _).mpr
        ⟨c₁.tape, hfv1, rfl⟩
      rw [htake_all] at hmem
      exact hmem

/-- Every `n`-state `1-LA` can be simulated by an equivalent `1NFA` with `n · 2^{n^2}` states
(Pighizzini–Pisoni 2014, Theorem 2; `main.tex:735-745`, `main.tex:1045`). -/
theorem oneLA_to_nfa_bound.{u, v, w} {Q : Type u} {α : Type v} {Γ : Type w} [Fintype Q]
    (M : OneLimitedAutomaton Q α Γ) :
    ∃ (S : Type u) (_ : Fintype S) (N : NFA α S),
      N.accepts = M.language ∧
      Fintype.card S = Fintype.card Q * 2 ^ (Fintype.card Q ^ 2) := by
  classical
  refine ⟨Q × Set (Q × Q), inferInstance, oneLAToNFA M, accepts_oneLAToNFA M, ?_⟩
  rw [Fintype.card_prod, Fintype.card_set, Fintype.card_prod, ← sq]

/-- Every `n`-state `1-LA` can be simulated by an equivalent `2NFA` with `n · 2^{n^2}` states. -/
theorem oneLA_to_twoWayNFA_bound.{u, v, w} {Q : Type u} {α : Type v} {Γ : Type w} [Fintype Q]
    (M : OneLimitedAutomaton Q α Γ) :
    ∃ (S : Type u) (_ : Fintype S) (A : TwoWayNFA S α),
      A.language = M.language ∧
      Fintype.card S = Fintype.card Q * 2 ^ (Fintype.card Q ^ 2) := by
  classical
  refine ⟨Q × Set (Q × Q), inferInstance,
    TwoWayNFA.ofSingleStartNFA (oneLAToNFA M) (M.start, initTable M), ?_, ?_⟩
  · rw [TwoWayNFA.language_ofSingleStartNFA _ _ rfl, accepts_oneLAToNFA]
  · rw [Fintype.card_prod, Fintype.card_set, Fintype.card_prod, ← sq]

/-- Every `n`-state `1-LA` can be simulated by an equivalent complete `1DFA` with
`2^{n · 2^{n^2}}` states (subset construction on `oneLAToNFA`). -/
theorem oneLA_to_dfa_bound.{u, v, w} {Q : Type u} {α : Type v} {Γ : Type w} [Fintype Q]
    (M : OneLimitedAutomaton Q α Γ) :
    ∃ (S : Type u) (_ : Fintype S) (D : DFA α S),
      D.accepts = M.language ∧
      Fintype.card S = 2 ^ (Fintype.card Q * 2 ^ (Fintype.card Q ^ 2)) := by
  classical
  refine ⟨Set (Q × Set (Q × Q)), inferInstance, (oneLAToNFA M).toDFA, ?_, ?_⟩
  · rw [NFA.toDFA_correct, accepts_oneLAToNFA]
  · rw [Fintype.card_set, Fintype.card_prod, Fintype.card_set, Fintype.card_prod, ← sq]

end Tables

/-! ### Theorem 6 (`th:upperNonDetAM`): Upper Bounds for Always-Marking `1-LA`s -/

section AlwaysMarkingUpper

variable {Q α : Type*}

/-- Subset-and-table complete `1DFA` for an always-marking `1-LA` `M`, collapsing all pairs with
empty state subset into the unique sink state `none` (`main.tex:1055-1071`). -/
noncomputable def amToCompleteDFA (M : OneLimitedAutomaton Q α (MarkedSym α)) :
    DFA α (Option ({ S : Set Q // S.Nonempty } × Set (Q × Q))) where
  step
    | none, _ => none
    | some (S, τ), a =>
      let τ' := nextTable M τ (.sym (.marked a))
      let S' : Set Q := { q' | ∃ q ∈ S.val, (q', τ') ∈ (oneLAToNFA M).step (q, τ) a }
      match Classical.dec S'.Nonempty with
      | isTrue h => some (⟨S', h⟩, τ')
      | isFalse _ => none
  start := some (⟨{M.start}, Set.singleton_nonempty M.start⟩, initTable M)
  accept :=
    { st | ∃ S τ, st = some (S, τ) ∧
      ∃ q ∈ S.val, ∃ q' ∈ M.accept, (q, q') ∈ nextTable M τ .rend }

private lemma am_oneLAToNFA_table_det {M : OneLimitedAutomaton Q α (MarkedSym α)}
    (ham : M.IsAlwaysMarking) (w : List α) :
    ∀ q τ, (q, τ) ∈ (oneLAToNFA M).evalFrom {(M.start, initTable M)} w →
      τ = tableOfPrefix M (w.map MarkedSym.marked) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro q τ h
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, Prod.mk.injEq] at h
    exact h.2
  | append_singleton w a ih =>
    intro q' τ' h
    rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet] at h
    rcases h with ⟨⟨q, τ⟩, hmem, ⟨p', γ, d, htr, hτ', -⟩⟩
    have hτ := ih q τ hmem
    rw [ham.ofInput_eq, MarkedSym.ofInput_apply] at htr
    have hγ := ham.step_unmarked htr
    dsimp only at hτ'
    rw [hτ', hτ, hγ, List.map_append, List.map_singleton, tableOfPrefix_append_singleton]

private lemma amToCompleteDFA_eval_spec {M : OneLimitedAutomaton Q α (MarkedSym α)}
    (ham : M.IsAlwaysMarking) (w : List α) :
    let τw := tableOfPrefix M (w.map MarkedSym.marked)
    let Sw : Set Q := { q | (q, τw) ∈ (oneLAToNFA M).evalFrom {(M.start, initTable M)} w }
    match (amToCompleteDFA M).eval w with
    | none => Sw = ∅
    | some (S, τ) => S.val = Sw ∧ τ = τw := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    simp only [DFA.eval_nil, amToCompleteDFA, List.map_nil, tableOfPrefix_nil, NFA.evalFrom_nil,
      Set.mem_singleton_iff, Prod.mk.injEq, and_true]
    ext q
    simp
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton]
    set τw := tableOfPrefix M (w.map MarkedSym.marked)
    set Sw : Set Q := { q | (q, τw) ∈ (oneLAToNFA M).evalFrom {(M.start, initTable M)} w }
    have hτwa : tableOfPrefix M ((w ++ [a]).map MarkedSym.marked) =
        nextTable M τw (.sym (.marked a)) := by
      rw [List.map_append, List.map_singleton, tableOfPrefix_append_singleton]
    have hSwa :
        { q' | (q', nextTable M τw (.sym (.marked a))) ∈
          (oneLAToNFA M).evalFrom {(M.start, initTable M)} (w ++ [a]) } =
        { q' | ∃ q ∈ Sw,
          (q', nextTable M τw (.sym (.marked a))) ∈ (oneLAToNFA M).step (q, τw) a } := by
      ext q'
      simp only [Set.mem_ofPred_eq]
      rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
      constructor
      · rintro ⟨⟨q, τ⟩, hmem, hstep⟩
        have hτeq := am_oneLAToNFA_table_det ham w q τ hmem
        subst hτeq
        exact ⟨q, hmem, hstep⟩
      · rintro ⟨q, hq, hstep⟩
        exact ⟨(q, τw), hq, hstep⟩
    cases hev : (amToCompleteDFA M).eval w with
    | none =>
      rw [hev] at ih
      have hSw : Sw = ∅ := ih
      simp only [amToCompleteDFA, hτwa, hSwa, hSw]
      ext q'
      simp
    | some pair =>
      rcases pair with ⟨S, τ⟩
      rw [hev] at ih
      rcases ih with ⟨hS, hτ⟩
      subst hτ
      dsimp only [amToCompleteDFA]
      rw [hS]
      cases hdec : Classical.dec
          ({ q' | ∃ q ∈ Sw,
            (q', nextTable M τw (.sym (.marked a))) ∈ (oneLAToNFA M).step (q, τw) a }).Nonempty with
      | isTrue hne =>
        dsimp only
        rw [hτwa, hSwa]
        exact ⟨rfl, rfl⟩
      | isFalse hne =>
        dsimp only
        rw [hτwa, hSwa]
        exact Set.not_nonempty_iff_eq_empty.mp hne

/-- `amToCompleteDFA M` accepts the exact language of an always-marking `1-LA` `M`. -/
theorem accepts_amToCompleteDFA {M : OneLimitedAutomaton Q α (MarkedSym α)}
    (ham : M.IsAlwaysMarking) :
    (amToCompleteDFA M).accepts = M.language := by
  rw [← accepts_oneLAToNFA M]
  ext w
  rw [DFA.mem_accepts, NFA.mem_accepts]
  change (amToCompleteDFA M).eval w ∈ (amToCompleteDFA M).accept ↔
    ∃ qt ∈ (oneLAToNFA M).accept, qt ∈ (oneLAToNFA M).evalFrom {(M.start, initTable M)} w
  have hspec := amToCompleteDFA_eval_spec ham w
  dsimp only at hspec
  cases hev : (amToCompleteDFA M).eval w with
  | none =>
    rw [hev] at hspec
    simp only [amToCompleteDFA, Set.mem_ofPred_eq, reduceCtorEq, false_and, exists_false,
      false_iff]
    rintro ⟨⟨q, τ⟩, _, hmem⟩
    have hτ := am_oneLAToNFA_table_det ham w q τ hmem
    subst hτ
    have hq : q ∈ { q | (q, tableOfPrefix M (w.map MarkedSym.marked)) ∈
        (oneLAToNFA M).evalFrom {(M.start, initTable M)} w } := hmem
    rw [hspec] at hq
    exact hq
  | some pair =>
    rcases pair with ⟨S, τ⟩
    rw [hev] at hspec
    rcases hspec with ⟨hS, hτ⟩
    simp only [amToCompleteDFA, Set.mem_ofPred_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨S', τ', ⟨rfl, rfl⟩, q, hq, q', hacc, hrend⟩
      rw [hS] at hq
      exact ⟨(q, τ), ⟨q', hacc, hrend⟩, by rw [hτ]; exact hq⟩
    · rintro ⟨⟨q, τ'⟩, ⟨q', hacc, hrend⟩, hmem⟩
      have hτ' := am_oneLAToNFA_table_det ham w q τ' hmem
      refine ⟨S, τ, ⟨rfl, rfl⟩, q, ?_, q', hacc, ?_⟩
      · rw [hS]; rw [hτ'] at hmem; exact hmem
      · rw [hτ, ← hτ']; exact hrend

/-- **Theorem 6 (`th:upperNonDetAM`, `main.tex:1011-1015`)**: Each `n`-state always-marking `1-LA`
can be simulated by a `1NFA` with `n · 2^{n^2}` states and by a complete `1DFA` with
`(2^n - 1) · 2^{n^2} + 1` states. -/
theorem am_to_nfa_and_complete_dfa_bound.{u, v} {Q : Type u} {α : Type v} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (ham : M.IsAlwaysMarking) :
    (∃ (S₁ : Type u) (_ : Fintype S₁) (N : NFA α S₁),
      N.accepts = M.language ∧
      Fintype.card S₁ = Fintype.card Q * 2 ^ (Fintype.card Q ^ 2)) ∧
    (∃ (S₂ : Type u) (_ : Fintype S₂) (D : DFA α S₂),
      D.accepts = M.language ∧
      Fintype.card S₂ = (2 ^ Fintype.card Q - 1) * 2 ^ (Fintype.card Q ^ 2) + 1) := by
  classical
  refine ⟨oneLA_to_nfa_bound M, ?_⟩
  refine ⟨Option ({ S : Set Q // S.Nonempty } × Set (Q × Q)), inferInstance,
    amToCompleteDFA M, accepts_amToCompleteDFA ham, ?_⟩
  have hne_card : Fintype.card { S : Set Q // S.Nonempty } = 2 ^ Fintype.card Q - 1 := by
    have hsplit := Fintype.card_subtype_compl (fun S : Set Q => S.Nonempty)
    have hempty_card : Fintype.card { S : Set Q // ¬ S.Nonempty } = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨∅, Set.not_nonempty_empty⟩, ?_⟩
      rintro ⟨S, hS⟩
      ext
      simp [Set.not_nonempty_iff_eq_empty.mp hS]
    rw [Fintype.card_set] at hsplit
    omega
  rw [Fintype.card_option, Fintype.card_prod, hne_card, Fintype.card_set, Fintype.card_prod, ← sq]

end AlwaysMarkingUpper

end Papers.arxiv_2309_02763
