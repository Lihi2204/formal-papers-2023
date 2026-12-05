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
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2309_02763.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Shepherdson Conversions for Two-Way Nondeterministic Finite Automata

This module proves the left-to-right and right-to-left Shepherdson `2NFA → 1DFA` conversions with
`2^{k + k^2}` states used in Theorem 2 (`th:WitnesslowerBounds`, `main.tex:668-676`) of
`arXiv:2309.02763`.

## Main definitions and results

- `shepherdsonDFA`, `accepts_shepherdsonDFA`, `twoWayNFA_to_dfa_bound`: left-to-right `1DFA`
  equivalent to a `k`-state `2NFA` with `2^{k + k^2}` states.
- `shepherdsonRevDFA`, `accepts_shepherdsonRevDFA`, `twoWayNFA_reverse_to_dfa_bound`:
  right-to-left `1DFA` accepting `(M.language).reverse` with `2^{k + k^2}` states.
-/

public section

namespace Papers.arxiv_2309_02763

/-! ### Left-to-Right Shepherdson `2NFA → 1DFA` Conversion (`2^{k + k^2}` States) -/

section Shepherdson

variable {Q α : Type*}

/-- Left-to-right Shepherdson transition-table update across a symbol `s : TapeSym α`. -/
private def shepLRNext (M : TwoWayNFA Q α) (τ : Set (Q × Q)) (s : TapeSym α) : Set (Q × Q) :=
  let loop : Q → Q → Prop := fun q₁ q₂ =>
    ∃ p₁, (p₁, Dir.left) ∈ M.step q₁ s ∧ (p₁, q₂) ∈ τ
  { pq | ∃ r, Relation.ReflTransGen loop pq.1 r ∧ (pq.2, Dir.right) ∈ M.step r s }

/-- Initial left-to-right Shepherdson state `(R_ε, τ_ε)` on the empty prefix. -/
private def shepLRInit (M : TwoWayNFA Q α) : Set Q × Set (Q × Q) :=
  ({M.start}, { pq | (pq.2, Dir.right) ∈ M.step pq.1 .lend })

/-- Left-to-right Shepherdson `1DFA` equivalent to `M : TwoWayNFA Q α`, with state space
`Set Q × Set (Q × Q)` of size `2^{k + k^2}`. -/
def shepherdsonDFA (M : TwoWayNFA Q α) : DFA α (Set Q × Set (Q × Q)) where
  step st a :=
    let τ' := shepLRNext M st.2 (.sym a)
    ({ q | ∃ p ∈ st.1, (p, q) ∈ τ' }, τ')
  start := shepLRInit M
  accept :=
    { st | ∃ p ∈ st.1, ∃ q ∈ M.accept, (p, q) ∈ shepLRNext M st.2 .rend }

/-- Restricted step relation of `M` on `w` staying inside positions `≤ k`. -/
private def StepLe (M : TwoWayNFA Q α) (w : List α) (k : ℕ)
    (c c' : TwoWayNFA.Cfg Q w) : Prop :=
  M.Step w c c' ∧ c.pos.val ≤ k ∧ c'.pos.val ≤ k

/-- `M` starts at `(p, k)` and stays in positions `≤ k` until stepping right to `(q, k + 1)`. -/
private def ExitsRight (M : TwoWayNFA Q α) (w : List α) (k : ℕ) (hk : k ≤ w.length + 1)
    (p q : Q) : Prop :=
  ∃ r, Relation.ReflTransGen (StepLe M w k) ⟨p, ⟨k, by omega⟩⟩ ⟨r, ⟨k, by omega⟩⟩ ∧
    M.Step w ⟨r, ⟨k, by omega⟩⟩ ⟨q, ⟨k + 1, by omega⟩⟩

/-- `M` reaches `(q, k + 1)` from `initCfg w` with all strictly earlier configurations at
positions `≤ k`. -/
private def EntersRight (M : TwoWayNFA Q α) (w : List α) (k : ℕ) (hk : k ≤ w.length + 1)
    (q : Q) : Prop :=
  if k = 0 then
    q = M.start
  else
    ∃ c, Relation.ReflTransGen (StepLe M w k) (M.initCfg w) c ∧
      c.pos.val = k ∧ M.Step w c ⟨q, ⟨k + 1, by omega⟩⟩

private lemma twoWayNFA_step_pos_diff (M : TwoWayNFA Q α) (w : List α)
    {c c' : TwoWayNFA.Cfg Q w} (h : M.Step w c c') :
    c'.pos.val = c.pos.val + 1 ∨ (1 ≤ c.pos.val ∧ c'.pos.val + 1 = c.pos.val) := by
  by_cases h0 : c.pos.val = 0
  · rw [TwoWayNFA.step_lend_iff M h0] at h; left; omega
  · by_cases h1 : c.pos.val ≤ w.length
    · rw [TwoWayNFA.step_cell_iff M (by omega) h1] at h
      rcases h with ⟨d, _, hp⟩
      cases d
      · right; simp at hp; omega
      · left; simp at hp; omega
    · by_cases h2 : c.pos.val = w.length + 1
      · rw [TwoWayNFA.step_rend_iff M h2] at h
        rcases h with ⟨d, _, hp⟩
        cases d
        · right; simp at hp; omega
        · left; simp at hp; omega
      · exact False.elim (TwoWayNFA.not_step_halted M (by omega) h)

/-- Multi-step path of length `m` in a relation `R`. -/
private inductive NStep {β : Type*} (R : β → β → Prop) : ℕ → β → β → Prop
  | zero (x : β) : NStep R 0 x x
  | succ {m : ℕ} {x y z : β} : R x y → NStep R m y z → NStep R (m + 1) x z

private lemma reflTransGen_iff_exists_nStep {β : Type*} {R : β → β → Prop} {x y : β} :
    Relation.ReflTransGen R x y ↔ ∃ m, NStep R m x y := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, NStep.zero _⟩
    | head hxy _ ih =>
      rcases ih with ⟨m, hm⟩
      exact ⟨m + 1, NStep.succ hxy hm⟩
  · rintro ⟨m, hm⟩
    induction hm with
    | zero => exact Relation.ReflTransGen.refl
    | succ hxy _ ih => exact Relation.ReflTransGen.head hxy ih

private lemma nStep_trans {β : Type*} {R : β → β → Prop} {m₁ m₂ : ℕ} {x y z : β}
    (h₁ : NStep R m₁ x y) (h₂ : NStep R m₂ y z) : NStep R (m₁ + m₂) x z := by
  induction h₁ with
  | zero => simpa using h₂
  | succ hstep _ ih =>
    rw [Nat.succ_add]
    exact NStep.succ hstep (ih h₂)

/-- First hitting time of a predicate along an `NStep` path. -/
private lemma nStep_first_hit {β : Type*} {R : β → β → Prop} (P : β → Prop)
    {m : ℕ} {x z : β} (h : NStep R m x z) (hz : P z) :
    ∃ (m₁ m₂ : ℕ) (y : β), m₁ + m₂ = m ∧ P y ∧
      NStep (fun a b => R a b ∧ ¬ P a) m₁ x y ∧ NStep R m₂ y z := by
  classical
  induction h with
  | zero x =>
    exact ⟨0, 0, x, rfl, hz, NStep.zero x, NStep.zero x⟩
  | @succ m x y z hxy hrest ih =>
    by_cases hx : P x
    · exact ⟨0, m + 1, x, by omega, hx, NStep.zero x, NStep.succ hxy hrest⟩
    · rcases ih hz with ⟨m₁, m₂, w, hsum, hw, hpre, hpost⟩
      exact ⟨m₁ + 1, m₂, w, by omega, hw, NStep.succ ⟨hxy, hx⟩ hpre, hpost⟩

private lemma rtg_mono {β : Type*} {R₁ R₂ : β → β → Prop}
    (himp : ∀ a b, R₁ a b → R₂ a b) {x y : β} (h : Relation.ReflTransGen R₁ x y) :
    Relation.ReflTransGen R₂ x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (himp _ _ hs)

private lemma nStep_mono {β : Type*} {R₁ R₂ : β → β → Prop}
    (himp : ∀ a b, R₁ a b → R₂ a b) {m : ℕ} {x y : β} (h : NStep R₁ m x y) :
    NStep R₂ m x y := by
  induction h with
  | zero => exact NStep.zero _
  | succ hs _ ih => exact NStep.succ (himp _ _ hs) ih

private lemma exitsRight_zero (M : TwoWayNFA Q α) (w : List α) (p q : Q) :
    ExitsRight M w 0 (by omega) p q ↔ (q, Dir.right) ∈ M.step p .lend := by
  constructor
  · rintro ⟨r, hrt, hstep⟩
    have hr : r = p := by
      cases hrt using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hle _ =>
        rcases hle with ⟨hs, -, hp'⟩
        rw [TwoWayNFA.step_lend_iff M (by simp)] at hs
        omega
    subst hr
    rw [TwoWayNFA.step_lend_iff M (by simp)] at hstep
    exact hstep.1
  · intro htr
    refine ⟨p, Relation.ReflTransGen.refl, ?_⟩
    rw [TwoWayNFA.step_lend_iff M (by simp)]
    exact ⟨htr, rfl⟩

private lemma stepLe_succ_return_iff (M : TwoWayNFA Q α) (w : List α)
    (k : ℕ) (hk : k + 1 ≤ w.length + 1) (p r : Q) :
    Relation.ReflTransGen (StepLe M w (k + 1)) ⟨p, ⟨k + 1, by omega⟩⟩ ⟨r, ⟨k + 1, by omega⟩⟩ ↔
    Relation.ReflTransGen
      (fun q₁ q₂ => ∃ p₁,
        (M.Step w ⟨q₁, ⟨k + 1, by omega⟩⟩ ⟨p₁, ⟨k, by omega⟩⟩) ∧
        ExitsRight M w k (by omega) p₁ q₂) p r := by
  constructor
  · intro hrt
    rw [reflTransGen_iff_exists_nStep] at hrt
    rcases hrt with ⟨m, hm⟩
    revert p
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro p hm
      cases hm with
      | zero => exact Relation.ReflTransGen.refl
      | @succ m' _ c₁ _ hle hrest =>
        rcases hle with ⟨hstep, _, hc₁_le⟩
        have hc₁_pos : c₁.pos.val = k := by
          rcases twoWayNFA_step_pos_diff M w hstep with hup | hdn
          · simp at hup; omega
          · simp at hdn; omega
        have hc₁_eq : c₁ = ⟨c₁.state, ⟨k, by omega⟩⟩ := by
          ext
          · rfl
          · exact hc₁_pos
        rw [hc₁_eq] at hstep hrest
        rcases nStep_first_hit (fun c : TwoWayNFA.Cfg Q w => c.pos.val = k + 1) hrest rfl with
          ⟨m₁, m₂, c₂, hsum, hc₂_pos, hpre, hpost⟩
        have hc₂_eq : c₂ = ⟨c₂.state, ⟨k + 1, by omega⟩⟩ := by
          ext
          · rfl
          · exact hc₂_pos
        rw [hc₂_eq] at hpre hpost
        have hexit : ExitsRight M w k (by omega) c₁.state c₂.state := by
          have hrt_pre : Relation.ReflTransGen
              (fun a b => StepLe M w (k + 1) a b ∧ a.pos.val ≠ k + 1)
              ⟨c₁.state, ⟨k, by omega⟩⟩ ⟨c₂.state, ⟨k + 1, by omega⟩⟩ :=
            reflTransGen_iff_exists_nStep.mpr ⟨m₁, hpre⟩
          rcases Relation.ReflTransGen.cases_tail hrt_pre with heq | ⟨c_last, hpre', hlast⟩
          · have hp := congrArg (fun c => c.pos.val) heq
            simp at hp
          · have hlast_pos : c_last.pos.val = k := by
              rcases twoWayNFA_step_pos_diff M w hlast.1.1 with hup | hdn
              · simp at hup; omega
              · have := hlast.1.2.1; have := hlast.2; simp at hdn; omega
            have hcl_eq : c_last = ⟨c_last.state, ⟨k, by omega⟩⟩ := by
              ext
              · rfl
              · exact hlast_pos
            rw [hcl_eq] at hpre' hlast
            refine ⟨c_last.state, ?_, hlast.1.1⟩
            have hmono : ∀ a b, Relation.ReflTransGen
                (fun u v => StepLe M w (k + 1) u v ∧ u.pos.val ≠ k + 1) a b →
                b.pos.val ≤ k → Relation.ReflTransGen (StepLe M w k) a b := by
              intro a b hab hb
              induction hab using Relation.ReflTransGen.head_induction_on with
              | refl => exact Relation.ReflTransGen.refl
              | @head u v hstep_uv hrest_uv ih_uv =>
                have hu_le : u.pos.val ≤ k := by
                  have := hstep_uv.1.2.1; have := hstep_uv.2; omega
                have hv_le : v.pos.val ≤ k := by
                  cases hrest_uv using Relation.ReflTransGen.head_induction_on with
                  | refl => exact hb
                  | head hvw _ =>
                    have := hvw.1.2.1; have := hvw.2; omega
                exact Relation.ReflTransGen.head ⟨hstep_uv.1.1, hu_le, hv_le⟩ ih_uv
            exact hmono _ _ hpre' (by simp)
        have hlt : m₂ < m' + 1 := by omega
        exact Relation.ReflTransGen.head ⟨c₁.state, hstep, hexit⟩ (ih m₂ hlt c₂.state hpost)
  · intro hrt
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hstep _ ih =>
      rcases hstep with ⟨p₁, hleft, r₁, hstay, hright⟩
      have h1 : StepLe M w (k + 1) ⟨_, ⟨k + 1, by omega⟩⟩ ⟨p₁, ⟨k, by omega⟩⟩ :=
        ⟨hleft, by simp, by simp⟩
      have h2 : Relation.ReflTransGen (StepLe M w (k + 1))
          ⟨p₁, ⟨k, by omega⟩⟩ ⟨r₁, ⟨k, by omega⟩⟩ :=
        rtg_mono (fun _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩) hstay
      have h3 : StepLe M w (k + 1) ⟨r₁, ⟨k, by omega⟩⟩ ⟨_, ⟨k + 1, by omega⟩⟩ :=
        ⟨hright, by simp, by simp⟩
      exact Relation.ReflTransGen.head h1 (h2.trans (Relation.ReflTransGen.head h3 ih))

private lemma exitsRight_succ_cell (M : TwoWayNFA Q α) (w : List α)
    (k : ℕ) (hk : k < w.length) (p q : Q) :
    ExitsRight M w (k + 1) (by omega) p q ↔
    (p, q) ∈ shepLRNext M { uv | ExitsRight M w k (by omega) uv.1 uv.2 } (.sym w[k]) := by
  unfold ExitsRight shepLRNext
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hrt, hstep⟩
    rw [stepLe_succ_return_iff M w k (by omega)] at hrt
    rw [TwoWayNFA.step_cell_iff M (by simp) (by simp; omega)] at hstep
    rcases hstep with ⟨d, htr, hp⟩
    have hd : d = Dir.right := by
      cases d
      · simp at hp; omega
      · rfl
    subst hd
    refine ⟨r, ?_, by simpa using htr⟩
    refine rtg_mono ?_ hrt
    rintro q₁ q₂ ⟨p₁, hleft, hex⟩
    rw [TwoWayNFA.step_cell_iff M (by simp) (by simp; omega)] at hleft
    rcases hleft with ⟨d', htr', hp'⟩
    have hd' : d' = Dir.left := by
      cases d'
      · rfl
      · simp at hp'; omega
    subst hd'
    exact ⟨p₁, by simpa using htr', hex⟩
  · rintro ⟨r, hrt, htr⟩
    refine ⟨r, ?_, ?_⟩
    · rw [stepLe_succ_return_iff M w k (by omega)]
      refine rtg_mono ?_ hrt
      rintro q₁ q₂ ⟨p₁, htr', hex⟩
      refine ⟨p₁, ?_, hex⟩
      rw [TwoWayNFA.step_cell_iff M (by simp) (by simp; omega)]
      exact ⟨Dir.left, by simpa using htr', by simp⟩
    · rw [TwoWayNFA.step_cell_iff M (by simp) (by simp; omega)]
      exact ⟨Dir.right, by simpa using htr, by simp⟩

private lemma exitsRight_rend (M : TwoWayNFA Q α) (w : List α) (p q : Q) :
    ExitsRight M w (w.length + 1) le_rfl p q ↔
    (p, q) ∈ shepLRNext M { uv | ExitsRight M w w.length (by omega) uv.1 uv.2 } .rend := by
  unfold ExitsRight shepLRNext
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hrt, hstep⟩
    rw [stepLe_succ_return_iff M w w.length le_rfl] at hrt
    rw [TwoWayNFA.step_rend_iff M (by simp)] at hstep
    rcases hstep with ⟨d, htr, hp⟩
    have hd : d = Dir.right := by
      cases d
      · simp at hp; omega
      · rfl
    subst hd
    refine ⟨r, ?_, htr⟩
    refine rtg_mono ?_ hrt
    rintro q₁ q₂ ⟨p₁, hleft, hex⟩
    rw [TwoWayNFA.step_rend_iff M (by simp)] at hleft
    rcases hleft with ⟨d', htr', hp'⟩
    have hd' : d' = Dir.left := by
      cases d'
      · rfl
      · simp at hp'; omega
    subst hd'
    exact ⟨p₁, htr', hex⟩
  · rintro ⟨r, hrt, htr⟩
    refine ⟨r, ?_, ?_⟩
    · rw [stepLe_succ_return_iff M w w.length le_rfl]
      refine rtg_mono ?_ hrt
      rintro q₁ q₂ ⟨p₁, htr', hex⟩
      refine ⟨p₁, ?_, hex⟩
      rw [TwoWayNFA.step_rend_iff M (by simp)]
      exact ⟨Dir.left, htr', by simp⟩
    · rw [TwoWayNFA.step_rend_iff M (by simp)]
      exact ⟨Dir.right, htr, by simp⟩

private lemma entersRight_succ_iff (M : TwoWayNFA Q α) (w : List α)
    (k : ℕ) (hk : k + 1 ≤ w.length + 1) (q : Q) :
    EntersRight M w (k + 1) hk q ↔
    ∃ p, EntersRight M w k (by omega) p ∧ ExitsRight M w (k + 1) hk p q := by
  unfold EntersRight
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
  constructor
  · rintro ⟨c, hrt, hcpos, hstep⟩
    have hc_eq : c = ⟨c.state, ⟨k + 1, by omega⟩⟩ := by
      ext
      · rfl
      · exact hcpos
    rw [hc_eq] at hrt hstep
    by_cases hk0 : k = 0
    · subst hk0
      simp only [ite_true]
      rw [TwoWayNFA.initCfg_eq] at hrt
      exact ⟨M.start, rfl, c.state, hrt, hstep⟩
    · simp only [hk0, ite_false]
      rw [reflTransGen_iff_exists_nStep] at hrt
      rcases hrt with ⟨m, hm⟩
      rcases nStep_first_hit (fun x : TwoWayNFA.Cfg Q w => x.pos.val = k + 1) hm rfl with
        ⟨m₁, m₂, c₁, _, hc₁_pos, hpre, hpost⟩
      have hc₁_eq : c₁ = ⟨c₁.state, ⟨k + 1, by omega⟩⟩ := by
        ext
        · rfl
        · exact hc₁_pos
      rw [hc₁_eq] at hpre hpost
      have hrt_pre : Relation.ReflTransGen
          (fun a b => StepLe M w (k + 1) a b ∧ a.pos.val ≠ k + 1)
          (M.initCfg w) ⟨c₁.state, ⟨k + 1, by omega⟩⟩ :=
        reflTransGen_iff_exists_nStep.mpr ⟨m₁, hpre⟩
      rcases Relation.ReflTransGen.cases_tail hrt_pre with heq | ⟨c_prev, hpre', hlast⟩
      · have hp := congrArg (fun x => x.pos.val) heq
        simp only [TwoWayNFA.initCfg_pos] at hp
        omega
      · have hprev_pos : c_prev.pos.val = k := by
          rcases twoWayNFA_step_pos_diff M w hlast.1.1 with hup | hdn
          · simp at hup; omega
          · have := hlast.1.2.1; have := hlast.2; simp at hdn; omega
        have hmono : ∀ a b, Relation.ReflTransGen
            (fun u v => StepLe M w (k + 1) u v ∧ u.pos.val ≠ k + 1) a b →
            b.pos.val ≤ k → Relation.ReflTransGen (StepLe M w k) a b := by
          intro a b hab hb
          induction hab using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | @head u v hstep_uv hrest_uv ih_uv =>
            have hu_le : u.pos.val ≤ k := by
              have := hstep_uv.1.2.1; have := hstep_uv.2; omega
            have hv_le : v.pos.val ≤ k := by
              cases hrest_uv using Relation.ReflTransGen.head_induction_on with
              | refl => exact hb
              | head hvw _ =>
                have := hvw.1.2.1; have := hvw.2; omega
            exact Relation.ReflTransGen.head ⟨hstep_uv.1.1, hu_le, hv_le⟩ ih_uv
        refine ⟨c₁.state, ⟨c_prev, hmono _ _ hpre' (by omega), hprev_pos, hlast.1.1⟩,
          c.state, reflTransGen_iff_exists_nStep.mpr ⟨m₂, hpost⟩, hstep⟩
  · rintro ⟨p, hp, r, hstay, hstep⟩
    by_cases hk0 : k = 0
    · subst hk0
      simp only [ite_true] at hp
      subst hp
      rw [← TwoWayNFA.initCfg_eq] at hstay
      exact ⟨⟨r, ⟨1, by omega⟩⟩, hstay, rfl, hstep⟩
    · simp only [hk0, ite_false] at hp
      rcases hp with ⟨c_prev, hpre, hcprev_pos, hcross⟩
      have h1 : Relation.ReflTransGen (StepLe M w (k + 1)) (M.initCfg w) c_prev :=
        rtg_mono (fun _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩) hpre
      have h2 : StepLe M w (k + 1) c_prev ⟨p, ⟨k + 1, by omega⟩⟩ :=
        ⟨hcross, by omega, by simp⟩
      exact ⟨⟨r, ⟨k + 1, by omega⟩⟩, (h1.tail h2).trans hstay, rfl, hstep⟩

private lemma shepherdsonDFA_eval_take (M : TwoWayNFA Q α) (w : List α) :
    ∀ k (hk : k ≤ w.length),
      (shepherdsonDFA M).eval (w.take k) =
        ({ q | EntersRight M w k (by omega) q },
         { pq | ExitsRight M w k (by omega) pq.1 pq.2 }) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [List.take_zero, DFA.eval_nil, shepherdsonDFA, shepLRInit]
    ext q
    · simp [EntersRight]
    · simp only [Set.mem_ofPred_eq, exitsRight_zero]
  | succ k ih =>
    intro hk
    have htake : w.take (k + 1) = w.take k ++ [w[k]] := List.take_succ_eq_append_getElem (by omega)
    rw [htake, DFA.eval_append_singleton, ih (by omega)]
    change ({ q | ∃ p ∈ { q | EntersRight M w k (by omega) q },
        (p, q) ∈ shepLRNext M { pq | ExitsRight M w k (by omega) pq.1 pq.2 } (.sym w[k]) },
      shepLRNext M { pq | ExitsRight M w k (by omega) pq.1 pq.2 } (.sym w[k])) = _
    have hτ : shepLRNext M { pq | ExitsRight M w k (by omega) pq.1 pq.2 } (.sym w[k]) =
        { pq | ExitsRight M w (k + 1) (by omega) pq.1 pq.2 } := by
      ext ⟨p, q⟩
      exact (exitsRight_succ_cell M w k (by omega) p q).symm
    rw [hτ]
    congr 1
    ext q
    exact (entersRight_succ_iff M w k (by omega) q).symm

/-- Left-to-right Shepherdson's `1DFA` accepts the exact language of `M : TwoWayNFA Q α`. -/
theorem accepts_shepherdsonDFA (M : TwoWayNFA Q α) :
    (shepherdsonDFA M).accepts = M.language := by
  ext w
  rw [DFA.mem_accepts, TwoWayNFA.mem_language_iff, TwoWayNFA.accepts_iff]
  have hev := shepherdsonDFA_eval_take M w w.length le_rfl
  rw [List.take_length] at hev
  rw [hev]
  change (∃ p ∈ { q | EntersRight M w w.length (by omega) q },
      ∃ q ∈ M.accept, (p, q) ∈ shepLRNext M
        { pq | ExitsRight M w w.length (by omega) pq.1 pq.2 } .rend) ↔ _
  have hiff : ∀ q, EntersRight M w (w.length + 1) le_rfl q ↔
      ∃ p, EntersRight M w w.length (by omega) p ∧
        (p, q) ∈ shepLRNext M { pq | ExitsRight M w w.length (by omega) pq.1 pq.2 } .rend := by
    intro q
    rw [entersRight_succ_iff M w w.length le_rfl q]
    constructor
    · rintro ⟨p, hp, hex⟩
      exact ⟨p, hp, (exitsRight_rend M w p q).mp hex⟩
    · rintro ⟨p, hp, hex⟩
      exact ⟨p, hp, (exitsRight_rend M w p q).mpr hex⟩
  constructor
  · rintro ⟨p, hp, q, hacc, hex⟩
    have hent := (hiff q).mpr ⟨p, hp, hex⟩
    unfold EntersRight at hent
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] at hent
    rcases hent with ⟨c, hrt, _, hstep⟩
    have h1 : Relation.ReflTransGen (M.Step w) (M.initCfg w) c :=
      rtg_mono (fun _ _ h => h.1) hrt
    exact ⟨⟨q, ⟨w.length + 2, by omega⟩⟩, (TwoWayNFA.reachable_iff M w _).mpr (h1.tail hstep),
      (TwoWayNFA.isAcceptingCfg_iff M _).mpr ⟨rfl, hacc⟩⟩
  · rintro ⟨c, hreach, hacc_cfg⟩
    rw [TwoWayNFA.reachable_iff] at hreach
    rw [TwoWayNFA.isAcceptingCfg_iff] at hacc_cfg
    rcases hacc_cfg with ⟨hcpos, hacc⟩
    have hc_eq : c = ⟨c.state, ⟨w.length + 2, by omega⟩⟩ := by
      ext
      · rfl
      · exact hcpos
    rw [hc_eq] at hreach
    rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨c_prev, hpre, hstep⟩
    · have hp := congrArg (fun x => x.pos.val) heq
      simp only [TwoWayNFA.initCfg_pos] at hp
      omega
    · have hprev_pos : c_prev.pos.val = w.length + 1 := by
        rcases twoWayNFA_step_pos_diff M w hstep with hup | hdn
        · simp at hup; omega
        · simp at hdn; omega
      have hpre_le : Relation.ReflTransGen (StepLe M w (w.length + 1)) (M.initCfg w) c_prev := by
        have hmono : ∀ a b, Relation.ReflTransGen (M.Step w) a b →
            b.pos.val ≤ w.length + 1 →
            Relation.ReflTransGen (StepLe M w (w.length + 1)) a b := by
          intro a b hab hb
          induction hab using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | @head u v huv hrest ih =>
            have hu : u.pos.val ≤ w.length + 1 := by
              by_contra hgt
              have hu2 : u.pos.val = w.length + 2 := by omega
              exact TwoWayNFA.not_step_halted M hu2 huv
            have hv : v.pos.val ≤ w.length + 1 := by
              cases hrest using Relation.ReflTransGen.head_induction_on with
              | refl => exact hb
              | head hvw _ =>
                by_contra hgt
                have hv2 : v.pos.val = w.length + 2 := by omega
                exact TwoWayNFA.not_step_halted M hv2 hvw
            exact Relation.ReflTransGen.head ⟨huv, hu, hv⟩ ih
        exact hmono _ _ hpre (by omega)
      have hent : EntersRight M w (w.length + 1) le_rfl c.state := by
        unfold EntersRight
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
        exact ⟨c_prev, hpre_le, hprev_pos, hstep⟩
      rcases (hiff c.state).mp hent with ⟨p, hp, hex⟩
      exact ⟨p, hp, c.state, hacc, hex⟩

/-- Every `k`-state `2NFA` has an equivalent complete `1DFA` with `2^{k + k^2}` states
(Rabin–Scott 1959, Shepherdson 1959, `main.tex:668`). -/
theorem twoWayNFA_to_dfa_bound.{u, v} {Q : Type u} {α : Type v} [Fintype Q] (M : TwoWayNFA Q α) :
    ∃ (S : Type u) (_ : Fintype S) (D : DFA α S),
      D.accepts = M.language ∧
      Fintype.card S = 2 ^ (Fintype.card Q + Fintype.card Q ^ 2) := by
  classical
  refine ⟨Set Q × Set (Q × Q), inferInstance, shepherdsonDFA M, accepts_shepherdsonDFA M, ?_⟩
  rw [Fintype.card_prod, Fintype.card_set, Fintype.card_set, Fintype.card_prod, ← sq, ← pow_add]

/-! ### Right-to-Left Shepherdson Conversion for Language Reversal (`2^{k + k^2}` States) -/

/-- Right-to-left Shepherdson update on prepending symbol `a` to a tape suffix. -/
private def shepRLStep (M : TwoWayNFA Q α) (st : Set Q × Set (Q × Q)) (a : α) :
    Set Q × Set (Q × Q) :=
  let loop : Q → Q → Prop := fun q₁ q₂ =>
    ∃ p₁, (p₁, Dir.right) ∈ M.step q₁ (.sym a) ∧ (p₁, q₂) ∈ st.2
  let A' : Set Q :=
    { p | ∃ r, Relation.ReflTransGen loop p r ∧
        ∃ p₁ ∈ st.1, (p₁, Dir.right) ∈ M.step r (.sym a) }
  let σ' : Set (Q × Q) :=
    { pq | ∃ r, Relation.ReflTransGen loop pq.1 r ∧ (pq.2, Dir.left) ∈ M.step r (.sym a) }
  (A', σ')

/-- Right-to-left Shepherdson `1DFA` accepting `(M.language).reverse`, with state space
`Set Q × Set (Q × Q)` of size `2^{k + k^2}` (zero extra states for reversal). -/
def shepherdsonRevDFA (M : TwoWayNFA Q α) : DFA α (Set Q × Set (Q × Q)) where
  step := shepRLStep M
  start :=
    ({ p | ∃ q ∈ M.accept, (q, Dir.right) ∈ M.step p .rend },
     { pq | (pq.2, Dir.left) ∈ M.step pq.1 .rend })
  accept :=
    { st |
      let bounce : Q → Q → Prop := fun q₁ q₂ =>
        ∃ s, (q₁, s) ∈ st.2 ∧ (q₂, Dir.right) ∈ M.step s .lend
      ∃ q ∈ st.1, Relation.ReflTransGen bounce M.start q }

/-- Restricted step relation of `M` on `w` staying inside positions `≥ k`. -/
private def StepGe (M : TwoWayNFA Q α) (w : List α) (k : ℕ)
    (c c' : TwoWayNFA.Cfg Q w) : Prop :=
  M.Step w c c' ∧ k ≤ c.pos.val ∧ k ≤ c'.pos.val

/-- `M` starts at `(p, k)` and stays in positions `≥ k` until stepping left to `(q, k - 1)`. -/
private def ExitsLeft (M : TwoWayNFA Q α) (w : List α) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ w.length + 1) (p q : Q) : Prop :=
  ∃ r, Relation.ReflTransGen (StepGe M w k) ⟨p, ⟨k, by omega⟩⟩ ⟨r, ⟨k, by omega⟩⟩ ∧
    M.Step w ⟨r, ⟨k, by omega⟩⟩ ⟨q, ⟨k - 1, by omega⟩⟩

/-- `M` starts at `(p, k)` and stays in positions `≥ k` until reaching an accepting configuration
past the right end-marker. -/
private def AcceptsGe (M : TwoWayNFA Q α) (w : List α) (k : ℕ)
    (_hk1 : 1 ≤ k) (hk2 : k ≤ w.length + 1) (p : Q) : Prop :=
  ∃ q ∈ M.accept,
    Relation.ReflTransGen (StepGe M w k) ⟨p, ⟨k, by omega⟩⟩ ⟨q, ⟨w.length + 2, by omega⟩⟩

private lemma exitsLeft_rend (M : TwoWayNFA Q α) (w : List α) (p q : Q) :
    ExitsLeft M w (w.length + 1) (by omega) le_rfl p q ↔
    (q, Dir.left) ∈ M.step p .rend := by
  constructor
  · rintro ⟨r, hrt, hstep⟩
    have hr : r = p := by
      rcases Relation.ReflTransGen.cases_head hrt with heq | ⟨c₁, hge, hrest⟩
      · exact (congrArg TwoWayNFA.Cfg.state heq).symm
      · rcases hge with ⟨hs, -, hp'⟩
        rw [TwoWayNFA.step_rend_iff M (by simp)] at hs
        rcases hs with ⟨d, _, hp⟩
        cases d
        · simp at hp; omega
        · simp at hp
          rcases Relation.ReflTransGen.cases_head hrest with heq2 | ⟨_, hnext, _⟩
          · have hp2 := congrArg (fun x => x.pos.val) heq2
            simp at hp2; omega
          · exact False.elim (TwoWayNFA.not_step_halted M (by omega) hnext.1)
    subst hr
    rw [TwoWayNFA.step_rend_iff M (by simp)] at hstep
    rcases hstep with ⟨d, htr, hp⟩
    have hd : d = Dir.left := by
      cases d
      · rfl
      · simp at hp; omega
    subst hd
    exact htr
  · intro htr
    refine ⟨p, Relation.ReflTransGen.refl, ?_⟩
    rw [TwoWayNFA.step_rend_iff M (by simp)]
    exact ⟨Dir.left, htr, by simp⟩

private lemma acceptsGe_rend (M : TwoWayNFA Q α) (w : List α) (p : Q) :
    AcceptsGe M w (w.length + 1) (by omega) le_rfl p ↔
    ∃ q ∈ M.accept, (q, Dir.right) ∈ M.step p .rend := by
  constructor
  · rintro ⟨q, hacc, hrt⟩
    rcases Relation.ReflTransGen.cases_head hrt with heq | ⟨c₁, hge, hrest⟩
    · have hp := congrArg (fun x => x.pos.val) heq
      simp at hp
    · rcases hge with ⟨hs, -, hp'⟩
      rw [TwoWayNFA.step_rend_iff M (by simp)] at hs
      rcases hs with ⟨d, htr, hp⟩
      cases d
      · simp at hp; omega
      · simp at hp
        rcases Relation.ReflTransGen.cases_head hrest with heq2 | ⟨_, hnext, _⟩
        · have hst := congrArg TwoWayNFA.Cfg.state heq2
          rw [hst] at htr
          exact ⟨q, hacc, htr⟩
        · exact False.elim (TwoWayNFA.not_step_halted M (by omega) hnext.1)
  · rintro ⟨q, hacc, htr⟩
    refine ⟨q, hacc, Relation.ReflTransGen.single ⟨?_, by simp, by simp⟩⟩
    rw [TwoWayNFA.step_rend_iff M (by simp)]
    exact ⟨Dir.right, htr, by simp⟩

private lemma stepGe_return_iff (M : TwoWayNFA Q α) (w : List α)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ w.length) (p r : Q) :
    Relation.ReflTransGen (StepGe M w k) ⟨p, ⟨k, by omega⟩⟩ ⟨r, ⟨k, by omega⟩⟩ ↔
    Relation.ReflTransGen
      (fun q₁ q₂ => ∃ p₁,
        (p₁, Dir.right) ∈ M.step q₁ (.sym w[k - 1]) ∧
        ExitsLeft M w (k + 1) (by omega) (by omega) p₁ q₂) p r := by
  constructor
  · intro hrt
    rw [reflTransGen_iff_exists_nStep] at hrt
    rcases hrt with ⟨m, hm⟩
    revert p
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro p hm
      cases hm with
      | zero => exact Relation.ReflTransGen.refl
      | @succ m' _ c₁ _ hge hrest =>
        rcases hge with ⟨hstep, _, hc₁_ge⟩
        have hc₁_pos : c₁.pos.val = k + 1 := by
          rcases twoWayNFA_step_pos_diff M w hstep with hup | hdn
          · simp at hup; omega
          · simp at hdn; omega
        have hc₁_eq : c₁ = ⟨c₁.state, ⟨k + 1, by omega⟩⟩ := by
          ext
          · rfl
          · exact hc₁_pos
        rw [hc₁_eq] at hstep hrest
        rw [TwoWayNFA.step_cell_iff M (by simp; omega) (by simp; omega)] at hstep
        rcases hstep with ⟨d, htr, hp⟩
        have hd : d = Dir.right := by
          cases d
          · simp at hp; omega
          · rfl
        subst hd
        rcases nStep_first_hit (fun c : TwoWayNFA.Cfg Q w => c.pos.val = k) hrest rfl with
          ⟨m₁, m₂, c₂, hsum, hc₂_pos, hpre, hpost⟩
        have hc₂_eq : c₂ = ⟨c₂.state, ⟨k, by omega⟩⟩ := by
          ext
          · rfl
          · exact hc₂_pos
        rw [hc₂_eq] at hpre hpost
        have hexit : ExitsLeft M w (k + 1) (by omega) (by omega) c₁.state c₂.state := by
          have hrt_pre : Relation.ReflTransGen
              (fun a b => StepGe M w k a b ∧ a.pos.val ≠ k)
              ⟨c₁.state, ⟨k + 1, by omega⟩⟩ ⟨c₂.state, ⟨k, by omega⟩⟩ :=
            reflTransGen_iff_exists_nStep.mpr ⟨m₁, hpre⟩
          rcases Relation.ReflTransGen.cases_tail hrt_pre with heq | ⟨c_last, hpre', hlast⟩
          · have hp' := congrArg (fun c => c.pos.val) heq
            simp at hp'
          · have hlast_pos : c_last.pos.val = k + 1 := by
              have hcl_ge := hlast.1.2.1
              have hcl_ne := hlast.2
              rcases twoWayNFA_step_pos_diff M w hlast.1.1 with hup | hdn
              · simp at hup; omega
              · simp at hdn; omega
            have hcl_eq : c_last = ⟨c_last.state, ⟨k + 1, by omega⟩⟩ := by
              ext
              · rfl
              · exact hlast_pos
            rw [hcl_eq] at hpre' hlast
            refine ⟨c_last.state, ?_, by simpa using hlast.1.1⟩
            have hmono : ∀ a b, Relation.ReflTransGen
                (fun u v => StepGe M w k u v ∧ u.pos.val ≠ k) a b →
                k + 1 ≤ b.pos.val → Relation.ReflTransGen (StepGe M w (k + 1)) a b := by
              intro a b hab hb
              induction hab using Relation.ReflTransGen.head_induction_on with
              | refl => exact Relation.ReflTransGen.refl
              | @head u v hstep_uv hrest_uv ih_uv =>
                have hu_ge : k + 1 ≤ u.pos.val := by
                  have := hstep_uv.1.2.1; have := hstep_uv.2; omega
                have hv_ge : k + 1 ≤ v.pos.val := by
                  cases hrest_uv using Relation.ReflTransGen.head_induction_on with
                  | refl => exact hb
                  | head hvw _ =>
                    have := hvw.1.2.1; have := hvw.2; omega
                exact Relation.ReflTransGen.head ⟨hstep_uv.1.1, hu_ge, hv_ge⟩ ih_uv
            exact hmono _ _ hpre' (by simp)
        have hlt : m₂ < m' + 1 := by omega
        exact Relation.ReflTransGen.head ⟨c₁.state, by simpa using htr, hexit⟩
          (ih m₂ hlt c₂.state hpost)
  · intro hrt
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head q₁ q₂ hstep _ ih =>
      rcases hstep with ⟨p₁, htr, r₁, hstay, hleft⟩
      have h1 : StepGe M w k ⟨q₁, ⟨k, by omega⟩⟩ ⟨p₁, ⟨k + 1, by omega⟩⟩ := by
        refine ⟨?_, by simp, by simp⟩
        rw [TwoWayNFA.step_cell_iff M (by simp; omega) (by simp; omega)]
        exact ⟨Dir.right, by simpa using htr, by simp⟩
      have h2 : Relation.ReflTransGen (StepGe M w k)
          ⟨p₁, ⟨k + 1, by omega⟩⟩ ⟨r₁, ⟨k + 1, by omega⟩⟩ :=
        rtg_mono (fun _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩) hstay
      have h3 : StepGe M w k ⟨r₁, ⟨k + 1, by omega⟩⟩ ⟨q₂, ⟨k, by omega⟩⟩ :=
        ⟨by simpa using hleft, by simp, by simp⟩
      exact Relation.ReflTransGen.head h1 (h2.trans (Relation.ReflTransGen.head h3 ih))

private lemma exitsLeft_step_cell (M : TwoWayNFA Q α) (w : List α)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ w.length) (p q : Q) :
    ExitsLeft M w k hk1 (by omega) p q ↔
    (p, q) ∈ (shepRLStep M
      ({ r | AcceptsGe M w (k + 1) (by omega) (by omega) r },
       { uv | ExitsLeft M w (k + 1) (by omega) (by omega) uv.1 uv.2 })
      w[k - 1]).2 := by
  unfold ExitsLeft shepRLStep
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hrt, hstep⟩
    rw [stepGe_return_iff M w k hk1 hk2] at hrt
    rw [TwoWayNFA.step_cell_iff M (by simp; omega) (by simp; omega)] at hstep
    rcases hstep with ⟨d, htr, hp⟩
    have hd : d = Dir.left := by
      cases d
      · rfl
      · simp at hp
    subst hd
    exact ⟨r, hrt, by simpa using htr⟩
  · rintro ⟨r, hrt, htr⟩
    refine ⟨r, (stepGe_return_iff M w k hk1 hk2 p r).mpr hrt, ?_⟩
    rw [TwoWayNFA.step_cell_iff M (by simp; omega) (by simp; omega)]
    exact ⟨Dir.left, by simpa using htr, by simp⟩

private lemma acceptsGe_step_cell (M : TwoWayNFA Q α) (w : List α)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ w.length) (p : Q) :
    AcceptsGe M w k hk1 (by omega) p ↔
    p ∈ (shepRLStep M
      ({ r | AcceptsGe M w (k + 1) (by omega) (by omega) r },
       { uv | ExitsLeft M w (k + 1) (by omega) (by omega) uv.1 uv.2 })
      w[k - 1]).1 := by
  unfold AcceptsGe shepRLStep
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hacc, hrt⟩
    rw [reflTransGen_iff_exists_nStep] at hrt
    rcases hrt with ⟨m, hm⟩
    have hsplit : ∀ (m : ℕ) (c : TwoWayNFA.Cfg Q w),
        NStep (StepGe M w k) m c ⟨q, ⟨w.length + 2, by omega⟩⟩ →
        c.pos.val = k →
        ∃ r p₁, Relation.ReflTransGen (StepGe M w k) c ⟨r, ⟨k, by omega⟩⟩ ∧
          M.Step w ⟨r, ⟨k, by omega⟩⟩ ⟨p₁, ⟨k + 1, by omega⟩⟩ ∧
          Relation.ReflTransGen (StepGe M w (k + 1))
            ⟨p₁, ⟨k + 1, by omega⟩⟩ ⟨q, ⟨w.length + 2, by omega⟩⟩ := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro c hpath hcpos
        cases hpath with
        | zero => simp at hcpos; omega
        | @succ m' _ c₁ _ hge hrest =>
          rcases hge with ⟨hstep, _, hc₁_ge⟩
          have hc₁_pos : c₁.pos.val = k + 1 := by
            rcases twoWayNFA_step_pos_diff M w hstep with hup | hdn
            · omega
            · omega
          have hc₁_eq : c₁ = ⟨c₁.state, ⟨k + 1, by omega⟩⟩ := by
            ext
            · rfl
            · exact hc₁_pos
          rw [hc₁_eq] at hstep hrest
          by_cases hrevisit : ∃ m₁ m₂ c₂, m₁ + m₂ = m' ∧ c₂.pos.val = k ∧
              NStep (StepGe M w k) m₁ ⟨c₁.state, ⟨k + 1, by omega⟩⟩ c₂ ∧
              NStep (StepGe M w k) m₂ c₂ ⟨q, ⟨w.length + 2, by omega⟩⟩
          · rcases hrevisit with ⟨m₁, m₂, c₂, hsum, hc₂_pos, hp₁, hp₂⟩
            rcases ih m₂ (by omega) c₂ hp₂ hc₂_pos with ⟨r, p₁, hmid, hcross, htail⟩
            have hstart : Relation.ReflTransGen (StepGe M w k) c c₂ :=
              Relation.ReflTransGen.head ⟨hstep, by omega, by simp⟩
                (reflTransGen_iff_exists_nStep.mpr ⟨m₁, hp₁⟩)
            exact ⟨r, p₁, hstart.trans hmid, hcross, htail⟩
          · have hc_eq : c = ⟨c.state, ⟨k, by omega⟩⟩ := by
              ext
              · rfl
              · exact hcpos
            have hstep' : M.Step w ⟨c.state, ⟨k, by omega⟩⟩ ⟨c₁.state, ⟨k + 1, by omega⟩⟩ := by
              simpa [← hc_eq] using hstep
            refine ⟨c.state, c₁.state, by rw [← hc_eq], hstep', ?_⟩
            have hge1 : ∀ (t : ℕ) (a : TwoWayNFA.Cfg Q w),
                NStep (StepGe M w k) t a ⟨q, ⟨w.length + 2, by omega⟩⟩ →
                (∀ t₁ t₂ b, t₁ + t₂ = t → NStep (StepGe M w k) t₁ a b →
                  NStep (StepGe M w k) t₂ b ⟨q, ⟨w.length + 2, by omega⟩⟩ → b.pos.val ≠ k) →
                Relation.ReflTransGen (StepGe M w (k + 1)) a ⟨q, ⟨w.length + 2, by omega⟩⟩ := by
              intro t
              induction t with
              | zero =>
                intro a ha _
                cases ha
                exact Relation.ReflTransGen.refl
              | succ t iht =>
                intro a ha hno
                cases ha with
                | @succ _ _ b _ hab hbt =>
                  have ha_ne : a.pos.val ≠ k :=
                    hno 0 (t + 1) a (Nat.zero_add _) (NStep.zero a) (NStep.succ hab hbt)
                  have hb_ne : b.pos.val ≠ k :=
                    hno 1 t b (Nat.add_comm 1 t) (NStep.succ hab (NStep.zero b)) hbt
                  have ha_ge : k + 1 ≤ a.pos.val := by have := hab.2.1; omega
                  have hb_ge : k + 1 ≤ b.pos.val := by have := hab.2.2; omega
                  refine Relation.ReflTransGen.head ⟨hab.1, ha_ge, hb_ge⟩ (iht b hbt ?_)
                  intro t₁ t₂ d hsum' hp1' hp2'
                  exact hno (t₁ + 1) t₂ d (by omega) (NStep.succ hab hp1') hp2'
            refine hge1 m' ⟨c₁.state, ⟨k + 1, by omega⟩⟩ hrest ?_
            intro t₁ t₂ b hsum' hp1' hp2' hb_eq
            exact hrevisit ⟨t₁, t₂, b, hsum', hb_eq, hp1', hp2'⟩
    rcases hsplit m ⟨p, ⟨k, by omega⟩⟩ hm rfl with ⟨r, p₁, hret, hcross, htail⟩
    rw [stepGe_return_iff M w k hk1 hk2] at hret
    rw [TwoWayNFA.step_cell_iff M (by simp; omega) (by simp; omega)] at hcross
    rcases hcross with ⟨d, htr, hp⟩
    have hd : d = Dir.right := by
      cases d
      · simp at hp; omega
      · rfl
    subst hd
    exact ⟨r, hret, p₁, ⟨q, hacc, htail⟩, by simpa using htr⟩
  · rintro ⟨r, hret, p₁, ⟨q, hacc, htail⟩, htr⟩
    have h1 := (stepGe_return_iff M w k hk1 hk2 p r).mpr hret
    have h2 : StepGe M w k ⟨r, ⟨k, by omega⟩⟩ ⟨p₁, ⟨k + 1, by omega⟩⟩ := by
      refine ⟨?_, by simp, by simp⟩
      rw [TwoWayNFA.step_cell_iff M (by simp; omega) (by simp; omega)]
      exact ⟨Dir.right, by simpa using htr, by simp⟩
    have h3 : Relation.ReflTransGen (StepGe M w k)
        ⟨p₁, ⟨k + 1, by omega⟩⟩ ⟨q, ⟨w.length + 2, by omega⟩⟩ :=
      rtg_mono (fun _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩) htail
    exact ⟨q, hacc, (h1.tail h2).trans h3⟩

private lemma shepherdsonRevDFA_eval_take (M : TwoWayNFA Q α) (w : List α) :
    ∀ j (hj : j ≤ w.length),
      (shepherdsonRevDFA M).eval (w.reverse.take j) =
        ({ p | AcceptsGe M w (w.length + 1 - j) (by omega) (by omega) p },
         { pq | ExitsLeft M w (w.length + 1 - j) (by omega) (by omega) pq.1 pq.2 }) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [List.take_zero, DFA.eval_nil, Nat.sub_zero, shepherdsonRevDFA]
    ext x
    · exact (acceptsGe_rend M w x).symm
    · exact (exitsLeft_rend M w x.1 x.2).symm
  | succ j ih =>
    intro hj
    have hj_lt : j < w.reverse.length := by rw [List.length_reverse]; omega
    have htake : w.reverse.take (j + 1) = w.reverse.take j ++ [w.reverse[j]] :=
      List.take_succ_eq_append_getElem hj_lt
    rw [htake, DFA.eval_append_singleton, ih (by omega)]
    set k := w.length + 1 - (j + 1) with hk_def
    have hk_succ : w.length + 1 - j = k + 1 := by omega
    have hget : w.reverse[j] = w[k - 1] := by
      rw [List.getElem_reverse]
      congr 1
      omega
    rw [hget]
    change shepRLStep M
      ({ p | AcceptsGe M w (w.length + 1 - j) (by omega) (by omega) p },
       { pq | ExitsLeft M w (w.length + 1 - j) (by omega) (by omega) pq.1 pq.2 }) w[k - 1] = _
    have hA_eq :
        { p : Q | AcceptsGe M w (w.length + 1 - j) (by omega) (by omega) p } =
        { p : Q | AcceptsGe M w (k + 1) (by omega) (by omega) p } := by
      ext p; simp [hk_succ]
    have hσ_eq :
        { pq : Q × Q | ExitsLeft M w (w.length + 1 - j) (by omega) (by omega) pq.1 pq.2 } =
        { pq : Q × Q | ExitsLeft M w (k + 1) (by omega) (by omega) pq.1 pq.2 } := by
      ext ⟨p, q⟩; simp [hk_succ]
    rw [hA_eq, hσ_eq]
    ext x
    · exact (acceptsGe_step_cell M w k (by omega) (by omega) x).symm
    · exact (exitsLeft_step_cell M w k (by omega) (by omega) x.1 x.2).symm

/-- Right-to-left Shepherdson's `1DFA` accepts `(M.language).reverse`. -/
theorem accepts_shepherdsonRevDFA (M : TwoWayNFA Q α) :
    (shepherdsonRevDFA M).accepts = (M.language).reverse := by
  ext u
  rw [DFA.mem_accepts, Language.mem_reverse, TwoWayNFA.mem_language_iff, TwoWayNFA.accepts_iff]
  set w := u.reverse with hw_def
  have hu : u = w.reverse := by rw [hw_def, List.reverse_reverse]
  have hev := shepherdsonRevDFA_eval_take M w w.length le_rfl
  rw [show w.reverse.take w.length = u by rw [← hu, ← List.length_reverse, ← hu, List.take_length]]
    at hev
  have hev1 : (shepherdsonRevDFA M).eval u =
      ({ p : Q | AcceptsGe M w 1 (by omega) (by omega) p },
       { pq : Q × Q | ExitsLeft M w 1 (by omega) (by omega) pq.1 pq.2 }) := by
    rw [hev]
    have h1 : w.length + 1 - w.length = 1 := by omega
    ext x
    · simp only [Set.mem_ofPred_eq, h1]
    · simp only [Set.mem_ofPred_eq, h1]
  rw [hev1]
  change (∃ q ∈ { p | AcceptsGe M w 1 (by omega) (by omega) p },
      Relation.ReflTransGen
        (fun q₁ q₂ => ∃ s, ExitsLeft M w 1 (by omega) (by omega) q₁ s ∧
          (q₂, Dir.right) ∈ M.step s .lend)
        M.start q) ↔ _
  constructor
  · rintro ⟨q, ⟨qf, hacc, htail⟩, hbounce⟩
    have hreach_q : Relation.ReflTransGen (M.Step w) (M.initCfg w) ⟨q, ⟨1, by omega⟩⟩ := by
      rw [TwoWayNFA.initCfg_eq]
      have hgen : ∀ p, Relation.ReflTransGen
          (fun q₁ q₂ => ∃ s, ExitsLeft M w 1 (by omega) (by omega) q₁ s ∧
            (q₂, Dir.right) ∈ M.step s .lend) p q →
          Relation.ReflTransGen (M.Step w) ⟨p, ⟨1, by omega⟩⟩ ⟨q, ⟨1, by omega⟩⟩ := by
        intro p hb
        induction hb using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | @head a b hstep _ ih =>
          rcases hstep with ⟨s, ⟨r, hstay, hleft⟩, hright⟩
          have h1 : Relation.ReflTransGen (M.Step w) ⟨a, ⟨1, by omega⟩⟩ ⟨r, ⟨1, by omega⟩⟩ :=
            rtg_mono (fun _ _ h => h.1) hstay
          have h2 : M.Step w ⟨s, ⟨0, by omega⟩⟩ ⟨b, ⟨1, by omega⟩⟩ := by
            rw [TwoWayNFA.step_lend_iff M rfl]
            exact ⟨hright, rfl⟩
          exact (h1.tail hleft).trans (Relation.ReflTransGen.head h2 ih)
      exact hgen M.start hbounce
    have htail' : Relation.ReflTransGen (M.Step w) ⟨q, ⟨1, by omega⟩⟩
        ⟨qf, ⟨w.length + 2, by omega⟩⟩ :=
      rtg_mono (fun _ _ h => h.1) htail
    exact ⟨⟨qf, ⟨w.length + 2, by omega⟩⟩,
      (TwoWayNFA.reachable_iff M w _).mpr (hreach_q.trans htail'),
      (TwoWayNFA.isAcceptingCfg_iff M _).mpr ⟨rfl, hacc⟩⟩
  · rintro ⟨c, hreach, hacc_cfg⟩
    rw [TwoWayNFA.reachable_iff, TwoWayNFA.initCfg_eq] at hreach
    rw [TwoWayNFA.isAcceptingCfg_iff] at hacc_cfg
    rcases hacc_cfg with ⟨hcpos, hacc⟩
    have hc_eq : c = ⟨c.state, ⟨w.length + 2, by omega⟩⟩ := by
      ext
      · rfl
      · exact hcpos
    rw [hc_eq] at hreach
    rw [reflTransGen_iff_exists_nStep] at hreach
    rcases hreach with ⟨m, hm⟩
    have hdecomp : ∀ (m : ℕ) (p : Q),
        NStep (M.Step w) m ⟨p, ⟨1, by omega⟩⟩ ⟨c.state, ⟨w.length + 2, by omega⟩⟩ →
        ∃ q, AcceptsGe M w 1 (by omega) (by omega) q ∧
          Relation.ReflTransGen
            (fun q₁ q₂ => ∃ s, ExitsLeft M w 1 (by omega) (by omega) q₁ s ∧
              (q₂, Dir.right) ∈ M.step s .lend) p q := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro p hpath
        by_cases hhit0 : ∃ m₁ m₂ c₀, m₁ + m₂ = m ∧ c₀.pos.val = 0 ∧
            NStep (M.Step w) m₁ ⟨p, ⟨1, by omega⟩⟩ c₀ ∧
            NStep (M.Step w) m₂ c₀ ⟨c.state, ⟨w.length + 2, by omega⟩⟩
        · rcases hhit0 with ⟨m₁, m₂, c₀, hsum, hc₀_pos, hp₁, hp₂⟩
          rcases nStep_first_hit (fun x : TwoWayNFA.Cfg Q w => x.pos.val = 0) hp₁ hc₀_pos with
            ⟨m₁a, m₁b, s₀, hsum1, hs₀_pos, hpre0, hpost0⟩
          have hm1a_pos : 0 < m₁a := by
            cases hpre0 with
            | zero => simp at hs₀_pos
            | succ _ _ => exact Nat.succ_pos _
          have hrt_pre0 : Relation.ReflTransGen
              (fun a b => M.Step w a b ∧ a.pos.val ≠ 0) ⟨p, ⟨1, by omega⟩⟩ s₀ :=
            reflTransGen_iff_exists_nStep.mpr ⟨m₁a, hpre0⟩
          rcases Relation.ReflTransGen.cases_tail hrt_pre0 with heq | ⟨r_last, hstay0, hto0⟩
          · have hp' := congrArg (fun x => x.pos.val) heq
            simp at hp'
            omega
          · have hr_pos : r_last.pos.val = 1 := by
              rcases twoWayNFA_step_pos_diff M w hto0.1 with hup | hdn
              · omega
              · omega
            have hr_eq : r_last = ⟨r_last.state, ⟨1, by omega⟩⟩ := by
              ext
              · rfl
              · exact hr_pos
            have hs₀_eq : s₀ = ⟨s₀.state, ⟨0, by omega⟩⟩ := by
              ext
              · rfl
              · exact hs₀_pos
            rw [hr_eq, hs₀_eq] at hstay0 hto0
            have hex0 : ExitsLeft M w 1 (by omega) (by omega) p s₀.state := by
              refine ⟨r_last.state, ?_, hto0.1⟩
              have hmono : ∀ a b, Relation.ReflTransGen
                  (fun u v => M.Step w u v ∧ u.pos.val ≠ 0) a b →
                  1 ≤ b.pos.val → Relation.ReflTransGen (StepGe M w 1) a b := by
                intro a b hab hb
                induction hab using Relation.ReflTransGen.head_induction_on with
                | refl => exact Relation.ReflTransGen.refl
                | @head u v huv hrest ih_uv =>
                  have hu : 1 ≤ u.pos.val := by have := huv.2; omega
                  have hv : 1 ≤ v.pos.val := by
                    cases hrest using Relation.ReflTransGen.head_induction_on with
                    | refl => exact hb
                    | head hvw _ => have := hvw.2; omega
                  exact Relation.ReflTransGen.head ⟨huv.1, hu, hv⟩ ih_uv
              exact hmono _ _ hstay0 (by simp)
            have hpost_all := nStep_trans hpost0 hp₂
            rw [hs₀_eq] at hpost_all
            generalize hm_all : m₁b + m₂ = m_all at hpost_all
            generalize ha_eq :
              (⟨s₀.state, ⟨0, by omega⟩⟩ : TwoWayNFA.Cfg Q w) = a0 at hpost_all
            cases hpost_all with
            | zero =>
              have hp0 := congrArg (fun x => x.pos.val) ha_eq
              simp at hp0
            | @succ m_rem _ c_after _ hfrom0 hrem =>
              rw [← ha_eq] at hfrom0
              rw [TwoWayNFA.step_lend_iff M rfl] at hfrom0
              have hc_after_eq : c_after = ⟨c_after.state, ⟨1, by omega⟩⟩ := by
                ext
                · rfl
                · exact hfrom0.2
              rw [hc_after_eq] at hrem
              rcases ih m_rem (by omega) c_after.state hrem with ⟨q, hq, hbounce⟩
              exact ⟨q, hq, Relation.ReflTransGen.head ⟨s₀.state, hex0, hfrom0.1⟩ hbounce⟩
        · refine ⟨p, ⟨c.state, hacc, ?_⟩, Relation.ReflTransGen.refl⟩
          have hge1 : ∀ (t : ℕ) (a : TwoWayNFA.Cfg Q w),
              NStep (M.Step w) t a ⟨c.state, ⟨w.length + 2, by omega⟩⟩ →
              (∀ t₁ t₂ b, t₁ + t₂ = t → NStep (M.Step w) t₁ a b →
                NStep (M.Step w) t₂ b ⟨c.state, ⟨w.length + 2, by omega⟩⟩ → b.pos.val ≠ 0) →
              Relation.ReflTransGen (StepGe M w 1) a ⟨c.state, ⟨w.length + 2, by omega⟩⟩ := by
            intro t
            induction t with
            | zero =>
              intro a ha _; cases ha; exact Relation.ReflTransGen.refl
            | succ t iht =>
              intro a ha hno
              cases ha with
              | @succ _ _ b _ hab hbt =>
                have ha_ne : a.pos.val ≠ 0 :=
                  hno 0 (t + 1) a (Nat.zero_add _) (NStep.zero a) (NStep.succ hab hbt)
                have hb_ne : b.pos.val ≠ 0 :=
                  hno 1 t b (Nat.add_comm 1 t) (NStep.succ hab (NStep.zero b)) hbt
                refine Relation.ReflTransGen.head ⟨hab, by omega, by omega⟩ (iht b hbt ?_)
                intro t₁ t₂ d hsum' hp1' hp2'
                exact hno (t₁ + 1) t₂ d (by omega) (NStep.succ hab hp1') hp2'
          refine hge1 m ⟨p, ⟨1, by omega⟩⟩ hpath ?_
          intro t₁ t₂ b hsum' hp1' hp2' hb0
          exact hhit0 ⟨t₁, t₂, b, hsum', hb0, hp1', hp2'⟩
    rcases hdecomp m M.start hm with ⟨q, hq, hbounce⟩
    exact ⟨q, hq, hbounce⟩

/-- Every `k`-state `2NFA` has an equivalent complete `1DFA` for the reversal of its language
with `2^{k + k^2}` states. -/
theorem twoWayNFA_reverse_to_dfa_bound.{u, v} {Q : Type u} {α : Type v} [Fintype Q]
    (M : TwoWayNFA Q α) :
    ∃ (S : Type u) (_ : Fintype S) (D : DFA α S),
      D.accepts = (M.language).reverse ∧
      Fintype.card S = 2 ^ (Fintype.card Q + Fintype.card Q ^ 2) := by
  classical
  refine ⟨Set Q × Set (Q × Q), inferInstance, shepherdsonRevDFA M, accepts_shepherdsonRevDFA M, ?_⟩
  rw [Fintype.card_prod, Fintype.card_set, Fintype.card_set, Fintype.card_prod, ← sq, ← pow_add]

end Shepherdson


end Papers.arxiv_2309_02763
