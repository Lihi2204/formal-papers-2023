module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Yamakami, "Power of Counting by
   Nonuniform Families of Polynomial-Size Finite Automata", arXiv:2310.18965v1,
   https://arxiv.org/abs/2310.18965, DOI: https://doi.org/10.1016/j.ic.2025.105372. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18965.Defs
public import Papers.arxiv_2310_18965.UniqueDisjointnessSep

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.CommunicationComplexity.UniqueDisjointness
import Papers.arxiv_2310_18965.AutomataNormalForms
import Papers.arxiv_2310_18965.CountingClasses
import Papers.arxiv_2310_18965.ParityAndProbabilistic

/-!
# Section 5 (Part 1): `StackRun` Parse-Tree Separator and `1U ⊈ 1DPD`

This module formalizes the run-tree (`StackRun`) separator lemma for arbitrary `OneNPDA`s and proves
that the complement of `uniqueInterFamily` is not in `1DPD` (establishing Theorem 5.1(1) of
`arXiv:2310.18965v1` via the Kaibel–Weltge rectangle bound from
`PaperLib.Computability.CommunicationComplexity.UniqueDisjointness`).
-/

public section

open Finset
open PaperLib

namespace Papers.arxiv_2310_18965

/-! ### 1. `StackRun` Parse Trees, Completeness, Soundness, and Separator Lemma -/

/-- Unified parse-tree relation for a `OneNPDA`:
* `StackRun M q s u (some q')`: starting at `(q, s ++ tail)` and consuming `u`, `M` pops all of
  `s` and reaches `(q', tail)` without touching `tail`.
* `StackRun M q s u none`: starting at `(q, s ++ tail)` and consuming `u`, `M` reaches an
  accepting state in `M.acc` without touching `tail`. -/
private inductive StackRun {Sym : Type*} (M : OneNPDA Sym) :
    Fin M.numStates → List (Fin M.numStack) → List (Endmarked Sym) →
      Option (Fin M.numStates) → Prop
  | nil_pop (q : Fin M.numStates) : StackRun M q [] [] (some q)
  | nil_acc {q : Fin M.numStates} (hqa : q ∈ M.acc) (s : List (Fin M.numStack)) :
      StackRun M q s [] none
  | step_eps {q p : Fin M.numStates} {γ : Fin M.numStack} {rep : List (Fin M.numStack)}
      {u : List (Endmarked Sym)} {res : Option (Fin M.numStates)}
      (hqa : q ∉ M.acc) (hqr : q ∉ M.rej) (hm : (p, rep) ∈ M.delta q none γ)
      (h : StackRun M p rep u res) : StackRun M q [γ] u res
  | step_sym {q p : Fin M.numStates} {a : Endmarked Sym} {γ : Fin M.numStack}
      {rep : List (Fin M.numStack)} {u : List (Endmarked Sym)} {res : Option (Fin M.numStates)}
      (hqa : q ∉ M.acc) (hqr : q ∉ M.rej) (hm : (p, rep) ∈ M.delta q (some a) γ)
      (h : StackRun M p rep u res) : StackRun M q [γ] (a :: u) res
  | append {q q₁ : Fin M.numStates} {s₁ s₂ : List (Fin M.numStack)}
      {u₁ u₂ : List (Endmarked Sym)} {res : Option (Fin M.numStates)}
      (h1 : StackRun M q s₁ u₁ (some q₁)) (h2 : StackRun M q₁ s₂ u₂ res) :
      StackRun M q (s₁ ++ s₂) (u₁ ++ u₂) res
  | weaken_none {q : Fin M.numStates} {s₁ s₂ : List (Fin M.numStack)}
      {u : List (Endmarked Sym)} (h : StackRun M q s₁ u none) :
      StackRun M q (s₁ ++ s₂) u none

private lemma stackRun_toSteps {Sym : Type*} {M : OneNPDA Sym}
    {q : Fin M.numStates} {s : List (Fin M.numStack)} {u : List (Endmarked Sym)}
    {res : Option (Fin M.numStates)} (h : StackRun M q s u res) :
    match res with
    | some q' => ∀ tail rest, M.Steps ⟨q, u ++ rest, s ++ tail⟩ ⟨q', rest, tail⟩
    | none => ∀ tail rest, ∃ q_acc ∈ M.acc, ∃ s',
        M.Steps ⟨q, u ++ rest, s ++ tail⟩ ⟨q_acc, rest, s'⟩ := by
  induction h with
  | nil_pop q =>
    intro tail rest; exact Relation.ReflTransGen.refl
  | nil_acc hqa s =>
    rename_i q
    intro tail rest; exact ⟨q, hqa, s ++ tail, Relation.ReflTransGen.refl⟩
  | step_eps hqa hqr hm h_sub ih =>
    rename_i q p γ rep u res
    cases res with
    | some q' =>
      intro tail rest
      exact Relation.ReflTransGen.head (OneNPDA.Step.eps hqa hqr hm) (ih tail rest)
    | none =>
      intro tail rest
      rcases ih tail rest with ⟨q_acc, hq_acc, s', hst⟩
      exact ⟨q_acc, hq_acc, s', Relation.ReflTransGen.head (OneNPDA.Step.eps hqa hqr hm) hst⟩
  | step_sym hqa hqr hm h_sub ih =>
    rename_i q p a γ rep u res
    cases res with
    | some q' =>
      intro tail rest
      exact Relation.ReflTransGen.head (OneNPDA.Step.sym hqa hqr hm) (ih tail rest)
    | none =>
      intro tail rest
      rcases ih tail rest with ⟨q_acc, hq_acc, s', hst⟩
      exact ⟨q_acc, hq_acc, s', Relation.ReflTransGen.head (OneNPDA.Step.sym hqa hqr hm) hst⟩
  | append h1 h2 ih1 ih2 =>
    rename_i q q₁ s₁ s₂ u₁ u₂ res
    cases res with
    | some q' =>
      intro tail rest
      have hA := ih1 (s₂ ++ tail) (u₂ ++ rest)
      have hB := ih2 tail rest
      rw [List.append_assoc, List.append_assoc]
      exact Relation.ReflTransGen.trans hA hB
    | none =>
      intro tail rest
      have hA := ih1 (s₂ ++ tail) (u₂ ++ rest)
      rcases ih2 tail rest with ⟨q_acc, hq_acc, s', hB⟩
      rw [List.append_assoc, List.append_assoc]
      exact ⟨q_acc, hq_acc, s', Relation.ReflTransGen.trans hA hB⟩
  | @weaken_none _ _ s₂ _ _ ih =>
    intro tail rest
    rcases ih (s₂ ++ tail) rest with ⟨q_acc, hq_acc, s', hst⟩
    rw [List.append_assoc]
    exact ⟨q_acc, hq_acc, s', hst⟩

/-- Step-indexed multi-step transition relation. -/
private inductive NSteps {Sym : Type*} (M : OneNPDA Sym) :
    ℕ → OneNPDA.Config M → OneNPDA.Config M → Prop
  | zero (c : OneNPDA.Config M) : NSteps M 0 c c
  | succ {k : ℕ} {c₁ c₂ c₃ : OneNPDA.Config M} (h1 : M.Step c₁ c₂) (h2 : NSteps M k c₂ c₃) :
      NSteps M (k + 1) c₁ c₃

private lemma steps_iff_exists_nsteps {Sym : Type*} {M : OneNPDA Sym} {c d : OneNPDA.Config M} :
    M.Steps c d ↔ ∃ k, NSteps M k c d := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, NSteps.zero _⟩
    | head hstep _ ih =>
      rcases ih with ⟨k, hk⟩
      exact ⟨k + 1, NSteps.succ hstep hk⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | zero => exact Relation.ReflTransGen.refl
    | succ h1 _ ih => exact Relation.ReflTransGen.head h1 ih

private lemma not_step_nil_stack {Sym : Type*} {M : OneNPDA Sym} {q : Fin M.numStates}
    {w : List (Endmarked Sym)} {d : OneNPDA.Config M} : ¬ M.Step ⟨q, w, []⟩ d := by
  intro h
  generalize hs : ([] : List (Fin M.numStack)) = s at h
  cases h <;> simp at hs

private lemma nsteps_to_stackRun {Sym : Type*} (M : OneNPDA Sym) :
    ∀ (k : ℕ) (q q_acc : Fin M.numStates), q_acc ∈ M.acc →
      ∀ (γ : Fin M.numStack) (tail s_final : List (Fin M.numStack))
      (u_used w_rem : List (Endmarked Sym)),
      NSteps M k ⟨q, u_used ++ w_rem, γ :: tail⟩ ⟨q_acc, w_rem, s_final⟩ →
      (∃ u₁ u₂, u_used = u₁ ++ u₂ ∧ StackRun M q [γ] u₁ none) ∨
      (∃ (u₁ u₂ : List (Endmarked Sym)) (q₁ : Fin M.numStates) (k' : ℕ),
        k' < k ∧ u_used = u₁ ++ u₂ ∧
        StackRun M q [γ] u₁ (some q₁) ∧
        NSteps M k' ⟨q₁, u₂ ++ w_rem, tail⟩ ⟨q_acc, w_rem, s_final⟩) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro q q_acc hq_acc γ tail s_final u_used w_rem hsteps
    generalize hc1 : (⟨q, u_used ++ w_rem, γ :: tail⟩ : OneNPDA.Config M) = c1 at hsteps
    generalize hc2 : (⟨q_acc, w_rem, s_final⟩ : OneNPDA.Config M) = c2 at hsteps
    cases hsteps with
    | zero =>
      rw [← hc1] at hc2
      have hqeq : q = q_acc := congrArg OneNPDA.Config.state hc2.symm
      have hlen : (u_used ++ w_rem).length = w_rem.length :=
        congrArg (fun c : OneNPDA.Config M ↦ c.input.length) hc2.symm
      have hu : u_used = [] := by
        rw [List.length_append] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hqeq
      exact Or.inl ⟨[], [], by simp [hu], StackRun.nil_acc hq_acc [γ]⟩
    | succ h1 hrest =>
      rename_i m c_mid
      rw [← hc1] at h1
      subst hc2
      have hlist : ∀ (s : List (Fin M.numStack)) (j : ℕ), j ≤ m →
          ∀ (p : Fin M.numStates) (v : List (Endmarked Sym)),
            NSteps M j ⟨p, v ++ w_rem, s ++ tail⟩ ⟨q_acc, w_rem, s_final⟩ →
            (∃ u₁ u₂, v = u₁ ++ u₂ ∧ StackRun M p s u₁ none) ∨
            (∃ (u₁ u₂ : List (Endmarked Sym)) (q₁ : Fin M.numStates) (j' : ℕ),
              j' ≤ j ∧ v = u₁ ++ u₂ ∧
              StackRun M p s u₁ (some q₁) ∧
              NSteps M j' ⟨q₁, u₂ ++ w_rem, tail⟩ ⟨q_acc, w_rem, s_final⟩) := by
        intro s
        induction s with
        | nil =>
          intro j _ p v hrun
          exact Or.inr ⟨[], v, p, j, le_refl j, rfl, StackRun.nil_pop p, hrun⟩
        | cons g gs ihs =>
          intro j hj p v hrun
          rcases ih j (by omega) p q_acc hq_acc g (gs ++ tail) s_final v w_rem hrun with
            ⟨u₁, u₂, rfl, hacc⟩ | ⟨u₁, u₂, q₁, j', hj', rfl, hpop, hrem⟩
          · exact Or.inl ⟨u₁, u₂, rfl, StackRun.weaken_none (s₁ := [g]) (s₂ := gs) hacc⟩
          · rcases ihs j' (by omega) q₁ u₂ hrem with
              ⟨v₁, v₂, rfl, hacc2⟩ | ⟨v₁, v₂, q₂, j'', hj'', rfl, hpop2, hrem2⟩
            · exact Or.inl ⟨u₁ ++ v₁, v₂, by simp [List.append_assoc],
                StackRun.append (s₁ := [g]) (s₂ := gs) hpop hacc2⟩
            · exact Or.inr ⟨u₁ ++ v₁, v₂, q₂, j'', by omega, by simp [List.append_assoc],
                StackRun.append (s₁ := [g]) (s₂ := gs) hpop hpop2, hrem2⟩
      generalize hw1 : u_used ++ w_rem = w1 at h1
      cases h1 with
      | eps hqa hqr hm =>
        rename_i p rep
        subst hw1
        rcases hlist rep m (le_refl m) p u_used hrest with
          ⟨u₁, u₂, rfl, hacc⟩ | ⟨u₁, u₂, q₁, j', hj', rfl, hpop, hrem⟩
        · exact Or.inl ⟨u₁, u₂, rfl, StackRun.step_eps hqa hqr hm hacc⟩
        · exact Or.inr ⟨u₁, u₂, q₁, j', by omega, rfl, StackRun.step_eps hqa hqr hm hpop, hrem⟩
      | sym hqa hqr hm =>
        rename_i a w_next p rep
        -- Here u_used ++ w_rem = a :: w_next; since w_rem is a suffix of w_next (via hrest),
        -- u_used must be a :: v with v ++ w_rem = w_next!
        have hlen_rem : w_rem.length ≤ w_next.length := by
          have haux : ∀ (j : ℕ) (c d : OneNPDA.Config M), NSteps M j c d →
              d.input.length ≤ c.input.length := by
            intro j c d hns
            induction hns with
            | zero => exact le_refl _
            | succ hs _ ihns =>
              cases hs with
              | eps => exact ihns
              | sym => simp only [List.length_cons] at ihns ⊢; omega
          exact haux m ⟨p, w_next, rep ++ tail⟩ ⟨q_acc, w_rem, s_final⟩ hrest
        cases u_used with
        | nil =>
          have : w_rem.length = w_next.length + 1 := by
            have := congrArg List.length hw1
            simp only [List.nil_append, List.length_cons] at this
            exact this
          omega
        | cons a' v =>
          cases List.cons.inj hw1 with
          | intro ha' hv =>
            subst ha'
            rw [← hv] at hrest
            rcases hlist rep m (le_refl m) p v hrest with
              ⟨u₁, u₂, rfl, hacc⟩ | ⟨u₁, u₂, q₁, j', hj', rfl, hpop, hrem⟩
            · exact Or.inl ⟨a' :: u₁, u₂, rfl, StackRun.step_sym hqa hqr hm hacc⟩
            · exact Or.inr ⟨a' :: u₁, u₂, q₁, j', by omega, rfl,
                StackRun.step_sym hqa hqr hm hpop, hrem⟩

private lemma accepts_to_stackRun {Sym : Type*} {M : OneNPDA Sym} {x : List Sym}
    (hacc : M.Accepts x) :
    ∃ u_used w_rem, endmarked x = u_used ++ w_rem ∧
      StackRun M M.start [M.bottom] u_used none := by
  rcases hacc with ⟨q_acc, hq_acc, w_rem, s_final, hst⟩
  rcases steps_iff_exists_nsteps.mp hst with ⟨k, hk⟩
  have hpref : ∃ u_used, endmarked x = u_used ++ w_rem := by
    have haux : ∀ (j : ℕ) (c d : OneNPDA.Config M), NSteps M j c d →
        ∃ u, c.input = u ++ d.input := by
      intro j c d hns
      induction hns with
      | zero => exact ⟨[], rfl⟩
      | succ hs _ ihns =>
        rcases ihns with ⟨u, hu⟩
        cases hs with
        | eps => exact ⟨u, hu⟩
        | sym => exact ⟨_ :: u, by rw [List.cons_append, ← hu]⟩
    have h := haux k (M.initial x) ⟨q_acc, w_rem, s_final⟩ hk
    rwa [OneNPDA.initial_eq_mk] at h
  rcases hpref with ⟨u_used, hu⟩
  rw [OneNPDA.initial_eq_mk, hu] at hk
  rcases nsteps_to_stackRun M k M.start q_acc hq_acc M.bottom [] s_final u_used w_rem hk with
    ⟨u₁, u₂, rfl, hsr⟩ | ⟨u₁, u₂, q₁, k', _, rfl, hpop, hrem⟩
  · exact ⟨u₁, u₂ ++ w_rem, by simp [hu, List.append_assoc], hsr⟩
  · -- Empty stack takes no steps, so q₁ = q_acc ∈ M.acc and u₂ = []!
    generalize hr1 : (⟨q₁, u₂ ++ w_rem, []⟩ : OneNPDA.Config M) = r1 at hrem
    generalize hr2 : (⟨q_acc, w_rem, s_final⟩ : OneNPDA.Config M) = r2 at hrem
    cases hrem with
    | zero =>
      rw [← hr1] at hr2
      have hqeq : q₁ = q_acc := congrArg OneNPDA.Config.state hr2.symm
      have hu2 : u₂ = [] := by
        have hlen := congrArg (fun c : OneNPDA.Config M ↦ c.input.length) hr2.symm
        dsimp only at hlen
        rw [List.length_append] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hqeq
      refine ⟨u₁, w_rem, by simp [hu, hu2], ?_⟩
      simpa using StackRun.append hpop (StackRun.nil_acc hq_acc [])
    | succ hstep _ =>
      rw [← hr1] at hstep
      exact absurd hstep not_step_nil_stack

/-- **Run-tree separator lemma** for `StackRun`: any `StackRun` with `s.length ≤ M.pushBound`
consuming a word `u` of length `> n` (for `n ≥ 2`) admits a spliceable sub-run
`StackRun M p s₀ z res₀` with `s₀.length ≤ M.pushBound` and `n / 2 ≤ z.length ≤ n + n / 2`. -/
private lemma stackRun_separator {Sym : Type*} {M : OneNPDA Sym} (hpb : 1 ≤ M.pushBound)
    {n : ℕ} (hn : 2 ≤ n)
    {q : Fin M.numStates} {s : List (Fin M.numStack)} {u : List (Endmarked Sym)}
    {res : Option (Fin M.numStates)} (h : StackRun M q s u res)
    (hs : s.length ≤ M.pushBound) (hu : n < u.length) :
    ∃ (u_pre z u_suf : List (Endmarked Sym)) (p : Fin M.numStates)
      (s₀ : List (Fin M.numStack)) (res₀ : Option (Fin M.numStates)),
      u = u_pre ++ z ++ u_suf ∧
      s₀.length ≤ M.pushBound ∧
      n / 2 ≤ z.length ∧ z.length ≤ n + n / 2 ∧
      StackRun M p s₀ z res₀ ∧
      (∀ z', StackRun M p s₀ z' res₀ → StackRun M q s (u_pre ++ z' ++ u_suf) res) := by
  induction h with
  | nil_pop => simp at hu
  | nil_acc => simp at hu
  | step_eps hqa hqr hm h_sub ih =>
    rename_i q p γ rep u res
    have hrep : rep.length ≤ M.pushBound := M.delta_push_le q none γ p rep hm
    rcases ih hrep hu with ⟨u_pre, z, u_suf, p₀, s₀, res₀, heq, hs₀, hlo, hhi, hz, hspl⟩
    exact ⟨u_pre, z, u_suf, p₀, s₀, res₀, heq, hs₀, hlo, hhi, hz, fun z' hz' ↦
      StackRun.step_eps hqa hqr hm (hspl z' hz')⟩
  | step_sym hqa hqr hm h_sub ih =>
    rename_i q p a γ rep u' res
    have hrep : rep.length ≤ M.pushBound := M.delta_push_le q (some a) γ p rep hm
    by_cases hbig : n < u'.length
    · rcases ih hrep hbig with ⟨u_pre, z, u_suf, p₀, s₀, res₀, heq, hs₀, hlo, hhi, hz, hspl⟩
      refine ⟨a :: u_pre, z, u_suf, p₀, s₀, res₀, by simp [heq], hs₀, hlo, hhi, hz, fun z' hz' ↦ ?_⟩
      simpa using StackRun.step_sym hqa hqr hm (hspl z' hz')
    · refine ⟨[], a :: u', [], q, [γ], res, by simp, by simpa using hpb, ?_, ?_,
        StackRun.step_sym hqa hqr hm h_sub, fun z' hz' ↦ by simpa using hz'⟩
      · simp only [List.length_cons] at hu ⊢; omega
      · simp only [List.length_cons] at hu ⊢; omega
  | append h1 h2 ih1 ih2 =>
    rename_i q q₁ s₁ s₂ u₁ u₂ res
    have hs1 : s₁.length ≤ M.pushBound := by rw [List.length_append] at hs; omega
    have hs2 : s₂.length ≤ M.pushBound := by rw [List.length_append] at hs; omega
    by_cases hbig1 : n < u₁.length
    · rcases ih1 hs1 hbig1 with ⟨u_pre, z, u_suf, p₀, s₀, res₀, heq, hs₀, hlo, hhi, hz, hspl⟩
      refine ⟨u_pre, z, u_suf ++ u₂, p₀, s₀, res₀, by simp [heq, List.append_assoc],
        hs₀, hlo, hhi, hz, fun z' hz' ↦ ?_⟩
      have := StackRun.append (hspl z' hz') h2
      simpa [List.append_assoc] using this
    · by_cases hbig2 : n < u₂.length
      · rcases ih2 hs2 hbig2 with ⟨u_pre, z, u_suf, p₀, s₀, res₀, heq, hs₀, hlo, hhi, hz, hspl⟩
        refine ⟨u₁ ++ u_pre, z, u_suf, p₀, s₀, res₀, by simp [heq, List.append_assoc],
          hs₀, hlo, hhi, hz, fun z' hz' ↦ ?_⟩
        have := StackRun.append h1 (hspl z' hz')
        simpa [List.append_assoc] using this
      · simp only [List.length_append] at hu
        by_cases hmid : n / 2 ≤ u₁.length
        · refine ⟨[], u₁, u₂, q, s₁, some q₁, by simp, hs1, hmid, by omega, h1,
            fun z' hz' ↦ by simpa using StackRun.append hz' h2⟩
        · refine ⟨u₁, u₂, [], q₁, s₂, res, by simp, hs2, by omega, by omega, h2,
            fun z' hz' ↦ by simpa using StackRun.append h1 hz'⟩
  | weaken_none h_sub ih =>
    rename_i q s₁ s₂ u
    have hs1 : s₁.length ≤ M.pushBound := by rw [List.length_append] at hs; omega
    rcases ih hs1 hu with ⟨u_pre, z, u_suf, p₀, s₀, res₀, heq, hs₀, hlo, hhi, hz, hspl⟩
    exact ⟨u_pre, z, u_suf, p₀, s₀, res₀, heq, hs₀, hlo, hhi, hz, fun z' hz' ↦
      StackRun.weaken_none (hspl z' hz')⟩

/-! ### 3. Theorem 5.1(1): `1U ⊈ 1DPD` -/

private lemma card_separated_indices_ge' {n p len : ℕ} (hn : 8 ≤ n)
    (hbound : p + len ≤ 2 * n + 3) (hlo : n / 2 ≤ len) (hhi : len ≤ n + n / 2) :
    let Isep : Finset (Fin n) := Finset.univ.filter fun i ↦
      decide (p ≤ 1 + i.val ∧ 1 + i.val < p + len) ≠
      decide (p ≤ n + 2 + i.val ∧ n + 2 + i.val < p + len)
    n / 2 - 3 ≤ Isep.card := by
  intro Isep
  by_cases hle : len ≤ n + 1
  · -- Every index t ∈ [p, p + len) \ {0, n + 1, 2n + 2} maps to a coordinate i ∈ Isep,
    -- and since len ≤ n + 1, at most one of {1 + i, n + 2 + i} lies in [p, p + len),
    -- so the map t ↦ i is INJECTIVE on [p, p + len) \ {0, n + 1, 2n + 2}!
    let S : Finset ℕ := (Finset.Ico p (p + len)).filter fun t ↦ t ≠ 0 ∧ t ≠ n + 1 ∧ t ≠ 2 * n + 2
    have hScard : len - 3 ≤ S.card := by
      have hsub : Finset.Ico p (p + len) ⊆ S ∪ {0, n + 1, 2 * n + 2} := by
        intro t ht
        by_cases h0 : t = 0 ∨ t = n + 1 ∨ t = 2 * n + 2
        · rcases h0 with rfl | rfl | rfl <;> simp
        · push Not at h0
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h0.1, h0.2.1, h0.2.2⟩)
      have h1 : (Finset.Ico p (p + len)).card ≤ S.card + ({0, n + 1, 2 * n + 2} : Finset ℕ).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ({0, n + 1, 2 * n + 2} : Finset ℕ).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by simp)) 1)
      simp only [Nat.card_Ico, add_tsub_cancel_left] at h1
      omega
    have hinj : S.card ≤ Isep.card := by
      let g : ℕ → Fin n := fun t ↦
        if h1 : 1 ≤ t ∧ t < n + 1 then ⟨t - 1, by omega⟩
        else if h2 : n + 2 ≤ t ∧ t < 2 * n + 2 then ⟨t - (n + 2), by omega⟩
        else ⟨0, by omega⟩
      refine Finset.card_le_card_of_injOn g (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
      · rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht) with ⟨ht_ico, ht0, htn1, htn2⟩
        rcases Finset.mem_Ico.mp ht_ico with ⟨hpt, htl⟩
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        by_cases h1 : t < n + 1
        · have hg : g t = ⟨t - 1, by omega⟩ := by
            dsimp only [g]; split_ifs <;> first | rfl | omega
          rw [hg]
          have hA : p ≤ 1 + (t - 1) ∧ 1 + (t - 1) < p + len := by omega
          have hB : ¬ (p ≤ n + 2 + (t - 1) ∧ n + 2 + (t - 1) < p + len) := by omega
          simp [hA, hB]
        · have hg : g t = ⟨t - (n + 2), by omega⟩ := by
            dsimp only [g]; split_ifs <;> first | rfl | omega
          rw [hg]
          have hA : ¬ (p ≤ 1 + (t - (n + 2)) ∧ 1 + (t - (n + 2)) < p + len) := by omega
          have hB : p ≤ n + 2 + (t - (n + 2)) ∧ n + 2 + (t - (n + 2)) < p + len := by omega
          simp [hA, hB]
      · rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht₁) with ⟨ht₁_ico, ht₁0, ht₁n1, ht₁n2⟩
        rcases Finset.mem_Ico.mp ht₁_ico with ⟨hpt₁, ht₁l⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht₂) with ⟨ht₂_ico, ht₂0, ht₂n1, ht₂n2⟩
        rcases Finset.mem_Ico.mp ht₂_ico with ⟨hpt₂, ht₂l⟩
        by_cases h1 : t₁ < n + 1 <;> by_cases h2 : t₂ < n + 1
        · have hg1 : g t₁ = ⟨t₁ - 1, by omega⟩ := by
            dsimp only [g]; split_ifs <;> first | rfl | omega
          have hg2 : g t₂ = ⟨t₂ - 1, by omega⟩ := by
            dsimp only [g]; split_ifs <;> first | rfl | omega
          rw [hg1, hg2] at heq
          have := congrArg Fin.val heq; dsimp at this; omega
        · have hg1 : g t₁ = ⟨t₁ - 1, by omega⟩ := by
            dsimp only [g]; split_ifs <;> first | rfl | omega
          have hg2 : g t₂ = ⟨t₂ - (n + 2), by omega⟩ := by
            dsimp only [g]; split_ifs <;> first | rfl | omega
          rw [hg1, hg2] at heq
          have := congrArg Fin.val heq; dsimp at this; omega
        · have hg1 : g t₁ = ⟨t₁ - (n + 2), by omega⟩ := by
            dsimp only [g]; split_ifs <;> first | rfl | omega
          have hg2 : g t₂ = ⟨t₂ - 1, by omega⟩ := by
            dsimp only [g]; split_ifs <;> first | rfl | omega
          rw [hg1, hg2] at heq
          have := congrArg Fin.val heq; dsimp at this; omega
        · have hg1 : g t₁ = ⟨t₁ - (n + 2), by omega⟩ := by
            dsimp only [g]; split_ifs <;> first | rfl | omega
          have hg2 : g t₂ = ⟨t₂ - (n + 2), by omega⟩ := by
            dsimp only [g]; split_ifs <;> first | rfl | omega
          rw [hg1, hg2] at heq
          have := congrArg Fin.val heq; dsimp at this; omega
    omega
  · -- Case len > n + 1: NO coordinate has both occurrences outside [p, p + len),
    -- and every coordinate with both inside satisfies p ≤ 1 + i and n + 2 + i < p + len,
    -- i.e. 1 + i ∈ [p, p + len - (n + 1)), so there are ≤ len - (n + 1) such coordinates!
    let BothIn : Finset (Fin n) := Finset.univ.filter fun i ↦
      (p ≤ 1 + i.val ∧ 1 + i.val < p + len) ∧ (p ≤ n + 2 + i.val ∧ n + 2 + i.val < p + len)
    have hcompl : (Finset.univ : Finset (Fin n)) ⊆ Isep ∪ BothIn := by
      intro i _
      by_cases h1 : p ≤ 1 + i.val ∧ 1 + i.val < p + len <;>
        by_cases h2 : p ≤ n + 2 + i.val ∧ n + 2 + i.val < p + len
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, h2]⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, h2]⟩)
      · exfalso; have hi := i.isLt; omega
    have hboth : BothIn.card ≤ len - (n + 1) := by
      have hinj : BothIn.card ≤ (Finset.Ico p (p + len - (n + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin n ↦ 1 + i.val) (fun i hi ↦ ?_)
          (fun i _ j _ h ↦ Fin.ext (by dsimp at h; omega))
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2 with ⟨⟨h1a, _⟩, ⟨_, h2b⟩⟩
        have hi_lt := i.isLt
        dsimp only
        exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨h1a, by omega⟩)
      simp only [Nat.card_Ico] at hinj
      omega
    have htot := (Finset.card_le_card hcompl).trans (Finset.card_union_le _ _)
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    omega

private lemma card_disjoint_pairs_eq (n : ℕ) :
    ((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
      fun p ↦ Disjoint p.1 p.2).card = 3 ^ n := by
  -- Bijection with (Fin n → Fin 3): 0 = in neither, 1 = in p.1, 2 = in p.2.
  let toFun : (Finset (Fin n) × Finset (Fin n)) → (Fin n → Fin 3) := fun p i ↦
    if i ∈ p.1 then 1 else if i ∈ p.2 then 2 else 0
  have hbij : ((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
      fun p ↦ Disjoint p.1 p.2).card = (Finset.univ : Finset (Fin n → Fin 3)).card := by
    refine Finset.card_bij (fun p _ ↦ toFun p) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have hd₁ := (Finset.mem_filter.mp hp₁).2
      have hd₂ := (Finset.mem_filter.mp hp₂).2
      apply Prod.ext <;> ext i <;> have hi := congrFun heq i
      · simp only [toFun] at hi
        by_cases h1 : i ∈ p₁.1 <;> by_cases h2 : i ∈ p₂.1
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte] at hi
          split_ifs at hi <;> exact absurd hi (by decide)
        · simp only [h1, h2, ↓reduceIte] at hi
          split_ifs at hi <;> exact absurd hi (by decide)
        · simp [h1, h2]
      · simp only [toFun] at hi
        by_cases h1 : i ∈ p₁.2 <;> by_cases h2 : i ∈ p₂.2
        · simp [h1, h2]
        · have hn1 : i ∉ p₁.1 := Finset.disjoint_right.mp hd₁ h1
          simp only [hn1, h1, h2, ↓reduceIte] at hi
          split_ifs at hi <;> exact absurd hi (by decide)
        · have hn2 : i ∉ p₂.1 := Finset.disjoint_right.mp hd₂ h2
          simp only [hn2, h1, h2, ↓reduceIte] at hi
          split_ifs at hi <;> exact absurd hi (by decide)
        · simp [h1, h2]
    · intro f _
      let a : Finset (Fin n) := Finset.univ.filter fun i ↦ f i = 1
      let b : Finset (Fin n) := Finset.univ.filter fun i ↦ f i = 2
      have hd : Disjoint a b := by
        rw [Finset.disjoint_left]
        intro i ha hb
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        rw [h1] at h2; exact absurd h2 (by decide)
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, ?_⟩
      funext i
      dsimp only [toFun, a, b]
      have h012 : f i = 0 ∨ f i = 1 ∨ f i = 2 := by
        match f i with
        | ⟨0, _⟩ => left; rfl
        | ⟨1, _⟩ => right; left; rfl
        | ⟨2, _⟩ => right; right; rfl
      rcases h012 with h | h | h <;> simp [h]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma card_disjoint_pairs_subset {n : ℕ} (T : Finset (Fin n)) :
    ((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
      fun p ↦ Disjoint p.1 p.2 ∧ p.1 ⊆ T ∧ p.2 ⊆ T).card = 3 ^ T.card := by
  let e : T ≃ Fin T.card := (Fintype.equivFin T).trans (finCongr (Fintype.card_coe T))
  let liftSet (s : Finset (Fin T.card)) : Finset (Fin n) :=
    (s.map e.symm.toEmbedding).map (Function.Embedding.subtype _)
  have hbij : ((Finset.univ : Finset (Finset (Fin T.card) × Finset (Fin T.card))).filter
      fun p ↦ Disjoint p.1 p.2).card =
      ((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
        fun p ↦ Disjoint p.1 p.2 ∧ p.1 ⊆ T ∧ p.2 ⊆ T).card := by
    refine Finset.card_bij (fun p _ ↦ (liftSet p.1, liftSet p.2)) ?_ ?_ ?_
    · intro p hp
      have hd := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro i h1 h2
        rcases Finset.mem_map.mp h1 with ⟨⟨x, hx⟩, hx1, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨⟨y, hy⟩, hy2, heq⟩
        subst heq
        rcases Finset.mem_map.mp hx1 with ⟨j1, hj1, he1⟩
        rcases Finset.mem_map.mp hy2 with ⟨j2, hj2, he2⟩
        have hj : j1 = j2 := e.symm.injective (he1.trans he2.symm)
        subst hj
        exact Finset.disjoint_left.mp hd hj1 hj2
      · intro i hi
        rcases Finset.mem_map.mp hi with ⟨⟨x, hx⟩, _, rfl⟩; exact hx
      · intro i hi
        rcases Finset.mem_map.mp hi with ⟨⟨x, hx⟩, _, rfl⟩; exact hx
    · intro p₁ _ p₂ _ heq
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      apply Prod.ext <;> ext j
      · have : (e.symm j).val ∈ liftSet p₁.1 ↔ (e.symm j).val ∈ liftSet p₂.1 := by rw [h1]
        simpa [liftSet] using this
      · have : (e.symm j).val ∈ liftSet p₁.2 ↔ (e.symm j).val ∈ liftSet p₂.2 := by rw [h2]
        simpa [liftSet] using this
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hd, hp1, hp2⟩
      let a : Finset (Fin T.card) := Finset.univ.filter fun j ↦ (e.symm j).val ∈ p.1
      let b : Finset (Fin T.card) := Finset.univ.filter fun j ↦ (e.symm j).val ∈ p.2
      have hab : Disjoint a b := by
        rw [Finset.disjoint_left]
        intro j ha hb
        exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, ?_⟩
      apply Prod.ext <;> ext i <;> simp only [liftSet, Finset.mem_map, Function.Embedding.coeFn_mk,
        a, b, Finset.mem_filter, Finset.mem_univ, true_and]
      · constructor
        · rintro ⟨⟨x, hx⟩, ⟨j, hj, h1⟩, rfl⟩; rw [h1] at hj; exact hj
        · intro hi; exact ⟨⟨i, hp1 hi⟩, ⟨e ⟨i, hp1 hi⟩, by simpa using hi, by simp⟩, rfl⟩
      · constructor
        · rintro ⟨⟨x, hx⟩, ⟨j, hj, h1⟩, rfl⟩; rw [h1] at hj; exact hj
        · intro hi; exact ⟨⟨i, hp2 hi⟩, ⟨e ⟨i, hp2 hi⟩, by simpa using hi, by simp⟩, rfl⟩
  rw [← hbij, card_disjoint_pairs_eq]

/-- **Lower bound on `OneNPDA.ssc` for solving `(coFamily uniqueInterFamily) n`**:
every 1dpda solving `(coFamily uniqueInterFamily) n` (`n ≥ 12`) has stack-state complexity `S`
satisfying `3 ^ (n / 2 - 3) ≤ 4 * (2 * n + 4) ^ 2 * (S + 1) ^ 2 * 2 ^ (n / 2 - 3)`. -/
private lemma dpda_ssc_lower_bound_uniqueInter {n : ℕ} (hn : 12 ≤ n) {M : OneNPDA (Fin 3)}
    (hsol : M.Solves ((coFamily uniqueInterFamily) n)) :
    3 ^ (n / 2 - 3) ≤ 4 * (2 * n + 4) ^ 2 * (M.ssc + 1) ^ 2 * 2 ^ (n / 2 - 3) := by
  classical
  -- Handle pushBound = 0 first: M can make at most 1 step before stack becomes [].
  by_cases hpb : M.pushBound = 0
  · exfalso
    -- On any input w, M's initial stack is [M.bottom], and any step pops to [].
    -- So M accepts subsetToBits ∅ ++ [2] ++ subsetToBits ∅ (yes-instance)
    -- implies M accepts subsetToBits {⟨0, _⟩} ++ [2] ++ subsetToBits {⟨0, _⟩} (no-instance)!
    have h0 : 0 < n := by omega
    let i0 : Fin n := ⟨0, h0⟩
    have hyes : subsetToBits (∅ : Finset (Fin n)) ++ [2] ++ subsetToBits ∅ ∈
        ((coFamily uniqueInterFamily) n).yes := ⟨∅, ∅, rfl, Finset.disjoint_empty_left _⟩
    rcases hsol.1 _ hyes with ⟨q_acc, hq_acc, w_rem, s_final, hst⟩
    have hacc_all : ∀ x : List (Fin 3), M.Accepts x := by
      intro x
      rcases steps_iff_exists_nsteps.mp hst with ⟨k, hk⟩
      rw [OneNPDA.initial_eq_mk, endmarked_eq_cons] at hk
      cases hk with
      | zero =>
        exact ⟨M.start, hq_acc, endmarked x, [M.bottom],
          by rw [OneNPDA.initial_eq_mk]; exact Relation.ReflTransGen.refl⟩
      | succ hstep hrest =>
        cases hstep with
        | eps hqa hqr hm =>
          rename_i p rep
          have hrep : rep = [] := List.eq_nil_of_length_eq_zero (by
            have := M.delta_push_le _ _ _ _ _ hm; omega)
          subst hrep
          cases hrest with
          | zero =>
            exact ⟨q_acc, hq_acc, endmarked x, [], by
              rw [OneNPDA.initial_eq_mk]
              exact Relation.ReflTransGen.single (OneNPDA.Step.eps hqa hqr hm)⟩
          | succ hstep2 _ => exact absurd hstep2 not_step_nil_stack
        | sym hqa hqr hm =>
          rename_i p rep
          have hrep : rep = [] := List.eq_nil_of_length_eq_zero (by
            have := M.delta_push_le _ _ _ _ _ hm; omega)
          subst hrep
          cases hrest with
          | zero =>
            exact ⟨q_acc, hq_acc, x.map Endmarked.sym ++ [Endmarked.right], [], by
              rw [OneNPDA.initial_eq_mk, endmarked_eq_cons]
              exact Relation.ReflTransGen.single (OneNPDA.Step.sym hqa hqr hm)⟩
          | succ hstep2 _ => exact absurd hstep2 not_step_nil_stack
    have hno : subsetToBits ({i0} : Finset (Fin n)) ++ [2] ++ subsetToBits {i0} ∈
        ((coFamily uniqueInterFamily) n).no :=
      ⟨{i0}, {i0}, rfl, by simp⟩
    exact (hsol.2 _ hno).2 (hacc_all _)
  have hpb1 : 1 ≤ M.pushBound := by omega
  -- Main case: pushBound ≥ 1.
  -- Define finite label type for separators: (p : Fin M.numStates, s₀ : List (Fin M.numStack) of
  -- len ≤ pushBound, res₀ : Option (Fin M.numStates)).
  let StackSmall := { s : List (Fin M.numStack) // s.length ≤ M.pushBound }
  let emb : StackSmall → (i : Fin (M.pushBound + 1)) × (Fin i.val → Fin M.numStack) :=
    fun s ↦ ⟨⟨s.1.length, Nat.lt_succ_of_le s.2⟩, fun j ↦ s.1[j.val]'j.isLt⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨l1, hl1⟩ ⟨l2, hl2⟩ heq
    apply Subtype.ext
    have hlen : l1.length = l2.length := congrArg (fun p ↦ p.1.val) heq
    apply List.ext_getElem hlen
    intro j hj1 hj2
    have hfun : ∀ (a b : ℕ) (hab : a = b) (f : Fin a → Fin M.numStack)
        (g : Fin b → Fin M.numStack), HEq f g →
        ∀ (k : ℕ) (hk1 : k < a) (hk2 : k < b), f ⟨k, hk1⟩ = g ⟨k, hk2⟩ := by
      rintro a _ rfl f g hfg k hk1 _
      exact congrFun (eq_of_heq hfg) ⟨k, hk1⟩
    exact hfun l1.length l2.length hlen _ _ (Sigma.ext_iff.mp heq).2 j hj1 hj2
  have : Finite StackSmall := Finite.of_injective emb hemb_inj
  let : Fintype StackSmall := Fintype.ofFinite StackSmall
  have hcard_stackSmall : Fintype.card StackSmall ≤ ∑ i ∈ Finset.range (M.pushBound + 1),
      M.numStack ^ i := by
    calc Fintype.card StackSmall
        ≤ Fintype.card ((i : Fin (M.pushBound + 1)) × (Fin i.val → Fin M.numStack)) :=
          Fintype.card_le_of_injective emb hemb_inj
      _ = ∑ i : Fin (M.pushBound + 1), M.numStack ^ i.val := by
          simp [Fintype.card_sigma]
      _ = ∑ i ∈ Finset.range (M.pushBound + 1), M.numStack ^ i := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ M.numStack ^ i)]
  let Label := Fin M.numStates × StackSmall × Option (Fin M.numStates)
  let Pos := Fin (2 * n + 4) × Fin (2 * n + 4)
  have hcard_label : Fintype.card Label ≤ 2 * (M.ssc + 1) ^ 2 := by
    have hQ : M.numStates ≤ M.ssc := by
      rw [OneNPDA.ssc_eq]
      have h1 : 1 ≤ ∑ i ∈ Finset.range (M.pushBound + 1), M.numStack ^ i := by
        have := Finset.single_le_sum (f := fun i ↦ M.numStack ^ i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ M.pushBound))
        simpa using this
      exact Nat.le_mul_of_pos_right _ h1
    have hcard_eq : Fintype.card Label =
        M.numStates * Fintype.card StackSmall * (M.numStates + 1) := by
      simp only [Label, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      ring
    rw [hcard_eq]
    have hprod : M.numStates * Fintype.card StackSmall ≤ M.ssc := by
      rw [OneNPDA.ssc_eq]
      exact Nat.mul_le_mul_left M.numStates hcard_stackSmall
    calc M.numStates * Fintype.card StackSmall * (M.numStates + 1)
        ≤ M.ssc * (M.ssc + 1) := Nat.mul_le_mul hprod (Nat.add_le_add_right hQ 1)
      _ ≤ 2 * (M.ssc + 1) ^ 2 := by nlinarith
  -- Good disjoint pairs: Disjoint a b ∧ a.Nonempty.
  let Good : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter fun p ↦ Disjoint p.1 p.2 ∧ p.1.Nonempty
  have hGood_card : 3 ^ n - 2 ^ n ≤ Good.card := by
    let DisjAll : Finset (Finset (Fin n) × Finset (Fin n)) :=
      Finset.univ.filter fun p ↦ Disjoint p.1 p.2
    let EmptyA : Finset (Finset (Fin n) × Finset (Fin n)) :=
      Finset.univ.filter fun p ↦ p.1 = ∅
    have hsub : DisjAll ⊆ Good ∪ EmptyA := by
      intro p hp
      have hd := (Finset.mem_filter.mp hp).2
      by_cases hne : p.1.Nonempty
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hne⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_nonempty_iff_eq_empty.mp hne⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : DisjAll.card = 3 ^ n := card_disjoint_pairs_eq n
    have h3 : EmptyA.card = 2 ^ n := by
      have : EmptyA.card = (Finset.univ : Finset (Finset (Fin n))).card := by
        refine Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext ((Finset.mem_filter.mp hp₁).2.trans
            (Finset.mem_filter.mp hp₂).2.symm) heq)
          (fun b _ ↦ ⟨(∅, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      rw [this, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    omega
  -- Every (a, b) ∈ Good admits a balanced StackRun separator with (pos, label).
  have hsep_exists : ∀ p ∈ Good, ∃ (pos : Pos) (lbl : Label),
      n / 2 ≤ pos.2.val ∧ pos.2.val ≤ n + n / 2 ∧
      pos.1.val + pos.2.val ≤ 2 * n + 3 ∧
      ∃ u_pre u_suf : List (Endmarked (Fin 3)),
        u_pre.length = pos.1.val ∧
        (u_pre ++ ((endmarked (subsetToBits p.1 ++ [2] ++ subsetToBits p.2)).drop pos.1.val
            |>.take pos.2.val) ++ u_suf) <+:
          endmarked (subsetToBits p.1 ++ [2] ++ subsetToBits p.2) ∧
        StackRun M lbl.1 lbl.2.1.1
          ((endmarked (subsetToBits p.1 ++ [2] ++ subsetToBits p.2)).drop pos.1.val
            |>.take pos.2.val)
          lbl.2.2 ∧
        (∀ z', StackRun M lbl.1 lbl.2.1.1 z' lbl.2.2 →
          StackRun M M.start [M.bottom] (u_pre ++ z' ++ u_suf) none) := by
    intro pr hpr
    rcases (Finset.mem_filter.mp hpr).2 with ⟨hdisj, hne_a⟩
    let w := subsetToBits pr.1 ++ [2] ++ subsetToBits pr.2
    have hacc : M.Accepts w := hsol.1 w ⟨pr.1, pr.2, rfl, hdisj⟩
    rcases accepts_to_stackRun hacc with ⟨u_used, w_rem, hw_eq, hsr⟩
    have hu_len : n < u_used.length := by
      by_contra hle
      push Not at hle
      -- u_used is a prefix of endmarked w of length ≤ n, so it doesn't pass `#` (pos n+1)!
      rcases hne_a with ⟨i0, hi0⟩
      let b' : Finset (Fin n) := {i0}
      let w' := subsetToBits pr.1 ++ [2] ++ subsetToBits b'
      have hsame : u_used <+: endmarked w' := by
        have hlen_pre : (Endmarked.left :: (subsetToBits pr.1).map Endmarked.sym).length =
          n + 1 := by
          simp [length_subsetToBits]
        have h1 : endmarked w = (Endmarked.left :: (subsetToBits pr.1).map Endmarked.sym) ++
            (Endmarked.sym 2 :: (subsetToBits pr.2).map Endmarked.sym ++ [.right]) := by
          simp [w, endmarked_eq_cons, List.map_append, List.append_assoc]
        have h2 : endmarked w' = (Endmarked.left :: (subsetToBits pr.1).map Endmarked.sym) ++
            (Endmarked.sym 2 :: (subsetToBits b').map Endmarked.sym ++ [.right]) := by
          simp [w', endmarked_eq_cons, List.map_append, List.append_assoc]
        have hpre1 : u_used <+: Endmarked.left :: (subsetToBits pr.1).map Endmarked.sym := by
          have htake : u_used = (endmarked w).take u_used.length := by
            rw [hw_eq, List.take_left]
          rw [htake, h1, List.take_append_of_le_length (by omega)]
          exact List.take_prefix _ _
        exact hpre1.trans (h2 ▸ List.prefix_append _ _)
      rcases hsame with ⟨rest', hrest'⟩
      rcases stackRun_toSteps hsr [] rest' with ⟨q_acc, hq_acc, s', hst'⟩
      rw [hrest', List.append_nil] at hst'
      have hacc' : M.Accepts w' := ⟨q_acc, hq_acc, rest', s', by rwa [OneNPDA.initial_eq_mk]⟩
      have hno' : w' ∈ ((coFamily uniqueInterFamily) n).no :=
        ⟨pr.1, b', rfl, by
          have : pr.1 ∩ {i0} = {i0} := by
            ext j; simp only [Finset.mem_inter, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hi0, h⟩⟩
          rw [this, Finset.card_singleton]⟩
      exact (hsol.2 w' hno').2 hacc'
    rcases stackRun_separator hpb1 (by omega) hsr (by simpa using hpb1) hu_len with
      ⟨u_pre, z, u_suf, p₀, s₀, res₀, hu_eq, hs₀, hlo, hhi, hz, hspl⟩
    have htot_len : (u_pre ++ z ++ u_suf).length ≤ 2 * n + 3 := by
      have h1 := congrArg List.length hw_eq
      simp only [length_endmarked, List.length_append, w, length_subsetToBits,
        List.length_singleton] at h1
      rw [← hu_eq]; omega
    have hp_lt : u_pre.length < 2 * n + 4 := by
      simp only [List.length_append] at htot_len; omega
    have hz_lt : z.length < 2 * n + 4 := by
      simp only [List.length_append] at htot_len; omega
    have hz_slice : z = ((endmarked w).drop u_pre.length).take z.length := by
      rw [hw_eq, hu_eq]; simp only [List.append_assoc]; rw [List.drop_left, List.take_left]
    refine ⟨(⟨u_pre.length, hp_lt⟩, ⟨z.length, hz_lt⟩), (p₀, ⟨s₀, hs₀⟩, res₀), hlo, hhi,
      by dsimp only; simp only [List.length_append] at htot_len; omega,
      u_pre, u_suf, rfl, ?_, ?_, hspl⟩
    · rw [← hz_slice, ← hu_eq]; exact ⟨w_rem, hw_eq.symm⟩
    · rw [← hz_slice]; exact hz
  -- Assign each p ∈ Good a (pos, lbl) and bound each fiber using Kaibel–Weltge!
  choose posOf lblOf hloOf hhiOf hbdOf hpreOf hsufOf hpreLenOf hprefOf hrunOf hsplOf using
    hsep_exists
  -- Fiber bound for fixed (pos, lbl): at most 3^(n - |Isep|) * 2^|Isep| pairs in Good!
  have hfiber : ∀ (pos : Pos) (lbl : Label),
      n / 2 ≤ pos.2.val → pos.2.val ≤ n + n / 2 → pos.1.val + pos.2.val ≤ 2 * n + 3 →
      (Good.filter fun p ↦ ∃ hp : p ∈ Good, posOf p hp = pos ∧ lblOf p hp = lbl).card ≤
        3 ^ (n - (n / 2 - 3)) * 2 ^ (n / 2 - 3) := by
    intro pos lbl hlo hhi hbd
    let Fib := Good.filter fun p ↦ ∃ hp : p ∈ Good, posOf p hp = pos ∧ lblOf p hp = lbl
    let Isep : Finset (Fin n) := Finset.univ.filter fun i ↦
      decide (pos.1.val ≤ 1 + i.val ∧ 1 + i.val < pos.1.val + pos.2.val) ≠
      decide (pos.1.val ≤ n + 2 + i.val ∧ n + 2 + i.val < pos.1.val + pos.2.val)
    let Inon : Finset (Fin n) := Finset.univ \ Isep
    let Asep : Finset (Fin n) := Isep.filter fun i ↦
      pos.1.val ≤ n + 2 + i.val ∧ n + 2 + i.val < pos.1.val + pos.2.val
    let Bsep : Finset (Fin n) := Isep.filter fun i ↦
      pos.1.val ≤ 1 + i.val ∧ 1 + i.val < pos.1.val + pos.2.val
    -- Partition Fib by (a ∩ Inon, b ∩ Inon) (at most 3^|Inon| choices).
    let projNon (p : Finset (Fin n) × Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
      (p.1 ∩ Inon, p.2 ∩ Inon)
    let NonPairs := (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
      fun q ↦ Disjoint q.1 q.2 ∧ q.1 ⊆ Inon ∧ q.2 ⊆ Inon
    have hmaps : ∀ p ∈ Fib, projNon p ∈ NonPairs := by
      intro p hp
      have hpG := (Finset.mem_filter.mp hp).1
      have hd := (Finset.mem_filter.mp hpG).2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.inter_subset_right,
        Finset.inter_subset_right⟩
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hd
    -- For each fixed q ∈ NonPairs, the sub-fiber maps injectively into a disjoint rectangle
    -- on Isep avoiding unit intersection, hence has cardinality ≤ 2^|Isep|!
    have hsub_fib : ∀ q ∈ NonPairs,
        (Fib.filter fun p ↦ projNon p = q).card ≤ 2 ^ Isep.card := by
      intro q _
      let SubF := Fib.filter fun p ↦ projNon p = q
      let eI : Isep ≃ Fin Isep.card :=
        (Fintype.equivFin Isep).trans (finCongr (Fintype.card_coe Isep))
      let sOut (p : Finset (Fin n) × Finset (Fin n)) : Finset (Fin Isep.card) :=
        Finset.univ.filter fun j ↦
          let i := (eI.symm j).val
          if i ∈ Asep then i ∈ p.1 else i ∈ p.2
      let sIn (p : Finset (Fin n) × Finset (Fin n)) : Finset (Fin Isep.card) :=
        Finset.univ.filter fun j ↦
          let i := (eI.symm j).val
          if i ∈ Asep then i ∈ p.2 else i ∈ p.1
      let X : Finset (Finset (Fin Isep.card)) := SubF.image sOut
      let Y : Finset (Finset (Fin Isep.card)) := SubF.image sIn
      have havoid : PaperLib.CommunicationComplexity.AvoidsUnitIntersection X Y := by
        intro u hu v hv hcard1
        rcases Finset.mem_image.mp hu with ⟨p₁, hp₁, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨p₂, hp₂, rfl⟩
        have hp₁F := (Finset.mem_filter.mp hp₁).1
        have hp₂F := (Finset.mem_filter.mp hp₂).1
        have hproj₁ := (Finset.mem_filter.mp hp₁).2
        have hproj₂ := (Finset.mem_filter.mp hp₂).2
        rcases (Finset.mem_filter.mp hp₁F).2 with ⟨hp₁G, hpos₁, hlbl₁⟩
        rcases (Finset.mem_filter.mp hp₂F).2 with ⟨hp₂G, hpos₂, hlbl₂⟩
        -- Define the spliced sets (a_mix, b_mix)!
        let a_mix : Finset (Fin n) := (p₁.1 ∩ Inon) ∪ (p₁.1 ∩ Asep) ∪ (p₂.1 ∩ Bsep)
        let b_mix : Finset (Fin n) := (p₁.2 ∩ Inon) ∪ (p₁.2 ∩ Bsep) ∪ (p₂.2 ∩ Asep)
        -- Key property 1: (a_mix ∩ b_mix).card = 1!
        have hinter_card : (a_mix ∩ b_mix).card = 1 := by
          have hbij : (sOut p₁ ∩ sIn p₂).card = (a_mix ∩ b_mix).card := by
            refine Finset.card_bij (fun j _ ↦ (eI.symm j).val) ?_ ?_ ?_
            · intro j hj
              have hj1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
              have hj2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
              let i := (eI.symm j).val
              have hiI : i ∈ Isep := (eI.symm j).2
              have hAB : i ∈ Asep ∨ i ∈ Bsep := by
                have hne := (Finset.mem_filter.mp hiI).2
                simp only [Asep, Bsep, Finset.mem_filter, hiI, true_and]
                by_cases h1 : pos.1.val ≤ 1 + i.val ∧ 1 + i.val < pos.1.val + pos.2.val
                · exact Or.inr h1
                · by_cases h2 : pos.1.val ≤ n + 2 + i.val ∧
                    n + 2 + i.val < pos.1.val + pos.2.val
                  · exact Or.inl h2
                  · exfalso; exact hne (by simp [h1, h2])
              rcases hAB with hiA | hiB
              · dsimp only at hj1 hj2
                change (if i ∈ Asep then i ∈ p₁.1 else i ∈ p₁.2) at hj1
                change (if i ∈ Asep then i ∈ p₂.2 else i ∈ p₂.1) at hj2
                simp only [hiA, ↓reduceIte] at hj1 hj2
                exact Finset.mem_inter.mpr
                  ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hj1,
                    hiA⟩)),
                   Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hj2, hiA⟩)⟩
              · have hniA : i ∉ Asep := by
                  intro hA
                  have h1 := (Finset.mem_filter.mp hiB).2
                  have h2 := (Finset.mem_filter.mp hA).2
                  have hne := (Finset.mem_filter.mp hiI).2
                  simp [h1, h2] at hne
                dsimp only at hj1 hj2
                change (if i ∈ Asep then i ∈ p₁.1 else i ∈ p₁.2) at hj1
                change (if i ∈ Asep then i ∈ p₂.2 else i ∈ p₂.1) at hj2
                simp only [hniA, ↓reduceIte] at hj1 hj2
                exact Finset.mem_inter.mpr
                  ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hj2, hiB⟩),
                   Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hj1,
                     hiB⟩))⟩
            · intro j₁ _ j₂ _ heq; exact eI.symm.injective (Subtype.ext heq)
            · intro i hi
              have hia := (Finset.mem_inter.mp hi).1
              have hib := (Finset.mem_inter.mp hi).2
              have hniN : i ∉ Inon := by
                intro hiN
                have hd₁ := (Finset.mem_filter.mp hp₁G).2.1
                have h1 : i ∈ p₁.1 := by
                  simp only [a_mix, Finset.mem_union, Finset.mem_inter] at hia
                  rcases hia with (⟨h, _⟩ | ⟨h, hA⟩) | ⟨_, hB⟩
                  · exact h
                  · exact absurd (Finset.mem_filter.mp hA).1 (Finset.mem_sdiff.mp hiN).2
                  · exact absurd (Finset.mem_filter.mp hB).1 (Finset.mem_sdiff.mp hiN).2
                have h2 : i ∈ p₁.2 := by
                  simp only [b_mix, Finset.mem_union, Finset.mem_inter] at hib
                  rcases hib with (⟨h, _⟩ | ⟨h, hB⟩) | ⟨_, hA⟩
                  · exact h
                  · exact absurd (Finset.mem_filter.mp hB).1 (Finset.mem_sdiff.mp hiN).2
                  · exact absurd (Finset.mem_filter.mp hA).1 (Finset.mem_sdiff.mp hiN).2
                exact Finset.disjoint_left.mp hd₁ h1 h2
              have hiI : i ∈ Isep := by
                by_contra hni; exact hniN (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩)
              refine ⟨eI ⟨i, hiI⟩, ?_, by simp⟩
              have hAB : i ∈ Asep ∨ i ∈ Bsep := by
                have hne := (Finset.mem_filter.mp hiI).2
                simp only [Asep, Bsep, Finset.mem_filter, hiI, true_and]
                by_cases h1 : pos.1.val ≤ 1 + i.val ∧ 1 + i.val < pos.1.val + pos.2.val
                · exact Or.inr h1
                · by_cases h2 : pos.1.val ≤ n + 2 + i.val ∧
                    n + 2 + i.val < pos.1.val + pos.2.val
                  · exact Or.inl h2
                  · exfalso; exact hne (by simp [h1, h2])
              have hdisjAB : ∀ x, x ∈ Asep → x ∈ Bsep → False := fun x hA hB ↦ by
                have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
                simp [(Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hB).2] at hne
              rcases hAB with hiA | hiB
              · have h1 : i ∈ p₁.1 := by
                  simp only [a_mix, Finset.mem_union, Finset.mem_inter] at hia
                  rcases hia with (⟨_, hN⟩ | ⟨h, _⟩) | ⟨_, hB⟩
                  · exact absurd hN hniN
                  · exact h
                  · exact absurd hB (hdisjAB i hiA)
                have h2 : i ∈ p₂.2 := by
                  simp only [b_mix, Finset.mem_union, Finset.mem_inter] at hib
                  rcases hib with (⟨_, hN⟩ | ⟨_, hB⟩) | ⟨h, _⟩
                  · exact absurd hN hniN
                  · exact absurd hB (hdisjAB i hiA)
                  · exact h
                exact Finset.mem_inter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hiA] using h1⟩,
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hiA] using h2⟩⟩
              · have hniA : i ∉ Asep := fun hA ↦ hdisjAB i hA hiB
                have h1 : i ∈ p₁.2 := by
                  simp only [b_mix, Finset.mem_union, Finset.mem_inter] at hib
                  rcases hib with (⟨_, hN⟩ | ⟨h, _⟩) | ⟨_, hA⟩
                  · exact absurd hN hniN
                  · exact h
                  · exact absurd hA hniA
                have h2 : i ∈ p₂.1 := by
                  simp only [a_mix, Finset.mem_union, Finset.mem_inter] at hia
                  rcases hia with (⟨_, hN⟩ | ⟨_, hA⟩) | ⟨h, _⟩
                  · exact absurd hN hniN
                  · exact absurd hA hniA
                  · exact h
                exact Finset.mem_inter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hniA] using h1⟩,
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hniA] using h2⟩⟩
          rw [← hbij, hcard1]
        -- Key property 2: splicing z₂ into p₁'s run gives M.Accepts (a_mix # b_mix)!
        let w₁ := subsetToBits p₁.1 ++ [2] ++ subsetToBits p₁.2
        let w₂ := subsetToBits p₂.1 ++ [2] ++ subsetToBits p₂.2
        let w_mix := subsetToBits a_mix ++ [2] ++ subsetToBits b_mix
        let z₂ := (endmarked w₂).drop pos.1.val |>.take pos.2.val
        have hz₂_run : StackRun M lbl.1 lbl.2.1.1 z₂ lbl.2.2 := by
          have := hrunOf p₂ hp₂G
          rw [hpos₂, hlbl₂] at this; exact this
        have hspl_run : StackRun M M.start [M.bottom]
            (hpreOf p₁ hp₁G ++ z₂ ++ hsufOf p₁ hp₁G) none := by
          have := hsplOf p₁ hp₁G z₂
          rw [hlbl₁] at this; exact this hz₂_run
        have hmix_pref : hpreOf p₁ hp₁G ++ z₂ ++ hsufOf p₁ hp₁G <+: endmarked w_mix := by
          have hpref₁ := hprefOf p₁ hp₁G
          rw [hpos₁] at hpref₁
          have hpre_len : (hpreOf p₁ hp₁G).length = pos.1.val := by
            have := hpreLenOf p₁ hp₁G; rw [hpos₁] at this; exact this
          have hz₂_len : z₂.length = pos.2.val := by
            simp only [z₂, List.length_take, List.length_drop, length_endmarked,
              w₂, List.length_append, length_subsetToBits, List.length_singleton]
            omega
          have hlen_le : (hpreOf p₁ hp₁G ++ z₂ ++ hsufOf p₁ hp₁G).length ≤
            (endmarked w_mix).length := by
            have h1 := hpref₁.length_le
            simp only [List.length_append, List.length_take, List.length_drop, length_endmarked,
              w_mix, length_subsetToBits, List.length_singleton] at h1 ⊢
            omega
          -- Check equality at every index t < (u_pre ++ z₂ ++ u_suf).length!
          refine List.prefix_iff_getElem?.mpr fun t ht ↦ ?_
          have ht_mix : t < (endmarked w_mix).length := lt_of_lt_of_le ht hlen_le
          rw [List.getElem?_eq_getElem ht_mix]
          congr 1
          symm
          have hend_get : ∀ (a b : Finset (Fin n)) (k : ℕ) (hk : k < 2 * n + 3),
              (endmarked (subsetToBits a ++ [2] ++ subsetToBits b))[k]'(by
                simp only [length_endmarked, List.length_append, length_subsetToBits,
                  List.length_singleton]
                omega) =
              if k = 0 then Endmarked.left
              else if h1 : k < n + 1 then
                Endmarked.sym (if (⟨k - 1, by omega⟩ : Fin n) ∈ a then 1 else 0)
              else if k = n + 1 then Endmarked.sym 2
              else if h2 : k < 2 * n + 2 then
                Endmarked.sym (if (⟨k - (n + 2), by omega⟩ : Fin n) ∈ b then 1 else 0)
              else Endmarked.right := by
            intro a b k hk
            simp only [endmarked_eq_cons, List.map_append, List.append_assoc, List.map_cons,
              List.singleton_append]
            cases k with
            | zero => simp
            | succ k' =>
              simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
              by_cases h1 : k' < n
              · have hk1 : k' + 1 < n + 1 := by omega
                rw [List.getElem_append_left (by simp [length_subsetToBits, h1]),
                  List.getElem_map, getElem_subsetToBits (hi := h1)]
                simp [hk1]
              · rw [List.getElem_append_right (by
                  simp only [List.length_map, length_subsetToBits]; omega)]
                simp only [List.length_map, length_subsetToBits]
                have h1' : ¬ (k' + 1 < n + 1) := by omega
                simp only [h1', ↓reduceDIte]
                by_cases hk'n : k' = n
                · subst hk'n; simp
                · have hidx : k' - n = (k' - n - 1) + 1 := by omega
                  let m := k' - n - 1
                  have hget_cons : ∀ (l : List (Endmarked (Fin 3))) (i j : ℕ)
                      (hi : i < (Endmarked.sym 2 :: l).length) (hij : i = j + 1),
                      (Endmarked.sym 2 :: l)[i]'hi =
                        l[j]'(by simp only [List.length_cons] at hi; omega) := by
                    intro l i j hi hij; subst hij; rfl
                  have hrew : (Endmarked.sym 2 ::
                      (subsetToBits b).map Endmarked.sym ++ [Endmarked.right])[k' - n]'(by
                        simp only [List.length_append, List.length_cons, List.length_map,
                          length_subsetToBits]
                        omega) =
                      ((subsetToBits b).map Endmarked.sym ++ [Endmarked.right])[m]'(by
                        simp only [List.length_append, List.length_map, length_subsetToBits,
                          List.length_singleton, m]
                        omega) := by
                    simp only [List.cons_append]
                    exact hget_cons _ _ _ _ hidx
                  rw [hrew]
                  have hne1 : k' + 1 ≠ n + 1 := by omega
                  simp only [hne1, ↓reduceIte]
                  by_cases h2 : m < n
                  · have hk2 : k' + 1 < 2 * n + 2 := by omega
                    rw [List.getElem_append_left (by simp [length_subsetToBits, h2]),
                      List.getElem_map, getElem_subsetToBits (hi := h2)]
                    have hm_eq : k' + 1 - (n + 2) = m := by omega
                    simp [hk2, hm_eq]
                  · rw [List.getElem_append_right (by
                      simp only [List.length_map, length_subsetToBits]; omega)]
                    simp only [List.length_map, length_subsetToBits]
                    have h2' : ¬ (k' + 1 < 2 * n + 2) := by omega
                    have hm_eq : m - n = 0 := by omega
                    simp [h2', hm_eq]
          -- Also relate (hpre ++ z₂ ++ hsuf)[t] to endmarked w₂ (if in [p, p+len)) or endmarked w₁
          -- (else)!
          have ht_w1 : t < 2 * n + 3 := by
            have := ht_mix
            simp only [length_endmarked, List.length_append, w_mix, length_subsetToBits,
              List.length_singleton] at this
            omega
          have hproj_eq : p₁.1 ∩ Inon = p₂.1 ∩ Inon ∧ p₁.2 ∩ Inon = p₂.2 ∩ Inon :=
            Prod.mk.inj (hproj₁.trans hproj₂.symm)
          have hmem_a_eq : ∀ i : Fin n, i ∈ Inon → (i ∈ p₁.1 ↔ i ∈ p₂.1) := fun i hi ↦ by
            have : i ∈ p₁.1 ∩ Inon ↔ i ∈ p₂.1 ∩ Inon := by rw [hproj_eq.1]
            simpa [hi] using this
          have hmem_b_eq : ∀ i : Fin n, i ∈ Inon → (i ∈ p₁.2 ↔ i ∈ p₂.2) := fun i hi ↦ by
            have : i ∈ p₁.2 ∩ Inon ↔ i ∈ p₂.2 ∩ Inon := by rw [hproj_eq.2]
            simpa [hi] using this
          by_cases htin : pos.1.val ≤ t ∧ t < pos.1.val + pos.2.val
          · -- Inside [p, p + len): LHS = (endmarked w₂)[t], RHS = (endmarked w_mix)[t].
            have hLHS : (hpreOf p₁ hp₁G ++ z₂ ++ hsufOf p₁ hp₁G)[t]'ht = (endmarked w₂)[t]'(by
                simp only [length_endmarked, List.length_append, w₂, length_subsetToBits,
                  List.length_singleton]
                omega) := by
              rw [List.getElem_append_left (by
                  simp only [List.length_append, hpre_len, hz₂_len]; omega),
                List.getElem_append_right (by omega)]
              simp only [z₂, hpre_len, List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [hLHS, hend_get p₂.1 p₂.2 t ht_w1, hend_get a_mix b_mix t ht_w1]
            by_cases h0 : t = 0
            · simp only [h0, ↓reduceIte]
            · simp only [h0, ↓reduceIte]
              by_cases h1 : t < n + 1
              · simp only [h1, ↓reduceDIte]
                let i : Fin n := ⟨t - 1, by omega⟩
                have hi_in : pos.1.val ≤ 1 + i.val ∧ 1 + i.val < pos.1.val + pos.2.val := by
                  simp only [i]; omega
                have hiff : i ∈ p₂.1 ↔ i ∈ a_mix := by
                  by_cases h2' : pos.1.val ≤ n + 2 + i.val ∧
                      n + 2 + i.val < pos.1.val + pos.2.val
                  · have hiN : i ∈ Inon := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                      by intro hI; have hne := (Finset.mem_filter.mp hI).2
                         simp [hi_in, h2'] at hne⟩
                    have hniA : i ∉ Asep :=
                      fun hA ↦ (Finset.mem_sdiff.mp hiN).2 (Finset.mem_filter.mp hA).1
                    have hniB : i ∉ Bsep :=
                      fun hB ↦ (Finset.mem_sdiff.mp hiN).2 (Finset.mem_filter.mp hB).1
                    simp [a_mix, hiN, hniA, hniB, hmem_a_eq i hiN]
                  · have hiI : i ∈ Isep :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi_in, h2']⟩
                    have hiB : i ∈ Bsep := Finset.mem_filter.mpr ⟨hiI, hi_in⟩
                    have hniN : i ∉ Inon := fun hN ↦ (Finset.mem_sdiff.mp hN).2 hiI
                    have hniA : i ∉ Asep := fun hA ↦ h2' (Finset.mem_filter.mp hA).2
                    simp [a_mix, hniN, hniA, hiB]
                simp only [show (⟨t - 1, by omega⟩ : Fin n) = i from rfl, hiff]
              · simp only [h1, ↓reduceDIte]
                by_cases hn1 : t = n + 1
                · simp only [hn1, ↓reduceIte]
                · simp only [hn1, ↓reduceIte]
                  by_cases h2 : t < 2 * n + 2
                  · simp only [h2, ↓reduceDIte]
                    let i : Fin n := ⟨t - (n + 2), by omega⟩
                    have hi_in : pos.1.val ≤ n + 2 + i.val ∧
                        n + 2 + i.val < pos.1.val + pos.2.val := by
                      simp only [i]; omega
                    have hiff : i ∈ p₂.2 ↔ i ∈ b_mix := by
                      by_cases h1' : pos.1.val ≤ 1 + i.val ∧ 1 + i.val < pos.1.val + pos.2.val
                      · have hiN : i ∈ Inon := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                          by intro hI; have hne := (Finset.mem_filter.mp hI).2
                             simp [h1', hi_in] at hne⟩
                        have hniA : i ∉ Asep :=
                          fun hA ↦ (Finset.mem_sdiff.mp hiN).2 (Finset.mem_filter.mp hA).1
                        have hniB : i ∉ Bsep :=
                          fun hB ↦ (Finset.mem_sdiff.mp hiN).2 (Finset.mem_filter.mp hB).1
                        simp [b_mix, hiN, hniA, hniB, hmem_b_eq i hiN]
                      · have hiI : i ∈ Isep :=
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1', hi_in]⟩
                        have hiA : i ∈ Asep := Finset.mem_filter.mpr ⟨hiI, hi_in⟩
                        have hniN : i ∉ Inon := fun hN ↦ (Finset.mem_sdiff.mp hN).2 hiI
                        have hniB : i ∉ Bsep := fun hB ↦ h1' (Finset.mem_filter.mp hB).2
                        simp [b_mix, hniN, hiA, hniB]
                    simp only [show (⟨t - (n + 2), by omega⟩ : Fin n) = i from rfl, hiff]
                  · simp only [h2, ↓reduceDIte]
          · -- Outside [p, p + len): LHS = (endmarked w₁)[t], RHS = (endmarked w_mix)[t].
            have hLHS : (hpreOf p₁ hp₁G ++ z₂ ++ hsufOf p₁ hp₁G)[t]'ht = (endmarked w₁)[t]'(by
                simp only [length_endmarked, List.length_append, w₁, length_subsetToBits,
                  List.length_singleton]
                omega) := by
              have h1 := List.prefix_iff_getElem?.mp hpref₁ t (by
                simp only [List.length_append, List.length_take, List.length_drop, length_endmarked,
                  length_subsetToBits, List.length_singleton] at ht ⊢
                omega)
              rw [List.getElem?_eq_getElem (by
                simp only [length_endmarked, List.length_append, length_subsetToBits,
                  List.length_singleton]
                omega)] at h1
              rw [Option.some.inj h1]
              by_cases hlt : t < pos.1.val
              · rw [List.getElem_append_left (by
                    simp only [List.length_append, hpre_len, hz₂_len]; omega),
                  List.getElem_append_left (by omega),
                  List.getElem_append_left (by simp only [List.length_append, hpre_len]; omega),
                  List.getElem_append_left (by omega)]
              · have hge : pos.1.val + pos.2.val ≤ t := by omega
                rw [List.getElem_append_right (by
                    simp only [List.length_append, hpre_len, hz₂_len]; omega),
                  List.getElem_append_right (by
                    simp only [List.length_append, hpre_len, List.length_take, List.length_drop,
                      length_endmarked, length_subsetToBits, List.length_singleton]
                    omega)]
                congr 1
                simp only [List.length_append, hpre_len, hz₂_len, List.length_take,
                  List.length_drop, length_endmarked, length_subsetToBits, List.length_singleton]
                omega
            rw [hLHS, hend_get p₁.1 p₁.2 t ht_w1, hend_get a_mix b_mix t ht_w1]
            by_cases h0 : t = 0
            · simp only [h0, ↓reduceIte]
            · simp only [h0, ↓reduceIte]
              by_cases h1 : t < n + 1
              · simp only [h1, ↓reduceDIte]
                let i : Fin n := ⟨t - 1, by omega⟩
                have hi_out : ¬ (pos.1.val ≤ 1 + i.val ∧ 1 + i.val < pos.1.val + pos.2.val) := by
                  simp only [i]; omega
                have hiff : i ∈ p₁.1 ↔ i ∈ a_mix := by
                  by_cases h2' : pos.1.val ≤ n + 2 + i.val ∧
                      n + 2 + i.val < pos.1.val + pos.2.val
                  · have hiI : i ∈ Isep :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi_out, h2']⟩
                    have hiA : i ∈ Asep := Finset.mem_filter.mpr ⟨hiI, h2'⟩
                    have hniN : i ∉ Inon := fun hN ↦ (Finset.mem_sdiff.mp hN).2 hiI
                    have hniB : i ∉ Bsep := fun hB ↦ hi_out (Finset.mem_filter.mp hB).2
                    simp [a_mix, hniN, hiA, hniB]
                  · have hiN : i ∈ Inon := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                      by intro hI; have hne := (Finset.mem_filter.mp hI).2
                         simp [hi_out, h2'] at hne⟩
                    have hniA : i ∉ Asep := fun hA ↦ h2' (Finset.mem_filter.mp hA).2
                    have hniB : i ∉ Bsep := fun hB ↦ hi_out (Finset.mem_filter.mp hB).2
                    simp [a_mix, hiN, hniA, hniB]
                simp only [show (⟨t - 1, by omega⟩ : Fin n) = i from rfl, hiff]
              · simp only [h1, ↓reduceDIte]
                by_cases hn1 : t = n + 1
                · simp only [hn1, ↓reduceIte]
                · simp only [hn1, ↓reduceIte]
                  by_cases h2 : t < 2 * n + 2
                  · simp only [h2, ↓reduceDIte]
                    let i : Fin n := ⟨t - (n + 2), by omega⟩
                    have hi_out : ¬ (pos.1.val ≤ n + 2 + i.val ∧
                        n + 2 + i.val < pos.1.val + pos.2.val) := by
                      simp only [i]; omega
                    have hiff : i ∈ p₁.2 ↔ i ∈ b_mix := by
                      by_cases h1' : pos.1.val ≤ 1 + i.val ∧ 1 + i.val < pos.1.val + pos.2.val
                      · have hiI : i ∈ Isep :=
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1', hi_out]⟩
                        have hiB : i ∈ Bsep := Finset.mem_filter.mpr ⟨hiI, h1'⟩
                        have hniN : i ∉ Inon := fun hN ↦ (Finset.mem_sdiff.mp hN).2 hiI
                        have hniA : i ∉ Asep := fun hA ↦ hi_out (Finset.mem_filter.mp hA).2
                        simp [b_mix, hniN, hniA, hiB]
                      · have hiN : i ∈ Inon := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                          by intro hI; have hne := (Finset.mem_filter.mp hI).2
                             simp [h1', hi_out] at hne⟩
                        have hniA : i ∉ Asep := fun hA ↦ hi_out (Finset.mem_filter.mp hA).2
                        have hniB : i ∉ Bsep := fun hB ↦ h1' (Finset.mem_filter.mp hB).2
                        simp [b_mix, hiN, hniA, hniB]
                    simp only [show (⟨t - (n + 2), by omega⟩ : Fin n) = i from rfl, hiff]
                  · simp only [h2, ↓reduceDIte]
        rcases hmix_pref with ⟨rest_mix, hrest_mix⟩
        rcases stackRun_toSteps hspl_run [] rest_mix with ⟨q_acc, hq_acc, s', hst_mix⟩
        rw [hrest_mix, List.append_nil] at hst_mix
        have hacc_mix : M.Accepts w_mix :=
          ⟨q_acc, hq_acc, rest_mix, s', by rwa [OneNPDA.initial_eq_mk]⟩
        exact (hsol.2 w_mix ⟨a_mix, b_mix, rfl, hinter_card⟩).2 hacc_mix
      -- Map SubF injectively into PaperLib.CommunicationComplexity.disjointPairs X Y!
      have hinj : SubF.card ≤ (PaperLib.CommunicationComplexity.disjointPairs X Y).card := by
        refine Finset.card_le_card_of_injOn (fun p ↦ (sOut p, sIn p)) (fun p hp ↦ ?_)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        · rw [Finset.mem_coe, PaperLib.CommunicationComplexity.mem_disjointPairs]
          have hp' : p ∈ SubF := Finset.mem_coe.mp hp
          refine ⟨Finset.mem_image_of_mem _ hp', Finset.mem_image_of_mem _ hp', ?_⟩
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          have hpG := (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).1
          have hd := (Finset.mem_filter.mp hpG).2.1
          dsimp only at h1 h2
          split_ifs at h1 h2
          · exact Finset.disjoint_left.mp hd h1 h2
          · exact Finset.disjoint_left.mp hd h2 h1
        · have hproj₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
          have hproj₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
          have hpeq := hproj₁.trans hproj₂.symm
          have hOut : sOut p₁ = sOut p₂ := (Prod.mk.inj heq).1
          have hIn : sIn p₁ = sIn p₂ := (Prod.mk.inj heq).2
          have hdisjAB : ∀ i, i ∈ Asep → i ∈ Bsep → False := fun i hA hB ↦ by
            have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
            simp [(Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hB).2] at hne
          apply Prod.ext <;> ext i
          · by_cases hiI : i ∈ Isep
            · have hAB : i ∈ Asep ∨ i ∈ Bsep := by
                have hne := (Finset.mem_filter.mp hiI).2
                simp only [Asep, Bsep, Finset.mem_filter, hiI, true_and]
                by_cases h1 : pos.1.val ≤ 1 + i.val ∧ 1 + i.val < pos.1.val + pos.2.val
                · exact Or.inr h1
                · by_cases h2 : pos.1.val ≤ n + 2 + i.val ∧
                    n + 2 + i.val < pos.1.val + pos.2.val
                  · exact Or.inl h2
                  · exfalso; exact hne (by simp [h1, h2])
              rcases hAB with hiA | hiB
              · have : eI ⟨i, hiI⟩ ∈ sOut p₁ ↔ eI ⟨i, hiI⟩ ∈ sOut p₂ := by rw [hOut]
                simpa [sOut, hiA] using this
              · have hniA : i ∉ Asep := fun hA ↦ hdisjAB i hA hiB
                have : eI ⟨i, hiI⟩ ∈ sIn p₁ ↔ eI ⟨i, hiI⟩ ∈ sIn p₂ := by rw [hIn]
                simpa [sIn, hniA] using this
            · have hiN : i ∈ Inon := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiI⟩
              have : i ∈ p₁.1 ∩ Inon ↔ i ∈ p₂.1 ∩ Inon := by rw [(Prod.mk.inj hpeq).1]
              simpa [hiN] using this
          · by_cases hiI : i ∈ Isep
            · have hAB : i ∈ Asep ∨ i ∈ Bsep := by
                have hne := (Finset.mem_filter.mp hiI).2
                simp only [Asep, Bsep, Finset.mem_filter, hiI, true_and]
                by_cases h1 : pos.1.val ≤ 1 + i.val ∧ 1 + i.val < pos.1.val + pos.2.val
                · exact Or.inr h1
                · by_cases h2 : pos.1.val ≤ n + 2 + i.val ∧
                    n + 2 + i.val < pos.1.val + pos.2.val
                  · exact Or.inl h2
                  · exfalso; exact hne (by simp [h1, h2])
              rcases hAB with hiA | hiB
              · have : eI ⟨i, hiI⟩ ∈ sIn p₁ ↔ eI ⟨i, hiI⟩ ∈ sIn p₂ := by rw [hIn]
                simpa [sIn, hiA] using this
              · have hniA : i ∉ Asep := fun hA ↦ hdisjAB i hA hiB
                have : eI ⟨i, hiI⟩ ∈ sOut p₁ ↔ eI ⟨i, hiI⟩ ∈ sOut p₂ := by rw [hOut]
                simpa [sOut, hniA] using this
            · have hiN : i ∈ Inon := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiI⟩
              have : i ∈ p₁.2 ∩ Inon ↔ i ∈ p₂.2 ∩ Inon := by rw [(Prod.mk.inj hpeq).2]
              simpa [hiN] using this
      have hkw := PaperLib.CommunicationComplexity.card_disjointPairs_le_two_pow havoid
      rw [Fintype.card_fin] at hkw
      exact hinj.trans hkw
    have hsum_fib : Fib.card = ∑ q ∈ NonPairs, (Fib.filter fun p ↦ projNon p = q).card := by
      rw [← Finset.card_biUnion (by
        intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2))]
      congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hp ↦ ⟨projNon p, hmaps p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
    rw [hsum_fib]
    have hcard_Non : NonPairs.card = 3 ^ Inon.card := card_disjoint_pairs_subset Inon
    have hIsep_ge : n / 2 - 3 ≤ Isep.card :=
      card_separated_indices_ge' (by omega) hbd hlo hhi
    have hInon_eq : Inon.card = n - Isep.card := by
      simp [Inon, Finset.card_sdiff]
    have hstep1 : ∑ q ∈ NonPairs, (Fib.filter fun p ↦ projNon p = q).card ≤
        3 ^ Inon.card * 2 ^ Isep.card := by
      calc ∑ q ∈ NonPairs, (Fib.filter fun p ↦ projNon p = q).card
          ≤ ∑ _q ∈ NonPairs, 2 ^ Isep.card := Finset.sum_le_sum hsub_fib
        _ = NonPairs.card * 2 ^ Isep.card := by simp
        _ = 3 ^ Inon.card * 2 ^ Isep.card := by rw [hcard_Non]
    have hmono : 3 ^ (n - Isep.card) * 2 ^ Isep.card ≤
        3 ^ (n - (n / 2 - 3)) * 2 ^ (n / 2 - 3) := by
      have hIsep_le : Isep.card ≤ n := by simpa using Finset.card_le_univ Isep
      let d := Isep.card - (n / 2 - 3)
      have h1 : Isep.card = (n / 2 - 3) + d := by omega
      have h2 : n - (n / 2 - 3) = (n - Isep.card) + d := by omega
      rw [h2, pow_add]
      conv_lhs => arg 2; rw [h1, pow_add]
      have h23 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by omega) d
      calc 3 ^ (n - Isep.card) * (2 ^ (n / 2 - 3) * 2 ^ d)
          = (3 ^ (n - Isep.card) * 2 ^ (n / 2 - 3)) * 2 ^ d := by ring
        _ ≤ (3 ^ (n - Isep.card) * 2 ^ (n / 2 - 3)) * 3 ^ d := Nat.mul_le_mul_left _ h23
        _ = 3 ^ (n - Isep.card) * 3 ^ d * 2 ^ (n / 2 - 3) := by ring
    rw [hInon_eq] at hstep1
    exact hstep1.trans hmono
  -- Sum over all (pos, lbl) ∈ Pos ×ˢ Label:
  let ValidPos : Finset Pos := Finset.univ.filter fun pos ↦
    n / 2 ≤ pos.2.val ∧ pos.2.val ≤ n + n / 2 ∧ pos.1.val + pos.2.val ≤ 2 * n + 3
  have hcover_good : Good.card ≤
      ∑ pl ∈ ValidPos ×ˢ (Finset.univ : Finset Label),
        (Good.filter fun p ↦ ∃ hp : p ∈ Good, posOf p hp = pl.1 ∧ lblOf p hp = pl.2).card := by
    rw [← Finset.card_biUnion (by
      intro x _ y _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases (Finset.mem_filter.mp hp1).2 with ⟨hpG, h1, h2⟩
      rcases (Finset.mem_filter.mp hp2).2 with ⟨_, h3, h4⟩
      exact hne (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4)))]
    refine Finset.card_le_card fun p hp ↦ ?_
    refine Finset.mem_biUnion.mpr ⟨(posOf p hp, lblOf p hp),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hloOf p hp, hhiOf p hp, hbdOf p hp⟩, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨hp, hp, rfl, rfl⟩⟩
  have hbound_good : Good.card ≤
      (2 * n + 4) ^ 2 * (2 * (M.ssc + 1) ^ 2) * (3 ^ (n - (n / 2 - 3)) * 2 ^ (n / 2 - 3)) := by
    calc Good.card
        ≤ ∑ pl ∈ ValidPos ×ˢ (Finset.univ : Finset Label),
            (3 ^ (n - (n / 2 - 3)) * 2 ^ (n / 2 - 3)) :=
          hcover_good.trans (Finset.sum_le_sum fun pl hpl ↦ by
            rcases Finset.mem_filter.mp (Finset.mem_product.mp hpl).1 with ⟨_, hlo, hhi, hbd⟩
            exact hfiber pl.1 pl.2 hlo hhi hbd)
      _ = (ValidPos.card * Fintype.card Label) * (3 ^ (n - (n / 2 - 3)) * 2 ^ (n / 2 - 3)) := by
          simp [Finset.card_product]
      _ ≤ ((2 * n + 4) ^ 2 * (2 * (M.ssc + 1) ^ 2)) *
            (3 ^ (n - (n / 2 - 3)) * 2 ^ (n / 2 - 3)) := by
          have hV : ValidPos.card ≤ (2 * n + 4) ^ 2 := by
            calc ValidPos.card ≤ (Finset.univ : Finset Pos).card := Finset.card_le_univ _
              _ = (2 * n + 4) ^ 2 := by simp [Pos, Fintype.card_prod, sq]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hV hcard_label)
      _ = (2 * n + 4) ^ 2 * (2 * (M.ssc + 1) ^ 2) *
            (3 ^ (n - (n / 2 - 3)) * 2 ^ (n / 2 - 3)) := by ring
  -- Combine with 3^n - 2^n ≤ Good.card and cancel 3^n!
  have h23 : 2 * 2 ^ n ≤ 3 ^ n := by
    have hbase : 2 * 2 ^ 2 ≤ 3 ^ 2 := by norm_num
    have hstep : ∀ k : ℕ, 2 * 2 ^ (k + 2) ≤ 3 ^ (k + 2) := by
      intro k
      induction k with
      | zero => exact hbase
      | succ k ihk =>
        have h1 : 2 * 2 ^ (k + 1 + 2) = 2 * (2 * 2 ^ (k + 2)) := by ring
        have h2 : 3 ^ (k + 1 + 2) = 3 * 3 ^ (k + 2) := by ring
        omega
    have := hstep (n - 2)
    have hne2 : n - 2 + 2 = n := by omega
    rwa [hne2] at this
  have h3n_le : 3 ^ n ≤ 2 * Good.card := by omega
  have hmul3 : 3 ^ n * 3 ^ (n / 2 - 3) ≤
      4 * (2 * n + 4) ^ 2 * (M.ssc + 1) ^ 2 * (3 ^ n * 2 ^ (n / 2 - 3)) := by
    have hpow_eq : 3 ^ (n - (n / 2 - 3)) * 3 ^ (n / 2 - 3) = 3 ^ n := by
      rw [← pow_add]; congr 1; omega
    calc 3 ^ n * 3 ^ (n / 2 - 3)
        ≤ (2 * Good.card) * 3 ^ (n / 2 - 3) := Nat.mul_le_mul_right _ h3n_le
      _ ≤ (2 * ((2 * n + 4) ^ 2 * (2 * (M.ssc + 1) ^ 2) *
            (3 ^ (n - (n / 2 - 3)) * 2 ^ (n / 2 - 3)))) * 3 ^ (n / 2 - 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hbound_good)
      _ = 4 * (2 * n + 4) ^ 2 * (M.ssc + 1) ^ 2 *
            ((3 ^ (n - (n / 2 - 3)) * 3 ^ (n / 2 - 3)) * 2 ^ (n / 2 - 3)) := by ring
      _ = 4 * (2 * n + 4) ^ 2 * (M.ssc + 1) ^ 2 * (3 ^ n * 2 ^ (n / 2 - 3)) := by rw [hpow_eq]
  have h3pos : 0 < 3 ^ n := pow_pos (by norm_num) n
  have hmul3' : 3 ^ n * 3 ^ (n / 2 - 3) ≤
      3 ^ n * (4 * (2 * n + 4) ^ 2 * (M.ssc + 1) ^ 2 * 2 ^ (n / 2 - 3)) := by
    calc 3 ^ n * 3 ^ (n / 2 - 3)
        ≤ 4 * (2 * n + 4) ^ 2 * (M.ssc + 1) ^ 2 * (3 ^ n * 2 ^ (n / 2 - 3)) := hmul3
      _ = 3 ^ n * (4 * (2 * n + 4) ^ 2 * (M.ssc + 1) ^ 2 * 2 ^ (n / 2 - 3)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul3' h3pos

private lemma exists_poly_lt_three_div_two_pow_pda (p : Polynomial ℕ) :
    ∃ n : ℕ, p.eval n * 2 ^ n < 3 ^ n := by
  have hpoly : ∃ C d : ℕ, ∀ n : ℕ, p.eval n ≤ C * (n + 1) ^ d := by
    let d := p.natDegree
    refine ⟨(Finset.range (d + 1)).sum (fun i ↦ p.coeff i), d, fun n ↦ ?_⟩
    rw [Polynomial.eval_eq_sum_range]
    calc ∑ i ∈ Finset.range (d + 1), p.coeff i * n ^ i
        ≤ ∑ i ∈ Finset.range (d + 1), p.coeff i * (n + 1) ^ d := by
          refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ ?_
          have hlt : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
            (Nat.pow_le_pow_right (Nat.succ_pos n) hlt)
      _ = (∑ i ∈ Finset.range (d + 1), p.coeff i) * (n + 1) ^ d := (Finset.sum_mul _ _ _).symm
  have hpow2 : ∀ (e K : ℕ), ∃ k : ℕ, K * (2 * k + 1) ^ e < 2 ^ k := by
    intro e
    induction e with
    | zero => intro K; exact ⟨K, by simpa using Nat.lt_two_pow_self⟩
    | succ e ihe =>
      intro K
      obtain ⟨m, hm⟩ := ihe (K * 2 ^ (e + 2))
      refine ⟨2 * m, ?_⟩
      have hlin : 2 * m + 1 ≤ 2 ^ (m + 1) := by
        clear hm
        induction m with
        | zero => norm_num
        | succ t iht =>
          have : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by ring
          omega
      have hstep : K * (2 * (2 * m) + 1) ^ (e + 1) ≤
        (K * 2 ^ (e + 2)) * (2 * m + 1) ^ e * 2 ^ m := by
        calc K * (2 * (2 * m) + 1) ^ (e + 1)
            ≤ K * (2 * (2 * m + 1)) ^ (e + 1) :=
              Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) _)
          _ = K * (2 ^ (e + 1) * (2 * m + 1) ^ e * (2 * m + 1)) := by rw [mul_pow]; ring
          _ ≤ K * (2 ^ (e + 1) * (2 * m + 1) ^ e * 2 ^ (m + 1)) :=
              Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ hlin)
          _ = (K * 2 ^ (e + 2)) * (2 * m + 1) ^ e * 2 ^ m := by ring
      have hlt : (K * 2 ^ (e + 2)) * (2 * m + 1) ^ e * 2 ^ m < 2 ^ m * 2 ^ m :=
        Nat.mul_lt_mul_of_pos_right hm (pow_pos (by norm_num) m)
      have h2m : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
      omega
  rcases hpoly with ⟨C, d, hCd⟩
  obtain ⟨k, hk⟩ := hpow2 d C
  refine ⟨2 * k, ?_⟩
  have h1 : C * (2 * k + 1) ^ d * 4 ^ k < 2 ^ k * 4 ^ k :=
    Nat.mul_lt_mul_of_pos_right hk (pow_pos (by norm_num) k)
  have h2 : 2 ^ k * 4 ^ k = 8 ^ k := by rw [← mul_pow]; norm_num
  have h3 : 8 ^ k ≤ 9 ^ k := Nat.pow_le_pow_left (by omega) k
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have h5 : 9 ^ k = 3 ^ (2 * k) := by rw [pow_mul]; norm_num
  have h6 := hCd (2 * k)
  have h7 := Nat.mul_le_mul_right (2 ^ (2 * k)) h6
  calc p.eval (2 * k) * 2 ^ (2 * k)
      ≤ C * (2 * k + 1) ^ d * 2 ^ (2 * k) := h7
    _ = C * (2 * k + 1) ^ d * 4 ^ k := by rw [h4]
    _ < 2 ^ k * 4 ^ k := h1
    _ = 8 ^ k := h2
    _ ≤ 9 ^ k := h3
    _ = 3 ^ (2 * k) := h5

/-- `coFamily uniqueInterFamily ∉ 1DPD` (and hence `uniqueInterFamily ∉ 1DPD`). -/
theorem co_uniqueInterFamily_not_mem_Class1DPD :
    coFamily uniqueInterFamily ∉ Class1DPD (Fin 3) := by
  rintro ⟨p, M, hssc, _, hsol⟩
  -- Define polynomial Q(m) = 4 * (4m + 16)^2 * (p(2m + 6) + 1)^2 so for n = 2m + 6 (m ≥ 3),
  -- n / 2 - 3 = m and n ≥ 12!
  let Lin : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 6
  let Pbig : Polynomial ℕ :=
    Polynomial.C 4 * (Polynomial.C 2 * Lin + Polynomial.C 4) ^ 2 *
      (p.comp Lin + Polynomial.C 1) ^ 2
  obtain ⟨m, hm⟩ := exists_poly_lt_three_div_two_pow_pda (Pbig.comp (Polynomial.X + Polynomial.C 3))
  let m' := m + 3
  let n := 2 * m' + 6
  have hn12 : 12 ≤ n := by omega
  have hlow := dpda_ssc_lower_bound_uniqueInter hn12 (hsol n)
  have hm_eq : n / 2 - 3 = m' := by omega
  rw [hm_eq] at hlow
  have hP_le : 4 * (2 * n + 4) ^ 2 * ((M n).ssc + 1) ^ 2 ≤ Pbig.eval m' := by
    simp only [Pbig, Lin, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
    have h1 := hssc n
    have h2 : (M n).ssc + 1 ≤ p.eval (2 * m' + 6) + 1 := Nat.add_le_add_right h1 1
    have h3 : ((M n).ssc + 1) ^ 2 ≤ (p.eval (2 * m' + 6) + 1) ^ 2 := Nat.pow_le_pow_left h2 2
    exact Nat.mul_le_mul_left _ h3
  have hlow' : 3 ^ m' ≤ Pbig.eval m' * 2 ^ m' :=
    hlow.trans (Nat.mul_le_mul_right _ hP_le)
  -- Compare with hm: (Pbig.comp (X + 3)).eval m * 2^m < 3^m, so Pbig.eval m' * 2^m' < 3^m'
  -- Wait: multiplying by 2^3 / 3^3 makes LHS smaller than RHS!
  have hm_eval : (Pbig.comp (Polynomial.X + Polynomial.C 3)).eval m = Pbig.eval m' := by
    simp [m', Polynomial.eval_comp]
  rw [hm_eval] at hm
  have hlt_m' : Pbig.eval m' * 2 ^ m' < 3 ^ m' := by
    have h1 : Pbig.eval m' * 2 ^ m' = (Pbig.eval m' * 2 ^ m) * 8 := by
      simp only [m', pow_add]; ring
    have h2 : 3 ^ m' = 3 ^ m * 27 := by simp only [m', pow_add]; ring
    have h3 : (Pbig.eval m' * 2 ^ m) * 8 < 3 ^ m * 8 := Nat.mul_lt_mul_of_pos_right hm (by norm_num)
    omega
  omega

end Papers.arxiv_2310_18965
