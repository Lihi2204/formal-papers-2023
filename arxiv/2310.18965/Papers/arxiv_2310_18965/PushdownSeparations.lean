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

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2310_18965.AutomataNormalForms
import Papers.arxiv_2310_18965.CountingClasses
import Papers.arxiv_2310_18965.ParityAndProbabilistic
import Papers.arxiv_2310_18965.PushdownStackRun
import Papers.arxiv_2310_18965.UniqueDisjointnessSep

/-!
# Section 5 (Part 2): Theorem 5.1, Corollary 5.2, and Lemma 5.3

This module completes Section 5 of `arXiv:2310.18965v1`:

* Constant-size 1-turn 1dpda `revIpDPDA` solving reversed inner product mod 2 (`revIpMod2Family`).
* **Theorem 5.1 (`theorem_5_1_onedpd_separation`)**: `(1) 1U ⊈ 1DPD` and `(2) 1DPD ⊈ 1P`.
* **Corollary 5.2 (`corollary_5_2_1t1dpd_not_sub_1p`)**: `1t1DPD ⊈ 1P`.
* **Lemma 5.3 (`lemma_5_3_onen_vs_onenpd`)**: `1N ⊊ 1NPD`.
-/

public section

open Finset

namespace Papers.arxiv_2310_18965

/-! ### 1. Complementation of `1DPD` -/

/-- Flip accepting and rejecting states of a `OneNPDA`. -/
@[expose] def OneNPDA.flip {Sym : Type*} (M : OneNPDA Sym) : OneNPDA Sym where
  numStates := M.numStates
  numStack := M.numStack
  pushBound := M.pushBound
  start := M.start
  bottom := M.bottom
  acc := M.rej
  rej := M.acc
  disjoint_acc_rej := M.disjoint_acc_rej.symm
  delta := M.delta
  delta_push_le := M.delta_push_le

/-- Map a configuration of `M` to the corresponding configuration of `M.flip`. -/
@[expose] def OneNPDA.Config.flip {Sym : Type*} {M : OneNPDA Sym} (c : M.Config) :
    M.flip.Config :=
  ⟨c.state, c.input, c.stack⟩

lemma OneNPDA.ssc_flip {Sym : Type*} (M : OneNPDA Sym) : M.flip.ssc = M.ssc := by
  rw [M.flip.ssc_eq, M.ssc_eq]; rfl

lemma OneNPDA.steps_flip_iff {Sym : Type*} (M : OneNPDA Sym) (c d : Config M) :
    M.flip.Steps c.flip d.flip ↔ M.Steps c d := by
  constructor
  · intro h
    have haux : ∀ c' d' : Config M.flip, M.flip.Steps c' d' →
        M.Steps ⟨c'.state, c'.input, c'.stack⟩ ⟨d'.state, d'.input, d'.stack⟩ := by
      intro c' d' hst
      induction hst with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
        cases hs with
        | eps hqa hqr hm => exact Relation.ReflTransGen.tail ih (Step.eps hqr hqa hm)
        | sym hqa hqr hm => exact Relation.ReflTransGen.tail ih (Step.sym hqr hqa hm)
    exact haux _ _ h
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
      cases hs with
      | eps hqa hqr hm => exact Relation.ReflTransGen.tail ih (Step.eps hqr hqa hm)
      | sym hqa hqr hm => exact Relation.ReflTransGen.tail ih (Step.sym hqr hqa hm)

/-- `1DPD = co-1DPD`. -/
theorem Class1DPD_eq_coClass_Class1DPD {Sym : Type*} :
    Class1DPD Sym = coClass (Class1DPD Sym) := by
  have hsub : ∀ {L : PromiseFamily Sym}, L ∈ Class1DPD Sym → coFamily L ∈ Class1DPD Sym := by
    rintro L ⟨p, M, hssc, hdet, hsol⟩
    refine ⟨p, fun n ↦ (M n).flip, fun n ↦ by rw [OneNPDA.ssc_flip]; exact hssc n,
      fun n q hqa hqr σ γ ↦ (hdet n) q hqr hqa σ γ, fun n ↦ ?_⟩
    have hdet' : (M n).flip.IsDeterministic := fun q hqa hqr σ γ ↦ (hdet n) q hqr hqa σ γ
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases (hsol n).2 x hx with ⟨⟨q, hq, w, s, hst⟩, _⟩
      rw [OneNPDA.initial_eq_mk] at hst
      refine ⟨q, hq, w, s, ?_⟩
      rw [OneNPDA.initial_eq_mk]
      exact ((M n).steps_flip_iff ⟨_, _, _⟩ ⟨q, w, s⟩).mpr hst
    · have hrej : (M n).flip.Rejects x := by
        rcases (hsol n).1 x hx with ⟨q, hq, w, s, hst⟩
        rw [OneNPDA.initial_eq_mk] at hst
        refine ⟨q, hq, w, s, ?_⟩
        rw [OneNPDA.initial_eq_mk]
        exact ((M n).steps_flip_iff ⟨_, _, _⟩ ⟨q, w, s⟩).mpr hst
      exact ⟨hrej, OneNPDA.not_accepts_of_rejects_det hdet' hrej⟩
  ext L
  exact ⟨fun h ↦ hsub h, fun h ↦ by simpa [mem_coClass_iff] using hsub h⟩

/-! ### 2. Constant-Size 1-Turn 1DPDA for Reversed Inner Product Mod 2 -/

/-- Reversed inner-product mod 2 promise family `L_⊙` over `Fin 3`:
yes-instances are `u^R # v` with `Odd |u ∩ v|`, no-instances have `Even |u ∩ v|`. -/
def revIpMod2Family : PromiseFamily (Fin 3) := fun n ↦
  { yes := { w | ∃ a b : Finset (Fin n),
        w = (subsetToBits a).reverse ++ [2] ++ subsetToBits b ∧ Odd (a ∩ b).card }
    no := { w | ∃ a b : Finset (Fin n),
        w = (subsetToBits a).reverse ++ [2] ++ subsetToBits b ∧ Even (a ∩ b).card }
    disjoint := by
      rw [Set.disjoint_left]
      rintro w ⟨a₁, b₁, hw1, hodd⟩ ⟨a₂, b₂, hw2, heven⟩
      have hlen : (subsetToBits a₁).reverse.length = (subsetToBits a₂).reverse.length := by
        simp [length_subsetToBits]
      have h := hw1.symm.trans hw2
      rw [List.append_assoc, List.append_assoc] at h
      have hp := List.append_inj h hlen
      have ha : a₁ = a₂ := by
        have hr := List.reverse_injective hp.1
        ext i
        have hi := congrArg (fun l : List (Fin 3) ↦ l[i.val]?) hr
        have hi1 : i.val < (subsetToBits a₁).length := by rw [length_subsetToBits]; exact i.isLt
        have hi2 : i.val < (subsetToBits a₂).length := by rw [length_subsetToBits]; exact i.isLt
        simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
          getElem_subsetToBits (hi := i.isLt), Option.some.injEq] at hi
        by_cases h1 : i ∈ a₁ <;> by_cases h2 : i ∈ a₂ <;> simp_all
      have hb : b₁ = b₂ := by
        ext i
        have h2eq : subsetToBits b₁ = subsetToBits b₂ := by simpa using (List.cons.inj hp.2).2
        have hi := congrArg (fun l : List (Fin 3) ↦ l[i.val]?) h2eq
        have hi1 : i.val < (subsetToBits b₁).length := by rw [length_subsetToBits]; exact i.isLt
        have hi2 : i.val < (subsetToBits b₂).length := by rw [length_subsetToBits]; exact i.isLt
        simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
          getElem_subsetToBits (hi := i.isLt), Option.some.injEq] at hi
        by_cases h1 : i ∈ b₁ <;> by_cases h2 : i ∈ b₂ <;> simp_all
      subst ha hb
      exact Nat.not_odd_iff_even.mpr heven hodd }

/-- Constant-size (`numStates = 6`, `numStack = 3`, `pushBound = 2`, `ssc = 78`) 1-turn 1dpda
solving `revIpMod2Family n` for every `n`.
States: `0 = init`, `1 = pushPhase`, `2 = popEven`, `3 = popOdd`, `4 = acc`, `5 = rej`.
Stack: `0 = ⊥`, `1 = pushed 0`, `2 = pushed 1`. -/
@[expose] def revIpDPDA : OneNPDA (Fin 3) where
  numStates := 6
  numStack := 3
  pushBound := 2
  start := 0
  bottom := 0
  acc := {4}
  rej := {5}
  disjoint_acc_rej := by decide
  delta := fun q a γ ↦
    match a with
    | none => ∅
    | some ch =>
      match q.val, ch, γ.val with
      | 0, .left, 0 => {(1, [0])}
      | 1, .sym (0 : Fin 3), _ => {(1, [1, γ])}
      | 1, .sym (1 : Fin 3), _ => {(1, [2, γ])}
      | 1, .sym (2 : Fin 3), _ => {(2, [γ])}
      | 2, .sym (0 : Fin 3), 1 => {(2, [])}
      | 2, .sym (0 : Fin 3), 2 => {(2, [])}
      | 2, .sym (1 : Fin 3), 1 => {(2, [])}
      | 2, .sym (1 : Fin 3), 2 => {(3, [])}
      | 2, .right, 0 => {(5, [0])}
      | 3, .sym (0 : Fin 3), 1 => {(3, [])}
      | 3, .sym (0 : Fin 3), 2 => {(3, [])}
      | 3, .sym (1 : Fin 3), 1 => {(3, [])}
      | 3, .sym (1 : Fin 3), 2 => {(2, [])}
      | 3, .right, 0 => {(4, [0])}
      | _, _, _ => {(5, [γ])}
  delta_push_le := by
    intro q a γ p w hm
    cases a with
    | none => simp at hm
    | some ch =>
      fin_cases q <;> cases ch with
      | left =>
        fin_cases γ <;> (refine (?_ : ∀ pr ∈ _, pr.2.length ≤ 2) (p, w) hm; decide)
      | right =>
        fin_cases γ <;> (refine (?_ : ∀ pr ∈ _, pr.2.length ≤ 2) (p, w) hm; decide)
      | sym c =>
        fin_cases c <;> fin_cases γ <;>
          (refine (?_ : ∀ pr ∈ _, pr.2.length ≤ 2) (p, w) hm; decide)

lemma revIpDPDA_isDeterministic : revIpDPDA.IsDeterministic := by
  intro q hqa hqr σ γ
  have h0 : (revIpDPDA.delta q none γ).card = 0 := by simp [revIpDPDA]
  rw [h0, add_zero]
  fin_cases q <;> cases σ with
  | left => fin_cases γ <;> decide
  | right => fin_cases γ <;> decide
  | sym c => fin_cases c <;> fin_cases γ <;> decide

lemma revIpDPDA_isOneTurn : revIpDPDA.IsOneTurn := by
  have hdelta_dec : ∀ (q : Fin 6) (γ : Fin 3),
      (∀ pr ∈ revIpDPDA.delta q (some .left) γ, pr.2.length < 1 → 2 ≤ pr.1.val) ∧
      (∀ pr ∈ revIpDPDA.delta q (some .right) γ, pr.2.length < 1 → 2 ≤ pr.1.val) ∧
      (∀ (c : Fin 3), ∀ pr ∈ revIpDPDA.delta q (some (.sym c)) γ,
        pr.2.length < 1 → 2 ≤ pr.1.val) := by decide
  have hdelta_closed : ∀ (q : Fin 6) (γ : Fin 3), 2 ≤ q.val →
      (∀ pr ∈ revIpDPDA.delta q (some .left) γ, 2 ≤ pr.1.val ∧ pr.2.length ≤ 1) ∧
      (∀ pr ∈ revIpDPDA.delta q (some .right) γ, 2 ≤ pr.1.val ∧ pr.2.length ≤ 1) ∧
      (∀ (c : Fin 3), ∀ pr ∈ revIpDPDA.delta q (some (.sym c)) γ,
        2 ≤ pr.1.val ∧ pr.2.length ≤ 1) := by decide
  -- Every step with `c₂.stack.length < c₁.stack.length` enters state ≥ 2,
  -- states ≥ 2 are closed under `Step`, and every step from state ≥ 2 has non-increasing stack.
  have hdec_ge2 : ∀ {c₁ c₂}, revIpDPDA.Step c₁ c₂ →
      c₂.stack.length < c₁.stack.length → 2 ≤ c₂.state.val := by
    intro c₁ c₂ hstep hlt
    cases hstep with
    | eps _ _ hm => exact absurd hm (Finset.notMem_empty _)
    | sym hqa hqr hm =>
      rename_i q a w γ tail p rep
      have hlt' : rep.length < 1 := by
        simp only [List.length_append, List.length_cons] at hlt; omega
      cases a with
      | left => exact (hdelta_dec q γ).1 (p, rep) hm hlt'
      | right => exact (hdelta_dec q γ).2.1 (p, rep) hm hlt'
      | sym c => exact (hdelta_dec q γ).2.2 c (p, rep) hm hlt'
  have hclosed : ∀ {c₁ c₂}, revIpDPDA.Step c₁ c₂ → 2 ≤ c₁.state.val →
      2 ≤ c₂.state.val ∧ c₂.stack.length ≤ c₁.stack.length := by
    intro c₁ c₂ hstep hge
    cases hstep with
    | eps _ _ hm => exact absurd hm (Finset.notMem_empty _)
    | sym hqa hqr hm =>
      rename_i q a w γ tail p rep
      have hpair : 2 ≤ p.val ∧ rep.length ≤ 1 := by
        cases a with
        | left => exact (hdelta_closed q γ hge).1 (p, rep) hm
        | right => exact (hdelta_closed q γ hge).2.1 (p, rep) hm
        | sym c => exact (hdelta_closed q γ hge).2.2 c (p, rep) hm
      exact ⟨hpair.1, by simp only [List.length_append, List.length_cons]; omega⟩
  have hsteps_ge2 : ∀ {c₁ c₂}, revIpDPDA.Steps c₁ c₂ → 2 ≤ c₁.state.val → 2 ≤ c₂.state.val := by
    intro c₁ c₂ hst hge
    induction hst with
    | refl => exact hge
    | tail _ hstep ih => exact (hclosed hstep ih).1
  intro x c₁ c₂ c₃ c₄ _ h12 h23 h34 hlt
  exact (hclosed h34 (hsteps_ge2 h23 (hdec_ge2 h12 hlt))).2

lemma revIpDPDA_solves (n : ℕ) : revIpDPDA.Solves (revIpMod2Family n) := by
  let encBit : Fin 3 → Fin 3 := fun c ↦ if c = 1 then 2 else 1
  let s0 : Fin revIpDPDA.numStates := (0 : Fin 6)
  let s1 : Fin revIpDPDA.numStates := (1 : Fin 6)
  let s2 : Fin revIpDPDA.numStates := (2 : Fin 6)
  let s3 : Fin revIpDPDA.numStates := (3 : Fin 6)
  let s4 : Fin revIpDPDA.numStates := (4 : Fin 6)
  let s5 : Fin revIpDPDA.numStates := (5 : Fin 6)
  let g0 : Fin revIpDPDA.numStack := (0 : Fin 3)
  have hpush : ∀ (u : List (Fin 3)) (rest : List (Endmarked (Fin 3)))
      (stk : List (Fin 3)) (hstk : stk ≠ []) (h2 : (2 : Fin 3) ∉ u),
      revIpDPDA.Steps ⟨s1, u.map Endmarked.sym ++ rest, stk⟩
        ⟨s1, rest, (u.reverse.map encBit) ++ stk⟩ := by
    intro u
    induction u with
    | nil => intro _ _ _ _; exact Relation.ReflTransGen.refl
    | cons c cs ih =>
      intro rest stk hstk h2
      obtain ⟨γ, tail, rfl⟩ := List.exists_cons_of_ne_nil hstk
      have hc2 : c ≠ 2 := fun h ↦ h2 (by simp [h])
      have hcs2 : (2 : Fin 3) ∉ cs := fun h ↦ h2 (by simp [h])
      simp only [List.map_cons, List.cons_append, List.reverse_cons, List.map_append,
        List.append_assoc]
      have hstep : revIpDPDA.Step ⟨s1, Endmarked.sym c :: (cs.map Endmarked.sym ++ rest), γ :: tail⟩
          ⟨s1, cs.map Endmarked.sym ++ rest, encBit c :: γ :: tail⟩ := by
        fin_cases c
        · refine OneNPDA.Step.sym (M := revIpDPDA) (rep := [encBit 0, γ]) ?_ ?_ ?_
          · change (1 : Fin 6) ∉ ({4} : Finset (Fin 6)); decide
          · change (1 : Fin 6) ∉ ({5} : Finset (Fin 6)); decide
          · fin_cases γ <;> decide
        · refine OneNPDA.Step.sym (M := revIpDPDA) (rep := [encBit 1, γ]) ?_ ?_ ?_
          · change (1 : Fin 6) ∉ ({4} : Finset (Fin 6)); decide
          · change (1 : Fin 6) ∉ ({5} : Finset (Fin 6)); decide
          · fin_cases γ <;> decide
        · exact absurd rfl hc2
      exact Relation.ReflTransGen.head hstep (ih rest (encBit c :: γ :: tail) (by simp) hcs2)
  have hpop : ∀ (l₁ l₂ : List (Fin 3)) (h01_1 : ∀ c ∈ l₁, c = 0 ∨ c = 1)
      (h01_2 : ∀ c ∈ l₂, c = 0 ∨ c = 1) (hlen : l₁.length = l₂.length)
      (par : Bool) (rest : List (Endmarked (Fin 3))) (tail : List (Fin 3)),
      let cnt := ((l₁.zip l₂).filter fun p ↦ p.1 = 1 ∧ p.2 = 1).length
      revIpDPDA.Steps ⟨if par then s3 else s2, l₂.map Endmarked.sym ++ rest, l₁.map encBit ++ tail⟩
        ⟨if xor par (decide (Odd cnt)) then s3 else s2, rest, tail⟩ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hlen par rest tail
      have hl2 : l₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst hl2
      dsimp only
      simp only [List.zip_nil_left, List.filter_nil, List.length_nil, Nat.not_odd_zero,
        decide_false, Bool.xor_false, List.map_nil, List.nil_append]
      exact Relation.ReflTransGen.refl
    | cons c₁ cs₁ ih =>
      intro l₂ h01_1 h01_2 hlen par rest tail
      cases l₂ with
      | nil => simp at hlen
      | cons c₂ cs₂ =>
        have hc1 := h01_1 c₁ (by simp)
        have hc2 := h01_2 c₂ (by simp)
        have hcs1 : ∀ c ∈ cs₁, c = 0 ∨ c = 1 := fun c hc ↦ h01_1 c (by simp [hc])
        have hcs2 : ∀ c ∈ cs₂, c = 0 ∨ c = 1 := fun c hc ↦ h01_2 c (by simp [hc])
        have hlen' : cs₁.length = cs₂.length := Nat.succ.inj hlen
        let par' : Bool := if c₁ = 1 ∧ c₂ = 1 then !par else par
        have hstep : revIpDPDA.Step
            ⟨if par then s3 else s2, Endmarked.sym c₂ :: (cs₂.map Endmarked.sym ++ rest),
              encBit c₁ :: (cs₁.map encBit ++ tail)⟩
            ⟨if par' then s3 else s2, cs₂.map Endmarked.sym ++ rest, cs₁.map encBit ++ tail⟩ := by
          rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> cases par <;>
            · refine OneNPDA.Step.sym (M := revIpDPDA) (rep := []) ?_ ?_ ?_
              · split_ifs <;> (change _ ∉ ({4} : Finset (Fin 6)); decide)
              · split_ifs <;> (change _ ∉ ({5} : Finset (Fin 6)); decide)
              · decide
        have hrest := ih cs₂ hcs1 hcs2 hlen' par' rest tail
        have hcnt_eq : xor par' (decide (Odd (((cs₁.zip cs₂).filter fun p ↦ p.1 = 1 ∧
          p.2 = 1).length))) =
            xor par (decide (Odd ((((c₁ :: cs₁).zip (c₂ :: cs₂)).filter fun p ↦ p.1 = 1 ∧
              p.2 = 1).length))) := by
          simp only [List.zip_cons_cons, List.filter_cons, par']
          by_cases h11 : c₁ = 1 ∧ c₂ = 1
          · simp only [h11, and_self, decide_true, ↓reduceIte, List.length_cons, Nat.odd_add_one]
            cases par <;> simp only [Bool.not_false, Bool.not_true, Bool.true_xor, Bool.false_xor,
              decide_not, Bool.not_not]
          · simp only [h11, decide_false, Bool.false_eq_true, ↓reduceIte]
        dsimp only at hrest ⊢
        rw [hcnt_eq] at hrest
        exact Relation.ReflTransGen.head hstep hrest
  have hrun_full : ∀ (a b : Finset (Fin n)),
      revIpDPDA.Steps (revIpDPDA.initial ((subsetToBits a).reverse ++ [2] ++ subsetToBits b))
        ⟨if Odd (a ∩ b).card then s4 else s5, [], [g0]⟩ := by
    intro a b
    have hend : endmarked ((subsetToBits a).reverse ++ [2] ++ subsetToBits b) =
        Endmarked.left :: ((subsetToBits a).reverse.map Endmarked.sym ++
          (Endmarked.sym 2 :: ((subsetToBits b).map Endmarked.sym ++ [Endmarked.right]))) := by
      simp [endmarked_eq_cons, List.map_append, List.append_assoc]
    rw [OneNPDA.initial_eq_mk, hend]
    let rest0 : List (Endmarked (Fin 3)) :=
      (subsetToBits a).reverse.map Endmarked.sym ++
        (Endmarked.sym 2 :: ((subsetToBits b).map Endmarked.sym ++ [Endmarked.right]))
    have h01 : revIpDPDA.Step ⟨s0, Endmarked.left :: rest0, [g0]⟩ ⟨s1, rest0, [g0]⟩ := by
      refine OneNPDA.Step.sym (rep := [g0]) ?_ ?_ ?_
      · change (0 : Fin 6) ∉ ({4} : Finset (Fin 6)); decide
      · change (0 : Fin 6) ∉ ({5} : Finset (Fin 6)); decide
      · decide
    have hno2r : (2 : Fin 3) ∉ (subsetToBits a).reverse := by
      simpa using two_notMem_subsetToBits a
    have hp1 := hpush (subsetToBits a).reverse
      (Endmarked.sym 2 :: ((subsetToBits b).map Endmarked.sym ++ [Endmarked.right])) [g0]
        (by simp) hno2r
    simp only [List.reverse_reverse] at hp1
    have hhash : revIpDPDA.Step
        ⟨s1, Endmarked.sym 2 :: ((subsetToBits b).map Endmarked.sym ++ [Endmarked.right]),
          (subsetToBits a).map encBit ++ [(0 : Fin 3)]⟩
        ⟨s2, (subsetToBits b).map Endmarked.sym ++ [Endmarked.right],
          (subsetToBits a).map encBit ++ [(0 : Fin 3)]⟩ := by
      cases h : (subsetToBits a).map encBit with
      | nil =>
        refine OneNPDA.Step.sym (M := revIpDPDA) (rep := [g0]) ?_ ?_ ?_
        · change (1 : Fin 6) ∉ ({4} : Finset (Fin 6)); decide
        · change (1 : Fin 6) ∉ ({5} : Finset (Fin 6)); decide
        · decide
      | cons γ tail =>
        refine OneNPDA.Step.sym (M := revIpDPDA) (rep := [γ]) ?_ ?_ ?_
        · change (1 : Fin 6) ∉ ({4} : Finset (Fin 6)); decide
        · change (1 : Fin 6) ∉ ({5} : Finset (Fin 6)); decide
        · fin_cases γ <;> decide
    have hp2 := hpop (subsetToBits a) (subsetToBits b)
      (fun c hc ↦ mem_subsetToBits_eq_zero_or_one a hc)
      (fun c hc ↦ mem_subsetToBits_eq_zero_or_one b hc)
      (by rw [length_subsetToBits, length_subsetToBits]) false [Endmarked.right] [g0]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, zip_subsetToBits_filter_card] at hp2
    have hfinal : revIpDPDA.Step
        ⟨if decide (Odd (a ∩ b).card) then s3 else s2, [Endmarked.right], [g0]⟩
        ⟨if Odd (a ∩ b).card then s4 else s5, [], [g0]⟩ := by
      by_cases ho : Odd (a ∩ b).card
      · simp only [ho, decide_true, ↓reduceIte]
        refine OneNPDA.Step.sym (rep := [g0]) ?_ ?_ ?_
        · change (3 : Fin 6) ∉ ({4} : Finset (Fin 6)); decide
        · change (3 : Fin 6) ∉ ({5} : Finset (Fin 6)); decide
        · decide
      · simp only [ho, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine OneNPDA.Step.sym (rep := [g0]) ?_ ?_ ?_
        · change (2 : Fin 6) ∉ ({4} : Finset (Fin 6)); decide
        · change (2 : Fin 6) ∉ ({5} : Finset (Fin 6)); decide
        · decide
    exact Relation.ReflTransGen.head h01
      (Relation.ReflTransGen.trans hp1
        (Relation.ReflTransGen.head hhash
          (Relation.ReflTransGen.trans hp2 (Relation.ReflTransGen.single hfinal))))
  refine ⟨?_, ?_⟩
  · rintro w ⟨a, b, rfl, hodd⟩
    have hr := hrun_full a b
    simp only [hodd, ↓reduceIte] at hr
    exact ⟨s4, Finset.mem_singleton_self _, [], [g0], hr⟩
  · rintro w ⟨a, b, rfl, heven⟩
    have hnot : ¬ Odd (a ∩ b).card := Nat.not_odd_iff_even.mpr heven
    have hr := hrun_full a b
    simp only [hnot, ↓reduceIte] at hr
    have hrej : revIpDPDA.Rejects ((subsetToBits a).reverse ++ [2] ++ subsetToBits b) :=
      ⟨s5, Finset.mem_singleton_self _, [], [g0], hr⟩
    exact ⟨hrej, OneNPDA.not_accepts_of_rejects_det revIpDPDA_isDeterministic hrej⟩

lemma revIpMod2Family_mem_Class1t1DPD : revIpMod2Family ∈ Class1t1DPD (Fin 3) :=
  ⟨Polynomial.C 78, fun _ ↦ revIpDPDA,
    fun _ ↦ by dsimp only; rw [OneNPDA.ssc_eq, Polynomial.eval_C]; decide,
    fun _ ↦ revIpDPDA_isDeterministic, fun _ ↦ revIpDPDA_isOneTurn, revIpDPDA_solves⟩

lemma revIpMod2Family_not_mem_Class1P : revIpMod2Family ∉ Class1P (Fin 3) :=
  not_mem_Class1P_of_dotProduct_encoding revIpMod2Family
    (fun n x ↦ (subsetToBits (bitVecToFinset x)).reverse ++ [2])
    (fun n y ↦ subsetToBits (bitVecToFinset y))
    (fun n x y hxy ↦ ⟨bitVecToFinset x, bitVecToFinset y, rfl,
      (dotProduct_bool_eq_true_iff_odd x y).mp hxy⟩)
    (fun n x y hxy ↦ ⟨bitVecToFinset x, bitVecToFinset y, rfl,
      Nat.not_odd_iff_even.mp (by rw [← dotProduct_bool_eq_true_iff_odd, hxy]; decide)⟩)

/-! ### 5. Theorem 5.1, Corollary 5.2, Lemma 5.3, and 1DPDA Non-Vacuity Witness -/

/-- **Corollary 5.2 (line 1284)**: `1t1DPD ⊈ 1P`. -/
theorem corollary_5_2_1t1dpd_not_sub_1p :
    ∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym), ¬ (Class1t1DPD Sym ⊆ Class1P Sym) :=
  ⟨Fin 3, inferInstance, inferInstance,
    fun hsub ↦ revIpMod2Family_not_mem_Class1P (hsub revIpMod2Family_mem_Class1t1DPD)⟩

/-- **Theorem 5.1 (`counting-nfa-2023-web-posting-ver01.tex:1219`)**:
`(1) 1U ⊈ 1DPD` and `(2) 1DPD ⊈ 1P`. -/
theorem theorem_5_1_onedpd_separation :
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym), ¬ (Class1U Sym ⊆ Class1DPD Sym)) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym), ¬ (Class1DPD Sym ⊆ Class1P Sym)) := by
  constructor
  · refine ⟨Fin 3, inferInstance, inferInstance, fun hsub ↦ ?_⟩
    have hmem : uniqueInterFamily ∈ Class1DPD (Fin 3) := hsub uniqueInterFamily_mem_Class1U
    rw [Class1DPD_eq_coClass_Class1DPD] at hmem
    exact co_uniqueInterFamily_not_mem_Class1DPD hmem
  · refine ⟨Fin 3, inferInstance, inferInstance, fun hsub ↦ ?_⟩
    exact revIpMod2Family_not_mem_Class1P
      (hsub (Class1t1DPD_subset_Class1DPD revIpMod2Family_mem_Class1t1DPD))

/-- Embed a `OneNFA` as a `OneNPDA` with `numStack = 1`, `pushBound = 1`, `ssc = 2 * M.sc`. -/
private def OneNFA.toOneNPDA {Sym : Type*} (M : OneNFA Sym) : OneNPDA Sym where
  numStates := M.numStates
  numStack := 1
  pushBound := 1
  start := M.start
  bottom := 0
  acc := M.acc
  rej := M.rej
  disjoint_acc_rej := M.disjoint_acc_rej
  delta := fun q a _ ↦
    match a with
    | none => ∅
    | some ch => (M.delta q ch).image fun r ↦ (r, [0])
  delta_push_le := by
    intro q a γ p w hm
    cases a with
    | none => simp at hm
    | some ch =>
      rcases Finset.mem_image.mp hm with ⟨_, _, heq⟩
      cases Prod.mk.inj heq with
      | intro _ hw => subst hw; simp

private lemma OneNFA.toOneNPDA_steps_iff_count {Sym : Type*} (M : OneNFA Sym)
    (target : Finset (Fin M.numStates)) (htarg : target = M.acc ∨ target = M.rej)
    (w : List (Endmarked Sym)) (q : Fin M.numStates) (s : List (Fin 1)) (hs : s ≠ []) :
    (∃ q_t ∈ target, ∃ w' s', M.toOneNPDA.Steps ⟨q, w, s⟩ ⟨q_t, w', s'⟩) ↔
      0 < nfaCountFrom M.acc M.rej M.delta target q w := by
  induction w generalizing q s with
  | nil =>
    constructor
    · rintro ⟨q_t, hq_t, w', s', hst⟩
      cases hst using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rcases htarg with rfl | rfl
        · rw [nfaCountFrom_of_mem_acc hq_t]; simp [hq_t]
        · rw [nfaCountFrom_of_mem_rej hq_t]; simp [hq_t]
      | head hstep _ =>
        cases hstep with
        | eps _ _ hm => exact absurd hm (Finset.notMem_empty _)
    · intro hpos
      by_cases hqa : q ∈ M.acc
      · have hqt : q ∈ target := by
          rw [nfaCountFrom_of_mem_acc hqa] at hpos
          by_contra h; simp [h] at hpos
        exact ⟨q, hqt, [], s, Relation.ReflTransGen.refl⟩
      · by_cases hqr : q ∈ M.rej
        · have hqt : q ∈ target := by
            rw [nfaCountFrom_of_mem_rej hqr] at hpos
            by_contra h; simp [h] at hpos
          exact ⟨q, hqt, [], s, Relation.ReflTransGen.refl⟩
        · rw [nfaCountFrom_nil_of_not_halt hqa hqr] at hpos; omega
  | cons a ws ih =>
    constructor
    · rintro ⟨q_t, hq_t, w', s', hst⟩
      cases hst using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rcases htarg with rfl | rfl
        · rw [nfaCountFrom_of_mem_acc hq_t]; simp [hq_t]
        · rw [nfaCountFrom_of_mem_rej hq_t]; simp [hq_t]
      | head hstep hrest =>
        cases hstep with
        | eps _ _ hm => exact absurd hm (Finset.notMem_empty _)
        | sym hqa hqr hm =>
          rename_i p rep _
          change (p, rep) ∈ (M.delta q a).image (fun r ↦ (r, [(0 : Fin 1)])) at hm
          rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
          cases Prod.mk.inj heq with
          | intro hp hrep =>
            subst hp hrep
            change q ∉ M.acc at hqa
            change q ∉ M.rej at hqr
            rw [nfaCountFrom_cons_of_not_halt hqa hqr]
            have hpos := (ih r _ (List.cons_ne_nil _ _)).mp ⟨q_t, hq_t, w', s', hrest⟩
            exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨r, hr, hpos⟩
    · intro hpos
      by_cases hqa : q ∈ M.acc
      · have hqt : q ∈ target := by
          rw [nfaCountFrom_of_mem_acc hqa] at hpos
          by_contra h; simp [h] at hpos
        exact ⟨q, hqt, a :: ws, s, Relation.ReflTransGen.refl⟩
      · by_cases hqr : q ∈ M.rej
        · have hqt : q ∈ target := by
            rw [nfaCountFrom_of_mem_rej hqr] at hpos
            by_contra h; simp [h] at hpos
          exact ⟨q, hqt, a :: ws, s, Relation.ReflTransGen.refl⟩
        · rw [nfaCountFrom_cons_of_not_halt hqa hqr] at hpos
          obtain ⟨r, hr, hrne⟩ :=
            Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
          obtain ⟨γ, tail, rfl⟩ := List.exists_cons_of_ne_nil hs
          rcases (ih r ([0] ++ tail) (by simp)).mpr (Nat.pos_of_ne_zero hrne) with
            ⟨q_t, hq_t, w', s', hrest⟩
          have hmv : (r, [(0 : Fin 1)]) ∈ M.toOneNPDA.delta q (some a) γ :=
            Finset.mem_image.mpr ⟨r, hr, rfl⟩
          have hstep : M.toOneNPDA.Step ⟨q, a :: ws, γ :: tail⟩ ⟨r, ws, [0] ++ tail⟩ :=
            OneNPDA.Step.sym hqa hqr hmv
          exact ⟨q_t, hq_t, w', s', Relation.ReflTransGen.head hstep hrest⟩

private lemma OneNFA.toOneNPDA_accepts_iff {Sym : Type*} (M : OneNFA Sym) (x : List Sym) :
    M.toOneNPDA.Accepts x ↔ 0 < M.acceptCount x := by
  have h := M.toOneNPDA_steps_iff_count M.acc (Or.inl rfl) (endmarked x) M.start [0] (by simp)
  rw [OneNFA.acceptCount_eq_nfaCountFrom]
  constructor
  · rintro ⟨q, hq, w', s', hst⟩
    rw [OneNPDA.initial_eq_mk] at hst
    exact h.mp ⟨q, hq, w', s', hst⟩
  · intro hp
    rcases h.mpr hp with ⟨q, hq, w', s', hst⟩
    exact ⟨q, hq, w', s', by rwa [OneNPDA.initial_eq_mk]⟩

private lemma OneNFA.toOneNPDA_rejects_iff {Sym : Type*} (M : OneNFA Sym) (x : List Sym) :
    M.toOneNPDA.Rejects x ↔ 0 < M.rejectCount x := by
  have h := M.toOneNPDA_steps_iff_count M.rej (Or.inr rfl) (endmarked x) M.start [0] (by simp)
  rw [OneNFA.rejectCount_eq_nfaCountFrom]
  constructor
  · rintro ⟨q, hq, w', s', hst⟩
    rw [OneNPDA.initial_eq_mk] at hst
    exact h.mp ⟨q, hq, w', s', hst⟩
  · intro hp
    rcases h.mpr hp with ⟨q, hq, w', s', hst⟩
    exact ⟨q, hq, w', s', by rwa [OneNPDA.initial_eq_mk]⟩

/-- **Lemma 5.3 (`counting-nfa-2023-web-posting-ver01.tex:1292`)**: `1N ⊊ 1NPD`. -/
theorem lemma_5_3_onen_vs_onenpd :
    (∀ (Sym : Type) [Fintype Sym] [Nonempty Sym], Class1N Sym ⊆ Class1NPD Sym) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym), Class1N Sym ≠ Class1NPD Sym) := by
  constructor
  · intro Sym _ _ L hL
    rw [mem_Class1N_iff_oneNFA] at hL
    rcases hL with ⟨p, M, hsc, hsol⟩
    have hbnf := fun n ↦ lemma_2_1_branching_normal_form (M n) (L n) (hsol n)
    choose N c hNbnf hNsol hNsc using hbnf
    refine ⟨Polynomial.C 6 * p + Polynomial.C 2, fun n ↦ (N n).toOneNPDA, ?_, ?_⟩
    · intro n
      have hssc : (N n).toOneNPDA.ssc = 2 * (N n).sc := by
        rw [OneNPDA.ssc_eq, OneNFA.sc_eq_numStates]
        dsimp only [OneNFA.toOneNPDA]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
        ring
      rw [hssc]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have h1 := hNsc n; have h2 := hsc n; omega
    · intro n
      refine ⟨fun x hx ↦ ((N n).toOneNPDA_accepts_iff x).mpr ((hNsol n).1 x hx),
        fun x hx ↦ ⟨?_, ?_⟩⟩
      · rw [(N n).toOneNPDA_rejects_iff]
        have htot := (hNbnf n).2.2 x
        have h0 := (hNsol n).2 x hx
        have hpos : 0 < c n ^ (x.length + 2) := pow_pos (hNbnf n).1 _
        omega
      · rw [(N n).toOneNPDA_accepts_iff]
        have h0 := (hNsol n).2 x hx; omega
  · rcases theorem_5_1_onedpd_separation.2 with ⟨Sym, hF, hN, hnot⟩
    refine ⟨Sym, hF, hN, fun heq ↦ hnot ?_⟩
    exact Class1DPD_subset_Class1NPD.trans (heq.symm.subset.trans Class1N_subset_Class1P)

/-- Unconditional non-degenerate non-vacuity witness for `OneNPDA.IsDeterministic`,
`OneNPDA.IsOneTurn`, and `OneNPDA.Solves` on `revIpDPDA`. -/
theorem witness_nonvacuous_oneTurn_dpda :
    1 < revIpDPDA.numStates ∧ 1 < revIpDPDA.numStack ∧
    revIpDPDA.IsDeterministic ∧ revIpDPDA.IsOneTurn ∧ revIpDPDA.Solves (revIpMod2Family 2) ∧
    (∃ w ∈ (revIpMod2Family 2).yes, True) ∧ (∃ w ∈ (revIpMod2Family 2).no, True) := by
  refine ⟨by decide, by decide, revIpDPDA_isDeterministic, revIpDPDA_isOneTurn,
    revIpDPDA_solves 2, ?_, ?_⟩
  · exact ⟨_, ⟨{0}, {0}, rfl, by simp⟩, trivial⟩
  · exact ⟨_, ⟨∅, ∅, rfl, by simp⟩, trivial⟩

end Papers.arxiv_2310_18965
