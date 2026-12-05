module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bianca Truthe, "Merging two Hierarchies of
   Internal Contextual Grammars with Subregular Selection", arXiv:2309.08724,
   https://arxiv.org/abs/2309.08724, DOI: https://doi.org/10.4204/EPTCS.388.12. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08724.Defs
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Witness Grammars for Rule-Bounded and Circular/Suffix Separations: Lemmas 3.2 and 3.3

This module formalizes **Lemma 3.2 (`ic_comp_l2`)** and **Lemma 3.3 (`ic_comp_l3`)**
(`\label{ic-comp-l2}`, `ic-hier-comp-rev.tex` lines 796–853) of
`arXiv:2309.08724`:

* **Lemma 3.2 (`ic_comp_l2`)**: over `V = {a, b, c}`,
  `L = {c^n a c^m b c^{n+m} | n, m ≥ 0} ∪ {c^n b c^n a | n ≥ 0}` satisfies
  `L ∈ (cIC(FIN) ∩ cIC(COMB) ∩ cIC(RL_1^V) ∩ cIC(RL_2^P) ∩ cIC(REG_2^Z)) \ (cIC(CIRC) ∪ cIC(SUF))`.
* **Lemma 3.3 (`ic_comp_l3`)**: for every `n ≥ 1`, over `V_n = A_n ∪ B_n ∪ C_n ∪ D_n`,
  `G_n = (V_n, {(B_n^*, P_n), (C_n^*, Q_n)}, A_n B_n C_n D_n)` generates a language in
  `(cIC(MON) ∩ cIC(RL_{n+1}^P)) \ cIC(RL_n^P)`.
-/

public section

open scoped Computability List
open PaperLib

namespace Papers.arxiv_2309_08724

private lemma finite_length_eq (α : Type*) [Finite α] (k : ℕ) :
    ({ w : List α | w.length = k } : Set (List α)).Finite := by
  cases nonempty_fintype α
  refine (Set.finite_univ.image (List.ofFn : (Fin k → α) → List α)).subset ?_
  intro w hw
  change w.length = k at hw
  subst hw
  exact ⟨fun i ↦ w[i], Set.mem_univ _, List.ofFn_getElem⟩

private lemma finite_length_le (α : Type*) [Finite α] (m : ℕ) :
    ({ w : List α | w.length ≤ m } : Set (List α)).Finite := by
  induction m with
  | zero =>
    refine (Set.finite_singleton ([] : List α)).subset ?_
    intro w hw
    change w.length ≤ 0 at hw
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
  | succ m ih =>
    refine (ih.union (finite_length_eq α (m + 1))).subset ?_
    intro w hw
    change w.length ≤ m + 1 at hw
    exact Nat.of_le_succ hw

/-! ## Lemma 3.2 -/

/-- Three-letter alphabet `V = {a, b, c}` of Lemma 3.2 (`ic-hier-comp-rev.tex`, line 803). -/
inductive AlphaL2 : Type
  | a | b | c
deriving DecidableEq, Repr

namespace AlphaL2

instance instFintype : Fintype AlphaL2 where
  elems := {.a, .b, .c}
  complete x := by cases x <;> simp

end AlphaL2

section Lemma32

/-- Witness language `L = {c^n a c^m b c^{n+m} | n, m ≥ 0} ∪ {c^n b c^n a | n ≥ 0}` of Lemma 3.2
(`ic-hier-comp-rev.tex`, line 797). -/
def langL2 : Language AlphaL2 :=
  { w | (∃ n m : ℕ,
      w = List.replicate n .c ++ [.a] ++ List.replicate m .c ++ [.b] ++
        List.replicate (n + m) .c) ∨
    (∃ n : ℕ, w = List.replicate n .c ++ [.b] ++ List.replicate n .c ++ [.a]) }

private lemma count_langL2 {w : List AlphaL2} (hw : w ∈ langL2) :
    w.count .a = 1 ∧ w.count .b = 1 := by
  rcases hw with ⟨n, m, rfl⟩ | ⟨n, rfl⟩ <;>
    simp [List.count_append, List.count_replicate, beq_iff_eq]

private lemma split_replicate_c {m : ℕ} {u v : List AlphaL2}
    (h : List.replicate m AlphaL2.c = u ++ v) :
    u = List.replicate u.length .c ∧ v = List.replicate v.length .c ∧ u.length + v.length = m := by
  have hu : u = List.replicate u.length .c :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦
      (List.mem_replicate.mp (h ▸ List.mem_append_left v hx)).2⟩
  have hv : v = List.replicate v.length .c :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦
      (List.mem_replicate.mp (h ▸ List.mem_append_right u hx)).2⟩
  have hlen := congrArg List.length h
  simp only [List.length_replicate, List.length_append] at hlen
  exact ⟨hu, hv, hlen.symm⟩

private lemma langL2_mem_cIC_fin_rlP2_comb :
    (cIC .fin).mem AlphaL2 langL2 ∧
    (cIC (.rlP 2)).mem AlphaL2 langL2 ∧
    (cIC .comb).mem AlphaL2 langL2 := by
  let aSub : { x : AlphaL2 // x ∈ (Finset.univ : Finset AlphaL2) } := ⟨.a, Finset.mem_univ _⟩
  let bSub : { x : AlphaL2 // x ∈ (Finset.univ : Finset AlphaL2) } := ⟨.b, Finset.mem_univ _⟩
  let SfinSet : Finset (List { x : AlphaL2 // x ∈ (Finset.univ : Finset AlphaL2) }) :=
    {[aSub, bSub], [bSub]}
  let Sfin : Language { x : AlphaL2 // x ∈ (Finset.univ : Finset AlphaL2) } :=
    (SfinSet : Set _)
  have hSfin_fin : (Sfin : Set _).Finite := SfinSet.finite_toSet
  have hSfin_rlP2 : Language.HasRightLinearRuleBound 2 Sfin := by
    refine Language.HasRightLinearRuleBound.of_finite_card_le hSfin_fin ?_
    rw [show hSfin_fin.toFinset = SfinSet by ext x; simp [Sfin]]
    exact Finset.card_insert_le _ _
  let Scomb : Language { x : AlphaL2 // x ∈ (Finset.univ : Finset AlphaL2) } :=
    ⊤ * (show Language _ from { w | ∃ x ∈ ({bSub} : Set _), w = [x] })
  have hScomb : Language.IsCombinational Scomb := ⟨{bSub}, rfl⟩
  let sp_fin : SelectionPair AlphaL2 .fin :=
    { subalphabet := Finset.univ, selLang := Sfin, sel_mem := hSfin_fin,
      contexts := {([.c], [.c])},
      contexts_nonempty := fun _ h ↦ by
        rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) }
  let sp_P2 : SelectionPair AlphaL2 (.rlP 2) :=
    { subalphabet := Finset.univ, selLang := Sfin, sel_mem := hSfin_rlP2,
      contexts := {([.c], [.c])},
      contexts_nonempty := fun _ h ↦ by
        rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) }
  let sp_comb : SelectionPair AlphaL2 .comb :=
    { subalphabet := Finset.univ, selLang := Scomb, sel_mem := hScomb,
      contexts := {([.c], [.c])},
      contexts_nonempty := fun _ h ↦ by
        rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) }
  let G_fin : ContextualGrammar AlphaL2 .fin :=
    { pairs := [sp_fin], axioms := {[.a, .b], [.b, .a]} }
  let G_P2 : ContextualGrammar AlphaL2 (.rlP 2) :=
    { pairs := [sp_P2], axioms := {[.a, .b], [.b, .a]} }
  let G_comb : ContextualGrammar AlphaL2 .comb :=
    { pairs := [sp_comb], axioms := {[.a, .b], [.b, .a]} }
  -- Step soundness for `G_comb`: wrapping `(c, c)` around any subword ending in `b` preserves
  -- `langL2`
  have hcomb_sound : G_comb.internalLanguage ≤ langL2 := by
    rintro z ⟨x, hx, hder⟩
    have hx_mem : x ∈ langL2 := by
      simp only [G_comb, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl ⟨0, 0, rfl⟩
      · exact Or.inr ⟨0, rfl⟩
    clear hx
    induction hder with
    | refl => exact hx_mem
    | @tail w y _ hstep ih =>
      obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, hx₂, rfl⟩ := hstep
      simp only [G_comb, List.mem_singleton] at hsp; subst hsp
      simp only [sp_comb, Finset.mem_singleton] at huv; subst huv
      obtain ⟨u, hu, rfl⟩ := hx₂
      obtain ⟨p_u, _, b_u, ⟨x_b, hxb, rfl⟩, rfl⟩ := Language.mem_mul.mp hu
      simp only [Set.mem_singleton_iff] at hxb; subst hxb
      have hp_map : (p_u ++ [bSub]).map Subtype.val = p_u.map Subtype.val ++ [AlphaL2.b] := by
        simp [bSub]
      rw [hp_map] at ih ⊢
      generalize p_u.map Subtype.val = p at ih ⊢
      rcases ih with ⟨n, m, hw_eq⟩ | ⟨n, hw_eq⟩
      · have hb_not_left : AlphaL2.b ∉ List.replicate n .c ++ [.a] ++ List.replicate m .c := by
          simp
        have hb_not_x1p : AlphaL2.b ∉ x₁ ++ p := by
          intro hm
          have hcnt : (x₁ ++ (p ++ [AlphaL2.b]) ++ x₃).count AlphaL2.b = 1 := by
            rw [hw_eq]; simp [List.count_append, List.count_replicate]
          have := List.count_pos_iff.mpr hm
          simp only [List.count_append, List.count_singleton_self] at this hcnt; omega
        obtain ⟨hleft, rfl⟩ := unique_split_of_notMem
          (by simpa [List.append_assoc] using hw_eq) hb_not_x1p hb_not_left
        rcases List.mem_append.mp (by rw [hleft]; simp : AlphaL2.a ∈ x₁ ++ p) with ha1 | hap
        · obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem ha1
          have ha_not_q1 : AlphaL2.a ∉ q₁ := by
            intro hm
            have hcnt : (q₁ ++ AlphaL2.a :: q₂ ++ p).count AlphaL2.a = 1 := by
              rw [hleft]; simp [List.count_append, List.count_replicate]
            have := List.count_pos_iff.mpr hm
            simp only [List.count_append, List.count_cons_self] at this hcnt; omega
          obtain ⟨rfl, hmid⟩ := unique_split_of_notMem
            (by simpa [List.append_assoc] using hleft) ha_not_q1 (by simp)
          obtain ⟨hq₂, hp, hqm⟩ := split_replicate_c hmid.symm
          refine Or.inl ⟨n, m + 1, ?_⟩
          have hcm : q₂ ++ [AlphaL2.c] ++ p = List.replicate (m + 1) AlphaL2.c := by
            rw [hq₂, hp, ← List.replicate_succ', ← List.replicate_add]
            congr 1; omega
          have hcnm : [AlphaL2.c] ++ List.replicate (n + m) AlphaL2.c =
              List.replicate (n + (m + 1)) AlphaL2.c := by
            rw [List.singleton_append, ← List.replicate_succ,
              show (n + m) + 1 = n + (m + 1) from by omega]
          dsimp only
          calc List.replicate n AlphaL2.c ++ AlphaL2.a :: q₂ ++ [AlphaL2.c] ++
                (p ++ [AlphaL2.b]) ++ [AlphaL2.c] ++ List.replicate (n + m) AlphaL2.c
              = List.replicate n AlphaL2.c ++ [AlphaL2.a] ++ (q₂ ++ [AlphaL2.c] ++ p) ++
                  [AlphaL2.b] ++ ([AlphaL2.c] ++ List.replicate (n + m) AlphaL2.c) := by
                simp [List.append_assoc]
            _ = _ := by rw [hcm, hcnm]
        · obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hap
          have ha_not_x1q1 : AlphaL2.a ∉ x₁ ++ q₁ := by
            intro hm
            have hcnt : (x₁ ++ (q₁ ++ AlphaL2.a :: q₂)).count AlphaL2.a = 1 := by
              rw [hleft]; simp [List.count_append, List.count_replicate]
            have := List.count_pos_iff.mpr hm
            simp only [List.count_append, List.count_cons_self] at this hcnt; omega
          obtain ⟨hcn, rfl⟩ := unique_split_of_notMem
            (by simpa [List.append_assoc] using hleft) ha_not_x1q1 (by simp)
          obtain ⟨hx₁, hq₁, hxn⟩ := split_replicate_c hcn.symm
          refine Or.inl ⟨n + 1, m, ?_⟩
          have hcn1 : x₁ ++ [AlphaL2.c] ++ q₁ = List.replicate (n + 1) AlphaL2.c := by
            rw [hx₁, hq₁, ← List.replicate_succ', ← List.replicate_add]
            congr 1; omega
          have hcnm : [AlphaL2.c] ++ List.replicate (n + m) AlphaL2.c =
              List.replicate (n + 1 + m) AlphaL2.c := by
            rw [List.singleton_append, ← List.replicate_succ,
              show (n + m) + 1 = n + 1 + m from by omega]
          dsimp only
          calc x₁ ++ [AlphaL2.c] ++ (q₁ ++ AlphaL2.a :: List.replicate m AlphaL2.c ++
                  [AlphaL2.b]) ++ [AlphaL2.c] ++ List.replicate (n + m) AlphaL2.c
              = (x₁ ++ [AlphaL2.c] ++ q₁) ++ [AlphaL2.a] ++ List.replicate m AlphaL2.c ++
                  [AlphaL2.b] ++ ([AlphaL2.c] ++ List.replicate (n + m) AlphaL2.c) := by
                simp [List.append_assoc]
            _ = _ := by rw [hcn1, hcnm]
      · have hb_not_x1p : AlphaL2.b ∉ x₁ ++ p := by
          intro hm
          have hcnt : (x₁ ++ (p ++ [AlphaL2.b]) ++ x₃).count AlphaL2.b = 1 := by
            rw [hw_eq]; simp [List.count_append, List.count_replicate]
          have := List.count_pos_iff.mpr hm
          simp only [List.count_append, List.count_singleton_self] at this hcnt; omega
        obtain ⟨hleft, rfl⟩ := unique_split_of_notMem
          (by simpa [List.append_assoc] using hw_eq) hb_not_x1p (by simp)
        obtain ⟨hx₁, hp, hxn⟩ := split_replicate_c hleft.symm
        refine Or.inr ⟨n + 1, ?_⟩
        have hcn1 : x₁ ++ [AlphaL2.c] ++ p = List.replicate (n + 1) AlphaL2.c := by
          rw [hx₁, hp, ← List.replicate_succ', ← List.replicate_add]
          congr 1; omega
        have hcn2 : [AlphaL2.c] ++ List.replicate n AlphaL2.c =
            List.replicate (n + 1) AlphaL2.c := by
          rw [List.replicate_succ]; rfl
        dsimp only
        calc x₁ ++ [AlphaL2.c] ++ (p ++ [AlphaL2.b]) ++ [AlphaL2.c] ++
              (List.replicate n AlphaL2.c ++ [AlphaL2.a])
            = (x₁ ++ [AlphaL2.c] ++ p) ++ [AlphaL2.b] ++
                ([AlphaL2.c] ++ List.replicate n AlphaL2.c) ++ [AlphaL2.a] := by
              simp [List.append_assoc]
          _ = _ := by rw [hcn1, hcn2]
  -- Completeness for `G_fin`: every word in `langL2` is generated by `G_fin`
  have hab_lift : ([.a, .b] : List AlphaL2) ∈ sp_fin.liftLang :=
    ⟨[aSub, bSub], Finset.mem_insert_self _ _, rfl⟩
  have hb_lift : ([.b] : List AlphaL2) ∈ sp_fin.liftLang :=
    ⟨[bSub], Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩
  have hfin_complete : langL2 ≤ G_fin.internalLanguage := by
    rintro w (⟨n, m, rfl⟩ | ⟨n, rfl⟩)
    · have hm0 : List.replicate n .c ++ [.a] ++ [] ++ [.b] ++ List.replicate n .c ∈
          G_fin.internalLanguage := by
        induction n with
        | zero => exact G_fin.axiom_mem_internalLanguage (by simp [G_fin])
        | succ n ih =>
          refine G_fin.step_mem_internalLanguage ih
            ⟨sp_fin, List.mem_singleton_self _, List.replicate n .c, [.a, .b],
              List.replicate n .c, ([.c], [.c]), Finset.mem_singleton_self _,
              by simp [List.append_assoc], hab_lift, ?_⟩
          have hc1 : List.replicate n AlphaL2.c ++ [.c] = List.replicate (n + 1) .c := by
            rw [List.replicate_succ']
          have hc2 : [.c] ++ List.replicate n AlphaL2.c = List.replicate (n + 1) .c := by
            rw [List.replicate_succ]; rfl
          exact (calc List.replicate n AlphaL2.c ++ [AlphaL2.c] ++ [AlphaL2.a, AlphaL2.b] ++
                  [AlphaL2.c] ++ List.replicate n AlphaL2.c
              = (List.replicate n AlphaL2.c ++ [AlphaL2.c]) ++ [AlphaL2.a] ++ [] ++ [AlphaL2.b] ++
                  ([AlphaL2.c] ++ List.replicate n AlphaL2.c) := by simp [List.append_assoc]
            _ = _ := by rw [hc1, hc2]).symm
      induction m with
      | zero => exact hm0
      | succ m ih =>
        refine G_fin.step_mem_internalLanguage ih
          ⟨sp_fin, List.mem_singleton_self _,
            List.replicate n .c ++ [.a] ++ List.replicate m .c, [.b],
            List.replicate (n + m) .c, ([.c], [.c]), Finset.mem_singleton_self _,
            by simp [List.append_assoc], hb_lift, ?_⟩
        have hc1 : List.replicate m AlphaL2.c ++ [.c] = List.replicate (m + 1) .c := by
          rw [List.replicate_succ']
        have hc2 : [.c] ++ List.replicate (n + m) AlphaL2.c = List.replicate (n + (m + 1)) .c := by
          rw [List.singleton_append, ← List.replicate_succ, Nat.add_assoc]
        exact (calc List.replicate n AlphaL2.c ++ [AlphaL2.a] ++ List.replicate m AlphaL2.c ++
                [AlphaL2.c] ++ [AlphaL2.b] ++ [AlphaL2.c] ++ List.replicate (n + m) AlphaL2.c
            = List.replicate n AlphaL2.c ++ [AlphaL2.a] ++
                (List.replicate m AlphaL2.c ++ [AlphaL2.c]) ++ [AlphaL2.b] ++
                ([AlphaL2.c] ++ List.replicate (n + m) AlphaL2.c) := by simp [List.append_assoc]
          _ = _ := by rw [hc1, hc2]).symm
    · induction n with
      | zero => exact G_fin.axiom_mem_internalLanguage (by simp [G_fin])
      | succ n ih =>
        refine G_fin.step_mem_internalLanguage ih
          ⟨sp_fin, List.mem_singleton_self _, List.replicate n .c, [.b],
            List.replicate n .c ++ [.a], ([.c], [.c]), Finset.mem_singleton_self _,
            by simp [List.append_assoc], hb_lift, ?_⟩
        have hc1 : List.replicate n AlphaL2.c ++ [.c] = List.replicate (n + 1) .c := by
          rw [List.replicate_succ']
        have hc2 : [.c] ++ List.replicate n AlphaL2.c = List.replicate (n + 1) .c := by
          rw [List.replicate_succ]; rfl
        symm
        calc List.replicate n AlphaL2.c ++ [AlphaL2.c] ++ [AlphaL2.b] ++ [AlphaL2.c] ++
                (List.replicate n AlphaL2.c ++ [AlphaL2.a])
            = (List.replicate n AlphaL2.c ++ [AlphaL2.c]) ++ [AlphaL2.b] ++
                ([AlphaL2.c] ++ List.replicate n AlphaL2.c) ++ [AlphaL2.a] := by
              simp [List.append_assoc]
          _ = _ := by rw [hc1, hc2]
  have hsub_fin_comb : G_fin.internalLanguage ≤ G_comb.internalLanguage := by
    rintro z ⟨x, hx, hder⟩
    refine ⟨x, hx, ?_⟩
    induction hder with
    | refl => exact .refl
    | tail _ hs ih =>
      refine ih.tail ?_
      obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, hx₂, rfl⟩ := hs
      simp only [G_fin, List.mem_singleton] at hsp; subst hsp
      refine ⟨sp_comb, List.mem_singleton_self _, x₁, x₂, x₃, uv, huv, rfl, ?_, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hx₂
      change u ∈ (SfinSet : Set _) at hu
      simp only [SfinSet, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · exact ⟨[aSub, bSub], Language.append_mem_mul (a := [aSub]) (b := [bSub]) trivial
          ⟨bSub, Set.mem_singleton bSub, rfl⟩, rfl⟩
      · exact ⟨[bSub], Language.append_mem_mul (a := []) (b := [bSub]) trivial
          ⟨bSub, Set.mem_singleton bSub, rfl⟩, rfl⟩
  have hG_fin_eq : G_fin.internalLanguage = langL2 :=
    le_antisymm (hsub_fin_comb.trans hcomb_sound) hfin_complete
  have hG_comb_eq : G_comb.internalLanguage = langL2 :=
    le_antisymm hcomb_sound (hfin_complete.trans hsub_fin_comb)
  have hG_P2_eq : G_P2.internalLanguage = langL2 := by
    rw [← hG_fin_eq]
    have hstep : ∀ x y, G_P2.InternalStep x y ↔ G_fin.InternalStep x y := by
      intro x y
      rw [ContextualGrammar.internalStep_iff, ContextualGrammar.internalStep_iff]
      constructor
      · rintro ⟨sp, hsp, r⟩
        have hsp' : sp = sp_P2 := List.mem_singleton.mp hsp
        rw [hsp'] at r
        exact ⟨sp_fin, List.mem_singleton_self _, r⟩
      · rintro ⟨sp, hsp, r⟩
        have hsp' : sp = sp_fin := List.mem_singleton.mp hsp
        rw [hsp'] at r
        exact ⟨sp_P2, List.mem_singleton_self _, r⟩
    ext z
    exact ⟨fun ⟨x, hx, hd⟩ ↦ ⟨x, hx, (ContextualGrammar.internalDerives_congr hstep x z).mp hd⟩,
      fun ⟨x, hx, hd⟩ ↦ ⟨x, hx, (ContextualGrammar.internalDerives_congr hstep x z).mpr hd⟩⟩
  exact ⟨⟨G_fin, hG_fin_eq⟩, ⟨G_P2, hG_P2_eq⟩, ⟨G_comb, hG_comb_eq⟩⟩

/-- Key step analysis on `c^K a b c^K` in any contextual grammar generating `langL2`. -/
private lemma step_cK_ab_cK_analysis {F : LanguageFamily} {G' : ContextualGrammar AlphaL2 F}
    (hG' : G'.internalLanguage = langL2) :
    ∃ sp ∈ G'.pairs, ∃ p r s : ℕ, 1 ≤ p ∧
      (List.replicate p .c, List.replicate p .c) ∈ sp.contexts ∧
      List.replicate r .c ++ [.a, .b] ++ List.replicate s .c ∈ sp.liftLang := by
  let K : ℕ := G'.maxAxiomLen + 1
  let z : List AlphaL2 := List.replicate K .c ++ [.a, .b] ++ List.replicate K .c
  have hz_mem : z ∈ G'.internalLanguage := by
    rw [hG']; exact Or.inl ⟨K, 0, by simp [z, List.append_assoc]⟩
  have hz_not_ax : z ∉ G'.axioms := by
    intro hax
    have hle := G'.length_le_maxAxiomLen hax
    simp only [z, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at hle
    omega
  obtain ⟨w', hw'_mem, sp, hsp, x₁, x₂, x₃, ⟨u, v⟩, huv, rfl, hx₂, hz_eq⟩ :=
    G'.exists_prev_of_mem_internalLanguage hz_mem hz_not_ax
  dsimp only at hz_eq
  have hw'_L2 : x₁ ++ x₂ ++ x₃ ∈ langL2 := hG' ▸ hw'_mem
  obtain ⟨hw'a, hw'b⟩ := count_langL2 hw'_L2
  have hza : z.count .a = 1 := by simp [z, List.count_append, List.count_replicate, beq_iff_eq]
  have hzb : z.count .b = 1 := by simp [z, List.count_append, List.count_replicate, beq_iff_eq]
  have hu_ab : u.count .a = 0 ∧ v.count .a = 0 ∧ u.count .b = 0 ∧ v.count .b = 0 := by
    have hsa : z.count .a = (x₁ ++ x₂ ++ x₃).count .a + u.count .a + v.count .a := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hsb : z.count .b = (x₁ ++ x₂ ++ x₃).count .b + u.count .b + v.count .b := by
      rw [hz_eq]; simp [List.count_append]; omega
    omega
  have hu_rep : u = List.replicate u.length .c := by
    refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ ?_⟩
    cases x
    · exact absurd (List.count_pos_iff.mpr hx) (by omega)
    · exact absurd (List.count_pos_iff.mpr hx) (by omega)
    · rfl
  have hv_rep : v = List.replicate v.length .c := by
    refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ ?_⟩
    cases x
    · exact absurd (List.count_pos_iff.mpr hx) (by omega)
    · exact absurd (List.count_pos_iff.mpr hx) (by omega)
    · rfl
  let p := u.length
  let q := v.length
  have hpq_pos : 1 ≤ p + q := by
    rcases sp.contexts_nonempty (u, v) huv with hne | hne
    · exact Nat.le_trans (List.length_pos_iff.mpr hne) (Nat.le_add_right _ _)
    · exact Nat.le_trans (List.length_pos_iff.mpr hne) (Nat.le_add_left _ _)
  -- Removing only `.c`s from `c^K a b c^K` produces `c^l₁ a b c^l₂`!
  -- Let's check this directly: in `x₁ ++ u ++ x₂ ++ v ++ x₃ = c^K ++ [.a, .b] ++ c^K`,
  -- `w' = x₁ ++ x₂ ++ x₃` must be `c^n ++ [.a, .b] ++ c^n`!
  have hw'_form : ∃ n : ℕ, x₁ ++ x₂ ++ x₃ =
      List.replicate n .c ++ [.a, .b] ++ List.replicate n .c := by
    rcases hw'_L2 with ⟨n, m, hw_eq⟩ | ⟨n, hw_eq⟩
    · by_cases hm0 : m = 0
      · subst hm0; exact ⟨n, by simpa [List.append_assoc] using hw_eq⟩
      · exfalso
        have hsub : x₁ ++ x₂ ++ x₃ <+ z := by
          rw [hz_eq]
          have h1 : x₁ <+ x₁ ++ u := List.sublist_append_left x₁ u
          have h2 : x₂ <+ x₂ ++ v := List.sublist_append_left x₂ v
          simpa only [List.append_assoc] using h1.append (h2.append (List.Sublist.refl x₃))
        rw [hw_eq] at hsub
        have hacb : [AlphaL2.a, AlphaL2.c, AlphaL2.b] <+
            List.replicate n AlphaL2.c ++ [AlphaL2.a] ++ List.replicate m AlphaL2.c ++
              [AlphaL2.b] ++ List.replicate (n + m) AlphaL2.c := by
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          rw [List.replicate_succ]
          simp [List.append_assoc]
        have hbad_sub : [AlphaL2.a, AlphaL2.c, AlphaL2.b] <+ z := hacb.trans hsub
        have hno : ∀ k : ℕ, ¬ [AlphaL2.a, .c, .b] <+
            List.replicate k .c ++ [.a, .b] ++ List.replicate K .c := by
          intro k; induction k with
          | zero =>
            simp only [List.replicate_zero, List.nil_append, List.cons_append]
            intro hs
            cases hs with
            | cons _ hs' =>
              have ha_mem : AlphaL2.a ∈ AlphaL2.b :: List.replicate K .c := hs'.subset (by simp)
              simp at ha_mem
            | cons_cons _ hs' =>
              cases hs' with
              | cons _ hs'' =>
                have hb_mem : AlphaL2.b ∈ List.replicate K AlphaL2.c := hs''.subset (by simp)
                simp at hb_mem
          | succ k ih =>
            rw [List.replicate_succ, List.cons_append, List.cons_append]
            intro hs
            cases hs with
            | cons _ hs' => exact ih hs'
        exact hno K hbad_sub
    · exfalso
      have hsub : x₁ ++ x₂ ++ x₃ <+ z := by
        rw [hz_eq]
        have h1 : x₁ <+ x₁ ++ u := List.sublist_append_left x₁ u
        have h2 : x₂ <+ x₂ ++ v := List.sublist_append_left x₂ v
        simpa only [List.append_assoc] using h1.append (h2.append (List.Sublist.refl x₃))
      rw [hw_eq] at hsub
      have hba : [AlphaL2.b, .a] <+
          List.replicate n .c ++ [.b] ++ List.replicate n .c ++ [.a] := by
        have h1 : [AlphaL2.b] <+ List.replicate n .c ++ [.b] := List.sublist_append_right _ _
        have h2 : [AlphaL2.a] <+ List.replicate n .c ++ [.a] := List.sublist_append_right _ _
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1.append h2
      have hbad : [AlphaL2.b, .a] <+ z := hba.trans hsub
      have hno : ∀ k : ℕ, ¬ [AlphaL2.b, .a] <+
          List.replicate k .c ++ [.a, .b] ++ List.replicate K .c := by
        intro k; induction k with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, List.cons_append]
          intro hs
          cases hs with
          | cons _ hs' =>
            cases hs' with
            | cons _ hs'' =>
              have ha_mem : AlphaL2.a ∈ List.replicate K AlphaL2.c := hs''.subset (by simp)
              simp at ha_mem
            | cons_cons _ hs'' =>
              have ha_mem : AlphaL2.a ∈ List.replicate K AlphaL2.c := hs''.subset (by simp)
              simp at ha_mem
        | succ k ih =>
          rw [List.replicate_succ, List.cons_append, List.cons_append]
          intro hs; cases hs with | cons _ hs' => exact ih hs'
      exact hno K hbad
  obtain ⟨n, hw'_eq⟩ := hw'_form
  -- Now locate `.a` in `x₁ ++ x₂ ++ x₃ = c^n ++ [.a, .b] ++ c^n`:
  -- `.a` cannot be in `x₃` (else `u, v` are both before `.a`, giving `n + p + q = K = n`)
  -- `.b` cannot be in `x₁` (else `u, v` are both after `.b`, giving `n = K = n + p + q`)
  -- `.a ∈ x₁` and `.b ∈ x₂ ∪ x₃` would put `u = c^p` (`p ≥ 1`) between `.a` and `.b` unless `p =
  -- 0`,
  -- and if `p = 0` then `q ≥ 1` puts `v` after `.a` (`n = K = n + q`, impossible!).
  have ha_not_x3 : AlphaL2.a ∉ x₃ := by
    intro ha3
    obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem ha3
    have ha_not_left : AlphaL2.a ∉ x₁ ++ x₂ ++ q₁ := by
      intro hm; have := List.count_pos_iff.mpr hm
      simp only [List.count_append, List.count_cons_self] at this hw'a; omega
    have ha_not_uvleft : AlphaL2.a ∉ x₁ ++ u ++ x₂ ++ v ++ q₁ := by
      intro hm
      have hpos : 0 < (x₁ ++ u ++ x₂ ++ v ++ q₁).count AlphaL2.a := List.count_pos_iff.mpr hm
      have h0 : (x₁ ++ x₂ ++ q₁).count AlphaL2.a = 0 := List.count_eq_zero.mpr ha_not_left
      simp only [List.count_append] at hpos h0; omega
    obtain ⟨hl1, hr1⟩ := unique_split_of_notMem
      (by simpa [List.append_assoc] using hw'_eq) ha_not_left (by simp)
    obtain ⟨hl2, hr2⟩ := unique_split_of_notMem
      (by simpa [z, List.append_assoc] using hz_eq.symm) ha_not_uvleft (by simp)
    have hlen1 := congrArg List.length hl1
    have hlen2 := congrArg List.length hl2
    have hlen3 := congrArg List.length (hr1.symm.trans hr2)
    simp only [List.length_append, List.length_replicate, List.length_cons] at hlen1 hlen2 hlen3
    omega
  have hb_not_x1 : AlphaL2.b ∉ x₁ := by
    intro hb1
    obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hb1
    have hb_not_q1 : AlphaL2.b ∉ q₁ := by
      intro hm; have := List.count_pos_iff.mpr hm
      simp only [List.count_append, List.count_cons_self] at hw'b; omega
    obtain ⟨hl1, hr1⟩ := unique_split_of_notMem
      (l₁ := q₁) (r₁ := q₂ ++ x₂ ++ x₃) (l₂ := List.replicate n .c ++ [.a])
      (r₂ := List.replicate n .c)
      (by simpa [List.append_assoc] using hw'_eq) hb_not_q1 (by simp)
    obtain ⟨hl2, hr2⟩ := unique_split_of_notMem
      (l₁ := q₁) (r₁ := q₂ ++ u ++ x₂ ++ v ++ x₃) (l₂ := List.replicate K .c ++ [.a])
      (r₂ := List.replicate K .c)
      (by simpa [z, List.append_assoc] using hz_eq.symm) hb_not_q1 (by simp)
    have hlen1 := congrArg List.length (hl1.symm.trans hl2)
    have hlen2 := congrArg List.length hr1
    have hlen3 := congrArg List.length hr2
    simp only [List.length_append, List.length_replicate,
      List.length_singleton] at hlen1 hlen2 hlen3
    omega
  have ha_not_x1 : AlphaL2.a ∉ x₁ := by
    intro ha1
    obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem ha1
    have ha_not_q1 : AlphaL2.a ∉ q₁ := by
      intro hm; have := List.count_pos_iff.mpr hm
      simp only [List.count_append, List.count_cons_self] at hw'a; omega
    obtain ⟨hl1, hr1⟩ := unique_split_of_notMem
      (by simpa [List.append_assoc] using hw'_eq) ha_not_q1 (by simp)
    obtain ⟨hl2, hr2⟩ := unique_split_of_notMem
      (by simpa [z, List.append_assoc] using hz_eq.symm) ha_not_q1 (by simp)
    have hlen0 := congrArg List.length (hl1.symm.trans hl2)
    have hlen1 := congrArg List.length hr1
    have hlen2 := congrArg List.length hr2
    simp only [List.length_append, List.length_replicate, List.length_cons] at hlen0 hlen1 hlen2
    omega
  have hb_not_x3 : AlphaL2.b ∉ x₃ := by
    intro hb3
    obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hb3
    have hb_not_left : AlphaL2.b ∉ x₁ ++ x₂ ++ q₁ := by
      intro hm; have := List.count_pos_iff.mpr hm
      simp only [List.count_append, List.count_cons_self] at this hw'b; omega
    have hb_not_uvleft : AlphaL2.b ∉ x₁ ++ u ++ x₂ ++ v ++ q₁ := by
      intro hm
      have hpos : 0 < (x₁ ++ u ++ x₂ ++ v ++ q₁).count AlphaL2.b := List.count_pos_iff.mpr hm
      have h0 : (x₁ ++ x₂ ++ q₁).count AlphaL2.b = 0 := List.count_eq_zero.mpr hb_not_left
      simp only [List.count_append] at hpos h0; omega
    obtain ⟨hl1, hr1⟩ := unique_split_of_notMem
      (l₁ := x₁ ++ x₂ ++ q₁) (r₁ := q₂) (l₂ := List.replicate n .c ++ [.a])
      (r₂ := List.replicate n .c)
      (by simpa [List.append_assoc] using hw'_eq) hb_not_left (by simp)
    obtain ⟨hl2, hr2⟩ := unique_split_of_notMem
      (l₁ := x₁ ++ u ++ x₂ ++ v ++ q₁) (r₁ := q₂) (l₂ := List.replicate K .c ++ [.a])
      (r₂ := List.replicate K .c)
      (by simpa [z, List.append_assoc] using hz_eq.symm) hb_not_uvleft (by simp)
    have hlen0 := congrArg List.length (hr1.symm.trans hr2)
    have hlen1 := congrArg List.length hl1
    have hlen2 := congrArg List.length hl2
    simp only [List.length_append, List.length_replicate,
      List.length_singleton] at hlen0 hlen1 hlen2
    omega
  -- Therefore BOTH `.a` and `.b` belong to `x₂`!
  have ha_x2 : AlphaL2.a ∈ x₂ := by
    have ha_mem : AlphaL2.a ∈ x₁ ++ x₂ ++ x₃ :=
      List.count_pos_iff.mp (by rw [hw'a]; omega)
    rcases List.mem_append.mp ha_mem with h12 | h3
    · exact (List.mem_append.mp h12).resolve_left ha_not_x1
    · exact absurd h3 ha_not_x3
  obtain ⟨r_list, post_a, rfl⟩ := List.append_of_mem ha_x2
  have ha_not_x1r : AlphaL2.a ∉ x₁ ++ r_list := by
    intro hm; have := List.count_pos_iff.mpr hm
    simp only [List.count_append, List.count_cons_self] at this hw'a; omega
  have ha_not_x1ur : AlphaL2.a ∉ x₁ ++ u ++ r_list := by
    intro hm
    have hpos : 0 < (x₁ ++ u ++ r_list).count AlphaL2.a := List.count_pos_iff.mpr hm
    have h0 : (x₁ ++ r_list).count AlphaL2.a = 0 := List.count_eq_zero.mpr ha_not_x1r
    simp only [List.count_append] at hpos h0; omega
  obtain ⟨hl1, hr1⟩ := unique_split_of_notMem
    (by simpa [List.append_assoc] using hw'_eq) ha_not_x1r (by simp)
  obtain ⟨hl2, hr2⟩ := unique_split_of_notMem
    (by simpa [z, List.append_assoc] using hz_eq.symm) ha_not_x1ur (by simp)
  -- `hr1 : post_a ++ x₃ = .b :: c^n`! Since `.b ∉ x₃`, `post_a` cannot be `[]`: `post_a = .b ::
  -- s_list`!
  cases post_a with
  | nil =>
    simp only [List.nil_append] at hr1
    exact absurd (hr1 ▸ List.mem_cons_self) hb_not_x3
  | cons first s_list =>
    simp only [List.cons_append, List.cons.injEq] at hr1 hr2
    obtain ⟨rfl, hs_x3⟩ := hr1
    obtain ⟨_, hsv_x3⟩ := hr2
    obtain ⟨_, hr_rep, hx1r_len⟩ := split_replicate_c hl1.symm
    obtain ⟨hs_rep, _, hsx3_len⟩ := split_replicate_c hs_x3.symm
    have hK1 : x₁.length + p + r_list.length = K := by
      have := congrArg List.length hl2
      simp only [List.length_append, List.length_replicate] at this
      dsimp only [p]; omega
    have hK2 : s_list.length + q + x₃.length = K := by
      have := congrArg List.length hsv_x3
      simp only [List.length_append, List.length_replicate] at this
      dsimp only [q]; omega
    have hp_eq_q : p = q := by omega
    have hp_pos : 1 ≤ p := by omega
    refine ⟨sp, hsp, p, r_list.length, s_list.length, hp_pos, ?_, ?_⟩
    · have hv_eq : v = List.replicate p .c := by
        rw [hv_rep]; dsimp only [p, q] at hp_eq_q ⊢; rw [hp_eq_q]
      have hu_eq : u = List.replicate p .c := hu_rep
      rw [hu_eq, hv_eq] at huv
      exact huv
    · rw [← hr_rep, ← hs_rep]
      simpa [List.append_assoc] using hx₂

private lemma langL2_notMem_cIC_suf : ¬ (cIC .suf).mem AlphaL2 langL2 := by
  rintro ⟨G', hG'⟩
  obtain ⟨sp, hsp, p, r, s, hp_pos, huv, hx₂⟩ := step_cK_ab_cK_analysis hG'
  obtain ⟨u, hu, _⟩ := hx₂
  have hnil_sel : [] ∈ sp.selLang :=
    Language.nil_mem_of_isSuffixClosed_of_nonempty sp.sel_mem.2 ⟨u, hu⟩
  have hnil_lift : ([] : List AlphaL2) ∈ sp.liftLang := ⟨[], hnil_sel, rfl⟩
  have hab_mem : ([.a, .b] : List AlphaL2) ∈ G'.internalLanguage := by
    rw [hG']; exact Or.inl ⟨0, 0, rfl⟩
  have hbad : [.a, .b] ++ List.replicate (2 * p) .c ∈ langL2 := by
    rw [← hG']
    refine G'.step_mem_internalLanguage hab_mem
      ⟨sp, hsp, [.a, .b], [], [], (List.replicate p .c, List.replicate p .c), huv,
        by simp, hnil_lift, ?_⟩
    rw [two_mul, List.replicate_add]
    simp
  rcases hbad with ⟨n, m, heq⟩ | ⟨n, heq⟩
  · cases n with
    | zero =>
      cases m with
      | zero =>
        have hlen := congrArg List.length heq
        simp at hlen; omega
      | succ m' =>
        have hc := congrArg (fun l : List AlphaL2 ↦ l[1]?) heq
        simp [List.replicate_succ] at hc
    | succ n' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
      cases heq.1
  · cases n with
    | zero => simp at heq
    | succ n' => simp [List.replicate_succ] at heq

private lemma langL2_notMem_cIC_circ : ¬ (cIC .circ).mem AlphaL2 langL2 := by
  rintro ⟨G', hG'⟩
  obtain ⟨sp, hsp, p, r, s, hp_pos, huv, hx₂⟩ := step_cK_ab_cK_analysis hG'
  obtain ⟨u, hu_sel, hu_map⟩ := hx₂
  let u₁ := u.take (r + 1)
  let u₂ := u.drop (r + 1)
  have hu_circ : u₂ ++ u₁ ∈ sp.selLang := by
    have hu_eq : u₁ ++ u₂ = u := List.take_append_drop (r + 1) u
    rw [← hu_eq] at hu_sel
    exact sp.sel_mem.2 u₁ u₂ hu_sel
  have hu₁_map : u₁.map Subtype.val = List.replicate r .c ++ [.a] := by
    rw [List.map_take, hu_map]
    have hrw : List.replicate r AlphaL2.c ++ [.a, .b] ++ List.replicate s .c =
        (List.replicate r .c ++ [.a]) ++ ([.b] ++ List.replicate s .c) := by
      simp [List.append_assoc]
    rw [hrw, List.take_left' (by simp)]
  have hu₂_map : u₂.map Subtype.val = [.b] ++ List.replicate s .c := by
    rw [List.map_drop, hu_map]
    have hrw : List.replicate r AlphaL2.c ++ [.a, .b] ++ List.replicate s .c =
        (List.replicate r .c ++ [.a]) ++ ([.b] ++ List.replicate s .c) := by
      simp [List.append_assoc]
    rw [hrw, List.drop_left' (by simp)]
  have hshift_lift : [.b] ++ List.replicate (s + r) .c ++ [.a] ∈ sp.liftLang := by
    refine ⟨u₂ ++ u₁, hu_circ, ?_⟩
    rw [List.map_append, hu₂_map, hu₁_map]
    simp only [List.append_assoc]
    rw [← List.append_assoc (List.replicate s _), ← List.replicate_add]
  let w₀ : List AlphaL2 :=
    List.replicate (s + r) .c ++ [.b] ++ List.replicate (s + r) .c ++ [.a]
  have hw₀_mem : w₀ ∈ G'.internalLanguage := by
    rw [hG']; exact Or.inr ⟨s + r, rfl⟩
  have hbad : List.replicate (s + r + p) .c ++ [.b] ++ List.replicate (s + r) .c ++ [.a] ++
      List.replicate p .c ∈ langL2 := by
    rw [← hG']
    refine G'.step_mem_internalLanguage hw₀_mem
      ⟨sp, hsp, List.replicate (s + r) .c,
        [.b] ++ List.replicate (s + r) .c ++ [.a], [],
        (List.replicate p .c, List.replicate p .c), huv,
        by simp [w₀, List.append_assoc], hshift_lift, ?_⟩
    rw [List.replicate_add (s + r) p]
    simp
  rcases hbad with ⟨n, m, heq⟩ | ⟨n, heq⟩
  · have hsub_ab : [AlphaL2.a, .b] <+
        List.replicate n .c ++ [.a] ++ List.replicate m .c ++ [.b] ++
          List.replicate (n + m) .c := by
      have h1 : [AlphaL2.a] <+ List.replicate n .c ++ [.a] := List.sublist_append_right _ _
      have h2 : [AlphaL2.b] <+ List.replicate m .c ++ ([.b] ++ List.replicate (n + m) .c) :=
        List.sublist_append_of_sublist_right (List.sublist_append_left _ _)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1.append h2
    rw [← heq] at hsub_ab
    have hno : ∀ k₁ k₂ k₃ : ℕ, ¬ [AlphaL2.a, .b] <+
        List.replicate k₁ .c ++ [.b] ++ List.replicate k₂ .c ++ [.a] ++ List.replicate k₃ .c := by
      intro k₁ k₂ k₃ hsub
      rw [show List.replicate k₁ AlphaL2.c ++ [.b] ++ List.replicate k₂ .c ++ [.a] ++
            List.replicate k₃ .c =
          (List.replicate k₁ .c ++ [.b] ++ List.replicate k₂ .c) ++
            ([.a] ++ List.replicate k₃ .c) from by simp [List.append_assoc]] at hsub
      obtain ⟨u₁, u₂, hu_eq, hu₁, hu₂⟩ := List.sublist_append_iff.mp hsub
      rcases u₁ with _ | ⟨x, _ | ⟨y, _⟩⟩
      · simp only [List.nil_append] at hu_eq; subst hu_eq
        cases hu₂ with
        | cons _ h' =>
          have hb_in : AlphaL2.b ∈ List.replicate k₃ AlphaL2.c := h'.subset (by simp)
          simp at hb_in
        | cons_cons _ h' =>
          have hb_in : AlphaL2.b ∈ List.replicate k₃ AlphaL2.c := h'.subset (by simp)
          simp at hb_in
      · simp only [List.singleton_append, List.cons.injEq] at hu_eq
        obtain ⟨rfl, rfl⟩ := hu_eq
        have ha_in : AlphaL2.a ∈ List.replicate k₁ .c ++ [.b] ++ List.replicate k₂ .c :=
          hu₁.subset (by simp)
        simp at ha_in
      · have hx : AlphaL2.a = x := by
          have := congrArg List.head? hu_eq; simpa using this
        have ha_in : AlphaL2.a ∈ List.replicate k₁ .c ++ [.b] ++ List.replicate k₂ .c :=
          hu₁.subset (by simp [hx])
        simp at ha_in
    exact hno (s + r + p) (s + r) p hsub_ab
  · obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have hrev := congrArg List.reverse heq
    rw [List.replicate_succ'] at hrev
    simp [List.reverse_append] at hrev

/-- **Lemma 3.2 (`\label{ic-comp-l2}`, `ic-hier-comp-rev.tex` lines 796–801)**:
`langL2 ∈ (cIC(RL_1^V) ∩ cIC(RL_2^P) ∩ cIC(REG_2^Z)) \ (cIC(CIRC) ∪ cIC(SUF))` (and moreover
`langL2 ∈ cIC(FIN) ∩ cIC(COMB)`). -/
theorem ic_comp_l2 :
    (cIC .fin).mem AlphaL2 langL2 ∧
    (cIC .comb).mem AlphaL2 langL2 ∧
    (cIC (.rlV 1)).mem AlphaL2 langL2 ∧
    (cIC (.rlP 2)).mem AlphaL2 langL2 ∧
    (cIC (.regZ 2)).mem AlphaL2 langL2 ∧
    ¬ (cIC .circ).mem AlphaL2 langL2 ∧
    ¬ (cIC .suf).mem AlphaL2 langL2 := by
  obtain ⟨hfin, hrlP2, hcomb⟩ := langL2_mem_cIC_fin_rlP2_comb
  have hrlV1 : (cIC (.rlV 1)).mem AlphaL2 langL2 :=
    (l_context_gramm_monoton fun _ _ _ h ↦ Language.HasRightLinearVarBound.of_finite h) _ _ hfin
  have hregZ2 : (cIC (.regZ 2)).mem AlphaL2 langL2 :=
    (l_context_gramm_monoton fun _ _ _ h ↦ Language.IsCombinational.hasDFAStateBound_two h) _ _
      hcomb
  exact ⟨hfin, hcomb, hrlV1, hrlP2, hregZ2, langL2_notMem_cIC_circ, langL2_notMem_cIC_suf⟩

end Lemma32

/-! ## Lemma 3.3 -/

/-- `4n`-letter alphabet `V_n = A_n ∪ B_n ∪ C_n ∪ D_n` (`Fin 4 × Fin n`) of Lemma 3.3
(`ic-hier-comp-rev.tex`, lines 827–830). -/
abbrev AlphaL3 (n : ℕ) : Type := Fin 4 × Fin n

section Lemma33

/-- Context set `P_n = {([a_i], [c_j]) | 1 ≤ i, j ≤ n}` of Lemma 3.3. -/
def contextsPn (n : ℕ) : Finset (List (AlphaL3 n) × List (AlphaL3 n)) :=
  (Finset.univ : Finset (Fin n × Fin n)).image fun ij ↦ ([(0, ij.1)], [(2, ij.2)])

/-- Context set `Q_n = {([b_i], [d_j]) | 1 ≤ i, j ≤ n}` of Lemma 3.3. -/
def contextsQn (n : ℕ) : Finset (List (AlphaL3 n) × List (AlphaL3 n)) :=
  (Finset.univ : Finset (Fin n × Fin n)).image fun ij ↦ ([(1, ij.1)], [(3, ij.2)])

/-- Axiom set `{a_{i_a} b_{i_b} c_{i_c} d_{i_d}}` of Lemma 3.3. -/
def axiomsL3 (n : ℕ) : Finset (List (AlphaL3 n)) :=
  (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).image fun t ↦
    [(0, t.1), (1, t.2.1), (2, t.2.2.1), (3, t.2.2.2)]

private def spL3P (n : ℕ) : SelectionPair (AlphaL3 n) .mon where
  subalphabet := Finset.univ.filter fun x ↦ x.1 = 1
  selLang := ⊤
  sel_mem := Language.isMonoidal_top
  contexts := contextsPn n
  contexts_nonempty := fun _ h ↦ by
    obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp h; exact Or.inl (by simp)

private def spL3Q (n : ℕ) : SelectionPair (AlphaL3 n) .mon where
  subalphabet := Finset.univ.filter fun x ↦ x.1 = 2
  selLang := ⊤
  sel_mem := Language.isMonoidal_top
  contexts := contextsQn n
  contexts_nonempty := fun _ h ↦ by
    obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp h; exact Or.inl (by simp)

/-- Monoidal contextual grammar `G_n = (V_n, {(B_n^*, P_n), (C_n^*, Q_n)}, axiomsL3 n)` of
Lemma 3.3 (`ic-hier-comp-rev.tex`, line 833). -/
def grammarL3 (n : ℕ) : ContextualGrammar (AlphaL3 n) .mon where
  pairs := [spL3P n, spL3Q n]
  axioms := axiomsL3 n

/-- Generated language `L_n = L(G_n)` of Lemma 3.3 (`ic-hier-comp-rev.tex`, line 835). -/
def langL3 (n : ℕ) : Language (AlphaL3 n) := (grammarL3 n).internalLanguage

private def countTag {n : ℕ} (tag : Fin 4) (w : List (AlphaL3 n)) : ℕ :=
  (w.filter fun x ↦ x.1 == tag).length

private lemma countTag_append {n : ℕ} (tag : Fin 4) (u v : List (AlphaL3 n)) :
    countTag tag (u ++ v) = countTag tag u + countTag tag v := by
  simp [countTag, List.filter_append]

private lemma countTag_eq_of_mem_langL3 {n : ℕ} {z : List (AlphaL3 n)} (hz : z ∈ langL3 n) :
    countTag 0 z = countTag 2 z ∧ countTag 1 z = countTag 3 z := by
  obtain ⟨x, hx, hder⟩ := hz
  have hx_eq : countTag 0 x = countTag 2 x ∧ countTag 1 x = countTag 3 x := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨rfl, rfl⟩
  clear hx
  induction hder with
  | refl => exact hx_eq
  | @tail w y _ hstep ih =>
    obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, _, rfl⟩ := hstep
    simp only [grammarL3, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl
    · obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp huv
      simp only [countTag_append] at ih ⊢
      have h0 : countTag 0 [((0 : Fin 4), ij.1)] = 1 := rfl
      have h2 : countTag 2 [((0 : Fin 4), ij.1)] = 0 := rfl
      have h0' : countTag 0 [((2 : Fin 4), ij.2)] = 0 := rfl
      have h2' : countTag 2 [((2 : Fin 4), ij.2)] = 1 := rfl
      have h1 : countTag 1 [((0 : Fin 4), ij.1)] = 0 := rfl
      have h3 : countTag 3 [((0 : Fin 4), ij.1)] = 0 := rfl
      have h1' : countTag 1 [((2 : Fin 4), ij.2)] = 0 := rfl
      have h3' : countTag 3 [((2 : Fin 4), ij.2)] = 0 := rfl
      omega
    · obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp huv
      simp only [countTag_append] at ih ⊢
      have h0 : countTag 0 [((1 : Fin 4), ij.1)] = 0 := rfl
      have h2 : countTag 2 [((1 : Fin 4), ij.1)] = 0 := rfl
      have h0' : countTag 0 [((3 : Fin 4), ij.2)] = 0 := rfl
      have h2' : countTag 2 [((3 : Fin 4), ij.2)] = 0 := rfl
      have h1 : countTag 1 [((1 : Fin 4), ij.1)] = 1 := rfl
      have h3 : countTag 3 [((1 : Fin 4), ij.1)] = 0 := rfl
      have h1' : countTag 1 [((3 : Fin 4), ij.2)] = 0 := rfl
      have h3' : countTag 3 [((3 : Fin 4), ij.2)] = 1 := rfl
      omega

private lemma block_words_mem_langL3 {n : ℕ} :
    ∀ (p q : ℕ) (uA uB uC uD : List (Fin n)),
      uA.length = p + 1 → uB.length = q + 1 → uC.length = p + 1 → uD.length = q + 1 →
      uA.map (0, ·) ++ uB.map (1, ·) ++ uC.map (2, ·) ++ uD.map (3, ·) ∈ langL3 n := by
  intro p
  induction p with
  | zero =>
    intro q
    induction q with
    | zero =>
      intro uA uB uC uD hA hB hC hD
      have hlen1 : ∀ {l : List (Fin n)}, l.length = 1 → ∃ a, l = [a] := by
        rintro (_ | ⟨a, _ | _⟩) h
        · simp at h
        · exact ⟨a, rfl⟩
        · simp at h
      obtain ⟨ia, rfl⟩ := hlen1 hA
      obtain ⟨ib, rfl⟩ := hlen1 hB
      obtain ⟨ic, rfl⟩ := hlen1 hC
      obtain ⟨id, rfl⟩ := hlen1 hD
      refine (grammarL3 n).axiom_mem_internalLanguage ?_
      exact Finset.mem_image.mpr ⟨(ia, ib, ic, id), Finset.mem_univ _, rfl⟩
    | succ q ihq =>
      intro uA uB uC uD hA hB hC hD
      have hBne : uB ≠ [] := by intro h; simp [h] at hB
      obtain ⟨uB', b, rfl⟩ := List.eq_nil_or_concat uB |>.resolve_left hBne
      rcases uD with _ | ⟨d, uD'⟩
      · simp at hD
      have hprev := ihq uA uB' uC uD' hA (by simpa using hB) hC (by simpa using hD)
      refine (grammarL3 n).step_mem_internalLanguage hprev ?_
      refine ⟨spL3Q n, by simp [grammarL3],
        uA.map (0, ·) ++ uB'.map (1, ·), uC.map (2, ·), uD'.map (3, ·),
        ([(1, b)], [(3, d)]),
        Finset.mem_image.mpr ⟨(b, d), Finset.mem_univ _, rfl⟩,
        by simp [List.append_assoc], ?_, ?_⟩
      · refine ⟨uC.map fun c ↦ ⟨(2, c), by simp [spL3Q]⟩, trivial, ?_⟩
        simp [List.map_map]
      · simp [List.concat_eq_append, List.map_append, List.append_assoc]
  | succ p ihp =>
    intro q uA uB uC uD hA hB hC hD
    have hAne : uA ≠ [] := by intro h; simp [h] at hA
    obtain ⟨uA', a, rfl⟩ := List.eq_nil_or_concat uA |>.resolve_left hAne
    rcases uC with _ | ⟨c, uC'⟩
    · simp at hC
    have hprev := ihp q uA' uB uC' uD (by simpa using hA) hB (by simpa using hC) hD
    refine (grammarL3 n).step_mem_internalLanguage hprev ?_
    refine ⟨spL3P n, by simp [grammarL3],
      uA'.map (0, ·), uB.map (1, ·), uC'.map (2, ·) ++ uD.map (3, ·),
      ([(0, a)], [(2, c)]),
      Finset.mem_image.mpr ⟨(a, c), Finset.mem_univ _, rfl⟩,
      by simp [List.append_assoc], ?_, ?_⟩
    · refine ⟨uB.map fun b ↦ ⟨(1, b), by simp [spL3P]⟩, trivial, ?_⟩
      simp [List.map_map]
    · simp [List.concat_eq_append, List.map_append, List.append_assoc]

private def encodeBlockL3 {n : ℕ} (K : ℕ) (g : Fin 4 → Fin K → Fin n) : List (AlphaL3 n) :=
  (List.ofFn (g 0)).map (0, ·) ++ (List.ofFn (g 1)).map (1, ·) ++
    (List.ofFn (g 2)).map (2, ·) ++ (List.ofFn (g 3)).map (3, ·)

private lemma encodeBlockL3_mem {n K : ℕ} (hK : 1 ≤ K) (g : Fin 4 → Fin K → Fin n) :
    encodeBlockL3 K g ∈ langL3 n := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  exact block_words_mem_langL3 p p _ _ _ _ (by simp) (by simp) (by simp) (by simp)

private lemma map_snd_encodeBlockL3_injective (n K : ℕ) :
    Function.Injective (fun g : Fin 4 → Fin K → Fin n ↦ (encodeBlockL3 K g).map Prod.snd) := by
  intro g₁ g₂ h
  have h1 : List.ofFn (g₁ 0) ++ List.ofFn (g₁ 1) ++ List.ofFn (g₁ 2) ++ List.ofFn (g₁ 3) =
      List.ofFn (g₂ 0) ++ List.ofFn (g₂ 1) ++ List.ofFn (g₂ 2) ++ List.ofFn (g₂ 3) := by
    simpa [encodeBlockL3, List.map_append, List.map_map, Function.comp_def] using h
  obtain ⟨h012, h3⟩ := List.append_inj h1 (by simp)
  obtain ⟨h01, h2⟩ := List.append_inj h012 (by simp)
  obtain ⟨h0, h1'⟩ := List.append_inj h01 (by simp)
  funext t i
  fin_cases t
  · exact congrArg (fun l : List (Fin n) ↦ l[i.val]?) h0 |> fun heq ↦ by
      simpa [List.getElem?_ofFn, i.isLt] using heq
  · exact congrArg (fun l : List (Fin n) ↦ l[i.val]?) h1' |> fun heq ↦ by
      simpa [List.getElem?_ofFn, i.isLt] using heq
  · exact congrArg (fun l : List (Fin n) ↦ l[i.val]?) h2 |> fun heq ↦ by
      simpa [List.getElem?_ofFn, i.isLt] using heq
  · exact congrArg (fun l : List (Fin n) ↦ l[i.val]?) h3 |> fun heq ↦ by
      simpa [List.getElem?_ofFn, i.isLt] using heq

private lemma countTag_map_ofFn {n K : ℕ} (t tag : Fin 4) (f : Fin K → Fin n) :
    countTag tag ((List.ofFn f).map (t, ·)) = if t = tag then K else 0 := by
  rw [countTag, List.filter_map]
  fin_cases t <;> fin_cases tag <;> simp [Function.comp_def]

private lemma step_encodeBlockL3_x2_length_ge {n K : ℕ} {F : LanguageFamily}
    {G' : ContextualGrammar (AlphaL3 n) F} (hG' : G'.internalLanguage = langL3 n)
    {g : Fin 4 → Fin K → Fin n} {sp : SelectionPair (AlphaL3 n) F} (hsp : sp ∈ G'.pairs)
    {x₁ x₂ x₃ u v : List (AlphaL3 n)} (huv : (u, v) ∈ sp.contexts)
    (hw'_mem : x₁ ++ x₂ ++ x₃ ∈ G'.internalLanguage)
    (hz_eq : encodeBlockL3 K g = x₁ ++ u ++ x₂ ++ v ++ x₃) :
    K - G'.maxContextLen ≤ x₂.length := by
  let z := encodeBlockL3 K g
  change z = x₁ ++ u ++ x₂ ++ v ++ x₃ at hz_eq
  have hw'_cnt := countTag_eq_of_mem_langL3 (hG' ▸ hw'_mem)
  have hz0 : countTag 0 z = K := by
    simp only [z, encodeBlockL3, countTag_append, countTag_map_ofFn, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]; omega
  have hz1 : countTag 1 z = K := by
    simp only [z, encodeBlockL3, countTag_append, countTag_map_ofFn, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]; omega
  have hz2 : countTag 2 z = K := by
    simp only [z, encodeBlockL3, countTag_append, countTag_map_ofFn, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]; omega
  have hz3 : countTag 3 z = K := by
    simp only [z, encodeBlockL3, countTag_append, countTag_map_ofFn, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]; omega
  have huv_len : u.length + v.length ≤ G'.maxContextLen :=
    G'.context_length_le_maxContextLen hsp huv
  have huv_pos : 1 ≤ u.length + v.length := by
    rcases sp.contexts_nonempty (u, v) huv with hu | hv
    · exact Nat.le_trans (List.length_pos_iff.mpr hu) (Nat.le_add_right _ _)
    · exact Nat.le_trans (List.length_pos_iff.mpr hv) (Nat.le_add_left _ _)
  have hall_tags : ∀ l : List (AlphaL3 n),
      l.length = countTag 0 l + countTag 1 l + countTag 2 l + countTag 3 l := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨t, _⟩
      fin_cases t <;> (simp [countTag] at ih ⊢; omega)
  have hu_sum := hall_tags u
  have hv_sum := hall_tags v
  have hbal02 : countTag 0 u + countTag 0 v = countTag 2 u + countTag 2 v := by
    have hs0 : countTag 0 z = countTag 0 (x₁ ++ x₂ ++ x₃) + countTag 0 u + countTag 0 v := by
      rw [hz_eq]; simp only [countTag_append]; omega
    have hs2 : countTag 2 z = countTag 2 (x₁ ++ x₂ ++ x₃) + countTag 2 u + countTag 2 v := by
      rw [hz_eq]; simp only [countTag_append]; omega
    omega
  have hbal13 : countTag 1 u + countTag 1 v = countTag 3 u + countTag 3 v := by
    have hs1 : countTag 1 z = countTag 1 (x₁ ++ x₂ ++ x₃) + countTag 1 u + countTag 1 v := by
      rw [hz_eq]; simp only [countTag_append]; omega
    have hs3 : countTag 3 z = countTag 3 (x₁ ++ x₂ ++ x₃) + countTag 3 u + countTag 3 v := by
      rw [hz_eq]; simp only [countTag_append]; omega
    omega
  by_cases h02 : 1 ≤ countTag 0 u + countTag 0 v
  · have hx1_lt : x₁.length < K := by
      by_contra hge
      have htake : countTag 0 (z.take x₁.length) = K := by
        have hdecomp : z = (List.ofFn (g 0)).map ((0 : Fin 4), ·) ++
            ((List.ofFn (g 1)).map ((1 : Fin 4), ·) ++ (List.ofFn (g 2)).map ((2 : Fin 4), ·) ++
              (List.ofFn (g 3)).map ((3 : Fin 4), ·)) := by
          simp [z, encodeBlockL3, List.append_assoc]
        rw [hdecomp, List.take_append, List.take_of_length_le (by simp; omega), countTag_append]
        have h1 : countTag 0 ((List.ofFn (g 0)).map ((0 : Fin 4), ·)) = K := by
          rw [countTag_map_ofFn]; rfl
        have h2 : countTag 0 (((List.ofFn (g 1)).map ((1 : Fin 4), ·) ++
            (List.ofFn (g 2)).map ((2 : Fin 4), ·) ++
            (List.ofFn (g 3)).map ((3 : Fin 4), ·)).take
              (x₁.length - ((List.ofFn (g 0)).map ((0 : Fin 4), ·)).length)) = 0 := by
          rw [countTag, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx
          have hmem := List.mem_of_mem_take hx
          simp only [List.mem_append, List.mem_map] at hmem
          rcases hmem with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp
        omega
      have hzx1 : z.take x₁.length = x₁ := by
        rw [hz_eq, List.append_assoc, List.append_assoc, List.append_assoc, List.take_left]
      rw [hzx1] at htake
      have hs0 : countTag 0 z =
          countTag 0 x₁ + countTag 0 u + countTag 0 x₂ + countTag 0 v + countTag 0 x₃ := by
        rw [hz_eq]; simp only [countTag_append]
      omega
    have hpref_gt : 2 * K < (x₁ ++ u ++ x₂ ++ v).length := by
      by_contra hle
      have htake0 : countTag 2 (z.take (x₁ ++ u ++ x₂ ++ v).length) = 0 := by
        have hdecomp : z = ((List.ofFn (g 0)).map ((0 : Fin 4), ·) ++
            (List.ofFn (g 1)).map ((1 : Fin 4), ·)) ++
            ((List.ofFn (g 2)).map ((2 : Fin 4), ·) ++
              (List.ofFn (g 3)).map ((3 : Fin 4), ·)) := by
          simp [z, encodeBlockL3, List.append_assoc]
        rw [hdecomp, List.take_append_of_le_length (by simp at hle ⊢; omega)]
        rw [countTag, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx
        have hmem := List.mem_of_mem_take hx
        simp only [List.mem_append, List.mem_map] at hmem
        rcases hmem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
      have hzp : z.take (x₁ ++ u ++ x₂ ++ v).length = x₁ ++ u ++ x₂ ++ v := by
        rw [hz_eq, List.take_left]
      rw [hzp] at htake0
      simp only [countTag_append] at htake0
      omega
    simp only [List.length_append] at hpref_gt
    omega
  · have h13 : 1 ≤ countTag 1 u + countTag 1 v := by omega
    have hx1_lt : x₁.length < 2 * K := by
      by_contra hge
      have htake : countTag 1 (z.take x₁.length) = K := by
        have hdecomp : z = ((List.ofFn (g 0)).map ((0 : Fin 4), ·) ++
            (List.ofFn (g 1)).map ((1 : Fin 4), ·)) ++
            ((List.ofFn (g 2)).map ((2 : Fin 4), ·) ++
              (List.ofFn (g 3)).map ((3 : Fin 4), ·)) := by
          simp [z, encodeBlockL3, List.append_assoc]
        rw [hdecomp, List.take_append, List.take_of_length_le (by simp; omega), countTag_append]
        have h1 : countTag 1 ((List.ofFn (g 0)).map ((0 : Fin 4), ·) ++
            (List.ofFn (g 1)).map ((1 : Fin 4), ·)) = K := by
          rw [countTag_append, countTag_map_ofFn, countTag_map_ofFn]
          simp
        have h2 : countTag 1 (((List.ofFn (g 2)).map ((2 : Fin 4), ·) ++
            (List.ofFn (g 3)).map ((3 : Fin 4), ·)).take
              (x₁.length - ((List.ofFn (g 0)).map ((0 : Fin 4), ·) ++
                (List.ofFn (g 1)).map ((1 : Fin 4), ·)).length)) = 0 := by
          rw [countTag, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx
          have hmem := List.mem_of_mem_take hx
          simp only [List.mem_append, List.mem_map] at hmem
          rcases hmem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
        omega
      have hzx1 : z.take x₁.length = x₁ := by
        rw [hz_eq, List.append_assoc, List.append_assoc, List.append_assoc, List.take_left]
      rw [hzx1] at htake
      have hs1 : countTag 1 z =
          countTag 1 x₁ + countTag 1 u + countTag 1 x₂ + countTag 1 v + countTag 1 x₃ := by
        rw [hz_eq]; simp only [countTag_append]
      omega
    have hpref_gt : 3 * K < (x₁ ++ u ++ x₂ ++ v).length := by
      by_contra hle
      have htake0 : countTag 3 (z.take (x₁ ++ u ++ x₂ ++ v).length) = 0 := by
        rw [show z = ((List.ofFn (g 0)).map ((0 : Fin 4), ·) ++
              (List.ofFn (g 1)).map ((1 : Fin 4), ·) ++
              (List.ofFn (g 2)).map ((2 : Fin 4), ·)) ++
              (List.ofFn (g 3)).map ((3 : Fin 4), ·) from rfl,
          List.take_append_of_le_length (by simp at hle ⊢; omega)]
        rw [countTag, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx
        have hmem := List.mem_of_mem_take hx
        simp only [List.mem_append, List.mem_map] at hmem
        rcases hmem with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp
      have hzp : z.take (x₁ ++ u ++ x₂ ++ v).length = x₁ ++ u ++ x₂ ++ v := by
        rw [hz_eq, List.take_left]
      rw [hzp] at htake0
      simp only [countTag_append] at htake0
      omega
    simp only [List.length_append] at hpref_gt
    omega

private lemma langL3_mem_cIC_rlP_succ (n : ℕ) :
    (cIC (.rlP (n + 1))).mem (AlphaL3 n) (langL3 n) := by
  classical
  have huniv_rlP : ∀ (U : Finset (AlphaL3 n)), U.card ≤ n →
      Language.HasRightLinearRuleBound (n + 1) (⊤ : Language { x : AlphaL3 n // x ∈ U }) := by
    intro U hU
    let loopRules : Finset (RightLinearRule { x : AlphaL3 n // x ∈ U } Unit) :=
      (Finset.univ : Finset { x : AlphaL3 n // x ∈ U }).image fun a ↦ ⟨(), [a], some ()⟩
    let G : RightLinearGrammar { x : AlphaL3 n // x ∈ U } :=
      ⟨Unit, inferInstance, (), insert ⟨(), [], none⟩ loopRules⟩
    have hcard : G.rules.card ≤ n + 1 := by
      calc G.rules.card ≤ loopRules.card + 1 := Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset { x : AlphaL3 n // x ∈ U }).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ = U.card + 1 := by rw [Finset.card_univ, Fintype.card_coe]
        _ ≤ n + 1 := Nat.add_le_add_right hU 1
    refine ⟨G, hcard, ?_⟩
    ext w
    rw [RightLinearGrammar.mem_language_iff]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    clear * -
    induction w with
    | nil => exact RightLinearGrammar.Generates.term (Finset.mem_insert_self _ _)
    | cons a w ih =>
      rw [← List.singleton_append]
      refine RightLinearGrammar.Generates.nonterm ?_ ih
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
  have hUB_card : (Finset.univ.filter fun x : AlphaL3 n ↦ x.1 = 1).card ≤ n := by
    have heq : (Finset.univ.filter fun x : AlphaL3 n ↦ x.1 = 1) =
        (Finset.univ : Finset (Fin n)).map ⟨fun i ↦ (1, i), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨t, i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h ↦ ⟨i, Prod.ext h.symm rfl⟩,
             fun ⟨_, h⟩ ↦ ((Prod.mk.inj h).1).symm⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hUC_card : (Finset.univ.filter fun x : AlphaL3 n ↦ x.1 = 2).card ≤ n := by
    have heq : (Finset.univ.filter fun x : AlphaL3 n ↦ x.1 = 2) =
        (Finset.univ : Finset (Fin n)).map ⟨fun i ↦ (2, i), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨t, i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h ↦ ⟨i, Prod.ext h.symm rfl⟩,
             fun ⟨_, h⟩ ↦ ((Prod.mk.inj h).1).symm⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let GP : ContextualGrammar (AlphaL3 n) (.rlP (n + 1)) :=
    { pairs :=
        [ { subalphabet := Finset.univ.filter fun x ↦ x.1 = 1
            selLang := ⊤
            sel_mem := huniv_rlP _ hUB_card
            contexts := contextsPn n
            contexts_nonempty := fun _ h ↦ by
              obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp h; exact Or.inl (by simp) },
          { subalphabet := Finset.univ.filter fun x ↦ x.1 = 2
            selLang := ⊤
            sel_mem := huniv_rlP _ hUC_card
            contexts := contextsQn n
            contexts_nonempty := fun _ h ↦ by
              obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp h; exact Or.inl (by simp) } ]
      axioms := axiomsL3 n }
  refine ⟨GP, ?_⟩
  have hstep : ∀ x y, GP.InternalStep x y ↔ (grammarL3 n).InternalStep x y := by
    intro x y
    rw [ContextualGrammar.internalStep_iff, ContextualGrammar.internalStep_iff]
    simp only [GP, grammarL3, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨sp, rfl | rfl, r⟩
      · exact ⟨_, Or.inl rfl, r⟩
      · exact ⟨_, Or.inr rfl, r⟩
    · rintro ⟨sp, rfl | rfl, r⟩
      · exact ⟨_, Or.inl rfl, r⟩
      · exact ⟨_, Or.inr rfl, r⟩
  ext z
  rw [langL3, ContextualGrammar.mem_internalLanguage_iff,
    ContextualGrammar.mem_internalLanguage_iff]
  exact exists_congr fun x ↦ and_congr Iff.rfl (ContextualGrammar.internalDerives_congr hstep x z)

private lemma card_list_fin_length_eq (n L : ℕ) :
    ((finite_length_le (Fin n) L).toFinset.filter fun w ↦ w.length = L).card = n ^ L := by
  let e : (Fin L → Fin n) ↪ List (Fin n) := ⟨List.ofFn, List.ofFn_injective⟩
  have heq : ((finite_length_le (Fin n) L).toFinset.filter fun w ↦ w.length = L) =
      Finset.univ.map e := by
    ext w
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_map,
      Finset.mem_univ, true_and, e, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨fun i ↦ w[i.val], List.ofFn_getElem⟩
    · rintro ⟨f, rfl⟩
      exact ⟨by change (List.ofFn f).length ≤ L; simp, by simp⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma langL3_notMem_cIC_rlP {n : ℕ} (hn : 1 ≤ n) :
    ¬ (cIC (.rlP n)).mem (AlphaL3 n) (langL3 n) := by
  classical
  rintro ⟨G', hG'⟩
  let M : ℕ := max G'.maxAxiomLen G'.maxContextLen
  rcases eq_or_lt_of_le hn with rfl | hn2
  · -- Case `n = 1`: every selection language is a subsingleton, so `x₂.length` is bounded!
    have hfin_sp : ∀ sp ∈ G'.pairs, (sp.liftLang : Set (List (AlphaL3 1))).Finite := fun sp _ ↦
      ((sp.sel_mem.map Subtype.val).finite_of_le_one)
    let Bmax : ℕ :=
      (G'.pairs.attach.map fun ⟨sp, hsp⟩ ↦ (hfin_sp sp hsp).toFinset.sup List.length).foldr max 0
    have hB_le : ∀ (sp : SelectionPair (AlphaL3 1) (.rlP 1)) (hsp : sp ∈ G'.pairs)
        (w : List (AlphaL3 1)), w ∈ sp.liftLang → w.length ≤ Bmax := by
      intro sp hsp w hw
      have h1 : w.length ≤ (hfin_sp sp hsp).toFinset.sup List.length :=
        Finset.le_sup (f := List.length) ((hfin_sp sp hsp).mem_toFinset.mpr hw)
      have h2 : ∀ (ns : List ℕ) (m : ℕ), m ∈ ns → m ≤ ns.foldr max 0 := by
        intro ns m hm; induction ns with
        | nil => cases hm
        | cons a ns ih =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact le_max_left _ _
          · exact (ih hm').trans (le_max_right _ _)
      exact h1.trans (h2 _ _ (List.mem_map.mpr ⟨⟨sp, hsp⟩, List.mem_attach _ _, rfl⟩))
    let K : ℕ := M + Bmax + 1
    let g₀ : Fin 4 → Fin K → Fin 1 := fun _ _ ↦ 0
    let z := encodeBlockL3 K g₀
    have hz_mem : z ∈ G'.internalLanguage := hG'.symm ▸ encodeBlockL3_mem (by omega) g₀
    have hz_not_ax : z ∉ G'.axioms := by
      intro hax
      have hle := G'.length_le_maxAxiomLen hax
      have hzl : z.length = 4 * K := by simp [z, encodeBlockL3]; omega
      have hM : G'.maxAxiomLen ≤ M := le_max_left _ _
      omega
    obtain ⟨w', hw'_mem, sp, hsp, x₁, x₂, x₃, ⟨u, v⟩, huv, rfl, hx₂, hz_eq⟩ :=
      G'.exists_prev_of_mem_internalLanguage hz_mem hz_not_ax
    have hge := step_encodeBlockL3_x2_length_ge hG' hsp huv hw'_mem hz_eq
    have hle := hB_le sp hsp x₂ hx₂
    have hMc : G'.maxContextLen ≤ M := le_max_right _ _
    omega
  · -- Case `2 ≤ n`: exponential counting bound across `Z_K'`!
    have hn_ge2 : 2 ≤ n := hn2
    let pairCtx : Finset (Σ i : Fin G'.pairs.length,
        { uv // uv ∈ (G'.pairs[i.val]).contexts }) := Finset.univ
    -- Upper bound `Z_K'.card` for EVERY `K ≥ M + 1`
    have hcard_bound : ∀ K : ℕ, M + 1 ≤ K →
        n ^ (K - M) ≤ pairCtx.card * n * (4 * K + 1) ^ 3 * (n - 1) ^ (K - M) := by
      intro K hKM
      have hK_pos : 1 ≤ K := by omega
      let ZK : Finset (List (Fin n)) :=
        Finset.univ.image fun g : Fin 4 → Fin K → Fin n ↦ (encodeBlockL3 K g).map Prod.snd
      have hZK_card : ZK.card = n ^ (4 * K) := by
        rw [Finset.card_image_of_injective _ (map_snd_encodeBlockL3_injective n K),
          Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm K 4]
      -- For each `(i, uv)`, `t ∈ Fin (4 * K + 1)`, `l₁ ∈ Fin (4 * K + 1)`, define the set of
      -- projected words built from `y₂ ∈ map snd liftLang` of length `t` and `rem` of length
      -- `4 * K - t - (uv.1.length + uv.2.length)`.
      let buildSet (pc : Σ i : Fin G'.pairs.length, { uv // uv ∈ (G'.pairs[i.val]).contexts })
          (t l₁ : Fin (4 * K + 1)) : Finset (List (Fin n)) :=
        if ht_ge : K - M ≤ t.val ∧
            t.val + (pc.2.1.1.length + pc.2.1.2.length) ≤ 4 * K then
          let sp := G'.pairs[pc.1.val]
          let S_y2 : Finset (List (Fin n)) :=
            (finite_length_le (Fin n) t.val).toFinset.filter fun y₂ ↦
              y₂ ∈ Language.map Prod.snd sp.liftLang ∧ y₂.length = t.val
          let Lrem := 4 * K - t.val - (pc.2.1.1.length + pc.2.1.2.length)
          let S_rem : Finset (List (Fin n)) :=
            (finite_length_le (Fin n) Lrem).toFinset.filter fun r ↦ r.length = Lrem
          (S_y2 ×ˢ S_rem).image fun yr ↦
            yr.2.take l₁.val ++ pc.2.1.1.map Prod.snd ++ yr.1 ++
              pc.2.1.2.map Prod.snd ++ yr.2.drop l₁.val
        else ∅
      have hZK_sub : ZK ⊆ pairCtx.biUnion fun pc ↦
          Finset.univ.biUnion fun t : Fin (4 * K + 1) ↦
            Finset.univ.biUnion fun l₁ : Fin (4 * K + 1) ↦ buildSet pc t l₁ := by
        intro w hw
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hw
        let z := encodeBlockL3 K g
        have hz_mem : z ∈ G'.internalLanguage := hG'.symm ▸ encodeBlockL3_mem hK_pos g
        have hzl : z.length = 4 * K := by simp [z, encodeBlockL3]; omega
        have hz_not_ax : z ∉ G'.axioms := by
          intro hax
          have hle := G'.length_le_maxAxiomLen hax
          have hMa : G'.maxAxiomLen ≤ M := le_max_left _ _
          omega
        obtain ⟨w', hw'_mem, sp, hsp, x₁, x₂, x₃, uv, huv, rfl, hx₂, hz_eq⟩ :=
          G'.exists_prev_of_mem_internalLanguage hz_mem hz_not_ax
        have ht_lo : K - M ≤ x₂.length := by
          have := step_encodeBlockL3_x2_length_ge hG' hsp huv hw'_mem hz_eq
          have hMc : G'.maxContextLen ≤ M := le_max_right _ _
          omega
        have htot_len : x₁.length + uv.1.length + x₂.length + uv.2.length + x₃.length = 4 * K := by
          have := congrArg List.length hz_eq
          simp only [hzl, List.length_append] at this; omega
        let idx : Fin G'.pairs.length := ⟨G'.pairs.idxOf sp, List.idxOf_lt_length_iff.mpr hsp⟩
        have hsp_eq : G'.pairs[idx.val] = sp :=
          List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hsp)
        let pc : Σ i : Fin G'.pairs.length, { uv // uv ∈ (G'.pairs[i.val]).contexts } :=
          ⟨idx, ⟨uv, hsp_eq ▸ huv⟩⟩
        let tFin : Fin (4 * K + 1) := ⟨x₂.length, by omega⟩
        let l₁Fin : Fin (4 * K + 1) := ⟨x₁.length, by omega⟩
        refine Finset.mem_biUnion.mpr ⟨pc, Finset.mem_univ pc,
          Finset.mem_biUnion.mpr ⟨tFin, Finset.mem_univ tFin,
            Finset.mem_biUnion.mpr ⟨l₁Fin, Finset.mem_univ l₁Fin, ?_⟩⟩⟩
        have hcond : K - M ≤ tFin.val ∧
            tFin.val + (pc.2.1.1.length + pc.2.1.2.length) ≤ 4 * K := by
          simp only [tFin, pc]; omega
        dsimp only [buildSet]
        split_ifs with h
        swap
        · exact absurd hcond h
        refine Finset.mem_image.mpr
          ⟨(x₂.map Prod.snd, (x₁ ++ x₃).map Prod.snd), ?_, ?_⟩
        · rw [Finset.mem_product]
          refine ⟨Finset.mem_filter.mpr ⟨?_, ?_, by simp [tFin]⟩,
            Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
          · refine (finite_length_le _ _).mem_toFinset.mpr ?_
            change (x₂.map Prod.snd).length ≤ _
            simp [tFin]
          · rw [hsp_eq]; exact ⟨x₂, hx₂, rfl⟩
          · refine (finite_length_le _ _).mem_toFinset.mpr ?_
            change ((x₁ ++ x₃).map Prod.snd).length ≤ _
            simp [pc, tFin]; omega
          · simp only [List.length_map, List.length_append, pc, tFin]; omega
        · dsimp only [l₁Fin, pc]
          rw [List.map_append, List.take_left' (by simp), List.drop_left' (by simp)]
          change _ = z.map Prod.snd
          rw [hz_eq]
          simp [List.map_append, List.append_assoc]
      have hbuild_card : ∀ pc (t l₁ : Fin (4 * K + 1)),
          (buildSet pc t l₁).card ≤
            n * (4 * K + 1) * (n - 1) ^ (K - M) * n ^ (3 * K + M) := by
        intro pc t l₁
        dsimp only [buildSet]
        split_ifs with hcond2
        · let sp := G'.pairs[pc.1.val]
          have hrlP_map : Language.HasRightLinearRuleBound n
              (Language.map Prod.snd sp.liftLang) :=
            (sp.sel_mem.map Subtype.val).map Prod.snd
          let S_y2 : Finset (List (Fin n)) :=
            (finite_length_le (Fin n) t.val).toFinset.filter fun y₂ ↦
              y₂ ∈ Language.map Prod.snd sp.liftLang ∧ y₂.length = t.val
          let Lrem := 4 * K - t.val - (pc.2.1.1.length + pc.2.1.2.length)
          let S_rem : Finset (List (Fin n)) :=
            (finite_length_le (Fin n) Lrem).toFinset.filter fun r ↦ r.length = Lrem
          have hy2_le : S_y2.card ≤ n * (4 * K + 1) * (n - 1) ^ t.val := by
            have h1 := hrlP_map.card_words_of_length_le hn_ge2 S_y2 t.val fun w hw ↦ by
              have hf := (Finset.mem_filter.mp hw).2
              exact ⟨hf.1, hf.2.le⟩
            have ht_le : t.val + 1 ≤ 4 * K + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ t.isLt)
            exact h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n ht_le))
          have hrem_le : S_rem.card ≤ n ^ (4 * K - t.val) := by
            rw [card_list_fin_length_eq n Lrem]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          have hpow_comb : (n - 1) ^ t.val * n ^ (4 * K - t.val) ≤
              (n - 1) ^ (K - M) * n ^ (3 * K + M) := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcond2.1
            have ht4K : t.val ≤ 4 * K := by omega
            have h4Kt : 4 * K - t.val + d = 3 * K + M := by omega
            rw [hd] at h4Kt
            rw [hd, pow_add, mul_assoc]
            refine Nat.mul_le_mul_left _ ?_
            rw [← h4Kt, pow_add, mul_comm (n ^ _)]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : n - 1 ≤ n) d)
          calc ((S_y2 ×ˢ S_rem).image _).card
              ≤ (S_y2 ×ˢ S_rem).card := Finset.card_image_le
            _ = S_y2.card * S_rem.card := Finset.card_product _ _
            _ ≤ (n * (4 * K + 1) * (n - 1) ^ t.val) * n ^ (4 * K - t.val) :=
                Nat.mul_le_mul hy2_le hrem_le
            _ = n * (4 * K + 1) * ((n - 1) ^ t.val * n ^ (4 * K - t.val)) := by ring
            _ ≤ n * (4 * K + 1) * ((n - 1) ^ (K - M) * n ^ (3 * K + M)) :=
                Nat.mul_le_mul_left _ hpow_comb
            _ = n * (4 * K + 1) * (n - 1) ^ (K - M) * n ^ (3 * K + M) := by ring
        · simp
      let B_term := n * (4 * K + 1) * (n - 1) ^ (K - M) * n ^ (3 * K + M)
      have htot_le : ZK.card ≤ pairCtx.card * (4 * K + 1) * (4 * K + 1) * B_term := by
        calc ZK.card
            ≤ (pairCtx.biUnion fun pc ↦ Finset.univ.biUnion fun t ↦
                Finset.univ.biUnion fun l₁ ↦ buildSet pc t l₁).card := Finset.card_le_card hZK_sub
          _ ≤ ∑ pc ∈ pairCtx, (Finset.univ.biUnion fun t : Fin (4 * K + 1) ↦
                Finset.univ.biUnion fun l₁ : Fin (4 * K + 1) ↦ buildSet pc t l₁).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _pc ∈ pairCtx, (4 * K + 1) * ((4 * K + 1) * B_term) := by
              refine Finset.sum_le_sum fun pc _ ↦ ?_
              calc (Finset.univ.biUnion fun t : Fin (4 * K + 1) ↦
                      Finset.univ.biUnion fun l₁ : Fin (4 * K + 1) ↦ buildSet pc t l₁).card
                  ≤ ∑ t : Fin (4 * K + 1),
                      (Finset.univ.biUnion fun l₁ : Fin (4 * K + 1) ↦ buildSet pc t l₁).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _t : Fin (4 * K + 1), (4 * K + 1) * B_term := by
                    refine Finset.sum_le_sum fun t _ ↦ ?_
                    calc (Finset.univ.biUnion fun l₁ : Fin (4 * K + 1) ↦ buildSet pc t l₁).card
                        ≤ ∑ l₁ : Fin (4 * K + 1), (buildSet pc t l₁).card := Finset.card_biUnion_le
                      _ ≤ ∑ _l₁ : Fin (4 * K + 1), B_term :=
                          Finset.sum_le_sum fun l₁ _ ↦ hbuild_card pc t l₁
                      _ = (4 * K + 1) * B_term := by simp
                _ = (4 * K + 1) * ((4 * K + 1) * B_term) := by simp
          _ = pairCtx.card * (4 * K + 1) * (4 * K + 1) * B_term := by simp; ring
      rw [hZK_card] at htot_le
      have hpow_split : n ^ (4 * K) = n ^ (K - M) * n ^ (3 * K + M) := by
        rw [← pow_add, show K - M + (3 * K + M) = 4 * K from by omega]
      have hrhs_eq : pairCtx.card * (4 * K + 1) * (4 * K + 1) * B_term =
          (pairCtx.card * n * (4 * K + 1) ^ 3 * (n - 1) ^ (K - M)) * n ^ (3 * K + M) := by
        dsimp only [B_term]; ring
      rw [hpow_split, hrhs_eq] at htot_le
      exact Nat.le_of_mul_le_mul_right htot_le (Nat.pow_pos (by omega))
    -- Choose `D` large enough that `(pairCtx.card * n) * (4 * K + 1)^3 * (n - 1)^(D + 4) < n^(D +
    -- 4)`
    let C₀ := pairCtx.card * n
    let D := max (4 * M + 17) (24 * 125 * (C₀ + 1) * (n - 1) ^ 4)
    let K := M + D + 4
    have hKM : M + 1 ≤ K := by omega
    have hKM_sub : K - M = D + 4 := by omega
    have hle := hcard_bound K hKM
    rw [hKM_sub] at hle
    -- Binomial lower bound `((D + 4).choose 4) * (n - 1) ^ D ≤ n ^ (D + 4)`
    have hbinom : (D + 4).choose 4 * (n - 1) ^ D ≤ n ^ (D + 4) := by
      have hn1 : (n - 1) + 1 = n := by omega
      conv_rhs => rw [← hn1, add_pow]
      refine le_trans ?_ (Finset.single_le_sum (fun m _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : D < D + 4 + 1)))
      have hch : (D + 4).choose D = (D + 4).choose 4 := by
        rw [← Nat.choose_symm (by omega : D ≤ D + 4)]
        simp
      rw [one_pow, hch]
      simp only [Nat.cast_id]
      exact le_of_eq (by ring)
    have hdesc : 24 * (D + 4).choose 4 = (D + 4) * (D + 3) * (D + 2) * (D + 1) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose (D + 4) 4
      have hfact : Nat.factorial 4 = 24 := by decide
      have hdf : (D + 4).descFactorial 4 = (D + 4) * (D + 3) * (D + 2) * (D + 1) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
        ring
      rw [hfact, hdf] at h1
      exact h1.symm
    have h4K1_le : 4 * K + 1 ≤ 5 * (D + 2) := by
      have hD1 : 4 * M + 17 ≤ D := le_max_left _ _
      dsimp only [K]; omega
    have hcube_le : (4 * K + 1) ^ 3 ≤ 125 * ((D + 2) * (D + 3) * (D + 4)) := by
      have h2 : 4 * K + 1 ≤ 5 * (D + 3) := by omega
      have h3 : 4 * K + 1 ≤ 5 * (D + 4) := by omega
      calc (4 * K + 1) ^ 3
          = (4 * K + 1) * (4 * K + 1) * (4 * K + 1) := by ring
        _ ≤ (5 * (D + 2)) * (5 * (D + 3)) * (5 * (D + 4)) :=
            Nat.mul_le_mul (Nat.mul_le_mul h4K1_le h2) h3
        _ = 125 * ((D + 2) * (D + 3) * (D + 4)) := by ring
    have hD2 : 24 * 125 * (C₀ + 1) * (n - 1) ^ 4 ≤ D := le_max_right _ _
    have hchoose_gt : C₀ * (4 * K + 1) ^ 3 * (n - 1) ^ 4 < (D + 4).choose 4 := by
      have hmul24 : 24 * (C₀ * (4 * K + 1) ^ 3 * (n - 1) ^ 4) < 24 * (D + 4).choose 4 := by
        rw [hdesc]
        have hpos_prod : 0 < (D + 2) * (D + 3) * (D + 4) := by positivity
        have hpos_pow : 0 < (n - 1) ^ 4 := Nat.pow_pos (by omega)
        calc 24 * (C₀ * (4 * K + 1) ^ 3 * (n - 1) ^ 4)
            ≤ 24 * (C₀ * (125 * ((D + 2) * (D + 3) * (D + 4))) * (n - 1) ^ 4) :=
              Nat.mul_le_mul_left 24 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₀ hcube_le))
          _ = (24 * 125 * C₀ * (n - 1) ^ 4) * ((D + 2) * (D + 3) * (D + 4)) := by ring
          _ < (D + 1) * ((D + 2) * (D + 3) * (D + 4)) := by
              refine Nat.mul_lt_mul_of_pos_right ?_ hpos_prod
              have hlt1 : 24 * 125 * C₀ * (n - 1) ^ 4 <
                  24 * 125 * (C₀ + 1) * (n - 1) ^ 4 := by
                have hlt0 : 24 * 125 * C₀ < 24 * 125 * (C₀ + 1) := by omega
                exact Nat.mul_lt_mul_of_pos_right hlt0 hpos_pow
              omega
          _ = (D + 4) * (D + 3) * (D + 2) * (D + 1) := by ring
      omega
    have hstrict : C₀ * (4 * K + 1) ^ 3 * (n - 1) ^ (D + 4) < n ^ (D + 4) := by
      have hpos_powD : 0 < (n - 1) ^ D := Nat.pow_pos (by omega)
      calc C₀ * (4 * K + 1) ^ 3 * (n - 1) ^ (D + 4)
          = (C₀ * (4 * K + 1) ^ 3 * (n - 1) ^ 4) * (n - 1) ^ D := by rw [pow_add]; ring
        _ < (D + 4).choose 4 * (n - 1) ^ D :=
            Nat.mul_lt_mul_of_pos_right hchoose_gt hpos_powD
        _ ≤ n ^ (D + 4) := hbinom
    exact absurd hle (not_le_of_gt hstrict)

/-- **Lemma 3.3 (`\label{ic-comp-l3}`, `ic-hier-comp-rev.tex` lines 819–839)**:
for every `n ≥ 1`, `langL3 n = L(grammarL3 n)` belongs to `cIC(MON) \ cIC(RL_n^P)` (and moreover
lies in `cIC(RL_{n+1}^P)`). -/
theorem ic_comp_l3 {n : ℕ} (hn : 1 ≤ n) :
    (cIC .mon).mem (AlphaL3 n) (langL3 n) ∧
    (cIC (.rlP (n + 1))).mem (AlphaL3 n) (langL3 n) ∧
    ¬ (cIC (.rlP n)).mem (AlphaL3 n) (langL3 n) :=
  ⟨⟨grammarL3 n, rfl⟩, langL3_mem_cIC_rlP_succ n, langL3_notMem_cIC_rlP hn⟩

end Lemma33

end Papers.arxiv_2309_08724
