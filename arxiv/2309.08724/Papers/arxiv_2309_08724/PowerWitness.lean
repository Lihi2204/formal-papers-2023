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

import Mathlib.Tactic.FinCases

/-!
# Witness Grammar for Non-Power-Separating Selection: Lemma 3.1

This module formalizes **Lemma 3.1 (`ic_comp_l1`)** (`\label{ic-comp-l1}`, `ic-hier-comp-rev.tex`
lines 683–794) of `arXiv:2309.08724`: over `V = {a, b, c, d, e}`, the contextual grammar
`G = (V, {(S₁, C₁), (S₂, C₂)}, {c})` with `S₁ = {b}^* {c}`, `C₁ = {(ab, ab)}`, `S₂ = {aa}^*`, and
`C₂ = {(d, e)}` generates a language in `(cIC(RL_1^V) ∩ cIC(RL_2^P) ∩ cIC(REG_2^Z)) \ cIC(PS)`.
-/

public section

open scoped Computability
open PaperLib

namespace Papers.arxiv_2309_08724

/-! ## Lemma 3.1 -/

/-- Five-letter alphabet `V = {a, b, c, d, e}` of Lemma 3.1 (`ic-hier-comp-rev.tex`, line 684). -/
inductive AlphaL1 : Type
  | a | b | c | d | e
deriving DecidableEq, Repr

namespace AlphaL1

instance instFintype : Fintype AlphaL1 where
  elems := {.a, .b, .c, .d, .e}
  complete x := by cases x <;> simp

end AlphaL1

section Lemma31

/-- Selection language `S₁ = {b}^* {c}` of Lemma 3.1 over `{ x : AlphaL1 // x ∈ Finset.univ }`. -/
def selL1S1 : Language { x : AlphaL1 // x ∈ (Finset.univ : Finset AlphaL1) } :=
  { w | ∃ m : ℕ,
    w = List.replicate m ⟨.b, Finset.mem_univ _⟩ ++ [⟨.c, Finset.mem_univ _⟩] }

/-- Selection language `S₂ = {aa}^*` of Lemma 3.1 over `{ x : AlphaL1 // x ∈ Finset.univ }`. -/
def selL1S2 : Language { x : AlphaL1 // x ∈ (Finset.univ : Finset AlphaL1) } :=
  { w | ∃ r : ℕ, w = List.replicate (2 * r) ⟨.a, Finset.mem_univ _⟩ }

private lemma selL1S1_rl :
    Language.HasRightLinearVarBound 1 selL1S1 ∧ Language.HasRightLinearRuleBound 2 selL1S1 := by
  let bSub : { x : AlphaL1 // x ∈ (Finset.univ : Finset AlphaL1) } := ⟨.b, Finset.mem_univ _⟩
  let cSub : { x : AlphaL1 // x ∈ (Finset.univ : Finset AlphaL1) } := ⟨.c, Finset.mem_univ _⟩
  let G : RightLinearGrammar { x : AlphaL1 // x ∈ (Finset.univ : Finset AlphaL1) } :=
    ⟨Unit, inferInstance, (), {⟨(), [bSub], some ()⟩, ⟨(), [cSub], none⟩}⟩
  have hlang : G.language = selL1S1 := by
    ext w
    rw [RightLinearGrammar.mem_language_iff]
    constructor
    · intro hg
      change ∃ m : ℕ, w = List.replicate m bSub ++ [cSub]
      generalize G.initial = q at hg
      induction hg with
      | term hr =>
        rcases Finset.mem_insert.mp hr with h1 | h2
        · cases congrArg RightLinearRule.rhs h1
        · have hw : _ = [cSub] := congrArg RightLinearRule.prefixWord (Finset.mem_singleton.mp h2)
          exact ⟨0, by simpa using hw⟩
      | nonterm hr _ ih =>
        rcases Finset.mem_insert.mp hr with h1 | h2
        · have hp := congrArg RightLinearRule.prefixWord h1
          dsimp only at hp
          obtain ⟨m, hm⟩ := ih
          exact ⟨m + 1, by simp [hp, hm, List.replicate_succ]⟩
        · cases congrArg RightLinearRule.rhs (Finset.mem_singleton.mp h2)
    · rintro ⟨m, rfl⟩
      induction m with
      | zero =>
        exact RightLinearGrammar.Generates.term
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      | succ m ih =>
        rw [List.replicate_succ, ← List.singleton_append, List.append_assoc]
        exact RightLinearGrammar.Generates.nonterm (Finset.mem_insert_self _ _) ih
  exact ⟨⟨G, Fintype.card_unit.le, hlang⟩, ⟨G, Finset.card_insert_le _ _, hlang⟩⟩

private lemma selL1S2_rl :
    Language.HasRightLinearVarBound 1 selL1S2 ∧ Language.HasRightLinearRuleBound 2 selL1S2 := by
  let aSub : { x : AlphaL1 // x ∈ (Finset.univ : Finset AlphaL1) } := ⟨.a, Finset.mem_univ _⟩
  let G : RightLinearGrammar { x : AlphaL1 // x ∈ (Finset.univ : Finset AlphaL1) } :=
    ⟨Unit, inferInstance, (), {⟨(), [aSub, aSub], some ()⟩, ⟨(), [], none⟩}⟩
  have hlang : G.language = selL1S2 := by
    ext w
    rw [RightLinearGrammar.mem_language_iff]
    constructor
    · intro hg
      change ∃ r : ℕ, w = List.replicate (2 * r) aSub
      generalize G.initial = q at hg
      induction hg with
      | term hr =>
        rcases Finset.mem_insert.mp hr with h1 | h2
        · cases congrArg RightLinearRule.rhs h1
        · have hw : _ = [] := congrArg RightLinearRule.prefixWord (Finset.mem_singleton.mp h2)
          exact ⟨0, by simpa using hw⟩
      | nonterm hr _ ih =>
        rcases Finset.mem_insert.mp hr with h1 | h2
        · have hp := congrArg RightLinearRule.prefixWord h1
          dsimp only at hp
          obtain ⟨r, hr_eq⟩ := ih
          refine ⟨r + 1, ?_⟩
          rw [show 2 * (r + 1) = 2 + 2 * r from by omega, List.replicate_add, hp, hr_eq]
          rfl
        · cases congrArg RightLinearRule.rhs (Finset.mem_singleton.mp h2)
    · rintro ⟨r, rfl⟩
      induction r with
      | zero =>
        exact RightLinearGrammar.Generates.term
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      | succ r ih =>
        rw [show 2 * (r + 1) = 2 + 2 * r from by omega, List.replicate_add]
        exact RightLinearGrammar.Generates.nonterm (Finset.mem_insert_self _ _) ih
  exact ⟨⟨G, Fintype.card_unit.le, hlang⟩, ⟨G, Finset.card_insert_le _ _, hlang⟩⟩

/-- The internal contextual grammar `G = (V, {(S₁, C₁), (S₂, C₂)}, {c})` of Lemma 3.1
(`ic-hier-comp-rev.tex`, lines 684–690), viewed in `RL_1^V`. -/
def grammarL1 : ContextualGrammar AlphaL1 (.rlV 1) where
  pairs :=
    [ { subalphabet := Finset.univ
        selLang := selL1S1
        sel_mem := selL1S1_rl.1
        contexts := {([.a, .b], [.a, .b])}
        contexts_nonempty := fun _ h ↦ by
          rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) },
      { subalphabet := Finset.univ
        selLang := selL1S2
        sel_mem := selL1S2_rl.1
        contexts := {([.d], [.e])}
        contexts_nonempty := fun _ h ↦ by
          rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) } ]
  axioms := {[.c]}

/-- The witness language `L = L(G)` of Lemma 3.1 (`ic-hier-comp-rev.tex`, line 690). -/
def langL1 : Language AlphaL1 := grammarL1.internalLanguage

private lemma mem_lift_selL1S1_iff (w : List AlphaL1) :
    w ∈ (grammarL1.pairs[0]).liftLang ↔ ∃ m : ℕ, w = List.replicate m .b ++ [.c] := by
  simp only [grammarL1, SelectionPair.mem_liftLang_iff, selL1S1]
  constructor
  · rintro ⟨u, ⟨m, rfl⟩, rfl⟩
    exact ⟨m, by simp [List.map_replicate]⟩
  · rintro ⟨m, rfl⟩
    refine ⟨List.replicate m ⟨.b, Finset.mem_univ _⟩ ++ [⟨.c, Finset.mem_univ _⟩], ⟨m, rfl⟩, ?_⟩
    simp [List.map_replicate]

private lemma mem_lift_selL1S2_iff (w : List AlphaL1) :
    w ∈ (grammarL1.pairs[1]).liftLang ↔ ∃ r : ℕ, w = List.replicate (2 * r) .a := by
  simp only [grammarL1, SelectionPair.mem_liftLang_iff, selL1S2]
  constructor
  · rintro ⟨u, ⟨r, rfl⟩, rfl⟩
    exact ⟨r, by simp [List.map_replicate]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨List.replicate (2 * r) ⟨.a, Finset.mem_univ _⟩, ⟨r, rfl⟩, by simp [List.map_replicate]⟩

private lemma grammarL1_step_iff (x y : List AlphaL1) :
    grammarL1.InternalStep x y ↔
      (∃ x₁ x₃ : List AlphaL1, ∃ m : ℕ,
        x = x₁ ++ (List.replicate m .b ++ [.c]) ++ x₃ ∧
        y = x₁ ++ [.a, .b] ++ (List.replicate m .b ++ [.c]) ++ [.a, .b] ++ x₃) ∨
      (∃ x₁ x₃ : List AlphaL1, ∃ r : ℕ,
        x = x₁ ++ List.replicate (2 * r) .a ++ x₃ ∧
        y = x₁ ++ [.d] ++ List.replicate (2 * r) .a ++ [.e] ++ x₃) := by
  rw [ContextualGrammar.internalStep_iff]
  constructor
  · rintro ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, hx₂, rfl⟩
    simp only [grammarL1, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl
    · simp only [Finset.mem_singleton] at huv; subst huv
      obtain ⟨m, rfl⟩ := (mem_lift_selL1S1_iff x₂).mp hx₂
      exact Or.inl ⟨x₁, x₃, m, rfl, rfl⟩
    · simp only [Finset.mem_singleton] at huv; subst huv
      obtain ⟨r, rfl⟩ := (mem_lift_selL1S2_iff x₂).mp hx₂
      exact Or.inr ⟨x₁, x₃, r, rfl, rfl⟩
  · rintro (⟨x₁, x₃, m, rfl, rfl⟩ | ⟨x₁, x₃, r, rfl, rfl⟩)
    · refine ⟨grammarL1.pairs[0], by simp [grammarL1], x₁, List.replicate m .b ++ [.c], x₃,
        ([.a, .b], [.a, .b]), by simp [grammarL1], rfl, ?_, rfl⟩
      exact (mem_lift_selL1S1_iff _).mpr ⟨m, rfl⟩
    · refine ⟨grammarL1.pairs[1], by simp [grammarL1], x₁, List.replicate (2 * r) .a, x₃,
        ([.d], [.e]), by simp [grammarL1], rfl, ?_, rfl⟩
      exact (mem_lift_selL1S2_iff _).mpr ⟨r, rfl⟩

/-- Structural invariant satisfied by every word `z ∈ langL1`. -/
private def InvL1 (z : List AlphaL1) : Prop :=
  (∃ Lz Rz : List AlphaL1,
    z = Lz ++ [.c] ++ Rz ∧ .c ∉ Lz ∧ .c ∉ Rz ∧
    Lz.count .a = Lz.count .b ∧ Rz.count .a = Lz.count .a ∧ Rz.count .b = Lz.count .a) ∧
  z.count .d = z.count .e ∧
  (z.count .d = 1 →
    ∃ p q : List AlphaL1, ∃ r : ℕ,
      z = p ++ ([.d] ++ List.replicate (2 * r) .a ++ [.e]) ++ q)

private lemma nonoverlap_bc_dae {x₁ x₃ p q : List AlphaL1} {m r : ℕ}
    (heq : x₁ ++ (List.replicate m .b ++ [.c]) ++ x₃ =
      p ++ ([.d] ++ List.replicate (2 * r) .a ++ [.e]) ++ q) :
    (∃ s, x₁ = p ++ ([.d] ++ List.replicate (2 * r) .a ++ [.e]) ++ s ∧
      q = s ++ (List.replicate m .b ++ [.c]) ++ x₃) ∨
    (∃ s, p = x₁ ++ (List.replicate m .b ++ [.c]) ++ s ∧
      x₃ = s ++ ([.d] ++ List.replicate (2 * r) .a ++ [.e]) ++ q) := by
  let X := List.replicate m AlphaL1.b ++ [AlphaL1.c]
  let D := [AlphaL1.d] ++ List.replicate (2 * r) AlphaL1.a ++ [AlphaL1.e]
  change x₁ ++ X ++ x₃ = p ++ D ++ q at heq
  have hXlen : X.length = m + 1 := by simp [X]
  have hDlen : D.length = 2 * r + 2 := by simp [D]
  by_cases h1 : p.length + D.length ≤ x₁.length
  · left
    have htake := congrArg (List.take x₁.length) heq
    have hl : (x₁ ++ X ++ x₃).take x₁.length = x₁ := by
      rw [List.append_assoc]; exact List.take_left
    have hr : (p ++ D ++ q).take x₁.length =
        (p ++ D) ++ q.take (x₁.length - (p.length + D.length)) := by
      rw [List.take_append, List.take_of_length_le (by rw [List.length_append]; exact h1),
        List.length_append]
    rw [hl, hr] at htake
    refine ⟨q.take (x₁.length - (p.length + D.length)), htake, ?_⟩
    have hap : x₁ ++ X ++ x₃ =
        p ++ D ++ (q.take (x₁.length - (p.length + D.length)) ++ X ++ x₃) := by
      conv_lhs => rw [htake]
      simp [List.append_assoc]
    exact List.append_cancel_left (heq.symm.trans hap)
  · by_cases h2 : x₁.length + X.length ≤ p.length
    · right
      have htake := congrArg (List.take p.length) heq.symm
      have hl : (p ++ D ++ q).take p.length = p := by
        rw [List.append_assoc]; exact List.take_left
      have hr : (x₁ ++ X ++ x₃).take p.length =
          (x₁ ++ X) ++ x₃.take (p.length - (x₁.length + X.length)) := by
        rw [List.take_append, List.take_of_length_le (by rw [List.length_append]; exact h2),
          List.length_append]
      rw [hl, hr] at htake
      refine ⟨x₃.take (p.length - (x₁.length + X.length)), htake, ?_⟩
      have hap : p ++ D ++ q =
          x₁ ++ X ++ (x₃.take (p.length - (x₁.length + X.length)) ++ D ++ q) := by
        conv_lhs => rw [htake]
        simp [List.append_assoc]
      exact List.append_cancel_left (heq.trans hap)
    · exfalso
      by_cases hxp : x₁.length ≤ p.length
      · have hget := congrArg (fun l : List AlphaL1 ↦ l[p.length]?) heq
        have hrhs : (p ++ D ++ q)[p.length]? = some AlphaL1.d := by
          rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
          simp [D]
        have hlhs_mem : (x₁ ++ X ++ x₃)[p.length]? ∈ X.map some := by
          rw [List.append_assoc, List.getElem?_append_right hxp,
            List.getElem?_append_left (by omega)]
          have hltX : p.length - x₁.length < X.length := by omega
          rw [List.getElem?_eq_getElem hltX]
          exact List.mem_map.mpr ⟨_, List.getElem_mem hltX, rfl⟩
        rw [hget, hrhs] at hlhs_mem
        simp [X] at hlhs_mem
      · let idxE := p.length + D.length - 1
        have hgetE : (p ++ D ++ q)[idxE]? = some AlphaL1.e := by
          rw [List.append_assoc, List.getElem?_append_right (by dsimp only [idxE]; omega),
            List.getElem?_append_left (by dsimp only [idxE]; omega)]
          have hidx : idxE - p.length = 2 * r + 1 := by dsimp only [idxE]; omega
          rw [hidx]
          simp [D]
        by_cases hEx : idxE < x₁.length + X.length
        · have hlhs_mem : (x₁ ++ X ++ x₃)[idxE]? ∈ X.map some := by
            rw [List.append_assoc, List.getElem?_append_right (by dsimp only [idxE] at *; omega),
              List.getElem?_append_left (by omega)]
            have hltX : idxE - x₁.length < X.length := by omega
            rw [List.getElem?_eq_getElem hltX]
            exact List.mem_map.mpr ⟨_, List.getElem_mem hltX, rfl⟩
          rw [heq, hgetE] at hlhs_mem
          simp [X] at hlhs_mem
        · let idxC := x₁.length + m
          have hgetC : (x₁ ++ X ++ x₃)[idxC]? = some AlphaL1.c := by
            rw [List.append_assoc, List.getElem?_append_right (by dsimp only [idxC]; omega),
              List.getElem?_append_left (by dsimp only [idxC]; omega)]
            have hsub : idxC - x₁.length = m := by dsimp only [idxC]; omega
            rw [hsub]
            simp [X]
          have hrhs_mem : (p ++ D ++ q)[idxC]? ∈ D.map some := by
            rw [List.append_assoc, List.getElem?_append_right (by dsimp only [idxC] at *; omega),
              List.getElem?_append_left (by dsimp only [idxC, idxE] at *; omega)]
            have hltD : idxC - p.length < D.length := by dsimp only [idxC, idxE] at *; omega
            rw [List.getElem?_eq_getElem hltD]
            exact List.mem_map.mpr ⟨_, List.getElem_mem hltD, rfl⟩
          rw [← heq, hgetC] at hrhs_mem
          simp [D] at hrhs_mem

private lemma invL1_of_mem_langL1 {z : List AlphaL1} (hz : z ∈ langL1) : InvL1 z := by
  obtain ⟨x, hx, hder⟩ := hz
  simp only [grammarL1, Finset.mem_singleton] at hx
  subst hx
  induction hder with
  | refl =>
    refine ⟨⟨[], [], rfl, by simp, by simp, rfl, rfl, rfl⟩, rfl, fun h ↦ by simp at h⟩
  | @tail z z' _ hstep ih =>
    obtain ⟨⟨Lz, Rz, hz_eq, hcL, hcR, habL, haR, hbR⟩, hde, hd1⟩ := ih
    rcases (grammarL1_step_iff z z').mp hstep with ⟨x₁, x₃, m, hzx, rfl⟩ | ⟨x₁, x₃, r, hzx, rfl⟩
    · have hcbm : AlphaL1.c ∉ x₁ ++ List.replicate m AlphaL1.b := by
        intro hm
        have hcnt : z.count AlphaL1.c = 1 := by
          rw [hz_eq, List.count_append, List.count_append, List.count_eq_zero.mpr hcL,
            List.count_eq_zero.mpr hcR]; rfl
        have hcnt2 : 2 ≤ z.count AlphaL1.c := by
          have hpos := List.count_pos_iff.mpr hm
          rw [hzx]
          simp only [List.count_append, List.count_singleton_self] at hpos ⊢
          omega
        omega
      have hsplit : x₁ ++ List.replicate m AlphaL1.b = Lz ∧ x₃ = Rz :=
        unique_split_of_notMem (by simpa [List.append_assoc] using hzx.symm.trans hz_eq) hcbm hcL
      rcases hsplit with ⟨hLz_eq, hx₃_eq⟩
      subst x₃
      refine ⟨⟨x₁ ++ [AlphaL1.a, AlphaL1.b] ++ List.replicate m AlphaL1.b,
        [AlphaL1.a, AlphaL1.b] ++ Rz,
        by simp [List.append_assoc], ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro hm; apply hcbm; simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with (hx₁ | (ha | hb | hf)) | hbm
        · exact Or.inl hx₁
        · cases ha
        · cases hb
        · cases hf
        · exact Or.inr hbm
      · simp [hcR]
      · have h1 : (x₁ ++ [AlphaL1.a, AlphaL1.b] ++ List.replicate m AlphaL1.b).count AlphaL1.a =
            Lz.count AlphaL1.a + 1 := by
          rw [← hLz_eq]; simp [List.count_append, List.count_replicate]
        have h2 : (x₁ ++ [AlphaL1.a, AlphaL1.b] ++ List.replicate m AlphaL1.b).count AlphaL1.b =
            Lz.count AlphaL1.b + 1 := by
          rw [← hLz_eq]; simp [List.count_append]; omega
        omega
      · have h1 : (x₁ ++ [AlphaL1.a, AlphaL1.b] ++ List.replicate m AlphaL1.b).count AlphaL1.a =
            Lz.count AlphaL1.a + 1 := by
          rw [← hLz_eq]; simp [List.count_append, List.count_replicate]
        rw [h1]; simp [haR]
      · have h1 : (x₁ ++ [AlphaL1.a, AlphaL1.b] ++ List.replicate m AlphaL1.b).count AlphaL1.a =
            Lz.count AlphaL1.a + 1 := by
          rw [← hLz_eq]; simp [List.count_append, List.count_replicate]
        rw [h1]; simp [hbR]
      · have hd_eq : (x₁ ++ [AlphaL1.a, AlphaL1.b] ++ (List.replicate m AlphaL1.b ++ [AlphaL1.c]) ++
            [AlphaL1.a, AlphaL1.b] ++ Rz).count AlphaL1.d = z.count AlphaL1.d := by
          rw [hzx]; simp [List.count_append]
        have he_eq : (x₁ ++ [AlphaL1.a, AlphaL1.b] ++ (List.replicate m AlphaL1.b ++ [AlphaL1.c]) ++
            [AlphaL1.a, AlphaL1.b] ++ Rz).count AlphaL1.e = z.count AlphaL1.e := by
          rw [hzx]; simp [List.count_append]
        omega
      · intro hd'
        have hd_z : z.count AlphaL1.d = 1 := by
          rw [hzx]; simpa [List.count_append] using hd'
        obtain ⟨p, q, r₀, hzp⟩ := hd1 hd_z
        rcases nonoverlap_bc_dae (hzx.symm.trans hzp) with ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩
        · exact ⟨p, s ++ [.a, .b] ++ (List.replicate m .b ++ [.c]) ++ [.a, .b] ++ Rz, r₀,
            by simp [List.append_assoc]⟩
        · exact ⟨x₁ ++ [.a, .b] ++ (List.replicate m .b ++ [.c]) ++ [.a, .b] ++ s, q, r₀,
            by simp [List.append_assoc]⟩
    · have hc_mem : AlphaL1.c ∈ x₁ ++ List.replicate (2 * r) AlphaL1.a ++ x₃ := by
        rw [← hzx, hz_eq]; simp
      have hc_not_a : AlphaL1.c ∉ List.replicate (2 * r) AlphaL1.a := by simp
      have hstep_inv1 : ∃ Lz' Rz' : List AlphaL1,
          x₁ ++ [AlphaL1.d] ++ List.replicate (2 * r) AlphaL1.a ++ [AlphaL1.e] ++ x₃ =
            Lz' ++ [AlphaL1.c] ++ Rz' ∧
          AlphaL1.c ∉ Lz' ∧ AlphaL1.c ∉ Rz' ∧
          Lz'.count AlphaL1.a = Lz'.count AlphaL1.b ∧
          Rz'.count AlphaL1.a = Lz'.count AlphaL1.a ∧
          Rz'.count AlphaL1.b = Lz'.count AlphaL1.a := by
        rcases List.mem_append.mp hc_mem with hc12 | hc3
        · have hc1 : AlphaL1.c ∈ x₁ :=
            (List.mem_append.mp hc12).resolve_right hc_not_a
          obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hc1
          have hcnt_c : (u₁ ++ [AlphaL1.c] ++ u₂ ++ List.replicate (2 * r) AlphaL1.a ++ x₃).count
              AlphaL1.c = 1 := by
            rw [show u₁ ++ [AlphaL1.c] ++ u₂ ++ List.replicate (2 * r) AlphaL1.a ++ x₃ =
              (u₁ ++ AlphaL1.c :: u₂) ++ List.replicate (2 * r) AlphaL1.a ++ x₃ by simp,
              ← hzx, hz_eq, List.count_append, List.count_append,
              List.count_eq_zero.mpr hcL, List.count_eq_zero.mpr hcR]; rfl
          have hnot_u₁ : AlphaL1.c ∉ u₁ := by
            intro hm; have hpos := List.count_pos_iff.mpr hm
            simp only [List.count_append, List.count_singleton_self] at hpos hcnt_c; omega
          have hnot_rest : AlphaL1.c ∉ u₂ ++ List.replicate (2 * r) AlphaL1.a ++ x₃ := by
            intro hm; have hpos := List.count_pos_iff.mpr hm
            simp only [List.count_append, List.count_singleton_self] at hpos hcnt_c; omega
          obtain ⟨rfl, hRz⟩ := unique_split_of_notMem
            (by simpa [List.append_assoc] using hzx.symm.trans hz_eq) hnot_u₁ hcL
          refine ⟨u₁, u₂ ++ [AlphaL1.d] ++ List.replicate (2 * r) AlphaL1.a ++ [AlphaL1.e] ++ x₃,
            by simp [List.append_assoc], hnot_u₁, ?_, habL, ?_, ?_⟩
          · intro hm; apply hnot_rest
            simp only [List.mem_append, List.mem_singleton] at hm ⊢
            rcases hm with (((hu₂ | hd) | ha) | he) | hx₃
            · exact Or.inl (Or.inl hu₂)
            · cases hd
            · exact Or.inl (Or.inr ha)
            · cases he
            · exact Or.inr hx₃
          · rw [← haR, ← hRz]; simp [List.count_append]
          · rw [← hbR, ← hRz]; simp [List.count_append]
        · obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hc3
          have hcnt_c : (x₁ ++ List.replicate (2 * r) AlphaL1.a ++ (u₁ ++ AlphaL1.c :: u₂)).count
              AlphaL1.c = 1 := by
            rw [← hzx, hz_eq, List.count_append, List.count_append,
              List.count_eq_zero.mpr hcL, List.count_eq_zero.mpr hcR]; rfl
          have hnot_left : AlphaL1.c ∉ x₁ ++ List.replicate (2 * r) AlphaL1.a ++ u₁ := by
            intro hm; have hpos := List.count_pos_iff.mpr hm
            simp only [List.count_append, List.count_cons_self] at hpos hcnt_c; omega
          have hnot_u₂ : AlphaL1.c ∉ u₂ := by
            intro hm; have hpos := List.count_pos_iff.mpr hm
            simp only [List.count_append, List.count_cons_self] at hpos hcnt_c; omega
          obtain ⟨hLz, rfl⟩ := unique_split_of_notMem
            (by simpa [List.append_assoc] using hzx.symm.trans hz_eq) hnot_left hcL
          refine ⟨x₁ ++ [AlphaL1.d] ++ List.replicate (2 * r) AlphaL1.a ++ [AlphaL1.e] ++ u₁, u₂,
            by simp [List.append_assoc], ?_, hnot_u₂, ?_, ?_, ?_⟩
          · intro hm; apply hnot_left
            simp only [List.mem_append, List.mem_singleton] at hm ⊢
            rcases hm with (((hx₁ | hd) | ha) | he) | hu₁
            · exact Or.inl (Or.inl hx₁)
            · cases hd
            · exact Or.inl (Or.inr ha)
            · cases he
            · exact Or.inr hu₁
          · have h1 : (x₁ ++ [AlphaL1.d] ++ List.replicate (2 * r) AlphaL1.a ++ [AlphaL1.e] ++
                u₁).count AlphaL1.a = Lz.count AlphaL1.a := by
              rw [← hLz]; simp [List.count_append]
            have h2 : (x₁ ++ [AlphaL1.d] ++ List.replicate (2 * r) AlphaL1.a ++ [AlphaL1.e] ++
                u₁).count AlphaL1.b = Lz.count AlphaL1.b := by
              rw [← hLz]; simp [List.count_append]
            omega
          · have h1 : (x₁ ++ [AlphaL1.d] ++ List.replicate (2 * r) AlphaL1.a ++ [AlphaL1.e] ++
                u₁).count AlphaL1.a = Lz.count AlphaL1.a := by
              rw [← hLz]; simp [List.count_append]
            omega
          · have h1 : (x₁ ++ [AlphaL1.d] ++ List.replicate (2 * r) AlphaL1.a ++ [AlphaL1.e] ++
                u₁).count AlphaL1.a = Lz.count AlphaL1.a := by
              rw [← hLz]; simp [List.count_append]
            omega
      refine ⟨hstep_inv1, ?_, fun _ ↦ ⟨x₁, x₃, r, by simp [List.append_assoc]⟩⟩
      have hd_eq : (x₁ ++ [AlphaL1.d] ++ List.replicate (2 * r) AlphaL1.a ++ [AlphaL1.e] ++
          x₃).count AlphaL1.d = z.count AlphaL1.d + 1 := by
        rw [hzx]; simp [List.count_append]; omega
      have he_eq : (x₁ ++ [AlphaL1.d] ++ List.replicate (2 * r) AlphaL1.a ++ [AlphaL1.e] ++
          x₃).count AlphaL1.e = z.count AlphaL1.e + 1 := by
        rw [hzx]; simp [List.count_append]; omega
      omega

private def baseWordL1 (n : ℕ) : List AlphaL1 :=
  List.replicate n .a ++ List.replicate n .b ++ [.c] ++ List.repeatWord [.a, .b] n

private lemma baseWordL1_mem_langL1 (n : ℕ) : baseWordL1 n ∈ langL1 := by
  induction n with
  | zero => exact grammarL1.axiom_mem_internalLanguage (by simp [grammarL1, baseWordL1])
  | succ n ih =>
    refine grammarL1.step_mem_internalLanguage ih ?_
    refine (grammarL1_step_iff _ _).mpr (Or.inl ⟨List.replicate n .a,
      List.repeatWord [.a, .b] n, n, ?_, ?_⟩)
    · simp [baseWordL1, List.append_assoc]
    · have hb : [.b] ++ List.replicate n AlphaL1.b = List.replicate (n + 1) AlphaL1.b := by
        simp [List.replicate_succ]
      have ha : List.replicate n AlphaL1.a ++ [.a] = List.replicate (n + 1) AlphaL1.a := by
        rw [List.replicate_succ']
      simp only [baseWordL1, List.repeatWord_succ]
      symm
      calc List.replicate n AlphaL1.a ++ [AlphaL1.a, AlphaL1.b] ++
              (List.replicate n AlphaL1.b ++ [AlphaL1.c]) ++
              [AlphaL1.a, AlphaL1.b] ++ List.repeatWord [AlphaL1.a, AlphaL1.b] n
          = (List.replicate n AlphaL1.a ++ [AlphaL1.a]) ++
              ([AlphaL1.b] ++ List.replicate n AlphaL1.b) ++ [AlphaL1.c] ++
              ([AlphaL1.a, AlphaL1.b] ++ List.repeatWord [AlphaL1.a, AlphaL1.b] n) := by
            simp [List.append_assoc]
        _ = List.replicate (n + 1) AlphaL1.a ++ List.replicate (n + 1) AlphaL1.b ++ [AlphaL1.c] ++
              ([AlphaL1.a, AlphaL1.b] ++ List.repeatWord [AlphaL1.a, AlphaL1.b] n) := by
            rw [ha, hb]

private lemma targetEvenWord_mem_langL1 (k : ℕ) :
    [.d] ++ List.replicate (2 * k) .a ++ [.e] ++ List.replicate (2 * k) .b ++ [.c] ++
      List.repeatWord [.a, .b] (2 * k) ∈ langL1 := by
  refine grammarL1.step_mem_internalLanguage (baseWordL1_mem_langL1 (2 * k)) ?_
  refine (grammarL1_step_iff _ _).mpr
    (Or.inr ⟨[], List.replicate (2 * k) .b ++ [.c] ++ List.repeatWord [.a, .b] (2 * k), k, ?_, ?_⟩)
  · simp [baseWordL1, List.append_assoc]
  · simp [List.append_assoc]

private lemma targetOddWord_notMem_langL1 (k : ℕ) :
    [.d] ++ List.replicate (2 * k + 1) .a ++ [.e] ++ List.replicate (2 * k + 1) .b ++ [.c] ++
      List.repeatWord [.a, .b] (2 * k + 1) ∉ langL1 := by
  intro hmem
  have hinv := invL1_of_mem_langL1 hmem
  have hd1 : ([AlphaL1.d] ++ List.replicate (2 * k + 1) AlphaL1.a ++ [AlphaL1.e] ++
      List.replicate (2 * k + 1) AlphaL1.b ++ [AlphaL1.c] ++
      List.repeatWord [AlphaL1.a, AlphaL1.b] (2 * k + 1)).count AlphaL1.d = 1 := by
    have hrep_ab : ∀ m : ℕ, (List.repeatWord [AlphaL1.a, AlphaL1.b] m).count AlphaL1.d = 0 := by
      intro m; induction m with
      | zero => simp [List.repeatWord_zero]
      | succ m ih => simp [List.repeatWord_succ, ih]
    simp [List.count_append, List.count_replicate, hrep_ab]
  obtain ⟨p, q, r, heq⟩ := hinv.2.2 hd1
  have hp_nil : p = [] := by
    cases p with
    | nil => rfl
    | cons x p' =>
      have heq0 := heq
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, _⟩ := heq
      have hcnt : 2 ≤ ((AlphaL1.d :: p') ++ ([AlphaL1.d] ++ List.replicate (2 * r) AlphaL1.a ++
          [AlphaL1.e]) ++ q).count AlphaL1.d := by
        simp [List.count_append]; omega
      rw [← heq0] at hcnt
      omega
  subst hp_nil
  simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at heq
  have he_not1 : AlphaL1.e ∉ List.replicate (2 * k + 1) AlphaL1.a := by simp
  have he_not2 : AlphaL1.e ∉ List.replicate (2 * r) AlphaL1.a := by simp
  obtain ⟨ha_eq, _⟩ := unique_split_of_notMem
    (l₁ := List.replicate (2 * k + 1) AlphaL1.a) (l₂ := List.replicate (2 * r) AlphaL1.a)
    (by simpa [List.append_assoc] using heq) he_not1 he_not2
  have hlen := congrArg List.length ha_eq
  simp only [List.length_replicate] at hlen
  omega

private lemma langL1_mem_cIC_regZ2 : (cIC (.regZ 2)).mem AlphaL1 langL1 := by
  let U1 : Finset AlphaL1 := {.b, .c}
  let M1 : DFA { x : AlphaL1 // x ∈ U1 } Bool :=
    { step := fun _ x ↦ decide (x.1 = .c)
      start := false
      accept := {true} }
  let U2 : Finset AlphaL1 := {.a}
  let M2 : DFA { x : AlphaL1 // x ∈ U2 } Bool :=
    { step := fun q _ ↦ !q
      start := false
      accept := {false} }
  let sp1 : SelectionPair AlphaL1 (.regZ 2) :=
    { subalphabet := U1
      selLang := M1.accepts
      sel_mem := Language.hasDFAStateBound_iff.mpr
        ⟨Bool, inferInstance, M1, Fintype.card_bool.le, rfl⟩
      contexts := {([.a, .b], [.a, .b])}
      contexts_nonempty := fun _ h ↦ by
        rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) }
  let sp2 : SelectionPair AlphaL1 (.regZ 2) :=
    { subalphabet := U2
      selLang := M2.accepts
      sel_mem := Language.hasDFAStateBound_iff.mpr
        ⟨Bool, inferInstance, M2, Fintype.card_bool.le, rfl⟩
      contexts := {([.d], [.e])}
      contexts_nonempty := fun _ h ↦ by
        rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) }
  let G2 : ContextualGrammar AlphaL1 (.regZ 2) := ⟨[sp1, sp2], {[.c]}⟩
  let bU1 : { x : AlphaL1 // x ∈ U1 } := ⟨AlphaL1.b, by decide⟩
  let cU1 : { x : AlphaL1 // x ∈ U1 } := ⟨AlphaL1.c, by decide⟩
  let aU2 : { x : AlphaL1 // x ∈ U2 } := ⟨AlphaL1.a, Finset.mem_singleton_self _⟩
  have hM1 : ∀ u : List { x : AlphaL1 // x ∈ U1 },
      u ∈ M1.accepts ↔ ∃ v, u = v ++ [cU1] := by
    intro u
    rw [DFA.mem_accepts]
    induction u using List.reverseRecOn with
    | nil => simp [M1, DFA.eval]
    | append_singleton v x _ =>
      simp only [DFA.eval_append_singleton, M1, Set.mem_singleton_iff, decide_eq_true_eq]
      constructor
      · intro hx; exact ⟨v, by rw [show x = cU1 from Subtype.ext hx]⟩
      · rintro ⟨v', heq⟩
        have hlast := Option.some.inj (by simpa using congrArg List.getLast? heq)
        exact congrArg Subtype.val hlast
  have hM2 : ∀ u : List { x : AlphaL1 // x ∈ U2 },
      u ∈ M2.accepts ↔ ∃ r : ℕ, u = List.replicate (2 * r) aU2 := by
    intro u
    rw [DFA.mem_accepts]
    have hev : M2.eval u = decide (¬ 2 ∣ u.length) := by
      induction u using List.reverseRecOn with
      | nil => simp [M2, DFA.eval]
      | append_singleton v _ ih =>
        rw [DFA.eval_append_singleton, ih]
        simp only [M2, List.length_append, List.length_singleton]
        by_cases h2 : 2 ∣ v.length
        · have hnot : ¬ 2 ∣ v.length + 1 := by omega
          simp [h2, hnot]
        · have hyes : 2 ∣ v.length + 1 := by omega
          simp [h2, hyes]
    rw [hev]
    change (decide (¬ 2 ∣ u.length) = false) ↔ _
    simp only [decide_eq_false_iff_not, not_not]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, List.eq_replicate_iff.mpr ⟨hr, fun x _ ↦ ?_⟩⟩
      have hx := x.2; simp only [U2, Finset.mem_singleton] at hx
      exact Subtype.ext hx
    · rintro ⟨r, rfl⟩; exact ⟨r, by simp⟩
  have hlift2 : sp2.liftLang = (grammarL1.pairs[1]).liftLang := by
    ext w
    rw [mem_lift_selL1S2_iff, SelectionPair.mem_liftLang_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨r, rfl⟩ := (hM2 u).mp hu
      exact ⟨r, by simp [List.map_replicate, aU2]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨List.replicate (2 * r) aU2, (hM2 _).mpr ⟨r, rfl⟩,
        by simp [List.map_replicate, aU2]⟩
  refine ⟨G2, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, hder⟩
    simp only [G2, Finset.mem_singleton] at hx; subst hx
    suffices ∀ z, G2.InternalDerives [.c] z → z ∈ langL1 from this z hder
    intro z hder2
    induction hder2 with
    | refl => exact grammarL1.axiom_mem_internalLanguage (by simp [grammarL1])
    | @tail w y _ hstep ih =>
      have hw_inv := invL1_of_mem_langL1 ih
      obtain ⟨Lz, Rz, hw_eq, hcL, hcR, _, _, _⟩ := hw_inv.1
      have hwc : w.count AlphaL1.c = 1 := by
        rw [hw_eq, List.count_append, List.count_append,
          List.count_eq_zero.mpr hcL, List.count_eq_zero.mpr hcR]; rfl
      refine grammarL1.step_mem_internalLanguage ih ?_
      obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, hx₂, rfl⟩ := hstep
      simp only [G2, List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl | rfl
      · simp only [sp1, Finset.mem_singleton] at huv; subst huv
        obtain ⟨u, hu, rfl⟩ := hx₂
        obtain ⟨v, rfl⟩ := (hM1 u).mp hu
        have hv_no_c : ∀ x ∈ v, x.1 = AlphaL1.b := by
          intro x hx
          have hxU := x.2
          simp only [U1, Finset.mem_insert, Finset.mem_singleton] at hxU
          rcases hxU with hb | hc
          · exact hb
          · exfalso
            have hc_v : AlphaL1.c ∈ v.map Subtype.val :=
              List.mem_map.mpr ⟨x, hx, hc⟩
            have hge2 : 2 ≤ (x₁ ++ (v ++ [cU1]).map Subtype.val ++ x₃).count AlphaL1.c := by
              have hpos := List.count_pos_iff.mpr hc_v
              simp only [List.map_append, List.map_singleton, List.count_append,
                List.count_cons_self, List.count_nil, cU1] at hpos ⊢
              omega
            omega
        have hv_rep : v.map Subtype.val = List.replicate v.length AlphaL1.b :=
          List.eq_replicate_iff.mpr ⟨by simp, fun ch hch ↦ by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hch; exact hv_no_c x hx⟩
        refine (grammarL1_step_iff _ _).mpr (Or.inl ⟨x₁, x₃, v.length, ?_, ?_⟩)
        · rw [List.map_append, hv_rep]; rfl
        · rw [List.map_append, hv_rep]; rfl
      · simp only [sp2, Finset.mem_singleton] at huv; subst huv
        rw [hlift2, mem_lift_selL1S2_iff] at hx₂
        obtain ⟨r, rfl⟩ := hx₂
        exact (grammarL1_step_iff _ _).mpr (Or.inr ⟨x₁, x₃, r, rfl, rfl⟩)
  · rintro ⟨x, hx, hder⟩
    simp only [grammarL1, Finset.mem_singleton] at hx; subst hx
    refine ⟨[.c], by simp [G2], ?_⟩
    induction hder with
    | refl => exact .refl
    | @tail w y _ hstep ih =>
      refine ih.tail ?_
      rcases (grammarL1_step_iff w y).mp hstep with ⟨x₁, x₃, m, rfl, rfl⟩ | ⟨x₁, x₃, r, rfl, rfl⟩
      · refine ⟨sp1, by simp [G2], x₁, List.replicate m .b ++ [.c], x₃, ([.a, .b], [.a, .b]),
          by simp [sp1], rfl, ?_, rfl⟩
        refine ⟨List.replicate m bU1 ++ [cU1],
          (hM1 _).mpr ⟨_, rfl⟩, by simp [List.map_replicate, bU1, cU1]⟩
      · refine ⟨sp2, by simp [G2], x₁, List.replicate (2 * r) .a, x₃, ([.d], [.e]),
          by simp [sp2], rfl, ?_, rfl⟩
        rw [hlift2, mem_lift_selL1S2_iff]
        exact ⟨r, rfl⟩

private lemma no_ab_without_e_in_Lw (k : ℕ) {x₁ u rest : List AlphaL1}
    (heq : [AlphaL1.d] ++ List.replicate (2 * k) AlphaL1.a ++ [AlphaL1.e] ++
      List.replicate (2 * k) AlphaL1.b = x₁ ++ u ++ rest)
    (ha : AlphaL1.a ∈ u) (hb : AlphaL1.b ∈ u) : AlphaL1.e ∈ u := by
  by_cases h1 : x₁.length ≤ 2 * k + 1
  · by_cases h2 : 2 * k + 2 ≤ x₁.length + u.length
    · have hget := congrArg (fun l : List AlphaL1 ↦ l[2 * k + 1]?) heq
      have hlhs : ([AlphaL1.d] ++ List.replicate (2 * k) AlphaL1.a ++ [AlphaL1.e] ++
          List.replicate (2 * k) AlphaL1.b)[2 * k + 1]? = some AlphaL1.e := by
        rw [show [AlphaL1.d] ++ List.replicate (2 * k) AlphaL1.a ++ [AlphaL1.e] ++
              List.replicate (2 * k) AlphaL1.b =
            ([AlphaL1.d] ++ List.replicate (2 * k) AlphaL1.a) ++
              (AlphaL1.e :: List.replicate (2 * k) AlphaL1.b) by simp [List.append_assoc],
          List.getElem?_append_right (by simp),
          show 2 * k + 1 - ([AlphaL1.d] ++ List.replicate (2 * k) AlphaL1.a).length = 0 by simp]
        rfl
      have hrhs_mem : (x₁ ++ u ++ rest)[2 * k + 1]? ∈ u.map some := by
        rw [List.append_assoc, List.getElem?_append_right h1,
          List.getElem?_append_left (by omega)]
        have hlt : 2 * k + 1 - x₁.length < u.length := by omega
        rw [List.getElem?_eq_getElem hlt]
        exact List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩
      rw [← hget, hlhs] at hrhs_mem
      simpa using hrhs_mem
    · exfalso
      have htake := congrArg (List.take (2 * k + 2)) heq
      have hlhs : ([AlphaL1.d] ++ List.replicate (2 * k) AlphaL1.a ++ [AlphaL1.e] ++
          List.replicate (2 * k) AlphaL1.b).take (2 * k + 2) =
          [AlphaL1.d] ++ List.replicate (2 * k) AlphaL1.a ++ [AlphaL1.e] := by
        rw [List.take_append_of_le_length (by simp)]
        exact List.take_of_length_le (by simp)
      have hrhs : (x₁ ++ u ++ rest).take (2 * k + 2) =
          x₁ ++ u ++ rest.take (2 * k + 2 - (x₁.length + u.length)) := by
        rw [List.take_append, List.take_of_length_le (by simp; omega)]
        simp [List.length_append]
      have hb_in : AlphaL1.b ∈ [AlphaL1.d] ++ List.replicate (2 * k) AlphaL1.a ++ [AlphaL1.e] := by
        rw [← hlhs, htake, hrhs]; simp [hb]
      simp at hb_in
  · exfalso
    have hdrop := congrArg (List.drop (2 * k + 2)) heq
    have hlhs : ([AlphaL1.d] ++ List.replicate (2 * k) AlphaL1.a ++ [AlphaL1.e] ++
        List.replicate (2 * k) AlphaL1.b).drop (2 * k + 2) =
        List.replicate (2 * k) AlphaL1.b := List.drop_left' (by simp)
    have ha_in : AlphaL1.a ∈ List.replicate (2 * k) AlphaL1.b := by
      rw [← hlhs, hdrop]
      rw [List.append_assoc, List.drop_append_of_le_length (by omega)]
      exact List.mem_append_right _ (List.mem_append_left _ ha)
    simp at ha_in

private lemma langL1_notMem_cIC_ps : ¬ (cIC .ps).mem AlphaL1 langL1 := by
  rintro ⟨G', hG'⟩
  let m : ℕ := (G'.pairs.map fun sp ↦ sp.sel_mem.2.choose).foldr max 1
  have hm_pos : 1 ≤ m := by
    have h1 : ∀ l : List ℕ, 1 ≤ l.foldr max 1 := by
      intro l; induction l with
      | nil => exact le_rfl
      | cons a l ih => exact ih.trans (le_max_right _ _)
    exact h1 _
  have hm_ge : ∀ sp ∈ G'.pairs, sp.sel_mem.2.choose ≤ m := by
    intro sp hsp
    have hle_foldr : ∀ (ns : List ℕ) (x : ℕ), x ∈ ns → x ≤ ns.foldr max 1 := by
      intro ns x hx; induction ns with
      | nil => cases hx
      | cons a ns ih =>
        rcases List.mem_cons.mp hx with rfl | hm'
        · exact le_max_left _ _
        · exact (ih hm').trans (le_max_right _ _)
    exact hle_foldr _ _ (List.mem_map.mpr ⟨sp, hsp, rfl⟩)
  let k : ℕ := max G'.maxAxiomLen G'.maxContextLen + m
  have hk_pos : 1 ≤ k := by omega
  let Lw : List AlphaL1 := [.d] ++ List.replicate (2 * k) .a ++ [.e] ++ List.replicate (2 * k) .b
  let Rw : List AlphaL1 := List.repeatWord [.a, .b] (2 * k)
  let w : List AlphaL1 := Lw ++ [.c] ++ Rw
  have hw_mem : w ∈ G'.internalLanguage := by
    rw [hG']; simpa [w, Lw, Rw, List.append_assoc] using targetEvenWord_mem_langL1 k
  have hLw_len : Lw.length = 4 * k + 2 := by simp [Lw]; omega
  have hRw_len : Rw.length = 4 * k := by simp [Rw]; omega
  have hw_not_ax : w ∉ G'.axioms := by
    intro hax
    have hle := G'.length_le_maxAxiomLen hax
    have hw_len : w.length = 8 * k + 3 := by simp [w, hLw_len, hRw_len]; omega
    have hmax : G'.maxAxiomLen ≤ max G'.maxAxiomLen G'.maxContextLen := le_max_left _ _
    omega
  obtain ⟨w', hw'_mem, sp, hsp, x₁, x₂, x₃, ⟨u, v⟩, huv, rfl, hx₂, hw_eq⟩ :=
    G'.exists_prev_of_mem_internalLanguage hw_mem hw_not_ax
  dsimp only at hw_eq
  have hw'_L1 : x₁ ++ x₂ ++ x₃ ∈ langL1 := hG' ▸ hw'_mem
  have huv_len : u.length + v.length ≤ G'.maxContextLen :=
    G'.context_length_le_maxContextLen hsp huv
  have huv_pos : 1 ≤ u.length + v.length := by
    rcases sp.contexts_nonempty (u, v) huv with hu | hv
    · exact Nat.le_trans (List.length_pos_iff.mpr hu) (Nat.le_add_right _ _)
    · exact Nat.le_trans (List.length_pos_iff.mpr hv) (Nat.le_add_left _ _)
  have hk_gt : u.length + v.length < k := by
    have : G'.maxContextLen ≤ max G'.maxAxiomLen G'.maxContextLen := le_max_right _ _
    omega
  have hw_at_e : w[2 * k + 1]? = some AlphaL1.e := by
    have h1 : w = ([AlphaL1.d] ++ List.replicate (2 * k) AlphaL1.a) ++
        (AlphaL1.e :: (List.replicate (2 * k) AlphaL1.b ++ [AlphaL1.c] ++ Rw)) := by
      simp [w, Lw, List.append_assoc]
    rw [h1, List.getElem?_append_right (by simp),
      show 2 * k + 1 - ([AlphaL1.d] ++ List.replicate (2 * k) AlphaL1.a).length = 0 by simp]
    rfl
  have hRw_cnt : Rw.count AlphaL1.a = 2 * k ∧ Rw.count AlphaL1.b = 2 * k ∧
      Rw.count AlphaL1.c = 0 ∧ Rw.count AlphaL1.d = 0 ∧ Rw.count AlphaL1.e = 0 := by
    have hgen : ∀ n : ℕ,
        (List.repeatWord [AlphaL1.a, AlphaL1.b] n).count AlphaL1.a = n ∧
        (List.repeatWord [AlphaL1.a, AlphaL1.b] n).count AlphaL1.b = n ∧
        (List.repeatWord [AlphaL1.a, AlphaL1.b] n).count AlphaL1.c = 0 ∧
        (List.repeatWord [AlphaL1.a, AlphaL1.b] n).count AlphaL1.d = 0 ∧
        (List.repeatWord [AlphaL1.a, AlphaL1.b] n).count AlphaL1.e = 0 := by
      intro n; induction n with
      | zero => simp [List.repeatWord_zero]
      | succ n ih =>
        obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih
        simp only [List.repeatWord_succ, List.count_append]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [ih1]; omega
        · simp [ih2]; omega
        · simp [ih3]
        · simp [ih4]
        · simp [ih5]
    exact hgen (2 * k)
  have hLw_cnt : Lw.count AlphaL1.a = 2 * k ∧ Lw.count AlphaL1.b = 2 * k ∧
      Lw.count AlphaL1.c = 0 ∧ Lw.count AlphaL1.d = 1 ∧ Lw.count AlphaL1.e = 1 := by
    simp [Lw, List.count_append, List.count_replicate]
  obtain ⟨⟨Lz', Rz', hw'_split, hcLz', hcRz', habLz', haRz', hbRz'⟩, hde', _⟩ :=
    invL1_of_mem_langL1 hw'_L1
  have hw'_c : (x₁ ++ x₂ ++ x₃).count AlphaL1.c = 1 := by
    rw [hw'_split, List.count_append, List.count_append,
      List.count_eq_zero.mpr hcLz', List.count_eq_zero.mpr hcRz']; rfl
  have hw_c : w.count AlphaL1.c = 1 := by
    simp [w, List.count_append, hLw_cnt.2.2.1, hRw_cnt.2.2.1]
  have huc_vc : u.count AlphaL1.c = 0 ∧ v.count AlphaL1.c = 0 := by
    have hsum : w.count AlphaL1.c =
        (x₁ ++ x₂ ++ x₃).count AlphaL1.c + u.count AlphaL1.c + v.count AlphaL1.c := by
      rw [hw_eq]; simp [List.count_append]; omega
    omega
  have hcLw : AlphaL1.c ∉ Lw := List.count_eq_zero.mp hLw_cnt.2.2.1
  have hcRw : AlphaL1.c ∉ Rw := List.count_eq_zero.mp hRw_cnt.2.2.1
  -- Case split on `w'.count .d`: since `w.count .d = 1`, either `w'.count .d = 1` or `0`.
  have hw_d : w.count AlphaL1.d = 1 := by
    simp [w, List.count_append, hLw_cnt.2.2.2.1, hRw_cnt.2.2.2.1]
  have hw_e : w.count AlphaL1.e = 1 := by
    simp [w, List.count_append, hLw_cnt.2.2.2.2, hRw_cnt.2.2.2.2]
  have hd_le : (x₁ ++ x₂ ++ x₃).count AlphaL1.d ≤ 1 := by
    have hsum : w.count AlphaL1.d =
        (x₁ ++ x₂ ++ x₃).count AlphaL1.d + u.count AlphaL1.d + v.count AlphaL1.d := by
      rw [hw_eq]; simp [List.count_append]; omega
    omega
  have huv_de_and_x2 : u = [.d] ∧ v = [.e] ∧ x₂ = List.replicate (2 * k) .a := by
    rcases Nat.eq_zero_or_eq_succ_pred ((x₁ ++ x₂ ++ x₃).count AlphaL1.d) with hd0 | hds
    · -- `w'.count .d = 0`, hence `w'.count .e = 0`
      have he0 : (x₁ ++ x₂ ++ x₃).count AlphaL1.e = 0 := hde' ▸ hd0
      have hud_vd : u.count AlphaL1.d + v.count AlphaL1.d = 1 := by
        have hsum : w.count AlphaL1.d =
            (x₁ ++ x₂ ++ x₃).count AlphaL1.d + u.count AlphaL1.d + v.count AlphaL1.d := by
          rw [hw_eq]; simp [List.count_append]; omega
        omega
      have hue_ve : u.count AlphaL1.e + v.count AlphaL1.e = 1 := by
        have hsum : w.count AlphaL1.e =
            (x₁ ++ x₂ ++ x₃).count AlphaL1.e + u.count AlphaL1.e + v.count AlphaL1.e := by
          rw [hw_eq]; simp [List.count_append]; omega
        omega
      -- `w` starts with `.d`, and `.d ∉ x₁`, so if `.d ∉ u` then `x₁ = u = x₂ = []` and `v` has
      -- both `.d` (at 0) and `.e` (at `2k + 1`), making `v.length ≥ 2k + 2 > k`.
      have hx₁_nil : x₁ = [] := by
        cases x₁ with
        | nil => rfl
        | cons first rest =>
          have hfirst : first = .d := by
            have := congrArg List.head? hw_eq
            simp only [w, Lw, List.cons_append, List.head?_cons, Option.some.injEq] at this
            exact this.symm
          subst hfirst
          simp [List.count_append] at hd0
      subst hx₁_nil
      have hud1 : u.count .d = 1 := by
        by_contra hud_ne
        have hud0 : u.count .d = 0 := by omega
        have hvd1 : v.count .d = 1 := by omega
        have hu_nil : u = [] := by
          cases u with
          | nil => rfl
          | cons first _ =>
            have hfirst : first = .d := by
              have := congrArg List.head? hw_eq
              simp only [w, Lw, List.nil_append, List.cons_append,
                List.head?_cons, Option.some.injEq] at this
              exact this.symm
            subst hfirst; simp at hud0
        subst hu_nil
        have hx₂_nil : x₂ = [] := by
          cases x₂ with
          | nil => rfl
          | cons first _ =>
            have hfirst : first = .d := by
              have := congrArg List.head? hw_eq
              simp only [w, Lw, List.nil_append, List.cons_append,
                List.head?_cons, Option.some.injEq] at this
              exact this.symm
            subst hfirst; simp [List.count_append] at hd0
        subst hx₂_nil
        -- Now `w = v ++ x₃` and `.e ∉ x₃`, so `.e` at index `2k + 1` of `w` must lie in `v`.
        have he_x₃ : AlphaL1.e ∉ x₃ := by
          intro hm; have hpos := List.count_pos_iff.mpr hm
          simp only [List.nil_append] at he0; omega
        have hv_ge : 2 * k + 2 ≤ v.length := by
          by_contra hlt
          have hget := congrArg (fun l : List AlphaL1 ↦ l[2 * k + 1]?) hw_eq
          have hrw : ([] : List AlphaL1) ++ [] ++ [] ++ v ++ x₃ = v ++ x₃ := rfl
          rw [hw_at_e, hrw, List.getElem?_append_right (by omega)] at hget
          have hlt3 : 2 * k + 1 - v.length < x₃.length := by
            have hlen_tot := congrArg List.length (hw_eq.trans hrw)
            have hw_len : w.length = 8 * k + 3 := by simp [w, hLw_len, hRw_len]; omega
            rw [hw_len, List.length_append] at hlen_tot
            omega
          rw [List.getElem?_eq_getElem hlt3] at hget
          exact he_x₃ (Option.some.inj hget ▸ List.getElem_mem hlt3)
        omega
      have hvd0 : v.count AlphaL1.d = 0 := by omega
      have hue0 : u.count AlphaL1.e = 0 := by
        by_contra hue_ne
        have hue1 : u.count AlphaL1.e = 1 := by omega
        have hve0 : v.count AlphaL1.e = 0 := by omega
        have he_rest : AlphaL1.e ∉ x₂ ++ v ++ x₃ := by
          intro hm; have hpos := List.count_pos_iff.mpr hm
          simp only [List.nil_append, List.count_append] at he0 hpos
          omega
        have hu_ge : 2 * k + 2 ≤ u.length := by
          by_contra hlt
          have hget := congrArg (fun l : List AlphaL1 ↦ l[2 * k + 1]?) hw_eq
          have heq_r : ([] : List AlphaL1) ++ u ++ x₂ ++ v ++ x₃ = u ++ (x₂ ++ v ++ x₃) := by
            simp [List.append_assoc]
          rw [hw_at_e, heq_r, List.getElem?_append_right (by omega)] at hget
          have hlt_r : 2 * k + 1 - u.length < (x₂ ++ v ++ x₃).length := by
            have hlen_tot := congrArg List.length (hw_eq.trans heq_r)
            have hw_len : w.length = 8 * k + 3 := by simp [w, hLw_len, hRw_len]; omega
            rw [hw_len, List.length_append] at hlen_tot
            omega
          rw [List.getElem?_eq_getElem hlt_r] at hget
          exact he_rest (Option.some.inj hget ▸ List.getElem_mem hlt_r)
        omega
      have hve1 : v.count AlphaL1.e = 1 := by omega
      have hc_in_x₃ : AlphaL1.c ∈ x₃ := by
        have hc_x23 : AlphaL1.c ∈ x₂ ++ x₃ := by
          simp only [List.nil_append] at hw'_c
          exact List.count_pos_iff.mp (by omega)
        rcases List.mem_append.mp hc_x23 with hc2 | hc3
        · exfalso
          obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hc2
          have hnot_c_left : AlphaL1.c ∉ u ++ q₁ := by
            intro hm
            rcases List.mem_append.mp hm with hcu | hcq₁
            · exact absurd (List.count_pos_iff.mpr hcu) (by omega)
            · have := List.count_pos_iff.mpr hcq₁
              simp only [List.nil_append, List.count_append, List.count_cons_self] at hw'_c
              omega
          obtain ⟨_, hRw_eq⟩ := unique_split_of_notMem
            (l₁ := Lw) (r₁ := Rw) (l₂ := u ++ q₁) (r₂ := q₂ ++ v ++ x₃)
            (by simpa [w, List.append_assoc] using hw_eq) hcLw hnot_c_left
          have he_v : AlphaL1.e ∈ v := List.count_pos_iff.mp (by omega)
          have he_Rw : AlphaL1.e ∈ Rw := by
            rw [hRw_eq]; exact List.mem_append_left _ (List.mem_append_right _ he_v)
          exact absurd (List.count_pos_iff.mpr he_Rw) (by rw [hRw_cnt.2.2.2.2]; omega)
        · exact hc3
      obtain ⟨p₃, q₃, rfl⟩ := List.append_of_mem hc_in_x₃
      have hc_not_p : AlphaL1.c ∉ x₂ ++ p₃ := by
        intro hm; have := List.count_pos_iff.mpr hm
        simp only [List.nil_append, List.count_append, List.count_cons_self] at this hw'_c
        omega
      have hc_not_uvp : AlphaL1.c ∉ u ++ x₂ ++ v ++ p₃ := by
        intro hm; have := List.count_pos_iff.mpr hm
        simp only [List.count_append] at this
        have hsum : (x₂ ++ p₃).count AlphaL1.c = 0 := List.count_eq_zero.mpr hc_not_p
        simp only [List.count_append] at hsum
        omega
      obtain ⟨hLw_eq, hRw_eq⟩ := unique_split_of_notMem
        (l₁ := Lw) (r₁ := Rw) (l₂ := u ++ x₂ ++ v ++ p₃) (r₂ := q₃)
        (by simpa [w, List.append_assoc] using hw_eq) hcLw hc_not_uvp
      obtain ⟨hLz'_eq, hRz'_eq⟩ := unique_split_of_notMem
        (l₁ := x₂ ++ p₃) (r₁ := q₃) (l₂ := Lz') (r₂ := Rz')
        (by simpa [List.append_assoc] using hw'_split) hc_not_p hcLz'
      subst hRw_eq hRz'_eq
      have hLz'_ab : (x₂ ++ p₃).count AlphaL1.a = 2 * k ∧
          (x₂ ++ p₃).count AlphaL1.b = 2 * k := by
        rw [hLz'_eq]
        exact ⟨haRz'.symm.trans hRw_cnt.1, habLz'.symm.trans (haRz'.symm.trans hRw_cnt.1)⟩
      have huv_ab : u.count AlphaL1.a = 0 ∧ v.count AlphaL1.a = 0 ∧
          u.count AlphaL1.b = 0 ∧ v.count AlphaL1.b = 0 := by
        have ha_sum := congrArg (fun l : List AlphaL1 ↦ l.count AlphaL1.a) hLw_eq
        have hb_sum := congrArg (fun l : List AlphaL1 ↦ l.count AlphaL1.b) hLw_eq
        simp only [List.count_append] at ha_sum hb_sum hLz'_ab
        rw [hLw_cnt.1] at ha_sum
        rw [hLw_cnt.2.1] at hb_sum
        omega
      have hall_len : ∀ l : List AlphaL1,
          l.length = l.count AlphaL1.a + l.count AlphaL1.b + l.count AlphaL1.c +
            l.count AlphaL1.d + l.count AlphaL1.e := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          cases x <;> (simp only [List.length_cons, List.count_cons, beq_iff_eq, reduceCtorEq,
            ↓reduceIte]; omega)
      have hu_eq : u = [.d] := by
        have hul : u.length = 1 := by have := hall_len u; omega
        rcases u with _ | ⟨x, _ | _⟩
        · simp at hul
        · have hx : x = .d := by
            cases x <;> first | rfl | (simp at huv_ab huc_vc hue0)
          rw [hx]
        · simp at hul
      have hv_eq : v = [.e] := by
        have hvl : v.length = 1 := by have := hall_len v; omega
        rcases v with _ | ⟨x, _ | _⟩
        · simp at hvl
        · have hx : x = .e := by
            cases x <;> first | rfl | (simp at huv_ab huc_vc hvd0)
          rw [hx]
        · simp at hvl
      subst hu_eq hv_eq
      -- Finally `[.d] ++ List.replicate (2 * k) .a ++ [.e] ++ List.replicate (2 * k) .b =
      -- [.d] ++ x₂ ++ [.e] ++ p₃` with `.e ∉ x₂` gives `x₂ = List.replicate (2 * k) .a`!
      have htail_d : List.replicate (2 * k) .a ++ [.e] ++ List.replicate (2 * k) .b =
          x₂ ++ [.e] ++ p₃ := by
        simpa [Lw, List.append_assoc] using hLw_eq
      have he_not_x₂ : AlphaL1.e ∉ x₂ := by
        intro hm; have := List.count_pos_iff.mpr hm
        simp only [List.nil_append, List.count_append] at he0; omega
      have hx₂_eq := (unique_split_of_notMem htail_d (by simp) he_not_x₂).1
      exact ⟨rfl, rfl, hx₂_eq.symm⟩
    · -- Case A: `w'.count .d = 1`, contradiction!
      exfalso
      have hall_len : ∀ l : List AlphaL1,
          l.length = l.count AlphaL1.a + l.count AlphaL1.b + l.count AlphaL1.c +
            l.count AlphaL1.d + l.count AlphaL1.e := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          cases x <;> (simp only [List.length_cons, List.count_cons, beq_iff_eq, reduceCtorEq,
            ↓reduceIte]; omega)
      have hd1 : (x₁ ++ x₂ ++ x₃).count AlphaL1.d = 1 := by omega
      have he1 : (x₁ ++ x₂ ++ x₃).count AlphaL1.e = 1 := hde' ▸ hd1
      have hud_vd : u.count AlphaL1.d = 0 ∧ v.count AlphaL1.d = 0 ∧
          u.count AlphaL1.e = 0 ∧ v.count AlphaL1.e = 0 := by
        have hsd : w.count AlphaL1.d =
            (x₁ ++ x₂ ++ x₃).count AlphaL1.d + u.count AlphaL1.d + v.count AlphaL1.d := by
          rw [hw_eq]; simp [List.count_append]; omega
        have hse : w.count AlphaL1.e =
            (x₁ ++ x₂ ++ x₃).count AlphaL1.e + u.count AlphaL1.e + v.count AlphaL1.e := by
          rw [hw_eq]; simp [List.count_append]; omega
        omega
      -- Locate `.c` in `x₁ ++ x₂ ++ x₃`
      have hc_mem : AlphaL1.c ∈ x₁ ++ x₂ ++ x₃ := List.count_pos_iff.mp (by omega)
      rcases List.mem_append.mp hc_mem with hc12 | hc3
      · rcases List.mem_append.mp hc12 with hc1 | hc2
        · -- `.c ∈ x₁`: `Lw = Lz'`, so `w'.length = w.length`!
          obtain ⟨p₁, q₁, rfl⟩ := List.append_of_mem hc1
          have hnot_p₁ : AlphaL1.c ∉ p₁ := by
            intro hm; have := List.count_pos_iff.mpr hm
            simp only [List.count_append, List.count_cons_self] at hw'_c; omega
          obtain ⟨hLw_eq, _⟩ := unique_split_of_notMem
            (l₁ := Lw) (r₁ := Rw) (l₂ := p₁) (r₂ := q₁ ++ u ++ x₂ ++ v ++ x₃)
            (by simpa [w, List.append_assoc] using hw_eq) hcLw hnot_p₁
          obtain ⟨hLz'_eq, _⟩ := unique_split_of_notMem
            (l₁ := p₁) (r₁ := q₁ ++ x₂ ++ x₃) (l₂ := Lz') (r₂ := Rz')
            (by simpa [List.append_assoc] using hw'_split) hnot_p₁ hcLz'
          subst hLw_eq hLz'_eq
          have hw'_ab : (Lw ++ [AlphaL1.c] ++ Rz').count AlphaL1.a = 4 * k ∧
              (Lw ++ [AlphaL1.c] ++ Rz').count AlphaL1.b = 4 * k := by
            simp only [List.count_append, List.count_cons, List.count_nil,
              beq_iff_eq, reduceCtorEq, ↓reduceIte, haRz', hbRz', hLw_cnt.1, hLw_cnt.2.1]; omega
          rw [← hw'_split] at hw'_ab
          have hlen_w' := hall_len (Lw ++ .c :: q₁ ++ x₂ ++ x₃)
          rw [hw'_ab.1, hw'_ab.2, hw'_c, hd1, he1] at hlen_w'
          have hlen_eq := congrArg List.length hw_eq
          simp only [w, hLw_len, hRw_len, List.length_append, List.length_cons,
            List.length_nil] at hlen_eq hlen_w'
          omega
        · -- `.c ∈ x₂`: `u` is in `Lw`, `v` is in `Rw`, forcing `u.count .a = u.count .b ≥ 1`
          obtain ⟨p₂, q₂, rfl⟩ := List.append_of_mem hc2
          have hnot_left : AlphaL1.c ∉ x₁ ++ p₂ := by
            intro hm; have := List.count_pos_iff.mpr hm
            simp only [List.count_append, List.count_cons_self] at this hw'_c; omega
          have hnot_uleft : AlphaL1.c ∉ x₁ ++ u ++ p₂ := by
            intro hm
            rcases List.mem_append.mp hm with h1 | hp2
            · rcases List.mem_append.mp h1 with hx1 | hu
              · exact hnot_left (List.mem_append_left _ hx1)
              · exact absurd (List.count_pos_iff.mpr hu) (by omega)
            · exact hnot_left (List.mem_append_right _ hp2)
          obtain ⟨hLw_eq, hRw_eq⟩ := unique_split_of_notMem
            (l₁ := Lw) (r₁ := Rw) (l₂ := x₁ ++ u ++ p₂) (r₂ := q₂ ++ v ++ x₃)
            (by simpa [w, List.append_assoc] using hw_eq) hcLw hnot_uleft
          obtain ⟨hLz'_eq, hRz'_eq⟩ := unique_split_of_notMem
            (l₁ := x₁ ++ p₂) (r₁ := q₂ ++ x₃) (l₂ := Lz') (r₂ := Rz')
            (by simpa [List.append_assoc] using hw'_split) hnot_left hcLz'
          have hua : Lz'.count AlphaL1.a + u.count AlphaL1.a = 2 * k := by
            have := congrArg (fun l : List AlphaL1 ↦ l.count AlphaL1.a) hLw_eq
            rw [hLw_cnt.1] at this; rw [← hLz'_eq]; simp only [List.count_append] at this ⊢; omega
          have hub : Lz'.count AlphaL1.b + u.count AlphaL1.b = 2 * k := by
            have := congrArg (fun l : List AlphaL1 ↦ l.count AlphaL1.b) hLw_eq
            rw [hLw_cnt.2.1] at this; rw [← hLz'_eq]; simp only [List.count_append] at this ⊢; omega
          have hva : Rz'.count AlphaL1.a + v.count AlphaL1.a = 2 * k := by
            have := congrArg (fun l : List AlphaL1 ↦ l.count AlphaL1.a) hRw_eq
            rw [hRw_cnt.1] at this; rw [← hRz'_eq]; simp only [List.count_append] at this ⊢; omega
          have hvb : Rz'.count AlphaL1.b + v.count AlphaL1.b = 2 * k := by
            have := congrArg (fun l : List AlphaL1 ↦ l.count AlphaL1.b) hRw_eq
            rw [hRw_cnt.2.1] at this; rw [← hRz'_eq]; simp only [List.count_append] at this ⊢; omega
          have hulen := hall_len u
          have hvlen := hall_len v
          have hua_pos : 1 ≤ u.count AlphaL1.a ∧ 1 ≤ u.count AlphaL1.b := by omega
          have he_in_u := no_ab_without_e_in_Lw k hLw_eq
            (List.count_pos_iff.mp hua_pos.1) (List.count_pos_iff.mp hua_pos.2)
          exact absurd (List.count_pos_iff.mpr he_in_u) (by omega)
      · -- `.c ∈ x₃`: `Rw = Rz'`, so `w'.length = w.length`!
        obtain ⟨p₃, q₃, rfl⟩ := List.append_of_mem hc3
        have hnot_left : AlphaL1.c ∉ x₁ ++ x₂ ++ p₃ := by
          intro hm; have := List.count_pos_iff.mpr hm
          simp only [List.count_append, List.count_cons_self] at this hw'_c; omega
        have hnot_uvleft : AlphaL1.c ∉ x₁ ++ u ++ x₂ ++ v ++ p₃ := by
          intro hm; have := List.count_pos_iff.mpr hm
          have h0 : (x₁ ++ x₂ ++ p₃).count AlphaL1.c = 0 := List.count_eq_zero.mpr hnot_left
          simp only [List.count_append] at this h0; omega
        obtain ⟨_, hRw_eq⟩ := unique_split_of_notMem
          (l₁ := Lw) (r₁ := Rw) (l₂ := x₁ ++ u ++ x₂ ++ v ++ p₃) (r₂ := q₃)
          (by simpa [w, List.append_assoc] using hw_eq) hcLw hnot_uvleft
        obtain ⟨_, hRz'_eq⟩ := unique_split_of_notMem
          (l₁ := x₁ ++ x₂ ++ p₃) (r₁ := q₃) (l₂ := Lz') (r₂ := Rz')
          (by simpa [List.append_assoc] using hw'_split) hnot_left hcLz'
        subst hRw_eq hRz'_eq
        have hw'_ab : (Lz' ++ [AlphaL1.c] ++ Rw).count AlphaL1.a = 4 * k ∧
            (Lz' ++ [AlphaL1.c] ++ Rw).count AlphaL1.b = 4 * k := by
          have ha' : Lz'.count AlphaL1.a = 2 * k := haRz'.symm.trans hRw_cnt.1
          have hb' : Lz'.count AlphaL1.b = 2 * k := habLz'.symm.trans ha'
          simp only [List.count_append, List.count_cons, List.count_nil,
            beq_iff_eq, reduceCtorEq, ↓reduceIte, ha', hb', hRw_cnt.1, hRw_cnt.2.1]; omega
        rw [← hw'_split] at hw'_ab
        have hlen_w' := hall_len (x₁ ++ x₂ ++ (p₃ ++ .c :: Rw))
        rw [hw'_ab.1, hw'_ab.2, hw'_c, hd1, he1] at hlen_w'
        have hlen_eq := congrArg List.length hw_eq
        simp only [w, hLw_len, hRw_len, List.length_append, List.length_cons,
          List.length_nil] at hlen_eq hlen_w'
        omega
  -- Apply power-separation to `x₂ = List.replicate (2 * k) .a ∈ sp.liftLang`
  obtain ⟨rfl, rfl, rfl⟩ := huv_de_and_x2
  have ha_sub : AlphaL1.a ∈ sp.subalphabet :=
    sp.subset_subalphabet_of_mem_liftLang hx₂ .a
      (by simp [show 2 * k ≠ 0 from by omega])
  let aU : { x : AlphaL1 // x ∈ sp.subalphabet } := ⟨.a, ha_sub⟩
  have h2k_sel : List.repeatWord [aU] (2 * k) ∈ sp.selLang := by
    have hsub_all : ∀ x ∈ List.replicate (2 * k) AlphaL1.a, x ∈ sp.subalphabet := fun x hx ↦
      (List.mem_replicate.mp hx).2 ▸ ha_sub
    have hm_sub := (sp.mem_liftLang_iff_subtype hsub_all).mp hx₂
    have heq_u : (List.replicate (2 * k) AlphaL1.a).attach.map
        (fun x ↦ (⟨x.1, hsub_all x.1 x.2⟩ : { x : AlphaL1 // x ∈ sp.subalphabet })) =
        List.repeatWord [aU] (2 * k) := by
      rw [List.repeatWord_singleton]
      apply List.map_injective_iff.mpr Subtype.val_injective
      rw [List.map_map, List.map_replicate]
      exact List.attach_map_subtype_val _
    rwa [← heq_u]
  have hm_sp_le : sp.sel_mem.2.choose ≤ 2 * k := by
    have := hm_ge sp hsp; omega
  have h2k1_sel : List.repeatWord [aU] (2 * k + 1) ∈ sp.selLang := by
    rcases sp.sel_mem.2.choose_spec.2 [aU] with hout | hin
    · exact absurd h2k_sel (hout (2 * k) hm_sp_le)
    · exact hin (2 * k + 1) (by omega)
  have h2k1_lift : List.replicate (2 * k + 1) AlphaL1.a ∈ sp.liftLang := by
    refine ⟨List.repeatWord [aU] (2 * k + 1), h2k1_sel, ?_⟩
    rw [List.repeatWord_singleton, List.map_replicate]
  have hbase_odd : baseWordL1 (2 * k + 1) ∈ G'.internalLanguage :=
    hG'.symm ▸ baseWordL1_mem_langL1 (2 * k + 1)
  have hbad_mem : [.d] ++ List.replicate (2 * k + 1) .a ++ [.e] ++
      List.replicate (2 * k + 1) .b ++ [.c] ++ List.repeatWord [.a, .b] (2 * k + 1) ∈ langL1 := by
    rw [← hG']
    refine G'.step_mem_internalLanguage hbase_odd ?_
    exact ⟨sp, hsp, [], List.replicate (2 * k + 1) .a,
      List.replicate (2 * k + 1) .b ++ [.c] ++ List.repeatWord [.a, .b] (2 * k + 1),
      ([.d], [.e]), huv, by simp [baseWordL1, List.append_assoc], h2k1_lift,
      by simp [List.append_assoc]⟩
  exact targetOddWord_notMem_langL1 k hbad_mem

/-- **Lemma 3.1 (`\label{ic-comp-l1}`, `ic-hier-comp-rev.tex` lines 683–693)**:
the language `langL1 = L(grammarL1)` belongs to
`(cIC(RL_1^V) ∩ cIC(RL_2^P) ∩ cIC(REG_2^Z)) \ cIC(PS)`. -/
theorem ic_comp_l1 :
    (cIC (.rlV 1)).mem AlphaL1 langL1 ∧
    (cIC (.rlP 2)).mem AlphaL1 langL1 ∧
    (cIC (.regZ 2)).mem AlphaL1 langL1 ∧
    ¬ (cIC .ps).mem AlphaL1 langL1 := by
  have hrlP2 : (cIC (.rlP 2)).mem AlphaL1 langL1 := by
    let G_P2 : ContextualGrammar AlphaL1 (.rlP 2) :=
      { pairs :=
          [ { subalphabet := Finset.univ
              selLang := selL1S1
              sel_mem := selL1S1_rl.2
              contexts := {([.a, .b], [.a, .b])}
              contexts_nonempty := fun _ h ↦ by
                rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) },
            { subalphabet := Finset.univ
              selLang := selL1S2
              sel_mem := selL1S2_rl.2
              contexts := {([.d], [.e])}
              contexts_nonempty := fun _ h ↦ by
                rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) } ]
        axioms := {[.c]} }
    refine ⟨G_P2, ?_⟩
    have hstep : ∀ x y, G_P2.InternalStep x y ↔ grammarL1.InternalStep x y := by
      intro x y
      rw [ContextualGrammar.internalStep_iff, ContextualGrammar.internalStep_iff]
      simp only [G_P2, grammarL1, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨sp, rfl | rfl, x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
        · exact ⟨_, Or.inl rfl, x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
        · exact ⟨_, Or.inr rfl, x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
      · rintro ⟨sp, rfl | rfl, x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
        · exact ⟨_, Or.inl rfl, x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
        · exact ⟨_, Or.inr rfl, x₁, x₂, x₃, uv, huv, hx, hx₂, hy⟩
    ext z
    rw [langL1, ContextualGrammar.mem_internalLanguage_iff,
      ContextualGrammar.mem_internalLanguage_iff]
    exact exists_congr fun x ↦ and_congr Iff.rfl (ContextualGrammar.internalDerives_congr hstep x z)
  exact ⟨⟨grammarL1, rfl⟩, hrlP2, langL1_mem_cIC_regZ2, langL1_notMem_cIC_ps⟩

/-- The language generated by `grammarL1` is infinite and proper (`≠ ⊤`). -/
theorem grammarL1_infinite_and_ne_top :
    (grammarL1.internalLanguage : Set (List AlphaL1)).Infinite ∧
      grammarL1.internalLanguage ≠ ⊤ := by
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective baseWordL1 := fun m n hmn ↦ by
      have hlen := congrArg List.length hmn
      simp only [baseWordL1, List.length_append, List.length_replicate,
        List.length_repeatWord, List.length_cons, List.length_nil] at hlen
      omega
    exact (Set.infinite_range_of_injective hinj).mono
      (by rintro _ ⟨n, rfl⟩; exact baseWordL1_mem_langL1 n)
  · intro htop
    have hnil_mem : ([] : List AlphaL1) ∈ langL1 := by rw [langL1, htop]; trivial
    obtain ⟨⟨Lz, Rz, heq, _⟩, _⟩ := invL1_of_mem_langL1 hnil_mem
    simp at heq

end Lemma31

end Papers.arxiv_2309_08724
