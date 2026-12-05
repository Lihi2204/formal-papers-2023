module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02749.CFGRecognition
public import Papers.arxiv_2309_02749.CFGUnambiguous
public import Papers.arxiv_2309_02749.CFGNormalForm
public import Papers.arxiv_2309_02749.CFGLinearBound
public import Papers.arxiv_2309_02749.CFGDCFLBound
public import Papers.arxiv_2309_02749.EFAAbelian
public import Papers.arxiv_2309_02749.EFAGoldstine
public import Papers.arxiv_2309_02749.FATLBounds
public import Papers.arxiv_2309_02749.FATLDecidability
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Unconditional, non-degenerate intended-domain witnesses inhabiting the joint hypotheses of the
paper's headline theorems across Sections 3, 4, and 5 of Victor Mitrana and Mihaela Păun,
*"On the Degree of Extension of Some Models Defining Non-Regular Languages"* (`arXiv:2309.02749`).

## Main definitions

* `Papers.arxiv_2309_02749.anbnQCNFGrammar`: 3-nonterminal unambiguous QCNF grammar generating
  `langAnBn = {a^n b^n | n ≥ 1}` (`false = a`, `true = b`).
* `Papers.arxiv_2309_02749.anbnDPDA`: 4-state deterministic pushdown automaton recognizing
  `langAnBn`.
* `Papers.arxiv_2309_02749.anbnEFA`: 3-state extended finite automaton over `Multiplicative ℤ`
  recognizing `langAnBn`.
* `Papers.arxiv_2309_02749.jumpingDFATL`: 2-state deterministic FATL with a genuine translucent
  jump (`jcWord [false, true] = 1`).

## Main results

* `witness_qcnf_dtime_and_unambiguous`: `anbnQCNFGrammar` jointly satisfies
  `IsQuasiChomskyNormalForm`, `IsQuasiNormalForm`, `IsProper`, `IsUnambiguous`,
  `¬ language.IsRegular`, `∀ n, dnregGrammar G n ≤ n`, and `TimeConstructible id`.
* `witness_dcfl_not_regular_dnreg`: `langAnBn` jointly satisfies
  `Cslib.Language.IsDeterministicContextFree`, `¬ IsRegular`, and `∈ DNREG id`.
* `witness_efa_and_fatl`: `anbnEFA` recognizes `langAnBn` over `Multiplicative ℤ`,
  `Multiplicative (ZMod 3)` inhabits the finite-finitely-generated-subgroups hypothesis,
  `FreeGroup (Fin 2)` inhabits the infinite-cyclic-subgroup hypothesis, `equalABFATL` recognizes
  `langEqualAB`, and `jumpingDFATL` exhibits a genuine deterministic translucent jump.
-/

public section

namespace Papers.arxiv_2309_02749

open Cslib Cslib.Automata

/-! ### Section 1: 3-nonterminal unambiguous QCNF grammar for `{a^n b^n | n ≥ 1}` -/

/-- Three-nonterminal QCNF grammar (`0 = S`, `1 = R`, `2 = B`) with rules `S → a R`, `R → b`,
`R → S B`, `B → b` generating `langAnBn = {a^n b^n | n ≥ 1}` (`false = a`, `true = b`). -/
abbrev anbnQCNFGrammar : ContextFreeGrammar Bool where
  NT := Fin 3
  initial := 0
  rules :=
    ([⟨0, [.terminal false, .nonterminal 1]⟩,
      ⟨1, [.terminal true]⟩,
      ⟨1, [.nonterminal 0, .nonterminal 2]⟩,
      ⟨2, [.terminal true]⟩] : List (ContextFreeRule Bool (Fin 3))).toFinset

private lemma anbnQCNFGrammar_rules_mem {r : ContextFreeRule Bool (Fin 3)} :
    r ∈ anbnQCNFGrammar.rules ↔
      r = ⟨0, [.terminal false, .nonterminal 1]⟩ ∨
      r = ⟨1, [.terminal true]⟩ ∨
      r = ⟨1, [.nonterminal 0, .nonterminal 2]⟩ ∨
      r = ⟨2, [.terminal true]⟩ := by
  simp only [anbnQCNFGrammar, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]

/-- `anbnQCNFGrammar` is in quasi Chomsky normal form. -/
theorem anbnQCNFGrammar_isQCNF : IsQuasiChomskyNormalForm anbnQCNFGrammar := by
  intro r hr
  rw [anbnQCNFGrammar_rules_mem] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨false, 1, rfl⟩)
  · exact Or.inl ⟨true, rfl⟩
  · exact Or.inr (Or.inr ⟨0, 2, rfl⟩)
  · exact Or.inl ⟨true, rfl⟩

private def anbnTreeSoundProp : (x : Symbol Bool (Fin 3)) → ParseTree anbnQCNFGrammar x → Prop
  | .terminal a, t => t.yield = [a] ∧ t.nonregCount = 0
  | .nonterminal A, t =>
    (A = 0 → ∃ n ≥ 1, t.yield = List.replicate n false ++ List.replicate n true ∧
      t.nonregCount = n - 1) ∧
    (A = 1 → ∃ n : ℕ, t.yield = List.replicate n false ++ List.replicate (n + 1) true ∧
      t.nonregCount = n) ∧
    (A = 2 → t.yield = [true] ∧ t.nonregCount = 0)

private lemma anbnQCNFGrammar_tree_sound_aux :
    ∀ (sz : ℕ) {x : Symbol Bool (Fin 3)} (t : ParseTree anbnQCNFGrammar x),
      t.size ≤ sz → anbnTreeSoundProp x t
  | 0, _, .leaf _, hsz => by simp at hsz
  | 0, _, .node _ _ _, hsz => by simp at hsz
  | _ + 1, _, .leaf a, _ => ⟨by simp, by simp⟩
  | sz + 1, _, .node r hr f, hsz => by
    have hr' := anbnQCNFGrammar_rules_mem.mp hr
    cases r with
    | mk lhs rhs =>
      rcases hr' with h | h | h | h
      all_goals simp only [ContextFreeRule.mk.injEq] at h
      all_goals rcases h with ⟨rfl, rfl⟩
      · match f with
        | .cons t₁ (.cons t₂ .nil) =>
          simp only [ParseTree.size_node, ParseForest.size_cons, ParseForest.size_nil] at hsz
          have h1 := anbnQCNFGrammar_tree_sound_aux sz t₁ (by omega)
          have h2 := (anbnQCNFGrammar_tree_sound_aux sz t₂ (by omega)).2.1 rfl
          rcases h2 with ⟨n, hy, hc⟩
          refine ⟨(fun _ ↦ ⟨n + 1, by omega, ?_, ?_⟩), (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
          · simp only [ParseTree.yield_node, ParseForest.yield_cons, ParseForest.yield_nil,
              h1.1, hy, List.append_nil, List.nil_append, List.replicate_succ, List.cons_append]
          · have hreg : IsRegularRule (⟨0, [.terminal false, .nonterminal 1]⟩ :
                ContextFreeRule Bool (Fin 3)) :=
              (isRegularRule_iff _).mpr (Or.inr ⟨[false], 1, rfl⟩)
            simp [hreg, h1.2, hc]
      · match f with
        | .cons t₁ .nil =>
          simp only [ParseTree.size_node, ParseForest.size_cons, ParseForest.size_nil] at hsz
          have h1 := anbnQCNFGrammar_tree_sound_aux sz t₁ (by omega)
          refine ⟨(fun h ↦ by cases h), (fun _ ↦ ⟨0, ?_, ?_⟩), (fun h ↦ by cases h)⟩
          · simp [h1.1]
          · have hreg : IsRegularRule (⟨1, [.terminal true]⟩ : ContextFreeRule Bool (Fin 3)) :=
              (isRegularRule_iff _).mpr (Or.inl ⟨[true], rfl⟩)
            simp [hreg, h1.2]
      · match f with
        | .cons t₁ (.cons t₂ .nil) =>
          simp only [ParseTree.size_node, ParseForest.size_cons, ParseForest.size_nil] at hsz
          have h1 := (anbnQCNFGrammar_tree_sound_aux sz t₁ (by omega)).1 rfl
          have h2 := (anbnQCNFGrammar_tree_sound_aux sz t₂ (by omega)).2.2 rfl
          rcases h1 with ⟨n, hn, hy, hc⟩
          refine ⟨(fun h ↦ by cases h), (fun _ ↦ ⟨n, ?_, ?_⟩), (fun h ↦ by cases h)⟩
          · simp only [ParseTree.yield_node, ParseForest.yield_cons, ParseForest.yield_nil,
              hy, h2.1, List.append_nil, List.append_assoc, List.replicate_succ']
          · have hnr : ¬ IsRegularRule (⟨1, [.nonterminal 0, .nonterminal 2]⟩ :
                ContextFreeRule Bool (Fin 3)) := by
              rw [isRegularRule_iff]
              rintro (⟨w, hw⟩ | ⟨w, B, hw⟩)
              · have : Symbol.nonterminal (0 : Fin 3) ∈ w.map Symbol.terminal := by
                  rw [← hw]; simp
                simp at this
              · cases w <;> simp at hw
            simp only [ParseTree.nonregCount_node, ParseForest.nonregCount_cons,
              ParseForest.nonregCount_nil, hnr, ↓reduceIte, hc, h2.2, add_zero]
            omega
      · match f with
        | .cons t₁ .nil =>
          simp only [ParseTree.size_node, ParseForest.size_cons, ParseForest.size_nil] at hsz
          have h1 := anbnQCNFGrammar_tree_sound_aux sz t₁ (by omega)
          refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), (fun _ ↦ ⟨?_, ?_⟩)⟩
          · simp [h1.1]
          · have hreg : IsRegularRule (⟨2, [.terminal true]⟩ : ContextFreeRule Bool (Fin 3)) :=
              (isRegularRule_iff _).mpr (Or.inl ⟨[true], rfl⟩)
            simp [hreg, h1.2]

private lemma anbnQCNFGrammar_tree_sound {x : Symbol Bool (Fin 3)}
    (t : ParseTree anbnQCNFGrammar x) : anbnTreeSoundProp x t :=
  anbnQCNFGrammar_tree_sound_aux t.size t le_rfl

private lemma anbnQCNFGrammar_tree_build :
    ∀ n ≥ 1, ∃ t : ParseTree anbnQCNFGrammar (.nonterminal 0),
      t.yield = List.replicate n false ++ List.replicate n true ∧ t.nonregCount = n - 1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    let r1 : ContextFreeRule Bool (Fin 3) := ⟨1, [.terminal true]⟩
    let r0 : ContextFreeRule Bool (Fin 3) := ⟨0, [.terminal false, .nonterminal 1]⟩
    let tR : ParseTree anbnQCNFGrammar (.nonterminal 1) :=
      .node r1 (anbnQCNFGrammar_rules_mem.mpr (Or.inr (Or.inl rfl))) (.cons (.leaf true) .nil)
    let tS : ParseTree anbnQCNFGrammar (.nonterminal 0) :=
      .node r0 (anbnQCNFGrammar_rules_mem.mpr (Or.inl rfl)) (.cons (.leaf false) (.cons tR .nil))
    refine ⟨tS, by simp [tS, tR], ?_⟩
    have hreg0 : IsRegularRule r0 := (isRegularRule_iff _).mpr (Or.inr ⟨[false], 1, rfl⟩)
    have hreg1 : IsRegularRule r1 := (isRegularRule_iff _).mpr (Or.inl ⟨[true], rfl⟩)
    simp [tS, tR, hreg0, hreg1]
  | succ m ih =>
    rcases ih (by omega) with ⟨tPrev, hy, hc⟩
    let r2 : ContextFreeRule Bool (Fin 3) := ⟨2, [.terminal true]⟩
    let r1b : ContextFreeRule Bool (Fin 3) := ⟨1, [.nonterminal 0, .nonterminal 2]⟩
    let r0 : ContextFreeRule Bool (Fin 3) := ⟨0, [.terminal false, .nonterminal 1]⟩
    let tB : ParseTree anbnQCNFGrammar (.nonterminal 2) :=
      .node r2 (anbnQCNFGrammar_rules_mem.mpr (Or.inr (Or.inr (Or.inr rfl))))
        (.cons (.leaf true) .nil)
    let tR : ParseTree anbnQCNFGrammar (.nonterminal 1) :=
      .node r1b (anbnQCNFGrammar_rules_mem.mpr (Or.inr (Or.inr (Or.inl rfl))))
        (.cons tPrev (.cons tB .nil))
    let tS : ParseTree anbnQCNFGrammar (.nonterminal 0) :=
      .node r0 (anbnQCNFGrammar_rules_mem.mpr (Or.inl rfl))
        (.cons (.leaf false) (.cons tR .nil))
    refine ⟨tS, ?_, ?_⟩
    · have hrep : List.replicate m true ++ [true] = true :: List.replicate m true := by
        rw [← List.replicate_succ', List.replicate_succ]
      simp only [tS, tR, tB, ParseTree.yield_node, ParseTree.yield_leaf, ParseForest.yield_cons,
        ParseForest.yield_nil, hy, List.append_nil, List.nil_append, List.append_assoc,
        List.replicate_succ, List.cons_append, hrep]
    · have hreg0 : IsRegularRule r0 := (isRegularRule_iff _).mpr (Or.inr ⟨[false], 1, rfl⟩)
      have hreg2 : IsRegularRule r2 := (isRegularRule_iff _).mpr (Or.inl ⟨[true], rfl⟩)
      have hnr1 : ¬ IsRegularRule r1b := by
        rw [isRegularRule_iff]
        rintro (⟨w, hw⟩ | ⟨w, B, hw⟩)
        · have : Symbol.nonterminal (0 : Fin 3) ∈ w.map Symbol.terminal := by
            rw [← hw]; simp [r1b]
          simp at this
        · cases w <;> simp [r1b] at hw
      simp only [tS, tR, tB, ParseTree.nonregCount_node, ParseTree.nonregCount_leaf,
        ParseForest.nonregCount_cons, ParseForest.nonregCount_nil, hreg0, hreg2, hnr1,
        ↓reduceIte, hc, add_zero, zero_add]
      omega

/-- `anbnQCNFGrammar` generates `langAnBn`. -/
theorem anbnQCNFGrammar_language : anbnQCNFGrammar.language = langAnBn := by
  ext w
  rw [mem_langAnBn_iff]
  change anbnQCNFGrammar.Derives [.nonterminal 0] (w.map Symbol.terminal) ↔ _
  rw [derives_iff_exists_cfgDeriv]
  constructor
  · rintro ⟨k, hderiv⟩
    rcases cfgDeriv_iff_exists_parseTree.mp hderiv with ⟨t, rfl, _⟩
    rcases (anbnQCNFGrammar_tree_sound t).1 rfl with ⟨n, hn, hy, _⟩
    exact ⟨n, hn, hy⟩
  · rintro ⟨n, hn, rfl⟩
    rcases anbnQCNFGrammar_tree_build n hn with ⟨t, hy, hc⟩
    exact ⟨n - 1, cfgDeriv_iff_exists_parseTree.mpr ⟨t, hy, hc⟩⟩

private lemma anbnQCNFGrammar_unique_aux :
    ∀ (k : ℕ) {x y : Symbol Bool (Fin 3)}
      (t₁ : ParseTree anbnQCNFGrammar x) (t₂ : ParseTree anbnQCNFGrammar y),
      x = y → t₁.size ≤ k → t₁.yield = t₂.yield → HEq t₁ t₂
  | 0, _, _, .leaf _, _, _, hsz, _ => by simp at hsz
  | 0, _, _, .node _ _ _, _, _, hsz, _ => by simp at hsz
  | _ + 1, _, _, .leaf _, .leaf _, hxy, _, _ => by cases hxy; rfl
  | _ + 1, _, _, .leaf _, .node _ _ _, hxy, _, _ => by cases hxy
  | _ + 1, _, _, .node _ _ _, .leaf _, hxy, _, _ => by cases hxy
  | k + 1, _, _, .node r₁ hr₁ f₁, .node r₂ hr₂ f₂, hxy, hsz, hy => by
    have hinput : r₁.input = r₂.input := Symbol.nonterminal.inj hxy
    have hr₁' := anbnQCNFGrammar_rules_mem.mp hr₁
    have hr₂' := anbnQCNFGrammar_rules_mem.mp hr₂
    rcases hr₁' with h1 | h1 | h1 | h1 <;> rcases hr₂' with h2 | h2 | h2 | h2
    all_goals (rw [h1, h2] at hinput; simp at hinput)
    · cases r₁; cases r₂; simp only [ContextFreeRule.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
      match f₁, f₂ with
      | .cons (.leaf _) (.cons b₁ .nil), .cons (.leaf _) (.cons b₂ .nil) =>
        simp only [ParseTree.yield_node, ParseTree.yield_leaf, ParseForest.yield_cons,
          ParseForest.yield_nil, List.append_nil, List.singleton_append, List.cons.injEq,
          true_and] at hy
        simp only [ParseTree.size_node, ParseForest.size_cons, ParseForest.size_nil] at hsz
        have hbeq : b₁ = b₂ := eq_of_heq (anbnQCNFGrammar_unique_aux k b₁ b₂ rfl (by omega) hy)
        subst hbeq; rfl
    · cases r₁; cases r₂; simp only [ContextFreeRule.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
      match f₁, f₂ with
      | .cons (.leaf _) .nil, .cons (.leaf _) .nil => rfl
    · cases r₁; cases r₂; simp only [ContextFreeRule.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
      exfalso
      match f₁, f₂ with
      | .cons (.leaf _) .nil, .cons a₂ (.cons b₂ .nil) =>
        rcases (anbnQCNFGrammar_tree_sound a₂).1 rfl with ⟨n, hn, hya, _⟩
        have hyb := ((anbnQCNFGrammar_tree_sound b₂).2.2 rfl).1
        simp only [ParseTree.yield_node, ParseTree.yield_leaf, ParseForest.yield_cons,
          ParseForest.yield_nil, hya, hyb, List.append_nil] at hy
        have hlen_eq := congrArg List.length hy
        simp at hlen_eq; omega
    · cases r₁; cases r₂; simp only [ContextFreeRule.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
      exfalso
      match f₁, f₂ with
      | .cons a₁ (.cons b₁ .nil), .cons (.leaf _) .nil =>
        rcases (anbnQCNFGrammar_tree_sound a₁).1 rfl with ⟨n, hn, hya, _⟩
        have hyb := ((anbnQCNFGrammar_tree_sound b₁).2.2 rfl).1
        simp only [ParseTree.yield_node, ParseTree.yield_leaf, ParseForest.yield_cons,
          ParseForest.yield_nil, hya, hyb, List.append_nil] at hy
        have hlen_eq := congrArg List.length hy
        simp at hlen_eq; omega
    · cases r₁; cases r₂; simp only [ContextFreeRule.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
      match f₁, f₂ with
      | .cons a₁ (.cons b₁ .nil), .cons a₂ (.cons b₂ .nil) =>
        have hyb1 := ((anbnQCNFGrammar_tree_sound b₁).2.2 rfl).1
        have hyb2 := ((anbnQCNFGrammar_tree_sound b₂).2.2 rfl).1
        simp only [ParseTree.yield_node, ParseForest.yield_cons, ParseForest.yield_nil,
          List.append_nil] at hy
        simp only [ParseTree.size_node, ParseForest.size_cons, ParseForest.size_nil] at hsz
        have hya : a₁.yield = a₂.yield := by
          rw [hyb1, hyb2] at hy
          exact List.append_cancel_right hy
        have haeq : a₁ = a₂ := eq_of_heq (anbnQCNFGrammar_unique_aux k a₁ a₂ rfl (by omega) hya)
        have hbeq : b₁ = b₂ :=
          eq_of_heq (anbnQCNFGrammar_unique_aux k b₁ b₂ rfl (by omega) (hyb1.trans hyb2.symm))
        subst haeq; subst hbeq; rfl
    · cases r₁; cases r₂; simp only [ContextFreeRule.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
      match f₁, f₂ with
      | .cons (.leaf _) .nil, .cons (.leaf _) .nil => rfl

/-- `anbnQCNFGrammar` is unambiguous. -/
theorem anbnQCNFGrammar_isUnambiguous : IsUnambiguous anbnQCNFGrammar := by
  intro w t₁ t₂ h1 h2
  exact eq_of_heq (anbnQCNFGrammar_unique_aux t₁.size t₁ t₂ rfl le_rfl (h1.trans h2.symm))

/-- `dnregGrammar anbnQCNFGrammar n ≤ n` for all `n`. -/
theorem anbnQCNFGrammar_dnreg_le (n : ℕ) : dnregGrammar anbnQCNFGrammar n ≤ n := by
  rw [dnregGrammar_le_iff]
  intro w hlen _
  by_cases hw : w ∈ anbnQCNFGrammar.language
  · rw [anbnQCNFGrammar_language, mem_langAnBn_iff] at hw
    rcases hw with ⟨m, hm, rfl⟩
    rcases anbnQCNFGrammar_tree_build m hm with ⟨t, hy, hc⟩
    have hderiv : CFGDeriv anbnQCNFGrammar [.nonterminal 0]
        ((List.replicate m false ++ List.replicate m true).map Symbol.terminal) (m - 1) :=
      cfgDeriv_iff_exists_parseTree.mpr ⟨t, hy, hc⟩
    have hle := dnregWord_le_of_deriv anbnQCNFGrammar hderiv
    simp at hlen
    omega
  · rw [dnregWord_eq_zero_of_not_mem anbnQCNFGrammar hw]
    exact Nat.zero_le _

/-- Joint non-vacuity witness for the CFG normal-form, unambiguous-grammar, and QCNF recognition
theorems (`main.tex:199-201`, `227-230`, `248-251`, `310-312`). -/
theorem witness_qcnf_dtime_and_unambiguous :
    IsQuasiChomskyNormalForm anbnQCNFGrammar ∧
    IsQuasiNormalForm anbnQCNFGrammar ∧
    IsProper anbnQCNFGrammar ∧
    IsUnambiguous anbnQCNFGrammar ∧
    ¬ anbnQCNFGrammar.language.IsRegular ∧
    (∀ n, dnregGrammar anbnQCNFGrammar n ≤ id n) ∧
    Cslib.Complexity.TimeConstructible id :=
  ⟨anbnQCNFGrammar_isQCNF,
    anbnQCNFGrammar_isQCNF.isQuasiNormalForm,
    anbnQCNFGrammar_isQCNF.isQuasiNormalForm.isProper,
    anbnQCNFGrammar_isUnambiguous,
    by rw [anbnQCNFGrammar_language]; exact not_isRegular_langAnBn,
    anbnQCNFGrammar_dnreg_le,
    Cslib.Complexity.timeConstructible_id⟩

/-! ### Section 2: Non-degenerate DCFL witness for `{a^n b^n | n ≥ 1}` -/

/-- Four-state deterministic pushdown automaton recognizing `langAnBn = {a^n b^n | n ≥ 1}`
(`false = a`, `true = b`; stack bottom `0`, marker `1`). -/
def anbnDPDA : DPDA (Fin 4) Bool (Fin 2) where
  start := 0
  bottom := 0
  accept := {3}
  transition
    | 0, 0, some false => some ⟨1, [1, 0]⟩
    | 1, 1, some false => some ⟨1, [1, 1]⟩
    | 1, 1, some true => some ⟨2, []⟩
    | 2, 1, some true => some ⟨2, []⟩
    | 2, 0, none => some ⟨3, [0]⟩
    | _, _, _ => none
  epsilon_exclusive q γ a h := by
    fin_cases q <;> fin_cases γ <;> cases a <;> simp at h ⊢

private lemma anbnDPDA_run_a (k : ℕ) (u : List Bool) (s : List (Fin 2)) :
    Relation.ReflTransGen anbnDPDA.Step
      ⟨1, List.replicate k false ++ u, 1 :: s⟩
      ⟨1, u, List.replicate k 1 ++ 1 :: s⟩ := by
  induction k generalizing s with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    have h1 : anbnDPDA.Step ⟨1, false :: (List.replicate k false ++ u), 1 :: s⟩
        ⟨1, List.replicate k false ++ u, 1 :: 1 :: s⟩ := rfl
    have hrep : List.replicate k 1 ++ 1 :: 1 :: s = List.replicate (k + 1) 1 ++ 1 :: s := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [List.replicate_succ, List.cons_append, ← hrep]
    exact Relation.ReflTransGen.head h1 (ih (1 :: s))

private lemma anbnDPDA_run_b (k : ℕ) (u : List Bool) (s : List (Fin 2)) :
    Relation.ReflTransGen anbnDPDA.Step
      ⟨2, List.replicate k true ++ u, List.replicate k 1 ++ s⟩
      ⟨2, u, s⟩ := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    have h1 : anbnDPDA.Step
        ⟨2, true :: (List.replicate k true ++ u), 1 :: (List.replicate k 1 ++ s)⟩
        ⟨2, List.replicate k true ++ u, List.replicate k 1 ++ s⟩ := rfl
    simpa [List.replicate_succ, List.cons_append] using Relation.ReflTransGen.head h1 ih

private lemma anbnDPDA_sound {c d : DPDA.Config (Fin 4) Bool (Fin 2)}
    (hrun : Relation.ReflTransGen anbnDPDA.Step c d) (hd_in : d.input = []) (hd_st : d.state = 3) :
    (c.state = 0 → c.stack = [0] → c.input ∈ langAnBn) ∧
    (c.state = 1 → ∀ m : ℕ, c.stack = List.replicate (m + 1) 1 ++ [0] →
      ∃ k : ℕ, c.input = List.replicate k false ++ List.replicate (m + k + 1) true) ∧
    (c.state = 2 → ∀ m : ℕ, c.stack = List.replicate m 1 ++ [0] →
      c.input = List.replicate m true) ∧
    (c.state = 3 → c.input = []) := by
  induction hrun using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases d with ⟨q, inp, stk⟩
    simp only at hd_in hd_st
    subst hd_in; subst hd_st
    exact ⟨(fun h _ ↦ by cases h), (fun h _ _ ↦ by cases h), (fun h _ _ ↦ by cases h),
      (fun _ ↦ rfl)⟩
  | @head c₁ c₂ hstep _ ih =>
    rcases ih with ⟨ih0, ih1, ih2, ih3⟩
    rcases c₁ with ⟨q, inp, stk⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq hstk; subst hq; subst hstk
      cases inp with
      | nil => simp [DPDA.Step, DPDA.step?, anbnDPDA] at hstep
      | cons a rest =>
        cases a with
        | true => simp [DPDA.Step, DPDA.step?, anbnDPDA] at hstep
        | false =>
          have hc₂ : c₂ = ⟨1, rest, [1, 0]⟩ := by
            simpa [DPDA.Step, DPDA.step?, anbnDPDA] using hstep.symm
          subst hc₂
          rcases ih1 rfl 0 rfl with ⟨k, rfl⟩
          rw [mem_langAnBn_iff]
          exact ⟨k + 1, by omega, by simp [List.replicate_succ, List.cons_append]⟩
    · intro hq m hstk; subst hq; subst hstk
      cases inp with
      | nil => simp [DPDA.Step, DPDA.step?, anbnDPDA, List.replicate_succ] at hstep
      | cons a rest =>
        cases a with
        | false =>
          have hc₂ : c₂ = ⟨1, rest, List.replicate (m + 2) 1 ++ [0]⟩ := by
            simpa [DPDA.Step, DPDA.step?, anbnDPDA, List.replicate_succ] using hstep.symm
          subst hc₂
          rcases ih1 rfl (m + 1) rfl with ⟨k, rfl⟩
          refine ⟨k + 1, ?_⟩
          simp only [List.replicate_succ, List.cons_append]
          have : m + 1 + k = m + (k + 1) := by omega
          rw [this]
        | true =>
          have hc₂ : c₂ = ⟨2, rest, List.replicate m 1 ++ [0]⟩ := by
            simpa [DPDA.Step, DPDA.step?, anbnDPDA, List.replicate_succ] using hstep.symm
          subst hc₂
          exact ⟨0, by simpa [List.replicate_succ] using ih2 rfl m rfl⟩
    · intro hq m hstk; subst hq; subst hstk
      cases m with
      | zero =>
        have hc₂ : c₂ = ⟨3, inp, [0]⟩ := by
          simpa [DPDA.Step, DPDA.step?, anbnDPDA] using hstep.symm
        subst hc₂
        exact ih3 rfl
      | succ m =>
        cases inp with
        | nil => simp [DPDA.Step, DPDA.step?, anbnDPDA, List.replicate_succ] at hstep
        | cons a rest =>
          cases a with
          | false => simp [DPDA.Step, DPDA.step?, anbnDPDA, List.replicate_succ] at hstep
          | true =>
            have hc₂ : c₂ = ⟨2, rest, List.replicate m 1 ++ [0]⟩ := by
              simpa [DPDA.Step, DPDA.step?, anbnDPDA, List.replicate_succ] using hstep.symm
            subst hc₂
            simpa [List.replicate_succ] using ih2 rfl m rfl
    · intro hq; subst hq
      cases stk with
      | nil => simp [DPDA.Step, DPDA.step?] at hstep
      | cons γ tail =>
        fin_cases γ <;> cases inp <;> simp [DPDA.Step, DPDA.step?, anbnDPDA] at hstep

/-- `langAnBn` is a deterministic context-free language. -/
theorem langAnBn_isDeterministicContextFree :
    Cslib.Language.IsDeterministicContextFree langAnBn := by
  refine ⟨inferInstance, Fin 4, Fin 2, inferInstance, inferInstance, anbnDPDA, ?_⟩
  ext w
  change Acceptor.Accepts anbnDPDA w ↔ w ∈ langAnBn
  rw [DPDA.accepts_iff, mem_langAnBn_iff]
  constructor
  · rintro ⟨q, hq, stk, hrun⟩
    have hq3 : q = 3 := hq
    exact mem_langAnBn_iff.mp ((anbnDPDA_sound hrun rfl hq3).1 rfl rfl)
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 : anbnDPDA.Step (anbnDPDA.initial
          (List.replicate (m + 1) false ++ List.replicate (m + 1) true))
        ⟨1, List.replicate m false ++ List.replicate (m + 1) true, [1, 0]⟩ := by
      simp [DPDA.Step, DPDA.step?, DPDA.initial, anbnDPDA, List.replicate_succ]
    have h2 := anbnDPDA_run_a m (List.replicate (m + 1) true) [0]
    have h3 : anbnDPDA.Step ⟨1, List.replicate (m + 1) true, List.replicate m 1 ++ [1, 0]⟩
        ⟨2, List.replicate m true, List.replicate m 1 ++ [0]⟩ := by
      have hrep : List.replicate m (1 : Fin 2) ++ [1, 0] =
          1 :: (List.replicate m (1 : Fin 2) ++ [0]) := by
        rw [show ([1, 0] : List (Fin 2)) = [1] ++ [0] from rfl, ← List.append_assoc,
          ← List.replicate_succ', List.replicate_succ]
        rfl
      rw [hrep]
      simp [DPDA.Step, DPDA.step?, anbnDPDA, List.replicate_succ]
    have h4 := anbnDPDA_run_b m [] [0]
    have h5 : anbnDPDA.Step ⟨2, [], [0]⟩ ⟨3, [], [0]⟩ := rfl
    refine ⟨3, rfl, [0], ?_⟩
    have h234 : Relation.ReflTransGen anbnDPDA.Step
        ⟨1, List.replicate m false ++ List.replicate (m + 1) true, [1, 0]⟩
        ⟨2, [], [0]⟩ :=
      h2.trans (Relation.ReflTransGen.head h3 (by simpa using h4))
    exact Relation.ReflTransGen.head h1 (h234.trans (Relation.ReflTransGen.single h5))

/-- Joint non-vacuity witness for the DCFL lower-bound theorem (`main.tex:296-298`). -/
theorem witness_dcfl_not_regular_dnreg :
    Cslib.Language.IsDeterministicContextFree langAnBn ∧
    ¬ langAnBn.IsRegular ∧
    langAnBn ∈ DNREG id := by
  refine ⟨langAnBn_isDeterministicContextFree, not_isRegular_langAnBn, ?_⟩
  refine isContextFree_subset_dnreg_id ?_
  exact ⟨anbnQCNFGrammar, anbnQCNFGrammar_language⟩

/-! ### Section 3: Non-degenerate EFA and FATL/DFATL witnesses -/

/-- Three-state EFA over `Multiplicative ℤ` accepting `langAnBn = {a^n b^n | n ≥ 1}`. -/
def anbnEFA : EFA (Fin 3) Bool (Multiplicative ℤ) where
  start := 0
  accept := {2}
  trans q a :=
    if q = 0 ∧ a = false then {(1, Multiplicative.ofAdd 1)}
    else if q = 1 ∧ a = false then {(1, Multiplicative.ofAdd 1)}
    else if q = 1 ∧ a = true then {(2, Multiplicative.ofAdd (-1))}
    else if q = 2 ∧ a = true then {(2, Multiplicative.ofAdd (-1))}
    else ∅

private lemma anbnEFA_trans_mem (q s : Fin 3) (a : Bool) (r : Multiplicative ℤ) :
    (s, r) ∈ anbnEFA.trans q a ↔
      (q = 0 ∧ a = false ∧ s = 1 ∧ r = Multiplicative.ofAdd 1) ∨
      (q = 1 ∧ a = false ∧ s = 1 ∧ r = Multiplicative.ofAdd 1) ∨
      (q = 1 ∧ a = true ∧ s = 2 ∧ r = Multiplicative.ofAdd (-1)) ∨
      (q = 2 ∧ a = true ∧ s = 2 ∧ r = Multiplicative.ofAdd (-1)) := by
  fin_cases q <;> cases a <;> simp [anbnEFA]

private lemma anbnEFA_run_a (k : ℕ) (u : List Bool) (z : ℤ) :
    anbnEFA.Run (1, List.replicate k false ++ u, Multiplicative.ofAdd z)
      (1, u, Multiplicative.ofAdd (z + k)) k := by
  induction k generalizing z with
  | zero => simpa only [List.replicate_zero, List.nil_append, Nat.cast_zero, add_zero] using
      EFA.Run.refl ((1 : Fin 3), u, Multiplicative.ofAdd z)
  | succ k ih =>
    have hne : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := by decide
    have hmem : ((1 : Fin 3), Multiplicative.ofAdd (1 : ℤ)) ∈ anbnEFA.trans 1 false :=
      (anbnEFA_trans_mem _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
    have hmul : Multiplicative.ofAdd z * Multiplicative.ofAdd (1 : ℤ) =
        Multiplicative.ofAdd (z + 1) := rfl
    have hadd : z + 1 + (k : ℤ) = z + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hih := ih (z + 1)
    rw [← hmul, hadd] at hih
    simpa only [List.replicate_succ, List.cons_append] using EFA.Run.nonreg hne hmem hih

private lemma anbnEFA_run_b (k : ℕ) (u : List Bool) (z : ℤ) :
    anbnEFA.Run (2, List.replicate k true ++ u, Multiplicative.ofAdd z)
      (2, u, Multiplicative.ofAdd (z - k)) k := by
  induction k generalizing z with
  | zero => simpa only [List.replicate_zero, List.nil_append, Nat.cast_zero, sub_zero] using
      EFA.Run.refl ((2 : Fin 3), u, Multiplicative.ofAdd z)
  | succ k ih =>
    have hne : Multiplicative.ofAdd (-1 : ℤ) ≠ 1 := by decide
    have hmem : ((2 : Fin 3), Multiplicative.ofAdd (-1 : ℤ)) ∈ anbnEFA.trans 2 true :=
      (anbnEFA_trans_mem _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))
    have hmul : Multiplicative.ofAdd z * Multiplicative.ofAdd (-1 : ℤ) =
        Multiplicative.ofAdd (z - 1) := by
      change Multiplicative.ofAdd (z + (-1)) = Multiplicative.ofAdd (z - 1); ring_nf
    have hsub : z - 1 - (k : ℤ) = z - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hih := ih (z - 1)
    rw [← hmul, hsub] at hih
    simpa only [List.replicate_succ, List.cons_append] using EFA.Run.nonreg hne hmem hih

private lemma anbnEFA_state2_neg_absurd {u : List Bool} {z : ℤ} {k : ℕ}
    (hr : anbnEFA.Run (2, u, Multiplicative.ofAdd z) (2, [], 1) k) (hz : z < 0) : False := by
  generalize hc₁ : ((2 : Fin 3), u, Multiplicative.ofAdd z) = c₁ at hr
  generalize hc₂ : ((2 : Fin 3), ([] : List Bool), (1 : Multiplicative ℤ)) = c₂ at hr
  induction hr generalizing u z with
  | refl =>
    rw [← hc₁] at hc₂
    have h1 : Multiplicative.ofAdd z = (1 : Multiplicative ℤ) :=
      (Prod.mk.inj (Prod.mk.inj hc₂).2).2.symm
    have hz0 : z = 0 := Multiplicative.ofAdd.injective h1
    omega
  | reg hmem _ _ =>
    rcases Prod.mk.inj hc₁ with ⟨hq', _⟩
    rw [anbnEFA_trans_mem] at hmem
    rcases hmem with ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩
    · exact (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) h1.symm
    · exact (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) h1.symm
    · exact (by decide : Multiplicative.ofAdd (-1 : ℤ) ≠ 1) h1.symm
    · exact (by decide : Multiplicative.ofAdd (-1 : ℤ) ≠ 1) h1.symm
  | nonreg _ hmem _ ih =>
    rcases Prod.mk.inj hc₁ with ⟨hq', h2'⟩
    rcases Prod.mk.inj h2' with ⟨_, hm'⟩
    subst hm'
    rw [anbnEFA_trans_mem] at hmem
    rcases hmem with ⟨hq0, _, _, _⟩ | ⟨hq1, _, _, _⟩ | ⟨hq1, _, _, _⟩ | ⟨_, _, hs2, hr1⟩
    · rw [← hq'] at hq0; exact absurd hq0 (by decide)
    · rw [← hq'] at hq1; exact absurd hq1 (by decide)
    · rw [← hq'] at hq1; exact absurd hq1 (by decide)
    · subst hs2; subst hr1
      have hmul : Multiplicative.ofAdd z * Multiplicative.ofAdd (-1 : ℤ) =
          Multiplicative.ofAdd (z - 1) := by
        change Multiplicative.ofAdd (z + (-1)) = Multiplicative.ofAdd (z - 1); ring_nf
      exact ih (z := z - 1) (by omega) (by rw [hmul]) hc₂

private lemma anbnEFA_sound {q : Fin 3} {w : List Bool} {z : ℤ} {k : ℕ}
    (hr : anbnEFA.Run (q, w, Multiplicative.ofAdd z) (2, [], 1) k) :
    (q = 0 → z = 0 → w ∈ langAnBn) ∧
    (q = 1 → 1 ≤ z → ∃ m : ℕ, w = List.replicate m false ++ List.replicate (z.toNat + m) true) ∧
    (q = 2 → 0 ≤ z → w = List.replicate z.toNat true) := by
  generalize hc₁ : (q, w, Multiplicative.ofAdd z) = c₁ at hr
  generalize hc₂ : ((2 : Fin 3), ([] : List Bool), (1 : Multiplicative ℤ)) = c₂ at hr
  induction hr generalizing q w z with
  | refl =>
    rw [← hc₁] at hc₂
    rcases Prod.mk.inj hc₂ with ⟨hq, h2⟩
    rcases Prod.mk.inj h2 with ⟨hw, hz⟩
    subst hq; subst hw
    have hz0 : z = 0 := Multiplicative.ofAdd.injective hz.symm
    subst hz0
    exact ⟨(fun h _ ↦ by cases h), (fun h _ ↦ by cases h), (fun _ _ ↦ rfl)⟩
  | reg hmem _ _ =>
    rw [anbnEFA_trans_mem] at hmem
    exfalso
    rcases hmem with ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩
    · exact (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) h1.symm
    · exact (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) h1.symm
    · exact (by decide : Multiplicative.ofAdd (-1 : ℤ) ≠ 1) h1.symm
    · exact (by decide : Multiplicative.ofAdd (-1 : ℤ) ≠ 1) h1.symm
  | nonreg _ hmem hrest ih =>
    rcases Prod.mk.inj hc₁ with ⟨hq, h2⟩
    rcases Prod.mk.inj h2 with ⟨hw, hm⟩
    subst hq; subst hw; subst hm
    rw [anbnEFA_trans_mem] at hmem
    rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hmul : Multiplicative.ofAdd z * Multiplicative.ofAdd (1 : ℤ) =
          Multiplicative.ofAdd (z + 1) := rfl
      have hrec := (ih (q := 1) (w := _) (z := z + 1) (by rw [hmul]) hc₂).2.1 rfl
      refine ⟨(fun _ hz0 ↦ ?_), (fun h _ ↦ by cases h), (fun h _ ↦ by cases h)⟩
      subst hz0
      rcases hrec (by omega) with ⟨m, rfl⟩
      rw [mem_langAnBn_iff]
      exact ⟨m + 1, by omega, by
        rw [show (0 + 1 : ℤ).toNat + m = m + 1 by omega]
        simp [List.replicate_succ, List.cons_append]⟩
    · have hmul : Multiplicative.ofAdd z * Multiplicative.ofAdd (1 : ℤ) =
          Multiplicative.ofAdd (z + 1) := rfl
      have hrec := (ih (q := 1) (w := _) (z := z + 1) (by rw [hmul]) hc₂).2.1 rfl
      refine ⟨(fun h _ ↦ by cases h), (fun _ hz1 ↦ ?_), (fun h _ ↦ by cases h)⟩
      rcases hrec (by omega) with ⟨m, rfl⟩
      refine ⟨m + 1, ?_⟩
      have hnat : (z + 1).toNat + m = z.toNat + (m + 1) := by omega
      simp [List.replicate_succ, List.cons_append, hnat]
    · have hmul : Multiplicative.ofAdd z * Multiplicative.ofAdd (-1 : ℤ) =
          Multiplicative.ofAdd (z - 1) := by
        change Multiplicative.ofAdd (z + (-1)) = Multiplicative.ofAdd (z - 1); ring_nf
      have hrec := (ih (q := 2) (w := _) (z := z - 1) (by rw [hmul]) hc₂).2.2 rfl
      refine ⟨(fun h _ ↦ by cases h), (fun _ hz1 ↦ ?_), (fun h _ ↦ by cases h)⟩
      refine ⟨0, ?_⟩
      have hnat : z.toNat = (z - 1).toNat + 1 := by omega
      rw [hrec (by omega), hnat]
      simp [List.replicate_succ]
    · have hmul : Multiplicative.ofAdd z * Multiplicative.ofAdd (-1 : ℤ) =
          Multiplicative.ofAdd (z - 1) := by
        change Multiplicative.ofAdd (z + (-1)) = Multiplicative.ofAdd (z - 1); ring_nf
      have hrec := (ih (q := 2) (w := _) (z := z - 1) (by rw [hmul]) hc₂).2.2 rfl
      refine ⟨(fun h _ ↦ by cases h), (fun h _ ↦ by cases h), (fun _ hz0 ↦ ?_)⟩
      by_cases hz_eq : z = 0
      · subst hz_eq
        rw [hmul, ← hc₂] at hrest
        exact (anbnEFA_state2_neg_absurd hrest (by omega)).elim
      · have hnat : z.toNat = (z - 1).toNat + 1 := by omega
        rw [hrec (by omega), hnat]
        simp [List.replicate_succ]

/-- `anbnEFA` accepts `langAnBn`. -/
theorem anbnEFA_language : anbnEFA.language = langAnBn := by
  ext w
  rw [EFA.mem_language_iff, mem_langAnBn_iff]
  constructor
  · rintro ⟨q, hq, k, hr⟩
    have hq2 : q = 2 := hq
    subst hq2
    exact mem_langAnBn_iff.mp ((anbnEFA_sound (z := 0) hr).1 rfl rfl)
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨2, rfl, 2 * m + 2, ?_⟩
    have hne1 : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := by decide
    have hnem : Multiplicative.ofAdd (-1 : ℤ) ≠ 1 := by decide
    have h1 : ((1 : Fin 3), Multiplicative.ofAdd (1 : ℤ)) ∈ anbnEFA.trans 0 false :=
      (anbnEFA_trans_mem _ _ _ _).mpr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    have h3 : ((2 : Fin 3), Multiplicative.ofAdd (-1 : ℤ)) ∈ anbnEFA.trans 1 true :=
      (anbnEFA_trans_mem _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
    have h2 := anbnEFA_run_a m (List.replicate (m + 1) true) 1
    have h4 := anbnEFA_run_b m [] (m : ℤ)
    have h34 : anbnEFA.Run (1, List.replicate (m + 1) true, Multiplicative.ofAdd (1 + (m : ℤ)))
        (2, [], 1) (m + 1) := by
      have hm1 : Multiplicative.ofAdd (1 + (m : ℤ)) * Multiplicative.ofAdd (-1 : ℤ) =
          Multiplicative.ofAdd (m : ℤ) := by
        change Multiplicative.ofAdd (1 + (m : ℤ) + (-1)) = Multiplicative.ofAdd (m : ℤ); ring_nf
      have h0 : Multiplicative.ofAdd ((m : ℤ) - m) = (1 : Multiplicative ℤ) := by
        simp [sub_self]
      rw [← hm1, h0] at h4
      simpa only [List.replicate_succ, List.append_nil] using EFA.Run.nonreg hnem h3 h4
    have h234 := h2.trans h34
    rw [← one_mul (Multiplicative.ofAdd (1 : ℤ))] at h234
    have hfull := EFA.Run.nonreg hne1 h1 h234
    have hcnt : m + (m + 1) + 1 = 2 * m + 2 := by omega
    change anbnEFA.Run (0, _, 1) (2, [], 1) (2 * m + 2)
    simpa only [List.replicate_succ, List.cons_append, hcnt] using hfull

/-- Two-state deterministic FATL where `false` is translucent in state `0`, jumping over `false`
to read `true` into accepting state `1`. -/
def jumpingDFATL : DFATL (Fin 2) Bool where
  start := 0
  accept := {1}
  trans
    | 0, true => some 1
    | 1, false => some 1
    | _, _ => none

/-- Joint non-vacuity witnesses for Section 4 (`EFA`) and Section 5 (`FATL`/`DFATL`) headline
theorems (`main.tex:402-405`, `470-472`, `489-492`, `583-585`, `600-602`). -/
theorem witness_efa_and_fatl :
    anbnEFA.language = langAnBn ∧
    (∀ H : Subgroup (Multiplicative (ZMod 3)), H.FG → Finite H) ∧
    (∃ g : FreeGroup (Fin 2), Infinite (Subgroup.zpowers g)) ∧
    equalABFATL.language = langEqualAB ∧
    ([false, true] ∈ jumpingDFATL.toFATL.language ∧
      1 ≤ jumpingDFATL.toFATL.jcWord [false, true]) := by
  refine ⟨anbnEFA_language, fun _ _ ↦ inferInstance, ?_, equalABFATL_language, ?_⟩
  · refine ⟨FreeGroup.of 0, ?_⟩
    have hinj : Function.Injective (fun k : ℤ ↦
        (⟨(FreeGroup.of (0 : Fin 2)) ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩ :
          Subgroup.zpowers (FreeGroup.of (0 : Fin 2)))) := by
      intro k₁ k₂ h
      have hval : (FreeGroup.of (0 : Fin 2)) ^ k₁ = (FreeGroup.of (0 : Fin 2)) ^ k₂ :=
        congrArg Subtype.val h
      have hhom := congrArg (FreeGroup.lift (fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ))) hval
      simp only [map_zpow, FreeGroup.lift_apply_of] at hhom
      have : Multiplicative.ofAdd k₁ = Multiplicative.ofAdd k₂ := by
        simpa [← ofAdd_zsmul] using hhom
      exact Multiplicative.ofAdd.injective this
    exact Infinite.of_injective _ hinj
  · have hmem : [false, true] ∈ jumpingDFATL.toFATL.language := by
      rw [FATL.mem_language_iff]
      refine ⟨1, by simp [jumpingDFATL], 1, ?_⟩
      rw [DFATL.toFATL_start]
      have hj : jumpingDFATL.toFATL.JumpStep (0, [false, true]) (1, [false]) := by
        rw [FATL.jumpStep_iff]
        refine ⟨[false], true, [], List.cons_ne_nil _ _, rfl, ?_, ?_, rfl⟩
        · rw [DFATL.mem_toFATL_trans]; rfl
        · intro b hb
          simp only [List.mem_singleton] at hb; subst hb
          rw [FATL.isTranslucent_iff]
          intro p hp
          rw [DFATL.mem_toFATL_trans] at hp
          simp [jumpingDFATL] at hp
      have hr : jumpingDFATL.toFATL.RegStep (1, [false]) (1, []) := by
        rw [FATL.regStep_iff]
        exact ⟨false, [], rfl, by rw [DFATL.mem_toFATL_trans]; rfl, rfl⟩
      exact FATL.Run.jump hj (FATL.Run.reg hr (FATL.Run.refl _))
    refine ⟨hmem, ?_⟩
    by_contra hlt
    have h0 : jumpingDFATL.toFATL.jcWord [false, true] = 0 := by omega
    rcases FATL.exists_run_jcWord jumpingDFATL.toFATL hmem with ⟨qf, _, hrun⟩
    rw [h0, DFATL.toFATL_start] at hrun
    cases hrun with
    | reg hreg _ =>
      rw [FATL.regStep_iff] at hreg
      rcases hreg with ⟨a, y, h1, ha, _⟩
      simp only [List.cons.injEq] at h1
      rcases h1 with ⟨rfl, _⟩
      rw [DFATL.mem_toFATL_trans] at ha
      simp [jumpingDFATL] at ha

end Papers.arxiv_2309_02749
