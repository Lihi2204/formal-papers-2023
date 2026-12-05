module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Kožár, Zbyněk Křivka, Alexander
   Meduna, "Final Sentential Forms", arXiv:2309.08719, https://arxiv.org/abs/2309.08719, DOI:
   https://doi.org/10.4204/EPTCS.388.6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08719.Defs
public import Papers.arxiv_2309_08719.MainTheorems

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Papers.arxiv_2309_08719.EvenPalindromeSimulation
import Papers.arxiv_2309_08719.PalindromeSimulation
import Papers.arxiv_2309_08719.QueueFromRE
import Papers.arxiv_2309_08719.QueueNormalForm
import Papers.arxiv_2309_08719.RegularFinalization

/-!
# Final Sentential Forms — Example 1 and Non-Vacuity Witnesses

This module formalizes Example 1 of Kožár, Křivka, and Meduna,
*"Final Sentential Forms"* (`arXiv:2309.08719`, Section 1, `main.tex:96-119`), together with
unconditional non-degenerate joint non-vacuity witnesses for the headline theorems.

## Main definitions

* `Papers.arxiv_2309_08719.ex1Lang`, `ex1Grammar`, `ex1W`, `ex1F`: the morphological
  consonant–vowel scheme language $L = \{w\#\sigma(w) \mid w \in \Sigma^+\}$ and its finalizing
  CFG from Example 1 (`main.tex:96-119`).

## Main results

* `Papers.arxiv_2309_08719.finalizedLanguage_ex1Grammar_eq`: $L(G, F) = L$ for Example 1,
  with English-alphabet witnesses `english_the_110_mem`, `english_the_100_notMem`, and
  `english_the_1100_notMem`.
* `Papers.arxiv_2309_08719.witness_theorem_cfReg_eq_cf` and `witness_main_re_theorems`:
  unconditional non-degenerate witnesses inhabiting all headline theorems.
-/

public section

namespace Papers.arxiv_2309_08719

open Language

/-! ### Example 1 (`main.tex:96-119`): Consonant–vowel schemes -/

section Example1

/-- The language $L = \{w\#\sigma(w) \mid w \in \Sigma^+\}$ of Example 1 (`main.tex:97`),
pairing each nonempty word $w \in \Sigma^+$ with its consonant (`1`) / vowel (`0`) binary scheme
across the separator `#`. -/
def ex1Lang {α : Type*} (isConsonant : α → Bool) : Language (α ⊕ Ternary) :=
  {z | ∃ w : List α, w ≠ [] ∧
    z = w.map Sum.inl ++ [Sum.inr .hash] ++
      w.map fun a => Sum.inr (Ternary.ofBool (isConsonant a))}

/-- Nonterminals $\{S, A, B, X, Y\}$ of the CFG in Example 1 (`main.tex:100-105`). -/
inductive Ex1NT : Type
  | S | A | B | X | Y
  deriving DecidableEq

/-- Helper mapping a consonant/vowel flag (`true` = consonant, `false` = vowel) to `X` / `Y`. -/
def ex1TagNT : Bool → Ex1NT
  | false => .Y
  | true => .X

private theorem ex1TagNT_injective : Function.Injective ex1TagNT := by
  intro a b h
  cases a <;> cases b <;> simp [ex1TagNT] at h ⊢

/-- Rules of the Example 1 CFG (`main.tex:100-103`). -/
noncomputable def ex1Rules {α : Type*} [Fintype α] (isConsonant : α → Bool) :
    Finset (ContextFreeRule (α ⊕ Ternary) Ex1NT) :=
  let := Classical.decEq (ContextFreeRule (α ⊕ Ternary) Ex1NT)
  let rS : ContextFreeRule (α ⊕ Ternary) Ex1NT :=
    ⟨.S, [.nonterminal .A, .terminal (.inr .hash), .nonterminal .B]⟩
  let rBcont (b : Bool) : ContextFreeRule (α ⊕ Ternary) Ex1NT :=
    ⟨.B, [.terminal (.inr (.ofBool b)), .nonterminal (ex1TagNT b), .nonterminal .B]⟩
  let rBstop (b : Bool) : ContextFreeRule (α ⊕ Ternary) Ex1NT :=
    ⟨.B, [.terminal (.inr (.ofBool b)), .nonterminal (ex1TagNT b)]⟩
  let rAcont (a : α) : ContextFreeRule (α ⊕ Ternary) Ex1NT :=
    ⟨.A, [.terminal (.inl a), .nonterminal .A, .nonterminal (ex1TagNT (isConsonant a))]⟩
  let rAstop (a : α) : ContextFreeRule (α ⊕ Ternary) Ex1NT :=
    ⟨.A, [.terminal (.inl a), .nonterminal (ex1TagNT (isConsonant a))]⟩
  {rS, rBcont false, rBstop false, rBcont true, rBstop true} ∪
    Finset.univ.image rAcont ∪ Finset.univ.image rAstop

/-- The context-free grammar $G$ of Example 1 (`main.tex:100-105`). -/
noncomputable abbrev ex1Grammar {α : Type*} [Fintype α] (isConsonant : α → Bool) :
    ContextFreeGrammar (α ⊕ Ternary) :=
  ⟨Ex1NT, .S, ex1Rules isConsonant⟩

/-- Embedding of $\{0, 1, \#\}$ into $\{Y, X, \#\} \subseteq V$ for Example 1. -/
def ex1Embed {α : Type*} : Ternary ↪ Symbol (α ⊕ Ternary) Ex1NT where
  toFun
    | .zero => .nonterminal .Y
    | .one => .nonterminal .X
    | .hash => .terminal (.inr .hash)
  inj' := by
    intro a b h
    cases a <;> cases b <;> cases h <;> rfl

/-- The subalphabet $W = \{X, Y, \#\}$ of Example 1 (`main.tex:105`). -/
abbrev ex1W (α : Type*) : Set (Symbol (α ⊕ Ternary) Ex1NT) := Set.range ex1Embed

/-- The final language $F = \{w\#w^R \mid w \in \{X, Y\}^*\}$ of Example 1 (`main.tex:105`). -/
noncomputable def ex1F (α : Type*) : Language (ex1W α) :=
  Language.map (Equiv.ofInjective ex1Embed ex1Embed.injective) centerPalindromeLang

theorem isPalindromial_ex1F (α : Type*) : IsPalindromial (ex1F α) := by
  classical
  let e := Equiv.ofInjective (ex1Embed (α := α)) ex1Embed.injective
  refine isPalindromial_iff.mpr ⟨e .hash, {e .zero, e .one}, by simp, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h; have h' := e.injective h; cases h'
    · intro h; have h' := e.injective h; cases h'
  · ext ys
    simp only [ex1F, Language.map]
    rw [mem_palLangOf_iff]
    constructor
    · rintro ⟨xs, hxs, rfl⟩
      rcases mem_centerPalindromeLang_iff.mp hxs with ⟨bs, rfl⟩
      refine ⟨bs.map (fun b => e (Ternary.ofBool b)), ?_, ?_⟩
      · intro a ha
        rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
        cases b <;> simp
      · simp [e, List.map_reverse, List.map_map, Function.comp_def]
    · rintro ⟨u, hu, rfl⟩
      let dec : ex1W α → Bool := fun x => decide (x = e .one)
      have hdec : ∀ a ∈ u, e (Ternary.ofBool (dec a)) = a := by
        intro a ha
        have h := hu a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · have hne : e .zero ≠ e .one := fun h01 => by cases e.injective h01
          simp [dec, hne]
        · simp [dec]
      refine ⟨(u.map dec).map Ternary.ofBool ++ [.hash] ++ ((u.map dec).map Ternary.ofBool).reverse,
        mem_centerPalindromeLang_iff.mpr ⟨u.map dec, rfl⟩, ?_⟩
      have hmap : ((u.map dec).map Ternary.ofBool).map e = u := by
        simp only [List.map_map, Function.comp_def]
        exact (List.map_congr_left hdec).trans (List.map_id u)
      simpa [e, List.map_reverse] using congrArg (fun l => l ++ [e .hash] ++ l.reverse) hmap

theorem isPropagating_ex1Grammar {α : Type*} [Fintype α] (isConsonant : α → Bool) :
    IsPropagating (ex1Grammar isConsonant) := by
  classical
  rw [isPropagating_iff]
  intro r hr
  simp only [ex1Grammar, ex1Rules, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hr
  rcases hr with (((rfl | rfl | rfl | rfl | rfl) | ⟨a, rfl⟩) | ⟨a, rfl⟩) <;> simp

private theorem mem_ex1Rules_iff {α : Type*} [Fintype α] (isConsonant : α → Bool)
    (r : ContextFreeRule (α ⊕ Ternary) Ex1NT) :
    r ∈ ex1Rules isConsonant ↔
      r = ⟨.S, [.nonterminal .A, .terminal (.inr .hash), .nonterminal .B]⟩ ∨
      (∃ b : Bool, r = ⟨.B, [.terminal (.inr (.ofBool b)), .nonterminal (ex1TagNT b),
        .nonterminal .B]⟩) ∨
      (∃ b : Bool, r = ⟨.B, [.terminal (.inr (.ofBool b)), .nonterminal (ex1TagNT b)]⟩) ∨
      (∃ a : α, r = ⟨.A, [.terminal (.inl a), .nonterminal .A,
        .nonterminal (ex1TagNT (isConsonant a))]⟩) ∨
      (∃ a : α, r = ⟨.A, [.terminal (.inl a), .nonterminal (ex1TagNT (isConsonant a))]⟩) := by
  classical
  simp only [ex1Rules, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (((rfl | rfl | rfl | rfl | rfl) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨false, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨false, rfl⟩))
    · exact Or.inr (Or.inl ⟨true, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨true, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))
  · rintro (rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · cases b
      · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · cases b
      · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact Or.inl (Or.inr ⟨a, rfl⟩)
    · exact Or.inr ⟨a, rfl⟩

/-- Exact characterization of `L(G, F)` in Example 1 (`main.tex:118`). -/
theorem finalizedLanguage_ex1Grammar_eq {α : Type*} [Fintype α] (isConsonant : α → Bool) :
    finalizedLanguage (ex1Grammar isConsonant) (ex1W α) (ex1F α) = ex1Lang isConsonant := by
  let g := ex1Grammar isConsonant
  let termL : α → Symbol (α ⊕ Ternary) Ex1NT := fun a => .terminal (.inl a)
  let tagSym : Bool → Symbol (α ⊕ Ternary) Ex1NT := fun b => .nonterminal (ex1TagNT b)
  let pairB : Bool → List (Symbol (α ⊕ Ternary) Ex1NT) :=
    fun b => [.terminal (.inr (.ofBool b)), tagSym b]
  have hNoRewriteTag : ∀ (b : Bool) (r : ContextFreeRule (α ⊕ Ternary) Ex1NT),
      r ∈ g.rules → r.input ≠ ex1TagNT b := by
    intro b r hr
    rcases (mem_ex1Rules_iff isConsonant r).mp hr with
      rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases b <;> simp [ex1TagNT]
  have hA_inv : ∀ xs : List (Symbol (α ⊕ Ternary) Ex1NT),
      g.Derives [.nonterminal .A] xs →
        (∃ w : List α, xs = w.map termL ++ [.nonterminal .A] ++
            (w.map fun a => tagSym (isConsonant a)).reverse) ∨
        (∃ w : List α, w ≠ [] ∧ xs = w.map termL ++
            (w.map fun a => tagSym (isConsonant a)).reverse) := by
    intro xs hder
    induction hder with
    | refl => exact Or.inl ⟨[], by simp⟩
    | @tail β γ _ hprod ih =>
      rcases hprod with ⟨r, hr, hrw⟩
      obtain ⟨p, q, hβ, rfl⟩ := hrw.exists_parts
      have hnt_A : ∀ xs : List (Symbol (α ⊕ Ternary) Ex1NT),
          (∀ s ∈ xs, s ≠ .nonterminal .A ∧ s ≠ .nonterminal .B ∧ s ≠ .nonterminal .S) →
          ∀ u v, xs = u ++ [.nonterminal r.input] ++ v → False := by
        intro xs hxs u v heq
        have hmem : Symbol.nonterminal r.input ∈ xs := by rw [heq]; simp
        have hne := hxs _ hmem
        rcases (mem_ex1Rules_iff isConsonant r).mp hr with
          rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hne
      rcases ih with ⟨w, hw⟩ | ⟨w, _, hw⟩
      · have hne_pre : ∀ s ∈ w.map termL, s ≠ .nonterminal .A ∧ s ≠ .nonterminal .B ∧
            s ≠ .nonterminal .S := by
          intro s hs; rcases List.mem_map.mp hs with ⟨a, _, rfl⟩; simp [termL]
        have hne_suf : ∀ s ∈ (w.map fun a => tagSym (isConsonant a)).reverse,
            s ≠ .nonterminal .A ∧ s ≠ .nonterminal .B ∧ s ≠ .nonterminal .S := by
          intro s hs
          rw [List.mem_reverse] at hs
          rcases List.mem_map.mp hs with ⟨a, _, rfl⟩
          cases isConsonant a <;> simp [tagSym, ex1TagNT]
        have hlen_p : p.length = (w.map termL).length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hget := congrArg (fun l => l[p.length]?) (hβ.symm.trans hw)
            have h1 :
                (p ++ [.nonterminal r.input] ++ q)[p.length]? = some (.nonterminal r.input) := by
              rw [List.append_assoc, List.getElem?_append_right (le_refl _)]; simp
            have h2 : (w.map termL ++ [.nonterminal .A] ++
                (w.map fun a => tagSym (isConsonant a)).reverse)[p.length]? =
                (w.map termL)[p.length]? := by
              rw [List.append_assoc, List.getElem?_append_left hlt]
            rw [h1, h2, List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
            exact hnt_A (w.map termL) hne_pre ((w.map termL).take p.length)
              ((w.map termL).drop (p.length + 1)) (by
                have htake := List.take_append_getElem hlt
                rw [← hget] at htake
                exact (List.take_append_drop (p.length + 1) _).symm.trans
                  (by rw [← htake, List.append_assoc]))
          · have hlt2 : p.length < (p ++ [Symbol.nonterminal r.input] ++ q).length := by simp
            rw [hβ.symm.trans hw] at hlt2
            have hidx : p.length - ((w.map termL).length + 1) <
                ((w.map fun a => tagSym (isConsonant a)).reverse).length := by
              simp only [List.length_append, List.length_singleton] at hlt2; omega
            have hget := congrArg (fun l => l[p.length]?) (hβ.symm.trans hw)
            have h1 :
                (p ++ [.nonterminal r.input] ++ q)[p.length]? = some (.nonterminal r.input) := by
              rw [List.append_assoc, List.getElem?_append_right (le_refl _)]; simp
            have h2 : (w.map termL ++ [.nonterminal .A] ++
                (w.map fun a => tagSym (isConsonant a)).reverse)[p.length]? =
                ((w.map fun a => tagSym (isConsonant a)).reverse)[
                  p.length - ((w.map termL).length + 1)]? := by
              rw [List.getElem?_append_right (by
                simp only [List.length_append, List.length_singleton]; omega)]
              simp only [List.length_append, List.length_singleton]
            rw [h1, h2, List.getElem?_eq_getElem hidx, Option.some.injEq] at hget
            have hmem : Symbol.nonterminal r.input ∈
                (w.map fun a => tagSym (isConsonant a)).reverse :=
              hget ▸ List.getElem_mem hidx
            have hbad := hne_suf _ hmem
            rcases (mem_ex1Rules_iff isConsonant r).mp hr with
              rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hbad
        have hp_eq : p = w.map termL := by
          have := congrArg (List.take p.length) (hβ.symm.trans hw)
          rw [List.append_assoc, List.take_left, List.append_assoc, hlen_p, List.take_left] at this
          exact this
        have htail : [.nonterminal r.input] ++ q =
            [.nonterminal .A] ++ (w.map fun a => tagSym (isConsonant a)).reverse := by
          have := hβ.symm.trans hw
          rw [hp_eq, List.append_assoc, List.append_assoc] at this
          exact List.append_cancel_left this
        simp only [List.singleton_append, List.cons.injEq, Symbol.nonterminal.injEq] at htail
        rcases htail with ⟨hin, hq_eq⟩
        subst hp_eq hq_eq
        rcases (mem_ex1Rules_iff isConsonant r).mp hr with
          rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
        · cases hin
        · cases hin
        · cases hin
        · exact Or.inl ⟨w ++ [a],
            by simp [termL, tagSym, List.reverse_append, List.append_assoc]⟩
        · exact Or.inr ⟨w ++ [a], by simp,
            by simp [termL, tagSym, List.reverse_append, List.append_assoc]⟩
      · exfalso
        have hall : ∀ s ∈ w.map termL ++ (w.map fun a => tagSym (isConsonant a)).reverse,
            s ≠ .nonterminal .A ∧ s ≠ .nonterminal .B ∧ s ≠ .nonterminal .S := by
          intro s hs
          rcases List.mem_append.mp hs with hs | hs
          · rcases List.mem_map.mp hs with ⟨a, _, rfl⟩; simp [termL]
          · rw [List.mem_reverse] at hs
            rcases List.mem_map.mp hs with ⟨a, _, rfl⟩
            cases isConsonant a <;> simp [tagSym, ex1TagNT]
        exact hnt_A _ hall p q (hw.symm.trans hβ)
  have hB_inv : ∀ β : List (Symbol (α ⊕ Ternary) Ex1NT),
      g.Derives [.nonterminal .B] β →
        (∃ bs : List Bool, β = (bs.map pairB).flatten ++ [.nonterminal .B]) ∨
        (∃ bs : List Bool, bs ≠ [] ∧ β = (bs.map pairB).flatten) := by
    intro β hder
    induction hder with
    | refl => exact Or.inl ⟨[], by simp⟩
    | @tail δ γ _ hprod ih =>
      rcases hprod with ⟨r, hr, hrw⟩
      obtain ⟨p, q, hδ, rfl⟩ := hrw.exists_parts
      have hne_flat : ∀ (bs : List Bool) (s : Symbol (α ⊕ Ternary) Ex1NT),
          s ∈ (bs.map pairB).flatten →
          s ≠ .nonterminal .A ∧ s ≠ .nonterminal .B ∧ s ≠ .nonterminal .S := by
        intro bs s hs
        rcases List.mem_flatten.mp hs with ⟨l, hl, hsl⟩
        rcases List.mem_map.mp hl with ⟨b, _, rfl⟩
        simp only [pairB, List.mem_cons, List.mem_nil_iff, or_false] at hsl
        rcases hsl with h | h
        · rw [h]; simp
        · rw [h]; cases b <;> simp [tagSym, ex1TagNT]
      rcases ih with ⟨bs, hbs⟩ | ⟨bs, _, hbs⟩
      · have hlen_p : p.length = (bs.map pairB).flatten.length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hget := congrArg (fun l => l[p.length]?) (hδ.symm.trans hbs)
            have h1 :
                (p ++ [.nonterminal r.input] ++ q)[p.length]? = some (.nonterminal r.input) := by
              rw [List.append_assoc, List.getElem?_append_right (le_refl _)]; simp
            have h2 : ((bs.map pairB).flatten ++ [.nonterminal .B])[p.length]? =
                ((bs.map pairB).flatten)[p.length]? := List.getElem?_append_left hlt
            rw [h1, h2, List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
            have hbad := hne_flat bs _ (hget ▸ List.getElem_mem hlt)
            rcases (mem_ex1Rules_iff isConsonant r).mp hr with
              rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hbad
          · have hlen := congrArg List.length (hδ.symm.trans hbs)
            simp only [List.length_append, List.length_singleton] at hlen
            omega
        have hp_eq : p = (bs.map pairB).flatten := by
          have := congrArg (List.take p.length) (hδ.symm.trans hbs)
          rw [List.append_assoc, List.take_left, hlen_p, List.take_left] at this
          exact this
        have htail : [.nonterminal r.input] ++ q = [.nonterminal .B] := by
          have := hδ.symm.trans hbs
          rw [hp_eq, List.append_assoc] at this
          exact List.append_cancel_left this
        simp only [List.singleton_append, List.cons.injEq, Symbol.nonterminal.injEq] at htail
        rcases htail with ⟨hin, hq_eq⟩
        subst hp_eq hq_eq
        rcases (mem_ex1Rules_iff isConsonant r).mp hr with
          rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · cases hin
        · exact Or.inl ⟨bs ++ [b], by simp [pairB, tagSym, List.append_assoc]⟩
        · exact Or.inr ⟨bs ++ [b], by simp, by simp [pairB, tagSym]⟩
        · cases hin
        · cases hin
      · exfalso
        have hmem : Symbol.nonterminal r.input ∈ (bs.map pairB).flatten := by
          rw [← hbs, hδ]; simp
        have hbad := hne_flat bs _ hmem
        rcases (mem_ex1Rules_iff isConsonant r).mp hr with
          rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hbad
  have hA_der : ∀ w : List α, w ≠ [] →
      g.Derives [.nonterminal .A]
        (w.map termL ++ (w.map fun a => tagSym (isConsonant a)).reverse) := by
    intro w hw
    have hpre : ∀ u : List α, g.Derives [.nonterminal .A]
        (u.map termL ++ [.nonterminal .A] ++ (u.map fun a => tagSym (isConsonant a)).reverse) := by
      intro u
      induction u using List.reverseRecOn with
      | nil => simpa using ContextFreeGrammar.Derives.refl _
      | append_singleton u a ih =>
        have hr : (⟨.A, [.terminal (.inl a), .nonterminal .A,
            .nonterminal (ex1TagNT (isConsonant a))]⟩ :
            ContextFreeRule (α ⊕ Ternary) Ex1NT) ∈ g.rules :=
          (mem_ex1Rules_iff isConsonant _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))))
        have hstep : g.Produces
            (u.map termL ++ [.nonterminal .A] ++ (u.map fun x => tagSym (isConsonant x)).reverse)
            ((u ++ [a]).map termL ++ [.nonterminal .A] ++
              ((u ++ [a]).map fun x => tagSym (isConsonant x)).reverse) := by
          refine ⟨_, hr, ?_⟩
          simpa [termL, tagSym, List.reverse_append, List.append_assoc] using
            ContextFreeRule.rewrites_of_exists_parts
              ⟨.A, [.terminal (.inl a), .nonterminal .A, .nonterminal (ex1TagNT (isConsonant a))]⟩
              (u.map termL) ((u.map fun x => tagSym (isConsonant x)).reverse)
        exact ih.trans_produces hstep
    obtain ⟨u, a, rfl⟩ : ∃ u a, w = u ++ [a] :=
      ⟨w.dropLast, w.getLast hw, (List.dropLast_append_getLast hw).symm⟩
    have hr : (⟨.A, [.terminal (.inl a), .nonterminal (ex1TagNT (isConsonant a))]⟩ :
        ContextFreeRule (α ⊕ Ternary) Ex1NT) ∈ g.rules :=
      (mem_ex1Rules_iff isConsonant _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))))
    have hstep : g.Produces
        (u.map termL ++ [.nonterminal .A] ++ (u.map fun x => tagSym (isConsonant x)).reverse)
        ((u ++ [a]).map termL ++ ((u ++ [a]).map fun x => tagSym (isConsonant x)).reverse) := by
      refine ⟨_, hr, ?_⟩
      simpa [termL, tagSym, List.reverse_append, List.append_assoc] using
        ContextFreeRule.rewrites_of_exists_parts
          ⟨.A, [.terminal (.inl a), .nonterminal (ex1TagNT (isConsonant a))]⟩
          (u.map termL) ((u.map fun x => tagSym (isConsonant x)).reverse)
    exact (hpre u).trans_produces hstep
  have hB_der : ∀ bs : List Bool, bs ≠ [] → g.Derives [.nonterminal .B] (bs.map pairB).flatten := by
    intro bs hbs
    have hpre : ∀ u : List Bool,
        g.Derives [.nonterminal .B] ((u.map pairB).flatten ++ [.nonterminal .B]) := by
      intro u
      induction u using List.reverseRecOn with
      | nil => simpa using ContextFreeGrammar.Derives.refl _
      | append_singleton u b ih =>
        have hr : (⟨.B, [.terminal (.inr (.ofBool b)), .nonterminal (ex1TagNT b),
            .nonterminal .B]⟩ : ContextFreeRule (α ⊕ Ternary) Ex1NT) ∈ g.rules :=
          (mem_ex1Rules_iff isConsonant _).mpr (Or.inr (Or.inl ⟨b, rfl⟩))
        have hstep : g.Produces ((u.map pairB).flatten ++ [.nonterminal .B])
            (((u ++ [b]).map pairB).flatten ++ [.nonterminal .B]) := by
          refine ⟨_, hr, ?_⟩
          simpa [pairB, tagSym, List.append_assoc] using
            ContextFreeRule.rewrites_of_exists_parts
              ⟨.B, [.terminal (.inr (.ofBool b)), .nonterminal (ex1TagNT b), .nonterminal .B]⟩
              (u.map pairB).flatten []
        exact ih.trans_produces hstep
    obtain ⟨u, b, rfl⟩ : ∃ u b, bs = u ++ [b] :=
      ⟨bs.dropLast, bs.getLast hbs, (List.dropLast_append_getLast hbs).symm⟩
    have hr : (⟨.B, [.terminal (.inr (.ofBool b)), .nonterminal (ex1TagNT b)]⟩ :
        ContextFreeRule (α ⊕ Ternary) Ex1NT) ∈ g.rules :=
      (mem_ex1Rules_iff isConsonant _).mpr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))
    have hstep : g.Produces ((u.map pairB).flatten ++ [.nonterminal .B])
        (((u ++ [b]).map pairB).flatten) := by
      refine ⟨_, hr, ?_⟩
      simpa [pairB, tagSym, List.append_assoc] using
        ContextFreeRule.rewrites_of_exists_parts
          ⟨.B, [.terminal (.inr (.ofBool b)), .nonterminal (ex1TagNT b)]⟩
          (u.map pairB).flatten []
    exact (hpre u).trans_produces hstep
  let e := Equiv.ofInjective (ex1Embed (α := α)) ex1Embed.injective
  have hweak_termL : ∀ w : List α, weakId (ex1W α) (w.map termL) = [] := by
    intro w
    rw [weakId_eq_nil_iff]
    rintro s hs ⟨t, ht⟩
    rcases List.mem_map.mp hs with ⟨a, _, rfl⟩
    cases t <;> cases ht
  have hweak_tag : ∀ bs : List Bool,
      weakId (ex1W α) (bs.map tagSym) = bs.map fun b => e (Ternary.ofBool b) := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have hmem : tagSym b ∈ ex1W α :=
        ⟨Ternary.ofBool b, by
          cases b <;> simp only [Ternary.ofBool_false, Ternary.ofBool_true] <;> rfl⟩
      rw [List.map_cons, weakId_cons_of_mem hmem, ih, List.map_cons]
      congr 1
      apply Subtype.ext
      cases b <;> simp only [Ternary.ofBool_false, Ternary.ofBool_true] <;> rfl
  have hweak_pairB : ∀ bs : List Bool,
      weakId (ex1W α) (bs.map pairB).flatten = bs.map fun b => e (Ternary.ofBool b) := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have hnot : Symbol.terminal (N := Ex1NT) (Sum.inr (Ternary.ofBool b)) ∉ ex1W α := by
        rintro ⟨t, ht⟩
        cases b <;> simp only [Ternary.ofBool_false, Ternary.ofBool_true] at ht <;>
          cases t <;> cases ht
      have hmem : tagSym b ∈ ex1W α :=
        ⟨Ternary.ofBool b, by
          cases b <;> simp only [Ternary.ofBool_false, Ternary.ofBool_true] <;> rfl⟩
      simp only [List.map_cons, List.flatten_cons, weakId_append, pairB]
      rw [weakId_cons_of_notMem hnot, weakId_cons_of_mem hmem, weakId_nil, ih]
      simp only [List.singleton_append, List.cons.injEq, and_true]
      apply Subtype.ext
      cases b <;> simp only [Ternary.ofBool_false, Ternary.ofBool_true] <;> rfl
  have hweakT_pairB : ∀ bs : List Bool,
      weakIdT (bs.map pairB).flatten = bs.map fun b => Sum.inr (Ternary.ofBool b) := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih => simp [pairB, tagSym, ih]
  have hweakT_tag : ∀ bs : List Bool, weakIdT (bs.map tagSym) = [] := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih => simp [tagSym, ih]
  ext z
  rw [mem_finalizedLanguage_iff]
  constructor
  · rintro ⟨y, hgen, hmemF, hnw, rfl⟩
    rcases Relation.ReflTransGen.cases_head hgen with rfl | ⟨y₁, hprod, hder₁⟩
    · have hS : Symbol.nonterminal (T := α ⊕ Ternary) Ex1NT.S ∉ ex1W α := by
        rintro ⟨t, ht⟩; cases t <;> cases ht
      have := (weakIdNonW_eq_nil_iff (W := ex1W α) (xs := [.nonterminal .S])).mp hnw .S (by simp)
      exact False.elim (hS this)
    · rcases hprod with ⟨r, hr, hrw⟩
      have hrS : r = ⟨.S, [.nonterminal .A, .terminal (.inr .hash), .nonterminal .B]⟩ := by
        obtain ⟨p, q, hpq, _⟩ := hrw.exists_parts
        have hlen := congrArg List.length hpq
        simp only [List.length_singleton, List.length_append] at hlen
        have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hp0
        simp only [List.nil_append, List.singleton_append, List.cons.injEq,
          Symbol.nonterminal.injEq] at hpq
        rcases (mem_ex1Rules_iff isConsonant r).mp hr with
          rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rfl
        · cases hpq.1
        · cases hpq.1
        · cases hpq.1
        · cases hpq.1
      subst hrS
      have hy₁ : y₁ = [.nonterminal .A, .terminal (.inr .hash), .nonterminal .B] := by
        obtain ⟨p, q, hpq, hy₁⟩ := hrw.exists_parts
        have hlen := congrArg List.length hpq
        simp only [List.length_singleton, List.length_append] at hlen
        have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hp0 hq0
        simpa using hy₁
      subst hy₁
      have hsplit1 : g.Derives ([.nonterminal .A] ++ [.terminal (.inr .hash)] ++ [.nonterminal .B])
          y := by simpa using hder₁
      obtain ⟨y₁₂, yB, hder₁₂, hderB, rfl⟩ := hsplit1.append_split
      obtain ⟨yA, yH, hderA, hderH, rfl⟩ := hder₁₂.append_split
      have hyH : yH = [.terminal (.inr .hash)] := by
        have h := ContextFreeGrammar.derives_map_terminal_iff.mp
          (by simpa using hderH : g.Derives ([Sum.inr Ternary.hash].map Symbol.terminal) yH)
        simpa using h
      subst hyH
      have hnotA : Symbol.nonterminal (T := α ⊕ Ternary) Ex1NT.A ∉ ex1W α := by
        rintro ⟨t, ht⟩; cases t <;> cases ht
      have hnotB : Symbol.nonterminal (T := α ⊕ Ternary) Ex1NT.B ∉ ex1W α := by
        rintro ⟨t, ht⟩; cases t <;> cases ht
      have hnw' := (weakIdNonW_eq_nil_iff (W := ex1W α)).mp hnw
      rcases hA_inv yA hderA with ⟨w, rfl⟩ | ⟨w, hwne, rfl⟩
      · exact False.elim (hnotA (hnw' .A (by simp)))
      rcases hB_inv yB hderB with ⟨bs, rfl⟩ | ⟨bs, _, rfl⟩
      · exact False.elim (hnotB (hnw' .B (by simp)))
      have hhashW : Symbol.terminal (N := Ex1NT) (Sum.inr Ternary.hash) ∈ ex1W α := ⟨.hash, rfl⟩
      have heH : (⟨Symbol.terminal (N := Ex1NT) (Sum.inr Ternary.hash), hhashW⟩ : ex1W α) =
          e .hash := Subtype.ext rfl
      have hweak_y : weakId (ex1W α)
          (w.map termL ++ (w.map fun a => tagSym (isConsonant a)).reverse ++
            [.terminal (.inr .hash)] ++ (bs.map pairB).flatten) =
          ((w.map isConsonant).reverse.map fun b => e (Ternary.ofBool b)) ++ [e .hash] ++
            (bs.map fun b => e (Ternary.ofBool b)) := by
        rw [weakId_append, weakId_append, weakId_append, hweak_termL, List.nil_append,
          hweak_pairB, weakId_cons_of_mem hhashW, weakId_nil, heH]
        have hrev : (w.map fun a => tagSym (isConsonant a)).reverse =
            (w.map isConsonant).reverse.map tagSym := by
          simp only [List.map_reverse, List.map_map, Function.comp_def]
        rw [hrev, hweak_tag]
      rw [hweak_y] at hmemF
      rcases hmemF with ⟨u, hu, heq⟩
      rcases mem_centerPalindromeLang_iff.mp hu with ⟨cs, rfl⟩
      have heq_t : ((w.map isConsonant).reverse.map Ternary.ofBool) ++ [.hash] ++
          (bs.map Ternary.ofBool) =
          cs.map Ternary.ofBool ++ [.hash] ++ (cs.map Ternary.ofBool).reverse := by
        apply List.map_injective_iff.mpr e.injective
        simpa [e, List.map_map, Function.comp_def] using heq.symm
      have hlen_l : ((w.map isConsonant).reverse.map Ternary.ofBool).length =
          (cs.map Ternary.ofBool).length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hg := congrArg (fun l => l[((w.map isConsonant).reverse.map Ternary.ofBool).length]?)
            heq_t
          rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.append_assoc, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hg
          simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hg
          have hmem : Ternary.hash ∈ cs.map Ternary.ofBool := hg ▸ List.getElem_mem hlt
          rcases List.mem_map.mp hmem with ⟨b, _, hb⟩; cases b <;> simp at hb
        · have hg := congrArg (fun l => l[(cs.map Ternary.ofBool).length]?) heq_t
          rw [List.append_assoc, List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt,
            List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self] at hg
          simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hg
          have hmem : Ternary.hash ∈ (w.map isConsonant).reverse.map Ternary.ofBool :=
            hg.symm ▸ List.getElem_mem hgt
          rcases List.mem_map.mp hmem with ⟨b, _, hb⟩; cases b <;> simp at hb
      have hleft : (w.map isConsonant).reverse.map Ternary.ofBool = cs.map Ternary.ofBool := by
        have := congrArg (List.take (cs.map Ternary.ofBool).length) heq_t
        rw [List.append_assoc, List.append_assoc, ← hlen_l, List.take_left, hlen_l,
          List.take_left] at this
        exact this
      have hright : bs.map Ternary.ofBool = (cs.map Ternary.ofBool).reverse := by
        have := heq_t
        rw [hleft, List.append_assoc, List.append_assoc] at this
        have := List.append_cancel_left this
        exact List.append_cancel_left this
      have hofBool_inj : Function.Injective Ternary.ofBool := by
        intro a b h; cases a <;> cases b <;> simp at h ⊢
      have hcs : cs = (w.map isConsonant).reverse :=
        (List.map_injective_iff.mpr hofBool_inj hleft).symm
      have hbs : bs = w.map isConsonant := by
        apply List.map_injective_iff.mpr hofBool_inj
        rw [hright, hcs, ← List.map_reverse, List.reverse_reverse]
      subst hbs
      refine ⟨w, hwne, ?_⟩
      have hrev : (w.map fun a => tagSym (isConsonant a)).reverse =
          (w.map isConsonant).reverse.map tagSym := by
        simp only [List.map_reverse, List.map_map, Function.comp_def]
      have htermL : ∀ u : List α, weakIdT (u.map termL) = u.map Sum.inl := by
        intro u; induction u with | nil => simp [termL] | cons a u ih => simp [termL, ih]
      simp only [weakIdT_append, htermL w, hrev, hweakT_tag, hweakT_pairB, List.append_nil,
        weakIdT_cons_terminal, weakIdT_nil]
      simp only [List.map_map, Function.comp_def]
  · rintro ⟨w, hwne, rfl⟩
    let bs := w.map isConsonant
    let y : List (Symbol (α ⊕ Ternary) Ex1NT) :=
      w.map termL ++ (w.map fun a => tagSym (isConsonant a)).reverse ++
        [.terminal (.inr .hash)] ++ (bs.map pairB).flatten
    have hrS : (⟨.S, [.nonterminal .A, .terminal (.inr .hash), .nonterminal .B]⟩ :
        ContextFreeRule (α ⊕ Ternary) Ex1NT) ∈ g.rules :=
      (mem_ex1Rules_iff isConsonant _).mpr (Or.inl rfl)
    have hS : g.Produces [.nonterminal .S]
        ([.nonterminal .A] ++ [.terminal (.inr .hash)] ++ [.nonterminal .B]) := by
      refine ⟨_, hrS, ?_⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts
        (⟨.S, [.nonterminal .A, .terminal (.inr .hash), .nonterminal .B]⟩ :
          ContextFreeRule (α ⊕ Ternary) Ex1NT) [] []
    have hbsne : bs ≠ [] := by simp [bs, hwne]
    have hgen : g.Generates y := by
      refine (Relation.ReflTransGen.single hS).trans ?_
      have h1 := ContextFreeGrammar.Derives.append (hA_der w hwne)
        (ContextFreeGrammar.Derives.refl [.terminal (.inr .hash)])
      have h2 := ContextFreeGrammar.Derives.append h1 (hB_der bs hbsne)
      simpa [y, List.append_assoc] using h2
    have hhashW : Symbol.terminal (N := Ex1NT) (Sum.inr Ternary.hash) ∈ ex1W α := ⟨.hash, rfl⟩
    have heH : (⟨Symbol.terminal (N := Ex1NT) (Sum.inr Ternary.hash), hhashW⟩ : ex1W α) =
        e .hash := Subtype.ext rfl
    have hrev : (w.map fun a => tagSym (isConsonant a)).reverse = bs.reverse.map tagSym := by
      simp only [bs, ← List.map_reverse, List.map_map, Function.comp_def]
    have hmemF : weakId (ex1W α) y ∈ ex1F α := by
      refine ⟨bs.reverse.map Ternary.ofBool ++ [.hash] ++ (bs.reverse.map Ternary.ofBool).reverse,
        mem_centerPalindromeLang_iff.mpr ⟨bs.reverse, rfl⟩, ?_⟩
      simp only [y, weakId_append, hweak_termL, List.nil_append, hrev, hweak_tag,
        weakId_cons_of_mem hhashW, weakId_nil, hweak_pairB, heH]
      simp [List.map_reverse, List.map_map, Function.comp_def, e]
    have hnw : weakIdNonW (ex1W α) y = [] := by
      rw [weakIdNonW_eq_nil_iff]
      intro N hN
      simp only [y, List.mem_append, List.mem_singleton] at hN
      rcases hN with ((hN | hN) | hN) | hN
      · rcases List.mem_map.mp hN with ⟨a, _, ha⟩; cases ha
      · rw [hrev] at hN
        rcases List.mem_map.mp hN with ⟨b, _, hb⟩
        rw [← hb]
        exact ⟨Ternary.ofBool b,
          by cases b <;> simp only [Ternary.ofBool_false, Ternary.ofBool_true] <;> rfl⟩
      · cases hN
      · rcases List.mem_flatten.mp hN with ⟨l, hl, hNl⟩
        rcases List.mem_map.mp hl with ⟨b, _, rfl⟩
        simp only [pairB, List.mem_cons, List.mem_nil_iff, or_false] at hNl
        rcases hNl with h | h
        · cases h
        · rw [h]
          exact ⟨Ternary.ofBool b,
            by cases b <;> simp only [Ternary.ofBool_false, Ternary.ofBool_true] <;> rfl⟩
    have hT : weakIdT y = w.map Sum.inl ++ [Sum.inr .hash] ++
        w.map fun a => Sum.inr (Ternary.ofBool (isConsonant a)) := by
      have htermL : ∀ u : List α, weakIdT (u.map termL) = u.map Sum.inl := by
        intro u; induction u with | nil => simp [termL] | cons a u ih => simp [termL, ih]
      simp only [y, weakIdT_append, htermL w, hrev, hweakT_tag, weakIdT_cons_terminal, weakIdT_nil,
        hweakT_pairB, List.append_nil]
      simp only [bs, List.map_map, Function.comp_def]
    exact ⟨y, hgen, hmemF, hnw, hT⟩

/-- Consonant indicator on the 26-letter English alphabet `Fin 26` (`a=0, e=4, i=8, o=14, u=20`). -/
def englishIsConsonant (c : Fin 26) : Bool :=
  !(c == 0 || c == 4 || c == 8 || c == 14 || c == 20)

/-- The word `the#110` over the English alphabet (`t=19, h=7, e=4`) belongs to `L(G, F)`
(`main.tex:97, 111`). -/
theorem english_the_110_mem :
    ([.inl 19, .inl 7, .inl 4, .inr .hash, .inr .one, .inr .one, .inr .zero] :
      List (Fin 26 ⊕ Ternary)) ∈
      finalizedLanguage (ex1Grammar englishIsConsonant) (ex1W (Fin 26)) (ex1F (Fin 26)) := by
  rw [finalizedLanguage_ex1Grammar_eq]
  exact ⟨[19, 7, 4], by decide, by simp [englishIsConsonant]⟩

/-- The word `the#100` does not belong to `L(G, F)` (`main.tex:97`). -/
theorem english_the_100_notMem :
    ([.inl 19, .inl 7, .inl 4, .inr .hash, .inr .one, .inr .zero, .inr .zero] :
      List (Fin 26 ⊕ Ternary)) ∉
      finalizedLanguage (ex1Grammar englishIsConsonant) (ex1W (Fin 26)) (ex1F (Fin 26)) := by
  rw [finalizedLanguage_ex1Grammar_eq]
  rintro ⟨w, _, h⟩
  have hw : w = [19, 7, 4] := by
    cases w with
    | nil => cases h
    | cons a w₁ =>
      cases w₁ with
      | nil => cases h
      | cons b w₂ =>
        cases w₂ with
        | nil => cases h
        | cons c w₃ =>
          cases w₃ with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
              List.cons.injEq, Sum.inl.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, _⟩; rfl
          | cons d w₄ =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
            rcases h with ⟨_, _, _, h4, _⟩; cases h4
  subst hw
  simp [englishIsConsonant] at h

/-- The word `the#1100` (from sentential form $\delta$ in `main.tex:114-116`) does not belong to
`L(G, F)`. -/
theorem english_the_1100_notMem :
    ([.inl 19, .inl 7, .inl 4, .inr .hash, .inr .one, .inr .one, .inr .zero, .inr .zero] :
      List (Fin 26 ⊕ Ternary)) ∉
      finalizedLanguage (ex1Grammar englishIsConsonant) (ex1W (Fin 26)) (ex1F (Fin 26)) := by
  rw [finalizedLanguage_ex1Grammar_eq]
  rintro ⟨w, _, h⟩
  have hlen := congrArg List.length h
  simp only [List.length_cons, List.length_nil, List.length_append, List.length_map] at hlen
  omega

end Example1

/-! ### Unconditional non-degenerate joint non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate witness for **Lemma 1 (`lm:context-free`)** and
**Theorem 2 (`theorem:regular`)**: the non-regular context-free language `centerPalindromeLang`
belongs to both $\mathbf{CF_{REG}}$ and $\mathbf{CF}$, with explicit positive and negative words. -/
theorem witness_theorem_cfReg_eq_cf :
    centerPalindromeLang ∈ {L : Language Ternary | IsCFReg L} ∧
    centerPalindromeLang ∈ {L : Language Ternary | L.IsContextFree} ∧
    ¬ centerPalindromeLang.IsRegular ∧
    ([.zero, .hash, .zero] : List Ternary) ∈ centerPalindromeLang ∧
    ([.zero, .hash, .one] : List Ternary) ∉ centerPalindromeLang := by
  have hcf : centerPalindromeLang.IsContextFree :=
    ⟨centerPalindromeGrammar, language_centerPalindromeGrammar⟩
  have hreg : ¬ centerPalindromeLang.IsRegular :=
    not_isRegular_of_isPalindromial isPalindromial_centerPalindromeLang
  refine ⟨?_, hcf, hreg, mem_centerPalindromeLang_iff.mpr ⟨[false], by simp⟩, ?_⟩
  · exact (theorem_cfReg_eq_cf Ternary).symm ▸ hcf
  · rw [mem_centerPalindromeLang_iff]
    rintro ⟨w, hw⟩
    cases w with
    | nil => cases hw
    | cons b w =>
      cases w with
      | nil => cases b <;> simp at hw
      | cons _ _ =>
        have := congrArg List.length hw
        simp at this
        omega

/-- The non-palindromial binary language `evenPalindromeLang` is recursively enumerable. -/
theorem isRecursivelyEnumerable_evenPalindromeLang :
    IsRecursivelyEnumerable evenPalindromeLang := by
  let gAll : ContextFreeGrammar Bool :=
    { NT := Unit
      initial := ()
      rules :=
        { ⟨(), [.terminal false, .nonterminal ()]⟩,
          ⟨(), [.terminal true, .nonterminal ()]⟩,
          ⟨(), []⟩ } }
  let ι : Bool ↪ Symbol Bool Unit := ⟨Symbol.terminal, fun _ _ h => by cases h; rfl⟩
  have hder_all : ∀ w : List Bool, gAll.Generates (w.map Symbol.terminal) := by
    intro w
    have hpre : ∀ u : List Bool, gAll.Derives [.nonterminal ()]
        (u.map Symbol.terminal ++ [.nonterminal ()]) := by
      intro u
      induction u using List.reverseRecOn with
      | nil => simpa using ContextFreeGrammar.Derives.refl _
      | append_singleton u b ih =>
        have hr :
            (⟨(), [.terminal b, .nonterminal ()]⟩ : ContextFreeRule Bool Unit) ∈ gAll.rules := by
          cases b <;> simp [gAll]
        refine ih.trans_produces ⟨_, hr, ?_⟩
        simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts
          ⟨(), [.terminal b, .nonterminal ()]⟩ (u.map Symbol.terminal) []
    have hr0 : (⟨(), []⟩ : ContextFreeRule Bool Unit) ∈ gAll.rules := by simp [gAll]
    refine (hpre w).trans_produces ⟨_, hr0, ?_⟩
    simpa using ContextFreeRule.rewrites_of_exists_parts
      (⟨(), []⟩ : ContextFreeRule Bool Unit) (w.map Symbol.terminal) []
  have hEq : finalizedLanguage gAll (Set.range ι)
      (Language.map (Equiv.ofInjective ι ι.injective) evenPalindromeLang) = evenPalindromeLang := by
    let e := Equiv.ofInjective ι ι.injective
    have hweak_term : ∀ w : List Bool, weakId (Set.range ι) (w.map Symbol.terminal) = w.map e := by
      intro w
      induction w with
      | nil => simp
      | cons b w ih =>
        have hmem : Symbol.terminal (N := Unit) b ∈ Set.range ι := ⟨b, rfl⟩
        rw [List.map_cons, weakId_cons_of_mem hmem, ih, List.map_cons]
        rfl
    ext w
    rw [mem_finalizedLanguage_iff]
    constructor
    · rintro ⟨y, hgen, hmemF, hnw, rfl⟩
      have hy_term : y = (weakIdT y).map Symbol.terminal := by
        have hnw' := (weakIdNonW_eq_nil_iff (W := Set.range ι)).mp hnw
        clear hgen hmemF hnw
        induction y with
        | nil => simp
        | cons s y ih =>
          cases s with
          | terminal t =>
            simp only [weakIdT_cons_terminal, List.map_cons]
            congr 1
            exact ih (fun A hA => hnw' A (List.mem_cons_of_mem _ hA))
          | nonterminal A =>
            rcases hnw' A (by simp) with ⟨b, hb⟩
            cases hb
      rw [hy_term, hweak_term] at hmemF
      rcases hmemF with ⟨v, hv, heq⟩
      have hvw : v = weakIdT y := List.map_injective_iff.mpr e.injective heq
      exact hvw ▸ hv
    · intro hw
      refine ⟨w.map Symbol.terminal, hder_all w, ?_, ?_, weakIdT_map_terminal w⟩
      · exact ⟨w, hw, (hweak_term w).symm⟩
      · rw [weakIdNonW_eq_nil_iff]
        intro A hA
        rcases List.mem_map.mp hA with ⟨_, _, h⟩; cases h
  rw [← hEq]
  exact isRecursivelyEnumerable_finalizedLanguage_evenPalindrome gAll ι

/-- Unconditional non-degenerate joint non-vacuity witness for **Lemma 1 (`lemma:1`)**,
**Lemma 2 (`Lemma:2`)**, **Lemma 3 (`lemma:3`)**, **Theorem 9 (`theorem:RE`)**,
**Corollary 10 (`corollary:re`)**, and **Corollary 11**: all six headline results are jointly
inhabited by the non-empty, co-non-empty, non-palindromial language `evenPalindromeLang`. -/
theorem witness_main_re_theorems :
    ([false, true, true, false] : List Bool) ∈ evenPalindromeLang ∧
    ([false, true] : List Bool) ∉ evenPalindromeLang ∧
    ¬ IsPalindromial evenPalindromeLang ∧
    (∃ Q : LeftExtendedQueueGrammar Bool,
      Q.IsLemma2NormalForm ∧ Q.language = evenPalindromeLang) ∧
    (∃ (g : ContextFreeGrammar Bool) (ι : Ternary ↪ Symbol Bool g.NT),
      IsPropagating g ∧
      evenPalindromeLang = finalizedLanguage g (Set.range ι)
        (Language.map (Equiv.ofInjective ι ι.injective) centerPalindromeLang)) ∧
    evenPalindromeLang ∈ {L : Language Bool | IsCFPal L} ∧
    (∃ (g : ContextFreeGrammar Bool) (ι : Bool ↪ Symbol Bool g.NT),
      IsPropagating g ∧
      evenPalindromeLang = finalizedLanguage g (Set.range ι)
        (Language.map (Equiv.ofInjective ι ι.injective) evenPalindromeLang)) := by
  have hRE := isRecursivelyEnumerable_evenPalindromeLang
  obtain ⟨Q₁, hQ₁⟩ := lemma1_re_exists_leftExtendedQueueGrammar hRE
  obtain ⟨Q₂, hQ₂, hnf⟩ := lemma2_leftExtendedQueueGrammar_normalForm Q₁
  refine ⟨mem_evenPalindromeLang_iff.mpr ⟨[false, true], rfl⟩, ?_,
    not_isPalindromial_evenPalindromeLang,
    ⟨Q₂, hnf, hQ₂.trans hQ₁⟩,
    (theorem_re_iff_propagating_centerPalindrome evenPalindromeLang).mp hRE,
    (isRecursivelyEnumerable_iff_isCFPal evenPalindromeLang).mp hRE,
    (corollary_re_iff_propagating_evenPalindrome evenPalindromeLang).mp hRE⟩
  rw [mem_evenPalindromeLang_iff]
  rintro ⟨w, hw⟩
  cases w with
  | nil => cases hw
  | cons b w =>
    cases w with
    | nil => cases b <;> cases hw
    | cons _ _ =>
      have := congrArg List.length hw
      simp at this

end NonVacuityWitnesses

end Papers.arxiv_2309_08719
