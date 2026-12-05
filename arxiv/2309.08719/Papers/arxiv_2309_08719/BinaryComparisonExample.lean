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

import CslibFrontier.Foundations.Computability.ContextFreeGrammar

/-!
# Final Sentential Forms — Example 2 (Binary Integer Comparison)

This module formalizes Example 2 of Kožár, Křivka, and Meduna,
*"Final Sentential Forms"* (`arXiv:2309.08719`, Section 2, `main.tex:155-181`).

## Main definitions

* `Papers.arxiv_2309_08719.binVal`: standard big-endian binary value $i(x)$ on bit strings.
* `Papers.arxiv_2309_08719.ex2Lang`, `ex2Grammar`, `ex2W`, `ex2F`: the language
  $L = \{u\#v \mid u, v \in \{0, 1\}^+,\, i(u) > i(v),\, |u| = |v|\}$ and its finalizing CFG
  and palindromial final language.

## Main results

* `Papers.arxiv_2309_08719.isPalindromial_ex2F`: $F \in \mathbf{PAL}$.
* `Papers.arxiv_2309_08719.finalizedLanguage_ex2Grammar_eq`: $L(G, F) = L$.
* `Papers.arxiv_2309_08719.ex2_1010_1001_mem` and `ex2_1001_1010_notMem`: positive and negative
  concrete witnesses (`1010#1001` vs `1001#1010`).
-/

public section

namespace Papers.arxiv_2309_08719

open Language

/-! ### Example 2 (`main.tex:155-181`): Equal-length binary integer comparison -/

section Example2

/-- Standard big-endian binary value $i(x)$ of a bit string $x \in \{0, 1\}^*$ (`main.tex:156`). -/
def binVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + binVal bs

theorem binVal_011 : binVal [false, true, true] = 3 := by rfl

private theorem binVal_lt_pow (bs : List Bool) : binVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [binVal]
  | cons b bs ih =>
    simp only [binVal, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Equal-length binary integer comparison is characterized by first-bit divergence (`1` vs `0`). -/
theorem binVal_gt_iff_exists_div {u v : List Bool} (hlen : u.length = v.length) :
    binVal u > binVal v ↔
      ∃ p u' v' : List Bool,
        u = p ++ [true] ++ u' ∧ v = p ++ [false] ++ v' ∧ u'.length = v'.length := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      simp only [binVal, gt_iff_lt, lt_self_iff_false, false_iff, not_exists]
      intro p u' v' h
      have := congrArg List.length h.1
      simp at this
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      constructor
      · intro hgt
        cases a <;> cases b
        · simp only [binVal, Bool.false_eq_true, ↓reduceIte, zero_add] at hgt
          obtain ⟨p, u', v', rfl, rfl, h'⟩ := (ih hlen).mp hgt
          exact ⟨false :: p, u', v', rfl, rfl, h'⟩
        · exfalso
          simp only [binVal, Bool.false_eq_true, ↓reduceIte, zero_add] at hgt
          have hu := binVal_lt_pow u
          rw [hlen] at hu
          omega
        · exact ⟨[], u, v, rfl, rfl, hlen⟩
        · simp only [binVal, ↓reduceIte, hlen, gt_iff_lt, Nat.add_lt_add_iff_left] at hgt
          obtain ⟨p, u', v', rfl, rfl, h'⟩ := (ih hlen).mp hgt
          exact ⟨true :: p, u', v', rfl, rfl, h'⟩
      · rintro ⟨p, u', v', hu, hv, h'⟩
        cases p with
        | nil =>
          simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hu hv
          rcases hu with ⟨rfl, rfl⟩
          rcases hv with ⟨rfl, rfl⟩
          simp only [binVal, ↓reduceIte, Bool.false_eq_true, zero_add, h']
          have hv' := binVal_lt_pow v
          omega
        | cons c p =>
          simp only [List.cons_append, List.cons.injEq] at hu hv
          rcases hu with ⟨rfl, rfl⟩
          rcases hv with ⟨rfl, rfl⟩
          have hrec := (ih hlen).mpr ⟨p, u', v', rfl, rfl, h'⟩
          cases b <;> simp only [binVal, ↓reduceIte, Bool.false_eq_true, zero_add, hlen] <;> omega

/-- The language $L = \{u\#v \mid u, v \in \{0, 1\}^+,\, i(u) > i(v),\, |u| = |v|\}$ of Example 2
(`main.tex:158`). -/
def ex2Lang : Language Ternary :=
  {z | ∃ u v : List Bool, u ≠ [] ∧ v ≠ [] ∧ u.length = v.length ∧ binVal u > binVal v ∧
    z = u.map Ternary.ofBool ++ [.hash] ++ v.map Ternary.ofBool}

/-- Nonterminals $\{S, X, \overline{X}, Y, \overline{Y}, A, B, C, D\}$ of Example 2
(`main.tex:161`). -/
inductive Ex2NT : Type
  | S | X | Xbar | Y | Ybar | A | B | C | D
  deriving DecidableEq

/-- Rules of the Example 2 CFG (`main.tex:164-170`). -/
def ex2Rules : Finset (ContextFreeRule Ternary Ex2NT) :=
  { ⟨.S, [.nonterminal .X, .terminal .hash, .nonterminal .Xbar]⟩,
    ⟨.X, [.terminal .one, .nonterminal .A, .nonterminal .X]⟩,
    ⟨.X, [.terminal .zero, .nonterminal .B, .nonterminal .X]⟩,
    ⟨.X, [.terminal .one, .nonterminal .C, .nonterminal .Y]⟩,
    ⟨.X, [.terminal .one, .nonterminal .C]⟩,
    ⟨.Xbar, [.terminal .one, .nonterminal .Xbar, .nonterminal .A]⟩,
    ⟨.Xbar, [.terminal .zero, .nonterminal .Xbar, .nonterminal .B]⟩,
    ⟨.Xbar, [.terminal .zero, .nonterminal .Ybar, .nonterminal .C]⟩,
    ⟨.Xbar, [.terminal .zero, .nonterminal .C]⟩,
    ⟨.Y, [.terminal .zero, .nonterminal .D, .nonterminal .Y]⟩,
    ⟨.Y, [.terminal .one, .nonterminal .D, .nonterminal .Y]⟩,
    ⟨.Y, [.terminal .zero, .nonterminal .D]⟩,
    ⟨.Y, [.terminal .one, .nonterminal .D]⟩,
    ⟨.Ybar, [.terminal .zero, .nonterminal .Ybar, .nonterminal .D]⟩,
    ⟨.Ybar, [.terminal .one, .nonterminal .Ybar, .nonterminal .D]⟩,
    ⟨.Ybar, [.terminal .zero, .nonterminal .D]⟩,
    ⟨.Ybar, [.terminal .one, .nonterminal .D]⟩ }

/-- The context-free grammar $G$ of Example 2 (`main.tex:161-171`). -/
abbrev ex2Grammar : ContextFreeGrammar Ternary := ⟨Ex2NT, .S, ex2Rules⟩

/-- The subalphabet $W = \{A, B, C, D, \#\}$ of Example 2 (`main.tex:172`). -/
abbrev ex2W : Set (Symbol Ternary Ex2NT) :=
  {.nonterminal .A, .nonterminal .B, .nonterminal .C, .nonterminal .D, .terminal .hash}

/-- The palindromial final language $F = L(H) = \{w\#w^R \mid w \in \{A, B, C, D\}^*\}$ of
Example 2 (`main.tex:172`). -/
def ex2F : Language ex2W :=
  palLangOf
    ⟨.terminal .hash, by simp [ex2W]⟩
    { ⟨.nonterminal .A, by simp [ex2W]⟩,
      ⟨.nonterminal .B, by simp [ex2W]⟩,
      ⟨.nonterminal .C, by simp [ex2W]⟩,
      ⟨.nonterminal .D, by simp [ex2W]⟩ }

theorem isPalindromial_ex2F : IsPalindromial ex2F :=
  isPalindromial_iff.mpr ⟨_, _, by simp, by simp [Subtype.ext_iff], rfl⟩

theorem isPropagating_ex2Grammar : IsPropagating ex2Grammar := by
  rw [isPropagating_iff]
  intro r hr
  simp only [ex2Grammar, ex2Rules, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private def ex2AB : Bool → Ex2NT
  | true => .A
  | false => .B

/-- Exact characterization $L(G, F) = L$ for Example 2 (`main.tex:180`). -/
theorem finalizedLanguage_ex2Grammar_eq :
    finalizedLanguage ex2Grammar ex2W ex2F = ex2Lang := by
  let g := ex2Grammar
  let pAB : Bool → List (Symbol Ternary Ex2NT) :=
    fun b => [.terminal (.ofBool b), .nonterminal (ex2AB b)]
  let pD : Bool → List (Symbol Ternary Ex2NT) :=
    fun b => [.terminal (.ofBool b), .nonterminal .D]
  have hActive : ∀ r ∈ g.rules,
      r.input = .S ∨ r.input = .X ∨ r.input = .Xbar ∨ r.input = .Y ∨ r.input = .Ybar := by
    intro r hr
    simp only [g, ex2Grammar, ex2Rules, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hPassive : ∀ (s : Symbol Ternary Ex2NT),
      (∃ t, s = .terminal t) ∨ s = .nonterminal .A ∨ s = .nonterminal .B ∨
        s = .nonterminal .C ∨ s = .nonterminal .D →
      ∀ r ∈ g.rules, s ≠ .nonterminal r.input := by
    intro s hs r hr heq
    have ha := hActive r hr
    rcases hs with ⟨t, rfl⟩ | rfl | rfl | rfl | rfl
    · cases heq
    · simp only [Symbol.nonterminal.injEq] at heq; rw [← heq] at ha; simp at ha
    · simp only [Symbol.nonterminal.injEq] at heq; rw [← heq] at ha; simp at ha
    · simp only [Symbol.nonterminal.injEq] at heq; rw [← heq] at ha; simp at ha
    · simp only [Symbol.nonterminal.injEq] at heq; rw [← heq] at ha; simp at ha
  have hPassList : ∀ (xs : List (Symbol Ternary Ex2NT)),
      (∀ s ∈ xs, (∃ t, s = .terminal t) ∨ s = .nonterminal .A ∨ s = .nonterminal .B ∨
        s = .nonterminal .C ∨ s = .nonterminal .D) →
      ∀ (r : ContextFreeRule Ternary Ex2NT), r ∈ g.rules →
      ∀ p q, xs = p ++ [.nonterminal r.input] ++ q → False := by
    intro xs hxs r hr p q heq
    exact hPassive (.nonterminal r.input) (hxs _ (by rw [heq]; simp)) r hr rfl
  have hPass_pAB : ∀ (p : List Bool) (s : Symbol Ternary Ex2NT),
      s ∈ (p.map pAB).flatten →
      (∃ t, s = .terminal t) ∨ s = .nonterminal .A ∨ s = .nonterminal .B ∨
        s = .nonterminal .C ∨ s = .nonterminal .D := by
    intro p s hs
    rcases List.mem_flatten.mp hs with ⟨l, hl, hsl⟩
    rcases List.mem_map.mp hl with ⟨b, _, rfl⟩
    simp only [pAB, List.mem_cons, List.mem_nil_iff, or_false] at hsl
    rcases hsl with h | h
    · rw [h]; exact Or.inl ⟨_, rfl⟩
    · rw [h]; cases b <;> simp [ex2AB]
  have hPass_pD : ∀ (u : List Bool) (s : Symbol Ternary Ex2NT),
      s ∈ (u.map pD).flatten →
      (∃ t, s = .terminal t) ∨ s = .nonterminal .A ∨ s = .nonterminal .B ∨
        s = .nonterminal .C ∨ s = .nonterminal .D := by
    intro u s hs
    rcases List.mem_flatten.mp hs with ⟨l, hl, hsl⟩
    rcases List.mem_map.mp hl with ⟨b, _, rfl⟩
    simp only [pD, List.mem_cons, List.mem_nil_iff, or_false] at hsl
    rcases hsl with h | h
    · rw [h]; exact Or.inl ⟨_, rfl⟩
    · rw [h]; simp
  have hPass_abRev : ∀ (q : List Bool) (s : Symbol Ternary Ex2NT),
      s ∈ (q.map fun b => Symbol.nonterminal (T := Ternary) (ex2AB b)).reverse →
      (∃ t, s = .terminal t) ∨ s = .nonterminal .A ∨ s = .nonterminal .B ∨
        s = .nonterminal .C ∨ s = .nonterminal .D := by
    intro q s hs
    rw [List.mem_reverse] at hs
    rcases List.mem_map.mp hs with ⟨b, _, rfl⟩
    cases b <;> simp [ex2AB]
  have hSplitUnique : ∀ (pre suf : List (Symbol Ternary Ex2NT)) (N : Ex2NT)
      (r : ContextFreeRule Ternary Ex2NT) (p q : List (Symbol Ternary Ex2NT)),
      r ∈ g.rules →
      (∀ s ∈ pre, (∃ t, s = .terminal t) ∨ s = .nonterminal .A ∨ s = .nonterminal .B ∨
        s = .nonterminal .C ∨ s = .nonterminal .D) →
      (∀ s ∈ suf, (∃ t, s = .terminal t) ∨ s = .nonterminal .A ∨ s = .nonterminal .B ∨
        s = .nonterminal .C ∨ s = .nonterminal .D) →
      p ++ [.nonterminal r.input] ++ q = pre ++ [.nonterminal N] ++ suf →
      p = pre ∧ r.input = N ∧ q = suf := by
    intro pre suf N r p q hr hpre hsuf heq
    have hlen_p : p.length = pre.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hg := congrArg (fun l => l[p.length]?) heq
        rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.append_assoc, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hg
        simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hg
        exact hPassive _ (hpre _ (hg ▸ List.getElem_mem hlt)) r hr rfl
      · have hlt2 : p.length < (p ++ [Symbol.nonterminal r.input] ++ q).length := by simp
        rw [heq] at hlt2
        have hidx : p.length - (pre.length + 1) < suf.length := by
          simp only [List.length_append, List.length_singleton] at hlt2; omega
        have hpre1 : (pre ++ [Symbol.nonterminal N]).length ≤ p.length := by
          simp only [List.length_append, List.length_singleton]; omega
        have h1 : (p ++ [Symbol.nonterminal r.input] ++ q)[p.length]? =
            some (Symbol.nonterminal r.input) := by
          rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
          rfl
        have h2 : (pre ++ [Symbol.nonterminal N] ++ suf)[p.length]? =
            some (suf[p.length - (pre.length + 1)]'hidx) := by
          rw [List.getElem?_append_right hpre1, List.length_append, List.length_singleton,
            List.getElem?_eq_getElem hidx]
        have hg := congrArg (fun l => l[p.length]?) heq
        rw [h1, h2, Option.some.injEq] at hg
        exact hPassive _ (hsuf _ (hg ▸ List.getElem_mem hidx)) r hr rfl
    have hp : p = pre := by
      have := congrArg (List.take p.length) heq
      rw [List.append_assoc, List.take_left, List.append_assoc, hlen_p, List.take_left] at this
      exact this
    have htail : [.nonterminal r.input] ++ q = [.nonterminal N] ++ suf := by
      rw [hp, List.append_assoc, List.append_assoc] at heq
      exact List.append_cancel_left heq
    simp only [List.singleton_append, List.cons.injEq, Symbol.nonterminal.injEq] at htail
    exact ⟨hp, htail.1, htail.2⟩
  -- Invariant for derivations from `X`.
  have hX_inv : ∀ α : List (Symbol Ternary Ex2NT),
      g.Derives [.nonterminal .X] α →
        (∃ p : List Bool, α = (p.map pAB).flatten ++ [.nonterminal .X]) ∨
        (∃ p u' : List Bool, α = (p.map pAB).flatten ++ [.terminal .one, .nonterminal .C] ++
            (u'.map pD).flatten ++ [.nonterminal .Y]) ∨
        (∃ p u' : List Bool, α = (p.map pAB).flatten ++ [.terminal .one, .nonterminal .C] ++
            (u'.map pD).flatten) := by
    intro α hder
    induction hder with
    | refl => exact Or.inl ⟨[], by simp⟩
    | @tail β γ _ hprod ih =>
      rcases hprod with ⟨r, hr, hrw⟩
      obtain ⟨l, k, hβ, rfl⟩ := hrw.exists_parts
      rcases ih with ⟨p, hp⟩ | ⟨p, u', hp⟩ | ⟨p, u', hp⟩
      · obtain ⟨rfl, hin, rfl⟩ := hSplitUnique (p.map pAB).flatten [] .X r l k hr
          (hPass_pAB p) (by simp) (by simpa using hβ.symm.trans hp)
        simp only [g, ex2Grammar, ex2Rules, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hin
        · exact Or.inl ⟨p ++ [true], by simp [pAB, ex2AB, List.append_assoc]⟩
        · exact Or.inl ⟨p ++ [false], by simp [pAB, ex2AB, List.append_assoc]⟩
        · exact Or.inr (Or.inl ⟨p, [], by simp [List.append_assoc]⟩)
        · exact Or.inr (Or.inr ⟨p, [], by simp⟩)
      · have hpre : ∀ s ∈ (p.map pAB).flatten ++ [.terminal .one, .nonterminal .C] ++
            (u'.map pD).flatten,
            (∃ t, s = .terminal t) ∨ s = .nonterminal .A ∨ s = .nonterminal .B ∨
              s = .nonterminal .C ∨ s = .nonterminal .D := by
          intro s hs
          simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hs
          rcases hs with (hs | (rfl | rfl)) | hs
          · exact hPass_pAB p s hs
          · exact Or.inl ⟨_, rfl⟩
          · simp
          · exact hPass_pD u' s hs
        obtain ⟨rfl, hin, rfl⟩ := hSplitUnique _ [] .Y r l k hr hpre (by simp)
          (by simpa [List.append_assoc] using hβ.symm.trans hp)
        simp only [g, ex2Grammar, ex2Rules, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hin
        · exact Or.inr (Or.inl ⟨p, u' ++ [false], by simp [pD, List.append_assoc]⟩)
        · exact Or.inr (Or.inl ⟨p, u' ++ [true], by simp [pD, List.append_assoc]⟩)
        · exact Or.inr (Or.inr ⟨p, u' ++ [false], by simp [pD, List.append_assoc]⟩)
        · exact Or.inr (Or.inr ⟨p, u' ++ [true], by simp [pD, List.append_assoc]⟩)
      · exfalso
        have hpre : ∀ s ∈ (p.map pAB).flatten ++ [.terminal .one, .nonterminal .C] ++
            (u'.map pD).flatten,
            (∃ t, s = .terminal t) ∨ s = .nonterminal .A ∨ s = .nonterminal .B ∨
              s = .nonterminal .C ∨ s = .nonterminal .D := by
          intro s hs
          simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hs
          rcases hs with (hs | (rfl | rfl)) | hs
          · exact hPass_pAB p s hs
          · exact Or.inl ⟨_, rfl⟩
          · simp
          · exact hPass_pD u' s hs
        exact hPassList _ hpre r hr l k (hp.symm.trans hβ)
  -- Invariant for derivations from `Xbar`.
  let tOf : Bool → Symbol Ternary Ex2NT := fun b => .terminal (.ofBool b)
  let abNT : Bool → Symbol Ternary Ex2NT := fun b => .nonterminal (ex2AB b)
  have hXbar_inv : ∀ β : List (Symbol Ternary Ex2NT),
      g.Derives [.nonterminal .Xbar] β →
        (∃ q : List Bool, β = q.map tOf ++ [.nonterminal .Xbar] ++ (q.map abNT).reverse) ∨
        (∃ q v' : List Bool, β = (q.map tOf ++ [.terminal .zero] ++ v'.map tOf) ++
            [.nonterminal .Ybar] ++
            (List.replicate v'.length (.nonterminal .D) ++ [.nonterminal .C] ++
              (q.map abNT).reverse)) ∨
        (∃ q v' : List Bool, β = (q.map tOf ++ [.terminal .zero] ++ v'.map tOf) ++
            (List.replicate v'.length (.nonterminal .D) ++ [.nonterminal .C] ++
              (q.map abNT).reverse)) := by
    intro β hder
    induction hder with
    | refl => exact Or.inl ⟨[], by simp⟩
    | @tail δ γ _ hprod ih =>
      rcases hprod with ⟨r, hr, hrw⟩
      obtain ⟨l, k, hδ, rfl⟩ := hrw.exists_parts
      rcases ih with ⟨q, hq⟩ | ⟨q, v', hq⟩ | ⟨q, v', hq⟩
      · have hpre : ∀ s ∈ q.map tOf,
            (∃ t, s = .terminal t) ∨ s = .nonterminal .A ∨ s = .nonterminal .B ∨
              s = .nonterminal .C ∨ s = .nonterminal .D := by
          intro s hs; rcases List.mem_map.mp hs with ⟨b, _, rfl⟩; exact Or.inl ⟨_, rfl⟩
        obtain ⟨rfl, hin, rfl⟩ := hSplitUnique _ _ .Xbar r l k hr hpre (hPass_abRev q)
          (hδ.symm.trans hq)
        simp only [g, ex2Grammar, ex2Rules, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hin
        · exact Or.inl ⟨q ++ [true],
            by simp [tOf, abNT, ex2AB, List.reverse_append, List.append_assoc]⟩
        · exact Or.inl ⟨q ++ [false],
            by simp [tOf, abNT, ex2AB, List.reverse_append, List.append_assoc]⟩
        · exact Or.inr (Or.inl ⟨q, [], by simp [abNT, List.append_assoc]⟩)
        · exact Or.inr (Or.inr ⟨q, [], by simp [abNT, List.append_assoc]⟩)
      · have hpre : ∀ s ∈ q.map tOf ++ [.terminal .zero] ++ v'.map tOf,
            (∃ t, s = .terminal t) ∨ s = .nonterminal .A ∨ s = .nonterminal .B ∨
              s = .nonterminal .C ∨ s = .nonterminal .D := by
          intro s hs
          simp only [List.mem_append, List.mem_singleton] at hs
          rcases hs with (hs | rfl) | hs
          · rcases List.mem_map.mp hs with ⟨b, _, rfl⟩; exact Or.inl ⟨_, rfl⟩
          · exact Or.inl ⟨_, rfl⟩
          · rcases List.mem_map.mp hs with ⟨b, _, rfl⟩; exact Or.inl ⟨_, rfl⟩
        have hsuf : ∀ s ∈ List.replicate v'.length (.nonterminal .D) ++ [.nonterminal .C] ++
            (q.map abNT).reverse,
            (∃ t, s = .terminal t) ∨ s = .nonterminal .A ∨ s = .nonterminal .B ∨
              s = .nonterminal .C ∨ s = .nonterminal .D := by
          intro s hs
          simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hs
          rcases hs with (⟨_, rfl⟩ | rfl) | hs
          · simp
          · simp
          · exact hPass_abRev q s hs
        obtain ⟨rfl, hin, rfl⟩ := hSplitUnique _ _ .Ybar r l k hr hpre hsuf (hδ.symm.trans hq)
        simp only [g, ex2Grammar, ex2Rules, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hin
        · exact Or.inr (Or.inl ⟨q, v' ++ [false],
            by simp [tOf, List.replicate_succ, List.append_assoc]⟩)
        · exact Or.inr (Or.inl ⟨q, v' ++ [true],
            by simp [tOf, List.replicate_succ, List.append_assoc]⟩)
        · exact Or.inr (Or.inr ⟨q, v' ++ [false],
            by simp [tOf, List.replicate_succ, List.append_assoc]⟩)
        · exact Or.inr (Or.inr ⟨q, v' ++ [true],
            by simp [tOf, List.replicate_succ, List.append_assoc]⟩)
      · exfalso
        have hall : ∀ s ∈ (q.map tOf ++ [.terminal .zero] ++ v'.map tOf) ++
            (List.replicate v'.length (.nonterminal .D) ++ [.nonterminal .C] ++
              (q.map abNT).reverse),
            (∃ t, s = .terminal t) ∨ s = .nonterminal .A ∨ s = .nonterminal .B ∨
              s = .nonterminal .C ∨ s = .nonterminal .D := by
          intro s hs
          simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hs
          rcases hs with ((hs | rfl) | hs) | ((⟨_, rfl⟩ | rfl) | hs)
          · rcases List.mem_map.mp hs with ⟨b, _, rfl⟩; exact Or.inl ⟨_, rfl⟩
          · exact Or.inl ⟨_, rfl⟩
          · rcases List.mem_map.mp hs with ⟨b, _, rfl⟩; exact Or.inl ⟨_, rfl⟩
          · simp
          · simp
          · exact hPass_abRev q s hs
        exact hPassList _ hall r hr l k (hq.symm.trans hδ)
  -- Forward derivations from `X` and `Xbar`.
  have hX_der : ∀ p u' : List Bool,
      g.Derives [.nonterminal .X]
        ((p.map pAB).flatten ++ [.terminal .one, .nonterminal .C] ++ (u'.map pD).flatten) := by
    intro p u'
    have hpre : ∀ w : List Bool,
        g.Derives [.nonterminal .X] ((w.map pAB).flatten ++ [.nonterminal .X]) := by
      intro w
      induction w using List.reverseRecOn with
      | nil => simpa using ContextFreeGrammar.Derives.refl _
      | append_singleton w b ih =>
        have hr : (⟨.X, [.terminal (.ofBool b), .nonterminal (ex2AB b), .nonterminal .X]⟩ :
            ContextFreeRule Ternary Ex2NT) ∈ g.rules := by
          cases b <;> simp [g, ex2Grammar, ex2Rules, ex2AB]
        refine ih.trans_produces ⟨_, hr, ?_⟩
        simpa [pAB, List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts
          ⟨.X, [.terminal (.ofBool b), .nonterminal (ex2AB b), .nonterminal .X]⟩
          (w.map pAB).flatten []
    cases u' with
    | nil =>
      have hr : (⟨.X, [.terminal .one, .nonterminal .C]⟩ :
          ContextFreeRule Ternary Ex2NT) ∈ g.rules := by simp [g, ex2Grammar, ex2Rules]
      refine (hpre p).trans_produces ⟨_, hr, ?_⟩
      simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts
        ⟨.X, [.terminal .one, .nonterminal .C]⟩ (p.map pAB).flatten []
    | cons d u'' =>
      have hrY : (⟨.X, [.terminal .one, .nonterminal .C, .nonterminal .Y]⟩ :
          ContextFreeRule Ternary Ex2NT) ∈ g.rules := by simp [g, ex2Grammar, ex2Rules]
      have h1 : g.Derives [.nonterminal .X]
          ((p.map pAB).flatten ++ [.terminal .one, .nonterminal .C] ++ [.nonterminal .Y]) :=
        (hpre p).trans_produces ⟨_, hrY, by
          simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts
            ⟨.X, [.terminal .one, .nonterminal .C, .nonterminal .Y]⟩ (p.map pAB).flatten []⟩
      have hY_pre : ∀ w : List Bool,
          g.Derives [.nonterminal .Y] ((w.map pD).flatten ++ [.nonterminal .Y]) := by
        intro w
        induction w using List.reverseRecOn with
        | nil => simpa using ContextFreeGrammar.Derives.refl _
        | append_singleton w b ih =>
          have hr : (⟨.Y, [.terminal (.ofBool b), .nonterminal .D, .nonterminal .Y]⟩ :
              ContextFreeRule Ternary Ex2NT) ∈ g.rules := by
            cases b <;> simp [g, ex2Grammar, ex2Rules]
          refine ih.trans_produces ⟨_, hr, ?_⟩
          simpa [pD, List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts
            ⟨.Y, [.terminal (.ofBool b), .nonterminal .D, .nonterminal .Y]⟩ (w.map pD).flatten []
      obtain ⟨w, b, hwb⟩ : ∃ w b, d :: u'' = w ++ [b] :=
        ⟨(d :: u'').dropLast, (d :: u'').getLast (List.cons_ne_nil d u''),
          (List.dropLast_append_getLast (List.cons_ne_nil d u'')).symm⟩
      have hrStop : (⟨.Y, [.terminal (.ofBool b), .nonterminal .D]⟩ :
          ContextFreeRule Ternary Ex2NT) ∈ g.rules := by
        cases b <;> simp [g, ex2Grammar, ex2Rules]
      have hY : g.Derives [.nonterminal .Y] (((d :: u'').map pD).flatten) := by
        rw [hwb]
        refine (hY_pre w).trans_produces ⟨_, hrStop, ?_⟩
        simpa [pD, List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts
          ⟨.Y, [.terminal (.ofBool b), .nonterminal .D]⟩ (w.map pD).flatten []
      exact h1.trans (ContextFreeGrammar.Derives.append (ContextFreeGrammar.Derives.refl _) hY)
  have hXbar_der : ∀ q v' : List Bool,
      g.Derives [.nonterminal .Xbar]
        ((q.map tOf ++ [.terminal .zero] ++ v'.map tOf) ++
          (List.replicate v'.length (.nonterminal .D) ++ [.nonterminal .C] ++
            (q.map abNT).reverse)) := by
    intro q v'
    have hpre : ∀ w : List Bool, g.Derives [.nonterminal .Xbar]
        (w.map tOf ++ [.nonterminal .Xbar] ++ (w.map abNT).reverse) := by
      intro w
      induction w using List.reverseRecOn with
      | nil => simpa using ContextFreeGrammar.Derives.refl _
      | append_singleton w b ih =>
        have hr : (⟨.Xbar, [.terminal (.ofBool b), .nonterminal .Xbar, .nonterminal (ex2AB b)]⟩ :
            ContextFreeRule Ternary Ex2NT) ∈ g.rules := by
          cases b <;> simp [g, ex2Grammar, ex2Rules, ex2AB]
        refine ih.trans_produces ⟨_, hr, ?_⟩
        simpa [tOf, abNT, List.reverse_append, List.append_assoc] using
          ContextFreeRule.rewrites_of_exists_parts
            ⟨.Xbar, [.terminal (.ofBool b), .nonterminal .Xbar, .nonterminal (ex2AB b)]⟩
            (w.map tOf) ((w.map abNT).reverse)
    cases v' with
    | nil =>
      have hr : (⟨.Xbar, [.terminal .zero, .nonterminal .C]⟩ :
          ContextFreeRule Ternary Ex2NT) ∈ g.rules := by simp [g, ex2Grammar, ex2Rules]
      refine (hpre q).trans_produces ⟨_, hr, ?_⟩
      simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts
        ⟨.Xbar, [.terminal .zero, .nonterminal .C]⟩ (q.map tOf) ((q.map abNT).reverse)
    | cons d v'' =>
      have hrY : (⟨.Xbar, [.terminal .zero, .nonterminal .Ybar, .nonterminal .C]⟩ :
          ContextFreeRule Ternary Ex2NT) ∈ g.rules := by simp [g, ex2Grammar, ex2Rules]
      have h1 : g.Derives [.nonterminal .Xbar]
          ((q.map tOf ++ [.terminal .zero]) ++ [.nonterminal .Ybar] ++
            ([.nonterminal .C] ++ (q.map abNT).reverse)) :=
        (hpre q).trans_produces ⟨_, hrY, by
          simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts
            ⟨.Xbar, [.terminal .zero, .nonterminal .Ybar, .nonterminal .C]⟩
            (q.map tOf) ((q.map abNT).reverse)⟩
      have hYb_pre : ∀ w : List Bool,
          g.Derives [.nonterminal .Ybar]
            (w.map tOf ++ [.nonterminal .Ybar] ++ List.replicate w.length (.nonterminal .D)) := by
        intro w
        induction w using List.reverseRecOn with
        | nil => simpa using ContextFreeGrammar.Derives.refl _
        | append_singleton w b ih =>
          have hr : (⟨.Ybar, [.terminal (.ofBool b), .nonterminal .Ybar, .nonterminal .D]⟩ :
              ContextFreeRule Ternary Ex2NT) ∈ g.rules := by
            cases b <;> simp [g, ex2Grammar, ex2Rules]
          refine ih.trans_produces ⟨_, hr, ?_⟩
          simpa [tOf, List.replicate_succ, List.append_assoc] using
            ContextFreeRule.rewrites_of_exists_parts
              ⟨.Ybar, [.terminal (.ofBool b), .nonterminal .Ybar, .nonterminal .D]⟩
              (w.map tOf) (List.replicate w.length (.nonterminal .D))
      obtain ⟨w, b, hwb⟩ : ∃ w b, d :: v'' = w ++ [b] :=
        ⟨(d :: v'').dropLast, (d :: v'').getLast (List.cons_ne_nil d v''),
          (List.dropLast_append_getLast (List.cons_ne_nil d v'')).symm⟩
      have hrStop : (⟨.Ybar, [.terminal (.ofBool b), .nonterminal .D]⟩ :
          ContextFreeRule Ternary Ex2NT) ∈ g.rules := by
        cases b <;> simp [g, ex2Grammar, ex2Rules]
      have hYb : g.Derives [.nonterminal .Ybar]
          ((d :: v'').map tOf ++ List.replicate (d :: v'').length (.nonterminal .D)) := by
        rw [hwb]
        refine (hYb_pre w).trans_produces ⟨_, hrStop, ?_⟩
        simpa [tOf, List.replicate_succ, List.append_assoc] using
          ContextFreeRule.rewrites_of_exists_parts
            ⟨.Ybar, [.terminal (.ofBool b), .nonterminal .D]⟩
            (w.map tOf) (List.replicate w.length (.nonterminal .D))
      have hmid := ContextFreeGrammar.Derives.append
        (ContextFreeGrammar.Derives.append
          (ContextFreeGrammar.Derives.refl (q.map tOf ++ [.terminal .zero])) hYb)
        (ContextFreeGrammar.Derives.refl ([.nonterminal .C] ++ (q.map abNT).reverse))
      exact h1.trans (by simpa [List.append_assoc] using hmid)
  -- Weak identity projections.
  let mkW : ∀ s : Symbol Ternary Ex2NT, s ∈ ex2W → ex2W := fun s h => ⟨s, h⟩
  let wAB : Bool → ex2W := fun b => ⟨.nonterminal (ex2AB b), by cases b <;> simp [ex2AB, ex2W]⟩
  let wC : ex2W := ⟨.nonterminal .C, by simp [ex2W]⟩
  let wD : ex2W := ⟨.nonterminal .D, by simp [ex2W]⟩
  let wH : ex2W := ⟨.terminal .hash, by simp [ex2W]⟩
  have hnot_bit : ∀ b : Bool, Symbol.terminal (N := Ex2NT) (.ofBool b) ∉ ex2W := by
    intro b; cases b <;> simp [ex2W]
  have hweak_pAB : ∀ p : List Bool, weakId ex2W (p.map pAB).flatten = p.map wAB := by
    intro p
    induction p with
    | nil => simp
    | cons b p ih =>
      simp only [List.map_cons, List.flatten_cons, weakId_append, pAB]
      rw [weakId_cons_of_notMem (hnot_bit b), weakId_cons_of_mem (wAB b).2, weakId_nil, ih]
      rfl
  have hweak_pD : ∀ u : List Bool,
      weakId ex2W (u.map pD).flatten = List.replicate u.length wD := by
    intro u
    induction u with
    | nil => simp
    | cons b u ih =>
      simp only [List.map_cons, List.flatten_cons, weakId_append, pD, List.length_cons,
        List.replicate_succ]
      rw [weakId_cons_of_notMem (hnot_bit b), weakId_cons_of_mem wD.2, weakId_nil, ih]
      rfl
  have hweak_tOf : ∀ q : List Bool, weakId ex2W (q.map tOf) = [] := by
    intro q
    rw [weakId_eq_nil_iff]
    intro s hs
    rcases List.mem_map.mp hs with ⟨b, _, rfl⟩
    exact hnot_bit b
  have hweak_repD : ∀ n : ℕ,
      weakId ex2W (List.replicate n (.nonterminal .D)) = List.replicate n wD := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.replicate_succ]
      rw [weakId_cons_of_mem wD.2, ih]
  have hweak_abRev : ∀ q : List Bool,
      weakId ex2W (q.map abNT).reverse = (q.map wAB).reverse := by
    intro q
    induction q with
    | nil => simp
    | cons b q ih =>
      simp only [List.map_cons, List.reverse_cons, weakId_append, ih]
      rw [weakId_cons_of_mem (wAB b).2, weakId_nil]
  have hweakT_pAB : ∀ p : List Bool, weakIdT (p.map pAB).flatten = p.map Ternary.ofBool := by
    intro p; induction p with | nil => simp | cons b p ih => simp [pAB, ih]
  have hweakT_pD : ∀ u : List Bool, weakIdT (u.map pD).flatten = u.map Ternary.ofBool := by
    intro u; induction u with | nil => simp | cons b u ih => simp [pD, ih]
  have hweakT_tOf : ∀ q : List Bool, weakIdT (q.map tOf) = q.map Ternary.ofBool := by
    intro q; induction q with | nil => simp | cons b q ih => simp [tOf, ih]
  have hweakT_repD : ∀ n : ℕ,
      weakIdT (List.replicate n (Symbol.nonterminal (T := Ternary) Ex2NT.D)) = [] := by
    intro n; induction n with | zero => simp | succ n ih => simp [List.replicate_succ, ih]
  have hweakT_abRev : ∀ q : List Bool, weakIdT (q.map abNT).reverse = [] := by
    intro q; induction q with | nil => simp | cons b q ih => simp [abNT, ih]
  ext z
  rw [mem_finalizedLanguage_iff]
  constructor
  · rintro ⟨y, hgen, hmemF, hnw, rfl⟩
    have hnw' := (weakIdNonW_eq_nil_iff (W := ex2W)).mp hnw
    rcases Relation.ReflTransGen.cases_head hgen with rfl | ⟨y₁, hprod, hder₁⟩
    · have hS := hnw' .S (by simp); simp [ex2W] at hS
    · rcases hprod with ⟨r, hr, hrw⟩
      obtain ⟨l, k, hlk, hy₁⟩ := hrw.exists_parts
      have hlen := congrArg List.length hlk
      simp only [List.length_singleton, List.length_append] at hlen
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hk0 : k = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl0 hk0
      simp only [List.nil_append, List.append_nil, List.cons.injEq, Symbol.nonterminal.injEq,
        and_true] at hlk
      have hrS : r = ⟨.S, [.nonterminal .X, .terminal .hash, .nonterminal .Xbar]⟩ := by
        simp only [ex2Grammar, ex2Rules, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases hlk
      subst hrS
      simp only [List.nil_append, List.append_nil] at hy₁
      subst hy₁
      have hsplit1 :
          g.Derives ([.nonterminal .X] ++ [.terminal .hash] ++ [.nonterminal .Xbar]) y := by
        simpa using hder₁
      obtain ⟨y₁₂, yXb, hder₁₂, hderXb, rfl⟩ := hsplit1.append_split
      obtain ⟨yX, yH, hderX, hderH, rfl⟩ := hder₁₂.append_split
      have hyH : yH = [.terminal .hash] := by
        have h := ContextFreeGrammar.derives_map_terminal_iff.mp
          (by simpa using hderH : g.Derives ([Ternary.hash].map Symbol.terminal) yH)
        simpa using h
      subst hyH
      rcases hX_inv yX hderX with ⟨p, rfl⟩ | ⟨p, u', rfl⟩ | ⟨p, u', rfl⟩
      · have := hnw' .X (by simp); simp [ex2W] at this
      · have := hnw' .Y (by simp); simp [ex2W] at this
      rcases hXbar_inv yXb hderXb with ⟨q, rfl⟩ | ⟨q, v', rfl⟩ | ⟨q, v', rfl⟩
      · have := hnw' .Xbar (by simp); simp [ex2W] at this
      · have := hnw' .Ybar (by simp); simp [ex2W] at this
      -- Compare `W`-projection across `#`.
      have hnot_one : Symbol.terminal (N := Ex2NT) Ternary.one ∉ ex2W := by simp [ex2W]
      have hnot_zero : Symbol.terminal (N := Ex2NT) Ternary.zero ∉ ex2W := by simp [ex2W]
      have hC_mem : Symbol.nonterminal (T := Ternary) Ex2NT.C ∈ ex2W := by simp [ex2W]
      have hH_mem : Symbol.terminal (N := Ex2NT) Ternary.hash ∈ ex2W := by simp [ex2W]
      have hweak_y : weakId ex2W
          (((p.map pAB).flatten ++ [.terminal .one, .nonterminal .C] ++ (u'.map pD).flatten) ++
            [.terminal .hash] ++
            ((q.map tOf ++ [.terminal .zero] ++ v'.map tOf) ++
              (List.replicate v'.length (.nonterminal .D) ++ [.nonterminal .C] ++
                (q.map abNT).reverse))) =
          (p.map wAB ++ [wC] ++ List.replicate u'.length wD) ++ [wH] ++
            (q.map wAB ++ [wC] ++ List.replicate v'.length wD).reverse := by
        simp only [weakId_append, hweak_pAB, hweak_pD, hweak_tOf, hweak_repD, hweak_abRev]
        rw [weakId_cons_of_notMem hnot_one, weakId_cons_of_mem hC_mem,
          weakId_cons_of_mem hH_mem, weakId_cons_of_notMem hnot_zero, weakId_nil]
        simp [wC, wH, List.reverse_append, List.append_assoc]
      rw [hweak_y, ex2F, mem_palLangOf_iff] at hmemF
      rcases hmemF with ⟨w, hw, heq⟩
      have hw_noH : wH ∉ w := by
        intro hmem; have := hw wH hmem; simp [wH, Subtype.ext_iff] at this
      have hleft_noH : wH ∉ p.map wAB ++ [wC] ++ List.replicate u'.length wD := by
        simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_replicate,
          not_or, not_exists, not_and]
        refine ⟨⟨fun b _ hb => ?_, by simp [wH, wC, Subtype.ext_iff]⟩,
          fun _ h => by simp [wH, wD, Subtype.ext_iff] at h⟩
        cases b <;> simp [wH, wAB, ex2AB, Subtype.ext_iff] at hb
      have hlen_w : (p.map wAB ++ [wC] ++ List.replicate u'.length wD).length = w.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hg := congrArg
            (fun l => l[(p.map wAB ++ [wC] ++ List.replicate u'.length wD).length]?) heq
          have h1 : ((p.map wAB ++ [wC] ++ List.replicate u'.length wD) ++ [wH] ++
              (q.map wAB ++ [wC] ++ List.replicate v'.length wD).reverse)[
              (p.map wAB ++ [wC] ++ List.replicate u'.length wD).length]? = some wH := by
            rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          have h2 : (w ++ [wH] ++ w.reverse)[
              (p.map wAB ++ [wC] ++ List.replicate u'.length wD).length]? =
              some (w[(p.map wAB ++ [wC] ++ List.replicate u'.length wD).length]'hlt) := by
            rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
          rw [h1, h2, Option.some.injEq] at hg
          exact hw_noH (hg ▸ List.getElem_mem hlt)
        · have hg := congrArg (fun l => l[w.length]?) heq
          have h1 : ((p.map wAB ++ [wC] ++ List.replicate u'.length wD) ++ [wH] ++
              (q.map wAB ++ [wC] ++ List.replicate v'.length wD).reverse)[w.length]? =
              some ((p.map wAB ++ [wC] ++ List.replicate u'.length wD)[w.length]'hgt) := by
            rw [List.append_assoc, List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt]
          have h2 : (w ++ [wH] ++ w.reverse)[w.length]? = some wH := by
            rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          rw [h1, h2, Option.some.injEq] at hg
          exact hleft_noH (hg ▸ List.getElem_mem hgt)
      have hlw : p.map wAB ++ [wC] ++ List.replicate u'.length wD = w := by
        have htake := congrArg (List.take w.length) heq
        have hL : ((p.map wAB ++ [wC] ++ List.replicate u'.length wD) ++ [wH] ++
            (q.map wAB ++ [wC] ++ List.replicate v'.length wD).reverse).take w.length =
            p.map wAB ++ [wC] ++ List.replicate u'.length wD := by
          rw [← hlen_w, List.take_append_of_le_length (by simp),
            List.take_append_of_le_length (le_refl _), List.take_of_length_le (le_refl _)]
        have hR : (w ++ [wH] ++ w.reverse).take w.length = w := by
          rw [List.take_append_of_le_length (by simp),
            List.take_append_of_le_length (le_refl _), List.take_of_length_le (le_refl _)]
        rw [hL, hR] at htake
        exact htake
      have hrw : (q.map wAB ++ [wC] ++ List.replicate v'.length wD).reverse = w.reverse := by
        have := heq
        rw [hlw] at this
        exact List.append_cancel_left this
      have hpq_full : p.map wAB ++ [wC] ++ List.replicate u'.length wD =
          q.map wAB ++ [wC] ++ List.replicate v'.length wD :=
        hlw.trans (List.reverse_injective hrw).symm
      have hlen_pq : (p.map wAB).length = (q.map wAB).length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hg := congrArg (fun l => l[(p.map wAB).length]?) hpq_full
          rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.append_assoc, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hg
          simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hg
          have hmem : wC ∈ q.map wAB := hg ▸ List.getElem_mem hlt
          rcases List.mem_map.mp hmem with ⟨b, _, hb⟩
          cases b <;> simp [wC, wAB, ex2AB, Subtype.ext_iff] at hb
        · have hg := congrArg (fun l => l[(q.map wAB).length]?) hpq_full
          rw [List.append_assoc, List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt,
            List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self] at hg
          simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hg
          have hmem : wC ∈ p.map wAB := hg.symm ▸ List.getElem_mem hgt
          rcases List.mem_map.mp hmem with ⟨b, _, hb⟩
          cases b <;> simp [wC, wAB, ex2AB, Subtype.ext_iff] at hb
      have hpq_map : p.map wAB = q.map wAB := by
        have := congrArg (List.take (q.map wAB).length) hpq_full
        rw [List.append_assoc, List.append_assoc, ← hlen_pq, List.take_left, hlen_pq,
          List.take_left] at this
        exact this
      have hwAB_inj : Function.Injective wAB := by
        intro a b h; cases a <;> cases b <;> simp [wAB, ex2AB] at h ⊢
      have hpq : p = q := List.map_injective_iff.mpr hwAB_inj hpq_map
      subst hpq
      have huv_rep : List.replicate u'.length wD = List.replicate v'.length wD := by
        have := hpq_full
        rw [List.append_assoc, List.append_assoc] at this
        exact List.append_cancel_left (List.append_cancel_left this)
      have huv_len : u'.length = v'.length := by
        have := congrArg List.length huv_rep
        simpa using this
      refine ⟨p ++ [true] ++ u', p ++ [false] ++ v', by simp, by simp, by simp [huv_len],
        (binVal_gt_iff_exists_div (by simp [huv_len])).mpr ⟨p, u', v', rfl, rfl, huv_len⟩, ?_⟩
      simp [hweakT_pAB, hweakT_pD, hweakT_tOf, hweakT_repD, hweakT_abRev, List.append_assoc]
  · rintro ⟨u, v, _, _, hlen, hgt, rfl⟩
    obtain ⟨p, u', v', rfl, rfl, huv_len⟩ := (binVal_gt_iff_exists_div hlen).mp hgt
    let y : List (Symbol Ternary Ex2NT) :=
      ((p.map pAB).flatten ++ [.terminal .one, .nonterminal .C] ++ (u'.map pD).flatten) ++
        [.terminal .hash] ++
        ((p.map tOf ++ [.terminal .zero] ++ v'.map tOf) ++
          (List.replicate v'.length (.nonterminal .D) ++ [.nonterminal .C] ++
            (p.map abNT).reverse))
    have hrS : (⟨.S, [.nonterminal .X, .terminal .hash, .nonterminal .Xbar]⟩ :
        ContextFreeRule Ternary Ex2NT) ∈ g.rules := by simp [g, ex2Grammar, ex2Rules]
    have hS : g.Produces [.nonterminal .S]
        ([.nonterminal .X] ++ [.terminal .hash] ++ [.nonterminal .Xbar]) := by
      refine ⟨_, hrS, ?_⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts
        (⟨.S, [.nonterminal .X, .terminal .hash, .nonterminal .Xbar]⟩ :
          ContextFreeRule Ternary Ex2NT) [] []
    have hgen : g.Generates y := by
      refine (Relation.ReflTransGen.single hS).trans ?_
      exact ContextFreeGrammar.Derives.append
        (ContextFreeGrammar.Derives.append (hX_der p u') (ContextFreeGrammar.Derives.refl _))
        (hXbar_der p v')
    have hnot_one : Symbol.terminal (N := Ex2NT) Ternary.one ∉ ex2W := by simp [ex2W]
    have hnot_zero : Symbol.terminal (N := Ex2NT) Ternary.zero ∉ ex2W := by simp [ex2W]
    have hC_mem : Symbol.nonterminal (T := Ternary) Ex2NT.C ∈ ex2W := by simp [ex2W]
    have hH_mem : Symbol.terminal (N := Ex2NT) Ternary.hash ∈ ex2W := by simp [ex2W]
    have hmemF : weakId ex2W y ∈ ex2F := by
      rw [ex2F, mem_palLangOf_iff]
      refine ⟨p.map wAB ++ [wC] ++ List.replicate u'.length wD, ?_, ?_⟩
      · intro a ha
        simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_replicate] at ha
        rcases ha with (⟨b, _, rfl⟩ | rfl) | ⟨_, rfl⟩
        · cases b <;> simp [wAB, ex2AB]
        · simp [wC]
        · simp [wD]
      · simp only [y, weakId_append, hweak_pAB, hweak_pD, hweak_tOf, hweak_repD, hweak_abRev]
        rw [weakId_cons_of_notMem hnot_one, weakId_cons_of_mem hC_mem,
          weakId_cons_of_mem hH_mem, weakId_cons_of_notMem hnot_zero, weakId_nil]
        simp [huv_len, wC, List.reverse_append, List.append_assoc]
    have hnw : weakIdNonW ex2W y = [] := by
      rw [weakIdNonW_eq_nil_iff]
      intro N hN
      have hN' : (∃ t : Ternary, Symbol.nonterminal N = Symbol.terminal t) ∨
          Symbol.nonterminal (T := Ternary) N = .nonterminal .A ∨
          Symbol.nonterminal (T := Ternary) N = .nonterminal .B ∨
          Symbol.nonterminal (T := Ternary) N = .nonterminal .C ∨
          Symbol.nonterminal (T := Ternary) N = .nonterminal .D := by
        simp only [y, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
          List.mem_replicate] at hN
        rcases hN with (((h | (h | h)) | h) | h) | (((h | h) | h) | ((⟨_, h⟩ | h) | h))
        · exact hPass_pAB p _ h
        · cases h
        · simp [h]
        · exact hPass_pD u' _ h
        · cases h
        · rcases List.mem_map.mp h with ⟨b, _, hb⟩; cases hb
        · cases h
        · rcases List.mem_map.mp h with ⟨b, _, hb⟩; cases hb
        · simp [h]
        · simp [h]
        · exact hPass_abRev p _ h
      rcases hN' with ⟨_, h⟩ | h | h | h | h
      · cases h
      · rw [h]; simp [ex2W]
      · rw [h]; simp [ex2W]
      · rw [h]; simp [ex2W]
      · rw [h]; simp [ex2W]
    have hT : weakIdT y = (p ++ [true] ++ u').map Ternary.ofBool ++ [.hash] ++
        (p ++ [false] ++ v').map Ternary.ofBool := by
      simp [y, hweakT_pAB, hweakT_pD, hweakT_tOf, hweakT_repD, hweakT_abRev, List.append_assoc]
    exact ⟨y, hgen, hmemF, hnw, hT⟩

/-- Example 2 belongs to $\mathbf{CF_{PAL}}$. -/
theorem isCFPal_ex2Lang : IsCFPal ex2Lang :=
  isCFPal_iff.mpr ⟨ex2Grammar, ex2W, ex2F, isPalindromial_ex2F, finalizedLanguage_ex2Grammar_eq⟩

/-- Concrete witness `1010#1001 ∈ L(G, F)` from Example 2 (`main.tex:174-179`), since
$i(1010) = 10 > 9 = i(1001)$. -/
theorem ex2_1010_1001_mem :
    ([.one, .zero, .one, .zero, .hash, .one, .zero, .zero, .one] : List Ternary) ∈
      finalizedLanguage ex2Grammar ex2W ex2F := by
  rw [finalizedLanguage_ex2Grammar_eq]
  exact ⟨[true, false, true, false], [true, false, false, true],
    by decide, by decide, rfl, by decide, by simp⟩

/-- Negative sharpness witness `1001#1010 ∉ L(G, F)` for Example 2. -/
theorem ex2_1001_1010_notMem :
    ([.one, .zero, .zero, .one, .hash, .one, .zero, .one, .zero] : List Ternary) ∉
      finalizedLanguage ex2Grammar ex2W ex2F := by
  rw [finalizedLanguage_ex2Grammar_eq]
  rintro ⟨u, v, _, _, hlen, hgt, heq⟩
  have hlen_u : u.length = 4 := by
    have := congrArg List.length heq
    simp only [List.length_cons, List.length_nil, List.length_append, List.length_map] at this
    omega
  have hofBool_inj : Function.Injective Ternary.ofBool := by
    intro a b h; cases a <;> cases b <;> simp at h ⊢
  have hu : u = [true, false, false, true] := by
    apply List.map_injective_iff.mpr hofBool_inj
    have := congrArg (List.take 4) heq
    simpa [List.append_assoc, List.take_append_of_le_length, hlen_u] using this.symm
  have hv : v = [true, false, true, false] := by
    apply List.map_injective_iff.mpr hofBool_inj
    have := congrArg (List.drop 5) heq
    have hdrop : (u.map Ternary.ofBool ++ [Ternary.hash] ++ v.map Ternary.ofBool).drop 5 =
        v.map Ternary.ofBool := by
      have h5 : (u.map Ternary.ofBool ++ [Ternary.hash]).length = 5 := by simp [hlen_u]
      rw [← h5, List.drop_left]
    rw [hdrop] at this
    simpa using this.symm
  subst hu hv
  revert hgt
  decide

end Example2

end Papers.arxiv_2309_08719
