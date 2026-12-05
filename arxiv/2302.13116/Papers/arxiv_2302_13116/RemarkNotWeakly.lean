module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.ExamplesSM
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Remark `remark not weakly` (`longversion.tex:4310–4363`)

This module formalizes Remark `remark not weakly` (`longversion.tex:4310–4363`) of *"The
$\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

* The 2-nonterminal vertically visibly pushdown language
  $K = L(S \to a S b_1 \mid a c T b_2 \mid \varepsilon,\; T \to a T b_1 \mid a c S b_2)$
  (`remarkNotWeaklyGrammar`, `remarkNotWeaklyLang`) is a weakly length-synchronous,
  non-length-synchronous, quasi-aperiodic VPL (`remarkNotWeaklyLang_isVPL`,
  `remarkNotWeaklyLang_wls`, `remarkNotWeaklyLang_not_ls`, `remarkNotWeaklyLang_quasiAperiodic`).
* Nevertheless, there exists a $\varphi_K(K)$-reachable element $e \in O_K$ whose vertical
  evaluation language $\mathcal{E}_{\psi_K, e}$ does not have a quasi-aperiodic syntactic
  morphism (`remark_not_weakly`), showing that weak length-synchronicity is strictly too weak for
  the second point of Proposition `ptn:Quasi-aperiodicity_eval_languages`.

## Main definitions

* `remarkNotWeaklyGrammar`, `remarkNotWeaklyLang`, `RNWElem`, `opRNW1`, `opRNW2`,
  `rnwExtAlgebra`, `rnwExtHom`

## Main results

* `remarkNotWeaklyLang_mem_iff`, `remarkNotWeaklyLang_even_length`, `rnwExtHom_recognizes`
* `remarkNotWeaklyLang_isVPL`, `remarkNotWeaklyLang_wls`, `remarkNotWeaklyLang_not_ls`,
  `remarkNotWeaklyLang_quasiAperiodic`
* `verifMem_append_some_iff`, `remark_not_weakly`
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib.Language

/-! ### Part 1: Remark `remark not weakly` (`longversion.tex:4310–4363`) -/

/-- The 2-nonterminal vertically visibly pushdown grammar of Remark `remark not weakly`
(`longversion.tex:4321–4324`), with `false` representing $S$ and `true` representing $T$. -/
@[expose] def remarkNotWeaklyGrammar : VertVPGrammar smVPAlphabet where
  cfg :=
    { NT := Bool
      initial := false
      rules :=
        { ⟨false, []⟩,
          ⟨false, [.terminal .a, .nonterminal false, .terminal .b1]⟩,
          ⟨false, [.terminal .a, .terminal .c, .nonterminal true, .terminal .b2]⟩,
          ⟨true, [.terminal .a, .nonterminal true, .terminal .b1]⟩,
          ⟨true, [.terminal .a, .terminal .c, .nonterminal false, .terminal .b2]⟩ } }
  ntFintype := inferInstance
  ntDecidableEq := inferInstance
  initial_eps := by simp
  rules_spec r hr := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr ⟨[.a], [.b1], false, rfl, ?_, ?_, ?_⟩
      · simpa using @WellMatched.wrap _ smVPAlphabet .a .b1 [] rfl rfl .nil
      · exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; decide,
          .a, by simp, rfl⟩
      · exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; decide,
          .b1, by simp, rfl⟩
    · refine Or.inr ⟨[.a, .c], [.b2], true, rfl, ?_, ?_, ?_⟩
      · simpa using @WellMatched.wrap _ smVPAlphabet .a .b2 [.c] rfl rfl
          (@WellMatched.int _ smVPAlphabet .c rfl)
      · exact ⟨fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> decide,
          .a, by simp, rfl⟩
      · exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; decide,
          .b2, by simp, rfl⟩
    · refine Or.inr ⟨[.a], [.b1], true, rfl, ?_, ?_, ?_⟩
      · simpa using @WellMatched.wrap _ smVPAlphabet .a .b1 [] rfl rfl .nil
      · exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; decide,
          .a, by simp, rfl⟩
      · exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; decide,
          .b1, by simp, rfl⟩
    · refine Or.inr ⟨[.a, .c], [.b2], false, rfl, ?_, ?_, ?_⟩
      · simpa using @WellMatched.wrap _ smVPAlphabet .a .b2 [.c] rfl rfl
          (@WellMatched.int _ smVPAlphabet .c rfl)
      · exact ⟨fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> decide,
          .a, by simp, rfl⟩
      · exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; decide,
          .b2, by simp, rfl⟩

/-- The visibly pushdown language $K$ of Remark `remark not weakly` (`longversion.tex:4320`). -/
@[expose] def remarkNotWeaklyLang : Language SMAlphabet :=
  remarkNotWeaklyGrammar.language

/-- Helper: parity of word length of `smPairWord 1 2 bs` equals parity of `bs.count false`. -/
private theorem smPairWord_12_length_mod_two (bs : List Bool) :
    (smPairWord 1 2 bs).length % 2 = bs.count false % 2 := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [smPairWord_eq, List.flatMap_cons, List.reverse_cons, List.map_append,
      List.map_singleton, List.length_append, List.length_map, List.length_reverse,
      List.length_singleton, List.count_cons, smLeftBlock_eq] at ih ⊢
    cases b <;> simp at ih ⊢ <;> omega

/-- Exact sentential-form characterization of `remarkNotWeaklyGrammar`. -/
private theorem rnw_derives_inv {T : Bool} {s : List (Symbol SMAlphabet Bool)}
    (h : remarkNotWeaklyGrammar.cfg.Derives [.nonterminal T] s) :
    (∃ bs : List Bool, bs.count false % 2 = (if T then 1 else 0) ∧
      s = (smPairWord 1 2 bs).map Symbol.terminal) ∨
    (∃ (bs : List Bool) (T' : Bool),
      (bs.count false + if T' then 1 else 0) % 2 = (if T then 1 else 0) ∧
      s = (bs.flatMap fun b => if b then smLeftBlock 1 else smLeftBlock 2).map Symbol.terminal ++
          [.nonterminal T'] ++
          (bs.reverse.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2).map
            Symbol.terminal) := by
  dsimp only [remarkNotWeaklyGrammar] at h
  induction h with
  | refl =>
    right; refine ⟨[], T, by cases T <;> rfl, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨r, hr, hrw⟩ := hbc
    rw [ContextFreeRule.rewrites_iff] at hrw
    obtain ⟨p, q, hbpq, rfl⟩ := hrw
    rcases ih with ⟨bs, _, hbs⟩ | ⟨bs, T', hpar, hbs⟩
    · exfalso
      have hmem : Symbol.nonterminal r.input ∈ (smPairWord 1 2 bs).map Symbol.terminal := by
        rw [← hbs, hbpq]; simp
      simp at hmem
    · have hsplit : ∀ {u v : List SMAlphabet} {A B : Bool} {p q : List (Symbol SMAlphabet Bool)},
          p ++ [.nonterminal A] ++ q = u.map Symbol.terminal ++ [.nonterminal B] ++
            v.map Symbol.terminal →
          p = u.map Symbol.terminal ∧ A = B ∧ q = v.map Symbol.terminal := by
        intro u v A B p q hEq
        induction u generalizing p with
        | nil =>
          cases p with
          | nil => simpa using hEq
          | cons x p' =>
            simp only [List.map_nil, List.nil_append, List.cons_append, List.cons.injEq] at hEq
            exfalso
            have : Symbol.nonterminal A ∈ v.map Symbol.terminal := by rw [← hEq.2]; simp
            simp at this
        | cons x' u' ihu =>
          cases p with
          | nil => simp at hEq
          | cons x p' =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at hEq
            obtain ⟨rfl, hrest⟩ := hEq
            obtain ⟨hp, hAB, hq⟩ := ihu hrest
            exact ⟨by simp [hp], hAB, hq⟩
      obtain ⟨rfl, hEqIn, rfl⟩ := hsplit (hbpq.symm.trans hbs)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · subst hEqIn
        left
        refine ⟨bs, by simpa using hpar, ?_⟩
        simp [smPairWord_eq]
      · subst hEqIn
        right
        refine ⟨bs ++ [true], false, by simpa using hpar, ?_⟩
        simp [smLeftBlock_eq, List.append_assoc]
      · subst hEqIn
        right
        refine ⟨bs ++ [false], true, by simp at hpar ⊢; omega, ?_⟩
        simp [smLeftBlock_eq, List.append_assoc]
      · subst hEqIn
        right
        refine ⟨bs ++ [true], true, by simpa using hpar, ?_⟩
        simp [smLeftBlock_eq, List.append_assoc]
      · subst hEqIn
        right
        refine ⟨bs ++ [false], false, by simp at hpar ⊢; omega, ?_⟩
        simp [smLeftBlock_eq, List.append_assoc]

/-- Forward derivation of every `bs`-indexed sentential form in `remarkNotWeaklyGrammar`. -/
private theorem rnw_derives_open (bs : List Bool) (T : Bool) :
    let T' : Bool := xor T (decide (bs.count false % 2 = 1))
    remarkNotWeaklyGrammar.cfg.Derives [.nonterminal T]
      ((bs.flatMap fun b => if b then smLeftBlock 1 else smLeftBlock 2).map Symbol.terminal ++
        [.nonterminal T'] ++
        (bs.reverse.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2).map
          Symbol.terminal) := by
  induction bs generalizing T with
  | nil =>
    cases T <;> exact Relation.ReflTransGen.refl
  | cons b rest ih =>
    have hstep : ∀ (T0 : Bool) (u v : List SMAlphabet) (T1 : Bool),
        ⟨T0, u.map Symbol.terminal ++ [.nonterminal T1] ++ v.map Symbol.terminal⟩ ∈
          remarkNotWeaklyGrammar.cfg.rules →
        remarkNotWeaklyGrammar.cfg.Derives [.nonterminal T1]
          ((rest.flatMap fun b => if b then smLeftBlock 1 else smLeftBlock 2).map Symbol.terminal ++
            [.nonterminal (xor T1 (decide (rest.count false % 2 = 1)))] ++
            (rest.reverse.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2).map
              Symbol.terminal) →
        remarkNotWeaklyGrammar.cfg.Derives [.nonterminal T0]
          ((u ++ rest.flatMap fun b => if b then smLeftBlock 1 else smLeftBlock 2).map
              Symbol.terminal ++
            [.nonterminal (xor T1 (decide (rest.count false % 2 = 1)))] ++
            ((rest.reverse.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2) ++ v).map
              Symbol.terminal) := by
      intro T0 u v T1 hmem hrest
      dsimp only [remarkNotWeaklyGrammar] at hmem hrest ⊢
      have h1 : remarkNotWeaklyGrammar.cfg.Produces [.nonterminal T0]
          (u.map Symbol.terminal ++ [.nonterminal T1] ++ v.map Symbol.terminal) := by
        dsimp only [remarkNotWeaklyGrammar]
        refine ⟨⟨T0, u.map Symbol.terminal ++ [.nonterminal T1] ++ v.map Symbol.terminal⟩, hmem, ?_⟩
        rw [ContextFreeRule.rewrites_iff]
        exact ⟨[], [], by simp, by simp⟩
      have h2 : remarkNotWeaklyGrammar.cfg.Derives
          (u.map Symbol.terminal ++ [.nonterminal T1] ++ v.map Symbol.terminal)
          (u.map Symbol.terminal ++
            ((rest.flatMap fun b => if b then smLeftBlock 1 else smLeftBlock 2).map
                Symbol.terminal ++
              [.nonterminal (xor T1 (decide (rest.count false % 2 = 1)))] ++
              (rest.reverse.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2).map
                Symbol.terminal) ++
            v.map Symbol.terminal) := by
        have hlift : ∀ {s₁ s₂ : List (Symbol SMAlphabet Bool)},
            remarkNotWeaklyGrammar.cfg.Derives s₁ s₂ →
            remarkNotWeaklyGrammar.cfg.Derives
              (u.map Symbol.terminal ++ s₁ ++ v.map Symbol.terminal)
              (u.map Symbol.terminal ++ s₂ ++ v.map Symbol.terminal) := by
          intro s₁ s₂ hd
          dsimp only [remarkNotWeaklyGrammar] at hd ⊢
          induction hd with
          | refl => exact Relation.ReflTransGen.refl
          | @tail y z _ hyz ihy =>
            refine ihy.tail ?_
            obtain ⟨r, hr, hrw⟩ := hyz
            rw [ContextFreeRule.rewrites_iff] at hrw
            obtain ⟨p, q, rfl, rfl⟩ := hrw
            refine ⟨r, hr, ContextFreeRule.rewrites_iff.mpr
              ⟨u.map Symbol.terminal ++ p, q ++ v.map Symbol.terminal,
                by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
        exact hlift hrest
      dsimp only [remarkNotWeaklyGrammar] at h1 h2
      simpa [List.append_assoc, List.map_append] using (Relation.ReflTransGen.head h1 h2)
    cases b
    · have hpar : xor T (decide ((false :: rest).count false % 2 = 1)) =
          xor (!T) (decide (rest.count false % 2 = 1)) := by
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
        cases T <;> by_cases h : rest.count false % 2 = 1 <;> simp [h] <;> omega
      rw [hpar]
      have hmem : ⟨T, ([SMAlphabet.a, .c].map Symbol.terminal) ++ [.nonterminal (!T)] ++
          ([SMAlphabet.b2].map Symbol.terminal)⟩ ∈ remarkNotWeaklyGrammar.cfg.rules := by
        change (⟨T, _⟩ : ContextFreeRule SMAlphabet Bool) ∈
          (remarkNotWeaklyGrammar.cfg.rules : Finset (ContextFreeRule SMAlphabet Bool))
        cases T
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      simpa [smLeftBlock_eq, List.flatMap_cons, List.reverse_cons, List.map_append,
        List.append_assoc] using hstep T [.a, .c] [.b2] (!T) hmem (ih (!T))
    · have hpar : xor T (decide ((true :: rest).count false % 2 = 1)) =
          xor T (decide (rest.count false % 2 = 1)) := by
        simp
      rw [hpar]
      have hmem : ⟨T, ([SMAlphabet.a].map Symbol.terminal) ++ [.nonterminal T] ++
          ([SMAlphabet.b1].map Symbol.terminal)⟩ ∈ remarkNotWeaklyGrammar.cfg.rules := by
        change (⟨T, _⟩ : ContextFreeRule SMAlphabet Bool) ∈
          (remarkNotWeaklyGrammar.cfg.rules : Finset (ContextFreeRule SMAlphabet Bool))
        cases T
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      simpa [smLeftBlock_eq, List.flatMap_cons, List.reverse_cons, List.map_append,
        List.append_assoc] using hstep T [.a] [.b1] T hmem (ih T)

/-- Exact membership characterization of `remarkNotWeaklyLang`:
$K = \{\mathrm{smPairWord}\;1\;2\;bs \mid |bs|_{\mathrm{false}} \equiv 0 \pmod{2}\}$. -/
theorem remarkNotWeaklyLang_mem_iff (w : List SMAlphabet) :
    w ∈ remarkNotWeaklyLang ↔
      ∃ bs : List Bool, bs.count false % 2 = 0 ∧ w = smPairWord 1 2 bs := by
  constructor
  · intro hw
    have hw' : remarkNotWeaklyGrammar.cfg.Derives [.nonterminal false] (w.map Symbol.terminal) := hw
    rcases rnw_derives_inv hw' with ⟨bs, hpar, hEq⟩ | ⟨_, T', _, hEq⟩
    · refine ⟨bs, by simpa using hpar, ?_⟩
      exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hEq
    · exfalso
      have hEq' : (w.map Symbol.terminal : List (Symbol SMAlphabet Bool)) = _ := hEq
      have : Symbol.nonterminal T' ∈ (w.map Symbol.terminal : List (Symbol SMAlphabet Bool)) := by
        rw [hEq']; simp
      simp at this
  · rintro ⟨bs, hpar, rfl⟩
    have hd := rnw_derives_open bs false
    have hT' : xor false (decide (bs.count false % 2 = 1)) = false := by
      have : bs.count false % 2 ≠ 1 := by omega
      simp [this]
    rw [hT'] at hd
    have hclose : remarkNotWeaklyGrammar.cfg.Produces
        ((bs.flatMap fun b => if b then smLeftBlock 1 else smLeftBlock 2).map Symbol.terminal ++
          [.nonterminal false] ++
          (bs.reverse.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2).map Symbol.terminal)
        ((smPairWord 1 2 bs).map Symbol.terminal) := by
      dsimp only [remarkNotWeaklyGrammar]
      refine ⟨⟨false, []⟩, by simp [Finset.mem_insert, Finset.mem_singleton], ?_⟩
      rw [ContextFreeRule.rewrites_iff]
      exact ⟨(bs.flatMap fun b => if b then smLeftBlock 1 else smLeftBlock 2).map Symbol.terminal,
        (bs.reverse.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2).map Symbol.terminal,
        rfl, by simp [smPairWord_eq]⟩
    exact hd.tail hclose

/-- Every word in `remarkNotWeaklyLang` has even length. -/
theorem remarkNotWeaklyLang_even_length {w : List SMAlphabet} (hw : w ∈ remarkNotWeaklyLang) :
    w.length % 2 = 0 := by
  obtain ⟨bs, hpar, rfl⟩ := (remarkNotWeaklyLang_mem_iff w).mp hw
  rw [smPairWord_12_length_mod_two, hpar]

/-- 7-element monoid carrier recognizing `remarkNotWeaklyLang`: `cs r` represents $c^r$,
`csPair r p` represents $c^r u$ for nonempty $u \in \mathsf{SM}_{1,2}$ with parity bit `p`
tracking $\#\{b_2 \text{ in } u\} \bmod 2$, and `dead` is the absorbing zero. -/
inductive RNWElem : Type
  /-- Represents $c^r$ for $r \in \{0, 1\}$. -/
  | cs (r : Fin 2)
  /-- Represents $c^r u$ with nonempty $u \in \mathsf{SM}_{1,2}$ and parity bit `p`. -/
  | csPair (r : Fin 2) (p : Bool)
  /-- Absorbing zero element. -/
  | dead
  deriving DecidableEq, Repr

namespace RNWElem

/-- Explicit `FinEnum` instance on `RNWElem`. -/
instance instFinEnum : FinEnum RNWElem :=
  FinEnum.ofList
    [.cs 0, .cs 1, .csPair 0 false, .csPair 0 true, .csPair 1 false, .csPair 1 true, .dead]
    fun x => by
      cases x with
      | dead => simp
      | cs r => fin_cases r <;> simp
      | csPair r p => fin_cases r <;> cases p <;> simp

/-- Monoid multiplication on `RNWElem`. -/
@[expose] def mul : RNWElem → RNWElem → RNWElem
  | .cs r₁, .cs r₂ => if h : r₁.val + r₂.val ≤ 1 then .cs ⟨r₁.val + r₂.val, by omega⟩ else .dead
  | .cs r₁, .csPair r₂ p =>
      if h : r₁.val + r₂.val ≤ 1 then .csPair ⟨r₁.val + r₂.val, by omega⟩ p else .dead
  | .csPair r₁ p, .cs r₂ => if r₂.val = 0 then .csPair r₁ p else .dead
  | _, _ => .dead

/-- Monoid instance on `RNWElem` with identity `cs 0`. -/
instance instMonoid : Monoid RNWElem where
  one := .cs 0
  mul := mul
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

/-- Word-length parity tracked by non-dead elements of `RNWElem`. -/
@[expose] def parity : RNWElem → Option Bool
  | .cs r => some (decide (r.val = 1))
  | .csPair r p => some (xor (decide (r.val = 1)) p)
  | .dead => none

end RNWElem

/-- Call-return operator for `(a, b1)` on `RNWElem`. -/
@[expose] def opRNW1 : Function.End RNWElem
  | .cs r => if r.val = 0 then .csPair 0 false else .dead
  | .csPair r p => if r.val = 0 then .csPair 0 p else .dead
  | .dead => .dead

/-- Call-return operator for `(a, b2)` on `RNWElem`. -/
@[expose] def opRNW2 : Function.End RNWElem
  | .cs r => if r.val = 1 then .csPair 0 true else .dead
  | .csPair r p => if r.val = 1 then .csPair 0 (!p) else .dead
  | .dead => .dead

/-- Finite $\mathrm{Ext}$-algebra $(R, O)$ recognizing `remarkNotWeaklyLang`. -/
@[expose] def rnwExtAlgebra : ExtAlgebra RNWElem where
  O := Submonoid.closure
    (Set.range (leftMul (R := RNWElem)) ∪ Set.range (rightMul (R := RNWElem)) ∪
      { opRNW1, opRNW2 })
  leftMul_mem r := Submonoid.subset_closure (Or.inl (Or.inl ⟨r, rfl⟩))
  rightMul_mem r := Submonoid.subset_closure (Or.inl (Or.inr ⟨r, rfl⟩))

/-- Canonical free $\mathrm{Ext}$-algebra morphism into `rnwExtAlgebra`. -/
def rnwExtHom : FreeExtHom smVPAlphabet rnwExtAlgebra :=
  freeExtHomOfGenerators
    (fun _ => .cs 1)
    (fun _ b =>
      if b.1 = .b1 then ⟨opRNW1, Submonoid.subset_closure (Or.inr (Set.mem_insert _ _))⟩
      else ⟨opRNW2,
        Submonoid.subset_closure (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩)

private theorem rnwExtHom_int (hc : smVPAlphabet.IsInt .c) :
    rnwExtHom.toFunR ⟨[.c], .int hc⟩ = .cs 1 := by
  unfold rnwExtHom
  exact freeExtHomOfGenerators_int (E := rnwExtAlgebra) _ _ SMAlphabet.c hc

private theorem rnwExtHom_callRet_b1 (ha : smVPAlphabet.IsCall .a)
    (hb : smVPAlphabet.IsRet .b1) :
    (rnwExtHom.toFunO (Context.ofCallRet ha hb)).1 = opRNW1 := by
  unfold rnwExtHom
  exact congrArg Subtype.val
    (freeExtHomOfGenerators_callRet (E := rnwExtAlgebra) _ _ SMAlphabet.a SMAlphabet.b1 ha hb)

private theorem rnwExtHom_callRet_b2 (ha : smVPAlphabet.IsCall .a)
    (hb : smVPAlphabet.IsRet .b2) :
    (rnwExtHom.toFunO (Context.ofCallRet ha hb)).1 = opRNW2 := by
  unfold rnwExtHom
  exact congrArg Subtype.val
    (freeExtHomOfGenerators_callRet (E := rnwExtAlgebra) _ _ SMAlphabet.a SMAlphabet.b2 ha hb)

/-- Helper: erasing parity maps `rnwExtHom` onto `smExtHom 1 2`. -/
private def rnwEraseParity : RNWElem → SMElem 1
  | .cs r => .cs r
  | .csPair r _ => .csPair r
  | .dead => .dead

private theorem rnwEraseParity_mul (x y : RNWElem) :
    rnwEraseParity (x * y) = rnwEraseParity x * rnwEraseParity y := by
  cases x with
  | dead => cases y <;> rfl
  | cs r =>
    fin_cases r <;> cases y with
    | dead => rfl
    | cs s => fin_cases s <;> rfl
    | csPair s p => fin_cases s <;> cases p <;> rfl
  | csPair r p =>
    fin_cases r <;> cases p <;> cases y with
    | dead => rfl
    | cs s => fin_cases s <;> rfl
    | csPair s q => fin_cases s <;> cases q <;> rfl

private theorem rnwEraseParity_opRNW1 (x : RNWElem) :
    rnwEraseParity (opRNW1 x) = opSM 1 0 (rnwEraseParity x) := by
  cases x with
  | dead => rfl
  | cs r => fin_cases r <;> rfl
  | csPair r p => fin_cases r <;> cases p <;> rfl

private theorem rnwEraseParity_opRNW2 (x : RNWElem) :
    rnwEraseParity (opRNW2 x) = opSM 1 1 (rnwEraseParity x) := by
  cases x with
  | dead => rfl
  | cs r => fin_cases r <;> rfl
  | csPair r p => fin_cases r <;> cases p <;> rfl

/-- Exact evaluation of `rnwExtHom.toFunR` on `List.replicate r.val .c ++ smPairWord 1 2 bs`. -/
private theorem rnwExtHom_toFunR_pair (bs : List Bool) (hbs : bs ≠ []) (r : Fin 2)
    (hw : WellMatched smVPAlphabet (List.replicate r.val .c ++ smPairWord 1 2 bs)) :
    rnwExtHom.toFunR ⟨List.replicate r.val .c ++ smPairWord 1 2 bs, hw⟩ =
      .csPair r (decide (bs.count false % 2 = 1)) := by
  have hrep_wm : ∀ m : ℕ, WellMatched smVPAlphabet (List.replicate m .c) := fun m => by
    induction m with
    | zero => exact .nil
    | succ m ih =>
      rw [List.replicate_succ]; exact .append (@WellMatched.int _ smVPAlphabet .c rfl) ih
  have hrep_eval : ∀ s : Fin 2, rnwExtHom.toFunR ⟨List.replicate s.val .c, hrep_wm s.val⟩ =
    .cs s := by
    intro s; fin_cases s
    · exact map_one rnwExtHom.toFunR
    · exact rnwExtHom_int rfl
  have hpair_eval : ∀ (l : List Bool) (hl : l ≠ [])
      (hwl : WellMatched smVPAlphabet (smPairWord 1 2 l)),
      rnwExtHom.toFunR ⟨smPairWord 1 2 l, hwl⟩ = .csPair 0 (decide (l.count false % 2 = 1)) := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons b rest ih =>
      intro _ hwl
      have ha : smVPAlphabet.IsCall .a := rfl
      have hb1 : smVPAlphabet.IsRet .b1 := rfl
      have hb2 : smVPAlphabet.IsRet .b2 := rfl
      cases rest with
      | nil =>
        cases b
        · have heq : (⟨smPairWord 1 2 [false], hwl⟩ : WellMatchedWord smVPAlphabet) =
              (Context.ofCallRet ha hb2).apply
                ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩ :=
            WellMatchedWord.ext (by rw [Context.ofCallRet_apply]; simp [smPairWord_eq,
              smLeftBlock_eq])
          rw [heq, ← rnwExtHom.map_apply, rnwExtHom_callRet_b2 ha hb2, rnwExtHom_int rfl]; rfl
        · have heq : (⟨smPairWord 1 2 [true], hwl⟩ : WellMatchedWord smVPAlphabet) =
              (Context.ofCallRet ha hb1).apply 1 :=
            WellMatchedWord.ext (by rw [Context.ofCallRet_apply]; simp [smPairWord_eq,
              smLeftBlock_eq])
          rw [heq, ← rnwExtHom.map_apply, map_one, rnwExtHom_callRet_b1 ha hb1]; rfl
      | cons b' rest' =>
        have hwm_r : WellMatched smVPAlphabet (smPairWord 1 2 (b' :: rest')) := by
          have : smPairWord 1 2 (b' :: rest') ∈ smLang 1 2 :=
            (smLang_mem_iff 1 2 _).mpr ⟨b' :: rest', rfl⟩
          exact (smLang_isVPL (k := 1) (l := 2) (by omega) (by omega)).wellMatched this
        have ihr := ih (List.cons_ne_nil _ _) hwm_r
        cases b
        · have hinner : WellMatched smVPAlphabet ([.c] ++ smPairWord 1 2 (b' :: rest')) :=
            .append (@WellMatched.int _ smVPAlphabet .c rfl) hwm_r
          have heq : (⟨smPairWord 1 2 (false :: b' :: rest'), hwl⟩ :
                WellMatchedWord smVPAlphabet) =
              (Context.ofCallRet ha hb2).apply
                ⟨[.c] ++ smPairWord 1 2 (b' :: rest'), hinner⟩ :=
            WellMatchedWord.ext (by
              rw [Context.ofCallRet_apply]
              simp [smPairWord_eq, smLeftBlock_eq, List.append_assoc])
          rw [heq, ← rnwExtHom.map_apply, rnwExtHom_callRet_b2 ha hb2]
          have hmul : rnwExtHom.toFunR ⟨[.c] ++ smPairWord 1 2 (b' :: rest'), hinner⟩ =
              rnwExtHom.toFunR ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩ *
                rnwExtHom.toFunR ⟨smPairWord 1 2 (b' :: rest'), hwm_r⟩ :=
            rnwExtHom.toFunR.map_mul ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩
              ⟨smPairWord 1 2 (b' :: rest'), hwm_r⟩
          rw [hmul, rnwExtHom_int rfl, ihr]
          change opRNW2 (.csPair 1 (decide ((b' :: rest').count false % 2 = 1))) = _
          simp only [opRNW2, Fin.val_one, ↓reduceIte, List.count_cons, beq_self_eq_true,
            RNWElem.csPair.injEq, true_and]
          have haux : ∀ m : ℕ, (!decide (m % 2 = 1)) = decide ((m + 1) % 2 = 1) := fun m => by
            by_cases h : m % 2 = 1
            · have h0 : (m + 1) % 2 ≠ 1 := by omega
              simp [h, h0]
            · have h1 : (m + 1) % 2 = 1 := by omega
              simp [h, h1]
          exact haux _
        · have heq : (⟨smPairWord 1 2 (true :: b' :: rest'), hwl⟩ :
                WellMatchedWord smVPAlphabet) =
              (Context.ofCallRet ha hb1).apply
                ⟨smPairWord 1 2 (b' :: rest'), hwm_r⟩ :=
            WellMatchedWord.ext (by
              rw [Context.ofCallRet_apply]
              simp [smPairWord_eq, smLeftBlock_eq, List.append_assoc])
          rw [heq, ← rnwExtHom.map_apply, rnwExtHom_callRet_b1 ha hb1, ihr]
          simp [opRNW1, List.count_cons]
  have hwm_p : WellMatched smVPAlphabet (smPairWord 1 2 bs) := by
    have : smPairWord 1 2 bs ∈ smLang 1 2 := (smLang_mem_iff 1 2 _).mpr ⟨bs, rfl⟩
    exact (smLang_isVPL (k := 1) (l := 2) (by omega) (by omega)).wellMatched this
  have hmul : rnwExtHom.toFunR ⟨List.replicate r.val .c ++ smPairWord 1 2 bs, hw⟩ =
      rnwExtHom.toFunR ⟨List.replicate r.val .c, hrep_wm r.val⟩ *
        rnwExtHom.toFunR ⟨smPairWord 1 2 bs, hwm_p⟩ :=
    rnwExtHom.toFunR.map_mul ⟨List.replicate r.val .c, hrep_wm r.val⟩ ⟨smPairWord 1 2 bs, hwm_p⟩
  rw [hmul, hrep_eval r, hpair_eval bs hbs hwm_p]
  fin_cases r <;> rfl

/-- `rnwEraseParity` commutes with `rnwExtHom.toFunR` and `(smExtHom 1 2).toFunR`. -/
private theorem rnwEraseParity_toFunR (w : WellMatchedWord smVPAlphabet) :
    rnwEraseParity (rnwExtHom.toFunR w) = (smExtHom 1 2).toFunR w := by
  rcases w with ⟨w, hw⟩
  induction hw with
  | nil =>
    rw [show (⟨[], .nil⟩ : WellMatchedWord smVPAlphabet) = 1 from rfl, map_one, map_one]; rfl
  | @int x hc =>
    have hce : x = .c := by (cases x <;> simp [VPAlphabet.isInt_iff] at hc); rfl
    subst hce
    rw [rnwExtHom_int hc, smExtHom_int 1 2 hc]; rfl
  | @wrap a' b u ha hb hu ih =>
    have hae : a' = .a := by (cases a' <;> simp [VPAlphabet.isCall_iff] at ha); rfl
    subst hae
    have hbc : b = .b1 ∨ b = .b2 := by
      cases b <;> simp [VPAlphabet.isRet_iff] at hb <;> simp
    have hcr : (⟨[.a] ++ u ++ [b], .wrap ha hb hu⟩ : WellMatchedWord smVPAlphabet) =
        (Context.ofCallRet ha hb).apply ⟨u, hu⟩ :=
      WellMatchedWord.ext (Context.ofCallRet_apply ha hb ⟨u, hu⟩).symm
    rw [hcr, ← rnwExtHom.map_apply, ← (smExtHom 1 2).map_apply]
    rcases hbc with rfl | rfl
    · have h2 : ((smExtHom 1 2).toFunO (Context.ofCallRet ha hb)).1 = opSM 1 0 :=
        smExtHom_callRet_b1 1 2 ha hb
      rw [rnwExtHom_callRet_b1 ha hb, h2, rnwEraseParity_opRNW1, ih]
    · have h2 : ((smExtHom 1 2).toFunO (Context.ofCallRet ha hb)).1 = opSM 1 1 :=
        smExtHom_callRet_b2 1 2 ha hb
      rw [rnwExtHom_callRet_b2 ha hb, h2, rnwEraseParity_opRNW2, ih]
  | @append u v hu hv ihu ihv =>
    have hmul : (⟨u ++ v, .append hu hv⟩ : WellMatchedWord smVPAlphabet) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
    rw [hmul, map_mul, map_mul, rnwEraseParity_mul, ihu, ihv]

/-- Exact parity invariant: every well-matched word with non-dead `rnwExtHom` image satisfies
`RNWElem.parity (rnwExtHom.toFunR w) = some (decide (w.val.length % 2 = 1))`. -/
private theorem rnwExtHom_parity (w : WellMatchedWord smVPAlphabet)
    (hne : rnwExtHom.toFunR w ≠ .dead) :
    RNWElem.parity (rnwExtHom.toFunR w) = some (decide (w.val.length % 2 = 1)) := by
  rcases w with ⟨w, hw⟩
  induction hw with
  | nil =>
    rw [show (⟨[], .nil⟩ : WellMatchedWord smVPAlphabet) = 1 from rfl, map_one]; rfl
  | @int x hc =>
    have hce : x = .c := by (cases x <;> simp [VPAlphabet.isInt_iff] at hc); rfl
    subst hce
    rw [rnwExtHom_int hc]; rfl
  | @wrap a' b u ha hb hu ih =>
    have hae : a' = .a := by (cases a' <;> simp [VPAlphabet.isCall_iff] at ha); rfl
    subst hae
    have hbc : b = .b1 ∨ b = .b2 := by
      cases b <;> simp [VPAlphabet.isRet_iff] at hb <;> simp
    have hcr : (⟨[.a] ++ u ++ [b], .wrap ha hb hu⟩ : WellMatchedWord smVPAlphabet) =
        (Context.ofCallRet ha hb).apply ⟨u, hu⟩ :=
      WellMatchedWord.ext (Context.ofCallRet_apply ha hb ⟨u, hu⟩).symm
    have hev : rnwExtHom.toFunR ⟨[.a] ++ u ++ [b], .wrap ha hb hu⟩ =
        (rnwExtHom.toFunO (Context.ofCallRet ha hb)).1 (rnwExtHom.toFunR ⟨u, hu⟩) := by
      rw [hcr, ← rnwExtHom.map_apply]
    rw [hev] at hne ⊢
    have hlen : (([SMAlphabet.a] ++ u ++ [b]).length) % 2 = u.length % 2 := by simp; omega
    rcases hbc with rfl | rfl
    · rw [rnwExtHom_callRet_b1 ha hb] at hne ⊢
      have hu_ne : rnwExtHom.toFunR ⟨u, hu⟩ ≠ .dead := fun h => hne (by rw [h]; rfl)
      have ih' := ih hu_ne
      change RNWElem.parity (opRNW1 (rnwExtHom.toFunR ⟨u, hu⟩)) =
        some (decide (([SMAlphabet.a] ++ u ++ [SMAlphabet.b1]).length % 2 = 1))
      rw [hlen, ← ih']
      cases hx : rnwExtHom.toFunR ⟨u, hu⟩ with
      | dead => exact absurd hx hu_ne
      | cs r =>
        fin_cases r
        · rfl
        · rw [hx] at hne; exact absurd rfl hne
      | csPair r p =>
        fin_cases r
        · cases p <;> rfl
        · rw [hx] at hne; exact absurd rfl hne
    · rw [rnwExtHom_callRet_b2 ha hb] at hne ⊢
      have hu_ne : rnwExtHom.toFunR ⟨u, hu⟩ ≠ .dead := fun h => hne (by rw [h]; rfl)
      have ih' := ih hu_ne
      change RNWElem.parity (opRNW2 (rnwExtHom.toFunR ⟨u, hu⟩)) =
        some (decide (([SMAlphabet.a] ++ u ++ [SMAlphabet.b2]).length % 2 = 1))
      rw [hlen, ← ih']
      cases hx : rnwExtHom.toFunR ⟨u, hu⟩ with
      | dead => exact absurd hx hu_ne
      | cs r =>
        fin_cases r
        · rw [hx] at hne; exact absurd rfl hne
        · rfl
      | csPair r p =>
        fin_cases r
        · rw [hx] at hne; exact absurd rfl hne
        · cases p <;> rfl
  | @append u v hu hv ihu ihv =>
    have hmul : (⟨u ++ v, .append hu hv⟩ : WellMatchedWord smVPAlphabet) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
    rw [hmul, map_mul] at hne ⊢
    have hu_ne : rnwExtHom.toFunR ⟨u, hu⟩ ≠ .dead :=
      fun h => hne (by rw [h]; cases rnwExtHom.toFunR ⟨v, hv⟩ <;> rfl)
    have hv_ne : rnwExtHom.toFunR ⟨v, hv⟩ ≠ .dead :=
      fun h => hne (by rw [h]; cases rnwExtHom.toFunR ⟨u, hu⟩ <;> rfl)
    have ihu' := ihu hu_ne
    have ihv' := ihv hv_ne
    have hmul_par : ∀ x y : RNWElem, x * y ≠ .dead →
        ∀ bu bv : Bool, RNWElem.parity x = some bu → RNWElem.parity y = some bv →
          RNWElem.parity (x * y) = some (xor bu bv) := by
      intro x y hne' bu bv hbu hbv
      cases x with
      | dead => exact absurd rfl (by cases y <;> exact hne')
      | cs r =>
        fin_cases r <;> cases y with
        | dead => cases hne' rfl
        | cs s =>
          fin_cases s <;> cases bu <;> cases bv <;> simp [RNWElem.parity] at hbu hbv <;>
            first | rfl | exact absurd rfl hne'
        | csPair s p =>
          fin_cases s <;> cases p <;> cases bu <;> cases bv <;> simp [RNWElem.parity] at hbu hbv <;>
            first | rfl | exact absurd rfl hne'
      | csPair r p =>
        fin_cases r <;> cases p <;> cases y with
        | dead => cases hne' rfl
        | cs s =>
          fin_cases s <;> cases bu <;> cases bv <;> simp [RNWElem.parity] at hbu hbv <;>
            first | rfl | exact absurd rfl hne'
        | csPair s q => cases hne' rfl
    rw [hmul_par _ _ hne _ _ ihu' ihv']
    congr 1
    change xor (decide (u.length % 2 = 1)) (decide (v.length % 2 = 1)) =
      decide ((u ++ v).length % 2 = 1)
    rw [List.length_append]
    by_cases h1 : u.length % 2 = 1 <;> by_cases h2 : v.length % 2 = 1 <;> simp [h1, h2] <;> omega

/-- `rnwExtAlgebra` recognizes `remarkNotWeaklyLang` via `rnwExtHom`. -/
theorem rnwExtHom_recognizes :
    RecognizesVia rnwExtAlgebra rnwExtHom remarkNotWeaklyLang := by
  refine ⟨fun w hw => ?_, { .cs 0, .csPair 0 false }, fun w => ?_⟩
  · obtain ⟨bs, _, rfl⟩ := (remarkNotWeaklyLang_mem_iff w).mp hw
    have : smPairWord 1 2 bs ∈ smLang 1 2 := (smLang_mem_iff 1 2 _).mpr ⟨bs, rfl⟩
    exact (smLang_isVPL (k := 1) (l := 2) (by omega) (by omega)).wellMatched this
  · constructor
    · intro hw
      obtain ⟨bs, hpar, hEq⟩ := (remarkNotWeaklyLang_mem_iff w.val).mp hw
      cases bs with
      | nil =>
        have hw1 : w = 1 := WellMatchedWord.ext hEq
        rw [hw1, map_one]; exact Set.mem_insert _ _
      | cons b rest =>
        have hw_eq : w = ⟨List.replicate (0 : Fin 2).val .c ++ smPairWord 1 2 (b :: rest),
            by simpa [hEq] using w.prop⟩ := WellMatchedWord.ext (by simpa using hEq)
        rw [hw_eq, rnwExtHom_toFunR_pair (b :: rest) (List.cons_ne_nil _ _) 0 _]
        have hfalse : decide ((b :: rest).count false % 2 = 1) = false := by
          have : (b :: rest).count false % 2 ≠ 1 := by omega
          simp [this]
        rw [hfalse]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hmem
      have hsm : (smExtHom 1 2).toFunR w ∈ ({ SMElem.cs 0, SMElem.csPair 0 } : Set (SMElem 1)) := by
        rw [← rnwEraseParity_toFunR]
        rcases hmem with h0 | hp
        · rw [h0]; exact Set.mem_insert _ _
        · rw [Set.mem_singleton_iff.mp hp]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      have hw_sm : w.val ∈ smLang 1 2 := by
        obtain ⟨_, F, hF⟩ := example_L2_recognizes_sm12
        -- Directly check: `smExtHom 1 2` accepts exactly `{cs 0, csPair 0}`.
        have hnil_mem : (1 : WellMatchedWord smVPAlphabet).val ∈ smLang 1 2 :=
          (smLang_mem_iff 1 2 _).mpr ⟨[], rfl⟩
        have h0F : SMElem.cs 0 ∈ F := by
          have := (hF 1).mp hnil_mem; rwa [map_one] at this
        have hab_wm : WellMatched smVPAlphabet [.a, .b1] := by
          simpa using @WellMatched.wrap _ smVPAlphabet .a .b1 [] rfl rfl .nil
        have hab_mem : ([SMAlphabet.a, .b1] : List SMAlphabet) ∈ smLang 1 2 :=
          (smLang_mem_iff 1 2 _).mpr ⟨[true], by simp [smPairWord_eq, smLeftBlock_eq]⟩
        have hpF : SMElem.csPair 0 ∈ F := by
          have h1 := (hF ⟨[.a, .b1], hab_wm⟩).mp hab_mem
          have h2 : (smExtHom 1 2).toFunR ⟨[.a, .b1], hab_wm⟩ = .csPair 0 := by
            have ha : smVPAlphabet.IsCall .a := rfl
            have hb1 : smVPAlphabet.IsRet .b1 := rfl
            have hcr : (⟨[.a, .b1], hab_wm⟩ : WellMatchedWord smVPAlphabet) =
                (Context.ofCallRet ha hb1).apply 1 :=
              WellMatchedWord.ext (by rw [Context.ofCallRet_apply]; rfl)
            rw [hcr, ← (smExtHom 1 2).map_apply, map_one]
            have ho : ((smExtHom 1 2).toFunO (Context.ofCallRet ha hb1)).1 = opSM 1 0 :=
              smExtHom_callRet_b1 1 2 ha hb1
            rw [ho]; rfl
          rwa [h2] at h1
        apply (hF w).mpr
        rcases hsm with h0 | hp
        · rwa [h0]
        · rw [Set.mem_singleton_iff.mp hp]; exact hpF
      obtain ⟨bs, hEq⟩ := (smLang_mem_iff 1 2 w.val).mp hw_sm
      have hne : rnwExtHom.toFunR w ≠ .dead := by
        rcases hmem with h0 | hp
        · rw [h0]; decide
        · rw [Set.mem_singleton_iff.mp hp]; decide
      have hpar := rnwExtHom_parity w hne
      have heven : w.val.length % 2 = 0 := by
        rcases hmem with h0 | hp
        · rw [h0] at hpar; simp [RNWElem.parity] at hpar; omega
        · rw [Set.mem_singleton_iff.mp hp] at hpar; simp [RNWElem.parity] at hpar; omega
      rw [hEq, smPairWord_12_length_mod_two] at heven
      exact (remarkNotWeaklyLang_mem_iff w.val).mpr ⟨bs, heven, hEq⟩

/-- `remarkNotWeaklyLang` is a visibly pushdown language. -/
theorem remarkNotWeaklyLang_isVPL : IsVPL smVPAlphabet remarkNotWeaklyLang :=
  isVPL_iff_recognizedByFiniteExtAlgebra.mpr
    ⟨RNWElem, inferInstance, inferInstance, inferInstance, rnwExtAlgebra,
      rnwExtHom, rnwExtHom_recognizes⟩

/-- `remarkNotWeaklyLang` is weakly length-synchronous (`longversion.tex:4326`). -/
theorem remarkNotWeaklyLang_wls :
    IsWeaklyLengthSynchronousVPL smVPAlphabet remarkNotWeaklyLang := by
  unfold remarkNotWeaklyLang
  rw [vertVPGrammar_weaklyLengthSynchronous_iff remarkNotWeaklyGrammar remarkNotWeaklyLang_isVPL]
  have hsub : remarkNotWeaklyGrammar.contexts ⊆ (smGrammar 1 2).contexts := by
    intro c hc
    rcases rnw_derives_inv hc with ⟨bs, _, hEq⟩ | ⟨bs, T', _, hEq⟩
    · exfalso
      have hEq' : _ = ((smPairWord 1 2 bs).map Symbol.terminal : List (Symbol SMAlphabet Bool)) :=
        hEq
      have hmem : (Symbol.nonterminal false : Symbol SMAlphabet Bool) ∈
          ((smPairWord 1 2 bs).map Symbol.terminal : List (Symbol SMAlphabet Bool)) := by
        rw [← hEq']
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      simp at hmem
    · have hsplit : ∀ {u₁ u₂ v₁ v₂ : List SMAlphabet} {A B : Bool},
          u₁.map Symbol.terminal ++ [.nonterminal A] ++ v₁.map Symbol.terminal =
            u₂.map Symbol.terminal ++ [.nonterminal B] ++ v₂.map Symbol.terminal →
          u₁ = u₂ ∧ v₁ = v₂ := by
        intro u₁ u₂ v₁ v₂ A B h
        induction u₁ generalizing u₂ with
        | nil =>
          cases u₂ with
          | nil =>
            simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq] at h
            exact ⟨rfl, List.map_injective_iff.mpr (fun _ _ e => Symbol.terminal.inj e) h.2⟩
          | cons x u₂' => simp at h
        | cons x u₁' ih =>
          cases u₂ with
          | nil => simp at h
          | cons y u₂' =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq,
              Symbol.terminal.injEq] at h
            obtain ⟨rfl, hrest⟩ := h
            obtain ⟨hu, hv⟩ := ih hrest
            exact ⟨congrArg (x :: ·) hu, hv⟩
      obtain ⟨hL, hR⟩ := hsplit hEq
      exact (smGrammar_contexts_iff 1 2 c).mpr ⟨bs, hL, hR⟩
  intro c₁ hc₁ c₂ hc₂ hd₁ hd₂
  exact smGrammar_contexts_wls (k := 1) (l := 2) (by omega) (by omega)
    c₁ (hsub hc₁) c₂ (hsub hc₂) hd₁ hd₂

/-- `remarkNotWeaklyLang` is not length-synchronous (`longversion.tex:4326`). -/
theorem remarkNotWeaklyLang_not_ls :
    ¬ IsLengthSynchronousVPL smVPAlphabet remarkNotWeaklyLang := by
  unfold remarkNotWeaklyLang
  rw [vertVPGrammar_lengthSynchronous_iff remarkNotWeaklyGrammar remarkNotWeaklyLang_isVPL]
  intro hls
  let c₁ : Context smVPAlphabet :=
    ⟨[.a], [.b1], by simpa using @WellMatched.wrap _ smVPAlphabet .a .b1 [] rfl rfl .nil⟩
  let c₂ : Context smVPAlphabet :=
    ⟨[.a, .c, .a, .c], [.b2, .b2], by
      have h1 : WellMatched smVPAlphabet ([.a] ++ [.c] ++ [.b2]) :=
        .wrap rfl rfl (@WellMatched.int _ smVPAlphabet .c rfl)
      have h2 : WellMatched smVPAlphabet ([.a] ++ ([.c] ++ ([.a] ++ [.c] ++ [.b2])) ++ [.b2]) :=
        .wrap rfl rfl (.append (@WellMatched.int _ smVPAlphabet .c rfl) h1)
      simpa using h2⟩
  have hc₁ : c₁ ∈ remarkNotWeaklyGrammar.contexts := by
    change remarkNotWeaklyGrammar.cfg.Derives [.nonterminal false]
      (c₁.left.map Symbol.terminal ++ [.nonterminal false] ++ c₁.right.map Symbol.terminal)
    simpa [c₁, smLeftBlock_eq] using rnw_derives_open [true] false
  have hc₂ : c₂ ∈ remarkNotWeaklyGrammar.contexts := by
    change remarkNotWeaklyGrammar.cfg.Derives [.nonterminal false]
      (c₂.left.map Symbol.terminal ++ [.nonterminal false] ++ c₂.right.map Symbol.terminal)
    simpa [c₂, smLeftBlock_eq] using rnw_derives_open [false, false] false
  have hd₁ : 0 < c₁.delta := by
    simp [c₁, Context.delta_eq, heightDelta_cons, heightDelta_nil,
      VPAlphabet.letterDelta_eq]
  have hd₂ : 0 < c₂.delta := by
    simp [c₂, Context.delta_eq, heightDelta_cons, heightDelta_nil,
      VPAlphabet.letterDelta_eq]
  have heq := hls c₁ hc₁ c₂ hc₂ hd₁ hd₂
  norm_num [c₁, c₂] at heq

/-- Closure invariant for operators in `rnwExtAlgebra.O`. -/
private def RNWOpInv (g : Function.End RNWElem) : Prop :=
  g .dead = .dead ∧
  (∀ r p, g (.csPair r p) = .dead ∨ ∃ r' p', g (.csPair r p) = .csPair r' p') ∧
  (g = 1 ∨ (∀ r p, g (.csPair r p) = .dead) ∨
    ∃ r₀ : Fin 2, ∀ r p r' p', g (.csPair r p) = .csPair r' p' → r' = r₀)

private theorem rnwExtAlgebra_opInv (g : rnwExtAlgebra.O) : RNWOpInv g.1 := by
  refine Submonoid.closure_induction (motive := fun f _ => RNWOpInv f) ?_ ?_ ?_ g.2
  · rintro f ((⟨r, rfl⟩ | ⟨r, rfl⟩) | (rfl | rfl))
    · cases r with
      | dead => exact ⟨rfl, fun _ _ => Or.inl rfl, Or.inr (Or.inl fun _ _ => rfl)⟩
      | cs i =>
        fin_cases i
        · refine ⟨rfl, fun r p => Or.inr ⟨r, p, one_mul _⟩, Or.inl (funext fun x => one_mul x)⟩
        · refine ⟨rfl, fun r p => ?_, Or.inr (Or.inr ⟨1, fun r p r' p' h => ?_⟩)⟩
          · fin_cases r
            · exact Or.inr ⟨1, p, rfl⟩
            · exact Or.inl rfl
          · fin_cases r
            · cases h; rfl
            · cases h
      | csPair i q =>
        exact ⟨rfl, fun _ _ => Or.inl rfl, Or.inr (Or.inl fun _ _ => rfl)⟩
    · cases r with
      | dead => exact ⟨rfl, fun _ _ => Or.inl rfl, Or.inr (Or.inl fun _ _ => rfl)⟩
      | cs i =>
        fin_cases i
        · refine ⟨rfl, fun r p => Or.inr ⟨r, p, mul_one _⟩, Or.inl (funext fun x => mul_one x)⟩
        · exact ⟨rfl, fun _ _ => Or.inl rfl, Or.inr (Or.inl fun _ _ => rfl)⟩
      | csPair i q =>
        exact ⟨rfl, fun _ _ => Or.inl rfl, Or.inr (Or.inl fun _ _ => rfl)⟩
    · refine ⟨rfl, fun r p => ?_, Or.inr (Or.inr ⟨0, fun r p r' p' h => ?_⟩)⟩
      · fin_cases r
        · exact Or.inr ⟨0, p, rfl⟩
        · exact Or.inl rfl
      · fin_cases r
        · cases h; rfl
        · cases h
    · refine ⟨rfl, fun r p => ?_, Or.inr (Or.inr ⟨0, fun r p r' p' h => ?_⟩)⟩
      · fin_cases r
        · exact Or.inl rfl
        · exact Or.inr ⟨0, !p, rfl⟩
      · fin_cases r
        · cases h
        · cases h; rfl
  · exact ⟨rfl, fun r p => Or.inr ⟨r, p, rfl⟩, Or.inl rfl⟩
  · intro f₁ f₂ _ _ ⟨hd1, hp1, hc1⟩ ⟨hd2, hp2, hc2⟩
    refine ⟨by change f₁ (f₂ .dead) = .dead; rw [hd2, hd1], fun r p => ?_, ?_⟩
    · change f₁ (f₂ (.csPair r p)) = .dead ∨ ∃ r' p', f₁ (f₂ (.csPair r p)) = .csPair r' p'
      rcases hp2 r p with hdead | ⟨r', p', heq⟩
      · rw [hdead, hd1]; exact Or.inl rfl
      · rw [heq]; exact hp1 r' p'
    · rcases hc1 with rfl | hkill1 | ⟨r₀, hr₀⟩
      · simpa using hc2
      · right; left; intro r p
        change f₁ (f₂ (.csPair r p)) = .dead
        rcases hp2 r p with hdead | ⟨r', p', heq⟩
        · rw [hdead, hd1]
        · rw [heq]; exact hkill1 r' p'
      · right; right; refine ⟨r₀, fun r p r' p' h => ?_⟩
        change f₁ (f₂ (.csPair r p)) = .csPair r' p' at h
        rcases hp2 r p with hdead | ⟨r₁, p₁, heq⟩
        · rw [hdead, hd1] at h; cases h
        · rw [heq] at h; exact hr₀ r₁ p₁ r' p' h

/-- Every parity-preserving operator in `rnwExtAlgebra.O` satisfies `g ^ 3 = g ^ 4`. -/
private theorem rnw_pow3_eq_pow4 {g : rnwExtAlgebra.O}
    (hpar : ∀ x : RNWElem, g.1 x ≠ .dead → RNWElem.parity (g.1 x) = RNWElem.parity x) :
    g ^ 3 = g ^ 4 := by
  obtain ⟨hd, hp, hc⟩ := rnwExtAlgebra_opInv g
  have hcp3 : ∀ r p, (g.1 ^ 3) (.csPair r p) = (g.1 ^ 2) (.csPair r p) := by
    intro r p
    rcases hc with hid | hkill | ⟨r₀, hr₀⟩
    · simp [hid]
    · have h1 : g.1 (.csPair r p) = .dead := hkill r p
      change g.1 (g.1 (g.1 (.csPair r p))) = g.1 (g.1 (.csPair r p))
      rw [h1, hd, hd]
    · change g.1 (g.1 (g.1 (.csPair r p))) = g.1 (g.1 (.csPair r p))
      rcases hp r p with h1 | ⟨r₁, p₁, h1⟩
      · rw [h1, hd, hd]
      · have hr1 : r₁ = r₀ := hr₀ r p r₁ p₁ h1
        subst r₁
        rw [h1]
        rcases hp r₀ p₁ with h2 | ⟨r₂, p₂, h2⟩
        · rw [h2, hd]
        · have hr2 : r₂ = r₀ := hr₀ r₀ p₁ r₂ p₂ h2
          subst r₂
          have hpeq : p₂ = p₁ := by
            have := hpar (.csPair r₀ p₁) (by rw [h2]; intro h; cases h)
            rw [h2] at this
            simp only [RNWElem.parity, Option.some.injEq] at this
            cases p₁ <;> cases p₂ <;> fin_cases r₀ <;> simp at this <;> rfl
          subst hpeq
          rw [h2, h2]
  apply Subtype.ext
  funext x
  change (g.1 ^ 3) x = (g.1 ^ 4) x
  cases x with
  | dead =>
    change g.1 (g.1 (g.1 .dead)) = g.1 (g.1 (g.1 (g.1 .dead)))
    rw [hd, hd, hd, hd]
  | csPair r p =>
    have h := hcp3 r p
    change g.1 ((g.1 ^ 2) (.csPair r p)) = (g.1 ^ 2) (.csPair r p) at h
    change g.1 ((g.1 ^ 2) (.csPair r p)) = g.1 (g.1 ((g.1 ^ 2) (.csPair r p)))
    rw [h]; exact h.symm
  | cs r =>
    change g.1 (g.1 (g.1 (.cs r))) = g.1 (g.1 (g.1 (g.1 (.cs r))))
    cases hgx : g.1 (.cs r) with
    | dead => rw [hd, hd, hd]
    | cs r' =>
      have hrr : r' = r := by
        have := hpar (.cs r) (by rw [hgx]; intro h; cases h)
        rw [hgx] at this
        fin_cases r <;> fin_cases r' <;> simp [RNWElem.parity] at this <;> rfl
      subst hrr
      rw [hgx, hgx, hgx]
    | csPair r' p' =>
      exact (hcp3 r' p').symm

/-- Every non-dead element of `RNWElem` lies in the image of `rnwExtHom.toFunR`. -/
private theorem rnwExtHom_surj_nondead {x : RNWElem} (hx : x ≠ .dead) :
    ∃ w : WellMatchedWord smVPAlphabet, rnwExtHom.toFunR w = x := by
  have hwm_c : WellMatched smVPAlphabet [.c] := @WellMatched.int _ smVPAlphabet .c rfl
  have hwm_ab1 : WellMatched smVPAlphabet (smPairWord 1 2 [true]) := by
    have : smPairWord 1 2 [true] ∈ smLang 1 2 := (smLang_mem_iff 1 2 _).mpr ⟨[true], rfl⟩
    exact (smLang_isVPL (k := 1) (l := 2) (by omega) (by omega)).wellMatched this
  have hwm_acb2 : WellMatched smVPAlphabet (smPairWord 1 2 [false]) := by
    have : smPairWord 1 2 [false] ∈ smLang 1 2 := (smLang_mem_iff 1 2 _).mpr ⟨[false], rfl⟩
    exact (smLang_isVPL (k := 1) (l := 2) (by omega) (by omega)).wellMatched this
  cases x with
  | dead => exact absurd rfl hx
  | cs r =>
    fin_cases r
    · exact ⟨1, map_one _⟩
    · exact ⟨⟨[.c], hwm_c⟩, rnwExtHom_int rfl⟩
  | csPair r p =>
    cases p
    · refine ⟨⟨List.replicate r.val .c ++ smPairWord 1 2 [true], ?_⟩, ?_⟩
      · fin_cases r
        · simpa using hwm_ab1
        · exact .append hwm_c hwm_ab1
      · simpa using rnwExtHom_toFunR_pair [true] (by simp) r _
    · refine ⟨⟨List.replicate r.val .c ++ smPairWord 1 2 [false], ?_⟩, ?_⟩
      · fin_cases r
        · simpa using hwm_acb2
        · exact .append hwm_c hwm_acb2
      · simpa using rnwExtHom_toFunR_pair [false] (by simp) r _

/-- `remarkNotWeaklyLang` has a quasi-aperiodic syntactic morphism (`longversion.tex:4327`). -/
theorem remarkNotWeaklyLang_quasiAperiodic :
    IsQuasiAperiodicVPL smVPAlphabet remarkNotWeaklyLang := by
  rw [← quasiCounterfree_iff_isQuasiAperiodicVPL remarkNotWeaklyLang_isVPL]
  intro σ
  by_cases heven : (σ.left.length + σ.right.length) % 2 = 0
  · left
    refine ⟨3, ?_⟩
    have hpar : ∀ x : RNWElem, (rnwExtHom.toFunO σ).1 x ≠ .dead →
        RNWElem.parity ((rnwExtHom.toFunO σ).1 x) = RNWElem.parity x := by
      intro x hx
      have hx_ne : x ≠ .dead := fun h => by
        subst h; exact hx (rnwExtAlgebra_opInv (rnwExtHom.toFunO σ)).1
      obtain ⟨w, rfl⟩ := rnwExtHom_surj_nondead hx_ne
      rw [rnwExtHom.map_apply] at hx ⊢
      rw [rnwExtHom_parity _ hx, rnwExtHom_parity _ hx_ne]
      congr 1
      simp only [Context.apply_val, List.length_append]
      by_cases h : w.val.length % 2 = 1 <;> simp [h] <;> omega
    have hpow := rnw_pow3_eq_pow4 hpar
    intro χ w
    obtain ⟨_, F, hF⟩ := rnwExtHom_recognizes
    rw [hF, hF, ← rnwExtHom.map_apply, ← rnwExtHom.map_apply, map_mul, map_mul,
      map_pow, map_pow, hpow]
  · by_cases hτ : ∃ τ : Context smVPAlphabet,
        τ.left.length = σ.left.length ∧ τ.right.length = σ.right.length ∧
        contextEquiv smVPAlphabet remarkNotWeaklyLang τ (σ * σ)
    · left
      refine ⟨2, ?_⟩
      obtain ⟨τ, hτL, hτR, hτeq⟩ := hτ
      have hnever : ∀ (χ : Context smVPAlphabet) (w : WellMatchedWord smVPAlphabet),
          ((χ * (σ ^ 2)).apply w).val ∉ remarkNotWeaklyLang := by
        intro χ w hmem
        have hmem' : ((χ * τ).apply w).val ∈ remarkNotWeaklyLang :=
          (hτeq χ w).mpr (by simpa [sq] using hmem)
        have h1 := remarkNotWeaklyLang_even_length hmem
        have h2 := remarkNotWeaklyLang_even_length hmem'
        simp only [Context.apply_val, Context.mul_left, Context.mul_right, sq,
          List.length_append, hτL, hτR] at h1 h2
        omega
      intro χ w
      constructor
      · intro h; exact absurd h (hnever χ w)
      · intro h
        have h3 : χ * (σ ^ 3) = (χ * σ) * (σ ^ 2) := by
          rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, mul_assoc]
        rw [h3] at h
        exact absurd h (hnever (χ * σ) w)
    · right
      intro τ hL hR hEq
      exact hτ ⟨τ, hL, hR, hEq⟩

/-- Splitting lemma for `VerifMem` around any non-padding letter `some b`. -/
theorem verifMem_append_some_iff {β : Type*} {P : ℕ → β → Prop}
    {u v : List (Option β)} (b : β) :
    VerifMem P (u ++ [some b] ++ v) ↔ VerifMem P (u ++ [some b]) ∧ VerifMem P v := by
  constructor
  · intro h
    generalize heq : u ++ [some b] ++ v = full at h
    induction h generalizing u with
    | nil => simp at heq
    | @cons k c rest hPkc hrest ih =>
      by_cases hlt : u.length < k
      · have hget := congrArg (fun l : List (Option β) => l[u.length]?) heq
        have hL : (u ++ [some b] ++ v)[u.length]? = some (some b) := by
          rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.singleton_append, List.getElem?_cons_zero]
        have hR : (List.replicate k none ++ [some c] ++ rest)[u.length]? = some none := by
          rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate]
          simp only [hlt, ↓reduceIte]
        rw [hL, hR] at hget; cases hget
      · by_cases heql : u.length = k
        · have hu_rep : u = List.replicate k none := by
            have h1 := congrArg (List.take k) heq
            rw [List.append_assoc, List.take_left' (by simp [heql]), List.append_assoc,
              List.take_left' (by simp)] at h1
            exact h1
          subst hu_rep
          simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append,
            List.nil_append, List.cons.injEq, Option.some.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨by simpa using VerifMem.cons k b hPkc VerifMem.nil, hrest⟩
        · have hgt : k < u.length := by omega
          have hu_sp : u = List.replicate k none ++ [some c] ++ u.drop (k + 1) := by
            have h1 := congrArg (List.take (k + 1)) heq
            have hL : (u ++ [some b] ++ v).take (k + 1) = u.take (k + 1) := by
              rw [List.append_assoc, List.take_append_of_le_length (by omega)]
            have hR : (List.replicate k none ++ [some c] ++ rest).take (k + 1) =
                List.replicate k none ++ [some c] := by
              rw [List.take_left' (by simp)]
            rw [hL, hR] at h1
            conv_lhs => rw [← List.take_append_drop (k + 1) u, h1]
          have hrest_eq : u.drop (k + 1) ++ [some b] ++ v = rest := by
            rw [hu_sp] at heq
            simp only [List.append_assoc] at heq
            have h1 := List.append_cancel_left heq
            simpa [List.append_assoc] using List.append_cancel_left h1
          obtain ⟨h1, h2⟩ := ih hrest_eq
          exact ⟨by rw [hu_sp]; simpa [List.append_assoc] using VerifMem.cons k c hPkc h1, h2⟩
  · rintro ⟨hu, hv⟩; exact hu.append hv

/-- **Remark `remark not weakly`** (`longversion.tex:4310–4363`): $K$ = `remarkNotWeaklyLang` is a
weakly length-synchronous, non-length-synchronous, quasi-aperiodic VPL possessing a
$\varphi_K(K)$-reachable element $e \in O_K$ whose vertical evaluation language
$\mathcal{E}_{\psi_K, e}$ does NOT have a quasi-aperiodic syntactic morphism. -/
theorem remark_not_weakly :
    IsVPL smVPAlphabet remarkNotWeaklyLang ∧
    IsWeaklyLengthSynchronousVPL smVPAlphabet remarkNotWeaklyLang ∧
    ¬ IsLengthSynchronousVPL smVPAlphabet remarkNotWeaklyLang ∧
    IsQuasiAperiodicVPL smVPAlphabet remarkNotWeaklyLang ∧
    ∃ e : (syntacticExtAlgebra smVPAlphabet remarkNotWeaklyLang).O,
      IsReachableO (syntacticExtAlgebra smVPAlphabet remarkNotWeaklyLang)
        (syntacticAccept smVPAlphabet remarkNotWeaklyLang) e ∧
      ¬ IsQuasiAperiodicMonoidHom
        (evalVertLang smVPAlphabet remarkNotWeaklyLang e).homSyntacticMonoid := by
  refine ⟨remarkNotWeaklyLang_isVPL, remarkNotWeaklyLang_wls, remarkNotWeaklyLang_not_ls,
    remarkNotWeaklyLang_quasiAperiodic, ?_⟩
  let K := remarkNotWeaklyLang
  let ψ := (syntacticHom smVPAlphabet K).toFunO
  let c₀ : Context smVPAlphabet :=
    ⟨[.a], [.b1], by simpa using @WellMatched.wrap _ smVPAlphabet .a .b1 [] rfl rfl .nil⟩
  let c₁ : Context smVPAlphabet :=
    ⟨[.a, .c], [.b2], by
      simpa using @WellMatched.wrap _ smVPAlphabet .a .b2 [.c] rfl rfl
        (@WellMatched.int _ smVPAlphabet .c rfl)⟩
  let e₀ := ψ c₀
  let e₁ := ψ c₁
  have hrnw_eq : ∀ d₁ d₂ : Context smVPAlphabet,
      rnwExtHom.toFunO d₁ = rnwExtHom.toFunO d₂ → ψ d₁ = ψ d₂ := by
    intro d₁ d₂ h
    rw [← contextEquiv_iff_syntacticHom_eq]
    intro χ w
    obtain ⟨_, F, hF⟩ := rnwExtHom_recognizes
    rw [hF, hF, ← rnwExtHom.map_apply, ← rnwExtHom.map_apply, map_mul, map_mul, h]
  have hrnw_c₀ : (rnwExtHom.toFunO c₀).1 = opRNW1 := by
    have hc₀ : c₀ = Context.ofCallRet (V := smVPAlphabet) (a := .a) (b := .b1) rfl rfl :=
      Context.ext rfl rfl
    rw [hc₀]
    exact rnwExtHom_callRet_b1 rfl rfl
  have hrnw_c₁ : (rnwExtHom.toFunO c₁).1 = opRNW2 * leftMul (RNWElem.cs 1) := by
    have hc₁ : c₁ = Context.ofCallRet (V := smVPAlphabet) (a := .a) (b := .b2) rfl rfl *
        Context.ofLeft ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩ :=
      Context.ext rfl rfl
    rw [hc₁, map_mul]
    have h2 : (rnwExtHom.toFunO (Context.ofLeft ⟨[.c],
        @WellMatched.int _ smVPAlphabet .c rfl⟩)).1 = leftMul (RNWElem.cs 1) := by
      rw [rnwExtHom.map_leftMul]
      change leftMul (rnwExtHom.toFunR ⟨[.c], @WellMatched.int _ smVPAlphabet .c rfl⟩) = _
      rw [rnwExtHom_int rfl]
    change (rnwExtHom.toFunO _).1 * (rnwExtHom.toFunO _).1 = _
    rw [rnwExtHom_callRet_b2 rfl rfl, h2]
  have he00 : e₀ * e₀ = e₀ := by
    change ψ c₀ * ψ c₀ = ψ c₀; rw [← map_mul]
    apply hrnw_eq; apply Subtype.ext; rw [map_mul]
    change (rnwExtHom.toFunO c₀).1 * (rnwExtHom.toFunO c₀).1 = (rnwExtHom.toFunO c₀).1
    rw [hrnw_c₀]; funext x
    cases x with
    | dead => rfl
    | cs r => fin_cases r <;> rfl
    | csPair r p => fin_cases r <;> cases p <;> rfl
  have he01 : e₀ * e₁ = e₁ := by
    change ψ c₀ * ψ c₁ = ψ c₁; rw [← map_mul]
    apply hrnw_eq; apply Subtype.ext; rw [map_mul]
    change (rnwExtHom.toFunO c₀).1 * (rnwExtHom.toFunO c₁).1 = (rnwExtHom.toFunO c₁).1
    rw [hrnw_c₀, hrnw_c₁]; funext x
    cases x with
    | dead => rfl
    | cs r => fin_cases r <;> rfl
    | csPair r p => fin_cases r <;> cases p <;> rfl
  have he10 : e₁ * e₀ = e₁ := by
    change ψ c₁ * ψ c₀ = ψ c₁; rw [← map_mul]
    apply hrnw_eq; apply Subtype.ext; rw [map_mul]
    change (rnwExtHom.toFunO c₁).1 * (rnwExtHom.toFunO c₀).1 = (rnwExtHom.toFunO c₁).1
    rw [hrnw_c₀, hrnw_c₁]; funext x
    cases x with
    | dead => rfl
    | cs r => fin_cases r <;> rfl
    | csPair r p => fin_cases r <;> cases p <;> rfl
  have he11 : e₁ * e₁ = e₀ := by
    change ψ c₁ * ψ c₁ = ψ c₀; rw [← map_mul]
    apply hrnw_eq; apply Subtype.ext; rw [map_mul]
    change (rnwExtHom.toFunO c₁).1 * (rnwExtHom.toFunO c₁).1 = (rnwExtHom.toFunO c₀).1
    rw [hrnw_c₀, hrnw_c₁]; funext x
    cases x with
    | dead => rfl
    | cs r => fin_cases r <;> rfl
    | csPair r p => fin_cases r <;> cases p <;> rfl
  have hene : e₀ ≠ e₁ := by
    intro h
    have heqv := contextEquiv_iff_syntacticHom_eq.mpr h 1 1
    have h0 : ((1 * c₀).apply 1).val ∈ K :=
      (remarkNotWeaklyLang_mem_iff _).mpr ⟨[true], rfl, by simp [c₀, smPairWord_eq, smLeftBlock_eq]⟩
    have h1 : ((1 * c₁).apply 1).val ∈ K := heqv.mp h0
    have hev := remarkNotWeaklyLang_even_length h1
    simp [c₁] at hev
  have he₀_reach : IsReachableO (syntacticExtAlgebra smVPAlphabet K)
      (syntacticAccept smVPAlphabet K) e₀ := by
    refine ⟨(syntacticHom smVPAlphabet K).toFunR 1, 1, ?_⟩
    change ((syntacticHom smVPAlphabet K).toFunO c₀).1 ((syntacticHom smVPAlphabet K).toFunR 1) ∈
      syntacticAccept smVPAlphabet K
    rw [(syntacticHom smVPAlphabet K).map_apply]
    refine ⟨c₀.apply 1, ?_, rfl⟩
    exact (remarkNotWeaklyLang_mem_iff _).mpr ⟨[true], rfl, by simp [c₀, smPairWord_eq,
      smLeftBlock_eq]⟩
  refine ⟨e₀, he₀_reach, ?_⟩
  intro hqa
  have hc0_pos : 0 < c₀.delta := by
    rw [Context.delta_eq]; simp [c₀, VPAlphabet.letterDelta_eq]
  have hc1_pos : 0 < c₁.delta := by
    rw [Context.delta_eq]; simp [c₁, VPAlphabet.letterDelta_eq]
  let f₀ : { e : (syntacticExtAlgebra smVPAlphabet K).O //
      ∃ c : Context smVPAlphabet, 0 < c.delta ∧ ψ c = e } := ⟨e₀, c₀, hc0_pos, rfl⟩
  let f₁ : { e : (syntacticExtAlgebra smVPAlphabet K).O //
      ∃ c : Context smVPAlphabet, 0 < c.delta ∧ ψ c = e } := ⟨e₁, c₁, hc1_pos, rfl⟩
  have hP0 : vertPadPred smVPAlphabet K 0 f₀ := ⟨c₀, rfl, hc0_pos, rfl⟩
  have hP1 : vertPadPred smVPAlphabet K 1 f₁ := ⟨c₁, rfl, hc1_pos, rfl⟩
  let K_eval := evalVertLang smVPAlphabet K e₀
  let h := K_eval.homSyntacticMonoid
  let w₀ : List (EvalVertAlpha smVPAlphabet K) := [some f₀, some f₀, some f₀]
  let w₁ : List (EvalVertAlpha smVPAlphabet K) := [some f₀, none, some f₁]
  have hvm_split : ∀ (u : List (EvalVertAlpha smVPAlphabet K)) (b : { e // ∃ c, 0 < c.delta ∧
    ψ c = e }),
      VerifMem (vertPadPred smVPAlphabet K) (u ++ [some b]) →
      ∀ (x y : List (EvalVertAlpha smVPAlphabet K)),
        VerifMem (vertPadPred smVPAlphabet K) (x ++ ([some f₀] ++ u ++ [some b]) ++ y) ↔
          VerifMem (vertPadPred smVPAlphabet K) (x ++ [some f₀]) ∧
          VerifMem (vertPadPred smVPAlphabet K) y := by
    intro u b hub x y
    have h1 : x ++ ([some f₀] ++ u ++ [some b]) ++ y =
        (x ++ [some f₀]) ++ ((u ++ [some b]) ++ y) := by simp [List.append_assoc]
    rw [h1, verifMem_append_some_iff]
    refine and_congr_right fun _ => ?_
    rw [verifMem_append_some_iff]
    exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨hub, hy⟩⟩
  have hvm_b0 : VerifMem (vertPadPred smVPAlphabet K) ([some f₀] ++ [some f₀]) :=
    (VerifMem.cons 0 f₀ hP0 VerifMem.nil).append (VerifMem.cons 0 f₀ hP0 VerifMem.nil)
  have hvm_b1 : VerifMem (vertPadPred smVPAlphabet K) ([none] ++ [some f₁]) := by
    simpa using VerifMem.cons 1 f₁ hP1 VerifMem.nil
  have hvm_w0 : ∀ x y, VerifMem (vertPadPred smVPAlphabet K) (x ++ w₀ ++ y) ↔
      VerifMem (vertPadPred smVPAlphabet K) (x ++ [some f₀]) ∧
      VerifMem (vertPadPred smVPAlphabet K) y := hvm_split [some f₀] f₀ hvm_b0
  have hvm_w1 : ∀ x y, VerifMem (vertPadPred smVPAlphabet K) (x ++ w₁ ++ y) ↔
      VerifMem (vertPadPred smVPAlphabet K) (x ++ [some f₀]) ∧
      VerifMem (vertPadPred smVPAlphabet K) y := hvm_split [none] f₁ hvm_b1
  have hvm_w00 : ∀ x y, VerifMem (vertPadPred smVPAlphabet K) (x ++ (w₀ ++ w₀) ++ y) ↔
      VerifMem (vertPadPred smVPAlphabet K) (x ++ [some f₀]) ∧
      VerifMem (vertPadPred smVPAlphabet K) y := by
    have h := hvm_split ([some f₀, some f₀, some f₀, some f₀]) f₀
      (hvm_b0.append ((VerifMem.cons 0 f₀ hP0 VerifMem.nil).append hvm_b0))
    simpa [w₀] using h
  have hvm_w01 : ∀ x y, VerifMem (vertPadPred smVPAlphabet K) (x ++ (w₀ ++ w₁) ++ y) ↔
      VerifMem (vertPadPred smVPAlphabet K) (x ++ [some f₀]) ∧
      VerifMem (vertPadPred smVPAlphabet K) y := by
    have h := hvm_split ([some f₀, some f₀, some f₀, none]) f₁
      (hvm_b0.append ((VerifMem.cons 0 f₀ hP0 VerifMem.nil).append hvm_b1))
    simpa [w₀, w₁] using h
  have hvm_w10 : ∀ x y, VerifMem (vertPadPred smVPAlphabet K) (x ++ (w₁ ++ w₀) ++ y) ↔
      VerifMem (vertPadPred smVPAlphabet K) (x ++ [some f₀]) ∧
      VerifMem (vertPadPred smVPAlphabet K) y := by
    have h := hvm_split ([none, some f₁, some f₀, some f₀]) f₀
      (hvm_b1.append ((VerifMem.cons 0 f₀ hP0 VerifMem.nil).append hvm_b0))
    simpa [w₀, w₁] using h
  have hvm_w11 : ∀ x y, VerifMem (vertPadPred smVPAlphabet K) (x ++ (w₁ ++ w₁) ++ y) ↔
      VerifMem (vertPadPred smVPAlphabet K) (x ++ [some f₀]) ∧
      VerifMem (vertPadPred smVPAlphabet K) y := by
    have h := hvm_split ([none, some f₁, some f₀, none]) f₁
      (hvm_b1.append ((VerifMem.cons 0 f₀ hP0 VerifMem.nil).append hvm_b1))
    simpa [w₀, w₁] using h
  have heval_w0 : evalVertHom smVPAlphabet K (FreeMonoid.ofList w₀) = e₀ := by
    simp only [w₀, FreeMonoid.ofList_cons, FreeMonoid.ofList_nil, map_mul,
      evalVertHom_of, mul_one, f₀, he00]
  have heval_w1 : evalVertHom smVPAlphabet K (FreeMonoid.ofList w₁) = e₁ := by
    simp only [w₁, FreeMonoid.ofList_cons, FreeMonoid.ofList_nil, map_mul,
      evalVertHom_of, mul_one, one_mul, f₀, f₁, he01]
  have hsyn_eq : ∀ u v : List (EvalVertAlpha smVPAlphabet K),
      (∀ x y, VerifMem (vertPadPred smVPAlphabet K) (x ++ u ++ y) ↔
        VerifMem (vertPadPred smVPAlphabet K) (x ++ v ++ y)) →
      evalVertHom smVPAlphabet K (FreeMonoid.ofList u) =
        evalVertHom smVPAlphabet K (FreeMonoid.ofList v) →
      h (FreeMonoid.ofList u) = h (FreeMonoid.ofList v) := by
    intro u v hvm hev
    exact Quotient.sound fun x y => by
      change (x ++ u ++ y ∈ evalVertVerifLang smVPAlphabet K ∧
          evalVertHom smVPAlphabet K (FreeMonoid.ofList (x ++ u ++ y)) = e₀) ↔
        (x ++ v ++ y ∈ evalVertVerifLang smVPAlphabet K ∧
          evalVertHom smVPAlphabet K (FreeMonoid.ofList (x ++ v ++ y)) = e₀)
      simp only [mem_evalVertVerifLang_iff, FreeMonoid.ofList_append, map_mul, hev]
      exact and_congr_left fun _ => hvm x y
  let m₀ := h (FreeMonoid.ofList w₀)
  let m₁ := h (FreeMonoid.ofList w₁)
  have hm00 : m₀ * m₀ = m₀ := by
    change h (FreeMonoid.ofList w₀) * h (FreeMonoid.ofList w₀) = h (FreeMonoid.ofList w₀)
    rw [← map_mul, ← FreeMonoid.ofList_append]
    exact hsyn_eq (w₀ ++ w₀) w₀ (fun x y => (hvm_w00 x y).trans (hvm_w0 x y).symm)
      (by rw [FreeMonoid.ofList_append, map_mul, heval_w0, he00])
  have hm01 : m₀ * m₁ = m₁ := by
    change h (FreeMonoid.ofList w₀) * h (FreeMonoid.ofList w₁) = h (FreeMonoid.ofList w₁)
    rw [← map_mul, ← FreeMonoid.ofList_append]
    exact hsyn_eq (w₀ ++ w₁) w₁ (fun x y => (hvm_w01 x y).trans (hvm_w1 x y).symm)
      (by rw [FreeMonoid.ofList_append, map_mul, heval_w0, heval_w1, he01])
  have hm10 : m₁ * m₀ = m₁ := by
    change h (FreeMonoid.ofList w₁) * h (FreeMonoid.ofList w₀) = h (FreeMonoid.ofList w₁)
    rw [← map_mul, ← FreeMonoid.ofList_append]
    exact hsyn_eq (w₁ ++ w₀) w₁ (fun x y => (hvm_w10 x y).trans (hvm_w1 x y).symm)
      (by rw [FreeMonoid.ofList_append, map_mul, heval_w1, heval_w0, he10])
  have hm11 : m₁ * m₁ = m₀ := by
    change h (FreeMonoid.ofList w₁) * h (FreeMonoid.ofList w₁) = h (FreeMonoid.ofList w₀)
    rw [← map_mul, ← FreeMonoid.ofList_append]
    exact hsyn_eq (w₁ ++ w₁) w₀ (fun x y => (hvm_w11 x y).trans (hvm_w0 x y).symm)
      (by rw [FreeMonoid.ofList_append, map_mul, heval_w1, he11, heval_w0])
  have hmne : m₀ ≠ m₁ := by
    intro hEq
    have hiff := Quotient.exact hEq [] []
    simp only [List.nil_append, List.append_nil] at hiff
    have hw0_in : w₀ ∈ K_eval := by
      refine ⟨?_, heval_w0⟩
      change VerifMem (vertPadPred smVPAlphabet K) w₀
      have := (hvm_w0 [] []).mpr ⟨by simpa using VerifMem.cons 0 f₀ hP0 VerifMem.nil, .nil⟩
      simpa using this
    have hw1_in : w₁ ∈ K_eval := hiff.mp hw0_in
    exact hene (hw1_in.2.symm.trans heval_w1)
  have hgrp : IsGroupSubset ({m₀, m₁} : Set K_eval.SyntacticMonoid) := by
    refine ⟨m₀, Set.mem_insert _ _, ?_, ?_, ?_⟩
    · rintro x (rfl | hx) y (rfl | hy)
      · rw [hm00]; exact Set.mem_insert _ _
      · rw [Set.mem_singleton_iff.mp hy, hm01]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · rw [Set.mem_singleton_iff.mp hx, hm10]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy,
        hm11]; exact Set.mem_insert _ _
    · rintro x (rfl | hx)
      · exact ⟨hm00, hm00⟩
      · rw [Set.mem_singleton_iff.mp hx]; exact ⟨hm01, hm10⟩
    · rintro x (rfl | hx)
      · exact ⟨m₀, Set.mem_insert _ _, hm00, hm00⟩
      · rw [Set.mem_singleton_iff.mp hx]
        exact ⟨m₁, Set.mem_insert_of_mem _ (Set.mem_singleton _), hm11, hm11⟩
  have hsub : ({m₀, m₁} : Set K_eval.SyntacticMonoid) ⊆
      { m | ∃ w : List (EvalVertAlpha smVPAlphabet K), w.length = 3 ∧
        h (FreeMonoid.ofList w) = m } := by
    rintro x (rfl | hx)
    · exact ⟨w₀, rfl, rfl⟩
    · rw [Set.mem_singleton_iff.mp hx]; exact ⟨w₁, rfl, rfl⟩
  exact hmne (hqa 3 {m₀, m₁} hsub hgrp (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

end Papers.arxiv_2302_13116
