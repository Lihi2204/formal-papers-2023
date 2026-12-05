module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.Automata.LTLToNBW
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Executable Polynomial-Time Vardi–Wolper NBW Builder

Provides the concrete flat-table Vardi–Wolper builder `ltlToRawNBW`, proves exact agreement with
`ltlToNBW` whenever the unary budget satisfies `2 ^ φ.size ≤ M`, and establishes deterministic
polynomial-time computability in `(A, P, labelTable, φ)` and unary budget `M`.

## Main definitions

* `Papers.arxiv_2307_05076.ltlToRawNBW`: executable flat-table Vardi–Wolper NBW builder.

## Main results

* `Papers.arxiv_2307_05076.ltlToRawNBW_toNBW`: agreement with `ltlToNBW` for `2 ^ φ.size ≤ M`.
* `Papers.arxiv_2307_05076.computableInPolyTime_ltlToRawNBW`: polynomial-time computability.
-/

namespace Papers.arxiv_2307_05076

open Cslib.Complexity Turing.MultiTapeTM

public section

private lemma fin_val_eq_of_heq {n m : ℕ} {a : Fin n} {b : Fin m}
    (h : n = m) (hab : a ≍ b) : a.val = b.val := by
  cases h; cases hab; rfl

private lemma bool_beq_eq_ite (a b : Bool) : (a == b) = if a then b else !b := by
  cases a <;> cases b <;> rfl

/-! ### Executable Polynomial-Time Builder (`ltlToRawNBW`) -/

private def ltlNBWTransCell (par : (List (ℕ × ℕ × ℕ) × ℕ × ℕ × List (List Bool)) × ℕ × ℕ)
    (q' : ℕ) : Bool :=
  let ast := par.1.1
  let P := par.1.2.1
  let lab := par.1.2.2.2
  let q := par.2.1
  let a := par.2.2
  let m := ast.length
  let mask := q / (m + 1)
  let c := q % (m + 1)
  let mask' := q' / (m + 1)
  let c' := q' % (m + 1)
  propOk ast (fun p => (lab.getD a []).getD (p % P) false) mask &&
    stepOk ast mask mask' && (c' == nextCounter ast mask c)

private def ltlNBWTransRow (par : (List (ℕ × ℕ × ℕ) × ℕ × ℕ × List (List Bool)) × ℕ)
    (a : ℕ) : List Bool :=
  let N := par.1.2.2.1
  (List.range N).map (fun q' => ltlNBWTransCell (par.1, par.2, a) q')

private def ltlNBWTransMat (par : List (ℕ × ℕ × ℕ) × ℕ × ℕ × List (List Bool) × ℕ)
    (q : ℕ) : List (List Bool) :=
  let A := par.2.2.2.2
  (List.range A).map (fun a => ltlNBWTransRow ((par.1, par.2.1, par.2.2.1, par.2.2.2.1), q) a)

/-- Executable Vardi–Wolper NBW builder taking alphabet size `A`, proposition modulus `P`,
labelling table `labelTable`, formula `φ`, and unary budget `M`. -/
def ltlToRawNBW (A P : ℕ) (labelTable : List (List Bool)) (φ : LTL ℕ) (M : ℕ) : RawNBW :=
  let ast := tokensToAst (ltlToTokens φ)
  let m := ast.length
  let N := pow2Bounded m M * (m + 1)
  { numStates := N
    init := (List.range N).map fun q => bitAt (q / (m + 1)) 0 && (q % (m + 1) == 0)
    step := (List.range N).map fun q => ltlNBWTransMat (ast, P, N, labelTable, A) q
    accept := (List.range N).map fun q => q % (m + 1) == m }

theorem ltlToRawNBW_numStates (A P : ℕ) (labelTable : List (List Bool)) (φ : LTL ℕ) (M : ℕ) :
    (ltlToRawNBW A P labelTable φ M).numStates = pow2Bounded φ.size M * (φ.size + 1) := by
  unfold ltlToRawNBW
  dsimp only
  rw [tokensToAst_ltlToTokens, ltlToAst_length]

theorem ltlToRawNBW_toNBW (A P : ℕ) (labelTable : List (List Bool)) (φ : LTL ℕ) {M : ℕ}
    (hM : 2 ^ φ.size ≤ M) :
    (ltlToRawNBW A P labelTable φ M).toNBW A =
      ltlToNBW A (fun a p => (labelTable.getD a.val []).getD (p % P) false) φ := by
  have hast : tokensToAst (ltlToTokens φ) = ltlToAst 0 φ := tokensToAst_ltlToTokens φ
  have hm : (tokensToAst (ltlToTokens φ)).length = φ.size := by rw [hast, ltlToAst_length]
  have hpow : pow2Bounded (tokensToAst (ltlToTokens φ)).length M = 2 ^ φ.size := by
    rw [hm]; exact pow2Bounded_eq_two_pow hM
  have hN : pow2Bounded (tokensToAst (ltlToTokens φ)).length M *
      ((tokensToAst (ltlToTokens φ)).length + 1) = 2 ^ φ.size * (φ.size + 1) := by
    rw [hpow, hm]
  apply NBW.ext
  · change pow2Bounded (tokensToAst (ltlToTokens φ)).length M *
        ((tokensToAst (ltlToTokens φ)).length + 1) = 2 ^ φ.size * (φ.size + 1)
    exact hN
  · refine Function.hfunext
        (by simp [RawNBW.toNBW_numStates, ltlToRawNBW, ltlToNBW_numStates, hN])
        fun q₁ q₂ hq => ?_
    have hval : q₁.val = q₂.val := fin_val_eq_of_heq hN hq
    have hlt : q₂.val < pow2Bounded φ.size M * (φ.size + 1) := by
      rw [← hval, ← hm]; exact q₁.isLt
    rw [heq_eq_eq, RawNBW.toNBW_init, ltlToNBW_init]
    simp only [ltlToRawNBW, List.getD_eq_getElem?_getD,
      List.getElem?_map, hm, hval, List.getElem?_range hlt, Option.map_some, Option.getD_some]
  · refine Function.hfunext
        (by simp [RawNBW.toNBW_numStates, ltlToRawNBW, ltlToNBW_numStates, hN])
        fun q₁ q₂ hq => ?_
    refine Function.hfunext rfl fun a₁ a₂ ha => ?_
    cases eq_of_heq ha
    refine Function.hfunext
      (by simp [RawNBW.toNBW_numStates, ltlToRawNBW, ltlToNBW_numStates, hN])
      fun q₁' q₂' hq' => ?_
    have hv1 : q₁.val = q₂.val := fin_val_eq_of_heq hN hq
    have hv2 : q₁'.val = q₂'.val := fin_val_eq_of_heq hN hq'
    have hlt1 : q₂.val < pow2Bounded φ.size M * (φ.size + 1) := by
      rw [← hv1, ← hm]; exact q₁.isLt
    have hlt2 : q₂'.val < pow2Bounded φ.size M * (φ.size + 1) := by
      rw [← hv2, ← hm]; exact q₁'.isLt
    rw [heq_eq_eq, RawNBW.toNBW_step, ltlToNBW_step]
    simp only [ltlToRawNBW, ltlNBWTransMat, ltlNBWTransRow, ltlNBWTransCell,
      List.getD_eq_getElem?_getD, List.getElem?_map, hast, ltlToAst_length, hv1, hv2,
      List.getElem?_range hlt1, List.getElem?_range a₁.isLt, List.getElem?_range hlt2,
      Option.map_some, Option.getD_some]
  · refine Function.hfunext
        (by simp [RawNBW.toNBW_numStates, ltlToRawNBW, ltlToNBW_numStates, hN])
        fun q₁ q₂ hq => ?_
    have hval : q₁.val = q₂.val := fin_val_eq_of_heq hN hq
    have hlt : q₂.val < pow2Bounded φ.size M * (φ.size + 1) := by
      rw [← hval, ← hm]; exact q₁.isLt
    rw [heq_eq_eq, RawNBW.toNBW_accept, ltlToNBW_accept]
    simp only [ltlToRawNBW, List.getD_eq_getElem?_getD,
      List.getElem?_map, hm, hval, List.getElem?_range hlt, Option.map_some, Option.getD_some]

/-! ### Polynomial-Time Computability Proofs -/

theorem computableInPolyTime_bitAt :
    ComputableInPolyTime (fun p : ℕ × ℕ => bitAt p.1 p.2)
      (encPair encUnary encUnary) encBool := by
  have hdiv2 : ComputableInPolyTime (fun x : ℕ => x / 2) encUnary encUnary :=
    ComputableInPolyTime.unary_div_const 2
  have hiter : ComputableInPolyTime (fun p : ℕ × ℕ => (fun x => x / 2)^[p.2] p.1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.iterate_of_bounded_growth
      (ComputableInPolyTime.snd encUnary encUnary)
      (ComputableInPolyTime.fst encUnary encUnary)
      hdiv2 (growth := 0) (fun x => by
        simp only [encUnary_apply, List.length_replicate, Nat.add_zero]
        exact Nat.div_le_self x 2)
  have hmod2 : ComputableInPolyTime (fun p : ℕ × ℕ => ((fun x => x / 2)^[p.2] p.1) % 2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mod' hiter (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.unary_beq hmod2 (ComputableInPolyTime.const 1)

theorem computableInPolyTime_pow2Bounded :
    ComputableInPolyTime (fun p : ℕ × ℕ => pow2Bounded p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => min (2 * p.2) p.1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.snd encUnary encUnary)).prod
        (ComputableInPolyTime.fst encUnary encUnary))
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => min 1 p.2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.const 1).prod (ComputableInPolyTime.snd encUnary encUnary))
  have hres := ComputableInPolyTime.iterateWith_spec
    (step := fun par st => min (2 * st) par)
    (ComputableInPolyTime.snd encUnary encUnary)
    (ComputableInPolyTime.fst encUnary encUnary)
    hinit hstep
    (fun p _ st => st ≤ p.2)
    (fun p => min_le_right 1 p.2)
    (fun _ _ _ _ _ => min_le_right _ _)
    (size := fun p => (encPair encUnary encUnary p).length)
    PolyBounded.self
    (fun p _ st _ hst => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega)
  exact hres.1

private abbrev eTok : (ℕ × ℕ) ↪ List Bool := encPair encUnary encUnary
private abbrev eNode : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encUnary (encPair encUnary encUnary)
private abbrev eParseSt : (ℕ × List ℕ × List (ℕ × ℕ × ℕ)) ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encList eNode))

private theorem computableInPolyTime_tokensToAstStep :
    ComputableInPolyTime (fun p : (ℕ × List ℕ × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ) =>
      tokensToAstStep p.1 p.2) (encPair eParseSt eTok) eParseSt := by
  let eIn := encPair eParseSt eTok
  have hst := ComputableInPolyTime.fst eParseSt eTok
  have htok := ComputableInPolyTime.snd eParseSt eTok
  have hpos0 := (ComputableInPolyTime.fst encUnary _).comp hst
  have hrest := (ComputableInPolyTime.snd encUnary _).comp hst
  have hstk := (ComputableInPolyTime.fst (encList encUnary) (encList eNode)).comp hrest
  have hacc := (ComputableInPolyTime.snd (encList encUnary) (encList eNode)).comp hrest
  have htag := (ComputableInPolyTime.fst encUnary encUnary).comp htok
  have hpay := (ComputableInPolyTime.snd encUnary encUnary).comp htok
  have hpos := ComputableInPolyTime.unary_sub' hpos0 (ComputableInPolyTime.const 1)
  have hpos1 := ComputableInPolyTime.unary_add' hpos (ComputableInPolyTime.const 1)
  have hstkPush := (ComputableInPolyTime.cons encUnary).comp (hpos1.prod hstk)
  have hstkTail := (ComputableInPolyTime.listTail encUnary).comp hstk
  have hstkHead := (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp
    hstk
  have hconsAcc := fun (n : _ → ℕ × ℕ × ℕ) (hn : ComputableInPolyTime n eIn eNode) =>
    (ComputableInPolyTime.cons eNode).comp (hn.prod hacc)
  have hb0 := hpos.prod (hstkPush.prod (hconsAcc _ (ComputableInPolyTime.const (0, 0, 0))))
  have hb1 := hpos.prod (hstkPush.prod
    (hconsAcc _ ((ComputableInPolyTime.const 1).prod (hpay.prod (ComputableInPolyTime.const 0)))))
  have hb2 := hpos.prod (hstk.prod
    (hconsAcc _ ((ComputableInPolyTime.const 2).prod (hpos1.prod (ComputableInPolyTime.const 0)))))
  have hb3 := hpos.prod (hstkTail.prod
    (hconsAcc _ ((ComputableInPolyTime.const 3).prod (hpos1.prod hstkHead))))
  have hb4 := hpos.prod (hstk.prod
    (hconsAcc _ ((ComputableInPolyTime.const 4).prod (hpos1.prod (ComputableInPolyTime.const 0)))))
  have hb5 := hpos.prod (hstkTail.prod
    (hconsAcc _ ((ComputableInPolyTime.const 5).prod (hpos1.prod hstkHead))))
  exact ComputableInPolyTime.ite (encMid := eParseSt)
    (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 0)) hb0
    (ComputableInPolyTime.ite (encMid := eParseSt)
      (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 1)) hb1
      (ComputableInPolyTime.ite (encMid := eParseSt)
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 2)) hb2
        (ComputableInPolyTime.ite (encMid := eParseSt)
          (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 3)) hb3
          (ComputableInPolyTime.ite (encMid := eParseSt)
            (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 4)) hb4 hb5))))

private theorem computableInPolyTime_tokensToAst :
    ComputableInPolyTime tokensToAst (encList eTok) (encList eNode) := by
  have hrev : ComputableInPolyTime (fun l : List (ℕ × ℕ) => l.reverse)
      (encList eTok) (encList eTok) := ComputableInPolyTime.listReverse eTok
  have hlen : ComputableInPolyTime (fun l : List (ℕ × ℕ) => l.length)
      (encList eTok) encUnary := ComputableInPolyTime.length_list eTok
  have hinit : ComputableInPolyTime
      (fun l : List (ℕ × ℕ) => (l.length, ([] : List ℕ), ([] : List (ℕ × ℕ × ℕ))))
      (encList eTok) eParseSt :=
    hlen.prod ((ComputableInPolyTime.const []).prod (ComputableInPolyTime.const []))
  let inv : List (ℕ × ℕ) → List (ℕ × ℕ) → (ℕ × List ℕ × List (ℕ × ℕ × ℕ)) → Prop :=
    fun toks consumed st =>
      let B := (encList eTok toks).length
      st.1 ≤ B ∧ st.2.1.length ≤ consumed.length ∧ st.2.2.length ≤ consumed.length ∧
      (∀ x ∈ st.2.1, x ≤ B) ∧
      (∀ t ∈ st.2.2, t.1 ≤ 5 ∧ t.2.1 ≤ B ∧ t.2.2 ≤ B)
  have hfold := ComputableInPolyTime.foldl_spec hrev hinit computableInPolyTime_tokensToAstStep
    inv
    (fun toks =>
      ⟨SizedListEncoding.length_le (encA := eTok) (encL := encList eTok) toks,
        le_rfl, le_rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩)
    (fun toks consumed st tok hpref hst => by
      obtain ⟨hpos, hstkL, haccL, hstkB, haccB⟩ := hst
      have hmemRev : tok ∈ toks.reverse := hpref.subset (by simp)
      have hmem : tok ∈ toks := List.mem_reverse.mp hmemRev
      have htokLen : (eTok tok).length ≤ (encList eTok toks).length :=
        SizedListEncoding.length_elem_le (encA := eTok) (encL := encList eTok) toks tok hmem
      have hpayLe : tok.2 ≤ (encList eTok toks).length := by
        dsimp only [eTok] at htokLen ⊢
        rw [length_encPair, encUnary_apply, List.length_replicate,
          encUnary_apply, List.length_replicate] at htokLen
        omega
      have hpos1Le : st.1 - 1 + 1 ≤ (encList eTok toks).length := by
        have hlenLe := SizedListEncoding.length_le (encA := eTok) (encL := encList eTok) toks
        have h1 : 1 ≤ toks.length := List.length_pos_of_mem hmem
        omega
      have hheadLe : st.2.1.headD 0 ≤ (encList eTok toks).length := by
        cases h : st.2.1 with
        | nil => simp
        | cons x xs => simp only [List.headD_cons]; exact hstkB x (by simp [h])
      have htailL : st.2.1.tail.length ≤ consumed.length + 1 := by
        simp only [List.length_tail]; omega
      have htailB : ∀ x ∈ st.2.1.tail, x ≤ (encList eTok toks).length := fun x hx =>
        hstkB x (List.mem_of_mem_tail hx)
      dsimp only [inv]
      rw [tokensToAstStep_eq]
      dsimp only
      simp only [List.length_append, List.length_singleton]
      split_ifs
      · refine ⟨by omega, by simp; omega, by simp; omega, ?_, ?_⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · exact hpos1Le
          · exact hstkB x hx'
        · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
          · dsimp only; exact ⟨by omega, by omega, by omega⟩
          · exact haccB t ht'
      · refine ⟨by omega, by simp; omega, by simp; omega, ?_, ?_⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · exact hpos1Le
          · exact hstkB x hx'
        · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
          · dsimp only; exact ⟨by omega, hpayLe, by omega⟩
          · exact haccB t ht'
      · refine ⟨by omega, by dsimp only; omega, by simp; omega, hstkB, ?_⟩
        · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
          · dsimp only; exact ⟨by omega, hpos1Le, by omega⟩
          · exact haccB t ht'
      · refine ⟨by omega, htailL, by simp; omega, htailB, ?_⟩
        · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
          · dsimp only; exact ⟨by omega, hpos1Le, hheadLe⟩
          · exact haccB t ht'
      · refine ⟨by omega, by dsimp only; omega, by simp; omega, hstkB, ?_⟩
        · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
          · dsimp only; exact ⟨by omega, hpos1Le, by omega⟩
          · exact haccB t ht'
      · refine ⟨by omega, htailL, by simp; omega, htailB, ?_⟩
        · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
          · dsimp only; exact ⟨by omega, hpos1Le, hheadLe⟩
          · exact haccB t ht')
    (size := fun toks =>
      let B := (encList eTok toks).length
      2 * B + 1 + (2 * (B * (2 * B + 1)) + 1 + B * (2 * (11 + 2 * B + 1 + B) + 1)))
    (PolyBounded.of_forall_le 20 2 fun toks => by
      dsimp only
      set B := (encList eTok toks).length
      nlinarith [sq_nonneg B])
    (fun toks consumed st hpref hst => by
      obtain ⟨hpos, hstkL, haccL, hstkB, haccB⟩ := hst
      set B := (encList eTok toks).length
      have hconL : consumed.length ≤ B := by
        have h1 : consumed.length ≤ toks.reverse.length := hpref.length_le
        rw [List.length_reverse] at h1
        exact h1.trans (SizedListEncoding.length_le (encA := eTok) (encL := encList eTok) toks)
      have hL1 : (encList encUnary st.2.1).length ≤ B * (2 * B + 1) := by
        have h1 := length_encList_le encUnary st.2.1 (b := B) (fun x hx => by
          rw [encUnary_apply, List.length_replicate]; exact hstkB x hx)
        exact h1.trans (Nat.mul_le_mul_right _ (hstkL.trans hconL))
      have hL2 : (encList eNode st.2.2).length ≤ B * (2 * (11 + 2 * B + 1 + B) + 1) := by
        have h1 := length_encList_le eNode st.2.2 (b := 11 + 2 * B + 1 + B) (fun t ht => by
          obtain ⟨ht1, ht2, ht3⟩ := haccB t ht
          simp only [eNode, length_encPair, encUnary_apply, List.length_replicate]
          omega)
        exact h1.trans (Nat.mul_le_mul_right _ (haccL.trans hconL))
      simp only [eParseSt, length_encPair, encUnary_apply, List.length_replicate]
      omega)
  exact ((ComputableInPolyTime.snd (encList encUnary) (encList eNode)).comp
    ((ComputableInPolyTime.snd encUnary _).comp hfold.1))

private theorem computableInPolyTime_boolBeq {α : Type} {encIn : α ↪ List Bool}
    {f g : α → Bool} (hf : ComputableInPolyTime f encIn encBool)
    (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x == g x) encIn encBool := by
  convert ComputableInPolyTime.ite (encMid := encBool) hf hg
    (ComputableInPolyTime.bool_not.comp hg) using 1
  funext x
  exact bool_beq_eq_ite (f x) (g x)

private theorem computableInPolyTime_propNodeOk :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool) × ℕ) × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) =>
        propNodeOk (fun prop => (p.1.1.2.1.getD p.1.1.2.2 []).getD (prop % p.1.1.1) false)
          p.1.2 p.2.2 p.2.1)
      (encPair (encPair (encPair encUnary (encPair (encList encBits) encUnary)) encUnary)
        (encPair eNode encUnary)) encBool := by
  let ePar := encPair (encPair encUnary (encPair (encList encBits) encUnary)) encUnary
  let eElem := encPair eNode encUnary
  have hPar := ComputableInPolyTime.fst ePar eElem
  have hElem := ComputableInPolyTime.snd ePar eElem
  have hP := (ComputableInPolyTime.fst encUnary _).comp
    ((ComputableInPolyTime.fst (encPair encUnary (encPair (encList encBits) encUnary))
      encUnary).comp hPar)
  have hLabA := (ComputableInPolyTime.snd encUnary _).comp
    ((ComputableInPolyTime.fst (encPair encUnary (encPair (encList encBits) encUnary))
      encUnary).comp hPar)
  have hLab := (ComputableInPolyTime.fst (encList encBits) encUnary).comp hLabA
  have hA := (ComputableInPolyTime.snd (encList encBits) encUnary).comp hLabA
  have hMask := (ComputableInPolyTime.snd _ encUnary).comp hPar
  have hNode := (ComputableInPolyTime.fst eNode encUnary).comp hElem
  have hIdx := (ComputableInPolyTime.snd eNode encUnary).comp hElem
  have hTag := (ComputableInPolyTime.fst encUnary _).comp hNode
  have hArgs := (ComputableInPolyTime.snd encUnary _).comp hNode
  have hC1 := (ComputableInPolyTime.fst encUnary encUnary).comp hArgs
  have hC2 := (ComputableInPolyTime.snd encUnary encUnary).comp hArgs
  have hbi := computableInPolyTime_bitAt.comp (hMask.prod hIdx)
  have hbc1 := computableInPolyTime_bitAt.comp (hMask.prod hC1)
  have hbc2 := computableInPolyTime_bitAt.comp (hMask.prod hC2)
  have hRow := ComputableInPolyTime.listGetDWithInput hLab hA []
  have hMod := ComputableInPolyTime.unary_mod' hC1 hP
  have hVal := ComputableInPolyTime.bitsGetDWithInput hRow hMod false
  have h1 := computableInPolyTime_boolBeq hbi hVal
  have h2 := computableInPolyTime_boolBeq hbi (ComputableInPolyTime.bool_not.comp hbc1)
  have h3 := computableInPolyTime_boolBeq hbi (ComputableInPolyTime.bool_or' hbc1 hbc2)
  exact ComputableInPolyTime.ite (encMid := encBool)
    (ComputableInPolyTime.unary_beq hTag (ComputableInPolyTime.const 0)) hbi
    (ComputableInPolyTime.ite (encMid := encBool)
      (ComputableInPolyTime.unary_beq hTag (ComputableInPolyTime.const 1)) h1
      (ComputableInPolyTime.ite (encMid := encBool)
        (ComputableInPolyTime.unary_beq hTag (ComputableInPolyTime.const 2)) h2
        (ComputableInPolyTime.ite (encMid := encBool)
          (ComputableInPolyTime.unary_beq hTag (ComputableInPolyTime.const 3)) h3
          (ComputableInPolyTime.const true))))

private abbrev ePropPar : ((ℕ × List (List Bool) × ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair encUnary (encPair (encList encBits) encUnary)) encUnary

private def propFoldStep (par : (ℕ × List (List Bool) × ℕ) × ℕ) (st : Bool)
    (elem : (ℕ × ℕ × ℕ) × ℕ) : Bool :=
  st && propNodeOk
    (fun prop => (par.1.2.1.getD par.1.2.2 []).getD (prop % par.1.1) false)
    par.2 elem.2 elem.1

private theorem computableInPolyTime_propOk :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ × ℕ) × (ℕ × List (List Bool) × ℕ) × ℕ =>
        propOk p.1 (fun prop => (p.2.1.2.1.getD p.2.1.2.2 []).getD (prop % p.2.1.1) false) p.2.2)
      (encPair (encList eNode) ePropPar) encBool := by
  have hzip := (ComputableInPolyTime.zipIdx eNode).comp
    (ComputableInPolyTime.fst (encList eNode) ePropPar)
  have hpar := ComputableInPolyTime.snd (encList eNode) ePropPar
  have hacc := (ComputableInPolyTime.snd ePropPar encBool).comp
    (ComputableInPolyTime.fst (encPair ePropPar encBool) (encPair eNode encUnary))
  have hpn := computableInPolyTime_propNodeOk.comp
    (((ComputableInPolyTime.fst ePropPar encBool).comp
      (ComputableInPolyTime.fst (encPair ePropPar encBool) (encPair eNode encUnary))).prod
      (ComputableInPolyTime.snd (encPair ePropPar encBool) (encPair eNode encUnary)))
  have hstep : ComputableInPolyTime (fun p : (((ℕ × List (List Bool) × ℕ) × ℕ) × Bool) ×
      ((ℕ × ℕ × ℕ) × ℕ) => propFoldStep p.1.1 p.1.2 p.2)
      (encPair (encPair ePropPar encBool) (encPair eNode encUnary)) encBool := by
    exact ComputableInPolyTime.bool_and' hacc hpn
  have hres := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encPair eNode encUnary) (encB := encBool)
    (step := propFoldStep)
    hpar hzip (ComputableInPolyTime.const (encOut := encBool) true) hstep
    (PolyBounded.const 0)
    (fun _ _ _ _ => by simp only [encBool_apply, List.length_singleton, Nat.add_zero, le_rfl])
  have heq :
      (fun p : List (ℕ × ℕ × ℕ) × (ℕ × List (List Bool) × ℕ) × ℕ =>
        propOk p.1 (fun prop => (p.2.1.2.1.getD p.2.1.2.2 []).getD (prop % p.2.1.1) false) p.2.2) =
      (fun x => List.foldl (propFoldStep x.2) true (x.1.zipIdx)) := by
    funext ⟨ast, par⟩
    rfl
  rw [heq]
  exact hres

private theorem computableInPolyTime_stepNodeOk :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) => stepNodeOk p.1.1 p.1.2 p.2.2 p.2.1)
      (encPair (encPair encUnary encUnary) (encPair eNode encUnary)) encBool := by
  let ePar := encPair encUnary encUnary
  let eElem := encPair eNode encUnary
  have hPar := ComputableInPolyTime.fst ePar eElem
  have hElem := ComputableInPolyTime.snd ePar eElem
  have hM := (ComputableInPolyTime.fst encUnary encUnary).comp hPar
  have hM' := (ComputableInPolyTime.snd encUnary encUnary).comp hPar
  have hNode := (ComputableInPolyTime.fst eNode encUnary).comp hElem
  have hIdx := (ComputableInPolyTime.snd eNode encUnary).comp hElem
  have hTag := (ComputableInPolyTime.fst encUnary _).comp hNode
  have hArgs := (ComputableInPolyTime.snd encUnary _).comp hNode
  have hC1 := (ComputableInPolyTime.fst encUnary encUnary).comp hArgs
  have hC2 := (ComputableInPolyTime.snd encUnary encUnary).comp hArgs
  have hbi := computableInPolyTime_bitAt.comp (hM.prod hIdx)
  have hbi' := computableInPolyTime_bitAt.comp (hM'.prod hIdx)
  have hbc1 := computableInPolyTime_bitAt.comp (hM.prod hC1)
  have hbc1' := computableInPolyTime_bitAt.comp (hM'.prod hC1)
  have hbc2 := computableInPolyTime_bitAt.comp (hM.prod hC2)
  have h4 := computableInPolyTime_boolBeq hbi hbc1'
  have h5 := computableInPolyTime_boolBeq hbi
    (ComputableInPolyTime.bool_or' hbc2 (ComputableInPolyTime.bool_and' hbc1 hbi'))
  exact ComputableInPolyTime.ite (encMid := encBool)
    (ComputableInPolyTime.unary_beq hTag (ComputableInPolyTime.const 4)) h4
    (ComputableInPolyTime.ite (encMid := encBool)
      (ComputableInPolyTime.unary_beq hTag (ComputableInPolyTime.const 5)) h5
      (ComputableInPolyTime.const true))

private theorem computableInPolyTime_stepOk :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ × ℕ) × (ℕ × ℕ) => stepOk p.1 p.2.1 p.2.2)
      (encPair (encList eNode) (encPair encUnary encUnary)) encBool := by
  let ePar := encPair encUnary encUnary
  have hzip := (ComputableInPolyTime.zipIdx eNode).comp
    (ComputableInPolyTime.fst (encList eNode) ePar)
  have hpar := ComputableInPolyTime.snd (encList eNode) ePar
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × Bool) × ((ℕ × ℕ × ℕ) × ℕ) =>
        q.1.2 && stepNodeOk q.1.1.1 q.1.1.2 q.2.2 q.2.1)
      (encPair (encPair ePar encBool) (encPair eNode encUnary)) encBool := by
    have hacc := (ComputableInPolyTime.snd ePar encBool).comp
      (ComputableInPolyTime.fst (encPair ePar encBool) (encPair eNode encUnary))
    have hsn := computableInPolyTime_stepNodeOk.comp
      (((ComputableInPolyTime.fst ePar encBool).comp
        (ComputableInPolyTime.fst (encPair ePar encBool) (encPair eNode encUnary))).prod
        (ComputableInPolyTime.snd (encPair ePar encBool) (encPair eNode encUnary)))
    exact ComputableInPolyTime.bool_and' hacc hsn
  have hres := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encPair eNode encUnary) (encB := encBool)
    (step := fun par st elem => st && stepNodeOk par.1 par.2 elem.2 elem.1)
    hpar hzip (ComputableInPolyTime.const (encOut := encBool) true) hstep (.const 0)
    (fun _ _ _ _ => by simp)
  convert hres using 1
  funext ⟨ast, par⟩
  rw [stepOk_eq]; rfl

private theorem computableInPolyTime_nextCounter :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ × ℕ) × ℕ × ℕ => nextCounter p.1 p.2.1 p.2.2)
      (encPair (encList eNode) (encPair encUnary encUnary)) encUnary := by
  have hast := ComputableInPolyTime.fst (encList eNode) (encPair encUnary encUnary)
  have hmc := ComputableInPolyTime.snd (encList eNode) (encPair encUnary encUnary)
  have hmask := (ComputableInPolyTime.fst encUnary encUnary).comp hmc
  have hc := (ComputableInPolyTime.snd encUnary encUnary).comp hmc
  have hlen := (ComputableInPolyTime.length_list eNode).comp hast
  have hnode := ComputableInPolyTime.listGetDWithInput hast hc (0, 0, 0)
  have htag := (ComputableInPolyTime.fst encUnary _).comp hnode
  have hc2 := (ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.snd encUnary _).comp hnode)
  have hbc := computableInPolyTime_bitAt.comp (hmask.prod hc)
  have hbc2 := computableInPolyTime_bitAt.comp (hmask.prod hc2)
  have hc1 := ComputableInPolyTime.unary_add' hc (ComputableInPolyTime.const 1)
  have hok := ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hbc) hbc2
  have hge := ComputableInPolyTime.unary_le' hlen hc
  convert ComputableInPolyTime.ite (encMid := encUnary) hge (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.ite (encMid := encUnary)
      (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 5))
      (ComputableInPolyTime.ite (encMid := encUnary) hok hc1 hc)
      hc1) using 1
  funext ⟨ast, mask, c⟩
  rw [nextCounter_eq]
  dsimp only [Function.comp_apply]
  by_cases hle : ast.length ≤ c
  · simp [hle]
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]

private abbrev eTransPar : (List (ℕ × ℕ × ℕ) × ℕ × ℕ × List (List Bool)) ↪ List Bool :=
  encPair (encList eNode) (encPair encUnary (encPair encUnary (encList encBits)))

private theorem computableInPolyTime_ltlNBWTransCell :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ × ℕ) × ℕ × ℕ × List (List Bool)) × ℕ × ℕ) × ℕ =>
        ltlNBWTransCell p.1 p.2)
      (encPair (encPair eTransPar (encPair encUnary encUnary)) encUnary) encBool := by
  let ePar1 := encPair eTransPar (encPair encUnary encUnary)
  have hPar1 := ComputableInPolyTime.fst ePar1 encUnary
  have hQ' := ComputableInPolyTime.snd ePar1 encUnary
  have hTPar := (ComputableInPolyTime.fst eTransPar _).comp hPar1
  have hQA := (ComputableInPolyTime.snd eTransPar _).comp hPar1
  have hAst := (ComputableInPolyTime.fst (encList eNode) _).comp hTPar
  have hPNL := (ComputableInPolyTime.snd (encList eNode) _).comp hTPar
  have hP := (ComputableInPolyTime.fst encUnary _).comp hPNL
  have hLab := (ComputableInPolyTime.snd encUnary (encList encBits)).comp
    ((ComputableInPolyTime.snd encUnary _).comp hPNL)
  have hQ := (ComputableInPolyTime.fst encUnary encUnary).comp hQA
  have hA := (ComputableInPolyTime.snd encUnary encUnary).comp hQA
  have hM := (ComputableInPolyTime.length_list eNode).comp hAst
  have hM1 := ComputableInPolyTime.unary_add' hM (ComputableInPolyTime.const 1)
  have hMask := ComputableInPolyTime.unary_div' hQ hM1
  have hC := ComputableInPolyTime.unary_mod' hQ hM1
  have hMask' := ComputableInPolyTime.unary_div' hQ' hM1
  have hC' := ComputableInPolyTime.unary_mod' hQ' hM1
  have hp := computableInPolyTime_propOk.comp (hAst.prod ((hP.prod (hLab.prod hA)).prod hMask))
  have hs := computableInPolyTime_stepOk.comp (hAst.prod (hMask.prod hMask'))
  have hnc := computableInPolyTime_nextCounter.comp (hAst.prod (hMask.prod hC))
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hp hs)
    (ComputableInPolyTime.unary_beq hC' hnc)

private theorem computableInPolyTime_ltlNBWTransRow :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ × ℕ) × ℕ × ℕ × List (List Bool)) × ℕ) × ℕ =>
        ltlNBWTransRow p.1 p.2)
      (encPair (encPair eTransPar encUnary) encUnary) encBits := by
  have hPar := ComputableInPolyTime.fst (encPair eTransPar encUnary) encUnary
  have hA := ComputableInPolyTime.snd (encPair eTransPar encUnary) encUnary
  have hTPar := (ComputableInPolyTime.fst eTransPar encUnary).comp hPar
  have hQ := (ComputableInPolyTime.snd eTransPar encUnary).comp hPar
  have hN := (ComputableInPolyTime.fst encUnary (encList encBits)).comp
    ((ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.snd (encList eNode) _).comp hTPar))
  have hmap := ComputableInPolyTime.mapWith (encB := encBool)
    computableInPolyTime_ltlNBWTransCell
    (hTPar.prod (hQ.prod hA))
    (ComputableInPolyTime.range.comp hN)
  exact (bits_encList_polyTime encBool).2.comp hmap

private abbrev eMatPar : (List (ℕ × ℕ × ℕ) × ℕ × ℕ × List (List Bool) × ℕ) ↪ List Bool :=
  encPair (encList eNode)
    (encPair encUnary (encPair encUnary (encPair (encList encBits) encUnary)))

private theorem computableInPolyTime_ltlNBWTransMat :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ) × ℕ × ℕ × List (List Bool) × ℕ) × ℕ =>
        ltlNBWTransMat p.1 p.2)
      (encPair eMatPar encUnary) (encList encBits) := by
  have hMPar := ComputableInPolyTime.fst eMatPar encUnary
  have hQ := ComputableInPolyTime.snd eMatPar encUnary
  have hAst := (ComputableInPolyTime.fst (encList eNode) _).comp hMPar
  have hRest1 := (ComputableInPolyTime.snd (encList eNode) _).comp hMPar
  have hP := (ComputableInPolyTime.fst encUnary _).comp hRest1
  have hRest2 := (ComputableInPolyTime.snd encUnary _).comp hRest1
  have hN := (ComputableInPolyTime.fst encUnary _).comp hRest2
  have hRest3 := (ComputableInPolyTime.snd encUnary _).comp hRest2
  have hLab := (ComputableInPolyTime.fst (encList encBits) encUnary).comp hRest3
  have hA := (ComputableInPolyTime.snd (encList encBits) encUnary).comp hRest3
  exact ComputableInPolyTime.mapWith
    computableInPolyTime_ltlNBWTransRow
    ((hAst.prod (hP.prod (hN.prod hLab))).prod hQ)
    (ComputableInPolyTime.range.comp hA)

/-- Polynomial-time computability of `ltlToRawNBW` in `(A, P, labelTable, φ)` and unary budget
`M`. -/
theorem computableInPolyTime_ltlToRawNBW :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ × List (List Bool) × LTL ℕ) × ℕ =>
        ltlToRawNBW x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
      (encPair (encPair encUnary (encPair encUnary (encPair (encList encBits) encLTLNat)))
        encUnary)
      encRawNBW := by
  let eArg := encPair encUnary (encPair encUnary (encPair (encList encBits) encLTLNat))
  have hArg := ComputableInPolyTime.fst eArg encUnary
  have hM := ComputableInPolyTime.snd eArg encUnary
  have hA := (ComputableInPolyTime.fst encUnary _).comp hArg
  have hR1 := (ComputableInPolyTime.snd encUnary _).comp hArg
  have hP := (ComputableInPolyTime.fst encUnary _).comp hR1
  have hR2 := (ComputableInPolyTime.snd encUnary _).comp hR1
  have hLab := (ComputableInPolyTime.fst (encList encBits) encLTLNat).comp hR2
  have hPhi := (ComputableInPolyTime.snd (encList encBits) encLTLNat).comp hR2
  have hAst := computableInPolyTime_tokensToAst.comp (computableInPolyTime_ltlToTokens.comp hPhi)
  have hLen := (ComputableInPolyTime.length_list eNode).comp hAst
  have hLen1 := ComputableInPolyTime.unary_add' hLen (ComputableInPolyTime.const 1)
  have hPow := computableInPolyTime_pow2Bounded.comp (hLen.prod hM)
  have hN := ComputableInPolyTime.unary_mul' hPow hLen1
  have hInitCell : ComputableInPolyTime
      (fun p : ℕ × ℕ => bitAt (p.2 / (p.1 + 1)) 0 && (p.2 % (p.1 + 1) == 0))
      (encPair encUnary encUnary) encBool := by
    have hm := ComputableInPolyTime.fst encUnary encUnary
    have hq := ComputableInPolyTime.snd encUnary encUnary
    have hm1 := ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.bool_and'
      (computableInPolyTime_bitAt.comp
        ((ComputableInPolyTime.unary_div' hq hm1).prod (ComputableInPolyTime.const 0)))
      (ComputableInPolyTime.unary_beq (ComputableInPolyTime.unary_mod' hq hm1)
        (ComputableInPolyTime.const 0))
  have hAccCell : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 % (p.1 + 1) == p.1)
      (encPair encUnary encUnary) encBool := by
    have hm := ComputableInPolyTime.fst encUnary encUnary
    have hq := ComputableInPolyTime.snd encUnary encUnary
    have hm1 := ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.unary_beq (ComputableInPolyTime.unary_mod' hq hm1) hm
  have hInit := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWith hInitCell hLen (ComputableInPolyTime.range.comp hN))
  have hAcc := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWith hAccCell hLen (ComputableInPolyTime.range.comp hN))
  have hStep := ComputableInPolyTime.mapWith computableInPolyTime_ltlNBWTransMat
    (hAst.prod (hP.prod (hN.prod (hLab.prod hA))))
    (ComputableInPolyTime.range.comp hN)
  apply computableInPolyTime_rawNBW_ofRep
  rw [RawNBW.encRep_eq]
  convert hN.prod (hInit.prod (hStep.prod hAcc)) using 1
  funext x
  rw [RawNBW.toRep_eq]
  rfl

end

end Papers.arxiv_2307_05076
