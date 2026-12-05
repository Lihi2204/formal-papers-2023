module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.EncodingsOps
public import Papers.arxiv_2311_04031.LIRA.DecompositionPolyTime
public import Papers.arxiv_2311_04031.Ramsey.PresburgerMain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Polynomial-Time Computability of Presburger Ramsey Elimination (`main-presburger`)

This module proves that `elimRamseyLIA : RamseyLinInput → ExLinFormula` is computable in
polynomial time (`ComputableInPolyTime elimRamseyLIA encRamseyLinInput encExLinFormula`),
completing **Theorem `main-presburger`** (`main.tex:1073-1078`).

## Main results

* `Papers.arxiv_2311_04031.computableInPolyTime_boolFormula_bind`: monadic atom substitution in
  polynomial time (reused for LRA Ramsey elimination).
* `Papers.arxiv_2311_04031.computableInPolyTime_ramseySubstBody`: inner existential elimination
  and `x ≠ y` in polynomial time (reused for LRA Ramsey elimination).
* `Papers.arxiv_2311_04031.computableInPolyTime_elimRamseyLIA`: polynomial-time computability of
  `elimRamseyLIA`.
* `Papers.arxiv_2311_04031.thm_main_presburger`: full **Theorem `main-presburger`** packaging
  semantic equivalence, linear size, and polynomial-time computability.
-/

public section

namespace Papers.arxiv_2311_04031

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Reusable Polynomial-Time Combinators for `BoolFormula`, `LinExpr`, and `RamseyLinInput` -/

private theorem tokens_bind_eq {α β : Type} (f : α → BoolFormula β) (φ : BoolFormula α) :
    (φ.bind f).tokens =
      φ.tokens.flatMap (Sum.elim (fun a => (f a).tokens) (fun tag => [.inr tag])) := by
  induction φ with
  | atom a => simp
  | tt => simp
  | ff => simp
  | not φ ih => simp [ih]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [ih₁, ih₂]

/-- `BoolFormula.bind` with a parameter is computable in polynomial time. -/
theorem computableInPolyTime_boolFormula_bind {γ π α β : Type}
    {encIn : γ ↪ List Bool} {encP : π ↪ List Bool} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f : π → α → BoolFormula β} {par : γ → π} {φ : γ → BoolFormula α}
    (hf : ComputableInPolyTime (fun p : π × α => f p.1 p.2) (encPair encP eA) (encBoolFormula eB))
    (hpar : ComputableInPolyTime par encIn encP)
    (hφ : ComputableInPolyTime φ encIn (encBoolFormula eA)) :
    ComputableInPolyTime (fun x => (φ x).bind (f (par x))) encIn (encBoolFormula eB) := by
  apply computableInPolyTime_boolFormula_of_tokens
  have heq : (fun x => ((φ x).bind (f (par x))).tokens) =
      fun x => (φ x).tokens.flatMap
        (Sum.elim (fun a => (f (par x) a).tokens) (fun tag => [.inr tag])) := by
    funext x; exact tokens_bind_eq (f (par x)) (φ x)
  rw [heq]
  have hleft : ComputableInPolyTime (fun p : π × α => (f p.1 p.2).tokens)
      (encPair encP eA) (encList (encBoolTok eB)) :=
    (computableInPolyTime_boolFormula_tokens eB).comp' hf
  have hright : ComputableInPolyTime (fun p : π × Fin 5 => ([.inr p.2] : List (BoolTok β)))
      (encPair encP (encFinEnum (Fin 5))) (encList (encBoolTok eB)) :=
    (ComputableInPolyTime.cons (encBoolTok eB)).comp'
      (ComputableInPolyTime.prod
        ((ComputableInPolyTime.sumInr eB (encFinEnum (Fin 5))).comp'
          (ComputableInPolyTime.snd encP (encFinEnum (Fin 5))))
        (ComputableInPolyTime.const []))
  have helim : ComputableInPolyTime
      (fun q : π × BoolTok α =>
        Sum.elim (fun a => (f q.1 a).tokens) (fun tag => [.inr tag]) q.2)
      (encPair encP (encBoolTok eA)) (encList (encBoolTok eB)) :=
    (ComputableInPolyTime.sumElimSnd (ea := eA) (eb := encFinEnum (Fin 5)) (eg := encP)
      (ed := encList (encBoolTok eB))
      (left := fun p a => (f p a).tokens) (right := fun _ tag => [.inr tag]) hleft hright).of_enc_eq
      fun q => by cases q.2 <;> rfl
  exact ComputableInPolyTime.flatMapWith helim hpar
    ((computableInPolyTime_boolFormula_tokens eA).comp' hφ)

/-- Converting `LinAtom` to its sum representation is computable in polynomial time. -/
theorem computableInPolyTime_linAtom_toSum :
    ComputableInPolyTime LinAtom.toSum encLinAtom (encSum encLinExpr encLinExpr) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Unpacking `RamseyLinInput` into its four fields is computable in polynomial time. -/
theorem computableInPolyTime_ramseyLinInput_tuple :
    ComputableInPolyTime
      (fun inp : RamseyLinInput => (inp.dim, inp.numFree, inp.numBound, inp.body))
      encRamseyLinInput
      (encPair encUnary (encPair encUnary (encPair encUnary (encBoolFormula encLinAtom)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Extracting `RamseyLinInput.dim` in unary is computable in polynomial time. -/
theorem computableInPolyTime_ramseyLinInput_dim :
    ComputableInPolyTime RamseyLinInput.dim encRamseyLinInput encUnary :=
  (ComputableInPolyTime.fst encUnary _).comp' computableInPolyTime_ramseyLinInput_tuple

/-- Extracting `RamseyLinInput.numFree` in unary is computable in polynomial time. -/
theorem computableInPolyTime_ramseyLinInput_numFree :
    ComputableInPolyTime RamseyLinInput.numFree encRamseyLinInput encUnary :=
  ((ComputableInPolyTime.fst encUnary _).comp'
    (ComputableInPolyTime.snd encUnary _)).comp' computableInPolyTime_ramseyLinInput_tuple

/-- Extracting `RamseyLinInput.numBound` in unary is computable in polynomial time. -/
theorem computableInPolyTime_ramseyLinInput_numBound :
    ComputableInPolyTime RamseyLinInput.numBound encRamseyLinInput encUnary :=
  ((ComputableInPolyTime.fst encUnary _).comp'
    ((ComputableInPolyTime.snd encUnary _).comp'
      (ComputableInPolyTime.snd encUnary _))).comp' computableInPolyTime_ramseyLinInput_tuple

/-- Extracting `RamseyLinInput.body` is computable in polynomial time. -/
theorem computableInPolyTime_ramseyLinInput_body :
    ComputableInPolyTime RamseyLinInput.body encRamseyLinInput (encBoolFormula encLinAtom) :=
  ((ComputableInPolyTime.snd encUnary _).comp'
    ((ComputableInPolyTime.snd encUnary _).comp'
      (ComputableInPolyTime.snd encUnary _))).comp' computableInPolyTime_ramseyLinInput_tuple

/-- `LinExpr.var` is computable in polynomial time. -/
theorem computableInPolyTime_linExpr_var {γ : Type} {encIn : γ ↪ List Bool}
    {v : γ → ℕ} (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => LinExpr.var (v x)) encIn encLinExpr := by
  have h1 : ComputableInPolyTime (fun _ : γ => (1 : ℤ)) encIn encIntBin :=
    ComputableInPolyTime.const 1
  have hnil : ComputableInPolyTime (fun _ : γ => ([] : List (ℤ × ℕ))) encIn
      (encList (encPair encIntBin encNat)) := ComputableInPolyTime.const []
  have hlist := (ComputableInPolyTime.cons (encPair encIntBin encNat)).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod h1 hv) hnil)
  exact computableInPolyTime_linExpr_mk (ComputableInPolyTime.const (0 : ℤ)) hlist

/-- `LinExpr.neg` is computable in polynomial time. -/
theorem computableInPolyTime_linExpr_neg :
    ComputableInPolyTime LinExpr.neg encLinExpr encLinExpr := by
  have hc := ComputableInPolyTime.intBin_neg.comp' computableInPolyTime_linExpr_const
  have hterm : ComputableInPolyTime (fun p : ℤ × ℕ => (-p.1, p.2))
      (encPair encIntBin encNat) (encPair encIntBin encNat) :=
    ComputableInPolyTime.prod
      (ComputableInPolyTime.intBin_neg.comp' (ComputableInPolyTime.fst encIntBin encNat))
      (ComputableInPolyTime.snd encIntBin encNat)
  have ht := ComputableInPolyTime.mapWith
    (hterm.comp' (ComputableInPolyTime.snd encUnit (encPair encIntBin encNat)))
    (ComputableInPolyTime.const ()) computableInPolyTime_linExpr_terms
  exact computableInPolyTime_linExpr_mk hc ht

/-- `LinExpr.add` is computable in polynomial time. -/
theorem computableInPolyTime_linExpr_add {γ : Type} {encIn : γ ↪ List Bool}
    {e₁ e₂ : γ → LinExpr}
    (h₁ : ComputableInPolyTime e₁ encIn encLinExpr)
    (h₂ : ComputableInPolyTime e₂ encIn encLinExpr) :
    ComputableInPolyTime (fun x => (e₁ x).add (e₂ x)) encIn encLinExpr := by
  have hc := ComputableInPolyTime.intBin_add.comp'
    (ComputableInPolyTime.prod
      (computableInPolyTime_linExpr_const.comp' h₁)
      (computableInPolyTime_linExpr_const.comp' h₂))
  have ht := (ComputableInPolyTime.listAppend (encPair encIntBin encNat)).comp'
    (ComputableInPolyTime.prod
      (computableInPolyTime_linExpr_terms.comp' h₁)
      (computableInPolyTime_linExpr_terms.comp' h₂))
  exact computableInPolyTime_linExpr_mk hc ht

/-- `LinExpr.sub` is computable in polynomial time. -/
theorem computableInPolyTime_linExpr_sub {γ : Type} {encIn : γ ↪ List Bool}
    {e₁ e₂ : γ → LinExpr}
    (h₁ : ComputableInPolyTime e₁ encIn encLinExpr)
    (h₂ : ComputableInPolyTime e₂ encIn encLinExpr) :
    ComputableInPolyTime (fun x => (e₁ x).sub (e₂ x)) encIn encLinExpr :=
  computableInPolyTime_linExpr_add h₁ (computableInPolyTime_linExpr_neg.comp' h₂)

/-- `LinAtom.mkLt` is computable in polynomial time. -/
theorem computableInPolyTime_linAtom_mkLt {γ : Type} {encIn : γ ↪ List Bool}
    {e₁ e₂ : γ → LinExpr}
    (h₁ : ComputableInPolyTime e₁ encIn encLinExpr)
    (h₂ : ComputableInPolyTime e₂ encIn encLinExpr) :
    ComputableInPolyTime (fun x => LinAtom.mkLt (e₁ x) (e₂ x)) encIn encLinAtom :=
  computableInPolyTime_linAtom_lt.comp' (computableInPolyTime_linExpr_sub h₁ h₂)

/-- `LinAtom.mkEq` is computable in polynomial time. -/
theorem computableInPolyTime_linAtom_mkEq {γ : Type} {encIn : γ ↪ List Bool}
    {e₁ e₂ : γ → LinExpr}
    (h₁ : ComputableInPolyTime e₁ encIn encLinExpr)
    (h₂ : ComputableInPolyTime e₂ encIn encLinExpr) :
    ComputableInPolyTime (fun x => LinAtom.mkEq (e₁ x) (e₂ x)) encIn encLinAtom :=
  computableInPolyTime_linAtom_eq.comp' (computableInPolyTime_linExpr_sub h₁ h₂)

/-- `LinAtom.mkLe` is computable in polynomial time. -/
theorem computableInPolyTime_linAtom_mkLe {γ : Type} {encIn : γ ↪ List Bool}
    {e₁ e₂ : γ → LinExpr}
    (h₁ : ComputableInPolyTime e₁ encIn encLinExpr)
    (h₂ : ComputableInPolyTime e₂ encIn encLinExpr) :
    ComputableInPolyTime (fun x => LinAtom.mkLe (e₁ x) (e₂ x)) encIn (encBoolFormula encLinAtom) :=
  computableInPolyTime_boolFormula_not
    (computableInPolyTime_boolFormula_atom
      (computableInPolyTime_linAtom_lt.comp' (computableInPolyTime_linExpr_sub h₂ h₁)))

/-- `mkBoolDom` is computable in polynomial time. -/
theorem computableInPolyTime_mkBoolDom {γ : Type} {encIn : γ ↪ List Bool}
    {v : γ → ℕ} (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => mkBoolDom (v x)) encIn (encBoolFormula encLinAtom) :=
  computableInPolyTime_boolFormula_or
    (computableInPolyTime_boolFormula_atom
      (computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hv)
        (ComputableInPolyTime.const LinExpr.zero)))
    (computableInPolyTime_boolFormula_atom
      (computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hv)
        (ComputableInPolyTime.const (LinExpr.ofConst 1))))

/-! ### Step 1: `ramseySubstBody` in Polynomial Time (Shared with LRA) -/

private def ramseySubstTerm (d m b : ℕ) (p : ℤ × ℕ) : List (ℤ × ℕ) :=
  let d' := d + 2 * b
  if p.2 < d then [(p.1, p.2)]
  else if p.2 < 2 * d then [(p.1, d' + (p.2 - d))]
  else if p.2 < 2 * d + m then [(p.1, 2 * d' + (p.2 - 2 * d))]
  else if p.2 < 2 * d + m + b then
    let r := p.2 - (2 * d + m)
    [(p.1, d + r), (p.1, d' + d + b + r)]
  else []

private abbrev SubstTermIn : Type := ((ℕ × ℕ) × ℕ) × (ℤ × ℕ)

private abbrev encSubstTermIn : SubstTermIn ↪ List Bool :=
  encPair (encPair (encPair encNat encNat) encNat) (encPair encIntBin encNat)

private theorem computableInPolyTime_substTerm_d :
    ComputableInPolyTime (fun q : SubstTermIn => q.1.1.1) encSubstTermIn encNat :=
  (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp'
      (ComputableInPolyTime.fst (encPair (encPair encNat encNat) encNat)
        (encPair encIntBin encNat)))

private theorem computableInPolyTime_substTerm_m :
    ComputableInPolyTime (fun q : SubstTermIn => q.1.1.2) encSubstTermIn encNat :=
  (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp'
      (ComputableInPolyTime.fst (encPair (encPair encNat encNat) encNat)
        (encPair encIntBin encNat)))

private theorem computableInPolyTime_substTerm_b :
    ComputableInPolyTime (fun q : SubstTermIn => q.1.2) encSubstTermIn encNat :=
  (ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp'
    (ComputableInPolyTime.fst (encPair (encPair encNat encNat) encNat) (encPair encIntBin encNat))

private theorem computableInPolyTime_substTerm_c :
    ComputableInPolyTime (fun q : SubstTermIn => q.2.1) encSubstTermIn encIntBin :=
  (ComputableInPolyTime.fst encIntBin encNat).comp'
    (ComputableInPolyTime.snd (encPair (encPair encNat encNat) encNat) (encPair encIntBin encNat))

private theorem computableInPolyTime_substTerm_v :
    ComputableInPolyTime (fun q : SubstTermIn => q.2.2) encSubstTermIn encNat :=
  (ComputableInPolyTime.snd encIntBin encNat).comp'
    (ComputableInPolyTime.snd (encPair (encPair encNat encNat) encNat) (encPair encIntBin encNat))

private theorem computableInPolyTime_ramseySubstTerm_br4 :
    ComputableInPolyTime (fun q : SubstTermIn =>
        if q.2.2 < 2 * q.1.1.1 + q.1.1.2 + q.1.2 then
          let d' := q.1.1.1 + 2 * q.1.2
          let r := q.2.2 - (2 * q.1.1.1 + q.1.1.2)
          [(q.2.1, q.1.1.1 + r), (q.2.1, d' + q.1.1.1 + q.1.2 + r)]
        else [])
      encSubstTermIn (encList (encPair encIntBin encNat)) := by
  have hd := computableInPolyTime_substTerm_d
  have hm := computableInPolyTime_substTerm_m
  have hb := computableInPolyTime_substTerm_b
  have hp1 := computableInPolyTime_substTerm_c
  have hp2 := computableInPolyTime_substTerm_v
  have h2d := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hd
  have h2dm := ComputableInPolyTime.binary_add' h2d hm
  have h2dmb := ComputableInPolyTime.binary_add' h2dm hb
  have hd' := ComputableInPolyTime.binary_add' hd
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hb)
  have hr := ComputableInPolyTime.binary_sub' hp2 h2dm
  have hv4a := ComputableInPolyTime.binary_add' hd hr
  have hv4b := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hd' hd) hb) hr
  have hnil : ComputableInPolyTime (fun _ : SubstTermIn => ([] : List (ℤ × ℕ)))
      encSubstTermIn (encList (encPair encIntBin encNat)) := ComputableInPolyTime.const []
  have htail := (ComputableInPolyTime.cons (encPair encIntBin encNat)).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hp1 hv4b) hnil)
  have hbr4 := (ComputableInPolyTime.cons (encPair encIntBin encNat)).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hp1 hv4a) htail)
  have hc4 := ComputableInPolyTime.binary_lt' hp2 h2dmb
  have hite := ComputableInPolyTime.ite hc4 hbr4 hnil
  have heq : (fun q : SubstTermIn =>
      if q.2.2 < 2 * q.1.1.1 + q.1.1.2 + q.1.2 then
        let d' := q.1.1.1 + 2 * q.1.2
        let r := q.2.2 - (2 * q.1.1.1 + q.1.1.2)
        [(q.2.1, q.1.1.1 + r), (q.2.1, d' + q.1.1.1 + q.1.2 + r)]
      else []) =
      fun q : SubstTermIn =>
        if decide (q.2.2 < 2 * q.1.1.1 + q.1.1.2 + q.1.2) = true then
          [(q.2.1, q.1.1.1 + (q.2.2 - (2 * q.1.1.1 + q.1.1.2))),
           (q.2.1, q.1.1.1 + 2 * q.1.2 + q.1.1.1 + q.1.2 + (q.2.2 - (2 * q.1.1.1 + q.1.1.2)))]
        else [] := by
    funext q; by_cases h : q.2.2 < 2 * q.1.1.1 + q.1.1.2 + q.1.2 <;> simp [h]
  rw [heq]; exact hite

private theorem computableInPolyTime_ramseySubstTerm :
    ComputableInPolyTime (fun q : SubstTermIn =>
        ramseySubstTerm q.1.1.1 q.1.1.2 q.1.2 q.2)
      encSubstTermIn (encList (encPair encIntBin encNat)) := by
  have hd := computableInPolyTime_substTerm_d
  have hm := computableInPolyTime_substTerm_m
  have hb := computableInPolyTime_substTerm_b
  have hp1 := computableInPolyTime_substTerm_c
  have hp2 := computableInPolyTime_substTerm_v
  have h2d := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hd
  have hd' := ComputableInPolyTime.binary_add' hd
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hb)
  have h2d' := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hd'
  have h2dm := ComputableInPolyTime.binary_add' h2d hm
  have hnil : ComputableInPolyTime (fun _ : SubstTermIn => ([] : List (ℤ × ℕ)))
      encSubstTermIn (encList (encPair encIntBin encNat)) := ComputableInPolyTime.const []
  have hbr1 := (ComputableInPolyTime.cons (encPair encIntBin encNat)).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hp1 hp2) hnil)
  have hbr2 := (ComputableInPolyTime.cons (encPair encIntBin encNat)).comp'
    (ComputableInPolyTime.prod
      (ComputableInPolyTime.prod hp1
        (ComputableInPolyTime.binary_add' hd' (ComputableInPolyTime.binary_sub' hp2 hd)))
      hnil)
  have hbr3 := (ComputableInPolyTime.cons (encPair encIntBin encNat)).comp'
    (ComputableInPolyTime.prod
      (ComputableInPolyTime.prod hp1
        (ComputableInPolyTime.binary_add' h2d' (ComputableInPolyTime.binary_sub' hp2 h2d)))
      hnil)
  have hc1 := ComputableInPolyTime.binary_lt' hp2 hd
  have hc2 := ComputableInPolyTime.binary_lt' hp2 h2d
  have hc3 := ComputableInPolyTime.binary_lt' hp2 h2dm
  have h34 := ComputableInPolyTime.ite hc3 hbr3 computableInPolyTime_ramseySubstTerm_br4
  have h234 := ComputableInPolyTime.ite hc2 hbr2 h34
  have h1234 := ComputableInPolyTime.ite hc1 hbr1 h234
  have heq : (fun q : SubstTermIn => ramseySubstTerm q.1.1.1 q.1.1.2 q.1.2 q.2) =
      fun q : SubstTermIn =>
        if decide (q.2.2 < q.1.1.1) = true then [(q.2.1, q.2.2)]
        else if decide (q.2.2 < 2 * q.1.1.1) = true then
          [(q.2.1, q.1.1.1 + 2 * q.1.2 + (q.2.2 - q.1.1.1))]
        else if decide (q.2.2 < 2 * q.1.1.1 + q.1.1.2) = true then
          [(q.2.1, 2 * (q.1.1.1 + 2 * q.1.2) + (q.2.2 - 2 * q.1.1.1))]
        else if q.2.2 < 2 * q.1.1.1 + q.1.1.2 + q.1.2 then
          let d' := q.1.1.1 + 2 * q.1.2
          let r := q.2.2 - (2 * q.1.1.1 + q.1.1.2)
          [(q.2.1, q.1.1.1 + r), (q.2.1, d' + q.1.1.1 + q.1.2 + r)]
        else [] := by
    funext q; dsimp only [ramseySubstTerm]
    by_cases h1 : q.2.2 < q.1.1.1
    · simp [h1]
    · by_cases h2 : q.2.2 < 2 * q.1.1.1
      · simp [h1, h2]
      · by_cases h3 : q.2.2 < 2 * q.1.1.1 + q.1.1.2
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  rw [heq]; exact h1234

/-- `ramseySubstExpr` is computable in polynomial time (with binary `(d, m, b)`). -/
theorem computableInPolyTime_ramseySubstExpr :
    ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × LinExpr =>
        ramseySubstExpr q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encNat encNat) encNat) encLinExpr) encLinExpr := by
  let encP := encPair (encPair encNat encNat) encNat
  have hc := computableInPolyTime_linExpr_const.comp' (ComputableInPolyTime.snd encP encLinExpr)
  have hts := computableInPolyTime_linExpr_terms.comp' (ComputableInPolyTime.snd encP encLinExpr)
  have hflat := ComputableInPolyTime.flatMapWith computableInPolyTime_ramseySubstTerm
    (ComputableInPolyTime.fst encP encLinExpr) hts
  exact (computableInPolyTime_linExpr_mk hc hflat).of_enc_eq fun _ => rfl

/-- `ramseySubstBody` is computable in polynomial time. -/
theorem computableInPolyTime_ramseySubstBody :
    ComputableInPolyTime ramseySubstBody encRamseyLinInput (encBoolFormula encLinAtom) := by
  have hdimU := computableInPolyTime_ramseyLinInput_dim
  have hmU := computableInPolyTime_ramseyLinInput_numFree
  have hbU := computableInPolyTime_ramseyLinInput_numBound
  have hbody := computableInPolyTime_ramseyLinInput_body
  have hdim := computableInPolyTime_unaryToNat.comp' hdimU
  have hm := computableInPolyTime_unaryToNat.comp' hmU
  have hb := computableInPolyTime_unaryToNat.comp' hbU
  have hpar := ComputableInPolyTime.prod (ComputableInPolyTime.prod hdim hm) hb
  let encP := encPair (encPair encNat encNat) encNat
  have hsubstAtom : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × LinAtom =>
      ramseySubstAtom q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encP encLinAtom) encLinAtom := by
    have hlt := computableInPolyTime_linAtom_lt.comp' computableInPolyTime_ramseySubstExpr
    have heq := computableInPolyTime_linAtom_eq.comp' computableInPolyTime_ramseySubstExpr
    have hsum := ComputableInPolyTime.sumElimSnd (ea := encLinExpr) (eb := encLinExpr) (eg := encP)
      (ed := encLinAtom)
      (left := fun p e => LinAtom.lt (ramseySubstExpr p.1.1 p.1.2 p.2 e))
      (right := fun p e => LinAtom.eq (ramseySubstExpr p.1.1 p.1.2 p.2 e))
      hlt heq
    have hconv : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × LinAtom => (q.1, q.2.toSum))
        (encPair encP encLinAtom) (encPair encP (encSum encLinExpr encLinExpr)) :=
      ComputableInPolyTime.prod (ComputableInPolyTime.fst encP encLinAtom)
        (computableInPolyTime_linAtom_toSum.comp' (ComputableInPolyTime.snd encP encLinAtom))
    exact (hsum.comp' hconv).of_enc_eq fun q => by
      rcases q with ⟨pol, a⟩; cases a <;> rfl
  have hmapBody : ComputableInPolyTime
      (fun inp : RamseyLinInput =>
        inp.body.map (ramseySubstAtom inp.dim inp.numFree inp.numBound))
      encRamseyLinInput (encBoolFormula encLinAtom) := by
    have heq : (fun inp : RamseyLinInput =>
          inp.body.map (ramseySubstAtom inp.dim inp.numFree inp.numBound)) =
        fun inp => inp.body.bind
          (fun a => .atom (ramseySubstAtom inp.dim inp.numFree inp.numBound a)) := by
      funext inp
      induction inp.body with
      | atom _ => rfl
      | tt => rfl
      | ff => rfl
      | not _ ih => simp [ih]
      | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
      | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    rw [heq]
    exact computableInPolyTime_boolFormula_bind
      (f := fun (p : (ℕ × ℕ) × ℕ) a => BoolFormula.atom (ramseySubstAtom p.1.1 p.1.2 p.2 a))
      (computableInPolyTime_boolFormula_atom hsubstAtom) hpar hbody
  have hd' := ComputableInPolyTime.binary_add' hdim
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hb)
  have hxneqItem : ComputableInPolyTime (fun q : ℕ × ℕ =>
      BoolFormula.or (.atom (.lt ((LinExpr.var q.2).sub (.var (q.1 + q.2)))))
        (.atom (.lt ((LinExpr.var (q.1 + q.2)).sub (.var q.2)))))
      (encPair encNat encUnary) (encBoolFormula encLinAtom) := by
    have hd'q := ComputableInPolyTime.fst encNat encUnary
    have hlq := computableInPolyTime_unaryToNat.comp' (ComputableInPolyTime.snd encNat encUnary)
    have hdl := ComputableInPolyTime.binary_add' hd'q hlq
    exact computableInPolyTime_boolFormula_or
      (computableInPolyTime_boolFormula_atom
        (computableInPolyTime_linAtom_lt.comp'
          (computableInPolyTime_linExpr_sub (computableInPolyTime_linExpr_var hlq)
            (computableInPolyTime_linExpr_var hdl))))
      (computableInPolyTime_boolFormula_atom
        (computableInPolyTime_linAtom_lt.comp'
          (computableInPolyTime_linExpr_sub (computableInPolyTime_linExpr_var hdl)
            (computableInPolyTime_linExpr_var hlq))))
  have hxneq : ComputableInPolyTime
      (fun inp : RamseyLinInput => ramseyXNeqY inp.dim (inp.dim + 2 * inp.numBound))
      encRamseyLinInput (encBoolFormula encLinAtom) :=
    (computableInPolyTime_boolFormula_disjList encLinAtom).comp'
      (ComputableInPolyTime.mapWith hxneqItem hd' (ComputableInPolyTime.range.comp' hdimU))
  exact computableInPolyTime_boolFormula_and hmapBody hxneq

/-! ### Step 2: `liaPosAtom`, `liaRExpr`/`liaSExpr`/`liaTZExpr`, and `elimRamseyLIA` -/

private theorem computableInPolyTime_liaPosAtom :
    ComputableInPolyTime liaPosAtom (encPair encBool encLinAtom) (encBoolFormula encLinExpr) := by
  have hsub1 : ComputableInPolyTime (fun e : LinExpr => (⟨e.const - 1, e.terms⟩ : LinExpr))
      encLinExpr encLinExpr :=
    computableInPolyTime_linExpr_mk
      (ComputableInPolyTime.intBin_sub.comp'
        (ComputableInPolyTime.prod computableInPolyTime_linExpr_const
          (ComputableInPolyTime.const (1 : ℤ))))
      computableInPolyTime_linExpr_terms
  have hnegSub1 : ComputableInPolyTime
      (fun e : LinExpr => (⟨-e.const - 1, e.terms.map fun p => (-p.1, p.2)⟩ : LinExpr))
      encLinExpr encLinExpr := by
    have h := hsub1.comp' computableInPolyTime_linExpr_neg
    exact h.of_enc_eq fun e => by simp
  have hlt : ComputableInPolyTime (fun q : Bool × LinExpr => liaPosAtom (q.1, .lt q.2))
      (encPair encBool encLinExpr) (encBoolFormula encLinExpr) :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.fst encBool encLinExpr)
      (computableInPolyTime_boolFormula_atom (ComputableInPolyTime.snd encBool encLinExpr))
      (computableInPolyTime_boolFormula_atom
        (hnegSub1.comp' (ComputableInPolyTime.snd encBool encLinExpr)))).of_enc_eq fun q => by
      cases q.1 <;> rfl
  have heq : ComputableInPolyTime (fun q : Bool × LinExpr => liaPosAtom (q.1, .eq q.2))
      (encPair encBool encLinExpr) (encBoolFormula encLinExpr) :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.fst encBool encLinExpr)
      (computableInPolyTime_boolFormula_and
        (computableInPolyTime_boolFormula_atom
          (hsub1.comp' (ComputableInPolyTime.snd encBool encLinExpr)))
        (computableInPolyTime_boolFormula_atom
          (hnegSub1.comp' (ComputableInPolyTime.snd encBool encLinExpr))))
      (computableInPolyTime_boolFormula_or
        (computableInPolyTime_boolFormula_atom (ComputableInPolyTime.snd encBool encLinExpr))
        (computableInPolyTime_boolFormula_atom
          (computableInPolyTime_linExpr_neg.comp'
            (ComputableInPolyTime.snd encBool encLinExpr))))).of_enc_eq fun q => by
      cases q.1 <;> rfl
  have hsum := ComputableInPolyTime.sumElimSnd (ea := encLinExpr) (eb := encLinExpr) (eg := encBool)
    (ed := encBoolFormula encLinExpr)
    (left := fun pol e => liaPosAtom (pol, .lt e))
    (right := fun pol e => liaPosAtom (pol, .eq e)) hlt heq
  have hconv : ComputableInPolyTime (fun q : Bool × LinAtom => (q.1, q.2.toSum))
      (encPair encBool encLinAtom) (encPair encBool (encSum encLinExpr encLinExpr)) :=
    ComputableInPolyTime.prod (ComputableInPolyTime.fst encBool encLinAtom)
      (computableInPolyTime_linAtom_toSum.comp' (ComputableInPolyTime.snd encBool encLinAtom))
  exact (hsum.comp' hconv).of_enc_eq fun q => by
    rcases q with ⟨pol, a⟩; cases a <;> rfl

private theorem cpt_liaTerm_p1 :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℤ × ℕ) => q.1.1)
      (encPair (encPair encNat encNat) (encPair encIntBin encNat)) encNat :=
  (ComputableInPolyTime.fst encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encIntBin encNat))

private theorem cpt_liaTerm_p2 :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℤ × ℕ) => q.1.2)
      (encPair (encPair encNat encNat) (encPair encIntBin encNat)) encNat :=
  (ComputableInPolyTime.snd encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encIntBin encNat))

private theorem cpt_liaTerm_coeff :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℤ × ℕ) => q.2.1)
      (encPair (encPair encNat encNat) (encPair encIntBin encNat)) encIntBin :=
  (ComputableInPolyTime.fst encIntBin encNat).comp'
    (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encIntBin encNat))

private theorem cpt_liaTerm_var :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℤ × ℕ) => q.2.2)
      (encPair (encPair encNat encNat) (encPair encIntBin encNat)) encNat :=
  (ComputableInPolyTime.snd encIntBin encNat).comp'
    (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encIntBin encNat))

private theorem cpt_filterMap_terms
    {f : (ℕ × ℕ) × (ℤ × ℕ) → Option (ℤ × ℕ)} {g : (ℕ × ℕ) × (ℤ × ℕ) → List (ℤ × ℕ)}
    (hg : ComputableInPolyTime g (encPair (encPair encNat encNat) (encPair encIntBin encNat))
      (encList (encPair encIntBin encNat)))
    (hfg : ∀ a p, g (a, p) = match f (a, p) with | some y => [y] | none => []) :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × LinExpr => q.2.terms.filterMap (fun p => f (q.1, p)))
      (encPair (encPair encNat encNat) encLinExpr) (encList (encPair encIntBin encNat)) := by
  let encP := encPair encNat encNat
  have hflat := ComputableInPolyTime.flatMapWith hg (ComputableInPolyTime.fst encP encLinExpr)
    (computableInPolyTime_linExpr_terms.comp' (ComputableInPolyTime.snd encP encLinExpr))
  refine hflat.of_enc_eq fun q => ?_
  congr 1
  induction q.2.terms with
  | nil => rfl
  | cons p rest ih =>
    rw [List.flatMap_cons, List.filterMap_cons, hfg]
    cases f (q.1, p) <;> simp [ih]

/-- `liaRExpr` is computable in polynomial time. -/
theorem computableInPolyTime_liaRExpr :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × LinExpr => liaRExpr q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encNat) encLinExpr) encLinExpr := by
  let encP := encPair encNat encNat
  let encTerm := encPair encIntBin encNat
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℤ × ℕ) =>
      if q.2.2 < q.1.1 then [(q.2.1, q.1.2 + q.2.2)] else [])
      (encPair encP encTerm) (encList encTerm) := by
    let encQ := encPair encP encTerm
    have hnil : ComputableInPolyTime (fun _ : (ℕ × ℕ) × (ℤ × ℕ) => ([] : List (ℤ × ℕ)))
        encQ (encList encTerm) := ComputableInPolyTime.const []
    have hsing := (ComputableInPolyTime.cons encTerm).comp'
      (ComputableInPolyTime.prod
        (ComputableInPolyTime.prod cpt_liaTerm_coeff
          (ComputableInPolyTime.binary_add' cpt_liaTerm_p2 cpt_liaTerm_var)) hnil)
    exact (ComputableInPolyTime.ite
      (ComputableInPolyTime.binary_lt' cpt_liaTerm_var cpt_liaTerm_p1) hsing hnil).of_enc_eq
      fun q => by by_cases h : q.2.2 < q.1.1 <;> simp [h]
  have hterms : ComputableInPolyTime (fun q : (ℕ × ℕ) × LinExpr => (liaRExpr q.1.1 q.1.2 q.2).terms)
      (encPair encP encLinExpr) (encList encTerm) :=
    (cpt_filterMap_terms (f := fun q => if q.2.2 < q.1.1 then some (q.2.1, q.1.2 + q.2.2) else none)
      hstep (fun a p => by split_ifs <;> rfl)).of_enc_eq fun _ => rfl
  exact computableInPolyTime_linExpr_mk (ComputableInPolyTime.const (0 : ℤ)) hterms

/-- `liaSExpr` is computable in polynomial time. -/
theorem computableInPolyTime_liaSExpr :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × LinExpr => liaSExpr q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encNat) encLinExpr) encLinExpr := by
  let encP := encPair encNat encNat
  let encTerm := encPair encIntBin encNat
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℤ × ℕ) =>
      if q.1.1 ≤ q.2.2 ∧ q.2.2 < 2 * q.1.1 then [(-q.2.1, q.1.2 + (q.2.2 - q.1.1))] else [])
      (encPair encP encTerm) (encList encTerm) := by
    let encQ := encPair encP encTerm
    have hd' := cpt_liaTerm_p1
    have hbase := cpt_liaTerm_p2
    have hp1 := cpt_liaTerm_coeff
    have hp2 := cpt_liaTerm_var
    have h2d' := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hd'
    have hcond := ComputableInPolyTime.bool_and.comp'
      (ComputableInPolyTime.prod
        (ComputableInPolyTime.binary_le' hd' hp2)
        (ComputableInPolyTime.binary_lt' hp2 h2d'))
    have hnil : ComputableInPolyTime (fun _ : (ℕ × ℕ) × (ℤ × ℕ) => ([] : List (ℤ × ℕ)))
        encQ (encList encTerm) := ComputableInPolyTime.const []
    have hsing := (ComputableInPolyTime.cons encTerm).comp'
      (ComputableInPolyTime.prod
        (ComputableInPolyTime.prod (ComputableInPolyTime.intBin_neg.comp' hp1)
          (ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.binary_sub' hp2 hd')))
        hnil)
    exact (ComputableInPolyTime.ite hcond hsing hnil).of_enc_eq fun q => by
      by_cases h : q.1.1 ≤ q.2.2 ∧ q.2.2 < 2 * q.1.1 <;> simp [h]
  have hterms : ComputableInPolyTime (fun q : (ℕ × ℕ) × LinExpr => (liaSExpr q.1.1 q.1.2 q.2).terms)
      (encPair encP encLinExpr) (encList encTerm) :=
    (cpt_filterMap_terms (f := fun q => if q.1.1 ≤ q.2.2 ∧ q.2.2 < 2 * q.1.1
      then some (-q.2.1, q.1.2 + (q.2.2 - q.1.1)) else none)
      hstep (fun a p => by split_ifs <;> rfl)).of_enc_eq fun _ => rfl
  exact computableInPolyTime_linExpr_mk (ComputableInPolyTime.const (0 : ℤ)) hterms

/-- `liaTZExpr` is computable in polynomial time. -/
theorem computableInPolyTime_liaTZExpr :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × LinExpr => liaTZExpr q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encNat) encLinExpr) encLinExpr := by
  let encP := encPair encNat encNat
  let encTerm := encPair encIntBin encNat
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℤ × ℕ) =>
      if 2 * q.1.1 ≤ q.2.2 ∧ q.2.2 < 2 * q.1.1 + q.1.2 then [(-q.2.1, q.2.2 - 2 * q.1.1)] else [])
      (encPair encP encTerm) (encList encTerm) := by
    let encQ := encPair encP encTerm
    have hd' := cpt_liaTerm_p1
    have hm := cpt_liaTerm_p2
    have hp1 := cpt_liaTerm_coeff
    have hp2 := cpt_liaTerm_var
    have h2d' := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hd'
    have h2d'm := ComputableInPolyTime.binary_add' h2d' hm
    have hcond := ComputableInPolyTime.bool_and.comp'
      (ComputableInPolyTime.prod
        (ComputableInPolyTime.binary_le' h2d' hp2)
        (ComputableInPolyTime.binary_lt' hp2 h2d'm))
    have hnil : ComputableInPolyTime (fun _ : (ℕ × ℕ) × (ℤ × ℕ) => ([] : List (ℤ × ℕ)))
        encQ (encList encTerm) := ComputableInPolyTime.const []
    have hsing := (ComputableInPolyTime.cons encTerm).comp'
      (ComputableInPolyTime.prod
        (ComputableInPolyTime.prod (ComputableInPolyTime.intBin_neg.comp' hp1)
          (ComputableInPolyTime.binary_sub' hp2 h2d'))
        hnil)
    exact (ComputableInPolyTime.ite hcond hsing hnil).of_enc_eq fun q => by
      by_cases h : 2 * q.1.1 ≤ q.2.2 ∧ q.2.2 < 2 * q.1.1 + q.1.2 <;> simp [h]
  have hterms : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × LinExpr => (liaTZExpr q.1.1 q.1.2 q.2).terms)
      (encPair encP encLinExpr) (encList encTerm) :=
    (cpt_filterMap_terms (f := fun q => if 2 * q.1.1 ≤ q.2.2 ∧ q.2.2 < 2 * q.1.1 + q.1.2
      then some (-q.2.1, q.2.2 - 2 * q.1.1) else none)
      hstep (fun a p => by split_ifs <;> rfl)).of_enc_eq fun _ => rfl
  have hc := ComputableInPolyTime.intBin_neg.comp'
    (computableInPolyTime_linExpr_const.comp' (ComputableInPolyTime.snd encP encLinExpr))
  exact computableInPolyTime_linExpr_mk hc hterms

private theorem computableInPolyTime_liaBaseVar {γ : Type} {encIn : γ ↪ List Bool}
    {m d' k : γ → ℕ} (offset : ℕ)
    (hm : ComputableInPolyTime m encIn encNat)
    (hd' : ComputableInPolyTime d' encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => m x + 2 * d' x + 5 * k x + offset) encIn encNat :=
  ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hm
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hd'))
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 5) hk))
    (ComputableInPolyTime.const offset)

private theorem computableInPolyTime_liaThetaItem :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => liaThetaAtom q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encNat) encUnary) (encBoolFormula encLinAtom) := by
  have hmQ := (ComputableInPolyTime.fst encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) encUnary)
  have hd'Q := (ComputableInPolyTime.snd encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) encUnary)
  have hkQ := computableInPolyTime_unaryToNat.comp'
    (ComputableInPolyTime.snd (encPair encNat encNat) encUnary)
  have hp1 := computableInPolyTime_liaBaseVar 1 hmQ hd'Q hkQ
  have hp2 := computableInPolyTime_liaBaseVar 2 hmQ hd'Q hkQ
  have hw1 := computableInPolyTime_liaBaseVar 3 hmQ hd'Q hkQ
  have hw2 := computableInPolyTime_liaBaseVar 4 hmQ hd'Q hkQ
  exact computableInPolyTime_boolFormula_and (computableInPolyTime_mkBoolDom hw1)
    (computableInPolyTime_boolFormula_and (computableInPolyTime_mkBoolDom hw2)
      (computableInPolyTime_boolFormula_or
        (computableInPolyTime_boolFormula_and
          (computableInPolyTime_boolFormula_atom
            (computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hw1)
              (ComputableInPolyTime.const LinExpr.zero)))
          (computableInPolyTime_boolFormula_atom
            (computableInPolyTime_linAtom_mkLt (computableInPolyTime_linExpr_var hp1)
              (computableInPolyTime_linExpr_var hp2))))
        (computableInPolyTime_boolFormula_atom
          (computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hw2)
            (ComputableInPolyTime.const (LinExpr.ofConst 1))))))

private theorem computableInPolyTime_liaGammaItem :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × (LinExpr × ℕ) =>
        liaGammaAtom q.1.1 q.1.2 q.2.2 q.2.1)
      (encPair (encPair encNat encNat) (encPair encLinExpr encUnary))
      (encBoolFormula encLinAtom) := by
  have hmQ := (ComputableInPolyTime.fst encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encLinExpr encUnary))
  have hd'Q := (ComputableInPolyTime.snd encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encLinExpr encUnary))
  have heQ := (ComputableInPolyTime.fst encLinExpr encUnary).comp'
    (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encLinExpr encUnary))
  have hkQ := computableInPolyTime_unaryToNat.comp'
    ((ComputableInPolyTime.snd encLinExpr encUnary).comp'
      (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encLinExpr encUnary)))
  have hqQ : ComputableInPolyTime (fun q : (ℕ × ℕ) × (LinExpr × ℕ) =>
      liaQVar q.1.1 q.1.2 q.2.2)
      (encPair (encPair encNat encNat) (encPair encLinExpr encUnary)) encNat :=
    (computableInPolyTime_liaBaseVar 0 hmQ hd'Q hkQ).of_enc_eq fun q => by simp [liaQVar_eq]
  have hp1 := computableInPolyTime_liaBaseVar 1 hmQ hd'Q hkQ
  have hp2 := computableInPolyTime_liaBaseVar 2 hmQ hd'Q hkQ
  have hw1 := computableInPolyTime_liaBaseVar 3 hmQ hd'Q hkQ
  have hw2 := computableInPolyTime_liaBaseVar 4 hmQ hd'Q hkQ
  have hmd'Sum := ComputableInPolyTime.binary_add' hmQ hd'Q
  have hr0 := computableInPolyTime_liaRExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd'Q hmQ) heQ)
  have hrs := computableInPolyTime_liaRExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd'Q hmd'Sum) heQ)
  have hs0 := computableInPolyTime_liaSExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd'Q hmQ) heQ)
  have hss := computableInPolyTime_liaSExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd'Q hmd'Sum) heQ)
  have htz := computableInPolyTime_liaTZExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd'Q hmQ) heQ)
  have hg0 := computableInPolyTime_linExpr_add hs0 htz
  have hc1 := computableInPolyTime_boolFormula_imp
    (computableInPolyTime_boolFormula_atom
      (computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hw1)
        (ComputableInPolyTime.const LinExpr.zero)))
    (computableInPolyTime_boolFormula_and
      (computableInPolyTime_linAtom_mkLe hr0 (computableInPolyTime_linExpr_var hp1))
      (computableInPolyTime_linAtom_mkLe hrs (ComputableInPolyTime.const LinExpr.zero)))
  have hc2 := computableInPolyTime_boolFormula_imp
    (computableInPolyTime_boolFormula_atom
      (computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hw2)
        (ComputableInPolyTime.const LinExpr.zero)))
    (computableInPolyTime_boolFormula_and
      (computableInPolyTime_linAtom_mkLe (computableInPolyTime_linExpr_var hp2) hg0)
      (computableInPolyTime_linAtom_mkLe (ComputableInPolyTime.const LinExpr.zero) hss))
  have hc3 := computableInPolyTime_boolFormula_imp
    (computableInPolyTime_boolFormula_atom
      (computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hw2)
        (ComputableInPolyTime.const (LinExpr.ofConst 1))))
    (computableInPolyTime_boolFormula_atom
      (computableInPolyTime_linAtom_mkLt (ComputableInPolyTime.const LinExpr.zero) hss))
  exact computableInPolyTime_boolFormula_imp
    (computableInPolyTime_boolFormula_atom
      (computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hqQ)
        (ComputableInPolyTime.const (LinExpr.ofConst 1))))
    (computableInPolyTime_boolFormula_and hc1 (computableInPolyTime_boolFormula_and hc2 hc3))

private theorem computableInPolyTime_liaPhiPrimeAtom :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × LinExpr =>
        LinAtom.mkEq (.var (liaQVar q.1.1.1 q.1.1.2 q.1.2)) (.ofConst 1))
      (encPair (encPair (encPair encNat encNat) encUnary) encLinExpr) encLinAtom := by
  have hmA := (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) encUnary).comp'
      (ComputableInPolyTime.fst (encPair (encPair encNat encNat) encUnary) encLinExpr))
  have hd'A := (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) encUnary).comp'
      (ComputableInPolyTime.fst (encPair (encPair encNat encNat) encUnary) encLinExpr))
  have hkA := computableInPolyTime_unaryToNat.comp'
    ((ComputableInPolyTime.snd (encPair encNat encNat) encUnary).comp'
      (ComputableInPolyTime.fst (encPair (encPair encNat encNat) encUnary) encLinExpr))
  have hqA : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × LinExpr => liaQVar q.1.1.1 q.1.1.2 q.1.2)
      (encPair (encPair (encPair encNat encNat) encUnary) encLinExpr) encNat :=
    (computableInPolyTime_liaBaseVar 0 hmA hd'A hkA).of_enc_eq fun q => by simp [liaQVar_eq]
  exact computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hqA)
    (ComputableInPolyTime.const (LinExpr.ofConst 1))

private theorem computableInPolyTime_liaQDomItem :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => mkBoolDom (liaQVar q.1.1 q.1.2 q.2))
      (encPair (encPair encNat encNat) encUnary) (encBoolFormula encLinAtom) := by
  have hmQ := (ComputableInPolyTime.fst encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) encUnary)
  have hd'Q := (ComputableInPolyTime.snd encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) encUnary)
  have hkQ := computableInPolyTime_unaryToNat.comp'
    (ComputableInPolyTime.snd (encPair encNat encNat) encUnary)
  have hqQ : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => liaQVar q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encNat) encUnary) encNat :=
    (computableInPolyTime_liaBaseVar 0 hmQ hd'Q hkQ).of_enc_eq fun q => by simp [liaQVar_eq]
  exact computableInPolyTime_mkBoolDom hqQ

private theorem computableInPolyTime_liaStepNeItem :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        BoolFormula.not (.atom (LinAtom.mkEq (.var (q.1.1 + q.1.2 + q.2)) .zero)))
      (encPair (encPair encNat encNat) encUnary) (encBoolFormula encLinAtom) := by
  have hmQ := (ComputableInPolyTime.fst encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) encUnary)
  have hd'Q := (ComputableInPolyTime.snd encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) encUnary)
  have hlQ := computableInPolyTime_unaryToNat.comp'
    (ComputableInPolyTime.snd (encPair encNat encNat) encUnary)
  have hvar := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' hmQ hd'Q) hlQ
  exact computableInPolyTime_boolFormula_not
    (computableInPolyTime_boolFormula_atom
      (computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hvar)
        (ComputableInPolyTime.const LinExpr.zero)))

private theorem computableInPolyTime_ramseyLIAPosBody :
    ComputableInPolyTime ramseyLIAPosBody encRamseyLinInput (encBoolFormula encLinExpr) := by
  have hnnf := (computableInPolyTime_boolFormula_toNNF encLinAtom).comp'
    computableInPolyTime_ramseySubstBody
  exact computableInPolyTime_boolFormula_bind (f := fun (_ : Unit) p => liaPosAtom p)
    (computableInPolyTime_liaPosAtom.comp'
      (ComputableInPolyTime.snd encUnit (encPair encBool encLinAtom)))
    (ComputableInPolyTime.const ()) hnnf

private theorem computableInPolyTime_liaDPrimeU :
    ComputableInPolyTime (fun inp : RamseyLinInput => inp.dim + 2 * inp.numBound)
      encRamseyLinInput encUnary :=
  ComputableInPolyTime.unary_add' computableInPolyTime_ramseyLinInput_dim
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 2)
      computableInPolyTime_ramseyLinInput_numBound)

private theorem computableInPolyTime_liaMDPrime :
    ComputableInPolyTime (fun inp : RamseyLinInput => (inp.numFree, inp.dim + 2 * inp.numBound))
      encRamseyLinInput (encPair encNat encNat) :=
  ComputableInPolyTime.prod
    (computableInPolyTime_unaryToNat.comp' computableInPolyTime_ramseyLinInput_numFree)
    (computableInPolyTime_unaryToNat.comp' computableInPolyTime_liaDPrimeU)

private theorem computableInPolyTime_liaAtoms :
    ComputableInPolyTime (fun inp : RamseyLinInput => (ramseyLIAPosBody inp).atoms)
      encRamseyLinInput (encList encLinExpr) :=
  (computableInPolyTime_boolFormula_atoms encLinExpr).comp' computableInPolyTime_ramseyLIAPosBody

private theorem computableInPolyTime_liaNU :
    ComputableInPolyTime (fun inp : RamseyLinInput => (ramseyLIAPosBody inp).atoms.length)
      encRamseyLinInput encUnary :=
  (ComputableInPolyTime.length_list encLinExpr).comp' computableInPolyTime_liaAtoms

private theorem computableInPolyTime_elimRamseyLIA_phiPrime :
    ComputableInPolyTime (fun inp : RamseyLinInput =>
        (ramseyLIAPosBody inp).mapAtomsIdx fun k _ =>
          LinAtom.mkEq (.var (liaQVar inp.numFree (inp.dim + 2 * inp.numBound) k)) (.ofConst 1))
      encRamseyLinInput (encBoolFormula encLinAtom) := by
  let f : (ℕ × ℕ) → ℕ → LinExpr → LinAtom :=
    fun p k _ => LinAtom.mkEq (.var (liaQVar p.1 p.2 k)) (.ofConst 1)
  have h := computableInPolyTime_boolFormula_mapAtomsIdx (f := f)
    computableInPolyTime_liaPhiPrimeAtom computableInPolyTime_liaMDPrime
    computableInPolyTime_ramseyLIAPosBody
  have heq : (fun inp : RamseyLinInput =>
        (ramseyLIAPosBody inp).mapAtomsIdx fun k _ =>
          LinAtom.mkEq (.var (liaQVar inp.numFree (inp.dim + 2 * inp.numBound) k)) (.ofConst 1)) =
      fun inp : RamseyLinInput =>
        (ramseyLIAPosBody inp).mapAtomsIdx (f (inp.numFree, inp.dim + 2 * inp.numBound)) := by
    funext inp
    exact congrArg (fun g => (ramseyLIAPosBody inp).mapAtomsIdx g)
      (funext fun _ => funext fun _ => rfl)
  rw [heq]; exact h

private theorem computableInPolyTime_elimRamseyLIA_qDom :
    ComputableInPolyTime (fun inp : RamseyLinInput =>
        BoolFormula.conjList ((List.range (ramseyLIAPosBody inp).atoms.length).map fun k =>
          mkBoolDom (liaQVar inp.numFree (inp.dim + 2 * inp.numBound) k)))
      encRamseyLinInput (encBoolFormula encLinAtom) :=
  (computableInPolyTime_boolFormula_conjList encLinAtom).comp'
    (ComputableInPolyTime.mapWith computableInPolyTime_liaQDomItem computableInPolyTime_liaMDPrime
      (ComputableInPolyTime.range.comp' computableInPolyTime_liaNU))

private theorem computableInPolyTime_elimRamseyLIA_theta :
    ComputableInPolyTime (fun inp : RamseyLinInput =>
        BoolFormula.conjList ((List.range (ramseyLIAPosBody inp).atoms.length).map fun k =>
          liaThetaAtom inp.numFree (inp.dim + 2 * inp.numBound) k))
      encRamseyLinInput (encBoolFormula encLinAtom) :=
  (computableInPolyTime_boolFormula_conjList encLinAtom).comp'
    (ComputableInPolyTime.mapWith computableInPolyTime_liaThetaItem computableInPolyTime_liaMDPrime
      (ComputableInPolyTime.range.comp' computableInPolyTime_liaNU))

private theorem computableInPolyTime_elimRamseyLIA_stepNe :
    ComputableInPolyTime (fun inp : RamseyLinInput =>
        liaStepNeZero inp.numFree (inp.dim + 2 * inp.numBound))
      encRamseyLinInput (encBoolFormula encLinAtom) :=
  (computableInPolyTime_boolFormula_disjList encLinAtom).comp'
    (ComputableInPolyTime.mapWith computableInPolyTime_liaStepNeItem computableInPolyTime_liaMDPrime
      (ComputableInPolyTime.range.comp' computableInPolyTime_liaDPrimeU))

private theorem computableInPolyTime_elimRamseyLIA_gammas :
    ComputableInPolyTime (fun inp : RamseyLinInput =>
        BoolFormula.conjList ((ramseyLIAPosBody inp).atoms.zipIdx.map fun p =>
          liaGammaAtom inp.numFree (inp.dim + 2 * inp.numBound) p.2 p.1))
      encRamseyLinInput (encBoolFormula encLinAtom) :=
  (computableInPolyTime_boolFormula_conjList encLinAtom).comp'
    (ComputableInPolyTime.mapWith computableInPolyTime_liaGammaItem computableInPolyTime_liaMDPrime
      ((ComputableInPolyTime.zipIdx encLinExpr).comp' computableInPolyTime_liaAtoms))

private theorem computableInPolyTime_elimRamseyLIA_body :
    ComputableInPolyTime (fun inp : RamseyLinInput => (elimRamseyLIA inp).body)
      encRamseyLinInput (encBoolFormula encLinAtom) := by
  have h := computableInPolyTime_boolFormula_and computableInPolyTime_elimRamseyLIA_phiPrime
    (computableInPolyTime_boolFormula_and computableInPolyTime_elimRamseyLIA_qDom
      (computableInPolyTime_boolFormula_and computableInPolyTime_elimRamseyLIA_theta
        (computableInPolyTime_boolFormula_and computableInPolyTime_elimRamseyLIA_stepNe
          computableInPolyTime_elimRamseyLIA_gammas)))
  have heq : (fun inp : RamseyLinInput => (elimRamseyLIA inp).body) = _ :=
    funext fun _ => rfl
  rw [heq]; exact h

/-- **Theorem `main-presburger`** (polynomial-time computability, `main.tex:1073-1078`):
`elimRamseyLIA` is computable in polynomial time. -/
theorem computableInPolyTime_elimRamseyLIA :
    ComputableInPolyTime elimRamseyLIA encRamseyLinInput encExLinFormula := by
  have hdimU := computableInPolyTime_ramseyLinInput_dim
  have hmU := computableInPolyTime_ramseyLinInput_numFree
  have hbU := computableInPolyTime_ramseyLinInput_numBound
  have hd'U : ComputableInPolyTime (fun inp : RamseyLinInput => inp.dim + 2 * inp.numBound)
      encRamseyLinInput encUnary :=
    ComputableInPolyTime.unary_add' hdimU
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 2) hbU)
  have hNU : ComputableInPolyTime
      (fun inp : RamseyLinInput => (ramseyLIAPosBody inp).atoms.length)
      encRamseyLinInput encUnary :=
    (ComputableInPolyTime.length_list encLinExpr).comp'
      ((computableInPolyTime_boolFormula_atoms encLinExpr).comp'
        computableInPolyTime_ramseyLIAPosBody)
  have hnumBoundU : ComputableInPolyTime (fun inp : RamseyLinInput => (elimRamseyLIA inp).numBound)
      encRamseyLinInput encUnary :=
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 2) hd'U)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 5) hNU))
    |>.of_enc_eq fun _ => rfl
  have hpack := ComputableInPolyTime.prod hmU
    (ComputableInPolyTime.prod hnumBoundU computableInPolyTime_elimRamseyLIA_body)
  exact hpack.of_enc_eq fun _ => rfl

/-- **Theorem `main-presburger`** (`main.tex:1073-1078`):
Given an existential Presburger formula `φ(x, y, z)`, `elimRamseyLIA` constructs in polynomial time
an existential Presburger formula of linear size equivalent to `∃^ram x, y : φ(x, y, z)`. -/
theorem thm_main_presburger :
    ∃ (f : RamseyLinInput → ExLinFormula) (C C₀ : ℕ),
      ComputableInPolyTime f encRamseyLinInput encExLinFormula ∧
      (∀ inp : RamseyLinInput, (f inp).numFree = inp.numFree) ∧
      (∀ inp : RamseyLinInput, (f inp).size ≤ C * inp.size + C₀) ∧
      (∀ (inp : RamseyLinInput) (z : Fin inp.numFree → ℤ)
          (hfree : (f inp).numFree = inp.numFree),
        (f inp).Sat ℤ (fun i => z ⟨i.val, hfree ▸ i.isLt⟩) ↔ inp.Holds ℤ z) := by
  refine ⟨elimRamseyLIA, 20000, 2000, computableInPolyTime_elimRamseyLIA,
    fun _ => rfl, size_elimRamseyLIA_le, fun inp z _ => elimRamseyLIA_sat_iff inp z⟩

end Papers.arxiv_2311_04031
