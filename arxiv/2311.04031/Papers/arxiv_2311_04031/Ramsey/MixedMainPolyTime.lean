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

public import Papers.arxiv_2311_04031.Complexity.LIASat
public import Papers.arxiv_2311_04031.Complexity.LIRASat
public import Papers.arxiv_2311_04031.Complexity.LRASat
public import Papers.arxiv_2311_04031.LIRA.DecompositionPolyTime
public import Papers.arxiv_2311_04031.Ramsey.MixedMain
public import Papers.arxiv_2311_04031.Ramsey.PresburgerMainPolyTime
public import Papers.arxiv_2311_04031.Ramsey.RealMainPolyTime
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Polynomial-Time Mixed LIRA Ramsey Elimination and `NP`-Completeness

This module completes Section 6 (`main.tex:1741-1809`) by proving polynomial-time computability of
`elimRamseyLIRA`, establishing the main mixed LIRA theorems, and proving infinite-clique
`NP`-completeness:

* `Papers.arxiv_2311_04031.computableInPolyTime_elimRamseyLIRA`: polynomial-time computability of
  `elimRamseyLIRA`.
* `Papers.arxiv_2311_04031.thm_mixed_main`: **Theorem `thm:mixed-main`** (`main.tex:1743-1746`).
* `Papers.arxiv_2311_04031.thm_mixed_rational_main`: **Theorem `thm:mixed-rational-main`**
  (`main.tex:1800-1803`).
* `Papers.arxiv_2311_04031.infiniteCliqueLIRA_npComplete`,
  `Papers.arxiv_2311_04031.infiniteCliqueLIRAQ_npComplete`,
  `Papers.arxiv_2311_04031.infiniteCliqueLIA_npComplete`,
  `Papers.arxiv_2311_04031.infiniteCliqueLRA_npComplete`,
  `Papers.arxiv_2311_04031.infiniteCliqueLRAQ_npComplete`:
  **Corollary `lira-infinite-clique-np`** (`main.tex:1786-1798`).
-/

public section

namespace Papers.arxiv_2311_04031

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Part 1: `LIRATerm` / `LIRAAtom` / `unitLinAtomToLIRA` Polynomial-Time Combinators -/

private theorem computableInPolyTime_liraTerm_of_tokens {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → LIRATerm}
    (hf : ComputableInPolyTime (fun x => (f x).tokens) encIn (encList encLIRATok)) :
    ComputableInPolyTime f encIn encLIRATerm :=
  hf.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_liraTerm_var {γ : Type} {encIn : γ ↪ List Bool}
    {v : γ → ℕ} (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => LIRATerm.var (v x)) encIn encLIRATerm := by
  apply computableInPolyTime_liraTerm_of_tokens
  have htok : ComputableInPolyTime (fun x => (Sum.inr (Sum.inl (v x)) : LIRATok))
      encIn encLIRATok :=
    (ComputableInPolyTime.sumInr encIntBin (encSum encNat (encFinEnum (Fin 3)))).comp'
      ((ComputableInPolyTime.sumInl encNat (encFinEnum (Fin 3))).comp' hv)
  exact (ComputableInPolyTime.cons encLIRATok).comp'
    (ComputableInPolyTime.prod htok (ComputableInPolyTime.const []))

private theorem computableInPolyTime_liraTerm_floor {γ : Type} {encIn : γ ↪ List Bool}
    {t : γ → LIRATerm} (ht : ComputableInPolyTime t encIn encLIRATerm) :
    ComputableInPolyTime (fun x => LIRATerm.floor (t x)) encIn encLIRATerm := by
  apply computableInPolyTime_liraTerm_of_tokens
  have htt : ComputableInPolyTime (fun x => (t x).tokens) encIn (encList encLIRATok) :=
    (ComputableInPolyTime.of_eq (f := LIRATerm.tokens) fun _ => rfl).comp' ht
  exact (ComputableInPolyTime.cons encLIRATok).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.const (.inr (.inr 2))) htt)

private theorem computableInPolyTime_liraTerm_add {γ : Type} {encIn : γ ↪ List Bool}
    {t₁ t₂ : γ → LIRATerm}
    (h₁ : ComputableInPolyTime t₁ encIn encLIRATerm)
    (h₂ : ComputableInPolyTime t₂ encIn encLIRATerm) :
    ComputableInPolyTime (fun x => LIRATerm.add (t₁ x) (t₂ x)) encIn encLIRATerm := by
  apply computableInPolyTime_liraTerm_of_tokens
  have ht₁ : ComputableInPolyTime (fun x => (t₁ x).tokens) encIn (encList encLIRATok) :=
    (ComputableInPolyTime.of_eq (f := LIRATerm.tokens) fun _ => rfl).comp' h₁
  have ht₂ : ComputableInPolyTime (fun x => (t₂ x).tokens) encIn (encList encLIRATok) :=
    (ComputableInPolyTime.of_eq (f := LIRATerm.tokens) fun _ => rfl).comp' h₂
  have happ := (ComputableInPolyTime.listAppend encLIRATok).comp'
    (ComputableInPolyTime.prod ht₁ ht₂)
  exact (ComputableInPolyTime.cons encLIRATok).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.const (.inr (.inr 0))) happ)

private theorem computableInPolyTime_liraAtom_eq {γ : Type} {encIn : γ ↪ List Bool}
    {t₁ t₂ : γ → LIRATerm}
    (h₁ : ComputableInPolyTime t₁ encIn encLIRATerm)
    (h₂ : ComputableInPolyTime t₂ encIn encLIRATerm) :
    ComputableInPolyTime (fun x => LIRAAtom.eq (t₁ x) (t₂ x)) encIn encLIRAAtom :=
  ((ComputableInPolyTime.sumInr (encPair encLIRATerm encLIRATerm)
    (encPair encLIRATerm encLIRATerm)).comp' (ComputableInPolyTime.prod h₁ h₂)).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_liraAtom_lt {γ : Type} {encIn : γ ↪ List Bool}
    {t₁ t₂ : γ → LIRATerm}
    (h₁ : ComputableInPolyTime t₁ encIn encLIRATerm)
    (h₂ : ComputableInPolyTime t₂ encIn encLIRATerm) :
    ComputableInPolyTime (fun x => LIRAAtom.lt (t₁ x) (t₂ x)) encIn encLIRAAtom :=
  ((ComputableInPolyTime.sumInl (encPair encLIRATerm encLIRATerm)
    (encPair encLIRATerm encLIRATerm)).comp' (ComputableInPolyTime.prod h₁ h₂)).of_enc_eq
    fun _ => rfl

private theorem tokens_foldl_add (f : ℤ × ℕ → LIRATerm) (init : LIRATerm)
    (ls : List (ℤ × ℕ)) :
    (ls.foldl (fun acc p => LIRATerm.add acc (f p)) init).tokens =
      List.replicate ls.length (.inr (.inr 0)) ++ init.tokens ++
        ls.flatMap (fun p => (f p).tokens) := by
  induction ls generalizing init with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, List.length_cons, List.flatMap_cons]
    rw [ih (.add init (f p))]
    simp only [LIRATerm.tokens_add,       List.replicate_succ', List.append_assoc, List.cons_append,
      List.nil_append]

private theorem tokens_unitLinExprToLIRA (ren : ℕ → ℕ) (e : LinExpr) :
    (unitLinExprToLIRA ren e).tokens =
      List.replicate e.terms.length (.inr (.inr 0)) ++
        ([Sum.inl e.const] ++ e.terms.flatMap (fun p => (unitTermToLIRA ren p).tokens)) := by
  rw [unitLinExprToLIRA_eq, tokens_foldl_add, List.append_assoc]
  rfl

private theorem computableInPolyTime_unitTermToLIRA_tokens {π : Type} {encP : π ↪ List Bool}
    {ren : π → ℕ → ℕ}
    (hren : ComputableInPolyTime (fun q : π × ℕ => ren q.1 q.2) (encPair encP encNat) encNat) :
    ComputableInPolyTime (fun q : π × (ℤ × ℕ) => (unitTermToLIRA (ren q.1) q.2).tokens)
      (encPair encP (encPair encIntBin encNat)) (encList encLIRATok) := by
  let enc := encPair encP (encPair encIntBin encNat)
  have hp : ComputableInPolyTime (fun q : π × (ℤ × ℕ) => q.1) enc encP :=
    ComputableInPolyTime.fst encP (encPair encIntBin encNat)
  have hc : ComputableInPolyTime (fun q : π × (ℤ × ℕ) => q.2.1) enc encIntBin :=
    (ComputableInPolyTime.fst encIntBin encNat).comp'
      (ComputableInPolyTime.snd encP (encPair encIntBin encNat))
  have hv : ComputableInPolyTime (fun q : π × (ℤ × ℕ) => q.2.2) enc encNat :=
    (ComputableInPolyTime.snd encIntBin encNat).comp'
      (ComputableInPolyTime.snd encP (encPair encIntBin encNat))
  have hrv : ComputableInPolyTime (fun q : π × (ℤ × ℕ) => ren q.1 q.2.2) enc encNat :=
    hren.comp' (ComputableInPolyTime.prod hp hv)
  have hvarTok : ComputableInPolyTime (fun q : π × (ℤ × ℕ) => (Sum.inr (Sum.inl (ren q.1 q.2.2)) :
      LIRATok)) enc encLIRATok :=
    (ComputableInPolyTime.sumInr encIntBin (encSum encNat (encFinEnum (Fin 3)))).comp'
      ((ComputableInPolyTime.sumInl encNat (encFinEnum (Fin 3))).comp' hrv)
  have hposList : ComputableInPolyTime (fun q : π × (ℤ × ℕ) =>
      ([Sum.inr (Sum.inl (ren q.1 q.2.2))] : List LIRATok)) enc (encList encLIRATok) :=
    (ComputableInPolyTime.cons encLIRATok).comp'
      (ComputableInPolyTime.prod hvarTok (ComputableInPolyTime.const []))
  have hnegList : ComputableInPolyTime (fun q : π × (ℤ × ℕ) =>
      ([Sum.inr (Sum.inr 1), Sum.inr (Sum.inl (ren q.1 q.2.2))] : List LIRATok))
      enc (encList encLIRATok) :=
    (ComputableInPolyTime.cons encLIRATok).comp'
      (ComputableInPolyTime.prod (ComputableInPolyTime.const (.inr (.inr 1))) hposList)
  have hzeroList : ComputableInPolyTime (fun _ : π × (ℤ × ℕ) => ([Sum.inl 0] : List LIRATok))
      enc (encList encLIRATok) := ComputableInPolyTime.const ([Sum.inl 0] : List LIRATok)
  have his1 : ComputableInPolyTime (fun q : π × (ℤ × ℕ) => decide (q.2.1 - 1 = 0)) enc encBool :=
    ComputableInPolyTime.intBin_isZero.comp'
      (ComputableInPolyTime.intBin_sub' hc (ComputableInPolyTime.const 1))
  have hism1 : ComputableInPolyTime (fun q : π × (ℤ × ℕ) => decide (q.2.1 + 1 = 0))
      enc encBool :=
    ComputableInPolyTime.intBin_isZero.comp'
      (ComputableInPolyTime.intBin_add' hc (ComputableInPolyTime.const 1))
  have hite := ComputableInPolyTime.ite his1 hposList
    (ComputableInPolyTime.ite hism1 hnegList hzeroList)
  refine hite.of_enc_eq fun q => congrArg (encList encLIRATok) ?_
  dsimp only [unitTermToLIRA_eq]
  by_cases h1 : q.2.1 = 1
  · rw [h1]; rfl
  · by_cases hm1 : q.2.1 = -1
    · rw [hm1]; rfl
    · have h1' : ¬(q.2.1 - 1 = 0) := by omega
      have hm1' : ¬(q.2.1 + 1 = 0) := by omega
      simp only [h1, h1', hm1, hm1', decide_false, Bool.false_eq_true, ↓reduceIte,
        LIRATerm.tokens_const,           ]

private theorem computableInPolyTime_unitLinExprToLIRA {π : Type} {encP : π ↪ List Bool}
    {ren : π → ℕ → ℕ}
    (hren : ComputableInPolyTime (fun q : π × ℕ => ren q.1 q.2) (encPair encP encNat) encNat) :
    ComputableInPolyTime (fun q : π × LinExpr => unitLinExprToLIRA (ren q.1) q.2)
      (encPair encP encLinExpr) encLIRATerm := by
  apply computableInPolyTime_liraTerm_of_tokens
  have heq : (fun q : π × LinExpr => (unitLinExprToLIRA (ren q.1) q.2).tokens) =
      fun q => List.replicate q.2.terms.length (.inr (.inr 0)) ++
        ([Sum.inl q.2.const] ++ q.2.terms.flatMap (fun p => (unitTermToLIRA (ren q.1) p).tokens)) :=
    funext fun q => tokens_unitLinExprToLIRA (ren q.1) q.2
  rw [heq]
  let enc := encPair encP encLinExpr
  have hp := ComputableInPolyTime.fst encP encLinExpr
  have hconst := computableInPolyTime_linExpr_const.comp' (ComputableInPolyTime.snd encP encLinExpr)
  have hterms := computableInPolyTime_linExpr_terms.comp' (ComputableInPolyTime.snd encP encLinExpr)
  have hlen := (ComputableInPolyTime.length_list (encPair encIntBin encNat)).comp' hterms
  have hrep : ComputableInPolyTime
      (fun q : π × LinExpr => List.replicate q.2.terms.length (.inr (.inr 0) : LIRATok))
      enc (encList encLIRATok) :=
    ComputableInPolyTime.replicate hlen
      (ComputableInPolyTime.const (Sum.inr (Sum.inr 0) : LIRATok))
  have hcTok : ComputableInPolyTime (fun q : π × LinExpr => ([Sum.inl q.2.const] : List LIRATok))
      enc (encList encLIRATok) :=
    (ComputableInPolyTime.cons encLIRATok).comp'
      (ComputableInPolyTime.prod
        ((ComputableInPolyTime.sumInl encIntBin (encSum encNat (encFinEnum (Fin 3)))).comp' hconst)
        (ComputableInPolyTime.const []))
  have hfm : ComputableInPolyTime
      (fun q : π × LinExpr => q.2.terms.flatMap (fun p => (unitTermToLIRA (ren q.1) p).tokens))
      enc (encList encLIRATok) :=
    ComputableInPolyTime.flatMapWith (computableInPolyTime_unitTermToLIRA_tokens hren) hp hterms
  have hrhs := (ComputableInPolyTime.listAppend encLIRATok).comp'
    (ComputableInPolyTime.prod hcTok hfm)
  exact (ComputableInPolyTime.listAppend encLIRATok).comp' (ComputableInPolyTime.prod hrep hrhs)

private theorem computableInPolyTime_unitLinAtomToLIRA {π : Type} {encP : π ↪ List Bool}
    {ren : π → ℕ → ℕ}
    (hren : ComputableInPolyTime (fun q : π × ℕ => ren q.1 q.2) (encPair encP encNat) encNat) :
    ComputableInPolyTime (fun q : π × LinAtom => unitLinAtomToLIRA (ren q.1) q.2)
      (encPair encP encLinAtom) encLIRAAtom := by
  have hexpr := computableInPolyTime_unitLinExprToLIRA hren
  have hlt := computableInPolyTime_liraAtom_lt hexpr (ComputableInPolyTime.const (LIRATerm.const 0))
  have heq := computableInPolyTime_liraAtom_eq hexpr (ComputableInPolyTime.const (LIRATerm.const 0))
  have hsum := ComputableInPolyTime.sumElimSnd (ea := encLinExpr) (eb := encLinExpr)
    (eg := encP) (ed := encLIRAAtom)
    (left := fun p e => LIRAAtom.lt (unitLinExprToLIRA (ren p) e) (.const 0))
    (right := fun p e => LIRAAtom.eq (unitLinExprToLIRA (ren p) e) (.const 0)) hlt heq
  have hto : ComputableInPolyTime (fun q : π × LinAtom => (q.1, q.2.toSum))
      (encPair encP encLinAtom) (encPair encP (encSum encLinExpr encLinExpr)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine (hsum.comp' hto).of_enc_eq fun q => ?_
  cases q.2 <;> rfl

/-! ### Part 2: `mixedLIAInput`, `mixedLRAInput`, and `elimRamseyLIRA` in Polynomial Time -/

private theorem computableInPolyTime_ramseyLIRAInput_tuple :
    ComputableInPolyTime
      (fun inp : RamseyLIRAInput => (inp.dimSorts, inp.freeSorts, inp.boundSorts, inp.body))
      encRamseyLIRAInput
      (encPair (encList encBool)
        (encPair (encList encBool) (encPair (encList encBool) (encBoolFormula encLIRAAtom)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_ramseyLIRAInput_dimSorts :
    ComputableInPolyTime RamseyLIRAInput.dimSorts encRamseyLIRAInput (encList encBool) :=
  (ComputableInPolyTime.fst (encList encBool) _).comp' computableInPolyTime_ramseyLIRAInput_tuple

private theorem computableInPolyTime_ramseyLIRAInput_freeSorts :
    ComputableInPolyTime RamseyLIRAInput.freeSorts encRamseyLIRAInput (encList encBool) :=
  ((ComputableInPolyTime.fst (encList encBool) _).comp'
    (ComputableInPolyTime.snd (encList encBool) _)).comp'
    computableInPolyTime_ramseyLIRAInput_tuple

private theorem computableInPolyTime_ramseyLIRAInput_boundSorts :
    ComputableInPolyTime RamseyLIRAInput.boundSorts encRamseyLIRAInput (encList encBool) :=
  ((ComputableInPolyTime.fst (encList encBool) _).comp'
    ((ComputableInPolyTime.snd (encList encBool) _).comp'
      (ComputableInPolyTime.snd (encList encBool) _))).comp'
    computableInPolyTime_ramseyLIRAInput_tuple

private theorem computableInPolyTime_ramseyLIRAInput_body :
    ComputableInPolyTime RamseyLIRAInput.body encRamseyLIRAInput (encBoolFormula encLIRAAtom) :=
  ((ComputableInPolyTime.snd (encList encBool) _).comp'
    ((ComputableInPolyTime.snd (encList encBool) _).comp'
      (ComputableInPolyTime.snd (encList encBool) _))).comp'
    computableInPolyTime_ramseyLIRAInput_tuple

private theorem computableInPolyTime_mixedOrigEx :
    ComputableInPolyTime mixedOrigEx encRamseyLIRAInput encExLIRAFormula := by
  have hdd := (ComputableInPolyTime.listAppend encBool).comp'
    (ComputableInPolyTime.prod computableInPolyTime_ramseyLIRAInput_dimSorts
      computableInPolyTime_ramseyLIRAInput_dimSorts)
  have hfree := (ComputableInPolyTime.listAppend encBool).comp'
    (ComputableInPolyTime.prod hdd computableInPolyTime_ramseyLIRAInput_freeSorts)
  have hpack := ComputableInPolyTime.prod hfree
    (ComputableInPolyTime.prod computableInPolyTime_ramseyLIRAInput_boundSorts
      computableInPolyTime_ramseyLIRAInput_body)
  exact hpack.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_mixedDec :
    ComputableInPolyTime (fun inp : RamseyLIRAInput => decomposeLIRA (mixedOrigEx inp))
      encRamseyLIRAInput encExDecompFormula :=
  computableInPolyTime_decomposeLIRA.comp' computableInPolyTime_mixedOrigEx

private theorem computableInPolyTime_exDecomp_tuple :
    ComputableInPolyTime
      (fun φ : ExDecompFormula => (φ.numFree, φ.numBoundInt, φ.numBoundReal, φ.body))
      encExDecompFormula
      (encPair encUnary (encPair encUnary (encPair encUnary (encBoolFormula encDecompAtom)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_mixedBI :
    ComputableInPolyTime
      (fun inp : RamseyLIRAInput => (decomposeLIRA (mixedOrigEx inp)).numBoundInt)
      encRamseyLIRAInput encUnary :=
  ((ComputableInPolyTime.fst encUnary _).comp'
    (ComputableInPolyTime.snd encUnary _)).comp'
    (computableInPolyTime_exDecomp_tuple.comp' computableInPolyTime_mixedDec)

private theorem computableInPolyTime_mixedBR :
    ComputableInPolyTime
      (fun inp : RamseyLIRAInput => (decomposeLIRA (mixedOrigEx inp)).numBoundReal)
      encRamseyLIRAInput encUnary :=
  ((ComputableInPolyTime.fst encUnary _).comp'
    ((ComputableInPolyTime.snd encUnary _).comp' (ComputableInPolyTime.snd encUnary _))).comp'
    (computableInPolyTime_exDecomp_tuple.comp' computableInPolyTime_mixedDec)

private theorem computableInPolyTime_mixedNNF :
    ComputableInPolyTime mixedDecompNNF encRamseyLIRAInput
      (encBoolFormula (encPair encBool encDecompAtom)) := by
  have hbody : ComputableInPolyTime
      (fun inp : RamseyLIRAInput => (decomposeLIRA (mixedOrigEx inp)).body)
      encRamseyLIRAInput (encBoolFormula encDecompAtom) :=
    ((ComputableInPolyTime.snd encUnary _).comp'
      ((ComputableInPolyTime.snd encUnary _).comp' (ComputableInPolyTime.snd encUnary _))).comp'
      (computableInPolyTime_exDecomp_tuple.comp' computableInPolyTime_mixedDec)
  exact (computableInPolyTime_boolFormula_toNNF encDecompAtom).comp' hbody

private theorem computableInPolyTime_shiftBoundExpr :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × LinExpr => shiftBoundExpr q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encNat) encLinExpr) encLinExpr := by
  have hc := computableInPolyTime_linExpr_const.comp'
    (ComputableInPolyTime.snd (encPair encNat encNat) encLinExpr)
  have hterms := computableInPolyTime_linExpr_terms.comp'
    (ComputableInPolyTime.snd (encPair encNat encNat) encLinExpr)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℤ × ℕ) =>
        (q.2.1, if q.2.2 < q.1.1 then q.2.2 else q.2.2 + q.1.2))
      (encPair (encPair encNat encNat) (encPair encIntBin encNat)) (encPair encIntBin encNat) := by
    let encS := encPair (encPair encNat encNat) (encPair encIntBin encNat)
    have hnf := (ComputableInPolyTime.fst encNat encNat).comp'
      (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encIntBin encNat))
    have hsh := (ComputableInPolyTime.snd encNat encNat).comp'
      (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encIntBin encNat))
    have hco := (ComputableInPolyTime.fst encIntBin encNat).comp'
      (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encIntBin encNat))
    have hv := (ComputableInPolyTime.snd encIntBin encNat).comp'
      (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encIntBin encNat))
    have hlt := ComputableInPolyTime.binary_lt' hv hnf
    have hadd := ComputableInPolyTime.binary_add' hv hsh
    have hv' : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × (ℤ × ℕ) => if q.2.2 < q.1.1 then q.2.2 else q.2.2 + q.1.2)
        encS encNat :=
      (ComputableInPolyTime.ite hlt hv hadd).of_enc_eq fun q => by
        by_cases h : q.2.2 < q.1.1
        · simp only [h, decide_true, ↓reduceIte]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ComputableInPolyTime.prod hco hv'
  have hmap := ComputableInPolyTime.mapWith hstep
    (ComputableInPolyTime.fst (encPair encNat encNat) encLinExpr) hterms
  exact computableInPolyTime_linExpr_mk hc hmap

private theorem computableInPolyTime_shiftBoundAtom :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × LinAtom => shiftBoundAtom q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encNat) encLinAtom) encLinAtom := by
  have hlt := computableInPolyTime_linAtom_lt.comp' computableInPolyTime_shiftBoundExpr
  have heq := computableInPolyTime_linAtom_eq.comp' computableInPolyTime_shiftBoundExpr
  have hsum := ComputableInPolyTime.sumElimSnd (ea := encLinExpr) (eb := encLinExpr)
    (eg := encPair encNat encNat) (ed := encLinAtom)
    (left := fun p e => LinAtom.lt (shiftBoundExpr p.1 p.2 e))
    (right := fun p e => LinAtom.eq (shiftBoundExpr p.1 p.2 e)) hlt heq
  have hto : ComputableInPolyTime (fun q : (ℕ × ℕ) × LinAtom => (q.1, q.2.toSum))
      (encPair (encPair encNat encNat) encLinAtom)
      (encPair (encPair encNat encNat) (encSum encLinExpr encLinExpr)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine (hsum.comp' hto).of_enc_eq fun q => ?_
  cases q.2 <;> rfl

private theorem computableInPolyTime_mkMixedSplitAtom (isLia : Bool) :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ((Bool × DecompAtom) × ℕ) =>
        mkMixedSplitAtom isLia q.1.1.1 q.1.1.2 q.1.2 q.2.2 q.2.1)
      (encPair (encPair (encPair encNat encNat) encNat)
        (encPair (encPair encBool encDecompAtom) encUnary))
      (encBoolFormula encLinAtom) := by
  let encP := encPair (encPair encNat encNat) encNat
  let encWrapIn := encPair (encPair (encPair encP encUnary) encBool) encLinAtom
  have hwrap : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × Bool) × LinAtom) =>
        let d := q.1.1.1.1.1
        let m := q.1.1.1.1.2
        let N := q.1.1.1.2
        let k := q.1.1.2
        let pol := q.1.2
        let a := q.2
        let a' := shiftBoundAtom (2 * d + m) N a
        BoolFormula.imp (.atom (LinAtom.mkEq (.var (2 * d + m + k)) (.ofConst 1)))
          (if pol then .atom a' else .not (.atom a')))
      encWrapIn (encBoolFormula encLinAtom) := by
    have hpar := (ComputableInPolyTime.fst encP encUnary).comp'
      ((ComputableInPolyTime.fst (encPair encP encUnary) encBool).comp'
        (ComputableInPolyTime.fst _ encLinAtom))
    have hd := (ComputableInPolyTime.fst encNat encNat).comp'
      ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp' hpar)
    have hm := (ComputableInPolyTime.snd encNat encNat).comp'
      ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp' hpar)
    have hN := (ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp' hpar
    have hk := computableInPolyTime_unaryToNat.comp'
      ((ComputableInPolyTime.snd encP encUnary).comp'
        ((ComputableInPolyTime.fst (encPair encP encUnary) encBool).comp'
          (ComputableInPolyTime.fst _ encLinAtom)))
    have hpol := (ComputableInPolyTime.snd (encPair encP encUnary) encBool).comp'
      (ComputableInPolyTime.fst _ encLinAtom)
    have ha := ComputableInPolyTime.snd (encPair (encPair encP encUnary) encBool) encLinAtom
    have h2dm := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hd) hm
    have hqVar := ComputableInPolyTime.binary_add' h2dm hk
    have hlhs := computableInPolyTime_boolFormula_atom
      (computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hqVar)
        (ComputableInPolyTime.const (LinExpr.ofConst 1)))
    have ha' := computableInPolyTime_shiftBoundAtom.comp'
      (ComputableInPolyTime.prod (ComputableInPolyTime.prod h2dm hN) ha)
    have hpos := computableInPolyTime_boolFormula_atom ha'
    have hneg := computableInPolyTime_boolFormula_not hpos
    have hrhs := ComputableInPolyTime.ite hpol hpos hneg
    exact (computableInPolyTime_boolFormula_imp hlhs hrhs).of_enc_eq fun _ => rfl
  let encG := encPair (encPair encP encUnary) encBool
  have htt : ComputableInPolyTime (fun _ : ((((ℕ × ℕ) × ℕ) × ℕ) × Bool) × LinAtom =>
      (BoolFormula.tt : BoolFormula LinAtom))
      (encPair encG encLinAtom) (encBoolFormula encLinAtom) :=
    ComputableInPolyTime.const (BoolFormula.tt : BoolFormula LinAtom)
  have hsum := ComputableInPolyTime.sumElimSnd (ea := encLinAtom) (eb := encLinAtom)
    (eg := encG) (ed := encBoolFormula encLinAtom)
    (left := fun p a => if isLia then
        BoolFormula.imp (.atom (LinAtom.mkEq (.var (2 * p.1.1.1.1 + p.1.1.1.2 + p.1.2))
          (.ofConst 1))) (if p.2 then .atom (shiftBoundAtom (2 * p.1.1.1.1 + p.1.1.1.2) p.1.1.2 a)
            else .not (.atom (shiftBoundAtom (2 * p.1.1.1.1 + p.1.1.1.2) p.1.1.2 a)))
      else .tt)
    (right := fun p a => if isLia then .tt else
        BoolFormula.imp (.atom (LinAtom.mkEq (.var (2 * p.1.1.1.1 + p.1.1.1.2 + p.1.2))
          (.ofConst 1))) (if p.2 then .atom (shiftBoundAtom (2 * p.1.1.1.1 + p.1.1.1.2) p.1.1.2 a)
            else .not (.atom (shiftBoundAtom (2 * p.1.1.1.1 + p.1.1.1.2) p.1.1.2 a))))
    (by cases isLia with
      | false => exact htt.of_enc_eq fun _ => rfl
      | true => exact hwrap.of_enc_eq fun _ => rfl)
    (by cases isLia with
      | false => exact hwrap.of_enc_eq fun _ => rfl
      | true => exact htt.of_enc_eq fun _ => rfl)
  let encIn := encPair encP (encPair (encPair encBool encDecompAtom) encUnary)
  have hp := ComputableInPolyTime.fst encP (encPair (encPair encBool encDecompAtom) encUnary)
  have hpair := (ComputableInPolyTime.fst (encPair encBool encDecompAtom) encUnary).comp'
    (ComputableInPolyTime.snd encP (encPair (encPair encBool encDecompAtom) encUnary))
  have hk := (ComputableInPolyTime.snd (encPair encBool encDecompAtom) encUnary).comp'
    (ComputableInPolyTime.snd encP (encPair (encPair encBool encDecompAtom) encUnary))
  have hpol := (ComputableInPolyTime.fst encBool encDecompAtom).comp' hpair
  have hda : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ((Bool × DecompAtom) × ℕ) => q.2.1.2.toSum)
      encIn (encSum encLinAtom encLinAtom) :=
    (ComputableInPolyTime.of_eq (f := DecompAtom.toSum) fun _ => rfl).comp'
      ((ComputableInPolyTime.snd encBool encDecompAtom).comp' hpair)
  have harg := ComputableInPolyTime.prod
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hp hk) hpol) hda
  refine (hsum.comp' harg).of_enc_eq fun q => ?_
  rcases q with ⟨⟨⟨d, m⟩, N⟩, ⟨⟨pol, da⟩, k⟩⟩
  cases isLia <;> cases da <;> simp

private theorem computableInPolyTime_mixedSplitInput (isLia : Bool) :
    ComputableInPolyTime
      (fun inp : RamseyLIRAInput => if isLia then mixedLIAInput inp else mixedLRAInput inp)
      encRamseyLIRAInput encRamseyLinInput := by
  have hdU : ComputableInPolyTime (fun inp : RamseyLIRAInput => inp.dimSorts.length)
      encRamseyLIRAInput encUnary :=
    (ComputableInPolyTime.length_list encBool).comp' computableInPolyTime_ramseyLIRAInput_dimSorts
  have hmU : ComputableInPolyTime (fun inp : RamseyLIRAInput => inp.freeSorts.length)
      encRamseyLIRAInput encUnary :=
    (ComputableInPolyTime.length_list encBool).comp' computableInPolyTime_ramseyLIRAInput_freeSorts
  have hatoms : ComputableInPolyTime (fun inp : RamseyLIRAInput => (mixedDecompNNF inp).atoms)
      encRamseyLIRAInput (encList (encPair encBool encDecompAtom)) :=
    (computableInPolyTime_boolFormula_atoms (encPair encBool encDecompAtom)).comp'
      computableInPolyTime_mixedNNF
  have hNU : ComputableInPolyTime (fun inp : RamseyLIRAInput => (mixedDecompNNF inp).atoms.length)
      encRamseyLIRAInput encUnary :=
    (ComputableInPolyTime.length_list (encPair encBool encDecompAtom)).comp' hatoms
  have hpar : ComputableInPolyTime
      (fun inp : RamseyLIRAInput =>
        ((inp.dimSorts.length, inp.freeSorts.length), (mixedDecompNNF inp).atoms.length))
      encRamseyLIRAInput (encPair (encPair encNat encNat) encNat) :=
    ComputableInPolyTime.prod
      (ComputableInPolyTime.prod
        (computableInPolyTime_unaryToNat.comp' hdU)
        (computableInPolyTime_unaryToNat.comp' hmU))
      (computableInPolyTime_unaryToNat.comp' hNU)
  have hzip := (ComputableInPolyTime.zipIdx (encPair encBool encDecompAtom)).comp' hatoms
  have hlist := ComputableInPolyTime.mapWith (computableInPolyTime_mkMixedSplitAtom isLia) hpar hzip
  have hbody := (computableInPolyTime_boolFormula_conjList encLinAtom).comp' hlist
  have hnumFree := ComputableInPolyTime.unary_add' hmU hNU
  have hnumBound : ComputableInPolyTime
      (fun inp : RamseyLIRAInput =>
        if isLia then (decomposeLIRA (mixedOrigEx inp)).numBoundInt
        else (decomposeLIRA (mixedOrigEx inp)).numBoundReal)
      encRamseyLIRAInput encUnary := by
    cases isLia
    · exact computableInPolyTime_mixedBR
    · exact computableInPolyTime_mixedBI
  have hpack := ComputableInPolyTime.prod hdU
    (ComputableInPolyTime.prod hnumFree (ComputableInPolyTime.prod hnumBound hbody))
  refine hpack.of_enc_eq fun inp => ?_
  cases isLia <;> rfl

private theorem computableInPolyTime_mixedLIAInput :
    ComputableInPolyTime mixedLIAInput encRamseyLIRAInput encRamseyLinInput :=
  computableInPolyTime_mixedSplitInput true

private theorem computableInPolyTime_mixedLRAInput :
    ComputableInPolyTime mixedLRAInput encRamseyLIRAInput encRamseyLinInput :=
  computableInPolyTime_mixedSplitInput false

private abbrev RamRenParam : Type := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))

private abbrev encRamRenParam : RamRenParam ↪ List Bool :=
  encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
    (encPair (encPair encNat encNat) encNat)

private theorem computableInPolyTime_renMixedRam :
    ComputableInPolyTime
      (fun q : RamRenParam × ℕ =>
        renMixedRam q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2.1.1 q.1.2.1.2 q.1.2.2 q.2)
      (encPair encRamRenParam encNat) encNat := by
  let enc := encPair encRamRenParam encNat
  have hp := ComputableInPolyTime.fst encRamRenParam encNat
  have hv := ComputableInPolyTime.snd encRamRenParam encNat
  have hm := (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) (encPair encNat encNat)).comp'
      ((ComputableInPolyTime.fst _ _).comp' hp))
  have hN := (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) (encPair encNat encNat)).comp'
      ((ComputableInPolyTime.fst _ _).comp' hp))
  have hbRam := (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.snd (encPair encNat encNat) (encPair encNat encNat)).comp'
      ((ComputableInPolyTime.fst _ _).comp' hp))
  have hoffZ := (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.snd (encPair encNat encNat) (encPair encNat encNat)).comp'
      ((ComputableInPolyTime.fst _ _).comp' hp))
  have hoffQ := (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp'
      ((ComputableInPolyTime.snd _ _).comp' hp))
  have hoffRam := (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp'
      ((ComputableInPolyTime.snd _ _).comp' hp))
  have hoffZero := (ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp'
    ((ComputableInPolyTime.snd _ _).comp' hp)
  have hmN := ComputableInPolyTime.binary_add' hm hN
  have hmNb := ComputableInPolyTime.binary_add' hmN hbRam
  have hb1 := ComputableInPolyTime.binary_add' hoffZ hv
  have hb2 := ComputableInPolyTime.binary_add' hoffQ (ComputableInPolyTime.binary_sub' hv hm)
  have hb3 := ComputableInPolyTime.binary_add' hoffRam (ComputableInPolyTime.binary_sub' hv hmN)
  have hite := ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hv hm) hb1
    (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hv hmN) hb2
      (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hv hmNb) hb3 hoffZero))
  refine hite.of_enc_eq fun q => ?_
  dsimp only [renMixedRam_eq]
  by_cases h1 : q.2 < q.1.1.1.1
  · simp only [h1, decide_true, ↓reduceIte]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : q.2 < q.1.1.1.1 + q.1.1.1.2
    · simp only [h2, decide_true, ↓reduceIte]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : q.2 < q.1.1.1.1 + q.1.1.1.2 + q.1.1.2.1
      · simp only [h3, decide_true, ↓reduceIte]
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]

private abbrev DiagRenParam : Type := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))))

private abbrev encDiagRenParam : DiagRenParam ↪ List Bool :=
  encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
    (encPair (encPair encNat encNat) (encPair encNat (encPair encNat encNat)))

private theorem computableInPolyTime_renMixedDiag :
    ComputableInPolyTime
      (fun q : DiagRenParam × ℕ =>
        renMixedDiag q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2
          q.1.2.1.1 q.1.2.1.2 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2)
      (encPair encDiagRenParam encNat) encNat := by
  let enc := encPair encDiagRenParam encNat
  have hp := ComputableInPolyTime.fst encDiagRenParam encNat
  have hv := ComputableInPolyTime.snd encDiagRenParam encNat
  have hd := (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) (encPair encNat encNat)).comp'
      ((ComputableInPolyTime.fst _ _).comp' hp))
  have hm := (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) (encPair encNat encNat)).comp'
      ((ComputableInPolyTime.fst _ _).comp' hp))
  have hN := (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.snd (encPair encNat encNat) (encPair encNat encNat)).comp'
      ((ComputableInPolyTime.fst _ _).comp' hp))
  have hbW := (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.snd (encPair encNat encNat) (encPair encNat encNat)).comp'
      ((ComputableInPolyTime.fst _ _).comp' hp))
  have hoffX := (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) _).comp'
      ((ComputableInPolyTime.snd _ _).comp' hp))
  have hoffZ := (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) _).comp'
      ((ComputableInPolyTime.snd _ _).comp' hp))
  have htail := (ComputableInPolyTime.snd (encPair encNat encNat) _).comp'
    ((ComputableInPolyTime.snd _ _).comp' hp)
  have hoffQ := (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp' htail
  have hoffW := (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp' htail)
  have hoffZero := (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp' htail)
  have h2d := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hd
  have h2dm := ComputableInPolyTime.binary_add' h2d hm
  have h2dmN := ComputableInPolyTime.binary_add' h2dm hN
  have h2dmNb := ComputableInPolyTime.binary_add' h2dmN hbW
  have hb1 := ComputableInPolyTime.binary_add' hoffX hv
  have hb2 := ComputableInPolyTime.binary_add' hoffX (ComputableInPolyTime.binary_sub' hv hd)
  have hb3 := ComputableInPolyTime.binary_add' hoffZ (ComputableInPolyTime.binary_sub' hv h2d)
  have hb4 := ComputableInPolyTime.binary_add' hoffQ (ComputableInPolyTime.binary_sub' hv h2dm)
  have hb5 := ComputableInPolyTime.binary_add' hoffW (ComputableInPolyTime.binary_sub' hv h2dmN)
  have hite := ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hv hd) hb1
    (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hv h2d) hb2
      (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hv h2dm) hb3
        (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hv h2dmN) hb4
          (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hv h2dmNb) hb5 hoffZero))))
  refine hite.of_enc_eq fun q => ?_
  dsimp only [renMixedDiag_eq]
  by_cases h1 : q.2 < q.1.1.1.1
  · simp only [h1, decide_true, ↓reduceIte]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : q.2 < 2 * q.1.1.1.1
    · simp only [h2, decide_true, ↓reduceIte]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : q.2 < 2 * q.1.1.1.1 + q.1.1.1.2
      · simp only [h3, decide_true, ↓reduceIte]
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : q.2 < 2 * q.1.1.1.1 + q.1.1.1.2 + q.1.1.2.1
        · simp only [h4, decide_true, ↓reduceIte]
        · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : q.2 < 2 * q.1.1.1.1 + q.1.1.1.2 + q.1.1.2.1 + q.1.1.2.2
          · simp only [h5, decide_true, ↓reduceIte]
          · simp only [h5, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem computableInPolyTime_exLin_numBound :
    ComputableInPolyTime ExLinFormula.numBound encExLinFormula encUnary :=
  ((ComputableInPolyTime.fst encUnary (encBoolFormula encLinAtom)).comp'
    (ComputableInPolyTime.snd encUnary _)).comp'
    (ComputableInPolyTime.of_eq (f := fun φ : ExLinFormula => (φ.numFree, φ.numBound, φ.body))
      fun _ => rfl)

private theorem computableInPolyTime_exLin_body :
    ComputableInPolyTime ExLinFormula.body encExLinFormula (encBoolFormula encLinAtom) :=
  ((ComputableInPolyTime.snd encUnary (encBoolFormula encLinAtom)).comp'
    (ComputableInPolyTime.snd encUnary _)).comp'
    (ComputableInPolyTime.of_eq (f := fun φ : ExLinFormula => (φ.numFree, φ.numBound, φ.body))
      fun _ => rfl)

/-- **Theorem `thm:mixed-main`** (polynomial-time computability, `main.tex:1743-1783`):
`elimRamseyLIRA` is computable in polynomial time. -/
theorem computableInPolyTime_elimRamseyLIRA :
    ComputableInPolyTime elimRamseyLIRA encRamseyLIRAInput encExLIRAFormula := by
  have hdU : ComputableInPolyTime (fun inp : RamseyLIRAInput => inp.dimSorts.length)
      encRamseyLIRAInput encUnary :=
    (ComputableInPolyTime.length_list encBool).comp' computableInPolyTime_ramseyLIRAInput_dimSorts
  have hmU : ComputableInPolyTime (fun inp : RamseyLIRAInput => inp.freeSorts.length)
      encRamseyLIRAInput encUnary :=
    (ComputableInPolyTime.length_list encBool).comp' computableInPolyTime_ramseyLIRAInput_freeSorts
  have hbIU := computableInPolyTime_mixedBI
  have hbRU := computableInPolyTime_mixedBR
  have hnnf := computableInPolyTime_mixedNNF
  have hNU : ComputableInPolyTime (fun inp : RamseyLIRAInput => (mixedDecompNNF inp).atoms.length)
      encRamseyLIRAInput encUnary :=
    (ComputableInPolyTime.length_list (encPair encBool encDecompAtom)).comp'
      ((computableInPolyTime_boolFormula_atoms (encPair encBool encDecompAtom)).comp' hnnf)
  have hliaInp := computableInPolyTime_mixedLIAInput
  have hlraInp := computableInPolyTime_mixedLRAInput
  have hliaRam := computableInPolyTime_elimRamseyLIA.comp' hliaInp
  have hlraRam := computableInPolyTime_elimRamseyLRA.comp' hlraInp
  have hliaRamBU := computableInPolyTime_exLin_numBound.comp' hliaRam
  have hlraRamBU := computableInPolyTime_exLin_numBound.comp' hlraRam
  have hliaRamBody := computableInPolyTime_exLin_body.comp' hliaRam
  have hlraRamBody := computableInPolyTime_exLin_body.comp' hlraRam
  have hliaDiagBody := computableInPolyTime_ramseyLinInput_body.comp' hliaInp
  have hlraDiagBody := computableInPolyTime_ramseyLinInput_body.comp' hlraInp
  have hd := computableInPolyTime_unaryToNat.comp' hdU
  have hm := computableInPolyTime_unaryToNat.comp' hmU
  have hbI := computableInPolyTime_unaryToNat.comp' hbIU
  have hbR := computableInPolyTime_unaryToNat.comp' hbRU
  have hN := computableInPolyTime_unaryToNat.comp' hNU
  have hliaRamB := computableInPolyTime_unaryToNat.comp' hliaRamBU
  have hlraRamB := computableInPolyTime_unaryToNat.comp' hlraRamBU
  have hoffZI := hm
  have hoffZR := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hm
  have hoffQ := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hm
  have hoffR := ComputableInPolyTime.binary_add' hoffQ hN
  have hoffLiaRam := ComputableInPolyTime.binary_add' hoffR (ComputableInPolyTime.const 1)
  have hoffLiaDiagX := ComputableInPolyTime.binary_add' hoffLiaRam hliaRamB
  have hoffLiaDiagW := ComputableInPolyTime.binary_add' hoffLiaDiagX hd
  have hoffLraRam := ComputableInPolyTime.binary_add' hoffLiaDiagW hbI
  have hoffLraDiagX := ComputableInPolyTime.binary_add' hoffLraRam hlraRamB
  have hoffLraDiagW := ComputableInPolyTime.binary_add' hoffLraDiagX hd
  have hoffZero := ComputableInPolyTime.binary_add' hoffLraDiagW hbR
  -- `boundSorts`
  have hrep := fun (c : RamseyLIRAInput → ℕ) (hc : ComputableInPolyTime c encRamseyLIRAInput
      encUnary) (b : Bool) =>
    ComputableInPolyTime.replicate hc (ComputableInPolyTime.const (encOut := encBool) b)
  have happ := fun {f g : RamseyLIRAInput → List Bool}
      (hf : ComputableInPolyTime f encRamseyLIRAInput (encList encBool))
      (hg : ComputableInPolyTime g encRamseyLIRAInput (encList encBool)) =>
    (ComputableInPolyTime.listAppend encBool).comp' (ComputableInPolyTime.prod hf hg)
  have hboundSorts : ComputableInPolyTime (fun inp : RamseyLIRAInput =>
      (elimRamseyLIRA inp).boundSorts) encRamseyLIRAInput (encList encBool) :=
    (happ (hrep _ hmU true)
      (happ (hrep _ hmU false)
        (happ (hrep _ hNU true)
          (happ (ComputableInPolyTime.const [true])
            (happ (hrep _ hliaRamBU true)
              (happ (hrep _ (ComputableInPolyTime.unary_add' hdU hbIU) true)
                (happ (hrep _ hlraRamBU false)
                  (hrep _ (ComputableInPolyTime.unary_add' hdU hbRU) false)))))))).of_enc_eq
      fun _ => congrArg (encList encBool) (by simp only [        elimRamseyLIRA_boundSorts,
        mixedDecompNNF_eq,
        List.append_assoc])
  -- `zLink`
  have hzLinkItem : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        BoolFormula.and
          (.atom (.eq (.var (q.1.1 + q.2)) (.floor (.var q.2))))
          (.atom (.eq (.add (.var (q.1.1 + q.2)) (.var (q.1.2 + q.2))) (.var q.2))))
      (encPair (encPair encNat encNat) encUnary) (encBoolFormula encLIRAAtom) := by
    have ho1 := (ComputableInPolyTime.fst encNat encNat).comp'
      (ComputableInPolyTime.fst (encPair encNat encNat) encUnary)
    have ho2 := (ComputableInPolyTime.snd encNat encNat).comp'
      (ComputableInPolyTime.fst (encPair encNat encNat) encUnary)
    have hi := computableInPolyTime_unaryToNat.comp'
      (ComputableInPolyTime.snd (encPair encNat encNat) encUnary)
    have hv1 := computableInPolyTime_liraTerm_var (ComputableInPolyTime.binary_add' ho1 hi)
    have hv2 := computableInPolyTime_liraTerm_var (ComputableInPolyTime.binary_add' ho2 hi)
    have hvi := computableInPolyTime_liraTerm_var hi
    exact computableInPolyTime_boolFormula_and
      (computableInPolyTime_boolFormula_atom
        (computableInPolyTime_liraAtom_eq hv1 (computableInPolyTime_liraTerm_floor hvi)))
      (computableInPolyTime_boolFormula_atom
        (computableInPolyTime_liraAtom_eq (computableInPolyTime_liraTerm_add hv1 hv2) hvi))
  have hzLink := (computableInPolyTime_boolFormula_conjList encLIRAAtom).comp'
    (ComputableInPolyTime.mapWith hzLinkItem
      (ComputableInPolyTime.prod hoffZI hoffZR) (ComputableInPolyTime.range.comp' hmU))
  -- `qDom`
  have hqDomItem : ComputableInPolyTime
      (fun q : ℕ × ℕ =>
        BoolFormula.or (.atom (.eq (.var (q.1 + q.2)) (.const 0)))
          (.atom (.eq (.var (q.1 + q.2)) (.const 1))))
      (encPair encNat encUnary) (encBoolFormula encLIRAAtom) := by
    have hv := computableInPolyTime_liraTerm_var
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.fst encNat encUnary)
        (computableInPolyTime_unaryToNat.comp' (ComputableInPolyTime.snd encNat encUnary)))
    exact computableInPolyTime_boolFormula_or
      (computableInPolyTime_boolFormula_atom
        (computableInPolyTime_liraAtom_eq hv (ComputableInPolyTime.const (LIRATerm.const 0))))
      (computableInPolyTime_boolFormula_atom
        (computableInPolyTime_liraAtom_eq hv (ComputableInPolyTime.const (LIRATerm.const 1))))
  have hqDom := (computableInPolyTime_boolFormula_conjList encLIRAAtom).comp'
    (ComputableInPolyTime.mapWith hqDomItem hoffQ (ComputableInPolyTime.range.comp' hNU))
  -- `rDom`
  have hrVar := computableInPolyTime_liraTerm_var hoffR
  have hrEq0 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_liraAtom_eq hrVar (ComputableInPolyTime.const (LIRATerm.const 0)))
  have hrEq1 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_liraAtom_eq hrVar (ComputableInPolyTime.const (LIRATerm.const 1)))
  have hrDom := computableInPolyTime_boolFormula_or hrEq0 hrEq1
  -- `sigma`
  have hsigAtom : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (Bool × DecompAtom) => LIRAAtom.eq (.var (q.1.1 + q.1.2)) (.const 1))
      (encPair (encPair encNat encUnary) (encPair encBool encDecompAtom)) encLIRAAtom := by
    have ho := (ComputableInPolyTime.fst encNat encUnary).comp'
      (ComputableInPolyTime.fst (encPair encNat encUnary) (encPair encBool encDecompAtom))
    have hk := computableInPolyTime_unaryToNat.comp'
      ((ComputableInPolyTime.snd encNat encUnary).comp'
        (ComputableInPolyTime.fst (encPair encNat encUnary) (encPair encBool encDecompAtom)))
    exact computableInPolyTime_liraAtom_eq
      (computableInPolyTime_liraTerm_var (ComputableInPolyTime.binary_add' ho hk))
      (ComputableInPolyTime.const (LIRATerm.const 1))
  have hsigma := computableInPolyTime_boolFormula_mapAtomsIdx
    (f := fun off k (_ : Bool × DecompAtom) => LIRAAtom.eq (.var (off + k)) (.const 1))
    hsigAtom hoffQ hnnf
  -- `liaRamF`, `liaDiagF`, `lraRamF`, `lraDiagF`
  have hunitRam := computableInPolyTime_unitLinAtomToLIRA
    (ren := fun (p : RamRenParam) v =>
      renMixedRam p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2 v)
    computableInPolyTime_renMixedRam
  have hunitDiag := computableInPolyTime_unitLinAtomToLIRA
    (ren := fun (p : DiagRenParam) v =>
      renMixedDiag p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2
        p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2 v)
    computableInPolyTime_renMixedDiag
  have hliaRamPar : ComputableInPolyTime
      (fun inp : RamseyLIRAInput =>
        (((inp.freeSorts.length, (mixedDecompNNF inp).atoms.length),
          ((elimRamseyLIA (mixedLIAInput inp)).numBound, inp.freeSorts.length)),
          ((3 * inp.freeSorts.length,
            3 * inp.freeSorts.length + (mixedDecompNNF inp).atoms.length + 1),
            3 * inp.freeSorts.length + (mixedDecompNNF inp).atoms.length + 1 +
              (elimRamseyLIA (mixedLIAInput inp)).numBound + inp.dimSorts.length +
              (decomposeLIRA (mixedOrigEx inp)).numBoundInt +
              (elimRamseyLRA (mixedLRAInput inp)).numBound + inp.dimSorts.length +
              (decomposeLIRA (mixedOrigEx inp)).numBoundReal)))
      encRamseyLIRAInput encRamRenParam :=
    ComputableInPolyTime.prod
      (ComputableInPolyTime.prod (ComputableInPolyTime.prod hm hN)
        (ComputableInPolyTime.prod hliaRamB hoffZI))
      (ComputableInPolyTime.prod (ComputableInPolyTime.prod hoffQ hoffLiaRam) hoffZero)
  have hliaRamF := computableInPolyTime_boolFormula_mapWith hunitRam hliaRamPar hliaRamBody
  have hliaDiagPar := ComputableInPolyTime.prod
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd hm)
      (ComputableInPolyTime.prod hN hbI))
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hoffLiaDiagX hoffZI)
      (ComputableInPolyTime.prod hoffQ (ComputableInPolyTime.prod hoffLiaDiagW hoffZero)))
  have hliaDiagF := computableInPolyTime_boolFormula_mapWith hunitDiag hliaDiagPar hliaDiagBody
  have hlraRamPar := ComputableInPolyTime.prod
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hm hN)
      (ComputableInPolyTime.prod hlraRamB hoffZR))
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hoffQ hoffLraRam) hoffZero)
  have hlraRamF := computableInPolyTime_boolFormula_mapWith hunitRam hlraRamPar hlraRamBody
  have hlraDiagPar := ComputableInPolyTime.prod
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd hm)
      (ComputableInPolyTime.prod hN hbR))
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hoffLraDiagX hoffZR)
      (ComputableInPolyTime.prod hoffQ (ComputableInPolyTime.prod hoffLraDiagW hoffZero)))
  have hlraDiagF := computableInPolyTime_boolFormula_mapWith hunitDiag hlraDiagPar hlraDiagBody
  have hintBr := computableInPolyTime_boolFormula_or hliaRamF
    (computableInPolyTime_boolFormula_and hrEq1 hliaDiagF)
  have hrealBr := computableInPolyTime_boolFormula_or hlraRamF
    (computableInPolyTime_boolFormula_and hrEq0 hlraDiagF)
  have hbody := computableInPolyTime_boolFormula_and hzLink
    (computableInPolyTime_boolFormula_and hqDom
      (computableInPolyTime_boolFormula_and hrDom
        (computableInPolyTime_boolFormula_and hsigma
          (computableInPolyTime_boolFormula_and hintBr hrealBr))))
  have hpack := ComputableInPolyTime.prod computableInPolyTime_ramseyLIRAInput_freeSorts
    (ComputableInPolyTime.prod hboundSorts hbody)
  refine hpack.of_enc_eq fun inp => congrArg
    (encPair (encList encBool) (encPair (encList encBool) (encBoolFormula encLIRAAtom))) ?_
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rfl

/-! ### Part 3: Main Theorems (`thm:mixed-main` and `thm:mixed-rational-main`) -/

/-- **Theorem `thm:mixed-main`** (`main.tex:1743-1746`):
Given an existential formula `φ(x, y, z)` in LIRA, `elimRamseyLIRA` constructs in polynomial time
an existential formula in LIRA of linear size equivalent to `∃^ram x, y : φ(x, y, z)` over `ℝ`. -/
theorem thm_mixed_main :
    ∃ (f : RamseyLIRAInput → ExLIRAFormula) (C C₀ : ℕ),
      ComputableInPolyTime f encRamseyLIRAInput encExLIRAFormula ∧
      (∀ inp : RamseyLIRAInput, (f inp).freeSorts = inp.freeSorts) ∧
      (∀ inp : RamseyLIRAInput, (f inp).size ≤ C * inp.size + C₀) ∧
      (∀ (inp : RamseyLIRAInput) (z : Fin inp.freeSorts.length → ℝ)
          (hfree : (f inp).freeSorts = inp.freeSorts),
        (f inp).Sat ℝ (fun i => z ⟨i.val, by rw [← hfree]; exact i.isLt⟩) ↔ inp.Holds ℝ z) :=
  ⟨elimRamseyLIRA, 3000000000, 300000000, computableInPolyTime_elimRamseyLIRA,
    fun _ => rfl, size_elimRamseyLIRA_le, fun inp z _ => elimRamseyLIRA_sat_iff_real inp z⟩

/-- **Theorem `thm:mixed-rational-main`** (`main.tex:1800-1803`):
Given an existential formula `φ(x, y, z)` over `⟨ℚ; +, <, ⌊·⌋, 1, 0⟩`, `elimRamseyLIRA` constructs
in polynomial time an existential formula of linear size equivalent to `∃^ram x, y : φ(x, y, z)`
over `ℚ`. -/
theorem thm_mixed_rational_main :
    ∃ (f : RamseyLIRAInput → ExLIRAFormula) (C C₀ : ℕ),
      ComputableInPolyTime f encRamseyLIRAInput encExLIRAFormula ∧
      (∀ inp : RamseyLIRAInput, (f inp).freeSorts = inp.freeSorts) ∧
      (∀ inp : RamseyLIRAInput, (f inp).size ≤ C * inp.size + C₀) ∧
      (∀ (inp : RamseyLIRAInput) (z : Fin inp.freeSorts.length → ℚ)
          (hfree : (f inp).freeSorts = inp.freeSorts),
        (f inp).Sat ℚ (fun i => z ⟨i.val, by rw [← hfree]; exact i.isLt⟩) ↔ inp.Holds ℚ z) :=
  ⟨elimRamseyLIRA, 3000000000, 300000000, computableInPolyTime_elimRamseyLIRA,
    fun _ => rfl, size_elimRamseyLIRA_le, fun inp z _ => elimRamseyLIRA_sat_iff_rat inp z⟩

/-! ### Part 4: **Corollary `lira-infinite-clique-np`** (`main.tex:1786-1798`) -/

/-- Closed input for the infinite clique problem `∃^ram x, y : ∃ w : body(x, y, w)` in Presburger
arithmetic or LRA (zero free parameter variables). -/
@[ext] structure ClosedRamseyLinInput where
  /-- Dimension `d` of the Ramsey-quantified tuples `x` and `y`. -/
  dim : ℕ
  /-- Number of inner existential variables `w`. -/
  numBound : ℕ
  /-- Quantifier-free matrix over `x` (`0..d-1`), `y` (`d..2d-1`), and `w` (`2d..2d+numBound-1`). -/
  body : BoolFormula LinAtom

/-- View a `ClosedRamseyLinInput` as a `RamseyLinInput` with `numFree = 0`. -/
@[expose] def ClosedRamseyLinInput.toRamseyLinInput (inp : ClosedRamseyLinInput) : RamseyLinInput :=
  { dim := inp.dim, numFree := 0, numBound := inp.numBound, body := inp.body }

/-- Encoding of `ClosedRamseyLinInput`. -/
@[expose] def encClosedRamseyLinInput : ClosedRamseyLinInput ↪ List Bool :=
  ⟨fun inp => encPair encUnary (encPair encUnary (encBoolFormula encLinAtom))
      (inp.dim, inp.numBound, inp.body), by
    intro a b h
    have hp := (encPair encUnary (encPair encUnary (encBoolFormula encLinAtom))).injective h
    exact ClosedRamseyLinInput.ext (congrArg Prod.fst hp) (congrArg (Prod.fst ∘ Prod.snd) hp)
      (congrArg (Prod.snd ∘ Prod.snd) hp)⟩

/-- Closed input for the infinite clique problem `∃^ram x, y : ∃ w : body(x, y, w)` in LIRA (zero
free parameter variables). -/
@[ext] structure ClosedRamseyLIRAInput where
  /-- Sorts (`true = ℤ`, `false = K`) of the Ramsey-quantified tuples `x` and `y`. -/
  dimSorts : List Bool
  /-- Sorts of the inner existential variables `w`. -/
  boundSorts : List Bool
  /-- Quantifier-free matrix over `x`, `y`, and `w`. -/
  body : BoolFormula LIRAAtom

/-- View a `ClosedRamseyLIRAInput` as a `RamseyLIRAInput` with `freeSorts = []`. -/
@[expose] def ClosedRamseyLIRAInput.toRamseyLIRAInput (inp : ClosedRamseyLIRAInput) :
    RamseyLIRAInput :=
  { dimSorts := inp.dimSorts, freeSorts := [], boundSorts := inp.boundSorts, body := inp.body }

/-- Encoding of `ClosedRamseyLIRAInput`. -/
@[expose] def encClosedRamseyLIRAInput : ClosedRamseyLIRAInput ↪ List Bool :=
  ⟨fun inp => encPair (encList encBool) (encPair (encList encBool) (encBoolFormula encLIRAAtom))
      (inp.dimSorts, inp.boundSorts, inp.body), by
    intro a b h
    have hp := (encPair (encList encBool)
      (encPair (encList encBool) (encBoolFormula encLIRAAtom))).injective h
    exact ClosedRamseyLIRAInput.ext (congrArg Prod.fst hp) (congrArg (Prod.fst ∘ Prod.snd) hp)
      (congrArg (Prod.snd ∘ Prod.snd) hp)⟩

/-- Infinite clique problem for existential Presburger formulas:
`∃^ram x, y : φ(x, y)` over `ℤ`. -/
@[expose] def InfiniteCliqueLIA : Set ClosedRamseyLinInput :=
  { inp | inp.toRamseyLinInput.Holds ℤ Fin.elim0 }

/-- Infinite clique problem for existential LRA formulas:
`∃^ram x, y : φ(x, y)` over `ℝ`. -/
@[expose] def InfiniteCliqueLRA : Set ClosedRamseyLinInput :=
  { inp | inp.toRamseyLinInput.Holds ℝ Fin.elim0 }

/-- Infinite clique problem for existential LRA formulas over `ℚ`. -/
@[expose] def InfiniteCliqueLRAQ : Set ClosedRamseyLinInput :=
  { inp | inp.toRamseyLinInput.Holds ℚ Fin.elim0 }

/-- Infinite clique problem for existential LIRA formulas:
`∃^ram x, y : φ(x, y)` over `ℝ` (`main.tex:1786-1798`). -/
@[expose] def InfiniteCliqueLIRA : Set ClosedRamseyLIRAInput :=
  { inp | inp.toRamseyLIRAInput.Holds ℝ Fin.elim0 }

/-- Infinite clique problem for existential rational mixed linear arithmetic formulas over `ℚ`. -/
@[expose] def InfiniteCliqueLIRAQ : Set ClosedRamseyLIRAInput :=
  { inp | inp.toRamseyLIRAInput.Holds ℚ Fin.elim0 }

/-- Shift all variables in a `LinExpr` upward by `k`. -/
@[expose] def shiftLinExpr (k : ℕ) (e : LinExpr) : LinExpr :=
  ⟨e.const, e.terms.map fun p => (p.1, p.2 + k)⟩

/-- Shift all variables in a `LinAtom` upward by `k`. -/
@[expose] def shiftLinAtom (k : ℕ) : LinAtom → LinAtom
  | .lt e => .lt (shiftLinExpr k e)
  | .eq e => .eq (shiftLinExpr k e)

/-- Shift all variables in a `LIRATerm` upward by `k`. -/
@[expose] def shiftLIRATerm (k : ℕ) : LIRATerm → LIRATerm
  | .const c => .const c
  | .var v => .var (v + k)
  | .add t₁ t₂ => .add (shiftLIRATerm k t₁) (shiftLIRATerm k t₂)
  | .neg t => .neg (shiftLIRATerm k t)
  | .floor t => .floor (shiftLIRATerm k t)

/-- Shift all variables in a `LIRAAtom` upward by `k`. -/
@[expose] def shiftLIRAAtom (k : ℕ) : LIRAAtom → LIRAAtom
  | .lt t₁ t₂ => .lt (shiftLIRATerm k t₁) (shiftLIRATerm k t₂)
  | .eq t₁ t₂ => .eq (shiftLIRATerm k t₁) (shiftLIRATerm k t₂)

/-- Reduction from existential linear satisfiability to the closed infinite clique problem
(`main.tex:1792-1794`): `φ` is satisfiable iff `∃^ram v, w : φ` (with `dim = 1`). -/
@[expose] def exLinToClosedRamsey (φ : ExLinFormula) : ClosedRamseyLinInput :=
  { dim := 1
    numBound := φ.numFree + φ.numBound
    body := φ.body.map (shiftLinAtom 2) }

/-- Reduction from existential LIRA satisfiability to the closed infinite clique problem
(`main.tex:1792-1794`): `φ` is satisfiable iff `∃^ram v, w : φ` (with `dimSorts = [true]`). -/
@[expose] def exLIRAToClosedRamsey (φ : ExLIRAFormula) : ClosedRamseyLIRAInput :=
  { dimSorts := [true]
    boundSorts := φ.freeSorts ++ φ.boundSorts
    body := φ.body.map (shiftLIRAAtom 2) }

private theorem eval_shiftLinExpr {R : Type*} [CommRing R] (k : ℕ) (e : LinExpr) (val : ℕ → R) :
    (shiftLinExpr k e).eval val = e.eval (fun i => val (i + k)) := by
  rcases e with ⟨c, ts⟩
  simp [shiftLinExpr, LinExpr.eval_eq_const_add_sum, List.map_map, Function.comp_def]

private theorem eval_shiftLinAtom {R : Type*} [CommRing R] [LT R] (k : ℕ) (a : LinAtom)
    (val : ℕ → R) :
    (shiftLinAtom k a).eval val ↔ a.eval (fun i => val (i + k)) := by
  cases a <;> simp [shiftLinAtom, eval_shiftLinExpr]

private theorem eval_shiftLIRATerm {R : Type*} [CommRing R] [LinearOrder R] [FloorRing R]
    (k : ℕ) (t : LIRATerm) (val : ℕ → R) :
    (shiftLIRATerm k t).eval val = t.eval (fun i => val (i + k)) := by
  induction t with
  | const c => rfl
  | var v => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [shiftLIRATerm, ih₁, ih₂]
  | neg t ih => simp [shiftLIRATerm, ih]
  | floor t ih => simp [shiftLIRATerm, ih]

private theorem eval_shiftLIRAAtom {R : Type*} [CommRing R] [LinearOrder R] [FloorRing R]
    (k : ℕ) (a : LIRAAtom) (val : ℕ → R) :
    (shiftLIRAAtom k a).eval val ↔ a.eval (fun i => val (i + k)) := by
  cases a <;> simp [shiftLIRAAtom, eval_shiftLIRATerm]

private theorem extend4_shift2_eq_extend2 {α : Type*} [Zero α] {m n k : ℕ}
    (hk : k = m + n) (a b : Fin 1 → α) (w : Fin k → α) (z : Fin m → α) (wb : Fin n → α)
    (hz : ∀ i : Fin m, w ⟨i.val, by omega⟩ = z i)
    (hwb : ∀ j : Fin n, w ⟨m + j.val, by omega⟩ = wb j) :
    (fun i => extend4 a b (Fin.elim0 : Fin 0 → α) w (i + 2)) = extend2 z wb := by
  funext i
  by_cases hi : i < m
  · rw [extend2_left _ _ hi, show i + 2 = 2 * 1 + 0 + i by omega,
      extend4_w _ _ _ _ (by omega : i < k)]
    exact hz ⟨i, hi⟩
  · by_cases hi2 : i - m < n
    · rw [extend2_of_right _ _ (i := i) (by omega) hi2, show i + 2 = 2 * 1 + 0 + i by omega,
        extend4_w _ _ _ _ (by omega : i < k)]
      simpa [show m + (i - m) = i by omega] using hwb ⟨i - m, hi2⟩
    · rw [extend2_ge _ _ (i := i) (by omega), extend4_ge _ _ _ _ (by omega)]

private theorem exLinToClosedRamsey_holds_iff {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (φ : ExLinFormula) :
    (exLinToClosedRamsey φ).toRamseyLinInput.Holds R Fin.elim0 ↔ φ.IsSat R := by
  constructor
  · rintro ⟨seq, _, hedge⟩
    obtain ⟨w, hw⟩ := hedge (Nat.zero_lt_one)
    dsimp only [ClosedRamseyLinInput.toRamseyLinInput, exLinToClosedRamsey] at hw
    rw [BoolFormula.eval_map] at hw
    have hw' : φ.body.eval (LinAtom.eval fun i =>
        extend4 (seq 0) (seq 1) Fin.elim0 w (i + 2)) :=
      (BoolFormula.eval_congr_atoms fun a _ => eval_shiftLinAtom 2 a _).mp hw
    have hnb : (exLinToClosedRamsey φ).toRamseyLinInput.numBound = φ.numFree + φ.numBound := rfl
    let z : Fin φ.numFree → R := fun i => w ⟨i.val, by omega⟩
    let wb : Fin φ.numBound → R := fun j => w ⟨φ.numFree + j.val, by omega⟩
    refine ⟨z, wb, ?_⟩
    have hfun : (fun i => extend4 (seq 0) (seq 1) Fin.elim0 w (i + 2)) = extend2 z wb :=
      extend4_shift2_eq_extend2 hnb (seq 0) (seq 1) w z wb (fun _ => rfl) (fun _ => rfl)
    rwa [hfun] at hw'
  · rintro ⟨z, wb, hw⟩
    refine ⟨fun n _ => (n : R), ?_, fun i j _ => ?_⟩
    · intro i j heq
      have h0 : (i : R) = (j : R) := congrFun heq ⟨0, Nat.zero_lt_one⟩
      exact Nat.cast_injective h0
    · let w : Fin (φ.numFree + φ.numBound) → R := Fin.append z wb
      refine ⟨w, ?_⟩
      change ((φ.body.map (shiftLinAtom 2)).eval
        (LinAtom.eval (extend4 (fun _ : Fin 1 => (i : R)) (fun _ : Fin 1 => (j : R)) Fin.elim0 w)))
      rw [BoolFormula.eval_map]
      refine (BoolFormula.eval_congr_atoms fun a _ => eval_shiftLinAtom 2 a _).mpr ?_
      have hfun : (fun idx =>
          extend4 (fun _ : Fin 1 => (i : R)) (fun _ : Fin 1 => (j : R)) Fin.elim0 w (idx + 2)) =
          extend2 z wb :=
        extend4_shift2_eq_extend2 rfl _ _ w z wb
          (fun idx => by
            dsimp only [w]
            rw [show (⟨idx.val, by omega⟩ : Fin (φ.numFree + φ.numBound)) = Fin.castAdd _ idx
              from Fin.ext rfl, Fin.append_left])
          (fun idx => by
            dsimp only [w]
            rw [show (⟨φ.numFree + idx.val, by omega⟩ : Fin (φ.numFree + φ.numBound)) =
              Fin.natAdd φ.numFree idx from Fin.ext rfl, Fin.append_right])
      change φ.body.eval (LinAtom.eval fun idx =>
        extend4 (fun _ : Fin 1 => (i : R)) (fun _ : Fin 1 => (j : R)) Fin.elim0 w (idx + 2))
      rwa [hfun]

private theorem exLIRAToClosedRamsey_holds_iff {K : Type} [CommRing K] [LinearOrder K]
    [FloorRing K] (φ : ExLIRAFormula) :
    (exLIRAToClosedRamsey φ).toRamseyLIRAInput.Holds K Fin.elim0 ↔ φ.IsSat K := by
  constructor
  · rintro ⟨_, seq, _, hedge⟩
    obtain ⟨w, hwS, hw⟩ := hedge (Nat.zero_lt_one)
    dsimp only [ClosedRamseyLIRAInput.toRamseyLIRAInput, exLIRAToClosedRamsey] at hw
    rw [BoolFormula.eval_map] at hw
    have hw' : φ.body.eval (LIRAAtom.eval fun i =>
        extend4 (seq 0).1 (seq 1).1 Fin.elim0 w (i + 2)) :=
      (BoolFormula.eval_congr_atoms fun a _ => eval_shiftLIRAAtom 2 a _).mp hw
    have hlen : (exLIRAToClosedRamsey φ).toRamseyLIRAInput.boundSorts.length =
        φ.freeSorts.length + φ.boundSorts.length := List.length_append
    let z : Fin φ.freeSorts.length → K := fun i => w ⟨i.val, by omega⟩
    let wb : Fin φ.boundSorts.length → K := fun j => w ⟨φ.freeSorts.length + j.val, by omega⟩
    have hzS : RespectsSorts φ.freeSorts z := by
      intro i hi
      have hmem : (φ.freeSorts ++ φ.boundSorts)[i.val]'(by rw [List.length_append]; omega) =
          true := by
        rw [List.getElem_append_left i.isLt]; exact hi
      exact hwS ⟨i.val, by omega⟩ hmem
    have hwbS : RespectsSorts φ.boundSorts wb := by
      intro j hj
      have hmem : (φ.freeSorts ++ φ.boundSorts)[φ.freeSorts.length + j.val]'(by
          rw [List.length_append]; omega) = true := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left] using hj
      exact hwS ⟨φ.freeSorts.length + j.val, by omega⟩ hmem
    refine ⟨z, hzS, wb, hwbS, ?_⟩
    have hfun : (fun i => extend4 (seq 0).1 (seq 1).1 Fin.elim0 w (i + 2)) = extend2 z wb :=
      extend4_shift2_eq_extend2 hlen (seq 0).1 (seq 1).1 w z wb (fun _ => rfl) (fun _ => rfl)
    rwa [hfun] at hw'
  · rintro ⟨z, hzS, wb, hwbS, hw⟩
    refine ⟨fun i => absurd i.isLt (by simp [ClosedRamseyLIRAInput.toRamseyLIRAInput]),
      fun n => ⟨fun _ => (n : K), fun j _ => by simp⟩, ?_, fun i j _ => ?_⟩
    · intro i j heq
      have h0 : (i : K) = (j : K) := congrFun (congrArg Subtype.val heq) ⟨0, Nat.zero_lt_one⟩
      exact Nat.cast_injective h0
    · let w : Fin (φ.freeSorts ++ φ.boundSorts).length → K := fun k =>
        if hk : k.val < φ.freeSorts.length then z ⟨k.val, hk⟩
        else wb ⟨k.val - φ.freeSorts.length, by
          have hk' : k.val < φ.freeSorts.length + φ.boundSorts.length := by
            simpa [List.length_append] using k.isLt
          omega⟩
      have hwS : RespectsSorts (φ.freeSorts ++ φ.boundSorts) w := by
        intro k hk
        dsimp only [w]
        by_cases h1 : k.val < φ.freeSorts.length
        · simp only [h1, ↓reduceDIte]
          rw [List.getElem_append_left h1] at hk
          exact hzS ⟨k.val, h1⟩ hk
        · simp only [h1, ↓reduceDIte]
          rw [List.getElem_append_right (Nat.le_of_not_lt h1)] at hk
          exact hwbS ⟨k.val - φ.freeSorts.length, by
            have hk' : k.val < φ.freeSorts.length + φ.boundSorts.length := by
              simpa [List.length_append] using k.isLt
            omega⟩ hk
      refine ⟨w, hwS, ?_⟩
      change ((φ.body.map (shiftLIRAAtom 2)).eval
        (LIRAAtom.eval (extend4 (fun _ : Fin 1 => (i : K)) (fun _ : Fin 1 => (j : K)) Fin.elim0 w)))
      rw [BoolFormula.eval_map]
      refine (BoolFormula.eval_congr_atoms fun a _ => eval_shiftLIRAAtom 2 a _).mpr ?_
      have hfun : (fun idx =>
          extend4 (fun _ : Fin 1 => (i : K)) (fun _ : Fin 1 => (j : K)) Fin.elim0 w (idx + 2)) =
          extend2 z wb :=
        extend4_shift2_eq_extend2 List.length_append _ _ w z wb
          (fun idx => by simp [w, idx.isLt])
          (fun idx => by simp [w])
      change φ.body.eval (LIRAAtom.eval fun idx =>
        extend4 (fun _ : Fin 1 => (i : K)) (fun _ : Fin 1 => (j : K)) Fin.elim0 w (idx + 2))
      rwa [hfun]

private theorem computableInPolyTime_exLinToClosedRamsey :
    ComputableInPolyTime exLinToClosedRamsey encExLinFormula encClosedRamseyLinInput := by
  have htup : ComputableInPolyTime (fun φ : ExLinFormula => (φ.numFree, φ.numBound, φ.body))
      encExLinFormula (encPair encUnary (encPair encUnary (encBoolFormula encLinAtom))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hnf := (ComputableInPolyTime.fst encUnary _).comp' htup
  have hnb := (ComputableInPolyTime.fst encUnary _).comp'
    ((ComputableInPolyTime.snd encUnary _).comp' htup)
  have hbody := (ComputableInPolyTime.snd encUnary _).comp'
    ((ComputableInPolyTime.snd encUnary _).comp' htup)
  have hshiftTerm : ComputableInPolyTime (fun p : ℤ × ℕ => (p.1, p.2 + 2))
      (encPair encIntBin encNat) (encPair encIntBin encNat) :=
    ComputableInPolyTime.prod (ComputableInPolyTime.fst encIntBin encNat)
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd encIntBin encNat)
        (ComputableInPolyTime.const 2))
  have hshiftExpr : ComputableInPolyTime (shiftLinExpr 2) encLinExpr encLinExpr :=
    computableInPolyTime_linExpr_mk computableInPolyTime_linExpr_const
      (ComputableInPolyTime.mapWith
        (hshiftTerm.comp' (ComputableInPolyTime.snd encUnit (encPair encIntBin encNat)))
        (ComputableInPolyTime.const ()) computableInPolyTime_linExpr_terms)
  have hshiftAtom : ComputableInPolyTime (shiftLinAtom 2) encLinAtom encLinAtom := by
    have hsum := ComputableInPolyTime.sumElim
      (computableInPolyTime_linAtom_lt.comp' hshiftExpr)
      (computableInPolyTime_linAtom_eq.comp' hshiftExpr)
    refine (hsum.comp' computableInPolyTime_linAtom_toSum).of_enc_eq fun a => ?_
    cases a <;> rfl
  have hbody' := computableInPolyTime_boolFormula_mapWith
    (hshiftAtom.comp' (ComputableInPolyTime.snd encUnit encLinAtom))
    (ComputableInPolyTime.const ()) hbody
  have hpack := ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encUnary) 1)
    (ComputableInPolyTime.prod (ComputableInPolyTime.unary_add' hnf hnb) hbody')
  exact hpack.of_enc_eq fun _ => rfl

private theorem tokens_shiftLIRATerm (k : ℕ) (t : LIRATerm) :
    (shiftLIRATerm k t).tokens = t.tokens.map (Sum.map id (Sum.map (· + k) id)) := by
  induction t with
  | const c => rfl
  | var v => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [shiftLIRATerm, ih₁, ih₂]
  | neg t ih => simp [shiftLIRATerm, ih]
  | floor t ih => simp [shiftLIRATerm, ih]

private theorem computableInPolyTime_exLIRAToClosedRamsey :
    ComputableInPolyTime exLIRAToClosedRamsey encExLIRAFormula encClosedRamseyLIRAInput := by
  have htup : ComputableInPolyTime (fun φ : ExLIRAFormula => (φ.freeSorts, φ.boundSorts, φ.body))
      encExLIRAFormula
      (encPair (encList encBool) (encPair (encList encBool) (encBoolFormula encLIRAAtom))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hfree := (ComputableInPolyTime.fst (encList encBool) _).comp' htup
  have hbound := (ComputableInPolyTime.fst (encList encBool) _).comp'
    ((ComputableInPolyTime.snd (encList encBool) _).comp' htup)
  have hbody := (ComputableInPolyTime.snd (encList encBool) _).comp'
    ((ComputableInPolyTime.snd (encList encBool) _).comp' htup)
  have hshiftTok : ComputableInPolyTime (Sum.map id (Sum.map (· + 2) id) : LIRATok → LIRATok)
      encLIRATok encLIRATok := by
    have hinner : ComputableInPolyTime (Sum.map (· + 2) id : ℕ ⊕ Fin 3 → ℕ ⊕ Fin 3)
        (encSum encNat (encFinEnum (Fin 3))) (encSum encNat (encFinEnum (Fin 3))) :=
      (ComputableInPolyTime.sumElim
        ((ComputableInPolyTime.sumInl encNat (encFinEnum (Fin 3))).comp'
          (ComputableInPolyTime.binary_add' ComputableInPolyTime.id'
            (ComputableInPolyTime.const 2)))
        (ComputableInPolyTime.sumInr encNat (encFinEnum (Fin 3)))).of_enc_eq fun x => by
        cases x <;> rfl
    exact (ComputableInPolyTime.sumElim
      (ComputableInPolyTime.sumInl encIntBin (encSum encNat (encFinEnum (Fin 3))))
      ((ComputableInPolyTime.sumInr encIntBin (encSum encNat (encFinEnum (Fin 3)))).comp'
        hinner)).of_enc_eq fun x => by cases x <;> rfl
  have hshiftTerm : ComputableInPolyTime (shiftLIRATerm 2) encLIRATerm encLIRATerm := by
    apply computableInPolyTime_liraTerm_of_tokens
    have heq : (fun t : LIRATerm => (shiftLIRATerm 2 t).tokens) =
        fun t => t.tokens.map (Sum.map id (Sum.map (· + 2) id)) :=
      funext (tokens_shiftLIRATerm 2)
    rw [heq]
    exact ComputableInPolyTime.mapWith
      (hshiftTok.comp' (ComputableInPolyTime.snd encUnit encLIRATok))
      (ComputableInPolyTime.const ())
      (ComputableInPolyTime.of_eq (f := LIRATerm.tokens) fun _ => rfl)
  have hshiftPair : ComputableInPolyTime
      (fun p : LIRATerm × LIRATerm => (shiftLIRATerm 2 p.1, shiftLIRATerm 2 p.2))
      (encPair encLIRATerm encLIRATerm) (encPair encLIRATerm encLIRATerm) :=
    ComputableInPolyTime.prod (hshiftTerm.comp' (ComputableInPolyTime.fst _ _))
      (hshiftTerm.comp' (ComputableInPolyTime.snd _ _))
  have hshiftAtom : ComputableInPolyTime (shiftLIRAAtom 2) encLIRAAtom encLIRAAtom := by
    have hlt : ComputableInPolyTime
        (fun p : LIRATerm × LIRATerm => LIRAAtom.lt (shiftLIRATerm 2 p.1) (shiftLIRATerm 2 p.2))
        (encPair encLIRATerm encLIRATerm) encLIRAAtom :=
      ((ComputableInPolyTime.sumInl (encPair encLIRATerm encLIRATerm)
        (encPair encLIRATerm encLIRATerm)).comp' hshiftPair).of_enc_eq fun _ => rfl
    have heq : ComputableInPolyTime
        (fun p : LIRATerm × LIRATerm => LIRAAtom.eq (shiftLIRATerm 2 p.1) (shiftLIRATerm 2 p.2))
        (encPair encLIRATerm encLIRATerm) encLIRAAtom :=
      ((ComputableInPolyTime.sumInr (encPair encLIRATerm encLIRATerm)
        (encPair encLIRATerm encLIRATerm)).comp' hshiftPair).of_enc_eq fun _ => rfl
    have hsum := ComputableInPolyTime.sumElim hlt heq
    refine (hsum.comp' (ComputableInPolyTime.of_eq (f := LIRAAtom.toSum) fun _ => rfl)).of_enc_eq
      fun a => ?_
    cases a <;> rfl
  have hbody' := computableInPolyTime_boolFormula_mapWith
    (hshiftAtom.comp' (ComputableInPolyTime.snd encUnit encLIRAAtom))
    (ComputableInPolyTime.const ()) hbody
  have hpack := ComputableInPolyTime.prod
    (ComputableInPolyTime.const (encOut := encList encBool) ([true] : List Bool))
    (ComputableInPolyTime.prod
      ((ComputableInPolyTime.listAppend encBool).comp' (ComputableInPolyTime.prod hfree hbound))
      hbody')
  exact hpack.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_closedToRamseyLin :
    ComputableInPolyTime ClosedRamseyLinInput.toRamseyLinInput
      encClosedRamseyLinInput encRamseyLinInput := by
  have htup : ComputableInPolyTime
      (fun inp : ClosedRamseyLinInput => (inp.dim, inp.numBound, inp.body))
      encClosedRamseyLinInput (encPair encUnary (encPair encUnary (encBoolFormula encLinAtom))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hpack := ComputableInPolyTime.prod
    ((ComputableInPolyTime.fst encUnary _).comp' htup)
    (ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encUnary) 0)
      ((ComputableInPolyTime.snd encUnary _).comp' htup))
  exact hpack.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_closedToRamseyLIRA :
    ComputableInPolyTime ClosedRamseyLIRAInput.toRamseyLIRAInput
      encClosedRamseyLIRAInput encRamseyLIRAInput := by
  have htup : ComputableInPolyTime
      (fun inp : ClosedRamseyLIRAInput => (inp.dimSorts, inp.boundSorts, inp.body))
      encClosedRamseyLIRAInput
      (encPair (encList encBool) (encPair (encList encBool) (encBoolFormula encLIRAAtom))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hpack := ComputableInPolyTime.prod
    ((ComputableInPolyTime.fst (encList encBool) _).comp' htup)
    (ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encList encBool) [])
      ((ComputableInPolyTime.snd (encList encBool) _).comp' htup))
  exact hpack.of_enc_eq fun _ => rfl

private theorem isSat_zero_iff_sat {R : Type} [CommRing R] [LinearOrder R] (φ : ExLinFormula)
    (h0 : φ.numFree = 0) : φ.IsSat R ↔ φ.Sat R (fun i => absurd i.isLt (by omega)) := by
  constructor
  · rintro ⟨z, hsat⟩
    have hz : z = fun i => absurd i.isLt (by omega) := funext fun i => absurd i.isLt (by omega)
    rwa [← hz]
  · intro h; exact ⟨_, h⟩

private theorem isSat_lira_nil_iff_sat {K : Type} [CommRing K] [LinearOrder K] [FloorRing K]
    (φ : ExLIRAFormula) (h0 : φ.freeSorts = []) :
    φ.IsSat K ↔ φ.Sat K (fun i => absurd i.isLt (by simp [h0])) := by
  constructor
  · rintro ⟨z, hsat⟩
    have hz : z = fun i => absurd i.isLt (by simp [h0]) :=
      funext fun i => absurd i.isLt (by simp [h0])
    rwa [← hz]
  · intro h; exact ⟨_, h⟩

/-- The infinite clique problem for existential Presburger formulas is `NP`-complete
(**Corollary `lira-infinite-clique-np`**, `main.tex:1786-1798`). -/
theorem infiniteCliqueLIA_npComplete : NPComplete encClosedRamseyLinInput InfiniteCliqueLIA := by
  refine ⟨?_, ?_⟩
  · have hred : PolyTimeReducible encClosedRamseyLinInput encExLinFormula
        InfiniteCliqueLIA ExistentialLIASat := by
      refine ⟨fun inp => elimRamseyLIA inp.toRamseyLinInput,
        computableInPolyTime_elimRamseyLIA.comp' computableInPolyTime_closedToRamseyLin, ?_⟩
      intro inp
      change inp.toRamseyLinInput.Holds ℤ Fin.elim0 ↔ (elimRamseyLIA inp.toRamseyLinInput).IsSat ℤ
      rw [isSat_zero_iff_sat _ rfl, ← elimRamseyLIA_sat_iff inp.toRamseyLinInput Fin.elim0]
      exact Iff.of_eq (congrArg _ (funext fun i => Fin.elim0 i))
    exact hred.mem_NP existentialLIASat_npComplete.1
  · have hred : PolyTimeReducible encExLinFormula encClosedRamseyLinInput
        ExistentialLIASat InfiniteCliqueLIA :=
      ⟨exLinToClosedRamsey, computableInPolyTime_exLinToClosedRamsey,
        fun φ => (exLinToClosedRamsey_holds_iff φ).symm⟩
    exact existentialLIASat_npComplete.2.trans hred

/-- The infinite clique problem for existential LRA formulas over `ℝ` is `NP`-complete
(**Corollary `lira-infinite-clique-np`**, `main.tex:1786-1798`). -/
theorem infiniteCliqueLRA_npComplete : NPComplete encClosedRamseyLinInput InfiniteCliqueLRA := by
  refine ⟨?_, ?_⟩
  · have hred : PolyTimeReducible encClosedRamseyLinInput encExLinFormula
        InfiniteCliqueLRA ExistentialLRASat := by
      refine ⟨fun inp => elimRamseyLRA inp.toRamseyLinInput,
        computableInPolyTime_elimRamseyLRA.comp' computableInPolyTime_closedToRamseyLin, ?_⟩
      intro inp
      change inp.toRamseyLinInput.Holds ℝ Fin.elim0 ↔ (elimRamseyLRA inp.toRamseyLinInput).IsSat ℝ
      rw [isSat_zero_iff_sat _ rfl, ← elimRamseyLRA_sat_iff_real inp.toRamseyLinInput Fin.elim0]
      exact Iff.of_eq (congrArg _ (funext fun i => Fin.elim0 i))
    exact hred.mem_NP existentialLRASat_npComplete.1
  · have hred : PolyTimeReducible encExLinFormula encClosedRamseyLinInput
        ExistentialLRASat InfiniteCliqueLRA :=
      ⟨exLinToClosedRamsey, computableInPolyTime_exLinToClosedRamsey,
        fun φ => (exLinToClosedRamsey_holds_iff φ).symm⟩
    exact existentialLRASat_npComplete.2.trans hred

/-- The infinite clique problem for existential LRA formulas over `ℚ` is `NP`-complete. -/
theorem infiniteCliqueLRAQ_npComplete : NPComplete encClosedRamseyLinInput InfiniteCliqueLRAQ := by
  refine ⟨?_, ?_⟩
  · have hred : PolyTimeReducible encClosedRamseyLinInput encExLinFormula
        InfiniteCliqueLRAQ ExistentialLRAQSat := by
      refine ⟨fun inp => elimRamseyLRA inp.toRamseyLinInput,
        computableInPolyTime_elimRamseyLRA.comp' computableInPolyTime_closedToRamseyLin, ?_⟩
      intro inp
      change inp.toRamseyLinInput.Holds ℚ Fin.elim0 ↔ (elimRamseyLRA inp.toRamseyLinInput).IsSat ℚ
      rw [isSat_zero_iff_sat _ rfl, ← elimRamseyLRA_sat_iff_rat inp.toRamseyLinInput Fin.elim0]
      exact Iff.of_eq (congrArg _ (funext fun i => Fin.elim0 i))
    exact hred.mem_NP existentialLRAQSat_npComplete.1
  · have hred : PolyTimeReducible encExLinFormula encClosedRamseyLinInput
        ExistentialLRAQSat InfiniteCliqueLRAQ :=
      ⟨exLinToClosedRamsey, computableInPolyTime_exLinToClosedRamsey,
        fun φ => (exLinToClosedRamsey_holds_iff φ).symm⟩
    exact existentialLRAQSat_npComplete.2.trans hred

/-- **Corollary `lira-infinite-clique-np`** (`main.tex:1786-1798`):
The infinite clique problem for existential formulas in LIRA is `NP`-complete. -/
theorem infiniteCliqueLIRA_npComplete :
    NPComplete encClosedRamseyLIRAInput InfiniteCliqueLIRA := by
  refine ⟨?_, ?_⟩
  · have hred : PolyTimeReducible encClosedRamseyLIRAInput encExLIRAFormula
        InfiniteCliqueLIRA ExistentialLIRASat := by
      refine ⟨fun inp => elimRamseyLIRA inp.toRamseyLIRAInput,
        computableInPolyTime_elimRamseyLIRA.comp' computableInPolyTime_closedToRamseyLIRA, ?_⟩
      intro inp
      change inp.toRamseyLIRAInput.Holds ℝ Fin.elim0 ↔
        (elimRamseyLIRA inp.toRamseyLIRAInput).IsSat ℝ
      rw [isSat_lira_nil_iff_sat _ rfl,
        ← elimRamseyLIRA_sat_iff_real inp.toRamseyLIRAInput Fin.elim0]
      exact Iff.of_eq (congrArg _ (funext fun i => Fin.elim0 i))
    exact hred.mem_NP existentialLIRASat_npComplete.1
  · have hred : PolyTimeReducible encExLIRAFormula encClosedRamseyLIRAInput
        ExistentialLIRASat InfiniteCliqueLIRA :=
      ⟨exLIRAToClosedRamsey, computableInPolyTime_exLIRAToClosedRamsey,
        fun φ => (exLIRAToClosedRamsey_holds_iff φ).symm⟩
    exact existentialLIRASat_npComplete.2.trans hred

/-- The infinite clique problem for existential rational mixed linear arithmetic formulas over `ℚ`
is `NP`-complete. -/
theorem infiniteCliqueLIRAQ_npComplete :
    NPComplete encClosedRamseyLIRAInput InfiniteCliqueLIRAQ := by
  refine ⟨?_, ?_⟩
  · have hred : PolyTimeReducible encClosedRamseyLIRAInput encExLIRAFormula
        InfiniteCliqueLIRAQ ExistentialLIRAQSat := by
      refine ⟨fun inp => elimRamseyLIRA inp.toRamseyLIRAInput,
        computableInPolyTime_elimRamseyLIRA.comp' computableInPolyTime_closedToRamseyLIRA, ?_⟩
      intro inp
      change inp.toRamseyLIRAInput.Holds ℚ Fin.elim0 ↔
        (elimRamseyLIRA inp.toRamseyLIRAInput).IsSat ℚ
      rw [isSat_lira_nil_iff_sat _ rfl,
        ← elimRamseyLIRA_sat_iff_rat inp.toRamseyLIRAInput Fin.elim0]
      exact Iff.of_eq (congrArg _ (funext fun i => Fin.elim0 i))
    exact hred.mem_NP existentialLIRAQSat_npComplete.1
  · have hred : PolyTimeReducible encExLIRAFormula encClosedRamseyLIRAInput
        ExistentialLIRAQSat InfiniteCliqueLIRAQ :=
      ⟨exLIRAToClosedRamsey, computableInPolyTime_exLIRAToClosedRamsey,
        fun φ => (exLIRAToClosedRamsey_holds_iff φ).symm⟩
    exact existentialLIRAQSat_npComplete.2.trans hred

end Papers.arxiv_2311_04031
