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
public import Papers.arxiv_2311_04031.LIRA.Decomposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Polynomial-Time Computability of LIRA Decomposition

This module proves the polynomial-time computability half of **Lemma `lem:decomposition`**
(`main.tex:771-800`): `decomposeLIRA` is computable in polynomial time with respect to
`encExLIRAFormula` and `encExDecompFormula`.

## Main results

* `Papers.arxiv_2311_04031.computableInPolyTime_unaryToNat`: unary-to-binary natural conversion.
* `Papers.arxiv_2311_04031.computableInPolyTime_decomposeLIRA`: polynomial-time computability of
  `decomposeLIRA`.
-/

public section

namespace Papers.arxiv_2311_04031

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Converting a unary-encoded natural number to binary is computable in polynomial time. -/
theorem computableInPolyTime_unaryToNat :
    ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
  (ComputableInPolyTime.intBin_toNat.comp' ComputableInPolyTime.intBin_natCast_unary).of_enc_eq
    fun _ => rfl

/-- `LinAtom.lt` is computable in polynomial time. -/
theorem computableInPolyTime_linAtom_lt :
    ComputableInPolyTime LinAtom.lt encLinExpr encLinAtom :=
  (ComputableInPolyTime.sumInl encLinExpr encLinExpr).of_enc_eq fun _ => rfl

/-- `LinAtom.eq` is computable in polynomial time. -/
theorem computableInPolyTime_linAtom_eq :
    ComputableInPolyTime LinAtom.eq encLinExpr encLinAtom :=
  (ComputableInPolyTime.sumInr encLinExpr encLinExpr).of_enc_eq fun _ => rfl

/-- `DecompAtom.lia` is computable in polynomial time. -/
theorem computableInPolyTime_decompAtom_lia :
    ComputableInPolyTime DecompAtom.lia encLinAtom encDecompAtom :=
  (ComputableInPolyTime.sumInl encLinAtom encLinAtom).of_enc_eq fun _ => rfl

/-- `DecompAtom.lra` is computable in polynomial time. -/
theorem computableInPolyTime_decompAtom_lra :
    ComputableInPolyTime DecompAtom.lra encLinAtom encDecompAtom :=
  (ComputableInPolyTime.sumInr encLinAtom encLinAtom).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_linExpr_single {γ : Type} {encIn : γ ↪ List Bool}
    (c : ℤ) {v : γ → ℕ} (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => LinExpr.mk 0 [(c, v x)]) encIn encLinExpr := by
  have hc : ComputableInPolyTime (fun _ : γ => c) encIn encIntBin :=
    ComputableInPolyTime.const c
  have hnil : ComputableInPolyTime (fun _ : γ => ([] : List (ℤ × ℕ))) encIn
      (encList (encPair encIntBin encNat)) :=
    ComputableInPolyTime.const []
  have hlist := (ComputableInPolyTime.cons (encPair encIntBin encNat)).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hc hv) hnil)
  exact computableInPolyTime_linExpr_mk (ComputableInPolyTime.const (0 : ℤ)) hlist

private theorem computableInPolyTime_linExpr_const1 {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → ℤ} {v : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encIntBin)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => LinExpr.mk (c x) [(1, v x)]) encIn encLinExpr := by
  have h1 : ComputableInPolyTime (fun _ : γ => (1 : ℤ)) encIn encIntBin :=
    ComputableInPolyTime.const 1
  have hnil : ComputableInPolyTime (fun _ : γ => ([] : List (ℤ × ℕ))) encIn
      (encList (encPair encIntBin encNat)) :=
    ComputableInPolyTime.const []
  have hlist := (ComputableInPolyTime.cons (encPair encIntBin encNat)).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod h1 hv) hnil)
  exact computableInPolyTime_linExpr_mk hc hlist

private theorem computableInPolyTime_linExpr_pair {γ : Type} {encIn : γ ↪ List Bool}
    (k c₁ c₂ : ℤ) {u₁ u₂ : γ → ℕ}
    (h₁ : ComputableInPolyTime u₁ encIn encNat) (h₂ : ComputableInPolyTime u₂ encIn encNat) :
    ComputableInPolyTime (fun x => LinExpr.mk k [(c₁, u₁ x), (c₂, u₂ x)]) encIn encLinExpr := by
  have hc1 : ComputableInPolyTime (fun _ : γ => c₁) encIn encIntBin :=
    ComputableInPolyTime.const c₁
  have hc2 : ComputableInPolyTime (fun _ : γ => c₂) encIn encIntBin :=
    ComputableInPolyTime.const c₂
  have hnil : ComputableInPolyTime (fun _ : γ => ([] : List (ℤ × ℕ))) encIn
      (encList (encPair encIntBin encNat)) :=
    ComputableInPolyTime.const []
  have hl2 := (ComputableInPolyTime.cons (encPair encIntBin encNat)).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hc2 h₂) hnil)
  have hl1 := (ComputableInPolyTime.cons (encPair encIntBin encNat)).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hc1 h₁) hl2)
  exact computableInPolyTime_linExpr_mk (ComputableInPolyTime.const k) hl1

private theorem computableInPolyTime_linExpr_triple {γ : Type} {encIn : γ ↪ List Bool}
    (k c₁ c₂ c₃ : ℤ) {u₁ u₂ u₃ : γ → ℕ}
    (h₁ : ComputableInPolyTime u₁ encIn encNat)
    (h₂ : ComputableInPolyTime u₂ encIn encNat)
    (h₃ : ComputableInPolyTime u₃ encIn encNat) :
    ComputableInPolyTime (fun x => LinExpr.mk k [(c₁, u₁ x), (c₂, u₂ x), (c₃, u₃ x)])
      encIn encLinExpr := by
  have hc1 : ComputableInPolyTime (fun _ : γ => c₁) encIn encIntBin :=
    ComputableInPolyTime.const c₁
  have hc2 : ComputableInPolyTime (fun _ : γ => c₂) encIn encIntBin :=
    ComputableInPolyTime.const c₂
  have hc3 : ComputableInPolyTime (fun _ : γ => c₃) encIn encIntBin :=
    ComputableInPolyTime.const c₃
  have hnil : ComputableInPolyTime (fun _ : γ => ([] : List (ℤ × ℕ))) encIn
      (encList (encPair encIntBin encNat)) :=
    ComputableInPolyTime.const []
  have hl3 := (ComputableInPolyTime.cons (encPair encIntBin encNat)).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hc3 h₃) hnil)
  have hl2 := (ComputableInPolyTime.cons (encPair encIntBin encNat)).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hc2 h₂) hl3)
  have hl1 := (ComputableInPolyTime.cons (encPair encIntBin encNat)).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hc1 h₁) hl2)
  exact computableInPolyTime_linExpr_mk (ComputableInPolyTime.const k) hl1

private theorem computableInPolyTime_fracBoundFormula :
    ComputableInPolyTime fracBoundFormula encNat (encBoolFormula encDecompAtom) := by
  have h1 := computableInPolyTime_boolFormula_not
    (computableInPolyTime_boolFormula_atom
      (computableInPolyTime_decompAtom_lra.comp'
        (computableInPolyTime_linAtom_lt.comp'
          (computableInPolyTime_linExpr_single 1 ComputableInPolyTime.id'))))
  have h2 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lra.comp'
      (computableInPolyTime_linAtom_lt.comp'
        (computableInPolyTime_linExpr_const1 (ComputableInPolyTime.const (-1 : ℤ))
          ComputableInPolyTime.id')))
  exact computableInPolyTime_boolFormula_and h1 h2

private theorem computableInPolyTime_sortConstrFormula :
    ComputableInPolyTime (fun p : Bool × ℕ => sortConstrFormula p.1 p.2)
      (encPair encBool encUnary) (encBoolFormula encDecompAtom) := by
  have hv : ComputableInPolyTime (fun p : Bool × ℕ => p.2) (encPair encBool encUnary) encNat :=
    computableInPolyTime_unaryToNat.comp' (ComputableInPolyTime.snd encBool encUnary)
  have hInt := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lra.comp'
      (computableInPolyTime_linAtom_eq.comp' (computableInPolyTime_linExpr_single 1 hv)))
  have hReal := computableInPolyTime_fracBoundFormula.comp' hv
  exact ComputableInPolyTime.ite (ComputableInPolyTime.fst encBool encUnary) hInt hReal

private theorem computableInPolyTime_varConstFormula :
    ComputableInPolyTime (fun p : ℕ × ℤ => varConstFormula p.1 p.2)
      (encPair encNat encIntBin) (encBoolFormula encDecompAtom) := by
  have hneg := ComputableInPolyTime.intBin_neg.comp' (ComputableInPolyTime.snd encNat encIntBin)
  have h1 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lia.comp'
      (computableInPolyTime_linAtom_eq.comp'
        (computableInPolyTime_linExpr_const1 hneg (ComputableInPolyTime.fst encNat encIntBin))))
  have h2 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lra.comp'
      (computableInPolyTime_linAtom_eq.comp'
        (computableInPolyTime_linExpr_single 1 (ComputableInPolyTime.fst encNat encIntBin))))
  exact computableInPolyTime_boolFormula_and h1 h2

private theorem computableInPolyTime_varAddFormula :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => varAddFormula p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) (encBoolFormula encDecompAtom) := by
  let enc := encPair (encPair encNat encNat) encNat
  have hu1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) enc encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp'
      (ComputableInPolyTime.fst (encPair encNat encNat) encNat)
  have hu2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) enc encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp'
      (ComputableInPolyTime.fst (encPair encNat encNat) encNat)
  have hu : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) enc encNat :=
    ComputableInPolyTime.snd (encPair encNat encNat) encNat
  have hfr := computableInPolyTime_fracBoundFormula.comp' hu
  have hcarry := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lra.comp'
      (computableInPolyTime_linAtom_lt.comp'
        (computableInPolyTime_linExpr_pair (-1) 1 1 hu1 hu2)))
  have heqI0 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lia.comp'
      (computableInPolyTime_linAtom_eq.comp'
        (computableInPolyTime_linExpr_triple 0 1 1 (-1) hu1 hu2 hu)))
  have heqR0 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lra.comp'
      (computableInPolyTime_linAtom_eq.comp'
        (computableInPolyTime_linExpr_triple 0 1 1 (-1) hu1 hu2 hu)))
  have heqI1 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lia.comp'
      (computableInPolyTime_linAtom_eq.comp'
        (computableInPolyTime_linExpr_triple 1 1 1 (-1) hu1 hu2 hu)))
  have heqR1 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lra.comp'
      (computableInPolyTime_linAtom_eq.comp'
        (computableInPolyTime_linExpr_triple (-1) 1 1 (-1) hu1 hu2 hu)))
  have himp0 := computableInPolyTime_boolFormula_imp hcarry
    (computableInPolyTime_boolFormula_and heqI0 heqR0)
  have himp1 := computableInPolyTime_boolFormula_imp (computableInPolyTime_boolFormula_not hcarry)
    (computableInPolyTime_boolFormula_and heqI1 heqR1)
  exact computableInPolyTime_boolFormula_and hfr
    (computableInPolyTime_boolFormula_and himp0 himp1)

private theorem computableInPolyTime_varNegFormula :
    ComputableInPolyTime (fun p : ℕ × ℕ => varNegFormula p.1 p.2)
      (encPair encNat encNat) (encBoolFormula encDecompAtom) := by
  have hu1 := ComputableInPolyTime.fst encNat encNat
  have hu := ComputableInPolyTime.snd encNat encNat
  have hfr := computableInPolyTime_fracBoundFormula.comp' hu
  have hrz := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lra.comp'
      (computableInPolyTime_linAtom_eq.comp' (computableInPolyTime_linExpr_single 1 hu1)))
  have heqI0 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lia.comp'
      (computableInPolyTime_linAtom_eq.comp' (computableInPolyTime_linExpr_pair 0 1 1 hu1 hu)))
  have heqR0 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lra.comp'
      (computableInPolyTime_linAtom_eq.comp' (computableInPolyTime_linExpr_single 1 hu)))
  have heqI1 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lia.comp'
      (computableInPolyTime_linAtom_eq.comp' (computableInPolyTime_linExpr_pair 1 1 1 hu1 hu)))
  have heqR1 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lra.comp'
      (computableInPolyTime_linAtom_eq.comp' (computableInPolyTime_linExpr_pair (-1) 1 1 hu1 hu)))
  have himp0 := computableInPolyTime_boolFormula_imp hrz
    (computableInPolyTime_boolFormula_and heqI0 heqR0)
  have himp1 := computableInPolyTime_boolFormula_imp (computableInPolyTime_boolFormula_not hrz)
    (computableInPolyTime_boolFormula_and heqI1 heqR1)
  exact computableInPolyTime_boolFormula_and hfr
    (computableInPolyTime_boolFormula_and himp0 himp1)

private theorem computableInPolyTime_varFloorFormula :
    ComputableInPolyTime (fun p : ℕ × ℕ => varFloorFormula p.1 p.2)
      (encPair encNat encNat) (encBoolFormula encDecompAtom) := by
  have hu1 := ComputableInPolyTime.fst encNat encNat
  have hu := ComputableInPolyTime.snd encNat encNat
  have h1 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lia.comp'
      (computableInPolyTime_linAtom_eq.comp' (computableInPolyTime_linExpr_pair 0 1 (-1) hu1 hu)))
  have h2 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lra.comp'
      (computableInPolyTime_linAtom_eq.comp' (computableInPolyTime_linExpr_single 1 hu)))
  exact computableInPolyTime_boolFormula_and h1 h2

private theorem computableInPolyTime_ltDecompFormula :
    ComputableInPolyTime (fun p : ℕ × ℕ => ltDecompFormula p.1 p.2)
      (encPair encNat encNat) (encBoolFormula encDecompAtom) := by
  have hu1 := ComputableInPolyTime.fst encNat encNat
  have hu2 := ComputableInPolyTime.snd encNat encNat
  have h1 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lia.comp'
      (computableInPolyTime_linAtom_lt.comp' (computableInPolyTime_linExpr_pair 0 1 (-1) hu1 hu2)))
  have h2 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lia.comp'
      (computableInPolyTime_linAtom_eq.comp' (computableInPolyTime_linExpr_pair 0 1 (-1) hu1 hu2)))
  have h3 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lra.comp'
      (computableInPolyTime_linAtom_lt.comp' (computableInPolyTime_linExpr_pair 0 1 (-1) hu1 hu2)))
  exact computableInPolyTime_boolFormula_or h1 (computableInPolyTime_boolFormula_and h2 h3)

private theorem computableInPolyTime_eqDecompFormula :
    ComputableInPolyTime (fun p : ℕ × ℕ => eqDecompFormula p.1 p.2)
      (encPair encNat encNat) (encBoolFormula encDecompAtom) := by
  have hu1 := ComputableInPolyTime.fst encNat encNat
  have hu2 := ComputableInPolyTime.snd encNat encNat
  have h1 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lia.comp'
      (computableInPolyTime_linAtom_eq.comp' (computableInPolyTime_linExpr_pair 0 1 (-1) hu1 hu2)))
  have h2 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_decompAtom_lra.comp'
      (computableInPolyTime_linAtom_eq.comp' (computableInPolyTime_linExpr_pair 0 1 (-1) hu1 hu2)))
  exact computableInPolyTime_boolFormula_and h1 h2

/-! ### Bottom-Up Flattening of `LIRATerm` in Polynomial Time -/

private def flattenTokStep (numOrig : ℕ)
    (st : ℕ × List ℕ × List (BoolFormula DecompAtom)) :
    LIRATok → ℕ × List ℕ × List (BoolFormula DecompAtom)
  | .inl c => (st.1 + 1, st.1 :: st.2.1, varConstFormula st.1 c :: st.2.2)
  | .inr (.inl k) =>
    if k < numOrig then (st.1, k :: st.2.1, st.2.2)
    else (st.1 + 1, st.1 :: st.2.1, varConstFormula st.1 0 :: st.2.2)
  | .inr (.inr 0) =>
    let u₁ := st.2.1.headD 0
    let u₂ := st.2.1.tail.headD 0
    (st.1 + 1, st.1 :: st.2.1.tail.tail, varAddFormula u₁ u₂ st.1 :: st.2.2)
  | .inr (.inr 1) =>
    let u₁ := st.2.1.headD 0
    (st.1 + 1, st.1 :: st.2.1.tail, varNegFormula u₁ st.1 :: st.2.2)
  | .inr (.inr 2) =>
    let u₁ := st.2.1.headD 0
    (st.1 + 1, st.1 :: st.2.1.tail, varFloorFormula u₁ st.1 :: st.2.2)

private theorem foldl_flattenTokStep (numOrig : ℕ) (t : LIRATerm) (nextVar : ℕ)
    (stk : List ℕ) (csAcc : List (BoolFormula DecompAtom)) :
    t.tokens.reverse.foldl (flattenTokStep numOrig) (nextVar, stk, csAcc) =
      let (u, nv, cs) := flattenTermAux numOrig nextVar t
      (nv, u :: stk, cs ++ csAcc) := by
  induction t generalizing nextVar stk csAcc with
  | const c => simp [flattenTokStep]
  | var k =>
    simp only [LIRATerm.tokens_var,       List.reverse_cons, List.reverse_nil, List.nil_append,
      List.foldl_cons, List.foldl_nil, flattenTokStep, flattenTermAux_var
        ]
    split_ifs <;> simp
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [LIRATerm.tokens_add,       List.reverse_cons, List.reverse_append, List.append_assoc,
      List.foldl_append, ih₂, ih₁, List.foldl_cons, List.foldl_nil, flattenTokStep,
      List.headD_cons, List.tail_cons,         flattenTermAux_add, List.cons_append]
  | neg t ih =>
    simp only [LIRATerm.tokens_neg,
      List.reverse_cons, List.foldl_append, ih, List.foldl_cons,
      List.foldl_nil, flattenTokStep, List.headD_cons, List.tail_cons,         flattenTermAux_neg,
        List.cons_append]
  | floor t ih =>
    simp only [      LIRATerm.tokens_floor, List.reverse_cons, List.foldl_append, ih,
      List.foldl_cons,
      List.foldl_nil, flattenTokStep, List.headD_cons, List.tail_cons,         flattenTermAux_floor,
      List.cons_append]

private abbrev FlattenSt : Type := ℕ × List ℕ × List (BoolFormula DecompAtom)

private abbrev encDecompF : BoolFormula DecompAtom ↪ List Bool :=
  encBoolFormula encDecompAtom

private abbrev encFlattenSt : FlattenSt ↪ List Bool :=
  encPair encUnary (encPair (encList encNat) (encList encDecompF))

private theorem computableInPolyTime_flattenTokStep :
    ComputableInPolyTime
      (fun q : (ℕ × FlattenSt) × LIRATok => flattenTokStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encFlattenSt) encLIRATok) encFlattenSt := by
  let encG := encPair encUnary encFlattenSt
  have hleft : ComputableInPolyTime
      (fun q : (ℕ × FlattenSt) × ℤ => flattenTokStep q.1.1 q.1.2 (.inl q.2))
      (encPair encG encIntBin) encFlattenSt := by
    have hst : ComputableInPolyTime (fun q : (ℕ × FlattenSt) × ℤ => q.1.2)
        (encPair encG encIntBin) encFlattenSt :=
      (ComputableInPolyTime.snd encUnary encFlattenSt).comp'
        (ComputableInPolyTime.fst encG encIntBin)
    have hnv := (ComputableInPolyTime.fst encUnary _).comp' hst
    have hpair := (ComputableInPolyTime.snd encUnary _).comp' hst
    have hstk := (ComputableInPolyTime.fst (encList encNat) (encList encDecompF)).comp' hpair
    have hcs := (ComputableInPolyTime.snd (encList encNat) (encList encDecompF)).comp' hpair
    have hnvN := computableInPolyTime_unaryToNat.comp' hnv
    have hnv1 := ComputableInPolyTime.unary_add' hnv (ComputableInPolyTime.const 1)
    have hstk' := (ComputableInPolyTime.cons encNat).comp' (ComputableInPolyTime.prod hnvN hstk)
    have hform := computableInPolyTime_varConstFormula.comp'
      (ComputableInPolyTime.prod hnvN (ComputableInPolyTime.snd encG encIntBin))
    have hcs' := (ComputableInPolyTime.cons encDecompF).comp'
      (ComputableInPolyTime.prod hform hcs)
    exact ComputableInPolyTime.prod hnv1 (ComputableInPolyTime.prod hstk' hcs')
  have hvar : ComputableInPolyTime
      (fun q : (ℕ × FlattenSt) × ℕ => flattenTokStep q.1.1 q.1.2 (.inr (.inl q.2)))
      (encPair encG encNat) encFlattenSt := by
    have hno := (ComputableInPolyTime.fst encUnary encFlattenSt).comp'
      (ComputableInPolyTime.fst encG encNat)
    have hst := (ComputableInPolyTime.snd encUnary encFlattenSt).comp'
      (ComputableInPolyTime.fst encG encNat)
    have hnv := (ComputableInPolyTime.fst encUnary _).comp' hst
    have hpair := (ComputableInPolyTime.snd encUnary _).comp' hst
    have hstk := (ComputableInPolyTime.fst (encList encNat) (encList encDecompF)).comp' hpair
    have hcs := (ComputableInPolyTime.snd (encList encNat) (encList encDecompF)).comp' hpair
    have hk := ComputableInPolyTime.snd encG encNat
    have hcond := ComputableInPolyTime.binary_lt' hk (computableInPolyTime_unaryToNat.comp' hno)
    have hthen := ComputableInPolyTime.prod hnv
      (ComputableInPolyTime.prod
        ((ComputableInPolyTime.cons encNat).comp' (ComputableInPolyTime.prod hk hstk)) hcs)
    have hnvN := computableInPolyTime_unaryToNat.comp' hnv
    have hnv1 := ComputableInPolyTime.unary_add' hnv (ComputableInPolyTime.const 1)
    have hform := computableInPolyTime_varConstFormula.comp'
      (ComputableInPolyTime.prod hnvN (ComputableInPolyTime.const (0 : ℤ)))
    have helse := ComputableInPolyTime.prod hnv1
      (ComputableInPolyTime.prod
        ((ComputableInPolyTime.cons encNat).comp' (ComputableInPolyTime.prod hnvN hstk))
        ((ComputableInPolyTime.cons encDecompF).comp' (ComputableInPolyTime.prod hform hcs)))
    refine (ComputableInPolyTime.ite hcond hthen helse).of_enc_eq fun q => ?_
    simp only [flattenTokStep]
    by_cases hlt : q.2 < q.1.1 <;> simp [hlt]
  have hop : ComputableInPolyTime
      (fun q : (ℕ × FlattenSt) × Fin 3 => flattenTokStep q.1.1 q.1.2 (.inr (.inr q.2)))
      (encPair encG (encFinEnum (Fin 3))) encFlattenSt := by
    have hst := (ComputableInPolyTime.snd encUnary encFlattenSt).comp'
      (ComputableInPolyTime.fst encG (encFinEnum (Fin 3)))
    have hnv := (ComputableInPolyTime.fst encUnary _).comp' hst
    have hpair := (ComputableInPolyTime.snd encUnary _).comp' hst
    have hstk := (ComputableInPolyTime.fst (encList encNat) (encList encDecompF)).comp' hpair
    have hcs := (ComputableInPolyTime.snd (encList encNat) (encList encDecompF)).comp' hpair
    have hnvN := computableInPolyTime_unaryToNat.comp' hnv
    have hnv1 := ComputableInPolyTime.unary_add' hnv (ComputableInPolyTime.const 1)
    have hu1 := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp' hstk
    have htl := (ComputableInPolyTime.listTail encNat).comp' hstk
    have hu2 := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp' htl
    have htl2 := (ComputableInPolyTime.listTail encNat).comp' htl
    refine ComputableInPolyTime.finite_cases (Tag := Fin 3)
      (branch := fun tag (q : (ℕ × FlattenSt) × Fin 3) =>
        flattenTokStep q.1.1 q.1.2 (.inr (.inr tag)))
      (ComputableInPolyTime.snd encG (encFinEnum (Fin 3))) fun tag => ?_
    fin_cases tag
    · have hf := computableInPolyTime_varAddFormula.comp'
        (ComputableInPolyTime.prod (ComputableInPolyTime.prod hu1 hu2) hnvN)
      exact (ComputableInPolyTime.prod hnv1
        (ComputableInPolyTime.prod ((ComputableInPolyTime.cons encNat).comp'
          (ComputableInPolyTime.prod hnvN htl2))
          ((ComputableInPolyTime.cons encDecompF).comp'
            (ComputableInPolyTime.prod hf hcs)))).of_enc_eq fun _ => rfl
    · have hf := computableInPolyTime_varNegFormula.comp' (ComputableInPolyTime.prod hu1 hnvN)
      exact (ComputableInPolyTime.prod hnv1
        (ComputableInPolyTime.prod ((ComputableInPolyTime.cons encNat).comp'
          (ComputableInPolyTime.prod hnvN htl))
          ((ComputableInPolyTime.cons encDecompF).comp'
            (ComputableInPolyTime.prod hf hcs)))).of_enc_eq fun _ => rfl
    · have hf := computableInPolyTime_varFloorFormula.comp' (ComputableInPolyTime.prod hu1 hnvN)
      exact (ComputableInPolyTime.prod hnv1
        (ComputableInPolyTime.prod ((ComputableInPolyTime.cons encNat).comp'
          (ComputableInPolyTime.prod hnvN htl))
          ((ComputableInPolyTime.cons encDecompF).comp'
            (ComputableInPolyTime.prod hf hcs)))).of_enc_eq fun _ => rfl
  have hright := ComputableInPolyTime.sumElimSnd
    (ea := encNat) (eb := encFinEnum (Fin 3)) (eg := encG) (ed := encFlattenSt)
    (left := fun p k => flattenTokStep p.1 p.2 (.inr (.inl k)))
    (right := fun p tag => flattenTokStep p.1 p.2 (.inr (.inr tag)))
    hvar hop
  have hright' : ComputableInPolyTime
      (fun q : (ℕ × FlattenSt) × (ℕ ⊕ Fin 3) => flattenTokStep q.1.1 q.1.2 (.inr q.2))
      (encPair encG (encSum encNat (encFinEnum (Fin 3)))) encFlattenSt :=
    hright.of_enc_eq fun q => by cases q.2 <;> rfl
  have hall := ComputableInPolyTime.sumElimSnd
    (ea := encIntBin) (eb := encSum encNat (encFinEnum (Fin 3))) (eg := encG) (ed := encFlattenSt)
    (left := fun p c => flattenTokStep p.1 p.2 (.inl c))
    (right := fun p r => flattenTokStep p.1 p.2 (.inr r))
    hleft hright'
  exact hall.of_enc_eq fun q => by cases q.2 <;> rfl

private theorem encLength_encNat_le (n : ℕ) : (encNat n).length ≤ n := by
  change n.bits.length ≤ n
  have h1 := Nat.size_eq_bits_len n
  have h2 := Nat.size_le_self n
  omega

private theorem computableInPolyTime_flattenTermAux :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × LIRATerm => flattenTermAux q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encLIRATerm)
      (encPair encNat (encPair encUnary (encList encDecompF))) := by
  let encIn := encPair (encPair encUnary encUnary) encLIRATerm
  have htokTerm : ComputableInPolyTime LIRATerm.tokens encLIRATerm (encList encLIRATok) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have htokens : ComputableInPolyTime (fun q : (ℕ × ℕ) × LIRATerm => q.2.tokens.reverse)
      encIn (encList encLIRATok) :=
    (ComputableInPolyTime.listReverse encLIRATok).comp'
      (htokTerm.comp' (ComputableInPolyTime.snd (encPair encUnary encUnary) encLIRATerm))
  have hpar : ComputableInPolyTime (fun q : (ℕ × ℕ) × LIRATerm => q.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp'
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encLIRATerm)
  have hinit : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × LIRATerm => (q.1.2, ([] : List ℕ), ([] : List (BoolFormula DecompAtom))))
      encIn encFlattenSt :=
    ComputableInPolyTime.prod
      ((ComputableInPolyTime.snd encUnary encUnary).comp'
        (ComputableInPolyTime.fst (encPair encUnary encUnary) encLIRATerm))
      (ComputableInPolyTime.prod (ComputableInPolyTime.const []) (ComputableInPolyTime.const []))
  obtain ⟨cc, dc, hcc⟩ := computableInPolyTime_varConstFormula.polyBounded_length.exists_le
  obtain ⟨ca, da, hca⟩ := computableInPolyTime_varAddFormula.polyBounded_length.exists_le
  obtain ⟨cn, dn, hcn⟩ := computableInPolyTime_varNegFormula.polyBounded_length.exists_le
  obtain ⟨cf, df, hcf⟩ := computableInPolyTime_varFloorFormula.polyBounded_length.exists_le
  let C := max (max cc ca) (max cn cf) + 1
  let D := max (max dc da) (max dn df)
  let V : (ℕ × ℕ) × LIRATerm → ℕ := fun q => 2 * (encIn q).length + 4
  let M : (ℕ × ℕ) × LIRATerm → ℕ := fun q => 10 * V q + 10
  let Fmax : (ℕ × ℕ) × LIRATerm → ℕ := fun q => C * (M q + 1) ^ D + 1
  let B : (ℕ × ℕ) × LIRATerm → ℕ := fun q =>
    2 * V q + 1 + (2 * (V q * (2 * V q + 1)) + 1 + V q * (2 * Fmax q + 1))
  have hV : PolyBounded (fun q => (encIn q).length) V :=
    ((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 4)
  have hM : PolyBounded (fun q => (encIn q).length) M :=
    ((PolyBounded.const 10).mul hV).add (PolyBounded.const 10)
  have hFmax : PolyBounded (fun q => (encIn q).length) Fmax :=
    ((PolyBounded.const C).mul ((hM.add (PolyBounded.const 1)).pow D)).add (PolyBounded.const 1)
  have hB : PolyBounded (fun q => (encIn q).length) B := by
    dsimp only [B]
    exact (((PolyBounded.const 2).mul hV).add (PolyBounded.const 1)).add
      ((((PolyBounded.const 2).mul (hV.mul (((PolyBounded.const 2).mul hV).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1)).add
        (hV.mul (((PolyBounded.const 2).mul hFmax).add (PolyBounded.const 1))))
  have hfold : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × LIRATerm =>
        q.2.tokens.reverse.foldl (flattenTokStep q.1.1) (q.1.2, [], []))
      encIn encFlattenSt := by
    refine ComputableInPolyTime.foldlWith (encIn := encIn) (encP := encUnary)
      (encA := encLIRATok) (encB := encFlattenSt)
      (par := fun q => q.1.1) (step := flattenTokStep)
      hpar htokens hinit computableInPolyTime_flattenTokStep hB fun q i _ => ?_
    have hq_nv : q.1.2 ≤ (encIn q).length := by
      simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hq_toks : q.2.tokens.length ≤ (encIn q).length := by
      have h1 : q.2.tokens.length ≤ (encLIRATerm q.2).length :=
        length_le_length_encList encLIRATok q.2.tokens
      have h2 : (encLIRATerm q.2).length ≤ (encIn q).length := by
        simp only [encIn, length_encPair]; omega
      exact h1.trans h2
    have hinv : ∀ (l : List LIRATok),
        (∀ tok ∈ l, match tok with
          | .inl c => (encIntBin c).length ≤ (encIn q).length
          | .inr (.inl k) => (encNat k).length ≤ (encIn q).length
          | .inr (.inr _) => True) →
        l.length ≤ q.2.tokens.length →
        let st := l.foldl (flattenTokStep q.1.1) (q.1.2, [], [])
        st.1 ≤ q.1.2 + l.length ∧
        st.2.1.length ≤ l.length ∧
        (∀ v ∈ st.2.1, (encNat v).length ≤ V q) ∧
        st.2.2.length ≤ l.length ∧
        (∀ f ∈ st.2.2, (encDecompF f).length ≤ Fmax q) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _ _; simp [Fmax]
      | append_singleton l tok ih =>
        intro hl hlen
        have hlen' : l.length ≤ q.2.tokens.length := by
          simp only [List.length_append, List.length_singleton] at hlen; omega
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (fun u hu => hl u (List.mem_append_left _ hu)) hlen'
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
          List.length_singleton]
        set st := l.foldl (flattenTokStep q.1.1) (q.1.2, [], [])
        have hst1_le : st.1 ≤ V q := by dsimp only [V]; omega
        have hst1_enc : (encNat st.1).length ≤ V q := (encLength_encNat_le st.1).trans hst1_le
        have hhd_enc : (encNat (st.2.1.headD 0)).length ≤ V q := by
          cases hstk : st.2.1 with
          | nil => exact (encLength_encNat_le 0).trans (Nat.zero_le _)
          | cons v vs => exact h3 v (by simp [hstk])
        have hhd2_enc : (encNat (st.2.1.tail.headD 0)).length ≤ V q := by
          cases hstk : st.2.1 with
          | nil => exact (encLength_encNat_le 0).trans (Nat.zero_le _)
          | cons v vs =>
            cases vs with
            | nil => exact (encLength_encNat_le 0).trans (Nat.zero_le _)
            | cons v₂ vs₂ => exact h3 v₂ (by simp [hstk])
        have htok_mem := hl tok (List.mem_append_right _ (by simp))
        have hmono_C : ∀ {c d x : ℕ}, c ≤ C → d ≤ D → x ≤ M q →
            c * (x + 1) ^ d ≤ Fmax q := fun {c d x} hc hd hx => by
          have h1' : c * (x + 1) ^ d ≤ C * (M q + 1) ^ D := by
            calc c * (x + 1) ^ d ≤ C * (x + 1) ^ d := Nat.mul_le_mul_right _ hc
              _ ≤ C * (M q + 1) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
              _ ≤ C * (M q + 1) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)
          dsimp only [Fmax]; omega
        rcases tok with c | (k | tag)
        · simp only [flattenTokStep, List.length_cons, List.mem_cons, forall_eq_or_imp]
          refine ⟨by omega, by omega, ⟨hst1_enc, h3⟩, by omega, ?_, h5⟩
          have hb := hcc (st.1, c)
          have harg : (encPair encNat encIntBin (st.1, c)).length ≤ M q := by
            have hsV : (encIntBin c).length ≤ V q := by dsimp only [V] at htok_mem ⊢; omega
            simp only [length_encPair, M]; omega
          exact hb.trans (hmono_C (by omega) (by omega) harg)
        · dsimp only [flattenTokStep]
          split_ifs
          · simp only [List.length_cons, List.mem_cons, forall_eq_or_imp]
            exact ⟨by omega, by omega, ⟨by dsimp only [V] at htok_mem ⊢; omega, h3⟩,
              by omega, h5⟩
          · simp only [List.length_cons, List.mem_cons, forall_eq_or_imp]
            refine ⟨by omega, by omega, ⟨hst1_enc, h3⟩, by omega, ?_, h5⟩
            have hb := hcc (st.1, 0)
            have h0 : (encIntBin 0).length = 1 := by decide
            have harg : (encPair encNat encIntBin (st.1, 0)).length ≤ M q := by
              simp only [length_encPair, h0, M]; omega
            exact hb.trans (hmono_C (by omega) (by omega) harg)
        · fin_cases tag
          · simp only [flattenTokStep, List.length_cons, List.mem_cons, forall_eq_or_imp]
            have htl2_len : st.2.1.tail.tail.length ≤ st.2.1.length := by
              simp only [List.length_tail]; omega
            have htl2_mem : ∀ v ∈ st.2.1.tail.tail, (encNat v).length ≤ V q := fun v hv =>
              h3 v (List.mem_of_mem_tail (List.mem_of_mem_tail hv))
            refine ⟨by omega, by omega, ⟨hst1_enc, htl2_mem⟩, by omega, ?_, h5⟩
            have hb := hca ((st.2.1.headD 0, st.2.1.tail.headD 0), st.1)
            have harg : (encPair (encPair encNat encNat) encNat
                ((st.2.1.headD 0, st.2.1.tail.headD 0), st.1)).length ≤ M q := by
              simp only [length_encPair, M]; omega
            exact hb.trans (hmono_C (by omega) (by omega) harg)
          · simp only [flattenTokStep, List.length_cons, List.mem_cons, forall_eq_or_imp]
            have htl_len : st.2.1.tail.length ≤ st.2.1.length := by
              simp only [List.length_tail]; omega
            have htl_mem : ∀ v ∈ st.2.1.tail, (encNat v).length ≤ V q := fun v hv =>
              h3 v (List.mem_of_mem_tail hv)
            refine ⟨by omega, by omega, ⟨hst1_enc, htl_mem⟩, by omega, ?_, h5⟩
            have hb := hcn (st.2.1.headD 0, st.1)
            have harg : (encPair encNat encNat (st.2.1.headD 0, st.1)).length ≤ M q := by
              simp only [length_encPair, M]; omega
            exact hb.trans (hmono_C (by omega) (by omega) harg)
          · simp only [flattenTokStep, List.length_cons, List.mem_cons, forall_eq_or_imp]
            have htl_len : st.2.1.tail.length ≤ st.2.1.length := by
              simp only [List.length_tail]; omega
            have htl_mem : ∀ v ∈ st.2.1.tail, (encNat v).length ≤ V q := fun v hv =>
              h3 v (List.mem_of_mem_tail hv)
            refine ⟨by omega, by omega, ⟨hst1_enc, htl_mem⟩, by omega, ?_, h5⟩
            have hb := hcf (st.2.1.headD 0, st.1)
            have harg : (encPair encNat encNat (st.2.1.headD 0, st.1)).length ≤ M q := by
              simp only [length_encPair, M]; omega
            exact hb.trans (hmono_C (by omega) (by omega) harg)
    have htake_mem : ∀ tok ∈ q.2.tokens.reverse.take i,
        match tok with
        | .inl c => (encIntBin c).length ≤ (encIn q).length
        | .inr (.inl k) => (encNat k).length ≤ (encIn q).length
        | .inr (.inr _) => True := by
      intro tok htok
      have hmem : tok ∈ q.2.tokens := List.mem_reverse.mp (List.mem_of_mem_take htok)
      have h1 : (encLIRATok tok).length ≤ (encLIRATerm q.2).length :=
        length_le_encList_of_mem encLIRATok hmem
      have h2 : (encLIRATerm q.2).length ≤ (encIn q).length := by
        simp only [encIn, length_encPair]; omega
      rcases tok with c | (k | tag)
      · simp only [encLIRATok_inl, length_encSum, Sum.elim_inl] at h1; omega
      · simp only [encLIRATok_inr, length_encSum, Sum.elim_inr,
        Sum.elim_inl] at h1; omega
      · trivial
    have htake_len : (q.2.tokens.reverse.take i).length ≤ q.2.tokens.length := by
      simp only [List.length_take, List.length_reverse]; omega
    obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hinv _ htake_mem htake_len
    set st := (q.2.tokens.reverse.take i).foldl (flattenTokStep q.1.1) (q.1.2, [], [])
    have henc_stk := length_encList_le encNat st.2.1 hs3
    have henc_cs := length_encList_le encDecompF st.2.2 hs5
    have hmul1 : st.2.1.length * (2 * V q + 1) ≤ V q * (2 * V q + 1) :=
      Nat.mul_le_mul_right _ (by dsimp only [V]; omega)
    have hmul2 : st.2.2.length * (2 * Fmax q + 1) ≤ V q * (2 * Fmax q + 1) :=
      Nat.mul_le_mul_right _ (by dsimp only [V]; omega)
    simp only [encFlattenSt, length_encPair, encUnary_apply, List.length_replicate, B]
    have hst1_V : st.1 ≤ V q := by dsimp only [V]; omega
    omega
  have hout := ComputableInPolyTime.prod
    ((ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp'
      ((ComputableInPolyTime.fst (encList encNat) (encList encDecompF)).comp'
        ((ComputableInPolyTime.snd encUnary _).comp' hfold)))
    (ComputableInPolyTime.prod
      ((ComputableInPolyTime.fst encUnary _).comp' hfold)
      ((ComputableInPolyTime.snd (encList encNat) (encList encDecompF)).comp'
        ((ComputableInPolyTime.snd encUnary _).comp' hfold)))
  refine hout.of_enc_eq fun q => ?_
  simp only [foldl_flattenTokStep, List.append_nil, List.headD_cons]

/-! ### Top-Level Body Decomposition in Polynomial Time -/

private abbrev DecompSt : Type :=
  ℕ × List (BoolFormula DecompAtom) × List (BoolTok DecompAtom)

private abbrev encDecompT : BoolTok DecompAtom ↪ List Bool :=
  encBoolTok encDecompAtom

private abbrev encDecompSt : DecompSt ↪ List Bool :=
  encPair encUnary (encPair (encList encDecompF) (encList encDecompT))

private def decompBodyStep (numOrig : ℕ) (st : DecompSt) : BoolTok LIRAAtom → DecompSt
  | .inl (.lt t₁ t₂) =>
    let (u₁, nv₁, cs₁) := flattenTermAux numOrig st.1 t₁
    let (u₂, nv₂, cs₂) := flattenTermAux numOrig nv₁ t₂
    (nv₂, cs₂ ++ cs₁ ++ st.2.1, (ltDecompFormula u₁ u₂).tokens.reverse ++ st.2.2)
  | .inl (.eq t₁ t₂) =>
    let (u₁, nv₁, cs₁) := flattenTermAux numOrig st.1 t₁
    let (u₂, nv₂, cs₂) := flattenTermAux numOrig nv₁ t₂
    (nv₂, cs₂ ++ cs₁ ++ st.2.1, (eqDecompFormula u₁ u₂).tokens.reverse ++ st.2.2)
  | .inr tag => (st.1, st.2.1, .inr tag :: st.2.2)

private theorem foldl_decompBodyStep (numOrig : ℕ) (φ : BoolFormula LIRAAtom) (nextVar : ℕ)
    (csAcc : List (BoolFormula DecompAtom)) (outRev : List (BoolTok DecompAtom)) :
    φ.tokens.foldl (decompBodyStep numOrig) (nextVar, csAcc, outRev) =
      let (nv, cs, ψ) := decompBodyAux numOrig nextVar φ
      (nv, cs ++ csAcc, ψ.tokens.reverse ++ outRev) := by
  induction φ generalizing nextVar csAcc outRev with
  | atom a =>
    cases a <;> simp [decompBodyStep, List.append_assoc]
  | tt => simp [decompBodyStep]
  | ff => simp [decompBodyStep]
  | not φ ih =>
    simp only [      BoolFormula.tokens_not, List.foldl_cons,
        decompBodyStep, ih,           decompBodyAux_not,       List.reverse_cons, List.append_assoc,
          List.singleton_append]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [      BoolFormula.tokens_and, List.foldl_cons,
        decompBodyStep, List.foldl_append, ih₁, ih₂,
        decompBodyAux_and, List.reverse_cons,
          List.reverse_append, List.append_assoc,
      List.singleton_append]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [      BoolFormula.tokens_or, List.foldl_cons,
        decompBodyStep, List.foldl_append, ih₁, ih₂,
        decompBodyAux_or, List.reverse_cons,
          List.reverse_append, List.append_assoc,
      List.singleton_append]

private theorem computableInPolyTime_decompBodyStep :
    ComputableInPolyTime
      (fun q : (ℕ × DecompSt) × BoolTok LIRAAtom => decompBodyStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encDecompSt) (encBoolTok encLIRAAtom)) encDecompSt := by
  let encG := encPair encUnary encDecompSt
  have hmkAtom : ∀ (cmp : ℕ × ℕ → BoolFormula DecompAtom),
      ComputableInPolyTime cmp (encPair encNat encNat) encDecompF →
      ComputableInPolyTime
        (fun q : (ℕ × DecompSt) × (LIRATerm × LIRATerm) =>
          let (u₁, nv₁, cs₁) := flattenTermAux q.1.1 q.1.2.1 q.2.1
          let (u₂, nv₂, cs₂) := flattenTermAux q.1.1 nv₁ q.2.2
          (nv₂, cs₂ ++ cs₁ ++ q.1.2.2.1, (cmp (u₁, u₂)).tokens.reverse ++ q.1.2.2.2))
        (encPair encG (encPair encLIRATerm encLIRATerm)) encDecompSt := by
    intro cmp hcmp
    let enc := encPair encG (encPair encLIRATerm encLIRATerm)
    have hno := (ComputableInPolyTime.fst encUnary encDecompSt).comp'
      (ComputableInPolyTime.fst encG (encPair encLIRATerm encLIRATerm))
    have hst := (ComputableInPolyTime.snd encUnary encDecompSt).comp'
      (ComputableInPolyTime.fst encG (encPair encLIRATerm encLIRATerm))
    have hnv := (ComputableInPolyTime.fst encUnary _).comp' hst
    have hpair := (ComputableInPolyTime.snd encUnary _).comp' hst
    have hcs := (ComputableInPolyTime.fst (encList encDecompF) (encList encDecompT)).comp' hpair
    have hout := (ComputableInPolyTime.snd (encList encDecompF) (encList encDecompT)).comp' hpair
    have ht1 := (ComputableInPolyTime.fst encLIRATerm encLIRATerm).comp'
      (ComputableInPolyTime.snd encG (encPair encLIRATerm encLIRATerm))
    have ht2 := (ComputableInPolyTime.snd encLIRATerm encLIRATerm).comp'
      (ComputableInPolyTime.snd encG (encPair encLIRATerm encLIRATerm))
    have hr1 := computableInPolyTime_flattenTermAux.comp'
      (ComputableInPolyTime.prod (ComputableInPolyTime.prod hno hnv) ht1)
    have hu1 := (ComputableInPolyTime.fst encNat _).comp' hr1
    have hr1s := (ComputableInPolyTime.snd encNat _).comp' hr1
    have hnv1 := (ComputableInPolyTime.fst encUnary (encList encDecompF)).comp' hr1s
    have hcs1 := (ComputableInPolyTime.snd encUnary (encList encDecompF)).comp' hr1s
    have hr2 := computableInPolyTime_flattenTermAux.comp'
      (ComputableInPolyTime.prod (ComputableInPolyTime.prod hno hnv1) ht2)
    have hu2 := (ComputableInPolyTime.fst encNat _).comp' hr2
    have hr2s := (ComputableInPolyTime.snd encNat _).comp' hr2
    have hnv2 := (ComputableInPolyTime.fst encUnary (encList encDecompF)).comp' hr2s
    have hcs2 := (ComputableInPolyTime.snd encUnary (encList encDecompF)).comp' hr2s
    have hcs12 := (ComputableInPolyTime.listAppend encDecompF).comp'
      (ComputableInPolyTime.prod hcs2 hcs1)
    have hcsAll := (ComputableInPolyTime.listAppend encDecompF).comp'
      (ComputableInPolyTime.prod hcs12 hcs)
    have htoks := (ComputableInPolyTime.listReverse encDecompT).comp'
      ((computableInPolyTime_boolFormula_tokens encDecompAtom).comp'
        (hcmp.comp' (ComputableInPolyTime.prod hu1 hu2)))
    have houtAll := (ComputableInPolyTime.listAppend encDecompT).comp'
      (ComputableInPolyTime.prod htoks hout)
    exact ComputableInPolyTime.prod hnv2 (ComputableInPolyTime.prod hcsAll houtAll)
  have hlt := hmkAtom (fun p => ltDecompFormula p.1 p.2) computableInPolyTime_ltDecompFormula
  have heq := hmkAtom (fun p => eqDecompFormula p.1 p.2) computableInPolyTime_eqDecompFormula
  have hsumAtom := ComputableInPolyTime.sumElimSnd
    (ea := encPair encLIRATerm encLIRATerm) (eb := encPair encLIRATerm encLIRATerm)
    (eg := encG) (ed := encDecompSt)
    (left := fun p ts => decompBodyStep p.1 p.2 (.inl (.lt ts.1 ts.2)))
    (right := fun p ts => decompBodyStep p.1 p.2 (.inl (.eq ts.1 ts.2)))
    hlt heq
  have hatomIn : ComputableInPolyTime
      (fun q : (ℕ × DecompSt) × LIRAAtom => (q.1, q.2.toSum))
      (encPair encG encLIRAAtom)
      (encPair encG (encSum (encPair encLIRATerm encLIRATerm) (encPair encLIRATerm encLIRATerm))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hatom : ComputableInPolyTime
      (fun q : (ℕ × DecompSt) × LIRAAtom => decompBodyStep q.1.1 q.1.2 (.inl q.2))
      (encPair encG encLIRAAtom) encDecompSt :=
    (hsumAtom.comp' hatomIn).of_enc_eq fun q => by cases q.2 <;> rfl
  have htag : ComputableInPolyTime
      (fun q : (ℕ × DecompSt) × Fin 5 => decompBodyStep q.1.1 q.1.2 (.inr q.2))
      (encPair encG (encFinEnum (Fin 5))) encDecompSt := by
    have hst := (ComputableInPolyTime.snd encUnary encDecompSt).comp'
      (ComputableInPolyTime.fst encG (encFinEnum (Fin 5)))
    have hnv := (ComputableInPolyTime.fst encUnary _).comp' hst
    have hpair := (ComputableInPolyTime.snd encUnary _).comp' hst
    have hcs := (ComputableInPolyTime.fst (encList encDecompF) (encList encDecompT)).comp' hpair
    have hout := (ComputableInPolyTime.snd (encList encDecompF) (encList encDecompT)).comp' hpair
    have htok := (ComputableInPolyTime.sumInr encDecompAtom (encFinEnum (Fin 5))).comp'
      (ComputableInPolyTime.snd encG (encFinEnum (Fin 5)))
    exact ComputableInPolyTime.prod hnv
      (ComputableInPolyTime.prod hcs
        ((ComputableInPolyTime.cons encDecompT).comp' (ComputableInPolyTime.prod htok hout)))
  have hall := ComputableInPolyTime.sumElimSnd
    (ea := encLIRAAtom) (eb := encFinEnum (Fin 5)) (eg := encG) (ed := encDecompSt)
    (left := fun p a => decompBodyStep p.1 p.2 (.inl a))
    (right := fun p tag => decompBodyStep p.1 p.2 (.inr tag))
    hatom htag
  exact hall.of_enc_eq fun q => by cases q.2 <;> rfl

/-- **Lemma `lem:decomposition` (Polynomial-Time Computability, `main.tex:772`)**:
`decomposeLIRA` is computable in polynomial time. -/
theorem computableInPolyTime_decomposeLIRA :
    ComputableInPolyTime decomposeLIRA encExLIRAFormula encExDecompFormula := by
  have htupleIn : ComputableInPolyTime
      (fun φ : ExLIRAFormula => (φ.freeSorts, φ.boundSorts, φ.body))
      encExLIRAFormula
      (encPair (encList encBool) (encPair (encList encBool) (encBoolFormula encLIRAAtom))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hfree : ComputableInPolyTime ExLIRAFormula.freeSorts encExLIRAFormula (encList encBool) :=
    (ComputableInPolyTime.fst (encList encBool) _).comp' htupleIn
  have hbound : ComputableInPolyTime ExLIRAFormula.boundSorts encExLIRAFormula (encList encBool) :=
    ((ComputableInPolyTime.fst (encList encBool) _).comp'
      (ComputableInPolyTime.snd (encList encBool) _)).comp' htupleIn
  have hbody : ComputableInPolyTime ExLIRAFormula.body encExLIRAFormula
      (encBoolFormula encLIRAAtom) :=
    ((ComputableInPolyTime.snd (encList encBool) _).comp'
      (ComputableInPolyTime.snd (encList encBool) _)).comp' htupleIn
  have hm := (ComputableInPolyTime.length_list encBool).comp' hfree
  have hn := (ComputableInPolyTime.length_list encBool).comp' hbound
  have hnumOrig := ComputableInPolyTime.unary_add' hm hn
  have htokens := (computableInPolyTime_boolFormula_tokens encLIRAAtom).comp' hbody
  have hinit : ComputableInPolyTime
      (fun φ : ExLIRAFormula =>
        (φ.freeSorts.length + φ.boundSorts.length,
          ([] : List (BoolFormula DecompAtom)), ([] : List (BoolTok DecompAtom))))
      encExLIRAFormula encDecompSt :=
    ComputableInPolyTime.prod hnumOrig
      (ComputableInPolyTime.prod (ComputableInPolyTime.const []) (ComputableInPolyTime.const []))
  obtain ⟨cf, df, hcf⟩ := computableInPolyTime_flattenTermAux.polyBounded_length.exists_le
  obtain ⟨clt, dlt, hclt⟩ := computableInPolyTime_ltDecompFormula.polyBounded_length.exists_le
  obtain ⟨ceq, deq, hceq⟩ := computableInPolyTime_eqDecompFormula.polyBounded_length.exists_le
  let K := max (max cf clt) ceq + 1
  let D := max (max df dlt) deq
  let L : ExLIRAFormula → ℕ := fun φ => (encExLIRAFormula φ).length
  let NV : ExLIRAFormula → ℕ := fun φ => 2 * L φ + 2
  let M : ExLIRAFormula → ℕ := fun φ => 10 * NV φ + 10
  let StepB : ExLIRAFormula → ℕ := fun φ => 4 * (K * (M φ + 1) ^ D) + 30
  let B : ExLIRAFormula → ℕ := fun φ =>
    2 * NV φ + 1 + (2 * (L φ * StepB φ) + 1 + L φ * StepB φ)
  have hL : PolyBounded (fun φ => (encExLIRAFormula φ).length) L := PolyBounded.self
  have hNV : PolyBounded (fun φ => (encExLIRAFormula φ).length) NV :=
    ((PolyBounded.const 2).mul hL).add (PolyBounded.const 2)
  have hM : PolyBounded (fun φ => (encExLIRAFormula φ).length) M :=
    ((PolyBounded.const 10).mul hNV).add (PolyBounded.const 10)
  have hStepB : PolyBounded (fun φ => (encExLIRAFormula φ).length) StepB :=
    ((PolyBounded.const 4).mul
      ((PolyBounded.const K).mul ((hM.add (PolyBounded.const 1)).pow D))).add
      (PolyBounded.const 30)
  have hB : PolyBounded (fun φ => (encExLIRAFormula φ).length) B := by
    dsimp only [B]
    exact (((PolyBounded.const 2).mul hNV).add (PolyBounded.const 1)).add
      ((((PolyBounded.const 2).mul (hL.mul hStepB)).add (PolyBounded.const 1)).add
        (hL.mul hStepB))
  have hfold : ComputableInPolyTime
      (fun φ : ExLIRAFormula =>
        φ.body.tokens.foldl (decompBodyStep (φ.freeSorts.length + φ.boundSorts.length))
          (φ.freeSorts.length + φ.boundSorts.length, [], []))
      encExLIRAFormula encDecompSt := by
    refine ComputableInPolyTime.foldlWith (encIn := encExLIRAFormula) (encP := encUnary)
      (encA := encBoolTok encLIRAAtom) (encB := encDecompSt)
      (par := fun φ => φ.freeSorts.length + φ.boundSorts.length)
      (step := decompBodyStep) hnumOrig htokens hinit computableInPolyTime_decompBodyStep hB
      fun φ i _ => ?_
    have hmn_le : φ.freeSorts.length + φ.boundSorts.length ≤ L φ := by
      have hf1 := length_le_length_encList encBool φ.freeSorts
      have hb1 := length_le_length_encList encBool φ.boundSorts
      have hlen : (encExLIRAFormula φ).length =
          2 * (encList encBool φ.freeSorts).length + 1 +
          (2 * (encList encBool φ.boundSorts).length + 1 +
            (encBoolFormula encLIRAAtom φ.body).length) := by
        change (encPair (encList encBool)
          (encPair (encList encBool) (encBoolFormula encLIRAAtom))
          (φ.freeSorts, φ.boundSorts, φ.body)).length = _
        simp only [length_encPair]
      dsimp only [L]; omega
    have hbody_le : (encBoolFormula encLIRAAtom φ.body).length ≤ L φ := by
      change _ ≤ (encPair (encList encBool)
        (encPair (encList encBool) (encBoolFormula encLIRAAtom))
        (φ.freeSorts, φ.boundSorts, φ.body)).length
      simp only [length_encPair]; omega
    have hterm_nv : ∀ (no nv : ℕ) (t : LIRATerm),
        (flattenTermAux no nv t).2.1 ≤ nv + t.tokens.length := by
      intro no nv t
      induction t generalizing nv with
      | const _ => simp
      | var _ =>
        simp only [flattenTermAux_var,           LIRATerm.tokens_var,
            List.length_singleton]
        split_ifs <;> simp
      | add t₁ t₂ ih₁ ih₂ =>
        simp only [flattenTermAux_add,
            LIRATerm.tokens_add, List.length_cons,
              List.length_append]
        rcases h2 : flattenTermAux no nv t₂ with ⟨u₂, nv₂, cs₂⟩
        rcases h1 : flattenTermAux no nv₂ t₁ with ⟨u₁, nv₁, cs₁⟩
        have h2' := ih₂ nv; rw [h2] at h2'
        have h1' := ih₁ nv₂; rw [h1] at h1'
        dsimp only at h1' h2' ⊢; omega
      | neg t ih =>
        simp only [          flattenTermAux_neg,             LIRATerm.tokens_neg, List.length_cons]
        rcases h1 : flattenTermAux no nv t with ⟨u₁, nv₁, cs₁⟩
        have h1' := ih nv; rw [h1] at h1'; dsimp only at h1' ⊢; omega
      | floor t ih =>
        simp only [          flattenTermAux_floor,             LIRATerm.tokens_floor,
          List.length_cons]
        rcases h1 : flattenTermAux no nv t with ⟨u₁, nv₁, cs₁⟩
        have h1' := ih nv; rw [h1] at h1'; dsimp only at h1' ⊢; omega
    have hterm_u : ∀ (no nv : ℕ) (t : LIRATerm),
        (flattenTermAux no nv t).1 ≤ max no (nv + t.tokens.length) := by
      intro no nv t
      induction t generalizing nv with
      | const _ => simp
      | var k =>
        simp only [flattenTermAux_var,           LIRATerm.tokens_var,
            List.length_singleton]
        split_ifs <;> dsimp only <;> omega
      | add t₁ t₂ ih₁ ih₂ =>
        simp only [flattenTermAux_add,
            LIRATerm.tokens_add, List.length_cons,
              List.length_append]
        rcases h2 : flattenTermAux no nv t₂ with ⟨u₂, nv₂, cs₂⟩
        rcases h1 : flattenTermAux no nv₂ t₁ with ⟨u₁, nv₁, cs₁⟩
        have h2' := hterm_nv no nv t₂; rw [h2] at h2'
        have h1' := hterm_nv no nv₂ t₁; rw [h1] at h1'
        dsimp only at h1' h2' ⊢; omega
      | neg t ih =>
        simp only [          flattenTermAux_neg,             LIRATerm.tokens_neg, List.length_cons]
        rcases h1 : flattenTermAux no nv t with ⟨u₁, nv₁, cs₁⟩
        have h1' := hterm_nv no nv t; rw [h1] at h1'; dsimp only at h1' ⊢; omega
      | floor t ih =>
        simp only [          flattenTermAux_floor,             LIRATerm.tokens_floor,
          List.length_cons]
        rcases h1 : flattenTermAux no nv t with ⟨u₁, nv₁, cs₁⟩
        have h1' := hterm_nv no nv t; rw [h1] at h1'; dsimp only at h1' ⊢; omega
    have hinv : ∀ (l : List (BoolTok LIRAAtom)),
        (encList (encBoolTok encLIRAAtom) l).length ≤ L φ →
        let st := l.foldl (decompBodyStep (φ.freeSorts.length + φ.boundSorts.length))
          (φ.freeSorts.length + φ.boundSorts.length, [], [])
        st.1 ≤ φ.freeSorts.length + φ.boundSorts.length +
          (encList (encBoolTok encLIRAAtom) l).length ∧
        (encList encDecompF st.2.1).length ≤ l.length * StepB φ ∧
        (encList encDecompT st.2.2).length ≤ l.length * StepB φ := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _; simp
      | append_singleton l tok ih =>
        intro hlen
        have happ : (encList (encBoolTok encLIRAAtom) (l ++ [tok])).length =
            (encList (encBoolTok encLIRAAtom) l).length +
              (2 * (encBoolTok encLIRAAtom tok).length + 1) := by
          simp [length_encList]
        have hlen' : (encList (encBoolTok encLIRAAtom) l).length ≤ L φ := by omega
        obtain ⟨h1, h2, h3⟩ := ih hlen'
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
          List.length_singleton, Nat.add_mul, Nat.one_mul]
        set no := φ.freeSorts.length + φ.boundSorts.length
        set st := l.foldl (decompBodyStep no) (no, [], [])
        have htok_le : (encBoolTok encLIRAAtom tok).length ≤ L φ := by omega
        have hmono : ∀ {c d x : ℕ}, c ≤ K → d ≤ D → x ≤ M φ →
            c * (x + 1) ^ d ≤ K * (M φ + 1) ^ D := fun {c d x} hc hd hx => by
          calc c * (x + 1) ^ d ≤ K * (x + 1) ^ d := Nat.mul_le_mul_right _ hc
            _ ≤ K * (M φ + 1) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
            _ ≤ K * (M φ + 1) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)
        have hflat_step : ∀ (t₁ t₂ : LIRATerm),
            (encPair encLIRATerm encLIRATerm (t₁, t₂)).length ≤
              (encBoolTok encLIRAAtom tok).length →
            let r1 := flattenTermAux no st.1 t₁
            let r2 := flattenTermAux no r1.2.1 t₂
            r2.2.1 ≤ no + (encList (encBoolTok encLIRAAtom) (l ++ [tok])).length ∧
            (encList encDecompF (r2.2.2 ++ r1.2.2 ++ st.2.1)).length ≤
              l.length * StepB φ + StepB φ ∧
            (encNat r1.1).length ≤ NV φ ∧ (encNat r2.1).length ≤ NV φ := by
          intro t₁ t₂ hts
          have ht1_le : (encLIRATerm t₁).length ≤ (encBoolTok encLIRAAtom tok).length := by
            simp only [length_encPair] at hts; omega
          have ht2_le : (encLIRATerm t₂).length ≤ (encBoolTok encLIRAAtom tok).length := by
            simp only [length_encPair] at hts; omega
          have ht1_tok : t₁.tokens.length ≤ (encLIRATerm t₁).length :=
            length_le_length_encList encLIRATok t₁.tokens
          have ht2_tok : t₂.tokens.length ≤ (encLIRATerm t₂).length :=
            length_le_length_encList encLIRATok t₂.tokens
          have hnv1 := hterm_nv no st.1 t₁
          have hnv2 := hterm_nv no (flattenTermAux no st.1 t₁).2.1 t₂
          have harg1 : (encPair (encPair encUnary encUnary) encLIRATerm ((no, st.1), t₁)).length ≤
              M φ := by
            simp only [length_encPair, encUnary_apply, List.length_replicate, M, NV]; omega
          have harg2 : (encPair (encPair encUnary encUnary) encLIRATerm
              ((no, (flattenTermAux no st.1 t₁).2.1), t₂)).length ≤ M φ := by
            simp only [length_encPair, encUnary_apply, List.length_replicate, M, NV]; omega
          have hb1 := hcf ((no, st.1), t₁)
          have hb2 := hcf ((no, (flattenTermAux no st.1 t₁).2.1), t₂)
          have hcs1_le : (encList encDecompF (flattenTermAux no st.1 t₁).2.2).length ≤
              K * (M φ + 1) ^ D := by
            have hsub : (encList encDecompF (flattenTermAux no st.1 t₁).2.2).length ≤
                (encPair encNat (encPair encUnary (encList encDecompF))
                  (flattenTermAux no st.1 t₁)).length := by
              simp only [length_encPair]; omega
            exact (hsub.trans hb1).trans (hmono (by omega) (by omega) harg1)
          have hcs2_le :
              (encList encDecompF
                (flattenTermAux no (flattenTermAux no st.1 t₁).2.1 t₂).2.2).length ≤
              K * (M φ + 1) ^ D := by
            have hsub :
                (encList encDecompF
                  (flattenTermAux no (flattenTermAux no st.1 t₁).2.1 t₂).2.2).length ≤
                (encPair encNat (encPair encUnary (encList encDecompF))
                  (flattenTermAux no (flattenTermAux no st.1 t₁).2.1 t₂)).length := by
              simp only [length_encPair]; omega
            exact (hsub.trans hb2).trans (hmono (by omega) (by omega) harg2)
          have hu1_le : (encNat (flattenTermAux no st.1 t₁).1).length ≤ NV φ := by
            have hu1 := hterm_u no st.1 t₁
            exact (encLength_encNat_le _).trans (by dsimp only [NV]; omega)
          have hu2_le :
              (encNat (flattenTermAux no (flattenTermAux no st.1 t₁).2.1 t₂).1).length ≤ NV φ := by
            have hu2 := hterm_u no (flattenTermAux no st.1 t₁).2.1 t₂
            exact (encLength_encNat_le _).trans (by dsimp only [NV]; omega)
          refine ⟨by omega, ?_, hu1_le, hu2_le⟩
          rw [length_encList, List.map_append, List.map_append, List.sum_append, List.sum_append,
            ← length_encList, ← length_encList, ← length_encList]
          have hsb : K * (M φ + 1) ^ D + K * (M φ + 1) ^ D ≤ StepB φ := by
            dsimp only [StepB]; omega
          omega
        rcases tok with a | tag
        · cases a with
          | lt t₁ t₂ =>
            have hts : (encPair encLIRATerm encLIRATerm (t₁, t₂)).length ≤
                (encBoolTok encLIRAAtom (.inl (.lt t₁ t₂))).length := by
              have h1' : (encBoolTok encLIRAAtom (.inl (.lt t₁ t₂))).length =
                  (encLIRAAtom (.lt t₁ t₂)).length + 1 := by
                simp
              have h2' : (encLIRAAtom (.lt t₁ t₂)).length =
                  (encPair encLIRATerm encLIRATerm (t₁, t₂)).length + 1 := by
                change (encSum (encPair encLIRATerm encLIRATerm)
                  (encPair encLIRATerm encLIRATerm) (Sum.inl (t₁, t₂))).length = _
                simp
              omega
            obtain ⟨hnv', hcs', hu1, hu2⟩ := hflat_step t₁ t₂ hts
            simp only [decompBodyStep]
            refine ⟨hnv', hcs', ?_⟩
            set r1 := flattenTermAux no st.1 t₁
            set r2 := flattenTermAux no r1.2.1 t₂
            have harg : (encPair encNat encNat (r1.1, r2.1)).length ≤ M φ := by
              simp only [length_encPair, M]; omega
            have hlt_b : (encDecompF (ltDecompFormula r1.1 r2.1)).length ≤
                K * (M φ + 1) ^ D :=
              (hclt (r1.1, r2.1)).trans (hmono (by omega) (by omega) harg)
            have hrev : (encList encDecompT (ltDecompFormula r1.1 r2.1).tokens.reverse).length =
                (encDecompF (ltDecompFormula r1.1 r2.1)).length := by
              change (encList encDecompT _).length = (encList encDecompT _).length
              simp only [length_encList, List.map_reverse, List.sum_reverse]
            rw [length_encList, List.map_append, List.sum_append, ← length_encList,
              ← length_encList, hrev]
            have hsb : K * (M φ + 1) ^ D ≤ StepB φ := by dsimp only [StepB]; omega
            omega
          | eq t₁ t₂ =>
            have hts : (encPair encLIRATerm encLIRATerm (t₁, t₂)).length ≤
                (encBoolTok encLIRAAtom (.inl (.eq t₁ t₂))).length := by
              have h1' : (encBoolTok encLIRAAtom (.inl (.eq t₁ t₂))).length =
                  (encLIRAAtom (.eq t₁ t₂)).length + 1 := by
                simp
              have h2' : (encLIRAAtom (.eq t₁ t₂)).length =
                  (encPair encLIRATerm encLIRATerm (t₁, t₂)).length + 1 := by
                change (encSum (encPair encLIRATerm encLIRATerm)
                  (encPair encLIRATerm encLIRATerm) (Sum.inr (t₁, t₂))).length = _
                simp
              omega
            obtain ⟨hnv', hcs', hu1, hu2⟩ := hflat_step t₁ t₂ hts
            simp only [decompBodyStep]
            refine ⟨hnv', hcs', ?_⟩
            set r1 := flattenTermAux no st.1 t₁
            set r2 := flattenTermAux no r1.2.1 t₂
            have harg : (encPair encNat encNat (r1.1, r2.1)).length ≤ M φ := by
              simp only [length_encPair, M]; omega
            have heq_b : (encDecompF (eqDecompFormula r1.1 r2.1)).length ≤
                K * (M φ + 1) ^ D :=
              (hceq (r1.1, r2.1)).trans (hmono (by omega) (by omega) harg)
            have hrev : (encList encDecompT (eqDecompFormula r1.1 r2.1).tokens.reverse).length =
                (encDecompF (eqDecompFormula r1.1 r2.1)).length := by
              change (encList encDecompT _).length = (encList encDecompT _).length
              simp only [length_encList, List.map_reverse, List.sum_reverse]
            rw [length_encList, List.map_append, List.sum_append, ← length_encList,
              ← length_encList, hrev]
            have hsb : K * (M φ + 1) ^ D ≤ StepB φ := by dsimp only [StepB]; omega
            omega
        · simp only [decompBodyStep]
          have htag := length_encFinEnum_lt tag
          simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at htag
          have htok_len : (encDecompT (.inr tag)).length ≤ 5 := by
            simp only [encDecompT, encBoolTok_inr, length_encSum,
              Sum.elim_inr]; omega
          have hsb : 30 ≤ StepB φ := by dsimp only [StepB]; omega
          refine ⟨by omega, by omega, ?_⟩
          rw [length_encList, List.map_cons, List.sum_cons, ← length_encList]
          omega
    have htake_enc : (encList (encBoolTok encLIRAAtom) (φ.body.tokens.take i)).length ≤ L φ :=
      (length_encList_take_le (encBoolTok encLIRAAtom) φ.body.tokens i).trans hbody_le
    obtain ⟨hs1, hs2, hs3⟩ := hinv _ htake_enc
    have htake_len : (φ.body.tokens.take i).length ≤ L φ :=
      (by simp only [List.length_take]; omega :
        (φ.body.tokens.take i).length ≤ φ.body.tokens.length).trans
        ((length_tokens_le_encBoolFormula encLIRAAtom φ.body).trans hbody_le)
    set st := (φ.body.tokens.take i).foldl
      (decompBodyStep (φ.freeSorts.length + φ.boundSorts.length))
      (φ.freeSorts.length + φ.boundSorts.length, [], [])
    have hmul : (φ.body.tokens.take i).length * StepB φ ≤ L φ * StepB φ :=
      Nat.mul_le_mul_right _ htake_len
    simp only [encDecompSt, length_encPair, encUnary_apply, List.length_replicate, B]
    have hst1_NV : st.1 ≤ NV φ := by dsimp only [NV]; omega
    omega
  have hfinalNV : ComputableInPolyTime
      (fun φ : ExLIRAFormula =>
        (decompBodyAux (φ.freeSorts.length + φ.boundSorts.length)
          (φ.freeSorts.length + φ.boundSorts.length) φ.body).1)
      encExLIRAFormula encUnary :=
    ((ComputableInPolyTime.fst encUnary _).comp' hfold).of_enc_eq fun φ => by
      simp [foldl_decompBodyStep]
  have hconstrs : ComputableInPolyTime
      (fun φ : ExLIRAFormula =>
        (decompBodyAux (φ.freeSorts.length + φ.boundSorts.length)
          (φ.freeSorts.length + φ.boundSorts.length) φ.body).2.1)
      encExLIRAFormula (encList encDecompF) :=
    ((ComputableInPolyTime.fst (encList encDecompF) (encList encDecompT)).comp'
      ((ComputableInPolyTime.snd encUnary _).comp' hfold)).of_enc_eq fun φ => by
      simp [foldl_decompBodyStep]
  have houtForm : ComputableInPolyTime
      (fun φ : ExLIRAFormula =>
        (decompBodyAux (φ.freeSorts.length + φ.boundSorts.length)
          (φ.freeSorts.length + φ.boundSorts.length) φ.body).2.2)
      encExLIRAFormula encDecompF := by
    apply computableInPolyTime_boolFormula_of_tokens
    exact ((ComputableInPolyTime.listReverse encDecompT).comp'
      ((ComputableInPolyTime.snd (encList encDecompF) (encList encDecompT)).comp'
        ((ComputableInPolyTime.snd encUnary _).comp' hfold))).of_enc_eq fun φ => by
      simp [foldl_decompBodyStep]
  have hsortList : ComputableInPolyTime
      (fun φ : ExLIRAFormula =>
        (φ.freeSorts ++ φ.boundSorts).zipIdx.map fun p => sortConstrFormula p.1 p.2)
      encExLIRAFormula (encList encDecompF) := by
    have happ := (ComputableInPolyTime.listAppend encBool).comp'
      (ComputableInPolyTime.prod hfree hbound)
    have hzip := (ComputableInPolyTime.zipIdx encBool).comp' happ
    exact ComputableInPolyTime.mapWith
      (computableInPolyTime_sortConstrFormula.comp'
        (ComputableInPolyTime.snd encUnit (encPair encBool encUnary)))
      (ComputableInPolyTime.const ()) hzip
  have hsortConj := (computableInPolyTime_boolFormula_conjList encDecompAtom).comp' hsortList
  have hconstrsConj := (computableInPolyTime_boolFormula_conjList encDecompAtom).comp' hconstrs
  have hfullBody := computableInPolyTime_boolFormula_and houtForm
    (computableInPolyTime_boolFormula_and hsortConj hconstrsConj)
  have hnumBound := ComputableInPolyTime.unary_sub' hfinalNV hm
  have htuple := ComputableInPolyTime.prod hm
    (ComputableInPolyTime.prod hnumBound (ComputableInPolyTime.prod hnumBound hfullBody))
  exact htuple.of_enc_eq fun _ => rfl

end Papers.arxiv_2311_04031
