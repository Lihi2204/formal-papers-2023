module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Fox, Isaac Goldbring, Bradd Hart,
   "Locally universal C*-algebras with computable presentations", arXiv:2303.02301,
   https://arxiv.org/abs/2303.02301, DOI: https://doi.org/10.1016/j.jfa.2024.110652. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2303_02301.WeakStabilityBase

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lemma 3: Invariance of Computable Weak Stability under Computable Isomorphism

This module proves Lemma 3 (`\\label{robust}`, `main.tex:303–336`) of Fox, Goldbring, and Hart
(`arXiv:2303.02301`): computable weak stability of finitely c.e. presentations is preserved under
computable `⋆`-isomorphism.
-/

public section

namespace Papers.arxiv_2303_02301

open Filter Topology PaperLib PaperLib.CStarAlgebra

section LemmaRobust

/-- Uniform computability of bounded step-evaluation
`(Nat.Partrec.Code.evaln t c (primEncode a)).isSome` on a clean `ℕ × α` product domain. -/
theorem computable_evaln_isSome {α : Type*} [Primcodable α] (c : Nat.Partrec.Code) :
    _root_.Computable₂ (fun (t : ℕ) (a : α) ↦
      (Nat.Partrec.Code.evaln t c (primEncode a)).isSome) :=
  _root_.Computable.to₂ <|
    Primrec.option_isSome.to_comp.comp
      (Nat.Partrec.Code.primrec_evaln.to_comp.comp
        (_root_.Computable.pair
          (_root_.Computable.pair _root_.Computable.fst (_root_.Computable.const c))
          (computable_primEncode.comp _root_.Computable.snd)))

/-- Approximate universal `CEPresentation` `W_m` (`m : ℕ`) of `Q : FiniteCEPresentation l m₂` with
relations `‖q_i(w)‖ ≤ 2 ^ (-m)` and bounds `‖w_k‖ ≤ D_k + 2 ^ (-m)` (`main.tex:316`). -/
def approxCEPresentation {l m₂ : ℕ} (Q : FiniteCEPresentation l m₂) (m : ℕ) :
    CEPresentation where
  genBound k :=
    if h : k < l then (Q.bounds ⟨k, h⟩).add (DyadicRat.twoPowNeg m) else ⟨0, 0⟩
  computable_genBound := by
    let table : List (ℕ × DyadicRat) :=
      (List.finRange l).map fun k ↦ (k.val, (Q.bounds k).add (DyadicRat.twoPowNeg m))
    have hprim : Primrec fun k : ℕ ↦ (table.lookup k).getD ⟨0, 0⟩ :=
      Primrec.option_getD.comp (Primrec.listLookup.comp Primrec.id (Primrec.const table))
        (Primrec.const (⟨0, 0⟩ : DyadicRat))
    refine hprim.to_comp.of_eq fun k ↦ ?_
    by_cases hk : k < l
    · rw [dite_eq_left hk]
      have hmem : (⟨k, hk⟩ : Fin l) ∈ List.finRange l := List.mem_finRange _
      suffices ∀ L : List (Fin l), (⟨k, hk⟩ : Fin l) ∈ L →
          (L.map fun j ↦ (j.val, (Q.bounds j).add (DyadicRat.twoPowNeg m))).lookup k =
            some ((Q.bounds ⟨k, hk⟩).add (DyadicRat.twoPowNeg m)) by
        rw [this _ hmem]; rfl
      intro L hL
      induction L with
      | nil => simp at hL
      | cons hd tl ih =>
        simp only [List.map_cons, List.lookup_cons]
        by_cases heq : k = hd.val
        · have hfin : hd = ⟨k, hk⟩ := Fin.ext heq.symm; subst hfin; simp
        · rw [beq_false_of_ne heq]
          rcases List.mem_cons.mp hL with hhd | htl
          · exact absurd (congrArg Fin.val hhd) heq
          · exact ih htl
    · rw [dite_eq_right hk]
      suffices ∀ L : List (Fin l),
          (L.map fun j ↦ (j.val, (Q.bounds j).add (DyadicRat.twoPowNeg m))).lookup k = none by
        rw [this]; rfl
      intro L
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, List.lookup_cons]
        rw [beq_false_of_ne (by have := hd.isLt; omega)]; exact ih
  relEnum i :=
    if h : i < m₂ then
      some ⟨(Q.rels ⟨i, h⟩).mapVars Fin.val, DyadicRat.twoPowNeg m⟩
    else
      none
  computable_relEnum := by
    let table : List (ℕ × RatCStarRelation ℕ) :=
      (List.finRange m₂).map fun i ↦
        (i.val, ⟨(Q.rels i).mapVars Fin.val, DyadicRat.twoPowNeg m⟩)
    have hprim : Primrec fun i : ℕ ↦ table.lookup i :=
      Primrec.listLookup.comp Primrec.id (Primrec.const table)
    refine hprim.to_comp.of_eq fun i ↦ ?_
    by_cases hi : i < m₂
    · rw [dite_eq_left hi]
      have hmem : (⟨i, hi⟩ : Fin m₂) ∈ List.finRange m₂ := List.mem_finRange _
      suffices ∀ L : List (Fin m₂), (⟨i, hi⟩ : Fin m₂) ∈ L →
          (L.map fun j ↦ (j.val, (⟨(Q.rels j).mapVars Fin.val,
            DyadicRat.twoPowNeg m⟩ : RatCStarRelation ℕ))).lookup i =
            some ⟨(Q.rels ⟨i, hi⟩).mapVars Fin.val, DyadicRat.twoPowNeg m⟩ from
        this _ hmem
      intro L hL
      induction L with
      | nil => simp at hL
      | cons hd tl ih =>
        simp only [List.map_cons, List.lookup_cons]
        by_cases heq : i = hd.val
        · have hfin : hd = ⟨i, hi⟩ := Fin.ext heq.symm; subst hfin; simp
        · rw [beq_false_of_ne heq]
          rcases List.mem_cons.mp hL with hhd | htl
          · exact absurd (congrArg Fin.val hhd) heq
          · exact ih htl
    · rw [dite_eq_right hi]
      suffices ∀ L : List (Fin m₂),
          (L.map fun j ↦ (j.val, (⟨(Q.rels j).mapVars Fin.val,
            DyadicRat.twoPowNeg m⟩ : RatCStarRelation ℕ))).lookup i = none from this _
      intro L
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, List.lookup_cons]
        rw [beq_false_of_ne (by have := hd.isLt; omega)]; exact ih

private lemma computable_approxCEPresentation_genBound {l m₂ : ℕ} (Q : FiniteCEPresentation l m₂) :
    _root_.Computable₂ fun (m k : ℕ) ↦ (approxCEPresentation Q m).genBound k := by
  let baseTable : List (ℕ × DyadicRat) := (List.finRange l).map fun k ↦ (k.val, Q.bounds k)
  have hlookup : Primrec fun p : ℕ × ℕ ↦ baseTable.lookup p.2 :=
    Primrec.listLookup.comp Primrec.snd (Primrec.const baseTable)
  have hsome : Primrec₂ fun (p : ℕ × ℕ) (b : DyadicRat) ↦
      b.add (DyadicRat.twoPowNeg p.1) :=
    DyadicRat.primrec_add.comp Primrec.snd
      (DyadicRat.primrec_twoPowNeg.comp (Primrec.fst.comp Primrec.fst))
  have hmain : _root_.Computable (fun p : ℕ × ℕ ↦ (approxCEPresentation Q p.1).genBound p.2) := by
    refine (Primrec.option_casesOn hlookup
      (Primrec.const (⟨0, 0⟩ : DyadicRat)) hsome).to_comp.of_eq
      fun ⟨m, k⟩ ↦ ?_
    dsimp [approxCEPresentation]
    by_cases hk : k < l
    · rw [dite_eq_left hk]
      have hmem : (⟨k, hk⟩ : Fin l) ∈ List.finRange l := List.mem_finRange _
      suffices ∀ L : List (Fin l), (⟨k, hk⟩ : Fin l) ∈ L →
          (L.map fun j ↦ (j.val, Q.bounds j)).lookup k = some (Q.bounds ⟨k, hk⟩) by
        dsimp [baseTable]; rw [this _ hmem]
      intro L hL
      induction L with
      | nil => simp at hL
      | cons hd tl ih =>
        simp only [List.map_cons, List.lookup_cons]
        by_cases heq : k = hd.val
        · have hfin : hd = ⟨k, hk⟩ := Fin.ext heq.symm; subst hfin; simp
        · rw [beq_false_of_ne heq]
          rcases List.mem_cons.mp hL with hhd | htl
          · exact absurd (congrArg Fin.val hhd) heq
          · exact ih htl
    · rw [dite_eq_right hk]
      suffices ∀ L : List (Fin l), (L.map fun j ↦ (j.val, Q.bounds j)).lookup k = none by
        dsimp [baseTable]; rw [this]
      intro L
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, List.lookup_cons]
        rw [beq_false_of_ne (by have := hd.isLt; omega)]; exact ih
  exact _root_.Computable.to₂ hmain

private lemma computable_approxCEPresentation_relEnum {l m₂ : ℕ} (Q : FiniteCEPresentation l m₂) :
    _root_.Computable₂ fun (m i : ℕ) ↦ (approxCEPresentation Q m).relEnum i := by
  let polyTable : List (ℕ × RatStarPoly ℕ) :=
    (List.finRange m₂).map fun i ↦ (i.val, (Q.rels i).mapVars Fin.val)
  have hlookup : Primrec fun p : ℕ × ℕ ↦ polyTable.lookup p.2 :=
    Primrec.listLookup.comp Primrec.snd (Primrec.const polyTable)
  have hmkRel : Primrec₂ fun (q : RatStarPoly ℕ) (d : DyadicRat) ↦
      (⟨q, d⟩ : RatCStarRelation ℕ) := by
    have h1 : Primrec (RatCStarRelation.equivProd ℕ ∘ (RatCStarRelation.equivProd ℕ).symm) :=
      Primrec.id.of_eq fun p ↦ ((RatCStarRelation.equivProd ℕ).apply_symm_apply p).symm
    have hsymm : Primrec (RatCStarRelation.equivProd ℕ).symm :=
      (Primrec.of_equiv_iff (e := RatCStarRelation.equivProd ℕ)).mp h1
    have hmk : Primrec fun p : RatStarPoly ℕ × DyadicRat ↦
        (⟨p.1, p.2⟩ : RatCStarRelation ℕ) :=
      hsymm.of_eq fun ⟨_, _⟩ ↦ by simp
    exact Primrec.to₂ hmk
  have hsome : Primrec₂ fun (p : ℕ × ℕ) (q : RatStarPoly ℕ) ↦
      some (⟨q, DyadicRat.twoPowNeg p.1⟩ : RatCStarRelation ℕ) :=
    Primrec.to₂ <|
      Primrec.option_some.comp
        (hmkRel.comp Primrec.snd (DyadicRat.primrec_twoPowNeg.comp (Primrec.fst.comp Primrec.fst)))
  have hmain : _root_.Computable (fun p : ℕ × ℕ ↦ (approxCEPresentation Q p.1).relEnum p.2) := by
    refine (Primrec.option_casesOn hlookup (Primrec.const none) hsome).to_comp.of_eq
      fun ⟨m, i⟩ ↦ ?_
    dsimp [approxCEPresentation]
    by_cases hi : i < m₂
    · rw [dite_eq_left hi]
      have hmem : (⟨i, hi⟩ : Fin m₂) ∈ List.finRange m₂ := List.mem_finRange _
      suffices ∀ L : List (Fin m₂), (⟨i, hi⟩ : Fin m₂) ∈ L →
          (L.map fun u ↦ (u.val, (Q.rels u).mapVars Fin.val)).lookup i =
            some ((Q.rels ⟨i, hi⟩).mapVars Fin.val) by
        dsimp [polyTable]; rw [this _ hmem]
      intro L hL
      induction L with
      | nil => simp at hL
      | cons hd tl ih =>
        simp only [List.map_cons, List.lookup_cons]
        by_cases heq : i = hd.val
        · have hfin : hd = ⟨i, hi⟩ := Fin.ext heq.symm; subst hfin; simp
        · rw [beq_false_of_ne heq]
          rcases List.mem_cons.mp hL with hhd | htl
          · exact absurd (congrArg Fin.val hhd) heq
          · exact ih htl
    · rw [dite_eq_right hi]
      suffices ∀ L : List (Fin m₂),
          (L.map fun u ↦ (u.val, (Q.rels u).mapVars Fin.val)).lookup i = none by
        dsimp [polyTable]; rw [this]
      intro L
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, List.lookup_cons]
        rw [beq_false_of_ne (by have := hd.isLt; omega)]; exact ih
  exact _root_.Computable.to₂ hmain

private def robustNormGoals {j m₁ : ℕ} (P : FiniteCEPresentation j m₁) (l : ℕ)
    (tPoly : ℕ → ℕ → RatStarPoly ℕ) (sOf : ℕ → ℕ)
    (n : ℕ) (rList : List (RatStarPoly ℕ)) : List (RatStarPoly ℕ × RatCode) :=
  let rClean : List (RatStarPoly ℕ) := (List.range j).map fun idx ↦
    truncateVars l (rList.getD idx [])
  let twoNegS : RatCode := ⟨(DyadicRat.twoPowNeg (sOf n)).toRat⟩
  let twoNegN2 : RatCode := ⟨(DyadicRat.twoPowNeg (n + 2)).toRat⟩
  let g₁ : List (RatStarPoly ℕ × RatCode) :=
    (List.finRange m₁).map fun i ↦
      (substList rClean ((P.rels i).mapVars Fin.val), twoNegS)
  let g₂ : List (RatStarPoly ℕ × RatCode) :=
    (List.finRange j).map fun idx ↦
      (rClean.getD idx.val [], ⟨(P.bounds idx).toRat + twoNegS.val⟩)
  let g₃ : List (RatStarPoly ℕ × RatCode) :=
    (List.range l).map fun k ↦
      (RatStarPoly.sub (substList rClean (tPoly n k)) (RatStarPoly.var k), twoNegN2)
  g₁ ++ g₂ ++ g₃

private lemma computable_robustNormGoals {j m₁ : ℕ} (P : FiniteCEPresentation j m₁) (l : ℕ)
    {tPoly : ℕ → ℕ → RatStarPoly ℕ} (hcomp_tPoly : _root_.Computable₂ tPoly)
    {sOf : ℕ → ℕ} (hcomp_sOf : _root_.Computable sOf) :
    _root_.Computable₂ (robustNormGoals P l tPoly sOf) := by
  let X := ℕ × List (RatStarPoly ℕ)
  have hrClean : _root_.Computable (fun x : X ↦
      (List.range j).map fun idx ↦ truncateVars l (x.2.getD idx [])) := by
    have hstepC : _root_.Computable (fun x : X × (ℕ × List (RatStarPoly ℕ)) ↦
        truncateVars l (x.1.2.getD x.2.1 []) :: x.2.2) :=
      _root_.Computable.list_cons.comp
        ((primrec_truncateVars l).to_comp.comp
          ((Primrec.list_getD []).to_comp.comp
            (_root_.Computable.snd.comp _root_.Computable.fst)
            (_root_.Computable.fst.comp _root_.Computable.snd)))
        (_root_.Computable.snd.comp _root_.Computable.snd)
    refine (computable_list_foldr (_root_.Computable.const (List.range j))
      (_root_.Computable.const ([] : List (RatStarPoly ℕ)))
      (_root_.Computable.to₂ hstepC)).of_eq fun ⟨_, L⟩ ↦ ?_
    dsimp only
    generalize List.range j = R
    induction R with
    | nil => rfl
    | cons hd tl ih => rw [List.foldr_cons, List.map_cons, ih]
  have htwoS : _root_.Computable (fun x : X ↦
      (⟨(DyadicRat.twoPowNeg (sOf x.1)).toRat⟩ : RatCode)) :=
    RatCode.computable_ofDyadic.comp
      (DyadicRat.primrec_twoPowNeg.to_comp.comp (hcomp_sOf.comp _root_.Computable.fst))
  have htwoN2 : _root_.Computable (fun x : X ↦
      (⟨(DyadicRat.twoPowNeg (x.1 + 2)).toRat⟩ : RatCode)) :=
    RatCode.computable_ofDyadic.comp
      ((DyadicRat.primrec_twoPowNeg.comp
        (Primrec.succ.comp (Primrec.succ.comp Primrec.fst))).to_comp)
  let relPolys : List (RatStarPoly ℕ) := (List.finRange m₁).map fun i ↦ (P.rels i).mapVars Fin.val
  have hg₁ : _root_.Computable (fun x : X ↦
      (List.finRange m₁).map fun i ↦
        (substList ((List.range j).map fun idx ↦ truncateVars l (x.2.getD idx []))
          ((P.rels i).mapVars Fin.val),
         (⟨(DyadicRat.twoPowNeg (sOf x.1)).toRat⟩ : RatCode))) := by
    refine (computable_list_foldr (_root_.Computable.const relPolys)
      (_root_.Computable.const ([] : List (RatStarPoly ℕ × RatCode))) (_root_.Computable.to₂ <|
        _root_.Computable.list_cons.comp
          (_root_.Computable.pair
            (computable_substList.comp (hrClean.comp _root_.Computable.fst)
              (_root_.Computable.fst.comp _root_.Computable.snd))
            (htwoS.comp _root_.Computable.fst))
          (_root_.Computable.snd.comp _root_.Computable.snd))).of_eq fun x ↦ ?_
    dsimp only [relPolys]
    generalize List.finRange m₁ = I
    induction I with
    | nil => rfl
    | cons hd tl ih => rw [List.map_cons, List.foldr_cons, List.map_cons, ih]
  let bdList : List (ℕ × DyadicRat) := (List.finRange j).map fun idx ↦ (idx.val, P.bounds idx)
  have hg₂ : _root_.Computable (fun x : X ↦
      (List.finRange j).map fun idx ↦
        (((List.range j).map fun u ↦ truncateVars l (x.2.getD u [])).getD idx.val [],
         (⟨(P.bounds idx).toRat + (DyadicRat.twoPowNeg (sOf x.1)).toRat⟩ : RatCode))) := by
    refine (computable_list_foldr (_root_.Computable.const bdList)
      (_root_.Computable.const ([] : List (RatStarPoly ℕ × RatCode))) (_root_.Computable.to₂ <|
        _root_.Computable.list_cons.comp
          (_root_.Computable.pair
            ((Primrec.list_getD []).to_comp.comp (hrClean.comp _root_.Computable.fst)
              (_root_.Computable.fst.comp (_root_.Computable.fst.comp _root_.Computable.snd)))
            (RatCode.computable_add.comp
              (RatCode.computable_ofDyadic.comp
                (_root_.Computable.snd.comp (_root_.Computable.fst.comp _root_.Computable.snd)))
              (htwoS.comp _root_.Computable.fst)))
          (_root_.Computable.snd.comp _root_.Computable.snd))).of_eq fun x ↦ ?_
    dsimp only [bdList]
    generalize List.finRange j = I
    induction I with
    | nil => rfl
    | cons hd tl ih => rw [List.map_cons, List.foldr_cons, List.map_cons, ih]
  have hg₃ : _root_.Computable (fun x : X ↦
      (List.range l).map fun k ↦
        (RatStarPoly.sub
          (substList ((List.range j).map fun u ↦ truncateVars l (x.2.getD u []))
            (tPoly x.1 k))
          (RatStarPoly.var k),
         (⟨(DyadicRat.twoPowNeg (x.1 + 2)).toRat⟩ : RatCode))) := by
    refine (computable_list_foldr (_root_.Computable.const (List.range l))
      (_root_.Computable.const ([] : List (RatStarPoly ℕ × RatCode))) (_root_.Computable.to₂ <|
        _root_.Computable.list_cons.comp
          (_root_.Computable.pair
            (RatStarPoly.computable_sub.comp
              (computable_substList.comp (hrClean.comp _root_.Computable.fst)
                (hcomp_tPoly.comp (_root_.Computable.fst.comp _root_.Computable.fst)
                  (_root_.Computable.fst.comp _root_.Computable.snd)))
              (RatStarPoly.primrec_var.to_comp.comp
                (_root_.Computable.fst.comp _root_.Computable.snd)))
            (htwoN2.comp _root_.Computable.fst))
          (_root_.Computable.snd.comp _root_.Computable.snd))).of_eq fun x ↦ ?_
    dsimp only
    generalize List.range l = K
    induction K with
    | nil => rfl
    | cons hd tl ih => rw [List.foldr_cons, List.map_cons, ih]
  exact _root_.Computable.to₂ <|
    _root_.Computable.list_append.comp
      (_root_.Computable.list_append.comp hg₁ hg₂) hg₃

private def robustCheckCand {j m₁ : ℕ} (P : FiniteCEPresentation j m₁) (l : ℕ)
    (tPoly : ℕ → ℕ → RatStarPoly ℕ) (sOf : ℕ → ℕ) (c_fox : Nat.Partrec.Code)
    (n : ℕ) (w : ℕ × ℕ × List (RatStarPoly ℕ)) : Bool :=
  (robustNormGoals P l tPoly sOf n w.2.2).all fun qr ↦
    (Nat.Partrec.Code.evaln w.1 c_fox (primEncode (w.2.1, qr))).isSome

private lemma computable_robustCheckCand {j m₁ : ℕ} (P : FiniteCEPresentation j m₁) (l : ℕ)
    {tPoly : ℕ → ℕ → RatStarPoly ℕ} (hcomp_tPoly : _root_.Computable₂ tPoly)
    {sOf : ℕ → ℕ} (hcomp_sOf : _root_.Computable sOf) (c_fox : Nat.Partrec.Code) :
    _root_.Computable₂ (robustCheckCand P l tPoly sOf c_fox) := by
  let Y := ℕ × (ℕ × ℕ × List (RatStarPoly ℕ))
  have hgoals : _root_.Computable (fun y : Y ↦ robustNormGoals P l tPoly sOf y.1 y.2.2.2) :=
    (computable_robustNormGoals P l hcomp_tPoly hcomp_sOf).comp _root_.Computable.fst
      (_root_.Computable.snd.comp (_root_.Computable.snd.comp _root_.Computable.snd))
  let Z := Y × ((RatStarPoly ℕ × RatCode) × Bool)
  have hstepZ : _root_.Computable (fun z : Z ↦
      (Nat.Partrec.Code.evaln z.1.2.1 c_fox
        (primEncode (z.1.2.2.1, z.2.1))).isSome && z.2.2) := by
    have hev : _root_.Computable (fun z : Z ↦
        (Nat.Partrec.Code.evaln z.1.2.1 c_fox
          (primEncode (z.1.2.2.1, z.2.1))).isSome) :=
      (computable_evaln_isSome c_fox).comp
        (_root_.Computable.fst.comp (_root_.Computable.snd.comp _root_.Computable.fst))
        (_root_.Computable.pair
          (_root_.Computable.fst.comp
            (_root_.Computable.snd.comp (_root_.Computable.snd.comp _root_.Computable.fst)))
          (_root_.Computable.fst.comp _root_.Computable.snd))
    exact Primrec.and.to_comp.comp hev (_root_.Computable.snd.comp _root_.Computable.snd)
  have hmain : _root_.Computable (fun y : Y ↦ robustCheckCand P l tPoly sOf c_fox y.1 y.2) := by
    refine (computable_list_foldr hgoals (_root_.Computable.const true)
      (_root_.Computable.to₂ hstepZ)).of_eq fun ⟨n, t_step, m, rList⟩ ↦ ?_
    dsimp only [robustCheckCand]
    generalize robustNormGoals P l tPoly sOf n rList = G
    induction G with
    | nil => rfl
    | cons hd tl ih => rw [List.foldr_cons, List.all_cons, ih]
  exact _root_.Computable.to₂ hmain

/-- **Lemma 3** (`\label{robust}`, `main.tex:303–336`): Computable weak stability of finitely c.e.
presentations is preserved under computable `⋆`-isomorphism. -/
theorem isComputablyWeaklyStable_of_computableIso {j m₁ l m₂ : ℕ}
    (P : FiniteCEPresentation j m₁) (Q : FiniteCEPresentation l m₂)
    (ψ : Q.Algebra ≃⋆ₐ[ℂ] P.Algebra)
    (hψ : IsComputableIso Q.toPresentation P.toPresentation ψ)
    (hP : IsComputablyWeaklyStable P) :
    IsComputablyWeaklyStable Q := by
  obtain ⟨approxΨ, hcompΨ, hspecΨ⟩ := hψ
  obtain ⟨modP, hcompModP, hspecModP⟩ := hP
  let MP : ℕ := maxBoundNat P
  -- Step 1: For `n : ℕ` and `k < l`, `tPoly n k : RatStarPoly ℕ` (truncated to `< j`) approximates
  -- `ψ (Q.gen k)` within `< 2 ^ (-(n + 2))`.
  let tPoly (n k : ℕ) : RatStarPoly ℕ :=
    truncateVars j (approxΨ (RatStarPoly.var k) (n + 2))
  have hcomp_tPoly : _root_.Computable₂ tPoly :=
    _root_.Computable.to₂ <|
      (primrec_truncateVars j).to_comp.comp
        (hcompΨ.comp (RatStarPoly.primrec_var.to_comp.comp _root_.Computable.snd)
          ((Primrec.succ.comp (Primrec.succ.comp Primrec.fst)).to_comp))
  have htPoly_approx : ∀ (n : ℕ) (k : Fin l),
      ‖ψ (Q.gen k) - (tPoly n k.val).eval P.natGen‖ < (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
    intro n k
    have h1 := hspecΨ (RatStarPoly.var k.val) (n + 2)
    have hvar_eval : (RatStarPoly.var k.val).eval Q.toPresentation.gen = Q.gen k := by
      rw [Q.toPresentation_gen, RatStarPoly.eval_var, Q.natGen_val]
    rw [hvar_eval] at h1
    have htrunc : (tPoly n k.val).eval P.natGen =
        (approxΨ (RatStarPoly.var k.val) (n + 2)).eval P.toPresentation.gen := by
      rw [P.toPresentation_gen, natGen_eq_extendFin P]
      exact eval_truncateVars_extendFin P.gen _
    rwa [htrunc]
  -- Step 2: Compute joint Lipschitz exponent `d(n)` across all `k < l` for target `n + 2`,
  -- and set `s(n) = modP (d(n))`.
  let dOf (n : ℕ) : ℕ :=
    (List.range l).foldr (fun k acc ↦ max (lipExponent MP (tPoly n k) (n + 2)) acc) (n + 2)
  have hcomp_dOf : _root_.Computable dOf := by
    have hlip : _root_.Computable fun x : ℕ × (ℕ × ℕ) ↦
        lipExponent MP (tPoly x.1 x.2.1) (x.1 + 2) :=
      computable_lipExponent.comp
        (_root_.Computable.pair
          (_root_.Computable.pair (_root_.Computable.const MP)
            (hcomp_tPoly.comp _root_.Computable.fst
              (_root_.Computable.fst.comp _root_.Computable.snd)))
          ((Primrec.succ.comp (Primrec.succ.comp Primrec.fst)).to_comp))
    have hstepD : _root_.Computable fun x : ℕ × (ℕ × ℕ) ↦
        max (lipExponent MP (tPoly x.1 x.2.1) (x.1 + 2)) x.2.2 :=
      Primrec.nat_max.to_comp.comp hlip (_root_.Computable.snd.comp _root_.Computable.snd)
    exact computable_list_foldr (_root_.Computable.const (List.range l))
      (Primrec.succ.comp Primrec.succ).to_comp (_root_.Computable.to₂ hstepD)
  have hlip_le_dOf : ∀ (n : ℕ) (k : Fin l),
      lipExponent MP (tPoly n k.val) (n + 2) ≤ dOf n := by
    intro n k
    have hmem : k.val ∈ List.range l := List.mem_range.mpr k.isLt
    dsimp [dOf]
    generalize List.range l = L at hmem
    induction L with
    | nil => simp at hmem
    | cons hd tl ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact le_max_left _ _
      · exact (ih htl).trans (le_max_right _ _)
  let sOf (n : ℕ) : ℕ := modP (dOf n)
  have hcomp_sOf : _root_.Computable sOf := hcompModP.comp hcomp_dOf
  -- Step 3: Uniform Fox upper-c.e. code on `W_m = approxCEPresentation Q m`:
  have hfox : REPred (fun mqr : ℕ × RatStarPoly ℕ × RatCode ↦
      ‖mqr.2.1.eval (approxCEPresentation Q mqr.1).gen‖ < (mqr.2.2.val : ℝ)) :=
    rePred_norm_lt_of_cePresentation_family (approxCEPresentation Q)
      (computable_approxCEPresentation_genBound Q)
      (computable_approxCEPresentation_relEnum Q)
  obtain ⟨c_fox, hc_fox⟩ := rePred_iff_exists_code.mp hfox
  let normGoals := robustNormGoals P l tPoly sOf
  let checkCand := robustCheckCand P l tPoly sOf c_fox
  have hcomp_check : _root_.Computable₂ checkCand :=
    computable_robustCheckCand P l hcomp_tPoly hcomp_sOf c_fox
  -- Step 4: Prove every `n : ℕ` admits a valid witness `w` using ultraproduct `∏_𝒰 W_m`:
  have hex_cand : ∀ n : ℕ, ∃ w : ℕ × ℕ × List (RatStarPoly ℕ), checkCand n w = true := by
    intro n
    obtain ⟨𝒰, h𝒰⟩ := exists_nonprincipalUltrafilter
    let U := Ultraproduct 𝒰 (fun m : ℕ ↦ (approxCEPresentation Q m).Algebra)
    let wFam (k : Fin l) : BoundedFamily (fun m : ℕ ↦ (approxCEPresentation Q m).Algebra) :=
      BoundedFamily.ofBounded (fun m ↦ (approxCEPresentation Q m).gen k.val)
        ((Q.bounds k).toReal + 1) fun m ↦ by
          have hnorm := (approxCEPresentation Q m).norm_gen_le k.val
          have hgb_eq : ((approxCEPresentation Q m).genBound k.val).toReal =
              (Q.bounds k).toReal + (2 : ℝ) ^ (-(m : ℤ)) := by
            simp [approxCEPresentation, k.isLt]
          have h2m_le1 : (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 :=
            zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
          linarith
    let wU (k : Fin l) : U := Ultraproduct.mk 𝒰 (wFam k)
    have htwo_tendsto : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) (𝒰 : Filter ℕ) (𝓝 0) := by
      have ht_top : Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have heq_fn : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) = (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) := by
        ext m; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [heq_fn, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp ht_top) ε hε
      filter_upwards [eventually_ge_of_isNonprincipalUltrafilter h𝒰 M] with m hm
      exact hM m hm
    have hwU_bounds : ∀ k : Fin l, ‖wU k‖ ≤ (Q.bounds k).toReal := by
      intro k
      have hrhs : Tendsto (fun m : ℕ ↦ (Q.bounds k).toReal + (2 : ℝ) ^ (-(m : ℤ)))
          (𝒰 : Filter ℕ) (𝓝 ((Q.bounds k).toReal + 0)) :=
        tendsto_const_nhds.add htwo_tendsto
      rw [add_zero] at hrhs
      refine le_of_tendsto_of_tendsto (Ultraproduct.tendsto_norm (wFam k)) hrhs
        (Filter.Eventually.of_forall fun m ↦ ?_)
      have h1 := (approxCEPresentation Q m).norm_gen_le k.val
      have hgb : ((approxCEPresentation Q m).genBound k.val).toReal =
          (Q.bounds k).toReal + (2 : ℝ) ^ (-(m : ℤ)) := by
        simp [approxCEPresentation, k.isLt]
      simp only [wFam, BoundedFamily.ofBounded_apply]
      rwa [hgb] at h1
    have hwU_rels : ∀ i : Fin m₂, (Q.rels i).eval wU = 0 := by
      intro i
      apply norm_le_zero_iff.mp
      refine le_of_tendsto_of_tendsto
        (Ultraproduct.tendsto_norm_starPolynomial_lift wFam (Q.rels i).toStarPolynomial)
        htwo_tendsto (Filter.Eventually.of_forall fun m ↦ ?_)
      have hrep := UniversalCStarAlgebra.isRepresentation_ι
        (approxCEPresentation Q m).relations (approxCEPresentation Q m).hasGeneratorBounds
      let rr : RatCStarRelation ℕ := ⟨(Q.rels i).mapVars Fin.val, DyadicRat.twoPowNeg m⟩
      have h1 := hrep rr.toCStarRelation
        (Or.inr ⟨i.val, rr, by simp [approxCEPresentation, i.isLt, rr], rfl⟩)
      simp only [RatCStarRelation.toCStarRelation_poly, RatCStarRelation.toCStarRelation_bound,
        rr, DyadicRat.twoPowNeg_toReal] at h1
      have h1' : ‖TauCeti.StarPolynomial.lift (approxCEPresentation Q m).gen
          ((Q.rels i).mapVars Fin.val).toStarPolynomial‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := h1
      have heval : TauCeti.StarPolynomial.lift (approxCEPresentation Q m).gen
          ((Q.rels i).mapVars Fin.val).toStarPolynomial =
          TauCeti.StarPolynomial.lift (fun k ↦ wFam k m) (Q.rels i).toStarPolynomial := by
        simpa [wFam, RatStarPoly.eval_eq_lift_toStarPolynomial, Function.comp_def] using
          RatStarPoly.eval_mapVars Fin.val (approxCEPresentation Q m).gen (Q.rels i)
      rwa [heval] at h1'
    let ΘQ : Q.Algebra →⋆ₐ[ℂ] U := Q.lift wU hwU_bounds hwU_rels
    have hΘQ_gen : ∀ k : Fin l, ΘQ (Q.gen k) = wU k :=
      fun k ↦ Q.lift_gen wU hwU_bounds hwU_rels k
    let ΘP : P.Algebra →⋆ₐ[ℂ] U := ΘQ.comp ψ.symm.toStarAlgHom
    -- Approximate each `ψ.symm (P.gen idx) ∈ Q.Algebra` arbitrarily closely by `r_idx(Q.gen)`:
    let gap_t : ℝ :=
      (List.finRange l).foldr
        (fun k acc ↦
          min ((2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) - ‖ψ (Q.gen k) - (tPoly n k.val).eval P.natGen‖)
            acc) 1
    have hgap_t_pos : 0 < gap_t := by
      dsimp [gap_t]
      generalize List.finRange l = KL
      induction KL with
      | nil => exact zero_lt_one
      | cons k tl ih =>
        exact lt_min (sub_pos.mpr (htPoly_approx n k)) ih
    have hgap_t_le : ∀ k : Fin l,
        gap_t ≤ (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) -
          ‖ψ (Q.gen k) - (tPoly n k.val).eval P.natGen‖ := by
      intro k
      have hmem : k ∈ List.finRange l := List.mem_finRange k
      dsimp [gap_t]
      generalize List.finRange l = KL at hmem
      induction KL with
      | nil => simp at hmem
      | cons hd tl ih =>
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih htl)
    let lipMax : ℝ :=
      1 + (((List.finRange m₁).map fun i ↦ ((P.rels i).lipschitzConst MP : ℝ)).sum +
           ((List.range l).map fun k ↦ ((tPoly n k).lipschitzConst MP : ℝ)).sum)
    have hlipMax_pos : 0 < lipMax := by
      have h1 : 0 ≤ ((List.finRange m₁).map fun i ↦ ((P.rels i).lipschitzConst MP : ℝ)).sum := by
        generalize List.finRange m₁ = I
        induction I with
        | nil => simp
        | cons i tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (by exact_mod_cast (P.rels i).lipschitzConst_nonneg MP) ih
      have h2 : 0 ≤ ((List.range l).map fun k ↦ ((tPoly n k).lipschitzConst MP : ℝ)).sum := by
        generalize List.range l = K
        induction K with
        | nil => simp
        | cons k tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (by exact_mod_cast (tPoly n k).lipschitzConst_nonneg MP) ih
      dsimp [lipMax]; linarith
    let δ_q : ℝ := min 1 (min ((2 : ℝ) ^ (-(sOf n : ℤ)) / (2 * lipMax)) (gap_t / (2 * lipMax)))
    have hδq_pos : 0 < δ_q := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    have hex_r : ∀ idx : Fin j, ∃ r : RatStarPoly ℕ,
        r = truncateVars l r ∧ ‖ψ.symm (P.gen idx) - r.eval Q.natGen‖ < δ_q := by
      intro idx
      obtain ⟨_, ⟨r₀, rfl⟩, hr₀⟩ := Metric.mem_closure_iff.mp
        (Q.toPresentation.denseRange_eval (ψ.symm (P.gen idx))) δ_q hδq_pos
      rw [dist_eq_norm, Q.toPresentation_gen] at hr₀
      refine ⟨truncateVars l r₀, (truncateVars_idem l r₀).symm, ?_⟩
      rwa [natGen_eq_extendFin Q, eval_truncateVars_extendFin Q.gen r₀, ← natGen_eq_extendFin Q]
    let rList : List (RatStarPoly ℕ) :=
      (List.finRange j).map fun idx ↦ (hex_r idx).choose
    have hrClean_eq : ((List.range j).map fun u ↦ truncateVars l (rList.getD u [])) = rList := by
      apply List.ext_getElem
      · simp [rList]
      · intro u hu1 hu2
        have hlt : u < j := by simpa [rList] using hu2
        have hget : rList.getD u [] = (hex_r ⟨u, hlt⟩).choose := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [rList] using hlt)]
          simp [rList]
        simp only [List.getElem_map, List.getElem_range, hget]
        simp only [rList, List.getElem_map, List.getElem_finRange]
        exact ((hex_r ⟨u, hlt⟩).choose_spec.1).symm
    -- Show every `(qGoal, bGoal) ∈ normGoals n rList` satisfies `‖qGoal(w_m)‖_{W_m} < bGoal`
    -- eventually along `𝒰`:
    have heval_Wm_eq : ∀ (m : ℕ) (p : RatStarPoly ℕ),
        (truncateVars l p).eval (approxCEPresentation Q m).gen =
          (truncateVars l p).eval (extendFin fun k : Fin l ↦ wFam k m) := by
      intro m p
      have hzero_ge : ∀ v : ℕ, ¬ v < l → (approxCEPresentation Q m).gen v = 0 := by
        intro v hv
        have h1 := (approxCEPresentation Q m).norm_gen_le v
        exact norm_le_zero_iff.mp (by simpa [approxCEPresentation, hv] using h1)
      congr 1; funext v
      by_cases hv : v < l
      · simp [hv, wFam]
      · simp [hv, hzero_ge v hv]
    -- Compare `yU idx := (r_idx).eval (extendFin wU)` with `xU idx := ΘP (P.gen idx)` in `U`:
    let xU (idx : Fin j) : U := ΘP (P.gen idx)
    let yU (idx : Fin j) : U := ((hex_r idx).choose).eval (extendFin wU)
    have hxy_U : ∀ idx : Fin j, ‖xU idx - yU idx‖ < δ_q := by
      intro idx
      have hy_eq : yU idx = ΘQ (((hex_r idx).choose).eval Q.natGen) := by
        dsimp [yU]
        rw [RatStarPoly.map_eval ΘQ]
        congr 1; funext v
        by_cases hv : v < l
        · simp [hv, hΘQ_gen]
        · simp [hv]
      dsimp [xU, ΘP]
      rw [hy_eq, ← map_sub]
      exact (NonUnitalStarAlgHom.norm_apply_le ΘQ.toNonUnitalStarAlgHom _).trans_lt
        (hex_r idx).choose_spec.2
    have hxU_bound : ∀ idx : Fin j, ‖xU idx‖ ≤ (P.bounds idx).toReal := fun idx ↦
      (NonUnitalStarAlgHom.norm_apply_le ΘP.toNonUnitalStarAlgHom _).trans (P.norm_gen_le idx)
    have hxU_MP : ∀ idx : Fin j, ‖xU idx‖ ≤ (MP + 1 : ℝ) := fun idx ↦
      (hxU_bound idx).trans ((by linarith : (P.bounds idx).toReal ≤ (P.bounds idx).toReal + 1).trans
        (bounds_add_one_le_maxBoundNat P idx))
    have hyU_MP : ∀ idx : Fin j, ‖yU idx‖ ≤ (MP + 1 : ℝ) := fun idx ↦ by
      have h1 : ‖yU idx - xU idx‖ ≤ 1 := by
        rw [norm_sub_rev]
        exact (hxy_U idx).le.trans (min_le_left _ _)
      have h2 : ‖yU idx‖ ≤ ‖xU idx‖ + 1 := by
        have : yU idx = xU idx + (yU idx - xU idx) := by abel
        conv_lhs => rw [this]
        exact (norm_add_le _ _).trans (by linarith)
      exact (h2.trans (add_le_add (hxU_bound idx) le_rfl)).trans
        (bounds_add_one_le_maxBoundNat P idx)
    have hrList_eval_U : ∀ v : ℕ, (rList.getD v []).eval (extendFin wU) = extendFin yU v := by
      intro v
      by_cases hv : v < j
      · have hget : rList.getD v [] = (hex_r ⟨v, hv⟩).choose := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [rList] using hv)]
          simp [rList]
        rw [hget, extendFin_lt yU hv]
      · have hget : rList.getD v [] = [] := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp [rList]; omega)]
          rfl
        rw [hget, extendFin_not_lt yU hv, RatStarPoly.eval_nil]
    have hgoal_ev : ∀ qr ∈ normGoals n rList, ∀ᶠ m in (𝒰 : Filter ℕ),
        ‖qr.1.eval (approxCEPresentation Q m).gen‖ < (qr.2.val : ℝ) := by
      intro qr hqr
      -- Notice every `qr.1` in `normGoals n rList` has variables `< l`:
      have hqr_vars_lt_l : ∀ qr₀ ∈ normGoals n rList, truncateVars l qr₀.1 = qr₀.1 := by
        have hr_lt : ∀ (v : ℕ) (t : GaussianRat × RatStarMonom ℕ),
            t ∈ rList.getD v [] → ∀ lit ∈ t.2, lit.1 < l := by
          intro v t ht lit hlit
          by_cases hv : v < j
          · have hget : rList.getD v [] = (hex_r ⟨v, hv⟩).choose := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simpa [rList] using hv)]
              simp [rList]
            rw [hget, (hex_r ⟨v, hv⟩).choose_spec.1] at ht
            exact (mem_truncateVars_iff.mp ht).2 lit hlit
          · have hget : rList.getD v [] = [] := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (by simp [rList]; omega)]
              rfl
            rw [hget] at ht; simp at ht
        have hsubst_lt_l : ∀ p : RatStarPoly ℕ,
            truncateVars l (substList rList p) = substList rList p := fun p ↦ by
          apply truncateVars_eq_self_of_forall_lt
          rw [substList_eq_subst]
          exact RatStarPoly.forall_vars_subst (fun u ↦ u < l) _ hr_lt p
        intro qr₀ hqr₀
        dsimp [normGoals, robustNormGoals] at hqr₀
        rw [hrClean_eq] at hqr₀
        rcases List.mem_append.mp hqr₀ with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩
            exact hsubst_lt_l _
          · rcases List.mem_map.mp h2 with ⟨idx, _, rfl⟩
            have hget : rList.getD idx.val [] = (hex_r idx).choose := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simp [rList])]
              simp [rList]
            rw [hget]
            exact ((hex_r idx).choose_spec.1).symm
        · rcases List.mem_map.mp h3 with ⟨k, hk, rfl⟩
          have hk_lt : k < l := List.mem_range.mp hk
          rw [truncateVars_sub, hsubst_lt_l, truncateVars_var_of_lt hk_lt]
      -- Thus `qr.1.eval (approxCEPresentation Q m).gen` converges in norm along `𝒰` to
      -- `‖qr.1.eval (extendFin wU)‖`!
      have ht_U : Tendsto (fun m : ℕ ↦ ‖qr.1.eval (approxCEPresentation Q m).gen‖)
          (𝒰 : Filter ℕ) (𝓝 ‖(toFinPoly l qr.1).eval wU‖) := by
        have hcongr : ∀ m : ℕ, ‖qr.1.eval (approxCEPresentation Q m).gen‖ =
            ‖TauCeti.StarPolynomial.lift (fun k ↦ wFam k m)
              (toFinPoly l qr.1).toStarPolynomial‖ := by
          intro m
          congr 1
          rw [← hqr_vars_lt_l qr hqr, heval_Wm_eq m qr.1, hqr_vars_lt_l qr hqr,
            ← eval_toFinPoly (fun k ↦ wFam k m) qr.1, RatStarPoly.eval_eq_lift_toStarPolynomial]
        simp_rw [hcongr]
        exact Ultraproduct.tendsto_norm_starPolynomial_lift wFam (toFinPoly l qr.1).toStarPolynomial
      rw [eval_toFinPoly wU qr.1] at ht_U
      -- Now verify `‖qr.1.eval (extendFin wU)‖ < (qr.2.val : ℝ)` in `U`:
      suffices hlt_U : ‖qr.1.eval (extendFin wU)‖ < (qr.2.val : ℝ) from
        ht_U.eventually (isOpen_Iio.mem_nhds hlt_U)
      dsimp [normGoals, robustNormGoals] at hqr
      rw [hrClean_eq] at hqr
      rcases List.mem_append.mp hqr with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩
          simp only [eval_substList, hrList_eval_U, RatStarPoly.eval_mapVars]
          have hext_yU : extendFin yU ∘ Fin.val = yU := funext fun idx ↦ by simp
          rw [hext_yU]
          have hx_zero : (P.rels i).eval xU = 0 := by
            dsimp [xU]
            rw [← RatStarPoly.map_eval ΘP, P.eval_rels_gen i, map_zero]
          have hlip := (P.rels i).norm_eval_sub_le_lipschitzConst MP yU xU hyU_MP hxU_MP
            hδq_pos.le (fun idx ↦ by rw [norm_sub_rev]; exact (hxy_U idx).le)
          rw [hx_zero, sub_zero] at hlip
          have hle_lipMax : ((P.rels i).lipschitzConst MP : ℝ) ≤ lipMax := by
            have hmem_i : ((P.rels i).lipschitzConst MP : ℝ) ∈
                (List.finRange m₁).map fun u ↦ ((P.rels u).lipschitzConst MP : ℝ) :=
              List.mem_map_of_mem (List.mem_finRange i)
            have hsum_le : ((P.rels i).lipschitzConst MP : ℝ) ≤
                ((List.finRange m₁).map fun u ↦ ((P.rels u).lipschitzConst MP : ℝ)).sum :=
              List.single_le_sum
                (by
                  intro _ hx; rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
                  exact_mod_cast (P.rels u).lipschitzConst_nonneg MP)
                _ hmem_i
            have h2_nn : 0 ≤ ((List.range l).map
                fun k ↦ ((tPoly n k).lipschitzConst MP : ℝ)).sum := by
              have hall : ∀ x ∈ (List.range l).map
                  (fun k ↦ ((tPoly n k).lipschitzConst MP : ℝ)), 0 ≤ x := by
                intro _ hx; rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
                exact_mod_cast (tPoly n k).lipschitzConst_nonneg MP
              exact List.sum_nonneg hall
            dsimp [lipMax]; linarith
          have hδ_le : δ_q ≤ (2 : ℝ) ^ (-(sOf n : ℤ)) / (2 * lipMax) :=
            (min_le_right _ _).trans (min_le_left _ _)
          have htwo_eq : (((⟨(DyadicRat.twoPowNeg (sOf n)).toRat⟩ : RatCode).val : ℝ)) =
              (2 : ℝ) ^ (-(sOf n : ℤ)) := by simp
          rw [htwo_eq]
          calc
            ‖(P.rels i).eval yU‖ ≤ ((P.rels i).lipschitzConst MP : ℝ) * δ_q := hlip
            _ ≤ lipMax * ((2 : ℝ) ^ (-(sOf n : ℤ)) / (2 * lipMax)) :=
              mul_le_mul hle_lipMax hδ_le hδq_pos.le hlipMax_pos.le
            _ = (2 : ℝ) ^ (-(sOf n : ℤ)) / 2 := by field_simp
            _ < (2 : ℝ) ^ (-(sOf n : ℤ)) := half_lt_self (by positivity)
        · rcases List.mem_map.mp h2 with ⟨idx, _, rfl⟩
          have hget : rList.getD idx.val [] = (hex_r idx).choose := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [rList])]
            simp [rList]
          rw [hget]
          change ‖yU idx‖ < (((P.bounds idx).toRat +
            (DyadicRat.twoPowNeg (sOf n)).toRat : ℚ) : ℝ)
          rw [Rat.cast_add, DyadicRat.coe_toRat, DyadicRat.coe_toRat,
            DyadicRat.twoPowNeg_toReal]
          have h1 : ‖yU idx‖ ≤ ‖xU idx‖ + ‖xU idx - yU idx‖ := by
            have : yU idx = xU idx - (xU idx - yU idx) := by abel
            exact (congrArg norm this).le.trans (norm_sub_le _ _)
          have hδ_lt : δ_q < (2 : ℝ) ^ (-(sOf n : ℤ)) := by
            have hle : δ_q ≤ (2 : ℝ) ^ (-(sOf n : ℤ)) / (2 * lipMax) :=
              (min_le_right _ _).trans (min_le_left _ _)
            have h1_le : (1 : ℝ) ≤ lipMax := by
              have hnn1 : 0 ≤ ((List.finRange m₁).map
                  fun u ↦ ((P.rels u).lipschitzConst MP : ℝ)).sum :=
                List.sum_nonneg (by
                  intro _ hx; rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
                  exact_mod_cast (P.rels u).lipschitzConst_nonneg MP)
              have hnn2 : 0 ≤ ((List.range l).map
                  fun k ↦ ((tPoly n k).lipschitzConst MP : ℝ)).sum :=
                List.sum_nonneg (by
                  intro _ hx; rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
                  exact_mod_cast (tPoly n k).lipschitzConst_nonneg MP)
              dsimp [lipMax]; linarith
            have hdiv_lt : (2 : ℝ) ^ (-(sOf n : ℤ)) / (2 * lipMax) <
                (2 : ℝ) ^ (-(sOf n : ℤ)) :=
              div_lt_self (by positivity) (by linarith)
            exact hle.trans_lt hdiv_lt
          linarith [hxU_bound idx, hxy_U idx]
      · rcases List.mem_map.mp h3 with ⟨k_nat, hk_mem, rfl⟩
        let k : Fin l := ⟨k_nat, List.mem_range.mp hk_mem⟩
        simp only [RatStarPoly.eval_sub, eval_substList, hrList_eval_U, RatStarPoly.eval_var]
        have hk_wU : extendFin wU k_nat = wU k := extendFin_lt wU k.isLt
        rw [hk_wU]
        -- Compare `(tPoly n k_nat).eval (extendFin yU)` with `(tPoly n k_nat).eval (extendFin xU)`:
        have ht_xU : (tPoly n k_nat).eval (extendFin xU) =
            ΘP ((tPoly n k_nat).eval P.natGen) := by
          rw [RatStarPoly.map_eval ΘP]
          congr 1; funext v
          by_cases hv : v < j <;> simp [hv, xU]
        have hwU_ΘP : wU k = ΘP (ψ (Q.gen k)) := by
          change wU k = ΘQ (ψ.symm (ψ (Q.gen k)))
          rw [ψ.symm_apply_apply]; exact (hΘQ_gen k).symm
        have hx_wU_diff : ‖(tPoly n k_nat).eval (extendFin xU) - wU k‖ ≤
            ‖ψ (Q.gen k) - (tPoly n k_nat).eval P.natGen‖ := by
          rw [ht_xU, hwU_ΘP, ← map_sub, norm_sub_rev]
          exact NonUnitalStarAlgHom.norm_apply_le ΘP.toNonUnitalStarAlgHom _
        have hxy_ext_MP : (∀ v, ‖extendFin yU v‖ ≤ (MP + 1 : ℝ)) ∧
            (∀ v, ‖extendFin xU v‖ ≤ (MP + 1 : ℝ)) ∧
            (∀ v, ‖extendFin yU v - extendFin xU v‖ ≤ δ_q) := by
          refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
          · by_cases hv : v < j
            · simpa [hv] using hyU_MP ⟨v, hv⟩
            · rw [extendFin_not_lt _ hv, norm_zero]; positivity
          · by_cases hv : v < j
            · simpa [hv] using hxU_MP ⟨v, hv⟩
            · rw [extendFin_not_lt _ hv, norm_zero]; positivity
          · by_cases hv : v < j
            · rw [extendFin_lt _ hv, extendFin_lt _ hv, norm_sub_rev]
              exact (hxy_U ⟨v, hv⟩).le
            · simp [hv, hδq_pos.le]
        have hlip_t := (tPoly n k_nat).norm_eval_sub_le_lipschitzConst MP
          (extendFin yU) (extendFin xU) hxy_ext_MP.1 hxy_ext_MP.2.1 hδq_pos.le hxy_ext_MP.2.2
        have hle_lipMax : ((tPoly n k_nat).lipschitzConst MP : ℝ) ≤ lipMax := by
          have hmem_k : ((tPoly n k_nat).lipschitzConst MP : ℝ) ∈
              (List.range l).map fun u ↦ ((tPoly n u).lipschitzConst MP : ℝ) :=
            List.mem_map_of_mem hk_mem
          have hsum_le : ((tPoly n k_nat).lipschitzConst MP : ℝ) ≤
              ((List.range l).map fun u ↦ ((tPoly n u).lipschitzConst MP : ℝ)).sum :=
            List.single_le_sum
              (by
                intro _ hx; rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
                exact_mod_cast (tPoly n u).lipschitzConst_nonneg MP)
              _ hmem_k
          have h1_nn : 0 ≤ ((List.finRange m₁).map
              fun u ↦ ((P.rels u).lipschitzConst MP : ℝ)).sum :=
            List.sum_nonneg (by
              intro _ hx; rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
              exact_mod_cast (P.rels u).lipschitzConst_nonneg MP)
          dsimp [lipMax]; linarith
        have hδ_le : δ_q ≤ gap_t / (2 * lipMax) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have htwo_eq : (((⟨(DyadicRat.twoPowNeg (n + 2)).toRat⟩ : RatCode).val : ℝ)) =
            (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
          simp only [DyadicRat.coe_toRat, DyadicRat.twoPowNeg_toReal]
        rw [htwo_eq]
        have hsplit : (tPoly n k_nat).eval (extendFin yU) - wU k =
            ((tPoly n k_nat).eval (extendFin yU) - (tPoly n k_nat).eval (extendFin xU)) +
              ((tPoly n k_nat).eval (extendFin xU) - wU k) := by abel
        rw [hsplit]
        have hprod_lt : ((tPoly n k_nat).lipschitzConst MP : ℝ) * δ_q < gap_t := by
          calc
            ((tPoly n k_nat).lipschitzConst MP : ℝ) * δ_q
                ≤ lipMax * (gap_t / (2 * lipMax)) :=
                  mul_le_mul hle_lipMax hδ_le hδq_pos.le hlipMax_pos.le
            _ = gap_t / 2 := by field_simp
            _ < gap_t := half_lt_self hgap_t_pos
        have hgap_k := hgap_t_le k
        calc
          ‖((tPoly n k_nat).eval (extendFin yU) - (tPoly n k_nat).eval (extendFin xU)) +
              ((tPoly n k_nat).eval (extendFin xU) - wU k)‖
              ≤ ‖(tPoly n k_nat).eval (extendFin yU) - (tPoly n k_nat).eval (extendFin xU)‖ +
                  ‖(tPoly n k_nat).eval (extendFin xU) - wU k‖ := norm_add_le _ _
          _ < gap_t + ‖ψ (Q.gen k) - (tPoly n k.val).eval P.natGen‖ :=
            add_lt_add_of_lt_of_le (hlip_t.trans_lt hprod_lt) hx_wU_diff
          _ ≤ (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by linarith
    -- Pick a single `m₀ : ℕ` where all goals in `normGoals n rList` hold simultaneously:
    have hev_list : ∀ L : List (RatStarPoly ℕ × RatCode),
        (∀ qr ∈ L, ∀ᶠ m in (𝒰 : Filter ℕ),
          ‖qr.1.eval (approxCEPresentation Q m).gen‖ < (qr.2.val : ℝ)) →
        ∀ᶠ m in (𝒰 : Filter ℕ), ∀ qr ∈ L,
          ‖qr.1.eval (approxCEPresentation Q m).gen‖ < (qr.2.val : ℝ) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hL
        filter_upwards [hL hd List.mem_cons_self,
          ih fun x hx ↦ hL x (List.mem_cons_of_mem hd hx)] with m h1 h2
        intro qr hqr
        rcases List.mem_cons.mp hqr with rfl | htl
        · exact h1
        · exact h2 qr htl
    obtain ⟨m₀, hm₀⟩ := (hev_list _ hgoal_ev).exists
    -- Pick a common evaluation horizon `t_step` for `c_fox` on `(m₀, qr)`:
    have hex_step : ∀ L : List (RatStarPoly ℕ × RatCode),
        (∀ qr ∈ L, ‖qr.1.eval (approxCEPresentation Q m₀).gen‖ < (qr.2.val : ℝ)) →
        ∃ t_step : ℕ, ∀ qr ∈ L,
          (Nat.Partrec.Code.evaln t_step c_fox (primEncode (m₀, qr))).isSome = true := by
      intro L
      induction L with
      | nil => intro _; exact ⟨0, by simp⟩
      | cons qr tl ih =>
        intro hL
        obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp ((hc_fox (m₀, qr)).mp (hL qr List.mem_cons_self))
        obtain ⟨t₁, ht₁⟩ := Nat.Partrec.Code.evaln_complete.mp hv
        obtain ⟨t₂, ht₂⟩ := ih fun x hx ↦ hL x (List.mem_cons_of_mem qr hx)
        refine ⟨max t₁ t₂, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact Option.isSome_iff_exists.mpr
            ⟨v, Nat.Partrec.Code.evaln_mono (le_max_left _ _) ht₁⟩
        · obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp (ht₂ x hxtl)
          exact Option.isSome_iff_exists.mpr
            ⟨vx, Nat.Partrec.Code.evaln_mono (le_max_right _ _) hvx⟩
    obtain ⟨t_step, ht_step⟩ := hex_step _ hm₀
    refine ⟨(t_step, m₀, rList), ?_⟩
    dsimp [checkCand, robustCheckCand]
    rw [List.all_eq_true]
    exact ht_step
  -- Step 5: Compute `(m, rList)` from `n` via `Partrec.rfindOpt` and verify weak-stability modulus!
  let searchOpt (n idx : ℕ) : Option (ℕ × List (RatStarPoly ℕ)) :=
    match primDecode (ℕ × ℕ × List (RatStarPoly ℕ)) idx with
    | none => none
    | some w => if checkCand n w then some w.2 else none
  have hcomp_search : _root_.Computable₂ searchOpt := by
    have hdec : _root_.Computable fun p : ℕ × ℕ ↦
        primDecode (ℕ × ℕ × List (RatStarPoly ℕ)) p.2 :=
      (computable_primDecode (ℕ × ℕ × List (RatStarPoly ℕ))).comp _root_.Computable.snd
    have hbr_main : _root_.Computable
        (fun x : (ℕ × ℕ) × (ℕ × ℕ × List (RatStarPoly ℕ)) ↦
          if checkCand x.1.1 x.2 then some x.2.2 else none) :=
      (_root_.Computable.cond
        (hcomp_check.comp (_root_.Computable.fst.comp _root_.Computable.fst)
          _root_.Computable.snd)
        (_root_.Computable.option_some.comp
          (_root_.Computable.snd.comp _root_.Computable.snd))
        (_root_.Computable.const none)).of_eq fun ⟨⟨n, _⟩, w⟩ ↦ by
        cases checkCand n w <;> rfl
    have hbr : _root_.Computable₂ fun (p : ℕ × ℕ) (w : ℕ × ℕ × List (RatStarPoly ℕ)) ↦
        if checkCand p.1 w then some w.2 else none :=
      _root_.Computable.to₂ hbr_main
    have hsearch_main : _root_.Computable (fun p : ℕ × ℕ ↦ searchOpt p.1 p.2) := by
      refine (_root_.Computable.option_casesOn hdec (_root_.Computable.const none) hbr).of_eq
        fun ⟨n, idx⟩ ↦ ?_
      dsimp [searchOpt]
      cases primDecode (ℕ × ℕ × List (RatStarPoly ℕ)) idx <;> rfl
    exact _root_.Computable.to₂ hsearch_main
  have hdom_search : ∀ n : ℕ, (Nat.rfindOpt (searchOpt n)).Dom := fun n ↦ by
    obtain ⟨w, hw⟩ := hex_cand n
    refine Nat.rfindOpt_dom.mpr ⟨primEncode w, w.2, ?_⟩
    dsimp [searchOpt]; rw [primEncodek]; dsimp only; rw [ite_eq_left hw]; rfl
  let found (n : ℕ) : ℕ × List (RatStarPoly ℕ) :=
    (Nat.rfindOpt (searchOpt n)).get (hdom_search n)
  let modQ (n : ℕ) : ℕ := (found n).1
  have hcomp_modQ : _root_.Computable modQ :=
    _root_.Computable.fst.comp
      ((Partrec.rfindOpt hcomp_search).of_eq_tot fun n ↦ Part.get_mem (hdom_search n))
  refine ⟨modQ, hcomp_modQ, fun n {B} _ z hrels hbounds ↦ ?_⟩
  -- Extract soundness of `found n = (m, rList)`:
  have hmem_found : found n ∈ Nat.rfindOpt (searchOpt n) := Part.get_mem (hdom_search n)
  obtain ⟨idx₁, hidx₁⟩ := Nat.rfindOpt_spec hmem_found
  dsimp [searchOpt] at hidx₁
  rcases hdec₁ : primDecode (ℕ × ℕ × List (RatStarPoly ℕ)) idx₁ with _ | w
  · rw [hdec₁] at hidx₁; simp at hidx₁
  rw [hdec₁] at hidx₁; dsimp only at hidx₁
  by_cases hchk : checkCand n w = true
  · rw [ite_eq_left hchk, Option.mem_def, Option.some.injEq] at hidx₁
    rcases w with ⟨t_step, m, rList⟩
    have hm_eq : modQ n = m := by dsimp [modQ]; rw [← hidx₁]
    rw [hm_eq] at hrels hbounds
    dsimp [checkCand, robustCheckCand] at hchk
    rw [List.all_eq_true] at hchk
    have hgoal_Wm : ∀ qr ∈ normGoals n rList,
        ‖qr.1.eval (approxCEPresentation Q m).gen‖ < (qr.2.val : ℝ) := by
      intro qr hqr
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hchk qr hqr)
      exact (hc_fox (m, qr)).mpr (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)
    -- `extendFin z` is a representation of `W_m = approxCEPresentation Q m` in `B`!
    let πB : (approxCEPresentation Q m).Algebra →⋆ₐ[ℂ] B :=
      UniversalCStarAlgebra.lift (approxCEPresentation Q m).relations
        (approxCEPresentation Q m).hasGeneratorBounds (extendFin z) <| by
        rintro r (⟨v, rfl⟩ | ⟨i, rr, hrr, rfl⟩)
        · simp only [TauCeti.StarPolynomial.lift_X, approxCEPresentation]
          by_cases hv : v < l
          · rw [extendFin_lt z hv, dite_eq_left hv, DyadicRat.add_toReal,
            DyadicRat.twoPowNeg_toReal]
            exact hbounds ⟨v, hv⟩
          · rw [extendFin_not_lt z hv, dite_eq_right hv]
            simp
        · simp only [approxCEPresentation] at hrr
          by_cases hi : i < m₂
          · rw [dite_eq_left hi, Option.mem_def, Option.some.injEq] at hrr
            subst hrr
            simp only [RatCStarRelation.toCStarRelation_poly,
              RatCStarRelation.toCStarRelation_bound, DyadicRat.twoPowNeg_toReal,
              ← RatStarPoly.eval_eq_lift_toStarPolynomial]
            have heval : ((Q.rels ⟨i, hi⟩).mapVars Fin.val).eval (extendFin z) =
                (Q.rels ⟨i, hi⟩).eval z := by
              rw [RatStarPoly.eval_mapVars]; congr 1; funext k; simp
            rw [heval]
            exact hrels ⟨i, hi⟩
          · rw [dite_eq_right hi] at hrr; simp at hrr
    have hnorm_B_lt : ∀ qr ∈ normGoals n rList,
        ‖qr.1.eval (extendFin z)‖ < (qr.2.val : ℝ) := by
      intro qr hqr
      have heval_π : πB (qr.1.eval (approxCEPresentation Q m).gen) = qr.1.eval (extendFin z) := by
        rw [RatStarPoly.map_eval πB]
        congr 1; funext v
        exact UniversalCStarAlgebra.lift_ι (extendFin z) _ v
      rw [← heval_π]
      exact (NonUnitalStarAlgHom.norm_apply_le πB.toNonUnitalStarAlgHom _).trans_lt
        (hgoal_Wm qr hqr)
    -- Define `rZ : Fin j → B` by evaluating `rClean` at `extendFin z`:
    let rClean : List (RatStarPoly ℕ) :=
      (List.range j).map fun idx ↦ truncateVars l (rList.getD idx [])
    let rZ (idx : Fin j) : B := (rClean.getD idx.val []).eval (extendFin z)
    have hrClean_eval : ∀ v : ℕ, (rClean.getD v []).eval (extendFin z) = extendFin rZ v := by
      intro v
      by_cases hv : v < j
      · simp [hv, rZ]
      · have hget : rClean.getD v [] = [] := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp [rClean]; omega)]
          rfl
        rw [hget, extendFin_not_lt rZ hv, RatStarPoly.eval_nil]
    have hrZ_rels : ∀ i : Fin m₁, ‖(P.rels i).eval rZ‖ ≤ (2 : ℝ) ^ (-(sOf n : ℤ)) := by
      intro i
      have hmem : (substList rClean ((P.rels i).mapVars Fin.val),
          (⟨(DyadicRat.twoPowNeg (sOf n)).toRat⟩ : RatCode)) ∈ normGoals n rList := by
        dsimp [normGoals, robustNormGoals]
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (List.mem_finRange i)))
      have hlt := hnorm_B_lt _ hmem
      simp only [eval_substList, hrClean_eval, RatStarPoly.eval_mapVars,
        DyadicRat.coe_toRat, DyadicRat.twoPowNeg_toReal] at hlt
      have hext : extendFin rZ ∘ Fin.val = rZ := funext fun idx ↦ by simp
      rw [hext] at hlt
      exact hlt.le
    have hrZ_bounds : ∀ idx : Fin j,
        ‖rZ idx‖ ≤ (P.bounds idx).toReal + (2 : ℝ) ^ (-(sOf n : ℤ)) := by
      intro idx
      have hmem : (rClean.getD idx.val [],
          (⟨(P.bounds idx).toRat + (DyadicRat.twoPowNeg (sOf n)).toRat⟩ : RatCode)) ∈
          normGoals n rList := by
        dsimp [normGoals, robustNormGoals]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_finRange idx)))
      have hlt := hnorm_B_lt _ hmem
      simp only [Rat.cast_add, DyadicRat.coe_toRat, DyadicRat.twoPowNeg_toReal] at hlt
      exact hlt.le
    -- Apply `P`'s computable weak stability at `dOf n` (`sOf n = modP (dOf n)`):
    obtain ⟨φ, hφ⟩ := hspecModP (dOf n) rZ hrZ_rels hrZ_bounds
    refine ⟨φ.comp ψ.toStarAlgHom, fun k ↦ ?_⟩
    -- 3-term triangle inequality (`main.tex:326–335`):
    have hterm1 : ‖φ (ψ (Q.gen k)) - φ ((tPoly n k.val).eval P.natGen)‖ <
        (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
      rw [← map_sub]
      exact (NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom _).trans_lt
        (htPoly_approx n k)
    have hterm2 : ‖φ ((tPoly n k.val).eval P.natGen) - (tPoly n k.val).eval (extendFin rZ)‖ <
        (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
      have hφ_eval : φ ((tPoly n k.val).eval P.natGen) =
          (tPoly n k.val).eval (extendFin fun idx ↦ φ (P.gen idx)) := by
        rw [RatStarPoly.map_eval φ]
        congr 1; funext v
        by_cases hv : v < j <;> simp [hv]
      rw [hφ_eval]
      apply norm_eval_sub_lt_of_lipExponent MP (tPoly n k.val) (n + 2)
      · intro v
        by_cases hv : v < j
        · rw [extendFin_lt _ hv]
          calc
            ‖φ (P.gen ⟨v, hv⟩)‖ ≤ ‖P.gen ⟨v, hv⟩‖ :=
              NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom _
            _ ≤ (P.bounds ⟨v, hv⟩).toReal := P.norm_gen_le _
            _ ≤ (P.bounds ⟨v, hv⟩).toReal + 1 := by linarith
            _ ≤ (MP + 1 : ℝ) := bounds_add_one_le_maxBoundNat P _
        · rw [extendFin_not_lt _ hv, norm_zero]; positivity
      · intro v
        by_cases hv : v < j
        · rw [extendFin_lt _ hv]
          have h2s_le1 : (2 : ℝ) ^ (-(sOf n : ℤ)) ≤ 1 :=
            zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
          exact (hrZ_bounds ⟨v, hv⟩).trans
            ((add_le_add le_rfl h2s_le1).trans (bounds_add_one_le_maxBoundNat P _))
        · rw [extendFin_not_lt _ hv, norm_zero]; positivity
      · intro v
        by_cases hv : v < j
        · rw [extendFin_lt _ hv, extendFin_lt _ hv]
          have hd_le : lipExponent MP (tPoly n k.val) (n + 2) ≤ dOf n := hlip_le_dOf n k
          have hpow_le : (2 : ℝ) ^ (-(dOf n : ℤ)) ≤
              (2 : ℝ) ^ (-(lipExponent MP (tPoly n k.val) (n + 2) : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          exact (hφ ⟨v, hv⟩).le.trans hpow_le
        · simp [hv]
    have hterm3 : ‖(tPoly n k.val).eval (extendFin rZ) - z k‖ <
        (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
      have hmem : (RatStarPoly.sub (substList rClean (tPoly n k.val)) (RatStarPoly.var k.val),
          (⟨(DyadicRat.twoPowNeg (n + 2)).toRat⟩ : RatCode)) ∈ normGoals n rList := by
        dsimp [normGoals, robustNormGoals]
        exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr k.isLt))
      have hlt := hnorm_B_lt _ hmem
      simp only [RatStarPoly.eval_sub, eval_substList, hrClean_eval, RatStarPoly.eval_var,
        extendFin_lt z k.isLt, DyadicRat.coe_toRat, DyadicRat.twoPowNeg_toReal] at hlt
      exact hlt
    have hsplit : (φ.comp ψ.toStarAlgHom) (Q.gen k) - z k =
        (φ (ψ (Q.gen k)) - φ ((tPoly n k.val).eval P.natGen)) +
          (φ ((tPoly n k.val).eval P.natGen) - (tPoly n k.val).eval (extendFin rZ)) +
          ((tPoly n k.val).eval (extendFin rZ) - z k) := by
      change φ (ψ (Q.gen k)) - z k = _; abel
    rw [hsplit]
    have hsum3 : 3 * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(n : ℤ)) := by
      have h4 : (2 : ℝ) ^ (-(n : ℤ)) = 4 * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
        have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
        rw [h4_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; omega
      rw [h4]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by positivity
      linarith
    calc
      ‖(φ (ψ (Q.gen k)) - φ ((tPoly n k.val).eval P.natGen)) +
          (φ ((tPoly n k.val).eval P.natGen) - (tPoly n k.val).eval (extendFin rZ)) +
          ((tPoly n k.val).eval (extendFin rZ) - z k)‖
          ≤ ‖φ (ψ (Q.gen k)) - φ ((tPoly n k.val).eval P.natGen)‖ +
              ‖φ ((tPoly n k.val).eval P.natGen) - (tPoly n k.val).eval (extendFin rZ)‖ +
              ‖(tPoly n k.val).eval (extendFin rZ) - z k‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) +
            (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) :=
        add_lt_add (add_lt_add hterm1 hterm2) hterm3
      _ = 3 * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by ring
      _ < (2 : ℝ) ^ (-(n : ℤ)) := hsum3
  · rw [ite_eq_right hchk] at hidx₁; simp at hidx₁

end LemmaRobust

end Papers.arxiv_2303_02301
