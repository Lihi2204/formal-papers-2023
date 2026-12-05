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


public import Papers.arxiv_2303_02301.WeakStabilityRobust

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Theorem 10, Corollary 11, and Simultaneous Projection / Isometry Perturbations

This module proves Theorem 10 (`main.tex:479–501`) and Corollary 11 (`main.tex:505–507`) of Fox,
Goldbring, and Hart (`arXiv:2303.02301`), together with quantitative simultaneous perturbation of
almost-orthogonal almost-projections summing to `1` and perturbation of almost-isometries.
-/

public section

namespace Papers.arxiv_2303_02301

open Filter Topology PaperLib PaperLib.CStarAlgebra

section MainTheorem10AndCorollary11

universe u

private def thm10UpperGoalsB {l m : ℕ} (P : FiniteCEPresentation l m)
    (mExp : RatStarPoly ℕ → ℕ → ℕ)
    (q : RatStarPoly ℕ) (j_exp : ℕ) (rList : List (RatStarPoly ℕ)) :
    List (RatStarPoly ℕ × RatCode) :=
  let rPad : List (RatStarPoly ℕ) := (List.range l).map fun k ↦ rList.getD k []
  let twoM : RatCode := ⟨(DyadicRat.twoPowNeg (mExp q j_exp)).toRat⟩
  let g₁ := (List.finRange m).map fun i ↦
    (substList rPad ((P.rels i).mapVars Fin.val), twoM)
  let g₂ := (List.finRange l).map fun k ↦
    (rPad.getD k.val [], ⟨(P.bounds k).toRat + twoM.val⟩)
  g₁ ++ g₂

private lemma computable_thm10UpperGoalsB {l m : ℕ} (P : FiniteCEPresentation l m)
    {mExp : RatStarPoly ℕ → ℕ → ℕ} (hcomp_mExp : _root_.Computable₂ mExp) :
    _root_.Computable fun x : (RatStarPoly ℕ × ℕ) × List (RatStarPoly ℕ) ↦
      thm10UpperGoalsB P mExp x.1.1 x.1.2 x.2 := by
  let X := (RatStarPoly ℕ × ℕ) × List (RatStarPoly ℕ)
  have hrPad : _root_.Computable (fun x : X ↦ (List.range l).map fun k ↦ x.2.getD k []) := by
    refine (computable_list_foldr (_root_.Computable.const (List.range l))
      (_root_.Computable.const ([] : List (RatStarPoly ℕ))) (_root_.Computable.to₂ <|
        _root_.Computable.list_cons.comp
          ((Primrec.list_getD []).to_comp.comp
            (_root_.Computable.snd.comp _root_.Computable.fst)
            (_root_.Computable.fst.comp _root_.Computable.snd))
          (_root_.Computable.snd.comp _root_.Computable.snd))).of_eq fun ⟨_, L⟩ ↦ ?_
    dsimp only
    generalize List.range l = K
    induction K with
    | nil => rfl
    | cons hd tl ih => rw [List.foldr_cons, List.map_cons, ih]
  have htwoM : _root_.Computable (fun x : X ↦
      (⟨(DyadicRat.twoPowNeg (mExp x.1.1 x.1.2)).toRat⟩ : RatCode)) :=
    RatCode.computable_ofDyadic.comp
      (DyadicRat.primrec_twoPowNeg.to_comp.comp
        (hcomp_mExp.comp (_root_.Computable.fst.comp _root_.Computable.fst)
          (_root_.Computable.snd.comp _root_.Computable.fst)))
  let relPolys : List (RatStarPoly ℕ) := (List.finRange m).map fun i ↦ (P.rels i).mapVars Fin.val
  have hg₁ : _root_.Computable (fun x : X ↦
      (List.finRange m).map fun i ↦
        (substList ((List.range l).map fun k ↦ x.2.getD k []) ((P.rels i).mapVars Fin.val),
         (⟨(DyadicRat.twoPowNeg (mExp x.1.1 x.1.2)).toRat⟩ : RatCode))) := by
    refine (computable_list_foldr (_root_.Computable.const relPolys)
      (_root_.Computable.const ([] : List (RatStarPoly ℕ × RatCode))) (_root_.Computable.to₂ <|
        _root_.Computable.list_cons.comp
          (_root_.Computable.pair
            (computable_substList.comp (hrPad.comp _root_.Computable.fst)
              (_root_.Computable.fst.comp _root_.Computable.snd))
            (htwoM.comp _root_.Computable.fst))
          (_root_.Computable.snd.comp _root_.Computable.snd))).of_eq fun x ↦ ?_
    dsimp only [relPolys]
    generalize List.finRange m = I
    induction I with
    | nil => rfl
    | cons hd tl ih => rw [List.map_cons, List.foldr_cons, List.map_cons, ih]
  let bdList : List (ℕ × DyadicRat) := (List.finRange l).map fun k ↦ (k.val, P.bounds k)
  have hg₂ : _root_.Computable (fun x : X ↦
      (List.finRange l).map fun k ↦
        (((List.range l).map fun u ↦ x.2.getD u []).getD k.val [],
         (⟨(P.bounds k).toRat +
           (DyadicRat.twoPowNeg (mExp x.1.1 x.1.2)).toRat⟩ : RatCode))) := by
    refine (computable_list_foldr (_root_.Computable.const bdList)
      (_root_.Computable.const ([] : List (RatStarPoly ℕ × RatCode))) (_root_.Computable.to₂ <|
        _root_.Computable.list_cons.comp
          (_root_.Computable.pair
            ((Primrec.list_getD []).to_comp.comp (hrPad.comp _root_.Computable.fst)
              (_root_.Computable.fst.comp (_root_.Computable.fst.comp _root_.Computable.snd)))
            (RatCode.computable_add.comp
              (RatCode.computable_ofDyadic.comp
                (_root_.Computable.snd.comp (_root_.Computable.fst.comp _root_.Computable.snd)))
              (htwoM.comp _root_.Computable.fst)))
          (_root_.Computable.snd.comp _root_.Computable.snd))).of_eq fun x ↦ ?_
    dsimp only [bdList]
    generalize List.finRange l = K
    induction K with
    | nil => rfl
    | cons hd tl ih => rw [List.map_cons, List.foldr_cons, List.map_cons, ih]
  exact _root_.Computable.list_append.comp hg₁ hg₂

private def thm10CheckLo {l m : ℕ} (P : FiniteCEPresentation l m)
    (mExp : RatStarPoly ℕ → ℕ → ℕ) (c_loB c_upB : Nat.Partrec.Code)
    (qd : RatStarPoly ℕ × RatCode) (w : ℕ × ℕ × List (RatStarPoly ℕ)) : Prop :=
  qd.2.val < 0 ∨
    (0 ≤ qd.2.val ∧
      let rPad := (List.range l).map fun k ↦ w.2.2.getD k []
      let qSub := substList rPad (truncateVars l qd.1)
      let dPlus : RatCode := ⟨qd.2.val + (DyadicRat.twoPowNeg w.2.1).toRat⟩
      (Nat.Partrec.Code.evaln w.1 c_loB (primEncode (qSub, dPlus))).isSome = true ∧
      ∀ goal ∈ thm10UpperGoalsB P mExp qd.1 w.2.1 w.2.2,
        (Nat.Partrec.Code.evaln w.1 c_upB (primEncode goal)).isSome = true)

private lemma computablePred_thm10CheckLo {l m : ℕ} (P : FiniteCEPresentation l m)
    {mExp : RatStarPoly ℕ → ℕ → ℕ} (hcomp_mExp : _root_.Computable₂ mExp)
    (c_loB c_upB : Nat.Partrec.Code) :
    ComputablePred (Function.uncurry (thm10CheckLo P mExp c_loB c_upB)) := by
  let X := (RatStarPoly ℕ × RatCode) × (ℕ × ℕ × List (RatStarPoly ℕ))
  have hq : _root_.Computable (fun x : X ↦ x.1.1) :=
    _root_.Computable.fst.comp _root_.Computable.fst
  have hd : _root_.Computable (fun x : X ↦ x.1.2) :=
    _root_.Computable.snd.comp _root_.Computable.fst
  have ht : _root_.Computable (fun x : X ↦ x.2.1) :=
    _root_.Computable.fst.comp _root_.Computable.snd
  have hj : _root_.Computable (fun x : X ↦ x.2.2.1) :=
    _root_.Computable.fst.comp (_root_.Computable.snd.comp _root_.Computable.snd)
  have hrL : _root_.Computable (fun x : X ↦ x.2.2.2) :=
    _root_.Computable.snd.comp (_root_.Computable.snd.comp _root_.Computable.snd)
  have hd_lt0 : ComputablePred (fun x : X ↦ x.1.2.val < 0) :=
    RatCode.computablePred_lt.comp
      (_root_.Computable.pair hd (_root_.Computable.const (⟨0⟩ : RatCode)))
  have hd_nn : ComputablePred (fun x : X ↦ 0 ≤ x.1.2.val) :=
    RatCode.computablePred_le.comp
      (_root_.Computable.pair (_root_.Computable.const (⟨0⟩ : RatCode)) hd)
  have hrPad : _root_.Computable (fun x : X ↦ (List.range l).map fun k ↦ x.2.2.2.getD k []) := by
    refine (computable_list_foldr (_root_.Computable.const (List.range l))
      (_root_.Computable.const ([] : List (RatStarPoly ℕ))) (_root_.Computable.to₂ <|
        _root_.Computable.list_cons.comp
          ((Primrec.list_getD []).to_comp.comp
            (hrL.comp _root_.Computable.fst)
            (_root_.Computable.fst.comp _root_.Computable.snd))
          (_root_.Computable.snd.comp _root_.Computable.snd))).of_eq fun x ↦ ?_
    dsimp only
    generalize List.range l = K
    induction K with
    | nil => rfl
    | cons hd tl ih => rw [List.foldr_cons, List.map_cons, ih]
  have hqSub : _root_.Computable (fun x : X ↦
      substList ((List.range l).map fun k ↦ x.2.2.2.getD k []) (truncateVars l x.1.1)) :=
    computable_substList.comp hrPad ((primrec_truncateVars l).to_comp.comp hq)
  have hdPlus : _root_.Computable (fun x : X ↦
      (⟨x.1.2.val + (DyadicRat.twoPowNeg x.2.2.1).toRat⟩ : RatCode)) :=
    RatCode.computable_add.comp hd
      (RatCode.computable_ofDyadic.comp (DyadicRat.primrec_twoPowNeg.to_comp.comp hj))
  have hlo_ok : ComputablePred (fun x : X ↦
      (Nat.Partrec.Code.evaln x.2.1 c_loB
        (primEncode
          (substList ((List.range l).map fun k ↦ x.2.2.2.getD k []) (truncateVars l x.1.1),
           (⟨x.1.2.val + (DyadicRat.twoPowNeg x.2.2.1).toRat⟩ : RatCode)))).isSome = true) :=
    computablePred_of_bool <|
      (computable_evaln_isSome c_loB).comp ht (_root_.Computable.pair hqSub hdPlus)
  have hup_all : ComputablePred (fun x : X ↦
      ∀ goal ∈ thm10UpperGoalsB P mExp x.1.1 x.2.2.1 x.2.2.2,
        (Nat.Partrec.Code.evaln x.2.1 c_upB (primEncode goal)).isSome = true) := by
    have hgoal_ok : ComputablePred (fun xg : X × (RatStarPoly ℕ × RatCode) ↦
        (Nat.Partrec.Code.evaln xg.1.2.1 c_upB (primEncode xg.2)).isSome = true) :=
      computablePred_of_bool <|
        (computable_evaln_isSome c_upB).comp (ht.comp _root_.Computable.fst) _root_.Computable.snd
    exact computablePred_forall_mem_list_of
      ((computable_thm10UpperGoalsB P hcomp_mExp).comp
        (_root_.Computable.pair (_root_.Computable.pair hq hj) hrL))
      hgoal_ok
  exact hd_lt0.or (hd_nn.and (hlo_ok.and hup_all))

/-- **Theorem 10** (`main.tex:479–501`): If there exists a locally universal unital C*-algebra `B`
with a computable presentation `PB`, then every computably weakly stable finitely c.e. presentation
`P` of a C*-algebra is computable. -/
theorem isComputablePresentation_of_locallyUniversal_of_computablyWeaklyStable
    {B : Type u} [CStarAlgebra B] (hBU : IsLocallyUniversal B)
    (PB : Presentation B) (hPB : IsComputablePresentation PB)
    {l m : ℕ} (P : FiniteCEPresentation l m) (hP : IsComputablyWeaklyStable P) :
    IsComputablePresentation P.toPresentation := by
  -- Reflect `(B, PB)` to `Type 0` so `IsComputablyWeaklyStable P` applies directly:
  let B₀ : Type := PresentationType0 PB
  let eB : B₀ ≃⋆ₐ[ℂ] B := presentationEquivType0 PB
  let PB₀ : Presentation B₀ := presentationType0 PB
  have hB₀U : IsLocallyUniversal B₀ := isLocallyUniversal_of_starAlgEquiv eB.symm hBU
  have hPB₀ : IsComputablePresentation PB₀ :=
    isComputablePresentation_of_starAlgEquiv eB.symm
      (fun n ↦ by dsimp [eB, PB₀]; rw [← presentationEquivType0_gen PB n,
        StarAlgEquiv.symm_apply_apply]) hPB
  -- Handle trivial `Subsingleton P.Algebra` vs `Nontrivial P.Algebra`:
  obtain (_ | _) := subsingleton_or_nontrivial P.Algebra
  · refine ⟨fun _ _ ↦ ⟨0⟩,
      _root_.Computable.to₂ (_root_.Computable.const (⟨0⟩ : RatCode)), fun p k ↦ ?_⟩
    have hp0 : p.eval P.toPresentation.gen = 0 := Subsingleton.elim _ _
    rw [hp0, norm_zero, Rat.cast_zero, sub_self, abs_zero]
    positivity
  -- Upper-c.e. norm bound on `P.toPresentation` via Fox's Theorem 3.3:
  have h_up : REPred (fun qr : RatStarPoly ℕ × RatCode ↦
      ‖qr.1.eval P.toPresentation.gen‖ < (qr.2.val : ℝ)) := by
    refine (rePred_norm_lt_of_cePresentation P.toCEPresentation).of_eq fun ⟨q, r⟩ ↦ ?_
    have heval : P.equivCEAlgebra.symm (q.eval P.toCEPresentation.gen) = q.eval P.natGen := by
      change P.equivCEAlgebra.symm.toStarAlgHom (q.eval P.toCEPresentation.gen) = q.eval P.natGen
      rw [RatStarPoly.map_eval]
      congr 1; funext v
      exact P.equivCEAlgebra_symm_gen v
    have hnorm : ‖q.eval P.toPresentation.gen‖ = ‖q.eval P.toCEPresentation.gen‖ := by
      rw [P.toPresentation_gen, ← heval, StarAlgEquiv.norm_map]
    rw [hnorm]
  apply isComputablePresentation_of_rePred_upper_lower h_up
  -- Lower-c.e. norm bound `(d.val : ℝ) < ‖q.eval P.toPresentation.gen‖` (`main.tex:486–500`):
  obtain ⟨modP, hcompModP, hspecModP⟩ := hP
  obtain ⟨c_upB, hc_upB⟩ := rePred_iff_exists_code.mp
    (rePred_norm_lt_of_isComputablePresentation hPB₀)
  obtain ⟨c_loB, hc_loB⟩ := rePred_iff_exists_code.mp
    (rePred_norm_gt_of_isComputablePresentation hPB₀)
  let MP : ℕ := maxBoundNat P
  -- Witness `w = (t_step, j_exp, rList) : ℕ × ℕ × List (RatStarPoly ℕ)` (`rList` represents
  -- `r_0, ..., r_{l-1}` in `B₀`):
  let nExp (q : RatStarPoly ℕ) (j_exp : ℕ) : ℕ :=
    lipExponent MP (truncateVars l q) j_exp
  let mExp (q : RatStarPoly ℕ) (j_exp : ℕ) : ℕ :=
    modP (nExp q j_exp)
  have hcomp_mExp : _root_.Computable₂ mExp :=
    _root_.Computable.to₂ <|
      hcompModP.comp
        (computable_lipExponent.comp
          (_root_.Computable.pair
            (_root_.Computable.pair (_root_.Computable.const MP)
              ((primrec_truncateVars l).to_comp.comp _root_.Computable.fst))
            _root_.Computable.snd))
  let upperGoalsB := thm10UpperGoalsB P mExp
  let checkLo := thm10CheckLo P mExp c_loB c_upB
  have hcomp_checkLo : ComputablePred (Function.uncurry checkLo) :=
    computablePred_thm10CheckLo P hcomp_mExp c_loB c_upB
  refine (ComputablePred.rePred_exists hcomp_checkLo).of_eq fun ⟨q, d⟩ ↦ ?_
  dsimp [Function.uncurry, checkLo, thm10CheckLo]
  constructor
  · -- Soundness (`main.tex:493–494`):
    rintro ⟨⟨t_step, j_exp, rList⟩, hd_neg | ⟨_, hlo_some, hup_all⟩⟩
    · exact (show (d.val : ℝ) < 0 by exact_mod_cast hd_neg).trans_le (norm_nonneg _)
    · let rPad := (List.range l).map fun k ↦ rList.getD k []
      let rB (k : Fin l) : B₀ := (rPad.getD k.val []).eval PB₀.gen
      have hrPad_eval : ∀ v : ℕ, (rPad.getD v []).eval PB₀.gen = extendFin rB v := by
        intro v
        by_cases hv : v < l
        · simp [hv, rB]
        · have hget : rPad.getD v [] = [] := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by simp [rPad]; omega)]
            rfl
          rw [hget, extendFin_not_lt rB hv, RatStarPoly.eval_nil]
      have hrB_rels : ∀ i : Fin m, ‖(P.rels i).eval rB‖ ≤ (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) := by
        intro i
        have hmem : (substList rPad ((P.rels i).mapVars Fin.val),
            (⟨(DyadicRat.twoPowNeg (mExp q j_exp)).toRat⟩ : RatCode)) ∈
            upperGoalsB q j_exp rList := by
          dsimp [upperGoalsB, thm10UpperGoalsB]
          exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hup_all _ hmem)
        have hlt := (hc_upB _).mpr (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)
        simp only [eval_substList, hrPad_eval, RatStarPoly.eval_mapVars,
          DyadicRat.coe_toRat, DyadicRat.twoPowNeg_toReal] at hlt
        have hext : extendFin rB ∘ Fin.val = rB := funext fun k ↦ by simp
        rw [hext] at hlt
        exact hlt.le
      have hrB_bounds : ∀ k : Fin l,
          ‖rB k‖ ≤ (P.bounds k).toReal + (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) := by
        intro k
        have hmem : (rPad.getD k.val [],
            (⟨(P.bounds k).toRat + (DyadicRat.twoPowNeg (mExp q j_exp)).toRat⟩ : RatCode)) ∈
            upperGoalsB q j_exp rList := by
          dsimp [upperGoalsB, thm10UpperGoalsB]
          exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k))
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hup_all _ hmem)
        have hlt := (hc_upB _).mpr (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)
        simp only [Rat.cast_add, DyadicRat.coe_toRat, DyadicRat.twoPowNeg_toReal] at hlt
        exact hlt.le
      obtain ⟨φ, hφ⟩ := hspecModP (nExp q j_exp) rB hrB_rels hrB_bounds
      obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp hlo_some
      have hlo_gt : (d.val : ℝ) + (2 : ℝ) ^ (-(j_exp : ℤ)) <
          ‖(truncateVars l q).eval (extendFin rB)‖ := by
        have hgt := (hc_loB _).mpr (Part.dom_iff_mem.mpr ⟨v₀, Nat.Partrec.Code.evaln_sound hv₀⟩)
        have hfun : (fun v ↦ (rPad.getD v []).eval PB₀.gen) = extendFin rB := funext hrPad_eval
        dsimp only [rPad] at hfun
        simp only [eval_substList, hfun, Rat.cast_add, DyadicRat.coe_toRat,
          DyadicRat.twoPowNeg_toReal] at hgt
        exact hgt
      have hdiff_lt : ‖(truncateVars l q).eval (extendFin fun k ↦ φ (P.gen k)) -
          (truncateVars l q).eval (extendFin rB)‖ < (2 : ℝ) ^ (-(j_exp : ℤ)) := by
        apply norm_eval_sub_lt_of_lipExponent MP (truncateVars l q) j_exp
        · intro v
          by_cases hv : v < l
          · simp only [extendFin_lt _ hv]
            calc
              ‖φ (P.gen ⟨v, hv⟩)‖ ≤ ‖P.gen ⟨v, hv⟩‖ :=
                NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom _
              _ ≤ (P.bounds ⟨v, hv⟩).toReal := P.toFinitePresentation.norm_gen_le _
              _ ≤ (P.bounds ⟨v, hv⟩).toReal + 1 := by linarith
              _ ≤ (MP + 1 : ℝ) := bounds_add_one_le_maxBoundNat P _
          · rw [extendFin_not_lt _ hv, norm_zero]; positivity
        · intro v
          by_cases hv : v < l
          · simp only [extendFin_lt _ hv]
            have h2m_le1 : (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) ≤ 1 :=
              zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
            exact (hrB_bounds ⟨v, hv⟩).trans
              ((add_le_add le_rfl h2m_le1).trans (bounds_add_one_le_maxBoundNat P _))
          · rw [extendFin_not_lt _ hv, norm_zero]; positivity
        · intro v
          by_cases hv : v < l
          · simpa [hv] using (hφ ⟨v, hv⟩).le
          · simp [hv]
      have hφ_q_le : ‖(truncateVars l q).eval (extendFin fun k ↦ φ (P.gen k))‖ ≤
          ‖q.eval P.toPresentation.gen‖ := by
        have hmap : φ ((truncateVars l q).eval P.natGen) =
            (truncateVars l q).eval (extendFin fun k ↦ φ (P.gen k)) := by
          rw [RatStarPoly.map_eval φ]
          congr 1; funext v
          by_cases hv : v < l <;> simp [hv]
        rw [← hmap, P.toPresentation_gen]
        have htrunc : (truncateVars l q).eval P.natGen = q.eval P.natGen := by
          rw [natGen_eq_extendFin P, eval_truncateVars_extendFin P.gen q]
        rw [htrunc]
        exact NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom (q.eval P.natGen)
      have htri : ‖(truncateVars l q).eval (extendFin rB)‖ ≤
          ‖(truncateVars l q).eval (extendFin fun k ↦ φ (P.gen k))‖ +
            ‖(truncateVars l q).eval (extendFin fun k ↦ φ (P.gen k)) -
              (truncateVars l q).eval (extendFin rB)‖ := by
        have : (truncateVars l q).eval (extendFin rB) =
            (truncateVars l q).eval (extendFin fun k ↦ φ (P.gen k)) -
              ((truncateVars l q).eval (extendFin fun k ↦ φ (P.gen k)) -
                (truncateVars l q).eval (extendFin rB)) := by abel
        exact (congrArg norm this).le.trans (norm_sub_le _ _)
      linarith
  · -- Completeness (`main.tex:496–500`):
    intro hgt
    by_cases hd_lt0 : d.val < 0
    · exact ⟨(0, 0, []), Or.inl hd_lt0⟩
    push Not at hd_lt0
    -- Pick `j_exp : ℕ` so `2 ^ (-j_exp) < ‖q.eval P.natGen‖ - d`:
    obtain ⟨j_exp, hj_gt⟩ := exists_nat_gt (1 / (‖q.eval P.toPresentation.gen‖ - (d.val : ℝ)))
    have h2j_lt : (2 : ℝ) ^ (-(j_exp : ℤ)) < ‖q.eval P.toPresentation.gen‖ - (d.val : ℝ) := by
      rw [zpow_neg, zpow_natCast]
      have hpow : (j_exp : ℝ) < (2 : ℝ) ^ j_exp :=
        by exact_mod_cast Nat.lt_two_pow_self (n := j_exp)
      have hgap : 0 < ‖q.eval P.toPresentation.gen‖ - (d.val : ℝ) := sub_pos.mpr hgt
      have h1 : 1 < (‖q.eval P.toPresentation.gen‖ - (d.val : ℝ)) * (2 : ℝ) ^ j_exp := by
        have := (div_lt_iff₀ hgap).mp (hj_gt.trans hpow)
        linarith
      rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
      linarith
    -- Embed `P.Algebra` into an ultrapower `Ultrapower 𝒰 B₀`:
    obtain ⟨𝒰, -, ψ, hψ_inj⟩ := hB₀U.exists_embedding P.Algebra
    -- Note `ψ : P.Algebra →⋆ₐ[ℂ] Ultrapower 𝒰 B₀` is isometric!
    -- Wait: why is `‖ψ (q.eval P.natGen)‖ = ‖q.eval P.natGen‖`?
    -- By C*-algebra automatic isometry of injective `⋆`-homomorphisms! Let's prove `‖ψ a‖ = ‖a‖`
    -- directly via `CStarAlgebra` spectral radius / `cfc` in 12 lines!
    have hψ_isom : ∀ a : P.Algebra, ‖ψ a‖ = ‖a‖ := by
      intro a
      apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le ψ.toNonUnitalStarAlgHom a)
      let _ := CStarAlgebra.spectralOrder P.Algebra
      have _ := CStarAlgebra.spectralOrderedRing P.Algebra
      let _ := CStarAlgebra.spectralOrder (Ultrapower 𝒰 B₀)
      have _ := CStarAlgebra.spectralOrderedRing (Ultrapower 𝒰 B₀)
      -- Suppose `‖ψ a‖ < ‖a‖`: then `‖ψ (a* a)‖ = ‖ψ a‖² < ‖a‖² = ‖a* a‖`, so a continuous bump
      -- `f` vanishing on `[0, ‖ψ (a* a)‖]` and positive at `‖a* a‖` has `cfc f (a* a) ≠ 0` while
      -- `ψ (cfc f (a* a)) = cfc f (ψ (a* a)) = 0`, contradicting `hψ_inj`!
      by_contra hlt
      push Not at hlt
      let h := star a * a
      have hh_nn : 0 ≤ h := star_mul_self_nonneg a
      have hh_sa : IsSelfAdjoint h := hh_nn.isSelfAdjoint
      have hψh_nn : 0 ≤ ψ h := by rw [map_mul, map_star]; exact star_mul_self_nonneg (ψ a)
      have hψh_sa : IsSelfAdjoint (ψ h) := hψh_nn.isSelfAdjoint
      have hψh_lt : ‖ψ h‖ < ‖h‖ := by
        have h1 : ‖ψ h‖ = ‖ψ a‖ ^ 2 := by
          dsimp [h]; rw [map_mul, map_star, sq, CStarRing.norm_star_mul_self]
        have h2 : ‖h‖ = ‖a‖ ^ 2 := by dsimp [h]; rw [sq, CStarRing.norm_star_mul_self]
        rw [h1, h2]
        exact sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (norm_nonneg _)]; exact hlt)
      let f : ℝ → ℝ := fun t ↦ max 0 (t - ‖ψ h‖)
      have hf_cont : Continuous f := continuous_const.max (continuous_id.sub continuous_const)
      have hcfc_ne0 : cfc f h ≠ 0 := by
        intro h0
        have hmem : ‖h‖ ∈ spectrum ℝ h := CStarAlgebra.norm_mem_spectrum_of_nonneg h hh_nn
        have hle := norm_apply_le_norm_cfc f h hmem hf_cont.continuousOn hh_sa
        rw [h0, norm_zero, Real.norm_eq_abs] at hle
        have hf_pos : 0 < f ‖h‖ := lt_max_of_lt_right (sub_pos.mpr hψh_lt)
        linarith [abs_of_pos hf_pos]
      have hψ_cfc : ψ (cfc f h) = 0 := by
        have : Continuous ψ := by
          refine continuous_iff_continuousAt.mpr fun x ↦
            Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {y} hy ↦ ?_⟩
          rw [dist_eq_norm, ← map_sub]
          exact (NonUnitalStarAlgHom.norm_apply_le ψ.toNonUnitalStarAlgHom _).trans_lt
            (by simpa [dist_eq_norm] using hy)
        have hntU : Nontrivial (Ultrapower 𝒰 B₀) := hψ_inj.nontrivial
        let _ : NormOneClass (Ultrapower 𝒰 B₀) := ⟨CStarRing.norm_one⟩
        rw [StarAlgHom.map_cfc ψ f h]
        apply norm_le_zero_iff.mp
        refine norm_cfc_le le_rfl fun t ht ↦ ?_
        have ht_le : t ≤ ‖ψ h‖ := by
          have habs : |t| ≤ ‖ψ h‖ := by
            rw [← Real.norm_eq_abs]; exact spectrum.norm_le_norm_of_mem ht
          rwa [abs_of_nonneg (spectrum_nonneg_of_nonneg hψh_nn ht)] at habs
        rw [Real.norm_eq_abs]
        have hf0 : f t = 0 := max_eq_left (by linarith)
        simp [hf0]
      exact hcfc_ne0 (hψ_inj (hψ_cfc.trans ψ.map_zero.symm))
    -- Lift `ψ (P.gen k)` to bounded sequences `zFam k : BoundedFamily (fun _ : ℕ ↦ B₀)`:
    have hex_z : ∀ k : Fin l, ∃ z : BoundedFamily (fun _ : ℕ ↦ B₀),
        Ultraproduct.mk 𝒰 z = ψ (P.gen k) :=
      fun k ↦ Ultraproduct.mk_surjective 𝒰 (ψ (P.gen k))
    let zFam (k : Fin l) := (hex_z k).choose
    have hz_mk : ∀ k : Fin l, Ultraproduct.mk 𝒰 (zFam k) = ψ (P.gen k) :=
      fun k ↦ (hex_z k).choose_spec
    let ε_slack : ℝ :=
      min ((2 : ℝ) ^ (-(mExp q j_exp : ℤ)) / 2)
        ((‖q.eval P.toPresentation.gen‖ - ((d.val : ℝ) + (2 : ℝ) ^ (-(j_exp : ℤ)))) / 2)
    have hε_pos : 0 < ε_slack := lt_min (by positivity) (by linarith)
    -- Along `𝒰`, find an index `u₀ : ℕ` where `z_k := zFam k u₀` satisfies strict slack `ε_slack`:
    have hev_rels : ∀ i : Fin m, ∀ᶠ u in (𝒰 : Filter ℕ),
        ‖(P.rels i).eval (fun k ↦ zFam k u)‖ < (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) - ε_slack := by
      intro i
      have h0 : TauCeti.StarPolynomial.lift (fun k ↦ Ultraproduct.mk 𝒰 (zFam k))
          (P.rels i).toStarPolynomial = 0 := by
        have hfun : (fun k ↦ Ultraproduct.mk 𝒰 (zFam k)) = fun k ↦ ψ (P.gen k) := funext hz_mk
        rw [hfun]
        change (P.rels i).eval (fun k ↦ ψ (P.gen k)) = 0
        rw [← RatStarPoly.map_eval ψ, P.eval_rels_gen i, map_zero]
      have ht :=
        Ultraproduct.tendsto_norm_starPolynomial_lift (𝒰 := 𝒰) zFam (P.rels i).toStarPolynomial
      rw [h0, norm_zero] at ht
      have hpos : 0 < (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) - ε_slack := by
        have : ε_slack ≤ (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) / 2 := min_le_left _ _
        linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) by positivity]
      exact ht.eventually (isOpen_Iio.mem_nhds hpos)
    have hev_bds : ∀ k : Fin l, ∀ᶠ u in (𝒰 : Filter ℕ),
        ‖zFam k u‖ < (P.bounds k).toReal + (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) - ε_slack := by
      intro k
      have hlim : ‖Ultraproduct.mk 𝒰 (zFam k)‖ <
          (P.bounds k).toReal + (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) - ε_slack := by
        rw [hz_mk k, hψ_isom]
        have h1 := P.norm_gen_le k
        have h2 : ε_slack ≤ (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) / 2 := min_le_left _ _
        have h3 : (0 : ℝ) < (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) := by positivity
        linarith
      exact (Ultraproduct.tendsto_norm (zFam k)).eventually (isOpen_Iio.mem_nhds hlim)
    have hev_q : ∀ᶠ u in (𝒰 : Filter ℕ),
        (d.val : ℝ) + (2 : ℝ) ^ (-(j_exp : ℤ)) + ε_slack <
          ‖(toFinPoly l q).eval (fun k ↦ zFam k u)‖ := by
      have hlim_eq : ‖TauCeti.StarPolynomial.lift (fun k ↦ Ultraproduct.mk 𝒰 (zFam k))
          (toFinPoly l q).toStarPolynomial‖ = ‖q.eval P.toPresentation.gen‖ := by
        have hfun : (fun k ↦ Ultraproduct.mk 𝒰 (zFam k)) = fun k ↦ ψ (P.gen k) := funext hz_mk
        rw [hfun, ← RatStarPoly.eval_eq_lift_toStarPolynomial, P.toPresentation_gen]
        rw [eval_toFinPoly (fun k ↦ ψ (P.gen k)) q]
        have hψ_q : ψ (q.eval P.natGen) = q.eval (extendFin fun k ↦ ψ (P.gen k)) := by
          rw [RatStarPoly.map_eval ψ]
          congr 1; funext v
          by_cases hv : v < l <;> simp [hv]
        rw [← hψ_q, hψ_isom]
      have ht :=
        Ultraproduct.tendsto_norm_starPolynomial_lift (𝒰 := 𝒰) zFam (toFinPoly l q).toStarPolynomial
      rw [hlim_eq] at ht
      have hlt : (d.val : ℝ) + (2 : ℝ) ^ (-(j_exp : ℤ)) + ε_slack <
          ‖q.eval P.toPresentation.gen‖ := by
        have : ε_slack ≤
            (‖q.eval P.toPresentation.gen‖ - ((d.val : ℝ) + (2 : ℝ) ^ (-(j_exp : ℤ)))) / 2 :=
          min_le_right _ _
        linarith
      exact ht.eventually (isOpen_Ioi.mem_nhds hlt)
    obtain ⟨u₀, ⟨hu_rels, hu_bds⟩, hu_q⟩ :=
      (((Filter.eventually_all.mpr hev_rels).and
        (Filter.eventually_all.mpr hev_bds)).and hev_q).exists
    let z₀ (k : Fin l) : B₀ := zFam k u₀
    have hu_rels' : ∀ i : Fin m,
        ‖(P.rels i).eval z₀‖ < (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) - ε_slack := hu_rels
    have hu_bds' : ∀ k : Fin l,
        ‖z₀ k‖ < (P.bounds k).toReal + (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) - ε_slack := hu_bds
    -- Approximate each `z₀ k` in `B₀` by `r_k(PB₀.gen)` within sufficiently small `η > 0`:
    let lipTot : ℝ :=
      1 + ((truncateVars l q).lipschitzConst MP : ℝ) +
        ((List.finRange m).map fun i ↦ ((P.rels i).lipschitzConst MP : ℝ)).sum
    have hlipTot_pos : 0 < lipTot := by
      have h1 : 0 ≤ ((truncateVars l q).lipschitzConst MP : ℝ) :=
        by exact_mod_cast (truncateVars l q).lipschitzConst_nonneg MP
      have h2 : 0 ≤ ((List.finRange m).map fun i ↦ ((P.rels i).lipschitzConst MP : ℝ)).sum :=
        List.sum_nonneg (by
          intro _ hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
          exact_mod_cast (P.rels i).lipschitzConst_nonneg MP)
      dsimp [lipTot]; linarith
    let η : ℝ := min (ε_slack / lipTot) ((2 : ℝ) ^ (-(mExp q j_exp : ℤ)) / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hex_rB : ∀ k : Fin l, ∃ r : RatStarPoly ℕ, ‖z₀ k - r.eval PB₀.gen‖ < η := by
      intro k
      obtain ⟨_, ⟨r, rfl⟩, hr⟩ := Metric.mem_closure_iff.mp (PB₀.denseRange_eval (z₀ k)) η hη_pos
      exact ⟨r, by simpa [dist_eq_norm] using hr⟩
    let rList : List (RatStarPoly ℕ) := (List.finRange l).map fun k ↦ (hex_rB k).choose
    let rPad := (List.range l).map fun k ↦ rList.getD k []
    have hrPad_get : ∀ k : Fin l, rPad.getD k.val [] = (hex_rB k).choose := by
      intro k
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [rPad])]
      simp only [rPad, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [rList])]
      simp [rList]
    let rB (k : Fin l) : B₀ := (rPad.getD k.val []).eval PB₀.gen
    have hrPad_eval : ∀ v : ℕ, (rPad.getD v []).eval PB₀.gen = extendFin rB v := by
      intro v
      by_cases hv : v < l
      · simp [hv, rB]
      · have hget : rPad.getD v [] = [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [rPad]; omega)]
          rfl
        rw [hget, extendFin_not_lt rB hv, RatStarPoly.eval_nil]
    have hz₀_rB_lt : ∀ k : Fin l, ‖z₀ k - rB k‖ < η := by
      intro k; dsimp [rB]; rw [hrPad_get k]; exact (hex_rB k).choose_spec
    have hz₀_MP : ∀ k : Fin l, ‖z₀ k‖ ≤ (MP + 1 : ℝ) := fun k ↦ by
      have h2m_le1 : (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      exact (hu_bds k).le.trans ((by linarith : _ ≤ (P.bounds k).toReal + 1).trans
        (bounds_add_one_le_maxBoundNat P k))
    have hrB_MP : ∀ k : Fin l, ‖rB k‖ ≤ (MP + 1 : ℝ) := fun k ↦ by
      have h1 : ‖rB k‖ ≤ ‖z₀ k‖ + η := by
        have : rB k = z₀ k - (z₀ k - rB k) := by abel
        conv_lhs => rw [this]
        exact (norm_sub_le _ _).trans (by linarith [hz₀_rB_lt k])
      have hη_le : η ≤ ε_slack := by
        have h1_le : (1 : ℝ) ≤ lipTot := by
          have hq_nn : 0 ≤ ((truncateVars l q).lipschitzConst MP : ℝ) :=
            by exact_mod_cast (truncateVars l q).lipschitzConst_nonneg MP
          have hs_nn : 0 ≤ ((List.finRange m).map
              fun u ↦ ((P.rels u).lipschitzConst MP : ℝ)).sum :=
            List.sum_nonneg (by
              intro _ hx; rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
              exact_mod_cast (P.rels u).lipschitzConst_nonneg MP)
          dsimp [lipTot]; linarith
        exact (min_le_left _ _).trans (div_le_self hε_pos.le h1_le)
      have h2m_le1 : (2 : ℝ) ^ (-(mExp q j_exp : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      exact (h1.trans (by linarith [hu_bds' k] : _ ≤ (P.bounds k).toReal + 1)).trans
        (bounds_add_one_le_maxBoundNat P k)
    -- Verify all upper goals on `rB` hold strictly:
    have hup_holds : ∀ goal ∈ upperGoalsB q j_exp rList,
        ‖goal.1.eval PB₀.gen‖ < (goal.2.val : ℝ) := by
      intro goal hgoal
      dsimp [upperGoalsB, thm10UpperGoalsB] at hgoal
      rcases List.mem_append.mp hgoal with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩
        have hfun : (fun v ↦ (rPad.getD v []).eval PB₀.gen) = extendFin rB := funext hrPad_eval
        dsimp only [rPad] at hfun
        simp only [eval_substList, hfun, RatStarPoly.eval_mapVars,
          DyadicRat.coe_toRat, DyadicRat.twoPowNeg_toReal]
        have hext : extendFin rB ∘ Fin.val = rB := funext fun k ↦ by simp
        rw [hext]
        have hlip := (P.rels i).norm_eval_sub_le_lipschitzConst MP rB z₀ hrB_MP hz₀_MP hη_pos.le
          fun k ↦ by rw [norm_sub_rev]; exact (hz₀_rB_lt k).le
        have hle_lip : ((P.rels i).lipschitzConst MP : ℝ) ≤ lipTot := by
          have hsum_le : ((P.rels i).lipschitzConst MP : ℝ) ≤
              ((List.finRange m).map fun u ↦ ((P.rels u).lipschitzConst MP : ℝ)).sum :=
            List.single_le_sum
              (by
                intro _ hx; rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
                exact_mod_cast (P.rels u).lipschitzConst_nonneg MP)
              _ (List.mem_map_of_mem (List.mem_finRange i))
          have hq_nn : 0 ≤ ((truncateVars l q).lipschitzConst MP : ℝ) :=
            by exact_mod_cast (truncateVars l q).lipschitzConst_nonneg MP
          dsimp [lipTot]; linarith
        have hprod_le : ((P.rels i).lipschitzConst MP : ℝ) * η ≤ ε_slack := by
          calc
            ((P.rels i).lipschitzConst MP : ℝ) * η
                ≤ lipTot * (ε_slack / lipTot) :=
                  mul_le_mul hle_lip (min_le_left _ _) hη_pos.le hlipTot_pos.le
            _ = ε_slack := mul_div_cancel₀ _ hlipTot_pos.ne'
        have htri : ‖(P.rels i).eval rB‖ ≤ ‖(P.rels i).eval z₀‖ +
            ‖(P.rels i).eval rB - (P.rels i).eval z₀‖ := by
          have : (P.rels i).eval rB = (P.rels i).eval z₀ +
              ((P.rels i).eval rB - (P.rels i).eval z₀) := by abel
          exact (congrArg norm this).le.trans (norm_add_le _ _)
        linarith [hu_rels' i]
      · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
        simp only [Rat.cast_add, DyadicRat.coe_toRat, DyadicRat.twoPowNeg_toReal]
        change ‖rB k‖ < (P.bounds k).toReal + (2 : ℝ) ^ (-(mExp q j_exp : ℤ))
        have h1 : ‖rB k‖ < ‖z₀ k‖ + η := by
          have : rB k = z₀ k - (z₀ k - rB k) := by abel
          conv_lhs => rw [this]
          exact (norm_sub_le _ _).trans_lt (add_lt_add_of_le_of_lt le_rfl (hz₀_rB_lt k))
        have hη_le : η ≤ ε_slack := by
          have h1_le : (1 : ℝ) ≤ lipTot := by
            have hq_nn : 0 ≤ ((truncateVars l q).lipschitzConst MP : ℝ) :=
              by exact_mod_cast (truncateVars l q).lipschitzConst_nonneg MP
            have hs_nn : 0 ≤ ((List.finRange m).map
                fun u ↦ ((P.rels u).lipschitzConst MP : ℝ)).sum :=
              List.sum_nonneg (by
                intro _ hx; rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
                exact_mod_cast (P.rels u).lipschitzConst_nonneg MP)
            dsimp [lipTot]; linarith
          exact (min_le_left _ _).trans (div_le_self hε_pos.le h1_le)
        linarith [hu_bds' k]
    -- Verify lower goal on `qSub` holds strictly:
    have hlo_holds : (((⟨d.val + (DyadicRat.twoPowNeg j_exp).toRat⟩ : RatCode).val : ℝ)) <
        ‖(substList rPad (truncateVars l q)).eval PB₀.gen‖ := by
      simp only [Rat.cast_add, DyadicRat.coe_toRat, DyadicRat.twoPowNeg_toReal,
        eval_substList, hrPad_eval]
      have hz_eq : (toFinPoly l q).eval z₀ = (truncateVars l q).eval (extendFin z₀) := by
        rw [eval_toFinPoly z₀ q, eval_truncateVars_extendFin z₀ q]
      rw [hz_eq] at hu_q
      have hlip := (truncateVars l q).norm_eval_sub_le_lipschitzConst MP
        (extendFin z₀) (extendFin rB)
        (fun v ↦ by
          by_cases hv : v < l
          · simpa [hv] using hz₀_MP ⟨v, hv⟩
          · rw [extendFin_not_lt _ hv, norm_zero]; positivity)
        (fun v ↦ by
          by_cases hv : v < l
          · simpa [hv] using hrB_MP ⟨v, hv⟩
          · rw [extendFin_not_lt _ hv, norm_zero]; positivity)
        hη_pos.le
        (fun v ↦ by
          by_cases hv : v < l
          · simpa [hv] using (hz₀_rB_lt ⟨v, hv⟩).le
          · rw [extendFin_not_lt _ hv, extendFin_not_lt _ hv, sub_self, norm_zero]
            exact hη_pos.le)
      have hle_lip : ((truncateVars l q).lipschitzConst MP : ℝ) ≤ lipTot := by
        have hs_nn : 0 ≤ ((List.finRange m).map
            fun u ↦ ((P.rels u).lipschitzConst MP : ℝ)).sum :=
          List.sum_nonneg (by
            intro _ hx; rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
            exact_mod_cast (P.rels u).lipschitzConst_nonneg MP)
        dsimp [lipTot]; linarith
      have hprod_le : ((truncateVars l q).lipschitzConst MP : ℝ) * η ≤ ε_slack := by
        calc
          ((truncateVars l q).lipschitzConst MP : ℝ) * η
              ≤ lipTot * (ε_slack / lipTot) :=
                mul_le_mul hle_lip (min_le_left _ _) hη_pos.le hlipTot_pos.le
          _ = ε_slack := mul_div_cancel₀ _ hlipTot_pos.ne'
      have htri : ‖(truncateVars l q).eval (extendFin z₀)‖ ≤
          ‖(truncateVars l q).eval (extendFin rB)‖ +
            ‖(truncateVars l q).eval (extendFin z₀) -
              (truncateVars l q).eval (extendFin rB)‖ := by
        have : (truncateVars l q).eval (extendFin z₀) =
            (truncateVars l q).eval (extendFin rB) +
              ((truncateVars l q).eval (extendFin z₀) -
                (truncateVars l q).eval (extendFin rB)) := by abel
        exact (congrArg norm this).le.trans (norm_add_le _ _)
      linarith
    -- Pick a common step `t_step` for `c_loB` and `c_upB`:
    obtain ⟨v₀, hv₀⟩ := Part.dom_iff_mem.mp
      ((hc_loB (substList rPad (truncateVars l q),
        ⟨d.val + (DyadicRat.twoPowNeg j_exp).toRat⟩)).mp hlo_holds)
    obtain ⟨t₀, ht₀⟩ := Nat.Partrec.Code.evaln_complete.mp hv₀
    have hex_tup : ∀ L : List (RatStarPoly ℕ × RatCode),
        (∀ g ∈ L, ‖g.1.eval PB₀.gen‖ < (g.2.val : ℝ)) →
        ∃ t_up : ℕ, ∀ g ∈ L,
          (Nat.Partrec.Code.evaln t_up c_upB (primEncode g)).isSome = true := by
      intro L
      induction L with
      | nil => intro _; exact ⟨0, by simp⟩
      | cons g tl ih =>
        intro hL
        obtain ⟨vg, hvg⟩ := Part.dom_iff_mem.mp ((hc_upB g).mp (hL g List.mem_cons_self))
        obtain ⟨tg, htg⟩ := Nat.Partrec.Code.evaln_complete.mp hvg
        obtain ⟨t_tl, htl⟩ := ih fun x hx ↦ hL x (List.mem_cons_of_mem g hx)
        refine ⟨max tg t_tl, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact Option.isSome_iff_exists.mpr
            ⟨vg, Nat.Partrec.Code.evaln_mono (le_max_left _ _) htg⟩
        · obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp (htl x hxtl)
          exact Option.isSome_iff_exists.mpr
            ⟨vx, Nat.Partrec.Code.evaln_mono (le_max_right _ _) hvx⟩
    obtain ⟨t_up, ht_up⟩ := hex_tup _ hup_holds
    refine ⟨(max t₀ t_up, j_exp, rList), Or.inr ⟨hd_lt0, ?_, ?_⟩⟩
    · exact Option.isSome_iff_exists.mpr
        ⟨v₀, Nat.Partrec.Code.evaln_mono (le_max_left _ _) ht₀⟩
    · intro g hg
      obtain ⟨vg, hvg⟩ := Option.isSome_iff_exists.mp (ht_up g hg)
      exact Option.isSome_iff_exists.mpr
        ⟨vg, Nat.Partrec.Code.evaln_mono (le_max_right _ _) hvg⟩

/-- **Corollary 11** (general simple c.e. form, `main.tex:505–507`): If there exists a simple
locally universal unital C*-algebra `EB.Algebra` presented by a c.e. presentation `EB`, then every
computably weakly stable finitely c.e. presentation `P` is computable. -/
theorem isComputablePresentation_of_simple_ce_locallyUniversal
    (EB : CEPresentation) (hsimple : IsSimpleCStarAlgebra EB.Algebra)
    (hBU : IsLocallyUniversal EB.Algebra)
    {l m : ℕ} (P : FiniteCEPresentation l m) (hP : IsComputablyWeaklyStable P) :
    IsComputablePresentation P.toPresentation :=
  isComputablePresentation_of_locallyUniversal_of_computablyWeaklyStable hBU EB.toPresentation
    (isComputablePresentation_of_isSimpleCStarAlgebra EB hsimple) P hP

/-- **Corollary 11** (Kirchberg Embedding Conjecture specialization, `main.tex:505–507`): If KEP
holds, then every computably weakly stable finitely c.e. presentation `P` is computable. -/
theorem isComputablePresentation_of_kep (hKEP : KirchbergEmbeddingConjecture)
    {l m : ℕ} (P : FiniteCEPresentation l m) (hP : IsComputablyWeaklyStable P) :
    IsComputablePresentation P.toPresentation :=
  isComputablePresentation_of_locallyUniversal_of_computablyWeaklyStable
    (kirchbergEmbeddingConjecture_iff.mp hKEP)
    (cuntzStandardPresentation 2) isComputablePresentation_cuntzAlgebra_two P hP

end MainTheorem10AndCorollary11


section OrthogonalProjectionsAndIsometries

theorem twoPow_neg_sub_le (a b : ℕ) (h : a ≤ b) :
    (2 : ℝ) ^ (-(b : ℤ)) ≤ (2 : ℝ) ^ (-(a : ℤ)) :=
  zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem norm_isStarProjection_le_one_local {B : Type*} [CStarAlgebra B] {p : B}
    (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  by_cases h0 : ‖p‖ = 0
  · linarith
  · have hsq : ‖p‖ * ‖p‖ = ‖p‖ := by
      rw [← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    linarith [mul_left_cancel₀ h0 (hsq.trans (mul_one _).symm)]

theorem isStarProjection_one_sub_local {B : Type*} [CStarAlgebra B] {p : B}
    (hp : IsStarProjection p) : IsStarProjection (1 - p) := by
  refine ⟨?_, ?_⟩
  · simp only [IsIdempotentElem, sub_mul, mul_sub, mul_one, one_mul, hp.isIdempotentElem.eq]
    abel
  · exact (IsSelfAdjoint.one B).sub hp.isSelfAdjoint

/-- Primitive recursive exponent for simultaneous perturbation of `k + 1` almost-orthogonal
almost-projections summing to `1`. -/
def orthProjExp : ℕ → ℕ → ℕ
  | 0, q => q + 1
  | k + 1, q =>
    let q' := orthProjExp k (q + k + 4)
    2 * (q' + k + 6) + 5

theorem le_orthProjExp : ∀ k q : ℕ, q ≤ orthProjExp k q
  | 0, q => by dsimp [orthProjExp]; omega
  | k + 1, q => by
    dsimp [orthProjExp]
    have := le_orthProjExp k (q + k + 4)
    omega

theorem primrec_orthProjExp (k : ℕ) : Primrec (orthProjExp k) := by
  induction k with
  | zero => exact Primrec.succ
  | succ k ih =>
    dsimp [orthProjExp]
    have hq' : Primrec (fun q : ℕ ↦ orthProjExp k (q + k + 4)) :=
      ih.comp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.id (Primrec.const k))
        (Primrec.const 4))
    have he : Primrec (fun q : ℕ ↦ orthProjExp k (q + k + 4) + k + 6) :=
      Primrec.nat_add.comp (Primrec.nat_add.comp hq' (Primrec.const k)) (Primrec.const 6)
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) he) (Primrec.const 5)

/-- Quantitative simultaneous perturbation of `k + 1` almost-orthogonal almost-projections summing
to `1` in any unital C*-algebra `B`. -/
theorem exists_orthogonal_projections_sum_one_near :
    ∀ (k q : ℕ) {B : Type*} [CStarAlgebra B] (a : Fin (k + 1) → B),
      (∀ s, ‖a s‖ ≤ 2) →
      (∀ s, ‖a s - star (a s)‖ ≤ (2 : ℝ) ^ (-(orthProjExp k q : ℤ))) →
      (∀ s, ‖a s - (a s) ^ 2‖ ≤ (2 : ℝ) ^ (-(orthProjExp k q : ℤ))) →
      (∀ s t, s ≠ t → ‖a s * a t‖ ≤ (2 : ℝ) ^ (-(orthProjExp k q : ℤ))) →
      ‖(∑ s : Fin (k + 1), a s) - 1‖ ≤ (2 : ℝ) ^ (-(orthProjExp k q : ℤ)) →
      ∃ p : Fin (k + 1) → B,
        (∀ s, IsStarProjection (p s)) ∧
        (∀ s t, s ≠ t → p s * p t = 0) ∧
        (∑ s : Fin (k + 1), p s) = 1 ∧
        (∀ s, ‖a s - p s‖ < (2 : ℝ) ^ (-(q : ℤ)))
  | 0, q, B, _, a, _, _, _, _, hsum => by
    have hs0 : ∀ u : Fin (0 + 1), u = 0 := fun u ↦ Fin.ext (by omega)
    refine ⟨fun _ ↦ 1, fun _ ↦ ⟨IsIdempotentElem.one, IsSelfAdjoint.one B⟩,
      fun s t hst ↦ absurd ((hs0 s).trans (hs0 t).symm) hst, by simp, fun s ↦ ?_⟩
    rw [hs0 s]
    have h1 : ‖a 0 - 1‖ ≤ (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)) := by
      simpa [orthProjExp] using hsum
    have hlt : (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(q : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    exact h1.trans_lt hlt
  | k + 1, q, B, _, a, hnorm, hsa, hidem, horth, hsum => by
    let q_rec : ℕ := q + k + 4
    let q' : ℕ := orthProjExp k q_rec
    let e : ℕ := q' + k + 6
    let m : ℕ := 2 * e + 5
    have hm_eq : orthProjExp (k + 1) q = m := rfl
    rw [hm_eq] at hsa hidem horth hsum
    let δ : ℝ := (2 : ℝ) ^ (-(m : ℤ))
    let η : ℝ := (2 : ℝ) ^ (-(e : ℤ))
    have hη0 : 0 < η := by positivity
    have hη1 : η < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by dsimp [e]; omega)
    have hδ0 : 0 < δ := by positivity
    have hδ_apnp : δ < η ^ 2 / 8 := by
      dsimp [δ, η, m]
      have hsq : ((2 : ℝ) ^ (-(e : ℤ))) ^ 2 / 8 = (2 : ℝ) ^ (-((2 * e + 3 : ℕ) : ℤ)) := by
        have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) := by norm_num
        rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), h8,
          ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; omega
      rw [hsq]
      exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
    -- Step 1: Perturb `a (Fin.last (k + 1))` to a star projection `p_last`:
    let lastIdx : Fin (k + 2) := Fin.last (k + 1)
    obtain ⟨p_last, hp_last, hdist_last⟩ :=
      lemma_apnp hη0 hη1 hδ0 hδ_apnp (a lastIdx) (hnorm lastIdx) (hsa lastIdx) (hidem lastIdx)
    let q_comp : B := 1 - p_last
    have hq_comp : IsStarProjection q_comp := isStarProjection_one_sub_local hp_last
    have hp_last_norm : ‖p_last‖ ≤ 1 := norm_isStarProjection_le_one_local hp_last
    have hq_comp_norm : ‖q_comp‖ ≤ 1 := norm_isStarProjection_le_one_local hq_comp
    -- Step 2: Compress `a s.castSucc` (`s : Fin (k + 1)`) to `Corner q_comp hq_comp`:
    let a' (s : Fin (k + 1)) : Corner q_comp hq_comp :=
      Corner.compress q_comp hq_comp (a s.castSucc)
    have hδ_le_η : δ ≤ η := twoPow_neg_sub_le e m (by dsimp [m]; omega)
    have hp_dist' : ‖p_last - a lastIdx‖ ≤ η := by
      rw [norm_sub_rev]; exact hdist_last.le
    have hcomp_diff : ∀ s : Fin (k + 1), ‖a s.castSucc - (a' s).val‖ ≤ 6 * η := by
      intro s
      have hne1 : lastIdx ≠ s.castSucc := (Fin.castSucc_lt_last s).ne'
      have hne2 : s.castSucc ≠ lastIdx := (Fin.castSucc_lt_last s).ne
      have hsplit : a s.castSucc - (a' s).val =
          (p_last - a lastIdx) * a s.castSucc + a lastIdx * a s.castSucc +
            q_comp * (a s.castSucc * (p_last - a lastIdx)) +
            q_comp * (a s.castSucc * a lastIdx) := by
        dsimp [a']
        rw [Corner.val_compress]
        dsimp [q_comp]
        noncomm_ring
      rw [hsplit]
      have ht1 : ‖(p_last - a lastIdx) * a s.castSucc‖ ≤ 2 * η :=
        (norm_mul_le _ _).trans (mul_le_mul hp_dist' (hnorm _) (norm_nonneg _) hη0.le
          |>.trans (by linarith))
      have ht2 : ‖a lastIdx * a s.castSucc‖ ≤ δ := horth _ _ hne1
      have ht3 : ‖q_comp * (a s.castSucc * (p_last - a lastIdx))‖ ≤ 2 * η := by
        calc
          ‖q_comp * (a s.castSucc * (p_last - a lastIdx))‖
              ≤ ‖q_comp‖ * (‖a s.castSucc‖ * ‖p_last - a lastIdx‖) :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * (2 * η) :=
            mul_le_mul hq_comp_norm
              (mul_le_mul (hnorm _) hp_dist' (norm_nonneg _) zero_le_two)
              (by positivity) zero_le_one
          _ = 2 * η := one_mul _
      have ht4 : ‖q_comp * (a s.castSucc * a lastIdx)‖ ≤ δ := by
        calc
          ‖q_comp * (a s.castSucc * a lastIdx)‖ ≤ ‖q_comp‖ * ‖a s.castSucc * a lastIdx‖ :=
            norm_mul_le _ _
          _ ≤ 1 * δ := mul_le_mul hq_comp_norm (horth _ _ hne2) (norm_nonneg _) zero_le_one
          _ = δ := one_mul _
      have htri : ‖(p_last - a lastIdx) * a s.castSucc + a lastIdx * a s.castSucc +
            q_comp * (a s.castSucc * (p_last - a lastIdx)) +
            q_comp * (a s.castSucc * a lastIdx)‖ ≤
          ‖(p_last - a lastIdx) * a s.castSucc‖ + ‖a lastIdx * a s.castSucc‖ +
            ‖q_comp * (a s.castSucc * (p_last - a lastIdx))‖ +
            ‖q_comp * (a s.castSucc * a lastIdx)‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      linarith
    -- Check all hypotheses of `exists_orthogonal_projections_sum_one_near k q_rec` on `a'`:
    have ha'_norm : ∀ s : Fin (k + 1), ‖a' s‖ ≤ 2 := by
      intro s
      change ‖q_comp * a s.castSucc * q_comp‖ ≤ 2
      calc
        ‖q_comp * a s.castSucc * q_comp‖ ≤ ‖q_comp‖ * ‖a s.castSucc‖ * ‖q_comp‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * 2 * 1 :=
          mul_le_mul (mul_le_mul hq_comp_norm (hnorm _) (norm_nonneg _) zero_le_one)
            hq_comp_norm (norm_nonneg _) (by positivity)
        _ = 2 := by ring
    have h32η_le : (6 * (k + 2 : ℝ) + 8) * η ≤ (2 : ℝ) ^ (-(q' : ℤ)) := by
      have hk_pow : 6 * (k + 2 : ℝ) + 8 ≤ (2 : ℝ) ^ (k + 6) := by
        clear * -
        induction k with
        | zero => norm_num
        | succ n ihn =>
          push_cast at ihn ⊢
          rw [show n + 1 + 6 = (n + 6) + 1 by omega, pow_succ]
          linarith
      dsimp [η, e]
      calc
        (6 * (k + 2 : ℝ) + 8) * (2 : ℝ) ^ (-((q' + k + 6 : ℕ) : ℤ))
            ≤ (2 : ℝ) ^ (k + 6) * (2 : ℝ) ^ (-((q' + k + 6 : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_right hk_pow (by positivity)
        _ = (2 : ℝ) ^ (-(q' : ℤ)) := by
          rw [← zpow_natCast (2 : ℝ) (k + 6), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; omega
    have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have ha'_sa : ∀ s : Fin (k + 1), ‖a' s - star (a' s)‖ ≤ (2 : ℝ) ^ (-(q' : ℤ)) := by
      intro s
      change ‖q_comp * a s.castSucc * q_comp - star (q_comp * a s.castSucc * q_comp)‖ ≤ _
      have hst : q_comp * a s.castSucc * q_comp - star (q_comp * a s.castSucc * q_comp) =
          q_comp * (a s.castSucc - star (a s.castSucc)) * q_comp := by
        rw [star_mul, star_mul, hq_comp.isSelfAdjoint.star_eq]
        simp [mul_sub, sub_mul, mul_assoc]
      rw [hst]
      calc
        ‖q_comp * (a s.castSucc - star (a s.castSucc)) * q_comp‖
            ≤ ‖q_comp‖ * ‖a s.castSucc - star (a s.castSucc)‖ * ‖q_comp‖ :=
              (norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * δ * 1 :=
          mul_le_mul (mul_le_mul hq_comp_norm (hsa _) (norm_nonneg _) zero_le_one)
            hq_comp_norm (norm_nonneg _) (by positivity)
        _ ≤ (6 * (k + 2 : ℝ) + 8) * η := by nlinarith [hδ_le_η, hη0]
        _ ≤ (2 : ℝ) ^ (-(q' : ℤ)) := h32η_le
    have ha'_idem : ∀ s : Fin (k + 1), ‖a' s - (a' s) ^ 2‖ ≤ (2 : ℝ) ^ (-(q' : ℤ)) := by
      intro s
      have hval_sq : (a' s - (a' s) ^ 2).val = (a' s).val - ((a' s).val) ^ 2 := by
        rw [sq, sq]; rfl
      change ‖(a' s - (a' s) ^ 2).val‖ ≤ _
      rw [hval_sq]
      have ht2 : ‖a s.castSucc - (a s.castSucc) ^ 2‖ ≤ η := (hidem _).trans hδ_le_η
      have htight : (a' s).val - ((a' s).val) ^ 2 =
          q_comp * (a s.castSucc - (a s.castSucc) ^ 2) * q_comp +
            q_comp * (a s.castSucc * (p_last - a lastIdx)) * a s.castSucc * q_comp +
            q_comp * (a s.castSucc * a lastIdx) * a s.castSucc * q_comp := by
        dsimp [a']
        rw [Corner.val_compress]
        dsimp [q_comp]
        have hq2 : (1 - p_last) * (1 - p_last) = 1 - p_last := hq_comp.isIdempotentElem.eq
        calc
          (1 - p_last) * a s.castSucc * (1 - p_last) -
              ((1 - p_last) * a s.castSucc * (1 - p_last)) ^ 2
              = (1 - p_last) * a s.castSucc * (1 - p_last) -
                  (1 - p_last) * a s.castSucc * ((1 - p_last) * (1 - p_last)) *
                    a s.castSucc * (1 - p_last) := by noncomm_ring
          _ = (1 - p_last) * a s.castSucc * (1 - p_last) -
                (1 - p_last) * a s.castSucc * (1 - p_last) * a s.castSucc * (1 - p_last) := by
              rw [hq2]
          _ = (1 - p_last) * (a s.castSucc - (a s.castSucc) ^ 2) * (1 - p_last) +
                (1 - p_last) * (a s.castSucc * (p_last - a lastIdx)) *
                  a s.castSucc * (1 - p_last) +
                (1 - p_last) * (a s.castSucc * a lastIdx) * a s.castSucc * (1 - p_last) := by
              noncomm_ring
      rw [htight]
      have hs1 : ‖q_comp * (a s.castSucc - (a s.castSucc) ^ 2) * q_comp‖ ≤ η := by
        calc
          ‖q_comp * (a s.castSucc - (a s.castSucc) ^ 2) * q_comp‖
              ≤ ‖q_comp‖ * ‖a s.castSucc - (a s.castSucc) ^ 2‖ * ‖q_comp‖ :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * η * 1 :=
            mul_le_mul (mul_le_mul hq_comp_norm ht2 (norm_nonneg _) zero_le_one)
              hq_comp_norm (norm_nonneg _) (by positivity)
          _ = η := by ring
      have hs2 : ‖q_comp * (a s.castSucc * (p_last - a lastIdx)) * a s.castSucc * q_comp‖ ≤
          4 * η := by
        calc
          ‖q_comp * (a s.castSucc * (p_last - a lastIdx)) * a s.castSucc * q_comp‖
              ≤ ‖q_comp‖ * (‖a s.castSucc‖ * ‖p_last - a lastIdx‖) * ‖a s.castSucc‖ * ‖q_comp‖ :=
                (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                  ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _)
                      (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))
          _ ≤ 1 * (2 * η) * 2 * 1 := by
            have hmid : ‖a s.castSucc‖ * ‖p_last - a lastIdx‖ ≤ 2 * η :=
              mul_le_mul (hnorm _) hp_dist' (norm_nonneg _) zero_le_two
            exact mul_le_mul
              (mul_le_mul (mul_le_mul hq_comp_norm hmid (by positivity) zero_le_one)
                (hnorm _) (norm_nonneg _) (by positivity))
              hq_comp_norm (norm_nonneg _) (by positivity)
          _ = 4 * η := by ring
      have hs3 : ‖q_comp * (a s.castSucc * a lastIdx) * a s.castSucc * q_comp‖ ≤ 2 * η := by
        have horth_s : ‖a s.castSucc * a lastIdx‖ ≤ η :=
          (horth _ _ (Fin.castSucc_lt_last s).ne).trans hδ_le_η
        calc
          ‖q_comp * (a s.castSucc * a lastIdx) * a s.castSucc * q_comp‖
              ≤ ‖q_comp‖ * ‖a s.castSucc * a lastIdx‖ * ‖a s.castSucc‖ * ‖q_comp‖ :=
                (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                  ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                    (norm_nonneg _))) (norm_nonneg _))
          _ ≤ 1 * η * 2 * 1 :=
            mul_le_mul
              (mul_le_mul (mul_le_mul hq_comp_norm horth_s (norm_nonneg _) zero_le_one)
                (hnorm _) (norm_nonneg _) (by positivity))
              hq_comp_norm (norm_nonneg _) (by positivity)
          _ = 2 * η := by ring
      have htri : ‖q_comp * (a s.castSucc - (a s.castSucc) ^ 2) * q_comp +
            q_comp * (a s.castSucc * (p_last - a lastIdx)) * a s.castSucc * q_comp +
            q_comp * (a s.castSucc * a lastIdx) * a s.castSucc * q_comp‖ ≤ 7 * η := by
        refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
        linarith
      exact htri.trans (by nlinarith [h32η_le, hη0, hknn])
    have ha'_orth : ∀ s t : Fin (k + 1), s ≠ t → ‖a' s * a' t‖ ≤ (2 : ℝ) ^ (-(q' : ℤ)) := by
      intro s t hst
      change ‖(a' s).val * (a' t).val‖ ≤ _
      have hne_cast : s.castSucc ≠ t.castSucc := fun h ↦ hst (Fin.castSucc_inj.mp h)
      have htight : (a' s).val * (a' t).val =
          q_comp * (a s.castSucc * a t.castSucc) * q_comp -
            q_comp * (a s.castSucc * (p_last - a lastIdx)) * a t.castSucc * q_comp -
            q_comp * (a s.castSucc * a lastIdx) * a t.castSucc * q_comp := by
        dsimp [a']
        rw [Corner.val_compress, Corner.val_compress]
        dsimp [q_comp]
        have hq2 : (1 - p_last) * (1 - p_last) = 1 - p_last := hq_comp.isIdempotentElem.eq
        calc
          ((1 - p_last) * a s.castSucc * (1 - p_last)) *
              ((1 - p_last) * a t.castSucc * (1 - p_last))
              = (1 - p_last) * a s.castSucc * ((1 - p_last) * (1 - p_last)) *
                  a t.castSucc * (1 - p_last) := by noncomm_ring
          _ = (1 - p_last) * a s.castSucc * (1 - p_last) * a t.castSucc * (1 - p_last) := by
              rw [hq2]
          _ = (1 - p_last) * (a s.castSucc * a t.castSucc) * (1 - p_last) -
                (1 - p_last) * (a s.castSucc * (p_last - a lastIdx)) *
                  a t.castSucc * (1 - p_last) -
                (1 - p_last) * (a s.castSucc * a lastIdx) * a t.castSucc * (1 - p_last) := by
              noncomm_ring
      rw [htight]
      have hs1 : ‖q_comp * (a s.castSucc * a t.castSucc) * q_comp‖ ≤ η := by
        calc
          ‖q_comp * (a s.castSucc * a t.castSucc) * q_comp‖
              ≤ ‖q_comp‖ * ‖a s.castSucc * a t.castSucc‖ * ‖q_comp‖ :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * η * 1 :=
            mul_le_mul
              (mul_le_mul hq_comp_norm ((horth _ _ hne_cast).trans hδ_le_η)
                (norm_nonneg _) zero_le_one)
              hq_comp_norm (norm_nonneg _) (by positivity)
          _ = η := by ring
      have hs2 : ‖q_comp * (a s.castSucc * (p_last - a lastIdx)) * a t.castSucc * q_comp‖ ≤
          4 * η := by
        calc
          ‖q_comp * (a s.castSucc * (p_last - a lastIdx)) * a t.castSucc * q_comp‖
              ≤ ‖q_comp‖ * (‖a s.castSucc‖ * ‖p_last - a lastIdx‖) * ‖a t.castSucc‖ * ‖q_comp‖ :=
                (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                  ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _)
                      (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))
          _ ≤ 1 * (2 * η) * 2 * 1 :=
            mul_le_mul
              (mul_le_mul
                (mul_le_mul hq_comp_norm
                  (mul_le_mul (hnorm _) hp_dist' (norm_nonneg _) zero_le_two)
                  (by positivity) zero_le_one)
                (hnorm _) (norm_nonneg _) (by positivity))
              hq_comp_norm (norm_nonneg _) (by positivity)
          _ = 4 * η := by ring
      have hs3 : ‖q_comp * (a s.castSucc * a lastIdx) * a t.castSucc * q_comp‖ ≤ 2 * η := by
        have horth_s : ‖a s.castSucc * a lastIdx‖ ≤ η :=
          (horth _ _ (Fin.castSucc_lt_last s).ne).trans hδ_le_η
        calc
          ‖q_comp * (a s.castSucc * a lastIdx) * a t.castSucc * q_comp‖
              ≤ ‖q_comp‖ * ‖a s.castSucc * a lastIdx‖ * ‖a t.castSucc‖ * ‖q_comp‖ :=
                (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                  ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                    (norm_nonneg _))) (norm_nonneg _))
          _ ≤ 1 * η * 2 * 1 :=
            mul_le_mul
              (mul_le_mul (mul_le_mul hq_comp_norm horth_s (norm_nonneg _) zero_le_one)
                (hnorm _) (norm_nonneg _) (by positivity))
              hq_comp_norm (norm_nonneg _) (by positivity)
          _ = 2 * η := by ring
      have htri : ‖q_comp * (a s.castSucc * a t.castSucc) * q_comp -
            q_comp * (a s.castSucc * (p_last - a lastIdx)) * a t.castSucc * q_comp -
            q_comp * (a s.castSucc * a lastIdx) * a t.castSucc * q_comp‖ ≤ 7 * η := by
        refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
        linarith
      exact htri.trans (by nlinarith [h32η_le, hη0, hknn])
    have ha'_sum : ‖(∑ s : Fin (k + 1), a' s) - 1‖ ≤ (2 : ℝ) ^ (-(q' : ℤ)) := by
      have hval_sum : (∑ s : Fin (k + 1), a' s).val = ∑ s : Fin (k + 1), (a' s).val := by
        clear * -
        induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction_on with
        | empty => rfl
        | insert x S hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx]
          change (a' x).val + (∑ s ∈ S, a' s).val = _
          rw [ih]
      change ‖(∑ s : Fin (k + 1), a' s).val - q_comp‖ ≤ _
      rw [hval_sum]
      have hsplit : (∑ s : Fin (k + 1), (a' s).val) - q_comp =
          ((∑ s : Fin (k + 1 + 1), a s) - 1) + (p_last - a lastIdx) -
            ∑ s : Fin (k + 1), (a s.castSucc - (a' s).val) := by
        rw [Fin.sum_univ_castSucc (f := a), Finset.sum_sub_distrib]
        dsimp [q_comp, lastIdx]
        abel
      rw [hsplit]
      have hsum_diffs : ‖∑ s : Fin (k + 1), (a s.castSucc - (a' s).val)‖ ≤
          ((k + 1 : ℕ) : ℝ) * (6 * η) := by
        calc
          ‖∑ s : Fin (k + 1), (a s.castSucc - (a' s).val)‖
              ≤ ∑ s : Fin (k + 1), ‖a s.castSucc - (a' s).val‖ := norm_sum_le _ _
          _ ≤ ∑ _s : Fin (k + 1), (6 * η) := Finset.sum_le_sum fun s _ ↦ hcomp_diff s
          _ = ((k + 1 : ℕ) : ℝ) * (6 * η) := by simp
      have htri : ‖((∑ s : Fin (k + 1 + 1), a s) - 1) + (p_last - a lastIdx) -
            ∑ s : Fin (k + 1), (a s.castSucc - (a' s).val)‖ ≤
          δ + η + ((k + 1 : ℕ) : ℝ) * (6 * η) := by
        have h1 := (norm_sub_le (((∑ s : Fin (k + 1 + 1), a s) - 1) + (p_last - a lastIdx))
          (∑ s : Fin (k + 1), (a s.castSucc - (a' s).val))).trans
          (add_le_add (norm_add_le _ _) le_rfl)
        linarith [hsum, hp_dist', hsum_diffs]
      have hle_coeff : δ + η + ((k + 1 : ℕ) : ℝ) * (6 * η) ≤ (6 * (k + 2 : ℝ) + 8) * η := by
        push_cast; nlinarith [hδ_le_η, hη0]
      exact (htri.trans hle_coeff).trans h32η_le
    -- Step 3: Apply induction hypothesis in `Corner q_comp hq_comp`:
    obtain ⟨p', hp'_proj, hp'_orth, hp'_sum, hp'_dist⟩ :=
      exists_orthogonal_projections_sum_one_near k q_rec a' ha'_norm ha'_sa ha'_idem
        ha'_orth ha'_sum
    let p : Fin (k + 2) → B := Fin.snoc (fun s ↦ (p' s).val) p_last
    refine ⟨p, ?_, ?_, ?_, ?_⟩
    · intro s
      refine Fin.lastCases ?_ (fun u ↦ ?_) s
      · simp only [p, Fin.snoc_last]; exact hp_last
      · simp only [p, Fin.snoc_castSucc]
        exact ⟨by
          change (p' u).val * (p' u).val = (p' u).val
          exact congrArg Corner.val (hp'_proj u).isIdempotentElem.eq,
          congrArg Corner.val (hp'_proj u).isSelfAdjoint.star_eq⟩
    · intro s t
      refine Fin.lastCases ?_ (fun u ↦ ?_) s
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun v _ ↦ ?_) t
        simp only [p, Fin.snoc_last, Fin.snoc_castSucc]
        calc
          p_last * (p' v).val = p_last * (q_comp * (p' v).val) := by rw [Corner.mul_left]
          _ = (p_last * (1 - p_last)) * (p' v).val := by simp [q_comp, mul_assoc]
          _ = 0 := by rw [mul_sub, mul_one, hp_last.isIdempotentElem.eq, sub_self, zero_mul]
      · refine Fin.lastCases (fun _ ↦ ?_) (fun v huv ↦ ?_) t
        · simp only [p, Fin.snoc_castSucc, Fin.snoc_last]
          calc
            (p' u).val * p_last = ((p' u).val * q_comp) * p_last := by rw [Corner.mul_right]
            _ = (p' u).val * ((1 - p_last) * p_last) := by simp [q_comp, mul_assoc]
            _ = 0 := by rw [sub_mul, one_mul, hp_last.isIdempotentElem.eq, sub_self, mul_zero]
        · simp only [p, Fin.snoc_castSucc]
          have hne_uv : u ≠ v := fun h ↦ huv (congrArg Fin.castSucc h)
          exact congrArg Corner.val (hp'_orth u v hne_uv)
    · rw [Fin.sum_univ_castSucc]
      simp only [p, Fin.snoc_castSucc, Fin.snoc_last]
      have hval_psum : (∑ u : Fin (k + 1), (p' u).val) = q_comp := by
        have h1 := congrArg Corner.val hp'_sum
        change (∑ u : Fin (k + 1), p' u).val = q_comp at h1
        have h2 : (∑ u : Fin (k + 1), p' u).val = ∑ u : Fin (k + 1), (p' u).val := by
          clear * -
          induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction_on with
          | empty => rfl
          | insert x S hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx]
            change (p' x).val + (∑ u ∈ S, p' u).val = _
            rw [ih]
        rwa [← h2]
      rw [hval_psum]
      dsimp [q_comp]; abel
    · intro s
      refine Fin.lastCases ?_ (fun u ↦ ?_) s
      · simp only [p, Fin.snoc_last]
        have hle_e : q ≤ e := by
          have := le_orthProjExp k q_rec
          dsimp [e, q', q_rec] at *; omega
        exact hdist_last.trans_le (twoPow_neg_sub_le q e hle_e)
      · simp only [p, Fin.snoc_castSucc]
        have h1 : ‖a u.castSucc - (a' u).val‖ ≤ 6 * η := hcomp_diff u
        have h2 : ‖(a' u).val - (p' u).val‖ < (2 : ℝ) ^ (-(q_rec : ℤ)) := hp'_dist u
        have hη_le_qrec : 6 * η ≤ (2 : ℝ) ^ (-(q_rec : ℤ)) := by
          have h6_8 : (6 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
          have hle_exp : q_rec + 3 ≤ e := by
            have := le_orthProjExp k q_rec
            dsimp [e, q'] at *; omega
          calc
            6 * η ≤ (2 : ℝ) ^ 3 * (2 : ℝ) ^ (-((q_rec + 3 : ℕ) : ℤ)) :=
              mul_le_mul h6_8 (twoPow_neg_sub_le (q_rec + 3) e hle_exp) hη0.le (by positivity)
            _ = (2 : ℝ) ^ (-(q_rec : ℤ)) := by
              rw [← zpow_natCast (2 : ℝ) 3, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1
        have hsum_lt : 2 * (2 : ℝ) ^ (-(q_rec : ℤ)) ≤ (2 : ℝ) ^ (-(q : ℤ)) := by
          have hle1 : q + 1 ≤ q_rec := by dsimp [q_rec]; omega
          calc
            2 * (2 : ℝ) ^ (-(q_rec : ℤ))
                ≤ (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)) :=
                  mul_le_mul (by norm_num) (twoPow_neg_sub_le (q + 1) q_rec hle1)
                    (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (-(q : ℤ)) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; omega
        have htri : ‖a u.castSucc - (p' u).val‖ ≤
            ‖a u.castSucc - (a' u).val‖ + ‖(a' u).val - (p' u).val‖ := by
          have : a u.castSucc - (p' u).val =
              (a u.castSucc - (a' u).val) + ((a' u).val - (p' u).val) := by abel
          exact (congrArg norm this).le.trans (norm_add_le _ _)
        linarith

/-- Perturbation of almost-isometries (`‖z* z - 1‖ ≤ δ` with `0 < δ < ε < 1`): produces an exact
isometry `v` (`v* v =
  1`) within `< ε` of `z` (used for the Toeplitz algebra `𝒯`, `main.tex:471`). -/
theorem exists_isometry_near_of_almost_isometry {B : Type*} [CStarAlgebra B] {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδε : δ < ε) (hε1 : ε < 1) (z : B) (hz : ‖star z * z - 1‖ ≤ δ) :
    ∃ v : B, star v * v = 1 ∧ ‖z - v‖ < ε := by
  obtain (_ | _) := subsingleton_or_nontrivial B
  · refine ⟨0, Subsingleton.elim _ _, ?_⟩
    simpa [Subsingleton.elim (z - 0) 0] using lt_trans hδ0 hδε
  let s : B := star z * z
  have hs_sa : IsSelfAdjoint s := IsSelfAdjoint.star_mul_self z
  have hspec : ∀ t ∈ spectrum ℝ s, |t - 1| ≤ δ ∧ 1 - δ ≤ t := by
    intro t ht
    have hcfc_sub : cfc (fun x : ℝ ↦ x - 1) s = s - 1 := by
      have hfun : (fun x : ℝ ↦ x - 1) = (fun x : ℝ ↦ id x - (fun _ : ℝ ↦ (1 : ℝ)) x) := rfl
      rw [hfun, cfc_sub id (fun _ : ℝ ↦ (1 : ℝ)) s continuousOn_id continuousOn_const,
        cfc_id ℝ s hs_sa, cfc_const_one ℝ s]
    have habs : |t - 1| ≤ δ := by
      have hle := norm_apply_le_norm_cfc (fun x : ℝ ↦ x - 1) s ht (by fun_prop) hs_sa
      rw [Real.norm_eq_abs, hcfc_sub] at hle
      exact hle.trans hz
    exact ⟨habs, by linarith [(abs_le.mp habs).1]⟩
  let g : ℝ → ℝ := fun t ↦ (Real.sqrt t)⁻¹
  have hg_cont : ContinuousOn g (spectrum ℝ s) := by
    refine ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn ?_
    intro t ht
    exact (Real.sqrt_pos.mpr (by linarith [(hspec t ht).2])).ne'
  let b : B := cfc g s
  have hb_sa : IsSelfAdjoint b := cfc_predicate g s
  have hbsb : b * s * b = 1 := by
    have hmul_cfc : cfc (fun t : ℝ ↦ (g t * id t) * g t) s = b * s * b := by
      rw [cfc_mul (fun t ↦ g t * id t) g s (hg_cont.mul continuousOn_id) hg_cont,
        cfc_mul g id s hg_cont continuousOn_id, cfc_id ℝ s hs_sa]
    rw [← hmul_cfc]
    calc
      cfc (fun t : ℝ ↦ (g t * id t) * g t) s = cfc (fun _ : ℝ ↦ (1 : ℝ)) s := by
        refine cfc_congr fun t ht ↦ ?_
        have ht_pos : 0 < t := by linarith [(hspec t ht).2]
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
        have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        dsimp [g]; field_simp [hne]; nlinarith [hsq]
      _ = 1 := cfc_const_one ℝ s
  let v : B := z * b
  have hv_isom : star v * v = 1 := by
    calc
      star v * v = b * (star z * (z * b)) := by
        dsimp [v]; rw [star_mul, hb_sa.star_eq]; simp only [mul_assoc]
      _ = b * s * b := by dsimp [s]; simp only [mul_assoc]
      _ = 1 := hbsb
  refine ⟨v, hv_isom, ?_⟩
  have h1mg : ContinuousOn (fun t : ℝ ↦ 1 - g t) (spectrum ℝ s) :=
    continuousOn_const.sub hg_cont
  have h1mb : cfc (fun t : ℝ ↦ 1 - g t) s = 1 - b := by
    have hfun : (fun t : ℝ ↦ 1 - g t) = (fun t : ℝ ↦ (fun _ : ℝ ↦ (1 : ℝ)) t - g t) := rfl
    rw [hfun, cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) g s continuousOn_const hg_cont, cfc_const_one ℝ s]
  have hdiff_sq : ‖z - v‖ ^ 2 = ‖cfc (fun t : ℝ ↦ (1 - g t) * t * (1 - g t)) s‖ := by
    have hc : cfc (fun t : ℝ ↦ ((1 - g t) * id t) * (1 - g t)) s = (1 - b) * s * (1 - b) := by
      rw [cfc_mul (fun t ↦ (1 - g t) * id t) (fun t ↦ 1 - g t) s
            (h1mg.mul continuousOn_id) h1mg,
          cfc_mul (fun t ↦ 1 - g t) id s h1mg continuousOn_id,
          cfc_id ℝ s hs_sa, h1mb]
    calc
      ‖z - v‖ ^ 2 = ‖star (z - v) * (z - v)‖ := by rw [sq, CStarRing.norm_star_mul_self]
      _ = ‖(1 - b) * s * (1 - b)‖ := by
        have hsub : z - v = z * (1 - b) := by simp [v, mul_sub]
        have hstar : star (1 - b) = 1 - b := ((IsSelfAdjoint.one B).sub hb_sa).star_eq
        rw [hsub, star_mul, hstar]; simp [s, mul_assoc]
      _ = ‖cfc (fun t : ℝ ↦ (1 - g t) * t * (1 - g t)) s‖ := by
        rw [← hc]; rfl
  have hε_pos : 0 < ε := lt_trans hδ0 hδε
  have hcfc_lt : ‖cfc (fun t : ℝ ↦ (1 - g t) * t * (1 - g t)) s‖ < ε ^ 2 := by
    refine norm_cfc_lt (sq_pos_of_pos hε_pos) fun t ht ↦ ?_
    obtain ⟨habs, ht_ge⟩ := hspec t ht
    have ht_pos : 0 < t := by linarith
    have hsq_eq : (1 - g t) * t * (1 - g t) = (Real.sqrt t - 1) ^ 2 := by
      have hrt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
      have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      dsimp [g]; field_simp [hne]; nlinarith [hrt]
    rw [Real.norm_eq_abs, hsq_eq, abs_of_nonneg (sq_nonneg _)]
    have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hbound : |Real.sqrt t - 1| ≤ δ := by
      have hprod : (Real.sqrt t - 1) * (Real.sqrt t + 1) = t - 1 := by
        nlinarith [Real.mul_self_sqrt ht_pos.le]
      have habs_prod : |t - 1| = |Real.sqrt t - 1| * (Real.sqrt t + 1) := by
        rw [← hprod, abs_mul, abs_of_pos (a := Real.sqrt t + 1) (by linarith)]
      nlinarith [abs_nonneg (Real.sqrt t - 1)]
    have hlt_ε : |Real.sqrt t - 1| < ε := lt_of_le_of_lt hbound hδε
    nlinarith [abs_nonneg (Real.sqrt t - 1), sq_abs (Real.sqrt t - 1)]
  rw [← hdiff_sq] at hcfc_lt
  nlinarith [norm_nonneg (z - v)]

end OrthogonalProjectionsAndIsometries

end Papers.arxiv_2303_02301
