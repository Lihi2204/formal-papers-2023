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

public import Papers.arxiv_2302_13116.OracleChi
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Pigeonhole-Decomposed Oracle Vertical Formulas (`chiBarFormula`)

This module constructs the pigeonhole-decomposed oracle vertical evaluation formulas
`strictAlpha`, `strictTheta`, `strictChain`, and `chiBarFormula` ($\overline{\chi}_{d, e}$)
from Section 5.4 (`longversion.tex:6351–6460`) of *"The $\mathsf{AC}^0$-Complexity Of Visibly
Pushdown Languages"* (Göller & Grosshans, `arXiv:2302.13116`), proving soundness under arbitrary
sub-matchings (`chiBarFormula_sound`) and completeness on reachable bounded-hill contexts
(`chiBarFormula_complete`).

## Main definitions

* `strictAlpha`, `strictTheta`, `strictChain`, `chiBarFormula`

## Main results

* `strictAlpha_sound`, `strictTheta_sound`, `strictChain_sound`
* `chiBarFormula_sound`, `chiBarFormula_complete`
-/

public section

namespace Papers.arxiv_2302_13116

section OracleChiBarSec

variable {α : Type} [Fintype α] (V : VPAlphabet α) (L : Language α)

/-! ### Pigeonhole-decomposed `strictAlpha`, `strictTheta`, `strictChain`, `chiBarFormula` -/

/-- Strict-interior `m`-step gap formula `strictAlpha ηPrev m f (u, u', v', v)` evaluating
`(strictLeft w u u', strictRight w v' v)` via `m` matched pivot steps (`longversion.tex:6400`). -/
noncomputable def strictAlpha {ι : Type*} [Fintype (SyntacticR V L)]
    [DecidableEq (SyntacticR V L)] [Fintype (syntacticExtAlgebra V L).O]
    [DecidableEq (syntacticExtAlgebra V L).O]
    (ηPrev : SyntacticR V L → OracleFOFormula α ι 2) :
    ℕ → (syntacticExtAlgebra V L).O → OracleFOFormula α ι 4
  | 0, f =>
      if f = 1 then
        OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.eqOfAdd 0 1))
          (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 1 2))
            (OracleFOFormula.ofWordFO (WordFOFormula.eqOfAdd 2 3)))
      else .falsum
  | m + 1, f =>
      .ex (.ex (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 0 4))
        (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 4 1))
          (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 1 2))
            (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 2 5))
              (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 5 3))
                (OracleFOFormula.and (.matchRel 4 5)
                  (OracleFOFormula.listOr
                    (Finset.univ.toList.flatMap fun rL : SyntacticR V L =>
                      Finset.univ.toList.flatMap fun rR : SyntacticR V L =>
                        Finset.univ.toList.flatMap fun a : α =>
                          Finset.univ.toList.flatMap fun b : α =>
                            Finset.univ.toList.filterMap fun f' : (syntacticExtAlgebra V L).O =>
                              if ha : V.IsCall a then
                                if hb : V.IsRet b then
                                  if (syntacticExtAlgebra V L).leftMulElem rL *
                                      (syntacticExtAlgebra V L).rightMulElem rR *
                                      (syntacticHom V L).toFunO (Context.ofCallRet ha hb) * f' = f
                                  then
                                    some (OracleFOFormula.and (.letter a 4)
                                      (OracleFOFormula.and (.letter b 5)
                                        (OracleFOFormula.and
                                          (oracleOpenEvalFormula V L ηPrev rL 0 4)
                                          (OracleFOFormula.and
                                            (oracleOpenEvalFormula V L ηPrev rR 5 3)
                                            ((strictAlpha ηPrev m f').rename ![4, 1, 2, 5])))))
                                  else none
                                else none
                              else none)))))))))

theorem strictAlpha_sound {ι : Type*} [Fintype (SyntacticR V L)]
    [DecidableEq (SyntacticR V L)] [Fintype (syntacticExtAlgebra V L).O]
    [DecidableEq (syntacticExtAlgebra V L).O]
    {ηPrev : SyntacticR V L → OracleFOFormula α ι 2}
    {w : List α} {M : Fin w.length → Fin w.length → Prop} {O : ι → Language (Option α)}
    (_hM_sub : ∀ p q, M p q → matchingRel V w p q)
    (hη_sound : ∀ (a b : Fin w.length) (r : SyntacticR V L),
      (ηPrev r).Realize (fun k : Fin w.length => w[k]) M O ![a, b] →
        ∃ (_ : a.val ≤ b.val) (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
          (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r)
    (m : ℕ) :
    ∀ (f : (syntacticExtAlgebra V L).O) (u u' v' v : Fin w.length),
      (strictAlpha V L ηPrev m f).Realize (fun k : Fin w.length => w[k]) M O ![u, u', v', v] →
        ∃ (_ : u.val ≤ u'.val) (_ : u'.val < v'.val) (_ : v'.val ≤ v.val)
          (hwm : WellMatched V (strictLeft w u u' ++ strictRight w v' v)),
          (syntacticHom V L).toFunO ⟨strictLeft w u u', strictRight w v' v, hwm⟩ = f := by
  induction m with
  | zero =>
    intro f u u' v' v hr
    simp only [strictAlpha] at hr
    split_ifs at hr with hf1
    · subst hf1
      simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_ofWordFO,
        WordFOFormula.realize_eqOfAdd, WordFOFormula.realize_ltOfAdd, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hr
      obtain ⟨huu', hu'v', hv'v⟩ := hr
      subst huu'; subst hv'v
      have hwm : WellMatched V (strictLeft w u u ++ strictRight w v' v') := by
        rw [strictLeft_self, strictRight_self]; exact .nil
      refine ⟨le_rfl, hu'v', le_rfl, hwm, ?_⟩
      have h1 : (⟨strictLeft w u u, strictRight w v' v', hwm⟩ : Context V) = 1 :=
        Context.ext (strictLeft_self w u) (strictRight_self w v')
      rw [h1, map_one]
    · exact False.elim hr
  | succ m ih =>
    intro f u u' v' v hr
    simp only [strictAlpha,
      OracleFOFormula.realize_matchRel,
          OracleFOFormula.realize_ex, OracleFOFormula.realize_and,
      OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_ltOfAdd,
      WordFOFormula.realize_leOfAdd, OracleFOFormula.realize_listOr, List.mem_flatMap,
      List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and] at hr
    obtain ⟨a, b, hua, hau', hu'v', hv'b, hbv, hMab, _, ⟨rL, rR, ca, cb, f', hopt⟩, hbody⟩ := hr
    split_ifs at hopt with ha hb hfeq
    injection hopt with hform; subst hform
    simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_letter,
      realize_oracleOpenEvalFormula, OracleFOFormula.realize_rename] at hbody
    have hs0 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 0 = u := rfl
    have hs1 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 1 = u' := rfl
    have hs2 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 2 = v' := rfl
    have hs3 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 3 = v := rfl
    have hs4 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 4 = a := rfl
    have hs5 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 5 = b := rfl
    rw [hs0, hs4] at hua; rw [hs4, hs1] at hau'; rw [hs1, hs2] at hu'v'
    rw [hs2, hs5] at hv'b; rw [hs5, hs3] at hbv
    have hcomp : Fin.snoc (Fin.snoc ![u, u', v', v] a) b ∘ ![4, 1, 2, 5] = ![a, u', v', b] := by
      funext k; fin_cases k <;> rfl
    rw [hs0, hs3, hs4, hs5, hcomp] at hbody
    obtain ⟨hwa, hwb, hL_ev, hR_ev, hrec⟩ := hbody
    obtain ⟨_, _, _, hwm_rec, hev_rec⟩ := ih f' a u' v' b hrec
    have hL : ∃ hwmL : WellMatched V ((w.drop (u.val + 1)).take (a.val - u.val - 1)),
        (syntacticHom V L).toFunR ⟨_, hwmL⟩ = rL := by
      rcases hL_ev with ⟨rfl, hadj⟩ | ⟨a', b', ha', hb', hle', hη'⟩
      · have hnil : (w.drop (u.val + 1)).take (a.val - u.val - 1) = [] := by
          rw [show a.val - u.val - 1 = 0 by omega, List.take_zero]
        refine ⟨hnil ▸ .nil, ?_⟩
        rw [show (⟨_, hnil ▸ .nil⟩ : WellMatchedWord V) = 1 from WellMatchedWord.ext hnil, map_one]
      · obtain ⟨_, hwm', hev'⟩ := hη_sound a' b' rL hη'
        have heq_sl : (w.drop (u.val + 1)).take (a.val - u.val - 1) =
            (w.drop a'.val).take (b'.val - a'.val + 1) := by rw [ha']; congr 1; omega
        refine ⟨heq_sl.symm ▸ hwm', ?_⟩
        rw [show (⟨_, heq_sl.symm ▸ hwm'⟩ : WellMatchedWord V) = ⟨_, hwm'⟩ from
          WellMatchedWord.ext heq_sl]
        exact hev'
    have hR : ∃ hwmR : WellMatched V ((w.drop (b.val + 1)).take (v.val - b.val - 1)),
        (syntacticHom V L).toFunR ⟨_, hwmR⟩ = rR := by
      rcases hR_ev with ⟨rfl, hadj⟩ | ⟨a', b', ha', hb', hle', hη'⟩
      · have hnil : (w.drop (b.val + 1)).take (v.val - b.val - 1) = [] := by
          rw [show v.val - b.val - 1 = 0 by omega, List.take_zero]
        refine ⟨hnil ▸ .nil, ?_⟩
        rw [show (⟨_, hnil ▸ .nil⟩ : WellMatchedWord V) = 1 from WellMatchedWord.ext hnil, map_one]
      · obtain ⟨_, hwm', hev'⟩ := hη_sound a' b' rR hη'
        have heq_sl : (w.drop (b.val + 1)).take (v.val - b.val - 1) =
            (w.drop a'.val).take (b'.val - a'.val + 1) := by rw [ha']; congr 1; omega
        refine ⟨heq_sl.symm ▸ hwm', ?_⟩
        rw [show (⟨_, heq_sl.symm ▸ hwm'⟩ : WellMatchedWord V) = ⟨_, hwm'⟩ from
          WellMatchedWord.ext heq_sl]
        exact hev'
    obtain ⟨hwmL, hevL⟩ := hL
    obtain ⟨hwmR, hevR⟩ := hR
    let cTot : Context V :=
      Context.ofPair ⟨_, hwmL⟩ ⟨_, hwmR⟩ * Context.ofCallRet ha hb *
        ⟨strictLeft w a u', strictRight w v' b, hwm_rec⟩
    have hcTotL : cTot.left = strictLeft w u u' := by
      simp only [cTot, Context.mul_left, Context.ofPair_left,
        Context.ofCallRet_left]
      rw [← hwa, ← strictLeft_step w hua, strictLeft_append w (le_of_lt hua) hau']
    have hcTotR : cTot.right = strictRight w v' v := by
      simp only [cTot, Context.mul_right, Context.ofPair_right,
        Context.ofCallRet_right]
      rw [← hwb, ← strictRight_step w hbv, strictRight_append w hv'b (le_of_lt hbv)]
    have hwm_tot : WellMatched V (strictLeft w u u' ++ strictRight w v' v) :=
      hcTotL ▸ hcTotR ▸ cTot.wellMatched
    refine ⟨by omega, hu'v', by omega, hwm_tot, ?_⟩
    have hEqC : (⟨strictLeft w u u', strictRight w v' v, hwm_tot⟩ : Context V) = cTot :=
      Context.ext hcTotL.symm hcTotR.symm
    rw [hEqC, ← hfeq, ← hevL, ← hevR, ← hev_rec]
    simp only [cTot, Context.ofPair_eq_mul, map_mul, (syntacticHom V L).map_leftMul,
      (syntacticHom V L).map_rightMul]

/-- Strict-interior repetitive jump formula $\theta_{d, e_p}(u, u', v', v)$
(`longversion.tex:6351`):
uses `.oracle4` when $e_p \in \mathcal{Z}$ and `oracleChiFormula` after peeling the leading hill
pair when $e_p \notin \mathcal{Z}$ is $\varphi_L(L)$-reachable. -/
noncomputable def strictTheta [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [Fintype (syntacticExtAlgebra V L).O] [DecidableEq (syntacticExtAlgebra V L).O]
    (vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0)
    (ηPrev : SyntacticR V L → OracleFOFormula α (NonSyncReachableO V L) 2)
    (e_p : (syntacticExtAlgebra V L).O) :
    OracleFOFormula α (NonSyncReachableO V L) 4 := by
  classical
  exact if hr : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e_p then
    if hls : IsLengthSynchronousSet (stabCtx (syntacticHom V L) e_p) then
      OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 0 1))
        (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 1 2))
          (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 2 3))
            (OracleFOFormula.and (.matchRel 1 2)
              (.ex (.ex (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 0 4))
                (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 4 1))
                  (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 2 5))
                    (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 5 3))
                      (OracleFOFormula.and (.matchRel 4 5)
                        (OracleFOFormula.listOr
                          (Finset.univ.toList.flatMap fun rL : SyntacticR V L =>
                            Finset.univ.toList.flatMap fun rR : SyntacticR V L =>
                              Finset.univ.toList.filterMap fun e' : (syntacticExtAlgebra V L).O =>
                                if e_p * ((syntacticExtAlgebra V L).leftMulElem rL *
                                    (syntacticExtAlgebra V L).rightMulElem rR * e') = e_p then
                                  some (OracleFOFormula.and
                                    (oracleOpenEvalFormula V L ηPrev rL 0 4)
                                    (OracleFOFormula.and
                                      (oracleOpenEvalFormula V L ηPrev rR 5 3)
                                      ((oracleChiFormula V L vForm ηPrev e').rename ![4, 1, 2, 5])))
                                else none))))))))))))
    else
      OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 0 1))
        (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 1 2))
          (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 2 3))
            (OracleFOFormula.and (.matchRel 1 2)
              (.ex (.ex (OracleFOFormula.and
                (OracleFOFormula.ofWordFO (WordFOFormula.succOfAdd 0 4))
                (OracleFOFormula.and
                  (OracleFOFormula.ofWordFO (WordFOFormula.succOfAdd 5 3))
                  (.oracle4 ⟨e_p, hr, hls⟩ 4 1 2 5))))))))
  else .falsum

theorem strictTheta_sound [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [Fintype (syntacticExtAlgebra V L).O] [DecidableEq (syntacticExtAlgebra V L).O]
    {vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0}
    (hv_ok : ∀ e : (syntacticExtAlgebra V L).O, IsVertSyncO V L e →
      (vForm e).IsFOPlus ∧ (vForm e).language = evalVertLang V L e)
    {ηPrev : SyntacticR V L → OracleFOFormula α (NonSyncReachableO V L) 2}
    {w : List α} {M : Fin w.length → Fin w.length → Prop}
    (hM_sub : ∀ p q, M p q → matchingRel V w p q)
    (hη_sound : ∀ (a b : Fin w.length) (r : SyntacticR V L),
      (ηPrev r).Realize (fun k : Fin w.length => w[k]) M (fun z => langMe V L z.1) ![a, b] →
        ∃ (_ : a.val ≤ b.val) (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
          (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r)
    (e_p : (syntacticExtAlgebra V L).O) (u u' v' v : Fin w.length)
    (hr : (strictTheta V L vForm ηPrev e_p).Realize (fun k : Fin w.length => w[k]) M
      (fun z => langMe V L z.1) ![u, u', v', v]) :
    ∃ (_ : u.val < u'.val) (_ : u'.val < v'.val) (_ : v'.val < v.val)
      (hwm : WellMatched V (strictLeft w u u' ++ strictRight w v' v)),
      e_p * (syntacticHom V L).toFunO ⟨strictLeft w u u', strictRight w v' v, hwm⟩ = e_p := by
  let O : NonSyncReachableO V L → Language (Option α) := fun z => langMe V L z.1
  change (strictTheta V L vForm ηPrev e_p).Realize (fun k => w[k]) M O ![u, u', v', v] at hr
  unfold strictTheta at hr
  split_ifs at hr with hreach hls
  · simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_ofWordFO,
      WordFOFormula.realize_ltOfAdd,
        OracleFOFormula.realize_matchRel,
            OracleFOFormula.realize_ex, WordFOFormula.realize_leOfAdd,
      OracleFOFormula.realize_listOr, List.mem_flatMap, List.mem_filterMap, Finset.mem_toList,
      Finset.mem_univ, true_and, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr
    obtain ⟨huu', hu'v', hv'v, hMu'v', a, b, hua, hau', hv'b, hbv, hMab,
      _, ⟨rL, rR, e', hopt⟩, hbody⟩ := hr
    split_ifs at hopt with hstab
    injection hopt with hform; subst hform
    simp only [OracleFOFormula.realize_and, realize_oracleOpenEvalFormula,
      OracleFOFormula.realize_rename] at hbody
    have hs0 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 0 = u := rfl
    have hs1 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 1 = u' := rfl
    have hs2 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 2 = v' := rfl
    have hs3 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 3 = v := rfl
    have hs4 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 4 = a := rfl
    have hs5 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 5 = b := rfl
    rw [hs0, hs4] at hua; rw [hs4, hs1] at hau'; rw [hs2, hs5] at hv'b; rw [hs5, hs3] at hbv
    have hcomp : Fin.snoc (Fin.snoc ![u, u', v', v] a) b ∘ ![4, 1, 2, 5] = ![a, u', v', b] := by
      funext k; fin_cases k <;> rfl
    rw [hs0, hs3, hs4, hs5, hcomp] at hbody
    obtain ⟨hL_ev, hR_ev, hchi_r⟩ := hbody
    have hsync : IsVertSyncO V L e' := isVertSyncO_of_stabCtx hls hstab
    obtain ⟨hv_fo, hv_lang⟩ := hv_ok e' hsync
    obtain ⟨_, _, _, _, _, hwm_sub, hev_sub⟩ :=
      oracleChiFormula_sound V L hv_fo hv_lang hM_sub hη_sound a u' v' b hchi_r
    have hL : ∃ hwmL : WellMatched V ((w.drop (u.val + 1)).take (a.val - u.val - 1)),
        (syntacticHom V L).toFunR ⟨_, hwmL⟩ = rL := by
      rcases hL_ev with ⟨rfl, hadj⟩ | ⟨a', b', ha', hb', hle', hη'⟩
      · have hnil : (w.drop (u.val + 1)).take (a.val - u.val - 1) = [] := by
          rw [show a.val - u.val - 1 = 0 by omega, List.take_zero]
        refine ⟨hnil ▸ .nil, ?_⟩
        rw [show (⟨_, hnil ▸ .nil⟩ : WellMatchedWord V) = 1 from WellMatchedWord.ext hnil, map_one]
      · obtain ⟨_, hwm', hev'⟩ := hη_sound a' b' rL hη'
        have heq_sl : (w.drop (u.val + 1)).take (a.val - u.val - 1) =
            (w.drop a'.val).take (b'.val - a'.val + 1) := by rw [ha']; congr 1; omega
        refine ⟨heq_sl.symm ▸ hwm', ?_⟩
        rw [show (⟨_, heq_sl.symm ▸ hwm'⟩ : WellMatchedWord V) = ⟨_, hwm'⟩ from
          WellMatchedWord.ext heq_sl]
        exact hev'
    have hR : ∃ hwmR : WellMatched V ((w.drop (b.val + 1)).take (v.val - b.val - 1)),
        (syntacticHom V L).toFunR ⟨_, hwmR⟩ = rR := by
      rcases hR_ev with ⟨rfl, hadj⟩ | ⟨a', b', ha', hb', hle', hη'⟩
      · have hnil : (w.drop (b.val + 1)).take (v.val - b.val - 1) = [] := by
          rw [show v.val - b.val - 1 = 0 by omega, List.take_zero]
        refine ⟨hnil ▸ .nil, ?_⟩
        rw [show (⟨_, hnil ▸ .nil⟩ : WellMatchedWord V) = 1 from WellMatchedWord.ext hnil, map_one]
      · obtain ⟨_, hwm', hev'⟩ := hη_sound a' b' rR hη'
        have heq_sl : (w.drop (b.val + 1)).take (v.val - b.val - 1) =
            (w.drop a'.val).take (b'.val - a'.val + 1) := by rw [ha']; congr 1; omega
        refine ⟨heq_sl.symm ▸ hwm', ?_⟩
        rw [show (⟨_, heq_sl.symm ▸ hwm'⟩ : WellMatchedWord V) = ⟨_, hwm'⟩ from
          WellMatchedWord.ext heq_sl]
        exact hev'
    obtain ⟨hwmL, hevL⟩ := hL
    obtain ⟨hwmR, hevR⟩ := hR
    let cTot : Context V := Context.ofPair ⟨_, hwmL⟩ ⟨_, hwmR⟩ * ⟨_, _, hwm_sub⟩
    have hcTotL : cTot.left = strictLeft w u u' := by
      simp only [cTot, Context.mul_left, Context.ofPair_left]
      have hc := slice_concat_ub w (a := u.val + 1) (b := a.val) (c := u'.val + 1)
        (by omega) (by omega) u'.isLt
      simpa only [strictLeft_eq, show a.val - (u.val + 1) = a.val - u.val - 1 by omega,
        show u'.val + 1 - a.val = u'.val - a.val + 1 by omega,
        show u'.val + 1 - (u.val + 1) = u'.val - u.val by omega] using hc.symm
    have hcTotR : cTot.right = strictRight w v' v := by
      simp only [cTot, Context.mul_right, Context.ofPair_right]
      have hc := slice_concat_ub w (a := v'.val) (b := b.val + 1) (c := v.val)
        (by omega) (by omega) (le_of_lt v.isLt)
      simpa only [strictRight_eq, show b.val + 1 - v'.val = b.val - v'.val + 1 by omega,
        show v.val - (b.val + 1) = v.val - b.val - 1 by omega] using hc.symm
    have hwm_tot : WellMatched V (strictLeft w u u' ++ strictRight w v' v) :=
      hcTotL ▸ hcTotR ▸ cTot.wellMatched
    refine ⟨huu', hu'v', hv'v, hwm_tot, ?_⟩
    have hEqC : (⟨strictLeft w u u', strictRight w v' v, hwm_tot⟩ : Context V) = cTot :=
      Context.ext hcTotL.symm hcTotR.symm
    rw [hEqC]
    have hmul : (syntacticHom V L).toFunO cTot =
        (syntacticExtAlgebra V L).leftMulElem rL * (syntacticExtAlgebra V L).rightMulElem rR * e' :=
      by
      simp only [cTot, Context.ofPair_eq_mul, map_mul, hev_sub, ← hevL, ← hevR,
        (syntacticHom V L).map_leftMul, (syntacticHom V L).map_rightMul]
    rw [hmul, hstab]
  · simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_ofWordFO,
      WordFOFormula.realize_ltOfAdd,
        OracleFOFormula.realize_matchRel,
          OracleFOFormula.realize_oracle4,
            OracleFOFormula.realize_ex,
              WordFOFormula.realize_succOfAdd,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr
    obtain ⟨huu', hu'v', hv'v, _, a, b, ha, hb, _, _, _, hc_mem⟩ := hr
    have hofFn : List.ofFn (fun k : Fin w.length => w[k]) = w :=
      List.ext_getElem (by simp) fun t _ _ => by simp
    have hs4 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 4 = a := rfl
    have hs5 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 5 = b := rfl
    have hs1 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 1 = u' := rfl
    have hs2 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 2 = v' := rfl
    have hs0 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 0 = u := rfl
    have hs3 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![u, u', v', v] a) b 3 = v := rfl
    rw [hs0, hs4] at ha
    rw [hs5, hs3] at hb
    rw [hs4, hs1, hs2, hs5, hofFn] at hc_mem
    obtain ⟨c, hc_eq, _, hstab⟩ := hc_mem
    have hL_sl : (w.drop a.val).take (u'.val - a.val + 1) = strictLeft w u u' := by
      simp only [strictLeft_eq, ha]; congr 1; omega
    have hR_sl : (w.drop v'.val).take (b.val - v'.val + 1) = strictRight w v' v := by
      simp only [strictRight_eq]; congr 1; omega
    rw [hL_sl, hR_sl] at hc_eq
    have hlen_L : (strictLeft w u u').length = c.left.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hg := congrArg (fun l => l[(strictLeft w u u').length]?) hc_eq
        have hl : ((strictLeft w u u').map some ++ [none] ++
            (strictRight w v' v).map some)[(strictLeft w u u').length]? = some none := by
          rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
        have hr' : (c.left.map some ++ [none] ++
            c.right.map some)[(strictLeft w u u').length]? =
            some (some c.left[(strictLeft w u u').length]) := by
          rw [List.append_assoc,
            List.getElem?_append_left (by rw [List.length_map]; exact hlt),
            List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl
        rw [hl, hr'] at hg; cases hg
      · have hg := congrArg (fun l => l[c.left.length]?) hc_eq
        have hl : ((strictLeft w u u').map some ++ [none] ++
            (strictRight w v' v).map some)[c.left.length]? =
            some (some (strictLeft w u u')[c.left.length]) := by
          rw [List.append_assoc,
            List.getElem?_append_left (by rw [List.length_map]; exact hgt),
            List.getElem?_map, List.getElem?_eq_getElem hgt]; rfl
        have hr' : (c.left.map some ++ [none] ++ c.right.map some)[c.left.length]? = some none := by
          rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
        rw [hl, hr'] at hg; cases hg
    rw [List.append_assoc, List.append_assoc] at hc_eq
    have ⟨h1, h2⟩ := List.append_inj hc_eq (by rw [List.length_map, List.length_map]; exact hlen_L)
    have hLeq : strictLeft w u u' = c.left :=
      List.map_injective_iff.mpr (Option.some_injective α) h1
    have hReq : strictRight w v' v = c.right :=
      List.map_injective_iff.mpr (Option.some_injective α) (List.cons.inj h2).2
    have hwm_tot : WellMatched V (strictLeft w u u' ++ strictRight w v' v) :=
      hLeq ▸ hReq ▸ c.wellMatched
    refine ⟨huu', hu'v', hv'v, hwm_tot, ?_⟩
    have hEqC : (⟨strictLeft w u u', strictRight w v' v, hwm_tot⟩ : Context V) = c :=
      Context.ext hLeq hReq
    rw [hEqC]; exact hstab
  · exact False.elim hr

/-- Recursive pigeonhole chain formula `strictChain q budget curE targetE (u, u', v', v)`
combining `q + 1` bounded gaps (`strictAlpha`) interleaved with `q` repetitive jumps
(`strictTheta`), matching `longversion.tex:6440–6460`. -/
noncomputable def strictChain [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [Fintype (syntacticExtAlgebra V L).O] [DecidableEq (syntacticExtAlgebra V L).O]
    (vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0)
    (ηPrev : SyntacticR V L → OracleFOFormula α (NonSyncReachableO V L) 2) :
    ℕ → ℕ → (syntacticExtAlgebra V L).O → (syntacticExtAlgebra V L).O →
      OracleFOFormula α (NonSyncReachableO V L) 4
  | 0, budget, curE, targetE =>
      OracleFOFormula.listOr
        ((List.range (budget + 1)).flatMap fun m =>
          Finset.univ.toList.filterMap fun f : (syntacticExtAlgebra V L).O =>
            if curE * f = targetE then some (strictAlpha V L ηPrev m f) else none)
  | q + 1, budget, curE, targetE =>
      OracleFOFormula.listOr
        ((List.range (budget + 1)).flatMap fun m =>
          Finset.univ.toList.map fun f : (syntacticExtAlgebra V L).O =>
            .ex (.ex (.ex (.ex
              (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 0 4))
                (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 4 6))
                  (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 6 1))
                    (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 1 2))
                      (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 2 7))
                        (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 7 5))
                          (OracleFOFormula.and
                            (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 5 3))
                            (OracleFOFormula.and (.matchRel 4 5)
                              (OracleFOFormula.and (.matchRel 6 7)
                                (OracleFOFormula.and
                                  ((strictAlpha V L ηPrev m f).rename ![0, 4, 5, 3])
                                  (OracleFOFormula.and
                                    ((strictTheta V L vForm ηPrev (curE * f)).rename ![4, 6, 7, 5])
                                    ((strictChain vForm ηPrev q (budget - m)
                                        (curE * f) targetE).rename ![6, 1, 2, 7]))))))))))))))))

theorem strictChain_sound [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [Fintype (syntacticExtAlgebra V L).O] [DecidableEq (syntacticExtAlgebra V L).O]
    {vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0}
    (hv_ok : ∀ e : (syntacticExtAlgebra V L).O, IsVertSyncO V L e →
      (vForm e).IsFOPlus ∧ (vForm e).language = evalVertLang V L e)
    {ηPrev : SyntacticR V L → OracleFOFormula α (NonSyncReachableO V L) 2}
    {w : List α} {M : Fin w.length → Fin w.length → Prop}
    (hM_sub : ∀ p q, M p q → matchingRel V w p q)
    (hη_sound : ∀ (a b : Fin w.length) (r : SyntacticR V L),
      (ηPrev r).Realize (fun k : Fin w.length => w[k]) M (fun z => langMe V L z.1) ![a, b] →
        ∃ (_ : a.val ≤ b.val) (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
          (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r)
    (q : ℕ) :
    ∀ (budget : ℕ) (curE targetE : (syntacticExtAlgebra V L).O) (u u' v' v : Fin w.length),
      (strictChain V L vForm ηPrev q budget curE targetE).Realize
        (fun k : Fin w.length => w[k]) M (fun z => langMe V L z.1) ![u, u', v', v] →
        ∃ (_ : u.val ≤ u'.val) (_ : u'.val < v'.val) (_ : v'.val ≤ v.val)
          (hwm : WellMatched V (strictLeft w u u' ++ strictRight w v' v)),
          curE * (syntacticHom V L).toFunO ⟨strictLeft w u u', strictRight w v' v, hwm⟩ =
            targetE := by
  induction q with
  | zero =>
    intro budget curE targetE u u' v' v hr
    simp only [strictChain, OracleFOFormula.realize_listOr, List.mem_flatMap, List.mem_filterMap,
      List.mem_range, Finset.mem_toList, Finset.mem_univ, true_and] at hr
    obtain ⟨_, ⟨m, _, f, hopt⟩, hα⟩ := hr
    split_ifs at hopt with hmul
    injection hopt with hform; subst hform
    obtain ⟨h1, h2, h3, hwm, hev⟩ := strictAlpha_sound V L hM_sub hη_sound m f u u' v' v hα
    exact ⟨h1, h2, h3, hwm, by rw [hev, hmul]⟩
  | succ q ih =>
    intro budget curE targetE u u' v' v hr
    simp only [strictChain, OracleFOFormula.realize_listOr, List.mem_flatMap, List.mem_map,
      List.mem_range, Finset.mem_toList, Finset.mem_univ, true_and] at hr
    obtain ⟨_, ⟨m, _, f, rfl⟩, hbody⟩ := hr
    simp only [
      OracleFOFormula.realize_matchRel,
          OracleFOFormula.realize_ex, OracleFOFormula.realize_and,
      OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_leOfAdd,
      WordFOFormula.realize_ltOfAdd, OracleFOFormula.realize_rename] at hbody
    obtain ⟨a, b, c, d, hua, hac, hcu', hu'v', hv'd, hdb, hbv, _, _, hα, hθ, hch⟩ := hbody
    have hs0 : Fin.snoc (α := fun _ => Fin w.length)
        (Fin.snoc (Fin.snoc (Fin.snoc ![u, u', v', v] a) b) c) d 0 = u := rfl
    have hs1 : Fin.snoc (α := fun _ => Fin w.length)
        (Fin.snoc (Fin.snoc (Fin.snoc ![u, u', v', v] a) b) c) d 1 = u' := rfl
    have hs2 : Fin.snoc (α := fun _ => Fin w.length)
        (Fin.snoc (Fin.snoc (Fin.snoc ![u, u', v', v] a) b) c) d 2 = v' := rfl
    have hs3 : Fin.snoc (α := fun _ => Fin w.length)
        (Fin.snoc (Fin.snoc (Fin.snoc ![u, u', v', v] a) b) c) d 3 = v := rfl
    have hs4 : Fin.snoc (α := fun _ => Fin w.length)
        (Fin.snoc (Fin.snoc (Fin.snoc ![u, u', v', v] a) b) c) d 4 = a := rfl
    have hs5 : Fin.snoc (α := fun _ => Fin w.length)
        (Fin.snoc (Fin.snoc (Fin.snoc ![u, u', v', v] a) b) c) d 5 = b := rfl
    have hs6 : Fin.snoc (α := fun _ => Fin w.length)
        (Fin.snoc (Fin.snoc (Fin.snoc ![u, u', v', v] a) b) c) d 6 = c := rfl
    have hs7 : Fin.snoc (α := fun _ => Fin w.length)
        (Fin.snoc (Fin.snoc (Fin.snoc ![u, u', v', v] a) b) c) d 7 = d := rfl
    rw [hs0, hs4] at hua; rw [hs4, hs6] at hac; rw [hs6, hs1] at hcu'
    rw [hs1, hs2] at hu'v'; rw [hs2, hs7] at hv'd; rw [hs7, hs5] at hdb; rw [hs5, hs3] at hbv
    have hc1 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![u, u', v', v] a) b) c) d ∘ ![0, 4, 5, 3] =
        ![u, a, b, v] := by funext k; fin_cases k <;> rfl
    have hc2 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![u, u', v', v] a) b) c) d ∘ ![4, 6, 7, 5] =
        ![a, c, d, b] := by funext k; fin_cases k <;> rfl
    have hc3 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![u, u', v', v] a) b) c) d ∘ ![6, 1, 2, 7] =
        ![c, u', v', d] := by funext k; fin_cases k <;> rfl
    rw [hc1] at hα; rw [hc2] at hθ; rw [hc3] at hch
    obtain ⟨_, _, _, hwm1, hev1⟩ := strictAlpha_sound V L hM_sub hη_sound m f u a b v hα
    obtain ⟨_, _, _, hwm2, hev2⟩ := strictTheta_sound V L hv_ok hM_sub hη_sound (curE * f)
      a c d b hθ
    obtain ⟨_, _, _, hwm3, hev3⟩ := ih (budget - m) (curE * f) targetE c u' v' d hch
    let cTot : Context V :=
      ⟨strictLeft w u a, strictRight w b v, hwm1⟩ *
      ⟨strictLeft w a c, strictRight w d b, hwm2⟩ *
      ⟨strictLeft w c u', strictRight w v' d, hwm3⟩
    have hcTotL : cTot.left = strictLeft w u u' := by
      simp only [cTot, Context.mul_left]
      rw [strictLeft_append w hua (le_of_lt hac), strictLeft_append w (by omega) hcu']
    have hcTotR : cTot.right = strictRight w v' v := by
      simp only [cTot, Context.mul_right]
      rw [strictRight_append w (le_of_lt hdb) hbv, strictRight_append w hv'd (by omega)]
    have hwm_tot : WellMatched V (strictLeft w u u' ++ strictRight w v' v) :=
      hcTotL ▸ hcTotR ▸ cTot.wellMatched
    refine ⟨by omega, hu'v', by omega, hwm_tot, ?_⟩
    have hEqC : (⟨strictLeft w u u', strictRight w v' v, hwm_tot⟩ : Context V) = cTot :=
      Context.ext hcTotL.symm hcTotR.symm
    rw [hEqC]
    simp only [cTot, map_mul, ← mul_assoc]
    rw [hev1, hev2, hev3]

/-- Oracle vertical evaluation formula $\overline{\chi}_{d, e}(x, x', y', y)$
(`longversion.tex:6440–6460`). -/
noncomputable def chiBarFormula [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [Fintype (syntacticExtAlgebra V L).O] [DecidableEq (syntacticExtAlgebra V L).O]
    (vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0)
    (ηPrev : SyntacticR V L → OracleFOFormula α (NonSyncReachableO V L) 2)
    (e : (syntacticExtAlgebra V L).O) :
    OracleFOFormula α (NonSyncReachableO V L) 4 :=
  let cardO := Fintype.card (syntacticExtAlgebra V L).O
  OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 0 1))
    (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 1 2))
      (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 2 3))
        (OracleFOFormula.and (.matchRel 0 3)
          (OracleFOFormula.and (.matchRel 1 2)
            (OracleFOFormula.listOr
              (Finset.univ.toList.flatMap fun a : α =>
                Finset.univ.toList.filterMap fun b : α =>
                  if ha : V.IsCall a then
                    if hb : V.IsRet b then
                      let e0 := (syntacticHom V L).toFunO (Context.ofCallRet ha hb)
                      some (OracleFOFormula.and (.letter a 0)
                        (OracleFOFormula.and (.letter b 3)
                          (OracleFOFormula.listOr ((List.range (cardO + 1)).map fun q =>
                            strictChain V L vForm ηPrev q (3 * cardO) e0 e))))
                    else none
                  else none))))))

theorem chiBarFormula_sound [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [Fintype (syntacticExtAlgebra V L).O] [DecidableEq (syntacticExtAlgebra V L).O]
    {vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0}
    (hv_ok : ∀ e : (syntacticExtAlgebra V L).O, IsVertSyncO V L e →
      (vForm e).IsFOPlus ∧ (vForm e).language = evalVertLang V L e)
    {ηPrev : SyntacticR V L → OracleFOFormula α (NonSyncReachableO V L) 2}
    {w : List α} {M : Fin w.length → Fin w.length → Prop}
    (hM_sub : ∀ p q, M p q → matchingRel V w p q)
    (hη_sound : ∀ (a b : Fin w.length) (r : SyntacticR V L),
      (ηPrev r).Realize (fun k : Fin w.length => w[k]) M (fun z => langMe V L z.1) ![a, b] →
        ∃ (_ : a.val ≤ b.val) (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
          (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r)
    (e : (syntacticExtAlgebra V L).O) (x x' y' y : Fin w.length)
    (hr : (chiBarFormula V L vForm ηPrev e).Realize (fun k : Fin w.length => w[k]) M
      (fun z => langMe V L z.1) ![x, x', y', y]) :
    ∃ (_ : x.val ≤ x'.val) (_ : x'.val < y'.val) (_ : y'.val ≤ y.val)
      (_ : matchingRel V w x y) (_ : matchingRel V w x' y')
      (hwm_ctx : WellMatched V ((w.drop x.val).take (x'.val - x.val + 1) ++
        (w.drop y'.val).take (y.val - y'.val + 1))),
      (syntacticHom V L).toFunO ⟨_, _, hwm_ctx⟩ = e := by
  simp only [chiBarFormula, OracleFOFormula.realize_and, OracleFOFormula.realize_ofWordFO,
    WordFOFormula.realize_leOfAdd, WordFOFormula.realize_ltOfAdd,
      OracleFOFormula.realize_matchRel,
    OracleFOFormula.realize_listOr, List.mem_flatMap, List.mem_filterMap, Finset.mem_toList,
    Finset.mem_univ, true_and, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr
  obtain ⟨hxx', hx'y', hy'y, hMxy, hMx'y', _, ⟨a, b, hopt⟩, hbody⟩ := hr
  split_ifs at hopt with ha hb
  injection hopt with hform; subst hform
  simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_letter,
        OracleFOFormula.realize_listOr,
    List.mem_map, List.mem_range, Matrix.cons_val_zero, Matrix.cons_val] at hbody
  obtain ⟨hwa, hwb, _, ⟨q, _, rfl⟩, hch⟩ := hbody
  obtain ⟨_, _, _, hwm_in, hev_in⟩ := strictChain_sound V L hv_ok hM_sub hη_sound q _ _ e
    x x' y' y hch
  let cTot : Context V := Context.ofCallRet ha hb * ⟨strictLeft w x x', strictRight w y' y, hwm_in⟩
  have hcTotL : cTot.left = (w.drop x.val).take (x'.val - x.val + 1) := by
    simp only [cTot, Context.mul_left, Context.ofCallRet_left]; rw [← hwa,
      outer_strictLeft_eq w hxx']
  have hcTotR : cTot.right = (w.drop y'.val).take (y.val - y'.val + 1) := by
    simp only [cTot, Context.mul_right, Context.ofCallRet_right]; rw [← hwb,
      outer_strictRight_eq w hy'y]
  have hwm_ctx : WellMatched V ((w.drop x.val).take (x'.val - x.val + 1) ++
      (w.drop y'.val).take (y.val - y'.val + 1)) := hcTotL ▸ hcTotR ▸ cTot.wellMatched
  refine ⟨hxx', hx'y', hy'y, hM_sub x y hMxy, hM_sub x' y' hMx'y', hwm_ctx, ?_⟩
  have hEqC : (⟨_, _, hwm_ctx⟩ : Context V) = cTot := Context.ext hcTotL.symm hcTotR.symm
  rw [hEqC]; simp only [cTot, map_mul]; exact hev_in

/-- Completeness of `chiBarFormula` on exact matching `M = matchingRel V w` when the context is
$\varphi_L(L)$-reachable and all consecutive-pivot hills have nesting depth `≤ d`. -/
theorem chiBarFormula_complete [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [Fintype (syntacticExtAlgebra V L).O] [DecidableEq (syntacticExtAlgebra V L).O]
    {vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0}
    (hv_ok : ∀ e : (syntacticExtAlgebra V L).O, IsVertSyncO V L e →
      (vForm e).IsFOPlus ∧ (vForm e).language = evalVertLang V L e)
    {ηPrev : SyntacticR V L → OracleFOFormula α (NonSyncReachableO V L) 2}
    {w : List α} {d : ℕ}
    (hη_sound : ∀ (a b : Fin w.length) (r : SyntacticR V L),
      (ηPrev r).Realize (fun k : Fin w.length => w[k]) (matchingRel V w)
        (fun z => langMe V L z.1) ![a, b] →
        ∃ (_ : a.val ≤ b.val) (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
          (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r)
    (hη_comp : ∀ (a b : Fin w.length) (r : SyntacticR V L), a.val ≤ b.val →
      ∀ (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
      IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L) r →
      nestingDepth ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ ≤ d →
      (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r →
      (ηPrev r).Realize (fun k : Fin w.length => w[k]) (matchingRel V w)
        (fun z => langMe V L z.1) ![a, b])
    {x x' y' y : Fin w.length}
    (hxx' : x.val ≤ x'.val) (hx'y' : x'.val < y'.val) (hy'y : y'.val ≤ y.val)
    (hmxy : matchingRel V w x y) (hmx'y' : matchingRel V w x' y')
    (hwm_ctx : WellMatched V ((w.drop x.val).take (x'.val - x.val + 1) ++
      (w.drop y'.val).take (y.val - y'.val + 1)))
    {e : (syntacticExtAlgebra V L).O}
    (hev : (syntacticHom V L).toFunO ⟨_, _, hwm_ctx⟩ = e)
    (he_reach : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e)
    (hhills : ∀ p q z z' : Fin w.length,
      x.val ≤ p.val → p.val < z.val → z.val ≤ x'.val →
      y'.val ≤ z'.val → z'.val < q.val → q.val ≤ y.val →
      matchingRel V w p q → matchingRel V w z z' →
      (∀ u : Fin w.length, p.val < u.val → u.val < z.val → ¬ IsPivotIn V w x x' y' y u) →
      ∀ (hwmL : WellMatched V ((w.drop (p.val + 1)).take (z.val - p.val - 1)))
        (hwmR : WellMatched V ((w.drop (z'.val + 1)).take (q.val - z'.val - 1))),
      nestingDepth ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩ ≤ d ∧
      nestingDepth ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ ≤ d) :
    (chiBarFormula V L vForm ηPrev e).Realize (fun k : Fin w.length => w[k])
      (matchingRel V w) (fun z => langMe V L z.1) ![x, x', y', y] := by
  classical
  let O : NonSyncReachableO V L → Language (Option α) := fun z => langMe V L z.1
  let wf : Fin w.length → α := fun k => w[k]
  -- Extract the sorted list `ps` of all pivots in `[x, x']`.
  let S : Finset (Fin w.length) := Finset.univ.filter fun z => IsPivotIn V w x x' y' y z
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hxx', y, hy'y, le_rfl, hmxy⟩
  have hx'S : x' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxx', le_rfl, y', le_rfl, hy'y,
    hmx'y'⟩
  let ps : List (Fin w.length) := S.sort (· ≤ ·)
  let h : ℕ := ps.length
  have hh_pos : 0 < h := by
    have : S.Nonempty := ⟨x, hxS⟩
    have hcard : ps.length = S.card := S.length_sort (· ≤ ·)
    exact show 0 < ps.length from hcard.symm ▸ Finset.card_pos.mpr this
  have hmem_ps : ∀ z : Fin w.length, z ∈ ps ↔ IsPivotIn V w x x' y' y z := fun z => by
    simp only [ps, Finset.mem_sort, S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsorted : ps.Pairwise (· < ·) := by
    have hle := S.pairwise_sort (· ≤ ·)
    have hnd := S.sort_nodup (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (fun heq => by
          have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
          simp only [Fin.mk.injEq] at this; omega))
  let P : Fin h → Fin w.length := fun i => ps[i.val]'i.isLt
  have hP_piv : ∀ i : Fin h, IsPivotIn V w x x' y' y (P i) := fun i =>
    (hmem_ps (P i)).mp (List.getElem_mem i.isLt)
  let Q : Fin h → Fin w.length := fun i => Classical.choose (hP_piv i).2.2
  have hQ_spec : ∀ i : Fin h,
      y'.val ≤ (Q i).val ∧ (Q i).val ≤ y.val ∧ matchingRel V w (P i) (Q i) :=
    fun i => Classical.choose_spec (hP_piv i).2.2
  have hP_mono : ∀ i j : Fin h, i.val < j.val → (P i).val < (P j).val := fun i j hij =>
    List.pairwise_iff_getElem.mp hsorted i.val j.val i.isLt j.isLt hij
  have hP0 : P ⟨0, hh_pos⟩ = x := by
    have hx_mem : x ∈ ps := (hmem_ps x).mpr ((Finset.mem_filter.mp hxS).2)
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx_mem
    have hle1 : x.val ≤ (P ⟨0, hh_pos⟩).val := (hP_piv ⟨0, hh_pos⟩).1
    have hle2 : (P ⟨0, hh_pos⟩).val ≤ x.val := by
      by_cases hk0 : k = 0
      · subst hk0; exact le_of_eq (congrArg Fin.val hkx)
      · exact le_of_lt (hkx ▸ hP_mono ⟨0, hh_pos⟩ ⟨k, hk⟩ (Nat.pos_of_ne_zero hk0))
    exact Fin.ext (le_antisymm hle2 hle1)
  have hQ0 : Q ⟨0, hh_pos⟩ = y :=
    matchingRel_unique_right (hP0 ▸ (hQ_spec ⟨0, hh_pos⟩).2.2) hmxy
  have hPlast : P ⟨h - 1, by omega⟩ = x' := by
    have hx'_mem : x' ∈ ps := (hmem_ps x').mpr ((Finset.mem_filter.mp hx'S).2)
    obtain ⟨k, hk, hkx'⟩ := List.getElem_of_mem hx'_mem
    have hle1 : (P ⟨h - 1, by omega⟩).val ≤ x'.val := (hP_piv ⟨h - 1, by omega⟩).2.1
    have hle2 : x'.val ≤ (P ⟨h - 1, by omega⟩).val := by
      by_cases hkl : k = h - 1
      · subst hkl; exact le_of_eq (congrArg Fin.val hkx'.symm)
      · have hlt : k < h - 1 := by dsimp only [h] at hk ⊢; omega
        have hPk : P ⟨k, hk⟩ = x' := hkx'
        have hmono := hP_mono ⟨k, hk⟩ ⟨h - 1, by omega⟩ hlt
        rw [hPk] at hmono; exact le_of_lt hmono
    exact Fin.ext (le_antisymm hle1 hle2)
  have hQlast : Q ⟨h - 1, by omega⟩ = y' := by
    have hm_last := (hQ_spec ⟨h - 1, by omega⟩).2.2
    rw [hPlast] at hm_last
    exact matchingRel_unique_right hm_last hmx'y'
  have hno_between : ∀ (i : Fin h) (hi : i.val + 1 < h) (u : Fin w.length),
      (P i).val < u.val → u.val < (P ⟨i.val + 1, hi⟩).val → ¬ IsPivotIn V w x x' y' y u := by
    intro i hi u h1 h2 hpiv_u
    obtain ⟨k, hk, hku⟩ := List.getElem_of_mem ((hmem_ps u).mpr hpiv_u)
    have hki : i.val < k := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
      · exact lt_irrefl _ (hku ▸ h1)
      · exact lt_asymm h1 (hku ▸ hP_mono ⟨k, hk⟩ i hlt)
    have hki1 : k < i.val + 1 := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with heq | hlt
      · subst heq; exact lt_irrefl _ (hku ▸ h2)
      · exact lt_asymm h2 (hku ▸ hP_mono ⟨i.val + 1, hi⟩ ⟨k, hk⟩ hlt)
    omega
  have hQ_anti : ∀ i j : Fin h, i.val < j.val → (Q j).val < (Q i).val := by
    intro i j hij
    have hstep : ∀ (t : ℕ) (ht : t + 1 < h),
        (Q ⟨t + 1, ht⟩).val < (Q ⟨t, by omega⟩).val ∧
        WellMatched V ((w.drop ((P ⟨t, by omega⟩).val + 1)).take
          ((P ⟨t + 1, ht⟩).val - (P ⟨t, by omega⟩).val - 1)) ∧
        WellMatched V ((w.drop ((Q ⟨t + 1, ht⟩).val + 1)).take
          ((Q ⟨t, by omega⟩).val - (Q ⟨t + 1, ht⟩).val - 1)) := fun t ht =>
      consecutive_pivots_hills_wellMatched hxx' hx'y' hy'y hmxy hmx'y'
        (hP_piv ⟨t, by omega⟩).1 (hP_mono ⟨t, by omega⟩ ⟨t + 1, ht⟩ (Nat.lt_succ_self t))
        (hP_piv ⟨t + 1, ht⟩).2.1 (hQ_spec ⟨t, by omega⟩).2.2 (hQ_spec ⟨t + 1, ht⟩).2.2
        (hQ_spec ⟨t, by omega⟩).1 (hQ_spec ⟨t, by omega⟩).2.1
        (hQ_spec ⟨t + 1, ht⟩).1 (hQ_spec ⟨t + 1, ht⟩).2.1
        (hno_between ⟨t, by omega⟩ ht)
    have hrec : ∀ k : ℕ, (hk : i.val + k + 1 < h) →
        (Q ⟨i.val + k + 1, hk⟩).val < (Q i).val := by
      intro k
      induction k with
      | zero => intro hk; exact (hstep i.val hk).1
      | succ k ihk =>
        intro hk
        have h1 := (hstep (i.val + k + 1) hk).1
        have h2 := ihk (by omega)
        exact lt_trans h1 h2
    have hk : i.val + (j.val - i.val - 1) + 1 < h := by have := j.isLt; omega
    have hjeq : j = ⟨i.val + (j.val - i.val - 1) + 1, hk⟩ := Fin.ext (by dsimp only; omega)
    rw [hjeq]; exact hrec _ hk
  have hstep_wm : ∀ (t : ℕ) (ht : t + 1 < h),
      WellMatched V ((w.drop ((P ⟨t, by omega⟩).val + 1)).take
        ((P ⟨t + 1, ht⟩).val - (P ⟨t, by omega⟩).val - 1)) ∧
      WellMatched V ((w.drop ((Q ⟨t + 1, ht⟩).val + 1)).take
        ((Q ⟨t, by omega⟩).val - (Q ⟨t + 1, ht⟩).val - 1)) := fun t ht =>
    let h := consecutive_pivots_hills_wellMatched hxx' hx'y' hy'y hmxy hmx'y'
      (hP_piv ⟨t, by omega⟩).1 (hP_mono ⟨t, by omega⟩ ⟨t + 1, ht⟩ (Nat.lt_succ_self t))
      (hP_piv ⟨t + 1, ht⟩).2.1 (hQ_spec ⟨t, by omega⟩).2.2 (hQ_spec ⟨t + 1, ht⟩).2.2
      (hQ_spec ⟨t, by omega⟩).1 (hQ_spec ⟨t, by omega⟩).2.1
      (hQ_spec ⟨t + 1, ht⟩).1 (hQ_spec ⟨t + 1, ht⟩).2.1
      (hno_between ⟨t, by omega⟩ ht)
    ⟨h.2.1, h.2.2⟩
  -- Build well-matchedness & delta of `strictCtx i j` for all `i ≤ j : Fin h`.
  have hstrict_wm : ∀ (i j : Fin h), i.val ≤ j.val →
      ∃ hwm : WellMatched V (strictLeft w (P i) (P j) ++ strictRight w (Q j) (Q i)),
        (⟨strictLeft w (P i) (P j), strictRight w (Q j) (Q i), hwm⟩ : Context V).delta =
          ((j.val - i.val : ℕ) : ℤ) := by
    intro i j hij
    obtain ⟨m, hm⟩ : ∃ m, j.val = i.val + m := ⟨j.val - i.val, by omega⟩
    induction m generalizing j with
    | zero =>
      have hji : j = i := Fin.ext (by omega)
      subst hji
      have hwm : WellMatched V (strictLeft w (P j) (P j) ++ strictRight w (Q j) (Q j)) := by
        rw [strictLeft_self, strictRight_self]; exact .nil
      refine ⟨hwm, ?_⟩
      have h1 : (⟨_, _, hwm⟩ : Context V) = 1 := Context.ext (strictLeft_self _ _)
        (strictRight_self _ _)
      rw [h1, Context.delta_one]; simp
    | succ m ihm =>
      let j₀ : Fin h := ⟨i.val + m, by have := j.isLt; omega⟩
      obtain ⟨hwm₀, hδ₀⟩ := ihm j₀ (by dsimp only [j₀]; omega) rfl
      have hj1_lt : j₀.val + 1 < h := by have := j.isLt; dsimp only [j₀]; omega
      have hjt : j = ⟨j₀.val + 1, hj1_lt⟩ := Fin.ext (by dsimp only [j₀]; omega)
      obtain ⟨hwmL, hwmR⟩ := hstep_wm j₀.val hj1_lt
      have hm_j := (hQ_spec j).2.2
      let cStep : Context V :=
        Context.ofPair ⟨_, hwmL⟩ ⟨_, hwmR⟩ * Context.ofCallRet hm_j.2.1 hm_j.2.2.1
      let cTot : Context V := ⟨strictLeft w (P i) (P j₀), strictRight w (Q j₀) (Q i), hwm₀⟩ * cStep
      have hcL : cTot.left = strictLeft w (P i) (P j) := by
        simp only [cTot, cStep, Context.mul_left, Context.ofPair_left,
          Context.ofCallRet_left]
        have hlt1 : (P j₀).val < (P j).val := hP_mono j₀ j (by dsimp only [j₀]; omega)
        have hstep1 : (w.drop ((P ⟨j₀.val, j₀.isLt⟩).val + 1)).take
            ((P ⟨j₀.val + 1, hj1_lt⟩).val - (P ⟨j₀.val, j₀.isLt⟩).val - 1) ++ [w[P j]] =
            strictLeft w (P j₀) (P j) := by
          rw [Fin.eta, ← hjt, ← strictLeft_step w hlt1]
        rw [hstep1, strictLeft_append w
          (by by_cases he : i.val = j₀.val
              · rw [show i = j₀ from Fin.ext he]
              · exact le_of_lt (hP_mono i j₀ (by dsimp only [j₀] at he ⊢; omega))) (le_of_lt hlt1)]
      have hcR : cTot.right = strictRight w (Q j) (Q i) := by
        simp only [cTot, cStep, Context.mul_right, Context.ofPair_right,
          Context.ofCallRet_right]
        have hlt1 : (Q j).val < (Q j₀).val := hQ_anti j₀ j (by dsimp only [j₀]; omega)
        have hstep1 : [w[Q j]] ++ (w.drop ((Q ⟨j₀.val + 1, hj1_lt⟩).val + 1)).take
            ((Q ⟨j₀.val, j₀.isLt⟩).val - (Q ⟨j₀.val + 1, hj1_lt⟩).val - 1) =
            strictRight w (Q j) (Q j₀) := by
          rw [Fin.eta, ← hjt, ← strictRight_step w hlt1]
        rw [hstep1, strictRight_append w (le_of_lt hlt1)
          (by by_cases he : i.val = j₀.val
              · rw [show i = j₀ from Fin.ext he]
              · exact le_of_lt (hQ_anti i j₀ (by dsimp only [j₀] at he ⊢; omega)))]
      have hwm_tot : WellMatched V (strictLeft w (P i) (P j) ++ strictRight w (Q j) (Q i)) :=
        hcL ▸ hcR ▸ cTot.wellMatched
      refine ⟨hwm_tot, ?_⟩
      have hEqC : (⟨_, _, hwm_tot⟩ : Context V) = cTot := Context.ext hcL.symm hcR.symm
      rw [hEqC]
      simp only [cTot, cStep, Context.delta_mul, hδ₀]
      have h1 : (Context.ofPair (⟨_, hwmL⟩ : WellMatchedWord V) ⟨_, hwmR⟩).delta = 0 := by
        rw [Context.delta_eq]; exact hwmL.heightDelta_eq_zero
      have h2 : (Context.ofCallRet hm_j.2.1 hm_j.2.2.1).delta = 1 := by
        rw [Context.delta_eq]
        change heightDelta V [w[P j]] = 1
        rw [heightDelta_singleton, V.letterDelta_call hm_j.2.1]
      rw [h1, h2]; dsimp only [j₀]; omega
  let strictCtx (i j : Fin h) (hij : i.val ≤ j.val) : Context V :=
    ⟨strictLeft w (P i) (P j), strictRight w (Q j) (Q i), (hstrict_wm i j hij).1⟩
  have hstrict_mul : ∀ (i j k : Fin h) (h1 : i.val ≤ j.val) (h2 : j.val ≤ k.val),
      strictCtx i j h1 * strictCtx j k h2 = strictCtx i k (le_trans h1 h2) := by
    intro i j k h1 h2
    have hP1 : (P i).val ≤ (P j).val := by
      rcases eq_or_lt_of_le h1 with heq | hlt
      · rw [Fin.ext heq]
      · exact le_of_lt (hP_mono i j hlt)
    have hP2 : (P j).val ≤ (P k).val := by
      rcases eq_or_lt_of_le h2 with heq | hlt
      · rw [Fin.ext heq]
      · exact le_of_lt (hP_mono j k hlt)
    have hQ1 : (Q j).val ≤ (Q i).val := by
      rcases eq_or_lt_of_le h1 with heq | hlt
      · rw [Fin.ext heq]
      · exact le_of_lt (hQ_anti i j hlt)
    have hQ2 : (Q k).val ≤ (Q j).val := by
      rcases eq_or_lt_of_le h2 with heq | hlt
      · rw [Fin.ext heq]
      · exact le_of_lt (hQ_anti j k hlt)
    exact Context.ext (strictLeft_append w hP1 hP2) (strictRight_append w hQ2 hQ1)
  let cOuter : Context V := Context.ofCallRet hmxy.2.1 hmxy.2.2.1
  let eSeq : Fin h → (syntacticExtAlgebra V L).O := fun i =>
    (syntacticHom V L).toFunO (cOuter * strictCtx ⟨0, hh_pos⟩ i (Nat.zero_le _))
  have hcFull : cOuter * strictCtx ⟨0, hh_pos⟩ ⟨h - 1, by omega⟩ (Nat.zero_le _) =
      ⟨_, _, hwm_ctx⟩ := by
    apply Context.ext
    · simp only [cOuter, strictCtx, Context.mul_left, Context.ofCallRet_left,
      hP0, hPlast]
      exact outer_strictLeft_eq w hxx'
    · simp only [cOuter, strictCtx, Context.mul_right,
      Context.ofCallRet_right, hQ0, hQlast]
      exact outer_strictRight_eq w hy'y
  have heSeq_last : eSeq ⟨h - 1, by omega⟩ = e := by
    dsimp only [eSeq]; rw [hcFull, hev]
  have heSeq_step : ∀ (i j : Fin h) (hij : i.val ≤ j.val),
      eSeq j = eSeq i * (syntacticHom V L).toFunO (strictCtx i j hij) := by
    intro i j hij
    dsimp only [eSeq]
    rw [← map_mul, mul_assoc, hstrict_mul ⟨0, hh_pos⟩ i j (Nat.zero_le _) hij]
  have heSeq_reach : ∀ i : Fin h,
      IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) (eSeq i) := by
    intro i
    have hi_le : i.val ≤ h - 1 := by have := i.isLt; omega
    have he_fac : e = eSeq i * (syntacticHom V L).toFunO
        (strictCtx i ⟨h - 1, by omega⟩ hi_le) := by
      rw [← heSeq_last]; exact heSeq_step i ⟨h - 1, by omega⟩ hi_le
    exact IsReachableO.of_mul_right (he_fac ▸ he_reach)
  -- Reachability of consecutive-pivot hills from `he_reach`.
  have hhill_reach : ∀ (t : ℕ) (ht : t + 1 < h),
      let hwmL := (hstep_wm t ht).1
      let hwmR := (hstep_wm t ht).2
      IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L)
        ((syntacticHom V L).toFunR ⟨_, hwmL⟩) ∧
      IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L)
        ((syntacticHom V L).toFunR ⟨_, hwmR⟩) := by
    intro t ht
    let i : Fin h := ⟨t, by omega⟩
    let i1 : Fin h := ⟨t + 1, ht⟩
    have hm1 := (hQ_spec i1).2.2
    let cPre : Context V := cOuter * strictCtx ⟨0, hh_pos⟩ i (Nat.zero_le _)
    have hi1_le : i1.val ≤ h - 1 := by dsimp only [i1]; omega
    have hi_le_i1 : i.val ≤ i1.val := by dsimp only [i, i1]; omega
    let cSuf : Context V :=
      Context.ofCallRet hm1.2.1 hm1.2.2.1 * strictCtx i1 ⟨h - 1, by omega⟩ hi1_le
    have hfac : cPre * Context.ofPair ⟨_, (hstep_wm t ht).1⟩ ⟨_, (hstep_wm t ht).2⟩ * cSuf =
        ⟨_, _, hwm_ctx⟩ := by
      rw [← hcFull]
      have hmid : Context.ofPair ⟨_, (hstep_wm t ht).1⟩ ⟨_, (hstep_wm t ht).2⟩ *
          Context.ofCallRet hm1.2.1 hm1.2.2.1 = strictCtx i i1 hi_le_i1 := by
        apply Context.ext
        · simp only [strictCtx, Context.mul_left, Context.ofPair_left,
          Context.ofCallRet_left]
          exact (strictLeft_step w (hP_mono i i1 (by dsimp only [i, i1]; omega))).symm
        · simp only [strictCtx, Context.mul_right, Context.ofPair_right,
          Context.ofCallRet_right]
          exact (strictRight_step w (hQ_anti i i1 (by dsimp only [i, i1]; omega))).symm
      calc cPre * Context.ofPair ⟨_, (hstep_wm t ht).1⟩ ⟨_, (hstep_wm t ht).2⟩ * cSuf
          = cOuter * (strictCtx ⟨0, hh_pos⟩ i (Nat.zero_le _) *
              (Context.ofPair ⟨_, (hstep_wm t ht).1⟩ ⟨_, (hstep_wm t ht).2⟩ *
                Context.ofCallRet hm1.2.1 hm1.2.2.1) *
              strictCtx i1 ⟨h - 1, by omega⟩ hi1_le) := by simp only [cPre, cSuf, mul_assoc]
        _ = cOuter * strictCtx ⟨0, hh_pos⟩ ⟨h - 1, by omega⟩ (Nat.zero_le _) := by
            rw [hmid, hstrict_mul ⟨0, hh_pos⟩ i i1 (Nat.zero_le _) hi_le_i1,
              hstrict_mul ⟨0, hh_pos⟩ i1 ⟨h - 1, by omega⟩ (Nat.zero_le _) hi1_le]
    exact reachableR_of_ctx_hills (by rw [hfac, hev]; exact he_reach)
  -- Helper: `oracleOpenEvalFormula` succeeds on any consecutive hill pair `(t, t+1)`.
  have hopen_step : ∀ (t : ℕ) (ht : t + 1 < h),
      (oracleOpenEvalFormula V L ηPrev
        ((syntacticHom V L).toFunR ⟨_, (hstep_wm t ht).1⟩) 0 4).Realize wf (matchingRel V w) O
          (Fin.snoc (Fin.snoc ![P ⟨t, by omega⟩, P ⟨t, by omega⟩, Q ⟨t, by omega⟩, Q ⟨t, by omega⟩]
            (P ⟨t + 1, ht⟩)) (Q ⟨t + 1, ht⟩)) := by
    intro t ht
    let i : Fin h := ⟨t, by omega⟩
    let i1 : Fin h := ⟨t + 1, ht⟩
    have hltP := hP_mono i i1 (by dsimp only [i, i1]; omega)
    have hndL := (hhills (P i) (Q i) (P i1) (Q i1) (hP_piv i).1 hltP (hP_piv i1).2.1
      (hQ_spec i1).1 (hQ_anti i i1 (by dsimp only [i, i1]; omega)) (hQ_spec i).2.1
      (hQ_spec i).2.2 (hQ_spec i1).2.2 (hno_between i ht)
      (hstep_wm t ht).1 (hstep_wm t ht).2).1
    have hreachL := (hhill_reach t ht).1
    rw [realize_oracleOpenEvalFormula]
    have hs0 : Fin.snoc (α := fun _ => Fin w.length)
        (Fin.snoc ![P i, P i, Q i, Q i] (P i1)) (Q i1) 0 = P i := rfl
    have hs4 : Fin.snoc (α := fun _ => Fin w.length)
        (Fin.snoc ![P i, P i, Q i, Q i] (P i1)) (Q i1) 4 = P i1 := rfl
    rw [hs0, hs4]
    by_cases hadj : (P i1).val = (P i).val + 1
    · left
      have hnil : (w.drop ((P i).val + 1)).take ((P i1).val - (P i).val - 1) = [] := by
        rw [show (P i1).val - (P i).val - 1 = 0 by omega, List.take_zero]
      exact ⟨by rw [show (⟨_, (hstep_wm t ht).1⟩ : WellMatchedWord V) = 1 from
        WellMatchedWord.ext hnil, map_one], hadj⟩
    · right
      let a' : Fin w.length := ⟨(P i).val + 1, by omega⟩
      let b' : Fin w.length := ⟨(P i1).val - 1, by omega⟩
      have heq : (w.drop a'.val).take (b'.val - a'.val + 1) =
          (w.drop ((P i).val + 1)).take ((P i1).val - (P i).val - 1) := by
        dsimp only [a', b']; congr 1; omega
      have hwm' : WellMatched V ((w.drop a'.val).take (b'.val - a'.val + 1)) :=
        heq.symm ▸ (hstep_wm t ht).1
      have hEqW : (⟨_, hwm'⟩ : WellMatchedWord V) = ⟨_, (hstep_wm t ht).1⟩ :=
        WellMatchedWord.ext heq
      exact ⟨a', b', rfl, by dsimp only [b']; omega, by dsimp only [a', b']; omega,
        hη_comp a' b' _ (by dsimp only [a', b']; omega) hwm' hreachL
          (by rw [hEqW]; exact hndL) (by rw [hEqW])⟩
  have hopen_stepR : ∀ (t : ℕ) (ht : t + 1 < h),
      (oracleOpenEvalFormula V L ηPrev
        ((syntacticHom V L).toFunR ⟨_, (hstep_wm t ht).2⟩) 5 3).Realize wf (matchingRel V w) O
          (Fin.snoc (Fin.snoc ![P ⟨t, by omega⟩, P ⟨t, by omega⟩, Q ⟨t, by omega⟩, Q ⟨t, by omega⟩]
            (P ⟨t + 1, ht⟩)) (Q ⟨t + 1, ht⟩)) := by
    intro t ht
    let i : Fin h := ⟨t, by omega⟩
    let i1 : Fin h := ⟨t + 1, ht⟩
    have hltP := hP_mono i i1 (by dsimp only [i, i1]; omega)
    have hltQ := hQ_anti i i1 (by dsimp only [i, i1]; omega)
    have hndR := (hhills (P i) (Q i) (P i1) (Q i1) (hP_piv i).1 hltP (hP_piv i1).2.1
      (hQ_spec i1).1 hltQ (hQ_spec i).2.1 (hQ_spec i).2.2 (hQ_spec i1).2.2 (hno_between i ht)
      (hstep_wm t ht).1 (hstep_wm t ht).2).2
    have hreachR := (hhill_reach t ht).2
    rw [realize_oracleOpenEvalFormula]
    have hs3 : Fin.snoc (α := fun _ => Fin w.length)
        (Fin.snoc ![P i, P i, Q i, Q i] (P i1)) (Q i1) 3 = Q i := rfl
    have hs5 : Fin.snoc (α := fun _ => Fin w.length)
        (Fin.snoc ![P i, P i, Q i, Q i] (P i1)) (Q i1) 5 = Q i1 := rfl
    rw [hs3, hs5]
    by_cases hadj : (Q i).val = (Q i1).val + 1
    · left
      have hnil : (w.drop ((Q i1).val + 1)).take ((Q i).val - (Q i1).val - 1) = [] := by
        rw [show (Q i).val - (Q i1).val - 1 = 0 by omega, List.take_zero]
      exact ⟨by rw [show (⟨_, (hstep_wm t ht).2⟩ : WellMatchedWord V) = 1 from
        WellMatchedWord.ext hnil, map_one], hadj⟩
    · right
      let a' : Fin w.length := ⟨(Q i1).val + 1, by omega⟩
      let b' : Fin w.length := ⟨(Q i).val - 1, by omega⟩
      have heq : (w.drop a'.val).take (b'.val - a'.val + 1) =
          (w.drop ((Q i1).val + 1)).take ((Q i).val - (Q i1).val - 1) := by
        dsimp only [a', b']; congr 1; omega
      have hwm' : WellMatched V ((w.drop a'.val).take (b'.val - a'.val + 1)) :=
        heq.symm ▸ (hstep_wm t ht).2
      have hEqW : (⟨_, hwm'⟩ : WellMatchedWord V) = ⟨_, (hstep_wm t ht).2⟩ :=
        WellMatchedWord.ext heq
      exact ⟨a', b', rfl, by dsimp only [b']; omega, by dsimp only [a', b']; omega,
        hη_comp a' b' _ (by dsimp only [a', b']; omega) hwm' hreachR
          (by rw [hEqW]; exact hndR) (by rw [hEqW])⟩
  -- Completeness of `strictAlpha` on any pivot interval `[i, j]` with `m = j - i`.
  have halpha_comp : ∀ (m : ℕ) (i j : Fin h) (hij : i.val ≤ j.val), j.val - i.val = m →
      (strictAlpha V L ηPrev m ((syntacticHom V L).toFunO (strictCtx i j hij))).Realize
        wf (matchingRel V w) O ![P i, P j, Q j, Q i] := by
    intro m
    induction m with
    | zero =>
      intro i j hij hdiff
      have hji : j = i := Fin.ext (by omega)
      subst hji
      have h1 : strictCtx j j hij = 1 :=
        Context.ext (strictLeft_self _ _) (strictRight_self _ _)
      rw [h1, map_one]
      simp only [strictAlpha, ↓reduceIte, OracleFOFormula.realize_and,
        OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_eqOfAdd,
        WordFOFormula.realize_ltOfAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨trivial, (hQ_spec j).2.2.1, trivial⟩
    | succ m ihm =>
      intro i j hij hdiff
      have hi1_lt : i.val + 1 < h := by have := j.isLt; omega
      let i1 : Fin h := ⟨i.val + 1, hi1_lt⟩
      have hi1j : i1.val ≤ j.val := by dsimp only [i1]; omega
      have hP1 : (P i).val < (P i1).val := hP_mono i i1 (by dsimp only [i1]; omega)
      have hQ1 : (Q i1).val < (Q i).val := hQ_anti i i1 (by dsimp only [i1]; omega)
      have hPj : (P i1).val ≤ (P j).val := by
        rcases eq_or_lt_of_le hi1j with heq | hlt
        · rw [Fin.ext heq]
        · exact le_of_lt (hP_mono i1 j hlt)
      have hQj : (Q j).val ≤ (Q i1).val := by
        rcases eq_or_lt_of_le hi1j with heq | hlt
        · rw [Fin.ext heq]
        · exact le_of_lt (hQ_anti i1 j hlt)
      have hm1 := (hQ_spec i1).2.2
      let rL := (syntacticHom V L).toFunR ⟨_, (hstep_wm i.val hi1_lt).1⟩
      let rR := (syntacticHom V L).toFunR ⟨_, (hstep_wm i.val hi1_lt).2⟩
      let f' := (syntacticHom V L).toFunO (strictCtx i1 j hi1j)
      have hfac_eq : (syntacticExtAlgebra V L).leftMulElem rL *
          (syntacticExtAlgebra V L).rightMulElem rR *
          (syntacticHom V L).toFunO (Context.ofCallRet hm1.2.1 hm1.2.2.1) * f' =
          (syntacticHom V L).toFunO (strictCtx i j hij) := by
        have hstepC : Context.ofPair ⟨_, (hstep_wm i.val hi1_lt).1⟩
            ⟨_, (hstep_wm i.val hi1_lt).2⟩ * Context.ofCallRet hm1.2.1 hm1.2.2.1 =
            strictCtx i i1 (by dsimp only [i1]; omega) := by
          apply Context.ext
          · simp only [strictCtx, Context.mul_left, Context.ofPair_left,
            Context.ofCallRet_left]
            exact (strictLeft_step w hP1).symm
          · simp only [strictCtx, Context.mul_right, Context.ofPair_right,
            Context.ofCallRet_right]
            exact (strictRight_step w hQ1).symm
        rw [← (syntacticHom V L).map_leftMul, ← (syntacticHom V L).map_rightMul,
          ← map_mul, ← map_mul, ← Context.ofPair_eq_mul, hstepC, ← map_mul,
          hstrict_mul i i1 j (by dsimp only [i1]; omega) hi1j]
      simp only [strictAlpha,
        OracleFOFormula.realize_matchRel,
            OracleFOFormula.realize_ex, OracleFOFormula.realize_and,
        OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_ltOfAdd,
        WordFOFormula.realize_leOfAdd, OracleFOFormula.realize_listOr, List.mem_flatMap,
        List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and]
      refine ⟨P i1, Q i1, hP1, hPj, (hQ_spec j).2.2.1, hQj, hQ1, hm1,
        OracleFOFormula.and (.letter w[P i1] 4) (OracleFOFormula.and (.letter w[Q i1] 5)
          (OracleFOFormula.and (oracleOpenEvalFormula V L ηPrev rL 0 4)
            (OracleFOFormula.and (oracleOpenEvalFormula V L ηPrev rR 5 3)
              ((strictAlpha V L ηPrev m f').rename ![4, 1, 2, 5])))),
        ⟨rL, rR, w[P i1], w[Q i1], f', by
          simp only [hm1.2.1, hm1.2.2.1, ↓reduceDIte, hfac_eq, ↓reduceIte]⟩, ?_⟩
      simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_letter,
        OracleFOFormula.realize_rename]
      have hcomp : Fin.snoc (Fin.snoc ![P i, P j, Q j, Q i] (P i1)) (Q i1) ∘ ![4, 1, 2, 5] =
          ![P i1, P j, Q j, Q i1] := by funext k; fin_cases k <;> rfl
      refine ⟨rfl, rfl, ?_, ?_, by rw [hcomp]; exact ihm i1 j hi1j (by dsimp only [i1]; omega)⟩
      · have h1 := hopen_step i.val hi1_lt
        rw [realize_oracleOpenEvalFormula] at h1 ⊢
        exact h1
      · have h2 := hopen_stepR i.val hi1_lt
        rw [realize_oracleOpenEvalFormula] at h2 ⊢
        exact h2
  -- Completeness of `strictTheta` on any repetitive jump `i < j` with `eSeq i = eSeq j`.
  have htheta_comp : ∀ (i j : Fin h) (hij : i.val < j.val), eSeq i = eSeq j →
      (strictTheta V L vForm ηPrev (eSeq i)).Realize wf (matchingRel V w) O
        ![P i, P j, Q j, Q i] := by
    intro i j hij heij
    have hstab : eSeq i * (syntacticHom V L).toFunO (strictCtx i j (le_of_lt hij)) = eSeq i := by
      rw [← heSeq_step i j (le_of_lt hij), heij]
    have hPij := hP_mono i j hij
    have hQji := hQ_anti i j hij
    have hreach_i := heSeq_reach i
    unfold strictTheta
    simp only [hreach_i, ↓reduceDIte]
    split_ifs with hls
    · have hi1_lt : i.val + 1 < h := by have := j.isLt; omega
      let i1 : Fin h := ⟨i.val + 1, hi1_lt⟩
      have hi1j : i1.val ≤ j.val := by dsimp only [i1]; omega
      have hP1 := hP_mono i i1 (by dsimp only [i1]; omega)
      have hQ1 := hQ_anti i i1 (by dsimp only [i1]; omega)
      have hPj : (P i1).val ≤ (P j).val := by
        rcases eq_or_lt_of_le hi1j with heq | hlt
        · rw [Fin.ext heq]
        · exact le_of_lt (hP_mono i1 j hlt)
      have hQj : (Q j).val ≤ (Q i1).val := by
        rcases eq_or_lt_of_le hi1j with heq | hlt
        · rw [Fin.ext heq]
        · exact le_of_lt (hQ_anti i1 j hlt)
      have hm1 := (hQ_spec i1).2.2
      have hmj := (hQ_spec j).2.2
      let cSub_in := Context.ofCallRet hm1.2.1 hm1.2.2.1 * strictCtx i1 j hi1j
      have hcSubL : cSub_in.left = (w.drop (P i1).val).take ((P j).val - (P i1).val + 1) := by
        simp only [cSub_in, strictCtx, Context.mul_left, Context.ofCallRet_left
          ]
        exact outer_strictLeft_eq w hPj
      have hcSubR : cSub_in.right = (w.drop (Q j).val).take ((Q i1).val - (Q j).val + 1) := by
        simp only [cSub_in, strictCtx, Context.mul_right,
          Context.ofCallRet_right]
        exact outer_strictRight_eq w hQj
      have hwm_sub : WellMatched V ((w.drop (P i1).val).take ((P j).val - (P i1).val + 1) ++
          (w.drop (Q j).val).take ((Q i1).val - (Q j).val + 1)) :=
        hcSubL ▸ hcSubR ▸ cSub_in.wellMatched
      let e' := (syntacticHom V L).toFunO ⟨_, _, hwm_sub⟩
      let rL := (syntacticHom V L).toFunR ⟨_, (hstep_wm i.val hi1_lt).1⟩
      let rR := (syntacticHom V L).toFunR ⟨_, (hstep_wm i.val hi1_lt).2⟩
      have hprod : (syntacticExtAlgebra V L).leftMulElem rL *
          (syntacticExtAlgebra V L).rightMulElem rR * e' =
          (syntacticHom V L).toFunO (strictCtx i j (le_of_lt hij)) := by
        have hEqSub : (⟨_, _, hwm_sub⟩ : Context V) = cSub_in :=
          Context.ext hcSubL.symm hcSubR.symm
        have hEqTot : Context.ofPair ⟨_, (hstep_wm i.val hi1_lt).1⟩
            ⟨_, (hstep_wm i.val hi1_lt).2⟩ * cSub_in = strictCtx i j (le_of_lt hij) := by
          have hstepC : Context.ofPair ⟨_, (hstep_wm i.val hi1_lt).1⟩
              ⟨_, (hstep_wm i.val hi1_lt).2⟩ * Context.ofCallRet hm1.2.1 hm1.2.2.1 =
              strictCtx i i1 (by dsimp only [i1]; omega) := by
            apply Context.ext
            · simp only [strictCtx, Context.mul_left, Context.ofPair_left,
              Context.ofCallRet_left]
              exact (strictLeft_step w hP1).symm
            · simp only [strictCtx, Context.mul_right, Context.ofPair_right,
              Context.ofCallRet_right]
              exact (strictRight_step w hQ1).symm
          rw [show cSub_in = Context.ofCallRet hm1.2.1 hm1.2.2.1 * strictCtx i1 j hi1j from rfl,
            ← mul_assoc, hstepC, hstrict_mul i i1 j (by dsimp only [i1]; omega) hi1j]
        dsimp only [e']
        rw [hEqSub, ← (syntacticHom V L).map_leftMul, ← (syntacticHom V L).map_rightMul,
          ← map_mul, ← map_mul, ← Context.ofPair_eq_mul, hEqTot]
      have hstab' : eSeq i * ((syntacticExtAlgebra V L).leftMulElem rL *
          (syntacticExtAlgebra V L).rightMulElem rR * e') = eSeq i := by rw [hprod, hstab]
      have hsync : IsVertSyncO V L e' := isVertSyncO_of_stabCtx hls hstab'
      obtain ⟨hv_fo, hv_lang⟩ := hv_ok e' hsync
      -- Sub-context pivots on `[P i1, P j]` coincide with outer pivots on `[x, x']`.
      have hpiv_sub_iff : ∀ u : Fin w.length, (P i1).val ≤ u.val → u.val ≤ (P j).val →
          (IsPivotIn V w (P i1) (P j) (Q j) (Q i1) u ↔ IsPivotIn V w x x' y' y u) := by
        intro u hu1 hu2
        constructor
        · rintro ⟨_, _, u', hu'1, hu'2, hmu⟩
          exact ⟨le_trans (hP_piv i1).1 hu1, le_trans hu2 (hP_piv j).2.1, u',
            le_trans (hQ_spec j).1 hu'1, le_trans hu'2 (hQ_spec i1).2.1, hmu⟩
        · rintro ⟨_, _, u', hu'1, hu'2, hmu⟩
          refine ⟨hu1, hu2, u', ?_, ?_, hmu⟩
          · by_cases huj : u = P j
            · subst huj; rw [matchingRel_unique_right hmu hmj]
            · have hlt : u.val < (P j).val := lt_of_le_of_ne hu2 (Fin.val_ne_of_ne huj)
              have hPj_le := (hP_piv j).2.1
              have hcr := matchingRel_no_cross hmu hmj hlt (by omega)
              omega
          · by_cases hui1 : u = P i1
            · subst hui1; rw [matchingRel_unique_right hmu hm1]
            · have hlt : (P i1).val < u.val := lt_of_le_of_ne hu1 (Ne.symm (Fin.val_ne_of_ne hui1))
              have hPj_le := (hP_piv j).2.1
              have hQ1_ge := (hQ_spec i1).1
              have hcr := matchingRel_no_cross hm1 hmu hlt (by omega)
              omega
      have hchi_real : (oracleChiFormula V L vForm ηPrev e').Realize wf (matchingRel V w) O
          ![P i1, P j, Q j, Q i1] := by
        refine oracleChiFormula_complete V L hv_fo hv_lang hη_sound hη_comp
          hPj hmj.1 hQj hm1 hmj hwm_sub rfl ?_
        intro p q z z' hp1 hpz hz2 hz'1 hz'q hq2 hmpq hmzz' hcons hwmL hwmR
        have hcons_big : ∀ u : Fin w.length, p.val < u.val → u.val < z.val →
            ¬ IsPivotIn V w x x' y' y u := fun u h1 h2 hp =>
          hcons u h1 h2 ((hpiv_sub_iff u (by omega) (by omega)).mpr hp)
        have hnd := hhills p q z z' (le_trans (hP_piv i1).1 hp1) hpz
          (le_trans hz2 (hP_piv j).2.1) (le_trans (hQ_spec j).1 hz'1) hz'q
          (le_trans hq2 (hQ_spec i1).2.1) hmpq hmzz' hcons_big hwmL hwmR
        -- Find index `t` with `P t = p` and `P (t+1) = z` to reuse `hhill_reach`!
        have hp_piv : IsPivotIn V w x x' y' y p :=
          (hpiv_sub_iff p hp1 (by omega)).mp ⟨hp1, by omega, q, by omega, hq2, hmpq⟩
        have hz_piv : IsPivotIn V w x x' y' y z :=
          (hpiv_sub_iff z (by omega) hz2).mp ⟨by omega, hz2, z', hz'1, by omega, hmzz'⟩
        obtain ⟨kp, hkp, hPkp⟩ := List.getElem_of_mem ((hmem_ps p).mpr hp_piv)
        obtain ⟨kz, hkz, hPkz⟩ := List.getElem_of_mem ((hmem_ps z).mpr hz_piv)
        have hkp_lt_kz : kp < kz := by
          by_contra hge
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
          · rw [hPkp] at hPkz; rw [hPkz] at hpz; exact lt_irrefl _ hpz
          · have := hP_mono ⟨kz, hkz⟩ ⟨kp, hkp⟩ hlt
            change (ps[kz]'hkz).val < (ps[kp]'hkp).val at this
            rw [hPkp, hPkz] at this; omega
        have hkz_eq : kz = kp + 1 := by
          by_contra hne
          have hmid_lt : kp + 1 < kz := by omega
          have hkp1_lt' : kp + 1 < h := by dsimp only [h] at hkz ⊢; omega
          have h1 := hP_mono ⟨kp, hkp⟩ ⟨kp + 1, hkp1_lt'⟩ (Nat.lt_succ_self kp)
          have h2 := hP_mono ⟨kp + 1, hkp1_lt'⟩ ⟨kz, hkz⟩ hmid_lt
          change (ps[kp]'hkp).val < (P ⟨kp + 1, hkp1_lt'⟩).val at h1
          change (P ⟨kp + 1, hkp1_lt'⟩).val < (ps[kz]'hkz).val at h2
          rw [hPkp] at h1; rw [hPkz] at h2
          exact hcons_big (P ⟨kp + 1, hkp1_lt'⟩) h1 h2 (hP_piv ⟨kp + 1, hkp1_lt'⟩)
        have hkp1_lt : kp + 1 < h := hkz_eq ▸ hkz
        have hP_kp : P ⟨kp, hkp⟩ = p := hPkp
        have hP_kp1 : P ⟨kp + 1, hkp1_lt⟩ = z := by
          change ps[kp + 1]'hkp1_lt = z; simp only [← hkz_eq, hPkz]
        have hQ_kp : Q ⟨kp, hkp⟩ = q :=
          matchingRel_unique_right (hP_kp ▸ (hQ_spec ⟨kp, hkp⟩).2.2) hmpq
        have hQ_kp1 : Q ⟨kp + 1, hkp1_lt⟩ = z' :=
          matchingRel_unique_right (hP_kp1 ▸ (hQ_spec ⟨kp + 1, hkp1_lt⟩).2.2) hmzz'
        have hrr := hhill_reach kp hkp1_lt
        have hEqL_v : (w.drop (p.val + 1)).take (z.val - p.val - 1) =
            (w.drop ((P ⟨kp, hkp⟩).val + 1)).take
              ((P ⟨kp + 1, hkp1_lt⟩).val - (P ⟨kp, hkp⟩).val - 1) := by
          rw [hP_kp, hP_kp1]
        have hEqR_v : (w.drop (z'.val + 1)).take (q.val - z'.val - 1) =
            (w.drop ((Q ⟨kp + 1, hkp1_lt⟩).val + 1)).take
              ((Q ⟨kp, hkp⟩).val - (Q ⟨kp + 1, hkp1_lt⟩).val - 1) := by
          rw [hQ_kp, hQ_kp1]
        have hEqL : (⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩ : WellMatchedWord V) =
            ⟨_, (hstep_wm kp hkp1_lt).1⟩ := WellMatchedWord.ext hEqL_v
        have hEqR : (⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ : WellMatchedWord V) =
            ⟨_, (hstep_wm kp hkp1_lt).2⟩ := WellMatchedWord.ext hEqR_v
        exact ⟨hnd.1, hnd.2, hEqL ▸ hrr.1, hEqR ▸ hrr.2⟩
      simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_ofWordFO,
        WordFOFormula.realize_ltOfAdd,
          OracleFOFormula.realize_matchRel,
              OracleFOFormula.realize_ex,
                WordFOFormula.realize_leOfAdd,
        OracleFOFormula.realize_listOr, List.mem_flatMap, List.mem_filterMap, Finset.mem_toList,
        Finset.mem_univ, true_and, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨hPij, hmj.1, hQji, hmj, P i1, Q i1, hP1, hPj, hQj, hQ1, hm1,
        OracleFOFormula.and (oracleOpenEvalFormula V L ηPrev rL 0 4)
          (OracleFOFormula.and (oracleOpenEvalFormula V L ηPrev rR 5 3)
            ((oracleChiFormula V L vForm ηPrev e').rename ![4, 1, 2, 5])),
        ⟨rL, rR, e', by simp only [hstab', ↓reduceIte]⟩, ?_⟩
      simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_rename]
      have hcomp : Fin.snoc (Fin.snoc ![P i, P j, Q j, Q i] (P i1)) (Q i1) ∘ ![4, 1, 2, 5] =
          ![P i1, P j, Q j, Q i1] := by funext k; fin_cases k <;> rfl
      refine ⟨?_, ?_, by rw [hcomp]; exact hchi_real⟩
      · have h1 := hopen_step i.val hi1_lt
        rw [realize_oracleOpenEvalFormula] at h1 ⊢
        exact h1
      · have h2 := hopen_stepR i.val hi1_lt
        rw [realize_oracleOpenEvalFormula] at h2 ⊢
        exact h2
    · -- `eSeq i ∈ Z`: use `.oracle4` directly!
      simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_ofWordFO,
        WordFOFormula.realize_ltOfAdd,
          OracleFOFormula.realize_matchRel,
            OracleFOFormula.realize_oracle4,
              OracleFOFormula.realize_ex,
                WordFOFormula.realize_succOfAdd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hPi_lt := (P i).isLt; have hPj_lt := (P j).isLt
      have hQi_lt := (Q i).isLt; have hQj_lt := (Q j).isLt
      have hQj_gt := (hQ_spec j).2.2.1
      let a : Fin w.length := ⟨(P i).val + 1, by omega⟩
      let b : Fin w.length := ⟨(Q i).val - 1, by omega⟩
      have hofFn : List.ofFn wf = w := List.ext_getElem (by simp) fun t _ _ => by simp [wf]
      refine ⟨hPij, hQj_gt, hQji, (hQ_spec j).2.2, a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change a.val = (P i).val + 1; rfl
      · change (Q i).val = b.val + 1; dsimp only [b]; omega
      · change a.val ≤ (P j).val; dsimp only [a]; omega
      · change (P j).val < (Q j).val; exact hQj_gt
      · change (Q j).val ≤ b.val; dsimp only [b]; omega
      change (((List.ofFn wf).drop a.val).take ((P j).val - a.val + 1)).map some ++ [none] ++
          (((List.ofFn wf).drop (Q j).val).take (b.val - (Q j).val + 1)).map some ∈
        langMe V L (eSeq i)
      rw [hofFn]
      have hL_eq : (w.drop a.val).take ((P j).val - a.val + 1) = strictLeft w (P i) (P j) := by
        simp only [strictLeft_eq, a]; congr 1; omega
      have hR_eq : (w.drop (Q j).val).take (b.val - (Q j).val + 1) = strictRight w (Q j) (Q i) := by
        simp only [strictRight_eq, b]; congr 1; omega
      rw [hL_eq, hR_eq]
      exact ⟨strictCtx i j (le_of_lt hij), rfl, by
        rw [(hstrict_wm i j (le_of_lt hij)).2]; omega, hstab⟩
  -- Apply `claim_pigeon` to `eSeq : Fin h → O` and induct on `q` to realize `strictChain`!
  obtain ⟨q, t, s, ht0, hslast, hle_ts, hrep, hq_le, hbudget⟩ := claim_pigeon hh_pos eSeq
  have hchain_comp : ∀ (k : ℕ) (tk sk : Fin (k + 1) → Fin h) (budget : ℕ),
      (∀ p : Fin (k + 1), (tk p).val ≤ (sk p).val) →
      (∀ p : Fin k,
        (sk p.castSucc).val < (tk p.succ).val ∧ eSeq (sk p.castSucc) = eSeq (tk p.succ)) →
      ∑ p : Fin (k + 1), ((sk p).val - (tk p).val) ≤ budget →
      (strictChain V L vForm ηPrev k budget (eSeq (tk 0)) (eSeq (sk (Fin.last k)))).Realize
        wf (matchingRel V w) O ![P (tk 0), P (sk (Fin.last k)), Q (sk (Fin.last k)), Q (tk 0)] := by
    intro k
    induction k with
    | zero =>
      intro tk sk budget hle_k _ hsum_k
      let m := (sk 0).val - (tk 0).val
      have hm_le : m ≤ budget := by simpa [m] using hsum_k
      let f := (syntacticHom V L).toFunO (strictCtx (tk 0) (sk 0) (hle_k 0))
      have hmul : eSeq (tk 0) * f = eSeq (sk 0) := (heSeq_step (tk 0) (sk 0) (hle_k 0)).symm
      simp only [strictChain, OracleFOFormula.realize_listOr, List.mem_flatMap, List.mem_filterMap,
        List.mem_range, Finset.mem_toList, Finset.mem_univ, true_and]
      refine ⟨strictAlpha V L ηPrev m f, ⟨m, by omega, f, by
        simp only [Fin.last_zero, hmul, ↓reduceIte]⟩, halpha_comp m (tk 0) (sk 0) (hle_k 0) rfl⟩
    | succ k ihk =>
      intro tk sk budget hle_k hrep_k hsum_k
      let m := (sk 0).val - (tk 0).val
      have hsum_split : ∑ p : Fin (k + 2), ((sk p).val - (tk p).val) =
          m + ∑ p : Fin (k + 1), ((sk p.succ).val - (tk p.succ).val) := by
        rw [Fin.sum_univ_succ]
      rw [hsum_split] at hsum_k
      have hm_le : m ≤ budget := by omega
      have hrem_le : ∑ p : Fin (k + 1), ((sk p.succ).val - (tk p.succ).val) ≤ budget - m := by
        omega
      let f := (syntacticHom V L).toFunO (strictCtx (tk 0) (sk 0) (hle_k 0))
      have he_s0 : eSeq (tk 0) * f = eSeq (sk 0) := (heSeq_step (tk 0) (sk 0) (hle_k 0)).symm
      have he_t1 : eSeq (sk 0) = eSeq (tk (0 : Fin (k + 1)).succ) := (hrep_k 0).2
      have hlt_s0_t1 : (sk 0).val < (tk (0 : Fin (k + 1)).succ).val := (hrep_k 0).1
      have hle_t1_sl : (tk (0 : Fin (k + 1)).succ).val ≤ (sk (Fin.last (k + 1))).val := by
        have hstep_le : ∀ p : Fin (k + 1), (tk (0 : Fin (k + 1)).succ).val ≤ (sk p.succ).val := by
          intro p
          induction p using Fin.induction with
          | zero => exact hle_k (0 : Fin (k + 1)).succ
          | succ p' ihp =>
            have h1 := (hrep_k p'.succ).1
            have h2 := hle_k p'.succ.succ
            exact le_trans ihp (le_trans (le_of_lt h1) h2)
        exact hstep_le (Fin.last k)
      have hP_0_s0 : (P (tk 0)).val ≤ (P (sk 0)).val := by
        rcases eq_or_lt_of_le (hle_k 0) with heq | hlt
        · rw [Fin.ext heq]
        · exact le_of_lt (hP_mono _ _ hlt)
      have hQ_s0_0 : (Q (sk 0)).val ≤ (Q (tk 0)).val := by
        rcases eq_or_lt_of_le (hle_k 0) with heq | hlt
        · rw [Fin.ext heq]
        · exact le_of_lt (hQ_anti _ _ hlt)
      have hP_t1_sl : (P (tk (0 : Fin (k + 1)).succ)).val ≤ (P (sk (Fin.last (k + 1)))).val := by
        rcases eq_or_lt_of_le hle_t1_sl with heq | hlt
        · rw [Fin.ext heq]
        · exact le_of_lt (hP_mono _ _ hlt)
      have hQ_sl_t1 : (Q (sk (Fin.last (k + 1)))).val ≤ (Q (tk (0 : Fin (k + 1)).succ)).val := by
        rcases eq_or_lt_of_le hle_t1_sl with heq | hlt
        · rw [Fin.ext heq]
        · exact le_of_lt (hQ_anti _ _ hlt)
      simp only [strictChain, OracleFOFormula.realize_listOr, List.mem_flatMap, List.mem_map,
        List.mem_range, Finset.mem_toList, Finset.mem_univ, true_and]
      refine ⟨_, ⟨m, by omega, f, rfl⟩, ?_⟩
      simp only [
        OracleFOFormula.realize_matchRel,
            OracleFOFormula.realize_ex, OracleFOFormula.realize_and,
        OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_leOfAdd,
        WordFOFormula.realize_ltOfAdd, OracleFOFormula.realize_rename]
      refine ⟨P (sk 0), Q (sk 0), P (tk (0 : Fin (k + 1)).succ), Q (tk (0 : Fin (k + 1)).succ),
        hP_0_s0, hP_mono _ _ hlt_s0_t1, hP_t1_sl, (hQ_spec _).2.2.1, hQ_sl_t1,
        hQ_anti _ _ hlt_s0_t1, hQ_s0_0, (hQ_spec _).2.2, (hQ_spec _).2.2, ?_, ?_, ?_⟩
      · have hc : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![P (tk 0), P (sk (Fin.last (k + 1))),
            Q (sk (Fin.last (k + 1))), Q (tk 0)] (P (sk 0))) (Q (sk 0)))
            (P (tk (0 : Fin (k + 1)).succ))) (Q (tk (0 : Fin (k + 1)).succ)) ∘ ![0, 4, 5, 3] =
            ![P (tk 0), P (sk 0), Q (sk 0), Q (tk 0)] := by funext r; fin_cases r <;> rfl
        rw [hc]; exact halpha_comp m (tk 0) (sk 0) (hle_k 0) rfl
      · have hc : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![P (tk 0), P (sk (Fin.last (k + 1))),
            Q (sk (Fin.last (k + 1))), Q (tk 0)] (P (sk 0))) (Q (sk 0)))
            (P (tk (0 : Fin (k + 1)).succ))) (Q (tk (0 : Fin (k + 1)).succ)) ∘ ![4, 6, 7, 5] =
            ![P (sk 0), P (tk (0 : Fin (k + 1)).succ), Q (tk (0 : Fin (k + 1)).succ), Q (sk 0)] :=
          by funext r; fin_cases r <;> rfl
        rw [hc, he_s0]; exact htheta_comp (sk 0) (tk (0 : Fin (k + 1)).succ) hlt_s0_t1 he_t1
      · have hc : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![P (tk 0), P (sk (Fin.last (k + 1))),
            Q (sk (Fin.last (k + 1))), Q (tk 0)] (P (sk 0))) (Q (sk 0)))
            (P (tk (0 : Fin (k + 1)).succ))) (Q (tk (0 : Fin (k + 1)).succ)) ∘ ![6, 1, 2, 7] =
            ![P (tk (0 : Fin (k + 1)).succ), P (sk (Fin.last (k + 1))),
              Q (sk (Fin.last (k + 1))), Q (tk (0 : Fin (k + 1)).succ)] :=
          by funext r; fin_cases r <;> rfl
        rw [hc, he_s0, he_t1]
        exact ihk (fun p => tk p.succ) (fun p => sk p.succ) (budget - m)
          (fun p => hle_k p.succ) (fun p => hrep_k p.succ) hrem_le
  -- Assemble `chiBarFormula`!
  have ht0_fin : t 0 = ⟨0, hh_pos⟩ := Fin.ext ht0
  have hslast_fin : s (Fin.last q) = ⟨h - 1, by omega⟩ := Fin.ext hslast
  have hsum_bd : ∑ p : Fin (q + 1), ((s p).val - (t p).val) ≤
      3 * Fintype.card (syntacticExtAlgebra V L).O := by
    have hle1 : ∑ p : Fin (q + 1), ((s p).val - (t p).val) ≤
        ∑ p : Fin (q + 1), ((s p).val - (t p).val + 1) :=
      Finset.sum_le_sum fun p _ => Nat.le_succ _
    omega
  have hch_tot := hchain_comp q t s (3 * Fintype.card (syntacticExtAlgebra V L).O) hle_ts hrep
    hsum_bd
  rw [ht0_fin, hslast_fin, hP0, hQ0, hPlast, hQlast, heSeq_last] at hch_tot
  have he0_eq : eSeq ⟨0, hh_pos⟩ = (syntacticHom V L).toFunO cOuter := by
    dsimp only [eSeq]
    have h1 : strictCtx ⟨0, hh_pos⟩ ⟨0, hh_pos⟩ (Nat.zero_le _) = 1 :=
      Context.ext (strictLeft_self _ _) (strictRight_self _ _)
    rw [h1, mul_one]
  rw [he0_eq] at hch_tot
  simp only [chiBarFormula, OracleFOFormula.realize_and, OracleFOFormula.realize_ofWordFO,
    WordFOFormula.realize_leOfAdd, WordFOFormula.realize_ltOfAdd,
      OracleFOFormula.realize_matchRel,
    OracleFOFormula.realize_listOr, List.mem_flatMap, List.mem_filterMap, Finset.mem_toList,
    Finset.mem_univ, true_and, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨hxx', hx'y', hy'y, hmxy, hmx'y',
    .and (.letter w[x] 0) (.and (.letter w[y] 3)
      (OracleFOFormula.listOr ((List.range (Fintype.card (syntacticExtAlgebra V L).O + 1)).map
        fun q' => strictChain V L vForm ηPrev q' (3 * Fintype.card (syntacticExtAlgebra V L).O)
          ((syntacticHom V L).toFunO cOuter) e))),
    ⟨w[x], w[y], ?_⟩, ?_⟩
  · simp only [hmxy.2.1, hmxy.2.2.1, ↓reduceDIte]; rfl
  · simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_letter,
        OracleFOFormula.realize_listOr,
      List.mem_map, List.mem_range, Matrix.cons_val_zero, Matrix.cons_val]
    exact ⟨trivial, trivial, _, ⟨q, by omega, rfl⟩, hch_tot⟩


end OracleChiBarSec

end Papers.arxiv_2302_13116
