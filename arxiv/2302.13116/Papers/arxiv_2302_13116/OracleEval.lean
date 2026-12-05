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

public import Papers.arxiv_2302_13116.OracleChiBar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Recursive Oracle Evaluation Formulas (`oracleEvalFormulaPair`)

This module constructs the recursive oracle evaluation formulas
$\overline{\eta}_{d, r}$ and $\overline{\eta}_{d, r}^\uparrow$
(`oracleEvalFormulaPair`) from Section 5.4 (`longversion.tex:6254–6285, 6462–6473`) of
*"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`), proving soundness under every sub-matching `M ≤ matchingRel V w` and
completeness on reachable slices of nesting depth `≤ d` under `M = matchingRel V w`
(`realize_oracleEvalFormulaPair`).

## Main definitions

* `oracleEvalFormulaPair`

## Main results

* `realize_oracleEvalFormulaPair`
-/

public section

namespace Papers.arxiv_2302_13116

section OracleEvalSec

variable {α : Type} [Fintype α] (V : VPAlphabet α) (L : Language α)

/-! ### Recursive oracle evaluation formulas -/

/-- Recursive oracle evaluation formulas $\overline{\eta}_{d, r}$ and
$\overline{\eta}_{d, r}^\uparrow$ (`longversion.tex:6254–6285, 6462–6473`). -/
noncomputable def oracleEvalFormulaPair [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [Fintype (syntacticExtAlgebra V L).O] [DecidableEq (syntacticExtAlgebra V L).O]
    (hForm : SyntacticR V L → WordFOFormula (EvalHorizAlpha V L) 0)
    (vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0) :
    ℕ → (SyntacticR V L → OracleFOFormula α (NonSyncReachableO V L) 2) ×
        (SyntacticR V L → OracleFOFormula α (NonSyncReachableO V L) 2)
  | 0 => by
      classical
      let η₀ : SyntacticR V L → OracleFOFormula α (NonSyncReachableO V L) 2 := fun r =>
        OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 0 1))
          (OracleFOFormula.and
            (OracleFOFormula.all <| .imp
              (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 0 2))
                (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 2 1)))
              (OracleFOFormula.ofWordFO (kindPred V .int 2)))
            (oracleRelativizeInterval (lo := 0) (hi := 1)
              (fun b => OracleFOFormula.ofWordFO (tauZero V L b)) (hForm r)))
      exact (η₀, fun _ => .falsum)
  | d + 1 => by
      classical
      let η₀ := (oracleEvalFormulaPair hForm vForm 0).1
      let ηPrev := (oracleEvalFormulaPair hForm vForm d).1
      let ηUp : SyntacticR V L → OracleFOFormula α (NonSyncReachableO V L) 2 := fun r =>
        OracleFOFormula.and (.matchRel 0 1)
          (.ex (.ex (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 0 2))
            (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 2 3))
              (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 3 1))
                (OracleFOFormula.and (.matchRel 2 3)
                  (OracleFOFormula.listOr
                    (Finset.univ.toList.flatMap fun e : (syntacticExtAlgebra V L).O =>
                      Finset.univ.toList.filterMap fun r' : SyntacticR V L =>
                        if e.1 r' = r then
                          some (OracleFOFormula.and
                            ((chiBarFormula V L vForm ηPrev e).rename ![0, 2, 3, 1])
                            (oracleOpenEvalFormula V L η₀ r' 2 3))
                        else none))))))))
      let τ₁ := oracleTauOne V L ηUp
      let η : SyntacticR V L → OracleFOFormula α (NonSyncReachableO V L) 2 := fun r =>
        OracleFOFormula.and (OracleFOFormula.ofWordFO (wmFactorFormula V 0 1))
          (OracleFOFormula.and
            (OracleFOFormula.all <| .imp
              (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 0 2))
                (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 2 1))
                  (OracleFOFormula.and
                    (OracleFOFormula.not (OracleFOFormula.ofWordFO (enclosedFormula 0 1 2)))
                    (OracleFOFormula.ofWordFO (kindPred V .ret 2)))))
              (.ex (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 0 3))
                (OracleFOFormula.and (.matchRel 3 2)
                  (OracleFOFormula.listOr (Finset.univ.toList.map fun r' =>
                    (ηUp r').rename ![3, 2]))))))
            (oracleRelativizeInterval (lo := 0) (hi := 1) τ₁ (hForm r)))
      exact (η, ηUp)

/-- Soundness and completeness of `oracleEvalFormulaPair`:
* **Soundness** holds under ANY sub-relation `M ≤ matchingRel V w` (without nesting-depth
  side conditions).
* **Completeness** holds whenever `M = matchingRel V w`, `r` is $\varphi_L(L)$-reachable,
  and the slice has nesting depth `≤ d`. -/
theorem realize_oracleEvalFormulaPair [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [Fintype (syntacticExtAlgebra V L).O] [DecidableEq (syntacticExtAlgebra V L).O]
    {hForm : SyntacticR V L → WordFOFormula (EvalHorizAlpha V L) 0}
    (hh_fo : ∀ r, (hForm r).IsFOPlus)
    (hh_lang : ∀ r, (hForm r).language = evalHorizLang V L r)
    {vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0}
    (hv_ok : ∀ e : (syntacticExtAlgebra V L).O, IsVertSyncO V L e →
      (vForm e).IsFOPlus ∧ (vForm e).language = evalVertLang V L e)
    (w : List α) (M : Fin w.length → Fin w.length → Prop)
    (hM_sub : ∀ p q, M p q → matchingRel V w p q) (d : ℕ) :
    (∀ (x y : Fin w.length) (r : SyntacticR V L),
      (((oracleEvalFormulaPair V L hForm vForm d).1 r).Realize
          (fun k : Fin w.length => w[k]) M (fun z => langMe V L z.1) ![x, y] →
        ∃ (_ : x.val ≤ y.val) (hwm : WellMatched V ((w.drop x.val).take (y.val - x.val + 1))),
          (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ = r) ∧
      (M = matchingRel V w → ∀ (_ : x.val ≤ y.val)
        (hwm : WellMatched V ((w.drop x.val).take (y.val - x.val + 1))),
        IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L) r →
        nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ ≤ d →
        (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ = r →
        ((oracleEvalFormulaPair V L hForm vForm d).1 r).Realize
          (fun k : Fin w.length => w[k]) M (fun z => langMe V L z.1) ![x, y])) ∧
    (∀ (x y : Fin w.length) (r : SyntacticR V L),
      (((oracleEvalFormulaPair V L hForm vForm d).2 r).Realize
          (fun k : Fin w.length => w[k]) M (fun z => langMe V L z.1) ![x, y] →
        ∃ hm : matchingRel V w x y,
          (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1),
            wellMatched_slice_of_matchingRel hm⟩ = r) ∧
      (M = matchingRel V w → ∀ hm : matchingRel V w x y,
        IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L) r →
        nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1),
          wellMatched_slice_of_matchingRel hm⟩ ≤ d →
        (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1),
          wellMatched_slice_of_matchingRel hm⟩ = r →
        ((oracleEvalFormulaPair V L hForm vForm d).2 r).Realize
          (fun k : Fin w.length => w[k]) M (fun z => langMe V L z.1) ![x, y])) := by
  let O : NonSyncReachableO V L → Language (Option α) := fun z => langMe V L z.1
  let wf : Fin w.length → α := fun k => w[k]
  have hall_int_of_nd0 : ∀ (u : WellMatchedWord V), nestingDepth u ≤ 0 →
      ∀ c ∈ u.val, V.IsInt c := by
    intro u hnd0
    obtain ⟨s, hnm, hsto⟩ := exists_nestingMaximalStair u
    cases s with
    | base w' hw' =>
      have hval : w'.val = u.val := congrArg WellMatchedWord.val hsto
      exact fun c hc => hw' c (hval ▸ hc)
    | step x₀ y₀ a b ha hb rest =>
      have h1 := (WordStair.step x₀ y₀ a b ha hb rest).nestingDepth_toWord_eq_wrappedWord_zero hnm
      rw [hsto] at h1
      have hww : (WordStair.step x₀ y₀ a b ha hb rest).wrappedWord 0 =
          (Context.ofCallRet ha hb).apply rest.toWord := rfl
      rw [hww] at h1
      have hpos := nestingDepth_wrap_pos ha hb rest.toWord
      omega
  -- Base case `d = 0` proved once and reused inside the inductive step for `η₀`.
  have hbase : ∀ (x y : Fin w.length) (r : SyntacticR V L),
      (((oracleEvalFormulaPair V L hForm vForm 0).1 r).Realize wf M O ![x, y] →
        ∃ (hle : x.val ≤ y.val) (hwm : WellMatched V ((w.drop x.val).take (y.val - x.val + 1))),
          nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ ≤ 0 ∧
          (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ = r) ∧
      (∀ (hle : x.val ≤ y.val) (hwm : WellMatched V ((w.drop x.val).take (y.val - x.val + 1))),
        nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ ≤ 0 →
        (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ = r →
        ((oracleEvalFormulaPair V L hForm vForm 0).1 r).Realize wf M O ![x, y]) := by
    intro x y r
    have htau0 : ∀ (hle : x.val ≤ y.val)
        (hint : ∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val → V.IsInt w[z]),
        (∀ (z : Fin w.length) (hz1 : x.val ≤ z.val) (hz2 : z.val ≤ y.val) (b : EvalHorizAlpha V L),
          (OracleFOFormula.ofWordFO (tauZero V L b)).Realize wf M O (Fin.snoc ![x, y] z) ↔
            topLevelEvalWord V L w x y ⟨z.val - x.val, by omega⟩ = b) := by
      intro hle hint z hz1 hz2 b
      rw [OracleFOFormula.realize_ofWordFO]
      have hnot_enc : ¬ IsEnclosedIn V w x y z := by
        rintro ⟨p, _, hp, _, hm, hpz, _⟩
        have h1 : V.kind w[p] = .int := hint p hp (by omega)
        have h2 : V.kind w[p] = .call := hm.2.1
        rw [h2] at h1; cases h1
      have htop : topLevelEvalWord V L w x y ⟨z.val - x.val, by omega⟩ =
          some ⟨(syntacticHom V L).toFunR ⟨[w[z]], .int (hint z hz1 hz2)⟩,
            ⟨[w[z]], .int (hint z hz1 hz2)⟩, by simp, rfl⟩ := by
        rw [topLevelEvalWord_eq V L w x y _ z (by dsimp only; omega)]
        simp only [hnot_enc, not_false_eq_true, ↓reduceIte, hint z hz1 hz2, ↓reduceDIte]
      rw [htop]
      cases b with
      | none => simp [tauZero_none]
      | some s =>
        simp only [tauZero_some, WordFOFormula.realize_listOr, List.mem_map,
          List.mem_filter,
          Finset.mem_toList, Finset.mem_univ, true_and, Option.some.injEq, Subtype.ext_iff]
        constructor
        · rintro ⟨_, ⟨c, hc, rfl⟩, hlet⟩
          have hwc : w[z] = c := hlet; subst hwc
          simp only [hint z hz1 hz2, ↓reduceDIte, decide_eq_true_eq] at hc; exact hc
        · intro heq
          refine ⟨.letter w[z] 2, ⟨w[z], ?_, rfl⟩, ?_⟩
          · simp only [hint z hz1 hz2, ↓reduceDIte, decide_eq_true_eq]; exact heq
          · change wf (Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 2) = w[z]; rfl
    have hwm_of_int : ∀ (hle : x.val ≤ y.val),
        (∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val → V.IsInt w[z]) →
        ∃ hwm : WellMatched V ((w.drop x.val).take (y.val - x.val + 1)),
          nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ = 0 := by
      intro hle hint
      have hall_int : ∀ c ∈ (w.drop x.val).take (y.val - x.val + 1), V.IsInt c := by
        intro c hc
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hc
        have hy_lt := y.isLt
        have ht_lt : t < y.val - x.val + 1 := by
          simp only [List.length_take, List.length_drop] at ht; omega
        rw [List.getElem_take, List.getElem_drop]
        exact hint ⟨x.val + t, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      have hwm : WellMatched V ((w.drop x.val).take (y.val - x.val + 1)) := by
        clear hle hint
        generalize (w.drop x.val).take (y.val - x.val + 1) = l at hall_int ⊢
        induction l with
        | nil => exact .nil
        | cons c rest ihr =>
          exact WellMatched.append (.int (hall_int c List.mem_cons_self))
            (ihr fun a ha => hall_int a (List.mem_cons_of_mem _ ha))
      exact ⟨hwm, nestingDepth_eq_zero_of_all_int ⟨_, hwm⟩ hall_int⟩
    constructor
    · intro hreal
      simp only [oracleEvalFormulaPair, OracleFOFormula.realize_and,
        OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_leOfAdd,
        OracleFOFormula.realize_all,
              OracleFOFormula.realize_imp, realize_kindPred,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hreal
      obtain ⟨hle, hall, hrel⟩ := hreal
      have hint : ∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val → V.IsInt w[z] :=
        fun z h1 h2 => hall z ⟨h1, h2⟩
      obtain ⟨hwm, hnd0⟩ := hwm_of_int hle hint
      have hmem := (realize_oracleRelativizeInterval_sentence
        (lo := (0 : Fin 2)) (hi := (1 : Fin 2))
        (ctx := ![x, y]) hle (htau0 hle hint) (hForm r) (hh_fo r)).mp hrel
      rw [hh_lang r] at hmem
      have hspec := topLevelEvalWord_spec (L := L) w x y hle hwm
      have hev : evalHorizHom V L
          (FreeMonoid.ofList (List.ofFn (topLevelEvalWord V L w x y))) = r := hmem.2
      rw [hspec.2.1] at hev
      exact ⟨hle, hwm, by omega, hev⟩
    · intro hle hwm hnd hev
      have hint : ∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val → V.IsInt w[z] := by
        intro z hz1 hz2
        have hz_mem : w[z] ∈ (w.drop x.val).take (y.val - x.val + 1) := by
          have hy_lt := y.isLt
          have h1 : ((w.drop x.val).take (y.val - x.val + 1))[z.val - x.val]'(by simp; omega) =
              w[z] := by rw [List.getElem_take, List.getElem_drop]; congr 1; omega
          rw [← h1]; exact List.getElem_mem _
        exact hall_int_of_nd0 ⟨_, hwm⟩ hnd w[z] hz_mem
      simp only [oracleEvalFormulaPair, OracleFOFormula.realize_and,
        OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_leOfAdd,
        OracleFOFormula.realize_all,
              OracleFOFormula.realize_imp, realize_kindPred,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨hle, fun z ⟨h1, h2⟩ => hint z h1 h2, ?_⟩
      refine (realize_oracleRelativizeInterval_sentence (lo := (0 : Fin 2)) (hi := (1 : Fin 2))
        (ctx := ![x, y]) hle (htau0 hle hint) (hForm r) (hh_fo r)).mpr ?_
      rw [hh_lang r]
      have hspec := topLevelEvalWord_spec (L := L) w x y hle hwm
      exact ⟨hspec.1, hspec.2.1.trans hev⟩
  induction d with
  | zero =>
    refine ⟨fun x y r => ⟨fun h => let ⟨hle, hwm, _, hev⟩ := (hbase x y r).1 h; ⟨hle, hwm, hev⟩,
      fun _ hle hwm _ hnd hev => (hbase x y r).2 hle hwm hnd hev⟩, fun x y r => ⟨?_, ?_⟩⟩
    · intro h; simp [oracleEvalFormulaPair] at h
    · intro _ hm _ hnd
      have hEq : (⟨(w.drop x.val).take (y.val - x.val + 1),
            wellMatched_slice_of_matchingRel hm⟩ : WellMatchedWord V) =
          (Context.ofCallRet hm.2.1 hm.2.2.1).apply
            ⟨(w.drop (x.val + 1)).take (y.val - x.val - 1), hm.2.2.2⟩ :=
        WellMatchedWord.ext (by simp [Context.apply_val, slice_wrap_ub w hm.1])
      rw [hEq] at hnd
      have hpos := nestingDepth_wrap_pos hm.2.1 hm.2.2.1
        ⟨(w.drop (x.val + 1)).take (y.val - x.val - 1), hm.2.2.2⟩
      omega
  | succ d ih =>
    let ηPrev := (oracleEvalFormulaPair V L hForm vForm d).1
    let ηUp := (oracleEvalFormulaPair V L hForm vForm (d + 1)).2
    have hUp_spec : ∀ (x y : Fin w.length) (r : SyntacticR V L),
        ((ηUp r).Realize wf M O ![x, y] →
          ∃ hm : matchingRel V w x y,
            (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1),
              wellMatched_slice_of_matchingRel hm⟩ = r) ∧
        (M = matchingRel V w → ∀ hm : matchingRel V w x y,
          IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L) r →
          nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1),
            wellMatched_slice_of_matchingRel hm⟩ ≤ d + 1 →
          (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1),
            wellMatched_slice_of_matchingRel hm⟩ = r →
          (ηUp r).Realize wf M O ![x, y]) := by
      intro x y r
      constructor
      · intro hup_r
        dsimp only [ηUp] at hup_r
        rw [oracleEvalFormulaPair] at hup_r
        simp only [OracleFOFormula.realize_and,
          OracleFOFormula.realize_matchRel,
                OracleFOFormula.realize_ex,
          OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_leOfAdd,
          WordFOFormula.realize_ltOfAdd, OracleFOFormula.realize_listOr, List.mem_flatMap,
          List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hup_r
        obtain ⟨hMxy, x', y', hxx', hx'y', hy'y, hMx'y', _, ⟨e, r', hopt⟩, hpair⟩ := hup_r
        split_ifs at hopt with her
        injection hopt with hform; subst hform
        simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_rename,
          realize_oracleOpenEvalFormula] at hpair
        have hcomp : Fin.snoc (Fin.snoc ![x, y] x') y' ∘ ![0, 2, 3, 1] = ![x, x', y', y] := by
          funext k; fin_cases k <;> rfl
        have hs2 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![x, y] x') y' 2 = x' := rfl
        have hs3 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![x, y] x') y' 3 = y' := rfl
        rw [hcomp, hs2, hs3] at hpair
        obtain ⟨hchi_r, hopen_r⟩ := hpair
        obtain ⟨_, _, _, hmxy, hmx'y', hwm_ctx, hev_ctx⟩ :=
          chiBarFormula_sound V L hv_ok hM_sub (fun a b r => (ih.1 a b r).1) e x x' y' y hchi_r
        have hinner_ev : (syntacticHom V L).toFunR
            ⟨(w.drop (x'.val + 1)).take (y'.val - x'.val - 1), hmx'y'.2.2.2⟩ = r' := by
          rcases hopen_r with ⟨rfl, hadj⟩ | ⟨a', b', ha', hb', hle', hη₀⟩
          · have hnil : (w.drop (x'.val + 1)).take (y'.val - x'.val - 1) = [] := by
              rw [show y'.val - x'.val - 1 = 0 by omega, List.take_zero]
            rw [show (⟨_, hmx'y'.2.2.2⟩ : WellMatchedWord V) = 1 from WellMatchedWord.ext hnil,
              map_one]
          · obtain ⟨_, hwm0, _, hev0⟩ := (hbase a' b' r').1 hη₀
            have heq_sl : (w.drop (x'.val + 1)).take (y'.val - x'.val - 1) =
                (w.drop a'.val).take (b'.val - a'.val + 1) := by rw [ha']; congr 1; omega
            rw [show (⟨_, hmx'y'.2.2.2⟩ : WellMatchedWord V) = ⟨_, hwm0⟩ from
              WellMatchedWord.ext heq_sl]
            exact hev0
        have happly_eq : (⟨(w.drop x.val).take (x'.val - x.val + 1),
            (w.drop y'.val).take (y.val - y'.val + 1), hwm_ctx⟩ : Context V).apply
              ⟨(w.drop (x'.val + 1)).take (y'.val - x'.val - 1), hmx'y'.2.2.2⟩ =
            ⟨(w.drop x.val).take (y.val - x.val + 1), wellMatched_slice_of_matchingRel hmxy⟩ := by
          apply WellMatchedWord.ext
          simp only [Context.apply_val]
          have h1 := slice_concat_ub w (a := x.val) (b := y'.val) (c := y.val + 1)
            (by omega) (by omega) y.isLt
          have h2 := slice_concat_ub w (a := x.val) (b := x'.val + 1) (c := y'.val)
            (by omega) hx'y' (le_of_lt y'.isLt)
          rw [show y.val + 1 - x.val = y.val - x.val + 1 by omega,
            show y.val + 1 - y'.val = y.val - y'.val + 1 by omega] at h1
          rw [show x'.val + 1 - x.val = x'.val - x.val + 1 by omega,
            show y'.val - (x'.val + 1) = y'.val - x'.val - 1 by omega] at h2
          rw [h1, h2]
        exact ⟨hmxy, by rw [← happly_eq, ← (syntacticHom V L).map_apply, hev_ctx, hinner_ev, her]⟩
      · intro hMeq_all hmxy hr_reach hnd hev
        subst hMeq_all
        let innerW : WellMatchedWord V :=
          ⟨(w.drop (x.val + 1)).take (y.val - x.val - 1), hmxy.2.2.2⟩
        obtain ⟨s_in, hs_in_nm, hs_in_to⟩ := exists_nestingMaximalStair innerW
        let s : WordStair V := .step 1 1 w[x] w[y] hmxy.2.1 hmxy.2.2.1 s_in
        have hs_nm : s.IsNestingMaximal := ⟨by
          have : (Context.ofPair (1 : WellMatchedWord V) 1).apply
              ((Context.ofCallRet hmxy.2.1 hmxy.2.2.1).apply s_in.toWord) =
              (Context.ofCallRet hmxy.2.1 hmxy.2.2.1).apply s_in.toWord :=
            WellMatchedWord.ext (by simp [Context.apply_val])
          rw [this], hs_in_nm⟩
        have hs_to : s.toWord = ⟨(w.drop x.val).take (y.val - x.val + 1),
            wellMatched_slice_of_matchingRel hmxy⟩ := by
          apply WellMatchedWord.ext
          simp only [s, WordStair.toWord_step, Context.ofPair_left,
            Context.ofPair_right, Context.ofCallRet_left, Context.ofCallRet_right,
              Context.apply_val,
            hs_in_to, innerW]
          change [] ++ ([w[x]] ++ (w.drop (x.val + 1)).take (y.val - x.val - 1) ++ [w[y]]) ++ [] = _
          simp only [List.nil_append, List.append_nil]
          exact (slice_wrap_ub w hmxy.1).symm
        obtain ⟨hhill_le, hbot_int⟩ :=
          exists_nestingMaximal_bottom_hills hs_nm (by rw [hs_to]; exact hnd)
        obtain ⟨x', y', hxx', hx'y', hy'y, hmx'y', hinner_int, hhills⟩ :=
          stair_bottom_pivots w s x y hmxy (by simp [s]) hs_to hhill_le hbot_int
            ⟨rfl, rfl⟩
        have hwm_ctx : WellMatched V ((w.drop x.val).take (x'.val - x.val + 1) ++
            (w.drop y'.val).take (y.val - y'.val + 1)) :=
          (matchingRel_eq_on_ctx (M := matchingRel V w) (fun _ _ h => h) hxx' hx'y' hy'y hmxy
            hmx'y' (matchingRel_ctx_partners hxx' hx'y' hy'y hmxy hmx'y')).1
        let c : Context V :=
          ⟨(w.drop x.val).take (x'.val - x.val + 1),
           (w.drop y'.val).take (y.val - y'.val + 1), hwm_ctx⟩
        let u' : WellMatchedWord V :=
          ⟨(w.drop (x'.val + 1)).take (y'.val - x'.val - 1), hmx'y'.2.2.2⟩
        let e : (syntacticExtAlgebra V L).O := (syntacticHom V L).toFunO c
        let r' : SyntacticR V L := (syntacticHom V L).toFunR u'
        have happly_eq : c.apply u' =
            ⟨(w.drop x.val).take (y.val - x.val + 1), wellMatched_slice_of_matchingRel hmxy⟩ := by
          apply WellMatchedWord.ext
          simp only [c, u', Context.apply_val]
          have h1 := slice_concat_ub w (a := x.val) (b := y'.val) (c := y.val + 1)
            (by omega) (by omega) y.isLt
          have h2 := slice_concat_ub w (a := x.val) (b := x'.val + 1) (c := y'.val)
            (by omega) hx'y' (le_of_lt y'.isLt)
          rw [show y.val + 1 - x.val = y.val - x.val + 1 by omega,
            show y.val + 1 - y'.val = y.val - y'.val + 1 by omega] at h1
          rw [show x'.val + 1 - x.val = x'.val - x.val + 1 by omega,
            show y'.val - (x'.val + 1) = y'.val - x'.val - 1 by omega] at h2
          rw [h1, h2]
        have her : e.1 r' = r := by
          rw [← hev, ← happly_eq, ← (syntacticHom V L).map_apply]
        have he_reach : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e :=
          ⟨r', her ▸ hr_reach⟩
        have hchi_r := chiBarFormula_complete V L hv_ok (fun a b r => (ih.1 a b r).1)
          (fun a b r => (ih.1 a b r).2 rfl) hxx' hx'y' hy'y hmxy hmx'y' hwm_ctx rfl he_reach hhills
        dsimp only [ηUp]
        rw [oracleEvalFormulaPair]
        simp only [OracleFOFormula.realize_and,
          OracleFOFormula.realize_matchRel,
                OracleFOFormula.realize_ex,
          OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_leOfAdd,
          WordFOFormula.realize_ltOfAdd, OracleFOFormula.realize_listOr, List.mem_flatMap,
          List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨hmxy, x', y', hxx', hx'y', hy'y, hmx'y',
          OracleFOFormula.and ((chiBarFormula V L vForm ηPrev e).rename ![0, 2, 3, 1])
            (oracleOpenEvalFormula V L (oracleEvalFormulaPair V L hForm vForm 0).1 r' 2 3),
          ⟨e, r', by simp only [her, ↓reduceIte]; rfl⟩, ?_⟩
        simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_rename,
          realize_oracleOpenEvalFormula]
        have hcomp : Fin.snoc (Fin.snoc ![x, y] x') y' ∘ ![0, 2, 3, 1] = ![x, x', y', y] := by
          funext k; fin_cases k <;> rfl
        have hs2 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![x, y] x') y' 2 = x' := rfl
        have hs3 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![x, y] x') y' 3 = y' := rfl
        rw [hcomp, hs2, hs3]
        refine ⟨hchi_r, ?_⟩
        by_cases hadj : y'.val = x'.val + 1
        · left
          have hnil : u' = 1 := WellMatchedWord.ext (by
            simp only [u', show y'.val - x'.val - 1 = 0 by omega, List.take_zero]; rfl)
          exact ⟨by dsimp only [r']; rw [hnil, map_one], hadj⟩
        · right
          let a' : Fin w.length := ⟨x'.val + 1, by omega⟩
          let b' : Fin w.length := ⟨y'.val - 1, by omega⟩
          have heq : (w.drop a'.val).take (b'.val - a'.val + 1) = u'.val := by
            dsimp only [a', b', u']; congr 1; omega
          have hwm' : WellMatched V ((w.drop a'.val).take (b'.val - a'.val + 1)) := heq ▸ u'.prop
          have hEqW : (⟨_, hwm'⟩ : WellMatchedWord V) = u' := WellMatchedWord.ext heq
          have hnd0 : nestingDepth ⟨(w.drop a'.val).take (b'.val - a'.val + 1), hwm'⟩ ≤ 0 := by
            rw [hEqW, nestingDepth_eq_zero_of_all_int u' hinner_int]
          exact ⟨a', b', rfl, by dsimp only [b']; omega, by dsimp only [a', b']; omega,
            (hbase a' b' r').2 (by dsimp only [a', b']; omega) hwm' hnd0 (by rw [hEqW])⟩
    -- Prove `oracleTauOne` matches `topLevelEvalWord`.
    have htau1_sound : ∀ (x y : Fin w.length) (hle : x.val ≤ y.val),
        (∀ p q : Fin w.length, x.val ≤ p.val → p.val ≤ y.val → x.val ≤ q.val → q.val ≤ y.val →
          (M p q ↔ matchingRel V w p q)) →
        (∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val →
          ¬ IsEnclosedIn V w x y z → V.IsRet w[z] →
          ∃ p : Fin w.length, x.val ≤ p.val ∧ M p z ∧
            ∃ r' : SyntacticR V L, (ηUp r').Realize wf M O ![p, z]) →
        ∀ (z : Fin w.length) (hz1 : x.val ≤ z.val) (hz2 : z.val ≤ y.val) (b : EvalHorizAlpha V L),
          (oracleTauOne V L ηUp b).Realize wf M O (Fin.snoc ![x, y] z) ↔
            topLevelEvalWord V L w x y ⟨z.val - x.val, by omega⟩ = b := by
      intro x y hle hMeq hret_ok z hz1 hz2 b
      have henc_iff : (OracleFOFormula.ofWordFO (ι := NonSyncReachableO V L)
          (enclosedFormula 0 1 2)).Realize wf M O (Fin.snoc ![x, y] z) ↔
            IsEnclosedIn V w x y z := by
        rw [OracleFOFormula.realize_ofWordFO, realize_enclosedFormula]
        simp only [isEnclosedIn_iff]
        have hs0 : Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 0 = x := rfl
        have hs1 : Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 1 = y := rfl
        have hs2 : Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 2 = z := rfl
        rw [hs0, hs1, hs2]
        constructor
        · rintro ⟨p, q, hp, hq, hM, h1, h2⟩; exact ⟨p, q, hp, hq, hM_sub p q hM, h1, h2⟩
        · rintro ⟨p, q, hp, hq, hm, h1, h2⟩
          exact ⟨p, q, hp, hq, (hMeq p q hp (by omega) (by omega) hq).mpr hm, h1, h2⟩
      rw [topLevelEvalWord_eq V L w x y _ z (by dsimp only; omega)]
      cases b with
      | none =>
        simp only [oracleTauOne_none, OracleFOFormula.realize_or, henc_iff,
          OracleFOFormula.realize_ofWordFO, realize_kindPred]
        have hs2 : Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 2 = z := rfl
        rw [hs2]
        by_cases henc : IsEnclosedIn V w x y z
        · simp [henc]
        · simp only [henc, false_or, not_false_eq_true, ↓reduceIte]
          cases hk : V.kind w[z] with
          | call =>
            have hni : ¬ V.IsInt w[z] := fun h => by
              change V.kind w[z] = .int at h; rw [hk] at h; cases h
            have hnr : ¬ ∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p z := by
              rintro ⟨p, _, hm⟩; have hr : V.kind w[z] = .ret := hm.2.2.1; rw [hk] at hr; cases hr
            simp only [hni, hnr, ↓reduceDIte]
          | int =>
            have hint : V.IsInt w[z] := hk
            simp only [hint, ↓reduceDIte]
            exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
          | ret =>
            have hret : V.IsRet w[z] := hk
            have hni : ¬ V.IsInt w[z] := fun h => by
              change V.kind w[z] = .int at h; rw [hk] at h; cases h
            obtain ⟨p, hp1, hMpz, _⟩ := hret_ok z hz1 hz2 henc hret
            have hexp : ∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p z :=
              ⟨p, hp1, hM_sub p z hMpz⟩
            simp only [hni, hexp, ↓reduceDIte]
            exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | some s =>
        simp only [oracleTauOne_some, OracleFOFormula.realize_and,
          OracleFOFormula.realize_not,
          henc_iff, OracleFOFormula.realize_or, OracleFOFormula.realize_listOr, List.mem_map,
          List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
              OracleFOFormula.realize_matchRel,
                  OracleFOFormula.realize_ex,
          OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_leOfAdd,
          OracleFOFormula.realize_rename]
        by_cases henc : IsEnclosedIn V w x y z
        · simp [henc]
        · simp only [henc, not_false_eq_true, true_and, ↓reduceIte]
          cases hk : V.kind w[z] with
          | int =>
            have hint : V.IsInt w[z] := hk
            simp only [hint, ↓reduceDIte, Option.some.injEq, Subtype.ext_iff]
            constructor
            · rintro (⟨_, ⟨c, hc, rfl⟩, hlet⟩ | ⟨p, _, hMpz, _⟩)
              · have hwc : w[z] = c := hlet
                subst hwc
                simp only [hint, ↓reduceDIte, decide_eq_true_eq] at hc; exact hc
              · exfalso
                have hr : V.kind w[z] = .ret := (hM_sub p z hMpz).2.2.1
                rw [hk] at hr; cases hr
            · intro heq
              left
              refine ⟨.letter w[z] 2, ⟨w[z], ?_, rfl⟩, ?_⟩
              · simp only [hint, ↓reduceDIte, decide_eq_true_eq]; exact heq
              · change wf (Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 2) = w[z]; rfl
          | call =>
            have hni : ¬ V.IsInt w[z] := fun h => by
              change V.kind w[z] = .int at h; rw [hk] at h; cases h
            have hnr : ¬ ∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p z := by
              rintro ⟨p, _, hm⟩; have hr : V.kind w[z] = .ret := hm.2.2.1; rw [hk] at hr; cases hr
            simp only [hni, ↓reduceDIte, hnr, reduceCtorEq, iff_false]
            rintro (⟨_, ⟨c, hc, rfl⟩, hlet⟩ | ⟨p, _, hMpz, _⟩)
            · have hwc : w[z] = c := hlet
              have hni_c : ¬ V.IsInt c := fun h => by
                change V.kind c = .int at h; rw [← hwc, hk] at h; cases h
              simp [hni_c] at hc
            · have hr : V.kind w[z] = .ret := (hM_sub p z hMpz).2.2.1; rw [hk] at hr; cases hr
          | ret =>
            have hret : V.IsRet w[z] := hk
            have hni : ¬ V.IsInt w[z] := fun h => by
              change V.kind w[z] = .int at h; rw [hk] at h; cases h
            obtain ⟨p₀, hp₀1, hMp₀z, r₀, hup₀⟩ := hret_ok z hz1 hz2 henc hret
            have hexp : ∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p z :=
              ⟨p₀, hp₀1, hM_sub p₀ z hMp₀z⟩
            simp only [hni, ↓reduceDIte, hexp, Option.some.injEq, Subtype.ext_iff]
            have hch_eq : Classical.choose hexp = p₀ :=
              matchingRel_unique_left (Classical.choose_spec hexp).2 (hM_sub p₀ z hMp₀z)
            constructor
            · rintro (⟨_, ⟨c, hc, rfl⟩, hlet⟩ | ⟨p, hp1, hMpz, hup⟩)
              · exfalso
                have hwc : w[z] = c := hlet
                have hni_c : ¬ V.IsInt c := fun h => by
                  change V.kind c = .int at h; rw [← hwc, hk] at h; cases h
                simp [hni_c] at hc
              · have hcomp : Fin.snoc (Fin.snoc ![x, y] z) p ∘ ![3, 2] = ![p, z] := by
                  funext k; fin_cases k <;> rfl
                rw [hcomp] at hup
                obtain ⟨hmpz, hev_s⟩ := (hUp_spec p z s.1).1 hup
                have hpeq : Classical.choose hexp = p :=
                  matchingRel_unique_left (Classical.choose_spec hexp).2 hmpz
                rw [← hev_s]; congr 1; apply WellMatchedWord.ext; simp [hpeq]
            · intro heq
              right
              have hcomp : Fin.snoc (Fin.snoc ![x, y] z) p₀ ∘ ![3, 2] = ![p₀, z] := by
                funext k; fin_cases k <;> rfl
              obtain ⟨hmp₀z, hev_r₀⟩ := (hUp_spec p₀ z r₀).1 hup₀
              have hr₀s : r₀ = s.1 := by
                rw [← hev_r₀, ← heq]; congr 1; apply WellMatchedWord.ext; simp [hch_eq]
              refine ⟨p₀, hp₀1, hMp₀z, ?_⟩
              rw [hcomp, ← hr₀s]; exact hup₀
    -- Combine `η` and `ηUp` for `d + 1`.
    have hη_unfold : ∀ r', (oracleEvalFormulaPair V L hForm vForm (d + 1)).1 r' =
        OracleFOFormula.and (OracleFOFormula.ofWordFO (wmFactorFormula V 0 1))
          (OracleFOFormula.and
            (OracleFOFormula.all <| .imp
              (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 0 2))
                (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 2 1))
                  (OracleFOFormula.and
                    (OracleFOFormula.not (OracleFOFormula.ofWordFO (enclosedFormula 0 1 2)))
                    (OracleFOFormula.ofWordFO (kindPred V .ret 2)))))
              (.ex (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 0 3))
                (OracleFOFormula.and (.matchRel 3 2)
                  (OracleFOFormula.listOr (Finset.univ.toList.map fun r'' =>
                    (ηUp r'').rename ![3, 2]))))))
            (oracleRelativizeInterval (lo := 0) (hi := 1) (oracleTauOne V L ηUp) (hForm r'))) := by
      intro r'; dsimp only [ηUp]; rw [oracleEvalFormulaPair]
    refine ⟨fun x y r => ⟨?_, ?_⟩, hUp_spec⟩
    · intro hη_r
      rw [hη_unfold r] at hη_r
      simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_ofWordFO,
        realize_wmFactorFormula, OracleFOFormula.realize_all,
          OracleFOFormula.realize_matchRel,
              OracleFOFormula.realize_imp,
                OracleFOFormula.realize_ex,
        WordFOFormula.realize_leOfAdd, OracleFOFormula.realize_not, realize_enclosedFormula,
        realize_kindPred, OracleFOFormula.realize_listOr, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and, Matrix.cons_val_zero, Matrix.cons_val_one] at hη_r
      obtain ⟨⟨hle, hcall, hret⟩, hall_ret, hrel⟩ := hη_r
      obtain ⟨hwm, hMeq⟩ := matchingRel_eq_on_slice hM_sub hle hcall hret
      have hret_ok : ∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val →
          ¬ IsEnclosedIn V w x y z → V.IsRet w[z] →
          ∃ p : Fin w.length, x.val ≤ p.val ∧ M p z ∧
            ∃ r' : SyntacticR V L, (ηUp r').Realize wf M O ![p, z] := by
        intro z hz1 hz2 hne hrz
        have hne_M : ¬ ∃ p q : Fin w.length, x.val ≤ p.val ∧ q.val ≤ y.val ∧ M p q ∧
            p.val < z.val ∧ z.val < q.val := by
          rintro ⟨p, q, hp, hq, hM, h1, h2⟩; exact hne ⟨p, q, hp, hq, hM_sub p q hM, h1, h2⟩
        obtain ⟨p, hp1, hMpz, _, ⟨r', rfl⟩, hup⟩ := hall_ret z ⟨hz1, hz2, hne_M, hrz⟩
        have hcomp : Fin.snoc (Fin.snoc ![x, y] z) p ∘ ![3, 2] = ![p, z] := by
          funext k; fin_cases k <;> rfl
        rw [OracleFOFormula.realize_rename, hcomp] at hup
        exact ⟨p, hp1, hMpz, r', hup⟩
      have hmem := (realize_oracleRelativizeInterval_sentence
        (lo := (0 : Fin 2)) (hi := (1 : Fin 2))
        (ctx := ![x, y]) hle (htau1_sound x y hle hMeq hret_ok) (hForm r) (hh_fo r)).mp hrel
      rw [hh_lang r] at hmem
      have hspec := topLevelEvalWord_spec (L := L) w x y hle hwm
      have hev : evalHorizHom V L
          (FreeMonoid.ofList (List.ofFn (topLevelEvalWord V L w x y))) = r := hmem.2
      rw [hspec.2.1] at hev
      exact ⟨hle, hwm, hev⟩
    · intro hMeq_all hle hwm hr_reach hnd hev
      subst hMeq_all
      have hspec := topLevelEvalWord_spec (L := L) w x y hle hwm
      have hret_ok : ∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val →
          ¬ IsEnclosedIn V w x y z → V.IsRet w[z] →
          ∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p z ∧
            ∃ r' : SyntacticR V L, (ηUp r').Realize wf (matchingRel V w) O ![p, z] := by
        intro z hz1 hz2 hne hrz
        obtain ⟨p, hp1, _, hmpz⟩ := (wellMatched_slice_matchingRel_partners hle hwm).2 z hz1 hz2 hrz
        have hnd_p := (hspec.2.2 (d + 1)).mp hnd p z hp1 hz2 hmpz hne
        -- Reachability of the top-level wrapped subword `w[p..z]` inside `w[x..y]`:
        let pre := (w.drop x.val).take (p.val - x.val)
        let mid := (w.drop p.val).take (z.val - p.val + 1)
        let suf := (w.drop (z.val + 1)).take (y.val - z.val)
        have hsplit : (w.drop x.val).take (y.val - x.val + 1) = pre ++ mid ++ suf := by
          have hmpz1 := hmpz.1
          have hzlt := z.isLt; have hylt := y.isLt
          have h1 := slice_concat_ub w (a := x.val) (b := z.val + 1) (c := y.val + 1)
            (by omega) (by omega) hylt
          have h2 := slice_concat_ub w (a := x.val) (b := p.val) (c := z.val + 1)
            hp1 (by omega) hzlt
          rw [show y.val + 1 - x.val = y.val - x.val + 1 by omega,
            show y.val + 1 - (z.val + 1) = y.val - z.val by omega,
            show z.val + 1 - x.val = z.val - x.val + 1 by omega] at h1
          rw [show z.val + 1 - x.val = z.val - x.val + 1 by omega,
            show z.val + 1 - p.val = z.val - p.val + 1 by omega] at h2
          rw [h1, h2]
        have hwm_mid : WellMatched V mid := wellMatched_slice_of_matchingRel hmpz
        have hwm_ps : WellMatched V (pre ++ suf) :=
          (wellMatched_insert_iff hwm_mid).mp (hsplit ▸ hwm)
        have hreach_p : IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L)
            ((syntacticHom V L).toFunR ⟨mid, hwm_mid⟩) := by
          refine reachableR_of_wellMatched_subword hwm_mid hwm_ps ?_
          have hEq : (⟨pre ++ mid ++ suf, (wellMatched_insert_iff hwm_mid).mpr hwm_ps⟩ :
              WellMatchedWord V) = ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ :=
            WellMatchedWord.ext hsplit.symm
          rw [hEq, hev]; exact hr_reach
        exact ⟨p, hp1, hmpz, (syntacticHom V L).toFunR ⟨mid, hwm_mid⟩,
          (hUp_spec p z _).2 rfl hmpz hreach_p hnd_p rfl⟩
      rw [hη_unfold r]
      simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_ofWordFO,
        realize_wmFactorFormula, OracleFOFormula.realize_all,
          OracleFOFormula.realize_matchRel,
              OracleFOFormula.realize_imp,
                OracleFOFormula.realize_ex,
        WordFOFormula.realize_leOfAdd, OracleFOFormula.realize_not, realize_enclosedFormula,
        realize_kindPred, OracleFOFormula.realize_listOr, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and]
      have hpart := wellMatched_slice_matchingRel_partners hle hwm
      refine ⟨⟨hle, hpart.1, hpart.2⟩, fun z ⟨hz1, hz2, hne, hrz⟩ => ?_, ?_⟩
      · obtain ⟨p, hp1, hmpz, r', hup'⟩ := hret_ok z hz1 hz2 hne hrz
        have hcomp : Fin.snoc (Fin.snoc ![x, y] z) p ∘ ![3, 2] = ![p, z] := by
          funext k; fin_cases k <;> rfl
        exact ⟨p, hp1, hmpz, (ηUp r').rename ![3, 2], ⟨r', rfl⟩,
          by rw [OracleFOFormula.realize_rename, hcomp]; exact hup'⟩
      · refine (realize_oracleRelativizeInterval_sentence (lo := (0 : Fin 2)) (hi := (1 : Fin 2))
          (ctx := ![x, y]) hle (htau1_sound x y hle (fun _ _ _ _ _ _ => Iff.rfl) hret_ok)
          (hForm r) (hh_fo r)).mpr ?_
        rw [hh_lang r]
        exact ⟨hspec.1, hspec.2.1.trans hev⟩

end OracleEvalSec

end Papers.arxiv_2302_13116
