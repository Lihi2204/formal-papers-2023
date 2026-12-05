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

public import Papers.arxiv_2302_13116.UpperBoundChi
import Papers.arxiv_2302_13116.LowerBoundsElem
import Papers.arxiv_2302_13116.Straubing
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-!
# $\mathsf{AC}^0$ Upper Bound for Length-Synchronous Quasi-Aperiodic VPLs (Section 5.3)

This module completes Section 5.3 of *"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown
Languages"* (Göller & Grosshans, `arXiv:2302.13116`):

* Recursive $\mathrm{FO}_{\Sigma, \mathrm{match}}[+]$ evaluation formulas $\eta_{d, r}$ and
  $\eta_{d, r}^\uparrow$ (`evalFormulaPair`, `isFOWithMatchPlus_evalFormulaPair`,
  `realize_evalFormulaPair`).
* **Proposition `ptn:Eval_languages_and_bounded_nesting-depth`** (`longversion.tex:5048`,
  `eval_languages_and_bounded_nestingDepth`): if $L \subseteq \Sigma^\triangle$ is a VPL of
  bounded nesting depth whose horizontal and vertical evaluation languages lie in
  $\mathrm{FO}[+]$, then there is an $\mathrm{FO}_{\Sigma, \mathrm{match}}[+]$ sentence
  defining $L$ under every approximate matching relative to $L$.
* **Theorem `thm:Length-sync_and_quasi-aperiodic`** (`longversion.tex:3666`,
  `lengthSynchronous_and_quasiAperiodic_inFOPlus`,
  `lengthSynchronous_and_quasiAperiodic_inAC0`): every length-synchronous, quasi-aperiodic VPL
  belongs to $\mathrm{FO}_\Sigma[+]$ and hence to $\mathsf{AC}^0$ under every alphabet encoding.

## Main definitions

* `evalFormulaPair`

## Main results

* `realize_evalFormulaPair`
* `inFOPlus_of_regular_quasiAperiodic`
* `eval_languages_and_bounded_nestingDepth`: Proposition
  `ptn:Eval_languages_and_bounded_nesting-depth`
* `lengthSynchronous_and_quasiAperiodic_inFOPlus`,
  `lengthSynchronous_and_quasiAperiodic_inAC0`: Theorem `thm:Length-sync_and_quasi-aperiodic`
-/

public section

namespace Papers.arxiv_2302_13116

open WordFOFormula

/-! ### Recursive $\mathrm{FO}_{\Sigma, \mathrm{match}}[+]$ evaluation formulas -/

section FOEval

variable {α : Type} [Fintype α] (V : VPAlphabet α) (L : Language α)

/-- `FO_{Σ, match}[+]` horizontal evaluation formulas $\eta_{d, r}$ and wrapped evaluation
formulas $\eta_{d, r}^\uparrow$ (`longversion.tex:5235, 5255, 5480`), defined by recursion on
nesting depth `d`. -/
noncomputable def evalFormulaPair [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [Fintype (syntacticExtAlgebra V L).O] [DecidableEq (syntacticExtAlgebra V L).O]
    (hForm : SyntacticR V L → WordFOFormula (EvalHorizAlpha V L) 0)
    (vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0) :
    ℕ → (SyntacticR V L → WordFOFormula α 2) × (SyntacticR V L → WordFOFormula α 2)
  | 0 => by
      classical
      let η₀ : SyntacticR V L → WordFOFormula α 2 := fun r =>
        and (leOfAdd 0 1)
          (and (all <| .imp (and (leOfAdd 0 2) (leOfAdd 2 1)) (kindPred V .int 2))
            (relativizeInterval (lo := 0) (hi := 1) (tauZero V L) (hForm r)))
      exact (η₀, fun _ => .falsum)
  | d + 1 => by
      classical
      let η₀ := (evalFormulaPair hForm vForm 0).1
      let ηPrev := (evalFormulaPair hForm vForm d).1
      let ηUp : SyntacticR V L → WordFOFormula α 2 := fun r =>
        and (.matchRel 0 1)
          (.ex (.ex (and (leOfAdd 0 2) (and (ltOfAdd 2 3) (and (leOfAdd 3 1)
            (and (.matchRel 2 3)
              (listOr (Finset.univ.toList.flatMap fun e : (syntacticExtAlgebra V L).O =>
                Finset.univ.toList.filterMap fun r' : SyntacticR V L =>
                  if e.1 r' = r then
                    some (and ((chiFormula V L vForm ηPrev e).rename ![0, 2, 3, 1])
                      (openEvalFormula V L η₀ r' 2 3))
                  else none))))))))
      let τ₁ := tauOne V L ηUp
      let η : SyntacticR V L → WordFOFormula α 2 := fun r =>
        and (wmFactorFormula V 0 1)
          (and (all <| .imp (and (leOfAdd 0 2) (and (leOfAdd 2 1)
              (and (not (enclosedFormula 0 1 2)) (kindPred V .ret 2))))
            (.ex (and (leOfAdd 0 3) (and (.matchRel 3 2)
              (listOr (Finset.univ.toList.map fun r' => (ηUp r').rename ![3, 2]))))))
            (relativizeInterval (lo := 0) (hi := 1) τ₁ (hForm r)))
      exact (η, ηUp)

theorem isFOWithMatchPlus_evalFormulaPair [Fintype (SyntacticR V L)]
    [DecidableEq (SyntacticR V L)] [Fintype (syntacticExtAlgebra V L).O]
    [DecidableEq (syntacticExtAlgebra V L).O]
    {hForm : SyntacticR V L → WordFOFormula (EvalHorizAlpha V L) 0} (hh : ∀ r, (hForm r).IsFOPlus)
    {vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0}
    (hv : ∀ e, (vForm e).IsFOPlus) (d : ℕ) :
    (∀ r, ((evalFormulaPair V L hForm vForm d).1 r).IsFOWithMatchPlus) ∧
    (∀ r, ((evalFormulaPair V L hForm vForm d).2 r).IsFOWithMatchPlus) := by
  have h0 : ∀ r, ((evalFormulaPair V L hForm vForm 0).1 r).IsFOWithMatchPlus := by
    intro r
    rw [evalFormulaPair]
    exact isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
      (isFOWithMatchPlus_and (isFOWithMatchPlus_all
        ⟨isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
            (isFOPlus_leOfAdd _ _).isFOWithMatchPlus,
         (isFOPlus_kindPred V _ _).isFOWithMatchPlus⟩)
        (isFOWithMatchPlus_relativizeInterval _ _ (isFOWithMatchPlus_tauZero V L) (hh r)))
  induction d with
  | zero => exact ⟨h0, fun _ => by rw [evalFormulaPair]; trivial⟩
  | succ d ih =>
    have hUp : ∀ r, ((evalFormulaPair V L hForm vForm (d + 1)).2 r).IsFOWithMatchPlus := by
      intro r
      rw [evalFormulaPair]
      refine isFOWithMatchPlus_and trivial
        (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
          (isFOWithMatchPlus_and (isFOPlus_ltOfAdd _ _).isFOWithMatchPlus
            (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
              (isFOWithMatchPlus_and trivial (isFOWithMatchPlus_listOr ?_)))))
      intro φ hφ
      obtain ⟨e, _, hφ⟩ := List.mem_flatMap.mp hφ
      obtain ⟨r', _, hr'⟩ := List.mem_filterMap.mp hφ
      split_ifs at hr'
      · injection hr' with h; subst h
        exact isFOWithMatchPlus_and ((isFOWithMatchPlus_chiFormula V L hv ih.1 e).rename _)
          (isFOWithMatchPlus_openEvalFormula V L h0 r' _ _)
    refine ⟨fun r => ?_, hUp⟩
    have hUp' : ∀ r', ((evalFormulaPair V L hForm vForm (d + 1)).2 r').IsFOWithMatchPlus := hUp
    rw [evalFormulaPair] at hUp' ⊢
    refine isFOWithMatchPlus_and (isFOWithMatchPlus_wmFactorFormula V _ _)
      (isFOWithMatchPlus_and (isFOWithMatchPlus_all
        ⟨isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
            (isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
              (isFOWithMatchPlus_and
                (isFOWithMatchPlus_not (isFOWithMatchPlus_enclosedFormula _ _ _))
                (isFOPlus_kindPred V _ _).isFOWithMatchPlus)),
         isFOWithMatchPlus_and (isFOPlus_leOfAdd _ _).isFOWithMatchPlus
          (isFOWithMatchPlus_and trivial (isFOWithMatchPlus_listOr ?_))⟩)
        (isFOWithMatchPlus_relativizeInterval _ _ (isFOWithMatchPlus_tauOne V L hUp') (hh r)))
    intro φ hφ
    obtain ⟨r', _, rfl⟩ := List.mem_map.mp hφ
    exact (hUp' r').rename _

/-- Soundness and completeness of `evalFormulaPair` (`η_{d, r}` and `η_{d, r}^↑`):
* **Soundness** holds under ANY sub-relation `M ≤ matchingRel V w` (hence for any approximate
  matching on ANY word `w`).
* **Completeness** holds whenever `M = matchingRel V w` (hence for any approximate matching on
  every `w ∈ L`). -/
theorem realize_evalFormulaPair [Fintype (SyntacticR V L)] [DecidableEq (SyntacticR V L)]
    [Fintype (syntacticExtAlgebra V L).O] [DecidableEq (syntacticExtAlgebra V L).O]
    {hForm : SyntacticR V L → WordFOFormula (EvalHorizAlpha V L) 0}
    (hh_fo : ∀ r, (hForm r).IsFOPlus)
    (hh_lang : ∀ r, (hForm r).language = evalHorizLang V L r)
    {vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0}
    (hv_fo : ∀ e, (vForm e).IsFOPlus)
    (hv_lang : ∀ e, (vForm e).language = evalVertLang V L e)
    (w : List α) (M : Fin w.length → Fin w.length → Prop)
    (hM_sub : ∀ p q, M p q → matchingRel V w p q) (d : ℕ) :
    (∀ (x y : Fin w.length) (r : SyntacticR V L),
      (((evalFormulaPair V L hForm vForm d).1 r).Realize (fun k : Fin w.length => w[k]) M ![x, y] →
        ∃ (_ : x.val ≤ y.val) (hwm : WellMatched V ((w.drop x.val).take (y.val - x.val + 1))),
          nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ ≤ d ∧
          (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ = r) ∧
      (M = matchingRel V w → ∀ (_ : x.val ≤ y.val)
        (hwm : WellMatched V ((w.drop x.val).take (y.val - x.val + 1))),
        nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ ≤ d →
        (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ = r →
        ((evalFormulaPair V L hForm vForm d).1 r).Realize
          (fun k : Fin w.length => w[k]) M ![x, y])) ∧
    (∀ (x y : Fin w.length) (r : SyntacticR V L),
      (((evalFormulaPair V L hForm vForm d).2 r).Realize (fun k : Fin w.length => w[k]) M ![x, y] →
        ∃ hm : matchingRel V w x y,
          nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1),
            wellMatched_slice_of_matchingRel hm⟩ ≤ d ∧
          (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1),
            wellMatched_slice_of_matchingRel hm⟩ = r) ∧
      (M = matchingRel V w → ∀ hm : matchingRel V w x y,
        nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1),
          wellMatched_slice_of_matchingRel hm⟩ ≤ d →
        (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1),
          wellMatched_slice_of_matchingRel hm⟩ = r →
        ((evalFormulaPair V L hForm vForm d).2 r).Realize
          (fun k : Fin w.length => w[k]) M ![x, y])) := by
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
      (((evalFormulaPair V L hForm vForm 0).1 r).Realize wf M ![x, y] →
        ∃ (hle : x.val ≤ y.val) (hwm : WellMatched V ((w.drop x.val).take (y.val - x.val + 1))),
          nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ ≤ 0 ∧
          (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ = r) ∧
      (∀ (hle : x.val ≤ y.val) (hwm : WellMatched V ((w.drop x.val).take (y.val - x.val + 1))),
        nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ ≤ 0 →
        (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ = r →
        ((evalFormulaPair V L hForm vForm 0).1 r).Realize wf M ![x, y]) := by
    intro x y r
    have htau0 : ∀ (hle : x.val ≤ y.val)
        (hint : ∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val → V.IsInt w[z]),
        (∀ (z : Fin w.length) (hz1 : x.val ≤ z.val) (hz2 : z.val ≤ y.val) (b : EvalHorizAlpha V L),
          (tauZero V L b).Realize wf M (Fin.snoc ![x, y] z) ↔
            topLevelEvalWord V L w x y ⟨z.val - x.val, by omega⟩ = b) := by
      intro hle hint z hz1 hz2 b
      have hnot_enc : ¬ IsEnclosedIn V w x y z := by
        rintro ⟨p, _, hp, _, hm, hpz, _⟩
        have h1 := hint p hp (by omega)
        have h2 := hm.2.1
        change V.kind w[p] = .int at h1; change V.kind w[p] = .call at h2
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
        simp only [tauZero_some, realize_listOr, List.mem_map, List.mem_filter,
          Finset.mem_toList,
          Finset.mem_univ, true_and, Option.some.injEq, Subtype.ext_iff]
        constructor
        · rintro ⟨_, ⟨c, hc, rfl⟩, hlet⟩
          have hwc : w[z] = c := hlet
          subst hwc
          simp only [hint z hz1 hz2, ↓reduceDIte, decide_eq_true_eq] at hc
          exact hc
        · intro heq
          refine ⟨.letter w[z] 2, ⟨w[z], ?_, rfl⟩, ?_⟩
          · simp only [hint z hz1 hz2, ↓reduceDIte, decide_eq_true_eq]
            exact heq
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
      simp only [evalFormulaPair, realize_and, realize_leOfAdd, realize_all, Realize,
        realize_kindPred, Matrix.cons_val_zero, Matrix.cons_val_one] at hreal
      obtain ⟨hle, hall, hrel⟩ := hreal
      have hint : ∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val → V.IsInt w[z] :=
        fun z h1 h2 => hall z ⟨h1, h2⟩
      obtain ⟨hwm, hnd0⟩ := hwm_of_int hle hint
      have hmem := (realize_relativizeInterval_sentence (lo := (0 : Fin 2)) (hi := (1 : Fin 2))
        (ctx := ![x, y]) hle (htau0 hle hint) (hForm r) (hh_fo r)).mp hrel
      rw [hh_lang r] at hmem
      have hspec := topLevelEvalWord_spec (L := L) w x y hle hwm
      have hev :
          evalHorizHom V L (FreeMonoid.ofList (List.ofFn (topLevelEvalWord V L w x y))) = r :=
        hmem.2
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
      simp only [evalFormulaPair, realize_and, realize_leOfAdd, realize_all, Realize,
        realize_kindPred, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨hle, fun z ⟨h1, h2⟩ => hint z h1 h2, ?_⟩
      refine (realize_relativizeInterval_sentence (lo := (0 : Fin 2)) (hi := (1 : Fin 2))
        (ctx := ![x, y]) hle (htau0 hle hint) (hForm r) (hh_fo r)).mpr ?_
      rw [hh_lang r]
      have hspec := topLevelEvalWord_spec (L := L) w x y hle hwm
      exact ⟨hspec.1, hspec.2.1.trans hev⟩
  induction d with
  | zero =>
    refine ⟨fun x y r => ⟨(hbase x y r).1, fun _ => (hbase x y r).2⟩, fun x y r => ⟨?_, ?_⟩⟩
    · intro h; simp [evalFormulaPair] at h
    · intro _ hm hnd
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
    let ηPrev := (evalFormulaPair V L hForm vForm d).1
    let ηUp := (evalFormulaPair V L hForm vForm (d + 1)).2
    have hUp_spec : ∀ (x y : Fin w.length) (r : SyntacticR V L),
        ((ηUp r).Realize wf M ![x, y] →
          ∃ hm : matchingRel V w x y,
            nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1),
              wellMatched_slice_of_matchingRel hm⟩ ≤ d + 1 ∧
            (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1),
              wellMatched_slice_of_matchingRel hm⟩ = r) ∧
        (M = matchingRel V w → ∀ hm : matchingRel V w x y,
          nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1),
            wellMatched_slice_of_matchingRel hm⟩ ≤ d + 1 →
          (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1),
            wellMatched_slice_of_matchingRel hm⟩ = r →
          (ηUp r).Realize wf M ![x, y]) := by
      intro x y r
      constructor
      · intro hup_r
        dsimp only [ηUp] at hup_r
        rw [evalFormulaPair] at hup_r
        simp only [realize_and, Realize, realize_leOfAdd, realize_ltOfAdd,
          realize_listOr, List.mem_flatMap, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ,
          true_and, Matrix.cons_val_zero, Matrix.cons_val_one] at hup_r
        obtain ⟨hMxy, x', y', hxx', hx'y', hy'y, hMx'y', _, ⟨e, r', hopt⟩, hpair⟩ := hup_r
        split_ifs at hopt with her
        injection hopt with hform; subst hform
        simp only [realize_and, realize_rename, realize_openEvalFormula] at hpair
        have hcomp : Fin.snoc (Fin.snoc ![x, y] x') y' ∘ ![0, 2, 3, 1] = ![x, x', y', y] := by
          funext k; fin_cases k <;> rfl
        have hs2 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![x, y] x') y' 2 = x' := rfl
        have hs3 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![x, y] x') y' 3 = y' := rfl
        rw [hcomp, hs2, hs3] at hpair
        obtain ⟨hchi_r, hopen_r⟩ := hpair
        obtain ⟨_, _, _, hmxy, hmx'y', hwm_ctx, hev_ctx, hhills⟩ :=
          (realize_chiFormula V L (hv_fo e) (hv_lang e) hM_sub ih.1 x x' y' y).1 hchi_r
        have hinner_spec : (∀ c ∈ (w.drop (x'.val + 1)).take (y'.val - x'.val - 1), V.IsInt c) ∧
            (syntacticHom V L).toFunR
              ⟨(w.drop (x'.val + 1)).take (y'.val - x'.val - 1), hmx'y'.2.2.2⟩ = r' := by
          rcases hopen_r with ⟨rfl, hadj⟩ | ⟨a', b', ha', hb', hle', hη₀⟩
          · have hnil : (w.drop (x'.val + 1)).take (y'.val - x'.val - 1) = [] := by
              rw [show y'.val - x'.val - 1 = 0 by omega, List.take_zero]
            have h1 : (⟨_, hmx'y'.2.2.2⟩ : WellMatchedWord V) = 1 := WellMatchedWord.ext hnil
            exact ⟨fun c hc => (by rw [hnil] at hc; cases hc), by rw [h1, map_one]⟩
          · obtain ⟨_, hwm0, hnd0, hev0⟩ := (hbase a' b' r').1 hη₀
            have heq_sl : (w.drop (x'.val + 1)).take (y'.val - x'.val - 1) =
                (w.drop a'.val).take (b'.val - a'.val + 1) := by
              rw [ha']; congr 1; omega
            have h1 : (⟨_, hmx'y'.2.2.2⟩ : WellMatchedWord V) = ⟨_, hwm0⟩ :=
              WellMatchedWord.ext heq_sl
            exact ⟨fun c hc => hall_int_of_nd0 ⟨_, hwm0⟩ hnd0 c (by dsimp only; rwa [← heq_sl]),
              by rw [h1]; exact hev0⟩
        have hnd_le := nestingDepth_le_of_pivot_hills w x x' y' y hxx' hx'y' hy'y hmxy hmx'y'
          hinner_spec.1 hhills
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
        have hev_tot : (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1),
            wellMatched_slice_of_matchingRel hmxy⟩ = r := by
          rw [← happly_eq, ← (syntacticHom V L).map_apply, hev_ctx, hinner_spec.2, her]
        exact ⟨hmxy, hnd_le, hev_tot⟩
      · intro hMeq_all hmxy hnd hev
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
          dsimp only [e, r']
          rw [(syntacticHom V L).map_apply, happly_eq, hev]
        dsimp only [ηUp]
        rw [evalFormulaPair]
        simp only [realize_and, Realize, realize_leOfAdd, realize_ltOfAdd,
          realize_listOr, List.mem_flatMap, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ,
          true_and, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨hmxy, x', y', hxx', hx'y', hy'y, hmx'y',
          and ((chiFormula V L vForm ηPrev e).rename ![0, 2, 3, 1])
            (openEvalFormula V L (evalFormulaPair V L hForm vForm 0).1 r' 2 3),
          ⟨e, r', by dsimp only [ηPrev]; simp only [her, ↓reduceIte]⟩, ?_⟩
        simp only [realize_and, realize_rename, realize_openEvalFormula]
        have hcomp : Fin.snoc (Fin.snoc ![x, y] x') y' ∘ ![0, 2, 3, 1] = ![x, x', y', y] := by
          funext k; fin_cases k <;> rfl
        have hs2 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![x, y] x') y' 2 = x' := rfl
        have hs3 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![x, y] x') y' 3 = y' := rfl
        rw [hcomp, hs2, hs3]
        refine ⟨(realize_chiFormula V L (hv_fo e) (hv_lang e) hM_sub ih.1 x x' y' y).2
            rfl hxx' hx'y' hy'y hmxy hmx'y' hwm_ctx rfl hhills, ?_⟩
        by_cases hadj : y'.val = x'.val + 1
        · left
          have hnil : u' = 1 := WellMatchedWord.ext (by
            simp only [u', show y'.val - x'.val - 1 = 0 by omega, List.take_zero]; rfl)
          exact ⟨by dsimp only [r']; rw [hnil, map_one], hadj⟩
        · right
          have hy'_lt := y'.isLt
          let a' : Fin w.length := ⟨x'.val + 1, by omega⟩
          let b' : Fin w.length := ⟨y'.val - 1, by omega⟩
          have heq : (w.drop a'.val).take (b'.val - a'.val + 1) = u'.val := by
            dsimp only [a', b', u']; congr 1; omega
          have hwm' : WellMatched V ((w.drop a'.val).take (b'.val - a'.val + 1)) := heq ▸ u'.prop
          have hEqW : (⟨_, hwm'⟩ : WellMatchedWord V) = u' := WellMatchedWord.ext heq
          have hnd0 : nestingDepth ⟨_, hwm'⟩ ≤ 0 := by
            rw [hEqW, nestingDepth_eq_zero_of_all_int u' hinner_int]
          exact ⟨a', b', rfl, by dsimp only [b']; omega, by dsimp only [a', b']; omega,
            (hbase a' b' r').2 (by dsimp only [a', b']; omega) hwm' hnd0 (by rw [hEqW])⟩
    -- Step 3: Soundness and completeness of `η_{d + 1, r}`.
    refine ⟨fun x y r => ?_, hUp_spec⟩
    have htau1_sound : ∀ (hle : x.val ≤ y.val)
        (hMeq : ∀ p q : Fin w.length, x.val ≤ p.val → p.val ≤ y.val →
          x.val ≤ q.val → q.val ≤ y.val → (M p q ↔ matchingRel V w p q))
        (hret_ok : ∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val →
          ¬ IsEnclosedIn V w x y z → V.IsRet w[z] →
          ∃ p : Fin w.length, x.val ≤ p.val ∧ M p z ∧
            ∃ r' : SyntacticR V L, (ηUp r').Realize wf M ![p, z])
        (z : Fin w.length) (hz1 : x.val ≤ z.val) (hz2 : z.val ≤ y.val)
        (b : EvalHorizAlpha V L),
        (tauOne V L ηUp b).Realize wf M (Fin.snoc ![x, y] z) ↔
          topLevelEvalWord V L w x y ⟨z.val - x.val, by omega⟩ = b := by
      intro hle hMeq hret_ok z hz1 hz2 b
      have henc_iff : (enclosedFormula 0 1 2).Realize wf M (Fin.snoc ![x, y] z) ↔
          IsEnclosedIn V w x y z := by
        rw [realize_enclosedFormula]
        simp only [isEnclosedIn_iff]
        exact exists_congr fun p => exists_congr fun q =>
          ⟨fun ⟨hp, hq, hM, h1, h2⟩ => ⟨hp, hq, hM_sub p q hM, h1, h2⟩,
           fun ⟨hp, hq, hm, h1, h2⟩ =>
            ⟨hp, hq, (hMeq p q hp (by have := hm.1; omega) (by have := hm.1; omega) hq).mpr hm,
              h1, h2⟩⟩
      cases b with
      | none =>
        simp only [tauOne_none, realize_or, henc_iff, realize_kindPred]
        rw [topLevelEvalWord_eq V L w x y _ z (by dsimp only; omega)]
        by_cases henc : IsEnclosedIn V w x y z
        · simp [henc]
        · simp only [henc, false_or, not_false_eq_true, ↓reduceIte]
          cases hkz : V.kind w[z] with
          | call =>
            have hni : ¬ V.IsInt w[z] := fun h => by
              change V.kind w[z] = .int at h; rw [hkz] at h; cases h
            have hnr : ¬ ∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p z := by
              rintro ⟨p, _, hm⟩
              have hmr : V.kind w[z] = .ret := hm.2.2.1
              rw [hkz] at hmr; cases hmr
            simp only [hni, hnr, ↓reduceDIte]
            exact ⟨fun _ => trivial, fun _ => hkz⟩
          | int =>
            have hi : V.IsInt w[z] := hkz
            have hnc : ¬ V.IsCall w[z] := fun h => by
              change V.kind w[z] = .call at h; rw [hkz] at h; cases h
            simp only [hi, ↓reduceDIte]
            exact ⟨fun h => False.elim (hnc h), fun h => by cases h⟩
          | ret =>
            have hr : V.IsRet w[z] := hkz
            have hni : ¬ V.IsInt w[z] := fun h => by
              change V.kind w[z] = .int at h; rw [hkz] at h; cases h
            have hnc : ¬ V.IsCall w[z] := fun h => by
              change V.kind w[z] = .call at h; rw [hkz] at h; cases h
            obtain ⟨p, hp1, hMpz, _⟩ := hret_ok z hz1 hz2 henc hr
            have hret_ex : ∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p z :=
              ⟨p, hp1, hM_sub p z hMpz⟩
            simp only [hni, hret_ex, ↓reduceDIte]
            exact ⟨fun h => False.elim (hnc h), fun h => by cases h⟩
      | some s =>
        simp only [tauOne_some, realize_and, realize_not, henc_iff, realize_or,
          realize_listOr,
          List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, Realize,
          realize_leOfAdd, realize_rename]
        rw [topLevelEvalWord_eq V L w x y _ z (by dsimp only; omega)]
        constructor
        · rintro ⟨hne, (⟨_, ⟨c, hc, rfl⟩, hlet⟩ | ⟨p, hp1, hMpz, hup⟩)⟩
          · have hwc : w[z] = c := hlet
            subst hwc
            by_cases hi : V.IsInt w[z]
            · simp only [hi, ↓reduceDIte, decide_eq_true_eq] at hc
              simp only [hne, not_false_eq_true, ↓reduceIte, hi, ↓reduceDIte, Option.some.injEq,
                Subtype.ext_iff]
              exact hc
            · simp only [hi, ↓reduceDIte] at hc; cases hc
          · have hcomp : Fin.snoc (Fin.snoc ![x, y] z) p ∘ ![3, 2] = ![p, z] := by
              funext k; fin_cases k <;> rfl
            rw [hcomp] at hup
            obtain ⟨hmpz, _, hev⟩ := (hUp_spec p z s.1).1 hup
            have hni : ¬ V.IsInt w[z] := fun h => by
              change V.kind w[z] = .int at h
              have hmr : V.kind w[z] = .ret := hmpz.2.2.1
              rw [hmr] at h; cases h
            have hret_ex : ∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p z :=
              ⟨p, hp1, hmpz⟩
            simp only [hne, not_false_eq_true, ↓reduceIte, hni, hret_ex, ↓reduceDIte,
              Option.some.injEq, Subtype.ext_iff]
            have hpeq : Classical.choose hret_ex = p :=
              matchingRel_unique_left (Classical.choose_spec hret_ex).2 hmpz
            have hEqW : (⟨(w.drop (Classical.choose hret_ex).val).take
                (z.val - (Classical.choose hret_ex).val + 1),
                wellMatched_slice_of_matchingRel (Classical.choose_spec hret_ex).2⟩ :
                WellMatchedWord V) =
                ⟨(w.drop p.val).take (z.val - p.val + 1), wellMatched_slice_of_matchingRel hmpz⟩ :=
              WellMatchedWord.ext (by simp [hpeq])
            rw [hEqW]; exact hev
        · intro heq
          by_cases henc : IsEnclosedIn V w x y z
          · simp only [henc, not_true_eq_false, ↓reduceIte] at heq; cases heq
          · simp only [henc, not_false_eq_true, ↓reduceIte] at heq
            refine ⟨henc, ?_⟩
            by_cases hi : V.IsInt w[z]
            · simp only [hi, ↓reduceDIte, Option.some.injEq, Subtype.ext_iff] at heq
              left
              refine ⟨.letter w[z] 2, ⟨w[z], ?_, rfl⟩, ?_⟩
              · simp only [hi, ↓reduceDIte, decide_eq_true_eq]
                exact heq
              · change wf (Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 2) = w[z]; rfl
            · simp only [hi, ↓reduceDIte] at heq
              by_cases hret_ex : ∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p z
              · simp only [hret_ex, ↓reduceDIte, Option.some.injEq, Subtype.ext_iff] at heq
                right
                have hrz : V.IsRet w[z] := (Classical.choose_spec hret_ex).2.2.2.1
                obtain ⟨p, hp1, hMpz, r', hup'⟩ := hret_ok z hz1 hz2 henc hrz
                obtain ⟨hmpz, _, hev'⟩ := (hUp_spec p z r').1 hup'
                have hpeq : Classical.choose hret_ex = p :=
                  matchingRel_unique_left (Classical.choose_spec hret_ex).2 hmpz
                have hEqW : (⟨(w.drop (Classical.choose hret_ex).val).take
                    (z.val - (Classical.choose hret_ex).val + 1),
                    wellMatched_slice_of_matchingRel (Classical.choose_spec hret_ex).2⟩ :
                    WellMatchedWord V) =
                    ⟨(w.drop p.val).take (z.val - p.val + 1),
                      wellMatched_slice_of_matchingRel hmpz⟩ :=
                  WellMatchedWord.ext (by simp [hpeq])
                rw [hEqW, hev'] at heq
                have hr's : r' = s.1 := heq
                subst hr's
                have hcomp : Fin.snoc (Fin.snoc ![x, y] z) p ∘ ![3, 2] = ![p, z] := by
                  funext k; fin_cases k <;> rfl
                exact ⟨p, hp1, hMpz, by rw [hcomp]; exact hup'⟩
              · simp only [hret_ex, ↓reduceDIte] at heq; cases heq
    have hη_unfold : ∀ r',
        (evalFormulaPair V L hForm vForm (d + 1)).1 r' =
        and (wmFactorFormula V 0 1)
          (and (all <| .imp (and (leOfAdd 0 2) (and (leOfAdd 2 1)
              (and (not (enclosedFormula 0 1 2)) (kindPred V .ret 2))))
            (.ex (and (leOfAdd 0 3) (and (.matchRel 3 2)
              (listOr (Finset.univ.toList.map fun r'' => (ηUp r'').rename ![3, 2]))))))
            (relativizeInterval (lo := 0) (hi := 1) (tauOne V L ηUp) (hForm r'))) := by
      intro r'; dsimp only [ηUp]; rw [evalFormulaPair]
    constructor
    · intro hη_r
      rw [hη_unfold r] at hη_r
      simp only [realize_and, realize_wmFactorFormula, realize_all, Realize,
        realize_leOfAdd, realize_not, realize_enclosedFormula, realize_kindPred, realize_listOr,
        List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hη_r
      obtain ⟨⟨hle, hcall_sl, hret_sl⟩, hret_up, hrel⟩ := hη_r
      obtain ⟨hwm, hMeq⟩ := matchingRel_eq_on_slice hM_sub hle hcall_sl hret_sl
      have hret_ok : ∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val →
          ¬ IsEnclosedIn V w x y z → V.IsRet w[z] →
          ∃ p : Fin w.length, x.val ≤ p.val ∧ M p z ∧
            ∃ r' : SyntacticR V L, (ηUp r').Realize wf M ![p, z] := by
        intro z hz1 hz2 hne hrz
        have hneM : ¬ ∃ p q : Fin w.length, x.val ≤ p.val ∧ q.val ≤ y.val ∧ M p q ∧
            p.val < z.val ∧ z.val < q.val := by
          rintro ⟨p, q, hp, hq, hM, h1, h2⟩
          exact hne ⟨p, q, hp, hq, hM_sub p q hM, h1, h2⟩
        obtain ⟨p, hp1, hMpz, _, ⟨r', rfl⟩, hup'⟩ := hret_up z ⟨hz1, hz2, hneM, hrz⟩
        rw [realize_rename] at hup'
        have hcomp : Fin.snoc (Fin.snoc ![x, y] z) p ∘ ![3, 2] = ![p, z] := by
          funext k; fin_cases k <;> rfl
        rw [hcomp] at hup'
        exact ⟨p, hp1, hMpz, r', hup'⟩
      have hmem := (realize_relativizeInterval_sentence (lo := (0 : Fin 2)) (hi := (1 : Fin 2))
        (ctx := ![x, y]) hle (htau1_sound hle hMeq hret_ok) (hForm r) (hh_fo r)).mp hrel
      rw [hh_lang r] at hmem
      have hspec := topLevelEvalWord_spec (L := L) w x y hle hwm
      have hev :
          evalHorizHom V L (FreeMonoid.ofList (List.ofFn (topLevelEvalWord V L w x y))) = r :=
        hmem.2
      rw [hspec.2.1] at hev
      refine ⟨hle, hwm, (hspec.2.2 (d + 1)).mpr fun p q hp hq hm hne => ?_, hev⟩
      obtain ⟨p', _, hMp'q, r', hup'⟩ := hret_ok q (by have := hm.1; omega) hq hne hm.2.2.1
      obtain ⟨hmp'q, hnd', _⟩ := (hUp_spec p' q r').1 hup'
      have hpeq : p' = p := matchingRel_unique_left hmp'q hm
      subst hpeq
      exact hnd'
    · intro hMeq_all hle hwm hnd hev
      subst hMeq_all
      have hspec := topLevelEvalWord_spec (L := L) w x y hle hwm
      have hret_ok : ∀ z : Fin w.length, x.val ≤ z.val → z.val ≤ y.val →
          ¬ IsEnclosedIn V w x y z → V.IsRet w[z] →
          ∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p z ∧
            ∃ r' : SyntacticR V L, (ηUp r').Realize wf (matchingRel V w) ![p, z] := by
        intro z hz1 hz2 hne hrz
        obtain ⟨p, hp1, _, hmpz⟩ := (wellMatched_slice_matchingRel_partners hle hwm).2 z hz1 hz2 hrz
        have hnd_p := (hspec.2.2 (d + 1)).mp hnd p z hp1 hz2 hmpz hne
        exact ⟨p, hp1, hmpz, (syntacticHom V L).toFunR ⟨_, wellMatched_slice_of_matchingRel hmpz⟩,
          (hUp_spec p z _).2 rfl hmpz hnd_p rfl⟩
      rw [hη_unfold r]
      simp only [realize_and, realize_wmFactorFormula, realize_all, Realize,
        realize_leOfAdd, realize_not, realize_enclosedFormula, realize_kindPred, realize_listOr,
        List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      have hpart := wellMatched_slice_matchingRel_partners hle hwm
      refine ⟨⟨hle, hpart.1, hpart.2⟩, fun z ⟨hz1, hz2, hne, hrz⟩ => ?_, ?_⟩
      · obtain ⟨p, hp1, hmpz, r', hup'⟩ := hret_ok z hz1 hz2 hne hrz
        have hcomp : Fin.snoc (Fin.snoc ![x, y] z) p ∘ ![3, 2] = ![p, z] := by
          funext k; fin_cases k <;> rfl
        exact ⟨p, hp1, hmpz, (ηUp r').rename ![3, 2], ⟨r', rfl⟩,
          by rw [realize_rename, hcomp]; exact hup'⟩
      · refine (realize_relativizeInterval_sentence (lo := (0 : Fin 2)) (hi := (1 : Fin 2))
          (ctx := ![x, y]) hle (htau1_sound hle (fun _ _ _ _ _ _ => Iff.rfl) hret_ok)
          (hForm r) (hh_fo r)).mpr ?_
        rw [hh_lang r]
        exact ⟨hspec.1, hspec.2.1.trans hev⟩

end FOEval

/-! ### Proposition `ptn:Eval_languages_and_bounded_nesting-depth` and main upper bound -/

/-- Any regular language whose syntactic morphism is quasi-aperiodic lies in $\mathrm{FO}[+]$. -/
theorem inFOPlus_of_regular_quasiAperiodic {α : Type} [Finite α] {K : Language α}
    (hreg : K.IsRegular) (hqa : IsQuasiAperiodicMonoidHom K.homSyntacticMonoid) :
    InFOPlus K := by
  have : Finite K.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid K).mp hreg
  let F : Set K.SyntacticMonoid := K.homSyntacticMonoid ∘ FreeMonoid.ofList '' K
  have hEq : (({ w : List α | K.homSyntacticMonoid (FreeMonoid.ofList w) ∈ F } :
      Set (List α)) : Language α) = K := by
    ext w
    change (∃ y ∈ K, K.homSyntacticMonoid (FreeMonoid.ofList y) =
      K.homSyntacticMonoid (FreeMonoid.ofList w)) ↔ w ∈ K
    constructor
    · rintro ⟨y, hy, heq⟩
      have h := Language.homSyntacticMonoid_iff_myhillCongruence.mp heq [] []
      simp only [List.nil_append, List.append_nil] at h
      exact h.mp hy
    · intro hw; exact ⟨w, hw, rfl⟩
  rw [← hEq]
  exact quasiAperiodic_monoid_isFOPlus K.homSyntacticMonoid hqa F

/-- **Proposition `ptn:Eval_languages_and_bounded_nesting-depth`** (`longversion.tex:5048`):
if `L` is a VPL of bounded nesting depth whose horizontal and vertical evaluation languages
$\mathcal{E}_{\varphi_L, r}$ and $\mathcal{E}_{\psi_L, e}$ all lie in $\mathrm{FO}[+]$, then
there exists an $\mathrm{FO}_{\Sigma, \mathrm{match}}[+]$ sentence $\varphi$ defining `L` under
every approximate matching relative to `L`. -/
theorem eval_languages_and_bounded_nestingDepth {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α}
    (hvpl : IsVPL V L)
    {dL : ℕ} (hdL : ∀ w : WellMatchedWord V, w.val ∈ L → nestingDepth w ≤ dL)
    (hHoriz : ∀ r : SyntacticR V L, InFOPlus (evalHorizLang V L r))
    (hVert : ∀ e : (syntacticExtAlgebra V L).O, InFOPlus (evalVertLang V L e)) :
    ∃ φ : WordFOFormula α 0, φ.IsFOWithMatchPlus ∧
      ∀ M : (w : List α) → Fin w.length → Fin w.length → Prop,
        IsApproxMatching V L M → φ.languageWithMatch M = L := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨hfinR, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
  have : Fintype (SyntacticR V L) := Fintype.ofFinite _
  have : Fintype (syntacticExtAlgebra V L).O := Fintype.ofFinite _
  choose hForm hh_fo hh_lang using hHoriz
  choose vForm hv_fo hv_lang using hVert
  let η := (evalFormulaPair V L hForm vForm dL).1
  have hη_fm : ∀ r, (η r).IsFOWithMatchPlus :=
    (isFOWithMatchPlus_evalFormulaPair V L hh_fo hv_fo dL).1
  let emptyClause : WordFOFormula α 0 :=
    if ([] : List α) ∈ L then not (.ex (eqOfAdd 0 0)) else .falsum
  let nonemptyClause : WordFOFormula α 0 :=
    .ex (.ex (and (all (leOfAdd 0 2)) (and (all (leOfAdd 2 1))
      (listOr (Finset.univ.toList.filterMap fun r : SyntacticR V L =>
        if r ∈ syntacticAccept V L then some (η r) else none)))))
  let φ : WordFOFormula α 0 := or emptyClause nonemptyClause
  have hφ_fm : φ.IsFOWithMatchPlus := by
    refine isFOWithMatchPlus_or ?_ ?_
    · dsimp only [emptyClause]
      split_ifs
      · exact isFOWithMatchPlus_not (isFOPlus_eqOfAdd _ _).isFOWithMatchPlus
      · trivial
    · refine isFOWithMatchPlus_and (isFOWithMatchPlus_all (isFOPlus_leOfAdd _ _).isFOWithMatchPlus)
        (isFOWithMatchPlus_and (isFOWithMatchPlus_all (isFOPlus_leOfAdd _ _).isFOWithMatchPlus)
          (isFOWithMatchPlus_listOr ?_))
      intro ψ hψ
      obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hψ
      split_ifs at hr
      injection hr with h; subst h; exact hη_fm r
  have hacc_iff : ∀ w : WellMatchedWord V,
      (syntacticHom V L).toFunR w ∈ syntacticAccept V L ↔ w.val ∈ L := by
    intro w
    constructor
    · rintro ⟨w', hw'L, heq⟩
      have hrel := (syntacticHom_toFunR_eq_iff (fun _ hw => hvpl.wellMatched hw)).mp heq
        (1 : Context V)
      change ((1 : Context V).apply w').val ∈ L ↔ ((1 : Context V).apply w).val ∈ L at hrel
      simp only [Context.one_apply] at hrel
      exact hrel.mp hw'L
    · intro hwL; exact ⟨w, hwL, rfl⟩
  refine ⟨φ, hφ_fm, fun M hM => ?_⟩
  apply Set.ext; intro w
  change φ.Realize (fun k : Fin w.length => w[k]) (M w) Fin.elim0 ↔ w ∈ L
  have hpair := realize_evalFormulaPair V L hh_fo hh_lang hv_fo hv_lang w (M w) (hM.2 w) dL
  cases w with
  | nil =>
    simp only [φ, emptyClause, nonemptyClause, realize_or, Realize]
    constructor
    · rintro (he | ⟨x, _⟩)
      · split_ifs at he with h0
        · exact h0
        · exact False.elim he
      · exact Fin.elim0 x
    · intro h0
      left
      simp only [h0, ↓reduceIte, realize_not, Realize]
      rintro ⟨x, _⟩; exact Fin.elim0 x
  | cons a rest =>
    let w := a :: rest
    have hw_len : w.length = rest.length + 1 := rfl
    let m := rest.length
    have h0_lt : 0 < w.length := by omega
    have hm_lt : m < w.length := by omega
    let x0 : Fin w.length := ⟨0, h0_lt⟩
    let xm : Fin w.length := ⟨m, hm_lt⟩
    have hslice_all : (w.drop x0.val).take (xm.val - x0.val + 1) = w := by
      simp [x0, xm, m, hw_len]
    simp only [φ, emptyClause, nonemptyClause, realize_or, Realize, realize_and, realize_all,
      realize_leOfAdd, realize_listOr, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ,
      true_and]
    constructor
    · rintro (he | ⟨x, y, hx0, hym, _, ⟨r, hopt⟩, hηr⟩)
      · exfalso
        split_ifs at he with h0
        · simp only [realize_not, Realize, realize_eqOfAdd] at he
          exact he ⟨x0, trivial⟩
        · exact he
      · split_ifs at hopt with hr_acc
        injection hopt with hform; subst hform
        have hx_eq : x = x0 := Fin.ext (Nat.eq_zero_of_le_zero (hx0 x0))
        have hy_eq : y = xm := Fin.ext (le_antisymm
          (by have := y.isLt; dsimp only [xm, m, w] at *; omega) (hym xm))
        subst hx_eq; subst hy_eq
        have hsnoc : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin w.length) x0) xm = ![x0, xm] := by
          funext k; fin_cases k <;> rfl
        rw [hsnoc] at hηr
        obtain ⟨_, hwm, _, hev⟩ := (hpair.1 x0 xm r).1 hηr
        have hwm_w : WellMatched V w := hslice_all ▸ hwm
        have hEqW : (⟨(w.drop x0.val).take (xm.val - x0.val + 1), hwm⟩ : WellMatchedWord V) =
            ⟨w, hwm_w⟩ := WellMatchedWord.ext hslice_all
        rw [hEqW] at hev
        exact (hacc_iff ⟨w, hwm_w⟩).mp (hev.symm ▸ hr_acc)
    · intro hwL
      right
      have hwm_w : WellMatched V w := hvpl.wellMatched hwL
      have hwm_sl : WellMatched V ((w.drop x0.val).take (xm.val - x0.val + 1)) :=
        hslice_all.symm ▸ hwm_w
      have hEqW : (⟨(w.drop x0.val).take (xm.val - x0.val + 1), hwm_sl⟩ : WellMatchedWord V) =
          ⟨w, hwm_w⟩ := WellMatchedWord.ext hslice_all
      let r := (syntacticHom V L).toFunR ⟨w, hwm_w⟩
      have hr_acc : r ∈ syntacticAccept V L := (hacc_iff ⟨w, hwm_w⟩).mpr hwL
      have hsnoc : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin w.length) x0) xm = ![x0, xm] := by
        funext k; fin_cases k <;> rfl
      refine ⟨x0, xm, fun z => Nat.zero_le z.val, fun z => ?_,
        η r, ⟨r, by simp only [hr_acc, ↓reduceIte]⟩, ?_⟩
      · change z.val ≤ xm.val
        have := z.isLt; dsimp only [xm, m, w] at *; omega
      rw [hsnoc]
      exact (hpair.1 x0 xm r).2 (hM.1 w hwL) (Nat.zero_le m) hwm_sl
        (by rw [hEqW]; exact hdL ⟨w, hwm_w⟩ hwL) (by rw [hEqW])

/-- **Theorem `thm:Length-sync_and_quasi-aperiodic`** (`longversion.tex:3666`, $\mathrm{FO}[+]$
form): every length-synchronous, quasi-aperiodic VPL is definable in $\mathrm{FO}_\Sigma[+]$. -/
theorem lengthSynchronous_and_quasiAperiodic_inFOPlus {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α}
    (hvpl : IsVPL V L) (hls : IsLengthSynchronousVPL V L) (hqa : IsQuasiAperiodicVPL V L) :
    InFOPlus L := by
  obtain ⟨hfinR, _⟩ := finite_syntacticR_of_isVPL hvpl
  have hwls : IsWeaklyLengthSynchronousVPL V L := hls.weakly
  obtain ⟨dL, hdL⟩ := bounded_nestingDepth_of_weaklyLengthSynchronous hvpl hwls
  have hHoriz : ∀ r : SyntacticR V L, InFOPlus (evalHorizLang V L r) := fun r =>
    let ⟨hreg, hq⟩ := evalHorizLang_quasiAperiodic (fun _ hw => hvpl.wellMatched hw) hfinR hqa r
    inFOPlus_of_regular_quasiAperiodic hreg hq
  have hVert : ∀ e : (syntacticExtAlgebra V L).O, InFOPlus (evalVertLang V L e) := fun e =>
    let ⟨hreg, hq⟩ := evalVertLang_quasiAperiodic (fun _ hw => hvpl.wellMatched hw) hfinR hqa e
      (fun f hreach hidem _ => hls f hreach hidem)
    inFOPlus_of_regular_quasiAperiodic hreg hq
  obtain ⟨φ, hφ_fm, hφ_eq⟩ := eval_languages_and_bounded_nestingDepth hvpl hdL hHoriz hVert
  obtain ⟨μ, hμ_fo, hμ_approx⟩ := approxMatching_of_lengthSynchronous hvpl hls
  exact inFOPlus_of_withMatch
    (fun w i j => μ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![i, j])
    μ hμ_fo (fun _ _ _ => Iff.rfl) φ hφ_fm (hφ_eq _ hμ_approx)

/-- **Theorem `thm:Length-sync_and_quasi-aperiodic`** (`longversion.tex:3666`, $\mathsf{AC}^0$
form): every length-synchronous, quasi-aperiodic VPL lies in $\mathsf{AC}^0$ under every alphabet
encoding `E`. -/
theorem lengthSynchronous_and_quasiAperiodic_inAC0 {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α} (E : AlphabetEncoding α)
    (hvpl : IsVPL V L) (hls : IsLengthSynchronousVPL V L) (hqa : IsQuasiAperiodicVPL V L) :
    InAC0 E L :=
  (lengthSynchronous_and_quasiAperiodic_inFOPlus hvpl hls hqa).inAC0 E

end Papers.arxiv_2302_13116
