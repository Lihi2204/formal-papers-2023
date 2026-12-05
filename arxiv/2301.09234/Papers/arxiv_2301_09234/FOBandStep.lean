module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2301_09234.FORectStep
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Polyregular Gap and Active-Band Evaluators

This module constructs the polyregular evaluators for gap intervals (`polyregular_gap`) and active
bands (`polyregular_band`) used in the inductive step of `polyregular_evalRects`.

## Main results

* `Papers.arxiv_2301_09234.piecewise_fintype`: finite regular case split over a `Fintype`.
* `Papers.arxiv_2301_09234.polyregular_gap`: polyregular evaluator for any gap interval.
* `Papers.arxiv_2301_09234.polyregular_band`: polyregular evaluator for any active band.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO
open scoped FirstOrder

/-! ## General finite-branching and domain-transport helpers -/

/-- Finite case split over a finite index type `α` of regular branches with soundness and
completeness. -/
theorem piecewise_fintype {Γ Δ α : Type*} [Finite Γ] [Finite α]
    (L : α → Language Γ) (f : α → List Γ → List Δ)
    (hL : ∀ a, (L a).IsRegular) (hf : ∀ a, IsPolyregular (f a)) :
    ∃ F : List Γ → List Δ,
      IsPolyregular F ∧
      ∀ (w : List Γ) (out : List Δ),
        (∃ a, w ∈ L a) → (∀ a, w ∈ L a → f a w = out) → F w = out := by
  classical
  let _ := Fintype.ofFinite α
  let cases : List (Language Γ × (List Γ → List Δ)) :=
    (Finset.univ : Finset α).toList.map fun a => (L a, f a)
  refine ⟨fun w => match cases.find? (fun c => decide (w ∈ c.1)) with
      | some c => c.2 w
      | none => [],
    IsPolyregular.piecewise_list cases
      (fun c hc => by
        rcases List.mem_map.1 hc with ⟨a, _, rfl⟩; exact hL a)
      (fun c hc => by
        rcases List.mem_map.1 hc with ⟨a, _, rfl⟩; exact hf a)
      IsPolyregular.const_nil,
    fun w out ⟨a₀, ha₀⟩ hsound => ?_⟩
  dsimp only
  cases hfind : cases.find? (fun c => decide (w ∈ c.1)) with
  | none =>
    have hnone := List.find?_eq_none.1 hfind
    have hmem : (L a₀, f a₀) ∈ cases :=
      List.mem_map.2 ⟨a₀, Finset.mem_toList.2 (Finset.mem_univ a₀), rfl⟩
    exact absurd (decide_eq_true ha₀) (hnone (L a₀, f a₀) hmem)
  | some c =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hsat : w ∈ c.1 := by simpa using List.find?_some hfind
    rcases List.mem_map.1 hmem with ⟨a, _, rfl⟩
    exact hsound a hsat

/-- Endpoint marker projection of a refined word. -/
private theorem refineWord_marks {Γ : Type*} {H R : ℕ} (N : ℕ)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (w : List (RectAlpha Γ H R))
    (fixed win : Fin w.length → Fin H → Bool) (marks : Fin w.length → Fin 4 → Bool)
    (i : Fin (refineWord N lvl₁ lvl₂ w fixed win marks).length) (e : Fin 4) :
    (refineWord N lvl₁ lvl₂ w fixed win marks)[i].2.2.2 e =
      marks (i.cast (refineWord_length N lvl₁ lvl₂ w fixed win marks)) e := by
  have hi : i.1 < w.length := (i.cast (refineWord_length N lvl₁ lvl₂ w fixed win marks)).2
  rw [Fin.getElem_fin, refineWord_getElem_nat N lvl₁ lvl₂ w fixed win marks hi, refineLetter_marks]
  rfl

/-- Transport `evalRects` of a refined word back to `evalDomSet` on `DomElem I (w.map Prod.fst)`. -/
private theorem evalRects_refine_eq {Γ Ω : Type*} {H R : ℕ} (I : TwoDimFOInterp Γ Ω)
    {N : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)} {loStrict' hiStrict' hasLo' hasHi' : Bool}
    {w : List (RectAlpha Γ H R)} (fixed win : Fin w.length → Fin H → Bool)
    (marks : Fin w.length → Fin 4 → Bool)
    (hrep : ∃ v, I.Represents (w.map Prod.fst) v)
    (S : Finset (DomElem I (w.map Prod.fst)))
    (hS : ∀ d : DomElem I (w.map Prod.fst), d ∈ S ↔
      InRectDom I loStrict' hiStrict' hasLo' hasHi' (refineWord N lvl₁ lvl₂ w fixed win marks)
        ((d.val.1.cast (List.length_map Prod.fst)).cast
          (refineWord_length N lvl₁ lvl₂ w fixed win marks).symm)
        ((d.val.2.cast (List.length_map Prod.fst)).cast
          (refineWord_length N lvl₁ lvl₂ w fixed win marks).symm)) :
    evalRects I loStrict' hiStrict' hasLo' hasHi' (refineWord N lvl₁ lvl₂ w fixed win marks) =
      evalDomSet I hrep S := by
  let w' := refineWord N lvl₁ lvl₂ w fixed win marks
  have huf : w.map Prod.fst = w'.map Prod.fst :=
    (refineWord_map_fst N lvl₁ lvl₂ w fixed win marks).symm
  have hrep' : ∃ v, I.Represents (w'.map Prod.fst) v := huf ▸ hrep
  rw [evalRects_eq_of_valid I loStrict' hiStrict' hasLo' hasHi' w' hrep']
  have hdep : ∀ (u' : List Γ) (hu' : w.map Prod.fst = u')
      (hr' : ∃ v, I.Represents u' v) (S' : Finset (DomElem I u')),
      (∀ d : DomElem I (w.map Prod.fst), (hu' ▸ d) ∈ S' ↔ d ∈ S) →
      evalDomSet I hr' S' = evalDomSet I hrep S := by
    intro u' hu'; cases hu'; intro _ S' heq
    congr 1; ext d; exact heq d
  refine hdep (w'.map Prod.fst) huf hrep' (rectDomSet I loStrict' hiStrict' hasLo' hasHi' w') ?_
  intro d
  rw [mem_rectDomSet, hS d]
  have hcast : ∀ (u' : List Γ) (hu' : w.map Prod.fst = u') (hlu' : u'.length = w'.length)
      (a b : Fin (w.map Prod.fst).length) (hm : (a, b) ∈ I.dom (w.map Prod.fst)),
      ((hu' ▸ (⟨(a, b), hm⟩ : DomElem I (w.map Prod.fst))).val.1.cast hlu',
       (hu' ▸ (⟨(a, b), hm⟩ : DomElem I (w.map Prod.fst))).val.2.cast hlu') =
      ((a.cast (List.length_map Prod.fst)).cast
          (refineWord_length N lvl₁ lvl₂ w fixed win marks).symm,
       (b.cast (List.length_map Prod.fst)).cast
         (refineWord_length N lvl₁ lvl₂ w fixed win marks).symm) := by
    intro u' hu'; cases hu'; intro _ a b _
    exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
  have h1 := hcast (w'.map Prod.fst) huf (List.length_map Prod.fst) d.val.1 d.val.2 d.mem
  have h1a := congrArg Prod.fst h1
  have h1b := congrArg Prod.snd h1
  dsimp only at h1a h1b
  rw [h1a, h1b]

private theorem list_finRange_reverse (n : ℕ) :
    (List.finRange n).reverse = (List.finRange n).map Fin.rev := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange, List.getElem_map]
  exact Fin.ext (by simp [Fin.val_rev]; omega)

theorem mem_foldr_union_iff {α : Type*} [DecidableEq α]
    (Ss : List (Finset α)) (x : α) :
    x ∈ Ss.foldr (· ∪ ·) ∅ ↔ ∃ i : Fin Ss.length, x ∈ Ss[i] := by
  induction Ss with
  | nil => simp
  | cons S rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih]
    constructor
    · rintro (hS | ⟨i, hi⟩)
      · exact ⟨0, hS⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      refine Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i hi

/-! ## Unified gap polyregular step (`polyregular_gap`) -/

/-- Build a polyregular evaluator for a single gap interval specified by optional FO lower/upper
endpoint pair formulas (`none` = inherit parent bound, `some φ` = strict bound at the unique pair
satisfying `φ`). -/
theorem polyregular_gap {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C N : ℕ}
    (I : TwoDimFOInterp Γ Ω) [Fintype (wordCon Γ (I.qRank + 2)).Quotient]
    (colIso : FullCol (wordCon Γ (I.qRank + 2)).Quotient ≃o Fin H)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (loStrict hiStrict hasLo hasHi : Bool)
    (hlvl : ∀ r : Fin R, (lvl₁ r).1 + (lvl₂ r).1 ≤ N + 1)
    (ih : ∀ (loS hiS hL hH : Bool),
      ∃ f : List (RectAlpha Γ H (R + R)) → List Ω,
        IsPolyregular f ∧
        ∀ w', ValidRectWord I colIso (C + 256 * (6 * R * C + 4) + bandGap)
          (refineLvl₁ N lvl₁ lvl₂) (refineLvl₂ N lvl₁ lvl₂) hL hH w' →
          f w' = evalRects I loS hiS hL hH w')
    (loSpec hiSpec : Option ((wordLanguage (RectAlpha Γ H R)).Formula (Fin 2))) :
    let _ := Fintype.ofFinite Γ
    ∃ f : List (RectAlpha Γ H R) → List Ω,
      IsPolyregular f ∧
      ∀ (w : List (RectAlpha Γ H R))
        (hvalid : ValidRectWord I colIso C lvl₁ lvl₂ hasLo hasHi w),
        let _ := domElemLinearOrder I hvalid.1
        let u := w.map Prod.fst
        let castP : Fin w.length → Fin u.length := fun i => i.cast (List.length_map Prod.fst).symm
        let uncastP : Fin u.length → Fin w.length := fun i => i.cast (List.length_map Prod.fst)
        (∀ φLo, loSpec = some φLo → ∃ (l₁ l₂ : Fin w.length),
          (castP l₁, castP l₂) ∈ I.dom u ∧
          InCurInt I loStrict hiStrict hasLo hasHi w l₁ l₂ ∧
          ∀ x y : Fin w.length, wfSat w φLo ![x, y] ↔ x = l₁ ∧ y = l₂) →
        (∀ φHi, hiSpec = some φHi → ∃ (h₁ h₂ : Fin w.length),
          (castP h₁, castP h₂) ∈ I.dom u ∧
          InCurInt I loStrict hiStrict hasLo hasHi w h₁ h₂ ∧
          ∀ x y : Fin w.length, wfSat w φHi ![x, y] ↔ x = h₁ ∧ y = h₂) →
        let subPred : DomElem I u → Prop := fun d =>
          (∀ φLo, loSpec = some φLo → ∀ l₁ l₂, wfSat w φLo ![l₁, l₂] →
            I.relLt u (castP l₁, castP l₂) d.val) ∧
          (∀ φHi, hiSpec = some φHi → ∀ h₁ h₂, wfSat w φHi ![h₁, h₂] →
            I.relLt u d.val (castP h₁, castP h₂))
        (∀ d : DomElem I u, subPred d →
          ¬ TopActiveAt I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w
            (uncastP d.val.1) (uncastP d.val.2)) →
        let _ := domElemFintype I u
        f w = evalDomSet I hvalid.1 (by
          classical
          exact (rectDomSet I loStrict hiStrict hasLo hasHi w).filter subPred) := by
  classical
  let _ := Fintype.ofFinite Γ
  intro _
  let hasLo' := loSpec.isSome || hasLo
  let loStrict' := if loSpec.isSome then true else loStrict
  let hasHi' := hiSpec.isSome || hasHi
  let hiStrict' := if hiSpec.isSome then true else hiStrict
  obtain ⟨fRec, hfRec, hfRec_eq⟩ := ih loStrict' hiStrict' hasLo' hasHi'
  let endForm : Fin 4 → (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) := fun e =>
    match e with
    | 0 => match loSpec with
      | none => wfLetterPred (fun c => c.2.2.2 0) (wfVar 0)
      | some φ => ∃' (wfCall2 φ (wfVar 0) (wfBVar 0))
    | 1 => match loSpec with
      | none => wfLetterPred (fun c => c.2.2.2 1) (wfVar 0)
      | some φ => ∃' (wfCall2 φ (wfBVar 0) (wfVar 0))
    | 2 => match hiSpec with
      | none => wfLetterPred (fun c => c.2.2.2 2) (wfVar 0)
      | some φ => ∃' (wfCall2 φ (wfVar 0) (wfBVar 0))
    | 3 => match hiSpec with
      | none => wfLetterPred (fun c => c.2.2.2 3) (wfVar 0)
      | some φ => ∃' (wfCall2 φ (wfBVar 0) (wfVar 0))
  let pred : Fin H ⊕ Fin 4 → (w : List (RectAlpha Γ H R)) → Fin w.length → Prop :=
    Sum.elim (fun k w z => FixedSide lvl₁ lvl₂ w k z)
      (fun e w z => wfSat w (endForm e) ![z])
  let L : Fin H ⊕ Fin 4 → Language (Marked (RectAlpha Γ H R)) := fun a => markLang1 (pred a)
  have hL : ∀ a, (L a).IsRegular := by
    rintro (k | e)
    · exact isRegular_markLang1_of_formula1 (wfFixedSide lvl₁ lvl₂ k) (pred (Sum.inl k))
        fun w z => wfSat_wfFixedSide lvl₁ lvl₂ k w z
    · exact isRegular_markLang1_of_formula1 (endForm e) (pred (Sum.inr e)) fun _ _ => Iff.rfl
  let π : RectAlpha Γ H R × (Fin H ⊕ Fin 4 → Bool) → RectAlpha Γ H (R + R) := fun p =>
    refineLetter N lvl₁ lvl₂ p.1 (fun k => p.2 (Sum.inl k)) (fun _ => false)
      (fun e => p.2 (Sum.inr e))
  let F : List (RectAlpha Γ H R) → List Ω := fun w =>
    fRec ((List.ofFn fun j : Fin w.length =>
      (w[j], fun a => decide (markAt w j ∈ L a))).map π)
  refine ⟨F, IsPolyregular.comp_regular_mark L hL (IsPolyregular.comp_map π hfRec), ?_⟩
  intro w hvalid _ u castP uncastP hLoSpec hHiSpec subPred hNoTop _
  let fixed : Fin w.length → Fin H → Bool := fun j k => decide (markAt w j ∈ L (Sum.inl k))
  let marks : Fin w.length → Fin 4 → Bool := fun j e => decide (markAt w j ∈ L (Sum.inr e))
  have hfixed_iff : ∀ j k, fixed j k = true ↔ FixedSide lvl₁ lvl₂ w k j := fun j k => by
    simp only [fixed, decide_eq_true_eq, L, mem_markLang1_markAt, pred, Sum.elim_inl]
  have hmarks_iff : ∀ j e, marks j e = true ↔ wfSat w (endForm e) ![j] := fun j e => by
    simp only [marks, decide_eq_true_eq, L, mem_markLang1_markAt, pred, Sum.elim_inr]
  have hFw_eq : F w = fRec (refineWord N lvl₁ lvl₂ w fixed (fun _ _ => false) marks) := by
    dsimp only [F]
    congr 1
    refine List.ext_getElem (by simp [refineWord_length]) fun i hi1 hi2 => ?_
    have hiw : i < w.length := by rw [refineWord_length] at hi2; exact hi2
    rw [refineWord_getElem_nat N lvl₁ lvl₂ w fixed (fun _ _ => false) marks hiw]
    simp [π, fixed, marks]
  rw [hFw_eq]
  have hwf_end0 : ∀ (φ : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2)) (j : Fin w.length),
      wfSat w (∃' (wfCall2 φ (wfVar 0) (wfBVar 0))) ![j] ↔ ∃ y, wfSat w φ ![j, y] := by
    intro φ j
    rw [wfSat_iff_wfEval]
    simp only [wfEval_ex, wfEval_wfCall2, wfTermEval_wfVar, wfTermEval_wfBVar, Fin.snoc_zero,
      Matrix.cons_val_zero]
  have hwf_end1 : ∀ (φ : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2)) (j : Fin w.length),
      wfSat w (∃' (wfCall2 φ (wfBVar 0) (wfVar 0))) ![j] ↔ ∃ x, wfSat w φ ![x, j] := by
    intro φ j
    rw [wfSat_iff_wfEval]
    simp only [wfEval_ex, wfEval_wfCall2, wfTermEval_wfVar, wfTermEval_wfBVar, Fin.snoc_zero,
      Matrix.cons_val_zero]
  have hlo'_t : hasLo' = true →
      (∃! l₁ : Fin w.length, marks l₁ 0 = true) ∧
      (∃! l₂ : Fin w.length, marks l₂ 1 = true) ∧
      ∀ l₁ l₂ : Fin w.length, marks l₁ 0 = true → marks l₂ 1 = true →
        (castP l₁, castP l₂) ∈ I.dom u := by
    intro h
    cases hls : loSpec with
    | none =>
      have hlo : hasLo = true := by simpa [hasLo', hls] using h
      have hm0 : ∀ z, marks z 0 = true ↔ w[z].2.2.2 0 = true := fun z => by
        rw [hmarks_iff z 0]; simp [endForm, hls, wfSat_iff_wfEval]
      have hm1 : ∀ z, marks z 1 = true ↔ w[z].2.2.2 1 = true := fun z => by
        rw [hmarks_iff z 1]; simp [endForm, hls, wfSat_iff_wfEval]
      rcases hvalid.2.2.2.2.1 hlo with ⟨⟨l₁, hl1, hu1⟩, ⟨l₂, hl2, hu2⟩, hdom⟩
      exact ⟨⟨l₁, (hm0 l₁).2 hl1, fun z hz => hu1 z ((hm0 z).1 hz)⟩,
        ⟨l₂, (hm1 l₂).2 hl2, fun z hz => hu2 z ((hm1 z).1 hz)⟩,
        fun z₁ z₂ hz₁ hz₂ => hdom z₁ z₂ ((hm0 z₁).1 hz₁) ((hm1 z₂).1 hz₂)⟩
    | some φLo =>
      obtain ⟨l₁, l₂, hdom, _, huniq⟩ := hLoSpec φLo hls
      have hm0 : ∀ z, marks z 0 = true ↔ z = l₁ := fun z => by
        rw [hmarks_iff z 0]; dsimp only [endForm]; rw [hls, hwf_end0]
        exact ⟨fun ⟨y, hy⟩ => ((huniq z y).1 hy).1, fun h => ⟨l₂, (huniq z l₂).2 ⟨h, rfl⟩⟩⟩
      have hm1 : ∀ z, marks z 1 = true ↔ z = l₂ := fun z => by
        rw [hmarks_iff z 1]; dsimp only [endForm]; rw [hls, hwf_end1]
        exact ⟨fun ⟨x, hx⟩ => ((huniq x z).1 hx).2, fun h => ⟨l₁, (huniq l₁ z).2 ⟨rfl, h⟩⟩⟩
      exact ⟨⟨l₁, (hm0 l₁).2 rfl, fun z hz => (hm0 z).1 hz⟩,
        ⟨l₂, (hm1 l₂).2 rfl, fun z hz => (hm1 z).1 hz⟩,
        fun z₁ z₂ hz₁ hz₂ => by rw [(hm0 z₁).1 hz₁, (hm1 z₂).1 hz₂]; exact hdom⟩
  have hlo'_f : hasLo' = false → ∀ z : Fin w.length, marks z 0 = false ∧ marks z 1 = false := by
    intro h z
    cases hls : loSpec with
    | some _ => simp [hasLo', hls] at h
    | none =>
      have hlo : hasLo = false := by simpa [hasLo', hls] using h
      have h0 := (hvalid.2.2.2.2.2.1 hlo z).1
      have h1 := (hvalid.2.2.2.2.2.1 hlo z).2
      constructor
      · refine Bool.eq_false_iff.2 fun ht => ?_
        have hsat := (hmarks_iff z 0).1 ht
        simp only [endForm, hls, wfSat_iff_wfEval, wfEval_wfLetterPred, wfTermEval_wfVar,
          Matrix.cons_val_zero] at hsat
        rw [h0] at hsat
        exact Bool.false_ne_true hsat
      · refine Bool.eq_false_iff.2 fun ht => ?_
        have hsat := (hmarks_iff z 1).1 ht
        simp only [endForm, hls, wfSat_iff_wfEval, wfEval_wfLetterPred, wfTermEval_wfVar,
          Matrix.cons_val_zero] at hsat
        rw [h1] at hsat
        exact Bool.false_ne_true hsat
  have hhi'_t : hasHi' = true →
      (∃! h₁ : Fin w.length, marks h₁ 2 = true) ∧
      (∃! h₂ : Fin w.length, marks h₂ 3 = true) ∧
      ∀ h₁ h₂ : Fin w.length, marks h₁ 2 = true → marks h₂ 3 = true →
        (castP h₁, castP h₂) ∈ I.dom u := by
    intro h
    cases hhs : hiSpec with
    | none =>
      have hhi : hasHi = true := by simpa [hasHi', hhs] using h
      have hm2 : ∀ z, marks z 2 = true ↔ w[z].2.2.2 2 = true := fun z => by
        rw [hmarks_iff z 2]; simp [endForm, hhs, wfSat_iff_wfEval]
      have hm3 : ∀ z, marks z 3 = true ↔ w[z].2.2.2 3 = true := fun z => by
        rw [hmarks_iff z 3]; simp [endForm, hhs, wfSat_iff_wfEval]
      rcases hvalid.2.2.2.2.2.2.1 hhi with ⟨⟨h₁, hh1, hu1⟩, ⟨h₂, hh2, hu2⟩, hdom⟩
      exact ⟨⟨h₁, (hm2 h₁).2 hh1, fun z hz => hu1 z ((hm2 z).1 hz)⟩,
        ⟨h₂, (hm3 h₂).2 hh2, fun z hz => hu2 z ((hm3 z).1 hz)⟩,
        fun z₁ z₂ hz₁ hz₂ => hdom z₁ z₂ ((hm2 z₁).1 hz₁) ((hm3 z₂).1 hz₂)⟩
    | some φHi =>
      obtain ⟨h₁, h₂, hdom, _, huniq⟩ := hHiSpec φHi hhs
      have hm2 : ∀ z, marks z 2 = true ↔ z = h₁ := fun z => by
        rw [hmarks_iff z 2]; dsimp only [endForm]; rw [hhs, hwf_end0]
        exact ⟨fun ⟨y, hy⟩ => ((huniq z y).1 hy).1, fun h => ⟨h₂, (huniq z h₂).2 ⟨h, rfl⟩⟩⟩
      have hm3 : ∀ z, marks z 3 = true ↔ z = h₂ := fun z => by
        rw [hmarks_iff z 3]; dsimp only [endForm]; rw [hhs, hwf_end1]
        exact ⟨fun ⟨x, hx⟩ => ((huniq x z).1 hx).2, fun h => ⟨h₁, (huniq h₁ z).2 ⟨rfl, h⟩⟩⟩
      exact ⟨⟨h₁, (hm2 h₁).2 rfl, fun z hz => (hm2 z).1 hz⟩,
        ⟨h₂, (hm3 h₂).2 rfl, fun z hz => (hm3 z).1 hz⟩,
        fun z₁ z₂ hz₁ hz₂ => by rw [(hm2 z₁).1 hz₁, (hm3 z₂).1 hz₂]; exact hdom⟩
  have hhi'_f : hasHi' = false → ∀ z : Fin w.length, marks z 2 = false ∧ marks z 3 = false := by
    intro h z
    cases hhs : hiSpec with
    | some _ => simp [hasHi', hhs] at h
    | none =>
      have hhi : hasHi = false := by simpa [hasHi', hhs] using h
      have h2 := (hvalid.2.2.2.2.2.2.2 hhi z).1
      have h3 := (hvalid.2.2.2.2.2.2.2 hhi z).2
      constructor
      · refine Bool.eq_false_iff.2 fun ht => ?_
        have hsat := (hmarks_iff z 2).1 ht
        simp only [endForm, hhs, wfSat_iff_wfEval, wfEval_wfLetterPred, wfTermEval_wfVar,
          Matrix.cons_val_zero] at hsat
        rw [h2] at hsat
        exact Bool.false_ne_true hsat
      · refine Bool.eq_false_iff.2 fun ht => ?_
        have hsat := (hmarks_iff z 3).1 ht
        simp only [endForm, hhs, wfSat_iff_wfEval, wfEval_wfLetterPred, wfTermEval_wfVar,
          Matrix.cons_val_zero] at hsat
        rw [h3] at hsat
        exact Bool.false_ne_true hsat
  have hvalid' := validRectWord_refine (N := N) I hvalid fixed (fun _ _ => false) marks hfixed_iff
    (fun _ _ _ _ => rfl)
    (fun k => by
      rw [finCard_eq_filter_card]
      have hem : (Finset.univ.filter fun z : Fin w.length =>
          BlockStart w k.castSucc z ∧ false = true) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.2 fun _ hz => by simp at hz
      rw [hem]; simp)
    hlo'_t hlo'_f hhi'_t hhi'_f
  rw [hfRec_eq _ hvalid']
  let w' := refineWord N lvl₁ lvl₂ w fixed (fun _ _ => false) marks
  have hwlen : w'.length = w.length :=
    refineWord_length N lvl₁ lvl₂ w fixed (fun _ _ => false) marks
  have huf : w'.map Prod.fst = w.map Prod.fst :=
    refineWord_map_fst N lvl₁ lvl₂ w fixed (fun _ _ => false) marks
  let castP' : Fin w'.length → Fin (w'.map Prod.fst).length :=
    fun i => i.cast (List.length_map Prod.fst).symm
  have hrel_trans : ∀ (u' : List Γ) (hu' : u' = u) (a b c d : Fin u'.length)
      (a₀ b₀ c₀ d₀ : Fin u.length),
      a.1 = a₀.1 → b.1 = b₀.1 → c.1 = c₀.1 → d.1 = d₀.1 →
      (I.relLe u' (a, b) (c, d) ↔ I.relLe u (a₀, b₀) (c₀, d₀)) ∧
      (I.relLt u' (a, b) (c, d) ↔ I.relLt u (a₀, b₀) (c₀, d₀)) := by
    intro u' hu'; subst hu'; intro a b c d a₀ b₀ c₀ d₀ ha hb hc hd
    rw [Fin.ext ha, Fin.ext hb, Fin.ext hc, Fin.ext hd]; exact ⟨Iff.rfl, Iff.rfl⟩
  have hcur'_iff : ∀ x y : Fin w.length,
      InCurInt I loStrict' hiStrict' hasLo' hasHi' w' (x.cast hwlen.symm) (y.cast hwlen.symm) ↔
        ((∀ φLo, loSpec = some φLo → ∀ l₁ l₂, wfSat w φLo ![l₁, l₂] →
            I.relLt u (castP l₁, castP l₂) (castP x, castP y)) ∧
         (loSpec = none → hasLo = true → ∃ l₁ l₂, w[l₁].2.2.2 0 = true ∧ w[l₂].2.2.2 1 = true ∧
            if loStrict then I.relLt u (castP l₁, castP l₂) (castP x, castP y)
            else I.relLe u (castP l₁, castP l₂) (castP x, castP y))) ∧
        ((∀ φHi, hiSpec = some φHi → ∀ h₁ h₂, wfSat w φHi ![h₁, h₂] →
            I.relLt u (castP x, castP y) (castP h₁, castP h₂)) ∧
         (hiSpec = none → hasHi = true → ∃ h₁ h₂, w[h₁].2.2.2 2 = true ∧ w[h₂].2.2.2 3 = true ∧
            if hiStrict then I.relLt u (castP x, castP y) (castP h₁, castP h₂)
            else I.relLe u (castP x, castP y) (castP h₁, castP h₂))) := by
    intro x y
    simp only [inCurInt_iff]
    refine and_congr ?_ ?_
    · cases hls : loSpec with
      | none =>
        have h1 : hasLo' = hasLo := by simp [hasLo', hls]
        have h2 : loStrict' = loStrict := by simp [loStrict', hls]
        rw [h1, h2]
        simp only [reduceCtorEq, false_implies, implies_true, true_and, forall_const]
        refine imp_congr_right fun _ => ?_
        constructor
        · rintro ⟨l₁, l₂, hl1, hl2, hcmp⟩
          have hl1' : marks (l₁.cast hwlen) 0 = true := by
            rwa [refineWord_marks] at hl1
          have hl2' : marks (l₂.cast hwlen) 1 = true := by
            rwa [refineWord_marks] at hl2
          have hw1 : w[l₁.cast hwlen].2.2.2 0 = true := by
            have := (hmarks_iff (l₁.cast hwlen) 0).1 hl1'
            simpa [endForm, hls, wfSat_iff_wfEval] using this
          have hw2 : w[l₂.cast hwlen].2.2.2 1 = true := by
            have := (hmarks_iff (l₂.cast hwlen) 1).1 hl2'
            simpa [endForm, hls, wfSat_iff_wfEval] using this
          refine ⟨l₁.cast hwlen, l₂.cast hwlen, hw1, hw2, ?_⟩
          have htr := hrel_trans (w'.map Prod.fst) huf
            (castP' l₁) (castP' l₂) (castP' (x.cast hwlen.symm)) (castP' (y.cast hwlen.symm))
            (castP (l₁.cast hwlen)) (castP (l₂.cast hwlen)) (castP x) (castP y) rfl rfl rfl rfl
          cases loStrict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
          · exact htr.1.1 hcmp
          · exact htr.2.1 hcmp
        · rintro ⟨l₁, l₂, hw1, hw2, hcmp⟩
          have hl1 : w'[l₁.cast hwlen.symm].2.2.2 0 = true := by
            rw [refineWord_marks]
            exact (hmarks_iff l₁ 0).2 (by simpa [endForm, hls, wfSat_iff_wfEval] using hw1)
          have hl2 : w'[l₂.cast hwlen.symm].2.2.2 1 = true := by
            rw [refineWord_marks]
            exact (hmarks_iff l₂ 1).2 (by simpa [endForm, hls, wfSat_iff_wfEval] using hw2)
          refine ⟨l₁.cast hwlen.symm, l₂.cast hwlen.symm, hl1, hl2, ?_⟩
          have htr := hrel_trans (w'.map Prod.fst) huf
            (castP' (l₁.cast hwlen.symm)) (castP' (l₂.cast hwlen.symm))
            (castP' (x.cast hwlen.symm)) (castP' (y.cast hwlen.symm))
            (castP l₁) (castP l₂) (castP x) (castP y) rfl rfl rfl rfl
          cases loStrict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
          · exact htr.1.2 hcmp
          · exact htr.2.2 hcmp
      | some φLo =>
        have h1 : hasLo' = true := by simp [hasLo', hls]
        have h2 : loStrict' = true := by simp [loStrict', hls]
        obtain ⟨l₁₀, l₂₀, _, _, huniq⟩ := hLoSpec φLo hls
        rw [h1, h2]
        simp only [true_implies, ↓reduceIte, Option.some.injEq, forall_eq', reduceCtorEq,
          false_implies, and_true]
        constructor
        · rintro ⟨l₁, l₂, hl1, hl2, hcmp⟩ l₁' l₂' hsat
          have hl1' : marks (l₁.cast hwlen) 0 = true := by
            rwa [refineWord_marks] at hl1
          have hl2' : marks (l₂.cast hwlen) 1 = true := by
            rwa [refineWord_marks] at hl2
          have hs0 : wfSat w (endForm 0) ![l₁.cast hwlen] := (hmarks_iff _ 0).1 hl1'
          have hs1 : wfSat w (endForm 1) ![l₂.cast hwlen] := (hmarks_iff _ 1).1 hl2'
          dsimp only [endForm] at hs0 hs1
          rw [hls, hwf_end0] at hs0
          rw [hls, hwf_end1] at hs1
          rcases hs0 with ⟨_, hy⟩
          rcases hs1 with ⟨_, hx⟩
          have he1 : l₁.cast hwlen = l₁₀ := ((huniq _ _).1 hy).1
          have he2 : l₂.cast hwlen = l₂₀ := ((huniq _ _).1 hx).2
          rcases (huniq l₁' l₂').1 hsat with ⟨rfl, rfl⟩
          have htr := hrel_trans (w'.map Prod.fst) huf
            (castP' l₁) (castP' l₂) (castP' (x.cast hwlen.symm)) (castP' (y.cast hwlen.symm))
            (castP (l₁.cast hwlen)) (castP (l₂.cast hwlen)) (castP x) (castP y) rfl rfl rfl rfl
          rw [he1, he2] at htr
          exact htr.2.1 hcmp
        · intro h
          have hl1 : w'[l₁₀.cast hwlen.symm].2.2.2 0 = true := by
            rw [refineWord_marks]
            refine (hmarks_iff l₁₀ 0).2 ?_; dsimp only [endForm]; rw [hls, hwf_end0]
            exact ⟨l₂₀, (huniq l₁₀ l₂₀).2 ⟨rfl, rfl⟩⟩
          have hl2 : w'[l₂₀.cast hwlen.symm].2.2.2 1 = true := by
            rw [refineWord_marks]
            refine (hmarks_iff l₂₀ 1).2 ?_; dsimp only [endForm]; rw [hls, hwf_end1]
            exact ⟨l₁₀, (huniq l₁₀ l₂₀).2 ⟨rfl, rfl⟩⟩
          have htr := hrel_trans (w'.map Prod.fst) huf
            (castP' (l₁₀.cast hwlen.symm)) (castP' (l₂₀.cast hwlen.symm))
            (castP' (x.cast hwlen.symm)) (castP' (y.cast hwlen.symm))
            (castP l₁₀) (castP l₂₀) (castP x) (castP y) rfl rfl rfl rfl
          exact ⟨l₁₀.cast hwlen.symm, l₂₀.cast hwlen.symm, hl1, hl2,
            htr.2.2 (h l₁₀ l₂₀ ((huniq l₁₀ l₂₀).2 ⟨rfl, rfl⟩))⟩
    · cases hhs : hiSpec with
      | none =>
        have h1 : hasHi' = hasHi := by simp [hasHi', hhs]
        have h2 : hiStrict' = hiStrict := by simp [hiStrict', hhs]
        rw [h1, h2]
        simp only [reduceCtorEq, false_implies, implies_true, true_and, forall_const]
        refine imp_congr_right fun _ => ?_
        constructor
        · rintro ⟨h₁, h₂, hh1, hh2, hcmp⟩
          have hh1' : marks (h₁.cast hwlen) 2 = true := by
            rwa [refineWord_marks] at hh1
          have hh2' : marks (h₂.cast hwlen) 3 = true := by
            rwa [refineWord_marks] at hh2
          have hw1 : w[h₁.cast hwlen].2.2.2 2 = true := by
            have := (hmarks_iff (h₁.cast hwlen) 2).1 hh1'
            simpa [endForm, hhs, wfSat_iff_wfEval] using this
          have hw2 : w[h₂.cast hwlen].2.2.2 3 = true := by
            have := (hmarks_iff (h₂.cast hwlen) 3).1 hh2'
            simpa [endForm, hhs, wfSat_iff_wfEval] using this
          refine ⟨h₁.cast hwlen, h₂.cast hwlen, hw1, hw2, ?_⟩
          have htr := hrel_trans (w'.map Prod.fst) huf
            (castP' (x.cast hwlen.symm)) (castP' (y.cast hwlen.symm)) (castP' h₁) (castP' h₂)
            (castP x) (castP y) (castP (h₁.cast hwlen)) (castP (h₂.cast hwlen)) rfl rfl rfl rfl
          cases hiStrict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
          · exact htr.1.1 hcmp
          · exact htr.2.1 hcmp
        · rintro ⟨h₁, h₂, hw1, hw2, hcmp⟩
          have hh1 : w'[h₁.cast hwlen.symm].2.2.2 2 = true := by
            rw [refineWord_marks]
            exact (hmarks_iff h₁ 2).2 (by simpa [endForm, hhs, wfSat_iff_wfEval] using hw1)
          have hh2 : w'[h₂.cast hwlen.symm].2.2.2 3 = true := by
            rw [refineWord_marks]
            exact (hmarks_iff h₂ 3).2 (by simpa [endForm, hhs, wfSat_iff_wfEval] using hw2)
          refine ⟨h₁.cast hwlen.symm, h₂.cast hwlen.symm, hh1, hh2, ?_⟩
          have htr := hrel_trans (w'.map Prod.fst) huf
            (castP' (x.cast hwlen.symm)) (castP' (y.cast hwlen.symm))
            (castP' (h₁.cast hwlen.symm)) (castP' (h₂.cast hwlen.symm))
            (castP x) (castP y) (castP h₁) (castP h₂) rfl rfl rfl rfl
          cases hiStrict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
          · exact htr.1.2 hcmp
          · exact htr.2.2 hcmp
      | some φHi =>
        have h1 : hasHi' = true := by simp [hasHi', hhs]
        have h2 : hiStrict' = true := by simp [hiStrict', hhs]
        obtain ⟨h₁₀, h₂₀, _, _, huniq⟩ := hHiSpec φHi hhs
        rw [h1, h2]
        simp only [true_implies, ↓reduceIte, Option.some.injEq, forall_eq', reduceCtorEq,
          false_implies, and_true]
        constructor
        · rintro ⟨h₁, h₂, hh1, hh2, hcmp⟩ h₁' h₂' hsat
          have hh1' : marks (h₁.cast hwlen) 2 = true := by
            rwa [refineWord_marks] at hh1
          have hh2' : marks (h₂.cast hwlen) 3 = true := by
            rwa [refineWord_marks] at hh2
          have hs2 : wfSat w (endForm 2) ![h₁.cast hwlen] := (hmarks_iff _ 2).1 hh1'
          have hs3 : wfSat w (endForm 3) ![h₂.cast hwlen] := (hmarks_iff _ 3).1 hh2'
          dsimp only [endForm] at hs2 hs3
          rw [hhs, hwf_end0] at hs2
          rw [hhs, hwf_end1] at hs3
          rcases hs2 with ⟨_, hy⟩
          rcases hs3 with ⟨_, hx⟩
          have he1 : h₁.cast hwlen = h₁₀ := ((huniq _ _).1 hy).1
          have he2 : h₂.cast hwlen = h₂₀ := ((huniq _ _).1 hx).2
          rcases (huniq h₁' h₂').1 hsat with ⟨rfl, rfl⟩
          have htr := hrel_trans (w'.map Prod.fst) huf
            (castP' (x.cast hwlen.symm)) (castP' (y.cast hwlen.symm)) (castP' h₁) (castP' h₂)
            (castP x) (castP y) (castP (h₁.cast hwlen)) (castP (h₂.cast hwlen)) rfl rfl rfl rfl
          rw [he1, he2] at htr
          exact htr.2.1 hcmp
        · intro h
          have hh1 : w'[h₁₀.cast hwlen.symm].2.2.2 2 = true := by
            rw [refineWord_marks]
            refine (hmarks_iff h₁₀ 2).2 ?_; dsimp only [endForm]; rw [hhs, hwf_end0]
            exact ⟨h₂₀, (huniq h₁₀ h₂₀).2 ⟨rfl, rfl⟩⟩
          have hh2 : w'[h₂₀.cast hwlen.symm].2.2.2 3 = true := by
            rw [refineWord_marks]
            refine (hmarks_iff h₂₀ 3).2 ?_; dsimp only [endForm]; rw [hhs, hwf_end1]
            exact ⟨h₁₀, (huniq h₁₀ h₂₀).2 ⟨rfl, rfl⟩⟩
          have htr := hrel_trans (w'.map Prod.fst) huf
            (castP' (x.cast hwlen.symm)) (castP' (y.cast hwlen.symm))
            (castP' (h₁₀.cast hwlen.symm)) (castP' (h₂₀.cast hwlen.symm))
            (castP x) (castP y) (castP h₁₀) (castP h₂₀) rfl rfl rfl rfl
          exact ⟨h₁₀.cast hwlen.symm, h₂₀.cast hwlen.symm, hh1, hh2,
            htr.2.2 (h h₁₀ h₂₀ ((huniq h₁₀ h₂₀).2 ⟨rfl, rfl⟩))⟩
  refine evalRects_refine_eq I fixed (fun _ _ => false) marks hvalid.1 _ fun d => ?_
  let x := uncastP d.val.1
  let y := uncastP d.val.2
  have hsub_int : InCurInt I loStrict' hiStrict' hasLo' hasHi' w'
        (x.cast hwlen.symm) (y.cast hwlen.symm) →
      InCurInt I loStrict hiStrict hasLo hasHi w x y := by
    intro hint'
    rcases (hcur'_iff x y).1 hint' with ⟨⟨hlo_s, hlo_n⟩, ⟨hhi_s, hhi_n⟩⟩
    constructor
    · intro hlo
      cases hls : loSpec with
      | none => exact hlo_n hls hlo
      | some φLo =>
        obtain ⟨l₁₀, l₂₀, hd0, hint0, huniq⟩ := hLoSpec φLo hls
        rcases hint0.1 hlo with ⟨p₁, p₂, hp1, hp2, hcmp⟩
        have hp_dom : (castP p₁, castP p₂) ∈ I.dom u :=
          (hvalid.2.2.2.2.1 hlo).2.2 p₁ p₂ hp1 hp2
        let dp : DomElem I u := ⟨(castP p₁, castP p₂), hp_dom⟩
        let d0 : DomElem I u := ⟨(castP l₁₀, castP l₂₀), hd0⟩
        have hlt : d0 < d := by
          change I.relLt u d0.val d.val
          exact hlo_s φLo hls l₁₀ l₂₀ ((huniq l₁₀ l₂₀).2 ⟨rfl, rfl⟩)
        refine ⟨p₁, p₂, hp1, hp2, ?_⟩
        cases loStrict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
        · have hle : dp ≤ d0 := hcmp
          exact le_of_lt (lt_of_le_of_lt hle hlt)
        · have hlt0 : dp < d0 := hcmp
          exact lt_trans hlt0 hlt
    · intro hhi
      cases hhs : hiSpec with
      | none => exact hhi_n hhs hhi
      | some φHi =>
        obtain ⟨h₁₀, h₂₀, hd0, hint0, huniq⟩ := hHiSpec φHi hhs
        rcases hint0.2 hhi with ⟨p₁, p₂, hp1, hp2, hcmp⟩
        have hp_dom : (castP p₁, castP p₂) ∈ I.dom u :=
          (hvalid.2.2.2.2.2.2.1 hhi).2.2 p₁ p₂ hp1 hp2
        let dp : DomElem I u := ⟨(castP p₁, castP p₂), hp_dom⟩
        let d0 : DomElem I u := ⟨(castP h₁₀, castP h₂₀), hd0⟩
        have hlt : d < d0 := by
          change I.relLt u d.val d0.val
          exact hhi_s φHi hhs h₁₀ h₂₀ ((huniq h₁₀ h₂₀).2 ⟨rfl, rfl⟩)
        refine ⟨p₁, p₂, hp1, hp2, ?_⟩
        cases hiStrict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
        · have hle : d0 ≤ dp := hcmp
          exact le_of_lt (lt_of_lt_of_le hlt hle)
        · have hlt0 : d0 < dp := hcmp
          exact lt_trans hlt hlt0
  have hiff := inRectDom_refineWord_iff hlvl fixed (fun _ _ => false) marks hfixed_iff x y hsub_int
    (fun hint' htop => by
      rcases (hcur'_iff x y).1 hint' with ⟨⟨hlo_s, _⟩, ⟨hhi_s, _⟩⟩
      exact absurd htop (hNoTop d ⟨hlo_s, hhi_s⟩))
  dsimp only at hiff
  rw [Finset.mem_filter, mem_rectDomSet, hiff, hcur'_iff x y]
  constructor
  · rintro ⟨hird, hlo_s, hhi_s⟩
    refine ⟨hird, ⟨hlo_s, fun _ hlo => hird.2.1.1 hlo⟩, ⟨hhi_s, fun _ hhi => hird.2.1.2 hhi⟩⟩
  · rintro ⟨hird, ⟨hlo_s, _⟩, ⟨hhi_s, _⟩⟩
    exact ⟨hird, hlo_s, hhi_s⟩

/-! ## Active-band polyregular step (`polyregular_band`) -/

/-- Build a polyregular evaluator for a single band slice at outer marked position `tStart`. -/
private theorem polyregular_band_slice {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C N : ℕ}
    (I : TwoDimFOInterp Γ Ω) [Fintype (wordCon Γ (I.qRank + 2)).Quotient]
    (colIso : FullCol (wordCon Γ (I.qRank + 2)).Quotient ≃o Fin H)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (loStrict hiStrict hasLo hasHi : Bool)
    (hlvl : ∀ r : Fin R, (lvl₁ r).1 + (lvl₂ r).1 ≤ N + 1)
    (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (hm : m.1 < plan.numBands.1)
    (ih : ∀ (loS hiS hL hH : Bool),
      ∃ f : List (RectAlpha Γ H (R + R)) → List Ω,
        IsPolyregular f ∧
        ∀ w', ValidRectWord I colIso (C + 256 * (6 * R * C + 4) + bandGap)
          (refineLvl₁ N lvl₁ lvl₂) (refineLvl₂ N lvl₁ lvl₂) hL hH w' →
          f w' = evalRects I loS hiS hL hH w')
    (loStrict' : Bool) (φLo : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 3)) :
    let _ := Fintype.ofFinite Γ
    ∃ g : List (Marked (RectAlpha Γ H R)) → List Ω,
      IsPolyregular g ∧
      ∀ (w : List (RectAlpha Γ H R))
        (hvalid : ValidRectWord I colIso C lvl₁ lvl₂ hasLo hasHi w),
        MatchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan w →
        ∀ (tStart : Fin w.length),
        IsStepStartAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart →
        let _ := domElemLinearOrder I hvalid.1
        let u := w.map Prod.fst
        let castP : Fin w.length → Fin u.length := fun i => i.cast (List.length_map Prod.fst).symm
        let uncastP : Fin u.length → Fin w.length := fun i => i.cast (List.length_map Prod.fst)
        (∃ l₁ l₂ : Fin w.length,
          (castP l₁, castP l₂) ∈ I.dom u ∧
          (∀ x y : Fin w.length, wfSat w φLo ![tStart, x, y] ↔ x = l₁ ∧ y = l₂) ∧
          (∀ d : DomElem I u,
            ((if loStrict' then I.relLt u (castP l₁, castP l₂) d.val
              else I.relLe u (castP l₁, castP l₂) d.val) ∧
             ∀ h₁ h₂ : Fin w.length,
               IsMaxPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart h₁ h₂ →
               I.relLe u d.val (castP h₁, castP h₂)) ↔
            InSliceAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart
              (uncastP d.val.1) (uncastP d.val.2))) →
        let _ := domElemFintype I u
        g (markAt w tStart) = evalDomSet I hvalid.1 (by
          classical
          exact (rectDomSet I loStrict hiStrict hasLo hasHi w).filter fun d =>
            InSliceAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart
              (uncastP d.val.1) (uncastP d.val.2)) := by
  classical
  let _ := Fintype.ofFinite Γ
  intro _
  obtain ⟨fRec, hfRec, hfRec_eq⟩ := ih loStrict' false true true
  let c_m := plan.bandChain m
  let k_m := plan.chainLvl c_m
  let desc_m := plan.bandDesc m
  let φHi := wfIsMaxPrefLe I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m
  let endForm2 : Fin 4 → (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) := fun
    | 0 => ∃' (wfCall3 φLo (wfVar 0) (wfVar 1) (wfBVar 0))
    | 1 => ∃' (wfCall3 φLo (wfVar 0) (wfBVar 0) (wfVar 1))
    | 2 => ∃' (wfCall3 φHi (wfVar 0) (wfVar 1) (wfBVar 0))
    | 3 => ∃' (wfCall3 φHi (wfVar 0) (wfBVar 0) (wfVar 1))
  let pred2 : Fin H ⊕ Unit ⊕ Fin 4 →
      (w : List (RectAlpha Γ H R)) → Fin w.length → Fin w.length → Prop :=
    Sum.elim (fun k w _ z => FixedSide lvl₁ lvl₂ w k z)
      (Sum.elim (fun _ w t z => InWin48At lvl₁ lvl₂ c_m.1 k_m desc_m w t z)
        (fun e w t z => wfSat w (endForm2 e) ![t, z]))
  let L2 : Fin H ⊕ Unit ⊕ Fin 4 → Language (Marked (Marked (RectAlpha Γ H R))) :=
    fun a => markLang2 (pred2 a)
  have hL2 : ∀ a, (L2 a).IsRegular := by
    rintro (k | ⟨⟩ | e)
    · exact isRegular_markLang2_of_formula2 (wfCall1 (wfFixedSide lvl₁ lvl₂ k) (wfVar 1))
        (pred2 (Sum.inl k)) fun w t z => by
          rw [wfSat_iff_wfEval, wfEval_wfCall1, wfTermEval_wfVar, Matrix.cons_val_one]
          have hvec : (fun _ : Fin 1 => z) = ![z] := funext fun i => by fin_cases i; rfl
          simpa [pred2, hvec] using wfSat_wfFixedSide lvl₁ lvl₂ k w z
    · exact isRegular_markLang2_of_formula2 (wfInWin48 lvl₁ lvl₂ c_m.1 k_m desc_m)
        (pred2 (Sum.inr (Sum.inl ())))
        fun w t z => wfSat_wfInWin48 lvl₁ lvl₂ c_m.1 k_m desc_m w t z
    · exact isRegular_markLang2_of_formula2 (endForm2 e) (pred2 (Sum.inr (Sum.inr e)))
        fun _ _ _ => Iff.rfl
  let π : Marked (RectAlpha Γ H R) × (Fin H ⊕ Unit ⊕ Fin 4 → Bool) → RectAlpha Γ H (R + R) :=
    fun p => refineLetter N lvl₁ lvl₂ (Sum.elim id id p.1)
      (fun k => p.2 (Sum.inl k))
      (fun k => decide (k = k_m) && p.2 (Sum.inr (Sum.inl ())))
      (fun e => p.2 (Sum.inr (Sum.inr e)))
  let g : List (Marked (RectAlpha Γ H R)) → List Ω := fun u =>
    fRec ((List.ofFn fun j : Fin u.length =>
      (u[j], fun a => decide (markAt u j ∈ L2 a))).map π)
  refine ⟨g, IsPolyregular.comp_regular_mark L2 hL2 (IsPolyregular.comp_map π hfRec), ?_⟩
  intro w hvalid hmp tStart hstep _ u castP uncastP ⟨l₁, l₂, hl_dom, hl_uniq, hslice_eq⟩ _
  let fixed : Fin w.length → Fin H → Bool :=
    fun z k => decide (FixedSide lvl₁ lvl₂ w k z)
  let win : Fin w.length → Fin H → Bool :=
    fun z k => decide (k = k_m) && decide (InWin48At lvl₁ lvl₂ c_m.1 k_m desc_m w tStart z)
  let marks : Fin w.length → Fin 4 → Bool :=
    fun z e => decide (wfSat w (endForm2 e) ![tStart, z])
  have hg_eq : g (markAt w tStart) = fRec (refineWord N lvl₁ lvl₂ w fixed win marks) := by
    dsimp only [g]
    congr 1
    refine List.ext_getElem (by simp [refineWord_length, markAt_length]) fun i hi1 hi2 => ?_
    have hiw : i < w.length := by rw [refineWord_length] at hi2; exact hi2
    have him : i < (markAt w tStart).length := by rw [markAt_length]; exact hiw
    rw [refineWord_getElem_nat N lvl₁ lvl₂ w fixed win marks hiw]
    simp only [List.getElem_map, List.getElem_ofFn, π]
    let jm : Fin (markAt w tStart).length := ⟨i, him⟩
    let jw : Fin w.length := ⟨i, hiw⟩
    have hfst : Sum.elim id id (markAt w tStart)[jm] = w[jw] := by
      rw [Fin.getElem_fin, Fin.getElem_fin, markAt_getElem w tStart him]; split_ifs <;> rfl
    rw [hfst]
    congr 1
    · funext k
      simp only [fixed, L2, mem_markLang2_markAt, pred2, Sum.elim_inl]
      rfl
    · funext k
      simp only [win, L2, mem_markLang2_markAt, pred2, Sum.elim_inr, Sum.elim_inl]
      rfl
    · funext e
      simp only [marks, L2, mem_markLang2_markAt, pred2, Sum.elim_inr]
      rfl
  rw [hg_eq]
  have hch_lt := matchesPlan_bandChain_lt hmp hm
  have hwf_lo0 : ∀ z, wfSat w (endForm2 0) ![tStart, z] ↔ ∃ y, wfSat w φLo ![tStart, z, y] := by
    intro z; rw [wfSat_iff_wfEval]
    simp only [endForm2, wfEval_ex, wfEval_wfCall3, wfTermEval_wfVar, wfTermEval_wfBVar,
      Fin.snoc_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hwf_lo1 : ∀ z, wfSat w (endForm2 1) ![tStart, z] ↔ ∃ x, wfSat w φLo ![tStart, x, z] := by
    intro z; rw [wfSat_iff_wfEval]
    simp only [endForm2, wfEval_ex, wfEval_wfCall3, wfTermEval_wfVar, wfTermEval_wfBVar,
      Fin.snoc_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hwf_hi0 : ∀ z, wfSat w (endForm2 2) ![tStart, z] ↔
      ∃ y, IsMaxPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart z y := by
    intro z; rw [wfSat_iff_wfEval]
    simp only [endForm2, φHi, wfEval_ex, wfEval_wfCall3, wfTermEval_wfVar, wfTermEval_wfBVar,
      Fin.snoc_zero, Matrix.cons_val_zero, Matrix.cons_val_one, wfSat_wfIsMaxPrefLe]
  have hwf_hi1 : ∀ z, wfSat w (endForm2 3) ![tStart, z] ↔
      ∃ x, IsMaxPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x z := by
    intro z; rw [wfSat_iff_wfEval]
    simp only [endForm2, φHi, wfEval_ex, wfEval_wfCall3, wfTermEval_wfVar, wfTermEval_wfBVar,
      Fin.snoc_zero, Matrix.cons_val_zero, Matrix.cons_val_one, wfSat_wfIsMaxPrefLe]
  have hpreLe_ne :
      ∃ x y, BandPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y := by
    rcases hstep with ⟨xs, ys, hbb, _⟩
    exact ⟨xs, ys, tStart, by cases plan.bandDesc m <;> simp, hbb⟩
  obtain ⟨h₁, h₂, hh_dom, _, _, hh_uniq⟩ :=
    existsUnique_max_domPair I hvalid.1 (List.length_map Prod.fst).symm
      (BandPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart)
      (fun x y ⟨_, _, hbb⟩ => hbb.2.2.1) hpreLe_ne
  have hm0 : ∀ z, marks z 0 = true ↔ z = l₁ := fun z => by
    simp only [marks, decide_eq_true_eq, hwf_lo0]
    exact ⟨fun ⟨y, hy⟩ => ((hl_uniq z y).1 hy).1, fun h => ⟨l₂, (hl_uniq z l₂).2 ⟨h, rfl⟩⟩⟩
  have hm1 : ∀ z, marks z 1 = true ↔ z = l₂ := fun z => by
    simp only [marks, decide_eq_true_eq, hwf_lo1]
    exact ⟨fun ⟨x, hx⟩ => ((hl_uniq x z).1 hx).2, fun h => ⟨l₁, (hl_uniq l₁ z).2 ⟨rfl, h⟩⟩⟩
  have hm2 : ∀ z, marks z 2 = true ↔ z = h₁ := fun z => by
    simp only [marks, decide_eq_true_eq, hwf_hi0]
    exact ⟨fun ⟨y, hy⟩ => ((hh_uniq z y).1 hy).1, fun h => ⟨h₂, (hh_uniq z h₂).2 ⟨h, rfl⟩⟩⟩
  have hm3 : ∀ z, marks z 3 = true ↔ z = h₂ := fun z => by
    simp only [marks, decide_eq_true_eq, hwf_hi1]
    exact ⟨fun ⟨x, hx⟩ => ((hh_uniq x z).1 hx).2, fun h => ⟨h₁, (hh_uniq h₁ z).2 ⟨rfl, h⟩⟩⟩
  have hvalid' := validRectWord_refine (N := N) (hasLo' := true) (hasHi' := true)
    I hvalid fixed win marks
    (fun z k => by simp [fixed])
    (fun k x y hs => by
      by_cases hkk : k = k_m
      · subst hkk
        simp only [win, decide_true, Bool.true_and]
        exact Bool.eq_iff_iff.2 (by
          simp only [decide_eq_true_eq]
          exact inWin48At_congr hvalid.2.2.1 desc_m hch_lt.2 tStart hs)
      · simp [win, hkk])
    (fun k => by
      by_cases hkk : k = k_m
      · subst hkk
        have h1 := inWin48_blocks_le (lvl₁ := lvl₁) (lvl₂ := lvl₂) c_m.1 k_m desc_m w tStart
        have hcongr : finCard (fun z : Fin w.length =>
            BlockStart w k_m.castSucc z ∧ win z k_m = true) = finCard (fun z : Fin w.length =>
            BlockStart w k_m.castSucc z ∧ InWin48At lvl₁ lvl₂ c_m.1 k_m desc_m w tStart z) :=
          finCard_congr fun z => and_congr_right fun _ => by simp [win]
        rwa [← hcongr] at h1
      · rw [finCard_eq_filter_card]
        have hem : (Finset.univ.filter fun z : Fin w.length =>
            BlockStart w k.castSucc z ∧ win z k = true) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.2 fun _ hz => by simp [win, hkk] at hz
        rw [hem]; simp)
    (fun _ => ⟨⟨l₁, (hm0 l₁).2 rfl, fun z hz => (hm0 z).1 hz⟩,
      ⟨l₂, (hm1 l₂).2 rfl, fun z hz => (hm1 z).1 hz⟩,
      fun z₁ z₂ hz₁ hz₂ => by rw [(hm0 z₁).1 hz₁, (hm1 z₂).1 hz₂]; exact hl_dom⟩)
    (fun h => by cases h)
    (fun _ => ⟨⟨h₁, (hm2 h₁).2 rfl, fun z hz => (hm2 z).1 hz⟩,
      ⟨h₂, (hm3 h₂).2 rfl, fun z hz => (hm3 z).1 hz⟩,
      fun z₁ z₂ hz₁ hz₂ => by rw [(hm2 z₁).1 hz₁, (hm3 z₂).1 hz₂]; exact hh_dom⟩)
    (fun h => by cases h)
  rw [hfRec_eq _ hvalid']
  let w' := refineWord N lvl₁ lvl₂ w fixed win marks
  have hwlen : w'.length = w.length := refineWord_length N lvl₁ lvl₂ w fixed win marks
  have huf : w'.map Prod.fst = w.map Prod.fst := refineWord_map_fst N lvl₁ lvl₂ w fixed win marks
  let castP' : Fin w'.length → Fin (w'.map Prod.fst).length :=
    fun i => i.cast (List.length_map Prod.fst).symm
  have hrel_trans : ∀ (u' : List Γ) (hu' : u' = u) (a b c d : Fin u'.length)
      (a₀ b₀ c₀ d₀ : Fin u.length),
      a.1 = a₀.1 → b.1 = b₀.1 → c.1 = c₀.1 → d.1 = d₀.1 →
      (I.relLe u' (a, b) (c, d) ↔ I.relLe u (a₀, b₀) (c₀, d₀)) ∧
      (I.relLt u' (a, b) (c, d) ↔ I.relLt u (a₀, b₀) (c₀, d₀)) := by
    intro u' hu'; subst hu'; intro a b c d a₀ b₀ c₀ d₀ ha hb hc hd
    rw [Fin.ext ha, Fin.ext hb, Fin.ext hc, Fin.ext hd]; exact ⟨Iff.rfl, Iff.rfl⟩
  have hcur'_iff : ∀ d : DomElem I u,
      InCurInt I loStrict' false true true w'
        ((uncastP d.val.1).cast hwlen.symm) ((uncastP d.val.2).cast hwlen.symm) ↔
      InSliceAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart
        (uncastP d.val.1) (uncastP d.val.2) := by
    intro d
    rw [← hslice_eq d]
    simp only [inCurInt_iff]
    simp only [true_implies, Bool.false_eq_true, ↓reduceIte]
    refine and_congr ?_ ?_
    · constructor
      · rintro ⟨a, b, ha, hb, hcmp⟩
        have ha' : a.cast hwlen = l₁ := (hm0 _).1 (by rwa [refineWord_marks] at ha)
        have hb' : b.cast hwlen = l₂ := (hm1 _).1 (by rwa [refineWord_marks] at hb)
        have htr := hrel_trans (w'.map Prod.fst) huf
          (castP' a) (castP' b) (castP' ((uncastP d.val.1).cast hwlen.symm))
          (castP' ((uncastP d.val.2).cast hwlen.symm))
          (castP (a.cast hwlen)) (castP (b.cast hwlen)) d.val.1 d.val.2 rfl rfl rfl rfl
        rw [ha', hb'] at htr
        cases loStrict' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
        · exact htr.1.1 hcmp
        · exact htr.2.1 hcmp
      · intro hcmp
        have ha : w'[l₁.cast hwlen.symm].2.2.2 0 = true := by
          rw [refineWord_marks]; exact (hm0 l₁).2 rfl
        have hb : w'[l₂.cast hwlen.symm].2.2.2 1 = true := by
          rw [refineWord_marks]; exact (hm1 l₂).2 rfl
        have htr := hrel_trans (w'.map Prod.fst) huf
          (castP' (l₁.cast hwlen.symm)) (castP' (l₂.cast hwlen.symm))
          (castP' ((uncastP d.val.1).cast hwlen.symm))
          (castP' ((uncastP d.val.2).cast hwlen.symm))
          (castP l₁) (castP l₂) d.val.1 d.val.2 rfl rfl rfl rfl
        refine ⟨l₁.cast hwlen.symm, l₂.cast hwlen.symm, ha, hb, ?_⟩
        cases loStrict' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
        · exact htr.1.2 hcmp
        · exact htr.2.2 hcmp
    · constructor
      · rintro ⟨a, b, ha, hb, hcmp⟩ h₁' h₂' hmax
        have ha' : a.cast hwlen = h₁ := (hm2 _).1 (by rwa [refineWord_marks] at ha)
        have hb' : b.cast hwlen = h₂ := (hm3 _).1 (by rwa [refineWord_marks] at hb)
        rcases (hh_uniq h₁' h₂').1 hmax with ⟨rfl, rfl⟩
        have htr := hrel_trans (w'.map Prod.fst) huf
          (castP' ((uncastP d.val.1).cast hwlen.symm))
          (castP' ((uncastP d.val.2).cast hwlen.symm)) (castP' a) (castP' b)
          d.val.1 d.val.2 (castP (a.cast hwlen)) (castP (b.cast hwlen)) rfl rfl rfl rfl
        rw [ha', hb'] at htr
        exact htr.1.1 hcmp
      · intro hcmp
        have ha : w'[h₁.cast hwlen.symm].2.2.2 2 = true := by
          rw [refineWord_marks]; exact (hm2 h₁).2 rfl
        have hb : w'[h₂.cast hwlen.symm].2.2.2 3 = true := by
          rw [refineWord_marks]; exact (hm3 h₂).2 rfl
        have htr := hrel_trans (w'.map Prod.fst) huf
          (castP' ((uncastP d.val.1).cast hwlen.symm))
          (castP' ((uncastP d.val.2).cast hwlen.symm))
          (castP' (h₁.cast hwlen.symm)) (castP' (h₂.cast hwlen.symm))
          d.val.1 d.val.2 (castP h₁) (castP h₂) rfl rfl rfl rfl
        exact ⟨h₁.cast hwlen.symm, h₂.cast hwlen.symm, ha, hb,
          htr.1.2 (hcmp h₁ h₂ ((hh_uniq h₁ h₂).2 ⟨rfl, rfl⟩))⟩
  refine evalRects_refine_eq I fixed win marks hvalid.1 _ fun d => ?_
  let x := uncastP d.val.1
  let y := uncastP d.val.2
  have hsub_int : InCurInt I loStrict' false true true w' (x.cast hwlen.symm) (y.cast hwlen.symm) →
      InCurInt I loStrict hiStrict hasLo hasHi w x y := by
    intro hint'
    have hsl := (hcur'_iff d).1 hint'
    constructor
    · intro hlo
      rcases hsl.1 with ⟨w₁, w₂, hbr, hle⟩
      rcases hbr.2.1.1 hlo with ⟨p₁, p₂, hp1, hp2, hcmp⟩
      let dp : DomElem I u := ⟨(castP p₁, castP p₂), (hvalid.2.2.2.2.1 hlo).2.2 p₁ p₂ hp1 hp2⟩
      let dw : DomElem I u := ⟨(castP w₁, castP w₂), hbr.1⟩
      have hwd : dw ≤ d := hle
      refine ⟨p₁, p₂, hp1, hp2, ?_⟩
      cases loStrict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
      · exact le_trans (show dp ≤ dw from hcmp) hwd
      · exact lt_of_lt_of_le (show dp < dw from hcmp) hwd
    · intro hhi
      rcases hsl.2.2 with ⟨y₁, y₂, ⟨_, _, hbb⟩, hle⟩
      rcases hbb.2.2.2.1.2 hhi with ⟨p₁, p₂, hp1, hp2, hcmp⟩
      let dp : DomElem I u := ⟨(castP p₁, castP p₂), (hvalid.2.2.2.2.2.2.1 hhi).2.2 p₁ p₂ hp1 hp2⟩
      let dy : DomElem I u := ⟨(castP y₁, castP y₂), hbb.2.2.1⟩
      have hdy : d ≤ dy := hle
      refine ⟨p₁, p₂, hp1, hp2, ?_⟩
      cases hiStrict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
      · exact le_trans hdy (show dy ≤ dp from hcmp)
      · exact lt_of_le_of_lt hdy (show dy < dp from hcmp)
  have htop_cov : InCurInt I loStrict' false true true w' (x.cast hwlen.symm) (y.cast hwlen.symm) →
      TopActiveAt I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w x y →
      ∀ r : Fin R, (lvl₁ r).1 + (lvl₂ r).1 = N + 1 →
        (w[x].2.2.1 r).1 = true → (w[y].2.2.1 r).2 = true →
        (∀ k : Fin H, lvl₁ r = k.succ → ¬ FixedSide lvl₁ lvl₂ w k x) →
        (∀ k : Fin H, lvl₂ r = k.succ → ¬ FixedSide lvl₁ lvl₂ w k y) →
        (∃ k : Fin H, lvl₁ r = k.succ ∧ win x k = true) ∨
        (∃ k : Fin H, lvl₂ r = k.succ ∧ win y k = true) := by
    intro hint' htop r _ hr1 hr2 hnf1 hnf2
    have hsl := (hcur'_iff d).1 hint'
    have hwin_xy := hmp.2.2.2.2.2.2.1 m hm tStart x y hstep hsl htop
    rcases hwin_xy with hwx | hwy
    · left
      have hpos : 0 < (lvl₁ r).1 := by
        by_contra h0
        have hz : (lvl₁ r).1 = 0 := by omega
        exact inChain_not_extAt hwx.1 ⟨r, Or.inl ⟨hz, hr1⟩⟩
      let k₁ : Fin H := ⟨(lvl₁ r).1 - 1, by have := (lvl₁ r).2; omega⟩
      have hk1_eq : lvl₁ r = k₁.succ := Fin.ext (by simp [k₁]; omega)
      have hu1 : UnionAt lvl₁ lvl₂ w k₁ x := ⟨r, Or.inl ⟨hk1_eq, hr1⟩⟩
      have hkeq : k₁ = k_m := inChain_same_level hwx.1 hch_lt.2 hu1 (hnf1 k₁ hk1_eq)
      refine ⟨k₁, hk1_eq, ?_⟩
      simp only [win, hkeq, decide_true, Bool.true_and, decide_eq_true_eq]
      exact hwx
    · right
      have hpos : 0 < (lvl₂ r).1 := by
        by_contra h0
        have hz : (lvl₂ r).1 = 0 := by omega
        exact inChain_not_extAt hwy.1 ⟨r, Or.inr ⟨hz, hr2⟩⟩
      let k₂ : Fin H := ⟨(lvl₂ r).1 - 1, by have := (lvl₂ r).2; omega⟩
      have hk2_eq : lvl₂ r = k₂.succ := Fin.ext (by simp [k₂]; omega)
      have hu2 : UnionAt lvl₁ lvl₂ w k₂ y := ⟨r, Or.inr ⟨hk2_eq, hr2⟩⟩
      have hkeq : k₂ = k_m := inChain_same_level hwy.1 hch_lt.2 hu2 (hnf2 k₂ hk2_eq)
      refine ⟨k₂, hk2_eq, ?_⟩
      simp only [win, hkeq, decide_true, Bool.true_and, decide_eq_true_eq]
      exact hwy
  have hiff := inRectDom_refineWord_iff hlvl fixed win marks (fun z k => by simp [fixed]) x y
    hsub_int htop_cov
  dsimp only at hiff
  rw [Finset.mem_filter, mem_rectDomSet, hiff, hcur'_iff d]

/-- Build a polyregular evaluator for the entire active band `m` (`[bMin m, bMax m]`). -/
theorem polyregular_band {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C N : ℕ}
    (I : TwoDimFOInterp Γ Ω) [Fintype (wordCon Γ (I.qRank + 2)).Quotient]
    (colIso : FullCol (wordCon Γ (I.qRank + 2)).Quotient ≃o Fin H)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (loStrict hiStrict hasLo hasHi : Bool)
    (hlvl : ∀ r : Fin R, (lvl₁ r).1 + (lvl₂ r).1 ≤ N + 1)
    (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (hm : m.1 < plan.numBands.1)
    (ih : ∀ (loS hiS hL hH : Bool),
      ∃ f : List (RectAlpha Γ H (R + R)) → List Ω,
        IsPolyregular f ∧
        ∀ w', ValidRectWord I colIso (C + 256 * (6 * R * C + 4) + bandGap)
          (refineLvl₁ N lvl₁ lvl₂) (refineLvl₂ N lvl₁ lvl₂) hL hH w' →
          f w' = evalRects I loS hiS hL hH w') :
    let _ := Fintype.ofFinite Γ
    ∃ f : List (RectAlpha Γ H R) → List Ω,
      IsPolyregular f ∧
      ∀ (w : List (RectAlpha Γ H R))
        (hvalid : ValidRectWord I colIso C lvl₁ lvl₂ hasLo hasHi w)
        (_hmp : MatchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan w),
        let _ := domElemLinearOrder I hvalid.1
        let u := w.map Prod.fst
        let castP : Fin w.length → Fin u.length := fun i => i.cast (List.length_map Prod.fst).symm
        let _ := domElemFintype I u
        f w = evalDomSet I hvalid.1 (by
          classical
          exact (rectDomSet I loStrict hiStrict hasLo hasHi w).filter fun d =>
            (∃ w₁ w₂ : Fin w.length,
              BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w w₁ w₂ ∧
              I.relLe u (castP w₁, castP w₂) d.val) ∧
            (∃ w₁ w₂ : Fin w.length,
              BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w w₁ w₂ ∧
              I.relLe u d.val (castP w₁, castP w₂))) := by
  classical
  let _ := Fintype.ofFinite Γ
  intro _
  obtain ⟨gYes, hgYes, hgYes_eq⟩ := polyregular_band_slice I colIso lvl₁ lvl₂ loStrict hiStrict
    hasLo hasHi hlvl plan m hm ih true
    (wfIsMaxPrefLt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
  obtain ⟨gNo, hgNo, hgNo_eq⟩ := polyregular_band_slice I colIso lvl₁ lvl₂ loStrict hiStrict
    hasLo hasHi hlvl plan m hm ih false
    (wfCall2 (wfIsMinBand I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) (wfVar 1) (wfVar 2))
  let LPref : Language (Marked (RectAlpha Γ H R)) :=
    markLang1 (HasPrefLtAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
  have hLPref : LPref.IsRegular :=
    isRegular_markLang1_of_formula1 (wfHasPrefLt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
      _ (wfSat_wfHasPrefLt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
  let gBody : List (Marked (RectAlpha Γ H R)) → List Ω := fun u =>
    if u ∈ LPref then gYes u else gNo u
  have hgBody : IsPolyregular gBody := IsPolyregular.piecewise_regular hLPref hgYes hgNo
  let LStep : Language (Marked (RectAlpha Γ H R)) :=
    markLang1 (IsStepStartAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
  have hLStep : LStep.IsRegular :=
    isRegular_markLang1_of_formula1 (wfIsStepStart I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
      _ (wfSat_wfIsStepStart I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
  let F : List (RectAlpha Γ H R) → List Ω := fun w =>
    if plan.bandDesc m then
      (List.finRange w.length).reverse.flatMap fun j =>
        if markAt w j ∈ LStep then gBody (markAt w j) else []
    else
      (List.finRange w.length).flatMap fun j =>
        if markAt w j ∈ LStep then gBody (markAt w j) else []
  have hF : IsPolyregular F := by
    cases hd : plan.bandDesc m
    · simpa [F, hd] using IsPolyregular.for_lr_filter hLStep hgBody
    · simpa [F, hd] using IsPolyregular.for_rl_filter hLStep hgBody
  refine ⟨F, hF, ?_⟩
  intro w hvalid hmp _ u castP _
  let _ := domElemLinearOrder I hvalid.1
  let _ := domElemDecEq I u
  let uncastP : Fin u.length → Fin w.length := fun i => i.cast (List.length_map Prod.fst)
  let idxOf : Fin w.length → Fin w.length := fun t => if plan.bandDesc m then t.rev else t
  have hbody_step : ∀ tStart : Fin w.length,
      IsStepStartAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart →
      gBody (markAt w tStart) = evalDomSet I hvalid.1
        ((rectDomSet I loStrict hiStrict hasLo hasHi w).filter fun d =>
          InSliceAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart
            (uncastP d.val.1) (uncastP d.val.2)) := by
    intro tStart hstep
    have hpreLe_ne :
        ∃ x y, BandPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y := by
      rcases hstep with ⟨xs, ys, hbb, _⟩
      exact ⟨xs, ys, tStart, by cases plan.bandDesc m <;> simp, hbb⟩
    obtain ⟨h₁, h₂, hh_dom, hh_in, hh_max, hh_uniq⟩ :=
      existsUnique_max_domPair I hvalid.1 (List.length_map Prod.fst).symm
        (BandPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart)
        (fun x y ⟨_, _, hbb⟩ => hbb.2.2.1) hpreLe_ne
    have hmax_iff : ∀ d : DomElem I u,
        (∀ a b, IsMaxPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart a b →
          I.relLe u d.val (castP a, castP b)) ↔
        ∃ y₁ y₂ : Fin w.length,
          BandPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart y₁ y₂ ∧
          I.relLe u d.val (castP y₁, castP y₂) := by
      intro d
      constructor
      · intro h
        exact ⟨h₁, h₂, hh_in, h h₁ h₂ ((hh_uniq h₁ h₂).2 ⟨rfl, rfl⟩)⟩
      · rintro ⟨y₁, y₂, hy_in, hdy⟩ a b hab
        have ⟨ha, hb⟩ := (hh_uniq a b).1 hab
        rw [ha, hb]
        let dy : DomElem I u := ⟨(castP y₁, castP y₂), by
          rcases hy_in with ⟨_, _, hbb⟩; exact hbb.2.2.1⟩
        let dh : DomElem I u := ⟨(castP h₁, castP h₂), hh_dom⟩
        have h1 : d ≤ dy := hdy
        have h2 : dy ≤ dh := hh_max y₁ y₂ hy_in
        exact le_trans h1 h2
    by_cases hpref : HasPrefLtAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart
    · have hmemP : markAt w tStart ∈ LPref := (mem_markLang1_markAt _ w tStart).2 hpref
      simp only [gBody, hmemP, ↓reduceIte]
      obtain ⟨l₁, l₂, hl_dom, hl_in, hl_max, hl_uniq⟩ :=
        existsUnique_max_domPair I hvalid.1 (List.length_map Prod.fst).symm
          (BandPrefLtAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart)
          (fun x y ⟨_, _, hbb⟩ => hbb.2.2.1) hpref
      refine hgYes_eq w hvalid hmp tStart hstep ⟨l₁, l₂, hl_dom, fun x y => ?_, fun d => ?_⟩
      · rw [wfSat_wfIsMaxPrefLt]; exact hl_uniq x y
      · simp only [↓reduceIte, inSliceAt_iff]
        constructor
        · rintro ⟨hlt, hhi⟩
          refine ⟨?_, ?_, (hmax_iff d).1 hhi⟩
          · rcases hl_in with ⟨_, _, hbb⟩
            let dl : DomElem I u := ⟨(castP l₁, castP l₂), hl_dom⟩
            exact ⟨l₁, l₂, ⟨hbb.2.2.1, hbb.2.2.2.1, by
              rcases hbb.2.2.2.2 with ⟨α, hα, hr, _⟩; exact ⟨α, hα, hr⟩⟩,
              le_of_lt (show dl < d from hlt)⟩
          · intro y₁ y₂ hy_in
            let dy : DomElem I u := ⟨(castP y₁, castP y₂), by
              rcases hy_in with ⟨_, _, hbb⟩; exact hbb.2.2.1⟩
            let dl : DomElem I u := ⟨(castP l₁, castP l₂), hl_dom⟩
            exact lt_of_le_of_lt (show dy ≤ dl from hl_max y₁ y₂ hy_in) (show dl < d from hlt)
        · rintro ⟨_, hgt, hhi⟩
          exact ⟨hgt l₁ l₂ hl_in, (hmax_iff d).2 hhi⟩
    · have hmemP : markAt w tStart ∉ LPref := fun h =>
        hpref ((mem_markLang1_markAt _ w tStart).1 h)
      simp only [gBody, hmemP, ↓reduceIte]
      obtain ⟨l₁, l₂, hl_dom, hl_in, hl_min, hl_uniq⟩ :=
        existsUnique_min_domPair I hvalid.1 (List.length_map Prod.fst).symm
          (BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w)
          (fun x y hbr => hbr.1) (hmp.2.2.2.2.1 m hm)
      refine hgNo_eq w hvalid hmp tStart hstep ⟨l₁, l₂, hl_dom, fun x y => ?_, fun d => ?_⟩
      · rw [wfSat_iff_wfEval, wfEval_wfCall2, wfTermEval_wfVar, wfTermEval_wfVar,
          Matrix.cons_val_one, Matrix.cons_val_two, wfSat_wfIsMinBand]
        exact hl_uniq x y
      · simp only [Bool.false_eq_true, ↓reduceIte, inSliceAt_iff]
        constructor
        · rintro ⟨hle, hhi⟩
          exact ⟨⟨l₁, l₂, hl_in, hle⟩, fun y₁ y₂ hy => absurd ⟨y₁, y₂, hy⟩ hpref,
            (hmax_iff d).1 hhi⟩
        · rintro ⟨⟨w₁, w₂, hbr, hw_le⟩, _, hhi⟩
          let dl : DomElem I u := ⟨(castP l₁, castP l₂), hl_dom⟩
          let dw : DomElem I u := ⟨(castP w₁, castP w₂), hbr.1⟩
          exact ⟨le_trans (show dl ≤ dw from hl_min w₁ w₂ hbr) (show dw ≤ d from hw_le),
            (hmax_iff d).2 hhi⟩
  let Ss : List (Finset (DomElem I u)) := (List.finRange w.length).map fun t =>
    if IsStepStartAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w (idxOf t) then
      (rectDomSet I loStrict hiStrict hasLo hasHi w).filter fun d =>
        InSliceAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w (idxOf t)
          (uncastP d.val.1) (uncastP d.val.2)
    else ∅
  have hF_flat : F w = Ss.flatMap (evalDomSet I hvalid.1) := by
    have hF_rw : F w = ((List.finRange w.length).map idxOf).flatMap fun j =>
        if markAt w j ∈ LStep then gBody (markAt w j) else [] := by
      cases hd : plan.bandDesc m <;> simp only [F, hd, Bool.false_eq_true, ↓reduceIte]
      · simp [idxOf, hd]
      · simp [idxOf, hd, list_finRange_reverse]
    rw [hF_rw, List.flatMap_map, List.flatMap_map]
    refine List.flatMap_congr fun t _ => ?_
    by_cases hs : IsStepStartAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w (idxOf t)
    · have hmemS : markAt w (idxOf t) ∈ LStep := (mem_markLang1_markAt _ w (idxOf t)).2 hs
      simp only [hmemS, hs, ↓reduceIte]
      exact hbody_step (idxOf t) hs
    · have hmemS : markAt w (idxOf t) ∉ LStep := fun h =>
        hs ((mem_markLang1_markAt _ w (idxOf t)).1 h)
      simp only [hmemS, hs, ↓reduceIte, evalDomSet_empty]
  have hpart := matchesPlan_slice_partition hvalid.1 hmp hm
  have hlt_Ss : ∀ (i j : ℕ) (hi : i < Ss.length) (hj : j < Ss.length), i < j →
      ∀ a ∈ Ss[i], ∀ b ∈ Ss[j], a < b := by
    intro i j hi hj hij a ha b hb
    have hiw : i < w.length := by simpa [Ss] using hi
    have hjw : j < w.length := by simpa [Ss] using hj
    let t₁ : Fin w.length := ⟨i, hiw⟩
    let t₂ : Fin w.length := ⟨j, hjw⟩
    simp only [Ss, List.getElem_map, List.getElem_finRange] at ha hb
    split_ifs at ha with hs1
    · split_ifs at hb with hs2
      · exact hpart.2 t₁ t₂ (Fin.mk_lt_mk.2 hij) a b
          (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      · simp at hb
    · simp at ha
  rw [hF_flat, evalDomSet_biUnion_list I hvalid.1 Ss hlt_Ss]
  congr 1
  ext d
  rw [mem_foldr_union_iff, Finset.mem_filter]
  constructor
  · rintro ⟨idx, hd_idx⟩
    rw [Fin.getElem_fin] at hd_idx
    simp only [Ss, List.getElem_map, List.getElem_finRange] at hd_idx
    split_ifs at hd_idx with hs
    · rcases Finset.mem_filter.1 hd_idx with ⟨hd_rect, hd_sl⟩
      refine ⟨hd_rect, hd_sl.1, ?_⟩
      rcases hd_sl.2.2 with ⟨y₁, y₂, ⟨_, _, hbb⟩, hle⟩
      exact ⟨y₁, y₂, ⟨hbb.2.2.1, hbb.2.2.2.1, by
        rcases hbb.2.2.2.2 with ⟨α, hα, hr, _⟩; exact ⟨α, hα, hr⟩⟩, hle⟩
    · simp at hd_idx
  · rintro ⟨hd_rect, hlo, hhi⟩
    rcases hpart.1 d hlo hhi with ⟨t, ⟨ht_st, ht_sl⟩, _⟩
    refine ⟨⟨t.1, by simp [Ss]⟩, ?_⟩
    rw [Fin.getElem_fin]
    simp only [Ss, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta, idxOf, ht_st,
      ↓reduceIte]
    exact Finset.mem_filter.2 ⟨hd_rect, ht_sl⟩

end Papers.arxiv_2301_09234
