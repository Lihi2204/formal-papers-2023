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


public import Papers.arxiv_2301_09234.FOBandStep
public import Papers.arxiv_2301_09234.PebbleTreeString
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases

/-!
# Two-Dimensional FO Interpretations Are Polyregular and Refutation of Pebble Minimization

This module completes the induction on total Colcombet rectangle level `N`
(`polyregular_evalRects`), proves Theorem `thm:interp-polyreg` (Bojańczyk–Kiefer–Lhote 2019,
`main.tex:884-887`), and combines it with the macro-tree / HD0L separation from `PebbleTreeString`
to establish the full Section 1 / Section 5 refutation of pebble minimization for every `k ≥ 1`.

## Main results

* `Papers.arxiv_2301_09234.polyregular_evalRects`: inductive polyregularity of `evalRects` over
  valid Colcombet-colored rectangle words.
* `Papers.arxiv_2301_09234.twoDimFOInterp_polyregular`: **Theorem `thm:interp-polyreg`**
  (`main.tex:884-887`) — every two-dimensional first-order interpretation computes a polyregular
  function with quadratic growth `|I.eval u| ≤ |u|^2`.
* `Papers.arxiv_2301_09234.iterInterp_polyregular_not_pebble`,
  `Papers.arxiv_2301_09234.pebble_minimization_refutation`: **Theorem `thm:engelfrieteries` +
  Section 5 Corollary** (`main.tex:927-946`) — for every `k ≥ 1`, there exists a polyregular
  function `f_k` with quadratic growth `|f_k(u)| ≤ |u|^2` such that `f_k ∉ Pebble k` and
  `Set.range h ≠ Set.range f_k` for every `h ∈ Pebble k`.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO
open scoped FirstOrder

private theorem snoc2_0 {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc Fin.elim0 a) b 0 = a := by simp [Fin.snoc]

private theorem snoc2_1 {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc Fin.elim0 a) b 1 = b := by simp [Fin.snoc]

private theorem snoc4_0 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 0 = a := by
  simp [Fin.snoc]

private theorem snoc4_1 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 1 = b := by
  simp [Fin.snoc]

private theorem snoc4_2 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 2 = c := by
  simp [Fin.snoc]

private theorem snoc4_3 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 3 = d := by
  simp [Fin.snoc]

private theorem snoc6_0 {α : Type*} (a b c d e f : α) :
    Fin.snoc (α := fun _ => α)
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d) e) f 0 = a := by
  simp [Fin.snoc]

private theorem snoc6_1 {α : Type*} (a b c d e f : α) :
    Fin.snoc (α := fun _ => α)
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d) e) f 1 = b := by
  simp [Fin.snoc]

private theorem snoc6_2 {α : Type*} (a b c d e f : α) :
    Fin.snoc (α := fun _ => α)
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d) e) f 2 = c := by
  simp [Fin.snoc]

private theorem snoc6_3 {α : Type*} (a b c d e f : α) :
    Fin.snoc (α := fun _ => α)
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d) e) f 3 = d := by
  simp [Fin.snoc]

private theorem snoc6_4 {α : Type*} (a b c d e f : α) :
    Fin.snoc (α := fun _ => α)
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d) e) f 4 = e := by
  simp [Fin.snoc]

private theorem snoc6_5 {α : Type*} (a b c d e f : α) :
    Fin.snoc (α := fun _ => α)
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d) e) f 5 = f := by
  simp [Fin.snoc]

/-! ## Inductive step for a fixed `StepPlan` and full induction `polyregular_evalRects` -/

/-- For a fixed `plan : StepPlan`, concatenate `Gap_0 ++ Band_0 ++ ... ++ Band_{b-1} ++ Gap_b`. -/
private theorem polyregular_step_plan {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C N : ℕ}
    (I : TwoDimFOInterp Γ Ω) [Fintype (wordCon Γ (I.qRank + 2)).Quotient]
    (colIso : FullCol (wordCon Γ (I.qRank + 2)).Quotient ≃o Fin H)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (loStrict hiStrict hasLo hasHi : Bool)
    (hlvl : ∀ r : Fin R, (lvl₁ r).1 + (lvl₂ r).1 ≤ N + 1)
    (plan : StepPlan Γ Ω I H R C)
    (ih : ∀ (loS hiS hL hH : Bool),
      ∃ f : List (RectAlpha Γ H (R + R)) → List Ω,
        IsPolyregular f ∧
        ∀ w', ValidRectWord I colIso (C + 256 * (6 * R * C + 4) + bandGap)
          (refineLvl₁ N lvl₁ lvl₂) (refineLvl₂ N lvl₁ lvl₂) hL hH w' →
          f w' = evalRects I loS hiS hL hH w') :
    ∃ f : List (RectAlpha Γ H R) → List Ω,
      IsPolyregular f ∧
      ∀ w : List (RectAlpha Γ H R),
        ValidRectWord I colIso C lvl₁ lvl₂ hasLo hasHi w →
        MatchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan w →
        f w = evalRects I loStrict hiStrict hasLo hasHi w := by
  classical
  let _ := Fintype.ofFinite Γ
  let Bmax := Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))
  by_cases hb : plan.numBands.1 = 0
  · obtain ⟨fG, hfG, hfG_eq⟩ := polyregular_gap I colIso lvl₁ lvl₂ loStrict hiStrict hasLo hasHi
      hlvl ih none none
    refine ⟨fG, hfG, fun w hvalid hmp => ?_⟩
    rw [evalRects_eq_of_valid I loStrict hiStrict hasLo hasHi w hvalid.1]
    have hEq := hfG_eq w hvalid (fun _ h => by cases h) (fun _ h => by cases h)
      (fun d _ htop => by
        rcases hmp.2.2.2.1 _ _ htop with ⟨m, hm, _⟩; omega)
    rw [hEq]
    congr 1; ext d; simp
  · have hb_pos : 0 < plan.numBands.1 := Nat.pos_of_ne_zero hb
    let b := plan.numBands.1
    let mFin : Fin b → Fin Bmax := fun m => ⟨m.1, by have := m.2; have := plan.numBands.2; omega⟩
    let φMin : Fin b → (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
      fun m => wfIsMinBand I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan (mFin m)
    let φMax : Fin b → (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
      fun m => wfIsMaxBand I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan (mFin m)
    obtain ⟨fG0, hfG0, hfG0_eq⟩ := polyregular_gap I colIso lvl₁ lvl₂ loStrict hiStrict hasLo hasHi
      hlvl ih none (some (φMin ⟨0, hb_pos⟩))
    have hBandEx : ∀ m : Fin b,
        ∃ f : List (RectAlpha Γ H R) → List Ω,
          IsPolyregular f ∧
          ∀ (w : List (RectAlpha Γ H R))
            (hvalid : ValidRectWord I colIso C lvl₁ lvl₂ hasLo hasHi w)
            (_hmp : MatchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan w),
            let _ := domElemLinearOrder I hvalid.1
            let u := w.map Prod.fst
            let castP : Fin w.length → Fin u.length :=
              fun i => i.cast (List.length_map Prod.fst).symm
            let _ := domElemFintype I u
            f w = evalDomSet I hvalid.1 (by
              classical
              exact (rectDomSet I loStrict hiStrict hasLo hasHi w).filter fun d =>
                (∃ w₁ w₂ : Fin w.length,
                  BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan (mFin m) w w₁ w₂ ∧
                  I.relLe u (castP w₁, castP w₂) d.val) ∧
                (∃ w₁ w₂ : Fin w.length,
                  BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan (mFin m) w w₁ w₂ ∧
                  I.relLe u d.val (castP w₁, castP w₂))) :=
      fun m => polyregular_band I colIso lvl₁ lvl₂ loStrict hiStrict hasLo hasHi hlvl plan
        (mFin m) m.2 ih
    choose fBand hfBand hfBand_eq using hBandEx
    let hiAfter : Fin b → Option ((wordLanguage (RectAlpha Γ H R)).Formula (Fin 2)) := fun m =>
      if hm1 : m.1 + 1 < b then some (φMin ⟨m.1 + 1, hm1⟩) else none
    have hGapAfterEx : ∀ m : Fin b,
        ∃ f : List (RectAlpha Γ H R) → List Ω,
          IsPolyregular f ∧
          ∀ (w : List (RectAlpha Γ H R))
            (hvalid : ValidRectWord I colIso C lvl₁ lvl₂ hasLo hasHi w),
            let _ := domElemLinearOrder I hvalid.1
            let u := w.map Prod.fst
            let castP : Fin w.length → Fin u.length :=
              fun i => i.cast (List.length_map Prod.fst).symm
            let uncastP : Fin u.length → Fin w.length := fun i => i.cast (List.length_map Prod.fst)
            (∀ φLo, some (φMax m) = some φLo → ∃ (l₁ l₂ : Fin w.length),
              (castP l₁, castP l₂) ∈ I.dom u ∧
              InCurInt I loStrict hiStrict hasLo hasHi w l₁ l₂ ∧
              ∀ x y : Fin w.length, wfSat w φLo ![x, y] ↔ x = l₁ ∧ y = l₂) →
            (∀ φHi, hiAfter m = some φHi → ∃ (h₁ h₂ : Fin w.length),
              (castP h₁, castP h₂) ∈ I.dom u ∧
              InCurInt I loStrict hiStrict hasLo hasHi w h₁ h₂ ∧
              ∀ x y : Fin w.length, wfSat w φHi ![x, y] ↔ x = h₁ ∧ y = h₂) →
            let subPred : DomElem I u → Prop := fun d =>
              (∀ φLo, some (φMax m) = some φLo → ∀ l₁ l₂, wfSat w φLo ![l₁, l₂] →
                I.relLt u (castP l₁, castP l₂) d.val) ∧
              (∀ φHi, hiAfter m = some φHi → ∀ h₁ h₂, wfSat w φHi ![h₁, h₂] →
                I.relLt u d.val (castP h₁, castP h₂))
            (∀ d : DomElem I u, subPred d →
              ¬ TopActiveAt I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w
                (uncastP d.val.1) (uncastP d.val.2)) →
            let _ := domElemFintype I u
            f w = evalDomSet I hvalid.1 (by
              classical
              exact (rectDomSet I loStrict hiStrict hasLo hasHi w).filter subPred) :=
      fun m => polyregular_gap I colIso lvl₁ lvl₂ loStrict hiStrict hasLo hasHi hlvl ih
        (some (φMax m)) (hiAfter m)
    choose fGapAfter hfGapAfter hfGapAfter_eq using hGapAfterEx
    let fStep : List (RectAlpha Γ H R) → List Ω := fun w =>
      fG0 w ++ (List.finRange b).flatMap fun m => fBand m w ++ fGapAfter m w
    have hfStep : IsPolyregular fStep :=
      IsPolyregular.append hfG0
        (IsPolyregular.flatMap_fin fun m => IsPolyregular.append (hfBand m) (hfGapAfter m))
    refine ⟨fStep, hfStep, fun w hvalid hmp => ?_⟩
    let _ := domElemLinearOrder I hvalid.1
    let _ := domElemFintype I (w.map Prod.fst)
    let _ := domElemDecEq I (w.map Prod.fst)
    let u := w.map Prod.fst
    let castP : Fin w.length → Fin u.length := fun i => i.cast (List.length_map Prod.fst).symm
    let uncastP : Fin u.length → Fin w.length := fun i => i.cast (List.length_map Prod.fst)
    have hMinEx : ∀ m : Fin b,
        ∃ (x₀ y₀ : Fin w.length), (castP x₀, castP y₀) ∈ I.dom u ∧
          BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan (mFin m) w x₀ y₀ ∧
          (∀ x y, BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan (mFin m) w x y →
            I.relLe u (castP x₀, castP y₀) (castP x, castP y)) ∧
          (∀ x y, IsMinBandAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan (mFin m) w x y ↔
            x = x₀ ∧ y = y₀) :=
      fun m => existsUnique_min_domPair I hvalid.1 (List.length_map Prod.fst).symm
        (BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan (mFin m) w)
        (fun _ _ h => h.1) (hmp.2.2.2.2.1 (mFin m) m.2)
    have hMaxEx : ∀ m : Fin b,
        ∃ (x₀ y₀ : Fin w.length), (castP x₀, castP y₀) ∈ I.dom u ∧
          BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan (mFin m) w x₀ y₀ ∧
          (∀ x y, BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan (mFin m) w x y →
            I.relLe u (castP x, castP y) (castP x₀, castP y₀)) ∧
          (∀ x y, IsMaxBandAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan (mFin m) w x y ↔
            x = x₀ ∧ y = y₀) :=
      fun m => existsUnique_max_domPair I hvalid.1 (List.length_map Prod.fst).symm
        (BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan (mFin m) w)
        (fun _ _ h => h.1) (hmp.2.2.2.2.1 (mFin m) m.2)
    choose minX minY hminDom hminBR hminLe hminUniq using hMinEx
    choose maxX maxY hmaxDom hmaxBR hmaxLe hmaxUniq using hMaxEx
    let bMin : Fin b → DomElem I u := fun m => ⟨(castP (minX m), castP (minY m)), hminDom m⟩
    let bMax : Fin b → DomElem I u := fun m => ⟨(castP (maxX m), castP (maxY m)), hmaxDom m⟩
    have hbMin_le_bMax : ∀ m : Fin b, bMin m ≤ bMax m := fun m =>
      hminLe m (maxX m) (maxY m) (hmaxBR m)
    have hbMax_lt_bMin : ∀ m₁ m₂ : Fin b, m₁ < m₂ → bMax m₁ < bMin m₂ := fun m₁ m₂ hlt =>
      hmp.2.2.2.2.2.1 (mFin m₁) (mFin m₂) hlt m₂.2 _ _ _ _ (hmaxBR m₁) (hminBR m₂)
    have htop_ge_bMin : ∀ (d : DomElem I u),
        TopActiveAt I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w
          (uncastP d.val.1) (uncastP d.val.2) →
        ∃ m : Fin b, bMin m ≤ d ∧ d ≤ bMax m := by
      intro d htop
      rcases hmp.2.2.2.1 (uncastP d.val.1) (uncastP d.val.2) htop with ⟨m', hm', hbr⟩
      let m : Fin b := ⟨m'.1, hm'⟩
      have hm_eq : mFin m = m' := Fin.ext rfl
      rw [← hm_eq] at hbr
      have h1 : bMin m ≤ d := by
        have h := hminLe m (uncastP d.val.1) (uncastP d.val.2) hbr
        have hc1 : castP (uncastP d.val.1) = d.val.1 := Fin.ext rfl
        have hc2 : castP (uncastP d.val.2) = d.val.2 := Fin.ext rfl
        rw [hc1, hc2] at h; exact h
      have h2 : d ≤ bMax m := by
        have h := hmaxLe m (uncastP d.val.1) (uncastP d.val.2) hbr
        have hc1 : castP (uncastP d.val.1) = d.val.1 := Fin.ext rfl
        have hc2 : castP (uncastP d.val.2) = d.val.2 := Fin.ext rfl
        rw [hc1, hc2] at h; exact h
      exact ⟨m, h1, h2⟩
    let RSet := rectDomSet I loStrict hiStrict hasLo hasHi w
    let G0 : Finset (DomElem I u) := RSet.filter fun d => d < bMin ⟨0, hb_pos⟩
    let BM : Fin b → Finset (DomElem I u) := fun m =>
      RSet.filter fun d => bMin m ≤ d ∧ d ≤ bMax m
    let GA : Fin b → Finset (DomElem I u) := fun m =>
      if hm1 : m.1 + 1 < b then
        RSet.filter fun d => bMax m < d ∧ d < bMin ⟨m.1 + 1, hm1⟩
      else RSet.filter fun d => bMax m < d
    have hfG0_val : fG0 w = evalDomSet I hvalid.1 G0 := by
      have h1 := hfG0_eq w hvalid (fun _ h => by cases h)
        (fun φHi h => by
          cases h
          exact ⟨minX ⟨0, hb_pos⟩, minY ⟨0, hb_pos⟩, hminDom _, (hminBR _).2.1,
            fun x y => (wfSat_wfIsMinBand ..).trans (hminUniq ⟨0, hb_pos⟩ x y)⟩)
        (fun d hsub htop => by
          rcases htop_ge_bMin d htop with ⟨m, hm_le, _⟩
          have hlt : d < bMin ⟨0, hb_pos⟩ := hsub.2 (φMin ⟨0, hb_pos⟩) rfl _ _
            ((wfSat_wfIsMinBand ..).2 ((hminUniq ⟨0, hb_pos⟩ _ _).2 ⟨rfl, rfl⟩))
          have h0le : bMin ⟨0, hb_pos⟩ ≤ bMin m := by
            by_cases hm0 : m = ⟨0, hb_pos⟩
            · rw [hm0]
            · have h0lt : (⟨0, hb_pos⟩ : Fin b) < m := Fin.lt_def.2 (by
                change 0 < m.1; have : m.1 ≠ 0 := fun h => hm0 (Fin.ext h); omega)
              exact le_trans (hbMin_le_bMax _) (le_of_lt (hbMax_lt_bMin _ m h0lt))
          exact not_lt_of_ge (le_trans h0le hm_le) hlt)
      rw [h1]; congr 1; ext d
      simp only [G0, RSet, Finset.mem_filter, reduceCtorEq, false_implies, implies_true, true_and,
        Option.some.injEq, forall_eq']
      refine and_congr_right fun _ => ⟨fun h => h _ _ ((wfSat_wfIsMinBand ..).2
        ((hminUniq ⟨0, hb_pos⟩ _ _).2 ⟨rfl, rfl⟩)), fun h h₁ h₂ hsat => ?_⟩
      rcases (hminUniq ⟨0, hb_pos⟩ h₁ h₂).1 ((wfSat_wfIsMinBand ..).1 hsat) with ⟨rfl, rfl⟩
      exact h
    have hfBand_val : ∀ m : Fin b, fBand m w = evalDomSet I hvalid.1 (BM m) := by
      intro m
      rw [hfBand_eq m w hvalid hmp]; congr 1; ext d
      simp only [BM, RSet, Finset.mem_filter]
      refine and_congr_right fun _ => and_congr ?_ ?_
      · constructor
        · rintro ⟨w₁, w₂, hbr, hle⟩
          let dw : DomElem I u := ⟨(castP w₁, castP w₂), hbr.1⟩
          exact le_trans (show bMin m ≤ dw from hminLe m w₁ w₂ hbr) (show dw ≤ d from hle)
        · intro hle; exact ⟨minX m, minY m, hminBR m, hle⟩
      · constructor
        · rintro ⟨w₁, w₂, hbr, hle⟩
          let dw : DomElem I u := ⟨(castP w₁, castP w₂), hbr.1⟩
          exact le_trans (show d ≤ dw from hle) (show dw ≤ bMax m from hmaxLe m w₁ w₂ hbr)
        · intro hle; exact ⟨maxX m, maxY m, hmaxBR m, hle⟩
    have hfGA_val : ∀ m : Fin b, fGapAfter m w = evalDomSet I hvalid.1 (GA m) := by
      intro m
      have h1 := hfGapAfter_eq m w hvalid
        (fun φLo h => by
          cases h
          exact ⟨maxX m, maxY m, hmaxDom m, (hmaxBR m).2.1,
            fun x y => (wfSat_wfIsMaxBand ..).trans (hmaxUniq m x y)⟩)
        (fun φHi h => by
          by_cases hm1 : m.1 + 1 < b
          · simp only [hiAfter, hm1, ↓reduceDIte, Option.some.injEq] at h; subst h
            exact ⟨minX ⟨m.1 + 1, hm1⟩, minY ⟨m.1 + 1, hm1⟩, hminDom _, (hminBR _).2.1,
              fun x y => (wfSat_wfIsMinBand ..).trans (hminUniq ⟨m.1 + 1, hm1⟩ x y)⟩
          · simp [hiAfter, hm1] at h)
        (fun d hsub htop => by
          rcases htop_ge_bMin d htop with ⟨k, hk_lo, hk_hi⟩
          have hgt : bMax m < d := hsub.1 (φMax m) rfl _ _
            ((wfSat_wfIsMaxBand ..).2 ((hmaxUniq m _ _).2 ⟨rfl, rfl⟩))
          by_cases hkm : k ≤ m
          · have hle : bMax k ≤ bMax m := by
              rcases eq_or_lt_of_le hkm with rfl | hlt
              · exact le_refl _
              · exact le_trans (le_of_lt (hbMax_lt_bMin k m hlt)) (hbMin_le_bMax m)
            exact not_lt_of_ge (le_trans hk_hi hle) hgt
          · have hm1 : m.1 + 1 < b := by have := k.2; have : m.1 < k.1 := lt_of_not_ge hkm; omega
            have hlt : d < bMin ⟨m.1 + 1, hm1⟩ := hsub.2 (φMin ⟨m.1 + 1, hm1⟩)
              (by simp [hiAfter, hm1]) _ _
              ((wfSat_wfIsMinBand ..).2 ((hminUniq ⟨m.1 + 1, hm1⟩ _ _).2 ⟨rfl, rfl⟩))
            have hle : bMin ⟨m.1 + 1, hm1⟩ ≤ bMin k := by
              have hle' : (⟨m.1 + 1, hm1⟩ : Fin b) ≤ k :=
                Fin.le_def.2 (by change m.1 + 1 ≤ k.1; have : m.1 < k.1 := lt_of_not_ge hkm; omega)
              rcases eq_or_lt_of_le hle' with heq | hlt'
              · rw [heq]
              · exact le_trans (hbMin_le_bMax _) (le_of_lt (hbMax_lt_bMin _ k hlt'))
            exact not_lt_of_ge (le_trans hle hk_lo) hlt)
      rw [h1]; congr 1; ext d
      by_cases hm1 : m.1 + 1 < b
      · simp only [GA, hm1, ↓reduceDIte, RSet, Finset.mem_filter, hiAfter, Option.some.injEq,
          forall_eq']
        refine and_congr_right fun _ => and_congr ?_ ?_
        · exact ⟨fun h => h _ _ ((wfSat_wfIsMaxBand ..).2 ((hmaxUniq m _ _).2 ⟨rfl, rfl⟩)),
            fun h a₁ a₂ hsat => by
              rcases (hmaxUniq m a₁ a₂).1 ((wfSat_wfIsMaxBand ..).1 hsat) with ⟨rfl, rfl⟩
              exact h⟩
        · exact ⟨fun h => h _ _ ((wfSat_wfIsMinBand ..).2
              ((hminUniq ⟨m.1 + 1, hm1⟩ _ _).2 ⟨rfl, rfl⟩)),
            fun h a₁ a₂ hsat => by
              rcases (hminUniq ⟨m.1 + 1, hm1⟩ a₁ a₂).1 ((wfSat_wfIsMinBand ..).1 hsat) with
                ⟨rfl, rfl⟩
              exact h⟩
      · simp only [GA, hm1, ↓reduceDIte, RSet, Finset.mem_filter, hiAfter, Option.some.injEq,
          forall_eq', reduceCtorEq, false_implies, implies_true, and_true]
        refine and_congr_right fun _ =>
          ⟨fun h => h _ _ ((wfSat_wfIsMaxBand ..).2 ((hmaxUniq m _ _).2 ⟨rfl, rfl⟩)),
            fun h a₁ a₂ hsat => by
              rcases (hmaxUniq m a₁ a₂).1 ((wfSat_wfIsMaxBand ..).1 hsat) with ⟨rfl, rfl⟩
              exact h⟩
    let pieces : List (Finset (DomElem I u)) :=
      G0 :: ((List.finRange b).flatMap fun m => [BM m, GA m])
    have hfStep_eq : fStep w = pieces.flatMap (evalDomSet I hvalid.1) := by
      simp only [fStep, pieces, List.flatMap_cons, hfG0_val, List.flatMap_assoc, List.flatMap_nil,
        List.append_nil]
      congr 1
      refine List.flatMap_congr fun m _ => ?_
      simp [hfBand_val m, hfGA_val m]
    have hlen_pair : ∀ (n : ℕ) (f₁ f₂ : Fin n → Finset (DomElem I u)),
        ((List.finRange n).flatMap fun i => [f₁ i, f₂ i]).length = 2 * n := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ihn =>
        intro f₁ f₂
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.length_append]
        have := ihn (f₁ ∘ Fin.succ) (f₂ ∘ Fin.succ)
        simp only [Function.comp_def, List.length_cons, List.length_nil] at this ⊢
        omega
    have hpieces_len : pieces.length = 2 * b + 1 := by
      simp only [pieces, List.length_cons, hlen_pair b BM GA]
    have hpieces_get : ∀ (k : ℕ) (hk : k < pieces.length),
        (k = 0 ∧ pieces[k] = G0) ∨
        (∃ (m : Fin b), k = 2 * m.1 + 1 ∧ pieces[k] = BM m) ∨
        (∃ (m : Fin b), k = 2 * m.1 + 2 ∧ pieces[k] = GA m) := by
      intro k hk
      cases k with
      | zero => exact Or.inl ⟨rfl, rfl⟩
      | succ k' =>
        have hk' : k' < 2 * b := by omega
        have hk'_fl : k' < ((List.finRange b).flatMap fun j => [BM j, GA j]).length := by
          rw [hlen_pair]; exact hk'
        have hm_lt : k' / 2 < b := by omega
        let m : Fin b := ⟨k' / 2, hm_lt⟩
        have hfl : ((List.finRange b).flatMap fun j => [BM j, GA j])[k']'hk'_fl =
            if k' % 2 = 0 then BM m else GA m := by
          have hpair : ∀ (n : ℕ) (f₁ f₂ : Fin n → Finset (DomElem I u)) (j : ℕ)
              (hj : j < ((List.finRange n).flatMap fun i => [f₁ i, f₂ i]).length),
              ((List.finRange n).flatMap fun i => [f₁ i, f₂ i])[j] =
                if j % 2 = 0 then f₁ ⟨j / 2, by rw [hlen_pair] at hj; omega⟩
                else f₂ ⟨j / 2, by rw [hlen_pair] at hj; omega⟩ := by
            intro n
            induction n with
            | zero => intro _ _ j hj; simp at hj
            | succ n ihn =>
              intro f₁ f₂ j hj
              simp only [List.finRange_succ, List.flatMap_cons]
              cases j with
              | zero => simp
              | succ j =>
                cases j with
                | zero => simp
                | succ j =>
                  simp only [List.cons_append, List.nil_append, List.getElem_cons_succ,
                    List.flatMap_map]
                  have hj' : j < ((List.finRange n).flatMap fun i =>
                      [f₁ i.succ, f₂ i.succ]).length := by
                    rw [hlen_pair] at hj ⊢; omega
                  rw [ihn (fun i => f₁ i.succ) (fun i => f₂ i.succ) j hj']
                  have hmod : (j + 2) % 2 = j % 2 := by omega
                  have hdiv : (j + 2) / 2 = j / 2 + 1 := by omega
                  simp only [hmod]
                  split_ifs <;> congr 1 <;> exact Fin.ext (by simp [hdiv])
          exact hpair b BM GA k' hk'_fl
        have hget_succ : pieces[k' + 1] =
            ((List.finRange b).flatMap fun j => [BM j, GA j])[k']'hk'_fl := rfl
        rw [hget_succ, hfl]
        by_cases hpar : k' % 2 = 0
        · right; left; exact ⟨m, by simp [m]; omega, by simp [hpar]⟩
        · right; right; exact ⟨m, by simp [m]; omega, by simp [hpar]⟩
    have hlt_pieces : ∀ (i j : ℕ) (hi : i < pieces.length) (hj : j < pieces.length), i < j →
        ∀ a ∈ pieces[i], ∀ c ∈ pieces[j], a < c := by
      intro i j hi hj hij a ha c hc
      have hmin_mono : ∀ m₁ m₂ : Fin b, m₁ ≤ m₂ → bMin m₁ ≤ bMin m₂ := fun m₁ m₂ hle => by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_refl _
        · exact le_trans (hbMin_le_bMax m₁) (le_of_lt (hbMax_lt_bMin m₁ m₂ hlt))
      rcases hpieces_get i hi with ⟨rfl, hpi⟩ | ⟨m₁, rfl, hpi⟩ | ⟨m₁, rfl, hpi⟩ <;>
        rcases hpieces_get j hj with ⟨rfl, hpj⟩ | ⟨m₂, rfl, hpj⟩ | ⟨m₂, rfl, hpj⟩
      · omega
      · rw [hpi] at ha; rw [hpj] at hc
        have h1 : a < bMin ⟨0, hb_pos⟩ := (Finset.mem_filter.1 ha).2
        have h2 : bMin m₂ ≤ c := (Finset.mem_filter.1 hc).2.1
        exact lt_of_lt_of_le h1
          (le_trans (hmin_mono ⟨0, hb_pos⟩ m₂ (Fin.le_def.2 (Nat.zero_le _))) h2)
      · rw [hpi] at ha; rw [hpj] at hc
        have h1 : a < bMin ⟨0, hb_pos⟩ := (Finset.mem_filter.1 ha).2
        have h2 : bMax m₂ < c := by
          dsimp only [GA] at hc; split_ifs at hc
          · exact (Finset.mem_filter.1 hc).2.1
          · exact (Finset.mem_filter.1 hc).2
        exact lt_trans (lt_of_lt_of_le h1 (le_trans (hmin_mono ⟨0, hb_pos⟩ m₂
          (Fin.le_def.2 (Nat.zero_le _))) (hbMin_le_bMax m₂))) h2
      · omega
      · rw [hpi] at ha; rw [hpj] at hc
        have hlt : m₁ < m₂ := Fin.lt_def.2 (by omega)
        exact lt_of_le_of_lt (Finset.mem_filter.1 ha).2.2
          (lt_of_lt_of_le (hbMax_lt_bMin m₁ m₂ hlt) (Finset.mem_filter.1 hc).2.1)
      · rw [hpi] at ha; rw [hpj] at hc
        have hle : m₁ ≤ m₂ := Fin.le_def.2 (by omega)
        have h2 : bMax m₂ < c := by
          dsimp only [GA] at hc; split_ifs at hc
          · exact (Finset.mem_filter.1 hc).2.1
          · exact (Finset.mem_filter.1 hc).2
        have hmax_le : bMax m₁ ≤ bMax m₂ := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_refl _
          · exact le_trans (le_of_lt (hbMax_lt_bMin m₁ m₂ hlt)) (hbMin_le_bMax m₂)
        exact lt_of_le_of_lt (le_trans (Finset.mem_filter.1 ha).2.2 hmax_le) h2
      · omega
      · rw [hpi] at ha; rw [hpj] at hc
        have hm1 : m₁.1 + 1 < b := by have := m₂.2; omega
        have h1 : a < bMin ⟨m₁.1 + 1, hm1⟩ := by
          simp only [GA, hm1, ↓reduceDIte, Finset.mem_filter] at ha; exact ha.2.2
        have hle : (⟨m₁.1 + 1, hm1⟩ : Fin b) ≤ m₂ := Fin.le_def.2 (by change m₁.1 + 1 ≤ m₂.1; omega)
        exact lt_of_lt_of_le h1 (le_trans (hmin_mono _ m₂ hle) (Finset.mem_filter.1 hc).2.1)
      · rw [hpi] at ha; rw [hpj] at hc
        have hm1 : m₁.1 + 1 < b := by have := m₂.2; omega
        have h1 : a < bMin ⟨m₁.1 + 1, hm1⟩ := by
          simp only [GA, hm1, ↓reduceDIte, Finset.mem_filter] at ha; exact ha.2.2
        have hle : (⟨m₁.1 + 1, hm1⟩ : Fin b) ≤ m₂ := Fin.le_def.2 (by change m₁.1 + 1 ≤ m₂.1; omega)
        have h2 : bMax m₂ < c := by
          dsimp only [GA] at hc; split_ifs at hc
          · exact (Finset.mem_filter.1 hc).2.1
          · exact (Finset.mem_filter.1 hc).2
        exact lt_trans (lt_of_lt_of_le h1 (le_trans (hmin_mono _ m₂ hle) (hbMin_le_bMax m₂))) h2
    rw [evalRects_eq_of_valid I loStrict hiStrict hasLo hasHi w hvalid.1, hfStep_eq,
      evalDomSet_biUnion_list I hvalid.1 pieces hlt_pieces]
    congr 1
    ext d
    rw [mem_foldr_union_iff]
    constructor
    · rintro ⟨idx, hd_idx⟩
      rw [Fin.getElem_fin] at hd_idx
      rcases hpieces_get idx.1 idx.2 with ⟨_, hpi⟩ | ⟨m, _, hpi⟩ | ⟨m, _, hpi⟩
      · rw [hpi] at hd_idx; exact (Finset.mem_filter.1 hd_idx).1
      · rw [hpi] at hd_idx; exact (Finset.mem_filter.1 hd_idx).1
      · rw [hpi] at hd_idx; dsimp only [GA] at hd_idx
        split_ifs at hd_idx <;> exact (Finset.mem_filter.1 hd_idx).1
    · intro hdR
      by_cases h0 : d < bMin ⟨0, hb_pos⟩
      · refine ⟨⟨0, by omega⟩, ?_⟩
        exact Finset.mem_filter.2 ⟨hdR, h0⟩
      · let S : Finset (Fin b) := Finset.univ.filter fun m => bMin m ≤ d
        have hSne : S.Nonempty :=
          ⟨⟨0, hb_pos⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_not_gt h0⟩⟩
        let m := S.max' hSne
        have hm_le : bMin m ≤ d := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
        by_cases hdmax : d ≤ bMax m
        · refine ⟨⟨2 * m.1 + 1, by omega⟩, ?_⟩
          rcases hpieces_get (2 * m.1 + 1) (by omega) with ⟨h0', _⟩ | ⟨m', heq, hpi⟩ | ⟨m', heq, _⟩
          · omega
          · have hmeq : m' = m := Fin.ext (by omega)
            rw [Fin.getElem_fin, hpi, hmeq]; exact Finset.mem_filter.2 ⟨hdR, hm_le, hdmax⟩
          · omega
        · refine ⟨⟨2 * m.1 + 2, by omega⟩, ?_⟩
          rcases hpieces_get (2 * m.1 + 2) (by omega) with ⟨h0', _⟩ | ⟨m', heq, _⟩ | ⟨m', heq, hpi⟩
          · omega
          · omega
          · have hmeq : m' = m := Fin.ext (by omega)
            rw [Fin.getElem_fin, hpi, hmeq]
            by_cases hm1 : m.1 + 1 < b
            · simp only [GA, hm1, ↓reduceDIte, Finset.mem_filter]
              refine ⟨hdR, lt_of_not_ge hdmax, ?_⟩
              by_contra hnot
              have hmem : (⟨m.1 + 1, hm1⟩ : Fin b) ∈ S :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_not_gt hnot⟩
              have hle := Finset.le_max' S ⟨m.1 + 1, hm1⟩ hmem
              have : m.1 + 1 ≤ m.1 := hle; omega
            · simp only [GA, hm1, ↓reduceDIte, Finset.mem_filter]
              exact ⟨hdR, lt_of_not_ge hdmax⟩

/-- **Inductive Polyregularity of `evalRects`**: for every total Colcombet level bound `N`, number
of rectangles `R`, block-count bound `C`, level assignment `lvl₁, lvl₂` with `lvl₁ r + lvl₂ r ≤ N`,
and endpoint flags, there is a polyregular function agreeing with `evalRects` on all
`ValidRectWord`s. -/
theorem polyregular_evalRects {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H : ℕ}
    (I : TwoDimFOInterp Γ Ω) [Fintype (wordCon Γ (I.qRank + 2)).Quotient]
    (colIso : FullCol (wordCon Γ (I.qRank + 2)).Quotient ≃o Fin H) :
    ∀ (N R C : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (loStrict hiStrict hasLo hasHi : Bool),
      (∀ r : Fin R, (lvl₁ r).1 + (lvl₂ r).1 ≤ N) →
      ∃ f : List (RectAlpha Γ H R) → List Ω,
        IsPolyregular f ∧
        ∀ w : List (RectAlpha Γ H R),
          ValidRectWord I colIso C lvl₁ lvl₂ hasLo hasHi w →
          f w = evalRects I loStrict hiStrict hasLo hasHi w := by
  intro N
  induction N with
  | zero =>
    intro R C lvl₁ lvl₂ loStrict hiStrict hasLo hasHi hlvl
    let _ := Fintype.ofFinite Γ
    let OutIdx := Σ k : Fin (R * C * C + 1), Fin k.1 → Ω
    let L : OutIdx → Language (RectAlpha Γ H R) := fun p =>
      { w | wfSat w (wfExactOutput I loStrict hiStrict hasLo hasHi p.2) Empty.elim }
    let fBr : OutIdx → List (RectAlpha Γ H R) → List Ω := fun p w =>
      if w = [] then [] else List.ofFn p.2
    obtain ⟨F, hF, hF_eq⟩ := piecewise_fintype L fBr
      (fun p => isRegular_exactOutput I loStrict hiStrict hasLo hasHi p.2)
      (fun p => IsPolyregular.const_of_ne_nil (List.ofFn p.2))
    refine ⟨F, hF, fun w hvalid => ?_⟩
    have hzero : ∀ r : Fin R, (lvl₁ r).1 = 0 ∧ (lvl₂ r).1 = 0 := fun r => by
      have := hlvl r; omega
    have hlen : (evalRects I loStrict hiStrict hasLo hasHi w).length ≤ R * C * C :=
      evalRects_length_le_of_zero I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w hzero hvalid.2.2.2.1
    let k0 : Fin (R * C * C + 1) := ⟨(evalRects I loStrict hiStrict hasLo hasHi w).length, by omega⟩
    let v0 : Fin k0.1 → Ω := fun i => (evalRects I loStrict hiStrict hasLo hasHi w)[i]
    have hv0 : List.ofFn v0 = evalRects I loStrict hiStrict hasLo hasHi w := by
      refine List.ext_getElem (by simp [k0]) fun i hi1 hi2 => by simp [v0]
    refine hF_eq w (evalRects I loStrict hiStrict hasLo hasHi w)
      ⟨⟨k0, v0⟩, (wfSat_wfExactOutput_iff I loStrict hiStrict hasLo hasHi v0 w hvalid.1).2 hv0.symm⟩
      fun p hp => ?_
    have heq := (wfSat_wfExactOutput_iff I loStrict hiStrict hasLo hasHi p.2 w hvalid.1).1 hp
    dsimp only [fBr]
    by_cases hw : w = []
    · subst hw
      have hnil : evalRects I loStrict hiStrict hasLo hasHi ([] : List (RectAlpha Γ H R)) = [] := by
        rw [evalRects_eq_of_valid I loStrict hiStrict hasLo hasHi ([] : List (RectAlpha Γ H R))
          hvalid.1]
        have hem : rectDomSet I loStrict hiStrict hasLo hasHi ([] : List (RectAlpha Γ H R)) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.2 fun d _ => Fin.elim0 d.val.1
        rw [hem, evalDomSet_empty]
      simp [hnil]
    · simp [hw, heq]
  | succ N ih =>
    intro R C lvl₁ lvl₂ loStrict hiStrict hasLo hasHi hlvl
    let _ := Fintype.ofFinite (StepPlan Γ Ω I H R C)
    have hStepEx : ∀ plan : StepPlan Γ Ω I H R C,
        ∃ f : List (RectAlpha Γ H R) → List Ω,
          IsPolyregular f ∧
          ∀ w : List (RectAlpha Γ H R),
            ValidRectWord I colIso C lvl₁ lvl₂ hasLo hasHi w →
            MatchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan w →
            f w = evalRects I loStrict hiStrict hasLo hasHi w :=
      fun plan => polyregular_step_plan I colIso lvl₁ lvl₂ loStrict hiStrict hasLo hasHi hlvl plan
        (fun loS hiS hL hH => ih (R + R) (C + 256 * (6 * R * C + 4) + bandGap)
          (refineLvl₁ N lvl₁ lvl₂) (refineLvl₂ N lvl₁ lvl₂) loS hiS hL hH
          (refineLvl_sum_le N lvl₁ lvl₂ hlvl))
    choose fPlan hfPlan hfPlan_eq using hStepEx
    obtain ⟨F, hF, hF_eq⟩ := piecewise_fintype
      (fun plan => { w | MatchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan w })
      fPlan
      (fun plan => isRegular_matchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan)
      hfPlan
    refine ⟨F, hF, fun w hvalid => ?_⟩
    exact hF_eq w (evalRects I loStrict hiStrict hasLo hasHi w)
      (exists_matchesPlan I colIso N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w hvalid)
      (fun plan hmp => hfPlan_eq plan w hvalid hmp)

/-! ## Regularity of valid input domain, `thm:interp-polyreg`, and refutation theorems -/

/-- The language of inputs `u : List Γ` for which `O^I_u` represents a valid output word is
first-order definable, hence regular. -/
private theorem isRegular_exists_represents {Γ Ω : Type*} [Finite Ω]
    (I : TwoDimFOInterp Γ Ω) :
    Language.IsRegular { u : List Γ | ∃ v, I.Represents u v } := by
  classical
  let _ := Fintype.ofFinite Ω
  let let2 {n : ℕ} (c : Ω) (t₁ t₂ : (wordLanguage Γ).Term (Empty ⊕ Fin n)) :
      (wordLanguage Γ).BoundedFormula Empty n :=
    wfSubstFormula (fun i : Fin 2 => if i = 0 then t₁ else t₂) (I.letter c)
  let dom2 {n : ℕ} (t₁ t₂ : (wordLanguage Γ).Term (Empty ⊕ Fin n)) :
      (wordLanguage Γ).BoundedFormula Empty n :=
    wfFinDisj fun c : Ω => let2 c t₁ t₂
  let le4 {n : ℕ} (t₁ t₂ s₁ s₂ : (wordLanguage Γ).Term (Empty ⊕ Fin n)) :
      (wordLanguage Γ).BoundedFormula Empty n :=
    wfSubstFormula (fun p : Fin 2 × Fin 2 =>
      match p with | (0, 0) => t₁ | (0, 1) => t₂ | (1, 0) => s₁ | (1, 1) => s₂) I.le
  have hlet2 : ∀ {n : ℕ} (u : List Γ) (c : Ω) (t₁ t₂ : (wordLanguage Γ).Term (Empty ⊕ Fin n))
      (xs : Fin n → Fin u.length),
      wfEval u (let2 c t₁ t₂) Empty.elim xs ↔
        I.relLetter u c (wfTermEval u t₁ Empty.elim xs, wfTermEval u t₂ Empty.elim xs) := by
    intro n u c t₁ t₂ xs
    simp only [let2, wfEval_wfSubstFormula, TwoDimFOInterp.relLetter_iff, wfSat_iff_wfEval]
    have hfun : (fun i : Fin 2 => wfTermEval u (if i = 0 then t₁ else t₂) Empty.elim xs) =
        TwoDimFOInterp.pairAssign
          (wfTermEval u t₁ Empty.elim xs, wfTermEval u t₂ Empty.elim xs) := by
      funext i; fin_cases i <;> simp
    rw [hfun]
  have hdom2 : ∀ {n : ℕ} (u : List Γ) (t₁ t₂ : (wordLanguage Γ).Term (Empty ⊕ Fin n))
      (xs : Fin n → Fin u.length),
      wfEval u (dom2 t₁ t₂) Empty.elim xs ↔
        (wfTermEval u t₁ Empty.elim xs, wfTermEval u t₂ Empty.elim xs) ∈ I.dom u := by
    intro n u t₁ t₂ xs
    simp only [dom2, wfEval_wfFinDisj, hlet2, TwoDimFOInterp.mem_dom_iff]
  have hle4 : ∀ {n : ℕ} (u : List Γ) (t₁ t₂ s₁ s₂ : (wordLanguage Γ).Term (Empty ⊕ Fin n))
      (xs : Fin n → Fin u.length),
      wfEval u (le4 t₁ t₂ s₁ s₂) Empty.elim xs ↔
        I.relLe u (wfTermEval u t₁ Empty.elim xs, wfTermEval u t₂ Empty.elim xs)
          (wfTermEval u s₁ Empty.elim xs, wfTermEval u s₂ Empty.elim xs) := by
    intro n u t₁ t₂ s₁ s₂ xs
    simp only [le4, wfEval_wfSubstFormula, TwoDimFOInterp.relLe_iff, wfSat_iff_wfEval]
    have hfun : (fun p : Fin 2 × Fin 2 => wfTermEval u (match p with
          | (0, 0) => t₁ | (0, 1) => t₂ | (1, 0) => s₁ | (1, 1) => s₂) Empty.elim xs) =
        TwoDimFOInterp.pairPairAssign
          (wfTermEval u t₁ Empty.elim xs, wfTermEval u t₂ Empty.elim xs)
          (wfTermEval u s₁ Empty.elim xs, wfTermEval u s₂ Empty.elim xs) := by
      funext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
    rw [hfun]
  let φUniq : (wordLanguage Γ).Sentence :=
    ∀' (∀' (dom2 (wfBVar 0) (wfBVar 1) ⟹
      wfFinConj fun c : Ω => wfFinConj fun d : Ω =>
        if c = d then ⊤ else ∼(let2 c (wfBVar 0) (wfBVar 1) ⊓ let2 d (wfBVar 0) (wfBVar 1))))
  let φRefl : (wordLanguage Γ).Sentence :=
    ∀' (∀' (dom2 (wfBVar 0) (wfBVar 1) ⟹ le4 (wfBVar 0) (wfBVar 1) (wfBVar 0) (wfBVar 1)))
  let φAntisym : (wordLanguage Γ).Sentence :=
    ∀' (∀' (∀' (∀' ((dom2 (wfBVar 0) (wfBVar 1) ⊓ dom2 (wfBVar 2) (wfBVar 3) ⊓
      le4 (wfBVar 0) (wfBVar 1) (wfBVar 2) (wfBVar 3) ⊓
      le4 (wfBVar 2) (wfBVar 3) (wfBVar 0) (wfBVar 1)) ⟹
      (wfEq (wfBVar 0) (wfBVar 2) ⊓ wfEq (wfBVar 1) (wfBVar 3))))))
  let φTrans : (wordLanguage Γ).Sentence :=
    ∀' (∀' (∀' (∀' (∀' (∀' ((dom2 (wfBVar 0) (wfBVar 1) ⊓ dom2 (wfBVar 2) (wfBVar 3) ⊓
      dom2 (wfBVar 4) (wfBVar 5) ⊓
      le4 (wfBVar 0) (wfBVar 1) (wfBVar 2) (wfBVar 3) ⊓
      le4 (wfBVar 2) (wfBVar 3) (wfBVar 4) (wfBVar 5)) ⟹
      le4 (wfBVar 0) (wfBVar 1) (wfBVar 4) (wfBVar 5)))))))
  let φTot : (wordLanguage Γ).Sentence :=
    ∀' (∀' (∀' (∀' ((dom2 (wfBVar 0) (wfBVar 1) ⊓ dom2 (wfBVar 2) (wfBVar 3)) ⟹
      (le4 (wfBVar 0) (wfBVar 1) (wfBVar 2) (wfBVar 3) ⊔
       le4 (wfBVar 2) (wfBVar 3) (wfBVar 0) (wfBVar 1))))))
  refine isRegular_of_wfSat_sentence (φUniq ⊓ φRefl ⊓ φAntisym ⊓ φTrans ⊓ φTot) fun u => ?_
  change (∃ v, I.Represents u v) ↔ _
  rw [I.exists_represents_iff, wfSat_iff_wfEval]
  simp only [wfEval_inf]
  have h1 : wfEval u φUniq Empty.elim Fin.elim0 ↔
      ∀ p ∈ I.dom u, ∀ c d, I.relLetter u c p → I.relLetter u d p → c = d := by
    simp only [φUniq, wfEval_all, wfEval_imp, wfEval_wfFinConj, hdom2, wfTermEval_wfBVar,
      snoc2_0, snoc2_1]
    constructor
    · intro h ⟨x, y⟩ hp c d hc hd
      by_contra hne
      have hcd := h x y hp c d
      simp only [hne, ↓reduceIte, wfEval_not, wfEval_inf, hlet2, wfTermEval_wfBVar, snoc2_0,
        snoc2_1] at hcd
      exact hcd ⟨hc, hd⟩
    · intro h x y hp c d
      by_cases hcd : c = d
      · simp [hcd]
      · simp only [hcd, ↓reduceIte, wfEval_not, wfEval_inf, hlet2, wfTermEval_wfBVar, snoc2_0,
          snoc2_1]
        rintro ⟨hc, hd⟩; exact hcd (h (x, y) hp c d hc hd)
  have h2 : wfEval u φRefl Empty.elim Fin.elim0 ↔ ∀ p ∈ I.dom u, I.relLe u p p := by
    simp only [φRefl, wfEval_all, wfEval_imp, hdom2, hle4, wfTermEval_wfBVar, snoc2_0, snoc2_1]
    exact ⟨fun h ⟨x, y⟩ hp => h x y hp, fun h x y hp => h (x, y) hp⟩
  have h3 : wfEval u φAntisym Empty.elim Fin.elim0 ↔
      ∀ p ∈ I.dom u, ∀ q ∈ I.dom u, I.relLe u p q → I.relLe u q p → p = q := by
    simp only [φAntisym, wfEval_all, wfEval_imp, wfEval_inf, wfEval_wfEq, hdom2, hle4,
      wfTermEval_wfBVar, snoc4_0, snoc4_1, snoc4_2, snoc4_3]
    exact ⟨fun h ⟨x₁, x₂⟩ hp ⟨y₁, y₂⟩ hq h1 h2 => Prod.ext (h x₁ x₂ y₁ y₂ ⟨⟨⟨hp, hq⟩, h1⟩, h2⟩).1
      (h x₁ x₂ y₁ y₂ ⟨⟨⟨hp, hq⟩, h1⟩, h2⟩).2,
      fun h x₁ x₂ y₁ y₂ ⟨⟨⟨hp, hq⟩, h1⟩, h2⟩ => Prod.ext_iff.1 (h (x₁, x₂) hp (y₁, y₂) hq h1 h2)⟩
  have h4 : wfEval u φTrans Empty.elim Fin.elim0 ↔
      ∀ p ∈ I.dom u, ∀ q ∈ I.dom u, ∀ r ∈ I.dom u,
        I.relLe u p q → I.relLe u q r → I.relLe u p r := by
    simp only [φTrans, wfEval_all, wfEval_imp, wfEval_inf, hdom2, hle4, wfTermEval_wfBVar,
      snoc6_0, snoc6_1, snoc6_2, snoc6_3, snoc6_4, snoc6_5]
    exact ⟨fun h ⟨x₁, x₂⟩ hp ⟨y₁, y₂⟩ hq ⟨z₁, z₂⟩ hr h1 h2 =>
        h x₁ x₂ y₁ y₂ z₁ z₂ ⟨⟨⟨⟨hp, hq⟩, hr⟩, h1⟩, h2⟩,
      fun h x₁ x₂ y₁ y₂ z₁ z₂ ⟨⟨⟨⟨hp, hq⟩, hr⟩, h1⟩, h2⟩ =>
        h (x₁, x₂) hp (y₁, y₂) hq (z₁, z₂) hr h1 h2⟩
  have h5 : wfEval u φTot Empty.elim Fin.elim0 ↔
      ∀ p ∈ I.dom u, ∀ q ∈ I.dom u, I.relLe u p q ∨ I.relLe u q p := by
    simp only [φTot, wfEval_all, wfEval_imp, wfEval_inf, wfEval_sup, hdom2, hle4,
      wfTermEval_wfBVar, snoc4_0, snoc4_1, snoc4_2, snoc4_3]
    exact ⟨fun h ⟨x₁, x₂⟩ hp ⟨y₁, y₂⟩ hq => h x₁ x₂ y₁ y₂ ⟨hp, hq⟩,
      fun h x₁ x₂ y₁ y₂ ⟨hp, hq⟩ => h (x₁, x₂) hp (y₁, y₂) hq⟩
  rw [h1, h2, h3, h4, h5]
  tauto

/-- **Theorem `thm:interp-polyreg` (Bojańczyk–Kiefer–Lhote 2019, `main.tex:884-887`)**: every
two-dimensional first-order interpretation `I : TwoDimFOInterp Γ Ω` computes a polyregular
string-to-string function (`I.eval ∈ ⋃_{k ≥ 1} Pebble k`) with quadratic growth
`|I.eval u| ≤ |u|^2`. -/
theorem twoDimFOInterp_polyregular {Γ Ω : Type*} [Finite Γ] [Finite Ω]
    (I : TwoDimFOInterp Γ Ω) :
    IsPolyregular I.eval ∧ ∀ u : List Γ, (I.eval u).length ≤ u.length ^ 2 := by
  classical
  refine ⟨?_, I.eval_length_le_sq⟩
  let _ := Fintype.ofFinite Ω
  let _ := Fintype.ofFinite (wordCon Γ (I.qRank + 2)).Quotient
  have _ : Finite (FullCol (wordCon Γ (I.qRank + 2)).Quotient) := finite_fullCol
  let _ := Fintype.ofFinite (FullCol (wordCon Γ (I.qRank + 2)).Quotient)
  let H := Fintype.card (FullCol (wordCon Γ (I.qRank + 2)).Quotient)
  let colIso : FullCol (wordCon Γ (I.qRank + 2)).Quotient ≃o Fin H :=
    (Fintype.orderIsoFinOfCardEq (FullCol (wordCon Γ (I.qRank + 2)).Quotient) rfl).symm
  obtain ⟨fRect, hfRect, hfRect_eq⟩ := polyregular_evalRects I colIso (2 * H) 1 1
    (fun _ => Fin.last H) (fun _ => Fin.last H) false false false false
    (fun _ => by simp; omega)
  let π : Γ × FullCol (wordCon Γ (I.qRank + 2)).Quotient → RectAlpha Γ H 1 :=
    fun p => (p.1, colIso p.2, fun _ => (true, true), fun _ => false)
  let g : List Γ → List Ω := fun u =>
    fRect ((List.ofFn fun i : Fin u.length =>
      (u[i], colcombetFull (wordConMap Γ (I.qRank + 2)) u i)).map π)
  have hg : IsPolyregular g :=
    IsPolyregular.comp_colcombetFull (wordConMap Γ (I.qRank + 2)) (IsPolyregular.comp_map π hfRect)
  let L : Language Γ := { u | ∃ v, I.Represents u v }
  have hL : L.IsRegular := isRegular_exists_represents I
  have hcomb : IsPolyregular (fun u => if u ∈ L then g u else []) :=
    IsPolyregular.piecewise_regular hL hg IsPolyregular.const_nil
  convert hcomb using 1
  funext u
  by_cases hrep : ∃ v, I.Represents u v
  · have hmem : u ∈ L := hrep
    simp only [hmem, ↓reduceIte]
    let w : List (RectAlpha Γ H 1) :=
      (List.ofFn fun i : Fin u.length =>
        (u[i], colcombetFull (wordConMap Γ (I.qRank + 2)) u i)).map π
    have hmap : w.map Prod.fst = u := by
      refine List.ext_getElem (by simp [w]) fun i hi1 hi2 => by simp [w, π]
    have hvalid : ValidRectWord I colIso 1 (fun _ => Fin.last H) (fun _ => Fin.last H)
        false false w := by
      refine ⟨by rw [hmap]; exact hrep, ?_, ?_, ?_, (fun h => by cases h),
        (fun _ z => by simp [w, π]), (fun h => by cases h), (fun _ z => by simp [w, π])⟩
      · intro i
        have hcol_eq : ∀ (u' : List Γ) (hu' : u' = u) (j : Fin u'.length), j.1 = i.1 →
            colIso (colcombetFull (wordConMap Γ (I.qRank + 2)) u' j) = w[i].2.1 := by
          intro u' hu'; cases hu'; intro j hj
          have hi_u : i.1 < u.length := by have := i.2; simpa [w] using this
          have hj' : j = ⟨i.1, hi_u⟩ := Fin.ext hj
          rw [hj', Fin.getElem_fin]; simp [w, π]
        exact hcol_eq (w.map Prod.fst) hmap _ rfl
      · intro r
        exact ⟨fun x y _ => by simp [w, π], fun x y _ => by simp [w, π]⟩
      · intro r
        have hsb_all : ∀ x y : Fin w.length, SameBlock w (Fin.last H) x y := fun x y z _ =>
          (w[z].2.1).2
        have hcard1 : finCard (fun x : Fin w.length =>
            BlockStart w (Fin.last H) x ∧ (w[x].2.2.1 r).1 = true) ≤ 1 := by
          rw [finCard_eq_filter_card]
          by_cases hw : w.length = 0
          · have hem : (Finset.univ.filter fun x : Fin w.length =>
                BlockStart w (Fin.last H) x ∧ (w[x].2.2.1 r).1 = true) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.2 fun x _ => absurd x.2 (by omega)
            rw [hem]; simp
          · let z0 : Fin w.length := ⟨0, Nat.pos_of_ne_zero hw⟩
            have hsub : (Finset.univ.filter fun x : Fin w.length =>
                BlockStart w (Fin.last H) x ∧ (w[x].2.2.1 r).1 = true) ⊆ {z0} := fun x hx => by
              refine Finset.mem_singleton.2 (Fin.ext ?_)
              by_contra hne
              have hne0 : x.1 ≠ 0 := hne
              have hlt : z0 < x := Fin.lt_def.2 (by change 0 < x.1; omega)
              exact (Finset.mem_filter.1 hx).2.1 z0 hlt (hsb_all z0 x)
            exact le_trans (Finset.card_le_card hsub) (by simp)
        have hcard2 : finCard (fun y : Fin w.length =>
            BlockStart w (Fin.last H) y ∧ (w[y].2.2.1 r).2 = true) ≤ 1 := by
          rw [finCard_eq_filter_card]
          by_cases hw : w.length = 0
          · have hem : (Finset.univ.filter fun y : Fin w.length =>
                BlockStart w (Fin.last H) y ∧ (w[y].2.2.1 r).2 = true) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.2 fun y _ => absurd y.2 (by omega)
            rw [hem]; simp
          · let z0 : Fin w.length := ⟨0, Nat.pos_of_ne_zero hw⟩
            have hsub : (Finset.univ.filter fun y : Fin w.length =>
                BlockStart w (Fin.last H) y ∧ (w[y].2.2.1 r).2 = true) ⊆ {z0} := fun y hy => by
              refine Finset.mem_singleton.2 (Fin.ext ?_)
              by_contra hne
              have hne0 : y.1 ≠ 0 := hne
              have hlt : z0 < y := Fin.lt_def.2 (by change 0 < y.1; omega)
              exact (Finset.mem_filter.1 hy).2.1 z0 hlt (hsb_all z0 y)
            exact le_trans (Finset.card_le_card hsub) (by simp)
        exact ⟨hcard1, hcard2⟩
    change I.eval u = fRect w
    rw [hfRect_eq w hvalid, evalRects_full_eq_eval I w (fun i => by simp [w, π]), hmap]
  · have hmem : u ∉ L := hrep
    simp only [hmem, ↓reduceIte]
    exact I.eval_eq_nil_of_not_represents hrep

/-- **Main Refutation of Pebble Minimization (concrete witness, `main.tex` Abstract, Section 1,
Theorem `thm:engelfrieteries` + Corollary `main.tex:927-946`)**: for every `k ≥ 1`, the concrete
function `f_k := (iterInterp (k - 1)).eval` is polyregular with quadratic growth `|f_k(u)| ≤ |u|^2`,
cannot be computed by any `k`-pebble transducer (`f_k ∉ Pebble k`), and its output language
`Set.range f_k` cannot be realized as the output language of any `k`-pebble transducer. -/
theorem iterInterp_polyregular_not_pebble {k : ℕ} (hk : 1 ≤ k) :
    IsPolyregular (iterInterp (k - 1)).eval ∧
    (∀ u, ((iterInterp (k - 1)).eval u).length ≤ u.length ^ 2) ∧
    (iterInterp (k - 1)).eval ∉ Pebble k ∧
    ∀ {Γ' : Type} [Finite Γ'] (h : List Γ' → List (iterOutputAlpha (k - 1))),
      h ∈ Pebble k → Set.range h ≠ Set.range (iterInterp (k - 1)).eval :=
  ⟨(twoDimFOInterp_polyregular (iterInterp (k - 1))).1,
   (twoDimFOInterp_polyregular (iterInterp (k - 1))).2,
   (iterInterp_not_mem_pebble hk).1,
   (iterInterp_not_mem_pebble hk).2⟩

/-- **Main Refutation of Pebble Minimization (existential form, `main.tex` Theorem 1.1 / Section 5
`thm:engelfrieteries` + `thm:pebble-to-macro` + `thm:interp-polyreg`)**: for every `k ≥ 1`, there
exist finite alphabets `Γ, Ω` and a polyregular string-to-string function `f : List Γ → List Ω`
of quadratic growth `|f(u)| ≤ |u|^2` such that `f ∉ Pebble k` and `Set.range h ≠ Set.range f` for
every `h ∈ Pebble k` over any finite input alphabet `Γ'`. -/
theorem pebble_minimization_refutation {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Γ Ω : Type) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (_ : Fintype Ω) (_ : DecidableEq Ω)
      (f : List Γ → List Ω),
      IsPolyregular f ∧
      (∀ u : List Γ, (f u).length ≤ u.length ^ 2) ∧
      f ∉ Pebble k ∧
      ∀ {Γ' : Type} [Finite Γ'] (h : List Γ' → List Ω),
        h ∈ Pebble k → Set.range h ≠ Set.range f :=
  ⟨iterInputAlpha (k - 1), iterOutputAlpha (k - 1), inferInstance, inferInstance,
   inferInstance, inferInstance, (iterInterp (k - 1)).eval,
   (iterInterp_polyregular_not_pebble hk).1,
   (iterInterp_polyregular_not_pebble hk).2.1,
   (iterInterp_polyregular_not_pebble hk).2.2.1,
   (iterInterp_polyregular_not_pebble hk).2.2.2⟩

end Papers.arxiv_2301_09234

