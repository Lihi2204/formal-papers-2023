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

public import Papers.arxiv_2302_13116.UpperBoundSem
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith

/-!
# Horizontal and Vertical Evaluation Word Decompositions (Section 5.3)

This module proves the semantic decomposition theorems connecting well-matched slices and matched
contexts to the horizontal and vertical evaluation languages of Section 5.3 of *"The
$\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

* Top-level horizontal evaluation words (`IsEnclosedIn`, `topLevelEvalWord`,
  `topLevelEvalWord_spec`).
* Vertical pivot evaluation words (`IsPivotIn`, `consecutive_pivots_hills_wellMatched`,
  `pivotEvalWord`, `pivotEvalWord_spec`).
* Nesting-depth upper bound from bounded pivot hills (`nestingDepth_le_of_pivot_hills`) and
  existence of bottom-stair pivot pairs (`stair_bottom_pivots`).

## Main definitions

* `IsEnclosedIn`, `topLevelEvalWord`
* `IsPivotIn`, `pivotEvalWord`

## Main results

* `topLevelEvalWord_spec`
* `consecutive_pivots_hills_wellMatched`, `pivotEvalWord_spec`
* `nestingDepth_le_of_pivot_hills`, `stair_bottom_pivots`
-/

public section

namespace Papers.arxiv_2302_13116

/-! ### Top-level horizontal evaluation word -/

/-- A position `z` is strictly enclosed inside `[x, y]` if some matched pair `(p, q)` inside
`[x, y]` satisfies `p < z < q`. -/
@[expose] def IsEnclosedIn {α : Type*} (V : VPAlphabet α) (w : List α)
    (x y z : Fin w.length) : Prop :=
  ∃ p q : Fin w.length, x.val ≤ p.val ∧ q.val ≤ y.val ∧
    matchingRel V w p q ∧ p.val < z.val ∧ z.val < q.val

theorem isEnclosedIn_iff {α : Type*} (V : VPAlphabet α) (w : List α) (x y z : Fin w.length) :
    IsEnclosedIn V w x y z ↔
      ∃ p q : Fin w.length, x.val ≤ p.val ∧ q.val ≤ y.val ∧
        matchingRel V w p q ∧ p.val < z.val ∧ z.val < q.val := Iff.rfl

/-- Top-level horizontal evaluation word on a well-matched slice `w[x..y]`: top-level internal
letters carry `φ_L([w[z]])`, top-level returns `z` (matched to `p ∈ [x, y]`) carry
`φ_L(w[p..z])`, and all other positions carry `none` (`$`). -/
noncomputable def topLevelEvalWord {α : Type*} (V : VPAlphabet α) (L : Language α)
    (w : List α) (x y : Fin w.length) :
    Fin (y.val - x.val + 1) → EvalHorizAlpha V L := fun t => by
  classical
  exact
    if hlt : x.val + t.val < w.length then
      let z : Fin w.length := ⟨x.val + t.val, hlt⟩
      if ¬ IsEnclosedIn V w x y z then
        if hint : V.IsInt w[z] then
          some ⟨(syntacticHom V L).toFunR ⟨[w[z]], .int hint⟩,
            ⟨[w[z]], .int hint⟩, by simp, rfl⟩
        else if hret : ∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p z then
          let p := Classical.choose hret
          let hm := (Classical.choose_spec hret).2
          some ⟨(syntacticHom V L).toFunR
              ⟨(w.drop p.val).take (z.val - p.val + 1), wellMatched_slice_of_matchingRel hm⟩,
            ⟨(w.drop p.val).take (z.val - p.val + 1), wellMatched_slice_of_matchingRel hm⟩,
            by dsimp only; rw [slice_wrap_ub w hm.1]; simp, rfl⟩
        else none
      else none
    else none

/-- Characterize `topLevelEvalWord` at index `t` corresponding to position `z = x + t`. -/
theorem topLevelEvalWord_eq {α : Type*} (V : VPAlphabet α) (L : Language α)
    (w : List α) (x y : Fin w.length) (t : Fin (y.val - x.val + 1)) (z : Fin w.length)
    (hz : x.val + t.val = z.val) :
    topLevelEvalWord V L w x y t =
      @ite _ (¬ IsEnclosedIn V w x y z) (Classical.propDecidable _)
        (@dite _ (V.IsInt w[z]) (Classical.propDecidable _)
          (fun hint => some ⟨(syntacticHom V L).toFunR ⟨[w[z]], .int hint⟩,
            ⟨[w[z]], .int hint⟩, by simp, rfl⟩)
          (fun _ => @dite _ (∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p z)
            (Classical.propDecidable _)
            (fun hret =>
              let p := Classical.choose hret
              let hm := (Classical.choose_spec hret).2
              some ⟨(syntacticHom V L).toFunR
                  ⟨(w.drop p.val).take (z.val - p.val + 1), wellMatched_slice_of_matchingRel hm⟩,
                ⟨(w.drop p.val).take (z.val - p.val + 1), wellMatched_slice_of_matchingRel hm⟩,
                by dsimp only; rw [slice_wrap_ub w hm.1]; simp, rfl⟩)
            (fun _ => none)))
        none := by
  classical
  unfold topLevelEvalWord
  have hlt : x.val + t.val < w.length := hz ▸ z.isLt
  simp only [hlt, ↓reduceDIte]
  let f : Fin w.length → EvalHorizAlpha V L := fun u =>
    if ¬ IsEnclosedIn V w x y u then
      if hint : V.IsInt w[u] then
        some ⟨(syntacticHom V L).toFunR ⟨[w[u]], .int hint⟩,
          ⟨[w[u]], .int hint⟩, by simp, rfl⟩
      else if hret : ∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p u then
        let p := Classical.choose hret
        let hm := (Classical.choose_spec hret).2
        some ⟨(syntacticHom V L).toFunR
            ⟨(w.drop p.val).take (u.val - p.val + 1), wellMatched_slice_of_matchingRel hm⟩,
          ⟨(w.drop p.val).take (u.val - p.val + 1), wellMatched_slice_of_matchingRel hm⟩,
          by dsimp only; rw [slice_wrap_ub w hm.1]; simp, rfl⟩
      else none
    else none
  exact congrArg f (Fin.ext hz)

/-- Every well-matched slice `w[x..y]` produces a valid `topLevelEvalWord` in
`evalHorizVerifLang V L` whose `evalHorizHom` value equals `φ_L(w[x..y])`, and whose nesting depth
is bounded by `d` iff every top-level matched wrapped block has nesting depth `≤ d`. -/
theorem topLevelEvalWord_spec {α : Type*} {V : VPAlphabet α} {L : Language α}
    (w : List α) (x y : Fin w.length) (hxy : x.val ≤ y.val)
    (hwm : WellMatched V ((w.drop x.val).take (y.val - x.val + 1))) :
    List.ofFn (topLevelEvalWord V L w x y) ∈ evalHorizVerifLang V L ∧
    evalHorizHom V L (FreeMonoid.ofList (List.ofFn (topLevelEvalWord V L w x y))) =
      (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ ∧
    (∀ d : ℕ, nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ ≤ d ↔
      ∀ p q : Fin w.length, x.val ≤ p.val → q.val ≤ y.val →
        (hm : matchingRel V w p q) → ¬ IsEnclosedIn V w x y q →
        nestingDepth ⟨(w.drop p.val).take (q.val - p.val + 1),
          wellMatched_slice_of_matchingRel hm⟩ ≤ d) := by
  classical
  suffices ∀ (n : ℕ) (x : Fin w.length) (hxy : x.val ≤ y.val)
      (hwm : WellMatched V ((w.drop x.val).take (y.val - x.val + 1))),
      y.val - x.val + 1 = n →
      List.ofFn (topLevelEvalWord V L w x y) ∈ evalHorizVerifLang V L ∧
      evalHorizHom V L (FreeMonoid.ofList (List.ofFn (topLevelEvalWord V L w x y))) =
        (syntacticHom V L).toFunR ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ ∧
      (∀ d : ℕ, nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ ≤ d ↔
        ∀ p q : Fin w.length, x.val ≤ p.val → q.val ≤ y.val →
          (hm : matchingRel V w p q) → ¬ IsEnclosedIn V w x y q →
          nestingDepth ⟨(w.drop p.val).take (q.val - p.val + 1),
            wellMatched_slice_of_matchingRel hm⟩ ≤ d) by
    exact this (y.val - x.val + 1) x hxy hwm rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hxy hwm hlen
    have hy_lt := y.isLt
    have hnot_enc_x : ¬ IsEnclosedIn V w x y x := by
      rintro ⟨p, q, hp, _, _, hpz, _⟩; omega
    cases hkx : V.kind w[x] with
    | ret =>
      have hretx : V.IsRet w[x] := hkx
      obtain ⟨p, hp1, _, hmpx⟩ :=
        (wellMatched_slice_matchingRel_partners hxy hwm).2 x le_rfl hxy hretx
      have := hmpx.1; omega
    | int =>
      have hintx : V.IsInt w[x] := hkx
      have hval0 : topLevelEvalWord V L w x y ⟨0, by omega⟩ =
          some ⟨(syntacticHom V L).toFunR ⟨[w[x]], .int hintx⟩,
            ⟨[w[x]], .int hintx⟩, by simp, rfl⟩ := by
        unfold topLevelEvalWord
        simp only [add_zero, x.isLt, ↓reduceDIte]
        have hxfin : (⟨x.val, x.isLt⟩ : Fin w.length) = x := Fin.ext rfl
        simp only [hxfin, hnot_enc_x, not_false_eq_true, ↓reduceIte, hintx, ↓reduceDIte]
      by_cases hxeq : x.val = y.val
      · have hxy_eq : x = y := Fin.ext hxeq
        subst hxy_eq
        have hofFn : List.ofFn (topLevelEvalWord V L w x x) =
            [some ⟨(syntacticHom V L).toFunR ⟨[w[x]], .int hintx⟩,
              ⟨[w[x]], .int hintx⟩, by simp, rfl⟩] := by
          refine List.ext_getElem (by simp) fun t ht₁ ht₂ => ?_
          have ht0 : t = 0 := by simp at ht₂; omega
          subst ht0; simpa using hval0
        have hslice1 : (w.drop x.val).take (x.val - x.val + 1) = [w[x]] := by
          simpa using slice_single_ub w x.isLt
        refine ⟨?_, ?_, fun d => ?_⟩
        · rw [hofFn]
          exact VerifMem.cons 0 _ ⟨⟨[w[x]], .int hintx⟩, rfl, rfl⟩ VerifMem.nil
        · rw [hofFn, FreeMonoid.ofList_singleton, evalHorizHom_of]
          dsimp only; congr 1; apply WellMatchedWord.ext; exact hslice1.symm
        · have hnd0 : nestingDepth ⟨(w.drop x.val).take (x.val - x.val + 1), hwm⟩ = 0 := by
            rw [show (⟨(w.drop x.val).take (x.val - x.val + 1), hwm⟩ : WellMatchedWord V) =
              ⟨[w[x]], .int hintx⟩ from WellMatchedWord.ext hslice1, nestingDepth_int hintx]
          rw [hnd0]
          exact ⟨fun _ p q hp hq hm => by have := hm.1; omega, fun _ => Nat.zero_le d⟩
      · let x₁ : Fin w.length := ⟨x.val + 1, by omega⟩
        have hsp_w : (w.drop x.val).take (y.val - x.val + 1) =
            [w[x]] ++ (w.drop x₁.val).take (y.val - x₁.val + 1) := by
          have h1 := slice_concat_ub w (a := x.val) (b := x.val + 1) (c := y.val + 1)
            (Nat.le_succ _) (by omega) hy_lt
          rw [show x.val + 1 - x.val = 1 by omega, slice_single_ub w x.isLt,
            show y.val + 1 - x.val = y.val - x.val + 1 by omega,
            show y.val + 1 - (x.val + 1) = y.val - x₁.val + 1 by dsimp only [x₁]; omega] at h1
          exact h1
        have hwm1 : WellMatched V ((w.drop x₁.val).take (y.val - x₁.val + 1)) :=
          (WellMatched.int hintx).of_append_left (hsp_w ▸ hwm)
        obtain ⟨hV1, hE1, hnd1⟩ := ih (y.val - x₁.val + 1) (by dsimp only [x₁]; omega)
          x₁ (by dsimp only [x₁]; omega) hwm1 rfl
        have hshift_enc : ∀ (z : Fin w.length), x₁.val ≤ z.val → z.val ≤ y.val →
            (IsEnclosedIn V w x y z ↔ IsEnclosedIn V w x₁ y z) := by
          intro z hz1 hz2
          constructor
          · rintro ⟨p, q, hp, hq, hm, hpz, hzq⟩
            have hp_ne : p ≠ x := fun h => by
              subst h; have h1 : V.kind w[p] = .call := hm.2.1; rw [hkx] at h1; cases h1
            exact ⟨p, q, by dsimp only [x₁]; have := Fin.val_ne_of_ne hp_ne; omega,
              hq, hm, hpz, hzq⟩
          · rintro ⟨p, q, hp, hq, hm, hpz, hzq⟩
            exact ⟨p, q, by dsimp only [x₁] at hp; omega, hq, hm, hpz, hzq⟩
        have hofFn : List.ofFn (topLevelEvalWord V L w x y) =
            [some ⟨(syntacticHom V L).toFunR ⟨[w[x]], .int hintx⟩,
              ⟨[w[x]], .int hintx⟩, by simp, rfl⟩] ++
              List.ofFn (topLevelEvalWord V L w x₁ y) := by
          refine List.ext_getElem (by simp [x₁]; omega) fun t ht₁ ht₂ => ?_
          rw [List.getElem_ofFn]
          cases t with
          | zero => simpa using hval0
          | succ t =>
            simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_ofFn]
            have hadd_eq : x.val + (t + 1) = x₁.val + t := by dsimp only [x₁]; omega
            have hlt1 : x₁.val + t < w.length := by
              simp only [List.length_ofFn] at ht₁; dsimp only [x₁]; omega
            rw [topLevelEvalWord_eq V L w x y _ ⟨x₁.val + t, hlt1⟩ hadd_eq,
              topLevelEvalWord_eq V L w x₁ y _ ⟨x₁.val + t, hlt1⟩ rfl]
            have henc := hshift_enc ⟨x₁.val + t, hlt1⟩ (by dsimp only; omega)
              (by dsimp only [x₁] at hlt1 ⊢; simp at ht₁; omega)
            rw [henc]
            by_cases hne : ¬ IsEnclosedIn V w x₁ y ⟨x₁.val + t, hlt1⟩
            · simp only [hne]
              by_cases hintz : V.IsInt w[(⟨x₁.val + t, hlt1⟩ : Fin w.length)]
              · simp only [hintz, dite_true]
              · simp only [hintz, dite_false]
                have hex_iff : (∃ p : Fin w.length, x.val ≤ p.val ∧
                      matchingRel V w p ⟨x₁.val + t, hlt1⟩) ↔
                    (∃ p : Fin w.length, x₁.val ≤ p.val ∧
                      matchingRel V w p ⟨x₁.val + t, hlt1⟩) := by
                  constructor
                  · rintro ⟨p, hp, hm⟩
                    have hp_ne : p ≠ x := fun h => by
                      subst h; have h1 : V.kind w[p] = .call := hm.2.1; rw [hkx] at h1; cases h1
                    exact ⟨p, by dsimp only [x₁]; have := Fin.val_ne_of_ne hp_ne; omega, hm⟩
                  · rintro ⟨p, hp, hm⟩; exact ⟨p, by dsimp only [x₁] at hp; omega, hm⟩
                by_cases hret1 : ∃ p : Fin w.length, x₁.val ≤ p.val ∧
                    matchingRel V w p ⟨x₁.val + t, hlt1⟩
                · have hret2 := hex_iff.mpr hret1
                  simp only [hret1, hret2, dite_true]
                  have hpeq : Classical.choose hret2 = Classical.choose hret1 :=
                    matchingRel_unique_left (Classical.choose_spec hret2).2
                      (Classical.choose_spec hret1).2
                  refine congrArg some (Subtype.ext (congrArg (syntacticHom V L).toFunR ?_))
                  apply WellMatchedWord.ext; simp [hpeq]
                · have hret2 : ¬ ∃ p : Fin w.length, x.val ≤ p.val ∧
                      matchingRel V w p ⟨x₁.val + t, hlt1⟩ := fun h => hret1 (hex_iff.mp h)
                  simp only [hret1, hret2, dite_false]
            · simp only [hne, ite_false]
        have hword_mul : (⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ : WellMatchedWord V) =
            ⟨[w[x]], .int hintx⟩ * ⟨(w.drop x₁.val).take (y.val - x₁.val + 1), hwm1⟩ :=
          WellMatchedWord.ext hsp_w
        refine ⟨?_, ?_, fun d => ?_⟩
        · rw [hofFn]
          exact VerifMem.cons 0 _ ⟨⟨[w[x]], .int hintx⟩, rfl, rfl⟩ hV1
        · rw [hofFn, FreeMonoid.ofList_append, FreeMonoid.ofList_singleton, map_mul,
            evalHorizHom_of, hE1, hword_mul, map_mul]
        · rw [hword_mul, nestingDepth_mul, nestingDepth_int hintx, Nat.zero_max, hnd1 d]
          constructor
          · intro hall p q hp hq hm hne
            have hp_ne : p ≠ x := fun h => by
              subst h; have h1 : V.kind w[p] = .call := hm.2.1; rw [hkx] at h1; cases h1
            have hp1 : x₁.val ≤ p.val := by
              dsimp only [x₁]; have := Fin.val_ne_of_ne hp_ne; omega
            exact hall p q hp1 hq hm fun h =>
              hne ((hshift_enc q (by have := hm.1; omega) hq).mpr h)
          · intro hall p q hp hq hm hne
            exact hall p q (by dsimp only [x₁] at hp; omega) hq hm fun h =>
              hne ((hshift_enc q (by have := hm.1; omega) hq).mp h)
    | call =>
      have hcallx : V.IsCall w[x] := hkx
      obtain ⟨q, hqx, hqy, hmxq⟩ :=
        (wellMatched_slice_matchingRel_partners hxy hwm).1 x le_rfl hxy hcallx
      have hnot_enc_q : ¬ IsEnclosedIn V w x y q := by
        rintro ⟨p', q', hp', hq', hm', hp'q, hqq'⟩
        by_cases hp'eq : p' = x
        · subst hp'eq
          have := matchingRel_unique_right hm' hmxq
          rw [this] at hqq'; exact lt_irrefl _ hqq'
        · have hcross := matchingRel_no_cross hmxq hm' (by
            have := Fin.val_ne_of_ne hp'eq; omega) hp'q
          omega
      have hblk_wm := wellMatched_slice_of_matchingRel hmxq
      have hblk_pref : ∀ t (ht : t < q.val - x.val + 1),
          topLevelEvalWord V L w x y ⟨t, by omega⟩ =
            if t < q.val - x.val then none
            else some ⟨(syntacticHom V L).toFunR
                ⟨(w.drop x.val).take (q.val - x.val + 1), hblk_wm⟩,
              ⟨(w.drop x.val).take (q.val - x.val + 1), hblk_wm⟩,
              by dsimp only; rw [slice_wrap_ub w hmxq.1]; simp, rfl⟩ := by
        intro t ht
        have hlt : x.val + t < w.length := by have := q.isLt; omega
        by_cases htl : t < q.val - x.val
        · simp only [htl, ↓reduceIte]
          by_cases ht0 : t = 0
          · subst ht0
            rw [topLevelEvalWord_eq V L w x y _ x (by simp)]
            have hnot_int : ¬ V.IsInt w[x] := fun h => by
              change V.kind w[x] = .int at h; rw [hkx] at h; cases h
            have hnot_ret : ¬ ∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p x := by
              rintro ⟨p, _, hm⟩; have h1 : V.kind w[x] = .ret := hm.2.2.1
              rw [hkx] at h1; cases h1
            simp only [hnot_enc_x, not_false_eq_true, ↓reduceIte, hnot_int, hnot_ret, ↓reduceDIte]
          · rw [topLevelEvalWord_eq V L w x y _ ⟨x.val + t, hlt⟩ rfl]
            have henc : IsEnclosedIn V w x y ⟨x.val + t, hlt⟩ :=
              ⟨x, q, le_rfl, hqy, hmxq, by dsimp only; omega, by dsimp only; omega⟩
            simp only [henc, not_true_eq_false, ↓reduceIte]
        · have htq : t = q.val - x.val := by omega
          rw [topLevelEvalWord_eq V L w x y _ q (by dsimp only; have := hmxq.1; omega)]
          have hnot_int : ¬ V.IsInt w[q] := fun h => by
            change V.kind w[q] = .int at h; have h1 : V.kind w[q] = .ret := hmxq.2.2.1
            rw [h1] at h; cases h
          have hretq : ∃ p : Fin w.length, x.val ≤ p.val ∧ matchingRel V w p q :=
            ⟨x, le_rfl, hmxq⟩
          simp only [htl, ite_false, hnot_enc_q, hnot_int, dite_false, hretq, dite_true]
          have hpeq : Classical.choose hretq = x :=
            matchingRel_unique_left (Classical.choose_spec hretq).2 hmxq
          refine congrArg some (Subtype.ext (congrArg (syntacticHom V L).toFunR ?_))
          apply WellMatchedWord.ext; simp [hpeq]
      by_cases hqy_eq : q.val = y.val
      · have hqye : q = y := Fin.ext hqy_eq
        subst hqye
        have hofFn : List.ofFn (topLevelEvalWord V L w x q) =
            List.replicate (q.val - x.val) none ++
              [some ⟨(syntacticHom V L).toFunR
                  ⟨(w.drop x.val).take (q.val - x.val + 1), hblk_wm⟩,
                ⟨(w.drop x.val).take (q.val - x.val + 1), hblk_wm⟩,
                by dsimp only; rw [slice_wrap_ub w hmxq.1]; simp, rfl⟩] := by
          refine List.ext_getElem (by simp) fun t ht₁ ht₂ => ?_
          rw [List.getElem_ofFn, hblk_pref t (by simpa using ht₁)]
          by_cases htl : t < q.val - x.val
          · simp only [htl, ↓reduceIte]
            rw [List.getElem_append_left (by simp [htl]), List.getElem_replicate]
          · simp only [htl, ↓reduceIte]
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_replicate, show t - (q.val - x.val) = 0 by simp at ht₁; omega,
              List.getElem_singleton]
        refine ⟨?_, ?_, fun d => ?_⟩
        · rw [hofFn]
          have hpad : horizPadPred V L (q.val - x.val) ⟨(syntacticHom V L).toFunR
              ⟨(w.drop x.val).take (q.val - x.val + 1), hblk_wm⟩,
              ⟨(w.drop x.val).take (q.val - x.val + 1), hblk_wm⟩,
              by dsimp only; rw [slice_wrap_ub w hmxq.1]; simp, rfl⟩ :=
            ⟨⟨(w.drop x.val).take (q.val - x.val + 1), hblk_wm⟩,
              by have := q.isLt; simp; omega, rfl⟩
          change VerifMem (horizPadPred V L) _
          simpa using VerifMem.cons (q.val - x.val) _ hpad VerifMem.nil
        · rw [hofFn, FreeMonoid.ofList_append, FreeMonoid.ofList_singleton, map_mul,
            evalHorizHom_replicate_none, one_mul, evalHorizHom_of]
        · constructor
          · intro hnd p q' hp hq' hm hne
            by_cases hq'eq : q' = q
            · subst hq'eq
              have hpeq : p = x := matchingRel_unique_left hm hmxq
              subst hpeq; exact hnd
            · exfalso; apply hne
              by_cases hp_eq : p = x
              · subst hp_eq
                exact absurd (matchingRel_unique_right hm hmxq) hq'eq
              · exact ⟨x, q, le_rfl, le_rfl, hmxq, by have := hm.1; omega,
                  by have := Fin.val_ne_of_ne hq'eq; omega⟩
          · intro hall
            exact hall x q le_rfl le_rfl hmxq hnot_enc_q
      · let x₁ : Fin w.length := ⟨q.val + 1, by omega⟩
        have hsp_w : (w.drop x.val).take (y.val - x.val + 1) =
            (w.drop x.val).take (q.val - x.val + 1) ++
              (w.drop x₁.val).take (y.val - x₁.val + 1) := by
          have h1 := slice_concat_ub w (a := x.val) (b := q.val + 1) (c := y.val + 1)
            (by have := hmxq.1; omega) (by omega) hy_lt
          rw [show y.val + 1 - x.val = y.val - x.val + 1 by omega,
            show q.val + 1 - x.val = q.val - x.val + 1 by have := hmxq.1; omega,
            show y.val + 1 - (q.val + 1) = y.val - x₁.val + 1 by dsimp only [x₁]; omega] at h1
          exact h1
        have hwm1 : WellMatched V ((w.drop x₁.val).take (y.val - x₁.val + 1)) :=
          hblk_wm.of_append_left (hsp_w ▸ hwm)
        obtain ⟨hV1, hE1, hnd1⟩ := ih (y.val - x₁.val + 1)
          (by dsimp only [x₁]; have := hmxq.1; omega) x₁ (by dsimp only [x₁]; omega) hwm1 rfl
        have hno_cross_q : ∀ p' q' : Fin w.length, x.val ≤ p'.val → q'.val ≤ y.val →
            matchingRel V w p' q' → (q'.val ≤ q.val ∨ x₁.val ≤ p'.val) := by
          intro p' q' hp' hq' hm'
          by_cases hlt : p'.val < x₁.val
          · left
            by_cases hp'x : p' = x
            · subst hp'x; rw [matchingRel_unique_right hm' hmxq]
            · by_cases hp'q : p' = q
              · subst hp'q
                have h1 : V.kind w[p'] = .call := hm'.2.1
                have h2 : V.kind w[p'] = .ret := hmxq.2.2.1
                rw [h2] at h1; cases h1
              · have hcr := matchingRel_no_cross hmxq hm'
                  (by have := Fin.val_ne_of_ne hp'x; omega)
                  (by dsimp only [x₁] at hlt; have := Fin.val_ne_of_ne hp'q; omega)
                omega
          · right; omega
        have hshift_enc : ∀ z : Fin w.length, x₁.val ≤ z.val → z.val ≤ y.val →
            (IsEnclosedIn V w x y z ↔ IsEnclosedIn V w x₁ y z) := by
          intro z hz1 hz2
          constructor
          · rintro ⟨p', q', hp', hq', hm', hp'z, hzq'⟩
            rcases hno_cross_q p' q' hp' hq' hm' with hle | hge
            · dsimp only [x₁] at hz1; omega
            · exact ⟨p', q', hge, hq', hm', hp'z, hzq'⟩
          · rintro ⟨p', q', hp', hq', hm', hp'z, hzq'⟩
            exact ⟨p', q', by dsimp only [x₁] at hp'; have := hmxq.1; omega,
              hq', hm', hp'z, hzq'⟩
        let blkElem : EvalHorizAlpha V L :=
          some ⟨(syntacticHom V L).toFunR
              ⟨(w.drop x.val).take (q.val - x.val + 1), hblk_wm⟩,
            ⟨(w.drop x.val).take (q.val - x.val + 1), hblk_wm⟩,
            by dsimp only; rw [slice_wrap_ub w hmxq.1]; simp, rfl⟩
        have hofFn : List.ofFn (topLevelEvalWord V L w x y) =
            List.replicate (q.val - x.val) none ++ [blkElem] ++
              List.ofFn (topLevelEvalWord V L w x₁ y) := by
          have hlen_eq : (List.ofFn (topLevelEvalWord V L w x y)).length =
              (List.replicate (q.val - x.val) none ++ [blkElem] ++
                List.ofFn (topLevelEvalWord V L w x₁ y)).length := by
            simp only [List.length_ofFn, List.length_append, List.length_replicate,
              List.length_singleton, x₁]
            have := hmxq.1; omega
          refine List.ext_getElem hlen_eq fun t ht₁ ht₂ => ?_
          rw [List.getElem_ofFn]
          by_cases ht_blk : t < q.val - x.val + 1
          · rw [List.getElem_append_left (by simp; omega), hblk_pref t ht_blk]
            by_cases htl : t < q.val - x.val
            · simp only [htl, ↓reduceIte]
              rw [List.getElem_append_left (by simp [htl]), List.getElem_replicate]
            · simp only [htl, ↓reduceIte]
              rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_replicate, show t - (q.val - x.val) = 0 by omega,
                List.getElem_singleton, blkElem]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
            have hsub_t : t - (List.replicate (q.val - x.val) (none : EvalHorizAlpha V L) ++
                [blkElem]).length = t - (q.val - x.val + 1) := by simp
            have hadd_eq : x.val + t = x₁.val + (t - (q.val - x.val + 1)) := by
              dsimp only [x₁]; have := hmxq.1; omega
            have hlt1 : x.val + t < w.length := by simp at ht₁; omega
            have hlt2 : x₁.val + (t - (q.val - x.val + 1)) < w.length := by omega
            have hadd_eq' : x₁.val + (t - (List.replicate (q.val - x.val)
                (none : EvalHorizAlpha V L) ++ [blkElem]).length) =
                x₁.val + (t - (q.val - x.val + 1)) := by rw [hsub_t]
            rw [topLevelEvalWord_eq V L w x y _
                ⟨x₁.val + (t - (q.val - x.val + 1)), hlt2⟩ hadd_eq,
              topLevelEvalWord_eq V L w x₁ y _
                ⟨x₁.val + (t - (q.val - x.val + 1)), hlt2⟩ hadd_eq']
            have hz_ge : x₁.val ≤
                (⟨x₁.val + (t - (q.val - x.val + 1)), hlt2⟩ : Fin w.length).val :=
              by dsimp only; omega
            have hz_le : (⟨x₁.val + (t - (q.val - x.val + 1)), hlt2⟩ : Fin w.length).val ≤ y.val :=
              by dsimp only; simp at ht₁; omega
            rw [hshift_enc _ hz_ge hz_le]
            by_cases hne : ¬ IsEnclosedIn V w x₁ y ⟨x₁.val + (t - (q.val - x.val + 1)), hlt2⟩
            · simp only [hne]
              by_cases hintz : V.IsInt
                  w[(⟨x₁.val + (t - (q.val - x.val + 1)), hlt2⟩ : Fin w.length)]
              · simp only [hintz, dite_true]
              · simp only [hintz, dite_false]
                have hex_iff : (∃ p : Fin w.length, x.val ≤ p.val ∧
                      matchingRel V w p ⟨x₁.val + (t - (q.val - x.val + 1)), hlt2⟩) ↔
                    (∃ p : Fin w.length, x₁.val ≤ p.val ∧
                      matchingRel V w p ⟨x₁.val + (t - (q.val - x.val + 1)), hlt2⟩) := by
                  constructor
                  · rintro ⟨p, hp, hm⟩
                    rcases hno_cross_q p _ hp hz_le hm with hle | hge
                    · dsimp only [x₁] at hz_ge hle; omega
                    · exact ⟨p, hge, hm⟩
                  · rintro ⟨p, hp, hm⟩
                    exact ⟨p, by dsimp only [x₁] at hp; have := hmxq.1; omega, hm⟩
                by_cases hret1 : ∃ p : Fin w.length, x₁.val ≤ p.val ∧
                    matchingRel V w p ⟨x₁.val + (t - (q.val - x.val + 1)), hlt2⟩
                · have hret2 := hex_iff.mpr hret1
                  simp only [hret1, hret2, dite_true]
                  have hpeq : Classical.choose hret2 = Classical.choose hret1 :=
                    matchingRel_unique_left (Classical.choose_spec hret2).2
                      (Classical.choose_spec hret1).2
                  refine congrArg some (Subtype.ext (congrArg (syntacticHom V L).toFunR ?_))
                  apply WellMatchedWord.ext; simp [hpeq]
                · have hret2 : ¬ ∃ p : Fin w.length, x.val ≤ p.val ∧
                      matchingRel V w p ⟨x₁.val + (t - (q.val - x.val + 1)), hlt2⟩ :=
                    fun h => hret1 (hex_iff.mp h)
                  simp only [hret1, hret2, dite_false]
            · simp only [hne, ite_false]
        have hword_mul : (⟨(w.drop x.val).take (y.val - x.val + 1), hwm⟩ : WellMatchedWord V) =
            ⟨(w.drop x.val).take (q.val - x.val + 1), hblk_wm⟩ *
            ⟨(w.drop x₁.val).take (y.val - x₁.val + 1), hwm1⟩ :=
          WellMatchedWord.ext hsp_w
        refine ⟨?_, ?_, fun d => ?_⟩
        · rw [hofFn]
          have hpad : horizPadPred V L (q.val - x.val) ⟨(syntacticHom V L).toFunR
              ⟨(w.drop x.val).take (q.val - x.val + 1), hblk_wm⟩,
              ⟨(w.drop x.val).take (q.val - x.val + 1), hblk_wm⟩,
              by dsimp only; rw [slice_wrap_ub w hmxq.1]; simp, rfl⟩ :=
            ⟨⟨(w.drop x.val).take (q.val - x.val + 1), hblk_wm⟩,
              by have := q.isLt; simp; omega, rfl⟩
          exact VerifMem.cons (q.val - x.val) _ hpad hV1
        · rw [hofFn, FreeMonoid.ofList_append, FreeMonoid.ofList_append,
            FreeMonoid.ofList_singleton, map_mul, map_mul,
            evalHorizHom_replicate_none, one_mul, evalHorizHom_of, hE1, hword_mul, map_mul]
        · rw [hword_mul, nestingDepth_mul, max_le_iff, hnd1 d]
          constructor
          · rintro ⟨hnd_blk, hnd_rest⟩ p' q' hp' hq' hm' hne
            rcases hno_cross_q p' q' hp' hq' hm' with hle | hge
            · by_cases hq'eq : q' = q
              · subst hq'eq
                have hpeq : p' = x := matchingRel_unique_left hm' hmxq
                subst hpeq; exact hnd_blk
              · exfalso; apply hne
                by_cases hp'eq : p' = x
                · subst hp'eq; exact absurd (matchingRel_unique_right hm' hmxq) hq'eq
                · exact ⟨x, q, le_rfl, hqy, hmxq, by have := hm'.1; omega,
                    by have := Fin.val_ne_of_ne hq'eq; omega⟩
            · exact hnd_rest p' q' hge hq' hm' fun h =>
                hne ((hshift_enc q' (by have := hm'.1; omega) hq').mpr h)
          · intro hall
            refine ⟨hall x q le_rfl hqy hmxq hnot_enc_q, fun p' q' hp' hq' hm' hne => ?_⟩
            exact hall p' q' (by dsimp only [x₁] at hp'; have := hmxq.1; omega) hq' hm' fun h =>
              hne ((hshift_enc q' (by have := hm'.1; omega) hq').mp h)

/-! ### Vertical pivot evaluation word and stair nesting-depth bounds -/

/-- A position `z ∈ [x, x']` is a **vertical pivot** for `(x, x', y', y)` if it matches some
return `z' ∈ [y', y]`. -/
@[expose] def IsPivotIn {α : Type*} (V : VPAlphabet α) (w : List α)
    (x x' y' y z : Fin w.length) : Prop :=
  x.val ≤ z.val ∧ z.val ≤ x'.val ∧
    ∃ z' : Fin w.length, y'.val ≤ z'.val ∧ z'.val ≤ y.val ∧ matchingRel V w z z'

theorem isPivotIn_iff {α : Type*} (V : VPAlphabet α) (w : List α)
    (x x' y' y z : Fin w.length) :
    IsPivotIn V w x x' y' y z ↔
      x.val ≤ z.val ∧ z.val ≤ x'.val ∧
        ∃ z' : Fin w.length, y'.val ≤ z'.val ∧ z'.val ≤ y.val ∧ matchingRel V w z z' := Iff.rfl

/-- Between two consecutive vertical pivots `p < z` in `[x, x']` (with partners `q > z'` in
`[y', y]`), both intervening hills `w[p+1..z-1]` and `w[z'+1..q-1]` are well-matched. -/
theorem consecutive_pivots_hills_wellMatched {α : Type*} {V : VPAlphabet α} {w : List α}
    {x x' y' y p q z z' : Fin w.length}
    (hxx' : x.val ≤ x'.val) (hx'y' : x'.val < y'.val) (hy'y : y'.val ≤ y.val)
    (hmxy : matchingRel V w x y) (hmx'y' : matchingRel V w x' y')
    (hp1 : x.val ≤ p.val) (hpz : p.val < z.val) (hz2 : z.val ≤ x'.val)
    (hmpq : matchingRel V w p q) (hmzz' : matchingRel V w z z')
    (hq1 : y'.val ≤ q.val) (hq2 : q.val ≤ y.val)
    (hz'1 : y'.val ≤ z'.val) (hz'2 : z'.val ≤ y.val)
    (hconsec : ∀ t : Fin w.length, p.val < t.val → t.val < z.val → ¬ IsPivotIn V w x x' y' y t) :
    z'.val < q.val ∧
    WellMatched V ((w.drop (p.val + 1)).take (z.val - p.val - 1)) ∧
    WellMatched V ((w.drop (z'.val + 1)).take (q.val - z'.val - 1)) := by
  have hz'q : z'.val < q.val := matchingRel_no_cross hmpq hmzz' hpz (by omega)
  have hwm_L : WellMatched V ((w.drop (p.val + 1)).take (z.val - p.val - 1)) := by
    by_cases hadj : p.val + 1 = z.val
    · rw [show z.val - p.val - 1 = 0 by omega, List.take_zero]; exact .nil
    · let a : Fin w.length := ⟨p.val + 1, by omega⟩
      let b : Fin w.length := ⟨z.val - 1, by omega⟩
      have hwm := (matchingRel_eq_on_slice (M := matchingRel V w) (fun _ _ h => h)
        (x := a) (y := b) (by dsimp only [a, b]; omega)
        (fun t ht1 ht2 hcall => by
          obtain ⟨t', ht'mem, hmtt'⟩ := matchingRel_ctx_partners hxx' hx'y' hy'y hmxy hmx'y' t
            (.inl ⟨by dsimp only [a] at ht1; omega, by dsimp only [b] at ht2; omega⟩) hcall
          have ht'_lt_z : t'.val < z.val := by
            rcases ht'mem with ⟨_, ht'x'⟩ | ⟨hy't', ht'y⟩
            · by_contra hge
              have hlt : z.val < t'.val := by
                by_contra hle
                have heq : t' = z := Fin.ext (by omega)
                subst heq
                have h1 : V.kind w[t'] = .ret := hmtt'.2.2.1
                have h2 : V.kind w[t'] = .call := hmzz'.2.1
                rw [h2] at h1; cases h1
              have hcr := matchingRel_no_cross hmtt' hmzz' (by dsimp only [b] at ht2; omega) hlt
              omega
            · exact False.elim (hconsec t (by dsimp only [a] at ht1; omega)
                (by dsimp only [b] at ht2; omega)
                ⟨by dsimp only [a] at ht1; omega, by dsimp only [b] at ht2; omega,
                  t', hy't', ht'y, hmtt'⟩)
          exact ⟨t', by have := hmtt'.1; dsimp only [a] at ht1 ⊢; omega,
            by dsimp only [b]; omega, hmtt'⟩)
        (fun t ht1 ht2 hret => by
          have hwm_pq := wellMatched_slice_of_matchingRel hmpq
          obtain ⟨t', ht'1, ht'2, hmtt'⟩ :=
            (wellMatched_slice_matchingRel_partners (le_of_lt hmpq.1) hwm_pq).2 t
              (by dsimp only [a] at ht1; omega) (by dsimp only [b] at ht2; omega) hret
          have ht'_gt_p : p.val < t'.val := by
            by_contra hle
            have heq : t' = p := Fin.ext (by omega)
            subst heq
            have := matchingRel_unique_right hmtt' hmpq
            rw [this] at ht2; dsimp only [b] at ht2; omega
          exact ⟨t', by dsimp only [a]; omega,
            by have := hmtt'.1; dsimp only [b] at ht2 ⊢; omega, hmtt'⟩)).1
      simpa only [a, b, show z.val - 1 - (p.val + 1) + 1 = z.val - p.val - 1 by omega] using hwm
  have hwm_R : WellMatched V ((w.drop (z'.val + 1)).take (q.val - z'.val - 1)) := by
    by_cases hadj : z'.val + 1 = q.val
    · rw [show q.val - z'.val - 1 = 0 by omega, List.take_zero]; exact .nil
    · let a : Fin w.length := ⟨z'.val + 1, by omega⟩
      let b : Fin w.length := ⟨q.val - 1, by omega⟩
      have hwm := (matchingRel_eq_on_slice (M := matchingRel V w) (fun _ _ h => h)
        (x := a) (y := b) (by dsimp only [a, b]; omega)
        (fun t ht1 ht2 hcall => by
          have hwm_pq := wellMatched_slice_of_matchingRel hmpq
          obtain ⟨t', ht'1, ht'2, hmtt'⟩ :=
            (wellMatched_slice_matchingRel_partners (le_of_lt hmpq.1) hwm_pq).1 t
              (by dsimp only [a] at ht1; omega) (by dsimp only [b] at ht2; omega) hcall
          have ht'_lt_q : t'.val < q.val := by
            by_contra hge
            have heq : t' = q := Fin.ext (by omega)
            subst heq
            have := matchingRel_unique_left hmtt' hmpq
            rw [this] at ht1; dsimp only [a] at ht1; omega
          exact ⟨t', by have := hmtt'.1; dsimp only [a] at ht1 ⊢; omega,
            by dsimp only [b]; omega, hmtt'⟩)
        (fun t ht1 ht2 hret => by
          have hwm_pq := wellMatched_slice_of_matchingRel hmpq
          obtain ⟨t', ht'1, ht'2, hmtt'⟩ :=
            (wellMatched_slice_matchingRel_partners (le_of_lt hmpq.1) hwm_pq).2 t
              (by dsimp only [a] at ht1; omega) (by dsimp only [b] at ht2; omega) hret
          have ht'_gt_z' : z'.val < t'.val := by
            by_contra hle
            by_cases ht'lt_z : t'.val < z.val
            · have ht'_gt_p : p.val < t'.val := by
                by_contra hlep
                have heq : t' = p := Fin.ext (by omega)
                subst heq
                have := matchingRel_unique_right hmtt' hmpq
                rw [this] at ht2; dsimp only [b] at ht2; omega
              exact hconsec t' ht'_gt_p ht'lt_z
                ⟨by omega, by omega, t, by dsimp only [a] at ht1; omega,
                  by dsimp only [b] at ht2; omega, hmtt'⟩
            · by_cases ht'eq_z : t' = z
              · subst ht'eq_z
                have := matchingRel_unique_right hmtt' hmzz'
                rw [this] at ht1; dsimp only [a] at ht1; omega
              · have ht'_lt_z' : t'.val < z'.val := by
                  by_contra hgez'
                  have heq : t' = z' := Fin.ext (by omega)
                  subst heq
                  have h1 : V.kind w[t'] = .call := hmtt'.2.1
                  have h2 : V.kind w[t'] = .ret := hmzz'.2.2.1
                  rw [h2] at h1; cases h1
                have hcr := matchingRel_no_cross hmzz' hmtt'
                  (by have := Fin.val_ne_of_ne ht'eq_z; omega) ht'_lt_z'
                dsimp only [a] at ht1; omega
          exact ⟨t', by dsimp only [a]; omega,
            by have := hmtt'.1; dsimp only [b] at ht2 ⊢; omega, hmtt'⟩)).1
      simpa only [a, b, show q.val - 1 - (z'.val + 1) + 1 = q.val - z'.val - 1 by omega] using hwm
  exact ⟨hz'q, hwm_L, hwm_R⟩

/-- Step context element for a vertical pivot `z ∈ [x, x']` inside `(x, x', y', y)`: for `z = x`
this is `ψ_L(ofCallRet (w[x], w[y]))`; for `x < z`, it is
`ψ_L(ofPair x_hill y_hill * ofCallRet (w[z], w[z']))` using the immediately preceding pivot
`p < z`. -/
noncomputable def pivotEvalWord {α : Type*} (V : VPAlphabet α) (L : Language α)
    (w : List α) (x x' y' y : Fin w.length) :
    Fin (x'.val - x.val + 1) → EvalVertAlpha V L := fun t => by
  classical
  exact
    if hlt : x.val + t.val < w.length then
      let z : Fin w.length := ⟨x.val + t.val, hlt⟩
      if hpiv : IsPivotIn V w x x' y' y z then
        let z' := Classical.choose hpiv.2.2
        let hmz := (Classical.choose_spec hpiv.2.2).2.2
        if z = x then
          let c := Context.ofCallRet hmz.2.1 hmz.2.2.1
          some ⟨(syntacticHom V L).toFunO c, c, by
            rw [Context.delta_eq]; simp only [c, Context.ofCallRet_left]
            rw [heightDelta_singleton, V.letterDelta_call hmz.2.1]; omega, rfl⟩
        else
          if hprev : ∃ p q : Fin w.length, x.val ≤ p.val ∧ p.val < z.val ∧
              y'.val ≤ q.val ∧ q.val ≤ y.val ∧ matchingRel V w p q ∧
              (∀ u : Fin w.length, p.val < u.val → u.val < z.val → ¬ IsPivotIn V w x x' y' y u) ∧
              WellMatched V ((w.drop (p.val + 1)).take (z.val - p.val - 1)) ∧
              WellMatched V ((w.drop (z'.val + 1)).take (q.val - z'.val - 1)) then
            let p := Classical.choose hprev
            let hspec := Classical.choose_spec hprev
            let q := Classical.choose hspec
            let hqspec := Classical.choose_spec hspec
            let c := Context.ofPair
                ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hqspec.2.2.2.2.2.2.1⟩
                ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hqspec.2.2.2.2.2.2.2⟩ *
              Context.ofCallRet hmz.2.1 hmz.2.2.1
            some ⟨(syntacticHom V L).toFunO c, c, by
              rw [Context.delta_mul, Context.delta_eq, Context.delta_eq]
              simp only [Context.ofPair_left, Context.ofCallRet_left
                ]
              rw [hqspec.2.2.2.2.2.2.1.heightDelta_eq_zero, heightDelta_singleton,
                V.letterDelta_call hmz.2.1]
              omega, rfl⟩
          else none
      else none
    else none

/-- Characterize `pivotEvalWord` at index `t` corresponding to position `z = x + t`. -/
theorem pivotEvalWord_eq {α : Type*} (V : VPAlphabet α) (L : Language α)
    (w : List α) (x x' y' y : Fin w.length) (t : Fin (x'.val - x.val + 1)) (z : Fin w.length)
    (hz : x.val + t.val = z.val) :
    pivotEvalWord V L w x x' y' y t =
      @dite _ (IsPivotIn V w x x' y' y z) (Classical.propDecidable _)
        (fun hpiv =>
          let z' := Classical.choose hpiv.2.2
          let hmz := (Classical.choose_spec hpiv.2.2).2.2
          if z = x then
            let c := Context.ofCallRet hmz.2.1 hmz.2.2.1
            some ⟨(syntacticHom V L).toFunO c, c, by
              rw [Context.delta_eq]; dsimp only [c, Context.ofCallRet]
              rw [heightDelta_singleton, V.letterDelta_call hmz.2.1]; omega, rfl⟩
          else
            @dite _ (∃ p q : Fin w.length, x.val ≤ p.val ∧ p.val < z.val ∧
                y'.val ≤ q.val ∧ q.val ≤ y.val ∧ matchingRel V w p q ∧
                (∀ u : Fin w.length, p.val < u.val → u.val < z.val →
                  ¬ IsPivotIn V w x x' y' y u) ∧
                WellMatched V ((w.drop (p.val + 1)).take (z.val - p.val - 1)) ∧
                WellMatched V ((w.drop (z'.val + 1)).take (q.val - z'.val - 1)))
              (Classical.propDecidable _)
              (fun hprev =>
                let p := Classical.choose hprev
                let hspec := Classical.choose_spec hprev
                let q := Classical.choose hspec
                let hqspec := Classical.choose_spec hspec
                let c := Context.ofPair
                    ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hqspec.2.2.2.2.2.2.1⟩
                    ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hqspec.2.2.2.2.2.2.2⟩ *
                  Context.ofCallRet hmz.2.1 hmz.2.2.1
                some ⟨(syntacticHom V L).toFunO c, c, by
                  rw [Context.delta_mul, Context.delta_eq, Context.delta_eq]
                  dsimp only [c, Context.ofPair, Context.ofCallRet]
                  rw [hqspec.2.2.2.2.2.2.1.heightDelta_eq_zero, heightDelta_singleton,
                    V.letterDelta_call hmz.2.1]
                  omega, rfl⟩)
              (fun _ => none))
        (fun _ => none) := by
  classical
  unfold pivotEvalWord
  have hlt : x.val + t.val < w.length := hz ▸ z.isLt
  simp only [hlt, ↓reduceDIte]
  let f : Fin w.length → EvalVertAlpha V L := fun u =>
    if hpiv : IsPivotIn V w x x' y' y u then
      let z' := Classical.choose hpiv.2.2
      let hmz := (Classical.choose_spec hpiv.2.2).2.2
      if u = x then
        let c := Context.ofCallRet hmz.2.1 hmz.2.2.1
        some ⟨(syntacticHom V L).toFunO c, c, by
          rw [Context.delta_eq]; simp only [c, Context.ofCallRet_left]
          rw [heightDelta_singleton, V.letterDelta_call hmz.2.1]; omega, rfl⟩
      else
        if hprev : ∃ p q : Fin w.length, x.val ≤ p.val ∧ p.val < u.val ∧
            y'.val ≤ q.val ∧ q.val ≤ y.val ∧ matchingRel V w p q ∧
            (∀ r : Fin w.length, p.val < r.val → r.val < u.val → ¬ IsPivotIn V w x x' y' y r) ∧
            WellMatched V ((w.drop (p.val + 1)).take (u.val - p.val - 1)) ∧
            WellMatched V ((w.drop (z'.val + 1)).take (q.val - z'.val - 1)) then
          let p := Classical.choose hprev
          let hspec := Classical.choose_spec hprev
          let q := Classical.choose hspec
          let hqspec := Classical.choose_spec hspec
          let c := Context.ofPair
              ⟨(w.drop (p.val + 1)).take (u.val - p.val - 1), hqspec.2.2.2.2.2.2.1⟩
              ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hqspec.2.2.2.2.2.2.2⟩ *
            Context.ofCallRet hmz.2.1 hmz.2.2.1
          some ⟨(syntacticHom V L).toFunO c, c, by
            rw [Context.delta_mul, Context.delta_eq, Context.delta_eq]
            simp only [Context.ofPair_left, Context.ofCallRet_left
              ]
            rw [hqspec.2.2.2.2.2.2.1.heightDelta_eq_zero, heightDelta_singleton,
              V.letterDelta_call hmz.2.1]
            omega, rfl⟩
        else none
    else none
  exact congrArg f (Fin.ext hz)

private theorem pivotEvalWord_prefix_eq {α : Type*} (V : VPAlphabet α) (L : Language α)
    (w : List α) (x x' y' y p q : Fin w.length)
    (hp_lo : x.val ≤ p.val) (hp_hi : p.val < x'.val) (hq1 : y'.val ≤ q.val)
    (hpiv_iff : ∀ u : Fin w.length, x.val ≤ u.val → u.val ≤ p.val →
      (IsPivotIn V w x x' y' y u ↔ IsPivotIn V w x p q y u))
    (t : ℕ) (ht_pre : t < p.val - x.val + 1) :
    pivotEvalWord V L w x x' y' y ⟨t, by omega⟩ =
      pivotEvalWord V L w x p q y ⟨t, ht_pre⟩ := by
  classical
  have hlt : x.val + t < w.length := by have := p.isLt; omega
  let z : Fin w.length := ⟨x.val + t, hlt⟩
  rw [pivotEvalWord_eq V L w x x' y' y _ z rfl, pivotEvalWord_eq V L w x p q y _ z rfl]
  have hz1 : x.val ≤ z.val := by dsimp only [z]; omega
  have hz2 : z.val ≤ p.val := by dsimp only [z]; omega
  by_cases hp1 : IsPivotIn V w x p q y z
  · have hp2 := (hpiv_iff z hz1 hz2).mpr hp1
    simp only [hp1, hp2, ↓reduceDIte]
    have hz'_eq : Classical.choose hp2.2.2 = Classical.choose hp1.2.2 :=
      matchingRel_unique_right (Classical.choose_spec hp2.2.2).2.2
        (Classical.choose_spec hp1.2.2).2.2
    have hz'_val : (Classical.choose hp2.2.2).val = (Classical.choose hp1.2.2).val :=
      congrArg Fin.val hz'_eq
    by_cases hz0 : z = x
    · simp only [eq_true hz0, ↓reduceIte]
      refine congrArg some (Subtype.ext (congrArg (syntacticHom V L).toFunO ?_))
      apply Context.ext
      · simp only [Context.ofCallRet_left]
      · simp only [Context.ofCallRet_right]
        exact congrArg (fun k : Fin w.length => [w[k]]) hz'_eq
    · simp only [eq_false hz0, ↓reduceIte]
      have hprev_iff : (∃ p₁ q₁ : Fin w.length, x.val ≤ p₁.val ∧ p₁.val < z.val ∧
            y'.val ≤ q₁.val ∧ q₁.val ≤ y.val ∧ matchingRel V w p₁ q₁ ∧
            (∀ u : Fin w.length, p₁.val < u.val → u.val < z.val →
              ¬ IsPivotIn V w x x' y' y u) ∧
            WellMatched V ((w.drop (p₁.val + 1)).take (z.val - p₁.val - 1)) ∧
            WellMatched V ((w.drop ((Classical.choose hp2.2.2).val + 1)).take
              (q₁.val - (Classical.choose hp2.2.2).val - 1))) ↔
          (∃ p₁ q₁ : Fin w.length, x.val ≤ p₁.val ∧ p₁.val < z.val ∧
            q.val ≤ q₁.val ∧ q₁.val ≤ y.val ∧ matchingRel V w p₁ q₁ ∧
            (∀ u : Fin w.length, p₁.val < u.val → u.val < z.val →
              ¬ IsPivotIn V w x p q y u) ∧
            WellMatched V ((w.drop (p₁.val + 1)).take (z.val - p₁.val - 1)) ∧
            WellMatched V ((w.drop ((Classical.choose hp1.2.2).val + 1)).take
              (q₁.val - (Classical.choose hp1.2.2).val - 1))) := by
        rw [hz'_val]
        constructor
        · rintro ⟨p₁, q₁, h1, h2, h3, h4, h5, h6, h7, h8⟩
          have hq₁_ge : q.val ≤ q₁.val := by
            obtain ⟨_, _, q₁', hq₁'1, _, hm1⟩ :=
              (hpiv_iff p₁ h1 (by omega)).mp ⟨h1, by omega, q₁, h3, h4, h5⟩
            rw [matchingRel_unique_right h5 hm1]; exact hq₁'1
          exact ⟨p₁, q₁, h1, h2, hq₁_ge, h4, h5,
            fun u hu1 hu2 hpiv => h6 u hu1 hu2 ((hpiv_iff u (by omega) (by omega)).mpr hpiv),
            h7, h8⟩
        · rintro ⟨p₁, q₁, h1, h2, h3, h4, h5, h6, h7, h8⟩
          exact ⟨p₁, q₁, h1, h2, by omega, h4, h5,
            fun u hu1 hu2 hpiv => h6 u hu1 hu2 ((hpiv_iff u (by omega) (by omega)).mp hpiv),
            h7, h8⟩
      by_cases hpr1 : ∃ p₁ q₁ : Fin w.length, x.val ≤ p₁.val ∧ p₁.val < z.val ∧
          q.val ≤ q₁.val ∧ q₁.val ≤ y.val ∧ matchingRel V w p₁ q₁ ∧
          (∀ u : Fin w.length, p₁.val < u.val → u.val < z.val → ¬ IsPivotIn V w x p q y u) ∧
          WellMatched V ((w.drop (p₁.val + 1)).take (z.val - p₁.val - 1)) ∧
          WellMatched V ((w.drop ((Classical.choose hp1.2.2).val + 1)).take
            (q₁.val - (Classical.choose hp1.2.2).val - 1))
      · have hpr2 := hprev_iff.mpr hpr1
        simp only [hpr1, hpr2, ↓reduceDIte]
        have hp_eq : Classical.choose hpr2 = Classical.choose hpr1 := by
          by_contra hne
          have hs1 := Classical.choose_spec (Classical.choose_spec hpr1)
          have hs2 := Classical.choose_spec (Classical.choose_spec hpr2)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
          · exact hs2.2.2.2.2.2.1 _ hlt' hs1.2.1
              ((hpiv_iff _ hs1.1 (by omega)).mpr ⟨hs1.1, by omega, _, hs1.2.2.1,
                hs1.2.2.2.1, hs1.2.2.2.2.1⟩)
          · exact hs1.2.2.2.2.2.1 _ hgt' hs2.2.1
              ((hpiv_iff _ hs2.1 (by omega)).mp ⟨hs2.1, by omega, _, hs2.2.2.1,
                hs2.2.2.2.1, hs2.2.2.2.2.1⟩)
        have hq_eq : Classical.choose (Classical.choose_spec hpr2) =
            Classical.choose (Classical.choose_spec hpr1) := by
          have hm1 := (Classical.choose_spec (Classical.choose_spec hpr1)).2.2.2.2.1
          have hm2 := (Classical.choose_spec (Classical.choose_spec hpr2)).2.2.2.2.1
          have haux : ∀ (a b : Fin w.length), a = Classical.choose hpr1 →
              matchingRel V w a b → b = Classical.choose (Classical.choose_spec hpr1) := by
            intro a b ha hm; subst ha; exact matchingRel_unique_right hm hm1
          exact haux _ _ hp_eq hm2
        have hp_val' : (Classical.choose hpr2).val = (Classical.choose hpr1).val :=
          congrArg Fin.val hp_eq
        have hq_val' : (Classical.choose (Classical.choose_spec hpr2)).val =
            (Classical.choose (Classical.choose_spec hpr1)).val := congrArg Fin.val hq_eq
        refine congrArg some (Subtype.ext (congrArg (syntacticHom V L).toFunO ?_))
        apply Context.ext
        · simp only [Context.mul_left, Context.ofPair_left,
          Context.ofCallRet_left, hp_val']
        · simp only [Context.mul_right, Context.ofPair_right,
          Context.ofCallRet_right]
          have hret_eq : [w[Classical.choose hp2.2.2]] = [w[Classical.choose hp1.2.2]] :=
            congrArg (fun k : Fin w.length => [w[k]]) hz'_eq
          rw [hret_eq, hq_val', hz'_val]
      · have hpr2 : ¬ _ := fun h => hpr1 (hprev_iff.mp h)
        simp only [hpr1, hpr2, ↓reduceDIte]
  · have hp2 : ¬ IsPivotIn V w x x' y' y z := fun h => hp1 ((hpiv_iff z hz1 hz2).mp h)
    simp only [hp1, hp2, ↓reduceDIte]

/-- Every matched context `(x, x', y', y)` produces a valid `pivotEvalWord` in
`evalVertVerifLang V L` whose `evalVertHom` value equals `ψ_L(w[x..x'], w[y'..y])`. -/
theorem pivotEvalWord_spec {α : Type*} {V : VPAlphabet α} {L : Language α}
    (w : List α) (x x' y' y : Fin w.length)
    (hxx' : x.val ≤ x'.val) (hx'y' : x'.val < y'.val) (hy'y : y'.val ≤ y.val)
    (hmxy : matchingRel V w x y) (hmx'y' : matchingRel V w x' y')
    (hwm_ctx : WellMatched V ((w.drop x.val).take (x'.val - x.val + 1) ++
      (w.drop y'.val).take (y.val - y'.val + 1))) :
    List.ofFn (pivotEvalWord V L w x x' y' y) ∈ evalVertVerifLang V L ∧
    evalVertHom V L (FreeMonoid.ofList (List.ofFn (pivotEvalWord V L w x x' y' y))) =
      (syntacticHom V L).toFunO
        ⟨(w.drop x.val).take (x'.val - x.val + 1),
         (w.drop y'.val).take (y.val - y'.val + 1), hwm_ctx⟩ := by
  classical
  suffices ∀ (n : ℕ) (x' y' : Fin w.length)
      (hxx' : x.val ≤ x'.val) (hx'y' : x'.val < y'.val) (hy'y : y'.val ≤ y.val)
      (hmx'y' : matchingRel V w x' y')
      (hwm_ctx : WellMatched V ((w.drop x.val).take (x'.val - x.val + 1) ++
        (w.drop y'.val).take (y.val - y'.val + 1))),
      x'.val - x.val = n →
      List.ofFn (pivotEvalWord V L w x x' y' y) ∈ evalVertVerifLang V L ∧
      evalVertHom V L (FreeMonoid.ofList (List.ofFn (pivotEvalWord V L w x x' y' y))) =
        (syntacticHom V L).toFunO
          ⟨(w.drop x.val).take (x'.val - x.val + 1),
           (w.drop y'.val).take (y.val - y'.val + 1), hwm_ctx⟩ by
    exact this (x'.val - x.val) x' y' hxx' hx'y' hy'y hmx'y' hwm_ctx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x' y' hxx' hx'y' hy'y hmx'y' hwm_ctx hlen
    by_cases hxeq : x.val = x'.val
    · have hx_eq : x' = x := Fin.ext hxeq.symm
      subst x'
      have hy_eq : y' = y := matchingRel_unique_right hmx'y' hmxy
      subst y'
      have hpiv_x : IsPivotIn V w x x y y x := ⟨le_rfl, le_rfl, y, le_rfl, le_rfl, hmxy⟩
      have hval0 : pivotEvalWord V L w x x y y ⟨0, by omega⟩ =
          some ⟨(syntacticHom V L).toFunO (Context.ofCallRet hmxy.2.1 hmxy.2.2.1),
            Context.ofCallRet hmxy.2.1 hmxy.2.2.1,
            by rw [Context.delta_eq]; simp only [Context.ofCallRet_left]
               rw [heightDelta_singleton, V.letterDelta_call hmxy.2.1]; omega,
            rfl⟩ := by
        rw [pivotEvalWord_eq V L w x x y y _ x (by simp)]
        simp only [hpiv_x, ↓reduceDIte, ↓reduceIte]
        have hzeq : Classical.choose hpiv_x.2.2 = y :=
          matchingRel_unique_right (Classical.choose_spec hpiv_x.2.2).2.2 hmxy
        refine congrArg some (Subtype.ext (congrArg (syntacticHom V L).toFunO ?_))
        apply Context.ext <;> simp [hzeq]
      have hofFn : List.ofFn (pivotEvalWord V L w x x y y) =
          [some ⟨(syntacticHom V L).toFunO (Context.ofCallRet hmxy.2.1 hmxy.2.2.1),
            Context.ofCallRet hmxy.2.1 hmxy.2.2.1,
            by rw [Context.delta_eq]; simp only [Context.ofCallRet_left]
               rw [heightDelta_singleton, V.letterDelta_call hmxy.2.1]; omega,
            rfl⟩] := by
        refine List.ext_getElem (by simp) fun t ht₁ ht₂ => ?_
        have ht0 : t = 0 := by simp at ht₂; omega
        subst ht0; simpa using hval0
      have hctx_eq : (⟨(w.drop x.val).take (x.val - x.val + 1),
          (w.drop y.val).take (y.val - y.val + 1), hwm_ctx⟩ : Context V) =
          Context.ofCallRet hmxy.2.1 hmxy.2.2.1 := by
        apply Context.ext
        · simpa using slice_single_ub w x.isLt
        · simpa using slice_single_ub w y.isLt
      refine ⟨?_, ?_⟩
      · rw [hofFn]
        refine VerifMem.cons 0 _ ⟨Context.ofCallRet hmxy.2.1 hmxy.2.2.1, rfl,
          by rw [Context.delta_eq]; simp only [Context.ofCallRet_left]
             rw [heightDelta_singleton, V.letterDelta_call hmxy.2.1]; omega, rfl⟩
          VerifMem.nil
      · rw [hofFn, FreeMonoid.ofList_singleton, evalVertHom_of, hctx_eq]
    · let S : Finset ℕ := (Finset.Ico x.val x'.val).filter fun k =>
        ∃ hk : k < w.length, IsPivotIn V w x x' y' y ⟨k, hk⟩
      have hxS : x.val ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, x.isLt,
          ⟨le_rfl, hxx', y, hy'y, le_rfl, hmxy⟩⟩
      let pVal := S.max' ⟨x.val, hxS⟩
      have hpS : pVal ∈ S := Finset.max'_mem S ⟨x.val, hxS⟩
      have hp_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hpS).1
      obtain ⟨hp_lt, hp_piv⟩ := (Finset.mem_filter.mp hpS).2
      let p : Fin w.length := ⟨pVal, hp_lt⟩
      have hp_lo : x.val ≤ p.val := hp_ico.1
      have hp_hi : p.val < x'.val := hp_ico.2
      obtain ⟨q, hq1, hq2, hmpq⟩ := hp_piv.2.2
      have hconsec : ∀ u : Fin w.length, p.val < u.val → u.val < x'.val →
          ¬ IsPivotIn V w x x' y' y u := by
        intro u hpu hux hpiv
        have hpu' : pVal < u.val := hpu
        have huS : u.val ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, hux⟩, u.isLt, hpiv⟩
        have hle := Finset.le_max' S u.val huS
        change u.val ≤ pVal at hle
        omega
      obtain ⟨hy'q, hwmL, hwmR⟩ := consecutive_pivots_hills_wellMatched hxx' hx'y' hy'y hmxy hmx'y'
        hp_ico.1 hp_ico.2 le_rfl hmpq hmx'y' hq1 hq2 le_rfl hy'y hconsec
      have hwm_pre : WellMatched V ((w.drop x.val).take (p.val - x.val + 1) ++
          (w.drop q.val).take (y.val - q.val + 1)) :=
        (matchingRel_eq_on_ctx (M := matchingRel V w) (fun _ _ h => h) hp_ico.1
          (by have := hmpq.1; omega) hq2 hmxy hmpq
          (matchingRel_ctx_partners hp_ico.1 (by have := hmpq.1; omega) hq2 hmxy hmpq)).1
      obtain ⟨hVpre, hEpre⟩ := ih (p.val - x.val) (by omega) p q hp_ico.1
        (by have := hmpq.1; omega) hq2 hmpq hwm_pre rfl
      let cStep : Context V :=
        Context.ofPair ⟨(w.drop (p.val + 1)).take (x'.val - p.val - 1), hwmL⟩
          ⟨(w.drop (y'.val + 1)).take (q.val - y'.val - 1), hwmR⟩ *
        Context.ofCallRet hmx'y'.2.1 hmx'y'.2.2.1
      have hcStep_d : 0 < cStep.delta := by
        rw [Context.delta_mul, Context.delta_eq, Context.delta_eq]
        simp only [Context.ofPair_left, Context.ofCallRet_left
          ]
        rw [hwmL.heightDelta_eq_zero, heightDelta_singleton, V.letterDelta_call hmx'y'.2.1]
        omega
      have hcStep_len : cStep.left.length = (x'.val - p.val - 1) + 1 := by
        have := x'.isLt
        simp only [cStep, Context.mul_left, Context.ofPair_left,
          Context.ofCallRet_left,
          List.length_append, List.length_take, List.length_drop, List.length_singleton]
        omega
      have hctx_mul : (⟨(w.drop x.val).take (x'.val - x.val + 1),
          (w.drop y'.val).take (y.val - y'.val + 1), hwm_ctx⟩ : Context V) =
          ⟨(w.drop x.val).take (p.val - x.val + 1),
           (w.drop q.val).take (y.val - q.val + 1), hwm_pre⟩ * cStep := by
        apply Context.ext
        · simp only [cStep, Context.mul_left, Context.ofPair_left,
          Context.ofCallRet_left]
          have h1 := slice_concat_ub w (a := x.val) (b := x'.val) (c := x'.val + 1)
            hxx' (Nat.le_succ _) x'.isLt
          have h2 := slice_concat_ub w (a := x.val) (b := p.val + 1) (c := x'.val)
            (by omega) hp_ico.2 (le_of_lt x'.isLt)
          rw [show x'.val + 1 - x'.val = 1 by omega, slice_single_ub w x'.isLt,
            show x'.val + 1 - x.val = x'.val - x.val + 1 by omega] at h1
          rw [show p.val + 1 - x.val = p.val - x.val + 1 by omega,
            show x'.val - (p.val + 1) = x'.val - p.val - 1 by omega] at h2
          rw [h1, h2, List.append_assoc]
          rfl
        · simp only [cStep, Context.mul_right, Context.ofPair_right,
          Context.ofCallRet_right]
          have h1 := slice_concat_ub w (a := y'.val) (b := q.val) (c := y.val + 1)
            (le_of_lt hy'q) (by omega) y.isLt
          have h2 := slice_concat_ub w (a := y'.val) (b := y'.val + 1) (c := q.val)
            (Nat.le_succ _) hy'q (le_of_lt q.isLt)
          rw [show y.val + 1 - y'.val = y.val - y'.val + 1 by omega,
            show y.val + 1 - q.val = y.val - q.val + 1 by omega] at h1
          rw [show y'.val + 1 - y'.val = 1 by omega, slice_single_ub w y'.isLt,
            show q.val - (y'.val + 1) = q.val - y'.val - 1 by omega] at h2
          rw [h1, h2, List.append_assoc]
          rfl
      have hpiv_iff : ∀ u : Fin w.length, x.val ≤ u.val → u.val ≤ p.val →
          (IsPivotIn V w x x' y' y u ↔ IsPivotIn V w x p q y u) := by
        intro u hu1 hu2
        constructor
        · rintro ⟨_, _, u', hu'1, hu'2, hmu⟩
          refine ⟨hu1, hu2, u', ?_, hu'2, hmu⟩
          by_cases hup : u = p
          · subst hup; rw [matchingRel_unique_right hmu hmpq]
          · by_contra hltq
            have hcr := matchingRel_no_cross hmu hmpq (by have := Fin.val_ne_of_ne hup; omega)
              (by omega)
            omega
        · rintro ⟨_, _, u', hu'1, hu'2, hmu⟩
          exact ⟨hu1, by omega, u', by omega, hu'2, hmu⟩
      let stepElem : EvalVertAlpha V L :=
        some ⟨(syntacticHom V L).toFunO cStep, cStep, hcStep_d, rfl⟩
      have hofFn : List.ofFn (pivotEvalWord V L w x x' y' y) =
          List.ofFn (pivotEvalWord V L w x p q y) ++
            List.replicate (x'.val - p.val - 1) none ++ [stepElem] := by
        have hlen_eq : (List.ofFn (pivotEvalWord V L w x x' y' y)).length =
            (List.ofFn (pivotEvalWord V L w x p q y) ++
              List.replicate (x'.val - p.val - 1) none ++ [stepElem]).length := by
          simp only [List.length_ofFn, List.length_append, List.length_replicate,
            List.length_singleton]
          omega
        refine List.ext_getElem hlen_eq fun t ht₁ ht₂ => ?_
        rw [List.getElem_ofFn]
        by_cases ht_pre : t < p.val - x.val + 1
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_ofFn]
          exact pivotEvalWord_prefix_eq V L w x x' y' y p q hp_lo hp_hi hq1 hpiv_iff t ht_pre
        · by_cases ht_last : t < x'.val - x.val
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega), List.getElem_replicate]
            unfold pivotEvalWord
            have hlt : x.val + t < w.length := by have := x'.isLt; omega
            have hnp : ¬ IsPivotIn V w x x' y' y ⟨x.val + t, hlt⟩ :=
              hconsec ⟨x.val + t, hlt⟩ (by dsimp only; omega) (by dsimp only; omega)
            simp only [hlt, hnp, ↓reduceDIte]
          · have htx' : t = x'.val - x.val := by simp at ht₁; omega
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_ofFn, List.length_replicate,
              show t - (p.val - x.val + 1 + (x'.val - p.val - 1)) = 0 by omega,
              List.getElem_singleton]
            rw [pivotEvalWord_eq V L w x x' y' y _ x' (by dsimp only; omega)]
            have hpiv_x' : IsPivotIn V w x x' y' y x' :=
              ⟨hxx', le_rfl, y', le_rfl, hy'y, hmx'y'⟩
            have hx'_ne : x' ≠ x := fun h => hxeq (congrArg Fin.val h).symm
            have hy'_eq : Classical.choose hpiv_x'.2.2 = y' :=
              matchingRel_unique_right (Classical.choose_spec hpiv_x'.2.2).2.2 hmx'y'
            have hy'_val : (Classical.choose hpiv_x'.2.2).val = y'.val :=
              congrArg Fin.val hy'_eq
            have hprev_ex : ∃ p₁ q₁ : Fin w.length, x.val ≤ p₁.val ∧ p₁.val < x'.val ∧
                y'.val ≤ q₁.val ∧ q₁.val ≤ y.val ∧ matchingRel V w p₁ q₁ ∧
                (∀ u : Fin w.length, p₁.val < u.val → u.val < x'.val →
                  ¬ IsPivotIn V w x x' y' y u) ∧
                WellMatched V ((w.drop (p₁.val + 1)).take (x'.val - p₁.val - 1)) ∧
                WellMatched V ((w.drop ((Classical.choose hpiv_x'.2.2).val + 1)).take
                  (q₁.val - (Classical.choose hpiv_x'.2.2).val - 1)) :=
              ⟨p, q, hp_ico.1, hp_ico.2, hq1, hq2, hmpq, hconsec, hwmL,
                by rw [hy'_val]; exact hwmR⟩
            simp only [hpiv_x', hx'_ne, hprev_ex, dite_true, ite_false]
            have hp_eq : Classical.choose hprev_ex = p := by
              by_contra hne
              have hs := Classical.choose_spec (Classical.choose_spec hprev_ex)
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
              · exact hs.2.2.2.2.2.1 p hlt' hp_ico.2 hp_piv
              · exact hconsec _ hgt' hs.2.1 ⟨hs.1, le_of_lt hs.2.1, _, hs.2.2.1,
                  hs.2.2.2.1, hs.2.2.2.2.1⟩
            have hq_eq : Classical.choose (Classical.choose_spec hprev_ex) = q := by
              have hm := (Classical.choose_spec (Classical.choose_spec hprev_ex)).2.2.2.2.1
              have haux : ∀ (a b : Fin w.length), a = p → matchingRel V w a b → b = q := by
                intro a b ha hmb; subst ha; exact matchingRel_unique_right hmb hmpq
              exact haux _ _ hp_eq hm
            refine congrArg some (Subtype.ext (congrArg (syntacticHom V L).toFunO ?_))
            have hp_val' : (Classical.choose hprev_ex).val = p.val := congrArg Fin.val hp_eq
            have hq_val' : (Classical.choose (Classical.choose_spec hprev_ex)).val = q.val :=
              congrArg Fin.val hq_eq
            apply Context.ext
            · simp only [cStep, Context.mul_left, Context.ofPair_left,
              Context.ofCallRet_left, hp_val']
            · simp only [cStep, Context.mul_right, Context.ofPair_right,
              Context.ofCallRet_right]
              have hret_eq : [w[Classical.choose hpiv_x'.2.2]] = [w[y']] :=
                congrArg (fun k : Fin w.length => [w[k]]) hy'_eq
              rw [hret_eq, hq_val', hy'_val]
      refine ⟨?_, ?_⟩
      · rw [hofFn, List.append_assoc]
        dsimp only [stepElem]
        let elem : { f : (syntacticExtAlgebra V L).O //
            ∃ c : Context V, 0 < c.delta ∧ (syntacticHom V L).toFunO c = f } :=
          ⟨(syntacticHom V L).toFunO cStep, cStep, hcStep_d, rfl⟩
        have hstepV : VerifMem (vertPadPred V L)
            (List.replicate (x'.val - p.val - 1) none ++ [some elem]) := by
          simpa using VerifMem.cons (x'.val - p.val - 1) elem
            ⟨cStep, hcStep_len, hcStep_d, rfl⟩ VerifMem.nil
        exact hVpre.append hstepV
      · rw [hofFn, FreeMonoid.ofList_append, FreeMonoid.ofList_append,
          FreeMonoid.ofList_singleton, map_mul, map_mul,
          evalVertHom_replicate_none, mul_one, evalVertHom_of, hEpre, hctx_mul, map_mul]

/-- If `(x, x', y', y)` is a matched context whose inner word `w[x'+1..y'-1]` consists solely of
internal letters and all consecutive-pivot hills have nesting depth `≤ d`, then
`nestingDepth w[x..y] ≤ d + 1`. -/
theorem nestingDepth_le_of_pivot_hills {α : Type*} {V : VPAlphabet α} {d : ℕ}
    (w : List α) (x x' y' y : Fin w.length)
    (hxx' : x.val ≤ x'.val) (hx'y' : x'.val < y'.val) (hy'y : y'.val ≤ y.val)
    (hmxy : matchingRel V w x y) (hmx'y' : matchingRel V w x' y')
    (hinner : ∀ c ∈ (w.drop (x'.val + 1)).take (y'.val - x'.val - 1), V.IsInt c)
    (hhills : ∀ p q z z' : Fin w.length,
      x.val ≤ p.val → p.val < z.val → z.val ≤ x'.val →
      y'.val ≤ z'.val → z'.val < q.val → q.val ≤ y.val →
      matchingRel V w p q → matchingRel V w z z' →
      (∀ u : Fin w.length, p.val < u.val → u.val < z.val → ¬ IsPivotIn V w x x' y' y u) →
      ∀ (hwmL : WellMatched V ((w.drop (p.val + 1)).take (z.val - p.val - 1)))
        (hwmR : WellMatched V ((w.drop (z'.val + 1)).take (q.val - z'.val - 1))),
      nestingDepth ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩ ≤ d ∧
      nestingDepth ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ ≤ d) :
    nestingDepth ⟨(w.drop x.val).take (y.val - x.val + 1),
      wellMatched_slice_of_matchingRel hmxy⟩ ≤ d + 1 := by
  classical
  induction hlen : x'.val - x.val using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases hxeq : x.val = x'.val
    · have hxe : x = x' := Fin.ext hxeq
      subst hxe
      have hye : y = y' := matchingRel_unique_right hmxy hmx'y'
      subst hye
      have hEq : (⟨(w.drop x.val).take (y.val - x.val + 1),
            wellMatched_slice_of_matchingRel hmxy⟩ : WellMatchedWord V) =
          (Context.ofCallRet hmxy.2.1 hmxy.2.2.1).apply
            ⟨(w.drop (x.val + 1)).take (y.val - x.val - 1), hmxy.2.2.2⟩ :=
        WellMatchedWord.ext (by simp [Context.apply_val, slice_wrap_ub w hmxy.1])
      rw [hEq]
      have h0 := nestingDepth_eq_zero_of_all_int
        ⟨(w.drop (x.val + 1)).take (y.val - x.val - 1), hmxy.2.2.2⟩ hinner
      exact (nestingDepth_wrap_le_succ hmxy.2.1 hmxy.2.2.1 _).trans (by omega)
    · let S : Finset ℕ := (Finset.Ioc x.val x'.val).filter fun k =>
        ∃ hk : k < w.length, IsPivotIn V w x x' y' y ⟨k, hk⟩
      have hx'S : x'.val ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, x'.isLt, ⟨hxx', le_rfl, y', le_rfl, hy'y, hmx'y'⟩⟩
      let x₁Val := S.min' ⟨x'.val, hx'S⟩
      have hx₁S : x₁Val ∈ S := Finset.min'_mem S ⟨x'.val, hx'S⟩
      have hx₁_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx₁S).1
      obtain ⟨hx₁_lt, hx₁_piv⟩ := (Finset.mem_filter.mp hx₁S).2
      let x₁ : Fin w.length := ⟨x₁Val, hx₁_lt⟩
      have hx₁_def : x₁.val = S.min' ⟨x'.val, hx'S⟩ := rfl
      have hx_lt_x₁ : x.val < x₁.val := hx₁_ioc.1
      have hx₁_le_x' : x₁.val ≤ x'.val := hx₁_ioc.2
      obtain ⟨y₁, hy₁1, hy₁2, hmx₁y₁⟩ := hx₁_piv.2.2
      have hconsec : ∀ u : Fin w.length, x.val < u.val → u.val < x₁.val →
          ¬ IsPivotIn V w x x' y' y u := by
        intro u hxu hux₁ hpiv
        have huS : u.val ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hxu, by omega⟩, u.isLt, hpiv⟩
        have := Finset.min'_le S u.val huS
        omega
      obtain ⟨hy₁y, hwmL, hwmR⟩ := consecutive_pivots_hills_wellMatched hxx' hx'y' hy'y hmxy hmx'y'
        le_rfl hx_lt_x₁ hx₁_le_x' hmxy hmx₁y₁ hy'y le_rfl hy₁1 hy₁2 hconsec
      have hhill_bd := hhills x y x₁ y₁ le_rfl hx_lt_x₁ hx₁_le_x' hy₁1 hy₁y le_rfl
        hmxy hmx₁y₁ hconsec hwmL hwmR
      have hsub_ih : nestingDepth ⟨(w.drop x₁.val).take (y₁.val - x₁.val + 1),
          wellMatched_slice_of_matchingRel hmx₁y₁⟩ ≤ d + 1 := by
        refine ih (x'.val - x₁.val) (by omega) x₁ y₁ hx₁_le_x' hy₁1 hmx₁y₁ (fun p q z z'
            hp1 hpz hz2 hz'1 hz'q hq2 hmpq hmzz' hcons' hL hR => ?_) rfl
        refine hhills p q z z' (by omega) hpz hz2 hz'1 hz'q (by omega) hmpq hmzz' ?_ hL hR
        intro u hpu huz ⟨_, _, u', hu'1, hu'2, hmu⟩
        have hu'_le : u'.val ≤ y₁.val := by
          by_cases hux₁ : u = x₁
          · subst hux₁; rw [matchingRel_unique_right hmu hmx₁y₁]
          · exact le_of_lt (matchingRel_no_cross hmx₁y₁ hmu (by omega) (by omega))
        exact hcons' u hpu huz ⟨by omega, by omega, u', hu'1, hu'_le, hmu⟩
      have hEq_wrap : (⟨(w.drop x.val).take (y.val - x.val + 1),
            wellMatched_slice_of_matchingRel hmxy⟩ : WellMatchedWord V) =
          (Context.ofCallRet hmxy.2.1 hmxy.2.2.1).apply
            (⟨(w.drop (x.val + 1)).take (x₁.val - x.val - 1), hwmL⟩ *
              (Context.ofCallRet hmx₁y₁.2.1 hmx₁y₁.2.2.1).apply
                ⟨(w.drop (x₁.val + 1)).take (y₁.val - x₁.val - 1), hmx₁y₁.2.2.2⟩ *
              ⟨(w.drop (y₁.val + 1)).take (y.val - y₁.val - 1), hwmR⟩) := by
        apply WellMatchedWord.ext
        simp only [Context.ofCallRet_left, Context.ofCallRet_right, Context.apply_val,
          WellMatchedWord.mul_val]
        rw [slice_wrap_ub w hmxy.1, ← slice_wrap_ub w hmx₁y₁.1]
        congr 1; congr 1
        have h1 := slice_concat_ub w (a := x.val + 1) (b := y₁.val + 1) (c := y.val)
          (by have := hmx₁y₁.1; omega) hy₁y (le_of_lt y.isLt)
        have h2 := slice_concat_ub w (a := x.val + 1) (b := x₁.val) (c := y₁.val + 1)
          hx_lt_x₁ (by have := hmx₁y₁.1; omega) y₁.isLt
        rw [show y.val - (x.val + 1) = y.val - x.val - 1 by omega,
          show y.val - (y₁.val + 1) = y.val - y₁.val - 1 by omega] at h1
        rw [show x₁.val - (x.val + 1) = x₁.val - x.val - 1 by omega,
          show y₁.val + 1 - x₁.val = y₁.val - x₁.val + 1 by have := hmx₁y₁.1; omega] at h2
        rw [h1, h2]
      rw [hEq_wrap]
      have hEq1 : (Context.ofCallRet hmx₁y₁.2.1 hmx₁y₁.2.2.1).apply
            ⟨(w.drop (x₁.val + 1)).take (y₁.val - x₁.val - 1), hmx₁y₁.2.2.2⟩ =
          ⟨(w.drop x₁.val).take (y₁.val - x₁.val + 1),
            wellMatched_slice_of_matchingRel hmx₁y₁⟩ :=
        WellMatchedWord.ext (by
          simp only [Context.ofCallRet_left, Context.ofCallRet_right, Context.apply_val]
          exact (slice_wrap_ub w hmx₁y₁.1).symm)
      exact nestingDepth_wrap_hills_le hmxy.2.1 hmxy.2.2.1 hmx₁y₁.2.1 hmx₁y₁.2.2.1 _ _ _
        hhill_bd.1 hhill_bd.2 (by rw [hEq1]; exact hsub_ih)

/-- Every wrapped `WordStair` `t` whose interior hills have nesting depth `≤ d` and whose bottom
word is internal-only yields a matched inner pair `(x', y')` inside `(a, b)` such that
`w[x'+1..y'-1]` is internal-only and all consecutive-pivot hills of `(a, x', y', b)` have nesting
depth `≤ d`. -/
theorem stair_bottom_pivots {α : Type*} {V : VPAlphabet α} {d : ℕ}
    (w : List α) (t : WordStair V) (a b : Fin w.length) (hmab : matchingRel V w a b)
    (hht : 0 < t.height)
    (htto : t.toWord = ⟨(w.drop a.val).take (b.val - a.val + 1),
      wellMatched_slice_of_matchingRel hmab⟩)
    (ht_hills : ∀ j, 1 ≤ j → j < t.height →
      nestingDepth (t.hillLeft j) ≤ d ∧ nestingDepth (t.hillRight j) ≤ d)
    (ht_bot : ∀ c ∈ (t.suffix t.height).toWord.val, V.IsInt c)
    (ht_outer : t.hillLeft 0 = 1 ∧ t.hillRight 0 = 1) :
    ∃ x' y' : Fin w.length,
      a.val ≤ x'.val ∧ x'.val < y'.val ∧ y'.val ≤ b.val ∧
      matchingRel V w x' y' ∧
      (∀ c ∈ (w.drop (x'.val + 1)).take (y'.val - x'.val - 1), V.IsInt c) ∧
      (∀ p q z z' : Fin w.length,
        a.val ≤ p.val → p.val < z.val → z.val ≤ x'.val →
        y'.val ≤ z'.val → z'.val < q.val → q.val ≤ b.val →
        matchingRel V w p q → matchingRel V w z z' →
        (∀ u : Fin w.length, p.val < u.val → u.val < z.val → ¬ IsPivotIn V w a x' y' b u) →
        ∀ (hwmL : WellMatched V ((w.drop (p.val + 1)).take (z.val - p.val - 1)))
          (hwmR : WellMatched V ((w.drop (z'.val + 1)).take (q.val - z'.val - 1))),
        nestingDepth ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩ ≤ d ∧
        nestingDepth ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ ≤ d) := by
  induction h : t.height using Nat.strong_induction_on generalizing t a b with
  | ind n ih =>
    cases t with
    | base _ _ => simp at hht
    | step x0 y0 c1 c2 hc1 hc2 rest =>
      simp only [WordStair.hillLeft_step_zero,
        WordStair.hillRight_step_zero
          ] at ht_outer
      obtain ⟨rfl, rfl⟩ := ht_outer
      cases rest with
      | base w' hw' =>
        refine ⟨a, b, le_rfl, hmab.1, le_rfl, hmab, ?_, fun p _ z _ hp1 hpz hz2 => by omega⟩
        have hinner_eq : (w.drop (a.val + 1)).take (b.val - a.val - 1) = w'.val := by
          have h1 := congrArg WellMatchedWord.val htto
          simp only [WordStair.toWord_base, WordStair.toWord_step, Context.ofPair_left,
            Context.ofPair_right, Context.ofCallRet_left, Context.ofCallRet_right,
              Context.apply_val,
            slice_wrap_ub w hmab.1] at h1
          change [] ++ ([c1] ++ w'.val ++ [c2]) ++ [] = _ at h1
          simp only [List.nil_append, List.append_nil, List.singleton_append] at h1
          have h2 := congrArg List.tail h1
          simp only [List.cons_append, List.tail_cons] at h2
          have h3 := congrArg List.dropLast h2
          simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.append_nil] at h3
          exact h3.symm
        rw [hinner_eq]; exact hw'
      | step x1 y1 a1 b1 ha1 hb1 rest1 =>
        have hto_val : (w.drop a.val).take (b.val - a.val + 1) =
            [c1] ++ x1.val ++ [a1] ++ rest1.toWord.val ++ [b1] ++ y1.val ++ [c2] := by
          have h1 := congrArg WellMatchedWord.val htto
          simp only [WordStair.toWord_step, Context.ofPair_left, Context.ofPair_right,
            Context.ofCallRet_left, Context.ofCallRet_right, Context.apply_val] at h1
          change [] ++ ([c1] ++ (x1.val ++ ([a1] ++ rest1.toWord.val ++ [b1]) ++ y1.val) ++
            [c2]) ++ [] = _ at h1
          simpa [List.append_assoc] using h1.symm
        have hlen_ab : b.val - a.val + 1 =
            1 + x1.val.length + 1 + rest1.toWord.val.length + 1 + y1.val.length + 1 := by
          have := congrArg List.length hto_val; have hb_lt := b.isLt
          simp only [List.length_take, List.length_drop, List.length_append,
            List.length_singleton] at this; omega
        let a₁ : Fin w.length := ⟨a.val + 1 + x1.val.length, by have := b.isLt; omega⟩
        let b₁ : Fin w.length :=
          ⟨a.val + 1 + x1.val.length + 1 + rest1.toWord.val.length, by have := b.isLt; omega⟩
        have hget_ab : ∀ k (hk : k < b.val - a.val + 1),
            w[a.val + k]'(by have := b.isLt; omega) =
            ([c1] ++ x1.val ++ [a1] ++ rest1.toWord.val ++ [b1] ++ y1.val ++ [c2])[k]'(by
              simp; omega) := by
          intro k hk
          rw [← show ((w.drop a.val).take (b.val - a.val + 1))[k]'(by
              have := b.isLt; simp; omega) = w[a.val + k]'(by have := b.isLt; omega) from by
            rw [List.getElem_take, List.getElem_drop]]
          exact (fun {l₁ l₂ : List α} (heq : l₁ = l₂) (hl : k < l₁.length) =>
            show l₁[k]'hl = l₂[k]'(heq ▸ hl) from by subst heq; rfl) hto_val _
        have hslice_ab : ∀ p1 p2, p1 ≤ p2 → p2 ≤ b.val - a.val + 1 →
            (w.drop (a.val + p1)).take (p2 - p1) =
            (([c1] ++ x1.val ++ [a1] ++ rest1.toWord.val ++ [b1] ++ y1.val ++ [c2]).drop
              p1).take (p2 - p1) := by
          intro p1 p2 hp12 hp2; rw [← hto_val]; have := b.isLt
          refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
          simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
        have hma₁b₁ : matchingRel V w a₁ b₁ := by
          have hget_eq : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (hl : k₁ < w.length),
              w[k₁]'hl = w[k₂]'(hk ▸ hl) := fun hk _ => by subst hk; rfl
          refine ⟨by dsimp only [a₁, b₁]; omega, ?_, ?_, ?_⟩
          · have h1 := hget_ab (1 + x1.val.length) (by omega)
            have ha₁_val : w[a₁] = a1 := by
              change w[a.val + 1 + x1.val.length]'(by have := b.isLt; omega) = a1
              rw [hget_eq (show a.val + 1 + x1.val.length = a.val + (1 + x1.val.length) by omega),
                h1]
              have hmid : ([c1] ++ x1.val ++ [a1] ++ rest1.toWord.val ++ [b1] ++ y1.val ++ [c2]) =
                  ([c1] ++ x1.val) ++ [a1] ++ (rest1.toWord.val ++ [b1] ++ y1.val ++ [c2]) := by
                simp only [List.append_assoc]
              have hcongr : ∀ {l₁ l₂ : List α} (heq : l₁ = l₂) {k : ℕ} (hl : k < l₁.length),
                  l₁[k]'hl = l₂[k]'(heq ▸ hl) := by rintro l₁ l₂ rfl _ _; rfl
              rw [hcongr hmid _, List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp)]
              simp
            rwa [ha₁_val]
          · have h1 := hget_ab (1 + x1.val.length + 1 + rest1.toWord.val.length) (by omega)
            have hb₁_val : w[b₁] = b1 := by
              change w[a.val + 1 + x1.val.length + 1 + rest1.toWord.val.length]'(by
                have := b.isLt; omega) = b1
              rw [hget_eq (show a.val + 1 + x1.val.length + 1 + rest1.toWord.val.length =
                  a.val + (1 + x1.val.length + 1 + rest1.toWord.val.length) by omega), h1]
              have hmid : ([c1] ++ x1.val ++ [a1] ++ rest1.toWord.val ++ [b1] ++ y1.val ++ [c2]) =
                  ([c1] ++ x1.val ++ [a1] ++ rest1.toWord.val) ++ [b1] ++ (y1.val ++ [c2]) := by
                simp only [List.append_assoc]
              have hcongr : ∀ {l₁ l₂ : List α} (heq : l₁ = l₂) {k : ℕ} (hl : k < l₁.length),
                  l₁[k]'hl = l₂[k]'(heq ▸ hl) := by rintro l₁ l₂ rfl _ _; rfl
              rw [hcongr hmid _, List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]; simp
            rwa [hb₁_val]
          · have h1 := hslice_ab (1 + x1.val.length + 1)
              (1 + x1.val.length + 1 + rest1.toWord.val.length) (by omega) (by omega)
            have hmid : ([c1] ++ x1.val ++ [a1] ++ rest1.toWord.val ++ [b1] ++ y1.val ++ [c2]) =
                ([c1] ++ x1.val ++ [a1]) ++ (rest1.toWord.val ++ ([b1] ++ y1.val ++ [c2])) := by
              simp only [List.append_assoc]
            rw [hmid, List.drop_left' (by simp; omega),
              show 1 + x1.val.length + 1 + rest1.toWord.val.length -
                (1 + x1.val.length + 1) = rest1.toWord.val.length by omega,
              List.take_left] at h1
            rw [show (w.drop (a₁.val + 1)).take (b₁.val - a₁.val - 1) =
              (w.drop (a.val + (1 + x1.val.length + 1))).take rest1.toWord.val.length from by
                dsimp only [a₁, b₁]
                rw [show a.val + 1 + x1.val.length + 1 = a.val + (1 + x1.val.length + 1) by omega]
                congr 1; omega, h1]
            exact rest1.toWord.prop
        have hx1_eq : (w.drop (a.val + 1)).take (a₁.val - a.val - 1) = x1.val := by
          have h1 := hslice_ab 1 (1 + x1.val.length) (by omega) (by omega)
          have hmid : ([c1] ++ x1.val ++ [a1] ++ rest1.toWord.val ++ [b1] ++ y1.val ++ [c2]) =
              [c1] ++ (x1.val ++ ([a1] ++ rest1.toWord.val ++ [b1] ++ y1.val ++ [c2])) := by
            simp only [List.append_assoc]
          rw [hmid, List.drop_left' (by simp), show 1 + x1.val.length - 1 = x1.val.length by omega,
            List.take_left] at h1
          simpa only [a₁, show a.val + 1 + x1.val.length - a.val - 1 = x1.val.length by omega]
            using h1
        have hy1_eq : (w.drop (b₁.val + 1)).take (b.val - b₁.val - 1) = y1.val := by
          have h1 := hslice_ab (1 + x1.val.length + 1 + rest1.toWord.val.length + 1)
            (1 + x1.val.length + 1 + rest1.toWord.val.length + 1 + y1.val.length)
            (by omega) (by omega)
          have hmid : ([c1] ++ x1.val ++ [a1] ++ rest1.toWord.val ++ [b1] ++ y1.val ++ [c2]) =
              ([c1] ++ x1.val ++ [a1] ++ rest1.toWord.val ++ [b1]) ++ (y1.val ++ [c2]) := by
            simp only [List.append_assoc]
          rw [hmid, List.drop_left' (by simp; omega),
            show 1 + x1.val.length + 1 + rest1.toWord.val.length + 1 + y1.val.length -
              (1 + x1.val.length + 1 + rest1.toWord.val.length + 1) = y1.val.length by omega,
            List.take_left] at h1
          rw [show (w.drop (b₁.val + 1)).take (b.val - b₁.val - 1) =
              (w.drop (a.val + (1 + x1.val.length + 1 + rest1.toWord.val.length + 1))).take
                y1.val.length from by
              dsimp only [b₁]
              rw [show a.val + 1 + x1.val.length + 1 + rest1.toWord.val.length + 1 =
                a.val + (1 + x1.val.length + 1 + rest1.toWord.val.length + 1) by omega]
              congr 1; omega, h1]
        let t1 : WordStair V := .step 1 1 a1 b1 ha1 hb1 rest1
        have ht1_to : t1.toWord = ⟨(w.drop a₁.val).take (b₁.val - a₁.val + 1),
            wellMatched_slice_of_matchingRel hma₁b₁⟩ := by
          apply WellMatchedWord.ext
          simp only [t1, WordStair.toWord_step, Context.ofPair_left, Context.ofPair_right,
            Context.ofCallRet_left, Context.ofCallRet_right, Context.apply_val]
          change [] ++ ([a1] ++ rest1.toWord.val ++ [b1]) ++ [] = _
          simp only [List.nil_append, List.append_nil]
          have h1 := hslice_ab (1 + x1.val.length)
            (1 + x1.val.length + 1 + rest1.toWord.val.length + 1) (by omega) (by omega)
          have hmid : ([c1] ++ x1.val ++ [a1] ++ rest1.toWord.val ++ [b1] ++ y1.val ++ [c2]) =
              ([c1] ++ x1.val) ++ (([a1] ++ rest1.toWord.val ++ [b1]) ++ (y1.val ++ [c2])) := by
            simp only [List.append_assoc]
          rw [hmid, List.drop_left' (by simp; omega),
            show 1 + x1.val.length + 1 + rest1.toWord.val.length + 1 - (1 + x1.val.length) =
              ([a1] ++ rest1.toWord.val ++ [b1]).length by simp; omega,
            List.take_left] at h1
          have hsub : (w.drop a₁.val).take (b₁.val - a₁.val + 1) =
              (w.drop (a.val + (1 + x1.val.length))).take
                ([a1] ++ rest1.toWord.val ++ [b1]).length := by
            dsimp only [a₁, b₁]
            rw [show a.val + 1 + x1.val.length = a.val + (1 + x1.val.length) by omega]
            congr 1; simp; omega
          rw [hsub, h1]
        have ht1_ht : t1.height < n := by simp only [t1, WordStair.height_step] at h ⊢; omega
        have ht1_hills : ∀ j, 1 ≤ j → j < t1.height →
            nestingDepth (t1.hillLeft j) ≤ d ∧ nestingDepth (t1.hillRight j) ≤ d := by
          intro j hj1 hjlt
          cases j with
          | zero => omega
          | succ j =>
            have h1 := ht_hills (j + 2) (by omega)
              (by simp only [t1, WordStair.height_step] at hjlt ⊢; omega)
            simpa only [t1, WordStair.hillLeft_step_succ, WordStair.hillRight_step_succ] using h1
        have ht1_bot : ∀ c ∈ (t1.suffix t1.height).toWord.val, V.IsInt c := by
          simpa only [t1, WordStair.height_step, Nat.one_add, WordStair.suffix_step_succ]
            using ht_bot
        obtain ⟨x', y', ha₁x', hx'y', hy'b₁, hmx'y', hinner', hhills'⟩ :=
          ih t1.height ht1_ht t1 a₁ b₁ hma₁b₁ (by simp [t1]) ht1_to ht1_hills
            ht1_bot ⟨rfl, rfl⟩ rfl
        have ha_lt_a₁ : a.val < a₁.val := by dsimp only [a₁]; omega
        have hb₁_lt_b : b₁.val < b.val := by dsimp only [b₁]; omega
        have hno_piv_gap : ∀ u : Fin w.length, a.val < u.val → u.val < a₁.val →
            ¬ IsPivotIn V w a x' y' b u := by
          intro u hau hua₁ ⟨_, _, u', hu'1, _, hmu⟩
          have hwm_gap : WellMatched V ((w.drop (a.val + 1)).take (a₁.val - a.val - 1)) :=
            hx1_eq ▸ x1.prop
          let lo : Fin w.length := ⟨a.val + 1, by omega⟩
          let hi : Fin w.length := ⟨a₁.val - 1, by omega⟩
          have hwm_lo : WellMatched V ((w.drop lo.val).take (hi.val - lo.val + 1)) := by
            rw [show (w.drop lo.val).take (hi.val - lo.val + 1) =
              (w.drop (a.val + 1)).take (a₁.val - a.val - 1) from
                by dsimp only [lo, hi]; congr 1; omega]
            exact hwm_gap
          obtain ⟨u'', _, hu''2, hmu''⟩ :=
            (wellMatched_slice_matchingRel_partners (by dsimp only [lo, hi]; omega) hwm_lo).1 u
              (by dsimp only [lo]; omega) (by dsimp only [hi]; omega) hmu.2.1
          have heq := matchingRel_unique_right hmu hmu''
          rw [heq] at hu'1; dsimp only [hi] at hu''2; omega
        have ha₁_piv : IsPivotIn V w a x' y' b a₁ :=
          ⟨le_of_lt ha_lt_a₁, ha₁x', b₁, hy'b₁, le_of_lt hb₁_lt_b, hma₁b₁⟩
        refine ⟨x', y', by omega, hx'y', by omega, hmx'y', hinner',
          fun p q z z' hp1 hpz hz2 hz'1 hz'q hq2 hmpq hmzz' hcons hwmL hwmR => ?_⟩
        by_cases hpa : p = a
        · subst p
          have hza₁ : z = a₁ := by
            by_contra hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · exact hno_piv_gap z hpz hlt ⟨le_of_lt hpz, hz2, z', hz'1, by omega, hmzz'⟩
            · exact hcons a₁ ha_lt_a₁ hgt ha₁_piv
          subst z
          have hqb : q = b := matchingRel_unique_right hmpq hmab
          have hz'b₁ : z' = b₁ := matchingRel_unique_right hmzz' hma₁b₁
          subst q; subst z'
          have h1 := ht_hills 1 le_rfl (by simp)
          simp only [WordStair.hillLeft_step_succ, WordStair.hillLeft_step_zero,
            WordStair.hillRight_step_succ, WordStair.hillRight_step_zero] at h1
          have hEqL : (⟨(w.drop (a.val + 1)).take (a₁.val - a.val - 1), hwmL⟩ :
              WellMatchedWord V) = x1 := WellMatchedWord.ext hx1_eq
          have hEqR : (⟨(w.drop (b₁.val + 1)).take (b.val - b₁.val - 1), hwmR⟩ :
              WellMatchedWord V) = y1 := WellMatchedWord.ext hy1_eq
          rw [hEqL, hEqR]; exact h1
        · have hap : a.val < p.val := by have := Fin.val_ne_of_ne hpa; omega
          have ha₁p : a₁.val ≤ p.val := by
            by_contra hlt
            exact hno_piv_gap p hap (by omega) ⟨hp1, by omega, q, by omega, hq2, hmpq⟩
          have hqb₁ : q.val ≤ b₁.val := by
            by_cases hpa₁ : p = a₁
            · subst hpa₁; rw [matchingRel_unique_right hmpq hma₁b₁]
            · exact le_of_lt (matchingRel_no_cross hma₁b₁ hmpq
                (by have := Fin.val_ne_of_ne hpa₁; omega) (by omega))
          refine hhills' p q z z' ha₁p hpz hz2 hz'1 hz'q hqb₁ hmpq hmzz' ?_ hwmL hwmR
          intro u hpu huz ⟨hu1, hu2, u', hu'1, hu'2, hmu⟩
          exact hcons u hpu huz ⟨by omega, hu2, u', hu'1, by omega, hmu⟩

end Papers.arxiv_2302_13116
