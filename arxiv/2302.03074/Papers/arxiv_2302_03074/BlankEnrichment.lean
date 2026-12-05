module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Bhaskar, Jane Chandlee, Adam
   Jardine, "Rational functions via recursive schemes", arXiv:2302.03074,
   https://arxiv.org/abs/2302.03074. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03074.Composition
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Blank Enrichment and General Composition of BMRS Interpretations

This module formalizes Sections 6.2–6.3 and Section 7 (`def:comp`, `thm:comp`) of Bhaskar,
Chandlee, and Jardine, *"Rational functions via recursive schemes"* (`arXiv:2302.03074`):

- Non-blank index maps `starIdx` (`x⋆`), `succNonBlank` (`x^S`), and `predNonBlank` (`x^P`).
- Source-note counterexample to the literal `maxc` equations (lines 797–798) and verified
  repaired `maxc` / `minc` schemes satisfying Remark `rem:properties of blanked out string`.
- Source-note counterexample to the unguarded `def:T star` equations (lines 831–833),
  showing divergence on trailing blanks for literal Theorem `thm:correctness of star transf`
  and Lemma 5 (`π_b` strict).
- Guarded star transformation (`starTerm`, `starBMRS`) and Theorem
  `thm:correctness of star transf` (`eval_starBMRS_of_eval`, `eval_starBMRS_succ_of_eval`,
  `eval_starBMRS_pred_of_eval`).
- Blank enrichment (`blankEnrich`, `π_b`), Lemma 5 (`blankEnrich_strict`), and
  Theorem `thm:correctnes of pi_b` (`deleteBlanks_transduction_blankEnrich`).
- General composition `comp` (`def:comp`) and Theorem `thm:comp` (`transduction_comp`).
-/

public section

namespace Papers.arxiv_2302_03074

/-! ## Non-blank index maps (`x⋆`, `x^S`, `x^P`) -/

/-- Number of non-blank characters strictly before position `k` in `s : List (Option β)`. -/
def nonBlankBefore {β : Type*} (s : List (Option β)) (k : ℕ) : ℕ :=
  (deleteBlanks (s.take k)).length

theorem nonBlankBefore_zero {β : Type*} (s : List (Option β)) :
    nonBlankBefore s 0 = 0 := by
  simp [nonBlankBefore, deleteBlanks_nil]

theorem nonBlankBefore_length {β : Type*} (s : List (Option β)) :
    nonBlankBefore s s.length = (deleteBlanks s).length := by
  simp [nonBlankBefore]

theorem nonBlankBefore_succ_of_none {β : Type*} {s : List (Option β)} {k : ℕ}
    (hk : k < s.length) (h : s[k]'hk = none) :
    nonBlankBefore s (k + 1) = nonBlankBefore s k := by
  unfold nonBlankBefore
  rw [List.take_add_one, List.getElem?_eq_getElem hk, h, Option.toList_some,
    deleteBlanks_append, deleteBlanks_cons_none, deleteBlanks_nil, List.append_nil]

theorem nonBlankBefore_succ_of_some {β : Type*} {s : List (Option β)} {k : ℕ}
    (hk : k < s.length) {γ : β} (h : s[k]'hk = some γ) :
    nonBlankBefore s (k + 1) = nonBlankBefore s k + 1 := by
  unfold nonBlankBefore
  rw [List.take_add_one, List.getElem?_eq_getElem hk, h, Option.toList_some,
    deleteBlanks_append, deleteBlanks_cons_some, deleteBlanks_nil, List.length_append]
  rfl

theorem nonBlankBefore_mono {β : Type*} (s : List (Option β)) {i j : ℕ} (hij : i ≤ j) :
    nonBlankBefore s i ≤ nonBlankBefore s j := by
  have htake : s.take j = s.take i ++ (s.drop i).take (j - i) := by
    have : j = i + (j - i) := (Nat.add_sub_of_le hij).symm
    conv_lhs => rw [this]
    exact List.take_add
  unfold nonBlankBefore
  rw [htake, deleteBlanks_append, List.length_append]
  exact Nat.le_add_right _ _

theorem nonBlankBefore_le_length {β : Type*} (s : List (Option β)) (k : ℕ) :
    nonBlankBefore s k ≤ (deleteBlanks s).length := by
  by_cases h : k ≤ s.length
  · simpa only [nonBlankBefore_length] using nonBlankBefore_mono s h
  · unfold nonBlankBefore
    rw [List.take_of_length_le (by omega)]

theorem nonBlankBefore_lt_of_some {β : Type*} {s : List (Option β)} {x : Fin s.length}
    {γ : β} (h : s[x.val]'x.isLt = some γ) :
    nonBlankBefore s x.val < (deleteBlanks s).length := by
  have h1 := nonBlankBefore_succ_of_some x.isLt h
  have h2 := nonBlankBefore_le_length s (x.val + 1)
  omega

/-- The map `x ↦ x⋆` from non-blank indices of `s` to indices of `d(s)` (Definition 15). -/
def starIdx {β : Type*} (s : List (Option β)) (x : Fin s.length)
    (hx : (s[x.val]'x.isLt).isSome) : Fin (deleteBlanks s).length :=
  ⟨nonBlankBefore s x.val, by
    cases h : s[x.val]'x.isLt with
    | none => simp [h] at hx
    | some γ => exact nonBlankBefore_lt_of_some h⟩

theorem starIdx_val {β : Type*} (s : List (Option β)) (x : Fin s.length)
    (hx : (s[x.val]'x.isLt).isSome) :
    (starIdx s x hx).val = nonBlankBefore s x.val := by rfl

/-- Remark 1(1): for any non-blank index `x` of `s`, `s[x] = some γ ↔ (d s)[x⋆] = γ`. -/
theorem getElem_deleteBlanks_starIdx {β : Type*} {s : List (Option β)} {x : Fin s.length}
    {γ : β} (h : s[x.val]'x.isLt = some γ) :
    (deleteBlanks s)[(starIdx s x (by simp [h])).val]'(starIdx s x (by simp [h])).isLt = γ := by
  have hsplit : s = s.take x.val ++ some γ :: s.drop (x.val + 1) := by
    have h1 : s = s.take x.val ++ s.drop x.val := (List.take_append_drop x.val s).symm
    have h2 : s.drop x.val = (s[x.val]'x.isLt) :: s.drop (x.val + 1) :=
      List.drop_eq_getElem_cons x.isLt
    rw [h] at h2
    rw [← h2]
    exact h1
  have hdb : deleteBlanks s =
      deleteBlanks (s.take x.val) ++ γ :: deleteBlanks (s.drop (x.val + 1)) := by
    conv_lhs => rw [hsplit]
    rw [deleteBlanks_append, deleteBlanks_cons_some]
  simp only [starIdx_val, nonBlankBefore]
  have hidx : (deleteBlanks (s.take x.val)).length < (deleteBlanks s).length :=
    nonBlankBefore_lt_of_some h
  have hget : (deleteBlanks (s.take x.val) ++ γ :: deleteBlanks (s.drop (x.val + 1)))[
      (deleteBlanks (s.take x.val)).length]'(by rw [← hdb]; exact hidx) = γ := by
    rw [List.getElem_append_right le_rfl]
    simp
  simpa only [hdb] using hget

theorem deleteBlanks_drop_eq_nil_iff {β : Type*} {s : List (Option β)} {k : ℕ} :
    deleteBlanks (s.drop k) = [] ↔ ∀ (i : Fin s.length), k ≤ i.val → s[i.val]'i.isLt = none := by
  induction s generalizing k with
  | nil =>
      simp [deleteBlanks_nil]
  | cons o s ih =>
      cases k with
      | zero =>
          cases o with
          | none =>
              simp only [List.drop_zero, deleteBlanks_cons_none]
              have ih0 := ih (k := 0)
              simp only [List.drop_zero] at ih0
              rw [ih0]
              constructor
              · intro h i _
                cases i using Fin.cases with
                | zero => rfl
                | succ j => exact h j (Nat.zero_le _)
              · intro h j _
                exact h j.succ (Nat.zero_le _)
          | some γ =>
              simp only [List.drop_zero, deleteBlanks_cons_some, reduceCtorEq, false_iff]
              intro h
              have h0 := h ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_le _)
              simp at h0
      | succ k' =>
          simp only [List.drop_succ_cons, ih]
          constructor
          · intro h i hi
            cases i using Fin.cases with
            | zero => simp at hi
            | succ j => exact h j (Nat.le_of_succ_le_succ hi)
          · intro h j hj
            exact h j.succ (Nat.succ_le_succ hj)

theorem nonBlankBefore_eq_length_iff {β : Type*} {s : List (Option β)} {k : ℕ} :
    nonBlankBefore s k = (deleteBlanks s).length ↔
      ∀ (i : Fin s.length), k ≤ i.val → s[i.val]'i.isLt = none := by
  have hsplit : deleteBlanks s = deleteBlanks (s.take k) ++ deleteBlanks (s.drop k) := by
    rw [← deleteBlanks_append, List.take_append_drop]
  have hlen : (deleteBlanks s).length = nonBlankBefore s k + (deleteBlanks (s.drop k)).length := by
    rw [hsplit, List.length_append, nonBlankBefore]
  rw [← deleteBlanks_drop_eq_nil_iff, ← List.length_eq_zero_iff]
  omega

theorem nonBlankBefore_eq_zero_iff {β : Type*} {s : List (Option β)} {k : ℕ} :
    nonBlankBefore s k = 0 ↔ ∀ (i : Fin s.length), i.val < k → s[i.val]'i.isLt = none := by
  unfold nonBlankBefore
  rw [List.length_eq_zero_iff]
  induction s generalizing k with
  | nil => simp [deleteBlanks_nil]
  | cons o s ih =>
      cases k with
      | zero =>
          simp [deleteBlanks_nil]
      | succ k' =>
          cases o with
          | none =>
              simp only [List.take_succ_cons, deleteBlanks_cons_none, ih]
              constructor
              · intro h i hi
                cases i using Fin.cases with
                | zero => rfl
                | succ j => exact h j (Nat.lt_of_succ_lt_succ hi)
              · intro h j hj
                exact h j.succ (Nat.succ_lt_succ hj)
          | some γ =>
              simp only [List.take_succ_cons, deleteBlanks_cons_some, reduceCtorEq, false_iff]
              intro h
              have h0 := h ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_lt_succ _)
              simp at h0

/-- The partial map `x ↦ x^S` from indices of `s` to indices of `d(s)` (Definition 15):
returns `y⋆` for the least non-blank `y ≥ x`, or `none` if none exists. -/
def succNonBlank {β : Type*} (s : List (Option β)) (x : Fin s.length) :
    Option (Fin (deleteBlanks s).length) :=
  if h : nonBlankBefore s x.val < (deleteBlanks s).length then
    some ⟨nonBlankBefore s x.val, h⟩
  else
    none

/-- The partial map `x ↦ x^P` from indices of `s` to indices of `d(s)` (Definition 15):
returns `z⋆` for the greatest non-blank `z ≤ x`, or `none` if none exists. -/
def predNonBlank {β : Type*} (s : List (Option β)) (x : Fin s.length) :
    Option (Fin (deleteBlanks s).length) :=
  if h : 0 < nonBlankBefore s (x.val + 1) then
    some ⟨nonBlankBefore s (x.val + 1) - 1,
      Nat.lt_of_lt_of_le (Nat.sub_lt h Nat.one_pos) (nonBlankBefore_le_length s (x.val + 1))⟩
  else
    none

/-- Remark 1(6): for any non-blank index `x`, `x^S = some x⋆` and `x^P = some x⋆`. -/
theorem succNonBlank_of_some {β : Type*} {s : List (Option β)} {x : Fin s.length}
    {γ : β} (h : s[x.val]'x.isLt = some γ) :
    succNonBlank s x = some (starIdx s x (by simp [h])) := by
  have hlt := nonBlankBefore_lt_of_some h
  simp only [succNonBlank, hlt, ↓reduceDIte, starIdx]

theorem predNonBlank_of_some {β : Type*} {s : List (Option β)} {x : Fin s.length}
    {γ : β} (h : s[x.val]'x.isLt = some γ) :
    predNonBlank s x = some (starIdx s x (by simp [h])) := by
  have hsucc := nonBlankBefore_succ_of_some x.isLt h
  have hpos : 0 < nonBlankBefore s (x.val + 1) := by omega
  simp only [predNonBlank, hpos, ↓reduceDIte, Option.some.injEq]
  ext
  simp only [starIdx_val]
  omega

/-- Remark 1 (blank-index right-shift): if `x` is blank, `(S x)^S = x^S`. -/
theorem succNonBlank_strSucc_of_none {β : Type*} {s : List (Option β)} {x : Fin s.length}
    (h : s[x.val]'x.isLt = none) :
    succNonBlank s (strSucc s x) = succNonBlank s x := by
  by_cases hlt : x.val + 1 < s.length
  · rw [strSucc_eq_of_lt hlt]
    simp only [succNonBlank, nonBlankBefore_succ_of_none x.isLt h]
  · rw [strSucc_eq_self (by have := x.isLt; omega)]

/-- Remark 1 (blank-index left-shift): if `x` is blank, `(P x)^P = x^P`. -/
theorem predNonBlank_strPred_of_none {β : Type*} {s : List (Option β)} {x : Fin s.length}
    (h : s[x.val]'x.isLt = none) :
    predNonBlank s (strPred s x) = predNonBlank s x := by
  by_cases hpos : 0 < x.val
  · have hsub : (strPred s x).val + 1 = x.val := by
      simp only [strPred_val]; omega
    have hnb : nonBlankBefore s (x.val + 1) = nonBlankBefore s x.val :=
      nonBlankBefore_succ_of_none x.isLt h
    simp only [predNonBlank, hsub, hnb]
  · rw [strPred_eq_self (by omega)]

/-- Repaired Remark 1(7) for `S`: for a non-blank index `x` with `¬ max(x⋆)`,
`(S x)^S = some (S (x⋆))`. -/
theorem succNonBlank_strSucc_of_some {β : Type*} {s : List (Option β)} {x : Fin s.length}
    {γ : β} (h : s[x.val]'x.isLt = some γ)
    (hnotmax : strMax (deleteBlanks s) (starIdx s x (by simp [h])) = false) :
    succNonBlank s (strSucc s x) =
      some (strSucc (deleteBlanks s) (starIdx s x (by simp [h]))) := by
  have hlt_db : nonBlankBefore s x.val + 1 < (deleteBlanks s).length :=
    strMax_eq_false_iff.mp hnotmax
  have hsucc_nb : nonBlankBefore s (x.val + 1) = nonBlankBefore s x.val + 1 :=
    nonBlankBefore_succ_of_some x.isLt h
  have hx_lt : x.val + 1 < s.length := by
    by_contra hge
    have heq : x.val + 1 = s.length := by have := x.isLt; omega
    have hfull : nonBlankBefore s (x.val + 1) = (deleteBlanks s).length := by
      rw [heq, nonBlankBefore_length]
    omega
  rw [strSucc_eq_of_lt hx_lt]
  have hcond : nonBlankBefore s (x.val + 1) < (deleteBlanks s).length := by omega
  simp only [succNonBlank, hcond, ↓reduceDIte, Option.some.injEq]
  ext
  simp only [strSucc_val, starIdx_val, hlt_db, ↓reduceIte, hsucc_nb]

/-- Repaired Remark 1(7) for `P`: for a non-blank index `x` with `¬ min(x⋆)`,
`(P x)^P = some (P (x⋆))`. -/
theorem predNonBlank_strPred_of_some {β : Type*} {s : List (Option β)} {x : Fin s.length}
    {γ : β} (h : s[x.val]'x.isLt = some γ)
    (hnotmin : strMin (deleteBlanks s) (starIdx s x (by simp [h])) = false) :
    predNonBlank s (strPred s x) =
      some (strPred (deleteBlanks s) (starIdx s x (by simp [h]))) := by
  have hpos_db : 0 < nonBlankBefore s x.val := strMin_eq_false_iff.mp hnotmin
  have hx_pos : 0 < x.val := by
    by_contra h0
    have hx0 : x.val = 0 := by omega
    rw [hx0, nonBlankBefore_zero] at hpos_db
    omega
  have hsub : (strPred s x).val + 1 = x.val := by
    simp only [strPred_val]; omega
  simp only [predNonBlank, hsub, hpos_db, ↓reduceDIte, Option.some.injEq]
  ext
  simp only [strPred_val, starIdx_val]

/-! ## Source note: Counterexample to literal `maxc` (lines 797–798) and repaired `maxc`/`minc` -/

/-- Function-name tags for `maxc`, `minc`, and their tail-recursive helpers. -/
inductive MaxMinTag : Type
  | maxc
  | maxAux
  | minc
  | minAux
  deriving DecidableEq

instance instFintypeMaxMinTag : Fintype MaxMinTag where
  elems := {.maxc, .maxAux, .minc, .minAux}
  complete x := by cases x <;> simp

/-- Literal `maxc` BMRS from lines 797–798 of `main.tex` (with flipped `□` branches). -/
def literalMaxcBMRS (β : Type*) : HeadlessBMRS (Option β) MaxMinTag where
  defs
    | .maxc => .ite (.char none .var) (.call .maxAux .var) .ff
    | .maxAux =>
        .ite (.isMax .var) .tt (.ite (.char none (.succ .var)) .ff (.call .maxAux (.succ .var)))
    | .minc => .ff
    | .minAux => .ff

/-- Counterexample showing the literal `maxc` formula (lines 797–798) fails Remark 1(2)
on `s = [some (), none]` (`a□`) at non-blank index `x = 0`:
`d(s) ⊨ max(0⋆)` is true, yet `literalMaxcBMRS` evaluates `maxc(0)` to `false`. -/
theorem literalMaxc_counterexample :
    let s : List (Option Unit) := [some (), none]
    let x0 : Fin s.length := ⟨0, by decide⟩
    strMax (deleteBlanks s) (starIdx s x0 (by decide)) = true ∧
      (literalMaxcBMRS Unit).Eval s x0 (.call .maxc .var) false := by
  refine ⟨?_, ?_⟩
  · rw [strMax_eq_true_iff, starIdx_val, nonBlankBefore_zero,
      deleteBlanks_cons_some, deleteBlanks_cons_none, deleteBlanks_nil]
    rfl
  · exact .call (.var _) (.iteFalse (.charFalse (.var _) (by decide)) (.ff _))

/-- Repaired defining terms for `maxc`, `maxAux`, `minc`, `minAux` over any `Option β`. -/
def maxMinDef {β : Type*} : MaxMinTag → Term (Option β) MaxMinTag .bool
  | .maxc => .ite (.char none .var) .ff (.call .maxAux .var)
  | .maxAux => .ite (.isMax .var) .tt
      (.ite (.char none (.succ .var)) (.call .maxAux (.succ .var)) .ff)
  | .minc => .ite (.char none .var) .ff (.call .minAux .var)
  | .minAux => .ite (.isMin .var) .tt
      (.ite (.char none (.pred .var)) (.call .minAux (.pred .var)) .ff)

/-- Standalone headless BMRS defining repaired `maxc` and `minc`. -/
def maxMinBMRS (β : Type*) : HeadlessBMRS (Option β) MaxMinTag where
  defs := maxMinDef

private theorem eval_maxAux_iff {β : Type*} (s : List (Option β)) (x : Fin s.length) :
    (∀ y : Fin s.length, x.val < y.val → s[y.val]'y.isLt = none) →
      (maxMinBMRS β).Eval s x (.call .maxAux .var) true := by
  -- Induct on `d = s.length - 1 - x.val`
  have haux : ∀ d (x : Fin s.length), s.length - 1 - x.val = d →
      (∀ y : Fin s.length, x.val < y.val → s[y.val]'y.isLt = none) →
      (maxMinBMRS β).Eval s x (.call .maxAux .var) true := by
    intro d
    induction d with
    | zero =>
        intro x hx _
        have hmax : strMax s x = true := by
          rw [strMax_eq_true_iff]; have := x.isLt; omega
        exact .call (.var x) (.iteTrue (hmax ▸ .isMax (.var x)) (.tt x))
    | succ d ih =>
        intro x hx hall
        have hxlt : x.val + 1 < s.length := by have := x.isLt; omega
        have hmax : strMax s x = false := strMax_eq_false_iff.mpr hxlt
        have hnone : s[(strSucc s x).val]'(strSucc s x).isLt = none := by
          apply hall
          rw [strSucc_eq_of_lt hxlt]
          exact Nat.lt_succ_self _
        have hnext : (maxMinBMRS β).Eval s (strSucc s x) (.call .maxAux .var) true := by
          refine ih (strSucc s x) ?_ ?_
          · rw [strSucc_eq_of_lt hxlt]; dsimp; omega
          · intro y hy
            apply hall
            rw [strSucc_eq_of_lt hxlt] at hy
            exact Nat.lt_trans (Nat.lt_succ_self _) hy
        cases hnext with
        | call hv hb =>
            cases hv
            exact .call (.var x) (.iteFalse (hmax ▸ .isMax (.var x))
              (.iteTrue (.charTrue (.succ (.var x)) hnone) (.call (.succ (.var x)) hb)))
  exact haux (s.length - 1 - x.val) x rfl

private theorem eval_maxAux_false_of_exists {β : Type*} (s : List (Option β)) (x : Fin s.length) :
    (∃ y : Fin s.length, x.val < y.val ∧ s[y.val]'y.isLt ≠ none) →
      (maxMinBMRS β).Eval s x (.call .maxAux .var) false := by
  have haux : ∀ d (x : Fin s.length), s.length - 1 - x.val = d →
      (∃ y : Fin s.length, x.val < y.val ∧ s[y.val]'y.isLt ≠ none) →
      (maxMinBMRS β).Eval s x (.call .maxAux .var) false := by
    intro d
    induction d with
    | zero =>
        intro x hx ⟨y, hxy, _⟩
        have := y.isLt
        omega
    | succ d ih =>
        intro x hx ⟨y, hxy, hyne⟩
        have hxlt : x.val + 1 < s.length := by have := x.isLt; omega
        have hmax : strMax s x = false := strMax_eq_false_iff.mpr hxlt
        by_cases hsuc : s[(strSucc s x).val]'(strSucc s x).isLt = none
        · have hnext : (maxMinBMRS β).Eval s (strSucc s x) (.call .maxAux .var) false := by
            refine ih (strSucc s x) ?_ ⟨y, ?_, hyne⟩
            · rw [strSucc_eq_of_lt hxlt]; dsimp; omega
            · rw [strSucc_eq_of_lt hxlt]; dsimp
              have hne : y.val ≠ x.val + 1 := by
                intro heq
                have hy_eq : y = strSucc s x := by
                  ext; rw [strSucc_eq_of_lt hxlt]; exact heq
                exact hyne (hy_eq ▸ hsuc)
              omega
          cases hnext with
          | call hv hb =>
              cases hv
              exact .call (.var x) (.iteFalse (hmax ▸ .isMax (.var x))
                (.iteTrue (.charTrue (.succ (.var x)) hsuc) (.call (.succ (.var x)) hb)))
        · exact .call (.var x) (.iteFalse (hmax ▸ .isMax (.var x))
            (.iteFalse (.charFalse (.succ (.var x)) hsuc) (.ff x)))
  exact haux (s.length - 1 - x.val) x rfl

private theorem eval_minAux_true {β : Type*} (s : List (Option β)) (x : Fin s.length) :
    (∀ y : Fin s.length, y.val < x.val → s[y.val]'y.isLt = none) →
      (maxMinBMRS β).Eval s x (.call .minAux .var) true := by
  have haux : ∀ d (x : Fin s.length), x.val = d →
      (∀ y : Fin s.length, y.val < x.val → s[y.val]'y.isLt = none) →
      (maxMinBMRS β).Eval s x (.call .minAux .var) true := by
    intro d
    induction d with
    | zero =>
        intro x hx _
        have hmin : strMin s x = true := strMin_eq_true_iff.mpr hx
        exact .call (.var x) (.iteTrue (hmin ▸ .isMin (.var x)) (.tt x))
    | succ d ih =>
        intro x hx hall
        have hmin : strMin s x = false := strMin_eq_false_iff.mpr (by omega)
        have hnone : s[(strPred s x).val]'(strPred s x).isLt = none := by
          apply hall; simp only [strPred_val]; omega
        have hnext : (maxMinBMRS β).Eval s (strPred s x) (.call .minAux .var) true := by
          refine ih (strPred s x) (by simp only [strPred_val]; omega) ?_
          intro y hy
          apply hall
          simp only [strPred_val] at hy
          omega
        cases hnext with
        | call hv hb =>
            cases hv
            exact .call (.var x) (.iteFalse (hmin ▸ .isMin (.var x))
              (.iteTrue (.charTrue (.pred (.var x)) hnone) (.call (.pred (.var x)) hb)))
  exact haux x.val x rfl

private theorem eval_minAux_false {β : Type*} (s : List (Option β)) (x : Fin s.length) :
    (∃ y : Fin s.length, y.val < x.val ∧ s[y.val]'y.isLt ≠ none) →
      (maxMinBMRS β).Eval s x (.call .minAux .var) false := by
  have haux : ∀ d (x : Fin s.length), x.val = d →
      (∃ y : Fin s.length, y.val < x.val ∧ s[y.val]'y.isLt ≠ none) →
      (maxMinBMRS β).Eval s x (.call .minAux .var) false := by
    intro d
    induction d with
    | zero =>
        intro x hx ⟨y, hyx, _⟩
        omega
    | succ d ih =>
        intro x hx ⟨y, hyx, hyne⟩
        have hmin : strMin s x = false := strMin_eq_false_iff.mpr (by omega)
        by_cases hpre : s[(strPred s x).val]'(strPred s x).isLt = none
        · have hnext : (maxMinBMRS β).Eval s (strPred s x) (.call .minAux .var) false := by
            refine ih (strPred s x) (by simp only [strPred_val]; omega) ⟨y, ?_, hyne⟩
            simp only [strPred_val]
            have hne : y.val ≠ x.val - 1 := by
              intro heq
              have hy_eq : y = strPred s x := by ext; simp only [strPred_val]; exact heq
              exact hyne (hy_eq ▸ hpre)
            omega
          cases hnext with
          | call hv hb =>
              cases hv
              exact .call (.var x) (.iteFalse (hmin ▸ .isMin (.var x))
                (.iteTrue (.charTrue (.pred (.var x)) hpre) (.call (.pred (.var x)) hb)))
        · exact .call (.var x) (.iteFalse (hmin ▸ .isMin (.var x))
            (.iteFalse (.charFalse (.pred (.var x)) hpre) (.ff x)))
  exact haux x.val x rfl

/-- Remark 1(2) & (4): for any non-blank index `x` of `s`,
`s, x ⊢ maxc(x) → b ↔ strMax (d s) x⋆ = b`. -/
theorem eval_maxc_iff {β : Type*} {s : List (Option β)} {x : Fin s.length}
    {γ : β} (h : s[x.val]'x.isLt = some γ) {b : Bool} :
    (maxMinBMRS β).Eval s x (.call .maxc .var) b ↔
      strMax (deleteBlanks s) (starIdx s x (by simp [h])) = b := by
  have hnotnone : s[x.val]'x.isLt ≠ none := by simp [h]
  have hsucc : nonBlankBefore s (x.val + 1) = nonBlankBefore s x.val + 1 :=
    nonBlankBefore_succ_of_some x.isLt h
  have hmax_iff : strMax (deleteBlanks s) (starIdx s x (by simp [h])) = true ↔
      ∀ y : Fin s.length, x.val < y.val → s[y.val]'y.isLt = none := by
    rw [strMax_eq_true_iff, starIdx_val, ← hsucc, nonBlankBefore_eq_length_iff]
    constructor
    · intro hall y hy; exact hall y hy
    · intro hall y hy; exact hall y hy
  have hdet : (maxMinBMRS β).Eval s x (.call .maxc .var)
      (strMax (deleteBlanks s) (starIdx s x (by simp [h]))) := by
    cases hst : strMax (deleteBlanks s) (starIdx s x (by simp [h])) with
    | true =>
        exact .call (.var x) (.iteFalse (.charFalse (.var x) hnotnone)
          (eval_maxAux_iff s x (hmax_iff.mp hst)))
    | false =>
        have hex : ∃ y : Fin s.length, x.val < y.val ∧ s[y.val]'y.isLt ≠ none := by
          by_contra hno
          push Not at hno
          have htr := hmax_iff.mpr hno
          rw [hst] at htr
          cases htr
        exact .call (.var x) (.iteFalse (.charFalse (.var x) hnotnone)
          (eval_maxAux_false_of_exists s x hex))
  constructor
  · intro hev; exact hdet.deterministic hev
  · rintro rfl; exact hdet

/-- Remark 1(3) & (5): for any non-blank index `x` of `s`,
`s, x ⊢ minc(x) → b ↔ strMin (d s) x⋆ = b`. -/
theorem eval_minc_iff {β : Type*} {s : List (Option β)} {x : Fin s.length}
    {γ : β} (h : s[x.val]'x.isLt = some γ) {b : Bool} :
    (maxMinBMRS β).Eval s x (.call .minc .var) b ↔
      strMin (deleteBlanks s) (starIdx s x (by simp [h])) = b := by
  have hnotnone : s[x.val]'x.isLt ≠ none := by simp [h]
  have hmin_iff : strMin (deleteBlanks s) (starIdx s x (by simp [h])) = true ↔
      ∀ y : Fin s.length, y.val < x.val → s[y.val]'y.isLt = none := by
    rw [strMin_eq_true_iff, starIdx_val, nonBlankBefore_eq_zero_iff]
  have hdet : (maxMinBMRS β).Eval s x (.call .minc .var)
      (strMin (deleteBlanks s) (starIdx s x (by simp [h]))) := by
    cases hst : strMin (deleteBlanks s) (starIdx s x (by simp [h])) with
    | true =>
        exact .call (.var x) (.iteFalse (.charFalse (.var x) hnotnone)
          (eval_minAux_true s x (hmin_iff.mp hst)))
    | false =>
        have hex : ∃ y : Fin s.length, y.val < x.val ∧ s[y.val]'y.isLt ≠ none := by
          by_contra hno
          push Not at hno
          have htr := hmin_iff.mpr hno
          rw [hst] at htr
          cases htr
        exact .call (.var x) (.iteFalse (.charFalse (.var x) hnotnone)
          (eval_minAux_false s x hex))
  constructor
  · intro hev; exact hdet.deterministic hev
  · rintro rfl; exact hdet

/-! ## Source note: Counterexample to unguarded `def:T star` (lines 831–833) -/

/-- Three tags for `f⋆`, `f^S`, `f^P` (Definition `def:T star`). -/
inductive StarTag : Type
  | star
  | succ
  | pred
  deriving DecidableEq

instance instFintypeStarTag : Fintype StarTag where
  elems := {.star, .succ, .pred}
  complete x := by cases x <;> simp

/-- Recursive function names for `p⋆`: three copies of each `f : F` plus `maxc`/`minc`. -/
abbrev StarFun (F : Type*) := (F × StarTag) ⊕ MaxMinTag

/-- Literal unguarded star transformation from Definition `def:T star` (lines 819–837):
translates `f(S x)` directly to `f^S(S x)` without guarding on `maxc(x)`. -/
def unguardedStarTerm {β F : Type*} : Term β F .bool → Term (Option β) (StarFun F) .bool
  | .tt => .tt
  | .ff => .ff
  | .char γ .var => .char (some γ) .var
  | .isMax .var => .call (Sum.inr .maxc) .var
  | .isMin .var => .call (Sum.inr .minc) .var
  | .call f .var => .call (Sum.inl (f, .star)) .var
  | .call f (.succ .var) => .call (Sum.inl (f, .succ)) (.succ .var)
  | .call f (.pred .var) => .call (Sum.inl (f, .pred)) (.pred .var)
  | .ite c t₁ t₂ => .ite (unguardedStarTerm c) (unguardedStarTerm t₁) (unguardedStarTerm t₂)
  | _ => .ff

/-- Literal unguarded `p⋆` from Definition 17 (lines 839–843). -/
def unguardedStarBMRS {β F : Type*} (p : HeadlessBMRS β F) :
    HeadlessBMRS (Option β) (StarFun F) where
  defs
    | Sum.inl (f, .star) => unguardedStarTerm (p.defs f)
    | Sum.inl (f, .succ) =>
        .ite (.char none .var) (.call (Sum.inl (f, .succ)) (.succ .var))
          (unguardedStarTerm (p.defs f))
    | Sum.inl (f, .pred) =>
        .ite (.char none .var) (.call (Sum.inl (f, .pred)) (.pred .var))
          (unguardedStarTerm (p.defs f))
    | Sum.inr tag => (maxMinDef tag).mapFun Sum.inr

/-- Counterexample to literal Theorem `thm:correctness of star transf` (and literal Lemma 5)
under the unguarded `def:T star`: for `p` with `f(x) = tt`, `T = f(S x)`, and `s = [some (), none]`,
`d(s), 0⋆ ⊢_p f(S x) → true`, yet `s, 0 ⊢_{p⋆} f^S(S x) → b` fails for every `b : Bool` because
`f^S` diverges at trailing blank index `1`. -/
theorem unguardedStar_counterexample :
    let p : HeadlessBMRS Unit Unit := ⟨fun _ ↦ .tt⟩
    let s : List (Option Unit) := [some (), none]
    let x0 : Fin s.length := ⟨0, by decide⟩
    p.Eval (deleteBlanks s) (starIdx s x0 (by decide)) (.call () (.succ .var)) true ∧
      ∀ b, ¬ (unguardedStarBMRS p).Eval s x0
        (unguardedStarTerm (.call () (.succ .var))) b := by
  intro p s x0
  refine ⟨.call (.succ (.var _)) (.tt _), fun b hev ↦ ?_⟩
  obtain ⟨n, hn⟩ := eval_iff_exists_evalN.mp hev
  -- First reduce from index `0` to trailing blank index `1`
  have h1 : ∃ m, EvalN (unguardedStarBMRS p) s m ⟨1, by decide⟩
      (.call (Sum.inl ((), .succ)) (.succ .var)) b := by
    simp only [unguardedStarTerm] at hn
    cases hn with
    | call hsuc hb =>
        cases hsuc with
        | succ hv =>
            cases hv
            simp only [unguardedStarBMRS] at hb
            cases hb with
            | iteTrue _ hrec => exact ⟨_, hrec⟩
            | iteFalse hch _ =>
                cases hch with
                | charFalse hv' hne => cases hv'; exact absurd rfl hne
  -- Show no derivation exists at trailing blank index `1` by strong induction on `m`
  have hdiv : ∀ m, ¬ EvalN (unguardedStarBMRS p) s m ⟨1, by decide⟩
      (.call (Sum.inl ((), .succ)) (.succ .var)) b := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro hm
        cases hm with
        | call hsuc hb =>
            cases hsuc with
            | succ hv =>
                cases hv
                have hfix : strSucc s ⟨1, by decide⟩ = ⟨1, by decide⟩ := rfl
                rw [hfix] at hb
                simp only [unguardedStarBMRS] at hb
                cases hb with
                | iteTrue _ hrec => exact ih _ (by omega) hrec
                | iteFalse hch _ =>
                    cases hch with
                    | charFalse hv' hne => cases hv'; exact absurd rfl hne
  rcases h1 with ⟨m, hm⟩
  exact hdiv m hm

/-! ## Repaired star transformation (`def:T star`, `thm:correctness of star transf`) -/

/-- Repaired star transformation `T ↦ T⋆` (Definition `def:T star` with `maxc`/`minc` guards
on `f(S x)` and `f(P x)` to avoid diverging on trailing/leading blanks). -/
def starTerm {β F : Type*} : Term β F .bool → Term (Option β) (StarFun F) .bool
  | .tt => .tt
  | .ff => .ff
  | .char γ .var => .char (some γ) .var
  | .isMax .var => .call (Sum.inr .maxc) .var
  | .isMin .var => .call (Sum.inr .minc) .var
  | .call f .var => .call (Sum.inl (f, .star)) .var
  | .call f (.succ .var) =>
      .ite (.call (Sum.inr .maxc) .var)
        (.call (Sum.inl (f, .star)) .var)
        (.call (Sum.inl (f, .succ)) (.succ .var))
  | .call f (.pred .var) =>
      .ite (.call (Sum.inr .minc) .var)
        (.call (Sum.inl (f, .star)) .var)
        (.call (Sum.inl (f, .pred)) (.pred .var))
  | .ite c t₁ t₂ => .ite (starTerm c) (starTerm t₁) (starTerm t₂)
  | _ => .ff

/-- Repaired star-transformed headless BMRS `p⋆` (Definition 17, including `maxc`/`minc`). -/
def starBMRS {β F : Type*} (p : HeadlessBMRS β F) : HeadlessBMRS (Option β) (StarFun F) where
  defs
    | Sum.inl (f, .star) => starTerm (p.defs f)
    | Sum.inl (f, .succ) =>
        .ite (.char none .var) (.call (Sum.inl (f, .succ)) (.succ .var)) (starTerm (p.defs f))
    | Sum.inl (f, .pred) =>
        .ite (.char none .var) (.call (Sum.inl (f, .pred)) (.pred .var)) (starTerm (p.defs f))
    | Sum.inr tag => (maxMinDef tag).mapFun Sum.inr

private theorem eval_starBMRS_maxMin_iff {β F : Type*} (p : HeadlessBMRS β F)
    {s : List (Option β)} {x : Fin s.length} {tag : MaxMinTag} {b : Bool} :
    (starBMRS p).Eval s x (.call (Sum.inr tag) .var) b ↔
      (maxMinBMRS β).Eval s x (.call tag .var) b := by
  have h := HeadlessBMRS.eval_mapFun_iff_of_defs (p := maxMinBMRS β) (q := starBMRS p)
    Sum.inr (fun _ ↦ rfl) (s := s) (x := x) (t := .call tag .var) (v := b)
  simpa only [Term.mapFun_call, Term.mapFun_var] using h

/-- Joint correctness of the star transformation (Theorem `thm:correctness of star transf`):
all three simulation statements proved simultaneously by induction on `EvalN` depth `n`. -/
private theorem eval_starBMRS_joint {β F : Type*} {p : HeadlessBMRS β F} (hp : p.IsNormalForm)
    (s : List (Option β)) :
    ∀ n,
      (∀ (x : Fin s.length) (hx : (s[x.val]'x.isLt).isSome) (t : Term β F .bool)
          (_ : t.IsNormalForm) (b : Bool),
          EvalN p (deleteBlanks s) n (starIdx s x hx) t b →
          (starBMRS p).Eval s x (starTerm t) b) ∧
      (∀ (x : Fin s.length) (y : Fin (deleteBlanks s).length) (f : F) (b : Bool),
          succNonBlank s x = some y →
          EvalN p (deleteBlanks s) n y (.call f .var) b →
          (starBMRS p).Eval s x (.call (Sum.inl (f, .succ)) .var) b) ∧
      (∀ (x : Fin s.length) (y : Fin (deleteBlanks s).length) (f : F) (b : Bool),
          predNonBlank s x = some y →
          EvalN p (deleteBlanks s) n y (.call f .var) b →
          (starBMRS p).Eval s x (.call (Sum.inl (f, .pred)) .var) b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h1 : ∀ (x : Fin s.length) (hx : (s[x.val]'x.isLt).isSome) (t : Term β F .bool)
        (_ : t.IsNormalForm) (b : Bool),
        EvalN p (deleteBlanks s) n (starIdx s x hx) t b →
        (starBMRS p).Eval s x (starTerm t) b := by
      intro x hx t ht b hn
      cases hch_x : s[x.val]'x.isLt with
      | none => simp [hch_x] at hx
      | some γ₀ =>
        cases ht with
        | tt => simp only [starTerm]; cases hn; exact .tt x
        | ff => simp only [starTerm]; cases hn; exact .ff x
        | char γ =>
            simp only [starTerm]
            have hget := getElem_deleteBlanks_starIdx hch_x
            cases hn with
            | charTrue hv hch =>
                cases hv
                have hγ : γ₀ = γ := hget.symm.trans hch
                subst hγ
                exact .charTrue (.var x) hch_x
            | charFalse hv hne =>
                cases hv
                refine .charFalse (.var x) (fun hsome ↦ hne ?_)
                have hγ : γ₀ = γ := Option.some.inj (hch_x.symm.trans hsome)
                exact hget.trans hγ
        | isMax =>
            simp only [starTerm]
            cases hn with
            | isMax hv =>
                cases hv
                rw [eval_starBMRS_maxMin_iff]
                exact (eval_maxc_iff hch_x).mpr rfl
        | isMin =>
            simp only [starTerm]
            cases hn with
            | isMin hv =>
                cases hv
                rw [eval_starBMRS_maxMin_iff]
                exact (eval_minc_iff hch_x).mpr rfl
        | callVar f =>
            simp only [starTerm]
            cases hn with
            | call hv hb =>
                cases hv
                exact .call (.var x) ((ih _ (by omega)).1 x hx (p.defs f)
                  (HeadlessBMRS.isNormalForm_iff.mp hp f) b hb)
        | callSucc f =>
            simp only [starTerm]
            cases hn with
            | call hv hb =>
                cases hv with
                | succ hv' =>
                    cases hv'
                    cases hmax : strMax (deleteBlanks s) (starIdx s x hx) with
                    | true =>
                        have hmaxc : (starBMRS p).Eval s x (.call (Sum.inr .maxc) .var) true := by
                          rw [eval_starBMRS_maxMin_iff]
                          exact (eval_maxc_iff hch_x).mpr hmax
                        have hfix : strSucc (deleteBlanks s) (starIdx s x hx) = starIdx s x hx :=
                          strSucc_eq_self (strMax_eq_true_iff.mp hmax)
                        rw [hfix] at hb
                        exact .iteTrue hmaxc (.call (.var x) ((ih _ (by omega)).1 x hx (p.defs f)
                          (HeadlessBMRS.isNormalForm_iff.mp hp f) b hb))
                    | false =>
                        have hmaxc : (starBMRS p).Eval s x (.call (Sum.inr .maxc) .var) false := by
                          rw [eval_starBMRS_maxMin_iff]
                          exact (eval_maxc_iff hch_x).mpr hmax
                        have hsuc : succNonBlank s (strSucc s x) =
                            some (strSucc (deleteBlanks s) (starIdx s x hx)) :=
                          succNonBlank_strSucc_of_some hch_x hmax
                        have hrec : ∀ d (z : Fin s.length), s.length - 1 - z.val = d →
                            succNonBlank s z = some (strSucc (deleteBlanks s) (starIdx s x hx)) →
                            (starBMRS p).Eval s z (.call (Sum.inl (f, .succ)) .var) b := by
                          intro d
                          induction d with
                          | zero =>
                              intro z hz hzs
                              cases hcz : s[z.val]'z.isLt with
                              | none =>
                                  have hlast : z.val + 1 = s.length := by have := z.isLt; omega
                                  have hnb : nonBlankBefore s z.val = (deleteBlanks s).length := by
                                    rw [← nonBlankBefore_succ_of_none z.isLt hcz, hlast,
                                      nonBlankBefore_length]
                                  simp [succNonBlank, hnb] at hzs
                              | some γz =>
                                  have hz_isSome : (s[z.val]'z.isLt).isSome := by simp [hcz]
                                  have hzeq : starIdx s z hz_isSome =
                                      strSucc (deleteBlanks s) (starIdx s x hx) :=
                                    Option.some.inj ((succNonBlank_of_some hcz).symm.trans hzs)
                                  have hbody := (ih _ (by omega)).1 z hz_isSome (p.defs f)
                                    (HeadlessBMRS.isNormalForm_iff.mp hp f) b (hzeq.symm ▸ hb)
                                  exact .call (.var z)
                                    (.iteFalse (.charFalse (.var z) (by simp [hcz])) hbody)
                          | succ d ihd =>
                              intro z hz hzs
                              cases hcz : s[z.val]'z.isLt with
                              | none =>
                                  have hzlt : z.val + 1 < s.length := by have := z.isLt; omega
                                  have hnext := ihd (strSucc s z)
                                    (by rw [strSucc_eq_of_lt hzlt]; dsimp; omega)
                                    (by rw [succNonBlank_strSucc_of_none hcz]; exact hzs)
                                  cases hnext with
                                  | call hvz hbz =>
                                      cases hvz
                                      exact .call (.var z) (.iteTrue (.charTrue (.var z) hcz)
                                        (.call (.succ (.var z)) hbz))
                              | some γz =>
                                  have hz_isSome : (s[z.val]'z.isLt).isSome := by simp [hcz]
                                  have hzeq : starIdx s z hz_isSome =
                                      strSucc (deleteBlanks s) (starIdx s x hx) :=
                                    Option.some.inj ((succNonBlank_of_some hcz).symm.trans hzs)
                                  have hbody := (ih _ (by omega)).1 z hz_isSome (p.defs f)
                                    (HeadlessBMRS.isNormalForm_iff.mp hp f) b (hzeq.symm ▸ hb)
                                  exact .call (.var z)
                                    (.iteFalse (.charFalse (.var z) (by simp [hcz])) hbody)
                        have hstep := hrec (s.length - 1 - (strSucc s x).val) (strSucc s x) rfl hsuc
                        cases hstep with
                        | call hvz hbz =>
                            cases hvz
                            exact .iteFalse hmaxc (.call (.succ (.var x)) hbz)
        | callPred f =>
            simp only [starTerm]
            cases hn with
            | call hv hb =>
                cases hv with
                | pred hv' =>
                    cases hv'
                    cases hmin : strMin (deleteBlanks s) (starIdx s x hx) with
                    | true =>
                        have hminc : (starBMRS p).Eval s x (.call (Sum.inr .minc) .var) true := by
                          rw [eval_starBMRS_maxMin_iff]
                          exact (eval_minc_iff hch_x).mpr hmin
                        have hfix : strPred (deleteBlanks s) (starIdx s x hx) = starIdx s x hx :=
                          strPred_eq_self (strMin_eq_true_iff.mp hmin)
                        rw [hfix] at hb
                        exact .iteTrue hminc (.call (.var x) ((ih _ (by omega)).1 x hx (p.defs f)
                          (HeadlessBMRS.isNormalForm_iff.mp hp f) b hb))
                    | false =>
                        have hminc : (starBMRS p).Eval s x (.call (Sum.inr .minc) .var) false := by
                          rw [eval_starBMRS_maxMin_iff]
                          exact (eval_minc_iff hch_x).mpr hmin
                        have hpre : predNonBlank s (strPred s x) =
                            some (strPred (deleteBlanks s) (starIdx s x hx)) :=
                          predNonBlank_strPred_of_some hch_x hmin
                        have hrec : ∀ d (z : Fin s.length), z.val = d →
                            predNonBlank s z = some (strPred (deleteBlanks s) (starIdx s x hx)) →
                            (starBMRS p).Eval s z (.call (Sum.inl (f, .pred)) .var) b := by
                          intro d
                          induction d with
                          | zero =>
                              intro z hz hzp
                              cases hcz : s[z.val]'z.isLt with
                              | none =>
                                  have hnb : nonBlankBefore s (z.val + 1) = 0 := by
                                    rw [nonBlankBefore_succ_of_none z.isLt hcz, hz,
                                      nonBlankBefore_zero]
                                  simp [predNonBlank, hnb] at hzp
                              | some γz =>
                                  have hz_isSome : (s[z.val]'z.isLt).isSome := by simp [hcz]
                                  have hzeq : starIdx s z hz_isSome =
                                      strPred (deleteBlanks s) (starIdx s x hx) :=
                                    Option.some.inj ((predNonBlank_of_some hcz).symm.trans hzp)
                                  have hbody := (ih _ (by omega)).1 z hz_isSome (p.defs f)
                                    (HeadlessBMRS.isNormalForm_iff.mp hp f) b (hzeq.symm ▸ hb)
                                  exact .call (.var z)
                                    (.iteFalse (.charFalse (.var z) (by simp [hcz])) hbody)
                          | succ d ihd =>
                              intro z hz hzp
                              cases hcz : s[z.val]'z.isLt with
                              | none =>
                                  have hnext := ihd (strPred s z)
                                    (by simp only [strPred_val]; omega)
                                    (by rw [predNonBlank_strPred_of_none hcz]; exact hzp)
                                  cases hnext with
                                  | call hvz hbz =>
                                      cases hvz
                                      exact .call (.var z) (.iteTrue (.charTrue (.var z) hcz)
                                        (.call (.pred (.var z)) hbz))
                              | some γz =>
                                  have hz_isSome : (s[z.val]'z.isLt).isSome := by simp [hcz]
                                  have hzeq : starIdx s z hz_isSome =
                                      strPred (deleteBlanks s) (starIdx s x hx) :=
                                    Option.some.inj ((predNonBlank_of_some hcz).symm.trans hzp)
                                  have hbody := (ih _ (by omega)).1 z hz_isSome (p.defs f)
                                    (HeadlessBMRS.isNormalForm_iff.mp hp f) b (hzeq.symm ▸ hb)
                                  exact .call (.var z)
                                    (.iteFalse (.charFalse (.var z) (by simp [hcz])) hbody)
                        have hstep := hrec (strPred s x).val (strPred s x) rfl hpre
                        cases hstep with
                        | call hvz hbz =>
                            cases hvz
                            exact .iteFalse hminc (.call (.pred (.var x)) hbz)
        | ite hc h₁ h₂ =>
            simp only [starTerm]
            cases hn with
            | iteTrue hc' ht₁ =>
                exact .iteTrue ((ih _ (by omega)).1 x hx _ hc true hc')
                  ((ih _ (by omega)).1 x hx _ h₁ b ht₁)
            | iteFalse hc' ht₂ =>
                exact .iteFalse ((ih _ (by omega)).1 x hx _ hc false hc')
                  ((ih _ (by omega)).1 x hx _ h₂ b ht₂)
    refine ⟨h1, ?_, ?_⟩
    · intro x y f b hxs hn
      cases hn with
      | call hv hb =>
          cases hv
          have hrec : ∀ d (z : Fin s.length), s.length - 1 - z.val = d →
              succNonBlank s z = some y →
              (starBMRS p).Eval s z (.call (Sum.inl (f, .succ)) .var) b := by
            intro d
            induction d with
            | zero =>
                intro z hz hzs
                cases hcz : s[z.val]'z.isLt with
                | none =>
                    have hlast : z.val + 1 = s.length := by have := z.isLt; omega
                    have hnb : nonBlankBefore s z.val = (deleteBlanks s).length := by
                      rw [← nonBlankBefore_succ_of_none z.isLt hcz, hlast, nonBlankBefore_length]
                    simp [succNonBlank, hnb] at hzs
                | some γz =>
                    have hz_isSome : (s[z.val]'z.isLt).isSome := by simp [hcz]
                    have hzeq : starIdx s z hz_isSome = y :=
                      Option.some.inj ((succNonBlank_of_some hcz).symm.trans hzs)
                    have hbody := (ih _ (by omega)).1 z hz_isSome (p.defs f)
                      (HeadlessBMRS.isNormalForm_iff.mp hp f) b (hzeq.symm ▸ hb)
                    exact .call (.var z) (.iteFalse (.charFalse (.var z) (by simp [hcz])) hbody)
            | succ d ihd =>
                intro z hz hzs
                cases hcz : s[z.val]'z.isLt with
                | none =>
                    have hzlt : z.val + 1 < s.length := by have := z.isLt; omega
                    have hnext := ihd (strSucc s z)
                      (by rw [strSucc_eq_of_lt hzlt]; dsimp; omega)
                      (by rw [succNonBlank_strSucc_of_none hcz]; exact hzs)
                    cases hnext with
                    | call hvz hbz =>
                        cases hvz
                        exact .call (.var z) (.iteTrue (.charTrue (.var z) hcz)
                          (.call (.succ (.var z)) hbz))
                | some γz =>
                    have hz_isSome : (s[z.val]'z.isLt).isSome := by simp [hcz]
                    have hzeq : starIdx s z hz_isSome = y :=
                      Option.some.inj ((succNonBlank_of_some hcz).symm.trans hzs)
                    have hbody := (ih _ (by omega)).1 z hz_isSome (p.defs f)
                      (HeadlessBMRS.isNormalForm_iff.mp hp f) b (hzeq.symm ▸ hb)
                    exact .call (.var z) (.iteFalse (.charFalse (.var z) (by simp [hcz])) hbody)
          exact hrec (s.length - 1 - x.val) x rfl hxs
    · intro x y f b hxp hn
      cases hn with
      | call hv hb =>
          cases hv
          have hrec : ∀ d (z : Fin s.length), z.val = d →
              predNonBlank s z = some y →
              (starBMRS p).Eval s z (.call (Sum.inl (f, .pred)) .var) b := by
            intro d
            induction d with
            | zero =>
                intro z hz hzp
                cases hcz : s[z.val]'z.isLt with
                | none =>
                    have hnb : nonBlankBefore s (z.val + 1) = 0 := by
                      rw [nonBlankBefore_succ_of_none z.isLt hcz, hz, nonBlankBefore_zero]
                    simp [predNonBlank, hnb] at hzp
                | some γz =>
                    have hz_isSome : (s[z.val]'z.isLt).isSome := by simp [hcz]
                    have hzeq : starIdx s z hz_isSome = y :=
                      Option.some.inj ((predNonBlank_of_some hcz).symm.trans hzp)
                    have hbody := (ih _ (by omega)).1 z hz_isSome (p.defs f)
                      (HeadlessBMRS.isNormalForm_iff.mp hp f) b (hzeq.symm ▸ hb)
                    exact .call (.var z) (.iteFalse (.charFalse (.var z) (by simp [hcz])) hbody)
            | succ d ihd =>
                intro z hz hzp
                cases hcz : s[z.val]'z.isLt with
                | none =>
                    have hnext := ihd (strPred s z) (by simp only [strPred_val]; omega)
                      (by rw [predNonBlank_strPred_of_none hcz]; exact hzp)
                    cases hnext with
                    | call hvz hbz =>
                        cases hvz
                        exact .call (.var z) (.iteTrue (.charTrue (.var z) hcz)
                          (.call (.pred (.var z)) hbz))
                | some γz =>
                    have hz_isSome : (s[z.val]'z.isLt).isSome := by simp [hcz]
                    have hzeq : starIdx s z hz_isSome = y :=
                      Option.some.inj ((predNonBlank_of_some hcz).symm.trans hzp)
                    have hbody := (ih _ (by omega)).1 z hz_isSome (p.defs f)
                      (HeadlessBMRS.isNormalForm_iff.mp hp f) b (hzeq.symm ▸ hb)
                    exact .call (.var z) (.iteFalse (.charFalse (.var z) (by simp [hcz])) hbody)
          exact hrec x.val x rfl hxp

/-- Theorem `thm:correctness of star transf` (part 1): for any `s ∈ Γ_□⋆`, normal-form
headless `Γ`-BMRS `p`, non-blank index `x` of `s`, normal-form boolean `p`-term `T`, and `b`:
`d(s), x⋆ ⊢_p T → b → s, x ⊢_{p⋆} T⋆ → b`. -/
theorem eval_starBMRS_of_eval {β F : Type*} {p : HeadlessBMRS β F} (hp : p.IsNormalForm)
    {s : List (Option β)} {x : Fin s.length} (hx : (s[x.val]'x.isLt).isSome)
    {t : Term β F .bool} (ht : t.IsNormalForm) {b : Bool}
    (h : p.Eval (deleteBlanks s) (starIdx s x hx) t b) :
    (starBMRS p).Eval s x (starTerm t) b := by
  obtain ⟨n, hn⟩ := eval_iff_exists_evalN.mp h
  exact (eval_starBMRS_joint hp s n).1 x hx t ht b hn

/-- Theorem `thm:correctness of star transf` (part 2): if `x^S = some y`, then
`d(s), y ⊢_p f(x) → b → s, x ⊢_{p⋆} f^S(x) → b`. -/
theorem eval_starBMRS_succ_of_eval {β F : Type*} {p : HeadlessBMRS β F} (hp : p.IsNormalForm)
    {s : List (Option β)} {x : Fin s.length} {y : Fin (deleteBlanks s).length}
    (hxs : succNonBlank s x = some y) {f : F} {b : Bool}
    (h : p.Eval (deleteBlanks s) y (.call f .var) b) :
    (starBMRS p).Eval s x (.call (Sum.inl (f, .succ)) .var) b := by
  obtain ⟨n, hn⟩ := eval_iff_exists_evalN.mp h
  exact (eval_starBMRS_joint hp s n).2.1 x y f b hxs hn

/-- Theorem `thm:correctness of star transf` (part 3): if `x^P = some y`, then
`d(s), y ⊢_p f(x) → b → s, x ⊢_{p⋆} f^P(x) → b`. -/
theorem eval_starBMRS_pred_of_eval {β F : Type*} {p : HeadlessBMRS β F} (hp : p.IsNormalForm)
    {s : List (Option β)} {x : Fin s.length} {y : Fin (deleteBlanks s).length}
    (hxp : predNonBlank s x = some y) {f : F} {b : Bool}
    (h : p.Eval (deleteBlanks s) y (.call f .var) b) :
    (starBMRS p).Eval s x (.call (Sum.inl (f, .pred)) .var) b := by
  obtain ⟨n, hn⟩ := eval_iff_exists_evalN.mp h
  exact (eval_starBMRS_joint hp s n).2.2 x y f b hxp hn

/-! ## Section 6.3: Blank enrichment `π_b` (Lemma 5, Theorem `thm:correctnes of pi_b`) -/

/-- Recursive function-name type for `blankEnrich π`. -/
abbrev BlankEnrichFun {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation (Option α) β m F) :=
  StarFun (NormFun β F (interpChainBound π) true true)

/-- Blank enrichment `π_b : Option α × m → Option β` of any strict interpretation
`π : Option α × m → β` (Section 6.3, normalizing `π` first via Section 6.1). -/
def blankEnrich {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation (Option α) β m F) :
    Interpretation (Option α) (Option β) m (BlankEnrichFun π) :=
  let πN := normalize π
  { toHeadlessBMRS := starBMRS πN.toHeadlessBMRS
    head
      | some σ, i => .ite (.char none .var) .ff (starTerm (πN.head (some σ) i))
      | none, i => .ite (.char none .var) .tt (starTerm (πN.head none i)) }

/-- Lemma 5 (Section 6.3): if `π` is strict, then `blankEnrich π` is strict. -/
theorem blankEnrich_strict {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    {π : Interpretation (Option α) β m F} (hπ : π.Strict) :
    (blankEnrich π).Strict := by
  have hπN_str : (normalize π).Strict := (strict_normalize_iff π).mpr hπ
  have hπN_nf := Interpretation.isNormalForm_iff.mp (isNormalForm_normalize π)
  rw [Interpretation.strict_iff_existsUnique]
  intro s i x
  cases hch : s[x.val]'x.isLt with
  | none =>
      refine ⟨none, ?_, fun τ hne ↦ ?_⟩
      · exact .iteTrue (.charTrue (.var x) hch) (.tt x)
      · cases τ with
        | none => exact absurd rfl hne
        | some σ => exact .iteTrue (.charTrue (.var x) hch) (.ff x)
  | some γ =>
      have hx : (s[x.val]'x.isLt).isSome := by simp [hch]
      have hne_none : s[x.val]'x.isLt ≠ none := by simp [hch]
      rcases Interpretation.strict_iff_existsUnique.mp hπN_str (deleteBlanks s) i
          (starIdx s x hx) with ⟨σ, hσ, hother⟩
      refine ⟨σ, ?_, fun τ hne ↦ ?_⟩
      · cases σ with
        | none =>
            exact .iteFalse (.charFalse (.var x) hne_none)
              (eval_starBMRS_of_eval hπN_nf.1 hx (hπN_nf.2 none i) hσ)
        | some σ' =>
            exact .iteFalse (.charFalse (.var x) hne_none)
              (eval_starBMRS_of_eval hπN_nf.1 hx (hπN_nf.2 (some σ') i) hσ)
      · cases τ with
        | none =>
            exact .iteFalse (.charFalse (.var x) hne_none)
              (eval_starBMRS_of_eval hπN_nf.1 hx (hπN_nf.2 none i) (hother none hne))
        | some τ' =>
            exact .iteFalse (.charFalse (.var x) hne_none)
              (eval_starBMRS_of_eval hπN_nf.1 hx (hπN_nf.2 (some τ') i) (hother (some τ') hne))

private theorem flatMap_finRange_deleteBlanks {β γ : Type*} (s : List (Option β))
    (g : Fin (deleteBlanks s).length → List γ)
    (f : Fin s.length → List γ)
    (hnone : ∀ x : Fin s.length, s[x.val]'x.isLt = none → f x = [])
    (hsome : ∀ (x : Fin s.length) (a : β), (h : s[x.val]'x.isLt = some a) →
      f x = g (starIdx s x (by simp [h]))) :
    (List.finRange s.length).flatMap f = (List.finRange (deleteBlanks s).length).flatMap g := by
  induction s with
  | nil => simp [deleteBlanks_nil]
  | cons o s ih =>
      simp only [List.length_cons]
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      cases o with
      | none =>
          have h0 : f 0 = [] := hnone 0 rfl
          rw [h0, List.nil_append]
          have hdb : deleteBlanks (none :: s) = deleteBlanks s := deleteBlanks_cons_none s
          have hfr : List.finRange (deleteBlanks (none :: s)).length =
              (List.finRange (deleteBlanks s).length).map (Fin.cast (by rw [hdb])) := by
            refine List.ext_getElem (by simp [hdb]) ?_
            intro i _ _
            simp
          rw [hfr, List.flatMap_map]
          refine ih (fun y ↦ g (Fin.cast (by rw [hdb]) y)) (fun x ↦ f x.succ)
            (fun x hx ↦ hnone x.succ hx) (fun x a hx ↦ ?_)
          have h1 := hsome x.succ a hx
          rw [h1]
          congr 1
          ext
          simp [starIdx_val, nonBlankBefore, List.take_succ_cons, deleteBlanks_cons_none]
      | some a =>
          have h0 : f 0 = g (starIdx (some a :: s) 0 (by simp)) := hsome 0 a rfl
          have hdb : deleteBlanks (some a :: s) = a :: deleteBlanks s := deleteBlanks_cons_some a s
          have hlen : (deleteBlanks (some a :: s)).length = (deleteBlanks s).length + 1 := by
            rw [hdb, List.length_cons]
          have hfr : List.finRange (deleteBlanks (some a :: s)).length =
              (⟨0, by omega⟩ : Fin (deleteBlanks (some a :: s)).length) ::
                (List.finRange (deleteBlanks s).length).map
                  (fun y ↦ ⟨y.val + 1, by omega⟩) := by
            refine List.ext_getElem (by simp [hlen]) ?_
            intro i h₁ h₂
            cases i with
            | zero => simp
            | succ j => simp
          rw [hfr, List.flatMap_cons, List.flatMap_map]
          congr 1
          · rw [h0]
            congr 1
            ext
            exact (starIdx_val _ _ _).trans (nonBlankBefore_zero _)
          · refine ih (fun y ↦ g ⟨y.val + 1, by omega⟩) (fun x ↦ f x.succ)
              (fun x hx ↦ hnone x.succ hx) (fun x a' hx ↦ ?_)
            have h1 := hsome x.succ a' hx
            rw [h1]
            congr 1
            ext
            simp [starIdx_val, nonBlankBefore, List.take_succ_cons, deleteBlanks_cons_some]

/-- Theorem `thm:correctnes of pi_b`: for any strict `π : Option α × m → β` and any
`s ∈ Option β⋆`, `d(⟦π_b⟧(s)) = d(⟦π⟧(d(s)))`. -/
theorem deleteBlanks_transduction_blankEnrich {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    {π : Interpretation (Option α) β m F} (hπ : π.Strict) (s : List (Option β)) :
    deleteBlanks ((blankEnrich π).transduction s) =
      deleteBlanks (π.transduction (deleteBlanks s)) := by
  have hb_str := blankEnrich_strict hπ
  have hπN_str : (normalize π).Strict := (strict_normalize_iff π).mpr hπ
  have hπN_nf := Interpretation.isNormalForm_iff.mp (isNormalForm_normalize π)
  rw [← transduction_normalize π (deleteBlanks s)]
  rw [Interpretation.transduction_eq_flatMap_emitBlock,
    Interpretation.transduction_eq_flatMap_emitBlock, deleteBlanks_flatMap, deleteBlanks_flatMap]
  refine flatMap_finRange_deleteBlanks s
    (fun y ↦ deleteBlanks ((normalize π).emitBlock (deleteBlanks s) y))
    (fun x ↦ deleteBlanks ((blankEnrich π).emitBlock s x)) ?_ ?_
  · intro x hnone
    rw [Interpretation.emitBlock_eq_filterMap, deleteBlanks_filterMap]
    have hkill : ∀ r : Fin m, (((blankEnrich π).emitAt s x r).join) = none := by
      intro r
      have hev : (blankEnrich π).Eval s x ((blankEnrich π).head none r) true :=
        .iteTrue (.charTrue (.var x) hnone) (.tt x)
      have hemit : (blankEnrich π).emitAt s x r = some none :=
        (Interpretation.emitAt_eq_some_iff hb_str.wellDefined).mpr hev
      simp [hemit]
    induction List.finRange m with
    | nil => rfl
    | cons r rs ih =>
        simp only [List.filterMap_cons, hkill r]
        exact ih
  · intro x γ hsome
    have hx : (s[x.val]'x.isLt).isSome := by simp [hsome]
    have hne_none : s[x.val]'x.isLt ≠ none := by simp [hsome]
    congr 1
    rw [Interpretation.emitBlock_eq_filterMap, Interpretation.emitBlock_eq_filterMap]
    congr 1
    funext r
    rcases Interpretation.strict_iff_existsUnique.mp hπN_str (deleteBlanks s) r
        (starIdx s x hx) with ⟨σ, hσ, _⟩
    have h1 : (normalize π).emitAt (deleteBlanks s) (starIdx s x hx) r = some σ :=
      (Interpretation.emitAt_eq_some_iff hπN_str.wellDefined).mpr hσ
    have h2 : (blankEnrich π).emitAt s x r = some σ := by
      refine (Interpretation.emitAt_eq_some_iff hb_str.wellDefined).mpr ?_
      cases σ with
      | none =>
          exact .iteFalse (.charFalse (.var x) hne_none)
            (eval_starBMRS_of_eval hπN_nf.1 hx (hπN_nf.2 none r) hσ)
      | some σ' =>
          exact .iteFalse (.charFalse (.var x) hne_none)
            (eval_starBMRS_of_eval hπN_nf.1 hx (hπN_nf.2 (some σ') r) hσ)
    rw [h1, h2]

/-! ## Section 7: General syntactic composition (`def:comp`, `thm:comp`) -/

/-- Recursive function-name type for general composition `comp ρ π`. -/
abbrev CompFun {α γ F₁ : Type*} {m n : ℕ} [Fintype γ] [Fintype α] [Fintype F₁]
    (ρ : Interpretation γ α n F₁) (F₂ : Type*) :=
  StrictCompFun (m := m) (blankEnrich (strictify ρ)) F₂

/-- General syntactic composition `ρ ⊗ π = (ρ'_b ⊗ π')†` for arbitrary (not necessarily strict)
order-preserving BMRS interpretations `ρ : γ × n → α` and `π : α × m → β` (`def:comp`). -/
noncomputable def comp {α β γ F₁ F₂ : Type*} {m n : ℕ} [Fintype γ] [Fintype α] [Fintype F₁]
    (ρ : Interpretation γ α n F₁) (π : Interpretation α β m F₂) :
    Interpretation γ β (m * n) (CompFun (m := m) ρ F₂) :=
  destrictify (strictComp (blankEnrich (strictify ρ)) (strictify π))

/-- General composition preserves well-definedness. -/
theorem comp_wellDefined {α β γ F₁ F₂ : Type*} {m n : ℕ} [Fintype γ] [Fintype α] [Fintype F₁]
    {ρ : Interpretation γ α n F₁} {π : Interpretation α β m F₂}
    (hρ : ρ.WellDefined) (hπ : π.WellDefined) :
    (comp ρ π).WellDefined :=
  destrictify_wellDefined
    (strictComp_strict (blankEnrich_strict (strictify_strict hρ)) (strictify_strict hπ)).wellDefined

/-- Theorem `thm:comp`: for any well-defined order-preserving BMRS interpretations
`ρ : γ × n → α` and `π : α × m → β`, `⟦ρ ⊗ π⟧ = ⟦ρ⟧ ∘ ⟦π⟧`. -/
theorem transduction_comp {α β γ F₁ F₂ : Type*} {m n : ℕ} [Fintype γ] [Fintype α] [Fintype F₁]
    {ρ : Interpretation γ α n F₁} {π : Interpretation α β m F₂}
    (hρ : ρ.WellDefined) (hπ : π.WellDefined) (s : List β) :
    (comp ρ π).transduction s = ρ.transduction (π.transduction s) := by
  have hρ' := strictify_strict hρ
  have hπ' := strictify_strict hπ
  have hρ'b := blankEnrich_strict hρ'
  have hsc := strictComp_strict hρ'b hπ'
  calc
    (comp ρ π).transduction s
        = deleteBlanks ((strictComp (blankEnrich (strictify ρ)) (strictify π)).transduction s) :=
          transduction_destrictify hsc.wellDefined s
    _ = deleteBlanks ((blankEnrich (strictify ρ)).transduction ((strictify π).transduction s)) := by
          rw [transduction_strictComp hρ'b hπ' s]
    _ = deleteBlanks ((strictify ρ).transduction (deleteBlanks ((strictify π).transduction s))) :=
          deleteBlanks_transduction_blankEnrich hρ' ((strictify π).transduction s)
    _ = ρ.transduction (π.transduction s) := by
          rw [deleteBlanks_transduction_strictify hπ s,
            deleteBlanks_transduction_strictify hρ (π.transduction s)]

end Papers.arxiv_2302_03074

end
