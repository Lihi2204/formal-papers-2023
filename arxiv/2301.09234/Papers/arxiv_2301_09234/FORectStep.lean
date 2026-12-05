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

public import Papers.arxiv_2301_09234.FOPlanComplete
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Rectangle Refinement, Mark Languages, and Band-Slice Partition Lemmas

This module provides the semantic building blocks for the inductive step of `polyregular_evalRects`:

* Regularity of single-mark (`markLang1`) and double-mark (`markLang2`) first-order position
  predicates on `Marked Γ` and `Marked (Marked Γ)`.
* Unified rectangle refinement (`refineLvl₁`, `refineLvl₂`, `refineWord`) reducing all top-level
  rectangles (`lvl₁ r + lvl₂ r = N + 1`) to level sum `≤ N` while preserving `ValidRectWord`.
* Extraction of chain level bounds, unique band/prefix extreme pairs (`IsMinBandAt`, `IsMaxBandAt`,
  `IsMaxPrefLtAt`, `IsMaxPrefLeAt`), and convex band-slice partitions from `MatchesPlan`.

## Main definitions

* `Papers.arxiv_2301_09234.markLang1`, `markLang2`: marked-word regular languages for unary and
  binary first-order position predicates.
* `Papers.arxiv_2301_09234.refineLvl₁`, `refineLvl₂`, `refineWord`: level-reducing rectangle
  refinement on `RectAlpha Γ H R`.
* `Papers.arxiv_2301_09234.HasPrefLtAt`, `wfHasPrefLt`: nonemptiness of the strict band prefix
  at a step block start.

## Main results

* `Papers.arxiv_2301_09234.isRegular_markLang1_of_formula1`, `isRegular_markLang2_of_formula2`:
  regularity of 1-mark and 2-mark FO languages.
* `Papers.arxiv_2301_09234.validRectWord_refine`: preservation of `ValidRectWord` and exact
  domain characterization under `refineWord`.
* `Papers.arxiv_2301_09234.matchesPlan_bandChain_lt`, `matchesPlan_slice_partition`: chain level
  extraction and strict convex slice partition for every active band of a matching `StepPlan`.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO
open scoped FirstOrder

private theorem snoc2_0 {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc Fin.elim0 a) b 0 = a := by simp [Fin.snoc]

private theorem snoc2_1 {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc Fin.elim0 a) b 1 = b := by simp [Fin.snoc]

/-! ## Single-mark and double-mark FO languages -/

/-- Language on `Marked Γ` accepting words whose marked position satisfies `P`. -/
@[expose] def markLang1 {Γ : Type*} (P : (w : List Γ) → Fin w.length → Prop) :
    Language (Marked Γ) :=
  { u | ∃ j : Fin u.length, u[j].isRight = true ∧
    P (unmark u) (j.cast (by simp [unmark_eq_map])) }

/-- `markAt w i` belongs to `markLang1 P` iff `P w i`. -/
theorem mem_markLang1_markAt {Γ : Type*} (P : (w : List Γ) → Fin w.length → Prop)
    (w : List Γ) (i : Fin w.length) :
    markAt w i ∈ markLang1 P ↔ P w i := by
  constructor
  · rintro ⟨j, hj, hP⟩
    have hj_eq : j.1 = i.1 := by
      rw [Fin.getElem_fin, markAt_getElem w i j.2] at hj
      by_cases h : j.1 = i.1
      · exact h
      · simp [h] at hj
    have hdep : ∀ (u₀ : List Γ) (hu : u₀ = w) (k : Fin u₀.length), k.1 = i.1 →
        P u₀ k → P w i := by
      intro u₀ hu; subst hu; intro k hk h; exact (Fin.ext hk) ▸ h
    exact hdep (unmark (markAt w i)) (unmark_markAt w i) (j.cast (by simp [unmark_eq_map]))
      (by simpa using hj_eq) hP
  · intro hP
    let j : Fin (markAt w i).length := i.cast (markAt_length w i).symm
    refine ⟨j, ?_, ?_⟩
    · rw [Fin.getElem_fin, markAt_getElem w i j.2]; simp [j]
    · have hdep : ∀ (u₀ : List Γ) (hu : u₀ = w) (k : Fin u₀.length), k.1 = i.1 →
          P w i → P u₀ k := by
        intro u₀ hu; subst hu; intro k hk h; exact (Fin.ext hk.symm) ▸ h
      exact hdep (unmark (markAt w i)) (unmark_markAt w i) (j.cast (by simp [unmark_eq_map]))
        (by simp [j]) hP

/-- Every unary word formula `φ : Formula (Fin 1)` defines a regular `markLang1`. -/
theorem isRegular_markLang1_of_formula1 {Γ : Type*} [Finite Γ]
    (φ : (wordLanguage Γ).Formula (Fin 1))
    (P : (w : List Γ) → Fin w.length → Prop)
    (hP : ∀ w i, wfSat w φ ![i] ↔ P w i) :
    (markLang1 P).IsRegular := by
  have hreg := isRegular_markAt_of_fo (wfCall1 φ (wfBVar 0))
  suffices heq : markLang1 P = { u : List (Marked Γ) |
      ∃ j : Fin u.length, u[j].isRight = true ∧
        wfEval (unmark u) (wfCall1 φ (wfBVar 0)) Empty.elim
          (fun _ => j.cast (by simp [unmark_eq_map])) } by
    rw [heq]; exact hreg
  ext u
  change (∃ j : Fin u.length, u[j].isRight = true ∧
      P (unmark u) (j.cast (by simp [unmark_eq_map]))) ↔
    (∃ j : Fin u.length, u[j].isRight = true ∧
      wfEval (unmark u) (wfCall1 φ (wfBVar 0)) Empty.elim
        (fun _ => j.cast (by simp [unmark_eq_map])))
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rw [wfEval_wfCall1, wfTermEval_wfBVar, hP]

/-- Language on `Marked (Marked Γ)` accepting words whose outer mark `t` and inner mark `z`
satisfy `P (unmark (unmark u)) t z`. -/
@[expose] def markLang2 {Γ : Type*}
    (P : (w : List Γ) → Fin w.length → Fin w.length → Prop) :
    Language (Marked (Marked Γ)) :=
  { u | ∃ t z : Fin u.length,
    (Sum.elim id id u[t]).isRight = true ∧
    u[z].isRight = true ∧
    P (unmark (unmark u)) (t.cast (by simp [unmark_eq_map])) (z.cast (by simp [unmark_eq_map])) }

/-- `markAt (markAt w t) z` belongs to `markLang2 P` iff `P w t (z.cast _)`. -/
theorem mem_markLang2_markAt {Γ : Type*}
    (P : (w : List Γ) → Fin w.length → Fin w.length → Prop)
    (w : List Γ) (t : Fin w.length) (z : Fin (markAt w t).length) :
    markAt (markAt w t) z ∈ markLang2 P ↔ P w t (z.cast (markAt_length w t)) := by
  have hun : unmark (unmark (markAt (markAt w t) z)) = w := by
    rw [unmark_markAt, unmark_markAt]
  constructor
  · rintro ⟨t', z', ht', hz', hP⟩
    have hz_eq : z'.1 = z.1 := by
      rw [Fin.getElem_fin, markAt_getElem (markAt w t) z z'.2] at hz'
      by_cases h : z'.1 = z.1
      · exact h
      · simp [h] at hz'
    have ht_eq : t'.1 = t.1 := by
      rw [Fin.getElem_fin, markAt_getElem (markAt w t) z t'.2] at ht'
      have ht_len : t'.1 < (markAt w t).length := by simpa [markAt_length] using t'.2
      have h1 : Sum.elim id id (if t'.1 = z.1 then Sum.inr (markAt w t)[t'.1]
          else Sum.inl (markAt w t)[t'.1]) = (markAt w t)[t'.1] := by
        split_ifs <;> rfl
      rw [h1, markAt_getElem w t ht_len] at ht'
      by_cases h : t'.1 = t.1
      · exact h
      · simp [h] at ht'
    have hdep : ∀ (u₀ : List Γ) (hu : w = u₀) (k₁ k₂ : Fin u₀.length),
        k₁.1 = t.1 → k₂.1 = z.1 → P u₀ k₁ k₂ → P w t (z.cast (markAt_length w t)) := by
      intro u₀ hu; cases hu; intro k₁ k₂ hk₁ hk₂ h
      have h1 : k₁ = t := Fin.ext hk₁
      have h2 : k₂ = z.cast (markAt_length w t) := Fin.ext hk₂
      rw [h1, h2] at h; exact h
    exact hdep _ hun.symm _ _ (by simpa using ht_eq) (by simpa using hz_eq) hP
  · intro hP
    let t' : Fin (markAt (markAt w t) z).length :=
      t.cast (by rw [markAt_length, markAt_length])
    let z' : Fin (markAt (markAt w t) z).length := z.cast (markAt_length _ z).symm
    refine ⟨t', z', ?_, ?_, ?_⟩
    · rw [Fin.getElem_fin, markAt_getElem (markAt w t) z t'.2]
      have ht_len : t'.1 < (markAt w t).length := by simpa [markAt_length] using t'.2
      have h1 : Sum.elim id id (if t'.1 = z.1 then Sum.inr (markAt w t)[t'.1]
          else Sum.inl (markAt w t)[t'.1]) = (markAt w t)[t'.1] := by
        split_ifs <;> rfl
      rw [h1, markAt_getElem w t ht_len]
      simp [t']
    · rw [Fin.getElem_fin, markAt_getElem (markAt w t) z z'.2]
      simp [z']
    · have hdep : ∀ (u₀ : List Γ) (hu : w = u₀) (k₁ k₂ : Fin u₀.length),
          k₁.1 = t.1 → k₂.1 = z.1 → P w t (z.cast (markAt_length w t)) → P u₀ k₁ k₂ := by
        intro u₀ hu; cases hu; intro k₁ k₂ hk₁ hk₂ h
        have h1 : k₁ = t := Fin.ext hk₁
        have h2 : k₂ = z.cast (markAt_length w t) := Fin.ext hk₂
        rw [h1, h2]; exact h
      exact hdep _ hun.symm _ _ (by simp [t']) (by simp [z']) hP

/-- Every binary word formula `φ : Formula (Fin 2)` defines a regular `markLang2`. -/
theorem isRegular_markLang2_of_formula2 {Γ : Type*} [Finite Γ]
    (φ : (wordLanguage Γ).Formula (Fin 2))
    (P : (w : List Γ) → Fin w.length → Fin w.length → Prop)
    (hP : ∀ w t z, wfSat w φ ![t, z] ↔ P w t z) :
    (markLang2 P).IsRegular := by
  let _ := Fintype.ofFinite Γ
  let π₁ : Marked (Marked Γ) → Marked Γ := Sum.elim id id
  let π₂ : Marked (Marked Γ) → Γ := fun x => Sum.elim id id (Sum.elim id id x)
  let ψ : (wordLanguage (Marked (Marked Γ))).Sentence :=
    ∃' (∃' (wfLetterPred (fun x => (π₁ x).isRight) (wfBVar 0) ⊓
      wfLetterPred Sum.isRight (wfBVar 1) ⊓
      wfPullback π₂ (wfCall2 φ (wfBVar 0) (wfBVar 1))))
  refine isRegular_of_wfSat_sentence ψ fun u => ?_
  rw [wfSat_iff_wfEval]
  change (∃ t z : Fin u.length, (π₁ u[t]).isRight = true ∧ u[z].isRight = true ∧
      P (unmark (unmark u)) (t.cast (by simp [unmark_eq_map])) (z.cast (by simp [unmark_eq_map]))) ↔
    wfEval u ψ Empty.elim Fin.elim0
  simp only [ψ, wfEval_ex, wfEval_inf, wfEval_wfLetterPred, wfTermEval_wfBVar, snoc2_0, snoc2_1,
    and_assoc]
  refine exists_congr fun t => exists_congr fun z =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [wfEval_wfPullback π₂ u (wfCall2 φ (wfBVar 0) (wfBVar 1)),
    wfEval_wfCall2, wfTermEval_wfBVar, wfTermEval_wfBVar, snoc2_0, snoc2_1]
  have hu : u.map π₂ = unmark (unmark u) := by
    simp [unmark_eq_map, π₂, List.map_map, Function.comp_def]
  have hcast : ∀ (u₀ : List Γ) (hu₀ : u₀ = unmark (unmark u)) (k₁ k₂ : Fin u₀.length),
      k₁.1 = t.1 → k₂.1 = z.1 →
      (P (unmark (unmark u)) (t.cast (by simp [unmark_eq_map])) (z.cast (by simp [unmark_eq_map])) ↔
        wfSat u₀ φ ![k₁, k₂]) := by
    intro u₀ hu₀; subst hu₀; intro k₁ k₂ hk₁ hk₂
    have h1 : k₁ = t.cast (by simp [unmark_eq_map]) := Fin.ext hk₁
    have h2 : k₂ = z.cast (by simp [unmark_eq_map]) := Fin.ext hk₂
    rw [h1, h2, hP]
  exact hcast (u.map π₂) hu _ _ rfl rfl

/-! ## Strict-prefix nonemptiness predicate `HasPrefLtAt` -/

/-- Whether the strict prefix `BandPrefLtAt m w tStart` is nonempty. -/
@[expose] def HasPrefLtAt {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart : Fin w.length) : Prop :=
  ∃ x y : Fin w.length, BandPrefLtAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y

/-- FO formula for `HasPrefLtAt` (free var `tStart`). -/
noncomputable def wfHasPrefLt {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C)))) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) :=
  ∃' (∃' (wfCall3 (wfBandPrefLt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
    (wfVar 0) (wfBVar 0) (wfBVar 1)))

theorem wfSat_wfHasPrefLt {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart : Fin w.length) :
    wfSat w (wfHasPrefLt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) ![tStart] ↔
      HasPrefLtAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart := by
  rw [wfSat_iff_wfEval]
  simp only [wfHasPrefLt, HasPrefLtAt, wfEval_ex, wfEval_wfCall3, wfTermEval_wfVar,
    wfTermEval_wfBVar, snoc2_0, snoc2_1, Matrix.cons_val_zero, wfSat_wfBandPrefLt]

/-! ## Unified rectangle refinement (`refineLvl₁`, `refineLvl₂`, `refineWord`) -/

/-- Refined first-coordinate levels for `R + R` rectangles (splitting top-level sum `N + 1`). -/
@[expose] def refineLvl₁ {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (r' : Fin (R + R)) : Fin (H + 1) :=
  if hr : r'.1 < R then
    let r : Fin R := ⟨r'.1, hr⟩
    if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then lvl₁ r
    else if h : 0 < (lvl₁ r).1 then ⟨(lvl₁ r).1 - 1, by have := (lvl₁ r).2; omega⟩
    else 0
  else
    let r : Fin R := ⟨r'.1 - R, by have := r'.2; omega⟩
    if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then 0
    else if 0 < (lvl₂ r).1 then lvl₁ r
    else 0

/-- Refined second-coordinate levels for `R + R` rectangles (splitting top-level sum `N + 1`). -/
@[expose] def refineLvl₂ {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (r' : Fin (R + R)) : Fin (H + 1) :=
  if hr : r'.1 < R then
    let r : Fin R := ⟨r'.1, hr⟩
    if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then lvl₂ r
    else if 0 < (lvl₁ r).1 then lvl₂ r
    else 0
  else
    let r : Fin R := ⟨r'.1 - R, by have := r'.2; omega⟩
    if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then 0
    else if h : 0 < (lvl₂ r).1 then ⟨(lvl₂ r).1 - 1, by have := (lvl₂ r).2; omega⟩
    else 0

private theorem refineLvl₁_lt {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    {r' : Fin (R + R)} (hr : r'.1 < R) :
    let r : Fin R := ⟨r'.1, hr⟩
    refineLvl₁ N lvl₁ lvl₂ r' =
      if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then lvl₁ r
      else if h : 0 < (lvl₁ r).1 then ⟨(lvl₁ r).1 - 1, by have := (lvl₁ r).2; omega⟩
      else 0 := by
  simp [refineLvl₁, hr]

private theorem refineLvl₁_ge {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    {r' : Fin (R + R)} (hr : ¬ r'.1 < R) :
    let r : Fin R := ⟨r'.1 - R, by have := r'.2; omega⟩
    refineLvl₁ N lvl₁ lvl₂ r' =
      if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then 0
      else if 0 < (lvl₂ r).1 then lvl₁ r
      else 0 := by
  simp [refineLvl₁, hr]

private theorem refineLvl₂_lt {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    {r' : Fin (R + R)} (hr : r'.1 < R) :
    let r : Fin R := ⟨r'.1, hr⟩
    refineLvl₂ N lvl₁ lvl₂ r' =
      if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then lvl₂ r
      else if 0 < (lvl₁ r).1 then lvl₂ r
      else 0 := by
  simp [refineLvl₂, hr]

private theorem refineLvl₂_ge {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    {r' : Fin (R + R)} (hr : ¬ r'.1 < R) :
    let r : Fin R := ⟨r'.1 - R, by have := r'.2; omega⟩
    refineLvl₂ N lvl₁ lvl₂ r' =
      if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then 0
      else if h : 0 < (lvl₂ r).1 then ⟨(lvl₂ r).1 - 1, by have := (lvl₂ r).2; omega⟩
      else 0 := by
  simp [refineLvl₂, hr]

/-- Every refined rectangle has total level sum `≤ N`. -/
theorem refineLvl_sum_le {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (hlvl : ∀ r : Fin R, (lvl₁ r).1 + (lvl₂ r).1 ≤ N + 1) :
    ∀ r' : Fin (R + R), (refineLvl₁ N lvl₁ lvl₂ r').1 + (refineLvl₂ N lvl₁ lvl₂ r').1 ≤ N := by
  intro r'
  by_cases hr : r'.1 < R
  · rw [refineLvl₁_lt N lvl₁ lvl₂ hr, refineLvl₂_lt N lvl₁ lvl₂ hr]
    let r : Fin R := ⟨r'.1, hr⟩
    change (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then lvl₁ r
      else if h : 0 < (lvl₁ r).1 then ⟨(lvl₁ r).1 - 1, by have := (lvl₁ r).2; omega⟩ else 0).1 +
      (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then lvl₂ r
        else if 0 < (lvl₁ r).1 then lvl₂ r else 0).1 ≤ N
    by_cases hle : (lvl₁ r).1 + (lvl₂ r).1 ≤ N
    · simp only [hle, ↓reduceIte]
    · have := hlvl r
      by_cases h1 : 0 < (lvl₁ r).1
      · simp only [hle, ↓reduceIte, h1, ↓reduceDIte]; omega
      · simp [hle, h1]
  · rw [refineLvl₁_ge N lvl₁ lvl₂ hr, refineLvl₂_ge N lvl₁ lvl₂ hr]
    let r : Fin R := ⟨r'.1 - R, by have := r'.2; omega⟩
    change (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then (0 : Fin (H + 1))
      else if 0 < (lvl₂ r).1 then lvl₁ r else 0).1 +
      (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then (0 : Fin (H + 1))
        else if h : 0 < (lvl₂ r).1 then ⟨(lvl₂ r).1 - 1, by have := (lvl₂ r).2; omega⟩
        else 0).1 ≤ N
    by_cases hle : (lvl₁ r).1 + (lvl₂ r).1 ≤ N
    · simp [hle]
    · have := hlvl r
      by_cases h2 : 0 < (lvl₂ r).1
      · simp only [hle, ↓reduceIte, h2, ↓reduceDIte]; omega
      · simp [hle, h2]

/-- Letter-level rectangle membership refinement at position `z` using precomputed `fixed` and
`win` boolean flags indexed by `k : Fin H` and new endpoint flags `marks : Fin 4 → Bool`. -/
@[expose] def refineLetter {Γ : Type*} {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (c : RectAlpha Γ H R) (fixed win : Fin H → Bool) (marks : Fin 4 → Bool) :
    RectAlpha Γ H (R + R) :=
  (c.1, c.2.1,
    fun r' =>
      if hr : r'.1 < R then
        let r : Fin R := ⟨r'.1, hr⟩
        if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then c.2.2.1 r
        else if h : 0 < (lvl₁ r).1 then
          let k : Fin H := ⟨(lvl₁ r).1 - 1, by have := (lvl₁ r).2; omega⟩
          ((c.2.2.1 r).1 && (fixed k || win k), (c.2.2.1 r).2)
        else (false, false)
      else
        let r : Fin R := ⟨r'.1 - R, by have := r'.2; omega⟩
        if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then (false, false)
        else if h : 0 < (lvl₂ r).1 then
          let k : Fin H := ⟨(lvl₂ r).1 - 1, by have := (lvl₂ r).2; omega⟩
          ((c.2.2.1 r).1, (c.2.2.1 r).2 && (fixed k || win k))
        else (false, false),
    marks)

/-- Word-level rectangle refinement applying `refineLetter` pointwise to `w`. -/
@[expose] def refineWord {Γ : Type*} {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R))
    (fixed win : Fin w.length → Fin H → Bool) (marks : Fin w.length → Fin 4 → Bool) :
    List (RectAlpha Γ H (R + R)) :=
  List.ofFn fun i : Fin w.length => refineLetter N lvl₁ lvl₂ w[i] (fixed i) (win i) (marks i)

theorem refineWord_length {Γ : Type*} {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (fixed win : Fin w.length → Fin H → Bool)
    (marks : Fin w.length → Fin 4 → Bool) :
    (refineWord N lvl₁ lvl₂ w fixed win marks).length = w.length := by
  simp [refineWord]

theorem refineWord_getElem_nat {Γ : Type*} {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (fixed win : Fin w.length → Fin H → Bool)
    (marks : Fin w.length → Fin 4 → Bool) {i : ℕ} (hi : i < w.length) :
    (refineWord N lvl₁ lvl₂ w fixed win marks)[i]'(by rw [refineWord_length]; exact hi) =
      refineLetter N lvl₁ lvl₂ w[i] (fixed ⟨i, hi⟩) (win ⟨i, hi⟩) (marks ⟨i, hi⟩) := by
  simp [refineWord]

theorem refineLetter_marks {Γ : Type*} {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (c : RectAlpha Γ H R) (fixed win : Fin H → Bool) (marks : Fin 4 → Bool) (e : Fin 4) :
    (refineLetter N lvl₁ lvl₂ c fixed win marks).2.2.2 e = marks e := rfl

theorem refineWord_map_fst {Γ : Type*} {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (fixed win : Fin w.length → Fin H → Bool)
    (marks : Fin w.length → Fin 4 → Bool) :
    (refineWord N lvl₁ lvl₂ w fixed win marks).map Prod.fst = w.map Prod.fst := by
  refine List.ext_getElem (by simp [refineWord]) fun i hi1 hi2 => ?_
  simp [refineWord, refineLetter]

private theorem refineWord_getElem {Γ : Type*} {H R : ℕ} (N : ℕ)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (w : List (RectAlpha Γ H R))
    (fixed win : Fin w.length → Fin H → Bool) (marks : Fin w.length → Fin 4 → Bool)
    (i : Fin (refineWord N lvl₁ lvl₂ w fixed win marks).length) :
    (refineWord N lvl₁ lvl₂ w fixed win marks)[i] =
      refineLetter N lvl₁ lvl₂ w[i.cast (refineWord_length N lvl₁ lvl₂ w fixed win marks)]
        (fixed (i.cast (refineWord_length N lvl₁ lvl₂ w fixed win marks)))
        (win (i.cast (refineWord_length N lvl₁ lvl₂ w fixed win marks)))
        (marks (i.cast (refineWord_length N lvl₁ lvl₂ w fixed win marks))) := by
  rw [Fin.getElem_fin]; simp only [refineWord, List.getElem_ofFn]; rfl

private theorem refineWord_getElem_cast {Γ : Type*} {H R : ℕ} (N : ℕ)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (w : List (RectAlpha Γ H R))
    (fixed win : Fin w.length → Fin H → Bool) (marks : Fin w.length → Fin 4 → Bool)
    (x : Fin w.length) :
    (refineWord N lvl₁ lvl₂ w fixed win marks)[x.cast
        (refineWord_length N lvl₁ lvl₂ w fixed win marks).symm] =
      refineLetter N lvl₁ lvl₂ w[x] (fixed x) (win x) (marks x) := by
  rw [refineWord_getElem]; rfl

private theorem refineLetter_lt_le {Γ : Type*} {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (c : RectAlpha Γ H R) (fixed win : Fin H → Bool) (marks : Fin 4 → Bool)
    {r' : Fin (R + R)} (hr : r'.1 < R) (hle : (lvl₁ ⟨r'.1, hr⟩).1 + (lvl₂ ⟨r'.1, hr⟩).1 ≤ N) :
    (refineLetter N lvl₁ lvl₂ c fixed win marks).2.2.1 r' = c.2.2.1 ⟨r'.1, hr⟩ := by
  simp only [refineLetter, hr, ↓reduceDIte, hle, ↓reduceIte]

private theorem refineLetter_lt_gt_pos {Γ : Type*} {H R : ℕ} (N : ℕ)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (c : RectAlpha Γ H R) (fixed win : Fin H → Bool) (marks : Fin 4 → Bool)
    {r' : Fin (R + R)} (hr : r'.1 < R) (hle : ¬ (lvl₁ ⟨r'.1, hr⟩).1 + (lvl₂ ⟨r'.1, hr⟩).1 ≤ N)
    (h1 : 0 < (lvl₁ ⟨r'.1, hr⟩).1) :
    let r : Fin R := ⟨r'.1, hr⟩
    let k : Fin H := ⟨(lvl₁ r).1 - 1, by have := (lvl₁ r).2; omega⟩
    (refineLetter N lvl₁ lvl₂ c fixed win marks).2.2.1 r' =
      ((c.2.2.1 r).1 && (fixed k || win k), (c.2.2.1 r).2) := by
  simp only [refineLetter, hr, ↓reduceDIte, hle, ↓reduceIte, h1]

private theorem refineLetter_lt_gt_zero {Γ : Type*} {H R : ℕ} (N : ℕ)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (c : RectAlpha Γ H R) (fixed win : Fin H → Bool) (marks : Fin 4 → Bool)
    {r' : Fin (R + R)} (hr : r'.1 < R) (hle : ¬ (lvl₁ ⟨r'.1, hr⟩).1 + (lvl₂ ⟨r'.1, hr⟩).1 ≤ N)
    (h1 : ¬ 0 < (lvl₁ ⟨r'.1, hr⟩).1) :
    (refineLetter N lvl₁ lvl₂ c fixed win marks).2.2.1 r' = (false, false) := by
  simp only [refineLetter, hr, ↓reduceDIte, hle, ↓reduceIte, h1]

private theorem refineLetter_ge_le {Γ : Type*} {H R : ℕ} (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (c : RectAlpha Γ H R) (fixed win : Fin H → Bool) (marks : Fin 4 → Bool)
    {r' : Fin (R + R)} (hr : ¬ r'.1 < R)
    (hle : (lvl₁ ⟨r'.1 - R, by have := r'.2; omega⟩).1 +
      (lvl₂ ⟨r'.1 - R, by have := r'.2; omega⟩).1 ≤ N) :
    (refineLetter N lvl₁ lvl₂ c fixed win marks).2.2.1 r' = (false, false) := by
  simp only [refineLetter, hr, ↓reduceDIte, hle, ↓reduceIte]

private theorem refineLetter_ge_gt_pos {Γ : Type*} {H R : ℕ} (N : ℕ)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (c : RectAlpha Γ H R) (fixed win : Fin H → Bool) (marks : Fin 4 → Bool)
    {r' : Fin (R + R)} (hr : ¬ r'.1 < R)
    (hle : ¬ (lvl₁ ⟨r'.1 - R, by have := r'.2; omega⟩).1 +
      (lvl₂ ⟨r'.1 - R, by have := r'.2; omega⟩).1 ≤ N)
    (h2 : 0 < (lvl₂ ⟨r'.1 - R, by have := r'.2; omega⟩).1) :
    let r : Fin R := ⟨r'.1 - R, by have := r'.2; omega⟩
    let k : Fin H := ⟨(lvl₂ r).1 - 1, by have := (lvl₂ r).2; omega⟩
    (refineLetter N lvl₁ lvl₂ c fixed win marks).2.2.1 r' =
      ((c.2.2.1 r).1, (c.2.2.1 r).2 && (fixed k || win k)) := by
  simp only [refineLetter, hr, ↓reduceDIte, hle, ↓reduceIte, h2]

private theorem refineLetter_ge_gt_zero {Γ : Type*} {H R : ℕ} (N : ℕ)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (c : RectAlpha Γ H R) (fixed win : Fin H → Bool) (marks : Fin 4 → Bool)
    {r' : Fin (R + R)} (hr : ¬ r'.1 < R)
    (hle : ¬ (lvl₁ ⟨r'.1 - R, by have := r'.2; omega⟩).1 +
      (lvl₂ ⟨r'.1 - R, by have := r'.2; omega⟩).1 ≤ N)
    (h2 : ¬ 0 < (lvl₂ ⟨r'.1 - R, by have := r'.2; omega⟩).1) :
    (refineLetter N lvl₁ lvl₂ c fixed win marks).2.2.1 r' = (false, false) := by
  simp only [refineLetter, hr, ↓reduceDIte, hle, ↓reduceIte, h2]

private theorem sameBlock_refineWord_iff {Γ : Type*} {H R : ℕ} (N : ℕ)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (w : List (RectAlpha Γ H R))
    (fixed win : Fin w.length → Fin H → Bool) (marks : Fin w.length → Fin 4 → Bool)
    (L : Fin (H + 1)) (x y : Fin (refineWord N lvl₁ lvl₂ w fixed win marks).length) :
    SameBlock (refineWord N lvl₁ lvl₂ w fixed win marks) L x y ↔
      SameBlock w L (x.cast (refineWord_length N lvl₁ lvl₂ w fixed win marks))
        (y.cast (refineWord_length N lvl₁ lvl₂ w fixed win marks)) := by
  rw [sameBlock_iff]
  have hlen := refineWord_length N lvl₁ lvl₂ w fixed win marks
  constructor
  · intro h z hz
    have h1 := h (z.cast hlen.symm) hz
    rw [refineWord_getElem_cast] at h1
    exact h1
  · intro h z hz
    have h1 := h (z.cast hlen) hz
    rw [refineWord_getElem]
    exact h1

private theorem blockStart_refineWord_iff {Γ : Type*} {H R : ℕ} (N : ℕ)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (w : List (RectAlpha Γ H R))
    (fixed win : Fin w.length → Fin H → Bool) (marks : Fin w.length → Fin 4 → Bool)
    (L : Fin (H + 1)) (x : Fin (refineWord N lvl₁ lvl₂ w fixed win marks).length) :
    BlockStart (refineWord N lvl₁ lvl₂ w fixed win marks) L x ↔
      BlockStart w L (x.cast (refineWord_length N lvl₁ lvl₂ w fixed win marks)) := by
  rw [blockStart_iff]
  have hlen := refineWord_length N lvl₁ lvl₂ w fixed win marks
  constructor
  · intro h y hy hs
    have hs' : SameBlock (refineWord N lvl₁ lvl₂ w fixed win marks) L (y.cast hlen.symm) x := by
      rw [sameBlock_refineWord_iff]; exact hs
    exact h (y.cast hlen.symm) hy hs'
  · intro h y hy hs
    rw [sameBlock_refineWord_iff] at hs
    exact h (y.cast hlen) hy hs

/-- Endpoint cardinality bound `≤ 1` extracted directly from `ValidRectWord`. -/
theorem validRectWord_endCard_le {Γ Ω : Type*} [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) [Fintype (wordCon Γ (I.qRank + 2)).Quotient]
    {colIso : FullCol (wordCon Γ (I.qRank + 2)).Quotient ≃o Fin H}
    {lvl₁ lvl₂ : Fin R → Fin (H + 1)} {hasLo hasHi : Bool} {w : List (RectAlpha Γ H R)}
    (hvalid : ValidRectWord I colIso C lvl₁ lvl₂ hasLo hasHi w) :
    ∀ e : Fin 4, finCard (fun z : Fin w.length => w[z].2.2.2 e = true) ≤ 1 := by
  classical
  have huniq : ∀ (P : Fin w.length → Prop), (∃! z, P z) → finCard P ≤ 1 := by
    intro P ⟨z₀, _, hu⟩
    rw [finCard_eq_filter_card]
    have hsub : (Finset.univ.filter P) ⊆ {z₀} := fun z hz =>
      Finset.mem_singleton.2 (hu z (Finset.mem_filter.1 hz).2)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hempty : ∀ (P : Fin w.length → Prop), (∀ z, ¬ P z) → finCard P ≤ 1 := by
    intro P hno
    rw [finCard_eq_filter_card]
    have hem : Finset.univ.filter P = ∅ :=
      Finset.eq_empty_iff_forall_notMem.2 fun z hz => hno z (Finset.mem_filter.1 hz).2
    rw [hem]; simp
  intro e
  fin_cases e
  · cases hlo : hasLo
    · exact hempty _ fun z => by
        change ¬ w[z].2.2.2 0 = true; rw [(hvalid.2.2.2.2.2.1 hlo z).1]; decide
    · exact huniq _ (hvalid.2.2.2.2.1 hlo).1
  · cases hlo : hasLo
    · exact hempty _ fun z => by
        change ¬ w[z].2.2.2 1 = true; rw [(hvalid.2.2.2.2.2.1 hlo z).2]; decide
    · exact huniq _ (hvalid.2.2.2.2.1 hlo).2.1
  · cases hhi : hasHi
    · exact hempty _ fun z => by
        change ¬ w[z].2.2.2 2 = true; rw [(hvalid.2.2.2.2.2.2.2 hhi z).1]; decide
    · exact huniq _ (hvalid.2.2.2.2.2.2.1 hhi).1
  · cases hhi : hasHi
    · exact hempty _ fun z => by
        change ¬ w[z].2.2.2 3 = true; rw [(hvalid.2.2.2.2.2.2.2 hhi z).2]; decide
    · exact huniq _ (hvalid.2.2.2.2.2.2.1 hhi).2.1

/-- Unified preservation of `ValidRectWord` under `refineWord`: works for both gaps (`win = false`)
and band slices (`win` = `InWin48At` on the band's primary level). -/
theorem validRectWord_refine {Γ Ω : Type*} [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) [Fintype (wordCon Γ (I.qRank + 2)).Quotient]
    {colIso : FullCol (wordCon Γ (I.qRank + 2)).Quotient ≃o Fin H}
    {N : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)} {hasLo hasHi hasLo' hasHi' : Bool}
    {w : List (RectAlpha Γ H R)}
    (hvalid : ValidRectWord I colIso C lvl₁ lvl₂ hasLo hasHi w)
    (fixed win : Fin w.length → Fin H → Bool) (marks : Fin w.length → Fin 4 → Bool)
    (hfixed : ∀ z k, fixed z k = true ↔ FixedSide lvl₁ lvl₂ w k z)
    (hwin_congr : ∀ k x y, SameBlock w k.castSucc x y → win x k = win y k)
    (hwin_card : ∀ k, finCard (fun z : Fin w.length =>
      BlockStart w k.castSucc z ∧ win z k = true) ≤ bandGap)
    (hlo' : hasLo' = true →
      (∃! l₁ : Fin w.length, marks l₁ 0 = true) ∧
      (∃! l₂ : Fin w.length, marks l₂ 1 = true) ∧
      ∀ l₁ l₂ : Fin w.length, marks l₁ 0 = true → marks l₂ 1 = true →
        (l₁.cast (List.length_map Prod.fst).symm, l₂.cast (List.length_map Prod.fst).symm) ∈
          I.dom (w.map Prod.fst))
    (hlo'_f : hasLo' = false → ∀ z : Fin w.length, marks z 0 = false ∧ marks z 1 = false)
    (hhi' : hasHi' = true →
      (∃! h₁ : Fin w.length, marks h₁ 2 = true) ∧
      (∃! h₂ : Fin w.length, marks h₂ 3 = true) ∧
      ∀ h₁ h₂ : Fin w.length, marks h₁ 2 = true → marks h₂ 3 = true →
        (h₁.cast (List.length_map Prod.fst).symm, h₂.cast (List.length_map Prod.fst).symm) ∈
          I.dom (w.map Prod.fst))
    (hhi'_f : hasHi' = false → ∀ z : Fin w.length, marks z 2 = false ∧ marks z 3 = false) :
    ValidRectWord I colIso (C + 256 * (6 * R * C + 4) + bandGap)
      (refineLvl₁ N lvl₁ lvl₂) (refineLvl₂ N lvl₁ lvl₂) hasLo' hasHi'
      (refineWord N lvl₁ lvl₂ w fixed win marks) := by
  classical
  let w' := refineWord N lvl₁ lvl₂ w fixed win marks
  have hwlen : w'.length = w.length := refineWord_length N lvl₁ lvl₂ w fixed win marks
  have huf : w'.map Prod.fst = w.map Prod.fst := refineWord_map_fst N lvl₁ lvl₂ w fixed win marks
  have hfixed_congr : ∀ k x y, SameBlock w k.castSucc x y → fixed x k = fixed y k := by
    intro k x y hs
    exact Bool.eq_iff_iff.2 ((hfixed x k).trans
      ((fixedSide_congr hvalid.2.2.1 hs).trans (hfixed y k).symm))
  have hfixed_card : ∀ k : Fin H,
      finCard (fun z : Fin w.length => BlockStart w k.castSucc z ∧ fixed z k = true) ≤
        256 * (6 * R * C + 4) := by
    intro k
    have h1 := fixedSide_blocks_le hvalid.2.2.1 hvalid.2.2.2.1 (validRectWord_endCard_le I hvalid) k
    rwa [← finCard_congr fun z => and_congr_right fun _ => hfixed z k] at h1
  have hfinCard_cast : ∀ (P : Fin w'.length → Prop) (Q : Fin w.length → Prop),
      (∀ z : Fin w'.length, P z ↔ Q (z.cast hwlen)) → finCard P = finCard Q := by
    intro P Q hPQ
    rw [finCard_eq_filter_card, finCard_eq_filter_card]
    refine Finset.card_bij (fun z _ => z.cast hwlen)
      (fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hPQ z).1 (Finset.mem_filter.1 hz).2⟩)
      (fun z₁ _ z₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun z hz => ⟨z.cast hwlen.symm, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hPQ _).2 (by simpa using (Finset.mem_filter.1 hz).2)⟩, Fin.ext rfl⟩)
  have hand_or_card : ∀ (k : Fin H) (b : Fin w.length → Bool),
      finCard (fun z : Fin w.length =>
        BlockStart w k.castSucc z ∧ (b z && (fixed z k || win z k)) = true) ≤
      C + 256 * (6 * R * C + 4) + bandGap := by
    intro k b
    have hf := hfixed_card k
    have hw := hwin_card k
    rw [finCard_eq_filter_card] at hf hw ⊢
    let A := Finset.univ.filter fun z : Fin w.length =>
      BlockStart w k.castSucc z ∧ fixed z k = true
    let B := Finset.univ.filter fun z : Fin w.length =>
      BlockStart w k.castSucc z ∧ win z k = true
    have hsub : (Finset.univ.filter fun z : Fin w.length =>
          BlockStart w k.castSucc z ∧ (b z && (fixed z k || win z k)) = true) ⊆ A ∪ B := by
      intro z hz
      rcases (Finset.mem_filter.1 hz).2 with ⟨hst, hcond⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
      rcases hcond.2 with hf' | hw'
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hst, hf'⟩))
      · exact Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, hst, hw'⟩))
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le A B)
    change A.card ≤ _ at hf
    change B.card ≤ _ at hw
    omega
  have hfalse_card : ∀ (L : Fin (H + 1)) (P : Fin w'.length → Prop),
      (∀ z, ¬ P z) → finCard (fun z => BlockStart w' L z ∧ P z) ≤
        C + 256 * (6 * R * C + 4) + bandGap := by
    intro L P hno
    rw [finCard_eq_filter_card]
    have hem : (Finset.univ.filter fun z => BlockStart w' L z ∧ P z) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.2 fun z hz => hno z (Finset.mem_filter.1 hz).2.2
    rw [hem]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Represents
    rw [huf]; exact hvalid.1
  · -- 2. Colcombet colors
    intro i
    have hcol := hvalid.2.1 (i.cast hwlen)
    have hcast_eq : ∀ (u' : List Γ) (hu' : u' = w.map Prod.fst) (j : Fin u'.length),
        j.1 = i.1 →
        colIso (colcombetFull (wordConMap Γ (I.qRank + 2)) u' j) = w[i.cast hwlen].2.1 := by
      intro u' hu'; subst hu'; intro j hj
      have hj' : j = (i.cast hwlen).cast (List.length_map Prod.fst).symm := Fin.ext hj
      rw [hj']; exact hcol
    have h1 := hcast_eq (w'.map Prod.fst) huf (i.cast (List.length_map Prod.fst).symm) rfl
    rw [refineWord_getElem]; exact h1
  · -- 3. Block constancy
    intro r'
    by_cases hr : r'.1 < R
    · rw [refineLvl₁_lt N lvl₁ lvl₂ hr, refineLvl₂_lt N lvl₁ lvl₂ hr]
      let r : Fin R := ⟨r'.1, hr⟩
      by_cases hle : (lvl₁ r).1 + (lvl₂ r).1 ≤ N
      · change (∀ x y, SameBlock w' (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then lvl₁ r else _) x y → _) ∧
          (∀ x y, SameBlock w' (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then lvl₂ r else _) x y → _)
        simp only [hle, ↓reduceIte]
        refine ⟨fun x y hs => ?_, fun x y hs => ?_⟩
        · have hs' := (sameBlock_refineWord_iff N lvl₁ lvl₂ w fixed win marks _ x y).1 hs
          rw [refineWord_getElem, refineWord_getElem, refineLetter_lt_le N lvl₁ lvl₂ _ _ _ _ hr hle,
            refineLetter_lt_le N lvl₁ lvl₂ _ _ _ _ hr hle]
          exact (hvalid.2.2.1 r).1 _ _ hs'
        · have hs' := (sameBlock_refineWord_iff N lvl₁ lvl₂ w fixed win marks _ x y).1 hs
          rw [refineWord_getElem, refineWord_getElem, refineLetter_lt_le N lvl₁ lvl₂ _ _ _ _ hr hle,
            refineLetter_lt_le N lvl₁ lvl₂ _ _ _ _ hr hle]
          exact (hvalid.2.2.1 r).2 _ _ hs'
      · by_cases h1 : 0 < (lvl₁ r).1
        · change (∀ x y, SameBlock w' (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then _
            else if _ : 0 < (lvl₁ r).1 then _ else _) x y → _) ∧
            (∀ x y, SameBlock w' (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then _
              else if 0 < (lvl₁ r).1 then _ else _) x y → _)
          simp only [hle, ↓reduceIte, h1, ↓reduceDIte]
          let k : Fin H := ⟨(lvl₁ r).1 - 1, by have := (lvl₁ r).2; omega⟩
          have hk_eq : (⟨(lvl₁ r).1 - 1, by have := (lvl₁ r).2; omega⟩ : Fin (H + 1)) =
              k.castSucc := Fin.ext rfl
          refine ⟨fun x y hs => ?_, fun x y hs => ?_⟩
          · have hs' := (sameBlock_refineWord_iff N lvl₁ lvl₂ w fixed win marks _ x y).1 hs
            rw [hk_eq] at hs'
            have hs_hi : SameBlock w (lvl₁ r) (x.cast hwlen) (y.cast hwlen) :=
              sameBlock_mono (Fin.le_def.2 (by simp only [Fin.val_castSucc, k]; omega)) hs'
            rw [refineWord_getElem, refineWord_getElem,
              refineLetter_lt_gt_pos N lvl₁ lvl₂ _ _ _ _ hr hle h1,
              refineLetter_lt_gt_pos N lvl₁ lvl₂ _ _ _ _ hr hle h1]
            exact congrArg₂ (fun a b => a && b) ((hvalid.2.2.1 r).1 _ _ hs_hi)
              (congrArg₂ (· || ·) (hfixed_congr k _ _ hs') (hwin_congr k _ _ hs'))
          · have hs' := (sameBlock_refineWord_iff N lvl₁ lvl₂ w fixed win marks _ x y).1 hs
            rw [refineWord_getElem, refineWord_getElem,
              refineLetter_lt_gt_pos N lvl₁ lvl₂ _ _ _ _ hr hle h1,
              refineLetter_lt_gt_pos N lvl₁ lvl₂ _ _ _ _ hr hle h1]
            exact (hvalid.2.2.1 r).2 _ _ hs'
        · refine ⟨fun x y _ => ?_, fun x y _ => ?_⟩ <;>
            (rw [refineWord_getElem, refineWord_getElem,
              refineLetter_lt_gt_zero N lvl₁ lvl₂ _ _ _ _ hr hle h1,
              refineLetter_lt_gt_zero N lvl₁ lvl₂ _ _ _ _ hr hle h1])
    · rw [refineLvl₁_ge N lvl₁ lvl₂ hr, refineLvl₂_ge N lvl₁ lvl₂ hr]
      let r : Fin R := ⟨r'.1 - R, by have := r'.2; omega⟩
      by_cases hle : (lvl₁ r).1 + (lvl₂ r).1 ≤ N
      · refine ⟨fun x y _ => ?_, fun x y _ => ?_⟩ <;>
          (rw [refineWord_getElem, refineWord_getElem,
            refineLetter_ge_le N lvl₁ lvl₂ _ _ _ _ hr hle,
            refineLetter_ge_le N lvl₁ lvl₂ _ _ _ _ hr hle])
      · by_cases h2 : 0 < (lvl₂ r).1
        · change (∀ x y, SameBlock w' (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then _
            else if 0 < (lvl₂ r).1 then _ else _) x y → _) ∧
            (∀ x y, SameBlock w' (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then _
              else if _ : 0 < (lvl₂ r).1 then _ else _) x y → _)
          simp only [hle, ↓reduceIte, h2, ↓reduceDIte]
          let k : Fin H := ⟨(lvl₂ r).1 - 1, by have := (lvl₂ r).2; omega⟩
          have hk_eq : (⟨(lvl₂ r).1 - 1, by have := (lvl₂ r).2; omega⟩ : Fin (H + 1)) =
              k.castSucc := Fin.ext rfl
          refine ⟨fun x y hs => ?_, fun x y hs => ?_⟩
          · have hs' := (sameBlock_refineWord_iff N lvl₁ lvl₂ w fixed win marks _ x y).1 hs
            rw [refineWord_getElem, refineWord_getElem,
              refineLetter_ge_gt_pos N lvl₁ lvl₂ _ _ _ _ hr hle h2,
              refineLetter_ge_gt_pos N lvl₁ lvl₂ _ _ _ _ hr hle h2]
            exact (hvalid.2.2.1 r).1 _ _ hs'
          · have hs' := (sameBlock_refineWord_iff N lvl₁ lvl₂ w fixed win marks _ x y).1 hs
            rw [hk_eq] at hs'
            have hs_hi : SameBlock w (lvl₂ r) (x.cast hwlen) (y.cast hwlen) :=
              sameBlock_mono (Fin.le_def.2 (by simp only [Fin.val_castSucc, k]; omega)) hs'
            rw [refineWord_getElem, refineWord_getElem,
              refineLetter_ge_gt_pos N lvl₁ lvl₂ _ _ _ _ hr hle h2,
              refineLetter_ge_gt_pos N lvl₁ lvl₂ _ _ _ _ hr hle h2]
            exact congrArg₂ (fun a b => a && b) ((hvalid.2.2.1 r).2 _ _ hs_hi)
              (congrArg₂ (· || ·) (hfixed_congr k _ _ hs') (hwin_congr k _ _ hs'))
        · refine ⟨fun x y _ => ?_, fun x y _ => ?_⟩ <;>
            (rw [refineWord_getElem, refineWord_getElem,
              refineLetter_ge_gt_zero N lvl₁ lvl₂ _ _ _ _ hr hle h2,
              refineLetter_ge_gt_zero N lvl₁ lvl₂ _ _ _ _ hr hle h2])
  · -- 4. Block cardinality `≤ C + 256 * (6 * R * C + 4) + bandGap`
    intro r'
    by_cases hr : r'.1 < R
    · rw [refineLvl₁_lt N lvl₁ lvl₂ hr, refineLvl₂_lt N lvl₁ lvl₂ hr]
      let r : Fin R := ⟨r'.1, hr⟩
      by_cases hle : (lvl₁ r).1 + (lvl₂ r).1 ≤ N
      · change finCard (fun z => BlockStart w' (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then lvl₁ r else _)
            z ∧ _) ≤ _ ∧
          finCard (fun z => BlockStart w' (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then lvl₂ r else _)
            z ∧ _) ≤ _
        simp only [hle, ↓reduceIte]
        constructor
        · rw [hfinCard_cast _ (fun z => BlockStart w (lvl₁ r) z ∧ (w[z].2.2.1 r).1 = true)
            fun z => and_congr (blockStart_refineWord_iff N lvl₁ lvl₂ w fixed win marks _ z) (by
              rw [refineWord_getElem, refineLetter_lt_le N lvl₁ lvl₂ _ _ _ _ hr hle])]
          exact le_trans (hvalid.2.2.2.1 r).1 (by omega)
        · rw [hfinCard_cast _ (fun z => BlockStart w (lvl₂ r) z ∧ (w[z].2.2.1 r).2 = true)
            fun z => and_congr (blockStart_refineWord_iff N lvl₁ lvl₂ w fixed win marks _ z) (by
              rw [refineWord_getElem, refineLetter_lt_le N lvl₁ lvl₂ _ _ _ _ hr hle])]
          exact le_trans (hvalid.2.2.2.1 r).2 (by omega)
      · by_cases h1 : 0 < (lvl₁ r).1
        · change finCard (fun z => BlockStart w' (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then _
              else if _ : 0 < (lvl₁ r).1 then _ else _) z ∧ _) ≤ _ ∧
            finCard (fun z => BlockStart w' (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then _
              else if 0 < (lvl₁ r).1 then _ else _) z ∧ _) ≤ _
          simp only [hle, ↓reduceIte, h1, ↓reduceDIte]
          let k : Fin H := ⟨(lvl₁ r).1 - 1, by have := (lvl₁ r).2; omega⟩
          have hk_eq : (⟨(lvl₁ r).1 - 1, by have := (lvl₁ r).2; omega⟩ : Fin (H + 1)) =
              k.castSucc := Fin.ext rfl
          constructor
          · rw [hk_eq, hfinCard_cast _ (fun z => BlockStart w k.castSucc z ∧
                ((w[z].2.2.1 r).1 && (fixed z k || win z k)) = true)
              fun z => and_congr (blockStart_refineWord_iff N lvl₁ lvl₂ w fixed win marks _ z) (by
                rw [refineWord_getElem, refineLetter_lt_gt_pos N lvl₁ lvl₂ _ _ _ _ hr hle h1])]
            exact hand_or_card k (fun z => (w[z].2.2.1 r).1)
          · rw [hfinCard_cast _ (fun z => BlockStart w (lvl₂ r) z ∧ (w[z].2.2.1 r).2 = true)
              fun z => and_congr (blockStart_refineWord_iff N lvl₁ lvl₂ w fixed win marks _ z) (by
                rw [refineWord_getElem, refineLetter_lt_gt_pos N lvl₁ lvl₂ _ _ _ _ hr hle h1])]
            exact le_trans (hvalid.2.2.2.1 r).2 (by omega)
        · refine ⟨hfalse_card _ _ fun z => ?_, hfalse_card _ _ fun z => ?_⟩ <;>
            (rw [refineWord_getElem, refineLetter_lt_gt_zero N lvl₁ lvl₂ _ _ _ _ hr hle h1]; decide)
    · rw [refineLvl₁_ge N lvl₁ lvl₂ hr, refineLvl₂_ge N lvl₁ lvl₂ hr]
      let r : Fin R := ⟨r'.1 - R, by have := r'.2; omega⟩
      by_cases hle : (lvl₁ r).1 + (lvl₂ r).1 ≤ N
      · refine ⟨hfalse_card _ _ fun z => ?_, hfalse_card _ _ fun z => ?_⟩ <;>
          (rw [refineWord_getElem, refineLetter_ge_le N lvl₁ lvl₂ _ _ _ _ hr hle]; decide)
      · by_cases h2 : 0 < (lvl₂ r).1
        · change finCard (fun z => BlockStart w' (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then _
              else if 0 < (lvl₂ r).1 then _ else _) z ∧ _) ≤ _ ∧
            finCard (fun z => BlockStart w' (if (lvl₁ r).1 + (lvl₂ r).1 ≤ N then _
              else if _ : 0 < (lvl₂ r).1 then _ else _) z ∧ _) ≤ _
          simp only [hle, ↓reduceIte, h2, ↓reduceDIte]
          let k : Fin H := ⟨(lvl₂ r).1 - 1, by have := (lvl₂ r).2; omega⟩
          have hk_eq : (⟨(lvl₂ r).1 - 1, by have := (lvl₂ r).2; omega⟩ : Fin (H + 1)) =
              k.castSucc := Fin.ext rfl
          constructor
          · rw [hfinCard_cast _ (fun z => BlockStart w (lvl₁ r) z ∧ (w[z].2.2.1 r).1 = true)
              fun z => and_congr (blockStart_refineWord_iff N lvl₁ lvl₂ w fixed win marks _ z) (by
                rw [refineWord_getElem, refineLetter_ge_gt_pos N lvl₁ lvl₂ _ _ _ _ hr hle h2])]
            exact le_trans (hvalid.2.2.2.1 r).1 (by omega)
          · rw [hk_eq, hfinCard_cast _ (fun z => BlockStart w k.castSucc z ∧
                ((w[z].2.2.1 r).2 && (fixed z k || win z k)) = true)
              fun z => and_congr (blockStart_refineWord_iff N lvl₁ lvl₂ w fixed win marks _ z) (by
                rw [refineWord_getElem, refineLetter_ge_gt_pos N lvl₁ lvl₂ _ _ _ _ hr hle h2])]
            exact hand_or_card k (fun z => (w[z].2.2.1 r).2)
        · refine ⟨hfalse_card _ _ fun z => ?_, hfalse_card _ _ fun z => ?_⟩ <;>
            (rw [refineWord_getElem, refineLetter_ge_gt_zero N lvl₁ lvl₂ _ _ _ _ hr hle h2]; decide)
  · -- 5. `hasLo' = true`
    intro h
    rcases hlo' h with ⟨⟨l₁, hl1, hu1⟩, ⟨l₂, hl2, hu2⟩, hdom⟩
    refine ⟨⟨l₁.cast hwlen.symm, by dsimp only; rw [refineWord_getElem_cast]; exact hl1,
        fun z hz => Fin.ext (by
          dsimp only at hz; rw [refineWord_getElem] at hz
          have hv : z.1 = l₁.1 := congrArg Fin.val (hu1 (z.cast hwlen) hz)
          exact hv)⟩,
      ⟨l₂.cast hwlen.symm, by dsimp only; rw [refineWord_getElem_cast]; exact hl2,
        fun z hz => Fin.ext (by
          dsimp only at hz; rw [refineWord_getElem] at hz
          have hv : z.1 = l₂.1 := congrArg Fin.val (hu2 (z.cast hwlen) hz)
          exact hv)⟩,
      fun z₁ z₂ hz₁ hz₂ => ?_⟩
    rw [refineWord_getElem] at hz₁ hz₂
    have hd := hdom (z₁.cast hwlen) (z₂.cast hwlen) hz₁ hz₂
    have hdep : ∀ (u' : List Γ) (hu' : u' = w.map Prod.fst) (a b : Fin u'.length),
        a.1 = z₁.1 → b.1 = z₂.1 → (a, b) ∈ I.dom u' := by
      intro u' hu'; subst hu'; intro a b ha hb
      have ha' : a = (z₁.cast hwlen).cast (List.length_map Prod.fst).symm := Fin.ext ha
      have hb' : b = (z₂.cast hwlen).cast (List.length_map Prod.fst).symm := Fin.ext hb
      rw [ha', hb']; exact hd
    exact hdep (w'.map Prod.fst) huf _ _ rfl rfl
  · -- 6. `hasLo' = false`
    intro h z
    rw [refineWord_getElem]; exact hlo'_f h (z.cast hwlen)
  · -- 7. `hasHi' = true`
    intro h
    rcases hhi' h with ⟨⟨h₁, hh1, hu1⟩, ⟨h₂, hh2, hu2⟩, hdom⟩
    refine ⟨⟨h₁.cast hwlen.symm, by dsimp only; rw [refineWord_getElem_cast]; exact hh1,
        fun z hz => Fin.ext (by
          dsimp only at hz; rw [refineWord_getElem] at hz
          have hv : z.1 = h₁.1 := congrArg Fin.val (hu1 (z.cast hwlen) hz)
          exact hv)⟩,
      ⟨h₂.cast hwlen.symm, by dsimp only; rw [refineWord_getElem_cast]; exact hh2,
        fun z hz => Fin.ext (by
          dsimp only at hz; rw [refineWord_getElem] at hz
          have hv : z.1 = h₂.1 := congrArg Fin.val (hu2 (z.cast hwlen) hz)
          exact hv)⟩,
      fun z₁ z₂ hz₁ hz₂ => ?_⟩
    rw [refineWord_getElem] at hz₁ hz₂
    have hd := hdom (z₁.cast hwlen) (z₂.cast hwlen) hz₁ hz₂
    have hdep : ∀ (u' : List Γ) (hu' : u' = w.map Prod.fst) (a b : Fin u'.length),
        a.1 = z₁.1 → b.1 = z₂.1 → (a, b) ∈ I.dom u' := by
      intro u' hu'; subst hu'; intro a b ha hb
      have ha' : a = (z₁.cast hwlen).cast (List.length_map Prod.fst).symm := Fin.ext ha
      have hb' : b = (z₂.cast hwlen).cast (List.length_map Prod.fst).symm := Fin.ext hb
      rw [ha', hb']; exact hd
    exact hdep (w'.map Prod.fst) huf _ _ rfl rfl
  · -- 8. `hasHi' = false`
    intro h z
    rw [refineWord_getElem]; exact hhi'_f h (z.cast hwlen)

/-- Exact `InRectDom` equivalence for `refineWord` whenever the sub-interval lies inside the
parent interval and every `TopActiveAt` pair in the sub-interval is covered by `win`. -/
theorem inRectDom_refineWord_iff {Γ Ω : Type*} {H R : ℕ}
    {I : TwoDimFOInterp Γ Ω} {N : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {loStrict hiStrict hasLo hasHi loStrict' hiStrict' hasLo' hasHi' : Bool}
    (hlvl : ∀ r : Fin R, (lvl₁ r).1 + (lvl₂ r).1 ≤ N + 1)
    {w : List (RectAlpha Γ H R)}
    (fixed win : Fin w.length → Fin H → Bool) (marks : Fin w.length → Fin 4 → Bool)
    (hfixed : ∀ z k, fixed z k = true ↔ FixedSide lvl₁ lvl₂ w k z)
    (x y : Fin w.length)
    (hsub_int : InCurInt I loStrict' hiStrict' hasLo' hasHi'
        (refineWord N lvl₁ lvl₂ w fixed win marks)
        (x.cast (refineWord_length N lvl₁ lvl₂ w fixed win marks).symm)
        (y.cast (refineWord_length N lvl₁ lvl₂ w fixed win marks).symm) →
      InCurInt I loStrict hiStrict hasLo hasHi w x y)
    (htop_cov : InCurInt I loStrict' hiStrict' hasLo' hasHi'
        (refineWord N lvl₁ lvl₂ w fixed win marks)
        (x.cast (refineWord_length N lvl₁ lvl₂ w fixed win marks).symm)
        (y.cast (refineWord_length N lvl₁ lvl₂ w fixed win marks).symm) →
      TopActiveAt I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w x y →
      ∀ r : Fin R, (lvl₁ r).1 + (lvl₂ r).1 = N + 1 →
        (w[x].2.2.1 r).1 = true → (w[y].2.2.1 r).2 = true →
        (∀ k : Fin H, lvl₁ r = k.succ → ¬ FixedSide lvl₁ lvl₂ w k x) →
        (∀ k : Fin H, lvl₂ r = k.succ → ¬ FixedSide lvl₁ lvl₂ w k y) →
        (∃ k : Fin H, lvl₁ r = k.succ ∧ win x k = true) ∨
        (∃ k : Fin H, lvl₂ r = k.succ ∧ win y k = true)) :
    let w' := refineWord N lvl₁ lvl₂ w fixed win marks
    let hwlen := refineWord_length N lvl₁ lvl₂ w fixed win marks
    InRectDom I loStrict' hiStrict' hasLo' hasHi' w' (x.cast hwlen.symm) (y.cast hwlen.symm) ↔
      InRectDom I loStrict hiStrict hasLo hasHi w x y ∧
      InCurInt I loStrict' hiStrict' hasLo' hasHi' w' (x.cast hwlen.symm) (y.cast hwlen.symm) := by
  intro w' hwlen
  have huf : w'.map Prod.fst = w.map Prod.fst := refineWord_map_fst N lvl₁ lvl₂ w fixed win marks
  have hdom_iff :
      ((x.cast hwlen.symm).cast (List.length_map Prod.fst).symm,
       (y.cast hwlen.symm).cast (List.length_map Prod.fst).symm) ∈ I.dom (w'.map Prod.fst) ↔
      (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm) ∈
        I.dom (w.map Prod.fst) := by
    have hdep : ∀ (u' : List Γ) (hu' : u' = w.map Prod.fst) (a b : Fin u'.length),
        a.1 = x.1 → b.1 = y.1 →
        ((a, b) ∈ I.dom u' ↔
          (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm) ∈
            I.dom (w.map Prod.fst)) := by
      intro u' hu'; subst hu'; intro a b ha hb
      have ha' : a = x.cast (List.length_map Prod.fst).symm := Fin.ext ha
      have hb' : b = y.cast (List.length_map Prod.fst).symm := Fin.ext hb
      rw [ha', hb']
    exact hdep (w'.map Prod.fst) huf _ _ rfl rfl
  constructor
  · rintro ⟨hdom', hint', r', hr1, hr2⟩
    refine ⟨⟨hdom_iff.1 hdom', hsub_int hint', ?_⟩, hint'⟩
    rw [refineWord_getElem_cast] at hr1 hr2
    by_cases hr : r'.1 < R
    · let r : Fin R := ⟨r'.1, hr⟩
      simp only [refineLetter, hr, ↓reduceDIte] at hr1 hr2
      by_cases hle : (lvl₁ r).1 + (lvl₂ r).1 ≤ N
      · simp only [r, hle, ↓reduceIte] at hr1 hr2; exact ⟨r, hr1, hr2⟩
      · by_cases h1 : 0 < (lvl₁ r).1
        · simp only [r, hle, ↓reduceIte, h1, ↓reduceDIte, Bool.and_eq_true] at hr1 hr2
          exact ⟨r, hr1.1, hr2⟩
        · simp [r, hle, h1] at hr1
    · let r : Fin R := ⟨r'.1 - R, by have := r'.2; omega⟩
      simp only [refineLetter, hr, ↓reduceDIte] at hr1 hr2
      by_cases hle : (lvl₁ r).1 + (lvl₂ r).1 ≤ N
      · simp [r, hle] at hr1
      · by_cases h2 : 0 < (lvl₂ r).1
        · simp only [r, hle, ↓reduceIte, h2, ↓reduceDIte, Bool.and_eq_true] at hr1 hr2
          exact ⟨r, hr1, hr2.1⟩
        · simp [r, hle, h2] at hr1
  · rintro ⟨⟨hdom, hint, r, hr1, hr2⟩, hint'⟩
    refine ⟨hdom_iff.2 hdom, hint', ?_⟩
    let rL : Fin (R + R) := ⟨r.1, by omega⟩
    let rR : Fin (R + R) := ⟨R + r.1, by omega⟩
    have hrL_lt : rL.1 < R := r.2
    have hrR_not : ¬ rR.1 < R := by dsimp only [rR]; omega
    have hrL_eq : (⟨rL.1, hrL_lt⟩ : Fin R) = r := Fin.ext rfl
    have hrR_eq : (⟨rR.1 - R, by have := rR.2; omega⟩ : Fin R) = r :=
      Fin.ext (by dsimp only [rR]; omega)
    by_cases hle : (lvl₁ r).1 + (lvl₂ r).1 ≤ N
    · refine ⟨rL, ?_, ?_⟩
      · rw [refineWord_getElem_cast]; simp only [refineLetter, hrL_lt, ↓reduceDIte, hrL_eq, hle,
          ↓reduceIte]; exact hr1
      · rw [refineWord_getElem_cast]; simp only [refineLetter, hrL_lt, ↓reduceDIte, hrL_eq, hle,
          ↓reduceIte]; exact hr2
    · have hsum : (lvl₁ r).1 + (lvl₂ r).1 = N + 1 := by have := hlvl r; omega
      by_cases hf1 : ∃ k : Fin H, lvl₁ r = k.succ ∧ FixedSide lvl₁ lvl₂ w k x
      · rcases hf1 with ⟨k, hk, hfx⟩
        have h1 : 0 < (lvl₁ r).1 := by rw [hk]; simp
        have hkeq : (⟨(lvl₁ r).1 - 1, by have := (lvl₁ r).2; omega⟩ : Fin H) = k :=
          Fin.ext (by dsimp only; rw [hk]; simp)
        refine ⟨rL, ?_, ?_⟩
        · rw [refineWord_getElem_cast]
          simp only [refineLetter, hrL_lt, ↓reduceDIte, hrL_eq, hle, ↓reduceIte, h1, hkeq,
            Bool.and_eq_true, Bool.or_eq_true]
          exact ⟨hr1, Or.inl ((hfixed x k).2 hfx)⟩
        · rw [refineWord_getElem_cast]
          simp only [refineLetter, hrL_lt, ↓reduceDIte, hrL_eq, hle, ↓reduceIte, h1]; exact hr2
      · by_cases hf2 : ∃ k : Fin H, lvl₂ r = k.succ ∧ FixedSide lvl₁ lvl₂ w k y
        · rcases hf2 with ⟨k, hk, hfy⟩
          have h2 : 0 < (lvl₂ r).1 := by rw [hk]; simp
          have hkeq : (⟨(lvl₂ r).1 - 1, by have := (lvl₂ r).2; omega⟩ : Fin H) = k :=
            Fin.ext (by dsimp only; rw [hk]; simp)
          refine ⟨rR, ?_, ?_⟩
          · rw [refineWord_getElem_cast]
            simp only [refineLetter, hrR_not, ↓reduceDIte, hrR_eq, hle, ↓reduceIte, h2]; exact hr1
          · rw [refineWord_getElem_cast]
            simp only [refineLetter, hrR_not, ↓reduceDIte, hrR_eq, hle, ↓reduceIte, h2, hkeq,
              Bool.and_eq_true, Bool.or_eq_true]
            exact ⟨hr2, Or.inl ((hfixed y k).2 hfy)⟩
        · have htop : TopActiveAt I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w x y :=
            ⟨hdom, hint, r, hsum, hr1, hr2,
              fun k hk hfx => hf1 ⟨k, hk, hfx⟩, fun k hk hfy => hf2 ⟨k, hk, hfy⟩⟩
          rcases htop_cov hint' htop r hsum hr1 hr2
              (fun k hk hfx => hf1 ⟨k, hk, hfx⟩) (fun k hk hfy => hf2 ⟨k, hk, hfy⟩) with
              ⟨k, hk, hwx⟩ | ⟨k, hk, hwy⟩
          · have h1 : 0 < (lvl₁ r).1 := by rw [hk]; simp
            have hkeq : (⟨(lvl₁ r).1 - 1, by have := (lvl₁ r).2; omega⟩ : Fin H) = k :=
              Fin.ext (by dsimp only; rw [hk]; simp)
            refine ⟨rL, ?_, ?_⟩
            · rw [refineWord_getElem_cast]
              simp only [refineLetter, hrL_lt, ↓reduceDIte, hrL_eq, hle, ↓reduceIte, h1, hkeq,
                Bool.and_eq_true, Bool.or_eq_true]
              exact ⟨hr1, Or.inr hwx⟩
            · rw [refineWord_getElem_cast]
              simp only [refineLetter, hrL_lt, ↓reduceDIte, hrL_eq, hle, ↓reduceIte, h1]; exact hr2
          · have h2 : 0 < (lvl₂ r).1 := by rw [hk]; simp
            have hkeq : (⟨(lvl₂ r).1 - 1, by have := (lvl₂ r).2; omega⟩ : Fin H) = k :=
              Fin.ext (by dsimp only; rw [hk]; simp)
            refine ⟨rR, ?_, ?_⟩
            · rw [refineWord_getElem_cast]
              simp only [refineLetter, hrR_not, ↓reduceDIte, hrR_eq, hle, ↓reduceIte, h2]; exact hr1
            · rw [refineWord_getElem_cast]
              simp only [refineLetter, hrR_not, ↓reduceDIte, hrR_eq, hle, ↓reduceIte, h2, hkeq,
                Bool.and_eq_true, Bool.or_eq_true]
              exact ⟨hr2, Or.inr hwy⟩

/-! ## `MatchesPlan` chain level, endpoint, and convex slice-partition lemmas -/

/-- Every active band `m` of a matching `StepPlan` has its primary chain `< plan.numChains`, and
hence `LongChainSpan` at level `plan.chainLvl (plan.bandChain m)`. -/
theorem matchesPlan_bandChain_lt {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    {I : TwoDimFOInterp Γ Ω} {N : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {loStrict hiStrict hasLo hasHi : Bool} {plan : StepPlan Γ Ω I H R C}
    {w : List (RectAlpha Γ H R)}
    (hmp : MatchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan w)
    {m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C)))}
    (hm : m.1 < plan.numBands.1) :
    (plan.bandChain m).1 < plan.numChains.1 ∧
    ∀ a b : Fin w.length, ChainBounds lvl₁ lvl₂ w (plan.bandChain m).1 a b →
      LongChainSpan lvl₁ lvl₂ w (plan.chainLvl (plan.bandChain m)) a b := by
  classical
  obtain ⟨x, y, hbr⟩ := hmp.2.2.2.2.1 m hm
  obtain ⟨sStart, hbb⟩ := hmp.2.2.2.2.2.2.2 m hm x y hbr
  rcases hbb.2.1 with ⟨a, b, ⟨ha_lcs, hcnt, _⟩, _, _⟩
  have hlt : (plan.bandChain m).1 < plan.numChains.1 := by
    rw [← hcnt, ← hmp.1, finCard_eq_filter_card, finCard_eq_filter_card]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
    · intro z hz; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hz).2.2⟩
    · intro heq
      have ha_in : a ∈ Finset.univ.filter (fun z : Fin w.length => LongChainStart lvl₁ lvl₂ w z) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ha_lcs⟩
      rw [← heq] at ha_in
      exact lt_irrefl a (Finset.mem_filter.1 ha_in).2.1
  exact ⟨hlt, hmp.2.1 (plan.bandChain m) hlt⟩

/-- Uniqueness of minimum pairs in `DomElem I u` for any nonempty predicate on pairs contained in
`I.dom u`. -/
theorem existsUnique_min_domPair {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ}
    (hvalid : ∃ v, I.Represents u v) {n : ℕ} (hn : n = u.length)
    (P : Fin n → Fin n → Prop)
    (hdom : ∀ x y, P x y → (x.cast hn, y.cast hn) ∈ I.dom u)
    (hne : ∃ x y, P x y) :
    let _ := domElemLinearOrder I hvalid
    ∃ (x₀ y₀ : Fin n), (x₀.cast hn, y₀.cast hn) ∈ I.dom u ∧
      P x₀ y₀ ∧
      (∀ x y, P x y → I.relLe u (x₀.cast hn, y₀.cast hn) (x.cast hn, y.cast hn)) ∧
      (∀ x y, (P x y ∧ ∀ x' y', P x' y' →
        I.relLe u (x.cast hn, y.cast hn) (x'.cast hn, y'.cast hn)) ↔ x = x₀ ∧ y = y₀) := by
  classical
  let _ := domElemLinearOrder I hvalid
  let _ := domElemFintype I u
  let S : Finset (DomElem I u) := Finset.univ.filter fun d =>
    P (d.val.1.cast hn.symm) (d.val.2.cast hn.symm)
  have hSne : S.Nonempty := by
    rcases hne with ⟨x, y, hxy⟩
    exact ⟨⟨(x.cast hn, y.cast hn), hdom x y hxy⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hxy⟩⟩
  let d₀ := S.min' hSne
  have hd₀ : d₀ ∈ S := Finset.min'_mem S hSne
  have hP0 : P (d₀.val.1.cast hn.symm) (d₀.val.2.cast hn.symm) := (Finset.mem_filter.1 hd₀).2
  refine ⟨d₀.val.1.cast hn.symm, d₀.val.2.cast hn.symm, by simpa using d₀.mem, hP0, ?_, ?_⟩
  · intro x y hxy
    let d : DomElem I u := ⟨(x.cast hn, y.cast hn), hdom x y hxy⟩
    have hdS : d ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [d] using hxy⟩
    have hle : I.relLe u d₀.val d.val := Finset.min'_le S d hdS
    simpa [d] using hle
  · intro x y
    constructor
    · rintro ⟨hxy, hmin⟩
      let d : DomElem I u := ⟨(x.cast hn, y.cast hn), hdom x y hxy⟩
      have hdS : d ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [d] using hxy⟩
      have hle1 : d₀ ≤ d := Finset.min'_le S d hdS
      have hle2 : d ≤ d₀ := by
        change I.relLe u d.val d₀.val
        have h := hmin (d₀.val.1.cast hn.symm) (d₀.val.2.cast hn.symm) hP0
        simpa [d] using h
      have heq : d = d₀ := le_antisymm hle2 hle1
      exact ⟨Fin.ext (by simpa [d] using congrArg (fun a : DomElem I u => a.val.1.1) heq),
             Fin.ext (by simpa [d] using congrArg (fun a : DomElem I u => a.val.2.1) heq)⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨hP0, fun x' y' hxy' => ?_⟩
      let d : DomElem I u := ⟨(x'.cast hn, y'.cast hn), hdom x' y' hxy'⟩
      have hdS : d ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [d] using hxy'⟩
      have hle : I.relLe u d₀.val d.val := Finset.min'_le S d hdS
      simpa [d] using hle

/-- Symmetric maximum-pair uniqueness in `DomElem I u`. -/
theorem existsUnique_max_domPair {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ}
    (hvalid : ∃ v, I.Represents u v) {n : ℕ} (hn : n = u.length)
    (P : Fin n → Fin n → Prop)
    (hdom : ∀ x y, P x y → (x.cast hn, y.cast hn) ∈ I.dom u)
    (hne : ∃ x y, P x y) :
    let _ := domElemLinearOrder I hvalid
    ∃ (x₀ y₀ : Fin n), (x₀.cast hn, y₀.cast hn) ∈ I.dom u ∧
      P x₀ y₀ ∧
      (∀ x y, P x y → I.relLe u (x.cast hn, y.cast hn) (x₀.cast hn, y₀.cast hn)) ∧
      (∀ x y, (P x y ∧ ∀ x' y', P x' y' →
        I.relLe u (x'.cast hn, y'.cast hn) (x.cast hn, y.cast hn)) ↔ x = x₀ ∧ y = y₀) := by
  classical
  let _ := domElemLinearOrder I hvalid
  let _ := domElemFintype I u
  let S : Finset (DomElem I u) := Finset.univ.filter fun d =>
    P (d.val.1.cast hn.symm) (d.val.2.cast hn.symm)
  have hSne : S.Nonempty := by
    rcases hne with ⟨x, y, hxy⟩
    exact ⟨⟨(x.cast hn, y.cast hn), hdom x y hxy⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hxy⟩⟩
  let d₀ := S.max' hSne
  have hd₀ : d₀ ∈ S := Finset.max'_mem S hSne
  have hP0 : P (d₀.val.1.cast hn.symm) (d₀.val.2.cast hn.symm) := (Finset.mem_filter.1 hd₀).2
  refine ⟨d₀.val.1.cast hn.symm, d₀.val.2.cast hn.symm, by simpa using d₀.mem, hP0, ?_, ?_⟩
  · intro x y hxy
    let d : DomElem I u := ⟨(x.cast hn, y.cast hn), hdom x y hxy⟩
    have hdS : d ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [d] using hxy⟩
    have hle : I.relLe u d.val d₀.val := Finset.le_max' S d hdS
    simpa [d] using hle
  · intro x y
    constructor
    · rintro ⟨hxy, hmax⟩
      let d : DomElem I u := ⟨(x.cast hn, y.cast hn), hdom x y hxy⟩
      have hdS : d ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [d] using hxy⟩
      have hle1 : d ≤ d₀ := Finset.le_max' S d hdS
      have hle2 : d₀ ≤ d := by
        change I.relLe u d₀.val d.val
        have h := hmax (d₀.val.1.cast hn.symm) (d₀.val.2.cast hn.symm) hP0
        simpa [d] using h
      have heq : d = d₀ := le_antisymm hle1 hle2
      exact ⟨Fin.ext (by simpa [d] using congrArg (fun a : DomElem I u => a.val.1.1) heq),
             Fin.ext (by simpa [d] using congrArg (fun a : DomElem I u => a.val.2.1) heq)⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨hP0, fun x' y' hxy' => ?_⟩
      let d : DomElem I u := ⟨(x'.cast hn, y'.cast hn), hdom x' y' hxy'⟩
      have hdS : d ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [d] using hxy'⟩
      have hle : I.relLe u d.val d₀.val := Finset.le_max' S d hdS
      simpa [d] using hle

/-- Convex slice partition for band `m` directly from `MatchesPlan`: the slices `InSliceAt m tStart`
over `tStart` with `IsStepStartAt m tStart` (in ascending or descending position order according to
`plan.bandDesc m`) strictly partition `[min(Band_m), max(Band_m)]` in `domElemLinearOrder`. -/
theorem matchesPlan_slice_partition {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    {I : TwoDimFOInterp Γ Ω} {N : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {loStrict hiStrict hasLo hasHi : Bool} {plan : StepPlan Γ Ω I H R C}
    {w : List (RectAlpha Γ H R)}
    (hrep : ∃ v, I.Represents (w.map Prod.fst) v)
    (hmp : MatchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan w)
    {m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C)))}
    (hm : m.1 < plan.numBands.1) :
    let _ := domElemLinearOrder I hrep
    let u := w.map Prod.fst
    let uncastP : Fin u.length → Fin w.length := fun i => i.cast (List.length_map Prod.fst)
    let desc := plan.bandDesc m
    let idxOf : Fin w.length → Fin w.length := fun t => if desc then t.rev else t
    (∀ d : DomElem I u,
      (∃ w₁ w₂ : Fin w.length, BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w w₁ w₂ ∧
        I.relLe u (w₁.cast (List.length_map Prod.fst).symm, w₂.cast (List.length_map Prod.fst).symm)
          d.val) →
      (∃ w₁ w₂ : Fin w.length, BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w w₁ w₂ ∧
        I.relLe u d.val
          (w₁.cast (List.length_map Prod.fst).symm, w₂.cast (List.length_map Prod.fst).symm)) →
      ∃! t : Fin w.length,
        IsStepStartAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w (idxOf t) ∧
        InSliceAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w (idxOf t)
          (uncastP d.val.1) (uncastP d.val.2)) ∧
    (∀ t₁ t₂ : Fin w.length, t₁ < t₂ → ∀ d₁ d₂ : DomElem I u,
      InSliceAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w (idxOf t₁)
        (uncastP d₁.val.1) (uncastP d₁.val.2) →
      InSliceAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w (idxOf t₂)
        (uncastP d₂.val.1) (uncastP d₂.val.2) →
      d₁ < d₂) := by
  classical
  let _ := domElemLinearOrder I hrep
  let _ := domElemFintype I (w.map Prod.fst)
  intro _ u uncastP desc idxOf
  let castP : Fin w.length → Fin u.length := fun i => i.cast (List.length_map Prod.fst).symm
  let W : Fin w.length → Finset (DomElem I u) := fun t =>
    Finset.univ.filter fun d =>
      BandBlockAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w (idxOf t)
        (uncastP d.val.1) (uncastP d.val.2)
  have hidx_inv : ∀ t : Fin w.length, idxOf (idxOf t) = t := fun t => by
    cases hd : desc <;> simp [idxOf, hd]
  have htot : ∀ d : DomElem I u, d ∈ windowTotal W ↔
      BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w
        (uncastP d.val.1) (uncastP d.val.2) := by
    intro d
    simp only [windowTotal_eq, Finset.mem_biUnion, Finset.mem_univ, true_and, W, Finset.mem_filter]
    constructor
    · rintro ⟨t, _, _, hdom, hint, α, hα, hr, _⟩
      exact ⟨hdom, hint, α, hα, hr⟩
    · intro hbr
      obtain ⟨sStart, hbb⟩ := hmp.2.2.2.2.2.2.2 m hm (uncastP d.val.1) (uncastP d.val.2) hbr
      exact ⟨idxOf sStart, by rwa [hidx_inv]⟩
  have hpreLt : ∀ (t : Fin w.length) (d : DomElem I u),
      d ∈ (Finset.univ.filter (· < t)).biUnion W ↔
      BandPrefLtAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w (idxOf t)
        (uncastP d.val.1) (uncastP d.val.2) := by
    intro t d
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, W,
      bandPrefLtAt_iff]
    constructor
    · rintro ⟨s, hst, hbb⟩
      refine ⟨idxOf s, ?_, hbb⟩
      change if desc then idxOf t < idxOf s else idxOf s < idxOf t
      cases hd : desc <;> simp only [hd, Bool.false_eq_true, ↓reduceIte, idxOf]
      · exact hst
      · exact Fin.rev_lt_rev.2 hst
    · rintro ⟨sStart, hcmp, hbb⟩
      refine ⟨idxOf sStart, ?_, by rwa [hidx_inv]⟩
      change if desc then idxOf t < sStart else sStart < idxOf t at hcmp
      cases hd : desc <;> simp only [hd, Bool.false_eq_true, ↓reduceIte, idxOf] at hcmp ⊢
      · exact hcmp
      · simpa [Fin.rev_rev] using Fin.rev_lt_rev.2 hcmp
  have hpreLe : ∀ (t : Fin w.length) (d : DomElem I u),
      d ∈ windowPrefix W t ↔
      BandPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w (idxOf t)
        (uncastP d.val.1) (uncastP d.val.2) := by
    intro t d
    simp only [windowPrefix_eq, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, W,
      bandPrefLeAt_iff]
    constructor
    · rintro ⟨s, hst, hbb⟩
      refine ⟨idxOf s, ?_, hbb⟩
      change if desc then idxOf t ≤ idxOf s else idxOf s ≤ idxOf t
      cases hd : desc <;> simp only [hd, Bool.false_eq_true, ↓reduceIte, idxOf]
      · exact hst
      · exact Fin.rev_le_rev.2 hst
    · rintro ⟨sStart, hcmp, hbb⟩
      refine ⟨idxOf sStart, ?_, by rwa [hidx_inv]⟩
      change if desc then idxOf t ≤ sStart else sStart ≤ idxOf t at hcmp
      cases hd : desc <;> simp only [hd, Bool.false_eq_true, ↓reduceIte, idxOf] at hcmp ⊢
      · exact hcmp
      · simpa [Fin.rev_rev] using Fin.rev_le_rev.2 hcmp
  have hstep_iff : ∀ t : Fin w.length,
      t ∈ bandStepIndices W ↔
        IsStepStartAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w (idxOf t) := by
    intro t
    rw [mem_bandStepIndices]
    constructor
    · rintro ⟨d, hdW, hgt⟩
      have hbb := (Finset.mem_filter.1 hdW).2
      refine ⟨uncastP d.val.1, uncastP d.val.2, hbb, fun x' y' hpl => ?_⟩
      rcases hpl with ⟨sStart, hcmp, hbb'⟩
      let d' : DomElem I u := ⟨(castP x', castP y'), hbb'.2.2.1⟩
      have hd'pre : d' ∈ (Finset.univ.filter (· < t)).biUnion W :=
        (hpreLt t d').2 ⟨sStart, hcmp, by simpa [d', uncastP, castP] using hbb'⟩
      exact hgt d' hd'pre
    · rintro ⟨x, y, hbb, hgt⟩
      let d : DomElem I u := ⟨(castP x, castP y), hbb.2.2.1⟩
      refine ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [d, uncastP, castP] using hbb⟩,
        fun d' hd' => ?_⟩
      exact hgt (uncastP d'.val.1) (uncastP d'.val.2) ((hpreLt t d').1 hd')
  have hslice_iff : ∀ (t : Fin w.length) (d : DomElem I u),
      bandSliceSet W t d ↔
        InSliceAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w (idxOf t)
          (uncastP d.val.1) (uncastP d.val.2) := by
    intro t d
    rw [bandSliceSet_iff, inSliceAt_iff]
    refine and_congr ?_ (and_congr ?_ ?_)
    · constructor
      · rintro ⟨w0, hw0, hle⟩
        have hle' : I.relLe u w0.val d.val := hle
        exact ⟨uncastP w0.val.1, uncastP w0.val.2, (htot w0).1 hw0, by simpa [uncastP] using hle'⟩
      · rintro ⟨w₁, w₂, hbr, hle⟩
        let w0 : DomElem I u := ⟨(castP w₁, castP w₂), hbr.1⟩
        refine ⟨w0, (htot w0).2 (by simpa [w0, uncastP, castP] using hbr), ?_⟩
        change I.relLe u w0.val d.val
        simpa [w0, uncastP, castP] using hle
    · constructor
      · intro h y₁ y₂ hpl
        rcases hpl with ⟨sStart, hcmp, hbb'⟩
        let d' : DomElem I u := ⟨(castP y₁, castP y₂), hbb'.2.2.1⟩
        have hlt : I.relLt u d'.val d.val :=
          h d' ((hpreLt t d').2 ⟨sStart, hcmp, by simpa [d', uncastP, castP] using hbb'⟩)
        simpa [d', uncastP, castP] using hlt
      · intro h d' hd'
        change I.relLt u d'.val d.val
        have hlt := h (uncastP d'.val.1) (uncastP d'.val.2) ((hpreLt t d').1 hd')
        simpa [uncastP] using hlt
    · constructor
      · rintro ⟨d', hd', hle⟩
        have hle' : I.relLe u d.val d'.val := hle
        exact ⟨uncastP d'.val.1, uncastP d'.val.2, (hpreLe t d').1 hd',
          by simpa [uncastP] using hle'⟩
      · rintro ⟨y₁, y₂, hpl, hle⟩
        rcases hpl with ⟨sStart, hcmp, hbb'⟩
        let d' : DomElem I u := ⟨(castP y₁, castP y₂), hbb'.2.2.1⟩
        refine ⟨d', (hpreLe t d').2 ⟨sStart, hcmp, by simpa [d', uncastP, castP] using hbb'⟩, ?_⟩
        change I.relLe u d.val d'.val
        simpa [d', uncastP, castP] using hle
  have hpart := band_slice_partition (D := w.length) W (fun _ s' h => by have := s'.2; omega)
  refine ⟨?_, ?_⟩
  · intro d hlo hhi
    have hlo' : ∃ w0 ∈ windowTotal W, w0 ≤ d := by
      rcases hlo with ⟨w₁, w₂, hbr, hle⟩
      let w0 : DomElem I u := ⟨(castP w₁, castP w₂), hbr.1⟩
      exact ⟨w0, (htot w0).2 (by simpa [w0, uncastP, castP] using hbr), hle⟩
    have hhi' : ∃ w0 ∈ windowTotal W, d ≤ w0 := by
      rcases hhi with ⟨w₁, w₂, hbr, hle⟩
      let w0 : DomElem I u := ⟨(castP w₁, castP w₂), hbr.1⟩
      exact ⟨w0, (htot w0).2 (by simpa [w0, uncastP, castP] using hbr), hle⟩
    rcases hpart.1 d hlo' hhi' with ⟨t, ⟨ht1, ht2⟩, hu⟩
    exact ⟨t, ⟨(hstep_iff t).1 ht1, (hslice_iff t d).1 ht2⟩,
      fun t' ⟨ht1', ht2'⟩ => hu t' ⟨(hstep_iff t').2 ht1', (hslice_iff t' d).2 ht2'⟩⟩
  · intro t₁ t₂ hlt d₁ d₂ h1 h2
    exact hpart.2.1 t₁ t₂ hlt d₁ d₂ ((hslice_iff t₁ d₁).2 h1) ((hslice_iff t₂ d₂).2 h2)

end Papers.arxiv_2301_09234
