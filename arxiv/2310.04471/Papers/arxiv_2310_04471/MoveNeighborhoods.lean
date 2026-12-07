/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Yulle G. F. Borges,
   Rafael C. S. Schouery, "Fast Neighborhood Search Heuristics for the Colored Bin Packing
   Problem", arXiv:2310.04471 (v2), https://arxiv.org/abs/2310.04471. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04471.Defs
public import Papers.arxiv_2310_04471.Auxiliary

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Generalized Tight Color and Auxiliary Algorithm for Two-Item Moves

Generalized tight-color and Auxiliary Algorithm infrastructure used by the two-item heuristics
and neighborhoods (Sections 5.4, 5.5, 6.2.1, and 6.2.3) of da Silva, Borges, and Schouery,
*Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem* (`arXiv:2310.04471v2`):

1. **Removability and generalized tight color**: `IsRemovableItem` and `tightColorOver`, proving
   exact two-item insertion preservation (`hasNonAdjColorPerm_insert_insert_iff`) even when the
   intermediate temporary bin exceeds the standard tight threshold.
2. **Generalized Auxiliary Algorithm (`auxMoveOverAlg`)**: extends `auxMoveAlg` to `tightColorOver`,
   proving exact optimality (`auxMoveOverAlg_correct`), linear complexity
   (`auxMoveOverAlg_steps_le`), and coincidence with `auxMoveAlg` on valid patterns
   (`auxMoveOverAlg_eq_auxMoveAlg_of_valid`).

## Main declarations

- `Papers.arxiv_2310_04471.IsRemovableItem`, `Papers.arxiv_2310_04471.isRemovableItem_iff`,
  `Papers.arxiv_2310_04471.tightColorOver`, `Papers.arxiv_2310_04471.tightColorOver_unique`,
  `Papers.arxiv_2310_04471.tightColorOver_eq_some_iff`,
  `Papers.arxiv_2310_04471.tightColorOver_eq_none_iff`,
  `Papers.arxiv_2310_04471.tightColorOver_eq_tightColor_of_hasNonAdjColorPerm`,
  `Papers.arxiv_2310_04471.hasNonAdjColorPerm_insert_insert_iff`.
- `Papers.arxiv_2310_04471.auxMoveOverPrev`, `Papers.arxiv_2310_04471.auxMoveOverFixRound`,
  `Papers.arxiv_2310_04471.auxMoveOverFix`, `Papers.arxiv_2310_04471.auxMoveOverOne`,
  `Papers.arxiv_2310_04471.auxMoveOverOne_correct`,
  `Papers.arxiv_2310_04471.auxMoveOverAlg`,
  `Papers.arxiv_2310_04471.auxMoveOverAlg_correct`,
  `Papers.arxiv_2310_04471.auxMoveOverAlg_steps_le`,
  `Papers.arxiv_2310_04471.auxMoveOverAlgMoves`,
  `Papers.arxiv_2310_04471.auxMoveOverAlg_eq_auxMoveAlg_of_valid`.

## Source correspondence

- `sn-article.tex:114, 124-185, 229-240, 274-281, 400-402` (generalized tight color on
  temporary bins and generalized Auxiliary Algorithm).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section RemovabilityAndTightColorOver

variable {ι κ : Type*}

/-- Predicate that item `i` can be removed from its bin `binOf S i` without violating the
non-adjacent color constraint. -/
def IsRemovableItem [Fintype ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) : Prop := by
  classical
  exact ((binOf S i).erase i).HasNonAdjColorPerm inst.color

/-- Definitional characterization of `IsRemovableItem` in terms of `Finset.erase`. -/
theorem isRemovableItem_def [Fintype ι] [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i : ι) :
    IsRemovableItem inst S i ↔ ((binOf S i).erase i).HasNonAdjColorPerm inst.color := by
  rw [IsRemovableItem]
  convert Iff.rfl

/-- Tight-color characterization of `IsRemovableItem`: item `i` is removable iff `binOf S i`
has no tight color or its tight color equals `inst.color i`. -/
theorem isRemovableItem_iff [Fintype ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) :
    IsRemovableItem inst S i ↔
      (binOf S i).tightColor inst.color = none ∨
        (binOf S i).tightColor inst.color = some (inst.color i) := by
  classical
  rw [IsRemovableItem]
  have hB : (binOf S i).HasNonAdjColorPerm inst.color :=
    (S.valid (binOf S i) (binOf_mem_bins S i)).2
  have hi : i ∈ binOf S i := mem_binOf S i
  constructor
  · intro herase
    cases ht : (binOf S i).tightColor inst.color with
    | none => exact Or.inl rfl
    | some g =>
      exact Or.inr (congrArg some
        (Finset.color_eq_tightColor_of_erase_hasNonAdjColorPerm hi herase ht).symm)
  · rintro (hnone | hsome)
    · rw [Finset.hasNonAdjColorPerm_iff] at hB ⊢
      rw [Finset.tightColor_eq_none_iff] at hnone
      intro g
      have hg_le : 2 * ((binOf S i).filter fun x ↦ inst.color x = g).card ≤
          (binOf S i).card := by
        have h1 := hB g
        have h2 := hnone g
        omega
      have hsub : ((binOf S i).erase i).filter (fun x ↦ inst.color x = g) ⊆
          (binOf S i).filter fun x ↦ inst.color x = g :=
        Finset.filter_subset_filter _ (Finset.erase_subset _ _)
      have hcard_er : ((binOf S i).erase i).card = (binOf S i).card - 1 :=
        Finset.card_erase_of_mem hi
      have hpos : 1 ≤ (binOf S i).card := Finset.card_pos.mpr ⟨i, hi⟩
      have hle := Finset.card_le_card hsub
      omega
    · exact Finset.hasNonAdjColorPerm_erase_of_eq_tightColor hi hsome

/-- Generalized tight color of `B` under `c`: `some g` if `2 * |B^g| ≥ |B| + 1`, and `none`
otherwise. Coincides with `Finset.tightColor` on valid patterns, and captures the unique forbidden
color on temporary bins `insert i B` formed during two-item moves. -/
noncomputable def tightColorOver (B : Finset ι) (c : ι → κ) : Option κ := by
  classical
  exact if h : ∃ g : κ, B.card + 1 ≤ 2 * (B.filter fun x ↦ c x = g).card
    then some (Classical.choose h) else none

/-- Definitional formula for `tightColorOver`. -/
theorem tightColorOver_def (B : Finset ι) (c : ι → κ) :
    tightColorOver B c = (by
      classical
      exact if h : ∃ g : κ, B.card + 1 ≤ 2 * (B.filter fun x ↦ c x = g).card
        then some (Classical.choose h) else none) := by
  rw [tightColorOver]

/-- At most one color `g` can satisfy `2 * |B^g| ≥ |B| + 1`. -/
theorem tightColorOver_unique {B : Finset ι} {c : ι → κ} [DecidableEq κ] {g₁ g₂ : κ}
    (h₁ : B.card + 1 ≤ 2 * (B.filter fun x ↦ c x = g₁).card)
    (h₂ : B.card + 1 ≤ 2 * (B.filter fun x ↦ c x = g₂).card) :
    g₁ = g₂ := by
  classical
  by_contra hne
  have hdisj : Disjoint (B.filter fun x ↦ c x = g₁) (B.filter fun x ↦ c x = g₂) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  have hsum : (B.filter fun x ↦ c x = g₁).card + (B.filter fun x ↦ c x = g₂).card ≤
      B.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  omega

/-- Characterization of `tightColorOver B c = some g`. -/
theorem tightColorOver_eq_some_iff {B : Finset ι} {c : ι → κ} [DecidableEq κ] {g : κ} :
    tightColorOver B c = some g ↔ B.card + 1 ≤ 2 * (B.filter fun x ↦ c x = g).card := by
  classical
  rw [tightColorOver_def]
  split_ifs with h
  · have hspec : B.card + 1 ≤ 2 * (B.filter fun x ↦ c x = Classical.choose h).card := by
      convert Classical.choose_spec h
    constructor
    · intro heq
      cases Option.some.inj heq
      exact hspec
    · intro hg
      congr 1
      exact tightColorOver_unique hspec hg
  · refine ⟨fun h' ↦ ?_, fun hg ↦ False.elim (h ⟨g, ?_⟩)⟩
    · cases h'
    · convert hg

/-- Characterization of `tightColorOver B c = none`. -/
theorem tightColorOver_eq_none_iff {B : Finset ι} {c : ι → κ} [DecidableEq κ] :
    tightColorOver B c = none ↔ ∀ g : κ, 2 * (B.filter fun x ↦ c x = g).card < B.card + 1 := by
  classical
  rw [tightColorOver_def]
  split_ifs with h
  · constructor
    · intro h'; cases h'
    · intro hall
      rcases h with ⟨g, hg⟩
      exact False.elim (not_lt_of_ge (by convert hg) (hall g))
  · refine ⟨fun _ g ↦ lt_of_not_ge fun hg ↦ h ⟨g, by convert hg⟩, fun _ ↦ rfl⟩

/-- On any set satisfying `HasNonAdjColorPerm`, `tightColorOver` coincides with `Finset.tightColor`.
-/
theorem tightColorOver_eq_tightColor_of_hasNonAdjColorPerm {B : Finset ι} {c : ι → κ}
    (hB : B.HasNonAdjColorPerm c) :
    tightColorOver B c = B.tightColor c := by
  classical
  rw [Finset.hasNonAdjColorPerm_iff] at hB
  apply Option.ext
  intro g
  rw [tightColorOver_eq_some_iff, Finset.tightColor_eq_some_iff]
  have hle := hB g
  omega

/-- When `B` is already a valid color-alternating set and `i ∉ B`, inserting `i` and
`j ∉ insert i B` preserves `HasNonAdjColorPerm` iff `tightColorOver (insert i B) c ≠ some (c j)`.
-/
theorem hasNonAdjColorPerm_insert_insert_iff [DecidableEq ι] {B : Finset ι} {c : ι → κ}
    (hB : B.HasNonAdjColorPerm c) {i j : ι} (hi : i ∉ B) (hj : j ∉ insert i B) :
    (insert j (insert i B)).HasNonAdjColorPerm c ↔ tightColorOver (insert i B) c ≠ some (c j) := by
  classical
  rw [Finset.hasNonAdjColorPerm_iff] at hB ⊢
  rw [ne_eq, tightColorOver_eq_some_iff, Finset.card_insert_of_notMem hj,
    Finset.card_insert_of_notMem hi]
  have hle_B' : ∀ g : κ,
      2 * ((insert i B).filter fun x ↦ c x = g).card ≤ B.card + 3 := by
    intro g
    have hsub : (insert i B).filter (fun x ↦ c x = g) ⊆
        insert i (B.filter fun x ↦ c x = g) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx', hcx⟩
      rcases Finset.mem_insert.mp hx' with rfl | hxB
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxB, hcx⟩)
    have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    have hbg := hB g
    omega
  have hfilt_j : ((insert j (insert i B)).filter fun x ↦ c x = c j) =
      insert j ((insert i B).filter fun x ↦ c x = c j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    tauto
  have hnj : j ∉ (insert i B).filter fun x ↦ c x = c j := fun hm ↦
    hj (Finset.mem_filter.mp hm).1
  constructor
  · intro hins htight
    have hcj := hins (c j)
    rw [hfilt_j, Finset.card_insert_of_notMem hnj] at hcj
    omega
  · intro hnot g
    by_cases hgj : g = c j
    · subst hgj
      rw [hfilt_j, Finset.card_insert_of_notMem hnj]
      omega
    · have hfilt_g : ((insert j (insert i B)).filter fun x ↦ c x = g) =
          (insert i B).filter fun x ↦ c x = g := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx', hcx⟩
          · exact False.elim (hgj hcx.symm)
          · exact ⟨hx', hcx⟩
        · rintro ⟨hx', hcx⟩
          exact ⟨Or.inr hx', hcx⟩
      rw [hfilt_g]
      exact hle_B' g

end RemovabilityAndTightColorOver

section GeneralizedAuxiliaryAlgorithm

variable {ι κ : Type*}

private noncomputable def prevOverAt (c : ι → κ) (bins : List (Finset ι)) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k + 2 => by
    classical
    exact match bins[k + 1]?, bins[k]? with
    | some b1, some b0 =>
      let t1 := tightColorOver b1 c
      let t0 := tightColorOver b0 c
      if t1 ≠ none ∧ t1 = t0 then prevOverAt c bins (k + 1) else k + 1
    | _, _ => k + 1

private lemma prevOverAt_lt (c : ι → κ) (bins : List (Finset ι)) :
    ∀ {j : ℕ}, 1 ≤ j → j ≤ bins.length → prevOverAt c bins j < j
  | 0, hj1, _ => by omega
  | 1, _, _ => by simp [prevOverAt]
  | k + 2, _, hk => by
    classical
    have h1 : bins[k + 1]? = some (bins[k + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have h0 : bins[k]? = some (bins[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    simp only [prevOverAt, h1, h0]
    split_ifs
    · exact lt_trans (prevOverAt_lt c bins (by omega) (by omega)) (Nat.lt_succ_self (k + 1))
    · omega

private lemma prevOverAt_tight_ne (c : ι → κ) (bins : List (Finset ι)) {j : ℕ}
    (hj1 : 1 ≤ j) (hjb : j ≤ bins.length) {g : κ}
    (ht : tightColorOver (bins[j - 1]'(by omega)) c = some g) :
    prevOverAt c bins j = 0 ∨
      tightColorOver (bins[prevOverAt c bins j - 1]'(by
        have := prevOverAt_lt c bins hj1 hjb; omega)) c ≠ some g := by
  classical
  induction j with
  | zero => omega
  | succ j' ih =>
    cases j' with
    | zero => exact Or.inl rfl
    | succ k =>
      have h1 : bins[k + 1]? = some (bins[k + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have h0 : bins[k]? = some (bins[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simp only [prevOverAt, h1, h0]
      split_ifs with hcond
      · have htk : tightColorOver (bins[k]'(by omega)) c = some g := by
          rw [← hcond.2]; exact ht
        exact ih (by omega) (by omega) htk
      · refine Or.inr fun hsame ↦ hcond ⟨?_, ?_⟩
        · simp only [Nat.add_sub_cancel] at ht
          rw [ht]
          exact Option.some_ne_none g
        · simp only [Nat.add_sub_cancel] at ht hsame
          exact ht.trans hsame.symm

private lemma prevOverAt_skip_tight (c : ι → κ) (bins : List (Finset ι)) {j : ℕ}
    (hj1 : 1 ≤ j) (hjb : j ≤ bins.length) {g : κ}
    (ht : tightColorOver (bins[j - 1]'(by omega)) c = some g)
    {r : ℕ} (hr1 : prevOverAt c bins j < r) (hr2 : r ≤ j) :
    tightColorOver (bins[r - 1]'(by omega)) c = some g := by
  classical
  induction j with
  | zero => omega
  | succ j' ih =>
    cases j' with
    | zero =>
      have : r = 1 := by omega
      subst this; exact ht
    | succ k =>
      rcases eq_or_lt_of_le hr2 with rfl | hr_lt
      · exact ht
      · have h1 : bins[k + 1]? = some (bins[k + 1]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        have h0 : bins[k]? = some (bins[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
        simp only [prevOverAt, h1, h0] at hr1
        split_ifs at hr1 with hcond
        · have htk : tightColorOver (bins[k]'(by omega)) c = some g := by
            rw [← hcond.2]; exact ht
          exact ih (by omega) (by omega) htk hr1 (by omega)
        · omega

/-- Generalized `prev` jump vector using `tightColorOver`, of length `bins.length + 1`. -/
noncomputable def auxMoveOverPrev [Fintype ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) : List ℕ :=
  List.ofFn fun j : Fin (bins.length + 1) ↦ prevOverAt inst.color bins j.1

/-- Length of `auxMoveOverPrev` equals `bins.length + 1`. -/
@[simp]
theorem auxMoveOverPrev_length [Fintype ι] (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    (auxMoveOverPrev inst bins).length = bins.length + 1 := by
  rw [auxMoveOverPrev, List.length_ofFn]

private lemma auxMoveOverPrev_getElem [Fintype ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) {j : ℕ} (hj : j ≤ bins.length) :
    (auxMoveOverPrev inst bins)[j]'(by simp; omega) = prevOverAt inst.color bins j := by
  simp only [auxMoveOverPrev, List.getElem_ofFn]

/-- One correction round of the generalized Auxiliary Algorithm using `tightColorOver`. -/
noncomputable def auxMoveOverFixRound [Fintype ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (prev : List ℕ) (excl : ℕ) (col : κ) (t : ℕ) : AuxFixResult := by
  classical
  let hitExcl : Prop := t ≠ 0 ∧ t = excl
  let t1 := if hitExcl then t - 1 else t
  let e1 := if hitExcl then 1 else 0
  let hitTight : Prop :=
    t1 ≠ 0 ∧ (bins[t1 - 1]?).bind (fun B ↦ tightColorOver B inst.color) = some col
  let t2 := if hitTight then prev.getD t1 0 else t1
  let c2 := if hitTight then 1 else 0
  exact ⟨t2, e1, c2⟩

/-- Definitional formula for `auxMoveOverFixRound`. -/
theorem auxMoveOverFixRound_def [Fintype ι] (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (prev : List ℕ) (excl : ℕ) (col : κ) (t : ℕ) :
    auxMoveOverFixRound inst bins prev excl col t = (by
      classical
      let hitExcl : Prop := t ≠ 0 ∧ t = excl
      let t1 := if hitExcl then t - 1 else t
      let e1 := if hitExcl then 1 else 0
      let hitTight : Prop :=
        t1 ≠ 0 ∧ (bins[t1 - 1]?).bind (fun B ↦ tightColorOver B inst.color) = some col
      let t2 := if hitTight then prev.getD t1 0 else t1
      let c2 := if hitTight then 1 else 0
      exact ⟨t2, e1, c2⟩) := by
  rw [auxMoveOverFixRound]

/-- Two-round correction pass of the generalized Auxiliary Algorithm using `tightColorOver`. -/
noncomputable def auxMoveOverFix [Fintype ι] (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (prev : List ℕ) (exclBin : ι → ℕ) (i : ι) (t₀ : ℕ) : AuxFixResult :=
  let r1 := auxMoveOverFixRound inst bins prev (exclBin i) (inst.color i) t₀
  let r2 := auxMoveOverFixRound inst bins prev (exclBin i) (inst.color i) r1.target
  ⟨r2.target, r1.exclCount + r2.exclCount, r1.tightCount + r2.tightCount⟩

/-- Definitional formula for `auxMoveOverFix`. -/
theorem auxMoveOverFix_def [Fintype ι] (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (prev : List ℕ) (exclBin : ι → ℕ) (i : ι) (t₀ : ℕ) :
    auxMoveOverFix inst bins prev exclBin i t₀ =
      let r1 := auxMoveOverFixRound inst bins prev (exclBin i) (inst.color i) t₀
      let r2 := auxMoveOverFixRound inst bins prev (exclBin i) (inst.color i) r1.target
      ⟨r2.target, r1.exclCount + r2.exclCount, r1.tightCount + r2.tightCount⟩ := by
  rw [auxMoveOverFix]

private lemma auxMoveOverFixRound_inv [Fintype ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (excl : ℕ) (col : κ) {t : ℕ} (ht : t ≤ bins.length) :
    let res := auxMoveOverFixRound inst bins (auxMoveOverPrev inst bins) excl col t
    res.target ≤ t ∧ res.exclCount ≤ 1 ∧ res.tightCount ≤ 1 ∧
      (res.exclCount = 1 → res.target < excl) ∧
      (res.target = 0 ∨ ∀ (h : 1 ≤ res.target ∧ res.target ≤ bins.length),
        tightColorOver (bins[res.target - 1]'(by omega)) inst.color ≠ some col) ∧
      ((t = 0 ∨ t ≠ excl) →
        (t = 0 ∨ ∀ (h : 1 ≤ t ∧ t ≤ bins.length),
          tightColorOver (bins[t - 1]'(by omega)) inst.color ≠ some col) →
        res.target = t ∧ res.exclCount = 0 ∧ res.tightCount = 0) ∧
      (∀ (r : ℕ) (hr1 : res.target < r) (hr2 : r ≤ t),
        r = excl ∨ tightColorOver (bins[r - 1]'(by omega)) inst.color = some col) := by
  classical
  dsimp only
  set prev := auxMoveOverPrev inst bins
  set res := auxMoveOverFixRound inst bins prev excl col t
  let hitExcl : Prop := t ≠ 0 ∧ t = excl
  let t1 := if hitExcl then t - 1 else t
  let e1 := if hitExcl then 1 else 0
  let hitTight : Prop :=
    t1 ≠ 0 ∧ (bins[t1 - 1]?).bind (fun B ↦ tightColorOver B inst.color) = some col
  let t2 := if hitTight then prev.getD t1 0 else t1
  let c2 := if hitTight then 1 else 0
  have hdef : res = ⟨t2, e1, c2⟩ := auxMoveOverFixRound_def inst bins prev excl col t
  have ht_eq : res.target = t2 := congrArg AuxFixResult.target hdef
  have he_eq : res.exclCount = e1 := congrArg AuxFixResult.exclCount hdef
  have hc_eq : res.tightCount = c2 := congrArg AuxFixResult.tightCount hdef
  have ht1_le : t1 ≤ t := by dsimp only [t1]; split_ifs <;> omega
  have ht1_len : t1 ≤ bins.length := le_trans ht1_le ht
  have he1_le : e1 ≤ 1 := by dsimp only [e1]; split_ifs <;> omega
  have hc2_le : c2 ≤ 1 := by dsimp only [c2]; split_ifs <;> omega
  have he1_excl : e1 = 1 → t1 < excl := by
    intro he; dsimp only [e1, t1, hitExcl] at he ⊢; split_ifs at he ⊢; omega
  have ht2_le_t1 : t2 ≤ t1 := by
    dsimp only [t2]
    split_ifs with h
    · have hlen_p : t1 < prev.length := by simp [prev]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_p, Option.getD_some,
        auxMoveOverPrev_getElem inst bins ht1_len]
      exact le_of_lt (prevOverAt_lt inst.color bins (by omega) ht1_len)
    · exact le_rfl
  have ht2_le : t2 ≤ t := le_trans ht2_le_t1 ht1_le
  have ht2_tight : t2 = 0 ∨ ∀ (h : 1 ≤ t2 ∧ t2 ≤ bins.length),
      tightColorOver (bins[t2 - 1]'(by omega)) inst.color ≠ some col := by
    dsimp only [t2]
    split_ifs with h
    · have hbin : bins[t1 - 1]? = some (bins[t1 - 1]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      have htc : tightColorOver (bins[t1 - 1]'(by omega)) inst.color = some col := by
        simpa [hbin] using h.2
      have hlen_p : t1 < prev.length := by simp [prev]; omega
      have hget : prev.getD t1 0 = prevOverAt inst.color bins t1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_p, Option.getD_some,
          auxMoveOverPrev_getElem inst bins ht1_len]
      rcases prevOverAt_tight_ne inst.color bins (by omega) ht1_len htc with h0 | hne
      · exact Or.inl (hget.trans h0)
      · refine Or.inr fun _ ↦ ?_
        have hlt_p := prevOverAt_lt inst.color bins (by omega) ht1_len
        have hbin2 : bins[prev.getD t1 0 - 1]'(by omega) =
            bins[prevOverAt inst.color bins t1 - 1]'(by omega) := by
          congr 1; exact congrArg (· - 1) hget
        rw [hbin2]; exact hne
    · by_cases ht1_0 : t1 = 0
      · exact Or.inl ht1_0
      · refine Or.inr fun _ ↦ ?_
        have hbin : bins[t1 - 1]? = some (bins[t1 - 1]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        exact fun hbad ↦ h ⟨ht1_0, by simpa [hbin] using hbad⟩
  have hnoop : (t = 0 ∨ t ≠ excl) →
      (t = 0 ∨ ∀ (h : 1 ≤ t ∧ t ≤ bins.length),
        tightColorOver (bins[t - 1]'(by omega)) inst.color ≠ some col) →
      t2 = t ∧ e1 = 0 ∧ c2 = 0 := by
    intro hne hnt
    have hnot1 : ¬ hitExcl := fun ⟨h0, heq⟩ ↦ hne.elim h0 (· heq)
    have ht1_eq : t1 = t := ite_eq_right hnot1
    have he1_eq : e1 = 0 := ite_eq_right hnot1
    have hnot2 : ¬ hitTight := by
      rintro ⟨h0, htc⟩
      rw [ht1_eq] at h0 htc
      rcases hnt with rfl | hnt'
      · exact h0 rfl
      · have hbin : bins[t - 1]? = some (bins[t - 1]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        exact hnt' ⟨by omega, ht⟩ (by simpa [hbin] using htc)
    exact ⟨(ite_eq_right hnot2).trans ht1_eq, he1_eq, ite_eq_right hnot2⟩
  have hskip : ∀ (r : ℕ) (_ : t2 < r) (_ : r ≤ t),
      r = excl ∨ tightColorOver (bins[r - 1]'(by omega)) inst.color = some col := by
    intro r hr1 hr2
    by_cases hr_le_t1 : r ≤ t1
    · dsimp only [t2] at hr1
      split_ifs at hr1 with h
      · have hbin : bins[t1 - 1]? = some (bins[t1 - 1]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        have htc : tightColorOver (bins[t1 - 1]'(by omega)) inst.color = some col := by
          simpa [hbin] using h.2
        have hlen_p : t1 < prev.length := by simp [prev]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_p, Option.getD_some,
          auxMoveOverPrev_getElem inst bins ht1_len] at hr1
        exact Or.inr (prevOverAt_skip_tight inst.color bins (by omega) ht1_len htc hr1 hr_le_t1)
      · omega
    · dsimp only [t1] at hr_le_t1; split_ifs at hr_le_t1 <;> [exact Or.inl (by omega); omega]
  refine ⟨ht_eq ▸ ht2_le, he_eq ▸ he1_le, hc_eq ▸ hc2_le, ?_, ?_, ?_, ?_⟩
  · intro he
    rw [he_eq] at he
    exact ht_eq ▸ lt_of_le_of_lt ht2_le_t1 (he1_excl he)
  · rcases ht2_tight with h0 | hnt
    · exact Or.inl (ht_eq.trans h0)
    · refine Or.inr fun h ↦ ?_
      have ht2_ge : 1 ≤ t2 := ht_eq ▸ h.1
      have ht2_le_len : t2 ≤ bins.length := ht_eq ▸ h.2
      have hbin : bins[res.target - 1]'(by omega) = bins[t2 - 1]'(by omega) := by
        simp only [ht_eq]
      rw [hbin]
      exact hnt ⟨ht2_ge, ht2_le_len⟩
  · intro hne hnt
    obtain ⟨h1, h2, h3⟩ := hnoop hne hnt
    exact ⟨ht_eq.trans h1, he_eq.trans h2, hc_eq.trans h3⟩
  · intro r hr1 hr2
    exact hskip r (ht_eq ▸ hr1) hr2

private lemma auxMoveOverFix_inv [Fintype ι] (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (exclBin : ι → ℕ) (i : ι) {t₀ : ℕ} (ht₀ : t₀ ≤ bins.length) :
    let res := auxMoveOverFix inst bins (auxMoveOverPrev inst bins) exclBin i t₀
    res.target ≤ t₀ ∧ res.exclCount ≤ 1 ∧ res.tightCount ≤ 2 ∧
      (res.target = 0 ∨ res.target ≠ exclBin i) ∧
      (res.target = 0 ∨ ∀ (h : 1 ≤ res.target ∧ res.target ≤ bins.length),
        tightColorOver (bins[res.target - 1]'(by omega)) inst.color ≠ some (inst.color i)) ∧
      (∀ (r : ℕ) (hr1 : res.target < r) (hr2 : r ≤ t₀),
        r = exclBin i ∨ tightColorOver (bins[r - 1]'(by omega)) inst.color =
          some (inst.color i)) := by
  dsimp only
  set prev := auxMoveOverPrev inst bins
  set res := auxMoveOverFix inst bins prev exclBin i t₀
  set r1 := auxMoveOverFixRound inst bins prev (exclBin i) (inst.color i) t₀
  set r2 := auxMoveOverFixRound inst bins prev (exclBin i) (inst.color i) r1.target
  have hdef :
      res = ⟨r2.target, r1.exclCount + r2.exclCount, r1.tightCount + r2.tightCount⟩ := by
    simp only [res, r1, r2, prev, auxMoveOverFix_def]
  have ht_eq : res.target = r2.target := by rw [hdef]
  have he_eq : res.exclCount = r1.exclCount + r2.exclCount := by rw [hdef]
  have hc_eq : res.tightCount = r1.tightCount + r2.tightCount := by rw [hdef]
  obtain ⟨ht1_le, he1_le, hc1_le, he1_excl, ht1_tight, _, h1_skip⟩ :=
    auxMoveOverFixRound_inv inst bins (exclBin i) (inst.color i) ht₀
  have ht1_le' : r1.target ≤ t₀ := ht1_le
  have he1_le' : r1.exclCount ≤ 1 := he1_le
  have hc1_le' : r1.tightCount ≤ 1 := hc1_le
  have hr1_len : r1.target ≤ bins.length := le_trans ht1_le' ht₀
  obtain ⟨ht2_le, he2_le, hc2_le, he2_excl, ht2_tight, h2_noop, h2_skip⟩ :=
    auxMoveOverFixRound_inv inst bins (exclBin i) (inst.color i) hr1_len
  have ht2_le' : r2.target ≤ r1.target := ht2_le
  have he2_le' : r2.exclCount ≤ 1 := he2_le
  have hc2_le' : r2.tightCount ≤ 1 := hc2_le
  have hexcl_le : r1.exclCount + r2.exclCount ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he1_le' with h0 | h1e
    · omega
    · have hnoop : r2.target = r1.target ∧ r2.exclCount = 0 ∧ r2.tightCount = 0 :=
        h2_noop (Or.inr (ne_of_lt (he1_excl h1e))) ht1_tight
      omega
  have hne_excl : r2.target = 0 ∨ r2.target ≠ exclBin i := by
    by_cases hcond : r1.target = 0 ∨ r1.target ≠ exclBin i
    · have hnoop : r2.target = r1.target ∧ r2.exclCount = 0 ∧ r2.tightCount = 0 :=
        h2_noop hcond ht1_tight
      rw [hnoop.1]; exact hcond
    · push Not at hcond
      have he2 : r2.exclCount = 1 := by
        dsimp only [r2]
        rw [auxMoveOverFixRound_def]
        dsimp only
        classical
        rw [ite_eq_left hcond]
      exact Or.inr (ne_of_lt (he2_excl he2))
  have hskip : ∀ (r : ℕ) (_ : r2.target < r) (_ : r ≤ t₀),
      r = exclBin i ∨
        tightColorOver (bins[r - 1]'(by omega)) inst.color = some (inst.color i) := by
    intro r hr1 hr2
    by_cases hr_le : r ≤ r1.target
    · exact h2_skip r hr1 hr_le
    · exact h1_skip r (Nat.lt_of_not_ge hr_le) hr2
  refine ⟨ht_eq ▸ le_trans ht2_le' ht1_le', he_eq ▸ hexcl_le, ?_,
    ht_eq ▸ hne_excl, ?_, ?_⟩
  · rw [hc_eq]; omega
  · rcases ht2_tight with h0 | hnt
    · exact Or.inl (ht_eq.trans h0)
    · refine Or.inr fun h ↦ ?_
      have hr2_ge : 1 ≤ r2.target := ht_eq ▸ h.1
      have hr2_le : r2.target ≤ bins.length := ht_eq ▸ h.2
      have hbin : bins[res.target - 1]'(by omega) = bins[r2.target - 1]'(by omega) := by
        simp only [ht_eq]
      rw [hbin]
      exact hnt ⟨hr2_ge, hr2_le⟩
  · intro r hr1 hr2
    exact hskip r (ht_eq ▸ hr1) hr2

private lemma advancePtr_le_length' [Fintype ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (i : ι) :
    ∀ last : ℕ, last ≤ bins.length → advancePtr inst bins i last ≤ bins.length := by
  intro last hlast
  rw [advancePtr_def]
  split_ifs
  · exact advancePtr_le_length' inst bins i (last + 1) (by omega)
  · exact hlast
  · exact hlast
termination_by last => bins.length - last

/-- Single-item generalized Auxiliary Algorithm output using `tightColorOver`. -/
noncomputable def auxMoveOverOne [Fintype ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) (i : ι) : ℕ :=
  (auxMoveOverFix inst bins (auxMoveOverPrev inst bins) exclBin i
    (advancePtr inst bins i 0)).target

/-- Definitional formula for `auxMoveOverOne`. -/
theorem auxMoveOverOne_def [Fintype ι] (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (exclBin : ι → ℕ) (i : ι) :
    auxMoveOverOne inst bins exclBin i =
      (auxMoveOverFix inst bins (auxMoveOverPrev inst bins) exclBin i
        (advancePtr inst bins i 0)).target := by
  rw [auxMoveOverOne]

/-- Bound `auxMoveOverOne inst bins exclBin i ≤ bins.length`. -/
theorem auxMoveOverOne_le_length [Fintype ι] (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (exclBin : ι → ℕ) (i : ι) :
    auxMoveOverOne inst bins exclBin i ≤ bins.length := by
  have hptr := advancePtr_le_length' inst bins i 0 (Nat.zero_le _)
  exact le_trans (auxMoveOverFix_inv inst bins exclBin i hptr).1 hptr

/-- Exact optimality of `auxMoveOverOne` under non-increasing `resCap` using `tightColorOver`. -/
theorem auxMoveOverOne_correct [Fintype ι] (inst : CBPPInstance ι κ) {bins : List (Finset ι)}
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A))
    (exclBin : ι → ℕ) (i : ι) :
    let t := auxMoveOverOne inst bins exclBin i
    t ≤ bins.length ∧
      (∀ (ht1 : 1 ≤ t),
        t ≠ exclBin i ∧
        inst.weight i ≤ inst.resCap (bins[t - 1]'(by
          have := auxMoveOverOne_le_length inst bins exclBin i; omega)) ∧
        tightColorOver (bins[t - 1]'(by
          have := auxMoveOverOne_le_length inst bins exclBin i; omega))
          inst.color ≠ some (inst.color i)) ∧
      (∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ bins.length),
        r ≠ exclBin i →
        inst.weight i ≤ inst.resCap (bins[r - 1]'(by omega)) →
        tightColorOver (bins[r - 1]'(by omega)) inst.color ≠ some (inst.color i) →
        r ≤ t) ∧
      (t = 0 ↔ ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ bins.length),
        r = exclBin i ∨
        inst.resCap (bins[r - 1]'(by omega)) < inst.weight i ∨
        tightColorOver (bins[r - 1]'(by omega)) inst.color = some (inst.color i)) := by
  dsimp only
  set t₀ := advancePtr inst bins i 0
  have hrel := advancePtr_spec inst hbins i
  dsimp only at hrel
  have hfix := auxMoveOverFix_inv inst bins exclBin i hrel.1
  dsimp only at hfix
  set t := auxMoveOverOne inst bins exclBin i
  have ht_eq : t = (auxMoveOverFix inst bins (auxMoveOverPrev inst bins) exclBin i t₀).target :=
    rfl
  have ht_le_len : t ≤ bins.length := auxMoveOverOne_le_length inst bins exclBin i
  have hvalid : ∀ (ht1 : 1 ≤ t),
      t ≠ exclBin i ∧ inst.weight i ≤ inst.resCap (bins[t - 1]'(by omega)) ∧
        tightColorOver (bins[t - 1]'(by omega)) inst.color ≠ some (inst.color i) := by
    intro ht1
    refine ⟨?_, (hrel.2 t ht1 ht_le_len).mpr (ht_eq ▸ hfix.1), ?_⟩
    · rcases hfix.2.2.2.1 with h0 | hne
      · rw [← ht_eq] at h0; omega
      · exact ht_eq ▸ hne
    · rcases hfix.2.2.2.2.1 with h0 | hnt
      · rw [← ht_eq] at h0; omega
      · have hbin : bins[t - 1]'(by omega) =
            bins[(auxMoveOverFix inst bins (auxMoveOverPrev inst bins) exclBin i t₀).target - 1]'(
              by rw [← ht_eq]; omega) := by congr 1
        rw [hbin]; exact hnt ⟨ht_eq ▸ ht1, ht_eq ▸ ht_le_len⟩
  have hmax : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ bins.length),
      r ≠ exclBin i → inst.weight i ≤ inst.resCap (bins[r - 1]'(by omega)) →
      tightColorOver (bins[r - 1]'(by omega)) inst.color ≠ some (inst.color i) → r ≤ t := by
    intro r hr1 hr2 hne hcap htc
    have hrt₀ := (hrel.2 r hr1 hr2).mp hcap
    by_contra hgt
    rcases hfix.2.2.2.2.2 r (by rw [← ht_eq]; omega) hrt₀ with he | hc
    · exact hne he
    · exact htc hc
  refine ⟨ht_le_len, hvalid, hmax, ⟨fun h0 r hr1 hr2 ↦ ?_, fun hall ↦ ?_⟩⟩
  · by_contra hnot; push Not at hnot
    have := hmax r hr1 hr2 hnot.1 hnot.2.1 hnot.2.2; omega
  · by_contra hne0
    have h1 := Nat.pos_of_ne_zero hne0
    have hv := hvalid h1
    rcases hall t h1 ht_le_len with he | hlt | htc
    · exact hv.1 he
    · linarith [hv.2.1]
    · exact hv.2.2 htc

/-- Batch correction pass for the generalized Auxiliary Algorithm using `tightColorOver`. -/
noncomputable def auxMoveOverFixList [Fintype ι] (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (prev : List ℕ) (exclBin : ι → ℕ) : List ι → List ℕ → List ℕ × ℕ
  | [], _ => ([], 0)
  | _, [] => ([], 0)
  | i :: is, t :: ts =>
    let r := auxMoveOverFix inst bins prev exclBin i t
    let rest := auxMoveOverFixList inst bins prev exclBin is ts
    (r.target :: rest.1, r.corrCount + rest.2)

private lemma auxMoveOverFixList_length [Fintype ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (prev : List ℕ) (exclBin : ι → ℕ) :
    ∀ (is : List ι) (ts : List ℕ), is.length = ts.length →
      (auxMoveOverFixList inst bins prev exclBin is ts).1.length = is.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | i :: is, t :: ts, h => by
    simp only [auxMoveOverFixList, List.length_cons] at h ⊢
    exact congrArg Nat.succ (auxMoveOverFixList_length inst bins prev exclBin is ts
      (Nat.succ.inj h))

private lemma auxMoveOverFixList_getElem [Fintype ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (prev : List ℕ) (exclBin : ι → ℕ) :
    ∀ (is : List ι) (ts : List ℕ) (hlen : is.length = ts.length) (idx : ℕ) (hidx : idx < is.length),
      ((auxMoveOverFixList inst bins prev exclBin is ts).1)[idx]'(by
        rw [auxMoveOverFixList_length inst bins prev exclBin is ts hlen]; exact hidx) =
        (auxMoveOverFix inst bins prev exclBin (is[idx]'hidx) (ts[idx]'(by omega))).target
  | [], _, _, _, hidx => by simp at hidx
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | i :: is, t :: ts, hlen, 0, _ => by simp [auxMoveOverFixList]
  | i :: is, t :: ts, hlen, idx + 1, hidx => by
    simp only [auxMoveOverFixList, List.getElem_cons_succ]
    simp only [List.length_cons] at hlen hidx
    exact auxMoveOverFixList_getElem inst bins prev exclBin is ts (Nat.succ.inj hlen) idx (by omega)

private lemma auxMoveOverFixList_steps_le [Fintype ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) :
    ∀ (is : List ι) (ts : List ℕ), is.length = ts.length → (∀ t ∈ ts, t ≤ bins.length) →
      (auxMoveOverFixList inst bins (auxMoveOverPrev inst bins) exclBin is ts).2 ≤ 3 * is.length
  | [], [], _, _ => by simp [auxMoveOverFixList]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | i :: is, t :: ts, hlen, hts => by
    simp only [auxMoveOverFixList, List.length_cons] at hlen ⊢
    have hinv := auxMoveOverFix_inv inst bins exclBin i (hts t List.mem_cons_self)
    have hc : (auxMoveOverFix inst bins (auxMoveOverPrev inst bins) exclBin i t).corrCount ≤ 3 := by
      rw [AuxFixResult.corrCount_apply]; omega
    have ih := auxMoveOverFixList_steps_le inst bins exclBin is ts (Nat.succ.inj hlen)
      (fun u hu ↦ hts u (List.mem_cons_of_mem t hu))
    omega

/-- Generalized three-phase Auxiliary Algorithm using `tightColorOver`. -/
noncomputable def auxMoveOverAlg [Fintype ι] (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) : AuxAlgResult :=
  let relaxed := auxMoveRelaxed inst items bins
  let prev := auxMoveOverPrev inst bins
  let fixed := auxMoveOverFixList inst bins prev exclBin items relaxed
  ⟨fixed.1, auxMoveRelaxedSteps inst items bins, bins.length, fixed.2⟩

/-- Definitional formula for `auxMoveOverAlg`. -/
theorem auxMoveOverAlg_def [Fintype ι] (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) :
    auxMoveOverAlg inst items bins exclBin =
      let relaxed := auxMoveRelaxed inst items bins
      let prev := auxMoveOverPrev inst bins
      let fixed := auxMoveOverFixList inst bins prev exclBin items relaxed
      ⟨fixed.1, auxMoveRelaxedSteps inst items bins, bins.length, fixed.2⟩ := by
  rw [auxMoveOverAlg]

/-- Length of `(auxMoveOverAlg inst items bins exclBin).targets` equals `items.length`. -/
@[simp]
theorem auxMoveOverAlg_targets_length [Fintype ι] (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) :
    (auxMoveOverAlg inst items bins exclBin).targets.length = items.length := by
  exact auxMoveOverFixList_length inst bins (auxMoveOverPrev inst bins) exclBin items
    (auxMoveRelaxed inst items bins) (auxMoveRelaxed_length inst items bins).symm

/-- Entrywise characterization of `auxMoveOverAlg` via `auxMoveOverFix` and `auxMoveRelaxed`. -/
theorem auxMoveOverAlg_getElem_eq_auxMoveOverFix [Fintype ι] (inst : CBPPInstance ι κ)
    (items : List ι) (bins : List (Finset ι)) (exclBin : ι → ℕ) {idx : ℕ}
    (hidx : idx < items.length) :
    (auxMoveOverAlg inst items bins exclBin).targets[idx]'(by simp [hidx]) =
      (auxMoveOverFix inst bins (auxMoveOverPrev inst bins) exclBin (items[idx]'hidx)
        ((auxMoveRelaxed inst items bins)[idx]'(by simp [hidx]))).target := by
  exact auxMoveOverFixList_getElem inst bins (auxMoveOverPrev inst bins) exclBin items
    (auxMoveRelaxed inst items bins) (auxMoveRelaxed_length inst items bins).symm idx hidx

/-- Entrywise characterization of `auxMoveOverAlg` via `auxMoveOverOne` under sorted inputs. -/
theorem auxMoveOverAlg_getElem_eq_auxMoveOverOne [Fintype ι] (inst : CBPPInstance ι κ)
    {items : List ι} {bins : List (Finset ι)}
    (hitems : items.Pairwise (fun a b ↦ inst.weight b ≤ inst.weight a))
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A))
    (exclBin : ι → ℕ) {idx : ℕ} (hidx : idx < items.length) :
    (auxMoveOverAlg inst items bins exclBin).targets[idx]'(by simp [hidx]) =
      auxMoveOverOne inst bins exclBin (items[idx]'hidx) := by
  rw [auxMoveOverAlg_getElem_eq_auxMoveOverFix,
    auxMoveRelaxed_eq_advancePtr inst hitems hbins hidx, auxMoveOverOne_def]

/-- Unconditional upper bound: every target of `auxMoveOverAlg` is at most `bins.length`. -/
theorem auxMoveOverAlg_target_le_length [Fintype ι] (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) {idx : ℕ} (hidx : idx < items.length) :
    (auxMoveOverAlg inst items bins exclBin).targets[idx]'(by simp [hidx]) ≤ bins.length := by
  rw [auxMoveOverAlg_getElem_eq_auxMoveOverFix inst items bins exclBin hidx]
  have hrel : (auxMoveRelaxed inst items bins)[idx]'(by simp [hidx]) ≤ bins.length :=
    auxMoveRelaxed_mem_le_length inst items bins (List.getElem_mem _)
  exact le_trans (auxMoveOverFix_inv inst bins exclBin (items[idx]'hidx) hrel).1 hrel

/-- Exact optimality of the generalized batch Auxiliary Algorithm `auxMoveOverAlg`. -/
theorem auxMoveOverAlg_correct [Fintype ι] (inst : CBPPInstance ι κ) {items : List ι}
    {bins : List (Finset ι)}
    (hitems : items.Pairwise (fun a b ↦ inst.weight b ≤ inst.weight a))
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A))
    (exclBin : ι → ℕ) {idx : ℕ} (hidx : idx < items.length) :
    let t := (auxMoveOverAlg inst items bins exclBin).targets[idx]'(by simp [hidx])
    t ≤ bins.length ∧
      (∀ (ht1 : 1 ≤ t),
        t ≠ exclBin (items[idx]'hidx) ∧
        inst.weight (items[idx]'hidx) ≤
          inst.resCap (bins[t - 1]'(by
            have := auxMoveOverAlg_target_le_length inst items bins exclBin hidx; omega)) ∧
        tightColorOver (bins[t - 1]'(by
          have := auxMoveOverAlg_target_le_length inst items bins exclBin hidx; omega))
          inst.color ≠ some (inst.color (items[idx]'hidx))) ∧
      (∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ bins.length),
        r ≠ exclBin (items[idx]'hidx) →
        inst.weight (items[idx]'hidx) ≤ inst.resCap (bins[r - 1]'(by omega)) →
        tightColorOver (bins[r - 1]'(by omega)) inst.color ≠
          some (inst.color (items[idx]'hidx)) →
        r ≤ t) ∧
      (t = 0 ↔ ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ bins.length),
        r = exclBin (items[idx]'hidx) ∨
        inst.resCap (bins[r - 1]'(by omega)) < inst.weight (items[idx]'hidx) ∨
        tightColorOver (bins[r - 1]'(by omega)) inst.color =
          some (inst.color (items[idx]'hidx))) := by
  dsimp only
  have h1 := auxMoveOverOne_correct inst hbins exclBin (items[idx]'hidx)
  dsimp only at h1
  have heq := auxMoveOverAlg_getElem_eq_auxMoveOverOne inst hitems hbins exclBin hidx
  refine ⟨auxMoveOverAlg_target_le_length inst items bins exclBin hidx, fun ht1 ↦ ?_,
    fun r hr1 hr2 hne hw ht ↦ ?_, ?_⟩
  · have hv := h1.2.1 (heq ▸ ht1)
    have hbin : bins[(auxMoveOverAlg inst items bins exclBin).targets[idx]'(by simp [hidx]) - 1]'(
        by have := auxMoveOverAlg_target_le_length inst items bins exclBin hidx; omega) =
        bins[auxMoveOverOne inst bins exclBin (items[idx]'hidx) - 1]'(by
          have := auxMoveOverOne_le_length inst bins exclBin (items[idx]'hidx); omega) := by
      congr 1; omega
    exact ⟨by rw [heq]; exact hv.1, by rw [hbin]; exact hv.2.1, by rw [hbin]; exact hv.2.2⟩
  · have hle := h1.2.2.1 r hr1 hr2 hne hw ht
    omega
  · constructor
    · intro h0; rw [heq] at h0; exact h1.2.2.2.mp h0
    · intro hall; rw [heq]; exact h1.2.2.2.mpr hall

/-- Linear step bound for `auxMoveOverAlg`: `totalSteps ≤ 4 * items.length + 2 * bins.length`. -/
theorem auxMoveOverAlg_steps_le [Fintype ι] (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) :
    (auxMoveOverAlg inst items bins exclBin).totalSteps ≤ 4 * items.length + 2 * bins.length := by
  rw [AuxAlgResult.totalSteps_apply]
  have h1 := auxMoveRelaxed_steps_le inst items bins
  have h3 := auxMoveOverFixList_steps_le inst bins exclBin items
    (auxMoveRelaxed inst items bins) (auxMoveRelaxed_length inst items bins).symm
    (fun t ht ↦ auxMoveRelaxed_mem_le_length inst items bins ht)
  change auxMoveRelaxedSteps inst items bins + bins.length +
      (auxMoveOverFixList inst bins (auxMoveOverPrev inst bins) exclBin items
        (auxMoveRelaxed inst items bins)).2 ≤ 4 * items.length + 2 * bins.length
  omega

/-- Matching linear lower bound for `auxMoveOverAlg`:
`items.length + bins.length ≤ totalSteps`. -/
theorem auxMoveOverAlg_steps_ge [Fintype ι] (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) :
    items.length + bins.length ≤ (auxMoveOverAlg inst items bins exclBin).totalSteps := by
  rw [auxMoveOverAlg_def, AuxAlgResult.totalSteps_apply]
  dsimp only
  have h1 := auxMoveRelaxed_steps_ge inst items bins
  omega

/-- Nonzero move pairs `(i, r)` (`1 ≤ r ≤ bins.length`) produced by `auxMoveOverAlg`. -/
noncomputable def auxMoveOverAlgMoves [Fintype ι] (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) : List (ι × ℕ) :=
  (items.zip (auxMoveOverAlg inst items bins exclBin).targets).filter (fun p ↦ p.2 ≠ 0)

/-- Definitional formula for `auxMoveOverAlgMoves`. -/
theorem auxMoveOverAlgMoves_def [Fintype ι] (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) :
    auxMoveOverAlgMoves inst items bins exclBin =
      (items.zip (auxMoveOverAlg inst items bins exclBin).targets).filter (fun p ↦ p.2 ≠ 0) := by
  rw [auxMoveOverAlgMoves]

/-- Under sorted items and bins, membership in `auxMoveOverAlgMoves` characterizes items admitting
a valid destination bin paired with `auxMoveOverOne`. -/
theorem auxMoveOverAlgMoves_mem_iff [Fintype ι] (inst : CBPPInstance ι κ) {items : List ι}
    {bins : List (Finset ι)}
    (hitems : items.Pairwise (fun a b ↦ inst.weight b ≤ inst.weight a))
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A))
    (exclBin : ι → ℕ) {i : ι} {r : ℕ} :
    (i, r) ∈ auxMoveOverAlgMoves inst items bins exclBin ↔
      i ∈ items ∧ r = auxMoveOverOne inst bins exclBin i ∧ 1 ≤ r := by
  rw [auxMoveOverAlgMoves_def, List.mem_filter]
  simp only [ne_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hzip, hr0⟩
    rw [List.mem_iff_getElem] at hzip
    rcases hzip with ⟨idx, hidx, hpair⟩
    have hidx_i : idx < items.length := by
      simpa [List.length_zip, auxMoveOverAlg_targets_length] using hidx
    simp only [List.getElem_zip, Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    refine ⟨List.getElem_mem hidx_i, ?_, Nat.pos_of_ne_zero hr0⟩
    exact auxMoveOverAlg_getElem_eq_auxMoveOverOne inst hitems hbins exclBin hidx_i
  · rintro ⟨hi_mem, rfl, hr1⟩
    obtain ⟨idx, hidx_i, rfl⟩ := List.getElem_of_mem hi_mem
    refine ⟨?_, by omega⟩
    rw [List.mem_iff_getElem]
    refine ⟨idx, by simp [List.length_zip, auxMoveOverAlg_targets_length, hidx_i], ?_⟩
    simp only [List.getElem_zip, Prod.mk.injEq]
    exact ⟨trivial, auxMoveOverAlg_getElem_eq_auxMoveOverOne inst hitems hbins exclBin hidx_i⟩

private lemma prevOverAt_eq_auxMovePrev [Fintype ι] (inst : CBPPInstance ι κ)
    {bins : List (Finset ι)} (hperm : ∀ B ∈ bins, B.HasNonAdjColorPerm inst.color) :
    ∀ (j : ℕ) (hj : j ≤ bins.length),
      prevOverAt inst.color bins j = (auxMovePrev inst bins)[j]'(by simp; omega)
  | 0, _ => by simp [prevOverAt]
  | 1, h1 => by rw [auxMovePrev_one inst h1]; rfl
  | m + 2, hm => by
    classical
    have h1 : bins[m + 1]? = some (bins[m + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have h0 : bins[m]? = some (bins[m]'(by omega)) := List.getElem?_eq_getElem (by omega)
    rw [auxMovePrev_succ inst (by omega) hm]
    simp only [prevOverAt, h1, h0, show m + 2 - 1 = m + 1 from rfl,
      show m + 2 - 2 = m from rfl]
    have ht1 := tightColorOver_eq_tightColor_of_hasNonAdjColorPerm
      (hperm _ (List.getElem_mem (l := bins) (n := m + 1) (by omega)))
    have ht0 := tightColorOver_eq_tightColor_of_hasNonAdjColorPerm
      (hperm _ (List.getElem_mem (l := bins) (n := m) (by omega)))
    rw [ht1, ht0]
    by_cases hcond : (bins[m + 1]'(by omega)).tightColor inst.color ≠ none ∧
        (bins[m + 1]'(by omega)).tightColor inst.color =
          (bins[m]'(by omega)).tightColor inst.color
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      exact prevOverAt_eq_auxMovePrev inst hperm (m + 1) (by omega)
    · rw [ite_eq_right hcond, ite_eq_right hcond]

private lemma auxMoveOverFixRound_eq_auxMoveFixRound [Fintype ι] (inst : CBPPInstance ι κ)
    {bins : List (Finset ι)} (hperm : ∀ B ∈ bins, B.HasNonAdjColorPerm inst.color)
    (excl : ℕ) (col : κ) {t : ℕ} (ht : t ≤ bins.length) :
    auxMoveOverFixRound inst bins (auxMoveOverPrev inst bins) excl col t =
      auxMoveFixRound inst bins (auxMovePrev inst bins) excl col t := by
  classical
  rw [auxMoveOverFixRound_def, auxMoveFixRound_def]
  let hitExcl : Prop := t ≠ 0 ∧ t = excl
  let t1 := if hitExcl then t - 1 else t
  have ht1_len : t1 ≤ bins.length := le_trans (by dsimp only [t1]; split_ifs <;> omega) ht
  have hbind : (bins[t1 - 1]?).bind (fun B ↦ tightColorOver B inst.color) =
      (bins[t1 - 1]?).bind (fun B ↦ B.tightColor inst.color) := by
    by_cases hlt : t1 - 1 < bins.length
    · have hget : bins[t1 - 1]? = some (bins[t1 - 1]'hlt) := List.getElem?_eq_getElem hlt
      simp only [hget, Option.bind_some]
      exact tightColorOver_eq_tightColor_of_hasNonAdjColorPerm (hperm _ (List.getElem_mem hlt))
    · have hnone : bins[t1 - 1]? = none := List.getElem?_eq_none (by omega)
      simp [hnone]
  have hprev : (auxMoveOverPrev inst bins).getD t1 0 = (auxMovePrev inst bins).getD t1 0 := by
    have hp1 : t1 < (auxMoveOverPrev inst bins).length := by simp; omega
    have hp2 : t1 < (auxMovePrev inst bins).length := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hp1, List.getElem?_eq_getElem hp2,
      Option.getD_some, Option.getD_some, auxMoveOverPrev_getElem inst bins ht1_len]
    exact prevOverAt_eq_auxMovePrev inst hperm t1 ht1_len
  dsimp only [t1, hitExcl] at hbind hprev
  dsimp only
  ext
  · simp only [hbind, hprev]
  · rfl
  · simp only [hbind]

/-- When all bins in `bins` are valid CBPP patterns, `auxMoveOverAlg` produces the exact same
target list as `Auxiliary.auxMoveAlg`. -/
theorem auxMoveOverAlg_eq_auxMoveAlg_of_valid [Fintype ι] (inst : CBPPInstance ι κ)
    (items : List ι) {bins : List (Finset ι)} (hvalid : ∀ B ∈ bins, inst.IsPattern B)
    (exclBin : ι → ℕ) :
    (auxMoveOverAlg inst items bins exclBin).targets =
      (auxMoveAlg inst items bins exclBin).targets := by
  have hperm : ∀ B ∈ bins, B.HasNonAdjColorPerm inst.color := fun B hB ↦ (hvalid B hB).2
  apply List.ext_getElem
  · simp
  · intro idx h1 _
    have hidx : idx < items.length := by simpa using h1
    rw [auxMoveAlg_getElem_eq_auxMoveFix inst items bins exclBin hidx,
      auxMoveOverAlg_getElem_eq_auxMoveOverFix inst items bins exclBin hidx,
      auxMoveOverFix_def, auxMoveFix_def]
    dsimp only
    set t₀ := (auxMoveRelaxed inst items bins)[idx]'(by simp [hidx])
    have ht₀ : t₀ ≤ bins.length := auxMoveRelaxed_mem_le_length inst items bins (List.getElem_mem _)
    have hr1 := auxMoveOverFixRound_eq_auxMoveFixRound inst hperm
      (exclBin (items[idx]'hidx)) (inst.color (items[idx]'hidx)) ht₀
    have ht1 : (auxMoveFixRound inst bins (auxMovePrev inst bins)
        (exclBin (items[idx]'hidx)) (inst.color (items[idx]'hidx)) t₀).target ≤ bins.length := by
      have hinv := auxMoveOverFixRound_inv inst bins
        (exclBin (items[idx]'hidx)) (inst.color (items[idx]'hidx)) ht₀
      dsimp only at hinv
      rw [← hr1]
      exact le_trans hinv.1 ht₀
    have hr2 := auxMoveOverFixRound_eq_auxMoveFixRound inst hperm
      (exclBin (items[idx]'hidx)) (inst.color (items[idx]'hidx)) ht1
    rw [hr1, hr2]

/-- Coincidence of move lists `auxMoveOverAlgMoves` and `auxMoveAlgMoves` on valid patterns. -/
theorem auxMoveOverAlgMoves_eq_auxMoveAlgMoves_of_valid [Fintype ι] (inst : CBPPInstance ι κ)
    (items : List ι) {bins : List (Finset ι)} (hvalid : ∀ B ∈ bins, inst.IsPattern B)
    (exclBin : ι → ℕ) :
    auxMoveOverAlgMoves inst items bins exclBin = auxMoveAlgMoves inst items bins exclBin := by
  rw [auxMoveOverAlgMoves_def, auxMoveAlgMoves_def,
    auxMoveOverAlg_eq_auxMoveAlg_of_valid inst items hvalid exclBin]

end GeneralizedAuxiliaryAlgorithm

end Papers.arxiv_2310_04471
