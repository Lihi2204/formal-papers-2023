/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Yulle G. F. Borges,
   Rafael C. S. Schouery, "Fast Neighborhood Search Heuristics for the Colored Bin Packing
   Problem", arXiv:2310.04471 (v1), https://arxiv.org/abs/2310.04471. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04471.InitialHeuristics.BfdLowerBound

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Good Ordering Heuristic for the Colored Bin Packing Problem

Formalization of the Good Ordering (GO) heuristic from Section 5.2 of da Silva, Borges, and
Schouery, *Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem*
(`arXiv:2310.04471v1`):

1. **Incremental item selection (`goodOrderingNext`, `goodOrderingAux`, `goodOrdering`)**:
   repeatedly selects the heaviest item avoiding the previous item's color unless a dominant
   color `g` satisfies `|S_o| + 1 < |S_g|`, producing a permutation of `Finset.univ.toList`
   (`goodOrdering_perm`).
2. **GO packing (`goodOrderingPacking`)**: runs Best Fit along `goodOrdering inst`.
3. **Optimal 1-bin packing on the BFD lower-bound instance (`bfdBadInstance_go_eq_one`)**:
   shows that `goodOrdering (bfdBadInstance m hm)` alternates colors `0` and `1`, so Best Fit
   packs all `2 * m` items into a single bin (`GO = 1`).

## Main declarations

- `Papers.arxiv_2310_04471.goodOrderingNext`,
  `Papers.arxiv_2310_04471.goodOrderingAux`,
  `Papers.arxiv_2310_04471.goodOrderingAux_perm`,
  `Papers.arxiv_2310_04471.goodOrdering`,
  `Papers.arxiv_2310_04471.goodOrdering_perm`.
- `Papers.arxiv_2310_04471.goodOrderingPacking`,
  `Papers.arxiv_2310_04471.bfdBadInstance_go_eq_one`.

## Source correspondence

- `sn-article.tex:195-199` (Section 5.2): `goodOrderingNext`, `goodOrderingAux`,
  `goodOrdering`, `goodOrderingPacking`, `bfdBadInstance_go_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section GoodOrdering

/-- Next item chosen by Good Ordering (`Section 5.2`) from remaining set `S` given the color
`prev` of the previously appended item. -/
@[expose] noncomputable def goodOrderingNext {ι κ : Type*} [Fintype ι]
    (inst : CBPPInstance ι κ) (S : Finset ι) (prev : Option κ) : Option ι := by
  classical
  exact match mostFreqColor S inst.color with
  | none => none
  | some g =>
    let Sg := S.filter fun i ↦ inst.color i = g
    let So := S.filter fun i ↦ inst.color i ≠ g
    if So.card + 1 < Sg.card then
      listArgmaxBy? inst.weight Sg.toList
    else
      let cand := S.filter fun i ↦ some (inst.color i) ≠ prev
      match listArgmaxBy? inst.weight cand.toList with
      | some x => some x
      | none => listArgmaxBy? inst.weight S.toList

/-- Definitional formula for `goodOrderingNext`. -/
theorem goodOrderingNext_def {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    (S : Finset ι) (prev : Option κ) :
    goodOrderingNext inst S prev = (by
      classical
      exact match mostFreqColor S inst.color with
      | none => none
      | some g =>
        let Sg := S.filter fun i ↦ inst.color i = g
        let So := S.filter fun i ↦ inst.color i ≠ g
        if So.card + 1 < Sg.card then
          listArgmaxBy? inst.weight Sg.toList
        else
          let cand := S.filter fun i ↦ some (inst.color i) ≠ prev
          match listArgmaxBy? inst.weight cand.toList with
          | some x => some x
          | none => listArgmaxBy? inst.weight S.toList) :=
  rfl

/-- Any item returned by `goodOrderingNext inst S prev` belongs to `S`. -/
theorem goodOrderingNext_mem {ι κ : Type*} [Fintype ι] {inst : CBPPInstance ι κ}
    {S : Finset ι} {prev : Option κ} {x : ι} (h : goodOrderingNext inst S prev = some x) :
    x ∈ S := by
  classical
  rw [goodOrderingNext_def] at h
  cases hmf : mostFreqColor S inst.color with
  | none => rw [hmf] at h; cases h
  | some g =>
    rw [hmf] at h; dsimp only at h
    split_ifs at h
    · exact (Finset.mem_filter.mp (Finset.mem_toList.mp (listArgmaxBy_mem _ h))).1
    · cases hcand : listArgmaxBy? inst.weight
        ((S.filter fun i ↦ some (inst.color i) ≠ prev).toList) with
      | some y =>
        rw [hcand] at h; cases Option.some.inj h
        exact (Finset.mem_filter.mp (Finset.mem_toList.mp (listArgmaxBy_mem _ hcand))).1
      | none =>
        rw [hcand] at h
        exact Finset.mem_toList.mp (listArgmaxBy_mem _ h)

/-- Whenever `S` is nonempty, `goodOrderingNext inst S prev` returns `some x` with `x ∈ S`. -/
theorem goodOrderingNext_eq_some_of_nonempty {ι κ : Type*} [Fintype ι] {inst : CBPPInstance ι κ}
    {S : Finset ι} (prev : Option κ) (hne : S.Nonempty) :
    ∃ x ∈ S, goodOrderingNext inst S prev = some x := by
  classical
  obtain ⟨g, hg⟩ := mostFreqColor_eq_some_of_nonempty (c := inst.color) hne
  have hg_spec := (mostFreqColor_spec hg).1
  rw [goodOrderingNext_def, hg]; dsimp only
  split_ifs with hlt
  · have hSg_ne : (S.filter fun i ↦ inst.color i = g).toList ≠ [] := fun hnil ↦ by
      obtain ⟨y, hyS, hyc⟩ := hg_spec
      have hm : y ∈ (S.filter fun i ↦ inst.color i = g).toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hyS, hyc⟩)
      simp [hnil] at hm
    cases hm : listArgmaxBy? inst.weight (S.filter fun i ↦ inst.color i = g).toList with
    | none => exact False.elim (hSg_ne ((listArgmaxBy_eq_none_iff _ _).mp hm))
    | some x =>
      exact ⟨x, (Finset.mem_filter.mp (Finset.mem_toList.mp (listArgmaxBy_mem _ hm))).1, rfl⟩
  · cases hc : listArgmaxBy? inst.weight
        (S.filter fun i ↦ some (inst.color i) ≠ prev).toList with
    | some x =>
      exact ⟨x, (Finset.mem_filter.mp (Finset.mem_toList.mp (listArgmaxBy_mem _ hc))).1, rfl⟩
    | none =>
      have hS_ne : S.toList ≠ [] := fun hnil ↦ by
        obtain ⟨y, hyS⟩ := hne
        have hm : y ∈ S.toList := Finset.mem_toList.mpr hyS
        simp [hnil] at hm
      cases hm : listArgmaxBy? inst.weight S.toList with
      | none => exact False.elim (hS_ne ((listArgmaxBy_eq_none_iff _ _).mp hm))
      | some x => exact ⟨x, Finset.mem_toList.mp (listArgmaxBy_mem _ hm), rfl⟩

/-- Recursive construction of the Good Ordering sequence `R` starting from remaining items `S`
and last color `prev`. -/
@[expose] noncomputable def goodOrderingAux {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    [DecidableEq ι] (S : Finset ι) (prev : Option κ) : List ι :=
  if _hne : S.Nonempty then
    match h : goodOrderingNext inst S prev with
    | none => []
    | some x =>
      have _hx : x ∈ S := goodOrderingNext_mem h
      x :: goodOrderingAux inst (S.erase x) (some (inst.color x))
  else []
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem _hx

private lemma goodOrderingAux_empty {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    [DecidableEq ι] {S : Finset ι} (prev : Option κ) (hne : ¬ S.Nonempty) :
    goodOrderingAux inst S prev = [] := by
  rw [goodOrderingAux]
  split_ifs
  rfl

private lemma goodOrderingAux_eq_cons {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    [DecidableEq ι] {S : Finset ι} {prev : Option κ} {x : ι}
    (hne : S.Nonempty) (hx : goodOrderingNext inst S prev = some x) :
    goodOrderingAux inst S prev =
      x :: goodOrderingAux inst (S.erase x) (some (inst.color x)) := by
  rw [goodOrderingAux]
  split_ifs
  split
  · rename_i h; rw [hx] at h; cases h
  · rename_i y h; rw [hx] at h; cases Option.some.inj h; rfl

/-- Permutation invariant for `goodOrderingAux`: outputs a permutation of `S.toList`. -/
theorem goodOrderingAux_perm {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ) [DecidableEq ι]
    (S : Finset ι) (prev : Option κ) :
    (goodOrderingAux inst S prev).Perm S.toList := by
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx, hx_eq⟩ := goodOrderingNext_eq_some_of_nonempty (inst := inst) prev hne
    rw [goodOrderingAux_eq_cons inst hne hx_eq]
    have ih := goodOrderingAux_perm inst (S.erase x) (some (inst.color x))
    have hperm_x : (x :: (S.erase x).toList).Perm S.toList := by
      refine List.perm_of_nodup_nodup_toFinset_eq ?_ (Finset.nodup_toList S) ?_
      · rw [List.nodup_cons]
        exact ⟨fun hmem ↦ (Finset.mem_erase.mp (Finset.mem_toList.mp hmem)).1 rfl,
          Finset.nodup_toList _⟩
      · ext y
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, Finset.mem_toList,
          Finset.mem_erase]
        exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ hx) fun h' ↦ h'.2, fun hy ↦ by
          by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ⟨hyx, hy⟩⟩
    exact (ih.cons x).trans hperm_x
  · rw [goodOrderingAux_empty inst prev hne, Finset.not_nonempty_iff_eq_empty.mp hne,
      Finset.toList_empty]
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem hx

/-- Good Ordering (`Section 5.2`): permutation of all items constructed incrementally by
`goodOrderingAux` starting from `Finset.univ` and `none`. -/
@[expose] noncomputable def goodOrdering {ι κ : Type*} [Fintype ι]
    (inst : CBPPInstance ι κ) : List ι := by
  classical
  exact goodOrderingAux inst Finset.univ none

/-- Definitional formula for `goodOrdering`. -/
theorem goodOrdering_def {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ) :
    goodOrdering inst = (by classical exact goodOrderingAux inst Finset.univ none) :=
  rfl

/-- Evaluating `goodOrdering` with an explicit `[DecidableEq ι]` instance. -/
theorem goodOrdering_eq {ι κ : Type*} [Fintype ι] [d : DecidableEq ι]
    (inst : CBPPInstance ι κ) :
    goodOrdering inst = goodOrderingAux inst Finset.univ none := by
  rw [goodOrdering_def]
  have hsub : (fun a b ↦ Classical.propDecidable (a = b)) = d := Subsingleton.elim _ _
  exact congrArg (fun d' ↦ @goodOrderingAux ι κ _ inst d' Finset.univ none) hsub

/-- `goodOrdering inst` is a permutation of `Finset.univ.toList`. -/
theorem goodOrdering_perm {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ) :
    (goodOrdering inst).Perm (Finset.univ : Finset ι).toList := by
  classical
  rw [goodOrdering_def]
  exact goodOrderingAux_perm inst Finset.univ none

/-- Good Ordering (GO) heuristic (`Section 5.2`): run Best Fit along `goodOrdering inst`. -/
@[expose] noncomputable def goodOrderingPacking {ι κ : Type*} [Fintype ι]
    (inst : CBPPInstance ι κ) : CBPPPacking inst :=
  bestFitPackingFromOrder inst (goodOrdering inst) (goodOrdering_perm inst)

/-- Definitional formula for `goodOrderingPacking`. -/
theorem goodOrderingPacking_def {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ) :
    goodOrderingPacking inst =
      bestFitPackingFromOrder inst (goodOrdering inst) (goodOrdering_perm inst) :=
  rfl

private lemma bfdBadInstance_goodOrdering_chain (m : ℕ) (hm : 1 ≤ m)
    (S : Finset (Fin (2 * m))) (prev : Option ℕ)
    (hinv : ((S.filter fun x : Fin (2 * m) ↦ x.1 < m).card =
        (S.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card ∧
        (prev = none ∨ prev = some 1)) ∨
      ((S.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card =
        (S.filter fun x : Fin (2 * m) ↦ x.1 < m).card + 1 ∧
        prev = some 0)) :
    ((goodOrderingAux (bfdBadInstance m hm) S prev).map
        (bfdBadInstance m hm).color).IsChain (· ≠ ·) ∧
      (∀ x ∈ (goodOrderingAux (bfdBadInstance m hm) S prev).head?,
        some ((bfdBadInstance m hm).color x) ≠ prev) := by
  classical
  let inst := bfdBadInstance m hm
  have hS_split : S.card = (S.filter fun x : Fin (2 * m) ↦ x.1 < m).card +
      (S.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card := by
    simpa only [not_lt] using (Finset.card_filter_add_card_filter_not
      (s := S) (p := fun x : Fin (2 * m) ↦ x.1 < m)).symm
  by_cases hne : S.Nonempty
  · obtain ⟨g, hg⟩ := mostFreqColor_eq_some_of_nonempty (c := inst.color) hne
    obtain ⟨⟨yg, _, hyg_col⟩, _⟩ := mostFreqColor_spec hg
    have hg01 : g = 0 ∨ g = 1 := by
      rw [bfdBadInstance_color] at hyg_col
      split_ifs at hyg_col <;> simp [hyg_col.symm]
    have hf0 : S.filter (fun x : Fin (2 * m) ↦ inst.color x = 0) =
        S.filter (fun x : Fin (2 * m) ↦ x.1 < m) := by
      ext x; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [bfdBadInstance_color, inst]
      by_cases h : x.1 < m <;> simp [h]
    have hf1 : S.filter (fun x : Fin (2 * m) ↦ inst.color x = 1) =
        S.filter (fun x : Fin (2 * m) ↦ m ≤ x.1) := by
      ext x; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [bfdBadInstance_color, inst]
      by_cases h : x.1 < m <;> simp [h]; omega
    have hSo_eq : ∀ k : ℕ, (k = 0 ∨ k = 1) →
        (S.filter fun x : Fin (2 * m) ↦ inst.color x ≠ k).card =
          if k = 0 then (S.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card
          else (S.filter fun x : Fin (2 * m) ↦ x.1 < m).card := by
      intro k hk
      rcases hk with rfl | rfl
      · have : S.filter (fun x : Fin (2 * m) ↦ inst.color x ≠ 0) =
            S.filter (fun x : Fin (2 * m) ↦ m ≤ x.1) := by
          ext x; rw [Finset.mem_filter, Finset.mem_filter]
          simp only [bfdBadInstance_color, inst]
          by_cases h : x.1 < m <;> simp [h]; omega
        simp [this]
      · have : S.filter (fun x : Fin (2 * m) ↦ inst.color x ≠ 1) =
            S.filter (fun x : Fin (2 * m) ↦ x.1 < m) := by
          ext x; rw [Finset.mem_filter, Finset.mem_filter]
          simp only [bfdBadInstance_color, inst]
          by_cases h : x.1 < m <;> simp [h]
        simp [this]
    have hnot_gt : ¬ (S.filter fun x : Fin (2 * m) ↦ inst.color x ≠ g).card + 1 <
        (S.filter fun x : Fin (2 * m) ↦ inst.color x = g).card := by
      rcases hinv with ⟨hc_eq, _⟩ | ⟨hc_eq, _⟩
      · rcases hg01 with rfl | rfl
        · rw [hf0, hSo_eq 0 (Or.inl rfl)]; simp [hc_eq]
        · rw [hf1, hSo_eq 1 (Or.inr rfl)]; simp [hc_eq]
      · rcases hg01 with rfl | rfl
        · rw [hf0, hSo_eq 0 (Or.inl rfl)]; simp; omega
        · rw [hf1, hSo_eq 1 (Or.inr rfl)]; simp; omega
    obtain ⟨x, hx_mem, hx_eq⟩ := goodOrderingNext_eq_some_of_nonempty (inst := inst) prev hne
    have hnext_prop : ∃ _ : x ∈ S, some (inst.color x) ≠ prev ∧
        (S.erase x).card < S.card ∧
        let c0' := ((S.erase x).filter fun y : Fin (2 * m) ↦ y.1 < m).card
        let c1' := ((S.erase x).filter fun y : Fin (2 * m) ↦ m ≤ y.1).card
        ((c0' = c1' ∧ (some (inst.color x) = none ∨ some (inst.color x) = some 1)) ∨
          (c1' = c0' + 1 ∧ some (inst.color x) = some 0)) := by
      have hx_eq0 := hx_eq
      rw [goodOrderingNext_def, hg] at hx_eq0; dsimp only at hx_eq0
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot_gt (by convert h))] at hx_eq0
      let cand := S.filter fun i ↦ some (inst.color i) ≠ prev
      have hcand_eq : ∀ (d : DecidablePred (fun i : Fin (2 * m) ↦ some (inst.color i) ≠ prev)),
          @Finset.filter (Fin (2 * m)) (fun i ↦ some (inst.color i) ≠ prev) d S = cand := by
        intro d; ext y; simp [cand]
      simp only [hcand_eq] at hx_eq0
      rcases hinv with ⟨hc_eq, hprev⟩ | ⟨hc_eq, hprev⟩
      · have hc0_pos : 0 < (S.filter fun y : Fin (2 * m) ↦ y.1 < m).card := by
          have := hne.card_pos; omega
        obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hc0_pos
        have hy₀_mem := (Finset.mem_filter.mp hy₀).1
        have hy₀_lt := (Finset.mem_filter.mp hy₀).2
        have hy₀_cand : y₀ ∈ cand := by
          refine Finset.mem_filter.mpr ⟨hy₀_mem, ?_⟩
          rw [bfdBadInstance_color, ite_eq_left_iff.mpr fun h ↦ False.elim (h hy₀_lt)]
          rcases hprev with rfl | rfl <;> simp
        have hcand_ne : cand.toList ≠ [] := fun hnil ↦ by
          have hm0 : y₀ ∈ cand.toList := Finset.mem_toList.mpr hy₀_cand
          simp [hnil] at hm0
        cases hcm : listArgmaxBy? inst.weight cand.toList with
        | none => exact False.elim (hcand_ne ((listArgmaxBy_eq_none_iff _ _).mp hcm))
        | some z =>
          rw [hcm] at hx_eq0; dsimp only at hx_eq0; cases Option.some.inj hx_eq0
          have hz_cand := Finset.mem_toList.mp (listArgmaxBy_mem _ hcm)
          have hwt_le := listArgmaxBy_le _ hcm y₀ (Finset.mem_toList.mpr hy₀_cand)
          have hy₀_wt : inst.weight y₀ = 2 := by simp [inst, hy₀_lt]
          have hx_lt : x.1 < m := by
            by_contra hge
            have hx_wt : inst.weight x = 1 := by simp [inst, hge]
            linarith
          have hx_col : inst.color x = 0 := by simp [inst, hx_lt]
          refine ⟨hx_mem, (Finset.mem_filter.mp hz_cand).2, Finset.card_erase_lt_of_mem hx_mem,
            Or.inr ⟨?_, by simp [hx_col]⟩⟩
          have hf0_er : (S.erase x).filter (fun y : Fin (2 * m) ↦ y.1 < m) =
              (S.filter fun y : Fin (2 * m) ↦ y.1 < m).erase x := Finset.filter_erase _ _ _
          have hf1_er : (S.erase x).filter (fun y : Fin (2 * m) ↦ m ≤ y.1) =
              S.filter (fun y : Fin (2 * m) ↦ m ≤ y.1) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hy⟩, h⟩ ↦ ⟨hy, h⟩, fun ⟨hy, h⟩ ↦ ⟨⟨fun h' ↦ by omega, hy⟩, h⟩⟩
          rw [hf0_er, hf1_er, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx_mem, hx_lt⟩)]
          omega
      · have hc1_pos : 0 < (S.filter fun y : Fin (2 * m) ↦ m ≤ y.1).card := by omega
        obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hc1_pos
        have hy₀_mem := (Finset.mem_filter.mp hy₀).1
        have hy₀_ge := (Finset.mem_filter.mp hy₀).2
        have hy₀_cand : y₀ ∈ cand := by
          refine Finset.mem_filter.mpr ⟨hy₀_mem, ?_⟩
          rw [bfdBadInstance_color,
            ite_eq_right_iff.mpr fun h ↦ False.elim (Nat.not_le_of_lt h hy₀_ge), hprev]
          simp
        have hcand_ne : cand.toList ≠ [] := fun hnil ↦ by
          have hm0 : y₀ ∈ cand.toList := Finset.mem_toList.mpr hy₀_cand
          simp [hnil] at hm0
        cases hcm : listArgmaxBy? inst.weight cand.toList with
        | none => exact False.elim (hcand_ne ((listArgmaxBy_eq_none_iff _ _).mp hcm))
        | some z =>
          rw [hcm] at hx_eq0; dsimp only at hx_eq0; cases Option.some.inj hx_eq0
          have hne_prev : some (inst.color x) ≠ prev :=
            (Finset.mem_filter.mp (Finset.mem_toList.mp (listArgmaxBy_mem _ hcm))).2
          have hx_ge : m ≤ x.1 := by
            by_contra hlt; simp only [not_le] at hlt
            exact hne_prev (by simp [inst, hlt, hprev])
          have hx_col : inst.color x = 1 := by simp [inst, show ¬ x.1 < m by omega]
          refine ⟨hx_mem, hne_prev, Finset.card_erase_lt_of_mem hx_mem,
            Or.inl ⟨?_, Or.inr (by simp [hx_col])⟩⟩
          have hf0_er : (S.erase x).filter (fun y : Fin (2 * m) ↦ y.1 < m) =
              S.filter (fun y : Fin (2 * m) ↦ y.1 < m) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hy⟩, h⟩ ↦ ⟨hy, h⟩, fun ⟨hy, h⟩ ↦ ⟨⟨fun h' ↦ by omega, hy⟩, h⟩⟩
          have hf1_er : (S.erase x).filter (fun y : Fin (2 * m) ↦ m ≤ y.1) =
              (S.filter fun y : Fin (2 * m) ↦ m ≤ y.1).erase x := Finset.filter_erase _ _ _
          rw [hf0_er, hf1_er, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx_mem, hx_ge⟩)]
          omega
    obtain ⟨_, hne_prev, hlt_er, hinv'⟩ := hnext_prop
    have ih := bfdBadInstance_goodOrdering_chain m hm (S.erase x) (some (inst.color x)) hinv'
    rw [goodOrderingAux_eq_cons inst hne hx_eq]
    refine ⟨?_, fun y hy ↦ by
      simp only [List.head?_cons, Option.mem_some] at hy; subst hy; exact hne_prev⟩
    cases htl : goodOrderingAux inst (S.erase x) (some (inst.color x)) with
    | nil => simp
    | cons b bt =>
      have hch : ((b :: bt).map inst.color).IsChain (· ≠ ·) := htl ▸ ih.1
      have hcol_ne : inst.color x ≠ inst.color b := fun h ↦
        ((htl ▸ ih.2) b (by simp)) (congrArg some h.symm)
      simpa only [List.map_cons] using List.IsChain.cons_cons hcol_ne hch
  · rw [goodOrderingAux_empty inst prev hne]
    simp
termination_by S.card
decreasing_by
  exact hlt_er

private lemma isPattern_insert_tightColor_cases {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {B : Finset ι} {b : ι}
    (hB : inst.IsPattern B) (hb : b ∉ B) :
    (insert b B).tightColor inst.color = none ∨
      (insert b B).tightColor inst.color = some (inst.color b) := by
  classical
  cases ht : (insert b B).tightColor inst.color with
  | none => exact Or.inl rfl
  | some h =>
    refine Or.inr (congrArg some ?_)
    by_contra hne
    rw [Finset.tightColor_eq_some_iff, Finset.card_insert_of_notMem hb] at ht
    have hfilt : (insert b B).filter (fun x ↦ inst.color x = h) =
        B.filter (fun x ↦ inst.color x = h) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hcx⟩ ↦ ⟨hx.elim (fun hxb ↦ False.elim (hne (hcx.symm.trans
        (congrArg inst.color hxb)))) id, hcx⟩, fun ⟨hx, hcx⟩ ↦ ⟨Or.inr hx, hcx⟩⟩
    rw [hfilt] at ht
    have hB_le := (Finset.hasNonAdjColorPerm_iff B inst.color).mp hB.2 h
    omega

private lemma bestFit_chain_one_bin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (hsum_all : ∑ i : ι, inst.weight i ≤ inst.capacity) :
    ∀ (t : List ι) (prev : ι) (B : Finset ι),
      t.Nodup → (∀ y ∈ t, y ∉ B) →
      ((prev :: t).map inst.color).IsChain (· ≠ ·) →
      inst.IsPattern B →
      (B.tightColor inst.color = none ∨ B.tightColor inst.color = some (inst.color prev)) →
      (t.foldl (bestFitStep inst) [B]).length = 1
  | [], _, _, _, _, _, _, _ => by simp
  | b :: t', prev, B, hnod, hfresh, hchain, hB_pat, hB_tight => by
    rw [List.nodup_cons] at hnod
    have hb_nmem : b ∉ B := hfresh b List.mem_cons_self
    have hcol_ne : inst.color prev ≠ inst.color b :=
      (List.isChain_cons_cons.mp (by simpa using hchain)).1
    have hchain' : ((b :: t').map inst.color).IsChain (· ≠ ·) :=
      (List.isChain_cons_cons.mp (by simpa using hchain)).2
    have htight_ne : B.tightColor inst.color ≠ some (inst.color b) := by
      rcases hB_tight with hnone | hsome
      · rw [hnone]; simp
      · rw [hsome]; exact fun h ↦ hcol_ne (Option.some.inj h)
    have hw_le : inst.weight b ≤ inst.resCap B := by
      rw [CBPPInstance.resCap_apply]
      have hsum_ins := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert b B))
        fun i _ _ ↦ (inst.hweight_pos i).le
      rw [Finset.sum_insert hb_nmem] at hsum_ins; linarith
    have hfit : bestFitBin inst [B] b = some B := by
      classical
      rw [bestFitBin_def]
      have hfilt : ([B].filter fun C ↦ decide (b ∉ C ∧ inst.weight b ≤ inst.resCap C ∧
          C.tightColor inst.color ≠ some (inst.color b))) = [B] := by
        simp only [List.filter_cons, List.filter_nil]
        split_ifs with h
        · rfl
        · exact False.elim (h (decide_eq_true ⟨hb_nmem, hw_le, htight_ne⟩))
      rw [hfilt, listArgminBy_singleton]
    have hstep : bestFitStep inst [B] b = [insert b B] := by
      rw [bestFitStep_def, hfit]
      exact replaceBin_singleton B (insert b B)
    have hins_pat : inst.IsPattern (insert b B) :=
      (isPattern_insert_iff hB_pat hb_nmem).mpr ⟨hw_le, htight_ne⟩
    have hins_tight := isPattern_insert_tightColor_cases hB_pat hb_nmem
    have hfresh' : ∀ y ∈ t', y ∉ insert b B := fun y hy hyins ↦
      (Finset.mem_insert.mp hyins).elim (fun hyb ↦ hnod.1 (hyb ▸ hy))
        (hfresh y (List.mem_cons_of_mem b hy))
    rw [List.foldl_cons, hstep]
    exact bestFit_chain_one_bin inst hsum_all t' b (insert b B) hnod.2 hfresh' hchain'
      hins_pat hins_tight

/-- Good Ordering (`Section 5.2`) finds an optimal 1-bin packing on `bfdBadInstance m hm`. -/
theorem bfdBadInstance_go_eq_one (m : ℕ) (hm : 1 ≤ m) :
    (goodOrderingPacking (bfdBadInstance m hm)).bins.length = 1 := by
  classical
  rw [goodOrderingPacking_def, bestFitPackingFromOrder_bins_eq]
  let inst := bfdBadInstance m hm
  have hperm := goodOrdering_perm inst
  have hnod : (goodOrdering inst).Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hne : goodOrdering inst ≠ [] := fun hnil ↦ by
    have hlen := hperm.length_eq
    rw [hnil, List.length_nil, Finset.length_toList, Finset.card_fin] at hlen; omega
  obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hne
  have hchain : ((goodOrdering inst).map inst.color).IsChain (· ≠ ·) := by
    rw [goodOrdering_eq]
    exact (bfdBadInstance_goodOrdering_chain m hm Finset.univ none (Or.inl ⟨by
      rw [bfdBadInstance_card_lt, bfdBadInstance_card_ge], Or.inl rfl⟩)).1
  have hstep0 : bestFitStep inst [] a = [{a}] := by
    rw [bestFitStep_def, bestFitBin_eq_none_iff.mpr (by simp)]; rfl
  rw [hat, List.foldl_cons, hstep0]
  rw [hat, List.nodup_cons] at hnod
  exact bestFit_chain_one_bin inst (bfdBadInstance_sum_weights m hm).le t a {a}
    hnod.2 (fun y hy hy_mem ↦ hnod.1 ((Finset.mem_singleton.mp hy_mem) ▸ hy))
    (hat ▸ hchain) (CBPPInstance.isPattern_singleton inst a)
    (Or.inr (Finset.tightColor_singleton a inst.color))

end GoodOrdering

end Papers.arxiv_2310_04471
