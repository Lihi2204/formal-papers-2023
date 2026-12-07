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

public import Papers.arxiv_2310_04471.InitialHeuristics.BestFit
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Hard BFD Heuristic for the Colored Bin Packing Problem

Formalization of Section 5.4 (Algorithm 2, `alg:HardBFD`) of da Silva, Borges, and Schouery,
*Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem* (`arXiv:2310.04471v2`):

1. **Temporary-Bin Color Theorem (`hardBfd_temporaryBin_color`)**: inserting an item `i ∉ B` into
   a pattern `B` whose tight color is `c_i` clears the tight color (`tightColor = none`), so
   any other item `j` with `c_j ≠ c_i` fitting in `resCap B - w_i` yields a valid CBPP pattern
   `insert j (insert i B)`.
2. **Algorithm 2 (`hardBfdPair`, `hardBfdStep`, `hardBfdBins`, `hardBfdPacking`)**: attempts Best
   Fit first, otherwise selects the best compatible pair `(j, B')` minimizing residual slack with
   heaviest-`w_j` tie-break, or opens `{i}`, returning a feasible `CBPPPacking`.
3. **Quadratic complexity (`hardBfdOuterSteps`, `hardBfdIterWork`, `hardBfdWork`)**: proves
   that `hardBfdBins` executes at most `Fintype.card ι` outer iterations, each performing
   `≤ 5 * Fintype.card ι` (`O(n)`) operations (`hardBfdIterWork_le_linear`), for at most
   `4 * (Fintype.card ι) ^ 2` total work (`hardBfdWork_univ_le`, `sn-article.tex:212`).

## Main declarations

- `Papers.arxiv_2310_04471.hardBfd_temporaryBin_color`,
  `Papers.arxiv_2310_04471.hardBfdPair`, `Papers.arxiv_2310_04471.hardBfdPair_def`,
  `Papers.arxiv_2310_04471.hardBfdStep`, `Papers.arxiv_2310_04471.hardBfdStep_def`,
  `Papers.arxiv_2310_04471.hardBfdBins`, `Papers.arxiv_2310_04471.hardBfdPacking`,
  `Papers.arxiv_2310_04471.hardBfdPacking_bins_length_le`.
- `Papers.arxiv_2310_04471.hardBfdIterWork`, `Papers.arxiv_2310_04471.hardBfdIterWork_def`,
  `Papers.arxiv_2310_04471.hardBfdIterWork_le_linear`,
  `Papers.arxiv_2310_04471.hardBfdOuterSteps`,
  `Papers.arxiv_2310_04471.hardBfdOuterSteps_le_card`,
  `Papers.arxiv_2310_04471.hardBfdOuterSteps_univ_le`,
  `Papers.arxiv_2310_04471.hardBfdWork`,
  `Papers.arxiv_2310_04471.hardBfdWork_le_of_packInv`,
  `Papers.arxiv_2310_04471.hardBfdWork_univ_le`.

## Source correspondence

- `sn-article.tex:209-248` (Section 5.4, `alg:HardBFD`): `hardBfd_temporaryBin_color`,
  `hardBfdPair`, `hardBfdStep`, `hardBfdBins`, `hardBfdPacking`, and the `O(n^2)` complexity
  bounds (`sn-article.tex:212`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section Section5_4_HardBFD

variable {ι κ : Type*} [Fintype ι]

/-- **Hard-BFD Temporary-Bin Color Theorem (`Section 5.4`, Algorithm 2)**:
if `B` is a valid pattern with `B.tightColor inst.color = some (inst.color i)` and `i ∉ B`, then
the temporary bin `B' := insert i B` satisfies `B'.tightColor inst.color = none`, and every
item `j ∉ B'` with `inst.color j ≠ inst.color i` and `inst.weight j ≤ inst.resCap B -
inst.weight i` yields a valid CBPP pattern `insert j B'`. -/
theorem hardBfd_temporaryBin_color [DecidableEq ι] {inst : CBPPInstance ι κ}
    {B : Finset ι} {i : ι} (_hB : inst.IsPattern B) (hi : i ∉ B)
    (htight : B.tightColor inst.color = some (inst.color i)) :
    let B' := insert i B
    B'.tightColor inst.color = none ∧
      ∀ j : ι, j ∉ B' → inst.color j ≠ inst.color i →
        inst.weight j ≤ inst.resCap B - inst.weight i → inst.IsPattern (insert j B') := by
  classical
  dsimp only
  rw [Finset.tightColor_eq_some_iff] at htight
  have hB'_card : (insert i B).card = B.card + 1 := Finset.card_insert_of_notMem hi
  have hsum_ne : ∀ {g : κ}, g ≠ inst.color i →
      (B.filter fun x ↦ inst.color x = g).card +
        (B.filter fun x ↦ inst.color x = inst.color i).card ≤ B.card := by
    intro g hgi
    have hdisj : Disjoint (B.filter fun x ↦ inst.color x = g)
        (B.filter fun x ↦ inst.color x = inst.color i) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact hgi ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  constructor
  · rw [Finset.tightColor_eq_none_iff]
    intro g; rw [hB'_card]
    by_cases hgi : g = inst.color i
    · subst hgi
      have hfilt : (insert i B).filter (fun x ↦ inst.color x = inst.color i) =
          insert i (B.filter fun x ↦ inst.color x = inst.color i) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]; tauto
      have hni : i ∉ B.filter (fun x ↦ inst.color x = inst.color i) := fun hm ↦
        hi (Finset.mem_filter.mp hm).1
      rw [hfilt, Finset.card_insert_of_notMem hni]; omega
    · have hfilt : (insert i B).filter (fun x ↦ inst.color x = g) =
          B.filter (fun x ↦ inst.color x = g) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hx, hcx⟩ ↦ ⟨hx.elim (fun h ↦ False.elim (hgi (hcx.symm.trans
          (congrArg inst.color h)))) id, hcx⟩, fun ⟨hx, hcx⟩ ↦ ⟨Or.inr hx, hcx⟩⟩
      have := hsum_ne hgi; rw [hfilt]; omega
  · intro j hj hcj hw
    rw [CBPPInstance.isPattern_iff, Finset.hasNonAdjColorPerm_iff]
    refine ⟨?_, fun g ↦ ?_⟩
    · rw [Finset.sum_insert hj, Finset.sum_insert hi]
      rw [CBPPInstance.resCap_apply] at hw; linarith
    · rw [Finset.card_insert_of_notMem hj, hB'_card]
      by_cases hgi : g = inst.color i
      · subst hgi
        have hfilt : (insert j (insert i B)).filter (fun x ↦ inst.color x = inst.color i) =
            insert i (B.filter fun x ↦ inst.color x = inst.color i) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hcx⟩ ↦ hx.elim (fun h ↦ False.elim (hcj (h ▸ hcx)))
            (fun hx' ↦ hx'.elim Or.inl fun hB' ↦ Or.inr ⟨hB', hcx⟩),
            fun hx ↦ hx.elim (fun h ↦ ⟨Or.inr (Or.inl h), h ▸ rfl⟩)
              fun h ↦ ⟨Or.inr (Or.inr h.1), h.2⟩⟩
        have hni : i ∉ B.filter (fun x ↦ inst.color x = inst.color i) := fun hm ↦
          hi (Finset.mem_filter.mp hm).1
        rw [hfilt, Finset.card_insert_of_notMem hni]; omega
      · have hfilt_sub : (insert j (insert i B)).filter (fun x ↦ inst.color x = g) ⊆
            insert j (B.filter fun x ↦ inst.color x = g) := fun x hx ↦ by
          rcases Finset.mem_filter.mp hx with ⟨hx', hcx⟩
          rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp hx'' with rfl | hxB
            · exact False.elim (hgi hcx.symm)
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxB, hcx⟩)
        have hcard_le : ((insert j (insert i B)).filter fun x ↦ inst.color x = g).card ≤
            (B.filter fun x ↦ inst.color x = g).card + 1 :=
          le_trans (Finset.card_le_card hfilt_sub) (Finset.card_insert_le _ _)
        have := hsum_ne hgi; omega

/-- Select the temporary-bin pair `(j, B')` for Hard BFD (`alg:HardBFD`) when `i` cannot fit by
Best Fit: `j ∈ rem.erase i` with `c j ≠ c i`, `B' ∈ bins` with `B'.tightColor c = some (c i)`,
and `w j ≤ res B' - w i`, minimizing `res B' - w i - w j` with ties broken by heaviest `w j`. -/
@[expose] noncomputable def hardBfdPair (inst : CBPPInstance ι κ) [DecidableEq ι]
    (bins : List (Finset ι)) (rem : Finset ι) (i : ι) : Option (ι × Finset ι) := by
  classical
  exact let cand := bins.flatMap fun B ↦
    (rem.erase i).toList.filterMap fun j ↦
      if i ∉ B ∧ j ∉ B ∧ B.tightColor inst.color = some (inst.color i) ∧
          inst.color j ≠ inst.color i ∧ inst.weight j ≤ inst.resCap B - inst.weight i
      then some (j, B) else none
  listArgminBy? (fun p : ι × Finset ι ↦
    toLex (inst.resCap p.2 - inst.weight i - inst.weight p.1, -inst.weight p.1)) cand

/-- Definitional formula for `hardBfdPair`. -/
theorem hardBfdPair_def (inst : CBPPInstance ι κ) [DecidableEq ι]
    (bins : List (Finset ι)) (rem : Finset ι) (i : ι) :
    hardBfdPair inst bins rem i = (by
      classical
      exact let cand := bins.flatMap fun B ↦
        (rem.erase i).toList.filterMap fun j ↦
          if i ∉ B ∧ j ∉ B ∧ B.tightColor inst.color = some (inst.color i) ∧
              inst.color j ≠ inst.color i ∧ inst.weight j ≤ inst.resCap B - inst.weight i
          then some (j, B) else none
      listArgminBy? (fun p : ι × Finset ι ↦
        toLex (inst.resCap p.2 - inst.weight i - inst.weight p.1, -inst.weight p.1)) cand) :=
  rfl

private lemma hardBfdPair_spec {inst : CBPPInstance ι κ} [DecidableEq ι]
    {bins : List (Finset ι)} {rem : Finset ι} {i j : ι} {B₀ : Finset ι}
    (h : hardBfdPair inst bins rem i = some (j, B₀)) :
    B₀ ∈ bins ∧ j ∈ rem ∧ j ≠ i ∧ i ∉ B₀ ∧ j ∉ B₀ ∧
      B₀.tightColor inst.color = some (inst.color i) ∧
      inst.color j ≠ inst.color i ∧ inst.weight j ≤ inst.resCap B₀ - inst.weight i := by
  classical
  rw [hardBfdPair_def] at h
  have hmem := listArgminBy_mem _ h
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨B, hB_mem, hfm⟩
  rw [List.mem_filterMap] at hfm
  rcases hfm with ⟨j', hj'_mem, hj'_eq⟩
  split_ifs at hj'_eq with hcond
  cases Option.some.inj hj'_eq
  have hj_er := Finset.mem_erase.mp (Finset.mem_toList.mp hj'_mem)
  exact ⟨hB_mem, hj_er.2, hj_er.1, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1,
    hcond.2.2.2.2⟩

/-- Single step of Hard BFD (`alg:HardBFD`): try `bestFitBin`, else `hardBfdPair`, else open
a new singleton bin `{i}`. Returns updated `(bins, rem)`. -/
@[expose] noncomputable def hardBfdStep (inst : CBPPInstance ι κ) [DecidableEq ι]
    (bins : List (Finset ι)) (rem : Finset ι) (i : ι) : List (Finset ι) × Finset ι :=
  match bestFitBin inst bins i with
  | some B₀ => (replaceBin bins B₀ (insert i B₀), rem.erase i)
  | none =>
    match hardBfdPair inst bins rem i with
    | some (j, B₀) => (replaceBin bins B₀ (insert j (insert i B₀)), (rem.erase i).erase j)
    | none => (bins ++ [{i}], rem.erase i)

/-- Definitional formula for `hardBfdStep`. -/
theorem hardBfdStep_def (inst : CBPPInstance ι κ) [DecidableEq ι]
    (bins : List (Finset ι)) (rem : Finset ι) (i : ι) :
    hardBfdStep inst bins rem i =
      match bestFitBin inst bins i with
      | some B₀ => (replaceBin bins B₀ (insert i B₀), rem.erase i)
      | none =>
        match hardBfdPair inst bins rem i with
        | some (j, B₀) => (replaceBin bins B₀ (insert j (insert i B₀)), (rem.erase i).erase j)
        | none => (bins ++ [{i}], rem.erase i) :=
  rfl

/-- A single `hardBfdStep` preserves `PackInv` and strictly decreases `rem.card`. -/
theorem hardBfdStep_packInv {inst : CBPPInstance ι κ} [DecidableEq ι]
    {bins : List (Finset ι)} {rem : Finset ι} {i : ι}
    (h : PackInv inst bins rem) (hi : i ∈ rem) :
    let res := hardBfdStep inst bins rem i
    PackInv inst res.1 res.2 ∧ res.2.card < rem.card := by
  dsimp only
  rw [hardBfdStep_def]
  have hrem_i : rem.erase i = rem \ {i} := by ext x; simp [and_comm]
  cases hfit : bestFitBin inst bins i with
  | some B₀ =>
    dsimp only
    obtain ⟨hB₀_mem, hiB₀, hw, htight, _⟩ := bestFitBin_spec hfit
    have hins : insert i B₀ = B₀ ∪ {i} := by ext x; simp
    refine ⟨?_, Finset.card_erase_lt_of_mem hi⟩
    rw [hins, hrem_i]
    exact packInv_replace h hB₀_mem (Finset.singleton_subset_iff.mpr hi)
      ⟨i, Finset.mem_union_right _ (Finset.mem_singleton_self i)⟩
      (hins ▸ (isPattern_insert_iff (h.2.2.2.2 B₀ hB₀_mem) hiB₀).mpr ⟨hw, htight⟩)
  | none =>
    cases hpair : hardBfdPair inst bins rem i with
    | some p =>
      rcases p with ⟨j, B₀⟩
      dsimp only
      obtain ⟨hB₀_mem, hj_rem, hji, hiB₀, hjB₀, htight, hcol, hw⟩ := hardBfdPair_spec hpair
      have hB'_tight := hardBfd_temporaryBin_color (h.2.2.2.2 B₀ hB₀_mem) hiB₀ htight
      have hpat := hB'_tight.2 j (fun hm ↦ (Finset.mem_insert.mp hm).elim hji hjB₀) hcol hw
      have hins : insert j (insert i B₀) = B₀ ∪ {i, j} := by ext x; simp [Finset.mem_insert]; tauto
      have hrem_ij : (rem.erase i).erase j = rem \ {i, j} := by
        ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton]; tauto
      have hK_sub : ({i, j} : Finset ι) ⊆ rem := fun x hx ↦
        (Finset.mem_insert.mp hx).elim (fun hx' ↦ hx' ▸ hi)
          (fun hx' ↦ (Finset.mem_singleton.mp hx') ▸ hj_rem)
      refine ⟨?_, lt_trans (Finset.card_erase_lt_of_mem (Finset.mem_erase.mpr ⟨hji, hj_rem⟩))
        (Finset.card_erase_lt_of_mem hi)⟩
      rw [hins, hrem_ij]
      exact packInv_replace h hB₀_mem hK_sub
        ⟨i, Finset.mem_union_right _ (Finset.mem_insert_self i _)⟩ (hins ▸ hpat)
    | none =>
      refine ⟨?_, Finset.card_erase_lt_of_mem hi⟩
      rw [hrem_i]
      exact packInv_append h ⟨i, Finset.mem_singleton_self i⟩
        (Finset.singleton_subset_iff.mpr hi) (CBPPInstance.isPattern_singleton inst i)

/-- Bin list produced by Hard BFD (`Section 5.4`, Algorithm 2). -/
noncomputable def hardBfdBins (inst : CBPPInstance ι κ) [DecidableEq ι]
    (bins : List (Finset ι)) (rem : Finset ι) : List (Finset ι) := by
  classical
  exact if _hrem : rem.Nonempty then
    match listArgmaxBy? inst.weight rem.toList with
    | none => bins
    | some i =>
      let res := hardBfdStep inst bins rem i
      if _hdec : res.2.card < rem.card then hardBfdBins inst res.1 res.2 else bins
  else bins
termination_by rem.card
decreasing_by
  exact _hdec

/-- `hardBfdBins` preserves `PackInv` down to the empty remaining set. -/
theorem hardBfdBins_packInv (inst : CBPPInstance ι κ) [DecidableEq ι] :
    ∀ (bins : List (Finset ι)) (rem : Finset ι), PackInv inst bins rem →
      PackInv inst (hardBfdBins inst bins rem) ∅ := by
  intro bins rem hinv
  classical
  rw [hardBfdBins]
  split_ifs with hrem
  · cases hi_eq : listArgmaxBy? inst.weight rem.toList with
    | none =>
      exfalso; obtain ⟨x, hx⟩ := hrem
      have hm : x ∈ rem.toList := Finset.mem_toList.mpr hx
      simp [(listArgmaxBy_eq_none_iff _ _).mp hi_eq] at hm
    | some i =>
      dsimp only
      have hi_rem : i ∈ rem := Finset.mem_toList.mp (listArgmaxBy_mem _ hi_eq)
      have hstep := hardBfdStep_packInv hinv hi_rem
      rw [dite_eq_left hstep.2]
      exact hardBfdBins_packInv inst (hardBfdStep inst bins rem i).1
        (hardBfdStep inst bins rem i).2 hstep.1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hrem] at hinv; exact hinv
termination_by _ rem _ => rem.card

/-- Feasibility invariants for `hardBfdBins` starting from all items. -/
theorem hardBfdBins_feasible (inst : CBPPInstance ι κ) :
    let bins : List (Finset ι) := by classical exact hardBfdBins inst [] Finset.univ
    (∀ B ∈ bins, B.Nonempty) ∧ bins.Pairwise Disjoint ∧
      (∀ i : ι, ∃ B ∈ bins, i ∈ B) ∧ (∀ B ∈ bins, inst.IsPattern B) := by
  classical
  have h := hardBfdBins_packInv inst [] Finset.univ (packInv_empty inst)
  exact ⟨h.1, h.2.1, fun i ↦ h.2.2.2.1 i (Finset.notMem_empty i), h.2.2.2.2⟩

/-- Hard BFD heuristic (`Section 5.4`, Algorithm 2), returning a feasible `CBPPPacking inst`. -/
@[expose] noncomputable def hardBfdPacking (inst : CBPPInstance ι κ) : CBPPPacking inst := by
  classical
  have hf := hardBfdBins_feasible inst
  exact
    { bins := hardBfdBins inst [] Finset.univ
      nonempty := hf.1
      pairwiseDisjoint := hf.2.1
      cover := hf.2.2.1
      valid := hf.2.2.2 }

section Complexity

private lemma foldr_union_mem_iff {α : Type*} [DecidableEq α] :
    ∀ (L : List (Finset α)) (x : α), x ∈ L.foldr (· ∪ ·) (∅ : Finset α) ↔ ∃ B ∈ L, x ∈ B
  | [], _ => by simp
  | B :: rest, x => by simp [foldr_union_mem_iff rest x]

private lemma packInv_length_add_card_le {inst : CBPPInstance ι κ}
    {bins : List (Finset ι)} {rem : Finset ι} (h : PackInv inst bins rem) :
    bins.length + rem.card ≤ Fintype.card ι := by
  classical
  have hfold : ∀ (L : List (Finset ι)),
      (∀ B ∈ L, B.Nonempty) → L.Pairwise Disjoint → (∀ B ∈ L, Disjoint B rem) →
      L.length ≤ (L.foldr (· ∪ ·) (∅ : Finset ι)).card ∧
        Disjoint (L.foldr (· ∪ ·) (∅ : Finset ι)) rem := by
    intro L hne hpair hdisj
    induction L with
    | nil => simp
    | cons B rest ih =>
      rw [List.pairwise_cons] at hpair
      have ih' := ih (fun C hC ↦ hne C (List.mem_cons_of_mem B hC)) hpair.2
        (fun C hC ↦ hdisj C (List.mem_cons_of_mem B hC))
      have hdisj_B_rest : Disjoint B (rest.foldr (· ∪ ·) (∅ : Finset ι)) := by
        rw [Finset.disjoint_left]; intro x hxB hxrest
        obtain ⟨C, hC, hxC⟩ := (foldr_union_mem_iff rest x).mp hxrest
        exact Finset.disjoint_left.mp (hpair.1 C hC) hxB hxC
      have hB_pos : 1 ≤ B.card := (hne B List.mem_cons_self).card_pos
      refine ⟨?_, Finset.disjoint_union_left.mpr ⟨hdisj B List.mem_cons_self, ih'.2⟩⟩
      rw [List.length_cons, List.foldr_cons, Finset.card_union_of_disjoint hdisj_B_rest]; omega
  obtain ⟨hlen, hdisj⟩ := hfold bins h.1 h.2.1 h.2.2.1
  have hunion : (bins.foldr (· ∪ ·) (∅ : Finset ι)).card + rem.card ≤ Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  omega

/-- Number of bins produced by `hardBfdPacking` is at most `Fintype.card ι`. -/
theorem hardBfdPacking_bins_length_le (inst : CBPPInstance ι κ) :
    (hardBfdPacking inst).bins.length ≤ Fintype.card ι := by
  classical
  simpa [hardBfdPacking] using
    packInv_length_add_card_le (hardBfdBins_packInv inst [] Finset.univ (packInv_empty inst))

/-- Per-iteration linear-time work executed in one while-loop step of Algorithm 2
(`alg:HardBFD`) when choosing item `i` in state `(bins, rem)`: `rem.card` comparisons to pick the
heaviest item, `bins.length` checks in `bestFitBin`, and (when Best Fit fails)
`4 * (rem.card - 1) + 2 * bins.length` steps for the temporary-bin Auxiliary Algorithm pass. -/
noncomputable def hardBfdIterWork (inst : CBPPInstance ι κ) [DecidableEq ι]
    (bins : List (Finset ι)) (rem : Finset ι) (i : ι) : ℕ := by
  classical
  exact rem.card + bins.length +
    match bestFitBin inst bins i with
    | some _ => 0
    | none => 4 * (rem.card - 1) + 2 * bins.length

/-- Definitional formula for `hardBfdIterWork`. -/
theorem hardBfdIterWork_def (inst : CBPPInstance ι κ) [DecidableEq ι]
    (bins : List (Finset ι)) (rem : Finset ι) (i : ι) :
    hardBfdIterWork inst bins rem i = (by
      classical
      exact rem.card + bins.length +
        match bestFitBin inst bins i with
        | some _ => 0
        | none => 4 * (rem.card - 1) + 2 * bins.length) := by
  rw [hardBfdIterWork]

/-- Every while-loop iteration of Algorithm 2 performs `O(n)` (`≤ 5 * Fintype.card ι`) work. -/
theorem hardBfdIterWork_le_linear (inst : CBPPInstance ι κ) [DecidableEq ι]
    {bins : List (Finset ι)} {rem : Finset ι} (h : PackInv inst bins rem) (i : ι) :
    hardBfdIterWork inst bins rem i ≤ 5 * Fintype.card ι := by
  classical
  have hlen := packInv_length_add_card_le h
  have hsub : 4 * (rem.card - 1) ≤ 4 * rem.card := Nat.mul_le_mul_left 4 (Nat.sub_le _ _)
  rw [hardBfdIterWork_def]
  cases bestFitBin inst bins i <;> dsimp only <;> linarith

/-- Number of outer while-loop iterations executed by `hardBfdBins inst bins rem`. -/
noncomputable def hardBfdOuterSteps (inst : CBPPInstance ι κ) [DecidableEq ι]
    (bins : List (Finset ι)) (rem : Finset ι) : ℕ := by
  classical
  exact if _hrem : rem.Nonempty then
    match listArgmaxBy? inst.weight rem.toList with
    | none => 0
    | some i =>
      let res := hardBfdStep inst bins rem i
      if _hdec : res.2.card < rem.card then 1 + hardBfdOuterSteps inst res.1 res.2 else 0
  else 0
termination_by rem.card
decreasing_by
  exact _hdec

/-- `hardBfdBins` executes at most `rem.card` outer while-loop iterations. -/
theorem hardBfdOuterSteps_le_card (inst : CBPPInstance ι κ) [DecidableEq ι] :
    ∀ (bins : List (Finset ι)) (rem : Finset ι),
      hardBfdOuterSteps inst bins rem ≤ rem.card := by
  classical
  intro bins rem
  rw [hardBfdOuterSteps]
  split_ifs with hrem
  · cases hi_eq : listArgmaxBy? inst.weight rem.toList with
    | none => exact Nat.zero_le _
    | some i =>
      dsimp only
      by_cases hdec : (hardBfdStep inst bins rem i).2.card < rem.card
      · rw [dite_eq_left hdec]
        have := hardBfdOuterSteps_le_card inst
          (hardBfdStep inst bins rem i).1 (hardBfdStep inst bins rem i).2; omega
      · rw [dite_eq_right_iff.mpr fun h ↦ False.elim (hdec h)]; exact Nat.zero_le _
  · exact Nat.zero_le _
termination_by _ rem => rem.card

/-- Hard BFD executes at most `Fintype.card ι` outer iterations starting from `Finset.univ`. -/
theorem hardBfdOuterSteps_univ_le (inst : CBPPInstance ι κ) [DecidableEq ι] :
    hardBfdOuterSteps inst [] Finset.univ ≤ Fintype.card ι := by
  simpa [Finset.card_univ] using hardBfdOuterSteps_le_card inst [] Finset.univ

/-- Total work (`hardBfdIterWork` summed over outer iterations) of `hardBfdBins inst bins rem`. -/
noncomputable def hardBfdWork (inst : CBPPInstance ι κ) [DecidableEq ι]
    (bins : List (Finset ι)) (rem : Finset ι) : ℕ := by
  classical
  exact if _hrem : rem.Nonempty then
    match listArgmaxBy? inst.weight rem.toList with
    | none => 0
    | some i =>
      let res := hardBfdStep inst bins rem i
      let w := hardBfdIterWork inst bins rem i
      if _hdec : res.2.card < rem.card then w + hardBfdWork inst res.1 res.2 else w
  else 0
termination_by rem.card
decreasing_by
  exact _hdec

/-- Inductive quadratic bound on `hardBfdWork` from any state satisfying `PackInv`. -/
theorem hardBfdWork_le_of_packInv (inst : CBPPInstance ι κ) [DecidableEq ι] :
    ∀ (bins : List (Finset ι)) (rem : Finset ι), PackInv inst bins rem →
      hardBfdWork inst bins rem ≤ 3 * Fintype.card ι * rem.card + rem.card ^ 2 := by
  classical
  intro bins rem hinv
  rw [hardBfdWork]
  split_ifs with hrem
  · cases hi_eq : listArgmaxBy? inst.weight rem.toList with
    | none => exact Nat.zero_le _
    | some i =>
      dsimp only
      have hi_rem : i ∈ rem := Finset.mem_toList.mp (listArgmaxBy_mem _ hi_eq)
      have hstep := hardBfdStep_packInv hinv hi_rem
      rw [dite_eq_left hstep.2]
      have ih := hardBfdWork_le_of_packInv inst
        (hardBfdStep inst bins rem i).1 (hardBfdStep inst bins rem i).2 hstep.1
      have hlen := packInv_length_add_card_le hinv
      obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero hrem.card_pos.ne'
      have hsub1 : rem.card - 1 = r0 := by omega
      rw [hr0] at hlen
      have hih_r0 : hardBfdWork inst (hardBfdStep inst bins rem i).1
          (hardBfdStep inst bins rem i).2 ≤ 3 * Fintype.card ι * r0 + r0 ^ 2 :=
        le_trans ih (by have := hstep.2; nlinarith)
      have hw : hardBfdIterWork inst bins rem i ≤ 3 * Fintype.card ι + 2 * r0 + 1 := by
        rw [hardBfdIterWork_def, hsub1, hr0]
        cases bestFitBin inst bins i <;> dsimp only <;> linarith
      rw [hr0]; nlinarith
  · exact Nat.zero_le _
termination_by _ rem _ => rem.card

/-- **Quadratic time bound (`sn-article.tex:212`, Algorithm 2)**: starting from all items, Hard
BFD executes at most `4 * (Fintype.card ι) ^ 2` (`O(n^2)`) total operations. -/
theorem hardBfdWork_univ_le (inst : CBPPInstance ι κ) [DecidableEq ι] :
    hardBfdWork inst [] Finset.univ ≤ 4 * (Fintype.card ι) ^ 2 := by
  have h := hardBfdWork_le_of_packInv inst [] Finset.univ (packInv_empty inst)
  rw [Finset.card_univ] at h; linarith

end Complexity

end Section5_4_HardBFD

end Papers.arxiv_2310_04471
