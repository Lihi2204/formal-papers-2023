module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Ceballos, Clément Chenevière,
   "On linear intervals in the alt $\nu$-Tamari lattices", arXiv:2305.02250v1,
   https://arxiv.org/abs/2305.02250v1, DOI: https://doi.org/10.5070/c64264254. Original paper
   Copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2305_02250.DownFlushing
import Mathlib.Algebra.BigOperators.Fin

/-!
# Reduced Vertical Flushing and Reduced Column Vectors of $(\delta, \nu)$-Trees

For a lattice path $\nu = (\nu_0, \dots, \nu_n)$ and increment vectors $\delta, \delta'$ (`w w' :
Fin n → ℕ`), this module formalizes reduced vertical flushing and the characterization of reduced
column vectors of $(\delta, \nu)$-trees in Ceballos and Chenevière, *"On linear intervals in the alt
$\nu$-Tamari lattices"* (`arXiv:2305.02250v1`):

- **Single-unit increment transition & red-path shift**: changing one entry of $\delta$ by $\pm 1$
  induces a unique `reducedColCount`-preserving correspondence preserving non-relevant node heights
  and shifting the marked red path in $[u + 1, v + 1]$ (`existsUnique_reducedColCount_unitSub`,
  `existsUnique_reducedColCount_unitAdd`, `existsUnique_reducedColCount_unitStep`,
  `unitDecrement_reduced_redPath_shift`).
- **Reduced vertical flushing**: connects arbitrary increment vectors via unit decrements to $0$,
  yielding `verticalFlush` / `verticalFlushEquiv` ($\mathrm{vflushing}_\delta^{\delta'}$).
- **Characterization of reduced column vectors**: proves
  $\sum_{i=0}^j \bar{c}_i \le \sum_{i=0}^j \overleftarrow{\nu}_i$ characterizes reduced column
  vectors (`WeightNuTree.prefixSum_reducedColCount_le`, `exists_weightNuTree_reducedColCount_iff`,
  `WeightNuTree.reducedColCountEquiv`).
- **Concrete witnesses (`verticalFlush_eneen_benchmark`)**: verifies $\nu = ENEEN = (1, 2, 0)$ for
  $\delta = (2, 0), (1, 0), (0, 0)$ with reduced column vector $(0, 1, 0)$, non-relevant heights
  $\{0, 2\}$, and a negative prefix-dominance witness.

## Main declarations

- `Papers.arxiv_2305_02250.existsUnique_reducedColCount_unitSub`,
  `Papers.arxiv_2305_02250.existsUnique_reducedColCount_unitAdd`,
  `Papers.arxiv_2305_02250.existsUnique_reducedColCount_unitStep`,
  `Papers.arxiv_2305_02250.unitDecrement_reduced_redPath_shift`,
  `Papers.arxiv_2305_02250.WeightNuTree.existsUnique_reducedColCount_eq`,
  `Papers.arxiv_2305_02250.verticalFlush`, `Papers.arxiv_2305_02250.verticalFlushEquiv`,
  `Papers.arxiv_2305_02250.reducedColCount_verticalFlushEquiv`,
  `Papers.arxiv_2305_02250.verticalFlushEquiv_eq_iff`,
  `Papers.arxiv_2305_02250.nonRelevantHeights_verticalFlushEquiv`,
  `Papers.arxiv_2305_02250.mem_leftProfile_verticalFlushEquiv_iff`,
  `Papers.arxiv_2305_02250.WeightNuTree.prefixSum_reducedColCount_le`,
  `Papers.arxiv_2305_02250.exists_weightNuTree_reducedColCount_iff`,
  `Papers.arxiv_2305_02250.WeightNuTree.reducedColCountEquiv`,
  `Papers.arxiv_2305_02250.verticalFlush_eneen_benchmark`.

## Source correspondence

Anchored to `alt-nu-tamari.tex` (`arXiv:2305.02250v1`):
-  (lines 1280–1297): `verticalFlush_eneen_benchmark`.
-  (lines 1301–1309, 1414–1421):
  `WeightNuTree.prefixSum_reducedColCount_le`, `exists_weightNuTree_reducedColCount_iff`,
  `WeightNuTree.reducedColCountEquiv`.
-  (lines 1346–1375):
  `existsUnique_reducedColCount_unitSub`, `existsUnique_reducedColCount_unitAdd`,
  `existsUnique_reducedColCount_unitStep`, `unitDecrement_reduced_redPath_shift`.
-  and `\vflushing{\delta}{\delta'}` (lines 1405–1412,
  1578–1595): `WeightNuTree.existsUnique_reducedColCount_eq`, `verticalFlush`, `verticalFlushEquiv`,
  `verticalFlushEquiv_eq_iff`, `nonRelevantHeights_verticalFlushEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02250

open PaperLib PaperLib.Combinatorics Finset

/-! ### Non-Relevant Node Heights and Reduced Down-Flushing Slice Helpers -/

section NonRelAndFlushHelpers

/-- `y` is a non-relevant node height of `T` iff `(leftProfile ν w ⟨y, _⟩, y) ∈ T.nodes`. -/
theorem WeightNuTree.mem_nonRelevantHeights_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (y : ℕ) :
    y ∈ (T.nodes.filter (IsNonRelevantPoint ν w)).image Prod.snd ↔
      ∃ hy : y ≤ n, (leftProfile ν w ⟨y, Nat.lt_succ_of_le hy⟩, y) ∈ T.nodes := by
  simp only [mem_image, mem_filter]
  refine ⟨fun ⟨⟨x, y'⟩, ⟨hpT, hnr⟩, h⟩ ↦ ?_, fun ⟨hy, hpT⟩ ↦ ?_⟩
  · subst h; have hy := ((isWeightFerrersPoint_iff ν w _).mp hnr.isWeightFerrersPoint).1
    exact ⟨hy, (hnr.2 hy).symm ▸ hpT⟩
  · have hwf := Papers.arxiv_2305_02250.mem_weightFerrersFinset.mp (T.mem_weightFerrersFinset hpT)
    exact ⟨(leftProfile ν w ⟨y, Nat.lt_succ_of_le hy⟩, y),
      ⟨hpT, (isNonRelevantPoint_iff ν w _).mpr ⟨hwf, fun _ ↦ rfl⟩⟩, rfl⟩

/-- Non-relevant node height sets agree iff row-wise left-boundary membership agrees. -/
theorem WeightNuTree.nonRelevantHeights_eq_iff {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} {hw : IsIncrementVec ν w} {hw' : IsIncrementVec ν w'}
    (T : WeightNuTree ν w hw) (T' : WeightNuTree ν w' hw') :
    (T.nodes.filter (IsNonRelevantPoint ν w)).image Prod.snd =
        (T'.nodes.filter (IsNonRelevantPoint ν w')).image Prod.snd ↔
      ∀ y : Fin (n + 1),
        (leftProfile ν w y, y.1) ∈ T.nodes ↔ (leftProfile ν w' y, y.1) ∈ T'.nodes := by
  refine ⟨fun heq y ↦ ?_, fun hall ↦ by
    ext y; rw [T.mem_nonRelevantHeights_iff, T'.mem_nonRelevantHeights_iff]
    exact exists_congr fun hy ↦ hall ⟨y, Nat.lt_succ_of_le hy⟩⟩
  have h := Finset.ext_iff.mp heq y.1
  rw [T.mem_nonRelevantHeights_iff, T'.mem_nonRelevantHeights_iff] at h
  have hy : y.1 ≤ n := Nat.lt_succ_iff.mp y.isLt
  exact ⟨fun hp ↦ (h.mp ⟨hy, hp⟩).2, fun hp' ↦ (h.mpr ⟨hy, hp'⟩).2⟩

/-- Every reduced column `x : Fin (NuPath.eastCount ν)` of `T` has `1 ≤ T.relCountForCol x`. -/
theorem WeightNuTree.relCountForCol_pos {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν)) :
    1 ≤ T.relCountForCol x := by rw [T.relCountForCol_eq_reducedColCount]; omega

/-- `sliceNodes (reducedDownFlushCol ν w T.relCountForCol)` recovers `T.nodes` identically. -/
theorem sliceNodes_reducedDownFlushCol_of_tree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) :
    sliceNodes (reducedDownFlushCol ν w T.relCountForCol) = T.nodes := by
  ext ⟨x, y⟩; rw [mem_sliceNodes]; refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun hp ↦ ?_⟩
  · rcases mem_image.mp (reducedDownFlushCol_eq_of_tree T _ ▸ hy) with ⟨p, hp, hpy⟩
    rw [mem_filter] at hp; exact (Prod.ext hp.2 hpy : p = (x, y)) ▸ hp.1
  · have hx := eastCount_checkNu hw ▸ T.toNuTree.fst_le (T.nodes_toNuTree ▸ hp)
    exact ⟨hx, (reducedDownFlushCol_eq_of_tree T ⟨x, Nat.lt_succ_of_le hx⟩).symm ▸
      mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨hp, rfl⟩, rfl⟩⟩

/-- `reducedDownFlushRel ν w T.relCountForCol j` gives the relevant node rows of `T` in `j.1 + 1`.
-/
theorem reducedDownFlushRel_eq_of_tree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (j : Fin (NuPath.eastCount ν)) :
    reducedDownFlushRel ν w T.relCountForCol j =
      (T.nodes.filter fun p ↦ p.1 = j.1 + 1 ∧ IsRelevantPoint ν w p).image Prod.snd := by
  let x : Fin (NuPath.eastCount ν + 1) := ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩
  have hcol := reducedDownFlushCol_eq_of_tree T x
  rw [reducedDownFlushCol_def, dite_eq_left (by dsimp [x]; omega),
    show (⟨x.1 - 1, _⟩ : Fin (NuPath.eastCount ν)) = j from Fin.ext rfl] at hcol
  ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hrel := mem_relColRowFinset.mp (mem_sdiff.mp (botK_subset _ _ hy)).1
    rcases mem_image.mp (hcol ▸ mem_union_right _ hy) with ⟨p, hp, rfl⟩; rw [mem_filter] at hp
    exact mem_image.mpr
      ⟨p, mem_filter.mpr ⟨hp.1, hp.2, (Prod.ext hp.2.symm rfl : (j.1 + 1, p.2) = p) ▸ hrel⟩, rfl⟩
  · rcases mem_image.mp hy with ⟨p, hp, rfl⟩; rw [mem_filter] at hp
    refine (mem_union.mp (hcol.symm ▸ mem_image.mpr ⟨p, mem_filter.mpr ⟨hp.1, hp.2.1⟩, rfl⟩)).elim
      (fun hnr ↦ absurd ⟨(mem_filter.mp hnr).2.1, (Prod.ext hp.2.1 rfl : p = (j.1 + 1, p.2)) ▸
        hp.2.2⟩ (not_isNonRelevantPoint_and_isRelevantPoint ν w (j.1 + 1, p.2))) id

/-- In `T`, `T.relCountForCol j` fits inside the unforbidden relevant rows of column `j.1 + 1`. -/
theorem WeightNuTree.relCountForCol_le_avail {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (j : Fin (NuPath.eastCount ν)) :
    T.relCountForCol j ≤
      (relColRowFinset ν w (j.1 + 1) \
        reducedDownFlushForb ν w T.relCountForCol (NuPath.eastCount ν - (j.1 + 1))).card := by
  have hsub := botK_subset (relColRowFinset ν w (j.1 + 1) \
    reducedDownFlushForb ν w T.relCountForCol (NuPath.eastCount ν - (j.1 + 1))) (T.relCountForCol j)
  rw [← reducedDownFlushRel_def, reducedDownFlushRel_eq_of_tree] at hsub
  have hcard : ((T.nodes.filter fun p ↦ p.1 = j.1 + 1 ∧ IsRelevantPoint ν w p).image Prod.snd).card
      = T.relCountForCol j := by
    rw [T.relCountForCol_def]; refine card_image_of_injOn fun p hp q hq h ↦ ?_
    rw [mem_coe, mem_filter] at hp hq; exact Prod.ext (hp.2.1.trans hq.2.1.symm) h
  exact hcard ▸ Finset.card_le_card hsub

/-- `(leftProfile ν w y, y.1) ∈ T.nodes` iff `y.1` is unforbidden at `leftProfile ν w y`. -/
theorem WeightNuTree.mem_leftProfile_iff_notMem_forb {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (y : Fin (n + 1)) :
    (leftProfile ν w y, y.1) ∈ T.nodes ↔
      y.1 ∉ reducedDownFlushForb ν w T.relCountForCol (NuPath.eastCount ν - leftProfile ν w y) := by
  have hx_le : leftProfile ν w y ≤ NuPath.eastCount ν :=
    eastCount_checkNu hw ▸ leftBound_le_eastCount (weightFerrersFinset_isLeftBoundedShape hw) y
  let xa : Fin (NuPath.eastCount ν + 1) := ⟨leftProfile ν w y, Nat.lt_succ_of_le hx_le⟩
  have hcol := reducedDownFlushCol_eq_of_tree T xa
  refine ⟨fun hp ↦ ?_, fun hnf ↦ ?_⟩
  · have hy_col : y.1 ∈ reducedDownFlushCol ν w T.relCountForCol xa :=
      hcol ▸ mem_image.mpr ⟨(xa.1, y.1), mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
    rcases mem_union.mp (reducedDownFlushCol_def ν w _ xa ▸ hy_col) with hnr | hr
    · exact (mem_filter.mp hnr).2.2
    · by_cases hx1 : 1 ≤ xa.1
      · rw [dite_eq_left hx1] at hr
        have hm := (mem_sdiff.mp (botK_subset _ _ hr)).2
        rwa [show xa.1 - 1 + 1 = xa.1 by omega] at hm
      · rw [dite_eq_right hx1] at hr; exact (notMem_empty _ hr).elim
  · have hnr : IsNonRelevantPoint ν w (xa.1, y.1) := (isNonRelevantPoint_iff ν w _).mpr
      ⟨(isWeightFerrersPoint_iff ν w _).mpr ⟨Nat.lt_succ_iff.mp y.isLt, le_rfl,
        leftProfile_le_prefixSum_checkNu hw y⟩, fun _ ↦ rfl⟩
    have hy_col : y.1 ∈ (T.nodes.filter fun p ↦ p.1 = xa.1).image Prod.snd := hcol ▸ by
      rw [reducedDownFlushCol_def]; exact mem_union_left _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp y.isLt⟩, hnr, hnf⟩)
    rcases mem_image.mp hy_col with ⟨p, hp, hpy⟩
    rw [mem_filter] at hp; exact (Prod.ext hp.2 hpy : p = (xa.1, y.1)) ▸ hp.1

end NonRelAndFlushHelpers

/-! ### Single-Unit Increment Transitions and Red-Path Shift -/

section UnitStepSmallChange

private def nonRelCand {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 0 n).filter fun y ↦ IsNonRelevantPoint ν w (x, y)

private lemma mem_nonRelCand_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) {x y : ℕ} :
    y ∈ nonRelCand ν w x ↔ ∃ hy : y ≤ n, leftProfile ν w ⟨y, Nat.lt_succ_of_le hy⟩ = x := by
  simp only [nonRelCand, mem_filter, mem_Icc, isNonRelevantPoint_iff, isWeightFerrersPoint_iff]
  exact ⟨fun ⟨⟨_, hy⟩, _, heq⟩ ↦ ⟨hy, (heq hy).symm⟩, fun ⟨hy, heq⟩ ↦ ⟨⟨Nat.zero_le _, hy⟩,
    ⟨hy, heq.le, heq ▸ leftProfile_le_prefixSum_checkNu hw ⟨y, Nat.lt_succ_of_le hy⟩⟩,
    fun _ ↦ heq.symm⟩⟩

private lemma row_bounds_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) {y : ℕ} (hya : y ≤ a.1) (hyn : y ≤ n) :
    leftProfile ν w a.castSucc ≤ leftProfile ν w ⟨y, Nat.lt_succ_of_le hyn⟩ ∧
      leftProfile ν w ⟨y, Nat.lt_succ_of_le hyn⟩ ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
  ⟨antitone_leftProfile ν w (Fin.le_def.mpr hya),
    (leftProfile_le_prefixSum_checkNu hw ⟨y, Nat.lt_succ_of_le hyn⟩).trans
      (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.add_le_add_right hya 1))⟩

private lemma row_bounds_gt {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (a : Fin n) {y : ℕ} (hay : a.1 < y) (hyn : y ≤ n) :
    leftProfile ν w ⟨y, Nat.lt_succ_of_le hyn⟩ ≤ leftProfile ν w a.castSucc := by
  have := leftProfile_castSucc ν w a
  have := antitone_leftProfile ν w (Fin.le_def.mpr hay : a.succ ≤ ⟨y, Nat.lt_succ_of_le hyn⟩); omega

private lemma reducedDownFlushForb_step_pos {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (relNeed : Fin (NuPath.eastCount ν) → ℕ) (j : Fin (NuPath.eastCount ν))
    {d : ℕ} (hd : d + (j.1 + 1) = NuPath.eastCount ν) :
    reducedDownFlushForb ν w relNeed (d + 1) =
      let forb := reducedDownFlushForb ν w relNeed d
      forb ∪ forbStep ((nonRelCand ν w (j.1 + 1) \ forb) ∪
        botK (relColRowFinset ν w (j.1 + 1) \ forb) (relNeed j)) := by
  let x : Fin (NuPath.eastCount ν) := ⟨j.1, j.isLt⟩
  have h1 : NuPath.eastCount ν - x.castSucc.1 = d + 1 := by dsimp [x]; omega
  have h2 : NuPath.eastCount ν - (j.1 + 1) = d := by omega
  have hx_val : x.succ.1 = j.1 + 1 := rfl
  rw [← h1, reducedDownFlushForb_eq_sliceForb, sliceForb_castSucc,
    ← reducedDownFlushForb_eq_sliceForb, show NuPath.eastCount ν - x.succ.1 = d from h2,
    reducedDownFlushCol_def, reducedDownFlushNonRel_def, dite_eq_left (by dsimp [x]; omega),
    reducedDownFlushRel_def,
    show (⟨x.succ.1 - 1, _⟩ : Fin (NuPath.eastCount ν)) = j from Fin.ext rfl]
  rw [hx_val, h2]; congr 3; ext y; simp only [nonRelCand, mem_sdiff, mem_filter]
  exact and_assoc.symm

private lemma reducedDownFlushCol_pos {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (relNeed : Fin (NuPath.eastCount ν) → ℕ) (j : Fin (NuPath.eastCount ν)) :
    reducedDownFlushCol ν w relNeed ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩ =
      (nonRelCand ν w (j.1 + 1) \
        reducedDownFlushForb ν w relNeed (NuPath.eastCount ν - (j.1 + 1))) ∪
      botK (relColRowFinset ν w (j.1 + 1) \
        reducedDownFlushForb ν w relNeed (NuPath.eastCount ν - (j.1 + 1))) (relNeed j) := by
  rw [reducedDownFlushCol_def, dite_eq_left (by dsimp; omega), reducedDownFlushNonRel_def,
    reducedDownFlushRel_def, show (⟨(j.1 + 1) - 1, _⟩ : Fin _) = j from Fin.ext rfl]
  congr 1; ext y; simp only [nonRelCand, mem_sdiff, mem_filter]; exact and_assoc.symm

private lemma nonRelCand_eq_empty_of_gt {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) {x : ℕ}
    (hx : TauCeti.prefixSum (a.1 + 1) (checkNu ν w) < x) : nonRelCand ν w x = ∅ := by
  have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) := by
    simpa only [Fin.val_castSucc] using leftProfile_le_prefixSum_checkNu hw a.castSucc
  ext y; simp only [mem_nonRelCand_iff hw, notMem_empty, iff_false, not_exists]; intro hy
  by_cases hya : y ≤ a.1
  · have := (row_bounds_le hw a hya hy).2; omega
  · have := row_bounds_gt (ν := ν) (w := w) a (Nat.lt_of_not_ge hya) hy; omega

private lemma nonRelCand_upd_eq_empty_of_gt {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) {x : ℕ}
    (hx : TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1 < x) :
    nonRelCand ν (Function.update w a (w a - 1)) x = ∅ := by
  have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) := by
    simpa only [Fin.val_castSucc] using leftProfile_le_prefixSum_checkNu hw a.castSucc
  ext y; simp only [mem_nonRelCand_iff (hw.update_sub_one a), notMem_empty, iff_false, not_exists]
  intro hy; rw [leftProfile_update_sub_one hw a ha ⟨y, Nat.lt_succ_of_le hy⟩]; dsimp only
  by_cases hya : y ≤ a.1
  · rw [ite_eq_left hya]; have := (row_bounds_le hw a hya hy).2; omega
  · rw [ite_eq_right hya]
    have := row_bounds_gt (ν := ν) (w := w) a (Nat.lt_of_not_ge hya) hy; omega

private lemma nonRelCand_window_le_and_shift {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) {x : ℕ}
    (hux : leftProfile ν w a.castSucc + 1 ≤ x) :
    (∀ y ∈ nonRelCand ν w x, y ≤ a.1) ∧
      nonRelCand ν (Function.update w a (w a - 1)) (x + 1) = nonRelCand ν w x := by
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · rcases (mem_nonRelCand_iff hw).mp hy with ⟨hyn, heq⟩
    by_contra hgt; have := row_bounds_gt (ν := ν) (w := w) a (Nat.lt_of_not_ge hgt) hyn; omega
  · ext y; rw [mem_nonRelCand_iff (hw.update_sub_one a), mem_nonRelCand_iff hw]
    refine exists_congr fun hyn ↦ ?_
    rw [leftProfile_update_sub_one hw a ha ⟨y, Nat.lt_succ_of_le hyn⟩]; dsimp only
    by_cases hya : y ≤ a.1
    · rw [ite_eq_left hya]; omega
    · rw [ite_eq_right hya]
      have := row_bounds_gt (ν := ν) (w := w) a (Nat.lt_of_not_ge hya) hyn; omega

private lemma nonRelCand_upd_succ_u {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) :
    nonRelCand ν (Function.update w a (w a - 1)) (leftProfile ν w a.castSucc + 1) =
      (nonRelCand ν w (leftProfile ν w a.castSucc)).filter (· ≤ a.1) := by
  ext y; rw [mem_nonRelCand_iff (hw.update_sub_one a), mem_filter, mem_nonRelCand_iff hw]
  refine ⟨fun ⟨hyn, heq⟩ ↦ ?_, fun ⟨⟨hyn, heq⟩, hya⟩ ↦ ⟨hyn, ?_⟩⟩
  · rw [leftProfile_update_sub_one hw a ha ⟨y, Nat.lt_succ_of_le hyn⟩] at heq; dsimp only at heq
    by_cases hya : y ≤ a.1
    · rw [ite_eq_left hya] at heq; exact ⟨⟨hyn, by omega⟩, hya⟩
    · rw [ite_eq_right hya] at heq
      have := row_bounds_gt (ν := ν) (w := w) a (Nat.lt_of_not_ge hya) hyn; omega
  · rw [leftProfile_update_sub_one hw a ha ⟨y, Nat.lt_succ_of_le hyn⟩, ite_eq_left hya, heq]

private lemma nonRelCand_upd_of_le_u {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) {x : ℕ}
    (hxu : x ≤ leftProfile ν w a.castSucc) :
    nonRelCand ν (Function.update w a (w a - 1)) x = (nonRelCand ν w x).filter (a.1 < ·) := by
  ext y; rw [mem_nonRelCand_iff (hw.update_sub_one a), mem_filter, mem_nonRelCand_iff hw]
  refine ⟨fun ⟨hyn, heq⟩ ↦ ?_, fun ⟨⟨hyn, heq⟩, hay⟩ ↦ ⟨hyn, ?_⟩⟩
  · rw [leftProfile_update_sub_one hw a ha ⟨y, Nat.lt_succ_of_le hyn⟩] at heq; dsimp only at heq
    by_cases hya : y ≤ a.1
    · rw [ite_eq_left hya] at heq; have := (row_bounds_le hw a hya hyn).1; omega
    · rw [ite_eq_right hya] at heq; exact ⟨⟨hyn, heq⟩, Nat.lt_of_not_ge hya⟩
  · rw [leftProfile_update_sub_one hw a ha ⟨y, Nat.lt_succ_of_le hyn⟩,
      ite_eq_right (not_le_of_gt hay), heq]

private lemma relColRowFinset_gt_of_le_u {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) {x : ℕ} (hxu : x ≤ leftProfile ν w a.castSucc) :
    ∀ y ∈ relColRowFinset ν w x, a.1 < y := fun y hy ↦ by
  rcases (isRelevantPoint_iff ν w _).mp (mem_relColRowFinset.mp hy) with ⟨hwf, hlt⟩
  have hyn := ((isWeightFerrersPoint_iff ν w _).mp hwf).1
  have hlt' : leftProfile ν w ⟨y, Nat.lt_succ_of_le hyn⟩ < x := hlt hyn
  by_contra hle; have := (row_bounds_le hw a (not_lt.mp hle) hyn).1; omega

private lemma relColRowFinset_decomp_of_Ioc {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (a : Fin n) (ha : 1 ≤ w a) {x : ℕ} (hux : leftProfile ν w a.castSucc + 1 ≤ x)
    (hxv : x ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w)) :
    relColRowFinset ν w x = (relColRowFinset ν w x).filter (· ≤ a.1) ∪ Finset.Icc (a.1 + 1) n := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (union_subset (filter_subset _ _) (Icc_subset_relColRowFinset_of_mem_Ioc a ha hux hxv))
  by_cases hya : y ≤ a.1
  · exact mem_union_left _ (mem_filter.mpr ⟨hy, hya⟩)
  · have hyn := ((isWeightFerrersPoint_iff ν w _).mp
      ((isRelevantPoint_iff ν w _).mp (mem_relColRowFinset.mp hy)).1).1
    exact mem_union_right _ (mem_Icc.mpr ⟨Nat.lt_of_not_ge hya, hyn⟩)

private lemma reducedColShift_fixed_of_outside {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (j : Fin (NuPath.eastCount ν))
    (hout : j.1 < leftProfile ν w a.castSucc ∨ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) < j.1) :
    (reducedColShiftEquiv hw a ha).symm j = j ∧
      relColRowFinset ν (Function.update w a (w a - 1)) (j.1 + 1) =
        relColRowFinset ν w (j.1 + 1) := by
  have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) := by
    simpa only [Fin.val_castSucc] using leftProfile_le_prefixSum_checkNu hw a.castSucc
  have hsh : reducedColShiftEquiv hw a ha j = j := Fin.ext (by
    rw [val_reducedColShiftEquiv]; split_ifs <;> omega)
  exact ⟨(reducedColShiftEquiv hw a ha).symm_apply_eq.mpr hsh.symm, by
    have h := relColRowFinset_reducedColShiftEquiv hw a ha j; rwa [hsh] at h⟩

private lemma reducedColShift_step_of_window {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) {k : ℕ}
    (hk : k < TauCeti.prefixSum (a.1 + 1) (checkNu ν w) - leftProfile ν w a.castSucc) :
    let v := TauCeti.prefixSum (a.1 + 1) (checkNu ν w)
    let hvm := prefixSum_checkNu_add_one_le_eastCount hw a ha
    let j_orig : Fin (NuPath.eastCount ν) := ⟨v - k - 1, by omega⟩
    let j_sh : Fin (NuPath.eastCount ν) := ⟨v - k, by omega⟩
    (reducedColShiftEquiv hw a ha).symm j_sh = j_orig ∧
      relColRowFinset ν (Function.update w a (w a - 1)) (v - k + 1) =
        relColRowFinset ν w (v - k) := by
  intro v hvm j_orig j_sh
  have hsh : reducedColShiftEquiv hw a ha j_orig = j_sh := Fin.ext (by
    rw [val_reducedColShiftEquiv]; dsimp [j_orig, j_sh, v]; split_ifs <;> omega)
  refine ⟨(reducedColShiftEquiv hw a ha).symm_apply_eq.mpr hsh.symm, ?_⟩
  have h := relColRowFinset_reducedColShiftEquiv hw a ha j_orig
  rw [hsh] at h; simpa [j_orig, j_sh, show v - k - 1 + 1 = v - k by omega] using h

/-- Master block-commutation invariants for the single-unit decrement `w' = update w a (w a - 1)`
under `relNeed' j' = T.relCountForCol ((reducedColShiftEquiv hw a ha).symm j')`. -/
private lemma unitDecrement_master {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (T : WeightNuTree ν w hw) :
    let w' := Function.update w a (w a - 1)
    let m := NuPath.eastCount ν
    let u := leftProfile ν w a.castSucc
    let v := TauCeti.prefixSum (a.1 + 1) (checkNu ν w)
    let d₀ := m - (v + 1)
    let L := v - u
    let F₀ := reducedDownFlushForb ν w T.relCountForCol d₀
    let A_top := Finset.Icc (a.1 + 1) n \ F₀
    let N : Fin L → Finset ℕ := fun i ↦ nonRelCand ν w (v - i.1)
    let R : Fin L → Finset ℕ := fun i ↦ (relColRowFinset ν w (v - i.1)).filter (· ≤ a.1)
    let need : Fin L → ℕ := fun i ↦ T.relCountForCol
      ⟨v - i.1 - 1, by have := prefixSum_checkNu_add_one_le_eastCount hw a ha; omega⟩
    let N_star := nonRelCand ν w' (u + 1)
    let d_star := T.relCountForCol ⟨v, prefixSum_checkNu_add_one_le_eastCount hw a ha⟩
    let relNeed' : Fin m → ℕ := fun j' ↦ T.relCountForCol ((reducedColShiftEquiv hw a ha).symm j')
    BlockBeforeValid N R need A_top F₀ d_star ∧
      (∀ j' : Fin m, relNeed' j' ≤
        (relColRowFinset ν w' (j'.1 + 1) \
          reducedDownFlushForb ν w' relNeed' (m - (j'.1 + 1))).card) ∧
      (∀ y : Fin (n + 1),
        y.1 ∈ reducedDownFlushForb ν w T.relCountForCol (m - leftProfile ν w y) ↔
          y.1 ∈ reducedDownFlushForb ν w' relNeed' (m - leftProfile ν w' y)) ∧
      (∀ i : Fin L, reducedDownFlushCol ν w T.relCountForCol
          ⟨v - i.1, by have := prefixSum_checkNu_add_one_le_eastCount hw a ha; omega⟩ =
        blockColSlice (N i) (R i) A_top (need i)
          (blockSweepForb N R need A_top (F₀ ∪ forbStep (botK A_top d_star)) i.1)) ∧
      (∀ i : Fin L, reducedDownFlushCol ν w' relNeed'
          ⟨v - i.1 + 1, by
            have := prefixSum_checkNu_add_one_le_eastCount hw a ha; have := i.isLt; omega⟩ =
        blockColSlice (N i) (R i) A_top (need i) (blockSweepForb N R need A_top F₀ i.1)) ∧
      reducedDownFlushCol ν w T.relCountForCol
          ⟨v + 1, Nat.lt_succ_of_le (prefixSum_checkNu_add_one_le_eastCount hw a ha)⟩ =
        botK A_top d_star ∧
      reducedDownFlushCol ν w' relNeed'
          ⟨u + 1, by
            have : u ≤ v := by
              simpa only [Fin.val_castSucc] using leftProfile_le_prefixSum_checkNu hw a.castSucc
            have := prefixSum_checkNu_add_one_le_eastCount hw a ha; omega⟩ =
        blockColSlice N_star ∅ A_top d_star (blockSweepForb N R need A_top F₀ L) := by
  intro w' m u v d₀ L F₀ A_top N R need N_star d_star relNeed'
  have huv : u ≤ v := by
    simpa only [Fin.val_castSucc] using leftProfile_le_prefixSum_checkNu hw a.castSucc
  have hvm : v + 1 ≤ m := prefixSum_checkNu_add_one_le_eastCount hw a ha
  have hN : ∀ i, ∀ y ∈ N i, y ≤ a.1 := fun i ↦
    (nonRelCand_window_le_and_shift hw a ha (x := v - i.1) (by have := i.isLt; omega)).1
  have hR : ∀ i, ∀ y ∈ R i, y ≤ a.1 := fun _ _ hy ↦ (mem_filter.mp hy).2
  have hN_star : ∀ y ∈ N_star, y ≤ a.1 := fun y hy ↦ by
    dsimp only [N_star, w', u] at hy; rw [nonRelCand_upd_succ_u hw a ha] at hy
    exact (mem_filter.mp hy).2
  have hA : ∀ y ∈ A_top, a.1 < y := fun y hy ↦ (mem_Icc.mp (mem_sdiff.mp hy).1).1
  have hF₀A : Disjoint F₀ A_top := disjoint_sdiff_self_right
  have hd_star_pos : 1 ≤ d_star := T.relCountForCol_pos _
  have htop_sdiff : ∀ forb : Finset ℕ, F₀ ⊆ forb →
      Finset.Icc (a.1 + 1) n \ forb = A_top \ forb := fun forb hsub ↦ by
    ext y; simp only [A_top, mem_sdiff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun hf ↦ h2 (hsub hf)⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hpool_eq : ∀ (i : Fin L) (forb : Finset ℕ), F₀ ⊆ forb →
      relColRowFinset ν w (v - i.1) \ forb = (R i ∪ A_top) \ forb := fun i forb hsub ↦ by
    have := i.isLt
    rw [relColRowFinset_decomp_of_Ioc a ha (x := v - i.1) (by omega) (by omega),
      union_sdiff_distrib, union_sdiff_distrib, htop_sdiff forb hsub]
  have hreg1 : ∀ d ≤ d₀,
      reducedDownFlushForb ν w' relNeed' d = reducedDownFlushForb ν w T.relCountForCol d := by
    intro d hd; induction d with
    | zero => simp
    | succ d ih =>
      let jf : Fin m := ⟨m - d - 1, by omega⟩
      obtain ⟨hsymm, hrcf⟩ := reducedColShift_fixed_of_outside hw a ha jf
        (Or.inr (by dsimp [jf]; omega))
      rw [reducedDownFlushForb_step_pos ν w' relNeed' jf (by dsimp [jf]; omega),
        reducedDownFlushForb_step_pos ν w T.relCountForCol jf (by dsimp [jf]; omega), ih (by omega)]
      dsimp only; rw [nonRelCand_upd_eq_empty_of_gt hw a ha (by dsimp [jf]; omega),
        nonRelCand_eq_empty_of_gt hw a (by dsimp [jf]; omega), hrcf,
        show relNeed' jf = T.relCountForCol jf by dsimp [relNeed']; rw [hsymm]]
  let jv : Fin m := ⟨v, hvm⟩
  have hstep_v1 : reducedDownFlushForb ν w T.relCountForCol (d₀ + 1) =
      F₀ ∪ forbStep (botK A_top d_star) := by
    rw [reducedDownFlushForb_step_pos ν w T.relCountForCol jv (by dsimp [jv, d₀]; omega)]
    dsimp only [jv]; rw [nonRelCand_eq_empty_of_gt hw a (Nat.lt_succ_self v), empty_sdiff,
      empty_union, relColRowFinset_succ_prefixSum_checkNu hw a ha]
  have hd_star_le : d_star ≤ A_top.card := by
    have hfit := T.relCountForCol_le_avail jv
    rwa [relColRowFinset_succ_prefixSum_checkNu hw a ha] at hfit
  have hbef_sweep : ∀ k ≤ L, reducedDownFlushForb ν w T.relCountForCol (d₀ + 1 + k) =
      blockSweepForb N R need A_top (F₀ ∪ forbStep (botK A_top d_star)) k := by
    intro k hk; induction k with
    | zero => rw [Nat.add_zero, hstep_v1, blockSweepForb_zero]
    | succ k ih =>
      have hk_lt : k < L := Nat.lt_of_succ_le hk
      let jk : Fin m := ⟨v - k - 1, by omega⟩
      have hsub : F₀ ⊆ blockSweepForb N R need A_top (F₀ ∪ forbStep (botK A_top d_star)) k :=
        subset_union_left.trans (blockSweepForb_mono N R need A_top _ (Nat.zero_le k))
      rw [show d₀ + 1 + (k + 1) = (d₀ + 1 + k) + 1 by omega,
        reducedDownFlushForb_step_pos ν w T.relCountForCol jk (by dsimp [jk, d₀]; omega),
        blockSweepForb_succ_of_lt N R need A_top _ hk_lt, ih hk_lt.le]
      dsimp only; rw [show jk.1 + 1 = v - k by dsimp [jk]; omega, hpool_eq ⟨k, hk_lt⟩ _ hsub]; rfl
  have hbef_valid : BlockBeforeValid N R need A_top F₀ d_star := ⟨hd_star_le, fun i _ ↦ by
    have hsub : F₀ ⊆ blockSweepForb N R need A_top (F₀ ∪ forbStep (botK A_top d_star)) i.1 :=
      subset_union_left.trans (blockSweepForb_mono N R need A_top _ (Nat.zero_le i.1))
    rw [← hpool_eq i _ hsub, ← hbef_sweep i.1 i.isLt.le]
    have hfit := T.relCountForCol_le_avail ⟨v - i.1 - 1, by have := i.isLt; omega⟩
    rwa [show m - ((v - i.1 - 1) + 1) = d₀ + 1 + i.1 by have := i.isLt; omega,
      show v - i.1 - 1 + 1 = v - i.1 by have := i.isLt; omega] at hfit⟩
  have haft_valid : BlockAfterValid N R need A_top F₀ d_star :=
    (blockBeforeValid_iff_blockAfterValid hN hR hA hF₀A hd_star_pos).mp hbef_valid
  have haft_sweep : ∀ k ≤ L, reducedDownFlushForb ν w' relNeed' (d₀ + k) =
      blockSweepForb N R need A_top F₀ k := by
    intro k hk; induction k with
    | zero => rw [Nat.add_zero, hreg1 d₀ le_rfl, blockSweepForb_zero]
    | succ k ih =>
      have hk_lt : k < L := Nat.lt_of_succ_le hk
      let j_sh : Fin m := ⟨v - k, by omega⟩
      obtain ⟨hsymm_eq, hrcf⟩ := reducedColShift_step_of_window hw a ha hk_lt
      have hnr := (nonRelCand_window_le_and_shift hw a ha (x := v - k) (by omega)).2
      rw [show d₀ + (k + 1) = (d₀ + k) + 1 by omega,
        reducedDownFlushForb_step_pos ν w' relNeed' j_sh (by dsimp [j_sh, d₀]; omega),
        blockSweepForb_succ_of_lt N R need A_top F₀ hk_lt, ih hk_lt.le]; dsimp only [j_sh]
      rw [hnr, hrcf, hpool_eq ⟨k, hk_lt⟩ _ (blockSweepForb_mono N R need A_top F₀ (Nat.zero_le k)),
        show relNeed' ⟨v - k, _⟩ = need ⟨k, hk_lt⟩ by dsimp [relNeed', need]; rw [hsymm_eq]]; rfl
  let ju : Fin m := ⟨u, by omega⟩
  have hsh_v : reducedColShiftEquiv hw a ha jv = ju := Fin.ext (by
    rw [val_reducedColShiftEquiv]; dsimp [ju, jv, u, v]; rw [ite_eq_left rfl])
  have hsymm_u : (reducedColShiftEquiv hw a ha).symm ju = jv :=
    (reducedColShiftEquiv hw a ha).symm_apply_eq.mpr hsh_v.symm
  have hrcf_u1 : relColRowFinset ν w' (u + 1) = Finset.Icc (a.1 + 1) n :=
    (hsh_v ▸ relColRowFinset_reducedColShiftEquiv hw a ha jv).trans
      (relColRowFinset_succ_prefixSum_checkNu hw a ha)
  have haft_exit : reducedDownFlushForb ν w' relNeed' (m - u) =
      blockAfterExitForb N R need A_top F₀ N_star d_star := by
    let S_tot := blockPrefixLoss N R need (F₀.filter (· ≤ a.1)) L
    let botL := blockBotForb N R need (F₀.filter (· ≤ a.1)) L
    have hF0 : F₀ = F₀ ∪ botK A_top 0 := by simp
    have hv0 : BlockSweepValid N R need A_top (F₀ ∪ botK A_top 0) L := by
      have hv := haft_valid.1; rwa [← hF0]
    have hFL := blockSweepForb_eq_of_valid hN hR hA hF₀A le_rfl hv0; rw [← hF0, zero_add] at hFL
    rw [show m - u = (d₀ + L) + 1 by omega,
      reducedDownFlushForb_step_pos ν w' relNeed' ju (by dsimp [ju, d₀, L]; omega),
      haft_sweep L le_rfl]; dsimp only [ju]
    rw [hrcf_u1, htop_sdiff _ (blockSweepForb_mono N R need A_top F₀ (Nat.zero_le L)),
      show relNeed' ⟨u, _⟩ = d_star by dsimp [relNeed', d_star]; rw [hsymm_u],
      blockAfterExitForb_eq hN hR hN_star hA hF₀A hd_star_pos haft_valid]
    have htopL := blockSweepForb_sdiff_top_eq hN hR hA hF₀A le_rfl hv0
    rw [← hF0, zero_add] at htopL
    have hd' : d_star ≤ (A_top \ botK A_top S_tot).card := by
      have hd := haft_valid.2; rw [htopL] at hd; exact hd
    have hN_sub : nonRelCand ν w' (u + 1) \ blockSweepForb N R need A_top F₀ L = N_star \ botL := by
      change N_star \ _ = _; rw [hFL]; ext y; simp only [mem_sdiff, mem_union, mem_filter]
      refine and_congr_right fun hy ↦ not_congr ⟨fun h ↦ ?_, Or.inl ∘ Or.inl⟩
      rcases h with (hb | ht) | hu
      · exact hb
      · exact absurd (hN_star y hy) (not_le_of_gt ht.2)
      · exact absurd (hN_star y hy) (not_le_of_gt (hA y (botK_subset _ _ hu)))
    rw [hN_sub, htopL, forbStep_union_of_le_lt (fun x hx ↦ hN_star x (sdiff_subset hx))
      (fun y hy ↦ hA y (sdiff_subset (botK_subset _ _ hy))) (botK_nonempty hd_star_pos hd'),
      forbStep_botK_eq hd', hFL,
      ← show botK A_top S_tot ∪ botK (A_top \ botK A_top S_tot) (d_star - 1) =
        botK A_top ((d_star - 1) + S_tot) by rw [botK_union_botK_sdiff, add_comm]]
    ext z; simp only [mem_union]; tauto
  have hcomm_exit := blockBeforeExitForb_union_nonRel_eq_blockAfterExitForb hN hR hN_star hA hF₀A
    hd_star_pos hbef_valid
  have hreg3 : ∀ s ≤ u,
      (reducedDownFlushForb ν w' relNeed' (m - (u - s))).filter (a.1 < ·) =
        (reducedDownFlushForb ν w T.relCountForCol (m - (u - s))).filter (a.1 < ·) := by
    intro s hs; induction s with
    | zero =>
      rw [Nat.sub_zero, haft_exit, show m - u = d₀ + 1 + L by omega, hbef_sweep L le_rfl]
      exact (show (blockSweepForb N R need A_top (F₀ ∪ forbStep (botK A_top d_star)) L).filter
          (a.1 < ·) = (blockAfterExitForb N R need A_top F₀ N_star d_star).filter (a.1 < ·) from
        hcomm_exit.2.2.1).symm
    | succ s ih =>
      have hs_lt : s < u := Nat.lt_of_succ_le hs
      let x := u - s; have hx_le_u : x ≤ u := Nat.sub_le _ _
      let jx : Fin m := ⟨x - 1, by dsimp [x]; omega⟩
      have hjx1 : jx.1 + 1 = x := by dsimp [jx, x]; omega
      obtain ⟨hsymm_x, hrcf_x⟩ := reducedColShift_fixed_of_outside hw a ha jx
        (Or.inl (by dsimp [jx, x]; omega))
      rw [hjx1] at hrcf_x
      have hih : (reducedDownFlushForb ν w' relNeed' (m - x)).filter (a.1 < ·) =
          (reducedDownFlushForb ν w T.relCountForCol (m - x)).filter (a.1 < ·) := ih hs_lt.le
      rw [show m - (u - (s + 1)) = (m - x) + 1 by dsimp [x]; omega,
        reducedDownFlushForb_step_pos ν w' relNeed' jx (by omega),
        reducedDownFlushForb_step_pos ν w T.relCountForCol jx (by omega)]; dsimp only; rw [hjx1]
      have hrel_gt := relColRowFinset_gt_of_le_u hw a hx_le_u
      have hsdiff_gt : ∀ S : Finset ℕ, (∀ y ∈ S, a.1 < y) →
          S \ reducedDownFlushForb ν w' relNeed' (m - x) =
            S \ reducedDownFlushForb ν w T.relCountForCol (m - x) := fun S hS ↦ by
        ext y; simp only [mem_sdiff]; refine and_congr_right fun hyS ↦ not_congr ?_
        have h := Finset.ext_iff.mp hih y; simp only [mem_filter] at h
        exact ⟨fun h1 ↦ (h.mp ⟨h1, hS y hyS⟩).1, fun h2 ↦ (h.mpr ⟨h2, hS y hyS⟩).1⟩
      have hnr_gt : ∀ y ∈ nonRelCand ν w' x, a.1 < y := fun y hy ↦
        (mem_filter.mp ((nonRelCand_upd_of_le_u hw a ha hx_le_u) ▸ hy)).2
      have hnr_split : nonRelCand ν w x =
          (nonRelCand ν w x).filter (· ≤ a.1) ∪ nonRelCand ν w' x := by
        rw [nonRelCand_upd_of_le_u hw a ha hx_le_u]; ext y; simp only [mem_union, mem_filter]
        exact ⟨fun hy ↦ if h : y ≤ a.1 then Or.inl ⟨hy, h⟩ else Or.inr ⟨hy, Nat.lt_of_not_ge h⟩,
          fun h ↦ h.elim And.left And.left⟩
      let S_rel := botK (relColRowFinset ν w x \
        reducedDownFlushForb ν w T.relCountForCol (m - x)) (T.relCountForCol jx)
      have hS_ne : S_rel.Nonempty := botK_nonempty (T.relCountForCol_pos jx)
        (by simpa [hjx1] using T.relCountForCol_le_avail jx)
      let C_top := (nonRelCand ν w' x \ reducedDownFlushForb ν w T.relCountForCol (m - x)) ∪ S_rel
      have hC_gt : ∀ y ∈ C_top, a.1 < y := fun y hy ↦ (mem_union.mp hy).elim
        (fun h1 ↦ hnr_gt y (mem_sdiff.mp h1).1)
        (fun h2 ↦ hrel_gt y (mem_sdiff.mp (botK_subset _ _ h2)).1)
      let B_bot := (nonRelCand ν w x).filter (· ≤ a.1) \
        reducedDownFlushForb ν w T.relCountForCol (m - x)
      have hB_le : ∀ y ∈ B_bot, y ≤ a.1 := fun _ hy ↦ (mem_filter.mp (mem_sdiff.mp hy).1).2
      rw [hrcf_x, show relNeed' jx = T.relCountForCol jx by dsimp [relNeed']; rw [hsymm_x],
        hsdiff_gt _ hrel_gt, hsdiff_gt _ hnr_gt,
        show (nonRelCand ν w x \ reducedDownFlushForb ν w T.relCountForCol (m - x)) ∪ S_rel =
          B_bot ∪ C_top by rw [hnr_split, union_sdiff_distrib, union_assoc],
        forbStep_union_of_le_lt hB_le hC_gt (hS_ne.mono subset_union_right),
        filter_union, filter_union, filter_union, hih,
        show B_bot.filter (a.1 < ·) = ∅ by
          ext y; simp only [mem_filter, notMem_empty, iff_false, not_and]
          exact fun hy ↦ not_lt_of_ge (hB_le y hy), empty_union]
  have hreg3_x : ∀ x ≤ u, (reducedDownFlushForb ν w' relNeed' (m - x)).filter (a.1 < ·) =
      (reducedDownFlushForb ν w T.relCountForCol (m - x)).filter (a.1 < ·) := fun x hxu ↦ by
    simpa [show u - (u - x) = x by omega] using hreg3 (u - x) (Nat.sub_le _ _)
  have hfit_all : ∀ j' : Fin m, relNeed' j' ≤
      (relColRowFinset ν w' (j'.1 + 1) \
        reducedDownFlushForb ν w' relNeed' (m - (j'.1 + 1))).card := fun j' ↦ by
    by_cases hjv : v < j'.1
    · obtain ⟨hsymm, hrcf⟩ := reducedColShift_fixed_of_outside hw a ha j' (Or.inr hjv)
      rw [show relNeed' j' = T.relCountForCol j' by dsimp [relNeed']; rw [hsymm],
        hrcf, hreg1 _ (by omega)]; exact T.relCountForCol_le_avail j'
    · by_cases hju : u < j'.1
      · let k := v - j'.1; have hk_lt : k < L := by dsimp [k, L]; omega
        obtain ⟨hsymm_eq, hrcf⟩ := reducedColShift_step_of_window hw a ha hk_lt
        have hj'_eq : (⟨v - k, by omega⟩ : Fin m) = j' := Fin.ext (by dsimp [k]; omega)
        rw [hj'_eq] at hsymm_eq
        rw [show j'.1 + 1 = v - k + 1 by dsimp [k]; omega, hrcf,
          show relNeed' j' = need ⟨k, hk_lt⟩ by dsimp [relNeed', need]; rw [hsymm_eq],
          show m - (v - k + 1) = d₀ + k by have := j'.isLt; dsimp [k, d₀]; omega,
          haft_sweep k hk_lt.le,
          hpool_eq ⟨k, hk_lt⟩ _ (blockSweepForb_mono N R need A_top F₀ (Nat.zero_le k))]
        exact haft_valid.1 ⟨k, hk_lt⟩ hk_lt
      · by_cases hj_eq_u : j'.1 = u
        · rw [(Fin.ext hj_eq_u : j' = ju),
            show relNeed' ju = d_star by dsimp [relNeed', d_star]; rw [hsymm_u],
            show ju.1 + 1 = u + 1 from rfl, hrcf_u1, show m - (u + 1) = d₀ + L by omega,
            haft_sweep L le_rfl,
            htop_sdiff _ (blockSweepForb_mono N R need A_top F₀ (Nat.zero_le L))]
          exact haft_valid.2
        · obtain ⟨hsymm, hrcf⟩ := reducedColShift_fixed_of_outside hw a ha j' (Or.inl (by omega))
          have hxu : j'.1 + 1 ≤ u := by omega
          have hrel_gt := relColRowFinset_gt_of_le_u hw a hxu
          have hsdiff_eq : relColRowFinset ν w (j'.1 + 1) \
              reducedDownFlushForb ν w' relNeed' (m - (j'.1 + 1)) =
              relColRowFinset ν w (j'.1 + 1) \
              reducedDownFlushForb ν w T.relCountForCol (m - (j'.1 + 1)) := by
            ext y; simp only [mem_sdiff]; refine and_congr_right fun hyr ↦ not_congr ?_
            have h := Finset.ext_iff.mp (hreg3_x (j'.1 + 1) hxu) y; simp only [mem_filter] at h
            exact ⟨fun h1 ↦ (h.mp ⟨h1, hrel_gt y hyr⟩).1, fun h2 ↦ (h.mpr ⟨h2, hrel_gt y hyr⟩).1⟩
          rw [show relNeed' j' = T.relCountForCol j' by dsimp [relNeed']; rw [hsymm],
            hrcf, hsdiff_eq]; exact T.relCountForCol_le_avail j'
  have hprof_forb : ∀ y : Fin (n + 1),
      y.1 ∈ reducedDownFlushForb ν w T.relCountForCol (m - leftProfile ν w y) ↔
        y.1 ∈ reducedDownFlushForb ν w' relNeed' (m - leftProfile ν w' y) := fun y ↦ by
    have hyn : y.1 ≤ n := Nat.lt_succ_iff.mp y.isLt
    by_cases hya : y.1 ≤ a.1
    · obtain ⟨huy, hyv⟩ := row_bounds_le hw a hya hyn
      rw [show (⟨y.1, Nat.lt_succ_of_le hyn⟩ : Fin (n + 1)) = y from Fin.ext rfl] at huy hyv
      rw [show leftProfile ν w' y = leftProfile ν w y + 1 by
        rw [leftProfile_update_sub_one hw a ha y, ite_eq_left hya]]
      rcases eq_or_lt_of_le huy with hy_eq_u | hu_lt_y
      · rw [← hy_eq_u, show m - u = d₀ + 1 + L by omega, show m - (u + 1) = d₀ + L by omega,
          hbef_sweep L le_rfl, haft_sweep L le_rfl]
        have hy_ns : y.1 ∈ N_star := by
          dsimp only [N_star, w', u]; rw [nonRelCand_upd_succ_u hw a ha, mem_filter]
          exact ⟨(mem_nonRelCand_iff hw).mpr ⟨hyn, hy_eq_u.symm⟩, hya⟩
        have hsdiff := Finset.ext_iff.mp hcomm_exit.1 y.1; simp only [mem_sdiff] at hsdiff
        exact ⟨fun h1 ↦ by_contra fun h2 ↦ (hsdiff.mpr ⟨hy_ns, h2⟩).2 h1,
          fun h2 ↦ by_contra fun h1 ↦ (hsdiff.mp ⟨hy_ns, h1⟩).2 h2⟩
      · let k := v - leftProfile ν w y; have hk_lt : k < L := by dsimp [k, L]; omega
        rw [show m - leftProfile ν w y = d₀ + 1 + k by dsimp [k, d₀]; omega,
          show m - (leftProfile ν w y + 1) = d₀ + k by dsimp [k, d₀]; omega,
          hbef_sweep k hk_lt.le, haft_sweep k hk_lt.le]
        have hforb_star := forbStep_botK_eq (s := A_top) hbef_valid.1
        have hvk_b : BlockSweepValid N R need A_top (F₀ ∪ botK A_top (d_star - 1)) k :=
          fun j hj ↦ by rw [← hforb_star]; exact hbef_valid.2 j (hj.trans hk_lt)
        have hF0 : F₀ = F₀ ∪ botK A_top 0 := by simp
        have hvk_a : BlockSweepValid N R need A_top (F₀ ∪ botK A_top 0) k := fun j hj ↦ by
          rw [← hF0]; exact haft_valid.1 j (hj.trans hk_lt)
        have hfb := blockSweepForb_filter_le_eq hN hR hA hF₀A hk_lt.le hvk_b
        have hfa := blockSweepForb_filter_le_eq hN hR hA hF₀A hk_lt.le hvk_a
        rw [← hforb_star] at hfb; rw [← hF0] at hfa
        have heq_f := Finset.ext_iff.mp (hfb.trans hfa.symm) y.1; simp only [mem_filter] at heq_f
        exact ⟨fun h1 ↦ (heq_f.mp ⟨h1, hya⟩).1, fun h2 ↦ (heq_f.mpr ⟨h2, hya⟩).1⟩
    · have hay : a.1 < y.1 := Nat.lt_of_not_ge hya
      rw [show leftProfile ν w' y = leftProfile ν w y by
        rw [leftProfile_update_sub_one hw a ha y, ite_eq_right hya]]
      have heq_f := Finset.ext_iff.mp (hreg3_x (leftProfile ν w y) (row_bounds_gt a hay hyn)) y.1
      simp only [mem_filter] at heq_f
      exact ⟨fun h1 ↦ (heq_f.mpr ⟨h1, hay⟩).1, fun h2 ↦ (heq_f.mp ⟨h2, hay⟩).1⟩
  have hcs_bef : ∀ i : Fin L, reducedDownFlushCol ν w T.relCountForCol ⟨v - i.1, by omega⟩ =
      blockColSlice (N i) (R i) A_top (need i)
        (blockSweepForb N R need A_top (F₀ ∪ forbStep (botK A_top d_star)) i.1) := fun i ↦ by
    let ji : Fin m := ⟨v - i.1 - 1, by have := i.isLt; omega⟩
    have hxf : (⟨v - i.1, by omega⟩ : Fin (m + 1)) = ⟨ji.1 + 1, Nat.succ_lt_succ ji.isLt⟩ :=
      Fin.ext (by dsimp [ji]; have := i.isLt; omega)
    have hsub : F₀ ⊆ blockSweepForb N R need A_top (F₀ ∪ forbStep (botK A_top d_star)) i.1 :=
      subset_union_left.trans (blockSweepForb_mono N R need A_top _ (Nat.zero_le i.1))
    rw [hxf, reducedDownFlushCol_pos ν w T.relCountForCol ji,
      show ji.1 + 1 = v - i.1 by dsimp [ji]; have := i.isLt; omega,
      show m - (v - i.1) = d₀ + 1 + i.1 by have := i.isLt; omega,
      hbef_sweep i.1 i.isLt.le, hpool_eq i _ hsub]; rfl
  have hcs_aft : ∀ i : Fin L, reducedDownFlushCol ν w' relNeed'
      ⟨v - i.1 + 1, by have := i.isLt; omega⟩ =
      blockColSlice (N i) (R i) A_top (need i) (blockSweepForb N R need A_top F₀ i.1) := fun i ↦ by
    let j_sh : Fin m := ⟨v - i.1, by omega⟩
    obtain ⟨hsymm_eq, hrcf⟩ := reducedColShift_step_of_window hw a ha i.isLt
    have hnr := (nonRelCand_window_le_and_shift hw a ha (x := v - i.1) (by have := i.isLt; omega)).2
    rw [show (⟨v - i.1 + 1, _⟩ : Fin (m + 1)) = ⟨j_sh.1 + 1, Nat.succ_lt_succ j_sh.isLt⟩ from rfl,
      reducedDownFlushCol_pos ν w' relNeed' j_sh, show j_sh.1 + 1 = v - i.1 + 1 from rfl,
      show m - (v - i.1 + 1) = d₀ + i.1 by have := i.isLt; omega,
      haft_sweep i.1 i.isLt.le, hnr, hrcf,
      hpool_eq i _ (blockSweepForb_mono N R need A_top F₀ (Nat.zero_le i.1)),
      show relNeed' j_sh = need i by dsimp [relNeed', need, j_sh]; rw [hsymm_eq]]; rfl
  have hstar_bef : reducedDownFlushCol ν w T.relCountForCol ⟨v + 1, Nat.lt_succ_of_le hvm⟩ =
      botK A_top d_star := by
    rw [show (⟨v + 1, Nat.lt_succ_of_le hvm⟩ : Fin (m + 1)) =
        ⟨jv.1 + 1, Nat.succ_lt_succ jv.isLt⟩ from rfl,
      reducedDownFlushCol_pos ν w T.relCountForCol jv]; dsimp only [jv]
    rw [nonRelCand_eq_empty_of_gt hw a (Nat.lt_succ_self v), empty_sdiff, empty_union,
      relColRowFinset_succ_prefixSum_checkNu hw a ha]
  have hstar_aft : reducedDownFlushCol ν w' relNeed' ⟨u + 1, by omega⟩ =
      blockColSlice N_star ∅ A_top d_star (blockSweepForb N R need A_top F₀ L) := by
    rw [show (⟨u + 1, _⟩ : Fin (m + 1)) = ⟨ju.1 + 1, Nat.succ_lt_succ ju.isLt⟩ from rfl,
      reducedDownFlushCol_pos ν w' relNeed' ju, show ju.1 + 1 = u + 1 from rfl,
      show m - (u + 1) = d₀ + L by omega, haft_sweep L le_rfl, hrcf_u1,
      htop_sdiff _ (blockSweepForb_mono N R need A_top F₀ (Nat.zero_le L)),
      show relNeed' ju = d_star by dsimp [relNeed', d_star]; rw [hsymm_u]]
    simp [blockColSlice_def, N_star]
  exact ⟨hbef_valid, hfit_all, hprof_forb, hcs_bef, hcs_aft, hstar_bef, hstar_aft⟩

/-- Single-unit decrement transition: when `1 ≤ w a` and `w' = Function.update w a (w a - 1)`,
every `T : WeightNuTree ν w hw` admits a unique `T' : WeightNuTree ν w' hw'` with
`T.reducedColCount = T'.reducedColCount`, and the non-relevant node heights of `T` and `T'`
coincide. -/
theorem existsUnique_reducedColCount_unitSub {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (T : WeightNuTree ν w hw) :
    let w' := Function.update w a (w a - 1)
    let hw' := hw.update_sub_one a
    (∃! T' : WeightNuTree ν w' hw', T.reducedColCount = T'.reducedColCount) ∧
      ∀ T' : WeightNuTree ν w' hw', T.reducedColCount = T'.reducedColCount →
        (T.nodes.filter (IsNonRelevantPoint ν w)).image Prod.snd =
          (T'.nodes.filter (IsNonRelevantPoint ν w')).image Prod.snd ∧
        ∀ y : Fin (n + 1),
          (leftProfile ν w y, y.1) ∈ T.nodes ↔ (leftProfile ν w' y, y.1) ∈ T'.nodes := by
  intro w' hw'
  let relNeed' : Fin (NuPath.eastCount ν) → ℕ :=
    fun j' ↦ T.relCountForCol ((reducedColShiftEquiv hw a ha).symm j')
  obtain ⟨_, hfit_all, hprof_forb, _, _, _, _⟩ := unitDecrement_master hw a ha T
  obtain ⟨T₀, _, hrel₀⟩ := exists_weightNuTree_of_reducedDownFlush_fit hw' relNeed'
    (fun _ ↦ T.relCountForCol_pos _) hfit_all
  have hrc₀ : T.reducedColCount = T₀.reducedColCount := funext fun i ↦ by
    have h1 := T.relCountForCol_eq_reducedColCount (reducedColOrder ν w i)
    have h2 := T₀.relCountForCol_eq_reducedColCount (reducedColOrder ν w' i)
    rw [Equiv.symm_apply_apply] at h1 h2
    rw [hrel₀, show reducedColOrder ν w' i = reducedColShiftEquiv hw a ha (reducedColOrder ν w i)
      from reducedColOrder_update_sub_one hw a ha i] at h2
    dsimp [relNeed'] at h2; rw [Equiv.symm_apply_apply] at h2; omega
  have hprof₀ : ∀ y : Fin (n + 1),
      (leftProfile ν w y, y.1) ∈ T.nodes ↔ (leftProfile ν w' y, y.1) ∈ T₀.nodes := fun y ↦ by
    rw [T.mem_leftProfile_iff_notMem_forb y, T₀.mem_leftProfile_iff_notMem_forb y, hrel₀]
    exact not_congr (hprof_forb y)
  refine ⟨⟨T₀, hrc₀, fun T' hrc' ↦
    WeightNuTree.reducedColCount_injective hw' (hrc'.symm.trans hrc₀)⟩, fun T' hrc' ↦ ?_⟩
  rw [WeightNuTree.reducedColCount_injective hw' (hrc'.symm.trans hrc₀)]
  exact ⟨(T.nonRelevantHeights_eq_iff T₀).mpr hprof₀, hprof₀⟩

/-- Explicit red-path height-shift theorem for `w' = Function.update w a (w a - 1)` across
`[u + 1, v + 1]`: both `T` and `T'` occupy the same rows `A_red` above `a.1`, column `v + 1` of
`T` moves to `A_red \ botK A_red S_tot` in column `u + 1` of `T'`, non-overflowing columns shift
right unchanged, and overflowing columns shift their `> a.1` slice down by `d_star - 1`. -/
theorem unitDecrement_reduced_redPath_shift {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (T : WeightNuTree ν w hw)
    (T' : WeightNuTree ν (Function.update w a (w a - 1)) (hw.update_sub_one a))
    (hrc : T.reducedColCount = T'.reducedColCount) :
    let u := leftProfile ν w a.castSucc
    let v := TauCeti.prefixSum (a.1 + 1) (checkNu ν w)
    let L := v - u
    let F₀ := reducedDownFlushForb ν w T.relCountForCol (NuPath.eastCount ν - (v + 1))
    let F_bot := F₀.filter (· ≤ a.1)
    let A_top := Finset.Icc (a.1 + 1) n \ F₀
    let N : Fin L → Finset ℕ := fun i ↦
      (Finset.Icc 0 n).filter fun y ↦ IsNonRelevantPoint ν w (v - i.1, y)
    let R : Fin L → Finset ℕ := fun i ↦ (relColRowFinset ν w (v - i.1)).filter (· ≤ a.1)
    let need : Fin L → ℕ := fun i ↦ T.relCountForCol
      ⟨v - i.1 - 1, by have := prefixSum_checkNu_add_one_le_eastCount hw a ha; omega⟩
    let S_tot := blockPrefixLoss N R need F_bot L
    let d_star := T.relCountForCol ⟨v, prefixSum_checkNu_add_one_le_eastCount hw a ha⟩
    let A_red := botK A_top (d_star + S_tot)
    let colSlice {w₀} {hw₀ : IsIncrementVec ν w₀} (S : WeightNuTree ν w₀ hw₀) (x : ℕ) :=
      (S.nodes.filter fun p ↦ p.1 = x).image Prod.snd
    (∀ i : Fin L, need i ≤ (blockAvailRel N R need F_bot i).card →
      colSlice T (v - i.1) = colSlice T' (v - i.1 + 1)) ∧
    (∀ i : Fin L, (blockAvailRel N R need F_bot i).card < need i →
      (colSlice T (v - i.1)).filter (a.1 < ·) =
        botK (A_red \ botK A_red ((d_star - 1) + blockPrefixLoss N R need F_bot i.1))
          (blockOvf N R need F_bot i) ∧
      (colSlice T' (v - i.1 + 1)).filter (a.1 < ·) =
        botK (A_red \ botK A_red (blockPrefixLoss N R need F_bot i.1))
          (blockOvf N R need F_bot i)) ∧
    (colSlice T (v + 1) = botK A_red d_star ∧
      (colSlice T' (u + 1)).filter (a.1 < ·) = A_red \ botK A_red S_tot) ∧
    (colSlice T (v + 1) ∪ (Finset.univ.biUnion fun i : Fin L ↦
        (colSlice T (v - i.1)).filter (a.1 < ·)) = A_red ∧
      (Finset.univ.biUnion fun i : Fin L ↦
        (colSlice T' (v - i.1 + 1)).filter (a.1 < ·)) ∪
        (colSlice T' (u + 1)).filter (a.1 < ·) = A_red) := by
  intro u v L F₀ F_bot A_top N R need S_tot d_star A_red colSlice
  let w' := Function.update w a (w a - 1)
  have huv : u ≤ v := by
    simpa only [Fin.val_castSucc] using leftProfile_le_prefixSum_checkNu hw a.castSucc
  have hvm : v + 1 ≤ NuPath.eastCount ν := prefixSum_checkNu_add_one_le_eastCount hw a ha
  have hrel' : T'.relCountForCol =
      fun j' ↦ T.relCountForCol ((reducedColShiftEquiv hw a ha).symm j') := funext fun j' ↦ by
    rw [T'.relCountForCol_eq_reducedColCount, ← hrc,
      T.relCountForCol_eq_reducedColCount ((reducedColShiftEquiv hw a ha).symm j')]
    congr 2; have h := reducedColOrder_symm_reducedColShiftEquiv hw a ha
      ((reducedColShiftEquiv hw a ha).symm j')
    rwa [Equiv.apply_symm_apply] at h
  obtain ⟨hbef_valid, _, _, hcs_bef, hcs_aft, hstar_bef, hstar_aft⟩ :=
    unitDecrement_master hw a ha T
  have hN : ∀ i, ∀ y ∈ N i, y ≤ a.1 := fun i ↦
    (nonRelCand_window_le_and_shift hw a ha (x := v - i.1) (by have := i.isLt; omega)).1
  have hR : ∀ i, ∀ y ∈ R i, y ≤ a.1 := fun _ _ hy ↦ (mem_filter.mp hy).2
  have hN_star : ∀ y ∈ nonRelCand ν w' (u + 1), y ≤ a.1 := fun y hy ↦ by
    dsimp only [w', u] at hy; rw [nonRelCand_upd_succ_u hw a ha] at hy; exact (mem_filter.mp hy).2
  have hA : ∀ y ∈ A_top, a.1 < y := fun y hy ↦ (mem_Icc.mp (mem_sdiff.mp hy).1).1
  have hred := blockCommutation_redPath_shift hN hR hN_star hA disjoint_sdiff_self_right
    (T.relCountForCol_pos _) hbef_valid
  dsimp only at hred
  have h1 : ∀ i : Fin L, colSlice T (v - i.1) = blockColSlice (N i) (R i) A_top (need i)
      (blockSweepForb N R need A_top (F₀ ∪ forbStep (botK A_top d_star)) i.1) := fun i ↦
    (reducedDownFlushCol_eq_of_tree T ⟨v - i.1, by omega⟩).symm.trans (hcs_bef i)
  have h2 : ∀ i : Fin L, colSlice T' (v - i.1 + 1) =
      blockColSlice (N i) (R i) A_top (need i) (blockSweepForb N R need A_top F₀ i.1) := fun i ↦ by
    have hc := (reducedDownFlushCol_eq_of_tree T' ⟨v - i.1 + 1, by have := i.isLt; omega⟩).symm
    dsimp only [colSlice]; rw [hc, hrel']; exact hcs_aft i
  have h3 : colSlice T (v + 1) = botK A_top d_star :=
    (reducedDownFlushCol_eq_of_tree T ⟨v + 1, Nat.lt_succ_of_le hvm⟩).symm.trans hstar_bef
  have h4 : colSlice T' (u + 1) = blockColSlice (nonRelCand ν w' (u + 1)) ∅ A_top d_star
      (blockSweepForb N R need A_top F₀ L) := by
    have hc := (reducedDownFlushCol_eq_of_tree T' ⟨u + 1, by omega⟩).symm
    dsimp only [colSlice]; rw [hc, hrel']; exact hstar_aft
  simp_rw [h1, h2, h3, h4]; exact hred

private lemma exists_surjective_of_exists_reducedColCount {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w₁ w₂ : Fin n → ℕ} (hw₁ : IsIncrementVec ν w₁) (hw₂ : IsIncrementVec ν w₂)
    (hex : ∀ S : WeightNuTree ν w₁ hw₁,
      ∃ S' : WeightNuTree ν w₂ hw₂, S.reducedColCount = S'.reducedColCount)
    (T₂ : WeightNuTree ν w₂ hw₂) :
    ∃ T₁ : WeightNuTree ν w₁ hw₁, T₁.reducedColCount = T₂.reducedColCount := by
  let f : WeightNuTree ν w₁ hw₁ → WeightNuTree ν w₂ hw₂ := fun S ↦
    ⟨sliceNodes (reducedDownFlushCol ν w₂
        fun x ↦ S.reducedColCount ((reducedColOrder ν w₂).symm x) + 1), by
      obtain ⟨S', hrc'⟩ := hex S
      have hrel : S'.relCountForCol = _ := funext fun x ↦ by
        rw [S'.relCountForCol_eq_reducedColCount, ← hrc']
      rw [← hrel, sliceNodes_reducedDownFlushCol_of_tree]; exact S'.isMaximal⟩
  have hf_rc : ∀ S, (f S).reducedColCount = S.reducedColCount := fun S ↦ by
    obtain ⟨S', hrc'⟩ := hex S
    have heq : f S = S' := WeightNuTree.ext (by
      change sliceNodes _ = S'.nodes
      have hrel : S'.relCountForCol = _ := funext fun x ↦ by
        rw [S'.relCountForCol_eq_reducedColCount, ← hrc']
      rw [← hrel, sliceNodes_reducedDownFlushCol_of_tree])
    rw [heq, hrc']
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun A B h ↦ WeightNuTree.reducedColCount_injective hw₁ (by rw [← hf_rc A, ← hf_rc B, h]),
     (Fintype.card_congr (WeightNuTree.rightFlushEquiv hw₁)).symm.trans
       (Fintype.card_congr (WeightNuTree.rightFlushEquiv hw₂))⟩
  obtain ⟨T₁, rfl⟩ := hbij.2 T₂; exact ⟨T₁, (hf_rc T₁).symm⟩

/-- Single-unit increment transition: when `w' = Function.update w a (w a + 1)` is valid,
every `T : WeightNuTree ν w hw` admits a unique `T' : WeightNuTree ν w' hw'` preserving
`reducedColCount` and non-relevant node heights. -/
theorem existsUnique_reducedColCount_unitAdd {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (a : Fin n)
    (hw'_eq : w' = Function.update w a (w a + 1)) (T : WeightNuTree ν w hw) :
    (∃! T' : WeightNuTree ν w' hw', T.reducedColCount = T'.reducedColCount) ∧
      ∀ T' : WeightNuTree ν w' hw', T.reducedColCount = T'.reducedColCount →
        (T.nodes.filter (IsNonRelevantPoint ν w)).image Prod.snd =
          (T'.nodes.filter (IsNonRelevantPoint ν w')).image Prod.snd ∧
        ∀ y : Fin (n + 1),
          (leftProfile ν w y, y.1) ∈ T.nodes ↔ (leftProfile ν w' y, y.1) ∈ T'.nodes := by
  have ha' : 1 ≤ w' a := by rw [hw'_eq, Function.update_self]; omega
  have hw_back : Function.update w' a (w' a - 1) = w := funext fun i ↦ by
    rw [hw'_eq]; exact if h : i = a then by subst h; simp else by simp [h]
  subst hw_back
  have hsub_irrel : hw = hw'.update_sub_one a := Subsingleton.elim _ _; subst hsub_irrel
  obtain ⟨T₀, hrc₀⟩ := exists_surjective_of_exists_reducedColCount hw' (hw'.update_sub_one a)
    (fun S ↦ let ⟨⟨S', hS', _⟩, _⟩ := existsUnique_reducedColCount_unitSub hw' a ha' S; ⟨S', hS'⟩) T
  refine ⟨⟨T₀, hrc₀.symm, fun T' hrc' ↦
    WeightNuTree.reducedColCount_injective hw' (hrc'.symm.trans hrc₀.symm)⟩, fun T' hrc' ↦ ?_⟩
  obtain ⟨hnr, hprof⟩ := (existsUnique_reducedColCount_unitSub hw' a ha' T').2 T hrc'.symm
  exact ⟨hnr.symm, fun y ↦ (hprof y).symm⟩

/-- Combined $\pm 1$ step theorem: adding or subtracting `1` at `a : Fin n` gives a unique
`T' : WeightNuTree ν w' hw'` preserving `reducedColCount` and non-relevant node heights. -/
theorem existsUnique_reducedColCount_unitStep {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (hstep : ∃ a : Fin n,
      (1 ≤ w a ∧ w' = Function.update w a (w a - 1)) ∨ w' = Function.update w a (w a + 1))
    (T : WeightNuTree ν w hw) :
    (∃! T' : WeightNuTree ν w' hw', T.reducedColCount = T'.reducedColCount) ∧
      ∀ T' : WeightNuTree ν w' hw', T.reducedColCount = T'.reducedColCount →
        (T.nodes.filter (IsNonRelevantPoint ν w)).image Prod.snd =
          (T'.nodes.filter (IsNonRelevantPoint ν w')).image Prod.snd ∧
        ∀ y : Fin (n + 1),
          (leftProfile ν w y, y.1) ∈ T.nodes ↔ (leftProfile ν w' y, y.1) ∈ T'.nodes := by
  rcases hstep with ⟨a, ⟨ha, rfl⟩ | hw'_eq⟩
  · have hirr : hw' = hw.update_sub_one a := Subsingleton.elim _ _; subst hirr
    exact existsUnique_reducedColCount_unitSub hw a ha T
  · exact existsUnique_reducedColCount_unitAdd hw hw' a hw'_eq T

end UnitStepSmallChange

/-! ### Reduced Vertical Flushing Across Arbitrary Increment Vectors -/

section ReducedVerticalFlushing

private lemma exists_reducedColCount_eq_zero {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (T : WeightNuTree ν w hw) :
    ∃ T₀ : WeightNuTree ν 0 (IsIncrementVec.zero ν),
      T.reducedColCount = T₀.reducedColCount ∧
        (T.nodes.filter (IsNonRelevantPoint ν w)).image Prod.snd =
          (T₀.nodes.filter (IsNonRelevantPoint ν 0)).image Prod.snd := by
  suffices ∀ (S : ℕ) {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (T : WeightNuTree ν w hw),
      ∑ i : Fin n, w i = S → ∃ T₀ : WeightNuTree ν 0 (IsIncrementVec.zero ν),
        T.reducedColCount = T₀.reducedColCount ∧
          (T.nodes.filter (IsNonRelevantPoint ν w)).image Prod.snd =
            (T₀.nodes.filter (IsNonRelevantPoint ν 0)).image Prod.snd from
    this (∑ i : Fin n, w i) hw T rfl
  intro S; induction S with
  | zero =>
    intro w hw T hsum
    have hw0 : w = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp hsum) i (mem_univ i)
    subst hw0; have hirr : hw = IsIncrementVec.zero ν := Subsingleton.elim _ _; subst hirr
    exact ⟨T, rfl, rfl⟩
  | succ S ih =>
    intro w hw T hsum
    have hex : ∃ a : Fin n, 1 ≤ w a := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ i : Fin n, w i = 0 := Finset.sum_eq_zero fun i _ ↦ by have := hnone i; omega
      omega
    rcases hex with ⟨a, ha⟩
    obtain ⟨⟨T₁, hrc₁, _⟩, hprops₁⟩ := existsUnique_reducedColCount_unitSub hw a ha T
    have hsum₁ : ∑ i : Fin n, Function.update w a (w a - 1) i = S := by
      have hterm : ∀ i : Fin n, Function.update w a (w a - 1) i + (if i = a then 1 else 0) = w i :=
        fun i ↦ if h : i = a then by subst h; simp; omega else by simp [h]
      have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = univ) fun i _ ↦ hterm i
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (mem_univ a), hsum] at hs; omega
    obtain ⟨T₀, hrc₀, hnr₀⟩ := ih (hw.update_sub_one a) T₁ hsum₁
    exact ⟨T₀, hrc₁.trans hrc₀, (hprops₁ T₁ hrc₁).1.trans hnr₀⟩

/-- For any two increment vectors `w` and `w'` and every `T : WeightNuTree ν w hw`, there is a
unique `T' : WeightNuTree ν w' hw'` with `T.reducedColCount = T'.reducedColCount`, and the
heights of their non-relevant nodes coincide. -/
theorem WeightNuTree.existsUnique_reducedColCount_eq {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (T : WeightNuTree ν w hw) :
    (∃! T' : WeightNuTree ν w' hw', T.reducedColCount = T'.reducedColCount) ∧
      ∀ T' : WeightNuTree ν w' hw', T.reducedColCount = T'.reducedColCount →
        (T.nodes.filter (IsNonRelevantPoint ν w)).image Prod.snd =
          (T'.nodes.filter (IsNonRelevantPoint ν w')).image Prod.snd ∧
        ∀ y : Fin (n + 1),
          (leftProfile ν w y, y.1) ∈ T.nodes ↔ (leftProfile ν w' y, y.1) ∈ T'.nodes := by
  obtain ⟨T₀, hrc₀, hnr₀⟩ := exists_reducedColCount_eq_zero hw T
  obtain ⟨T₀', hrc₀'⟩ := exists_surjective_of_exists_reducedColCount hw' (IsIncrementVec.zero ν)
    (fun S ↦ let ⟨S₀, hS₀, _⟩ := exists_reducedColCount_eq_zero hw' S; ⟨S₀, hS₀⟩) T₀
  have hrc_match : T.reducedColCount = T₀'.reducedColCount := hrc₀.trans hrc₀'.symm
  refine ⟨⟨T₀', hrc_match, fun T' hrc' ↦
    WeightNuTree.reducedColCount_injective hw' (hrc'.symm.trans hrc_match)⟩, fun T' hrc' ↦ ?_⟩
  obtain ⟨S₀, hrc_S₀, hnr_S₀⟩ := exists_reducedColCount_eq_zero hw' T'
  have hS₀_eq : S₀ = T₀ := WeightNuTree.reducedColCount_injective (IsIncrementVec.zero ν)
    (hrc_S₀.symm.trans (hrc'.symm.trans hrc₀))
  subst hS₀_eq; have hnr_eq := hnr₀.trans hnr_S₀.symm
  exact ⟨hnr_eq, (T.nonRelevantHeights_eq_iff T').mp hnr_eq⟩

/-- Computable vertical flushing map $\mathrm{vflushing}_\delta^{\delta'}$ sending a
$(\delta, \nu)$-tree `T` to the unique $(\delta', \nu)$-tree reconstructed by `reducedDownFlushCol`
from `T.reducedColCount`. -/
def verticalFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (T : WeightNuTree ν w hw) :
    WeightNuTree ν w' hw' where
  nodes := sliceNodes (reducedDownFlushCol ν w'
    fun x ↦ T.reducedColCount ((reducedColOrder ν w').symm x) + 1)
  isMaximal := by
    obtain ⟨⟨T', hrc', _⟩, _⟩ := WeightNuTree.existsUnique_reducedColCount_eq hw hw' T
    have hrel : T'.relCountForCol =
        fun x ↦ T.reducedColCount ((reducedColOrder ν w').symm x) + 1 :=
      funext fun x ↦ by rw [T'.relCountForCol_eq_reducedColCount, ← hrc']
    rw [← hrel, sliceNodes_reducedDownFlushCol_of_tree]; exact T'.isMaximal

/-- Node set of `verticalFlush hw hw' T` via `sliceNodes (reducedDownFlushCol ...)`. -/
theorem nodes_verticalFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (T : WeightNuTree ν w hw) :
    (verticalFlush hw hw' T).nodes = sliceNodes (reducedDownFlushCol ν w'
      fun x ↦ T.reducedColCount ((reducedColOrder ν w').symm x) + 1) := rfl

/-- `verticalFlush hw hw' T` preserves the reduced column vector `T.reducedColCount`. -/
@[simp, grind =] theorem reducedColCount_verticalFlush {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (T : WeightNuTree ν w hw) : (verticalFlush hw hw' T).reducedColCount = T.reducedColCount := by
  obtain ⟨⟨T', hrc', _⟩, _⟩ := WeightNuTree.existsUnique_reducedColCount_eq hw hw' T
  have heq : verticalFlush hw hw' T = T' := WeightNuTree.ext (by
    rw [nodes_verticalFlush]
    have hrel : T'.relCountForCol = _ := funext fun x ↦ by
      rw [T'.relCountForCol_eq_reducedColCount, ← hrc']
    rw [← hrel, sliceNodes_reducedDownFlushCol_of_tree])
  rw [heq, hrc']

/-- Characterization of `verticalFlush`: `verticalFlush hw hw' T = T'` iff
`T.reducedColCount = T'.reducedColCount`. -/
theorem verticalFlush_eq_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (T : WeightNuTree ν w hw) (T' : WeightNuTree ν w' hw') :
    verticalFlush hw hw' T = T' ↔ T.reducedColCount = T'.reducedColCount :=
  ⟨fun h ↦ h ▸ (reducedColCount_verticalFlush hw hw' T).symm, fun h ↦
    WeightNuTree.reducedColCount_injective hw' ((reducedColCount_verticalFlush hw hw' T).trans h)⟩

@[simp, grind =] theorem verticalFlush_self {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (T : WeightNuTree ν w hw) :
    verticalFlush hw hw T = T := (verticalFlush_eq_iff hw hw T T).mpr rfl

@[simp, grind =] theorem verticalFlush_verticalFlush {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w₁ w₂ w₃ : Fin n → ℕ} (hw₁ : IsIncrementVec ν w₁) (hw₂ : IsIncrementVec ν w₂)
    (hw₃ : IsIncrementVec ν w₃) (T : WeightNuTree ν w₁ hw₁) :
    verticalFlush hw₂ hw₃ (verticalFlush hw₁ hw₂ T) = verticalFlush hw₁ hw₃ T :=
  WeightNuTree.reducedColCount_injective hw₃ (by simp)

/-- Canonical reduced vertical flushing bijection $\mathrm{vflushing}_\delta^{\delta'}$ between
`WeightNuTree ν w hw` and `WeightNuTree ν w' hw'` preserving `reducedColCount`. -/
def verticalFlushEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') :
    WeightNuTree ν w hw ≃ WeightNuTree ν w' hw' where
  toFun := verticalFlush hw hw'
  invFun := verticalFlush hw' hw
  left_inv T := by simp
  right_inv T' := by simp

@[simp, grind =] theorem verticalFlushEquiv_apply {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (T : WeightNuTree ν w hw) : verticalFlushEquiv hw hw' T = verticalFlush hw hw' T := rfl

@[simp, grind =] theorem verticalFlushEquiv_symm {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') :
    (verticalFlushEquiv hw hw').symm = verticalFlushEquiv hw' hw := rfl

@[simp, grind =] theorem verticalFlushEquiv_refl {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) :
    verticalFlushEquiv hw hw = Equiv.refl (WeightNuTree ν w hw) := by ext T; simp

theorem verticalFlushEquiv_trans {n : ℕ} {ν : Fin (n + 1) → ℕ} {w₁ w₂ w₃ : Fin n → ℕ}
    (hw₁ : IsIncrementVec ν w₁) (hw₂ : IsIncrementVec ν w₂) (hw₃ : IsIncrementVec ν w₃) :
    (verticalFlushEquiv hw₁ hw₂).trans (verticalFlushEquiv hw₂ hw₃) =
      verticalFlushEquiv hw₁ hw₃ := by ext T; simp

@[grind =] theorem reducedColCount_verticalFlushEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (T : WeightNuTree ν w hw) :
    (verticalFlushEquiv hw hw' T).reducedColCount = T.reducedColCount :=
  reducedColCount_verticalFlush hw hw' T

/-- Characterization of `verticalFlushEquiv`: `verticalFlushEquiv hw hw' T = T'` iff
`T.reducedColCount = T'.reducedColCount`. -/
theorem verticalFlushEquiv_eq_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (T : WeightNuTree ν w hw) (T' : WeightNuTree ν w' hw') :
    verticalFlushEquiv hw hw' T = T' ↔ T.reducedColCount = T'.reducedColCount :=
  verticalFlush_eq_iff hw hw' T T'

/-- `verticalFlushEquiv` preserves the set of heights of non-relevant nodes. -/
theorem nonRelevantHeights_verticalFlushEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (T : WeightNuTree ν w hw) :
    ((verticalFlushEquiv hw hw' T).nodes.filter (IsNonRelevantPoint ν w')).image Prod.snd =
      (T.nodes.filter (IsNonRelevantPoint ν w)).image Prod.snd :=
  ((WeightNuTree.existsUnique_reducedColCount_eq hw hw' T).2 (verticalFlushEquiv hw hw' T)
    (reducedColCount_verticalFlushEquiv hw hw' T).symm).1.symm

/-- `verticalFlushEquiv` preserves row-wise left-boundary membership `(leftProfile ν w y, y.1)`. -/
theorem mem_leftProfile_verticalFlushEquiv_iff {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (T : WeightNuTree ν w hw) (y : Fin (n + 1)) :
    (leftProfile ν w' y, y.1) ∈ (verticalFlushEquiv hw hw' T).nodes ↔
      (leftProfile ν w y, y.1) ∈ T.nodes :=
  (((WeightNuTree.existsUnique_reducedColCount_eq hw hw' T).2 (verticalFlushEquiv hw hw' T)
    (reducedColCount_verticalFlushEquiv hw hw' T).symm).2 y).symm

end ReducedVerticalFlushing

/-! ### Characterization of Reduced Column Vectors -/

section ReducedColumnCharacterization

private lemma prefixSum_congr_lt {m₁ m₂ k : ℕ} {f : Fin m₁ → ℕ} {g : Fin m₂ → ℕ}
    (hk₁ : k ≤ m₁) (hk₂ : k ≤ m₂)
    (hfg : ∀ t (ht : t < k), f ⟨t, lt_of_lt_of_le ht hk₁⟩ = g ⟨t, lt_of_lt_of_le ht hk₂⟩) :
    TauCeti.prefixSum k f = TauCeti.prefixSum k g := by
  rw [TauCeti.prefixSum_eq_sum_castLE hk₁, TauCeti.prefixSum_eq_sum_castLE hk₂]
  exact Finset.sum_congr rfl fun j _ ↦ hfg j.1 j.isLt

/-- Prefix sums of `T.reducedColCount` are dominated by prefix sums of `reverseNuPath ν` for every
`T : WeightNuTree ν w hw`. -/
theorem WeightNuTree.prefixSum_reducedColCount_le {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw)
    (j : Fin (NuPath.eastCount ν)) :
    TauCeti.prefixSum (j.1 + 1) T.reducedColCount ≤
      TauCeti.prefixSum (j.1 + 1) (reverseNuPath ν) := by
  let T_max := verticalFlushEquiv hw (IsIncrementVec.max ν) T
  have hm := eastCount_checkNu (IsIncrementVec.max ν)
  let j' : Fin ((∑ r : Fin (n + 1), checkNu ν (fun i ↦ ν i.succ) r) + 1) :=
    ⟨j.1, by rw [← NuPath.eastCount_def, hm]; exact Nat.lt_succ_of_lt j.isLt⟩
  have hpref : TauCeti.prefixSum (j.1 + 1) T_max.reducedColCount =
      TauCeti.prefixSum (j'.1 + 1) T_max.toNuTree.reverseTree.rowCount :=
    prefixSum_congr_lt (Nat.succ_le_of_lt j.isLt) (Nat.succ_le_of_lt j'.isLt) fun t ht ↦
      T_max.reducedColCount_max ⟨t, lt_of_lt_of_le ht j.isLt⟩
  have hle := NuTree.rowSteps_leftFlush T_max.toNuTree.reverseTree ▸
    T_max.toNuTree.reverseTree.leftFlush.prefixSum_le j'
  rw [← reducedColCount_verticalFlushEquiv hw (IsIncrementVec.max ν) T, hpref]
  exact hle.trans_eq (by dsimp [j']; rw [checkNu_max])

/-- Embeds a classical `NuTree ν` into `WeightNuTree ν (fun i ↦ ν i.succ) (IsIncrementVec.max ν)`.
-/
def WeightNuTree.ofNuTreeMax {n : ℕ} {ν : Fin (n + 1) → ℕ} (S : NuTree ν) :
    WeightNuTree ν (fun i ↦ ν i.succ) (IsIncrementVec.max ν) where
  nodes := S.nodes
  isMaximal := by
    let S' : NuTree (checkNu ν (fun i ↦ ν i.succ)) :=
      ⟨S.nodes, by rw [checkNu_max]; exact S.isMaximal⟩
    exact NuTree.isMaximalCompatible_weightFerrersFinset (T := S') fun p hp ↦
      Papers.arxiv_2305_02250.mem_weightFerrersFinset.mpr ((isWeightFerrersPoint_max ν p).mpr
        (Combinatorics.mem_ferrersFinset.mp (S.mem_ferrersFinset hp)))

private lemma reducedColCount_ofNuTreeMax {n : ℕ} {ν : Fin (n + 1) → ℕ} (S : NuTree ν)
    (i : Fin (NuPath.eastCount ν)) :
    (WeightNuTree.ofNuTreeMax S).reducedColCount i =
      S.reverseTree.rowCount (Fin.cast (congrArg (· + 1) (NuPath.eastCount_def ν)) i.castSucc) := by
  have hcol : (WeightNuTree.ofNuTreeMax S).reducedColFinset i = S.colFinset i.castSucc := by
    ext p; rw [WeightNuTree.mem_reducedColFinset, NuTree.colFinset_def, mem_filter,
      reducedColOrder_max, Fin.val_rev, Fin.val_castSucc]
    have hi := i.isLt
    rw [show (NuPath.eastCount ν - (i.1 + 1)) + 1 = NuPath.eastCount ν - i.1 by omega]
    exact ⟨fun ⟨hp, h1, _⟩ ↦ ⟨hp, h1⟩, fun ⟨hp, h1⟩ ↦ ⟨hp, h1, (isRelevantPoint_max ν p).mpr
      ⟨Combinatorics.mem_ferrersFinset.mp (S.mem_ferrersFinset hp), by omega⟩⟩⟩
  rw [WeightNuTree.reducedColCount_def, hcol, ← NuTree.colCount_def,
    ← (NuTree.row_reverseTree_eq_col S i.castSucc).2]

/-- Row-step vector of the reversed tree extending `c : Fin (NuPath.eastCount ν) → ℕ` with top-row
complement `n - ∑ i, c i`. -/
def revRowVecOfReduced {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (c : Fin (NuPath.eastCount ν) → ℕ) (t : Fin ((∑ r : Fin (n + 1), ν r) + 1)) : ℕ :=
  if ht : t.1 < NuPath.eastCount ν then c ⟨t.1, ht⟩ else n - ∑ i : Fin (NuPath.eastCount ν), c i

/-- Prefix dominance by `reverseNuPath ν` and total-sum identity for `revRowVecOfReduced ν c`. -/
theorem revRowVecOfReduced_valid {n : ℕ} (ν : Fin (n + 1) → ℕ) {c : Fin (NuPath.eastCount ν) → ℕ}
    (hc : ∀ j : Fin (NuPath.eastCount ν),
      TauCeti.prefixSum (j.1 + 1) c ≤ TauCeti.prefixSum (j.1 + 1) (reverseNuPath ν)) :
    (∀ t : Fin ((∑ r : Fin (n + 1), ν r) + 1),
      TauCeti.prefixSum (t.1 + 1) (revRowVecOfReduced ν c) ≤
        TauCeti.prefixSum (t.1 + 1) (reverseNuPath ν)) ∧
      ∑ t : Fin ((∑ r : Fin (n + 1), ν r) + 1), revRowVecOfReduced ν c t =
        ∑ t : Fin ((∑ r : Fin (n + 1), ν r) + 1), reverseNuPath ν t := by
  have hm : NuPath.eastCount ν = ∑ r : Fin (n + 1), ν r := NuPath.eastCount_def ν
  have hsum_le : ∑ i : Fin (NuPath.eastCount ν), c i ≤ n := by
    by_cases hm0 : NuPath.eastCount ν = 0
    · rw [Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)]; exact Nat.zero_le n
    · let jl : Fin (NuPath.eastCount ν) := ⟨NuPath.eastCount ν - 1, by omega⟩
      have hps_c : TauCeti.prefixSum (jl.1 + 1) c = ∑ i, c i := by
        rw [show jl.1 + 1 = NuPath.eastCount ν by dsimp [jl]; omega]
        exact TauCeti.prefixSum_of_le le_rfl c
      have hps_rev : TauCeti.prefixSum (jl.1 + 1) (reverseNuPath ν) ≤ n :=
        (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (by dsimp [jl]; omega)).trans_eq
          ((TauCeti.prefixSum_of_le le_rfl _).trans (sum_reverseNuPath ν))
      exact hps_c ▸ (hc jl).trans hps_rev
  have hsum_eq : ∑ t : Fin ((∑ r : Fin (n + 1), ν r) + 1), revRowVecOfReduced ν c t = n := by
    rw [Fin.sum_univ_castSucc]
    have hinit : ∑ t : Fin (∑ r : Fin (n + 1), ν r), revRowVecOfReduced ν c t.castSucc =
        ∑ i : Fin (NuPath.eastCount ν), c i :=
      Fintype.sum_equiv (finCongr hm.symm) _ _ fun t ↦ by
        simp [revRowVecOfReduced, dite_eq_left (hm.symm ▸ t.isLt : t.1 < NuPath.eastCount ν)]; rfl
    rw [hinit, show revRowVecOfReduced ν c (Fin.last _) = n - ∑ i, c i by
      simp [revRowVecOfReduced, hm]]; omega
  refine ⟨fun t ↦ ?_, hsum_eq.trans (sum_reverseNuPath ν).symm⟩
  by_cases ht : t.1 < NuPath.eastCount ν
  · rw [prefixSum_congr_lt (f := revRowVecOfReduced ν c) (g := c) (Nat.succ_le_of_lt t.isLt)
      (Nat.succ_le_of_lt ht) fun k hk ↦ by simp [revRowVecOfReduced, lt_of_lt_of_le hk ht]]
    exact hc ⟨t.1, ht⟩
  · rw [show t.1 + 1 = (∑ r : Fin (n + 1), ν r) + 1 by have := t.isLt; omega,
      TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl, hsum_eq, sum_reverseNuPath ν]

/-- Computable equivalence between `WeightNuTree ν w hw` and reduced column vectors
`c : Fin (NuPath.eastCount ν) → ℕ` satisfying prefix-sum dominance by `reverseNuPath ν`. -/
def WeightNuTree.reducedColCountEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    WeightNuTree ν w hw ≃ { c : Fin (NuPath.eastCount ν) → ℕ //
      ∀ j : Fin (NuPath.eastCount ν),
        TauCeti.prefixSum (j.1 + 1) c ≤ TauCeti.prefixSum (j.1 + 1) (reverseNuPath ν) } where
  toFun T := ⟨T.reducedColCount, T.prefixSum_reducedColCount_le⟩
  invFun c :=
    let μ_rev : NuPath (reverseNuPath ν) :=
      ⟨revRowVecOfReduced ν c.1, (revRowVecOfReduced_valid ν c.2).1,
        (revRowVecOfReduced_valid ν c.2).2⟩
    verticalFlushEquiv (IsIncrementVec.max ν) hw
      (WeightNuTree.ofNuTreeMax ((NuTree.reverseEquiv ν).symm μ_rev.rightFlush))
  left_inv T := WeightNuTree.reducedColCount_injective hw (by
    rw [reducedColCount_verticalFlushEquiv]; ext i; rw [reducedColCount_ofNuTreeMax]
    change (NuTree.reverseEquiv ν ((NuTree.reverseEquiv ν).symm _)).rowCount _ = _
    rw [Equiv.apply_symm_apply, NuTree.rowCount_rightFlush]; simp [revRowVecOfReduced, i.isLt])
  right_inv c := Subtype.ext (funext fun i ↦ by
    dsimp only; rw [reducedColCount_verticalFlushEquiv, reducedColCount_ofNuTreeMax]
    change (NuTree.reverseEquiv ν ((NuTree.reverseEquiv ν).symm _)).rowCount _ = _
    rw [Equiv.apply_symm_apply, NuTree.rowCount_rightFlush]; simp [revRowVecOfReduced, i.isLt])

@[simp, grind =] theorem WeightNuTree.reducedColCountEquiv_apply {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (T : WeightNuTree ν w hw) :
    (WeightNuTree.reducedColCountEquiv hw T).1 = T.reducedColCount := rfl

/-- A vector `c : Fin (NuPath.eastCount ν) → ℕ` arises as `T.reducedColCount` for some
`T : WeightNuTree ν w hw` iff `∑_{i=0}^j c i ≤ ∑_{i=0}^j (reverseNuPath ν) i` for every
`j : Fin (NuPath.eastCount ν)`. -/
theorem exists_weightNuTree_reducedColCount_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (c : Fin (NuPath.eastCount ν) → ℕ) :
    (∃ T : WeightNuTree ν w hw, T.reducedColCount = c) ↔
      ∀ j : Fin (NuPath.eastCount ν),
        TauCeti.prefixSum (j.1 + 1) c ≤ TauCeti.prefixSum (j.1 + 1) (reverseNuPath ν) :=
  ⟨fun ⟨T, hT⟩ j ↦ hT ▸ T.prefixSum_reducedColCount_le j,
    fun hc ↦ ⟨(WeightNuTree.reducedColCountEquiv hw).symm ⟨c, hc⟩,
      congrArg Subtype.val ((WeightNuTree.reducedColCountEquiv hw).apply_symm_apply ⟨c, hc⟩)⟩⟩

end ReducedColumnCharacterization

/-! ### Benchmark Witnesses on $\nu = ENEEN = (1, 2, 0)$ -/

section Benchmarks

private lemma eastCount_eneen : NuPath.eastCount ![1, 2, 0] = 3 := by
  rw [NuPath.eastCount_def]; decide

private lemma checkNu_eneen_w2 : checkNu ![1, 2, 0] ![2, 0] = ![1, 2, 0] := by decide
private lemma checkNu_eneen_w0 : checkNu ![1, 2, 0] ![0, 0] = ![3, 0, 0] := by decide

private lemma rightFlush_nodes_eneen_aux {w : Fin 2 → ℕ} (hw : IsIncrementVec ![1, 2, 0] w)
    (μ₁ : NuPath ![1, 2, 0]) (h1 : μ₁.rowSteps = ![1, 1, 1]) (s₁ : ℕ)
    (hp1 : TauCeti.prefixSum 1 (checkNu ![1, 2, 0] w) = s₁)
    (hp2 : TauCeti.prefixSum 2 (checkNu ![1, 2, 0] w) = 3)
    (hp3 : TauCeti.prefixSum 3 (checkNu ![1, 2, 0] w) = 3)
    (r0 r1 r2 f1 f2 : Finset ℕ) (hm0 : r0.Nonempty) (hm1 : r1.Nonempty)
    (hr0_eq : topK (Finset.Icc 0 s₁) 2 = r0) (hf1_eq : r0.erase (r0.min' hm0) = f1)
    (hr1_eq : topK (Finset.Icc 0 3 \ f1) 2 = r1) (hf2_eq : f1 ∪ r1.erase (r1.min' hm1) = f2)
    (hr2_eq : topK (Finset.Icc 0 3 \ f2) 2 = r2) :
    (WeightNuTree.rightFlush hw μ₁).nodes =
      r0.image (·, 0) ∪ r1.image (·, 1) ∪ r2.image (·, 2) := by
  let η := NuPath.toCheckNu hw μ₁
  have hη : η.rowSteps = ![1, 1, 1] := by ext i; rw [NuPath.rowSteps_toCheckNu, h1]
  have hr0 : rightFlushRow η 0 = r0 := by
    rw [rightFlushRow_def, Fin.val_zero, zero_add, hp1, hη, rightFlushForbidden_zero, sdiff_empty]
    exact hr0_eq
  have hf1 : rightFlushForbidden η 1 = f1 := by
    change rightFlushForbidden η ((0 : Fin 3).1 + 1) = f1
    rw [rightFlushForbidden_succ, Fin.val_zero, rightFlushForbidden_zero, empty_union]
    simp only [hr0, hf1_eq]
  have hr1 : rightFlushRow η 1 = r1 := by
    rw [rightFlushRow_def, Fin.val_one, hp2, hη, hf1]; exact hr1_eq
  have hf2 : rightFlushForbidden η 2 = f2 := by
    change rightFlushForbidden η ((1 : Fin 3).1 + 1) = f2
    rw [rightFlushForbidden_succ, Fin.val_one, hf1]; simp only [hr1, hf2_eq]
  have hr2 : rightFlushRow η 2 = r2 := by
    rw [rightFlushRow_def, Fin.val_two, hp3, hη, hf2]; exact hr2_eq
  ext ⟨x, y⟩; rw [WeightNuTree.nodes_rightFlush, NuPath.mem_rightFlush_iff]
  simp only [mem_union, mem_image, Prod.mk.injEq]; refine ⟨fun ⟨hy, hx⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨x, by simpa [η, ← hr0] using hx, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨x, by simpa [η, ← hr1] using hx, rfl, rfl⟩)
    · exact Or.inr ⟨x, by simpa [η, ← hr2] using hx, rfl, rfl⟩
  · rcases hmem with (⟨z, hz, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩) | ⟨z, hz, rfl, rfl⟩
    · exact ⟨by decide, by change z ∈ rightFlushRow η 0; rwa [hr0]⟩
    · exact ⟨by decide, by change z ∈ rightFlushRow η 1; rwa [hr1]⟩
    · exact ⟨by decide, by change z ∈ rightFlushRow η 2; rwa [hr2]⟩

private lemma reducedColOrder_eneen_w0 (j : Fin (NuPath.eastCount ![1, 2, 0])) :
    (reducedColOrder ![1, 2, 0] ![0, 0] j).1 =
      if j.1 = 0 then 1 else if j.1 = 1 then 0 else 2 := by
  have hp : ∀ k ∈ ({1, 2, 3} : Finset ℕ), TauCeti.prefixSum k (checkNu ![1, 2, 0] ![0, 0]) = 3 :=
    fun k hk ↦ by rw [checkNu_eneen_w0, TauCeti.prefixSum_def]; revert k hk; decide
  have hrcf : ∀ x : Fin 3,
      relColRowFinset ![1, 2, 0] ![0, 0] (x.1 + 1) = ![{1, 2}, {1, 2}, {0, 1, 2}] x := fun x ↦ by
    ext y; rw [mem_relColRowFinset, isRelevantPoint_iff, isWeightFerrersPoint_iff,
      leftProfile_eneen_benchmark.2]
    fin_cases x <;> (rcases y with _ | _ | _ | y <;>
      [rw [hp 1 (by decide)]; rw [hp 2 (by decide)]; rw [hp 3 (by decide)]; skip] <;> simp)
  let g : Fin (NuPath.eastCount ![1, 2, 0]) → Fin (NuPath.eastCount ![1, 2, 0]) :=
    fun k ↦ ⟨if k.1 = 0 then 1 else if k.1 = 1 then 0 else 2,
      lt_of_lt_of_eq (by split_ifs <;> omega) eastCount_eneen.symm⟩
  rw [reducedColOrder_eq_of_strictMono ![1, 2, 0] ![0, 0] g (fun j₁ j₂ h ↦ ?_) j]
  have hg1 : (g j₁).1 < 3 := lt_of_lt_of_eq (g j₁).isLt eastCount_eneen
  have hg2 : (g j₂).1 < 3 := lt_of_lt_of_eq (g j₂).isLt eastCount_eneen
  have hj1 : j₁.1 < 3 := lt_of_lt_of_eq j₁.isLt eastCount_eneen
  have hj2 : j₂.1 < 3 := lt_of_lt_of_eq j₂.isLt eastCount_eneen
  have h12 : j₁.1 < j₂.1 := h; rw [relLT_iff, hrcf ⟨(g j₁).1, hg1⟩, hrcf ⟨(g j₂).1, hg2⟩]
  rcases (by omega : j₁.1 = 0 ∨ j₁.1 = 1 ∨ j₁.1 = 2) with h1 | h1 | h1 <;>
    rcases (by omega : j₂.1 = 0 ∨ j₂.1 = 1 ∨ j₂.1 = 2) with h2 | h2 | h2 <;>
    (try omega) <;> simp [g, h1, h2]

private lemma rc_eneen_of_nodes {w : Fin 2 → ℕ} {hw : IsIncrementVec ![1, 2, 0] w}
    (T : WeightNuTree ![1, 2, 0] w hw) {S : Finset (ℕ × ℕ)} (hS : T.nodes = S)
    (P : ℕ × ℕ → Prop) [DecidablePred P] (ord : ℕ → ℕ)
    (hord : ∀ j, (reducedColOrder ![1, 2, 0] w j).1 = ord j.1)
    (hrel : ∀ p ∈ S, IsRelevantPoint ![1, 2, 0] w p ↔ P p)
    (heval : ∀ k < 3, (S.filter fun p ↦ p.1 = ord k + 1 ∧ P p).card - 1 =
      if k = 1 then 1 else 0) (j : Fin (NuPath.eastCount ![1, 2, 0])) :
    T.reducedColCount j = if j.1 = 1 then 1 else 0 := by
  rw [WeightNuTree.reducedColCount_def, WeightNuTree.reducedColFinset_def, hS, hord j,
    Finset.filter_congr fun p hp ↦ and_congr_right fun _ ↦ hrel p hp]
  exact heval j.1 (lt_of_lt_of_eq j.isLt eastCount_eneen)

/-- Concrete reduced vertical flushing witness on `ν = ![1, 2, 0]` (`ENEEN`) across
`![2, 0]`, `![1, 0]`, `![0, 0]` with reduced column vector `![0, 1, 0]`, non-relevant heights
`{0, 2}`, and negative prefix-dominance witness `![0, 2, 0]`. -/
theorem verticalFlush_eneen_benchmark :
    ∃ (hw₂ : IsIncrementVec ![1, 2, 0] ![2, 0]) (hw₁ : IsIncrementVec ![1, 2, 0] ![1, 0])
      (hw₀ : IsIncrementVec ![1, 2, 0] ![0, 0])
      (T₂ : WeightNuTree ![1, 2, 0] ![2, 0] hw₂) (T₁ : WeightNuTree ![1, 2, 0] ![1, 0] hw₁)
      (T₀ : WeightNuTree ![1, 2, 0] ![0, 0] hw₀),
      verticalFlushEquiv hw₂ hw₁ T₂ = T₁ ∧ verticalFlushEquiv hw₁ hw₀ T₁ = T₀ ∧
      verticalFlushEquiv hw₂ hw₀ T₂ = T₀ ∧
      (∀ j, T₂.reducedColCount j = if j.1 = 1 then 1 else 0) ∧
      (∀ j, T₁.reducedColCount j = if j.1 = 1 then 1 else 0) ∧
      (∀ j, T₀.reducedColCount j = if j.1 = 1 then 1 else 0) ∧
      T₂.nodes = {(0, 0), (1, 0), (2, 1), (3, 1), (0, 2), (2, 2)} ∧
      T₁.nodes = {(1, 0), (2, 0), (1, 1), (3, 1), (0, 2), (1, 2)} ∧
      T₀.nodes = {(2, 0), (3, 0), (1, 1), (2, 1), (0, 2), (1, 2)} ∧
      (T₂.nodes.filter (IsNonRelevantPoint ![1, 2, 0] ![2, 0])).image Prod.snd = {0, 2} ∧
      (T₁.nodes.filter (IsNonRelevantPoint ![1, 2, 0] ![1, 0])).image Prod.snd = {0, 2} ∧
      (T₀.nodes.filter (IsNonRelevantPoint ![1, 2, 0] ![0, 0])).image Prod.snd = {0, 2} ∧
      ¬ ∃ T : WeightNuTree ![1, 2, 0] ![1, 0] hw₁,
        T.reducedColCount = fun j ↦ if j.1 = 1 then 2 else 0 := by
  have hw₂ : IsIncrementVec ![1, 2, 0] ![2, 0] := by decide
  have hw₀ : IsIncrementVec ![1, 2, 0] ![0, 0] := by decide
  obtain ⟨_, μ₁, _, _, hμ₁, _⟩ := weightTamari_lattice_eneen_benchmark
  obtain ⟨hw₁, T₁, _, _, _, _, _, hT₁_nodes, _⟩ := weightNuTree_eneen_lattice_covBy_witness
  let T₂ := WeightNuTree.rightFlush hw₂ μ₁; let T₀ := WeightNuTree.rightFlush hw₀ μ₁
  have hps₂ : ∀ k ∈ ({1, 2, 3} : Finset ℕ), TauCeti.prefixSum k (checkNu ![1, 2, 0] ![2, 0]) =
      if k = 1 then 1 else 3 := fun k hk ↦ by
    rw [checkNu_eneen_w2, TauCeti.prefixSum_def]; revert k hk; decide
  have hps₀ : ∀ k ∈ ({1, 2, 3} : Finset ℕ), TauCeti.prefixSum k (checkNu ![1, 2, 0] ![0, 0]) = 3 :=
    fun k hk ↦ by rw [checkNu_eneen_w0, TauCeti.prefixSum_def]; revert k hk; decide
  have hT₂_nodes : T₂.nodes = {(0, 0), (1, 0), (2, 1), (3, 1), (0, 2), (2, 2)} :=
    (rightFlush_nodes_eneen_aux hw₂ μ₁ hμ₁ 1 (hps₂ 1 (by decide)) (hps₂ 2 (by decide))
      (hps₂ 3 (by decide)) {0, 1} {2, 3} {0, 2} {1} {1, 3} ⟨0, by decide⟩ ⟨2, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)
  have hT₀_nodes : T₀.nodes = {(2, 0), (3, 0), (1, 1), (2, 1), (0, 2), (1, 2)} :=
    (rightFlush_nodes_eneen_aux hw₀ μ₁ hμ₁ 3 (hps₀ 1 (by decide)) (hps₀ 2 (by decide))
      (hps₀ 3 (by decide)) {2, 3} {1, 2} {0, 1} {3} {2, 3} ⟨2, by decide⟩ ⟨1, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)
  have hwMax_eq : (fun i : Fin 2 ↦ (![1, 2, 0] : Fin 3 → ℕ) i.succ) = ![2, 0] := by
    ext i; fin_cases i <;> decide
  have hT₁_rc := rc_eneen_of_nodes T₁ hT₁_nodes (fun p ↦ p ≠ (1, 0) ∧ p ≠ (0, 2))
    (fun k ↦ if k = 0 then 2 else if k = 1 then 0 else 1) (colOrder_eneen_benchmark).2.1
    (fun p hp ↦ by
      have hwf := Papers.arxiv_2305_02250.mem_weightFerrersFinset.mp
        (T₁.mem_weightFerrersFinset (hT₁_nodes ▸ hp))
      rw [isRelevantPoint_iff, and_iff_right hwf, leftProfile_eneen_benchmark.1]
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +revert) (by decide)
  have hT₂_rc := rc_eneen_of_nodes T₂ hT₂_nodes (fun p ↦ 0 < p.1) (fun k ↦ 2 - k)
    (colOrder_eneen_benchmark).2.2.2 (fun p hp ↦ by
      have hfer := Combinatorics.mem_ferrersFinset.mp
        (T₂.toNuTree.mem_ferrersFinset (T₂.nodes_toNuTree ▸ hT₂_nodes ▸ hp))
      rw [checkNu_eneen_w2] at hfer
      have hrm := isRelevantPoint_max ![1, 2, 0] p; rw [hwMax_eq] at hrm; rw [hrm]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfer, h⟩⟩) (by decide)
  have hT₀_rc := rc_eneen_of_nodes T₀ hT₀_nodes (fun p ↦ p ≠ (2, 0) ∧ p ≠ (0, 2))
    (fun k ↦ if k = 0 then 1 else if k = 1 then 0 else 2) reducedColOrder_eneen_w0
    (fun p hp ↦ by
      have hwf := Papers.arxiv_2305_02250.mem_weightFerrersFinset.mp
        (T₀.mem_weightFerrersFinset (hT₀_nodes ▸ hp))
      rw [isRelevantPoint_iff, and_iff_right hwf, leftProfile_eneen_benchmark.2]
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +revert) (by decide)
  have hvf21 : verticalFlushEquiv hw₂ hw₁ T₂ = T₁ :=
    (verticalFlushEquiv_eq_iff hw₂ hw₁ T₂ T₁).mpr (funext fun j ↦ (hT₂_rc j).trans (hT₁_rc j).symm)
  have hvf10 : verticalFlushEquiv hw₁ hw₀ T₁ = T₀ :=
    (verticalFlushEquiv_eq_iff hw₁ hw₀ T₁ T₀).mpr (funext fun j ↦ (hT₁_rc j).trans (hT₀_rc j).symm)
  have hvf20 : verticalFlushEquiv hw₂ hw₀ T₂ = T₀ := by rw [← hvf10, ← hvf21]; simp
  have hnr₁ : (T₁.nodes.filter (IsNonRelevantPoint ![1, 2, 0] ![1, 0])).image Prod.snd =
      {0, 2} := by
    ext y; rw [T₁.mem_nonRelevantHeights_iff, hT₁_nodes, leftProfile_eneen_benchmark.1]
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    rcases y with _ | _ | _ | y
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by decide, by decide⟩⟩
    · exact ⟨fun ⟨_, h⟩ ↦ by revert h; decide +revert, fun h ↦ by omega⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨by decide, by decide⟩⟩
    · exact ⟨fun ⟨hy, _⟩ ↦ by omega, fun h ↦ by omega⟩
  have hneg : ¬ ∃ T : WeightNuTree ![1, 2, 0] ![1, 0] hw₁,
      T.reducedColCount = fun j ↦ if j.1 = 1 then 2 else 0 := by
    rw [exists_weightNuTree_reducedColCount_iff]; intro hall
    have hlhs : TauCeti.prefixSum 2
        (fun j : Fin (NuPath.eastCount ![1, 2, 0]) ↦ if j.1 = 1 then 2 else 0) = 2 := by
      rw [TauCeti.prefixSum_def, Finset.sum_filter]
      exact (Fintype.sum_equiv (finCongr eastCount_eneen) _
        (fun i : Fin 3 ↦ if i.1 < 2 then if i.1 = 1 then 2 else 0 else 0)
        (fun _ ↦ rfl)).trans (by decide)
    have hrhs : TauCeti.prefixSum 2 (reverseNuPath (![1, 2, 0] : Fin 3 → ℕ)) = 1 := by
      have hp := prefixSum_reverseNuPath (![1, 2, 0] : Fin 3 → ℕ) ⟨1, by decide⟩
      have h13 : ∀ k ∈ ({1, 2} : Finset ℕ), TauCeti.prefixSum k (![1, 2, 0] : Fin 3 → ℕ) =
          if k = 1 then 1 else 3 := fun k hk ↦ by rw [TauCeti.prefixSum_def]; revert k hk; decide
      have hf_eq : (Finset.univ.filter fun k : Fin 2 ↦
          TauCeti.prefixSum (k.1 + 1) (![1, 2, 0] : Fin 3 → ℕ) <
            (∑ r : Fin 3, (![1, 2, 0] : Fin 3 → ℕ) r) - 1) = {0} := by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        fin_cases k <;> [rw [h13 1 (by decide)]; rw [h13 2 (by decide)]] <;> decide
      change TauCeti.prefixSum 2 (reverseNuPath (![1, 2, 0] : Fin 3 → ℕ)) = 2 - _ at hp
      rw [hf_eq] at hp; simpa using hp
    have h1 := hall ⟨1, by rw [eastCount_eneen]; decide⟩
    dsimp only at h1; rw [hlhs, hrhs] at h1; omega
  exact ⟨hw₂, hw₁, hw₀, T₂, T₁, T₀, hvf21, hvf10, hvf20, hT₂_rc, hT₁_rc, hT₀_rc,
    hT₂_nodes, hT₁_nodes, hT₀_nodes,
    by rw [← nonRelevantHeights_verticalFlushEquiv hw₂ hw₁ T₂, hvf21, hnr₁], hnr₁,
    by rw [← hvf10, nonRelevantHeights_verticalFlushEquiv, hnr₁], hneg⟩

end Benchmarks

end Papers.arxiv_2305_02250
