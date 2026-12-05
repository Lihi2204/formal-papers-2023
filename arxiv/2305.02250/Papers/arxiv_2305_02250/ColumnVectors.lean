module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Ceballos, Clément Chenevière, "On
   linear intervals in the alt $\nu$-Tamari lattices", arXiv:2305.02250v1,
   https://arxiv.org/abs/2305.02250v1, DOI: https://doi.org/10.5070/c64264254. Original paper
   Copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02250.DownFlushing
import Mathlib.Algebra.BigOperators.Fin

/-!
# Vertical Flushing and Characterization of Column Vectors of $(\delta, \nu)$-Trees

Given a fixed lattice path $\nu = (\nu_0, \dots, \nu_n)$ with East count
$m = \mathrm{NuPath.eastCount}\,\nu$ and increment vectors $\delta = (\delta_1, \dots, \delta_n)$
(`w : Fin n → ℕ`), this module completes Section 5.2 of `arXiv:2305.02250v1`
(`alt-nu-tamari.tex`, lines 1144–1260):

- **Unit-change vertical column shift (`exists_weightNuTree_orderedColCount_update_sub_one_iff`,
  `WeightNuTree.existsUnique_orderedColCount_of_unitChange`, `unitDecrement_redPath_shift`)**:
  analyzes down flushing across the cyclic column block $[u, v + 1]$ via
  `blockBeforeValid_iff_blockAfterValid`, `blockBeforeExitForb_eq_blockAfterExitForb_empty`, and
  `blockCommutation_redPath_shift` to prove Lemma 5.8 and the
  explicit red-path height-shift transformation.
- **Unreduced vertical flushing bijection (`WeightNuTree.existsUnique_orderedColCount_eq`,
  `unreducedVerticalFlushEquiv`)**: connects arbitrary increment vectors $\delta, \delta'$ by unit
  coordinate steps through $0$ to prove Lemma 5.9, packaging the
  column-vector-preserving bijection `WeightNuTree ν w hw ≃ WeightNuTree ν w' hw'`.
- **Characterization of column vectors (`exists_weightNuTree_orderedColCount_iff`,
  `WeightNuTree.orderedColCountEquiv`)**: proves Proposition 5.6 by reducing $\delta$ to
  $\delta^{\max}$ via vertical flushing and transporting to classical $\overleftarrow{\nu}$-tree
  row vectors via `NuTree.reverseEquiv` and `exists_weightNuTree_rowCount_iff`.
- **Figure 7 benchmark (`columnVectors_eneen_fig7_benchmark`)**: verifies on $\nu = ENEEN = (1,2,0)$
  that $c = (0, 1, 0, 1)$ satisfies the prefix-sum and total-sum conditions against
  $\overleftarrow{\nu} = (1, 0, 1, 0)$ and corresponds to a unique $(\delta, \nu)$-tree for each of
  $\delta = (2, 0), (1, 0), (0, 0)$.

## Main declarations

- `Papers.arxiv_2305_02250.colNeedOfVec`, `Papers.arxiv_2305_02250.DownFlushFit`,
  `Papers.arxiv_2305_02250.exists_weightNuTree_orderedColCount_iff_downFlushFit`.
- `Papers.arxiv_2305_02250.exists_weightNuTree_orderedColCount_update_sub_one_iff`,
  `Papers.arxiv_2305_02250.exists_weightNuTree_orderedColCount_update_add_one_iff`,
  `Papers.arxiv_2305_02250.WeightNuTree.existsUnique_orderedColCount_update_sub_one`,
  `Papers.arxiv_2305_02250.WeightNuTree.existsUnique_orderedColCount_update_add_one`,
  `Papers.arxiv_2305_02250.WeightNuTree.existsUnique_orderedColCount_of_unitChange`,
  `Papers.arxiv_2305_02250.WeightNuTree.colRowSlice`,
  `Papers.arxiv_2305_02250.unitDecrement_redPath_shift`.
- `Papers.arxiv_2305_02250.exists_weightNuTree_orderedColCount_iff_eq`,
  `Papers.arxiv_2305_02250.WeightNuTree.existsUnique_orderedColCount_eq`,
  `Papers.arxiv_2305_02250.unreducedVerticalFlushEquiv`,
  `Papers.arxiv_2305_02250.orderedColCount_unreducedVerticalFlushEquiv`,
  `Papers.arxiv_2305_02250.unreducedVerticalFlushEquiv_eq_iff`.
- `Papers.arxiv_2305_02250.WeightNuTree.equivNuTreeMax`,
  `Papers.arxiv_2305_02250.exists_weightNuTree_orderedColCount_iff`,
  `Papers.arxiv_2305_02250.WeightNuTree.prefixSum_orderedColCount_le`,
  `Papers.arxiv_2305_02250.WeightNuTree.orderedColCountEquiv`.
- `Papers.arxiv_2305_02250.columnVectors_eneen_fig7_benchmark`.

## Source correspondence

Corresponds to `alt-nu-tamari.tex` (`arXiv:2305.02250v1`,
Section 5.2):
- Lemma 5.8 (, lines 1190–1212):
  `exists_weightNuTree_orderedColCount_update_sub_one_iff`,
  `exists_weightNuTree_orderedColCount_update_add_one_iff`,
  `WeightNuTree.existsUnique_orderedColCount_update_sub_one`,
  `WeightNuTree.existsUnique_orderedColCount_update_add_one`,
  `WeightNuTree.existsUnique_orderedColCount_of_unitChange`, `unitDecrement_redPath_shift`.
- Lemma 5.9 (, lines 1245–1251):
  `exists_weightNuTree_orderedColCount_iff_eq`, `WeightNuTree.existsUnique_orderedColCount_eq`,
  `unreducedVerticalFlushEquiv`, `orderedColCount_unreducedVerticalFlushEquiv`,
  `unreducedVerticalFlushEquiv_eq_iff`.
- Proposition 5.6 (, lines 1150–1159 & 1253–1259):
  `exists_weightNuTree_orderedColCount_iff`, `WeightNuTree.prefixSum_orderedColCount_le`,
  `WeightNuTree.orderedColCountEquiv`.
- Figure 7 (, lines 1144–1146): `columnVectors_eneen_fig7_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02250

open PaperLib PaperLib.Combinatorics Finset

/-! ### Down-Flushing Admissibility and Unit-Change Column Shifts -/

section UnitColumnShift

/-- Per-column node demand `c ((colOrderEquiv ν w).symm x) + 1` induced by an ordered column vector
`c : Fin (NuPath.eastCount ν + 1) → ℕ`. -/
def colNeedOfVec {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) (x : Fin (NuPath.eastCount ν + 1)) : ℕ :=
  c ((colOrderEquiv ν w).symm x) + 1

/-- Definitional expansion of `colNeedOfVec`. -/
theorem colNeedOfVec_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) (x : Fin (NuPath.eastCount ν + 1)) :
    colNeedOfVec ν w c x = c ((colOrderEquiv ν w).symm x) + 1 := rfl

/-- Every column requires at least `1` node under `colNeedOfVec`. -/
theorem one_le_colNeedOfVec {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) (x : Fin (NuPath.eastCount ν + 1)) :
    1 ≤ colNeedOfVec ν w c x := Nat.succ_pos _

/-- Total demand `∑ x, colNeedOfVec ν w c x` equals `(∑ i, c i) + (NuPath.eastCount ν + 1)`. -/
theorem sum_colNeedOfVec {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) :
    ∑ x : Fin (NuPath.eastCount ν + 1), colNeedOfVec ν w c x =
      (∑ i : Fin (NuPath.eastCount ν + 1), c i) + (NuPath.eastCount ν + 1) := by
  simp_rw [colNeedOfVec_def, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  rw [Equiv.sum_comp (colOrderEquiv ν w).symm c]

/-- For any `T : WeightNuTree ν w hw`, `T.colCountForCol` agrees with
`colNeedOfVec ν w T.orderedColCount`. -/
theorem WeightNuTree.colCountForCol_eq_colNeedOfVec {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) :
    T.colCountForCol = colNeedOfVec ν w T.orderedColCount :=
  funext T.colCountForCol_eq_orderedColCount

/-- `colShiftEquiv hw a ha` intertwines `colNeedOfVec` between `w` and
`Function.update w a (w a - 1)`. -/
theorem colNeedOfVec_colShiftEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) (x : Fin (NuPath.eastCount ν + 1)) :
    colNeedOfVec ν (Function.update w a (w a - 1)) c (colShiftEquiv hw a ha x) =
      colNeedOfVec ν w c x := by
  simp only [colNeedOfVec_def, colOrderEquiv_symm_colShiftEquiv hw a ha x]

/-- Stepwise down-flushing admissibility predicate asserting that `colNeed x` fits inside the
unforbidden rows of column `x` at every column `x : Fin (NuPath.eastCount ν + 1)`. -/
def DownFlushFit {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (colNeed : Fin (NuPath.eastCount ν + 1) → ℕ) : Prop :=
  ∀ x : Fin (NuPath.eastCount ν + 1),
    colNeed x ≤ (colRowFinset ν w x.1 \ downFlushForb ν w colNeed (NuPath.eastCount ν - x.1)).card

/-- A vector `c` arises as `T.orderedColCount` for some `T : WeightNuTree ν w hw` if and only if
`∑ i, c i = n` and `DownFlushFit ν w (colNeedOfVec ν w c)` holds. -/
theorem exists_weightNuTree_orderedColCount_iff_downFlushFit {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (c : Fin (NuPath.eastCount ν + 1) → ℕ) :
    (∃ T : WeightNuTree ν w hw, T.orderedColCount = c) ↔
      ∑ i, c i = n ∧ DownFlushFit ν w (colNeedOfVec ν w c) := by
  constructor
  · rintro ⟨T, rfl⟩
    refine ⟨T.sum_orderedColCount, fun x ↦ ?_⟩
    rw [← T.colCountForCol_eq_colNeedOfVec]
    have hcard : ((T.nodes.filter fun p ↦ p.1 = x.1).image Prod.snd).card = T.colCountForCol x := by
      rw [T.colCountForCol_def]
      exact card_image_of_injOn fun p hp q hq hpq ↦
        Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) hpq
    rw [← hcard, ← downFlushCol_eq_of_tree T x, downFlushCol_def]
    exact card_le_card (botK_subset _ _)
  · rintro ⟨hsum, hfit⟩
    have hsum' :
        ∑ x : Fin (NuPath.eastCount ν + 1), colNeedOfVec ν w c x = NuPath.eastCount ν + n + 1 := by
      rw [sum_colNeedOfVec, hsum]; omega
    obtain ⟨T, _, hcol⟩ := exists_weightNuTree_of_downFlush_fit hw (colNeedOfVec ν w c) hfit hsum'
    refine ⟨T, funext fun i ↦ ?_⟩
    have hx := congrFun hcol (colOrderEquiv ν w i)
    rw [T.colCountForCol_eq_orderedColCount, colNeedOfVec_def, Equiv.symm_apply_apply] at hx; omega

private lemma downFlushForb_succ_of_le {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (colNeed : Fin (NuPath.eastCount ν + 1) → ℕ) {d : ℕ} (hd : d ≤ NuPath.eastCount ν) :
    downFlushForb ν w colNeed (d + 1) =
      downFlushForb ν w colNeed d ∪
        forbStep (downFlushCol ν w colNeed ⟨NuPath.eastCount ν - d, by omega⟩) := by
  refine (dite_eq_left hd).trans ?_; dsimp only
  rw [downFlushCol_def]; dsimp only; rw [Nat.sub_sub_self hd]

private lemma downFlushForb_succ_of_gt {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (colNeed : Fin (NuPath.eastCount ν + 1) → ℕ) {d : ℕ} (hd : ¬ d ≤ NuPath.eastCount ν) :
    downFlushForb ν w colNeed (d + 1) = downFlushForb ν w colNeed d :=
  dite_eq_right hd

private lemma downFlushCol_congr_at {n : ℕ} {ν : Fin (n + 1) → ℕ} {w₁ w₂ : Fin n → ℕ}
    {n₁ n₂ : Fin (NuPath.eastCount ν + 1) → ℕ} {x : Fin (NuPath.eastCount ν + 1)}
    (hforb : downFlushForb ν w₁ n₁ (NuPath.eastCount ν - x.1) =
      downFlushForb ν w₂ n₂ (NuPath.eastCount ν - x.1))
    (hcr : colRowFinset ν w₁ x.1 = colRowFinset ν w₂ x.1) (hcn : n₁ x = n₂ x) :
    colRowFinset ν w₁ x.1 \ downFlushForb ν w₁ n₁ (NuPath.eastCount ν - x.1) =
      colRowFinset ν w₂ x.1 \ downFlushForb ν w₂ n₂ (NuPath.eastCount ν - x.1) ∧
    downFlushCol ν w₁ n₁ x = downFlushCol ν w₂ n₂ x :=
  ⟨by rw [hcr, hforb], by rw [downFlushCol_def, downFlushCol_def, hcr, hforb, hcn]⟩

private lemma downFlushForb_succ_congr {n : ℕ} {ν : Fin (n + 1) → ℕ} {w₁ w₂ : Fin n → ℕ}
    {n₁ n₂ : Fin (NuPath.eastCount ν + 1) → ℕ} {d : ℕ} (hd : d ≤ NuPath.eastCount ν)
    (hforb : downFlushForb ν w₁ n₁ d = downFlushForb ν w₂ n₂ d)
    (hcr : colRowFinset ν w₁ (NuPath.eastCount ν - d) = colRowFinset ν w₂ (NuPath.eastCount ν - d))
    (hcn : n₁ ⟨NuPath.eastCount ν - d, by omega⟩ = n₂ ⟨NuPath.eastCount ν - d, by omega⟩) :
    downFlushForb ν w₁ n₁ (d + 1) = downFlushForb ν w₂ n₂ (d + 1) := by
  rw [downFlushForb_succ_of_le _ _ _ hd, downFlushForb_succ_of_le _ _ _ hd, hforb]
  have hsub : NuPath.eastCount ν - (NuPath.eastCount ν - d) = d := Nat.sub_sub_self hd
  rw [(downFlushCol_congr_at (x := ⟨NuPath.eastCount ν - d, by omega⟩)
    (by dsimp only; rw [hsub, hforb]) hcr hcn).2]

private lemma colShiftEquiv_eq_self {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) {x : Fin (NuPath.eastCount ν + 1)}
    (hx : x.1 < leftProfile ν w a.castSucc ∨
      TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1 < x.1) :
    colShiftEquiv hw a ha x = x := by
  have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
    leftProfile_le_prefixSum_checkNu hw a.castSucc
  apply Fin.ext; rw [val_colShiftEquiv]; split_ifs <;> omega

private lemma colRowFinset_eq_of_outside {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) {x : Fin (NuPath.eastCount ν + 1)}
    (hx : x.1 < leftProfile ν w a.castSucc ∨
      TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1 < x.1) :
    colRowFinset ν (Function.update w a (w a - 1)) x.1 = colRowFinset ν w x.1 := by
  have h := colRowFinset_colShiftEquiv hw a ha x; rwa [colShiftEquiv_eq_self hw a ha hx] at h

private lemma colNeedOfVec_eq_of_outside {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) {x : Fin (NuPath.eastCount ν + 1)}
    (hx : x.1 < leftProfile ν w a.castSucc ∨
      TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1 < x.1) :
    colNeedOfVec ν (Function.update w a (w a - 1)) c x = colNeedOfVec ν w c x := by
  have h := colNeedOfVec_colShiftEquiv hw a ha c x; rwa [colShiftEquiv_eq_self hw a ha hx] at h

private lemma colRowFinset_eq_filter_union_Icc {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (a : Fin n) (ha : 1 ≤ w a) {z : ℕ} (huz : leftProfile ν w a.castSucc ≤ z)
    (hzv : z ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w)) :
    colRowFinset ν w z = (colRowFinset ν w z).filter (· ≤ a.1) ∪ Finset.Icc (a.1 + 1) n := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (union_subset (filter_subset _ _) (Icc_subset_colRowFinset_of_mem_Icc a ha huz hzv))
  have hyn := ((isWeightFerrersPoint_iff ν w (z, y)).mp (mem_colRowFinset.mp hy)).1
  by_cases hya : y ≤ a.1
  · exact mem_union_left _ (mem_filter.mpr ⟨hy, hya⟩)
  · exact mem_union_right _ (mem_Icc.mpr ⟨by omega, hyn⟩)

private lemma sdiff_sdiff_eq_sdiff {I F₀ forb : Finset ℕ} (hsub : F₀ ⊆ forb) :
    (I \ F₀) \ forb = I \ forb := by
  ext y; simp only [mem_sdiff]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun hf ↦ h2 (hsub hf)⟩, h2⟩⟩

private lemma union_sdiff_sdiff_eq {B I F₀ forb : Finset ℕ} (hsub : F₀ ⊆ forb) :
    (B ∪ I) \ forb = (B ∪ (I \ F₀)) \ forb := by
  rw [union_sdiff_distrib, union_sdiff_distrib, sdiff_sdiff_eq_sdiff hsub]

private lemma biUnion_image_eq {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : β → Finset γ) :
    (s.image f).biUnion g = s.biUnion (fun a ↦ g (f a)) := by ext x; simp

private def blkU {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (a : Fin n) : ℕ :=
  leftProfile ν w a.castSucc

private def blkV {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (a : Fin n) : ℕ :=
  TauCeti.prefixSum (a.1 + 1) (checkNu ν w)

private def blkL {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (a : Fin n) : ℕ :=
  blkV ν w a + 1 - blkU ν w a

private def blkD0 {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (a : Fin n) : ℕ :=
  NuPath.eastCount ν - (blkV ν w a + 1)

private lemma blkU_le_blkV {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) : blkU ν w a ≤ blkV ν w a :=
  leftProfile_le_prefixSum_checkNu hw a.castSucc

private lemma blkV_succ_le_eastCount {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) :
    blkV ν w a + 1 ≤ NuPath.eastCount ν :=
  prefixSum_checkNu_add_one_le_eastCount hw a ha

private lemma blkU_lt {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) :
    blkU ν w a < NuPath.eastCount ν + 1 := by
  have := blkU_le_blkV hw a; have := blkV_succ_le_eastCount hw a ha; omega

private lemma blk_mid_lt {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (k : ℕ) :
    blkV ν w a - k < NuPath.eastCount ν + 1 := by
  have := blkV_succ_le_eastCount hw a ha; omega

private lemma blk_mid_succ_lt {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (k : ℕ) :
    blkV ν w a + 1 - k < NuPath.eastCount ν + 1 := by
  have := blkV_succ_le_eastCount hw a ha; omega

private def blkF0 {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (a : Fin n)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) : Finset ℕ :=
  downFlushForb ν w (colNeedOfVec ν w c) (blkD0 ν w a)

private def blkATop {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (a : Fin n)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) : Finset ℕ :=
  Finset.Icc (a.1 + 1) n \ blkF0 ν w a c

private def blkN {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (a : Fin n) :
    Fin (blkL ν w a) → Finset ℕ := fun _ ↦ ∅

private def blkR {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (a : Fin n) :
    Fin (blkL ν w a) → Finset ℕ :=
  fun i ↦ (colRowFinset ν w (blkV ν w a - i.1)).filter (· ≤ a.1)

private def blkNeed {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) : Fin (blkL ν w a) → ℕ :=
  fun i ↦ colNeedOfVec ν w c ⟨blkV ν w a - i.1, blk_mid_lt hw a ha i.1⟩

private def blkDStar {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) : ℕ :=
  colNeedOfVec ν w c ⟨blkV ν w a + 1, Nat.succ_lt_succ (blkV_succ_le_eastCount hw a ha)⟩

private lemma downFlushForb_eq_right {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) {d : ℕ} (hd : d ≤ blkD0 ν w a) :
    downFlushForb ν (Function.update w a (w a - 1))
        (colNeedOfVec ν (Function.update w a (w a - 1)) c) d =
      downFlushForb ν w (colNeedOfVec ν w c) d := by
  induction d with
  | zero => rw [downFlushForb_zero, downFlushForb_zero]
  | succ d ih =>
    have hvm := blkV_succ_le_eastCount hw a ha
    have hd0 : blkD0 ν w a = NuPath.eastCount ν - (blkV ν w a + 1) := rfl
    have hdm : d ≤ NuPath.eastCount ν := by omega
    have hx : blkV ν w a + 1 < NuPath.eastCount ν - d := by omega
    exact downFlushForb_succ_congr hdm (ih (by omega))
      (colRowFinset_eq_of_outside hw a ha (x := ⟨NuPath.eastCount ν - d, by omega⟩) (Or.inr hx))
      (colNeedOfVec_eq_of_outside hw a ha c (x := ⟨NuPath.eastCount ν - d, by omega⟩) (Or.inr hx))

private lemma downFlush_eq_right {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) {x : Fin (NuPath.eastCount ν + 1)}
    (hx : blkV ν w a + 1 < x.1) :
    colRowFinset ν (Function.update w a (w a - 1)) x.1 \
        downFlushForb ν (Function.update w a (w a - 1))
          (colNeedOfVec ν (Function.update w a (w a - 1)) c) (NuPath.eastCount ν - x.1) =
      colRowFinset ν w x.1 \ downFlushForb ν w (colNeedOfVec ν w c) (NuPath.eastCount ν - x.1) ∧
    downFlushCol ν (Function.update w a (w a - 1))
        (colNeedOfVec ν (Function.update w a (w a - 1)) c) x =
      downFlushCol ν w (colNeedOfVec ν w c) x := by
  have hd0 : blkD0 ν w a = NuPath.eastCount ν - (blkV ν w a + 1) := rfl
  exact downFlushCol_congr_at (downFlushForb_eq_right hw a ha c (by omega))
    (colRowFinset_eq_of_outside hw a ha (Or.inr hx))
    (colNeedOfVec_eq_of_outside hw a ha c (Or.inr hx))

private lemma downFlushForb_eq_left {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ)
    (hexit : downFlushForb ν (Function.update w a (w a - 1))
        (colNeedOfVec ν (Function.update w a (w a - 1)) c)
        (NuPath.eastCount ν + 1 - blkU ν w a) =
      downFlushForb ν w (colNeedOfVec ν w c) (NuPath.eastCount ν + 1 - blkU ν w a))
    {d : ℕ} (hd : NuPath.eastCount ν + 1 - blkU ν w a ≤ d) :
    downFlushForb ν (Function.update w a (w a - 1))
        (colNeedOfVec ν (Function.update w a (w a - 1)) c) d =
      downFlushForb ν w (colNeedOfVec ν w c) d := by
  suffices ∀ k, downFlushForb ν (Function.update w a (w a - 1))
      (colNeedOfVec ν (Function.update w a (w a - 1)) c)
      (NuPath.eastCount ν + 1 - blkU ν w a + k) =
    downFlushForb ν w (colNeedOfVec ν w c) (NuPath.eastCount ν + 1 - blkU ν w a + k) by
    simpa only [Nat.add_sub_of_le hd] using this (d - (NuPath.eastCount ν + 1 - blkU ν w a))
  intro k; induction k with
  | zero => simpa only [add_zero] using hexit
  | succ k ih =>
    have huv := blkU_le_blkV hw a; have hvm := blkV_succ_le_eastCount hw a ha
    rw [← Nat.add_assoc]
    by_cases hdm : NuPath.eastCount ν + 1 - blkU ν w a + k ≤ NuPath.eastCount ν
    · have hx : NuPath.eastCount ν - (NuPath.eastCount ν + 1 - blkU ν w a + k) <
          blkU ν w a := by omega
      exact downFlushForb_succ_congr hdm ih
        (colRowFinset_eq_of_outside hw a ha (x := ⟨_, by omega⟩) (Or.inl hx))
        (colNeedOfVec_eq_of_outside hw a ha c (x := ⟨_, by omega⟩) (Or.inl hx))
    · rw [downFlushForb_succ_of_gt _ _ _ hdm, downFlushForb_succ_of_gt _ _ _ hdm, ih]

private lemma downFlush_eq_left {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ)
    (hexit : downFlushForb ν (Function.update w a (w a - 1))
        (colNeedOfVec ν (Function.update w a (w a - 1)) c)
        (NuPath.eastCount ν + 1 - blkU ν w a) =
      downFlushForb ν w (colNeedOfVec ν w c) (NuPath.eastCount ν + 1 - blkU ν w a))
    {x : Fin (NuPath.eastCount ν + 1)} (hx : x.1 < blkU ν w a) :
    colRowFinset ν (Function.update w a (w a - 1)) x.1 \
        downFlushForb ν (Function.update w a (w a - 1))
          (colNeedOfVec ν (Function.update w a (w a - 1)) c) (NuPath.eastCount ν - x.1) =
      colRowFinset ν w x.1 \ downFlushForb ν w (colNeedOfVec ν w c) (NuPath.eastCount ν - x.1) ∧
    downFlushCol ν (Function.update w a (w a - 1))
        (colNeedOfVec ν (Function.update w a (w a - 1)) c) x =
      downFlushCol ν w (colNeedOfVec ν w c) x :=
  downFlushCol_congr_at (downFlushForb_eq_left hw a ha c hexit (by omega))
    (colRowFinset_eq_of_outside hw a ha (Or.inl hx))
    (colNeedOfVec_eq_of_outside hw a ha c (Or.inl hx))

private lemma colShiftEquiv_blk_mid {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (i : Fin (blkL ν w a)) :
    colShiftEquiv hw a ha ⟨blkV ν w a - i.1, blk_mid_lt hw a ha i.1⟩ =
      ⟨blkV ν w a + 1 - i.1, blk_mid_succ_lt hw a ha i.1⟩ := by
  have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
    leftProfile_le_prefixSum_checkNu hw a.castSucc
  have hi : i.1 < TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1 -
      leftProfile ν w a.castSucc := i.isLt
  apply Fin.ext; simp only [val_colShiftEquiv, blkV]; split_ifs <;> omega

private lemma colShiftEquiv_blk_star {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) :
    colShiftEquiv hw a ha
      ⟨blkV ν w a + 1, Nat.succ_lt_succ (blkV_succ_le_eastCount hw a ha)⟩ =
      ⟨blkU ν w a, blkU_lt hw a ha⟩ := by
  have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
    leftProfile_le_prefixSum_checkNu hw a.castSucc
  apply Fin.ext; simp only [val_colShiftEquiv, blkV, blkU]; split_ifs <;> omega

private lemma colRowFinset_blk_mid {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (i : Fin (blkL ν w a)) :
    colRowFinset ν (Function.update w a (w a - 1)) (blkV ν w a + 1 - i.1) =
      colRowFinset ν w (blkV ν w a - i.1) := by
  have h := colRowFinset_colShiftEquiv hw a ha ⟨blkV ν w a - i.1, blk_mid_lt hw a ha i.1⟩
  rwa [colShiftEquiv_blk_mid hw a ha i] at h

private lemma colNeedOfVec_blk_mid {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) (i : Fin (blkL ν w a)) :
    colNeedOfVec ν (Function.update w a (w a - 1)) c
      ⟨blkV ν w a + 1 - i.1, blk_mid_succ_lt hw a ha i.1⟩ = blkNeed hw a ha c i := by
  have h := colNeedOfVec_colShiftEquiv hw a ha c ⟨blkV ν w a - i.1, blk_mid_lt hw a ha i.1⟩
  rwa [colShiftEquiv_blk_mid hw a ha i] at h

private lemma downFlush_blk_star {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) :
    colRowFinset ν w (blkV ν w a + 1) \
        downFlushForb ν w (colNeedOfVec ν w c) (blkD0 ν w a) = blkATop ν w a c ∧
    downFlushCol ν w (colNeedOfVec ν w c)
        ⟨blkV ν w a + 1, Nat.succ_lt_succ (blkV_succ_le_eastCount hw a ha)⟩ =
      botK (blkATop ν w a c) (blkDStar hw a ha c) ∧
    downFlushForb ν w (colNeedOfVec ν w c) (blkD0 ν w a + 1) =
      blkF0 ν w a c ∪ forbStep (botK (blkATop ν w a c) (blkDStar hw a ha c)) := by
  have hvm := blkV_succ_le_eastCount hw a ha
  have havail : colRowFinset ν w (blkV ν w a + 1) \
      downFlushForb ν w (colNeedOfVec ν w c) (blkD0 ν w a) = blkATop ν w a c := by
    dsimp only [blkATop, blkF0, blkV]; rw [colRowFinset_succ_prefixSum_checkNu hw a ha]
  have hcol : downFlushCol ν w (colNeedOfVec ν w c) ⟨blkV ν w a + 1, Nat.succ_lt_succ hvm⟩ =
      botK (blkATop ν w a c) (blkDStar hw a ha c) := by
    rw [downFlushCol_def]; exact congrArg (botK · (blkDStar hw a ha c)) havail
  have hd0 : blkD0 ν w a ≤ NuPath.eastCount ν := Nat.sub_le _ _
  refine ⟨havail, hcol, ?_⟩
  rw [downFlushForb_succ_of_le _ _ _ hd0]
  have hx : (⟨NuPath.eastCount ν - blkD0 ν w a, by omega⟩ : Fin (NuPath.eastCount ν + 1)) =
      ⟨blkV ν w a + 1, Nat.succ_lt_succ hvm⟩ := Fin.ext (by dsimp only [blkD0]; omega)
  rw [hx, hcol]; rfl

private lemma blk_mid_step {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) (i : Fin (blkL ν w a)) {forb : Finset ℕ}
    (hsub : blkF0 ν w a c ⊆ forb) :
    colRowFinset ν w (blkV ν w a - i.1) \ forb =
      (blkR ν w a i ∪ blkATop ν w a c) \ forb ∧
    botK (colRowFinset ν w (blkV ν w a - i.1) \ forb) (blkNeed hw a ha c i) =
      blockColSlice (blkN ν w a i) (blkR ν w a i) (blkATop ν w a c)
        (blkNeed hw a ha c i) forb := by
  have huv := blkU_le_blkV hw a
  have hi : i.1 < blkV ν w a + 1 - blkU ν w a := i.isLt
  have hcr : colRowFinset ν w (blkV ν w a - i.1) = blkR ν w a i ∪ Finset.Icc (a.1 + 1) n :=
    colRowFinset_eq_filter_union_Icc a ha (by dsimp only [blkU] at huv hi ⊢; omega)
      (Nat.sub_le _ _)
  have hs : colRowFinset ν w (blkV ν w a - i.1) \ forb =
      (blkR ν w a i ∪ blkATop ν w a c) \ forb := by rw [hcr]; exact union_sdiff_sdiff_eq hsub
  exact ⟨hs, by rw [hs, blockColSlice_def]; dsimp only [blkN]; rw [empty_sdiff, empty_union]⟩

private lemma downFlush_blk_sweep {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) {k : ℕ} (hk : k ≤ blkL ν w a) :
    downFlushForb ν w (colNeedOfVec ν w c) (blkD0 ν w a + 1 + k) =
      blockSweepForb (blkN ν w a) (blkR ν w a) (blkNeed hw a ha c) (blkATop ν w a c)
        (blkF0 ν w a c ∪ forbStep (botK (blkATop ν w a c) (blkDStar hw a ha c))) k ∧
    downFlushForb ν (Function.update w a (w a - 1))
        (colNeedOfVec ν (Function.update w a (w a - 1)) c) (blkD0 ν w a + k) =
      blockSweepForb (blkN ν w a) (blkR ν w a) (blkNeed hw a ha c) (blkATop ν w a c)
        (blkF0 ν w a c) k := by
  have huv := blkU_le_blkV hw a; have hvm := blkV_succ_le_eastCount hw a ha
  have hF0_w' : downFlushForb ν (Function.update w a (w a - 1))
      (colNeedOfVec ν (Function.update w a (w a - 1)) c) (blkD0 ν w a) = blkF0 ν w a c :=
    downFlushForb_eq_right hw a ha c le_rfl
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [add_zero, blockSweepForb_zero]; exact (downFlush_blk_star hw a ha c).2.2
    · rw [add_zero, blockSweepForb_zero]; exact hF0_w'
  | succ k ih =>
    have hkL : k < blkL ν w a := Nat.lt_of_succ_le hk
    obtain ⟨ihw, ihw'⟩ := ih hkL.le
    let ik : Fin (blkL ν w a) := ⟨k, hkL⟩
    have hsub_w : blkF0 ν w a c ⊆
        downFlushForb ν w (colNeedOfVec ν w c) (blkD0 ν w a + 1 + k) :=
      downFlushForb_mono ν w _ (by omega)
    have hsub_w' : blkF0 ν w a c ⊆ downFlushForb ν (Function.update w a (w a - 1))
        (colNeedOfVec ν (Function.update w a (w a - 1)) c) (blkD0 ν w a + k) := by
      rw [← hF0_w']; exact downFlushForb_mono ν _ _ (Nat.le_add_right _ k)
    have hdw : blkD0 ν w a + 1 + k ≤ NuPath.eastCount ν := by
      dsimp only [blkD0, blkL] at hkL ⊢; omega
    have hdw' : blkD0 ν w a + k ≤ NuPath.eastCount ν := by omega
    refine ⟨?_, ?_⟩
    · rw [show blkD0 ν w a + 1 + (k + 1) = (blkD0 ν w a + 1 + k) + 1 by omega,
        downFlushForb_succ_of_le _ _ _ hdw, downFlushCol_def]
      have hx_eq : (⟨NuPath.eastCount ν - (blkD0 ν w a + 1 + k), by omega⟩ :
          Fin (NuPath.eastCount ν + 1)) = ⟨blkV ν w a - ik.1, blk_mid_lt hw a ha ik.1⟩ :=
        Fin.ext (by dsimp only [ik, blkD0]; omega)
      rw [hx_eq]; dsimp only
      rw [show NuPath.eastCount ν - (blkV ν w a - ik.1) = blkD0 ν w a + 1 + k by
        dsimp only [ik, blkD0, blkL] at hkL ⊢; omega]
      change downFlushForb ν w (colNeedOfVec ν w c) (blkD0 ν w a + 1 + k) ∪
          forbStep (botK (colRowFinset ν w (blkV ν w a - ik.1) \
            downFlushForb ν w (colNeedOfVec ν w c) (blkD0 ν w a + 1 + k))
            (blkNeed hw a ha c ik)) = _
      rw [(blk_mid_step hw a ha c ik hsub_w).2, ihw, blockSweepForb_succ_of_lt _ _ _ _ _ hkL]
    · rw [show blkD0 ν w a + (k + 1) = (blkD0 ν w a + k) + 1 by omega,
        downFlushForb_succ_of_le _ _ _ hdw', downFlushCol_def]
      have hy_eq : (⟨NuPath.eastCount ν - (blkD0 ν w a + k), by omega⟩ :
          Fin (NuPath.eastCount ν + 1)) = ⟨blkV ν w a + 1 - ik.1, blk_mid_succ_lt hw a ha ik.1⟩ :=
        Fin.ext (by dsimp only [ik, blkD0]; omega)
      rw [hy_eq]; dsimp only
      rw [show NuPath.eastCount ν - (blkV ν w a + 1 - ik.1) = blkD0 ν w a + k by
          dsimp only [ik, blkD0, blkL] at hkL ⊢; omega,
        colRowFinset_blk_mid hw a ha ik, colNeedOfVec_blk_mid hw a ha c ik,
        (blk_mid_step hw a ha c ik hsub_w').2, ihw', blockSweepForb_succ_of_lt _ _ _ _ _ hkL]

private lemma downFlush_blk_mid {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) (i : Fin (blkL ν w a)) :
    colRowFinset ν w (blkV ν w a - i.1) \
        downFlushForb ν w (colNeedOfVec ν w c) (NuPath.eastCount ν - (blkV ν w a - i.1)) =
      (blkR ν w a i ∪ blkATop ν w a c) \ blockSweepForb (blkN ν w a) (blkR ν w a)
        (blkNeed hw a ha c) (blkATop ν w a c)
        (blkF0 ν w a c ∪ forbStep (botK (blkATop ν w a c) (blkDStar hw a ha c))) i.1 ∧
    downFlushCol ν w (colNeedOfVec ν w c) ⟨blkV ν w a - i.1, blk_mid_lt hw a ha i.1⟩ =
      blockColSlice (blkN ν w a i) (blkR ν w a i) (blkATop ν w a c) (blkNeed hw a ha c i)
        (blockSweepForb (blkN ν w a) (blkR ν w a) (blkNeed hw a ha c) (blkATop ν w a c)
          (blkF0 ν w a c ∪ forbStep (botK (blkATop ν w a c) (blkDStar hw a ha c))) i.1) ∧
    colRowFinset ν (Function.update w a (w a - 1)) (blkV ν w a + 1 - i.1) \
        downFlushForb ν (Function.update w a (w a - 1))
          (colNeedOfVec ν (Function.update w a (w a - 1)) c)
          (NuPath.eastCount ν - (blkV ν w a + 1 - i.1)) =
      (blkR ν w a i ∪ blkATop ν w a c) \ blockSweepForb (blkN ν w a) (blkR ν w a)
        (blkNeed hw a ha c) (blkATop ν w a c) (blkF0 ν w a c) i.1 ∧
    downFlushCol ν (Function.update w a (w a - 1))
        (colNeedOfVec ν (Function.update w a (w a - 1)) c)
        ⟨blkV ν w a + 1 - i.1, blk_mid_succ_lt hw a ha i.1⟩ =
      blockColSlice (blkN ν w a i) (blkR ν w a i) (blkATop ν w a c) (blkNeed hw a ha c i)
        (blockSweepForb (blkN ν w a) (blkR ν w a) (blkNeed hw a ha c) (blkATop ν w a c)
          (blkF0 ν w a c) i.1) := by
  have huv := blkU_le_blkV hw a; have hvm := blkV_succ_le_eastCount hw a ha; have hi := i.isLt
  obtain ⟨hfw, hfw'⟩ := downFlush_blk_sweep hw a ha c hi.le
  have hmw : NuPath.eastCount ν - (blkV ν w a - i.1) = blkD0 ν w a + 1 + i.1 := by
    dsimp only [blkD0, blkL] at hi ⊢; omega
  have hmw' : NuPath.eastCount ν - (blkV ν w a + 1 - i.1) = blkD0 ν w a + i.1 := by
    dsimp only [blkD0, blkL] at hi ⊢; omega
  have hsub_w : blkF0 ν w a c ⊆
      downFlushForb ν w (colNeedOfVec ν w c) (blkD0 ν w a + 1 + i.1) :=
    downFlushForb_mono ν w _ (by omega)
  have hsub_w' : blkF0 ν w a c ⊆ downFlushForb ν (Function.update w a (w a - 1))
      (colNeedOfVec ν (Function.update w a (w a - 1)) c) (blkD0 ν w a + i.1) := by
    rw [blkF0, ← downFlushForb_eq_right hw a ha c le_rfl]
    exact downFlushForb_mono ν _ _ (Nat.le_add_right _ i.1)
  refine ⟨by rw [hmw, (blk_mid_step hw a ha c i hsub_w).1, hfw], ?_,
    by rw [colRowFinset_blk_mid hw a ha i, hmw', (blk_mid_step hw a ha c i hsub_w').1, hfw'], ?_⟩
  · rw [downFlushCol_def]; dsimp only
    rw [hmw]; exact ((blk_mid_step hw a ha c i hsub_w).2).trans (by rw [hfw])
  · rw [downFlushCol_def, colNeedOfVec_blk_mid hw a ha c i]; dsimp only
    rw [colRowFinset_blk_mid hw a ha i, hmw']
    exact ((blk_mid_step hw a ha c i hsub_w').2).trans (by rw [hfw'])

private lemma downFlush_blk_exit {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) :
    colRowFinset ν (Function.update w a (w a - 1)) (blkU ν w a) \
        downFlushForb ν (Function.update w a (w a - 1))
          (colNeedOfVec ν (Function.update w a (w a - 1)) c)
          (NuPath.eastCount ν - blkU ν w a) =
      blkATop ν w a c \ blockSweepForb (blkN ν w a) (blkR ν w a) (blkNeed hw a ha c)
        (blkATop ν w a c) (blkF0 ν w a c) (blkL ν w a) ∧
    downFlushCol ν (Function.update w a (w a - 1))
        (colNeedOfVec ν (Function.update w a (w a - 1)) c) ⟨blkU ν w a, blkU_lt hw a ha⟩ =
      blockColSlice ∅ ∅ (blkATop ν w a c) (blkDStar hw a ha c)
        (blockSweepForb (blkN ν w a) (blkR ν w a) (blkNeed hw a ha c) (blkATop ν w a c)
          (blkF0 ν w a c) (blkL ν w a)) ∧
    colNeedOfVec ν (Function.update w a (w a - 1)) c ⟨blkU ν w a, blkU_lt hw a ha⟩ =
      blkDStar hw a ha c ∧
    downFlushForb ν w (colNeedOfVec ν w c) (NuPath.eastCount ν + 1 - blkU ν w a) =
      blockBeforeExitForb (blkN ν w a) (blkR ν w a) (blkNeed hw a ha c) (blkATop ν w a c)
        (blkF0 ν w a c) (blkDStar hw a ha c) ∧
    downFlushForb ν (Function.update w a (w a - 1))
        (colNeedOfVec ν (Function.update w a (w a - 1)) c) (NuPath.eastCount ν + 1 - blkU ν w a) =
      blockAfterExitForb (blkN ν w a) (blkR ν w a) (blkNeed hw a ha c) (blkATop ν w a c)
        (blkF0 ν w a c) ∅ (blkDStar hw a ha c) := by
  have huv := blkU_le_blkV hw a; have hvm := blkV_succ_le_eastCount hw a ha
  obtain ⟨hfwL, hfw'L⟩ := downFlush_blk_sweep hw a ha c le_rfl
  have hdL : blkD0 ν w a + blkL ν w a = NuPath.eastCount ν - blkU ν w a := by
    dsimp only [blkD0, blkL]; omega
  have hd1L : blkD0 ν w a + 1 + blkL ν w a = NuPath.eastCount ν + 1 - blkU ν w a := by
    dsimp only [blkD0, blkL]; omega
  have hcr_u : colRowFinset ν (Function.update w a (w a - 1)) (blkU ν w a) =
      Finset.Icc (a.1 + 1) n := by
    have h := colRowFinset_colShiftEquiv hw a ha ⟨blkV ν w a + 1, Nat.succ_lt_succ hvm⟩
    rw [colShiftEquiv_blk_star hw a ha] at h
    exact h.trans (colRowFinset_succ_prefixSum_checkNu hw a ha)
  have hcn_u : colNeedOfVec ν (Function.update w a (w a - 1)) c ⟨blkU ν w a, blkU_lt hw a ha⟩ =
      blkDStar hw a ha c := by
    have h := colNeedOfVec_colShiftEquiv hw a ha c ⟨blkV ν w a + 1, Nat.succ_lt_succ hvm⟩
    rwa [colShiftEquiv_blk_star hw a ha] at h
  have hsub_L : blkF0 ν w a c ⊆ blockSweepForb (blkN ν w a) (blkR ν w a) (blkNeed hw a ha c)
      (blkATop ν w a c) (blkF0 ν w a c) (blkL ν w a) :=
    blockSweepForb_mono _ _ _ _ _ (Nat.zero_le _)
  have havail_u : colRowFinset ν (Function.update w a (w a - 1)) (blkU ν w a) \
      downFlushForb ν (Function.update w a (w a - 1))
        (colNeedOfVec ν (Function.update w a (w a - 1)) c) (NuPath.eastCount ν - blkU ν w a) =
      blkATop ν w a c \ blockSweepForb (blkN ν w a) (blkR ν w a) (blkNeed hw a ha c)
        (blkATop ν w a c) (blkF0 ν w a c) (blkL ν w a) := by
    rw [hcr_u, ← hdL, hfw'L]; exact (sdiff_sdiff_eq_sdiff hsub_L).symm
  have hcol_u : downFlushCol ν (Function.update w a (w a - 1))
      (colNeedOfVec ν (Function.update w a (w a - 1)) c) ⟨blkU ν w a, blkU_lt hw a ha⟩ =
      blockColSlice ∅ ∅ (blkATop ν w a c) (blkDStar hw a ha c)
        (blockSweepForb (blkN ν w a) (blkR ν w a) (blkNeed hw a ha c) (blkATop ν w a c)
          (blkF0 ν w a c) (blkL ν w a)) := by
    rw [downFlushCol_def]; dsimp only
    rw [havail_u, hcn_u, blockColSlice_def, empty_sdiff, empty_union, empty_union]
  have hdmu : NuPath.eastCount ν - blkU ν w a ≤ NuPath.eastCount ν := Nat.sub_le _ _
  refine ⟨havail_u, hcol_u, hcn_u, hd1L ▸ hfwL, ?_⟩
  rw [show NuPath.eastCount ν + 1 - blkU ν w a = (NuPath.eastCount ν - blkU ν w a) + 1 by omega,
    downFlushForb_succ_of_le _ _ _ hdmu]
  have hu_eq : (⟨NuPath.eastCount ν - (NuPath.eastCount ν - blkU ν w a), by omega⟩ :
      Fin (NuPath.eastCount ν + 1)) = ⟨blkU ν w a, blkU_lt hw a ha⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hu_eq, hcol_u, ← hdL, hfw'L]; rfl

/-- Down-flushing admissibility `DownFlushFit` is invariant under decrementing `w a` by `1`
when `1 ≤ w a`. -/
theorem downFlushFit_update_sub_one_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) :
    DownFlushFit ν w (colNeedOfVec ν w c) ↔
      DownFlushFit ν (Function.update w a (w a - 1))
        (colNeedOfVec ν (Function.update w a (w a - 1)) c) := by
  have huv := blkU_le_blkV hw a; have hvm := blkV_succ_le_eastCount hw a ha
  obtain ⟨hstar_avail, _, _⟩ := downFlush_blk_star hw a ha c
  obtain ⟨havail_u, _, hcn_u, hexit_w, hexit_w'⟩ := downFlush_blk_exit hw a ha c
  have hN : ∀ i, ∀ x ∈ blkN ν w a i, x ≤ a.1 := fun _ _ h ↦ (notMem_empty _ h).elim
  have hR : ∀ i, ∀ x ∈ blkR ν w a i, x ≤ a.1 := fun _ _ hx ↦ (mem_filter.mp hx).2
  have hA : ∀ y ∈ blkATop ν w a c, a.1 < y := fun _ hy ↦ (mem_Icc.mp (mem_sdiff.mp hy).1).1
  have hF0A : Disjoint (blkF0 ν w a c) (blkATop ν w a c) := disjoint_sdiff_self_right
  have hd_pos : 1 ≤ blkDStar hw a ha c := one_le_colNeedOfVec ν w c _
  constructor
  · intro hfit
    have hbef : BlockBeforeValid (blkN ν w a) (blkR ν w a) (blkNeed hw a ha c)
        (blkATop ν w a c) (blkF0 ν w a c) (blkDStar hw a ha c) :=
      ⟨by have hs := hfit ⟨blkV ν w a + 1, Nat.succ_lt_succ hvm⟩
          rwa [show NuPath.eastCount ν - (blkV ν w a + 1) = blkD0 ν w a from rfl,
            hstar_avail] at hs,
        fun i _ ↦ by
          rw [← (downFlush_blk_mid hw a ha c i).1]
          exact hfit ⟨blkV ν w a - i.1, blk_mid_lt hw a ha i.1⟩⟩
    have haft := (blockBeforeValid_iff_blockAfterValid hN hR hA hF0A hd_pos).mp hbef
    have hexit_eq := hexit_w'.trans
      ((blockBeforeExitForb_eq_blockAfterExitForb_empty hN hR hA hF0A hd_pos hbef).symm.trans
        hexit_w.symm)
    intro y
    by_cases hyv : blkV ν w a + 1 < y.1
    · rw [(downFlush_eq_right hw a ha c hyv).1, colNeedOfVec_eq_of_outside hw a ha c (Or.inr hyv)]
      exact hfit y
    · by_cases hyu : y.1 < blkU ν w a
      · rw [(downFlush_eq_left hw a ha c hexit_eq hyu).1,
          colNeedOfVec_eq_of_outside hw a ha c (Or.inl hyu)]
        exact hfit y
      · by_cases hyeq : y.1 = blkU ν w a
        · rw [show y = ⟨blkU ν w a, blkU_lt hw a ha⟩ from Fin.ext hyeq, hcn_u]
          dsimp only; rw [havail_u]; exact haft.2
        · let i : Fin (blkL ν w a) := ⟨blkV ν w a + 1 - y.1, by dsimp only [blkL]; omega⟩
          rw [show y = ⟨blkV ν w a + 1 - i.1, blk_mid_succ_lt hw a ha i.1⟩ from
            Fin.ext (by dsimp only [i]; omega), colNeedOfVec_blk_mid hw a ha c i]
          dsimp only; rw [(downFlush_blk_mid hw a ha c i).2.2.1]; exact haft.1 i i.isLt
  · intro hfit'
    have haft : BlockAfterValid (blkN ν w a) (blkR ν w a) (blkNeed hw a ha c)
        (blkATop ν w a c) (blkF0 ν w a c) (blkDStar hw a ha c) :=
      ⟨fun i _ ↦ by
        have hi := hfit' ⟨blkV ν w a + 1 - i.1, blk_mid_succ_lt hw a ha i.1⟩
        rw [colNeedOfVec_blk_mid hw a ha c i] at hi
        dsimp only at hi; rwa [(downFlush_blk_mid hw a ha c i).2.2.1] at hi,
        by
          have hu := hfit' ⟨blkU ν w a, blkU_lt hw a ha⟩
          rw [hcn_u] at hu; dsimp only at hu; rwa [havail_u] at hu⟩
    have hbef := (blockBeforeValid_iff_blockAfterValid hN hR hA hF0A hd_pos).mpr haft
    have hexit_eq := hexit_w'.trans
      ((blockBeforeExitForb_eq_blockAfterExitForb_empty hN hR hA hF0A hd_pos hbef).symm.trans
        hexit_w.symm)
    intro x
    by_cases hxv : blkV ν w a + 1 < x.1
    · have hx' := hfit' x
      rwa [(downFlush_eq_right hw a ha c hxv).1,
        colNeedOfVec_eq_of_outside hw a ha c (Or.inr hxv)] at hx'
    · by_cases hxu : x.1 < blkU ν w a
      · have hx' := hfit' x
        rwa [(downFlush_eq_left hw a ha c hexit_eq hxu).1,
          colNeedOfVec_eq_of_outside hw a ha c (Or.inl hxu)] at hx'
      · by_cases hxeq : x.1 = blkV ν w a + 1
        · rw [show x = ⟨blkV ν w a + 1, Nat.succ_lt_succ hvm⟩ from Fin.ext hxeq]
          change blkDStar hw a ha c ≤ (colRowFinset ν w (blkV ν w a + 1) \
            downFlushForb ν w (colNeedOfVec ν w c) (blkD0 ν w a)).card
          rw [hstar_avail]; exact hbef.1
        · let i : Fin (blkL ν w a) := ⟨blkV ν w a - x.1, by dsimp only [blkL]; omega⟩
          rw [show x = ⟨blkV ν w a - i.1, blk_mid_lt hw a ha i.1⟩ from
            Fin.ext (by dsimp only [i]; omega)]
          change blkNeed hw a ha c i ≤ _; rw [(downFlush_blk_mid hw a ha c i).1]
          exact hbef.2 i i.isLt

/-- Decrementing `w a` by `1` (when `1 ≤ w a`) preserves the set of ordered column vectors of
$(\delta, \nu)$-trees. -/
theorem exists_weightNuTree_orderedColCount_update_sub_one_iff {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) :
    (∃ T : WeightNuTree ν w hw, T.orderedColCount = c) ↔
      (∃ T' : WeightNuTree ν (Function.update w a (w a - 1)) (hw.update_sub_one a),
        T'.orderedColCount = c) := by
  rw [exists_weightNuTree_orderedColCount_iff_downFlushFit hw c,
    exists_weightNuTree_orderedColCount_iff_downFlushFit (hw.update_sub_one a) c,
    downFlushFit_update_sub_one_iff hw a ha c]

private lemma exists_orderedColCount_congr_w {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w₁ w₂ : Fin n → ℕ} (h : w₁ = w₂) (hw₁ : IsIncrementVec ν w₁)
    (hw₂ : IsIncrementVec ν w₂) (c : Fin (NuPath.eastCount ν + 1) → ℕ) :
    (∃ T : WeightNuTree ν w₁ hw₁, T.orderedColCount = c) ↔
      (∃ T : WeightNuTree ν w₂ hw₂, T.orderedColCount = c) := by subst h; rfl

/-- Incrementing `w a` by `1` (when `Function.update w a (w a + 1)` remains a valid increment
vector) preserves the set of ordered column vectors of $(\delta, \nu)$-trees. -/
theorem exists_weightNuTree_orderedColCount_update_add_one_iff {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (a : Fin n)
    (hw' : IsIncrementVec ν (Function.update w a (w a + 1)))
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) :
    (∃ T : WeightNuTree ν w hw, T.orderedColCount = c) ↔
      (∃ T' : WeightNuTree ν (Function.update w a (w a + 1)) hw', T'.orderedColCount = c) := by
  have ha₁ : 1 ≤ Function.update w a (w a + 1) a := by rw [Function.update_self]; omega
  have hback : Function.update (Function.update w a (w a + 1)) a
      (Function.update w a (w a + 1) a - 1) = w := by ext i; by_cases h : i = a <;> simp [h]
  exact (exists_orderedColCount_congr_w hback.symm hw (hw'.update_sub_one a) c).trans
    (exists_weightNuTree_orderedColCount_update_sub_one_iff hw' a ha₁ c).symm

/-- Unit-decrement case of vertical column-vector preservation: for `1 ≤ w a` and every
`T : WeightNuTree ν w hw`, there is a unique `T'` at `Function.update w a (w a - 1)` with the same
ordered column vector. -/
theorem WeightNuTree.existsUnique_orderedColCount_update_sub_one {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    (T : WeightNuTree ν w hw) :
    ∃! T' : WeightNuTree ν (Function.update w a (w a - 1)) (hw.update_sub_one a),
      T.orderedColCount = T'.orderedColCount := by
  obtain ⟨T', hT'⟩ :=
    (exists_weightNuTree_orderedColCount_update_sub_one_iff hw a ha T.orderedColCount).mp ⟨T, rfl⟩
  exact ⟨T', hT'.symm, fun S hS ↦
    WeightNuTree.orderedColCount_injective (hw.update_sub_one a) (hS.symm.trans hT'.symm)⟩

/-- Unit-increment case of vertical column-vector preservation: when `Function.update w a (w a + 1)`
is an increment vector, every `T : WeightNuTree ν w hw` corresponds to a unique `T'` with the same
ordered column vector. -/
theorem WeightNuTree.existsUnique_orderedColCount_update_add_one {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (a : Fin n)
    (hw' : IsIncrementVec ν (Function.update w a (w a + 1))) (T : WeightNuTree ν w hw) :
    ∃! T' : WeightNuTree ν (Function.update w a (w a + 1)) hw',
      T.orderedColCount = T'.orderedColCount := by
  obtain ⟨T', hT'⟩ :=
    (exists_weightNuTree_orderedColCount_update_add_one_iff hw a hw' T.orderedColCount).mp ⟨T, rfl⟩
  exact ⟨T', hT'.symm, fun S hS ↦
    WeightNuTree.orderedColCount_injective hw' (hS.symm.trans hT'.symm)⟩

/-- If `w'` is obtained from `w` by either subtracting `1` from a positive entry `w a` or adding
`1` to an entry `w a`, then for every `T : WeightNuTree ν w hw` there exists a unique
`T' : WeightNuTree ν w' hw'` satisfying `T.orderedColCount = T'.orderedColCount`. -/
theorem WeightNuTree.existsUnique_orderedColCount_of_unitChange {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (hstep : ∃ a : Fin n,
      (1 ≤ w a ∧ w' = Function.update w a (w a - 1)) ∨ w' = Function.update w a (w a + 1))
    (T : WeightNuTree ν w hw) :
    ∃! T' : WeightNuTree ν w' hw', T.orderedColCount = T'.orderedColCount := by
  rcases hstep with ⟨a, ⟨ha, rfl⟩ | rfl⟩
  · exact T.existsUnique_orderedColCount_update_sub_one hw a ha
  · exact T.existsUnique_orderedColCount_update_add_one hw a hw'

/-- Finset of row coordinates occupied by nodes of `T` in vertical column `z : ℕ`. -/
def WeightNuTree.colRowSlice {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (z : ℕ) : Finset ℕ :=
  (T.nodes.filter fun p ↦ p.1 = z).image Prod.snd

/-- Definitional expansion of `WeightNuTree.colRowSlice`. -/
theorem WeightNuTree.colRowSlice_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (z : ℕ) :
    T.colRowSlice z = (T.nodes.filter fun p ↦ p.1 = z).image Prod.snd := rfl

private lemma colRowSlice_eq_downFlushCol {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν + 1)) :
    T.colRowSlice x.1 = downFlushCol ν w (colNeedOfVec ν w T.orderedColCount) x := by
  rw [WeightNuTree.colRowSlice_def, ← downFlushCol_eq_of_tree T x, T.colCountForCol_eq_colNeedOfVec]

private lemma filter_le_blockColSlice_empty {R₀ A_top forb : Finset ℕ} {a need : ℕ}
    (hR₀ : ∀ x ∈ R₀, x ≤ a) (hA : ∀ y ∈ A_top, a < y) :
    (blockColSlice ∅ R₀ A_top need forb).filter (· ≤ a) =
      botK (R₀ \ forb) (min need (R₀ \ forb).card) := by
  rw [blockColSlice_def, empty_sdiff, empty_union, union_sdiff_distrib,
    botK_union_of_le_lt (fun x hx ↦ hR₀ x (sdiff_subset hx)) (fun y hy ↦ hA y (sdiff_subset hy))]
  split_ifs with hle
  · rw [min_eq_left hle]
    exact filter_eq_self.mpr fun x hx ↦ hR₀ x (sdiff_subset (botK_subset _ _ hx))
  · rw [min_eq_right (by omega), botK_eq_self_of_card_le le_rfl]
    ext z; simp only [mem_filter, mem_union]
    exact ⟨fun ⟨h, hza⟩ ↦ h.elim id fun htop ↦
      absurd hza (not_le_of_gt (hA z (sdiff_subset (botK_subset _ _ htop)))),
      fun hz ↦ ⟨Or.inl hz, hR₀ z (sdiff_subset hz)⟩⟩

/-- Explicit red-path transformation across the column block `[u, v + 1]`
(`u = leftProfile ν w a.castSucc`, `v = TauCeti.prefixSum (a.1 + 1) (checkNu ν w)`, where 0-indexed
`a : Fin n` represents 1-indexed entry `a.1 + 1` so `a.1 < y` is height `≥ a.1 + 1`) when
`T : WeightNuTree ν w hw` and `T' : WeightNuTree ν (Function.update w a (w a - 1)) hw'` share the
same ordered column vector:
1. Columns outside `[u, v + 1]` retain identical node rows (`T'.colRowSlice z = T.colRowSlice z`).
2. Inside `[u, v + 1]`, the union `A_red` of occupied rows `> a.1` is preserved, column `v + 1` of
   `T` (`botK A_red d_star`) moves to column `u` of `T'` at the top `d_star` rows of `A_red`,
   columns in `[u, v]` with no nodes `> a.1` shift one step right unchanged, and red-path columns in
   `[u, v]` keep their `≤ a.1` rows while shifting their `> a.1` rows down by `d_star - 1` positions
   inside `A_red`. -/
theorem unitDecrement_redPath_shift {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    {hw' : IsIncrementVec ν (Function.update w a (w a - 1))}
    (T : WeightNuTree ν w hw) (T' : WeightNuTree ν (Function.update w a (w a - 1)) hw')
    (hcol : T.orderedColCount = T'.orderedColCount) :
    let u := leftProfile ν w a.castSucc
    let v := TauCeti.prefixSum (a.1 + 1) (checkNu ν w)
    let L := v + 1 - u
    let d_star := (T.colRowSlice (v + 1)).card
    let A_red := (Finset.Icc u (v + 1)).biUnion fun z ↦ (T.colRowSlice z).filter (a.1 < ·)
    (∀ z ≤ NuPath.eastCount ν, (z < u ∨ v + 1 < z) → T'.colRowSlice z = T.colRowSlice z) ∧
    ((Finset.Icc u (v + 1)).biUnion (fun z ↦ (T'.colRowSlice z).filter (a.1 < ·)) = A_red) ∧
    (T.colRowSlice (v + 1) = botK A_red d_star ∧
      T'.colRowSlice u = A_red \ botK A_red (A_red.card - d_star)) ∧
    (∀ i : Fin L,
      (T'.colRowSlice (v + 1 - i.1)).filter (· ≤ a.1) =
        (T.colRowSlice (v - i.1)).filter (· ≤ a.1) ∧
      ((T.colRowSlice (v - i.1)).filter (a.1 < ·) = ∅ →
        T'.colRowSlice (v + 1 - i.1) = T.colRowSlice (v - i.1)) ∧
      (((T.colRowSlice (v - i.1)).filter (a.1 < ·)).Nonempty →
        ∃ loss ovf : ℕ,
          (T.colRowSlice (v - i.1)).filter (a.1 < ·) =
            botK (A_red \ botK A_red ((d_star - 1) + loss)) ovf ∧
          (T'.colRowSlice (v + 1 - i.1)).filter (a.1 < ·) =
            botK (A_red \ botK A_red loss) ovf)) := by
  intro u v L d_star A_red
  have huv := blkU_le_blkV hw a; have hvm := blkV_succ_le_eastCount hw a ha
  have hfit := ((exists_weightNuTree_orderedColCount_iff_downFlushFit hw T.orderedColCount).mp
    ⟨T, rfl⟩).2
  obtain ⟨hstar_avail, hstar_col, _⟩ := downFlush_blk_star hw a ha T.orderedColCount
  obtain ⟨_, hcol_u, _, hexit_w, hexit_w'⟩ := downFlush_blk_exit hw a ha T.orderedColCount
  have hN : ∀ i, ∀ x ∈ blkN ν w a i, x ≤ a.1 := fun _ _ h ↦ (notMem_empty _ h).elim
  have hR : ∀ i, ∀ x ∈ blkR ν w a i, x ≤ a.1 := fun _ _ hx ↦ (mem_filter.mp hx).2
  have hA : ∀ y ∈ blkATop ν w a T.orderedColCount, a.1 < y :=
    fun _ hy ↦ (mem_Icc.mp (mem_sdiff.mp hy).1).1
  have hF0A : Disjoint (blkF0 ν w a T.orderedColCount) (blkATop ν w a T.orderedColCount) :=
    disjoint_sdiff_self_right
  have hd_pos : 1 ≤ blkDStar hw a ha T.orderedColCount :=
    one_le_colNeedOfVec ν w T.orderedColCount _
  have hbef : BlockBeforeValid (blkN ν w a) (blkR ν w a) (blkNeed hw a ha T.orderedColCount)
      (blkATop ν w a T.orderedColCount) (blkF0 ν w a T.orderedColCount)
      (blkDStar hw a ha T.orderedColCount) :=
    ⟨by have hs := hfit ⟨blkV ν w a + 1, Nat.succ_lt_succ hvm⟩
        rwa [show NuPath.eastCount ν - (blkV ν w a + 1) = blkD0 ν w a from rfl, hstar_avail] at hs,
      fun i _ ↦ by
        rw [← (downFlush_blk_mid hw a ha T.orderedColCount i).1]
        exact hfit ⟨blkV ν w a - i.1, blk_mid_lt hw a ha i.1⟩⟩
  have hexit_eq := hexit_w'.trans
    ((blockBeforeExitForb_eq_blockAfterExitForb_empty hN hR hA hF0A hd_pos hbef).symm.trans
      hexit_w.symm)
  obtain ⟨hcomm_eq, hcomm_ovf, ⟨hcomm_sb, hcomm_sa⟩, ⟨hcomm_ub, hcomm_ua⟩⟩ :=
    blockCommutation_redPath_shift (N_star := ∅) hN hR (fun _ h ↦ (notMem_empty _ h).elim)
      hA hF0A hd_pos hbef
  have hslice_T : ∀ z (hz : z < NuPath.eastCount ν + 1),
      T.colRowSlice z = downFlushCol ν w (colNeedOfVec ν w T.orderedColCount) ⟨z, hz⟩ :=
    fun z hz ↦ colRowSlice_eq_downFlushCol T ⟨z, hz⟩
  have hslice_T' : ∀ z (hz : z < NuPath.eastCount ν + 1),
      T'.colRowSlice z = downFlushCol ν (Function.update w a (w a - 1))
        (colNeedOfVec ν (Function.update w a (w a - 1)) T.orderedColCount) ⟨z, hz⟩ :=
    fun z hz ↦ by rw [colRowSlice_eq_downFlushCol T' ⟨z, hz⟩, ← hcol]
  have hsb_i := fun i : Fin (blkL ν w a) ↦ (hslice_T _ (blk_mid_lt hw a ha i.1)).trans
    (downFlush_blk_mid hw a ha T.orderedColCount i).2.1
  have hsa_i := fun i : Fin (blkL ν w a) ↦ (hslice_T' _ (blk_mid_succ_lt hw a ha i.1)).trans
    (downFlush_blk_mid hw a ha T.orderedColCount i).2.2.2
  have hstar_T := (hslice_T _ (Nat.succ_lt_succ hvm)).trans hstar_col
  have hd_eq : d_star = blkDStar hw a ha T.orderedColCount := by
    change (T.colRowSlice (blkV ν w a + 1)).card = _; rw [hstar_T, card_botK hbef.1]
  have hstar_T' := (hslice_T' _ (blkU_lt hw a ha)).trans hcol_u
  have hstar_T'_top : (T'.colRowSlice (blkU ν w a)).filter (a.1 < ·) =
      T'.colRowSlice (blkU ν w a) := by
    rw [hstar_T', blockColSlice_def, empty_sdiff, empty_union, empty_union]
    exact filter_eq_self.mpr fun y hy ↦ hA y (sdiff_subset (botK_subset _ _ hy))
  have hAred_eq : A_red = botK (blkATop ν w a T.orderedColCount)
      (blkDStar hw a ha T.orderedColCount +
        blockPrefixLoss (blkN ν w a) (blkR ν w a) (blkNeed hw a ha T.orderedColCount)
          ((blkF0 ν w a T.orderedColCount).filter (· ≤ a.1)) (blkL ν w a)) := by
    rw [← hcomm_ub]
    have hsplit : Finset.Icc (blkU ν w a) (blkV ν w a + 1) = insert (blkV ν w a + 1)
        (Finset.univ.image fun i : Fin (blkL ν w a) ↦ blkV ν w a - i.1) := by
      ext z; simp only [mem_Icc, mem_insert, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨huz, hzv⟩ ↦ (eq_or_lt_of_le hzv).elim Or.inl fun hlt ↦
          Or.inr ⟨⟨blkV ν w a - z, by dsimp only [blkL]; omega⟩, by dsimp only; omega⟩,
        fun h ↦ h.elim (fun hz ↦ ⟨by omega, hz.le⟩) fun ⟨i, hi⟩ ↦ by
          have := i.isLt; dsimp only [blkL] at this; omega⟩
    change ((Finset.Icc (blkU ν w a) (blkV ν w a + 1)).biUnion
      fun z ↦ (T.colRowSlice z).filter (a.1 < ·)) = _
    rw [hsplit, biUnion_insert, biUnion_image_eq, hstar_T,
      filter_eq_self.mpr (fun y hy ↦ hA y (botK_subset _ _ hy))]
    congr 2; funext i; rw [hsb_i i]
  have hAred'_eq : (Finset.Icc u (v + 1)).biUnion
      (fun z ↦ (T'.colRowSlice z).filter (a.1 < ·)) = A_red := by
    rw [hAred_eq, ← hcomm_ua, union_comm]
    have hsplit : Finset.Icc (blkU ν w a) (blkV ν w a + 1) = insert (blkU ν w a)
        (Finset.univ.image fun i : Fin (blkL ν w a) ↦ blkV ν w a + 1 - i.1) := by
      ext z; simp only [mem_Icc, mem_insert, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨huz, hzv⟩ ↦ (eq_or_lt_of_le huz).elim (fun h ↦ Or.inl h.symm) fun hlt ↦
          Or.inr ⟨⟨blkV ν w a + 1 - z, by dsimp only [blkL]; omega⟩, by dsimp only; omega⟩,
        fun h ↦ h.elim (fun hz ↦ ⟨hz.symm.le, by omega⟩) fun ⟨i, hi⟩ ↦ by
          have := i.isLt; dsimp only [blkL] at this; omega⟩
    change ((Finset.Icc (blkU ν w a) (blkV ν w a + 1)).biUnion
      fun z ↦ (T'.colRowSlice z).filter (a.1 < ·)) = _
    rw [hsplit, biUnion_insert, biUnion_image_eq, hstar_T']
    congr 2; funext i; rw [hsa_i i]
  have hbd := (blockBeforeValid_iff_bound hN hR hA hF0A hd_pos).mp hbef
  have hcard_Ared : A_red.card = blkDStar hw a ha T.orderedColCount +
      blockPrefixLoss (blkN ν w a) (blkR ν w a) (blkNeed hw a ha T.orderedColCount)
        ((blkF0 ν w a T.orderedColCount).filter (· ≤ a.1)) (blkL ν w a) := by
    rw [hAred_eq]; exact card_botK (by omega)
  refine ⟨fun z hzm hout ↦ ?_, hAred'_eq, ⟨?_, ?_⟩, fun i ↦ ?_⟩
  · let x : Fin (NuPath.eastCount ν + 1) := ⟨z, Nat.lt_succ_of_le hzm⟩
    rw [hslice_T' z x.isLt, hslice_T z x.isLt]
    exact hout.elim (fun hzu ↦ (downFlush_eq_left hw a ha _ hexit_eq
        (show x.1 < blkU ν w a from hzu)).2)
      (fun hzv ↦ (downFlush_eq_right hw a ha _ (show blkV ν w a + 1 < x.1 from hzv)).2)
  · change T.colRowSlice (blkV ν w a + 1) = botK A_red d_star
    rw [hstar_T, hAred_eq, hd_eq]; exact hcomm_sb
  · change T'.colRowSlice (blkU ν w a) = A_red \ botK A_red (A_red.card - d_star)
    rw [← hstar_T'_top, hstar_T', hcomm_sa, hcard_Ared, hAred_eq, hd_eq]; congr 2; omega
  · change (T'.colRowSlice (blkV ν w a + 1 - i.1)).filter (· ≤ a.1) =
        (T.colRowSlice (blkV ν w a - i.1)).filter (· ≤ a.1) ∧ _
    have hforb_star := forbStep_botK_eq hbef.1
    have hbot_eq : (T'.colRowSlice (blkV ν w a + 1 - i.1)).filter (· ≤ a.1) =
        (T.colRowSlice (blkV ν w a - i.1)).filter (· ≤ a.1) := by
      have hva := (blockBeforeValid_iff_blockAfterValid hN hR hA hF0A hd_pos).mp hbef
      have hvb : BlockSweepValid (blkN ν w a) (blkR ν w a) (blkNeed hw a ha T.orderedColCount)
          (blkATop ν w a T.orderedColCount) (blkF0 ν w a T.orderedColCount ∪
            botK (blkATop ν w a T.orderedColCount) (blkDStar hw a ha T.orderedColCount - 1)) i.1 :=
        fun j hj ↦ by have hv := hbef.2 j (hj.trans i.isLt); rwa [hforb_star] at hv
      have hF0 : blkF0 ν w a T.orderedColCount =
          blkF0 ν w a T.orderedColCount ∪ botK (blkATop ν w a T.orderedColCount) 0 := by simp
      have hv0 : BlockSweepValid (blkN ν w a) (blkR ν w a) (blkNeed hw a ha T.orderedColCount)
          (blkATop ν w a T.orderedColCount)
          (blkF0 ν w a T.orderedColCount ∪ botK (blkATop ν w a T.orderedColCount) 0) i.1 :=
        fun j hj ↦ by have hv := hva.1 j (hj.trans i.isLt); rwa [← hF0]
      have h1 := blockSweepForb_filter_le_eq hN hR hA hF0A i.isLt.le hvb
      have h2 := blockSweepForb_filter_le_eq hN hR hA hF0A i.isLt.le hv0
      rw [← hF0] at h2
      have hrs_eq : blkR ν w a i \ blockSweepForb (blkN ν w a) (blkR ν w a)
            (blkNeed hw a ha T.orderedColCount) (blkATop ν w a T.orderedColCount)
            (blkF0 ν w a T.orderedColCount) i.1 =
          blkR ν w a i \ blockSweepForb (blkN ν w a) (blkR ν w a)
            (blkNeed hw a ha T.orderedColCount) (blkATop ν w a T.orderedColCount)
            (blkF0 ν w a T.orderedColCount ∪ forbStep (botK (blkATop ν w a T.orderedColCount)
              (blkDStar hw a ha T.orderedColCount))) i.1 := by
        rw [hforb_star]; ext z; simp only [mem_sdiff]
        refine and_congr_right fun hzR ↦ not_congr ?_
        have hza : z ≤ a.1 := hR i z hzR
        have hmem_iff : ∀ s : Finset ℕ, z ∈ s ↔ z ∈ s.filter (· ≤ a.1) :=
          fun s ↦ ⟨fun h ↦ mem_filter.mpr ⟨h, hza⟩, fun h ↦ (mem_filter.mp h).1⟩
        rw [hmem_iff, hmem_iff (blockSweepForb _ _ _ _ (_ ∪ _) _), h1, h2]
      rw [hsa_i i, hsb_i i]; dsimp only [blkN]
      rw [filter_le_blockColSlice_empty (hR i) hA, filter_le_blockColSlice_empty (hR i) hA, hrs_eq]
    refine ⟨hbot_eq, fun hemp ↦ ?_, fun hne ↦ ?_⟩
    · by_cases hle : blkNeed hw a ha T.orderedColCount i ≤
          (blockAvailRel (blkN ν w a) (blkR ν w a) (blkNeed hw a ha T.orderedColCount)
            ((blkF0 ν w a T.orderedColCount).filter (· ≤ a.1)) i).card
      · change T'.colRowSlice (blkV ν w a + 1 - i.1) = T.colRowSlice (blkV ν w a - i.1)
        rw [hsa_i i, hsb_i i]; exact (hcomm_eq i hle).symm
      · exfalso
        have hovf := not_le.mp hle
        have h1 := (hcomm_ovf i hovf).1
        dsimp only at h1
        change (T.colRowSlice (blkV ν w a - i.1)).filter (a.1 < ·) = ∅ at hemp
        rw [← hsb_i i, hemp, ← hAred_eq] at h1
        have hstep := blockPrefixLoss_add_ovf_le (blkN ν w a) (blkR ν w a)
          (blkNeed hw a ha T.orderedColCount) ((blkF0 ν w a T.orderedColCount).filter (· ≤ a.1))
          (show i.1 < blkL ν w a from i.isLt) hovf
        have hovf_pos : 0 < blockOvf (blkN ν w a) (blkR ν w a)
            (blkNeed hw a ha T.orderedColCount)
            ((blkF0 ν w a T.orderedColCount).filter (· ≤ a.1)) i :=
          Nat.sub_pos_of_lt hovf
        have hne' := botK_nonempty (s := A_red \ botK A_red
            ((blkDStar hw a ha T.orderedColCount - 1) + blockPrefixLoss (blkN ν w a) (blkR ν w a)
              (blkNeed hw a ha T.orderedColCount)
              ((blkF0 ν w a T.orderedColCount).filter (· ≤ a.1)) i.1))
          hovf_pos (by rw [card_sdiff_botK, hcard_Ared]; omega)
        exact hne'.ne_empty h1.symm
    · by_cases hle : blkNeed hw a ha T.orderedColCount i ≤
          (blockAvailRel (blkN ν w a) (blkR ν w a) (blkNeed hw a ha T.orderedColCount)
            ((blkF0 ν w a T.orderedColCount).filter (· ≤ a.1)) i).card
      · exfalso
        have hvb : BlockSweepValid (blkN ν w a) (blkR ν w a) (blkNeed hw a ha T.orderedColCount)
            (blkATop ν w a T.orderedColCount) (blkF0 ν w a T.orderedColCount ∪
              botK (blkATop ν w a T.orderedColCount) (blkDStar hw a ha T.orderedColCount - 1))
            (blkL ν w a) := by have hv := hbef.2; rwa [hforb_star] at hv
        have hcs := blockColSlice_eq_of_valid hN hR hA hF0A hvb i
        dsimp only at hcs
        rcases hne with ⟨y, hy⟩
        change y ∈ (T.colRowSlice (blkV ν w a - i.1)).filter (a.1 < ·) at hy
        rw [hsb_i i, hforb_star, hcs, ite_eq_left hle, mem_filter] at hy
        rcases mem_union.mp hy.1 with h1 | h2
        · exact not_lt_of_ge (hN i y (sdiff_subset h1)) hy.2
        · exact not_lt_of_ge (hR i y (sdiff_subset (botK_subset _ _ h2))) hy.2
      · obtain ⟨hb1, ha1⟩ := hcomm_ovf i (not_le.mp hle)
        dsimp only at hb1 ha1
        refine ⟨blockPrefixLoss (blkN ν w a) (blkR ν w a) (blkNeed hw a ha T.orderedColCount)
            ((blkF0 ν w a T.orderedColCount).filter (· ≤ a.1)) i.1,
          blockOvf (blkN ν w a) (blkR ν w a) (blkNeed hw a ha T.orderedColCount)
            ((blkF0 ν w a T.orderedColCount).filter (· ≤ a.1)) i, ?_, ?_⟩
        · change (T.colRowSlice (blkV ν w a - i.1)).filter (a.1 < ·) = _
          rw [hsb_i i, hb1, ← hAred_eq, hd_eq]
        · change (T'.colRowSlice (blkV ν w a + 1 - i.1)).filter (a.1 < ·) = _
          rw [hsa_i i, ha1, ← hAred_eq]

end UnitColumnShift

/-! ### Unreduced Vertical Flushing Bijection across Arbitrary Increment Vectors -/

section VerticalFlushing

private lemma exists_orderedColCount_iff_zero {n : ℕ} {ν : Fin (n + 1) → ℕ} :
    ∀ (K : ℕ) (w : Fin n → ℕ) (hw : IsIncrementVec ν w), ∑ i : Fin n, w i = K →
      ∀ c : Fin (NuPath.eastCount ν + 1) → ℕ,
        (∃ T : WeightNuTree ν w hw, T.orderedColCount = c) ↔
          (∃ T₀ : WeightNuTree ν 0 (IsIncrementVec.zero ν), T₀.orderedColCount = c) := by
  intro K; induction K using Nat.strongRecOn with
  | ind K ih =>
    intro w hw hK c
    by_cases hall : ∀ a : Fin n, w a = 0
    · have hw0 : w = 0 := funext hall; subst hw0; rfl
    · push Not at hall; rcases hall with ⟨a, hwa⟩
      have ha : 1 ≤ w a := Nat.pos_of_ne_zero hwa
      have hsplit : ∑ i : Fin n, w i = w a + ∑ i ∈ Finset.univ.erase a, w i :=
        (add_sum_erase Finset.univ w (mem_univ a)).symm
      have hsplit' : ∑ i : Fin n, Function.update w a (w a - 1) i =
          (w a - 1) + ∑ i ∈ Finset.univ.erase a, w i := by
        rw [← add_sum_erase Finset.univ _ (mem_univ a), Function.update_self]
        congr 1; exact sum_congr rfl fun i hi ↦ Function.update_of_ne (mem_erase.mp hi).1 _ _
      exact (exists_weightNuTree_orderedColCount_update_sub_one_iff hw a ha c).trans
        (ih _ (by omega) (Function.update w a (w a - 1)) (hw.update_sub_one a) rfl c)

/-- The set of ordered column vectors of `WeightNuTree ν w hw` is independent of the increment
vector `w`. -/
theorem exists_weightNuTree_orderedColCount_iff_eq {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) :
    (∃ T : WeightNuTree ν w hw, T.orderedColCount = c) ↔
      (∃ T' : WeightNuTree ν w' hw', T'.orderedColCount = c) :=
  (exists_orderedColCount_iff_zero (∑ i, w i) w hw rfl c).trans
    (exists_orderedColCount_iff_zero (∑ i, w' i) w' hw' rfl c).symm

/-- For any two increment vectors `(w, hw)` and `(w', hw')` with respect to `ν` and every
`T : WeightNuTree ν w hw`, there exists a unique `T' : WeightNuTree ν w' hw'` such that
`T.orderedColCount = T'.orderedColCount`. -/
theorem WeightNuTree.existsUnique_orderedColCount_eq {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (T : WeightNuTree ν w hw) :
    ∃! T' : WeightNuTree ν w' hw', T.orderedColCount = T'.orderedColCount := by
  obtain ⟨T', hT'⟩ :=
    (exists_weightNuTree_orderedColCount_iff_eq hw hw' T.orderedColCount).mp ⟨T, rfl⟩
  exact ⟨T', hT'.symm, fun S hS ↦
    WeightNuTree.orderedColCount_injective hw' (hS.symm.trans hT'.symm)⟩

/-- Unreduced vertical flushing bijection `WeightNuTree ν w hw ≃ WeightNuTree ν w' hw'` sending
each $(\delta, \nu)$-tree `T` to the unique $(\delta', \nu)$-tree preserving `orderedColCount`. -/
noncomputable def unreducedVerticalFlushEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') :
    WeightNuTree ν w hw ≃ WeightNuTree ν w' hw' where
  toFun T := (T.existsUnique_orderedColCount_eq hw hw').exists.choose
  invFun T' := (T'.existsUnique_orderedColCount_eq hw' hw).exists.choose
  left_inv T := by
    have h1 := (T.existsUnique_orderedColCount_eq hw hw').exists.choose_spec
    have h2 := ((T.existsUnique_orderedColCount_eq hw hw').exists.choose
      |>.existsUnique_orderedColCount_eq hw' hw).exists.choose_spec
    exact WeightNuTree.orderedColCount_injective hw (h2.symm.trans h1.symm)
  right_inv T' := by
    have h1 := (T'.existsUnique_orderedColCount_eq hw' hw).exists.choose_spec
    have h2 := ((T'.existsUnique_orderedColCount_eq hw' hw).exists.choose
      |>.existsUnique_orderedColCount_eq hw hw').exists.choose_spec
    exact WeightNuTree.orderedColCount_injective hw' (h2.symm.trans h1.symm)

/-- `unreducedVerticalFlushEquiv hw hw'` preserves the ordered column vector. -/
@[simp, grind =] theorem orderedColCount_unreducedVerticalFlushEquiv {n : ℕ}
    {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w)
    (hw' : IsIncrementVec ν w') (T : WeightNuTree ν w hw) :
    (unreducedVerticalFlushEquiv hw hw' T).orderedColCount = T.orderedColCount :=
  (T.existsUnique_orderedColCount_eq hw hw').exists.choose_spec.symm

/-- Unique characterization of `unreducedVerticalFlushEquiv hw hw' T`. -/
theorem unreducedVerticalFlushEquiv_eq_iff {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (T : WeightNuTree ν w hw) (T' : WeightNuTree ν w' hw') :
    unreducedVerticalFlushEquiv hw hw' T = T' ↔ T.orderedColCount = T'.orderedColCount :=
  ⟨fun h ↦ h ▸ (orderedColCount_unreducedVerticalFlushEquiv hw hw' T).symm, fun h ↦
    WeightNuTree.orderedColCount_injective hw'
      ((orderedColCount_unreducedVerticalFlushEquiv hw hw' T).trans h)⟩

/-- At `w' = w`, `unreducedVerticalFlushEquiv hw hw` is the identity. -/
@[simp, grind =] theorem unreducedVerticalFlushEquiv_refl {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (T : WeightNuTree ν w hw) :
    unreducedVerticalFlushEquiv hw hw T = T :=
  (unreducedVerticalFlushEquiv_eq_iff hw hw T T).mpr rfl

/-- Symmetry of `unreducedVerticalFlushEquiv`: its inverse is `unreducedVerticalFlushEquiv hw' hw`.
-/
@[simp, grind =] theorem unreducedVerticalFlushEquiv_symm {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') :
    (unreducedVerticalFlushEquiv hw hw').symm = unreducedVerticalFlushEquiv hw' hw := rfl

/-- Composition of `unreducedVerticalFlushEquiv` across three increment vectors. -/
@[simp, grind =] theorem unreducedVerticalFlushEquiv_trans {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' w'' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (hw'' : IsIncrementVec ν w'') (T : WeightNuTree ν w hw) :
    unreducedVerticalFlushEquiv hw' hw'' (unreducedVerticalFlushEquiv hw hw' T) =
      unreducedVerticalFlushEquiv hw hw'' T :=
  (unreducedVerticalFlushEquiv_eq_iff hw' hw'' _ _).mpr
    ((orderedColCount_unreducedVerticalFlushEquiv hw hw' T).trans
      (orderedColCount_unreducedVerticalFlushEquiv hw hw'' T).symm)

end VerticalFlushing

/-! ### Characterization of Column Vectors of $(\delta, \nu)$-Trees -/

section ColumnVectorCharacterization

/-- Congruence of `IsMaximalCompatible` across equal paths and ambient Ferrers sets. -/
theorem WeightNuTree.isMaximalCompatible_congr {n : ℕ} {η₁ η₂ : Fin (n + 1) → ℕ} (hη : η₁ = η₂)
    {D₁ D₂ : Finset (ℕ × ℕ)} (hD : D₁ = D₂) {S : Finset (ℕ × ℕ)} :
    IsMaximalCompatible η₁ D₁ S ↔ IsMaximalCompatible η₂ D₂ S := by
  subst hη hD; rfl

/-- Canonical equivalence identifying $(\delta^{\max}, \nu)$-trees with classical $\nu$-trees via
`checkNu_max` and `weightFerrersFinset_max`. -/
def WeightNuTree.equivNuTreeMax {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    WeightNuTree ν (fun i ↦ ν i.succ) (IsIncrementVec.max ν) ≃ NuTree ν where
  toFun T :=
    { nodes := T.nodes
      isMaximal := (WeightNuTree.isMaximalCompatible_congr (checkNu_max ν)
        (Papers.arxiv_2305_02250.weightFerrersFinset_max ν)).mp T.isMaximal }
  invFun T :=
    { nodes := T.nodes
      isMaximal := (WeightNuTree.isMaximalCompatible_congr (checkNu_max ν)
        (Papers.arxiv_2305_02250.weightFerrersFinset_max ν)).mpr T.isMaximal }
  left_inv _ := WeightNuTree.ext rfl
  right_inv _ := NuTree.ext rfl

@[simp, grind =] theorem WeightNuTree.nodes_equivNuTreeMax {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (T : WeightNuTree ν (fun i ↦ ν i.succ) (IsIncrementVec.max ν)) :
    (WeightNuTree.equivNuTreeMax ν T).nodes = T.nodes := rfl

@[simp, grind =] theorem WeightNuTree.nodes_equivNuTreeMax_symm {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (T : NuTree ν) : ((WeightNuTree.equivNuTreeMax ν).symm T).nodes = T.nodes := rfl

private lemma colCount_equivNuTreeMax_eq_orderedColCount {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (T : WeightNuTree ν (fun i ↦ ν i.succ) (IsIncrementVec.max ν))
    (i : Fin (NuPath.eastCount ν + 1)) :
    (WeightNuTree.equivNuTreeMax ν T).colCount i = T.orderedColCount i := by
  rw [NuTree.colCount_def, NuTree.colFinset_def, WeightNuTree.nodes_equivNuTreeMax,
    WeightNuTree.orderedColCount_def, WeightNuTree.orderedColFinset_def]
  congr 2; ext p; simp only [mem_filter, colOrder_max, Fin.val_rev]
  have hi := i.isLt
  exact ⟨fun ⟨hp, h1⟩ ↦ ⟨hp, by omega⟩, fun ⟨hp, h1⟩ ↦ ⟨hp, by omega⟩⟩

private lemma rowCount_equivNuTreeMax_symm {n : ℕ} (ν : Fin (n + 1) → ℕ) (T : NuTree ν) :
    ((WeightNuTree.equivNuTreeMax ν).symm T).rowCount = T.rowCount := by
  ext i
  rw [WeightNuTree.rowCount_def, WeightNuTree.rowFinset_def,
    WeightNuTree.nodes_equivNuTreeMax_symm, NuTree.rowCount_def, NuTree.rowFinset_def]

/-- Characterization of ordered column vectors of $(\delta, \nu)$-trees: a vector
`c : Fin (NuPath.eastCount ν + 1) → ℕ` equals `T.orderedColCount` for some `T : WeightNuTree ν w hw`
if and only if `∑_{i ≤ j} c i ≤ ∑_{i ≤ j} (reverseNuPath ν) i` for all `j` and
`∑ i, c i = ∑ i, reverseNuPath ν i`. -/
theorem exists_weightNuTree_orderedColCount_iff {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w)
    (c : Fin (NuPath.eastCount ν + 1) → ℕ) :
    (∃ T : WeightNuTree ν w hw, T.orderedColCount = c) ↔
      (∀ j : Fin (NuPath.eastCount ν + 1),
        TauCeti.prefixSum (j.1 + 1) c ≤ TauCeti.prefixSum (j.1 + 1) (reverseNuPath ν)) ∧
      ∑ i, c i = ∑ i, reverseNuPath ν i := by
  refine (exists_weightNuTree_orderedColCount_iff_eq hw (IsIncrementVec.max ν) c).trans
    (Iff.trans ?_ (exists_weightNuTree_rowCount_iff (IsIncrementVec.max (reverseNuPath ν)) c))
  let e : WeightNuTree ν (fun i ↦ ν i.succ) (IsIncrementVec.max ν) ≃
      WeightNuTree (reverseNuPath ν) (fun i ↦ reverseNuPath ν i.succ)
        (IsIncrementVec.max (reverseNuPath ν)) :=
    (WeightNuTree.equivNuTreeMax ν).trans
      ((NuTree.reverseEquiv ν).trans (WeightNuTree.equivNuTreeMax (reverseNuPath ν)).symm)
  have hvec : ∀ T : WeightNuTree ν (fun i ↦ ν i.succ) (IsIncrementVec.max ν),
      (e T).rowCount = T.orderedColCount := fun T ↦ funext fun i ↦ by
    dsimp only [e, Equiv.trans_apply]
    rw [rowCount_equivNuTreeMax_symm, NuTree.reverseEquiv_apply]
    exact ((NuTree.row_reverseTree_eq_col (WeightNuTree.equivNuTreeMax ν T) i).2).trans
      (colCount_equivNuTreeMax_eq_orderedColCount ν T i)
  exact ⟨fun ⟨T, hT⟩ ↦ ⟨e T, (hvec T).trans hT⟩, fun ⟨R, hR⟩ ↦
    ⟨e.symm R, by rw [← hvec (e.symm R), e.apply_symm_apply, hR]⟩⟩

/-- Every `T : WeightNuTree ν w hw` has prefix sums of `T.orderedColCount` dominated by prefix sums
of `reverseNuPath ν`. -/
theorem WeightNuTree.prefixSum_orderedColCount_le {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw)
    (j : Fin (NuPath.eastCount ν + 1)) :
    TauCeti.prefixSum (j.1 + 1) T.orderedColCount ≤ TauCeti.prefixSum (j.1 + 1) (reverseNuPath ν) :=
  ((exists_weightNuTree_orderedColCount_iff hw T.orderedColCount).mp ⟨T, rfl⟩).1 j

/-- Equivalence between `WeightNuTree ν w hw` and ordered column vectors dominated in prefix sums by
`reverseNuPath ν` with total sum `∑ i, reverseNuPath ν i`. -/
noncomputable def WeightNuTree.orderedColCountEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) :
    WeightNuTree ν w hw ≃
      { c : Fin (NuPath.eastCount ν + 1) → ℕ //
        (∀ j : Fin (NuPath.eastCount ν + 1),
          TauCeti.prefixSum (j.1 + 1) c ≤ TauCeti.prefixSum (j.1 + 1) (reverseNuPath ν)) ∧
        ∑ i, c i = ∑ i, reverseNuPath ν i } where
  toFun T := ⟨T.orderedColCount,
    (exists_weightNuTree_orderedColCount_iff hw T.orderedColCount).mp ⟨T, rfl⟩⟩
  invFun c := ((exists_weightNuTree_orderedColCount_iff hw c.1).mpr c.2).choose
  left_inv T := WeightNuTree.orderedColCount_injective hw
    (((exists_weightNuTree_orderedColCount_iff hw T.orderedColCount).mpr
      ((exists_weightNuTree_orderedColCount_iff hw T.orderedColCount).mp ⟨T, rfl⟩)).choose_spec)
  right_inv c := Subtype.ext ((exists_weightNuTree_orderedColCount_iff hw c.1).mpr c.2).choose_spec

/-- Forward evaluation of `WeightNuTree.orderedColCountEquiv`. -/
@[grind =] theorem WeightNuTree.orderedColCountEquiv_apply {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (T : WeightNuTree ν w hw) :
    (WeightNuTree.orderedColCountEquiv hw T).1 = T.orderedColCount := rfl

end ColumnVectorCharacterization

/-! ### Benchmark Witness on $\nu = ENEEN = (1, 2, 0)$ -/

section Benchmarks

private lemma eastCount_eneen : NuPath.eastCount ![1, 2, 0] = 3 := by
  rw [NuPath.eastCount_def]; decide

private lemma sum_fin_succ_eq_three {m : ℕ} (hm : m = 3) (f : Fin (m + 1) → ℕ) :
    ∑ i : Fin (m + 1), f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  subst hm; simp [Fin.sum_univ_four, add_assoc]

private lemma prefixSum_eq_of_eq_three {m : ℕ} (hm : m = 3) (k : ℕ) (f : Fin (m + 1) → ℕ) :
    TauCeti.prefixSum k f =
      (if 0 < k then f ⟨0, by omega⟩ else 0) + (if 1 < k then f ⟨1, by omega⟩ else 0) +
      (if 2 < k then f ⟨2, by omega⟩ else 0) + (if 3 < k then f ⟨3, by omega⟩ else 0) := by
  subst hm; rw [TauCeti.prefixSum_def, Finset.sum_filter]; simp [Fin.sum_univ_four, add_assoc]

private lemma reverseNuPath_eneen_apply' (i : Fin ((∑ r : Fin 3, (![1, 2, 0] : Fin 3 → ℕ) r) + 1)) :
    reverseNuPath ![1, 2, 0] i = if i.1 = 0 ∨ i.1 = 2 then 1 else 0 := by
  have hm : ∑ r : Fin 3, (![1, 2, 0] : Fin 3 → ℕ) r = 3 := eastCount_eneen
  have hp0 : TauCeti.prefixSum 1 (![1, 2, 0] : Fin 3 → ℕ) = 1 := by
    rw [TauCeti.prefixSum_def, Finset.sum_filter]; decide
  have hp1 : TauCeti.prefixSum 2 (![1, 2, 0] : Fin 3 → ℕ) = 3 := by
    rw [TauCeti.prefixSum_def, Finset.sum_filter]; decide
  let iv : ℕ := i.1
  have hi : iv < 4 := lt_of_lt_of_eq i.isLt (congrArg (· + 1) hm)
  rw [reverseNuPath_apply]
  change (Finset.univ.filter fun k : Fin 2 ↦
    TauCeti.prefixSum (k.1 + 1) (![1, 2, 0] : Fin 3 → ℕ) =
      (∑ r : Fin 3, (![1, 2, 0] : Fin 3 → ℕ) r) - iv).card = if iv = 0 ∨ iv = 2 then 1 else 0
  rw [hm, Finset.card_filter, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, zero_add, hp0, hp1]
  split_ifs <;> omega

private lemma reverseNuPath_eneen_apply (i : Fin (NuPath.eastCount ![1, 2, 0] + 1)) :
    reverseNuPath ![1, 2, 0] i = if i.1 = 0 ∨ i.1 = 2 then 1 else 0 :=
  reverseNuPath_eneen_apply' i

/-- Concrete witness on `ν = ![1, 2, 0]` (`ENEEN`) for all three increment vectors `![2, 0]`,
`![1, 0]`, and `![0, 0]`: verifies that `c = (0, 1, 0, 1)` satisfies the prefix-sum and total-sum
conditions against `reverseNuPath ![1, 2, 0] = (1, 0, 1, 0)` and corresponds to a unique
`WeightNuTree` for each increment vector, while `(1, 1, 0, 0)` arises for none. -/
theorem columnVectors_eneen_fig7_benchmark :
    let ν : Fin 3 → ℕ := ![1, 2, 0]
    let c : Fin (NuPath.eastCount ν + 1) → ℕ := fun i ↦ if i.1 = 1 ∨ i.1 = 3 then 1 else 0
    let c_bad : Fin (NuPath.eastCount ν + 1) → ℕ := fun i ↦ if i.1 ≤ 1 then 1 else 0
    have hw₂ : IsIncrementVec ν ![2, 0] := by intro i; fin_cases i <;> decide
    have hw₁ : IsIncrementVec ν ![1, 0] := by intro i; fin_cases i <;> decide
    have hw₀ : IsIncrementVec ν ![0, 0] := by intro i; fin_cases i <;> decide
    (∀ i : Fin (NuPath.eastCount ν + 1),
        reverseNuPath ν i = if i.1 = 0 ∨ i.1 = 2 then 1 else 0) ∧
      ((∀ j : Fin (NuPath.eastCount ν + 1),
          TauCeti.prefixSum (j.1 + 1) c ≤ TauCeti.prefixSum (j.1 + 1) (reverseNuPath ν)) ∧
        ∑ i, c i = ∑ i, reverseNuPath ν i) ∧
      (∃! T : WeightNuTree ν ![2, 0] hw₂, T.orderedColCount = c) ∧
      (∃! T : WeightNuTree ν ![1, 0] hw₁, T.orderedColCount = c) ∧
      (∃! T : WeightNuTree ν ![0, 0] hw₀, T.orderedColCount = c) ∧
      ¬ (∃ T : WeightNuTree ν ![1, 0] hw₁, T.orderedColCount = c_bad) := by
  intro ν c c_bad hw₂ hw₁ hw₀
  have hsum_eneen : (∑ r : Fin 3, (![1, 2, 0] : Fin 3 → ℕ) r) = 3 := eastCount_eneen
  have hcond : (∀ j : Fin (NuPath.eastCount ν + 1),
      TauCeti.prefixSum (j.1 + 1) c ≤ TauCeti.prefixSum (j.1 + 1) (reverseNuPath ν)) ∧
      ∑ i, c i = ∑ i, reverseNuPath ν i := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj : j.1 < 4 := lt_of_lt_of_eq j.isLt (congrArg (· + 1) eastCount_eneen)
      dsimp only [ν]
      rw [prefixSum_eq_of_eq_three eastCount_eneen, prefixSum_eq_of_eq_three hsum_eneen]
      dsimp only [c]; simp only [reverseNuPath_eneen_apply']
      norm_num; split_ifs <;> omega
    · dsimp only [ν]
      rw [sum_fin_succ_eq_three eastCount_eneen, sum_fin_succ_eq_three hsum_eneen]
      dsimp only [c]; simp only [reverseNuPath_eneen_apply']; norm_num
  have hexUnique : ∀ {w : Fin 2 → ℕ} (hw : IsIncrementVec ν w),
      ∃! T : WeightNuTree ν w hw, T.orderedColCount = c := fun hw ↦ by
    obtain ⟨T, hT⟩ := (exists_weightNuTree_orderedColCount_iff hw c).mpr hcond
    exact ⟨T, hT, fun S hS ↦ WeightNuTree.orderedColCount_injective hw (hS.trans hT.symm)⟩
  refine ⟨reverseNuPath_eneen_apply, hcond, hexUnique hw₂, hexUnique hw₁, hexUnique hw₀,
    fun hbad ↦ ?_⟩
  have hle := ((exists_weightNuTree_orderedColCount_iff hw₁ c_bad).mp hbad).1
    ⟨1, by rw [eastCount_eneen]; omega⟩
  dsimp only [ν] at hle
  rw [prefixSum_eq_of_eq_three eastCount_eneen, prefixSum_eq_of_eq_three hsum_eneen] at hle
  dsimp only [c_bad] at hle; simp only [reverseNuPath_eneen_apply'] at hle
  norm_num at hle

end Benchmarks

end Papers.arxiv_2305_02250
