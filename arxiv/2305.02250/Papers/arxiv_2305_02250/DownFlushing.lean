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

public import Papers.arxiv_2305_02250.ColumnOrder
public import Papers.arxiv_2305_02250.FlushBlockShift

/-!
# Down Flushing and Reduced Down Flushing Reconstruction of $(\delta, \nu)$-Trees

Given a fixed lattice path $\nu = (\nu_0, \dots, \nu_n)$ with East count
$m = \mathrm{NuPath.eastCount}\,\nu$ and an increment vector $\delta = (\delta_1, \dots, \delta_n)$
(`w : Fin n → ℕ`), this module formalizes the **down flushing** and **reduced down flushing**
reconstruction algorithms on $(\delta, \nu)$-trees from `arXiv:2305.02250v1`
(`alt-nu-tamari.tex`, Sections 5.2–5.3, Lemma 5.7 lines 1163–1188
and Lemma 5.11 lines 1314–1344):

- **Down flushing (`downFlushForb`, `downFlushCol`, `downFlushForb_of_tree`,
  `downFlushCol_eq_of_tree`, `WeightNuTree.orderedColCount_injective`)**: reconstructs any
  $(\delta, \nu)$-tree $T$ from right to left and bottom to top from its column counts, avoiding
  rows strictly below the topmost node of any previously visited column, proving Lemma 5.7.
- **Reduced down flushing (`reducedDownFlushForb`, `reducedDownFlushNonRel`,
  `reducedDownFlushRel`, `reducedDownFlushCol`, `reducedDownFlushForb_of_tree`,
  `reducedDownFlushCol_eq_of_tree`, `WeightNuTree.reducedColCount_injective`)**: reconstructs any
  $(\delta, \nu)$-tree $T$ solely from its reduced column counts by greedily including all
  unforbidden non-relevant row-leftmost points in each column before placing the bottommost
  available relevant points, proving Lemma 5.11.
- **Tree synthesis from admissible count vectors (`downFlushForb_eq_sliceForb`,
  `exists_weightNuTree_of_downFlush_fit`, `reducedDownFlushForb_eq_sliceForb`,
  `exists_weightNuTree_of_reducedDownFlush_fit`)**: bridges `downFlushCol` and
  `reducedDownFlushCol` with `sliceForb` and `sliceNodes` from `FlushBlockShift`, producing a
  genuine `WeightNuTree ν w hw` whenever every step's `botK` selection fits inside the available
  column slice.

## Main declarations

- `Papers.arxiv_2305_02250.downFlushForb`, `Papers.arxiv_2305_02250.downFlushCol`,
  `Papers.arxiv_2305_02250.downFlushForb_eq_sliceForb`,
  `Papers.arxiv_2305_02250.downFlushForb_of_tree`,
  `Papers.arxiv_2305_02250.downFlushCol_eq_of_tree`,
  `Papers.arxiv_2305_02250.WeightNuTree.orderedColCount_injective`,
  `Papers.arxiv_2305_02250.exists_weightNuTree_of_downFlush_fit`.
- `Papers.arxiv_2305_02250.reducedDownFlushForb`,
  `Papers.arxiv_2305_02250.reducedDownFlushNonRel`,
  `Papers.arxiv_2305_02250.reducedDownFlushRel`,
  `Papers.arxiv_2305_02250.reducedDownFlushCol`,
  `Papers.arxiv_2305_02250.reducedDownFlushForb_eq_sliceForb`,
  `Papers.arxiv_2305_02250.reducedDownFlushForb_of_tree`,
  `Papers.arxiv_2305_02250.reducedDownFlushCol_eq_of_tree`,
  `Papers.arxiv_2305_02250.WeightNuTree.reducedColCount_injective`,
  `Papers.arxiv_2305_02250.exists_weightNuTree_of_reducedDownFlush_fit`.

## Source correspondence

Corresponds to `alt-nu-tamari.tex` (`arXiv:2305.02250v1`,
Sections 5.2–5.3):
- Lemma 5.7 (, lines 1163–1188): `downFlushForb`, `downFlushCol`,
  `downFlushForb_of_tree`, `downFlushCol_eq_of_tree`, `WeightNuTree.orderedColCount_injective`.
- Lemma 5.11 (, lines 1314–1344): `reducedDownFlushForb`,
  `reducedDownFlushNonRel`, `reducedDownFlushRel`, `reducedDownFlushCol`,
  `reducedDownFlushForb_of_tree`, `reducedDownFlushCol_eq_of_tree`,
  `WeightNuTree.reducedColCount_injective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02250

open PaperLib PaperLib.Combinatorics Finset

/-! ### Down Flushing and Reduced Down Flushing Reconstruction -/

section DownFlushing

private lemma notMem_forb_of_mem_tree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {x : ℕ} {p : ℕ × ℕ}
    (hpT : p ∈ T.nodes) (hpx : p.1 = x) :
    p.2 ∉ (Finset.Icc 0 n).filter fun y ↦
      ∃ r ∈ T.nodes, ∃ q ∈ T.nodes, x < r.1 ∧ r.1 = q.1 ∧ r.2 = y ∧ r.2 < q.2 := by
  intro hyf; rcases (mem_filter.mp hyf).2 with ⟨r, hrT, q, hqT, hxr, hrq, hrp, hrq2⟩
  refine T.toNuTree.compatible hpT hqT ((nuIncompatible_iff_corners
    (T.toNuTree.mem_ferrersFinset hpT) (T.toNuTree.mem_ferrersFinset hqT)).mpr
    ⟨Or.inl ⟨hpx.symm ▸ hxr.trans_eq hrq, hrp ▸ hrq2⟩, ?_⟩)
  rw [max_eq_right (hpx.symm ▸ hxr.le.trans_eq hrq), min_eq_left (hrp ▸ hrq2.le)]
  exact (Prod.ext hrq.symm hrp.symm : (q.1, p.2) = r) ▸
    Combinatorics.mem_ferrersFinset.mp (T.toNuTree.mem_ferrersFinset hrT)

private lemma flushForb_step_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {d : ℕ}
    (hd : d ≤ NuPath.eastCount ν) (forb col : Finset ℕ)
    (hforb : forb = (Finset.Icc 0 n).filter fun y ↦ ∃ p ∈ T.nodes, ∃ q ∈ T.nodes,
      NuPath.eastCount ν < p.1 + d ∧ p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2)
    (hcol : col = (T.nodes.filter fun p ↦ p.1 = NuPath.eastCount ν - d).image Prod.snd) :
    forb ∪ forbStep col =
      (Finset.Icc 0 n).filter fun y ↦ ∃ p ∈ T.nodes, ∃ q ∈ T.nodes,
        NuPath.eastCount ν < p.1 + (d + 1) ∧ p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2 := by
  ext y; rw [mem_union, mem_forbStep, hforb, hcol]
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro (⟨hy, p, hpT, q, hqT, hpd, hpq, hpy, hpq2⟩ |
      ⟨⟨p, ⟨hpT, hpx⟩, rfl⟩, z, ⟨q, ⟨hqT, hqx⟩, rfl⟩, hyz⟩)
    · exact ⟨hy, p, hpT, q, hqT, by omega, hpq, hpy, hpq2⟩
    · exact ⟨⟨Nat.zero_le _, (mem_weightFerrersFinset.mp (T.mem_weightFerrersFinset hpT)).1⟩,
        p, hpT, q, hqT, by omega, hpx.trans hqx.symm, rfl, hyz⟩
  · rintro ⟨hy, p, hpT, q, hqT, hpd, hpq, rfl, hpq2⟩
    rcases eq_or_lt_of_le (show NuPath.eastCount ν ≤ p.1 + d by omega) with heq | hlt
    · exact Or.inr ⟨⟨p, ⟨hpT, by omega⟩, rfl⟩, q.2, ⟨q, ⟨hqT, by omega⟩, rfl⟩, hpq2⟩
    · exact Or.inl ⟨hy, p, hpT, q, hqT, hlt, hpq, rfl, hpq2⟩

private lemma exists_incomp_sw_or_forbidden_of_notMem {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw)
    {x y : ℕ} (hxy : (x, y) ∈ weightFerrersFinset ν w) (hnot : (x, y) ∉ T.nodes) :
    (∃ q ∈ T.nodes, q.1 < x ∧ q.2 < y ∧ IsFerrersPoint (checkNu ν w) (x, q.2)) ∨
      (∃ p ∈ T.nodes, ∃ q ∈ T.nodes, x < p.1 ∧ p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2) := by
  let S := T.nodes.filter fun q ↦ x < q.1 ∧ y < q.2 ∧ IsFerrersPoint (checkNu ν w) (q.1, y)
  by_cases hS : S.Nonempty
  · rcases mem_image.mp (Finset.max'_mem _ (hS.image Prod.fst)) with ⟨q, hqS, hqx⟩
    rcases mem_filter.mp hqS with ⟨hqT, hxq, hyq, hfer_qy⟩
    have hq1_max : ∀ u ∈ S, u.1 ≤ q.1 := fun u hu ↦
      hqx ▸ Finset.le_max' _ u.1 (mem_image.mpr ⟨u, hu, rfl⟩)
    have hqy_wf : (q.1, y) ∈ weightFerrersFinset ν w := by
      rcases (isWeightFerrersPoint_iff ν w (x, y)).mp (mem_weightFerrersFinset.mp hxy) with
        ⟨hy, hlo, _⟩
      exact mem_weightFerrersFinset.mpr ⟨hy, hlo.trans hxq.le, hfer_qy.2⟩
    by_cases hmem : (q.1, y) ∈ T.nodes
    · exact Or.inr ⟨(q.1, y), hmem, q, hqT, hxq, rfl, rfl, hyq⟩
    · exfalso; obtain ⟨s, hsT, hincomp⟩ := T.isMaximal.exists_incompatible_of_notMem hqy_wf hmem
      rw [nuIncompatible_iff_corners (weightFerrersFinset_subset_ferrersFinset ν w hqy_wf)
        (T.toNuTree.mem_ferrersFinset hsT)] at hincomp
      rcases hincomp with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hbr⟩
      · rw [max_eq_right h1.le, min_eq_left h2.le] at hbr
        exact absurd (hq1_max s (mem_filter.mpr ⟨hsT, hxq.trans h1, h2, hbr⟩)) (not_le_of_gt h1)
      · rw [max_eq_left h1.le, min_eq_right h2.le] at hbr
        refine T.toNuTree.compatible hsT hqT ((nuIncompatible_iff_corners
          (T.toNuTree.mem_ferrersFinset hsT) (T.toNuTree.mem_ferrersFinset hqT)).mpr
          ⟨Or.inl ⟨h1, h2.trans hyq⟩, ?_⟩)
        rw [max_eq_right h1.le, min_eq_left (h2.trans hyq).le]; exact hbr
  · left; obtain ⟨q, hqT, hincomp⟩ := T.isMaximal.exists_incompatible_of_notMem hxy hnot
    rw [nuIncompatible_iff_corners (weightFerrersFinset_subset_ferrersFinset ν w hxy)
      (T.toNuTree.mem_ferrersFinset hqT)] at hincomp
    rcases hincomp with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hbr⟩
    · rw [max_eq_right h1.le, min_eq_left h2.le] at hbr
      exact absurd ⟨q, mem_filter.mpr ⟨hqT, h1, h2, hbr⟩⟩ hS
    · rw [max_eq_left h1.le, min_eq_right h2.le] at hbr; exact ⟨q, hqT, h1, h2, hbr⟩

private lemma flushForb_zero_empty_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) :
    (∅ : Finset ℕ) = (Finset.Icc 0 n).filter fun y ↦ ∃ p ∈ T.nodes, ∃ q ∈ T.nodes,
      NuPath.eastCount ν < p.1 + 0 ∧ p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2 := by
  ext y; simp only [notMem_empty, mem_filter, mem_Icc, false_iff, not_and]
  rintro _ ⟨p, hpT, _, _, hlt, _⟩
  have hp1 := T.toNuTree.fst_le (T.nodes_toNuTree ▸ hpT)
  rw [eastCount_checkNu hw] at hp1; omega

private lemma flushForb_filter_x_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν + 1)) :
    ((Finset.Icc 0 n).filter fun y ↦ ∃ p ∈ T.nodes, ∃ q ∈ T.nodes,
        NuPath.eastCount ν < p.1 + (NuPath.eastCount ν - x.1) ∧
          p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2) =
      (Finset.Icc 0 n).filter fun y ↦
        ∃ p ∈ T.nodes, ∃ q ∈ T.nodes, x.1 < p.1 ∧ p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2 := by
  ext y; simp only [mem_filter]
  have hx := Nat.lt_succ_iff.mp x.isLt
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩ <;>
    (rintro ⟨p, hp, q, hq, h1, h2⟩; exact ⟨p, hp, q, hq, by omega, h2⟩)

private lemma flushForb_step_tail_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {d : ℕ} (hd : ¬ d ≤ NuPath.eastCount ν) :
    ((Finset.Icc 0 n).filter fun y ↦ ∃ p ∈ T.nodes, ∃ q ∈ T.nodes,
        NuPath.eastCount ν < p.1 + d ∧ p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2) =
      (Finset.Icc 0 n).filter fun y ↦ ∃ p ∈ T.nodes, ∃ q ∈ T.nodes,
        NuPath.eastCount ν < p.1 + (d + 1) ∧ p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2 := by
  ext y; simp only [mem_filter, mem_Icc]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩ <;>
    (rintro ⟨p, hp, q, hq, h1, h2⟩; exact ⟨p, hp, q, hq, by omega, h2⟩)

private lemma eq_botK_treeSlice {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : ℕ) (P : ℕ × ℕ → Prop)
    [DecidablePred P] (S forb : Finset ℕ) (k : ℕ)
    (hS_sub : S ⊆ colRowFinset ν w x) (hP_of_S : ∀ z ∈ S, P (x, z))
    (hS_of_P : ∀ p ∈ T.nodes, p.1 = x → P p → p.2 ∈ S)
    (hk : k = (T.nodes.filter fun p ↦ p.1 = x ∧ P p).card)
    (hforb : forb = (Finset.Icc 0 n).filter fun y ↦
      ∃ p ∈ T.nodes, ∃ q ∈ T.nodes, x < p.1 ∧ p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2) :
    botK (S \ forb) k = (T.nodes.filter fun p ↦ p.1 = x ∧ P p).image Prod.snd := by
  let t : Finset ℕ := (T.nodes.filter fun p ↦ p.1 = x ∧ P p).image Prod.snd
  have ht_sub : t ⊆ S \ forb := fun y hy ↦ by
    rcases mem_image.mp hy with ⟨p, hp, rfl⟩; rw [mem_filter] at hp
    exact mem_sdiff.mpr ⟨hS_of_P p hp.1 hp.2.1 hp.2.2,
      hforb ▸ notMem_forb_of_mem_tree T hp.1 hp.2.1⟩
  have ht_card : t.card = k := by
    rw [hk]; refine card_image_of_injOn fun p hp q hq hpq ↦ ?_
    rw [mem_coe, mem_filter] at hp hq; exact Prod.ext (hp.2.1.trans hq.2.1.symm) hpq
  have hlt : ∀ y ∈ t, ∀ z ∈ (S \ forb) \ t, y < z := by
    intro y hy z hz
    rcases mem_image.mp hy with ⟨p, hp, rfl⟩; rw [mem_filter] at hp
    rw [mem_sdiff, mem_sdiff] at hz; rcases hz with ⟨⟨hzS, hz_nforb⟩, hz_nt⟩
    have hz_wf := mem_colRowFinset.mp (hS_sub hzS); by_contra hle; push Not at hle
    have hzx_not : (x, z) ∉ T.nodes := fun hmem ↦
      hz_nt (mem_image.mpr ⟨(x, z), mem_filter.mpr ⟨hmem, rfl, hP_of_S z hzS⟩, rfl⟩)
    have hlt_zy : z < p.2 := lt_of_le_of_ne hle fun heq ↦
      hzx_not ((Prod.ext hp.2.1.symm heq : (x, z) = p) ▸ hp.1)
    rcases exists_incomp_sw_or_forbidden_of_notMem T
        (mem_weightFerrersFinset.mpr hz_wf) hzx_not with
      ⟨q, hqT, hq1, hq2, hfer⟩ | ⟨r, hrT, q, hqT, hxr, hrq, hrz, hrq2⟩
    · refine T.toNuTree.compatible hqT hp.1 ((nuIncompatible_iff_corners
        (T.toNuTree.mem_ferrersFinset hqT) (T.toNuTree.mem_ferrersFinset hp.1)).mpr
        ⟨Or.inl ⟨hp.2.1.symm ▸ hq1, hq2.trans hlt_zy⟩, ?_⟩)
      rw [max_eq_right (hp.2.1.symm ▸ hq1.le), min_eq_left (hq2.trans hlt_zy).le]
      exact hp.2.1.symm ▸ hfer
    · exact hz_nforb (by rw [hforb, mem_filter]; exact ⟨mem_Icc.mpr
        ⟨Nat.zero_le _, ((isWeightFerrersPoint_iff ν w _).mp hz_wf).1⟩,
        r, hrT, q, hqT, hxr, hrq, hrz, hrq2⟩)
  exact (eq_botK_of_subset_of_card_of_lt ht_sub ht_card hlt).symm

private lemma eq_of_flushCol_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T₁ T₂ : WeightNuTree ν w hw)
    (F : WeightNuTree ν w hw → Fin (NuPath.eastCount ν + 1) → Finset ℕ)
    (hF : ∀ T x, F T x = (T.nodes.filter fun p ↦ p.1 = x.1).image Prod.snd)
    (heq : F T₁ = F T₂) : T₁ = T₂ := by
  ext ⟨x, y⟩
  have hmem : ∀ T : WeightNuTree ν w hw, (x, y) ∈ T.nodes ↔
      ∃ hx : x ≤ NuPath.eastCount ν, y ∈ F T ⟨x, Nat.lt_succ_of_le hx⟩ := fun T ↦
    ⟨fun hp ↦ by
      have hx := T.toNuTree.fst_le (T.nodes_toNuTree ▸ hp); rw [eastCount_checkNu hw] at hx
      exact ⟨hx, by rw [hF]; exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨hp, rfl⟩, rfl⟩⟩,
    fun ⟨_, hy⟩ ↦ by
      rw [hF, mem_image] at hy; rcases hy with ⟨p, hp, hpy⟩; rw [mem_filter] at hp
      exact (Prod.ext hp.2 hpy : p = (x, y)) ▸ hp.1⟩
  rw [hmem T₁, hmem T₂, heq]

/-- Rows forbidden at step `d` (before column `NuPath.eastCount ν - d`) during down flushing. -/
def downFlushForb {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (colNeed : Fin (NuPath.eastCount ν + 1) → ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | d + 1 =>
    if h : d ≤ NuPath.eastCount ν then
      let forb := downFlushForb ν w colNeed d
      let x : Fin (NuPath.eastCount ν + 1) := ⟨NuPath.eastCount ν - d, by omega⟩
      forb ∪ forbStep (botK (colRowFinset ν w x.1 \ forb) (colNeed x))
    else downFlushForb ν w colNeed d

@[simp, grind =] theorem downFlushForb_zero {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (colNeed : Fin (NuPath.eastCount ν + 1) → ℕ) : downFlushForb ν w colNeed 0 = ∅ := rfl

/-- `downFlushForb ν w colNeed` is monotone in `d`. -/
theorem downFlushForb_mono {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (colNeed : Fin (NuPath.eastCount ν + 1) → ℕ) {a b : ℕ} (hab : a ≤ b) :
    downFlushForb ν w colNeed a ⊆ downFlushForb ν w colNeed b := by
  refine monotone_nat_of_le_succ (fun d ↦ ?_) hab
  by_cases hd : d ≤ NuPath.eastCount ν
  · rw [downFlushForb, dite_eq_left hd]; exact subset_union_left
  · rw [downFlushForb, dite_eq_right hd]

/-- Rows placed in column `x : Fin (NuPath.eastCount ν + 1)` by down flushing. -/
def downFlushCol {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (colNeed : Fin (NuPath.eastCount ν + 1) → ℕ) (x : Fin (NuPath.eastCount ν + 1)) : Finset ℕ :=
  botK (colRowFinset ν w x.1 \ downFlushForb ν w colNeed (NuPath.eastCount ν - x.1)) (colNeed x)

/-- Definitional expansion of `downFlushCol`. -/
theorem downFlushCol_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (colNeed : Fin (NuPath.eastCount ν + 1) → ℕ) (x : Fin (NuPath.eastCount ν + 1)) :
    downFlushCol ν w colNeed x =
      botK (colRowFinset ν w x.1 \ downFlushForb ν w colNeed (NuPath.eastCount ν - x.1))
        (colNeed x) := rfl

/-- Bridge from step-indexed `downFlushForb` to column-indexed `sliceForb (downFlushCol ...)`. -/
theorem downFlushForb_eq_sliceForb {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (colNeed : Fin (NuPath.eastCount ν + 1) → ℕ) (x : Fin (NuPath.eastCount ν + 1)) :
    downFlushForb ν w colNeed (NuPath.eastCount ν - x.1) =
      sliceForb (downFlushCol ν w colNeed) x := by
  suffices ∀ d (x : Fin (NuPath.eastCount ν + 1)), d + x.1 = NuPath.eastCount ν →
      downFlushForb ν w colNeed d = sliceForb (downFlushCol ν w colNeed) x from
    this (NuPath.eastCount ν - x.1) x (Nat.sub_add_cancel (Nat.lt_succ_iff.mp x.isLt))
  intro d; induction d with
  | zero =>
    intro x hx; have hxl : x = Fin.last (NuPath.eastCount ν) := Fin.ext (by dsimp; omega)
    rw [downFlushForb_zero, hxl, sliceForb_last]
  | succ d ih =>
    intro x hx; have hd : d ≤ NuPath.eastCount ν := by omega
    let x' : Fin (NuPath.eastCount ν) := ⟨x.1, by omega⟩
    have hxc : x = x'.castSucc := rfl
    have hxs : (⟨NuPath.eastCount ν - d, by omega⟩ : Fin (NuPath.eastCount ν + 1)) = x'.succ :=
      Fin.ext (by dsimp [x']; omega)
    have hds : NuPath.eastCount ν - x'.succ.1 = d := by dsimp [x']; omega
    rw [downFlushForb, dite_eq_left hd]; dsimp only
    rw [hxc, sliceForb_castSucc, ← ih x'.succ (by dsimp [x']; omega)]
    congr 2; rw [downFlushCol_def, hds, hxs]
    congr 2; rw [show NuPath.eastCount ν - d = x'.succ.1 by dsimp [x']; omega]

private lemma downFlushCol_eq_of_forb {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν + 1))
    (hforb : downFlushForb ν w T.colCountForCol (NuPath.eastCount ν - x.1) =
      (Finset.Icc 0 n).filter fun y ↦
        ∃ p ∈ T.nodes, ∃ q ∈ T.nodes, x.1 < p.1 ∧ p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2) :
    downFlushCol ν w T.colCountForCol x = (T.nodes.filter fun p ↦ p.1 = x.1).image Prod.snd := by
  have heq := eq_botK_treeSlice T x.1 (fun _ ↦ True) (colRowFinset ν w x.1)
    (downFlushForb ν w T.colCountForCol (NuPath.eastCount ν - x.1)) (T.colCountForCol x)
    (Subset.refl _) (fun _ _ ↦ trivial)
    (fun p hpT hpx _ ↦ mem_colRowFinset.mpr
      (hpx ▸ mem_weightFerrersFinset.mp (T.mem_weightFerrersFinset hpT)))
    (by rw [T.colCountForCol_def]; congr 2; ext p; simp) hforb
  rw [downFlushCol_def, heq]; congr 1; ext p; simp

/-- At step `d`, `downFlushForb ν w T.colCountForCol d` consists of non-topmost node rows in
columns `> NuPath.eastCount ν - d`. -/
theorem downFlushForb_of_tree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (d : ℕ) :
    downFlushForb ν w T.colCountForCol d =
      (Finset.Icc 0 n).filter fun y ↦
        ∃ p ∈ T.nodes, ∃ q ∈ T.nodes,
          NuPath.eastCount ν < p.1 + d ∧ p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2 := by
  induction d with
  | zero => rw [downFlushForb_zero]; exact flushForb_zero_empty_eq T
  | succ d ih =>
    by_cases hd : d ≤ NuPath.eastCount ν
    · let x : Fin (NuPath.eastCount ν + 1) := ⟨NuPath.eastCount ν - d, by omega⟩
      have hdx : NuPath.eastCount ν - x.1 = d := by dsimp [x]; omega
      have hcol : botK (colRowFinset ν w x.1 \ downFlushForb ν w T.colCountForCol d)
          (T.colCountForCol x) = (T.nodes.filter fun p ↦ p.1 = x.1).image Prod.snd := by
        have hih : downFlushForb ν w T.colCountForCol (NuPath.eastCount ν - x.1) = _ :=
          hdx ▸ ih
        rw [← hdx, ← downFlushCol_def]
        exact downFlushCol_eq_of_forb T x (hih.trans (flushForb_filter_x_eq T x))
      rw [downFlushForb, dite_eq_left hd]; exact flushForb_step_eq T hd _ _ ih hcol
    · rw [downFlushForb, dite_eq_right hd, ih]; exact flushForb_step_tail_eq T hd

/-- Down flushing with `T.colCountForCol` recovers the node rows of `T` in every column `x`. -/
theorem downFlushCol_eq_of_tree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν + 1)) :
    downFlushCol ν w T.colCountForCol x = (T.nodes.filter fun p ↦ p.1 = x.1).image Prod.snd :=
  downFlushCol_eq_of_forb T x ((downFlushForb_of_tree T _).trans (flushForb_filter_x_eq T x))

/-- **Lemma 5.7**: a $(\delta, \nu)$-tree is uniquely determined by
its ordered column vector `T.orderedColCount`. -/
theorem WeightNuTree.orderedColCount_injective {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    Function.Injective (WeightNuTree.orderedColCount (hw := hw)) := fun T₁ T₂ h ↦
  eq_of_flushCol_eq T₁ T₂ (fun T ↦ downFlushCol ν w T.colCountForCol)
    (fun T ↦ downFlushCol_eq_of_tree T) (funext fun x ↦ by
      have hcol : T₁.colCountForCol = T₂.colCountForCol := funext fun y ↦ by
        rw [T₁.colCountForCol_eq_orderedColCount, T₂.colCountForCol_eq_orderedColCount, h]
      rw [hcol])

private lemma sliceForb_finCongr_eq {m₁ m₂ : ℕ} (hm : m₁ = m₂) (C : Fin (m₂ + 1) → Finset ℕ)
    (x : Fin (m₁ + 1)) :
    sliceForb (fun z : Fin (m₁ + 1) ↦ C (finCongr (congrArg (· + 1) hm) z)) x =
      sliceForb C (finCongr (congrArg (· + 1) hm) x) := by
  subst hm; rfl

private lemma sliceNodes_finCongr_eq {m₁ m₂ : ℕ} (hm : m₁ = m₂) (C : Fin (m₂ + 1) → Finset ℕ) :
    sliceNodes (fun z : Fin (m₁ + 1) ↦ C (finCongr (congrArg (· + 1) hm) z)) = sliceNodes C := by
  subst hm; rfl

private lemma filter_fst_sliceNodes {m : ℕ} (C : Fin (m + 1) → Finset ℕ) (x : Fin (m + 1)) :
    (sliceNodes C).filter (fun p ↦ p.1 = x.1) = (C x).image (fun y ↦ (x.1, y)) := by
  ext ⟨z, y⟩; simp only [mem_filter, mem_sliceNodes, mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨⟨hz, hy⟩, hzx⟩ ↦
      ⟨y, (show (⟨z, Nat.lt_succ_of_le hz⟩ : Fin (m + 1)) = x from Fin.ext hzx) ▸ hy,
        hzx.symm, rfl⟩,
    fun ⟨y', ⟨hy', hzx, hyy⟩⟩ ↦ ⟨⟨hzx ▸ Nat.lt_succ_iff.mp x.isLt, by
      subst hzx hyy; exact hy'⟩, hzx.symm⟩⟩

/-- If `colNeed` fits inside `colRowFinset ν w x.1 \ downFlushForb ...` at every column `x` and
sums to `NuPath.eastCount ν + n + 1`, then `sliceNodes (downFlushCol ν w colNeed)` forms a valid
`WeightNuTree ν w hw` whose `colCountForCol` equals `colNeed`. -/
theorem exists_weightNuTree_of_downFlush_fit {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (colNeed : Fin (NuPath.eastCount ν + 1) → ℕ)
    (hfit : ∀ x : Fin (NuPath.eastCount ν + 1),
      colNeed x ≤ (colRowFinset ν w x.1 \
        downFlushForb ν w colNeed (NuPath.eastCount ν - x.1)).card)
    (hsum : ∑ x : Fin (NuPath.eastCount ν + 1), colNeed x = NuPath.eastCount ν + n + 1) :
    ∃ T : WeightNuTree ν w hw,
      T.nodes = sliceNodes (downFlushCol ν w colNeed) ∧ T.colCountForCol = colNeed := by
  have hm := eastCount_checkNu hw
  let e : Fin (NuPath.eastCount (checkNu ν w) + 1) ≃ Fin (NuPath.eastCount ν + 1) :=
    finCongr (congrArg (· + 1) hm)
  let C := downFlushCol ν w colNeed
  let C' : Fin (NuPath.eastCount (checkNu ν w) + 1) → Finset ℕ := fun x ↦ C (e x)
  have hcol_eq : ∀ z : ℕ, ((Finset.Icc 0 n).filter fun y ↦ (z, y) ∈ weightFerrersFinset ν w) =
      colRowFinset ν w z := fun z ↦ by
    ext y; simp [colRowFinset_def]
  have hmax' : IsMaximalCompatible (checkNu ν w) (weightFerrersFinset ν w) (sliceNodes C') := by
    refine isMaximalCompatible_unreducedFlush (weightFerrersFinset_isLeftBoundedShape hw)
      C' (fun x ↦ colNeed (e x)) (fun x ↦ ?_) (fun x ↦ ?_) ?_
    · dsimp only [C', e]
      rw [hcol_eq, sliceForb_finCongr_eq hm C x, ← downFlushForb_eq_sliceForb]
      exact downFlushCol_def ν w colNeed (e x)
    · dsimp only [C', e]
      rw [hcol_eq, sliceForb_finCongr_eq hm C x, ← downFlushForb_eq_sliceForb]
      exact hfit (e x)
    · exact (Equiv.sum_comp e colNeed).trans (hm.symm ▸ hsum)
  dsimp only [C', e] at hmax'
  rw [sliceNodes_finCongr_eq hm C] at hmax'
  refine ⟨⟨sliceNodes C, hmax'⟩, rfl, funext fun x ↦ ?_⟩
  rw [WeightNuTree.colCountForCol_def]; dsimp only
  rw [filter_fst_sliceNodes C x, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  exact card_botK (hfit x)

/-- Rows forbidden at step `d` (before column `NuPath.eastCount ν - d`) during reduced down
flushing. -/
def reducedDownFlushForb {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (relNeed : Fin (NuPath.eastCount ν) → ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | d + 1 =>
    if h : d ≤ NuPath.eastCount ν then
      let forb := reducedDownFlushForb ν w relNeed d
      let x := NuPath.eastCount ν - d
      let nonRel := (Finset.Icc 0 n).filter fun y ↦ IsNonRelevantPoint ν w (x, y) ∧ y ∉ forb
      let rel := if hx : 1 ≤ x then
        botK (relColRowFinset ν w x \ forb) (relNeed ⟨x - 1, by omega⟩) else ∅
      forb ∪ forbStep (nonRel ∪ rel)
    else reducedDownFlushForb ν w relNeed d

@[simp, grind =] theorem reducedDownFlushForb_zero {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (relNeed : Fin (NuPath.eastCount ν) → ℕ) : reducedDownFlushForb ν w relNeed 0 = ∅ := rfl

/-- `reducedDownFlushForb ν w relNeed` is monotone in `d`. -/
theorem reducedDownFlushForb_mono {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (relNeed : Fin (NuPath.eastCount ν) → ℕ) {a b : ℕ} (hab : a ≤ b) :
    reducedDownFlushForb ν w relNeed a ⊆ reducedDownFlushForb ν w relNeed b := by
  refine monotone_nat_of_le_succ (fun d ↦ ?_) hab
  by_cases hd : d ≤ NuPath.eastCount ν
  · rw [reducedDownFlushForb, dite_eq_left hd]; exact subset_union_left
  · rw [reducedDownFlushForb, dite_eq_right hd]

/-- Non-relevant rows placed in column `x` by reduced down flushing. -/
def reducedDownFlushNonRel {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (relNeed : Fin (NuPath.eastCount ν) → ℕ) (x : Fin (NuPath.eastCount ν + 1)) : Finset ℕ :=
  (Finset.Icc 0 n).filter fun y ↦
    IsNonRelevantPoint ν w (x.1, y) ∧
      y ∉ reducedDownFlushForb ν w relNeed (NuPath.eastCount ν - x.1)

/-- Definitional expansion of `reducedDownFlushNonRel`. -/
theorem reducedDownFlushNonRel_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (relNeed : Fin (NuPath.eastCount ν) → ℕ) (x : Fin (NuPath.eastCount ν + 1)) :
    reducedDownFlushNonRel ν w relNeed x =
      (Finset.Icc 0 n).filter fun y ↦
        IsNonRelevantPoint ν w (x.1, y) ∧
          y ∉ reducedDownFlushForb ν w relNeed (NuPath.eastCount ν - x.1) := rfl

/-- Relevant rows placed in reduced column `x.1 + 1` by reduced down flushing. -/
def reducedDownFlushRel {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (relNeed : Fin (NuPath.eastCount ν) → ℕ) (x : Fin (NuPath.eastCount ν)) : Finset ℕ :=
  botK (relColRowFinset ν w (x.1 + 1) \
    reducedDownFlushForb ν w relNeed (NuPath.eastCount ν - (x.1 + 1))) (relNeed x)

/-- Definitional expansion of `reducedDownFlushRel`. -/
theorem reducedDownFlushRel_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (relNeed : Fin (NuPath.eastCount ν) → ℕ) (x : Fin (NuPath.eastCount ν)) :
    reducedDownFlushRel ν w relNeed x =
      botK (relColRowFinset ν w (x.1 + 1) \
        reducedDownFlushForb ν w relNeed (NuPath.eastCount ν - (x.1 + 1))) (relNeed x) := rfl

/-- Total rows placed in column `x` by reduced down flushing. -/
def reducedDownFlushCol {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (relNeed : Fin (NuPath.eastCount ν) → ℕ) (x : Fin (NuPath.eastCount ν + 1)) : Finset ℕ :=
  reducedDownFlushNonRel ν w relNeed x ∪
    if hx : 1 ≤ x.1 then
      reducedDownFlushRel ν w relNeed ⟨x.1 - 1, by have := x.isLt; omega⟩
    else ∅

/-- Definitional expansion of `reducedDownFlushCol`. -/
theorem reducedDownFlushCol_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (relNeed : Fin (NuPath.eastCount ν) → ℕ) (x : Fin (NuPath.eastCount ν + 1)) :
    reducedDownFlushCol ν w relNeed x =
      reducedDownFlushNonRel ν w relNeed x ∪
        if hx : 1 ≤ x.1 then
          reducedDownFlushRel ν w relNeed ⟨x.1 - 1, by have := x.isLt; omega⟩
        else ∅ := rfl

/-- Bridge from step-indexed `reducedDownFlushForb` to column-indexed
`sliceForb (reducedDownFlushCol ...)`. -/
theorem reducedDownFlushForb_eq_sliceForb {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (relNeed : Fin (NuPath.eastCount ν) → ℕ) (x : Fin (NuPath.eastCount ν + 1)) :
    reducedDownFlushForb ν w relNeed (NuPath.eastCount ν - x.1) =
      sliceForb (reducedDownFlushCol ν w relNeed) x := by
  suffices ∀ d (x : Fin (NuPath.eastCount ν + 1)), d + x.1 = NuPath.eastCount ν →
      reducedDownFlushForb ν w relNeed d = sliceForb (reducedDownFlushCol ν w relNeed) x from
    this (NuPath.eastCount ν - x.1) x (Nat.sub_add_cancel (Nat.lt_succ_iff.mp x.isLt))
  intro d; induction d with
  | zero =>
    intro x hx; have hxl : x = Fin.last (NuPath.eastCount ν) := Fin.ext (by dsimp; omega)
    rw [reducedDownFlushForb_zero, hxl, sliceForb_last]
  | succ d ih =>
    intro x hx; have hd : d ≤ NuPath.eastCount ν := by omega
    let x' : Fin (NuPath.eastCount ν) := ⟨x.1, by omega⟩
    have hxc : x = x'.castSucc := rfl
    have hxs : NuPath.eastCount ν - d = x'.succ.1 := by dsimp [x']; omega
    have hds : NuPath.eastCount ν - x'.succ.1 = d := by dsimp [x']; omega
    rw [reducedDownFlushForb, dite_eq_left hd]; dsimp only
    rw [hxc, sliceForb_castSucc, ← ih x'.succ (by dsimp [x']; omega)]
    congr 2; rw [reducedDownFlushCol_def, reducedDownFlushNonRel_def, hds]
    congr 1
    · congr 1; ext y; rw [hxs]
    · by_cases hx1 : 1 ≤ NuPath.eastCount ν - d
      · have hxs1 : 1 ≤ x'.succ.1 := hxs ▸ hx1
        rw [dite_eq_left hx1, dite_eq_left hxs1, reducedDownFlushRel_def]
        have hxf : (⟨x'.succ.1 - 1, by have := x'.succ.isLt; omega⟩ : Fin (NuPath.eastCount ν)) =
            ⟨NuPath.eastCount ν - d - 1, by omega⟩ := Fin.ext (by dsimp [x']; omega)
        rw [hxf]; dsimp only
        rw [show NuPath.eastCount ν - d - 1 + 1 = NuPath.eastCount ν - d by omega,
          show NuPath.eastCount ν - (NuPath.eastCount ν - d) = d by omega]
      · have hxs1 : ¬ 1 ≤ x'.succ.1 := hxs ▸ hx1
        rw [dite_eq_right hx1, dite_eq_right hxs1]

private lemma reducedDownFlushNonRel_eq_of_forb {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν + 1))
    (hforb : reducedDownFlushForb ν w T.relCountForCol (NuPath.eastCount ν - x.1) =
      (Finset.Icc 0 n).filter fun y ↦
        ∃ p ∈ T.nodes, ∃ q ∈ T.nodes, x.1 < p.1 ∧ p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2) :
    reducedDownFlushNonRel ν w T.relCountForCol x =
      (T.nodes.filter fun p ↦ p.1 = x.1 ∧ IsNonRelevantPoint ν w p).image Prod.snd := by
  ext y; rw [reducedDownFlushNonRel_def, mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨_, hy⟩, hnr, hnforb⟩
    refine ⟨(x.1, y), mem_filter.mpr ⟨?_, rfl, hnr⟩, rfl⟩; by_contra hnot
    rcases exists_incomp_sw_or_forbidden_of_notMem T
        (mem_weightFerrersFinset.mpr hnr.isWeightFerrersPoint) hnot with
      ⟨q, hqT, hq1, hq2, _⟩ | ⟨p, hpT, q, hqT, hxp, hpq, hpy, hpq2⟩
    · rcases (isWeightFerrersPoint_iff ν w q).mp
          (mem_weightFerrersFinset.mp (T.mem_weightFerrersFinset hqT)) with ⟨hqn, _, _⟩
      have hanti := antitone_leftProfile ν w (show
        (⟨q.2, Nat.lt_succ_of_le hqn⟩ : Fin (n + 1)) ≤ ⟨y, Nat.lt_succ_of_le hy⟩ from
        Fin.le_def.mpr hq2.le)
      have hx_eq : x.1 = leftProfile ν w ⟨y, Nat.lt_succ_of_le hy⟩ := hnr.2 hy; omega
    · rw [hforb, mem_filter] at hnforb
      exact hnforb ⟨mem_Icc.mpr ⟨Nat.zero_le _, hy⟩, p, hpT, q, hqT, hxp, hpq, hpy, hpq2⟩
  · rintro ⟨p, hp, rfl⟩; rw [mem_filter] at hp; rcases hp with ⟨hpT, hpx, hnr⟩
    have hy := ((isWeightFerrersPoint_iff ν w p).mp hnr.isWeightFerrersPoint).1
    exact ⟨⟨Nat.zero_le _, hy⟩, hpx ▸ hnr, hforb ▸ notMem_forb_of_mem_tree T hpT hpx⟩

private lemma reducedDownFlushRel_eq_of_forb {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν))
    (hforb : reducedDownFlushForb ν w T.relCountForCol (NuPath.eastCount ν - (x.1 + 1)) =
      (Finset.Icc 0 n).filter fun y ↦
        ∃ p ∈ T.nodes, ∃ q ∈ T.nodes, x.1 + 1 < p.1 ∧ p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2) :
    reducedDownFlushRel ν w T.relCountForCol x =
      (T.nodes.filter fun p ↦ p.1 = x.1 + 1 ∧ IsRelevantPoint ν w p).image Prod.snd :=
  eq_botK_treeSlice T (x.1 + 1) (IsRelevantPoint ν w) (relColRowFinset ν w (x.1 + 1))
    (reducedDownFlushForb ν w T.relCountForCol (NuPath.eastCount ν - (x.1 + 1)))
    (T.relCountForCol x) (relColRowFinset_subset_colRowFinset ν w (x.1 + 1))
    (fun _ hz ↦ mem_relColRowFinset.mp hz) (fun _ _ hpx hr ↦ mem_relColRowFinset.mpr (hpx ▸ hr))
    (T.relCountForCol_def x) hforb

private lemma reducedDownFlushCol_eq_of_forb {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν + 1))
    (hforb : reducedDownFlushForb ν w T.relCountForCol (NuPath.eastCount ν - x.1) =
      (Finset.Icc 0 n).filter fun y ↦
        ∃ p ∈ T.nodes, ∃ q ∈ T.nodes, x.1 < p.1 ∧ p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2) :
    reducedDownFlushCol ν w T.relCountForCol x =
      (T.nodes.filter fun p ↦ p.1 = x.1).image Prod.snd := by
  rw [reducedDownFlushCol_def, reducedDownFlushNonRel_eq_of_forb T x hforb]
  by_cases hx : 1 ≤ x.1
  · let xf : Fin (NuPath.eastCount ν) := ⟨x.1 - 1, by have := x.isLt; omega⟩
    have hxf1 : xf.1 + 1 = x.1 := by dsimp [xf]; omega
    rw [dite_eq_left hx, reducedDownFlushRel_eq_of_forb T xf (by rw [hxf1]; exact hforb)]
    ext y; simp only [mem_union, mem_image, mem_filter]
    constructor
    · rintro (⟨p, ⟨h1, h2, _⟩, h3⟩ | ⟨p, ⟨h1, h2, _⟩, h3⟩)
      · exact ⟨p, ⟨h1, h2⟩, h3⟩
      · exact ⟨p, ⟨h1, h2.trans hxf1⟩, h3⟩
    · rintro ⟨p, ⟨hpT, hpx⟩, rfl⟩
      exact (isNonRelevantPoint_or_isRelevantPoint
        (mem_weightFerrersFinset.mp (T.mem_weightFerrersFinset hpT))).elim
        (fun hnr ↦ Or.inl ⟨p, ⟨hpT, hpx, hnr⟩, rfl⟩)
        (fun hr ↦ Or.inr ⟨p, ⟨hpT, hpx.trans hxf1.symm, hr⟩, rfl⟩)
  · rw [dite_eq_right hx, union_empty]; ext y; simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨p, ⟨h1, h2, _⟩, h3⟩; exact ⟨p, ⟨h1, h2⟩, h3⟩
    · rintro ⟨p, ⟨hpT, hpx⟩, rfl⟩
      rcases isNonRelevantPoint_or_isRelevantPoint
          (mem_weightFerrersFinset.mp (T.mem_weightFerrersFinset hpT)) with hnr | hr
      · exact ⟨p, ⟨hpT, hpx, hnr⟩, rfl⟩
      · have h0 : p.2 ∈ relColRowFinset ν w 0 :=
          mem_relColRowFinset.mpr ((hpx.trans (show x.1 = 0 by omega)) ▸ hr)
        rw [relColRowFinset_zero] at h0; exact (Finset.notMem_empty _ h0).elim

/-- At step `d`, `reducedDownFlushForb ν w T.relCountForCol d` consists of non-topmost node rows
in columns `> NuPath.eastCount ν - d`. -/
theorem reducedDownFlushForb_of_tree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (d : ℕ) :
    reducedDownFlushForb ν w T.relCountForCol d =
      (Finset.Icc 0 n).filter fun y ↦ ∃ p ∈ T.nodes, ∃ q ∈ T.nodes,
        NuPath.eastCount ν < p.1 + d ∧ p.1 = q.1 ∧ p.2 = y ∧ p.2 < q.2 := by
  induction d with
  | zero => rw [reducedDownFlushForb_zero]; exact flushForb_zero_empty_eq T
  | succ d ih =>
    by_cases hd : d ≤ NuPath.eastCount ν
    · let x : Fin (NuPath.eastCount ν + 1) := ⟨NuPath.eastCount ν - d, by omega⟩
      have hdx : NuPath.eastCount ν - x.1 = d := by dsimp [x]; omega
      have hA : ((Finset.Icc 0 n).filter fun y ↦ IsNonRelevantPoint ν w (NuPath.eastCount ν - d, y)
            ∧ y ∉ reducedDownFlushForb ν w T.relCountForCol d) =
          reducedDownFlushNonRel ν w T.relCountForCol x := by rw [reducedDownFlushNonRel_def, hdx]
      have hB : (if hx : 1 ≤ NuPath.eastCount ν - d then
            botK (relColRowFinset ν w (NuPath.eastCount ν - d) \
              reducedDownFlushForb ν w T.relCountForCol d)
              (T.relCountForCol ⟨NuPath.eastCount ν - d - 1, by omega⟩) else ∅) =
          (if hx : 1 ≤ x.1 then
            reducedDownFlushRel ν w T.relCountForCol ⟨x.1 - 1, by have := x.isLt; omega⟩
          else ∅) := by
        by_cases hx : 1 ≤ x.1
        · have hxx : 1 ≤ NuPath.eastCount ν - d := hx
          rw [dite_eq_left hxx, dite_eq_left hx, reducedDownFlushRel_def]
          have hxf : (⟨x.1 - 1, by have := x.isLt; omega⟩ : Fin (NuPath.eastCount ν)).1 + 1 =
              NuPath.eastCount ν - d := by dsimp [x]; omega
          rw [hxf, show NuPath.eastCount ν - (NuPath.eastCount ν - d) = d by omega]
        · have hxx : ¬ 1 ≤ NuPath.eastCount ν - d := hx; rw [dite_eq_right hxx, dite_eq_right hx]
      have hih : reducedDownFlushForb ν w T.relCountForCol (NuPath.eastCount ν - x.1) = _ :=
        hdx ▸ ih
      have hcol := ((congrArg₂ (· ∪ ·) hA hB).trans
        (reducedDownFlushCol_def ν w T.relCountForCol x).symm).trans
        (reducedDownFlushCol_eq_of_forb T x (hih.trans (flushForb_filter_x_eq T x)))
      rw [reducedDownFlushForb, dite_eq_left hd]; exact flushForb_step_eq T hd _ _ ih hcol
    · rw [reducedDownFlushForb, dite_eq_right hd, ih]; exact flushForb_step_tail_eq T hd

/-- Reduced down flushing with `T.relCountForCol` recovers the node rows of `T` in every column
`x`. -/
theorem reducedDownFlushCol_eq_of_tree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν + 1)) :
    reducedDownFlushCol ν w T.relCountForCol x =
      (T.nodes.filter fun p ↦ p.1 = x.1).image Prod.snd :=
  reducedDownFlushCol_eq_of_forb T x
    ((reducedDownFlushForb_of_tree T _).trans (flushForb_filter_x_eq T x))

/-- **Lemma 5.11**: a $(\delta, \nu)$-tree is uniquely
determined by its reduced column vector `T.reducedColCount`. -/
theorem WeightNuTree.reducedColCount_injective {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    Function.Injective (WeightNuTree.reducedColCount (hw := hw)) := fun T₁ T₂ h ↦
  eq_of_flushCol_eq T₁ T₂ (fun T ↦ reducedDownFlushCol ν w T.relCountForCol)
    (fun T ↦ reducedDownFlushCol_eq_of_tree T) (funext fun x ↦ by
      have hrel : T₁.relCountForCol = T₂.relCountForCol := funext fun y ↦ by
        rw [T₁.relCountForCol_eq_reducedColCount, T₂.relCountForCol_eq_reducedColCount, h]
      rw [hrel])

/-- If `relNeed` satisfies `1 ≤ relNeed j` and fits inside
`relColRowFinset ν w (j.1 + 1) \ reducedDownFlushForb ...` at every reduced column `j`, then
`sliceNodes (reducedDownFlushCol ν w relNeed)` forms a valid `WeightNuTree ν w hw` whose
`relCountForCol` equals `relNeed`. -/
theorem exists_weightNuTree_of_reducedDownFlush_fit {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (relNeed : Fin (NuPath.eastCount ν) → ℕ)
    (hpos : ∀ j : Fin (NuPath.eastCount ν), 1 ≤ relNeed j)
    (hfit : ∀ j : Fin (NuPath.eastCount ν),
      relNeed j ≤ (relColRowFinset ν w (j.1 + 1) \
        reducedDownFlushForb ν w relNeed (NuPath.eastCount ν - (j.1 + 1))).card) :
    ∃ T : WeightNuTree ν w hw,
      T.nodes = sliceNodes (reducedDownFlushCol ν w relNeed) ∧ T.relCountForCol = relNeed := by
  have hm := eastCount_checkNu hw
  let e : Fin (NuPath.eastCount (checkNu ν w) + 1) ≃ Fin (NuPath.eastCount ν + 1) :=
    finCongr (congrArg (· + 1) hm)
  let er : Fin (NuPath.eastCount (checkNu ν w)) ≃ Fin (NuPath.eastCount ν) := finCongr hm
  let C := reducedDownFlushCol ν w relNeed
  let C' : Fin (NuPath.eastCount (checkNu ν w) + 1) → Finset ℕ := fun x ↦ C (e x)
  have hnr_eq : ∀ z : ℕ, ((Finset.Icc 0 n).filter fun y ↦
      (z, y) ∈ weightFerrersFinset ν w ∧ ∀ hy : y ≤ n, leftProfile ν w ⟨y, Nat.lt_succ_of_le hy⟩ =
        z) = (Finset.Icc 0 n).filter fun y ↦ IsNonRelevantPoint ν w (z, y) := fun z ↦ by
    ext y; simp only [mem_filter, isNonRelevantPoint_iff, mem_weightFerrersFinset]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ eq_comm
  have hrel_eq : ∀ z : ℕ, ((Finset.Icc 0 n).filter fun y ↦
      (z, y) ∈ weightFerrersFinset ν w ∧ ∀ hy : y ≤ n, leftProfile ν w ⟨y, Nat.lt_succ_of_le hy⟩ <
        z) = relColRowFinset ν w z := fun z ↦ by
    ext y; simp [relColRowFinset_def, isRelevantPoint_iff]
  have hmax' : IsMaximalCompatible (checkNu ν w) (weightFerrersFinset ν w) (sliceNodes C') := by
    refine isMaximalCompatible_reducedFlush (weightFerrersFinset_isLeftBoundedShape hw)
      C' (fun j ↦ relNeed (er j)) (fun x ↦ ?_) (fun j ↦ hpos (er j)) (fun j ↦ ?_)
    · dsimp only [C', C, e]
      have hex_val : (e x).1 = x.1 := rfl
      rw [hnr_eq, hrel_eq, sliceForb_finCongr_eq hm C x, ← reducedDownFlushForb_eq_sliceForb,
        reducedDownFlushCol_def, reducedDownFlushNonRel_def]
      congr 1
      · ext y; simp only [mem_filter, mem_sdiff]; exact and_assoc.symm
      · by_cases hx1 : 1 ≤ x.1
        · have hex1 : 1 ≤ (e x).1 := hex_val ▸ hx1
          rw [dite_eq_left hex1, dite_eq_left hx1, reducedDownFlushRel_def]
          have hj_eq : (⟨(e x).1 - 1, by have := (e x).isLt; omega⟩ : Fin (NuPath.eastCount ν)) =
              er ⟨x.1 - 1, by have := x.isLt; omega⟩ := Fin.ext rfl
          rw [hj_eq]; congr 2
          · change relColRowFinset ν w (x.1 - 1 + 1) = relColRowFinset ν w x.1
            rw [Nat.sub_add_cancel hx1]
          · change reducedDownFlushForb ν w relNeed (NuPath.eastCount ν - (x.1 - 1 + 1)) =
              reducedDownFlushForb ν w relNeed (NuPath.eastCount ν - x.1)
            rw [Nat.sub_add_cancel hx1]
        · have hex1 : ¬ 1 ≤ (e x).1 := hex_val ▸ hx1
          rw [dite_eq_right hex1, dite_eq_right hx1]
    · let xj : Fin (NuPath.eastCount (checkNu ν w) + 1) := ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩
      change relNeed (er j) ≤ (_ \ sliceForb C' xj).card
      have hexj : (e xj).1 = (er j).1 + 1 := rfl
      dsimp only [C', e]
      rw [hrel_eq, sliceForb_finCongr_eq hm C xj, ← reducedDownFlushForb_eq_sliceForb]
      exact hexj ▸ hfit (er j)
  dsimp only [C', e] at hmax'
  rw [sliceNodes_finCongr_eq hm C] at hmax'
  refine ⟨⟨sliceNodes C, hmax'⟩, rfl, funext fun j ↦ ?_⟩
  rw [WeightNuTree.relCountForCol_def]; dsimp only
  let xj : Fin (NuPath.eastCount ν + 1) := ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩
  have hxj_sub :
      (⟨xj.1 - 1, by have := j.isLt; dsimp [xj]; omega⟩ : Fin (NuPath.eastCount ν)) = j :=
    Fin.ext rfl
  have hfilt : ((sliceNodes C).filter fun p ↦ p.1 = j.1 + 1 ∧ IsRelevantPoint ν w p) =
      (reducedDownFlushRel ν w relNeed j).image (fun y ↦ (j.1 + 1, y)) := by
    have hfst := filter_fst_sliceNodes C xj
    ext ⟨z, y⟩; simp only [mem_filter, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hp, rfl, hrel⟩
      have hmem_img : (j.1 + 1, y) ∈ (C xj).image (fun y' ↦ (xj.1, y')) :=
        hfst ▸ mem_filter.mpr ⟨hp, rfl⟩
      rcases mem_image.mp hmem_img with ⟨y', hy', hzy⟩
      have hy_eq : y' = y := (Prod.mk.inj hzy).2; subst y'
      dsimp only [C] at hy'
      rw [reducedDownFlushCol_def, dite_eq_left (by dsimp [xj]; omega), hxj_sub, mem_union] at hy'
      rcases hy' with hnr | hr
      · exact absurd ⟨(mem_filter.mp hnr).2.1, hrel⟩ (not_isNonRelevantPoint_and_isRelevantPoint
          ν w (j.1 + 1, y))
      · exact ⟨y, hr, rfl, rfl⟩
    · rintro ⟨y', hy', rfl, rfl⟩
      have hyC : y' ∈ C xj := by
        dsimp only [C]
        rw [reducedDownFlushCol_def, dite_eq_left (by dsimp [xj]; omega), hxj_sub]
        exact mem_union_right _ hy'
      have hp : (j.1 + 1, y') ∈ sliceNodes C :=
        (mem_filter.mp (hfst ▸ mem_image.mpr ⟨y', hyC, rfl⟩)).1
      have hrel : IsRelevantPoint ν w (j.1 + 1, y') :=
        mem_relColRowFinset.mp (mem_sdiff.mp (botK_subset _ _ hy')).1
      exact ⟨hp, rfl, hrel⟩
  rw [hfilt, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  exact card_botK (hfit j)

end DownFlushing

/-! ### Benchmark Witnesses on $\nu = ENEEN = (1, 2, 0)$ -/

section Benchmarks

private lemma eastCount_eneen : NuPath.eastCount ![1, 2, 0] = 3 := by
  rw [NuPath.eastCount_def]; decide

private lemma wMax_eneen_eq :
    (fun i : Fin 2 ↦ (![1, 2, 0] : Fin 3 → ℕ) i.succ) = ![2, 0] := by
  ext i; fin_cases i <;> decide

private lemma eneen4_cases (i : Fin (NuPath.eastCount ![1, 2, 0] + 1)) :
    i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by
  have hi : i.1 < 4 := lt_of_lt_of_eq i.isLt (congrArg (· + 1) eastCount_eneen); omega

private lemma eneen3_cases (j : Fin (NuPath.eastCount ![1, 2, 0])) :
    j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by
  have hj : j.1 < 3 := lt_of_lt_of_eq j.isLt eastCount_eneen; omega

private lemma topTree_eneen_nodes :
    (NuTree.topTree ![1, 2, 0]).nodes = {(1, 0), (3, 1), (0, 2), (1, 2), (2, 2), (3, 2)} := by
  have hp1 : TauCeti.prefixSum 1 (![1, 2, 0] : Fin 3 → ℕ) = 1 := by
    rw [TauCeti.prefixSum_def]; decide
  have hp2 : TauCeti.prefixSum 2 (![1, 2, 0] : Fin 3 → ℕ) = 3 := by
    rw [TauCeti.prefixSum_def]; decide
  ext ⟨x, y⟩
  rw [NuTree.mem_topTree_iff, eastCount_eneen]
  simp only [mem_insert, mem_singleton, Prod.mk.injEq]
  rcases y with _ | _ | _ | y
  · change (0 < 2 ∧ x = TauCeti.prefixSum 1 (![1, 2, 0] : Fin 3 → ℕ) ∨ 0 = 2 ∧ x ≤ 3) ↔ _
    rw [hp1]; omega
  · change (1 < 2 ∧ x = TauCeti.prefixSum 2 (![1, 2, 0] : Fin 3 → ℕ) ∨ 1 = 2 ∧ x ≤ 3) ↔ _
    rw [hp2]; omega
  · omega
  · omega

/-- Concrete column vectors and down flushing / reduced down flushing reconstruction on
`ν = ![1, 2, 0]` (`ENEEN`) for `w = ![1, 0]` (`T₁`) and `w = ![2, 0]` (`WeightNuTree.topTree`). -/
theorem weightNuTree_colCount_downFlush_eneen_benchmark :
    (∃ (hw1 : IsIncrementVec ![1, 2, 0] ![1, 0]) (T₁ : WeightNuTree ![1, 2, 0] ![1, 0] hw1),
      (∀ i, T₁.orderedColCount i = if i.1 = 3 then 2 else 0) ∧
      (∀ j, T₁.reducedColCount j = if j.1 = 1 then 1 else 0) ∧
      (∀ x, downFlushCol ![1, 2, 0] ![1, 0] T₁.colCountForCol x =
        if x.1 = 0 then {2} else if x.1 = 1 then {0, 1, 2} else if x.1 = 2 then {0} else {1}) ∧
      (∀ x, reducedDownFlushCol ![1, 2, 0] ![1, 0] T₁.relCountForCol x =
        if x.1 = 0 then {2} else if x.1 = 1 then {0, 1, 2} else if x.1 = 2 then {0} else {1})) ∧
    (∃ (hw2 : IsIncrementVec ![1, 2, 0] ![2, 0]) (T₂ : WeightNuTree ![1, 2, 0] ![2, 0] hw2),
      (∀ i, T₂.orderedColCount i = if i.1 = 0 ∨ i.1 = 2 then 1 else 0) ∧
      (∀ j, T₂.reducedColCount j = if j.1 = 0 ∨ j.1 = 2 then 1 else 0) ∧
      (∀ x, downFlushCol ![1, 2, 0] ![2, 0] T₂.colCountForCol x =
        if x.1 = 0 then {2} else if x.1 = 1 then {0, 2} else if x.1 = 2 then {2} else {1, 2}) ∧
      (∀ x, reducedDownFlushCol ![1, 2, 0] ![2, 0] T₂.relCountForCol x =
        if x.1 = 0 then {2} else if x.1 = 1 then {0, 2} else if x.1 = 2 then {2} else {1, 2})) := by
  have hord := colOrder_eneen_benchmark
  refine ⟨?_, ?_⟩
  · obtain ⟨hw1, T₁, _, _, _, _, _, hT1_nodes, _⟩ := weightNuTree_eneen_lattice_covBy_witness
    refine ⟨hw1, T₁, fun i ↦ ?_, fun j ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [WeightNuTree.orderedColCount_def, WeightNuTree.orderedColFinset_def, hT1_nodes, hord.1 i]
      rcases eneen4_cases i with h | h | h | h <;> (simp only [h]; decide)
    · rw [WeightNuTree.reducedColCount_def, WeightNuTree.reducedColFinset_def,
        hT1_nodes, hord.2.1 j]
      have hrel : ∀ p ∈ ({(1, 0), (2, 0), (1, 1), (3, 1), (0, 2), (1, 2)} : Finset (ℕ × ℕ)),
          IsRelevantPoint ![1, 2, 0] ![1, 0] p ↔ p ≠ (1, 0) ∧ p ≠ (0, 2) := fun p hp ↦ by
        have hmem : p ∈ weightFerrersFinset ![1, 2, 0] ![1, 0] := by
          rw [weightFerrersFinset_eneen_benchmark.1]; decide +revert
        rw [isRelevantPoint_iff, and_iff_right (mem_weightFerrersFinset.mp hmem),
          leftProfile_eneen_benchmark.1]; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +revert
      rw [Finset.filter_congr fun p hp ↦ and_congr_right fun _ ↦ hrel p hp]
      rcases eneen3_cases j with h | h | h <;> (simp only [h]; decide)
    · rw [downFlushCol_eq_of_tree, hT1_nodes]
      rcases eneen4_cases x with h | h | h | h <;> (simp only [h]; decide)
    · rw [reducedDownFlushCol_eq_of_tree, hT1_nodes]
      rcases eneen4_cases x with h | h | h | h <;> (simp only [h]; decide)
  · have hmax : IsIncrementVec ![1, 2, 0] (fun i ↦ (![1, 2, 0] : Fin 3 → ℕ) i.succ) :=
      IsIncrementVec.max _
    have hmax_c : IsMaximalCompatible (checkNu ![1, 2, 0] (fun i ↦ (![1, 2, 0] : Fin 3 → ℕ) i.succ))
        (weightFerrersFinset ![1, 2, 0] (fun i ↦ (![1, 2, 0] : Fin 3 → ℕ) i.succ))
        (NuTree.topTree ![1, 2, 0]).nodes :=
      NuTree.isMaximalCompatible_weightFerrersFinset fun p hp ↦
        mem_weightFerrersFinset.mpr ((isWeightFerrersPoint_max ![1, 2, 0] p).mpr
          (mem_ferrersFinset.mp ((NuTree.topTree ![1, 2, 0]).mem_ferrersFinset hp)))
    rw [wMax_eneen_eq] at hmax hmax_c
    let T₂ : WeightNuTree ![1, 2, 0] ![2, 0] hmax := ⟨(NuTree.topTree ![1, 2, 0]).nodes, hmax_c⟩
    have hT2 : T₂.nodes = {(1, 0), (3, 1), (0, 2), (1, 2), (2, 2), (3, 2)} := topTree_eneen_nodes
    refine ⟨hmax, T₂, fun i ↦ ?_, fun j ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [WeightNuTree.orderedColCount_def, WeightNuTree.orderedColFinset_def, hT2, hord.2.2.1 i]
      rcases eneen4_cases i with h | h | h | h <;> (simp only [h]; decide)
    · rw [WeightNuTree.reducedColCount_def, WeightNuTree.reducedColFinset_def, hT2, hord.2.2.2 j]
      have hrel : ∀ p ∈ ({(1, 0), (3, 1), (0, 2), (1, 2), (2, 2), (3, 2)} : Finset (ℕ × ℕ)),
          IsRelevantPoint ![1, 2, 0] ![2, 0] p ↔ 0 < p.1 := fun p hp ↦ by
        have hfer := mem_ferrersFinset.mp
          ((NuTree.topTree ![1, 2, 0]).mem_ferrersFinset (topTree_eneen_nodes ▸ hp))
        have hrm := isRelevantPoint_max ![1, 2, 0] p
        rw [wMax_eneen_eq] at hrm; rw [hrm]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfer, h⟩⟩
      rw [Finset.filter_congr fun p hp ↦ and_congr_right fun _ ↦ hrel p hp]
      rcases eneen3_cases j with h | h | h <;> (simp only [h]; decide)
    · rw [downFlushCol_eq_of_tree, hT2]
      rcases eneen4_cases x with h | h | h | h <;> (simp only [h]; decide)
    · rw [reducedDownFlushCol_eq_of_tree, hT2]
      rcases eneen4_cases x with h | h | h | h <;> (simp only [h]; decide)

end Benchmarks

end Papers.arxiv_2305_02250
