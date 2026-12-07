module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritram Dhar, Avi Mukhopadhyay, "A
   bijective proof of an identity of Berkovich and Uncu", arXiv:2309.07785,
   https://arxiv.org/abs/2309.07785v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07785.BerkovichUncu

/-!
# Worked Examples Illustrating the Berkovich–Uncu Bijection

This module formalizes Section 4 (, Examples 4.1–4.4, –)
of Aritram Dhar and Avi Mukhopadhyay, *"A bijective proof of an identity of Berkovich and Uncu"*
(`arXiv:2309.07785v3`), under standard Lean axioms.

For each of the four worked examples, both directions of the correspondence
$\pi_d \rightleftarrows (T_a, \pi)$ are verified in full detail:

1. **Forward direction**: construction of `eg1Strict`–`eg4Strict` in $\mathcal{D}_{n, k}^{N, \nu}$,
   evaluation of the staircase prefix length $a = \mathrm{iotaPrefix}$ and triangular part
   $T_a = \mathrm{triangularNum}(a)$, computation of the shifted column-length sequence $c(\pi_d)$,
   extraction of the Fu–Tang $(a, b)$-sequence $\Delta = \mathrm{iotaTail}$, evaluation of the
   green doubly-covered cell counts $b_i = \mathrm{doublyCoveredCount}\,\Delta\,i$, and
   identification of the image diagrams under `psiPlusEquiv` / `psiMinusEquiv` and
   `berkovichUncuBijection` together with their largest parts, part counts, and sizes.
2. **Reverse direction**: unique integer solution $k \in \mathbb{Z}$ to $2k^2 - k = T_a$,
   recovery of $(N, \nu) \in \mathbb{N} \times \{0, 1\}$ from the bounding box parameters,
   recovery of the weight $n = |\pi_d|$, block-count verification
   $b_i = \mathrm{diagramBlockCount}\,a\,\pi\,i$, extraction of $d_i = b_{i-1} + b_i$ via
   `phiInvList a π`, reconstruction of $c(\pi_d)$ and the shifted Young diagram via
   `shiftedOfColSeq`, and exact inversion under `(psiPlusEquiv ...).symm`,
   `(psiMinusEquiv ...).symm`, and `(berkovichUncuBijection ...).symm`.

## Main declarations

* **Example 4.1 (`(9, 7, 5, 4, 1)` $\rightleftarrows (T_3 = 6, (6, 3, 1))$, $N=4, \nu=1, k=2$)**:
  `Papers.arxiv_2309_07785.eg1Strict`, `Papers.arxiv_2309_07785.eg1Shifted`,
  `Papers.arxiv_2309_07785.eg1Diagram`, `Papers.arxiv_2309_07785.eg1_psiPlus_rowLens`,
  `Papers.arxiv_2309_07785.eg1_berkovichUncuBijection`,
  `Papers.arxiv_2309_07785.eg1_recover_block_sum`,
  `Papers.arxiv_2309_07785.eg1_phiInvList`, `Papers.arxiv_2309_07785.eg1_psiPlus_symm`.
* **Example 4.2 (`(12, 11, 6, 4, 2)` $\rightleftarrows (T_2 = 3, (5, 4, 3, 2, 2))$,
  $N=6, \nu=0, k=-1$)**:
  `Papers.arxiv_2309_07785.eg2Strict`, `Papers.arxiv_2309_07785.eg2Shifted`,
  `Papers.arxiv_2309_07785.eg2Diagram`, `Papers.arxiv_2309_07785.eg2_psiMinus_rowLens`,
  `Papers.arxiv_2309_07785.eg2_berkovichUncuBijection`,
  `Papers.arxiv_2309_07785.eg2_recover_block_sum`,
  `Papers.arxiv_2309_07785.eg2_phiInvList`, `Papers.arxiv_2309_07785.eg2_psiMinus_symm`.
* **Example 4.3 (`(11, 8, 6, 5, 4, 3, 2, 1)` $\rightleftarrows (T_4 = 10, (8, 7))$,
  $N=5, \nu=1, k=-2$)**:
  `Papers.arxiv_2309_07785.eg3Strict`, `Papers.arxiv_2309_07785.eg3Shifted`,
  `Papers.arxiv_2309_07785.eg3Diagram`, `Papers.arxiv_2309_07785.eg3_psiMinus_rowLens`,
  `Papers.arxiv_2309_07785.eg3_berkovichUncuBijection`,
  `Papers.arxiv_2309_07785.eg3_recover_block_sum`,
  `Papers.arxiv_2309_07785.eg3_phiInvList`, `Papers.arxiv_2309_07785.eg3_psiMinus_symm`.
* **Example 4.4 (`(11, 8, 7, 4, 3, 1)` $\rightleftarrows (T_3 = 6, (5, 5, 3, 1))$,
  $N=6, \nu=1, k=2$)**:
  `Papers.arxiv_2309_07785.eg4Strict`, `Papers.arxiv_2309_07785.eg4Shifted`,
  `Papers.arxiv_2309_07785.eg4Diagram`, `Papers.arxiv_2309_07785.eg4_psiPlus_rowLens`,
  `Papers.arxiv_2309_07785.eg4_berkovichUncuBijection`,
  `Papers.arxiv_2309_07785.eg4_diagramBlockCount_three`,
  `Papers.arxiv_2309_07785.eg4_recover_block_sum`,
  `Papers.arxiv_2309_07785.eg4_phiInvList`, `Papers.arxiv_2309_07785.eg4_psiPlus_symm`.

## Source correspondence

Source file: `BerkovichUncu_Bijective.tex` (`arXiv:2309.07785v3`)

* Section 4 (, lines 350–476):
  - Example 4.1 (, lines 352–423): `eg1Strict`–`eg1_berkovichUncuBijection_symm`.
  - Example 4.2 (, lines 425–440): `eg2Strict`–`eg2_berkovichUncuBijection_symm`.
  - Example 4.3 (, lines 442–457): `eg3Strict`–`eg3_berkovichUncuBijection_symm`.
  - Example 4.4 (, lines 459–474): `eg4Strict`–`eg4_berkovichUncuBijection_symm`.

## Formalization Notes

None in the main claims of Section 4; in the reverse-direction prose of Example 4.4
(, line 460 of `arXiv:2309.07785v3`), the printed value `"b_3 = 3"` is a minor
typographical slip for `b_3 = 5` (confirmed by the forward paragraph `b_3 = 5`, the accompanying
diagram showing five $\mathcal{B}_3$ cells, and the adjacent equation `d_3 = b_2 + b_3 = 6`). The
true value `b_3 = 5` is verified in `eg4_doublyCoveredCount` and `eg4_diagramBlockCount_three`.
-/

@[expose] public section

namespace Papers.arxiv_2309_07785

/-! ### Private Helpers for Concrete Strict Partitions, Block Diagrams, and Inversion -/

private theorem card_ofRowLens_eq_sum {w : List ℕ} (hw : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x) :
    (YoungDiagram.ofRowLens w hw).card = w.sum := by
  rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self hpos]

private theorem rowLen_ofRowLens_eq_getD {w : List ℕ} (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (r : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen r = w.getD r 0 := by
  rw [← YoungDiagram.getD_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self hpos]

private theorem colLen_zero_ofRowLens_eq_length {w : List ℕ} (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) :
    (YoungDiagram.ofRowLens w hw).colLen 0 = w.length := by
  rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self hpos]

private theorem colLen_ofRowLens_eq_card {w : List ℕ} (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (j : ℕ) :
    (YoungDiagram.ofRowLens w hw).colLen j =
      ((Finset.range w.length).filter fun r ↦ j < w.getD r 0).card := by
  have hset : ((Finset.range w.length).filter fun r ↦ j < w.getD r 0) =
      Finset.range ((YoungDiagram.ofRowLens w hw).colLen j) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen, rowLen_ofRowLens_eq_getD hw hpos]
    refine ⟨And.right, fun hj ↦ ⟨?_, hj⟩⟩
    by_contra! hge
    rw [List.getD_eq_default w 0 hge] at hj
    omega
  rw [hset, Finset.card_range]

private theorem isStrictPartition_ofRowLens_of_nodup {w : List ℕ} (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hnodup : w.Nodup) :
    (YoungDiagram.ofRowLens w hw).IsStrictPartition := by
  rw [YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]
  intro i hi
  rw [rowLen_ofRowLens_eq_getD hw hpos i] at hi ⊢
  rw [rowLen_ofRowLens_eq_getD hw hpos (i + 1)]
  have hi_lt : i < w.length := by
    by_contra! hge
    rw [List.getD_eq_default w 0 hge] at hi
    omega
  rw [List.getD_eq_getElem w 0 hi_lt]
  by_cases hi1 : i + 1 < w.length
  · rw [List.getD_eq_getElem w 0 hi1]
    have hle : w[i + 1] ≤ w[i] := hw.getElem_ge_getElem_of_le (Nat.le_succ i)
    have hne : w[i + 1] ≠ w[i] := fun heq ↦ by
      have hidx := (hnodup.getElem_inj_iff (i := i + 1) (j := i)).mp heq
      omega
    omega
  · rw [List.getD_eq_default w 0 (not_lt.mp hi1)]
    exact hpos _ (List.getElem_mem hi_lt)

private def expectedShiftedCol (w : List ℕ) (j : ℕ) : ℕ :=
  ((Finset.range w.length).filter fun i ↦ i ≤ j ∧ j < i + w.getD i 0).card

private def expectedShiftedColSeq (w : List ℕ) : List ℕ :=
  List.ofFn fun j : Fin (w.getD 0 0) ↦ expectedShiftedCol w j.1

private theorem shiftedColSeq_eq_of_shape_eq_ofRowLens (S : ShiftedYoungDiagram)
    {w : List ℕ} {hw : w.SortedGE} (hpos : ∀ x ∈ w, 0 < x)
    (hshape : S.shape = YoungDiagram.ofRowLens w hw)
    {c : List ℕ} (hc : expectedShiftedColSeq w = c) :
    shiftedColSeq S = c := by
  have hrows : S.numRows = w.length := by
    rw [ShiftedYoungDiagram.numRows_def, hshape, colLen_zero_ofRowLens_eq_length hw hpos]
  have hrow : ∀ i, S.rowLen i = w.getD i 0 := fun i ↦ by
    rw [ShiftedYoungDiagram.rowLen_def, hshape, rowLen_ofRowLens_eq_getD hw hpos]
  rw [← hc, expectedShiftedColSeq]
  refine List.ext_getElem ?_ fun j hj₁ hj₂ ↦ ?_
  · rw [length_shiftedColSeq, List.length_ofFn, hrow 0]
  · rw [getElem_shiftedColSeq, colLen_eq_card_filter_numRows, hrows, List.getElem_ofFn]
    rw [expectedShiftedCol]
    congr 1
    refine Finset.filter_congr fun i _ ↦ ?_
    rw [hrow i]

private theorem bgRank_eq_neg_seqAltSum_shiftedColSeq (S : ShiftedYoungDiagram) :
    bgRank S.shape = -seqAltSum (shiftedColSeq S) := by
  have h1 := sum_alt_colLen_eq_neg_bgRank S
  have h2 := seqAltSum_eq_sum_range (shiftedColSeq S)
  rw [length_shiftedColSeq] at h2
  have hcongr :
      ∑ i ∈ Finset.range (S.rowLen 0), (-1 : ℤ) ^ (i + 1) * ((shiftedColSeq S).getD i 0 : ℤ) =
        ∑ i ∈ Finset.range (S.rowLen 0), (-1 : ℤ) ^ (i + 1) * (S.colLen i : ℤ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [getD_shiftedColSeq]
  rw [hcongr, h1] at h2
  omega

private theorem mem_distincts_toPartition_ofRowLens (w : List ℕ) {hw : w.SortedGE}
    (hpos : ∀ x ∈ w, 0 < x) (hnodup : w.Nodup) {n : ℕ}
    {hcard : (YoungDiagram.ofRowLens w hw).card = n} :
    (YoungDiagram.ofRowLens w hw).toPartition hcard ∈ Nat.Partition.distincts n := by
  rw [← isStrictPartition_ofPartition_iff, YoungDiagram.ofPartition_toPartition]
  exact isStrictPartition_ofRowLens_of_nodup hw hpos hnodup

private theorem bgRank_toPartition_ofRowLens (w : List ℕ) {hw : w.SortedGE}
    (hpos : ∀ x ∈ w, 0 < x) (hnodup : w.Nodup) {n : ℕ}
    {hcard : (YoungDiagram.ofRowLens w hw).card = n}
    (c : List ℕ) (hc : expectedShiftedColSeq w = c) {k : ℤ} (hbg : -seqAltSum c = k) :
    partitionBgRank ((YoungDiagram.ofRowLens w hw).toPartition hcard) = k := by
  let S : ShiftedYoungDiagram :=
    ShiftedYoungDiagram.equivStrictPartition.symm
      ⟨YoungDiagram.ofRowLens w hw, isStrictPartition_ofRowLens_of_nodup hw hpos hnodup⟩
  have hshape : S.shape = YoungDiagram.ofRowLens w hw :=
    ShiftedYoungDiagram.equivStrictPartition_symm_shape _
  have hseq : shiftedColSeq S = c := shiftedColSeq_eq_of_shape_eq_ofRowLens S hpos hshape hc
  rw [partitionBgRank_def, YoungDiagram.ofPartition_toPartition, ← hshape,
    bgRank_eq_neg_seqAltSum_shiftedColSeq, hseq, hbg]

private theorem largestPart_le_toPartition_ofRowLens (w : List ℕ) {hw : w.SortedGE}
    (hpos : ∀ x ∈ w, 0 < x) {n M : ℕ} {hcard : (YoungDiagram.ofRowLens w hw).card = n}
    (hlarge : w.getD 0 0 ≤ M) :
    ((YoungDiagram.ofRowLens w hw).toPartition hcard).largestPart ≤ M := by
  rw [Nat.Partition.largestPart_eq_rowLen_zero, YoungDiagram.ofPartition_toPartition,
    rowLen_ofRowLens_eq_getD hw hpos 0]
  exact hlarge

private theorem rowLens_ofPartition_toPartition_ofRowLens (w : List ℕ) {hw : w.SortedGE}
    (hpos : ∀ x ∈ w, 0 < x) {n : ℕ} {hcard : (YoungDiagram.ofRowLens w hw).card = n} :
    (YoungDiagram.ofPartition ((YoungDiagram.ofRowLens w hw).toPartition hcard)).rowLens = w := by
  rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.rowLens_ofRowLens_eq_self hpos]

private theorem largestPart_toPartition_ofRowLens (w : List ℕ) {hw : w.SortedGE}
    (hpos : ∀ x ∈ w, 0 < x) {n : ℕ} {hcard : (YoungDiagram.ofRowLens w hw).card = n} :
    ((YoungDiagram.ofRowLens w hw).toPartition hcard).largestPart = w.getD 0 0 := by
  rw [Nat.Partition.largestPart_eq_rowLen_zero, YoungDiagram.ofPartition_toPartition,
    rowLen_ofRowLens_eq_getD hw hpos 0]

private theorem fuTangStrictEquiv_snd_eq_phiEquiv {S : ShiftedYoungDiagram} {a b : ℕ}
    {d : List ℕ} (htail : iotaTail S = d) (hab : IsABSequence a b d) :
    (fuTangStrictEquiv S).2 = (phiEquiv a b ⟨d, hab⟩).1 := by
  rw [fuTangStrictEquiv_snd,
    iotaFiberEquivDiagram_of_isAB _ (htail.symm ▸ hab : IsABSequence a b (iotaTail S))]
  have hcast : ∀ t (ht : t = d) (htab : IsABSequence a b t),
      (phiEquiv a b ⟨t, htab⟩).1 = (phiEquiv a b ⟨d, hab⟩).1 := by
    rintro t rfl htab
    rfl
  exact hcast (iotaTail S) htail _

private theorem phiEquiv_eq_ofRowLens {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d)
    {targetW : List ℕ} (hw : targetW.SortedGE)
    (hlen : targetW.length ≤ d.length)
    (hwle : ∀ x ∈ targetW, x ≤ a + d.length)
    (hcheck : ∀ r : Fin d.length, ∀ col : Fin (a + d.length),
      cellBlockOffset a (r.1, col.1) < doublyCoveredCount d (cellBlockIndex a (r.1, col.1)) ↔
        r.1 < targetW.length ∧ col.1 < targetW.getD r.1 0) :
    (phiEquiv a b ⟨d, hd⟩).1 = YoungDiagram.ofRowLens targetW hw := by
  let Δ : ABSequence a b := ⟨d, hd⟩
  change (phiEquiv a b Δ).1 = YoungDiagram.ofRowLens targetW hw
  apply YoungDiagram.ext
  ext ⟨r, col⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, phiEquiv_apply, coe_phiMap,
    mem_phiDiagram_iff, YoungDiagram.mem_ofRowLens]
  by_cases hrc : r < d.length ∧ col < a + d.length
  · have hc := hcheck ⟨r, hrc.1⟩ ⟨col, hrc.2⟩
    constructor
    · intro hlt
      obtain ⟨hr, hcol⟩ := hc.mp hlt
      refine ⟨hr, ?_⟩
      rwa [← List.getD_eq_getElem targetW 0 hr]
    · rintro ⟨hr, hcol⟩
      rw [← List.getD_eq_getElem targetW 0 hr] at hcol
      exact hc.mpr ⟨hr, hcol⟩
  · constructor
    · intro hlt
      have hpos : 0 < doublyCoveredCount d (cellBlockIndex a (r, col)) :=
        (Nat.zero_le _).trans_lt hlt
      have hidx_lt : cellBlockIndex a (r, col) < d.length := by
        by_contra! hge
        rw [hd.doublyCoveredCount_eq_zero_of_le hge] at hpos
        omega
      have hoff_lt := cellBlockOffset_lt_blockArea a (r, col)
      simp only [cellBlockIndex_apply, cellBlockOffset_apply] at hidx_lt hoff_lt
      split_ifs at hidx_lt hoff_lt
      · rw [blockArea_two_mul_add_one] at hoff_lt
        omega
      · rw [blockArea_two_mul] at hoff_lt
        omega
    · rintro ⟨hr, hcol⟩
      have hmem := hwle targetW[r] (List.getElem_mem hr)
      exact absurd ⟨hr.trans_le hlen, hcol.trans_le hmem⟩ hrc

private theorem phiInvList_eq_of_phiEquiv_eq {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d)
    {μ : YoungDiagram} (hμ : (phiEquiv a b ⟨d, hd⟩).1 = μ) :
    phiInvList a μ = d := by
  let Δ : ABSequence a b := ⟨d, hd⟩
  have hPab : IsInPab a b μ := hμ ▸ (phiEquiv a b Δ).2
  let μP : PabPartition a b := ⟨μ, hPab⟩
  have hsub : phiEquiv a b Δ = μP := Subtype.ext hμ
  have hinv := congrArg (fun p ↦ ((phiEquiv a b).symm p).1) hsub
  rw [Equiv.symm_apply_apply (phiEquiv a b) Δ] at hinv
  simpa only [phiEquiv_symm_apply, coe_phiInv] using hinv.symm

private def targetBlockCount (a : ℕ) (w : List ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0
  else if Odd i then min (w.getD (i / 2) 0) (a + i / 2 + 1)
  else min ((Finset.range w.length).filter fun r ↦ a + i / 2 < w.getD r 0).card (i / 2)

private theorem diagramBlockCount_ofRowLens (a : ℕ) {w : List ℕ} (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (i : ℕ) :
    diagramBlockCount a (YoungDiagram.ofRowLens w hw) i = targetBlockCount a w i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [targetBlockCount]
  · have hi0 : i ≠ 0 := Nat.ne_of_gt hi
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | hodd
    · have hk2 : i = 2 * k := by omega
      have hk1 : 1 ≤ k := by omega
      have hdiv : i / 2 = k := by omega
      have hnodd : ¬ Odd i := by rw [hk2]; exact Nat.not_odd_iff_even.mpr (even_two_mul k)
      rw [targetBlockCount, ite_eq_right hi0, ite_eq_right hnodd, hdiv, hk2,
        diagramBlockCount_two_mul a _ hk1, colLen_ofRowLens_eq_card hw hpos]
    · rw [targetBlockCount, ite_eq_right hi0, ite_eq_left hodd]
      rcases hodd with ⟨r, rfl⟩
      have hdiv : (2 * r + 1) / 2 = r := by omega
      rw [hdiv, diagramBlockCount_two_mul_add_one, rowLen_ofRowLens_eq_getD hw hpos r]

private theorem int_quad_eq_iff (k₀ : ℤ) (T : ℤ) (hval : 2 * k₀ ^ 2 - k₀ = T) (k : ℤ) :
    2 * k ^ 2 - k = T ↔ k = k₀ := by
  rw [← hval]
  exact injective_two_mul_sq_sub.eq_iff

private theorem shiftedOfColSeq_eq_of_eq (S : ShiftedYoungDiagram) {r : ℕ} (hr : r = S.numRows)
    {c : List ℕ} (hc_eq : c = shiftedColSeq S) (hc : IsValidShiftedColSeq r c) :
    shiftedOfColSeq r c hc = S := by
  subst hr hc_eq
  exact shiftedOfColSeq_shiftedColSeq S hc

/-! ### Example 4.1: `\pi_d = (9, 7, 5, 4, 1) \in \mathcal{D}_{26, 2}^{4, 1}` -/

/-- The strict partition $\pi_d = (9, 7, 5, 4, 1)$ in $\mathcal{D}_{26, 2}^{4, 1}$. -/
def eg1Strict : StrictBgBounded 26 2 4 1 :=
  ⟨(YoungDiagram.ofRowLens [9, 7, 5, 4, 1] (by decide)).toPartition
      (by exact card_ofRowLens_eq_sum (by decide) (by decide)),
    by exact mem_distincts_toPartition_ofRowLens [9, 7, 5, 4, 1] (by decide) (by decide),
    by exact bgRank_toPartition_ofRowLens [9, 7, 5, 4, 1] (by decide) (by decide)
        [1, 2, 3, 4, 5, 4, 4, 2, 1] (by decide) (by decide),
    by exact largestPart_le_toPartition_ofRowLens [9, 7, 5, 4, 1] (by decide) (by decide)⟩

/-- Row lengths, largest part, and BG-rank of `eg1Strict`. -/
theorem eg1Strict_stats :
    (YoungDiagram.ofPartition eg1Strict.1).rowLens = [9, 7, 5, 4, 1] ∧
      eg1Strict.1.largestPart = 9 ∧ partitionBgRank eg1Strict.1 = 2 := by
  refine ⟨?_, ?_, eg1Strict.2.2.1⟩
  · dsimp only [eg1Strict]
    exact rowLens_ofPartition_toPartition_ofRowLens [9, 7, 5, 4, 1] (by decide)
  · dsimp only [eg1Strict]
    exact largestPart_toPartition_ofRowLens [9, 7, 5, 4, 1] (by decide)

/-- Shifted Young diagram of `eg1Strict`. -/
def eg1Shifted : ShiftedYoungDiagram :=
  (strictPartitionEquivShifted 26 (2 * 4 + 1) ⟨eg1Strict.1, eg1Strict.2.1, eg1Strict.2.2.2⟩).1

/-- Prefix length $a = 3$, triangular part $T_3 = 6$, column-length sequence
`[1, 2, 3, 4, 5, 4, 4, 2, 1]`, and Fu–Tang tail `[4, 5, 4, 4, 2, 1]` of `eg1Shifted`. -/
theorem eg1Shifted_prefix_and_tail :
    iotaPrefix eg1Shifted = 3 ∧ triangularNum 3 = 6 ∧
      shiftedColSeq eg1Shifted = [1, 2, 3, 4, 5, 4, 4, 2, 1] ∧
      iotaTail eg1Shifted = [4, 5, 4, 4, 2, 1] := by
  have hshape : eg1Shifted.shape = YoungDiagram.ofRowLens [9, 7, 5, 4, 1] (by decide) := by
    change (strictPartitionEquivShifted 26 (2 * 4 + 1)
      ⟨eg1Strict.1, eg1Strict.2.1, eg1Strict.2.2.2⟩).1.shape = _
    rw [strictPartitionEquivShifted_shape]
    dsimp only [eg1Strict]
    exact YoungDiagram.ofPartition_toPartition _
  have hseq : shiftedColSeq eg1Shifted = [1, 2, 3, 4, 5, 4, 4, 2, 1] :=
    shiftedColSeq_eq_of_shape_eq_ofRowLens eg1Shifted (by decide) hshape (by decide)
  have hbg : bgRank eg1Shifted.shape = 2 := by
    change bgRank (strictPartitionEquivShifted 26 (2 * 4 + 1)
      ⟨eg1Strict.1, eg1Strict.2.1, eg1Strict.2.2.2⟩).1.shape = 2
    rw [bgRank_strictPartitionEquivShifted]
    exact eg1Strict.2.2.1
  have hpref : iotaPrefix eg1Shifted = 3 := by
    rw [iotaPrefix_eq_of_bgRank hbg]
    decide
  have htri : triangularNum 3 = 6 := by decide
  have htail : iotaTail eg1Shifted = [4, 5, 4, 4, 2, 1] := by
    rw [iotaTail_def, hpref, hseq]
    rfl
  exact ⟨hpref, htri, hseq, htail⟩

/-- The Fu–Tang tail `[4, 5, 4, 4, 2, 1]` is a $(3, 2)$-sequence. -/
theorem eg1_isABSequence : IsABSequence 3 2 [4, 5, 4, 4, 2, 1] := by decide

/-- Green doubly-covered block cell counts for `[4, 5, 4, 4, 2, 1]`:
$b_1 = 4, b_2 = 1, b_3 = 3, b_4 = 1, b_5 = 1, b_6 = 0$. -/
theorem eg1_doublyCoveredCount :
    doublyCoveredCount [4, 5, 4, 4, 2, 1] 1 = 4 ∧
      doublyCoveredCount [4, 5, 4, 4, 2, 1] 2 = 1 ∧
      doublyCoveredCount [4, 5, 4, 4, 2, 1] 3 = 3 ∧
      doublyCoveredCount [4, 5, 4, 4, 2, 1] 4 = 1 ∧
      doublyCoveredCount [4, 5, 4, 4, 2, 1] 5 = 1 ∧
      doublyCoveredCount [4, 5, 4, 4, 2, 1] 6 = 0 := by decide

/-- Target Young diagram $(6, 3, 1)$ for the strict partition $(9, 7, 5, 4, 1)$. -/
def eg1Diagram : YoungDiagram := YoungDiagram.ofRowLens [6, 3, 1] (by decide)

/-- Largest part `6 = 4 + 2`, part count `3 = 4 + 1 - 2`, and size `10` of `eg1Diagram`. -/
theorem eg1Diagram_stats :
    eg1Diagram.rowLens = [6, 3, 1] ∧ eg1Diagram.rowLen 0 = 6 ∧
      eg1Diagram.colLen 0 = 3 ∧ eg1Diagram.card = 10 := by
  refine ⟨YoungDiagram.rowLens_ofRowLens_eq_self (by decide), ?_, ?_, ?_⟩
  · change (YoungDiagram.ofRowLens [6, 3, 1] _).rowLen 0 = 6
    rw [rowLen_ofRowLens_eq_getD _ (by decide) 0]
    rfl
  · change (YoungDiagram.ofRowLens [6, 3, 1] _).colLen 0 = 3
    rw [colLen_zero_ofRowLens_eq_length _ (by decide)]
    rfl
  · change (YoungDiagram.ofRowLens [6, 3, 1] _).card = 10
    rw [card_ofRowLens_eq_sum _ (by decide)]
    rfl

/-- Forward evaluation of `psiPlusEquiv` on `(9, 7, 5, 4, 1)` yields `(6, 3, 1)`. -/
theorem eg1_psiPlus_eq :
    (psiPlusEquiv (Or.inr rfl) 4 26 (by decide : (0 : ℤ) < 2) eg1Strict).1 = eg1Diagram := by
  rw [psiPlusEquiv_apply_coe]
  change (fuTangStrictEquiv eg1Shifted).2 = eg1Diagram
  rw [fuTangStrictEquiv_snd_eq_phiEquiv eg1Shifted_prefix_and_tail.2.2.2 eg1_isABSequence]
  exact phiEquiv_eq_ofRowLens eg1_isABSequence (by decide) (by decide) (by decide) (by decide)

/-- The image of `(9, 7, 5, 4, 1)` under `psiPlusEquiv` has row lengths `[6, 3, 1]`,
largest part `6 = 4 + 2`, part count `3 = 4 + 1 - 2`, and size `10`. -/
theorem eg1_psiPlus_rowLens :
    (psiPlusEquiv (Or.inr rfl) 4 26 (by decide : (0 : ℤ) < 2) eg1Strict).1.rowLens = [6, 3, 1] ∧
      (psiPlusEquiv (Or.inr rfl) 4 26 (by decide : (0 : ℤ) < 2) eg1Strict).1.rowLen 0 = 6 ∧
      (psiPlusEquiv (Or.inr rfl) 4 26 (by decide : (0 : ℤ) < 2) eg1Strict).1.colLen 0 = 3 ∧
      (psiPlusEquiv (Or.inr rfl) 4 26 (by decide : (0 : ℤ) < 2) eg1Strict).1.card = 10 := by
  rw [eg1_psiPlus_eq]
  exact eg1Diagram_stats

/-- Forward evaluation of `berkovichUncuBijection` on `(9, 7, 5, 4, 1)` equals the transpose
of `(6, 3, 1)`. -/
theorem eg1_berkovichUncuBijection :
    (berkovichUncuBijection (Or.inr rfl) 4 26 2 eg1Strict).1 =
      (YoungDiagram.ofRowLens [6, 3, 1] (by decide)).transpose := by
  rw [berkovichUncuBijection_of_pos (Or.inr rfl) 4 26 (by decide : (0 : ℤ) < 2),
    psiPlusConjEquiv_apply_coe, eg1_psiPlus_eq]
  rfl

/-- Reverse parameter recovery from $2k^2 - k = T_3$: $k = 2$ is the unique integer solution. -/
theorem eg1_recover_rank (k : ℤ) : 2 * k ^ 2 - k = (triangularNum 3 : ℤ) ↔ k = 2 :=
  int_quad_eq_iff 2 (triangularNum 3 : ℤ) (by decide) k

/-- Reverse recovery of $(N, \nu) = (4, 1)$ from $N + 2 = 6$ and $N + \nu - 2 = 3$. -/
theorem eg1_recover_bounds (N ν : ℕ) (hν : ν = 0 ∨ ν = 1) :
    N + 2 = 6 ∧ N + ν - 2 = 3 ↔ N = 4 ∧ ν = 1 := by
  rcases hν with rfl | rfl <;> omega

/-- Reverse weight recovery from $2|\pi| = n - T_3$: $n = 26$. -/
theorem eg1_recover_size (n : ℕ) :
    2 * (eg1Diagram.card : ℤ) = (n : ℤ) - (triangularNum 3 : ℤ) ↔ n = 26 := by
  have hcard : eg1Diagram.card = 10 := eg1Diagram_stats.2.2.2
  have htri : triangularNum 3 = 6 := by decide
  omega

/-- Reverse block-count recovery directly on `(6, 3, 1)` with offset $a = 3$:
$b_1 = 4, b_2 = 1, b_3 = 3, b_4 = 1, b_5 = 1, b_6 = 0$. -/
theorem eg1_recover_blockCounts :
    diagramBlockCount 3 (YoungDiagram.ofRowLens [6, 3, 1] (by decide)) 1 = 4 ∧
      diagramBlockCount 3 (YoungDiagram.ofRowLens [6, 3, 1] (by decide)) 2 = 1 ∧
      diagramBlockCount 3 (YoungDiagram.ofRowLens [6, 3, 1] (by decide)) 3 = 3 ∧
      diagramBlockCount 3 (YoungDiagram.ofRowLens [6, 3, 1] (by decide)) 4 = 1 ∧
      diagramBlockCount 3 (YoungDiagram.ofRowLens [6, 3, 1] (by decide)) 5 = 1 ∧
      diagramBlockCount 3 (YoungDiagram.ofRowLens [6, 3, 1] (by decide)) 6 = 0 := by
  simp only [diagramBlockCount_ofRowLens 3 (w := [6, 3, 1]) _ (by decide)]
  decide

/-- Recovery of `bgTriangularIndex 2 = 3`, double-counting sums, and the block recurrence
$d_i = b_{i-1} + b_i$ for `(6, 3, 1)`. -/
theorem eg1_recover_block_sum :
    bgTriangularIndex 2 = 3 ∧
      ([4, 5, 4, 4, 2, 1] : List ℕ).sum = 2 * eg1Diagram.card ∧
      eg1Shifted.card = triangularNum 3 + 2 * eg1Diagram.card ∧
      ∀ i : Fin 6,
        diagramBlockCount 3 eg1Diagram i.1 + diagramBlockCount 3 eg1Diagram (i.1 + 1) =
          ([4, 5, 4, 4, 2, 1] : List ℕ)[i.1] := by
  have hcard : eg1Diagram.card = 10 := eg1Diagram_stats.2.2.2
  have hscard : eg1Shifted.card = 26 :=
    (strictPartitionEquivShifted 26 (2 * 4 + 1) ⟨eg1Strict.1, eg1Strict.2.1, eg1Strict.2.2.2⟩).2.1
  have htri : triangularNum 3 = 6 := by decide
  refine ⟨by decide, by rw [hcard]; decide, by omega, fun i ↦ ?_⟩
  change diagramBlockCount 3 (YoungDiagram.ofRowLens [6, 3, 1] _) i.1 +
    diagramBlockCount 3 (YoungDiagram.ofRowLens [6, 3, 1] _) (i.1 + 1) = _
  simp only [diagramBlockCount_ofRowLens 3 (w := [6, 3, 1]) _ (by decide)]
  revert i
  decide

/-- Reverse extraction of the $(3, 2)$-sequence `[4, 5, 4, 4, 2, 1]` via `phiInvList` on
`(6, 3, 1)`. -/
theorem eg1_phiInvList :
    phiInvList 3 (YoungDiagram.ofRowLens [6, 3, 1] (by decide)) = [4, 5, 4, 4, 2, 1] :=
  phiInvList_eq_of_phiEquiv_eq eg1_isABSequence
    (phiEquiv_eq_ofRowLens eg1_isABSequence (by decide) (by decide) (by decide) (by decide))

/-- Prepending `[1, 2, 3]` to `phiInvList 3 (6, 3, 1)` recovers `shiftedColSeq eg1Shifted`, and
reconstructing via `shiftedOfColSeq` recovers `eg1Shifted`. -/
theorem eg1_recover_shifted :
    (List.range 3).map (· + 1) ++ phiInvList 3 eg1Diagram = shiftedColSeq eg1Shifted ∧
      ∀ hc : IsValidShiftedColSeq 5 ((List.range 3).map (· + 1) ++ phiInvList 3 eg1Diagram),
        shiftedOfColSeq 5 ((List.range 3).map (· + 1) ++ phiInvList 3 eg1Diagram) hc =
          eg1Shifted := by
  have hcol : (List.range 3).map (· + 1) ++ phiInvList 3 eg1Diagram = shiftedColSeq eg1Shifted := by
    change (List.range 3).map (· + 1) ++
      phiInvList 3 (YoungDiagram.ofRowLens [6, 3, 1] (by decide)) = shiftedColSeq eg1Shifted
    rw [eg1_phiInvList, eg1Shifted_prefix_and_tail.2.2.1]
    rfl
  refine ⟨hcol, fun hc ↦ ?_⟩
  have hrows : 5 = eg1Shifted.numRows := by
    change 5 = (strictPartitionEquivShifted 26 (2 * 4 + 1)
      ⟨eg1Strict.1, eg1Strict.2.1, eg1Strict.2.2.2⟩).1.numRows
    rw [strictPartitionEquivShifted_numRows]
    have hcard : eg1Strict.1.parts.card =
        (YoungDiagram.ofPartition eg1Strict.1).colLen 0 :=
      (YoungDiagram.colLen_zero_ofPartition eg1Strict.1).symm
    rw [hcard, ← YoungDiagram.length_rowLens, eg1Strict_stats.1]
    rfl
  exact shiftedOfColSeq_eq_of_eq eg1Shifted hrows hcol hc

/-- Exact inversion of `psiPlusEquiv` on `(6, 3, 1)` recovers `eg1Strict`. -/
theorem eg1_psiPlus_symm
    (h : 2 * ((YoungDiagram.ofRowLens [6, 3, 1] (by decide)).card : ℤ) =
        (26 : ℤ) - (2 * (2 : ℤ) ^ 2 - 2) ∧
      ((YoungDiagram.ofRowLens [6, 3, 1] (by decide)).rowLen 0 : ℤ) ≤ (4 : ℤ) + 2 ∧
      ((YoungDiagram.ofRowLens [6, 3, 1] (by decide)).colLen 0 : ℤ) ≤ (4 : ℤ) + (1 : ℤ) - 2) :
    (psiPlusEquiv (Or.inr rfl) 4 26 (by decide : (0 : ℤ) < 2)).symm
      ⟨YoungDiagram.ofRowLens [6, 3, 1] (by decide), h⟩ = eg1Strict :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext eg1_psiPlus_eq.symm)

/-- Exact inversion of `berkovichUncuBijection` on `(6, 3, 1)ᵀ` recovers `eg1Strict`. -/
theorem eg1_berkovichUncuBijection_symm
    (h : 2 * (((YoungDiagram.ofRowLens [6, 3, 1] (by decide)).transpose).card : ℤ) =
        (26 : ℤ) - (2 * (2 : ℤ) ^ 2 - 2) ∧
      (((YoungDiagram.ofRowLens [6, 3, 1] (by decide)).transpose).rowLen 0 : ℤ) ≤
        (4 : ℤ) + (1 : ℤ) - 2 ∧
      (((YoungDiagram.ofRowLens [6, 3, 1] (by decide)).transpose).colLen 0 : ℤ) ≤ (4 : ℤ) + 2) :
    (berkovichUncuBijection (Or.inr rfl) 4 26 2).symm
      ⟨(YoungDiagram.ofRowLens [6, 3, 1] (by decide)).transpose, h⟩ = eg1Strict :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext eg1_berkovichUncuBijection.symm)

/-! ### Example 4.2: `\pi_d = (12, 11, 6, 4, 2) \in \mathcal{D}_{35, -1}^{6, 0}` -/

/-- The strict partition $\pi_d = (12, 11, 6, 4, 2)$ in $\mathcal{D}_{35, -1}^{6, 0}$. -/
def eg2Strict : StrictBgBounded 35 (-1) 6 0 :=
  ⟨(YoungDiagram.ofRowLens [12, 11, 6, 4, 2] (by decide)).toPartition
      (by exact card_ofRowLens_eq_sum (by decide) (by decide)),
    by exact mem_distincts_toPartition_ofRowLens [12, 11, 6, 4, 2] (by decide) (by decide),
    by exact bgRank_toPartition_ofRowLens [12, 11, 6, 4, 2] (by decide) (by decide)
        [1, 2, 3, 4, 5, 5, 4, 3, 2, 2, 2, 2] (by decide) (by decide),
    by exact largestPart_le_toPartition_ofRowLens [12, 11, 6, 4, 2] (by decide) (by decide)⟩

/-- Row lengths, largest part, and BG-rank of `eg2Strict`. -/
theorem eg2Strict_stats :
    (YoungDiagram.ofPartition eg2Strict.1).rowLens = [12, 11, 6, 4, 2] ∧
      eg2Strict.1.largestPart = 12 ∧ partitionBgRank eg2Strict.1 = -1 := by
  refine ⟨?_, ?_, eg2Strict.2.2.1⟩
  · dsimp only [eg2Strict]
    exact rowLens_ofPartition_toPartition_ofRowLens [12, 11, 6, 4, 2] (by decide)
  · dsimp only [eg2Strict]
    exact largestPart_toPartition_ofRowLens [12, 11, 6, 4, 2] (by decide)

/-- Shifted Young diagram of `eg2Strict`. -/
def eg2Shifted : ShiftedYoungDiagram :=
  (strictPartitionEquivShifted 35 (2 * 6 + 0) ⟨eg2Strict.1, eg2Strict.2.1, eg2Strict.2.2.2⟩).1

/-- Prefix length $a = 2$, triangular part $T_2 = 3$, column-length sequence
`[1, 2, 3, 4, 5, 5, 4, 3, 2, 2, 2, 2]`, and tail `[3, 4, 5, 5, 4, 3, 2, 2, 2, 2]` of `eg2Shifted`.
-/
theorem eg2Shifted_prefix_and_tail :
    iotaPrefix eg2Shifted = 2 ∧ triangularNum 2 = 3 ∧
      shiftedColSeq eg2Shifted = [1, 2, 3, 4, 5, 5, 4, 3, 2, 2, 2, 2] ∧
      iotaTail eg2Shifted = [3, 4, 5, 5, 4, 3, 2, 2, 2, 2] := by
  have hshape : eg2Shifted.shape = YoungDiagram.ofRowLens [12, 11, 6, 4, 2] (by decide) := by
    change (strictPartitionEquivShifted 35 (2 * 6 + 0)
      ⟨eg2Strict.1, eg2Strict.2.1, eg2Strict.2.2.2⟩).1.shape = _
    rw [strictPartitionEquivShifted_shape]
    dsimp only [eg2Strict]
    exact YoungDiagram.ofPartition_toPartition _
  have hseq : shiftedColSeq eg2Shifted = [1, 2, 3, 4, 5, 5, 4, 3, 2, 2, 2, 2] :=
    shiftedColSeq_eq_of_shape_eq_ofRowLens eg2Shifted (by decide) hshape (by decide)
  have hbg : bgRank eg2Shifted.shape = -1 := by
    change bgRank (strictPartitionEquivShifted 35 (2 * 6 + 0)
      ⟨eg2Strict.1, eg2Strict.2.1, eg2Strict.2.2.2⟩).1.shape = -1
    rw [bgRank_strictPartitionEquivShifted]
    exact eg2Strict.2.2.1
  have hpref : iotaPrefix eg2Shifted = 2 := by
    rw [iotaPrefix_eq_of_bgRank hbg]
    decide
  have htri : triangularNum 2 = 3 := by decide
  have htail : iotaTail eg2Shifted = [3, 4, 5, 5, 4, 3, 2, 2, 2, 2] := by
    rw [iotaTail_def, hpref, hseq]
    rfl
  exact ⟨hpref, htri, hseq, htail⟩

/-- The Fu–Tang tail `[3, 4, 5, 5, 4, 3, 2, 2, 2, 2]` is a $(2, 3)$-sequence. -/
theorem eg2_isABSequence : IsABSequence 2 3 [3, 4, 5, 5, 4, 3, 2, 2, 2, 2] := by decide

/-- Green doubly-covered block cell counts for `[3, 4, 5, 5, 4, 3, 2, 2, 2, 2]`:
$b_1 = 3, b_2 = 1, b_3 = 4, b_4 = 1, b_5 = 3, b_6 = 0, b_7 = 2, b_8 = 0, b_9 = 2, b_{10} = 0$. -/
theorem eg2_doublyCoveredCount :
    doublyCoveredCount [3, 4, 5, 5, 4, 3, 2, 2, 2, 2] 1 = 3 ∧
      doublyCoveredCount [3, 4, 5, 5, 4, 3, 2, 2, 2, 2] 2 = 1 ∧
      doublyCoveredCount [3, 4, 5, 5, 4, 3, 2, 2, 2, 2] 3 = 4 ∧
      doublyCoveredCount [3, 4, 5, 5, 4, 3, 2, 2, 2, 2] 4 = 1 ∧
      doublyCoveredCount [3, 4, 5, 5, 4, 3, 2, 2, 2, 2] 5 = 3 ∧
      doublyCoveredCount [3, 4, 5, 5, 4, 3, 2, 2, 2, 2] 6 = 0 ∧
      doublyCoveredCount [3, 4, 5, 5, 4, 3, 2, 2, 2, 2] 7 = 2 ∧
      doublyCoveredCount [3, 4, 5, 5, 4, 3, 2, 2, 2, 2] 8 = 0 ∧
      doublyCoveredCount [3, 4, 5, 5, 4, 3, 2, 2, 2, 2] 9 = 2 ∧
      doublyCoveredCount [3, 4, 5, 5, 4, 3, 2, 2, 2, 2] 10 = 0 := by decide

/-- Target Young diagram $(5, 4, 3, 2, 2)$ for the strict partition $(12, 11, 6, 4, 2)$. -/
def eg2Diagram : YoungDiagram := YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)

/-- Largest part `5 < 7`, part count `5 = 6 - 1`, and size `16` of `eg2Diagram`. -/
theorem eg2Diagram_stats :
    eg2Diagram.rowLens = [5, 4, 3, 2, 2] ∧ eg2Diagram.rowLen 0 = 5 ∧
      eg2Diagram.colLen 0 = 5 ∧ eg2Diagram.card = 16 := by
  refine ⟨YoungDiagram.rowLens_ofRowLens_eq_self (by decide), ?_, ?_, ?_⟩
  · change (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] _).rowLen 0 = 5
    rw [rowLen_ofRowLens_eq_getD _ (by decide) 0]
    rfl
  · change (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] _).colLen 0 = 5
    rw [colLen_zero_ofRowLens_eq_length _ (by decide)]
    rfl
  · change (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] _).card = 16
    rw [card_ofRowLens_eq_sum _ (by decide)]
    rfl

/-- Forward evaluation of `psiMinusEquiv` on `(12, 11, 6, 4, 2)` yields `(5, 4, 3, 2, 2)`. -/
theorem eg2_psiMinus_eq :
    (psiMinusEquiv (Or.inl rfl) 6 35 (by decide : (-1 : ℤ) ≤ 0) eg2Strict).1 = eg2Diagram := by
  rw [psiMinusEquiv_apply_coe]
  change (fuTangStrictEquiv eg2Shifted).2 = eg2Diagram
  rw [fuTangStrictEquiv_snd_eq_phiEquiv eg2Shifted_prefix_and_tail.2.2.2 eg2_isABSequence]
  exact phiEquiv_eq_ofRowLens eg2_isABSequence (by decide) (by decide) (by decide) (by decide)

/-- The image of `(12, 11, 6, 4, 2)` under `psiMinusEquiv` has row lengths `[5, 4, 3, 2, 2]`,
largest part `5 < 7`, part count `5 = 6 - 1`, and size `16`. -/
theorem eg2_psiMinus_rowLens :
    (psiMinusEquiv (Or.inl rfl) 6 35 (by decide : (-1 : ℤ) ≤ 0) eg2Strict).1.rowLens =
        [5, 4, 3, 2, 2] ∧
      (psiMinusEquiv (Or.inl rfl) 6 35 (by decide : (-1 : ℤ) ≤ 0) eg2Strict).1.rowLen 0 = 5 ∧
      (psiMinusEquiv (Or.inl rfl) 6 35 (by decide : (-1 : ℤ) ≤ 0) eg2Strict).1.colLen 0 = 5 ∧
      (psiMinusEquiv (Or.inl rfl) 6 35 (by decide : (-1 : ℤ) ≤ 0) eg2Strict).1.card = 16 := by
  rw [eg2_psiMinus_eq]
  exact eg2Diagram_stats

/-- Forward evaluation of `berkovichUncuBijection` on `(12, 11, 6, 4, 2)` equals `(5, 4, 3, 2, 2)`.
-/
theorem eg2_berkovichUncuBijection :
    (berkovichUncuBijection (Or.inl rfl) 6 35 (-1) eg2Strict).1 = eg2Diagram := by
  rw [berkovichUncuBijection_of_nonpos (Or.inl rfl) 6 35 (by decide : (-1 : ℤ) ≤ 0)]
  exact eg2_psiMinus_eq

/-- Reverse parameter recovery from $2k^2 - k = T_2$: $k = -1$ is the unique integer solution.
-/
theorem eg2_recover_rank (k : ℤ) : 2 * k ^ 2 - k = (triangularNum 2 : ℤ) ↔ k = -1 :=
  int_quad_eq_iff (-1) (triangularNum 2 : ℤ) (by decide) k

/-- Reverse recovery of $(N, \nu) = (6, 0)$ from $N + \nu - (-1) = 7$ and $N + (-1) = 5$. -/
theorem eg2_recover_bounds (N ν : ℕ) (hν : ν = 0 ∨ ν = 1) :
    (N : ℤ) + (ν : ℤ) - (-1) = 7 ∧ (N : ℤ) + (-1) = 5 ↔ N = 6 ∧ ν = 0 := by
  rcases hν with rfl | rfl <;> omega

/-- Reverse weight recovery from $2|\pi| = n - T_2$: $n = 35$. -/
theorem eg2_recover_size (n : ℕ) :
    2 * (eg2Diagram.card : ℤ) = (n : ℤ) - (triangularNum 2 : ℤ) ↔ n = 35 := by
  have hcard : eg2Diagram.card = 16 := eg2Diagram_stats.2.2.2
  have htri : triangularNum 2 = 3 := by decide
  omega

/-- Reverse block-count recovery directly on `(5, 4, 3, 2, 2)` with offset $a = 2$:
$b_1 = 3, b_2 = 1, b_3 = 4, b_4 = 1, b_5 = 3, b_6 = 0, b_7 = 2, b_8 = 0, b_9 = 2, b_{10} = 0$. -/
theorem eg2_recover_blockCounts :
    diagramBlockCount 2 (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)) 1 = 3 ∧
      diagramBlockCount 2 (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)) 2 = 1 ∧
      diagramBlockCount 2 (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)) 3 = 4 ∧
      diagramBlockCount 2 (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)) 4 = 1 ∧
      diagramBlockCount 2 (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)) 5 = 3 ∧
      diagramBlockCount 2 (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)) 6 = 0 ∧
      diagramBlockCount 2 (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)) 7 = 2 ∧
      diagramBlockCount 2 (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)) 8 = 0 ∧
      diagramBlockCount 2 (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)) 9 = 2 ∧
      diagramBlockCount 2 (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)) 10 = 0 := by
  simp only [diagramBlockCount_ofRowLens 2 (w := [5, 4, 3, 2, 2]) _ (by decide)]
  decide

/-- Recovery of `bgTriangularIndex (-1) = 2`, double-counting sums, and the block recurrence
$d_i = b_{i-1} + b_i$ for `(5, 4, 3, 2, 2)`. -/
theorem eg2_recover_block_sum :
    bgTriangularIndex (-1) = 2 ∧
      ([3, 4, 5, 5, 4, 3, 2, 2, 2, 2] : List ℕ).sum = 2 * eg2Diagram.card ∧
      eg2Shifted.card = triangularNum 2 + 2 * eg2Diagram.card ∧
      ∀ i : Fin 10,
        diagramBlockCount 2 eg2Diagram i.1 + diagramBlockCount 2 eg2Diagram (i.1 + 1) =
          ([3, 4, 5, 5, 4, 3, 2, 2, 2, 2] : List ℕ)[i.1] := by
  have hcard : eg2Diagram.card = 16 := eg2Diagram_stats.2.2.2
  have hscard : eg2Shifted.card = 35 :=
    (strictPartitionEquivShifted 35 (2 * 6 + 0) ⟨eg2Strict.1, eg2Strict.2.1, eg2Strict.2.2.2⟩).2.1
  have htri : triangularNum 2 = 3 := by decide
  refine ⟨by decide, by rw [hcard]; decide, by omega, fun i ↦ ?_⟩
  change diagramBlockCount 2 (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] _) i.1 +
    diagramBlockCount 2 (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] _) (i.1 + 1) = _
  simp only [diagramBlockCount_ofRowLens 2 (w := [5, 4, 3, 2, 2]) _ (by decide)]
  revert i
  decide

/-- Reverse extraction of `[3, 4, 5, 5, 4, 3, 2, 2, 2, 2]` via `phiInvList` on
`(5, 4, 3, 2, 2)`. -/
theorem eg2_phiInvList :
    phiInvList 2 (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)) =
      [3, 4, 5, 5, 4, 3, 2, 2, 2, 2] :=
  phiInvList_eq_of_phiEquiv_eq eg2_isABSequence
    (phiEquiv_eq_ofRowLens eg2_isABSequence (by decide) (by decide) (by decide) (by decide))

/-- Prepending `[1, 2]` to `phiInvList 2 (5, 4, 3, 2, 2)` recovers `shiftedColSeq eg2Shifted`, and
reconstructing via `shiftedOfColSeq` recovers `eg2Shifted`. -/
theorem eg2_recover_shifted :
    (List.range 2).map (· + 1) ++ phiInvList 2 eg2Diagram = shiftedColSeq eg2Shifted ∧
      ∀ hc : IsValidShiftedColSeq 5 ((List.range 2).map (· + 1) ++ phiInvList 2 eg2Diagram),
        shiftedOfColSeq 5 ((List.range 2).map (· + 1) ++ phiInvList 2 eg2Diagram) hc =
          eg2Shifted := by
  have hcol : (List.range 2).map (· + 1) ++ phiInvList 2 eg2Diagram = shiftedColSeq eg2Shifted := by
    change (List.range 2).map (· + 1) ++
      phiInvList 2 (YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)) = shiftedColSeq eg2Shifted
    rw [eg2_phiInvList, eg2Shifted_prefix_and_tail.2.2.1]
    rfl
  refine ⟨hcol, fun hc ↦ ?_⟩
  have hrows : 5 = eg2Shifted.numRows := by
    change 5 = (strictPartitionEquivShifted 35 (2 * 6 + 0)
      ⟨eg2Strict.1, eg2Strict.2.1, eg2Strict.2.2.2⟩).1.numRows
    rw [strictPartitionEquivShifted_numRows]
    have hcard : eg2Strict.1.parts.card =
        (YoungDiagram.ofPartition eg2Strict.1).colLen 0 :=
      (YoungDiagram.colLen_zero_ofPartition eg2Strict.1).symm
    rw [hcard, ← YoungDiagram.length_rowLens, eg2Strict_stats.1]
    rfl
  exact shiftedOfColSeq_eq_of_eq eg2Shifted hrows hcol hc

/-- Exact inversion of `psiMinusEquiv` on `(5, 4, 3, 2, 2)` recovers `eg2Strict`. -/
theorem eg2_psiMinus_symm
    (h : 2 * ((YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)).card : ℤ) =
        (35 : ℤ) - (2 * (-1 : ℤ) ^ 2 - (-1 : ℤ)) ∧
      ((YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)).rowLen 0 : ℤ) ≤
        (6 : ℤ) + (0 : ℤ) - (-1 : ℤ) ∧
      ((YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)).colLen 0 : ℤ) ≤
        (6 : ℤ) + (-1 : ℤ)) :
    (psiMinusEquiv (Or.inl rfl) 6 35 (by decide : (-1 : ℤ) ≤ 0)).symm
      ⟨YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide), h⟩ = eg2Strict :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext eg2_psiMinus_eq.symm)

/-- Exact inversion of `berkovichUncuBijection` on `(5, 4, 3, 2, 2)` recovers `eg2Strict`. -/
theorem eg2_berkovichUncuBijection_symm
    (h : 2 * ((YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)).card : ℤ) =
        (35 : ℤ) - (2 * (-1 : ℤ) ^ 2 - (-1 : ℤ)) ∧
      ((YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)).rowLen 0 : ℤ) ≤
        (6 : ℤ) + (0 : ℤ) - (-1 : ℤ) ∧
      ((YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide)).colLen 0 : ℤ) ≤
        (6 : ℤ) + (-1 : ℤ)) :
    (berkovichUncuBijection (Or.inl rfl) 6 35 (-1)).symm
      ⟨YoungDiagram.ofRowLens [5, 4, 3, 2, 2] (by decide), h⟩ = eg2Strict :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext eg2_berkovichUncuBijection.symm)

/-! ### Example 4.3: `\pi_d = (11, 8, 6, 5, 4, 3, 2, 1) \in \mathcal{D}_{40, -2}^{5, 1}` -/

/-- The strict partition $\pi_d = (11, 8, 6, 5, 4, 3, 2, 1)$ in $\mathcal{D}_{40, -2}^{5, 1}$.
-/
def eg3Strict : StrictBgBounded 40 (-2) 5 1 :=
  ⟨(YoungDiagram.ofRowLens [11, 8, 6, 5, 4, 3, 2, 1] (by decide)).toPartition
      (by exact card_ofRowLens_eq_sum (by decide) (by decide)),
    by exact mem_distincts_toPartition_ofRowLens [11, 8, 6, 5, 4, 3, 2, 1]
        (by decide) (by decide),
    by exact bgRank_toPartition_ofRowLens [11, 8, 6, 5, 4, 3, 2, 1] (by decide) (by decide)
        [1, 2, 3, 4, 5, 6, 7, 8, 2, 1, 1] (by decide) (by decide),
    by exact largestPart_le_toPartition_ofRowLens [11, 8, 6, 5, 4, 3, 2, 1]
        (by decide) (by decide)⟩

/-- Row lengths, largest part, and BG-rank of `eg3Strict`. -/
theorem eg3Strict_stats :
    (YoungDiagram.ofPartition eg3Strict.1).rowLens = [11, 8, 6, 5, 4, 3, 2, 1] ∧
      eg3Strict.1.largestPart = 11 ∧ partitionBgRank eg3Strict.1 = -2 := by
  refine ⟨?_, ?_, eg3Strict.2.2.1⟩
  · dsimp only [eg3Strict]
    exact rowLens_ofPartition_toPartition_ofRowLens [11, 8, 6, 5, 4, 3, 2, 1] (by decide)
  · dsimp only [eg3Strict]
    exact largestPart_toPartition_ofRowLens [11, 8, 6, 5, 4, 3, 2, 1] (by decide)

/-- Shifted Young diagram of `eg3Strict`. -/
def eg3Shifted : ShiftedYoungDiagram :=
  (strictPartitionEquivShifted 40 (2 * 5 + 1) ⟨eg3Strict.1, eg3Strict.2.1, eg3Strict.2.2.2⟩).1

/-- Prefix length $a = 4$, triangular part $T_4 = 10$, column-length sequence
`[1, 2, 3, 4, 5, 6, 7, 8, 2, 1, 1]`, and tail `[5, 6, 7, 8, 2, 1, 1]` of `eg3Shifted`. -/
theorem eg3Shifted_prefix_and_tail :
    iotaPrefix eg3Shifted = 4 ∧ triangularNum 4 = 10 ∧
      shiftedColSeq eg3Shifted = [1, 2, 3, 4, 5, 6, 7, 8, 2, 1, 1] ∧
      iotaTail eg3Shifted = [5, 6, 7, 8, 2, 1, 1] := by
  have hshape :
      eg3Shifted.shape = YoungDiagram.ofRowLens [11, 8, 6, 5, 4, 3, 2, 1] (by decide) := by
    change (strictPartitionEquivShifted 40 (2 * 5 + 1)
      ⟨eg3Strict.1, eg3Strict.2.1, eg3Strict.2.2.2⟩).1.shape = _
    rw [strictPartitionEquivShifted_shape]
    dsimp only [eg3Strict]
    exact YoungDiagram.ofPartition_toPartition _
  have hseq : shiftedColSeq eg3Shifted = [1, 2, 3, 4, 5, 6, 7, 8, 2, 1, 1] :=
    shiftedColSeq_eq_of_shape_eq_ofRowLens eg3Shifted (by decide) hshape (by decide)
  have hbg : bgRank eg3Shifted.shape = -2 := by
    change bgRank (strictPartitionEquivShifted 40 (2 * 5 + 1)
      ⟨eg3Strict.1, eg3Strict.2.1, eg3Strict.2.2.2⟩).1.shape = -2
    rw [bgRank_strictPartitionEquivShifted]
    exact eg3Strict.2.2.1
  have hpref : iotaPrefix eg3Shifted = 4 := by
    rw [iotaPrefix_eq_of_bgRank hbg]
    decide
  have htri : triangularNum 4 = 10 := by decide
  have htail : iotaTail eg3Shifted = [5, 6, 7, 8, 2, 1, 1] := by
    rw [iotaTail_def, hpref, hseq]
    rfl
  exact ⟨hpref, htri, hseq, htail⟩

/-- The Fu–Tang tail `[5, 6, 7, 8, 2, 1, 1]` is a $(4, 4)$-sequence. -/
theorem eg3_isABSequence : IsABSequence 4 4 [5, 6, 7, 8, 2, 1, 1] := by decide

/-- Green doubly-covered block cell counts for `[5, 6, 7, 8, 2, 1, 1]`:
$b_1 = 5, b_2 = 1, b_3 = 6, b_4 = 2, b_5 = 0, b_6 = 1, b_7 = 0$. -/
theorem eg3_doublyCoveredCount :
    doublyCoveredCount [5, 6, 7, 8, 2, 1, 1] 1 = 5 ∧
      doublyCoveredCount [5, 6, 7, 8, 2, 1, 1] 2 = 1 ∧
      doublyCoveredCount [5, 6, 7, 8, 2, 1, 1] 3 = 6 ∧
      doublyCoveredCount [5, 6, 7, 8, 2, 1, 1] 4 = 2 ∧
      doublyCoveredCount [5, 6, 7, 8, 2, 1, 1] 5 = 0 ∧
      doublyCoveredCount [5, 6, 7, 8, 2, 1, 1] 6 = 1 ∧
      doublyCoveredCount [5, 6, 7, 8, 2, 1, 1] 7 = 0 := by decide

/-- Target Young diagram $(8, 7)$ for the strict partition $(11, 8, 6, 5, 4, 3, 2, 1)$. -/
def eg3Diagram : YoungDiagram := YoungDiagram.ofRowLens [8, 7] (by decide)

/-- Largest part `8 = 5 + 1 - (-2)`, part count `2 < 3`, and size `15` of `eg3Diagram`. -/
theorem eg3Diagram_stats :
    eg3Diagram.rowLens = [8, 7] ∧ eg3Diagram.rowLen 0 = 8 ∧
      eg3Diagram.colLen 0 = 2 ∧ eg3Diagram.card = 15 := by
  refine ⟨YoungDiagram.rowLens_ofRowLens_eq_self (by decide), ?_, ?_, ?_⟩
  · change (YoungDiagram.ofRowLens [8, 7] _).rowLen 0 = 8
    rw [rowLen_ofRowLens_eq_getD _ (by decide) 0]
    rfl
  · change (YoungDiagram.ofRowLens [8, 7] _).colLen 0 = 2
    rw [colLen_zero_ofRowLens_eq_length _ (by decide)]
    rfl
  · change (YoungDiagram.ofRowLens [8, 7] _).card = 15
    rw [card_ofRowLens_eq_sum _ (by decide)]
    rfl

/-- Forward evaluation of `psiMinusEquiv` on `(11, 8, 6, 5, 4, 3, 2, 1)` yields `(8, 7)`. -/
theorem eg3_psiMinus_eq :
    (psiMinusEquiv (Or.inr rfl) 5 40 (by decide : (-2 : ℤ) ≤ 0) eg3Strict).1 = eg3Diagram := by
  rw [psiMinusEquiv_apply_coe]
  change (fuTangStrictEquiv eg3Shifted).2 = eg3Diagram
  rw [fuTangStrictEquiv_snd_eq_phiEquiv eg3Shifted_prefix_and_tail.2.2.2 eg3_isABSequence]
  exact phiEquiv_eq_ofRowLens eg3_isABSequence (by decide) (by decide) (by decide) (by decide)

/-- The image of `(11, 8, 6, 5, 4, 3, 2, 1)` under `psiMinusEquiv` has row lengths `[8, 7]`,
largest part `8 = 5 + 1 - (-2)`, part count `2 < 3`, and size `15`. -/
theorem eg3_psiMinus_rowLens :
    (psiMinusEquiv (Or.inr rfl) 5 40 (by decide : (-2 : ℤ) ≤ 0) eg3Strict).1.rowLens = [8, 7] ∧
      (psiMinusEquiv (Or.inr rfl) 5 40 (by decide : (-2 : ℤ) ≤ 0) eg3Strict).1.rowLen 0 = 8 ∧
      (psiMinusEquiv (Or.inr rfl) 5 40 (by decide : (-2 : ℤ) ≤ 0) eg3Strict).1.colLen 0 = 2 ∧
      (psiMinusEquiv (Or.inr rfl) 5 40 (by decide : (-2 : ℤ) ≤ 0) eg3Strict).1.card = 15 := by
  rw [eg3_psiMinus_eq]
  exact eg3Diagram_stats

/-- Forward evaluation of `berkovichUncuBijection` on `(11, 8, 6, 5, 4, 3, 2, 1)` equals `(8, 7)`.
-/
theorem eg3_berkovichUncuBijection :
    (berkovichUncuBijection (Or.inr rfl) 5 40 (-2) eg3Strict).1 = eg3Diagram := by
  rw [berkovichUncuBijection_of_nonpos (Or.inr rfl) 5 40 (by decide : (-2 : ℤ) ≤ 0)]
  exact eg3_psiMinus_eq

/-- Reverse parameter recovery from $2k^2 - k = T_4$: $k = -2$ is the unique integer solution.
-/
theorem eg3_recover_rank (k : ℤ) : 2 * k ^ 2 - k = (triangularNum 4 : ℤ) ↔ k = -2 :=
  int_quad_eq_iff (-2) (triangularNum 4 : ℤ) (by decide) k

/-- Reverse recovery of $(N, \nu) = (5, 1)$ from $N + \nu - (-2) = 8$ and $N + (-2) = 3$. -/
theorem eg3_recover_bounds (N ν : ℕ) (hν : ν = 0 ∨ ν = 1) :
    (N : ℤ) + (ν : ℤ) - (-2) = 8 ∧ (N : ℤ) + (-2) = 3 ↔ N = 5 ∧ ν = 1 := by
  rcases hν with rfl | rfl <;> omega

/-- Reverse weight recovery from $2|\pi| = n - T_4$: $n = 40$. -/
theorem eg3_recover_size (n : ℕ) :
    2 * (eg3Diagram.card : ℤ) = (n : ℤ) - (triangularNum 4 : ℤ) ↔ n = 40 := by
  have hcard : eg3Diagram.card = 15 := eg3Diagram_stats.2.2.2
  have htri : triangularNum 4 = 10 := by decide
  omega

/-- Reverse block-count recovery directly on `(8, 7)` with offset $a = 4$:
$b_1 = 5, b_2 = 1, b_3 = 6, b_4 = 2, b_5 = 0, b_6 = 1, b_7 = 0$. -/
theorem eg3_recover_blockCounts :
    diagramBlockCount 4 (YoungDiagram.ofRowLens [8, 7] (by decide)) 1 = 5 ∧
      diagramBlockCount 4 (YoungDiagram.ofRowLens [8, 7] (by decide)) 2 = 1 ∧
      diagramBlockCount 4 (YoungDiagram.ofRowLens [8, 7] (by decide)) 3 = 6 ∧
      diagramBlockCount 4 (YoungDiagram.ofRowLens [8, 7] (by decide)) 4 = 2 ∧
      diagramBlockCount 4 (YoungDiagram.ofRowLens [8, 7] (by decide)) 5 = 0 ∧
      diagramBlockCount 4 (YoungDiagram.ofRowLens [8, 7] (by decide)) 6 = 1 ∧
      diagramBlockCount 4 (YoungDiagram.ofRowLens [8, 7] (by decide)) 7 = 0 := by
  simp only [diagramBlockCount_ofRowLens 4 (w := [8, 7]) _ (by decide)]
  decide

/-- Recovery of `bgTriangularIndex (-2) = 4`, double-counting sums, and the block recurrence
$d_i = b_{i-1} + b_i$ for `(8, 7)`. -/
theorem eg3_recover_block_sum :
    bgTriangularIndex (-2) = 4 ∧
      ([5, 6, 7, 8, 2, 1, 1] : List ℕ).sum = 2 * eg3Diagram.card ∧
      eg3Shifted.card = triangularNum 4 + 2 * eg3Diagram.card ∧
      ∀ i : Fin 7,
        diagramBlockCount 4 eg3Diagram i.1 + diagramBlockCount 4 eg3Diagram (i.1 + 1) =
          ([5, 6, 7, 8, 2, 1, 1] : List ℕ)[i.1] := by
  have hcard : eg3Diagram.card = 15 := eg3Diagram_stats.2.2.2
  have hscard : eg3Shifted.card = 40 :=
    (strictPartitionEquivShifted 40 (2 * 5 + 1) ⟨eg3Strict.1, eg3Strict.2.1, eg3Strict.2.2.2⟩).2.1
  have htri : triangularNum 4 = 10 := by decide
  refine ⟨by decide, by rw [hcard]; decide, by omega, fun i ↦ ?_⟩
  change diagramBlockCount 4 (YoungDiagram.ofRowLens [8, 7] _) i.1 +
    diagramBlockCount 4 (YoungDiagram.ofRowLens [8, 7] _) (i.1 + 1) = _
  simp only [diagramBlockCount_ofRowLens 4 (w := [8, 7]) _ (by decide)]
  revert i
  decide

/-- Reverse extraction of `[5, 6, 7, 8, 2, 1, 1]` via `phiInvList` on `(8, 7)`. -/
theorem eg3_phiInvList :
    phiInvList 4 (YoungDiagram.ofRowLens [8, 7] (by decide)) = [5, 6, 7, 8, 2, 1, 1] :=
  phiInvList_eq_of_phiEquiv_eq eg3_isABSequence
    (phiEquiv_eq_ofRowLens eg3_isABSequence (by decide) (by decide) (by decide) (by decide))

/-- Prepending `[1, 2, 3, 4]` to `phiInvList 4 (8, 7)` recovers `shiftedColSeq eg3Shifted`, and
reconstructing via `shiftedOfColSeq` recovers `eg3Shifted`. -/
theorem eg3_recover_shifted :
    (List.range 4).map (· + 1) ++ phiInvList 4 eg3Diagram = shiftedColSeq eg3Shifted ∧
      ∀ hc : IsValidShiftedColSeq 8 ((List.range 4).map (· + 1) ++ phiInvList 4 eg3Diagram),
        shiftedOfColSeq 8 ((List.range 4).map (· + 1) ++ phiInvList 4 eg3Diagram) hc =
          eg3Shifted := by
  have hcol : (List.range 4).map (· + 1) ++ phiInvList 4 eg3Diagram = shiftedColSeq eg3Shifted := by
    change (List.range 4).map (· + 1) ++
      phiInvList 4 (YoungDiagram.ofRowLens [8, 7] (by decide)) = shiftedColSeq eg3Shifted
    rw [eg3_phiInvList, eg3Shifted_prefix_and_tail.2.2.1]
    rfl
  refine ⟨hcol, fun hc ↦ ?_⟩
  have hrows : 8 = eg3Shifted.numRows := by
    change 8 = (strictPartitionEquivShifted 40 (2 * 5 + 1)
      ⟨eg3Strict.1, eg3Strict.2.1, eg3Strict.2.2.2⟩).1.numRows
    rw [strictPartitionEquivShifted_numRows]
    have hcard : eg3Strict.1.parts.card =
        (YoungDiagram.ofPartition eg3Strict.1).colLen 0 :=
      (YoungDiagram.colLen_zero_ofPartition eg3Strict.1).symm
    rw [hcard, ← YoungDiagram.length_rowLens, eg3Strict_stats.1]
    rfl
  exact shiftedOfColSeq_eq_of_eq eg3Shifted hrows hcol hc

/-- Exact inversion of `psiMinusEquiv` on `(8, 7)` recovers `eg3Strict`. -/
theorem eg3_psiMinus_symm
    (h : 2 * ((YoungDiagram.ofRowLens [8, 7] (by decide)).card : ℤ) =
        (40 : ℤ) - (2 * (-2 : ℤ) ^ 2 - (-2 : ℤ)) ∧
      ((YoungDiagram.ofRowLens [8, 7] (by decide)).rowLen 0 : ℤ) ≤
        (5 : ℤ) + (1 : ℤ) - (-2 : ℤ) ∧
      ((YoungDiagram.ofRowLens [8, 7] (by decide)).colLen 0 : ℤ) ≤
        (5 : ℤ) + (-2 : ℤ)) :
    (psiMinusEquiv (Or.inr rfl) 5 40 (by decide : (-2 : ℤ) ≤ 0)).symm
      ⟨YoungDiagram.ofRowLens [8, 7] (by decide), h⟩ = eg3Strict :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext eg3_psiMinus_eq.symm)

/-- Exact inversion of `berkovichUncuBijection` on `(8, 7)` recovers `eg3Strict`. -/
theorem eg3_berkovichUncuBijection_symm
    (h : 2 * ((YoungDiagram.ofRowLens [8, 7] (by decide)).card : ℤ) =
        (40 : ℤ) - (2 * (-2 : ℤ) ^ 2 - (-2 : ℤ)) ∧
      ((YoungDiagram.ofRowLens [8, 7] (by decide)).rowLen 0 : ℤ) ≤
        (5 : ℤ) + (1 : ℤ) - (-2 : ℤ) ∧
      ((YoungDiagram.ofRowLens [8, 7] (by decide)).colLen 0 : ℤ) ≤
        (5 : ℤ) + (-2 : ℤ)) :
    (berkovichUncuBijection (Or.inr rfl) 5 40 (-2)).symm
      ⟨YoungDiagram.ofRowLens [8, 7] (by decide), h⟩ = eg3Strict :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext eg3_berkovichUncuBijection.symm)

/-! ### Example 4.4: `\pi_d = (11, 8, 7, 4, 3, 1) \in \mathcal{D}_{34, 2}^{6, 1}` -/

/-- The strict partition $\pi_d = (11, 8, 7, 4, 3, 1)$ in $\mathcal{D}_{34, 2}^{6, 1}$. -/
def eg4Strict : StrictBgBounded 34 2 6 1 :=
  ⟨(YoungDiagram.ofRowLens [11, 8, 7, 4, 3, 1] (by decide)).toPartition
      (by exact card_ofRowLens_eq_sum (by decide) (by decide)),
    by exact mem_distincts_toPartition_ofRowLens [11, 8, 7, 4, 3, 1] (by decide) (by decide),
    by exact bgRank_toPartition_ofRowLens [11, 8, 7, 4, 3, 1] (by decide) (by decide)
        [1, 2, 3, 4, 5, 6, 5, 3, 3, 1, 1] (by decide) (by decide),
    by exact largestPart_le_toPartition_ofRowLens [11, 8, 7, 4, 3, 1] (by decide) (by decide)⟩

/-- Row lengths, largest part, and BG-rank of `eg4Strict`. -/
theorem eg4Strict_stats :
    (YoungDiagram.ofPartition eg4Strict.1).rowLens = [11, 8, 7, 4, 3, 1] ∧
      eg4Strict.1.largestPart = 11 ∧ partitionBgRank eg4Strict.1 = 2 := by
  refine ⟨?_, ?_, eg4Strict.2.2.1⟩
  · dsimp only [eg4Strict]
    exact rowLens_ofPartition_toPartition_ofRowLens [11, 8, 7, 4, 3, 1] (by decide)
  · dsimp only [eg4Strict]
    exact largestPart_toPartition_ofRowLens [11, 8, 7, 4, 3, 1] (by decide)

/-- Shifted Young diagram of `eg4Strict`. -/
def eg4Shifted : ShiftedYoungDiagram :=
  (strictPartitionEquivShifted 34 (2 * 6 + 1) ⟨eg4Strict.1, eg4Strict.2.1, eg4Strict.2.2.2⟩).1

/-- Prefix length $a = 3$, triangular part $T_3 = 6$, column-length sequence
`[1, 2, 3, 4, 5, 6, 5, 3, 3, 1, 1]`, and tail `[4, 5, 6, 5, 3, 3, 1, 1]` of `eg4Shifted`. -/
theorem eg4Shifted_prefix_and_tail :
    iotaPrefix eg4Shifted = 3 ∧ triangularNum 3 = 6 ∧
      shiftedColSeq eg4Shifted = [1, 2, 3, 4, 5, 6, 5, 3, 3, 1, 1] ∧
      iotaTail eg4Shifted = [4, 5, 6, 5, 3, 3, 1, 1] := by
  have hshape : eg4Shifted.shape = YoungDiagram.ofRowLens [11, 8, 7, 4, 3, 1] (by decide) := by
    change (strictPartitionEquivShifted 34 (2 * 6 + 1)
      ⟨eg4Strict.1, eg4Strict.2.1, eg4Strict.2.2.2⟩).1.shape = _
    rw [strictPartitionEquivShifted_shape]
    dsimp only [eg4Strict]
    exact YoungDiagram.ofPartition_toPartition _
  have hseq : shiftedColSeq eg4Shifted = [1, 2, 3, 4, 5, 6, 5, 3, 3, 1, 1] :=
    shiftedColSeq_eq_of_shape_eq_ofRowLens eg4Shifted (by decide) hshape (by decide)
  have hbg : bgRank eg4Shifted.shape = 2 := by
    change bgRank (strictPartitionEquivShifted 34 (2 * 6 + 1)
      ⟨eg4Strict.1, eg4Strict.2.1, eg4Strict.2.2.2⟩).1.shape = 2
    rw [bgRank_strictPartitionEquivShifted]
    exact eg4Strict.2.2.1
  have hpref : iotaPrefix eg4Shifted = 3 := by
    rw [iotaPrefix_eq_of_bgRank hbg]
    decide
  have htri : triangularNum 3 = 6 := by decide
  have htail : iotaTail eg4Shifted = [4, 5, 6, 5, 3, 3, 1, 1] := by
    rw [iotaTail_def, hpref, hseq]
    rfl
  exact ⟨hpref, htri, hseq, htail⟩

/-- The Fu–Tang tail `[4, 5, 6, 5, 3, 3, 1, 1]` is a $(3, 3)$-sequence. -/
theorem eg4_isABSequence : IsABSequence 3 3 [4, 5, 6, 5, 3, 3, 1, 1] := by decide

/-- Green doubly-covered block cell counts for `[4, 5, 6, 5, 3, 3, 1, 1]`:
$b_1 = 4, b_2 = 1, b_3 = 5, b_4 = 0, b_5 = 3, b_6 = 0, b_7 = 1, b_8 = 0$. -/
theorem eg4_doublyCoveredCount :
    doublyCoveredCount [4, 5, 6, 5, 3, 3, 1, 1] 1 = 4 ∧
      doublyCoveredCount [4, 5, 6, 5, 3, 3, 1, 1] 2 = 1 ∧
      doublyCoveredCount [4, 5, 6, 5, 3, 3, 1, 1] 3 = 5 ∧
      doublyCoveredCount [4, 5, 6, 5, 3, 3, 1, 1] 4 = 0 ∧
      doublyCoveredCount [4, 5, 6, 5, 3, 3, 1, 1] 5 = 3 ∧
      doublyCoveredCount [4, 5, 6, 5, 3, 3, 1, 1] 6 = 0 ∧
      doublyCoveredCount [4, 5, 6, 5, 3, 3, 1, 1] 7 = 1 ∧
      doublyCoveredCount [4, 5, 6, 5, 3, 3, 1, 1] 8 = 0 := by decide

/-- Target Young diagram $(5, 5, 3, 1)$ for the strict partition $(11, 8, 7, 4, 3, 1)$. -/
def eg4Diagram : YoungDiagram := YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)

/-- Largest part `5 < 8`, part count `4 < 5`, and size `14` of `eg4Diagram`. -/
theorem eg4Diagram_stats :
    eg4Diagram.rowLens = [5, 5, 3, 1] ∧ eg4Diagram.rowLen 0 = 5 ∧
      eg4Diagram.colLen 0 = 4 ∧ eg4Diagram.card = 14 := by
  refine ⟨YoungDiagram.rowLens_ofRowLens_eq_self (by decide), ?_, ?_, ?_⟩
  · change (YoungDiagram.ofRowLens [5, 5, 3, 1] _).rowLen 0 = 5
    rw [rowLen_ofRowLens_eq_getD _ (by decide) 0]
    rfl
  · change (YoungDiagram.ofRowLens [5, 5, 3, 1] _).colLen 0 = 4
    rw [colLen_zero_ofRowLens_eq_length _ (by decide)]
    rfl
  · change (YoungDiagram.ofRowLens [5, 5, 3, 1] _).card = 14
    rw [card_ofRowLens_eq_sum _ (by decide)]
    rfl

/-- Forward evaluation of `psiPlusEquiv` on `(11, 8, 7, 4, 3, 1)` yields `(5, 5, 3, 1)`. -/
theorem eg4_psiPlus_eq :
    (psiPlusEquiv (Or.inr rfl) 6 34 (by decide : (0 : ℤ) < 2) eg4Strict).1 = eg4Diagram := by
  rw [psiPlusEquiv_apply_coe]
  change (fuTangStrictEquiv eg4Shifted).2 = eg4Diagram
  rw [fuTangStrictEquiv_snd_eq_phiEquiv eg4Shifted_prefix_and_tail.2.2.2 eg4_isABSequence]
  exact phiEquiv_eq_ofRowLens eg4_isABSequence (by decide) (by decide) (by decide) (by decide)

/-- The image of `(11, 8, 7, 4, 3, 1)` under `psiPlusEquiv` has row lengths `[5, 5, 3, 1]`,
largest part `5 < 8`, part count `4 < 5`, and size `14`. -/
theorem eg4_psiPlus_rowLens :
    (psiPlusEquiv (Or.inr rfl) 6 34 (by decide : (0 : ℤ) < 2) eg4Strict).1.rowLens =
        [5, 5, 3, 1] ∧
      (psiPlusEquiv (Or.inr rfl) 6 34 (by decide : (0 : ℤ) < 2) eg4Strict).1.rowLen 0 = 5 ∧
      (psiPlusEquiv (Or.inr rfl) 6 34 (by decide : (0 : ℤ) < 2) eg4Strict).1.colLen 0 = 4 ∧
      (psiPlusEquiv (Or.inr rfl) 6 34 (by decide : (0 : ℤ) < 2) eg4Strict).1.card = 14 := by
  rw [eg4_psiPlus_eq]
  exact eg4Diagram_stats

/-- Forward evaluation of `berkovichUncuBijection` on `(11, 8, 7, 4, 3, 1)` equals the transpose
of `(5, 5, 3, 1)`. -/
theorem eg4_berkovichUncuBijection :
    (berkovichUncuBijection (Or.inr rfl) 6 34 2 eg4Strict).1 =
      (YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)).transpose := by
  rw [berkovichUncuBijection_of_pos (Or.inr rfl) 6 34 (by decide : (0 : ℤ) < 2),
    psiPlusConjEquiv_apply_coe, eg4_psiPlus_eq]
  rfl

/-- Reverse parameter recovery from $2k^2 - k = T_3$: $k = 2$ is the unique integer solution. -/
theorem eg4_recover_rank (k : ℤ) : 2 * k ^ 2 - k = (triangularNum 3 : ℤ) ↔ k = 2 :=
  int_quad_eq_iff 2 (triangularNum 3 : ℤ) (by decide) k

/-- Reverse recovery of $(N, \nu) = (6, 1)$ from $N + 2 = 8$ and $N + \nu - 2 = 5$. -/
theorem eg4_recover_bounds (N ν : ℕ) (hν : ν = 0 ∨ ν = 1) :
    N + 2 = 8 ∧ N + ν - 2 = 5 ↔ N = 6 ∧ ν = 1 := by
  rcases hν with rfl | rfl <;> omega

/-- Reverse weight recovery from $2|\pi| = n - T_3$: $n = 34$. -/
theorem eg4_recover_size (n : ℕ) :
    2 * (eg4Diagram.card : ℤ) = (n : ℤ) - (triangularNum 3 : ℤ) ↔ n = 34 := by
  have hcard : eg4Diagram.card = 14 := eg4Diagram_stats.2.2.2
  have htri : triangularNum 3 = 6 := by decide
  omega

/-- Exact block-3 count $b_3 = 5$ in the block diagram of `(5, 5, 3, 1)` with offset $a = 3$. -/
theorem eg4_diagramBlockCount_three :
    diagramBlockCount 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)) 3 = 5 := by
  rw [diagramBlockCount_ofRowLens 3 (w := [5, 5, 3, 1]) _ (by decide)]
  decide

/-- Reverse block-count recovery directly on `(5, 5, 3, 1)` with offset $a = 3$:
$b_1 = 4, b_2 = 1, b_3 = 5, b_4 = 0, b_5 = 3, b_6 = 0, b_7 = 1, b_8 = 0$. -/
theorem eg4_recover_blockCounts :
    diagramBlockCount 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)) 1 = 4 ∧
      diagramBlockCount 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)) 2 = 1 ∧
      diagramBlockCount 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)) 3 = 5 ∧
      diagramBlockCount 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)) 4 = 0 ∧
      diagramBlockCount 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)) 5 = 3 ∧
      diagramBlockCount 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)) 6 = 0 ∧
      diagramBlockCount 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)) 7 = 1 ∧
      diagramBlockCount 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)) 8 = 0 := by
  simp only [diagramBlockCount_ofRowLens 3 (w := [5, 5, 3, 1]) _ (by decide)]
  decide

/-- Recovery of `bgTriangularIndex 2 = 3`, double-counting sums, the block recurrence
$d_i = b_{i-1} + b_i$ for `(5, 5, 3, 1)`, and in particular $b_2 + b_3 = 1 + 5 = 6$. -/
theorem eg4_recover_block_sum :
    bgTriangularIndex 2 = 3 ∧
      ([4, 5, 6, 5, 3, 3, 1, 1] : List ℕ).sum = 2 * eg4Diagram.card ∧
      eg4Shifted.card = triangularNum 3 + 2 * eg4Diagram.card ∧
      diagramBlockCount 3 eg4Diagram 2 + diagramBlockCount 3 eg4Diagram 3 = 6 ∧
      ∀ i : Fin 8,
        diagramBlockCount 3 eg4Diagram i.1 + diagramBlockCount 3 eg4Diagram (i.1 + 1) =
          ([4, 5, 6, 5, 3, 3, 1, 1] : List ℕ)[i.1] := by
  have hcard : eg4Diagram.card = 14 := eg4Diagram_stats.2.2.2
  have hscard : eg4Shifted.card = 34 :=
    (strictPartitionEquivShifted 34 (2 * 6 + 1) ⟨eg4Strict.1, eg4Strict.2.1, eg4Strict.2.2.2⟩).2.1
  have htri : triangularNum 3 = 6 := by decide
  refine ⟨by decide, by rw [hcard]; decide, by omega, ?_, fun i ↦ ?_⟩
  · change diagramBlockCount 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] _) 2 +
      diagramBlockCount 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] _) 3 = 6
    simp only [diagramBlockCount_ofRowLens 3 (w := [5, 5, 3, 1]) _ (by decide)]
    decide
  · change diagramBlockCount 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] _) i.1 +
      diagramBlockCount 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] _) (i.1 + 1) = _
    simp only [diagramBlockCount_ofRowLens 3 (w := [5, 5, 3, 1]) _ (by decide)]
    revert i
    decide

/-- Reverse extraction of `[4, 5, 6, 5, 3, 3, 1, 1]` via `phiInvList` on `(5, 5, 3, 1)`. -/
theorem eg4_phiInvList :
    phiInvList 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)) = [4, 5, 6, 5, 3, 3, 1, 1] :=
  phiInvList_eq_of_phiEquiv_eq eg4_isABSequence
    (phiEquiv_eq_ofRowLens eg4_isABSequence (by decide) (by decide) (by decide) (by decide))

/-- Prepending `[1, 2, 3]` to `phiInvList 3 (5, 5, 3, 1)` recovers `shiftedColSeq eg4Shifted`, and
reconstructing via `shiftedOfColSeq` recovers `eg4Shifted`. -/
theorem eg4_recover_shifted :
    (List.range 3).map (· + 1) ++ phiInvList 3 eg4Diagram = shiftedColSeq eg4Shifted ∧
      ∀ hc : IsValidShiftedColSeq 6 ((List.range 3).map (· + 1) ++ phiInvList 3 eg4Diagram),
        shiftedOfColSeq 6 ((List.range 3).map (· + 1) ++ phiInvList 3 eg4Diagram) hc =
          eg4Shifted := by
  have hcol : (List.range 3).map (· + 1) ++ phiInvList 3 eg4Diagram = shiftedColSeq eg4Shifted := by
    change (List.range 3).map (· + 1) ++
      phiInvList 3 (YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)) = shiftedColSeq eg4Shifted
    rw [eg4_phiInvList, eg4Shifted_prefix_and_tail.2.2.1]
    rfl
  refine ⟨hcol, fun hc ↦ ?_⟩
  have hrows : 6 = eg4Shifted.numRows := by
    change 6 = (strictPartitionEquivShifted 34 (2 * 6 + 1)
      ⟨eg4Strict.1, eg4Strict.2.1, eg4Strict.2.2.2⟩).1.numRows
    rw [strictPartitionEquivShifted_numRows]
    have hcard : eg4Strict.1.parts.card =
        (YoungDiagram.ofPartition eg4Strict.1).colLen 0 :=
      (YoungDiagram.colLen_zero_ofPartition eg4Strict.1).symm
    rw [hcard, ← YoungDiagram.length_rowLens, eg4Strict_stats.1]
    rfl
  exact shiftedOfColSeq_eq_of_eq eg4Shifted hrows hcol hc

/-- Exact inversion of `psiPlusEquiv` on `(5, 5, 3, 1)` recovers `eg4Strict`. -/
theorem eg4_psiPlus_symm
    (h : 2 * ((YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)).card : ℤ) =
        (34 : ℤ) - (2 * (2 : ℤ) ^ 2 - 2) ∧
      ((YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)).rowLen 0 : ℤ) ≤ (6 : ℤ) + 2 ∧
      ((YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)).colLen 0 : ℤ) ≤ (6 : ℤ) + (1 : ℤ) - 2) :
    (psiPlusEquiv (Or.inr rfl) 6 34 (by decide : (0 : ℤ) < 2)).symm
      ⟨YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide), h⟩ = eg4Strict :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext eg4_psiPlus_eq.symm)

/-- Exact inversion of `berkovichUncuBijection` on `(5, 5, 3, 1)ᵀ` recovers `eg4Strict`. -/
theorem eg4_berkovichUncuBijection_symm
    (h : 2 * (((YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)).transpose).card : ℤ) =
        (34 : ℤ) - (2 * (2 : ℤ) ^ 2 - 2) ∧
      (((YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)).transpose).rowLen 0 : ℤ) ≤
        (6 : ℤ) + (1 : ℤ) - 2 ∧
      (((YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)).transpose).colLen 0 : ℤ) ≤ (6 : ℤ) + 2) :
    (berkovichUncuBijection (Or.inr rfl) 6 34 2).symm
      ⟨(YoungDiagram.ofRowLens [5, 5, 3, 1] (by decide)).transpose, h⟩ = eg4Strict :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext eg4_berkovichUncuBijection.symm)

end Papers.arxiv_2309_07785

end
