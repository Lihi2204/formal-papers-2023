module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritram Dhar, Avi Mukhopadhyay, "A
   bijective proof of an identity of Berkovich and Uncu", arXiv:2309.07785,
   https://arxiv.org/abs/2309.07785v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Papers.arxiv_2309_07785.ABSequences
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.Partitions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fu–Tang's Block Bijection and Block-Index Formulas

This module formalizes Fu–Tang's weight-halving bijection $\phi_a : \mathcal{S}_{a, b} \simeq
\mathcal{P}_{a, b}$ (Section 2.2, , ) together with the block-index,
largest-part, and row-count identities used in Section 3 of Aritram Dhar and Avi
Mukhopadhyay, *"A bijective proof of an identity of Berkovich and Uncu"* (`arXiv:2309.07785v1`),
under standard Lean axioms. All prerequisites from `Papers.arxiv_2309_07785.ABSequences` are
publicly re-exported.

## Main declarations

* `Papers.arxiv_2309_07785.diagramBlockCount`, `Papers.arxiv_2309_07785.lastBlockIndex`:
  cell counts per block $B_i$ and the last occupied block index $I$ of a `YoungDiagram`.
* `Papers.arxiv_2309_07785.phiMap`, `Papers.arxiv_2309_07785.phiInv`,
  `Papers.arxiv_2309_07785.phiEquiv`: Fu–Tang's weight-halving bijection
  $\phi_a : \mathcal{S}_{a, b} \simeq \mathcal{P}_{a, b}$ with $|\Delta| = 2 |\phi_a(\Delta)|$.
* `Papers.arxiv_2309_07785.evenBlockCount`: identities relating $I$, $E$, `μ.rowLen 0`,
  `μ.colLen 0`, and `Δ.1.length` (including $b = 1$ specializations and Figure 3 checks).

## Source correspondence

* Section 2.2: `phiMap`, `phiInv`, `phiEquiv`,
  `sum_eq_two_mul_card_phiEquiv`, `example_fig3_*`.
* Section 3: `lastBlockIndex_phiEquiv`, `rowLen_zero_phiEquiv`,
  `evenBlockCount_le_div_two`, `lastBlockIndex_eq_two_mul_evenBlockCount_of_even`,
  `colLen_zero_phiEquiv_le`, `lastBlockIndex_eq_two_mul_colLen_sub_one_of_odd`, and $b = 1$
  specializations.
-/

@[expose] public section

namespace Papers.arxiv_2309_07785

/-! ### Fu–Tang's bijection `\phi_a` and block-index formulas -/

/-- Number of cells of a Young diagram `μ` lying in the 1-indexed block $B_i$. -/
def diagramBlockCount (a : ℕ) (μ : YoungDiagram) (i : ℕ) : ℕ :=
  (μ.cells.filter fun c ↦ cellBlockIndex a c = i).card

/-- Definitional unfolding of `diagramBlockCount`. -/
theorem diagramBlockCount_def (a : ℕ) (μ : YoungDiagram) (i : ℕ) :
    diagramBlockCount a μ i = (μ.cells.filter fun c ↦ cellBlockIndex a c = i).card := rfl

/-- `diagramBlockCount a μ 0 = 0` since all block indices are at least `1`. -/
@[simp, grind =]
theorem diagramBlockCount_zero (a : ℕ) (μ : YoungDiagram) : diagramBlockCount a μ 0 = 0 := by
  rw [diagramBlockCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _; have := one_le_cellBlockIndex a c; omega

/-- Index $I$ of the last present block in the block diagram representation of `μ`. -/
def lastBlockIndex (a : ℕ) (μ : YoungDiagram) : ℕ :=
  (μ.cells.image (cellBlockIndex a)).sup id

/-- Definitional unfolding of `lastBlockIndex`. -/
theorem lastBlockIndex_def (a : ℕ) (μ : YoungDiagram) :
    lastBlockIndex a μ = (μ.cells.image (cellBlockIndex a)).sup id := rfl

/-- `lastBlockIndex a ⊥ = 0`. -/
@[simp, grind =]
theorem lastBlockIndex_bot (a : ℕ) : lastBlockIndex a ⊥ = 0 := by simp [lastBlockIndex_def]

/-- Characterization of `diagramBlockCount a μ` on odd and even blocks via `rowLen` and `colLen`.
-/
theorem diagramBlockCount_two_mul_add_one (a : ℕ) (μ : YoungDiagram) (r : ℕ) :
    diagramBlockCount a μ (2 * r + 1) = min (μ.rowLen r) (a + r + 1) := by
  rw [diagramBlockCount_def]
  have hset : μ.cells.filter (fun c ↦ cellBlockIndex a c = 2 * r + 1) =
      (Finset.range (min (μ.rowLen r) (a + r + 1))).image (fun j ↦ (r, j)) := by
    rw [Finset.ext_iff]; intro c; rw [Finset.mem_filter, Finset.mem_image]; rcases c with ⟨x, y⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      cellBlockIndex_apply, Finset.mem_range, Prod.mk.injEq, lt_min_iff]
    constructor
    · rintro ⟨hxy, hidx⟩; split_ifs at hidx with hle
      · have hx : x = r := by omega
        subst hx; exact ⟨y, ⟨hxy, by omega⟩, rfl, rfl⟩
      · omega
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl, rfl⟩; refine ⟨hj1, ?_⟩; split_ifs <;> omega
  rw [hset, Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h, Finset.card_range]

/-- Characterization of `diagramBlockCount a μ` on positive even blocks `2 * k`. -/
theorem diagramBlockCount_two_mul (a : ℕ) (μ : YoungDiagram) {k : ℕ} (hk : 1 ≤ k) :
    diagramBlockCount a μ (2 * k) = min (μ.colLen (a + k)) k := by
  rw [diagramBlockCount_def]
  have hset : μ.cells.filter (fun c ↦ cellBlockIndex a c = 2 * k) =
      (Finset.range (min (μ.colLen (a + k)) k)).image (fun i ↦ (i, a + k)) := by
    rw [Finset.ext_iff]; intro c; rw [Finset.mem_filter, Finset.mem_image]; rcases c with ⟨x, y⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
      cellBlockIndex_apply, Finset.mem_range, Prod.mk.injEq, lt_min_iff]
    constructor
    · rintro ⟨hxy, hidx⟩; split_ifs at hidx with hle
      · omega
      · have hy : y = a + k := by omega
        subst hy; exact ⟨x, ⟨hxy, by omega⟩, rfl, rfl⟩
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl, rfl⟩; refine ⟨hi1, ?_⟩; split_ifs <;> omega
  rw [hset, Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h, Finset.card_range]

/-- A cell `c` belongs to `μ` iff
`cellBlockOffset a c < diagramBlockCount a μ (cellBlockIndex a c)`. -/
theorem mem_iff_cellBlockOffset_lt_diagramBlockCount (a : ℕ) (μ : YoungDiagram) (c : ℕ × ℕ) :
    c ∈ μ ↔ cellBlockOffset a c < diagramBlockCount a μ (cellBlockIndex a c) := by
  rcases c with ⟨r, col⟩; simp only [cellBlockIndex_apply, cellBlockOffset_apply]
  split_ifs with hle
  · rw [diagramBlockCount_two_mul_add_one, YoungDiagram.mem_iff_lt_rowLen, lt_min_iff]; omega
  · have hk : 1 ≤ col - a := by omega
    have hcol : a + (col - a) = col := by omega
    rw [diagramBlockCount_two_mul a μ hk, hcol, YoungDiagram.mem_iff_lt_colLen, lt_min_iff]; omega

/-- Any block index with positive `diagramBlockCount` is at most `lastBlockIndex a μ`. -/
theorem le_lastBlockIndex_of_pos (a : ℕ) (μ : YoungDiagram) {i : ℕ}
    (hpos : 0 < diagramBlockCount a μ i) : i ≤ lastBlockIndex a μ := by
  rw [diagramBlockCount_def, Finset.card_pos] at hpos; rcases hpos with ⟨c, hc⟩
  rw [Finset.mem_filter] at hc; rw [lastBlockIndex_def, ← hc.2]
  exact Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hc.1)

/-- Beyond `lastBlockIndex a μ`, `diagramBlockCount a μ i = 0`. -/
theorem diagramBlockCount_eq_zero_of_gt_lastBlockIndex (a : ℕ) (μ : YoungDiagram) {i : ℕ}
    (hi : lastBlockIndex a μ < i) : diagramBlockCount a μ i = 0 := by
  by_contra hne; have := le_lastBlockIndex_of_pos a μ (Nat.pos_of_ne_zero hne); omega

/-- If `μ ≠ ⊥`, then `1 ≤ lastBlockIndex a μ` and `0 < diagramBlockCount a μ (lastBlockIndex a μ)`.
-/
theorem diagramBlockCount_lastBlockIndex_pos {a : ℕ} {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    1 ≤ lastBlockIndex a μ ∧ 0 < diagramBlockCount a μ (lastBlockIndex a μ) := by
  set S := μ.cells.image (cellBlockIndex a)
  have hne : S.Nonempty := by
    rw [Finset.image_nonempty, Finset.nonempty_iff_ne_empty]
    intro hemp; exact hμ (YoungDiagram.ext hemp)
  have hmax_eq : lastBlockIndex a μ = S.max' hne := by
    rw [lastBlockIndex_def]; apply le_antisymm
    · exact Finset.sup_le fun x hx => Finset.le_max' S x hx
    · exact Finset.le_sup (f := id) (Finset.max'_mem S hne)
  have hmem : lastBlockIndex a μ ∈ S := hmax_eq ▸ Finset.max'_mem S hne
  rw [Finset.mem_image] at hmem; rcases hmem with ⟨c, hc, hidx⟩
  refine ⟨hidx ▸ one_le_cellBlockIndex a c, ?_⟩
  rw [diagramBlockCount_def, Finset.card_pos]; exact ⟨c, Finset.mem_filter.mpr ⟨hc, hidx⟩⟩

private theorem isLowerSet_doublyCovered {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d) :
    IsLowerSet {c : ℕ × ℕ | cellBlockOffset a c < doublyCoveredCount d (cellBlockIndex a c)} := by
  have hrow_step : ∀ r col : ℕ,
      cellBlockOffset a (r + 1, col) < doublyCoveredCount d (cellBlockIndex a (r + 1, col)) →
      cellBlockOffset a (r, col) < doublyCoveredCount d (cellBlockIndex a (r, col)) := by
    intro r col hmem; simp only [cellBlockOffset_apply, cellBlockIndex_apply] at hmem ⊢
    by_cases h1 : col ≤ a + r
    · have h2 : col ≤ a + (r + 1) := by omega
      split_ifs at hmem ⊢
      by_cases hrb : 2 * r + 1 ≤ b
      · rw [hd.doublyCoveredCount_eq_blockArea (by omega) hrb, blockArea_two_mul_add_one]; omega
      · have hstep := hd.doublyCoveredCount_add_two_le (by omega : b ≤ 2 * r + 1)
        have hidx : 2 * r + 1 + 2 = 2 * (r + 1) + 1 := by omega
        rw [hidx] at hstep; omega
    · by_cases h2 : col ≤ a + (r + 1)
      · have hcol : col = a + r + 1 := by omega
        subst hcol; split_ifs at hmem ⊢
        have hsub : a + r + 1 - a = r + 1 := by omega
        rw [hsub]
        by_cases hrb : 2 * (r + 1) ≤ b
        · rw [hd.doublyCoveredCount_eq_blockArea (by omega) hrb, blockArea_two_mul]; omega
        · have hlt := hd.doublyCoveredCount_lt_blockArea_of_gt (by omega : b + 1 ≤ 2 * (r + 1) + 1)
          rw [blockArea_two_mul_add_one] at hlt; omega
      · split_ifs at hmem ⊢; omega
  have hcol_step : ∀ r col : ℕ,
      cellBlockOffset a (r, col + 1) < doublyCoveredCount d (cellBlockIndex a (r, col + 1)) →
      cellBlockOffset a (r, col) < doublyCoveredCount d (cellBlockIndex a (r, col)) := by
    intro r col hmem; simp only [cellBlockOffset_apply, cellBlockIndex_apply] at hmem ⊢
    by_cases h2 : col + 1 ≤ a + r
    · have h1 : col ≤ a + r := by omega
      split_ifs at hmem ⊢; omega
    · by_cases h1 : col ≤ a + r
      · have hcol : col = a + r := by omega
        subst hcol; split_ifs at hmem ⊢
        have hsub : a + r + 1 - a = r + 1 := by omega
        rw [hsub] at hmem
        by_cases hrb : 2 * r + 1 ≤ b
        · rw [hd.doublyCoveredCount_eq_blockArea (by omega) hrb, blockArea_two_mul_add_one]; omega
        · have hlt := hd.doublyCoveredCount_lt_blockArea_of_gt (by omega : b + 1 ≤ 2 * (r + 1))
          rw [blockArea_two_mul] at hlt; omega
      · split_ifs at hmem ⊢
        by_cases hkb : 2 * (col - a) ≤ b
        · rw [hd.doublyCoveredCount_eq_blockArea (by omega) hkb, blockArea_two_mul]
          have hle := hd.doublyCoveredCount_le_blockArea (2 * (col + 1 - a))
          rw [blockArea_two_mul] at hle; omega
        · have hstep := hd.doublyCoveredCount_add_two_le (by omega : b ≤ 2 * (col - a))
          have hidx : 2 * (col - a) + 2 = 2 * (col + 1 - a) := by omega
          rw [hidx] at hstep; omega
  rintro ⟨r2, c2⟩ ⟨r1, c1⟩ ⟨hr : r1 ≤ r2, hc : c1 ≤ c2⟩ hmem
  simp only [Set.mem_ofPred_eq] at hmem ⊢
  have hmem_c : cellBlockOffset a (r2, c1) < doublyCoveredCount d (cellBlockIndex a (r2, c1)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc; clear hc
    induction k with
    | zero => simpa using hmem
    | succ k ih => exact ih (hcol_step r2 (c1 + k) hmem)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr; clear hr hmem
  induction m with
  | zero => simpa using hmem_c
  | succ m ih => exact ih (hrow_step (r1 + m) c1 hmem_c)

/-- Underlying Young diagram constructed from `(a, b)`-sequence `Δ`. -/
def phiDiagram (a b : ℕ) (Δ : ABSequence a b) : YoungDiagram where
  cells := ((Finset.range Δ.1.length ×ˢ Finset.range (a + Δ.1.length)).filter fun c ↦
    cellBlockOffset a c < doublyCoveredCount Δ.1 (cellBlockIndex a c))
  isLowerSet := by
    have hbound : ∀ c : ℕ × ℕ,
        cellBlockOffset a c < doublyCoveredCount Δ.1 (cellBlockIndex a c) →
        c.1 < Δ.1.length ∧ c.2 < a + Δ.1.length := by
      rintro ⟨r, col⟩ hlt
      have hpos : 0 < doublyCoveredCount Δ.1 (cellBlockIndex a (r, col)) :=
        Nat.zero_le _ |>.trans_lt hlt
      have hidx_lt : cellBlockIndex a (r, col) < Δ.1.length := by
        by_contra! hge; rw [Δ.2.doublyCoveredCount_eq_zero_of_le hge] at hpos; omega
      have hoff_lt := cellBlockOffset_lt_blockArea a (r, col)
      simp only [cellBlockIndex_apply, cellBlockOffset_apply] at hidx_lt hoff_lt
      split_ifs at hidx_lt hoff_lt with hle
      · rw [blockArea_two_mul_add_one] at hoff_lt; omega
      · rw [blockArea_two_mul] at hoff_lt; omega
    rintro c2 c1 hle hc2
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc2 ⊢
    have hc1 := isLowerSet_doublyCovered Δ.2 hle hc2.2; exact ⟨hbound c1 hc1, hc1⟩

/-- Membership in `phiDiagram a b Δ` is characterized by `doublyCoveredCount`. -/
@[simp, grind =]
theorem mem_phiDiagram_iff (a b : ℕ) (Δ : ABSequence a b) (c : ℕ × ℕ) :
    c ∈ phiDiagram a b Δ ↔
      cellBlockOffset a c < doublyCoveredCount Δ.1 (cellBlockIndex a c) := by
  simp only [phiDiagram, YoungDiagram.mem_mk, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hlt
  have hpos : 0 < doublyCoveredCount Δ.1 (cellBlockIndex a c) := Nat.zero_le _ |>.trans_lt hlt
  have hidx_lt : cellBlockIndex a c < Δ.1.length := by
    by_contra! hge; rw [Δ.2.doublyCoveredCount_eq_zero_of_le hge] at hpos; omega
  have hoff_lt := cellBlockOffset_lt_blockArea a c; rcases c with ⟨r, col⟩
  simp only [cellBlockIndex_apply, cellBlockOffset_apply] at hidx_lt hoff_lt
  split_ifs at hidx_lt hoff_lt with hle
  · rw [blockArea_two_mul_add_one] at hoff_lt; omega
  · rw [blockArea_two_mul] at hoff_lt; omega

/-- In `phiDiagram a b Δ`, the number of cells in block $B_i$ equals `doublyCoveredCount Δ.1 i`. -/
@[simp]
theorem diagramBlockCount_phiDiagram (a b : ℕ) (Δ : ABSequence a b) (i : ℕ) :
    diagramBlockCount a (phiDiagram a b Δ) i = doublyCoveredCount Δ.1 i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [diagramBlockCount_def]
    have hbij : ((phiDiagram a b Δ).cells.filter fun c ↦ cellBlockIndex a c = i) =
        (Finset.range (doublyCoveredCount Δ.1 i)).image (fun off ↦ cellBlockInv a (i, off)) := by
      ext c; simp only [Finset.mem_filter, YoungDiagram.mem_cells, mem_phiDiagram_iff,
        Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hlt, rfl⟩; exact ⟨cellBlockOffset a c, hlt, (cellBlockEquiv a).left_inv c⟩
      · rintro ⟨off, hoff, rfl⟩
        have hlt_area := lt_of_lt_of_le hoff (Δ.2.doublyCoveredCount_le_blockArea i)
        have hrinv := (cellBlockEquiv a).right_inv ⟨(i, off), hi, hlt_area⟩
        have hidx : cellBlockIndex a (cellBlockInv a (i, off)) = i :=
          congrArg (fun p => p.1.1) hrinv
        have hoff_eq : cellBlockOffset a (cellBlockInv a (i, off)) = off :=
          congrArg (fun p => p.1.2) hrinv
        rw [hidx, hoff_eq]; exact ⟨hoff, rfl⟩
    rw [hbij, Finset.card_image_of_injective, Finset.card_range]
    intro x y hxy; simp only [cellBlockInv_apply] at hxy
    split_ifs at hxy
    · exact congrArg Prod.snd hxy
    · exact congrArg Prod.fst hxy

/-- `phiDiagram a b Δ` belongs to $\mathcal{P}_{a, b}$. -/
theorem isInPab_phiDiagram (a b : ℕ) (Δ : ABSequence a b) : IsInPab a b (phiDiagram a b Δ) := by
  set μ := phiDiagram a b Δ; have hb1 : 1 ≤ b := Δ.2.1
  rcases Nat.even_or_odd b with ⟨m, hbm⟩ | ⟨k, hbk⟩
  · have hm1 : 1 ≤ m := by omega
    have hm2 : b = 2 * m := by omega
    rw [hm2, isInPab_two_mul_iff a hm1 μ]; constructor
    · rw [← Nat.lt_iff_add_one_le, ← YoungDiagram.mem_iff_lt_rowLen, mem_phiDiagram_iff]
      simp only [cellBlockOffset_apply, cellBlockIndex_apply]
      have hle : ¬ a + m ≤ a + (m - 1) := by omega
      split_ifs; have hsub : 2 * (a + m - a) = 2 * m := by omega
      rw [hsub, Δ.2.doublyCoveredCount_eq_blockArea (by omega) (by omega), blockArea_two_mul]; omega
    · by_contra! hgt
      have hmem : (m, a + m) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hgt
      rw [mem_phiDiagram_iff] at hmem
      simp only [cellBlockOffset_apply, cellBlockIndex_apply] at hmem
      have hle : a + m ≤ a + m := le_rfl; split_ifs at hmem
      have hlt_area : doublyCoveredCount Δ.1 (2 * m + 1) < blockArea a (2 * m + 1) := by
        rw [← hm2]; exact Δ.2.doublyCoveredCount_succ_b_lt
      rw [blockArea_two_mul_add_one] at hlt_area; omega
  · have hk2 : b = 2 * (k + 1) - 1 := by omega
    rw [hk2, isInPab_two_mul_sub_one_iff a (by omega : 1 ≤ k + 1) μ]
    have hksub : k + 1 - 1 = k := by omega
    rw [hksub]; apply le_antisymm
    · by_contra! hgt
      have hmem : (k, a + k + 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hgt
      rw [mem_phiDiagram_iff] at hmem
      simp only [cellBlockOffset_apply, cellBlockIndex_apply] at hmem
      have hle : ¬ a + k + 1 ≤ a + k := by omega
      split_ifs at hmem
      have hsub : 2 * (a + k + 1 - a) = b + 1 := by omega
      rw [hsub] at hmem
      have hlt_area := Δ.2.doublyCoveredCount_succ_b_lt
      have hb1_eq : b + 1 = 2 * (k + 1) := by omega
      rw [hb1_eq] at hmem
      rw [hb1_eq, blockArea_two_mul] at hlt_area
      omega
    · refine YoungDiagram.le_rowLen_of_forall_mem fun j hj => ?_
      rw [mem_phiDiagram_iff]; simp only [cellBlockOffset_apply, cellBlockIndex_apply]
      have hle : j ≤ a + k := by omega
      split_ifs
      rw [Δ.2.doublyCoveredCount_eq_blockArea (by omega) (by omega), blockArea_two_mul_add_one]
      exact hj

/-- Fu–Tang's forward map $\phi_a : \mathcal{S}_{a, b} \to \mathcal{P}_{a, b}$. -/
def phiMap (a b : ℕ) (Δ : ABSequence a b) : PabPartition a b :=
  ⟨phiDiagram a b Δ, isInPab_phiDiagram a b Δ⟩

/-- Definitional unfolding of `(phiMap a b Δ).1`. -/
@[simp, grind =]
theorem coe_phiMap (a b : ℕ) (Δ : ABSequence a b) : (phiMap a b Δ).1 = phiDiagram a b Δ := rfl

private theorem diagramBlockCount_add_two_le_of_isInPab {a b : ℕ} {μ : YoungDiagram}
    (hμ : IsInPab a b μ) {i : ℕ} (hi : b - 1 ≤ i) :
    diagramBlockCount a μ (i + 2) ≤ diagramBlockCount a μ i := by
  have hm1 : 1 ≤ (b + 1) / 2 := by have := hμ.1; omega
  have hdurf := (durfeeRectHeight_natCast_eq_iff a μ hm1).mp hμ.2.1
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨r, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    have h2k2 : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [h2k, h2k2]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hb1 : b = 1 := by by_contra hne; have := hμ.1; omega
      subst hb1; have hrow0 : μ.rowLen 0 = a + 1 := (isInPab_one_iff a μ).mp hμ
      have hcol0 : μ.colLen (a + 1) = 0 := by
        by_contra hne; have hpos : 0 < μ.colLen (a + 1) := Nat.pos_of_ne_zero hne
        have hmem := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hpos)
        omega
      rw [show 2 * (0 + 1) = 2 * 1 by omega, diagramBlockCount_two_mul a μ le_rfl, hcol0]; simp
    · rw [diagramBlockCount_two_mul a μ hk, diagramBlockCount_two_mul a μ (by omega : 1 ≤ k + 1)]
      have hcol : μ.colLen (a + (k + 1)) ≤ μ.colLen (a + k) := μ.colLen_anti _ _ (by omega)
      have hp := hμ.2.2
      by_cases hdiv : 2 ∣ b
      · split_ifs at hp
        have hdiv_eq : (b + 1) / 2 = b / 2 := by omega
        rw [hdiv_eq] at hdurf
        have hk_ge : b / 2 ≤ k := by omega
        have hlt_k : μ.colLen (a + k) ≤ k := by
          by_contra! hgt
          have hmem := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hgt)
          have hanti := μ.rowLen_anti (b / 2) k hk_ge
          omega
        omega
      · split_ifs at hp
        by_cases hk_eq : k = (b + 1) / 2 - 1
        · subst hk_eq
          have hcol_le : μ.colLen (a + ((b + 1) / 2 - 1 + 1)) ≤ (b + 1) / 2 - 1 := by
            rw [show a + ((b + 1) / 2 - 1 + 1) = a + (b + 1) / 2 by omega]
            by_contra! hgt
            have hmem := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hgt)
            omega
          have hcol_ge : (b + 1) / 2 - 1 ≤ μ.colLen (a + ((b + 1) / 2 - 1)) := by
            by_contra! hlt
            have hmem : (μ.colLen (a + ((b + 1) / 2 - 1)), a + ((b + 1) / 2 - 1)) ∈ μ := by
              rw [YoungDiagram.mem_iff_lt_rowLen]
              have hanti := μ.rowLen_anti (μ.colLen (a + ((b + 1) / 2 - 1)))
                ((b + 1) / 2 - 1) (by omega)
              omega
            have := YoungDiagram.mem_iff_lt_colLen.mp hmem
            omega
          omega
        · have hk_ge : (b + 1) / 2 ≤ k := by omega
          have hlt_k : μ.colLen (a + k) ≤ k := by
            by_contra! hgt
            have hmem := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hgt)
            have hanti := μ.rowLen_anti ((b + 1) / 2) k hk_ge
            omega
          omega
  · have h2r2 : 2 * r + 1 + 2 = 2 * (r + 1) + 1 := by omega
    rw [h2r2, diagramBlockCount_two_mul_add_one, diagramBlockCount_two_mul_add_one]
    have hrow : μ.rowLen (r + 1) ≤ μ.rowLen r := μ.rowLen_anti r (r + 1) (by omega)
    have hp := hμ.2.2
    by_cases hdiv : 2 ∣ b
    · split_ifs at hp
      have hdiv_eq : (b + 1) / 2 = b / 2 := by omega
      rw [hdiv_eq] at hdurf
      by_cases heq : r = b / 2 - 1
      · subst heq
        have h1 : a + (b / 2 - 1) + 1 ≤ μ.rowLen (b / 2 - 1) := by omega
        have h2 : μ.rowLen (b / 2 - 1 + 1) ≤ a + (b / 2 - 1) + 1 := by
          rw [show b / 2 - 1 + 1 = b / 2 by omega]
          have := hdurf.2
          omega
        omega
      · have hr_ge : b / 2 ≤ r := by omega
        have hanti := μ.rowLen_anti (b / 2) r hr_ge
        omega
    · split_ifs at hp
      by_cases heq : r = (b + 1) / 2 - 1
      · subst heq; omega
      · have hr_ge : (b + 1) / 2 ≤ r := by omega
        have hanti := μ.rowLen_anti ((b + 1) / 2) r hr_ge
        omega

private theorem diagramBlockCount_eq_blockArea_of_isInPab {a b : ℕ} {μ : YoungDiagram}
    (hμ : IsInPab a b μ) {i : ℕ} (hi1 : 1 ≤ i) (hib : i ≤ b) :
    diagramBlockCount a μ i = blockArea a i := by
  have hm1 : 1 ≤ (b + 1) / 2 := by have := hμ.1; omega
  have hdurf := (durfeeRectHeight_natCast_eq_iff a μ hm1).mp hμ.2.1
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨r, rfl⟩
  · have hk : 1 ≤ k := by omega
    have h2k : k + k = 2 * k := by omega
    rw [h2k, diagramBlockCount_two_mul a μ hk, blockArea_two_mul]; refine min_eq_right ?_
    by_contra! hlt
    have hmem : ¬ (k - 1, a + k) ∈ μ := fun hm =>
      absurd (YoungDiagram.mem_iff_lt_colLen.mp hm) (by omega)
    have hmem2 : a + k < μ.rowLen (k - 1) := by
      have hp := hμ.2.2
      by_cases he : 2 ∣ b
      · split_ifs at hp; have hk_le : k ≤ b / 2 := by omega
        rcases eq_or_lt_of_le hk_le with rfl | hlt2
        · exact lt_of_le_of_lt (by omega) hp
        · have hanti := μ.rowLen_anti (k - 1) (b / 2 - 1) (by omega); omega
      · split_ifs at hp; have hk_le : k - 1 ≤ (b + 1) / 2 - 1 := by omega
        have hanti := μ.rowLen_anti (k - 1) ((b + 1) / 2 - 1) hk_le; omega
    exact hmem (YoungDiagram.mem_iff_lt_rowLen.mpr hmem2)
  · rw [diagramBlockCount_two_mul_add_one, blockArea_two_mul_add_one]; refine min_eq_right ?_
    have hr_le : r ≤ (b + 1) / 2 - 1 := by omega
    have hanti := μ.rowLen_anti r ((b + 1) / 2 - 1) hr_le; omega

private theorem lastBlockIndex_ge_b_of_isInPab {a b : ℕ} {μ : YoungDiagram} (hμ : IsInPab a b μ) :
    b ≤ lastBlockIndex a μ := by
  apply le_lastBlockIndex_of_pos
  rw [diagramBlockCount_eq_blockArea_of_isInPab hμ hμ.1 le_rfl]; exact blockArea_pos a hμ.1

/-- Explicit inverse sequence extracted from a Young diagram `μ ∈ \mathcal{P}_{a, b}`. -/
def phiInvList (a : ℕ) (μ : YoungDiagram) : List ℕ :=
  List.ofFn fun i : Fin (lastBlockIndex a μ + 1) ↦
    diagramBlockCount a μ i.1 + diagramBlockCount a μ (i.1 + 1)

private theorem phiInvList_getElem {a : ℕ} {μ : YoungDiagram} {i : ℕ}
    (hi : i < (phiInvList a μ).length) :
    (phiInvList a μ)[i] = diagramBlockCount a μ i + diagramBlockCount a μ (i + 1) := by
  have hi' : i < lastBlockIndex a μ + 1 := by simpa [phiInvList] using hi
  simp only [phiInvList, List.getElem_ofFn]

private theorem diagramBlockCount_add_succ_pos {a b : ℕ} {μ : YoungDiagram}
    (hμ : IsInPab a b μ) {j : ℕ} (hbj : b - 1 ≤ j) (hjI : j ≤ lastBlockIndex a μ) :
    1 ≤ diagramBlockCount a μ j + diagramBlockCount a μ (j + 1) := by
  set I := lastBlockIndex a μ; have hIb : b ≤ I := lastBlockIndex_ge_b_of_isInPab hμ
  have hμne : μ ≠ ⊥ := by
    intro hbot; have h0 : lastBlockIndex a μ = 0 := by rw [hbot, lastBlockIndex_bot]
    have := hμ.1; omega
  have hIpos : 1 ≤ diagramBlockCount a μ I := (diagramBlockCount_lastBlockIndex_pos hμne).2
  have hdown : ∀ m k, b - 1 ≤ k → k ≤ I → 2 ∣ (I - k) → I - k = m →
      diagramBlockCount a μ I ≤ diagramBlockCount a μ k := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro k hbk hkI hpar hm
      rcases eq_or_lt_of_le hkI with rfl | hlt
      · exact le_rfl
      · have hk2 : k + 2 ≤ I := by rcases hpar with ⟨t, ht⟩; omega
        have hstep := diagramBlockCount_add_two_le_of_isInPab hμ hbk
        have hih := ih (I - (k + 2)) (by omega) (k + 2) (by omega) hk2
          ⟨(I - k) / 2 - 1, by rcases hpar with ⟨t, ht⟩; omega⟩ rfl
        exact le_trans hih hstep
  by_cases hpar : 2 ∣ (I - j)
  · have := hdown (I - j) j hbj hjI hpar rfl; omega
  · have hj1 : j + 1 ≤ I := by omega
    have hpar1 : 2 ∣ (I - (j + 1)) := by omega
    have := hdown (I - (j + 1)) (j + 1) (by omega) hj1 hpar1 rfl; omega

/-- `phiInvList a μ` satisfies `IsABSequence a b`. -/
theorem isABSequence_phiInvList {a b : ℕ} {μ : YoungDiagram} (hμ : IsInPab a b μ) :
    IsABSequence a b (phiInvList a μ) := by
  set I := lastBlockIndex a μ; have hIb : b ≤ I := lastBlockIndex_ge_b_of_isInPab hμ
  have hlen : (phiInvList a μ).length = lastBlockIndex a μ + 1 := by simp [phiInvList]
  refine ⟨hμ.1, by omega, ?_, ?_, ?_⟩
  · intro i hi hib; rw [phiInvList_getElem hi]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [diagramBlockCount_zero, zero_add]
      rw [diagramBlockCount_eq_blockArea_of_isInPab hμ le_rfl hμ.1]
      simpa using blockArea_two_mul_add_one a 0
    · rw [diagramBlockCount_eq_blockArea_of_isInPab hμ hipos (by omega),
        diagramBlockCount_eq_blockArea_of_isInPab hμ (by omega) (by omega),
        blockArea_add_succ a hipos]
  · intro i j hi hj hbi hij
    have hi_lt : i < I + 1 := by omega
    have hj_lt : j < I + 1 := by omega
    rw [phiInvList_getElem hi, phiInvList_getElem hj]
    refine ⟨diagramBlockCount_add_succ_pos hμ (by omega) (by omega), ?_⟩
    suffices hstep : ∀ k, b - 1 ≤ k →
        diagramBlockCount a μ (k + 1) + diagramBlockCount a μ (k + 2) ≤
          diagramBlockCount a μ k + diagramBlockCount a μ (k + 1) by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij; clear hij hj hj_lt
      induction m with | zero => simp | succ m ih => exact le_trans (hstep (i + m) (by omega)) ih
    intro k hk; have := diagramBlockCount_add_two_le_of_isInPab hμ hk; omega
  · rw [phiInvList, seqAltSum_ofFn]
    have hcast : ∀ x : Fin (lastBlockIndex a μ + 1),
        (-1 : ℤ) ^ (x.1 + 1) *
          ((diagramBlockCount a μ x.1 + diagramBlockCount a μ (x.1 + 1) : ℕ) : ℤ) =
          (-1 : ℤ) ^ (x.1 + 1) * (diagramBlockCount a μ x.1 : ℤ) -
          (-1 : ℤ) ^ (x.1 + 2) * (diagramBlockCount a μ (x.1 + 1) : ℤ) := by
      intro x; rw [Nat.cast_add, pow_succ]; ring
    simp_rw [hcast]
    rw [Fin.sum_univ_eq_sum_range (fun x =>
      (-1 : ℤ) ^ (x + 1) * (diagramBlockCount a μ x : ℤ) -
      (-1 : ℤ) ^ (x + 2) * (diagramBlockCount a μ (x + 1) : ℤ)),
      Finset.sum_range_sub' (fun x => (-1 : ℤ) ^ (x + 1) * (diagramBlockCount a μ x : ℤ))]
    have hgt : diagramBlockCount a μ (lastBlockIndex a μ + 1) = 0 :=
      diagramBlockCount_eq_zero_of_gt_lastBlockIndex a μ (Nat.lt_succ_self _)
    simp [hgt]

/-- Fu–Tang's inverse map $\phi_a^{-1} : \mathcal{P}_{a, b} \to \mathcal{S}_{a, b}$. -/
def phiInv (a b : ℕ) (μ : PabPartition a b) : ABSequence a b :=
  ⟨phiInvList a μ.1, isABSequence_phiInvList μ.2⟩

/-- Definitional unfolding of `(phiInv a b μ).1`. -/
@[simp, grind =]
theorem coe_phiInv (a b : ℕ) (μ : PabPartition a b) : (phiInv a b μ).1 = phiInvList a μ.1 := rfl

/-- The last active block index of `phiDiagram a b Δ` is `Δ.1.length - 1`. -/
@[simp]
theorem lastBlockIndex_phiDiagram (a b : ℕ) (Δ : ABSequence a b) :
    lastBlockIndex a (phiDiagram a b Δ) = Δ.1.length - 1 := by
  apply le_antisymm
  · rw [lastBlockIndex_def]; refine Finset.sup_le fun i hi => ?_
    rw [Finset.mem_image] at hi; rcases hi with ⟨c, hc, rfl⟩
    rw [YoungDiagram.mem_cells, mem_phiDiagram_iff] at hc
    have hpos : 0 < doublyCoveredCount Δ.1 (cellBlockIndex a c) := Nat.zero_le _ |>.trans_lt hc
    by_contra! hgt
    have hge : Δ.1.length ≤ cellBlockIndex a c := by
      have := Δ.2.two_le_length; have hgt' : Δ.1.length - 1 < cellBlockIndex a c := hgt; omega
    rw [Δ.2.doublyCoveredCount_eq_zero_of_le hge] at hpos; omega
  · apply le_lastBlockIndex_of_pos; rw [diagramBlockCount_phiDiagram]
    exact Δ.2.doublyCoveredCount_length_sub_one.2

/-- Fu–Tang's bijection $\phi_a : \mathcal{S}_{a, b} \simeq \mathcal{P}_{a, b}$. -/
def phiEquiv (a b : ℕ) : ABSequence a b ≃ PabPartition a b where
  toFun := phiMap a b
  invFun := phiInv a b
  left_inv Δ := by
    apply Subtype.ext; apply List.ext_getElem
    · have h2 := Δ.2.two_le_length; simp [phiInvList]; omega
    · intro i hi1 hi2; have hget := phiInvList_getElem hi1
      simp only [coe_phiMap, diagramBlockCount_phiDiagram] at hget
      exact hget.trans (Δ.2.doublyCoveredCount_add_succ hi2)
  right_inv μ := by
    apply Subtype.ext; apply YoungDiagram.ext; ext c
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, coe_phiMap, mem_phiDiagram_iff, coe_phiInv]
    have hcount : ∀ i, doublyCoveredCount (phiInvList a μ.1) i = diagramBlockCount a μ.1 i := by
      intro i; induction i with
      | zero => simp
      | succ j ih =>
        by_cases hj : j < (phiInvList a μ.1).length
        · rw [doublyCoveredCount_succ_of_lt _ hj, ih, phiInvList_getElem hj]; omega
        · rw [doublyCoveredCount_succ]; split_ifs
          have hgt : lastBlockIndex a μ.1 < j + 1 := by simp [phiInvList] at hj; omega
          exact (diagramBlockCount_eq_zero_of_gt_lastBlockIndex a μ.1 hgt).symm
    rw [hcount, ← mem_iff_cellBlockOffset_lt_diagramBlockCount]

/-- Unfolding `phiEquiv` forward application to `phiMap`. -/
@[simp, grind =]
theorem phiEquiv_apply (a b : ℕ) (Δ : ABSequence a b) : phiEquiv a b Δ = phiMap a b Δ := rfl

/-- Unfolding `phiEquiv` inverse application to `phiInv`. -/
@[simp, grind =]
theorem phiEquiv_symm_apply (a b : ℕ) (μ : PabPartition a b) :
    (phiEquiv a b).symm μ = phiInv a b μ := rfl

/-- Block counts under `phiEquiv` match `doublyCoveredCount`. -/
theorem diagramBlockCount_phiEquiv (a b : ℕ) (Δ : ABSequence a b) (i : ℕ) :
    diagramBlockCount a (phiEquiv a b Δ).1 i = doublyCoveredCount Δ.1 i :=
  diagramBlockCount_phiDiagram a b Δ i

/-- Last active block index under `phiEquiv` is `Δ.1.length - 1`. -/
theorem lastBlockIndex_phiEquiv (a b : ℕ) (Δ : ABSequence a b) :
    lastBlockIndex a (phiEquiv a b Δ).1 = Δ.1.length - 1 := lastBlockIndex_phiDiagram a b Δ

/-- Weight-halving property $|\Delta| = 2 |\phi_a(\Delta)|$ for `phiEquiv`. -/
theorem sum_eq_two_mul_card_phiEquiv (a b : ℕ) (Δ : ABSequence a b) :
    Δ.1.sum = 2 * (phiEquiv a b Δ).1.card := by
  have hsum := Δ.2.sum_eq_two_mul_sum_doublyCoveredCount
  have hcard : (phiEquiv a b Δ).1.card =
      ∑ i ∈ Finset.Icc 1 (Δ.1.length - 1), doublyCoveredCount Δ.1 i := by
    have hmaps : ∀ c ∈ (phiEquiv a b Δ).1.cells,
        cellBlockIndex a c ∈ Finset.Icc 1 (Δ.1.length - 1) := by
      intro c hc; rw [Finset.mem_Icc]; refine ⟨one_le_cellBlockIndex a c, ?_⟩
      rw [← lastBlockIndex_phiEquiv a b Δ]
      exact le_lastBlockIndex_of_pos a (phiEquiv a b Δ).1
        (by rw [diagramBlockCount_def, Finset.card_pos]; exact ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩)
    rw [YoungDiagram.card, Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← diagramBlockCount_def, diagramBlockCount_phiEquiv]
  rw [hsum, hcard]

/-! ### Block-index, largest-part, and row-count formulas for Section 3 -/

/-- Number $E$ of positive even-indexed blocks $B_i$ ($1 \le i \le I$) occupied by `μ`. -/
def evenBlockCount (a : ℕ) (μ : YoungDiagram) : ℕ :=
  ((Finset.Icc 1 (lastBlockIndex a μ)).filter fun i ↦ Even i ∧ 0 < diagramBlockCount a μ i).card

/-- Definitional unfolding of `evenBlockCount`. -/
theorem evenBlockCount_def (a : ℕ) (μ : YoungDiagram) :
    evenBlockCount a μ =
      ((Finset.Icc 1 (lastBlockIndex a μ)).filter
        fun i ↦ Even i ∧ 0 < diagramBlockCount a μ i).card := rfl

/-- Largest-part formula: if `a + 1 ≤ μ.rowLen 0`, then `μ.rowLen 0 = a + 1 + evenBlockCount a μ`.
-/
theorem rowLen_zero_eq_add_evenBlockCount {a : ℕ} {μ : YoungDiagram} (h0 : a + 1 ≤ μ.rowLen 0) :
    μ.rowLen 0 = a + 1 + evenBlockCount a μ := by
  have hcard : evenBlockCount a μ = μ.rowLen 0 - (a + 1) := by
    rw [evenBlockCount_def]
    have hbij :
        ((Finset.Icc 1 (lastBlockIndex a μ)).filter
          fun i ↦ Even i ∧ 0 < diagramBlockCount a μ i) =
          (Finset.range (μ.rowLen 0 - (a + 1))).image (fun j ↦ 2 * (j + 1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hi1, hiI⟩, ⟨k, rfl⟩, hpos⟩
        have hk : 1 ≤ k := by omega
        have h2k : k + k = 2 * k := by omega
        rw [h2k, diagramBlockCount_two_mul a μ hk] at hpos
        have hcol : 1 ≤ μ.colLen (a + k) := by omega
        have hmem : (0, a + k) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hcol
        have hrow := YoungDiagram.mem_iff_lt_rowLen.mp hmem; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        have hmem : (0, a + (j + 1)) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        have hpos : 0 < diagramBlockCount a μ (2 * (j + 1)) := by
          rw [diagramBlockCount_two_mul a μ (by omega : 1 ≤ j + 1)]
          exact lt_min (YoungDiagram.mem_iff_lt_colLen.mp hmem) (by omega)
        exact ⟨⟨by omega, le_lastBlockIndex_of_pos a μ hpos⟩, ⟨j + 1, by omega⟩, hpos⟩
    rw [hbij, Finset.card_image_of_injective _ fun x y h => by omega, Finset.card_range]
  omega

/-- Largest-part formula for `phiEquiv a b Δ`. -/
theorem rowLen_zero_phiEquiv (a b : ℕ) (Δ : ABSequence a b) :
    (phiEquiv a b Δ).1.rowLen 0 = a + 1 + evenBlockCount a (phiEquiv a b Δ).1 := by
  have hmem : (phiEquiv a b Δ).1 ∈ {μ : YoungDiagram | ∃ b', IsInPab a b' μ} :=
    ⟨b, (phiEquiv a b Δ).2⟩
  rw [setOf_exists_isInPab] at hmem; exact rowLen_zero_eq_add_evenBlockCount hmem

/-- Upper bound `evenBlockCount a μ ≤ lastBlockIndex a μ / 2` for every `μ`. -/
theorem evenBlockCount_le_div_two (a : ℕ) (μ : YoungDiagram) :
    evenBlockCount a μ ≤ lastBlockIndex a μ / 2 := by
  rw [evenBlockCount_def]
  have hsub :
      ((Finset.Icc 1 (lastBlockIndex a μ)).filter
        fun i ↦ Even i ∧ 0 < diagramBlockCount a μ i) ⊆
        (Finset.range (lastBlockIndex a μ / 2)).image (fun j ↦ 2 * (j + 1)) := by
    intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      at hi ⊢
    rcases hi with ⟨⟨hi1, hiI⟩, ⟨k, rfl⟩, -⟩; exact ⟨k - 1, by omega, by omega⟩
  calc ((Finset.Icc 1 (lastBlockIndex a μ)).filter
        fun i ↦ Even i ∧ 0 < diagramBlockCount a μ i).card
      ≤ ((Finset.range (lastBlockIndex a μ / 2)).image (fun j ↦ 2 * (j + 1))).card :=
        Finset.card_le_card hsub
    _ = lastBlockIndex a μ / 2 := by
        rw [Finset.card_image_of_injective _ fun x y h => by omega, Finset.card_range]

/-- When `lastBlockIndex a μ` is even and `a + 1 ≤ μ.rowLen 0`,
`lastBlockIndex a μ = 2 * evenBlockCount a μ`. -/
theorem lastBlockIndex_eq_two_mul_evenBlockCount_of_even {a : ℕ} {μ : YoungDiagram}
    (h0 : a + 1 ≤ μ.rowLen 0) (heven : Even (lastBlockIndex a μ)) :
    lastBlockIndex a μ = 2 * evenBlockCount a μ := by
  have hμne : μ ≠ ⊥ := by intro hbot; subst hbot; simp at h0
  have hlast := diagramBlockCount_lastBlockIndex_pos (a := a) hμne
  set I := lastBlockIndex a μ; rcases heven with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by omega
  have h2k : I = 2 * k := by omega
  have hmem : (0, a + k) ∈ μ := by
    rw [YoungDiagram.mem_iff_lt_rowLen]
    have hcnt := hlast.2; rw [h2k, diagramBlockCount_two_mul a μ hk1] at hcnt
    have hcol : 0 < μ.colLen (a + k) := by omega
    exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hcol)
  have hrow_ge : a + k + 1 ≤ μ.rowLen 0 := by
    rw [← Nat.lt_iff_add_one_le, ← YoungDiagram.mem_iff_lt_rowLen]; exact hmem
  have hrow_le : μ.rowLen 0 ≤ a + k + 1 := by
    by_contra! hgt
    have hmem2 : (0, a + (k + 1)) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hgt
    have hpos2 : 0 < diagramBlockCount a μ (2 * (k + 1)) := by
      rw [diagramBlockCount_two_mul a μ (by omega)]
      exact lt_min (YoungDiagram.mem_iff_lt_colLen.mp hmem2) (by omega)
    have hle := le_lastBlockIndex_of_pos a μ hpos2; omega
  have hrow_eq : μ.rowLen 0 = a + 1 + k := by omega
  have hE := rowLen_zero_eq_add_evenBlockCount h0; omega

/-- Row-count bound `μ.colLen 0 ≤ (lastBlockIndex a μ + 1) / 2` for every Young diagram `μ`. -/
theorem colLen_zero_le_lastBlockIndex_add_one_div_two (a : ℕ) (μ : YoungDiagram) :
    μ.colLen 0 ≤ (lastBlockIndex a μ + 1) / 2 := by
  rcases Nat.eq_zero_or_pos (μ.colLen 0) with h0 | hpos
  · omega
  · have hmem : (μ.colLen 0 - 1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hcnt : 0 < diagramBlockCount a μ (2 * (μ.colLen 0 - 1) + 1) := by
      rw [diagramBlockCount_two_mul_add_one]
      exact lt_min (YoungDiagram.mem_iff_lt_rowLen.mp hmem) (by omega)
    have hle := le_lastBlockIndex_of_pos a μ hcnt; omega

/-- Specialization of `colLen_zero_le_lastBlockIndex_add_one_div_two` to `(phiEquiv a b Δ).1`. -/
theorem colLen_zero_phiEquiv_le (a b : ℕ) (Δ : ABSequence a b) :
    (phiEquiv a b Δ).1.colLen 0 ≤ (lastBlockIndex a (phiEquiv a b Δ).1 + 1) / 2 :=
  colLen_zero_le_lastBlockIndex_add_one_div_two a (phiEquiv a b Δ).1

/-- When `lastBlockIndex a μ` is odd, `lastBlockIndex a μ = 2 * μ.colLen 0 - 1`. -/
theorem lastBlockIndex_eq_two_mul_colLen_sub_one_of_odd {a : ℕ} {μ : YoungDiagram}
    (hodd : Odd (lastBlockIndex a μ)) :
    lastBlockIndex a μ = 2 * μ.colLen 0 - 1 := by
  have hμne : μ ≠ ⊥ := by
    intro hbot; subst hbot; rw [lastBlockIndex_bot] at hodd; exact Nat.not_odd_zero hodd
  have hlast := diagramBlockCount_lastBlockIndex_pos (a := a) hμne
  rcases hodd with ⟨r, hr⟩; have hcnt := hlast.2; rw [hr, diagramBlockCount_two_mul_add_one] at hcnt
  have hr_lt : r < μ.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  have hcol_le := colLen_zero_le_lastBlockIndex_add_one_div_two a μ; omega

/-- For `μ : PabPartition a 1` (`μ.1.rowLen 0 = a + 1`), `evenBlockCount a μ.1 = 0`. -/
theorem evenBlockCount_pab_one (a : ℕ) (μ : PabPartition a 1) : evenBlockCount a μ.1 = 0 := by
  have hrow : μ.1.rowLen 0 = a + 1 := (isInPab_one_iff a μ.1).mp μ.2
  have hE := rowLen_zero_eq_add_evenBlockCount (by omega : a + 1 ≤ μ.1.rowLen 0); omega

/-- For `μ : PabPartition a 1`, `lastBlockIndex a μ.1 = 2 * μ.1.colLen 0 - 1`. -/
theorem lastBlockIndex_pab_one (a : ℕ) (μ : PabPartition a 1) :
    lastBlockIndex a μ.1 = 2 * μ.1.colLen 0 - 1 := by
  have hE := evenBlockCount_pab_one a μ
  have hrow : μ.1.rowLen 0 = a + 1 := (isInPab_one_iff a μ.1).mp μ.2
  have hμne : μ.1 ≠ ⊥ := by intro hbot; rw [hbot, YoungDiagram.rowLen_bot] at hrow; omega
  have hpos := (diagramBlockCount_lastBlockIndex_pos (a := a) hμne).1
  rcases Nat.even_or_odd (lastBlockIndex a μ.1) with hev | hodd
  · have := lastBlockIndex_eq_two_mul_evenBlockCount_of_even (by omega) hev; omega
  · exact lastBlockIndex_eq_two_mul_colLen_sub_one_of_odd hodd

/-- For `μ : PabPartition a 1`, `((phiEquiv a 1).symm μ).1.length = 2 * μ.1.colLen 0`. -/
theorem length_phiEquiv_symm_pab_one (a : ℕ) (μ : PabPartition a 1) :
    ((phiEquiv a 1).symm μ).1.length = 2 * μ.1.colLen 0 := by
  have hrow : μ.1.rowLen 0 = a + 1 := (isInPab_one_iff a μ.1).mp μ.2
  have hcol : 1 ≤ μ.1.colLen 0 := by
    have hmem : (0, 0) ∈ μ.1 := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    exact YoungDiagram.mem_iff_lt_colLen.mp hmem
  have hlen : ((phiEquiv a 1).symm μ).1.length = lastBlockIndex a μ.1 + 1 := by simp [phiInvList]
  rw [hlen, lastBlockIndex_pab_one a μ]; omega

/-- Example: `[4, 5, 2, 1]` is a `(3, 2)`-sequence. -/
theorem example_fig3_isABSequence : IsABSequence 3 2 [4, 5, 2, 1] := by decide

/-- Example: green cell counts are `b_1 = 4, b_2 = 1, b_3 = 1, b_4 = 0`. -/
theorem example_fig3_doublyCoveredCount :
    doublyCoveredCount [4, 5, 2, 1] 1 = 4 ∧ doublyCoveredCount [4, 5, 2, 1] 2 = 1 ∧
      doublyCoveredCount [4, 5, 2, 1] 3 = 1 ∧
      doublyCoveredCount [4, 5, 2, 1] 4 = 0 := by decide

/-- Example: `(phiEquiv 3 2 ⟨[4, 5, 2, 1], _⟩).1.rowLens = [5, 1]`. -/
theorem example_fig3_rowLens :
    (phiEquiv 3 2 ⟨[4, 5, 2, 1], example_fig3_isABSequence⟩).1.rowLens = [5, 1] := by
  let Δ : ABSequence 3 2 := ⟨[4, 5, 2, 1], example_fig3_isABSequence⟩
  have hdiag : (phiEquiv 3 2 Δ).1 = YoungDiagram.ofRowLens [5, 1] (by decide) := by
    apply YoungDiagram.ext; ext ⟨r, col⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, phiEquiv_apply, coe_phiMap,
      mem_phiDiagram_iff, YoungDiagram.mem_ofRowLens]
    have h1 : doublyCoveredCount [4, 5, 2, 1] 1 = 4 := by decide
    have h2 : doublyCoveredCount [4, 5, 2, 1] 2 = 1 := by decide
    have h3 : doublyCoveredCount [4, 5, 2, 1] 3 = 1 := by decide
    change cellBlockOffset 3 (r, col) <
      doublyCoveredCount [4, 5, 2, 1] (cellBlockIndex 3 (r, col)) ↔ _
    constructor
    · intro h
      have hidx_lt : cellBlockIndex 3 (r, col) < 4 := by
        by_contra! hge
        have h4 : doublyCoveredCount [4, 5, 2, 1] 4 = 0 := by decide
        have hzero : doublyCoveredCount [4, 5, 2, 1] (cellBlockIndex 3 (r, col)) = 0 := by
          rcases eq_or_lt_of_le hge with heq | hgt
          · rw [← heq, h4]
          · exact doublyCoveredCount_eq_zero_of_gt [4, 5, 2, 1] (by simpa using hgt)
        omega
      simp only [cellBlockIndex_apply, cellBlockOffset_apply] at h hidx_lt
      split_ifs at h hidx_lt
      · rcases Nat.lt_or_ge r 2 with hr | hr
        · match r with
          | 0 =>
            have hc1 : 2 * 0 + 1 = 1 := by omega
            rw [hc1, h1] at h; exact ⟨by simp, by simpa using Nat.lt_succ_of_lt h⟩
          | 1 =>
            have hc3 : 2 * 1 + 1 = 3 := by omega
            rw [hc3, h3] at h; exact ⟨by simp, by simpa using h⟩
        · omega
      · have hcol : col = 4 := by omega
        subst hcol
        have hsub : 2 * (4 - 3) = 2 := by omega
        rw [hsub, h2] at h
        have hr0 : r = 0 := by omega
        subst hr0; exact ⟨by simp, by simp⟩
    · rintro ⟨hr, hc⟩; simp only [List.length_cons, List.length_nil] at hr
      match r with
      | 0 => simp only [List.getElem_cons_zero] at hc; match col with | 0 | 1 | 2 | 3 | 4 => decide
      | 1 =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hc
        match col with | 0 => decide
  rw [hdiag, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]

/-- Example: `(phiEquiv 3 2 ⟨[4, 5, 2, 1], _⟩).1.card = 6`. -/
theorem example_fig3_card :
    (phiEquiv 3 2 ⟨[4, 5, 2, 1], example_fig3_isABSequence⟩).1.card = 6 := by
  have h := sum_eq_two_mul_card_phiEquiv 3 2 ⟨[4, 5, 2, 1], example_fig3_isABSequence⟩
  norm_num at h; omega

end Papers.arxiv_2309_07785
