module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Michael J. Carley, "A Fast Multipole Method for axisymmetric
domains", arXiv:2301.01179 (2023), https://arxiv.org/abs/2301.01179v1. Original
paper copyright (c) 2023 Michael J. Carley, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.FastMultipole.Quadtree
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic

/-!
# Two-Dimensional Uniform Quadtree Decomposition and Interaction Lists

Formalization of the two-dimensional uniform quadtree domain decomposition, Morton Z-order
indexing, parent/ancestor/child hierarchy, neighbor (`D`) and far-field (`S2L`) interaction
lists, well-separation bounds, and the multilevel FMM tree partition theorem from
Michael J. Carley, *A Fast Multipole Method for axisymmetric domains* (`arXiv:2301.01179`),
built on the canonical quadtree carrier `Quadtree.Box` and operations (`Quadtree.Box.parent`,
`Quadtree.Box.childrenFinset`, `Quadtree.IsNeighbor`, `Quadtree.nearField`,
`Quadtree.interactionList`, `Quadtree.mortonEquiv`, `Quadtree.globalMortonIdx`) from
`PaperLib.NumericalAnalysis.FastMultipole.Quadtree`.

## Main declarations

- **Canonical box recalls**:
  `Papers.arxiv_2301_01179.card_quadtreeBox`,
  `Papers.arxiv_2301_01179.card_directList_le_nine`,
  `Papers.arxiv_2301_01179.card_directList_eq_nine`,
  `Papers.arxiv_2301_01179.s2lList_zero_eq_empty`,
  `Papers.arxiv_2301_01179.card_s2lList_le_twentySeven`,
  `Papers.arxiv_2301_01179.card_s2lList_eq_twentySeven`.
- **Ancestor hierarchy and neighbor preservation**:
  `Papers.arxiv_2301_01179.ancestorBox`,
  `Papers.arxiv_2301_01179.ancestorBox_self`,
  `Papers.arxiv_2301_01179.ancestorBox_succ_left`,
  `Papers.arxiv_2301_01179.ancestorBox_succ_right`,
  `Papers.arxiv_2301_01179.ancestorBox_trans`,
  `Papers.arxiv_2301_01179.isNeighbor_ancestorBox`.
- **Canonical positive `S2L` offset pairs**:
  `Papers.arxiv_2301_01179.canonicalS2LPositiveOffsets`,
  `Papers.arxiv_2301_01179.card_canonicalS2LPositiveOffsets`,
  `Papers.arxiv_2301_01179.absOffset_mem_canonicalS2LPositiveOffsets`.
- **Geometric domain $[0, L] \times [0, L]$, well-separation, and multilevel tree partition**:
  `Papers.arxiv_2301_01179.boxWidth`, `Papers.arxiv_2301_01179.boxCenter`,
  `Papers.arxiv_2301_01179.inBox`,
  `Papers.arxiv_2301_01179.assignBox`, `Papers.arxiv_2301_01179.inBox_assignBox`,
  `Papers.arxiv_2301_01179.parent_assignBox`,
  `Papers.arxiv_2301_01179.inBox_parent_of_inBox`,
  `Papers.arxiv_2301_01179.inBox_ancestorBox_of_inBox`,
  `Papers.arxiv_2301_01179.s2lList_sep`, `Papers.arxiv_2301_01179.s2lList_sep_boxCenter`,
  `Papers.arxiv_2301_01179.fmm_tree_partition`,
  `Papers.arxiv_2301_01179.concrete_depth3_witness`.

## Source correspondence

Corresponds to `carley2023.tex`:
- Section 2.1 (, lines 324–367): square domain $[0, L] \times [0, L]$
  ($z_{\max} = r_{\max}$), recursive subdivision into $2^\ell \times 2^\ell$ boxes (`Quadtree.Box`,
  `card_quadtreeBox`), grid vs. Morton indexing (`Quadtree.mortonEquiv`,
  `Quadtree.globalMortonIdx`), four children (`Quadtree.Box.childrenFinset`), parent
  (`Quadtree.Box.parent`), and neighbors sharing at least a vertex (`Quadtree.IsNeighbor`,
  `Quadtree.nearField`, `card_directList_eq_nine`).
- Section 2.2 (, lines 656–674): direct `D` list vs. `S2L`
  interaction list of up to $27$ well-separated boxes (`Quadtree.interactionList`,
  `card_s2lList_le_twentySeven`, `card_s2lList_eq_twentySeven`, `s2lList_sep`), reduction to $12$
  nonnegative radial/axial shift orientations (`canonicalS2LPositiveOffsets`,
  `card_canonicalS2LPositiveOffsets`, `absOffset_mem_canonicalS2LPositiveOffsets`), and
  ancestor-level interaction decomposition (`fmm_tree_partition`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01179

open PaperLib

/-! ### Canonical quadtree recalls -/

section CanonicalRecalls

/-- There are `4 ^ ℓ` quadtree boxes at subdivision level `ℓ`. -/
theorem card_quadtreeBox (ℓ : ℕ) : Fintype.card (Quadtree.Box ℓ) = 4 ^ ℓ :=
  Quadtree.card_box ℓ

/-- Every direct (`D`) interaction list (`Quadtree.nearField`) at any level `ℓ` has at most 9
boxes. -/
theorem card_directList_le_nine {ℓ : ℕ} (b : Quadtree.Box ℓ) :
    (Quadtree.nearField b).card ≤ 9 :=
  Quadtree.card_nearField_le_nine b

/-- Every strictly interior box (`0 < b.row.val < 2 ^ ℓ - 1` and `0 < b.col.val < 2 ^ ℓ - 1`)
has exactly 9 boxes in its direct (`D`) interaction list. -/
theorem card_directList_eq_nine {ℓ : ℕ} {b : Quadtree.Box ℓ}
    (hr₀ : 0 < b.row.val) (hr₁ : b.row.val + 1 < 2 ^ ℓ)
    (hc₀ : 0 < b.col.val) (hc₁ : b.col.val + 1 < 2 ^ ℓ) :
    (Quadtree.nearField b).card = 9 :=
  Quadtree.card_nearField_interior hr₀ hr₁ hc₀ hc₁

/-- At level `1` (`2 × 2` grid), all boxes are neighbors and the `S2L` interaction list is empty. -/
@[simp]
theorem s2lList_zero_eq_empty (b : Quadtree.Box 1) : Quadtree.interactionList b = ∅ := by
  ext a
  simp only [Quadtree.mem_interactionList, Finset.notMem_empty, iff_false, not_and, not_not]
  intro _
  exact Quadtree.isNeighbor_box_one b a

/-- Every `S2L` interaction list (`Quadtree.interactionList`) has at most 27 boxes. -/
theorem card_s2lList_le_twentySeven {ℓ : ℕ} (b : Quadtree.Box (ℓ + 1)) :
    (Quadtree.interactionList b).card ≤ 27 :=
  Quadtree.card_interactionList_le_twenty_seven b

/-- For any interior box `b` at level `ℓ + 1` satisfying `2 ≤ b.row.val`,
`b.row.val + 2 < 2 ^ (ℓ + 1)`, `2 ≤ b.col.val`, and `b.col.val + 2 < 2 ^ (ℓ + 1)`,
the `S2L` interaction list has cardinality exactly 27. -/
theorem card_s2lList_eq_twentySeven {ℓ : ℕ} {b : Quadtree.Box (ℓ + 1)}
    (hr₀ : 2 ≤ b.row.val) (hr₁ : b.row.val + 2 < 2 ^ (ℓ + 1))
    (hc₀ : 2 ≤ b.col.val) (hc₁ : b.col.val + 2 < 2 ^ (ℓ + 1)) :
    (Quadtree.interactionList b).card = 27 := by
  have hpow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ']
  refine Quadtree.card_interactionList_of_parent_interior ?_ ?_ ?_ ?_ <;>
    simp only [Quadtree.row_parent, Quadtree.col_parent] <;> omega

end CanonicalRecalls

/-! ### Ancestor hierarchy and neighbor preservation -/

section Hierarchy

/-- The unique ancestor of box `b : Quadtree.Box k` at level `ℓ ≤ k`. -/
def ancestorBox (ℓ k : ℕ) (h : ℓ ≤ k) (b : Quadtree.Box k) : Quadtree.Box ℓ where
  row := ⟨b.row.val / 2 ^ (k - ℓ), Nat.div_lt_of_lt_mul (by
    calc b.row.val < 2 ^ k := b.row.isLt
      _ = 2 ^ (k - ℓ) * 2 ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel h])⟩
  col := ⟨b.col.val / 2 ^ (k - ℓ), Nat.div_lt_of_lt_mul (by
    calc b.col.val < 2 ^ k := b.col.isLt
      _ = 2 ^ (k - ℓ) * 2 ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel h])⟩

lemma ancestorBox_def (ℓ k : ℕ) (h : ℓ ≤ k) (b : Quadtree.Box k) :
    (ancestorBox ℓ k h b).row.val = b.row.val / 2 ^ (k - ℓ) ∧
      (ancestorBox ℓ k h b).col.val = b.col.val / 2 ^ (k - ℓ) := ⟨rfl, rfl⟩

@[simp, grind =]
lemma ancestorBox_row (ℓ k : ℕ) (h : ℓ ≤ k) (b : Quadtree.Box k) :
    (ancestorBox ℓ k h b).row.val = b.row.val / 2 ^ (k - ℓ) := rfl

@[simp, grind =]
lemma ancestorBox_col (ℓ k : ℕ) (h : ℓ ≤ k) (b : Quadtree.Box k) :
    (ancestorBox ℓ k h b).col.val = b.col.val / 2 ^ (k - ℓ) := rfl

@[simp]
theorem ancestorBox_self (ℓ : ℕ) (b : Quadtree.Box ℓ) :
    ancestorBox ℓ ℓ le_rfl b = b := by
  ext <;> simp

/-- Taking the parent of the `(ℓ + 1)`-ancestor yields the `ℓ`-ancestor. -/
theorem ancestorBox_succ_left {ℓ k : ℕ} (h : ℓ + 1 ≤ k) (b : Quadtree.Box k) :
    (ancestorBox (ℓ + 1) k h b).parent = ancestorBox ℓ k (Nat.le_of_succ_le h) b := by
  have hexp : k - (ℓ + 1) + 1 = k - ℓ := by omega
  ext <;> simp [Quadtree.row_parent, Quadtree.col_parent, Nat.div_div_eq_div_mul, ← pow_succ, hexp]

/-- The `ℓ`-ancestor of a box at level `ℓ + 1` is its parent. -/
@[simp]
theorem ancestorBox_succ_right {ℓ : ℕ} (b : Quadtree.Box (ℓ + 1)) :
    ancestorBox ℓ (ℓ + 1) (Nat.le_succ ℓ) b = b.parent := by
  ext <;> simp [Quadtree.row_parent, Quadtree.col_parent]

/-- Ancestor restriction is transitive across intermediate levels. -/
theorem ancestorBox_trans {ℓ m k : ℕ} (h₁ : ℓ ≤ m) (h₂ : m ≤ k) (b : Quadtree.Box k) :
    ancestorBox ℓ m h₁ (ancestorBox m k h₂ b) = ancestorBox ℓ k (h₁.trans h₂) b := by
  ext <;> simp [Nat.div_div_eq_div_mul, ← pow_add, show k - m + (m - ℓ) = k - ℓ by omega]

/-- If two boxes at level `k` are neighbors, their ancestors at any coarser level `ℓ ≤ k` are
neighbors. -/
theorem isNeighbor_ancestorBox {ℓ k : ℕ} (hℓk : ℓ ≤ k) {a b : Quadtree.Box k}
    (h : Quadtree.IsNeighbor a b) :
    Quadtree.IsNeighbor (ancestorBox ℓ k hℓk a) (ancestorBox ℓ k hℓk b) := by
  induction k, hℓk using Nat.le_induction with
  | base => simpa using h
  | succ m hm ih =>
    have h1 := (ancestorBox_trans hm (Nat.le_succ m) a).symm
    have h2 := (ancestorBox_trans hm (Nat.le_succ m) b).symm
    rw [ancestorBox_succ_right] at h1 h2
    rw [h1, h2]
    exact ih h.parent

end Hierarchy

/-! ### Canonical nonnegative `S2L` offset pairs -/

section CanonicalOffsets

/-- The 12 canonical nonnegative grid-offset pairs `(dr, dc) ∈ [0, 3] × [0, 3]` lying outside
the neighbor region `dr ≤ 1 ∧ dc ≤ 1`, corresponding to the 12 radial/axial `S2L` expansions
needed when exploiting axial translation invariance and radial symmetry. -/
def canonicalS2LPositiveOffsets : Finset (ℕ × ℕ) :=
  (Finset.Icc 0 3 ×ˢ Finset.Icc 0 3).filter fun p ↦ ¬ (p.1 ≤ 1 ∧ p.2 ≤ 1)

lemma canonicalS2LPositiveOffsets_def :
    canonicalS2LPositiveOffsets =
      (Finset.Icc 0 3 ×ˢ Finset.Icc 0 3).filter fun p ↦ ¬ (p.1 ≤ 1 ∧ p.2 ≤ 1) := rfl

@[simp, grind =]
theorem mem_canonicalS2LPositiveOffsets {p : ℕ × ℕ} :
    p ∈ canonicalS2LPositiveOffsets ↔ p.1 ≤ 3 ∧ p.2 ≤ 3 ∧ ¬ (p.1 ≤ 1 ∧ p.2 ≤ 1) := by
  simp only [canonicalS2LPositiveOffsets_def, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Nat.zero_le, true_and, and_assoc]

/-- There are exactly 12 canonical nonnegative `S2L` offset pairs. -/
theorem card_canonicalS2LPositiveOffsets : canonicalS2LPositiveOffsets.card = 12 := by decide

/-- Every box `a ∈ Quadtree.interactionList b` has absolute coordinate offsets
`(|a.row - b.row|, |a.col - b.col|)` in `canonicalS2LPositiveOffsets`. -/
theorem absOffset_mem_canonicalS2LPositiveOffsets {ℓ : ℕ} {a b : Quadtree.Box (ℓ + 1)}
    (ha : a ∈ Quadtree.interactionList b) :
    (Int.natAbs ((a.row : ℤ) - b.row), Int.natAbs ((a.col : ℤ) - b.col)) ∈
      canonicalS2LPositiveOffsets := by
  rw [Quadtree.mem_interactionList, Quadtree.isNeighbor_iff, Quadtree.isNeighbor_iff] at ha
  rw [mem_canonicalS2LPositiveOffsets]
  simp only [Quadtree.row_parent, Quadtree.col_parent, abs_le] at ha
  omega

end CanonicalOffsets

/-! ### Geometric domain `[0, L] × [0, L]`, well-separation, and multilevel tree partition -/

section Geometry

/-- Side length `L / 2 ^ ℓ` of a level-`ℓ` box in the square domain `[0, L] × [0, L]`. -/
noncomputable def boxWidth (L : ℝ) (ℓ : ℕ) : ℝ := L / (2 : ℝ) ^ ℓ

lemma boxWidth_def (L : ℝ) (ℓ : ℕ) : boxWidth L ℓ = L / (2 : ℝ) ^ ℓ := rfl

theorem boxWidth_pos {L : ℝ} (hL : 0 < L) (ℓ : ℕ) : 0 < boxWidth L ℓ := by
  rw [boxWidth_def]; positivity

theorem boxWidth_nonneg {L : ℝ} (hL : 0 ≤ L) (ℓ : ℕ) : 0 ≤ boxWidth L ℓ := by
  rw [boxWidth_def]; positivity

theorem boxWidth_succ (L : ℝ) (ℓ : ℕ) : boxWidth L (ℓ + 1) = boxWidth L ℓ / 2 := by
  rw [boxWidth_def, boxWidth_def, pow_succ, div_div]

/-- Center `((b.row + 1/2) * h, (b.col + 1/2) * h)` of box `b` at level `ℓ` in
`[0, L] × [0, L]`. -/
noncomputable def boxCenter (L : ℝ) (ℓ : ℕ) (b : Quadtree.Box ℓ) : ℝ × ℝ :=
  (((b.row.val : ℝ) + 1 / 2) * boxWidth L ℓ, ((b.col.val : ℝ) + 1 / 2) * boxWidth L ℓ)

lemma boxCenter_def (L : ℝ) (ℓ : ℕ) (b : Quadtree.Box ℓ) :
    boxCenter L ℓ b =
      (((b.row.val : ℝ) + 1 / 2) * boxWidth L ℓ,
        ((b.col.val : ℝ) + 1 / 2) * boxWidth L ℓ) := rfl

@[simp]
lemma boxCenter_fst (L : ℝ) (ℓ : ℕ) (b : Quadtree.Box ℓ) :
    (boxCenter L ℓ b).1 = ((b.row.val : ℝ) + 1 / 2) * boxWidth L ℓ := rfl

@[simp]
lemma boxCenter_snd (L : ℝ) (ℓ : ℕ) (b : Quadtree.Box ℓ) :
    (boxCenter L ℓ b).2 = ((b.col.val : ℝ) + 1 / 2) * boxWidth L ℓ := rfl

/-- Containment predicate `inBox L ℓ b p` stating that `p = (p₁, p₂)` lies in the closed
level-`ℓ` box `[r h, (r + 1) h] × [c h, (c + 1) h]` with `h = boxWidth L ℓ`. -/
def inBox (L : ℝ) (ℓ : ℕ) (b : Quadtree.Box ℓ) (p : ℝ × ℝ) : Prop :=
  (b.row.val : ℝ) * boxWidth L ℓ ≤ p.1 ∧ p.1 ≤ ((b.row.val : ℝ) + 1) * boxWidth L ℓ ∧
    (b.col.val : ℝ) * boxWidth L ℓ ≤ p.2 ∧ p.2 ≤ ((b.col.val : ℝ) + 1) * boxWidth L ℓ

lemma inBox_def (L : ℝ) (ℓ : ℕ) (b : Quadtree.Box ℓ) (p : ℝ × ℝ) :
    inBox L ℓ b p ↔
      (b.row.val : ℝ) * boxWidth L ℓ ≤ p.1 ∧ p.1 ≤ ((b.row.val : ℝ) + 1) * boxWidth L ℓ ∧
        (b.col.val : ℝ) * boxWidth L ℓ ≤ p.2 ∧
          p.2 ≤ ((b.col.val : ℝ) + 1) * boxWidth L ℓ := Iff.rfl

@[grind =]
theorem inBox_iff (L : ℝ) (ℓ : ℕ) (b : Quadtree.Box ℓ) (p : ℝ × ℝ) :
    inBox L ℓ b p ↔
      (b.row.val : ℝ) * boxWidth L ℓ ≤ p.1 ∧ p.1 ≤ ((b.row.val : ℝ) + 1) * boxWidth L ℓ ∧
        (b.col.val : ℝ) * boxWidth L ℓ ≤ p.2 ∧
          p.2 ≤ ((b.col.val : ℝ) + 1) * boxWidth L ℓ := Iff.rfl

/-- The center of any box `b` lies inside `b` whenever `0 ≤ L`. -/
theorem boxCenter_inBox {L : ℝ} (hL : 0 ≤ L) (ℓ : ℕ) (b : Quadtree.Box ℓ) :
    inBox L ℓ b (boxCenter L ℓ b) := by
  have hw := boxWidth_nonneg hL ℓ
  rw [inBox_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [boxCenter_fst, boxCenter_snd] <;> nlinarith

/-- Assigns a point `p ∈ [0, L] × [0, L]` to its level-`ℓ` box using clamped floored scaled
coordinates `min ⌊pₖ / boxWidth L ℓ⌋₊ (2 ^ ℓ - 1)`. -/
noncomputable def assignBox (L : ℝ) (ℓ : ℕ) (p : ℝ × ℝ) : Quadtree.Box ℓ where
  row := ⟨min ⌊p.1 / boxWidth L ℓ⌋₊ (2 ^ ℓ - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.two_pow_pos ℓ) Nat.one_pos)⟩
  col := ⟨min ⌊p.2 / boxWidth L ℓ⌋₊ (2 ^ ℓ - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.two_pow_pos ℓ) Nat.one_pos)⟩

@[simp]
lemma assignBox_row (L : ℝ) (ℓ : ℕ) (p : ℝ × ℝ) :
    (assignBox L ℓ p).row.val = min ⌊p.1 / boxWidth L ℓ⌋₊ (2 ^ ℓ - 1) := rfl

@[simp]
lemma assignBox_col (L : ℝ) (ℓ : ℕ) (p : ℝ × ℝ) :
    (assignBox L ℓ p).col.val = min ⌊p.2 / boxWidth L ℓ⌋₊ (2 ^ ℓ - 1) := rfl

private lemma inBox_coord_assign {L x : ℝ} (hL : 0 < L) (ℓ : ℕ) (hx : x ∈ Set.Icc 0 L) :
    ((min ⌊x / boxWidth L ℓ⌋₊ (2 ^ ℓ - 1) : ℕ) : ℝ) * boxWidth L ℓ ≤ x ∧
      x ≤ (((min ⌊x / boxWidth L ℓ⌋₊ (2 ^ ℓ - 1) : ℕ) : ℝ) + 1) * boxWidth L ℓ := by
  have hw : 0 < boxWidth L ℓ := boxWidth_pos hL ℓ
  have hpow_pos : (0 : ℕ) < 2 ^ ℓ := Nat.two_pow_pos ℓ
  have hratio_nonneg : 0 ≤ x / boxWidth L ℓ := div_nonneg hx.1 hw.le
  have hratio_le : x / boxWidth L ℓ ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
    rw [boxWidth_def, div_div_eq_mul_div, div_le_iff₀ hL]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hx.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ)
  set idx : ℕ := min ⌊x / boxWidth L ℓ⌋₊ (2 ^ ℓ - 1)
  rcases lt_or_eq_of_le hratio_le with hlt | heq
  · have hfl_lt : ⌊x / boxWidth L ℓ⌋₊ < 2 ^ ℓ := (Nat.floor_lt hratio_nonneg).mpr hlt
    have hidx : idx = ⌊x / boxWidth L ℓ⌋₊ := min_eq_left (Nat.le_sub_one_of_lt hfl_lt)
    rw [hidx]
    exact ⟨(le_div_iff₀ hw).mp (Nat.floor_le hratio_nonneg),
      (div_le_iff₀ hw).mp (Nat.lt_floor_add_one _).le⟩
  · have hfl_eq : ⌊x / boxWidth L ℓ⌋₊ = 2 ^ ℓ := by rw [heq]; exact Nat.floor_natCast _
    have hidx : idx = 2 ^ ℓ - 1 := by
      simp only [idx, hfl_eq]; exact min_eq_right (Nat.sub_le _ _)
    rw [hidx, Nat.cast_sub (Nat.succ_le_of_lt hpow_pos), Nat.cast_one]
    exact ⟨(le_div_iff₀ hw).mp (by linarith), (div_le_iff₀ hw).mp (by linarith)⟩

/-- Every point `p ∈ [0, L] × [0, L]` belongs to its assigned box `assignBox L ℓ p`. -/
theorem inBox_assignBox {L : ℝ} (hL : 0 < L) (ℓ : ℕ) (p : ℝ × ℝ)
    (hp : p.1 ∈ Set.Icc 0 L ∧ p.2 ∈ Set.Icc 0 L) :
    inBox L ℓ (assignBox L ℓ p) p := by
  rw [inBox_iff]; simp only [assignBox_row, assignBox_col]
  have hx := inBox_coord_assign hL ℓ hp.1
  have hy := inBox_coord_assign hL ℓ hp.2
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

private lemma parent_coord_assign {L x : ℝ} (hL : 0 < L) (ℓ : ℕ) (hx : x ∈ Set.Icc 0 L) :
    min ⌊x / boxWidth L (ℓ + 1)⌋₊ (2 ^ (ℓ + 1) - 1) / 2 =
      min ⌊x / boxWidth L ℓ⌋₊ (2 ^ ℓ - 1) := by
  have hw : 0 < boxWidth L ℓ := boxWidth_pos hL ℓ
  have hratio_nonneg : 0 ≤ x / boxWidth L ℓ := div_nonneg hx.1 hw.le
  have hratio_le : x / boxWidth L ℓ ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
    rw [boxWidth_def, div_div_eq_mul_div, div_le_iff₀ hL]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hx.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ)
  have hsucc_ratio : x / boxWidth L (ℓ + 1) = ((2 : ℕ) : ℝ) * (x / boxWidth L ℓ) := by
    rw [boxWidth_succ]; push_cast; ring
  rw [hsucc_ratio]
  rcases lt_or_eq_of_le hratio_le with hlt | heq
  · have hfl_lt : ⌊x / boxWidth L ℓ⌋₊ < 2 ^ ℓ := (Nat.floor_lt hratio_nonneg).mpr hlt
    have h2lt : ((2 : ℕ) : ℝ) * (x / boxWidth L ℓ) < ((2 ^ (ℓ + 1) : ℕ) : ℝ) := by
      have hcast : ((2 ^ (ℓ + 1) : ℕ) : ℝ) = ((2 : ℕ) : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]
      exact mul_lt_mul_of_pos_left hlt (by norm_num)
    have hfl2_lt : ⌊((2 : ℕ) : ℝ) * (x / boxWidth L ℓ)⌋₊ < 2 ^ (ℓ + 1) :=
      (Nat.floor_lt (mul_nonneg (by norm_num) hratio_nonneg)).mpr h2lt
    rw [min_eq_left (Nat.le_sub_one_of_lt hfl2_lt), min_eq_left (Nat.le_sub_one_of_lt hfl_lt)]
    exact Nat.cast_mul_floor_div_cancel (by decide) (x / boxWidth L ℓ)
  · have hfl_eq : ⌊x / boxWidth L ℓ⌋₊ = 2 ^ ℓ := by rw [heq]; exact Nat.floor_natCast _
    have hfl2_eq : ⌊((2 : ℕ) : ℝ) * (x / boxWidth L ℓ)⌋₊ = 2 ^ (ℓ + 1) := by
      rw [heq]
      have hcast : ((2 : ℕ) : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) = ((2 ^ (ℓ + 1) : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]
      exact Nat.floor_natCast _
    rw [hfl_eq, hfl2_eq, min_eq_right (Nat.sub_le _ _), min_eq_right (Nat.sub_le _ _)]
    have h2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by ring
    omega

/-- Box assignment commutes with passing to the parent box on `[0, L] × [0, L]`. -/
theorem parent_assignBox {L : ℝ} (hL : 0 < L) (ℓ : ℕ) (p : ℝ × ℝ)
    (hp : p.1 ∈ Set.Icc 0 L ∧ p.2 ∈ Set.Icc 0 L) :
    (assignBox L (ℓ + 1) p).parent = assignBox L ℓ p := by
  ext <;> simp only [Quadtree.row_parent, Quadtree.col_parent, assignBox_row, assignBox_col]
  · exact parent_coord_assign hL ℓ hp.1
  · exact parent_coord_assign hL ℓ hp.2

private lemma inBox_coord_parent {w x : ℝ} (hw : 0 ≤ w) (k : ℕ)
    (h0 : (k : ℝ) * w ≤ x) (h1 : x ≤ ((k : ℝ) + 1) * w) :
    ((k / 2 : ℕ) : ℝ) * (2 * w) ≤ x ∧ x ≤ (((k / 2 : ℕ) : ℝ) + 1) * (2 * w) := by
  have hlow : ((2 * (k / 2) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le k 2
  have hhigh : (k : ℝ) + 1 ≤ ((2 * (k / 2) + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k + 1 ≤ 2 * (k / 2) + 2)
  push_cast at hlow hhigh
  exact ⟨by nlinarith, by nlinarith⟩

/-- If `p` lies in a level-`(ℓ + 1)` box `b`, then `p` also lies in `b.parent` whenever
`0 ≤ L`. -/
theorem inBox_parent_of_inBox {L : ℝ} (hL : 0 ≤ L) {ℓ : ℕ} {b : Quadtree.Box (ℓ + 1)}
    {p : ℝ × ℝ} (hp : inBox L (ℓ + 1) b p) :
    inBox L ℓ b.parent p := by
  rw [inBox_iff] at hp ⊢
  have hw : 0 ≤ boxWidth L (ℓ + 1) := boxWidth_nonneg hL (ℓ + 1)
  have hs : boxWidth L ℓ = 2 * boxWidth L (ℓ + 1) := by rw [boxWidth_succ]; ring
  simp only [Quadtree.row_parent, Quadtree.col_parent, hs]
  have hi := inBox_coord_parent hw b.row.val hp.1 hp.2.1
  have hj := inBox_coord_parent hw b.col.val hp.2.2.1 hp.2.2.2
  exact ⟨hi.1, hi.2, hj.1, hj.2⟩

/-- If `p` lies in `b` at level `k`, then `p` lies in `ancestorBox ℓ k h b` at any `ℓ ≤ k`. -/
theorem inBox_ancestorBox_of_inBox {L : ℝ} (hL : 0 ≤ L) {ℓ k : ℕ} (h : ℓ ≤ k)
    {b : Quadtree.Box k} {p : ℝ × ℝ} (hp : inBox L k b p) :
    inBox L ℓ (ancestorBox ℓ k h b) p := by
  induction k, h using Nat.le_induction with
  | base => simpa using hp
  | succ m hm ih =>
    have hanc := (ancestorBox_trans hm (Nat.le_succ m) b).symm
    rw [ancestorBox_succ_right] at hanc
    rw [hanc]
    exact ih (inBox_parent_of_inBox hL hp)

private lemma coord_sep_of_far_index {w p q : ℝ} (hw : 0 ≤ w) {ia ib : ℕ}
    (hfar : 2 ≤ Int.natAbs ((ia : ℤ) - ib))
    (hp0 : (ia : ℝ) * w ≤ p) (hp1 : p ≤ ((ia : ℝ) + 1) * w)
    (hq0 : (ib : ℝ) * w ≤ q) (hq1 : q ≤ ((ib : ℝ) + 1) * w) :
    w ≤ |p - q| := by
  have hcases : ib + 2 ≤ ia ∨ ia + 2 ≤ ib := by omega
  rcases hcases with h | h
  · have hreal : ((ib : ℝ) + 2) ≤ (ia : ℝ) := by exact_mod_cast h
    have hsub : w ≤ p - q := by nlinarith
    exact hsub.trans (le_abs_self _)
  · have hreal : ((ia : ℝ) + 2) ≤ (ib : ℝ) := by exact_mod_cast h
    have hsub : w ≤ q - p := by nlinarith
    rw [abs_sub_comm]
    exact hsub.trans (le_abs_self _)

/-- Well-separation theorem: points in boxes `a ∈ Quadtree.interactionList b` are separated by at
least one box width `boxWidth L (ℓ + 1)` in the `ℓ∞` norm and hence also in Euclidean distance. -/
theorem s2lList_sep {L : ℝ} (hL : 0 < L) {ℓ : ℕ} {a b : Quadtree.Box (ℓ + 1)}
    (ha : a ∈ Quadtree.interactionList b) {p q : ℝ × ℝ}
    (hp : inBox L (ℓ + 1) a p) (hq : inBox L (ℓ + 1) b q) :
    boxWidth L (ℓ + 1) ≤ max |p.1 - q.1| |p.2 - q.2| ∧
      boxWidth L (ℓ + 1) ^ 2 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  rw [Quadtree.mem_interactionList, Quadtree.isNeighbor_iff, Quadtree.isNeighbor_iff] at ha
  simp only [abs_le] at ha
  rw [inBox_iff] at hp hq
  have hw : 0 ≤ boxWidth L (ℓ + 1) := (boxWidth_pos hL (ℓ + 1)).le
  have hfar : 2 ≤ Int.natAbs ((a.row : ℤ) - b.row) ∨
      2 ≤ Int.natAbs ((a.col : ℤ) - b.col) := by
    omega
  rcases hfar with hi | hj
  · have h1 := coord_sep_of_far_index hw hi hp.1 hp.2.1 hq.1 hq.2.1
    have hsq : boxWidth L (ℓ + 1) ^ 2 ≤ (p.1 - q.1) ^ 2 := by
      rw [← sq_abs (p.1 - q.1)]
      exact pow_le_pow_left₀ hw h1 2
    exact ⟨h1.trans (le_max_left _ _), by linarith [sq_nonneg (p.2 - q.2)]⟩
  · have h2 := coord_sep_of_far_index hw hj hp.2.2.1 hp.2.2.2 hq.2.2.1 hq.2.2.2
    have hsq : boxWidth L (ℓ + 1) ^ 2 ≤ (p.2 - q.2) ^ 2 := by
      rw [← sq_abs (p.2 - q.2)]
      exact pow_le_pow_left₀ hw h2 2
    exact ⟨h2.trans (le_max_right _ _), by linarith [sq_nonneg (p.1 - q.1)]⟩

/-- Well-separation theorem specialized to the centers of boxes
`a ∈ Quadtree.interactionList b`. -/
theorem s2lList_sep_boxCenter {L : ℝ} (hL : 0 < L) {ℓ : ℕ} {a b : Quadtree.Box (ℓ + 1)}
    (ha : a ∈ Quadtree.interactionList b) :
    boxWidth L (ℓ + 1) ≤
        max |(boxCenter L (ℓ + 1) a).1 - (boxCenter L (ℓ + 1) b).1|
          |(boxCenter L (ℓ + 1) a).2 - (boxCenter L (ℓ + 1) b).2| ∧
      boxWidth L (ℓ + 1) ^ 2 ≤
        ((boxCenter L (ℓ + 1) a).1 - (boxCenter L (ℓ + 1) b).1) ^ 2 +
          ((boxCenter L (ℓ + 1) a).2 - (boxCenter L (ℓ + 1) b).2) ^ 2 :=
  s2lList_sep hL ha (boxCenter_inBox hL.le (ℓ + 1) a) (boxCenter_inBox hL.le (ℓ + 1) b)

private lemma ancestorBox_congr_level {ℓ₁ ℓ₂ k : ℕ} (heq : ℓ₁ = ℓ₂)
    (h₁ : ℓ₁ ≤ k) (h₂ : ℓ₂ ≤ k) (b : Quadtree.Box k) :
    (ancestorBox ℓ₁ k h₁ b).row.val = (ancestorBox ℓ₂ k h₂ b).row.val ∧
      (ancestorBox ℓ₁ k h₁ b).col.val = (ancestorBox ℓ₂ k h₂ b).col.val := by
  subst heq
  exact ⟨rfl, rfl⟩

/-- Multilevel FMM Tree Partition Theorem: for depth `d ≥ 2` and any two leaf boxes
`a, b : Quadtree.Box d`, either `a ∈ Quadtree.nearField b` (in which case no ancestor pair lies in
an `S2L` interaction list), or `a ∉ Quadtree.nearField b` and there exists a unique level `ℓ` with
`1 ≤ ℓ` and `ℓ + 1 ≤ d` such that
`ancestorBox (ℓ + 1) d _ a ∈ Quadtree.interactionList (ancestorBox (ℓ + 1) d _ b)`. -/
theorem fmm_tree_partition {d : ℕ} (hd : 2 ≤ d) (a b : Quadtree.Box d) :
    (a ∈ Quadtree.nearField b ∧
      ¬ ∃ (ℓ : ℕ) (h : ℓ + 1 ≤ d),
        1 ≤ ℓ ∧
          ancestorBox (ℓ + 1) d h a ∈
            Quadtree.interactionList (ancestorBox (ℓ + 1) d h b)) ∨
    (a ∉ Quadtree.nearField b ∧
      ∃! ℓ : ℕ, ∃ h : ℓ + 1 ≤ d,
        1 ≤ ℓ ∧
          ancestorBox (ℓ + 1) d h a ∈
            Quadtree.interactionList (ancestorBox (ℓ + 1) d h b)) := by
  by_cases had : a ∈ Quadtree.nearField b
  · left
    refine ⟨had, ?_⟩
    rintro ⟨ℓ, h, _, hs2l⟩
    rw [Quadtree.mem_interactionList] at hs2l
    rw [Quadtree.mem_nearField] at had
    exact hs2l.2 (isNeighbor_ancestorBox h had)
  · right
    refine ⟨had, ?_⟩
    classical
    let S : Finset ℕ := (Finset.Icc 2 d).filter fun m ↦
      ∃ hm : m ≤ d, ¬ Quadtree.IsNeighbor (ancestorBox m d hm a) (ancestorBox m d hm b)
    have hd_mem : d ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc, ancestorBox_self]
      refine ⟨⟨hd, le_rfl⟩, le_rfl, ?_⟩
      rw [Quadtree.mem_nearField] at had
      exact fun hab ↦ had hab.symm
    generalize hm_def : S.min' ⟨d, hd_mem⟩ = m
    have hm_mem : m ∈ S := hm_def ▸ Finset.min'_mem S ⟨d, hd_mem⟩
    have hm_bounds : 2 ≤ m ∧ m ≤ d := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm_mem
      exact hm_mem.1
    obtain ⟨hm_le, hm_not⟩ :
        ∃ hm : m ≤ d, ¬ Quadtree.IsNeighbor (ancestorBox m d hm a) (ancestorBox m d hm b) := by
      simp only [S, Finset.mem_filter] at hm_mem
      exact hm_mem.2
    obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have h1d : 1 ≤ d := Nat.le_of_succ_le hd
    have h1_nbr : Quadtree.IsNeighbor (ancestorBox 1 d h1d a) (ancestorBox 1 d h1d b) :=
      Quadtree.isNeighbor_box_one _ _
    have hℓ_ge : 1 ≤ ℓ := by omega
    have hℓ_nbr : Quadtree.IsNeighbor (ancestorBox ℓ d (Nat.le_of_succ_le hm_le) a)
        (ancestorBox ℓ d (Nat.le_of_succ_le hm_le) b) := by
      by_cases hℓ1 : ℓ = 1
      · have ca := ancestorBox_congr_level hℓ1 (Nat.le_of_succ_le hm_le) h1d a
        have cb := ancestorBox_congr_level hℓ1 (Nat.le_of_succ_le hm_le) h1d b
        rw [Quadtree.isNeighbor_iff] at h1_nbr ⊢
        rw [ca.1, ca.2, cb.1, cb.2]
        exact h1_nbr
      · by_contra hnot
        have hmem_ℓ : ℓ ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, Nat.le_of_succ_le hm_le⟩, Nat.le_of_succ_le hm_le, hnot⟩
        have hmin_le : S.min' ⟨d, hd_mem⟩ ≤ ℓ := Finset.min'_le S ℓ hmem_ℓ
        rw [hm_def] at hmin_le
        omega
    refine ⟨ℓ, ⟨hm_le, hℓ_ge, ?_⟩, ?_⟩
    · rw [Quadtree.mem_interactionList, ancestorBox_succ_left hm_le a,
        ancestorBox_succ_left hm_le b]
      exact ⟨hℓ_nbr.symm, fun hba ↦ hm_not hba.symm⟩
    · rintro ℓ' ⟨hℓ'_le, hℓ'_ge, hs2l'⟩
      rw [Quadtree.mem_interactionList, ancestorBox_succ_left hℓ'_le a,
        ancestorBox_succ_left hℓ'_le b] at hs2l'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ℓ' + 1 ≤ ℓ := hlt
        have hanc := isNeighbor_ancestorBox hle hℓ_nbr
        rw [ancestorBox_trans hle (Nat.le_of_succ_le hm_le) a,
          ancestorBox_trans hle (Nat.le_of_succ_le hm_le) b] at hanc
        exact hs2l'.2 hanc.symm
      · have hle : ℓ + 1 ≤ ℓ' := hgt
        have hanc := isNeighbor_ancestorBox hle hs2l'.1
        rw [ancestorBox_trans hle (Nat.le_of_succ_le hℓ'_le) a,
          ancestorBox_trans hle (Nat.le_of_succ_le hℓ'_le) b] at hanc
        exact hm_not hanc.symm

/-- Concrete depth-`3` (`8 × 8` grid) non-vacuity witness verifying `card_s2lList_eq_twentySeven`,
`s2lList_sep_boxCenter`, and `fmm_tree_partition` on genuine non-adjacent leaf boxes. -/
theorem concrete_depth3_witness :
    let b : Quadtree.Box 3 := ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩
    let a : Quadtree.Box 3 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let c : Quadtree.Box 3 := ⟨⟨7, by decide⟩, ⟨7, by decide⟩⟩
    (Quadtree.interactionList b).card = 27 ∧
      a ∈ Quadtree.interactionList b ∧
      1 ≤ max |(boxCenter 8 3 a).1 - (boxCenter 8 3 b).1|
        |(boxCenter 8 3 a).2 - (boxCenter 8 3 b).2| ∧
      (a ∉ Quadtree.nearField c ∧
        ∃! ℓ : ℕ, ∃ h : ℓ + 1 ≤ 3,
          1 ≤ ℓ ∧
            ancestorBox (ℓ + 1) 3 h a ∈
              Quadtree.interactionList (ancestorBox (ℓ + 1) 3 h c)) := by
  dsimp only
  have hb : (Quadtree.interactionList (⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩ : Quadtree.Box 3)).card =
      27 :=
    card_s2lList_eq_twentySeven (by decide) (by decide) (by decide) (by decide)
  have hab : (⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ : Quadtree.Box 3) ∈
      Quadtree.interactionList ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩ := by
    rw [Quadtree.mem_interactionList, Quadtree.isNeighbor_iff, Quadtree.isNeighbor_iff]
    simp only [Quadtree.row_parent, Quadtree.col_parent]
    decide
  have hsep := s2lList_sep_boxCenter (L := 8) (by norm_num) hab
  have hbw : boxWidth 8 3 = 1 := by rw [boxWidth_def]; norm_num
  rw [hbw] at hsep
  have hpart := fmm_tree_partition (by decide : 2 ≤ 3)
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨7, by decide⟩, ⟨7, by decide⟩⟩
  rcases hpart with ⟨hdir, _⟩ | ⟨hnodir, huniq⟩
  · exfalso
    rw [Quadtree.mem_nearField, Quadtree.isNeighbor_iff] at hdir
    revert hdir; decide
  · exact ⟨hb, hab, hsep.1, hnodir, huniq⟩

end Geometry

end Papers.arxiv_2301_01179
