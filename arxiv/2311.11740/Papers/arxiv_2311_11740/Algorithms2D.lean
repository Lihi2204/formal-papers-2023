module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Laky, Victor M. Zavala, "A Fast
   and Scalable Computational Topology Framework for the Euler Characteristic",
   arXiv:2311.11740, https://arxiv.org/abs/2311.11740, DOI: https://doi.org/10.1039/D3DD00226H.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11740.Bitmap2D
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 2D Incremental Vertex-Contribution Algorithms (Algorithms 1 & 2, Low-Memory & Discrepancy Note)

This module formalizes the 2D incremental filtration algorithms from Section 2 of Laky and Zavala
(`arXiv:2311.11740`):

- Algorithm 1 (`alg:2D_contributions_serial`, `main.tex:255-289`): single-pass birth/death
  histogram computation (`q_{k,in}`, `q_{k,out}`) using `Tuple.sort` (`argsort`) and Euclidean
  distance between the first two active quadrant coordinates, proved exact for every filtration
  level $c \le M$ even in the presence of arbitrary pixel-intensity ties.
- Formalization note witness (`alg2D_elsif_fill_discrepancy`): compiling counterexample showing
  that the literal `ELSIF` guards in lines 266–275 of Algorithm 1 (and lines 309–318 of Algorithm
  2) skip `data[1]` and `data[3]` at interior vertices, whereas independent `IF` guards
  (`fillData2D`) yield exact counts.
- Exact recovery of the 8-connected EC curve, 4-connected EC curve, perimeter curve, area curve,
  and empty-pattern back-calculation from the single-pass histograms.
- Algorithm 2 (`alg:2D_contributions_parallel`, `main.tex:298-336`): exact equivalence between
  arbitrary multi-threaded vertex partitions + thread reduction and the serial algorithm.
- Section 2.3 low-memory streaming equivalence and Section 2.1 storage bounds (`10 * (M + 2)`
  entries; `2570` entries / `10280` bytes for 8-bit `M = 255`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_11740

/-! ## Quadrant Coordinates and Euclidean Adjacency -/

/-- Map Algorithm 1's four local `data` indices `0, 1, 2, 3` to the $2 \times 2$ quadrant offsets:
`0 ↦ (0, 0)` (`(i-1, j-1)`), `1 ↦ (0, 1)` (`(i-1, j)`), `2 ↦ (1, 0)` (`(i, j-1)`),
`3 ↦ (1, 1)` (`(i, j)`). -/
def quadrant2D : Fin 4 → Fin 2 × Fin 2
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (1, 0)
  | ⟨3, _⟩ => (1, 1)

/-- Bijection between `Fin 4` and `Fin 2 × Fin 2`. -/
def quadrant2DEquiv : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun := quadrant2D
  invFun
    | (0, 0) => 0
    | (0, 1) => 1
    | (1, 0) => 2
    | (1, 1) => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨r, c⟩; fin_cases r <;> fin_cases c <;> rfl

/-- Embed each 2D quadrant index into `EuclideanSpace ℝ (Fin 2)` as a vertex of the unit square
`{0, 1}²`. -/
noncomputable def quadrantPoint2D (q : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((quadrant2D q).1.val : ℝ), ((quadrant2D q).2.val : ℝ)]

/-- Pairwise Euclidean distance between two distinct quadrant positions is `1` iff they share an
edge (and `√2` iff they are diagonally opposite). -/
theorem dist_quadrantPoint2D_eq_one_iff (q₁ q₂ : Fin 4) :
    dist (quadrantPoint2D q₁) (quadrantPoint2D q₂) = 1 ↔
      ((quadrant2D q₁).1 = (quadrant2D q₂).1 ∧ (quadrant2D q₁).2 ≠ (quadrant2D q₂).2) ∨
      ((quadrant2D q₁).1 ≠ (quadrant2D q₂).1 ∧ (quadrant2D q₁).2 = (quadrant2D q₂).2) := by
  have hsq : ∀ a b : Fin 4,
      dist (quadrantPoint2D a) (quadrantPoint2D b) =
        Real.sqrt ((((quadrant2D a).1.val : ℝ) - ((quadrant2D b).1.val : ℝ)) ^ 2 +
                   (((quadrant2D a).2.val : ℝ) - ((quadrant2D b).2.val : ℝ)) ^ 2) := by
    intro a b
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [quadrantPoint2D, Real.dist_eq]
  rw [hsq]
  fin_cases q₁ <;> fin_cases q₂ <;>
    simp [quadrant2D]

/-! ## Neighborhood Data Fill: Repaired Independent `IF` vs. Literal `ELSIF` -/

/-- Repaired 2D neighborhood fill (`fillData2D`): populates all four entries `data[0..3]` using
independent `if` checks, with sentinel `M + 1` outside `[0, h) × [0, w)`. -/
def fillData2D {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (v : Fin (h + 1) × Fin (w + 1)) : Fin 4 → ℕ
  | ⟨0, _⟩ => if hi : 0 < v.1.val then
                if hj : 0 < v.2.val then field ⟨v.1.val - 1, by omega⟩ ⟨v.2.val - 1, by omega⟩
                else M + 1
              else M + 1
  | ⟨1, _⟩ => if hi : 0 < v.1.val then
                if hj : v.2.val < w then field ⟨v.1.val - 1, by omega⟩ ⟨v.2.val, hj⟩
                else M + 1
              else M + 1
  | ⟨2, _⟩ => if hi : v.1.val < h then
                if hj : 0 < v.2.val then field ⟨v.1.val, hi⟩ ⟨v.2.val - 1, by omega⟩
                else M + 1
              else M + 1
  | ⟨3, _⟩ => if hi : v.1.val < h then
                if hj : v.2.val < w then field ⟨v.1.val, hi⟩ ⟨v.2.val, hj⟩
                else M + 1
              else M + 1

/-- Literal transcription of lines 265–275 of Algorithm 1 (and lines 308–318 of Algorithm 2),
which uses `ELSIF` instead of independent `IF` statements for `data[1]` and `data[3]`. -/
def fillData2DLiteral {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (v : Fin (h + 1) × Fin (w + 1)) : Fin 4 → ℕ
  | ⟨0, _⟩ => if hi : 0 < v.1.val then
                if hj : 0 < v.2.val then field ⟨v.1.val - 1, by omega⟩ ⟨v.2.val - 1, by omega⟩
                else M + 1
              else M + 1
  | ⟨1, _⟩ => if 0 < v.1.val ∧ 0 < v.2.val then M + 1
              else if hi : 0 < v.1.val then
                if hj : v.2.val < w then field ⟨v.1.val - 1, by omega⟩ ⟨v.2.val, hj⟩
                else M + 1
              else M + 1
  | ⟨2, _⟩ => if hi : v.1.val < h then
                if hj : 0 < v.2.val then field ⟨v.1.val, hi⟩ ⟨v.2.val - 1, by omega⟩
                else M + 1
              else M + 1
  | ⟨3, _⟩ => if v.1.val < h ∧ 0 < v.2.val then M + 1
              else if hi : v.1.val < h then
                if hj : v.2.val < w then field ⟨v.1.val, hi⟩ ⟨v.2.val, hj⟩
                else M + 1
              else M + 1

/-- Discrepancy witness for Algorithms 1 and 2 (`main.tex:266-275`, `main.tex:309-318`):
on a $2 \times 2$ constant-zero field (`M = 0`), the literal `ELSIF` guard leaves `data[1]` and
`data[3]` at the sentinel value `M + 1 = 1` at the interior vertex `(1, 1)`, whereas the repaired
fill populates all four quadrants with `0`. -/
theorem alg2D_elsif_fill_discrepancy :
    let field : Fin 2 → Fin 2 → ℕ := fun _ _ ↦ 0
    let v : Fin 3 × Fin 3 := (1, 1)
    fillData2DLiteral field 0 v 1 = 1 ∧ fillData2D field 0 v 1 = 0 ∧
    fillData2DLiteral field 0 v 3 = 1 ∧ fillData2D field 0 v 3 = 0 := by
  decide

/-- For any threshold `c ≤ M` and any bounded field (`∀ i j, field i j ≤ M`), the indicator
`decide (fillData2D field M v q ≤ c)` equals the exact binary sublevel neighborhood at `v`. -/
theorem fillData2D_le_iff {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (v : Fin (h + 1) × Fin (w + 1)) (q : Fin 4) {c : ℕ} (hc : c ≤ M) :
    decide (fillData2D field M v q ≤ c) =
      (vertexNeighborhood2D (sublevelBinary2D field c) v).cell (quadrant2D q) := by
  rw [vertexNeighborhood2D_cell]
  fin_cases q
  · dsimp [fillData2D, quadrant2D]
    split_ifs with hi hj
    · have hr : ((v.1.val : ℤ) - 1 + 0) = (v.1.val - 1 : ℕ) := by omega
      have hcol : ((v.2.val : ℤ) - 1 + 0) = (v.2.val - 1 : ℕ) := by omega
      rw [hr, hcol, sampleField2D_of_lt _ (by omega) (by omega), sublevelBinary2D_apply]
    · have hcol : ((v.2.val : ℤ) - 1 + 0) < 0 := by omega
      rw [sampleField2D_of_neg_col _ hcol]
      simp [show ¬(M + 1 ≤ c) by omega]
    · have hr : ((v.1.val : ℤ) - 1 + 0) < 0 := by omega
      rw [sampleField2D_of_neg_row _ hr]
      simp [show ¬(M + 1 ≤ c) by omega]
  · dsimp [fillData2D, quadrant2D]
    split_ifs with hi hj
    · have hr : ((v.1.val : ℤ) - 1 + 0) = (v.1.val - 1 : ℕ) := by omega
      have hcol : ((v.2.val : ℤ) - 1 + 1) = (v.2.val : ℕ) := by omega
      rw [hr, hcol, sampleField2D_of_lt _ (by omega) hj, sublevelBinary2D_apply]
    · have hcol : (w : ℤ) ≤ (v.2.val : ℤ) - 1 + 1 := by omega
      rw [sampleField2D_of_ge_col _ hcol]
      simp [show ¬(M + 1 ≤ c) by omega]
    · have hr : ((v.1.val : ℤ) - 1 + 0) < 0 := by omega
      rw [sampleField2D_of_neg_row _ hr]
      simp [show ¬(M + 1 ≤ c) by omega]
  · dsimp [fillData2D, quadrant2D]
    split_ifs with hi hj
    · have hr : ((v.1.val : ℤ) - 1 + 1) = (v.1.val : ℕ) := by omega
      have hcol : ((v.2.val : ℤ) - 1 + 0) = (v.2.val - 1 : ℕ) := by omega
      rw [hr, hcol, sampleField2D_of_lt _ hi (by omega), sublevelBinary2D_apply]
    · have hcol : ((v.2.val : ℤ) - 1 + 0) < 0 := by omega
      rw [sampleField2D_of_neg_col _ hcol]
      simp [show ¬(M + 1 ≤ c) by omega]
    · have hr : (h : ℤ) ≤ (v.1.val : ℤ) - 1 + 1 := by omega
      rw [sampleField2D_of_ge_row _ hr]
      simp [show ¬(M + 1 ≤ c) by omega]
  · dsimp [fillData2D, quadrant2D]
    split_ifs with hi hj
    · have hr : ((v.1.val : ℤ) - 1 + 1) = (v.1.val : ℕ) := by omega
      have hcol : ((v.2.val : ℤ) - 1 + 1) = (v.2.val : ℕ) := by omega
      rw [hr, hcol, sampleField2D_of_lt _ hi hj, sublevelBinary2D_apply]
    · have hcol : (w : ℤ) ≤ (v.2.val : ℤ) - 1 + 1 := by omega
      rw [sampleField2D_of_ge_col _ hcol]
      simp [show ¬(M + 1 ≤ c) by omega]
    · have hr : (h : ℤ) ≤ (v.1.val : ℤ) - 1 + 1 := by omega
      rw [sampleField2D_of_ge_row _ hr]
      simp [show ¬(M + 1 ≤ c) by omega]

/-! ## Single-Vertex Birth/Death Increments and Algorithm 1 Exactness -/

/-- Single-vertex birth (`q_{p,in}`) increment at threshold `t` from sorted 4-tuple `data`
(Algorithm 1, lines 276–285). -/
noncomputable def vertexIn2D (data : Fin 4 → ℕ) (p : Pattern2D) (t : ℕ) : ℕ :=
  let pos := Tuple.sort data
  let sorted (k : Fin 4) := data (pos k)
  let adjOne : Prop := dist (quadrantPoint2D (pos 0)) (quadrantPoint2D (pos 1)) = 1
  let _ : Decidable adjOne := Classical.propDecidable adjOne
  match p with
  | .q0 => 0
  | .q1 => if sorted 0 = t then 1 else 0
  | .q2 => if adjOne ∧ sorted 1 = t then 1 else 0
  | .qd => if ¬adjOne ∧ sorted 1 = t then 1 else 0
  | .q3 => if sorted 2 = t then 1 else 0
  | .q4 => if sorted 3 = t then 1 else 0

/-- Single-vertex death (`q_{p,out}`) increment at threshold `t` from sorted 4-tuple `data`
(Algorithm 1, lines 276–285). -/
noncomputable def vertexOut2D (data : Fin 4 → ℕ) (p : Pattern2D) (t : ℕ) : ℕ :=
  let pos := Tuple.sort data
  let sorted (k : Fin 4) := data (pos k)
  let adjOne : Prop := dist (quadrantPoint2D (pos 0)) (quadrantPoint2D (pos 1)) = 1
  let _ : Decidable adjOne := Classical.propDecidable adjOne
  match p with
  | .q0 => 0
  | .q1 => if sorted 1 = t then 1 else 0
  | .q2 => if adjOne ∧ sorted 2 = t then 1 else 0
  | .qd => if ¬adjOne ∧ sorted 2 = t then 1 else 0
  | .q3 => if sorted 3 = t then 1 else 0
  | .q4 => 0

/-- Generic telescoping identity for a single birth/death pair `(a, b)` with `a ≤ b`:
summing `[a = t] - [b = t]` over `t ∈ {0, ..., c}` yields `1` iff `a ≤ c < b`, and `0` otherwise
(automatically canceling ties `a = b`). -/
private theorem sum_birth_death_eq {a b c : ℕ} (hab : a ≤ b) :
    (∑ t ∈ Finset.range (c + 1),
      ((if a = t then (1 : ℤ) else 0) - (if b = t then (1 : ℤ) else 0))) =
    if a ≤ c ∧ c < b then 1 else 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ t ∈ Finset.range (c + 1), if a = t then (1 : ℤ) else 0) =
      if a ≤ c then 1 else 0 := by
    by_cases ha : a ≤ c
    · have hmem : a ∈ Finset.range (c + 1) := Finset.mem_range.mpr (by omega)
      simp [Finset.sum_ite_eq, hmem, ha]
    · have hmem : a ∉ Finset.range (c + 1) := by simp; omega
      simp [Finset.sum_ite_eq, hmem, ha]
  have h2 : (∑ t ∈ Finset.range (c + 1), if b = t then (1 : ℤ) else 0) =
      if b ≤ c then 1 else 0 := by
    by_cases hb : b ≤ c
    · have hmem : b ∈ Finset.range (c + 1) := Finset.mem_range.mpr (by omega)
      simp [Finset.sum_ite_eq, hmem, hb]
    · have hmem : b ∉ Finset.range (c + 1) := by simp; omega
      simp [Finset.sum_ite_eq, hmem, hb]
  rw [h1, h2]
  split_ifs <;> omega

/-- Binary neighborhood induced by thresholding `data : Fin 4 → ℕ` at level `c`. -/
def nbhdOfData2D (data : Fin 4 → ℕ) (c : ℕ) : Neighborhood2D where
  cell p := decide (data (quadrant2DEquiv.symm p) ≤ c)

/-- Helper: counting active elements of `nbhdOfData2D data c` equals the number of sorted indices
with `data (pos k) ≤ c`. -/
private theorem activeCount2D_nbhdOfData2D (data : Fin 4 → ℕ) (c : ℕ) :
    activeCount2D (nbhdOfData2D data c) =
      (Finset.univ.filter fun k : Fin 4 ↦ data (Tuple.sort data k) ≤ c).card := by
  rw [activeCount2D_eq_card]
  refine Finset.card_bij (fun p _ ↦ (Tuple.sort data).symm (quadrant2DEquiv.symm p))
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, nbhdOfData2D,
      decide_eq_true_eq] at hp ⊢
    simpa using hp
  · intro p₁ _ p₂ _ h
    exact quadrant2DEquiv.symm.injective ((Tuple.sort data).symm.injective h)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨quadrant2DEquiv (Tuple.sort data k), ?_, by simp⟩
    simp [nbhdOfData2D, hk]

/-- Exact single-vertex telescoping theorem (handles arbitrary ties in `data`):
for every non-empty pattern `p ≠ .q0` and threshold `c`, the cumulative net increment
`∑ t ≤ c, (vertexIn2D data p t - vertexOut2D data p t)` equals `1` iff
`classify2D (nbhdOfData2D data c) = p`, and `0` otherwise. -/
theorem sum_vertexNet2D_eq_indicator (data : Fin 4 → ℕ) {p : Pattern2D} (hp : p ≠ .q0) (c : ℕ) :
    (∑ t ∈ Finset.range (c + 1), ((vertexIn2D data p t : ℤ) - (vertexOut2D data p t : ℤ))) =
      if classify2D (nbhdOfData2D data c) = p then 1 else 0 := by
  classical
  set pos := Tuple.sort data
  set s : Fin 4 → ℕ := fun k ↦ data (pos k)
  have hmono : Monotone s := Tuple.monotone_sort data
  have hs01 : s 0 ≤ s 1 := hmono (by decide)
  have hs12 : s 1 ≤ s 2 := hmono (by decide)
  have hs23 : s 2 ≤ s 3 := hmono (by decide)
  have hcnt_iff : ∀ k : ℕ,
      activeCount2D (nbhdOfData2D data c) = k ↔
        (Finset.univ.filter fun j : Fin 4 ↦ s j ≤ c).card = k := by
    intro k
    rw [activeCount2D_nbhdOfData2D]
  have hcard1 : (Finset.univ.filter fun j : Fin 4 ↦ s j ≤ c).card = 1 ↔ s 0 ≤ c ∧ c < s 1 := by
    have hsum : (Finset.univ.filter fun j : Fin 4 ↦ s j ≤ c).card =
        (if s 0 ≤ c then 1 else 0) + (if s 1 ≤ c then 1 else 0) +
        (if s 2 ≤ c then 1 else 0) + (if s 3 ≤ c then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_four]
    rw [hsum]
    split_ifs <;> omega
  have hcard2 : (Finset.univ.filter fun j : Fin 4 ↦ s j ≤ c).card = 2 ↔ s 1 ≤ c ∧ c < s 2 := by
    have hsum : (Finset.univ.filter fun j : Fin 4 ↦ s j ≤ c).card =
        (if s 0 ≤ c then 1 else 0) + (if s 1 ≤ c then 1 else 0) +
        (if s 2 ≤ c then 1 else 0) + (if s 3 ≤ c then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_four]
    rw [hsum]
    split_ifs <;> omega
  have hcard3 : (Finset.univ.filter fun j : Fin 4 ↦ s j ≤ c).card = 3 ↔ s 2 ≤ c ∧ c < s 3 := by
    have hsum : (Finset.univ.filter fun j : Fin 4 ↦ s j ≤ c).card =
        (if s 0 ≤ c then 1 else 0) + (if s 1 ≤ c then 1 else 0) +
        (if s 2 ≤ c then 1 else 0) + (if s 3 ≤ c then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_four]
    rw [hsum]
    split_ifs <;> omega
  have hcard4 : (Finset.univ.filter fun j : Fin 4 ↦ s j ≤ c).card = 4 ↔ s 3 ≤ c := by
    have hsum : (Finset.univ.filter fun j : Fin 4 ↦ s j ≤ c).card =
        (if s 0 ≤ c then 1 else 0) + (if s 1 ≤ c then 1 else 0) +
        (if s 2 ≤ c then 1 else 0) + (if s 3 ≤ c then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_four]
    rw [hsum]
    split_ifs <;> omega
  -- When `s 1 ≤ c < s 2`, the active set of `nbhdOfData2D data c` is `{pos 0, pos 1}`, so
  -- `isDiagonal2D = false` iff `dist (quadrantPoint2D (pos 0)) (quadrantPoint2D (pos 1)) = 1`.
  have hadj2 : s 1 ≤ c ∧ c < s 2 →
      (dist (quadrantPoint2D (pos 0)) (quadrantPoint2D (pos 1)) = 1 ↔
        isDiagonal2D (nbhdOfData2D data c) = false) := by
    rintro ⟨h1, h2⟩
    have hact : ∀ q : Fin 4, data q ≤ c ↔ q = pos 0 ∨ q = pos 1 := by
      intro q
      have hq : q = pos (pos.symm q) := by simp
      rw [hq]
      constructor
      · intro hle
        have hidx : (pos.symm q).val < 2 := by
          by_contra hge
          have h2le : (2 : Fin 4) ≤ pos.symm q := by
            change 2 ≤ (pos.symm q).val; omega
          have := hmono h2le
          change s 2 ≤ data (pos (pos.symm q)) at this
          omega
        rcases eq_or_ne (pos.symm q) 0 with h0' | h0'
        · exact Or.inl (by rw [h0'])
        · right
          have h1' : pos.symm q = 1 := by ext; omega
          rw [h1']
      · rintro (h0' | h1')
        · have : pos.symm q = 0 := pos.injective h0'
          rw [this]; exact le_trans hs01 h1
        · have : pos.symm q = 1 := pos.injective h1'
          rw [this]; exact h1
    have hne : pos 0 ≠ pos 1 := fun h ↦ by
      have := pos.injective h; exact absurd this (by decide)
    have hcell : ∀ q : Fin 4,
        (nbhdOfData2D data c).cell (quadrant2D q) = decide (q = pos 0 ∨ q = pos 1) := by
      intro q
      have hsymm : quadrant2DEquiv.symm (quadrant2D q) = q := quadrant2DEquiv.symm_apply_apply q
      simp only [nbhdOfData2D, hsymm]
      exact decide_eq_decide.mpr (hact q)
    rw [dist_quadrantPoint2D_eq_one_iff]
    have hdiag_iff : isDiagonal2D (nbhdOfData2D data c) = false ↔
        ¬(isDiagonal2D (nbhdOfData2D data c) = true) := by simp
    rw [hdiag_iff, isDiagonal2D_eq_true_iff]
    have hc0 : (nbhdOfData2D data c).cell (0, 0) = decide ((0 : Fin 4) = pos 0 ∨ 0 = pos 1) :=
      hcell 0
    have hc1 : (nbhdOfData2D data c).cell (0, 1) = decide ((1 : Fin 4) = pos 0 ∨ 1 = pos 1) :=
      hcell 1
    have hc2 : (nbhdOfData2D data c).cell (1, 0) = decide ((2 : Fin 4) = pos 0 ∨ 2 = pos 1) :=
      hcell 2
    have hc3 : (nbhdOfData2D data c).cell (1, 1) = decide ((3 : Fin 4) = pos 0 ∨ 3 = pos 1) :=
      hcell 3
    rw [hc0, hc1, hc2, hc3]
    generalize hp0 : pos 0 = a at hne ⊢
    generalize hp1 : pos 1 = b at hne ⊢
    fin_cases a <;> fin_cases b <;> simp_all [quadrant2D]
  cases p with
  | q0 => exact absurd rfl hp
  | q1 =>
    simp only [classify2D_eq_iff, hcnt_iff, hcard1]
    have hsum := sum_birth_death_eq (c := c) hs01
    convert hsum using 2 with t
    simp [vertexIn2D, vertexOut2D, pos, s]
  | q2 =>
    simp only [classify2D_eq_iff, hcnt_iff, hcard2]
    by_cases hadj : dist (quadrantPoint2D (pos 0)) (quadrantPoint2D (pos 1)) = 1
    · have hsum := sum_birth_death_eq (c := c) hs12
      have heq :
          (∑ t ∈ Finset.range (c + 1),
            ((vertexIn2D data .q2 t : ℤ) - (vertexOut2D data .q2 t : ℤ))) =
          if s 1 ≤ c ∧ c < s 2 then 1 else 0 := by
        rw [← hsum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp [vertexIn2D, vertexOut2D, pos, s, hadj]
      rw [heq]
      by_cases h2 : s 1 ≤ c ∧ c < s 2
      · simp [h2, (hadj2 h2).mp hadj]
      · simp [h2]
    · have heq :
          (∑ t ∈ Finset.range (c + 1),
            ((vertexIn2D data .q2 t : ℤ) - (vertexOut2D data .q2 t : ℤ))) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        simp [vertexIn2D, vertexOut2D, pos, hadj]
      rw [heq]
      by_cases h2 : s 1 ≤ c ∧ c < s 2
      · have hdiag : isDiagonal2D (nbhdOfData2D data c) ≠ false := by
          intro hf; exact hadj ((hadj2 h2).mpr hf)
        simp [h2, hdiag]
      · simp [h2]
  | qd =>
    simp only [classify2D_eq_iff, hcnt_iff, hcard2]
    by_cases hadj : dist (quadrantPoint2D (pos 0)) (quadrantPoint2D (pos 1)) = 1
    · have heq :
          (∑ t ∈ Finset.range (c + 1),
            ((vertexIn2D data .qd t : ℤ) - (vertexOut2D data .qd t : ℤ))) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        simp [vertexIn2D, vertexOut2D, pos, hadj]
      rw [heq]
      by_cases h2 : s 1 ≤ c ∧ c < s 2
      · have hnot : isDiagonal2D (nbhdOfData2D data c) = false := (hadj2 h2).mp hadj
        simp [h2, hnot]
      · simp [h2]
    · have hsum := sum_birth_death_eq (c := c) hs12
      have heq :
          (∑ t ∈ Finset.range (c + 1),
            ((vertexIn2D data .qd t : ℤ) - (vertexOut2D data .qd t : ℤ))) =
          if s 1 ≤ c ∧ c < s 2 then 1 else 0 := by
        rw [← hsum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp [vertexIn2D, vertexOut2D, pos, s, hadj]
      rw [heq]
      by_cases h2 : s 1 ≤ c ∧ c < s 2
      · have htrue : isDiagonal2D (nbhdOfData2D data c) = true := by
          cases hbool : isDiagonal2D (nbhdOfData2D data c)
          · exact absurd ((hadj2 h2).mpr hbool) hadj
          · rfl
        simp [h2, htrue]
      · simp [h2]
  | q3 =>
    simp only [classify2D_eq_iff, hcnt_iff, hcard3]
    have hsum := sum_birth_death_eq (c := c) hs23
    convert hsum using 2 with t
    simp [vertexIn2D, vertexOut2D, pos, s]
  | q4 =>
    simp only [classify2D_eq_iff, hcnt_iff, hcard4]
    have heq :
        (∑ t ∈ Finset.range (c + 1),
          ((vertexIn2D data .q4 t : ℤ) - (vertexOut2D data .q4 t : ℤ))) =
        ∑ t ∈ Finset.range (c + 1), if s 3 = t then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [vertexIn2D, vertexOut2D, pos, s]
    rw [heq]
    by_cases h3 : s 3 ≤ c
    · have hmem : s 3 ∈ Finset.range (c + 1) := Finset.mem_range.mpr (by omega)
      simp [Finset.sum_ite_eq, hmem, h3]
    · have hmem : s 3 ∉ Finset.range (c + 1) := by simp; omega
      simp [Finset.sum_ite_eq, hmem, h3]

/-! ## Serial Algorithm 1 and Exact Curve Recovery -/

/-- Serial Algorithm 1 (`alg:2D_contributions_serial`) birth histogram `q_{p,in}[t]` over all
$(h + 1)(w + 1)$ grid vertices. -/
noncomputable def serialIn2D {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (p : Pattern2D) (t : ℕ) : ℕ :=
  ∑ v : Fin (h + 1) × Fin (w + 1), vertexIn2D (fillData2D field M v) p t

/-- Serial Algorithm 1 (`alg:2D_contributions_serial`) death histogram `q_{p,out}[t]` over all
$(h + 1)(w + 1)$ grid vertices. -/
noncomputable def serialOut2D {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (p : Pattern2D) (t : ℕ) : ℕ :=
  ∑ v : Fin (h + 1) × Fin (w + 1), vertexOut2D (fillData2D field M v) p t

/-- Cumulative count of pattern `p` at filtration threshold `c` reconstructed by prefix summation
from Algorithm 1's histograms. -/
noncomputable def serialCount2D {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (p : Pattern2D) (c : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (c + 1), ((serialIn2D field M p t : ℤ) - (serialOut2D field M p t : ℤ))

/-- Back-calculated empty-pattern count `Q₀` at threshold `c` (`main.tex:295`). -/
noncomputable def serialBackCalcQ0_2D {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (c : ℕ) : ℤ :=
  ((h + 1) * (w + 1) : ℤ) -
    ∑ p ∈ Finset.univ.erase Pattern2D.q0, serialCount2D field M p c

/-- Main correctness theorem for Algorithm 1 (`alg:2D_contributions_serial`):
for any 2D integer field, any maximum filtration level `M`, any `c ≤ M`, and every non-empty
pattern `p ≠ .q0`, the single-pass prefix sum `serialCount2D field M p c` equals the exact
sublevel pattern count `patternCount2D (sublevelBinary2D field c) p` (even with arbitrary ties).
-/
theorem serialCount2D_eq_patternCount2D {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    {p : Pattern2D} (hp : p ≠ .q0) {c : ℕ} (hc : c ≤ M) :
    serialCount2D field M p c = (patternCount2D (sublevelBinary2D field c) p : ℤ) := by
  rw [serialCount2D, patternCount2D_eq_sum]
  simp only [serialIn2D, serialOut2D, Nat.cast_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [sum_vertexNet2D_eq_indicator (fillData2D field M v) hp c]
  have hnbhd : nbhdOfData2D (fillData2D field M v) c =
      vertexNeighborhood2D (sublevelBinary2D field c) v := by
    ext q
    have hq := fillData2D_le_iff field M v (quadrant2DEquiv.symm q) hc
    have hq' : quadrant2D (quadrant2DEquiv.symm q) = q := quadrant2DEquiv.apply_symm_apply q
    rw [hq'] at hq
    exact hq
  rw [hnbhd]

/-- Exact back-calculation of the empty-pattern count `Q₀` from the 5 non-empty counts
(`main.tex:295`). -/
theorem serialBackCalcQ0_2D_eq_patternCount2D {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    {c : ℕ} (hc : c ≤ M) :
    serialBackCalcQ0_2D field M c = (patternCount2D (sublevelBinary2D field c) .q0 : ℤ) := by
  rw [serialBackCalcQ0_2D]
  have hsum :
      (∑ p ∈ Finset.univ.erase Pattern2D.q0, serialCount2D field M p c) =
      ∑ p ∈ Finset.univ.erase Pattern2D.q0,
        (patternCount2D (sublevelBinary2D field c) p : ℤ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact serialCount2D_eq_patternCount2D field M (Finset.ne_of_mem_erase hp) hc
  rw [hsum]
  have htot := sum_patternCount2D_eq_total_vertices (sublevelBinary2D field c)
  have htot_z : (∑ p : Pattern2D, (patternCount2D (sublevelBinary2D field c) p : ℤ)) =
      ((h + 1) * (w + 1) : ℤ) := by
    exact_mod_cast htot
  rw [← htot_z, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Pattern2D.q0)]
  ring

/-- Reconstruct any descriptor curve (EC 8-C, EC 4-C, perimeter, area) from Algorithm 1's output
by dotting with its Table 1 weight vector (`main.tex:245, 716`). -/
noncomputable def descriptorCurve2D {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (weight : Pattern2D → ℚ) (c : ℕ) : ℚ :=
  ∑ p : Pattern2D, (serialCount2D field M p c : ℚ) * weight p

private theorem descriptorCurve2D_eq_weighted {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (weight : Pattern2D → ℚ) (hq0 : weight .q0 = 0) {c : ℕ} (hc : c ≤ M) :
    descriptorCurve2D field M weight c =
      ∑ p : Pattern2D, (patternCount2D (sublevelBinary2D field c) p : ℚ) * weight p := by
  rw [descriptorCurve2D]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p = .q0
  · subst hp; simp [hq0]
  · rw [serialCount2D_eq_patternCount2D field M hp hc]
    norm_cast

/-- Algorithm 1 recovers the exact 8-connected Euler characteristic curve at every `c ≤ M`. -/
theorem serialEC8Curve_eq {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    {c : ℕ} (hc : c ≤ M) :
    descriptorCurve2D field M table1EC8 c = ((sublevelComplex2D field c).eulerChar : ℚ) := by
  rw [descriptorCurve2D_eq_weighted field M table1EC8 table1_q0_zero.1 hc,
    ← eulerChar8C_eq_weighted_patternCount2D, sublevelComplex2D_eq]

/-- Algorithm 1 recovers the exact 4-connected Euler characteristic curve at every `c ≤ M`. -/
theorem serialEC4Curve_eq {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    {c : ℕ} (hc : c ≤ M) :
    descriptorCurve2D field M table1EC4 c = (eulerChar4C (sublevelBinary2D field c) : ℚ) := by
  rw [descriptorCurve2D_eq_weighted field M table1EC4 table1_q0_zero.2.1 hc,
    ← eulerChar4C_eq_weighted_patternCount2D]

/-- Algorithm 1 recovers the exact 2D perimeter curve at every `c ≤ M`. -/
theorem serialPerimeterCurve2D_eq {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    {c : ℕ} (hc : c ≤ M) :
    descriptorCurve2D field M table1Perimeter c = (perimeter2D (sublevelBinary2D field c) : ℚ) := by
  rw [descriptorCurve2D_eq_weighted field M table1Perimeter table1_q0_zero.2.2.1 hc,
    ← perimeter2D_eq_weighted_patternCount2D]

/-- Algorithm 1 recovers the exact 2D area curve at every `c ≤ M`. -/
theorem serialAreaCurve2D_eq {h w : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    {c : ℕ} (hc : c ≤ M) :
    descriptorCurve2D field M table1Area c = (area2D (sublevelBinary2D field c) : ℚ) := by
  rw [descriptorCurve2D_eq_weighted field M table1Area table1_q0_zero.2.2.2 hc,
    ← area2D_eq_weighted_patternCount2D]

/-! ## Parallel Algorithm 2, Low-Memory Equivalence, and Storage Bounds -/

/-- Per-thread birth histogram `q_{t,p,in}` in Algorithm 2 (`alg:2D_contributions_parallel`) for an
arbitrary thread partition `assign : Fin (h + 1) × Fin (w + 1) → Fin nThreads`. -/
noncomputable def threadIn2D {h w nThreads : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (assign : Fin (h + 1) × Fin (w + 1) → Fin nThreads)
    (tid : Fin nThreads) (p : Pattern2D) (t : ℕ) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v ↦ assign v = tid), vertexIn2D (fillData2D field M v) p t

/-- Per-thread death histogram `q_{t,p,out}` in Algorithm 2 (`alg:2D_contributions_parallel`). -/
noncomputable def threadOut2D {h w nThreads : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (assign : Fin (h + 1) × Fin (w + 1) → Fin nThreads)
    (tid : Fin nThreads) (p : Pattern2D) (t : ℕ) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v ↦ assign v = tid), vertexOut2D (fillData2D field M v) p t

/-- Reduced parallel birth histogram `∑ t, q_{t,p,in}` (Algorithm 2, line 333). -/
noncomputable def parallelIn2D {h w nThreads : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (assign : Fin (h + 1) × Fin (w + 1) → Fin nThreads) (p : Pattern2D) (t : ℕ) : ℕ :=
  ∑ tid : Fin nThreads, threadIn2D field M assign tid p t

/-- Reduced parallel death histogram `∑ t, q_{t,p,out}` (Algorithm 2, line 334). -/
noncomputable def parallelOut2D {h w nThreads : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (assign : Fin (h + 1) × Fin (w + 1) → Fin nThreads) (p : Pattern2D) (t : ℕ) : ℕ :=
  ∑ tid : Fin nThreads, threadOut2D field M assign tid p t

/-- Parallel Algorithm 2 (`alg:2D_contributions_parallel`) produces bit-for-bit identical birth
histograms to serial Algorithm 1 under any vertex-to-thread assignment. -/
theorem parallelIn2D_eq_serial {h w nThreads : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (assign : Fin (h + 1) × Fin (w + 1) → Fin nThreads) (p : Pattern2D) (t : ℕ) :
    parallelIn2D field M assign p t = serialIn2D field M p t := by
  rw [parallelIn2D, serialIn2D]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Parallel Algorithm 2 produces bit-for-bit identical death histograms to serial Algorithm 1 under
any vertex-to-thread assignment. -/
theorem parallelOut2D_eq_serial {h w nThreads : ℕ} (field : Fin h → Fin w → ℕ) (M : ℕ)
    (assign : Fin (h + 1) × Fin (w + 1) → Fin nThreads) (p : Pattern2D) (t : ℕ) :
    parallelOut2D field M assign p t = serialOut2D field M p t := by
  rw [parallelOut2D, serialOut2D]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Low-memory streaming neighborhood fill (Section 2.3, `main.tex:389-391`): queries at most 4
individual pixel positions via an external reader `readCell`. -/
def fillData2DLowMem {h w : ℕ} (readCell : Fin h → Fin w → ℕ) (M : ℕ)
    (v : Fin (h + 1) × Fin (w + 1)) : Fin 4 → ℕ :=
  fillData2D readCell M v

/-- Low-memory streaming yields the exact same neighborhood values whenever `readCell` agrees
pointwise with the in-memory `field`. -/
theorem fillData2DLowMem_eq {h w : ℕ} (field readCell : Fin h → Fin w → ℕ)
    (hread : ∀ i j, readCell i j = field i j) (M : ℕ) (v : Fin (h + 1) × Fin (w + 1)) :
    fillData2DLowMem readCell M v = fillData2D field M v := by
  have hfun : readCell = field := funext fun i ↦ funext fun j ↦ hread i j
  rw [fillData2DLowMem, hfun]

/-- Number of entries in the 2D vertex-contribution array (5 non-empty types × 2 in/out columns ×
`(M + 2)` filtration bins, `main.tex:295`). -/
def arrayEntries2D (M : ℕ) : ℕ := 10 * (M + 2)

/-- Storage size in bytes for 32-bit integer entries (`4` bytes each) on an 8-bit 2D field
(`M = 255`): `2570` entries and `10280` bytes (`main.tex:295`). -/
theorem storage_8bit_2D : arrayEntries2D 255 = 2570 ∧ 4 * arrayEntries2D 255 = 10280 := by
  decide

end Papers.arxiv_2311_11740
