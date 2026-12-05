module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Segal, Aharon Bar-Gill, Nahum
   Shimkin, "Altitude-Loss Optimal Glides in Engine Failure Emergencies -- Accounting for Ground
   Obstacles and Wind", arXiv:2304.06499 (v1), https://arxiv.org/abs/2304.06499v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06499.DiscreteMap

import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.MetricSpace.Basic

/-!
# Safe-Squares Polygonal Regularity and Monotonicity (`arXiv:2304.06499v1`)

This module proves that the safe-squares free space `DiscreteDTM.safeSquaresFree` of Segal,
Bar-Gill, and Shimkin (`arXiv:2304.06499v1`, Section III.C) satisfies `IsNonPinchedPolygonal`
whenever no grid vertex exhibits a diagonal checkerboard pinch (`DiscreteDTM.NoCheckerboardPinch`),
deduces the polygonal boundary separation theorem for safe squares, and establishes altitude and
shift monotonicity of `DiscreteDTM.safeSquaresFree` under `DiscreteDTM.discreteLO`, all under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_06499

open Real
open scoped RealInnerProductSpace

/-! ### 1. Integer Grid Cell Predicates and Checkerboard-Pinch Regularity -/

/-- Predicate stating that integer grid coordinates `(i, j)` correspond to a valid unsafe cell of
the discrete DTM `G` with respect to obstacle matrix `L`. -/
def DiscreteDTM.cellIsUnsafe (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) (i j : ℤ) : Prop :=
  ∃ c : G.Cell, (c.1.1.1 : ℤ) = i ∧ (c.1.2.1 : ℤ) = j ∧ ¬ G.IsSafeCell L c

/-- Definitional unfolding of `DiscreteDTM.cellIsUnsafe`. -/
theorem DiscreteDTM.cellIsUnsafe_def (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) (i j : ℤ) :
    G.cellIsUnsafe L i j =
      (∃ c : G.Cell, (c.1.1.1 : ℤ) = i ∧ (c.1.2.1 : ℤ) = j ∧ ¬ G.IsSafeCell L c) := by rfl

/-- No-checkerboard-pinch regularity condition on a discrete obstacle matrix `L`: at every grid
vertex `(m, n)`, the four incident integer grid cells `(m - 1, n - 1)`, `(m, n - 1)`, `(m - 1, n)`,
`(m, n)` do not form either diagonal checkerboard configuration of two unsafe and two non-unsafe
cells. -/
def DiscreteDTM.NoCheckerboardPinch (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) : Prop :=
  ∀ (m : Fin G.M) (n : Fin G.N),
    ¬ (G.cellIsUnsafe L ((m.1 : ℤ) - 1) ((n.1 : ℤ) - 1) ∧
       G.cellIsUnsafe L (m.1 : ℤ) (n.1 : ℤ) ∧
       ¬ G.cellIsUnsafe L (m.1 : ℤ) ((n.1 : ℤ) - 1) ∧
       ¬ G.cellIsUnsafe L ((m.1 : ℤ) - 1) (n.1 : ℤ)) ∧
    ¬ (G.cellIsUnsafe L (m.1 : ℤ) ((n.1 : ℤ) - 1) ∧
       G.cellIsUnsafe L ((m.1 : ℤ) - 1) (n.1 : ℤ) ∧
       ¬ G.cellIsUnsafe L ((m.1 : ℤ) - 1) ((n.1 : ℤ) - 1) ∧
       ¬ G.cellIsUnsafe L (m.1 : ℤ) (n.1 : ℤ))

/-- Definitional unfolding of `DiscreteDTM.NoCheckerboardPinch`. -/
theorem DiscreteDTM.noCheckerboardPinch_def (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) :
    G.NoCheckerboardPinch L =
      (∀ (m : Fin G.M) (n : Fin G.N),
        ¬ (G.cellIsUnsafe L ((m.1 : ℤ) - 1) ((n.1 : ℤ) - 1) ∧
           G.cellIsUnsafe L (m.1 : ℤ) (n.1 : ℤ) ∧
           ¬ G.cellIsUnsafe L (m.1 : ℤ) ((n.1 : ℤ) - 1) ∧
           ¬ G.cellIsUnsafe L ((m.1 : ℤ) - 1) (n.1 : ℤ)) ∧
        ¬ (G.cellIsUnsafe L (m.1 : ℤ) ((n.1 : ℤ) - 1) ∧
           G.cellIsUnsafe L ((m.1 : ℤ) - 1) (n.1 : ℤ) ∧
           ¬ G.cellIsUnsafe L ((m.1 : ℤ) - 1) ((n.1 : ℤ) - 1) ∧
           ¬ G.cellIsUnsafe L (m.1 : ℤ) (n.1 : ℤ))) := by rfl

/-! ### 2. Private Geometric Helpers for Integer Grid Cells and Local Corners -/

private noncomputable def mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl

private lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

private lemma dist_mkPt_add_le (P : EuclideanSpace ℝ (Fin 2)) (dx dy : ℝ) :
    dist (mkPt (P 0 + dx) (P 1 + dy)) P ≤ |dx| + |dy| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, mkPt_zero, mkPt_one, add_sub_cancel_left,
    Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs dx, sq_abs dy, abs_nonneg dx, abs_nonneg dy]

private lemma abs_coord_sub_le_dist (P Q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |Q i - P i| ≤ dist Q P := by
  rw [dist_eq_norm]
  simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (Q - P) i

private lemma inner_mkPt_zero (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (mkPt s 0) v = s * v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mkPt_zero, mkPt_one, mul_comm]

private lemma inner_mkPt_one (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (mkPt 0 s) v = s * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mkPt_zero, mkPt_one, mul_comm]

private lemma int_eq_of_open_closed_interval {o Δ t : ℝ} {i k : ℤ} (hΔ : 0 < Δ)
    (hi1 : o + (i : ℝ) * Δ < t) (hi2 : t < o + ((i : ℝ) + 1) * Δ)
    (hk1 : o + (k : ℝ) * Δ ≤ t) (hk2 : t ≤ o + ((k : ℝ) + 1) * Δ) : k = i := by
  have h1 : k < i + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (k : ℝ) * Δ < ((i : ℝ) + 1) * Δ) hΔ.le
  have h2 : i < k + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (i : ℝ) * Δ < ((k : ℝ) + 1) * Δ) hΔ.le
  omega

private lemma int_mem_pair_of_ball_closed {o Δ t : ℝ} {m k : ℤ} (hΔ : 0 < Δ)
    (hm1 : -Δ < t - (o + (m : ℝ) * Δ)) (hm2 : t - (o + (m : ℝ) * Δ) < Δ)
    (hk1 : o + (k : ℝ) * Δ ≤ t) (hk2 : t ≤ o + ((k : ℝ) + 1) * Δ) : k = m - 1 ∨ k = m := by
  have h1 : k < m + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (k : ℝ) * Δ < ((m : ℝ) + 1) * Δ) hΔ.le
  have h2 : m - 1 < k + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right (by linarith : ((m : ℝ) - 1) * Δ < ((k : ℝ) + 1) * Δ)
      hΔ.le
  omega

private noncomputable def gridPtInt (G : DiscreteDTM) (i j : ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  mkPt (G.origin 0 + (i : ℝ) * G.ΔX) (G.origin 1 + (j : ℝ) * G.ΔY)

private lemma gridPtInt_zero (G : DiscreteDTM) (i j : ℤ) :
    gridPtInt G i j 0 = G.origin 0 + (i : ℝ) * G.ΔX := rfl

private lemma gridPtInt_one (G : DiscreteDTM) (i j : ℤ) :
    gridPtInt G i j 1 = G.origin 1 + (j : ℝ) * G.ΔY := rfl

private lemma gridPtInt_fin (G : DiscreteDTM) (m : Fin G.M) (n : Fin G.N) :
    gridPtInt G (m.1 : ℤ) (n.1 : ℤ) = G.gridPoint m n := by
  ext k; fin_cases k
  · simp [gridPtInt_zero, G.gridPoint_zero]
  · simp [gridPtInt_one, G.gridPoint_one]

private def intOpenCell (G : DiscreteDTM) (i j : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | G.origin 0 + (i : ℝ) * G.ΔX < P 0 ∧ P 0 < G.origin 0 + ((i : ℝ) + 1) * G.ΔX ∧
       G.origin 1 + (j : ℝ) * G.ΔY < P 1 ∧ P 1 < G.origin 1 + ((j : ℝ) + 1) * G.ΔY}

private def intClosedCell (G : DiscreteDTM) (i j : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | G.origin 0 + (i : ℝ) * G.ΔX ≤ P 0 ∧ P 0 ≤ G.origin 0 + ((i : ℝ) + 1) * G.ΔX ∧
       G.origin 1 + (j : ℝ) * G.ΔY ≤ P 1 ∧ P 1 ≤ G.origin 1 + ((j : ℝ) + 1) * G.ΔY}

private lemma intClosedCell_subset_unsafeUnion {G : DiscreteDTM} {L : Fin G.M → Fin G.N → ℝ}
    {i j : ℤ} (h : G.cellIsUnsafe L i j) :
    intClosedCell G i j ⊆ G.unsafeUnion L := by
  obtain ⟨c, hi, hj, hunsafe⟩ := h
  intro P hP
  rw [G.mem_unsafeUnion_iff]
  refine ⟨c, hunsafe, ?_⟩
  rw [G.mem_cellSquare_iff, show (c.1.1 : ℝ) = (i : ℝ) by exact_mod_cast hi,
    show (c.1.2 : ℝ) = (j : ℝ) by exact_mod_cast hj]
  exact hP

private lemma intOpenCell_disjoint_unsafeUnion {G : DiscreteDTM} {L : Fin G.M → Fin G.N → ℝ}
    {i j : ℤ} (h : ¬ G.cellIsUnsafe L i j) {P : EuclideanSpace ℝ (Fin 2)}
    (hP : P ∈ intOpenCell G i j) : P ∉ G.unsafeUnion L := by
  intro hu
  rw [G.mem_unsafeUnion_iff] at hu
  obtain ⟨c, hunsafe, hPc⟩ := hu
  rw [G.mem_cellSquare_iff] at hPc
  refine h ⟨c, int_eq_of_open_closed_interval G.hΔX hP.1 hP.2.1 (by simpa using hPc.1)
      (by simpa using hPc.2.1),
    int_eq_of_open_closed_interval G.hΔY hP.2.2.1 hP.2.2.2 (by simpa using hPc.2.2.1)
      (by simpa using hPc.2.2.2), hunsafe⟩

private lemma mem_hSeg_iff (G : DiscreteDTM) (i j : ℤ) (P : EuclideanSpace ℝ (Fin 2)) :
    P ∈ segment ℝ (gridPtInt G i j) (gridPtInt G (i + 1) j) ↔
      G.origin 0 + (i : ℝ) * G.ΔX ≤ P 0 ∧ P 0 ≤ G.origin 0 + ((i : ℝ) + 1) * G.ΔX ∧
      P 1 = G.origin 1 + (j : ℝ) * G.ΔY := by
  have hΔX := G.hΔX
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have h0 : (a • gridPtInt G i j + b • gridPtInt G (i + 1) j) 0 =
        G.origin 0 + ((i : ℝ) + b) * G.ΔX := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPtInt_zero, Int.cast_add,
        Int.cast_one]
      linear_combination (G.origin 0 + (i : ℝ) * G.ΔX) * hab
    have h1 : (a • gridPtInt G i j + b • gridPtInt G (i + 1) j) 1 =
        G.origin 1 + (j : ℝ) * G.ΔY := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPtInt_one]
      linear_combination (G.origin 1 + (j : ℝ) * G.ΔY) * hab
    exact ⟨by rw [h0]; nlinarith, by rw [h0]; nlinarith, h1⟩
  · rintro ⟨hlo, hhi, hy⟩
    set b := (P 0 - (G.origin 0 + (i : ℝ) * G.ΔX)) / G.ΔX
    have hb1 : b ≤ 1 := (div_le_one hΔX).mpr (by linarith)
    refine ⟨1 - b, b, by linarith, div_nonneg (by linarith) hΔX.le, sub_add_cancel 1 b, ?_⟩
    ext k; fin_cases k
    · change (1 - b) * gridPtInt G i j 0 + b * gridPtInt G (i + 1) j 0 = P 0
      rw [gridPtInt_zero, gridPtInt_zero, Int.cast_add, Int.cast_one]
      have hbΔ : b * G.ΔX = P 0 - (G.origin 0 + (i : ℝ) * G.ΔX) :=
        div_mul_cancel₀ _ (ne_of_gt hΔX)
      linarith
    · change (1 - b) * gridPtInt G i j 1 + b * gridPtInt G (i + 1) j 1 = P 1
      rw [gridPtInt_one, gridPtInt_one]; linarith

private lemma mem_vSeg_iff (G : DiscreteDTM) (i j : ℤ) (P : EuclideanSpace ℝ (Fin 2)) :
    P ∈ segment ℝ (gridPtInt G i j) (gridPtInt G i (j + 1)) ↔
      P 0 = G.origin 0 + (i : ℝ) * G.ΔX ∧
      G.origin 1 + (j : ℝ) * G.ΔY ≤ P 1 ∧ P 1 ≤ G.origin 1 + ((j : ℝ) + 1) * G.ΔY := by
  have hΔY := G.hΔY
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have h0 : (a • gridPtInt G i j + b • gridPtInt G i (j + 1)) 0 =
        G.origin 0 + (i : ℝ) * G.ΔX := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPtInt_zero]
      linear_combination (G.origin 0 + (i : ℝ) * G.ΔX) * hab
    have h1 : (a • gridPtInt G i j + b • gridPtInt G i (j + 1)) 1 =
        G.origin 1 + ((j : ℝ) + b) * G.ΔY := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPtInt_one, Int.cast_add,
        Int.cast_one]
      linear_combination (G.origin 1 + (j : ℝ) * G.ΔY) * hab
    exact ⟨h0, by rw [h1]; nlinarith, by rw [h1]; nlinarith⟩
  · rintro ⟨hx, hlo, hhi⟩
    set b := (P 1 - (G.origin 1 + (j : ℝ) * G.ΔY)) / G.ΔY
    have hb1 : b ≤ 1 := (div_le_one hΔY).mpr (by linarith)
    refine ⟨1 - b, b, by linarith, div_nonneg (by linarith) hΔY.le, sub_add_cancel 1 b, ?_⟩
    ext k; fin_cases k
    · change (1 - b) * gridPtInt G i j 0 + b * gridPtInt G i (j + 1) 0 = P 0
      rw [gridPtInt_zero, gridPtInt_zero]; linarith
    · change (1 - b) * gridPtInt G i j 1 + b * gridPtInt G i (j + 1) 1 = P 1
      rw [gridPtInt_one, gridPtInt_one, Int.cast_add, Int.cast_one]
      have hbΔ : b * G.ΔY = P 1 - (G.origin 1 + (j : ℝ) * G.ΔY) :=
        div_mul_cancel₀ _ (ne_of_gt hΔY)
      linarith

private lemma hSeg_subset_frontier_of_xor {G : DiscreteDTM} {L : Fin G.M → Fin G.N → ℝ}
    {i j : ℤ}
    (h : (G.cellIsUnsafe L i (j - 1) ∧ ¬ G.cellIsUnsafe L i j) ∨
         (G.cellIsUnsafe L i j ∧ ¬ G.cellIsUnsafe L i (j - 1))) :
    segment ℝ (gridPtInt G i j) (gridPtInt G (i + 1) j) ⊆ frontier (G.unsafeUnion L) := by
  have hΔX := G.hΔX; have hΔY := G.hΔY
  intro P hP
  obtain ⟨hx1, hx2, hy⟩ := (mem_hSeg_iff G i j P).mp hP
  rw [frontier, (G.isClosed_unsafeUnion L).closure_eq]
  refine ⟨?_, fun hint => ?_⟩
  · rcases h with ⟨hu, _⟩ | ⟨hu, _⟩
    · refine intClosedCell_subset_unsafeUnion hu ⟨hx1, hx2, ?_, ?_⟩ <;>
        simp only [Int.cast_sub, Int.cast_one] <;> nlinarith
    · exact intClosedCell_subset_unsafeUnion hu ⟨hx1, hx2, by linarith, by nlinarith⟩
  · obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    set mx := G.origin 0 + ((i : ℝ) + 1 / 2) * G.ΔX
    set t := min (1 / 2 : ℝ) (ρ / (4 * G.ΔX))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set dx := t * (mx - P 0)
    have hdx_abs : |dx| < ρ / 2 := by
      rw [abs_mul, abs_of_pos ht_pos]
      have hmx : |mx - P 0| ≤ G.ΔX :=
        abs_le.mpr ⟨by dsimp [mx]; nlinarith, by dsimp [mx]; nlinarith⟩
      have hmul := mul_le_mul (min_le_right (1 / 2 : ℝ) (ρ / (4 * G.ΔX))) hmx
        (abs_nonneg _) (by positivity)
      have hsimp : (ρ / (4 * G.ΔX)) * G.ΔX = ρ / 4 := by field_simp [ne_of_gt hΔX]
      linarith
    have hx_open : G.origin 0 + (i : ℝ) * G.ΔX < P 0 + dx ∧
        P 0 + dx < G.origin 0 + ((i : ℝ) + 1) * G.ΔX := by
      have hval : P 0 + dx = (1 - t) * P 0 + t * mx := by dsimp [dx]; ring
      rw [hval]; dsimp [mx]; exact ⟨by nlinarith, by nlinarith⟩
    set dy := min (G.ΔY / 2) (ρ / 4)
    have hdy_pos : 0 < dy := lt_min (half_pos hΔY) (by linarith)
    have hdy_ltY : dy < G.ΔY := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hΔY)
    have hdy_ltρ : dy < ρ / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    rcases h with ⟨_, hsafe⟩ | ⟨_, hsafe⟩
    · refine intOpenCell_disjoint_unsafeUnion hsafe (P := mkPt (P 0 + dx) (P 1 + dy))
        ⟨hx_open.1, hx_open.2, by rw [mkPt_one]; linarith, by rw [mkPt_one]; linarith⟩ (hball ?_)
      rw [Metric.mem_ball]
      have hle := dist_mkPt_add_le P dx dy
      rw [abs_of_pos hdy_pos] at hle; linarith
    · refine intOpenCell_disjoint_unsafeUnion hsafe (P := mkPt (P 0 + dx) (P 1 + -dy))
        ⟨hx_open.1, hx_open.2, ?_, ?_⟩ (hball ?_)
      · rw [mkPt_one]; simp only [Int.cast_sub, Int.cast_one]; nlinarith
      · rw [mkPt_one]; simp only [Int.cast_sub, Int.cast_one]; nlinarith
      · rw [Metric.mem_ball]
        have hle := dist_mkPt_add_le P dx (-dy)
        rw [abs_neg, abs_of_pos hdy_pos] at hle; linarith

private lemma vSeg_subset_frontier_of_xor {G : DiscreteDTM} {L : Fin G.M → Fin G.N → ℝ}
    {i j : ℤ}
    (h : (G.cellIsUnsafe L (i - 1) j ∧ ¬ G.cellIsUnsafe L i j) ∨
         (G.cellIsUnsafe L i j ∧ ¬ G.cellIsUnsafe L (i - 1) j)) :
    segment ℝ (gridPtInt G i j) (gridPtInt G i (j + 1)) ⊆ frontier (G.unsafeUnion L) := by
  have hΔX := G.hΔX; have hΔY := G.hΔY
  intro P hP
  obtain ⟨hx, hy1, hy2⟩ := (mem_vSeg_iff G i j P).mp hP
  rw [frontier, (G.isClosed_unsafeUnion L).closure_eq]
  refine ⟨?_, fun hint => ?_⟩
  · rcases h with ⟨hu, _⟩ | ⟨hu, _⟩
    · refine intClosedCell_subset_unsafeUnion hu ⟨?_, ?_, hy1, hy2⟩ <;>
        simp only [Int.cast_sub, Int.cast_one] <;> nlinarith
    · exact intClosedCell_subset_unsafeUnion hu ⟨by linarith, by nlinarith, hy1, hy2⟩
  · obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    set my := G.origin 1 + ((j : ℝ) + 1 / 2) * G.ΔY
    set t := min (1 / 2 : ℝ) (ρ / (4 * G.ΔY))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set dy := t * (my - P 1)
    have hdy_abs : |dy| < ρ / 2 := by
      rw [abs_mul, abs_of_pos ht_pos]
      have hmy : |my - P 1| ≤ G.ΔY :=
        abs_le.mpr ⟨by dsimp [my]; nlinarith, by dsimp [my]; nlinarith⟩
      have hmul := mul_le_mul (min_le_right (1 / 2 : ℝ) (ρ / (4 * G.ΔY))) hmy
        (abs_nonneg _) (by positivity)
      have hsimp : (ρ / (4 * G.ΔY)) * G.ΔY = ρ / 4 := by field_simp [ne_of_gt hΔY]
      linarith
    have hy_open : G.origin 1 + (j : ℝ) * G.ΔY < P 1 + dy ∧
        P 1 + dy < G.origin 1 + ((j : ℝ) + 1) * G.ΔY := by
      have hval : P 1 + dy = (1 - t) * P 1 + t * my := by dsimp [dy]; ring
      rw [hval]; dsimp [my]; exact ⟨by nlinarith, by nlinarith⟩
    set dx := min (G.ΔX / 2) (ρ / 4)
    have hdx_pos : 0 < dx := lt_min (half_pos hΔX) (by linarith)
    have hdx_ltX : dx < G.ΔX := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hΔX)
    have hdx_ltρ : dx < ρ / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    rcases h with ⟨_, hsafe⟩ | ⟨_, hsafe⟩
    · refine intOpenCell_disjoint_unsafeUnion hsafe (P := mkPt (P 0 + dx) (P 1 + dy))
        ⟨by rw [mkPt_zero]; linarith, by rw [mkPt_zero]; linarith, hy_open.1, hy_open.2⟩ (hball ?_)
      rw [Metric.mem_ball]
      have hle := dist_mkPt_add_le P dx dy
      rw [abs_of_pos hdx_pos] at hle; linarith
    · refine intOpenCell_disjoint_unsafeUnion hsafe (P := mkPt (P 0 + -dx) (P 1 + dy))
        ⟨?_, ?_, hy_open.1, hy_open.2⟩ (hball ?_)
      · rw [mkPt_zero]; simp only [Int.cast_sub, Int.cast_one]; nlinarith
      · rw [mkPt_zero]; simp only [Int.cast_sub, Int.cast_one]; nlinarith
      · rw [Metric.mem_ball]
        have hle := dist_mkPt_add_le P (-dx) dy
        rw [abs_neg, abs_of_pos hdx_pos] at hle; linarith

private lemma not_both_unsafe_vert_edge {G : DiscreteDTM} {L : Fin G.M → Fin G.N → ℝ}
    {P : EuclideanSpace ℝ (Fin 2)} {i j : ℤ} (hnot : P ∉ interior (G.unsafeUnion L))
    (hx : P 0 = G.origin 0 + (i : ℝ) * G.ΔX)
    (hy1 : G.origin 1 + (j : ℝ) * G.ΔY < P 1)
    (hy2 : P 1 < G.origin 1 + ((j : ℝ) + 1) * G.ΔY)
    (hL : G.cellIsUnsafe L (i - 1) j) (hR : G.cellIsUnsafe L i j) : False := by
  apply hnot
  set ρ := min (min (P 1 - (G.origin 1 + (j : ℝ) * G.ΔY))
    ((G.origin 1 + ((j : ℝ) + 1) * G.ΔY) - P 1)) G.ΔX
  have hρ : 0 < ρ := lt_min (lt_min (sub_pos.mpr hy1) (sub_pos.mpr hy2)) G.hΔX
  refine mem_interior.mpr ⟨Metric.ball P ρ, fun Q hQ => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hρ⟩
  rw [Metric.mem_ball] at hQ
  have h0 := abs_lt.mp (lt_of_le_of_lt (abs_coord_sub_le_dist P Q 0) hQ)
  have h1 := abs_lt.mp (lt_of_le_of_lt (abs_coord_sub_le_dist P Q 1) hQ)
  have hr1 : ρ ≤ P 1 - (G.origin 1 + (j : ℝ) * G.ΔY) := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr2 : ρ ≤ G.origin 1 + ((j : ℝ) + 1) * G.ΔY - P 1 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hr3 : ρ ≤ G.ΔX := min_le_right _ _
  rcases le_total (Q 0) (P 0) with hle | hge
  · refine intClosedCell_subset_unsafeUnion hL ⟨?_, ?_, by linarith, by linarith⟩ <;>
      simp only [Int.cast_sub, Int.cast_one] <;> linarith
  · exact intClosedCell_subset_unsafeUnion hR ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma not_both_unsafe_horiz_edge {G : DiscreteDTM} {L : Fin G.M → Fin G.N → ℝ}
    {P : EuclideanSpace ℝ (Fin 2)} {i j : ℤ} (hnot : P ∉ interior (G.unsafeUnion L))
    (hy : P 1 = G.origin 1 + (j : ℝ) * G.ΔY)
    (hx1 : G.origin 0 + (i : ℝ) * G.ΔX < P 0)
    (hx2 : P 0 < G.origin 0 + ((i : ℝ) + 1) * G.ΔX)
    (hB : G.cellIsUnsafe L i (j - 1)) (hT : G.cellIsUnsafe L i j) : False := by
  apply hnot
  set ρ := min (min (P 0 - (G.origin 0 + (i : ℝ) * G.ΔX))
    ((G.origin 0 + ((i : ℝ) + 1) * G.ΔX) - P 0)) G.ΔY
  have hρ : 0 < ρ := lt_min (lt_min (sub_pos.mpr hx1) (sub_pos.mpr hx2)) G.hΔY
  refine mem_interior.mpr ⟨Metric.ball P ρ, fun Q hQ => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hρ⟩
  rw [Metric.mem_ball] at hQ
  have h0 := abs_lt.mp (lt_of_le_of_lt (abs_coord_sub_le_dist P Q 0) hQ)
  have h1 := abs_lt.mp (lt_of_le_of_lt (abs_coord_sub_le_dist P Q 1) hQ)
  have hr1 : ρ ≤ P 0 - (G.origin 0 + (i : ℝ) * G.ΔX) := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr2 : ρ ≤ G.origin 0 + ((i : ℝ) + 1) * G.ΔX - P 0 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hr3 : ρ ≤ G.ΔY := min_le_right _ _
  rcases le_total (Q 1) (P 1) with hle | hge
  · refine intClosedCell_subset_unsafeUnion hB ⟨by linarith, by linarith, ?_, ?_⟩ <;>
      simp only [Int.cast_sub, Int.cast_one] <;> linarith
  · exact intClosedCell_subset_unsafeUnion hT ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma ball_gridPoint_mem_unsafeUnion_iff (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ)
    (m : Fin G.M) (n : Fin G.N) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (G.gridPoint m n) (min G.ΔX G.ΔY / 2)) :
    x ∈ G.unsafeUnion L ↔
      (G.cellIsUnsafe L ((m.1 : ℤ) - 1) ((n.1 : ℤ) - 1) ∧
        x 0 ≤ G.gridPoint m n 0 ∧ x 1 ≤ G.gridPoint m n 1) ∨
      (G.cellIsUnsafe L (m.1 : ℤ) ((n.1 : ℤ) - 1) ∧
        G.gridPoint m n 0 ≤ x 0 ∧ x 1 ≤ G.gridPoint m n 1) ∨
      (G.cellIsUnsafe L ((m.1 : ℤ) - 1) (n.1 : ℤ) ∧
        x 0 ≤ G.gridPoint m n 0 ∧ G.gridPoint m n 1 ≤ x 1) ∨
      (G.cellIsUnsafe L (m.1 : ℤ) (n.1 : ℤ) ∧
        G.gridPoint m n 0 ≤ x 0 ∧ G.gridPoint m n 1 ≤ x 1) := by
  have hΔX := G.hΔX; have hΔY := G.hΔY
  rw [Metric.mem_ball] at hx
  have h0 := abs_lt.mp (lt_of_le_of_lt (abs_coord_sub_le_dist _ _ 0)
    (lt_of_lt_of_le hx (by linarith [min_le_left G.ΔX G.ΔY] : min G.ΔX G.ΔY / 2 ≤ G.ΔX)))
  have h1 := abs_lt.mp (lt_of_le_of_lt (abs_coord_sub_le_dist _ _ 1)
    (lt_of_lt_of_le hx (by linarith [min_le_right G.ΔX G.ΔY] : min G.ΔX G.ΔY / 2 ≤ G.ΔY)))
  rw [G.gridPoint_zero] at h0; rw [G.gridPoint_one] at h1
  constructor
  · intro hu
    rw [G.mem_unsafeUnion_iff] at hu
    obtain ⟨c, hunsafe, hxc⟩ := hu
    rw [G.mem_cellSquare_iff] at hxc
    have hci := int_mem_pair_of_ball_closed (m := (m.1 : ℤ)) (k := (c.1.1.1 : ℤ)) hΔX
      (by simp only [Int.cast_natCast]; exact h0.1) (by simp only [Int.cast_natCast]; exact h0.2)
      (by simp only [Int.cast_natCast]; exact hxc.1)
      (by simp only [Int.cast_natCast]; exact hxc.2.1)
    have hcj := int_mem_pair_of_ball_closed (m := (n.1 : ℤ)) (k := (c.1.2.1 : ℤ)) hΔY
      (by simp only [Int.cast_natCast]; exact h1.1) (by simp only [Int.cast_natCast]; exact h1.2)
      (by simp only [Int.cast_natCast]; exact hxc.2.2.1)
      (by simp only [Int.cast_natCast]; exact hxc.2.2.2)
    rcases hci with hci | hci <;> rcases hcj with hcj | hcj
    · have hiR : (c.1.1 : ℝ) = (m.1 : ℝ) - 1 := by exact_mod_cast hci
      have hjR : (c.1.2 : ℝ) = (n.1 : ℝ) - 1 := by exact_mod_cast hcj
      rw [hiR, hjR] at hxc
      exact Or.inl ⟨⟨c, hci, hcj, hunsafe⟩,
        by rw [G.gridPoint_zero]; linarith [hxc.2.1], by rw [G.gridPoint_one]; linarith [hxc.2.2.2]⟩
    · have hiR : (c.1.1 : ℝ) = (m.1 : ℝ) - 1 := by exact_mod_cast hci
      have hjR : (c.1.2 : ℝ) = (n.1 : ℝ) := by exact_mod_cast hcj
      rw [hiR, hjR] at hxc
      exact Or.inr (Or.inr (Or.inl ⟨⟨c, hci, hcj, hunsafe⟩,
        by rw [G.gridPoint_zero]; linarith [hxc.2.1],
        by rw [G.gridPoint_one]; linarith [hxc.2.2.1]⟩))
    · have hiR : (c.1.1 : ℝ) = (m.1 : ℝ) := by exact_mod_cast hci
      have hjR : (c.1.2 : ℝ) = (n.1 : ℝ) - 1 := by exact_mod_cast hcj
      rw [hiR, hjR] at hxc
      exact Or.inr (Or.inl ⟨⟨c, hci, hcj, hunsafe⟩,
        by rw [G.gridPoint_zero]; linarith [hxc.1], by rw [G.gridPoint_one]; linarith [hxc.2.2.2]⟩)
    · have hiR : (c.1.1 : ℝ) = (m.1 : ℝ) := by exact_mod_cast hci
      have hjR : (c.1.2 : ℝ) = (n.1 : ℝ) := by exact_mod_cast hcj
      rw [hiR, hjR] at hxc
      exact Or.inr (Or.inr (Or.inr ⟨⟨c, hci, hcj, hunsafe⟩,
        by rw [G.gridPoint_zero]; linarith [hxc.1], by rw [G.gridPoint_one]; linarith [hxc.2.2.1]⟩))
  · rw [G.gridPoint_zero, G.gridPoint_one]
    rintro (⟨hu, hx0, hx1⟩ | ⟨hu, hx0, hx1⟩ | ⟨hu, hx0, hx1⟩ | ⟨hu, hx0, hx1⟩) <;>
      refine intClosedCell_subset_unsafeUnion hu ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Int.cast_sub, Int.cast_one, Int.cast_natCast] <;> linarith

private lemma ball_inter_interior_eq {q : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (h : Metric.ball q r ∩ A = Metric.ball q r ∩ B) :
    Metric.ball q r ∩ interior A = Metric.ball q r ∩ interior B := by
  calc Metric.ball q r ∩ interior A
      = interior (Metric.ball q r) ∩ interior A := by rw [Metric.isOpen_ball.interior_eq]
    _ = interior (Metric.ball q r ∩ A) := (interior_inter ..).symm
    _ = interior (Metric.ball q r ∩ B) := by rw [h]
    _ = interior (Metric.ball q r) ∩ interior B := interior_inter ..
    _ = Metric.ball q r ∩ interior B := by rw [Metric.isOpen_ball.interior_eq]

private lemma interior_quadrant (q : EuclideanSpace ℝ (Fin 2)) (s₀ s₁ : ℝ)
    (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) :
    interior {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ s₀ * (x 0 - q 0) ∧ 0 ≤ s₁ * (x 1 - q 1)} =
      {x | 0 < s₀ * (x 0 - q 0) ∧ 0 < s₁ * (x 1 - q 1)} := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => s₀ * (x 0 - q 0)) :=
    continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).sub continuous_const)
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => s₁ * (x 1 - q 1)) :=
    continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).sub continuous_const)
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hax : |s₀| = 1 := by nlinarith [sq_abs s₀, abs_nonneg s₀]
    have hay : |s₁| = 1 := by nlinarith [sq_abs s₁, abs_nonneg s₁]
    have hx0 : mkPt (x 0 + -(ρ / 2) * s₀) (x 1) ∈ Metric.ball x ρ := by
      rw [Metric.mem_ball]
      have hle : dist (mkPt (x 0 + -(ρ / 2) * s₀) (x 1)) x ≤ ρ / 2 := by
        simpa [abs_mul, abs_neg, abs_of_pos (half_pos hρ), hax] using
          dist_mkPt_add_le x (-(ρ / 2) * s₀) 0
      linarith
    have hx1 : mkPt (x 0) (x 1 + -(ρ / 2) * s₁) ∈ Metric.ball x ρ := by
      rw [Metric.mem_ball]
      have hle : dist (mkPt (x 0) (x 1 + -(ρ / 2) * s₁)) x ≤ ρ / 2 := by
        simpa [abs_mul, abs_neg, abs_of_pos (half_pos hρ), hay] using
          dist_mkPt_add_le x 0 (-(ρ / 2) * s₁)
      linarith
    have h0 : 0 ≤ s₀ * (x 0 + -(ρ / 2) * s₀ - q 0) := (hball hx0).1
    have h1 : 0 ≤ s₁ * (x 1 + -(ρ / 2) * s₁ - q 1) := (hball hx1).2
    exact ⟨by nlinarith, by nlinarith⟩
  · exact interior_maximal (fun _ hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
      ((isOpen_lt continuous_const hc0).inter (isOpen_lt continuous_const hc1))

private lemma interior_halfspace (q : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) (s : ℝ)
    (hs : s ^ 2 = 1) :
    interior {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ s * (x k - q k)} =
      {x | 0 < s * (x k - q k)} := by
  have hck : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => s * (x k - q k)) :=
    continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) k).sub continuous_const)
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have has : |s| = 1 := by nlinarith [sq_abs s, abs_nonneg s]
    fin_cases k
    · have hpt : mkPt (x 0 + -(ρ / 2) * s) (x 1) ∈ Metric.ball x ρ := by
        rw [Metric.mem_ball]
        have hle : dist (mkPt (x 0 + -(ρ / 2) * s) (x 1)) x ≤ ρ / 2 := by
          simpa [abs_mul, abs_neg, abs_of_pos (half_pos hρ), has] using
            dist_mkPt_add_le x (-(ρ / 2) * s) 0
        linarith
      have h0 : 0 ≤ s * (x 0 + -(ρ / 2) * s - q 0) := hball hpt
      change 0 < s * (x 0 - q 0); nlinarith
    · have hpt : mkPt (x 0) (x 1 + -(ρ / 2) * s) ∈ Metric.ball x ρ := by
        rw [Metric.mem_ball]
        have hle : dist (mkPt (x 0) (x 1 + -(ρ / 2) * s)) x ≤ ρ / 2 := by
          simpa [abs_mul, abs_neg, abs_of_pos (half_pos hρ), has] using
            dist_mkPt_add_le x 0 (-(ρ / 2) * s)
        linarith
      have h1 : 0 ≤ s * (x 1 + -(ρ / 2) * s - q 1) := hball hpt
      change 0 < s * (x 1 - q 1); nlinarith
  · exact interior_maximal (fun _ hx => le_of_lt (show 0 < s * (_ - q k) from hx))
      (isOpen_lt continuous_const hck)

private lemma interior_three_quadrants (q : EuclideanSpace ℝ (Fin 2)) (s₀ s₁ : ℝ)
    (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) :
    interior {x : EuclideanSpace ℝ (Fin 2) | s₀ * (x 0 - q 0) ≤ 0 ∨ s₁ * (x 1 - q 1) ≤ 0} =
      {x | s₀ * (x 0 - q 0) < 0 ∨ s₁ * (x 1 - q 1) < 0} := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => s₀ * (x 0 - q 0)) :=
    continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).sub continuous_const)
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => s₁ * (x 1 - q 1)) :=
    continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).sub continuous_const)
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hax : |s₀| = 1 := by nlinarith [sq_abs s₀, abs_nonneg s₀]
    have hay : |s₁| = 1 := by nlinarith [sq_abs s₁, abs_nonneg s₁]
    have hpt : mkPt (x 0 + (ρ / 4) * s₀) (x 1 + (ρ / 4) * s₁) ∈ Metric.ball x ρ := by
      rw [Metric.mem_ball]
      have hle := dist_mkPt_add_le x ((ρ / 4) * s₀) ((ρ / 4) * s₁)
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < ρ / 4), hax, hay, mul_one] at hle
      linarith
    rcases hball hpt with h0 | h1
    · have h0' : s₀ * (x 0 + (ρ / 4) * s₀ - q 0) ≤ 0 := h0; exact Or.inl (by nlinarith)
    · have h1' : s₁ * (x 1 + (ρ / 4) * s₁ - q 1) ≤ 0 := h1; exact Or.inr (by nlinarith)
  · exact interior_maximal (fun _ hx => hx.elim (Or.inl ∘ le_of_lt) (Or.inr ∘ le_of_lt))
      ((isOpen_lt hc0 continuous_const).union (isOpen_lt hc1 continuous_const))

private lemma convex_coord_halfspace (q : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) (s : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | s * (x k - q k) ≤ 0} := by
  intro x hx y hy a b ha hb hab
  have hx' : s * (x k - q k) ≤ 0 := hx; have hy' : s * (y k - q k) ≤ 0 := hy
  change s * ((a • x + b • y) k - q k) ≤ 0
  have hlin : s * ((a • x + b • y) k - q k) =
      a * (s * (x k - q k)) + b * (s * (y k - q k)) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination s * q k * hab
  rw [hlin]; nlinarith

private lemma local_corner_one_unsafe {G : DiscreteDTM} {L : Fin G.M → Fin G.N → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {r s₀ s₁ : ℝ} (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1)
    (hEq : Metric.ball q r ∩ G.unsafeUnion L =
      Metric.ball q r ∩ {x | 0 ≤ s₀ * (x 0 - q 0) ∧ 0 ≤ s₁ * (x 1 - q 1)}) :
    ∃ n₁ n₂ : EuclideanSpace ℝ (Fin 2),
      Metric.ball q r ∩ (G.safeSquaresFree L)ᶜ =
        Metric.ball q r ∩ {x | 0 < inner ℝ n₁ (x - q) ∧ 0 < inner ℝ n₂ (x - q)} := by
  have hint := ball_inter_interior_eq hEq
  rw [interior_quadrant q s₀ s₁ hs₀ hs₁] at hint
  refine ⟨mkPt s₀ 0, mkPt 0 s₁, ?_⟩
  rw [G.safeSquaresFree_def, compl_compl, G.safeSquaresObst_def, hint]
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, inner_mkPt_zero, inner_mkPt_one,
    PiLp.sub_apply]

private lemma local_corner_two_adj {G : DiscreteDTM} {L : Fin G.M → Fin G.N → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {r s : ℝ} {k : Fin 2} (hs : s ^ 2 = 1)
    (hEq : Metric.ball q r ∩ G.unsafeUnion L =
      Metric.ball q r ∩ {x | 0 ≤ s * (x k - q k)}) :
    Convex ℝ (Metric.ball q r ∩ G.safeSquaresFree L) := by
  have hint := ball_inter_interior_eq hEq
  rw [interior_halfspace q k s hs] at hint
  have hfree : Metric.ball q r ∩ G.safeSquaresFree L =
      Metric.ball q r ∩ {x | s * (x k - q k) ≤ 0} := by
    ext x
    have hiff := Set.ext_iff.mp hint x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hiff ⊢
    rw [G.safeSquaresFree_def, G.safeSquaresObst_def, Set.mem_compl_iff]
    exact ⟨fun ⟨hx, hnot⟩ => ⟨hx, le_of_not_gt fun hgt => hnot (hiff.mpr ⟨hx, hgt⟩).2⟩,
      fun ⟨hx, hle⟩ => ⟨hx, fun hmem => not_lt_of_ge hle (hiff.mp ⟨hx, hmem⟩).2⟩⟩
  rw [hfree]
  exact (convex_ball q r).inter (convex_coord_halfspace q k s)

private lemma local_corner_three_unsafe {G : DiscreteDTM} {L : Fin G.M → Fin G.N → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {r s₀ s₁ : ℝ} (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1)
    (hEq : Metric.ball q r ∩ G.unsafeUnion L =
      Metric.ball q r ∩ {x | s₀ * (x 0 - q 0) ≤ 0 ∨ s₁ * (x 1 - q 1) ≤ 0}) :
    Convex ℝ (Metric.ball q r ∩ G.safeSquaresFree L) := by
  have hint := ball_inter_interior_eq hEq
  rw [interior_three_quadrants q s₀ s₁ hs₀ hs₁] at hint
  have hfree : Metric.ball q r ∩ G.safeSquaresFree L =
      (Metric.ball q r ∩ {x | (-s₀) * (x 0 - q 0) ≤ 0}) ∩
        {x | (-s₁) * (x 1 - q 1) ≤ 0} := by
    ext x
    have hiff := Set.ext_iff.mp hint x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, neg_mul, neg_nonpos] at hiff ⊢
    rw [G.safeSquaresFree_def, G.safeSquaresObst_def, Set.mem_compl_iff]
    refine ⟨fun ⟨hx, hnot⟩ => ⟨⟨hx, le_of_not_gt fun h0 => hnot (hiff.mpr ⟨hx, Or.inl h0⟩).2⟩,
        le_of_not_gt fun h1 => hnot (hiff.mpr ⟨hx, Or.inr h1⟩).2⟩,
      fun ⟨⟨hx, h0⟩, h1⟩ => ⟨hx, fun hmem => ?_⟩⟩
    rcases (hiff.mp ⟨hx, hmem⟩).2 with hlt | hlt
    · exact not_lt_of_ge h0 hlt
    · exact not_lt_of_ge h1 hlt
  rw [hfree]
  exact ((convex_ball q r).inter (convex_coord_halfspace q 0 (-s₀))).inter
    (convex_coord_halfspace q 1 (-s₁))

/-! ### 3. Non-Pinched Polygonal Regularity of Safe Squares -/

private lemma safeSquares_boundary_segs (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) :
    ∃ segs : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      frontier (G.safeSquaresFree L) = ⋃ s ∈ segs, segment ℝ s.1 s.2 := by
  classical
  let hCand : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (Finset.univ : Finset (Fin G.M × Fin G.N)).image
      (fun p => (gridPtInt G (p.1.1 : ℤ) (p.2.1 : ℤ), gridPtInt G ((p.1.1 : ℤ) + 1) (p.2.1 : ℤ)))
  let vCand : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (Finset.univ : Finset (Fin G.M × Fin G.N)).image
      (fun p => (gridPtInt G (p.1.1 : ℤ) (p.2.1 : ℤ), gridPtInt G (p.1.1 : ℤ) ((p.2.1 : ℤ) + 1)))
  let segs := (hCand ∪ vCand).filter (fun s => segment ℝ s.1 s.2 ⊆ frontier (G.unsafeUnion L))
  have hmem_h : ∀ (m' : Fin G.M) (n' : Fin G.N) {P : EuclideanSpace ℝ (Fin 2)},
      segment ℝ (gridPtInt G (m'.1 : ℤ) (n'.1 : ℤ))
        (gridPtInt G ((m'.1 : ℤ) + 1) (n'.1 : ℤ)) ⊆ frontier (G.unsafeUnion L) →
      P ∈ segment ℝ (gridPtInt G (m'.1 : ℤ) (n'.1 : ℤ))
        (gridPtInt G ((m'.1 : ℤ) + 1) (n'.1 : ℤ)) →
      P ∈ ⋃ s ∈ segs, segment ℝ s.1 s.2 := fun m' n' _ hsub hP_seg =>
    Set.mem_iUnion₂.mpr ⟨(gridPtInt G (m'.1 : ℤ) (n'.1 : ℤ),
        gridPtInt G ((m'.1 : ℤ) + 1) (n'.1 : ℤ)),
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(m', n'), Finset.mem_univ _, rfl⟩), hsub⟩, hP_seg⟩
  have hmem_v : ∀ (m' : Fin G.M) (n' : Fin G.N) {P : EuclideanSpace ℝ (Fin 2)},
      segment ℝ (gridPtInt G (m'.1 : ℤ) (n'.1 : ℤ))
        (gridPtInt G (m'.1 : ℤ) ((n'.1 : ℤ) + 1)) ⊆ frontier (G.unsafeUnion L) →
      P ∈ segment ℝ (gridPtInt G (m'.1 : ℤ) (n'.1 : ℤ))
        (gridPtInt G (m'.1 : ℤ) ((n'.1 : ℤ) + 1)) →
      P ∈ ⋃ s ∈ segs, segment ℝ s.1 s.2 := fun m' n' _ hsub hP_seg =>
    Set.mem_iUnion₂.mpr ⟨(gridPtInt G (m'.1 : ℤ) (n'.1 : ℤ),
        gridPtInt G (m'.1 : ℤ) ((n'.1 : ℤ) + 1)),
      Finset.mem_filter.mpr ⟨Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(m', n'), Finset.mem_univ _, rfl⟩), hsub⟩, hP_seg⟩
  refine ⟨segs, ?_⟩
  rw [G.frontier_safeSquaresFree_eq_frontier_unsafeUnion]
  apply Set.Subset.antisymm
  · intro P hP_fr
    have hP_u : P ∈ G.unsafeUnion L := by
      rw [frontier, (G.isClosed_unsafeUnion L).closure_eq] at hP_fr; exact hP_fr.1
    have hP_not_int : P ∉ interior (G.unsafeUnion L) := hP_fr.2
    by_cases hG : P ∈ G.gridPointsFinset
    · obtain ⟨m, n, rfl⟩ := (G.mem_gridPointsFinset_iff P).mp hG
      set r := min G.ΔX G.ΔY / 2
      have hr : 0 < r := half_pos (lt_min G.hΔX G.hΔY)
      have hne_all_false :
          G.cellIsUnsafe L ((m.1 : ℤ) - 1) ((n.1 : ℤ) - 1) ∨
          G.cellIsUnsafe L (m.1 : ℤ) ((n.1 : ℤ) - 1) ∨
          G.cellIsUnsafe L ((m.1 : ℤ) - 1) (n.1 : ℤ) ∨
          G.cellIsUnsafe L (m.1 : ℤ) (n.1 : ℤ) := by
        rcases (ball_gridPoint_mem_unsafeUnion_iff G L m n (Metric.mem_ball_self hr)).mp hP_u with
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      have hnot_all_true : ¬ (G.cellIsUnsafe L ((m.1 : ℤ) - 1) ((n.1 : ℤ) - 1) ∧
          G.cellIsUnsafe L (m.1 : ℤ) ((n.1 : ℤ) - 1) ∧
          G.cellIsUnsafe L ((m.1 : ℤ) - 1) (n.1 : ℤ) ∧
          G.cellIsUnsafe L (m.1 : ℤ) (n.1 : ℤ)) := by
        rintro ⟨hSW, hSE, hNW, hNE⟩
        apply hP_not_int
        refine mem_interior.mpr ⟨Metric.ball (G.gridPoint m n) r, fun x hx => ?_,
          Metric.isOpen_ball, Metric.mem_ball_self hr⟩
        rw [ball_gridPoint_mem_unsafeUnion_iff G L m n hx]
        rcases le_total (x 0) (G.gridPoint m n 0) with hx0 | hx0 <;>
          rcases le_total (x 1) (G.gridPoint m n 1) with hx1 | hx1
        · exact Or.inl ⟨hSW, hx0, hx1⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hNW, hx0, hx1⟩))
        · exact Or.inr (Or.inl ⟨hSE, hx0, hx1⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hNE, hx0, hx1⟩))
      by_cases hSW : G.cellIsUnsafe L ((m.1 : ℤ) - 1) ((n.1 : ℤ) - 1)
      · have hm_pos : 0 < m.1 := by obtain ⟨c, hi, _, _⟩ := hSW; omega
        have hn_pos : 0 < n.1 := by obtain ⟨c, _, hj, _⟩ := hSW; omega
        by_cases hSE : G.cellIsUnsafe L (m.1 : ℤ) ((n.1 : ℤ) - 1)
        · by_cases hNW : G.cellIsUnsafe L ((m.1 : ℤ) - 1) (n.1 : ℤ)
          · have hNE : ¬ G.cellIsUnsafe L (m.1 : ℤ) (n.1 : ℤ) :=
              fun hNE => hnot_all_true ⟨hSW, hSE, hNW, hNE⟩
            exact hmem_h m n (hSeg_subset_frontier_of_xor (Or.inl ⟨hSE, hNE⟩))
              (by rw [← gridPtInt_fin]; exact left_mem_segment ℝ _ _)
          · let m' : Fin G.M := ⟨m.1 - 1, by have := m.isLt; omega⟩
            have hm' : (m'.1 : ℤ) = (m.1 : ℤ) - 1 := by dsimp [m']; omega
            exact hmem_h m' n
              (hSeg_subset_frontier_of_xor (Or.inl ⟨hm'.symm ▸ hSW, hm'.symm ▸ hNW⟩))
              (by rw [← gridPtInt_fin, show (m'.1 : ℤ) + 1 = (m.1 : ℤ) by omega]
                  exact right_mem_segment ℝ _ _)
        · let n' : Fin G.N := ⟨n.1 - 1, by have := n.isLt; omega⟩
          have hn' : (n'.1 : ℤ) = (n.1 : ℤ) - 1 := by dsimp [n']; omega
          exact hmem_v m n' (vSeg_subset_frontier_of_xor (Or.inl ⟨hn'.symm ▸ hSW, hn'.symm ▸ hSE⟩))
            (by rw [← gridPtInt_fin, show (n'.1 : ℤ) + 1 = (n.1 : ℤ) by omega]
                exact right_mem_segment ℝ _ _)
      · by_cases hSE : G.cellIsUnsafe L (m.1 : ℤ) ((n.1 : ℤ) - 1)
        · have hn_pos : 0 < n.1 := by obtain ⟨c, _, hj, _⟩ := hSE; omega
          let n' : Fin G.N := ⟨n.1 - 1, by have := n.isLt; omega⟩
          have hn' : (n'.1 : ℤ) = (n.1 : ℤ) - 1 := by dsimp [n']; omega
          exact hmem_v m n' (vSeg_subset_frontier_of_xor (Or.inr ⟨hn'.symm ▸ hSE, hn'.symm ▸ hSW⟩))
            (by rw [← gridPtInt_fin, show (n'.1 : ℤ) + 1 = (n.1 : ℤ) by omega]
                exact right_mem_segment ℝ _ _)
        · by_cases hNW : G.cellIsUnsafe L ((m.1 : ℤ) - 1) (n.1 : ℤ)
          · have hm_pos : 0 < m.1 := by obtain ⟨c, hi, _, _⟩ := hNW; omega
            let m' : Fin G.M := ⟨m.1 - 1, by have := m.isLt; omega⟩
            have hm' : (m'.1 : ℤ) = (m.1 : ℤ) - 1 := by dsimp [m']; omega
            exact hmem_h m' n
              (hSeg_subset_frontier_of_xor (Or.inr ⟨hm'.symm ▸ hNW, hm'.symm ▸ hSW⟩))
              (by rw [← gridPtInt_fin, show (m'.1 : ℤ) + 1 = (m.1 : ℤ) by omega]
                  exact right_mem_segment ℝ _ _)
          · have hNE : G.cellIsUnsafe L (m.1 : ℤ) (n.1 : ℤ) := by
              rcases hne_all_false with h | h | h | h
              · exact (hSW h).elim
              · exact (hSE h).elim
              · exact (hNW h).elim
              · exact h
            exact hmem_h m n (hSeg_subset_frontier_of_xor (Or.inr ⟨hNE, hSE⟩))
              (by rw [← gridPtInt_fin]; exact left_mem_segment ℝ _ _)
    · rw [G.mem_unsafeUnion_iff] at hP_u
      obtain ⟨c, hc_unsafe, hPc⟩ := hP_u
      rw [G.mem_cellSquare_iff] at hPc
      have hcu : G.cellIsUnsafe L (c.1.1.1 : ℤ) (c.1.2.1 : ℤ) := ⟨c, rfl, rfl, hc_unsafe⟩
      have hnot_grid : ∀ (m : Fin G.M) (n : Fin G.N),
          ¬ (P 0 = G.origin 0 + (m : ℝ) * G.ΔX ∧ P 1 = G.origin 1 + (n : ℝ) * G.ΔY) := by
        rintro m n ⟨h0, h1⟩; apply hG; rw [G.mem_gridPointsFinset_iff]
        exact ⟨m, n, by ext k; fin_cases k <;> simp [G.gridPoint_zero, G.gridPoint_one, h0, h1]⟩
      by_cases hxL : P 0 = G.origin 0 + (c.1.1 : ℝ) * G.ΔX
      · have hy_lo : G.origin 1 + (c.1.2 : ℝ) * G.ΔY < P 1 :=
          lt_of_le_of_ne hPc.2.2.1 fun hEq => hnot_grid c.1.1 c.1.2 ⟨hxL, hEq.symm⟩
        have hy_hi : P 1 < G.origin 1 + ((c.1.2 : ℝ) + 1) * G.ΔY :=
          lt_of_le_of_ne hPc.2.2.2 fun hEq => hnot_grid c.1.1 ⟨c.1.2.1 + 1, c.2.2⟩
            ⟨hxL, by simpa [Nat.cast_add, Nat.cast_one] using hEq⟩
        have hnotL : ¬ G.cellIsUnsafe L ((c.1.1.1 : ℤ) - 1) (c.1.2.1 : ℤ) := fun hL =>
          not_both_unsafe_vert_edge hP_not_int (by simpa using hxL) (by simpa using hy_lo)
            (by simpa using hy_hi) hL hcu
        exact hmem_v c.1.1 c.1.2 (vSeg_subset_frontier_of_xor (Or.inr ⟨hcu, hnotL⟩))
          ((mem_vSeg_iff G _ _ P).mpr
            (by simp only [Int.cast_natCast]; exact ⟨hxL, hPc.2.2.1, hPc.2.2.2⟩))
      · by_cases hxR : P 0 = G.origin 0 + ((c.1.1 : ℝ) + 1) * G.ΔX
        · let mR : Fin G.M := ⟨c.1.1.1 + 1, c.2.1⟩
          have hxR' : P 0 = G.origin 0 + (mR.1 : ℝ) * G.ΔX := by
            simpa [mR, Nat.cast_add, Nat.cast_one] using hxR
          have hy_lo : G.origin 1 + (c.1.2 : ℝ) * G.ΔY < P 1 :=
            lt_of_le_of_ne hPc.2.2.1 fun hEq => hnot_grid mR c.1.2 ⟨hxR', hEq.symm⟩
          have hy_hi : P 1 < G.origin 1 + ((c.1.2 : ℝ) + 1) * G.ΔY :=
            lt_of_le_of_ne hPc.2.2.2 fun hEq => hnot_grid mR ⟨c.1.2.1 + 1, c.2.2⟩
              ⟨hxR', by simpa [Nat.cast_add, Nat.cast_one] using hEq⟩
          have hcu' : G.cellIsUnsafe L ((mR.1 : ℤ) - 1) (c.1.2.1 : ℤ) := by
            rwa [show (mR.1 : ℤ) - 1 = (c.1.1.1 : ℤ) by dsimp [mR]; omega]
          have hnotR : ¬ G.cellIsUnsafe L (mR.1 : ℤ) (c.1.2.1 : ℤ) := fun hR =>
            not_both_unsafe_vert_edge hP_not_int (by simpa using hxR') (by simpa using hy_lo)
              (by simpa using hy_hi) hcu' hR
          exact hmem_v mR c.1.2 (vSeg_subset_frontier_of_xor (Or.inl ⟨hcu', hnotR⟩))
            ((mem_vSeg_iff G _ _ P).mpr
              (by simp only [Int.cast_natCast]; exact ⟨hxR', hPc.2.2.1, hPc.2.2.2⟩))
        · have hx_lo : G.origin 0 + (c.1.1 : ℝ) * G.ΔX < P 0 := lt_of_le_of_ne hPc.1 (Ne.symm hxL)
          have hx_hi : P 0 < G.origin 0 + ((c.1.1 : ℝ) + 1) * G.ΔX := lt_of_le_of_ne hPc.2.1 hxR
          by_cases hyB : P 1 = G.origin 1 + (c.1.2 : ℝ) * G.ΔY
          · have hnotB : ¬ G.cellIsUnsafe L (c.1.1.1 : ℤ) ((c.1.2.1 : ℤ) - 1) := fun hB =>
              not_both_unsafe_horiz_edge hP_not_int (by simpa using hyB) (by simpa using hx_lo)
                (by simpa using hx_hi) hB hcu
            exact hmem_h c.1.1 c.1.2 (hSeg_subset_frontier_of_xor (Or.inr ⟨hcu, hnotB⟩))
              ((mem_hSeg_iff G _ _ P).mpr
                (by simp only [Int.cast_natCast]; exact ⟨hPc.1, hPc.2.1, hyB⟩))
          · have hyT : P 1 = G.origin 1 + ((c.1.2 : ℝ) + 1) * G.ΔY := by
              by_contra hno
              exact hP_not_int (G.safeSquaresObst_def L ▸
                G.interior_cellSquare_subset_safeSquaresObst L hc_unsafe
                (by rw [G.interior_cellSquare]; exact ⟨hx_lo, hx_hi,
                  lt_of_le_of_ne hPc.2.2.1 (Ne.symm hyB), lt_of_le_of_ne hPc.2.2.2 hno⟩))
            let nT : Fin G.N := ⟨c.1.2.1 + 1, c.2.2⟩
            have hyT' : P 1 = G.origin 1 + (nT.1 : ℝ) * G.ΔY := by
              simpa [nT, Nat.cast_add, Nat.cast_one] using hyT
            have hcu' : G.cellIsUnsafe L (c.1.1.1 : ℤ) ((nT.1 : ℤ) - 1) := by
              rwa [show (nT.1 : ℤ) - 1 = (c.1.2.1 : ℤ) by dsimp [nT]; omega]
            have hnotT : ¬ G.cellIsUnsafe L (c.1.1.1 : ℤ) (nT.1 : ℤ) := fun hT =>
              not_both_unsafe_horiz_edge hP_not_int (by simpa using hyT') (by simpa using hx_lo)
                (by simpa using hx_hi) hcu' hT
            exact hmem_h c.1.1 nT (hSeg_subset_frontier_of_xor (Or.inl ⟨hcu', hnotT⟩))
              ((mem_hSeg_iff G _ _ P).mpr
                (by simp only [Int.cast_natCast]; exact ⟨hPc.1, hPc.2.1, hyT'⟩))
  · intro P hP
    obtain ⟨s, hs, hPs⟩ := Set.mem_iUnion₂.mp hP
    exact (Finset.mem_filter.mp hs).2 hPs

private lemma safeSquares_local_corner (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ)
    (hno : G.NoCheckerboardPinch L) (q : EuclideanSpace ℝ (Fin 2))
    (hq_fr : q ∈ frontier (G.safeSquaresFree L)) :
    (∃ r > 0, Convex ℝ (Metric.ball q r ∩ G.safeSquaresFree L)) ∨
    (∃ r > 0, ∃ n₁ n₂ : EuclideanSpace ℝ (Fin 2),
      Metric.ball q r ∩ (G.safeSquaresFree L)ᶜ =
        Metric.ball q r ∩ {x | 0 < inner ℝ n₁ (x - q) ∧ 0 < inner ℝ n₂ (x - q)}) := by
  by_cases hG : q ∈ G.gridPointsFinset
  · obtain ⟨m, n, rfl⟩ := (G.mem_gridPointsFinset_iff q).mp hG
    set q := G.gridPoint m n
    set r := min G.ΔX G.ΔY / 2
    have hr : 0 < r := half_pos (lt_min G.hΔX G.hΔY)
    have hq_fr_u : q ∈ frontier (G.unsafeUnion L) := by
      rwa [← G.frontier_safeSquaresFree_eq_frontier_unsafeUnion]
    have hq_u : q ∈ G.unsafeUnion L := by
      rw [frontier, (G.isClosed_unsafeUnion L).closure_eq] at hq_fr_u; exact hq_fr_u.1
    have hq_not_int : q ∉ interior (G.unsafeUnion L) := hq_fr_u.2
    have hball_u := fun {x} (hx : x ∈ Metric.ball q r) =>
      ball_gridPoint_mem_unsafeUnion_iff G L m n hx
    have hset : ∀ {S : Set (EuclideanSpace ℝ (Fin 2))},
        (∀ x, ((G.cellIsUnsafe L ((m.1 : ℤ) - 1) ((n.1 : ℤ) - 1) ∧ x 0 ≤ q 0 ∧ x 1 ≤ q 1) ∨
               (G.cellIsUnsafe L (m.1 : ℤ) ((n.1 : ℤ) - 1) ∧ q 0 ≤ x 0 ∧ x 1 ≤ q 1) ∨
               (G.cellIsUnsafe L ((m.1 : ℤ) - 1) (n.1 : ℤ) ∧ x 0 ≤ q 0 ∧ q 1 ≤ x 1) ∨
               (G.cellIsUnsafe L (m.1 : ℤ) (n.1 : ℤ) ∧ q 0 ≤ x 0 ∧ q 1 ≤ x 1)) ↔ x ∈ S) →
        Metric.ball q r ∩ G.unsafeUnion L = Metric.ball q r ∩ S := fun hiff => by
      ext x; exact and_congr_right fun hx => (hball_u hx).trans (hiff x)
    have hpinch := hno m n
    by_cases hSW : G.cellIsUnsafe L ((m.1 : ℤ) - 1) ((n.1 : ℤ) - 1) <;>
      by_cases hSE : G.cellIsUnsafe L (m.1 : ℤ) ((n.1 : ℤ) - 1) <;>
      by_cases hNW : G.cellIsUnsafe L ((m.1 : ℤ) - 1) (n.1 : ℤ) <;>
      by_cases hNE : G.cellIsUnsafe L (m.1 : ℤ) (n.1 : ℤ)
    · exfalso; apply hq_not_int
      refine mem_interior.mpr ⟨Metric.ball q r, fun x hx => ?_, Metric.isOpen_ball,
        Metric.mem_ball_self hr⟩
      rw [hball_u hx]
      rcases le_total (x 0) (q 0) with hx0 | hx0 <;> rcases le_total (x 1) (q 1) with hx1 | hx1
      · exact Or.inl ⟨hSW, hx0, hx1⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hNW, hx0, hx1⟩))
      · exact Or.inr (Or.inl ⟨hSE, hx0, hx1⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hNE, hx0, hx1⟩))
    · refine Or.inl ⟨r, hr, local_corner_three_unsafe (s₀ := 1) (s₁ := 1) (by norm_num)
        (by norm_num) (hset fun x => ?_)⟩
      simp only [hSW, hSE, hNW, hNE, true_and, false_and, or_false, Set.mem_ofPred_eq, one_mul]
      rcases le_total (x 0) (q 0) with hx0 | hx0 <;> rcases le_total (x 1) (q 1) with hx1 | hx1 <;>
        exact ⟨fun h => by
            rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> [left; right; left] <;> linarith,
          fun h => by rcases h with h | h <;>
            first | exact Or.inl ⟨by linarith, by linarith⟩
                  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
                  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩
    · refine Or.inl ⟨r, hr, local_corner_three_unsafe (s₀ := -1) (s₁ := 1) (by norm_num)
        (by norm_num) (hset fun x => ?_)⟩
      simp only [hSW, hSE, hNW, hNE, true_and, false_and, false_or, Set.mem_ofPred_eq]
      rcases le_total (x 0) (q 0) with hx0 | hx0 <;> rcases le_total (x 1) (q 1) with hx1 | hx1 <;>
        exact ⟨fun h => by
            rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> [right; left; left] <;> linarith,
          fun h => by rcases h with h | h <;>
            first | exact Or.inl ⟨by linarith, by linarith⟩
                  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
                  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩
    · refine Or.inl ⟨r, hr, local_corner_two_adj (k := 1) (s := -1) (by norm_num)
        (hset fun x => ?_)⟩
      simp only [hSW, hSE, hNW, hNE, true_and, false_and, or_false, Set.mem_ofPred_eq]
      rcases le_total (x 0) (q 0) with hx0 | hx0 <;>
        exact ⟨fun h => by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith,
          fun h => by first | exact Or.inl ⟨hx0, by linarith⟩ | exact Or.inr ⟨hx0, by linarith⟩⟩
    · refine Or.inl ⟨r, hr, local_corner_three_unsafe (s₀ := 1) (s₁ := -1) (by norm_num)
        (by norm_num) (hset fun x => ?_)⟩
      simp only [hSW, hSE, hNW, hNE, true_and, false_and, false_or, Set.mem_ofPred_eq]
      rcases le_total (x 0) (q 0) with hx0 | hx0 <;> rcases le_total (x 1) (q 1) with hx1 | hx1 <;>
        exact ⟨fun h => by
            rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> [left; left; right] <;> linarith,
          fun h => by rcases h with h | h <;>
            first | exact Or.inl ⟨by linarith, by linarith⟩
                  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
                  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩
    · refine Or.inl ⟨r, hr, local_corner_two_adj (k := 0) (s := -1) (by norm_num)
        (hset fun x => ?_)⟩
      simp only [hSW, hSE, hNW, hNE, true_and, false_and, false_or, or_false, Set.mem_ofPred_eq]
      rcases le_total (x 1) (q 1) with hx1 | hx1 <;>
        exact ⟨fun h => by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith,
          fun h => by first | exact Or.inl ⟨by linarith, hx1⟩ | exact Or.inr ⟨by linarith, hx1⟩⟩
    · exact (hpinch.1 ⟨hSW, hNE, hSE, hNW⟩).elim
    · refine Or.inr ⟨r, hr, local_corner_one_unsafe (s₀ := -1) (s₁ := -1) (by norm_num)
        (by norm_num) (hset fun x => ?_)⟩
      simp only [hSW, hSE, hNW, hNE, true_and, false_and, or_false, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩
    · refine Or.inl ⟨r, hr, local_corner_three_unsafe (s₀ := -1) (s₁ := -1) (by norm_num)
        (by norm_num) (hset fun x => ?_)⟩
      simp only [hSW, hSE, hNW, hNE, true_and, false_and, false_or, Set.mem_ofPred_eq]
      rcases le_total (x 0) (q 0) with hx0 | hx0 <;> rcases le_total (x 1) (q 1) with hx1 | hx1 <;>
        exact ⟨fun h => by
            rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> [left; right; left] <;> linarith,
          fun h => by rcases h with h | h <;>
            first | exact Or.inl ⟨by linarith, by linarith⟩
                  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
                  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩
    · exact (hpinch.2 ⟨hSE, hNW, hSW, hNE⟩).elim
    · refine Or.inl ⟨r, hr, local_corner_two_adj (k := 0) (s := 1) (by norm_num) (hset fun x => ?_)⟩
      simp only [hSW, hSE, hNW, hNE, true_and, false_and, false_or, Set.mem_ofPred_eq]
      rcases le_total (x 1) (q 1) with hx1 | hx1 <;>
        exact ⟨fun h => by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith,
          fun h => by first | exact Or.inl ⟨by linarith, hx1⟩ | exact Or.inr ⟨by linarith, hx1⟩⟩
    · refine Or.inr ⟨r, hr, local_corner_one_unsafe (s₀ := 1) (s₁ := -1) (by norm_num)
        (by norm_num) (hset fun x => ?_)⟩
      simp only [hSW, hSE, hNW, hNE, true_and, false_and, false_or, or_false, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩
    · refine Or.inl ⟨r, hr, local_corner_two_adj (k := 1) (s := 1) (by norm_num) (hset fun x => ?_)⟩
      simp only [hSW, hSE, hNW, hNE, true_and, false_and, false_or, Set.mem_ofPred_eq]
      rcases le_total (x 0) (q 0) with hx0 | hx0 <;>
        exact ⟨fun h => by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith,
          fun h => by first | exact Or.inl ⟨hx0, by linarith⟩ | exact Or.inr ⟨hx0, by linarith⟩⟩
    · refine Or.inr ⟨r, hr, local_corner_one_unsafe (s₀ := -1) (s₁ := 1) (by norm_num)
        (by norm_num) (hset fun x => ?_)⟩
      simp only [hSW, hSE, hNW, hNE, true_and, false_and, false_or, or_false, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩
    · refine Or.inr ⟨r, hr, local_corner_one_unsafe (s₀ := 1) (s₁ := 1) (by norm_num)
        (by norm_num) (hset fun x => ?_)⟩
      simp only [hSW, hSE, hNW, hNE, true_and, false_and, false_or, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩
    · exfalso
      rw [hball_u (Metric.mem_ball_self hr)] at hq_u
      simp only [hSW, hSE, hNW, hNE, false_and, or_self] at hq_u
  · have hpoly := G.safeSquares_hasPolygonalBoundary L
    rw [hasPolygonalBoundary_def] at hpoly
    obtain ⟨r, hr, ν, _, hsep⟩ := hpoly q hq_fr hG
    refine Or.inl ⟨r, hr, ?_⟩
    have hEq : Metric.ball q r ∩ G.safeSquaresFree L =
        Metric.ball q r ∩ {x | 0 ≤ inner ℝ ν (x - q)} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine and_congr_right fun hx => ?_
      obtain ⟨hpos, hneg, hzero⟩ := hsep x hx
      refine ⟨fun hfree => le_of_not_gt fun hlt => hneg hlt hfree, fun hge => ?_⟩
      rcases eq_or_lt_of_le hge with h0 | hgt
      · rw [← (G.isClosed_safeSquaresFree L).closure_eq]; exact (hzero h0.symm).1
      · exact interior_subset (hpos hgt)
    rw [hEq]
    refine (convex_ball q r).inter fun x hx y hy a b ha hb hab => ?_
    have hx' : 0 ≤ inner ℝ ν (x - q) := hx; have hy' : 0 ≤ inner ℝ ν (y - q) := hy
    change 0 ≤ inner ℝ ν ((a • x + b • y) - q)
    have hsub : (a • x + b • y) - q = a • (x - q) + b • (y - q) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]; nlinarith

/-- Under the no-checkerboard-pinch condition, the safe-squares free space is non-pinched
polygonal (Section III.C, Approach 2). -/
theorem DiscreteDTM.safeSquares_isNonPinchedPolygonal (G : DiscreteDTM)
    (L : Fin G.M → Fin G.N → ℝ) (hno : G.NoCheckerboardPinch L) :
    IsNonPinchedPolygonal (G.safeSquaresFree L) where
  isClosed := G.isClosed_safeSquaresFree L
  boundary_segs := safeSquares_boundary_segs G L
  local_corner := safeSquares_local_corner G L hno

/-- Boundary separation for non-pinched safe-squares free spaces: every point on the separation
boundary between the directly reachable set and the closure of the potentially reachable set lies
on the chord extension of a standard FTP. -/
theorem DiscreteDTM.safeSquares_boundary_separation (G : DiscreteDTM)
    (L : Fin G.M → Fin G.N → ℝ) (hno : G.NoCheckerboardPinch L)
    {P_A : EuclideanSpace ℝ (Fin 2)} (hPA : P_A ∈ G.safeSquaresFree L) :
    directlyReachableSet (G.safeSquaresFree L) P_A ∩
        closure (potentiallyReachableSet (G.safeSquaresFree L) P_A) ⊆
      ⋃ P_T ∈ {P | IsStandardFTP (G.safeSquaresFree L) P_A P},
        EuclideanGeometry.chordExtension (G.safeSquaresFree L) P_T P_A :=
  (G.safeSquares_isNonPinchedPolygonal L hno).boundary_separation hPA

/-! ### 4. Monotonicity of Safe-Squares Free Space Under Altitude and Position Shifts -/

/-- Pointwise monotonicity of the safe-squares free space with respect to the discrete local
obstacle matrix `L`. -/
theorem DiscreteDTM.safeSquaresFree_mono (G : DiscreteDTM)
    {L₁ L₂ : Fin G.M → Fin G.N → ℝ} (hle : ∀ m n, L₂ m n ≤ L₁ m n) :
    G.safeSquaresFree L₂ ⊆ G.safeSquaresFree L₁ := by
  have hu : G.unsafeUnion L₁ ⊆ G.unsafeUnion L₂ := by
    intro P hP
    rw [G.mem_unsafeUnion_iff] at hP ⊢
    obtain ⟨c, hunsafe, hPc⟩ := hP
    refine ⟨c, fun hsafe => hunsafe ?_, hPc⟩
    rw [G.isSafeCell_def] at hsafe ⊢
    exact ⟨le_trans hsafe.1 (hle _ _), le_trans hsafe.2.1 (hle _ _),
      le_trans hsafe.2.2.1 (hle _ _), le_trans hsafe.2.2.2 (hle _ _)⟩
  rw [G.safeSquaresFree_def, G.safeSquaresFree_def, G.safeSquaresObst_def, G.safeSquaresObst_def]
  exact Set.compl_subset_compl.mpr (interior_mono hu)

/-- Increasing NED coordinate `Z` (decreasing altitude) shrinks the safe-squares free space. -/
theorem DiscreteDTM.safeSquares_mono_alt (G : DiscreteDTM) (p : AircraftParams)
    (W P : EuclideanSpace ℝ (Fin 2)) {Z₁ Z₂ : ℝ} (hZ : Z₁ ≤ Z₂) :
    G.safeSquaresFree (G.discreteLO p W P Z₂) ⊆ G.safeSquaresFree (G.discreteLO p W P Z₁) :=
  G.safeSquaresFree_mono fun m n => by
    rw [G.discreteLO_def, G.discreteLO_def]
    linarith

/-- If `‖W‖ < p.V_max` and `p.aloManifold W (Q - P) ≤ d`, then the safe-squares free space from
`(Q, Z + d)` is contained in the safe-squares free space from `(P, Z)`. -/
theorem DiscreteDTM.safeSquares_subset_of_add (G : DiscreteDTM) (p : AircraftParams)
    {W : EuclideanSpace ℝ (Fin 2)} (hW : ‖W‖ < p.V_max)
    (P Q : EuclideanSpace ℝ (Fin 2)) {Z d : ℝ} (hd : p.aloManifold W (Q - P) ≤ d) :
    G.safeSquaresFree (G.discreteLO p W Q (Z + d)) ⊆
      G.safeSquaresFree (G.discreteLO p W P Z) :=
  G.safeSquaresFree_mono fun m n => by
    rw [G.discreteLO_def, G.discreteLO_def]
    have htri := p.aloManifold_add_le hW (Q - P) (G.gridPoint m n - Q)
    rw [show (Q - P) + (G.gridPoint m n - Q) = G.gridPoint m n - P by abel] at htri
    linarith

end Papers.arxiv_2304_06499
