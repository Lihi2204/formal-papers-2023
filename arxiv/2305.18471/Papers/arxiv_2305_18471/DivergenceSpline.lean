module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v1), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2305_18471.DivergenceBase

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global `C²` Glide-Symmetric Cubic B-Splines and Certified Smoothness Bounds

This module builds the 2D `C²` glide-symmetric exponential B-spline infrastructure used in the
Theorem 5 divergence counterexamples (`Main_Results.tex:422–425`, `Appendix.tex:635–680`) of
`arXiv:2305.18471v1`:
1. Symmetry (`b3d_neg`, `b3dd_neg`), piece polynomials, and derivative reproduction of `b3`.
2. Locally finite 2D spline sums (`splineSum2D`), glide-periodic table coefficients
   (`glideCoeff`), exact glide symmetry `u (s + S) (-t) = u s t + Real.log r`, and exact
   tail collapse for `|t| ≥ (N0 + 2) * ht`.
3. Global `C²` regularity (`HasGradientAt` and `HasFDerivAt` for `f = C * Real.exp u` and
   `gradient f`) and exact operator-norm reduction to symmetric `2 × 2` matrix bounds.
-/

public section

namespace Papers.arxiv_2305_18471

open scoped InnerProductSpace BigOperators Topology

/-! ## Section 1: Symmetry and Piece Polynomials of `b3`, `b3d`, `b3dd` -/

theorem b3d_neg (x : ℝ) : b3d (-x) = -b3d x := by
  have h1 : HasDerivAt (fun y ↦ b3 (-y)) (-b3d (-x)) x := by
    have hcomp := (hasDerivAt_b3 (-x)).comp x (hasDerivAt_neg x)
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun y ↦ b3 (-y)) (b3d x) x := by
    have hfn : (fun y ↦ b3 (-y)) = b3 := by ext y; exact b3_neg y
    rw [hfn]; exact hasDerivAt_b3 x
  linarith [h1.unique h2]

theorem b3dd_neg (x : ℝ) : b3dd (-x) = b3dd x := by
  have h1 : HasDerivAt (fun y ↦ b3d (-y)) (-b3dd (-x)) x := by
    have hcomp := (hasDerivAt_b3d (-x)).comp x (hasDerivAt_neg x)
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun y ↦ b3d (-y)) (-b3dd x) x := by
    have hfn : (fun y ↦ b3d (-y)) = fun y ↦ (-1 : ℝ) * b3d y := by
      ext y; rw [b3d_neg]; ring
    rw [hfn]
    simpa using (hasDerivAt_b3d x).const_mul (-1 : ℝ)
  linarith [h1.unique h2]

/-- Exact quadratic expressions for `b3d` on `[0, 1]` shifted by `-1, 0, 1, 2`. -/
theorem b3d_pieces_of_mem_Icc {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) :
    b3d (ξ + 1) = -(1 - ξ) ^ 2 / 2 ∧
    b3d ξ = (-4 * ξ + 3 * ξ ^ 2) / 2 ∧
    b3d (ξ - 1) = (1 + 2 * ξ - 3 * ξ ^ 2) / 2 ∧
    b3d (ξ - 2) = ξ ^ 2 / 2 := by
  have hp1 : b3d (ξ + 1) = -(1 - ξ) ^ 2 / 2 := by
    simp only [b3d_def, show ξ + 1 + 2 = ξ + 3 by ring, show ξ + 1 + 1 = ξ + 2 by ring,
      show ξ + 1 - 1 = ξ by ring, show ξ + 1 - 2 = ξ - 1 by ring,
      max_eq_right (by linarith : 0 ≤ ξ + 3), max_eq_right (by linarith : 0 ≤ ξ + 2),
      max_eq_right (by linarith : 0 ≤ ξ + 1), max_eq_right h0,
      max_eq_left (by linarith : ξ - 1 ≤ 0)]
    ring
  have h0' : b3d ξ = (-4 * ξ + 3 * ξ ^ 2) / 2 := by
    simp only [b3d_def, max_eq_right (by linarith : 0 ≤ ξ + 2),
      max_eq_right (by linarith : 0 ≤ ξ + 1), max_eq_right h0,
      max_eq_left (by linarith : ξ - 1 ≤ 0), max_eq_left (by linarith : ξ - 2 ≤ 0)]
    ring
  have hm1 : b3d (ξ - 1) = (1 + 2 * ξ - 3 * ξ ^ 2) / 2 := by
    simp only [b3d_def, show ξ - 1 + 2 = ξ + 1 by ring, show ξ - 1 + 1 = ξ by ring,
      show ξ - 1 - 1 = ξ - 2 by ring, show ξ - 1 - 2 = ξ - 3 by ring,
      max_eq_right (by linarith : 0 ≤ ξ + 1), max_eq_right h0,
      max_eq_left (by linarith : ξ - 1 ≤ 0), max_eq_left (by linarith : ξ - 2 ≤ 0),
      max_eq_left (by linarith : ξ - 3 ≤ 0)]
    ring
  have hm2 : b3d (ξ - 2) = ξ ^ 2 / 2 := by
    simp only [b3d_def, show ξ - 2 + 2 = ξ by ring, show ξ - 2 + 1 = ξ - 1 by ring,
      show ξ - 2 - 1 = ξ - 3 by ring, show ξ - 2 - 2 = ξ - 4 by ring,
      max_eq_right h0, max_eq_left (by linarith : ξ - 1 ≤ 0),
      max_eq_left (by linarith : ξ - 2 ≤ 0), max_eq_left (by linarith : ξ - 3 ≤ 0),
      max_eq_left (by linarith : ξ - 4 ≤ 0)]
    ring
  exact ⟨hp1, h0', hm1, hm2⟩

/-- Exact affine expressions for `b3dd` on `[0, 1]` shifted by `-1, 0, 1, 2`. -/
theorem b3dd_pieces_of_mem_Icc {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) :
    b3dd (ξ + 1) = 1 - ξ ∧
    b3dd ξ = -2 + 3 * ξ ∧
    b3dd (ξ - 1) = 1 - 3 * ξ ∧
    b3dd (ξ - 2) = ξ := by
  have hp1 : b3dd (ξ + 1) = 1 - ξ := by
    simp only [b3dd_def, show ξ + 1 + 2 = ξ + 3 by ring, show ξ + 1 + 1 = ξ + 2 by ring,
      show ξ + 1 - 1 = ξ by ring, show ξ + 1 - 2 = ξ - 1 by ring,
      max_eq_right (by linarith : 0 ≤ ξ + 3), max_eq_right (by linarith : 0 ≤ ξ + 2),
      max_eq_right (by linarith : 0 ≤ ξ + 1), max_eq_right h0,
      max_eq_left (by linarith : ξ - 1 ≤ 0)]
    ring
  have h0' : b3dd ξ = -2 + 3 * ξ := by
    simp only [b3dd_def, max_eq_right (by linarith : 0 ≤ ξ + 2),
      max_eq_right (by linarith : 0 ≤ ξ + 1), max_eq_right h0,
      max_eq_left (by linarith : ξ - 1 ≤ 0), max_eq_left (by linarith : ξ - 2 ≤ 0)]
    ring
  have hm1 : b3dd (ξ - 1) = 1 - 3 * ξ := by
    simp only [b3dd_def, show ξ - 1 + 2 = ξ + 1 by ring, show ξ - 1 + 1 = ξ by ring,
      show ξ - 1 - 1 = ξ - 2 by ring, show ξ - 1 - 2 = ξ - 3 by ring,
      max_eq_right (by linarith : 0 ≤ ξ + 1), max_eq_right h0,
      max_eq_left (by linarith : ξ - 1 ≤ 0), max_eq_left (by linarith : ξ - 2 ≤ 0),
      max_eq_left (by linarith : ξ - 3 ≤ 0)]
    ring
  have hm2 : b3dd (ξ - 2) = ξ := by
    simp only [b3dd_def, show ξ - 2 + 2 = ξ by ring, show ξ - 2 + 1 = ξ - 1 by ring,
      show ξ - 2 - 1 = ξ - 3 by ring, show ξ - 2 - 2 = ξ - 4 by ring,
      max_eq_right h0, max_eq_left (by linarith : ξ - 1 ≤ 0),
      max_eq_left (by linarith : ξ - 2 ≤ 0), max_eq_left (by linarith : ξ - 3 ≤ 0),
      max_eq_left (by linarith : ξ - 4 ≤ 0)]
    ring
  exact ⟨hp1, h0', hm1, hm2⟩

theorem b3d_sum_const_and_linear {k : ℤ} {y : ℝ} (hk0 : (k : ℝ) ≤ y) (hk1 : y ≤ (k : ℝ) + 1) :
    (b3d (y - (k - 1)) + b3d (y - k) + b3d (y - (k + 1)) + b3d (y - (k + 2)) = 0) ∧
    (((k - 1 : ℤ) : ℝ) * b3d (y - (k - 1)) + (k : ℝ) * b3d (y - k) +
      ((k + 1 : ℤ) : ℝ) * b3d (y - (k + 1)) + ((k + 2 : ℤ) : ℝ) * b3d (y - (k + 2)) = 1) := by
  set ξ : ℝ := y - k
  have hξ0 : 0 ≤ ξ := sub_nonneg.mpr hk0
  have hξ1 : ξ ≤ 1 := sub_le_iff_le_add'.mpr (by linarith)
  obtain ⟨hp1, h0, hm1, hm2⟩ := b3d_pieces_of_mem_Icc hξ0 hξ1
  have e1 : y - ((k : ℝ) - 1) = ξ + 1 := by dsimp [ξ]; ring
  have em1 : y - ((k : ℝ) + 1) = ξ - 1 := by dsimp [ξ]; ring
  have em2 : y - ((k : ℝ) + 2) = ξ - 2 := by dsimp [ξ]; ring
  rw [e1, em1, em2, hp1, h0, hm1, hm2]
  constructor
  · ring
  · push_cast; dsimp [ξ]; ring

theorem b3dd_sum_const_and_linear {k : ℤ} {y : ℝ} (hk0 : (k : ℝ) ≤ y) (hk1 : y ≤ (k : ℝ) + 1) :
    (b3dd (y - (k - 1)) + b3dd (y - k) + b3dd (y - (k + 1)) + b3dd (y - (k + 2)) = 0) ∧
    (((k - 1 : ℤ) : ℝ) * b3dd (y - (k - 1)) + (k : ℝ) * b3dd (y - k) +
      ((k + 1 : ℤ) : ℝ) * b3dd (y - (k + 1)) + ((k + 2 : ℤ) : ℝ) * b3dd (y - (k + 2)) = 0) := by
  set ξ : ℝ := y - k
  have hξ0 : 0 ≤ ξ := sub_nonneg.mpr hk0
  have hξ1 : ξ ≤ 1 := sub_le_iff_le_add'.mpr (by linarith)
  obtain ⟨hp1, h0, hm1, hm2⟩ := b3dd_pieces_of_mem_Icc hξ0 hξ1
  have e1 : y - ((k : ℝ) - 1) = ξ + 1 := by dsimp [ξ]; ring
  have em1 : y - ((k : ℝ) + 1) = ξ - 1 := by dsimp [ξ]; ring
  have em2 : y - ((k : ℝ) + 2) = ξ - 2 := by dsimp [ξ]; ring
  rw [e1, em1, em2, hp1, h0, hm1, hm2]
  constructor
  · ring
  · push_cast; dsimp [ξ]; ring

/-! ## Section 2: Windowed 2D Spline Sums and Glide-Symmetric Coefficients -/

/-- Locally finite 2D spline sum over the active `4 × 4` stencil around `(⌊x⌋, ⌊y⌋)`. -/
noncomputable def splineSum2D (c : ℤ → ℤ → ℝ) (φ ψ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 2),
    ∑ j ∈ Finset.Icc (⌊y⌋ - 1) (⌊y⌋ + 2), c i j * φ (x - i) * ψ (y - j)

private theorem sum_Icc_eq_stencil {f : ℤ → ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ z : ℝ, 2 ≤ |z| → φ z = 0) {x : ℝ} {A B : ℤ}
    (hA : A ≤ ⌊x⌋ - 1) (hB : ⌊x⌋ + 2 ≤ B) :
    ∑ i ∈ Finset.Icc A B, f i * φ (x - i) =
      ∑ i ∈ Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 2), f i * φ (x - i) := by
  refine (Finset.sum_subset (Finset.Icc_subset_Icc hA hB) ?_).symm
  intro i _ hi_not
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi_not
  have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hge : 2 ≤ |x - (i : ℝ)| := by
    rcases hi_not with hlt_i | hgt_i
    · have hi_le : (i : ℝ) ≤ (⌊x⌋ : ℝ) - 2 := by exact_mod_cast (by omega : i ≤ ⌊x⌋ - 2)
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hi_ge : (⌊x⌋ : ℝ) + 3 ≤ (i : ℝ) := by exact_mod_cast (by omega : ⌊x⌋ + 3 ≤ i)
      rw [abs_of_nonpos (by linarith)]; linarith
  rw [hφ (x - i) hge, mul_zero]

theorem splineSum2D_eq_Icc (c : ℤ → ℤ → ℝ) {φ ψ : ℝ → ℝ}
    (hφ : ∀ z : ℝ, 2 ≤ |z| → φ z = 0) (hψ : ∀ z : ℝ, 2 ≤ |z| → ψ z = 0)
    {x y : ℝ} {A B C D : ℤ} (hA : A ≤ ⌊x⌋ - 1) (hB : ⌊x⌋ + 2 ≤ B)
    (hC : C ≤ ⌊y⌋ - 1) (hD : ⌊y⌋ + 2 ≤ D) :
    splineSum2D c φ ψ x y =
      ∑ i ∈ Finset.Icc A B, ∑ j ∈ Finset.Icc C D, c i j * φ (x - i) * ψ (y - j) := by
  have hj (i : ℤ) :
      ∑ j ∈ Finset.Icc C D, c i j * φ (x - i) * ψ (y - j) =
        ∑ j ∈ Finset.Icc (⌊y⌋ - 1) (⌊y⌋ + 2), c i j * φ (x - i) * ψ (y - j) := by
    have hs := sum_Icc_eq_stencil (f := fun j ↦ c i j * φ (x - i)) hψ hC hD
    simpa [mul_assoc] using hs
  have hi :
      ∑ i ∈ Finset.Icc A B,
          (∑ j ∈ Finset.Icc (⌊y⌋ - 1) (⌊y⌋ + 2), c i j * ψ (y - j)) * φ (x - i) =
        ∑ i ∈ Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 2),
          (∑ j ∈ Finset.Icc (⌊y⌋ - 1) (⌊y⌋ + 2), c i j * ψ (y - j)) * φ (x - i) :=
    sum_Icc_eq_stencil
      (f := fun i ↦ ∑ j ∈ Finset.Icc (⌊y⌋ - 1) (⌊y⌋ + 2), c i j * ψ (y - j)) hφ hA hB
  calc splineSum2D c φ ψ x y
      = ∑ i ∈ Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 2),
          (∑ j ∈ Finset.Icc (⌊y⌋ - 1) (⌊y⌋ + 2), c i j * ψ (y - j)) * φ (x - i) := by
        dsimp only [splineSum2D]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i ∈ Finset.Icc A B,
          (∑ j ∈ Finset.Icc (⌊y⌋ - 1) (⌊y⌋ + 2), c i j * ψ (y - j)) * φ (x - i) := hi.symm
    _ = ∑ i ∈ Finset.Icc A B, ∑ j ∈ Finset.Icc (⌊y⌋ - 1) (⌊y⌋ + 2),
          c i j * φ (x - i) * ψ (y - j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i ∈ Finset.Icc A B, ∑ j ∈ Finset.Icc C D, c i j * φ (x - i) * ψ (y - j) := by
        refine Finset.sum_congr rfl fun i _ ↦ (hj i).symm

theorem splineSum2D_eq_cell (c : ℤ → ℤ → ℝ) {φ ψ : ℝ → ℝ}
    (hφ : ∀ z : ℝ, 2 ≤ |z| → φ z = 0) (hψ : ∀ z : ℝ, 2 ≤ |z| → ψ z = 0)
    {ks lt : ℤ} {x y : ℝ} (hx0 : (ks : ℝ) ≤ x) (hx1 : x ≤ (ks : ℝ) + 1)
    (hy0 : (lt : ℝ) ≤ y) (hy1 : y ≤ (lt : ℝ) + 1) :
    splineSum2D c φ ψ x y =
      ∑ p ∈ Finset.Icc (ks - 1) (ks + 2),
        ∑ q ∈ Finset.Icc (lt - 1) (lt + 2), c p q * φ (x - p) * ψ (y - q) := by
  have hflx0 : ks ≤ ⌊x⌋ := Int.le_floor.mpr hx0
  have hflx1 : ⌊x⌋ ≤ ks + 1 := Int.floor_le_iff.mpr (by push_cast; linarith)
  have hfly0 : lt ≤ ⌊y⌋ := Int.le_floor.mpr hy0
  have hfly1 : ⌊y⌋ ≤ lt + 1 := Int.floor_le_iff.mpr (by push_cast; linarith)
  have hwide := splineSum2D_eq_Icc c hφ hψ (x := x) (y := y)
    (A := ks - 1) (B := ks + 3) (C := lt - 1) (D := lt + 3)
    (by omega) (by omega) (by omega) (by omega)
  have hIcc_y : Finset.Icc (lt - 1) (lt + 3) = insert (lt + 3) (Finset.Icc (lt - 1) (lt + 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hinner (i : ℤ) :
      ∑ j ∈ Finset.Icc (lt - 1) (lt + 3), c i j * φ (x - i) * ψ (y - j) =
        ∑ q ∈ Finset.Icc (lt - 1) (lt + 2), c i q * φ (x - i) * ψ (y - q) := by
    rw [hIcc_y, Finset.sum_insert (by simp)]
    have hge : 2 ≤ |y - ((lt + 3 : ℤ) : ℝ)| := by
      rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; linarith
    rw [hψ _ hge, mul_zero, zero_add]
  rw [hwide]
  simp_rw [hinner]
  have hIcc_x : Finset.Icc (ks - 1) (ks + 3) = insert (ks + 3) (Finset.Icc (ks - 1) (ks + 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_x, Finset.sum_insert (by simp)]
  have hge_x : 2 ≤ |x - ((ks + 3 : ℤ) : ℝ)| := by
    rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; linarith
  simp only [hφ _ hge_x, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]

/-- Glide-symmetric 2D spline lattice coefficients `v(i, j)`: periodic with vertical flip in
the interior `|j| ≤ N0`, and exact linear `Bht * |j|` on the tail `|j| > N0`. -/
def glideCoeff (Mh N0 : ℕ) (Bht : ℝ) (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (i j : ℤ) : ℝ :=
  if hj : |j| ≤ (N0 : ℤ) then
    if hM : 0 < Mh then
      let im : Fin Mh := ⟨(i % (Mh : ℤ)).toNat, by
        have hMh : (0 : ℤ) < (Mh : ℤ) := by exact_mod_cast hM
        have hmod := Int.emod_lt_of_pos i hMh
        have hnn := Int.emod_nonneg i hMh.ne'
        exact (Int.toNat_lt hnn).mpr hmod⟩
      let j' : ℤ := if Even (i / (Mh : ℤ)) then j else -j
      let jidx : Fin (2 * N0 + 1) := ⟨(j' + (N0 : ℤ)).toNat, by
        have hbd := abs_le.mp hj
        have habs : -(N0 : ℤ) ≤ j' ∧ j' ≤ (N0 : ℤ) := by
          dsimp [j']; split_ifs <;> omega
        omega⟩
      Vtab im jidx
    else 0
  else Bht * (|j| : ℝ)

theorem glideCoeff_def (Mh N0 : ℕ) (Bht : ℝ) (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (i j : ℤ) :
    glideCoeff Mh N0 Bht Vtab i j =
      if hj : |j| ≤ (N0 : ℤ) then
        if hM : 0 < Mh then
          let im : Fin Mh := ⟨(i % (Mh : ℤ)).toNat, by
            have hMh : (0 : ℤ) < (Mh : ℤ) := by exact_mod_cast hM
            have hmod := Int.emod_lt_of_pos i hMh
            have hnn := Int.emod_nonneg i hMh.ne'
            exact (Int.toNat_lt hnn).mpr hmod⟩
          let j' : ℤ := if Even (i / (Mh : ℤ)) then j else -j
          let jidx : Fin (2 * N0 + 1) := ⟨(j' + (N0 : ℤ)).toNat, by
            have hbd := abs_le.mp hj
            have habs : -(N0 : ℤ) ≤ j' ∧ j' ≤ (N0 : ℤ) := by
              dsimp [j']; split_ifs <;> omega
            omega⟩
          Vtab im jidx
        else 0
      else Bht * (|j| : ℝ) := by
  rfl

theorem glideCoeff_shift {Mh N0 : ℕ} (hM : 0 < Mh) (Bht : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (i j : ℤ) :
    glideCoeff Mh N0 Bht Vtab (i + (Mh : ℤ)) (-j) = glideCoeff Mh N0 Bht Vtab i j := by
  dsimp only [glideCoeff]
  have hMh_pos : (0 : ℤ) < (Mh : ℤ) := by exact_mod_cast hM
  have hneg_abs : |-j| = |j| := abs_neg j
  by_cases hj : |j| ≤ (N0 : ℤ)
  · have hj' : |-j| ≤ (N0 : ℤ) := by rw [hneg_abs]; exact hj
    simp only [hj, hj', hM, ↓reduceDIte]
    have hmod : (i + (Mh : ℤ)) % (Mh : ℤ) = i % (Mh : ℤ) := Int.add_emod_right i (Mh : ℤ)
    have hdiv : (i + (Mh : ℤ)) / (Mh : ℤ) = i / (Mh : ℤ) + 1 := by
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hMh_pos.ne']
    have hev : Even (i / (Mh : ℤ) + 1) ↔ ¬ Even (i / (Mh : ℤ)) := Int.even_add_one
    congr 1
    · ext; dsimp only; simp [hmod]
    · ext; dsimp only
      rw [hdiv]
      by_cases hE : Even (i / (Mh : ℤ))
      · have hE1 : ¬ Even (i / (Mh : ℤ) + 1) := hev.not.mpr (not_not.mpr hE)
        simp [hE, hE1]
      · have hE1 : Even (i / (Mh : ℤ) + 1) := hev.mpr hE
        simp [hE, hE1]
  · have hj' : ¬ |-j| ≤ (N0 : ℤ) := by rw [hneg_abs]; exact hj
    rw [dite_eq_right hj', dite_eq_right hj]
    simp [Int.cast_neg, abs_neg]

/-! ## Section 3: `glideU`, Derivatives, Glide Symmetry, Tail Collapse, and `C²` Regularity -/

/-- Global `C²` glide-symmetric spline potential `u(s, t)`. -/
noncomputable def glideU (Mh N0 : ℕ) (hs ht c_drift B : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (s t : ℝ) : ℝ :=
  c_drift * s + splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3 b3 (s / hs) (t / ht)

/-- First `s`-partial derivative `∂_s u(s, t)`. -/
noncomputable def glideUs (Mh N0 : ℕ) (hs ht c_drift B : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (s t : ℝ) : ℝ :=
  c_drift + (1 / hs) * splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3d b3 (s / hs) (t / ht)

/-- First `t`-partial derivative `∂_t u(s, t)`. -/
noncomputable def glideUt (Mh N0 : ℕ) (hs ht B : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (s t : ℝ) : ℝ :=
  (1 / ht) * splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3 b3d (s / hs) (t / ht)

/-- Second `s`-partial derivative `∂_{ss} u(s, t)`. -/
noncomputable def glideUss (Mh N0 : ℕ) (hs ht B : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (s t : ℝ) : ℝ :=
  (1 / hs ^ 2) * splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3dd b3 (s / hs) (t / ht)

/-- Mixed second partial derivative `∂_{st} u(s, t)`. -/
noncomputable def glideUst (Mh N0 : ℕ) (hs ht B : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (s t : ℝ) : ℝ :=
  (1 / (hs * ht)) * splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3d b3d (s / hs) (t / ht)

/-- Second `t`-partial derivative `∂_{tt} u(s, t)`. -/
noncomputable def glideUtt (Mh N0 : ℕ) (hs ht B : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (s t : ℝ) : ℝ :=
  (1 / ht ^ 2) * splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3 b3dd (s / hs) (t / ht)

theorem glideU_def (Mh N0 : ℕ) (hs ht c_drift B : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (s t : ℝ) :
    glideU Mh N0 hs ht c_drift B Vtab s t =
      c_drift * s + splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3 b3 (s / hs) (t / ht) := by
  rfl

theorem glideUs_def (Mh N0 : ℕ) (hs ht c_drift B : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (s t : ℝ) :
    glideUs Mh N0 hs ht c_drift B Vtab s t =
      c_drift + (1 / hs) * splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3d b3
        (s / hs) (t / ht) := by
  rfl

theorem glideUt_def (Mh N0 : ℕ) (hs ht B : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (s t : ℝ) :
    glideUt Mh N0 hs ht B Vtab s t =
      (1 / ht) * splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3 b3d (s / hs) (t / ht) := by
  rfl

theorem glideUss_def (Mh N0 : ℕ) (hs ht B : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (s t : ℝ) :
    glideUss Mh N0 hs ht B Vtab s t =
      (1 / hs ^ 2) * splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3dd b3
        (s / hs) (t / ht) := by
  rfl

theorem glideUst_def (Mh N0 : ℕ) (hs ht B : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (s t : ℝ) :
    glideUst Mh N0 hs ht B Vtab s t =
      (1 / (hs * ht)) * splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3d b3d
        (s / hs) (t / ht) := by
  rfl

theorem glideUtt_def (Mh N0 : ℕ) (hs ht B : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (s t : ℝ) :
    glideUtt Mh N0 hs ht B Vtab s t =
      (1 / ht ^ 2) * splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3 b3dd
        (s / hs) (t / ht) := by
  rfl

theorem glideU_glide {Mh N0 : ℕ} (hM : 0 < Mh) {hs ht c_drift B r S : ℝ}
    (hhs : hs ≠ 0) (hS : S = (Mh : ℝ) * hs) (hc : c_drift * S = Real.log r)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (s t : ℝ) :
    glideU Mh N0 hs ht c_drift B Vtab (s + S) (-t) =
      glideU Mh N0 hs ht c_drift B Vtab s t + Real.log r := by
  dsimp only [glideU]
  have hshift_x : (s + S) / hs = s / hs + (Mh : ℤ) := by
    rw [hS]; push_cast; field_simp [hhs]
  have hneg_y : (-t) / ht = -(t / ht) := by ring
  rw [hshift_x, hneg_y]
  have hfl_x : ⌊s / hs + (Mh : ℤ)⌋ = ⌊s / hs⌋ + (Mh : ℤ) := Int.floor_add_intCast _ _
  have hy_lo : (⌊t / ht⌋ : ℝ) - 1 < t / ht := by linarith [Int.floor_le (t / ht)]
  have hy_hi : t / ht < (⌊t / ht⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / ht)
  have hfl_ny_lo : -(⌊t / ht⌋ + 1) ≤ ⌊-(t / ht)⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hfl_ny_hi : ⌊-(t / ht)⌋ ≤ -⌊t / ht⌋ :=
    Int.floor_le_iff.mpr (by push_cast; linarith [Int.floor_le (t / ht)])
  let c := glideCoeff Mh N0 (B * ht) Vtab
  have hb3z : ∀ z : ℝ, 2 ≤ |z| → b3 z = 0 := fun _ ↦ b3_eq_zero_of_abs_ge_two
  have hs1 := splineSum2D_eq_Icc c hb3z hb3z (x := s / hs + (Mh : ℤ)) (y := -(t / ht))
    (A := ⌊s / hs⌋ + (Mh : ℤ) - 1) (B := ⌊s / hs⌋ + (Mh : ℤ) + 2)
    (C := -(⌊t / ht⌋ + 2)) (D := -(⌊t / ht⌋ - 2))
    (by omega) (by omega) (by omega) (by omega)
  have hs2 := splineSum2D_eq_Icc c hb3z hb3z (x := s / hs) (y := t / ht)
    (A := ⌊s / hs⌋ - 1) (B := ⌊s / hs⌋ + 2)
    (C := ⌊t / ht⌋ - 2) (D := ⌊t / ht⌋ + 2)
    le_rfl le_rfl (by omega) le_rfl
  rw [hs1, hs2]
  have hsum_eq :
      ∑ i ∈ Finset.Icc (⌊s / hs⌋ + (Mh : ℤ) - 1) (⌊s / hs⌋ + (Mh : ℤ) + 2),
        ∑ j ∈ Finset.Icc (-(⌊t / ht⌋ + 2)) (-(⌊t / ht⌋ - 2)),
          c i j * b3 (s / hs + (Mh : ℤ) - i) * b3 (-(t / ht) - j) =
      ∑ i ∈ Finset.Icc (⌊s / hs⌋ - 1) (⌊s / hs⌋ + 2),
        ∑ j ∈ Finset.Icc (⌊t / ht⌋ - 2) (⌊t / ht⌋ + 2),
          c i j * b3 (s / hs - i) * b3 (t / ht - j) := by
    refine Finset.sum_bij (fun i _ ↦ i - (Mh : ℤ)) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ _ i₂ _ h; omega
    · intro i hi; refine ⟨i + (Mh : ℤ), ?_, by omega⟩; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i _
      refine Finset.sum_bij (fun j _ ↦ -j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj; refine ⟨-j, ?_, by omega⟩; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j _
        have hcs := glideCoeff_shift hM (B * ht) Vtab (i - (Mh : ℤ)) (-j)
        simp only [sub_add_cancel, neg_neg] at hcs
        have hb1 : s / hs + (Mh : ℤ) - (i : ℝ) = s / hs - ((i - (Mh : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        have hb2 : -(t / ht) - (j : ℝ) = -(t / ht - ((-j : ℤ) : ℝ)) := by push_cast; ring
        dsimp only [c]
        rw [hcs, hb1, hb2, b3_neg]
  rw [hsum_eq]
  have hdrift : c_drift * (s + S) = c_drift * s + Real.log r := by rw [mul_add, hc]
  linarith

private noncomputable def coord2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ w.ofLp i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun w ↦ by
      rw [one_mul]
      exact PiLp.norm_apply_le w i)

@[simp]
private theorem coord2_apply (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    coord2 i w = w.ofLp i :=
  rfl

private theorem hasFDerivAt_coord2 (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i) (coord2 i) w :=
  (coord2 i).hasFDerivAt

private theorem splineSum2D_local (c : ℤ → ℤ → ℝ) {φ ψ : ℝ → ℝ}
    (hφ : ∀ z : ℝ, 2 ≤ |z| → φ z = 0) (hψ : ∀ z : ℝ, 2 ≤ |z| → ψ z = 0)
    (x₀ y₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, y₀),
      splineSum2D c φ ψ p.1 p.2 =
        ∑ i ∈ Finset.Icc (⌊x₀⌋ - 2) (⌊x₀⌋ + 3),
          ∑ j ∈ Finset.Icc (⌊y₀⌋ - 2) (⌊y₀⌋ + 3), c i j * φ (p.1 - i) * ψ (p.2 - j) := by
  have hx_open : IsOpen (Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2)) := isOpen_Ioo
  have hy_open : IsOpen (Set.Ioo (y₀ - 1 / 2) (y₀ + 1 / 2)) := isOpen_Ioo
  have hmem : Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2) ×ˢ Set.Ioo (y₀ - 1 / 2) (y₀ + 1 / 2) ∈
      𝓝 (x₀, y₀) :=
    (hx_open.prod hy_open).mem_nhds ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  filter_upwards [hmem] with p hp
  have hflx_lo : ⌊x₀⌋ - 1 ≤ ⌊p.1⌋ := Int.le_floor.mpr (by
    push_cast; linarith [Int.floor_le x₀, hp.1.1])
  have hflx_hi : ⌊p.1⌋ ≤ ⌊x₀⌋ + 1 := Int.floor_le_iff.mpr (by
    push_cast; linarith [Int.lt_floor_add_one x₀, hp.1.2])
  have hfly_lo : ⌊y₀⌋ - 1 ≤ ⌊p.2⌋ := Int.le_floor.mpr (by
    push_cast; linarith [Int.floor_le y₀, hp.2.1])
  have hfly_hi : ⌊p.2⌋ ≤ ⌊y₀⌋ + 1 := Int.floor_le_iff.mpr (by
    push_cast; linarith [Int.lt_floor_add_one y₀, hp.2.2])
  exact splineSum2D_eq_Icc c hφ hψ (by omega) (by omega) (by omega) (by omega)

private theorem hasFDerivAt_splineSum2D (c : ℤ → ℤ → ℝ) {φ φ' ψ ψ' : ℝ → ℝ}
    (hφ0 : ∀ z : ℝ, 2 ≤ |z| → φ z = 0) (hψ0 : ∀ z : ℝ, 2 ≤ |z| → ψ z = 0)
    (hφ'0 : ∀ z : ℝ, 2 ≤ |z| → φ' z = 0) (hψ'0 : ∀ z : ℝ, 2 ≤ |z| → ψ' z = 0)
    (hφ : ∀ z, HasDerivAt φ (φ' z) z) (hψ : ∀ z, HasDerivAt ψ (ψ' z) z)
    {hs ht : ℝ} (_hhs : hs ≠ 0) (_hht : ht ≠ 0) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ splineSum2D c φ ψ (z.ofLp 0 / hs) (z.ofLp 1 / ht))
      ((splineSum2D c φ' ψ (w.ofLp 0 / hs) (w.ofLp 1 / ht) / hs) • coord2 0 +
        (splineSum2D c φ ψ' (w.ofLp 0 / hs) (w.ofLp 1 / ht) / ht) • coord2 1) w := by
  let x₀ := w.ofLp 0 / hs
  let y₀ := w.ofLp 1 / ht
  let Ix := Finset.Icc (⌊x₀⌋ - 2) (⌊x₀⌋ + 3)
  let Iy := Finset.Icc (⌊y₀⌋ - 2) (⌊y₀⌋ + 3)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    ∑ i ∈ Ix, ∑ j ∈ Iy, c i j * φ (z.ofLp 0 / hs - i) * ψ (z.ofLp 1 / ht - j)
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z.ofLp 0 / hs, z.ofLp 1 / ht)) :=
    ((coord2 0).continuous.div_const hs).prodMk ((coord2 1).continuous.div_const ht)
  have hev : (fun z : EuclideanSpace ℝ (Fin 2) ↦ splineSum2D c φ ψ (z.ofLp 0 / hs) (z.ofLp 1 / ht))
      =ᶠ[𝓝 w] F :=
    (hcont.continuousAt.tendsto.eventually (splineSum2D_local c hφ0 hψ0 x₀ y₀)).mono
      fun z hz ↦ hz
  have hterm (i j : ℤ) : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ c i j * φ (z.ofLp 0 / hs - i) * ψ (z.ofLp 1 / ht - j))
      ((c i j * φ' (x₀ - i) * ψ (y₀ - j) / hs) • coord2 0 +
        (c i j * φ (x₀ - i) * ψ' (y₀ - j) / ht) • coord2 1) w := by
    have hx : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0 / hs - i)
        ((1 / hs) • coord2 0) w := by
      have h1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0 * hs⁻¹ - (i : ℝ)) =
          fun z ↦ z.ofLp 0 / hs - i := by ext z; rw [div_eq_mul_inv]
      rw [← h1]
      simpa [one_div] using ((hasFDerivAt_coord2 0 w).mul_const hs⁻¹).sub_const (i : ℝ)
    have hy : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1 / ht - j)
        ((1 / ht) • coord2 1) w := by
      have h1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1 * ht⁻¹ - (j : ℝ)) =
          fun z ↦ z.ofLp 1 / ht - j := by ext z; rw [div_eq_mul_inv]
      rw [← h1]
      simpa [one_div] using ((hasFDerivAt_coord2 1 w).mul_const ht⁻¹).sub_const (j : ℝ)
    have h1 := ((hφ (x₀ - i)).hasFDerivAt.comp w hx).const_mul (c i j)
    have h2 := (hψ (y₀ - j)).hasFDerivAt.comp w hy
    have hmul := h1.mul h2
    have hfn : ((fun y ↦ c i j * (φ ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0 / hs - i) y) *
          ψ ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1 / ht - j) =
        fun z : EuclideanSpace ℝ (Fin 2) ↦
          c i j * φ (z.ofLp 0 / hs - i) * ψ (z.ofLp 1 / ht - j) := by
      ext z; simp [Function.comp_apply, mul_assoc]
    rw [hfn] at hmul
    convert hmul using 1
    apply ContinuousLinearMap.ext; intro v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul, coord2_apply,
      x₀, y₀, div_eq_mul_inv]
    ring
  have hF : HasFDerivAt F
      (∑ i ∈ Ix, ∑ j ∈ Iy,
        ((c i j * φ' (x₀ - i) * ψ (y₀ - j) / hs) • coord2 0 +
          (c i j * φ (x₀ - i) * ψ' (y₀ - j) / ht) • coord2 1)) w :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j
  have hder : (∑ i ∈ Ix, ∑ j ∈ Iy,
        ((c i j * φ' (x₀ - i) * ψ (y₀ - j) / hs) • coord2 0 +
          (c i j * φ (x₀ - i) * ψ' (y₀ - j) / ht) • coord2 1)) =
      (splineSum2D c φ' ψ x₀ y₀ / hs) • coord2 0 +
        (splineSum2D c φ ψ' x₀ y₀ / ht) • coord2 1 := by
    have hsum1 := splineSum2D_eq_Icc c hφ'0 hψ0 (x := x₀) (y := y₀)
      (A := ⌊x₀⌋ - 2) (B := ⌊x₀⌋ + 3) (C := ⌊y₀⌋ - 2) (D := ⌊y₀⌋ + 3)
      (by omega) (by omega) (by omega) (by omega)
    have hsum2 := splineSum2D_eq_Icc c hφ0 hψ'0 (x := x₀) (y := y₀)
      (A := ⌊x₀⌋ - 2) (B := ⌊x₀⌋ + 3) (C := ⌊y₀⌋ - 2) (D := ⌊y₀⌋ + 3)
      (by omega) (by omega) (by omega) (by omega)
    rw [hsum1, hsum2]
    apply ContinuousLinearMap.ext; intro v
    simp only [Ix, Iy, sum_apply, add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Finset.sum_mul]
  rw [hder] at hF
  exact hF.congr_of_eventuallyEq hev

theorem hasGradientAt_glideU (Mh N0 : ℕ) {hs ht c_drift B : ℝ} (hhs : hs ≠ 0) (hht : ht ≠ 0)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ glideU Mh N0 hs ht c_drift B Vtab (z.ofLp 0) (z.ofLp 1))
      (WithLp.toLp 2 ![glideUs Mh N0 hs ht c_drift B Vtab (w.ofLp 0) (w.ofLp 1),
        glideUt Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1)]) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ c_drift * z.ofLp 0)
      (c_drift • coord2 0) w := (hasFDerivAt_coord2 0 w).const_mul c_drift
  have hsp := hasFDerivAt_splineSum2D (glideCoeff Mh N0 (B * ht) Vtab)
    (fun _ ↦ b3_eq_zero_of_abs_ge_two) (fun _ ↦ b3_eq_zero_of_abs_ge_two)
    (fun _ ↦ b3d_eq_zero_of_abs_ge_two) (fun _ ↦ b3d_eq_zero_of_abs_ge_two)
    hasDerivAt_b3 hasDerivAt_b3 hhs hht w
  have hall := hlin.add hsp
  have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ c_drift * z.ofLp 0) +
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3 b3 (z.ofLp 0 / hs) (z.ofLp 1 / ht)) =
      fun z ↦ glideU Mh N0 hs ht c_drift B Vtab (z.ofLp 0) (z.ofLp 1) := by
    ext z; rfl
  rw [hfn] at hall
  convert hall using 1
  apply ContinuousLinearMap.ext; intro v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_apply, smul_apply, smul_eq_mul, coord2_apply, glideUs, glideUt, div_eq_mul_inv]
  ring

/-- Hessian linear map of `f = C * exp(u)` at `w`. -/
noncomputable def glideExpHessian (Mh N0 : ℕ) (hs ht c_drift B C : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let s := w.ofLp 0
  let t := w.ofLp 1
  let cw := C * Real.exp (glideU Mh N0 hs ht c_drift B Vtab s t)
  let us := glideUs Mh N0 hs ht c_drift B Vtab s t
  let ut := glideUt Mh N0 hs ht B Vtab s t
  let uss := glideUss Mh N0 hs ht B Vtab s t
  let ust := glideUst Mh N0 hs ht B Vtab s t
  let utt := glideUtt Mh N0 hs ht B Vtab s t
  let a11 := uss + us * us
  let a12 := ust + us * ut
  let a22 := utt + ut * ut
  ((cw * a11) • coord2 0 + (cw * a12) • coord2 1).smulRight (WithLp.toLp 2 ![1, 0]) +
    ((cw * a12) • coord2 0 + (cw * a22) • coord2 1).smulRight (WithLp.toLp 2 ![0, 1])

theorem glideExpHessian_apply (Mh N0 : ℕ) (hs ht c_drift B C : ℝ)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (w v : EuclideanSpace ℝ (Fin 2)) :
    glideExpHessian Mh N0 hs ht c_drift B C Vtab w v =
      (C * Real.exp (glideU Mh N0 hs ht c_drift B Vtab (w.ofLp 0) (w.ofLp 1))) •
        WithLp.toLp 2
          ![(glideUss Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1) +
                (glideUs Mh N0 hs ht c_drift B Vtab (w.ofLp 0) (w.ofLp 1)) ^ 2) * v.ofLp 0 +
              (glideUst Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1) +
                glideUs Mh N0 hs ht c_drift B Vtab (w.ofLp 0) (w.ofLp 1) *
                  glideUt Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1)) * v.ofLp 1,
            (glideUst Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1) +
                glideUs Mh N0 hs ht c_drift B Vtab (w.ofLp 0) (w.ofLp 1) *
                  glideUt Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1)) * v.ofLp 0 +
              (glideUtt Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1) +
                (glideUt Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1)) ^ 2) * v.ofLp 1] := by
  ext i; fin_cases i <;>
  · simp [glideExpHessian, coord2_apply, smul_eq_mul]; ring

theorem hasFDerivAt_exp_glideGrad (Mh N0 : ℕ) {hs ht c_drift B C : ℝ} (hhs : hs ≠ 0) (hht : ht ≠ 0)
    (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    let u := fun s t ↦ glideU Mh N0 hs ht c_drift B Vtab s t
    let us := fun s t ↦ glideUs Mh N0 hs ht c_drift B Vtab s t
    let ut := fun s t ↦ glideUt Mh N0 hs ht B Vtab s t
    let g := fun z : EuclideanSpace ℝ (Fin 2) ↦
      (C * Real.exp (u (z.ofLp 0) (z.ofLp 1))) • WithLp.toLp 2 ![us (z.ofLp 0) (z.ofLp 1),
        ut (z.ofLp 0) (z.ofLp 1)]
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ C * Real.exp (u (z.ofLp 0) (z.ofLp 1)))
        (g w) w ∧
      HasFDerivAt g (glideExpHessian Mh N0 hs ht c_drift B C Vtab w) w := by
  intro u us ut g
  have hgu : ∀ z, HasGradientAt
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ u (q.ofLp 0) (q.ofLp 1))
      (WithLp.toLp 2 ![us (z.ofLp 0) (z.ofLp 1), ut (z.ofLp 0) (z.ofLp 1)]) z :=
    hasGradientAt_glideU Mh N0 hhs hht Vtab
  have hgf : ∀ z, HasGradientAt
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ C * Real.exp (u (q.ofLp 0) (q.ofLp 1)))
      (g z) z := by
    intro z
    rw [hasGradientAt_iff_hasFDerivAt]
    have hexp := ((Real.hasDerivAt_exp (u (z.ofLp 0) (z.ofLp 1))).hasFDerivAt.comp z
      (hgu z).hasFDerivAt).const_mul C
    have hexp_fn : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        C * (Real.exp ∘ fun q : EuclideanSpace ℝ (Fin 2) ↦ u (q.ofLp 0) (q.ofLp 1)) y) =
        fun q ↦ C * Real.exp (u (q.ofLp 0) (q.ofLp 1)) := rfl
    rw [hexp_fn] at hexp
    convert hexp using 1
    apply ContinuousLinearMap.ext; intro v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, PiLp.smul_apply, smul_eq_mul, g]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hgf w, ?_⟩
  have hcw : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ C * Real.exp (u (z.ofLp 0) (z.ofLp 1)))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (g w)) w :=
    (hgf w).hasFDerivAt
  have hus_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ us (z.ofLp 0) (z.ofLp 1))
      ((glideUss Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1)) • coord2 0 +
        (glideUst Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1)) • coord2 1) w := by
    have hsp := hasFDerivAt_splineSum2D (glideCoeff Mh N0 (B * ht) Vtab)
      (fun _ ↦ b3d_eq_zero_of_abs_ge_two) (fun _ ↦ b3_eq_zero_of_abs_ge_two)
      (fun _ ↦ b3dd_eq_zero_of_abs_ge_two) (fun _ ↦ b3d_eq_zero_of_abs_ge_two)
      hasDerivAt_b3d hasDerivAt_b3 hhs hht w
    have hmul := (hsp.const_mul (1 / hs)).const_add c_drift
    have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ c_drift + 1 / hs *
        splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3d b3 (x.ofLp 0 / hs) (x.ofLp 1 / ht)) =
        fun z ↦ us (z.ofLp 0) (z.ofLp 1) := rfl
    rw [hfn] at hmul
    convert hmul using 1
    apply ContinuousLinearMap.ext; intro v
    simp only [add_apply, smul_apply, smul_eq_mul, glideUss, glideUst, div_eq_mul_inv]
    ring
  have hut_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ut (z.ofLp 0) (z.ofLp 1))
      ((glideUst Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1)) • coord2 0 +
        (glideUtt Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1)) • coord2 1) w := by
    have hsp := hasFDerivAt_splineSum2D (glideCoeff Mh N0 (B * ht) Vtab)
      (fun _ ↦ b3_eq_zero_of_abs_ge_two) (fun _ ↦ b3d_eq_zero_of_abs_ge_two)
      (fun _ ↦ b3d_eq_zero_of_abs_ge_two) (fun _ ↦ b3dd_eq_zero_of_abs_ge_two)
      hasDerivAt_b3 hasDerivAt_b3d hhs hht w
    have hmul := hsp.const_mul (1 / ht)
    have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 / ht *
        splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) b3 b3d (x.ofLp 0 / hs) (x.ofLp 1 / ht)) =
        fun z ↦ ut (z.ofLp 0) (z.ofLp 1) := rfl
    rw [hfn] at hmul
    convert hmul using 1
    apply ContinuousLinearMap.ext; intro v
    simp only [add_apply, smul_apply, smul_eq_mul, glideUst, glideUtt, div_eq_mul_inv]
    ring
  have hdir : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![us (z.ofLp 0) (z.ofLp 1), ut (z.ofLp 0) (z.ofLp 1)])
      (((glideUss Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1)) • coord2 0 +
          (glideUst Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1)) • coord2 1).smulRight
          (WithLp.toLp 2 ![1, 0]) +
        ((glideUst Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1)) • coord2 0 +
          (glideUtt Mh N0 hs ht B Vtab (w.ofLp 0) (w.ofLp 1)) • coord2 1).smulRight
          (WithLp.toLp 2 ![0, 1])) w := by
    have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        us (z.ofLp 0) (z.ofLp 1) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        ut (z.ofLp 0) (z.ofLp 1) • WithLp.toLp 2 ![0, 1]) =
        fun z ↦ WithLp.toLp 2 ![us (z.ofLp 0) (z.ofLp 1), ut (z.ofLp 0) (z.ofLp 1)] := by
      ext z i; fin_cases i <;> simp
    rw [← hfn]
    exact (hus_fd.smul_const _).add (hut_fd.smul_const _)
  have hprod := hcw.smul hdir
  convert hprod using 1
  apply ContinuousLinearMap.ext; intro v
  rw [glideExpHessian_apply]
  ext i; fin_cases i <;>
  · dsimp only
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coord2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, g]
    norm_num
    ring

theorem glideU_tail_derivs {Mh N0 : ℕ} (_hM : 0 < Mh) {hs ht c_drift B : ℝ}
    (_hhs : 0 < hs) (hht : 0 < ht) (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ)
    {s t : ℝ} (ht_ge : ((N0 + 2 : ℕ) : ℝ) * ht ≤ |t|) :
    let sg : ℝ := if 0 ≤ t then 1 else -1
    glideUs Mh N0 hs ht c_drift B Vtab s t = c_drift ∧
    glideUt Mh N0 hs ht B Vtab s t = sg * B ∧
    glideUss Mh N0 hs ht B Vtab s t = 0 ∧
    glideUst Mh N0 hs ht B Vtab s t = 0 ∧
    glideUtt Mh N0 hs ht B Vtab s t = 0 := by
  intro sg
  have hNh : ((N0 + 2 : ℕ) : ℝ) ≤ |t / ht| := by
    rw [abs_div, abs_of_pos hht, le_div_iff₀ hht]; exact ht_ge
  have hcoeff_j : ∀ (ψ : ℝ → ℝ), (∀ z : ℝ, 2 ≤ |z| → ψ z = 0) →
      ∀ i : ℤ, ∀ j ∈ Finset.Icc (⌊t / ht⌋ - 1) (⌊t / ht⌋ + 2),
        glideCoeff Mh N0 (B * ht) Vtab i j * ψ (t / ht - j) =
          sg * (B * ht) * (j : ℝ) * ψ (t / ht - j) := by
    intro ψ hψ0 i j hj
    rw [Finset.mem_Icc] at hj
    by_cases hgt : (N0 : ℤ) < |j|
    · have hnot : ¬ |j| ≤ (N0 : ℤ) := not_le.mpr hgt
      have hsg : (if 0 ≤ t then (j : ℝ) else -(j : ℝ)) = (|j| : ℝ) := by
        rcases le_total 0 t with ht0 | ht0
        · have hy : ((N0 + 2 : ℕ) : ℝ) ≤ t / ht := by
            rwa [abs_of_nonneg (div_nonneg ht0 hht.le)] at hNh
          have hfl_ge : (N0 : ℤ) + 2 ≤ ⌊t / ht⌋ := Int.le_floor.mpr (by push_cast at hy ⊢; linarith)
          have hj_pos : 0 ≤ j := by
            rcases le_or_gt 0 j with h | h
            · exact h
            · exfalso; rw [abs_of_neg h] at hgt; omega
          simp only [ht0, ↓reduceIte]
          exact_mod_cast (abs_of_nonneg hj_pos).symm
        · have hy : t / ht ≤ -((N0 + 2 : ℕ) : ℝ) := by
            have h1 : ((N0 + 2 : ℕ) : ℝ) ≤ -(t / ht) := by
              rwa [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht0 hht.le)] at hNh
            linarith
          have hfl_le : ⌊t / ht⌋ ≤ -((N0 : ℤ) + 2) :=
            Int.floor_le_iff.mpr (by push_cast at hy ⊢; linarith)
          have hj_neg : j < 0 := by
            rcases lt_or_ge j 0 with h | h
            · exact h
            · exfalso; rw [abs_of_nonneg h] at hgt; omega
          have hnot0 : ¬ 0 ≤ t := by
            rcases eq_or_lt_of_le ht0 with rfl | hlt0
            · exfalso; norm_num at hNh; linarith
            · exact not_le.mpr hlt0
          simp only [hnot0, ↓reduceIte]
          exact_mod_cast (abs_of_neg hj_neg).symm
      dsimp only [glideCoeff]
      rw [dite_eq_right hnot, ← hsg]
      by_cases ht0 : 0 ≤ t
      · simp [sg, ht0, mul_assoc]
      · simp [sg, ht0]
    · have hj_le : |j| ≤ (N0 : ℤ) := not_lt.mp hgt
      have hbd := abs_le.mp hj_le
      have hge2 : 2 ≤ |t / ht - (j : ℝ)| := by
        rcases le_total 0 t with ht0 | ht0
        · have hy : (N0 : ℝ) + 2 ≤ t / ht := by
            have h1 : ((N0 + 2 : ℕ) : ℝ) ≤ t / ht := by
              rwa [abs_of_nonneg (div_nonneg ht0 hht.le)] at hNh
            push_cast at h1; exact h1
          have hjr : (j : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hbd.2
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hy : t / ht ≤ -((N0 : ℝ) + 2) := by
            have h1 : ((N0 + 2 : ℕ) : ℝ) ≤ -(t / ht) := by
              rwa [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht0 hht.le)] at hNh
            push_cast at h1; linarith
          have hjr : -(N0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hbd.1
          rw [abs_of_nonpos (by linarith)]; linarith
      rw [hψ0 _ hge2, mul_zero, mul_zero]
  have hflx : (⌊s / hs⌋ : ℝ) ≤ s / hs ∧ s / hs ≤ (⌊s / hs⌋ : ℝ) + 1 :=
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hfly : (⌊t / ht⌋ : ℝ) ≤ t / ht ∧ t / ht ≤ (⌊t / ht⌋ : ℝ) + 1 :=
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have sum4 (g : ℤ → ℝ) (m : ℤ) :
      ∑ k ∈ Finset.Icc (m - 1) (m + 2), g k = g (m - 1) + g m + g (m + 1) + g (m + 2) := by
    have hset : Finset.Icc (m - 1) (m + 2) = {m - 1, m, m + 1, m + 2} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  have hx_b3 : ∑ i ∈ Finset.Icc (⌊s / hs⌋ - 1) (⌊s / hs⌋ + 2), b3 (s / hs - i) = 1 := by
    rw [sum4]; push_cast; exact (b3_sum_unit_and_linear hflx.1 hflx.2).1
  have hx_b3d : ∑ i ∈ Finset.Icc (⌊s / hs⌋ - 1) (⌊s / hs⌋ + 2), b3d (s / hs - i) = 0 := by
    rw [sum4]; push_cast; exact (b3d_sum_const_and_linear hflx.1 hflx.2).1
  have hx_b3dd : ∑ i ∈ Finset.Icc (⌊s / hs⌋ - 1) (⌊s / hs⌋ + 2), b3dd (s / hs - i) = 0 := by
    rw [sum4]; push_cast; exact (b3dd_sum_const_and_linear hflx.1 hflx.2).1
  have hy_b3d_lin : ∑ j ∈ Finset.Icc (⌊t / ht⌋ - 1) (⌊t / ht⌋ + 2), (j : ℝ) * b3d (t / ht - j) =
      1 := by
    rw [sum4]
    have h := (b3d_sum_const_and_linear hfly.1 hfly.2).2
    simpa [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_ofNat] using h
  have hy_b3dd_lin : ∑ j ∈ Finset.Icc (⌊t / ht⌋ - 1) (⌊t / ht⌋ + 2), (j : ℝ) * b3dd (t / ht - j) =
      0 := by
    rw [sum4]
    have h := (b3dd_sum_const_and_linear hfly.1 hfly.2).2
    simpa [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_ofNat] using h
  have hsum_simp (φ ψ : ℝ → ℝ) (hψ0 : ∀ z : ℝ, 2 ≤ |z| → ψ z = 0) :
      splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) φ ψ (s / hs) (t / ht) =
        sg * (B * ht) * (∑ i ∈ Finset.Icc (⌊s / hs⌋ - 1) (⌊s / hs⌋ + 2), φ (s / hs - i)) *
          (∑ j ∈ Finset.Icc (⌊t / ht⌋ - 1) (⌊t / ht⌋ + 2), (j : ℝ) * ψ (t / ht - j)) := by
    dsimp only [splineSum2D]
    calc ∑ i ∈ Finset.Icc (⌊s / hs⌋ - 1) (⌊s / hs⌋ + 2),
          ∑ j ∈ Finset.Icc (⌊t / ht⌋ - 1) (⌊t / ht⌋ + 2),
            glideCoeff Mh N0 (B * ht) Vtab i j * φ (s / hs - i) * ψ (t / ht - j)
        = ∑ i ∈ Finset.Icc (⌊s / hs⌋ - 1) (⌊s / hs⌋ + 2),
            ∑ j ∈ Finset.Icc (⌊t / ht⌋ - 1) (⌊t / ht⌋ + 2),
              φ (s / hs - i) * (glideCoeff Mh N0 (B * ht) Vtab i j * ψ (t / ht - j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i ∈ Finset.Icc (⌊s / hs⌋ - 1) (⌊s / hs⌋ + 2),
            ∑ j ∈ Finset.Icc (⌊t / ht⌋ - 1) (⌊t / ht⌋ + 2),
              φ (s / hs - i) * (sg * (B * ht) * (j : ℝ) * ψ (t / ht - j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hcoeff_j ψ hψ0 i j hj]
      _ = ∑ i ∈ Finset.Icc (⌊s / hs⌋ - 1) (⌊s / hs⌋ + 2),
            (sg * (B * ht) * φ (s / hs - i)) *
              (∑ j ∈ Finset.Icc (⌊t / ht⌋ - 1) (⌊t / ht⌋ + 2), (j : ℝ) * ψ (t / ht - j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [glideUs, hsum_simp b3d b3 (fun _ ↦ b3_eq_zero_of_abs_ge_two), hx_b3d, mul_zero,
      zero_mul, mul_zero, add_zero]
  · rw [glideUt, hsum_simp b3 b3d (fun _ ↦ b3d_eq_zero_of_abs_ge_two), hx_b3, hy_b3d_lin]
    field_simp [hht.ne']
  · rw [glideUss, hsum_simp b3dd b3 (fun _ ↦ b3_eq_zero_of_abs_ge_two), hx_b3dd, mul_zero,
      zero_mul, mul_zero]
  · rw [glideUst, hsum_simp b3d b3d (fun _ ↦ b3d_eq_zero_of_abs_ge_two), hx_b3d, mul_zero,
      zero_mul, mul_zero]
  · rw [glideUtt, hsum_simp b3 b3dd (fun _ ↦ b3dd_eq_zero_of_abs_ge_two), hx_b3, hy_b3dd_lin,
      mul_zero, mul_zero]

theorem glideU_periodic_derivs {Mh N0 : ℕ} (hM : 0 < Mh) {hs ht c_drift B : ℝ}
    (hhs : 0 < hs) (_hht : 0 < ht) (Vtab : Fin Mh → Fin (2 * N0 + 1) → ℝ)
    (s t : ℝ) :
    let S : ℝ := (Mh : ℝ) * hs
    let q : ℤ := ⌊s / S⌋
    let s₀ : ℝ := s - (q : ℝ) * S
    let t₀ : ℝ := if Even q then t else -t
    let sg : ℝ := if Even q then 1 else -1
    0 ≤ s₀ ∧ s₀ ≤ S ∧
    glideUs Mh N0 hs ht c_drift B Vtab s t = glideUs Mh N0 hs ht c_drift B Vtab s₀ t₀ ∧
    glideUt Mh N0 hs ht B Vtab s t = sg * glideUt Mh N0 hs ht B Vtab s₀ t₀ ∧
    glideUss Mh N0 hs ht B Vtab s t = glideUss Mh N0 hs ht B Vtab s₀ t₀ ∧
    glideUst Mh N0 hs ht B Vtab s t = sg * glideUst Mh N0 hs ht B Vtab s₀ t₀ ∧
    glideUtt Mh N0 hs ht B Vtab s t = glideUtt Mh N0 hs ht B Vtab s₀ t₀ := by
  intro S q s₀ t₀ sg
  have hS : 0 < S := mul_pos (by exact_mod_cast hM) hhs
  have hs0_ge : 0 ≤ s₀ := by
    have hfl : (q : ℝ) * S ≤ s := (le_div_iff₀ hS).mp (Int.floor_le _)
    dsimp [s₀]; linarith
  have hs0_le : s₀ ≤ S := by
    have hlt : s < ((q : ℝ) + 1) * S := (div_lt_iff₀ hS).mp (Int.lt_floor_add_one _)
    dsimp [s₀]; linarith
  have hx_shift : s / hs = s₀ / hs + (q * (Mh : ℤ) : ℤ) := by
    dsimp [s₀, S]; push_cast; field_simp [hhs.ne']; ring
  have hshift_q (k : ℤ) : ∀ i j : ℤ,
      glideCoeff Mh N0 (B * ht) Vtab (i + k * (Mh : ℤ)) (if Even k then j else -j) =
        glideCoeff Mh N0 (B * ht) Vtab i j := by
    intro i j
    have hind : ∀ n : ℕ, ∀ i j : ℤ,
        glideCoeff Mh N0 (B * ht) Vtab (i + (n : ℤ) * (Mh : ℤ))
          (if Even (n : ℤ) then j else -j) = glideCoeff Mh N0 (B * ht) Vtab i j := by
      intro n
      induction n with
      | zero => intro i j; simp
      | succ n ih =>
          intro i j
          have hev : Even ((n + 1 : ℕ) : ℤ) ↔ ¬ Even (n : ℤ) := by
            push_cast; exact Int.even_add_one
          have h1 : i + ((n + 1 : ℕ) : ℤ) * (Mh : ℤ) =
              (i + (n : ℤ) * (Mh : ℤ)) + (Mh : ℤ) := by push_cast; ring
          rw [h1]
          by_cases hE : Even (n : ℤ)
          · simp only [hev.not.mpr (not_not.mpr hE), ↓reduceIte]
            rw [glideCoeff_shift hM]
            simpa [hE] using ih i j
          · have hE1 : Even ((n + 1 : ℕ) : ℤ) := hev.mpr hE
            simp only [hE1, ↓reduceIte]
            have h2 := glideCoeff_shift hM (B * ht) Vtab (i + (n : ℤ) * (Mh : ℤ)) (-j)
            simp only [neg_neg] at h2
            rw [h2]
            simpa [hE] using ih i j
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hind n i j
    · by_cases hE : Even (-(n : ℤ))
      · have hEn : Even (n : ℤ) := even_neg.mp hE
        simp only [hE, ↓reduceIte]
        have heq := hind n (i + -(n : ℤ) * (Mh : ℤ)) j
        simp only [hEn, ↓reduceIte] at heq
        convert heq.symm using 2; ring
      · have hEn : ¬ Even (n : ℤ) := fun h ↦ hE (even_neg.mpr h)
        simp only [hE, ↓reduceIte]
        have heq := hind n (i + -(n : ℤ) * (Mh : ℤ)) (-j)
        simp only [hEn, ↓reduceIte, neg_neg] at heq
        convert heq.symm using 2; ring
  have hsum_rel (φ ψ : ℝ → ℝ) (hφ : ∀ z, 2 ≤ |z| → φ z = 0)
      (hψ : ∀ z, 2 ≤ |z| → ψ z = 0) (s_ψ : ℝ) (hψ_sym : ∀ z, ψ (-z) = s_ψ * ψ z) :
      splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) φ ψ (s / hs) (t / ht) =
        (if Even q then 1 else s_ψ) *
          splineSum2D (glideCoeff Mh N0 (B * ht) Vtab) φ ψ (s₀ / hs) (t₀ / ht) := by
    by_cases hE : Even q
    · simp only [hE, ↓reduceIte, one_mul]
      have ht_eq : t₀ = t := by simp [t₀, hE]
      rw [ht_eq, hx_shift]
      have hs1 := splineSum2D_eq_Icc (glideCoeff Mh N0 (B * ht) Vtab) hφ hψ
        (x := s₀ / hs + (q * (Mh : ℤ) : ℤ)) (y := t / ht)
        (A := ⌊s₀ / hs⌋ + q * (Mh : ℤ) - 1) (B := ⌊s₀ / hs⌋ + q * (Mh : ℤ) + 2)
        (C := ⌊t / ht⌋ - 1) (D := ⌊t / ht⌋ + 2)
        (by rw [Int.floor_add_intCast])
        (by rw [Int.floor_add_intCast]) le_rfl le_rfl
      rw [hs1]; dsimp only [splineSum2D]
      refine Finset.sum_bij (fun i _ ↦ i - q * (Mh : ℤ)) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; omega
      · intro i hi; refine ⟨i + q * (Mh : ℤ), ?_, by omega⟩; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro i _
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hc := hshift_q q (i - q * (Mh : ℤ)) j
        simp only [sub_add_cancel, hE, ↓reduceIte] at hc
        have hb1 : s₀ / hs + ((q * (Mh : ℤ) : ℤ) : ℝ) - (i : ℝ) =
            s₀ / hs - ((i - q * (Mh : ℤ) : ℤ) : ℝ) := by push_cast; ring
        rw [hc, hb1]
    · simp only [hE, ↓reduceIte]
      have ht_eq : t₀ = -t := by simp [t₀, hE]
      rw [ht_eq, hx_shift]
      have hneg_y : (-t) / ht = -(t / ht) := by ring
      rw [hneg_y]
      have hy_lo : (⌊t / ht⌋ : ℝ) - 1 < t / ht := by linarith [Int.floor_le (t / ht)]
      have hy_hi : t / ht < (⌊t / ht⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / ht)
      have hfl_ny_lo : -(⌊t / ht⌋ + 1) ≤ ⌊-(t / ht)⌋ := Int.le_floor.mpr (by push_cast; linarith)
      have hfl_ny_hi : ⌊-(t / ht)⌋ ≤ -⌊t / ht⌋ :=
        Int.floor_le_iff.mpr (by push_cast; linarith [Int.floor_le (t / ht)])
      have hs1 := splineSum2D_eq_Icc (glideCoeff Mh N0 (B * ht) Vtab) hφ hψ
        (x := s₀ / hs + (q * (Mh : ℤ) : ℤ)) (y := t / ht)
        (A := ⌊s₀ / hs⌋ + q * (Mh : ℤ) - 1) (B := ⌊s₀ / hs⌋ + q * (Mh : ℤ) + 2)
        (C := ⌊t / ht⌋ - 2) (D := ⌊t / ht⌋ + 2)
        (by rw [Int.floor_add_intCast])
        (by rw [Int.floor_add_intCast]) (by omega) le_rfl
      have hs2 := splineSum2D_eq_Icc (glideCoeff Mh N0 (B * ht) Vtab) hφ hψ
        (x := s₀ / hs) (y := -(t / ht))
        (A := ⌊s₀ / hs⌋ - 1) (B := ⌊s₀ / hs⌋ + 2)
        (C := -(⌊t / ht⌋ + 2)) (D := -(⌊t / ht⌋ - 2))
        le_rfl le_rfl (by omega) (by omega)
      rw [hs1, hs2, Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ i - q * (Mh : ℤ)) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; omega
      · intro i hi; refine ⟨i + q * (Mh : ℤ), ?_, by omega⟩; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro i _
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ -j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro j hj; refine ⟨-j, ?_, by omega⟩; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j _
          have hc := hshift_q q (i - q * (Mh : ℤ)) (-j)
          simp only [sub_add_cancel, hE, ↓reduceIte, neg_neg] at hc
          have hb1 : s₀ / hs + ((q * (Mh : ℤ) : ℤ) : ℝ) - (i : ℝ) =
              s₀ / hs - ((i - q * (Mh : ℤ) : ℤ) : ℝ) := by push_cast; ring
          have hb2 : t / ht - (j : ℝ) = -(-(t / ht) - ((-j : ℤ) : ℝ)) := by push_cast; ring
          rw [hc, hb1, hb2, hψ_sym]; ring
  refine ⟨hs0_ge, hs0_le, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [glideUs]
    rw [hsum_rel b3d b3 (fun _ ↦ b3d_eq_zero_of_abs_ge_two) (fun _ ↦ b3_eq_zero_of_abs_ge_two) 1
      (fun z ↦ by rw [b3_neg, one_mul])]
    by_cases hE : Even q <;> simp [hE]
  · dsimp only [glideUt]
    rw [hsum_rel b3 b3d (fun _ ↦ b3_eq_zero_of_abs_ge_two) (fun _ ↦ b3d_eq_zero_of_abs_ge_two) (-1)
      (fun z ↦ by rw [b3d_neg]; ring)]
    by_cases hE : Even q <;> simp [sg, hE, mul_left_comm, mul_comm]
  · dsimp only [glideUss]
    rw [hsum_rel b3dd b3 (fun _ ↦ b3dd_eq_zero_of_abs_ge_two) (fun _ ↦ b3_eq_zero_of_abs_ge_two) 1
      (fun z ↦ by rw [b3_neg, one_mul])]
    by_cases hE : Even q <;> simp [hE]
  · dsimp only [glideUst]
    rw [hsum_rel b3d b3d (fun _ ↦ b3d_eq_zero_of_abs_ge_two) (fun _ ↦ b3d_eq_zero_of_abs_ge_two)
      (-1) (fun z ↦ by rw [b3d_neg]; ring)]
    by_cases hE : Even q <;> simp [sg, hE, mul_left_comm, mul_comm]
  · dsimp only [glideUtt]
    rw [hsum_rel b3 b3dd (fun _ ↦ b3_eq_zero_of_abs_ge_two) (fun _ ↦ b3dd_eq_zero_of_abs_ge_two) 1
      (fun z ↦ by rw [b3dd_neg, one_mul])]
    by_cases hE : Even q <;> simp [hE]

end Papers.arxiv_2305_18471
