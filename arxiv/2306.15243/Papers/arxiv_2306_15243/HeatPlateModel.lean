module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ning and Taylor McDonnell,
   "Automating Steady and Unsteady Adjoints: Efficiently Utilizing Implicit and Algorithmic
   Differentiation", arXiv:2306.15243 (v1), https://arxiv.org/abs/2306.15243. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15243.NonlinearAdjoint
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spatial Semi-Discretization of the 2D Thin-Plate Convective-Radiative Heat Equation

This module formalizes the 2D thin-plate heat-transfer spatial semi-discretization from
Sections 3.2 and 3.3 (`\label{sec:unsteady}`, lines 497–523) of Ning and McDonnell,
*Automating Steady and Unsteady Adjoints: Efficiently Utilizing Implicit and Algorithmic
Differentiation* (`arXiv:2306.15243`).

An `n × n` Cartesian grid (`3 ≤ n`) with insulated zero-Neumann left, right, and top edges and a
prescribed Dirichlet temperature profile `u : Fin n → ℝ` along the bottom edge yields
`(n - 2) × (n - 2)` interior state variables `y : PlateInterior n → ℝ` governed by
`dT_{i,j}/dt = c (T_{i+1,j} + T_{i-1,j} + T_{i,j+1} + T_{i,j-1} - 4 T_{i,j}) - β (T_{i,j} - T_a)
- γ (T_{i,j}^4 - T_a^4)`, where `c = α / δ^2` under uniform grid spacing `δ`.

## Main declarations

* `PlateInterior`, `plateFullGrid`, `plateFullGrid_interior`, `plateFullGrid_bottom`,
  `plateFullGrid_left`, `plateFullGrid_right`, `plateFullGrid_top`, `plateFullGrid_const`:
  interior grid index type `Fin (n - 2) × Fin (n - 2)` and full `n × n` grid reconstruction
  satisfying the bottom Dirichlet and left/right/top Neumann boundary conditions.
* `plateLaplacian`, `plateLaplacian_add`, `plateLaplacian_smul`,
  `dotProduct_plateLaplacian_zero_symm`, `dotProduct_plateLaplacian_zero_nonpos`: discrete 5-point
  Laplacian, linearity, symmetry, and negative semidefiniteness via discrete summation by parts.
* `heatPlateRhs`, `contDiff_uncurry_heatPlateRhs`, `heatPlateRhs_const_eq_zero`,
  `stateJac_heatPlateRhs_mulVec`, `isSymm_stateJac_heatPlateRhs`,
  `posDef_neg_stateJac_heatPlateRhs`: semi-discrete ODE right-hand side, $C^\infty$ smoothness,
  ambient thermal equilibrium, exact state Jacobian action, symmetry, and strict negative
  definiteness at non-negative temperatures (`0 ≤ condCoeff`, `0 < beta`, `0 ≤ gamma`).
* `paperPlateAlpha`, `paperPlateBeta`, `paperPlateGamma`, `paperPlateTa`, `paperBottomProfile`,
  `heatPlateRhs_eq516_ne_eq506`: physical constants and linear boundary temperature gradient from
  Section 3.2 (line 523), plus the `α / δ^2` vs `α / δ` scaling discrepancy in Eq. (516).

## Source correspondence

Corresponds to `implicitad.tex`, Section 3.2 (lines 497–523):
* Eq. (499) & Eq. (505) (2D convective-radiative heat PDE and grid ODEs): `PlateInterior`,
  `heatPlateRhs`, `contDiff_uncurry_heatPlateRhs`, `heatPlateRhs_const_eq_zero`.
* Boundary conditions (line 521: insulated left/right/top edges, bottom Dirichlet control):
  `plateFullGrid`, `plateFullGrid_interior`, `plateFullGrid_bottom`, `plateFullGrid_left`,
  `plateFullGrid_right`, `plateFullGrid_top`.
* Benchmark parameters and bottom temperature profile (line 523): `paperPlateAlpha`,
  `paperPlateBeta`, `paperPlateGamma`, `paperPlateTa`, `paperBottomProfile`.

## Formalization Notes

* Eq. (516) (`implicitad.tex`, line 516) writes `α / δ` in place of
  `α / δ^2` when substituting uniform grid spacing `Δx_{i,j} = Δy_{i,j} = δ` into Eq. (506).
  See `heatPlateRhs_eq516_ne_eq506` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2306_15243

open AdjointSensitivity Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Grid Reconstruction with Neumann and Dirichlet Boundary Conditions -/

section PlateGrid

/-- Interior `(n - 2) × (n - 2)` grid indices of an `n × n` plate (`3 ≤ n`). -/
abbrev PlateInterior (n : ℕ) := Fin (n - 2) × Fin (n - 2)

/-- Reconstruct the full `n × n` grid temperature field from bottom-row Dirichlet controls
`u : Fin n → ℝ` and interior temperatures `y : PlateInterior n → ℝ`, enforcing zero-Neumann
conditions on the top (`r = 0`), left (`c = 0`), and right (`c = n - 1`) boundaries
(Section 3.2, line 521; returns `0` when `n < 3`). -/
def plateFullGrid (n : ℕ) (u : Fin n → ℝ) (y : PlateInterior n → ℝ) (r c : Fin n) : ℝ :=
  if hn : 3 ≤ n then
    if hr : r.1 = n - 1 then
      u c
    else
      let ir : Fin (n - 2) := if hr0 : r.1 = 0 then ⟨0, by omega⟩ else ⟨r.1 - 1, by omega⟩
      let ic : Fin (n - 2) :=
        if hc0 : c.1 = 0 then ⟨0, by omega⟩
        else if hcn : c.1 = n - 1 then ⟨n - 3, by omega⟩
        else ⟨c.1 - 1, by omega⟩
      y (ir, ic)
  else 0

/-- At interior grid points `(i + 1, j + 1)`, `plateFullGrid` recovers `y (i, j)`. -/
@[simp] theorem plateFullGrid_interior {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ)
    (y : PlateInterior n → ℝ) (i j : Fin (n - 2)) :
    plateFullGrid n u y ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ = y (i, j) := by
  have hi : i.1 < n - 2 := i.isLt
  have hj : j.1 < n - 2 := j.isLt
  simp only [plateFullGrid, dite_eq_left hn]
  have h1 : ¬ (i.1 + 1 = n - 1) := by omega
  have h2 : ¬ (i.1 + 1 = 0) := by omega
  have h3 : ¬ (j.1 + 1 = 0) := by omega
  have h4 : ¬ (j.1 + 1 = n - 1) := by omega
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
  congr 1

/-- Along the bottom row `r = n - 1`, `plateFullGrid` equals the Dirichlet control `u c`. -/
@[simp] theorem plateFullGrid_bottom {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ)
    (y : PlateInterior n → ℝ) (c : Fin n) :
    plateFullGrid n u y ⟨n - 1, by omega⟩ c = u c := by
  simp [plateFullGrid, dite_eq_left hn]

/-- Along the left edge `c = 0` (`r < n - 1`), `plateFullGrid` satisfies `T_{r, 0} = T_{r, 1}`. -/
theorem plateFullGrid_left {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ)
    (y : PlateInterior n → ℝ) {r : Fin n} (hr : r.1 < n - 1) :
    plateFullGrid n u y r ⟨0, by omega⟩ = plateFullGrid n u y r ⟨1, by omega⟩ := by
  have hr' : ¬ (r.1 = n - 1) := by omega
  have h1 : ¬ ((1 : ℕ) = 0) := by omega
  have h2 : ¬ ((1 : ℕ) = n - 1) := by omega
  simp only [plateFullGrid, dite_eq_left hn, dite_eq_right hr', ↓reduceDIte,
    dite_eq_right h1, dite_eq_right h2]

/-- Along the right edge `c = n - 1` (`r < n - 1`), `plateFullGrid` satisfies
`T_{r, n - 1} = T_{r, n - 2}`. -/
theorem plateFullGrid_right {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ)
    (y : PlateInterior n → ℝ) {r : Fin n} (hr : r.1 < n - 1) :
    plateFullGrid n u y r ⟨n - 1, by omega⟩ = plateFullGrid n u y r ⟨n - 2, by omega⟩ := by
  have hr' : ¬ (r.1 = n - 1) := by omega
  have h0 : ¬ (n - 1 = 0) := by omega
  have h1 : ¬ (n - 2 = 0) := by omega
  have h2 : ¬ (n - 2 = n - 1) := by omega
  simp only [plateFullGrid, dite_eq_left hn, dite_eq_right hr', dite_eq_right h0, ↓reduceDIte,
    dite_eq_right h1, dite_eq_right h2]
  congr 2

/-- Along the top edge `r = 0`, `plateFullGrid` satisfies `T_{0, c} = T_{1, c}`. -/
theorem plateFullGrid_top {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ)
    (y : PlateInterior n → ℝ) (c : Fin n) :
    plateFullGrid n u y ⟨0, by omega⟩ c = plateFullGrid n u y ⟨1, by omega⟩ c := by
  have h0 : ¬ ((0 : ℕ) = n - 1) := by omega
  have h1 : ¬ ((1 : ℕ) = n - 1) := by omega
  have h2 : ¬ ((1 : ℕ) = 0) := by omega
  simp only [plateFullGrid, dite_eq_left hn, dite_eq_right h0, dite_eq_right h1, ↓reduceDIte,
    dite_eq_right h2]

/-- Uniform boundary and interior temperatures reconstruct to a constant grid. -/
theorem plateFullGrid_const {n : ℕ} (hn : 3 ≤ n) (c₀ : ℝ) (r c : Fin n) :
    plateFullGrid n (fun _ ↦ c₀) (fun _ ↦ c₀) r c = c₀ := by
  simp only [plateFullGrid, dite_eq_left hn]
  split_ifs <;> rfl

/-- `plateFullGrid` is additive in `(u, y)`. -/
theorem plateFullGrid_add (n : ℕ) (u₁ u₂ : Fin n → ℝ) (y₁ y₂ : PlateInterior n → ℝ) (r c : Fin n) :
    plateFullGrid n (u₁ + u₂) (y₁ + y₂) r c =
      plateFullGrid n u₁ y₁ r c + plateFullGrid n u₂ y₂ r c := by
  simp only [plateFullGrid]
  split_ifs <;> simp

/-- `plateFullGrid` is homogeneous in `(u, y)`. -/
theorem plateFullGrid_smul (n : ℕ) (a : ℝ) (u : Fin n → ℝ) (y : PlateInterior n → ℝ) (r c : Fin n) :
    plateFullGrid n (a • u) (a • y) r c = a * plateFullGrid n u y r c := by
  simp only [plateFullGrid]
  split_ifs <;> simp

end PlateGrid

/-! ### 2. Discrete 5-Point Laplacian: Linearity, Symmetry, and Negative Semidefiniteness -/

section PlateLaplacian

/-- Discrete 5-point stencil `T_{r+1,c} + T_{r-1,c} + T_{r,c+1} + T_{r,c-1} - 4 T_{r,c}` at
interior node `(i + 1, j + 1)` (`3 ≤ n`, returning `0` when `n < 3`). -/
def plateLaplacian (n : ℕ) (u : Fin n → ℝ) (y : PlateInterior n → ℝ) (p : PlateInterior n) : ℝ :=
  if hn : 3 ≤ n then
    have hi : p.1.1 < n - 2 := p.1.isLt
    have hj : p.2.1 < n - 2 := p.2.isLt
    let T := plateFullGrid n u y
    T ⟨p.1.1 + 1 + 1, by omega⟩ ⟨p.2.1 + 1, by omega⟩ +
      T ⟨p.1.1 + 1 - 1, by omega⟩ ⟨p.2.1 + 1, by omega⟩ +
      T ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1 + 1 + 1, by omega⟩ +
      T ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1 + 1 - 1, by omega⟩ -
      4 * T ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1 + 1, by omega⟩
  else 0

/-- `plateLaplacian` is additive in `(u, y)`. -/
theorem plateLaplacian_add (n : ℕ) (u₁ u₂ : Fin n → ℝ) (y₁ y₂ : PlateInterior n → ℝ)
    (p : PlateInterior n) :
    plateLaplacian n (u₁ + u₂) (y₁ + y₂) p =
      plateLaplacian n u₁ y₁ p + plateLaplacian n u₂ y₂ p := by
  simp only [plateLaplacian]
  split_ifs with hn
  · simp only [plateFullGrid_add]; ring
  · ring

/-- `plateLaplacian` is scalar-homogeneous in `(u, y)`. -/
theorem plateLaplacian_smul (n : ℕ) (a : ℝ) (u : Fin n → ℝ) (y : PlateInterior n → ℝ)
    (p : PlateInterior n) :
    plateLaplacian n (a • u) (a • y) p = a * plateLaplacian n u y p := by
  simp only [plateLaplacian]
  split_ifs with hn
  · simp only [plateFullGrid_smul]; ring
  · ring

/-- On constant states and controls, `plateLaplacian` vanishes identically. -/
theorem plateLaplacian_const {n : ℕ} (hn : 3 ≤ n) (c₀ : ℝ) (p : PlateInterior n) :
    plateLaplacian n (fun _ ↦ c₀) (fun _ ↦ c₀) p = 0 := by
  simp only [plateLaplacian, dite_eq_left hn, plateFullGrid_const hn]
  ring

private lemma plateLaplacian_zero_split {n : ℕ} (hn : 3 ≤ n) (v : PlateInterior n → ℝ)
    (i j : Fin (n - 2)) :
    plateLaplacian n 0 v (i, j) =
      ((if h : i.1 + 1 < n - 2 then v (⟨i.1 + 1, h⟩, j) - v (i, j) else -v (i, j)) +
       (if h : 0 < i.1 then v (⟨i.1 - 1, by omega⟩, j) - v (i, j) else 0)) +
      ((if h : j.1 + 1 < n - 2 then v (i, ⟨j.1 + 1, h⟩) - v (i, j) else 0) +
       (if h : 0 < j.1 then v (i, ⟨j.1 - 1, by omega⟩) - v (i, j) else 0)) := by
  have hi : i.1 < n - 2 := i.isLt
  have hj : j.1 < n - 2 := j.isLt
  have hcenter : plateFullGrid n 0 v ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ = v (i, j) :=
    plateFullGrid_interior hn 0 v i j
  have hsouth : plateFullGrid n 0 v ⟨i.1 + 1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ =
      if h : i.1 + 1 < n - 2 then v (⟨i.1 + 1, h⟩, j) else 0 := by
    by_cases h : i.1 + 1 < n - 2
    · rw [dite_eq_left h]
      exact plateFullGrid_interior hn 0 v ⟨i.1 + 1, h⟩ j
    · rw [dite_eq_right h]
      have heq : (⟨i.1 + 1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
      rw [heq, plateFullGrid_bottom hn]; rfl
  have hnorth : plateFullGrid n 0 v ⟨i.1 + 1 - 1, by omega⟩ ⟨j.1 + 1, by omega⟩ =
      if h : 0 < i.1 then v (⟨i.1 - 1, by omega⟩, j) else v (i, j) := by
    by_cases h : 0 < i.1
    · rw [dite_eq_left h]
      have heq : (⟨i.1 + 1 - 1, by omega⟩ : Fin n) = ⟨i.1 - 1 + 1, by omega⟩ := by
        ext; dsimp; omega
      rw [heq]
      exact plateFullGrid_interior hn 0 v ⟨i.1 - 1, by omega⟩ j
    · rw [dite_eq_right h]
      have hi0 : i = ⟨0, by omega⟩ := by ext; dsimp; omega
      have heq : (⟨i.1 + 1 - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by ext; dsimp; omega
      rw [heq, plateFullGrid_top hn]
      have heq1 : (⟨1, by omega⟩ : Fin n) = ⟨i.1 + 1, by omega⟩ := by ext; dsimp; omega
      rw [heq1, hcenter]
  have heast : plateFullGrid n 0 v ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1 + 1, by omega⟩ =
      if h : j.1 + 1 < n - 2 then v (i, ⟨j.1 + 1, h⟩) else v (i, j) := by
    by_cases h : j.1 + 1 < n - 2
    · rw [dite_eq_left h]
      exact plateFullGrid_interior hn 0 v i ⟨j.1 + 1, h⟩
    · rw [dite_eq_right h]
      have hjend : j = ⟨n - 3, by omega⟩ := by ext; dsimp; omega
      have heq : (⟨j.1 + 1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
      rw [heq, plateFullGrid_right hn 0 v (by dsimp; omega)]
      have heq2 : (⟨n - 2, by omega⟩ : Fin n) = ⟨j.1 + 1, by omega⟩ := by ext; dsimp; omega
      rw [heq2, hcenter]
  have hwest : plateFullGrid n 0 v ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1 - 1, by omega⟩ =
      if h : 0 < j.1 then v (i, ⟨j.1 - 1, by omega⟩) else v (i, j) := by
    by_cases h : 0 < j.1
    · rw [dite_eq_left h]
      have heq : (⟨j.1 + 1 - 1, by omega⟩ : Fin n) = ⟨j.1 - 1 + 1, by omega⟩ := by
        ext; dsimp; omega
      rw [heq]
      exact plateFullGrid_interior hn 0 v i ⟨j.1 - 1, by omega⟩
    · rw [dite_eq_right h]
      have hj0 : j = ⟨0, by omega⟩ := by ext; dsimp; omega
      have heq : (⟨j.1 + 1 - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by ext; dsimp; omega
      rw [heq, plateFullGrid_left hn 0 v (by dsimp; omega)]
      have heq1 : (⟨1, by omega⟩ : Fin n) = ⟨j.1 + 1, by omega⟩ := by ext; dsimp; omega
      rw [heq1, hcenter]
  simp only [plateLaplacian, dite_eq_left hn]
  rw [hsouth, hnorth, heast, hwest, hcenter]
  split_ifs <;> ring

private lemma dotProduct_plateLaplacian_zero_formula {n : ℕ} (hn : 3 ≤ n)
    (w v : PlateInterior n → ℝ) :
    w ⬝ᵥ plateLaplacian n 0 v =
      -(∑ i : Fin (n - 2), ∑ j : Fin (n - 3),
          (w (i, ⟨j.1 + 1, by omega⟩) - w (i, ⟨j.1, by omega⟩)) *
            (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩)) +
        ∑ i : Fin (n - 3), ∑ j : Fin (n - 2),
          (w (⟨i.1 + 1, by omega⟩, j) - w (⟨i.1, by omega⟩, j)) *
            (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) +
        ∑ j : Fin (n - 2), w (⟨n - 3, by omega⟩, j) * v (⟨n - 3, by omega⟩, j)) := by
  have h1d : ∀ (m : ℕ) (a b : Fin m → ℝ),
      ∑ k : Fin m, a k *
        ((if h : k.1 + 1 < m then b ⟨k.1 + 1, h⟩ - b k else 0) +
         (if h : 0 < k.1 then b ⟨k.1 - 1, by omega⟩ - b k else 0)) =
      -(∑ k : Fin (m - 1),
          (a ⟨k.1 + 1, by omega⟩ - a ⟨k.1, by omega⟩) *
            (b ⟨k.1 + 1, by omega⟩ - b ⟨k.1, by omega⟩)) := by
    intro m a b
    cases m with
    | zero => simp
    | succ N =>
      simp only [mul_add, Finset.sum_add_distrib]
      have hfwd : ∑ k : Fin (N + 1), a k *
          (if h : k.1 + 1 < N + 1 then b ⟨k.1 + 1, h⟩ - b k else 0) =
          ∑ k : Fin N, a ⟨k.1, by omega⟩ *
            (b ⟨k.1 + 1, by omega⟩ - b ⟨k.1, by omega⟩) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : (Fin.castSucc k).1 + 1 < N + 1 := by simp
        rw [dite_eq_left hk]
        rfl
      have hbwd : ∑ k : Fin (N + 1), a k *
          (if h : 0 < k.1 then b ⟨k.1 - 1, by omega⟩ - b k else 0) =
          ∑ k : Fin N, a ⟨k.1 + 1, by omega⟩ *
            (b ⟨k.1, by omega⟩ - b ⟨k.1 + 1, by omega⟩) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : 0 < (Fin.succ k).1 := Nat.succ_pos _
        rw [dite_eq_left hk]
        rfl
      rw [hfwd, hbwd, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h1d_dir : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m → ℝ),
      ∑ k : Fin m, a k *
        ((if h : k.1 + 1 < m then b ⟨k.1 + 1, h⟩ - b k else -b k) +
         (if h : 0 < k.1 then b ⟨k.1 - 1, by omega⟩ - b k else 0)) =
      -(∑ k : Fin (m - 1),
          (a ⟨k.1 + 1, by omega⟩ - a ⟨k.1, by omega⟩) *
            (b ⟨k.1 + 1, by omega⟩ - b ⟨k.1, by omega⟩) +
        a ⟨m - 1, by omega⟩ * b ⟨m - 1, by omega⟩) := by
    intro m hm a b
    cases m with
    | zero => omega
    | succ N =>
      have hneu := h1d (N + 1) a b
      have hsplit : ∑ k : Fin (N + 1), a k *
          ((if h : k.1 + 1 < N + 1 then b ⟨k.1 + 1, h⟩ - b k else -b k) +
           (if h : 0 < k.1 then b ⟨k.1 - 1, by omega⟩ - b k else 0)) =
          (∑ k : Fin (N + 1), a k *
            ((if h : k.1 + 1 < N + 1 then b ⟨k.1 + 1, h⟩ - b k else 0) +
             (if h : 0 < k.1 then b ⟨k.1 - 1, by omega⟩ - b k else 0))) -
          a ⟨N, by omega⟩ * b ⟨N, by omega⟩ := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hcast : ∀ k : Fin N,
            a (Fin.castSucc k) *
              ((if h : (Fin.castSucc k).1 + 1 < N + 1 then
                  b ⟨(Fin.castSucc k).1 + 1, h⟩ - b (Fin.castSucc k) else -b (Fin.castSucc k)) +
               (if h : 0 < (Fin.castSucc k).1 then
                  b ⟨(Fin.castSucc k).1 - 1, by omega⟩ - b (Fin.castSucc k) else 0)) =
            a (Fin.castSucc k) *
              ((if h : (Fin.castSucc k).1 + 1 < N + 1 then
                  b ⟨(Fin.castSucc k).1 + 1, h⟩ - b (Fin.castSucc k) else 0) +
               (if h : 0 < (Fin.castSucc k).1 then
                  b ⟨(Fin.castSucc k).1 - 1, by omega⟩ - b (Fin.castSucc k) else 0)) := by
          intro k
          have hk : (Fin.castSucc k).1 + 1 < N + 1 := by simp
          rw [dite_eq_left hk, dite_eq_left hk]
        simp_rw [hcast]
        have hlast : a (Fin.last N) *
            ((if h : (Fin.last N).1 + 1 < N + 1 then
                b ⟨(Fin.last N).1 + 1, h⟩ - b (Fin.last N) else -b (Fin.last N)) +
             (if h : 0 < (Fin.last N).1 then
                b ⟨(Fin.last N).1 - 1, by omega⟩ - b (Fin.last N) else 0)) =
            a (Fin.last N) *
              ((if h : (Fin.last N).1 + 1 < N + 1 then
                  b ⟨(Fin.last N).1 + 1, h⟩ - b (Fin.last N) else 0) +
               (if h : 0 < (Fin.last N).1 then
                  b ⟨(Fin.last N).1 - 1, by omega⟩ - b (Fin.last N) else 0)) -
            a ⟨N, by omega⟩ * b ⟨N, by omega⟩ := by
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
          have hfl : a (Fin.last N) = a ⟨N, by omega⟩ := rfl
          have hflb : b (Fin.last N) = b ⟨N, by omega⟩ := rfl
          rw [hfl, hflb]
          ring
        rw [hlast]; ring
      rw [hsplit, hneu]
      have hN : (⟨N + 1 - 1, by omega⟩ : Fin (N + 1)) = ⟨N, by omega⟩ := by ext; simp
      rw [hN]
      linarith
  rw [dotProduct, Fintype.sum_prod_type]
  simp_rw [plateLaplacian_zero_split hn]
  have hdecomp : ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), w (i, j) *
      (((if h : i.1 + 1 < n - 2 then v (⟨i.1 + 1, h⟩, j) - v (i, j) else -v (i, j)) +
        (if h : 0 < i.1 then v (⟨i.1 - 1, by omega⟩, j) - v (i, j) else 0)) +
       ((if h : j.1 + 1 < n - 2 then v (i, ⟨j.1 + 1, h⟩) - v (i, j) else 0) +
        (if h : 0 < j.1 then v (i, ⟨j.1 - 1, by omega⟩) - v (i, j) else 0))) =
      (∑ j : Fin (n - 2), ∑ i : Fin (n - 2), w (i, j) *
        ((if h : i.1 + 1 < n - 2 then v (⟨i.1 + 1, h⟩, j) - v (i, j) else -v (i, j)) +
         (if h : 0 < i.1 then v (⟨i.1 - 1, by omega⟩, j) - v (i, j) else 0))) +
      (∑ i : Fin (n - 2), ∑ j : Fin (n - 2), w (i, j) *
        ((if h : j.1 + 1 < n - 2 then v (i, ⟨j.1 + 1, h⟩) - v (i, j) else 0) +
         (if h : 0 < j.1 then v (i, ⟨j.1 - 1, by omega⟩) - v (i, j) else 0))) := by
    have h1 : ∀ i j : Fin (n - 2), w (i, j) *
        (((if h : i.1 + 1 < n - 2 then v (⟨i.1 + 1, h⟩, j) - v (i, j) else -v (i, j)) +
          (if h : 0 < i.1 then v (⟨i.1 - 1, by omega⟩, j) - v (i, j) else 0)) +
         ((if h : j.1 + 1 < n - 2 then v (i, ⟨j.1 + 1, h⟩) - v (i, j) else 0) +
          (if h : 0 < j.1 then v (i, ⟨j.1 - 1, by omega⟩) - v (i, j) else 0))) =
        w (i, j) * ((if h : i.1 + 1 < n - 2 then v (⟨i.1 + 1, h⟩, j) - v (i, j) else -v (i, j)) +
          (if h : 0 < i.1 then v (⟨i.1 - 1, by omega⟩, j) - v (i, j) else 0)) +
        w (i, j) * ((if h : j.1 + 1 < n - 2 then v (i, ⟨j.1 + 1, h⟩) - v (i, j) else 0) +
          (if h : 0 < j.1 then v (i, ⟨j.1 - 1, by omega⟩) - v (i, j) else 0)) :=
      fun _ _ ↦ mul_add _ _ _
    simp_rw [h1, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  rw [hdecomp]
  have hhoriz : ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), w (i, j) *
      ((if h : j.1 + 1 < n - 2 then v (i, ⟨j.1 + 1, h⟩) - v (i, j) else 0) +
       (if h : 0 < j.1 then v (i, ⟨j.1 - 1, by omega⟩) - v (i, j) else 0)) =
      -(∑ i : Fin (n - 2), ∑ j : Fin (n - 3),
        (w (i, ⟨j.1 + 1, by omega⟩) - w (i, ⟨j.1, by omega⟩)) *
          (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := h1d (n - 2) (fun j ↦ w (i, j)) (fun j ↦ v (i, j))
    have hsub : n - 2 - 1 = n - 3 := by omega
    convert h using 2
  have hvert : ∑ j : Fin (n - 2), ∑ i : Fin (n - 2), w (i, j) *
      ((if h : i.1 + 1 < n - 2 then v (⟨i.1 + 1, h⟩, j) - v (i, j) else -v (i, j)) +
       (if h : 0 < i.1 then v (⟨i.1 - 1, by omega⟩, j) - v (i, j) else 0)) =
      -(∑ i : Fin (n - 3), ∑ j : Fin (n - 2),
          (w (⟨i.1 + 1, by omega⟩, j) - w (⟨i.1, by omega⟩, j)) *
            (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) +
        ∑ j : Fin (n - 2), w (⟨n - 3, by omega⟩, j) * v (⟨n - 3, by omega⟩, j)) := by
    have hrow : ∀ j : Fin (n - 2), ∑ i : Fin (n - 2), w (i, j) *
        ((if h : i.1 + 1 < n - 2 then v (⟨i.1 + 1, h⟩, j) - v (i, j) else -v (i, j)) +
         (if h : 0 < i.1 then v (⟨i.1 - 1, by omega⟩, j) - v (i, j) else 0)) =
        -(∑ i : Fin (n - 3),
            (w (⟨i.1 + 1, by omega⟩, j) - w (⟨i.1, by omega⟩, j)) *
              (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) +
          w (⟨n - 3, by omega⟩, j) * v (⟨n - 3, by omega⟩, j)) := by
      intro j
      have h := h1d_dir (n - 2) (by omega) (fun i ↦ w (i, j)) (fun i ↦ v (i, j))
      have hsub : n - 2 - 1 = n - 3 := by omega
      convert h using 3
    simp_rw [hrow, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  rw [hhoriz, hvert]
  ring

/-- Symmetry of the homogeneous discrete plate Laplacian:
`w ⬝ᵥ plateLaplacian n 0 v = v ⬝ᵥ plateLaplacian n 0 w`. -/
theorem dotProduct_plateLaplacian_zero_symm (n : ℕ) (w v : PlateInterior n → ℝ) :
    w ⬝ᵥ plateLaplacian n 0 v = v ⬝ᵥ plateLaplacian n 0 w := by
  by_cases hn : 3 ≤ n
  · rw [dotProduct_plateLaplacian_zero_formula hn w v,
      dotProduct_plateLaplacian_zero_formula hn v w]
    congr 1
    simp only [mul_comm]
  · unfold plateLaplacian
    simp [hn]

/-- Negative semidefiniteness of the homogeneous discrete plate Laplacian:
`v ⬝ᵥ plateLaplacian n 0 v ≤ 0`. -/
theorem dotProduct_plateLaplacian_zero_nonpos (n : ℕ) (v : PlateInterior n → ℝ) :
    v ⬝ᵥ plateLaplacian n 0 v ≤ 0 := by
  by_cases hn : 3 ≤ n
  · rw [dotProduct_plateLaplacian_zero_formula hn v v]
    have h1 : 0 ≤ ∑ i : Fin (n - 2), ∑ j : Fin (n - 3),
        (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩)) *
          (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩)) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h2 : 0 ≤ ∑ i : Fin (n - 3), ∑ j : Fin (n - 2),
        (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) *
          (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h3 : 0 ≤ ∑ j : Fin (n - 2), v (⟨n - 3, by omega⟩, j) * v (⟨n - 3, by omega⟩, j) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith
  · unfold plateLaplacian
    simp [hn]

end PlateLaplacian

/-! ### 3. Semi-Discrete Heat Plate ODE Right-Hand Side and State Jacobian -/

section HeatPlateODE

/-- Semi-discrete ODE right-hand side for the 2D convective-radiative thin plate
(Section 3.2, Eqs. (505) and (515)):
`F(u, y)_{i,j} = condCoeff * Δ_h(u, y)_{i,j} - beta * (y_{i,j} - Ta)`
`- gamma * (y_{i,j}^4 - Ta^4)`. -/
def heatPlateRhs (n : ℕ) (condCoeff beta gamma Ta : ℝ)
    (u : Fin n → ℝ) (y : PlateInterior n → ℝ) (p : PlateInterior n) : ℝ :=
  condCoeff * plateLaplacian n u y p - beta * (y p - Ta) - gamma * (y p ^ 4 - Ta ^ 4)

/-- Definitional unfolding of `heatPlateRhs`. -/
lemma heatPlateRhs_def (n : ℕ) (condCoeff beta gamma Ta : ℝ)
    (u : Fin n → ℝ) (y : PlateInterior n → ℝ) (p : PlateInterior n) :
    heatPlateRhs n condCoeff beta gamma Ta u y p =
      condCoeff * plateLaplacian n u y p - beta * (y p - Ta) - gamma * (y p ^ 4 - Ta ^ 4) := rfl

private lemma contDiff_plateFullGrid (n : ℕ) (r c : Fin n) :
    ContDiff ℝ ⊤ (fun q : (Fin n → ℝ) × (PlateInterior n → ℝ) ↦ plateFullGrid n q.1 q.2 r c) := by
  by_cases hn : 3 ≤ n
  · by_cases hr : r.1 = n - 1
    · have heq : (fun q : (Fin n → ℝ) × (PlateInterior n → ℝ) ↦ plateFullGrid n q.1 q.2 r c) =
          fun q ↦ q.1 c := by
        ext q; simp [plateFullGrid, hn, hr]
      rw [heq]
      exact contDiff_pi.mp (contDiff_fst (𝕜 := ℝ)
        (E := (Fin n → ℝ)) (F := (PlateInterior n → ℝ))) c
    · let ir : Fin (n - 2) := if hr0 : r.1 = 0 then ⟨0, by omega⟩ else ⟨r.1 - 1, by omega⟩
      let ic : Fin (n - 2) :=
        if hc0 : c.1 = 0 then ⟨0, by omega⟩
        else if hcn : c.1 = n - 1 then ⟨n - 3, by omega⟩
        else ⟨c.1 - 1, by omega⟩
      have heq : (fun q : (Fin n → ℝ) × (PlateInterior n → ℝ) ↦ plateFullGrid n q.1 q.2 r c) =
          fun q ↦ q.2 (ir, ic) := by
        ext q; simp [plateFullGrid, hn, hr, ir, ic]
      rw [heq]
      exact contDiff_pi.mp (contDiff_snd (𝕜 := ℝ)
        (E := (Fin n → ℝ)) (F := (PlateInterior n → ℝ))) (ir, ic)
  · have heq : (fun q : (Fin n → ℝ) × (PlateInterior n → ℝ) ↦ plateFullGrid n q.1 q.2 r c) =
        fun _ ↦ 0 := by
      ext q; simp [plateFullGrid, hn]
    rw [heq]
    exact contDiff_const

private lemma contDiff_plateLaplacian (n : ℕ) (p : PlateInterior n) :
    ContDiff ℝ ⊤ (fun q : (Fin n → ℝ) × (PlateInterior n → ℝ) ↦ plateLaplacian n q.1 q.2 p) := by
  by_cases hn : 3 ≤ n
  · have heq : (fun q : (Fin n → ℝ) × (PlateInterior n → ℝ) ↦ plateLaplacian n q.1 q.2 p) =
        fun q ↦
          plateFullGrid n q.1 q.2 ⟨p.1.1 + 1 + 1, by have := p.1.isLt; omega⟩
            ⟨p.2.1 + 1, by have := p.2.isLt; omega⟩ +
          plateFullGrid n q.1 q.2 ⟨p.1.1 + 1 - 1, by have := p.1.isLt; omega⟩
            ⟨p.2.1 + 1, by have := p.2.isLt; omega⟩ +
          plateFullGrid n q.1 q.2 ⟨p.1.1 + 1, by have := p.1.isLt; omega⟩
            ⟨p.2.1 + 1 + 1, by have := p.2.isLt; omega⟩ +
          plateFullGrid n q.1 q.2 ⟨p.1.1 + 1, by have := p.1.isLt; omega⟩
            ⟨p.2.1 + 1 - 1, by have := p.2.isLt; omega⟩ -
          4 * plateFullGrid n q.1 q.2 ⟨p.1.1 + 1, by have := p.1.isLt; omega⟩
            ⟨p.2.1 + 1, by have := p.2.isLt; omega⟩ := by
      ext q; simp [plateLaplacian, hn]
    rw [heq]
    exact ((((contDiff_plateFullGrid n _ _).add (contDiff_plateFullGrid n _ _)).add
      (contDiff_plateFullGrid n _ _)).add (contDiff_plateFullGrid n _ _)).sub
      (contDiff_const.mul (contDiff_plateFullGrid n _ _))
  · have heq : (fun q : (Fin n → ℝ) × (PlateInterior n → ℝ) ↦ plateLaplacian n q.1 q.2 p) =
        fun _ ↦ 0 := by
      ext q; simp [plateLaplacian, hn]
    rw [heq]
    exact contDiff_const

/-- `Function.uncurry (heatPlateRhs n condCoeff beta gamma Ta)` is $C^\infty$-smooth. -/
theorem contDiff_uncurry_heatPlateRhs (n : ℕ) (condCoeff beta gamma Ta : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (heatPlateRhs n condCoeff beta gamma Ta)) := by
  rw [contDiff_pi]
  intro p
  have hp : ContDiff ℝ ⊤ (fun q : (Fin n → ℝ) × (PlateInterior n → ℝ) ↦ q.2 p) :=
    contDiff_pi.mp contDiff_snd p
  exact ((contDiff_const.mul (contDiff_plateLaplacian n p)).sub
    (contDiff_const.mul (hp.sub contDiff_const))).sub
    (contDiff_const.mul ((hp.pow 4).sub contDiff_const))

/-- Ambient temperature `Ta` on both boundary and interior is an equilibrium of `heatPlateRhs`. -/
theorem heatPlateRhs_const_eq_zero {n : ℕ} (hn : 3 ≤ n) (condCoeff beta gamma Ta : ℝ) :
    heatPlateRhs n condCoeff beta gamma Ta (fun _ ↦ Ta) (fun _ ↦ Ta) = 0 := by
  ext p
  rw [heatPlateRhs_def, plateLaplacian_const hn]
  simp only [Pi.zero_apply]
  ring

/-- Action of the state Jacobian `∂F/∂y` of `heatPlateRhs` on a perturbation vector `v`. -/
theorem stateJac_heatPlateRhs_mulVec (n : ℕ) (condCoeff beta gamma Ta : ℝ)
    (u : Fin n → ℝ) (y v : PlateInterior n → ℝ) :
    stateJac (heatPlateRhs n condCoeff beta gamma Ta) u y *ᵥ v =
      fun p ↦ condCoeff * plateLaplacian n 0 v p - (beta + 4 * gamma * y p ^ 3) * v p := by
  have hdiff : DifferentiableAt ℝ (heatPlateRhs n condCoeff beta gamma Ta u) y := by
    change DifferentiableAt ℝ
      (fun y' ↦ Function.uncurry (heatPlateRhs n condCoeff beta gamma Ta) (u, y')) y
    exact ((contDiff_uncurry_heatPlateRhs n condCoeff beta gamma Ta).differentiable
      (by simp)).differentiableAt.comp y ((differentiableAt_const u).prodMk differentiableAt_id)
  rw [stateJac_def, partialJacX_def]
  change coordJacobian (heatPlateRhs n condCoeff beta gamma Ta u) y *ᵥ v = _
  rw [coordJacobian_mulVec hdiff]
  let L : PlateInterior n → (PlateInterior n → ℝ) →L[ℝ] ℝ := fun p ↦
    (IsLinearMap.mk' (fun w : PlateInterior n → ℝ ↦ condCoeff * plateLaplacian n 0 w p)
      { map_add := fun w₁ w₂ ↦ by
          have h0 : (0 : Fin n → ℝ) + 0 = 0 := add_zero 0
          rw [← h0, plateLaplacian_add, h0]; ring
        map_smul := fun a w ↦ by
          have h0 : a • (0 : Fin n → ℝ) = 0 := smul_zero (M := ℝ) a
          rw [← h0, plateLaplacian_smul, h0]; ring }).toContinuousLinearMap
  have hcoord : ∀ p : PlateInterior n,
      HasFDerivAt (fun w : PlateInterior n → ℝ ↦ heatPlateRhs n condCoeff beta gamma Ta u w p)
        ((L p - beta • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p) -
          (gamma * (4 * y p ^ 3)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p) y := by
    intro p
    have hlap_eq : ∀ w : PlateInterior n → ℝ,
        plateLaplacian n u w p = plateLaplacian n u 0 p + plateLaplacian n 0 w p := fun w ↦ by
      have hu : u + 0 = u := add_zero u
      have hw : (0 : PlateInterior n → ℝ) + w = w := zero_add w
      calc plateLaplacian n u w p = plateLaplacian n (u + 0) (0 + w) p := by rw [hu, hw]
        _ = plateLaplacian n u 0 p + plateLaplacian n 0 w p := plateLaplacian_add n u 0 0 w p
    have hd_lap : HasFDerivAt (fun w : PlateInterior n → ℝ ↦ condCoeff * plateLaplacian n u w p)
        (L p) y := by
      have heq : (fun w : PlateInterior n → ℝ ↦ condCoeff * plateLaplacian n u w p) =
          fun w ↦ condCoeff * plateLaplacian n u 0 p + L p w := by
        ext w
        change condCoeff * plateLaplacian n u w p =
          condCoeff * plateLaplacian n u 0 p + condCoeff * plateLaplacian n 0 w p
        rw [hlap_eq w]; ring
      rw [heq]
      exact (L p).hasFDerivAt.const_add (condCoeff * plateLaplacian n u 0 p)
    have hp_proj : HasFDerivAt (fun w : PlateInterior n → ℝ ↦ w p)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p).hasFDerivAt
    have hd_lin : HasFDerivAt (fun w : PlateInterior n → ℝ ↦ beta * (w p - Ta))
        (beta • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p) y :=
      (hp_proj.sub_const Ta).const_mul beta
    have hd_rad : HasFDerivAt (fun w : PlateInterior n → ℝ ↦ gamma * (w p ^ 4 - Ta ^ 4))
        ((gamma * (4 * y p ^ 3)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p) y := by
      have hpow : HasFDerivAt (fun w : PlateInterior n → ℝ ↦ w p ^ 4)
          ((((4 : ℕ) : ℝ) * y p ^ 3) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p) y := by
        convert hp_proj.pow 4 using 2
        norm_num
      have hsub := hpow.sub_const (Ta ^ 4)
      simpa [smul_smul] using hsub.const_mul gamma
    exact (hd_lap.sub hd_lin).sub hd_rad
  have hfull : HasFDerivAt (heatPlateRhs n condCoeff beta gamma Ta u)
      (ContinuousLinearMap.pi fun p ↦
        (L p - beta • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p) -
          (gamma * (4 * y p ^ 3)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p) y :=
    hasFDerivAt_pi.mpr hcoord
  rw [hdiff.hasFDerivAt.unique hfull]
  ext p
  simp only [ContinuousLinearMap.pi_apply, sub_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  change condCoeff * plateLaplacian n 0 v p - beta * v p - (gamma * (4 * y p ^ 3)) * v p = _
  ring

/-- The state Jacobian `∂F/∂y` of `heatPlateRhs` is symmetric for all `(u, y)`. -/
theorem isSymm_stateJac_heatPlateRhs (n : ℕ) (condCoeff beta gamma Ta : ℝ)
    (u : Fin n → ℝ) (y : PlateInterior n → ℝ) :
    (stateJac (heatPlateRhs n condCoeff beta gamma Ta) u y).IsSymm := by
  ext p q
  have h1 : (stateJac (heatPlateRhs n condCoeff beta gamma Ta) u y *ᵥ Pi.single q 1) p =
      stateJac (heatPlateRhs n condCoeff beta gamma Ta) u y p q := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h2 : (stateJac (heatPlateRhs n condCoeff beta gamma Ta) u y *ᵥ Pi.single p 1) q =
      stateJac (heatPlateRhs n condCoeff beta gamma Ta) u y q p := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hdot1 : (Pi.single p (1 : ℝ) : PlateInterior n → ℝ) ⬝ᵥ
      (stateJac (heatPlateRhs n condCoeff beta gamma Ta) u y *ᵥ Pi.single q 1) =
      (stateJac (heatPlateRhs n condCoeff beta gamma Ta) u y *ᵥ Pi.single q 1) p := by
    simp [dotProduct, Pi.single_apply]
  have hdot2 : (Pi.single q (1 : ℝ) : PlateInterior n → ℝ) ⬝ᵥ
      (stateJac (heatPlateRhs n condCoeff beta gamma Ta) u y *ᵥ Pi.single p 1) =
      (stateJac (heatPlateRhs n condCoeff beta gamma Ta) u y *ᵥ Pi.single p 1) q := by
    simp [dotProduct, Pi.single_apply]
  rw [Matrix.transpose_apply, ← h1, ← h2, ← hdot1, ← hdot2]
  simp only [stateJac_heatPlateRhs_mulVec, dotProduct, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  · have hsymm := dotProduct_plateLaplacian_zero_symm n (Pi.single p 1) (Pi.single q 1)
    simp only [dotProduct] at hsymm
    have hfactor : ∀ (a b : PlateInterior n → ℝ),
        ∑ x : PlateInterior n, a x * (condCoeff * b x) =
          condCoeff * ∑ x : PlateInterior n, a x * b x := fun a b ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hfactor, hfactor, hsymm]
  · refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- At any non-negative temperature state `0 ≤ y p` with `0 ≤ condCoeff`, `0 < beta`, and
`0 ≤ gamma`, the negated state Jacobian `-(∂F/∂y)` is symmetric positive definite (`PosDef`). -/
theorem posDef_neg_stateJac_heatPlateRhs {n : ℕ} {condCoeff beta gamma Ta : ℝ}
    (hc : 0 ≤ condCoeff) (hb : 0 < beta) (hg : 0 ≤ gamma)
    (u : Fin n → ℝ) {y : PlateInterior n → ℝ} (hy : ∀ p, 0 ≤ y p) :
    (-(stateJac (heatPlateRhs n condCoeff beta gamma Ta) u y)).PosDef := by
  refine ⟨(isSymm_stateJac_heatPlateRhs n condCoeff beta gamma Ta u y).neg, fun v hv ↦ ?_⟩
  let vf : PlateInterior n → ℝ := fun p ↦ v p
  have hvf : vf ≠ 0 := fun h ↦ hv (Finsupp.ext fun p ↦ congr_fun h p)
  have hquad : (v.sum fun i xi ↦ v.sum fun j xj ↦
      star xi * (-(stateJac (heatPlateRhs n condCoeff beta gamma Ta) u y)) i j * xj) =
      vf ⬝ᵥ ((-(stateJac (heatPlateRhs n condCoeff beta gamma Ta) u y)) *ᵥ vf) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, vf]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad, Matrix.neg_mulVec, dotProduct_neg, stateJac_heatPlateRhs_mulVec]
  have hlap : condCoeff * (vf ⬝ᵥ plateLaplacian n 0 vf) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc (dotProduct_plateLaplacian_zero_nonpos n vf)
  have hsum_eq : vf ⬝ᵥ (fun p ↦ condCoeff * plateLaplacian n 0 vf p -
      (beta + 4 * gamma * y p ^ 3) * vf p) =
      condCoeff * (vf ⬝ᵥ plateLaplacian n 0 vf) -
        ∑ p : PlateInterior n, (beta + 4 * gamma * y p ^ 3) * vf p ^ 2 := by
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum_eq]
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hvf
  have hterm_nonneg : ∀ p : PlateInterior n,
      0 ≤ (beta + 4 * gamma * y p ^ 3) * vf p ^ 2 := fun p ↦ by
    have hrad : 0 ≤ 4 * gamma * y p ^ 3 := by positivity [hy p]
    have hsq : 0 ≤ vf p ^ 2 := sq_nonneg _
    nlinarith
  have hp₀_pos : 0 < (beta + 4 * gamma * y p₀ ^ 3) * vf p₀ ^ 2 := by
    have hrad : 0 ≤ 4 * gamma * y p₀ ^ 3 := by positivity [hy p₀]
    have hsq : 0 < vf p₀ ^ 2 := sq_pos_of_ne_zero hp₀
    nlinarith
  have hsum_pos : 0 < ∑ p : PlateInterior n, (beta + 4 * gamma * y p ^ 3) * vf p ^ 2 :=
    Finset.sum_pos' (fun p _ ↦ hterm_nonneg p) ⟨p₀, Finset.mem_univ p₀, hp₀_pos⟩
  linarith

end HeatPlateODE

/-! ### 4. Paper Benchmark Parameters and Eq. (516) Scaling Discrepancy -/

section BenchmarkParameters

/-- Thermal diffusivity macro-constant `α = 1.16 × 10⁻⁴` from Section 3.2 (line 523). -/
def paperPlateAlpha : ℝ := 1.16e-4

/-- Definitional equation for `paperPlateAlpha`. -/
theorem paperPlateAlpha_def : paperPlateAlpha = 1.16e-4 := rfl

/-- Convective heat-transfer macro-constant `β = 5.78 × 10⁻⁵` from Section 3.2 (line 523). -/
def paperPlateBeta : ℝ := 5.78e-5

/-- Definitional equation for `paperPlateBeta`. -/
theorem paperPlateBeta_def : paperPlateBeta = 5.78e-5 := rfl

/-- Radiative heat-transfer macro-constant `γ = 1.64 × 10⁻¹²` from Section 3.2 (line 523). -/
def paperPlateGamma : ℝ := 1.64e-12

/-- Definitional equation for `paperPlateGamma`. -/
theorem paperPlateGamma_def : paperPlateGamma = 1.64e-12 := rfl

/-- Ambient temperature `T_a = 300` K from Section 3.2 (line 523). -/
def paperPlateTa : ℝ := 300

/-- Definitional equation for `paperPlateTa`. -/
theorem paperPlateTa_def : paperPlateTa = 300 := rfl

/-- Linear bottom-boundary temperature gradient from `1000` K (`j = 0`) to `600` K (`j = n - 1`)
from Section 3.2 (line 523). -/
noncomputable def paperBottomProfile (n : ℕ) (j : Fin n) : ℝ :=
  1000 - 400 * (j.1 : ℝ) / ((n - 1 : ℕ) : ℝ)

/-- At the bottom-left corner `j = 0` (`2 ≤ n`), `paperBottomProfile` equals `1000` K. -/
theorem paperBottomProfile_zero {n : ℕ} (hn : 2 ≤ n) :
    paperBottomProfile n ⟨0, by omega⟩ = 1000 := by
  simp [paperBottomProfile]

/-- At the bottom-right corner `j = n - 1` (`2 ≤ n`), `paperBottomProfile` equals `600` K. -/
theorem paperBottomProfile_last {n : ℕ} (hn : 2 ≤ n) :
    paperBottomProfile n ⟨n - 1, by omega⟩ = 600 := by
  have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [paperBottomProfile]
  rw [mul_div_cancel_right₀ _ hne]
  norm_num

/-- For `2 ≤ n`, `paperBottomProfile n j` is bounded below by `600` (and hence non-negative). -/
theorem paperBottomProfile_ge_600 {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    600 ≤ paperBottomProfile n j := by
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (j.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have hdiv : (j.1 : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hpos).mpr hle
  simp only [paperBottomProfile]
  rw [mul_div_assoc]
  linarith

/-- **Eq. (516) Discrepancy Witness**: substituting uniform spacing `Δx_{i,j} = Δy_{i,j} = δ` into
Eq. (506) yields conduction coefficient `α / δ^2`, which differs from the `α / δ` factor written
in Eq. (516) whenever `α > 0`, `δ > 0`, `δ ≠ 1`, and `plateLaplacian n u y p ≠ 0`. -/
theorem heatPlateRhs_eq516_ne_eq506 {n : ℕ} {alpha delta beta gamma Ta : ℝ}
    (ha : 0 < alpha) (hd : 0 < delta) (hd1 : delta ≠ 1)
    {u : Fin n → ℝ} {y : PlateInterior n → ℝ} {p : PlateInterior n}
    (hlap : plateLaplacian n u y p ≠ 0) :
    heatPlateRhs n (alpha / delta ^ 2) beta gamma Ta u y p ≠
      heatPlateRhs n (alpha / delta) beta gamma Ta u y p := by
  intro heq
  simp only [heatPlateRhs_def] at heq
  have hmul : (alpha / delta ^ 2 - alpha / delta) * plateLaplacian n u y p = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hcoeff | hzero
  · have hd_ne : delta ≠ 0 := ne_of_gt hd
    have hsub : alpha * (1 - delta) / delta ^ 2 = 0 := by
      convert hcoeff using 1
      field_simp [hd_ne]
    rcases div_eq_zero_iff.mp hsub with hnum | hden
    · rcases mul_eq_zero.mp hnum with rfl | h1d
      · linarith
      · exact hd1 (by linarith)
    · exact pow_ne_zero 2 hd_ne hden
  · exact hlap hzero

end BenchmarkParameters

end Papers.arxiv_2306_15243
