/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis P. A. Papadopoulos, Timon S.
   Gutleb, Richard M. Slevinsky, Sheehan Olver, "Building Hierarchies of Semiclassical Jacobi
   Polynomials for Spectral Methods in Annuli", arXiv:2310.07541v2,
   https://arxiv.org/abs/2310.07541v2, DOI: https://doi.org/10.1137/23m160846x. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07541.DiskZernike

import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Two-Element Disk–Annulus Spectral Element Method and Lanczos Tau Elimination

Formalization of the Section 6 two-element disk–annulus spectral element method
(`sec:spectral-element`, `eq:Am`, `eq:tau1`–`eq:tau9`, `alg:spectral-element`, lines 1520–1701) of
`arXiv:2310.07541v2` under standard Lean axioms, building on the disk Zernike lowering and
single-band Laplacian operators in `Papers.arxiv_2310_07541.DiskZernike`.

## Main declarations

* Mode-index repair for $A_m$, rectangular untaued truncation $\tilde{A}_m$, and polar
  trace/normal-derivative factorizations (`eq:Am`, `lines 1547–1561`):
  `spectralElementRadialCount`, `add_two_mul_pred_spectralElementRadialCount`,
  `spectralElementMatrixWithBranch`, `printedSpectralElementMatrix`,
  `det_printedSpectralElementMatrix_eq_zero`, `not_isUnit_printedSpectralElementMatrix`,
  `spectralElementMatrix`, `untauedSpectralElementMatrix`,
  `diskModeExpansion`, `annularModeExpansion`, `annularModeExpansion_outer_trace_eq_zero_iff`,
  `spectralElement_interface_value_iff`, `spectralElement_interface_radialDeriv_iff`.
* Lanczos tau row elimination, bidirectional strong-form PDE soundness (`alg:spectral-element`),
  global multi-mode synthesis, and nonsingularity (`eq:tau1`–`eq:tau9`, `lines 1562–1701`):
  `tauMode0`, `tauMode1`, `tauMode2`, `fullTauSpectralElementMatrix`,
  `fullTauSpectralElementMatrix_entry_eq`, `fullTauSpectralElementMatrix_mulVec_eq_iff`,
  `diskHelmholtzTauCoeff`, `annularHelmholtzTauCoeff`, `spectralElement_helmholtz_soundness`,
  `spectralElement_poisson_soundness`, `spectralElementDiskSolution`,
  `spectralElementAnnulusSolution`, `spectralElement_global_poisson_soundness`,
  `isUnit_spectralElementMatrix_zero_zero_one`, `det_spectralElementMatrix_zero_zero_one_ne_zero`,
  `det_spectralElementMatrix_half_zero_zero_one_ne_zero`, `spectralElement_poisson_half_witness`.

## Source correspondence

`annulus-ops.tex` (`arXiv:2310.07541v2`): two-element disk–annulus
spectral element system $A_m$ (`eq:Am`, lines 1547–1561), Lanczos tau augmentation and row
elimination (`eq:tau1`–`eq:tau9`, lines 1562–1644), and `alg:spectral-element` (lines 1672–1701).

## Formalization notes

* Mode-index typo in rows 1–3 of $A_m$ (`annulus-ops.tex`, Section 6, lines 1550–1552,
  `arXiv:2310.07541v2`): prints Fourier branch $j = 0$ (${\bf Z}^{\rho,(0,0)}_{m,0}(1,0)$,
  $\tilde{\bf Z}^{(0)}_{m,0}(\rho,0)$, ${\bf Z}^{\rho,(0,0)}_{m,0}(\rho,0)$, and their radial
  derivatives at $(\rho, 0)$) instead of the cosine branch $j = 1$. Since
  $Y_{m,0}(r, 0) = r^m \sin(m \cdot 0) = 0$ for all $r \in \mathbb{R}$, rows 0 and 2 of the printed
  matrix vanish identically (`det_printedSpectralElementMatrix_eq_zero`,
  `not_isUnit_printedSpectralElementMatrix`). Replacing $j = 0$ by $j = 1$ extracts the common
  radial profile for every $(m, j) \neq (0, 0)$ and yields a nonsingular system
  (`isUnit_spectralElementMatrix_zero_zero_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_07541

open Finset InnerProductSpace Laplacian Polynomial Real
open Matrix (of of_apply mulVec)
open scoped Matrix Polynomial Real

local notation "Euclid2" => EuclideanSpace ℝ (Fin 2)

/-! ### Mode-Index Note (`eq:Am`, `lines 1547–1561`) and Polar Trace Factorization -/

/-- Radial mode count $k = \lceil (N + 1 - m) / 2 \rceil = (N + 2 - m) / 2$ for truncation degree
$N$ and angular frequency $m$. -/
def spectralElementRadialCount (N m : ℕ) : ℕ := (N + 2 - m) / 2
theorem spectralElementRadialCount_def (N m : ℕ) :
    spectralElementRadialCount N m = (N + 2 - m) / 2 := by rfl
@[simp, grind =] theorem spectralElementRadialCount_apply (N m : ℕ) :
    spectralElementRadialCount N m = (N + 2 - m) / 2 := by rfl

/-- For `m ≤ N`, `spectralElementRadialCount N m ≥ 1`, and for even `N`, `m + 2 * (k - 1)` matches
$N_m = N$ (`Even m`) or $N - 1$ (`Odd m`). -/
theorem add_two_mul_pred_spectralElementRadialCount {N m : ℕ} (hN : Even N) (hm : m ≤ N) :
    1 ≤ spectralElementRadialCount N m ∧
      m + 2 * (spectralElementRadialCount N m - 1) = if Even m then N else N - 1 := by
  obtain ⟨q, rfl⟩ := hN
  rw [spectralElementRadialCount_apply]
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · simp only [show Even (r + r) from ⟨r, rfl⟩, ↓reduceIte]; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_two_mul_add_one r)]; omega

/-- Parametric `(2 * k + 3) × (2 * k + 3)` two-element spectral element matrix using branch
`br : Fin 2` in the outer Dirichlet and interface rows. -/
def spectralElementMatrixWithBranch (br : Fin 2) (ρ lam : ℝ) (m k : ℕ) :
    Matrix (Fin (2 * k + 3)) (Fin (2 * k + 3)) ℝ :=
  of fun row col ↦
    if row.1 = 0 then
      if k + 1 ≤ col.1 ∧ col.1 < 2 * k + 2 then
        zernikeAnnularMode ρ 0 0 m br (col.1 - (k + 1)) !₂[1, 0]
      else 0
    else if row.1 = 1 then
      if col.1 < k + 1 then
        scaledZernikeDiskMode ρ 0 m br col.1 !₂[ρ, 0]
      else if col.1 < 2 * k + 2 then
        -zernikeAnnularMode ρ 0 0 m br (col.1 - (k + 1)) !₂[ρ, 0]
      else 1 - Real.exp (-((m : ℝ) + 1))
    else if row.1 = 2 then
      if col.1 < k + 1 then
        deriv (fun r : ℝ ↦ scaledZernikeDiskMode ρ 0 m br col.1 !₂[r, 0]) ρ
      else if col.1 < 2 * k + 2 then
        -deriv (fun r : ℝ ↦ zernikeAnnularMode ρ 0 0 m br (col.1 - (k + 1)) !₂[r, 0]) ρ
      else 0
    else if row.1 < 3 + k then
      if col.1 < k + 1 then
        scaledZernikeDiskLaplacianMatrix ρ m (row.1 - 3) col.1 +
          lam * zernikeDiskLoweringMatrix m (row.1 - 3) col.1
      else 0
    else
      if k + 1 ≤ col.1 ∧ col.1 < 2 * k + 2 then
        zernikeUnweightedLaplacianMatrix ρ 0 0 m (row.1 - (3 + k)) (col.1 - (k + 1)) +
          lam * zernikeUnweightedLoweringMatrix ρ m (row.1 - (3 + k)) (col.1 - (k + 1))
      else if col.1 = 2 * k + 2 ∧ row.1 - (3 + k) + 1 = k then 1
      else 0
@[simp, grind =] theorem spectralElementMatrixWithBranch_apply (br : Fin 2) (ρ lam : ℝ) (m k : ℕ)
    (row col : Fin (2 * k + 3)) :
    spectralElementMatrixWithBranch br ρ lam m k row col =
      if row.1 = 0 then
        if k + 1 ≤ col.1 ∧ col.1 < 2 * k + 2 then
          zernikeAnnularMode ρ 0 0 m br (col.1 - (k + 1)) !₂[1, 0]
        else 0
      else if row.1 = 1 then
        if col.1 < k + 1 then
          scaledZernikeDiskMode ρ 0 m br col.1 !₂[ρ, 0]
        else if col.1 < 2 * k + 2 then
          -zernikeAnnularMode ρ 0 0 m br (col.1 - (k + 1)) !₂[ρ, 0]
        else 1 - Real.exp (-((m : ℝ) + 1))
      else if row.1 = 2 then
        if col.1 < k + 1 then
          deriv (fun r : ℝ ↦ scaledZernikeDiskMode ρ 0 m br col.1 !₂[r, 0]) ρ
        else if col.1 < 2 * k + 2 then
          -deriv (fun r : ℝ ↦ zernikeAnnularMode ρ 0 0 m br (col.1 - (k + 1)) !₂[r, 0]) ρ
        else 0
      else if row.1 < 3 + k then
        if col.1 < k + 1 then
          scaledZernikeDiskLaplacianMatrix ρ m (row.1 - 3) col.1 +
            lam * zernikeDiskLoweringMatrix m (row.1 - 3) col.1
        else 0
      else
        if k + 1 ≤ col.1 ∧ col.1 < 2 * k + 2 then
          zernikeUnweightedLaplacianMatrix ρ 0 0 m (row.1 - (3 + k)) (col.1 - (k + 1)) +
            lam * zernikeUnweightedLoweringMatrix ρ m (row.1 - (3 + k)) (col.1 - (k + 1))
        else if col.1 = 2 * k + 2 ∧ row.1 - (3 + k) + 1 = k then 1
        else 0 := by rfl

/-- Printed `(2 * k + 3) × (2 * k + 3)` spectral element matrix using Fourier branch `j = 0` in the
outer boundary and interface rows. -/
def printedSpectralElementMatrix (ρ lam : ℝ) (m k : ℕ) :
    Matrix (Fin (2 * k + 3)) (Fin (2 * k + 3)) ℝ :=
  spectralElementMatrixWithBranch 0 ρ lam m k
theorem printedSpectralElementMatrix_def (ρ lam : ℝ) (m k : ℕ) :
    printedSpectralElementMatrix ρ lam m k = spectralElementMatrixWithBranch 0 ρ lam m k := by rfl

/-- Repaired `(2 * k + 3) × (2 * k + 3)` spectral element matrix $A_m$ using the cosine branch
`j = 1` in the outer boundary and interface rows. -/
def spectralElementMatrix (ρ lam : ℝ) (m k : ℕ) :
    Matrix (Fin (2 * k + 3)) (Fin (2 * k + 3)) ℝ :=
  spectralElementMatrixWithBranch 1 ρ lam m k
theorem spectralElementMatrix_def (ρ lam : ℝ) (m k : ℕ) :
    spectralElementMatrix ρ lam m k = spectralElementMatrixWithBranch 1 ρ lam m k := by rfl

/-- Rectangular `(2 * k + 3) × (2 * k + 2)` untaued spectral element matrix $\tilde{A}_m$ obtained
by dropping the final Lanczos tau column of `spectralElementMatrix` (`line 1560`). -/
def untauedSpectralElementMatrix (ρ lam : ℝ) (m k : ℕ) :
    Matrix (Fin (2 * k + 3)) (Fin (2 * k + 2)) ℝ :=
  of fun row col ↦ spectralElementMatrix ρ lam m k row ⟨col.1, by omega⟩
theorem untauedSpectralElementMatrix_def (ρ lam : ℝ) (m k : ℕ) :
    untauedSpectralElementMatrix ρ lam m k =
      of fun row col ↦ spectralElementMatrix ρ lam m k row ⟨col.1, by omega⟩ := by rfl
@[simp, grind =] theorem untauedSpectralElementMatrix_apply (ρ lam : ℝ) (m k : ℕ)
    (row : Fin (2 * k + 3)) (col : Fin (2 * k + 2)) :
    untauedSpectralElementMatrix ρ lam m k row col =
      spectralElementMatrix ρ lam m k row ⟨col.1, by omega⟩ := by rfl

private lemma smul_vec2_zero (c r : ℝ) :
    c • (!₂[r, 0] : Euclid2) = !₂[c * r, 0] := by
  ext i; fin_cases i <;> simp

/-- Row `0` of `printedSpectralElementMatrix` vanishes identically for all parameters. -/
@[simp] theorem printedSpectralElementMatrix_row_zero (ρ lam : ℝ) (m k : ℕ)
    (col : Fin (2 * k + 3)) :
    printedSpectralElementMatrix ρ lam m k 0 col = 0 := by
  simp [printedSpectralElementMatrix_def]

/-- Row `2` of `printedSpectralElementMatrix` vanishes identically for all parameters. -/
@[simp] theorem printedSpectralElementMatrix_row_two (ρ lam : ℝ) (m k : ℕ)
    (col : Fin (2 * k + 3)) :
    printedSpectralElementMatrix ρ lam m k ⟨2, by omega⟩ col = 0 := by
  simp [printedSpectralElementMatrix_def, smul_vec2_zero]

/-- Universal singularity of `printedSpectralElementMatrix`: its determinant vanishes for every
`ρ, lam : ℝ` and `m, k : ℕ` because branch `j = 0` vanishes identically along `(r, 0)`. -/
theorem det_printedSpectralElementMatrix_eq_zero (ρ lam : ℝ) (m k : ℕ) :
    (printedSpectralElementMatrix ρ lam m k).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero 0 (printedSpectralElementMatrix_row_zero ρ lam m k)

/-- `printedSpectralElementMatrix ρ lam m k` is never invertible for any parameters. -/
theorem not_isUnit_printedSpectralElementMatrix (ρ lam : ℝ) (m k : ℕ) :
    ¬ IsUnit (printedSpectralElementMatrix ρ lam m k) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_printedSpectralElementMatrix_eq_zero]
  exact not_isUnit_zero

private lemma norm_sq_polar_vec2 (r θ : ℝ) :
    ‖(!₂[r * Real.cos θ, r * Real.sin θ] : Euclid2)‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

private lemma norm_sq_vec2_zero (r : ℝ) : ‖(!₂[r, 0] : Euclid2)‖ ^ 2 = r ^ 2 := by
  simpa using norm_sq_polar_vec2 r 0

private lemma norm_polar_vec2 {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(!₂[r * Real.cos θ, r * Real.sin θ] : Euclid2)‖ = r := by
  have hsq := norm_sq_polar_vec2 r θ
  nlinarith [norm_nonneg (!₂[r * Real.cos θ, r * Real.sin θ] : Euclid2)]

private lemma eq_polar_of_norm_eq {r : ℝ} {p : Euclid2} (hp : ‖p‖ = r) :
    p = !₂[r * Real.cos (euclidToComplex p).arg, r * Real.sin (euclidToComplex p).arg] := by
  have hnorm : ‖euclidToComplex p‖ = r := by rw [norm_euclidToComplex, hp]
  ext i; fin_cases i
  · simpa [hnorm] using (Complex.norm_mul_cos_arg (euclidToComplex p)).symm
  · simpa [hnorm] using (Complex.norm_mul_sin_arg (euclidToComplex p)).symm

/-- Polar angular-radial factorization of `zernikeAnnularMode`: the `j = 1` evaluation at `(r, 0)`
captures the radial factor for both sine and cosine branches. -/
theorem zernikeAnnularMode_polar_eq_fourierMode_mul (ρ a b : ℝ) (m : ℕ) (j : Fin 2) (l : ℕ)
    (r θ : ℝ) :
    zernikeAnnularMode ρ a b m j l !₂[r * Real.cos θ, r * Real.sin θ] =
      fourierMode m j θ * zernikeAnnularMode ρ a b m 1 l !₂[r, 0] := by
  rw [zernikeAnnularMode_apply, zernikeAnnularMode_apply, ← pow_mul_fourierMode_eq_planarHarmonicY,
    planarHarmonicY_one_vec2_zero, annularTauEuclid_apply, annularTauEuclid_apply,
    norm_sq_polar_vec2, norm_sq_vec2_zero]; ring

/-- Polar angular-radial factorization of `scaledZernikeDiskMode`: the `j = 1` evaluation at
`(r, 0)` captures the radial factor for both sine and cosine branches. -/
theorem scaledZernikeDiskMode_polar_eq_fourierMode_mul (ρ b : ℝ) (m : ℕ) (j : Fin 2) (l : ℕ)
    (r θ : ℝ) :
    scaledZernikeDiskMode ρ b m j l !₂[r * Real.cos θ, r * Real.sin θ] =
      fourierMode m j θ * scaledZernikeDiskMode ρ b m 1 l !₂[r, 0] := by
  have hsmul : ρ⁻¹ • (!₂[r * Real.cos θ, r * Real.sin θ] : Euclid2) =
      !₂[(ρ⁻¹ * r) * Real.cos θ, (ρ⁻¹ * r) * Real.sin θ] := by
    ext i; fin_cases i <;> simp [mul_assoc]
  rw [scaledZernikeDiskMode_apply, scaledZernikeDiskMode_apply, hsmul, smul_vec2_zero,
    zernikeDiskMode_apply, zernikeDiskMode_apply, ← pow_mul_fourierMode_eq_planarHarmonicY,
    planarHarmonicY_one_vec2_zero, norm_sq_polar_vec2, norm_sq_vec2_zero]; ring

/-- Every active Fourier mode `(m, j) ≠ (0, 0)` is nonvanishing at some angle `θ`. -/
theorem exists_fourierMode_ne_zero {m : ℕ} {j : Fin 2} (hmj : (m, j) ≠ (0, 0)) :
    ∃ θ : ℝ, fourierMode m j θ ≠ 0 := by
  fin_cases j
  · rw [Fin.zero_eta] at hmj ⊢
    have hm : m ≠ 0 := fun h ↦ hmj (Prod.ext h rfl)
    refine ⟨Real.pi / (2 * (m : ℝ)), ?_⟩
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [fourierMode_apply_zero, show (m : ℝ) * (Real.pi / (2 * (m : ℝ))) = Real.pi / 2 by
      field_simp [hmR], Real.sin_pi_div_two]
    exact one_ne_zero
  · exact ⟨0, by simp [fourierMode_apply_one]⟩

private lemma forall_fourierMode_mul_eq_zero_iff {m : ℕ} {j : Fin 2} (hmj : (m, j) ≠ (0, 0))
    (c : ℝ) : (∀ θ : ℝ, fourierMode m j θ * c = 0) ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun hc θ ↦ by rw [hc, mul_zero]⟩
  obtain ⟨θ₀, hθ₀⟩ := exists_fourierMode_ne_zero hmj
  exact (mul_eq_zero.mp (h θ₀)).resolve_left hθ₀

/-- Truncated disk mode expansion $\sum_{l < K} u_l \tilde{Z}^{(b)}_{m+2l,m,j}(p)$. -/
def diskModeExpansion (ρ b : ℝ) (m : ℕ) (j : Fin 2) {K : ℕ} (u : Fin K → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ l : Fin K, u l * scaledZernikeDiskMode ρ b m j l.1 p
theorem diskModeExpansion_def (ρ b : ℝ) (m : ℕ) (j : Fin 2) {K : ℕ} (u : Fin K → ℝ) :
    diskModeExpansion ρ b m j u =
      fun p ↦ ∑ l : Fin K, u l * scaledZernikeDiskMode ρ b m j l.1 p := by rfl
@[simp, grind =] theorem diskModeExpansion_apply (ρ b : ℝ) (m : ℕ) (j : Fin 2) {K : ℕ}
    (u : Fin K → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    diskModeExpansion ρ b m j u p = ∑ l : Fin K, u l * scaledZernikeDiskMode ρ b m j l.1 p := by
  rfl

/-- Truncated annular mode expansion $\sum_{l < K} u_l Z^{\rho,(a,b)}_{m+2l,m,j}(p)$. -/
def annularModeExpansion (ρ a b : ℝ) (m : ℕ) (j : Fin 2) {K : ℕ} (u : Fin K → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ l : Fin K, u l * zernikeAnnularMode ρ a b m j l.1 p
theorem annularModeExpansion_def (ρ a b : ℝ) (m : ℕ) (j : Fin 2) {K : ℕ} (u : Fin K → ℝ) :
    annularModeExpansion ρ a b m j u =
      fun p ↦ ∑ l : Fin K, u l * zernikeAnnularMode ρ a b m j l.1 p := by rfl
@[simp, grind =] theorem annularModeExpansion_apply (ρ a b : ℝ) (m : ℕ) (j : Fin 2) {K : ℕ}
    (u : Fin K → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    annularModeExpansion ρ a b m j u p =
      ∑ l : Fin K, u l * zernikeAnnularMode ρ a b m j l.1 p := by rfl

/-- Packed `(2 * k + 3)` unknown vector `(u₀, u₁, c₀)` for `spectralElementMatrix`. -/
def spectralElementVec {k : ℕ} (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ) (col : Fin (2 * k + 3)) : ℝ :=
  if h₀ : col.1 < k + 1 then u₀ ⟨col.1, h₀⟩
  else if h₁ : col.1 < 2 * k + 2 then u₁ ⟨col.1 - (k + 1), by omega⟩
  else c₀
theorem spectralElementVec_def {k : ℕ} (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ) :
    spectralElementVec u₀ u₁ c₀ = fun col ↦
      if h₀ : col.1 < k + 1 then u₀ ⟨col.1, h₀⟩
      else if h₁ : col.1 < 2 * k + 2 then u₁ ⟨col.1 - (k + 1), by omega⟩
      else c₀ := by rfl
@[simp, grind =] theorem spectralElementVec_apply {k : ℕ} (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ)
    (col : Fin (2 * k + 3)) :
    spectralElementVec u₀ u₁ c₀ col =
      if h₀ : col.1 < k + 1 then u₀ ⟨col.1, h₀⟩
      else if h₁ : col.1 < 2 * k + 2 then u₁ ⟨col.1 - (k + 1), by omega⟩
      else c₀ := by rfl

/-- Packed `(2 * k + 3)` right-hand side `(0, 0, 0, f₀, f₁)` for `spectralElementMatrix`. -/
def spectralElementRHS {k : ℕ} (f₀ f₁ : Fin k → ℝ) (row : Fin (2 * k + 3)) : ℝ :=
  if h₃ : row.1 < 3 then 0
  else if h₀ : row.1 < 3 + k then f₀ ⟨row.1 - 3, by omega⟩
  else f₁ ⟨row.1 - (3 + k), by omega⟩
theorem spectralElementRHS_def {k : ℕ} (f₀ f₁ : Fin k → ℝ) :
    spectralElementRHS f₀ f₁ = fun row ↦
      if h₃ : row.1 < 3 then 0
      else if h₀ : row.1 < 3 + k then f₀ ⟨row.1 - 3, by omega⟩
      else f₁ ⟨row.1 - (3 + k), by omega⟩ := by rfl
@[simp, grind =] theorem spectralElementRHS_apply {k : ℕ} (f₀ f₁ : Fin k → ℝ)
    (row : Fin (2 * k + 3)) :
    spectralElementRHS f₀ f₁ row =
      if h₃ : row.1 < 3 then 0
      else if h₀ : row.1 < 3 + k then f₀ ⟨row.1 - 3, by omega⟩
      else f₁ ⟨row.1 - (3 + k), by omega⟩ := by rfl

private lemma sum_fin_two_k_add_three {k : ℕ} (g : Fin (2 * k + 3) → ℝ) :
    ∑ col : Fin (2 * k + 3), g col =
      (∑ l : Fin (k + 1), g ⟨l.1, by omega⟩) +
        (∑ l : Fin (k + 1), g ⟨k + 1 + l.1, by omega⟩) +
        g ⟨2 * k + 2, by omega⟩ := by
  let f : ℕ → ℝ := fun n ↦ if h : n < 2 * k + 3 then g ⟨n, h⟩ else 0
  have hg : ∀ col : Fin (2 * k + 3), g col = f col.1 := fun col ↦ by simp [f, col.2]
  simp_rw [hg]
  rw [Fin.sum_univ_eq_sum_range f (2 * k + 3), show 2 * k + 3 = (k + 1 + (k + 1)) + 1 by omega,
    sum_range_succ, sum_range_add, Fin.sum_univ_eq_sum_range f (k + 1),
    Fin.sum_univ_eq_sum_range (fun n ↦ f (k + 1 + n)) (k + 1),
    show k + 1 + (k + 1) = 2 * k + 2 by omega]

private lemma spectralElementMatrix_mulVec_row0 (ρ lam : ℝ) (m k : ℕ)
    (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ) :
    (spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀) 0 =
      annularModeExpansion ρ 0 0 m 1 u₁ !₂[1, 0] := by
  rw [mulVec, dotProduct, sum_fin_two_k_add_three, annularModeExpansion_apply]
  simp only [spectralElementMatrix_def, spectralElementMatrixWithBranch_apply, Fin.val_zero,
    ↓reduceIte, spectralElementVec_apply]
  have h0 : ∑ l : Fin (k + 1), (if k + 1 ≤ l.1 ∧ l.1 < 2 * k + 2 then
      zernikeAnnularMode ρ 0 0 m 1 (l.1 - (k + 1)) !₂[1, 0] else 0) *
      (if h₀ : l.1 < k + 1 then u₀ ⟨l.1, h₀⟩ else if h₁ : l.1 < 2 * k + 2 then
        u₁ ⟨l.1 - (k + 1), by omega⟩ else c₀) = 0 :=
    sum_eq_zero fun l _ ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega), zero_mul]
  have h1 : ∑ l : Fin (k + 1), (if k + 1 ≤ k + 1 + l.1 ∧ k + 1 + l.1 < 2 * k + 2 then
      zernikeAnnularMode ρ 0 0 m 1 (k + 1 + l.1 - (k + 1)) !₂[1, 0] else 0) *
      (if h₀ : k + 1 + l.1 < k + 1 then u₀ ⟨k + 1 + l.1, h₀⟩
       else if h₁ : k + 1 + l.1 < 2 * k + 2 then u₁ ⟨k + 1 + l.1 - (k + 1), by omega⟩
       else c₀) = ∑ l : Fin (k + 1), u₁ l * zernikeAnnularMode ρ 0 0 m 1 l.1 !₂[1, 0] :=
    sum_congr rfl fun l _ ↦ by
      have hc1 : k + 1 ≤ k + 1 + l.1 ∧ k + 1 + l.1 < 2 * k + 2 := ⟨by omega, by omega⟩
      have hc2 : ¬ (k + 1 + l.1 < k + 1) := by omega
      have hc3 : k + 1 + l.1 < 2 * k + 2 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc1 h]
      simp only [hc2, hc3, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]; ring
  have hc4 : ¬ (k + 1 ≤ 2 * k + 2 ∧ 2 * k + 2 < 2 * k + 2) := by omega
  simp only [h0, h1, hc4, ↓reduceIte, zero_add, zero_mul, add_zero]

private lemma spectralElementMatrix_mulVec_row1 (ρ lam : ℝ) (m k : ℕ)
    (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ) :
    (spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀) ⟨1, by omega⟩ =
      diskModeExpansion ρ 0 m 1 u₀ !₂[ρ, 0] - annularModeExpansion ρ 0 0 m 1 u₁ !₂[ρ, 0] +
        (1 - Real.exp (-((m : ℝ) + 1))) * c₀ := by
  rw [mulVec, dotProduct, sum_fin_two_k_add_three, diskModeExpansion_apply,
    annularModeExpansion_apply]
  simp only [spectralElementMatrix_def, spectralElementMatrixWithBranch_apply,
    spectralElementVec_apply, Nat.one_ne_zero, ↓reduceIte]
  have h0 : ∑ l : Fin (k + 1), (if l.1 < k + 1 then scaledZernikeDiskMode ρ 0 m 1 l.1 !₂[ρ, 0]
      else if l.1 < 2 * k + 2 then -zernikeAnnularMode ρ 0 0 m 1 (l.1 - (k + 1)) !₂[ρ, 0]
      else 1 - Real.exp (-((m : ℝ) + 1))) *
      (if h₀ : l.1 < k + 1 then u₀ ⟨l.1, h₀⟩ else if h₁ : l.1 < 2 * k + 2 then
        u₁ ⟨l.1 - (k + 1), by omega⟩ else c₀) =
      ∑ l : Fin (k + 1), u₀ l * scaledZernikeDiskMode ρ 0 m 1 l.1 !₂[ρ, 0] :=
    sum_congr rfl fun l _ ↦ by simp only [l.2, ↓reduceIte, ↓reduceDIte, Fin.eta, mul_comm]
  have h1 : ∑ l : Fin (k + 1), (if k + 1 + l.1 < k + 1 then
        scaledZernikeDiskMode ρ 0 m 1 (k + 1 + l.1) !₂[ρ, 0]
      else if k + 1 + l.1 < 2 * k + 2 then
        -zernikeAnnularMode ρ 0 0 m 1 (k + 1 + l.1 - (k + 1)) !₂[ρ, 0]
      else 1 - Real.exp (-((m : ℝ) + 1))) *
      (if h₀ : k + 1 + l.1 < k + 1 then u₀ ⟨k + 1 + l.1, h₀⟩
       else if h₁ : k + 1 + l.1 < 2 * k + 2 then u₁ ⟨k + 1 + l.1 - (k + 1), by omega⟩
       else c₀) = -∑ l : Fin (k + 1), u₁ l * zernikeAnnularMode ρ 0 0 m 1 l.1 !₂[ρ, 0] := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun l _ ↦ ?_
    have hc1 : ¬ (k + 1 + l.1 < k + 1) := by omega
    have hc2 : k + 1 + l.1 < 2 * k + 2 := by omega
    simp only [hc1, hc2, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]; ring
  have hc3 : ¬ (2 * k + 2 < k + 1) := by omega
  have hc4 : ¬ (2 * k + 2 < 2 * k + 2) := by omega
  simp only [h0, h1, hc3, hc4, ↓reduceIte, ↓reduceDIte]; ring

private lemma contDiff_vec2_zero : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ (!₂[r, 0] : Euclid2)) := by
  rw [show (fun r : ℝ ↦ (!₂[r, 0] : Euclid2)) = fun r ↦ r • (!₂[1, 0] : Euclid2) by
    ext r i; fin_cases i <;> simp]
  exact contDiff_id.smul contDiff_const

private lemma differentiable_vec2_zero_disk (ρ b : ℝ) (m : ℕ) (j : Fin 2) (l : ℕ) :
    Differentiable ℝ (fun r : ℝ ↦ scaledZernikeDiskMode ρ b m j l !₂[r, 0]) :=
  ((contDiff_scaledZernikeDiskMode ρ b m j l (n := (⊤ : ℕ∞))).comp
    contDiff_vec2_zero).differentiable (by simp)

private lemma differentiable_vec2_zero_ann (ρ a b : ℝ) (m : ℕ) (j : Fin 2) (l : ℕ) :
    Differentiable ℝ (fun r : ℝ ↦ zernikeAnnularMode ρ a b m j l !₂[r, 0]) :=
  ((contDiff_zernikeAnnularMode ρ a b m j l (n := (⊤ : ℕ∞))).comp
    contDiff_vec2_zero).differentiable (by simp)

private lemma spectralElementMatrix_mulVec_row2 (ρ lam : ℝ) (m k : ℕ)
    (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ) :
    (spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀) ⟨2, by omega⟩ =
      deriv (fun r : ℝ ↦ diskModeExpansion ρ 0 m 1 u₀ !₂[r, 0]) ρ -
        deriv (fun r : ℝ ↦ annularModeExpansion ρ 0 0 m 1 u₁ !₂[r, 0]) ρ := by
  have hd0 : deriv (fun r : ℝ ↦ diskModeExpansion ρ 0 m 1 u₀ !₂[r, 0]) ρ =
      ∑ l : Fin (k + 1),
        u₀ l * deriv (fun r : ℝ ↦ scaledZernikeDiskMode ρ 0 m 1 l.1 !₂[r, 0]) ρ := by
    rw [show (fun r : ℝ ↦ diskModeExpansion ρ 0 m 1 u₀ !₂[r, 0]) =
        ∑ l ∈ (univ : Finset (Fin (k + 1))),
          fun r : ℝ ↦ u₀ l * scaledZernikeDiskMode ρ 0 m 1 l.1 !₂[r, 0] by
        ext r; simp [diskModeExpansion_apply],
      deriv_sum fun l _ ↦ (differentiable_vec2_zero_disk ρ 0 m 1 l.1 ρ).const_mul (u₀ l)]
    exact sum_congr rfl fun l _ ↦ deriv_const_mul_field (u₀ l)
  have hd1 : deriv (fun r : ℝ ↦ annularModeExpansion ρ 0 0 m 1 u₁ !₂[r, 0]) ρ =
      ∑ l : Fin (k + 1),
        u₁ l * deriv (fun r : ℝ ↦ zernikeAnnularMode ρ 0 0 m 1 l.1 !₂[r, 0]) ρ := by
    rw [show (fun r : ℝ ↦ annularModeExpansion ρ 0 0 m 1 u₁ !₂[r, 0]) =
        ∑ l ∈ (univ : Finset (Fin (k + 1))),
          fun r : ℝ ↦ u₁ l * zernikeAnnularMode ρ 0 0 m 1 l.1 !₂[r, 0] by
        ext r; simp [annularModeExpansion_apply],
      deriv_sum fun l _ ↦ (differentiable_vec2_zero_ann ρ 0 0 m 1 l.1 ρ).const_mul (u₁ l)]
    exact sum_congr rfl fun l _ ↦ deriv_const_mul_field (u₁ l)
  rw [hd0, hd1, mulVec, dotProduct, sum_fin_two_k_add_three]
  simp only [spectralElementMatrix_def, spectralElementMatrixWithBranch_apply,
    spectralElementVec_apply, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  have h0 : ∑ l : Fin (k + 1), (if l.1 < k + 1 then
        deriv (fun r : ℝ ↦ scaledZernikeDiskMode ρ 0 m 1 l.1 !₂[r, 0]) ρ
      else if l.1 < 2 * k + 2 then
        -deriv (fun r : ℝ ↦ zernikeAnnularMode ρ 0 0 m 1 (l.1 - (k + 1)) !₂[r, 0]) ρ
      else 0) * (if h₀ : l.1 < k + 1 then u₀ ⟨l.1, h₀⟩ else if h₁ : l.1 < 2 * k + 2 then
        u₁ ⟨l.1 - (k + 1), by omega⟩ else c₀) =
      ∑ l : Fin (k + 1), u₀ l * deriv (fun r : ℝ ↦ scaledZernikeDiskMode ρ 0 m 1 l.1 !₂[r, 0]) ρ :=
    sum_congr rfl fun l _ ↦ by simp only [l.2, ↓reduceIte, ↓reduceDIte, Fin.eta, mul_comm]
  have h1 : ∑ l : Fin (k + 1), (if k + 1 + l.1 < k + 1 then
        deriv (fun r : ℝ ↦ scaledZernikeDiskMode ρ 0 m 1 (k + 1 + l.1) !₂[r, 0]) ρ
      else if k + 1 + l.1 < 2 * k + 2 then
        -deriv (fun r : ℝ ↦ zernikeAnnularMode ρ 0 0 m 1 (k + 1 + l.1 - (k + 1)) !₂[r, 0]) ρ
      else 0) * (if h₀ : k + 1 + l.1 < k + 1 then u₀ ⟨k + 1 + l.1, h₀⟩
       else if h₁ : k + 1 + l.1 < 2 * k + 2 then u₁ ⟨k + 1 + l.1 - (k + 1), by omega⟩
       else c₀) =
      -∑ l : Fin (k + 1),
        u₁ l * deriv (fun r : ℝ ↦ zernikeAnnularMode ρ 0 0 m 1 l.1 !₂[r, 0]) ρ := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun l _ ↦ ?_
    have hc1 : ¬ (k + 1 + l.1 < k + 1) := by omega
    have hc2 : k + 1 + l.1 < 2 * k + 2 := by omega
    simp only [hc1, hc2, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]; ring
  have hc3 : ¬ (2 * k + 2 < k + 1) := by omega
  have hc4 : ¬ (2 * k + 2 < 2 * k + 2) := by omega
  simp only [h0, h1, hc3, hc4, ↓reduceIte, zero_mul, add_zero]; ring

/-- Outer Dirichlet polar factorization: for `(m, j) ≠ (0, 0)`, `annularModeExpansion` vanishes on
the unit circle `‖p‖ = 1` (and for all polar angles `θ`) iff row `0` of `spectralElementMatrix`
vanishes. -/
theorem annularModeExpansion_outer_trace_eq_zero_iff (ρ lam : ℝ) {m : ℕ} {j : Fin 2}
    (hmj : (m, j) ≠ (0, 0)) {k : ℕ} (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ) :
    ((∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = 1 → annularModeExpansion ρ 0 0 m j u₁ p = 0) ↔
      (spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀) 0 = 0) ∧
    ((∀ θ : ℝ, annularModeExpansion ρ 0 0 m j u₁ !₂[Real.cos θ, Real.sin θ] = 0) ↔
      (spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀) 0 = 0) := by
  have hpol : ∀ θ : ℝ, annularModeExpansion ρ 0 0 m j u₁ !₂[Real.cos θ, Real.sin θ] =
      fourierMode m j θ * annularModeExpansion ρ 0 0 m 1 u₁ !₂[1, 0] := fun θ ↦ by
    simp only [annularModeExpansion_apply, mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    simpa [one_mul, mul_left_comm] using
      congrArg (u₁ l * ·) (zernikeAnnularMode_polar_eq_fourierMode_mul ρ 0 0 m j l.1 1 θ)
  have hθ_iff : (∀ θ : ℝ, annularModeExpansion ρ 0 0 m j u₁ !₂[Real.cos θ, Real.sin θ] = 0) ↔
      (spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀) 0 = 0 := by
    simp_rw [hpol, spectralElementMatrix_mulVec_row0, forall_fourierMode_mul_eq_zero_iff hmj]
  refine ⟨⟨fun hp ↦ hθ_iff.mp fun θ ↦ hp _ (by simpa using norm_polar_vec2 zero_le_one θ),
    fun hr0 p hp ↦ ?_⟩, hθ_iff⟩
  rw [eq_polar_of_norm_eq hp]; simpa using hθ_iff.mpr hr0 (euclidToComplex p).arg

/-- Interface value polar factorization: for `(m, j) ≠ (0, 0)`, the tau-augmented interface jump at
`r = ρ` vanishes for all `θ` iff row `1` of `spectralElementMatrix` vanishes, and when `c₀ = 0`
(`0 ≤ ρ`), iff `diskModeExpansion` and `annularModeExpansion` agree everywhere on `‖p‖ = ρ`. -/
theorem spectralElement_interface_value_iff (ρ lam : ℝ) {m : ℕ} {j : Fin 2}
    (hmj : (m, j) ≠ (0, 0)) {k : ℕ} (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ) :
    ((∀ θ : ℝ, diskModeExpansion ρ 0 m j u₀ !₂[ρ * Real.cos θ, ρ * Real.sin θ] -
        annularModeExpansion ρ 0 0 m j u₁ !₂[ρ * Real.cos θ, ρ * Real.sin θ] +
        (1 - Real.exp (-((m : ℝ) + 1))) * c₀ * fourierMode m j θ = 0) ↔
      (spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀) ⟨1, by omega⟩ = 0) ∧
    (0 ≤ ρ → c₀ = 0 →
      ((∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = ρ →
          diskModeExpansion ρ 0 m j u₀ p = annularModeExpansion ρ 0 0 m j u₁ p) ↔
        (spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀) ⟨1, by omega⟩ = 0)) := by
  have hd : ∀ θ : ℝ, diskModeExpansion ρ 0 m j u₀ !₂[ρ * Real.cos θ, ρ * Real.sin θ] =
      fourierMode m j θ * diskModeExpansion ρ 0 m 1 u₀ !₂[ρ, 0] := fun θ ↦ by
    simp only [diskModeExpansion_apply, mul_sum]; refine sum_congr rfl fun l _ ↦ ?_
    rw [scaledZernikeDiskMode_polar_eq_fourierMode_mul]; ring
  have ha : ∀ θ : ℝ, annularModeExpansion ρ 0 0 m j u₁ !₂[ρ * Real.cos θ, ρ * Real.sin θ] =
      fourierMode m j θ * annularModeExpansion ρ 0 0 m 1 u₁ !₂[ρ, 0] := fun θ ↦ by
    simp only [annularModeExpansion_apply, mul_sum]; refine sum_congr rfl fun l _ ↦ ?_
    rw [zernikeAnnularMode_polar_eq_fourierMode_mul]; ring
  have h1 : (∀ θ : ℝ, diskModeExpansion ρ 0 m j u₀ !₂[ρ * Real.cos θ, ρ * Real.sin θ] -
      annularModeExpansion ρ 0 0 m j u₁ !₂[ρ * Real.cos θ, ρ * Real.sin θ] +
      (1 - Real.exp (-((m : ℝ) + 1))) * c₀ * fourierMode m j θ = 0) ↔
      (spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀) ⟨1, by omega⟩ = 0 := by
    rw [spectralElementMatrix_mulVec_row1, ← forall_fourierMode_mul_eq_zero_iff hmj]
    exact forall_congr' fun θ ↦ by rw [hd θ, ha θ]; constructor <;> intro h <;> linarith
  refine ⟨h1, fun hρ c0 ↦ ?_⟩
  subst c0; rw [← h1]
  refine ⟨fun hp θ ↦ by rw [hp _ (norm_polar_vec2 hρ θ)]; ring, fun hθ p hp ↦ ?_⟩
  rw [eq_polar_of_norm_eq hp]
  have h := hθ (euclidToComplex p).arg; linarith

/-- Interface radial normal-derivative polar factorization: for `(m, j) ≠ (0, 0)`, the outward
radial derivatives at `r = ρ` agree for all angles `θ` iff row `2` of `spectralElementMatrix`
vanishes. -/
theorem spectralElement_interface_radialDeriv_iff (ρ lam : ℝ) {m : ℕ} {j : Fin 2}
    (hmj : (m, j) ≠ (0, 0)) {k : ℕ} (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ) :
    (∀ θ : ℝ,
      deriv (fun r : ℝ ↦ diskModeExpansion ρ 0 m j u₀ !₂[r * Real.cos θ, r * Real.sin θ]) ρ =
        deriv (fun r : ℝ ↦
          annularModeExpansion ρ 0 0 m j u₁ !₂[r * Real.cos θ, r * Real.sin θ]) ρ) ↔
      (spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀) ⟨2, by omega⟩ = 0 := by
  have hd : ∀ θ : ℝ,
      (fun r : ℝ ↦ diskModeExpansion ρ 0 m j u₀ !₂[r * Real.cos θ, r * Real.sin θ]) =
        fun r : ℝ ↦ fourierMode m j θ * diskModeExpansion ρ 0 m 1 u₀ !₂[r, 0] := fun θ ↦ by
    ext r; simp only [diskModeExpansion_apply, mul_sum]; refine sum_congr rfl fun l _ ↦ ?_
    rw [scaledZernikeDiskMode_polar_eq_fourierMode_mul]; ring
  have ha : ∀ θ : ℝ,
      (fun r : ℝ ↦ annularModeExpansion ρ 0 0 m j u₁ !₂[r * Real.cos θ, r * Real.sin θ]) =
        fun r : ℝ ↦ fourierMode m j θ * annularModeExpansion ρ 0 0 m 1 u₁ !₂[r, 0] := fun θ ↦ by
    ext r; simp only [annularModeExpansion_apply, mul_sum]; refine sum_congr rfl fun l _ ↦ ?_
    rw [zernikeAnnularMode_polar_eq_fourierMode_mul]; ring
  rw [spectralElementMatrix_mulVec_row2, ← forall_fourierMode_mul_eq_zero_iff hmj]
  refine forall_congr' fun θ ↦ ?_
  rw [hd θ, ha θ, deriv_const_mul_field, deriv_const_mul_field, mul_sub, sub_eq_zero]

/-! ### Lanczos Tau Augmentation (`eq:tau1`–`eq:tau9`) and `alg:spectral-element` Soundness -/

/-- First unit Lanczos tau basis function $Z^{\rho,(2,2)}_{N_m,m,j}$ (`i = k - 1`) in the annulus
cell. -/
def tauMode0 (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  zernikeAnnularMode ρ 2 2 m j (k - 1) p
theorem tauMode0_def (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) :
    tauMode0 ρ m j k = zernikeAnnularMode ρ 2 2 m j (k - 1) := by rfl
@[simp, grind =] theorem tauMode0_apply (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    tauMode0 ρ m j k p = zernikeAnnularMode ρ 2 2 m j (k - 1) p := by rfl

/-- Second unit Lanczos tau basis function $Z^{\rho,(2,2)}_{N_m+2,m,j}$ (`i = k`) in the annulus
cell. -/
def tauMode1 (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  zernikeAnnularMode ρ 2 2 m j k p
theorem tauMode1_def (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) :
    tauMode1 ρ m j k = zernikeAnnularMode ρ 2 2 m j k := by rfl
@[simp, grind =] theorem tauMode1_apply (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    tauMode1 ρ m j k p = zernikeAnnularMode ρ 2 2 m j k p := by rfl

/-- Third unit Lanczos tau basis function $\tilde{Z}^{(2)}_{N_m+2,m,j}$ (`i = k`) in the disk
cell. -/
def tauMode2 (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  scaledZernikeDiskMode ρ 2 m j k p
theorem tauMode2_def (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) :
    tauMode2 ρ m j k = scaledZernikeDiskMode ρ 2 m j k := by rfl
@[simp, grind =] theorem tauMode2_apply (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    tauMode2 ρ m j k p = scaledZernikeDiskMode ρ 2 m j k p := by rfl

/-- Row `k` of `scaledZernikeDiskLaplacianMatrix` vanishes across all `l < k + 1`. -/
theorem scaledZernikeDiskLaplacianMatrix_row_last_eq_zero (ρ : ℝ) (m k : ℕ) {l : ℕ}
    (hl : l < k + 1) : scaledZernikeDiskLaplacianMatrix ρ m k l = 0 :=
  scaledZernikeDiskLaplacianMatrix_eq_zero ρ m (by omega)

/-- Row `k` of `zernikeUnweightedLaplacianMatrix` vanishes across all `l < k + 1`. -/
theorem zernikeUnweightedLaplacianMatrix_row_last_eq_zero {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (m k : ℕ) {l : ℕ} (hl : l < k + 1) :
    zernikeUnweightedLaplacianMatrix ρ 0 0 m k l = 0 :=
  zernikeUnweightedLaplacianMatrix_eq_zero hρ₀ hρ₁ (by norm_num) (by norm_num) m (by omega)

/-- Uneliminated `(2 * k + 5) × (2 * k + 5)` Poisson Lanczos-tau matrix concatenating the outer
Dirichlet row, interface continuity and radial-derivative rows, and the four PDE/tau block rows on
`(u₀, u₁, c₀, c₁, c₂)`. -/
def fullTauSpectralElementMatrix (ρ : ℝ) (m k : ℕ) :
    Matrix (Fin (2 * k + 5)) (Fin (2 * k + 5)) ℝ :=
  of fun row col ↦
    if hr1 : row.1 < 3 + k then
      if hcol : col.1 < 2 * k + 3 then
        spectralElementMatrix ρ 0 m k ⟨row.1, by omega⟩ ⟨col.1, hcol⟩
      else 0
    else if row.1 = 3 + k then
      if col.1 = 2 * k + 4 then 1 else 0
    else if hr3 : row.1 < 4 + 2 * k then
      if hcol : col.1 < 2 * k + 3 then
        spectralElementMatrix ρ 0 m k ⟨row.1 - 1, by omega⟩ ⟨col.1, hcol⟩
      else 0
    else
      if col.1 = 2 * k + 3 then 1 else 0
@[simp, grind =] theorem fullTauSpectralElementMatrix_apply (ρ : ℝ) (m k : ℕ)
    (row col : Fin (2 * k + 5)) :
    fullTauSpectralElementMatrix ρ m k row col =
      if hr1 : row.1 < 3 + k then
        if hcol : col.1 < 2 * k + 3 then
          spectralElementMatrix ρ 0 m k ⟨row.1, by omega⟩ ⟨col.1, hcol⟩
        else 0
      else if row.1 = 3 + k then
        if col.1 = 2 * k + 4 then 1 else 0
      else if hr3 : row.1 < 4 + 2 * k then
        if hcol : col.1 < 2 * k + 3 then
          spectralElementMatrix ρ 0 m k ⟨row.1 - 1, by omega⟩ ⟨col.1, hcol⟩
        else 0
      else
        if col.1 = 2 * k + 3 then 1 else 0 := by rfl

/-- Explicit block-entry formula for `fullTauSpectralElementMatrix`, showing the `D̃` block, the
`(0, ..., 0, 1)` `c₂`-row, the `D^ρ` + `E_m` block, and the `(0, ..., 1, 0)` `c₁`-row. -/
theorem fullTauSpectralElementMatrix_entry_eq (ρ : ℝ) (m k : ℕ) (row col : Fin (2 * k + 5)) :
    fullTauSpectralElementMatrix ρ m k row col =
      if row.1 = 0 then
        if k + 1 ≤ col.1 ∧ col.1 < 2 * k + 2 then
          zernikeAnnularMode ρ 0 0 m 1 (col.1 - (k + 1)) !₂[1, 0]
        else 0
      else if row.1 = 1 then
        if col.1 < k + 1 then scaledZernikeDiskMode ρ 0 m 1 col.1 !₂[ρ, 0]
        else if col.1 < 2 * k + 2 then
          -zernikeAnnularMode ρ 0 0 m 1 (col.1 - (k + 1)) !₂[ρ, 0]
        else if col.1 = 2 * k + 2 then 1 - Real.exp (-((m : ℝ) + 1))
        else 0
      else if row.1 = 2 then
        if col.1 < k + 1 then
          deriv (fun r : ℝ ↦ scaledZernikeDiskMode ρ 0 m 1 col.1 !₂[r, 0]) ρ
        else if col.1 < 2 * k + 2 then
          -deriv (fun r : ℝ ↦ zernikeAnnularMode ρ 0 0 m 1 (col.1 - (k + 1)) !₂[r, 0]) ρ
        else 0
      else if row.1 < 3 + k then
        if col.1 < k + 1 then scaledZernikeDiskLaplacianMatrix ρ m (row.1 - 3) col.1 else 0
      else if row.1 = 3 + k then
        if col.1 = 2 * k + 4 then 1 else 0
      else if row.1 < 4 + 2 * k then
        if k + 1 ≤ col.1 ∧ col.1 < 2 * k + 2 then
          zernikeUnweightedLaplacianMatrix ρ 0 0 m (row.1 - (4 + k)) (col.1 - (k + 1))
        else if col.1 = 2 * k + 2 ∧ row.1 - (4 + k) + 1 = k then 1
        else 0
      else
        if col.1 = 2 * k + 3 then 1 else 0 := by
  rw [fullTauSpectralElementMatrix_apply]
  by_cases hr1 : row.1 < 3 + k
  · simp only [hr1, ↓reduceDIte, spectralElementMatrix_def, spectralElementMatrixWithBranch_apply,
      zero_mul, add_zero]
    split_ifs <;> first | rfl | omega
  · simp only [hr1, ↓reduceDIte, ↓reduceIte, show row.1 ≠ 0 by omega, show row.1 ≠ 1 by omega,
      show row.1 ≠ 2 by omega]
    by_cases hr2 : row.1 = 3 + k
    · simp [hr2]
    · simp only [hr2, ↓reduceIte]
      by_cases hr3 : row.1 < 4 + 2 * k
      · simp only [hr3, ↓reduceDIte, ↓reduceIte, spectralElementMatrix_def,
          spectralElementMatrixWithBranch_apply, zero_mul, add_zero,
          show row.1 - 1 ≠ 0 by omega, show row.1 - 1 ≠ 1 by omega,
          show row.1 - 1 ≠ 2 by omega, show ¬ (row.1 - 1 < 3 + k) by omega,
          show row.1 - 1 - (3 + k) = row.1 - (4 + k) by omega]
        split_ifs <;> first | rfl | omega
      · simp [hr3]

/-- Packed `(2 * k + 5)` unknown vector `(u₀, u₁, c₀, c₁, c₂)` for
`fullTauSpectralElementMatrix`. -/
def fullTauSpectralElementVec {k : ℕ} (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ c₁ c₂ : ℝ)
    (col : Fin (2 * k + 5)) : ℝ :=
  if h : col.1 < 2 * k + 3 then spectralElementVec u₀ u₁ c₀ ⟨col.1, h⟩
  else if col.1 = 2 * k + 3 then c₁
  else c₂
theorem fullTauSpectralElementVec_def {k : ℕ} (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ c₁ c₂ : ℝ) :
    fullTauSpectralElementVec u₀ u₁ c₀ c₁ c₂ = fun col ↦
      if h : col.1 < 2 * k + 3 then spectralElementVec u₀ u₁ c₀ ⟨col.1, h⟩
      else if col.1 = 2 * k + 3 then c₁
      else c₂ := by rfl
@[simp, grind =] theorem fullTauSpectralElementVec_apply {k : ℕ} (u₀ u₁ : Fin (k + 1) → ℝ)
    (c₀ c₁ c₂ : ℝ) (col : Fin (2 * k + 5)) :
    fullTauSpectralElementVec u₀ u₁ c₀ c₁ c₂ col =
      if h : col.1 < 2 * k + 3 then spectralElementVec u₀ u₁ c₀ ⟨col.1, h⟩
      else if col.1 = 2 * k + 3 then c₁
      else c₂ := by rfl

/-- Packed `(2 * k + 5)` right-hand side `(0, 0, 0, f₀, 0, f₁, 0)` for
`fullTauSpectralElementMatrix`. -/
def fullTauSpectralElementRHS {k : ℕ} (f₀ f₁ : Fin k → ℝ) (row : Fin (2 * k + 5)) : ℝ :=
  if _ : row.1 < 3 then 0
  else if h₀ : row.1 < 3 + k then f₀ ⟨row.1 - 3, by omega⟩
  else if _ : row.1 = 3 + k then 0
  else if h₁ : row.1 < 4 + 2 * k then f₁ ⟨row.1 - (4 + k), by omega⟩
  else 0
theorem fullTauSpectralElementRHS_def {k : ℕ} (f₀ f₁ : Fin k → ℝ) :
    fullTauSpectralElementRHS f₀ f₁ = fun row ↦
      if _ : row.1 < 3 then 0
      else if h₀ : row.1 < 3 + k then f₀ ⟨row.1 - 3, by omega⟩
      else if _ : row.1 = 3 + k then 0
      else if h₁ : row.1 < 4 + 2 * k then f₁ ⟨row.1 - (4 + k), by omega⟩
      else 0 := by rfl
@[simp, grind =] theorem fullTauSpectralElementRHS_apply {k : ℕ} (f₀ f₁ : Fin k → ℝ)
    (row : Fin (2 * k + 5)) :
    fullTauSpectralElementRHS f₀ f₁ row =
      if _ : row.1 < 3 then 0
      else if h₀ : row.1 < 3 + k then f₀ ⟨row.1 - 3, by omega⟩
      else if _ : row.1 = 3 + k then 0
      else if h₁ : row.1 < 4 + 2 * k then f₁ ⟨row.1 - (4 + k), by omega⟩
      else 0 := by rfl

private lemma sum_fin_two_k_add_five {k : ℕ} (g : Fin (2 * k + 5) → ℝ) :
    ∑ col : Fin (2 * k + 5), g col =
      (∑ col : Fin (2 * k + 3), g ⟨col.1, by omega⟩) +
        g ⟨2 * k + 3, by omega⟩ + g ⟨2 * k + 4, by omega⟩ := by
  let f : ℕ → ℝ := fun n ↦ if h : n < 2 * k + 5 then g ⟨n, h⟩ else 0
  have hg : ∀ col : Fin (2 * k + 5), g col = f col.1 := fun col ↦ by simp [f, col.2]
  simp_rw [hg]
  rw [Fin.sum_univ_eq_sum_range f (2 * k + 5), show 2 * k + 5 = (2 * k + 3 + 1) + 1 by omega,
    sum_range_succ, sum_range_succ, Fin.sum_univ_eq_sum_range f (2 * k + 3)]

/-- Exact Lanczos tau row elimination: `(u₀, u₁, c₀, c₁, c₂)` solves
`fullTauSpectralElementMatrix ρ m k` with right-hand side `(0, 0, 0, f₀, 0, f₁, 0)` if and only if
`(u₀, u₁, c₀)` solves `spectralElementMatrix ρ 0 m k` with right-hand side `(0, 0, 0, f₀, f₁)` and
`c₁ = 0 ∧ c₂ = 0`. -/
theorem fullTauSpectralElementMatrix_mulVec_eq_iff (ρ : ℝ) (m k : ℕ)
    (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ c₁ c₂ : ℝ) (f₀ f₁ : Fin k → ℝ) :
    fullTauSpectralElementMatrix ρ m k *ᵥ fullTauSpectralElementVec u₀ u₁ c₀ c₁ c₂ =
        fullTauSpectralElementRHS f₀ f₁ ↔
      spectralElementMatrix ρ 0 m k *ᵥ spectralElementVec u₀ u₁ c₀ =
          spectralElementRHS f₀ f₁ ∧ c₁ = 0 ∧ c₂ = 0 := by
  set F := fullTauSpectralElementMatrix ρ m k
  set vFull := fullTauSpectralElementVec u₀ u₁ c₀ c₁ c₂
  set A := spectralElementMatrix ρ 0 m k
  set vRed := spectralElementVec u₀ u₁ c₀
  have hrow_c2 : (F *ᵥ vFull) ⟨3 + k, by omega⟩ = c₂ := by
    rw [mulVec, dotProduct, sum_fin_two_k_add_five]
    have hz : ∑ col : Fin (2 * k + 3), F ⟨3 + k, by omega⟩ ⟨col.1, by omega⟩ *
        vFull ⟨col.1, by omega⟩ = 0 :=
      sum_eq_zero fun col _ ↦ by simp [F, show ¬ (col.1 = 2 * k + 4) by omega]
    rw [hz, zero_add]
    simp [F, vFull, show ¬ (2 * k + 4 < 2 * k + 3) by omega]
  have hrow_c1 : (F *ᵥ vFull) ⟨2 * k + 4, by omega⟩ = c₁ := by
    rw [mulVec, dotProduct, sum_fin_two_k_add_five]
    have hz : ∑ col : Fin (2 * k + 3), F ⟨2 * k + 4, by omega⟩ ⟨col.1, by omega⟩ *
        vFull ⟨col.1, by omega⟩ = 0 :=
      sum_eq_zero fun col _ ↦ by
        simp [F, show ¬ (2 * k + 4 < 3 + k) by omega, show ¬ (2 * k + 4 = 3 + k) by omega,
          show ¬ (2 * k + 4 < 4 + 2 * k) by omega, show ¬ (col.1 = 2 * k + 3) by omega]
    rw [hz, zero_add]
    simp [F, vFull, show ¬ (2 * k + 4 < 3 + k) by omega, show ¬ (2 * k + 4 = 3 + k) by omega,
      show ¬ (2 * k + 4 < 4 + 2 * k) by omega]
  have hmap_top : ∀ r : Fin (2 * k + 3), r.1 < 3 + k →
      (F *ᵥ vFull) ⟨r.1, by omega⟩ = (A *ᵥ vRed) r := fun r hr ↦ by
    rw [mulVec, mulVec, dotProduct, dotProduct, sum_fin_two_k_add_five]
    have ht1 : F ⟨r.1, by omega⟩ ⟨2 * k + 3, by omega⟩ = 0 := by simp [F, hr]
    have ht2 : F ⟨r.1, by omega⟩ ⟨2 * k + 4, by omega⟩ = 0 := by
      simp [F, hr, show ¬ (2 * k + 4 < 2 * k + 3) by omega]
    rw [ht1, ht2, zero_mul, zero_mul, add_zero, add_zero]
    exact sum_congr rfl fun col _ ↦ by simp [F, vFull, A, vRed, hr, col.2]
  have hmap_bot : ∀ i : Fin k,
      (F *ᵥ vFull) ⟨4 + k + i.1, by omega⟩ = (A *ᵥ vRed) ⟨3 + k + i.1, by omega⟩ := fun i ↦ by
    rw [mulVec, mulVec, dotProduct, dotProduct, sum_fin_two_k_add_five]
    have h1 : ¬ (4 + k + i.1 < 3 + k) := by omega
    have h2 : ¬ (4 + k + i.1 = 3 + k) := by omega
    have h3 : 4 + k + i.1 < 4 + 2 * k := by omega
    have ht1 : F ⟨4 + k + i.1, by omega⟩ ⟨2 * k + 3, by omega⟩ = 0 := by simp [F, h1, h2, h3]
    have ht2 : F ⟨4 + k + i.1, by omega⟩ ⟨2 * k + 4, by omega⟩ = 0 := by
      simp [F, h1, h2, h3, show ¬ (2 * k + 4 < 2 * k + 3) by omega]
    rw [ht1, ht2, zero_mul, zero_mul, add_zero, add_zero]
    exact sum_congr rfl fun col _ ↦ by
      simp [F, vFull, A, vRed, h1, h2, h3, col.2, show 4 + k + i.1 - 1 = 3 + k + i.1 by omega]
  constructor
  · intro hF
    have hc2 : c₂ = 0 := by
      have h := congrFun hF ⟨3 + k, by omega⟩
      rw [hrow_c2] at h; simpa [show ¬ (3 + k < 3) by omega] using h
    have hc1 : c₁ = 0 := by
      have h := congrFun hF ⟨2 * k + 4, by omega⟩
      rw [hrow_c1] at h
      simpa [show ¬ (2 * k + 4 < 3) by omega, show ¬ (2 * k + 4 < 3 + k) by omega,
        show ¬ (2 * k + 4 = 3 + k) by omega, show ¬ (2 * k + 4 < 4 + 2 * k) by omega] using h
    refine ⟨funext fun r ↦ ?_, hc1, hc2⟩
    by_cases hr : r.1 < 3 + k
    · have h := congrFun hF ⟨r.1, by omega⟩
      rw [hmap_top r hr] at h
      by_cases hr3 : r.1 < 3 <;> simpa [hr, hr3] using h
    · let i : Fin k := ⟨r.1 - (3 + k), by omega⟩
      have h := congrFun hF ⟨4 + k + i.1, by omega⟩
      rw [hmap_bot i,
        show (⟨3 + k + i.1, by omega⟩ : Fin (2 * k + 3)) = r by ext; dsimp [i]; omega] at h
      simpa [hr, show ¬ (r.1 < 3) by omega, show ¬ (4 + k + i.1 < 3) by omega,
        show ¬ (4 + k + i.1 < 3 + k) by omega, show ¬ (4 + k + i.1 = 3 + k) by omega,
        show 4 + k + i.1 < 4 + 2 * k by omega, i] using h
  · rintro ⟨hA, rfl, rfl⟩; ext row
    by_cases hr1 : row.1 < 3 + k
    · have h := congrFun hA ⟨row.1, by omega⟩
      rw [← hmap_top ⟨row.1, by omega⟩ hr1] at h
      by_cases hr3 : row.1 < 3 <;> simpa [hr1, hr3] using h
    · by_cases hr2 : row.1 = 3 + k
      · rw [show row = ⟨3 + k, by omega⟩ by ext; exact hr2, hrow_c2]
        simp [show ¬ (3 + k < 3) by omega]
      · by_cases hr3 : row.1 < 4 + 2 * k
        · let i : Fin k := ⟨row.1 - (4 + k), by omega⟩
          have h := congrFun hA ⟨3 + k + i.1, by omega⟩
          rw [← hmap_bot i, show (⟨4 + k + i.1, by omega⟩ : Fin (2 * k + 5)) = row by
            ext; dsimp [i]; omega] at h
          simpa [hr1, hr2, hr3, show ¬ (row.1 < 3) by omega, show ¬ (3 + k + i.1 < 3) by omega,
            show ¬ (3 + k + i.1 < 3 + k) by omega, i] using h
        · rw [show row = ⟨2 * k + 4, by omega⟩ by ext; dsimp; omega, hrow_c1]
          simp [show ¬ (2 * k + 4 < 3) by omega, show ¬ (2 * k + 4 < 3 + k) by omega,
            show ¬ (2 * k + 4 = 3 + k) by omega, show ¬ (2 * k + 4 < 4 + 2 * k) by omega]

private lemma spectralElementMatrix_mulVec_disk_row (ρ lam : ℝ) (m k : ℕ)
    (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ) (i : Fin k) :
    (spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀) ⟨3 + i.1, by omega⟩ =
      ∑ l : Fin (k + 1), (scaledZernikeDiskLaplacianMatrix ρ m i.1 l.1 +
        lam * zernikeDiskLoweringMatrix m i.1 l.1) * u₀ l := by
  have hr1 : 3 + i.1 ≠ 1 := by omega
  have hr2 : 3 + i.1 ≠ 2 := by omega
  have hrk : 3 + i.1 < 3 + k := by omega
  rw [mulVec, dotProduct, sum_fin_two_k_add_three]
  have h1 : ∑ l : Fin (k + 1), spectralElementMatrix ρ lam m k ⟨3 + i.1, by omega⟩
      ⟨k + 1 + l.1, by omega⟩ * spectralElementVec u₀ u₁ c₀ ⟨k + 1 + l.1, by omega⟩ = 0 :=
    sum_eq_zero fun l _ ↦ by
      simp [spectralElementMatrix_def, hr1, hr2, hrk, show ¬ (k + 1 + l.1 < k + 1) by omega]
  have h2 : spectralElementMatrix ρ lam m k ⟨3 + i.1, by omega⟩ ⟨2 * k + 2, by omega⟩ *
      spectralElementVec u₀ u₁ c₀ ⟨2 * k + 2, by omega⟩ = 0 := by
    simp [spectralElementMatrix_def, hr1, hr2, hrk, show ¬ (2 * k + 2 < k + 1) by omega]
  rw [h1, h2, add_zero, add_zero]
  exact sum_congr rfl fun l _ ↦ by simp [spectralElementMatrix_def, hr1, hr2, hrk, l.2]

private lemma spectralElementMatrix_mulVec_ann_row (ρ lam : ℝ) (m k : ℕ)
    (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ) (i : Fin k) :
    (spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀) ⟨3 + k + i.1, by omega⟩ =
      (∑ l : Fin (k + 1), (zernikeUnweightedLaplacianMatrix ρ 0 0 m i.1 l.1 +
        lam * zernikeUnweightedLoweringMatrix ρ m i.1 l.1) * u₁ l) +
        (if i.1 + 1 = k then c₀ else 0) := by
  have hr0 : 3 + k + i.1 ≠ 0 := by omega
  have hr1 : 3 + k + i.1 ≠ 1 := by omega
  have hr2 : 3 + k + i.1 ≠ 2 := by omega
  have hrk : ¬ (3 + k + i.1 < 3 + k) := by omega
  rw [mulVec, dotProduct, sum_fin_two_k_add_three]
  have h0 : ∑ l : Fin (k + 1), spectralElementMatrix ρ lam m k ⟨3 + k + i.1, by omega⟩
      ⟨l.1, by omega⟩ * spectralElementVec u₀ u₁ c₀ ⟨l.1, by omega⟩ = 0 :=
    sum_eq_zero fun l _ ↦ by
      simp [spectralElementMatrix_def, hr1, hr2, hrk, show ¬ (k + 1 ≤ l.1) by omega,
        show l.1 ≠ 2 * k + 2 by omega]
  rw [h0, zero_add]
  congr 1
  · refine sum_congr rfl fun l _ ↦ ?_
    have hc1 : k + 1 ≤ k + 1 + l.1 ∧ k + 1 + l.1 < 2 * k + 2 := ⟨by omega, by omega⟩
    have hc2 : ¬ (k + 1 + l.1 < k + 1) := by omega
    have hc3 : k + 1 + l.1 < 2 * k + 2 := by omega
    simp only [spectralElementMatrix_def, spectralElementMatrixWithBranch_apply,
      spectralElementVec_apply, hr0, hr1, hr2, hrk, ↓reduceIte]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hc1 h]
    simp only [hc2, hc3, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  · have hc1 : ¬ (k + 1 ≤ 2 * k + 2 ∧ 2 * k + 2 < 2 * k + 2) := by omega
    have hc2 : ¬ (2 * k + 2 < k + 1) := by omega
    have hc3 : ¬ (2 * k + 2 < 2 * k + 2) := by omega
    simp only [spectralElementMatrix_def, spectralElementMatrixWithBranch_apply,
      spectralElementVec_apply, hr0, hr1, hr2, hrk, ↓reduceIte]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1]
    simp only [hc2, hc3, ↓reduceDIte, Nat.add_sub_cancel_left, true_and]
    split_ifs <;> ring

private lemma laplacian_finset_sum {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → Euclid2 → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (p : Euclid2) :
    Δ (fun q ↦ ∑ i ∈ s, c i * f i q) p = ∑ i ∈ s, c i * Δ (f i) p := by
  induction s using Finset.cons_induction with
  | empty =>
    simp [congrFun (InnerProductSpace.laplacian_const (E := Euclid2) (c := (0 : ℝ))) p]
  | cons a s ha ih =>
    have ha2 := hf a (mem_cons_self a s)
    have ha2' : ContDiff ℝ 2 (c a • f a) := ha2.const_smul (c a)
    have hs2 : ContDiff ℝ 2 (fun q ↦ ∑ i ∈ s, c i * f i q) :=
      ContDiff.sum fun i hi ↦ contDiff_const.mul (hf i (mem_cons.mpr (Or.inr hi)))
    rw [show (fun q ↦ ∑ i ∈ cons a s ha, c i * f i q) =
        (c a • f a) + (fun q ↦ ∑ i ∈ s, c i * f i q) by ext q; simp [sum_cons, smul_eq_mul],
      ha2'.contDiffAt.laplacian_add hs2.contDiffAt,
      InnerProductSpace.laplacian_smul (c a) ha2.contDiffAt, smul_eq_mul,
      ih (fun i hi ↦ hf i (mem_cons.mpr (Or.inr hi))), sum_cons]

/-- Helmholtz tau remainder coefficient `-lam * R^{(2)}_{m,(0)}(k, k) * u₀_k` for the highest disk
tau basis function `tauMode2` (identically zero when `lam = 0`). -/
def diskHelmholtzTauCoeff (lam : ℝ) (m k : ℕ) (u₀ : Fin (k + 1) → ℝ) : ℝ :=
  -lam * zernikeDiskLoweringMatrix m k k * u₀ (Fin.last k)
theorem diskHelmholtzTauCoeff_def (lam : ℝ) (m k : ℕ) (u₀ : Fin (k + 1) → ℝ) :
    diskHelmholtzTauCoeff lam m k u₀ =
      -lam * zernikeDiskLoweringMatrix m k k * u₀ (Fin.last k) := by rfl
@[simp, grind =] theorem diskHelmholtzTauCoeff_zero (m k : ℕ) (u₀ : Fin (k + 1) → ℝ) :
    diskHelmholtzTauCoeff 0 m k u₀ = 0 := by simp [diskHelmholtzTauCoeff_def]

/-- Helmholtz tau remainder coefficient `-lam * R^{ρ,(2,2)}_{m,(0,0)}(k, k) * u₁_k` for the second
annular tau basis function `tauMode1` (identically zero when `lam = 0`). -/
def annularHelmholtzTauCoeff (ρ lam : ℝ) (m k : ℕ) (u₁ : Fin (k + 1) → ℝ) : ℝ :=
  -lam * zernikeUnweightedLoweringMatrix ρ m k k * u₁ (Fin.last k)
theorem annularHelmholtzTauCoeff_def (ρ lam : ℝ) (m k : ℕ) (u₁ : Fin (k + 1) → ℝ) :
    annularHelmholtzTauCoeff ρ lam m k u₁ =
      -lam * zernikeUnweightedLoweringMatrix ρ m k k * u₁ (Fin.last k) := by rfl
@[simp, grind =] theorem annularHelmholtzTauCoeff_zero (ρ : ℝ) (m k : ℕ) (u₁ : Fin (k + 1) → ℝ) :
    annularHelmholtzTauCoeff ρ 0 m k u₁ = 0 := by simp [annularHelmholtzTauCoeff_def]

private lemma disk_helmholtz_expansion_eq {ρ : ℝ} (hρ : ρ ≠ 0) (lam : ℝ) (m k : ℕ) (j : Fin 2)
    (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ) (p : Euclid2) :
    Δ (diskModeExpansion ρ 0 m j u₀) p + lam * diskModeExpansion ρ 0 m j u₀ p +
        diskHelmholtzTauCoeff lam m k u₀ * tauMode2 ρ m j k p =
      diskModeExpansion ρ 2 m j (fun i : Fin k ↦
        (spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀)
          ⟨3 + i.1, by omega⟩) p := by
  have hlap : Δ (diskModeExpansion ρ 0 m j u₀) p =
      ∑ i : Fin k, (∑ l : Fin (k + 1), scaledZernikeDiskLaplacianMatrix ρ m i.1 l.1 * u₀ l) *
        scaledZernikeDiskMode ρ 2 m j i.1 p := by
    rw [diskModeExpansion_def, laplacian_finset_sum univ u₀
      (fun l ↦ scaledZernikeDiskMode ρ 0 m j l.1)
      (fun l _ ↦ contDiff_scaledZernikeDiskMode _ _ _ _ _)]
    have hterm : ∀ l : Fin (k + 1), u₀ l * Δ (scaledZernikeDiskMode ρ 0 m j l.1) p =
        ∑ i : Fin k, (scaledZernikeDiskLaplacianMatrix ρ m i.1 l.1 * u₀ l) *
          scaledZernikeDiskMode ρ 2 m j i.1 p := fun l ↦ by
      rw [laplacian_scaledZernikeDiskMode hρ m j l.1 p,
        sum_subset (Finset.range_mono (Nat.le_of_lt_succ l.2)) fun i hi hni ↦ by
          rw [scaledZernikeDiskLaplacianMatrix_eq_zero ρ m
            (by have := mem_range.mp hi; have := mem_range.not.mp hni; omega), zero_mul],
        ← Fin.sum_univ_eq_sum_range _ k, mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
    simp_rw [hterm]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ (sum_mul _ _ _).symm
  have hlow : diskModeExpansion ρ 0 m j u₀ p =
      (∑ i : Fin k, (∑ l : Fin (k + 1), zernikeDiskLoweringMatrix m i.1 l.1 * u₀ l) *
        scaledZernikeDiskMode ρ 2 m j i.1 p) +
        zernikeDiskLoweringMatrix m k k * u₀ (Fin.last k) * tauMode2 ρ m j k p := by
    rw [diskModeExpansion_apply]
    have hterm : ∀ l : Fin (k + 1), u₀ l * scaledZernikeDiskMode ρ 0 m j l.1 p =
        (∑ i : Fin k, (zernikeDiskLoweringMatrix m i.1 l.1 * u₀ l) *
          scaledZernikeDiskMode ρ 2 m j i.1 p) +
          (zernikeDiskLoweringMatrix m k l.1 * u₀ l) * tauMode2 ρ m j k p := fun l ↦ by
      rw [scaledZernikeDiskMode_eq_sum_lowering ρ m j l.1 p,
        sum_subset (Finset.range_mono l.2) fun i hi hni ↦ by
          rw [zernikeDiskLoweringMatrix_eq_zero m
            (Or.inl (by have := mem_range.mp hi; have := mem_range.not.mp hni; omega)), zero_mul],
        sum_range_succ, ← Fin.sum_univ_eq_sum_range _ k, mul_add, mul_sum, tauMode2_apply]
      congr 1
      · exact sum_congr rfl fun i _ ↦ by ring
      · ring
    simp_rw [hterm]
    rw [sum_add_distrib, sum_comm]
    congr 1
    · exact sum_congr rfl fun i _ ↦ (sum_mul _ _ _).symm
    · rw [← sum_mul, Fin.sum_univ_castSucc]
      have hz : ∑ l : Fin k, zernikeDiskLoweringMatrix m k l.castSucc.1 * u₀ l.castSucc = 0 :=
        sum_eq_zero fun l _ ↦ by
          rw [Fin.val_castSucc, zernikeDiskLoweringMatrix_eq_zero m (Or.inl l.2), zero_mul]
      rw [hz, zero_add, Fin.val_last]
  rw [hlap, hlow, diskHelmholtzTauCoeff_def, diskModeExpansion_apply]
  have hcomb : ∀ a b : ℝ, a + lam * (b + zernikeDiskLoweringMatrix m k k * u₀ (Fin.last k) *
      tauMode2 ρ m j k p) + -lam * zernikeDiskLoweringMatrix m k k * u₀ (Fin.last k) *
        tauMode2 ρ m j k p = a + lam * b := fun _ _ ↦ by ring
  rw [hcomb, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [spectralElementMatrix_mulVec_disk_row]
  simp only [add_mul, sum_add_distrib, mul_assoc]
  rw [← mul_assoc, mul_sum]

private lemma annular_helmholtz_expansion_eq {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (lam : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (j : Fin 2) (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ) (p : Euclid2) :
    Δ (annularModeExpansion ρ 0 0 m j u₁) p + lam * annularModeExpansion ρ 0 0 m j u₁ p +
        c₀ * tauMode0 ρ m j k p + annularHelmholtzTauCoeff ρ lam m k u₁ * tauMode1 ρ m j k p =
      annularModeExpansion ρ 2 2 m j
        (fun i : Fin k ↦ (spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀)
          ⟨3 + k + i.1, by omega⟩) p := by
  have hlap : Δ (annularModeExpansion ρ 0 0 m j u₁) p =
      ∑ i : Fin k, (∑ l : Fin (k + 1), zernikeUnweightedLaplacianMatrix ρ 0 0 m i.1 l.1 * u₁ l) *
        zernikeAnnularMode ρ 2 2 m j i.1 p := by
    rw [annularModeExpansion_def, laplacian_finset_sum univ u₁
      (fun l ↦ zernikeAnnularMode ρ 0 0 m j l.1)
      (fun l _ ↦ contDiff_zernikeAnnularMode _ _ _ _ _ _)]
    have hterm : ∀ l : Fin (k + 1), u₁ l * Δ (zernikeAnnularMode ρ 0 0 m j l.1) p =
        ∑ i : Fin k, (zernikeUnweightedLaplacianMatrix ρ 0 0 m i.1 l.1 * u₁ l) *
          zernikeAnnularMode ρ 2 2 m j i.1 p := fun l ↦ by
      rw [laplacian_zernikeAnnularMode hρ₀ hρ₁ (by norm_num) (by norm_num) m j l.1 p, zero_add,
        sum_subset (Finset.range_mono (Nat.le_of_lt_succ l.2)) fun i hi hni ↦ by
          rw [zernikeUnweightedLaplacianMatrix_eq_zero hρ₀ hρ₁ (by norm_num) (by norm_num) m
            (by have := mem_range.mp hi; have := mem_range.not.mp hni; omega), zero_mul],
        ← Fin.sum_univ_eq_sum_range _ k, mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
    simp_rw [hterm]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ (sum_mul _ _ _).symm
  have hlow : annularModeExpansion ρ 0 0 m j u₁ p =
      (∑ i : Fin k, (∑ l : Fin (k + 1), zernikeUnweightedLoweringMatrix ρ m i.1 l.1 * u₁ l) *
        zernikeAnnularMode ρ 2 2 m j i.1 p) +
        zernikeUnweightedLoweringMatrix ρ m k k * u₁ (Fin.last k) * tauMode1 ρ m j k p := by
    rw [annularModeExpansion_apply]
    have hterm : ∀ l : Fin (k + 1), u₁ l * zernikeAnnularMode ρ 0 0 m j l.1 p =
        (∑ i : Fin k, (zernikeUnweightedLoweringMatrix ρ m i.1 l.1 * u₁ l) *
          zernikeAnnularMode ρ 2 2 m j i.1 p) +
          (zernikeUnweightedLoweringMatrix ρ m k l.1 * u₁ l) * tauMode1 ρ m j k p := fun l ↦ by
      rw [zernikeAnnularMode_eq_sum_unweightedLowering hρ₀ hρ₁ m j l.1 p,
        sum_subset (Finset.range_mono l.2) fun i hi hni ↦ by
          rw [zernikeUnweightedLoweringMatrix_eq_zero hρ₀ hρ₁ m
            (Or.inl (by have := mem_range.mp hi; have := mem_range.not.mp hni; omega)), zero_mul],
        sum_range_succ, ← Fin.sum_univ_eq_sum_range _ k, mul_add, mul_sum, tauMode1_apply]
      congr 1
      · exact sum_congr rfl fun i _ ↦ by ring
      · ring
    simp_rw [hterm]
    rw [sum_add_distrib, sum_comm]
    congr 1
    · exact sum_congr rfl fun i _ ↦ (sum_mul _ _ _).symm
    · rw [← sum_mul, Fin.sum_univ_castSucc]
      have hz : ∑ l : Fin k, zernikeUnweightedLoweringMatrix ρ m k l.castSucc.1 * u₁ l.castSucc =
          0 :=
        sum_eq_zero fun l _ ↦ by
          rw [Fin.val_castSucc, zernikeUnweightedLoweringMatrix_eq_zero hρ₀ hρ₁ m (Or.inl l.2),
            zero_mul]
      rw [hz, zero_add, Fin.val_last]
  have htau0 : c₀ * tauMode0 ρ m j k p =
      ∑ i : Fin k, (if i.1 + 1 = k then c₀ else 0) * zernikeAnnularMode ρ 2 2 m j i.1 p := by
    let ilast : Fin k := ⟨k - 1, by omega⟩
    rw [sum_eq_single ilast
      (fun i _ hne ↦ by
        rw [ite_eq_right_iff.mpr fun hi ↦
          absurd (by ext; dsimp [ilast]; omega : i = ilast) hne, zero_mul])
      (fun h ↦ absurd (mem_univ ilast) h)]
    simp only [ilast, show k - 1 + 1 = k by omega, ↓reduceIte, tauMode0_apply]
  rw [hlap, hlow, htau0, annularHelmholtzTauCoeff_def, annularModeExpansion_apply]
  have hcomb : ∀ a b d : ℝ, a + lam * (b + zernikeUnweightedLoweringMatrix ρ m k k *
      u₁ (Fin.last k) * tauMode1 ρ m j k p) + d +
        -lam * zernikeUnweightedLoweringMatrix ρ m k k * u₁ (Fin.last k) * tauMode1 ρ m j k p =
      a + lam * b + d := fun _ _ _ ↦ by ring
  rw [hcomb, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [spectralElementMatrix_mulVec_ann_row]
  simp only [add_mul, sum_add_distrib, mul_assoc]
  rw [← mul_assoc, mul_sum]

private lemma eq_zero_of_sum_C_mul_eq_zero {q : ℕ → ℝ[X]}
    (hdeg : ∀ i, (q i).natDegree = i) (hne : ∀ i, q i ≠ 0) :
    ∀ {k : ℕ} {d : ℕ → ℝ}, (∑ i ∈ range k, C (d i) * q i = 0) → ∀ i < k, d i = 0
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, d, hsum, i, hi => by
    have hdk : d k = 0 := by
      have hc := congrArg (Polynomial.lcoeff ℝ k) hsum
      rw [map_sum, map_zero, sum_range_succ] at hc
      simp only [lcoeff_apply] at hc
      rw [sum_eq_zero fun l hl ↦ coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt
        ((hdeg l).trans_lt (mem_range.mp hl))), zero_add, coeff_C_mul,
        show (q k).coeff k = (q k).leadingCoeff by rw [← Polynomial.coeff_natDegree, hdeg k]] at hc
      exact (mul_eq_zero.mp hc).resolve_right (leadingCoeff_ne_zero.mpr (hne k))
    rw [sum_range_succ, hdk, map_zero, zero_mul, add_zero] at hsum
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact eq_zero_of_sum_C_mul_eq_zero hdeg hne hsum i hlt
    · exact hdk

private lemma diskModeExpansion_eq_on_disk_iff {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} {j : Fin 2}
    (hmj : (m, j) ≠ (0, 0)) {k : ℕ} (a b : Fin k → ℝ) :
    (∀ p : Euclid2, ‖p‖ ≤ ρ → diskModeExpansion ρ 2 m j a p = diskModeExpansion ρ 2 m j b p) ↔
      a = b := by
  refine ⟨fun hp ↦ ?_, fun h p _ ↦ by rw [h]⟩
  let d : ℕ → ℝ := fun i ↦ if h : i < k then a ⟨i, h⟩ - b ⟨i, h⟩ else 0
  let P : ℝ[X] := ∑ i ∈ range k, C (d i) * Polynomial.orthonormalJacobiPoly 2 m i
  obtain ⟨θ₀, hθ₀⟩ := exists_fourierMode_ne_zero hmj
  have hroot : Set.Icc (0 : ℝ) 1 ⊆ {x : ℝ | P.IsRoot x} := fun x hx ↦ by
    let s : ℝ := Real.sqrt ((x + 1) / 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith [hx.1])
    have hs_le : s ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [hx.2])
    have hs_sq : 2 * s ^ 2 - 1 = x := by dsimp [s]; rw [Real.sq_sqrt (by linarith [hx.1])]; ring
    let p : Euclid2 := !₂[(ρ * s) * Real.cos θ₀, (ρ * s) * Real.sin θ₀]
    have hp_norm : ‖p‖ ≤ ρ := by rw [norm_polar_vec2 (mul_nonneg hρ.le hs_pos.le) θ₀]; nlinarith
    have hsmul : ρ⁻¹ • p = !₂[s * Real.cos θ₀, s * Real.sin θ₀] := by
      ext c; fin_cases c <;> dsimp [p] <;> field_simp [hρ.ne']
    have hsub := sub_eq_zero.mpr (hp p hp_norm)
    rw [diskModeExpansion_apply, diskModeExpansion_apply, ← sum_sub_distrib] at hsub
    have hsub2 : (s ^ m * fourierMode m j θ₀) * P.eval x = 0 := by
      rw [← hsub]; dsimp only [P]
      rw [eval_finsetSum, mul_sum, ← Fin.sum_univ_eq_sum_range
        (fun i ↦ (s ^ m * fourierMode m j θ₀) *
          (C (d i) * Polynomial.orthonormalJacobiPoly 2 m i).eval x) k]
      refine sum_congr rfl fun l _ ↦ ?_
      simp only [d, l.2, ↓reduceDIte, Fin.eta, eval_mul, eval_C, scaledZernikeDiskMode_apply,
        hsmul, zernikeDiskMode_apply, ← pow_mul_fourierMode_eq_planarHarmonicY,
        norm_sq_polar_vec2, hs_sq]; ring
    exact (mul_eq_zero.mp hsub2).resolve_left (mul_ne_zero (pow_ne_zero m hs_pos.ne') hθ₀)
  have hP0 : P = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot P ((Set.Icc_infinite zero_lt_one).mono hroot)
  have hm : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd0 := eq_zero_of_sum_C_mul_eq_zero
    (Polynomial.natDegree_orthonormalJacobiPoly (by norm_num : (-1 : ℝ) < 2) hm)
    (Polynomial.orthonormalJacobiPoly_ne_zero (by norm_num : (-1 : ℝ) < 2) hm) hP0
  ext i; have hi := hd0 i.1 i.2; simp only [d, i.2, ↓reduceDIte, Fin.eta] at hi
  exact sub_eq_zero.mp hi

private lemma annularModeExpansion_eq_on_annulus_iff {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {m : ℕ} {j : Fin 2} (hmj : (m, j) ≠ (0, 0)) {k : ℕ} (a b : Fin k → ℝ) :
    (∀ p ∈ annularDomain ρ,
        annularModeExpansion ρ 2 2 m j a p = annularModeExpansion ρ 2 2 m j b p) ↔
      a = b := by
  refine ⟨fun hp ↦ ?_, fun h p _ ↦ by rw [h]⟩
  set t : ℝ := (1 - ρ ^ 2)⁻¹
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have ht : 1 < t := (one_lt_inv₀ h1ρ).mpr (by nlinarith)
  let d : ℕ → ℝ := fun i ↦ if h : i < k then a ⟨i, h⟩ - b ⟨i, h⟩ else 0
  let P : ℝ[X] := ∑ i ∈ range k, C (d i) * Polynomial.semiclassicalJacobiPoly t 2 2 m i
  obtain ⟨θ₀, hθ₀⟩ := exists_fourierMode_ne_zero hmj
  have hroot : Set.Icc (0 : ℝ) 1 ⊆ {x : ℝ | P.IsRoot x} := fun x hx ↦ by
    let r : ℝ := Real.sqrt (1 - (1 - ρ ^ 2) * x)
    have hr_ge : ρ ≤ r := by
      rw [← Real.sqrt_sq hρ₀.le]; exact Real.sqrt_le_sqrt (by nlinarith [hx.2])
    have hr_le : r ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [hx.1])
    have hr_pos : 0 < r := lt_of_lt_of_le hρ₀ hr_ge
    have htau : (1 - r ^ 2) / (1 - ρ ^ 2) = x := by
      dsimp [r]; rw [Real.sq_sqrt (by nlinarith [sq_nonneg ρ, hx.2])]; field_simp [h1ρ.ne']; ring
    let p : Euclid2 := !₂[r * Real.cos θ₀, r * Real.sin θ₀]
    have hp_mem : p ∈ annularDomain ρ := by
      rw [mem_annularDomain_iff, norm_polar_vec2 hr_pos.le θ₀]; exact ⟨hr_ge, hr_le⟩
    have hsub := sub_eq_zero.mpr (hp p hp_mem)
    rw [annularModeExpansion_apply, annularModeExpansion_apply, ← sum_sub_distrib] at hsub
    have hsub2 : (r ^ m * fourierMode m j θ₀) * P.eval x = 0 := by
      rw [← hsub]; dsimp only [P]
      rw [eval_finsetSum, mul_sum, ← Fin.sum_univ_eq_sum_range
        (fun i ↦ (r ^ m * fourierMode m j θ₀) *
          (C (d i) * Polynomial.semiclassicalJacobiPoly t 2 2 m i).eval x) k]
      refine sum_congr rfl fun l _ ↦ ?_
      dsimp only [p, t]
      simp only [d, l.2, ↓reduceDIte, Fin.eta, eval_mul, eval_C, zernikeAnnularMode_apply,
        annularTauEuclid_apply, norm_sq_polar_vec2]
      rw [← pow_mul_fourierMode_eq_planarHarmonicY, htau]; ring
    exact (mul_eq_zero.mp hsub2).resolve_left (mul_ne_zero (pow_ne_zero m hr_pos.ne') hθ₀)
  have hP0 : P = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot P ((Set.Icc_infinite zero_lt_one).mono hroot)
  have hd0 := eq_zero_of_sum_C_mul_eq_zero
    (Polynomial.natDegree_semiclassicalJacobiPoly ht (by norm_num) (by norm_num) m)
    (Polynomial.semiclassicalJacobiPoly_ne_zero ht (by norm_num) (by norm_num) m) hP0
  ext i; have hi := hd0 i.1 i.2; simp only [d, i.2, ↓reduceDIte, Fin.eta] at hi
  exact sub_eq_zero.mp hi

/-- Bidirectional Helmholtz strong-form soundness (`alg:spectral-element`, `eq:Am`): for
`0 < ρ < 1`, `1 ≤ k`, and active Fourier mode `(m, j) ≠ (0, 0)`, solving
`spectralElementMatrix ρ lam m k` for `(u₀, u₁, c₀)` is equivalent to the outer homogeneous
Dirichlet boundary condition on `‖p‖ = 1`, the tau-augmented interface jump condition at `r = ρ`,
outward radial-derivative continuity at `r = ρ`, and the tau-augmented Helmholtz equations on the
disk `{p | ‖p‖ ≤ ρ}` and annulus `annularDomain ρ`. -/
theorem spectralElement_helmholtz_soundness {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (lam : ℝ)
    {m k : ℕ} (hk : 1 ≤ k) {j : Fin 2} (hmj : (m, j) ≠ (0, 0))
    (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ) (f₀ f₁ : Fin k → ℝ) :
    spectralElementMatrix ρ lam m k *ᵥ spectralElementVec u₀ u₁ c₀ = spectralElementRHS f₀ f₁ ↔
      (∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = 1 → annularModeExpansion ρ 0 0 m j u₁ p = 0) ∧
      (∀ θ : ℝ, diskModeExpansion ρ 0 m j u₀ !₂[ρ * Real.cos θ, ρ * Real.sin θ] -
        annularModeExpansion ρ 0 0 m j u₁ !₂[ρ * Real.cos θ, ρ * Real.sin θ] +
        (1 - Real.exp (-((m : ℝ) + 1))) * c₀ * fourierMode m j θ = 0) ∧
      (∀ θ : ℝ,
        deriv (fun r : ℝ ↦ diskModeExpansion ρ 0 m j u₀ !₂[r * Real.cos θ, r * Real.sin θ]) ρ =
          deriv (fun r : ℝ ↦
            annularModeExpansion ρ 0 0 m j u₁ !₂[r * Real.cos θ, r * Real.sin θ]) ρ) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ ρ →
        Δ (diskModeExpansion ρ 0 m j u₀) p + lam * diskModeExpansion ρ 0 m j u₀ p +
          diskHelmholtzTauCoeff lam m k u₀ * tauMode2 ρ m j k p =
          diskModeExpansion ρ 2 m j f₀ p) ∧
      (∀ p ∈ annularDomain ρ,
        Δ (annularModeExpansion ρ 0 0 m j u₁) p + lam * annularModeExpansion ρ 0 0 m j u₁ p +
          c₀ * tauMode0 ρ m j k p + annularHelmholtzTauCoeff ρ lam m k u₁ * tauMode1 ρ m j k p =
          annularModeExpansion ρ 2 2 m j f₁ p) := by
  set rhs := spectralElementRHS f₀ f₁
  rw [(annularModeExpansion_outer_trace_eq_zero_iff ρ lam hmj u₀ u₁ c₀).1,
    (spectralElement_interface_value_iff ρ lam hmj u₀ u₁ c₀).1,
    spectralElement_interface_radialDeriv_iff ρ lam hmj u₀ u₁ c₀]
  simp_rw [disk_helmholtz_expansion_eq hρ₀.ne' lam m k j u₀ u₁ c₀,
    annular_helmholtz_expansion_eq hρ₀ hρ₁ lam hk m j u₀ u₁ c₀]
  rw [diskModeExpansion_eq_on_disk_iff hρ₀ hmj _ f₀,
    annularModeExpansion_eq_on_annulus_iff hρ₀ hρ₁ hmj _ f₁]
  constructor
  · intro h
    refine ⟨by simpa [rhs] using congrFun h 0, by simpa [rhs] using congrFun h ⟨1, by omega⟩,
      by simpa [rhs] using congrFun h ⟨2, by omega⟩, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simpa [rhs, show ¬ (3 + i.1 < 3) by omega, show 3 + i.1 < 3 + k by omega] using
        congrFun h ⟨3 + i.1, by omega⟩
    · simpa [rhs, show ¬ (3 + k + i.1 < 3) by omega, show ¬ (3 + k + i.1 < 3 + k) by omega] using
        congrFun h ⟨3 + k + i.1, by omega⟩
  · rintro ⟨hr0, hr1, hr2, hd, ha⟩; ext row
    by_cases h0 : row.1 = 0
    · rw [show row = 0 by ext; exact h0]; simpa [rhs] using hr0
    · by_cases h1 : row.1 = 1
      · rw [show row = ⟨1, by omega⟩ by ext; exact h1]; simpa [rhs] using hr1
      · by_cases h2 : row.1 = 2
        · rw [show row = ⟨2, by omega⟩ by ext; exact h2]; simpa [rhs] using hr2
        · have hge3 : ¬ (row.1 < 3) := by omega
          by_cases hdk : row.1 < 3 + k
          · let i : Fin k := ⟨row.1 - 3, by omega⟩
            have hi := congrFun hd i
            rw [show (⟨3 + i.1, by omega⟩ : Fin (2 * k + 3)) = row by ext; dsimp [i]; omega] at hi
            simpa [rhs, hge3, hdk, i] using hi
          · let i : Fin k := ⟨row.1 - (3 + k), by omega⟩
            have hi := congrFun ha i
            rw [show (⟨3 + k + i.1, by omega⟩ : Fin (2 * k + 3)) = row by
              ext; dsimp [i]; omega] at hi
            simpa [rhs, hge3, hdk, i] using hi

/-- Bidirectional Poisson strong-form soundness (`eq:tau1`–`eq:tau9`, `lam = 0`): solving
`spectralElementMatrix ρ 0 m k` is equivalent to solving `fullTauSpectralElementMatrix` with
`c₁ = 0 ∧ c₂ = 0` and satisfying `Δ u_disk = f_disk` on `{p | ‖p‖ ≤ ρ}` and
`Δ u_ann + c₀ τ₀ = f_ann` on `annularDomain ρ` together with the boundary and interface rows. -/
theorem spectralElement_poisson_soundness {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {m k : ℕ} (hk : 1 ≤ k) {j : Fin 2} (hmj : (m, j) ≠ (0, 0))
    (u₀ u₁ : Fin (k + 1) → ℝ) (c₀ : ℝ) (f₀ f₁ : Fin k → ℝ) :
    spectralElementMatrix ρ 0 m k *ᵥ spectralElementVec u₀ u₁ c₀ = spectralElementRHS f₀ f₁ ↔
      (∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = 1 → annularModeExpansion ρ 0 0 m j u₁ p = 0) ∧
      (∀ θ : ℝ, diskModeExpansion ρ 0 m j u₀ !₂[ρ * Real.cos θ, ρ * Real.sin θ] -
        annularModeExpansion ρ 0 0 m j u₁ !₂[ρ * Real.cos θ, ρ * Real.sin θ] +
        (1 - Real.exp (-((m : ℝ) + 1))) * c₀ * fourierMode m j θ = 0) ∧
      (∀ θ : ℝ,
        deriv (fun r : ℝ ↦ diskModeExpansion ρ 0 m j u₀ !₂[r * Real.cos θ, r * Real.sin θ]) ρ =
          deriv (fun r : ℝ ↦
            annularModeExpansion ρ 0 0 m j u₁ !₂[r * Real.cos θ, r * Real.sin θ]) ρ) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ ρ →
        Δ (diskModeExpansion ρ 0 m j u₀) p = diskModeExpansion ρ 2 m j f₀ p) ∧
      (∀ p ∈ annularDomain ρ,
        Δ (annularModeExpansion ρ 0 0 m j u₁) p + c₀ * tauMode0 ρ m j k p =
          annularModeExpansion ρ 2 2 m j f₁ p) := by
  simpa using spectralElement_helmholtz_soundness hρ₀ hρ₁ 0 hk hmj u₀ u₁ c₀ f₀ f₁

/-- Assembled global 2D disk-cell approximation (`alg:spectral-element`, `INTERLACE` step 5) up to
polynomial truncation degree `N`. -/
def spectralElementDiskSolution (ρ : ℝ) (N : ℕ)
    (u₀ : ∀ m, Fin 2 → Fin (spectralElementRadialCount N m + 1) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ m ∈ range (N + 1), ∑ j : Fin 2,
    if (m, j) = (0, 0) then 0 else diskModeExpansion ρ 0 m j (u₀ m j) p
theorem spectralElementDiskSolution_def (ρ : ℝ) (N : ℕ)
    (u₀ : ∀ m, Fin 2 → Fin (spectralElementRadialCount N m + 1) → ℝ) :
    spectralElementDiskSolution ρ N u₀ = fun p ↦ ∑ m ∈ range (N + 1), ∑ j : Fin 2,
      if (m, j) = (0, 0) then 0 else diskModeExpansion ρ 0 m j (u₀ m j) p := by rfl

/-- Assembled global 2D annulus-cell approximation (`alg:spectral-element`, `INTERLACE` step 5) up
to polynomial truncation degree `N`. -/
def spectralElementAnnulusSolution (ρ : ℝ) (N : ℕ)
    (u₁ : ∀ m, Fin 2 → Fin (spectralElementRadialCount N m + 1) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ m ∈ range (N + 1), ∑ j : Fin 2,
    if (m, j) = (0, 0) then 0 else annularModeExpansion ρ 0 0 m j (u₁ m j) p
theorem spectralElementAnnulusSolution_def (ρ : ℝ) (N : ℕ)
    (u₁ : ∀ m, Fin 2 → Fin (spectralElementRadialCount N m + 1) → ℝ) :
    spectralElementAnnulusSolution ρ N u₁ = fun p ↦ ∑ m ∈ range (N + 1), ∑ j : Fin 2,
      if (m, j) = (0, 0) then 0 else annularModeExpansion ρ 0 0 m j (u₁ m j) p := by rfl

private lemma laplacian_active_mode_sum (N : ℕ) (g : ℕ → Fin 2 → Euclid2 → ℝ)
    (hg : ∀ m ≤ N, ∀ j : Fin 2, ContDiff ℝ 2 (g m j)) (p : Euclid2) :
    Δ (fun q ↦ ∑ m ∈ range (N + 1), ∑ j : Fin 2, if (m, j) = (0, 0) then 0 else g m j q) p =
      ∑ m ∈ range (N + 1), ∑ j : Fin 2, if (m, j) = (0, 0) then 0 else Δ (g m j) p := by
  have hcd : ∀ m ∈ range (N + 1), ContDiff ℝ 2
      (fun q ↦ ∑ j : Fin 2, if (m, j) = (0, 0) then (0 : ℝ) else g m j q) := fun m hm ↦
    ContDiff.sum fun j _ ↦ by
      split_ifs; · exact contDiff_const
      · exact hg m (Nat.lt_succ_iff.mp (mem_range.mp hm)) j
  rw [show (fun q ↦ ∑ m ∈ range (N + 1), ∑ j : Fin 2, if (m, j) = (0, 0) then 0 else g m j q) =
      fun q ↦ ∑ m ∈ range (N + 1), (1 : ℝ) *
        (∑ j : Fin 2, if (m, j) = (0, 0) then 0 else g m j q) by ext q; simp,
    laplacian_finset_sum (range (N + 1)) (fun _ ↦ 1) _ hcd p]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [one_mul, show (fun q ↦ ∑ j : Fin 2, if (m, j) = (0, 0) then (0 : ℝ) else g m j q) =
      fun q ↦ ∑ j ∈ (univ : Finset (Fin 2)), (1 : ℝ) *
        (if (m, j) = (0, 0) then 0 else g m j q) by ext q; simp,
    laplacian_finset_sum univ (fun _ ↦ 1) _ (fun j _ ↦ by
      split_ifs; · exact contDiff_const
      · exact hg m (Nat.lt_succ_iff.mp (mem_range.mp hm)) j) p]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [one_mul]; split_ifs
  · simp [congrFun (InnerProductSpace.laplacian_const (E := Euclid2) (c := (0 : ℝ))) p]
  · rfl

/-- Global multi-mode `alg:spectral-element` Poisson synthesis: when every active Fourier mode
`m ≤ N`, `(m, j) ≠ (0, 0)` (`Even N`) solves `spectralElementMatrix ρ 0 m k`, the interlaced 2D
solutions satisfy the homogeneous outer Dirichlet condition on `‖p‖ = 1` and exact Poisson PDEs on
the disk and annulus cells. -/
theorem spectralElement_global_poisson_soundness {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {N : ℕ} (hN : Even N)
    (u₀ u₁ : ∀ m, Fin 2 → Fin (spectralElementRadialCount N m + 1) → ℝ)
    (c₀ : ℕ → Fin 2 → ℝ)
    (f₀ f₁ : ∀ m, Fin 2 → Fin (spectralElementRadialCount N m) → ℝ)
    (hsolve : ∀ m ≤ N, ∀ j : Fin 2, (m, j) ≠ (0, 0) →
      spectralElementMatrix ρ 0 m (spectralElementRadialCount N m) *ᵥ
        spectralElementVec (u₀ m j) (u₁ m j) (c₀ m j) = spectralElementRHS (f₀ m j) (f₁ m j)) :
    (∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = 1 → spectralElementAnnulusSolution ρ N u₁ p = 0) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ ρ →
      Δ (spectralElementDiskSolution ρ N u₀) p =
        ∑ m ∈ range (N + 1), ∑ j : Fin 2,
          if (m, j) = (0, 0) then 0 else diskModeExpansion ρ 2 m j (f₀ m j) p) ∧
    (∀ p ∈ annularDomain ρ,
      Δ (spectralElementAnnulusSolution ρ N u₁) p +
        (∑ m ∈ range (N + 1), ∑ j : Fin 2,
          if (m, j) = (0, 0) then 0
          else c₀ m j * tauMode0 ρ m j (spectralElementRadialCount N m) p) =
        ∑ m ∈ range (N + 1), ∑ j : Fin 2,
          if (m, j) = (0, 0) then 0 else annularModeExpansion ρ 2 2 m j (f₁ m j) p) := by
  have hmode : ∀ m ≤ N, ∀ j : Fin 2, (m, j) ≠ (0, 0) →
      (∀ p : Euclid2, ‖p‖ = 1 → annularModeExpansion ρ 0 0 m j (u₁ m j) p = 0) ∧
      (∀ p : Euclid2, ‖p‖ ≤ ρ →
        Δ (diskModeExpansion ρ 0 m j (u₀ m j)) p = diskModeExpansion ρ 2 m j (f₀ m j) p) ∧
      (∀ p ∈ annularDomain ρ,
        Δ (annularModeExpansion ρ 0 0 m j (u₁ m j)) p +
          c₀ m j * tauMode0 ρ m j (spectralElementRadialCount N m) p =
          annularModeExpansion ρ 2 2 m j (f₁ m j) p) := fun m hm j hmj ↦ by
    have hk := (add_two_mul_pred_spectralElementRadialCount hN hm).1
    have hs := (spectralElement_poisson_soundness hρ₀ hρ₁ hk hmj
      (u₀ m j) (u₁ m j) (c₀ m j) (f₀ m j) (f₁ m j)).mp (hsolve m hm j hmj)
    exact ⟨hs.1, hs.2.2.2.1, hs.2.2.2.2⟩
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [spectralElementAnnulusSolution_def]
    refine sum_eq_zero fun m hm ↦ sum_eq_zero fun j _ ↦ ?_
    split_ifs with hmj; · rfl
    · exact (hmode m (Nat.lt_succ_iff.mp (mem_range.mp hm)) j hmj).1 p hp
  · rw [spectralElementDiskSolution_def, laplacian_active_mode_sum N
      (fun m j ↦ diskModeExpansion ρ 0 m j (u₀ m j)) (fun m _ j ↦ ContDiff.sum fun l _ ↦
        contDiff_const.mul (contDiff_scaledZernikeDiskMode _ _ _ _ _)) p]
    refine sum_congr rfl fun m hm ↦ sum_congr rfl fun j _ ↦ ?_
    split_ifs with hmj; · rfl
    · exact (hmode m (Nat.lt_succ_iff.mp (mem_range.mp hm)) j hmj).2.1 p hp
  · rw [spectralElementAnnulusSolution_def, laplacian_active_mode_sum N
      (fun m j ↦ annularModeExpansion ρ 0 0 m j (u₁ m j)) (fun m _ j ↦ ContDiff.sum fun l _ ↦
        contDiff_const.mul (contDiff_zernikeAnnularMode _ _ _ _ _ _)) p, ← sum_add_distrib]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
    split_ifs with hmj; · simp
    · exact (hmode m (Nat.lt_succ_iff.mp (mem_range.mp hm)) j hmj).2.2 p hp

/-! ### Nonsingularity of Repaired $A_m$ and $\rho = 1/2$ Intended-Domain Witness -/

/-- For every inner radius `0 < ρ < 1`, the repaired `5 × 5` Poisson spectral element matrix
`spectralElementMatrix ρ 0 0 1` (`m = 0`, `k = 1`, `lam = 0`, contrasting with
`not_isUnit_printedSpectralElementMatrix`) is invertible. -/
theorem isUnit_spectralElementMatrix_zero_zero_one {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    IsUnit (spectralElementMatrix ρ 0 0 1) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv
  suffices hker : ∀ v : Fin 5 → ℝ, spectralElementMatrix ρ 0 0 1 *ᵥ v = 0 → v = 0 by
    exact sub_eq_zero.mp (hker (v₁ - v₂) (by rw [Matrix.mulVec_sub, hv, sub_self]))
  intro v hv0
  let u₀ : Fin 2 → ℝ := fun l ↦ v ⟨l.1, by omega⟩
  let u₁ : Fin 2 → ℝ := fun l ↦ v ⟨2 + l.1, by omega⟩
  let c₀ : ℝ := v 4
  have hv_eq : v = spectralElementVec u₀ u₁ c₀ := by ext col; fin_cases col <;> rfl
  rw [hv_eq] at hv0 ⊢
  set t : ℝ := (1 - ρ ^ 2)⁻¹
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have ht : 1 < t := (one_lt_inv₀ h1ρ).mpr (by nlinarith)
  obtain ⟨hleg0, hleg1, _⟩ := Polynomial.semiclassicalJacobiPoly_legendre_witness ht
  have hu01 : u₀ 1 = 0 := by
    have hr3 := congrFun hv0 ⟨3, by decide⟩
    rw [Pi.zero_apply, show (⟨3, by decide⟩ : Fin 5) = ⟨3 + (0 : Fin 1).1, by omega⟩ from rfl,
      spectralElementMatrix_mulVec_disk_row, Fin.sum_univ_two] at hr3
    simp only [Fin.val_zero, Fin.val_one, zero_mul, add_zero,
      scaledZernikeDiskLaplacianMatrix_eq_zero ρ 0 (show 0 + 1 ≠ 0 by decide), zero_add] at hr3
    exact (mul_eq_zero.mp hr3).resolve_left
      (scaledZernikeDiskLaplacianMatrix_succ_pos hρ₀.ne' 0 0).ne'
  have hd0_fn : (fun r : ℝ ↦ scaledZernikeDiskMode ρ 0 0 1 0 !₂[r, 0]) =
      fun _ ↦ (Real.sqrt 2)⁻¹ := by
    ext r
    rw [scaledZernikeDiskMode_apply, smul_vec2_zero, zernikeDiskMode_apply,
      planarHarmonicY_one_vec2_zero, pow_zero, one_mul, Nat.cast_zero,
      Polynomial.orthonormalJacobiPoly_legendre_zero, eval_C]
  have hZ0_fn : (fun r : ℝ ↦ zernikeAnnularMode ρ 0 0 0 1 0 !₂[r, 0]) = fun _ ↦ 1 := by
    ext r
    rw [zernikeAnnularMode_apply, planarHarmonicY_one_vec2_zero, pow_zero, one_mul, Nat.cast_zero,
      show (1 - ρ ^ 2)⁻¹ = t from rfl, hleg0, eval_one]
  have hZ1_fn : (fun r : ℝ ↦ zernikeAnnularMode ρ 0 0 0 1 1 !₂[r, 0]) =
      fun r ↦ Real.sqrt 3 * (2 * t * (1 - r ^ 2) - 1) := by
    ext r
    rw [zernikeAnnularMode_apply, planarHarmonicY_one_vec2_zero, pow_zero, one_mul, Nat.cast_zero,
      show (1 - ρ ^ 2)⁻¹ = t from rfl, hleg1, annularTauEuclid_apply, norm_sq_vec2_zero,
      div_eq_inv_mul, show (1 - ρ ^ 2)⁻¹ = t from rfl]
    simp [eval_mul, eval_sub, eval_C, eval_X, mul_assoc]
  have hu11 : u₁ 1 = 0 := by
    have hr2 := congrFun hv0 ⟨2, by decide⟩
    rw [Pi.zero_apply, spectralElementMatrix_mulVec_row2] at hr2
    have hdd : (fun r : ℝ ↦ diskModeExpansion ρ 0 0 1 u₀ !₂[r, 0]) =
        fun _ ↦ u₀ 0 * (Real.sqrt 2)⁻¹ := by
      ext r; rw [diskModeExpansion_apply, Fin.sum_univ_two, Fin.val_zero, hu01, zero_mul, add_zero]
      exact congrArg (u₀ 0 * ·) (congrFun hd0_fn r)
    have hda : (fun r : ℝ ↦ annularModeExpansion ρ 0 0 0 1 u₁ !₂[r, 0]) =
        fun r ↦ u₁ 0 + u₁ 1 * (Real.sqrt 3 * (2 * t * (1 - r ^ 2) - 1)) := by
      ext r; rw [annularModeExpansion_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
      rw [congrFun hZ0_fn r, congrFun hZ1_fn r]; ring
    have hder_a : HasDerivAt (fun r : ℝ ↦ u₁ 0 + u₁ 1 * (Real.sqrt 3 * (2 * t * (1 - r ^ 2) - 1)))
        (u₁ 1 * (-4 * Real.sqrt 3 * t * ρ)) ρ := by
      have hsq : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2 * ρ) ρ :=
        ((hasDerivAt_pow 2 ρ).const_sub 1).congr_deriv (by ring)
      have hlin := ((hsq.const_mul (2 * t)).sub_const 1).const_mul (Real.sqrt 3)
      exact ((hasDerivAt_const ρ (u₁ 0)).add (hlin.const_mul (u₁ 1))).congr_deriv (by ring)
    rw [hdd, hda, deriv_const, hder_a.deriv, zero_sub, neg_eq_zero] at hr2
    have hcoef_ne : -4 * Real.sqrt 3 * t * ρ ≠ 0 := by
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have ht_pos : 0 < t := by linarith
      have : 0 < 4 * Real.sqrt 3 * t * ρ := by positivity
      linarith
    exact (mul_eq_zero.mp hr2).resolve_right hcoef_ne
  have hu10 : u₁ 0 = 0 := by
    have hr0 := congrFun hv0 0
    rw [Pi.zero_apply, spectralElementMatrix_mulVec_row0, annularModeExpansion_apply,
      Fin.sum_univ_two, Fin.val_zero, hu11, zero_mul, add_zero, congrFun hZ0_fn 1, mul_one] at hr0
    exact hr0
  have hc0 : c₀ = 0 := by
    have hr4 := congrFun hv0 ⟨4, by decide⟩
    rw [Pi.zero_apply,
      show (⟨4, by decide⟩ : Fin 5) = ⟨3 + 1 + (0 : Fin 1).1, by omega⟩ from rfl,
      spectralElementMatrix_mulVec_ann_row, Fin.sum_univ_two, hu10, hu11] at hr4
    simpa using hr4
  have hu00 : u₀ 0 = 0 := by
    have hr1 := congrFun hv0 ⟨1, by decide⟩
    rw [Pi.zero_apply, spectralElementMatrix_mulVec_row1, diskModeExpansion_apply,
      annularModeExpansion_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.val_zero, hu01, hu10,
      hu11, hc0, congrFun hd0_fn ρ] at hr1
    simp only [zero_mul, add_zero, sub_zero, mul_zero] at hr1
    have hs2_ne : (Real.sqrt 2)⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    exact (mul_eq_zero.mp hr1).resolve_right hs2_ne
  ext col; fin_cases col <;> simp [spectralElementVec_apply, hu00, hu01, hu10, hu11, hc0]

/-- Nonvanishing determinant of `spectralElementMatrix ρ 0 0 1` for every `0 < ρ < 1` (contrasting
with `det_printedSpectralElementMatrix_eq_zero`). -/
theorem det_spectralElementMatrix_zero_zero_one_ne_zero {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (spectralElementMatrix ρ 0 0 1).det ≠ 0 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_spectralElementMatrix_zero_zero_one hρ₀ hρ₁)
  exact hu.ne_zero

/-- Concrete `ρ = 1 / 2` nonvanishing determinant witness for `spectralElementMatrix`. -/
theorem det_spectralElementMatrix_half_zero_zero_one_ne_zero :
    (spectralElementMatrix (1 / 2) 0 0 1).det ≠ 0 :=
  det_spectralElementMatrix_zero_zero_one_ne_zero (by norm_num) (by norm_num)

/-- Joint intended-domain witness at `ρ = 1 / 2`, `N = 0` (`m = 0`, `j = 1`, `k = 1`, `lam = 0`):
the repaired spectral element matrix is invertible while the printed `j = 0` matrix is singular, and
for every nontrivial forcing `(f₀, f₁)` there exists a unique solution `(u₀, u₁, c₀)` satisfying all
boundary, interface, and strong-form Poisson conditions on the disk and annulus cells. -/
theorem spectralElement_poisson_half_witness (f₀ f₁ : Fin 1 → ℝ) :
    IsUnit (spectralElementMatrix (1 / 2) 0 0 1) ∧
    (printedSpectralElementMatrix (1 / 2) 0 0 1).det = 0 ∧
    ∃ u₀ u₁ : Fin 2 → ℝ, ∃ c₀ : ℝ,
      spectralElementMatrix (1 / 2) 0 0 1 *ᵥ spectralElementVec u₀ u₁ c₀ =
        spectralElementRHS f₀ f₁ ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = 1 →
        annularModeExpansion (1 / 2) 0 0 0 1 u₁ p = 0) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ 1 / 2 →
        Δ (diskModeExpansion (1 / 2) 0 0 1 u₀) p = diskModeExpansion (1 / 2) 2 0 1 f₀ p) ∧
      (∀ p ∈ annularDomain (1 / 2),
        Δ (annularModeExpansion (1 / 2) 0 0 0 1 u₁) p + c₀ * tauMode0 (1 / 2) 0 1 1 p =
          annularModeExpansion (1 / 2) 2 2 0 1 f₁ p) := by
  have hu := isUnit_spectralElementMatrix_zero_zero_one (ρ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨hu, det_printedSpectralElementMatrix_eq_zero _ _ _ _, ?_⟩
  let A := spectralElementMatrix (1 / 2) 0 0 1
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  let sol : Fin 5 → ℝ := A⁻¹ *ᵥ spectralElementRHS f₀ f₁
  let u₀ : Fin 2 → ℝ := fun l ↦ sol ⟨l.1, by omega⟩
  let u₁ : Fin 2 → ℝ := fun l ↦ sol ⟨2 + l.1, by omega⟩
  let c₀ : ℝ := sol 4
  have hsol_vec : spectralElementVec u₀ u₁ c₀ = sol := by ext col; fin_cases col <;> rfl
  have hmul : A *ᵥ spectralElementVec u₀ u₁ c₀ = spectralElementRHS f₀ f₁ := by
    rw [hsol_vec]; dsimp [sol]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hs := (spectralElement_poisson_soundness (ρ := 1 / 2) (by norm_num) (by norm_num)
    le_rfl (m := 0) (j := 1) (by decide) u₀ u₁ c₀ f₀ f₁).mp hmul
  exact ⟨u₀, u₁, c₀, hmul, hs.1, hs.2.2.2.1, hs.2.2.2.2⟩

end Papers.arxiv_2310_07541
