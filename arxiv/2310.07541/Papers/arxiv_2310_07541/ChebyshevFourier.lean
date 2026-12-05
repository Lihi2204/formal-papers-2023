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

public import Papers.arxiv_2310_07541.PlanarHarmonic
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Scaled-and-Shifted Chebyshev–Fourier Series and Ultraspherical Annular Solver

Formalization of the scaled-and-shifted Chebyshev–Fourier basis on an annulus $\Omega_\rho$
(Section 2) and the ultraspherical $C^{(2)}$ sparse spectral method for the Poisson and Helmholtz
equations on $\Omega_\rho$ (Section 5, Algorithm 5.1) from
`annulus-ops.tex` (`arXiv:2310.07541v2`), proved under standard Lean
axioms.

## Main declarations

* Section 2 Chebyshev Jacobi operator, affine radial coordinate, Fourier modes, and tensor-product
  synthesis (`sec:tensorproduct`, lines 315–403): `chebyshevJacobiMatrix`,
  `X_mul_chebyshev_T_eq_sum`, `mul_eval_chebyshev_T_eq_sum`, `isBanded_chebyshevJacobiMatrix`,
  `annularChebCoord`, `mem_Icc_iff_annularChebCoord_mem_Icc`, `inv_annularChebCoord`,
  `hasDerivAt_annularChebCoord`, `fourierMode`, `pow_mul_fourierMode_eq_planarHarmonicY`,
  `deriv_deriv_fourierMode`, `fourierColMode`, `chebyshevFourierCoeffMatrix`,
  `chebyshevFourier_tensorProduct_reshape`, `chebyshevFourier_tensorProduct_reshape_diag`.
* Section 5 ultraspherical $C^{(2)}$ operators $R$, $X$, $D$ and basis-placement note (`lines
  1222–1232`):
  `linearIndependent_gegenbauerPoly_two`, `chebyshevToUltrasphericalR`,
  `chebyshev_T_eq_sum_gegenbauerPoly_two`, `isBanded_chebyshevToUltrasphericalR`,
  `ultrasphericalRadialMulX`, `mul_eval_gegenbauerPoly_two_annularChebCoord`,
  `isBanded_ultrasphericalRadialMulX`, `ultrasphericalRadialMulXSq`, `chebyshevEulerDiffD`,
  `eulerRadialDiff_eval_chebyshev_T_annularChebCoord`, `isBanded_chebyshevEulerDiffD`,
  `printedEulerDiffRelation_forces_col_one`, `erratum3_dirichlet_annulus_counterexample`.
* Algorithm 5.1 system matrix, Poisson/Helmholtz bandwidths, Lanczos–tau / Galerkin soundness, 2D
  PDE verification, and witness on $\Omega_{1/2}$ (`lines 1233–1293`): `ultrasphericalRHSMap`,
  `chebyshevFourierPDEMatrix`, `isBanded_chebyshevFourierPDEMatrix_poisson`,
  `isBanded_chebyshevFourierPDEMatrix_helmholtz`, `chebyshevFourierSystemMatrix`,
  `chebyshevFourierRHSVec`, `annularChebEval`, `chebyshevFourierResidualMode`,
  `annularRadialResidual`, `chebyshevFourierSystemMatrix_mulVec_eq_iff`,
  `chebyshevFourierSystemMatrix_mulVec_eq_galerkin_iff`, `annularChebFourierMode2D`,
  `laplacian_add_smul_annularChebFourierMode2D_eq`, `chebyshevFourier_helmholtz_annulus_witness`.

## Formalization notes

* Euler radial operator basis swap (`annulus-ops.tex`, Section 5.1, line 1229,
  `arXiv:2310.07541v2`): prints
  $[r^2 \partial_r^2 + r \partial_r] \mathbf{C}^{(2)}(r_\rho) = \mathbf{T}(r_\rho) D$ instead of
  $[r^2 \partial_r^2 + r \partial_r] \mathbf{T}(r_\rho) = \mathbf{C}^{(2)}(r_\rho) D$ required by
  Algorithm 5.1 (`D - m^2 R + \lambda X^2 R`); refuted at $\rho = 1/2$ on column $j = 1$
  ($12 \neq 3$, $4 \neq 1/4$) and on $u(r) = T_2(r_{1/2}) - T_0(r_{1/2})$ at $r = 3/4$
  ($192 \neq 36$).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_07541

open Complex InnerProductSpace Laplacian Matrix Polynomial Polynomial.Chebyshev
open scoped ComplexConjugate Polynomial Topology

/-! ### Section 2: Chebyshev Jacobi matrix, annular coordinate, and Fourier tensor product -/

/-- Infinite Chebyshev Jacobi multiplication matrix entries for `X * T_j`. -/
def chebyshevJacobiMatrix (i j : ℕ) : ℝ :=
  if j = 0 then (if i = 1 then 1 else 0) else if i + 1 = j ∨ i = j + 1 then 1 / 2 else 0
theorem chebyshevJacobiMatrix_def : chebyshevJacobiMatrix = fun i j ↦
    if j = 0 then (if i = 1 then 1 else 0) else if i + 1 = j ∨ i = j + 1 then 1 / 2 else 0 := by
  rfl
@[grind =] theorem chebyshevJacobiMatrix_apply (i j : ℕ) : chebyshevJacobiMatrix i j =
    if j = 0 then (if i = 1 then 1 else 0) else if i + 1 = j ∨ i = j + 1 then 1 / 2 else 0 := by
  rfl
@[simp] theorem chebyshevJacobiMatrix_zero_zero : chebyshevJacobiMatrix 0 0 = 0 := by
  simp [chebyshevJacobiMatrix_apply]
@[simp] theorem chebyshevJacobiMatrix_one_zero : chebyshevJacobiMatrix 1 0 = 1 := by
  simp [chebyshevJacobiMatrix_apply]

/-- Polynomial three-term recurrence `X * T_n = ∑_{i < n + 2} J_{i,n} T_i` in `ℝ[X]`. -/
theorem X_mul_chebyshev_T_eq_sum (n : ℕ) :
    X * T ℝ n = ∑ i ∈ Finset.range (n + 2), C (chebyshevJacobiMatrix i n) * T ℝ i := by
  cases n with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [chebyshevJacobiMatrix_apply]
  | succ k =>
    have hzero : ∑ x ∈ Finset.range k, C (chebyshevJacobiMatrix x (k + 1)) * T ℝ x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_range] at hx
        simp only [chebyshevJacobiMatrix_apply, Nat.succ_ne_zero, ↓reduceIte]
        split_ifs with h1 <;> [rcases h1 with h1 | h1 <;> omega; simp]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hzero, zero_add]
    have hk1 : chebyshevJacobiMatrix (k + 1) (k + 1) = 0 := by
      simp only [chebyshevJacobiMatrix_apply, Nat.succ_ne_zero, ↓reduceIte]
      split_ifs with h1 <;> [rcases h1 with h1 | h1 <;> omega; rfl]
    simp only [hk1, show chebyshevJacobiMatrix k (k + 1) = 1 / 2 by
      simp [chebyshevJacobiMatrix_apply], show chebyshevJacobiMatrix (k + 2) (k + 1) = 1 / 2 by
      simp [chebyshevJacobiMatrix_apply], map_zero, zero_mul, add_zero]
    have hrec := congrArg (C (1 / 2 : ℝ) * ·) (T_add_two ℝ k)
    have hc2 : C (1 / 2 : ℝ) * (2 : ℝ[X]) = 1 := by rw [← C_ofNat, ← map_mul]; norm_num
    push_cast; linear_combination -hrec - hc2 * X * T ℝ ((k : ℤ) + 1)

/-- Pointwise evaluation form `x * T_n(x) = ∑_{i < n + 2} J_{i,n} T_i(x)`. -/
theorem mul_eval_chebyshev_T_eq_sum (n : ℕ) (x : ℝ) :
    x * (T ℝ n).eval x = ∑ i ∈ Finset.range (n + 2), chebyshevJacobiMatrix i n * (T ℝ i).eval x :=
  by simpa [map_sum] using congrArg (evalRingHom x) (X_mul_chebyshev_T_eq_sum n)

/-- Every `N × N` truncation of `chebyshevJacobiMatrix` is tridiagonal (`IsBanded 1 1`). -/
theorem isBanded_chebyshevJacobiMatrix (N : ℕ) :
    (of fun (i j : Fin N) ↦ chebyshevJacobiMatrix i.1 j.1).IsBanded 1 1 := by
  rw [isBanded_def]; intro i j hij; simp only [Nat.cast_one] at hij
  simp only [of_apply, chebyshevJacobiMatrix_apply]; split_ifs with hj0 hi1 hb
  · omega
  · rfl
  · rcases hb with h | h <;> omega
  · rfl

/-- Affine radial coordinate `r_ρ(r) = (2 / (1 - ρ)) * (r - (1 + ρ) / 2)` mapping `[ρ, 1]` onto
`[-1, 1]`. -/
def annularChebCoord (ρ r : ℝ) : ℝ := (2 / (1 - ρ)) * (r - (1 + ρ) / 2)
theorem annularChebCoord_def (ρ : ℝ) :
    annularChebCoord ρ = fun r ↦ (2 / (1 - ρ)) * (r - (1 + ρ) / 2) := by rfl
@[simp, grind =] theorem annularChebCoord_apply (ρ r : ℝ) :
    annularChebCoord ρ r = (2 / (1 - ρ)) * (r - (1 + ρ) / 2) := by rfl
theorem annularChebCoord_self {ρ : ℝ} (hρ : ρ ≠ 1) : annularChebCoord ρ ρ = -1 := by
  rw [annularChebCoord_apply]; field_simp [sub_ne_zero.mpr hρ.symm]; ring
theorem annularChebCoord_one {ρ : ℝ} (hρ : ρ ≠ 1) : annularChebCoord ρ 1 = 1 := by
  rw [annularChebCoord_apply]; field_simp [sub_ne_zero.mpr hρ.symm]; ring
theorem inv_annularChebCoord {ρ : ℝ} (hρ : ρ ≠ 1) (r : ℝ) :
    (1 - ρ) / 2 * annularChebCoord ρ r + (1 + ρ) / 2 = r := by
  rw [annularChebCoord_apply]; field_simp [sub_ne_zero.mpr hρ.symm]; ring
theorem annularChebCoord_inv {ρ : ℝ} (hρ : ρ ≠ 1) (x : ℝ) :
    annularChebCoord ρ ((1 - ρ) / 2 * x + (1 + ρ) / 2) = x := by
  rw [annularChebCoord_apply]; field_simp [sub_ne_zero.mpr hρ.symm]; ring

/-- For `ρ < 1`, `r ∈ [ρ, 1]` if and only if `annularChebCoord ρ r ∈ [-1, 1]`. -/
theorem mem_Icc_iff_annularChebCoord_mem_Icc {ρ r : ℝ} (hρ : ρ < 1) :
    r ∈ Set.Icc ρ 1 ↔ annularChebCoord ρ r ∈ Set.Icc (-1) 1 := by
  have hpos : 0 < 1 - ρ := sub_pos.mpr hρ
  simp only [Set.mem_Icc, annularChebCoord_apply]
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Derivative of `annularChebCoord ρ` with respect to `r` is `2 / (1 - ρ)`. -/
theorem hasDerivAt_annularChebCoord (ρ r : ℝ) :
    HasDerivAt (annularChebCoord ρ) (2 / (1 - ρ)) r := by
  simpa [annularChebCoord_def] using
    (((hasDerivAt_id r).sub_const ((1 + ρ) / 2)).const_mul (2 / (1 - ρ))).congr_deriv (by ring)
@[simp] theorem deriv_annularChebCoord (ρ r : ℝ) :
    deriv (annularChebCoord ρ) r = 2 / (1 - ρ) := (hasDerivAt_annularChebCoord ρ r).deriv

/-- Real angular Fourier basis function `F_{m,j}(θ)`: `sin(m θ)` (`j = 0`) and `cos(m θ)`
(`j = 1`). -/
def fourierMode (m : ℕ) (j : Fin 2) (θ : ℝ) : ℝ :=
  if j = 0 then Real.sin (m * θ) else Real.cos (m * θ)
theorem fourierMode_def (m : ℕ) (j : Fin 2) :
    fourierMode m j = fun θ ↦ if j = 0 then Real.sin (m * θ) else Real.cos (m * θ) := by rfl
@[grind =] theorem fourierMode_apply (m : ℕ) (j : Fin 2) (θ : ℝ) :
    fourierMode m j θ = if j = 0 then Real.sin (m * θ) else Real.cos (m * θ) := by rfl
theorem fourierMode_apply_zero (m : ℕ) (θ : ℝ) : fourierMode m 0 θ = Real.sin (m * θ) := by rfl
theorem fourierMode_apply_one (m : ℕ) (θ : ℝ) : fourierMode m 1 θ = Real.cos (m * θ) := by rfl
@[simp, grind =] theorem fourierMode_zero_zero (θ : ℝ) : fourierMode 0 0 θ = 0 := by
  simp [fourierMode_apply]
@[simp, grind =] theorem fourierMode_zero_one (θ : ℝ) : fourierMode 0 1 θ = 1 := by
  simp [fourierMode_apply]

/-- Polar bridge `r ^ m * F_{m,j}(θ) = Y_{m,j}(r cos θ, r sin θ)`. -/
theorem pow_mul_fourierMode_eq_planarHarmonicY (m : ℕ) (j : Fin 2) (r θ : ℝ) :
    r ^ m * fourierMode m j θ = planarHarmonicY m j !₂[r * Real.cos θ, r * Real.sin θ] := by
  fin_cases j
  · exact (planarHarmonicY_zero_polar m r θ).symm
  · exact (planarHarmonicY_one_polar m r θ).symm

private lemma hasDerivAt_fourierMode_zero (m : ℕ) (θ : ℝ) :
    HasDerivAt (fourierMode m 0) ((m : ℝ) * Real.cos (m * θ)) θ :=
  ((Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ
    (by simpa using (hasDerivAt_id θ).const_mul (m : ℝ))).congr_deriv (by ring)
private lemma hasDerivAt_fourierMode_one (m : ℕ) (θ : ℝ) :
    HasDerivAt (fourierMode m 1) (-(m : ℝ) * Real.sin (m * θ)) θ :=
  ((Real.hasDerivAt_cos ((m : ℝ) * θ)).comp θ
    (by simpa using (hasDerivAt_id θ).const_mul (m : ℝ))).congr_deriv (by ring)

/-- Angular eigenvalue identity `(∂_θ² F_{m,j})(θ) = -m² F_{m,j}(θ)`. -/
theorem deriv_deriv_fourierMode (m : ℕ) (j : Fin 2) (θ : ℝ) :
    deriv (deriv (fourierMode m j)) θ = -(m : ℝ) ^ 2 * fourierMode m j θ := by
  fin_cases j
  · rw [Fin.zero_eta, funext (fun φ ↦ (hasDerivAt_fourierMode_zero m φ).deriv),
      show (fun φ : ℝ ↦ (m : ℝ) * Real.cos (m * φ)) = fun φ ↦ (m : ℝ) * fourierMode m 1 φ from rfl,
      ((hasDerivAt_fourierMode_one m θ).const_mul (m : ℝ)).deriv, fourierMode_apply_zero]; ring
  · rw [Fin.mk_one, funext (fun φ ↦ (hasDerivAt_fourierMode_one m φ).deriv),
      show (fun φ : ℝ ↦ -(m : ℝ) * Real.sin (m * φ)) = fun φ ↦ -(m : ℝ) * fourierMode m 0 φ from
        rfl,
      ((hasDerivAt_fourierMode_zero m θ).const_mul (-(m : ℝ))).deriv, fourierMode_apply_one]; ring

/-- Active Fourier column-index bijection `k : Fin (2 * M + 1) ↦ (m, j) ≠ (0, 0)`. -/
def fourierColMode (M : ℕ) (k : Fin (2 * M + 1)) : ℕ × Fin 2 :=
  ((k.1 + 1) / 2, if k.1 % 2 = 1 then 0 else 1)
theorem fourierColMode_def (M : ℕ) :
    fourierColMode M = fun k ↦ ((k.1 + 1) / 2, if k.1 % 2 = 1 then 0 else 1) := by rfl
@[grind =] theorem fourierColMode_apply (M : ℕ) (k : Fin (2 * M + 1)) :
    fourierColMode M k = ((k.1 + 1) / 2, if k.1 % 2 = 1 then 0 else 1) := by rfl
@[simp] theorem fourierColMode_zero (M : ℕ) : fourierColMode M 0 = (0, 1) := by
  simp [fourierColMode_apply]
theorem fourierColMode_odd (M : ℕ) {m : ℕ} (hm₀ : 1 ≤ m) (hm : 2 * m - 1 < 2 * M + 1) :
    fourierColMode M ⟨2 * m - 1, hm⟩ = (m, 0) := by
  simp [fourierColMode_apply, show (2 * m - 1 + 1) / 2 = m by omega,
    show (2 * m - 1) % 2 = 1 by omega]
theorem fourierColMode_even (M : ℕ) {m : ℕ} (hm : 2 * m < 2 * M + 1) :
    fourierColMode M ⟨2 * m, hm⟩ = (m, 1) := by
  simp [fourierColMode_apply, show (2 * m + 1) / 2 = m by omega, show (2 * m) % 2 = 0 by omega]
theorem fourierColMode_ne_zero_zero (M : ℕ) (k : Fin (2 * M + 1)) :
    fourierColMode M k ≠ (0, 0) := by
  rw [fourierColMode_apply]; intro h
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  dsimp only at h1 h2; split_ifs at h2 with hk <;> [omega; exact absurd h2 (by decide)]
theorem fourierColMode_injective (M : ℕ) : Function.Injective (fourierColMode M) := by
  intro k₁ k₂ h; rw [fourierColMode_apply, fourierColMode_apply, Prod.mk.injEq] at h
  rcases h with ⟨hdiv, hmod⟩; ext
  by_cases hk₁ : k₁.1 % 2 = 1 <;> by_cases hk₂ : k₂.1 % 2 = 1 <;>
    first | omega | simp [hk₁, hk₂] at hmod

/-- Reshaped `(N + 1) × (2 * M + 1)` Chebyshev–Fourier coefficient matrix `U`. -/
def chebyshevFourierCoeffMatrix (N M : ℕ) (u : ℕ → ℕ → Fin 2 → ℝ) :
    Matrix (Fin (N + 1)) (Fin (2 * M + 1)) ℝ :=
  of fun i k ↦ let mj := fourierColMode M k; u i.1 mj.1 mj.2
theorem chebyshevFourierCoeffMatrix_def (N M : ℕ) (u : ℕ → ℕ → Fin 2 → ℝ) :
    chebyshevFourierCoeffMatrix N M u = of fun i k ↦
      let mj := fourierColMode M k; u i.1 mj.1 mj.2 := by rfl
@[simp, grind =] theorem chebyshevFourierCoeffMatrix_apply (N M : ℕ) (u : ℕ → ℕ → Fin 2 → ℝ)
    (i : Fin (N + 1)) (k : Fin (2 * M + 1)) :
    chebyshevFourierCoeffMatrix N M u i k = (let mj := fourierColMode M k; u i.1 mj.1 mj.2) := by
  rfl

private lemma angular_row_sum_eq (M : ℕ) (u : ℕ → ℕ → Fin 2 → ℝ) (n : ℕ) (t θ : ℝ) :
    u n 0 1 * t + ∑ m ∈ Finset.Icc 1 M,
        (u n m 0 * t * Real.sin (m * θ) + u n m 1 * t * Real.cos (m * θ)) =
      t * ∑ k : Fin (2 * M + 1),
        (let mj := fourierColMode M k; u n mj.1 mj.2 * fourierMode mj.1 mj.2 θ) := by
  have hrng : ∀ P : ℕ, ∑ k : Fin (2 * P + 1),
        (let mj := fourierColMode P k; u n mj.1 mj.2 * fourierMode mj.1 mj.2 θ) =
      ∑ k ∈ Finset.range (2 * P + 1), u n ((k + 1) / 2) (if k % 2 = 1 then 0 else 1) *
        fourierMode ((k + 1) / 2) (if k % 2 = 1 then 0 else 1) θ := fun P ↦ by
    simpa [fourierColMode_apply] using Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      u n ((k + 1) / 2) (if k % 2 = 1 then 0 else 1) *
        fourierMode ((k + 1) / 2) (if k % 2 = 1 then 0 else 1) θ) (2 * P + 1)
  rw [hrng M]; induction M with
  | zero => rw [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, add_zero]; simp [mul_comm]
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ← add_assoc, add_right_comm (u n 0 1 * t), ih,
      show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by omega,
      Finset.sum_range_succ (n := 2 * M + 1 + 1), Finset.sum_range_succ (n := 2 * M + 1)]
    simp only [show (2 * M + 1 + 1) / 2 = M + 1 by omega, show (2 * M + 1) % 2 = 1 by omega,
      ↓reduceIte, show (2 * M + 1 + 1 + 1) / 2 = M + 1 by omega,
      show (2 * M + 1 + 1) % 2 = 0 by omega, show ¬(0 = 1) by decide,
      fourierMode_apply_zero, fourierMode_apply_one]; ring

/-- Exact Chebyshev–Fourier tensor-product reshaping identity `∑ u T(r_ρ) F(θ) = T(r_ρ) U F(θ)ᵀ`. -/
theorem chebyshevFourier_tensorProduct_reshape (N M : ℕ) (u : ℕ → ℕ → Fin 2 → ℝ) (ρ r θ : ℝ) :
    ∑ n ∈ Finset.range (N + 1), (u n 0 1 * (T ℝ n).eval (annularChebCoord ρ r) +
        ∑ m ∈ Finset.Icc 1 M, (u n m 0 * (T ℝ n).eval (annularChebCoord ρ r) * Real.sin (m * θ) +
          u n m 1 * (T ℝ n).eval (annularChebCoord ρ r) * Real.cos (m * θ))) =
      dotProduct (fun i : Fin (N + 1) ↦ (T ℝ i.1).eval (annularChebCoord ρ r))
        (chebyshevFourierCoeffMatrix N M u *ᵥ fun k : Fin (2 * M + 1) ↦
          let mj := fourierColMode M k; fourierMode mj.1 mj.2 θ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [dotProduct, mulVec, chebyshevFourierCoeffMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    angular_row_sum_eq M u i.1 ((T ℝ i.1).eval (annularChebCoord ρ r)) θ

/-- Diagonal truncation specialization (`M = N`) of `chebyshevFourier_tensorProduct_reshape`. -/
theorem chebyshevFourier_tensorProduct_reshape_diag (N : ℕ) (u : ℕ → ℕ → Fin 2 → ℝ) (ρ r θ : ℝ) :
    ∑ n ∈ Finset.range (N + 1), (u n 0 1 * (T ℝ n).eval (annularChebCoord ρ r) +
        ∑ m ∈ Finset.Icc 1 N, (u n m 0 * (T ℝ n).eval (annularChebCoord ρ r) * Real.sin (m * θ) +
          u n m 1 * (T ℝ n).eval (annularChebCoord ρ r) * Real.cos (m * θ))) =
      dotProduct (fun i : Fin (N + 1) ↦ (T ℝ i.1).eval (annularChebCoord ρ r))
        (chebyshevFourierCoeffMatrix N N u *ᵥ fun k : Fin (2 * N + 1) ↦
          let mj := fourierColMode N k; fourierMode mj.1 mj.2 θ) :=
  chebyshevFourier_tensorProduct_reshape N N u ρ r θ

/-! ### Section 5A: Ultraspherical `C^{(2)}` operators `R`, `X`, `D` and basis-placement note -/

/-- The ultraspherical polynomials `gegenbauerPoly ℝ 2 k` (`0 ≤ k < M`) are linearly independent. -/
theorem linearIndependent_gegenbauerPoly_two (M : ℕ) :
    LinearIndependent ℝ (fun k : Fin M ↦ gegenbauerPoly ℝ 2 k.1) := by
  induction M with
  | zero => exact linearIndependent_empty_type
  | succ M ih =>
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hcoeff := congrArg (lcoeff ℝ M) hc
    rw [Fin.sum_univ_castSucc, map_add, map_sum] at hcoeff
    simp only [map_smul, lcoeff_apply, smul_eq_mul, map_zero, Fin.val_castSucc, Fin.val_last]
      at hcoeff
    have hlow : ∑ i : Fin M, c i.castSucc * (gegenbauerPoly ℝ 2 i.1).coeff M = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [coeff_eq_zero_of_natDegree_lt
          ((natDegree_gegenbauerPoly (by norm_num : (0 : ℝ) < 2) i.1).trans_lt i.2), mul_zero]
    have hlead : (gegenbauerPoly ℝ 2 M).coeff M ≠ 0 := by
      have hne : gegenbauerPoly ℝ 2 M ≠ 0 := fun h0 ↦ by
        have hpos := eval_one_gegenbauerPoly_pos (by norm_num : (0 : ℝ) < 2) M
        rw [h0, eval_zero] at hpos; exact lt_irrefl 0 hpos
      have hlc := leadingCoeff_ne_zero.mpr hne
      rwa [leadingCoeff, natDegree_gegenbauerPoly (by norm_num : (0 : ℝ) < 2) M] at hlc
    rw [hlow, zero_add, mul_eq_zero] at hcoeff
    have hclast : c (Fin.last M) = 0 := hcoeff.resolve_right hlead
    rw [Fin.sum_univ_castSucc, hclast, zero_smul, add_zero] at hc
    exact Fin.lastCases hclast (Fintype.linearIndependent_iff.mp ih (fun i ↦ c i.castSucc) hc)

private lemma poly_eq_zero_of_eval_zero_on_Icc {P : ℝ[X]}
    (hP : ∀ x ∈ Set.Icc (-1 : ℝ) 1, P.eval x = 0) : P = 0 := by
  by_contra hne; let f : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hfinj : Function.Injective f := fun a b hab ↦ by
    dsimp only [f] at hab
    field_simp [show (a : ℝ) + 1 ≠ 0 by positivity, show (b : ℝ) + 1 ≠ 0 by positivity] at hab
    exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
  have hsub : Finset.image f (Finset.range (P.natDegree + 1)) ⊆ P.roots.toFinset := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨n, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    exact hP (f n) ⟨le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by dsimp [f]; positivity),
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  have hc1 : (Finset.image f (Finset.range (P.natDegree + 1))).card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_range]
  have hc2 := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le P.roots).trans (card_roots' P))
  omega

private lemma derivative_chebyshev_T_succ (m : ℕ) :
    (T ℝ (m + 1 : ℕ)).derivative = C ((m : ℝ) + 1) * U ℝ (m : ℕ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    refine Polynomial.funext fun x ↦ ?_; push_cast
    rw [T_two, U_one]; simp [derivative_sub, derivative_mul]; ring
  | more m ih1 ih2 =>
    refine Polynomial.funext fun x ↦ ?_
    have hT := congrArg (fun p ↦ p.derivative.eval x) (T_add_two ℝ (m + 1))
    have h2T := congrArg (eval x) (two_mul_T_eq_U_sub_U ℝ m)
    have hU := congrArg (eval x) (U_add_two ℝ m)
    have hih1 := congrArg (eval x) ih1; have hih2 := congrArg (eval x) ih2
    push_cast at hT h2T hU hih1 hih2 ⊢
    simp only [map_sub, derivative_mul, derivative_ofNat, derivative_X, zero_mul, zero_add, mul_one,
      eval_sub, eval_add, eval_mul, eval_ofNat, eval_X, eval_C] at hT h2T hU hih1 hih2 ⊢
    rw [show (m : ℤ) + 1 + 2 = (m : ℤ) + 2 + 1 by ring] at hT
    rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring] at hT hih2
    linear_combination hT + 2 * x * hih2 - hih1 + h2T - ((m : ℝ) + 2) * hU

private lemma derivative_chebyshev_U_succ (m : ℕ) :
    (U ℝ (m + 1 : ℕ)).derivative = C 2 * gegenbauerPoly ℝ 2 m := by
  have h := derivative_gegenbauerPoly (K := ℝ) 1 m
  rw [gegenbauerPoly_one_eq_chebyshevU] at h; norm_num at h; exact h

private lemma derivative_two_chebyshev_T_add_two (m : ℕ) :
    (T ℝ (m + 2 : ℕ)).derivative.derivative = C (2 * ((m : ℝ) + 2)) * gegenbauerPoly ℝ 2 m := by
  have h1 := congrArg derivative (derivative_chebyshev_T_succ (m + 1))
  rw [derivative_C_mul, derivative_chebyshev_U_succ] at h1
  exact h1.trans (Polynomial.funext fun x ↦ by simp; ring)

private lemma derivative_chebyshev_T_add_three (k : ℕ) :
    (T ℝ (k + 3 : ℕ)).derivative = gegenbauerPoly ℝ 2 (k + 2) - gegenbauerPoly ℝ 2 k := by
  refine Polynomial.funext fun x ↦ ?_
  have h := congrArg (fun p ↦ p.derivative.eval x) (two_mul_T_eq_U_sub_U ℝ (k + 1))
  have h1 := congrArg (eval x) (derivative_chebyshev_U_succ (k + 2))
  have h2 := congrArg (eval x) (derivative_chebyshev_U_succ k)
  simp only [derivative_mul, derivative_ofNat, zero_mul, zero_add, map_sub, eval_sub, eval_mul,
    eval_ofNat, eval_C] at h h1 h2 ⊢; push_cast at h h1 h2 ⊢
  rw [show (k : ℤ) + 1 + 2 = (k : ℤ) + 3 by ring] at h
  rw [show (k : ℤ) + 2 + 1 = (k : ℤ) + 3 by ring] at h1; linarith

private lemma eval_chebyshev_U_add_two_eq_gegenbauerPoly_two (k : ℕ) (x : ℝ) :
    (U ℝ (k + 2 : ℕ)).eval x =
      (1 / ((k : ℝ) + 3)) * ((gegenbauerPoly ℝ 2 (k + 2)).eval x - (gegenbauerPoly ℝ 2 k).eval x) :=
  by
  have h1 := congrArg (eval x) (derivative_chebyshev_T_succ (k + 2))
  rw [show (k + 2 + 1 : ℕ) = k + 3 from rfl, derivative_chebyshev_T_add_three] at h1
  simp only [eval_sub, eval_mul, eval_C] at h1
  push_cast at h1 ⊢; field_simp [show ((k : ℝ) + 3) ≠ 0 by positivity]; linarith

/-- Basis-conversion matrix entries `R_{i,j}` (`C^{(2)} R = T`). -/
def chebyshevToUltrasphericalR (i j : ℕ) : ℝ :=
  if j = 0 then (if i = 0 then 1 else 0) else if j = 1 then (if i = 1 then 1 / 4 else 0)
  else if i = j then 1 / (2 * ((j : ℝ) + 1)) else if i + 2 = j then -(j : ℝ) / ((j : ℝ) ^ 2 - 1)
  else if i + 4 = j then 1 / (2 * ((j : ℝ) - 1)) else 0
theorem chebyshevToUltrasphericalR_def : chebyshevToUltrasphericalR = fun (i j : ℕ) ↦
    if j = 0 then (if i = 0 then 1 else 0) else if j = 1 then (if i = 1 then 1 / 4 else 0)
    else if i = j then 1 / (2 * ((j : ℝ) + 1)) else if i + 2 = j then -(j : ℝ) / ((j : ℝ) ^ 2 - 1)
    else if i + 4 = j then 1 / (2 * ((j : ℝ) - 1)) else 0 := by rfl
@[grind =] theorem chebyshevToUltrasphericalR_apply (i j : ℕ) : chebyshevToUltrasphericalR i j =
    if j = 0 then (if i = 0 then 1 else 0) else if j = 1 then (if i = 1 then 1 / 4 else 0)
    else if i = j then 1 / (2 * ((j : ℝ) + 1)) else if i + 2 = j then -(j : ℝ) / ((j : ℝ) ^ 2 - 1)
    else if i + 4 = j then 1 / (2 * ((j : ℝ) - 1)) else 0 := by rfl
@[simp] theorem chebyshevToUltrasphericalR_zero_zero : chebyshevToUltrasphericalR 0 0 = 1 := by
  simp [chebyshevToUltrasphericalR_apply]
@[simp] theorem chebyshevToUltrasphericalR_one_one : chebyshevToUltrasphericalR 1 1 = 1 / 4 := by
  simp [chebyshevToUltrasphericalR_apply]
theorem chebyshevToUltrasphericalR_eq_zero_of_outside {i j : ℕ} (h : j < i ∨ i + 4 < j) :
    chebyshevToUltrasphericalR i j = 0 := by
  rw [chebyshevToUltrasphericalR_apply]; split_ifs <;> first | rfl | omega

/-- Every `M × M` truncation of `chebyshevToUltrasphericalR` has bandwidth 5 (`IsBanded 0 4`). -/
theorem isBanded_chebyshevToUltrasphericalR (M : ℕ) :
    (of fun (i j : Fin M) ↦ chebyshevToUltrasphericalR i.1 j.1).IsBanded 0 4 := by
  rw [isBanded_def]; exact fun _ _ _ ↦ chebyshevToUltrasphericalR_eq_zero_of_outside (by omega)

/-- Pointwise evaluation conversion `T_j(x) = ∑_{i ≤ j} R_{i,j} C_i^{(2)}(x)`. -/
theorem eval_chebyshev_T_eq_sum_gegenbauerPoly_two (j : ℕ) (x : ℝ) :
    (T ℝ j).eval x =
      ∑ i ∈ Finset.range (j + 1), chebyshevToUltrasphericalR i j * (gegenbauerPoly ℝ 2 i).eval x :=
  by
  match j with
  | 0 => simp [chebyshevToUltrasphericalR_apply]
  | 1 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [chebyshevToUltrasphericalR_apply]; ring
  | 2 =>
    have h2 := congrArg (eval x) (gegenbauerPoly_add_two ℝ 2 0)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; push_cast; rw [T_two]
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat,
      gegenbauerPoly_one, gegenbauerPoly_zero, Nat.cast_zero, zero_add] at h2 ⊢
    norm_num [chebyshevToUltrasphericalR_apply] at h2 ⊢; linarith
  | 3 =>
    have h := congrArg (eval x) (two_mul_T_eq_U_sub_U ℝ 1)
    have hU3 := eval_chebyshev_U_add_two_eq_gegenbauerPoly_two 1 x
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [eval_sub, eval_mul, eval_ofNat, U_one, eval_X] at h
    norm_num [chebyshevToUltrasphericalR_apply, gegenbauerPoly_one] at h hU3 ⊢; linarith
  | k + 4 =>
    have hzero : ∑ i ∈ Finset.range k,
        chebyshevToUltrasphericalR i (k + 4) * (gegenbauerPoly ℝ 2 i).eval x = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [chebyshevToUltrasphericalR_eq_zero_of_outside (Or.inr (by omega)), zero_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, hzero, zero_add]
    have h2T := congrArg (eval x) (two_mul_T_eq_U_sub_U ℝ (k + 2))
    have hU4 := eval_chebyshev_U_add_two_eq_gegenbauerPoly_two (k + 2) x
    have hU2 := eval_chebyshev_U_add_two_eq_gegenbauerPoly_two k x
    simp only [eval_sub, eval_mul, eval_ofNat] at h2T
    rw [show ((k + 2 + 2 : ℕ) : ℤ) = (k : ℤ) + 2 + 2 by push_cast; ring] at hU4
    rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring] at hU2
    have hT4 : (T ℝ ((k + 4 : ℕ) : ℤ)).eval x =
        ((U ℝ ((k : ℤ) + 2 + 2)).eval x - (U ℝ ((k : ℤ) + 2)).eval x) / 2 := by
      rw [show ((k + 4 : ℕ) : ℤ) = (k : ℤ) + 2 + 2 by push_cast; ring]; linarith
    rw [hT4, hU4, hU2]
    simp only [chebyshevToUltrasphericalR_apply, show ¬(k + 4 = 0) by omega,
      show ¬(k + 4 = 1) by omega, show ¬(k = k + 4) by omega, show ¬(k + 2 = k + 4) by omega,
      show ¬(k + 1 = k + 4) by omega, show ¬(k + 1 + 2 = k + 4) by omega,
      show ¬(k + 1 + 4 = k + 4) by omega, show ¬(k + 3 + 4 = k + 4) by omega, ↓reduceIte]
    push_cast
    field_simp [show (k : ℝ) + 2 + 3 ≠ 0 by positivity, show (k : ℝ) + 3 ≠ 0 by positivity,
      show ((k : ℝ) + 4) ^ 2 - 1 ≠ 0 by nlinarith [Nat.cast_nonneg (α := ℝ) k],
      show (k : ℝ) + 4 - 1 ≠ 0 by linarith [Nat.cast_nonneg (α := ℝ) k],
      show (k : ℝ) + 4 + 1 ≠ 0 by positivity]; ring

/-- Exact polynomial conversion identity `T_j = ∑_{i ≤ j} R_{i,j} C_i^{(2)}` in `ℝ[X]`. -/
theorem chebyshev_T_eq_sum_gegenbauerPoly_two (j : ℕ) :
    T ℝ j = ∑ i ∈ Finset.range (j + 1), C (chebyshevToUltrasphericalR i j) * gegenbauerPoly ℝ 2 i :=
  Polynomial.funext fun x ↦ by
    have hsum := map_sum (evalRingHom x)
      (fun i ↦ C (chebyshevToUltrasphericalR i j) * gegenbauerPoly ℝ 2 i) (Finset.range (j + 1))
    simp only [coe_evalRingHom, eval_mul, eval_C] at hsum
    rw [hsum, eval_chebyshev_T_eq_sum_gegenbauerPoly_two]

/-- Tridiagonal radial multiplication matrix `X_{i,j}` (`r C^{(2)}(r_ρ) = C^{(2)}(r_ρ) X`). -/
def ultrasphericalRadialMulX (ρ : ℝ) (i j : ℕ) : ℝ :=
  if i = j then (1 + ρ) / 2
  else if i = j + 1 then (1 - ρ) * ((j : ℝ) + 1) / (4 * ((j : ℝ) + 2))
  else if i + 1 = j then (1 - ρ) * ((j : ℝ) + 3) / (4 * ((j : ℝ) + 2)) else 0
theorem ultrasphericalRadialMulX_def (ρ : ℝ) : ultrasphericalRadialMulX ρ = fun (i j : ℕ) ↦
    if i = j then (1 + ρ) / 2
    else if i = j + 1 then (1 - ρ) * ((j : ℝ) + 1) / (4 * ((j : ℝ) + 2))
    else if i + 1 = j then (1 - ρ) * ((j : ℝ) + 3) / (4 * ((j : ℝ) + 2)) else 0 := by rfl
@[grind =] theorem ultrasphericalRadialMulX_apply (ρ : ℝ) (i j : ℕ) :
    ultrasphericalRadialMulX ρ i j =
      if i = j then (1 + ρ) / 2
      else if i = j + 1 then (1 - ρ) * ((j : ℝ) + 1) / (4 * ((j : ℝ) + 2))
      else if i + 1 = j then (1 - ρ) * ((j : ℝ) + 3) / (4 * ((j : ℝ) + 2)) else 0 := by rfl
theorem ultrasphericalRadialMulX_eq_zero_of_outside (ρ : ℝ) {i j : ℕ}
    (h : j + 1 < i ∨ i + 1 < j) : ultrasphericalRadialMulX ρ i j = 0 := by
  rw [ultrasphericalRadialMulX_apply]; split_ifs <;> first | rfl | omega

/-- Every `M × M` truncation of `ultrasphericalRadialMulX ρ` is tridiagonal (`IsBanded 1 1`). -/
theorem isBanded_ultrasphericalRadialMulX (ρ : ℝ) (M : ℕ) :
    (of fun (i j : Fin M) ↦ ultrasphericalRadialMulX ρ i.1 j.1).IsBanded 1 1 := by
  rw [isBanded_def]; exact fun _ _ _ ↦ ultrasphericalRadialMulX_eq_zero_of_outside ρ (by omega)

/-- Radial multiplication identity `r * C_j^{(2)}(r_ρ) = ∑_{i < j + 2} X_{i,j} C_i^{(2)}(r_ρ)`
(`ρ ≠ 1`). -/
theorem mul_eval_gegenbauerPoly_two_annularChebCoord {ρ : ℝ} (hρ : ρ ≠ 1) (j : ℕ) (r : ℝ) :
    r * (gegenbauerPoly ℝ 2 j).eval (annularChebCoord ρ r) =
      ∑ i ∈ Finset.range (j + 2),
        ultrasphericalRadialMulX ρ i j * (gegenbauerPoly ℝ 2 i).eval (annularChebCoord ρ r) := by
  set x := annularChebCoord ρ r
  have hr : r = (1 - ρ) / 2 * x + (1 + ρ) / 2 := (inv_annularChebCoord hρ r).symm
  cases j with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, hr]
    simp [ultrasphericalRadialMulX_apply]; ring
  | succ k =>
    have hzero : ∑ i ∈ Finset.range k,
        ultrasphericalRadialMulX ρ i (k + 1) * (gegenbauerPoly ℝ 2 i).eval x = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [ultrasphericalRadialMulX_eq_zero_of_outside ρ (Or.inr (by omega)), zero_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hzero, zero_add]
    have hx0 : ultrasphericalRadialMulX ρ k (k + 1) =
        (1 - ρ) * (((k + 1 : ℕ) : ℝ) + 3) / (4 * (((k + 1 : ℕ) : ℝ) + 2)) := by
      rw [ultrasphericalRadialMulX_apply]; split_ifs <;> first | rfl | omega
    have hrec := eval_gegenbauerPoly_recurrence (K := ℝ) 2 k x
    have hxC : x * (gegenbauerPoly ℝ 2 (k + 1)).eval x =
        (((k : ℝ) + 2) * (gegenbauerPoly ℝ 2 (k + 2)).eval x +
          ((k : ℝ) + 4) * (gegenbauerPoly ℝ 2 k).eval x) / (2 * ((k : ℝ) + 1 + 2)) := by
      rw [eq_div_iff (show (2 : ℝ) * ((k : ℝ) + 1 + 2) ≠ 0 by positivity)]; linarith
    rw [hx0, show ultrasphericalRadialMulX ρ (k + 1) (k + 1) = (1 + ρ) / 2 by
      simp [ultrasphericalRadialMulX_apply], show ultrasphericalRadialMulX ρ (k + 2) (k + 1) =
      (1 - ρ) * (((k + 1 : ℕ) : ℝ) + 1) / (4 * (((k + 1 : ℕ) : ℝ) + 2)) by
      simp [ultrasphericalRadialMulX_apply], hr, add_mul, mul_assoc ((1 - ρ) / 2), hxC]; push_cast
    field_simp [show (k : ℝ) + 1 + 2 ≠ 0 by positivity,
      show (4 : ℝ) * ((k : ℝ) + 1 + 2) ≠ 0 by positivity]; ring

private lemma sum_mul_basis_comp {B : ℕ → ℝ} {K M : ℕ} (a : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (s : ℝ)
    (hstep : ∀ k < K, a k ≠ 0 → s * B k = ∑ i ∈ Finset.range M, A i k * B i) :
    s * (∑ k ∈ Finset.range K, a k * B k) =
      ∑ i ∈ Finset.range M, (∑ k ∈ Finset.range K, A i k * a k) * B i := by
  rw [Finset.mul_sum]
  have hexp : ∀ k ∈ Finset.range K, s * (a k * B k) =
      ∑ i ∈ Finset.range M, (A i k * a k) * B i := fun k hk ↦ by
    by_cases hak : a k = 0
    · simp [hak]
    · rw [mul_left_comm s, hstep k (Finset.mem_range.mp hk) hak, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_mul]

/-- Iterated radial multiplication matrix entries `(X²)_{i,j}` for multiplication by `r²`. -/
def ultrasphericalRadialMulXSq (ρ : ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j + 2), ultrasphericalRadialMulX ρ i k * ultrasphericalRadialMulX ρ k j
theorem ultrasphericalRadialMulXSq_def (ρ : ℝ) : ultrasphericalRadialMulXSq ρ = fun i j ↦
    ∑ k ∈ Finset.range (j + 2), ultrasphericalRadialMulX ρ i k *
      ultrasphericalRadialMulX ρ k j := by rfl
@[simp, grind =] theorem ultrasphericalRadialMulXSq_apply (ρ : ℝ) (i j : ℕ) :
    ultrasphericalRadialMulXSq ρ i j = ∑ k ∈ Finset.range (j + 2),
      ultrasphericalRadialMulX ρ i k * ultrasphericalRadialMulX ρ k j := by rfl
theorem ultrasphericalRadialMulXSq_eq_zero_of_outside (ρ : ℝ) {i j : ℕ}
    (h : j + 2 < i ∨ i + 2 < j) : ultrasphericalRadialMulXSq ρ i j = 0 := by
  rw [ultrasphericalRadialMulXSq_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h1 : k + 1 < i ∨ i + 1 < k
  · rw [ultrasphericalRadialMulX_eq_zero_of_outside ρ h1, zero_mul]
  · rw [ultrasphericalRadialMulX_eq_zero_of_outside ρ (i := k) (j := j) (by omega), mul_zero]

/-- Both `(X_M)²` and the `M × M` truncation of `ultrasphericalRadialMulXSq ρ` are pentadiagonal
(`IsBanded 2 2`). -/
theorem isBanded_ultrasphericalRadialMulXSq (ρ : ℝ) (M : ℕ) :
    ((of fun (i j : Fin M) ↦ ultrasphericalRadialMulX ρ i.1 j.1) ^ 2).IsBanded 2 2 ∧
      (of fun (i j : Fin M) ↦ ultrasphericalRadialMulXSq ρ i.1 j.1).IsBanded 2 2 := by
  refine ⟨by simpa using (isBanded_ultrasphericalRadialMulX ρ M).pow 2, ?_⟩
  rw [isBanded_def]; exact fun _ _ _ ↦ ultrasphericalRadialMulXSq_eq_zero_of_outside ρ (by omega)

/-- Iterated `r²` multiplication identity `r² * C_j^{(2)}(r_ρ) = ∑_{i < j + 3} (X²)_{i,j} C_i^{(2)}`
(`ρ ≠ 1`). -/
theorem sq_mul_eval_gegenbauerPoly_two_annularChebCoord {ρ : ℝ} (hρ : ρ ≠ 1) (j : ℕ) (r : ℝ) :
    r ^ 2 * (gegenbauerPoly ℝ 2 j).eval (annularChebCoord ρ r) =
      ∑ i ∈ Finset.range (j + 3),
        ultrasphericalRadialMulXSq ρ i j * (gegenbauerPoly ℝ 2 i).eval (annularChebCoord ρ r) := by
  rw [sq, mul_assoc, mul_eval_gegenbauerPoly_two_annularChebCoord hρ j r]
  exact sum_mul_basis_comp _ (ultrasphericalRadialMulX ρ) r fun k hk _ ↦
    (mul_eval_gegenbauerPoly_two_annularChebCoord hρ k r).trans
      (Finset.sum_subset (Finset.range_mono (by omega : k + 2 ≤ j + 3)) fun i _ hi ↦ by
        rw [ultrasphericalRadialMulX_eq_zero_of_outside ρ (Or.inl (by simp at hi; omega)),
          zero_mul])

private lemma eval_derivative_chebyshev_T_eq_sum (j : ℕ) (x : ℝ) :
    (T ℝ j).derivative.eval x = ∑ k ∈ Finset.range j,
      (if k + 1 = j then (1 : ℝ) else if k + 3 = j then -1 else 0) *
        (gegenbauerPoly ℝ 2 k).eval x := by
  match j with
  | 0 | 1 => simp
  | 2 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    have h := congrArg (eval x) (derivative_chebyshev_T_succ 1); push_cast at h
    simp only [eval_mul, eval_C, U_one, eval_ofNat, eval_X, gegenbauerPoly_one] at h ⊢
    norm_num at h ⊢; linarith
  | m + 3 =>
    have hzero : ∑ k ∈ Finset.range m,
        (if k + 1 = m + 3 then (1 : ℝ) else if k + 3 = m + 3 then -1 else 0) *
          (gegenbauerPoly ℝ 2 k).eval x = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk; simp [show k ≠ m + 2 by omega, show k ≠ m by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hzero, zero_add,
      derivative_chebyshev_T_add_three]; simp; ring

private lemma eval_derivative_two_chebyshev_T_eq_sum (j : ℕ) (x : ℝ) :
    (T ℝ j).derivative.derivative.eval x = ∑ k ∈ Finset.range j,
      (if k + 2 = j then 2 * (j : ℝ) else 0) * (gegenbauerPoly ℝ 2 k).eval x := by
  match j with
  | 0 | 1 => simp
  | m + 2 =>
    have hzero : ∑ k ∈ Finset.range m, (if k + 2 = m + 2 then 2 * ((m + 2 : ℕ) : ℝ) else 0) *
        (gegenbauerPoly ℝ 2 k).eval x = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [Finset.mem_range] at hk; simp [show k ≠ m by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hzero, zero_add,
      derivative_two_chebyshev_T_add_two]; simp

/-- Repaired Euler radial differential operator entries `D_{i,j}` satisfying
`[r² ∂_r² + r ∂_r] T(r_ρ) = C^{(2)}(r_ρ) D`. -/
def chebyshevEulerDiffD (ρ : ℝ) (i j : ℕ) : ℝ :=
  (2 / (1 - ρ)) ^ 2 * (∑ k ∈ Finset.range j,
      ultrasphericalRadialMulXSq ρ i k * if k + 2 = j then 2 * (j : ℝ) else 0) +
    (2 / (1 - ρ)) * ∑ k ∈ Finset.range j,
      ultrasphericalRadialMulX ρ i k * if k + 1 = j then 1 else if k + 3 = j then -1 else 0
theorem chebyshevEulerDiffD_def (ρ : ℝ) : chebyshevEulerDiffD ρ = fun i j ↦
    (2 / (1 - ρ)) ^ 2 * (∑ k ∈ Finset.range j,
        ultrasphericalRadialMulXSq ρ i k * if k + 2 = j then 2 * (j : ℝ) else 0) +
      (2 / (1 - ρ)) * ∑ k ∈ Finset.range j, ultrasphericalRadialMulX ρ i k *
        if k + 1 = j then 1 else if k + 3 = j then -1 else 0 := by rfl
@[simp, grind =] theorem chebyshevEulerDiffD_apply (ρ : ℝ) (i j : ℕ) :
    chebyshevEulerDiffD ρ i j = (2 / (1 - ρ)) ^ 2 * (∑ k ∈ Finset.range j,
        ultrasphericalRadialMulXSq ρ i k * if k + 2 = j then 2 * (j : ℝ) else 0) +
      (2 / (1 - ρ)) * ∑ k ∈ Finset.range j, ultrasphericalRadialMulX ρ i k *
        if k + 1 = j then 1 else if k + 3 = j then -1 else 0 := by rfl

theorem chebyshevEulerDiffD_eq_zero_of_outside (ρ : ℝ) {i j : ℕ} (h : j < i ∨ i + 4 < j) :
    chebyshevEulerDiffD ρ i j = 0 := by
  rw [chebyshevEulerDiffD_apply]
  have hs2 : ∑ k ∈ Finset.range j,
      ultrasphericalRadialMulXSq ρ i k * (if k + 2 = j then 2 * (j : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : k + 2 = j
      · rw [ultrasphericalRadialMulXSq_eq_zero_of_outside ρ (by omega), zero_mul]
      · simp [hk]
  have hs1 : ∑ k ∈ Finset.range j, ultrasphericalRadialMulX ρ i k *
      (if k + 1 = j then 1 else if k + 3 = j then -1 else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk1 : k + 1 = j
      · rw [ultrasphericalRadialMulX_eq_zero_of_outside ρ (by omega), zero_mul]
      · by_cases hk3 : k + 3 = j
        · rw [ultrasphericalRadialMulX_eq_zero_of_outside ρ (by omega), zero_mul]
        · simp [hk1, hk3]
  rw [hs2, hs1]; ring

/-- Every `M × M` truncation of `chebyshevEulerDiffD ρ` has bandwidth 5 (`IsBanded 0 4`). -/
theorem isBanded_chebyshevEulerDiffD (ρ : ℝ) (M : ℕ) :
    (of fun (i j : Fin M) ↦ chebyshevEulerDiffD ρ i.1 j.1).IsBanded 0 4 := by
  rw [isBanded_def]; exact fun _ _ _ ↦ chebyshevEulerDiffD_eq_zero_of_outside ρ (by omega)

private lemma hasDerivAt_eval_poly_annularChebCoord (P : ℝ[X]) (ρ r : ℝ) :
    HasDerivAt (fun s ↦ P.eval (annularChebCoord ρ s))
      ((2 / (1 - ρ)) * P.derivative.eval (annularChebCoord ρ r)) r :=
  ((P.hasDerivAt (annularChebCoord ρ r)).comp r
    (hasDerivAt_annularChebCoord ρ r)).congr_deriv (by ring)
private lemma deriv_eval_poly_annularChebCoord (P : ℝ[X]) (ρ r : ℝ) :
    deriv (fun s ↦ P.eval (annularChebCoord ρ s)) r =
      (2 / (1 - ρ)) * P.derivative.eval (annularChebCoord ρ r) :=
  (hasDerivAt_eval_poly_annularChebCoord P ρ r).deriv
private lemma deriv_deriv_eval_poly_annularChebCoord (P : ℝ[X]) (ρ r : ℝ) :
    deriv (deriv (fun s ↦ P.eval (annularChebCoord ρ s))) r =
      (2 / (1 - ρ)) ^ 2 * P.derivative.derivative.eval (annularChebCoord ρ r) := by
  rw [funext (deriv_eval_poly_annularChebCoord P ρ),
    ((hasDerivAt_eval_poly_annularChebCoord P.derivative ρ r).const_mul (2 / (1 - ρ))).deriv]; ring

/-- Exact Euler radial differential operator identity (`ρ ≠ 1`):
`r² ∂_r² (T_j(r_ρ)) + r ∂_r (T_j(r_ρ)) = ∑_{i ≤ j} D_{i,j} C_i^{(2)}(r_ρ)`. -/
theorem eulerRadialDiff_eval_chebyshev_T_annularChebCoord {ρ : ℝ} (hρ : ρ ≠ 1) (j : ℕ) (r : ℝ) :
    r ^ 2 * deriv (deriv (fun s ↦ (T ℝ j).eval (annularChebCoord ρ s))) r +
        r * deriv (fun s ↦ (T ℝ j).eval (annularChebCoord ρ s)) r =
      ∑ i ∈ Finset.range (j + 1),
        chebyshevEulerDiffD ρ i j * (gegenbauerPoly ℝ 2 i).eval (annularChebCoord ρ r) := by
  rw [deriv_deriv_eval_poly_annularChebCoord, deriv_eval_poly_annularChebCoord,
    eval_derivative_two_chebyshev_T_eq_sum, eval_derivative_chebyshev_T_eq_sum,
    mul_left_comm (r ^ 2), mul_left_comm r,
    sum_mul_basis_comp (M := j + 1) _ (ultrasphericalRadialMulXSq ρ) (r ^ 2) (fun k _ hk ↦ by
      have hkj : k + 2 = j := by by_contra h; exact hk (by simp [h])
      simpa [show k + 3 = j + 1 by omega] using
        sq_mul_eval_gegenbauerPoly_two_annularChebCoord hρ k r),
    sum_mul_basis_comp (M := j + 1) _ (ultrasphericalRadialMulX ρ) r (fun k hk _ ↦
      (mul_eval_gegenbauerPoly_two_annularChebCoord hρ k r).trans
        (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ by
          rw [ultrasphericalRadialMulX_eq_zero_of_outside ρ (Or.inl (by simp at hi; omega)),
            zero_mul])),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [chebyshevEulerDiffD_apply]; ring

private lemma chebyshev_coeffs_unique_on_annulus {ρ : ℝ} (hρ : ρ < 1) {M : ℕ} {a b : ℕ → ℝ}
    (hab : ∀ r ∈ Set.Icc ρ 1, ∑ i ∈ Finset.range M, a i * (T ℝ i).eval (annularChebCoord ρ r) =
      ∑ i ∈ Finset.range M, b i * (T ℝ i).eval (annularChebCoord ρ r)) :
    ∀ i ∈ Finset.range M, a i = b i := by
  let P : ℝ[X] := ∑ i ∈ Finset.range M, C (a i - b i) * T ℝ (i : ℤ)
  have hP0 : P = 0 := poly_eq_zero_of_eval_zero_on_Icc fun x hx ↦ by
    let r := (1 - ρ) / 2 * x + (1 + ρ) / 2
    have hrc : annularChebCoord ρ r = x := annularChebCoord_inv hρ.ne x
    have heq := hab r ((mem_Icc_iff_annularChebCoord_mem_Icc hρ).mpr (hrc.symm ▸ hx))
    rw [hrc] at heq
    have hev : P.eval x = (∑ i ∈ Finset.range M, a i * (T ℝ i).eval x) -
        ∑ i ∈ Finset.range M, b i * (T ℝ i).eval x := by
      simpa [P, map_sum, Finset.sum_sub_distrib, sub_mul] using
        map_sum (evalRingHom x) (fun i ↦ C (a i - b i) * T ℝ (i : ℤ)) (Finset.range M)
    rw [hev, heq, sub_self]
  intro i hi; exact sub_eq_zero.mp ((chebyshevSeries_eq_zero_iff (Finset.range M) _).mp
    (fun x ↦ by dsimp only [P] at hP0; rw [chebyshevSeries_eq_eval, hP0, eval_zero]) i hi)

/-- Any `D_printed` satisfying `[r² ∂_r² + r ∂_r] C_1^{(2)}(r_{1/2}) = ∑_{i < M} D_printed(i, 1)
T_i(r_{1/2})` on `[1 / 2, 1]` (`2 ≤ M`) has `D_printed 0 1 = 12 ≠ 3` and
`D_printed 1 1 = 4 ≠ 1 / 4`. -/
theorem printedEulerDiffRelation_forces_col_one {M : ℕ} (hM : 2 ≤ M) (D_printed : ℕ → ℕ → ℝ)
    (hprinted : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 1,
      r ^ 2 * deriv (deriv (fun s ↦ (gegenbauerPoly ℝ 2 1).eval (annularChebCoord (1 / 2) s))) r +
        r * deriv (fun s ↦ (gegenbauerPoly ℝ 2 1).eval (annularChebCoord (1 / 2) s)) r =
      ∑ i ∈ Finset.range M, D_printed i 1 * (T ℝ i).eval (annularChebCoord (1 / 2) r)) :
    D_printed 0 1 = 12 ∧ D_printed 1 1 = 4 ∧
      chebyshevEulerDiffD (1 / 2) 0 1 = 3 ∧ chebyshevEulerDiffD (1 / 2) 1 1 = 1 / 4 ∧
      D_printed 0 1 ≠ chebyshevEulerDiffD (1 / 2) 0 1 ∧
      D_printed 1 1 ≠ chebyshevEulerDiffD (1 / 2) 1 1 := by
  let tgt : ℕ → ℝ := fun i ↦ if i = 0 then 12 else if i = 1 then 4 else 0
  have htgt : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 1,
      ∑ i ∈ Finset.range M, D_printed i 1 * (T ℝ i).eval (annularChebCoord (1 / 2) r) =
        ∑ i ∈ Finset.range M, tgt i * (T ℝ i).eval (annularChebCoord (1 / 2) r) := fun r hr ↦ by
    rw [← hprinted r hr, deriv_deriv_eval_poly_annularChebCoord, deriv_eval_poly_annularChebCoord]
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hM
    have hrest : ∑ i ∈ Finset.Ico 2 (2 + K),
        tgt i * (T ℝ i).eval (annularChebCoord (1 / 2) r) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_Ico] at hi; simp [tgt, show i ≠ 0 by omega, show i ≠ 1 by omega]
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ 2 + K), hrest, add_zero,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [tgt, annularChebCoord_apply]; ring
  have huniq := chebyshev_coeffs_unique_on_annulus (by norm_num : (1 / 2 : ℝ) < 1) htgt
  have hd0 : D_printed 0 1 = 12 := by simpa [tgt] using huniq 0 (Finset.mem_range.mpr (by omega))
  have hd1 : D_printed 1 1 = 4 := by simpa [tgt] using huniq 1 (Finset.mem_range.mpr (by omega))
  have hr0 : chebyshevEulerDiffD (1 / 2) 0 1 = 3 := by
    norm_num [chebyshevEulerDiffD_apply, ultrasphericalRadialMulX_apply]
  have hr1 : chebyshevEulerDiffD (1 / 2) 1 1 = 1 / 4 := by
    norm_num [chebyshevEulerDiffD_apply, ultrasphericalRadialMulX_apply]
  refine ⟨hd0, hd1, hr0, hr1, ?_, ?_⟩ <;> linarith

/-- Counterexample on the homogeneous-Dirichlet polynomial `u(r) = T_2(r_{1/2}) - T_0(r_{1/2})` on
`Ω_{1/2}`: `chebyshevEulerDiffD` reproduces `[r² ∂_r² + r ∂_r] u = 36` at `r = 3 / 4`, whereas any
`D_printed` satisfying the swapped relation yields `192 ≠ 36`. -/
theorem erratum3_dirichlet_annulus_counterexample (D_printed : ℕ → ℕ → ℝ)
    (hprinted : ∀ j < 3, ∀ r ∈ Set.Icc (1 / 2 : ℝ) 1,
      r ^ 2 * deriv (deriv (fun s ↦ (gegenbauerPoly ℝ 2 j).eval (annularChebCoord (1 / 2) s))) r +
        r * deriv (fun s ↦ (gegenbauerPoly ℝ 2 j).eval (annularChebCoord (1 / 2) s)) r =
      ∑ i ∈ Finset.range 3, D_printed i j * (T ℝ i).eval (annularChebCoord (1 / 2) r)) :
    let u : ℝ → ℝ := fun r ↦
      (T ℝ 2).eval (annularChebCoord (1 / 2) r) - (T ℝ 0).eval (annularChebCoord (1 / 2) r)
    let c : ℕ → ℝ := fun j ↦ if j = 0 then -1 else if j = 2 then 1 else 0
    u (1 / 2) = 0 ∧ u 1 = 0 ∧
      ((3 / 4 : ℝ) ^ 2 * deriv (deriv u) (3 / 4) + (3 / 4 : ℝ) * deriv u (3 / 4) = 36) ∧
      (∑ i ∈ Finset.range 3, (∑ j ∈ Finset.range 3, chebyshevEulerDiffD (1 / 2) i j * c j) *
        (gegenbauerPoly ℝ 2 i).eval (annularChebCoord (1 / 2) (3 / 4)) = 36) ∧
      (∑ i ∈ Finset.range 3, (∑ j ∈ Finset.range 3, D_printed i j * c j) *
        (gegenbauerPoly ℝ 2 i).eval (annularChebCoord (1 / 2) (3 / 4)) = 192) ∧
      (∑ i ∈ Finset.range 3, (∑ j ∈ Finset.range 3, D_printed i j * c j) *
          (gegenbauerPoly ℝ 2 i).eval (annularChebCoord (1 / 2) (3 / 4)) ≠
        (3 / 4 : ℝ) ^ 2 * deriv (deriv u) (3 / 4) + (3 / 4 : ℝ) * deriv u (3 / 4)) := by
  dsimp only; set u : ℝ → ℝ := fun r ↦
    (T ℝ 2).eval (annularChebCoord (1 / 2) r) - (T ℝ 0).eval (annularChebCoord (1 / 2) r)
  have hu_eq : u = fun r ↦ 32 * r ^ 2 - 48 * r + 16 := by
    ext r; dsimp [u]; rw [T_two]; simp [annularChebCoord_apply]; ring
  have hu_euler : (3 / 4 : ℝ) ^ 2 * deriv (deriv u) (3 / 4) + (3 / 4 : ℝ) * deriv u (3 / 4) = 36 :=
    by
    have hd1 : ∀ s : ℝ, deriv u s = 64 * s - 48 := fun s ↦ by
      rw [hu_eq]; exact (((((hasDerivAt_pow 2 s).const_mul 32).sub
        ((hasDerivAt_id s).const_mul 48)).add_const 16).congr_deriv (by ring)).deriv
    have hd2 : deriv (deriv u) (3 / 4) = 64 := by
      rw [funext hd1]
      exact ((((hasDerivAt_id (3 / 4 : ℝ)).const_mul 64).sub_const 48).congr_deriv (by ring)).deriv
    rw [hd2, hd1]; norm_num
  have hC2 : gegenbauerPoly ℝ 2 2 = C 12 * X ^ 2 - C 2 := Polynomial.funext fun x ↦ by
    have h := congrArg (eval x) (gegenbauerPoly_add_two ℝ 2 0); simp at h ⊢; linarith
  have hrep : ∑ i ∈ Finset.range 3, (∑ j ∈ Finset.range 3,
      chebyshevEulerDiffD (1 / 2) i j * (if j = 0 then -1 else if j = 2 then 1 else 0)) *
      (gegenbauerPoly ℝ 2 i).eval (annularChebCoord (1 / 2) (3 / 4)) = 36 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; rw [hC2]
    norm_num [chebyshevEulerDiffD_apply, ultrasphericalRadialMulX_apply,
      ultrasphericalRadialMulXSq_apply, annularChebCoord_apply, Finset.sum_range_succ]
  have hcol0 : ∀ i ∈ Finset.range 3, D_printed i 0 = (0 : ℕ → ℝ) i :=
    chebyshev_coeffs_unique_on_annulus (by norm_num : (1 / 2 : ℝ) < 1) fun r hr ↦ by
      rw [← hprinted 0 (by omega) r hr, deriv_deriv_eval_poly_annularChebCoord,
        deriv_eval_poly_annularChebCoord]; simp
  let col2 : ℕ → ℝ := fun i ↦ if i = 0 then 240 else if i = 1 then 216 else if i = 2 then 24 else 0
  have hcol2 : ∀ i ∈ Finset.range 3, D_printed i 2 = col2 i :=
    chebyshev_coeffs_unique_on_annulus (by norm_num : (1 / 2 : ℝ) < 1) fun r hr ↦ by
      rw [← hprinted 2 (by omega) r hr, deriv_deriv_eval_poly_annularChebCoord,
        deriv_eval_poly_annularChebCoord, hC2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, col2]
      have hT2 := T_two ℝ; push_cast at hT2 ⊢; rw [hT2]
      simp [derivative_sub, derivative_mul, annularChebCoord_apply]; ring
  have hprint_val : ∑ i ∈ Finset.range 3, (∑ j ∈ Finset.range 3,
      D_printed i j * (if j = 0 then -1 else if j = 2 then 1 else 0)) *
      (gegenbauerPoly ℝ 2 i).eval (annularChebCoord (1 / 2) (3 / 4)) = 192 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hC2, hcol0 0 (by simp), hcol0 1 (by simp), hcol0 2 (by simp), hcol2 0 (by simp),
      hcol2 1 (by simp), hcol2 2 (by simp)]; norm_num [annularChebCoord_apply, col2]
  refine ⟨by change u (1 / 2) = 0; rw [hu_eq]; norm_num,
    by change u 1 = 0; rw [hu_eq]; norm_num, hu_euler, hrep, hprint_val, ?_⟩
  rw [hprint_val, hu_euler]; norm_num

/-! ### Section 5B: Ultraspherical Chebyshev–Fourier system, Galerkin soundness, and 2D solver -/

/-- Right-hand side operator entries `(X² R)_{i,j}` mapping `T(r_ρ)` modes to `C^{(2)}(r_ρ)` modes
after multiplication by `r²`. -/
def ultrasphericalRHSMap (ρ : ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j + 3), ultrasphericalRadialMulXSq ρ i k * chebyshevToUltrasphericalR k j
theorem ultrasphericalRHSMap_def (ρ : ℝ) : ultrasphericalRHSMap ρ = fun i j ↦
    ∑ k ∈ Finset.range (j + 3),
      ultrasphericalRadialMulXSq ρ i k * chebyshevToUltrasphericalR k j := by rfl
@[simp, grind =] theorem ultrasphericalRHSMap_apply (ρ : ℝ) (i j : ℕ) :
    ultrasphericalRHSMap ρ i j = ∑ k ∈ Finset.range (j + 3),
      ultrasphericalRadialMulXSq ρ i k * chebyshevToUltrasphericalR k j := by rfl
theorem ultrasphericalRHSMap_eq_zero_of_outside (ρ : ℝ) {i j : ℕ} (h : j + 2 < i ∨ i + 6 < j) :
    ultrasphericalRHSMap ρ i j = 0 := by
  rw [ultrasphericalRHSMap_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h1 : k + 2 < i ∨ i + 2 < k
  · rw [ultrasphericalRadialMulXSq_eq_zero_of_outside ρ h1, zero_mul]
  · rw [chebyshevToUltrasphericalR_eq_zero_of_outside (i := k) (j := j) (by omega), mul_zero]

/-- Every `M × M` truncation of `ultrasphericalRHSMap ρ` is `IsBanded 2 6` (bandwidth 9). -/
theorem isBanded_ultrasphericalRHSMap (ρ : ℝ) (M : ℕ) :
    (of fun (i j : Fin M) ↦ ultrasphericalRHSMap ρ i.1 j.1).IsBanded 2 6 := by
  rw [isBanded_def]; exact fun _ _ _ ↦ ultrasphericalRHSMap_eq_zero_of_outside ρ (by omega)

/-- Exact `r²` multiplication-and-conversion identity (`ρ ≠ 1`):
`r² * T_j(r_ρ) = ∑_{i < j + 3} (X² R)_{i,j} C_i^{(2)}(r_ρ)`. -/
theorem sq_mul_eval_chebyshev_T_annularChebCoord {ρ : ℝ} (hρ : ρ ≠ 1) (j : ℕ) (r : ℝ) :
    r ^ 2 * (T ℝ j).eval (annularChebCoord ρ r) =
      ∑ i ∈ Finset.range (j + 3),
        ultrasphericalRHSMap ρ i j * (gegenbauerPoly ℝ 2 i).eval (annularChebCoord ρ r) := by
  rw [eval_chebyshev_T_eq_sum_gegenbauerPoly_two,
    Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ j + 3)) (fun k _ hk ↦ by
      rw [chebyshevToUltrasphericalR_eq_zero_of_outside (Or.inl (by simp at hk; omega)), zero_mul])]
  exact sum_mul_basis_comp _ (ultrasphericalRadialMulXSq ρ) (r ^ 2) fun k _ hk ↦ by
    have hkj : k ≤ j := by
      by_contra h; exact hk (chebyshevToUltrasphericalR_eq_zero_of_outside (Or.inl (by omega)))
    exact (sq_mul_eval_gegenbauerPoly_two_annularChebCoord hρ k r).trans
      (Finset.sum_subset (Finset.range_mono (by omega : k + 3 ≤ j + 3)) fun i _ hi ↦ by
        rw [ultrasphericalRadialMulXSq_eq_zero_of_outside ρ (Or.inl (by simp at hi; omega)),
          zero_mul])

/-- Interior ultraspherical PDE operator entry `(D - m² R + lam X² R)_{i,j}`. -/
def chebyshevFourierPDEEntry (ρ lam : ℝ) (m i j : ℕ) : ℝ :=
  chebyshevEulerDiffD ρ i j - (m : ℝ) ^ 2 * chebyshevToUltrasphericalR i j +
    lam * ultrasphericalRHSMap ρ i j
theorem chebyshevFourierPDEEntry_def (ρ lam : ℝ) (m : ℕ) : chebyshevFourierPDEEntry ρ lam m =
    fun i j ↦ chebyshevEulerDiffD ρ i j - (m : ℝ) ^ 2 * chebyshevToUltrasphericalR i j +
      lam * ultrasphericalRHSMap ρ i j := by rfl
@[simp, grind =] theorem chebyshevFourierPDEEntry_apply (ρ lam : ℝ) (m i j : ℕ) :
    chebyshevFourierPDEEntry ρ lam m i j =
      chebyshevEulerDiffD ρ i j - (m : ℝ) ^ 2 * chebyshevToUltrasphericalR i j +
        lam * ultrasphericalRHSMap ρ i j := by rfl
theorem chebyshevFourierPDEEntry_eq_zero_of_outside (ρ lam : ℝ) (m : ℕ) {i j : ℕ}
    (h : j + 2 < i ∨ i + 6 < j) : chebyshevFourierPDEEntry ρ lam m i j = 0 := by
  rw [chebyshevFourierPDEEntry_apply, chebyshevEulerDiffD_eq_zero_of_outside ρ (by omega),
    chebyshevToUltrasphericalR_eq_zero_of_outside (by omega),
    ultrasphericalRHSMap_eq_zero_of_outside ρ h]; ring

/-- Truncated `M × M` interior ultraspherical PDE matrix `D - m² R + lam X² R`. -/
def chebyshevFourierPDEMatrix (ρ lam : ℝ) (m M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  of fun i j ↦ chebyshevFourierPDEEntry ρ lam m i.1 j.1
theorem chebyshevFourierPDEMatrix_def (ρ lam : ℝ) (m M : ℕ) :
    chebyshevFourierPDEMatrix ρ lam m M = of fun i j ↦ chebyshevFourierPDEEntry ρ lam m i.1 j.1 :=
  by rfl
@[simp, grind =] theorem chebyshevFourierPDEMatrix_apply (ρ lam : ℝ) (m M : ℕ) (i j : Fin M) :
    chebyshevFourierPDEMatrix ρ lam m M i j = chebyshevFourierPDEEntry ρ lam m i.1 j.1 := by rfl

/-- Poisson interior PDE operator (`lam = 0`) has bandwidth 5 (`IsBanded 0 4`). -/
theorem isBanded_chebyshevFourierPDEMatrix_poisson (ρ : ℝ) (m M : ℕ) :
    (chebyshevFourierPDEMatrix ρ 0 m M).IsBanded 0 4 := by
  rw [isBanded_def]; intro i j hij
  rw [chebyshevFourierPDEMatrix_apply, chebyshevFourierPDEEntry_apply,
    chebyshevEulerDiffD_eq_zero_of_outside ρ (by omega),
    chebyshevToUltrasphericalR_eq_zero_of_outside (by omega)]; ring

/-- Helmholtz interior PDE operator (`lam ∈ ℝ`) is nonadiagonal (`IsBanded 2 6`, bandwidth 9). -/
theorem isBanded_chebyshevFourierPDEMatrix_helmholtz (ρ lam : ℝ) (m M : ℕ) :
    (chebyshevFourierPDEMatrix ρ lam m M).IsBanded 2 6 := by
  rw [isBanded_def]
  exact fun _ _ _ ↦ chebyshevFourierPDEEntry_eq_zero_of_outside ρ lam m (by omega)

/-- Bordered `(N + 2) × (N + 2)` Chebyshev–Fourier tau system matrix `A_m`. -/
def chebyshevFourierSystemMatrix (ρ lam : ℝ) (m N : ℕ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  of fun i j ↦ if i.1 = 0 then (T ℝ j.1).eval (-1) else if i.1 = 1 then (T ℝ j.1).eval 1
    else chebyshevFourierPDEEntry ρ lam m (i.1 - 2) j.1
theorem chebyshevFourierSystemMatrix_def (ρ lam : ℝ) (m N : ℕ) :
    chebyshevFourierSystemMatrix ρ lam m N = of fun i j ↦ if i.1 = 0 then (T ℝ j.1).eval (-1)
      else if i.1 = 1 then (T ℝ j.1).eval 1
      else chebyshevFourierPDEEntry ρ lam m (i.1 - 2) j.1 := by rfl
@[grind =] theorem chebyshevFourierSystemMatrix_apply (ρ lam : ℝ) (m N : ℕ) (i j : Fin (N + 2)) :
    chebyshevFourierSystemMatrix ρ lam m N i j = if i.1 = 0 then (T ℝ j.1).eval (-1)
      else if i.1 = 1 then (T ℝ j.1).eval 1
      else chebyshevFourierPDEEntry ρ lam m (i.1 - 2) j.1 := by rfl
@[simp] theorem chebyshevFourierSystemMatrix_row_zero (ρ lam : ℝ) (m N : ℕ) (j : Fin (N + 2)) :
    chebyshevFourierSystemMatrix ρ lam m N 0 j = (-1 : ℝ) ^ j.1 := by
  simp [chebyshevFourierSystemMatrix_apply]
@[simp] theorem chebyshevFourierSystemMatrix_row_one (ρ lam : ℝ) (m N : ℕ) (j : Fin (N + 2)) :
    chebyshevFourierSystemMatrix ρ lam m N 1 j = 1 := by
  simp [chebyshevFourierSystemMatrix_apply]
@[simp] theorem chebyshevFourierSystemMatrix_row_add_two (ρ lam : ℝ) (m N : ℕ) (i : Fin N)
    (j : Fin (N + 2)) :
    chebyshevFourierSystemMatrix ρ lam m N ⟨i.1 + 2, by omega⟩ j =
      chebyshevFourierPDEEntry ρ lam m i.1 j.1 := by simp [chebyshevFourierSystemMatrix_apply]

/-- Bordered `(N + 2)`-vector right-hand side `(0, 0, (X² R f)ᵀ)ᵀ`. -/
def chebyshevFourierRHSVec (ρ : ℝ) (N : ℕ) (f : Fin N → ℝ) : Fin (N + 2) → ℝ :=
  fun i ↦ if i.1 = 0 then 0 else if i.1 = 1 then 0
    else ∑ k : Fin N, ultrasphericalRHSMap ρ (i.1 - 2) k.1 * f k
theorem chebyshevFourierRHSVec_def (ρ : ℝ) (N : ℕ) (f : Fin N → ℝ) :
    chebyshevFourierRHSVec ρ N f = fun i ↦ if i.1 = 0 then 0 else if i.1 = 1 then 0
      else ∑ k : Fin N, ultrasphericalRHSMap ρ (i.1 - 2) k.1 * f k := by rfl
@[grind =] theorem chebyshevFourierRHSVec_apply (ρ : ℝ) (N : ℕ) (f : Fin N → ℝ) (i : Fin (N + 2)) :
    chebyshevFourierRHSVec ρ N f i = if i.1 = 0 then 0 else if i.1 = 1 then 0
      else ∑ k : Fin N, ultrasphericalRHSMap ρ (i.1 - 2) k.1 * f k := by rfl
@[simp] theorem chebyshevFourierRHSVec_zero (ρ : ℝ) (N : ℕ) (f : Fin N → ℝ) :
    chebyshevFourierRHSVec ρ N f 0 = 0 := by simp [chebyshevFourierRHSVec_apply]
@[simp] theorem chebyshevFourierRHSVec_one (ρ : ℝ) (N : ℕ) (f : Fin N → ℝ) :
    chebyshevFourierRHSVec ρ N f 1 = 0 := by simp [chebyshevFourierRHSVec_apply]
@[simp] theorem chebyshevFourierRHSVec_add_two (ρ : ℝ) (N : ℕ) (f : Fin N → ℝ) (i : Fin N) :
    chebyshevFourierRHSVec ρ N f ⟨i.1 + 2, by omega⟩ =
      ∑ k : Fin N, ultrasphericalRHSMap ρ i.1 k.1 * f k := by simp [chebyshevFourierRHSVec_apply]

/-- Radial Chebyshev expansion `u_rad(r) = ∑_{j < K} c_j T_j(r_ρ)`. -/
def annularChebEval (ρ : ℝ) {K : ℕ} (c : Fin K → ℝ) (r : ℝ) : ℝ :=
  ∑ j : Fin K, c j * (T ℝ j.1).eval (annularChebCoord ρ r)
theorem annularChebEval_def (ρ : ℝ) {K : ℕ} (c : Fin K → ℝ) :
    annularChebEval ρ c = fun r ↦ ∑ j : Fin K, c j * (T ℝ j.1).eval (annularChebCoord ρ r) := by
  rfl
@[simp, grind =] theorem annularChebEval_apply (ρ : ℝ) {K : ℕ} (c : Fin K → ℝ) (r : ℝ) :
    annularChebEval ρ c r = ∑ j : Fin K, c j * (T ℝ j.1).eval (annularChebCoord ρ r) := by rfl

private lemma contDiff_annularChebEval (ρ : ℝ) {K : ℕ} (c : Fin K → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (annularChebEval ρ c) := by
  rw [annularChebEval_def]; exact ContDiff.sum fun j _ ↦ contDiff_const.mul
    (((T ℝ j.1).contDiff_eval n).comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

private lemma deriv_annularChebEval (ρ : ℝ) {K : ℕ} (c : Fin K → ℝ) (r : ℝ) :
    deriv (annularChebEval ρ c) r =
      ∑ j : Fin K, c j * deriv (fun s ↦ (T ℝ j.1).eval (annularChebCoord ρ s)) r := by
  have hd : HasDerivAt (annularChebEval ρ c) (∑ j : Fin K,
      c j * ((2 / (1 - ρ)) * (T ℝ j.1).derivative.eval (annularChebCoord ρ r))) r :=
    (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_eval_poly_annularChebCoord (T ℝ j.1) ρ r).const_mul (c j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [annularChebEval_apply, Finset.sum_apply])
  rw [hd.deriv]; exact Finset.sum_congr rfl fun j _ ↦ by rw [deriv_eval_poly_annularChebCoord]

private lemma deriv_deriv_annularChebEval (ρ : ℝ) {K : ℕ} (c : Fin K → ℝ) (r : ℝ) :
    deriv (deriv (annularChebEval ρ c)) r =
      ∑ j : Fin K, c j * deriv (deriv (fun s ↦ (T ℝ j.1).eval (annularChebCoord ρ s))) r := by
  have hd1 : deriv (annularChebEval ρ c) = fun s ↦ ∑ j : Fin K,
      c j * ((2 / (1 - ρ)) * (T ℝ j.1).derivative.eval (annularChebCoord ρ s)) :=
    funext fun s ↦ (deriv_annularChebEval ρ c s).trans
      (Finset.sum_congr rfl fun j _ ↦ by rw [deriv_eval_poly_annularChebCoord])
  rw [hd1]
  have hd2 : HasDerivAt (fun s ↦ ∑ j : Fin K,
      c j * ((2 / (1 - ρ)) * (T ℝ j.1).derivative.eval (annularChebCoord ρ s)))
      (∑ j : Fin K, c j * ((2 / (1 - ρ)) * ((2 / (1 - ρ)) *
        (T ℝ j.1).derivative.derivative.eval (annularChebCoord ρ r)))) r :=
    (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      ((hasDerivAt_eval_poly_annularChebCoord (T ℝ j.1).derivative ρ r).const_mul
        (2 / (1 - ρ))).const_mul (c j)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by simp [Finset.sum_apply])
  rw [hd2.deriv]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [deriv_deriv_eval_poly_annularChebCoord]; ring

/-- Ultraspherical `C_i^{(2)}(r_ρ)` residual coefficient of `(D - m² R + lam X² R) u - X² R f`. -/
def chebyshevFourierResidualMode (ρ lam : ℝ) (m : ℕ) {N : ℕ}
    (u : Fin (N + 2) → ℝ) (f : Fin N → ℝ) (i : ℕ) : ℝ :=
  (∑ j : Fin (N + 2), chebyshevFourierPDEEntry ρ lam m i j.1 * u j) -
    ∑ k : Fin N, ultrasphericalRHSMap ρ i k.1 * f k
theorem chebyshevFourierResidualMode_def (ρ lam : ℝ) (m : ℕ) {N : ℕ}
    (u : Fin (N + 2) → ℝ) (f : Fin N → ℝ) : chebyshevFourierResidualMode ρ lam m u f = fun i ↦
      (∑ j : Fin (N + 2), chebyshevFourierPDEEntry ρ lam m i j.1 * u j) -
        ∑ k : Fin N, ultrasphericalRHSMap ρ i k.1 * f k := by rfl
@[simp, grind =] theorem chebyshevFourierResidualMode_apply (ρ lam : ℝ) (m : ℕ) {N : ℕ}
    (u : Fin (N + 2) → ℝ) (f : Fin N → ℝ) (i : ℕ) :
    chebyshevFourierResidualMode ρ lam m u f i =
      (∑ j : Fin (N + 2), chebyshevFourierPDEEntry ρ lam m i j.1 * u j) -
        ∑ k : Fin N, ultrasphericalRHSMap ρ i k.1 * f k := by rfl

/-- Analytic radial Helmholtz residual `(r² ∂_r² + r ∂_r - m² + lam r²) u_rad(r) - r² f_rad(r)`. -/
def annularRadialResidual (ρ lam : ℝ) (m : ℕ) {N : ℕ}
    (u : Fin (N + 2) → ℝ) (f : Fin N → ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * deriv (deriv (annularChebEval ρ u)) r + r * deriv (annularChebEval ρ u) r -
    (m : ℝ) ^ 2 * annularChebEval ρ u r + lam * r ^ 2 * annularChebEval ρ u r -
    r ^ 2 * annularChebEval ρ f r
theorem annularRadialResidual_def (ρ lam : ℝ) (m : ℕ) {N : ℕ}
    (u : Fin (N + 2) → ℝ) (f : Fin N → ℝ) : annularRadialResidual ρ lam m u f = fun r ↦
      r ^ 2 * deriv (deriv (annularChebEval ρ u)) r + r * deriv (annularChebEval ρ u) r -
        (m : ℝ) ^ 2 * annularChebEval ρ u r + lam * r ^ 2 * annularChebEval ρ u r -
        r ^ 2 * annularChebEval ρ f r := by rfl
@[simp, grind =] theorem annularRadialResidual_apply (ρ lam : ℝ) (m : ℕ) {N : ℕ}
    (u : Fin (N + 2) → ℝ) (f : Fin N → ℝ) (r : ℝ) : annularRadialResidual ρ lam m u f r =
      r ^ 2 * deriv (deriv (annularChebEval ρ u)) r + r * deriv (annularChebEval ρ u) r -
        (m : ℝ) ^ 2 * annularChebEval ρ u r + lam * r ^ 2 * annularChebEval ρ u r -
        r ^ 2 * annularChebEval ρ f r := by rfl

/-- Exact ultraspherical expansion of `annularRadialResidual` across `0 ≤ i < N + 4` (`ρ ≠ 1`). -/
theorem annularRadialResidual_eq_sum_gegenbauerPoly_two {ρ : ℝ} (hρ : ρ ≠ 1) (lam : ℝ) (m : ℕ)
    {N : ℕ} (u : Fin (N + 2) → ℝ) (f : Fin N → ℝ) (r : ℝ) :
    annularRadialResidual ρ lam m u f r = ∑ i ∈ Finset.range (N + 4),
      chebyshevFourierResidualMode ρ lam m u f i *
        (gegenbauerPoly ℝ 2 i).eval (annularChebCoord ρ r) := by
  have hu : ∀ j : Fin (N + 2),
      u j * (r ^ 2 * deriv (deriv (fun s ↦ (T ℝ j.1).eval (annularChebCoord ρ s))) r +
        r * deriv (fun s ↦ (T ℝ j.1).eval (annularChebCoord ρ s)) r -
        (m : ℝ) ^ 2 * (T ℝ j.1).eval (annularChebCoord ρ r) +
        lam * (r ^ 2 * (T ℝ j.1).eval (annularChebCoord ρ r))) =
      ∑ i ∈ Finset.range (N + 4), (chebyshevFourierPDEEntry ρ lam m i j.1 * u j) *
        (gegenbauerPoly ℝ 2 i).eval (annularChebCoord ρ r) := fun j ↦ by
    have hD := (eulerRadialDiff_eval_chebyshev_T_annularChebCoord hρ j.1 r).trans
      (Finset.sum_subset (Finset.range_mono (by omega : j.1 + 1 ≤ N + 4)) fun i _ hi ↦ by
        rw [chebyshevEulerDiffD_eq_zero_of_outside ρ (Or.inl (by simp at hi; omega)), zero_mul])
    have hR := (eval_chebyshev_T_eq_sum_gegenbauerPoly_two j.1 (annularChebCoord ρ r)).trans
      (Finset.sum_subset (Finset.range_mono (by omega : j.1 + 1 ≤ N + 4)) fun i _ hi ↦ by
        rw [chebyshevToUltrasphericalR_eq_zero_of_outside (Or.inl (by simp at hi; omega)),
          zero_mul])
    have hX := (sq_mul_eval_chebyshev_T_annularChebCoord hρ j.1 r).trans
      (Finset.sum_subset (Finset.range_mono (by omega : j.1 + 3 ≤ N + 4)) fun i _ hi ↦ by
        rw [ultrasphericalRHSMap_eq_zero_of_outside ρ (Or.inl (by simp at hi; omega)), zero_mul])
    rw [hD, hX, hR, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [chebyshevFourierPDEEntry_apply]; ring
  have hf : ∀ k : Fin N, f k * (r ^ 2 * (T ℝ k.1).eval (annularChebCoord ρ r)) =
      ∑ i ∈ Finset.range (N + 4), (ultrasphericalRHSMap ρ i k.1 * f k) *
        (gegenbauerPoly ℝ 2 i).eval (annularChebCoord ρ r) := fun k ↦ by
    rw [sq_mul_eval_chebyshev_T_annularChebCoord hρ k.1 r, Finset.mul_sum,
      Finset.sum_subset (Finset.range_mono (by omega : k.1 + 3 ≤ N + 4)) fun i _ hi ↦ by
        rw [ultrasphericalRHSMap_eq_zero_of_outside ρ (Or.inl (by simp at hi; omega)), zero_mul,
          mul_zero]]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlhs : annularRadialResidual ρ lam m u f r =
      (∑ j : Fin (N + 2), u j * (r ^ 2 * deriv (deriv (fun s ↦
          (T ℝ j.1).eval (annularChebCoord ρ s))) r +
        r * deriv (fun s ↦ (T ℝ j.1).eval (annularChebCoord ρ s)) r -
        (m : ℝ) ^ 2 * (T ℝ j.1).eval (annularChebCoord ρ r) +
        lam * (r ^ 2 * (T ℝ j.1).eval (annularChebCoord ρ r)))) -
      ∑ k : Fin N, f k * (r ^ 2 * (T ℝ k.1).eval (annularChebCoord ρ r)) := by
    rw [annularRadialResidual_apply, deriv_deriv_annularChebEval, deriv_annularChebEval,
      annularChebEval_apply, annularChebEval_apply]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, Finset.sum_congr rfl fun j _ ↦ hu j, Finset.sum_congr rfl fun k _ ↦ hf k,
    Finset.sum_comm (s := Finset.univ), Finset.sum_comm (s := Finset.univ),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [chebyshevFourierResidualMode_apply, Finset.sum_mul, sub_mul]

/-- Lanczos–tau soundness (`ρ ≠ 1`): `A_m u = (0, 0, (X² R f)ᵀ)ᵀ` iff `u_rad(ρ) = u_rad(1) = 0` and
the first `N` ultraspherical `C_0^{(2)}, ..., C_{N - 1}^{(2)}` residual modes vanish. -/
theorem chebyshevFourierSystemMatrix_mulVec_eq_iff {ρ : ℝ} (hρ : ρ ≠ 1) (lam : ℝ) (m N : ℕ)
    (u : Fin (N + 2) → ℝ) (f : Fin N → ℝ) :
    chebyshevFourierSystemMatrix ρ lam m N *ᵥ u = chebyshevFourierRHSVec ρ N f ↔
      annularChebEval ρ u ρ = 0 ∧ annularChebEval ρ u 1 = 0 ∧
        ∀ i < N, chebyshevFourierResidualMode ρ lam m u f i = 0 := by
  have hbc0 : (chebyshevFourierSystemMatrix ρ lam m N *ᵥ u) 0 = annularChebEval ρ u ρ := by
    simp only [mulVec, dotProduct, chebyshevFourierSystemMatrix_apply, Fin.val_zero, ↓reduceIte,
      annularChebEval_apply, annularChebCoord_self hρ, mul_comm]
  have hbc1 : (chebyshevFourierSystemMatrix ρ lam m N *ᵥ u) 1 = annularChebEval ρ u 1 := by
    simp only [mulVec, dotProduct, chebyshevFourierSystemMatrix_apply, Fin.val_one,
      show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, annularChebEval_apply, annularChebCoord_one hρ,
      mul_comm]
  constructor
  · intro h
    refine ⟨by rw [← hbc0, congrFun h 0, chebyshevFourierRHSVec_zero],
      by rw [← hbc1, congrFun h 1, chebyshevFourierRHSVec_one], fun i hi ↦ ?_⟩
    have hi2 := congrFun h ⟨i + 2, by omega⟩
    simp only [mulVec, dotProduct, chebyshevFourierSystemMatrix_row_add_two (i := ⟨i, hi⟩),
      chebyshevFourierRHSVec_add_two (i := ⟨i, hi⟩)] at hi2
    exact sub_eq_zero.mpr hi2
  · rintro ⟨h0, h1, hres⟩; ext ⟨r, hr⟩
    rcases r with _ | _ | i
    · rw [Fin.zero_eta, hbc0, h0, chebyshevFourierRHSVec_zero]
    · rw [Fin.mk_one, hbc1, h1, chebyshevFourierRHSVec_one]
    · have hi : i < N := by omega
      simpa [mulVec, dotProduct, chebyshevFourierSystemMatrix_row_add_two (i := ⟨i, hi⟩),
        chebyshevFourierRHSVec_add_two (i := ⟨i, hi⟩), sub_eq_zero] using hres i hi

private lemma integral_gegenbauerWeight_sum_eq_zero_iff {M : ℕ} (c : ℕ → ℝ) {i : ℕ} (hi : i < M) :
    (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 : ℝ) - 1 / 2) *
        (∑ k ∈ Finset.range M, c k * (gegenbauerPoly ℝ 2 k).eval t) *
        (gegenbauerPoly ℝ 2 i).eval t) = 0 ↔ c i = 0 := by
  let w (k : ℕ) (t : ℝ) := (1 - t ^ 2) ^ ((2 : ℝ) - 1 / 2) *
    (gegenbauerPoly ℝ 2 k).eval t * (gegenbauerPoly ℝ 2 i).eval t
  have hw (k : ℕ) : Continuous (w k) :=
    (((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr (by norm_num)).mul
      ((gegenbauerPoly ℝ 2 k).contDiff_eval 0).continuous).mul
      ((gegenbauerPoly ℝ 2 i).contDiff_eval 0).continuous
  have hsum : ∀ P : ℕ, Continuous (fun t ↦ ∑ k ∈ Finset.range P, c k * w k t) ∧
      (∫ t in (-1 : ℝ)..1, ∑ k ∈ Finset.range P, c k * w k t) =
        ∑ k ∈ Finset.range P, c k * ∫ t in (-1 : ℝ)..1, w k t := fun P ↦ by
    induction P with
    | zero => simpa using continuous_const
    | succ P ih =>
      have hc : Continuous (fun t ↦ c P * w P t) := continuous_const.mul (hw P)
      have hsp : (fun t ↦ ∑ k ∈ Finset.range (P + 1), c k * w k t) =
          fun t ↦ (∑ k ∈ Finset.range P, c k * w k t) + c P * w P t :=
        funext fun _ ↦ Finset.sum_range_succ _ P
      refine ⟨hsp ▸ ih.1.add hc, ?_⟩
      rw [hsp, intervalIntegral.integral_add (ih.1.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _), ih.2, Finset.sum_range_succ,
        intervalIntegral.integral_const_mul]
  have heq : (fun t : ℝ ↦ (1 - t ^ 2) ^ ((2 : ℝ) - 1 / 2) *
      (∑ k ∈ Finset.range M, c k * (gegenbauerPoly ℝ 2 k).eval t) *
      (gegenbauerPoly ℝ 2 i).eval t) = fun t ↦ ∑ k ∈ Finset.range M, c k * w k t := by
    ext t; simp [w, Finset.mul_sum, Finset.sum_mul, mul_left_comm, mul_assoc]
  rw [heq, (hsum M).2, Finset.sum_eq_single i (fun k _ hki ↦ by
      rw [integral_gegenbauerPoly_mul_eq_zero (by norm_num : (0 : ℝ) < 2) hki, mul_zero])
    (fun hiM ↦ absurd (Finset.mem_range.mpr hi) hiM),
    show w i = fun t ↦ (1 - t ^ 2) ^ ((2 : ℝ) - 1 / 2) * ((gegenbauerPoly ℝ 2 i).eval t) ^ 2 by
      ext t; dsimp [w]; ring,
    integral_gegenbauerPoly_sq (by norm_num : (0 : ℝ) < 2) i]
  have hpos : 0 < Real.pi * (2 : ℝ) ^ (1 - 2 * (2 : ℝ)) * Real.Gamma ((i : ℝ) + 2 * 2) /
      ((Nat.factorial i : ℝ) * ((i : ℝ) + 2) * Real.Gamma 2 ^ 2) :=
    div_pos (mul_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos two_pos _))
      (Real.Gamma_pos_of_pos (by positivity)))
      (mul_pos (mul_pos (Nat.cast_pos.mpr i.factorial_pos) (by positivity))
        (sq_pos_of_pos (Real.Gamma_pos_of_pos two_pos)))
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_right hpos.ne', fun h ↦ by rw [h, zero_mul]⟩

/-- Weighted `L²([-1, 1], (1 - t²)^{3/2})` Petrov–Galerkin characterization (`ρ ≠ 1`) of
`A_m u = (0, 0, (X² R f)ᵀ)ᵀ`. -/
theorem chebyshevFourierSystemMatrix_mulVec_eq_galerkin_iff {ρ : ℝ} (hρ : ρ ≠ 1) (lam : ℝ)
    (m N : ℕ) (u : Fin (N + 2) → ℝ) (f : Fin N → ℝ) :
    chebyshevFourierSystemMatrix ρ lam m N *ᵥ u = chebyshevFourierRHSVec ρ N f ↔
      annularChebEval ρ u ρ = 0 ∧ annularChebEval ρ u 1 = 0 ∧
        ∀ i < N, (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 : ℝ) - 1 / 2) *
          annularRadialResidual ρ lam m u f ((1 - ρ) / 2 * t + (1 + ρ) / 2) *
          (gegenbauerPoly ℝ 2 i).eval t) = 0 := by
  rw [chebyshevFourierSystemMatrix_mulVec_eq_iff hρ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ imp_congr_right
    fun hi ↦ ?_
  have hfn : (fun t : ℝ ↦ (1 - t ^ 2) ^ ((2 : ℝ) - 1 / 2) *
      annularRadialResidual ρ lam m u f ((1 - ρ) / 2 * t + (1 + ρ) / 2) *
      (gegenbauerPoly ℝ 2 i).eval t) = fun t ↦ (1 - t ^ 2) ^ ((2 : ℝ) - 1 / 2) *
        (∑ k ∈ Finset.range (N + 4), chebyshevFourierResidualMode ρ lam m u f k *
          (gegenbauerPoly ℝ 2 k).eval t) * (gegenbauerPoly ℝ 2 i).eval t := by
    ext t; rw [annularRadialResidual_eq_sum_gegenbauerPoly_two hρ, annularChebCoord_inv hρ]
  rw [hfn, integral_gegenbauerWeight_sum_eq_zero_iff _ (by omega : i < N + 4)]

/-- Planar Chebyshev–Fourier mode function `U(p) = u_rad(‖p‖) * (‖p‖^{-m} Y_{m,j}(p))` on `ℝ²`. -/
def annularChebFourierMode2D (ρ : ℝ) (m : ℕ) (j : Fin 2) {K : ℕ} (c : Fin K → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  annularChebEval ρ c ‖p‖ * ((‖p‖ ^ m)⁻¹ * planarHarmonicY m j p)
theorem annularChebFourierMode2D_def (ρ : ℝ) (m : ℕ) (j : Fin 2) {K : ℕ} (c : Fin K → ℝ) :
    annularChebFourierMode2D ρ m j c =
      fun p ↦ annularChebEval ρ c ‖p‖ * ((‖p‖ ^ m)⁻¹ * planarHarmonicY m j p) := by rfl
@[simp, grind =] theorem annularChebFourierMode2D_apply (ρ : ℝ) (m : ℕ) (j : Fin 2) {K : ℕ}
    (c : Fin K → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    annularChebFourierMode2D ρ m j c p =
      annularChebEval ρ c ‖p‖ * ((‖p‖ ^ m)⁻¹ * planarHarmonicY m j p) := by rfl

/-- Polar evaluation (`0 < r`): `annularChebFourierMode2D` equals `u_rad(r) * F_{m,j}(θ)`. -/
theorem annularChebFourierMode2D_polar (ρ : ℝ) (m : ℕ) (j : Fin 2) {K : ℕ} (c : Fin K → ℝ)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    annularChebFourierMode2D ρ m j c !₂[r * Real.cos θ, r * Real.sin θ] =
      annularChebEval ρ c r * fourierMode m j θ := by
  have hnorm : ‖(!₂[r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = r := by
    rw [← norm_euclidToComplex, euclidToComplex_polar, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [annularChebFourierMode2D_apply, hnorm, ← pow_mul_fourierMode_eq_planarHarmonicY,
    inv_mul_cancel_left₀ (pow_ne_zero m hr.ne')]

private lemma hasDerivAt_inv_pow (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t ^ k)⁻¹) (-(k : ℝ) * (r ^ (k + 1))⁻¹) r := by
  refine ((hasDerivAt_pow k r).inv (pow_ne_zero k hr)).congr_deriv ?_
  rcases k with _ | k
  · simp
  · simp [pow_succ]; field_simp [hr]; ring

private lemma wirtingerDeriv_pow_succ_mul_ofReal_comp_norm_sq {C₂ : ℝ → ℝ} {c₂ : ℝ} {z : ℂ}
    (m : ℕ) (hC₂ : HasDerivAt C₂ c₂ (‖z‖ ^ 2)) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ w ^ (m + 1) * (C₂ (‖w‖ ^ 2) : ℂ)) z 1 =
      z ^ m * ((((m : ℝ) + 1) * C₂ (‖z‖ ^ 2) + c₂ * ‖z‖ ^ 2 : ℝ) : ℂ) := by
  have hc := (TauCeti.hasFDerivAt_ofReal_comp_norm_sq hC₂).differentiableAt
  have hg : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ (m + 1)) z := differentiableAt_id.pow (m + 1)
  have h1 := TauCeti.wirtingerDeriv_smul_apply hc (hg.restrictScalars ℝ) (1 : ℂ)
  simp only [smul_eq_mul, mul_comm (C₂ _ : ℂ)] at h1
  have h2 : TauCeti.wirtingerDeriv (fun w : ℂ ↦ w ^ (m + 1)) z 1 = ((m : ℂ) + 1) * z ^ m := by
    rw [hg.wirtingerDeriv_eq_fderiv, (hasDerivAt_pow (m + 1) z).hasFDerivAt.fderiv]; simp
  have h3 : TauCeti.wirtingerDeriv (fun w : ℂ ↦ (C₂ (‖w‖ ^ 2) : ℂ)) z 1 = (c₂ : ℂ) * conj z := by
    simpa using congrArg conj
      ((TauCeti.conjWirtingerDeriv_ofReal_comp_apply (fun w : ℂ ↦ C₂ (‖w‖ ^ 2)) z 1).symm.trans
        (TauCeti.conjWirtingerDeriv_ofReal_comp_norm_sq_apply_one hC₂))
  have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, h2, h3, pow_succ z m]; push_cast at hzz ⊢; linear_combination ((c₂ : ℂ) * z ^ m) * hzz

/-- Exact 2D Euclidean Laplacian of `annularChebFourierMode2D` away from the origin (`p ≠ 0`). -/
theorem laplacian_annularChebFourierMode2D (ρ : ℝ) (m : ℕ) (j : Fin 2) {K : ℕ} (c : Fin K → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    Δ (annularChebFourierMode2D ρ m j c) p =
      (‖p‖ ^ 2 * deriv (deriv (annularChebEval ρ c)) ‖p‖ + ‖p‖ * deriv (annularChebEval ρ c) ‖p‖ -
          (m : ℝ) ^ 2 * annularChebEval ρ c ‖p‖) *
        (‖p‖ ^ 2)⁻¹ * ((‖p‖ ^ m)⁻¹ * planarHarmonicY m j p) := by
  set g : ℝ → ℝ := annularChebEval ρ c
  have hg2 : ContDiff ℝ 2 g := contDiff_annularChebEval ρ c
  have hg1 : ContDiff ℝ 1 (deriv g) := (contDiff_annularChebEval ρ c (n := 2)).deriv'
  let C₁ : ℝ → ℝ := fun s ↦ g (Real.sqrt s) * (Real.sqrt s ^ m)⁻¹
  let C₂ : ℝ → ℝ := fun s ↦
    (Real.sqrt s * deriv g (Real.sqrt s) - (m : ℝ) * g (Real.sqrt s)) *
      (2⁻¹ * (Real.sqrt s ^ (m + 2))⁻¹)
  let G : ℂ → ℂ := fun w ↦ w ^ m * (C₁ (‖w‖ ^ 2) : ℂ)
  have hC₁_deriv : ∀ w : ℂ, w ≠ 0 → HasDerivAt C₁ (C₂ (‖w‖ ^ 2)) (‖w‖ ^ 2) := fun w hw ↦ by
    have hrw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set r := Real.sqrt (‖w‖ ^ 2)
    have hr : r ≠ 0 := by rw [show r = ‖w‖ from Real.sqrt_sq hrw.le]; exact hrw.ne'
    have hk : HasDerivAt (fun t : ℝ ↦ g t * (t ^ m)⁻¹)
        ((r * deriv g r - (m : ℝ) * g r) * (r ^ (m + 1))⁻¹) r :=
      ((hg2.contDiffAt.differentiableAt (by norm_num)).hasDerivAt.mul
        (hasDerivAt_inv_pow m hr)).congr_deriv (by rw [pow_succ]; field_simp [hr]; ring)
    exact (hk.comp (‖w‖ ^ 2) (Real.hasDerivAt_sqrt (pow_ne_zero 2 hrw.ne'))).congr_deriv
      (by dsimp only [C₂]; rw [show Real.sqrt (‖w‖ ^ 2) = r from rfl, pow_succ r (m + 1)]
          field_simp [hr])
  set z : ℂ := euclidToComplex p
  have hr_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hz : z ≠ 0 := fun hz0 ↦ hr_pos.ne' (by simpa [z, hz0] using (norm_euclidToComplex p).symm)
  have hrz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hC₁_smooth : ContDiffAt ℝ 2 C₁ (‖z‖ ^ 2) := by
    have hs : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hrz.ne'
    have hrt : Real.sqrt (‖z‖ ^ 2) ≠ 0 := by rw [Real.sqrt_sq hrz.le]; exact hrz.ne'
    exact (hg2.contDiffAt.comp _ (Real.contDiffAt_sqrt hs)).mul
      (((Real.contDiffAt_sqrt hs).pow m).inv (pow_ne_zero m hrt))
  have hG_smooth : ContDiffAt ℝ 2 G z := TauCeti.contDiffAt_pow_mul_ofReal_comp_norm_sq m hC₁_smooth
  have hdbar_ev : (fun w ↦ TauCeti.conjWirtingerDeriv G w 1) =ᶠ[𝓝 z]
      fun w ↦ w ^ (m + 1) * (C₂ (‖w‖ ^ 2) : ℂ) := by
    filter_upwards [compl_singleton_mem_nhds hz] with w hw
    rw [TauCeti.conjWirtingerDeriv_pow_mul_ofReal_comp_norm_sq_apply_one m (hC₁_deriv w hw)]; ring
  have hC₂_deriv : HasDerivAt C₂
      (((1 - (m : ℝ)) * deriv g ‖z‖ + ‖z‖ * deriv (deriv g) ‖z‖ -
          ((m : ℝ) + 2) * (‖z‖ * deriv g ‖z‖ - (m : ℝ) * g ‖z‖) * ‖z‖⁻¹) *
        (4⁻¹ * (‖z‖ ^ (m + 3))⁻¹)) (‖z‖ ^ 2) := by
    set r := Real.sqrt (‖z‖ ^ 2)
    have hr_eq : r = ‖z‖ := Real.sqrt_sq hrz.le
    have hr : r ≠ 0 := hr_eq ▸ hrz.ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ t * deriv g t - (m : ℝ) * g t)
        ((1 - (m : ℝ)) * deriv g r + r * deriv (deriv g) r) r :=
      (((hasDerivAt_id r).mul (hg1.contDiffAt.differentiableAt one_ne_zero).hasDerivAt).sub
        ((hg2.contDiffAt.differentiableAt (by norm_num)).hasDerivAt.const_mul
          (m : ℝ))).congr_deriv (by dsimp only [id]; ring)
    have hprod := hnum.mul ((hasDerivAt_inv_pow (m + 2) hr).const_mul (2⁻¹ : ℝ))
    refine (hprod.comp (‖z‖ ^ 2) (Real.hasDerivAt_sqrt (pow_ne_zero 2 hrz.ne'))).congr_deriv ?_
    change (((1 - (m : ℝ)) * deriv g r + r * deriv (deriv g) r) * (2⁻¹ * (r ^ (m + 2))⁻¹) +
      (r * deriv g r - (m : ℝ) * g r) * (2⁻¹ * (-((m + 2 : ℕ) : ℝ) * (r ^ (m + 3))⁻¹))) *
      (1 / (2 * r)) = _
    rw [hr_eq, Nat.cast_add, Nat.cast_ofNat, pow_succ ‖z‖ (m + 2), pow_succ ‖z‖ (m + 1)]
    field_simp [hrz.ne']; ring
  have hlapG : Δ G z = z ^ m * (((‖z‖ ^ 2 * deriv (deriv g) ‖z‖ + ‖z‖ * deriv g ‖z‖ -
      (m : ℝ) ^ 2 * g ‖z‖) * (‖z‖ ^ (m + 2))⁻¹ : ℝ) : ℂ) := by
    rw [← four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian hG_smooth,
      hdbar_ev.wirtingerDeriv_eq, wirtingerDeriv_pow_succ_mul_ofReal_comp_norm_sq m hC₂_deriv]
    dsimp only [C₂]; rw [Real.sqrt_sq hrz.le]
    have hsc : 4 * (((m : ℝ) + 1) * ((‖z‖ * deriv g ‖z‖ - (m : ℝ) * g ‖z‖) *
          (2⁻¹ * (‖z‖ ^ (m + 2))⁻¹)) +
        (((1 - (m : ℝ)) * deriv g ‖z‖ + ‖z‖ * deriv (deriv g) ‖z‖ -
          ((m : ℝ) + 2) * (‖z‖ * deriv g ‖z‖ - (m : ℝ) * g ‖z‖) * ‖z‖⁻¹) *
          (4⁻¹ * (‖z‖ ^ (m + 3))⁻¹)) * ‖z‖ ^ 2) =
        (‖z‖ ^ 2 * deriv (deriv g) ‖z‖ + ‖z‖ * deriv g ‖z‖ - (m : ℝ) ^ 2 * g ‖z‖) *
          (‖z‖ ^ (m + 2))⁻¹ := by
      rw [pow_succ ‖z‖ (m + 2)]; field_simp [hrz.ne']; ring
    rw [← Complex.ofReal_ofNat, ← mul_left_comm (z ^ m), ← Complex.ofReal_mul, hsc]
  let L : ℂ →L[ℝ] ℝ := if j = 0 then Complex.imCLM else Complex.reCLM
  have hclm : ∀ (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
      L ((euclidToComplex q) ^ m * (s : ℂ)) = planarHarmonicY m j q * s := fun q s ↦ by
    fin_cases j <;> simp [L, planarHarmonicY_apply_zero, planarHarmonicY_apply_one]
  have hfn : annularChebFourierMode2D ρ m j c = (L ∘ G) ∘ complexToEuclidLIE.symm := by
    ext q; simp only [Function.comp_apply, coe_complexToEuclidLIE_symm, G, C₁,
      norm_euclidToComplex, Real.sqrt_sq (norm_nonneg q), hclm, annularChebFourierMode2D_apply, g]
    ring
  rw [hfn,
    congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right complexToEuclidLIE.symm (L ∘ G)) p,
    Function.comp_apply, coe_complexToEuclidLIE_symm, hG_smooth.laplacian_CLM_comp_left,
    Function.comp_apply, hlapG]
  dsimp only [z]; rw [hclm, norm_euclidToComplex, pow_add]; field_simp [hr_pos.ne']

/-- Exact 2D PDE and Dirichlet boundary theorem (`ρ ≠ 1`) when `A_m u = (0, 0, (X² R f)ᵀ)ᵀ` and the
`4` Lanczos–tau overflow modes (`N ≤ i < N + 4`) vanish. -/
theorem laplacian_add_smul_annularChebFourierMode2D_eq {ρ : ℝ} (hρ : ρ ≠ 1) (lam : ℝ) (m : ℕ)
    (j : Fin 2) {N : ℕ} (u : Fin (N + 2) → ℝ) (f : Fin N → ℝ)
    (hsys : chebyshevFourierSystemMatrix ρ lam m N *ᵥ u = chebyshevFourierRHSVec ρ N f)
    (hoverflow : ∀ i, N ≤ i → i < N + 4 → chebyshevFourierResidualMode ρ lam m u f i = 0) :
    (∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = ρ ∨ ‖p‖ = 1 →
        annularChebFourierMode2D ρ m j u p = 0) ∧
      ∀ p : EuclideanSpace ℝ (Fin 2), p ≠ 0 →
        Δ (annularChebFourierMode2D ρ m j u) p + lam * annularChebFourierMode2D ρ m j u p =
          annularChebFourierMode2D ρ m j f p := by
  rcases (chebyshevFourierSystemMatrix_mulVec_eq_iff hρ lam m N u f).mp hsys with ⟨hbcρ, hbc1, hres⟩
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rcases hp with hp | hp
    · rw [annularChebFourierMode2D_apply, hp, hbcρ, zero_mul]
    · rw [annularChebFourierMode2D_apply, hp, hbc1, zero_mul]
  · have hr0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    have hrad : annularRadialResidual ρ lam m u f ‖p‖ = 0 := by
      rw [annularRadialResidual_eq_sum_gegenbauerPoly_two hρ]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      by_cases hiN : i < N
      · rw [hres i hiN, zero_mul]
      · rw [hoverflow i (not_lt.mp hiN) hi, zero_mul]
    rw [annularRadialResidual_apply] at hrad
    rw [laplacian_annularChebFourierMode2D ρ m j u hp, annularChebFourierMode2D_apply,
      annularChebFourierMode2D_apply]
    have hdiv : (‖p‖ ^ 2 * deriv (deriv (annularChebEval ρ u)) ‖p‖ +
          ‖p‖ * deriv (annularChebEval ρ u) ‖p‖ - (m : ℝ) ^ 2 * annularChebEval ρ u ‖p‖) *
        (‖p‖ ^ 2)⁻¹ + lam * annularChebEval ρ u ‖p‖ = annularChebEval ρ f ‖p‖ := by
      field_simp [hr0]; linarith
    calc _ = (((‖p‖ ^ 2 * deriv (deriv (annularChebEval ρ u)) ‖p‖ +
              ‖p‖ * deriv (annularChebEval ρ u) ‖p‖ - (m : ℝ) ^ 2 * annularChebEval ρ u ‖p‖) *
            (‖p‖ ^ 2)⁻¹ + lam * annularChebEval ρ u ‖p‖) *
          ((‖p‖ ^ m)⁻¹ * planarHarmonicY m j p)) := by ring
      _ = _ := by rw [hdiv]

/-- Concrete Helmholtz witness on `Ω_{1/2}` (`ρ = 1/2, lam = 1, m = 1, j = 1, N = 4`). -/
theorem chebyshevFourier_helmholtz_annulus_witness :
    let u : Fin 6 → ℝ := ![-3 / 128, -1 / 256, 3 / 128, 1 / 256, 0, 0]
    let f : Fin 4 → ℝ := ![189 / 128, 511 / 256, 3 / 128, 1 / 256]
    let u2D := annularChebFourierMode2D (1 / 2) 1 1 u
    let f2D := annularChebFourierMode2D (1 / 2) 1 1 f
    chebyshevFourierSystemMatrix (1 / 2) 1 1 4 *ᵥ u = chebyshevFourierRHSVec (1 / 2) 4 f ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = 1 / 2 ∨ ‖p‖ = 1 → u2D p = 0) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), 1 / 2 ≤ ‖p‖ → ‖p‖ ≤ 1 → Δ u2D p + u2D p = f2D p) ∧
      u2D !₂[3 / 4, 0] = -3 / 64 ∧ u2D !₂[3 / 4, 0] ≠ 0 := by
  intro u f u2D f2D
  have hT3 : T ℝ 3 = 4 * X ^ 3 - 3 * X := by
    have h := T_add_two ℝ 1; norm_num at h; rw [T_two] at h; exact h.trans (by ring)
  have hu_eq : annularChebEval (1 / 2) u = fun r ↦ r ^ 3 - 3 / 2 * r ^ 2 + 1 / 2 * r := by
    ext r; rw [annularChebEval_apply, Fin.sum_univ_six]
    change u 0 * (T ℝ 0).eval _ + u 1 * (T ℝ 1).eval _ + u 2 * (T ℝ 2).eval _ +
      u 3 * (T ℝ 3).eval _ + u 4 * (T ℝ 4).eval _ + u 5 * (T ℝ 5).eval _ = _
    rw [T_two, hT3]; simp [u, annularChebCoord_apply]; ring
  have hf_eq : annularChebEval (1 / 2) f = fun r ↦ r ^ 3 - 3 / 2 * r ^ 2 + 17 / 2 * r - 9 / 2 := by
    ext r; rw [annularChebEval_apply, Fin.sum_univ_four]
    change f 0 * (T ℝ 0).eval _ + f 1 * (T ℝ 1).eval _ + f 2 * (T ℝ 2).eval _ +
      f 3 * (T ℝ 3).eval _ = _
    rw [T_two, hT3]; simp [f, annularChebCoord_apply]; ring
  have hrad0 : ∀ r : ℝ, annularRadialResidual (1 / 2) 1 1 u f r = 0 := fun r ↦ by
    have hd1 : ∀ s : ℝ, deriv (annularChebEval (1 / 2) u) s = 3 * s ^ 2 - 3 * s + 1 / 2 := fun s ↦
      by rw [hu_eq]; exact (((((hasDerivAt_pow 3 s).sub
          ((hasDerivAt_pow 2 s).const_mul (3 / 2))).add
          ((hasDerivAt_id s).const_mul (1 / 2)))).congr_deriv (by ring)).deriv
    have hd2 : deriv (deriv (annularChebEval (1 / 2) u)) r = 6 * r - 3 := by
      rw [funext hd1]; exact (((((hasDerivAt_pow 2 r).const_mul 3).sub
        ((hasDerivAt_id r).const_mul 3)).add_const (1 / 2)).congr_deriv (by ring)).deriv
    rw [annularRadialResidual_apply, hd2, hd1 r, hu_eq, hf_eq]; ring
  have hmodes : ∀ i : Fin 8, chebyshevFourierResidualMode (1 / 2) 1 1 u f i.1 = 0 := by
    set res := chebyshevFourierResidualMode (1 / 2) 1 1 u f
    refine Fintype.linearIndependent_iff.mp (linearIndependent_gegenbauerPoly_two 8)
      (fun i : Fin 8 ↦ res i.1) (Polynomial.funext fun x ↦ ?_)
    have hx := hrad0 ((1 - 1 / 2) / 2 * x + (1 + 1 / 2) / 2)
    rw [annularRadialResidual_eq_sum_gegenbauerPoly_two (by norm_num : (1 / 2 : ℝ) ≠ 1),
      annularChebCoord_inv (by norm_num : (1 / 2 : ℝ) ≠ 1), ← Fin.sum_univ_eq_sum_range] at hx
    have hsum := map_sum (evalRingHom x)
      (fun i : Fin 8 ↦ res i.1 • gegenbauerPoly ℝ 2 i.1) Finset.univ
    simp only [coe_evalRingHom, eval_smul, smul_eq_mul] at hsum; rw [hsum, eval_zero]; exact hx
  have hsys : chebyshevFourierSystemMatrix (1 / 2) 1 1 4 *ᵥ u =
      chebyshevFourierRHSVec (1 / 2) 4 f :=
    (chebyshevFourierSystemMatrix_mulVec_eq_iff (by norm_num) 1 1 4 u f).mpr
      ⟨by rw [hu_eq]; norm_num, by rw [hu_eq]; norm_num, fun i hi ↦ hmodes ⟨i, by omega⟩⟩
  rcases laplacian_add_smul_annularChebFourierMode2D_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) 1 1 1 u f
      hsys (fun i _ hi ↦ hmodes ⟨i, hi⟩) with ⟨hbc, hpde⟩
  have hval : u2D !₂[3 / 4, 0] = -3 / 64 := by
    have hn : ‖(!₂[3 / 4, 0] : EuclideanSpace ℝ (Fin 2))‖ = 3 / 4 := by
      rw [← norm_euclidToComplex, euclidToComplex_vec2_zero, Complex.norm_real]; norm_num
    rw [show u2D = annularChebFourierMode2D (1 / 2) 1 1 u from rfl, annularChebFourierMode2D_apply,
      hn, planarHarmonicY_one_vec2_zero, hu_eq]; norm_num
  refine ⟨hsys, hbc, fun p hp1 _ ↦ ?_, hval, by rw [hval]; norm_num⟩
  have h := hpde p (norm_ne_zero_iff.mp (by linarith)); rwa [one_mul] at h

end Papers.arxiv_2310_07541
