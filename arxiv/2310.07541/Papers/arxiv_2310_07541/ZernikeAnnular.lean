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

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.Jacobi
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2310_07541.PlanarHarmonic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Generalised Zernike Annular Polynomials and Sparse Spectral Solvers on Annuli

Formalization of generalised Zernike annular polynomials, orthogonality, sparse connection,
Laplacian, and Jacobi multiplication matrices, even-mode QR synthesis, and sparse Helmholtz and
Clenshaw non-constant coefficient solvers on annuli from
`annulus-ops.tex` (`arXiv:2310.07541v2`, Sections 4 and 5) under
standard Lean axioms.

## Main declarations

* Generalised Zernike annular basis and 2D orthogonality (`def:2Dannuli`, lines 890–910):
  `zernikeAnnularMode`, `IsAdmissibleZernikeIndex`, `zernikeAnnularPoly`,
  `weightedZernikeAnnularOne`, `zernikeAnnularMvPoly`, `eval_zernikeAnnularMvPoly`,
  `totalDegree_zernikeAnnularMvPoly_le`, `annularDomain`, `annularInner`,
  `annularInner_zernikeAnnularMode_eq`, `annularInner_zernikeAnnularPoly_eq_zero`,
  `annularInner_zernikeAnnularMode_self_pos`.
* Sparse lowering and Laplacian matrices (`prop:2d-low`, `prop:2d-lap`, `prop:2d-Lap`, lines
  938–1060): `zernikeWeightedLoweringMatrix`, `isBanded_zernikeWeightedLoweringMatrix`,
  `weightedZernikeAnnularOne_eq_sum`, `zernikeUnweightedLoweringMatrix`,
  `isBanded_zernikeUnweightedLoweringMatrix`, `zernikeAnnularMode_eq_sum_unweightedLowering`,
  `zernikeUnweightedLaplacianMatrix`, `isBanded_zernikeUnweightedLaplacianMatrix`,
  `laplacian_zernikeAnnularMode`, `zernikeWeightedLaplacianMatrix`,
  `isBanded_zernikeWeightedLaplacianMatrix`, `laplacian_weightedZernikeAnnularOne`.
* Even-mode QR synthesis and coordinate Jacobi matrices (`sec:zernike-analysis-synthesis`,
  `prop:jacobi-matrix-r2`, `prop:jacobi-matrix-x-y`, lines 1062–1193):
  `zernikeAnnularMode_even_qr_synthesis`, `zernikeR2JacobiMatrix`,
  `isBanded_zernikeR2JacobiMatrix`, `norm_sq_mul_zernikeAnnularMode`,
  `coord_zero_mul_zernikeAnnularMode_succ`, `coord_one_mul_zernikeAnnularMode_succ_one`,
  `coord_one_mul_zernikeAnnularMode_succ_zero`, `coord_zero_mul_zernikeAnnularMode_zero_one`,
  `coord_one_mul_zernikeAnnularMode_zero_one`.
* Sparse Zernike annular Helmholtz solver and Clenshaw NCC operator (`alg:2d-annuli`, `rem:ncc`,
  `eq:ncc1`, lines 1464–1515): `zernikeHelmholtzMatrix`, `isSymm_zernikeHelmholtzMatrix`,
  `isBanded_zernikeHelmholtzMatrix_zero`, `isBanded_zernikeHelmholtzMatrix`,
  `neg_zernikeHelmholtzMatrix_posDef`, `isUnit_zernikeHelmholtzMatrix`,
  `zernikeHelmholtz_galerkin_iff`, `scaledChebyshevT`, `zernikeNCCMatrix`,
  `isBanded_zernikeNCCMatrix`, `sum_scaledChebyshevT_mul_zernikeAnnularMode`,
  `zernikeNCCClenshaw`, `zernikeNCCClenshaw_eq`, `zernikeHelmholtz_witness`.

## Source correspondence

`annulus-ops.tex` (`arXiv:2310.07541v2`): `eq:annulus-weight` (line
228), `def:2Dannuli` and 2D annular orthogonality (lines 890–910), `prop:2d-low` (lines 959–964),
`prop:2d-lap` (lines 1004–1010), `prop:2d-Lap` (lines 1033–1038), `sec:zernike-analysis-synthesis`
(lines 1062–1092), `prop:jacobi-matrix-r2` (lines 1126–1133), `prop:jacobi-matrix-x-y` (lines
1148–1160), `alg:2d-annuli` (lines 1468–1483), `rem:ncc` / `eq:ncc1` (lines 1505–1514).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_07541

open Finset MeasureTheory Polynomial Real
open Set (Icc uIcc uIcc_of_le Icc_prod_Icc EqOn)
open Matrix (of of_apply transpose_apply mulVec add_mulVec smul_mulVec mulVec_mulVec
  dotProduct_mulVec vecMul_transpose conjTranspose_apply PosDef IsBanded mul_nonsing_inv
  isUnit_iff_isUnit_det one_mulVec mulVec_injective_of_isUnit mulVec_zero)
open intervalIntegral (mul_integral_comp_mul_left integral_deriv_smul_comp_of_deriv_nonpos
  integral_symm integral_of_le integral_congr integral_comp_neg)
open scoped InnerProductSpace Laplacian Matrix Nat Polynomial Real

local notation "sPoly" => semiclassicalJacobiPoly
local notation "sConn" => semiclassicalConnectionMatrix
local notation "sDiff" => semiclassicalDiffMatrix
local notation "sDiffP" => semiclassicalDiffPoly
local notation "Euclid2" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 4.0: Generalised Zernike Annular Polynomials -/
/-- Radial mode `k`-th generalised Zernike annular polynomial `Z_{m+2k,m,j}^{\rho,(a,b)}(p)`. -/
def zernikeAnnularMode (ρ a b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planarHarmonicY m j p *
    (semiclassicalJacobiPoly (1 - ρ ^ 2)⁻¹ a b m k).eval (annularTauEuclid ρ p)
theorem zernikeAnnularMode_def (ρ a b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) :
    zernikeAnnularMode ρ a b m j k = fun p ↦ planarHarmonicY m j p *
      (semiclassicalJacobiPoly (1 - ρ ^ 2)⁻¹ a b m k).eval (annularTauEuclid ρ p) := by rfl
@[simp, grind =] theorem zernikeAnnularMode_apply (ρ a b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) : zernikeAnnularMode ρ a b m j k p = planarHarmonicY m j p *
      (semiclassicalJacobiPoly (1 - ρ ^ 2)⁻¹ a b m k).eval (annularTauEuclid ρ p) := by rfl
local notation "zMode" => zernikeAnnularMode
/-- Admissible total-degree, angular-mode, and branch indices `(n, m, j)` for `Z_{n,m,j}`. -/
def IsAdmissibleZernikeIndex (n m : ℕ) (j : Fin 2) : Prop := m ≤ n ∧ Even (n - m) ∧ (m = 0 → j = 1)
@[simp, grind =] theorem isAdmissibleZernikeIndex_iff (n m : ℕ) (j : Fin 2) :
    IsAdmissibleZernikeIndex n m j ↔ m ≤ n ∧ Even (n - m) ∧ (m = 0 → j = 1) := by rfl
/-- Total-degree generalised Zernike annular polynomial `Z_{n,m,j}^{\rho,(a,b)}`. -/
def zernikeAnnularPoly (ρ a b : ℝ) (n m : ℕ) (j : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  zernikeAnnularMode ρ a b m j ((n - m) / 2) p
theorem zernikeAnnularPoly_def (ρ a b : ℝ) (n m : ℕ) (j : Fin 2) :
    zernikeAnnularPoly ρ a b n m j = fun p ↦ zernikeAnnularMode ρ a b m j ((n - m) / 2) p := by rfl
@[simp, grind =] theorem zernikeAnnularPoly_apply (ρ a b : ℝ) (n m : ℕ) (j : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    zernikeAnnularPoly ρ a b n m j p = zernikeAnnularMode ρ a b m j ((n - m) / 2) p := by rfl
@[simp] theorem zernikeAnnularPoly_add_two_mul (ρ a b : ℝ) (m k : ℕ) (j : Fin 2) :
    zernikeAnnularPoly ρ a b (m + 2 * k) m j = zernikeAnnularMode ρ a b m j k := by
  ext p; rw [zernikeAnnularPoly_apply, Nat.add_sub_cancel_left, Nat.mul_div_right k (by decide)]
/-- Weighted `(1, 1)` generalised Zernike annular basis function `W_{m+2k,m,j}^{\rho,(1,1)}(p)`. -/
def weightedZernikeAnnularOne (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - ‖p‖ ^ 2) * (‖p‖ ^ 2 - ρ ^ 2) * zernikeAnnularMode ρ 1 1 m j k p
@[simp, grind =] theorem weightedZernikeAnnularOne_apply (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) : weightedZernikeAnnularOne ρ m j k p =
      (1 - ‖p‖ ^ 2) * (‖p‖ ^ 2 - ρ ^ 2) * zernikeAnnularMode ρ 1 1 m j k p := by rfl
local notation "wOne" => weightedZernikeAnnularOne
/-- Exact vanishing of `weightedZernikeAnnularOne` on the inner circle `‖p‖ = ρ`. -/
theorem weightedZernikeAnnularOne_eq_zero_of_norm_eq_inner (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = ρ) :
    weightedZernikeAnnularOne ρ m j k p = 0 := by simp [hp]
/-- Exact vanishing of `weightedZernikeAnnularOne` on the outer unit circle `‖p‖ = 1`. -/
theorem weightedZernikeAnnularOne_eq_zero_of_norm_eq_one (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = 1) :
    weightedZernikeAnnularOne ρ m j k p = 0 := by simp [hp]
/-- Formal `MvPolynomial (Fin 2) ℝ` lift of `zernikeAnnularMode` in Cartesian coordinates. -/
def zernikeAnnularMvPoly (ρ a b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) : MvPolynomial (Fin 2) ℝ :=
  planarHarmonicMvPoly m j * eval₂ MvPolynomial.C
    (MvPolynomial.C (1 - ρ ^ 2)⁻¹ * (1 - MvPolynomial.normSq (Fin 2) ℝ))
    (semiclassicalJacobiPoly (1 - ρ ^ 2)⁻¹ a b m k)
theorem zernikeAnnularMvPoly_def (ρ a b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) :
    zernikeAnnularMvPoly ρ a b m j k = planarHarmonicMvPoly m j * eval₂ MvPolynomial.C
      (MvPolynomial.C (1 - ρ ^ 2)⁻¹ * (1 - MvPolynomial.normSq (Fin 2) ℝ))
      (semiclassicalJacobiPoly (1 - ρ ^ 2)⁻¹ a b m k) := by rfl
/-- Evaluating `zernikeAnnularMvPoly` at `p` yields `zernikeAnnularMode`. -/
@[simp] theorem eval_zernikeAnnularMvPoly (ρ a b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval p (zernikeAnnularMvPoly ρ a b m j k) = zernikeAnnularMode ρ a b m j k p := by
  rw [zernikeAnnularMvPoly_def, zernikeAnnularMode_apply, MvPolynomial.eval_mul,
    eval_planarHarmonicMvPoly, hom_eval₂ _ MvPolynomial.C (MvPolynomial.eval p),
    show (MvPolynomial.eval p).comp MvPolynomial.C = RingHom.id ℝ by ext; simp, eval₂_id]; congr 2
  simp only [map_mul, map_sub, map_one, MvPolynomial.eval_C, MvPolynomial.eval_normSq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, annularTauEuclid_apply, div_eq_mul_inv,
    mul_comm]
private lemma totalDegree_le_of_isHomogeneous {p : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) : p.totalDegree ≤ d := Finset.sup_le fun _ hs ↦ by
  simpa [Finsupp.weight_apply, Finsupp.sum] using (hp (MvPolynomial.mem_support_iff.mp hs)).le
/-- Total-degree bound `totalDegree (zernikeAnnularMvPoly ρ a b m j k) ≤ m + 2 * k`. -/
theorem totalDegree_zernikeAnnularMvPoly_le (ρ a b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) :
    (zernikeAnnularMvPoly ρ a b m j k).totalDegree ≤ m + 2 * k := by
  rw [zernikeAnnularMvPoly_def]; set P := sPoly (1 - ρ ^ 2)⁻¹ a b m k
  set q := MvPolynomial.C (1 - ρ ^ 2)⁻¹ * (1 - MvPolynomial.normSq (Fin 2) ℝ)
  have hq : q.totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (by simp) (totalDegree_le_of_isHomogeneous (MvPolynomial.isHomogeneous_normSq _ _))))
  have h2 : (eval₂ MvPolynomial.C q P).totalDegree ≤ 2 * P.natDegree := by
    rw [eval₂_eq_sum_range]; refine MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ ?_
    have hi_le := Nat.lt_succ_iff.mp (mem_range.mp hi)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow q i).trans ((Nat.mul_le_mul_left i hq).trans (by omega))
  have h3 : P.natDegree ≤ k := natDegree_semiclassicalJacobiPoly_le (1 - ρ ^ 2)⁻¹ a b m k
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add (totalDegree_le_of_isHomogeneous (isHomogeneous_planarHarmonicMvPoly m j))
      (h2.trans (by omega)))
/-- Smoothness of `zernikeAnnularMode ρ a b m j k` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_zernikeAnnularMode (ρ a b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (zernikeAnnularMode ρ a b m j k) := by
  rw [show zMode ρ a b m j k = fun p : Euclid2 ↦ MvPolynomial.eval p (zernikeAnnularMvPoly ρ a b m
    j k) from funext fun p ↦ (eval_zernikeAnnularMvPoly ρ a b m j k p).symm]
  exact (AnalyticOnNhd.eval_continuousLinearMap (EuclideanSpace.equiv (Fin 2)
    ℝ).toContinuousLinearMap (zernikeAnnularMvPoly ρ a b m j k)).contDiff
/-- Smoothness of `weightedZernikeAnnularOne ρ m j k` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_weightedZernikeAnnularOne (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (weightedZernikeAnnularOne ρ m j k) :=
  ((contDiff_const.sub (contDiff_norm_sq ℝ)).mul ((contDiff_norm_sq ℝ).sub contDiff_const)).mul
    (contDiff_zernikeAnnularMode ρ 1 1 m j k)
/-! ### Section 4.1: 2D Annular Orthogonality and Exact Positive Norms (Proposition 4.2) -/
/-- The closed 2D annulus `Ω_ρ = {p ∈ ℝ² | ρ ≤ ‖p‖ ≤ 1}`. -/
def annularDomain (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 1}
@[simp, grind =] theorem mem_annularDomain_iff (ρ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ annularDomain ρ ↔ ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 1 := by rfl
/-- The weighted `L²` annular inner product `⟨f, g⟩_{ρ,(a,b)}` on `Ω_ρ`. -/
def annularInner (ρ a b : ℝ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ p in annularDomain ρ, f p * g p * (1 - ‖p‖ ^ 2) ^ a * (‖p‖ ^ 2 - ρ ^ 2) ^ b
theorem annularInner_def (ρ a b : ℝ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ) : annularInner ρ a b f g =
    ∫ p in annularDomain ρ, f p * g p * (1 - ‖p‖ ^ 2) ^ a * (‖p‖ ^ 2 - ρ ^ 2) ^ b := by rfl
private lemma one_lt_inv_one_sub_sq {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) : 1 < (1 - ρ ^ 2)⁻¹ :=
  (one_lt_inv₀ (by nlinarith)).mpr (by nlinarith [sq_pos_of_pos hρ₀])
private lemma integral_angular_fourier_eq (m ω : ℕ) (j l : Fin 2)
    (hmj : ¬ (m = 0 ∧ j = 0)) (hωl : ¬ (ω = 0 ∧ l = 0)) :
    ∫ θ in -π..π, (if j = 0 then sin (m * θ) else cos (m * θ)) *
        (if l = 0 then sin (ω * θ) else cos (ω * θ)) =
      if (m, j) = (ω, l) then (if m = 0 then 2 * π else π) else 0 := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-π) π :=
    hf.intervalIntegrable _ _
  have hcos (k : ℤ) : ∫ θ in -π..π, cos (k * θ) = if k = 0 then 2 * π else 0 := by
    split_ifs with hk; · subst hk; simp; ring
    have hc := mul_integral_comp_mul_left (f := cos) (a := -π) (b := π) (k : ℝ)
    rw [integral_cos, mul_neg, sin_neg, sub_neg_eq_add, sin_int_mul_pi, add_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left (Int.cast_ne_zero.mpr hk)
  have h_sc (a b : ℕ) : ∫ θ in -π..π, sin (a * θ) * cos (b * θ) = 0 := by
    have hneg := integral_comp_neg (f := fun θ ↦ sin (a * θ) * cos (b * θ)) (a := -π) (b := π)
    simp only [mul_neg, sin_neg, cos_neg, neg_mul, neg_neg, intervalIntegral.integral_neg] at hneg
    linarith
  have hprod (s : ℝ) (g : ℝ → ℝ) (hg : ∀ θ, g θ = (1 / 2) *
      (cos (((m : ℤ) - ω : ℤ) * θ) + s * cos (((m : ℤ) + ω : ℤ) * θ))) :
      ∫ θ in -π..π, g θ = (1 / 2) * ((if (m : ℤ) - ω = 0 then 2 * π else 0) +
        s * (if (m : ℤ) + ω = 0 then 2 * π else 0)) := by
    rw [funext hg, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hi (by fun_prop)) (hi (by fun_prop)), intervalIntegral.integral_const_mul, hcos, hcos]
  fin_cases j <;> fin_cases l <;> dsimp only
  · have hm0 : m ≠ 0 := fun h ↦ hmj ⟨h, rfl⟩; have hω0 : ω ≠ 0 := fun h ↦ hωl ⟨h, rfl⟩
    simp only [Fin.zero_eta, ↓reduceIte, Prod.mk.injEq, and_true]; rw [hprod (-1) _ (fun θ ↦ by
      push_cast; rw [sub_mul, add_mul]; linarith [two_mul_sin_mul_sin (m * θ) (ω * θ)])]
    split_ifs <;> first | omega | ring
  · simpa using h_sc m ω
  · simp only [show (⟨1, by decide⟩ : Fin 2) ≠ 0 by decide, ↓reduceIte]
    simpa [mul_comm] using h_sc ω m
  · simp only [show (⟨1, by decide⟩ : Fin 2) ≠ 0 by decide, ↓reduceIte, Prod.mk.injEq, and_true]
    rw [hprod 1 _ (fun θ ↦ by
      push_cast; rw [sub_mul, add_mul]; linarith [two_mul_cos_mul_cos (m * θ) (ω * θ)])]
    split_ifs <;> first | omega | ring
private lemma radial_tau_integral_eq {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (ha : -1 < a)
    (hb : -1 < b) (m k l : ℕ) : ∫ r in ρ..1, r * ((1 - r ^ 2) ^ a * (r ^ 2 - ρ ^ 2) ^ b *
      (r ^ m * r ^ m * ((sPoly (1 - ρ ^ 2)⁻¹ a b m k).eval ((1 - r ^ 2) / (1 - ρ ^ 2)) *
        (sPoly (1 - ρ ^ 2)⁻¹ a b m l).eval ((1 - r ^ 2) / (1 - ρ ^ 2))))) =
      (1 / 2 : ℝ) * (1 - ρ ^ 2) ^ (a + b + (m : ℝ) + 1) * (if k = l then 1 else 0) := by
  set t : ℝ := (1 - ρ ^ 2)⁻¹; set P := sPoly t a b m; set e : ℝ := a + b + (m : ℝ) + 1
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have ht : 1 < t := one_lt_inv_one_sub_sq hρ₀ hρ₁
  let psi : ℝ → ℝ := fun r ↦ (1 - r ^ 2) / (1 - ρ ^ 2); let psi' : ℝ → ℝ := fun r ↦ -2 * t * r
  let g : ℝ → ℝ := fun τ ↦ semiclassicalJacobiWeight t a b (m : ℝ) τ * ((P k).eval τ * (P l).eval τ)
  have hsub := integral_deriv_smul_comp_of_deriv_nonpos (f := psi) (f' := psi') (g := g)
    (by fun_prop) (fun r _ ↦ ((((hasDerivAt_pow 2 r).const_sub 1).mul_const t).congr_deriv
      (by dsimp [psi']; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [psi, t, div_eq_mul_inv])) fun r hr ↦ by
      rw [min_eq_left hρ₁.le] at hr; dsimp only [psi']; nlinarith [ht, hr.1]
  rw [show psi ρ = 1 by simp [psi, div_self h1ρ.ne'], show psi 1 = 0 by simp [psi],
    integral_symm (0 : ℝ) 1] at hsub
  have hg_eq : ∫ τ in (0 : ℝ)..1, g τ = if k = l then 1 else 0 := by
    rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hortho := (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb (m : ℝ)).polyInner_eq k l
    rw [polyInner_def, integral_semiclassicalJacobiMeasure ht.le] at hortho
    exact (setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by simp only [g, P]; ring).trans hortho
  have hr (x y p : ℝ) (hx : 0 ≤ x) (hy : y = x * t) : y ^ p = x ^ p * (1 - ρ ^ 2) ^ (-p) := by
    rw [hy]; dsimp [t]; rw [mul_rpow hx (inv_nonneg.mpr h1ρ.le), inv_rpow h1ρ.le, ← rpow_neg h1ρ.le]
  have hpow : (1 - ρ ^ 2) ^ e * (t * (1 - ρ ^ 2) ^ (-a) * (1 - ρ ^ 2) ^ (-b) *
      (1 - ρ ^ 2) ^ (-(m : ℝ))) = 1 := by
    dsimp only [t, e]; rw [← rpow_neg_one, ← rpow_add h1ρ, ← rpow_add h1ρ, ← rpow_add h1ρ,
      ← rpow_add h1ρ, show a + b + (m : ℝ) + 1 + (-1 + -a + -b + -(m : ℝ)) = 0 by ring, rpow_zero]
  rw [integral_congr fun s hs ↦ show s * ((1 - s ^ 2) ^ a * (s ^ 2 - ρ ^ 2) ^ b *
      (s ^ m * s ^ m * ((P k).eval (psi s) * (P l).eval (psi s)))) =
      ((1 / 2 : ℝ) * (1 - ρ ^ 2) ^ e) * -(psi' s • g (psi s)) by
    rw [uIcc_of_le hρ₁.le] at hs; dsimp only [g, psi', smul_eq_mul]
    rw [semiclassicalJacobiWeight_apply, hr (1 - s ^ 2) (psi s) a (by nlinarith [hs.1, hs.2, hρ₀])
        (by simp [psi, t, div_eq_mul_inv]), hr (s ^ 2 - ρ ^ 2) (1 - psi s) b
        (by nlinarith [hs.1, hρ₀]) (by dsimp [psi, t]; field_simp [h1ρ.ne']; ring),
        hr (s ^ 2) (t - psi s) (m : ℝ) (sq_nonneg s)
        (by dsimp [psi, t]; field_simp [h1ρ.ne']; ring), rpow_natCast, ← pow_mul, two_mul, pow_add]
    linear_combination s * ((1 - s ^ 2) ^ a * (s ^ 2 - ρ ^ 2) ^ b *
      (s ^ m * s ^ m * ((P k).eval (psi s) * (P l).eval (psi s)))) * hpow.symm,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
    show (fun x ↦ psi' x • g (psi x)) = fun x ↦ psi' x • (g ∘ psi) x from rfl, hsub, neg_neg, hg_eq]
/-- Exact `L²` inner product formula for generalised Zernike annular modes on `Ω_ρ`. -/
theorem annularInner_zernikeAnnularMode_eq {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (ha : -1 < a)
    (hb : -1 < b) (m ω : ℕ) (j s : Fin 2) (hmj : ¬ (m = 0 ∧ j = 0)) (hωs : ¬ (ω = 0 ∧ s = 0))
    (k l : ℕ) : annularInner ρ a b (zernikeAnnularMode ρ a b m j k)
      (zernikeAnnularMode ρ a b ω s l) = if (m, j, k) = (ω, s, l) then
        (if m = 0 then Real.pi else Real.pi / 2) * (1 - ρ ^ 2) ^ (a + b + (m : ℝ) + 1) else 0 := by
  set Z := zMode ρ a b; let Q := sPoly (1 - ρ ^ 2)⁻¹ a b
  let fC : ℂ → ℝ := fun z ↦ Z m j k (complexToEuclid z) * Z ω s l (complexToEuclid z) *
    (1 - ‖z‖ ^ 2) ^ a * (‖z‖ ^ 2 - ρ ^ 2) ^ b
  have hmap := complexToEuclidLIE.measurePreserving.setIntegral_preimage_emb
    complexToEuclidLIE.toHomeomorph.measurableEmbedding
    (fun p ↦ Z m j k p * Z ω s l p * (1 - ‖p‖ ^ 2) ^ a * (‖p‖ ^ 2 - ρ ^ 2) ^ b) (annularDomain ρ)
  rw [show complexToEuclidLIE ⁻¹' annularDomain ρ = {z : ℂ | ρ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1} by
    ext z; simp [annularDomain]] at hmap
  simp only [coe_complexToEuclidLIE, norm_complexToEuclid] at hmap
  rw [annularInner_def, ← hmap, ← Complex.integral_comp_polarCoord_symm_Icc fC 0 hρ₀.le]
  simp_rw [TauCeti.add_polarCoord_symm_eq_circleMap]
  rw [(Icc_prod_Icc ρ 1 (-π) π).symm, Measure.volume_eq_prod]
  let gR : ℝ → ℝ := fun r ↦ r * ((1 - r ^ 2) ^ a * (r ^ 2 - ρ ^ 2) ^ b * (r ^ m * r ^ ω *
    ((Q m k).eval ((1 - r ^ 2) / (1 - ρ ^ 2)) * (Q ω l).eval ((1 - r ^ 2) / (1 - ρ ^ 2)))))
  let gΘ : ℝ → ℝ := fun θ ↦ (if j = 0 then sin (m * θ) else cos (m * θ)) *
    (if s = 0 then sin (ω * θ) else cos (ω * θ))
  have hcongr : EqOn (fun p : ℝ × ℝ ↦ p.1 • fC (circleMap 0 p.1 p.2)) (fun p ↦ gR p.1 * gΘ p.2)
      (Icc ρ 1 ×ˢ Icc (-π) π) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩; let v : Euclid2 := !₂[r * cos θ, r * sin θ]
    have hcirc : complexToEuclid (circleMap 0 r θ) = v := by ext i; fin_cases i <;>
      simp [v, circleMap, complexToEuclid_apply_zero, complexToEuclid_apply_one]
    have hnormθ : ‖circleMap 0 r θ‖ = r := by simp [abs_of_nonneg (hρ₀.le.trans hr.1)]
    have htau : annularTauEuclid ρ v = (1 - r ^ 2) / (1 - ρ ^ 2) := by
      rw [← hcirc, annularTauEuclid_complexToEuclid, annularTau_apply, hnormθ]
    have hY (n : ℕ) (s' : Fin 2) :
        planarHarmonicY n s' v = r ^ n * (if s' = 0 then sin (n * θ) else cos (n * θ)) := by
      fin_cases s' <;> [simpa [v] using planarHarmonicY_zero_polar n r θ;
        simpa [v] using planarHarmonicY_one_polar n r θ]
    dsimp only [fC, gR, gΘ, Z, Q, smul_eq_mul]; rw [zernikeAnnularMode_apply,
      zernikeAnnularMode_apply, hcirc, htau, hY m j, hY ω s, hnormθ]; ring
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hcongr,
    setIntegral_prod_mul gR gΘ (Icc ρ 1) (Icc (-π) π), show (∫ θ in Icc (-π) π, gΘ θ) =
      if (m, j) = (ω, s) then (if m = 0 then 2 * π else π) else 0 by
      rw [integral_Icc_eq_integral_Ioc, ← integral_of_le (by linarith [pi_pos] : -π ≤ π)]
      exact integral_angular_fourier_eq m ω j s hmj hωs]
  by_cases hmj_eq : (m, j) = (ω, s)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmj_eq; simp only [↓reduceIte, Prod.mk.injEq, true_and]
    rw [integral_Icc_eq_integral_Ioc, ← integral_of_le hρ₁.le,
      radial_tau_integral_eq hρ₀ hρ₁ ha hb m k l]; split_ifs <;> ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmj_eq, mul_zero, ite_eq_right_iff.mpr
      fun h ↦ absurd (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1) hmj_eq]
/-- 2D annular orthogonality of generalised Zernike annular polynomials for distinct triples. -/
theorem annularInner_zernikeAnnularPoly_eq_zero {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) {n m ν ω : ℕ} {j s : Fin 2} (hn : IsAdmissibleZernikeIndex n m j)
    (hν : IsAdmissibleZernikeIndex ν ω s) (hne : (n, m, j) ≠ (ν, ω, s)) :
    annularInner ρ a b (zernikeAnnularPoly ρ a b n m j) (zernikeAnnularPoly ρ a b ν ω s) = 0 := by
  rw [zernikeAnnularPoly_def, zernikeAnnularPoly_def,
    annularInner_zernikeAnnularMode_eq hρ₀ hρ₁ ha hb m ω j s
      (fun ⟨hm0, hj0⟩ ↦ absurd (hj0.symm.trans (hn.2.2 hm0)) (by decide))
      (fun ⟨hω0, hs0⟩ ↦ absurd (hs0.symm.trans (hν.2.2 hω0)) (by decide))]
  refine ite_eq_right_iff.mpr fun heq ↦ False.elim (hne ?_)
  obtain ⟨rfl, h2⟩ := Prod.mk.inj heq; obtain ⟨rfl, hdiv⟩ := Prod.mk.inj h2
  obtain ⟨k₁, hk₁⟩ := hn.2.1; obtain ⟨k₂, hk₂⟩ := hν.2.1
  exact Prod.ext (by have := hn.1; have := hν.1; omega) rfl
/-- Exact squared `L²` norm of `zernikeAnnularMode ρ a b m j k` on `Ω_ρ`. -/
theorem annularInner_zernikeAnnularMode_self_eq {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (m : ℕ) (j : Fin 2) (hmj : ¬ (m = 0 ∧ j = 0)) (k : ℕ) :
    annularInner ρ a b (zernikeAnnularMode ρ a b m j k) (zernikeAnnularMode ρ a b m j k) =
      (if m = 0 then Real.pi else Real.pi / 2) * (1 - ρ ^ 2) ^ (a + b + (m : ℝ) + 1) := by
  rw [annularInner_zernikeAnnularMode_eq hρ₀ hρ₁ ha hb m m j j hmj hmj k k]; simp
/-- Strict positivity of the squared `L²` norm of `zernikeAnnularMode` for `(m, j) ≠ (0, 0)`. -/
theorem annularInner_zernikeAnnularMode_self_pos {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (m : ℕ) (j : Fin 2) (hmj : ¬ (m = 0 ∧ j = 0)) (k : ℕ) :
    0 < annularInner ρ a b (zernikeAnnularMode ρ a b m j k) (zernikeAnnularMode ρ a b m j k) := by
  rw [annularInner_zernikeAnnularMode_self_eq hρ₀ hρ₁ ha hb m j hmj k]
  exact mul_pos (by split_ifs <;> linarith [pi_pos]) (rpow_pos_of_pos (by nlinarith) _)
/-! ### Section 4.1b: Connection and Differentiation Matrices (Propositions 4.3, 4.5, 4.6) -/
/-- Weighted `(1, 1)` lowering matrix expanding `weightedZernikeAnnularOne` in `(1, 1)` modes. -/
def zernikeWeightedLoweringMatrix (ρ : ℝ) (m i k : ℕ) : ℝ := ∑ l ∈ range (k + 3),
  semiclassicalConnectionMatrix false false false (1 - ρ ^ 2)⁻¹ 1 1 m 0 0 m i l *
    semiclassicalConnectionMatrix true true false (1 - ρ ^ 2)⁻¹ 0 0 m 1 1 m l k
@[simp, grind =] theorem zernikeWeightedLoweringMatrix_apply (ρ : ℝ) (m i k : ℕ) :
    zernikeWeightedLoweringMatrix ρ m i k = ∑ l ∈ range (k + 3),
      semiclassicalConnectionMatrix false false false (1 - ρ ^ 2)⁻¹ 1 1 m 0 0 m i l *
        semiclassicalConnectionMatrix true true false (1 - ρ ^ 2)⁻¹ 0 0 m 1 1 m l k := by rfl
local notation "zWLow" => zernikeWeightedLoweringMatrix
private lemma conn_one_one_zero_zero_eq_zero {t : ℝ} (ht : 1 < t) (m a b : ℕ)
    (h : b < a ∨ a + 2 < b) : sConn false false false t 1 1 m 0 0 m a b = 0 := by
  rcases h with hlt | hgt
  · exact semiclassicalConnectionMatrix_eq_zero_of_lt ht (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hlt
  · simpa using semiclassicalConnectionMatrix_eq_zero_of_add_lt ht (a := 0) (b := 0)
      (by norm_num) (by norm_num) (m : ℝ) 1 1 0 (i := a) (j := b) (by omega)
private lemma zernikeWeightedLoweringMatrix_eq_sum_range {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (m i k N : ℕ) (hN : k + 3 ≤ N) : zWLow ρ m i k = ∑ l ∈ range N, sConn false false false
      (1 - ρ ^ 2)⁻¹ 1 1 m 0 0 m i l * sConn false false false (1 - ρ ^ 2)⁻¹ 1 1 m 0 0 m k l := by
  rw [zernikeWeightedLoweringMatrix_apply]
  simp_rw [semiclassicalConnectionMatrix_true_true_false_eq]
  exact sum_subset (range_mono hN) fun l _ hl ↦ by rw [conn_one_one_zero_zero_eq_zero
    (one_lt_inv_one_sub_sq hρ₀ hρ₁) m k l (Or.inr (by have := mem_range.not.mp hl; omega)),
    mul_zero]
/-- Symmetry of `zernikeWeightedLoweringMatrix ρ m`. -/
theorem zernikeWeightedLoweringMatrix_symm {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (m i k : ℕ) :
    zernikeWeightedLoweringMatrix ρ m i k = zernikeWeightedLoweringMatrix ρ m k i := by
  rw [zernikeWeightedLoweringMatrix_eq_sum_range hρ₀ hρ₁ m i k (max i k + 3) (by omega),
    zernikeWeightedLoweringMatrix_eq_sum_range hρ₀ hρ₁ m k i (max i k + 3) (by omega)]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Pentadiagonal vanishing of `zernikeWeightedLoweringMatrix`: entries vanish for `|i - k| > 2`. -/
theorem zernikeWeightedLoweringMatrix_eq_zero {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (m : ℕ)
    {i k : ℕ} (hik : i + 2 < k ∨ k + 2 < i) : zernikeWeightedLoweringMatrix ρ m i k = 0 := by
  have ht := one_lt_inv_one_sub_sq hρ₀ hρ₁
  rw [zernikeWeightedLoweringMatrix_eq_sum_range hρ₀ hρ₁ m i k (k + 3) le_rfl]
  exact sum_eq_zero fun l _ ↦ by
    by_cases hil : l < i ∨ i + 2 < l
    · rw [conn_one_one_zero_zero_eq_zero ht m i l hil, zero_mul]
    · rw [conn_one_one_zero_zero_eq_zero ht m k l (by omega), mul_zero]
/-- Any `N × N` leading block of `zernikeWeightedLoweringMatrix` satisfies `IsBanded 2 2`. -/
theorem isBanded_zernikeWeightedLoweringMatrix {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (m N : ℕ) :
    (of fun i k : Fin N ↦ zernikeWeightedLoweringMatrix ρ m i.1 k.1).IsBanded 2 2 :=
  fun _ _ _ ↦ zernikeWeightedLoweringMatrix_eq_zero hρ₀ hρ₁ m (by omega)
/-- Lowering expansion of weighted `(1, 1)` Zernike annular polynomials in `(1, 1)` modes. -/
theorem weightedZernikeAnnularOne_eq_sum {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (m : ℕ) (j : Fin 2) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    weightedZernikeAnnularOne ρ m j k p = (1 - ρ ^ 2) ^ 2 * ∑ i ∈ range (k + 3),
      zernikeWeightedLoweringMatrix ρ m i k * zernikeAnnularMode ρ 1 1 m j i p := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have ht := one_lt_inv_one_sub_sq hρ₀ hρ₁; set t : ℝ := (1 - ρ ^ 2)⁻¹
  set τ : ℝ := annularTauEuclid ρ p; let Q := sPoly t 1 1 m
  let R1 := sConn false false false t 1 1 m 0 0 m; let R2 := sConn true true false t 0 0 m 1 1 m
  have hwt : (1 - ‖p‖ ^ 2) * (‖p‖ ^ 2 - ρ ^ 2) = (1 - ρ ^ 2) ^ 2 * (τ * (1 - τ)) := by
    dsimp only [τ]; rw [annularTauEuclid_apply]; field_simp [h1ρ]; ring
  have hpoly : (X * (1 - X) * Q k).eval τ = ∑ i ∈ range (k + 3), zWLow ρ m i k * (Q i).eval τ := by
    dsimp only [Q]; rw [X_mul_one_sub_X_mul_semiclassicalJacobiPoly ht k, eval_finsetSum,
      sum_congr rfl fun l hl ↦ show (C (R2 l k) * sPoly t 0 0 m l).eval τ =
        ∑ i ∈ range (k + 3), (R1 i l * R2 l k) * (Q i).eval τ by
      rw [eval_mul, eval_C, semiclassicalJacobiPoly_eq_sum_connection ht (α := 1) (β := 1) (γ := m)
        (by norm_num) (by norm_num) m l, eval_finsetSum, mul_sum]
      refine (sum_subset (range_mono (by have := mem_range.mp hl; omega)) fun i _ hil ↦ ?_).trans
        (sum_congr rfl fun i _ ↦ by simp only [R1, Q, eval_mul, eval_C]; ring)
      rw [eval_mul, eval_C, conn_one_one_zero_zero_eq_zero ht m i l
        (Or.inl (by have := mem_range.not.mp hil; omega)), zero_mul, mul_zero], sum_comm]
    exact sum_congr rfl fun i _ ↦ by rw [zernikeWeightedLoweringMatrix_apply, sum_mul]
  rw [weightedZernikeAnnularOne_apply, zernikeAnnularMode_apply, hwt, show (1 - ρ ^ 2) ^ 2 *
      (τ * (1 - τ)) * (planarHarmonicY m j p * (Q k).eval τ) = (1 - ρ ^ 2) ^ 2 *
      planarHarmonicY m j p * (X * (1 - X) * Q k).eval τ by simp; ring, hpoly, mul_assoc, mul_sum]
  exact congrArg ((1 - ρ ^ 2) ^ 2 * ·) (sum_congr rfl fun i _ ↦ by
    rw [zernikeAnnularMode_apply]; dsimp only [Q, t, τ]; ring)
/-- Unweighted `(0, 0) → (2, 2)` connection matrix `R^{\rho,(2,2)}_{m,(0,0)}`. -/
def zernikeUnweightedLoweringMatrix (ρ : ℝ) (m i k : ℕ) : ℝ :=
  semiclassicalConnectionMatrix false false false (1 - ρ ^ 2)⁻¹ 2 2 m 0 0 m i k
theorem zernikeUnweightedLoweringMatrix_def (ρ : ℝ) (m i k : ℕ) :
    zernikeUnweightedLoweringMatrix ρ m i k =
      semiclassicalConnectionMatrix false false false (1 - ρ ^ 2)⁻¹ 2 2 m 0 0 m i k := by rfl
@[simp, grind =] theorem zernikeUnweightedLoweringMatrix_apply (ρ : ℝ) (m i k : ℕ) :
    zernikeUnweightedLoweringMatrix ρ m i k =
      semiclassicalConnectionMatrix false false false (1 - ρ ^ 2)⁻¹ 2 2 m 0 0 m i k := by rfl
/-- Expansion of unweighted `(0, 0)` Zernike annular modes in the `(2, 2)` Zernike annular basis. -/
theorem zernikeAnnularMode_eq_sum_unweightedLowering {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (m : ℕ) (j : Fin 2) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    zernikeAnnularMode ρ 0 0 m j k p = ∑ i ∈ range (k + 1),
      zernikeUnweightedLoweringMatrix ρ m i k * zernikeAnnularMode ρ 2 2 m j i p := by
  rw [zernikeAnnularMode_apply, semiclassicalJacobiPoly_eq_sum_connection
    (one_lt_inv_one_sub_sq hρ₀ hρ₁) (α := 2) (β := 2) (γ := m) (by norm_num) (by norm_num) m k,
    eval_finsetSum, mul_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [eval_mul, eval_C, zernikeUnweightedLoweringMatrix_apply, zernikeAnnularMode_apply]; ring
/-- Five-diagonal upper-triangular vanishing of `zernikeUnweightedLoweringMatrix`. -/
theorem zernikeUnweightedLoweringMatrix_eq_zero {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (m : ℕ)
    {i k : ℕ} (hik : k < i ∨ i + 4 < k) : zernikeUnweightedLoweringMatrix ρ m i k = 0 := by
  have ht := one_lt_inv_one_sub_sq hρ₀ hρ₁; rw [zernikeUnweightedLoweringMatrix_def]
  rcases hik with hlt | hgt
  · exact semiclassicalConnectionMatrix_eq_zero_of_lt ht (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hlt
  · simpa using semiclassicalConnectionMatrix_eq_zero_of_add_lt ht (a := 0) (b := 0)
      (by norm_num) (by norm_num) (m : ℝ) 2 2 0 (i := i) (j := k) (by omega)
/-- Any `N × N` leading block of `zernikeUnweightedLoweringMatrix` satisfies `IsBanded 0 4`. -/
theorem isBanded_zernikeUnweightedLoweringMatrix {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (m N : ℕ) :
    (of fun i k : Fin N ↦ zernikeUnweightedLoweringMatrix ρ m i.1 k.1).IsBanded 0 4 :=
  fun _ _ _ ↦ zernikeUnweightedLoweringMatrix_eq_zero hρ₀ hρ₁ m (by omega)
/-- Unweighted Laplacian matrix `D^{\rho,(a+2,b+2)}_{m,(a,b)}` with factor `4 (1 - \rho^2)^{-1}`. -/
def zernikeUnweightedLaplacianMatrix (ρ a b : ℝ) (m i k : ℕ) : ℝ := 4 * (1 - ρ ^ 2)⁻¹ *
  ∑ l ∈ range k, semiclassicalDiffMatrix false false true (1 - ρ ^ 2)⁻¹ (a + 1) (b + 1)
    ((m : ℝ) + 1) i l * semiclassicalDiffMatrix false false false (1 - ρ ^ 2)⁻¹ a b m l k
theorem zernikeUnweightedLaplacianMatrix_def (ρ a b : ℝ) (m i k : ℕ) :
    zernikeUnweightedLaplacianMatrix ρ a b m i k = 4 * (1 - ρ ^ 2)⁻¹ * ∑ l ∈ range k,
      semiclassicalDiffMatrix false false true (1 - ρ ^ 2)⁻¹ (a + 1) (b + 1) ((m : ℝ) + 1) i l *
        semiclassicalDiffMatrix false false false (1 - ρ ^ 2)⁻¹ a b m l k := by rfl
@[simp, grind =] theorem zernikeUnweightedLaplacianMatrix_apply (ρ a b : ℝ) (m i k : ℕ) :
    zernikeUnweightedLaplacianMatrix ρ a b m i k = 4 * (1 - ρ ^ 2)⁻¹ * ∑ l ∈ range k,
      semiclassicalDiffMatrix false false true (1 - ρ ^ 2)⁻¹ (a + 1) (b + 1) ((m : ℝ) + 1) i l *
        semiclassicalDiffMatrix false false false (1 - ρ ^ 2)⁻¹ a b m l k := by rfl
/-- Strict upper-triangular three-band sparsity of `zernikeUnweightedLaplacianMatrix`. -/
theorem zernikeUnweightedLaplacianMatrix_eq_zero {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (m : ℕ) {i k : ℕ} (hik : ¬ (k = i + 1 ∨ k = i + 2 ∨ k = i + 3)) :
    zernikeUnweightedLaplacianMatrix ρ a b m i k = 0 := by
  have ht := one_lt_inv_one_sub_sq hρ₀ hρ₁; rw [zernikeUnweightedLaplacianMatrix_def, mul_eq_zero]
  exact Or.inr (sum_eq_zero fun l _ ↦ by
    by_cases hlk : ¬ (l + 2 = k ∨ l + 1 = k)
    · rw [semiclassicalDiffMatrix_unweighted_eq_zero ht ha hb m hlk, mul_zero]
    · rw [semiclassicalDiffMatrix_single_eq_zero false false true rfl ht (by linarith)
        (by linarith) ((m : ℝ) + 1) (by simp; linarith) (by simp; linarith) (k := i) (n := l)
        (by omega), zero_mul])
/-- Any `N × N` leading block of `zernikeUnweightedLaplacianMatrix` satisfies `IsBanded 0 3`. -/
theorem isBanded_zernikeUnweightedLaplacianMatrix {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (m N : ℕ) :
    (of fun i k : Fin N ↦ zernikeUnweightedLaplacianMatrix ρ a b m i.1 k.1).IsBanded 0 3 :=
  fun _ _ _ ↦ zernikeUnweightedLaplacianMatrix_eq_zero hρ₀ hρ₁ ha hb m (by omega)
private lemma diffPoly_false_false_true_linear_sum {t a' b' : ℝ} (ht : 1 < t) (ha' : -1 < a')
    (hb' : -1 < b') (m L : ℕ) (w : ℕ → ℝ) : sDiffP false false true t a' b' ((m : ℝ) + 1)
      (∑ l ∈ range L, C (w l) * sPoly t a' b' ((m : ℝ) + 1) l) = ∑ i ∈ range L,
      C (∑ l ∈ range L, sDiff false false true t a' b' ((m : ℝ) + 1) i l * w l) *
        sPoly t (a' + 1) (b' + 1) m i := by
  set D := sDiffP false false true t a' b' ((m : ℝ) + 1)
  set M := sDiff false false true t a' b' ((m : ℝ) + 1)
  set Q1 := sPoly t a' b' ((m : ℝ) + 1); set Q2 := sPoly t (a' + 1) (b' + 1) m
  rw [show D (∑ l ∈ range L, C (w l) * Q1 l) = ∑ l ∈ range L, C (w l) * D (Q1 l) by
    simp only [D, semiclassicalDiffPoly_false_false_true, derivative_sum, derivative_C_mul,
      mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring]
  rw [sum_congr rfl fun l hl ↦ show C (w l) * D (Q1 l) = ∑ i ∈ range L, C (M i l * w l) * Q2 i by
    dsimp only [D, Q1]; rw [semiclassicalDiffPoly_eq_sum false false true ht ((m : ℝ) + 1)
      (by simp; linarith) (by simp; linarith) l]
    simp only [semiclassicalShiftParam_apply, Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right,
      Bool.toNat_false, Bool.toNat_true, zero_add, mul_sum]
    rw [sum_range_succ (n := l + 1), semiclassicalDiffMatrix_single_eq_zero false false true rfl ht
      ha' hb' ((m : ℝ) + 1) (by simp; linarith) (by simp; linarith) (k := l + 1) (n := l)
      (by omega), map_zero, zero_mul, mul_zero, add_zero]
    refine (sum_subset (range_mono (by have := mem_range.mp hl; omega)) fun i _ hi ↦ ?_).trans
      (sum_congr rfl fun i _ ↦ by rw [map_mul]; dsimp [M, Q2]; ring)
    rw [semiclassicalDiffMatrix_single_eq_zero false false true rfl ht ha' hb' ((m : ℝ) + 1)
      (by simp; linarith) (by simp; linarith) (k := i) (n := l)
      (by have := mem_range.not.mp hi; omega), map_zero, zero_mul, mul_zero], sum_comm]
  exact sum_congr rfl fun i _ ↦ by rw [map_sum, sum_mul]
/-- Laplacian of unweighted generalised Zernike annular polynomials. -/
theorem laplacian_zernikeAnnularMode {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (m : ℕ) (j : Fin 2) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (zernikeAnnularMode ρ a b m j k) p = ∑ i ∈ range k,
      zernikeUnweightedLaplacianMatrix ρ a b m i k *
        zernikeAnnularMode ρ (a + 2) (b + 2) m j i p := by
  have ht := one_lt_inv_one_sub_sq hρ₀ hρ₁; set t : ℝ := (1 - ρ ^ 2)⁻¹
  rw [zernikeAnnularMode_def, laplacian_planarHarmonicY_mul_eval_annularTauEuclid,
    ← semiclassicalDiffPoly_false_false_true t (a + 1) (b + 1) ((m : ℝ) + 1)
      (sPoly t a b m k).derivative, ← semiclassicalDiffPoly_false_false_false t a b m
      (sPoly t a b m k), semiclassicalDiffPoly_eq_sum false false false ht m (by simp; linarith)
      (by simp; linarith) k]
  simp only [semiclassicalShiftParam_apply, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false,
    add_zero]
  rw [sum_range_succ, semiclassicalDiffMatrix_unweighted_eq_zero ht ha hb m (k := k) (n := k)
      (by omega), map_zero, zero_mul, add_zero, diffPoly_false_false_true_linear_sum ht
      (by linarith) (by linarith) m k, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [eval_mul, eval_C, show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring,
    zernikeUnweightedLaplacianMatrix_def, zernikeAnnularMode_apply]; dsimp [t]; ring
/-- Weighted `(1, 1)` Laplacian matrix `-D_{\mathrm{ab}}^\top D_{\mathrm{ab}}` on mode `m`. -/
def zernikeWeightedLaplacianMatrix (ρ : ℝ) (m i k : ℕ) : ℝ := ∑ l ∈ range (k + 2),
  semiclassicalDiffMatrix false false true (1 - ρ ^ 2)⁻¹ 0 0 ((m : ℝ) + 1) i l *
    semiclassicalDiffMatrix true true false (1 - ρ ^ 2)⁻¹ 1 1 m l k
@[simp, grind =] theorem zernikeWeightedLaplacianMatrix_apply (ρ : ℝ) (m i k : ℕ) :
    zernikeWeightedLaplacianMatrix ρ m i k = ∑ l ∈ range (k + 2),
      semiclassicalDiffMatrix false false true (1 - ρ ^ 2)⁻¹ 0 0 ((m : ℝ) + 1) i l *
        semiclassicalDiffMatrix true true false (1 - ρ ^ 2)⁻¹ 1 1 m l k := by rfl
local notation "zWLap" => zernikeWeightedLaplacianMatrix
private lemma diff_ab_eq_zero {t : ℝ} (ht : 1 < t) (m l k : ℕ) (h : ¬ (l = k ∨ l = k + 1)) :
    sDiff true true false t 1 1 m l k = 0 := semiclassicalDiffMatrix_double_eq_zero true true false
  rfl ht (by norm_num) (by norm_num) m (by simp) (by simp) (k := l) (n := k) (by omega)
private lemma zernikeWeightedLaplacianMatrix_eq_neg_sum {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (m i k N : ℕ) (hN : k + 2 ≤ N) : zWLap ρ m i k = -∑ l ∈ range N,
      sDiff true true false (1 - ρ ^ 2)⁻¹ 1 1 m l i *
        sDiff true true false (1 - ρ ^ 2)⁻¹ 1 1 m l k := by
  have ht := one_lt_inv_one_sub_sq hρ₀ hρ₁
  rw [zernikeWeightedLaplacianMatrix_apply, ← sum_neg_distrib]
  simp_rw [show ∀ l, sDiff false false true (1 - ρ ^ 2)⁻¹ 0 0 ((m : ℝ) + 1) i l =
      -sDiff true true false (1 - ρ ^ 2)⁻¹ 1 1 m l i from fun l ↦ by
    simpa using semiclassicalDiffMatrix_skew false false true ht (a := 0) (b := 0) (by norm_num)
      (by norm_num) ((m : ℝ) + 1) (by simp) (by simp) i l, neg_mul]
  exact sum_subset (range_mono hN) fun l _ hl ↦ by
    rw [diff_ab_eq_zero ht m l k (by have := mem_range.not.mp hl; omega), mul_zero, neg_zero]
/-- Rectangular Gram factorization `D_{\mathrm{Lap},m} = -D_{\mathrm{ab}}^\top D_{\mathrm{ab}}`. -/
theorem zernikeWeightedLaplacianMatrix_eq_neg_diff_transpose_mul {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) (m N : ℕ) :
    let Drect : Matrix (Fin (N + 1)) (Fin N) ℝ :=
      of fun l k ↦ semiclassicalDiffMatrix true true false (1 - ρ ^ 2)⁻¹ 1 1 m l.1 k.1
    of (fun i k : Fin N ↦ zernikeWeightedLaplacianMatrix ρ m i.1 k.1) = -(Drectᵀ * Drect) := by
  intro Drect; ext i k
  rw [of_apply, zernikeWeightedLaplacianMatrix_eq_neg_sum hρ₀ hρ₁ m i.1 k.1 (N + 1) (by omega),
    Matrix.neg_apply, neg_inj, Matrix.mul_apply]; simp only [Drect, transpose_apply, of_apply]
  exact (Fin.sum_univ_eq_sum_range _ (N + 1)).symm
/-- Symmetry of `zernikeWeightedLaplacianMatrix ρ m`. -/
theorem zernikeWeightedLaplacianMatrix_symm {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (m i k : ℕ) :
    zernikeWeightedLaplacianMatrix ρ m i k = zernikeWeightedLaplacianMatrix ρ m k i := by
  rw [zernikeWeightedLaplacianMatrix_eq_neg_sum hρ₀ hρ₁ m i k (max i k + 2) (by omega),
    zernikeWeightedLaplacianMatrix_eq_neg_sum hρ₀ hρ₁ m k i (max i k + 2) (by omega), neg_inj]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Tridiagonal vanishing of `zernikeWeightedLaplacianMatrix`: entries vanish for `|i - k| > 1`. -/
theorem zernikeWeightedLaplacianMatrix_eq_zero {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (m : ℕ)
    {i k : ℕ} (hik : i + 1 < k ∨ k + 1 < i) : zernikeWeightedLaplacianMatrix ρ m i k = 0 := by
  have ht := one_lt_inv_one_sub_sq hρ₀ hρ₁
  rw [zernikeWeightedLaplacianMatrix_eq_neg_sum hρ₀ hρ₁ m i k (k + 2) le_rfl, neg_eq_zero]
  exact sum_eq_zero fun l _ ↦ by
    by_cases hil : ¬ (l = i ∨ l = i + 1)
    · rw [diff_ab_eq_zero ht m l i hil, zero_mul]
    · rw [diff_ab_eq_zero ht m l k (by omega), mul_zero]
/-- Any `N × N` leading block of `zernikeWeightedLaplacianMatrix` satisfies `IsBanded 1 1`. -/
theorem isBanded_zernikeWeightedLaplacianMatrix {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (m N : ℕ) :
    (of fun i k : Fin N ↦ zernikeWeightedLaplacianMatrix ρ m i.1 k.1).IsBanded 1 1 :=
  fun _ _ _ ↦ zernikeWeightedLaplacianMatrix_eq_zero hρ₀ hρ₁ m (by omega)
/-- Laplacian of weighted `(1, 1)` generalised Zernike annular polynomials. -/
theorem laplacian_weightedZernikeAnnularOne {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (m : ℕ) (j : Fin 2) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (weightedZernikeAnnularOne ρ m j k) p = 4 * (1 - ρ ^ 2) * ∑ i ∈ range (k + 2),
      zernikeWeightedLaplacianMatrix ρ m i k * zernikeAnnularMode ρ 1 1 m j i p := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have ht := one_lt_inv_one_sub_sq hρ₀ hρ₁; set t : ℝ := (1 - ρ ^ 2)⁻¹
  let PW : ℝ[X] := X * (1 - X) * sPoly t 1 1 m k
  let g : Euclid2 → ℝ := fun q ↦ planarHarmonicY m j q * PW.eval (annularTauEuclid ρ q)
  have hw_eq : wOne ρ m j k = ((1 - ρ ^ 2) ^ 2 : ℝ) • g := by
    ext q; simp only [weightedZernikeAnnularOne_apply, zernikeAnnularMode_apply, Pi.smul_apply,
      smul_eq_mul, g, PW, eval_mul, eval_sub, eval_X, eval_one, annularTauEuclid_apply]
    dsimp only [t]; field_simp [h1ρ]; ring
  rw [hw_eq, InnerProductSpace.laplacian_smul ((1 - ρ ^ 2) ^ 2 : ℝ) (by
    rw [show g = (((1 - ρ ^ 2) ^ 2)⁻¹ : ℝ) • wOne ρ m j k by
      rw [hw_eq, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 h1ρ), one_smul]]
    exact (contDiff_const.smul (contDiff_weightedZernikeAnnularOne ρ m j k (n := 2))).contDiffAt)]
  dsimp only [g, smul_eq_mul]; rw [laplacian_planarHarmonicY_mul_eval_annularTauEuclid,
    ← semiclassicalDiffPoly_false_false_true t 0 0 ((m : ℝ) + 1) PW.derivative,
    show PW.derivative = ∑ l ∈ range (k + 2), C (sDiff true true false t 1 1 m l k) *
        sPoly t 0 0 ((m : ℝ) + 1) l by
      dsimp only [PW]; rw [← semiclassicalDiffPoly_true_true_false_one_one t m,
        semiclassicalDiffPoly_eq_sum true true false ht m (by simp) (by simp) k]
      simp only [semiclassicalShiftParam_apply, ↓reduceIte, Bool.false_eq_true, sub_self,
        Bool.toNat_true, Bool.toNat_false, add_zero]
      rw [show k + (1 + 1) + 1 = (k + 2) + 1 by omega, sum_range_succ,
        diff_ab_eq_zero ht m (k + 2) k (by omega), map_zero, zero_mul, add_zero],
    diffPoly_false_false_true_linear_sum ht (by norm_num) (by norm_num) m (k + 2), eval_finsetSum,
    ← mul_assoc ((1 - ρ ^ 2) ^ 2), ← mul_assoc ((1 - ρ ^ 2) ^ 2), show (1 - ρ ^ 2) ^ 2 *
      (4 * (1 - ρ ^ 2)⁻¹) = 4 * (1 - ρ ^ 2) by field_simp [h1ρ], mul_assoc, mul_sum]
  exact congrArg (4 * (1 - ρ ^ 2) * ·) (sum_congr rfl fun i _ ↦ by rw [eval_mul, eval_C, zero_add,
    zernikeWeightedLaplacianMatrix_apply, zernikeAnnularMode_apply]; dsimp [t]; ring)
/-! ### Section 4.2: Even-Mode QR Synthesis -/
/-- Even-mode (`m = 2 * p`) QR column synthesis via `semiclassicalQRChain`. -/
theorem zernikeAnnularMode_even_qr_synthesis {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (p K : ℕ) (j : Fin 2) (f : Fin K → ℝ) (r θ : ℝ) :
    let q : EuclideanSpace ℝ (Fin 2) := !₂[r * Real.cos θ, r * Real.sin θ]; let t := (1 - ρ ^ 2)⁻¹
    ∑ k : Fin K, f k * zernikeAnnularMode ρ a b (2 * p) j k.1 q =
      (1 - ρ ^ 2) ^ p * (if j = 0 then Real.sin (↑(2 * p) * θ) else Real.cos (↑(2 * p) * θ)) *
        ∑ i : Fin (K + p), (semiclassicalQRChain t a b 0 K p *ᵥ f) i *
          (semiclassicalJacobiPoly t a b 0 i.1).eval (annularTauEuclid ρ q) := by
  intro q t; have h1ρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have hr2 : r ^ (2 * p) = (1 - ρ ^ 2) ^ p * (t - annularTauEuclid ρ q) ^ p := by
    rw [pow_mul, ← mul_pow]; congr 1; rw [annularTauEuclid_apply, show ‖q‖ ^ 2 = r ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [q]
      linear_combination (r ^ 2) * cos_sq_add_sin_sq θ]; dsimp [t]; field_simp [h1ρ]; ring
  have hY : planarHarmonicY (2 * p) j q =
      r ^ (2 * p) * (if j = 0 then sin (↑(2 * p) * θ) else cos (↑(2 * p) * θ)) := by
    fin_cases j <;> [simpa [q] using planarHarmonicY_zero_polar (2 * p) r θ;
      simpa [q] using planarHarmonicY_one_polar (2 * p) r θ]
  have hqr := semiclassicalQRChain_synthesis (one_lt_inv_one_sub_sq hρ₀ hρ₁) ha hb 0 K p f
    (annularTauEuclid ρ q)
  rw [show (0 : ℝ) + 2 * (p : ℝ) = ((2 * p : ℕ) : ℝ) by push_cast; ring] at hqr
  rw [← hqr, ← mul_assoc, mul_right_comm ((1 - ρ ^ 2) ^ p), ← hr2, mul_assoc, mul_sum, mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [zernikeAnnularMode_apply, hY]; ring
/-! ### Section 4.3: Non-Constant Coefficient Jacobi Matrices (Propositions 4.7–4.8) -/
/-- Entry `(i, k)` of the `r²`-Jacobi matrix `I - (1 - ρ²) X_{t,(a,b,m)}`. -/
def zernikeR2JacobiMatrix (ρ a b : ℝ) (m i k : ℕ) : ℝ :=
  (if i = k then 1 else 0) - (1 - ρ ^ 2) * semiclassicalJacobiMatrix (1 - ρ ^ 2)⁻¹ a b m i k
@[simp, grind =] theorem zernikeR2JacobiMatrix_apply (ρ a b : ℝ) (m i k : ℕ) :
    zernikeR2JacobiMatrix ρ a b m i k = (if i = k then 1 else 0) -
      (1 - ρ ^ 2) * semiclassicalJacobiMatrix (1 - ρ ^ 2)⁻¹ a b m i k := by rfl
/-- Symmetry of `zernikeR2JacobiMatrix ρ a b m`. -/
theorem zernikeR2JacobiMatrix_symm (ρ a b : ℝ) (m i k : ℕ) :
    zernikeR2JacobiMatrix ρ a b m i k = zernikeR2JacobiMatrix ρ a b m k i := by
  simp only [zernikeR2JacobiMatrix_apply, semiclassicalJacobiMatrix_def, eq_comm,
    opJacobiMatrix_symm (semiclassicalJacobiMeasure _ a b m) _ i k]
/-- Tridiagonal vanishing of `zernikeR2JacobiMatrix`: entries vanish for `|i - k| > 1`. -/
theorem zernikeR2JacobiMatrix_eq_zero {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (m : ℕ) {i k : ℕ} (hik : k + 1 < i ∨ i + 1 < k) :
    zernikeR2JacobiMatrix ρ a b m i k = 0 := by
  rw [zernikeR2JacobiMatrix_apply, semiclassicalJacobiMatrix_def, opJacobiMatrix_eq_zero_of_succ_lt
    (isPosOrthonormalOn_semiclassicalJacobiPoly (one_lt_inv_one_sub_sq hρ₀ hρ₁) ha hb m) hik,
    ite_eq_right_iff.mpr (by omega), mul_zero, sub_zero]
/-- Any `N × N` leading block of `zernikeR2JacobiMatrix` is tridiagonal (`IsBanded 1 1`). -/
theorem isBanded_zernikeR2JacobiMatrix {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (m N : ℕ) :
    (of fun i k : Fin N ↦ zernikeR2JacobiMatrix ρ a b m i.1 k.1).IsBanded 1 1 :=
  fun _ _ _ ↦ zernikeR2JacobiMatrix_eq_zero hρ₀ hρ₁ ha hb m (by omega)
/-- Multiplication by `‖p‖²` (`r²`) in the generalised Zernike annular basis. -/
theorem norm_sq_mul_zernikeAnnularMode {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (m : ℕ) (j : Fin 2) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 * zernikeAnnularMode ρ a b m j k p = ∑ i ∈ range (k + 2),
      zernikeR2JacobiMatrix ρ a b m i k * zernikeAnnularMode ρ a b m j i p := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have hP := isPosOrthonormalOn_semiclassicalJacobiPoly (one_lt_inv_one_sub_sq hρ₀ hρ₁) ha hb m
  set t : ℝ := (1 - ρ ^ 2)⁻¹; set τ : ℝ := annularTauEuclid ρ p; let Q := sPoly t a b m
  have hX := congrArg (eval τ) (X_mul_eq_sum_opJacobiMatrix hP k)
  simp only [eval_mul, eval_X, eval_finsetSum, eval_C, ← semiclassicalJacobiMatrix_def] at hX
  rw [zernikeAnnularMode_apply, show ‖p‖ ^ 2 = 1 - (1 - ρ ^ 2) * τ by
      dsimp [τ]; rw [annularTauEuclid_apply]; field_simp [h1ρ]; ring,
    show (1 - (1 - ρ ^ 2) * τ) * (planarHarmonicY m j p * (Q k).eval τ) = planarHarmonicY m j p *
      ((Q k).eval τ - (1 - ρ ^ 2) * (τ * (Q k).eval τ)) by ring, hX,
    show (Q k).eval τ = ∑ i ∈ range (k + 2), (if i = k then 1 else 0) * (Q i).eval τ by
      rw [sum_eq_single k (fun i _ hik ↦ by simp [hik])
        (fun hk ↦ absurd (mem_range.mpr (by omega)) hk)]; simp,
    mul_sum, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [zernikeR2JacobiMatrix_apply, zernikeAnnularMode_apply]; dsimp only [Q, t]; ring
private lemma radial_step_down_and_up {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (m k : ℕ) (j : Fin 2) (p : Euclid2) :
    let t : ℝ := (1 - ρ ^ 2)⁻¹; let τ : ℝ := annularTauEuclid ρ p
    ‖p‖ ^ 2 * planarHarmonicY m j p * (sPoly t a b (m + 1 : ℕ) k).eval τ = (1 - ρ ^ 2) *
      ∑ i ∈ range (k + 2), sConn false false false t a b (m + 1 : ℕ) a b m k i *
        zMode ρ a b m j i p ∧
    planarHarmonicY (m + 2) j p * (sPoly t a b (m + 1 : ℕ) k).eval τ = ∑ i ∈ range (k + 1),
      sConn false false false t a b (m + 2 : ℕ) a b (m + 1 : ℕ) i k *
        zMode ρ a b (m + 2) j i p := by
  intro t τ; have h1ρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have ht := one_lt_inv_one_sub_sq hρ₀ hρ₁; refine ⟨?_, ?_⟩
  · have hdown := congrArg (eval τ) (sub_X_mul_semiclassicalJacobiPoly_succ_c ht ha hb (m : ℝ) k)
    simp only [eval_mul, eval_sub, eval_C, eval_X, eval_finsetSum, ← Nat.cast_succ] at hdown
    rw [show ‖p‖ ^ 2 = (1 - ρ ^ 2) * (t - τ) by
        dsimp [t, τ]; rw [annularTauEuclid_apply]; field_simp [h1ρ]; ring,
      show (1 - ρ ^ 2) * (t - τ) * planarHarmonicY m j p * (sPoly t a b (m + 1 : ℕ) k).eval τ =
        (1 - ρ ^ 2) * (planarHarmonicY m j p * ((t - τ) * (sPoly t a b (m + 1 : ℕ) k).eval τ)) by
        ring, hdown, mul_sum]
    exact congrArg ((1 - ρ ^ 2) * ·) (sum_congr rfl fun i _ ↦ by
      rw [zernikeAnnularMode_apply]; dsimp only [t, τ]; ring)
  · rw [semiclassicalJacobiPoly_eq_sum_connection ht ha hb ((m + 1 : ℕ) : ℝ) k
      (α := a) (β := b) (γ := ((m + 2 : ℕ) : ℝ)), eval_finsetSum, mul_sum]
    exact sum_congr rfl fun i _ ↦ by
      rw [eval_mul, eval_C, zernikeAnnularMode_apply]; dsimp [t]; ring
/-- Multiplication by `x = p 0` on angular mode `m + 1` in the generalised Zernike annular basis. -/
theorem coord_zero_mul_zernikeAnnularMode_succ {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (m : ℕ) (j : Fin 2) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p 0 * zernikeAnnularMode ρ a b (m + 1) j k p = (1 / 2 : ℝ) * ((1 - ρ ^ 2) * ∑ i ∈ range (k + 2),
        semiclassicalConnectionMatrix false false false (1 - ρ ^ 2)⁻¹ a b (m + 1 : ℕ) a b m k i *
          zernikeAnnularMode ρ a b m j i p +
      ∑ i ∈ range (k + 1), semiclassicalConnectionMatrix false false false (1 - ρ ^ 2)⁻¹
        a b (m + 2 : ℕ) a b (m + 1 : ℕ) i k * zernikeAnnularMode ρ a b (m + 2) j i p) := by
  obtain ⟨hd, hu⟩ := radial_step_down_and_up hρ₀ hρ₁ ha hb m k j p; rw [zernikeAnnularMode_apply]
  linear_combination 1 / 2 * (sPoly (1 - ρ ^ 2)⁻¹ a b (m + 1 : ℕ) k).eval (annularTauEuclid ρ p) *
    two_mul_coord_zero_mul_planarHarmonicY_succ m j p + 1 / 2 * hd + 1 / 2 * hu
/-- Multiplication by `y = p 1` on cosine branch `(m + 1, 1)` in the Zernike annular basis. -/
theorem coord_one_mul_zernikeAnnularMode_succ_one {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (m k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p 1 * zernikeAnnularMode ρ a b (m + 1) 1 k p = (1 / 2 : ℝ) *
      (-(1 - ρ ^ 2) * ∑ i ∈ range (k + 2),
          semiclassicalConnectionMatrix false false false (1 - ρ ^ 2)⁻¹ a b (m + 1 : ℕ) a b m k i *
            zernikeAnnularMode ρ a b m 0 i p +
        ∑ i ∈ range (k + 1), semiclassicalConnectionMatrix false false false (1 - ρ ^ 2)⁻¹
          a b (m + 2 : ℕ) a b (m + 1 : ℕ) i k * zernikeAnnularMode ρ a b (m + 2) 0 i p) := by
  obtain ⟨hd, hu⟩ := radial_step_down_and_up hρ₀ hρ₁ ha hb m k 0 p; rw [zernikeAnnularMode_apply]
  linear_combination 1 / 2 * (sPoly (1 - ρ ^ 2)⁻¹ a b (m + 1 : ℕ) k).eval (annularTauEuclid ρ p) *
    two_mul_coord_one_mul_planarHarmonicY_succ_one m p - 1 / 2 * hd + 1 / 2 * hu
/-- Multiplication by `y = p 1` on sine branch `(m + 1, 0)` in the Zernike annular basis. -/
theorem coord_one_mul_zernikeAnnularMode_succ_zero {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (m k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p 1 * zernikeAnnularMode ρ a b (m + 1) 0 k p = (1 / 2 : ℝ) * ((1 - ρ ^ 2) * ∑ i ∈ range (k + 2),
        semiclassicalConnectionMatrix false false false (1 - ρ ^ 2)⁻¹ a b (m + 1 : ℕ) a b m k i *
          zernikeAnnularMode ρ a b m 1 i p -
      ∑ i ∈ range (k + 1), semiclassicalConnectionMatrix false false false (1 - ρ ^ 2)⁻¹
        a b (m + 2 : ℕ) a b (m + 1 : ℕ) i k * zernikeAnnularMode ρ a b (m + 2) 1 i p) := by
  obtain ⟨hd, hu⟩ := radial_step_down_and_up hρ₀ hρ₁ ha hb m k 1 p; rw [zernikeAnnularMode_apply]
  linear_combination 1 / 2 * (sPoly (1 - ρ ^ 2)⁻¹ a b (m + 1 : ℕ) k).eval (annularTauEuclid ρ p) *
    two_mul_coord_one_mul_planarHarmonicY_succ_zero m p + 1 / 2 * hd - 1 / 2 * hu
/-- Degree-zero (`m = 0, j = 1`) multiplication by `x = p 0` in the Zernike annular basis. -/
theorem coord_zero_mul_zernikeAnnularMode_zero_one {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p 0 * zernikeAnnularMode ρ a b 0 1 k p = ∑ i ∈ range (k + 1),
      semiclassicalConnectionMatrix false false false (1 - ρ ^ 2)⁻¹ a b 1 a b 0 i k *
        zernikeAnnularMode ρ a b 1 1 i p := by
  rw [zernikeAnnularMode_apply, ← mul_assoc, coord_zero_mul_planarHarmonicY_zero_one, Nat.cast_zero,
    semiclassicalJacobiPoly_eq_sum_connection (one_lt_inv_one_sub_sq hρ₀ hρ₁) ha hb 0 k (α := a)
      (β := b) (γ := 1), eval_finsetSum, mul_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [eval_mul, eval_C, zernikeAnnularMode_apply, Nat.cast_one]; ring
/-- Degree-zero (`m = 0, j = 1`) multiplication by `y = p 1` in the Zernike annular basis. -/
theorem coord_one_mul_zernikeAnnularMode_zero_one {ρ a b : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ha : -1 < a) (hb : -1 < b) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p 1 * zernikeAnnularMode ρ a b 0 1 k p = ∑ i ∈ range (k + 1),
      semiclassicalConnectionMatrix false false false (1 - ρ ^ 2)⁻¹ a b 1 a b 0 i k *
        zernikeAnnularMode ρ a b 1 0 i p := by
  rw [zernikeAnnularMode_apply, ← mul_assoc, coord_one_mul_planarHarmonicY_zero_one, Nat.cast_zero,
    semiclassicalJacobiPoly_eq_sum_connection (one_lt_inv_one_sub_sq hρ₀ hρ₁) ha hb 0 k (α := a)
      (β := b) (γ := 1), eval_finsetSum, mul_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [eval_mul, eval_C, zernikeAnnularMode_apply, Nat.cast_one]; ring
/-! ### Section 5: Sparse Zernike Annular Helmholtz Solver (Algorithm 5.2, Remark 5.2) -/
/-- Truncated `k × k` Helmholtz operator matrix `A_m` in the weighted `(1, 1)` Zernike basis. -/
def zernikeHelmholtzMatrix (ρ lam : ℝ) (m k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  (4 * (1 - ρ ^ 2)) • of (fun i l : Fin k ↦ zernikeWeightedLaplacianMatrix ρ m i.1 l.1) +
    (lam * (1 - ρ ^ 2) ^ 2) • of (fun i l : Fin k ↦ zernikeWeightedLoweringMatrix ρ m i.1 l.1)
theorem zernikeHelmholtzMatrix_def (ρ lam : ℝ) (m k : ℕ) : zernikeHelmholtzMatrix ρ lam m k =
    (4 * (1 - ρ ^ 2)) • of (fun i l : Fin k ↦ zernikeWeightedLaplacianMatrix ρ m i.1 l.1) +
      (lam * (1 - ρ ^ 2) ^ 2) •
        of (fun i l : Fin k ↦ zernikeWeightedLoweringMatrix ρ m i.1 l.1) := by rfl
@[simp, grind =] theorem zernikeHelmholtzMatrix_apply (ρ lam : ℝ) (m k : ℕ) (i l : Fin k) :
    zernikeHelmholtzMatrix ρ lam m k i l = 4 * (1 - ρ ^ 2) *
      zernikeWeightedLaplacianMatrix ρ m i.1 l.1 +
        lam * (1 - ρ ^ 2) ^ 2 * zernikeWeightedLoweringMatrix ρ m i.1 l.1 := by
  simp [zernikeHelmholtzMatrix_def]
/-- Symmetry of `zernikeHelmholtzMatrix ρ lam m k` for `0 < ρ < 1`. -/
theorem isSymm_zernikeHelmholtzMatrix {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (lam : ℝ) (m k : ℕ) : (zernikeHelmholtzMatrix ρ lam m k).IsSymm := by
  ext i l; simp only [transpose_apply, zernikeHelmholtzMatrix_apply]
  rw [zernikeWeightedLaplacianMatrix_symm hρ₀ hρ₁, zernikeWeightedLoweringMatrix_symm hρ₀ hρ₁]
/-- For Poisson (`lam = 0`), `zernikeHelmholtzMatrix ρ 0 m k` is tridiagonal (`IsBanded 1 1`). -/
theorem isBanded_zernikeHelmholtzMatrix_zero {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (m k : ℕ) :
    (zernikeHelmholtzMatrix ρ 0 m k).IsBanded 1 1 := by
  rw [zernikeHelmholtzMatrix_def, zero_mul, zero_smul, add_zero]
  exact (isBanded_zernikeWeightedLaplacianMatrix hρ₀ hρ₁ m k).smul _
/-- For any `lam`, `zernikeHelmholtzMatrix ρ lam m k` is pentadiagonal (`IsBanded 2 2`). -/
theorem isBanded_zernikeHelmholtzMatrix {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (lam : ℝ) (m k : ℕ) : (zernikeHelmholtzMatrix ρ lam m k).IsBanded 2 2 := by
  rw [zernikeHelmholtzMatrix_def]
  exact (((isBanded_zernikeWeightedLaplacianMatrix hρ₀ hρ₁ m k).smul _).mono (by decide)
    (by decide)).add ((isBanded_zernikeWeightedLoweringMatrix hρ₀ hρ₁ m k).smul _)
private lemma semiclassicalDiffMatrix_ab_succ_ne_zero {t : ℝ} (ht : 1 < t) (m j : ℕ) :
    sDiff true true false t 1 1 m (j + 1) j ≠ 0 := fun h0 ↦ by
  set P := sPoly t 1 1 m j; have hdegP := natDegree_semiclassicalJacobiPoly ht (a := 1) (b := 1)
    (by norm_num) (by norm_num) m j
  have hcd : (sDiffP true true false t 1 1 m P).coeff (j + 1) < 0 := by
    rw [semiclassicalDiffPoly_true_true_false_one_one,
      show X * (1 - X) * P = X * P - X ^ 2 * P by ring, coeff_derivative, coeff_sub,
      show j + 1 + 1 = j + 2 by omega, coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt
        (by rw [natDegree_X, hdegP]; omega)), coeff_X_pow_mul P 2 j, ← hdegP, ← leadingCoeff,
      zero_sub, neg_mul]
    exact neg_lt_zero.mpr (mul_pos (leadingCoeff_semiclassicalJacobiPoly_pos ht (a := 1) (b := 1)
      (by norm_num) (by norm_num) m j) (by positivity))
  have hexp := semiclassicalDiffPoly_eq_sum true true false ht (a := 1) (b := 1) m
    (by simp) (by simp) j
  simp only [semiclassicalShiftParam_apply, ↓reduceIte, Bool.false_eq_true, sub_self,
    Bool.toNat_true, Bool.toNat_false, add_zero] at hexp
  rw [show j + (1 + 1) + 1 = (j + 1) + 1 + 1 by omega, sum_range_succ,
    diff_ab_eq_zero ht m (j + 2) j (by omega), map_zero, zero_mul, add_zero,
    sum_range_succ, h0, map_zero, zero_mul, add_zero] at hexp
  have hdeg_le : (sDiffP true true false t 1 1 m P).natDegree ≤ j := by
    rw [hexp]; refine (natDegree_sum_le _ _).trans (Finset.sup_le fun l hl ↦
      (natDegree_C_mul_le _ _).trans ((natDegree_semiclassicalJacobiPoly_le _ _ _ _ l).trans
        (Nat.lt_succ_iff.mp (mem_range.mp hl))))
  exact hcd.ne (coeff_eq_zero_of_natDegree_lt (by omega))
/-- For `0 < ρ < 1` and `lam ≤ 0`, `-zernikeHelmholtzMatrix ρ lam m k` is positive definite. -/
theorem neg_zernikeHelmholtzMatrix_posDef {ρ lam : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hlam : lam ≤ 0) (m k : ℕ) : (-zernikeHelmholtzMatrix ρ lam m k).PosDef := by
  have ht := one_lt_inv_one_sub_sq hρ₀ hρ₁; set t : ℝ := (1 - ρ ^ 2)⁻¹
  let Drect := of fun (l : Fin (k + 1)) (j : Fin k) ↦ sDiff true true false t 1 1 m l.1 j.1
  let B := of fun (l : Fin (k + 3)) (i : Fin k) ↦ sConn false false false t 1 1 m 0 0 m i.1 l.1
  have hneg : -zernikeHelmholtzMatrix ρ lam m k =
      (4 * (1 - ρ ^ 2)) • (Drectᵀ * Drect) + ((-lam) * (1 - ρ ^ 2) ^ 2) • (Bᵀ * B) := by
    rw [zernikeHelmholtzMatrix_def, zernikeWeightedLaplacianMatrix_eq_neg_diff_transpose_mul
      hρ₀ hρ₁ m k, show of (fun i l : Fin k ↦ zWLow ρ m i.1 l.1) = Bᵀ * B by
        ext i j; rw [of_apply, zernikeWeightedLoweringMatrix_eq_sum_range hρ₀ hρ₁ m i.1 j.1 (k + 3)
          (by omega), Matrix.mul_apply]; simp only [B, transpose_apply, of_apply]
        exact (Fin.sum_univ_eq_sum_range _ (k + 3)).symm]; ext i j; simp [Drect, t]; ring
  refine PosDef.of_dotProduct_mulVec_pos
    (by ext a b; simp only [conjTranspose_apply, star_trivial, Matrix.neg_apply, neg_inj]
        exact congrFun (congrFun (isSymm_zernikeHelmholtzMatrix hρ₀ hρ₁ lam m k) a) b) fun x hx ↦ ?_
  have hDx : Drect *ᵥ x ≠ 0 := fun h0 ↦ by
    obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hx; let S := univ.filter fun j : Fin k ↦ x j ≠ 0
    have hS : S.Nonempty := ⟨j₁, mem_filter.mpr ⟨mem_univ _, hj₁⟩⟩; let j₀ := S.max' hS
    have hrow := congrFun h0 ⟨j₀.1 + 1, by omega⟩
    simp only [mulVec, dotProduct, Drect, of_apply, Pi.zero_apply] at hrow
    rw [sum_eq_single j₀ (fun j _ hne ↦ ?_) (fun h ↦ absurd (mem_univ _) h)] at hrow
    · exact mul_ne_zero (semiclassicalDiffMatrix_ab_succ_ne_zero ht m j₀.1)
        (mem_filter.mp (max'_mem S hS)).2 hrow
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [diff_ab_eq_zero ht m (j₀.1 + 1) j.1 (by have := Fin.lt_def.mp hlt; omega), zero_mul]
      · rw [show x j = 0 from by_contra fun hxj ↦ not_le_of_gt hgt
          (le_max' S j (mem_filter.mpr ⟨mem_univ _, hxj⟩)), mul_zero]
  have hM {r : ℕ} (M : Matrix (Fin r) (Fin k) ℝ) : dotProduct x ((Mᵀ * M) *ᵥ x) =
      dotProduct (M *ᵥ x) (M *ᵥ x) := by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hneg, star_trivial, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, hM Drect, hM B, smul_eq_mul, smul_eq_mul]
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hDx
  exact add_pos_of_pos_of_nonneg (mul_pos (by nlinarith)
    (sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨l, mem_univ l, mul_self_pos.mpr hl⟩))
    (mul_nonneg (by nlinarith [sq_nonneg (1 - ρ ^ 2)]) (sum_nonneg fun _ _ ↦ mul_self_nonneg _))
/-- Nonsingularity of `zernikeHelmholtzMatrix ρ lam m k` for `0 < ρ < 1` and `lam ≤ 0`. -/
theorem isUnit_zernikeHelmholtzMatrix {ρ lam : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hlam : lam ≤ 0) (m k : ℕ) : IsUnit (zernikeHelmholtzMatrix ρ lam m k) := by
  simpa using (neg_zernikeHelmholtzMatrix_posDef hρ₀ hρ₁ hlam m k).isUnit.neg
private lemma laplacian_finsetSum_smul {α : Type*} (s : Finset α) (c : α → ℝ)
    (g : α → Euclid2 → ℝ) (hg : ∀ l ∈ s, ContDiff ℝ 2 (g l)) (p : Euclid2) :
    Δ (fun q ↦ ∑ l ∈ s, c l * g l q) p = ∑ l ∈ s, c l * Δ (g l) p := by
  induction s using cons_induction with
  | empty => simp
  | cons a s has ih =>
    have ha := hg a (mem_cons_self a s); have hs : ContDiff ℝ 2 (fun q ↦ ∑ l ∈ s, c l * g l q) :=
      ContDiff.sum fun l hl ↦ (contDiff_const (c := c l)).mul (hg l (mem_cons_of_mem hl))
    rw [show (fun q ↦ ∑ l ∈ cons a s has, c l * g l q) =
        (fun y ↦ c a • g a y) + (fun q ↦ ∑ l ∈ s, c l * g l q) by
      ext q; simp [sum_cons, Pi.add_apply, smul_eq_mul],
      ((ha.const_smul (c a)).contDiffAt (x := p)).laplacian_add hs.contDiffAt,
      show (fun y ↦ c a • g a y) = c a • g a from rfl,
      InnerProductSpace.laplacian_smul (c a) ha.contDiffAt, smul_eq_mul, sum_cons,
      ih fun l hl ↦ hg l (mem_cons_of_mem hl)]
/-- Action of `Δ + λ` on a finite weighted `(1, 1)` Zernike trial sum. -/
theorem laplacian_add_smul_weightedZernikeAnnularOne_sum {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (lam : ℝ) (m k : ℕ) (j : Fin 2) (u : Fin k → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun q ↦ ∑ l : Fin k, u l * weightedZernikeAnnularOne ρ m j l.1 q) p +
        lam * ∑ l : Fin k, u l * weightedZernikeAnnularOne ρ m j l.1 p =
      ∑ i ∈ range (k + 2),
        (∑ l : Fin k, (4 * (1 - ρ ^ 2) * zernikeWeightedLaplacianMatrix ρ m i l.1 +
          lam * (1 - ρ ^ 2) ^ 2 * zernikeWeightedLoweringMatrix ρ m i l.1) * u l) *
          zernikeAnnularMode ρ 1 1 m j i p := by
  set W := wOne ρ m j; set Z := zMode ρ 1 1 m j
  rw [laplacian_finsetSum_smul univ u (fun l ↦ W l.1)
    (fun l _ ↦ contDiff_weightedZernikeAnnularOne ρ m j l.1) p, mul_sum, ← sum_add_distrib]
  simp_rw [show ∀ l : Fin k, u l * Δ (W l.1) p + lam * (u l * W l.1 p) = ∑ i ∈ range (k + 2),
      ((4 * (1 - ρ ^ 2) * zWLap ρ m i l.1 + lam * (1 - ρ ^ 2) ^ 2 * zWLow ρ m i l.1) * u l) *
        Z i p from fun l ↦ by
    dsimp only [W, Z]; rw [laplacian_weightedZernikeAnnularOne hρ₀ hρ₁ m j l.1 p,
      weightedZernikeAnnularOne_eq_sum hρ₀ hρ₁ m j l.1 p,
      sum_subset (range_mono (by omega : l.1 + 2 ≤ k + 2)) fun i _ hil ↦ by
        rw [zernikeWeightedLaplacianMatrix_eq_zero hρ₀ hρ₁ m
          (Or.inr (by have := mem_range.not.mp hil; omega)), zero_mul],
      show ∑ i ∈ range (l.1 + 3), zWLow ρ m i l.1 * Z i p =
          ∑ i ∈ range (k + 2), zWLow ρ m i l.1 * Z i p from sum_subset (range_mono (by omega))
        fun i _ hil ↦ by rw [zernikeWeightedLoweringMatrix_eq_zero hρ₀ hρ₁ m
          (Or.inr (by have := mem_range.not.mp hil; omega)), zero_mul]]
    simp only [Z, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring]
  rw [sum_comm]; exact sum_congr rfl fun i _ ↦ (sum_mul _ _ _).symm
/-- Galerkin truncation equivalence for `zernikeHelmholtzMatrix ρ lam m k *ᵥ u = f`. -/
theorem zernikeHelmholtz_galerkin_iff {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (lam : ℝ)
    (m k : ℕ) (j : Fin 2) (hmj : ¬ (m = 0 ∧ j = 0)) (u f : Fin k → ℝ) :
    let U : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun q ↦ ∑ l : Fin k, u l * weightedZernikeAnnularOne ρ m j l.1 q
    let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun q ↦ ∑ r : Fin k, f r * zernikeAnnularMode ρ 1 1 m j r.1 q
    zernikeHelmholtzMatrix ρ lam m k *ᵥ u = f ↔
      ∀ i : Fin k, annularInner ρ 1 1 (fun q ↦ Δ U q + lam * U q - F q)
        (zernikeAnnularMode ρ 1 1 m j i.1) = 0 := by
  intro U F; set Z := zMode ρ 1 1 m j
  let c : ℕ → ℝ := fun r ↦ (∑ l : Fin k, (4 * (1 - ρ ^ 2) * zWLap ρ m r l.1 +
    lam * (1 - ρ ^ 2) ^ 2 * zWLow ρ m r l.1) * u l) - if hr : r < k then f ⟨r, hr⟩ else 0
  have hres (q) : Δ U q + lam * U q - F q = ∑ r ∈ range (k + 2), c r * Z r q := by
    have hF : F q = ∑ r ∈ range (k + 2), (if hr : r < k then f ⟨r, hr⟩ else 0) * Z r q := by
      rw [show F q = ∑ r ∈ range k, (if hr : r < k then f ⟨r, hr⟩ else 0) * Z r q by
        dsimp [F, Z]; rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun r _ ↦ by simp [r.2]]
      exact sum_subset (range_mono (by omega)) fun r _ hrk ↦ by simp [mem_range.not.mp hrk]
    dsimp [U]; rw [laplacian_add_smul_weightedZernikeAnnularOne_sum hρ₀ hρ₁ lam m k j u q, hF,
      ← sum_sub_distrib]; exact sum_congr rfl fun r _ ↦ by dsimp [c, Z]; ring
  have hZ (n) : Continuous (Z n) := (contDiff_zernikeAnnularMode ρ 1 1 m j n (n := 1)).continuous
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  have hint : ∀ r ∈ range (k + 2), IntegrableOn (fun p ↦ c r * (Z r p * Z i.1 p *
      (1 - ‖p‖ ^ 2) ^ (1 : ℝ) * (‖p‖ ^ 2 - ρ ^ 2) ^ (1 : ℝ))) (annularDomain ρ) := fun r _ ↦
    ((by simp_rw [rpow_one]; fun_prop : Continuous _).continuousOn.integrableOn_compact
      (ProperSpace.isCompact_closedBall (0 : Euclid2) 1)).mono_set fun p hp ↦ by simpa using hp.2
  rw [show annularInner ρ 1 1 (fun q ↦ Δ U q + lam * U q - F q) (Z i.1) =
        c i.1 * annularInner ρ 1 1 (Z i.1) (Z i.1) by
      rw [annularInner_def, show (fun p ↦ (Δ U p + lam * U p - F p) * Z i.1 p *
            (1 - ‖p‖ ^ 2) ^ (1 : ℝ) * (‖p‖ ^ 2 - ρ ^ 2) ^ (1 : ℝ)) = fun p ↦
          ∑ r ∈ range (k + 2), c r * (Z r p * Z i.1 p * (1 - ‖p‖ ^ 2) ^ (1 : ℝ) *
            (‖p‖ ^ 2 - ρ ^ 2) ^ (1 : ℝ)) by
        ext p; rw [hres p]; simp only [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring,
        integral_finsetSum _ hint]
      simp_rw [integral_const_mul, ← annularInner_def]
      rw [sum_eq_single i.1 (fun r _ hri ↦ ?_) (fun hi ↦ absurd (mem_range.mpr (by omega)) hi)]
      dsimp [Z]; rw [annularInner_zernikeAnnularMode_eq hρ₀ hρ₁ (by norm_num) (by norm_num) m m j j
        hmj hmj, ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg (fun x ↦ x.2.2) h) hri), mul_zero],
    mul_eq_zero, or_iff_left (annularInner_zernikeAnnularMode_self_pos hρ₀ hρ₁
      (by norm_num) (by norm_num) m j hmj i.1).ne']
  simp only [c, i.2, ↓reduceDIte, sub_eq_zero, mulVec, dotProduct, zernikeHelmholtzMatrix_apply]
/-- First-kind Chebyshev polynomial `T_n` affinely scaled from `[a₀, b₀]` to `[-1, 1]`. -/
def scaledChebyshevT (a₀ b₀ : ℝ) (n : ℕ) : ℝ[X] :=
  (Chebyshev.T ℝ n).comp (C (2 / (b₀ - a₀)) * X - C ((b₀ + a₀) / (b₀ - a₀)))
theorem scaledChebyshevT_def (a₀ b₀ : ℝ) (n : ℕ) : scaledChebyshevT a₀ b₀ n =
    (Chebyshev.T ℝ n).comp (C (2 / (b₀ - a₀)) * X - C ((b₀ + a₀) / (b₀ - a₀))) := by rfl
/-- Non-constant radial coefficient operator `Λ_m = ∑_{n ≤ N_λ} λ_n T_n^{[a₀,b₀]}(I - t⁻¹ X_m)`. -/
def zernikeNCCMatrix (ρ a₀ b₀ : ℝ) (m k Nlam : ℕ) (lam : ℕ → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  let Xm := of fun i l : Fin k ↦ semiclassicalJacobiMatrix (1 - ρ ^ 2)⁻¹ 1 1 m i.1 l.1
  ∑ n ∈ range (Nlam + 1), lam n • aeval (1 - (1 - ρ ^ 2) • Xm) (scaledChebyshevT a₀ b₀ n)
theorem zernikeNCCMatrix_def (ρ a₀ b₀ : ℝ) (m k Nlam : ℕ) (lam : ℕ → ℝ) :
    zernikeNCCMatrix ρ a₀ b₀ m k Nlam lam =
      let Xm := of fun i l : Fin k ↦ semiclassicalJacobiMatrix (1 - ρ ^ 2)⁻¹ 1 1 m i.1 l.1
      ∑ n ∈ range (Nlam + 1),
        lam n • aeval (1 - (1 - ρ ^ 2) • Xm) (scaledChebyshevT a₀ b₀ n) := by rfl
/-- Evaluating `scaledChebyshevT a₀ b₀ n` at the left endpoint `a₀` (`a₀ < b₀`) yields `(-1)^n`. -/
@[simp] theorem eval_scaledChebyshevT_left {a₀ b₀ : ℝ} (hab : a₀ < b₀) (n : ℕ) :
    (scaledChebyshevT a₀ b₀ n).eval a₀ = (-1 : ℝ) ^ n := by
  have hne : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [scaledChebyshevT_def, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_C,
    show 2 / (b₀ - a₀) * a₀ - (b₀ + a₀) / (b₀ - a₀) = -1 by field_simp [hne]; ring]
  simp
/-- Evaluating `scaledChebyshevT a₀ b₀ n` at the right endpoint `b₀` (`a₀ < b₀`) yields `1`. -/
@[simp] theorem eval_scaledChebyshevT_right {a₀ b₀ : ℝ} (hab : a₀ < b₀) (n : ℕ) :
    (scaledChebyshevT a₀ b₀ n).eval b₀ = 1 := by
  have hne : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [scaledChebyshevT_def, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_C,
    show 2 / (b₀ - a₀) * b₀ - (b₀ + a₀) / (b₀ - a₀) = 1 by field_simp [hne]; ring,
    Chebyshev.T_eval_one]
/-- Bandwidth bound `(zernikeNCCMatrix ρ a₀ b₀ m k Nlam lam).IsBanded Nlam Nlam`. -/
theorem isBanded_zernikeNCCMatrix {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (a₀ b₀ : ℝ) (m k Nlam : ℕ)
    (lam : ℕ → ℝ) : (zernikeNCCMatrix ρ a₀ b₀ m k Nlam lam).IsBanded Nlam Nlam := by
  let Xm := of fun i l : Fin k ↦ semiclassicalJacobiMatrix (1 - ρ ^ 2)⁻¹ 1 1 m i.1 l.1
  have hR2 : (1 - (1 - ρ ^ 2) • Xm).IsBanded 1 1 := by
    rw [show 1 - (1 - ρ ^ 2) • Xm = of fun i l : Fin k ↦ zernikeR2JacobiMatrix ρ 1 1 m i.1 l.1 by
      ext i l; simp [Xm, Matrix.one_apply, Fin.ext_iff, zernikeR2JacobiMatrix_apply]]
    exact isBanded_zernikeR2JacobiMatrix hρ₀ hρ₁ (by norm_num) (by norm_num) m k
  have h1 : (C (2 / (b₀ - a₀)) * X - C ((b₀ + a₀) / (b₀ - a₀))).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hdeg (n : ℕ) : (scaledChebyshevT a₀ b₀ n).natDegree ≤ n := (natDegree_comp_le).trans (by
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]; simpa using Nat.mul_le_mul_left n h1)
  intro i l hil; rw [zernikeNCCMatrix_def]; dsimp only; rw [Matrix.sum_apply]
  refine sum_eq_zero fun n hn ↦ ?_
  have hn' : (scaledChebyshevT a₀ b₀ n).natDegree * 1 ≤ Nlam := by
    have := hdeg n; have := Nat.lt_succ_iff.mp (mem_range.mp hn); omega
  exact (((hR2.aeval (scaledChebyshevT a₀ b₀ n)).smul (lam n)).mono hn' hn') i l hil
private lemma zernikeR2_pow_mul_zernikeAnnularMode {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (m k : ℕ) (j : Fin 2) (p : Euclid2) :
    let R2 : Matrix (Fin k) (Fin k) ℝ :=
      of fun i s : Fin k ↦ zernikeR2JacobiMatrix ρ 1 1 m i.1 s.1
    ∀ (d : ℕ) (l : Fin k), l.1 + d < k →
      (‖p‖ ^ 2) ^ d * zMode ρ 1 1 m j l.1 p =
        ∑ i : Fin k, (R2 ^ d) i l * zMode ρ 1 1 m j i.1 p := by
  intro R2
  have hband : ∀ (d : ℕ) (s l : Fin k), l.1 + d < s.1 → (R2 ^ d) s l = 0 := by
    intro d; induction d with
    | zero => intro s l hsl; simp [Fin.ext_iff, show s.1 ≠ l.1 by omega]
    | succ d ih =>
      intro s l hsl; rw [pow_succ', Matrix.mul_apply]; refine sum_eq_zero fun u _ ↦ ?_
      by_cases hu : l.1 + d < u.1
      · rw [ih u l hu, mul_zero]
      · rw [show R2 s u = 0 from zernikeR2JacobiMatrix_eq_zero hρ₀ hρ₁ (by norm_num) (by norm_num)
          m (Or.inl (by omega)), zero_mul]
  intro d; induction d with
  | zero =>
    intro l _; simp only [pow_zero, one_mul, Matrix.one_apply]
    rw [sum_eq_single l (fun i _ hil ↦ by simp [hil]) (fun h ↦ absurd (mem_univ l) h)]; simp
  | succ d ih =>
    intro l hld
    rw [pow_succ', mul_assoc, ih l (by omega), mul_sum]
    have hstep (s : Fin k) : (R2 ^ d) s l * (‖p‖ ^ 2 * zMode ρ 1 1 m j s.1 p) =
        ∑ i : Fin k, (R2 i s * (R2 ^ d) s l) * zMode ρ 1 1 m j i.1 p := by
      by_cases hs : l.1 + d < s.1
      · simp [hband d s l hs]
      · rw [norm_sq_mul_zernikeAnnularMode hρ₀ hρ₁ (by norm_num) (by norm_num) m j s.1 p,
          show ∑ i ∈ range (s.1 + 2), zernikeR2JacobiMatrix ρ 1 1 m i s.1 * zMode ρ 1 1 m j i p =
            ∑ i ∈ range k, zernikeR2JacobiMatrix ρ 1 1 m i s.1 * zMode ρ 1 1 m j i p from
            sum_subset (range_mono (by omega)) fun i _ hi ↦ by
              rw [zernikeR2JacobiMatrix_eq_zero hρ₀ hρ₁ (by norm_num) (by norm_num) m
                (Or.inl (by have := mem_range.not.mp hi; omega)), zero_mul],
          ← Fin.sum_univ_eq_sum_range, mul_sum]
        exact sum_congr rfl fun i _ ↦ by dsimp [R2]; ring
    simp_rw [← mul_assoc (‖p‖ ^ 2), mul_comm (‖p‖ ^ 2) ((R2 ^ d) _ l), mul_assoc ((R2 ^ d) _ l),
      hstep]
    rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_mul, pow_succ', Matrix.mul_apply]
/-- Exact multiplication of `zernikeAnnularMode ρ 1 1 m j l.1` by a radial polynomial Chebyshev
combination `∑_{n ≤ Nlam} lam n * T_n^{[a₀,b₀]}(‖p‖²)` via `zernikeNCCMatrix` whenever
`l.1 + Nlam < k`. -/
theorem sum_scaledChebyshevT_mul_zernikeAnnularMode {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (a₀ b₀ : ℝ) (m k Nlam : ℕ) (lam : ℕ → ℝ) (j : Fin 2) {l : Fin k} (hl : l.1 + Nlam < k)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (∑ n ∈ range (Nlam + 1), lam n * (scaledChebyshevT a₀ b₀ n).eval (‖p‖ ^ 2)) *
        zernikeAnnularMode ρ 1 1 m j l.1 p =
      ∑ i : Fin k, zernikeNCCMatrix ρ a₀ b₀ m k Nlam lam i l *
        zernikeAnnularMode ρ 1 1 m j i.1 p := by
  let Xm := of fun i s : Fin k ↦ semiclassicalJacobiMatrix (1 - ρ ^ 2)⁻¹ 1 1 m i.1 s.1
  let R2 : Matrix (Fin k) (Fin k) ℝ := of fun i s : Fin k ↦ zernikeR2JacobiMatrix ρ 1 1 m i.1 s.1
  have hR2_eq : 1 - (1 - ρ ^ 2) • Xm = R2 := by
    ext i s; simp [Xm, R2, Matrix.one_apply, Fin.ext_iff, zernikeR2JacobiMatrix_apply]
  have hpoly (P : ℝ[X]) (hP : P.natDegree ≤ Nlam) :
      P.eval (‖p‖ ^ 2) * zMode ρ 1 1 m j l.1 p =
        ∑ i : Fin k, (aeval R2 P) i l * zMode ρ 1 1 m j i.1 p := by
    have haev (i : Fin k) : (aeval R2 P) i l =
        ∑ d ∈ range (P.natDegree + 1), P.coeff d * (R2 ^ d) i l := by
      rw [aeval_eq_sum_range, Matrix.sum_apply]; simp [Matrix.smul_apply]
    have hd_eq (d : ℕ) (hd : d ∈ range (P.natDegree + 1)) :
        P.coeff d * (‖p‖ ^ 2) ^ d * zMode ρ 1 1 m j l.1 p =
          ∑ i : Fin k, (P.coeff d * (R2 ^ d) i l) * zMode ρ 1 1 m j i.1 p := by
      have hd_lt : l.1 + d < k := by have := mem_range.mp hd; omega
      rw [mul_assoc, zernikeR2_pow_mul_zernikeAnnularMode hρ₀ hρ₁ m k j p d l hd_lt, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [eval_eq_sum_range, sum_mul, sum_congr rfl hd_eq, sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_mul, haev i]
  have h1 : (C (2 / (b₀ - a₀)) * X - C ((b₀ + a₀) / (b₀ - a₀))).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hdeg (n : ℕ) : (scaledChebyshevT a₀ b₀ n).natDegree ≤ n := (natDegree_comp_le).trans (by
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]; simpa using Nat.mul_le_mul_left n h1)
  rw [zernikeNCCMatrix_def]; dsimp only; rw [hR2_eq, sum_mul]
  simp_rw [mul_assoc]
  have hterm (n : ℕ) (hn : n ∈ range (Nlam + 1)) :
      lam n * ((scaledChebyshevT a₀ b₀ n).eval (‖p‖ ^ 2) * zMode ρ 1 1 m j l.1 p) =
        ∑ i : Fin k, (lam n * (aeval R2 (scaledChebyshevT a₀ b₀ n)) i l) *
          zMode ρ 1 1 m j i.1 p := by
    rw [hpoly _ ((hdeg n).trans (Nat.lt_succ_iff.mp (mem_range.mp hn))), mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_mul, Matrix.sum_apply]; simp
/-- Single backward step `(b₁, b₂) ↦ (c • 1 + 2 * (b₁ * M) - b₂, b₁)` of Clenshaw's algorithm. -/
def zernikeNCCClenshawStep {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (c : ℝ)
    (b : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ := (c • 1 + 2 * (b.1 * M) - b.2, b.1)
theorem zernikeNCCClenshawStep_def {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (c : ℝ)
    (b : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) :
    zernikeNCCClenshawStep M c b = (c • 1 + 2 * (b.1 * M) - b.2, b.1) := by rfl
/-- Auxiliary backward state pair for Clenshaw's matrix Chebyshev recurrence. -/
def zernikeNCCClenshawAux {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (c : ℕ → ℝ) :
    ℕ → ℕ → Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ
  | _, 0 => (0, 0)
  | r, s + 1 => zernikeNCCClenshawStep M (c (r + 1)) (zernikeNCCClenshawAux M c (r + 1) s)
@[simp] theorem zernikeNCCClenshawAux_zero {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (c : ℕ → ℝ)
    (r : ℕ) : zernikeNCCClenshawAux M c r 0 = (0, 0) := by rfl
@[simp] theorem zernikeNCCClenshawAux_succ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (c : ℕ → ℝ)
    (r s : ℕ) : zernikeNCCClenshawAux M c r (s + 1) =
      zernikeNCCClenshawStep M (c (r + 1)) (zernikeNCCClenshawAux M c (r + 1) s) := by rfl
/-- Clenshaw's backward recurrence evaluating `zernikeNCCMatrix ρ a₀ b₀ m k Nlam lam`. -/
def zernikeNCCClenshaw (ρ a₀ b₀ : ℝ) (m k Nlam : ℕ) (lam : ℕ → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  let Xm := of fun i l : Fin k ↦ semiclassicalJacobiMatrix (1 - ρ ^ 2)⁻¹ 1 1 m i.1 l.1
  let M := aeval (1 - (1 - ρ ^ 2) • Xm) (C (2 / (b₀ - a₀)) * X - C ((b₀ + a₀) / (b₀ - a₀)))
  let b := zernikeNCCClenshawAux M lam 0 Nlam; lam 0 • 1 + b.1 * M - b.2
theorem zernikeNCCClenshaw_def (ρ a₀ b₀ : ℝ) (m k Nlam : ℕ) (lam : ℕ → ℝ) :
    zernikeNCCClenshaw ρ a₀ b₀ m k Nlam lam =
      let Xm := of fun i l : Fin k ↦ semiclassicalJacobiMatrix (1 - ρ ^ 2)⁻¹ 1 1 m i.1 l.1
      let M := aeval (1 - (1 - ρ ^ 2) • Xm) (C (2 / (b₀ - a₀)) * X - C ((b₀ + a₀) / (b₀ - a₀)))
      let b := zernikeNCCClenshawAux M lam 0 Nlam; lam 0 • 1 + b.1 * M - b.2 := by rfl
/-- Exact equivalence between `zernikeNCCClenshaw` and `zernikeNCCMatrix`. -/
theorem zernikeNCCClenshaw_eq (ρ a₀ b₀ : ℝ) (m k Nlam : ℕ) (lam : ℕ → ℝ) :
    zernikeNCCClenshaw ρ a₀ b₀ m k Nlam lam = zernikeNCCMatrix ρ a₀ b₀ m k Nlam lam := by
  rw [zernikeNCCClenshaw_def, zernikeNCCMatrix_def]; dsimp only
  set Xm := of fun i l : Fin k ↦ semiclassicalJacobiMatrix (1 - ρ ^ 2)⁻¹ 1 1 m i.1 l.1
  set M := aeval (1 - (1 - ρ ^ 2) • Xm) (C (2 / (b₀ - a₀)) * X - C ((b₀ + a₀) / (b₀ - a₀)))
  let A := zernikeNCCClenshawAux M lam; let TM (n : ℕ) := aeval M (Chebyshev.T ℝ n)
  have hrec (r : ℕ) : TM (r + 2) = 2 * M * TM (r + 1) - TM r := by
    dsimp [TM]; rw [Chebyshev.T_add_two, map_sub, map_mul, map_mul, map_ofNat, aeval_X]
  have haux (s : ℕ) : ∀ r : ℕ, (A r s).1 * TM (r + 1) - (A r s).2 * TM r =
      ∑ j ∈ range s, lam (r + (j + 1)) • TM (r + (j + 1)) := by
    induction s with
    | zero => intro r; simp [A]
    | succ s ih =>
      intro r; simp only [A, zernikeNCCClenshawAux_succ, zernikeNCCClenshawStep_def]
      rw [sum_range_succ', Nat.add_zero, show (lam (r + 1) • (1 : Matrix (Fin k) (Fin k) ℝ) +
          2 * ((A (r + 1) s).1 * M) - (A (r + 1) s).2) * TM (r + 1) - (A (r + 1) s).1 * TM r =
        lam (r + 1) • TM (r + 1) + ((A (r + 1) s).1 * TM (r + 2) -
          (A (r + 1) s).2 * TM (r + 1)) by rw [hrec r]; noncomm_ring, ih (r + 1), add_comm]
      congr 1; refine sum_congr rfl fun j _ ↦ ?_
      rw [show r + 1 + (j + 1) = r + (j + 1 + 1) by omega]
  have h0 := haux Nlam 0; have hT0 : TM 0 = 1 := by simp [TM]
  simp only [zero_add, hT0, show TM 1 = M by simp [TM], mul_one] at h0; dsimp only [TM] at h0 hT0
  simp_rw [scaledChebyshevT_def, aeval_comp]
  rw [sum_range_succ', hT0, ← h0, add_sub_assoc, add_comm (lam 0 • 1)]
/-- Non-vacuous witness on `Ω_{1/2}` (`ρ = 1/2`, `lam = -1`, `(m, j) = (1, 1)`, `k = 2`). -/
theorem zernikeHelmholtz_witness : (-zernikeHelmholtzMatrix (1 / 2) (-1) 1 2).PosDef ∧
    IsUnit (zernikeHelmholtzMatrix (1 / 2) (-1) 1 2) ∧
    ∃! u : Fin 2 → ℝ, zernikeHelmholtzMatrix (1 / 2) (-1) 1 2 *ᵥ u = ![1, 0] ∧ u ≠ 0 ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), (‖p‖ = 1 / 2 ∨ ‖p‖ = 1) →
        (∑ l : Fin 2, u l * weightedZernikeAnnularOne (1 / 2) 1 1 l.1 p) = 0) := by
  set A := zernikeHelmholtzMatrix (1 / 2) (-1) 1 2
  have hU : IsUnit A := isUnit_zernikeHelmholtzMatrix (by norm_num) (by norm_num) (by norm_num) 1 2
  have hmul : A *ᵥ (A⁻¹ *ᵥ ![1, 0]) = ![1, 0] := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hU), one_mulVec]
  refine ⟨neg_zernikeHelmholtzMatrix_posDef (by norm_num) (by norm_num) (by norm_num) 1 2, hU,
    A⁻¹ *ᵥ ![1, 0], ⟨hmul, fun h0 ↦ ?_, fun p hp ↦ sum_eq_zero fun l _ ↦ ?_⟩,
    fun v ⟨hv, _, _⟩ ↦ mulVec_injective_of_isUnit hU (hv.trans hmul.symm)⟩
  · rw [h0, mulVec_zero] at hmul; exact one_ne_zero (congrFun hmul 0).symm
  · exact hp.elim (fun h1 ↦ by simp [h1]) fun h2 ↦ by simp [h2]
end Papers.arxiv_2310_07541
