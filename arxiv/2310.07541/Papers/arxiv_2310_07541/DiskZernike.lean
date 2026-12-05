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

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Papers.arxiv_2310_07541.ChebyshevFourier
public import Papers.arxiv_2310_07541.ZernikeAnnular

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Classical and Scaled Disk Zernike Polynomials, Lowering, and Single-Band Laplacian

Formalization of the real-valued generalised disk Zernike polynomials (`annulus-ops.tex`, lines
861–885) built from `Polynomial.orthonormalJacobiPoly` (`P^{(b,m)}_k`), their 2D weighted unit-disk
orthogonality, and the scaled disk cell lowering ($R^{(2)}_{m,(0)}$, bandwidth three) and Laplacian
($\tilde{D}^{(2)}_{m,(0)}$, bandwidth one) recurrence operators (`annulus-ops.tex`, lines 1529–1558)
of `arXiv:2310.07541v2` under standard Lean axioms.

## Main declarations

* Classical and scaled disk Zernike polynomials (`lines 861–885, 1529–1540`): `zernikeDiskMode`,
  `zernikeDiskMode_eq_inv_sqrt_mul_jacobiPoly`, `zernikeDiskPoly`, `scaledZernikeDiskMode`,
  `zernikeDiskMvPoly`, `eval_zernikeDiskMvPoly`, `totalDegree_zernikeDiskMvPoly_le`,
  `unitDiskDomain`, `diskInner`, `diskInner_zernikeDiskMode_eq`,
  `diskInner_zernikeDiskMode_eq_zero`, `diskInner_zernikeDiskMode_self_pos`,
  `diskInner_zernikeDiskPoly_eq_zero`.
* Disk lowering matrix $R^{(2)}_{m,(0)}$ and single-band scaled disk Laplacian
  $\tilde{D}^{(2)}_{m,(0)}$ (`lines 1540–1558`): `zernikeDiskLoweringMatrix`,
  `zernikeDiskLoweringMatrix_eq_zero`, `isBanded_zernikeDiskLoweringMatrix`,
  `orthonormalJacobiPoly_zero_eq_sum_zernikeDiskLoweringMatrix`,
  `zernikeDiskMode_eq_sum_lowering`, `scaledZernikeDiskMode_eq_sum_lowering`,
  `scaledZernikeDiskLaplacianMatrix`, `scaledZernikeDiskLaplacianMatrix_eq_zero`,
  `scaledZernikeDiskLaplacianMatrix_succ_pos`, `isBanded_scaledZernikeDiskLaplacianMatrix`,
  `isBanded_scaledZernikeDiskHelmholtzMatrix`, `isBanded_zernikeAnnularHelmholtzMatrix`,
  `laplacian_zernikeDiskMode`, `laplacian_scaledZernikeDiskMode`.

## Source correspondence

`annulus-ops.tex` (`arXiv:2310.07541v2`): real-valued generalised disk
Zernike polynomials $Z^{(b)}_{n,m,j}(x,y) = Y_{m,j}(x,y) P^{(b,m)}_{(n-m)/2}(2r^2-1)$ and unit-disk
orthogonality (lines 407, 861–885); scaled disk Zernike polynomials $\tilde{\mathbf{Z}}^{(b)}$,
lowering $R^{(2)}_{m,(0)}$, single-band Laplacian $\tilde{D}^{(2)}_{m,(0)}$, and Helmholtz block
bandwidths (lines 1529–1558).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_07541

open Finset InnerProductSpace Laplacian MeasureTheory Polynomial Real
open Matrix (of of_apply IsBanded)
open Set (Icc_prod_Icc EqOn)
open intervalIntegral (integral_deriv_smul_comp_of_deriv_nonneg integral_of_le integral_congr
  integral_comp_neg mul_integral_comp_mul_left)
open scoped Matrix Polynomial Real

local notation "Euclid2" => EuclideanSpace ℝ (Fin 2)

/-! ### Classical and Scaled Disk Zernike Basis (`lines 861–885, 1529–1540`) -/

/-- Classical disk Zernike radial mode $Z^{(b)}_{m+2k,m,j}(p) = Y_{m,j}(p) P_k^{(b,m)}(2\|p\|^2-1)$
on $\mathbb{R}^2$, where $P_k^{(b,m)}$ denotes `Polynomial.orthonormalJacobiPoly b m k`. -/
def zernikeDiskMode (b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planarHarmonicY m j p * (Polynomial.orthonormalJacobiPoly b m k).eval (2 * ‖p‖ ^ 2 - 1)
theorem zernikeDiskMode_def (b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) :
    zernikeDiskMode b m j k = fun p ↦ planarHarmonicY m j p *
      (Polynomial.orthonormalJacobiPoly b m k).eval (2 * ‖p‖ ^ 2 - 1) := by rfl
@[simp, grind =] theorem zernikeDiskMode_apply (b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    zernikeDiskMode b m j k p =
      planarHarmonicY m j p * (Polynomial.orthonormalJacobiPoly b m k).eval (2 * ‖p‖ ^ 2 - 1) := by
  rfl

/-- Bridge expressing `zernikeDiskMode` via classical unnormalized `Polynomial.jacobiPoly`. -/
theorem zernikeDiskMode_eq_inv_sqrt_mul_jacobiPoly (b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    zernikeDiskMode b m j k p = (Real.sqrt (Polynomial.jacobiNormSq b m k))⁻¹ *
      (planarHarmonicY m j p * (Polynomial.jacobiPoly ℝ b m k).eval (2 * ‖p‖ ^ 2 - 1)) := by
  rw [zernikeDiskMode_apply, Polynomial.orthonormalJacobiPoly_def, eval_mul, eval_C]; ring

/-- Total-degree classical disk Zernike polynomial $Z^{(b)}_{n,m,j}(p)$. -/
def zernikeDiskPoly (b : ℝ) (n m : ℕ) (j : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  zernikeDiskMode b m j ((n - m) / 2) p
theorem zernikeDiskPoly_def (b : ℝ) (n m : ℕ) (j : Fin 2) :
    zernikeDiskPoly b n m j = fun p ↦ zernikeDiskMode b m j ((n - m) / 2) p := by rfl
@[simp, grind =] theorem zernikeDiskPoly_apply (b : ℝ) (n m : ℕ) (j : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    zernikeDiskPoly b n m j p = zernikeDiskMode b m j ((n - m) / 2) p := by rfl
@[simp] theorem zernikeDiskPoly_add_two_mul (b : ℝ) (m k : ℕ) (j : Fin 2) :
    zernikeDiskPoly b (m + 2 * k) m j = zernikeDiskMode b m j k := by
  ext p; rw [zernikeDiskPoly_apply, Nat.add_sub_cancel_left, Nat.mul_div_right k (by decide)]

/-- Scaled disk Zernike radial mode
$\tilde{Z}^{(b)}_{m+2k,m,j}(p) = Z^{(b)}_{m+2k,m,j}(\rho^{-1} p)$ on the disk cell of radius
$\rho$. -/
def scaledZernikeDiskMode (ρ b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  zernikeDiskMode b m j k (ρ⁻¹ • p)
theorem scaledZernikeDiskMode_def (ρ b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) :
    scaledZernikeDiskMode ρ b m j k = fun p ↦ zernikeDiskMode b m j k (ρ⁻¹ • p) := by rfl
@[simp, grind =] theorem scaledZernikeDiskMode_apply (ρ b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    scaledZernikeDiskMode ρ b m j k p = zernikeDiskMode b m j k (ρ⁻¹ • p) := by rfl
@[simp] theorem scaledZernikeDiskMode_one (b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) :
    scaledZernikeDiskMode 1 b m j k = zernikeDiskMode b m j k := by
  ext p; simp

/-- Formal `MvPolynomial (Fin 2) ℝ` lift of `zernikeDiskMode` in Cartesian coordinates. -/
def zernikeDiskMvPoly (b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) : MvPolynomial (Fin 2) ℝ :=
  planarHarmonicMvPoly m j *
    eval₂ MvPolynomial.C (MvPolynomial.C 2 * MvPolynomial.normSq (Fin 2) ℝ - 1)
      (Polynomial.orthonormalJacobiPoly b m k)
theorem zernikeDiskMvPoly_def (b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) :
    zernikeDiskMvPoly b m j k = planarHarmonicMvPoly m j *
      eval₂ MvPolynomial.C (MvPolynomial.C 2 * MvPolynomial.normSq (Fin 2) ℝ - 1)
        (Polynomial.orthonormalJacobiPoly b m k) := by rfl

/-- Evaluating `zernikeDiskMvPoly` at `p` agrees with `zernikeDiskMode`. -/
@[simp] theorem eval_zernikeDiskMvPoly (b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval p (zernikeDiskMvPoly b m j k) = zernikeDiskMode b m j k p := by
  rw [zernikeDiskMvPoly_def, zernikeDiskMode_apply, MvPolynomial.eval_mul,
    eval_planarHarmonicMvPoly, hom_eval₂ _ MvPolynomial.C (MvPolynomial.eval p),
    show (MvPolynomial.eval p).comp MvPolynomial.C = RingHom.id ℝ by ext; simp, eval₂_id]
  congr 2
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma totalDegree_le_of_isHomogeneous_disk {p : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) : p.totalDegree ≤ d :=
  Finset.sup_le fun _ hs ↦ by
    simpa [Finsupp.weight_apply, Finsupp.sum] using (hp (MvPolynomial.mem_support_iff.mp hs)).le

/-- Total-degree bound `totalDegree (zernikeDiskMvPoly b m j k) ≤ m + 2 * k`. -/
theorem totalDegree_zernikeDiskMvPoly_le (b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) :
    (zernikeDiskMvPoly b m j k).totalDegree ≤ m + 2 * k := by
  rw [zernikeDiskMvPoly_def]
  set P := Polynomial.orthonormalJacobiPoly b m k
  set q := MvPolynomial.C (2 : ℝ) * MvPolynomial.normSq (Fin 2) ℝ - 1
  have hq : q.totalDegree ≤ 2 := (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact totalDegree_le_of_isHomogeneous_disk (MvPolynomial.isHomogeneous_normSq _ _)))
    (by simp))
  have h2 : (eval₂ MvPolynomial.C q P).totalDegree ≤ 2 * P.natDegree := by
    rw [eval₂_eq_sum_range]; refine MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ ?_
    have hi_le := Nat.lt_succ_iff.mp (mem_range.mp hi)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow q i).trans ((Nat.mul_le_mul_left i hq).trans (by omega))
  have h3 : P.natDegree ≤ k := by
    dsimp only [P]; rw [Polynomial.orthonormalJacobiPoly_def]
    exact (natDegree_C_mul_le _ _).trans (Polynomial.natDegree_jacobiPoly_le ℝ b m k)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
    (totalDegree_le_of_isHomogeneous_disk (isHomogeneous_planarHarmonicMvPoly m j))
    (h2.trans (by omega)))

/-- Smoothness of `zernikeDiskMode b m j k` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_zernikeDiskMode (b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (zernikeDiskMode b m j k) := by
  rw [show zernikeDiskMode b m j k =
      fun p : Euclid2 ↦ MvPolynomial.eval p (zernikeDiskMvPoly b m j k) from
    funext fun p ↦ (eval_zernikeDiskMvPoly b m j k p).symm]
  exact (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap (zernikeDiskMvPoly b m j k)).contDiff

/-- Smoothness of `scaledZernikeDiskMode ρ b m j k` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_scaledZernikeDiskMode (ρ b : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (scaledZernikeDiskMode ρ b m j k) :=
  (contDiff_zernikeDiskMode b m j k).comp (contDiff_id.const_smul ρ⁻¹)

/-- The closed unit disk `{p ∈ ℝ² | ‖p‖ ≤ 1}`. -/
def unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)) := {p | ‖p‖ ≤ 1}
theorem unitDiskDomain_def :
    unitDiskDomain = {p : EuclideanSpace ℝ (Fin 2) | ‖p‖ ≤ 1} := by rfl
@[simp, grind =] theorem mem_unitDiskDomain_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ unitDiskDomain ↔ ‖p‖ ≤ 1 := by rfl

/-- Weighted `L²` inner product on the unit disk with weight `(1 - ‖p‖ ^ 2) ^ b`. -/
def diskInner (b : ℝ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ p in unitDiskDomain, f p * g p * (1 - ‖p‖ ^ 2) ^ b
theorem diskInner_def (b : ℝ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    diskInner b f g = ∫ p in unitDiskDomain, f p * g p * (1 - ‖p‖ ^ 2) ^ b := by rfl

private lemma integral_fourierMode_mul_eq (m ω : ℕ) (j s : Fin 2)
    (hmj : ¬ (m = 0 ∧ j = 0)) (hωs : ¬ (ω = 0 ∧ s = 0)) :
    ∫ θ in -π..π, fourierMode m j θ * fourierMode ω s θ =
      if (m, j) = (ω, s) then (if m = 0 then 2 * π else π) else 0 := by
  simp_rw [fourierMode_apply]
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-π) π :=
    hf.intervalIntegrable _ _
  have hcos (k : ℤ) : ∫ θ in -π..π, cos (k * θ) = if k = 0 then 2 * π else 0 := by
    split_ifs with hk; · subst hk; simp; ring
    have hc := mul_integral_comp_mul_left (f := cos) (a := -π) (b := π) (k : ℝ)
    rw [integral_cos, mul_neg, sin_neg, sub_neg_eq_add, sin_int_mul_pi, add_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left (Int.cast_ne_zero.mpr hk)
  have h_sc (a c : ℕ) : ∫ θ in -π..π, sin (a * θ) * cos (c * θ) = 0 := by
    have hneg := integral_comp_neg (f := fun θ ↦ sin (a * θ) * cos (c * θ)) (a := -π) (b := π)
    simp only [mul_neg, sin_neg, cos_neg, neg_mul, neg_neg, intervalIntegral.integral_neg] at hneg
    linarith
  have hprod (sgn : ℝ) (g : ℝ → ℝ) (hg : ∀ θ, g θ = (1 / 2) *
      (cos (((m : ℤ) - ω : ℤ) * θ) + sgn * cos (((m : ℤ) + ω : ℤ) * θ))) :
      ∫ θ in -π..π, g θ = (1 / 2) * ((if (m : ℤ) - ω = 0 then 2 * π else 0) +
        sgn * (if (m : ℤ) + ω = 0 then 2 * π else 0)) := by
    rw [funext hg, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hi (by fun_prop)) (hi (by fun_prop)), intervalIntegral.integral_const_mul, hcos, hcos]
  fin_cases j <;> fin_cases s <;> dsimp only
  · have hm0 : m ≠ 0 := fun h ↦ hmj ⟨h, rfl⟩; have hω0 : ω ≠ 0 := fun h ↦ hωs ⟨h, rfl⟩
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

private lemma radial_disk_integral_eq {b : ℝ} (hb : -1 < b) (m k l : ℕ) :
    ∫ r in (0 : ℝ)..1, r * ((1 - r ^ 2) ^ b * (r ^ m * r ^ m *
      ((Polynomial.orthonormalJacobiPoly b m k).eval (2 * r ^ 2 - 1) *
        (Polynomial.orthonormalJacobiPoly b m l).eval (2 * r ^ 2 - 1)))) =
      (2 : ℝ) ^ (-(b + (m : ℝ) + 2)) * if k = l then 1 else 0 := by
  let phi : ℝ → ℝ := fun r ↦ 2 * r ^ 2 - 1
  let phi' : ℝ → ℝ := fun r ↦ 4 * r
  let g : ℝ → ℝ := fun x ↦ Polynomial.jacobiWeight b m x *
    (Polynomial.orthonormalJacobiPoly b m k).eval x *
      (Polynomial.orthonormalJacobiPoly b m l).eval x
  have hsub := integral_deriv_smul_comp_of_deriv_nonneg (f := phi) (f' := phi') (g := g)
    (by fun_prop)
    (fun r _ ↦ (((hasDerivAt_pow 2 r).const_mul 2).sub_const 1).congr_deriv (by dsimp [phi']; ring))
    (fun r hr ↦ by rw [min_eq_left zero_le_one] at hr; dsimp [phi']; linarith [hr.1])
  rw [show phi 0 = -1 by dsimp [phi]; norm_num, show phi 1 = 1 by dsimp [phi]; norm_num] at hsub
  have hg_int : ∫ x in (-1 : ℝ)..1, g x = if k = l then 1 else 0 :=
    Polynomial.integral_orthonormalJacobiPoly_mul_intervalIntegral hb
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) k l
  have hpow : (2 : ℝ) ^ (-(b + (m : ℝ) + 2)) * ((2 : ℝ) ^ b * (2 : ℝ) ^ (m : ℝ) * 4) = 1 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← rpow_add two_pos, ← rpow_add two_pos,
      ← rpow_add two_pos, show -(b + (m : ℝ) + 2) + (b + (m : ℝ) + 2) = 0 by ring, rpow_zero]
  rw [integral_congr fun r hr ↦ show r * ((1 - r ^ 2) ^ b * (r ^ m * r ^ m *
      ((Polynomial.orthonormalJacobiPoly b m k).eval (phi r) *
        (Polynomial.orthonormalJacobiPoly b m l).eval (phi r)))) =
      (2 : ℝ) ^ (-(b + (m : ℝ) + 2)) * (phi' r • g (phi r)) by
    rw [Set.uIcc_of_le zero_le_one] at hr
    have h1 : (1 - phi r) ^ b = (2 : ℝ) ^ b * (1 - r ^ 2) ^ b := by
      rw [show 1 - phi r = 2 * (1 - r ^ 2) by dsimp [phi]; ring,
        mul_rpow zero_le_two (by nlinarith [hr.1, hr.2])]
    have h2 : (1 + phi r) ^ (m : ℝ) = (2 : ℝ) ^ (m : ℝ) * (r ^ m * r ^ m) := by
      rw [show 1 + phi r = 2 * r ^ 2 by dsimp [phi]; ring,
        mul_rpow zero_le_two (sq_nonneg r), rpow_natCast (r ^ 2) m]
      ring
    dsimp only [g, phi', smul_eq_mul]; rw [Polynomial.jacobiWeight_def, h1, h2]
    linear_combination r * ((1 - r ^ 2) ^ b * (r ^ m * r ^ m *
      ((Polynomial.orthonormalJacobiPoly b m k).eval (phi r) *
        (Polynomial.orthonormalJacobiPoly b m l).eval (phi r)))) * hpow.symm,
    intervalIntegral.integral_const_mul,
    show (fun x ↦ phi' x • g (phi x)) = fun x ↦ phi' x • (g ∘ phi) x from rfl, hsub, hg_int]

/-- Weighted `L²` inner product formula for classical disk Zernike modes on `{p | ‖p‖ ≤ 1}`. -/
theorem diskInner_zernikeDiskMode_eq {b : ℝ} (hb : -1 < b) (m ω : ℕ) (j s : Fin 2)
    (hmj : ¬ (m = 0 ∧ j = 0)) (hωs : ¬ (ω = 0 ∧ s = 0)) (k l : ℕ) :
    diskInner b (zernikeDiskMode b m j k) (zernikeDiskMode b ω s l) =
      if (m, j, k) = (ω, s, l) then
        (if m = 0 then 2 * Real.pi else Real.pi) * (2 : ℝ) ^ (-(b + (m : ℝ) + 2))
      else 0 := by
  set Z := zernikeDiskMode b
  let fC : ℂ → ℝ := fun z ↦ Z m j k (complexToEuclid z) * Z ω s l (complexToEuclid z) *
    (1 - ‖z‖ ^ 2) ^ b
  have hmap := complexToEuclidLIE.measurePreserving.setIntegral_preimage_emb
    complexToEuclidLIE.toHomeomorph.measurableEmbedding
    (fun p ↦ Z m j k p * Z ω s l p * (1 - ‖p‖ ^ 2) ^ b) unitDiskDomain
  rw [show complexToEuclidLIE ⁻¹' unitDiskDomain = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1} by
    ext z; simp [unitDiskDomain]] at hmap
  simp only [coe_complexToEuclidLIE, norm_complexToEuclid] at hmap
  rw [diskInner_def, ← hmap, ← Complex.integral_comp_polarCoord_symm_Icc fC 0 le_rfl]
  simp_rw [TauCeti.add_polarCoord_symm_eq_circleMap]
  rw [(Icc_prod_Icc (0 : ℝ) 1 (-π) π).symm, Measure.volume_eq_prod]
  let gR : ℝ → ℝ := fun r ↦ r * ((1 - r ^ 2) ^ b * (r ^ m * r ^ ω *
    ((Polynomial.orthonormalJacobiPoly b m k).eval (2 * r ^ 2 - 1) *
      (Polynomial.orthonormalJacobiPoly b ω l).eval (2 * r ^ 2 - 1))))
  let gΘ : ℝ → ℝ := fun θ ↦ fourierMode m j θ * fourierMode ω s θ
  have hcongr : EqOn (fun p : ℝ × ℝ ↦ p.1 • fC (circleMap 0 p.1 p.2)) (fun p ↦ gR p.1 * gΘ p.2)
      (Set.Icc 0 1 ×ˢ Set.Icc (-π) π) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩; let v : Euclid2 := !₂[r * cos θ, r * sin θ]
    have hcirc : complexToEuclid (circleMap 0 r θ) = v := by
      ext i; fin_cases i <;> simp [v, circleMap, complexToEuclid_apply_zero,
        complexToEuclid_apply_one]
    have hnormθ : ‖circleMap 0 r θ‖ = r := by simp [abs_of_nonneg hr.1]
    have hnormv : ‖v‖ = r := by rw [← hcirc, norm_complexToEuclid, hnormθ]
    dsimp only [fC, gR, gΘ, Z, smul_eq_mul]
    rw [hcirc, zernikeDiskMode_apply, zernikeDiskMode_apply, hnormv, hnormθ,
      ← pow_mul_fourierMode_eq_planarHarmonicY, ← pow_mul_fourierMode_eq_planarHarmonicY]; ring
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hcongr,
    setIntegral_prod_mul gR gΘ (Set.Icc 0 1) (Set.Icc (-π) π),
    show (∫ θ in Set.Icc (-π) π, gΘ θ) =
      if (m, j) = (ω, s) then (if m = 0 then 2 * π else π) else 0 by
      rw [integral_Icc_eq_integral_Ioc, ← integral_of_le (by linarith [pi_pos] : -π ≤ π)]
      exact integral_fourierMode_mul_eq m ω j s hmj hωs]
  by_cases hmj_eq : (m, j) = (ω, s)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmj_eq; simp only [↓reduceIte, Prod.mk.injEq, true_and]
    rw [integral_Icc_eq_integral_Ioc, ← integral_of_le zero_le_one,
      radial_disk_integral_eq hb m k l]
    split_ifs <;> ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmj_eq, mul_zero,
      ite_eq_right_iff.mpr fun h ↦
        absurd (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1) hmj_eq]

/-- Orthogonality of distinct classical disk Zernike modes on `{p | ‖p‖ ≤ 1}` for `-1 < b`. -/
theorem diskInner_zernikeDiskMode_eq_zero {b : ℝ} (hb : -1 < b) {m ω : ℕ} {j s : Fin 2}
    (hmj : ¬ (m = 0 ∧ j = 0)) (hωs : ¬ (ω = 0 ∧ s = 0)) {k l : ℕ}
    (hne : (m, j, k) ≠ (ω, s, l)) :
    diskInner b (zernikeDiskMode b m j k) (zernikeDiskMode b ω s l) = 0 := by
  rw [diskInner_zernikeDiskMode_eq hb m ω j s hmj hωs k l]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- Strict positivity of the squared `L²` norm of `zernikeDiskMode` for `(m, j) ≠ (0, 0)`. -/
theorem diskInner_zernikeDiskMode_self_pos {b : ℝ} (hb : -1 < b) (m : ℕ) (j : Fin 2)
    (hmj : ¬ (m = 0 ∧ j = 0)) (k : ℕ) :
    0 < diskInner b (zernikeDiskMode b m j k) (zernikeDiskMode b m j k) := by
  rw [diskInner_zernikeDiskMode_eq hb m m j j hmj hmj k k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  exact mul_pos (by split_ifs <;> linarith [pi_pos]) (rpow_pos_of_pos two_pos _)

/-- Total-degree 2D unit-disk orthogonality of `zernikeDiskPoly` for distinct admissible triples. -/
theorem diskInner_zernikeDiskPoly_eq_zero {b : ℝ} (hb : -1 < b) {n m ν ω : ℕ} {j s : Fin 2}
    (hn : IsAdmissibleZernikeIndex n m j) (hν : IsAdmissibleZernikeIndex ν ω s)
    (hne : (n, m, j) ≠ (ν, ω, s)) :
    diskInner b (zernikeDiskPoly b n m j) (zernikeDiskPoly b ν ω s) = 0 := by
  rw [zernikeDiskPoly_def, zernikeDiskPoly_def]
  rw [isAdmissibleZernikeIndex_iff] at hn hν
  refine diskInner_zernikeDiskMode_eq_zero hb
    (fun ⟨hm0, hj0⟩ ↦ absurd (hj0.symm.trans (hn.2.2 hm0)) (by decide))
    (fun ⟨hω0, hs0⟩ ↦ absurd (hs0.symm.trans (hν.2.2 hω0)) (by decide)) fun heq ↦ hne ?_
  obtain ⟨rfl, h2⟩ := Prod.mk.inj heq; obtain ⟨rfl, hdiv⟩ := Prod.mk.inj h2
  obtain ⟨k₁, hk₁⟩ := hn.2.1; obtain ⟨k₂, hk₂⟩ := hν.2.1
  exact Prod.ext (by have := hn.1; have := hν.1; omega) rfl

/-! ### Disk Lowering $R^{(2)}_{m,(0)}$ and Single-Band Laplacian $\tilde{D}^{(2)}_{m,(0)}$ -/

private def zernikeDiskLoweringUnnorm (m i k : ℕ) : ℝ :=
  if i = k then
    (((k : ℝ) + m + 1) * ((k : ℝ) + m + 2)) / ((2 * (k : ℝ) + m + 1) * (2 * (k : ℝ) + m + 2))
  else if i + 1 = k then
    -2 * ((k : ℝ) + m) * ((k : ℝ) + m + 1) / ((2 * (k : ℝ) + m) * (2 * (k : ℝ) + m + 2))
  else if i + 2 = k then
    (((k : ℝ) + m - 1) * ((k : ℝ) + m)) / ((2 * (k : ℝ) + m) * (2 * (k : ℝ) + m + 1))
  else 0

private lemma zernikeDiskLoweringUnnorm_eq_zero (m : ℕ) {i k : ℕ} (hik : k < i ∨ i + 2 < k) :
    zernikeDiskLoweringUnnorm m i k = 0 := by
  rcases hik with h | h <;> unfold zernikeDiskLoweringUnnorm <;> split_ifs <;> first | rfl | omega

/-- Orthonormal disk lowering connection matrix $R^{(2)}_{m,(0)}$ expanding
`orthonormalJacobiPoly 0 m k` in `orthonormalJacobiPoly 2 m i`. -/
def zernikeDiskLoweringMatrix (m i k : ℕ) : ℝ :=
  Real.sqrt (Polynomial.jacobiNormSq 2 m i) / Real.sqrt (Polynomial.jacobiNormSq 0 m k) *
    (if i = k then
      (((k : ℝ) + m + 1) * ((k : ℝ) + m + 2)) / ((2 * (k : ℝ) + m + 1) * (2 * (k : ℝ) + m + 2))
    else if i + 1 = k then
      -2 * ((k : ℝ) + m) * ((k : ℝ) + m + 1) / ((2 * (k : ℝ) + m) * (2 * (k : ℝ) + m + 2))
    else if i + 2 = k then
      (((k : ℝ) + m - 1) * ((k : ℝ) + m)) / ((2 * (k : ℝ) + m) * (2 * (k : ℝ) + m + 1))
    else 0)
theorem zernikeDiskLoweringMatrix_def (m i k : ℕ) :
    zernikeDiskLoweringMatrix m i k =
      Real.sqrt (Polynomial.jacobiNormSq 2 m i) / Real.sqrt (Polynomial.jacobiNormSq 0 m k) *
        (if i = k then
          (((k : ℝ) + m + 1) * ((k : ℝ) + m + 2)) /
            ((2 * (k : ℝ) + m + 1) * (2 * (k : ℝ) + m + 2))
        else if i + 1 = k then
          -2 * ((k : ℝ) + m) * ((k : ℝ) + m + 1) / ((2 * (k : ℝ) + m) * (2 * (k : ℝ) + m + 2))
        else if i + 2 = k then
          (((k : ℝ) + m - 1) * ((k : ℝ) + m)) / ((2 * (k : ℝ) + m) * (2 * (k : ℝ) + m + 1))
        else 0) := by rfl
@[simp, grind =] theorem zernikeDiskLoweringMatrix_apply (m i k : ℕ) :
    zernikeDiskLoweringMatrix m i k =
      Real.sqrt (Polynomial.jacobiNormSq 2 m i) / Real.sqrt (Polynomial.jacobiNormSq 0 m k) *
        (if i = k then
          (((k : ℝ) + m + 1) * ((k : ℝ) + m + 2)) /
            ((2 * (k : ℝ) + m + 1) * (2 * (k : ℝ) + m + 2))
        else if i + 1 = k then
          -2 * ((k : ℝ) + m) * ((k : ℝ) + m + 1) / ((2 * (k : ℝ) + m) * (2 * (k : ℝ) + m + 2))
        else if i + 2 = k then
          (((k : ℝ) + m - 1) * ((k : ℝ) + m)) / ((2 * (k : ℝ) + m) * (2 * (k : ℝ) + m + 1))
        else 0) := by rfl

private lemma zernikeDiskLoweringMatrix_eq_unnorm (m i k : ℕ) :
    zernikeDiskLoweringMatrix m i k =
      Real.sqrt (Polynomial.jacobiNormSq 2 m i) / Real.sqrt (Polynomial.jacobiNormSq 0 m k) *
        zernikeDiskLoweringUnnorm m i k := rfl

/-- Three-band upper-triangular vanishing of `zernikeDiskLoweringMatrix`. -/
theorem zernikeDiskLoweringMatrix_eq_zero (m : ℕ) {i k : ℕ} (hik : k < i ∨ i + 2 < k) :
    zernikeDiskLoweringMatrix m i k = 0 := by
  rw [zernikeDiskLoweringMatrix_eq_unnorm, zernikeDiskLoweringUnnorm_eq_zero m hik, mul_zero]

/-- Every `N × N` leading block of `zernikeDiskLoweringMatrix` satisfies `IsBanded 0 2`. -/
theorem isBanded_zernikeDiskLoweringMatrix (m N : ℕ) :
    (of fun i k : Fin N ↦ zernikeDiskLoweringMatrix m i.1 k.1).IsBanded 0 2 := by
  rw [Matrix.isBanded_def]
  intro i k hik; exact zernikeDiskLoweringMatrix_eq_zero m (by omega)

private lemma jacobiPoly_alpha_step {a : ℝ} (ha : 0 ≤ a) (m n : ℕ) :
    Polynomial.jacobiPoly ℝ a m (n + 1) =
      C (((n : ℝ) + a + m + 2) / (2 * (n : ℝ) + a + m + 3)) *
          Polynomial.jacobiPoly ℝ (a + 1) m (n + 1) -
        C (((n : ℝ) + m + 1) / (2 * (n : ℝ) + a + m + 3)) *
          Polynomial.jacobiPoly ℝ (a + 1) m n := by
  set d : ℝ := 2 * (n : ℝ) + a + m + 3
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hcl := Polynomial.jacobiPoly_param_shift_alpha_cleared (K := ℝ) (a + 1) m n
  rw [add_sub_cancel_right, show 2 * ((n : ℝ) + 1) + (a + 1) + m = d by dsimp [d]; ring,
    show (n : ℝ) + 1 + (a + 1) + m = (n : ℝ) + a + m + 2 by ring,
    show (n : ℝ) + 1 + (m : ℝ) = (n : ℝ) + m + 1 by ring] at hcl
  have hmul := congrArg (C d⁻¹ * ·) hcl
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul, mul_sub, ← mul_assoc,
    ← mul_assoc, ← map_mul, ← map_mul, inv_mul_eq_div, inv_mul_eq_div] at hmul
  exact hmul

private lemma jacobiPoly_zero_eq_sum_unnorm (m k : ℕ) :
    Polynomial.jacobiPoly ℝ 0 m k = ∑ i ∈ range (k + 1),
      C (zernikeDiskLoweringUnnorm m i k) * Polynomial.jacobiPoly ℝ 2 m i := by
  rcases k with _ | _ | n
  · rw [sum_range_one]; unfold zernikeDiskLoweringUnnorm
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Polynomial.jacobiPoly_zero,
      Polynomial.jacobiPoly_zero, Nat.cast_zero]
    have h1 : (0 : ℝ) + m + 1 ≠ 0 := by positivity
    have h2 : 2 * (0 : ℝ) + m + 2 ≠ 0 := by positivity
    have hc : (((0 : ℝ) + m + 1) * ((0 : ℝ) + m + 2)) /
        ((2 * (0 : ℝ) + m + 1) * (2 * (0 : ℝ) + m + 2)) = 1 := by field_simp; ring
    rw [hc, map_one, one_mul]
  · rw [sum_range_succ, sum_range_one, jacobiPoly_alpha_step le_rfl m 0, zero_add,
      jacobiPoly_alpha_step zero_le_one m 0, show (1 : ℝ) + 1 = 2 by norm_num,
      Polynomial.jacobiPoly_zero ℝ 1 m, ← Polynomial.jacobiPoly_zero ℝ 2 m]
    have hgrp : ∀ (x y z w : ℝ) (P₀ P₁ : ℝ[X]),
        C x * (C y * P₁ - C z * P₀) - C w * P₀ = C (-x * z - w) * P₀ + C (x * y) * P₁ :=
      fun x y z w P₀ P₁ ↦ by simp only [map_sub, map_neg, map_mul]; ring
    rw [hgrp]
    congr 1
    · congr 2; unfold zernikeDiskLoweringUnnorm
      simp only [Nat.zero_ne_one, ↓reduceIte, zero_add, Nat.cast_one, Nat.cast_zero]
      have : (2 + (m : ℝ)) ≠ 0 := by positivity
      have : (3 + (m : ℝ)) ≠ 0 := by positivity
      have : (4 + (m : ℝ)) ≠ 0 := by positivity
      field_simp; ring
    · congr 2; unfold zernikeDiskLoweringUnnorm
      simp only [↓reduceIte, Nat.cast_zero]
      have : (3 + (m : ℝ)) ≠ 0 := by positivity
      have : (4 + (m : ℝ)) ≠ 0 := by positivity
      field_simp; ring
  · have hzero : ∑ i ∈ range n,
        C (zernikeDiskLoweringUnnorm m i (n + 2)) * Polynomial.jacobiPoly ℝ 2 m i = 0 :=
      sum_eq_zero fun i hi ↦ by
        rw [zernikeDiskLoweringUnnorm_eq_zero m (Or.inr (by have := mem_range.mp hi; omega)),
          map_zero, zero_mul]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, hzero, zero_add,
      jacobiPoly_alpha_step le_rfl m (n + 1), show (0 : ℝ) + 1 = 1 by norm_num,
      jacobiPoly_alpha_step zero_le_one m (n + 1), jacobiPoly_alpha_step zero_le_one m n,
      show (1 : ℝ) + 1 = 2 by norm_num]
    have hgrp : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (P₀ P₁ P₂ : ℝ[X]),
        C a₁ * (C a₂ * P₂ - C b₂ * P₁) - C b₁ * (C a₃ * P₁ - C b₃ * P₀) =
          C (b₁ * b₃) * P₀ + C (-a₁ * b₂ - b₁ * a₃) * P₁ + C (a₁ * a₂) * P₂ :=
      fun _ _ _ _ _ _ _ _ _ ↦ by simp only [map_sub, map_neg, map_mul]; ring
    rw [hgrp]
    have d0 : (2 * (n : ℝ) + m + 4) ≠ 0 := by positivity
    have d1 : (2 * (n : ℝ) + m + 5) ≠ 0 := by positivity
    have d2 : (2 * (n : ℝ) + m + 6) ≠ 0 := by positivity
    congr 1
    · congr 1
      · congr 2; unfold zernikeDiskLoweringUnnorm
        simp only [show ¬ (n = n + 2) by omega, show ¬ (n + 1 = n + 2) by omega, ↓reduceIte,
          Nat.cast_add, Nat.cast_one]
        field_simp; ring
      · congr 2; unfold zernikeDiskLoweringUnnorm
        simp only [show ¬ (n + 1 = n + 2) by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        field_simp; ring
    · congr 2; unfold zernikeDiskLoweringUnnorm
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
      field_simp; ring

/-- Exact three-term connection expansion of `orthonormalJacobiPoly 0 m k` in
`orthonormalJacobiPoly 2 m i`. -/
theorem orthonormalJacobiPoly_zero_eq_sum_zernikeDiskLoweringMatrix (m k : ℕ) :
    Polynomial.orthonormalJacobiPoly 0 m k = ∑ i ∈ range (k + 1),
      C (zernikeDiskLoweringMatrix m i k) * Polynomial.orthonormalJacobiPoly 2 m i := by
  rw [Polynomial.orthonormalJacobiPoly_def, jacobiPoly_zero_eq_sum_unnorm m k, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hs2 : Real.sqrt (Polynomial.jacobiNormSq 2 m i) ≠ 0 :=
    (Real.sqrt_pos.mpr (Polynomial.jacobiNormSq_pos (by norm_num : (-1 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) i)).ne'
  rw [zernikeDiskLoweringMatrix_eq_unnorm, Polynomial.orthonormalJacobiPoly_def,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  congr 2; field_simp [hs2]

/-- Lowering expansion of classical disk Zernike `(0)` modes in `(2)` modes. -/
theorem zernikeDiskMode_eq_sum_lowering (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    zernikeDiskMode 0 m j k p = ∑ i ∈ range (k + 1),
      zernikeDiskLoweringMatrix m i k * zernikeDiskMode 2 m j i p := by
  rw [zernikeDiskMode_apply, orthonormalJacobiPoly_zero_eq_sum_zernikeDiskLoweringMatrix m k,
    eval_finsetSum, mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [eval_mul, eval_C, zernikeDiskMode_apply]; ring

/-- Lowering expansion of scaled disk Zernike `(0)` modes in scaled `(2)` modes. -/
theorem scaledZernikeDiskMode_eq_sum_lowering (ρ : ℝ) (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    scaledZernikeDiskMode ρ 0 m j k p = ∑ i ∈ range (k + 1),
      zernikeDiskLoweringMatrix m i k * scaledZernikeDiskMode ρ 2 m j i p :=
  zernikeDiskMode_eq_sum_lowering m j k (ρ⁻¹ • p)

private lemma derivative_jacobiPoly_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (Polynomial.jacobiPoly ℝ α β (n + 1)).derivative =
      C (((n : ℝ) + α + β + 2) / 2) * Polynomial.jacobiPoly ℝ (α + 1) (β + 1) n := by
  set J := Polynomial.jacobiPoly ℝ α β (n + 1)
  set P := J.derivative
  have hdeg : P.natDegree ≤ n :=
    (Polynomial.natDegree_derivative_le J).trans
      (Nat.sub_le_sub_right (Polynomial.natDegree_jacobiPoly_le ℝ α β (n + 1)) 1)
  have hreg : ∀ d < n, (d : ℝ) + n + (α + 1) + (β + 1) + 1 ≠ 0 := fun d _ ↦ by linarith
  have hodeJ := congrArg Polynomial.derivative (Polynomial.jacobiPoly_ode ℝ α β (n + 1))
  simp only [derivative_zero, derivative_add, derivative_mul, derivative_sub, derivative_one,
    derivative_X_pow, derivative_C, derivative_X, zero_sub, mul_one] at hodeJ
  have hodeP : (1 - X ^ 2) * P.derivative.derivative +
      (C ((β + 1) - (α + 1)) - C ((α + 1) + (β + 1) + 2) * X) * P.derivative +
      C ((n : ℝ) * ((n : ℝ) + (α + 1) + (β + 1) + 1)) * P = 0 := by
    dsimp only [P]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_sub, map_mul, map_ofNat,
      map_one] at hodeJ ⊢
    linear_combination hodeJ
  rw [Polynomial.eq_C_mul_jacobiPoly_of_ode (α + 1) (β + 1) n hreg hdeg hodeP]
  congr 2
  have hch := Ring.choose_smul_choose (α + β + 2 * ((n : ℝ) + 1)) (Nat.le_succ n)
  rw [nsmul_eq_mul, Nat.choose_succ_self_right, show (n + 1) - n = 1 by omega,
    Ring.choose_one_right, Nat.cast_add, Nat.cast_one,
    show α + β + 2 * ((n : ℝ) + 1) - n = (n : ℝ) + α + β + 2 by ring] at hch
  have hne := Polynomial.coeff_jacobiPoly_self_ne_zero (α + 1) (β + 1) n hreg
  rw [div_eq_iff hne]
  dsimp only [P, J]
  rw [coeff_derivative, Polynomial.coeff_jacobiPoly_self, Polynomial.coeff_jacobiPoly_self,
    Nat.cast_add, Nat.cast_one, show (α + 1) + (β + 1) + 2 * (n : ℝ) =
      α + β + 2 * ((n : ℝ) + 1) by ring]
  rw [pow_succ]; field_simp; linear_combination hch

private lemma jacobiPoly_disk_laplacian_poly (m k : ℕ) :
    8 * ((X + 1) * (Polynomial.jacobiPoly ℝ 0 m k).derivative.derivative +
      C ((m : ℝ) + 1) * (Polynomial.jacobiPoly ℝ 0 m k).derivative) =
      if k = 0 then 0 else
        C (4 * ((k : ℝ) + m) * ((k : ℝ) + m + 1)) * Polynomial.jacobiPoly ℝ 2 m (k - 1) := by
  cases k with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [derivative_jacobiPoly_succ (by norm_num : (-1 : ℝ) < 0)
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) n, show (0 : ℝ) + 1 = 1 by norm_num,
      show (n : ℝ) + 0 + (m : ℝ) + 2 = (n : ℝ) + m + 2 by ring, derivative_C_mul]
    have hsh := Polynomial.jacobiPoly_differential_shift (K := ℝ) 1 ((m : ℝ) + 1) n
    rw [show (1 : ℝ) + 1 = 2 by norm_num, add_sub_cancel_right] at hsh
    have h8 : (8 : ℝ[X]) = C 8 := (map_ofNat C 8).symm
    rw [h8, show (X + 1) * (C (((n : ℝ) + m + 2) / 2) *
          (Polynomial.jacobiPoly ℝ 1 ((m : ℝ) + 1) n).derivative) +
        C ((m : ℝ) + 1) * (C (((n : ℝ) + m + 2) / 2) *
          Polynomial.jacobiPoly ℝ 1 ((m : ℝ) + 1) n) =
        C (((n : ℝ) + m + 2) / 2) *
          ((X + 1) * (Polynomial.jacobiPoly ℝ 1 ((m : ℝ) + 1) n).derivative +
            C ((m : ℝ) + 1) * Polynomial.jacobiPoly ℝ 1 ((m : ℝ) + 1) n) by ring,
      hsh, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2; ring

/-- Single-band scaled disk Laplacian matrix $\tilde{D}^{(2)}_{m,(0)}$ for orthonormal disk Zernike
modes. -/
def scaledZernikeDiskLaplacianMatrix (ρ : ℝ) (m i k : ℕ) : ℝ :=
  if i + 1 = k then
    Real.sqrt (Polynomial.jacobiNormSq 2 m i) / Real.sqrt (Polynomial.jacobiNormSq 0 m k) *
      (4 * ((k : ℝ) + m) * ((k : ℝ) + m + 1) / ρ ^ 2)
  else 0
theorem scaledZernikeDiskLaplacianMatrix_def (ρ : ℝ) (m i k : ℕ) :
    scaledZernikeDiskLaplacianMatrix ρ m i k =
      if i + 1 = k then
        Real.sqrt (Polynomial.jacobiNormSq 2 m i) / Real.sqrt (Polynomial.jacobiNormSq 0 m k) *
          (4 * ((k : ℝ) + m) * ((k : ℝ) + m + 1) / ρ ^ 2)
      else 0 := by rfl
@[simp, grind =] theorem scaledZernikeDiskLaplacianMatrix_apply (ρ : ℝ) (m i k : ℕ) :
    scaledZernikeDiskLaplacianMatrix ρ m i k =
      if i + 1 = k then
        Real.sqrt (Polynomial.jacobiNormSq 2 m i) / Real.sqrt (Polynomial.jacobiNormSq 0 m k) *
          (4 * ((k : ℝ) + m) * ((k : ℝ) + m + 1) / ρ ^ 2)
      else 0 := by rfl

/-- Single-superdiagonal sparsity of `scaledZernikeDiskLaplacianMatrix`. -/
theorem scaledZernikeDiskLaplacianMatrix_eq_zero (ρ : ℝ) (m : ℕ) {i k : ℕ} (hik : i + 1 ≠ k) :
    scaledZernikeDiskLaplacianMatrix ρ m i k = 0 := by
  rw [scaledZernikeDiskLaplacianMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hik]

/-- Strict positivity of the superdiagonal entries `(i, i + 1)` when `ρ ≠ 0`. -/
theorem scaledZernikeDiskLaplacianMatrix_succ_pos {ρ : ℝ} (hρ : ρ ≠ 0) (m i : ℕ) :
    0 < scaledZernikeDiskLaplacianMatrix ρ m i (i + 1) := by
  rw [scaledZernikeDiskLaplacianMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hm : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs2 := Real.sqrt_pos.mpr (Polynomial.jacobiNormSq_pos (by norm_num : (-1 : ℝ) < 2) hm i)
  have hs0 := Real.sqrt_pos.mpr
    (Polynomial.jacobiNormSq_pos (by norm_num : (-1 : ℝ) < 0) hm (i + 1))
  exact mul_pos (div_pos hs2 hs0) (div_pos (by push_cast; positivity) (sq_pos_of_ne_zero hρ))

/-- Every `N × N` leading block of `scaledZernikeDiskLaplacianMatrix` satisfies `IsBanded 0 1`
(bandwidth one: single nonzero superdiagonal). -/
theorem isBanded_scaledZernikeDiskLaplacianMatrix (ρ : ℝ) (m N : ℕ) :
    (of fun i k : Fin N ↦ scaledZernikeDiskLaplacianMatrix ρ m i.1 k.1).IsBanded 0 1 := by
  rw [Matrix.isBanded_def]
  intro i k hik; exact scaledZernikeDiskLaplacianMatrix_eq_zero ρ m (by omega)

/-- Every `N × N` leading block of the disk Helmholtz operator $\tilde{D}^{(2)}_{m,(0)} + \lambda
R^{(2)}_{m,(0)}$ satisfies `IsBanded 0 2` (bandwidth three). -/
theorem isBanded_scaledZernikeDiskHelmholtzMatrix (ρ lam : ℝ) (m N : ℕ) :
    (of fun i k : Fin N ↦ scaledZernikeDiskLaplacianMatrix ρ m i.1 k.1 +
      lam * zernikeDiskLoweringMatrix m i.1 k.1).IsBanded 0 2 := by
  rw [Matrix.isBanded_def]; intro i k hik; simp only [of_apply]
  rw [scaledZernikeDiskLaplacianMatrix_eq_zero ρ m (by omega),
    zernikeDiskLoweringMatrix_eq_zero m (by omega), mul_zero, add_zero]

/-- Every `N × N` leading block of the annular Helmholtz operator
$D^{\rho,(2,2)}_{m,(0,0)} + \lambda R^{\rho,(2,2)}_{m,(0,0)}$ satisfies `IsBanded 0 4`
(bandwidth five). -/
theorem isBanded_zernikeAnnularHelmholtzMatrix {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (lam : ℝ) (m N : ℕ) :
    (of fun i k : Fin N ↦ zernikeUnweightedLaplacianMatrix ρ 0 0 m i.1 k.1 +
      lam * zernikeUnweightedLoweringMatrix ρ m i.1 k.1).IsBanded 0 4 := by
  rw [Matrix.isBanded_def]; intro i k hik; simp only [of_apply]
  rw [zernikeUnweightedLaplacianMatrix_eq_zero hρ₀ hρ₁ (by norm_num) (by norm_num) m (by omega),
    zernikeUnweightedLoweringMatrix_eq_zero hρ₀ hρ₁ m (by omega), mul_zero, add_zero]

/-- Exact planar Laplacian of classical unit-disk Zernike modes `zernikeDiskMode 0 m j k`. -/
theorem laplacian_zernikeDiskMode (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (zernikeDiskMode 0 m j k) p = ∑ i ∈ range k,
      scaledZernikeDiskLaplacianMatrix 1 m i k * zernikeDiskMode 2 m j i p := by
  set J := Polynomial.jacobiPoly ℝ 0 m k
  set c₀ := (Real.sqrt (Polynomial.jacobiNormSq 0 m k))⁻¹
  let Q : ℝ[X] := J.comp (1 - C 2 * X)
  let raw : Euclid2 → ℝ := fun q ↦ planarHarmonicY m j q * Q.eval (annularTauEuclid 0 q)
  have hfn : zernikeDiskMode 0 m j k = c₀ • raw := by
    ext q; dsimp only [raw, Q, J, c₀, Pi.smul_apply, smul_eq_mul]
    rw [zernikeDiskMode_eq_inv_sqrt_mul_jacobiPoly]; congr 2
    simp only [eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X, annularTauEuclid_apply]
    congr 1; ring
  have hraw_smooth : ContDiff ℝ 2 raw := by
    have hc₀_ne : c₀ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr
      (Polynomial.jacobiNormSq_pos (by norm_num : (-1 : ℝ) < 0)
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) k)).ne'
    have hinv : raw = c₀⁻¹ • zernikeDiskMode 0 m j k := by
      rw [hfn, smul_smul, inv_mul_cancel₀ hc₀_ne, one_smul]
    rw [hinv]; exact contDiff_const.smul (contDiff_zernikeDiskMode 0 m j k)
  have hd_lin : (1 - C 2 * X : ℝ[X]).derivative = -C 2 := by simp
  have hQ1 : Q.derivative = -C 2 * J.derivative.comp (1 - C 2 * X) := by
    dsimp only [Q]; rw [derivative_comp, hd_lin, mul_comm]
  have hQ2 : Q.derivative.derivative = C 4 * J.derivative.derivative.comp (1 - C 2 * X) := by
    rw [hQ1, derivative_mul, derivative_neg, derivative_C, neg_zero, zero_mul, zero_add,
      derivative_comp, hd_lin, ← mul_assoc, neg_mul_neg, ← map_mul]
    congr 2; norm_num
  rw [hfn, InnerProductSpace.laplacian_smul c₀ hraw_smooth.contDiffAt, smul_eq_mul]
  dsimp only [raw]; rw [laplacian_planarHarmonicY_mul_eval_annularTauEuclid Q 0 m j p]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, inv_one, mul_one,
    map_one, annularTauEuclid_apply, div_one]
  set s : ℝ := 2 * ‖p‖ ^ 2 - 1
  have hs : 1 - 2 * (1 - ‖p‖ ^ 2) = s := by dsimp [s]; ring
  have htau : 1 - (1 - ‖p‖ ^ 2) = (s + 1) / 2 := by dsimp [s]; ring
  have hev : 4 * (-(C ((m : ℝ) + 1)) * Q.derivative +
      (1 - X) * Q.derivative.derivative).eval (1 - ‖p‖ ^ 2) =
      (8 * ((X + 1) * J.derivative.derivative + C ((m : ℝ) + 1) * J.derivative)).eval s := by
    rw [hQ2, hQ1]
    simp only [eval_add, eval_sub, eval_neg, eval_mul, eval_C, eval_X, eval_one, eval_comp,
      eval_ofNat, hs, htau]
    ring
  rw [mul_right_comm 4 (planarHarmonicY m j p), hev, jacobiPoly_disk_laplacian_poly m k]
  cases k with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_mul, eval_C]
    rw [sum_range_succ, sum_eq_zero fun i hi ↦ by
      rw [scaledZernikeDiskLaplacianMatrix_eq_zero 1 m (by have := mem_range.mp hi; omega),
        zero_mul], zero_add, scaledZernikeDiskLaplacianMatrix_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_pow, div_one,
      zernikeDiskMode_eq_inv_sqrt_mul_jacobiPoly]
    have hs2 : Real.sqrt (Polynomial.jacobiNormSq 2 m n) ≠ 0 :=
      (Real.sqrt_pos.mpr (Polynomial.jacobiNormSq_pos (by norm_num : (-1 : ℝ) < 2)
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) n)).ne'
    dsimp [s, c₀]; field_simp [hs2]

/-- Exact planar Laplacian of scaled disk Zernike modes `scaledZernikeDiskMode ρ 0 m j k`. -/
theorem laplacian_scaledZernikeDiskMode {ρ : ℝ} (hρ : ρ ≠ 0) (m : ℕ) (j : Fin 2) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (scaledZernikeDiskMode ρ 0 m j k) p = ∑ i ∈ range k,
      scaledZernikeDiskLaplacianMatrix ρ m i k * scaledZernikeDiskMode ρ 2 m j i p := by
  rw [scaledZernikeDiskMode_def,
    congrFun (TauCeti.laplacian_comp_smul_right ρ⁻¹ (zernikeDiskMode 0 m j k)) p,
    smul_eq_mul, laplacian_zernikeDiskMode m j k (ρ⁻¹ • p), mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [scaledZernikeDiskLaplacianMatrix_apply, scaledZernikeDiskMode_apply, one_pow, div_one]
  split_ifs
  · field_simp [hρ]
  · ring

end Papers.arxiv_2310_07541
