/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Child, Martin Widmer, "On Mahler's
   inequality and small integral generators of totally complex number fields", arXiv:2308.05188,
   https://arxiv.org/abs/2308.05188, DOI: https://doi.org/10.4064/aa230601-18-9. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2308_05188.QuadraticAndWitnesses
public import TauCeti.Analysis.Polynomial.L1Norm
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Vandermonde
import Papers.arxiv_2308_05188.PointConfiguration
import Papers.arxiv_2308_05188.PointConfigurationBasic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Mahler's Inequality for Complex Polynomials with Equal-Modulus Large Roots

This module formalizes Section 1's polynomial Mahler measure and discriminant results of Murray
Child and Martin Widmer, *On Mahler's inequality and small integral generators of totally complex
number fields* (`arXiv:2308.05188`, `main.tex`), including Mahler's
classical 1964 discriminant inequality and the improved exponent $2d - 3$ lifted from
`Papers.arxiv_2308_05188.PointConfiguration` (re-exporting Ruppert's quadratic observation and
concrete sharpness witnesses from `Papers.arxiv_2308_05188.QuadraticAndWitnesses`).

## Main declarations

* `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_pow_mul_mahlerMeasure_pow`,
  `Papers.arxiv_2308_05188.ComplexPoly.rpow_mul_norm_discr_le_mahlerMeasure_pow_mahler`:
  Mahler's classical 1964 inequality $M(f)^{2d - 2} \ge d^{-d} |\Delta_f|$.
* `Papers.arxiv_2308_05188.ComplexPoly.mahlerMeasure_le_l1Norm`,
  `Papers.arxiv_2308_05188.ComplexPoly.two_pow_neg_natDegree_mul_l1Norm_le_mahlerMeasure`:
  Mahler's $\ell^1$-norm bounds $2^{-d} \|f\|_1 \le M(f) \le \|f\|_1$.
* `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_pow_mul_l1Norm_pow`:
  Mahler's $\ell^1$-norm discriminant bound $|\Delta_f| \le d^d \|f\|_1^{2d - 2}$.
* `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_mul_mahlerMeasure_pow`,
  `Papers.arxiv_2308_05188.ComplexPoly.rpow_mul_norm_discr_le_mahlerMeasure_pow`,
  `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_mul_mahlerMeasure_pow_of_even`,
  `Papers.arxiv_2308_05188.ComplexPoly.rpow_mul_norm_discr_le_mahlerMeasure_pow_of_even`,
  `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_mul_mahlerMeasure_pow_of_prod`,
  `Papers.arxiv_2308_05188.ComplexPoly.rpow_mul_norm_discr_le_mahlerMeasure_pow_of_prod`,
  `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_mul_mahlerMeasure_pow_of_involution`:
  improved Mahler discriminant bounds $|\Delta_f| \le (2r)^{d(d-1)} M(f)^{2d - 3}$ for monic
  complex polynomials whose roots outside a closed disk of radius $r \ge 1$ occur in
  equal-modulus pairs.
* `Papers.arxiv_2308_05188.ComplexPoly.abs_discr_le_mul_mahlerMeasure_pow_of_no_real_root`,
  `Papers.arxiv_2308_05188.ComplexPoly.rpow_mul_abs_discr_le_mahlerMeasure_pow_of_no_real_root`:
  specialization to monic real polynomials having no real roots.
* `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_mul_l1Norm_pow`,
  `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_mul_l1Norm_pow_of_even`,
  `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_mul_l1Norm_pow_of_prod`:
  $\ell^1$ coefficient-norm bounds $|\Delta_f| \le (2r)^{d(d-1)} \|f\|_1^{2d - 3}$.

## Source correspondence

* `main.tex`, Section 1:
  * Theorem (`\label{thm:mahleroriginal}`, Mahler 1964):
    `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_pow_mul_mahlerMeasure_pow`,
    `Papers.arxiv_2308_05188.ComplexPoly.rpow_mul_norm_discr_le_mahlerMeasure_pow_mahler`.
  * Theorem:
    `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_mul_mahlerMeasure_pow`,
    `Papers.arxiv_2308_05188.ComplexPoly.rpow_mul_norm_discr_le_mahlerMeasure_pow`,
    `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_mul_mahlerMeasure_pow_of_even`,
    `Papers.arxiv_2308_05188.ComplexPoly.rpow_mul_norm_discr_le_mahlerMeasure_pow_of_even`,
    `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_mul_mahlerMeasure_pow_of_prod`,
    `Papers.arxiv_2308_05188.ComplexPoly.rpow_mul_norm_discr_le_mahlerMeasure_pow_of_prod`,
    `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_mul_mahlerMeasure_pow_of_involution`,
    `Papers.arxiv_2308_05188.ComplexPoly.abs_discr_le_mul_mahlerMeasure_pow_of_no_real_root`,
    `Papers.arxiv_2308_05188.ComplexPoly.rpow_mul_abs_discr_le_mahlerMeasure_pow_of_no_real_root`.
  * Mahler's $\ell^1$-norm inequalities (Equations `\label{ineq:L1norm}` and `\label{ineq:L1disc}`):
    `Papers.arxiv_2308_05188.ComplexPoly.mahlerMeasure_le_l1Norm`,
    `Papers.arxiv_2308_05188.ComplexPoly.two_pow_neg_natDegree_mul_l1Norm_le_mahlerMeasure`,
    `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_pow_mul_l1Norm_pow`.
  * Corollary:
    `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_mul_l1Norm_pow`,
    `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_mul_l1Norm_pow_of_even`,
    `Papers.arxiv_2308_05188.ComplexPoly.norm_discr_le_mul_l1Norm_pow_of_prod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_05188

namespace ComplexPoly

open Polynomial

section L1NormBounds

/-- **Mahler's $\ell^1$-norm upper bound (`ineq:L1norm`)**: for every complex polynomial `f`,
$M(f) \le \|f\|_1$. -/
theorem mahlerMeasure_le_l1Norm (f : ℂ[X]) : f.mahlerMeasure ≤ f.l1Norm :=
  f.mahlerMeasure_le_sum_norm_coeff.trans_eq (by rw [f.l1Norm_eq_sum_support, Polynomial.sum_def])

/-- **Mahler's $\ell^1$-norm lower bound**: for every complex polynomial `f` of natural degree
`d`, $\|f\|_1 \le 2^d M(f)$. -/
theorem l1Norm_le_two_pow_mul_mahlerMeasure (f : ℂ[X]) :
    f.l1Norm ≤ (2 : ℝ) ^ f.natDegree * f.mahlerMeasure := by
  rw [l1Norm_eq_sum_range]
  calc ∑ n ∈ Finset.range (f.natDegree + 1), ‖f.coeff n‖
      ≤ ∑ n ∈ Finset.range (f.natDegree + 1),
          ((f.natDegree.choose n : ℝ) * f.mahlerMeasure) :=
        Finset.sum_le_sum fun n _ ↦ f.norm_coeff_le_choose_mul_mahlerMeasure n
    _ = (∑ n ∈ Finset.range (f.natDegree + 1), (f.natDegree.choose n : ℝ)) * f.mahlerMeasure :=
        (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ f.natDegree * f.mahlerMeasure := by
        congr 1
        exact_mod_cast Nat.sum_range_choose f.natDegree

/-- **Mahler's $\ell^1$-norm lower bound (`ineq:L1norm`)**: for every complex polynomial `f` of
natural degree `d`, $2^{-d} \|f\|_1 \le M(f)$. -/
theorem two_pow_neg_natDegree_mul_l1Norm_le_mahlerMeasure (f : ℂ[X]) :
    (2 : ℝ) ^ (-(f.natDegree : ℝ)) * f.l1Norm ≤ f.mahlerMeasure := by
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  rw [Real.rpow_neg h2pos.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos h2pos _)]
  exact l1Norm_le_two_pow_mul_mahlerMeasure f

end L1NormBounds

section MahlerOriginal

private lemma vandermonde_root_diff_sq_le {d : ℕ} (hd : 1 ≤ d) (γ : Fin d → ℂ) :
    ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖γ i - γ j‖ ^ 2 ≤
      (d : ℝ) ^ d * (∏ i : Fin d, max 1 ‖γ i‖) ^ (2 * d - 2) := by
  let b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℂ
  let v : Fin d → EuclideanSpace ℂ (Fin d) :=
    fun i ↦ WithLp.toLp 2 (fun j : Fin d ↦ γ i ^ (j : ℕ))
  have hmat : b.toBasis.toMatrix v = (Matrix.vandermonde γ).transpose := by
    ext j i
    simp [b, v, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis,
      PiLp.basisFun_repr, Matrix.vandermonde]
  have hdet : b.toBasis.det v = ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (γ j - γ i) := by
    rw [Module.Basis.det_apply, hmat, Matrix.det_transpose, Matrix.det_vandermonde]
  have hdet_sq : ‖b.toBasis.det v‖ ^ 2 =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖γ i - γ j‖ ^ 2 := by
    rw [hdet, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev]
  have hhad := b.norm_det_le_prod_norm v
  have hhad_sq : ‖b.toBasis.det v‖ ^ 2 ≤ ∏ i : Fin d, ‖v i‖ ^ 2 := by
    calc ‖b.toBasis.det v‖ ^ 2
        ≤ (∏ i : Fin d, ‖v i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hhad 2
      _ = ∏ i : Fin d, ‖v i‖ ^ 2 := (Finset.prod_pow _ _ _).symm
  have hv_sq : ∀ i : Fin d, ‖v i‖ ^ 2 ≤ (d : ℝ) * (max 1 ‖γ i‖) ^ (2 * d - 2) := fun i ↦ by
    have hnorm : ‖v i‖ ^ 2 = ∑ j : Fin d, ‖(v i).ofLp j‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hnorm]
    calc ∑ j : Fin d, ‖(v i).ofLp j‖ ^ 2
        ≤ ∑ _j : Fin d, (max 1 ‖γ i‖) ^ (2 * d - 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp only [v]
          rw [norm_pow, ← pow_mul]
          have hle1 : ‖γ i‖ ^ ((j : ℕ) * 2) ≤ (max 1 ‖γ i‖) ^ ((j : ℕ) * 2) :=
            pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _
          have hle2 : (max 1 ‖γ i‖) ^ ((j : ℕ) * 2) ≤ (max 1 ‖γ i‖) ^ (2 * d - 2) :=
            pow_le_pow_right₀ (le_max_left 1 _) (by omega)
          exact hle1.trans hle2
      _ = (d : ℝ) * (max 1 ‖γ i‖) ^ (2 * d - 2) := by simp
  calc ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖γ i - γ j‖ ^ 2
      = ‖b.toBasis.det v‖ ^ 2 := hdet_sq.symm
    _ ≤ ∏ i : Fin d, ‖v i‖ ^ 2 := hhad_sq
    _ ≤ ∏ i : Fin d, ((d : ℝ) * (max 1 ‖γ i‖) ^ (2 * d - 2)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ hv_sq i
    _ = (d : ℝ) ^ d * (∏ i : Fin d, max 1 ‖γ i‖) ^ (2 * d - 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow]

/-- **Mahler's inequality (1964, `thm:mahleroriginal`)**: for any complex polynomial `f` of degree
`d ≥ 2`, $|\Delta_f| \le d^d M(f)^{2d - 2}$. -/
theorem norm_discr_le_pow_mul_mahlerMeasure_pow {f : ℂ[X]} (hd : 2 ≤ f.natDegree) :
    ‖f.discr‖ ≤ (f.natDegree : ℝ) ^ f.natDegree * f.mahlerMeasure ^ (2 * f.natDegree - 2) := by
  obtain ⟨γ, hγ⟩ := (exists_isRootEnumeration_iff_splits (L := ℂ)
    (f := f) (ι := Fin f.natDegree) (by simp)).mpr (by simpa using IsAlgClosed.splits f)
  have hdiscr := discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hγ
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hdiscr
  have hnorm_discr : ‖f.discr‖ = ‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2) *
      ∏ i : Fin f.natDegree, ∏ j ∈ Finset.Ioi i, ‖γ i - γ j‖ ^ 2 := by
    rw [hdiscr, norm_mul, norm_pow]
    congr 1
    rw [norm_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_prod]
    refine Finset.prod_congr rfl fun j _ ↦ norm_pow _ 2
  have hroots : f.roots = Finset.univ.val.map γ := by
    simpa [isRootEnumeration_iff] using hγ
  have hmahl : f.mahlerMeasure = ‖f.leadingCoeff‖ * ∏ i : Fin f.natDegree, max 1 ‖γ i‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hroots, Multiset.map_map,
      ← Finset.prod_eq_multiset_prod]
    rfl
  rw [hnorm_discr, hmahl, mul_pow]
  calc ‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2) *
        ∏ i : Fin f.natDegree, ∏ j ∈ Finset.Ioi i, ‖γ i - γ j‖ ^ 2
      ≤ ‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2) *
          ((f.natDegree : ℝ) ^ f.natDegree *
            (∏ i : Fin f.natDegree, max 1 ‖γ i‖) ^ (2 * f.natDegree - 2)) :=
        mul_le_mul_of_nonneg_left (vandermonde_root_diff_sq_le (by omega) γ) (by positivity)
    _ = (f.natDegree : ℝ) ^ f.natDegree *
          (‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2) *
            (∏ i : Fin f.natDegree, max 1 ‖γ i‖) ^ (2 * f.natDegree - 2)) := by ring

/-- **Mahler's inequality (1964, `thm:mahleroriginal`, real-power form)**: for any complex
polynomial `f` of degree `d ≥ 2`, $d^{-d} |\Delta_f| \le M(f)^{2d - 2}$. -/
theorem rpow_mul_norm_discr_le_mahlerMeasure_pow_mahler {f : ℂ[X]} (hd : 2 ≤ f.natDegree) :
    (f.natDegree : ℝ) ^ (-(f.natDegree : ℝ)) * ‖f.discr‖ ≤
      f.mahlerMeasure ^ (2 * f.natDegree - 2) := by
  have hd_pos : (0 : ℝ) < (f.natDegree : ℝ) := by exact_mod_cast (show 0 < f.natDegree by omega)
  rw [Real.rpow_neg hd_pos.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos hd_pos _)]
  exact norm_discr_le_pow_mul_mahlerMeasure_pow hd

/-- **Mahler's $\ell^1$-norm discriminant bound (`ineq:L1disc`)**: for any complex polynomial `f`
of degree `d ≥ 2`, $|\Delta_f| \le d^d \|f\|_1^{2d - 2}$. -/
theorem norm_discr_le_pow_mul_l1Norm_pow {f : ℂ[X]} (hd : 2 ≤ f.natDegree) :
    ‖f.discr‖ ≤ (f.natDegree : ℝ) ^ f.natDegree * f.l1Norm ^ (2 * f.natDegree - 2) := by
  have hm := norm_discr_le_pow_mul_mahlerMeasure_pow hd
  have hl1 : f.mahlerMeasure ^ (2 * f.natDegree - 2) ≤ f.l1Norm ^ (2 * f.natDegree - 2) :=
    pow_le_pow_left₀ f.mahlerMeasure_nonneg (mahlerMeasure_le_l1Norm f) _
  exact hm.trans (mul_le_mul_of_nonneg_left hl1 (by positivity))

end MahlerOriginal

section ComplexBridge

private lemma euclideanSpace_of_complex_norm (z : ℂ) :
    ‖Complex.orthonormalBasisOneI.repr z‖ = ‖z‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map z

private lemma euclideanSpace_of_complex_dist (z w : ℂ) :
    ‖Complex.orthonormalBasisOneI.repr z - Complex.orthonormalBasisOneI.repr w‖ = ‖z - w‖ := by
  rw [← map_sub, Complex.orthonormalBasisOneI.repr.norm_map]

private lemma monic_mahlerMeasure_eq_config {f : ℂ[X]} (hf : f.Monic)
    {γ : Fin f.natDegree → ℂ} (hγ : f.IsRootEnumeration γ) :
    f.mahlerMeasure =
      EuclideanConfig.mahlerMeasure (fun i ↦ Complex.orthonormalBasisOneI.repr (γ i)) := by
  have hroots : f.roots = Finset.univ.val.map γ := by
    simpa [isRootEnumeration_iff] using hγ
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hf.leadingCoeff, norm_one, one_mul,
    hroots, Multiset.map_map, ← Finset.prod_eq_multiset_prod, EuclideanConfig.mahlerMeasure_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [euclideanSpace_of_complex_norm]

private lemma monic_norm_discr_eq_config {f : ℂ[X]} (hf : f.Monic)
    {γ : Fin f.natDegree → ℂ} (hγ : f.IsRootEnumeration γ) :
    ‖f.discr‖ =
      EuclideanConfig.discrAbs (fun i ↦ Complex.orthonormalBasisOneI.repr (γ i)) := by
  have hdiscr := discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hγ
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hf.leadingCoeff, one_pow, one_mul] at hdiscr
  rw [hdiscr, norm_prod, EuclideanConfig.discrAbs_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [norm_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [norm_pow, euclideanSpace_of_complex_dist]

end ComplexBridge

section MainPolynomialTheorem

/-- **Involution form of Theorem `thm:mainresultformahler` (real-power form)**: for any monic
complex polynomial `f` of degree `d ≥ 2` with root enumeration `γ : Fin f.natDegree → ℂ`, if
`{i // r < ‖γ i‖}` ($r \ge 1$) admits a fixed-point-free modulus-preserving involution `τ`, then
$(2r)^{d(1 - d)} |\Delta_f| \le M(f)^{2d - 3}$. -/
theorem rpow_mul_norm_discr_le_mahlerMeasure_pow_of_involution {f : ℂ[X]} (hf : f.Monic)
    (hd : 2 ≤ f.natDegree) {γ : Fin f.natDegree → ℂ} (hγ : f.IsRootEnumeration γ)
    {r : ℝ} (hr : 1 ≤ r)
    (τ : {i : Fin f.natDegree // r < ‖γ i‖} → {i : Fin f.natDegree // r < ‖γ i‖})
    (hinv : Function.Involutive τ) (hne : ∀ x, τ x ≠ x)
    (hnorm : ∀ x, ‖γ (τ x).1‖ = ‖γ x.1‖) :
    (2 * r) ^ ((f.natDegree : ℝ) * (1 - (f.natDegree : ℝ))) * ‖f.discr‖ ≤
      f.mahlerMeasure ^ (2 * f.natDegree - 3) := by
  let u : Fin f.natDegree → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ Complex.orthonormalBasisOneI.repr (γ i)
  have hu_norm : ∀ i, ‖u i‖ = ‖γ i‖ := fun i ↦ euclideanSpace_of_complex_norm (γ i)
  let eDom : {i : Fin f.natDegree // r < ‖u i‖} ≃ {i : Fin f.natDegree // r < ‖γ i‖} :=
    Equiv.subtypeEquivRight fun i ↦ by rw [hu_norm i]
  let τ' : {i : Fin f.natDegree // r < ‖u i‖} → {i : Fin f.natDegree // r < ‖u i‖} :=
    fun x ↦ eDom.symm (τ (eDom x))
  have hτ'_inv : Function.Involutive τ' := fun x ↦ by
    dsimp [τ']
    rw [eDom.apply_symm_apply, hinv, eDom.symm_apply_apply]
  have hτ'_ne : ∀ x, τ' x ≠ x := fun x hx ↦
    hne (eDom x) (by simpa [τ'] using congrArg eDom hx)
  have hτ'_norm : ∀ x, ‖u (τ' x).1‖ = ‖u x.1‖ := fun x ↦ by
    rw [hu_norm, hu_norm]
    exact hnorm (eDom x)
  rw [monic_norm_discr_eq_config hf hγ, monic_mahlerMeasure_eq_config hf hγ]
  have hrpos : 0 < 2 * r := by linarith
  have hexp : (f.natDegree : ℝ) * (1 - (f.natDegree : ℝ)) =
      -((f.natDegree * (f.natDegree - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ f.natDegree), Nat.cast_one]
    ring
  rw [hexp, Real.rpow_neg hrpos.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos hrpos _)]
  exact EuclideanConfig.discrAbs_le_mul_mahlerMeasure_pow_of_involution
    hd u hr τ' hτ'_inv hτ'_ne hτ'_norm

/-- **Involution form of Theorem `thm:mainresultformahler`**: for any monic complex polynomial
`f` of degree `d ≥ 2` with root enumeration `γ : Fin f.natDegree → ℂ`, if `{i // r < ‖γ i‖}`
($r \ge 1$) admits a fixed-point-free modulus-preserving involution `τ`, then
$|\Delta_f| \le (2r)^{d(d - 1)} M(f)^{2d - 3}$. -/
theorem norm_discr_le_mul_mahlerMeasure_pow_of_involution {f : ℂ[X]} (hf : f.Monic)
    (hd : 2 ≤ f.natDegree) {γ : Fin f.natDegree → ℂ} (hγ : f.IsRootEnumeration γ)
    {r : ℝ} (hr : 1 ≤ r)
    (τ : {i : Fin f.natDegree // r < ‖γ i‖} → {i : Fin f.natDegree // r < ‖γ i‖})
    (hinv : Function.Involutive τ) (hne : ∀ x, τ x ≠ x)
    (hnorm : ∀ x, ‖γ (τ x).1‖ = ‖γ x.1‖) :
    ‖f.discr‖ ≤
      (2 * r) ^ (f.natDegree * (f.natDegree - 1)) * f.mahlerMeasure ^ (2 * f.natDegree - 3) := by
  have h := rpow_mul_norm_discr_le_mahlerMeasure_pow_of_involution hf hd hγ hr τ hinv hne hnorm
  have hrpos : 0 < 2 * r := by linarith
  have hexp : (f.natDegree : ℝ) * (1 - (f.natDegree : ℝ)) =
      -((f.natDegree * (f.natDegree - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ f.natDegree), Nat.cast_one]
    ring
  rwa [hexp, Real.rpow_neg hrpos.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos hrpos _)] at h

/-- **Theorem `thm:mainresultformahler` (real-power form)** for monic `f : ℂ[X]` of degree `d ≥ 2`:
$(2r)^{d(1 - d)} |\Delta_f| \le M(f)^{2d - 3}$. -/
theorem rpow_mul_norm_discr_le_mahlerMeasure_pow {p : ℕ} {f : ℂ[X]} (hf : f.Monic)
    (hd : 2 ≤ f.natDegree) {γ : Fin f.natDegree → ℂ} (hγ : f.IsRootEnumeration γ)
    {r : ℝ} (hr : 1 ≤ r)
    (ePair : Fin p × Fin 2 ≃ {i : Fin f.natDegree // r < ‖γ i‖})
    (hpair : ∀ i, ‖γ (ePair (i, 0)).1‖ = ‖γ (ePair (i, 1)).1‖) :
    (2 * r) ^ ((f.natDegree : ℝ) * (1 - (f.natDegree : ℝ))) * ‖f.discr‖ ≤
      f.mahlerMeasure ^ (2 * f.natDegree - 3) := by
  let u : Fin f.natDegree → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ Complex.orthonormalBasisOneI.repr (γ i)
  have hu_norm : ∀ i, ‖u i‖ = ‖γ i‖ := fun i ↦ euclideanSpace_of_complex_norm (γ i)
  let eDom : Fin p × Fin 2 ≃ {i : Fin f.natDegree // r < ‖u i‖} :=
    ePair.trans (Equiv.subtypeEquivRight fun i ↦ by rw [hu_norm i])
  have hpair' : ∀ i, ‖u (eDom (i, 0)).1‖ = ‖u (eDom (i, 1)).1‖ := fun i ↦ by
    rw [hu_norm, hu_norm]
    exact hpair i
  rw [monic_norm_discr_eq_config hf hγ, monic_mahlerMeasure_eq_config hf hγ]
  exact EuclideanConfig.rpow_mul_discrAbs_le_mahlerMeasure_pow hd u hr eDom hpair'

/-- **Theorem `thm:mainresultformahler` (root-enumeration paired form)**: if `f : ℂ[X]` is monic
of degree `d ≥ 2` with root enumeration `γ` and all roots of modulus strictly greater than `r ≥ 1`
occur in `p` equal-modulus pairs indexed by `ePair : Fin p × Fin 2 ≃ {i // r < ‖γ i‖}`, then
$|\Delta_f| \le (2r)^{d(d - 1)} M(f)^{2d - 3}$. -/
theorem norm_discr_le_mul_mahlerMeasure_pow {p : ℕ} {f : ℂ[X]} (hf : f.Monic)
    (hd : 2 ≤ f.natDegree) {γ : Fin f.natDegree → ℂ} (hγ : f.IsRootEnumeration γ)
    {r : ℝ} (hr : 1 ≤ r)
    (ePair : Fin p × Fin 2 ≃ {i : Fin f.natDegree // r < ‖γ i‖})
    (hpair : ∀ i, ‖γ (ePair (i, 0)).1‖ = ‖γ (ePair (i, 1)).1‖) :
    ‖f.discr‖ ≤
      (2 * r) ^ (f.natDegree * (f.natDegree - 1)) * f.mahlerMeasure ^ (2 * f.natDegree - 3) := by
  have h := rpow_mul_norm_discr_le_mahlerMeasure_pow hf hd hγ hr ePair hpair
  have hrpos : 0 < 2 * r := by linarith
  have hexp : (f.natDegree : ℝ) * (1 - (f.natDegree : ℝ)) =
      -((f.natDegree * (f.natDegree - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ f.natDegree), Nat.cast_one]
    ring
  rwa [hexp, Real.rpow_neg hrpos.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos hrpos _)] at h

private lemma monic_prod_pair_and_tail {p q : ℕ} (α₁ α₂ : Fin p → ℂ) (β : Fin q → ℂ) :
    ((∏ i : Fin p, (X - C (α₁ i)) * (X - C (α₂ i))) * ∏ j : Fin q, (X - C (β j))).Monic :=
  (monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (α₁ i)).mul (monic_X_sub_C (α₂ i))).mul
    (monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (β j))

private lemma natDegree_prod_pair_and_tail {p q : ℕ} (α₁ α₂ : Fin p → ℂ) (β : Fin q → ℂ) :
    ((∏ i : Fin p, (X - C (α₁ i)) * (X - C (α₂ i))) *
      ∏ j : Fin q, (X - C (β j))).natDegree = 2 * p + q := by
  have h1 : ∀ i : Fin p, ((X - C (α₁ i)) * (X - C (α₂ i))).Monic :=
    fun i ↦ (monic_X_sub_C (α₁ i)).mul (monic_X_sub_C (α₂ i))
  have hm1 : (∏ i : Fin p, (X - C (α₁ i)) * (X - C (α₂ i))).Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ h1 i
  have hm2 : (∏ j : Fin q, (X - C (β j))).Monic :=
    monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (β j)
  rw [natDegree_mul hm1.ne_zero hm2.ne_zero, natDegree_prod_of_monic _ _ fun i _ ↦ h1 i,
    natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (β j)]
  have hdeg1 : ∀ i : Fin p, ((X - C (α₁ i)) * (X - C (α₂ i))).natDegree = 2 := fun i ↦ by
    rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C]
  simp only [hdeg1, Finset.sum_const, Finset.card_fin, smul_eq_mul, natDegree_X_sub_C, mul_one]
  omega

/-- **Theorem `thm:mainresultformahler` (explicit factored real-power form)** for degree
`d = 2 * p + q ≥ 2`: $(2r)^{d(1 - d)} |\Delta_f| \le M(f)^{2d - 3}$. -/
theorem rpow_mul_norm_discr_le_mahlerMeasure_pow_of_prod {p q : ℕ} (hd : 2 ≤ 2 * p + q)
    {r : ℝ} (hr : 1 ≤ r) (α₁ α₂ : Fin p → ℂ) (β : Fin q → ℂ)
    (hpair : ∀ i, ‖α₁ i‖ = ‖α₂ i‖) (hbd : ∀ j, ‖β j‖ ≤ r) :
    let f : ℂ[X] :=
      (∏ i : Fin p, (X - C (α₁ i)) * (X - C (α₂ i))) * ∏ j : Fin q, (X - C (β j))
    (2 * r) ^ ((f.natDegree : ℝ) * (1 - (f.natDegree : ℝ))) * ‖f.discr‖ ≤
      f.mahlerMeasure ^ (2 * f.natDegree - 3) := by
  intro f
  let d := f.natDegree
  have hsum : 2 * p + q = d := (natDegree_prod_pair_and_tail α₁ α₂ β).symm
  let ePairSum : Fin p × Fin 2 ≃ Fin (p * 2) := finProdFinEquiv
  let e : (Fin p × Fin 2) ⊕ Fin q ≃ Fin d :=
    (ePairSum.sumCongr (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr (by omega)))
  let γ₀ : (Fin p × Fin 2) ⊕ Fin q → ℂ := fun x ↦ match x with
    | Sum.inl (i, 0) => α₁ i
    | Sum.inl (i, 1) => α₂ i
    | Sum.inr j => β j
  let γ : Fin d → ℂ := γ₀ ∘ e.symm
  have hf_eq : f = ∏ k : Fin d, (X - C (γ k)) := by
    have hprod_γ : (∏ k : Fin d, (X - C (γ k))) =
        ∏ x : (Fin p × Fin 2) ⊕ Fin q, (X - C (γ₀ x)) :=
      Equiv.prod_comp e.symm fun x ↦ (X - C (γ₀ x))
    rw [hprod_γ, Fintype.prod_sum_type, Fintype.prod_prod_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_) rfl
    rw [Fin.prod_univ_two]
  have hγ : f.IsRootEnumeration γ := by
    rw [isRootEnumeration_iff, Algebra.algebraMap_self, Polynomial.map_id, hf_eq]
    have hmul : (∏ k : Fin d, (X - C (γ k))) =
        ((Finset.univ.val.map γ).map fun a ↦ (X - C a)).prod := by
      rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod]
      rfl
    rw [hmul, roots_multiset_prod_X_sub_C]
  have hf_mon : f.Monic := monic_prod_pair_and_tail α₁ α₂ β
  let u : Fin d → EuclideanSpace ℝ (Fin 2) := fun k ↦ Complex.orthonormalBasisOneI.repr (γ k)
  let v : Fin p → EuclideanSpace ℝ (Fin 2) := fun i ↦ Complex.orthonormalBasisOneI.repr (α₁ i)
  let v' : Fin p → EuclideanSpace ℝ (Fin 2) := fun i ↦ Complex.orthonormalBasisOneI.repr (α₂ i)
  let w : Fin q → EuclideanSpace ℝ (Fin 2) := fun j ↦ Complex.orthonormalBasisOneI.repr (β j)
  rw [monic_norm_discr_eq_config hf_mon hγ, monic_mahlerMeasure_eq_config hf_mon hγ]
  have hrpos : 0 < 2 * r := by linarith
  have hexp : (d : ℝ) * (1 - (d : ℝ)) = -((d * (d - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  rw [hexp, Real.rpow_neg hrpos.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos hrpos _)]
  exact EuclideanConfig.discrAbs_le_mul_mahlerMeasure_pow_of_partition (by omega) u hr hsum e
    (v := v) (v' := v') (w := w)
    (fun i ↦ by simp [u, v, γ, γ₀]) (fun i ↦ by simp [u, v', γ, γ₀])
    (fun j ↦ by simp [u, w, γ, γ₀])
    (fun i ↦ by rw [euclideanSpace_of_complex_norm, euclideanSpace_of_complex_norm]; exact hpair i)
    (fun j ↦ by rw [euclideanSpace_of_complex_norm]; exact hbd j)

/-- **Theorem `thm:mainresultformahler` (explicit factored-polynomial form)**: let
$f(x) = \bigl(\prod_{i=1}^p (x - \alpha_i)(x - \alpha_i')\bigr)
\bigl(\prod_{j=1}^q (x - \beta_j)\bigr) \in \mathbb{C}[x]$
have degree $d = 2p + q \ge 2$, with $|\alpha_i| = |\alpha_i'|$ for all $i$ and $|\beta_j| \le r$
for all $j$ ($r \ge 1$). Then $|\Delta_f| \le (2r)^{d(d - 1)} M(f)^{2d - 3}$. -/
theorem norm_discr_le_mul_mahlerMeasure_pow_of_prod {p q : ℕ} (hd : 2 ≤ 2 * p + q)
    {r : ℝ} (hr : 1 ≤ r) (α₁ α₂ : Fin p → ℂ) (β : Fin q → ℂ)
    (hpair : ∀ i, ‖α₁ i‖ = ‖α₂ i‖) (hbd : ∀ j, ‖β j‖ ≤ r) :
    let f : ℂ[X] :=
      (∏ i : Fin p, (X - C (α₁ i)) * (X - C (α₂ i))) * ∏ j : Fin q, (X - C (β j))
    ‖f.discr‖ ≤
      (2 * r) ^ (f.natDegree * (f.natDegree - 1)) * f.mahlerMeasure ^ (2 * f.natDegree - 3) := by
  intro f
  have h := rpow_mul_norm_discr_le_mahlerMeasure_pow_of_prod hd hr α₁ α₂ β hpair hbd
  dsimp only at h
  have hdeg : 1 ≤ f.natDegree := by
    rw [natDegree_prod_pair_and_tail]
    omega
  have hrpos : 0 < 2 * r := by linarith
  have hexp : (f.natDegree : ℝ) * (1 - (f.natDegree : ℝ)) =
      -((f.natDegree * (f.natDegree - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hdeg, Nat.cast_one]
    ring
  rwa [hexp, Real.rpow_neg hrpos.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos hrpos _)] at h

/-- **Theorem `thm:mainresultformahler` (literal even-`m` form, real-power version)**: for even
`m ≤ d` (`d ≥ 2`), `r ≥ 1`, pairs `α₁ α₂ : Fin (m / 2) → ℂ` with `‖α₁ i‖ = ‖α₂ i‖`, and
`β : Fin (d - m) → ℂ` with `‖β j‖ ≤ r`, the monic polynomial
$(\prod_{i=1}^{m/2} (x - \alpha_i)(x - \alpha_i'))(\prod_{j=1}^{d-m} (x - \beta_j))$
satisfies $(2r)^{d(1 - d)} |\Delta_f| \le M(f)^{2d - 3}$. -/
theorem rpow_mul_norm_discr_le_mahlerMeasure_pow_of_even {m d : ℕ} (hm : Even m) (hmd : m ≤ d)
    (hd : 2 ≤ d) {r : ℝ} (hr : 1 ≤ r) (α₁ α₂ : Fin (m / 2) → ℂ) (β : Fin (d - m) → ℂ)
    (hpair : ∀ i, ‖α₁ i‖ = ‖α₂ i‖) (hbd : ∀ j, ‖β j‖ ≤ r) :
    let f : ℂ[X] :=
      (∏ i : Fin (m / 2), (X - C (α₁ i)) * (X - C (α₂ i))) *
        ∏ j : Fin (d - m), (X - C (β j))
    (2 * r) ^ ((d : ℝ) * (1 - (d : ℝ))) * ‖f.discr‖ ≤ f.mahlerMeasure ^ (2 * d - 3) := by
  intro f
  obtain ⟨p, hp⟩ := hm
  have hdeg_sum : 2 * (m / 2) + (d - m) = d := by omega
  have hdeg_f : f.natDegree = d := by
    rw [natDegree_prod_pair_and_tail, hdeg_sum]
  simpa [f, hdeg_f] using
    rpow_mul_norm_discr_le_mahlerMeasure_pow_of_prod (p := m / 2) (q := d - m) (hdeg_sum.symm ▸ hd)
      hr α₁ α₂ β hpair hbd

/-- **Theorem `thm:mainresultformahler` (literal even-`m` form)**: for even `m ≤ d` (`d ≥ 2`),
`r ≥ 1`, pairs `α₁ α₂ : Fin (m / 2) → ℂ` with `‖α₁ i‖ = ‖α₂ i‖`, and `β : Fin (d - m) → ℂ`
with `‖β j‖ ≤ r`, the monic polynomial
$(\prod_{i=1}^{m/2} (x - \alpha_i)(x - \alpha_i'))(\prod_{j=1}^{d-m} (x - \beta_j))$
satisfies $|\Delta_f| \le (2r)^{d(d - 1)} M(f)^{2d - 3}$. -/
theorem norm_discr_le_mul_mahlerMeasure_pow_of_even {m d : ℕ} (hm : Even m) (hmd : m ≤ d)
    (hd : 2 ≤ d) {r : ℝ} (hr : 1 ≤ r) (α₁ α₂ : Fin (m / 2) → ℂ) (β : Fin (d - m) → ℂ)
    (hpair : ∀ i, ‖α₁ i‖ = ‖α₂ i‖) (hbd : ∀ j, ‖β j‖ ≤ r) :
    let f : ℂ[X] :=
      (∏ i : Fin (m / 2), (X - C (α₁ i)) * (X - C (α₂ i))) *
        ∏ j : Fin (d - m), (X - C (β j))
    ‖f.discr‖ ≤ (2 * r) ^ (d * (d - 1)) * f.mahlerMeasure ^ (2 * d - 3) := by
  intro f
  obtain ⟨p, hp⟩ := hm
  have hdeg_sum : 2 * (m / 2) + (d - m) = d := by omega
  have hdeg_f : f.natDegree = d := by
    rw [natDegree_prod_pair_and_tail, hdeg_sum]
  simpa [f, hdeg_f] using
    norm_discr_le_mul_mahlerMeasure_pow_of_prod (p := m / 2) (q := d - m) (hdeg_sum.symm ▸ hd)
      hr α₁ α₂ β hpair hbd

/-- **Real polynomial with no real roots specialization**: if `f : ℝ[X]` is monic of degree
`d ≥ 2` and has no real roots (`∀ x : ℝ, f.eval x ≠ 0`), then all complex roots of `f` occur in
complex-conjugate pairs of equal modulus, so for any `r ≥ 1`,
$|\Delta_f| \le (2r)^{d(d - 1)} M(f_{\mathbb{C}})^{2d - 3}$. -/
theorem abs_discr_le_mul_mahlerMeasure_pow_of_no_real_root {f : ℝ[X]} (hf : f.Monic)
    (hd : 2 ≤ f.natDegree) (hno : ∀ x : ℝ, f.eval x ≠ 0) {r : ℝ} (hr : 1 ≤ r) :
    |f.discr| ≤
      (2 * r) ^ (f.natDegree * (f.natDegree - 1)) *
        (f.map (algebraMap ℝ ℂ)).mahlerMeasure ^ (2 * f.natDegree - 3) := by
  let fC : ℂ[X] := f.map (algebraMap ℝ ℂ)
  have hfC_mon : fC.Monic := hf.map (algebraMap ℝ ℂ)
  have hdeg : fC.natDegree = f.natDegree := hf.natDegree_map (algebraMap ℝ ℂ)
  have hdiscr_C : fC.discr = (f.discr : ℂ) := by
    simpa [fC] using hf.discr_map (algebraMap ℝ ℂ)
  have hnorm_discr : ‖fC.discr‖ = |f.discr| := by
    rw [hdiscr_C, Complex.norm_real, Real.norm_eq_abs]
  by_cases hdz : f.discr = 0
  · rw [hdz, abs_zero]
    exact mul_nonneg (by positivity) (pow_nonneg fC.mahlerMeasure_nonneg _)
  · have hfC_disc_ne : fC.discr ≠ 0 := by
      rw [hdiscr_C]
      exact_mod_cast hdz
    have hfC_sep : fC.Separable := hfC_mon.discr_ne_zero_iff.mp hfC_disc_ne
    obtain ⟨γ, hγ⟩ := (exists_isRootEnumeration_iff_splits (L := ℂ)
      (f := fC) (ι := Fin fC.natDegree) (by simp)).mpr (by simpa using IsAlgClosed.splits fC)
    have hγ_real_enum : f.IsRootEnumeration γ := by
      simpa [isRootEnumeration_iff, fC] using hγ
    have hγ_inj : Function.Injective γ :=
      (hγ.injective_iff_separable (by simp) hfC_mon.ne_zero).mpr hfC_sep
    have hroot : ∀ i, f.aeval (γ i) = 0 := fun i ↦ by
      have hi : γ i ∈ Set.range γ := ⟨i, rfl⟩
      rw [hγ_real_enum.range_eq_rootSet] at hi
      exact (mem_rootSet.mp hi).2
    have him_ne : ∀ i, (γ i).im ≠ 0 := fun i him ↦ by
      have hre : γ i = algebraMap ℝ ℂ (γ i).re := Complex.ext rfl him
      have hev : algebraMap ℝ ℂ (f.eval (γ i).re) = 0 := by
        calc algebraMap ℝ ℂ (f.eval (γ i).re)
            = f.aeval (algebraMap ℝ ℂ (γ i).re) :=
              (aeval_algebraMap_apply_eq_algebraMap_eval (γ i).re f).symm
          _ = f.aeval (γ i) := by rw [← hre]
          _ = 0 := hroot i
      exact hno (γ i).re ((algebraMap ℝ ℂ).injective (by simpa using hev))
    have hconj_root : ∀ i, star (γ i) ∈ Set.range γ := fun i ↦ by
      rw [hγ_real_enum.range_eq_rootSet]
      refine mem_rootSet.mpr ⟨hf.ne_zero, ?_⟩
      change f.aeval (starRingEnd ℂ (γ i)) = 0
      rw [aeval_conj, hroot i, map_zero]
    classical
    let τ₀ : Fin fC.natDegree → Fin fC.natDegree := fun i ↦ (hconj_root i).choose
    have hτ₀_spec : ∀ i, γ (τ₀ i) = star (γ i) := fun i ↦ (hconj_root i).choose_spec
    have hτ₀_inv : Function.Involutive τ₀ := fun i ↦ hγ_inj (by
      rw [hτ₀_spec, hτ₀_spec, star_star])
    have hτ₀_ne : ∀ i, τ₀ i ≠ i := fun i h ↦ by
      have hst : star (γ i) = γ i := by rw [← hτ₀_spec i, h]
      have him : (γ i).im = 0 := Complex.conj_eq_iff_im.mp (by simpa using hst)
      exact him_ne i him
    have hτ₀_norm : ∀ i, ‖γ (τ₀ i)‖ = ‖γ i‖ := fun i ↦ by
      rw [hτ₀_spec, norm_star]
    let τ : {i : Fin fC.natDegree // r < ‖γ i‖} → {i : Fin fC.natDegree // r < ‖γ i‖} :=
      fun x ↦ ⟨τ₀ x.1, by rw [hτ₀_norm x.1]; exact x.2⟩
    have hτ_inv : Function.Involutive τ := fun x ↦ Subtype.ext (hτ₀_inv x.1)
    have hτ_ne : ∀ x, τ x ≠ x := fun x hx ↦ hτ₀_ne x.1 (congrArg Subtype.val hx)
    have hτ_norm : ∀ x, ‖γ (τ x).1‖ = ‖γ x.1‖ := fun x ↦ hτ₀_norm x.1
    have hbound := norm_discr_le_mul_mahlerMeasure_pow_of_involution hfC_mon (hdeg ▸ hd) hγ hr τ
      hτ_inv hτ_ne hτ_norm
    rwa [hdeg, hnorm_discr] at hbound

/-- **Real polynomial with no real roots (`r = 1`, real-power form)**: if `f : ℝ[X]` is monic of
degree `d ≥ 2` and has no real roots, then
$2^{d(1 - d)} |\Delta_f| \le M(f_{\mathbb{C}})^{2d - 3}$. -/
theorem rpow_mul_abs_discr_le_mahlerMeasure_pow_of_no_real_root {f : ℝ[X]} (hf : f.Monic)
    (hd : 2 ≤ f.natDegree) (hno : ∀ x : ℝ, f.eval x ≠ 0) :
    (2 : ℝ) ^ ((f.natDegree : ℝ) * (1 - (f.natDegree : ℝ))) * |f.discr| ≤
      (f.map (algebraMap ℝ ℂ)).mahlerMeasure ^ (2 * f.natDegree - 3) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hexp : (f.natDegree : ℝ) * (1 - (f.natDegree : ℝ)) =
      -((f.natDegree * (f.natDegree - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ f.natDegree), Nat.cast_one]
    ring
  rw [hexp, Real.rpow_neg h2pos.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos h2pos _)]
  simpa using abs_discr_le_mul_mahlerMeasure_pow_of_no_real_root hf hd hno (r := 1) le_rfl

end MainPolynomialTheorem

section L1NormDiscriminantCorollary

/-- **Corollary `cor:L1normdisc` (root-enumeration form)**: for any monic `f : ℂ[X]` of degree
`d ≥ 2` whose roots of modulus `> r ≥ 1` occur in equal-modulus pairs indexed by
`ePair : Fin p × Fin 2 ≃ {i // r < ‖γ i‖}`,
$|\Delta_f| \le (2r)^{d(d - 1)} \|f\|_1^{2d - 3}$. -/
theorem norm_discr_le_mul_l1Norm_pow {p : ℕ} {f : ℂ[X]} (hf : f.Monic) (hd : 2 ≤ f.natDegree)
    {γ : Fin f.natDegree → ℂ} (hγ : f.IsRootEnumeration γ) {r : ℝ} (hr : 1 ≤ r)
    (ePair : Fin p × Fin 2 ≃ {i : Fin f.natDegree // r < ‖γ i‖})
    (hpair : ∀ i, ‖γ (ePair (i, 0)).1‖ = ‖γ (ePair (i, 1)).1‖) :
    ‖f.discr‖ ≤
      (2 * r) ^ (f.natDegree * (f.natDegree - 1)) * f.l1Norm ^ (2 * f.natDegree - 3) := by
  have hm := norm_discr_le_mul_mahlerMeasure_pow hf hd hγ hr ePair hpair
  have hl1 : f.mahlerMeasure ^ (2 * f.natDegree - 3) ≤ f.l1Norm ^ (2 * f.natDegree - 3) :=
    pow_le_pow_left₀ f.mahlerMeasure_nonneg (mahlerMeasure_le_l1Norm f) _
  exact hm.trans (mul_le_mul_of_nonneg_left hl1 (by positivity))

/-- **Corollary `cor:L1normdisc` (explicit factored-polynomial form)**: for a monic product
`f` of degree `d = 2 * p + q ≥ 2` as in Theorem `thm:mainresultformahler`,
$|\Delta_f| \le (2r)^{d(d - 1)} \|f\|_1^{2d - 3}$. -/
theorem norm_discr_le_mul_l1Norm_pow_of_prod {p q : ℕ} (hd : 2 ≤ 2 * p + q) {r : ℝ} (hr : 1 ≤ r)
    (α₁ α₂ : Fin p → ℂ) (β : Fin q → ℂ)
    (hpair : ∀ i, ‖α₁ i‖ = ‖α₂ i‖) (hbd : ∀ j, ‖β j‖ ≤ r) :
    let f : ℂ[X] :=
      (∏ i : Fin p, (X - C (α₁ i)) * (X - C (α₂ i))) * ∏ j : Fin q, (X - C (β j))
    ‖f.discr‖ ≤
      (2 * r) ^ (f.natDegree * (f.natDegree - 1)) * f.l1Norm ^ (2 * f.natDegree - 3) := by
  intro f
  have hm := norm_discr_le_mul_mahlerMeasure_pow_of_prod hd hr α₁ α₂ β hpair hbd
  have hl1 : f.mahlerMeasure ^ (2 * f.natDegree - 3) ≤ f.l1Norm ^ (2 * f.natDegree - 3) :=
    pow_le_pow_left₀ f.mahlerMeasure_nonneg (mahlerMeasure_le_l1Norm f) _
  exact hm.trans (mul_le_mul_of_nonneg_left hl1 (by positivity))

/-- **Corollary `cor:L1normdisc` (literal even-`m` form)**: for even `m ≤ d` (`d ≥ 2`), `r ≥ 1`,
pairs `α₁ α₂ : Fin (m / 2) → ℂ` with `‖α₁ i‖ = ‖α₂ i‖`, and `β : Fin (d - m) → ℂ` with
`‖β j‖ ≤ r`, the monic polynomial
$(\prod_{i=1}^{m/2} (x - \alpha_i)(x - \alpha_i'))(\prod_{j=1}^{d-m} (x - \beta_j))$
satisfies $|\Delta_f| \le (2r)^{d(d - 1)} \|f\|_1^{2d - 3}$. -/
theorem norm_discr_le_mul_l1Norm_pow_of_even {m d : ℕ} (hm : Even m) (hmd : m ≤ d)
    (hd : 2 ≤ d) {r : ℝ} (hr : 1 ≤ r) (α₁ α₂ : Fin (m / 2) → ℂ) (β : Fin (d - m) → ℂ)
    (hpair : ∀ i, ‖α₁ i‖ = ‖α₂ i‖) (hbd : ∀ j, ‖β j‖ ≤ r) :
    let f : ℂ[X] :=
      (∏ i : Fin (m / 2), (X - C (α₁ i)) * (X - C (α₂ i))) *
        ∏ j : Fin (d - m), (X - C (β j))
    ‖f.discr‖ ≤ (2 * r) ^ (d * (d - 1)) * f.l1Norm ^ (2 * d - 3) := by
  intro f
  have hm_bound := norm_discr_le_mul_mahlerMeasure_pow_of_even hm hmd hd hr α₁ α₂ β hpair hbd
  dsimp only at hm_bound
  have hl1 : f.mahlerMeasure ^ (2 * d - 3) ≤ f.l1Norm ^ (2 * d - 3) :=
    pow_le_pow_left₀ f.mahlerMeasure_nonneg (mahlerMeasure_le_l1Norm f) _
  exact hm_bound.trans (mul_le_mul_of_nonneg_left hl1 (by positivity))

end L1NormDiscriminantCorollary

end ComplexPoly

end Papers.arxiv_2308_05188
