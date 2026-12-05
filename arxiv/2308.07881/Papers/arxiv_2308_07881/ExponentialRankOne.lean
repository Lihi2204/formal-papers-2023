/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Samuel A. Lopes,
   Eduardo M. Mendonça, "Representations of Smith algebras which are free over the Cartan
   subalgebra", arXiv:2308.07881, https://arxiv.org/abs/2308.07881, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.030. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompanionRegular
public import PaperLib.RingTheory.Noetherian.ArtinTate
public import Papers.arxiv_2308_07881.DualWeylEmbedding
public import Papers.arxiv_2308_07881.RankOneModules

/-!
# Matrix Realization and Rank-One Classification of Exponential Modules

Formalization of the Section 3 companion-matrix example and Section 3.2 of
Futorny--Lopes--Mendon\c{c}a (`arXiv:2308.07881`):
the explicit Smith matrix pair `(expCompanionP, expCompanionQ)` realizing `ExpModule` over its
`k[h]`-basis `{t^i e^p | i : Fin p.natDegree}`, the transpose-companion identity expressing
`expCompanionP` via `Matrix.colCompanion` and `Matrix.kostantCompanion`, the rank-one
isomorphisms identifying degree-1 exponential modules `ExpModule` and dual exponential modules
`DualExpModule` with torus twists `TorusTwistMod α (ACX hu hg C X hX)`, the isomorphism
classification of degree-1 exponential modules, and the exhaustion of `CategoryU1 k g` by
rank-one exponential and dual exponential modules.

## Main declarations

* `expCompanionQ`, `expCompanionP`, `expCompanionPoly`,
  `expCompanionP_eq_smul_colCompanion_transpose`, `expCompanionP_eq_smul_kostantCompanion`,
  `charpoly_expCompanion_eq`: action matrices of `x` and `y` on `ExpModule` and the
  transpose-companion matrix identity.
* `ExpModule.x_smul_cartanBasis`, `ExpModule.y_smul_cartanBasis`,
  `isSmithMatrixPair_expCompanion`, `expModuleCartanMatrixEquiv`,
  `expCompanion_casimir_mul_eq`, `expCompanion_casimir_mul_eq_rev`: `SmithAlgebra k g`-linear
  isomorphism `CartanMatrixMod ≃ₗ ExpModule` and Casimir matrix equations.
* `expSlopeUnit`, `derivative_eq_C_expSlopeUnit`, `expSlopeUnit_eq_iff`, `weylQ_eq_acxQ`,
  `weylP_eq_acxP_cons`, `X_sub_C_mul_weylP_eq_acxP`: degree-1 derivative unit and root-product
  bridges between `WeylEmbedding` and `RankOneModules`.
* `expModuleRankOneEquiv`, `nonempty_linearEquiv_expModule_rankOne_iff`,
  `exists_expModule_rankOne_equiv_torusTwistMod_acx_iff`,
  `exists_expModule_rankOne_equiv_torusTwistMod_acx_iff_ne`: rank-one exponential module
  identification, isomorphism criterion, and characterization of exponential objects in
  $\mathfrak{U}_1$.
* `DualExpModule.cartanLinearEquiv`, `dualExpModuleRankOneEquiv`,
  `nonempty_linearEquiv_dualExpModule_rankOne_iff`, `acxRootsEquivDualExpModule`,
  `isCartanFreeRankOne_iff_exists_expModule_or_dualExpModule`: rank-one dual exponential module
  freeness, identification with $\mathsf{F}_{\alpha^{-1}} A_C(X \cup \{\lambda\})$, realization
  of $A_C(\mathrm{Roots}_{u+C}, \alpha^{-1})$, and exhaustion of $\mathfrak{U}_1$.

## Source correspondence

In `main.tex` (`arXiv:2308.07881`):
* Section 3, Example (lines 308–355): `expCompanionQ`, `expCompanionP`, `expCompanionPoly`,
  `expCompanionP_eq_smul_colCompanion_transpose`, `expCompanionP_eq_smul_kostantCompanion`,
  `charpoly_expCompanion_eq`, `ExpModule.x_smul_cartanBasis`, `ExpModule.y_smul_cartanBasis`,
  `isSmithMatrixPair_expCompanion`, `expModuleCartanMatrixEquiv`.
* Section 3.2, first lemma (lines 453–461): `expSlopeUnit`,
  `expModuleRankOneEquiv`, `nonempty_linearEquiv_expModule_rankOne_iff`,
  `exists_expModule_rankOne_equiv_torusTwistMod_acx_iff`,
  `exists_expModule_rankOne_equiv_torusTwistMod_acx_iff_ne`.
* Section 3.2, second lemma (lines 466–472):
  `DualExpModule.cartanLinearEquiv`, `dualExpModuleRankOneEquiv`,
  `nonempty_linearEquiv_dualExpModule_rankOne_iff`, `acxRootsEquivDualExpModule`,
  `isCartanFreeRankOne_iff_exists_expModule_or_dualExpModule`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_07881

open Polynomial CategoryTheory Algebra
open PaperLib PaperLib.Algebra PaperLib.Algebra.SmithAlgebra

universe w

/-! ### 1. Action matrices and transpose-companion identity for `ExpModule` -/

section CompanionMatrixDefs

variable {k : Type*} [Field k]

/-- The matrix `Q(h) : Matrix (Fin p.natDegree) (Fin p.natDegree) k[X]` giving the action of `x`
on the `k[h]`-basis `{t^i e^p | i : Fin p.natDegree}` of `ExpModule`. -/
@[expose] def expCompanionQ (p : k[X]) (lam : k) (X : Multiset k) :
    Matrix (Fin p.natDegree) (Fin p.natDegree) k[X] :=
  Matrix.of fun i j ↦
    if i.val = 0 then
      ((j : ℕ) + 1 : k) • Polynomial.C (p.coeff ((j : ℕ) + 1)) * weylQ X
    else if j.val + 1 = i.val then
      weylQ X * (Polynomial.X - Polynomial.C lam)
    else 0

/-- Definitional unfolding of `expCompanionQ`. -/
theorem expCompanionQ_def (p : k[X]) (lam : k) (X : Multiset k) :
    expCompanionQ p lam X = Matrix.of fun (i j : Fin p.natDegree) ↦
      if i.val = 0 then
        ((j : ℕ) + 1 : k) • Polynomial.C (p.coeff ((j : ℕ) + 1)) * weylQ X
      else if j.val + 1 = i.val then
        weylQ X * (Polynomial.X - Polynomial.C lam)
      else 0 := rfl

/-- Entry formula for `expCompanionQ`. -/
theorem expCompanionQ_apply (p : k[X]) (lam : k) (X : Multiset k)
    (i j : Fin p.natDegree) :
    expCompanionQ p lam X i j =
      if i.val = 0 then
        ((j : ℕ) + 1 : k) • Polynomial.C (p.coeff ((j : ℕ) + 1)) * weylQ X
      else if j.val + 1 = i.val then
        weylQ X * (Polynomial.X - Polynomial.C lam)
      else 0 := rfl

@[simp, grind =] theorem expCompanionQ_apply_zero (p : k[X]) (lam : k) (X : Multiset k)
    {i : Fin p.natDegree} (hi : i.val = 0) (j : Fin p.natDegree) :
    expCompanionQ p lam X i j =
      ((j : ℕ) + 1 : k) • Polynomial.C (p.coeff ((j : ℕ) + 1)) * weylQ X := by
  simp [expCompanionQ_apply, hi]

theorem expCompanionQ_apply_of_ne_zero (p : k[X]) (lam : k) (X : Multiset k)
    {i : Fin p.natDegree} (hi : i.val ≠ 0) (j : Fin p.natDegree) :
    expCompanionQ p lam X i j =
      if j.val + 1 = i.val then weylQ X * (Polynomial.X - Polynomial.C lam) else 0 := by
  simp [expCompanionQ_apply, hi]

/-- The matrix `P(h) : Matrix (Fin p.natDegree) (Fin p.natDegree) k[X]` giving the action of `y`
on the `k[h]`-basis `{t^i e^p | i : Fin p.natDegree}` of `ExpModule`. -/
@[expose] def expCompanionP (u p : k[X]) (C lam : k) (X : Multiset k) :
    Matrix (Fin p.natDegree) (Fin p.natDegree) k[X] :=
  Matrix.of fun i j ↦
    if i.val + 1 < p.natDegree then
      if j.val = i.val + 1 then weylP u C lam X else 0
    else if j.val = 0 then
      Polynomial.C ((p.natDegree : k) * p.leadingCoeff)⁻¹ *
        (Polynomial.X - Polynomial.C (lam + 1)) * weylP u C lam X
    else
      Polynomial.C (-(((j : ℕ) : k) * p.coeff (j : ℕ)) /
        ((p.natDegree : k) * p.leadingCoeff)) * weylP u C lam X

/-- Definitional unfolding of `expCompanionP`. -/
theorem expCompanionP_def (u p : k[X]) (C lam : k) (X : Multiset k) :
    expCompanionP u p C lam X = Matrix.of fun (i j : Fin p.natDegree) ↦
      if i.val + 1 < p.natDegree then
        if j.val = i.val + 1 then weylP u C lam X else 0
      else if j.val = 0 then
        Polynomial.C ((p.natDegree : k) * p.leadingCoeff)⁻¹ *
          (Polynomial.X - Polynomial.C (lam + 1)) * weylP u C lam X
      else
        Polynomial.C (-(((j : ℕ) : k) * p.coeff (j : ℕ)) /
          ((p.natDegree : k) * p.leadingCoeff)) * weylP u C lam X := rfl

/-- Entry formula for `expCompanionP`. -/
theorem expCompanionP_apply (u p : k[X]) (C lam : k) (X : Multiset k)
    (i j : Fin p.natDegree) :
    expCompanionP u p C lam X i j =
      if i.val + 1 < p.natDegree then
        if j.val = i.val + 1 then weylP u C lam X else 0
      else if j.val = 0 then
        Polynomial.C ((p.natDegree : k) * p.leadingCoeff)⁻¹ *
          (Polynomial.X - Polynomial.C (lam + 1)) * weylP u C lam X
      else
        Polynomial.C (-(((j : ℕ) : k) * p.coeff (j : ℕ)) /
          ((p.natDegree : k) * p.leadingCoeff)) * weylP u C lam X := rfl

theorem expCompanionP_apply_of_lt (u p : k[X]) (C lam : k) (X : Multiset k)
    {i : Fin p.natDegree} (hi : i.val + 1 < p.natDegree) (j : Fin p.natDegree) :
    expCompanionP u p C lam X i j = if j.val = i.val + 1 then weylP u C lam X else 0 := by
  simp [expCompanionP_apply, hi]

theorem expCompanionP_apply_last_zero (u p : k[X]) (C lam : k) (X : Multiset k)
    {i j : Fin p.natDegree} (hi : i.val + 1 = p.natDegree) (hj : j.val = 0) :
    expCompanionP u p C lam X i j =
      Polynomial.C ((p.natDegree : k) * p.leadingCoeff)⁻¹ *
        (Polynomial.X - Polynomial.C (lam + 1)) * weylP u C lam X := by
  simp [expCompanionP_apply, hi, hj]

theorem expCompanionP_apply_last_of_ne_zero (u p : k[X]) (C lam : k) (X : Multiset k)
    {i j : Fin p.natDegree} (hi : i.val + 1 = p.natDegree) (hj : j.val ≠ 0) :
    expCompanionP u p C lam X i j =
      Polynomial.C (-(((j : ℕ) : k) * p.coeff (j : ℕ)) /
        ((p.natDegree : k) * p.leadingCoeff)) * weylP u C lam X := by
  simp [expCompanionP_apply, hi, hj]

/-- The companion polynomial `(t * p'(t) - (h - (λ + 1))) / (n * α_n) ∈ (k[h])[t]` attached to
`p : k[X]` and `lam : k`. -/
@[expose] def expCompanionPoly (p : k[X]) (lam : k) : (k[X])[X] :=
  Polynomial.C (Polynomial.C ((p.natDegree : k) * p.leadingCoeff)⁻¹) *
    (Polynomial.X * p.derivative.map Polynomial.C -
      Polynomial.C (Polynomial.X - Polynomial.C (lam + 1)))

/-- Definitional unfolding of `expCompanionPoly`. -/
theorem expCompanionPoly_def (p : k[X]) (lam : k) :
    expCompanionPoly p lam =
      Polynomial.C (Polynomial.C ((p.natDegree : k) * p.leadingCoeff)⁻¹) *
        (Polynomial.X * p.derivative.map Polynomial.C -
          Polynomial.C (Polynomial.X - Polynomial.C (lam + 1))) := rfl

@[simp, grind =] theorem expCompanionPoly_coeff_zero (p : k[X]) (lam : k) :
    (expCompanionPoly p lam).coeff 0 =
      -(Polynomial.C ((p.natDegree : k) * p.leadingCoeff)⁻¹ *
        (Polynomial.X - Polynomial.C (lam + 1))) := by
  simp [expCompanionPoly_def]; ring

@[simp, grind =] theorem expCompanionPoly_coeff_succ (p : k[X]) (lam : k) (m : ℕ) :
    (expCompanionPoly p lam).coeff (m + 1) =
      Polynomial.C (((m + 1 : ℕ) : k) * p.coeff (m + 1) /
        ((p.natDegree : k) * p.leadingCoeff)) := by
  simp only [expCompanionPoly_def, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    Polynomial.coeff_X_mul, Polynomial.coeff_map, Polynomial.coeff_C_succ, sub_zero,
    Polynomial.coeff_derivative, ← map_mul, div_eq_inv_mul, Nat.cast_add, Nat.cast_one]
  congr 1; ring

/-- Transpose-companion identity: `expCompanionP` equals `weylP u C lam X` times the transpose of
the column companion matrix of `expCompanionPoly p lam`. -/
theorem expCompanionP_eq_smul_colCompanion_transpose (u p : k[X]) (C lam : k) (X : Multiset k) :
    expCompanionP u p C lam X =
      weylP u C lam X •
        (Matrix.colCompanion p.natDegree
          (fun j : Fin p.natDegree ↦ -(expCompanionPoly p lam).coeff (j : ℕ))).transpose := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.smul_apply, Matrix.transpose_apply, Matrix.colCompanion_apply, smul_eq_mul]
  by_cases hi : i.val + 1 < p.natDegree
  · have hne : i.val + 1 ≠ p.natDegree := Nat.ne_of_lt hi
    rw [expCompanionP_apply_of_lt u p C lam X hi]
    simp only [hne, ↓reduceIte]
    by_cases hij : j.val = i.val + 1
    · simp only [hij, ↓reduceIte, mul_one]
    · simp only [hij, Ne.symm hij, ↓reduceIte, mul_zero]
  · have heq : i.val + 1 = p.natDegree := by omega
    simp only [heq, ↓reduceIte]
    cases hj : j.val with
    | zero =>
      rw [expCompanionP_apply_last_zero u p C lam X heq hj, expCompanionPoly_coeff_zero, neg_neg]
      ring
    | succ m =>
      rw [expCompanionP_apply_last_of_ne_zero u p C lam X heq (by omega), hj,
        expCompanionPoly_coeff_succ, ← map_neg, neg_div]
      ring

/-- Kostant-companion identity: `expCompanionP` equals `weylP u C lam X` times
`Matrix.kostantCompanion` evaluated on the reversed coefficients of `expCompanionPoly p lam`. -/
theorem expCompanionP_eq_smul_kostantCompanion (u p : k[X]) (C lam : k) (X : Multiset k) :
    expCompanionP u p C lam X =
      weylP u C lam X •
        Matrix.kostantCompanion
          (fun j : Fin p.natDegree ↦ (expCompanionPoly p lam).coeff (Fin.rev j : ℕ)) := by
  rw [expCompanionP_eq_smul_colCompanion_transpose]; congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.colCompanion_apply, Matrix.kostantCompanion_apply,
    Fin.rev_rev]
  by_cases hi : i.val + 1 = p.natDegree
  · simp [hi, show p.natDegree ≠ j.val by omega]
  · simp [hi]

/-- In characteristic zero, for `1 ≤ p.natDegree`, the characteristic polynomial of the companion
matrix factor of `expCompanionP` equals `expCompanionPoly p lam`. -/
theorem charpoly_expCompanion_eq [CharZero k] {p : k[X]} (hp : 1 ≤ p.natDegree) (lam : k) :
    (Matrix.kostantCompanion
        (fun j : Fin p.natDegree ↦ (expCompanionPoly p lam).coeff (Fin.rev j : ℕ))).charpoly =
      expCompanionPoly p lam := by
  rw [Matrix.charpoly_kostantCompanion]
  have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hp
  have hden : (p.natDegree : k) * p.leadingCoeff ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun m ↦ ?_)
  simp only [Fin.rev_rev, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < p.natDegree
  · have hne : m ≠ p.natDegree := Nat.ne_of_lt hm
    simp only [hne, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin p.natDegree)]
    · simp
    · intro j _ hj; have : m ≠ j.val := fun h ↦ hj (Fin.ext h.symm); simp [this]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero (fun j _ ↦ by simp [show m ≠ j.val by omega]), add_zero]
    by_cases hmeq : m = p.natDegree
    · subst hmeq; simp only [↓reduceIte]
      cases hr : p.natDegree with
      | zero => omega
      | succ r =>
        rw [expCompanionPoly_coeff_succ, ← hr, Polynomial.coeff_natDegree, div_self hden, map_one]
    · simp only [hmeq, ↓reduceIte]
      cases hr : m with
      | zero => omega
      | succ r =>
        rw [expCompanionPoly_coeff_succ, ← hr,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_div, map_zero]

private lemma X_mul_derivative_coeff (f : k[X]) (m : ℕ) :
    (Polynomial.X * f.derivative).coeff m = (m : k) * f.coeff m := by
  cases m with
  | zero => simp
  | succ r =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one, mul_comm]

private lemma X_mul_derivative_as_sum (p : k[X]) :
    Polynomial.X * p.derivative =
      (∑ j : Fin p.natDegree, Polynomial.C ((j : ℕ) * p.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ)) +
        Polynomial.C ((p.natDegree : k) * p.leadingCoeff) * Polynomial.X ^ p.natDegree := by
  have hdeg : (Polynomial.X * p.derivative).natDegree ≤ p.natDegree := by
    by_cases hp' : p.derivative = 0
    · simp [hp']
    · have hp1 : 1 ≤ p.natDegree := by
        by_contra hlt; have hp0 : p.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C] at hp'
        exact hp' rfl
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_X]; have := Polynomial.natDegree_derivative_le p; omega
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (Polynomial.X * p.derivative)
    (Nat.lt_succ_of_le hdeg)]
  rw [Finset.sum_range_succ,
    Fin.sum_univ_eq_sum_range (fun m ↦ Polynomial.C ((m : k) * p.coeff m) * Polynomial.X ^ m)]
  congr 1
  · exact Finset.sum_congr rfl fun m _ ↦ by rw [X_mul_derivative_coeff]
  · rw [X_mul_derivative_coeff, Polynomial.coeff_natDegree]

end CompanionMatrixDefs

/-! ### 2. `SmithAlgebra`-linear equivalence `CartanMatrixMod ≃ₗ ExpModule` -/

section ExpModuleMatrixRealization

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
  (hu : delta k u = g) (hg : g ≠ 0) {p : k[X]} (hp : 1 ≤ p.natDegree)
  (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
  (hX : X ≤ rootsWithout u C lam)

private lemma x_smul_ofPoly_X_mul (q : k[X]) :
    x k g • ExpModule.ofPoly hu hg p C lam hlam X hX (Polynomial.X * q) =
      cartanHom k g (weylQ X * (Polynomial.X - Polynomial.C lam)) •
        ExpModule.ofPoly hu hg p C lam hlam X hX q := by
  have hsub : cartanHom k g (Polynomial.X - Polynomial.C lam) •
      ExpModule.ofPoly hu hg p C lam hlam X hX q =
      ExpModule.ofPoly hu hg p C lam hlam X hX
        ((Polynomial.X * q).derivative + Polynomial.X * q * p.derivative) := by
    rw [map_sub, cartanHom_X, cartanHom_C, _root_.sub_smul (R := SmithAlgebra k g),
      ExpModule.h_smul_ofPoly, ExpModule.algebraMap_smul, ← map_smul, ← map_sub]
    congr 1
    rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.smul_eq_C_mul,
      map_add, map_one]; ring
  rw [ExpModule.x_smul_ofPoly, ← hsub, ← mul_smul, ← map_mul]

include hu hg hp hlam hX

/-- Explicit action of `x` on the `k[h]`-basis `ExpModule.cartanBasis` in terms of `expCompanionQ`.
-/
theorem ExpModule.x_smul_cartanBasis (i : Fin p.natDegree) :
    x k g • ExpModule.cartanBasis hu hg hp C lam hlam X hX i =
      ∑ j : Fin p.natDegree,
        cartanHom k g (expCompanionQ p lam X i j) •
          ExpModule.cartanBasis hu hg hp C lam hlam X hX j := by
  by_cases hi : i.val = 0
  · rw [ExpModule.cartanBasis_apply, hi, pow_zero, ExpModule.x_smul_ofPoly,
      Polynomial.derivative_one, zero_add, one_mul]
    have hdeg' : p.derivative.natDegree < p.natDegree := by
      have := Polynomial.natDegree_derivative_le p; omega
    have hp' : p.derivative = ∑ j : Fin p.natDegree,
        Polynomial.C (((j : ℕ) + 1 : k) * p.coeff ((j : ℕ) + 1)) * Polynomial.X ^ (j : ℕ) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p.derivative hdeg']
      rw [Fin.sum_univ_eq_sum_range
        (fun m ↦ Polynomial.C (((m : k) + 1) * p.coeff (m + 1)) * Polynomial.X ^ m)]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [Polynomial.coeff_derivative, mul_comm (p.coeff _)]
    rw [hp', map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [expCompanionQ_apply_zero p lam X hi, ExpModule.cartanBasis_apply,
      ← Polynomial.smul_eq_C_mul, map_smul, smul_comm, ← ExpModule.algebraMap_smul, ← cartanHom_C,
      ← mul_smul, ← map_mul, Polynomial.smul_eq_C_mul, ← map_mul, mul_comm]
  · let j₀ : Fin p.natDegree := ⟨i.val - 1, by omega⟩
    have hj₀ : j₀.val + 1 = i.val := by simp [j₀]; omega
    rw [ExpModule.cartanBasis_apply, ← hj₀, pow_succ', x_smul_ofPoly_X_mul,
      Finset.sum_eq_single j₀]
    · rw [expCompanionQ_apply_of_ne_zero p lam X hi, ExpModule.cartanBasis_apply]
      simp only [hj₀, ↓reduceIte]
    · intro j _ hne
      have hne' : j.val + 1 ≠ i.val := fun h ↦ hne (Fin.ext (by omega))
      rw [expCompanionQ_apply_of_ne_zero p lam X hi]
      simp only [hne', ↓reduceIte, map_zero, zero_smul]
    · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim

/-- Explicit action of `y` on the `k[h]`-basis `ExpModule.cartanBasis` in terms of `expCompanionP`.
-/
theorem ExpModule.y_smul_cartanBasis (i : Fin p.natDegree) :
    y k g • ExpModule.cartanBasis hu hg hp C lam hlam X hX i =
      ∑ j : Fin p.natDegree,
        cartanHom k g (expCompanionP u p C lam X i j) •
          ExpModule.cartanBasis hu hg hp C lam hlam X hX j := by
  by_cases hi : i.val + 1 < p.natDegree
  · let j₀ : Fin p.natDegree := ⟨i.val + 1, hi⟩
    rw [ExpModule.cartanBasis_apply, ExpModule.y_smul_ofPoly, ← pow_succ', Finset.sum_eq_single j₀]
    · rw [expCompanionP_apply_of_lt u p C lam X hi, ExpModule.cartanBasis_apply]
      simp only [j₀, ↓reduceIte]
    · intro j _ hne
      have hne' : j.val ≠ i.val + 1 := fun h ↦ hne (Fin.ext h)
      rw [expCompanionP_apply_of_lt u p C lam X hi]
      simp only [hne', ↓reduceIte, map_zero, zero_smul]
    · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
  · have hieq : i.val + 1 = p.natDegree := by omega
    have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hp
    have hden : (p.natDegree : k) * p.leadingCoeff ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Polynomial.leadingCoeff_ne_zero.mpr hp0)
    have hXp' : cartanHom k g (Polynomial.X - Polynomial.C (lam + 1)) •
        ExpModule.ofPoly hu hg p C lam hlam X hX 1 =
        ExpModule.ofPoly hu hg p C lam hlam X hX (Polynomial.X * p.derivative) := by
      rw [map_sub, cartanHom_X, cartanHom_C, _root_.sub_smul (R := SmithAlgebra k g),
        ExpModule.h_smul_ofPoly, ExpModule.algebraMap_smul, Polynomial.derivative_one, zero_add,
        one_mul, mul_one, ← map_smul, ← map_sub, Polynomial.smul_eq_C_mul, mul_one,
        add_sub_cancel_right]
    have hXn : ExpModule.ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ p.natDegree) =
        ∑ j : Fin p.natDegree,
          cartanHom k g
            (if j.val = 0 then
              Polynomial.C ((p.natDegree : k) * p.leadingCoeff)⁻¹ *
                (Polynomial.X - Polynomial.C (lam + 1))
            else
              Polynomial.C (-(((j : ℕ) : k) * p.coeff (j : ℕ)) /
                ((p.natDegree : k) * p.leadingCoeff))) •
            ExpModule.cartanBasis hu hg hp C lam hlam X hX j := by
      let j0 : Fin p.natDegree := ⟨0, hp⟩
      have hpoly : Polynomial.X ^ p.natDegree =
          Polynomial.C ((p.natDegree : k) * p.leadingCoeff)⁻¹ * (Polynomial.X * p.derivative) +
            ∑ j : Fin p.natDegree,
              if j.val = 0 then 0 else
                Polynomial.C (-(((j : ℕ) : k) * p.coeff (j : ℕ)) /
                  ((p.natDegree : k) * p.leadingCoeff)) * Polynomial.X ^ (j : ℕ) := by
        rw [X_mul_derivative_as_sum, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hden,
          map_one, one_mul, Finset.mul_sum, add_comm _ (Polynomial.X ^ p.natDegree), add_assoc]
        suffices h0 : (∑ j : Fin p.natDegree,
              Polynomial.C ((p.natDegree : k) * p.leadingCoeff)⁻¹ *
                (Polynomial.C ((j : ℕ) * p.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ))) +
            (∑ j : Fin p.natDegree,
              if j.val = 0 then 0 else
                Polynomial.C (-(((j : ℕ) : k) * p.coeff (j : ℕ)) /
                  ((p.natDegree : k) * p.leadingCoeff)) * Polynomial.X ^ (j : ℕ)) = 0 by
          rw [h0, add_zero]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j.val = 0
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          rw [← mul_assoc, ← map_mul, ← add_mul, ← map_add]
          have hcancel : ((p.natDegree : k) * p.leadingCoeff)⁻¹ *
              (((j : ℕ) : k) * p.coeff (j : ℕ)) +
              -(((j : ℕ) : k) * p.coeff (j : ℕ)) / ((p.natDegree : k) * p.leadingCoeff) = 0 := by
            rw [neg_div, div_eq_inv_mul]; ring
          rw [hcancel, map_zero, zero_mul]
      rw [hpoly, map_add, map_sum, ← Polynomial.smul_eq_C_mul, map_smul, ← hXp',
        ← ExpModule.algebraMap_smul, ← cartanHom_C, ← mul_smul, ← map_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have hj0_val : j0.val = 0 := rfl
      simp only [hj0_val, ↓reduceIte, map_zero, zero_add, ExpModule.cartanBasis_apply, pow_zero]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjne : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp only [hjne, ↓reduceIte]
      rw [← Polynomial.smul_eq_C_mul, map_smul, ← ExpModule.algebraMap_smul, ← cartanHom_C]
    rw [ExpModule.cartanBasis_apply, ExpModule.y_smul_ofPoly, ← pow_succ', hieq, hXn,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_smul, ← map_mul]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]; rw [expCompanionP_apply_last_zero u p C lam X hieq hj]
      congr 2; ring
    · simp only [hj, ↓reduceIte]; rw [expCompanionP_apply_last_of_ne_zero u p C lam X hieq hj]
      congr 2; ring

/-- The matrices `(expCompanionP u p C lam X, expCompanionQ p lam X)` form a Smith matrix pair
for `g = delta k u`. -/
theorem isSmithMatrixPair_expCompanion :
    IsSmithMatrixPair k g (expCompanionP u p C lam X) (expCompanionQ p lam X) := by
  classical
  let b := ExpModule.cartanBasis hu hg hp C lam hlam X hX
  rw [isSmithMatrixPair_iff]
  refine Matrix.ext fun i l ↦ ?_
  have hyx : y k g • (x k g • b i) =
      ∑ r : Fin p.natDegree,
        cartanHom k g
          (((expCompanionQ p lam X).map (Polynomial.comp · (Polynomial.X - 1)) *
            expCompanionP u p C lam X) i r) • b r := by
    rw [ExpModule.x_smul_cartanBasis, Finset.smul_sum]
    calc ∑ j : Fin p.natDegree, y k g • (cartanHom k g (expCompanionQ p lam X i j) • b j)
        = ∑ j : Fin p.natDegree, ∑ r : Fin p.natDegree,
            cartanHom k g ((expCompanionQ p lam X i j).comp (Polynomial.X - 1) *
              expCompanionP u p C lam X j r) • b r := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [y_smul_cartanHom_smul, ExpModule.y_smul_cartanBasis, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [← mul_smul, ← map_mul]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.mul_apply, map_sum, Finset.sum_smul]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hxy : x k g • (y k g • b i) =
      ∑ r : Fin p.natDegree,
        cartanHom k g
          (((expCompanionP u p C lam X).map (Polynomial.comp · (Polynomial.X + 1)) *
            expCompanionQ p lam X) i r) • b r := by
    rw [ExpModule.y_smul_cartanBasis, Finset.smul_sum]
    calc ∑ j : Fin p.natDegree, x k g • (cartanHom k g (expCompanionP u p C lam X i j) • b j)
        = ∑ j : Fin p.natDegree, ∑ r : Fin p.natDegree,
            cartanHom k g ((expCompanionP u p C lam X i j).comp (Polynomial.X + 1) *
              expCompanionQ p lam X j r) • b r := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [x_smul_cartanHom_smul, ExpModule.x_smul_cartanBasis, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [← mul_smul, ← map_mul]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.mul_apply, map_sum, Finset.sum_smul]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hrel : y k g • (x k g • b i) - x k g • (y k g • b i) = cartanHom k g g • b i := by
    rw [← mul_smul, ← mul_smul, ← _root_.sub_smul (R := SmithAlgebra k g), y_mul_x_sub_x_mul_y,
      cartanHom_def]
  have hsum :
      ∑ r : Fin p.natDegree,
        (((expCompanionQ p lam X).map (Polynomial.comp · (Polynomial.X - 1)) *
            expCompanionP u p C lam X -
          (expCompanionP u p C lam X).map (Polynomial.comp · (Polynomial.X + 1)) *
            expCompanionQ p lam X) i r) • b r =
      ∑ r : Fin p.natDegree, ((g • (1 : Matrix (Fin p.natDegree) (Fin p.natDegree) k[X])) i r) •
        b r := by
    have hlhs : ∑ r : Fin p.natDegree,
        (((expCompanionQ p lam X).map (Polynomial.comp · (Polynomial.X - 1)) *
            expCompanionP u p C lam X -
          (expCompanionP u p C lam X).map (Polynomial.comp · (Polynomial.X + 1)) *
            expCompanionQ p lam X) i r) • b r =
        y k g • (x k g • b i) - x k g • (y k g • b i) := by
      rw [hyx, hxy, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by
        rw [ExpModule.poly_smul_eq, Matrix.sub_apply, map_sub,
          _root_.sub_smul (R := SmithAlgebra k g)]
    have hrhs : ∑ r : Fin p.natDegree,
        ((g • (1 : Matrix (Fin p.natDegree) (Fin p.natDegree) k[X])) i r) • b r =
        cartanHom k g g • b i := by
      rw [Finset.sum_eq_single i]
      · simp [ExpModule.poly_smul_eq]
      · intro r _ hri; simp [Matrix.one_apply_ne (Ne.symm hri)]
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim
    rw [hlhs, hrhs, hrel]
  have hdiff : ∑ r : Fin p.natDegree,
      ((((expCompanionQ p lam X).map (Polynomial.comp · (Polynomial.X - 1)) *
          expCompanionP u p C lam X -
        (expCompanionP u p C lam X).map (Polynomial.comp · (Polynomial.X + 1)) *
          expCompanionQ p lam X) i r) -
        ((g • (1 : Matrix (Fin p.natDegree) (Fin p.natDegree) k[X])) i r)) • b r = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ hdiff l)

/-- Explicit `SmithAlgebra k g`-linear equivalence identifying
`CartanMatrixMod k g (expCompanionP ...) (expCompanionQ ...)` with `ExpModule`, sending the
`i`-th standard basis vector `1_i` to `t^i e^p`. -/
def expModuleCartanMatrixEquiv :
    CartanMatrixMod k g (expCompanionP u p C lam X) (expCompanionQ p lam X)
        (isSmithMatrixPair_expCompanion hu hg hp C lam hlam X hX) ≃ₗ[SmithAlgebra k g]
      ExpModule hu hg p C lam hlam X hX :=
  let hPQ := isSmithMatrixPair_expCompanion hu hg hp C lam hlam X hX
  let b := ExpModule.cartanBasis hu hg hp C lam hlam X hX
  { toFun := fun m ↦ b.equivFun.symm (CartanMatrixMod.toVec hPQ m)
    invFun := fun v ↦ CartanMatrixMod.ofVec hPQ (b.equivFun v)
    left_inv := fun m ↦ by
      dsimp only; rw [LinearEquiv.apply_symm_apply, CartanMatrixMod.ofVec_toVec]
    right_inv := fun v ↦ by
      dsimp only; rw [CartanMatrixMod.toVec_ofVec, LinearEquiv.symm_apply_apply]
    map_add' := fun m₁ m₂ ↦ by rw [map_add, map_add]
    map_smul' := fun a m ↦ by
      have hto : ∀ v : Fin p.natDegree → k[X],
          b.equivFun.symm v = ∑ i : Fin p.natDegree, cartanHom k g (v i) • b i := fun v ↦ by
        simp [Module.Basis.equivFun_symm_apply, ExpModule.poly_smul_eq]
      change b.equivFun.symm (CartanMatrixMod.toVec hPQ (a • m)) =
        a • b.equivFun.symm (CartanMatrixMod.toVec hPQ m)
      induction a using induction_generators k g generalizing m with
      | hx =>
        rw [hto, hto, Finset.smul_sum]
        calc ∑ j : Fin p.natDegree,
              cartanHom k g (CartanMatrixMod.toVec hPQ (x k g • m) j) • b j
            = ∑ j : Fin p.natDegree, ∑ i : Fin p.natDegree,
                cartanHom k g ((CartanMatrixMod.toVec hPQ m i).comp (Polynomial.X + 1) *
                  expCompanionQ p lam X i j) • b j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [CartanMatrixMod.toVec_x_smul, map_sum, Finset.sum_smul]
          _ = ∑ i : Fin p.natDegree,
                x k g • (cartanHom k g (CartanMatrixMod.toVec hPQ m i) • b i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [x_smul_cartanHom_smul, ExpModule.x_smul_cartanBasis, Finset.smul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_smul, ← map_mul]
      | hy =>
        rw [hto, hto, Finset.smul_sum]
        calc ∑ j : Fin p.natDegree,
              cartanHom k g (CartanMatrixMod.toVec hPQ (y k g • m) j) • b j
            = ∑ j : Fin p.natDegree, ∑ i : Fin p.natDegree,
                cartanHom k g ((CartanMatrixMod.toVec hPQ m i).comp (Polynomial.X - 1) *
                  expCompanionP u p C lam X i j) • b j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [CartanMatrixMod.toVec_y_smul, map_sum, Finset.sum_smul]
          _ = ∑ i : Fin p.natDegree,
                y k g • (cartanHom k g (CartanMatrixMod.toVec hPQ m i) • b i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [y_smul_cartanHom_smul, ExpModule.y_smul_cartanBasis, Finset.smul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_smul, ← map_mul]
      | hh =>
        rw [← cartanHom_X (R := k) (g := g), CartanMatrixMod.toVec_cartanHom_smul, map_smul,
          ExpModule.poly_smul_eq]
      | halg c =>
        rw [← cartanHom_C (R := k) (g := g), CartanMatrixMod.toVec_cartanHom_smul, map_smul,
          ExpModule.poly_smul_eq]
      | hadd _ _ ha hb => rw [add_smul, add_smul, map_add, map_add, ha, hb]
      | hmul _ _ ha hb => rw [mul_smul, mul_smul, ha, hb] }

@[grind =] theorem expModuleCartanMatrixEquiv_apply
    (m : CartanMatrixMod k g (expCompanionP u p C lam X) (expCompanionQ p lam X)
      (isSmithMatrixPair_expCompanion hu hg hp C lam hlam X hX)) :
    expModuleCartanMatrixEquiv hu hg hp C lam hlam X hX m =
      (ExpModule.cartanBasis hu hg hp C lam hlam X hX).equivFun.symm
        (CartanMatrixMod.toVec (isSmithMatrixPair_expCompanion hu hg hp C lam hlam X hX) m) := by
  rfl

@[simp, grind =] theorem expModuleCartanMatrixEquiv_symm_apply
    (v : ExpModule hu hg p C lam hlam X hX) :
    (expModuleCartanMatrixEquiv hu hg hp C lam hlam X hX).symm v =
      CartanMatrixMod.ofVec (isSmithMatrixPair_expCompanion hu hg hp C lam hlam X hX)
        ((ExpModule.cartanBasis hu hg hp C lam hlam X hX).equivFun v) := by
  rfl

/-- `expModuleCartanMatrixEquiv` sends the `i`-th standard basis vector `1_i` to `t^i e^p`. -/
@[simp, grind =] theorem expModuleCartanMatrixEquiv_ofVec_single (i : Fin p.natDegree) :
    expModuleCartanMatrixEquiv hu hg hp C lam hlam X hX
        (CartanMatrixMod.ofVec (isSmithMatrixPair_expCompanion hu hg hp C lam hlam X hX)
          (Pi.single i (1 : k[X]))) =
      ExpModule.ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (i : ℕ)) := by
  classical
  rw [expModuleCartanMatrixEquiv_apply, CartanMatrixMod.toVec_ofVec,
    Module.Basis.equivFun_symm_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hmem; exact (hmem (Finset.mem_univ i)).elim

/-- First Casimir matrix equation `P(h + 1) * Q(h) = (u(h) + C) • 1` for
`(expCompanionP, expCompanionQ)`. -/
theorem expCompanion_casimir_mul_eq :
    (expCompanionP u p C lam X).map (Polynomial.comp · (Polynomial.X + 1)) *
        expCompanionQ p lam X =
      (u + Polynomial.C C) • (1 : Matrix (Fin p.natDegree) (Fin p.natDegree) k[X]) := by
  let hPQ := isSmithMatrixPair_expCompanion hu hg hp C lam hlam X hX
  let e := expModuleCartanMatrixEquiv hu hg hp C lam hlam X hX
  refine (cartanMatrixMod_hasCentralCharacter_iff hu hPQ C).mp
    ((exists_hasCentralCharacter_casimir_iff hu C).mpr fun m ↦ ?_)
  apply e.injective
  rw [map_smul, ExpModule.casimir_smul, ← smul_one_smul (SmithAlgebra k g) C m, map_smul,
    smul_one_smul]

/-- Second Casimir matrix equation `Q(h - 1) * P(h) = (u(h - 1) + C) • 1` for
`(expCompanionP, expCompanionQ)`. -/
theorem expCompanion_casimir_mul_eq_rev :
    (expCompanionQ p lam X).map (Polynomial.comp · (Polynomial.X - 1)) *
        expCompanionP u p C lam X =
      (u.comp (Polynomial.X - 1) + Polynomial.C C) •
        (1 : Matrix (Fin p.natDegree) (Fin p.natDegree) k[X]) :=
  matrix_Q_comp_mul_P_of_casimir hu (isSmithMatrixPair_expCompanion hu hg hp C lam hlam X hX) C
    (expCompanion_casimir_mul_eq hu hg hp C lam hlam X hX)

end ExpModuleMatrixRealization

/-! ### 3. Bridges between Weyl root products, degree-1 slopes, and `ACX` -/

section RankOneBridges

section FieldOnly

variable {k : Type*} [Field k]

/-- The nonzero constant derivative `p'(t) ∈ kˣ` of a degree-1 polynomial `p : k[X]`. -/
@[expose] def expSlopeUnit {p : k[X]} (hp : p.natDegree = 1) : kˣ :=
  Units.mk0 (p.coeff 1) (by
    have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hp
    simpa only [← hp, Polynomial.coeff_natDegree] using Polynomial.leadingCoeff_ne_zero.mpr hp0)

@[simp, grind =] theorem expSlopeUnit_val {p : k[X]} (hp : p.natDegree = 1) :
    (expSlopeUnit hp : k) = p.coeff 1 := rfl

/-- For a degree-1 polynomial `p`, its derivative is the constant `C (expSlopeUnit hp)`. -/
theorem derivative_eq_C_expSlopeUnit {p : k[X]} (hp : p.natDegree = 1) :
    p.derivative = Polynomial.C (expSlopeUnit hp : k) := by
  ext m
  cases m with
  | zero => rw [Polynomial.coeff_derivative, Polynomial.coeff_C_zero, expSlopeUnit_val]; simp
  | succ r =>
    rw [Polynomial.coeff_derivative, Polynomial.coeff_C_succ,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- Two degree-1 polynomials have equal `expSlopeUnit` iff they have equal derivatives. -/
theorem expSlopeUnit_eq_iff {p p' : k[X]} (hp : p.natDegree = 1) (hp' : p'.natDegree = 1) :
    expSlopeUnit hp = expSlopeUnit hp' ↔ p.derivative = p'.derivative := by
  constructor
  · intro hEq; rw [derivative_eq_C_expSlopeUnit hp, derivative_eq_C_expSlopeUnit hp', hEq]
  · intro hEq; apply Units.ext
    have h0 := congrArg (fun f : k[X] ↦ f.coeff 0) hEq
    simpa only [derivative_eq_C_expSlopeUnit hp, derivative_eq_C_expSlopeUnit hp',
      Polynomial.coeff_C_zero] using h0

/-- The root-product polynomial `weylQ X` agrees with `acxQ X`. -/
theorem weylQ_eq_acxQ (X : Multiset k) : weylQ X = acxQ X := by
  rw [weylQ_def, acxQ_def]

/-- The shifted complementary polynomial `weylP u C lam X` equals `acxP u C (lam ::ₘ X)`. -/
theorem weylP_eq_acxP_cons (u : k[X]) (C lam : k) (X : Multiset k) :
    weylP u C lam X = acxP u C (lam ::ₘ X) := by
  classical rw [weylP_def, acxP_def]

/-- For `lam ∈ (u + C).roots` and `X ≤ rootsWithout u C lam`,
`(X - C (lam + 1)) * weylP u C lam X = acxP u C X`. -/
theorem X_sub_C_mul_weylP_eq_acxP {u : k[X]} {C lam : k}
    (hlam : lam ∈ (u + Polynomial.C C).roots) {X : Multiset k}
    (hX : X ≤ rootsWithout u C lam) :
    (Polynomial.X - Polynomial.C (lam + 1)) * weylP u C lam X = acxP u C X := by
  classical
  have hcons : lam ::ₘ X ≤ (u + Polynomial.C C).roots :=
    (cons_le_roots_iff_le_rootsWithout hlam X).mpr hX
  have hle : X ≤ (u + Polynomial.C C).roots := hX.trans (rootsWithout_le u C lam)
  have hsub : (u + Polynomial.C C).roots - X =
      lam ::ₘ ((u + Polynomial.C C).roots - (lam ::ₘ X)) := by
    apply add_right_cancel (b := X)
    rw [Multiset.sub_add_cancel hle, Multiset.cons_add, ← Multiset.add_cons,
      Multiset.sub_add_cancel hcons]
  rw [weylP_def, acxP_def, hsub, Multiset.map_cons, Multiset.prod_cons]; ring

end FieldOnly

section RankOneEquivHelper

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
  (hu : delta k u = g) (hg : g ≠ 0)

private def torusTwistCongr {M : Type*} [AddCommGroup M] [Module (SmithAlgebra k g) M]
    {α β : kˣ} (hEq : α = β) :
    TorusTwistMod α M ≃ₗ[SmithAlgebra k g] TorusTwistMod β M := by
  subst hEq; exact LinearEquiv.refl _ _

private def torusTwistACXCongr (α : kˣ) (C : k) {X₁ X₂ : Multiset k}
    (hX₁ : X₁ ≤ (u + Polynomial.C C).roots) (hX₂ : X₂ ≤ (u + Polynomial.C C).roots)
    (hEq : X₁ = X₂) :
    TorusTwistMod α (ACX hu hg C X₁ hX₁) ≃ₗ[SmithAlgebra k g]
      TorusTwistMod α (ACX hu hg C X₂ hX₂) := by
  subst hEq; exact LinearEquiv.refl _ _

private def rankOneEquivTorusTwistACX {M : Type*} [AddCommGroup M] [Module (SmithAlgebra k g) M]
    (e : let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom; k[X] ≃ₗ[k[X]] M)
    (α : kˣ) (C : k) (X : Multiset k) (hX : X ≤ (u + Polynomial.C C).roots)
    (hx : x k g • e 1 = cartanHom k g (Polynomial.C (α : k) * acxQ X) • e 1)
    (hy : y k g • e 1 = cartanHom k g (Polynomial.C ((α⁻¹ : kˣ) : k) * acxP u C X) • e 1) :
    M ≃ₗ[SmithAlgebra k g] TorusTwistMod α (ACX hu hg C X hX) := by
  let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
  have he : ∀ r : k[X], e r = cartanHom k g r • e 1 := fun r ↦ by
    change e r = r • e 1
    simpa only [smul_eq_mul, mul_one] using e.map_smul r (1 : k[X])
  refine
    { toFun := fun m ↦ TorusTwistMod.of α (ACX.ofPoly hu hg C X hX (e.symm m))
      invFun := fun v ↦ e (ACX.toPoly hu hg C X hX v.to)
      left_inv := fun m ↦ by
        dsimp only; rw [TorusTwistMod.to_of, ACX.toPoly_ofPoly, e.apply_symm_apply]
      right_inv := fun v ↦ by
        dsimp only; rw [e.symm_apply_apply, ACX.ofPoly_toPoly, TorusTwistMod.of_to]
      map_add' := fun m₁ m₂ ↦ by simp
      map_smul' := fun a m ↦ ?_ }
  have hcart : ∀ (f : k[X]) (m : M),
      TorusTwistMod.of α (ACX.ofPoly hu hg C X hX (e.symm (cartanHom k g f • m))) =
        cartanHom k g f • TorusTwistMod.of α (ACX.ofPoly hu hg C X hX (e.symm m)) := fun f m ↦ by
    rw [TorusTwistMod.cartanHom_smul_of, ACX.cartanHom_smul_ofPoly]
    congr 2; exact e.symm.map_smul f m
  induction a using induction_generators k g generalizing m with
  | hx =>
    set r : k[X] := e.symm m; have hmr : e r = m := e.apply_symm_apply m
    rw [← hmr, he r, x_smul_cartanHom_smul, hx, ← mul_smul, ← map_mul, ← he, e.symm_apply_apply,
      RingHom.id_apply, TorusTwistMod.x_smul_of, ACX.x_smul_ofPoly, ← map_smul,
      Polynomial.smul_eq_C_mul]
    congr 2; ring
  | hy =>
    set r : k[X] := e.symm m; have hmr : e r = m := e.apply_symm_apply m
    rw [← hmr, he r, y_smul_cartanHom_smul, hy, ← mul_smul, ← map_mul, ← he, e.symm_apply_apply,
      RingHom.id_apply, TorusTwistMod.y_smul_of, ACX.y_smul_ofPoly, ← map_smul,
      Polynomial.smul_eq_C_mul]
    congr 2; ring
  | hh => simpa only [RingHom.id_apply, cartanHom_X] using hcart Polynomial.X m
  | halg c => simpa only [RingHom.id_apply, cartanHom_C] using hcart (Polynomial.C c) m
  | hadd _ _ ha hb =>
    simp only [add_smul, map_add, TorusTwistMod.of_add, RingHom.id_apply] at ha hb ⊢; rw [ha, hb]
  | hmul _ _ ha hb =>
    simp only [mul_smul, RingHom.id_apply] at ha hb ⊢; rw [ha, hb]

end RankOneEquivHelper

end RankOneBridges

/-! ### 4. Rank-one exponential modules `ExpModule` -/

section RankOneExpModule

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
  (hu : delta k u = g) (hg : g ≠ 0)

private def expModuleCartanLinearEquivRankOne {p : k[X]} (hp : p.natDegree = 1)
    (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
    (hX : X ≤ rootsWithout u C lam) :
    k[X] ≃ₗ[k[X]] ExpModule hu hg p C lam hlam X hX :=
  let b := ExpModule.cartanBasis hu hg hp.ge C lam hlam X hX
  let i0 : Fin p.natDegree := ⟨0, by omega⟩
  { toFun := fun f ↦ f • b i0
    invFun := fun v ↦ b.repr v i0
    left_inv := fun f ↦ by
      dsimp only
      rw [map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    right_inv := fun v ↦ by
      have hsum := b.sum_repr v
      rw [Finset.sum_eq_single i0] at hsum
      · exact hsum
      · intro i _ hi; exact (hi (Fin.ext (by omega))).elim
      · intro hmem; exact (hmem (Finset.mem_univ i0)).elim
    map_add' := fun f₁ f₂ ↦ add_smul f₁ f₂ _
    map_smul' := fun r f ↦ mul_smul r f _ }

/-- For a degree-1 polynomial `p`, `ExpModule hu hg p C lam hlam X hX` is `SmithAlgebra k g`-
linearly isomorphic to `TorusTwistMod (expSlopeUnit hp) (ACX hu hg C X _)`. -/
def expModuleRankOneEquiv {p : k[X]} (hp : p.natDegree = 1)
    (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
    (hX : X ≤ rootsWithout u C lam) :
    ExpModule hu hg p C lam hlam X hX ≃ₗ[SmithAlgebra k g]
      TorusTwistMod (expSlopeUnit hp) (ACX hu hg C X (hX.trans (rootsWithout_le u C lam))) :=
  let e := expModuleCartanLinearEquivRankOne hu hg hp C lam hlam X hX
  have he1 : e 1 = ExpModule.ofPoly hu hg p C lam hlam X hX 1 := by
    change (1 : k[X]) • ExpModule.cartanBasis hu hg hp.ge C lam hlam X hX ⟨0, by omega⟩ = _
    rw [one_smul, ExpModule.cartanBasis_apply]; simp
  have hx : x k g • e 1 =
      cartanHom k g (Polynomial.C (expSlopeUnit hp : k) * acxQ X) • e 1 := by
    rw [he1, ExpModule.x_smul_ofPoly, Polynomial.derivative_one, zero_add, one_mul,
      derivative_eq_C_expSlopeUnit hp]
    conv_lhs => rw [← mul_one (Polynomial.C (expSlopeUnit hp : k)), ← Polynomial.smul_eq_C_mul]
    rw [map_smul, smul_comm, ← ExpModule.algebraMap_smul, ← cartanHom_C, ← mul_smul, ← map_mul,
      weylQ_eq_acxQ, mul_comm]
  have hy : y k g • e 1 =
      cartanHom k g (Polynomial.C (((expSlopeUnit hp)⁻¹ : kˣ) : k) * acxP u C X) • e 1 := by
    have hX1 : ExpModule.ofPoly hu hg p C lam hlam X hX Polynomial.X =
        cartanHom k g (Polynomial.C (((expSlopeUnit hp)⁻¹ : kˣ) : k) *
          (Polynomial.X - Polynomial.C (lam + 1))) •
          ExpModule.ofPoly hu hg p C lam hlam X hX 1 := by
      have hh : cartanHom k g (Polynomial.X - Polynomial.C (lam + 1)) •
          ExpModule.ofPoly hu hg p C lam hlam X hX 1 =
          (expSlopeUnit hp : k) • ExpModule.ofPoly hu hg p C lam hlam X hX Polynomial.X := by
        rw [map_sub, cartanHom_X, cartanHom_C, _root_.sub_smul (R := SmithAlgebra k g),
          ExpModule.h_smul_ofPoly, ExpModule.algebraMap_smul, Polynomial.derivative_one, zero_add,
          one_mul, mul_one, derivative_eq_C_expSlopeUnit hp, ← map_smul, ← map_sub,
          Polynomial.smul_eq_C_mul, mul_one, add_sub_cancel_right, ← map_smul,
          Polynomial.smul_eq_C_mul, mul_comm]
      rw [map_mul, cartanHom_C, mul_smul, hh, ExpModule.algebraMap_smul, smul_smul,
        Units.val_inv_eq_inv_val, inv_mul_cancel₀ (expSlopeUnit hp).ne_zero, one_smul]
    rw [he1, ExpModule.y_smul_ofPoly, mul_one, hX1, ← mul_smul, ← map_mul,
      ← X_sub_C_mul_weylP_eq_acxP hlam hX]
    congr 2; ring
  rankOneEquivTorusTwistACX hu hg e (expSlopeUnit hp) C X (hX.trans (rootsWithout_le u C lam)) hx hy

@[simp, grind =] theorem expModuleRankOneEquiv_ofPoly_one {p : k[X]} (hp : p.natDegree = 1)
    (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
    (hX : X ≤ rootsWithout u C lam) :
    expModuleRankOneEquiv hu hg hp C lam hlam X hX
        (ExpModule.ofPoly hu hg p C lam hlam X hX 1) =
      TorusTwistMod.of (expSlopeUnit hp)
        (ACX.ofPoly hu hg C X (hX.trans (rootsWithout_le u C lam)) 1) := by
  have he1 : expModuleCartanLinearEquivRankOne hu hg hp C lam hlam X hX 1 =
      ExpModule.ofPoly hu hg p C lam hlam X hX 1 := by
    change (1 : k[X]) • ExpModule.cartanBasis hu hg hp.ge C lam hlam X hX ⟨0, by omega⟩ = _
    rw [one_smul, ExpModule.cartanBasis_apply]; simp
  change TorusTwistMod.of (expSlopeUnit hp)
    (ACX.ofPoly hu hg C X _
      ((expModuleCartanLinearEquivRankOne hu hg hp C lam hlam X hX).symm
        (ExpModule.ofPoly hu hg p C lam hlam X hX 1))) = _
  rw [← he1, LinearEquiv.symm_apply_apply]

@[simp, grind =] theorem expModuleRankOneEquiv_symm_apply {p : k[X]} (hp : p.natDegree = 1)
    (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
    (hX : X ≤ rootsWithout u C lam) (r : k[X]) :
    (expModuleRankOneEquiv hu hg hp C lam hlam X hX).symm
        (TorusTwistMod.of (expSlopeUnit hp)
          (ACX.ofPoly hu hg C X (hX.trans (rootsWithout_le u C lam)) r)) =
      cartanHom k g r • ExpModule.ofPoly hu hg p C lam hlam X hX 1 := by
  change r • ExpModule.cartanBasis hu hg hp.ge C lam hlam X hX ⟨0, by omega⟩ = _
  rw [ExpModule.poly_smul_eq, ExpModule.cartanBasis_apply]; simp

/-- Classification of degree-1 exponential modules: two degree-1 `ExpModule`s are isomorphic over
`SmithAlgebra k g` iff they have the same derivative `p'`, Casimir scalar `C`, and root multiset
`X`. -/
theorem nonempty_linearEquiv_expModule_rankOne_iff
    {p p' : k[X]} (hp : p.natDegree = 1) (hp' : p'.natDegree = 1)
    (C C' lam lam' : k)
    (hlam : lam ∈ (u + Polynomial.C C).roots) (hlam' : lam' ∈ (u + Polynomial.C C').roots)
    (X X' : Multiset k)
    (hX : X ≤ rootsWithout u C lam) (hX' : X' ≤ rootsWithout u C' lam') :
    Nonempty (ExpModule hu hg p C lam hlam X hX ≃ₗ[SmithAlgebra k g]
        ExpModule hu hg p' C' lam' hlam' X' hX') ↔
      p.derivative = p'.derivative ∧ C = C' ∧ X = X' := by
  let e₁ := expModuleRankOneEquiv hu hg hp C lam hlam X hX
  let e₂ := expModuleRankOneEquiv hu hg hp' C' lam' hlam' X' hX'
  have hiff :
      Nonempty (ExpModule hu hg p C lam hlam X hX ≃ₗ[SmithAlgebra k g]
          ExpModule hu hg p' C' lam' hlam' X' hX') ↔
        Nonempty (TorusTwistMod (expSlopeUnit hp)
            (ACX hu hg C X (hX.trans (rootsWithout_le u C lam))) ≃ₗ[SmithAlgebra k g]
          TorusTwistMod (expSlopeUnit hp')
            (ACX hu hg C' X' (hX'.trans (rootsWithout_le u C' lam')))) :=
    ⟨fun ⟨e⟩ ↦ ⟨(e₁.symm.trans e).trans e₂⟩, fun ⟨e⟩ ↦ ⟨(e₁.trans e).trans e₂.symm⟩⟩
  rw [hiff, nonempty_linearEquiv_torusTwistMod_acx_iff, expSlopeUnit_eq_iff hp hp']
  tauto

/-- A rank-one model `TorusTwistMod α (ACX hu hg C X hX)` is isomorphic to a degree-1 exponential
module `ExpModule` if and only if `X` is a strict submultiset of `(u + C).roots`. -/
theorem exists_expModule_rankOne_equiv_torusTwistMod_acx_iff
    (α : kˣ) (C : k) (X : Multiset k) (hX : X ≤ (u + Polynomial.C C).roots) :
    (∃ (p : k[X]) (_ : p.natDegree = 1) (C' lam : k)
        (hlam : lam ∈ (u + Polynomial.C C').roots) (X' : Multiset k)
        (hX' : X' ≤ rootsWithout u C' lam),
        Nonempty (TorusTwistMod α (ACX hu hg C X hX) ≃ₗ[SmithAlgebra k g]
          ExpModule hu hg p C' lam hlam X' hX')) ↔
      X < (u + Polynomial.C C).roots := by
  classical
  constructor
  · rintro ⟨p, hp, C', lam, hlam, X', hX', ⟨e⟩⟩
    have hcomb := e.trans (expModuleRankOneEquiv hu hg hp C' lam hlam X' hX')
    rcases (nonempty_linearEquiv_torusTwistMod_acx_iff hu hg α (expSlopeUnit hp) C C' X X' hX
      (hX'.trans (rootsWithout_le u C' lam))).mp ⟨hcomb⟩ with ⟨rfl, _, rfl⟩
    have hcons : lam ::ₘ X ≤ (u + Polynomial.C C).roots :=
      (cons_le_roots_iff_le_rootsWithout hlam X).mpr hX'
    refine lt_of_le_of_ne hX fun hEq ↦ ?_
    have hcard := Multiset.card_le_card hcons
    rw [Multiset.card_cons, hEq] at hcard; omega
  · intro hlt
    have hne0 : (u + Polynomial.C C).roots - X ≠ 0 := fun h0 ↦
      hlt.ne' (by simpa only [h0, zero_add] using (Multiset.sub_add_cancel hX).symm)
    obtain ⟨lam, hlam_sub⟩ := Multiset.exists_mem_of_ne_zero hne0
    have hcons : lam ::ₘ X ≤ (u + Polynomial.C C).roots := by
      rw [← Multiset.singleton_add]
      calc ({lam} : Multiset k) + X ≤ ((u + Polynomial.C C).roots - X) + X :=
            add_le_add_left (Multiset.singleton_le.mpr hlam_sub) X
        _ = (u + Polynomial.C C).roots := Multiset.sub_add_cancel hX
    have hlam : lam ∈ (u + Polynomial.C C).roots :=
      Multiset.subset_of_le hcons (Multiset.mem_cons_self lam X)
    have hX' : X ≤ rootsWithout u C lam := (cons_le_roots_iff_le_rootsWithout hlam X).mp hcons
    let p : k[X] := Polynomial.C (α : k) * Polynomial.X
    have hp : p.natDegree = 1 := Polynomial.natDegree_C_mul_X (α : k) α.ne_zero
    have hslope : expSlopeUnit hp = α := Units.ext <| by
      change (Polynomial.C (α : k) * Polynomial.X).coeff 1 = (α : k)
      rw [Polynomial.coeff_C_mul_X]; simp
    refine ⟨p, hp, C, lam, hlam, X, hX', ?_⟩
    exact ⟨(torusTwistCongr hslope.symm).trans
      (expModuleRankOneEquiv hu hg hp C lam hlam X hX').symm⟩

/-- Equivalent formulation of `exists_expModule_rankOne_equiv_torusTwistMod_acx_iff` in terms of
`X ≠ (u + Polynomial.C C).roots`. -/
theorem exists_expModule_rankOne_equiv_torusTwistMod_acx_iff_ne
    (α : kˣ) (C : k) (X : Multiset k) (hX : X ≤ (u + Polynomial.C C).roots) :
    (∃ (p : k[X]) (_ : p.natDegree = 1) (C' lam : k)
        (hlam : lam ∈ (u + Polynomial.C C').roots) (X' : Multiset k)
        (hX' : X' ≤ rootsWithout u C' lam),
        Nonempty (TorusTwistMod α (ACX hu hg C X hX) ≃ₗ[SmithAlgebra k g]
          ExpModule hu hg p C' lam hlam X' hX')) ↔
      X ≠ (u + Polynomial.C C).roots := by
  rw [exists_expModule_rankOne_equiv_torusTwistMod_acx_iff, hX.lt_iff_ne]

end RankOneExpModule

/-! ### 5. Rank-one dual exponential modules `DualExpModule` and exhaustion of $\mathfrak{U}_1$ -/

section RankOneDualExpModule

section DualLinearEquiv

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
  (hu : delta k u = g) (hg : g ≠ 0) {p : k[X]} (hp : p.natDegree = 1)
  (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
  (hX : X ≤ rootsWithout u C lam)

include hp

private lemma dualExp_degree_h_smul {q : k[X]} (hq : q ≠ 0) :
    (DualExpModule.toPoly hu hg p C lam hlam X hX
      (h k g • DualExpModule.ofPoly hu hg p C lam hlam X hX q)).degree = ↑(q.natDegree + 1) := by
  rw [DualExpModule.h_smul_ofPoly, DualExpModule.toPoly_ofPoly, derivative_eq_C_expSlopeUnit hp]
  set α : k := (expSlopeUnit hp : k)
  have hα : -α ≠ 0 := neg_ne_zero.mpr (expSlopeUnit hp).ne_zero
  have hlead_deg : (Polynomial.C (-α) * (Polynomial.X * q)).degree = ↑(q.natDegree + 1) := by
    rw [Polynomial.degree_C_mul hα,
      Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero hq),
      Polynomial.natDegree_mul Polynomial.X_ne_zero hq, Polynomial.natDegree_X, add_comm]
  have h1 : (-(Polynomial.X * q.derivative)).degree < ↑(q.natDegree + 1) := by
    rw [Polynomial.degree_neg]
    by_cases hqd : q.derivative = 0
    · rw [hqd, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hqdeg : 1 ≤ q.natDegree := by
        by_contra hlt; have hq0 : q.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Polynomial.derivative_C] at hqd; exact hqd rfl
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero hqd),
        Polynomial.natDegree_mul Polynomial.X_ne_zero hqd, Polynomial.natDegree_X]
      have := Polynomial.natDegree_derivative_le q
      exact_mod_cast (by omega : 1 + q.derivative.natDegree < q.natDegree + 1)
  have h2 : (Polynomial.C lam * q).degree < ↑(q.natDegree + 1) := by
    by_cases hlam0 : lam = 0
    · simp [hlam0]
    · rw [Polynomial.degree_C_mul hlam0, Polynomial.degree_eq_natDegree hq]
      exact_mod_cast Nat.lt_succ_self q.natDegree
  rw [show -(Polynomial.X * (q.derivative + q * Polynomial.C α)) + Polynomial.C lam * q =
      Polynomial.C (-α) * (Polynomial.X * q) + (-(Polynomial.X * q.derivative) +
        Polynomial.C lam * q) by rw [map_neg]; ring,
    Polynomial.degree_add_eq_left_of_degree_lt
      (hlead_deg.symm ▸ lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h1 h2)), hlead_deg]

private lemma dualExp_degree_h_pow_smul (d : ℕ) :
    (DualExpModule.toPoly hu hg p C lam hlam X hX
      (h k g ^ d • DualExpModule.ofPoly hu hg p C lam hlam X hX 1)).degree = ↑d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_smul, ← DualExpModule.ofPoly_toPoly hu hg p C lam hlam X hX (h k g ^ d • _)]
    have hne : DualExpModule.toPoly hu hg p C lam hlam X hX
        (h k g ^ d • DualExpModule.ofPoly hu hg p C lam hlam X hX 1) ≠ 0 :=
      fun h0 ↦ by rw [h0, Polynomial.degree_zero] at ih; exact WithBot.bot_ne_coe ih
    rw [dualExp_degree_h_smul hu hg hp C lam hlam X hX hne,
      Polynomial.natDegree_eq_of_degree_eq_some ih]

private lemma dualExp_degree_cartanHom_smul {r : k[X]} (hr : r ≠ 0) :
    (DualExpModule.toPoly hu hg p C lam hlam X hX
      (cartanHom k g r • DualExpModule.ofPoly hu hg p C lam hlam X hX 1)).degree =
      ↑r.natDegree := by
  have hexp : cartanHom k g r • DualExpModule.ofPoly hu hg p C lam hlam X hX 1 =
      r.leadingCoeff • (h k g ^ r.natDegree • DualExpModule.ofPoly hu hg p C lam hlam X hX 1) +
        cartanHom k g r.eraseLead • DualExpModule.ofPoly hu hg p C lam hlam X hX 1 := by
    conv_lhs => rw [← r.eraseLead_add_C_mul_X_pow, add_comm]
    rw [map_add, add_smul, map_mul, map_pow, cartanHom_C, cartanHom_X, mul_smul,
      DualExpModule.algebraMap_smul]
  have hlead_deg : (r.leadingCoeff • DualExpModule.toPoly hu hg p C lam hlam X hX
      (h k g ^ r.natDegree • DualExpModule.ofPoly hu hg p C lam hlam X hX 1)).degree =
      ↑r.natDegree := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.degree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hr),
      dualExp_degree_h_pow_smul hu hg hp C lam hlam X hX r.natDegree]
  have htail_lt : (DualExpModule.toPoly hu hg p C lam hlam X hX
      (cartanHom k g r.eraseLead • DualExpModule.ofPoly hu hg p C lam hlam X hX 1)).degree <
      ↑r.natDegree := by
    conv_lhs => rw [r.eraseLead.as_sum_support_C_mul_X_pow]
    rw [map_sum, Finset.sum_smul, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j hj ↦ ?_)
    rw [map_mul, map_pow, cartanHom_C, cartanHom_X, mul_smul, DualExpModule.algebraMap_smul,
      map_smul, Polynomial.smul_eq_C_mul]
    have hle_deg : (Polynomial.C (r.eraseLead.coeff j) *
        DualExpModule.toPoly hu hg p C lam hlam X hX
          (h k g ^ j • DualExpModule.ofPoly hu hg p C lam hlam X hX 1)).degree ≤
        (DualExpModule.toPoly hu hg p C lam hlam X hX
          (h k g ^ j • DualExpModule.ofPoly hu hg p C lam hlam X hX 1)).degree := by
      by_cases hc : r.eraseLead.coeff j = 0
      · simp [hc]
      · rw [Polynomial.degree_C_mul hc]
    refine lt_of_le_of_lt hle_deg ?_
    rw [dualExp_degree_h_pow_smul hu hg hp C lam hlam X hX j]
    have hjlt : j < r.natDegree := lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp j hj)
      ((Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero r).resolve_right
        fun h0 ↦ by simp [h0] at hj)
    exact_mod_cast hjlt
  rw [hexp, map_add, map_smul,
    Polynomial.degree_add_eq_left_of_degree_lt (hlead_deg.symm ▸ htail_lt), hlead_deg]

/-- For a degree-1 polynomial `p`, `DualExpModule hu hg p C lam hlam X hX` is a free rank-1
`k[X]`-module generated by `DualExpModule.ofPoly ... 1`. -/
def DualExpModule.cartanLinearEquiv :
    k[X] ≃ₗ[k[X]] DualExpModule hu hg p C lam hlam X hX :=
  let φ : k[X] →ₗ[k[X]] DualExpModule hu hg p C lam hlam X hX :=
    { toFun := fun f ↦ cartanHom k g f • DualExpModule.ofPoly hu hg p C lam hlam X hX 1
      map_add' := fun f₁ f₂ ↦ by rw [map_add, add_smul]
      map_smul' := fun r f ↦ by
        rw [smul_eq_mul, RingHom.id_apply, map_mul, mul_smul, DualExpModule.poly_smul_eq] }
  have hinj : Function.Injective φ := fun f₁ f₂ hEq ↦ by
    by_contra hne
    have h0 : φ (f₁ - f₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hdeg := dualExp_degree_cartanHom_smul hu hg hp C lam hlam X hX (sub_ne_zero.mpr hne)
    change (DualExpModule.toPoly hu hg p C lam hlam X hX (φ (f₁ - f₂))).degree = _ at hdeg
    rw [h0, map_zero, Polynomial.degree_zero] at hdeg
    exact WithBot.bot_ne_coe hdeg
  have hsurj : Function.Surjective φ := by
    have hmono : ∀ s : ℕ, ∃ r : k[X],
        φ r = DualExpModule.ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ s) := fun s ↦ by
      induction s with
      | zero => exact ⟨1, by simp [φ]⟩
      | succ s ih =>
        rcases ih with ⟨r, hr⟩
        refine ⟨Polynomial.C (-(expSlopeUnit hp : k)⁻¹) *
            (Polynomial.X - Polynomial.C (lam - (s : k))) * r, ?_⟩
        change cartanHom k g _ • DualExpModule.ofPoly hu hg p C lam hlam X hX 1 = _
        rw [map_mul, mul_smul, show cartanHom k g r • _ = φ r from rfl, hr, map_mul, map_sub,
          cartanHom_C, cartanHom_X, cartanHom_C, mul_smul, _root_.sub_smul (R := SmithAlgebra k g),
          DualExpModule.h_smul_ofPoly, DualExpModule.algebraMap_smul,
          DualExpModule.algebraMap_smul, derivative_eq_C_expSlopeUnit hp, ← map_smul, ← map_sub,
          ← map_smul]
        congr 1
        have hderiv : Polynomial.X * (Polynomial.X ^ s : k[X]).derivative =
            Polynomial.C (s : k) * Polynomial.X ^ s := by
          cases s with
          | zero => simp
          | succ m =>
            rw [Polynomial.derivative_X_pow, Polynomial.C_eq_natCast, Nat.add_sub_cancel,
              mul_comm (Polynomial.X : k[X]), mul_assoc, ← pow_succ]
        rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, mul_add, hderiv]
        have hcancel : Polynomial.C (-(expSlopeUnit hp : k)⁻¹) *
            Polynomial.C (-(expSlopeUnit hp : k)) = 1 := by
          rw [← map_mul, neg_mul_neg, inv_mul_cancel₀ (expSlopeUnit hp).ne_zero, map_one]
        calc Polynomial.C (-(expSlopeUnit hp : k)⁻¹) *
              (-(Polynomial.C (s : k) * Polynomial.X ^ s +
                Polynomial.X * (Polynomial.X ^ s * Polynomial.C (expSlopeUnit hp : k))) +
                Polynomial.C lam * Polynomial.X ^ s -
                Polynomial.C (lam - (s : k)) * Polynomial.X ^ s)
            = (Polynomial.C (-(expSlopeUnit hp : k)⁻¹) *
                Polynomial.C (-(expSlopeUnit hp : k))) * Polynomial.X ^ (s + 1) := by
              simp only [map_neg, map_sub, pow_succ']; ring
          _ = Polynomial.X ^ (s + 1) := by rw [hcancel, one_mul]
    intro v
    set q := DualExpModule.toPoly hu hg p C lam hlam X hX v
    choose rFun hrFun using hmono
    refine ⟨∑ s ∈ q.support, Polynomial.C (q.coeff s) * rFun s, ?_⟩
    rw [map_sum, ← DualExpModule.ofPoly_toPoly hu hg p C lam hlam X hX v]
    conv_rhs => rw [show DualExpModule.toPoly hu hg p C lam hlam X hX v = q from rfl,
      q.as_sum_support_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_mul, cartanHom_C, mul_smul, DualExpModule.algebraMap_smul,
      show cartanHom k g (rFun s) • _ = φ (rFun s) from rfl, hrFun s, ← map_smul,
      Polynomial.smul_eq_C_mul]
  LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

@[simp, grind =] theorem DualExpModule.cartanLinearEquiv_apply (f : k[X]) :
    DualExpModule.cartanLinearEquiv hu hg hp C lam hlam X hX f =
      cartanHom k g f • DualExpModule.ofPoly hu hg p C lam hlam X hX 1 := by
  rfl

end DualLinearEquiv

section DualRankOneClassification

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
  (hu : delta k u = g) (hg : g ≠ 0)

/-- For a degree-1 polynomial `p`, `DualExpModule hu hg p C lam hlam X hX` is `SmithAlgebra k g`-
linearly isomorphic to `TorusTwistMod (expSlopeUnit hp)⁻¹ (ACX hu hg C (lam ::ₘ X) _)`. -/
def dualExpModuleRankOneEquiv {p : k[X]} (hp : p.natDegree = 1)
    (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
    (hX : X ≤ rootsWithout u C lam) :
    DualExpModule hu hg p C lam hlam X hX ≃ₗ[SmithAlgebra k g]
      TorusTwistMod (expSlopeUnit hp)⁻¹
        (ACX hu hg C (lam ::ₘ X) ((cons_le_roots_iff_le_rootsWithout hlam X).mpr hX)) :=
  let e := DualExpModule.cartanLinearEquiv hu hg hp C lam hlam X hX
  have he1 : e 1 = DualExpModule.ofPoly hu hg p C lam hlam X hX 1 := by simp [e]
  have hx : x k g • e 1 =
      cartanHom k g (Polynomial.C (((expSlopeUnit hp)⁻¹ : kˣ) : k) * acxQ (lam ::ₘ X)) • e 1 := by
    have hX1 : DualExpModule.ofPoly hu hg p C lam hlam X hX Polynomial.X =
        (-(expSlopeUnit hp : k)⁻¹) •
          (cartanHom k g (Polynomial.X - Polynomial.C lam) •
            DualExpModule.ofPoly hu hg p C lam hlam X hX 1) := by
      have hh : cartanHom k g (Polynomial.X - Polynomial.C lam) •
          DualExpModule.ofPoly hu hg p C lam hlam X hX 1 =
          (-(expSlopeUnit hp : k)) •
            DualExpModule.ofPoly hu hg p C lam hlam X hX Polynomial.X := by
        rw [map_sub, cartanHom_X, cartanHom_C, _root_.sub_smul (R := SmithAlgebra k g),
          DualExpModule.h_smul_ofPoly, DualExpModule.algebraMap_smul, Polynomial.derivative_one,
          zero_add, one_mul, mul_one, derivative_eq_C_expSlopeUnit hp, ← map_smul, ← map_sub,
          Polynomial.smul_eq_C_mul, mul_one, add_sub_cancel_right, ← map_smul,
          Polynomial.smul_eq_C_mul]
        congr 1; rw [map_neg]; ring
      rw [hh, smul_smul, neg_mul_neg, inv_mul_cancel₀ (expSlopeUnit hp).ne_zero, one_smul]
    rw [he1, DualExpModule.x_smul_ofPoly, mul_one, hX1, smul_comm, neg_smul, neg_neg,
      ← DualExpModule.algebraMap_smul, ← cartanHom_C, ← mul_smul, ← mul_smul, ← map_mul,
      ← map_mul, ← weylQ_eq_acxQ, weylQ_cons, Units.val_inv_eq_inv_val]
    congr 2; ring
  have hy : y k g • e 1 =
      cartanHom k g (Polynomial.C ((((expSlopeUnit hp)⁻¹)⁻¹ : kˣ) : k) *
        acxP u C (lam ::ₘ X)) • e 1 := by
    rw [inv_inv, he1, DualExpModule.y_smul_ofPoly, Polynomial.derivative_one, zero_add, one_mul,
      derivative_eq_C_expSlopeUnit hp]
    conv_lhs => rw [← mul_one (Polynomial.C (expSlopeUnit hp : k)), ← Polynomial.smul_eq_C_mul]
    rw [map_smul, smul_comm, ← DualExpModule.algebraMap_smul, ← cartanHom_C, ← mul_smul, ← map_mul,
      weylP_eq_acxP_cons, mul_comm]
  rankOneEquivTorusTwistACX hu hg e (expSlopeUnit hp)⁻¹ C (lam ::ₘ X)
    ((cons_le_roots_iff_le_rootsWithout hlam X).mpr hX) hx hy

@[simp, grind =] theorem dualExpModuleRankOneEquiv_ofPoly_one {p : k[X]} (hp : p.natDegree = 1)
    (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
    (hX : X ≤ rootsWithout u C lam) :
    dualExpModuleRankOneEquiv hu hg hp C lam hlam X hX
        (DualExpModule.ofPoly hu hg p C lam hlam X hX 1) =
      TorusTwistMod.of (expSlopeUnit hp)⁻¹
        (ACX.ofPoly hu hg C (lam ::ₘ X) ((cons_le_roots_iff_le_rootsWithout hlam X).mpr hX) 1) := by
  have he1 : DualExpModule.cartanLinearEquiv hu hg hp C lam hlam X hX 1 =
      DualExpModule.ofPoly hu hg p C lam hlam X hX 1 := by simp
  change TorusTwistMod.of (expSlopeUnit hp)⁻¹
    (ACX.ofPoly hu hg C (lam ::ₘ X) _
      ((DualExpModule.cartanLinearEquiv hu hg hp C lam hlam X hX).symm
        (DualExpModule.ofPoly hu hg p C lam hlam X hX 1))) = _
  rw [← he1, LinearEquiv.symm_apply_apply]

@[simp, grind =] theorem dualExpModuleRankOneEquiv_symm_apply {p : k[X]} (hp : p.natDegree = 1)
    (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
    (hX : X ≤ rootsWithout u C lam) (r : k[X]) :
    (dualExpModuleRankOneEquiv hu hg hp C lam hlam X hX).symm
        (TorusTwistMod.of (expSlopeUnit hp)⁻¹
          (ACX.ofPoly hu hg C (lam ::ₘ X)
            ((cons_le_roots_iff_le_rootsWithout hlam X).mpr hX) r)) =
      cartanHom k g r • DualExpModule.ofPoly hu hg p C lam hlam X hX 1 := by
  rfl

/-- Classification of degree-1 dual exponential modules: two degree-1 `DualExpModule`s are
isomorphic over `SmithAlgebra k g` iff they have the same derivative `p'`, Casimir scalar `C`, and
augmented root multiset `lam ::ₘ X`. -/
theorem nonempty_linearEquiv_dualExpModule_rankOne_iff
    {p p' : k[X]} (hp : p.natDegree = 1) (hp' : p'.natDegree = 1)
    (C C' lam lam' : k)
    (hlam : lam ∈ (u + Polynomial.C C).roots) (hlam' : lam' ∈ (u + Polynomial.C C').roots)
    (X X' : Multiset k)
    (hX : X ≤ rootsWithout u C lam) (hX' : X' ≤ rootsWithout u C' lam') :
    Nonempty (DualExpModule hu hg p C lam hlam X hX ≃ₗ[SmithAlgebra k g]
        DualExpModule hu hg p' C' lam' hlam' X' hX') ↔
      p.derivative = p'.derivative ∧ C = C' ∧ lam ::ₘ X = lam' ::ₘ X' := by
  let e₁ := dualExpModuleRankOneEquiv hu hg hp C lam hlam X hX
  let e₂ := dualExpModuleRankOneEquiv hu hg hp' C' lam' hlam' X' hX'
  have hiff :
      Nonempty (DualExpModule hu hg p C lam hlam X hX ≃ₗ[SmithAlgebra k g]
          DualExpModule hu hg p' C' lam' hlam' X' hX') ↔
        Nonempty (TorusTwistMod (expSlopeUnit hp)⁻¹
            (ACX hu hg C (lam ::ₘ X) ((cons_le_roots_iff_le_rootsWithout hlam X).mpr hX)) ≃ₗ[
              SmithAlgebra k g]
          TorusTwistMod (expSlopeUnit hp')⁻¹
            (ACX hu hg C' (lam' ::ₘ X') ((cons_le_roots_iff_le_rootsWithout hlam' X').mpr hX'))) :=
    ⟨fun ⟨e⟩ ↦ ⟨(e₁.symm.trans e).trans e₂⟩, fun ⟨e⟩ ↦ ⟨(e₁.trans e).trans e₂.symm⟩⟩
  rw [hiff, nonempty_linearEquiv_torusTwistMod_acx_iff, inv_inj, expSlopeUnit_eq_iff hp hp']
  tauto

/-- Realization of the maximal-root rank-one module `TorusTwistMod (expSlopeUnit hp)⁻¹ (ACX ...)`
as a degree-1 dual exponential module `DualExpModule hu hg p C lam hlam (rootsWithout u C lam)`. -/
def acxRootsEquivDualExpModule {p : k[X]} (hp : p.natDegree = 1)
    (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots) :
    TorusTwistMod (expSlopeUnit hp)⁻¹ (ACX hu hg C (u + Polynomial.C C).roots le_rfl) ≃ₗ[
        SmithAlgebra k g]
      DualExpModule hu hg p C lam hlam (rootsWithout u C lam) le_rfl :=
  (torusTwistACXCongr hu hg (expSlopeUnit hp)⁻¹ C le_rfl
    ((cons_le_roots_iff_le_rootsWithout hlam (rootsWithout u C lam)).mpr le_rfl)
    (cons_rootsWithout hlam).symm).trans
    (dualExpModuleRankOneEquiv hu hg hp C lam hlam (rootsWithout u C lam) le_rfl).symm

@[simp, grind =] theorem acxRootsEquivDualExpModule_ofPoly_one {p : k[X]} (hp : p.natDegree = 1)
    (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots) :
    acxRootsEquivDualExpModule hu hg hp C lam hlam
        (TorusTwistMod.of (expSlopeUnit hp)⁻¹
          (ACX.ofPoly hu hg C (u + Polynomial.C C).roots le_rfl 1)) =
      DualExpModule.ofPoly hu hg p C lam hlam (rootsWithout u C lam) le_rfl 1 := by
  have hcongr : ∀ {X₁ X₂ : Multiset k} (hX₁ : X₁ ≤ (u + Polynomial.C C).roots)
      (hX₂ : X₂ ≤ (u + Polynomial.C C).roots) (hEq : X₁ = X₂),
      torusTwistACXCongr hu hg (expSlopeUnit hp)⁻¹ C hX₁ hX₂ hEq
        (TorusTwistMod.of (expSlopeUnit hp)⁻¹ (ACX.ofPoly hu hg C X₁ hX₁ 1)) =
      TorusTwistMod.of (expSlopeUnit hp)⁻¹ (ACX.ofPoly hu hg C X₂ hX₂ 1) := by
    intro X₁ X₂ hX₁ hX₂ hEq; subst hEq; rfl
  rw [acxRootsEquivDualExpModule, LinearEquiv.trans_apply, hcongr,
    dualExpModuleRankOneEquiv_symm_apply, map_one, one_smul]

end DualRankOneClassification

/-- Degree-1 exponential modules `ExpModule` and degree-1 dual exponential modules `DualExpModule`
together exhaust all isomorphism classes in `CategoryU1 k g`. -/
theorem isCartanFreeRankOne_iff_exists_expModule_or_dualExpModule
    {k : Type w} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
    (hu : delta k u = g) (hg : g ≠ 0) (M : ModuleCat.{w} (SmithAlgebra k g)) :
    isCartanFreeRankOne k g M ↔
      (∃ (p : k[X]) (_ : p.natDegree = 1) (C lam : k)
        (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
        (hX : X ≤ rootsWithout u C lam),
        Nonempty (M ≃ₗ[SmithAlgebra k g] ExpModule hu hg p C lam hlam X hX)) ∨
      (∃ (p : k[X]) (_ : p.natDegree = 1) (C lam : k)
        (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
        (hX : X ≤ rootsWithout u C lam),
        Nonempty (M ≃ₗ[SmithAlgebra k g] DualExpModule hu hg p C lam hlam X hX)) := by
  constructor
  · intro hM
    obtain ⟨α, C, X, hX, ⟨e⟩⟩ := (isCartanFreeRankOne_iff_exists_torusTwistMod_acx hu hg M).mp hM
    by_cases hXeq : X = (u + Polynomial.C C).roots
    · right
      have hdeg1 : 1 ≤ u.natDegree := (delta_ne_zero_iff_one_le_natDegree k u).mp (hu.symm ▸ hg)
      have hdegC : (u + Polynomial.C C).natDegree = u.natDegree :=
        Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; omega)
      have hne0 : u + Polynomial.C C ≠ 0 := fun h0 ↦ by simp [h0] at hdegC; omega
      obtain ⟨lam, hlam_root⟩ := IsAlgClosed.exists_root (u + Polynomial.C C) (by
        rw [Polynomial.degree_eq_natDegree hne0]
        exact_mod_cast (by omega : (u + Polynomial.C C).natDegree ≠ 0))
      have hlam : lam ∈ (u + Polynomial.C C).roots :=
        (Polynomial.mem_roots hne0).mpr hlam_root
      let p : k[X] := Polynomial.C ((α⁻¹ : kˣ) : k) * Polynomial.X
      have hp : p.natDegree = 1 := Polynomial.natDegree_C_mul_X ((α⁻¹ : kˣ) : k) α⁻¹.ne_zero
      have hslope : (expSlopeUnit hp)⁻¹ = α := by
        have hs : expSlopeUnit hp = α⁻¹ := Units.ext <| by
          change (Polynomial.C ((α⁻¹ : kˣ) : k) * Polynomial.X).coeff 1 = ((α⁻¹ : kˣ) : k)
          rw [Polynomial.coeff_C_mul_X]; simp
        rw [hs, inv_inv]
      refine ⟨p, hp, C, lam, hlam, rootsWithout u C lam, le_rfl, ?_⟩
      have he1 : M ≃ₗ[SmithAlgebra k g]
          TorusTwistMod α (ACX hu hg C (u + Polynomial.C C).roots le_rfl) :=
        e.trans (torusTwistACXCongr hu hg α C hX le_rfl hXeq)
      have he2 : TorusTwistMod α (ACX hu hg C (u + Polynomial.C C).roots le_rfl) ≃ₗ[
          SmithAlgebra k g]
          DualExpModule hu hg p C lam hlam (rootsWithout u C lam) le_rfl :=
        (torusTwistCongr hslope.symm).trans (acxRootsEquivDualExpModule hu hg hp C lam hlam)
      exact ⟨he1.trans he2⟩
    · left
      obtain ⟨p, hp, C', lam, hlam, X', hX', ⟨eExp⟩⟩ :=
        (exists_expModule_rankOne_equiv_torusTwistMod_acx_iff_ne hu hg α C X hX).mpr hXeq
      exact ⟨p, hp, C', lam, hlam, X', hX', ⟨e.trans eExp⟩⟩
  · rintro (⟨p, hp, C, lam, hlam, X, hX, ⟨e⟩⟩ | ⟨p, hp, C, lam, hlam, X, hX, ⟨e⟩⟩)
    · exact (isCartanFreeRankOne_iff_exists_torusTwistMod_acx hu hg M).mpr
        ⟨expSlopeUnit hp, C, X, hX.trans (rootsWithout_le u C lam),
          ⟨e.trans (expModuleRankOneEquiv hu hg hp C lam hlam X hX)⟩⟩
    · exact (isCartanFreeRankOne_iff_exists_torusTwistMod_acx hu hg M).mpr
        ⟨(expSlopeUnit hp)⁻¹, C, lam ::ₘ X, (cons_le_roots_iff_le_rootsWithout hlam X).mpr hX,
          ⟨e.trans (dualExpModuleRankOneEquiv hu hg hp C lam hlam X hX)⟩⟩

end RankOneDualExpModule

end Papers.arxiv_2308_07881
