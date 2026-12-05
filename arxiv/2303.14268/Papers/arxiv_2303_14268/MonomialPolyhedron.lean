module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rasha Almughrabi, "Bergman Kernels of Two
   Dimensional Monomial Polyhedra", arXiv:2303.14268, https://arxiv.org/abs/2303.14268. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14268.Defs
public import Papers.arxiv_2303_14268.HartogsTriangle
public import Papers.arxiv_2303_14268.MatrixDecomposition

import PaperLib.Analysis.SeveralComplexVariables.BergmanRemovability
import PaperLib.Analysis.SeveralComplexVariables.BergmanTransformation
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Bergman Kernel of Two-Dimensional Monomial Polyhedra

This module formalizes Theorems 1 and 2 from
Rasha Almughrabi, *Bergman Kernels of Two Dimensional Monomial Polyhedra* (`arXiv:2303.14268v3`),
proved under standard Lean axioms.

## Main declarations

* `monomialMap`, `differentiableOn_monomialMap`, `det_fderiv_monomialMap`, `monomialMap_comp`:
  holomorphic monomial mappings on `(ℂˣ)²`, their composition law, and complex Jacobian
  determinants.
* `isBiholomorphicOn_monomialMap_hermiteL`: explicit biholomorphism between the punctured
  monomial polyhedron `U \ ⋃ i, {z | z i = 0}` and the punctured quotient model
  `quotientModelDomain k₁ k₂ \ {w | w 0 = 0}`.
* `monomialPolyNumerator_support_range2`, `monomialPolyNumerator_support_range1`,
  `hasSum_monomialPolyNumerator`: parallelogram and rectangular support bounds and finite `ℕ × ℕ`
  sum representation for `monomialPolyNumerator A`.
* `bergmanKernel_monomialPolyhedron_eq`, `bergmanKernel_monomialPolyhedron_of_det_ne_zero`,
  `bergmanKernel_isMonomialPolyhedron`: the explicit rational formula for the Bergman kernel on
  every bounded two-dimensional monomial polyhedron.

## Source correspondence (`paperv3.tex`)

* Theorem 1 (`\label{mainthm1}`, lines 193-201, 652-840, 892-929):
  `bergmanKernel_monomialPolyhedron_eq`, `bergmanKernel_monomialPolyhedron_of_det_ne_zero`,
  `bergmanKernel_isMonomialPolyhedron`.
* Theorem 2 & support bounds (`\label{mainthm2}`,
  lines 244-267, 844-921): `monomialPolyNumerator_support_range2`,
  `monomialPolyNumerator_support_range1`, `hasSum_monomialPolyNumerator`.
-/

public section

namespace Papers.arxiv_2303_14268

open Complex MeasureTheory Metric Matrix Set
open scoped ComplexConjugate

/-! ### Monomial Maps, Composition, and Complex Jacobian Determinant -/

/-- The holomorphic monomial map `z ↦ (z 0 ^ M 0 0 * z 1 ^ M 0 1, z 0 ^ M 1 0 * z 1 ^ M 1 1)`
associated to a `2 × 2` integer matrix `M`. -/
noncomputable def monomialMap (M : Matrix (Fin 2) (Fin 2) ℤ)
    (z : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![z 0 ^ M 0 0 * z 1 ^ M 0 1, z 0 ^ M 1 0 * z 1 ^ M 1 1]

theorem monomialMap_def (M : Matrix (Fin 2) (Fin 2) ℤ) (z : EuclideanSpace ℂ (Fin 2)) :
    monomialMap M z = WithLp.toLp 2 ![z 0 ^ M 0 0 * z 1 ^ M 0 1, z 0 ^ M 1 0 * z 1 ^ M 1 1] := by
  rw [monomialMap]

@[simp] theorem monomialMap_apply (M : Matrix (Fin 2) (Fin 2) ℤ) (z : EuclideanSpace ℂ (Fin 2))
    (i : Fin 2) :
    monomialMap M z i = ![z 0 ^ M 0 0 * z 1 ^ M 0 1, z 0 ^ M 1 0 * z 1 ^ M 1 1] i := by
  rw [monomialMap_def]

@[simp] theorem monomialMap_one (z : EuclideanSpace ℂ (Fin 2)) : monomialMap 1 z = z := by
  ext i
  fin_cases i <;> simp [monomialMap_apply]

private lemma monomialMap_coord_ne_zero (M : Matrix (Fin 2) (Fin 2) ℤ)
    {z : EuclideanSpace ℂ (Fin 2)} (hz0 : z 0 ≠ 0) (hz1 : z 1 ≠ 0) (i : Fin 2) :
    monomialMap M z i ≠ 0 := by
  fin_cases i <;> simp [monomialMap_apply, zpow_ne_zero, hz0, hz1]

/-- Composition law for monomial maps on points with nonzero coordinates:
`monomialMap M₁ (monomialMap M₂ z) = monomialMap (M₁ * M₂) z`. -/
theorem monomialMap_comp (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ) {z : EuclideanSpace ℂ (Fin 2)}
    (hz0 : z 0 ≠ 0) (hz1 : z 1 ≠ 0) :
    monomialMap M₁ (monomialMap M₂ z) = monomialMap (M₁ * M₂) z := by
  ext i
  simp only [monomialMap_apply]
  fin_cases i <;> dsimp
  · rw [mul_zpow, mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul,
      ← _root_.zpow_mul, ← _root_.zpow_mul]
    calc z 0 ^ (M₂ 0 0 * M₁ 0 0) * z 1 ^ (M₂ 0 1 * M₁ 0 0) *
          (z 0 ^ (M₂ 1 0 * M₁ 0 1) * z 1 ^ (M₂ 1 1 * M₁ 0 1))
        = (z 0 ^ (M₂ 0 0 * M₁ 0 0) * z 0 ^ (M₂ 1 0 * M₁ 0 1)) *
            (z 1 ^ (M₂ 0 1 * M₁ 0 0) * z 1 ^ (M₂ 1 1 * M₁ 0 1)) := by ring
      _ = z 0 ^ (M₂ 0 0 * M₁ 0 0 + M₂ 1 0 * M₁ 0 1) *
            z 1 ^ (M₂ 0 1 * M₁ 0 0 + M₂ 1 1 * M₁ 0 1) := by
          rw [← zpow_add₀ hz0, ← zpow_add₀ hz1]
      _ = z 0 ^ (M₁ * M₂) 0 0 * z 1 ^ (M₁ * M₂) 0 1 := by
          simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · rw [mul_zpow, mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul,
      ← _root_.zpow_mul, ← _root_.zpow_mul]
    calc z 0 ^ (M₂ 0 0 * M₁ 1 0) * z 1 ^ (M₂ 0 1 * M₁ 1 0) *
          (z 0 ^ (M₂ 1 0 * M₁ 1 1) * z 1 ^ (M₂ 1 1 * M₁ 1 1))
        = (z 0 ^ (M₂ 0 0 * M₁ 1 0) * z 0 ^ (M₂ 1 0 * M₁ 1 1)) *
            (z 1 ^ (M₂ 0 1 * M₁ 1 0) * z 1 ^ (M₂ 1 1 * M₁ 1 1)) := by ring
      _ = z 0 ^ (M₂ 0 0 * M₁ 1 0 + M₂ 1 0 * M₁ 1 1) *
            z 1 ^ (M₂ 0 1 * M₁ 1 0 + M₂ 1 1 * M₁ 1 1) := by
          rw [← zpow_add₀ hz0, ← zpow_add₀ hz1]
      _ = z 0 ^ (M₁ * M₂) 1 0 * z 1 ^ (M₁ * M₂) 1 1 := by
          simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma hasFDerivAt_monomialMap (M : Matrix (Fin 2) (Fin 2) ℤ)
    {z : EuclideanSpace ℂ (Fin 2)} (hz0 : z 0 ≠ 0) (hz1 : z 1 ≠ 0) :
    let π₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 0
    let π₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 1
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    let D₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
      z 0 ^ M 0 0 • (((M 0 1 : ℂ) * z 1 ^ (M 0 1 - 1)) • π₁) +
        z 1 ^ M 0 1 • (((M 0 0 : ℂ) * z 0 ^ (M 0 0 - 1)) • π₀)
    let D₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
      z 0 ^ M 1 0 • (((M 1 1 : ℂ) * z 1 ^ (M 1 1 - 1)) • π₁) +
        z 1 ^ M 1 1 • (((M 1 0 : ℂ) * z 0 ^ (M 1 0 - 1)) • π₀)
    HasFDerivAt (monomialMap M) (D₀.smulRight e₀ + D₁.smulRight e₁) z := by
  intro π₀ π₁ e₀ e₁ D₀ D₁
  have hrow : ∀ m n : ℤ,
      HasFDerivAt (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0 ^ m * x 1 ^ n)
        (z 0 ^ m • (((n : ℂ) * z 1 ^ (n - 1)) • π₁) +
          z 1 ^ n • (((m : ℂ) * z 0 ^ (m - 1)) • π₀)) z := fun m n ↦ by
    have h0 := (hasDerivAt_zpow m (z 0) (Or.inl hz0)).comp_hasFDerivAt z π₀.hasFDerivAt
    have h1 := (hasDerivAt_zpow n (z 1) (Or.inl hz1)).comp_hasFDerivAt z π₁.hasFDerivAt
    exact h0.mul h1
  rw [show monomialMap M = fun x ↦
      (x 0 ^ M 0 0 * x 1 ^ M 0 1) • e₀ + (x 0 ^ M 1 0 * x 1 ^ M 1 1) • e₁ from
    funext fun x ↦ by ext i; fin_cases i <;> simp [monomialMap_apply, e₀, e₁]]
  exact ((hrow (M 0 0) (M 0 1)).smul_const e₀).add ((hrow (M 1 0) (M 1 1)).smul_const e₁)

/-- Every monomial map `monomialMap M` is complex differentiable on `{z | z 0 ≠ 0 ∧ z 1 ≠ 0}`. -/
theorem differentiableOn_monomialMap (M : Matrix (Fin 2) (Fin 2) ℤ) :
    DifferentiableOn ℂ (monomialMap M) {z : EuclideanSpace ℂ (Fin 2) | z 0 ≠ 0 ∧ z 1 ≠ 0} :=
  fun _ hz ↦ (hasFDerivAt_monomialMap M hz.1 hz.2).differentiableAt.differentiableWithinAt

/-- Complex Jacobian determinant of `monomialMap M` at a point with nonzero coordinates. -/
theorem det_fderiv_monomialMap (M : Matrix (Fin 2) (Fin 2) ℤ)
    {z : EuclideanSpace ℂ (Fin 2)} (hz0 : z 0 ≠ 0) (hz1 : z 1 ≠ 0) :
    LinearMap.det (fderiv ℂ (monomialMap M) z).toLinearMap =
      (M.det : ℂ) * z 0 ^ (M 0 0 + M 1 0 - 1) * z 1 ^ (M 0 1 + M 1 1 - 1) := by
  have hf := (hasFDerivAt_monomialMap M hz0 hz1).fderiv
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hcol (k i : Fin 2) :
      LinearMap.toMatrix b b (fderiv ℂ (monomialMap M) z).toLinearMap i k =
        ![![(M 0 0 : ℂ) * z 0 ^ (M 0 0 - 1) * z 1 ^ M 0 1,
            (M 0 1 : ℂ) * z 0 ^ M 0 0 * z 1 ^ (M 0 1 - 1)],
          ![(M 1 0 : ℂ) * z 0 ^ (M 1 0 - 1) * z 1 ^ M 1 1,
            (M 1 1 : ℂ) * z 0 ^ M 1 0 * z 1 ^ (M 1 1 - 1)]] i k := by
    rw [LinearMap.toMatrix_apply]
    change (EuclideanSpace.basisFun (Fin 2) ℂ).repr
      (fderiv ℂ (monomialMap M) z (EuclideanSpace.basisFun (Fin 2) ℂ k)) i = _
    rw [EuclideanSpace.basisFun_repr, hf, EuclideanSpace.basisFun_apply]
    fin_cases k <;> fin_cases i <;> simp <;> ring
  rw [hcol 0 0, hcol 0 1, hcol 1 0, hcol 1 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0a : z 0 ^ (M 0 0 - 1) * z 0 ^ M 1 0 = z 0 ^ (M 0 0 + M 1 0 - 1) := by
    rw [← zpow_add₀ hz0]; congr 1; ring
  have h0b : z 0 ^ M 0 0 * z 0 ^ (M 1 0 - 1) = z 0 ^ (M 0 0 + M 1 0 - 1) := by
    rw [← zpow_add₀ hz0]; congr 1; ring
  have h1a : z 1 ^ M 0 1 * z 1 ^ (M 1 1 - 1) = z 1 ^ (M 0 1 + M 1 1 - 1) := by
    rw [← zpow_add₀ hz1]; congr 1; ring
  have h1b : z 1 ^ (M 0 1 - 1) * z 1 ^ M 1 1 = z 1 ^ (M 0 1 + M 1 1 - 1) := by
    rw [← zpow_add₀ hz1]; congr 1; ring
  rw [Matrix.det_fin_two]
  push_cast
  linear_combination
    (M 0 0 : ℂ) * (M 1 1 : ℂ) * z 1 ^ M 0 1 * z 1 ^ (M 1 1 - 1) * h0a +
    (M 0 0 : ℂ) * (M 1 1 : ℂ) * z 0 ^ (M 0 0 + M 1 0 - 1) * h1a -
    (M 0 1 : ℂ) * (M 1 0 : ℂ) * z 1 ^ (M 0 1 - 1) * z 1 ^ M 1 1 * h0b -
    (M 0 1 : ℂ) * (M 1 0 : ℂ) * z 0 ^ (M 0 0 + M 1 0 - 1) * h1b

/-! ### Punctured Biholomorphism Between Monomial Polyhedron and Quotient Model -/

private lemma adjugate_adjugate_fin_two (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M.adjugate.adjugate = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

private lemma hermiteH_adjugate_mul_hermiteL {B : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < B.det) :
    let A := reducedMatrix B
    (hermiteH A).adjugate * hermiteL A = A.adjugate := by
  intro A
  have hAdet : 0 < A.det := det_reducedMatrix_pos hdet
  have hcol := reducedMatrix_col_coprime hdet.ne'
  have h := congrArg Matrix.adjugate (adjugate_hermiteL_mul_hermiteH hAdet hcol.1 hcol.2)
  rwa [Matrix.adjugate_mul_distrib, adjugate_adjugate_fin_two] at h

private lemma hermiteL_cond1 {B : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < B.det) :
    let A := reducedMatrix B
    hermiteL A 0 0 * A.det + hermiteQuotH A * A 1 0 = A 1 1 := by
  intro A
  have h00 := congrFun (congrFun (hermiteH_adjugate_mul_hermiteL hdet) 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.adjugate_fin_two] at h00
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hermiteH_11,
    hermiteH_01, hermiteL_10] at h00
  linarith

private lemma hermiteL_cond2 {B : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < B.det) :
    let A := reducedMatrix B
    hermiteL A 0 1 * A.det - hermiteQuotH A * A 0 0 = -A 0 1 := by
  intro A
  have h01 := congrFun (congrFun (hermiteH_adjugate_mul_hermiteL hdet) 0) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.adjugate_fin_two] at h01
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hermiteH_11,
    hermiteH_01, hermiteL_11] at h01
  linarith

private lemma gcdFactor_adjugate_mul_hermiteH_adjugate_mul_hermiteL
    {B : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < B.det) :
    let A := reducedMatrix B
    (gcdFactorMatrix B).adjugate * ((hermiteH A).adjugate * hermiteL A) = B := by
  intro A
  rw [hermiteH_adjugate_mul_hermiteL hdet, ← Matrix.adjugate_mul_distrib,
    ← adjugate_eq_reducedMatrix_mul_gcdFactorMatrix B, adjugate_adjugate_fin_two]

private lemma mem_monomialPolyhedron_iff_monomialMap_mem_quotientModelDomain
    {B : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < B.det)
    {z : EuclideanSpace ℂ (Fin 2)} (hz0 : z 0 ≠ 0) (hz1 : z 1 ≠ 0) :
    let A := reducedMatrix B
    let L := hermiteL A
    let k₁ := A.det.natAbs
    let k₂ := (hermiteQuotH A).natAbs
    z ∈ monomialPolyhedron B ↔
      monomialMap L z ∈ quotientModelDomain k₁ k₂ \ {w : EuclideanSpace ℂ (Fin 2) | w 0 = 0} := by
  intro A L k₁ k₂
  have hAdet : 0 < A.det := det_reducedMatrix_pos hdet
  have hcol := reducedMatrix_col_coprime hdet.ne'
  have hk₂_nn : 0 ≤ hermiteQuotH A := hermiteQuotH_nonneg hAdet hcol.1 hcol.2
  have hk₁_cast : (k₁ : ℤ) = A.det := Int.natAbs_of_nonneg hAdet.le
  have hk₂_cast : (k₂ : ℤ) = hermiteQuotH A := Int.natAbs_of_nonneg hk₂_nn
  set w : EuclideanSpace ℂ (Fin 2) := monomialMap L z
  have hw0 : w 0 ≠ 0 := monomialMap_coord_ne_zero L hz0 hz1 0
  have hw1 : w 1 ≠ 0 := monomialMap_coord_ne_zero L hz0 hz1 1
  have hnz : ∀ k : Fin 2, z k ≠ 0 := fun k ↦ by fin_cases k <;> assumption
  let x : Fin 2 → ℝ := fun k ↦ Real.log ‖z k‖
  let y : Fin 2 → ℝ := fun k ↦ Real.log ‖w k‖
  have hx_iff : z ∈ monomialPolyhedron B ↔
      ∀ i : Fin 2, (B.map (Int.cast : ℤ → ℝ) *ᵥ x) i < 0 := by
    rw [← exp_mem_monomialPolyhedron_iff B x]
    have hnorm : ∀ k : Fin 2,
        ‖((WithLp.equiv 2 (Fin 2 → ℂ)).symm fun j ↦ (Real.exp (x j) : ℂ)) k‖ = ‖z k‖ := fun k ↦ by
      change ‖(Real.exp (Real.log ‖z k‖) : ℂ)‖ = ‖z k‖
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_log (norm_pos_iff.mpr (hnz k))]
    simp only [mem_monomialPolyhedron_iff, hnorm]
  have hy_eq : y = L.map (Int.cast : ℤ → ℝ) *ᵥ x := by
    ext i
    have hlog : Real.log ‖w i‖ =
        (L i 0 : ℝ) * Real.log ‖z 0‖ + (L i 1 : ℝ) * Real.log ‖z 1‖ := by
      have hwi : w i = z 0 ^ L i 0 * z 1 ^ L i 1 := by fin_cases i <;> simp [w, monomialMap_apply]
      rw [hwi, norm_mul, norm_zpow, norm_zpow,
        Real.log_mul (zpow_ne_zero _ (norm_ne_zero_iff.mpr hz0))
          (zpow_ne_zero _ (norm_ne_zero_iff.mpr hz1)),
        Real.log_zpow, Real.log_zpow]
    simpa [y, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hlog
  have hBfact : B.map (Int.cast : ℤ → ℝ) *ᵥ x =
      ((gcdFactorMatrix B).adjugate.map (Int.cast : ℤ → ℝ)) *ᵥ
        (((hermiteH A).adjugate.map (Int.cast : ℤ → ℝ)) *ᵥ y) := by
    have hcast : ∀ M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ,
        (M₁ * M₂).map (Int.cast : ℤ → ℝ) =
          M₁.map (Int.cast : ℤ → ℝ) * M₂.map (Int.cast : ℤ → ℝ) := fun M₁ M₂ ↦ by
      change (Int.castRingHom ℝ).mapMatrix (M₁ * M₂) =
        (Int.castRingHom ℝ).mapMatrix M₁ * (Int.castRingHom ℝ).mapMatrix M₂
      exact map_mul (Int.castRingHom ℝ).mapMatrix M₁ M₂
    rw [hy_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hcast, ← hcast, Matrix.mul_assoc,
      gcdFactor_adjugate_mul_hermiteH_adjugate_mul_hermiteL hdet]
  have hg0 : (0 : ℝ) < (gcdFactorMatrix B 1 1 : ℝ) :=
    Int.cast_pos.mpr (gcdFactorMatrix_11_pos hdet.ne')
  have hg1 : (0 : ℝ) < (gcdFactorMatrix B 0 0 : ℝ) :=
    Int.cast_pos.mpr (gcdFactorMatrix_00_pos hdet.ne')
  let v := ((hermiteH A).adjugate.map (Int.cast : ℤ → ℝ)) *ᵥ y
  have hdiag : (∀ i : Fin 2, (B.map (Int.cast : ℤ → ℝ) *ᵥ x) i < 0) ↔ v 0 < 0 ∧ v 1 < 0 := by
    rw [hBfact, Fin.forall_fin_two]
    have h0 : (((gcdFactorMatrix B).adjugate.map (Int.cast : ℤ → ℝ)) *ᵥ v) 0 =
        (gcdFactorMatrix B 1 1 : ℝ) * v 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    have h1 : (((gcdFactorMatrix B).adjugate.map (Int.cast : ℤ → ℝ)) *ᵥ v) 1 =
        (gcdFactorMatrix B 0 0 : ℝ) * v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    rw [h0, h1]
    exact ⟨fun ⟨ha, hb⟩ ↦
        ⟨(mul_neg_iff.mp ha).elim (fun h ↦ h.2) (fun h ↦ False.elim (by linarith)),
          (mul_neg_iff.mp hb).elim (fun h ↦ h.2) (fun h ↦ False.elim (by linarith))⟩,
      fun ⟨ha, hb⟩ ↦ ⟨mul_neg_of_pos_of_neg hg0 ha, mul_neg_of_pos_of_neg hg1 hb⟩⟩
  have hv0 : v 0 < 0 ↔ ‖w 0‖ ^ k₁ < ‖w 1‖ ^ k₂ := by
    have hv0_eq : v 0 = Real.log (‖w 0‖ ^ k₁) - Real.log (‖w 1‖ ^ k₂) := by
      have h1 : (A.det : ℝ) = (k₁ : ℝ) := by exact_mod_cast hk₁_cast.symm
      have h2 : (hermiteQuotH A : ℝ) = (k₂ : ℝ) := by exact_mod_cast hk₂_cast.symm
      simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hermiteH_11, hermiteH_01, hermiteH_10, hermiteH_00, Int.cast_neg]
      rw [h1, h2, Real.log_pow, Real.log_pow]
      simp only [y]
      ring
    rw [hv0_eq, sub_lt_zero, Real.log_lt_log_iff (pow_pos (norm_pos_iff.mpr hw0) k₁)
      (pow_pos (norm_pos_iff.mpr hw1) k₂)]
  have hv1 : v 1 < 0 ↔ ‖w 1‖ < 1 := by
    have hv1_eq : v 1 = Real.log ‖w 1‖ := by
      simp [v, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    rw [hv1_eq, Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hw1), Real.exp_zero]
  rw [hx_iff, hdiag, hv0, hv1, Set.mem_sdiff, mem_quotientModelDomain_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨⟨ha, norm_pos_iff.mpr hw1, hb⟩, hw0⟩, fun ⟨⟨ha, _, hb⟩, _⟩ ↦ ⟨ha, hb⟩⟩

/-- The monomial map `monomialMap (hermiteL (reducedMatrix B))` is biholomorphic from
`monomialPolyhedron B \ ⋃ i, {z | z i = 0}` onto `quotientModelDomain k₁ k₂ \ {w | w 0 = 0}`. -/
theorem isBiholomorphicOn_monomialMap_hermiteL {B : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < B.det) :
    let A := reducedMatrix B
    let L := hermiteL A
    let k₁ := A.det.natAbs
    let k₂ := (hermiteQuotH A).natAbs
    Complex.IsBiholomorphicOn (monomialMap L)
      (monomialPolyhedron B \ ⋃ i : Fin 2, {z : EuclideanSpace ℂ (Fin 2) | z i = 0})
      (quotientModelDomain k₁ k₂ \ {w : EuclideanSpace ℂ (Fin 2) | w 0 = 0}) := by
  intro A L k₁ k₂
  have hAdet : 0 < A.det := det_reducedMatrix_pos hdet
  have hcol := reducedMatrix_col_coprime hdet.ne'
  have hLdet : L.det = 1 := det_hermiteL hAdet hcol.1 hcol.2
  have hU_sub : monomialPolyhedron B \ ⋃ i : Fin 2, {z : EuclideanSpace ℂ (Fin 2) | z i = 0} ⊆
      {z : EuclideanSpace ℂ (Fin 2) | z 0 ≠ 0 ∧ z 1 ≠ 0} := fun z hz ↦
    ⟨fun h0 ↦ hz.2 (Set.mem_iUnion.mpr ⟨0, h0⟩), fun h1 ↦ hz.2 (Set.mem_iUnion.mpr ⟨1, h1⟩)⟩
  have hV_sub : quotientModelDomain k₁ k₂ \ {w : EuclideanSpace ℂ (Fin 2) | w 0 = 0} ⊆
      {w : EuclideanSpace ℂ (Fin 2) | w 0 ≠ 0 ∧ w 1 ≠ 0} := fun w hw ↦
    ⟨hw.2, norm_ne_zero_iff.mp ((mem_quotientModelDomain_iff k₁ k₂ w).mp hw.1).2.1.ne'⟩
  have hmaps_UV : MapsTo (monomialMap L)
      (monomialPolyhedron B \ ⋃ i : Fin 2, {z : EuclideanSpace ℂ (Fin 2) | z i = 0})
      (quotientModelDomain k₁ k₂ \ {w : EuclideanSpace ℂ (Fin 2) | w 0 = 0}) := fun z hz ↦
    (mem_monomialPolyhedron_iff_monomialMap_mem_quotientModelDomain hdet (hU_sub hz).1
      (hU_sub hz).2).mp hz.1
  have hleft : LeftInvOn (monomialMap L.adjugate) (monomialMap L)
      (monomialPolyhedron B \ ⋃ i : Fin 2, {z : EuclideanSpace ℂ (Fin 2) | z i = 0}) :=
    fun z hz ↦ by
      rw [monomialMap_comp L.adjugate L (hU_sub hz).1 (hU_sub hz).2,
        Matrix.adjugate_mul, hLdet, one_smul, monomialMap_one]
  have hright : RightInvOn (monomialMap L.adjugate) (monomialMap L)
      (quotientModelDomain k₁ k₂ \ {w : EuclideanSpace ℂ (Fin 2) | w 0 = 0}) := fun w hw ↦ by
    rw [monomialMap_comp L L.adjugate (hV_sub hw).1 (hV_sub hw).2,
      Matrix.mul_adjugate, hLdet, one_smul, monomialMap_one]
  have hmaps_VU : MapsTo (monomialMap L.adjugate)
      (quotientModelDomain k₁ k₂ \ {w : EuclideanSpace ℂ (Fin 2) | w 0 = 0})
      (monomialPolyhedron B \ ⋃ i : Fin 2, {z : EuclideanSpace ℂ (Fin 2) | z i = 0}) :=
    fun w hw ↦ by
      have hz0 : monomialMap L.adjugate w 0 ≠ 0 :=
        monomialMap_coord_ne_zero L.adjugate (hV_sub hw).1 (hV_sub hw).2 0
      have hz1 : monomialMap L.adjugate w 1 ≠ 0 :=
        monomialMap_coord_ne_zero L.adjugate (hV_sub hw).1 (hV_sub hw).2 1
      have hw' : monomialMap L (monomialMap L.adjugate w) ∈
          quotientModelDomain k₁ k₂ \ {w : EuclideanSpace ℂ (Fin 2) | w 0 = 0} := by
        simpa [hright hw] using hw
      refine ⟨(mem_monomialPolyhedron_iff_monomialMap_mem_quotientModelDomain hdet hz0 hz1).mpr
        hw', fun hi ↦ ?_⟩
      rcases Set.mem_iUnion.mp hi with ⟨i, hi⟩
      fin_cases i <;> [exact hz0 hi; exact hz1 hi]
  exact Complex.IsBiholomorphicOn.of_inv
    ((differentiableOn_monomialMap L).mono hU_sub)
    ((differentiableOn_monomialMap L.adjugate).mono hV_sub)
    hmaps_UV hmaps_VU hleft hright

/-! ### Support Bounds and Finite-Sum Representation of `monomialPolyNumerator` -/

/-- Parallelogram support bounds for nonzero terms of `monomialPolyNumerator A` when
`0 < A.det`. -/
theorem monomialPolyNumerator_support_range2 {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    {γ₀ γ₁ : ℤ}
    (hcoeff : polyDegCoeff A.det (exponentShift A ![γ₀, γ₁]) *
      polyDegCoeff A.det (exponentShift (A * swapMatR) ![γ₀, γ₁]) ≠ 0) :
    (0 ≤ A 0 0 * γ₀ + A 1 0 * γ₁ - 2 * A 0 0 * A 1 0 + A 0 0 + A 1 0 - 2 * A 1 0 * A 0 1 - 1 ∧
      A 0 0 * γ₀ + A 1 0 * γ₁ - 2 * A 0 0 * A 1 0 + A 0 0 + A 1 0 - 2 * A 1 0 * A 0 1 - 1 ≤
        2 * A.det - 2) ∧
    (0 ≤ A 0 1 * γ₀ + A 1 1 * γ₁ - 2 * A 1 0 * A 0 1 + A 0 1 + A 1 1 - 2 * A 0 1 * A 1 1 - 1 ∧
      A 0 1 * γ₀ + A 1 1 * γ₁ - 2 * A 1 0 * A 0 1 + A 0 1 + A 1 1 - 2 * A 0 1 * A 1 1 - 1 ≤
        2 * A.det - 2) := by
  have h1 := left_ne_zero_of_mul hcoeff
  have h2 := right_ne_zero_of_mul hcoeff
  have h1_ge : 0 ≤ exponentShift A ![γ₀, γ₁] :=
    by_contra fun hlt ↦ h1 (polyDegCoeff_eq_zero_of_lt (not_le.mp hlt))
  have h1_le : exponentShift A ![γ₀, γ₁] ≤ 2 * A.det - 2 :=
    by_contra fun hgt ↦ h1 (polyDegCoeff_eq_zero_of_gt (not_le.mp hgt))
  have h2_ge : 0 ≤ exponentShift (A * swapMatR) ![γ₀, γ₁] :=
    by_contra fun hlt ↦ h2 (polyDegCoeff_eq_zero_of_lt (not_le.mp hlt))
  have h2_le : exponentShift (A * swapMatR) ![γ₀, γ₁] ≤ 2 * A.det - 2 :=
    by_contra fun hgt ↦ h2 (polyDegCoeff_eq_zero_of_gt (not_le.mp hgt))
  rw [exponentShift_of_det_pos hdet] at h1_ge h1_le
  rw [exponentShift_mul_swapMatR_of_det_pos hdet] at h2_ge h2_le
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1_ge h1_le h2_ge h2_le
  exact ⟨⟨h1_ge, h1_le⟩, ⟨h2_ge, h2_le⟩⟩

private lemma diag_pos_of_det_pos_of_nonneg {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    (hnonneg : ∀ i j : Fin 2, 0 ≤ A i j) : 0 < A 0 0 ∧ 0 < A 1 1 := by
  have h00 := hnonneg 0 0
  have h01 := hnonneg 0 1
  have h10 := hnonneg 1 0
  have h11 := hnonneg 1 1
  rw [Matrix.det_fin_two] at hdet
  have hmul : 0 < A 0 0 * A 1 1 := by nlinarith
  exact ⟨lt_of_le_of_ne h00 fun h ↦ by rw [← h, zero_mul] at hmul; omega,
    lt_of_le_of_ne h11 fun h ↦ by rw [← h, mul_zero] at hmul; omega⟩

/-- Rectangular support bounds for nonzero terms of `monomialPolyNumerator A` when
`0 < A.det` and all entries of `A` are nonnegative. -/
theorem monomialPolyNumerator_support_range1 {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    (hnonneg : ∀ i j : Fin 2, 0 ≤ A i j) {γ₀ γ₁ : ℤ}
    (hcoeff : polyDegCoeff A.det (exponentShift A ![γ₀, γ₁]) *
      polyDegCoeff A.det (exponentShift (A * swapMatR) ![γ₀, γ₁]) ≠ 0) :
    (0 ≤ γ₀ ∧ γ₀ ≤ 2 * A 1 0 + 2 * A 1 1 - 2) ∧
      (0 ≤ γ₁ ∧ γ₁ ≤ 2 * A 0 0 + 2 * A 0 1 - 2) := by
  obtain ⟨⟨h1_ge, h1_le⟩, ⟨h2_ge, h2_le⟩⟩ := monomialPolyNumerator_support_range2 hdet hcoeff
  obtain ⟨ha00, ha11⟩ := diag_pos_of_det_pos_of_nonneg hdet hnonneg
  have ha01 := hnonneg 0 1
  have ha10 := hnonneg 1 0
  have hAdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  set L₁ : ℤ := A 0 0 * γ₀ + A 1 0 * γ₁
  set L₂ : ℤ := A 0 1 * γ₀ + A 1 1 * γ₁
  set m₁ : ℤ := 2 * A 0 0 * A 1 0 - A 0 0 - A 1 0 + 2 * A 1 0 * A 0 1 + 1
  set n₁ : ℤ := 2 * A 0 0 * A 1 1 - A 0 0 - A 1 0 + 2 * A 0 0 * A 1 0 - 1
  set m₂ : ℤ := 2 * A 1 0 * A 0 1 - A 0 1 - A 1 1 + 2 * A 0 1 * A 1 1 + 1
  set n₂ : ℤ := 2 * A 0 0 * A 1 1 - A 0 1 - A 1 1 + 2 * A 0 1 * A 1 1 - 1
  have hm1 : m₁ ≤ L₁ := by dsimp only [L₁, m₁]; linarith
  have hn1 : L₁ ≤ n₁ := by dsimp only [L₁, n₁]; rw [hAdet] at h1_le; linarith
  have hm2 : m₂ ≤ L₂ := by dsimp only [L₂, m₂]; linarith
  have hn2 : L₂ ≤ n₂ := by dsimp only [L₂, n₂]; rw [hAdet] at h2_le; linarith
  have hdet_γ0 : A.det * γ₀ = A 1 1 * L₁ - A 1 0 * L₂ := by rw [hAdet]; dsimp only [L₁, L₂]; ring
  have hdet_γ1 : A.det * γ₁ = A 0 0 * L₂ - A 0 1 * L₁ := by rw [hAdet]; dsimp only [L₁, L₂]; ring
  have hid0_lo : A 1 1 * m₁ - A 1 0 * n₂ = -A.det + (A 1 0 + A 1 1) := by
    rw [hAdet]; dsimp only [m₁, n₂]; ring
  have hid0_hi : A 1 1 * n₁ - A 1 0 * m₂ =
      (2 * A 1 0 + 2 * A 1 1 - 1) * A.det - (A 1 0 + A 1 1) := by
    rw [hAdet]; dsimp only [n₁, m₂]; ring
  have hid1_lo : A 0 0 * m₂ - A 0 1 * n₁ = -A.det + (A 0 0 + A 0 1) := by
    rw [hAdet]; dsimp only [m₂, n₁]; ring
  have hid1_hi : A 0 0 * n₂ - A 0 1 * m₁ =
      (2 * A 0 0 + 2 * A 0 1 - 1) * A.det - (A 0 0 + A 0 1) := by
    rw [hAdet]; dsimp only [n₂, m₁]; ring
  have hγ0_lo : -A.det < A.det * γ₀ := by
    have ha := mul_le_mul_of_nonneg_left hm1 ha11.le
    have hb := mul_le_mul_of_nonneg_left hn2 ha10
    linarith
  have hγ0_hi : A.det * γ₀ < (2 * A 1 0 + 2 * A 1 1 - 1) * A.det := by
    have ha := mul_le_mul_of_nonneg_left hn1 ha11.le
    have hb := mul_le_mul_of_nonneg_left hm2 ha10
    linarith
  have hγ1_lo : -A.det < A.det * γ₁ := by
    have ha := mul_le_mul_of_nonneg_left hm2 ha00.le
    have hb := mul_le_mul_of_nonneg_left hn1 ha01
    linarith
  have hγ1_hi : A.det * γ₁ < (2 * A 0 0 + 2 * A 0 1 - 1) * A.det := by
    have ha := mul_le_mul_of_nonneg_left hn2 ha00.le
    have hb := mul_le_mul_of_nonneg_left hm1 ha01
    linarith
  have h0_ge : 0 ≤ γ₀ := by_contra fun hlt ↦ by
    have hle : A.det * γ₀ ≤ -A.det := by
      have : A.det * γ₀ ≤ A.det * (-1) := mul_le_mul_of_nonneg_left (by omega) hdet.le
      linarith
    linarith
  have h0_le : γ₀ ≤ 2 * A 1 0 + 2 * A 1 1 - 2 := by_contra fun hgt ↦ by
    have hge : 0 ≤ A.det * (γ₀ - (2 * A 1 0 + 2 * A 1 1 - 1)) :=
      mul_nonneg hdet.le (by omega)
    linarith
  have h1_ge' : 0 ≤ γ₁ := by_contra fun hlt ↦ by
    have hle : A.det * γ₁ ≤ -A.det := by
      have : A.det * γ₁ ≤ A.det * (-1) := mul_le_mul_of_nonneg_left (by omega) hdet.le
      linarith
    linarith
  have h1_le' : γ₁ ≤ 2 * A 0 0 + 2 * A 0 1 - 2 := by_contra fun hgt ↦ by
    have hge : 0 ≤ A.det * (γ₁ - (2 * A 0 0 + 2 * A 0 1 - 1)) :=
      mul_nonneg hdet.le (by omega)
    linarith
  exact ⟨⟨h0_ge, h0_le⟩, ⟨h1_ge', h1_le'⟩⟩

/-- Infinite-sum representation of `monomialPolyNumerator A` over `ℕ × ℕ`. -/
theorem hasSum_monomialPolyNumerator {R : Type*} [CommRing R] [TopologicalSpace R]
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det) (hnonneg : ∀ i j : Fin 2, 0 ≤ A i j)
    (t : Fin 2 → R) :
    HasSum
      (fun γ : ℕ × ℕ ↦
        ((polyDegCoeff A.det (exponentShift A ![(γ.1 : ℤ), (γ.2 : ℤ)]) *
          polyDegCoeff A.det (exponentShift (A * swapMatR) ![(γ.1 : ℤ), (γ.2 : ℤ)]) : ℤ) : R) *
          (t 0 ^ γ.1 * t 1 ^ γ.2))
      (MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom R) (monomialPolyNumerator A))) := by
  let s : Finset (ℕ × ℕ) :=
    Finset.range (2 * A 1 0 + 2 * A 1 1 - 1).toNat ×ˢ
      Finset.range (2 * A 0 0 + 2 * A 0 1 - 1).toNat
  let f : ℕ × ℕ → R := fun γ ↦
    ((polyDegCoeff A.det (exponentShift A ![(γ.1 : ℤ), (γ.2 : ℤ)]) *
      polyDegCoeff A.det (exponentShift (A * swapMatR) ![(γ.1 : ℤ), (γ.2 : ℤ)]) : ℤ) : R) *
      (t 0 ^ γ.1 * t 1 ^ γ.2)
  have hzero : ∀ γ ∉ s, f γ = 0 := fun γ hγ ↦ by
    dsimp only [f]
    by_cases hc :
        polyDegCoeff A.det (exponentShift A ![(γ.1 : ℤ), (γ.2 : ℤ)]) *
          polyDegCoeff A.det (exponentShift (A * swapMatR) ![(γ.1 : ℤ), (γ.2 : ℤ)]) = 0
    · rw [hc, Int.cast_zero, zero_mul]
    · exfalso
      obtain ⟨⟨_, h0⟩, ⟨_, h1⟩⟩ := monomialPolyNumerator_support_range1 hdet hnonneg hc
      obtain ⟨ha00, ha11⟩ := diag_pos_of_det_pos_of_nonneg hdet hnonneg
      have ha01 := hnonneg 0 1
      have ha10 := hnonneg 1 0
      refine hγ (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩) <;>
        omega
  have hsum : ∑ γ ∈ s, f γ =
      MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom R) (monomialPolyNumerator A)) := by
    rw [eval_monomialPolyNumerator, ← Finset.sum_product']
  simpa only [hsum] using hasSum_sum_of_ne_finset_zero hzero

/-! ### Explicit Bergman Kernel Formula -/

private lemma beta_gamma_left_inv {B : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < B.det)
    (β₀ β₁ : ℤ) :
    let A := reducedMatrix B
    let L := hermiteL A
    let k₂ := hermiteQuotH A
    let γ₀ := L 0 0 * β₀ - A 1 0 * β₁ + L 0 0 + 2 * k₂ * A 1 0 + A 1 0 - 1
    let γ₁ := L 0 1 * β₀ + A 0 0 * β₁ + L 0 1 - 2 * k₂ * A 0 0 + A 0 0 + 2 * A 0 1 - 1
    exponentShift A ![γ₀, γ₁] = β₀ ∧
      exponentShift (A * swapMatR) ![γ₀, γ₁] =
        A.det * β₁ + β₀ * k₂ + A.det + k₂ - 1 - 2 * A.det * k₂ := by
  intro A L k₂ γ₀ γ₁
  have hAdet : 0 < A.det := det_reducedMatrix_pos hdet
  have hcol := reducedMatrix_col_coprime hdet.ne'
  have hbez := hermiteL_00_mul_add_01_mul hAdet hcol.1 hcol.2
  have hk2_def : k₂ = L 0 0 * A 0 1 + L 0 1 * A 1 1 := hermiteQuotH_def A
  have hAdet_eq : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  rw [exponentShift_of_det_pos hAdet, exponentShift_mul_swapMatR_of_det_pos hAdet]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_⟩
  · dsimp only [γ₀, γ₁]
    linear_combination (β₀ + 1) * hbez
  · dsimp only [γ₀, γ₁]
    rw [hk2_def, hAdet_eq]
    ring

private lemma gamma_beta_right_inv {B : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < B.det)
    (γ₀ γ₁ : ℤ) :
    let A := reducedMatrix B
    let L := hermiteL A
    let k₂ := hermiteQuotH A
    let β₀ := exponentShift A ![γ₀, γ₁]
    let β₁ := -L 0 1 * γ₀ + L 0 0 * γ₁ + L 0 1 * A 1 0 - L 0 0 * A 0 0 +
      2 * k₂ - L 0 1 + L 0 0 - 2 * A 0 1 * L 0 0
    L 0 0 * β₀ - A 1 0 * β₁ + L 0 0 + 2 * k₂ * A 1 0 + A 1 0 - 1 = γ₀ ∧
      L 0 1 * β₀ + A 0 0 * β₁ + L 0 1 - 2 * k₂ * A 0 0 + A 0 0 + 2 * A 0 1 - 1 = γ₁ := by
  intro A L k₂ β₀ β₁
  have hAdet : 0 < A.det := det_reducedMatrix_pos hdet
  have hcol := reducedMatrix_col_coprime hdet.ne'
  have hbez := hermiteL_00_mul_add_01_mul hAdet hcol.1 hcol.2
  have hβ0_eq : β₀ = A 0 0 * γ₀ + A 1 0 * γ₁ - 2 * A 0 0 * A 1 0 + A 0 0 + A 1 0 -
      2 * A 1 0 * A 0 1 - 1 := by
    simp only [β₀, exponentShift_of_det_pos hAdet, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hβ0_eq]
  dsimp only [β₁]
  refine ⟨?_, ?_⟩
  · linear_combination (γ₀ - A 1 0 + 1) * hbez
  · linear_combination (γ₁ - A 0 0 + 1 - 2 * A 0 1) * hbez

private noncomputable def monomialPolyKernel (A : Matrix (Fin 2) (Fin 2) ℤ)
    (z w : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  let t : Fin 2 → ℂ := fun j ↦ z j * starRingEnd ℂ (w j)
  MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom ℂ) (monomialPolyNumerator A)) /
    ((Real.pi : ℂ) ^ 2 * (A.det : ℂ) *
      (t 1 ^ (A 0 1).natAbs - t 0 ^ (A 1 1).natAbs) ^ 2 *
      (t 0 ^ (A 1 0).natAbs - t 1 ^ (A 0 0).natAbs) ^ 2)

private lemma bergmanKernel_monomialPolyhedron_punctured {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det)
    {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ monomialPolyhedron B \ ⋃ i : Fin 2, {x : EuclideanSpace ℂ (Fin 2) | x i = 0})
    (hw : w ∈ monomialPolyhedron B \ ⋃ i : Fin 2, {x : EuclideanSpace ℂ (Fin 2) | x i = 0}) :
    Complex.bergmanKernel piLpMeasure2 (monomialPolyhedron B) z w =
      monomialPolyKernel (reducedMatrix B) z w := by
  dsimp only [monomialPolyKernel]
  let A := reducedMatrix B
  let t : Fin 2 → ℂ := fun j ↦ z j * starRingEnd ℂ (w j)
  let L := hermiteL A
  let k₁ : ℕ := A.det.natAbs
  let k₂ : ℕ := (hermiteQuotH A).natAbs
  let U := monomialPolyhedron B
  let U_star := U \ ⋃ i : Fin 2, {x : EuclideanSpace ℂ (Fin 2) | x i = 0}
  let V := quotientModelDomain k₁ k₂
  let V_star := V \ {x : EuclideanSpace ℂ (Fin 2) | x 0 = 0}
  have hAdet : 0 < A.det := det_reducedMatrix_pos hdet
  have hk₁_pos : 0 < k₁ := Int.natAbs_pos.mpr hAdet.ne'
  have hcol := reducedMatrix_col_coprime hdet.ne'
  have hAnonneg := reducedMatrix_nonneg hbdd hdet
  have hLdet : L.det = 1 := det_hermiteL hAdet hcol.1 hcol.2
  have hL10 : L 1 0 = -A 1 0 := hermiteL_10 A
  have hL11 : L 1 1 = A 0 0 := hermiteL_11 A
  have hk₁_cast : (k₁ : ℤ) = A.det := Int.natAbs_of_nonneg hAdet.le
  have hk₂_cast : (k₂ : ℤ) = hermiteQuotH A :=
    Int.natAbs_of_nonneg (hermiteQuotH_nonneg hAdet hcol.1 hcol.2)
  have hgcd : Nat.gcd k₁ k₂ = 1 :=
    Nat.gcd_comm k₂ k₁ ▸ gcd_hermiteQuotH_det hAdet hcol.1 hcol.2
  have hU_open : IsOpen U := isOpen_monomialPolyhedron B
  have hV_open : IsOpen V := isOpen_quotientModelDomain k₁ k₂
  have hUstar_open : IsOpen U_star :=
    hU_open.sdiff (isClosed_iUnion_of_finite fun i ↦
      isClosed_singleton.preimage (PiLp.continuous_apply 2 _ i))
  have hVstar_open : IsOpen V_star :=
    hV_open.sdiff (isClosed_singleton.preimage (PiLp.continuous_apply 2 _ 0))
  have hbihol := isBiholomorphicOn_monomialMap_hermiteL hdet
  have hz_Vstar : monomialMap L z ∈ V_star :=
    (Complex.isBiholomorphicOn_iff.mp hbihol).2.1.mapsTo hz
  have hw_Vstar : monomialMap L w ∈ V_star :=
    (Complex.isBiholomorphicOn_iff.mp hbihol).2.1.mapsTo hw
  have hhaar : piLpMeasure2.IsAddHaarMeasure := by rw [piLpMeasure2_def]; infer_instance
  have hstep1 : Complex.bergmanKernel piLpMeasure2 U z w =
      Complex.bergmanKernel piLpMeasure2 U_star z w := by
    rw [piLpMeasure2_def]
    exact (Complex.bergmanKernel_sdiff_iUnion_hyperplanes hU_open id (fun _ ↦ 0) hz hw).symm
  have hstep2 : Complex.bergmanKernel piLpMeasure2 U_star z w =
      Complex.bergmanKernel piLpMeasure2 V_star (monomialMap L z) (monomialMap L w) *
        (LinearMap.det (fderiv ℂ (monomialMap L) z).toLinearMap *
          conj (LinearMap.det (fderiv ℂ (monomialMap L) w).toLinearMap)) :=
    Complex.bergmanKernel_of_isBiholomorphicOn hUstar_open hVstar_open hbihol hz hw
  have hstep3 : Complex.bergmanKernel piLpMeasure2 V_star (monomialMap L z) (monomialMap L w) =
      Complex.bergmanKernel piLpMeasure2 V (monomialMap L z) (monomialMap L w) := by
    rw [piLpMeasure2_def]
    exact Complex.bergmanKernel_sdiff_hyperplane hV_open 0 0 hz_Vstar hw_Vstar
  rw [hstep1, hstep2, hstep3,
    bergmanKernel_quotientModelDomain hk₁_pos hgcd hz_Vstar.1 hw_Vstar.1]
  have hz0 : z 0 ≠ 0 := fun h ↦ hz.2 (Set.mem_iUnion.mpr ⟨0, h⟩)
  have hz1 : z 1 ≠ 0 := fun h ↦ hz.2 (Set.mem_iUnion.mpr ⟨1, h⟩)
  have hw0 : w 0 ≠ 0 := fun h ↦ hw.2 (Set.mem_iUnion.mpr ⟨0, h⟩)
  have hw1 : w 1 ≠ 0 := fun h ↦ hw.2 (Set.mem_iUnion.mpr ⟨1, h⟩)
  have ht0 : t 0 ≠ 0 := mul_ne_zero hz0 (star_ne_zero.mpr hw0)
  have ht1 : t 1 ≠ 0 := mul_ne_zero hz1 (star_ne_zero.mpr hw1)
  let u : Fin 2 → ℂ := fun j ↦ monomialMap L z j * starRingEnd ℂ (monomialMap L w j)
  have hu0 : u 0 = t 0 ^ L 0 0 * t 1 ^ L 0 1 := by
    simp only [u, monomialMap_apply, Matrix.cons_val_zero, map_mul, map_zpow₀, t]
    rw [mul_zpow, mul_zpow]; ring
  have hu1 : u 1 = t 0 ^ (-A 1 0) * t 1 ^ A 0 0 := by
    simp only [u, monomialMap_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_mul, map_zpow₀, t]
    rw [hL10, hL11, mul_zpow, mul_zpow]; ring
  have hjac : LinearMap.det (fderiv ℂ (monomialMap L) z).toLinearMap *
        conj (LinearMap.det (fderiv ℂ (monomialMap L) w).toLinearMap) =
      t 0 ^ (L 0 0 - A 1 0 - 1) * t 1 ^ (L 0 1 + A 0 0 - 1) := by
    rw [det_fderiv_monomialMap L hz0 hz1, det_fderiv_monomialMap L hw0 hw1, hLdet, hL10, hL11]
    simp only [Int.cast_one, one_mul, map_mul, map_zpow₀]
    rw [show L 0 0 + -A 1 0 - 1 = L 0 0 - A 1 0 - 1 by ring,
      mul_zpow, mul_zpow]
    dsimp only [t]; ring
  have hpow_nat (i j : Fin 2) (m : Fin 2) : t m ^ (A i j).natAbs = t m ^ A i j := by
    rw [← zpow_natCast, Int.natAbs_of_nonneg (hAnonneg i j)]
  let P : ℂ :=
    t 0 ^ (-2 * (k₂ : ℤ) * A 1 0 - 2 * A 1 0) * t 1 ^ (2 * (k₂ : ℤ) * A 0 0 - 2 * A 0 1)
  have hP_ne : P ≠ 0 := mul_ne_zero (zpow_ne_zero _ ht0) (zpow_ne_zero _ ht1)
  have hc1 : L 0 0 * (k₁ : ℤ) + (k₂ : ℤ) * A 1 0 = A 1 1 := by
    rw [hk₁_cast, hk₂_cast]; exact hermiteL_cond1 hdet
  have hc2 : L 0 1 * (k₁ : ℤ) - (k₂ : ℤ) * A 0 0 = -A 0 1 := by
    rw [hk₁_cast, hk₂_cast]; exact hermiteL_cond2 hdet
  have hden_fac1 : (u 1 ^ k₂ - u 0 ^ k₁) ^ 2 =
      (t 0 ^ (-2 * (k₂ : ℤ) * A 1 0) * t 1 ^ (2 * (k₂ : ℤ) * A 0 0 - 2 * A 0 1)) *
        (t 1 ^ (A 0 1).natAbs - t 0 ^ (A 1 1).natAbs) ^ 2 := by
    rw [hpow_nat 0 1 1, hpow_nat 1 1 0]
    have hexp0a : -(k₂ : ℤ) * A 1 0 + A 1 1 = L 0 0 * (k₁ : ℤ) := by linarith
    have hexp1b : (k₂ : ℤ) * A 0 0 - A 0 1 = L 0 1 * (k₁ : ℤ) := by linarith
    have hu1k : u 1 ^ k₂ = t 0 ^ (-(k₂ : ℤ) * A 1 0) * t 1 ^ ((k₂ : ℤ) * A 0 0) := by
      rw [hu1, ← zpow_natCast _ k₂, mul_zpow (t 0 ^ _), ← _root_.zpow_mul, ← _root_.zpow_mul,
        show (-A 1 0) * (k₂ : ℤ) = -(k₂ : ℤ) * A 1 0 by ring, mul_comm (A 0 0) (k₂ : ℤ)]
    have hu0k : u 0 ^ k₁ = t 0 ^ (L 0 0 * (k₁ : ℤ)) * t 1 ^ (L 0 1 * (k₁ : ℤ)) := by
      rw [hu0, ← zpow_natCast _ k₁, mul_zpow (t 0 ^ _), ← _root_.zpow_mul, ← _root_.zpow_mul]
    have hbase : u 1 ^ k₂ - u 0 ^ k₁ =
        (t 0 ^ (-(k₂ : ℤ) * A 1 0) * t 1 ^ ((k₂ : ℤ) * A 0 0 - A 0 1)) *
          (t 1 ^ A 0 1 - t 0 ^ A 1 1) := by
      rw [hu1k, hu0k, mul_sub]
      congr 1
      · rw [mul_assoc, ← zpow_add₀ ht1]
        congr 1; congr 1; ring
      · rw [mul_right_comm _ (t 1 ^ _) (t 0 ^ _), ← zpow_add₀ ht0, hexp0a, hexp1b]
    rw [hbase, mul_pow, mul_pow, ← zpow_natCast (t 0 ^ _), ← zpow_natCast (t 1 ^ _),
      ← _root_.zpow_mul, ← _root_.zpow_mul]
    congr 1; congr 1
    · congr 1; ring
    · congr 1; ring
  have hden_fac2 : (1 - u 1) ^ 2 =
      t 0 ^ (-2 * A 1 0) * (t 0 ^ (A 1 0).natAbs - t 1 ^ (A 0 0).natAbs) ^ 2 := by
    rw [hpow_nat 1 0 0, hpow_nat 0 0 1]
    have hbase : 1 - u 1 = t 0 ^ (-A 1 0) * (t 0 ^ A 1 0 - t 1 ^ A 0 0) := by
      rw [hu1, mul_sub, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero]
    rw [hbase, mul_pow, ← zpow_natCast (t 0 ^ _), ← _root_.zpow_mul]
    congr 1; congr 1; ring
  have hk₁C : (k₁ : ℂ) = (A.det : ℂ) := by exact_mod_cast hk₁_cast
  have hden_eq : (Real.pi : ℂ) ^ 2 * (k₁ : ℂ) * (u 1 ^ k₂ - u 0 ^ k₁) ^ 2 * (1 - u 1) ^ 2 =
      P * ((Real.pi : ℂ) ^ 2 * (A.det : ℂ) *
        (t 1 ^ (A 0 1).natAbs - t 0 ^ (A 1 1).natAbs) ^ 2 *
        (t 0 ^ (A 1 0).natAbs - t 1 ^ (A 0 0).natAbs) ^ 2) := by
    rw [hden_fac1, hden_fac2, hk₁C]
    have hP_split : P =
        (t 0 ^ (-2 * (k₂ : ℤ) * A 1 0) * t 1 ^ (2 * (k₂ : ℤ) * A 0 0 - 2 * A 0 1)) *
          t 0 ^ (-2 * A 1 0) := by
      dsimp only [P]
      rw [mul_right_comm _ (t 1 ^ _) (t 0 ^ _), ← zpow_add₀ ht0]
      congr 1; congr 1; ring
    rw [hP_split]; ring
  rw [hjac, hden_eq]
  set DenU := (Real.pi : ℂ) ^ 2 * (A.det : ℂ) *
    (t 1 ^ (A 0 1).natAbs - t 0 ^ (A 1 1).natAbs) ^ 2 *
    (t 0 ^ (A 1 0).natAbs - t 1 ^ (A 0 0).natAbs) ^ 2
  have hDenU_ne : DenU ≠ 0 := by
    have hdnz := denom_ne_zero_of_mem_monomialPolyhedron hbdd hdet hz.1 hw.1
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Int.cast_ne_zero.mpr hAdet.ne'))
      (pow_ne_zero 2 hdnz.1)) (pow_ne_zero 2 hdnz.2)
  have hdiv_rearr : ∀ NumV : ℂ,
      NumV / (P * DenU) * (t 0 ^ (L 0 0 - A 1 0 - 1) * t 1 ^ (L 0 1 + A 0 0 - 1)) =
        (NumV * ((t 0 ^ (L 0 0 - A 1 0 - 1) * t 1 ^ (L 0 1 + A 0 0 - 1)) * P⁻¹)) / DenU :=
    fun NumV ↦ by field_simp [hP_ne, hDenU_ne]
  rw [hdiv_rearr]
  congr 1
  let cβ (β₀ β₁ : ℕ) : ℤ := polyDegCoeff (k₁ : ℤ) (β₀ : ℤ) *
    polyDegCoeff (k₁ : ℤ) ((k₁ : ℤ) * (β₁ : ℤ) + (β₀ : ℤ) * (k₂ : ℤ) + (k₁ : ℤ) +
      (k₂ : ℤ) - 1 - 2 * (k₁ : ℤ) * (k₂ : ℤ))
  let cγ (γ₀ γ₁ : ℕ) : ℤ := polyDegCoeff A.det (exponentShift A ![(γ₀ : ℤ), (γ₁ : ℤ)]) *
    polyDegCoeff A.det (exponentShift (A * swapMatR) ![(γ₀ : ℤ), (γ₁ : ℤ)])
  let sB : Finset (ℕ × ℕ) :=
    ((Finset.range (2 * k₁ - 1)) ×ˢ (Finset.range (2 * k₂ + 1))).filter
      (fun β ↦ cβ β.1 β.2 ≠ 0)
  let sG : Finset (ℕ × ℕ) :=
    ((Finset.range (2 * A 1 0 + 2 * A 1 1 - 1).toNat) ×ˢ
      (Finset.range (2 * A 0 0 + 2 * A 0 1 - 1).toNat)).filter
      (fun γ ↦ cγ γ.1 γ.2 ≠ 0)
  have hsB : ∑ β₀ ∈ Finset.range (2 * k₁ - 1), ∑ β₁ ∈ Finset.range (2 * k₂ + 1),
        (cβ β₀ β₁ : ℂ) * (u 0 ^ β₀ * u 1 ^ β₁) =
      ∑ β ∈ sB, (cβ β.1 β.2 : ℂ) * (u 0 ^ β.1 * u 1 ^ β.2) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_filter_of_ne fun β _ hne ↦ by_contra fun hbad ↦ hne ?_
    rw [not_not.mp hbad, Int.cast_zero, zero_mul]
  have hsG :
      MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom ℂ) (monomialPolyNumerator A)) =
      ∑ γ ∈ sG, (cγ γ.1 γ.2 : ℂ) * (t 0 ^ γ.1 * t 1 ^ γ.2) := by
    rw [eval_monomialPolyNumerator, ← Finset.sum_product']
    symm
    refine Finset.sum_filter_of_ne fun γ _ hne ↦ by_contra fun hbad ↦ hne ?_
    rw [not_not.mp hbad, Int.cast_zero, zero_mul]
  rw [hsB, hsG, Finset.sum_mul]
  let iMap (β : ℕ × ℕ) : ℕ × ℕ :=
    ((L 0 0 * β.1 - A 1 0 * β.2 + L 0 0 + 2 * (k₂ : ℤ) * A 1 0 + A 1 0 - 1).toNat,
     (L 0 1 * β.1 + A 0 0 * β.2 + L 0 1 - 2 * (k₂ : ℤ) * A 0 0 + A 0 0 + 2 * A 0 1 - 1).toNat)
  let jMap (γ : ℕ × ℕ) : ℕ × ℕ :=
    ((exponentShift A ![(γ.1 : ℤ), (γ.2 : ℤ)]).toNat,
     (-L 0 1 * γ.1 + L 0 0 * γ.2 + L 0 1 * A 1 0 - L 0 0 * A 0 0 + 2 * (k₂ : ℤ) -
       L 0 1 + L 0 0 - 2 * A 0 1 * L 0 0).toNat)
  refine Finset.sum_nbij' iMap jMap ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    have hcβ : cβ β.1 β.2 ≠ 0 := (Finset.mem_filter.mp hβ).2
    have hleft := beta_gamma_left_inv hdet β.1 β.2
    dsimp only at hleft
    change exponentShift A _ = (β.1 : ℤ) ∧ exponentShift (A * swapMatR) _ = _ at hleft
    have hc0 :
        polyDegCoeff A.det (exponentShift A
          ![L 0 0 * β.1 - A 1 0 * β.2 + L 0 0 + 2 * (k₂ : ℤ) * A 1 0 + A 1 0 - 1,
            L 0 1 * β.1 + A 0 0 * β.2 + L 0 1 - 2 * (k₂ : ℤ) * A 0 0 + A 0 0 +
              2 * A 0 1 - 1]) *
        polyDegCoeff A.det (exponentShift (A * swapMatR)
          ![L 0 0 * β.1 - A 1 0 * β.2 + L 0 0 + 2 * (k₂ : ℤ) * A 1 0 + A 1 0 - 1,
            L 0 1 * β.1 + A 0 0 * β.2 + L 0 1 - 2 * (k₂ : ℤ) * A 0 0 + A 0 0 +
              2 * A 0 1 - 1]) ≠ 0 := by
      rw [hk₂_cast, hleft.1, hleft.2, ← hk₁_cast, ← hk₂_cast]; exact hcβ
    obtain ⟨⟨h0ge, h0le⟩, ⟨h1ge, h1le⟩⟩ :=
      monomialPolyNumerator_support_range1 hAdet hAnonneg hc0
    have hcnz : cγ (iMap β).1 (iMap β).2 ≠ 0 := by
      dsimp only [cγ, iMap]
      rw [Int.toNat_of_nonneg h0ge, Int.toNat_of_nonneg h1ge]; exact hc0
    obtain ⟨ha00, ha11⟩ := diag_pos_of_det_pos_of_nonneg hAdet hAnonneg
    have ha01 := hAnonneg 0 1; have ha10 := hAnonneg 1 0
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr ?_⟩, hcnz⟩
    · dsimp only [iMap]; omega
    · dsimp only [iMap]; omega
  · intro γ hγ
    have hcγ : cγ γ.1 γ.2 ≠ 0 := (Finset.mem_filter.mp hγ).2
    have hright := gamma_beta_right_inv hdet γ.1 γ.2
    dsimp only at hright
    let β₀Z := exponentShift A ![(γ.1 : ℤ), (γ.2 : ℤ)]
    let β₁Z := -L 0 1 * γ.1 + L 0 0 * γ.2 + L 0 1 * A 1 0 - L 0 0 * A 0 0 +
      2 * (k₂ : ℤ) - L 0 1 + L 0 0 - 2 * A 0 1 * L 0 0
    have hη_eq : (k₁ : ℤ) * β₁Z + β₀Z * (k₂ : ℤ) + (k₁ : ℤ) + (k₂ : ℤ) - 1 -
        2 * (k₁ : ℤ) * (k₂ : ℤ) = exponentShift (A * swapMatR) ![(γ.1 : ℤ), (γ.2 : ℤ)] := by
      have hleft := (beta_gamma_left_inv hdet β₀Z β₁Z).2
      rw [hk₁_cast, hk₂_cast]
      change A.det * β₁Z + β₀Z * hermiteQuotH A + A.det + hermiteQuotH A - 1 -
          2 * A.det * hermiteQuotH A = exponentShift (A * swapMatR) ![(γ.1 : ℤ), (γ.2 : ℤ)]
      rw [← hleft]
      have hright' :
          hermiteL A 0 0 * β₀Z - A 1 0 * β₁Z + hermiteL A 0 0 +
              2 * hermiteQuotH A * A 1 0 + A 1 0 - 1 = (γ.1 : ℤ) ∧
            hermiteL A 0 1 * β₀Z + A 0 0 * β₁Z + hermiteL A 0 1 -
              2 * hermiteQuotH A * A 0 0 + A 0 0 + 2 * A 0 1 - 1 = (γ.2 : ℤ) := by
        simpa only [β₀Z, β₁Z, hk₂_cast, L, A] using hright
      rw [hright'.1, hright'.2]
    have hbnz : polyDegCoeff k₁ β₀Z * polyDegCoeff k₁ ((k₁ : ℤ) * β₁Z + β₀Z * k₂ + k₁ + k₂ -
        1 - 2 * k₁ * k₂) ≠ 0 := by
      rw [hη_eq, hk₁_cast]; exact hcγ
    obtain ⟨⟨h0ge, h0le⟩, ⟨h1ge, h1le⟩⟩ := support_bounds_quotientModelDomain hk₁_pos k₂ hbnz
    have hj0 : ((jMap γ).1 : ℤ) = β₀Z := Int.toNat_of_nonneg h0ge
    have hj1 : ((jMap γ).2 : ℤ) = β₁Z := Int.toNat_of_nonneg h1ge
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr ?_⟩, ?_⟩
    · omega
    · omega
    · dsimp only [cβ]; rw [hj0, hj1]; exact hbnz
  · intro β hβ
    have hcβ : cβ β.1 β.2 ≠ 0 := (Finset.mem_filter.mp hβ).2
    have hleft := beta_gamma_left_inv hdet β.1 β.2
    dsimp only at hleft
    change exponentShift A _ = (β.1 : ℤ) ∧ exponentShift (A * swapMatR) _ = _ at hleft
    have hc0 :
        polyDegCoeff A.det (exponentShift A
          ![L 0 0 * β.1 - A 1 0 * β.2 + L 0 0 + 2 * (k₂ : ℤ) * A 1 0 + A 1 0 - 1,
            L 0 1 * β.1 + A 0 0 * β.2 + L 0 1 - 2 * (k₂ : ℤ) * A 0 0 + A 0 0 +
              2 * A 0 1 - 1]) *
        polyDegCoeff A.det (exponentShift (A * swapMatR)
          ![L 0 0 * β.1 - A 1 0 * β.2 + L 0 0 + 2 * (k₂ : ℤ) * A 1 0 + A 1 0 - 1,
            L 0 1 * β.1 + A 0 0 * β.2 + L 0 1 - 2 * (k₂ : ℤ) * A 0 0 + A 0 0 +
              2 * A 0 1 - 1]) ≠ 0 := by
      rw [hk₂_cast, hleft.1, hleft.2, ← hk₁_cast, ← hk₂_cast]; exact hcβ
    obtain ⟨⟨h0ge, _⟩, ⟨h1ge, _⟩⟩ := monomialPolyNumerator_support_range1 hAdet hAnonneg hc0
    have hrb := gamma_beta_right_inv hdet
      (L 0 0 * β.1 - A 1 0 * β.2 + L 0 0 + 2 * (k₂ : ℤ) * A 1 0 + A 1 0 - 1)
      (L 0 1 * β.1 + A 0 0 * β.2 + L 0 1 - 2 * (k₂ : ℤ) * A 0 0 + A 0 0 + 2 * A 0 1 - 1)
    dsimp only at hrb
    have hleft1' : exponentShift A
        ![L 0 0 * β.1 - A 1 0 * β.2 + L 0 0 + 2 * (k₂ : ℤ) * A 1 0 + A 1 0 - 1,
          L 0 1 * β.1 + A 0 0 * β.2 + L 0 1 - 2 * (k₂ : ℤ) * A 0 0 + A 0 0 +
            2 * A 0 1 - 1] = (β.1 : ℤ) := by
      rw [hk₂_cast]; exact hleft.1
    have hβ2_eq :
        -L 0 1 * (L 0 0 * β.1 - A 1 0 * β.2 + L 0 0 + 2 * (k₂ : ℤ) * A 1 0 + A 1 0 - 1) +
          L 0 0 * (L 0 1 * β.1 + A 0 0 * β.2 + L 0 1 - 2 * (k₂ : ℤ) * A 0 0 + A 0 0 +
            2 * A 0 1 - 1) +
          L 0 1 * A 1 0 - L 0 0 * A 0 0 + 2 * (k₂ : ℤ) - L 0 1 + L 0 0 -
          2 * A 0 1 * L 0 0 = (β.2 : ℤ) := by
      have hbez := hermiteL_00_mul_add_01_mul hAdet hcol.1 hcol.2
      dsimp only [L] at *
      linear_combination ((β.2 : ℤ) - 2 * (k₂ : ℤ)) * hbez
    ext <;> dsimp only [iMap, jMap]
    · rw [Int.toNat_of_nonneg h0ge, Int.toNat_of_nonneg h1ge, hleft1']; simp
    · rw [Int.toNat_of_nonneg h0ge, Int.toNat_of_nonneg h1ge, hβ2_eq]; simp
  · intro γ hγ
    have hcγ : cγ γ.1 γ.2 ≠ 0 := (Finset.mem_filter.mp hγ).2
    have hright := gamma_beta_right_inv hdet γ.1 γ.2
    dsimp only at hright
    let β₀Z := exponentShift A ![(γ.1 : ℤ), (γ.2 : ℤ)]
    let β₁Z := -L 0 1 * γ.1 + L 0 0 * γ.2 + L 0 1 * A 1 0 - L 0 0 * A 0 0 +
      2 * (k₂ : ℤ) - L 0 1 + L 0 0 - 2 * A 0 1 * L 0 0
    have hη_eq : (k₁ : ℤ) * β₁Z + β₀Z * (k₂ : ℤ) + (k₁ : ℤ) + (k₂ : ℤ) - 1 -
        2 * (k₁ : ℤ) * (k₂ : ℤ) = exponentShift (A * swapMatR) ![(γ.1 : ℤ), (γ.2 : ℤ)] := by
      have hleft := (beta_gamma_left_inv hdet β₀Z β₁Z).2
      rw [hk₁_cast, hk₂_cast]
      change A.det * β₁Z + β₀Z * hermiteQuotH A + A.det + hermiteQuotH A - 1 -
          2 * A.det * hermiteQuotH A = exponentShift (A * swapMatR) ![(γ.1 : ℤ), (γ.2 : ℤ)]
      rw [← hleft]
      have hright' :
          hermiteL A 0 0 * β₀Z - A 1 0 * β₁Z + hermiteL A 0 0 +
              2 * hermiteQuotH A * A 1 0 + A 1 0 - 1 = (γ.1 : ℤ) ∧
            hermiteL A 0 1 * β₀Z + A 0 0 * β₁Z + hermiteL A 0 1 -
              2 * hermiteQuotH A * A 0 0 + A 0 0 + 2 * A 0 1 - 1 = (γ.2 : ℤ) := by
        simpa only [β₀Z, β₁Z, hk₂_cast, L, A] using hright
      rw [hright'.1, hright'.2]
    have hbnz : polyDegCoeff k₁ β₀Z * polyDegCoeff k₁ ((k₁ : ℤ) * β₁Z + β₀Z * k₂ + k₁ + k₂ -
        1 - 2 * k₁ * k₂) ≠ 0 := by
      rw [hη_eq, hk₁_cast]; exact hcγ
    obtain ⟨⟨h0ge, _⟩, ⟨h1ge, _⟩⟩ := support_bounds_quotientModelDomain hk₁_pos k₂ hbnz
    have hright' :
        L 0 0 * β₀Z - A 1 0 * β₁Z + L 0 0 + 2 * (k₂ : ℤ) * A 1 0 + A 1 0 - 1 = (γ.1 : ℤ) ∧
          L 0 1 * β₀Z + A 0 0 * β₁Z + L 0 1 - 2 * (k₂ : ℤ) * A 0 0 + A 0 0 +
            2 * A 0 1 - 1 = (γ.2 : ℤ) := by
      simpa only [β₀Z, β₁Z, hk₂_cast, L, A] using hright
    ext <;> dsimp only [iMap, jMap]
    · rw [Int.toNat_of_nonneg h0ge, Int.toNat_of_nonneg h1ge, hright'.1]; simp
    · rw [Int.toNat_of_nonneg h0ge, Int.toNat_of_nonneg h1ge, hright'.2]; simp
  · intro β hβ
    have hcβ : cβ β.1 β.2 ≠ 0 := (Finset.mem_filter.mp hβ).2
    have hleft := beta_gamma_left_inv hdet β.1 β.2
    dsimp only at hleft
    change exponentShift A _ = (β.1 : ℤ) ∧ exponentShift (A * swapMatR) _ = _ at hleft
    have hc0 :
        polyDegCoeff A.det (exponentShift A
          ![L 0 0 * β.1 - A 1 0 * β.2 + L 0 0 + 2 * (k₂ : ℤ) * A 1 0 + A 1 0 - 1,
            L 0 1 * β.1 + A 0 0 * β.2 + L 0 1 - 2 * (k₂ : ℤ) * A 0 0 + A 0 0 +
              2 * A 0 1 - 1]) *
        polyDegCoeff A.det (exponentShift (A * swapMatR)
          ![L 0 0 * β.1 - A 1 0 * β.2 + L 0 0 + 2 * (k₂ : ℤ) * A 1 0 + A 1 0 - 1,
            L 0 1 * β.1 + A 0 0 * β.2 + L 0 1 - 2 * (k₂ : ℤ) * A 0 0 + A 0 0 +
              2 * A 0 1 - 1]) ≠ 0 := by
      rw [hk₂_cast, hleft.1, hleft.2, ← hk₁_cast, ← hk₂_cast]; exact hcβ
    obtain ⟨⟨h0ge, _⟩, ⟨h1ge, _⟩⟩ := monomialPolyNumerator_support_range1 hAdet hAnonneg hc0
    have hc_eq : cβ β.1 β.2 = cγ (iMap β).1 (iMap β).2 := by
      dsimp only [cγ, iMap]
      rw [Int.toNat_of_nonneg h0ge, Int.toNat_of_nonneg h1ge, hk₂_cast, hleft.1, hleft.2,
        ← hk₁_cast, ← hk₂_cast]
    have hPinv : P⁻¹ =
        t 0 ^ (2 * (k₂ : ℤ) * A 1 0 + 2 * A 1 0) *
          t 1 ^ (-2 * (k₂ : ℤ) * A 0 0 + 2 * A 0 1) := by
      dsimp only [P]
      rw [mul_inv, ← _root_.zpow_neg, ← _root_.zpow_neg]
      congr 1 <;> congr 1 <;> ring
    have hpow_eq : u 0 ^ β.1 * u 1 ^ β.2 *
          ((t 0 ^ (L 0 0 - A 1 0 - 1) * t 1 ^ (L 0 1 + A 0 0 - 1)) * P⁻¹) =
        t 0 ^ (iMap β).1 * t 1 ^ (iMap β).2 := by
      have hu0b : u 0 ^ β.1 = t 0 ^ (L 0 0 * β.1) * t 1 ^ (L 0 1 * β.1) := by
        rw [hu0, ← zpow_natCast _ β.1, mul_zpow (t 0 ^ _), ← _root_.zpow_mul, ← _root_.zpow_mul]
      have hu1b : u 1 ^ β.2 = t 0 ^ (-A 1 0 * β.2) * t 1 ^ (A 0 0 * β.2) := by
        rw [hu1, ← zpow_natCast _ β.2, mul_zpow (t 0 ^ _), ← _root_.zpow_mul, ← _root_.zpow_mul]
      rw [hu0b, hu1b, hPinv]
      have hrearr :
          (t 0 ^ (L 0 0 * β.1) * t 1 ^ (L 0 1 * β.1)) *
              (t 0 ^ (-A 1 0 * β.2) * t 1 ^ (A 0 0 * β.2)) *
              ((t 0 ^ (L 0 0 - A 1 0 - 1) * t 1 ^ (L 0 1 + A 0 0 - 1)) *
                (t 0 ^ (2 * (k₂ : ℤ) * A 1 0 + 2 * A 1 0) *
                  t 1 ^ (-2 * (k₂ : ℤ) * A 0 0 + 2 * A 0 1))) =
            (t 0 ^ (L 0 0 * β.1) * t 0 ^ (-A 1 0 * β.2) *
              t 0 ^ (L 0 0 - A 1 0 - 1) * t 0 ^ (2 * (k₂ : ℤ) * A 1 0 + 2 * A 1 0)) *
            (t 1 ^ (L 0 1 * β.1) * t 1 ^ (A 0 0 * β.2) *
              t 1 ^ (L 0 1 + A 0 0 - 1) * t 1 ^ (-2 * (k₂ : ℤ) * A 0 0 + 2 * A 0 1)) := by ring
      rw [hrearr, ← zpow_add₀ ht0, ← zpow_add₀ ht0, ← zpow_add₀ ht0,
        ← zpow_add₀ ht1, ← zpow_add₀ ht1, ← zpow_add₀ ht1]
      dsimp only [iMap]
      rw [← zpow_natCast (t 0), ← zpow_natCast (t 1), Int.toNat_of_nonneg h0ge,
        Int.toNat_of_nonneg h1ge]
      congr 1 <;> congr 1 <;> ring
    rw [hc_eq, mul_assoc, hpow_eq]

private lemma continuous_finset_sum_complex {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_monomialPolyKernel_parts {A : Matrix (Fin 2) (Fin 2) ℤ}
    {X : Type*} [TopologicalSpace X] {s : Fin 2 → X → ℂ} (hs : ∀ j, Continuous (s j)) :
    Continuous (fun x ↦
        MvPolynomial.eval (fun j ↦ s j x)
          (MvPolynomial.map (Int.castRingHom ℂ) (monomialPolyNumerator A))) ∧
      Continuous (fun x ↦
        (Real.pi : ℂ) ^ 2 * (A.det : ℂ) *
          (s 1 x ^ (A 0 1).natAbs - s 0 x ^ (A 1 1).natAbs) ^ 2 *
          (s 0 x ^ (A 1 0).natAbs - s 1 x ^ (A 0 0).natAbs) ^ 2) := by
  refine ⟨?_, ?_⟩
  · simp_rw [eval_monomialPolyNumerator]
    refine continuous_finset_sum_complex _ _ fun γ₀ _ ↦
      continuous_finset_sum_complex _ _ fun γ₁ _ ↦
        continuous_const.mul (((hs 0).pow γ₀).mul ((hs 1).pow γ₁))
  · exact (continuous_const.mul (((hs 1).pow _).sub ((hs 0).pow _) |>.pow 2)).mul
      (((hs 0).pow _).sub ((hs 1).pow _) |>.pow 2)

private lemma continuousOn_monomialPolyKernel_right {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det)
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ monomialPolyhedron B) :
    ContinuousOn
      (fun w : EuclideanSpace ℂ (Fin 2) ↦ monomialPolyKernel (reducedMatrix B) z w)
      (monomialPolyhedron B) := by
  dsimp only [monomialPolyKernel]
  have hs : ∀ j : Fin 2, Continuous (fun w : EuclideanSpace ℂ (Fin 2) ↦
      z j * starRingEnd ℂ (w j)) := fun j ↦
    continuous_const.mul (Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ j))
  obtain ⟨hnum, hden⟩ := continuous_monomialPolyKernel_parts (A := reducedMatrix B) hs
  refine hnum.continuousOn.div hden.continuousOn fun w hw ↦ ?_
  have hdnz := denom_ne_zero_of_mem_monomialPolyhedron hbdd hdet hz hw
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Int.cast_ne_zero.mpr (det_reducedMatrix_pos hdet).ne'))
    (pow_ne_zero 2 hdnz.1)) (pow_ne_zero 2 hdnz.2)

private lemma continuousOn_monomialPolyKernel_left {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det)
    {w : EuclideanSpace ℂ (Fin 2)} (hw : w ∈ monomialPolyhedron B) :
    ContinuousOn
      (fun z : EuclideanSpace ℂ (Fin 2) ↦ monomialPolyKernel (reducedMatrix B) z w)
      (monomialPolyhedron B) := by
  dsimp only [monomialPolyKernel]
  have hs : ∀ j : Fin 2, Continuous (fun z : EuclideanSpace ℂ (Fin 2) ↦
      z j * starRingEnd ℂ (w j)) := fun j ↦
    (PiLp.continuous_apply 2 _ j).mul continuous_const
  obtain ⟨hnum, hden⟩ := continuous_monomialPolyKernel_parts (A := reducedMatrix B) hs
  refine hnum.continuousOn.div hden.continuousOn fun z hz ↦ ?_
  have hdnz := denom_ne_zero_of_mem_monomialPolyhedron hbdd hdet hz hw
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Int.cast_ne_zero.mpr (det_reducedMatrix_pos hdet).ne'))
    (pow_ne_zero 2 hdnz.1)) (pow_ne_zero 2 hdnz.2)

/-- Explicit Bergman kernel formula on a bounded two-dimensional monomial polyhedron
`monomialPolyhedron B` when `0 < B.det`. -/
theorem bergmanKernel_monomialPolyhedron_eq {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : 0 < B.det)
    {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ monomialPolyhedron B) (hw : w ∈ monomialPolyhedron B) :
    let A := reducedMatrix B
    let t : Fin 2 → ℂ := fun j ↦ z j * starRingEnd ℂ (w j)
    Complex.bergmanKernel piLpMeasure2 (monomialPolyhedron B) z w =
      MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom ℂ) (monomialPolyNumerator A)) /
        ((Real.pi : ℂ) ^ 2 * (A.det : ℂ) *
          (t 1 ^ (A 0 1).natAbs - t 0 ^ (A 1 1).natAbs) ^ 2 *
          (t 0 ^ (A 1 0).natAbs - t 1 ^ (A 0 0).natAbs) ^ 2) := by
  let U := monomialPolyhedron B
  let H : Set (EuclideanSpace ℂ (Fin 2)) := ⋃ i : Fin 2, {x : EuclideanSpace ℂ (Fin 2) | x i = 0}
  have hU_open : IsOpen U := isOpen_monomialPolyhedron B
  have hhaar : piLpMeasure2.IsAddHaarMeasure := by rw [piLpMeasure2_def]; infer_instance
  have hH_null : piLpMeasure2 H = 0 := by
    rw [piLpMeasure2_def]
    exact measure_iUnion_null fun i ↦ Complex.piLpMeasure_hyperplane_eq_zero i 0
  have hnot_H : ∀ᵐ x ∂(piLpMeasure2.restrict U), x ∈ U ∧ x ∉ H := by
    have hcomp := compl_mem_ae_iff.mpr hH_null
    filter_upwards [ae_restrict_mem hU_open.measurableSet,
      ae_mono Measure.restrict_le_self hcomp] with x hxU hxH
    exact ⟨hxU, hxH⟩
  have hpunct_left : ∀ z₀ ∈ U \ H, ∀ w₀ ∈ U,
      Complex.bergmanKernel piLpMeasure2 U z₀ w₀ =
        monomialPolyKernel (reducedMatrix B) z₀ w₀ := by
    intro z₀ hz₀ w₀ hw₀
    have hf1 : ContinuousOn (fun q ↦ Complex.bergmanKernel piLpMeasure2 U z₀ q) U := by
      rw [show (fun q ↦ Complex.bergmanKernel piLpMeasure2 U z₀ q) =
          fun q ↦ starRingEnd ℂ (Complex.bergmanKernel piLpMeasure2 U q z₀) from
        funext fun q ↦ Complex.bergmanKernel_conj_symm piLpMeasure2 U q z₀]
      exact Complex.continuous_conj.comp_continuousOn
        (Complex.differentiableOn_bergmanKernel_left hU_open hz₀.1).continuousOn
    have hf2 := continuousOn_monomialPolyKernel_right hbdd hdet hz₀.1
    have hae : (fun q ↦ Complex.bergmanKernel piLpMeasure2 U z₀ q) =ᵐ[piLpMeasure2.restrict U]
        (fun q ↦ monomialPolyKernel (reducedMatrix B) z₀ q) := by
      filter_upwards [hnot_H] with q hq
      exact bergmanKernel_monomialPolyhedron_punctured hbdd hdet hz₀ hq
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae hU_open hf1 hf2 hw₀
  have hf1_z : ContinuousOn (fun p ↦ Complex.bergmanKernel piLpMeasure2 U p w) U :=
    (Complex.differentiableOn_bergmanKernel_left hU_open hw).continuousOn
  have hf2_z := continuousOn_monomialPolyKernel_left hbdd hdet hw
  have hae_z : (fun p ↦ Complex.bergmanKernel piLpMeasure2 U p w) =ᵐ[piLpMeasure2.restrict U]
      (fun p ↦ monomialPolyKernel (reducedMatrix B) p w) := by
    filter_upwards [hnot_H] with p hp
    exact hpunct_left p hp w hw
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae_z hU_open hf1_z hf2_z hz

/-- Explicit Bergman kernel formula on a bounded two-dimensional monomial polyhedron
`monomialPolyhedron B` whenever `B.det ≠ 0`, using row-swapping when `B.det < 0`. -/
theorem bergmanKernel_monomialPolyhedron_of_det_ne_zero {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hbdd : Bornology.IsBounded (monomialPolyhedron B)) (hdet : B.det ≠ 0)
    {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ monomialPolyhedron B) (hw : w ∈ monomialPolyhedron B) :
    let B' := if 0 < B.det then B else rowSwap B
    let A := reducedMatrix B'
    let t : Fin 2 → ℂ := fun j ↦ z j * starRingEnd ℂ (w j)
    Complex.bergmanKernel piLpMeasure2 (monomialPolyhedron B) z w =
      MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom ℂ) (monomialPolyNumerator A)) /
        ((Real.pi : ℂ) ^ 2 * (A.det : ℂ) *
          (t 1 ^ (A 0 1).natAbs - t 0 ^ (A 1 1).natAbs) ^ 2 *
          (t 0 ^ (A 1 0).natAbs - t 1 ^ (A 0 0).natAbs) ^ 2) := by
  by_cases hpos : 0 < B.det
  · simp only [hpos, ↓reduceIte]
    exact bergmanKernel_monomialPolyhedron_eq hbdd hpos hz hw
  · simp only [hpos, ↓reduceIte]
    have hswap_dom : monomialPolyhedron (rowSwap B) = monomialPolyhedron B :=
      monomialPolyhedron_rowSwap B
    have hswap_bdd : Bornology.IsBounded (monomialPolyhedron (rowSwap B)) := by
      rwa [hswap_dom]
    have hswap_det : 0 < (rowSwap B).det := by
      rw [det_rowSwap]; omega
    rw [← hswap_dom] at hz hw ⊢
    exact bergmanKernel_monomialPolyhedron_eq hswap_bdd hswap_det hz hw

/-- Explicit Bergman kernel formula for any two-dimensional monomial polyhedron `U` satisfying
`IsMonomialPolyhedron U`. -/
theorem bergmanKernel_isMonomialPolyhedron {U : Set (EuclideanSpace ℂ (Fin 2))}
    (hU : IsMonomialPolyhedron U) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℤ,
      U = monomialPolyhedron B ∧ 0 < B.det ∧
        ∀ ⦃z w : EuclideanSpace ℂ (Fin 2)⦄, z ∈ U → w ∈ U →
          let A := reducedMatrix B
          let t : Fin 2 → ℂ := fun j ↦ z j * starRingEnd ℂ (w j)
          Complex.bergmanKernel piLpMeasure2 U z w =
            MvPolynomial.eval t
                (MvPolynomial.map (Int.castRingHom ℂ) (monomialPolyNumerator A)) /
              ((Real.pi : ℂ) ^ 2 * (A.det : ℂ) *
                (t 1 ^ (A 0 1).natAbs - t 0 ^ (A 1 1).natAbs) ^ 2 *
                (t 0 ^ (A 1 0).natAbs - t 1 ^ (A 0 0).natAbs) ^ 2) := by
  obtain ⟨_, hconn, hbdd, B₀, rfl⟩ := (isMonomialPolyhedron_def _).mp hU
  have hdet0 : B₀.det ≠ 0 := det_ne_zero_of_isBounded_monomialPolyhedron hconn.nonempty hbdd
  by_cases hpos : 0 < B₀.det
  · exact ⟨B₀, rfl, hpos, fun _ _ hz hw ↦ bergmanKernel_monomialPolyhedron_eq hbdd hpos hz hw⟩
  · have hswap_dom : monomialPolyhedron (rowSwap B₀) = monomialPolyhedron B₀ :=
      monomialPolyhedron_rowSwap B₀
    have hswap_bdd : Bornology.IsBounded (monomialPolyhedron (rowSwap B₀)) := by
      rwa [hswap_dom]
    have hswap_det : 0 < (rowSwap B₀).det := by
      rw [det_rowSwap]; omega
    refine ⟨rowSwap B₀, hswap_dom.symm, hswap_det, fun z w hz hw ↦ ?_⟩
    rw [← hswap_dom] at hz hw ⊢
    exact bergmanKernel_monomialPolyhedron_eq hswap_bdd hswap_det hz hw

end Papers.arxiv_2303_14268
