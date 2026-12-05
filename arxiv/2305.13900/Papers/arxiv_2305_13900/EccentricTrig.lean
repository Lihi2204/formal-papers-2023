module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni F. Gronchi, Giulio Baù, Clara
   Grassi, "Revisiting the computation of the critical points of the Keplerian distance",
   arXiv:2305.13900 (v1), https://arxiv.org/abs/2305.13900v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Spectral.ChebyshevSpectral.ColleagueMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2305_13900.Orbit

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Eccentric Anomalies, Trigonometric Polynomials, and Chebyshev Colleague Rootfinding

Formalizes Section 4, Proposition 1, and
Section 4.1 (`kepdist_new.tex:547-1115`) of Gronchi, Baù, and Grassi (`arXiv:2305.13900v1`).

## Main declarations

* `eccTrigLambda`..`eccTrigGamma`, `hasDerivAt_eccDistSq_zero_iff_eccTrigSystem`, `eccCosPoly1`,
  `eccCosPoly2`, `eccCosEq1`, `eccCosEq2`, `eccCosEq_of_trigSystem`.
* `sylvesterCurlyS`, `frakD1`..`frakD3`, `eccTrigPolyG`, `eccTrigG`,
  `det_sylvesterCurlyS_eq_beta_sq_mul_eccTrigPolyG`, `eccTrigG_eq_zero_of_hasDerivAt_eccDistSq`.
* `eccBivarPolyG`, `eccBivarGCoeff0`..`eccBivarGCoeff6`, `eccRedA`, `eccRedB`, `eccUnivPolyU`,
  `abs_cos_le_one_and_eccUnivPolyU_isRoot_of_hasDerivAt_eccDistSq`.
* `eccUnivChebyshevCoeff`, `eccUnivPolyU_eq_sum_chebyshevT`,
  `eccUnivPolyU_isRoot_iff_colleagueMatrixReal`,
  `cos_mem_spectrum_and_isEigenvalue_of_hasDerivAt_eccDistSq`.

## Source correspondence

* `kepdist_new.tex`, Section 4,
  Proposition 1, and Section 4.1 (`kepdist_new.tex:547-1115`).

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped Polynomial Matrix

namespace Papers.arxiv_2305_13900

open PaperLib
open Polynomial (C X)

/-! ### Section 4 Trigonometric System and Quadratics in `cos u₁` -/

/-- Coefficient `λ = a₁ e₁²` in `u_critpts`. -/
def eccTrigLambda (o₁ : KeplerOrbit) : ℝ := o₁.a * o₁.e ^ 2
theorem eccTrigLambda_def (o₁ : KeplerOrbit) : eccTrigLambda o₁ = o₁.a * o₁.e ^ 2 := by rfl
/-- Coefficient `μ(u₂)` in `u_critpts`. -/
def eccTrigMu (o₁ o₂ : KeplerOrbit) (u₂ : ℝ) : ℝ :=
  o₂.a * Real.sqrt (1 - o₁.e ^ 2) * (Real.sqrt (1 - o₂.e ^ 2) * coeffN o₁ o₂ * Real.sin u₂ +
    coeffL o₁ o₂ * Real.cos u₂ - o₂.e * coeffL o₁ o₂)
theorem eccTrigMu_def (o₁ o₂ : KeplerOrbit) (u₂ : ℝ) : eccTrigMu o₁ o₂ u₂ =
    o₂.a * Real.sqrt (1 - o₁.e ^ 2) * (Real.sqrt (1 - o₂.e ^ 2) * coeffN o₁ o₂ * Real.sin u₂ +
      coeffL o₁ o₂ * Real.cos u₂ - o₂.e * coeffL o₁ o₂) := by rfl
/-- Coefficient `ν(u₂)` in `u_critpts`. -/
def eccTrigNu (o₁ o₂ : KeplerOrbit) (u₂ : ℝ) : ℝ :=
  o₂.a * o₂.e * coeffK o₁ o₂ - o₁.a * o₁.e - o₂.a * Real.sqrt (1 - o₂.e ^ 2) *
    coeffM o₁ o₂ * Real.sin u₂ - o₂.a * coeffK o₁ o₂ * Real.cos u₂
theorem eccTrigNu_def (o₁ o₂ : KeplerOrbit) (u₂ : ℝ) : eccTrigNu o₁ o₂ u₂ =
    o₂.a * o₂.e * coeffK o₁ o₂ - o₁.a * o₁.e - o₂.a * Real.sqrt (1 - o₂.e ^ 2) *
      coeffM o₁ o₂ * Real.sin u₂ - o₂.a * coeffK o₁ o₂ * Real.cos u₂ := by rfl
/-- Coefficient `α(u₂)` in `u_critpts`. -/
def eccTrigAlpha (o₁ o₂ : KeplerOrbit) (u₂ : ℝ) : ℝ :=
  o₁.a * (Real.sqrt (1 - o₂.e ^ 2) * coeffM o₁ o₂ * Real.cos u₂ - coeffK o₁ o₂ * Real.sin u₂)
theorem eccTrigAlpha_def (o₁ o₂ : KeplerOrbit) (u₂ : ℝ) : eccTrigAlpha o₁ o₂ u₂ =
    o₁.a * (Real.sqrt (1 - o₂.e ^ 2) * coeffM o₁ o₂ * Real.cos u₂ -
      coeffK o₁ o₂ * Real.sin u₂) := by rfl
/-- Coefficient `β(u₂)` in `u_critpts`. -/
def eccTrigBeta (o₁ o₂ : KeplerOrbit) (u₂ : ℝ) : ℝ :=
  o₁.a * Real.sqrt (1 - o₁.e ^ 2) *
    (Real.sqrt (1 - o₂.e ^ 2) * coeffN o₁ o₂ * Real.cos u₂ - coeffL o₁ o₂ * Real.sin u₂)
theorem eccTrigBeta_def (o₁ o₂ : KeplerOrbit) (u₂ : ℝ) : eccTrigBeta o₁ o₂ u₂ =
    o₁.a * Real.sqrt (1 - o₁.e ^ 2) * (Real.sqrt (1 - o₂.e ^ 2) * coeffN o₁ o₂ * Real.cos u₂ -
      coeffL o₁ o₂ * Real.sin u₂) := by rfl
/-- Coefficient `γ(u₂)` in `u_critpts`. -/
def eccTrigGamma (o₁ o₂ : KeplerOrbit) (u₂ : ℝ) : ℝ :=
  o₂.a * o₂.e ^ 2 * Real.sin u₂ * Real.cos u₂ - o₁.a * o₁.e * Real.sqrt (1 - o₂.e ^ 2) *
    coeffM o₁ o₂ * Real.cos u₂ + (o₁.a * o₁.e * coeffK o₁ o₂ - o₂.a * o₂.e) * Real.sin u₂
theorem eccTrigGamma_def (o₁ o₂ : KeplerOrbit) (u₂ : ℝ) : eccTrigGamma o₁ o₂ u₂ =
    o₂.a * o₂.e ^ 2 * Real.sin u₂ * Real.cos u₂ - o₁.a * o₁.e * Real.sqrt (1 - o₂.e ^ 2) *
      coeffM o₁ o₂ * Real.cos u₂ + (o₁.a * o₁.e * coeffK o₁ o₂ - o₂.a * o₂.e) * Real.sin u₂ :=
  by rfl

/-- Partial derivative `∂(eccDistSq)/∂u₁` expressed via `(λ, μ, ν)`. -/
theorem hasDerivAt_eccDistSq_left_eq_eccTrig {o₁ o₂ : KeplerOrbit} (he₁ : o₁.e ^ 2 ≤ 1)
    (u₁ u₂ : ℝ) : HasDerivAt (fun x ↦ eccDistSq o₁ o₂ x u₂)
      (-2 * o₁.a * (eccTrigLambda o₁ * Real.sin u₁ * Real.cos u₁ +
        eccTrigMu o₁ o₂ u₂ * Real.cos u₁ + eccTrigNu o₁ o₂ u₂ * Real.sin u₁)) u₁ := by
  refine (hasDerivAt_eccDistSq_left o₁ o₂ u₁ u₂).congr_deriv ?_
  rw [eccX_def, eccX_def, eccY_def, eccY_def, eccTrigLambda_def, eccTrigMu_def, eccTrigNu_def]
  linear_combination 2 * o₁.a ^ 2 * Real.sin u₁ * Real.cos u₁ * Real.sq_sqrt (sub_nonneg.mpr he₁)

/-- Partial derivative `∂(eccDistSq)/∂u₂` expressed via `(α, β, γ)`. -/
theorem hasDerivAt_eccDistSq_right_eq_eccTrig {o₁ o₂ : KeplerOrbit} (he₂ : o₂.e ^ 2 ≤ 1)
    (u₁ u₂ : ℝ) : HasDerivAt (fun x ↦ eccDistSq o₁ o₂ u₁ x)
      (-2 * o₂.a * (eccTrigAlpha o₁ o₂ u₂ * Real.cos u₁ +
        eccTrigBeta o₁ o₂ u₂ * Real.sin u₁ + eccTrigGamma o₁ o₂ u₂)) u₂ := by
  refine (hasDerivAt_eccDistSq_right o₁ o₂ u₁ u₂).congr_deriv ?_
  rw [eccX_def, eccX_def, eccY_def, eccY_def, eccTrigAlpha_def, eccTrigBeta_def, eccTrigGamma_def]
  linear_combination 2 * o₂.a ^ 2 * Real.sin u₂ * Real.cos u₂ * Real.sq_sqrt (sub_nonneg.mpr he₂)

/-- Equivalence between critical points of `eccDistSq` and `u_critpts`. -/
theorem hasDerivAt_eccDistSq_zero_iff_eccTrigSystem {o₁ o₂ : KeplerOrbit}
    (ha₁ : 0 < o₁.a) (ha₂ : 0 < o₂.a) (he₁ : o₁.e ^ 2 ≤ 1) (he₂ : o₂.e ^ 2 ≤ 1) (u₁ u₂ : ℝ) :
    (HasDerivAt (fun x ↦ eccDistSq o₁ o₂ x u₂) 0 u₁ ∧
        HasDerivAt (fun x ↦ eccDistSq o₁ o₂ u₁ x) 0 u₂) ↔
      (eccTrigLambda o₁ * Real.sin u₁ * Real.cos u₁ + eccTrigMu o₁ o₂ u₂ * Real.cos u₁ +
          eccTrigNu o₁ o₂ u₂ * Real.sin u₁ = 0 ∧
        eccTrigAlpha o₁ o₂ u₂ * Real.cos u₁ + eccTrigBeta o₁ o₂ u₂ * Real.sin u₁ +
          eccTrigGamma o₁ o₂ u₂ = 0) := by
  have hd₁ := hasDerivAt_eccDistSq_left_eq_eccTrig (o₂ := o₂) he₁ u₁ u₂
  have hd₂ := hasDerivAt_eccDistSq_right_eq_eccTrig (o₁ := o₁) he₂ u₁ u₂
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨(mul_eq_zero.mp (hd₁.unique h₁)).resolve_left (by linarith),
      (mul_eq_zero.mp (hd₂.unique h₂)).resolve_left (by linarith)⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨hd₁.congr_deriv (by rw [h₁, mul_zero]),
      hd₂.congr_deriv (by rw [h₂, mul_zero])⟩⟩

/-- Elliptic-orbit specialization of `hasDerivAt_eccDistSq_zero_iff_eccTrigSystem`. -/
theorem hasDerivAt_eccDistSq_zero_iff_eccTrigSystem_of_isElliptic {o₁ o₂ : KeplerOrbit}
    (ho₁ : o₁.IsElliptic) (ho₂ : o₂.IsElliptic) (u₁ u₂ : ℝ) :
    (HasDerivAt (fun x ↦ eccDistSq o₁ o₂ x u₂) 0 u₁ ∧
        HasDerivAt (fun x ↦ eccDistSq o₁ o₂ u₁ x) 0 u₂) ↔
      (eccTrigLambda o₁ * Real.sin u₁ * Real.cos u₁ + eccTrigMu o₁ o₂ u₂ * Real.cos u₁ +
          eccTrigNu o₁ o₂ u₂ * Real.sin u₁ = 0 ∧
        eccTrigAlpha o₁ o₂ u₂ * Real.cos u₁ + eccTrigBeta o₁ o₂ u₂ * Real.sin u₁ +
          eccTrigGamma o₁ o₂ u₂ = 0) := by
  rw [KeplerOrbit.isElliptic_iff] at ho₁ ho₂
  exact hasDerivAt_eccDistSq_zero_iff_eccTrigSystem ho₁.1 ho₂.1
    (by nlinarith [ho₁.2.1, ho₁.2.2]) (by nlinarith [ho₂.2.1, ho₂.2.2]) u₁ u₂

/-- First quadratic polynomial `(α² + β²) z² + 2 α γ z + (γ² - β²)` in `z = cos u₁`. -/
def eccCosPoly1 {R : Type*} [CommRing R] (α β γ : R) : R[X] :=
  C (α ^ 2 + β ^ 2) * X ^ 2 + C (2 * α * γ) * X + C (γ ^ 2 - β ^ 2)
theorem eccCosPoly1_def {R : Type*} [CommRing R] (α β γ : R) : eccCosPoly1 α β γ =
    C (α ^ 2 + β ^ 2) * X ^ 2 + C (2 * α * γ) * X + C (γ ^ 2 - β ^ 2) := by rfl
/-- Second quadratic polynomial `-α λ z² + (β μ - λ γ - α ν) z - γ ν` in `z = cos u₁`. -/
def eccCosPoly2 {R : Type*} [CommRing R] (α β γ lam μ ν : R) : R[X] :=
  C (-α * lam) * X ^ 2 + C (β * μ - lam * γ - α * ν) * X + C (-γ * ν)
theorem eccCosPoly2_def {R : Type*} [CommRing R] (α β γ lam μ ν : R) : eccCosPoly2 α β γ lam μ ν =
    C (-α * lam) * X ^ 2 + C (β * μ - lam * γ - α * ν) * X + C (-γ * ν) := by rfl
/-- First quadratic equation `(α² + β²) c² + 2 α γ c + (γ² - β²) = 0` in `c = cos u₁`. -/
def eccCosEq1 {R : Type*} [CommRing R] (α β γ c : R) : Prop :=
  (α ^ 2 + β ^ 2) * c ^ 2 + 2 * α * γ * c + (γ ^ 2 - β ^ 2) = 0
theorem eccCosEq1_def {R : Type*} [CommRing R] (α β γ c : R) :
    eccCosEq1 α β γ c ↔ (α ^ 2 + β ^ 2) * c ^ 2 + 2 * α * γ * c + (γ ^ 2 - β ^ 2) = 0 := by rfl
/-- Second quadratic equation `-α λ c² + (β μ - λ γ - α ν) c - γ ν = 0` in `c = cos u₁`. -/
def eccCosEq2 {R : Type*} [CommRing R] (α β γ lam μ ν c : R) : Prop :=
  (-α * lam) * c ^ 2 + (β * μ - lam * γ - α * ν) * c - γ * ν = 0
theorem eccCosEq2_def {R : Type*} [CommRing R] (α β γ lam μ ν c : R) : eccCosEq2 α β γ lam μ ν c ↔
    (-α * lam) * c ^ 2 + (β * μ - lam * γ - α * ν) * c - γ * ν = 0 := by rfl
@[simp] theorem eval_eccCosPoly1 {R : Type*} [CommRing R] (α β γ c : R) :
    (eccCosPoly1 α β γ).eval c = (α ^ 2 + β ^ 2) * c ^ 2 + 2 * α * γ * c + (γ ^ 2 - β ^ 2) := by
  rw [eccCosPoly1_def]; simp
@[simp] theorem eval_eccCosPoly2 {R : Type*} [CommRing R] (α β γ lam μ ν c : R) :
    (eccCosPoly2 α β γ lam μ ν).eval c =
      (-α * lam) * c ^ 2 + (β * μ - lam * γ - α * ν) * c - γ * ν := by
  rw [eccCosPoly2_def]; simp [sub_eq_add_neg]
theorem eccCosPoly1_isRoot_iff {R : Type*} [CommRing R] (α β γ c : R) :
    (eccCosPoly1 α β γ).IsRoot c ↔ eccCosEq1 α β γ c := by
  rw [Polynomial.IsRoot, eval_eccCosPoly1, eccCosEq1_def]
theorem eccCosPoly2_isRoot_iff {R : Type*} [CommRing R] (α β γ lam μ ν c : R) :
    (eccCosPoly2 α β γ lam μ ν).IsRoot c ↔ eccCosEq2 α β γ lam μ ν c := by
  rw [Polynomial.IsRoot, eval_eccCosPoly2, eccCosEq2_def]

/-- Any solution `(c, s)` of `u_critpts` with `c² + s² = 1` solves `eccCosEq1` and `eccCosEq2`
without requiring `β ≠ 0`. -/
theorem eccCosEq_of_trigSystem {R : Type*} [CommRing R] {α β γ lam μ ν c s : R}
    (h₁ : lam * s * c + μ * c + ν * s = 0) (h₂ : α * c + β * s + γ = 0)
    (hcs : c ^ 2 + s ^ 2 = 1) : eccCosEq1 α β γ c ∧ eccCosEq2 α β γ lam μ ν c := by
  rw [eccCosEq1_def, eccCosEq2_def]
  exact ⟨by linear_combination (α * c - β * s + γ) * h₂ + β ^ 2 * hcs,
    by linear_combination β * h₁ - (lam * c + ν) * h₂⟩

/-- Critical-point specialization of `eccCosEq_of_trigSystem` for `eccDistSq`. -/
theorem eccCosPoly_isRoot_of_hasDerivAt_eccDistSq {o₁ o₂ : KeplerOrbit}
    (ha₁ : 0 < o₁.a) (ha₂ : 0 < o₂.a) (he₁ : o₁.e ^ 2 ≤ 1) (he₂ : o₂.e ^ 2 ≤ 1)
    {u₁ u₂ : ℝ} (hd₁ : HasDerivAt (fun x ↦ eccDistSq o₁ o₂ x u₂) 0 u₁)
    (hd₂ : HasDerivAt (fun x ↦ eccDistSq o₁ o₂ u₁ x) 0 u₂) :
    (eccCosPoly1 (eccTrigAlpha o₁ o₂ u₂) (eccTrigBeta o₁ o₂ u₂)
        (eccTrigGamma o₁ o₂ u₂)).IsRoot (Real.cos u₁) ∧
      (eccCosPoly2 (eccTrigAlpha o₁ o₂ u₂) (eccTrigBeta o₁ o₂ u₂) (eccTrigGamma o₁ o₂ u₂)
        (eccTrigLambda o₁) (eccTrigMu o₁ o₂ u₂) (eccTrigNu o₁ o₂ u₂)).IsRoot (Real.cos u₁) :=
  have ⟨h₁, h₂⟩ := (hasDerivAt_eccDistSq_zero_iff_eccTrigSystem ha₁ ha₂ he₁ he₂ u₁ u₂).mp
    ⟨hd₁, hd₂⟩
  have ⟨e₁, e₂⟩ := eccCosEq_of_trigSystem h₁ h₂ (Real.cos_sq_add_sin_sq u₁)
  ⟨(eccCosPoly1_isRoot_iff _ _ _ _).mpr e₁, (eccCosPoly2_isRoot_iff _ _ _ _ _ _ _).mpr e₂⟩

/-! ### `4 × 4` Sylvester Matrix, Proposition 1, and `eccTrigPolyG` -/

private lemma det_mat4 {R : Type*} [CommRing R] (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃
    a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R) :
    (!![a₀₀, a₀₁, a₀₂, a₀₃; a₁₀, a₁₁, a₁₂, a₁₃; a₂₀, a₂₁, a₂₂, a₂₃; a₃₀, a₃₁, a₃₂, a₃₃] :
      Matrix (Fin 4) (Fin 4) R).det =
      a₀₀ * (a₁₁*a₂₂*a₃₃ - a₁₁*a₂₃*a₃₂ - a₁₂*a₂₁*a₃₃ + a₁₂*a₂₃*a₃₁ + a₁₃*a₂₁*a₃₂ - a₁₃*a₂₂*a₃₁) -
      a₀₁ * (a₁₀*a₂₂*a₃₃ - a₁₀*a₂₃*a₃₂ - a₁₂*a₂₀*a₃₃ + a₁₂*a₂₃*a₃₀ + a₁₃*a₂₀*a₃₂ - a₁₃*a₂₂*a₃₀) +
      a₀₂ * (a₁₀*a₂₁*a₃₃ - a₁₀*a₂₃*a₃₁ - a₁₁*a₂₀*a₃₃ + a₁₁*a₂₃*a₃₀ + a₁₃*a₂₀*a₃₁ - a₁₃*a₂₁*a₃₀) -
      a₀₃ * (a₁₀*a₂₁*a₃₂ - a₁₀*a₂₂*a₃₁ - a₁₁*a₂₀*a₃₂ + a₁₁*a₂₂*a₃₀ + a₁₂*a₂₀*a₃₁ - a₁₂*a₂₁*a₃₀) :=
  by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, pow_zero, pow_one, one_mul,
    neg_one_mul, show Fin.succ (0 : Fin 3) = 1 from rfl, show Fin.succ (1 : Fin 3) = 2 from rfl,
    show Fin.succ (2 : Fin 3) = 3 from rfl, show (0 : Fin 4).succAbove 0 = 1 from rfl,
    show (0 : Fin 4).succAbove 1 = 2 from rfl, show (0 : Fin 4).succAbove 2 = 3 from rfl,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl]; simp; ring

/-- The `4 × 4` Sylvester matrix `curlyS` of `eccCosPoly1` and `eccCosPoly2`. -/
def sylvesterCurlyS {R : Type*} [CommRing R] (α β γ lam μ ν : R) : Matrix (Fin 4) (Fin 4) R :=
  let d := β * μ - lam * γ - α * ν
  !![α ^ 2 + β ^ 2, 0, -α * lam, 0; 2 * α * γ, α ^ 2 + β ^ 2, d, -α * lam;
     γ ^ 2 - β ^ 2, 2 * α * γ, -γ * ν, d; 0, γ ^ 2 - β ^ 2, 0, -γ * ν]
theorem sylvesterCurlyS_def {R : Type*} [CommRing R] (α β γ lam μ ν : R) :
    sylvesterCurlyS α β γ lam μ ν = let d := β * μ - lam * γ - α * ν
      !![α ^ 2 + β ^ 2, 0, -α * lam, 0; 2 * α * γ, α ^ 2 + β ^ 2, d, -α * lam;
         γ ^ 2 - β ^ 2, 2 * α * γ, -γ * ν, d; 0, γ ^ 2 - β ^ 2, 0, -γ * ν] := by rfl

/-- `Polynomial.sylvester` of `eccCosPoly1` and `eccCosPoly2` equals `sylvesterCurlyS` up to
index reversal `Fin.revPerm`. -/
theorem sylvester_eccCosPoly_eq_reindex {R : Type*} [CommRing R] (α β γ lam μ ν : R) :
    (eccCosPoly1 α β γ).sylvester (eccCosPoly2 α β γ lam μ ν) 2 2 =
      (sylvesterCurlyS α β γ lam μ ν).reindex Fin.revPerm Fin.revPerm := by
  ext i j; simp only [Polynomial.sylvester, Fin.addCases, Matrix.reindex_apply, Fin.revPerm_symm,
    eccCosPoly1_def, eccCosPoly2_def, sylvesterCurlyS_def, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  fin_cases i <;> fin_cases j <;> simp

/-- `Polynomial.resultant` of `eccCosPoly1` and `eccCosPoly2` equals `sylvesterCurlyS.det`. -/
theorem resultant_eccCosPoly_eq_det_sylvesterCurlyS {R : Type*} [CommRing R] (α β γ lam μ ν : R) :
    Polynomial.resultant (eccCosPoly1 α β γ) (eccCosPoly2 α β γ lam μ ν) 2 2 =
      (sylvesterCurlyS α β γ lam μ ν).det := by
  rw [Polynomial.resultant, sylvester_eccCosPoly_eq_reindex, Matrix.det_reindex_self]

/-- First `β`-free splitting identity in Proposition 1 (`prop:ea_factor`). -/
theorem det_sylvesterCurlyS_betaZero_decomp {R : Type*} [CommRing R] (α γ lam μ ν : R) :
    let B₁ : Matrix (Fin 4) (Fin 4) R := !![α ^ 2, 0, α * lam, 0; α * γ, 0, lam * γ, 0;
      γ ^ 2, 2 * α * γ, γ * ν, lam * γ + α * ν; 0, γ ^ 2, 0, γ * ν]
    let B₂ : Matrix (Fin 4) (Fin 4) R := !![α ^ 2, 0, α * lam, 0; α * γ, α ^ 2, α * ν, α * lam;
      γ ^ 2, 2 * α * γ, γ * ν, lam * γ + α * ν; 0, γ ^ 2, 0, γ * ν]
    let B₃ : Matrix (Fin 4) (Fin 4) R := !![α ^ 2, 0, α * lam, 0; α * γ, α ^ 2, α * ν, α * lam;
      0, α * γ, 0, α * ν; 0, γ ^ 2, 0, γ * ν]
    let B₄ : Matrix (Fin 4) (Fin 4) R := !![α ^ 2, 0, α * lam, 0; α * γ, α ^ 2, α * ν, α * lam;
      γ ^ 2, γ * α, γ * ν, γ * lam; 0, γ ^ 2, 0, γ * ν]
    (sylvesterCurlyS α 0 γ lam μ ν).det = B₁.det + B₂.det ∧ B₂.det = B₃.det + B₄.det ∧
      B₁.det = 0 ∧ B₃.det = 0 ∧ B₄.det = 0 ∧ (sylvesterCurlyS α 0 γ lam μ ν).det = 0 := by
  dsimp only; rw [sylvesterCurlyS_def]; dsimp only; simp only [det_mat4]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- The two `β¹` determinants in Proposition 1 (`prop:ea_factor`) are opposite and sum to zero. -/
theorem det_sylvesterCurlyS_betaOne_add_eq_zero {R : Type*} [CommRing R] (α β γ lam μ ν : R) :
    let L₁ : Matrix (Fin 4) (Fin 4) R := !![α ^ 2, 0, -α * lam, 0;
      2 * α * γ, α ^ 2, -lam * γ - α * ν, 0; γ ^ 2, 2 * α * γ, -γ * ν, β * μ; 0, γ ^ 2, 0, 0]
    let L₂ : Matrix (Fin 4) (Fin 4) R := !![α ^ 2, 0, 0, 0; 2 * α * γ, α ^ 2, β * μ, -α * lam;
      γ ^ 2, 2 * α * γ, 0, -lam * γ - α * ν; 0, γ ^ 2, 0, -γ * ν]
    L₁.det = -L₂.det ∧ L₁.det + L₂.det = 0 := by
  dsimp only; simp only [det_mat4]; exact ⟨by ring, by ring⟩

/-- Term `frakD1` in Proposition 1 (`prop:ea_factor`). -/
def frakD1 {R : Type*} [CommRing R] (α β γ lam μ ν : R) : R :=
  let d := β * μ - lam * γ - α * ν
  (!![β ^ 2, 0, -α * lam, 0; 0, β ^ 2, d, -α * lam;
      -β ^ 2, 0, -γ * ν, d; 0, -β ^ 2, 0, -γ * ν] : Matrix (Fin 4) (Fin 4) R).det
theorem frakD1_def {R : Type*} [CommRing R] (α β γ lam μ ν : R) :
    frakD1 α β γ lam μ ν = let d := β * μ - lam * γ - α * ν
      (!![β ^ 2, 0, -α * lam, 0; 0, β ^ 2, d, -α * lam;
          -β ^ 2, 0, -γ * ν, d; 0, -β ^ 2, 0, -γ * ν] : Matrix (Fin 4) (Fin 4) R).det := by rfl
/-- Term `frakD2` in Proposition 1 (`prop:ea_factor`). -/
def frakD2 {R : Type*} [CommRing R] (α β γ lam μ ν : R) : R :=
  let d := β * μ - lam * γ - α * ν
  (!![β ^ 2, 0, -α * lam, 0; 0, α ^ 2, d, -α * lam;
      -β ^ 2, 2 * α * γ, -γ * ν, d; 0, γ ^ 2, 0, -γ * ν] : Matrix (Fin 4) (Fin 4) R).det +
  (!![α ^ 2, 0, -α * lam, 0; 2 * α * γ, β ^ 2, d, -α * lam;
      γ ^ 2, 0, -γ * ν, d; 0, -β ^ 2, 0, -γ * ν] : Matrix (Fin 4) (Fin 4) R).det
theorem frakD2_def {R : Type*} [CommRing R] (α β γ lam μ ν : R) :
    frakD2 α β γ lam μ ν = let d := β * μ - lam * γ - α * ν
      (!![β ^ 2, 0, -α * lam, 0; 0, α ^ 2, d, -α * lam;
          -β ^ 2, 2 * α * γ, -γ * ν, d; 0, γ ^ 2, 0, -γ * ν] : Matrix (Fin 4) (Fin 4) R).det +
      (!![α ^ 2, 0, -α * lam, 0; 2 * α * γ, β ^ 2, d, -α * lam;
          γ ^ 2, 0, -γ * ν, d; 0, -β ^ 2, 0, -γ * ν] : Matrix (Fin 4) (Fin 4) R).det := by rfl
/-- Term `frakD3` in Proposition 1 (`prop:ea_factor`). -/
def frakD3 {R : Type*} [CommRing R] (α β γ _lam μ _ν : R) : R :=
  (!![α ^ 2, 0, 0, 0; 2 * α * γ, α ^ 2, β * μ, 0;
      γ ^ 2, 2 * α * γ, 0, β * μ; 0, γ ^ 2, 0, 0] : Matrix (Fin 4) (Fin 4) R).det
theorem frakD3_def {R : Type*} [CommRing R] (α β γ lam μ ν : R) :
    frakD3 α β γ lam μ ν = (!![α ^ 2, 0, 0, 0; 2 * α * γ, α ^ 2, β * μ, 0;
      γ ^ 2, 2 * α * γ, 0, β * μ; 0, γ ^ 2, 0, 0] : Matrix (Fin 4) (Fin 4) R).det := by rfl
/-- Closed-form expression for `frakD1`. -/
theorem frakD1_eq {R : Type*} [CommRing R] (α β γ lam μ ν : R) :
    frakD1 α β γ lam μ ν = β ^ 4 * ((α * lam + γ * ν) ^ 2 - (β * μ - lam * γ - α * ν) ^ 2) := by
  rw [frakD1_def]; dsimp only; rw [det_mat4]; ring
/-- Closed-form expression for `frakD2`. -/
theorem frakD2_eq {R : Type*} [CommRing R] (α β γ lam μ ν : R) :
    frakD2 α β γ lam μ ν = β ^ 2 * (2 * α * β * γ * μ * (γ * ν - α * lam) +
      ((β * μ - lam * γ - α * ν) ^ 2 - 4 * α * γ * lam * ν) * (γ ^ 2 - α ^ 2)) := by
  rw [frakD2_def]; dsimp only; rw [det_mat4, det_mat4]; ring
/-- Closed-form expression for `frakD3`. -/
theorem frakD3_eq {R : Type*} [CommRing R] (α β γ lam μ ν : R) :
    frakD3 α β γ lam μ ν = α ^ 2 * β ^ 2 * γ ^ 2 * μ ^ 2 := by rw [frakD3_def, det_mat4]; ring

/-- Determinant decomposition `(sylvesterCurlyS α β γ lam μ ν).det = frakD1 + frakD2 + frakD3`. -/
theorem det_sylvesterCurlyS_eq_frakD {R : Type*} [CommRing R] (α β γ lam μ ν : R) :
    (sylvesterCurlyS α β γ lam μ ν).det =
      frakD1 α β γ lam μ ν + frakD2 α β γ lam μ ν + frakD3 α β γ lam μ ν := by
  rw [sylvesterCurlyS_def]; dsimp only; rw [det_mat4, frakD1_eq, frakD2_eq, frakD3_eq]; ring

/-- Factored degree-8 trigonometric polynomial `g` from Proposition 1 (`prop:ea_factor`). -/
def eccTrigPolyG {R : Type*} [CommRing R] (α β γ lam μ ν : R) : R :=
  γ ^ 4 * lam ^ 2 - β ^ 4 * μ ^ 2 - α ^ 4 * ν ^ 2 + 2 * μ * lam * γ * β * (β ^ 2 - γ ^ 2) +
    2 * μ * ν * α * β * (α ^ 2 + β ^ 2) + 2 * lam * ν * γ * α * (α ^ 2 - γ ^ 2) +
    (-lam ^ 2 + μ ^ 2 + ν ^ 2) * (-α ^ 2 * β ^ 2 + γ ^ 2 * α ^ 2 + γ ^ 2 * β ^ 2)
theorem eccTrigPolyG_def {R : Type*} [CommRing R] (α β γ lam μ ν : R) :
    eccTrigPolyG α β γ lam μ ν = γ ^ 4 * lam ^ 2 - β ^ 4 * μ ^ 2 - α ^ 4 * ν ^ 2 +
      2 * μ * lam * γ * β * (β ^ 2 - γ ^ 2) + 2 * μ * ν * α * β * (α ^ 2 + β ^ 2) +
      2 * lam * ν * γ * α * (α ^ 2 - γ ^ 2) +
      (-lam ^ 2 + μ ^ 2 + ν ^ 2) * (-α ^ 2 * β ^ 2 + γ ^ 2 * α ^ 2 + γ ^ 2 * β ^ 2) := by rfl

/-- Orbit-evaluated trigonometric polynomial `g(u₂)` for two Kepler orbits. -/
def eccTrigG (o₁ o₂ : KeplerOrbit) (u₂ : ℝ) : ℝ :=
  eccTrigPolyG (eccTrigAlpha o₁ o₂ u₂) (eccTrigBeta o₁ o₂ u₂) (eccTrigGamma o₁ o₂ u₂)
    (eccTrigLambda o₁) (eccTrigMu o₁ o₂ u₂) (eccTrigNu o₁ o₂ u₂)
theorem eccTrigG_def (o₁ o₂ : KeplerOrbit) (u₂ : ℝ) : eccTrigG o₁ o₂ u₂ =
    eccTrigPolyG (eccTrigAlpha o₁ o₂ u₂) (eccTrigBeta o₁ o₂ u₂) (eccTrigGamma o₁ o₂ u₂)
      (eccTrigLambda o₁) (eccTrigMu o₁ o₂ u₂) (eccTrigNu o₁ o₂ u₂) := by rfl

/-- Proposition 1 (`prop:ea_factor`): `(sylvesterCurlyS α β γ lam μ ν).det = β ^ 2 * g`. -/
theorem det_sylvesterCurlyS_eq_beta_sq_mul_eccTrigPolyG {R : Type*} [CommRing R]
    (α β γ lam μ ν : R) : (sylvesterCurlyS α β γ lam μ ν).det =
      β ^ 2 * eccTrigPolyG α β γ lam μ ν := by
  rw [det_sylvesterCurlyS_eq_frakD, frakD1_eq, frakD2_eq, frakD3_eq, eccTrigPolyG_def]; ring

private lemma natDegree_quad_le {R : Type*} [CommRing R] (a b c : R) :
    (C a * X ^ 2 + C b * X + C c).natDegree ≤ 2 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
    (max_le (Polynomial.natDegree_C_mul_X_pow_le a 2) (by
      simpa only [pow_one] using (Polynomial.natDegree_C_mul_X_pow_le b 1).trans (by decide))))
    (by simp))

/-- Every solution of `u_critpts` satisfies `eccTrigPolyG α β γ lam μ ν = 0` unconditionally
(covering both `β ≠ 0` via `Polynomial.resultant_eq_zero_iff` and `β = 0` directly). -/
theorem eccTrigPolyG_eq_zero_of_trigSystem {α β γ lam μ ν u₁ : ℝ}
    (h₁ : lam * Real.sin u₁ * Real.cos u₁ + μ * Real.cos u₁ + ν * Real.sin u₁ = 0)
    (h₂ : α * Real.cos u₁ + β * Real.sin u₁ + γ = 0) : eccTrigPolyG α β γ lam μ ν = 0 := by
  have hcs := Real.cos_sq_add_sin_sq u₁
  by_cases hβ : β = 0
  · subst hβ
    have hrel : (α * ν - γ * lam) * Real.sin u₁ = γ * μ := by
      linear_combination α * h₁ - (lam * Real.sin u₁ + μ) * h₂
    have hsin : (α * Real.sin u₁) ^ 2 = α ^ 2 - γ ^ 2 := by
      linear_combination α ^ 2 * hcs - (α * Real.cos u₁ - γ) * h₂
    have hmain := congr_arg (· ^ 2) (by linear_combination α * hrel :
      α * ((α * ν - γ * lam) * Real.sin u₁) = α * (γ * μ))
    rw [eccTrigPolyG_def]; linear_combination -hmain + (α * ν - γ * lam) ^ 2 * hsin
  · obtain ⟨e₁, e₂⟩ := eccCosEq_of_trigSystem h₁ h₂ hcs
    let p₁ := eccCosPoly1 α β γ; let p₂ := eccCosPoly2 α β γ lam μ ν
    have hr₁ : p₁.IsRoot (Real.cos u₁) := (eccCosPoly1_isRoot_iff α β γ _).mpr e₁
    have hr₂ : p₂.IsRoot (Real.cos u₁) := (eccCosPoly2_isRoot_iff α β γ lam μ ν _).mpr e₂
    have hlead : 0 < p₁.coeff 2 := by
      dsimp only [p₁]; rw [eccCosPoly1_def]; simp only [Polynomial.coeff_add,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      norm_num; positivity
    have hdeg₁ : p₁.natDegree = 2 := le_antisymm
      (by dsimp only [p₁]; rw [eccCosPoly1_def]; exact natDegree_quad_le _ _ _)
      (Polynomial.le_natDegree_of_ne_zero hlead.ne')
    have hdeg₂ : p₂.natDegree ≤ 2 := by
      dsimp only [p₂]; rw [eccCosPoly2_def]; exact natDegree_quad_le _ _ _
    have hnotcop : ¬ IsCoprime p₁ p₂ := fun ⟨a, b, hab⟩ ↦ by
      have hev := congr_arg (Polynomial.eval (Real.cos u₁)) hab
      simp [hr₁.eq_zero, hr₂.eq_zero] at hev
    have hres0 := Polynomial.resultant_eq_zero_iff.mpr
      ⟨Or.inl (fun h ↦ by simp [h] at hlead), hnotcop⟩
    have hres22 := Polynomial.resultant_add_right_deg p₁ p₂ p₁.natDegree p₂.natDegree
      (2 - p₂.natDegree) le_rfl
    rw [hres0, mul_zero, hdeg₁, show p₂.natDegree + (2 - p₂.natDegree) = 2 by omega,
      resultant_eccCosPoly_eq_det_sylvesterCurlyS,
      det_sylvesterCurlyS_eq_beta_sq_mul_eccTrigPolyG] at hres22
    exact (mul_eq_zero.mp hres22).resolve_left (pow_ne_zero 2 hβ)

/-- At every critical point `(u₁, u₂)` of `eccDistSq`, `eccTrigG o₁ o₂ u₂ = 0`. -/
theorem eccTrigG_eq_zero_of_hasDerivAt_eccDistSq {o₁ o₂ : KeplerOrbit}
    (ha₁ : 0 < o₁.a) (ha₂ : 0 < o₂.a) (he₁ : o₁.e ^ 2 ≤ 1) (he₂ : o₂.e ^ 2 ≤ 1)
    {u₁ u₂ : ℝ} (hd₁ : HasDerivAt (fun x ↦ eccDistSq o₁ o₂ x u₂) 0 u₁)
    (hd₂ : HasDerivAt (fun x ↦ eccDistSq o₁ o₂ u₁ x) 0 u₂) : eccTrigG o₁ o₂ u₂ = 0 :=
  have hs := (hasDerivAt_eccDistSq_zero_iff_eccTrigSystem ha₁ ha₂ he₁ he₂ u₁ u₂).mp ⟨hd₁, hd₂⟩
  eccTrigPolyG_eq_zero_of_trigSystem hs.1 hs.2

/-! ### Bivariate Polynomial Decomposition, Circle Reduction, and Univariate Resultant -/

private def HasBideg (p : (ℝ[X])[X]) (dy dx td : ℕ) : Prop :=
  ∀ k, p.coeff k ≠ 0 → k ≤ dy ∧ (p.coeff k).natDegree ≤ dx ∧ (p.coeff k).natDegree + k ≤ td
private lemma hasBideg_mono {p : (ℝ[X])[X]} {dy dx td dy' dx' td' : ℕ} (hp : HasBideg p dy dx td)
    (h1 : dy ≤ dy') (h2 : dx ≤ dx') (h3 : td ≤ td') : HasBideg p dy' dx' td' := fun k hk ↦
  let ⟨a, b, c⟩ := hp k hk; ⟨a.trans h1, b.trans h2, c.trans h3⟩
private lemma hasBideg_neg {p : (ℝ[X])[X]} {dy dx td : ℕ} (hp : HasBideg p dy dx td) :
    HasBideg (-p) dy dx td := fun k hk ↦ by
  rw [Polynomial.coeff_neg, neg_ne_zero] at hk
  simpa [Polynomial.coeff_neg, Polynomial.natDegree_neg] using hp k hk
private lemma hasBideg_add {p q : (ℝ[X])[X]} {dy₁ dx₁ td₁ dy₂ dx₂ td₂ : ℕ}
    (hp : HasBideg p dy₁ dx₁ td₁) (hq : HasBideg q dy₂ dx₂ td₂) :
    HasBideg (p + q) (max dy₁ dy₂) (max dx₁ dx₂) (max td₁ td₂) := fun k hk ↦ by
  rw [Polynomial.coeff_add] at hk ⊢
  by_cases hp0 : p.coeff k = 0 <;> by_cases hq0 : q.coeff k = 0
  · exact absurd (by simp [hp0, hq0]) hk
  · obtain ⟨_, _, _⟩ := hq k hq0; simp only [hp0, zero_add]; omega
  · obtain ⟨_, _, _⟩ := hp k hp0; simp only [hq0, add_zero]; omega
  · have := hp k hp0; have := hq k hq0
    have := Polynomial.natDegree_add_le (p.coeff k) (q.coeff k); omega
private lemma hasBideg_sub {p q : (ℝ[X])[X]} {dy₁ dx₁ td₁ dy₂ dx₂ td₂ : ℕ}
    (hp : HasBideg p dy₁ dx₁ td₁) (hq : HasBideg q dy₂ dx₂ td₂) :
    HasBideg (p - q) (max dy₁ dy₂) (max dx₁ dx₂) (max td₁ td₂) :=
  sub_eq_add_neg p q ▸ hasBideg_add hp (hasBideg_neg hq)
private lemma hasBideg_mul {p q : (ℝ[X])[X]} {dy₁ dx₁ td₁ dy₂ dx₂ td₂ : ℕ}
    (hp : HasBideg p dy₁ dx₁ td₁) (hq : HasBideg q dy₂ dx₂ td₂) :
    HasBideg (p * q) (dy₁ + dy₂) (dx₁ + dx₂) (td₁ + td₂) := fun k hk ↦ by
  rw [Polynomial.coeff_mul] at hk ⊢
  obtain ⟨ij, hij, hij_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hij_sum := Finset.mem_antidiagonal.mp hij
  have hp0 : p.coeff ij.1 ≠ 0 := fun h ↦ hij_ne (by simp [h])
  have hq0 : q.coeff ij.2 ≠ 0 := fun h ↦ hij_ne (by simp [h])
  have hsum (B : ℕ) (hB : ∀ ab ∈ Finset.antidiagonal k, p.coeff ab.1 ≠ 0 →
      q.coeff ab.2 ≠ 0 → (p.coeff ab.1).natDegree + (q.coeff ab.2).natDegree ≤ B) :
      (∑ ab ∈ Finset.antidiagonal k, p.coeff ab.1 * q.coeff ab.2).natDegree ≤ B :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun ab hab ↦ by
      by_cases ha : p.coeff ab.1 = 0; · simp [ha]
      by_cases hb : q.coeff ab.2 = 0; · simp [hb]
      exact Polynomial.natDegree_mul_le.trans (hB ab hab ha hb)
  have hk_td : k ≤ td₁ + td₂ := by have := (hp ij.1 hp0).2.2; have := (hq ij.2 hq0).2.2; omega
  have h1 := hsum (td₁ + td₂ - k) fun ab hab ha hb ↦ by
    have := Finset.mem_antidiagonal.mp hab
    have := (hp ab.1 ha).2.2; have := (hq ab.2 hb).2.2; omega
  exact ⟨by have := (hp ij.1 hp0).1; have := (hq ij.2 hq0).1; omega,
    hsum _ fun ab _ ha hb ↦ by have := (hp ab.1 ha).2.1; have := (hq ab.2 hb).2.1; omega,
    by omega⟩
private lemma hasBideg_pow {p : (ℝ[X])[X]} {dy dx td : ℕ}
    (hp : HasBideg p dy dx td) : ∀ m : ℕ, HasBideg (p ^ m) (m * dy) (m * dx) (m * td)
  | 0 => fun k hk ↦ by
      rw [pow_zero, Polynomial.coeff_one] at hk ⊢
      rcases eq_or_ne k 0 with rfl | h0; · simp
      exact absurd (by simp [h0]) hk
  | m + 1 => by
      rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
      exact hasBideg_mul (hasBideg_pow hp m) hp
private lemma hasBideg_C {a : ℝ[X]} {d : ℕ} (ha : a.natDegree ≤ d) :
    HasBideg (C a) 0 d d := fun k hk ↦ by
  rcases eq_or_ne k 0 with rfl | h0; · rw [Polynomial.coeff_C_zero]; exact ⟨le_rfl, ha, by omega⟩
  exact absurd (by simp [Polynomial.coeff_C, h0]) hk
private lemma hasBideg_C_mul_X {a : ℝ[X]} {d : ℕ} (ha : a.natDegree ≤ d) :
    HasBideg (C a * X) 1 d (d + 1) := fun k hk ↦ by
  rw [Polynomial.coeff_C_mul_X] at hk ⊢
  rcases eq_or_ne k 1 with rfl | h1; · simp only [↓reduceIte]; exact ⟨le_rfl, ha, by omega⟩
  exact absurd (by simp [h1]) hk
private lemma hasBideg_eccTrigPolyG {α β γ lam μ ν : (ℝ[X])[X]}
    (hα : HasBideg α 1 1 1) (hβ : HasBideg β 1 1 1) (hγ : HasBideg γ 1 1 2)
    (hlam : HasBideg lam 0 0 0) (hmu : HasBideg μ 1 1 1) (hnu : HasBideg ν 1 1 1) :
    HasBideg (eccTrigPolyG α β γ lam μ ν) 6 6 8 := by
  let a := @hasBideg_add; let s := @hasBideg_sub; let m := @hasBideg_mul
  let p := @hasBideg_pow; let n := @hasBideg_neg
  have h2 {q : (ℝ[X])[X]} {x y z} (hq : HasBideg q x y z) : HasBideg (2 * q) x y z := by
    simpa [two_mul] using a hq hq
  rw [eccTrigPolyG_def]
  exact hasBideg_mono (a (a (a (a (s (s (m (p hγ 4) (p hlam 2)) (m (p hβ 4) (p hmu 2)))
    (m (p hα 4) (p hnu 2))) (m (m (m (m (h2 hmu) hlam) hγ) hβ) (s (p hβ 2) (p hγ 2))))
    (m (m (m (m (h2 hmu) hnu) hα) hβ) (a (p hα 2) (p hβ 2))))
    (m (m (m (m (h2 hlam) hnu) hγ) hα) (s (p hα 2) (p hγ 2))))
    (m (a (a (n (p hlam 2)) (p hmu 2)) (p hnu 2))
      (a (a (m (n (p hα 2)) (p hβ 2)) (m (p hγ 2) (p hα 2))) (m (p hγ 2) (p hβ 2)))))
    (by omega) (by omega) (by omega)

/-- Bivariate polynomial `g(x, y)` in `(ℝ[X])[X]` for `eccTrigG` in `(cos u₂, sin u₂)`. -/
def eccBivarPolyG (o₁ o₂ : KeplerOrbit) : (ℝ[X])[X] :=
  let s₁ := Real.sqrt (1 - o₁.e ^ 2); let s₂ := Real.sqrt (1 - o₂.e ^ 2); let K := coeffK o₁ o₂
  let L := coeffL o₁ o₂; let M := coeffM o₁ o₂; let N := coeffN o₁ o₂
  eccTrigPolyG (C (C (o₁.a * s₂ * M) * X) - C (C (o₁.a * K)) * X)
    (C (C (o₁.a * s₁ * s₂ * N) * X) - C (C (o₁.a * s₁ * L)) * X)
    (C (C (o₂.a * o₂.e ^ 2) * X) * X - C (C (o₁.a * o₁.e * s₂ * M) * X) +
      C (C (o₁.a * o₁.e * K - o₂.a * o₂.e)) * X) (C (C (o₁.a * o₁.e ^ 2)))
    (C (C (o₂.a * s₁ * s₂ * N)) * X + C (C (o₂.a * s₁ * L) * X) - C (C (o₂.a * s₁ * o₂.e * L)))
    (C (C (o₂.a * o₂.e * K - o₁.a * o₁.e)) - C (C (o₂.a * s₂ * M)) * X - C (C (o₂.a * K) * X))
theorem eccBivarPolyG_def (o₁ o₂ : KeplerOrbit) : eccBivarPolyG o₁ o₂ =
    let s₁ := Real.sqrt (1 - o₁.e ^ 2); let s₂ := Real.sqrt (1 - o₂.e ^ 2); let K := coeffK o₁ o₂
    let L := coeffL o₁ o₂; let M := coeffM o₁ o₂; let N := coeffN o₁ o₂
    eccTrigPolyG (C (C (o₁.a * s₂ * M) * X) - C (C (o₁.a * K)) * X)
      (C (C (o₁.a * s₁ * s₂ * N) * X) - C (C (o₁.a * s₁ * L)) * X)
      (C (C (o₂.a * o₂.e ^ 2) * X) * X - C (C (o₁.a * o₁.e * s₂ * M) * X) +
        C (C (o₁.a * o₁.e * K - o₂.a * o₂.e)) * X) (C (C (o₁.a * o₁.e ^ 2)))
      (C (C (o₂.a * s₁ * s₂ * N)) * X + C (C (o₂.a * s₁ * L) * X) - C (C (o₂.a * s₁ * o₂.e * L)))
      (C (C (o₂.a * o₂.e * K - o₁.a * o₁.e)) - C (C (o₂.a * s₂ * M)) * X -
        C (C (o₂.a * K) * X)) := by rfl

private lemma hasBideg_eccBivarPolyG (o₁ o₂ : KeplerOrbit) :
    HasBideg (eccBivarPolyG o₁ o₂) 6 6 8 := by
  have hCX (r : ℝ) : (C r * X).natDegree ≤ 1 := by
    simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le r 1
  have hC (r : ℝ) : (C r).natDegree ≤ 0 := by simp
  rw [eccBivarPolyG_def]; dsimp only
  exact hasBideg_eccTrigPolyG
    (hasBideg_sub (hasBideg_C (hCX _)) (hasBideg_C_mul_X (hC _)))
    (hasBideg_sub (hasBideg_C (hCX _)) (hasBideg_C_mul_X (hC _)))
    (hasBideg_add (hasBideg_sub (hasBideg_C_mul_X (hCX _)) (hasBideg_C (hCX _)))
      (hasBideg_C_mul_X (hC _))) (hasBideg_C (hC _))
    (hasBideg_sub (hasBideg_add (hasBideg_C_mul_X (hC _)) (hasBideg_C (hCX _)))
      (hasBideg_C (hC _)))
    (hasBideg_sub (hasBideg_sub (hasBideg_C (hC _)) (hasBideg_C_mul_X (hC _)))
      (hasBideg_C (hCX _)))

/-- Coefficient polynomial `g₀(x)` of `y⁰` in `eccBivarPolyG`. -/
def eccBivarGCoeff0 (o₁ o₂ : KeplerOrbit) : ℝ[X] := (eccBivarPolyG o₁ o₂).coeff 0
/-- Coefficient polynomial `g₁(x)` of `y¹` in `eccBivarPolyG`. -/
def eccBivarGCoeff1 (o₁ o₂ : KeplerOrbit) : ℝ[X] := (eccBivarPolyG o₁ o₂).coeff 1
/-- Coefficient polynomial `g₂(x)` of `y²` in `eccBivarPolyG`. -/
def eccBivarGCoeff2 (o₁ o₂ : KeplerOrbit) : ℝ[X] := (eccBivarPolyG o₁ o₂).coeff 2
/-- Coefficient polynomial `g₃(x)` of `y³` in `eccBivarPolyG`. -/
def eccBivarGCoeff3 (o₁ o₂ : KeplerOrbit) : ℝ[X] := (eccBivarPolyG o₁ o₂).coeff 3
/-- Coefficient polynomial `g₄(x)` of `y⁴` in `eccBivarPolyG`. -/
def eccBivarGCoeff4 (o₁ o₂ : KeplerOrbit) : ℝ[X] := (eccBivarPolyG o₁ o₂).coeff 4
/-- Coefficient polynomial `g₅(x)` of `y⁵` in `eccBivarPolyG`. -/
def eccBivarGCoeff5 (o₁ o₂ : KeplerOrbit) : ℝ[X] := (eccBivarPolyG o₁ o₂).coeff 5
/-- Coefficient polynomial `g₆(x)` of `y⁶` in `eccBivarPolyG`. -/
def eccBivarGCoeff6 (o₁ o₂ : KeplerOrbit) : ℝ[X] := (eccBivarPolyG o₁ o₂).coeff 6
theorem eccBivarGCoeff0_def (o₁ o₂ : KeplerOrbit) :
    eccBivarGCoeff0 o₁ o₂ = (eccBivarPolyG o₁ o₂).coeff 0 := by rfl
theorem eccBivarGCoeff1_def (o₁ o₂ : KeplerOrbit) :
    eccBivarGCoeff1 o₁ o₂ = (eccBivarPolyG o₁ o₂).coeff 1 := by rfl
theorem eccBivarGCoeff2_def (o₁ o₂ : KeplerOrbit) :
    eccBivarGCoeff2 o₁ o₂ = (eccBivarPolyG o₁ o₂).coeff 2 := by rfl
theorem eccBivarGCoeff3_def (o₁ o₂ : KeplerOrbit) :
    eccBivarGCoeff3 o₁ o₂ = (eccBivarPolyG o₁ o₂).coeff 3 := by rfl
theorem eccBivarGCoeff4_def (o₁ o₂ : KeplerOrbit) :
    eccBivarGCoeff4 o₁ o₂ = (eccBivarPolyG o₁ o₂).coeff 4 := by rfl
theorem eccBivarGCoeff5_def (o₁ o₂ : KeplerOrbit) :
    eccBivarGCoeff5 o₁ o₂ = (eccBivarPolyG o₁ o₂).coeff 5 := by rfl
theorem eccBivarGCoeff6_def (o₁ o₂ : KeplerOrbit) :
    eccBivarGCoeff6 o₁ o₂ = (eccBivarPolyG o₁ o₂).coeff 6 := by rfl

/-- Degree in `y` of `eccBivarPolyG` is at most `6`. -/
theorem natDegree_eccBivarPolyG_le (o₁ o₂ : KeplerOrbit) : (eccBivarPolyG o₁ o₂).natDegree ≤ 6 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by_contra fun h ↦ by
    have := (hasBideg_eccBivarPolyG o₁ o₂ k h).1; omega
private lemma natDegree_eccBivarPolyG_coeff_le (o₁ o₂ : KeplerOrbit) (j : ℕ) :
    ((eccBivarPolyG o₁ o₂).coeff j).natDegree ≤ min 6 (8 - j) := by
  by_cases h0 : (eccBivarPolyG o₁ o₂).coeff j = 0; · simp [h0]
  have := (hasBideg_eccBivarPolyG o₁ o₂ j h0).2; omega

/-- Explicit degree bounds `(6, 6, 6, 5, 4, 3, 2)` for `g₀` through `g₆`. -/
theorem natDegree_eccBivarGCoeff_le (o₁ o₂ : KeplerOrbit) :
    (eccBivarGCoeff0 o₁ o₂).natDegree ≤ 6 ∧ (eccBivarGCoeff1 o₁ o₂).natDegree ≤ 6 ∧
      (eccBivarGCoeff2 o₁ o₂).natDegree ≤ 6 ∧ (eccBivarGCoeff3 o₁ o₂).natDegree ≤ 5 ∧
      (eccBivarGCoeff4 o₁ o₂).natDegree ≤ 4 ∧ (eccBivarGCoeff5 o₁ o₂).natDegree ≤ 3 ∧
      (eccBivarGCoeff6 o₁ o₂).natDegree ≤ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (natDegree_eccBivarPolyG_coeff_le o₁ o₂ _).trans (by omega)

/-- Total degree of `eccBivarPolyG` in `(x, y)` is at most `8`. -/
theorem eccBivarPolyG_totalDegree_le_eight (o₁ o₂ : KeplerOrbit) :
    (∀ j : ℕ, 6 < j → (eccBivarPolyG o₁ o₂).coeff j = 0) ∧
      (∀ j : Fin 7, ((eccBivarPolyG o₁ o₂).coeff (j : ℕ)).natDegree + (j : ℕ) ≤ 8) :=
  ⟨fun j hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_eccBivarPolyG_le o₁ o₂).trans_lt hj),
    fun j ↦ by have := natDegree_eccBivarPolyG_coeff_le o₁ o₂ j; omega⟩

/-- Bivariate expansion identity `∑ j=0^6 g_j(cos u₂) sin^j u₂ = eccTrigG o₁ o₂ u₂`. -/
theorem sum_eccBivarGCoeff_eval_eq_eccTrigG (o₁ o₂ : KeplerOrbit) (u₂ : ℝ) :
    (∑ j : Fin 7, ((eccBivarPolyG o₁ o₂).coeff (j : ℕ)).eval (Real.cos u₂) *
      Real.sin u₂ ^ (j : ℕ)) = eccTrigG o₁ o₂ u₂ := by
  let ev := Polynomial.eval₂RingHom (Polynomial.evalRingHom (Real.cos u₂)) (Real.sin u₂)
  have hsum : eccBivarPolyG o₁ o₂ =
      ∑ j : Fin 7, C ((eccBivarPolyG o₁ o₂).coeff (j : ℕ)) * X ^ (j : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ C ((eccBivarPolyG o₁ o₂).coeff j) * X ^ j)]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (eccBivarPolyG o₁ o₂)]
    refine Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (natDegree_eccBivarPolyG_le o₁ o₂))) fun k hk hkn ↦ ?_
    rw [Finset.mem_range] at hk hkn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  have hev : (∑ j : Fin 7, ((eccBivarPolyG o₁ o₂).coeff (j : ℕ)).eval (Real.cos u₂) *
      Real.sin u₂ ^ (j : ℕ)) = ev (eccBivarPolyG o₁ o₂) := by
    conv_rhs => rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [ev]
  have hmap (α β γ lam μ ν : (ℝ[X])[X]) : ev (eccTrigPolyG α β γ lam μ ν) =
      eccTrigPolyG (ev α) (ev β) (ev γ) (ev lam) (ev μ) (ev ν) := by
    simp only [eccTrigPolyG_def, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
  rw [hev, eccBivarPolyG_def]; dsimp only; rw [hmap, eccTrigG_def]
  have he (r : ℝ) : ev (C (C r)) = r := by simp [ev]
  have hex (r : ℝ) : ev (C (C r * X)) = r * Real.cos u₂ := by simp [ev]
  have hey (r : ℝ) : ev (C (C r) * X) = r * Real.sin u₂ := by simp [ev]
  have hexy (r : ℝ) : ev (C (C r * X) * X) = r * Real.cos u₂ * Real.sin u₂ := by simp [ev]
  simp only [sub_mul, map_add, map_sub, he, hex, hey, hexy, eccTrigAlpha_def, eccTrigBeta_def,
    eccTrigGamma_def, eccTrigLambda_def, eccTrigMu_def, eccTrigNu_def]; congr 1 <;> ring

/-- Reduced odd-`y` polynomial `a(x) = g₁ + (1 - x²) g₃ + (1 - x²)² g₅`. -/
def eccRedA (o₁ o₂ : KeplerOrbit) : ℝ[X] :=
  eccBivarGCoeff1 o₁ o₂ + (1 - X ^ 2) * eccBivarGCoeff3 o₁ o₂ +
    (1 - X ^ 2) ^ 2 * eccBivarGCoeff5 o₁ o₂
theorem eccRedA_def (o₁ o₂ : KeplerOrbit) : eccRedA o₁ o₂ = eccBivarGCoeff1 o₁ o₂ +
    (1 - X ^ 2) * eccBivarGCoeff3 o₁ o₂ + (1 - X ^ 2) ^ 2 * eccBivarGCoeff5 o₁ o₂ := by rfl

/-- Reduced even-`y` polynomial `b(x) = g₀ + (1-x²) g₂ + (1-x²)² g₄ + (1-x²)³ g₆`. -/
def eccRedB (o₁ o₂ : KeplerOrbit) : ℝ[X] :=
  eccBivarGCoeff0 o₁ o₂ + (1 - X ^ 2) * eccBivarGCoeff2 o₁ o₂ +
    (1 - X ^ 2) ^ 2 * eccBivarGCoeff4 o₁ o₂ + (1 - X ^ 2) ^ 3 * eccBivarGCoeff6 o₁ o₂
theorem eccRedB_def (o₁ o₂ : KeplerOrbit) : eccRedB o₁ o₂ =
    eccBivarGCoeff0 o₁ o₂ + (1 - X ^ 2) * eccBivarGCoeff2 o₁ o₂ +
      (1 - X ^ 2) ^ 2 * eccBivarGCoeff4 o₁ o₂ + (1 - X ^ 2) ^ 3 * eccBivarGCoeff6 o₁ o₂ := by rfl

/-- Alternative grouping `a(x) = a₀ + x² a₂ + x⁴ a₄` (`kepdist_new.tex:911-920`). -/
theorem eccRedA_eq_even_power_grouping (o₁ o₂ : KeplerOrbit) : eccRedA o₁ o₂ =
    (eccBivarGCoeff1 o₁ o₂ + eccBivarGCoeff3 o₁ o₂ + eccBivarGCoeff5 o₁ o₂) +
      X ^ 2 * (-eccBivarGCoeff3 o₁ o₂ - 2 * eccBivarGCoeff5 o₁ o₂) +
      X ^ 4 * eccBivarGCoeff5 o₁ o₂ := by rw [eccRedA_def]; ring

/-- Alternative grouping `b(x) = b₀ + x² b₂ + x⁴ b₄ + x⁶ b₆` (`kepdist_new.tex:912-920`). -/
theorem eccRedB_eq_even_power_grouping (o₁ o₂ : KeplerOrbit) : eccRedB o₁ o₂ =
    (eccBivarGCoeff0 o₁ o₂ + eccBivarGCoeff2 o₁ o₂ + eccBivarGCoeff4 o₁ o₂ +
        eccBivarGCoeff6 o₁ o₂) +
      X ^ 2 * (-eccBivarGCoeff2 o₁ o₂ - 2 * eccBivarGCoeff4 o₁ o₂ - 3 * eccBivarGCoeff6 o₁ o₂) +
      X ^ 4 * (eccBivarGCoeff4 o₁ o₂ + 3 * eccBivarGCoeff6 o₁ o₂) +
      X ^ 6 * (-eccBivarGCoeff6 o₁ o₂) := by rw [eccRedB_def]; ring

private lemma natDegree_one_sub_sq_mul {q : ℝ[X]} {d : ℕ} (k : ℕ) (hq : q.natDegree ≤ d) :
    ((1 - X ^ 2) ^ k * q).natDegree ≤ 2 * k + d := by
  have h2 : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hk : ((1 - X ^ 2 : ℝ[X]) ^ k).natDegree ≤ 2 * k :=
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left k h2).trans (by rw [mul_comm]))
  exact Polynomial.natDegree_mul_le.trans (by omega)

/-- Degree bound `(eccRedA o₁ o₂).natDegree ≤ 7`. -/
theorem natDegree_eccRedA_le (o₁ o₂ : KeplerOrbit) : (eccRedA o₁ o₂).natDegree ≤ 7 := by
  obtain ⟨_, h1, _, h3, _, h5, _⟩ := natDegree_eccBivarGCoeff_le o₁ o₂
  have hp1 : ((1 - X ^ 2) * eccBivarGCoeff3 o₁ o₂).natDegree ≤ 7 := by
    simpa only [pow_one] using natDegree_one_sub_sq_mul 1 h3
  have hp2 := natDegree_one_sub_sq_mul 2 h5; rw [eccRedA_def]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_add_le _ _).trans (max_le (by omega) hp1)) (by omega))

/-- Degree bound `(eccRedB o₁ o₂).natDegree ≤ 8`. -/
theorem natDegree_eccRedB_le (o₁ o₂ : KeplerOrbit) : (eccRedB o₁ o₂).natDegree ≤ 8 := by
  obtain ⟨h0, _, h2, _, h4, _, h6⟩ := natDegree_eccBivarGCoeff_le o₁ o₂
  have hp1 : ((1 - X ^ 2) * eccBivarGCoeff2 o₁ o₂).natDegree ≤ 8 := by
    simpa only [pow_one] using natDegree_one_sub_sq_mul 1 h2
  have hp2 := natDegree_one_sub_sq_mul 2 h4; have hp3 := natDegree_one_sub_sq_mul 3 h6
  rw [eccRedB_def]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le (by omega) hp1)) (by omega)))
    (by omega))

/-- Reduction modulo `x² + y² = 1`: `∑ j=0^6 g_j(x) y^j = a(x) y + b(x)`. -/
theorem sum_eccBivarGCoeff_eval_eq_red (o₁ o₂ : KeplerOrbit) {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    (∑ j : Fin 7, ((eccBivarPolyG o₁ o₂).coeff (j : ℕ)).eval x * y ^ (j : ℕ)) =
      (eccRedA o₁ o₂).eval x * y + (eccRedB o₁ o₂).eval x := by
  have hy2 : y ^ 2 = 1 - x ^ 2 := by linarith
  rw [Fin.sum_univ_seven]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one,
    pow_one, show (3 : Fin 7).val = 3 by rfl, show (4 : Fin 7).val = 4 by rfl,
    show (5 : Fin 7).val = 5 by rfl, show (6 : Fin 7).val = 6 by rfl]
  rw [← eccBivarGCoeff0_def, ← eccBivarGCoeff1_def, ← eccBivarGCoeff2_def, ← eccBivarGCoeff3_def,
    ← eccBivarGCoeff4_def, ← eccBivarGCoeff5_def, ← eccBivarGCoeff6_def, eccRedA_def, eccRedB_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [show y ^ 3 = y ^ 2 * y by ring, show y ^ 4 = (y ^ 2) ^ 2 by ring,
    show y ^ 5 = (y ^ 2) ^ 2 * y by ring, show y ^ 6 = (y ^ 2) ^ 3 by ring, hy2]; ring

/-- Univariate degree-16 resultant polynomial `u(x) = a(x)² (x² - 1) + b(x)²`. -/
def eccUnivPolyU (o₁ o₂ : KeplerOrbit) : ℝ[X] :=
  eccRedA o₁ o₂ ^ 2 * (X ^ 2 - 1) + eccRedB o₁ o₂ ^ 2
theorem eccUnivPolyU_def (o₁ o₂ : KeplerOrbit) :
    eccUnivPolyU o₁ o₂ = eccRedA o₁ o₂ ^ 2 * (X ^ 2 - 1) + eccRedB o₁ o₂ ^ 2 := by rfl

/-- Degree bound `(eccUnivPolyU o₁ o₂).natDegree ≤ 16`. -/
theorem natDegree_eccUnivPolyU_le (o₁ o₂ : KeplerOrbit) :
    (eccUnivPolyU o₁ o₂).natDegree ≤ 16 := by
  have hA2 : (eccRedA o₁ o₂ ^ 2).natDegree ≤ 14 :=
    Polynomial.natDegree_pow_le.trans (by have := natDegree_eccRedA_le o₁ o₂; omega)
  have hB2 : (eccRedB o₁ o₂ ^ 2).natDegree ≤ 16 :=
    Polynomial.natDegree_pow_le.trans (by have := natDegree_eccRedB_le o₁ o₂; omega)
  have hX2 : (X ^ 2 - 1 : ℝ[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  rw [eccUnivPolyU_def]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (Polynomial.natDegree_mul_le.trans (by omega)) hB2)

/-- The `3 × 3` Sylvester matrix eliminating `y` between `a(x) y + b(x)` and `y² + (x² - 1)`. -/
def eccUnivSylvesterMatrix (o₁ o₂ : KeplerOrbit) : Matrix (Fin 3) (Fin 3) ℝ[X] :=
  !![eccRedA o₁ o₂, 0, 1; eccRedB o₁ o₂, eccRedA o₁ o₂, 0; 0, eccRedB o₁ o₂, X ^ 2 - 1]
theorem eccUnivSylvesterMatrix_def (o₁ o₂ : KeplerOrbit) : eccUnivSylvesterMatrix o₁ o₂ =
    !![eccRedA o₁ o₂, 0, 1; eccRedB o₁ o₂, eccRedA o₁ o₂, 0; 0, eccRedB o₁ o₂, X ^ 2 - 1] :=
  by rfl

/-- Determinant identity `(eccUnivSylvesterMatrix o₁ o₂).det = eccUnivPolyU o₁ o₂`. -/
theorem det_eccUnivSylvesterMatrix (o₁ o₂ : KeplerOrbit) :
    (eccUnivSylvesterMatrix o₁ o₂).det = eccUnivPolyU o₁ o₂ := by
  rw [eccUnivSylvesterMatrix_def, Matrix.det_fin_three, eccUnivPolyU_def]; simp; ring

/-- Equality with `Polynomial.resultant` of `a(x) y + b(x)` and `y² + (x² - 1)` in `(ℝ[X])[X]`. -/
theorem resultant_eccRed_eq_eccUnivPolyU (o₁ o₂ : KeplerOrbit) :
    Polynomial.resultant (C (eccRedA o₁ o₂) * X + C (eccRedB o₁ o₂))
      (X ^ 2 + C (X ^ 2 - 1)) 1 2 = eccUnivPolyU o₁ o₂ := by
  rw [Polynomial.resultant, Matrix.det_fin_three, eccUnivPolyU_def]
  simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases, Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]; norm_num; ring

/-- Critical-point root theorem: at every critical point `(u₁, u₂)` of `eccDistSq`,
`|cos u₂| ≤ 1` and `cos u₂` is a root of `eccUnivPolyU o₁ o₂`. -/
theorem abs_cos_le_one_and_eccUnivPolyU_isRoot_of_hasDerivAt_eccDistSq
    {o₁ o₂ : KeplerOrbit} (ha₁ : 0 < o₁.a) (ha₂ : 0 < o₂.a)
    (he₁ : o₁.e ^ 2 ≤ 1) (he₂ : o₂.e ^ 2 ≤ 1) {u₁ u₂ : ℝ}
    (hd₁ : HasDerivAt (fun x ↦ eccDistSq o₁ o₂ x u₂) 0 u₁)
    (hd₂ : HasDerivAt (fun x ↦ eccDistSq o₁ o₂ u₁ x) 0 u₂) :
    |Real.cos u₂| ≤ 1 ∧ (eccUnivPolyU o₁ o₂).IsRoot (Real.cos u₂) := by
  refine ⟨Real.abs_cos_le_one u₂, ?_⟩
  have hlin : (eccRedA o₁ o₂).eval (Real.cos u₂) * Real.sin u₂ +
      (eccRedB o₁ o₂).eval (Real.cos u₂) = 0 := by
    rw [← sum_eccBivarGCoeff_eval_eq_red o₁ o₂ (Real.cos_sq_add_sin_sq u₂),
      sum_eccBivarGCoeff_eval_eq_eccTrigG,
      eccTrigG_eq_zero_of_hasDerivAt_eccDistSq ha₁ ha₂ he₁ he₂ hd₁ hd₂]
  rw [Polynomial.IsRoot, eccUnivPolyU_def]; simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  linear_combination ((eccRedB o₁ o₂).eval (Real.cos u₂) -
      (eccRedA o₁ o₂).eval (Real.cos u₂) * Real.sin u₂) * hlin +
    (eccRedA o₁ o₂).eval (Real.cos u₂) ^ 2 * Real.cos_sq_add_sin_sq u₂

/-! ### Section 4.1 Chebyshev Expansion and Colleague Matrix Rootfinding -/

/-- Chebyshev expansion coefficients `c = (D * \tilde{A}⁻ᵀ) *ᵥ P` of `eccUnivPolyU o₁ o₂`. -/
def eccUnivChebyshevCoeff (o₁ o₂ : KeplerOrbit) (n : ℕ) : Fin (n + 1) → ℝ :=
  SpectralChebyshev.monomialToChebyshevCoeff ℝ n (fun j ↦ (eccUnivPolyU o₁ o₂).coeff (j : ℕ))
theorem eccUnivChebyshevCoeff_def (o₁ o₂ : KeplerOrbit) (n : ℕ) : eccUnivChebyshevCoeff o₁ o₂ n =
    SpectralChebyshev.monomialToChebyshevCoeff ℝ n
      (fun j ↦ (eccUnivPolyU o₁ o₂).coeff (j : ℕ)) := by rfl

/-- Exact Chebyshev expansion of `eccUnivPolyU o₁ o₂` whenever `natDegree ≤ n`. -/
theorem eccUnivPolyU_eq_sum_chebyshevT {o₁ o₂ : KeplerOrbit} {n : ℕ}
    (hdeg : (eccUnivPolyU o₁ o₂).natDegree ≤ n) : eccUnivPolyU o₁ o₂ =
      ∑ j : Fin (n + 1), C (eccUnivChebyshevCoeff o₁ o₂ n j) *
        Polynomial.Chebyshev.T ℝ (j : ℕ) := by
  have hmon : eccUnivPolyU o₁ o₂ =
      ∑ j : Fin (n + 1), C ((eccUnivPolyU o₁ o₂).coeff (j : ℕ)) * X ^ (j : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ C ((eccUnivPolyU o₁ o₂).coeff j) * X ^ j)]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (eccUnivPolyU o₁ o₂)]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun k hk hkn ↦ ?_
    rw [Finset.mem_range] at hk hkn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  rw [hmon, eccUnivChebyshevCoeff_def]
  exact (SpectralChebyshev.sum_monomialToChebyshevCoeff_mul_chebyshevT n _).symm

/-- Root-spectrum-eigenvalue equivalence for `eccUnivPolyU o₁ o₂` and
`SpectralChebyshev.colleagueMatrixReal n (eccUnivChebyshevCoeff o₁ o₂ n)`. -/
theorem eccUnivPolyU_isRoot_iff_colleagueMatrixReal {o₁ o₂ : KeplerOrbit} {n : ℕ}
    (hn : 2 ≤ n) (hdeg : (eccUnivPolyU o₁ o₂).natDegree ≤ n)
    (hc : eccUnivChebyshevCoeff o₁ o₂ n ⟨n, Nat.lt_succ_self n⟩ ≠ 0) (r : ℝ) :
    ((eccUnivPolyU o₁ o₂).IsRoot r ↔ r ∈ spectrum ℝ
          (SpectralChebyshev.colleagueMatrixReal n (eccUnivChebyshevCoeff o₁ o₂ n))) ∧
      (r ∈ spectrum ℝ (SpectralChebyshev.colleagueMatrixReal n (eccUnivChebyshevCoeff o₁ o₂ n)) ↔
        ∃ v : Fin n → ℝ, v ≠ 0 ∧ SpectralChebyshev.colleagueMatrixReal n
          (eccUnivChebyshevCoeff o₁ o₂ n) *ᵥ v = r • v) := by
  let c := eccUnivChebyshevCoeff o₁ o₂ n
  have hspec : (eccUnivPolyU o₁ o₂).IsRoot r ↔
      r ∈ spectrum ℝ (SpectralChebyshev.colleagueMatrixReal n c) := by
    rw [eccUnivPolyU_eq_sum_chebyshevT hdeg, SpectralChebyshev.colleagueMatrixReal_def]
    exact (SpectralChebyshev.mem_spectrum_colleagueMatrix_iff_isRoot hn
      (Real.sq_sqrt (by norm_num)) c hc r).symm
  have heig : (eccUnivPolyU o₁ o₂).IsRoot r ↔
      ∃ v : Fin n → ℝ, v ≠ 0 ∧ SpectralChebyshev.colleagueMatrixReal n c *ᵥ v = r • v := by
    rw [eccUnivPolyU_eq_sum_chebyshevT hdeg]
    exact SpectralChebyshev.isRoot_sum_chebyshevT_iff_isEigenvalue_colleagueMatrixReal hn c hc r
  exact ⟨hspec, hspec.symm.trans heig⟩

/-- Every critical point `(u₁, u₂)` of `eccDistSq` yields `|cos u₂| ≤ 1` and an eigenvalue
(and nonzero eigenvector) `cos u₂` of `SpectralChebyshev.colleagueMatrixReal`. -/
theorem cos_mem_spectrum_and_isEigenvalue_of_hasDerivAt_eccDistSq
    {o₁ o₂ : KeplerOrbit} (ha₁ : 0 < o₁.a) (ha₂ : 0 < o₂.a)
    (he₁ : o₁.e ^ 2 ≤ 1) (he₂ : o₂.e ^ 2 ≤ 1) {u₁ u₂ : ℝ}
    (hd₁ : HasDerivAt (fun x ↦ eccDistSq o₁ o₂ x u₂) 0 u₁)
    (hd₂ : HasDerivAt (fun x ↦ eccDistSq o₁ o₂ u₁ x) 0 u₂)
    {n : ℕ} (hn : 2 ≤ n) (hdeg : (eccUnivPolyU o₁ o₂).natDegree ≤ n)
    (hc : eccUnivChebyshevCoeff o₁ o₂ n ⟨n, Nat.lt_succ_self n⟩ ≠ 0) :
    |Real.cos u₂| ≤ 1 ∧ Real.cos u₂ ∈
        spectrum ℝ (SpectralChebyshev.colleagueMatrixReal n (eccUnivChebyshevCoeff o₁ o₂ n)) ∧
      ∃ v : Fin n → ℝ, v ≠ 0 ∧ SpectralChebyshev.colleagueMatrixReal n
        (eccUnivChebyshevCoeff o₁ o₂ n) *ᵥ v = Real.cos u₂ • v := by
  obtain ⟨habs, hroot⟩ :=
    abs_cos_le_one_and_eccUnivPolyU_isRoot_of_hasDerivAt_eccDistSq ha₁ ha₂ he₁ he₂ hd₁ hd₂
  obtain ⟨hspec, heig⟩ := eccUnivPolyU_isRoot_iff_colleagueMatrixReal hn hdeg hc (Real.cos u₂)
  exact ⟨habs, hspec.mp hroot, heig.mp (hspec.mp hroot)⟩

end Papers.arxiv_2305_13900
