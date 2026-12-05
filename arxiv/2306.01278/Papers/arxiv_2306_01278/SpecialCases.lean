module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brodie A. J. Lawson, Kevin Burrage,
Kerrie Mengersen, and Rodrigo Weber dos Santos, "The Fisher Geometry and Geodesics of the
Multivariate Normals, without Differential Geometry", arXiv:2306.01278 (v1),
https://arxiv.org/abs/2306.01278v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2306_01278.ScalarGeodesics

import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# Closed-Form Special Cases, Eigenspace Alignment, and Errata Counterexamples for MVN Geodesics

This module formalizes the closed-form geodesic families of Section 2.3 (Tables 1–2) and
Supplementary Section S.1 of Lawson, Burrage, Mengersen, and dos Santos (`arXiv:2306.01278v1`):
univariate, equal-mean, equal-variance, and axis-aligned closed forms; general eigenspace-aligned
straight-line geodesics; and genuine `Fin 2` counterexamples to two misprinted formulas in
Table 2 Row 4 and Supplementary Section S.1. All theorems are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Univariate (Row 1): `mvnUnivariateVelocity`, `mvnUnivariateDist`,
  `mvnOriginCanonicalGeodesic_mvnUnivariateVelocity`, `mvnOriginGeodesic_mvnUnivariateVelocity`,
  `mvnOriginGeodesicDist_mvnUnivariateVelocity`.
- Equal means (Row 2): `mvnEqualMeanVelocity`, `mvnOriginGeodesic_mvnEqualMeanVelocity`,
  `mvnOriginGeodesic_mvnEqualMeanVelocity_one`, `mvnOriginGeodesicDist_mvnEqualMeanVelocity`.
- Equal variances (Row 3): `mvnEqualVarVelocity`, `mvnOriginGeodesic_mvnEqualVarVelocity_one`,
  `mvnOriginGeodesic_fst_mem_span_mvnEqualVarVelocity`,
  `mvnOriginGeodesicDist_mvnEqualVarVelocity`.
- Axis-aligned (Row 4) & errata: `mvnAxisAlignedVelocity`,
  `mvnOriginGeodesic_snd_diag_off_axis`, `mvnOriginGeodesic_mvnAxisAlignedVelocity_one`,
  `mvnOriginGeodesicDist_mvnAxisAlignedVelocity`,
  `exists_counterexample_table2_row4_axisAlignedDist`,
  `exists_counterexample_supp_axisAligned_sign`.
- Eigenspace-aligned unification: `mvnEigenspaceAlignedVelocity`,
  `mvnOriginGeodesic_mvnEigenspaceAlignedVelocity_one`, `exists_eigenspaceAligned_geodesic`,
  `exists_eigenspaceAligned_geodesicFrom`.

## Source correspondence

- `MVNgeodesics.tex` (`arXiv:2306.01278v1`):
  lines 279–284 (eigenspace alignment), `\label{tab:known_geodesics}` (lines 285–301),
  `\label{tab:known_distances}` (lines 303–318), lines 320–337,
  and Supplementary Section S.1 (lines 642–765).

## Formalization Notes

- Table 2 Row 4 (`MVNgeodesics.tex`, line 312) writes `D_{kk}`
  instead of `Δ_t = D_{kk}⁻¹` inside `arcosh`. On `Fin 2` with `d = ![2, 1]`, `k = 0`, `δ_t = 1`,
  this yields `√((1/2) arcosh²(105/64))` instead of `√((1/2) arcosh²(21/4))`
  (`exists_counterexample_table2_row4_axisAlignedDist`).
- Supplementary Section S.1 (`MVNgeodesics.tex`, line 762) prints
  `- ∑_{j ≠ k} log D_{jj} e_j e_jᵀ` instead of `+ ∑_{j ≠ k} log D_{jj} e_j e_jᵀ`. On `Fin 2`
  with `d = ![1, 2]`, `k = 0`, `δ_t = 0`, the minus sign hits `diag(1, 1/2)` instead of
  `diag(1, 2)` (`exists_counterexample_supp_axisAligned_sign`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open NormedSpace MeasureTheory Filter
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace Topology

/-! ### Private matrix linear-action and CFC symmetry helpers -/

section PrivateHelpers

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma isSymm_cfc_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (A : Matrix ι ι ℝ) : (cfc f A).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (IsSelfAdjoint.cfc (f := f) (a := A)).isHermitian

end PrivateHelpers

/-! ### 1. Table 1 & Table 2 Row 1 — Univariate Closed Form -/

section UnivariateClosedForm

/-- Closed-form initial velocity `(x, B)` for a univariate MVN target
`(μ_t, Σ_t) = (δ_t / Δ_t, 1 / Δ_t)`. -/
def mvnUnivariateVelocity {ι : Type*} (δ_t Δ_t : ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (WithLp.toLp 2 (fun _ : ι ↦ 2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t),
    Matrix.of (fun _ _ : ι ↦ (mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t) * mvnAxisG δ_t Δ_t))

/-- Defining formula for `mvnUnivariateVelocity`. -/
theorem mvnUnivariateVelocity_def {ι : Type*} (δ_t Δ_t : ℝ) :
    mvnUnivariateVelocity (ι := ι) δ_t Δ_t =
      (WithLp.toLp 2 (fun _ : ι ↦ 2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t),
        Matrix.of (fun _ _ : ι ↦
          (mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t) * mvnAxisG δ_t Δ_t)) := by rfl

@[simp, grind =]
theorem mvnUnivariateVelocity_fst_apply {ι : Type*} (δ_t Δ_t : ℝ) (i : ι) :
    (mvnUnivariateVelocity (ι := ι) δ_t Δ_t).1 i =
      2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t := by rfl

@[simp, grind =]
theorem mvnUnivariateVelocity_snd_apply {ι : Type*} (δ_t Δ_t : ℝ) (i j : ι) :
    (mvnUnivariateVelocity (ι := ι) δ_t Δ_t).2 i j =
      (mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t) * mvnAxisG δ_t Δ_t := by rfl

/-- Symmetry of `(mvnUnivariateVelocity δ_t Δ_t).2`. -/
theorem isSymm_mvnUnivariateVelocity_snd {ι : Type*} (δ_t Δ_t : ℝ) :
    (mvnUnivariateVelocity (ι := ι) δ_t Δ_t).2.IsSymm := by ext i j; rfl

/-- Closed-form univariate Fisher–Rao distance formula. -/
def mvnUnivariateDist (δ_t Δ_t : ℝ) : ℝ :=
  (1 / Real.sqrt 2) *
    Real.arcosh (1 + ((δ_t ^ 2 - 2 * Δ_t ^ 2 + 2 * Δ_t) ^ 2 + 8 * δ_t ^ 2 * Δ_t ^ 2) /
      (8 * Δ_t ^ 3))

/-- Defining formula for `mvnUnivariateDist`. -/
theorem mvnUnivariateDist_def (δ_t Δ_t : ℝ) :
    mvnUnivariateDist δ_t Δ_t =
      (1 / Real.sqrt 2) *
        Real.arcosh (1 + ((δ_t ^ 2 - 2 * Δ_t ^ 2 + 2 * Δ_t) ^ 2 + 8 * δ_t ^ 2 * Δ_t ^ 2) /
          (8 * Δ_t ^ 3)) := by rfl

/-- Identification of `mvnUnivariateDist δ_t Δ_t` with `(1 / √2) * mvnAxisG δ_t Δ_t`. -/
theorem mvnUnivariateDist_eq_inv_sqrt_two_mul_mvnAxisG (δ_t Δ_t : ℝ) :
    mvnUnivariateDist δ_t Δ_t = (1 / Real.sqrt 2) * mvnAxisG δ_t Δ_t := by
  rw [mvnUnivariateDist_def, mvnAxisG_def, mvnAxisGamma_sq, mvnAxisAlpha_def]

/-- **Univariate canonical endpoint verification**: in any 1-dimensional index type
`[Unique ι]`, `mvnOriginCanonicalGeodesic 1` hits `(δ_t, Δ_t)` for `0 < Δ_t`. -/
theorem mvnOriginCanonicalGeodesic_mvnUnivariateVelocity {ι : Type*} [Unique ι]
    (δ_t : ℝ) {Δ_t : ℝ} (hΔ : 0 < Δ_t) :
    let v := mvnUnivariateVelocity (ι := ι) δ_t Δ_t
    mvnOriginCanonicalGeodesic 1 v.1 v.2 =
      (WithLp.toLp 2 (fun _ : ι ↦ δ_t), Matrix.of (fun _ _ : ι ↦ Δ_t)) := by
  intro v
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))
  have hu : ‖u‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [u]
  have hP : mvnOuter u u = (1 : Matrix ι ι ℝ) := by
    ext i j; rw [Unique.eq_default i, Unique.eq_default j]; simp [u]
  let x₁ := 2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t
  let b₁ := (mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t) * mvnAxisG δ_t Δ_t
  have hv₁ : v.1 = x₁ • u := by ext i; simp [v, x₁, u]
  have hv₂ : v.2 = b₁ • mvnOuter u u + 0 := by
    rw [hP, add_zero]; ext i j; rw [Unique.eq_default i, Unique.eq_default j]; simp [v, b₁]
  have hsplit := (mvnOriginGeodesic_rankOne_split hu x₁ b₁ Matrix.isSymm_zero
    (Matrix.zero_mul _) (Matrix.mul_zero _) 1).1
  have hu1 := mvnOriginCanonicalGeodesic_unit_one δ_t hΔ; dsimp only at hsplit hu1
  rw [hv₁, hv₂, hsplit, hu1]; simp only [Matrix.of_apply]
  refine Prod.ext (by ext i; simp [u]) ?_
  ext i j; rw [Unique.eq_default i, Unique.eq_default j]; simp [hP]

/-- **Univariate mean-covariance endpoint verification**: in `[Unique ι]`,
`mvnOriginGeodesic 1` with `mvnUnivariateVelocity δ_t Δ_t` hits `(δ_t / Δ_t, 1 / Δ_t)`. -/
theorem mvnOriginGeodesic_mvnUnivariateVelocity {ι : Type*} [Unique ι]
    (δ_t : ℝ) {Δ_t : ℝ} (hΔ : 0 < Δ_t) :
    let v := mvnUnivariateVelocity (ι := ι) δ_t Δ_t
    mvnOriginGeodesic 1 v.1 v.2 =
      (WithLp.toLp 2 (fun _ : ι ↦ δ_t / Δ_t), Matrix.of (fun _ _ : ι ↦ 1 / Δ_t)) := by
  intro v
  have hcan := mvnOriginCanonicalGeodesic_mvnUnivariateVelocity (ι := ι) δ_t hΔ
  dsimp only at hcan ⊢
  have hinv : (Matrix.of (fun _ _ : ι ↦ Δ_t))⁻¹ = Matrix.of (fun _ _ : ι ↦ Δ_t⁻¹) := by
    apply Matrix.inv_eq_right_inv; ext i j
    rw [Unique.eq_default i, Unique.eq_default j]
    simp [Matrix.mul_apply, mul_inv_cancel₀ hΔ.ne']
  rw [mvnOriginGeodesic_def, hcan, mvnFromCanonicalCoord_def, hinv]
  refine Prod.ext ?_ (by ext i j; simp [one_div])
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, div_eq_mul_inv, mul_comm]

/-- **Univariate Fisher–Rao distance verification**. -/
theorem mvnOriginGeodesicDist_mvnUnivariateVelocity {ι : Type*} [Unique ι]
    (δ_t : ℝ) {Δ_t : ℝ} (hΔ : 0 < Δ_t) :
    let v := mvnUnivariateVelocity (ι := ι) δ_t Δ_t
    mvnOriginGeodesicDist v.1 v.2 =
      (1 / Real.sqrt 2) *
        Real.arcosh (1 + ((δ_t ^ 2 - 2 * Δ_t ^ 2 + 2 * Δ_t) ^ 2 + 8 * δ_t ^ 2 * Δ_t ^ 2) /
          (8 * Δ_t ^ 3)) := by
  intro v
  have htr : (v.2 * v.2).trace =
      ((mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t) * mvnAxisG δ_t Δ_t) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_unique]
    dsimp [v]; simp [sq]
  have hinn : ⟪v.1, v.1⟫ = (2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t) ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_unique]
    dsimp [v]; simp [sq]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let b₁ := (mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t) * mvnAxisG δ_t Δ_t
  let x₁ := 2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t
  have hsum : (1 / 2 : ℝ) * (v.2 * v.2).trace + ⟪v.1, v.1⟫ =
      ((1 / Real.sqrt 2) * mvnAxisG δ_t Δ_t) ^ 2 := by
    rw [htr, hinn]
    calc (1 / 2 : ℝ) * b₁ ^ 2 + x₁ ^ 2 = (1 / 2 : ℝ) * (b₁ ^ 2 + 2 * x₁ ^ 2) := by ring
      _ = (1 / 2 : ℝ) * (mvnAxisG δ_t Δ_t) ^ 2 := by rw [mvnAxis_speed_sq δ_t hΔ]
      _ = ((1 / Real.sqrt 2) * mvnAxisG δ_t Δ_t) ^ 2 := by rw [mul_pow, div_pow, one_pow, h2]
  rw [mvnOriginGeodesicDist_def, hsum, Real.sqrt_sq (mul_nonneg (by positivity)
    (mvnAxisG_nonneg δ_t hΔ)), ← mvnUnivariateDist_eq_inv_sqrt_two_mul_mvnAxisG,
    mvnUnivariateDist_def]

end UnivariateClosedForm

/-! ### 2. Table 1 & Table 2 Row 2 — Equal Means (`μ_t = 0`) -/

section EqualMeans

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Initial velocity `(0, cfc Real.log S_t)` for equal means (`μ_t = 0`). -/
def mvnEqualMeanVelocity (S_t : Matrix ι ι ℝ) : EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (0, cfc Real.log S_t)

/-- Defining formula for `mvnEqualMeanVelocity`. -/
theorem mvnEqualMeanVelocity_def (S_t : Matrix ι ι ℝ) :
    mvnEqualMeanVelocity S_t = (0, cfc Real.log S_t) := by rfl

@[simp, grind =] theorem mvnEqualMeanVelocity_fst (S_t : Matrix ι ι ℝ) :
    (mvnEqualMeanVelocity S_t).1 = 0 := by rfl

@[simp, grind =] theorem mvnEqualMeanVelocity_snd (S_t : Matrix ι ι ℝ) :
    (mvnEqualMeanVelocity S_t).2 = cfc Real.log S_t := by rfl

/-- Symmetry of `(mvnEqualMeanVelocity S_t).2 = cfc Real.log S_t`. -/
theorem isSymm_mvnEqualMeanVelocity_snd (S_t : Matrix ι ι ℝ) :
    (mvnEqualMeanVelocity S_t).2.IsSymm := isSymm_cfc_real Real.log S_t

/-- **Equal-means trajectory**: for positive-definite `S_t`,
`mvnOriginGeodesic t 0 (cfc Real.log S_t) = (0, S_t ^ t)` for all `t : ℝ`. -/
theorem mvnOriginGeodesic_mvnEqualMeanVelocity {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (t : ℝ) :
    mvnOriginGeodesic t 0 (cfc Real.log S_t) = (0, S_t ^ t) := by
  rw [mvnOriginGeodesic_zero_fst, ← hS_t.rpow_eq_exp_smul_cfc_log t]

/-- **Equal-means endpoint verification**:
`mvnOriginGeodesic 1 0 (cfc Real.log S_t) = (0, S_t)`. -/
theorem mvnOriginGeodesic_mvnEqualMeanVelocity_one {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) :
    mvnOriginGeodesic 1 0 (cfc Real.log S_t) = (0, S_t) := by
  rw [mvnOriginGeodesic_mvnEqualMeanVelocity hS_t 1, CFC.rpow_one S_t hS_t.posSemidef.nonneg]

/-- **Equal-means Fisher–Rao distance formula**: `d_F = √((1 / 2) ∑_i (log λ_i)²)`. -/
theorem mvnOriginGeodesicDist_mvnEqualMeanVelocity {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) :
    mvnOriginGeodesicDist 0 (cfc Real.log S_t) =
      Real.sqrt ((1 / 2 : ℝ) * ∑ i, (Real.log (hS_t.isHermitian.eigenvalues i)) ^ 2) := by
  let U : Matrix ι ι ℝ := (hS_t.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ Real.log (hS_t.isHermitian.eigenvalues i))
  have hcfc : cfc Real.log S_t = U * D * Uᴴ := by rw [hS_t.isHermitian.cfc_eq Real.log]; rfl
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hS_t.isHermitian.eigenvectorUnitary
  have htr : (cfc Real.log S_t * cfc Real.log S_t).trace =
      ∑ i, (Real.log (hS_t.isHermitian.eigenvalues i)) ^ 2 := by
    have hmul : (U * D * Uᴴ) * (U * D * Uᴴ) = U * (D * D) * Uᴴ := by
      calc (U * D * Uᴴ) * (U * D * Uᴴ)
        _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hUU, mul_one]; simp [Matrix.mul_assoc]
    rw [hcfc, hmul, Matrix.trace_mul_cycle, hUU, one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [mvnOriginGeodesicDist_def, htr, inner_zero_left, add_zero]

end EqualMeans

/-! ### 3. Table 1 & Table 2 Row 3 — Equal Variances (`Σ_t = I`) -/

section EqualVariances

variable {ι : Type*} [Fintype ι]

/-- Initial velocity `(x, B)` for equal variances (`Σ_t = I`). -/
def mvnEqualVarVelocity (μ_t : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  let c := Real.arcosh (1 + ‖μ_t‖ ^ 2 + (1 / 8 : ℝ) * ‖μ_t‖ ^ 4) /
    (‖μ_t‖ * Real.sqrt (‖μ_t‖ ^ 2 + 8))
  ((2 * c) • μ_t, c • mvnOuter μ_t μ_t)

/-- Defining formula for `mvnEqualVarVelocity`. -/
theorem mvnEqualVarVelocity_def (μ_t : EuclideanSpace ℝ ι) :
    mvnEqualVarVelocity μ_t =
      let c := Real.arcosh (1 + ‖μ_t‖ ^ 2 + (1 / 8 : ℝ) * ‖μ_t‖ ^ 4) /
        (‖μ_t‖ * Real.sqrt (‖μ_t‖ ^ 2 + 8))
      ((2 * c) • μ_t, c • mvnOuter μ_t μ_t) := by rfl

/-- Symmetry of `(mvnEqualVarVelocity μ_t).2`. -/
theorem isSymm_mvnEqualVarVelocity_snd (μ_t : EuclideanSpace ℝ ι) :
    (mvnEqualVarVelocity μ_t).2.IsSymm := (isSymm_mvnOuter_self μ_t).smul _

private lemma equalVar_constants_eq (r : ℝ) (hr : 0 ≤ r) :
    mvnAxisAlpha r 1 = r ^ 2 ∧
      mvnAxisGamma r 1 = r * Real.sqrt (r ^ 2 + 8) ∧
      mvnAxisG r 1 = Real.arcosh (1 + r ^ 2 + (1 / 8 : ℝ) * r ^ 4) := by
  refine ⟨by rw [mvnAxisAlpha_def]; ring, ?_, ?_⟩
  · rw [mvnAxisGamma_def, mvnAxisAlpha_def,
      show (r ^ 2 - 2 * 1 ^ 2 + 2 * 1) ^ 2 + 8 * r ^ 2 * 1 ^ 2 = r ^ 2 * (r ^ 2 + 8) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  · rw [mvnAxisG_def, mvnAxisGamma_sq, mvnAxisAlpha_def]; congr 1; ring

private lemma equalVar_rankOne_decomp {μ_t : EuclideanSpace ℝ ι} (hμ : μ_t ≠ 0) :
    let u := ‖μ_t‖⁻¹ • μ_t
    let x₁ := 2 * mvnAxisG ‖μ_t‖ 1 * ‖μ_t‖ * 1 / mvnAxisGamma ‖μ_t‖ 1
    let b₁ := (mvnAxisAlpha ‖μ_t‖ 1 / mvnAxisGamma ‖μ_t‖ 1) * mvnAxisG ‖μ_t‖ 1
    ‖u‖ = 1 ∧ (mvnEqualVarVelocity μ_t).1 = x₁ • u ∧
      (mvnEqualVarVelocity μ_t).2 = b₁ • mvnOuter u u + 0 := by
  intro u x₁ b₁
  have hr_pos : 0 < ‖μ_t‖ := norm_pos_iff.mpr hμ
  obtain ⟨hα, hγ, hg⟩ := equalVar_constants_eq ‖μ_t‖ hr_pos.le
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  refine ⟨hu, ?_, ?_⟩
  · dsimp only [mvnEqualVarVelocity, x₁, u]; rw [hγ, hg, smul_smul]; congr 1; field_simp
  · dsimp only [mvnEqualVarVelocity, b₁, u]
    rw [hα, hγ, hg, add_zero, mvnOuter_smul_left, mvnOuter_smul_right, smul_smul, smul_smul]
    congr 1; field_simp

private lemma equalVar_geodesic_split [DecidableEq ι] {μ_t : EuclideanSpace ℝ ι} (hμ : μ_t ≠ 0)
    (t : ℝ) :
    let u := ‖μ_t‖⁻¹ • μ_t
    let x_u : EuclideanSpace ℝ Unit :=
      WithLp.toLp 2 (fun _ : Unit ↦ 2 * mvnAxisG ‖μ_t‖ 1 * ‖μ_t‖ * 1 / mvnAxisGamma ‖μ_t‖ 1)
    let b_u : Matrix Unit Unit ℝ :=
      Matrix.of (fun _ _ ↦ mvnAxisAlpha ‖μ_t‖ 1 / mvnAxisGamma ‖μ_t‖ 1 * mvnAxisG ‖μ_t‖ 1)
    mvnOriginGeodesic t (mvnEqualVarVelocity μ_t).1 (mvnEqualVarVelocity μ_t).2 =
      ((mvnOriginGeodesic t x_u b_u).1 () • u,
        1 + ((mvnOriginGeodesic t x_u b_u).2 () () - 1) • mvnOuter u u) := by
  intro u x_u b_u
  obtain ⟨hu, hv₁, hv₂⟩ := equalVar_rankOne_decomp hμ
  let x₁ := 2 * mvnAxisG ‖μ_t‖ 1 * ‖μ_t‖ * 1 / mvnAxisGamma ‖μ_t‖ 1
  let b₁ := (mvnAxisAlpha ‖μ_t‖ 1 / mvnAxisGamma ‖μ_t‖ 1) * mvnAxisG ‖μ_t‖ 1
  have hsplit := (mvnOriginGeodesic_rankOne_split hu x₁ b₁ Matrix.isSymm_zero
    (Matrix.zero_mul _) (Matrix.mul_zero _) t).2
  rw [hv₁, hv₂, hsplit, smul_zero, NormedSpace.exp_zero, add_comm]

/-- **Equal-variances endpoint verification**: for ALL `μ_t` (including `μ_t = 0`),
`mvnOriginGeodesic 1` with `mvnEqualVarVelocity μ_t` reaches `(μ_t, 1)`. -/
theorem mvnOriginGeodesic_mvnEqualVarVelocity_one [DecidableEq ι] (μ_t : EuclideanSpace ℝ ι) :
    let v := mvnEqualVarVelocity μ_t
    mvnOriginGeodesic 1 v.1 v.2 = (μ_t, 1) := by
  intro v
  by_cases hμ : μ_t = 0
  · subst hμ; have hv : v = (0, 0) := by dsimp [v, mvnEqualVarVelocity]; simp
    rw [hv, mvnOriginGeodesic_zero_vel]
  · have hsplit := equalVar_geodesic_split hμ 1
    have hu1 := mvnOriginGeodesic_unit_one ‖μ_t‖ (zero_lt_one' ℝ)
    dsimp only at hsplit hu1
    rw [show v = mvnEqualVarVelocity μ_t from rfl, hsplit, hu1]
    exact Prod.ext (by simp [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hμ).ne']) (by simp)

/-- **Straight-line mean trajectory for equal variances**: for all `μ_t` and `t : ℝ`,
`(mvnOriginGeodesic t v.1 v.2).1 ∈ Submodule.span ℝ {μ_t}`. -/
theorem mvnOriginGeodesic_fst_mem_span_mvnEqualVarVelocity [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (t : ℝ) :
    let v := mvnEqualVarVelocity μ_t
    (mvnOriginGeodesic t v.1 v.2).1 ∈ Submodule.span ℝ {μ_t} := by
  intro v
  by_cases hμ : μ_t = 0
  · subst hμ; have hv : v = (0, 0) := by dsimp [v, mvnEqualVarVelocity]; simp
    rw [hv, mvnOriginGeodesic_zero_vel]; exact Submodule.zero_mem _
  · have hsplit := equalVar_geodesic_split hμ t; dsimp only at hsplit
    rw [show v = mvnEqualVarVelocity μ_t from rfl, hsplit]; dsimp only; rw [smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton μ_t))

/-- **Equal-variances Fisher–Rao distance formula**:
`d_F = (1 / √2) arcosh(1 + ‖μ_t‖² + (1/8) ‖μ_t‖⁴)` for all `μ_t`. -/
theorem mvnOriginGeodesicDist_mvnEqualVarVelocity (μ_t : EuclideanSpace ℝ ι) :
    let v := mvnEqualVarVelocity μ_t
    mvnOriginGeodesicDist v.1 v.2 =
      (1 / Real.sqrt 2) * Real.arcosh (1 + ‖μ_t‖ ^ 2 + (1 / 8 : ℝ) * ‖μ_t‖ ^ 4) := by
  intro v; classical
  by_cases hμ : μ_t = 0
  · subst hμ; have hv : v = (0, 0) := by dsimp [v, mvnEqualVarVelocity]; simp
    rw [hv, mvnOriginGeodesicDist_zero]; simp
  · obtain ⟨hu, hv₁, hv₂⟩ := equalVar_rankOne_decomp hμ
    set u := ‖μ_t‖⁻¹ • μ_t
    set x₁ := 2 * mvnAxisG ‖μ_t‖ 1 * ‖μ_t‖ * 1 / mvnAxisGamma ‖μ_t‖ 1
    set b₁ := (mvnAxisAlpha ‖μ_t‖ 1 / mvnAxisGamma ‖μ_t‖ 1) * mvnAxisG ‖μ_t‖ 1
    have hu_inner : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hPP : mvnOuter u u * mvnOuter u u = mvnOuter u u := by
      rw [mul_mvnOuter, toEuclideanLin_mvnOuter, hu_inner, one_smul]
    have htr : (v.2 * v.2).trace = b₁ ^ 2 := by
      rw [hv₂, add_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPP, Matrix.trace_smul,
        trace_mvnOuter, hu_inner, smul_eq_mul, mul_one, sq]
    have hinn : ⟪v.1, v.1⟫ = x₁ ^ 2 := by
      rw [hv₁, inner_smul_left, inner_smul_right, hu_inner]; simp [sq]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsum : (1 / 2 : ℝ) * (v.2 * v.2).trace + ⟪v.1, v.1⟫ =
        ((1 / Real.sqrt 2) * mvnAxisG ‖μ_t‖ 1) ^ 2 := by
      rw [htr, hinn]
      calc (1 / 2 : ℝ) * b₁ ^ 2 + x₁ ^ 2 = (1 / 2 : ℝ) * (b₁ ^ 2 + 2 * x₁ ^ 2) := by ring
        _ = (1 / 2 : ℝ) * (mvnAxisG ‖μ_t‖ 1) ^ 2 := by
            rw [mvnAxis_speed_sq ‖μ_t‖ (zero_lt_one' ℝ)]
        _ = ((1 / Real.sqrt 2) * mvnAxisG ‖μ_t‖ 1) ^ 2 := by rw [mul_pow, div_pow, one_pow, h2]
    obtain ⟨_, _, hg⟩ := equalVar_constants_eq ‖μ_t‖ (norm_nonneg μ_t)
    rw [mvnOriginGeodesicDist_def, hsum, Real.sqrt_sq (mul_nonneg (by positivity)
      (mvnAxisG_nonneg ‖μ_t‖ (zero_lt_one' ℝ))), hg]

end EqualVariances

/-! ### 4. Table 1 & Table 2 Row 4 + Supplement S.1 — Axis-Aligned Targets & Errata -/

section AxisAlignedTargets

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Initial velocity `(x, B)` for axis-aligned target covariance `D = diagonal d`
and precision-weighted mean `D⁻¹ μ_t = δ_t e_k`. -/
def mvnAxisAlignedVelocity (d : ι → ℝ) (k : ι) (δ_t : ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  let Δ_t := (d k)⁻¹
  let b_k := mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t * mvnAxisG δ_t Δ_t
  let logD := Matrix.diagonal (fun j ↦ Real.log (d j))
  let E_kk := Matrix.single k k (1 : ℝ)
  ((2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t) • EuclideanSpace.single k 1,
    (b_k • (1 : Matrix ι ι ℝ) - logD) * E_kk + logD)

/-- Defining formula for `mvnAxisAlignedVelocity`. -/
theorem mvnAxisAlignedVelocity_def (d : ι → ℝ) (k : ι) (δ_t : ℝ) :
    mvnAxisAlignedVelocity d k δ_t =
      let Δ_t := (d k)⁻¹
      let b_k := mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t * mvnAxisG δ_t Δ_t
      let logD := Matrix.diagonal (fun j ↦ Real.log (d j))
      let E_kk := Matrix.single k k (1 : ℝ)
      ((2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t) • EuclideanSpace.single k 1,
        (b_k • (1 : Matrix ι ι ℝ) - logD) * E_kk + logD) := by rfl

/-- Explicit diagonal representation of `(mvnAxisAlignedVelocity d k δ_t).2`. -/
theorem mvnAxisAlignedVelocity_snd_eq_diagonal (d : ι → ℝ) (k : ι) (δ_t : ℝ) :
    let Δ_t := (d k)⁻¹
    let b_k := mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t * mvnAxisG δ_t Δ_t
    (mvnAxisAlignedVelocity d k δ_t).2 =
      Matrix.diagonal (Function.update (fun j ↦ Real.log (d j)) k b_k) := by
  intro Δ_t b_k; ext i j
  rw [mvnAxisAlignedVelocity_def]; dsimp only
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  have hsum : (∑ m : ι,
      (b_k • (1 : Matrix ι ι ℝ) - Matrix.diagonal (fun r ↦ Real.log (d r))) i m *
        Matrix.single k k (1 : ℝ) m j) =
      if i = k ∧ j = k then b_k - Real.log (d k) else 0 := by
    rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [Ne.symm hmk])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.single_apply, smul_eq_mul]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · subst hik hjk; simp [Δ_t, b_k]
    · simp [hjk, Ne.symm hjk]
    · simp [hik]
    · simp [hik]
  rw [hsum]
  by_cases hij : i = j
  · subst hij; by_cases hik : i = k <;> simp [hik]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2.symm) hij,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij, zero_add, Matrix.diagonal_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij]

/-- Symmetry of `(mvnAxisAlignedVelocity d k δ_t).2`. -/
theorem isSymm_mvnAxisAlignedVelocity_snd (d : ι → ℝ) (k : ι) (δ_t : ℝ) :
    (mvnAxisAlignedVelocity d k δ_t).2.IsSymm := by
  rw [mvnAxisAlignedVelocity_snd_eq_diagonal]; simp [Matrix.IsSymm]

/-- Explicit diagonal form of `mvnGeodesicG` for `mvnAxisAlignedVelocity d k δ_t`
when `0 < d k`. -/
theorem mvnGeodesicG_mvnAxisAlignedVelocity_eq_diagonal {d : ι → ℝ} (k : ι) (hk : 0 < d k)
    (δ_t : ℝ) :
    let v := mvnAxisAlignedVelocity d k δ_t
    let Δ_t := (d k)⁻¹
    mvnGeodesicG v.1 v.2 =
      Matrix.diagonal (Function.update (fun j ↦ |Real.log (d j)|) k (mvnAxisG δ_t Δ_t)) := by
  intro v Δ_t
  let w : ι → ℝ := Function.update (fun j ↦ |Real.log (d j)|) k (mvnAxisG δ_t Δ_t)
  have hW_nn : 0 ≤ Matrix.diagonal w := by
    rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
    intro j; by_cases hjk : j = k
    · subst hjk; simpa [w] using mvnAxisG_nonneg δ_t (inv_pos.mpr hk)
    · simp [w, hjk, abs_nonneg]
  have hG2_eq : Matrix.diagonal w * Matrix.diagonal w = mvnGeodesicG2 v.1 v.2 := by
    rw [mvnGeodesicG2_def, mvnAxisAlignedVelocity_snd_eq_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    have hspd := mvnAxis_speed_sq δ_t (inv_pos.mpr hk); dsimp only at hspd
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, mvnOuter_apply, v, mvnAxisAlignedVelocity_def,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Matrix.diagonal_apply,
      Function.update_apply, w]
    by_cases hij : i = j
    · subst hij; by_cases hik : i = k
      · subst hik; simp only [↓reduceIte, mul_one]; dsimp [Δ_t]; linear_combination -hspd
      · simp [hik]
    · simp only [hij, ↓reduceIte, zero_add]
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]
  rw [mvnGeodesicG_def]
  exact (CFC.sqrt_eq_iff (mvnGeodesicG2 v.1 v.2) (Matrix.diagonal w)
    (posSemidef_mvnGeodesicG2 (isSymm_mvnAxisAlignedVelocity_snd d k δ_t) v.1).nonneg hW_nn).mpr
    hG2_eq

/-- Equivalence of `μ_t = (d k * δ_t) • e_k` and `(diagonal d)⁻¹ μ_t = δ_t • e_k`
when `∀ j, 0 < d j`. -/
theorem axisAligned_mean_iff {d : ι → ℝ} (hd : ∀ j, 0 < d j) (k : ι) (δ_t : ℝ)
    (μ_t : EuclideanSpace ℝ ι) :
    μ_t = (d k * δ_t) • EuclideanSpace.single k 1 ↔
      (Matrix.diagonal d)⁻¹.toEuclideanLin μ_t = δ_t • EuclideanSpace.single k 1 := by
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun j ↦ (d j)⁻¹) := by
    apply Matrix.inv_eq_right_inv; rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hd i).ne']
  have hdiag_act : ∀ (f : ι → ℝ) (c : ℝ),
      (Matrix.diagonal f).toEuclideanLin (c • EuclideanSpace.single k 1) =
        (f k * c) • EuclideanSpace.single k 1 := fun f c ↦ by
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    by_cases hik : i = k
    · subst hik; simp [mul_comm]
    · simp [hik]
  constructor
  · intro hμ; rw [hμ, hinv, hdiag_act, ← mul_assoc, inv_mul_cancel₀ (hd k).ne', one_mul]
  · intro hlin
    have hmul : Matrix.diagonal d * (Matrix.diagonal d)⁻¹ = 1 := by
      rw [hinv, Matrix.diagonal_mul_diagonal]
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hd i).ne']
    calc μ_t = (Matrix.diagonal d * (Matrix.diagonal d)⁻¹).toEuclideanLin μ_t := by
          rw [hmul]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
      _ = (Matrix.diagonal d).toEuclideanLin (δ_t • EuclideanSpace.single k 1) := by
          rw [toEuclideanLin_mul_apply, hlin]
      _ = (d k * δ_t) • EuclideanSpace.single k 1 := hdiag_act d δ_t

private lemma axisAligned_rankOne_decomp (d : ι → ℝ) (k : ι) (δ_t : ℝ) :
    let Δ_t := (d k)⁻¹
    let u : EuclideanSpace ℝ ι := EuclideanSpace.single k 1
    let x₁ := 2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t
    let b₁ := mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t * mvnAxisG δ_t Δ_t
    let L_Q := Matrix.diagonal (Function.update (fun j ↦ Real.log (d j)) k 0)
    ‖u‖ = 1 ∧ L_Q.IsSymm ∧ L_Q * mvnOuter u u = 0 ∧ mvnOuter u u * L_Q = 0 ∧
      (mvnAxisAlignedVelocity d k δ_t).1 = x₁ • u ∧
      (mvnAxisAlignedVelocity d k δ_t).2 = b₁ • mvnOuter u u + L_Q := by
  intro Δ_t u x₁ b₁ L_Q
  have hu : ‖u‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [u, PiLp.single_apply]
  have hP_eq : mvnOuter u u = Matrix.single k k (1 : ℝ) := by
    ext i j; simp only [u, mvnOuter_apply, PiLp.single_apply, Matrix.single_apply]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · subst hik hjk; simp
    · simp [hjk, Ne.symm hjk]
    · simp [hik, Ne.symm hik]
    · simp [hik, Ne.symm hik]
  have hLQ_symm : L_Q.IsSymm := by simp [L_Q, Matrix.IsSymm]
  have hLP : L_Q * mvnOuter u u = 0 := by
    rw [hP_eq]; ext i j
    simp only [Matrix.mul_apply, L_Q, Matrix.diagonal_apply, Matrix.single_apply,
      Function.update_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmk : m = k
    · by_cases hik : i = k <;> simp [hmk, hik]
    · simp [Ne.symm hmk]
  have hPL : mvnOuter u u * L_Q = 0 := by
    simpa [Matrix.transpose_mul, hLQ_symm.eq, (isSymm_mvnOuter_self u).eq] using
      congrArg Matrix.transpose hLP
  refine ⟨hu, hLQ_symm, hLP, hPL, rfl, ?_⟩
  rw [mvnAxisAlignedVelocity_snd_eq_diagonal, hP_eq]; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, L_Q,
    Matrix.diagonal_apply, Function.update_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; by_cases hik : i = k
    · subst hik; simp [b₁, Δ_t]
    · simp [hik, Ne.symm hik]
  · simp only [hij, ↓reduceIte, add_zero]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (h.1.symm.trans h.2) hij, mul_zero]

private lemma axisAligned_geodesic_split (d : ι → ℝ) (k : ι) (δ_t t : ℝ) :
    let Δ_t := (d k)⁻¹
    let u : EuclideanSpace ℝ ι := EuclideanSpace.single k 1
    let x_u : EuclideanSpace ℝ Unit :=
      WithLp.toLp 2 (fun _ : Unit ↦ 2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t)
    let b_u : Matrix Unit Unit ℝ :=
      Matrix.of (fun _ _ ↦ mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t * mvnAxisG δ_t Δ_t)
    let L_Q := Matrix.diagonal (Function.update (fun m ↦ Real.log (d m)) k 0)
    mvnOriginCanonicalGeodesic t (mvnAxisAlignedVelocity d k δ_t).1
        (mvnAxisAlignedVelocity d k δ_t).2 =
      ((mvnOriginCanonicalGeodesic t x_u b_u).1 () • u,
        NormedSpace.exp ((-t) • L_Q) +
          ((mvnOriginCanonicalGeodesic t x_u b_u).2 () () - 1) • mvnOuter u u) ∧
    mvnOriginGeodesic t (mvnAxisAlignedVelocity d k δ_t).1
        (mvnAxisAlignedVelocity d k δ_t).2 =
      ((mvnOriginGeodesic t x_u b_u).1 () • u,
        NormedSpace.exp (t • L_Q) +
          ((mvnOriginGeodesic t x_u b_u).2 () () - 1) • mvnOuter u u) := by
  obtain ⟨hu, hLQ_symm, hLP, hPL, hv₁, hv₂⟩ := axisAligned_rankOne_decomp d k δ_t
  simpa only [hv₁, hv₂] using mvnOriginGeodesic_rankOne_split hu _ _ hLQ_symm hLP hPL t

/-- **Off-axis exponential covariance evolution**: along `mvnAxisAlignedVelocity d k δ_t`,
every off-axis diagonal covariance entry `j ≠ k` evolves as `(d j) ^ t` for all `t : ℝ`. -/
theorem mvnOriginGeodesic_snd_diag_off_axis {d : ι → ℝ} (hd : ∀ j, 0 < d j)
    (k : ι) (δ_t : ℝ) (t : ℝ) {j : ι} (hjk : j ≠ k) :
    let v := mvnAxisAlignedVelocity d k δ_t
    (mvnOriginGeodesic t v.1 v.2).2 j j = (d j) ^ t := by
  intro v
  have hsplit := (axisAligned_geodesic_split d k δ_t t).2; dsimp only at hsplit
  rw [show v = mvnAxisAlignedVelocity d k δ_t from rfl, hsplit]; dsimp only
  have hP_jj :
      mvnOuter (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single k 1) j j = 0 := by
    simp [mvnOuter_apply, hjk]
  have htL : t • Matrix.diagonal (Function.update (fun m ↦ Real.log (d m)) k 0) =
      Matrix.diagonal (fun m ↦ t * Function.update (fun r ↦ Real.log (d r)) k 0 m) := by
    ext a b; simp [Matrix.diagonal_apply]
  rw [Matrix.add_apply, Matrix.smul_apply, hP_jj, smul_zero, add_zero, htL, Matrix.exp_diagonal]
  simp [← Real.exp_eq_exp_ℝ, hjk, Real.rpow_def_of_pos (hd j) t, mul_comm]

/-- **Axis-aligned canonical endpoint verification**: for `hd : ∀ j, 0 < d j`,
`mvnOriginCanonicalGeodesic 1` reaches `(δ_t • e_k, diagonal (fun j ↦ (d j)⁻¹))`. -/
theorem mvnOriginCanonicalGeodesic_mvnAxisAlignedVelocity_one {d : ι → ℝ} (hd : ∀ j, 0 < d j)
    (k : ι) (δ_t : ℝ) :
    let v := mvnAxisAlignedVelocity d k δ_t
    mvnOriginCanonicalGeodesic 1 v.1 v.2 =
      (δ_t • EuclideanSpace.single k 1, Matrix.diagonal (fun j ↦ (d j)⁻¹)) := by
  intro v
  have hsplit := (axisAligned_geodesic_split d k δ_t 1).1
  have hu1 := mvnOriginCanonicalGeodesic_unit_one δ_t (inv_pos.mpr (hd k))
  dsimp only at hsplit hu1
  have hnegL : (-1 : ℝ) • Matrix.diagonal (Function.update (fun m ↦ Real.log (d m)) k 0) =
      Matrix.diagonal (fun m ↦ -Function.update (fun r ↦ Real.log (d r)) k 0 m) := by
    ext a b; simp [Matrix.diagonal_apply]
  rw [show v = mvnAxisAlignedVelocity d k δ_t from rfl, hsplit, hu1, hnegL, Matrix.exp_diagonal]
  refine Prod.ext rfl ?_
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, mvnOuter_apply, PiLp.single_apply,
    Matrix.diagonal_apply, Function.update_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; by_cases hik : i = k
    · subst hik; simp
    · simp [hik, ← Real.exp_eq_exp_ℝ, Real.exp_neg, Real.exp_log (hd i)]
  · simp only [hij, ↓reduceIte, zero_add]
    by_cases hik : i = k
    · subst hik; simp [Ne.symm hij]
    · simp [hik]

/-- **Axis-aligned mean-covariance endpoint verification**: for `hd : ∀ j, 0 < d j`,
`mvnOriginGeodesic 1` reaches `((d k * δ_t) • e_k, diagonal d)`. -/
theorem mvnOriginGeodesic_mvnAxisAlignedVelocity_one {d : ι → ℝ} (hd : ∀ j, 0 < d j)
    (k : ι) (δ_t : ℝ) :
    let v := mvnAxisAlignedVelocity d k δ_t
    mvnOriginGeodesic 1 v.1 v.2 =
      ((d k * δ_t) • EuclideanSpace.single k 1, Matrix.diagonal d) := by
  intro v
  have hcan := mvnOriginCanonicalGeodesic_mvnAxisAlignedVelocity_one hd k δ_t
  dsimp only at hcan ⊢
  have hinv : (Matrix.diagonal (fun j ↦ (d j)⁻¹))⁻¹ = Matrix.diagonal d := by
    apply Matrix.inv_eq_right_inv; rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, inv_mul_cancel₀ (hd i).ne']
  rw [mvnOriginGeodesic_def, hcan, mvnFromCanonicalCoord_def, hinv]
  refine Prod.ext ?_ rfl
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
    (fun h ↦ absurd (Finset.mem_univ k) h)]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

/-- **Repaired axis-aligned Fisher–Rao distance formula**. -/
theorem mvnOriginGeodesicDist_mvnAxisAlignedVelocity {d : ι → ℝ} (hd : ∀ j, 0 < d j)
    (k : ι) (δ_t : ℝ) :
    let v := mvnAxisAlignedVelocity d k δ_t
    let Δ_t := (d k)⁻¹
    mvnOriginGeodesicDist v.1 v.2 =
      Real.sqrt ((1 / 2 : ℝ) *
        (Real.arcosh (1 + ((δ_t ^ 2 - 2 * Δ_t ^ 2 + 2 * Δ_t) ^ 2 + 8 * δ_t ^ 2 * Δ_t ^ 2) /
          (8 * Δ_t ^ 3))) ^ 2 +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase k, (Real.log (d j)) ^ 2) := by
  intro v Δ_t
  let b_k := mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t * mvnAxisG δ_t Δ_t
  let x_k := 2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t
  have htr : (v.2 * v.2).trace =
      b_k ^ 2 + ∑ j ∈ Finset.univ.erase k, (Real.log (d j)) ^ 2 := by
    dsimp [v]
    rw [mvnAxisAlignedVelocity_snd_eq_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Function.update_self, sq]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hinn : ⟪v.1, v.1⟫ = x_k ^ 2 := by
    have hu_inner : ⟪(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ ι),
        EuclideanSpace.single k 1⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq]; simp [PiLp.single_apply]
    dsimp [v]; rw [mvnAxisAlignedVelocity_def]; dsimp only
    rw [inner_smul_left, inner_smul_right, hu_inner]; simp [x_k, Δ_t, sq]
  have hspd := mvnAxis_speed_sq δ_t (inv_pos.mpr (hd k)); dsimp only at hspd
  have hg_eq : mvnAxisG δ_t Δ_t =
      Real.arcosh (1 + ((δ_t ^ 2 - 2 * Δ_t ^ 2 + 2 * Δ_t) ^ 2 + 8 * δ_t ^ 2 * Δ_t ^ 2) /
        (8 * Δ_t ^ 3)) := by rw [mvnAxisG_def, mvnAxisGamma_sq, mvnAxisAlpha_def]
  rw [mvnOriginGeodesicDist_def, htr, hinn]; congr 1
  calc (1 / 2 : ℝ) * (b_k ^ 2 + ∑ j ∈ Finset.univ.erase k, (Real.log (d j)) ^ 2) + x_k ^ 2
    _ = (1 / 2 : ℝ) * (b_k ^ 2 + 2 * x_k ^ 2) +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase k, (Real.log (d j)) ^ 2 := by ring
    _ = _ := by rw [hspd, hg_eq]

/-- **Counterexample to uninverted diagonal precision in the axis-aligned distance formula**:
on `Fin 2` with `d = ![2, 1]`, `k = 0`, `δ_t = 1`, substituting `D_{kk} = d k` directly in place
of `Δ_t = (d k)⁻¹` inside `arcosh` yields a value strictly different from the actual Fisher–Rao
geodesic distance. -/
theorem exists_counterexample_table2_row4_axisAlignedDist :
    ∃ (d : Fin 2 → ℝ) (k : Fin 2) (δ_t : ℝ),
      (∀ j, 0 < d j) ∧
      let v := mvnAxisAlignedVelocity d k δ_t
      mvnOriginGeodesic 1 v.1 v.2 =
        ((d k * δ_t) • EuclideanSpace.single k 1, Matrix.diagonal d) ∧
      mvnOriginGeodesicDist v.1 v.2 ≠
        Real.sqrt ((1 / 2 : ℝ) *
          (Real.arcosh (1 + ((δ_t ^ 2 - 2 * (d k) ^ 2 + 2 * d k) ^ 2 +
            8 * δ_t ^ 2 * (d k) ^ 2) / (8 * (d k) ^ 3))) ^ 2 +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase k, (Real.log (d j)) ^ 2) := by
  let d : Fin 2 → ℝ := ![(2 : ℝ), 1]
  have hd : ∀ j : Fin 2, 0 < d j := fun j ↦ by fin_cases j <;> norm_num [d]
  refine ⟨d, 0, 1, hd, mvnOriginGeodesic_mvnAxisAlignedVelocity_one hd 0 1, ?_⟩
  rw [mvnOriginGeodesicDist_mvnAxisAlignedVelocity hd 0 1,
    show (Finset.univ.erase (0 : Fin 2)) = {1} by decide]
  simp only [Finset.sum_singleton, d, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    Matrix.cons_val_zero]
  have h1 : (1 : ℝ) + ((1 ^ 2 - 2 * ((2 : ℝ)⁻¹) ^ 2 + 2 * (2 : ℝ)⁻¹) ^ 2 +
      8 * 1 ^ 2 * ((2 : ℝ)⁻¹) ^ 2) / (8 * ((2 : ℝ)⁻¹) ^ 3) = 21 / 4 := by norm_num
  have h2 : (1 : ℝ) + ((1 ^ 2 - 2 * (2 : ℝ) ^ 2 + 2 * 2) ^ 2 +
      8 * 1 ^ 2 * 2 ^ 2) / (8 * 2 ^ 3) = 105 / 64 := by norm_num
  rw [h1, h2]
  have harc_lt : Real.arcosh (105 / 64) < Real.arcosh (21 / 4) :=
    (Real.arcosh_lt_arcosh (by norm_num) (by norm_num)).mpr (by norm_num)
  have harc_nn : 0 ≤ Real.arcosh (105 / 64) := Real.arcosh_nonneg (by norm_num)
  have hsq_lt : (Real.arcosh (105 / 64)) ^ 2 < (Real.arcosh (21 / 4)) ^ 2 := sq_lt_sq.mpr
    (by rw [abs_of_nonneg harc_nn, abs_of_pos (lt_of_le_of_lt harc_nn harc_lt)]; exact harc_lt)
  exact ne_of_gt (Real.sqrt_lt_sqrt (by positivity) (by linarith))

/-- **Counterexample to the minus-sign off-axis generator formula**: on `Fin 2` with
`d = ![1, 2]`, `k = 0`, `δ_t = 0`,
`B_supp = (α / γ * G) E_{kk} - ∑_{j ≠ k} log D_{jj} E_{jj}` fails to hit `(0, diagonal d)`.
-/
theorem exists_counterexample_supp_axisAligned_sign :
    ∃ (d : Fin 2 → ℝ) (k : Fin 2) (δ_t : ℝ),
      (∀ j, 0 < d j) ∧
      let Δ_t := (d k)⁻¹
      let x : EuclideanSpace ℝ (Fin 2) :=
        (2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t) • EuclideanSpace.single k 1
      let B_supp : Matrix (Fin 2) (Fin 2) ℝ :=
        (mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t * mvnAxisG δ_t Δ_t) •
          Matrix.single k k 1 -
        ∑ j ∈ Finset.univ.erase k, Real.log (d j) • Matrix.single j j 1
      B_supp.IsSymm ∧
      mvnOriginGeodesic 1 x B_supp ≠
        ((d k * δ_t) • EuclideanSpace.single k 1, Matrix.diagonal d) := by
  let d : Fin 2 → ℝ := ![(1 : ℝ), 2]
  have hd : ∀ j : Fin 2, 0 < d j := fun j ↦ by fin_cases j <;> norm_num [d]
  refine ⟨d, 0, 0, hd, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have hx0 : ((2 * mvnAxisG 0 (d 0)⁻¹ * 0 * (d 0)⁻¹ / mvnAxisGamma 0 (d 0)⁻¹) •
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) = 0 := by simp
    have hα0 : mvnAxisAlpha 0 (d 0)⁻¹ = 0 := by simp [mvnAxisAlpha_def, d]
    have hB_eq : (mvnAxisAlpha 0 (d 0)⁻¹ / mvnAxisGamma 0 (d 0)⁻¹ * mvnAxisG 0 (d 0)⁻¹) •
          Matrix.single (0 : Fin 2) 0 (1 : ℝ) -
        ∑ j ∈ Finset.univ.erase (0 : Fin 2), Real.log (d j) • Matrix.single j j (1 : ℝ) =
        Matrix.diagonal ![(0 : ℝ), -Real.log 2] := by
      rw [herase, hα0]; ext i j; fin_cases i <;> fin_cases j <;> simp [d]
    rw [hx0, hB_eq, mvnOriginGeodesic_zero_fst, one_smul, Matrix.exp_diagonal]
    intro heq
    have h11 :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ ↦ p.2 1 1) heq
    simp [d, ← Real.exp_eq_exp_ℝ, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h11
    norm_num at h11

end AxisAlignedTargets

/-! ### 5. Eigenspace-Aligned Unification and Straight-Line Mean Geodesics -/

section EigenspaceAlignedUnification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unified initial velocity `(x, B)` for any target `(μ_t, S_t)` whose mean `μ_t` lies in the
`lam`-eigenspace of `S_t`. -/
def mvnEigenspaceAlignedVelocity (S_t : Matrix ι ι ℝ) (μ_t : EuclideanSpace ℝ ι) (lam : ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  let r := ‖μ_t‖
  let u := r⁻¹ • μ_t
  let P := mvnOuter u u
  let δ_t := lam⁻¹ * r
  let Δ_t := lam⁻¹
  let x₁ := 2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t
  let b₁ := mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t * mvnAxisG δ_t Δ_t
  (x₁ • u, b₁ • P + cfc Real.log S_t * (1 - P))

/-- Defining formula for `mvnEigenspaceAlignedVelocity`. -/
theorem mvnEigenspaceAlignedVelocity_def (S_t : Matrix ι ι ℝ) (μ_t : EuclideanSpace ℝ ι)
    (lam : ℝ) :
    mvnEigenspaceAlignedVelocity S_t μ_t lam =
      let r := ‖μ_t‖
      let u := r⁻¹ • μ_t
      let P := mvnOuter u u
      let δ_t := lam⁻¹ * r
      let Δ_t := lam⁻¹
      let x₁ := 2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t
      let b₁ := mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t * mvnAxisG δ_t Δ_t
      (x₁ • u, b₁ • P + cfc Real.log S_t * (1 - P)) := by rfl

private lemma cfc_log_mul_outer_of_eig {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef)
    {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) {lam : ℝ}
    (heig : S_t.toEuclideanLin u = lam • u) :
    0 < lam ∧
      cfc Real.log S_t * mvnOuter u u = Real.log lam • mvnOuter u u ∧
      mvnOuter u u * cfc Real.log S_t = Real.log lam • mvnOuter u u := by
  have hu_inner : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hlam_pos : 0 < lam := by
    have hpos := hS_t.dotProduct_mulVec_pos (x := u.ofLp) fun h0 ↦ by
      have hu0 : u = 0 := by ext i; exact congrFun h0 i
      rw [hu0, norm_zero] at hu; exact zero_ne_one hu
    have hinner_eq : dotProduct (star u.ofLp) (S_t.mulVec u.ofLp) =
        ⟪u, S_t.toEuclideanLin u⟫ := by
      simp [Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]
    rwa [hinner_eq, heig, inner_smul_right, hu_inner, mul_one] at hpos
  let U : Matrix ι ι ℝ := (hS_t.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let ev : ι → ℝ := hS_t.isHermitian.eigenvalues
  have hS_spec : S_t = U * Matrix.diagonal ev * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    simpa [U, ev, Unitary.conjStarAlgAut_apply] using hS_t.isHermitian.spectral_theorem
  have hcfc_spec : cfc Real.log S_t = U * Matrix.diagonal (fun i ↦ Real.log (ev i)) * Uᴴ := by
    rw [hS_t.isHermitian.cfc_eq Real.log]; rfl
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hS_t.isHermitian.eigenvectorUnitary
  have hU_Ut : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self hS_t.isHermitian.eigenvectorUnitary
  have hUt : Uᵀ = Uᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial U).symm
  let w : EuclideanSpace ℝ ι := Uᵀ.toEuclideanLin u
  have hdiag_w : (Matrix.diagonal ev).toEuclideanLin w = lam • w := by
    calc (Matrix.diagonal ev).toEuclideanLin w
      _ = ((Uᴴ * U) * Matrix.diagonal ev * Uᴴ).toEuclideanLin u := by
          dsimp [w]; rw [hUU, one_mul, hUt, toEuclideanLin_mul_apply]
      _ = Uᵀ.toEuclideanLin (S_t.toEuclideanLin u) := by
          rw [hUt, Matrix.mul_assoc Uᴴ U _, hS_spec, Matrix.mul_assoc, toEuclideanLin_mul_apply]
      _ = lam • w := by rw [heig, map_smul]
  have hlog_w : (Matrix.diagonal (fun i ↦ Real.log (ev i))).toEuclideanLin w =
      Real.log lam • w := by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hdiag_w
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      PiLp.smul_apply, smul_eq_mul] at hi ⊢
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)] at hi ⊢
    simp only [↓reduceIte] at hi ⊢
    by_cases hwi : w i = 0 <;> [simp [hwi]; rw [mul_right_cancel₀ hwi hi]]
  have hcfc_u : (cfc Real.log S_t).toEuclideanLin u = Real.log lam • u := by
    rw [hcfc_spec, ← hUt, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    change U.toEuclideanLin ((Matrix.diagonal (fun i ↦ Real.log (ev i))).toEuclideanLin w) = _
    rw [hlog_w, map_smul]; dsimp [w]
    rw [← toEuclideanLin_mul_apply, hU_Ut, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hmul_P : cfc Real.log S_t * mvnOuter u u = Real.log lam • mvnOuter u u := by
    rw [mul_mvnOuter, hcfc_u, mvnOuter_smul_left]
  have hP_mul : mvnOuter u u * cfc Real.log S_t = Real.log lam • mvnOuter u u := by
    simpa [Matrix.transpose_mul, (isSymm_cfc_real Real.log S_t).eq,
      (isSymm_mvnOuter_self u).eq] using congrArg Matrix.transpose hmul_P
  exact ⟨hlam_pos, hmul_P, hP_mul⟩

private lemma eigenspaceAligned_setup {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef)
    {μ_t : EuclideanSpace ℝ ι} (hμ : μ_t ≠ 0) {lam : ℝ}
    (heig : S_t.toEuclideanLin μ_t = lam • μ_t) :
    let u := ‖μ_t‖⁻¹ • μ_t
    let P := mvnOuter u u
    let L_Q := cfc Real.log S_t * (1 - P)
    0 < lam ∧ ‖u‖ = 1 ∧ P * P = P ∧ L_Q.IsSymm ∧ L_Q * P = 0 ∧ P * L_Q = 0 ∧
      L_Q + Real.log lam • P = cfc Real.log S_t ∧ S_t * P = lam • P := by
  intro u P L_Q
  have hr_pos : 0 < ‖μ_t‖ := norm_pos_iff.mpr hμ
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  have hu_inner : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hPP : P * P = P := by
    dsimp [P]; rw [mul_mvnOuter, toEuclideanLin_mvnOuter, hu_inner, one_smul]
  have heig_u : S_t.toEuclideanLin u = lam • u := by
    dsimp [u]; rw [map_smul, heig, smul_comm]
  obtain ⟨hlam_pos, hmul_P, hP_mul⟩ := cfc_log_mul_outer_of_eig hS_t hu heig_u
  have hLQ_eq : L_Q = cfc Real.log S_t - Real.log lam • P := by
    dsimp [L_Q]; rw [Matrix.mul_sub, mul_one, hmul_P]
  have hLQ_symm : L_Q.IsSymm := by
    rw [hLQ_eq]; exact (isSymm_cfc_real Real.log S_t).sub ((isSymm_mvnOuter_self u).smul _)
  have hLP : L_Q * P = 0 := by rw [hLQ_eq, Matrix.sub_mul, hmul_P, Matrix.smul_mul, hPP, sub_self]
  have hPL : P * L_Q = 0 := by rw [hLQ_eq, Matrix.mul_sub, hP_mul, Matrix.mul_smul, hPP, sub_self]
  have hSP : S_t * P = lam • P := by dsimp [P]; rw [mul_mvnOuter, heig_u, mvnOuter_smul_left]
  exact ⟨hlam_pos, hu, hPP, hLQ_symm, hLP, hPL, by rw [hLQ_eq, sub_add_cancel], hSP⟩

/-- Symmetry of `(mvnEigenspaceAlignedVelocity S_t μ_t lam).2` whenever `S_t.PosDef` and
`S_t μ_t = lam • μ_t`. -/
theorem isSymm_mvnEigenspaceAlignedVelocity_snd {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef)
    (μ_t : EuclideanSpace ℝ ι) {lam : ℝ} (heig : S_t.toEuclideanLin μ_t = lam • μ_t) :
    (mvnEigenspaceAlignedVelocity S_t μ_t lam).2.IsSymm := by
  by_cases hμ : μ_t = 0
  · subst hμ; dsimp [mvnEigenspaceAlignedVelocity]; simp [isSymm_cfc_real Real.log S_t]
  · obtain ⟨_, _, _, hLQ_symm, _, _, _, _⟩ := eigenspaceAligned_setup hS_t hμ heig
    exact ((isSymm_mvnOuter_self _).smul _).add hLQ_symm

/-- **Eigenspace-aligned closed-form geodesic and straight-line mean property**: for
positive-definite `S_t` and eigenvector `μ_t` (`S_t μ_t = lam • μ_t`),
`mvnEigenspaceAlignedVelocity` gives a symmetric velocity hitting `(μ_t, S_t)` at `t = 1` along
a Euclidean line through `μ_t`. -/
theorem mvnOriginGeodesic_mvnEigenspaceAlignedVelocity_one {S_t : Matrix ι ι ℝ}
    (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) {lam : ℝ}
    (heig : S_t.toEuclideanLin μ_t = lam • μ_t) :
    let v := mvnEigenspaceAlignedVelocity S_t μ_t lam
    v.2.IsSymm ∧ mvnOriginGeodesic 1 v.1 v.2 = (μ_t, S_t) ∧
      ∀ t : ℝ, ∃ c : ℝ, (mvnOriginGeodesic t v.1 v.2).1 = c • μ_t := by
  intro v
  refine ⟨isSymm_mvnEigenspaceAlignedVelocity_snd hS_t μ_t heig, ?_, ?_⟩
  · by_cases hμ : μ_t = 0
    · subst hμ
      have hv : v = (0, cfc Real.log S_t) := by dsimp [v, mvnEigenspaceAlignedVelocity]; simp
      rw [hv, mvnOriginGeodesic_mvnEqualMeanVelocity_one hS_t]
    · obtain ⟨hlam_pos, hu, hPP, hLQ_symm, hLP, hPL, hsum, hSP⟩ :=
        eigenspaceAligned_setup hS_t hμ heig
      set u := ‖μ_t‖⁻¹ • μ_t; set P := mvnOuter u u; set L_Q := cfc Real.log S_t * (1 - P)
      set δ_t := lam⁻¹ * ‖μ_t‖; set Δ_t := lam⁻¹
      set x₁ := 2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t
      set b₁ := mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t * mvnAxisG δ_t Δ_t
      have hsplit := (mvnOriginGeodesic_rankOne_split hu x₁ b₁ hLQ_symm hLP hPL 1).2
      have hu1 := mvnOriginGeodesic_unit_one δ_t (inv_pos.mpr hlam_pos)
      dsimp only at hsplit hu1
      have hgeo1 : (mvnOriginGeodesic 1 (WithLp.toLp 2 fun _ : Unit ↦ x₁)
          (Matrix.of fun _ _ : Unit ↦ b₁)).1 () = ‖μ_t‖ := by
        rw [hu1]; dsimp [δ_t, Δ_t]; field_simp
      have hgeo2 : (mvnOriginGeodesic 1 (WithLp.toLp 2 fun _ : Unit ↦ x₁)
          (Matrix.of fun _ _ : Unit ↦ b₁)).2 () () = lam := by rw [hu1]; dsimp [Δ_t]; simp
      have hexp_P : NormedSpace.exp (Real.log lam • P) = 1 + (lam - 1) • P := by
        rw [exp_smul_idempotent hPP (Real.log lam), Real.exp_log hlam_pos]
      have hcomm_LQ : Commute L_Q (Real.log lam • P) := by
        simp [Commute, SemiconjBy, hLP, hPL]
      have hexp_LQ : NormedSpace.exp ((1 : ℝ) • L_Q) = S_t + (1 - lam) • P := by
        have hprod : NormedSpace.exp L_Q * (1 + (lam - 1) • P) = S_t := by
          rw [← hexp_P, ← Matrix.exp_add_of_commute _ _ hcomm_LQ, hsum, hS_t.exp_cfc_log]
        have hinv_P : (1 + (lam - 1) • P) * (1 + (lam⁻¹ - 1) • P) = 1 := by
          ext i j
          simp only [Matrix.add_apply, Matrix.mul_add, Matrix.add_mul, one_mul, mul_one,
            Matrix.mul_smul, Matrix.smul_mul, hPP, Matrix.smul_apply, smul_eq_mul,
            Matrix.one_apply]
          have hl : lam ≠ 0 := hlam_pos.ne'; field_simp; ring
        calc NormedSpace.exp ((1 : ℝ) • L_Q)
          _ = NormedSpace.exp L_Q * ((1 + (lam - 1) • P) * (1 + (lam⁻¹ - 1) • P)) := by
              rw [hinv_P, mul_one, one_smul]
          _ = S_t * (1 + (lam⁻¹ - 1) • P) := by rw [← Matrix.mul_assoc, hprod]
          _ = S_t + (1 - lam) • P := by
              rw [Matrix.mul_add, mul_one, Matrix.mul_smul, hSP, smul_smul]
              congr 1; have hl : lam ≠ 0 := hlam_pos.ne'; field_simp
      change mvnOriginGeodesic 1 (x₁ • u) (b₁ • P + L_Q) = (μ_t, S_t)
      rw [hsplit, hgeo1, hgeo2, hexp_LQ]
      refine Prod.ext ?_ (by rw [add_assoc, ← add_smul]; simp)
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hμ).ne', one_smul]
  · intro t
    by_cases hμ : μ_t = 0
    · subst hμ
      have hv : v = (0, cfc Real.log S_t) := by dsimp [v, mvnEigenspaceAlignedVelocity]; simp
      exact ⟨0, by rw [hv, mvnOriginGeodesic_zero_fst, zero_smul]⟩
    · obtain ⟨_, hu, _, hLQ_symm, hLP, hPL, _, _⟩ := eigenspaceAligned_setup hS_t hμ heig
      set u := ‖μ_t‖⁻¹ • μ_t; set P := mvnOuter u u; set L_Q := cfc Real.log S_t * (1 - P)
      set δ_t := lam⁻¹ * ‖μ_t‖; set Δ_t := lam⁻¹
      set x₁ := 2 * mvnAxisG δ_t Δ_t * δ_t * Δ_t / mvnAxisGamma δ_t Δ_t
      set b₁ := mvnAxisAlpha δ_t Δ_t / mvnAxisGamma δ_t Δ_t * mvnAxisG δ_t Δ_t
      have hsplit := (mvnOriginGeodesic_rankOne_split hu x₁ b₁ hLQ_symm hLP hPL t).2
      dsimp only at hsplit
      refine ⟨(mvnOriginGeodesic t (WithLp.toLp 2 fun _ : Unit ↦ x₁)
        (Matrix.of fun _ _ : Unit ↦ b₁)).1 () * ‖μ_t‖⁻¹, ?_⟩
      change (mvnOriginGeodesic t (x₁ • u) (b₁ • P + L_Q)).1 = _
      rw [hsplit]; dsimp [u]; rw [smul_smul]

/-- **Existence of closed-form straight-line origin geodesics for eigenspace-aligned targets**:
whenever `S_t.PosDef` and `μ_t` lies in an eigenspace of `S_t`, there exists symmetric `(x, B)`
connecting `(0, 1)` to `(μ_t, S_t)` while traveling along `ℝ ∙ μ_t`. -/
theorem exists_eigenspaceAligned_geodesic {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef)
    (μ_t : EuclideanSpace ℝ ι) {lam : ℝ} (heig : S_t.toEuclideanLin μ_t = lam • μ_t) :
    ∃ (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ),
      B.IsSymm ∧ mvnOriginGeodesic 1 x B = (μ_t, S_t) ∧
      ∀ t : ℝ, ∃ c : ℝ, (mvnOriginGeodesic t x B).1 = c • μ_t := by
  obtain ⟨hB, h1, hline⟩ := mvnOriginGeodesic_mvnEigenspaceAlignedVelocity_one hS_t μ_t heig
  exact ⟨(mvnEigenspaceAlignedVelocity S_t μ_t lam).1,
    (mvnEigenspaceAlignedVelocity S_t μ_t lam).2, hB, h1, hline⟩

/-- **General basepoint eigenspace-aligned boundary-value theorem**: if the whitened target mean
`(mvnOriginTarget μ₀ S₀ R μ₁ S₁).1` is an eigenvector of `(mvnOriginTarget μ₀ S₀ R μ₁ S₁).2`,
then there exists symmetric `(x, B)` with `mvnGeodesicFrom μ₀ S₀ R 1 x B = (μ₁, S₁)`. -/
theorem exists_eigenspaceAligned_geodesicFrom (μ₀ : EuclideanSpace ℝ ι)
    {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    (μ₁ : EuclideanSpace ℝ ι) {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) {lam : ℝ}
    (heig : (mvnOriginTarget μ₀ S₀ R μ₁ S₁).2.toEuclideanLin (mvnOriginTarget μ₀ S₀ R μ₁ S₁).1 =
      lam • (mvnOriginTarget μ₀ S₀ R μ₁ S₁).1) :
    ∃ (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ),
      B.IsSymm ∧ mvnGeodesicFrom μ₀ S₀ R 1 x B = (μ₁, S₁) := by
  obtain ⟨x, B, hB, h1, _⟩ := exists_eigenspaceAligned_geodesic
    (posDef_mvnOriginTarget_snd μ₀ hS₀ hR μ₁ hS₁) (mvnOriginTarget μ₀ S₀ R μ₁ S₁).1 heig
  exact ⟨x, B, hB, (mvnGeodesicFrom_eq_target_iff μ₀ hS₀ hR x B μ₁ S₁).mpr h1⟩

end EigenspaceAlignedUnification

end Papers.arxiv_2306_01278

end
