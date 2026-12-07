module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naoki Marumo, Takeru Matsuda, and Yuto Miyatake, "Modelling the discretization error of initial
value problems using the Wishart distribution", arXiv:2306.04084 (v2),
https://arxiv.org/abs/2306.04084v2. Original paper copyright (c) 2023 Naoki Marumo, Takeru Matsuda,
and Yuto Miyatake, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_04084.WishartModel
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import TauCeti.Probability.Distributions.Gaussian.Affine
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# 2D Confidence Ellipses, Loewner Monotonicity, and `χ²_2` Coverage (`arXiv:2306.04084v2`)

Formalization of the 2D coordinate projections, Mahalanobis confidence ellipses, Loewner
monotonicity ellipse-embracing geometry, `χ²_2` coverage probability, and rotated parametric
ellipses from Section 4 (lines 624–768, Figure 1, and Table 1) of Naoki Marumo, Takeru Matsuda,
and Yuto Miyatake, *Modelling the discretization error of initial value problems using the Wishart
distribution* (`arXiv:2306.04084v2`, <https://arxiv.org/abs/2306.04084v2>).

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_04084`.

* **2D principal submatrices and Gaussian coordinate marginals**:
  `submatrix2x2`, `submatrix2x2_def`, `submatrix2x2_apply`, `submatrix2x2_eq_submatrix`,
  `isSymm_submatrix2x2`, `posSemidef_submatrix2x2`, `posDef_submatrix2x2`, `submatrix2x2_mono`,
  `coordProj2`, `coordProj2_def`, `coordProj2_apply`, `continuous_coordProj2`,
  `measurable_coordProj2`, `map_coordProj2_multivariateGaussian`,
  `hasLaw_coordProj2_multivariateGaussian`.
* **Mahalanobis confidence ellipses and Loewner embracing**:
  `confidenceEllipse`, `confidenceEllipse_def`, `mem_confidenceEllipse_iff`,
  `mem_confidenceEllipse_iff_mahalanobisForm`, `mem_confidenceEllipse_iff_mahalanobisSq`,
  `confidenceEllipse_mono_level`, `confidenceEllipse_subset_of_le`,
  `le_of_confidenceEllipse_subset`, `confidenceEllipse_subset_iff_le`,
  `confidenceEllipse_submatrix2x2_subset_of_isBlockLoewnerMonotone`.
* **Exact 2D `χ²_2` coverage probabilities**:
  `measureReal_confidenceEllipse_multivariateGaussian`,
  `measureReal_confidenceEllipse_submatrix2x2_multivariateGaussian`.
* **Rotated parametric ellipses**:
  `rot2x2`, `rot2x2_def`, `rot2x2_apply`, `rot2x2_apply_zero_zero`, `rot2x2_apply_zero_one`,
  `rot2x2_apply_one_zero`, `rot2x2_apply_one_one`, `rot2x2_mul_transpose`, `transpose_mul_rot2x2`,
  `confidenceEllipseBoundary`, `confidenceEllipseBoundary_def`,
  `mem_confidenceEllipseBoundary_iff`, `confidenceEllipseBoundary_subset_confidenceEllipse`,
  `posDef_rot2x2_mul_diagonal_mul_transpose`, `mem_confidenceEllipseBoundary_one_iff_rotated`,
  `mem_confidenceEllipse_one_iff_rotated`, `mem_confidenceEllipse_one_of_rotated`.

## Source correspondence

* `arxiv_v2.tex` (`arXiv:2306.04084v2`, Section 4, lines 624–768):
  * Lines 625–627 (2D coordinate projection of `3 × 3` covariances): `submatrix2x2`,
    `coordProj2`, `map_coordProj2_multivariateGaussian`, `hasLaw_coordProj2_multivariateGaussian`.
  * Lines 628, 632 (68% and 95% confidence ellipses):
    `mem_confidenceEllipse_iff_mahalanobisForm`, `mem_confidenceEllipse_iff_mahalanobisSq`,
    `measureReal_confidenceEllipse_multivariateGaussian`,
    `measureReal_confidenceEllipse_submatrix2x2_multivariateGaussian`.
  * Lines 634–635 (monotonicity / ellipse embracing across time blocks):
    `confidenceEllipse`, `confidenceEllipse_subset_of_le`, `le_of_confidenceEllipse_subset`,
    `confidenceEllipse_subset_iff_le`,
    `confidenceEllipse_submatrix2x2_subset_of_isBlockLoewnerMonotone`.
  * Figure `\ref{fig:deq_kepler}` (lines 650–754, rotated parametric ellipses):
    `rot2x2`, `confidenceEllipseBoundary`, `mem_confidenceEllipseBoundary_one_iff_rotated`,
    `mem_confidenceEllipse_one_iff_rotated`, `mem_confidenceEllipse_one_of_rotated`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_04084

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

/-! ### 1. 2D Principal Submatrices and Gaussian Coordinate Marginals -/

section Submatrix2x2

/-- Principal `2 × 2` coordinate submatrix of a `p × p` real matrix along coordinates `(a, b)`.
-/
def submatrix2x2 {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (a b : Fin p) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j : Fin 2 ↦ M (if i = 0 then a else b) (if j = 0 then a else b))

/-- Definitional unfolding of `submatrix2x2`. -/
theorem submatrix2x2_def {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (a b : Fin p) :
    submatrix2x2 M a b =
      Matrix.of (fun i j : Fin 2 ↦ M (if i = 0 then a else b) (if j = 0 then a else b)) :=
  (rfl)

/-- Entrywise evaluation of `submatrix2x2`. -/
@[simp, grind =]
theorem submatrix2x2_apply {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (a b : Fin p)
    (i j : Fin 2) :
    submatrix2x2 M a b i j = M (if i = 0 then a else b) (if j = 0 then a else b) :=
  (rfl)

/-- Expression of `submatrix2x2` as `Matrix.submatrix`. -/
theorem submatrix2x2_eq_submatrix {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (a b : Fin p) :
    submatrix2x2 M a b =
      M.submatrix (fun i : Fin 2 ↦ if i = 0 then a else b)
        (fun i : Fin 2 ↦ if i = 0 then a else b) := by
  ext i j
  rfl

/-- Symmetry preservation under `2 × 2` principal coordinate projection. -/
theorem isSymm_submatrix2x2 {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm)
    (a b : Fin p) :
    (submatrix2x2 M a b).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, submatrix2x2_apply]
  exact hM.apply _ _

/-- Positive semidefiniteness preservation under `2 × 2` principal coordinate projection. -/
theorem posSemidef_submatrix2x2 {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef)
    (a b : Fin p) :
    (submatrix2x2 M a b).PosSemidef := by
  rw [submatrix2x2_eq_submatrix]
  exact hM.submatrix (fun i : Fin 2 ↦ if i = 0 then a else b)

/-- Positive definiteness preservation under `2 × 2` principal coordinate projection onto distinct
coordinates `a ≠ b`. -/
theorem posDef_submatrix2x2 {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef)
    {a b : Fin p} (hab : a ≠ b) :
    (submatrix2x2 M a b).PosDef := by
  rw [submatrix2x2_eq_submatrix]
  refine hM.submatrix (fun i j hij ↦ ?_)
  fin_cases i <;> fin_cases j <;> simp_all

/-- Loewner monotonicity of `2 × 2` principal coordinate projection. -/
theorem submatrix2x2_mono {p : ℕ} {M₁ M₂ : Matrix (Fin p) (Fin p) ℝ} (hle : M₁ ≤ M₂)
    (a b : Fin p) :
    submatrix2x2 M₁ a b ≤ submatrix2x2 M₂ a b := by
  rw [Matrix.le_iff]
  have hsub : submatrix2x2 M₂ a b - submatrix2x2 M₁ a b = submatrix2x2 (M₂ - M₁) a b := by
    ext i j
    simp
  rw [hsub]
  exact posSemidef_submatrix2x2 (Matrix.le_iff.mp hle) a b

/-- Linear projection of a `p`-dimensional Euclidean vector onto the coordinate pair `(a, b)`. -/
def coordProj2 {p : ℕ} (a b : Fin p) :
    EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i : Fin 2 ↦ x (if i = 0 then a else b))
  map_add' x y := by
    ext i
    simp
  map_smul' c x := by
    ext i
    simp

/-- Definitional unfolding of `coordProj2` as a function on `EuclideanSpace ℝ (Fin p)`. -/
theorem coordProj2_def {p : ℕ} (a b : Fin p) :
    ⇑(coordProj2 a b) = fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ x (if i = 0 then a else b)) :=
  (rfl)

/-- Pointwise evaluation of `coordProj2`. -/
@[simp, grind =]
theorem coordProj2_apply {p : ℕ} (a b : Fin p) (x : EuclideanSpace ℝ (Fin p)) :
    coordProj2 a b x = WithLp.toLp 2 (fun i : Fin 2 ↦ x (if i = 0 then a else b)) :=
  (rfl)

/-- Continuity of `coordProj2`. -/
@[fun_prop]
theorem continuous_coordProj2 {p : ℕ} (a b : Fin p) : Continuous (coordProj2 a b) := by
  rw [coordProj2_def]
  fun_prop

/-- Measurability of `coordProj2`. -/
@[fun_prop]
theorem measurable_coordProj2 {p : ℕ} (a b : Fin p) : Measurable (coordProj2 a b) :=
  (continuous_coordProj2 a b).measurable

/-- Pushforward of a `p`-dimensional multivariate Gaussian measure under the 2D coordinate
projection `coordProj2 a b`. -/
theorem map_coordProj2_multivariateGaussian {p : ℕ} (m : EuclideanSpace ℝ (Fin p))
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) (a b : Fin p) :
    (multivariateGaussian m M).map (coordProj2 a b) =
      multivariateGaussian (coordProj2 a b m) (submatrix2x2 M a b) := by
  have h := TauCeti.Probability.map_comp_multivariateGaussian m hM
    (fun i : Fin 2 ↦ if i = 0 then a else b)
  rwa [← coordProj2_def a b, ← coordProj2_apply a b m, ← submatrix2x2_eq_submatrix] at h

/-- Random-vector `HasLaw` marginalization of a `p`-dimensional Gaussian vector onto the 2D
coordinate pair `(a, b)`. -/
theorem hasLaw_coordProj2_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {X : Ω → EuclideanSpace ℝ (Fin p)} {m : EuclideanSpace ℝ (Fin p)}
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m M) P) (a b : Fin p) :
    HasLaw (fun ω ↦ coordProj2 a b (X ω))
      (multivariateGaussian (coordProj2 a b m) (submatrix2x2 M a b)) P :=
  (HasLaw.mk (measurable_coordProj2 a b).aemeasurable
    (map_coordProj2_multivariateGaussian m hM a b)).fun_comp hX

end Submatrix2x2

/-! ### 2. Mahalanobis Confidence Ellipses and Loewner Monotonicity -/

section ConfidenceEllipse

/-- Closed Mahalanobis confidence ellipse `{v : Fin 2 → ℝ | v ⬝ᵥ (M⁻¹ *ᵥ v) ≤ c}` associated
with a `2 × 2` covariance matrix `M` and level `c : ℝ`. -/
def confidenceEllipse (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) : Set (Fin 2 → ℝ) :=
  {v : Fin 2 → ℝ | v ⬝ᵥ (M⁻¹ *ᵥ v) ≤ c}

/-- Definitional unfolding of `confidenceEllipse`. -/
theorem confidenceEllipse_def (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    confidenceEllipse M c = {v : Fin 2 → ℝ | v ⬝ᵥ (M⁻¹ *ᵥ v) ≤ c} :=
  (rfl)

/-- Membership characterization for `confidenceEllipse`. -/
@[simp, grind =]
theorem mem_confidenceEllipse_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : Fin 2 → ℝ) :
    v ∈ confidenceEllipse M c ↔ v ⬝ᵥ (M⁻¹ *ᵥ v) ≤ c :=
  Iff.rfl

private lemma dotProduct_inv_mulVec_eq_mahalanobisForm (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin 2 → ℝ) :
    v ⬝ᵥ (M⁻¹ *ᵥ v) = ProbabilityTheory.mahalanobisForm M (WithLp.toLp 2 v) := by
  rw [ProbabilityTheory.mahalanobisForm_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Membership in `confidenceEllipse M c` expressed via `ProbabilityTheory.mahalanobisForm`. -/
theorem mem_confidenceEllipse_iff_mahalanobisForm (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (v : Fin 2 → ℝ) :
    v ∈ confidenceEllipse M c ↔ ProbabilityTheory.mahalanobisForm M (WithLp.toLp 2 v) ≤ c := by
  rw [mem_confidenceEllipse_iff, dotProduct_inv_mulVec_eq_mahalanobisForm]

/-- Membership in `confidenceEllipse M c` expressed via `ProbabilityTheory.mahalanobisSq`. -/
theorem mem_confidenceEllipse_iff_mahalanobisSq (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (v : Fin 2 → ℝ) :
    v ∈ confidenceEllipse M c ↔
      ProbabilityTheory.mahalanobisSq 0 M (WithLp.toLp 2 v) ≤ c := by
  rw [mem_confidenceEllipse_iff_mahalanobisForm,
    ProbabilityTheory.mahalanobisSq_eq_mahalanobisForm, sub_zero]

/-- Monotonicity of `confidenceEllipse` with respect to the level parameter `c`. -/
theorem confidenceEllipse_mono_level (M : Matrix (Fin 2) (Fin 2) ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    confidenceEllipse M c₁ ⊆ confidenceEllipse M c₂ :=
  fun _ hv ↦ le_trans hv hc

private lemma dotProduct_inv_mulVec_le_of_le {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hM₁ : M₁.PosDef) (hle : M₁ ≤ M₂) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (M₂⁻¹ *ᵥ v) ≤ v ⬝ᵥ (M₁⁻¹ *ᵥ v) := by
  have hinv : M₂⁻¹ ≤ M₁⁻¹ := hM₁.inv_le_inv hle
  have hpsd : (M₁⁻¹ - M₂⁻¹).PosSemidef := Matrix.le_iff.mp hinv
  have hnonneg : 0 ≤ v ⬝ᵥ ((M₁⁻¹ - M₂⁻¹) *ᵥ v) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnonneg
  exact hnonneg

/-- **Loewner Monotonicity Ellipse-Embracing Theorem (forward direction)**: if `M₁` is positive
definite, `M₁ ≤ M₂` in the Loewner order, and `0 ≤ c`, then the confidence ellipse of `M₂` at
level `c` embraces the confidence ellipse of `M₁` at level `c`. -/
theorem confidenceEllipse_subset_of_le {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hM₁ : M₁.PosDef) (hle : M₁ ≤ M₂) {c : ℝ} (hc : 0 ≤ c) :
    confidenceEllipse M₁ c ⊆ confidenceEllipse M₂ c := by
  intro v hv
  rw [mem_confidenceEllipse_iff] at hv ⊢
  have hquad := dotProduct_inv_mulVec_le_of_le hM₁ hle v
  rcases lt_or_eq_of_le hc with _ | rfl
  · exact hquad.trans hv
  · exact hquad.trans hv

private lemma posDef_inv_inv_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    (A⁻¹)⁻¹ = A := by
  let _ : Invertible A := hA.isUnit.invertible
  exact Matrix.inv_inv_of_invertible A

/-- **Loewner Monotonicity Ellipse-Embracing Theorem (converse direction)**: if `M₁` and `M₂` are
positive definite `2 × 2` matrices and `confidenceEllipse M₁ 1 ⊆ confidenceEllipse M₂ 1`, then
`M₁ ≤ M₂` in the Loewner order. -/
theorem le_of_confidenceEllipse_subset {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef)
    (hsub : confidenceEllipse M₁ 1 ⊆ confidenceEllipse M₂ 1) :
    M₁ ≤ M₂ := by
  have hinv_le : M₂⁻¹ ≤ M₁⁻¹ := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hM₁.inv.isHermitian.sub hM₂.inv.isHermitian) fun v ↦ ?_
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    by_cases hv : v = 0
    · subst hv
      simp
    · set q : ℝ := v ⬝ᵥ (M₁⁻¹ *ᵥ v)
      have hq : 0 < q := by
        simpa only [q, star_trivial] using hM₁.inv.dotProduct_mulVec_pos hv
      set s : ℝ := Real.sqrt q
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
      have hs_sq : s * s = q := Real.mul_self_sqrt hq.le
      set w : Fin 2 → ℝ := s⁻¹ • v
      have hw₁ : w ∈ confidenceEllipse M₁ 1 := by
        rw [mem_confidenceEllipse_iff]
        have hquad : w ⬝ᵥ (M₁⁻¹ *ᵥ w) = s⁻¹ * (s⁻¹ * q) := by
          simp only [w, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, q]
        rw [hquad]
        have h1 : s⁻¹ * (s⁻¹ * q) = 1 := by
          rw [← hs_sq]
          field_simp
        exact h1.le
      have hw₂ := hsub hw₁
      rw [mem_confidenceEllipse_iff] at hw₂
      have hquad₂ : w ⬝ᵥ (M₂⁻¹ *ᵥ w) = s⁻¹ * (s⁻¹ * (v ⬝ᵥ (M₂⁻¹ *ᵥ v))) := by
        simp only [w, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [hquad₂] at hw₂
      have hmul : s * (s * (s⁻¹ * (s⁻¹ * (v ⬝ᵥ (M₂⁻¹ *ᵥ v))))) ≤ s * (s * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw₂ hs_pos.le) hs_pos.le
      have hleft : s * (s * (s⁻¹ * (s⁻¹ * (v ⬝ᵥ (M₂⁻¹ *ᵥ v))))) = v ⬝ᵥ (M₂⁻¹ *ᵥ v) := by
        field_simp
      rw [hleft, mul_one, hs_sq] at hmul
      exact hmul
  have hle := hM₂.inv.inv_le_inv hinv_le
  rwa [posDef_inv_inv_two hM₁, posDef_inv_inv_two hM₂] at hle

/-- **Loewner Monotonicity Ellipse-Embracing Equivalence**: for positive definite `2 × 2`
matrices `M₁` and `M₂` and positive level `0 < c`,
`confidenceEllipse M₁ c ⊆ confidenceEllipse M₂ c` if and only if `M₁ ≤ M₂` in the Loewner order.
-/
theorem confidenceEllipse_subset_iff_le {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) {c : ℝ} (hc : 0 < c) :
    confidenceEllipse M₁ c ⊆ confidenceEllipse M₂ c ↔ M₁ ≤ M₂ := by
  refine ⟨fun hsub ↦ le_of_confidenceEllipse_subset hM₁ hM₂ fun w hw ↦ ?_,
    fun hle ↦ confidenceEllipse_subset_of_le hM₁ hle hc.le⟩
  rw [mem_confidenceEllipse_iff] at hw ⊢
  set v : Fin 2 → ℝ := Real.sqrt c • w
  have hv₁ : v ∈ confidenceEllipse M₁ c := by
    rw [mem_confidenceEllipse_iff]
    have hq : v ⬝ᵥ (M₁⁻¹ *ᵥ v) = c * (w ⬝ᵥ (M₁⁻¹ *ᵥ w)) := by
      simp only [v, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        ← mul_assoc, Real.mul_self_sqrt hc.le]
    rw [hq]
    exact mul_le_of_le_one_right hc.le hw
  have hv₂ := hsub hv₁
  rw [mem_confidenceEllipse_iff] at hv₂
  have hq₂ : v ⬝ᵥ (M₂⁻¹ *ᵥ v) = c * (w ⬝ᵥ (M₂⁻¹ *ᵥ w)) := by
    simp only [v, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      ← mul_assoc, Real.mul_self_sqrt hc.le]
  rw [hq₂] at hv₂
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using hv₂) hc

/-- **Projected Confidence Ellipse Embracing Along Block-Monotone Discretization Error**:
for any `Γ.PosDef`, `IsBlockLoewnerMonotone Sigma`, distinct coordinates `a ≠ b`, time block
indices `i ≤ j`, and level `0 ≤ c`, the `2 × 2` projected confidence ellipse at block `j`
embraces the `2 × 2` projected confidence ellipse at block `i`. -/
theorem confidenceEllipse_submatrix2x2_subset_of_isBlockLoewnerMonotone {p n : ℕ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {Sigma : Fin n → Matrix (Fin p) (Fin p) ℝ} (hSigma : IsBlockLoewnerMonotone Sigma)
    {a b : Fin p} (hab : a ≠ b) {i j : Fin n} (hij : i ≤ j) {c : ℝ} (hc : 0 ≤ c) :
    confidenceEllipse (submatrix2x2 (Γ + Sigma i) a b) c ⊆
      confidenceEllipse (submatrix2x2 (Γ + Sigma j) a b) c := by
  obtain ⟨hpsd, hmono⟩ := (isBlockLoewnerMonotone_iff Sigma).mp hSigma
  have hQi : (Γ + Sigma i).PosDef := hΓ.add_posSemidef (hpsd i)
  have hsub_pd : (submatrix2x2 (Γ + Sigma i) a b).PosDef := posDef_submatrix2x2 hQi hab
  have hle : submatrix2x2 (Γ + Sigma i) a b ≤ submatrix2x2 (Γ + Sigma j) a b :=
    submatrix2x2_mono (add_le_add_right (hmono i j hij) Γ) a b
  exact confidenceEllipse_subset_of_le hsub_pd hle hc

end ConfidenceEllipse

/-! ### 3. Exact 2D `χ²_2` Coverage Probability -/

section CoverageProbability

/-- **Exact 2D `χ²_2` coverage probability of a Mahalanobis confidence ellipse**: if `X` has
bivariate Gaussian law `N_2(0, M)` with `M.PosDef` under `P`, then for every level `0 ≤ c`, the
probability that `X` falls in `confidenceEllipse M c` equals `1 - Real.exp (-c / 2)`. -/
theorem measureReal_confidenceEllipse_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 2)} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosDef) (hX : HasLaw X (multivariateGaussian 0 M) P) {c : ℝ} (hc : 0 ≤ c) :
    P.real {ω | (X ω).ofLp ∈ confidenceEllipse M c} = 1 - Real.exp (-c / 2) := by
  let Y : Ω → ℝ := fun ω ↦ ProbabilityTheory.mahalanobisDist M 0 (X ω) ^ 2
  have hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure 2) P := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      ProbabilityTheory.hasLaw_mahalanobisDist_sq_multivariateGaussian hM hX
  have hset : {ω | (X ω).ofLp ∈ confidenceEllipse M c} = Y ⁻¹' Set.Iic c := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, Y]
    rw [mem_confidenceEllipse_iff_mahalanobisForm, WithLp.toLp_ofLp,
      ProbabilityTheory.sq_mahalanobisDist hM, sub_zero]
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 2) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2)
  rw [hset, ← MeasureTheory.map_measureReal_apply_of_aemeasurable hY.aemeasurable
    measurableSet_Iic, hY.map_eq, ← ProbabilityTheory.cdf_eq_real,
    TauCeti.Probability.chiSquaredMeasure_two,
    ProbabilityTheory.cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1 / 2) c]
  split_ifs
  congr 2
  ring

/-- **Marginal 2D `χ²_2` coverage probability along distinct coordinates**: if `Z` is a centered
`p`-dimensional Gaussian `N_p(0, Q)` with `Q.PosDef` under `P`, and `a ≠ b` are distinct
coordinates, then the probability that the 2D projection `(Z_a, Z_b)` lies in
`confidenceEllipse (submatrix2x2 Q a b) c` equals `1 - Real.exp (-c / 2)` for every `0 ≤ c`. -/
theorem measureReal_confidenceEllipse_submatrix2x2_multivariateGaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef) (hZ : HasLaw Z (multivariateGaussian 0 Q) P)
    {a b : Fin p} (hab : a ≠ b) {c : ℝ} (hc : 0 ≤ c) :
    P.real {ω | (coordProj2 a b (Z ω)).ofLp ∈ confidenceEllipse (submatrix2x2 Q a b) c} =
      1 - Real.exp (-c / 2) := by
  have hproj : HasLaw (fun ω ↦ coordProj2 a b (Z ω))
      (multivariateGaussian 0 (submatrix2x2 Q a b)) P := by
    simpa only [map_zero] using hasLaw_coordProj2_multivariateGaussian hQ.posSemidef hZ a b
  exact measureReal_confidenceEllipse_multivariateGaussian (posDef_submatrix2x2 hQ hab) hproj hc

end CoverageProbability

/-! ### 4. Rotated Parametric Confidence Ellipses -/

section RotatedEllipse

/-- Planar counterclockwise rotation matrix by angle `θ : ℝ`:
`[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
def rot2x2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ))

/-- Definitional unfolding of `rot2x2`. -/
theorem rot2x2_def (θ : ℝ) :
    rot2x2 θ =
      Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
        else (if j = 0 then Real.sin θ else Real.cos θ)) :=
  (rfl)

/-- Entrywise evaluation of `rot2x2`. -/
@[simp, grind =]
theorem rot2x2_apply (θ : ℝ) (i j : Fin 2) :
    rot2x2 θ i j =
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ) :=
  (rfl)

/-- `(0, 0)` entry of `rot2x2 θ`. -/
theorem rot2x2_apply_zero_zero (θ : ℝ) : rot2x2 θ 0 0 = Real.cos θ :=
  (rfl)

/-- `(0, 1)` entry of `rot2x2 θ`. -/
theorem rot2x2_apply_zero_one (θ : ℝ) : rot2x2 θ 0 1 = -Real.sin θ :=
  (rfl)

/-- `(1, 0)` entry of `rot2x2 θ`. -/
theorem rot2x2_apply_one_zero (θ : ℝ) : rot2x2 θ 1 0 = Real.sin θ :=
  (rfl)

/-- `(1, 1)` entry of `rot2x2 θ`. -/
theorem rot2x2_apply_one_one (θ : ℝ) : rot2x2 θ 1 1 = Real.cos θ :=
  (rfl)

/-- Orthogonality of `rot2x2 θ`: `rot2x2 θ * (rot2x2 θ)ᵀ = 1`. -/
theorem rot2x2_mul_transpose (θ : ℝ) : rot2x2 θ * (rot2x2 θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simpa only [← sq] using Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · simpa only [← sq] using Real.sin_sq_add_cos_sq θ

/-- Orthogonality of `rot2x2 θ`: `(rot2x2 θ)ᵀ * rot2x2 θ = 1`. -/
theorem transpose_mul_rot2x2 (θ : ℝ) : (rot2x2 θ)ᵀ * rot2x2 θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simpa only [← sq] using Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · simpa only [← sq] using Real.sin_sq_add_cos_sq θ

/-- Boundary curve `{v : Fin 2 → ℝ | v ⬝ᵥ (M⁻¹ *ᵥ v) = c}` of the Mahalanobis confidence ellipse
at level `c : ℝ`. -/
def confidenceEllipseBoundary (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) : Set (Fin 2 → ℝ) :=
  {v : Fin 2 → ℝ | v ⬝ᵥ (M⁻¹ *ᵥ v) = c}

/-- Definitional unfolding of `confidenceEllipseBoundary`. -/
theorem confidenceEllipseBoundary_def (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    confidenceEllipseBoundary M c = {v : Fin 2 → ℝ | v ⬝ᵥ (M⁻¹ *ᵥ v) = c} :=
  (rfl)

/-- Membership characterization for `confidenceEllipseBoundary`. -/
@[simp, grind =]
theorem mem_confidenceEllipseBoundary_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (v : Fin 2 → ℝ) :
    v ∈ confidenceEllipseBoundary M c ↔ v ⬝ᵥ (M⁻¹ *ᵥ v) = c :=
  Iff.rfl

/-- Every point on `confidenceEllipseBoundary M c` belongs to `confidenceEllipse M c`. -/
theorem confidenceEllipseBoundary_subset_confidenceEllipse (M : Matrix (Fin 2) (Fin 2) ℝ)
    (c : ℝ) :
    confidenceEllipseBoundary M c ⊆ confidenceEllipse M c :=
  fun _ hv ↦ le_of_eq hv

private lemma diag_sq_posDef {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then a ^ 2 else b ^ 2)).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  intro k
  fin_cases k <;> positivity

/-- Positive definiteness of a rotated diagonal covariance matrix
`rot2x2 θ * diag(a², b²) * (rot2x2 θ)ᵀ` for `0 < a` and `0 < b`. -/
theorem posDef_rot2x2_mul_diagonal_mul_transpose (θ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (rot2x2 θ * Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then a ^ 2 else b ^ 2) *
      (rot2x2 θ)ᵀ).PosDef := by
  have hD : (Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then a ^ 2 else b ^ 2)).PosDef :=
    diag_sq_posDef ha hb
  have hinj : Function.Injective (rot2x2 θ).vecMul := by
    intro u₁ u₂ hu
    have h1 := congrArg (fun w ↦ w ᵥ* (rot2x2 θ)ᵀ) hu
    simpa only [Matrix.vecMul_vecMul, rot2x2_mul_transpose, Matrix.vecMul_one] using h1
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same hinj

private lemma inv_rot2x2_mul_diagonal_mul_transpose (θ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (rot2x2 θ * Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then a ^ 2 else b ^ 2) *
        (rot2x2 θ)ᵀ)⁻¹ =
      rot2x2 θ * Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (a ^ 2)⁻¹ else (b ^ 2)⁻¹) *
        (rot2x2 θ)ᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  set D := Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then a ^ 2 else b ^ 2)
  set Dinv := Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (a ^ 2)⁻¹ else (b ^ 2)⁻¹)
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    fin_cases k
    · simp [mul_inv_cancel₀ (sq_pos_of_pos ha).ne']
    · simp [mul_inv_cancel₀ (sq_pos_of_pos hb).ne']
  calc (rot2x2 θ * D * (rot2x2 θ)ᵀ) * (rot2x2 θ * Dinv * (rot2x2 θ)ᵀ)
      = rot2x2 θ * D * ((rot2x2 θ)ᵀ * rot2x2 θ) * Dinv * (rot2x2 θ)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = rot2x2 θ * (D * Dinv) * (rot2x2 θ)ᵀ := by
        rw [transpose_mul_rot2x2, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hDD, Matrix.mul_one, rot2x2_mul_transpose]

private lemma quadForm_rot2x2_mul_diagonal_mul_transpose (θ : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (v : Fin 2 → ℝ) :
    let M := rot2x2 θ * Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then a ^ 2 else b ^ 2) *
      (rot2x2 θ)ᵀ
    let u₀ := Real.cos θ * v 0 + Real.sin θ * v 1
    let u₁ := -Real.sin θ * v 0 + Real.cos θ * v 1
    v ⬝ᵥ (M⁻¹ *ᵥ v) = (u₀ / a) ^ 2 + (u₁ / b) ^ 2 := by
  intro M u₀ u₁
  rw [inv_rot2x2_mul_diagonal_mul_transpose θ ha hb]
  set Dinv := Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (a ^ 2)⁻¹ else (b ^ 2)⁻¹)
  have hmul : (rot2x2 θ * Dinv * (rot2x2 θ)ᵀ) *ᵥ v =
      rot2x2 θ *ᵥ (Dinv *ᵥ ((rot2x2 θ)ᵀ *ᵥ v)) := by
    simp only [← Matrix.mulVec_mulVec]
  have hdot : v ⬝ᵥ (rot2x2 θ *ᵥ (Dinv *ᵥ ((rot2x2 θ)ᵀ *ᵥ v))) =
      ((rot2x2 θ)ᵀ *ᵥ v) ⬝ᵥ (Dinv *ᵥ ((rot2x2 θ)ᵀ *ᵥ v)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hmul, hdot]
  have hu0 : ((rot2x2 θ)ᵀ *ᵥ v) 0 = u₀ := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u₀]
  have hu1 : ((rot2x2 θ)ᵀ *ᵥ v) 1 = u₁ := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u₁]
  simp only [dotProduct, Fin.sum_univ_two, hu0, hu1, Dinv, Matrix.mulVec_diagonal,
    ite_true, ite_false, one_ne_zero]
  ring

private lemma exists_cos_sin_of_sq_add_sq_eq_one {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = x ∧ Real.sin φ = y := by
  let z : ℂ := ⟨x, y⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [z, hxy]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz_norm
    exact zero_ne_one hz_norm
  refine ⟨Complex.arg z, ?_, ?_⟩
  · have hc := Complex.cos_arg hz_ne
    simpa [z, hz_norm] using hc
  · have hs := Complex.sin_arg z
    simpa [z, hz_norm] using hs

private lemma rotated_coords_iff (θ a b : ℝ) (v : Fin 2 → ℝ) (φ : ℝ) :
    (v 0 = a * Real.cos φ * Real.cos θ - b * Real.sin φ * Real.sin θ ∧
        v 1 = a * Real.cos φ * Real.sin θ + b * Real.sin φ * Real.cos θ) ↔
      (Real.cos θ * v 0 + Real.sin θ * v 1 = a * Real.cos φ ∧
        -Real.sin θ * v 0 + Real.cos θ * v 1 = b * Real.sin φ) := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  constructor
  · rintro ⟨hv0, hv1⟩
    rw [hv0, hv1]
    constructor
    · calc Real.cos θ * (a * Real.cos φ * Real.cos θ - b * Real.sin φ * Real.sin θ) +
            Real.sin θ * (a * Real.cos φ * Real.sin θ + b * Real.sin φ * Real.cos θ)
          = a * Real.cos φ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = a * Real.cos φ := by rw [hcs, mul_one]
    · calc -Real.sin θ * (a * Real.cos φ * Real.cos θ - b * Real.sin φ * Real.sin θ) +
            Real.cos θ * (a * Real.cos φ * Real.sin θ + b * Real.sin φ * Real.cos θ)
          = b * Real.sin φ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = b * Real.sin φ := by rw [hcs, mul_one]
  · rintro ⟨hu0, hu1⟩
    constructor
    · calc v 0 = v 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hcs, mul_one]
        _ = (Real.cos θ * v 0 + Real.sin θ * v 1) * Real.cos θ -
            (-Real.sin θ * v 0 + Real.cos θ * v 1) * Real.sin θ := by ring
        _ = a * Real.cos φ * Real.cos θ - b * Real.sin φ * Real.sin θ := by rw [hu0, hu1]
    · calc v 1 = v 1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hcs, mul_one]
        _ = (Real.cos θ * v 0 + Real.sin θ * v 1) * Real.sin θ +
            (-Real.sin θ * v 0 + Real.cos θ * v 1) * Real.cos θ := by ring
        _ = a * Real.cos φ * Real.sin θ + b * Real.sin φ * Real.cos θ := by rw [hu0, hu1]

/-- **Rotated-Axes Parametric Ellipse Boundary Characterization**: for
`M = rot2x2 θ * diag(a², b²) * (rot2x2 θ)ᵀ` with `0 < a` and `0 < b`, `M` is positive definite and
`v ∈ confidenceEllipseBoundary M 1` if and only if `v` lies on the rotated parametric ellipse
`φ ↦ (a cos φ cos θ - b sin φ sin θ, a cos φ sin θ + b sin φ cos θ)`. -/
theorem mem_confidenceEllipseBoundary_one_iff_rotated (θ : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (v : Fin 2 → ℝ) :
    let M := rot2x2 θ * Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then a ^ 2 else b ^ 2) *
      (rot2x2 θ)ᵀ
    M.PosDef ∧
      (v ∈ confidenceEllipseBoundary M 1 ↔
        ∃ φ : ℝ,
          v 0 = a * Real.cos φ * Real.cos θ - b * Real.sin φ * Real.sin θ ∧
            v 1 = a * Real.cos φ * Real.sin θ + b * Real.sin φ * Real.cos θ) := by
  intro M
  refine ⟨posDef_rot2x2_mul_diagonal_mul_transpose θ ha hb, ?_⟩
  rw [mem_confidenceEllipseBoundary_iff, quadForm_rot2x2_mul_diagonal_mul_transpose θ ha hb v]
  set u₀ := Real.cos θ * v 0 + Real.sin θ * v 1
  set u₁ := -Real.sin θ * v 0 + Real.cos θ * v 1
  simp_rw [rotated_coords_iff θ a b v]
  constructor
  · intro hsum
    obtain ⟨φ, hc, hs⟩ := exists_cos_sin_of_sq_add_sq_eq_one hsum
    refine ⟨φ, ?_, ?_⟩
    · rw [hc, mul_div_cancel₀ _ ha.ne']
    · rw [hs, mul_div_cancel₀ _ hb.ne']
  · rintro ⟨φ, hu0, hu1⟩
    dsimp only [u₀, u₁]
    rw [hu0, hu1, mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ hb.ne']
    exact Real.cos_sq_add_sin_sq φ

/-- **Rotated-Axes Parametric Closed Ellipse Characterization**: for
`M = rot2x2 θ * diag(a², b²) * (rot2x2 θ)ᵀ` with `0 < a` and `0 < b`, `M` is positive definite and
`v ∈ confidenceEllipse M 1` if and only if `v = r • (a cos φ cos θ - b sin φ sin θ,
a cos φ sin θ + b sin φ cos θ)` for some radial factor `r ∈ Set.Icc 0 1` and angle `φ : ℝ`. -/
theorem mem_confidenceEllipse_one_iff_rotated (θ : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (v : Fin 2 → ℝ) :
    let M := rot2x2 θ * Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then a ^ 2 else b ^ 2) *
      (rot2x2 θ)ᵀ
    M.PosDef ∧
      (v ∈ confidenceEllipse M 1 ↔
        ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ φ : ℝ,
          v 0 = r * (a * Real.cos φ * Real.cos θ - b * Real.sin φ * Real.sin θ) ∧
            v 1 = r * (a * Real.cos φ * Real.sin θ + b * Real.sin φ * Real.cos θ)) := by
  intro M
  refine ⟨posDef_rot2x2_mul_diagonal_mul_transpose θ ha hb, ?_⟩
  rw [mem_confidenceEllipse_iff, quadForm_rot2x2_mul_diagonal_mul_transpose θ ha hb v]
  set u₀ := Real.cos θ * v 0 + Real.sin θ * v 1
  set u₁ := -Real.sin θ * v 0 + Real.cos θ * v 1
  constructor
  · intro hle
    set q : ℝ := (u₀ / a) ^ 2 + (u₁ / b) ^ 2
    have hq_nonneg : 0 ≤ q := by positivity
    set r : ℝ := Real.sqrt q
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg q, Real.sqrt_le_one.mpr hle⟩
    by_cases hr0 : r = 0
    · have hq0 : q = 0 := by
        have hsq : r ^ 2 = q := Real.sq_sqrt hq_nonneg
        rw [hr0, zero_pow two_ne_zero] at hsq
        exact hsq.symm
      have hu0_div : u₀ / a = 0 := by
        nlinarith [sq_nonneg (u₀ / a), sq_nonneg (u₁ / b)]
      have hu1_div : u₁ / b = 0 := by
        nlinarith [sq_nonneg (u₀ / a), sq_nonneg (u₁ / b)]
      have hu0 : u₀ = 0 := (div_eq_zero_iff.mp hu0_div).resolve_right ha.ne'
      have hu1 : u₁ = 0 := (div_eq_zero_iff.mp hu1_div).resolve_right hb.ne'
      have hv01 := (rotated_coords_iff θ 0 0 v 0).mpr (by simpa [u₀, u₁] using And.intro hu0 hu1)
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ?_, ?_⟩
      · simpa using hv01.1
      · simpa using hv01.2
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 (Ne.symm hr0)
      have hr_sq : r ^ 2 = q := Real.sq_sqrt hq_nonneg
      have hunit : ((u₀ / a) / r) ^ 2 + ((u₁ / b) / r) ^ 2 = 1 := by
        calc ((u₀ / a) / r) ^ 2 + ((u₁ / b) / r) ^ 2
            = q / r ^ 2 := by dsimp only [q]; ring
          _ = 1 := by rw [← hr_sq, div_self (sq_pos_of_pos hr_pos).ne']
      obtain ⟨φ, hc, hs⟩ := exists_cos_sin_of_sq_add_sq_eq_one hunit
      have hu0 : u₀ = (r * a) * Real.cos φ := by
        rw [hc]
        field_simp [ha.ne', hr_pos.ne']
      have hu1 : u₁ = (r * b) * Real.sin φ := by
        rw [hs]
        field_simp [hb.ne', hr_pos.ne']
      obtain ⟨hv0, hv1⟩ := (rotated_coords_iff θ (r * a) (r * b) v φ).mpr ⟨hu0, hu1⟩
      refine ⟨r, hr_mem, φ, ?_, ?_⟩
      · rw [hv0]
        ring
      · rw [hv1]
        ring
  · rintro ⟨r, hr, φ, hv0, hv1⟩
    have hv0' : v 0 = (r * a) * Real.cos φ * Real.cos θ - (r * b) * Real.sin φ * Real.sin θ := by
      rw [hv0]
      ring
    have hv1' : v 1 = (r * a) * Real.cos φ * Real.sin θ + (r * b) * Real.sin φ * Real.cos θ := by
      rw [hv1]
      ring
    obtain ⟨hu0, hu1⟩ := (rotated_coords_iff θ (r * a) (r * b) v φ).mp ⟨hv0', hv1'⟩
    have hu0' : u₀ = r * a * Real.cos φ := hu0
    have hu1' : u₁ = r * b * Real.sin φ := hu1
    have hcalc : (u₀ / a) ^ 2 + (u₁ / b) ^ 2 = r ^ 2 := by
      rw [hu0', hu1']
      have hdiv1 : r * a * Real.cos φ / a = r * Real.cos φ := by
        field_simp [ha.ne']
      have hdiv2 : r * b * Real.sin φ / b = r * Real.sin φ := by
        field_simp [hb.ne']
      rw [hdiv1, hdiv2]
      calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
          = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hcalc]
    nlinarith [hr.1, hr.2]

/-- Every point on the unscaled rotated parametric curve
`φ ↦ (a cos φ cos θ - b sin φ sin θ, a cos φ sin θ + b sin φ cos θ)` lies inside the closed
confidence ellipse `confidenceEllipse M 1`. -/
theorem mem_confidenceEllipse_one_of_rotated (θ : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (v : Fin 2 → ℝ)
    (hrot : ∃ φ : ℝ,
      v 0 = a * Real.cos φ * Real.cos θ - b * Real.sin φ * Real.sin θ ∧
        v 1 = a * Real.cos φ * Real.sin θ + b * Real.sin φ * Real.cos θ) :
    v ∈ confidenceEllipse
      (rot2x2 θ * Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then a ^ 2 else b ^ 2) *
        (rot2x2 θ)ᵀ) 1 :=
  confidenceEllipseBoundary_subset_confidenceEllipse _ 1
    ((mem_confidenceEllipseBoundary_one_iff_rotated θ ha hb v).2.mpr hrot)

end RotatedEllipse

end

end Papers.arxiv_2306_04084
