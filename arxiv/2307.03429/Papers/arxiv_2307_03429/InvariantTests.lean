
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, Simos Meintanis,
   "Mle-equivariance, data transformations and invariant tests of fit", arXiv:2307.03429,
   https://arxiv.org/abs/2307.03429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2307_03429.LikelihoodEquivariance

/-!
# Equivariant Estimators, Standardized Residuals, and Parameter-Free Tests

This module formalizes Section 3 of Matsui and Meintanis (`arXiv:2307.03429v1`): scale,
location–scale, multivariate affine, and root-type scale–shape equivariance of estimators, the
invariance of goodness-of-fit statistics formed from standardized observations, the self-stabilizing
property of the inverse root-type transformation (Remark 3.1), and the parameter-free null
distribution theorem (`c = \kappa = 1` without loss of generality).

## Main declarations

* `IsScaleEquivariant`, `IsScaleInvariantTest`, `IsPosScaleEquivariant`,
  `IsPosScaleInvariantTest`, `scaleStandardize`, `isScaleInvariantTest_comp_scaleStandardize`:
  scale equivariance and test invariance (Eq. (3.1)), with `_iff` unfolding theorems and
  positive-sample specializations.
* `IsLocationScaleEquivariant`, `IsLocationScaleInvariantTest`, `locScaleStandardize`,
  `isLocationScaleInvariantTest_comp_locScaleStandardize`: location–scale equivariance and test
  invariance (Eq. (3.2)), with `_iff` unfolding theorems.
* `IsAffineInvariantTest`: multivariate affine test invariance under `GL_p(ℝ)` (Section 3),
  with `isAffineInvariantTest_iff`.
* `IsScaleShapeEquivariant`, `IsRootTransformInvariantTest`, `scaleShapeStandardize`,
  `measurable_scaleShapeStandardize`: root-type equivariance (Eqs. (3.3)–(3.4)), MLE-standardized
  observations `\widehat{Y}_j = (X_j / \widehat{c}_n)^{\widehat{\kappa}_n}` (Eq. (3.5)), and test
  invariance `T_n(a X_1^{1/b}, …, a X_n^{1/b}) = T_n(X_1, …, X_n)` (Eq. (3.6)).
* `scaleShapeStandardize_sampleRootTransform`,
  `isRootTransformInvariantTest_comp_scaleShapeStandardize`,
  `isScaleEquivariant_of_isScaleShapeEquivariant`,
  `isScaleInvariantTest_of_isRootTransformInvariantTest`: invariance of `\widehat{Y}_j` and any
  statistic `ψ(\widehat{Y})`, plus specialization to scale equivariance and invariance at `b = 1`.
* `scaleShapeStandardize_eq_sampleRootTransform`, `cHat_scaleShapeStandardize_eq_one`, and
  `kappaHat_scaleShapeStandardize_eq_one`: Remark 3.1 showing `\widehat{Y}` is the inverse of
  the root-type transformation at
  `(a, b) = (\widehat{c}_n^{-\widehat{\kappa}_n}, \widehat{\kappa}_n^{-1})`
  and satisfies `\widehat{c}_n(\widehat{Y}) = 1` and `\widehat{\kappa}_n(\widehat{Y}) = 1`.
* `map_test_pi_scaleShapeMeasure_eq_standard`: parameter-free null distribution theorem showing
  that for i.i.d. samples from `F_{c,\kappa}`, the law of any root-transform invariant statistic
  `T` is independent of `(c, \kappa)` and equals its law at `(c, \kappa) = (1, 1)`.

## Source correspondence

`GOF_Weibull_arxiv.tex` (`arXiv:2307.03429v1`):
* Eq. (3.1) (Section 3, line 268): `IsScaleEquivariant`, `IsScaleInvariantTest`,
  `scaleStandardize`, `isScaleInvariantTest_comp_scaleStandardize`,
  `isScaleEquivariant_of_isScaleShapeEquivariant`,
  `isScaleInvariantTest_of_isRootTransformInvariantTest`.
* Eq. (3.2) (Section 3, line 272): `IsLocationScaleEquivariant`,
  `IsLocationScaleInvariantTest`, `locScaleStandardize`,
  `isLocationScaleInvariantTest_comp_locScaleStandardize`.
* Multivariate affine invariance (Section 3, line 279): `IsAffineInvariantTest`.
* Eqs. (3.3)–(3.6) (Section 3, lines 283–290):
  `IsScaleShapeEquivariant`, `scaleShapeStandardize`, `IsRootTransformInvariantTest`,
  `scaleShapeStandardize_sampleRootTransform`,
  `isRootTransformInvariantTest_comp_scaleShapeStandardize`,
  `map_test_pi_scaleShapeMeasure_eq_standard`.
* Remark 3.1 (Section 3, lines 292–298): `scaleShapeStandardize_eq_sampleRootTransform`,
  `cHat_scaleShapeStandardize_eq_one`, `kappaHat_scaleShapeStandardize_eq_one`.
* Remark 3.2 (Section 3, lines 300–301): captured by stating all invariance theorems for any
  equivariant estimator rather than restricting to the MLE.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2307_03429

/-! ### Scale, Location–Scale, and Multivariate Affine Invariance -/

/-- A scale estimator `ĉ` is scale-equivariant on `ℝ^n` if
`ĉ(a X_1, …, a X_n) = a ĉ(X_1, …, X_n)` for all `a > 0` (Section 1, line 128; Section 3,
line 267). -/
@[expose, nolint defsWithUnderscore]
def IsScaleEquivariant {n : ℕ} (cHat : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (a : ℝ) (x : Fin n → ℝ), 0 < a →
    cHat (fun j ↦ a * x j) = a * cHat x

theorem isScaleEquivariant_iff {n : ℕ} (cHat : (Fin n → ℝ) → ℝ) :
    IsScaleEquivariant cHat ↔
      ∀ (a : ℝ) (x : Fin n → ℝ), 0 < a →
        cHat (fun j ↦ a * x j) = a * cHat x := by
  unfold IsScaleEquivariant; rfl

/-- A test statistic `T` is scale-invariant on `ℝ^n` (Eq. (3.1), line 268) if
`T(a X_1, …, a X_n) = T(X_1, …, X_n)` for all `a > 0`. -/
@[expose, nolint defsWithUnderscore]
def IsScaleInvariantTest {n : ℕ} (T : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (a : ℝ) (x : Fin n → ℝ), 0 < a →
    T (fun j ↦ a * x j) = T x

theorem isScaleInvariantTest_iff {n : ℕ} (T : (Fin n → ℝ) → ℝ) :
    IsScaleInvariantTest T ↔
      ∀ (a : ℝ) (x : Fin n → ℝ), 0 < a →
        T (fun j ↦ a * x j) = T x := by
  unfold IsScaleInvariantTest; rfl

/-- A scale estimator `ĉ` is scale-equivariant on positive samples if
`ĉ(a X_1, …, a X_n) = a ĉ(X_1, …, X_n)` for all `a > 0` and all `x_j > 0`
(Section 3, line 268, positive-support specialization). -/
@[expose, nolint defsWithUnderscore]
def IsPosScaleEquivariant {n : ℕ} (cHat : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (a : ℝ) (x : Fin n → ℝ), 0 < a → (∀ j, 0 < x j) →
    cHat (fun j ↦ a * x j) = a * cHat x

theorem isPosScaleEquivariant_iff {n : ℕ} (cHat : (Fin n → ℝ) → ℝ) :
    IsPosScaleEquivariant cHat ↔
      ∀ (a : ℝ) (x : Fin n → ℝ), 0 < a → (∀ j, 0 < x j) →
        cHat (fun j ↦ a * x j) = a * cHat x := by
  unfold IsPosScaleEquivariant; rfl

theorem IsScaleEquivariant.to_isPosScaleEquivariant {n : ℕ}
    {cHat : (Fin n → ℝ) → ℝ} (h : IsScaleEquivariant cHat) :
    IsPosScaleEquivariant cHat :=
  fun a x ha _ ↦ h a x ha

/-- A test statistic `T` on positive samples is scale-invariant (Section 3, line 268,
positive-support specialization) if `T(a X_1, …, a X_n) = T(X_1, …, X_n)` for all `a > 0`
and all `x_j > 0`. -/
@[expose, nolint defsWithUnderscore]
def IsPosScaleInvariantTest {n : ℕ} (T : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (a : ℝ) (x : Fin n → ℝ), 0 < a → (∀ j, 0 < x j) →
    T (fun j ↦ a * x j) = T x

theorem isPosScaleInvariantTest_iff {n : ℕ} (T : (Fin n → ℝ) → ℝ) :
    IsPosScaleInvariantTest T ↔
      ∀ (a : ℝ) (x : Fin n → ℝ), 0 < a → (∀ j, 0 < x j) →
        T (fun j ↦ a * x j) = T x := by
  unfold IsPosScaleInvariantTest; rfl

theorem IsScaleInvariantTest.to_isPosScaleInvariantTest {n : ℕ}
    {T : (Fin n → ℝ) → ℝ} (h : IsScaleInvariantTest T) :
    IsPosScaleInvariantTest T :=
  fun a x ha _ ↦ h a x ha

/-- Scale standardization `Ŷ_j = X_j / ĉ(X)` (Section 3, line 267). -/
@[nolint defsWithUnderscore]
noncomputable def scaleStandardize {n : ℕ} (cHat : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (j : Fin n) : ℝ :=
  x j / cHat x

theorem scaleStandardize_apply {n : ℕ} (cHat : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (j : Fin n) :
    scaleStandardize cHat x j = x j / cHat x := by
  unfold scaleStandardize; rfl

/-- Any test statistic depending on `X` only through `Ŷ_j = X_j / ĉ(X)` for a
scale-equivariant estimator `ĉ` is scale-invariant (Eq. (3.1)). -/
theorem isScaleInvariantTest_comp_scaleStandardize {n : ℕ}
    {cHat : (Fin n → ℝ) → ℝ} (heq : IsScaleEquivariant cHat)
    (ψ : (Fin n → ℝ) → ℝ) :
    IsScaleInvariantTest (fun x ↦ ψ (scaleStandardize cHat x)) := by
  intro a x ha
  dsimp only
  congr 1
  ext j
  rw [scaleStandardize_apply, scaleStandardize_apply, heq a x ha,
    mul_div_mul_left _ _ ha.ne']

/-- Positive-support version of `isScaleInvariantTest_comp_scaleStandardize`. -/
theorem isPosScaleInvariantTest_comp_scaleStandardize {n : ℕ}
    {cHat : (Fin n → ℝ) → ℝ} (heq : IsPosScaleEquivariant cHat)
    (ψ : (Fin n → ℝ) → ℝ) :
    IsPosScaleInvariantTest (fun x ↦ ψ (scaleStandardize cHat x)) := by
  intro a x ha hx
  dsimp only
  congr 1
  ext j
  rw [scaleStandardize_apply, scaleStandardize_apply, heq a x ha hx,
    mul_div_mul_left _ _ ha.ne']

/-- A pair `(δ̂, ĉ)` is location–scale equivariant if `δ̂(a X + b) = a δ̂(X) + b` and
`ĉ(a X + b) = a ĉ(X)` for all `a > 0` and `b ∈ ℝ` (Section 1, lines 132–133). -/
@[expose, nolint defsWithUnderscore]
def IsLocationScaleEquivariant {n : ℕ} (deltaHat cHat : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (a b : ℝ) (x : Fin n → ℝ), 0 < a →
    deltaHat (fun j ↦ a * x j + b) = a * deltaHat x + b ∧
      cHat (fun j ↦ a * x j + b) = a * cHat x

theorem isLocationScaleEquivariant_iff {n : ℕ} (deltaHat cHat : (Fin n → ℝ) → ℝ) :
    IsLocationScaleEquivariant deltaHat cHat ↔
      ∀ (a b : ℝ) (x : Fin n → ℝ), 0 < a →
        deltaHat (fun j ↦ a * x j + b) = a * deltaHat x + b ∧
          cHat (fun j ↦ a * x j + b) = a * cHat x := by
  unfold IsLocationScaleEquivariant; rfl

/-- A test statistic `T` is location–scale invariant (Eq. (3.2)) if
`T(a X_1 + b, …, a X_n + b) = T(X_1, …, X_n)` for all `a > 0` and `b ∈ ℝ`. -/
@[expose, nolint defsWithUnderscore]
def IsLocationScaleInvariantTest {n : ℕ} (T : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (a b : ℝ) (x : Fin n → ℝ), 0 < a →
    T (fun j ↦ a * x j + b) = T x

theorem isLocationScaleInvariantTest_iff {n : ℕ} (T : (Fin n → ℝ) → ℝ) :
    IsLocationScaleInvariantTest T ↔
      ∀ (a b : ℝ) (x : Fin n → ℝ), 0 < a →
        T (fun j ↦ a * x j + b) = T x := by
  unfold IsLocationScaleInvariantTest; rfl

/-- Location–scale standardization `Ŷ_j = (X_j - δ̂(X)) / ĉ(X)` (Section 3, line 271). -/
@[nolint defsWithUnderscore]
noncomputable def locScaleStandardize {n : ℕ} (deltaHat cHat : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  (x j - deltaHat x) / cHat x

theorem locScaleStandardize_apply {n : ℕ} (deltaHat cHat : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (j : Fin n) :
    locScaleStandardize deltaHat cHat x j = (x j - deltaHat x) / cHat x := by
  unfold locScaleStandardize; rfl

/-- Any test statistic depending on `X` only through `Ŷ_j = (X_j - δ̂(X)) / ĉ(X)` for a
location–scale equivariant pair `(δ̂, ĉ)` is location–scale invariant (Eq. (3.2)). -/
theorem isLocationScaleInvariantTest_comp_locScaleStandardize {n : ℕ}
    {deltaHat cHat : (Fin n → ℝ) → ℝ} (heq : IsLocationScaleEquivariant deltaHat cHat)
    (ψ : (Fin n → ℝ) → ℝ) :
    IsLocationScaleInvariantTest (fun x ↦ ψ (locScaleStandardize deltaHat cHat x)) := by
  intro a b x ha
  dsimp only
  congr 1
  ext j
  obtain ⟨hδ, hc⟩ := heq a b x ha
  rw [locScaleStandardize_apply, locScaleStandardize_apply, hδ, hc]
  have hnum : (a * x j + b) - (a * deltaHat x + b) = a * (x j - deltaHat x) := by ring
  rw [hnum, mul_div_mul_left _ _ ha.ne']

/-- A multivariate test statistic `T` on `n` vectors in `ℝ^p` is affine-invariant (Section 3,
line 279) if `T(A X_1 + b, …, A X_n + b) = T(X_1, …, X_n)` for every nonsingular `p × p` matrix
`A` and every `b ∈ ℝ^p`. -/
@[expose, nolint defsWithUnderscore]
def IsAffineInvariantTest {n p : ℕ} (T : (Fin n → (Fin p → ℝ)) → ℝ) : Prop :=
  ∀ (A : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → ℝ) (x : Fin n → (Fin p → ℝ)),
    IsUnit A.det → T (fun j ↦ A.mulVec (x j) + b) = T x

theorem isAffineInvariantTest_iff {n p : ℕ} (T : (Fin n → (Fin p → ℝ)) → ℝ) :
    IsAffineInvariantTest T ↔
      ∀ (A : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → ℝ) (x : Fin n → (Fin p → ℝ)),
        IsUnit A.det → T (fun j ↦ A.mulVec (x j) + b) = T x := by
  unfold IsAffineInvariantTest; rfl

/-! ### Scale–Shape Equivariance and Root-Transform Test Invariance -/

/-- A pair `(ĉ, κ̂)` is scale–shape equivariant (Eqs. (3.3)–(3.4), lines 283–285) if
`ĉ(a X^{1/b}) = a ĉ(X)^{1/b}` and `κ̂(a X^{1/b}) = b κ̂(X)` for all `a, b > 0` on positive
samples. -/
@[expose, nolint defsWithUnderscore]
def IsScaleShapeEquivariant {n : ℕ} (cHat kappaHat : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (a b : ℝ) (x : Fin n → ℝ), 0 < a → 0 < b → (∀ j, 0 < x j) →
    cHat (sampleRootTransform a b x) = rootTransform a b (cHat x) ∧
      kappaHat (sampleRootTransform a b x) = b * kappaHat x

theorem isScaleShapeEquivariant_iff {n : ℕ} (cHat kappaHat : (Fin n → ℝ) → ℝ) :
    IsScaleShapeEquivariant cHat kappaHat ↔
      ∀ (a b : ℝ) (x : Fin n → ℝ), 0 < a → 0 < b → (∀ j, 0 < x j) →
        cHat (sampleRootTransform a b x) = rootTransform a b (cHat x) ∧
          kappaHat (sampleRootTransform a b x) = b * kappaHat x := by
  unfold IsScaleShapeEquivariant; rfl

/-- Scale–shape equivariance specializes at `b = 1` to positive-sample scale equivariance of `ĉ`
(Section 3, line 268). -/
theorem isScaleEquivariant_of_isScaleShapeEquivariant {n : ℕ}
    {cHat kappaHat : (Fin n → ℝ) → ℝ} (heq : IsScaleShapeEquivariant cHat kappaHat) :
    IsPosScaleEquivariant cHat := by
  intro a x ha hx
  have h1 := (heq a 1 x ha zero_lt_one hx).1
  have hsample : sampleRootTransform a 1 x = fun j ↦ a * x j := by
    ext j
    rw [sampleRootTransform_apply, inv_one, rpow_one]
  rwa [hsample, rootTransform_def, inv_one, rpow_one] at h1

/-- A test statistic `T` on positive samples is invariant under root-type transformations
(Eq. (3.6), line 289) if `T(a X_1^{1/b}, …, a X_n^{1/b}) = T(X_1, …, X_n)` for all
`a, b > 0`. -/
@[expose, nolint defsWithUnderscore]
def IsRootTransformInvariantTest {n : ℕ} (T : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (a b : ℝ) (x : Fin n → ℝ), 0 < a → 0 < b → (∀ j, 0 < x j) →
    T (sampleRootTransform a b x) = T x

theorem isRootTransformInvariantTest_iff {n : ℕ} (T : (Fin n → ℝ) → ℝ) :
    IsRootTransformInvariantTest T ↔
      ∀ (a b : ℝ) (x : Fin n → ℝ), 0 < a → 0 < b → (∀ j, 0 < x j) →
        T (sampleRootTransform a b x) = T x := by
  unfold IsRootTransformInvariantTest; rfl

/-- Root-transform invariance specializes at `b = 1` to positive-sample scale invariance
(Eq. (3.1), Section 3, line 268). -/
theorem isScaleInvariantTest_of_isRootTransformInvariantTest {n : ℕ}
    {T : (Fin n → ℝ) → ℝ} (hT : IsRootTransformInvariantTest T) :
    IsPosScaleInvariantTest T := by
  intro a x ha hx
  have h1 := hT a 1 x ha zero_lt_one hx
  have hsample : sampleRootTransform a 1 x = fun j ↦ a * x j := by
    ext j
    rw [sampleRootTransform_apply, inv_one, rpow_one]
  rwa [hsample] at h1

/-- Standardized observations `Ŷ_j = (X_j / ĉ(X))^{κ̂(X)}` (Eq. (3.5), line 287). -/
@[nolint defsWithUnderscore]
noncomputable def scaleShapeStandardize {n : ℕ} (cHat kappaHat : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  (x j / cHat x) ^ kappaHat x

theorem scaleShapeStandardize_apply {n : ℕ} (cHat kappaHat : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (j : Fin n) :
    scaleShapeStandardize cHat kappaHat x j = (x j / cHat x) ^ kappaHat x := by
  unfold scaleShapeStandardize; rfl

/-- Measurability of the scale–shape standardization map whenever `ĉ` and `κ̂` are measurable. -/
theorem measurable_scaleShapeStandardize {n : ℕ}
    {cHat kappaHat : (Fin n → ℝ) → ℝ}
    (hc : Measurable cHat) (hκ : Measurable kappaHat) :
    Measurable (scaleShapeStandardize cHat kappaHat) := by
  refine Measurable.of_eval fun j ↦ ?_
  have heval : (fun x : Fin n → ℝ ↦ scaleShapeStandardize cHat kappaHat x j) =
      fun x ↦ (x j / cHat x) ^ kappaHat x := by
    ext x
    exact scaleShapeStandardize_apply cHat kappaHat x j
  rw [heval]
  exact ((measurable_pi_apply j).div hc).pow hκ

/-- Standardized observations `Ŷ_j` are strictly positive whenever `x j > 0` and `ĉ(x) > 0`. -/
theorem scaleShapeStandardize_pos {n : ℕ} {cHat kappaHat : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (hc : 0 < cHat x) (j : Fin n) :
    0 < scaleShapeStandardize cHat kappaHat x j :=
  rpow_pos_of_pos (div_pos (hx j) hc) _

/-- **Invariance of standardized observations** (Eq. (3.5)): for any scale–shape equivariant
estimator `(ĉ, κ̂)` with `ĉ(x) > 0`, `Ŷ_j(a X_1^{1/b}, …, a X_n^{1/b}) = Ŷ_j(X_1, …, X_n)`
for all `a, b > 0` and `x j > 0`. -/
theorem scaleShapeStandardize_sampleRootTransform {n : ℕ}
    {cHat kappaHat : (Fin n → ℝ) → ℝ} (heq : IsScaleShapeEquivariant cHat kappaHat)
    {a b : ℝ} {x : Fin n → ℝ} (ha : 0 < a) (hb : 0 < b) (hx : ∀ j, 0 < x j)
    (hc : 0 < cHat x) :
    scaleShapeStandardize cHat kappaHat (sampleRootTransform a b x) =
      scaleShapeStandardize cHat kappaHat x := by
  ext j
  obtain ⟨hc_eq, hκ_eq⟩ := heq a b x ha hb hx
  rw [scaleShapeStandardize_apply, scaleShapeStandardize_apply, hc_eq, hκ_eq,
    sampleRootTransform_apply, rootTransform_def, mul_div_mul_left _ _ ha.ne',
    ← div_rpow (hx j).le hc.le, ← rpow_mul (div_nonneg (hx j).le hc.le) b⁻¹ (b * kappaHat x),
    inv_mul_cancel_left₀ hb.ne']

/-- **Main test invariance theorem** (Eq. (3.6), Section 3, line 289):
any goodness-of-fit test statistic `T_n(X) = ψ(Ŷ_1, …, Ŷ_n)` built from the standardized
observations `Ŷ_j = (X_j / ĉ_n)^{κ̂_n}` of a scale–shape equivariant estimator satisfies
`T_n(a X_1^{1/b}, …, a X_n^{1/b}) = T_n(X_1, …, X_n)` for all `a, b > 0`. -/
theorem isRootTransformInvariantTest_comp_scaleShapeStandardize {n : ℕ}
    {cHat kappaHat : (Fin n → ℝ) → ℝ} (heq : IsScaleShapeEquivariant cHat kappaHat)
    (hcPos : ∀ x : Fin n → ℝ, (∀ j, 0 < x j) → 0 < cHat x)
    (ψ : (Fin n → ℝ) → ℝ) :
    IsRootTransformInvariantTest (fun x ↦ ψ (scaleShapeStandardize cHat kappaHat x)) := by
  intro a b x ha hb hx
  dsimp only
  rw [scaleShapeStandardize_sampleRootTransform heq ha hb hx (hcPos x hx)]

/-! ### Remark 3.1: Inverse Root-Type Transformation and Estimator Stabilization -/

/-- **Remark 3.1 (lines 292–298)**: the standardization map `x ↦ Ŷ(x)` coincides with the
root-type sample transformation at `(a, b) = (ĉ(x)^{-κ̂(x)}, κ̂(x)⁻¹)`. -/
theorem scaleShapeStandardize_eq_sampleRootTransform {n : ℕ}
    (cHat kappaHat : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ}
    (hx : ∀ j, 0 < x j) (hc : 0 < cHat x) :
    scaleShapeStandardize cHat kappaHat x =
      sampleRootTransform (cHat x ^ (-kappaHat x)) (kappaHat x)⁻¹ x := by
  ext j
  rw [scaleShapeStandardize_apply, sampleRootTransform_apply, inv_inv,
    div_rpow (hx j).le hc.le, rpow_neg hc.le, div_eq_mul_inv, mul_comm]

/-- **Remark 3.1 (line 294)**: applying the scale estimator `ĉ` to the standardized sample
`Ŷ = (Ŷ_1, …, Ŷ_n)` yields `ĉ(Ŷ_1, …, Ŷ_n) = 1`. -/
theorem cHat_scaleShapeStandardize_eq_one {n : ℕ}
    {cHat kappaHat : (Fin n → ℝ) → ℝ} (heq : IsScaleShapeEquivariant cHat kappaHat)
    {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (hc : 0 < cHat x) (hκ : 0 < kappaHat x) :
    cHat (scaleShapeStandardize cHat kappaHat x) = 1 := by
  have ha : 0 < cHat x ^ (-kappaHat x) := rpow_pos_of_pos hc _
  have hb : 0 < (kappaHat x)⁻¹ := inv_pos.mpr hκ
  rw [scaleShapeStandardize_eq_sampleRootTransform cHat kappaHat hx hc,
    (heq _ _ x ha hb hx).1, rootTransform_def, inv_inv,
    ← rpow_add hc, neg_add_cancel, rpow_zero]

/-- **Remark 3.1 (line 297)**: applying the shape estimator `κ̂` to the standardized sample
`Ŷ = (Ŷ_1, …, Ŷ_n)` yields `κ̂(Ŷ_1, …, Ŷ_n) = 1`. -/
theorem kappaHat_scaleShapeStandardize_eq_one {n : ℕ}
    {cHat kappaHat : (Fin n → ℝ) → ℝ} (heq : IsScaleShapeEquivariant cHat kappaHat)
    {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (hc : 0 < cHat x) (hκ : 0 < kappaHat x) :
    kappaHat (scaleShapeStandardize cHat kappaHat x) = 1 := by
  have ha : 0 < cHat x ^ (-kappaHat x) := rpow_pos_of_pos hc _
  have hb : 0 < (kappaHat x)⁻¹ := inv_pos.mpr hκ
  rw [scaleShapeStandardize_eq_sampleRootTransform cHat kappaHat hx hc,
    (heq _ _ x ha hb hx).2, inv_mul_cancel₀ hκ.ne']

/-! ### Parameter-Free Null Distribution Theorem (`c = κ = 1` Without Loss of Generality) -/

/-- **Parameter-free null distribution theorem** (Section 3, line 290):
let `μ₀` be any probability measure on `ℝ` concentrated on `(0, ∞)`, and let
`μ_{c,κ} = μ₀.map (rootTransform c κ)`. For any measurable root-transform invariant statistic
`T : (Fin n → ℝ) → ℝ`, the pushforward distribution of `T` under the i.i.d. product law
`Measure.pi (fun _ : Fin n ↦ μ_{c,κ})` is independent of `(c, κ) ∈ (0, ∞)^2` and equals its
distribution under the standard law `Measure.pi (fun _ : Fin n ↦ μ_{1,1})`. -/
theorem map_test_pi_scaleShapeMeasure_eq_standard {n : ℕ}
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0)
    {T : (Fin n → ℝ) → ℝ} (hTmeas : Measurable T) (hTinv : IsRootTransformInvariantTest T)
    {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    (Measure.pi fun _ : Fin n ↦ μ₀.map (rootTransform c κ)).map T =
      (Measure.pi fun _ : Fin n ↦ μ₀.map (rootTransform 1 1)).map T := by
  let μStd : Measure ℝ := μ₀.map (rootTransform 1 1)
  have hmStd : Measurable (rootTransform 1 1) := measurable_rootTransform 1 1
  have hpStd : IsProbabilityMeasure μStd :=
    ⟨by rw [Measure.map_apply hmStd MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hStep : μStd.map (rootTransform c κ) = μ₀.map (rootTransform c κ) := by
    have h1 := scaleShapeMeasure_map_rootTransform hμ₀ hc hκ zero_lt_one zero_lt_one
    simpa [μStd] using h1
  have hmPi : Measurable (sampleRootTransform c κ : (Fin n → ℝ) → (Fin n → ℝ)) := by
    refine Measurable.of_eval fun j ↦ ?_
    have heval : (fun u : Fin n → ℝ ↦ sampleRootTransform c κ u j) =
        rootTransform c κ ∘ Function.eval j := by
      ext u
      rw [sampleRootTransform_apply, Function.comp_apply, Function.eval, rootTransform_def]
    rw [heval]
    exact (measurable_rootTransform c κ).comp (measurable_pi_apply j)
  have hPiMap : (Measure.pi fun _ : Fin n ↦ μStd).map (sampleRootTransform c κ) =
      Measure.pi fun _ : Fin n ↦ μ₀.map (rootTransform c κ) := by
    have hfn : (sampleRootTransform c κ : (Fin n → ℝ) → (Fin n → ℝ)) =
        fun x j ↦ rootTransform c κ (x j) := by
      ext x j; rw [sampleRootTransform_apply, rootTransform_def]
    rw [hfn, Measure.pi_map_pi fun _ : Fin n ↦ (measurable_rootTransform c κ).aemeasurable]
    exact congrArg (Measure.pi : (Fin n → Measure ℝ) → Measure (Fin n → ℝ))
      (funext fun _ ↦ hStep)
  rw [← hPiMap, Measure.map_map hTmeas hmPi]
  apply Measure.map_congr
  have hStdPos : ∀ᵐ u ∂μStd, 0 < u := by
    have hset0 : {a : ℝ | ¬ 0 < a} = Iic 0 := by ext a; exact not_lt
    rw [ae_iff, hset0]
    exact map_rootTransform_Iic_zero hμ₀ zero_lt_one 1
  have haeAll : ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ μStd), ∀ j : Fin n, 0 < u j := by
    rw [ae_all_iff]
    intro j
    have hmp : (Measure.pi fun _ : Fin n ↦ μStd).map (Function.eval j) = μStd := by
      rw [Measure.pi_map_eval]
      simp [measure_univ]
    have h0 : (Measure.pi fun _ : Fin n ↦ μStd) {u | ¬ 0 < u j} = 0 := by
      have hset : {u : Fin n → ℝ | ¬ 0 < u j} = (Function.eval j) ⁻¹' (Ioi 0)ᶜ := rfl
      rw [hset, ← Measure.map_apply (measurable_pi_apply j) measurableSet_Ioi.compl, hmp]
      exact ae_iff.mp hStdPos
    exact ae_iff.mpr h0
  filter_upwards [haeAll] with u hu
  exact hTinv c κ u hc hκ hu

end Papers.arxiv_2307_03429
