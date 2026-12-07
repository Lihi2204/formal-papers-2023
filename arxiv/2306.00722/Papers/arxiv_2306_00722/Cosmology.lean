module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjors Heefer, Christian Pfeifer, Antonio
   Reggio, Andrea Fuster, "A Cosmological Unicorn Solution to Finsler Gravity", arXiv:2306.00722
   (v2), https://arxiv.org/abs/2306.00722v2, DOI: https://doi.org/10.1103/PhysRevD.108.064051.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Papers.arxiv_2306_00722.UnicornMetrics

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cosmological Symmetry and Linearly Expanding Unicorn Universe

Physical and geometric properties of the cosmological unicorn spacetime from Heefer, Pfeifer,
Reggio, and Fuster, *A Cosmological Unicorn Solution to Finsler Gravity* (`arXiv:2306.00722v2`),
Sec. 4.4: conformal flatness, spatial homogeneity and $O(3)$ isotropy for the negative-definite
spatial form $\phi_{ij} = -\delta_{ij}$, failure of $O(3)$ spatial isotropy for signature
$(+, +, -)$, the spherical coordinate representation, comparison with flat FLRW geometry in
conformal and cosmological time, and the linear cosmological scale factor $f(t) = c_2 (t - c_3)$
of the exact vacuum solution. All theorems are proved under standard Lean axioms.

## Main declarations

- **Conformal flatness**: `flatUnicornSeed`, `modifiedUnicornMetric_eq_conformal`,
  `vacuumUnicornMetric_eq_conformal`.
- **Cosmological symmetry & spherical coordinates**: `cosmologicalSpatialForm`,
  `neg_cosmologicalSpatialForm_posDef`, `nondegenerate_cosmologicalSpatialForm`,
  `spatialNormSq`, `spatialNorm`, `unicornDenom_cosmologicalSpatialForm`,
  `cosmological_unicorn_radial_form`, `modifiedUnicornMetric_cosmological_eq`,
  `cosmological_unicorn_at_rest`, `spatialTranslate`,
  `pullback_spatialTranslate_modifiedUnicornMetric`,
  `spatialOrthogonalLift`, `spatialNorm_spatialOrthogonalLift`,
  `pullback_spatialOrthogonalLift_cosmological`, `lorentzSpatialForm`,
  `swapFirstThirdSpatial`, `not_isotropic_lorentzSpatialForm`, `sphericalToCartesian`,
  `spatialNormSq_fderiv_sphericalToCartesian`, `sphericalRadialSpeed`,
  `pullback_sphericalToCartesian_cosmological`, `isImmersionAt_sphericalToCartesian`.
- **FLRW analogy & cosmological time**: `flatFLRWSeed`, `conformalFLRWMetric`,
  `flatFLRWSeed_typo_eq45_counterexample`, `timeCoordMap`, `fderiv_timeCoordMap_zero`,
  `fderiv_timeCoordMap_succ`, `pullback_timeCoordMap_conformalFLRWMetric`, `cosmoDenom`,
  `pullback_timeCoordMap_modifiedUnicornMetric`, `cosmoTimeOfConformal`, `conformalTimeOfCosmo`,
  `vacuumCosmologicalScaleFactor`, `hasDerivAt_cosmoTimeOfConformal`,
  `conformalTimeOfCosmo_cosmoTimeOfConformal`, `cosmoTimeOfConformal_conformalTimeOfCosmo`,
  `hasDerivAt_conformalTimeOfCosmo`, `vacuumScaleFactor_conformalTimeOfCosmo`,
  `pullback_timeCoordMap_vacuumUnicornMetric`,
  `pullback_timeCoordMap_cosmological_vacuumUnicornMetric`.

## Source correspondence

- `Revision4__journal_proofs_corrections_.tex` (`arXiv:2306.00722v2`), Sec. 4.4:
  - Eqs. (41) & (44) (lines 539--542, 551--554): `flatUnicornSeed`,
    `modifiedUnicornMetric_eq_conformal`, `vacuumUnicornMetric_eq_conformal`.
  - Eqs. (42)--(43) & $O(3)$ cosmological symmetry vs. $(+, +, -)$ failure (lines 543--550):
    `cosmologicalSpatialForm`, `spatialNormSq`, `spatialNorm`,
    `cosmological_unicorn_radial_form`, `pullback_spatialTranslate_modifiedUnicornMetric`,
    `pullback_spatialOrthogonalLift_cosmological`, `not_isotropic_lorentzSpatialForm`,
    `sphericalToCartesian`, `spatialNormSq_fderiv_sphericalToCartesian`,
    `pullback_sphericalToCartesian_cosmological`, `isImmersionAt_sphericalToCartesian`.
  - Eqs. (45)--(49) (lines 555--581): `flatFLRWSeed`, `conformalFLRWMetric`, `timeCoordMap`,
    `pullback_timeCoordMap_conformalFLRWMetric`, `pullback_timeCoordMap_modifiedUnicornMetric`,
    `cosmoTimeOfConformal`, `conformalTimeOfCosmo`, `vacuumCosmologicalScaleFactor`,
    `hasDerivAt_cosmoTimeOfConformal`, `conformalTimeOfCosmo_cosmoTimeOfConformal`,
    `cosmoTimeOfConformal_conformalTimeOfCosmo`, `hasDerivAt_conformalTimeOfCosmo`,
    `vacuumScaleFactor_conformalTimeOfCosmo`, `pullback_timeCoordMap_vacuumUnicornMetric`.

## Formalization Notes

- In `Revision4__journal_proofs_corrections_.tex` (`arXiv:2306.00722v2`), Sec. 4.4, unnumbered
  display after line 555 (Eq. (45)), the seed FLRW expression is printed as
  $\sqrt{(-(y^0)^2 + (y^1)^2 (y^2)^2 + (y^3)^2)}$, omitting `+` between $(y^1)^2$ and $(y^2)^2$.
  The subsequent pullback display (line 560, Eq. (46)) writes the intended sum
  $(y^1)^2 + (y^2)^2 + (y^3)^2$; `flatFLRWSeed_typo_eq45_counterexample` exhibits a concrete
  tangent vector showing the unedited product expression disagrees with the Eq. (46) pullback,
  and `flatFLRWSeed` formalizes the intended sum.
-/

public section

namespace Papers.arxiv_2306_00722

/-! ### 1. Conformal Flatness -/

section ConformalFlatness

/-- Velocity-only seed metric `F_0(y)` of the modified unicorn spacetime (Sec. 4.4, Eqs. (41) and
(44)), obtained by evaluating `modifiedUnicornMetric` at constant unit scale factor and origin. -/
noncomputable def flatUnicornSeed (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  modifiedUnicornMetric (fun _ ↦ 1) ϕ 0 y

/-- Definitional formula for `flatUnicornSeed`. -/
theorem flatUnicornSeed_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    flatUnicornSeed ϕ y = modifiedUnicornMetric (fun _ ↦ 1) ϕ 0 y := by rfl

/-- `flatUnicornSeed` vanishes on the light cone `unicornDenom ϕ y = 0`. -/
@[simp, grind =]
theorem flatUnicornSeed_of_denom_eq_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (h : unicornDenom ϕ y = 0) :
    flatUnicornSeed ϕ y = 0 := by
  simp [flatUnicornSeed_def, h]

/-- Explicit formula for `flatUnicornSeed` off the light cone (`unicornDenom ϕ y ≠ 0`). -/
@[simp, grind =]
theorem flatUnicornSeed_of_denom_ne_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (h : unicornDenom ϕ y ≠ 0) :
    flatUnicornSeed ϕ y = unicornDenom ϕ y * Real.exp (|y 0| / unicornDenom ϕ y) := by
  simp [flatUnicornSeed_def, h, modifiedUnicornPreMetric_def]

/-- Conformal factorization `F(x, y) = f(x^0) F_0(y)` of the modified unicorn metric on all of
`TM` (Sec. 4.4, Eqs. (41) and (44)). -/
theorem modifiedUnicornMetric_eq_conformal (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) :
    modifiedUnicornMetric f ϕ x y = f (x 0) * flatUnicornSeed ϕ y := by
  by_cases h : unicornDenom ϕ y = 0
  · simp [h]
  · simp only [modifiedUnicornMetric_of_denom_ne_zero _ _ _ _ h,
      flatUnicornSeed_of_denom_ne_zero _ _ h, modifiedUnicornPreMetric_def]
    ring

/-- Conformal factorization of `vacuumUnicornMetric` with scale factor `c₁ exp(c₂ x^0)`. -/
theorem vacuumUnicornMetric_eq_conformal (c₁ c₂ : ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) :
    vacuumUnicornMetric c₁ c₂ ϕ x y =
      c₁ * Real.exp (c₂ * x 0) * flatUnicornSeed ϕ y := by
  rw [vacuumUnicornMetric_def, modifiedUnicornMetric_eq_conformal]

end ConformalFlatness

/-! ### 2. Cosmological Symmetry, Isotropy vs. Signature `(+, +, -)`, and Spherical Coordinates -/

section CosmologicalSymmetry

/-- Negative-definite spatial quadratic form `ϕ(ŷ) = -(y^1)² - (y^2)² - (y^3)²` of signature
`(-, -, -)` yielding cosmological homogeneity and isotropy (Sec. 4.4, lines 543--548). -/
noncomputable def cosmologicalSpatialForm : QuadraticForm ℝ (Fin 3 → ℝ) :=
  -QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 3 ↦ (1 : ℝ))

/-- Definitional formula for `cosmologicalSpatialForm`. -/
theorem cosmologicalSpatialForm_def :
    cosmologicalSpatialForm =
      -QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 3 ↦ (1 : ℝ)) := by rfl

/-- Evaluation of `cosmologicalSpatialForm` on `v : Fin 3 → ℝ`. -/
@[simp, grind =]
theorem cosmologicalSpatialForm_apply (v : Fin 3 → ℝ) :
    cosmologicalSpatialForm v = -(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  rw [cosmologicalSpatialForm_def, neg_apply, QuadraticMap.weightedSumSquares_apply,
    Fin.sum_univ_three]
  ring

/-- `-cosmologicalSpatialForm` is positive-definite on `Fin 3 → ℝ`. -/
theorem neg_cosmologicalSpatialForm_posDef : (-cosmologicalSpatialForm).PosDef := by
  intro v hv
  simp only [neg_apply, cosmologicalSpatialForm_apply, neg_neg]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hsq : 0 < v i ^ 2 := sq_pos_of_ne_zero (by simpa using hi)
  fin_cases i <;> dsimp at hsq <;> linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- `cosmologicalSpatialForm` is nondegenerate as a real quadratic form. -/
theorem nondegenerate_cosmologicalSpatialForm : cosmologicalSpatialForm.Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, eq_bot_iff]
  intro v hv
  have hv0 : cosmologicalSpatialForm v = 0 := (QuadraticMap.mem_radical_iff'.mp hv).1
  rw [cosmologicalSpatialForm_apply] at hv0
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- Squared Euclidean spatial velocity `w² = (y^1)² + (y^2)² + (y^3)²` (Eq. (42)). -/
def spatialNormSq (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2

/-- Definitional formula for `spatialNormSq`. -/
theorem spatialNormSq_def (y : EuclideanSpace ℝ (Fin 4)) :
    spatialNormSq y = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by rfl

/-- `spatialNormSq` is always nonnegative. -/
theorem spatialNormSq_nonneg (y : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ spatialNormSq y := by
  rw [spatialNormSq_def]
  positivity

/-- Euclidean spatial speed `w = √((y^1)² + (y^2)² + (y^3)²)` (Eq. (42)). -/
noncomputable def spatialNorm (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sqrt (spatialNormSq y)

/-- Definitional formula for `spatialNorm`. -/
theorem spatialNorm_def (y : EuclideanSpace ℝ (Fin 4)) :
    spatialNorm y = Real.sqrt (spatialNormSq y) := by rfl

/-- `spatialNorm` is always nonnegative. -/
theorem spatialNorm_nonneg (y : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ spatialNorm y :=
  Real.sqrt_nonneg _

/-- Squaring `spatialNorm` recovers `spatialNormSq`. -/
@[simp, grind =]
theorem sq_spatialNorm (y : EuclideanSpace ℝ (Fin 4)) :
    spatialNorm y ^ 2 = spatialNormSq y :=
  Real.sq_sqrt (spatialNormSq_nonneg y)

/-- `cosmologicalSpatialForm` evaluated on `spatialVec y` equals `-spatialNormSq y`. -/
theorem cosmologicalSpatialForm_spatialVec (y : EuclideanSpace ℝ (Fin 4)) :
    cosmologicalSpatialForm (spatialVec y) = -spatialNormSq y := by
  simp [cosmologicalSpatialForm_apply, spatialNormSq_def]

/-- For `cosmologicalSpatialForm`, `unicornDenom` simplifies identically to `|y^0| - w`. -/
@[simp, grind =]
theorem unicornDenom_cosmologicalSpatialForm (y : EuclideanSpace ℝ (Fin 4)) :
    unicornDenom cosmologicalSpatialForm y = |y 0| - spatialNorm y := by
  rw [unicornDenom_def, cosmologicalSpatialForm_spatialVec, abs_neg,
    abs_of_nonneg (spatialNormSq_nonneg y), ← spatialNorm_def]
  rcases (spatialNormSq_nonneg y).eq_or_lt with h0 | hpos
  · simp [← h0, spatialNorm_def]
  · have hneg : -spatialNormSq y < 0 := neg_lt_zero.mpr hpos
    rw [Real.sign_of_neg hneg]
    ring

/-- Radial form of the cosmological unicorn metric off the light cone (`|y^0| ≠ w`), depending
only on `(x^0, y^0, w)` (Sec. 4.4, Eqs. (42) and (44)). -/
theorem cosmological_unicorn_radial_form (f : ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin 4))
    (hcone : |y 0| ≠ spatialNorm y) :
    modifiedUnicornMetric f cosmologicalSpatialForm x y =
      f (x 0) * (|y 0| - spatialNorm y) *
        Real.exp (|y 0| / (|y 0| - spatialNorm y)) := by
  have hden : unicornDenom cosmologicalSpatialForm y ≠ 0 := by
    rw [unicornDenom_cosmologicalSpatialForm]
    exact sub_ne_zero.mpr hcone
  rw [modifiedUnicornMetric_of_denom_ne_zero _ _ _ _ hden, modifiedUnicornPreMetric_def,
    unicornDenom_cosmologicalSpatialForm]

/-- Complete piece-free evaluation of `modifiedUnicornMetric f cosmologicalSpatialForm` in terms
of `(x^0, y^0, spatialNorm y)` (Eqs. (42) and (44)). -/
theorem modifiedUnicornMetric_cosmological_eq (f : ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin 4)) :
    modifiedUnicornMetric f cosmologicalSpatialForm x y =
      if |y 0| = spatialNorm y then 0
      else f (x 0) * (|y 0| - spatialNorm y) *
        Real.exp (|y 0| / (|y 0| - spatialNorm y)) := by
  split_ifs with h
  · have hden : unicornDenom cosmologicalSpatialForm y = 0 := by
      rw [unicornDenom_cosmologicalSpatialForm, sub_eq_zero.mpr h]
    exact modifiedUnicornMetric_of_denom_eq_zero f cosmologicalSpatialForm x y hden
  · exact cosmological_unicorn_radial_form f x y h

/-- Evaluation of the cosmological unicorn metric on a comoving rest velocity
(`spatialNorm y = 0`, `y^0 ≠ 0`). -/
theorem cosmological_unicorn_at_rest (f : ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin 4))
    (hw : spatialNorm y = 0) (hy0 : y 0 ≠ 0) :
    modifiedUnicornMetric f cosmologicalSpatialForm x y =
      f (x 0) * |y 0| * Real.exp 1 := by
  have hcone : |y 0| ≠ spatialNorm y := by
    rw [hw]
    exact abs_ne_zero.mpr hy0
  rw [cosmological_unicorn_radial_form f x y hcone, hw, sub_zero, div_self (abs_ne_zero.mpr hy0)]

/-- Spatial translation `(x^0, x^1, x^2, x^3) ↦ (x^0, x^1 + a_1, x^2 + a_2, x^3 + a_3)`. -/
def spatialTranslate (a : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  x + WithLp.toLp 2 (Fin.cons 0 a)

/-- Definitional formula for `spatialTranslate`. -/
theorem spatialTranslate_def (a : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    spatialTranslate a x = x + WithLp.toLp 2 (Fin.cons 0 a) := by rfl

/-- `spatialTranslate` preserves the time coordinate `x^0`. -/
@[simp, grind =]
theorem spatialTranslate_zero_coord (a : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    spatialTranslate a x 0 = x 0 := by
  simp [spatialTranslate_def]

/-- `spatialTranslate` shifts spatial coordinates by `a`. -/
@[simp, grind =]
theorem spatialTranslate_succ_coord (a : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    spatialTranslate a x i.succ = x i.succ + a i := by
  simp [spatialTranslate_def]

/-- Spatial homogeneity: pulling back `modifiedUnicornMetric f ϕ` along any spatial translation
leaves it strictly invariant (Sec. 4.4, line 549). -/
theorem pullback_spatialTranslate_modifiedUnicornMetric (a : Fin 3 → ℝ) (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x y : EuclideanSpace ℝ (Fin 4)) :
    FinslerGeometry.pullback (spatialTranslate a) (modifiedUnicornMetric f ϕ) x y =
      modifiedUnicornMetric f ϕ x y := by
  have hfd : HasFDerivAt (spatialTranslate a)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) x := by
    refine (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))).hasFDerivAt (x := x)).add_const
      (WithLp.toLp 2 (Fin.cons (0 : ℝ) a))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by rfl)
  rw [FinslerGeometry.pullback_apply, hfd.fderiv, ContinuousLinearMap.id_apply,
    modifiedUnicornMetric_eq_conformal, modifiedUnicornMetric_eq_conformal,
    spatialTranslate_zero_coord]

/-- Block-diagonal lift of a spatial orthogonal transformation
`R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)` to `EuclideanSpace ℝ (Fin 4)`,
fixing `y^0` and acting by `R` on `(y^1, y^2, y^3)`. -/
noncomputable def spatialOrthogonalLift
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun y := WithLp.toLp 2 (Fin.cons (y 0) (R (WithLp.toLp 2 (spatialVec y))).ofLp)
  map_add' y z := by
    ext μ
    refine Fin.cases ?_ (fun i ↦ ?_) μ
    · simp
    · simp [map_add]
  map_smul' c y := by
    ext μ
    refine Fin.cases ?_ (fun i ↦ ?_) μ
    · simp
    · simp [map_smul]
  invFun y := WithLp.toLp 2 (Fin.cons (y 0) (R.symm (WithLp.toLp 2 (spatialVec y))).ofLp)
  left_inv y := by
    have hsp : WithLp.toLp 2 (spatialVec
        (WithLp.toLp 2 (Fin.cons (y 0) (R (WithLp.toLp 2 (spatialVec y))).ofLp))) =
        R (WithLp.toLp 2 (spatialVec y)) := by
      ext i; simp
    ext μ
    refine Fin.cases ?_ (fun i ↦ ?_) μ
    · simp
    · simp [hsp]
  right_inv y := by
    have hsp : WithLp.toLp 2 (spatialVec
        (WithLp.toLp 2 (Fin.cons (y 0) (R.symm (WithLp.toLp 2 (spatialVec y))).ofLp))) =
        R.symm (WithLp.toLp 2 (spatialVec y)) := by
      ext i; simp
    ext μ
    refine Fin.cases ?_ (fun i ↦ ?_) μ
    · simp
    · simp [hsp]
  norm_map' y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hR : ‖R (WithLp.toLp 2 (spatialVec y))‖ ^ 2 =
        ‖WithLp.toLp 2 (spatialVec y)‖ ^ 2 := by
      rw [R.norm_map]
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three,
      Fin.sum_univ_three] at hR
    simp only [Real.norm_eq_abs, sq_abs, spatialVec_apply] at hR
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    change y.ofLp 0 ^ 2 + (R (WithLp.toLp 2 (spatialVec y))).ofLp 0 ^ 2 +
        (R (WithLp.toLp 2 (spatialVec y))).ofLp 1 ^ 2 +
        (R (WithLp.toLp 2 (spatialVec y))).ofLp 2 ^ 2 =
      y.ofLp 0 ^ 2 + y.ofLp (Fin.succ 0) ^ 2 + y.ofLp (Fin.succ 1) ^ 2 +
        y.ofLp (Fin.succ 2) ^ 2
    linarith

/-- `spatialOrthogonalLift R` fixes the time component `y^0`. -/
@[simp, grind =]
theorem spatialOrthogonalLift_zero_coord
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 4)) :
    spatialOrthogonalLift R y 0 = y 0 := by rfl

/-- `spatialOrthogonalLift R` acts by `R` on spatial components. -/
@[simp, grind =]
theorem spatialOrthogonalLift_succ_coord
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    spatialOrthogonalLift R y i.succ = R (WithLp.toLp 2 (spatialVec y)) i := by rfl

/-- `spatialNormSq` is invariant under `spatialOrthogonalLift R`. -/
@[simp, grind =]
theorem spatialNormSq_spatialOrthogonalLift
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 4)) :
    spatialNormSq (spatialOrthogonalLift R y) = spatialNormSq y := by
  have hR : ‖R (WithLp.toLp 2 (spatialVec y))‖ ^ 2 =
      ‖WithLp.toLp 2 (spatialVec y)‖ ^ 2 := by
    rw [R.norm_map]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three] at hR
  simp only [Real.norm_eq_abs, sq_abs, spatialVec_apply] at hR
  rw [spatialNormSq_def, spatialNormSq_def]
  exact hR

/-- `spatialNorm` is invariant under `spatialOrthogonalLift R`. -/
@[simp, grind =]
theorem spatialNorm_spatialOrthogonalLift
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 4)) :
    spatialNorm (spatialOrthogonalLift R y) = spatialNorm y := by
  rw [spatialNorm_def, spatialNorm_def, spatialNormSq_spatialOrthogonalLift]

/-- Spatial $O(3)$ isotropy: pulling back `modifiedUnicornMetric f cosmologicalSpatialForm` along
any `spatialOrthogonalLift R` leaves it invariant (Sec. 4.4, lines 543--549). -/
theorem pullback_spatialOrthogonalLift_cosmological
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin 4)) :
    FinslerGeometry.pullback (spatialOrthogonalLift R)
      (modifiedUnicornMetric f cosmologicalSpatialForm) x y =
      modifiedUnicornMetric f cosmologicalSpatialForm x y := by
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (spatialOrthogonalLift R).toLinearIsometry.toContinuousLinearMap
  have hfd : fderiv ℝ (fun z ↦ spatialOrthogonalLift R z) x = L := L.fderiv
  have hLy : L y = spatialOrthogonalLift R y := by rfl
  rw [FinslerGeometry.pullback_apply, hfd, hLy,
    modifiedUnicornMetric_cosmological_eq, modifiedUnicornMetric_cosmological_eq,
    spatialOrthogonalLift_zero_coord, spatialOrthogonalLift_zero_coord,
    spatialNorm_spatialOrthogonalLift]

/-- Spatial quadratic form `(y^1)² + (y^2)² - (y^3)²` of Lorentzian signature `(+, +, -)`
(Sec. 4.4, line 549). -/
noncomputable def lorentzSpatialForm : QuadraticForm ℝ (Fin 3 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ), 1, -1]

/-- Definitional formula for `lorentzSpatialForm`. -/
theorem lorentzSpatialForm_def :
    lorentzSpatialForm = QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ), 1, -1] := by rfl

/-- Evaluation of `lorentzSpatialForm` on `v : Fin 3 → ℝ`. -/
@[simp, grind =]
theorem lorentzSpatialForm_apply (v : Fin 3 → ℝ) :
    lorentzSpatialForm v = v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 := by
  simp [lorentzSpatialForm_def, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
  ring

/-- Spatial orthogonal reflection swapping coordinates `0` and `2` (`y^1 ↔ y^3`). -/
noncomputable def swapFirstThirdSpatial :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2)

/-- Failure of spatial $O(3)$ isotropy for signature `(+, +, -)` (Sec. 4.4, line 549): at
`y = (5, 4, 0, 0)` (where both `y` and `R y` belong to `unicornSmoothDomain lorentzSpatialForm`),
swapping `y^1 ↔ y^3` breaks invariance whenever `f (x 0) ≠ 0`. -/
theorem not_isotropic_lorentzSpatialForm (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (hf : f (x 0) ≠ 0) :
    ∃ y ∈ unicornSmoothDomain lorentzSpatialForm,
      spatialOrthogonalLift swapFirstThirdSpatial y ∈ unicornSmoothDomain lorentzSpatialForm ∧
        modifiedUnicornMetric f lorentzSpatialForm x
          (spatialOrthogonalLift swapFirstThirdSpatial y) ≠
          modifiedUnicornMetric f lorentzSpatialForm x y := by
  let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![5, 4, 0, 0]
  let y' : EuclideanSpace ℝ (Fin 4) := spatialOrthogonalLift swapFirstThirdSpatial y
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hswap : y' = WithLp.toLp 2 ![5, 0, 0, 4] := by
    ext μ
    refine Fin.cases ?_ (fun i ↦ ?_) μ
    · simp [y', y]
    · dsimp only [y']
      rw [spatialOrthogonalLift_succ_coord, swapFirstThirdSpatial,
        LinearIsometryEquiv.piLpCongrLeft_apply]
      fin_cases i <;> simp [y, Equiv.swap_apply_def]
  have hϕ : lorentzSpatialForm (spatialVec y) = 16 := by
    simp [y]
    norm_num
  have hden : unicornDenom lorentzSpatialForm y = 9 := by
    rw [unicornDenom_def, hϕ]
    have hy0 : y 0 = 5 := by rfl
    rw [hy0, Real.sign_of_pos (by norm_num : (0 : ℝ) < 16)]
    norm_num [hsqrt16]
  have hϕ' : lorentzSpatialForm (spatialVec y') = -16 := by
    rw [hswap]
    simp
    norm_num
  have hden' : unicornDenom lorentzSpatialForm y' = 1 := by
    rw [unicornDenom_def, hϕ']
    have hy0' : y' 0 = 5 := by rw [hswap]; rfl
    rw [hy0', Real.sign_of_neg (by norm_num : (-16 : ℝ) < 0)]
    norm_num [hsqrt16]
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [mem_unicornSmoothDomain_iff, hϕ, hden]
    exact ⟨show (5 : ℝ) ≠ 0 by norm_num, by norm_num, by norm_num⟩
  · change y' ∈ unicornSmoothDomain lorentzSpatialForm
    rw [mem_unicornSmoothDomain_iff, hϕ', hden']
    refine ⟨?_, by norm_num, by norm_num⟩
    rw [hswap]
    exact show (5 : ℝ) ≠ 0 by norm_num
  · change modifiedUnicornMetric f lorentzSpatialForm x y' ≠
      modifiedUnicornMetric f lorentzSpatialForm x y
    rw [modifiedUnicornMetric_of_denom_ne_zero _ _ _ _ (by rw [hden']; norm_num),
      modifiedUnicornMetric_of_denom_ne_zero _ _ _ _ (by rw [hden]; norm_num),
      modifiedUnicornPreMetric_def, modifiedUnicornPreMetric_def, hden, hden']
    have hy0 : |y 0| = 5 := by simp [y]
    have hy0' : |y' 0| = 5 := by rw [hswap]; simp
    rw [hy0, hy0']
    intro heq
    have hcancel : 1 * Real.exp (5 / 1 : ℝ) = 9 * Real.exp (5 / 9 : ℝ) := by
      apply mul_left_cancel₀ hf
      linarith
    have hexp_split : Real.exp (5 / 1 : ℝ) = Real.exp (5 / 9 : ℝ) * Real.exp (40 / 9 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    have hexp40 : Real.exp (40 / 9 : ℝ) = 9 := by
      apply mul_left_cancel₀ (Real.exp_ne_zero (5 / 9 : ℝ))
      linarith
    have h20 : (29 / 9 : ℝ) ≤ Real.exp (20 / 9 : ℝ) := by
      linarith [Real.add_one_le_exp (20 / 9 : ℝ)]
    have hsq : (29 / 9 : ℝ) ^ 2 ≤ Real.exp (40 / 9 : ℝ) := by
      have hmul : Real.exp (20 / 9 : ℝ) * Real.exp (20 / 9 : ℝ) = Real.exp (40 / 9 : ℝ) := by
        rw [← Real.exp_add]
        norm_num
      nlinarith
    linarith

/-- Spatial spherical coordinate map
`(x^0, r, θ, φ) ↦ (x^0, r sin θ cos φ, r sin θ sin φ, r cos θ)` (Sec. 4.4, lines 543--548). -/
noncomputable def sphericalToCartesian (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![p 0, p 1 * Real.sin (p 2) * Real.cos (p 3),
    p 1 * Real.sin (p 2) * Real.sin (p 3), p 1 * Real.cos (p 2)]

/-- Definitional formula for `sphericalToCartesian`. -/
theorem sphericalToCartesian_def (p : EuclideanSpace ℝ (Fin 4)) :
    sphericalToCartesian p =
      WithLp.toLp 2 ![p 0, p 1 * Real.sin (p 2) * Real.cos (p 3),
        p 1 * Real.sin (p 2) * Real.sin (p 3), p 1 * Real.cos (p 2)] := by rfl

/-- Time component of `sphericalToCartesian`. -/
@[simp, grind =]
theorem sphericalToCartesian_zero (p : EuclideanSpace ℝ (Fin 4)) :
    sphericalToCartesian p 0 = p 0 := by rfl

private noncomputable def sphericalJacobianCLM (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let pL : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun μ ↦ EuclideanSpace.proj (𝕜 := ℝ) μ
  let d0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := pL 0
  let d1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (Real.sin (p 2) * Real.cos (p 3)) • pL 1 +
      (p 1 * Real.cos (p 2) * Real.cos (p 3)) • pL 2 -
      (p 1 * Real.sin (p 2) * Real.sin (p 3)) • pL 3
  let d2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (Real.sin (p 2) * Real.sin (p 3)) • pL 1 +
      (p 1 * Real.cos (p 2) * Real.sin (p 3)) • pL 2 +
      (p 1 * Real.sin (p 2) * Real.cos (p 3)) • pL 3
  let d3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    Real.cos (p 2) • pL 1 - (p 1 * Real.sin (p 2)) • pL 2
  d0.smulRight (EuclideanSpace.single 0 1) +
    d1.smulRight (EuclideanSpace.single 1 1) +
    d2.smulRight (EuclideanSpace.single 2 1) +
    d3.smulRight (EuclideanSpace.single 3 1)

private lemma hasFDerivAt_sphericalToCartesian (p : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt sphericalToCartesian (sphericalJacobianCLM p) p := by
  let pL : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun μ ↦ EuclideanSpace.proj (𝕜 := ℝ) μ
  have hp0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 0) (pL 0) p := (pL 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 1) (pL 1) p := (pL 1).hasFDerivAt
  have hsin2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) ↦ Real.sin (q 2))
      (Real.cos (p 2) • pL 2) p :=
    HasDerivAt.comp_hasFDerivAt p (Real.hasDerivAt_sin (pL 2 p)) (pL 2).hasFDerivAt
  have hcos2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (q 2))
      ((-Real.sin (p 2)) • pL 2) p :=
    HasDerivAt.comp_hasFDerivAt p (Real.hasDerivAt_cos (pL 2 p)) (pL 2).hasFDerivAt
  have hsin3 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) ↦ Real.sin (q 3))
      (Real.cos (p 3) • pL 3) p :=
    HasDerivAt.comp_hasFDerivAt p (Real.hasDerivAt_sin (pL 3 p)) (pL 3).hasFDerivAt
  have hcos3 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (q 3))
      ((-Real.sin (p 3)) • pL 3) p :=
    HasDerivAt.comp_hasFDerivAt p (Real.hasDerivAt_cos (pL 3 p)) (pL 3).hasFDerivAt
  have hg12 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 1 * Real.sin (q 2))
      (Real.sin (p 2) • pL 1 + (p 1 * Real.cos (p 2)) • pL 2) p := by
    refine (hp1.mul hsin2).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, pL, PiLp.proj_apply, smul_eq_mul]
    ring
  have hg1 : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 1 * Real.sin (q 2) * Real.cos (q 3))
      ((Real.sin (p 2) * Real.cos (p 3)) • pL 1 +
        (p 1 * Real.cos (p 2) * Real.cos (p 3)) • pL 2 -
        (p 1 * Real.sin (p 2) * Real.sin (p 3)) • pL 3) p := by
    refine (hg12.mul hcos3).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, pL, PiLp.proj_apply, smul_eq_mul]
    ring
  have hg2 : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 1 * Real.sin (q 2) * Real.sin (q 3))
      ((Real.sin (p 2) * Real.sin (p 3)) • pL 1 +
        (p 1 * Real.cos (p 2) * Real.sin (p 3)) • pL 2 +
        (p 1 * Real.sin (p 2) * Real.cos (p 3)) • pL 3) p := by
    refine (hg12.mul hsin3).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, pL, PiLp.proj_apply, smul_eq_mul]
    ring
  have hg3 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 1 * Real.cos (q 2))
      (Real.cos (p 2) • pL 1 - (p 1 * Real.sin (p 2)) • pL 2) p := by
    refine (hp1.mul hcos2).congr_fderiv ?_
    ext v
    simp only [sub_apply, add_apply, smul_apply, pL, PiLp.proj_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt
      (fun q ↦ q 0 • EuclideanSpace.single 0 1 +
        (q 1 * Real.sin (q 2) * Real.cos (q 3)) • EuclideanSpace.single 1 1 +
        (q 1 * Real.sin (q 2) * Real.sin (q 3)) • EuclideanSpace.single 2 1 +
        (q 1 * Real.cos (q 2)) • EuclideanSpace.single 3 1)
      (sphericalJacobianCLM p) p :=
    (((hp0.smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).add
      (hg1.smul_const (EuclideanSpace.single 1 1))).add
      (hg2.smul_const (EuclideanSpace.single 2 1))).add
      (hg3.smul_const (EuclideanSpace.single 3 1))
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
  ext μ
  fin_cases μ <;> simp [sphericalToCartesian_def]

/-- Time component of `fderiv ℝ sphericalToCartesian p v`. -/
@[simp, grind =]
theorem fderiv_sphericalToCartesian_zero (p v : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ sphericalToCartesian p v 0 = v 0 := by
  rw [(hasFDerivAt_sphericalToCartesian p).fderiv]
  simp [sphericalJacobianCLM]

/-- **Eq. (43)** (Sec. 4.4, lines 546--548): in spatial spherical coordinates `(x^0, r, θ, φ)`
with tangent velocities `(y^0, y^r, y^θ, y^φ)`, the squared Euclidean spatial speed is
`w² = (y^r)² + r² ((y^θ)² + sin² θ (y^φ)²)`. -/
theorem spatialNormSq_fderiv_sphericalToCartesian (p v : EuclideanSpace ℝ (Fin 4)) :
    spatialNormSq (fderiv ℝ sphericalToCartesian p v) =
      v 1 ^ 2 + p 1 ^ 2 * (v 2 ^ 2 + Real.sin (p 2) ^ 2 * v 3 ^ 2) := by
  rw [(hasFDerivAt_sphericalToCartesian p).fderiv, spatialNormSq_def]
  have hc1 : sphericalJacobianCLM p v 1 =
      v 1 * Real.sin (p 2) * Real.cos (p 3) +
        p 1 * Real.cos (p 2) * Real.cos (p 3) * v 2 -
        p 1 * Real.sin (p 2) * Real.sin (p 3) * v 3 := by
    simp [sphericalJacobianCLM]; ring
  have hc2 : sphericalJacobianCLM p v 2 =
      v 1 * Real.sin (p 2) * Real.sin (p 3) +
        p 1 * Real.cos (p 2) * Real.sin (p 3) * v 2 +
        p 1 * Real.sin (p 2) * Real.cos (p 3) * v 3 := by
    simp [sphericalJacobianCLM]; ring
  have hc3 : sphericalJacobianCLM p v 3 =
      v 1 * Real.cos (p 2) - p 1 * Real.sin (p 2) * v 2 := by
    simp [sphericalJacobianCLM]; ring
  rw [hc1, hc2, hc3]
  have hθ : Real.sin (p 2) ^ 2 + Real.cos (p 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (p 2)
  have hφ : Real.sin (p 3) ^ 2 + Real.cos (p 3) ^ 2 = 1 := Real.sin_sq_add_cos_sq (p 3)
  linear_combination
    ((v 1 * Real.sin (p 2) + p 1 * Real.cos (p 2) * v 2) ^ 2 +
      (p 1 * Real.sin (p 2) * v 3) ^ 2) * hφ +
    (v 1 ^ 2 + p 1 ^ 2 * v 2 ^ 2) * hθ

/-- Spherical spatial speed `w = √((y^r)² + r² ((y^θ)² + sin² θ (y^φ)²))` (Eq. (43)). -/
noncomputable def sphericalRadialSpeed (p v : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sqrt (v 1 ^ 2 + p 1 ^ 2 * (v 2 ^ 2 + Real.sin (p 2) ^ 2 * v 3 ^ 2))

/-- Definitional formula for `sphericalRadialSpeed`. -/
theorem sphericalRadialSpeed_def (p v : EuclideanSpace ℝ (Fin 4)) :
    sphericalRadialSpeed p v =
      Real.sqrt (v 1 ^ 2 + p 1 ^ 2 * (v 2 ^ 2 + Real.sin (p 2) ^ 2 * v 3 ^ 2)) := by rfl

/-- `spatialNorm` of `fderiv ℝ sphericalToCartesian p v` equals `sphericalRadialSpeed p v`. -/
@[simp, grind =]
theorem spatialNorm_fderiv_sphericalToCartesian (p v : EuclideanSpace ℝ (Fin 4)) :
    spatialNorm (fderiv ℝ sphericalToCartesian p v) = sphericalRadialSpeed p v := by
  rw [spatialNorm_def, spatialNormSq_fderiv_sphericalToCartesian, sphericalRadialSpeed_def]

/-- Pullback of the cosmological unicorn metric `modifiedUnicornMetric f cosmologicalSpatialForm`
into spherical coordinates `(x^0, r, θ, φ; y^0, y^r, y^θ, y^φ)` (Eqs. (42)--(44)). -/
theorem pullback_sphericalToCartesian_cosmological (f : ℝ → ℝ)
    (p v : EuclideanSpace ℝ (Fin 4)) :
    FinslerGeometry.pullback sphericalToCartesian
      (modifiedUnicornMetric f cosmologicalSpatialForm) p v =
      if |v 0| = sphericalRadialSpeed p v then 0
      else f (p 0) * (|v 0| - sphericalRadialSpeed p v) *
        Real.exp (|v 0| / (|v 0| - sphericalRadialSpeed p v)) := by
  rw [FinslerGeometry.pullback_apply, modifiedUnicornMetric_cosmological_eq,
    sphericalToCartesian_zero, fderiv_sphericalToCartesian_zero,
    spatialNorm_fderiv_sphericalToCartesian]

/-- `sphericalToCartesian` is an immersion at `(x^0, r, θ, φ)` whenever `r ≠ 0` and
`sin θ ≠ 0`. -/
theorem isImmersionAt_sphericalToCartesian {p : EuclideanSpace ℝ (Fin 4)}
    (hr : p 1 ≠ 0) (hsin : Real.sin (p 2) ≠ 0) :
    FinslerGeometry.IsImmersionAt sphericalToCartesian p := by
  rw [FinslerGeometry.isImmersionAt_iff]
  refine ⟨(hasFDerivAt_sphericalToCartesian p).differentiableAt, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv0 : v 0 = 0 := by
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) hv
    simpa using h
  have hsq : v 1 ^ 2 + p 1 ^ 2 * (v 2 ^ 2 + Real.sin (p 2) ^ 2 * v 3 ^ 2) = 0 := by
    rw [← spatialNormSq_fderiv_sphericalToCartesian, hv, spatialNormSq_def]
    norm_num
  have hr2 : 0 < p 1 ^ 2 := sq_pos_of_ne_zero hr
  have hs2 : 0 < Real.sin (p 2) ^ 2 := sq_pos_of_ne_zero hsin
  have hnonneg : 0 ≤ p 1 ^ 2 * (v 2 ^ 2 + Real.sin (p 2) ^ 2 * v 3 ^ 2) := by positivity
  have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1)]
  have hinner : v 2 ^ 2 + Real.sin (p 2) ^ 2 * v 3 ^ 2 = 0 := by
    have hp : p 1 ^ 2 * (v 2 ^ 2 + Real.sin (p 2) ^ 2 * v 3 ^ 2) = 0 := by
      nlinarith [sq_nonneg (v 1)]
    exact (mul_eq_zero.mp hp).resolve_left hr2.ne'
  have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 2), mul_nonneg hs2.le (sq_nonneg (v 3))]
  have hv3 : v 3 = 0 := by
    have hp : Real.sin (p 2) ^ 2 * v 3 ^ 2 = 0 := by nlinarith [sq_nonneg (v 2)]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hp).resolve_left hs2.ne')
  ext μ
  fin_cases μ <;> simp [hv0, hv1, hv2, hv3]

end CosmologicalSymmetry

/-! ### 3. Flat FLRW Analogy and Cosmological Time Reparametrization -/

section CosmologicalTime

/-- Seed Minkowski Finsler function `F_{0,FLRW}(y) = √(-(y^0)² + (y^1)² + (y^2)² + (y^3)²)`
underlying flat FLRW geometry in conformal time (Sec. 4.4, Eq. (45), with the missing `+` restored
to match Eq. (46)). -/
noncomputable def flatFLRWSeed (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sqrt (-y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)

/-- Definitional formula for `flatFLRWSeed`. -/
theorem flatFLRWSeed_def (y : EuclideanSpace ℝ (Fin 4)) :
    flatFLRWSeed y = Real.sqrt (-y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by rfl

/-- Conformal-time flat FLRW Finsler function `F(x, y) = f(x^0) F_{0,FLRW}(y)` (Sec. 4.4, lines
555--558). -/
noncomputable def conformalFLRWMetric (f : ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  f (x 0) * flatFLRWSeed y

/-- Definitional formula for `conformalFLRWMetric`. -/
theorem conformalFLRWMetric_def (f : ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin 4)) :
    conformalFLRWMetric f x y = f (x 0) * flatFLRWSeed y := by rfl

/-- Counterexample witnessing the missing `+` typo in Eq. (45) of `arXiv:2306.00722v2`: at
`y = (0, 1, 0, 0)` and unit scale factor, `√(-(y^0)² + (y^1)² (y^2)² + (y^3)²) = 0` disagrees
with the Eq. (46) flat FLRW expression `√(-(y^0)² + (y^1)² + (y^2)² + (y^3)²) = 1`. -/
theorem flatFLRWSeed_typo_eq45_counterexample :
    ∃ y : EuclideanSpace ℝ (Fin 4),
      Real.sqrt (-y 0 ^ 2 + y 1 ^ 2 * y 2 ^ 2 + y 3 ^ 2) ≠ flatFLRWSeed y := by
  refine ⟨WithLp.toLp 2 ![0, 1, 0, 0], ?_⟩
  rw [flatFLRWSeed_def]
  simp

/-- Time-coordinate reparametrization `(x'^0, x'^1, x'^2, x'^3) ↦ (η(x'^0), x'^1, x'^2, x'^3)`
mapping cosmological time `x'^0 = t` to conformal time `x^0 = η(t)`
(Sec. 4.4, lines 559 & 565). -/
def timeCoordMap (η : ℝ → ℝ) (x' : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Fin.cons (η (x' 0)) (spatialVec x'))

/-- Definitional formula for `timeCoordMap`. -/
theorem timeCoordMap_def (η : ℝ → ℝ) (x' : EuclideanSpace ℝ (Fin 4)) :
    timeCoordMap η x' = WithLp.toLp 2 (Fin.cons (η (x' 0)) (spatialVec x')) := by rfl

/-- Time coordinate of `timeCoordMap η x'`. -/
@[simp, grind =]
theorem timeCoordMap_zero (η : ℝ → ℝ) (x' : EuclideanSpace ℝ (Fin 4)) :
    timeCoordMap η x' 0 = η (x' 0) := by rfl

/-- Spatial coordinates of `timeCoordMap η x'`. -/
@[simp, grind =]
theorem timeCoordMap_succ (η : ℝ → ℝ) (x' : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    timeCoordMap η x' i.succ = x' i.succ := by
  simp [timeCoordMap_def]

private lemma hasFDerivAt_timeCoordMap {η : ℝ → ℝ} {x' : EuclideanSpace ℝ (Fin 4)} {d : ℝ}
    (hη : HasDerivAt η d (x' 0)) :
    HasFDerivAt (timeCoordMap η)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) +
        ((d - 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
          (EuclideanSpace.single 0 1)) x' := by
  let p0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hη0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ η (z 0)) (d • p0) x' :=
    HasDerivAt.comp_hasFDerivAt x' hη p0.hasFDerivAt
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ η (z 0) - z 0)
      ((d - 1) • p0) x' := by
    refine (hη0.sub p0.hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, p0, PiLp.proj_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt
      (fun z ↦ z + (η (z 0) - z 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) +
        ((d - 1) • p0).smulRight (EuclideanSpace.single 0 1)) x' :=
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))).hasFDerivAt (x := x')).add
      (hcomp.smul_const (EuclideanSpace.single (0 : Fin 4) 1))
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
  ext μ
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> simp [timeCoordMap_def]

/-- Under `dη / dx'^0 = f(η(x'^0))⁻¹`, the pushed-forward timelike velocity satisfies
`y^0 = y'^0 / f(η(x'^0))`, i.e., `y'^0 = f(x^0) y^0` (Sec. 4.4, lines 559 & 565). -/
theorem fderiv_timeCoordMap_zero {η f : ℝ → ℝ} {x' : EuclideanSpace ℝ (Fin 4)}
    (hη : HasDerivAt η ((f (η (x' 0)))⁻¹) (x' 0)) (y' : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (timeCoordMap η) x' y' 0 = y' 0 / f (η (x' 0)) := by
  rw [(hasFDerivAt_timeCoordMap hη).fderiv]
  simp [div_eq_inv_mul]
  ring

/-- Spatial tangent components are unchanged by `fderiv ℝ (timeCoordMap η) x'`. -/
theorem fderiv_timeCoordMap_succ {η : ℝ → ℝ} {x' : EuclideanSpace ℝ (Fin 4)} {d : ℝ}
    (hη : HasDerivAt η d (x' 0)) (y' : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    fderiv ℝ (timeCoordMap η) x' y' i.succ = y' i.succ := by
  rw [(hasFDerivAt_timeCoordMap hη).fderiv]
  simp

/-- **Eq. (46)** (Sec. 4.4, line 560): pulling back `conformalFLRWMetric f` along `timeCoordMap η`
yields the standard flat FLRW Finsler function
`√(-(y'^0)² + f(η(x'^0))² ((y'^1)² + (y'^2)² + (y'^3)²))`. -/
theorem pullback_timeCoordMap_conformalFLRWMetric {η f : ℝ → ℝ} {x' : EuclideanSpace ℝ (Fin 4)}
    (hη : HasDerivAt η ((f (η (x' 0)))⁻¹) (x' 0)) (hf : 0 < f (η (x' 0)))
    (y' : EuclideanSpace ℝ (Fin 4)) :
    FinslerGeometry.pullback (timeCoordMap η) (conformalFLRWMetric f) x' y' =
      Real.sqrt (-y' 0 ^ 2 + f (η (x' 0)) ^ 2 * (y' 1 ^ 2 + y' 2 ^ 2 + y' 3 ^ 2)) := by
  set a := f (η (x' 0))
  rw [FinslerGeometry.pullback_apply, conformalFLRWMetric_def, timeCoordMap_zero,
    flatFLRWSeed_def, fderiv_timeCoordMap_zero hη y',
    show fderiv ℝ (timeCoordMap η) x' y' 1 = y' 1 from fderiv_timeCoordMap_succ hη y' 0,
    show fderiv ℝ (timeCoordMap η) x' y' 2 = y' 2 from fderiv_timeCoordMap_succ hη y' 1,
    show fderiv ℝ (timeCoordMap η) x' y' 3 = y' 3 from fderiv_timeCoordMap_succ hη y' 2]
  calc
    a * Real.sqrt (-(y' 0 / a) ^ 2 + y' 1 ^ 2 + y' 2 ^ 2 + y' 3 ^ 2) =
        Real.sqrt (a ^ 2) * Real.sqrt (-(y' 0 / a) ^ 2 + y' 1 ^ 2 + y' 2 ^ 2 + y' 3 ^ 2) := by
      rw [Real.sqrt_sq hf.le]
    _ = Real.sqrt (a ^ 2 * (-(y' 0 / a) ^ 2 + y' 1 ^ 2 + y' 2 ^ 2 + y' 3 ^ 2)) := by
      rw [← Real.sqrt_mul (sq_nonneg a)]
    _ = Real.sqrt (-y' 0 ^ 2 + a ^ 2 * (y' 1 ^ 2 + y' 2 ^ 2 + y' 3 ^ 2)) := by
      congr 1
      field_simp [hf.ne']
      ring

/-- Cosmological-time denominator `|y'^0| + sgn(ϕ(y')) a √|ϕ(y')|` appearing in Eq. (47). -/
noncomputable def cosmoDenom (a : ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y' : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  |y' 0| + Real.sign (ϕ (spatialVec y')) * a * Real.sqrt |ϕ (spatialVec y')|

/-- Definitional formula for `cosmoDenom`. -/
theorem cosmoDenom_def (a : ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y' : EuclideanSpace ℝ (Fin 4)) :
    cosmoDenom a ϕ y' =
      |y' 0| + Real.sign (ϕ (spatialVec y')) * a * Real.sqrt |ϕ (spatialVec y')| := by rfl

/-- **Eq. (47)** (Sec. 4.4, lines 566--570): pulling back `modifiedUnicornMetric f ϕ` along
`timeCoordMap η` expresses the conformal factor `f(η(x'^0))` as the spatial cosmological scale
factor. -/
theorem pullback_timeCoordMap_modifiedUnicornMetric {η f : ℝ → ℝ}
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) {x' : EuclideanSpace ℝ (Fin 4)}
    (hη : HasDerivAt η ((f (η (x' 0)))⁻¹) (x' 0)) (hf : 0 < f (η (x' 0)))
    (y' : EuclideanSpace ℝ (Fin 4)) :
    FinslerGeometry.pullback (timeCoordMap η) (modifiedUnicornMetric f ϕ) x' y' =
      if cosmoDenom (f (η (x' 0))) ϕ y' = 0 then 0
      else cosmoDenom (f (η (x' 0))) ϕ y' *
        Real.exp (|y' 0| / cosmoDenom (f (η (x' 0))) ϕ y') := by
  rw [FinslerGeometry.pullback_apply, modifiedUnicornMetric_def]
  set a := f (η (x' 0))
  set y := fderiv ℝ (timeCoordMap η) x' y'
  have hy0 : |y 0| = |y' 0| / a := by
    rw [show y 0 = y' 0 / a from fderiv_timeCoordMap_zero hη y', abs_div, abs_of_pos hf]
  have hsp : spatialVec y = spatialVec y' := by
    ext i
    rw [spatialVec_apply, spatialVec_apply]
    exact fderiv_timeCoordMap_succ hη y' i
  have hden_rel : a * unicornDenom ϕ y = cosmoDenom a ϕ y' := by
    rw [unicornDenom_def, cosmoDenom_def, hy0, hsp]
    field_simp [hf.ne']
  by_cases h0 : unicornDenom ϕ y = 0
  · have hc0 : cosmoDenom a ϕ y' = 0 := by rw [← hden_rel, h0, mul_zero]
    simp [h0, hc0]
  · have hc0 : cosmoDenom a ϕ y' ≠ 0 := by
      rw [← hden_rel]
      exact mul_ne_zero hf.ne' h0
    simp only [h0, hc0, ↓reduceIte, modifiedUnicornPreMetric_def, timeCoordMap_zero,
      show f (η (x' 0)) = a by rfl, hden_rel]
    congr 2
    rw [hy0, ← hden_rel]
    field_simp [hf.ne', h0]

/-- Forward cosmological time `t(η) = (c₁ / c₂) exp(c₂ η) + c₃` integrating `dt = c₁ e^{c₂ η} dη`
(Sec. 4.4, Eq. (48)). -/
noncomputable def cosmoTimeOfConformal (c₁ c₂ c₃ η : ℝ) : ℝ :=
  (c₁ / c₂) * Real.exp (c₂ * η) + c₃

/-- Definitional formula for `cosmoTimeOfConformal`. -/
theorem cosmoTimeOfConformal_def (c₁ c₂ c₃ η : ℝ) :
    cosmoTimeOfConformal c₁ c₂ c₃ η = (c₁ / c₂) * Real.exp (c₂ * η) + c₃ := by rfl

/-- Inverse conformal time `η(t) = c₂⁻¹ log((c₂ / c₁)(t - c₃))` as a function of cosmological
time `t` (Sec. 4.4, Eq. (48)). -/
noncomputable def conformalTimeOfCosmo (c₁ c₂ c₃ t : ℝ) : ℝ :=
  c₂⁻¹ * Real.log ((c₂ / c₁) * (t - c₃))

/-- Definitional formula for `conformalTimeOfCosmo`. -/
theorem conformalTimeOfCosmo_def (c₁ c₂ c₃ t : ℝ) :
    conformalTimeOfCosmo c₁ c₂ c₃ t = c₂⁻¹ * Real.log ((c₂ / c₁) * (t - c₃)) := by rfl

/-- Linear cosmological scale factor `f(t) = c₂ (t - c₃)` of the vacuum unicorn universe
(Sec. 4.4, Eq. (49)). -/
def vacuumCosmologicalScaleFactor (c₂ c₃ t : ℝ) : ℝ :=
  c₂ * (t - c₃)

/-- Definitional formula for `vacuumCosmologicalScaleFactor`. -/
theorem vacuumCosmologicalScaleFactor_def (c₂ c₃ t : ℝ) :
    vacuumCosmologicalScaleFactor c₂ c₃ t = c₂ * (t - c₃) := by rfl

/-- **Eq. (48) forward ODE**: `cosmoTimeOfConformal` satisfies `dt / dη = c₁ exp(c₂ η)`. -/
theorem hasDerivAt_cosmoTimeOfConformal {c₁ c₂ c₃ η : ℝ} (hc₂ : c₂ ≠ 0) :
    HasDerivAt (cosmoTimeOfConformal c₁ c₂ c₃) (c₁ * Real.exp (c₂ * η)) η := by
  have hlin : HasDerivAt (fun s ↦ c₂ * s) c₂ η :=
    ((hasDerivAt_id η).const_mul c₂).congr_deriv (mul_one c₂)
  have hexp : HasDerivAt (fun s ↦ Real.exp (c₂ * s)) (Real.exp (c₂ * η) * c₂) η :=
    HasDerivAt.comp η (Real.hasDerivAt_exp (c₂ * η)) hlin
  exact ((hexp.const_mul (c₁ / c₂)).add_const c₃).congr_deriv (by field_simp [hc₂])

/-- Left-inverse identity `η(t(η)) = η` for the conformal/cosmological time diffeomorphism
(Eq. (48)). -/
theorem conformalTimeOfCosmo_cosmoTimeOfConformal {c₁ c₂ c₃ η : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    conformalTimeOfCosmo c₁ c₂ c₃ (cosmoTimeOfConformal c₁ c₂ c₃ η) = η := by
  rw [conformalTimeOfCosmo_def, cosmoTimeOfConformal_def]
  have harg : (c₂ / c₁) * ((c₁ / c₂) * Real.exp (c₂ * η) + c₃ - c₃) = Real.exp (c₂ * η) := by
    field_simp [hc₁, hc₂]
    ring
  rw [harg, Real.log_exp]
  field_simp [hc₂]

/-- Right-inverse identity `t(η(t)) = t` on the domain `0 < (c₂ / c₁) * (t - c₃)` (Eq. (48)). -/
theorem cosmoTimeOfConformal_conformalTimeOfCosmo {c₁ c₂ c₃ t : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hdom : 0 < (c₂ / c₁) * (t - c₃)) :
    cosmoTimeOfConformal c₁ c₂ c₃ (conformalTimeOfCosmo c₁ c₂ c₃ t) = t := by
  rw [cosmoTimeOfConformal_def, conformalTimeOfCosmo_def]
  have hmul : c₂ * (c₂⁻¹ * Real.log ((c₂ / c₁) * (t - c₃))) =
      Real.log ((c₂ / c₁) * (t - c₃)) := by
    field_simp [hc₂]
  rw [hmul, Real.exp_log hdom]
  field_simp [hc₁, hc₂]
  ring

/-- **Eq. (49) linear scale factor**: substituting `η(t)` into `f(η) = c₁ exp(c₂ η)` yields the
linear cosmological scale factor `c₂ (t - c₃)` (Sec. 4.4, lines 577--580). -/
theorem vacuumScaleFactor_conformalTimeOfCosmo {c₁ c₂ c₃ t : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hdom : 0 < (c₂ / c₁) * (t - c₃)) :
    (fun η ↦ c₁ * Real.exp (c₂ * η)) (conformalTimeOfCosmo c₁ c₂ c₃ t) =
      vacuumCosmologicalScaleFactor c₂ c₃ t := by
  dsimp only
  rw [conformalTimeOfCosmo_def, vacuumCosmologicalScaleFactor_def]
  have hmul : c₂ * (c₂⁻¹ * Real.log ((c₂ / c₁) * (t - c₃))) =
      Real.log ((c₂ / c₁) * (t - c₃)) := by
    field_simp [hc₂]
  rw [hmul, Real.exp_log hdom]
  field_simp [hc₁]

/-- **Eq. (48) inverse derivative**: `conformalTimeOfCosmo` satisfies
`dη / dt = (c₁ exp(c₂ η(t)))⁻¹`. -/
theorem hasDerivAt_conformalTimeOfCosmo {c₁ c₂ c₃ t : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hdom : 0 < (c₂ / c₁) * (t - c₃)) :
    HasDerivAt (conformalTimeOfCosmo c₁ c₂ c₃)
      ((c₁ * Real.exp (c₂ * conformalTimeOfCosmo c₁ c₂ c₃ t))⁻¹) t := by
  have hu : HasDerivAt (fun s ↦ (c₂ / c₁) * (s - c₃)) (c₂ / c₁) t :=
    (((hasDerivAt_id t).sub_const c₃).const_mul (c₂ / c₁)).congr_deriv (mul_one _)
  have hlog : HasDerivAt (fun s ↦ Real.log ((c₂ / c₁) * (s - c₃)))
      (((c₂ / c₁) * (t - c₃))⁻¹ * (c₂ / c₁)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_log hdom.ne') hu
  have hscale := vacuumScaleFactor_conformalTimeOfCosmo hc₁ hc₂ hdom
  dsimp only at hscale
  rw [hscale, vacuumCosmologicalScaleFactor_def]
  have htc : t - c₃ ≠ 0 := fun h0 ↦ by simp [h0] at hdom
  exact (hlog.const_mul c₂⁻¹).congr_deriv (by field_simp [hc₁, hc₂, htc])

/-- Specialization of Eq. (47) to the exact vacuum unicorn solution `vacuumUnicornMetric c₁ c₂ ϕ`
in cosmological time `x'^0 = t`, showing the spatial scale factor is `c₂ * (x'^0 - c₃)`
(Sec. 4.4, Eqs. (47)--(49)). -/
theorem pullback_timeCoordMap_vacuumUnicornMetric
    (c₁ c₂ c₃ : ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x' y' : EuclideanSpace ℝ (Fin 4))
    (hc₁ : 0 < c₁) (hdom : 0 < (c₂ / c₁) * (x' 0 - c₃)) :
    FinslerGeometry.pullback (timeCoordMap (conformalTimeOfCosmo c₁ c₂ c₃))
      (vacuumUnicornMetric c₁ c₂ ϕ) x' y' =
      if cosmoDenom (vacuumCosmologicalScaleFactor c₂ c₃ (x' 0)) ϕ y' = 0 then 0
      else cosmoDenom (vacuumCosmologicalScaleFactor c₂ c₃ (x' 0)) ϕ y' *
        Real.exp (|y' 0| / cosmoDenom (vacuumCosmologicalScaleFactor c₂ c₃ (x' 0)) ϕ y') := by
  have hc₂ : c₂ ≠ 0 := fun h0 ↦ by simp [h0] at hdom
  have hscale_pos : 0 < vacuumCosmologicalScaleFactor c₂ c₃ (x' 0) := by
    rw [vacuumCosmologicalScaleFactor_def]
    have hmul : 0 < c₁ * ((c₂ / c₁) * (x' 0 - c₃)) := mul_pos hc₁ hdom
    have heq : c₁ * ((c₂ / c₁) * (x' 0 - c₃)) = c₂ * (x' 0 - c₃) := by
      field_simp [hc₁.ne']
    rwa [heq] at hmul
  have hscale := vacuumScaleFactor_conformalTimeOfCosmo hc₁.ne' hc₂ hdom
  have hη := hasDerivAt_conformalTimeOfCosmo hc₁.ne' hc₂ hdom
  have hf : 0 < (fun η ↦ c₁ * Real.exp (c₂ * η)) (conformalTimeOfCosmo c₁ c₂ c₃ (x' 0)) := by
    rwa [hscale]
  have hvac : vacuumUnicornMetric c₁ c₂ ϕ =
      modifiedUnicornMetric (fun t ↦ c₁ * Real.exp (c₂ * t)) ϕ := by
    ext z w
    exact vacuumUnicornMetric_def c₁ c₂ ϕ z w
  dsimp only at hscale
  rw [hvac, pullback_timeCoordMap_modifiedUnicornMetric ϕ hη hf y', hscale]

/-- Homogeneous and isotropic linearly expanding vacuum unicorn metric in cosmological time `t`,
combining Eqs. (42), (47), and (49). -/
theorem pullback_timeCoordMap_cosmological_vacuumUnicornMetric
    (c₁ c₂ c₃ : ℝ) (x' y' : EuclideanSpace ℝ (Fin 4))
    (hc₁ : 0 < c₁) (hdom : 0 < (c₂ / c₁) * (x' 0 - c₃)) :
    FinslerGeometry.pullback (timeCoordMap (conformalTimeOfCosmo c₁ c₂ c₃))
      (vacuumUnicornMetric c₁ c₂ cosmologicalSpatialForm) x' y' =
      let d := |y' 0| - vacuumCosmologicalScaleFactor c₂ c₃ (x' 0) * spatialNorm y'
      if d = 0 then 0 else d * Real.exp (|y' 0| / d) := by
  have hd : cosmoDenom (vacuumCosmologicalScaleFactor c₂ c₃ (x' 0)) cosmologicalSpatialForm y' =
      |y' 0| - vacuumCosmologicalScaleFactor c₂ c₃ (x' 0) * spatialNorm y' := by
    rw [cosmoDenom_def, cosmologicalSpatialForm_spatialVec, abs_neg,
      abs_of_nonneg (spatialNormSq_nonneg y'), ← spatialNorm_def]
    rcases (spatialNormSq_nonneg y').eq_or_lt with h0 | hpos
    · simp [← h0, spatialNorm_def]
    · rw [Real.sign_of_neg (neg_lt_zero.mpr hpos)]
      ring
  rw [pullback_timeCoordMap_vacuumUnicornMetric c₁ c₂ c₃ cosmologicalSpatialForm x' y' hc₁ hdom,
    hd]

end CosmologicalTime

end Papers.arxiv_2306_00722
