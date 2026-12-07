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

public import PaperLib.Geometry.Finsler.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Elgendi and Modified Unicorn Metrics

Definitions and basic analytic and homogeneity properties of Elgendi's unicorn metrics and the
modified unicorn spacetime metrics from Heefer, Pfeifer, Reggio, and Fuster,
*A Cosmological Unicorn Solution to Finsler Gravity* (`arXiv:2306.00722v2`), Sec. 4.1--4.3.

## Main declarations

- **Spatial projection**: `spatialVec`, `spatialVecCLM`, `continuous_spatialVec`,
  `continuous_quadraticForm_fin3`.
- **Elgendi unicorn metrics**: `elgendiAlphaBetaMetric` (Eqs. (14)--(15)), `elgendiUnicornMetric`
  (Eq. (17)), `elgendiAlphaBetaMetric_one_eq`, `absElgendiUnicornMetric` (Eq. (18)),
  `absElgendiUnicornMetric_ne_zero`, `absElgendiDenom_eq_zero_iff`,
  `coord_zero_nonpos_of_absElgendiDenom_eq_zero`, `coord_zero_neg_of_absElgendiDenom_eq_zero`,
  `tendsto_absElgendiUnicornMetric_zero_of_denom_pos`,
  `tendsto_abs_absElgendiUnicornMetric_atTop_of_denom_neg`,
  `not_tendsto_absElgendiUnicornMetric_of_denom_eq_zero`.
- **Modified unicorn metrics & regularity domain**: `unicornDenom`, `continuous_unicornDenom`,
  `unicornDenom_smul_pos`, `modifiedUnicornPreMetric` (Eq. (19)), `modifiedUnicornMetric`
  (Eq. (20)), `vacuumUnicornMetric` (Eq. (39)), `unicornSmoothDomain`,
  `isOpen_unicornSmoothDomain`, `isPosCone_unicornSmoothDomain`,
  `modifiedUnicornMetric_eventuallyEq_preMetric`, `isPosHomogeneousOn_modifiedUnicornMetric`.

## Source correspondence

- `Revision4__journal_proofs_corrections_.tex` (`arXiv:2306.00722v2`):
  - Sec. 4.1, Eqs. (14)--(17) (lines 278--303): `elgendiAlphaBetaMetric`, `elgendiUnicornMetric`,
    `elgendiAlphaBetaMetric_one_eq`.
  - Sec. 4.2, Eqs. (18)--(20) (lines 307--341): `absElgendiUnicornMetric`,
    `absElgendiUnicornMetric_ne_zero`, `absElgendiDenom_eq_zero_iff`,
    `coord_zero_nonpos_of_absElgendiDenom_eq_zero`, `coord_zero_neg_of_absElgendiDenom_eq_zero`,
    `tendsto_absElgendiUnicornMetric_zero_of_denom_pos`,
    `tendsto_abs_absElgendiUnicornMetric_atTop_of_denom_neg`,
    `not_tendsto_absElgendiUnicornMetric_of_denom_eq_zero`, `unicornDenom`,
    `modifiedUnicornPreMetric`, `modifiedUnicornMetric`, `unicornSmoothDomain`,
    `isPosHomogeneousOn_modifiedUnicornMetric`.
  - Sec. 4.3, Eq. (39) (lines 506--510): `vacuumUnicornMetric`.
-/

public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2306_00722

section UnicornMetrics

/-- Spatial 3-vector `ŷ = (y^1, y^2, y^3) : Fin 3 → ℝ` extracted from a 4-vector
`y : EuclideanSpace ℝ (Fin 4)`. -/
def spatialVec (y : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℝ :=
  fun i ↦ y i.succ

/-- Definitional formula for `spatialVec`. -/
theorem spatialVec_def (y : EuclideanSpace ℝ (Fin 4)) :
    spatialVec y = fun i : Fin 3 ↦ y i.succ := by rfl

/-- Coordinate evaluation of `spatialVec`. -/
@[simp, grind =]
theorem spatialVec_apply (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    spatialVec y i = y i.succ := by rfl

/-- `spatialVec` maps `0` to `0`. -/
@[simp, grind =]
theorem spatialVec_zero : spatialVec 0 = 0 := by
  ext i; simp

/-- `spatialVec` is additive. -/
@[simp, grind =]
theorem spatialVec_add (y z : EuclideanSpace ℝ (Fin 4)) :
    spatialVec (y + z) = spatialVec y + spatialVec z := by
  ext i; simp

/-- `spatialVec` commutes with negation. -/
@[simp, grind =]
theorem spatialVec_neg (y : EuclideanSpace ℝ (Fin 4)) :
    spatialVec (-y) = -spatialVec y := by
  ext i; simp

/-- `spatialVec` commutes with subtraction. -/
@[simp, grind =]
theorem spatialVec_sub (y z : EuclideanSpace ℝ (Fin 4)) :
    spatialVec (y - z) = spatialVec y - spatialVec z := by
  ext i; simp

/-- Scaling `y` by `t : ℝ` scales `spatialVec y` by `t`. -/
@[simp, grind =]
theorem spatialVec_smul (t : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    spatialVec (t • y) = t • spatialVec y := by
  ext i; simp

/-- Bundled continuous linear map underlying `spatialVec`. -/
noncomputable def spatialVecCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 3 ↦ EuclideanSpace.proj (𝕜 := ℝ) i.succ

/-- Definitional formula for `spatialVecCLM`. -/
@[simp, grind =]
theorem spatialVecCLM_apply (y : EuclideanSpace ℝ (Fin 4)) :
    spatialVecCLM y = spatialVec y := by rfl

/-- `spatialVec` is continuous. -/
theorem continuous_spatialVec : Continuous spatialVec :=
  spatialVecCLM.continuous

/-- Every quadratic form on `Fin 3 → ℝ` is continuous. -/
theorem continuous_quadraticForm_fin3 (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    Continuous ϕ := by
  have hrep : (ϕ : (Fin 3 → ℝ) → ℝ) =
      fun v ↦ (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        v i * (v j * ϕ.polarBilin (Pi.single j 1) (Pi.single i 1)) := by
    ext v
    have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    have hpolar : ϕ.polarBilin v v = 2 * ϕ v := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self]
      ring
    have hexp : ϕ.polarBilin v v =
        ∑ i : Fin 3, ∑ j : Fin 3,
          v i * (v j * ϕ.polarBilin (Pi.single j 1) (Pi.single i 1)) := by
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
    linarith
  rw [hrep]
  fun_prop

/-- Elgendi's `(α, β)`-unicorn metric family (Eqs. (14)--(15)):
`F = (a β + √(α² - β²)) exp(a β / (a β + √(α² - β²)))` with `α = f(x^0) √((y^0)² + ϕ(ŷ))`
and `β = f(x^0) y^0`. -/
noncomputable def elgendiAlphaBetaMetric (a : ℝ) (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  let α := f (x 0) * Real.sqrt (y 0 ^ 2 + ϕ (spatialVec y))
  let β := f (x 0) * y 0
  let denom := a * β + Real.sqrt (α ^ 2 - β ^ 2)
  denom * Real.exp ((a * β) / denom)

/-- Definitional formula for `elgendiAlphaBetaMetric`. -/
theorem elgendiAlphaBetaMetric_def (a : ℝ) (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) :
    elgendiAlphaBetaMetric a f ϕ x y =
      let α := f (x 0) * Real.sqrt (y 0 ^ 2 + ϕ (spatialVec y))
      let β := f (x 0) * y 0
      let denom := a * β + Real.sqrt (α ^ 2 - β ^ 2)
      denom * Real.exp ((a * β) / denom) := by rfl

/-- Elgendi's unicorn metric after absorbing `a` into `x^0` (Eq. (17)):
`F(x, y) = f(x^0) (y^0 + √(ϕ(ŷ))) exp(y^0 / (y^0 + √(ϕ(ŷ))))`. -/
noncomputable def elgendiUnicornMetric (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  f (x 0) * (y 0 + Real.sqrt (ϕ (spatialVec y))) *
    Real.exp (y 0 / (y 0 + Real.sqrt (ϕ (spatialVec y))))

/-- Definitional formula for `elgendiUnicornMetric`. -/
theorem elgendiUnicornMetric_def (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) :
    elgendiUnicornMetric f ϕ x y =
      f (x 0) * (y 0 + Real.sqrt (ϕ (spatialVec y))) *
        Real.exp (y 0 / (y 0 + Real.sqrt (ϕ (spatialVec y)))) := by rfl

/-- At `a = 1`, `elgendiAlphaBetaMetric` reduces to `elgendiUnicornMetric` whenever `0 < f(x^0)`,
`0 ≤ ϕ(ŷ)`, and `y^0 + √(ϕ(ŷ)) ≠ 0` (Sec. 4.1, Eqs. (14)--(17)). -/
theorem elgendiAlphaBetaMetric_one_eq (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) (hf : 0 < f (x 0)) (hϕ : 0 ≤ ϕ (spatialVec y))
    (hden : y 0 + Real.sqrt (ϕ (spatialVec y)) ≠ 0) :
    elgendiAlphaBetaMetric 1 f ϕ x y = elgendiUnicornMetric f ϕ x y := by
  have hsum : 0 ≤ y 0 ^ 2 + ϕ (spatialVec y) := add_nonneg (sq_nonneg _) hϕ
  have hdiff :
      (f (x 0) * Real.sqrt (y 0 ^ 2 + ϕ (spatialVec y))) ^ 2 - (f (x 0) * y 0) ^ 2 =
        (f (x 0) * Real.sqrt (ϕ (spatialVec y))) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hsum, Real.sq_sqrt hϕ]
    ring
  have hsqrt :
      Real.sqrt ((f (x 0) * Real.sqrt (y 0 ^ 2 + ϕ (spatialVec y))) ^ 2 - (f (x 0) * y 0) ^ 2) =
        f (x 0) * Real.sqrt (ϕ (spatialVec y)) := by
    rw [hdiff, Real.sqrt_sq (mul_nonneg hf.le (Real.sqrt_nonneg _))]
  have hden' : f (x 0) * (y 0 + Real.sqrt (ϕ (spatialVec y))) ≠ 0 := mul_ne_zero hf.ne' hden
  have hfrac :
      f (x 0) * y 0 / (f (x 0) * (y 0 + Real.sqrt (ϕ (spatialVec y)))) =
        y 0 / (y 0 + Real.sqrt (ϕ (spatialVec y))) := by
    rw [div_eq_div_iff hden' hden]
    ring
  rw [elgendiAlphaBetaMetric_def, elgendiUnicornMetric_def]
  dsimp only
  rw [one_mul, hsqrt, ← mul_add, hfrac]

/-- Intermediate absolute-value extension of Elgendi's unicorn metric (Eq. (18)):
`F(x, y) = f(x^0) (y^0 + √|ϕ(ŷ)|) exp(y^0 / (y^0 + √|ϕ(ŷ)|))`, whose zero locus lies entirely
in `y^0 ≤ 0`. -/
noncomputable def absElgendiUnicornMetric (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  f (x 0) * (y 0 + Real.sqrt |ϕ (spatialVec y)|) *
    Real.exp (y 0 / (y 0 + Real.sqrt |ϕ (spatialVec y)|))

/-- Definitional formula for `absElgendiUnicornMetric`. -/
theorem absElgendiUnicornMetric_def (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) :
    absElgendiUnicornMetric f ϕ x y =
      f (x 0) * (y 0 + Real.sqrt |ϕ (spatialVec y)|) *
        Real.exp (y 0 / (y 0 + Real.sqrt |ϕ (spatialVec y)|)) := by rfl

/-- Off the singular locus `y^0 + √|ϕ(ŷ)| = 0`, `absElgendiUnicornMetric` (Eq. (18)) never
vanishes when `f(x^0) ≠ 0` (Sec. 4.2, lines 309--315). -/
theorem absElgendiUnicornMetric_ne_zero (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) (hf : f (x 0) ≠ 0)
    (hden : y 0 + Real.sqrt |ϕ (spatialVec y)| ≠ 0) :
    absElgendiUnicornMetric f ϕ x y ≠ 0 := by
  rw [absElgendiUnicornMetric_def]
  exact mul_ne_zero (mul_ne_zero hf hden) (Real.exp_ne_zero _)

/-- Algebraic characterization of the singular denominator `y^0 + √|ϕ(ŷ)| = 0` of Eq. (18):
`y^0 + √|ϕ(ŷ)| = 0 ↔ y^0 = -√|ϕ(ŷ)|` (Sec. 4.2, line 315). -/
theorem absElgendiDenom_eq_zero_iff (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    y 0 + Real.sqrt |ϕ (spatialVec y)| = 0 ↔ y 0 = -Real.sqrt |ϕ (spatialVec y)| :=
  add_eq_zero_iff_eq_neg

/-- Any vector on the singular denominator locus `y^0 + √|ϕ(ŷ)| = 0` satisfies `y^0 ≤ 0`
(Sec. 4.2, line 315). -/
theorem coord_zero_nonpos_of_absElgendiDenom_eq_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    {y : EuclideanSpace ℝ (Fin 4)} (hden : y 0 + Real.sqrt |ϕ (spatialVec y)| = 0) :
    y 0 ≤ 0 := by
  have hsqrt : 0 ≤ Real.sqrt |ϕ (spatialVec y)| := Real.sqrt_nonneg _
  linarith

/-- Any vector with `ϕ(ŷ) ≠ 0` on the singular denominator locus `y^0 + √|ϕ(ŷ)| = 0` satisfies
strict inequality `y^0 < 0` (Sec. 4.2, line 315). -/
theorem coord_zero_neg_of_absElgendiDenom_eq_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    {y : EuclideanSpace ℝ (Fin 4)} (hden : y 0 + Real.sqrt |ϕ (spatialVec y)| = 0)
    (hϕ : ϕ (spatialVec y) ≠ 0) :
    y 0 < 0 := by
  have hsqrt : 0 < Real.sqrt |ϕ (spatialVec y)| := Real.sqrt_pos.mpr (abs_pos.mpr hϕ)
  linarith

private lemma continuous_absElgendiDenom (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    Continuous (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0 + Real.sqrt |ϕ (spatialVec y)|) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.add
    (Real.continuous_sqrt.comp
      (continuous_abs.comp ((continuous_quadraticForm_fin3 ϕ).comp continuous_spatialVec)))

/-- Approaching any singular vector `y₀` (`y₀^0 + √|ϕ(ŷ₀)| = 0`) from the positive-denominator
side `{y | 0 < y^0 + √|ϕ(ŷ)|}`, `absElgendiUnicornMetric f ϕ x` tends to `0` (Sec. 4.2,
lines 315 & 336). -/
theorem tendsto_absElgendiUnicornMetric_zero_of_denom_pos (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y₀ : EuclideanSpace ℝ (Fin 4)} (hy₀ : y₀ 0 + Real.sqrt |ϕ (spatialVec y₀)| = 0) :
    Tendsto (absElgendiUnicornMetric f ϕ x)
      (𝓝[{y | 0 < y 0 + Real.sqrt |ϕ (spatialVec y)|}] y₀) (𝓝 0) := by
  have hbound :
      Tendsto (fun y : EuclideanSpace ℝ (Fin 4) ↦
          |f (x 0)| * (y 0 + Real.sqrt |ϕ (spatialVec y)|) * Real.exp 1)
        (𝓝[{y | 0 < y 0 + Real.sqrt |ϕ (spatialVec y)|}] y₀) (𝓝 0) := by
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 4) ↦
        |f (x 0)| * (y 0 + Real.sqrt |ϕ (spatialVec y)|) * Real.exp 1) :=
      (continuous_const.mul (continuous_absElgendiDenom ϕ)).mul continuous_const
    have hval : |f (x 0)| * (y₀ 0 + Real.sqrt |ϕ (spatialVec y₀)|) * Real.exp 1 = 0 := by
      simp only [hy₀, mul_zero, zero_mul]
    exact hval ▸ tendsto_nhdsWithin_of_tendsto_nhds hc.continuousAt
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y 0 + Real.sqrt |ϕ (spatialVec y)|)
  rw [Real.norm_eq_abs, absElgendiUnicornMetric_def, abs_mul, abs_mul, abs_of_pos hy,
    abs_of_pos (Real.exp_pos _)]
  have hdiv : y 0 / (y 0 + Real.sqrt |ϕ (spatialVec y)|) ≤ 1 :=
    (div_le_one hy).mpr (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hexp : Real.exp (y 0 / (y 0 + Real.sqrt |ϕ (spatialVec y)|)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr hdiv
  exact mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg _) hy.le)

/-- Approaching a singular vector `y₀` (`y₀^0 + √|ϕ(ŷ₀)| = 0`) with `ϕ(ŷ₀) ≠ 0` and
`f(x^0) ≠ 0` from the negative-denominator side `{y | y^0 + √|ϕ(ŷ)| < 0}`,
`|absElgendiUnicornMetric f ϕ x|` diverges to `+∞` (Sec. 4.2, lines 315 & 336). -/
theorem tendsto_abs_absElgendiUnicornMetric_atTop_of_denom_neg (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y₀ : EuclideanSpace ℝ (Fin 4)} (hy₀ : y₀ 0 + Real.sqrt |ϕ (spatialVec y₀)| = 0)
    (hϕ : ϕ (spatialVec y₀) ≠ 0) (hf : f (x 0) ≠ 0) :
    Tendsto (fun y ↦ |absElgendiUnicornMetric f ϕ x y|)
      (𝓝[{y | y 0 + Real.sqrt |ϕ (spatialVec y)| < 0}] y₀) atTop := by
  set S : Set (EuclideanSpace ℝ (Fin 4)) := {y | y 0 + Real.sqrt |ϕ (spatialVec y)| < 0}
  have hy₀_neg : y₀ 0 < 0 := coord_zero_neg_of_absElgendiDenom_eq_zero ϕ hy₀ hϕ
  have hy₀_pos : 0 < -y₀ 0 := neg_pos.mpr hy₀_neg
  have hhalf : 0 < (-y₀ 0) / 2 := half_pos hy₀_pos
  have hc_neg0 : Continuous (fun y : EuclideanSpace ℝ (Fin 4) ↦ -y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.neg
  have hev_neg0 : ∀ᶠ y in 𝓝[S] y₀, (-y₀ 0) / 2 < -y 0 :=
    (tendsto_nhdsWithin_of_tendsto_nhds hc_neg0.continuousAt).eventually
      (lt_mem_nhds (half_lt_self hy₀_pos))
  have hquot :
      Tendsto (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0 / (y 0 + Real.sqrt |ϕ (spatialVec y)|))
        (𝓝[S] y₀) atTop := by
    rw [tendsto_atTop]
    intro B
    let M : ℝ := max B 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hδ_pos : 0 < ((-y₀ 0) / 2) / M := div_pos hhalf hM_pos
    have hev_D :
        ∀ᶠ y in 𝓝[S] y₀, -(y 0 + Real.sqrt |ϕ (spatialVec y)|) < ((-y₀ 0) / 2) / M := by
      have h0 : -(y₀ 0 + Real.sqrt |ϕ (spatialVec y₀)|) < ((-y₀ 0) / 2) / M := by
        rw [hy₀, neg_zero]; exact hδ_pos
      exact (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_absElgendiDenom ϕ).neg.continuousAt).eventually (gt_mem_nhds h0)
    filter_upwards [self_mem_nhdsWithin, hev_neg0, hev_D] with y
      (hyD : y 0 + Real.sqrt |ϕ (spatialVec y)| < 0) hyA hyD_lt
    have hnegD : 0 < -(y 0 + Real.sqrt |ϕ (spatialVec y)|) := neg_pos.mpr hyD
    have hmul : M * -(y 0 + Real.sqrt |ϕ (spatialVec y)|) < -y 0 := by
      have h1 : M * -(y 0 + Real.sqrt |ϕ (spatialVec y)|) < (-y₀ 0) / 2 := by
        calc M * -(y 0 + Real.sqrt |ϕ (spatialVec y)|)
            < M * (((-y₀ 0) / 2) / M) := mul_lt_mul_of_pos_left hyD_lt hM_pos
          _ = (-y₀ 0) / 2 := mul_div_cancel₀ _ hM_pos.ne'
      exact h1.trans hyA
    have hdiv : M ≤ (-y 0) / -(y 0 + Real.sqrt |ϕ (spatialVec y)|) :=
      (le_div_iff₀ hnegD).mpr hmul.le
    rw [neg_div_neg_eq] at hdiv
    exact (le_max_left B 1).trans hdiv
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp t / t) atTop atTop := by
    simpa only [pow_one] using Real.tendsto_exp_div_pow_atTop 1
  have hcomp :
      Tendsto
        (fun y : EuclideanSpace ℝ (Fin 4) ↦
          Real.exp (y 0 / (y 0 + Real.sqrt |ϕ (spatialVec y)|)) /
            (y 0 / (y 0 + Real.sqrt |ϕ (spatialVec y)|)))
        (𝓝[S] y₀) atTop :=
    hexp1.comp hquot
  rw [tendsto_atTop] at hcomp ⊢
  intro B
  have hf_abs : 0 < |f (x 0)| := abs_pos.mpr hf
  let c : ℝ := |f (x 0)| * ((-y₀ 0) / 2)
  have hc_pos : 0 < c := mul_pos hf_abs hhalf
  filter_upwards [self_mem_nhdsWithin, hev_neg0, hcomp (max B 0 / c)] with y
    (hyD : y 0 + Real.sqrt |ϕ (spatialVec y)| < 0) hyA hyE
  have hy0_pos : 0 < -y 0 := hhalf.trans hyA
  have hrewrite :
      |absElgendiUnicornMetric f ϕ x y| =
        |f (x 0)| * (-y 0) *
          (Real.exp (y 0 / (y 0 + Real.sqrt |ϕ (spatialVec y)|)) /
            (y 0 / (y 0 + Real.sqrt |ϕ (spatialVec y)|))) := by
    rw [absElgendiUnicornMetric_def, abs_mul, abs_mul, abs_of_neg hyD, abs_of_pos (Real.exp_pos _)]
    have hD_ne : y 0 + Real.sqrt |ϕ (spatialVec y)| ≠ 0 := hyD.ne
    have hy0_ne : y 0 ≠ 0 := (neg_pos.mp hy0_pos).ne
    field_simp
  rw [hrewrite]
  have hE_nonneg : 0 ≤ max B 0 / c := div_nonneg (le_max_right B 0) hc_pos.le
  calc B ≤ max B 0 := le_max_left B 0
    _ = c * (max B 0 / c) := (mul_div_cancel₀ _ hc_pos.ne').symm
    _ ≤ (|f (x 0)| * (-y 0)) *
          (Real.exp (y 0 / (y 0 + Real.sqrt |ϕ (spatialVec y)|)) /
            (y 0 / (y 0 + Real.sqrt |ϕ (spatialVec y)|))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hyA.le hf_abs.le) hyE hE_nonneg
          (mul_nonneg hf_abs.le hy0_pos.le)

/-- `absElgendiUnicornMetric f ϕ x` (Eq. (18)) has no punctured limit at any singular vector
`y₀` (`y₀^0 + √|ϕ(ŷ₀)| = 0`) with `ϕ(ŷ₀) ≠ 0` and `f(x^0) ≠ 0` (Sec. 4.2, lines 315 & 336). -/
theorem not_tendsto_absElgendiUnicornMetric_of_denom_eq_zero (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y₀ : EuclideanSpace ℝ (Fin 4)} (hy₀ : y₀ 0 + Real.sqrt |ϕ (spatialVec y₀)| = 0)
    (hϕ : ϕ (spatialVec y₀) ≠ 0) (hf : f (x 0) ≠ 0) :
    ¬∃ L : ℝ, Tendsto (absElgendiUnicornMetric f ϕ x)
      (𝓝[{y | y 0 + Real.sqrt |ϕ (spatialVec y)| ≠ 0}] y₀) (𝓝 L) := by
  rintro ⟨L, hL⟩
  set S_neg : Set (EuclideanSpace ℝ (Fin 4)) := {y | y 0 + Real.sqrt |ϕ (spatialVec y)| < 0}
  set S_ne : Set (EuclideanSpace ℝ (Fin 4)) := {y | y 0 + Real.sqrt |ϕ (spatialVec y)| ≠ 0}
  let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ y₀ - t • EuclideanSpace.single 0 1
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = y₀ := by simp [γ]
  have hγ_mem : ∀ t : ℝ, 0 < t → γ t ∈ S_neg := by
    intro t ht
    have hsp : spatialVec (γ t) = spatialVec y₀ := by ext i; simp [γ]
    have hcoord : (γ t) 0 = y₀ 0 - t := by simp [γ]
    change (γ t) 0 + Real.sqrt |ϕ (spatialVec (γ t))| < 0
    rw [hcoord, hsp]
    linarith
  have hcl : y₀ ∈ closure S_neg := by
    refine mem_closure_of_tendsto (f := γ) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · rw [← hγ0]
      exact tendsto_nhdsWithin_of_tendsto_nhds hγ_cont.continuousAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hγ_mem t ht
  have hneBot : (𝓝[S_neg] y₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hsub : S_neg ⊆ S_ne := fun _ hy ↦ ne_of_lt hy
  have hL_neg : Tendsto (absElgendiUnicornMetric f ϕ x) (𝓝[S_neg] y₀) (𝓝 L) :=
    hL.mono_left (nhdsWithin_mono y₀ hsub)
  have hL_abs : Tendsto (fun y ↦ |absElgendiUnicornMetric f ϕ x y|) (𝓝[S_neg] y₀) (𝓝 |L|) :=
    continuous_abs.continuousAt.tendsto.comp hL_neg
  have hev_lt : ∀ᶠ y in 𝓝[S_neg] y₀, |absElgendiUnicornMetric f ϕ x y| < |L| + 1 :=
    hL_abs.eventually (gt_mem_nhds (lt_add_one |L|))
  have htend_top : Tendsto (fun y ↦ |absElgendiUnicornMetric f ϕ x y|) (𝓝[S_neg] y₀) atTop :=
    tendsto_abs_absElgendiUnicornMetric_atTop_of_denom_neg f ϕ x hy₀ hϕ hf
  have hev_ge : ∀ᶠ y in 𝓝[S_neg] y₀, |L| + 1 ≤ |absElgendiUnicornMetric f ϕ x y| :=
    (tendsto_atTop.mp htend_top) (|L| + 1)
  obtain ⟨y, hy_lt, hy_ge⟩ := (hev_lt.and hev_ge).exists
  linarith

/-- Characteristic denominator `|y^0| + sgn(ϕ(ŷ)) √|ϕ(ŷ)|` appearing in the modified unicorn
metric (Eqs. (19)--(20)). -/
noncomputable def unicornDenom (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  |y 0| + Real.sign (ϕ (spatialVec y)) * Real.sqrt |ϕ (spatialVec y)|

/-- Definitional formula for `unicornDenom`. -/
theorem unicornDenom_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (y : EuclideanSpace ℝ (Fin 4)) :
    unicornDenom ϕ y = |y 0| + Real.sign (ϕ (spatialVec y)) * Real.sqrt |ϕ (spatialVec y)| := by
  rfl

/-- `unicornDenom ϕ` vanishes at `0`. -/
@[simp, grind =]
theorem unicornDenom_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    unicornDenom ϕ 0 = 0 := by
  simp [unicornDenom_def]

/-- `unicornDenom ϕ` is invariant under `y ↦ -y`. -/
@[simp, grind =]
theorem unicornDenom_neg (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (y : EuclideanSpace ℝ (Fin 4)) :
    unicornDenom ϕ (-y) = unicornDenom ϕ y := by
  have hϕ : ϕ (spatialVec (-y)) = ϕ (spatialVec y) := by
    rw [spatialVec_neg, QuadraticMap.map_neg]
  rw [unicornDenom_def, unicornDenom_def, hϕ]
  simp

/-- Positive `1`-homogeneity of `unicornDenom ϕ` for `0 < t`. -/
theorem unicornDenom_smul_pos (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) {t : ℝ} (ht : 0 < t) :
    unicornDenom ϕ (t • y) = t * unicornDenom ϕ y := by
  have hϕ : ϕ (spatialVec (t • y)) = t ^ 2 * ϕ (spatialVec y) := by
    rw [spatialVec_smul, QuadraticMap.map_smul, smul_eq_mul]
    ring
  have hsgn : Real.sign (ϕ (spatialVec (t • y))) = Real.sign (ϕ (spatialVec y)) := by
    rw [hϕ]
    rcases lt_trichotomy (ϕ (spatialVec y)) 0 with hneg | hzero | hpos
    · have h1 : t ^ 2 * ϕ (spatialVec y) < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos ht) hneg
      rw [Real.sign_of_neg h1, Real.sign_of_neg hneg]
    · simp [hzero]
    · have h1 : 0 < t ^ 2 * ϕ (spatialVec y) := mul_pos (sq_pos_of_pos ht) hpos
      rw [Real.sign_of_pos h1, Real.sign_of_pos hpos]
  have hsqrt : Real.sqrt |ϕ (spatialVec (t • y))| = t * Real.sqrt |ϕ (spatialVec y)| := by
    rw [hϕ, abs_mul, abs_of_pos (sq_pos_of_pos ht), Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq ht.le]
  simp only [unicornDenom_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos ht, hsgn, hsqrt]
  ring

private lemma continuous_sign_mul_sqrt_abs :
    Continuous (fun u : ℝ ↦ Real.sign u * Real.sqrt |u|) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rcases lt_trichotomy u₀ 0 with hneg | rfl | hpos
  · have heq : (fun u : ℝ ↦ Real.sign u * Real.sqrt |u|) =ᶠ[𝓝 u₀]
        fun u ↦ -Real.sqrt |u| := by
      filter_upwards [gt_mem_nhds hneg] with u hu
      rw [Real.sign_of_neg hu, neg_one_mul]
    exact ContinuousAt.congr
      ((Real.continuous_sqrt.comp continuous_abs).neg.continuousAt) heq.symm
  · rw [ContinuousAt, Real.sign_zero, zero_mul, Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < ε ^ 2 := sq_pos_of_pos hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with u hu
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    have hsign_le : |Real.sign u| ≤ 1 := by
      rcases lt_trichotomy u 0 with h1 | rfl | h2
      · simp [Real.sign_of_neg h1]
      · simp
      · simp [Real.sign_of_pos h2]
    have hsqrt_lt : Real.sqrt |u| < ε := by
      calc Real.sqrt |u| < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg u) hu
        _ = ε := Real.sqrt_sq hε.le
    calc |Real.sign u| * Real.sqrt |u| ≤ 1 * Real.sqrt |u| :=
          mul_le_mul_of_nonneg_right hsign_le (Real.sqrt_nonneg _)
      _ = Real.sqrt |u| := one_mul _
      _ < ε := hsqrt_lt
  · have heq : (fun u : ℝ ↦ Real.sign u * Real.sqrt |u|) =ᶠ[𝓝 u₀]
        fun u ↦ Real.sqrt |u| := by
      filter_upwards [lt_mem_nhds hpos] with u hu
      rw [Real.sign_of_pos hu, one_mul]
    exact ContinuousAt.congr
      ((Real.continuous_sqrt.comp continuous_abs).continuousAt) heq.symm

/-- `unicornDenom ϕ` is continuous on all of `EuclideanSpace ℝ (Fin 4)`. -/
theorem continuous_unicornDenom (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    Continuous (unicornDenom ϕ) := by
  unfold unicornDenom
  exact (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add
    (continuous_sign_mul_sqrt_abs.comp
      ((continuous_quadraticForm_fin3 ϕ).comp continuous_spatialVec))

/-- Regular branch `F_0(x, y)` of the modified unicorn metric (Eq. (19)):
`F_0(x, y) = f(x^0) (|y^0| + sgn(ϕ(ŷ)) √|ϕ(ŷ)|) exp(|y^0| / (|y^0| + sgn(ϕ(ŷ)) √|ϕ(ŷ)|))`. -/
noncomputable def modifiedUnicornPreMetric (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  f (x 0) * unicornDenom ϕ y * Real.exp (|y 0| / unicornDenom ϕ y)

/-- Definitional formula for `modifiedUnicornPreMetric`. -/
theorem modifiedUnicornPreMetric_def (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) :
    modifiedUnicornPreMetric f ϕ x y =
      f (x 0) * unicornDenom ϕ y * Real.exp (|y 0| / unicornDenom ϕ y) := by rfl

/-- Modified unicorn metric `F(x, y)` (Eq. (20)), extended by `0` on the light cone
`|y^0| + sgn(ϕ(ŷ)) √|ϕ(ŷ)| = 0`. -/
noncomputable def modifiedUnicornMetric (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  if unicornDenom ϕ y = 0 then 0 else modifiedUnicornPreMetric f ϕ x y

/-- Definitional formula for `modifiedUnicornMetric`. -/
theorem modifiedUnicornMetric_def (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) :
    modifiedUnicornMetric f ϕ x y =
      if unicornDenom ϕ y = 0 then 0 else modifiedUnicornPreMetric f ϕ x y := by rfl

/-- Evaluation of `modifiedUnicornMetric` when `unicornDenom ϕ y = 0`. -/
@[simp, grind =]
theorem modifiedUnicornMetric_of_denom_eq_zero (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) (h : unicornDenom ϕ y = 0) :
    modifiedUnicornMetric f ϕ x y = 0 := by
  simp [modifiedUnicornMetric_def, h]

/-- Evaluation of `modifiedUnicornMetric` off the light cone (`unicornDenom ϕ y ≠ 0`). -/
@[simp, grind =]
theorem modifiedUnicornMetric_of_denom_ne_zero (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) (h : unicornDenom ϕ y ≠ 0) :
    modifiedUnicornMetric f ϕ x y = modifiedUnicornPreMetric f ϕ x y := by
  simp [modifiedUnicornMetric_def, h]

/-- `modifiedUnicornMetric` vanishes at zero velocity `y = 0`. -/
theorem modifiedUnicornMetric_zero (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin 4)) :
    modifiedUnicornMetric f ϕ x 0 = 0 := by
  simp

/-- Exact vacuum unicorn solution family (Eq. (39)) with scale factor `f(x^0) = c₁ exp(c₂ x^0)`. -/
noncomputable def vacuumUnicornMetric (c₁ c₂ : ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  modifiedUnicornMetric (fun t ↦ c₁ * Real.exp (c₂ * t)) ϕ x y

/-- Definitional formula for `vacuumUnicornMetric`. -/
theorem vacuumUnicornMetric_def (c₁ c₂ : ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) :
    vacuumUnicornMetric c₁ c₂ ϕ x y =
      modifiedUnicornMetric (fun t ↦ c₁ * Real.exp (c₂ * t)) ϕ x y := by rfl

/-- Fiber regularity domain `{y ∈ ℝ⁴ | y^0 ≠ 0 ∧ ϕ(ŷ) ≠ 0 ∧ unicornDenom ϕ y ≠ 0}` on which
`modifiedUnicornMetric f ϕ x` is smooth (`y`-local Finsler domain, Sec. 2 & Sec. 4.2.2). -/
def unicornSmoothDomain (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {y | y 0 ≠ 0 ∧ ϕ (spatialVec y) ≠ 0 ∧ unicornDenom ϕ y ≠ 0}

/-- Definitional formula for `unicornSmoothDomain`. -/
theorem unicornSmoothDomain_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    unicornSmoothDomain ϕ = {y | y 0 ≠ 0 ∧ ϕ (spatialVec y) ≠ 0 ∧ unicornDenom ϕ y ≠ 0} := by rfl

/-- Membership characterization of `unicornSmoothDomain`. -/
@[simp, grind =]
theorem mem_unicornSmoothDomain_iff {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} :
    y ∈ unicornSmoothDomain ϕ ↔ y 0 ≠ 0 ∧ ϕ (spatialVec y) ≠ 0 ∧ unicornDenom ϕ y ≠ 0 := by rfl

/-- `unicornSmoothDomain ϕ` is an open subset of `EuclideanSpace ℝ (Fin 4)`. -/
theorem isOpen_unicornSmoothDomain (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    IsOpen (unicornSmoothDomain ϕ) := by
  have h1 : IsOpen {y : EuclideanSpace ℝ (Fin 4) | y 0 ≠ 0} :=
    isOpen_compl_singleton.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have h2 : IsOpen {y : EuclideanSpace ℝ (Fin 4) | ϕ (spatialVec y) ≠ 0} :=
    isOpen_compl_singleton.preimage
      ((continuous_quadraticForm_fin3 ϕ).comp continuous_spatialVec)
  have h3 : IsOpen {y : EuclideanSpace ℝ (Fin 4) | unicornDenom ϕ y ≠ 0} :=
    isOpen_compl_singleton.preimage (continuous_unicornDenom ϕ)
  exact h1.inter (h2.inter h3)

/-- `unicornSmoothDomain ϕ` is a positive cone (`t • y ∈ unicornSmoothDomain ϕ` for `0 < t`). -/
theorem isPosCone_unicornSmoothDomain (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    LorentzFinsler.IsPosCone (unicornSmoothDomain ϕ) := by
  intro y hy t ht
  rw [mem_unicornSmoothDomain_iff] at hy ⊢
  rcases hy with ⟨hy0, hϕy, hden⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [ht.ne', hy0]
  · rw [spatialVec_smul, QuadraticMap.map_smul, smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero ht.ne' ht.ne') hϕy
  · rw [unicornDenom_smul_pos ϕ y ht]
    exact mul_ne_zero ht.ne' hden

/-- On a neighborhood of any `(x, y)` with `unicornDenom ϕ y ≠ 0`, `modifiedUnicornMetric f ϕ`
coincides with `modifiedUnicornPreMetric f ϕ`. -/
theorem modifiedUnicornMetric_eventuallyEq_preMetric (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hden : unicornDenom ϕ y ≠ 0) :
    (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      modifiedUnicornMetric f ϕ p.1 p.2) =ᶠ[𝓝 (x, y)]
    (fun p ↦ modifiedUnicornPreMetric f ϕ p.1 p.2) := by
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
      unicornDenom ϕ p.2 ≠ 0} :=
    isOpen_compl_singleton.preimage ((continuous_unicornDenom ϕ).comp continuous_snd)
  filter_upwards [hopen.mem_nhds hden] with p hp
  exact modifiedUnicornMetric_of_denom_ne_zero f ϕ p.1 p.2 hp

/-- Positive `1`-homogeneity of `modifiedUnicornMetric f ϕ x` in velocity `y` (Eq. (1)). -/
theorem isPosHomogeneousOn_modifiedUnicornMetric (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin 4)) (C : Set (EuclideanSpace ℝ (Fin 4))) :
    LorentzFinsler.IsPosHomogeneousOn 1 C (modifiedUnicornMetric f ϕ x) := by
  intro y _ t ht
  rw [Real.rpow_one, smul_eq_mul]
  have hden := unicornDenom_smul_pos ϕ y ht
  by_cases h0 : unicornDenom ϕ y = 0
  · have h0t : unicornDenom ϕ (t • y) = 0 := by rw [hden, h0, mul_zero]
    simp [h0, h0t]
  · have h0t : unicornDenom ϕ (t • y) ≠ 0 := by rw [hden]; exact mul_ne_zero ht.ne' h0
    simp only [modifiedUnicornMetric_of_denom_ne_zero _ _ _ _ h0,
      modifiedUnicornMetric_of_denom_ne_zero _ _ _ _ h0t,
      modifiedUnicornPreMetric_def, hden, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      abs_mul, abs_of_pos ht]
    have hfrac : t * |y 0| / (t * unicornDenom ϕ y) = |y 0| / unicornDenom ϕ y :=
      mul_div_mul_left _ _ ht.ne'
    rw [hfrac]
    ring

end UnicornMetrics

end Papers.arxiv_2306_00722
