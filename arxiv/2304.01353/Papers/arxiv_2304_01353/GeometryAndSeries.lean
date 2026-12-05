module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Błaszczyk, Anna Petiurenko, "Euler's
   Series for Sine and Cosine. An Interpretation in Nonstandard Analysis", arXiv:2304.01353
   (v1), https://arxiv.org/abs/2304.01353. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Nat.Choose.Central

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Euclidean Circle Geometry, Inverse Sine Series, and Euler's Complex Identities

This module formalizes Sections 2 and 3 (and the opening complex exponential identities of
Section 4) of Piotr Błaszczyk and Anna Petiurenko, *"Euler's Series for Sine and Cosine. An
Interpretation in Nonstandard Analysis"* (`arXiv:2304.01353v1`). Specifically, it covers:

1. **Ptolemy's chord geometry** (Section 2.1, Figure 1): parameterization of points on a circle of
   radius `R`, the chord-length identity `2 * R * Real.sin (θ / 2)`, and the *Almagest* chord
   proportion on a circle of diameter `120`.
2. **Newton's semicircle, tangent similarity, and series expansions** (Section 2.2, Figures 2–3,
   eq. `Narc`): coordinate geometry of the semicircle on diameter `[0, 1]`, the tangent-axis
   intercept `T` and explicit triangle similarity proportions `BK : HD :: BT : DT :: BD : DC`,
   orthogonality of the radius and tangent, the moment ratio `HD / BK = 1 / (2 * √(x - x ^ 2))`,
   the binomial series for `1 / √(1 - x)` and `1 / (2 * √(x - x ^ 2))`, Newton's semicircle
   arc-length series for `Real.arcsin (√x)` and inverse sine series for `Real.arcsin x`, and the
   power series expansions for `Real.sin z` and `Real.cos z`.
3. **Euler's unit circle and complex trigonometric identities** (Section 3, Section 4 opening, and
   Summary, Figure 4, eqs. `E1`–`E5`): unit circle parameterization and tangent collinearity, the
   Pythagorean identity and its complex factorization, angle-addition product identities, de
   Moivre's formulas for natural and integer exponents, complex-exponential averages for cosine
   and sine, Euler's exponential identities `exp (I * z) = cos z + I * sin z` and
   `exp (-I * z) = cos z - I * sin z`, and a counterexample refuting the plus-sign misprint in
   the Summary sine identity.

## Main declarations

- `Papers.arxiv_2304_01353.ptolemyPoint`, `Papers.arxiv_2304_01353.ptolemyPoint_apply_zero`,
  `Papers.arxiv_2304_01353.ptolemyPoint_apply_one`: circle parameterization for Ptolemy's chord
  construction and its coordinate projections.
- `Papers.arxiv_2304_01353.ptolemy_chord_length`: chord length formula
  `‖ptolemyPoint R θ - ptolemyPoint R 0‖ = 2 * R * Real.sin (θ / 2)`.
- `Papers.arxiv_2304_01353.ptolemy_almagest_chord_proportion`: *Almagest* chord-to-diameter
  ratio on a circle of radius `60`.
- `Papers.arxiv_2304_01353.newtonCenter`, `Papers.arxiv_2304_01353.newtonCenter_apply_zero`,
  `Papers.arxiv_2304_01353.newtonCenter_apply_one`, `Papers.arxiv_2304_01353.newtonBase`,
  `Papers.arxiv_2304_01353.newtonBase_apply_zero`,
  `Papers.arxiv_2304_01353.newtonBase_apply_one`, `Papers.arxiv_2304_01353.newtonArcPoint`,
  `Papers.arxiv_2304_01353.newtonArcPoint_apply_zero`,
  `Papers.arxiv_2304_01353.newtonArcPoint_apply_one`,
  `Papers.arxiv_2304_01353.newtonTangentPoint`,
  `Papers.arxiv_2304_01353.newtonTangentPoint_apply_zero`,
  `Papers.arxiv_2304_01353.newtonTangentPoint_apply_one`,
  `Papers.arxiv_2304_01353.newtonProjX`, `Papers.arxiv_2304_01353.newtonProjX_apply_zero`,
  `Papers.arxiv_2304_01353.newtonProjX_apply_one`, `Papers.arxiv_2304_01353.newtonProjY`,
  `Papers.arxiv_2304_01353.newtonProjY_apply_zero`,
  `Papers.arxiv_2304_01353.newtonProjY_apply_one`,
  `Papers.arxiv_2304_01353.newtonTangentIntercept`,
  `Papers.arxiv_2304_01353.newtonTangentIntercept_apply_zero`,
  `Papers.arxiv_2304_01353.newtonTangentIntercept_apply_one`: points and coordinate projections
  of Newton's semicircle and tangent diagram, including the tangent-axis intercept `T`.
- `Papers.arxiv_2304_01353.newtonArcPoint_on_semicircle`: semicircle radius `1 / 2` and
  ordinate length `√(x - x ^ 2)`.
- `Papers.arxiv_2304_01353.newtonTangentPoint_orthogonal`: orthogonality of the radius `CD`
  and tangent segment `DH`.
- `Papers.arxiv_2304_01353.newton_moment_ratio`: tangent similarity moment ratio
  `‖HD‖ / ‖BK‖ = 1 / (2 * √(x - x ^ 2))`.
- `Papers.arxiv_2304_01353.newton_rightTriangle_HDG`: right-triangle orthogonality `∠HGD = 90°`,
  leg equality `‖HG‖ = ‖BK‖`, and moment ratio `‖HD‖ / ‖HG‖ = 1 / (2 * √(x - x ^ 2))`.
- `Papers.arxiv_2304_01353.newtonTangentIntercept_orthogonal`: orthogonality of the radius `CD`
  and tangent segment `TD`.
- `Papers.arxiv_2304_01353.newton_triangle_similarity_proportions`: explicit triangle
  similarity proportions `BK : HD :: BT : DT` and `BT : DT :: BD : DC`.
- `Papers.arxiv_2304_01353.newton_three_triangle_similarity`: three-triangle similarity
  proportions `△HDG ∼ △TDB ∼ △CDB`.
- `Papers.arxiv_2304_01353.newton_inv_sqrt_one_sub_hasSum`: binomial power series for
  `1 / √(1 - x)` on `|x| < 1`.
- `Papers.arxiv_2304_01353.newton_moment_series`: Newton's series expansion for
  `1 / (2 * √(x - x ^ 2))` on `0 < x < 1`.
- `Papers.arxiv_2304_01353.newton_moment_coeff_initial`: verification of the first six
  coefficients `1 / 2`, `1 / 4`, `3 / 16`, `5 / 32`, `35 / 256`, and `63 / 512` in
  `newton_moment_series`.
- `Papers.arxiv_2304_01353.newton_moment_omitted_term_ne`: proof that omitting the `k = 4` term
  `(35 / 256) * x ^ 4 / √x` from `newton_moment_series` strictly changes the sum on `0 < x < 1`.
- `Papers.arxiv_2304_01353.newton_arcsin_hasSum`: Newton's inverse sine series for
  `Real.arcsin x` on `|x| < 1` (eq. `Narc`).
- `Papers.arxiv_2304_01353.newton_arcsin_coeff_initial`: verification of the initial
  coefficients `1`, `1 / 6`, `3 / 40`, and `5 / 112` in Newton's inverse sine series.
- `Papers.arxiv_2304_01353.newton_arc_length_hasSum`: Newton's semicircle arc-length series for
  `Real.arcsin (√x)` on `0 ≤ x < 1`.
- `Papers.arxiv_2304_01353.newton_arc_length_coeff_initial`: verification of all six displayed
  initial coefficients `1`, `1 / 6`, `3 / 40`, `5 / 112`, `35 / 1152`, and `63 / 2816` in Newton's
  semicircle arc-length series.
- `Papers.arxiv_2304_01353.newton_sin_hasSum`, `Papers.arxiv_2304_01353.newton_cos_hasSum`:
  infinite series expansions for `Real.sin z` and `Real.cos z`.
- `Papers.arxiv_2304_01353.newton_sin_coeff_initial`,
  `Papers.arxiv_2304_01353.newton_cos_coeff_initial`: initial four coefficients of the sine and
  cosine power series.
- `Papers.arxiv_2304_01353.newton_arcsin_sin_inversion`: inverse cancellation identities between
  `Real.sin` and `Real.arcsin`.
- `Papers.arxiv_2304_01353.unitCirclePoint`,
  `Papers.arxiv_2304_01353.unitCirclePoint_apply_zero`,
  `Papers.arxiv_2304_01353.unitCirclePoint_apply_one`,
  `Papers.arxiv_2304_01353.unitCircleCosProj`,
  `Papers.arxiv_2304_01353.unitCircleCosProj_apply_zero`,
  `Papers.arxiv_2304_01353.unitCircleCosProj_apply_one`,
  `Papers.arxiv_2304_01353.unitCircleBase`, `Papers.arxiv_2304_01353.unitCircleBase_apply_zero`,
  `Papers.arxiv_2304_01353.unitCircleBase_apply_one`,
  `Papers.arxiv_2304_01353.unitCircleTanPoint`,
  `Papers.arxiv_2304_01353.unitCircleTanPoint_apply_zero`,
  `Papers.arxiv_2304_01353.unitCircleTanPoint_apply_one`: points and coordinate projections on
  Euler's unit circle diagram.
- `Papers.arxiv_2304_01353.euler_unitCircle_standard_identities`: tabulated quadrantal values,
  `[-1, 1]` bounds, cofunction shifts, and quotient definitions of `Real.tan` and `Real.cot`.
- `Papers.arxiv_2304_01353.unitCircle_pythagorean`: Pythagorean identity
  `sin z ^ 2 + cos z ^ 2 = 1` and unit norm of `unitCirclePoint z` (eq. `E1`).
- `Papers.arxiv_2304_01353.unitCircle_tangent_collinear`: collinearity of the tangent point with
  the unit circle point and tangent segment length `|Real.tan z|`.
- `Papers.arxiv_2304_01353.complex_pythagorean_factor`: complex factorization of the Pythagorean
  identity (eq. `E2`).
- `Papers.arxiv_2304_01353.euler_trig_mul_add`, `Papers.arxiv_2304_01353.euler_trig_mul_sub`,
  `Papers.arxiv_2304_01353.euler_trig_mul_add_three`,
  `Papers.arxiv_2304_01353.euler_trig_mul_sub_three`: two-factor and three-factor complex
  trigonometric multiplication identities.
- `Papers.arxiv_2304_01353.euler_deMoivre_plus`,
  `Papers.arxiv_2304_01353.euler_deMoivre_minus`,
  `Papers.arxiv_2304_01353.euler_deMoivre_plus_int`,
  `Papers.arxiv_2304_01353.euler_deMoivre_minus_int`: de Moivre's identities for natural and
  integer powers (eqs. `E3`–`E4`).
- `Papers.arxiv_2304_01353.euler_cos_eq_average`,
  `Papers.arxiv_2304_01353.euler_sin_eq_average`,
  `Papers.arxiv_2304_01353.euler_cos_eq_average_int`,
  `Papers.arxiv_2304_01353.euler_sin_eq_average_int`: cosine and sine as complex-power averages
  for natural and integer multiples (eq. `E5`).
- `Papers.arxiv_2304_01353.euler_exp_I_mul`, `Papers.arxiv_2304_01353.euler_exp_neg_I_mul`,
  `Papers.arxiv_2304_01353.euler_cos_eq_exp`, `Papers.arxiv_2304_01353.euler_sin_eq_exp`:
  Euler's complex exponential formulas for sine and cosine.
- `Papers.arxiv_2304_01353.summary_sin_plus_sign_eval`,
  `Papers.arxiv_2304_01353.summary_sin_plus_sign_counterexample`: explicit evaluation and
  counterexample for the Summary plus-sign misprint in the sine formula.

## Source correspondence

- Section 2.1, Figure 1 (`euler.tex:229-233`): `ptolemyPoint`, `ptolemy_chord_length`, and
  `ptolemy_almagest_chord_proportion`.
- Section 2.2, Figure 2 (`euler.tex:244-252`): `newtonCenter`, `newtonBase`, `newtonArcPoint`,
  `newtonTangentPoint`, `newtonProjX`, `newtonProjY`, `newtonTangentIntercept`,
  `newtonArcPoint_on_semicircle`, `newtonTangentPoint_orthogonal`, `newton_moment_ratio`,
  `newton_rightTriangle_HDG`, `newtonTangentIntercept_orthogonal`,
  `newton_triangle_similarity_proportions`, `newton_three_triangle_similarity`,
  `newton_inv_sqrt_one_sub_hasSum`, `newton_moment_series`, `newton_moment_coeff_initial`, and
  `newton_moment_omitted_term_ne`.
- Section 2.2, Figures 2–3, eq. `Narc` (`euler.tex:254-289`): `newton_arc_length_hasSum`,
  `newton_arc_length_coeff_initial`, `newton_arcsin_hasSum`, `newton_arcsin_coeff_initial`,
  `newton_arcsin_sin_inversion`, `newton_sin_hasSum`, `newton_sin_coeff_initial`,
  `newton_cos_hasSum`, and `newton_cos_coeff_initial`.
- Section 3, Figure 4, eqs. `E1`–`E3` (`euler.tex:318-360`): `unitCirclePoint`,
  `unitCircleCosProj`, `unitCircleBase`, `unitCircleTanPoint`,
  `euler_unitCircle_standard_identities`, `unitCircle_pythagorean`,
  `unitCircle_tangent_collinear`, `complex_pythagorean_factor`, `euler_trig_mul_add`,
  `euler_trig_mul_sub`, `euler_trig_mul_add_three`, `euler_trig_mul_sub_three`,
  `euler_deMoivre_plus`, `euler_deMoivre_minus`, `euler_deMoivre_plus_int`, and
  `euler_deMoivre_minus_int`.
- Section 4 opening, eqs. `E4`–`E5` (`euler.tex:380-390`), and Section 1 preview
  (`euler.tex:213-215`): `euler_deMoivre_plus`, `euler_deMoivre_minus`, `euler_cos_eq_average`,
  `euler_sin_eq_average`, `euler_cos_eq_average_int`, `euler_sin_eq_average_int`,
  `euler_exp_I_mul`, `euler_exp_neg_I_mul`, `euler_cos_eq_exp`, and `euler_sin_eq_exp`.
- Section 7 Summary (`euler.tex:982`): `summary_sin_plus_sign_eval` and
  `summary_sin_plus_sign_counterexample` (with repaired identity `euler_sin_eq_average`).

## Formalization notes

- **Newton's moment series omitted term (`euler.tex:252`, `arXiv:2304.01353v1`)**: The displayed
  series for `1 / (2 * √(x - x ^ 2))` omits the `k = 4` term `(35 / 256) * x ^ (7 / 2)` between
  `(5 / 32) * x ^ (5 / 2)` and `(63 / 512) * x ^ (9 / 2)` (whereas the integrated arc-length
  expansion at `euler.tex:256` includes the corresponding `35 / 1152` term). The complete series is
  formalized in `newton_moment_series`, the first six coefficients (including `35 / 256`) are
  checked in `newton_moment_coeff_initial`, and `newton_moment_omitted_term_ne` proves that
  omitting the `k = 4` term yields a different sum for every `0 < x < 1`.
- **Summary sign typo (`euler.tex:982`, `arXiv:2304.01353v1`)**: The displayed identity
  `sin (j * ω) = ((cos ω + i * sin ω) ^ j + (cos ω - i * sin ω) ^ j) / (2 * i)` prints a `+`
  sign instead of `-` between the two conjugate powers. At `j = 1` and `ω = 0`, the right-hand
  side evaluates to `-i` while `sin 0 = 0` (`summary_sin_plus_sign_eval` and
  `summary_sin_plus_sign_counterexample`). The repaired identity with `-` (matching eq. `E5` in
  Section 4) is formalized in `euler_sin_eq_average`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01353

open scoped Nat Real InnerProductSpace

/-! ### Section 2.1: Ptolemy's Chord Geometry -/

/-- Point `(R * cos θ, R * sin θ)` on the circle of radius `R` centered at the origin. -/
noncomputable def ptolemyPoint (R θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[R * Real.cos θ, R * Real.sin θ]

/-- First coordinate of `ptolemyPoint R θ`. -/
@[simp, grind =]
theorem ptolemyPoint_apply_zero (R θ : ℝ) : ptolemyPoint R θ 0 = R * Real.cos θ :=
  rfl

/-- Second coordinate of `ptolemyPoint R θ`. -/
@[simp, grind =]
theorem ptolemyPoint_apply_one (R θ : ℝ) : ptolemyPoint R θ 1 = R * Real.sin θ :=
  rfl

/-- Ptolemy's chord length identity: on a circle of radius `R ≥ 0`, the chord subtending central
angle `θ ∈ [0, π]` has length `2 * R * sin (θ / 2)`. -/
theorem ptolemy_chord_length {R θ : ℝ} (hR : 0 ≤ R) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    ‖ptolemyPoint R θ - ptolemyPoint R 0‖ = 2 * R * Real.sin (θ / 2) := by
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hrhs_nonneg : 0 ≤ 2 * R * Real.sin (θ / 2) := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) hrhs_nonneg]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, ptolemyPoint_apply_zero, ptolemyPoint_apply_one,
    Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero]
  have hhalf : Real.sin (θ / 2) ^ 2 = 1 / 2 - Real.cos θ / 2 := by
    simpa [two_mul] using Real.sin_sq_eq_half_sub (θ / 2)
  have hpyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc
    (R * Real.cos θ - R) ^ 2 + (R * Real.sin θ) ^ 2
        = R ^ 2 * ((Real.sin θ ^ 2 + Real.cos θ ^ 2) - 2 * Real.cos θ + 1) := by ring
    _ = R ^ 2 * (2 - 2 * Real.cos θ) := by rw [hpyth]; ring
    _ = 4 * R ^ 2 * (1 / 2 - Real.cos θ / 2) := by ring
    _ = (2 * R * Real.sin (θ / 2)) ^ 2 := by rw [← hhalf]; ring

/-- Ptolemy's *Almagest* chord proportion `arc : 360 :: chord : 120` on a circle of radius `60`
and diameter `120`. -/
theorem ptolemy_almagest_chord_proportion {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    ‖ptolemyPoint 60 θ - ptolemyPoint 60 0‖ / 120 = Real.sin (θ / 2) := by
  rw [ptolemy_chord_length (by norm_num) hθ0 hθpi]
  ring

/-! ### Section 2.2: Newton's Semicircle, Tangent Similarity, and Series Expansions -/

/-- Center `C = (1 / 2, 0)` of Newton's semicircle of unit diameter `[0, 1]`. -/
noncomputable def newtonCenter : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / 2, 0]

/-- First coordinate of `newtonCenter`. -/
@[simp, grind =]
theorem newtonCenter_apply_zero : newtonCenter 0 = 1 / 2 :=
  rfl

/-- Second coordinate of `newtonCenter`. -/
@[simp, grind =]
theorem newtonCenter_apply_one : newtonCenter 1 = 0 :=
  rfl

/-- Base point `B = (x, 0)` on the diameter of Newton's semicircle. -/
noncomputable def newtonBase (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, 0]

/-- First coordinate of `newtonBase x`. -/
@[simp, grind =]
theorem newtonBase_apply_zero (x : ℝ) : newtonBase x 0 = x :=
  rfl

/-- Second coordinate of `newtonBase x`. -/
@[simp, grind =]
theorem newtonBase_apply_one (x : ℝ) : newtonBase x 1 = 0 :=
  rfl

/-- Point `D = (x, √(x - x ^ 2))` on Newton's semicircle above `(x, 0)`. -/
noncomputable def newtonArcPoint (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, √(x - x ^ 2)]

/-- First coordinate of `newtonArcPoint x`. -/
@[simp, grind =]
theorem newtonArcPoint_apply_zero (x : ℝ) : newtonArcPoint x 0 = x :=
  rfl

/-- Second coordinate of `newtonArcPoint x`. -/
@[simp, grind =]
theorem newtonArcPoint_apply_one (x : ℝ) : newtonArcPoint x 1 = √(x - x ^ 2) :=
  rfl

/-- Point `H` at abscissa `x + h` on the tangent line to Newton's semicircle at `D`. -/
noncomputable def newtonTangentPoint (x h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x + h, √(x - x ^ 2) + h * (1 - 2 * x) / (2 * √(x - x ^ 2))]

/-- First coordinate of `newtonTangentPoint x h`. -/
@[simp, grind =]
theorem newtonTangentPoint_apply_zero (x h : ℝ) : newtonTangentPoint x h 0 = x + h :=
  rfl

/-- Second coordinate of `newtonTangentPoint x h`. -/
@[simp, grind =]
theorem newtonTangentPoint_apply_one (x h : ℝ) :
    newtonTangentPoint x h 1 = √(x - x ^ 2) + h * (1 - 2 * x) / (2 * √(x - x ^ 2)) :=
  rfl

/-- Horizontal projection `K = (x + h, 0)` of `newtonTangentPoint x h` onto the diameter. -/
noncomputable def newtonProjX (x h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x + h, 0]

/-- First coordinate of `newtonProjX x h`. -/
@[simp, grind =]
theorem newtonProjX_apply_zero (x h : ℝ) : newtonProjX x h 0 = x + h :=
  rfl

/-- Second coordinate of `newtonProjX x h`. -/
@[simp, grind =]
theorem newtonProjX_apply_one (x h : ℝ) : newtonProjX x h 1 = 0 :=
  rfl

/-- Vertical projection `G` of `newtonTangentPoint x h` onto the ordinate line through `B`. -/
noncomputable def newtonProjY (x h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, (newtonTangentPoint x h) 1]

/-- First coordinate of `newtonProjY x h`. -/
@[simp, grind =]
theorem newtonProjY_apply_zero (x h : ℝ) : newtonProjY x h 0 = x :=
  rfl

/-- Second coordinate of `newtonProjY x h`. -/
@[simp, grind =]
theorem newtonProjY_apply_one (x h : ℝ) :
    newtonProjY x h 1 = √(x - x ^ 2) + h * (1 - 2 * x) / (2 * √(x - x ^ 2)) :=
  rfl

/-- Intercept `T = (x / (2 * x - 1), 0)` where the tangent line to Newton's semicircle at `D`
meets the horizontal diameter line. -/
noncomputable def newtonTangentIntercept (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x / (2 * x - 1), 0]

/-- First coordinate of `newtonTangentIntercept x`. -/
@[simp, grind =]
theorem newtonTangentIntercept_apply_zero (x : ℝ) :
    newtonTangentIntercept x 0 = x / (2 * x - 1) :=
  rfl

/-- Second coordinate of `newtonTangentIntercept x`. -/
@[simp, grind =]
theorem newtonTangentIntercept_apply_one (x : ℝ) : newtonTangentIntercept x 1 = 0 :=
  rfl

/-- For `0 ≤ x ≤ 1`, `newtonArcPoint x` lies on the circle of center `(1 / 2, 0)` and radius
`1 / 2`, and its vertical distance to `(x, 0)` is `√(x - x ^ 2)`. -/
theorem newtonArcPoint_on_semicircle {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖newtonArcPoint x - newtonCenter‖ = 1 / 2 ∧
      ‖newtonArcPoint x - newtonBase x‖ = √(x - x ^ 2) := by
  have hx_nonneg : 0 ≤ x - x ^ 2 := by nlinarith
  have hsqrt : √(x - x ^ 2) ^ 2 = x - x ^ 2 := Real.sq_sqrt hx_nonneg
  refine ⟨?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num)]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, newtonArcPoint_apply_zero, newtonArcPoint_apply_one,
      newtonCenter_apply_zero, newtonCenter_apply_one, sub_zero]
    calc
      (x - 1 / 2) ^ 2 + √(x - x ^ 2) ^ 2
          = (x - 1 / 2) ^ 2 + (x - x ^ 2) := by rw [hsqrt]
      _ = (1 / 2) ^ 2 := by ring
  · rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, newtonArcPoint_apply_zero, newtonArcPoint_apply_one,
      newtonBase_apply_zero, newtonBase_apply_one, sub_self, sub_zero]
    ring

/-- For `0 < x < 1`, the tangent displacement `newtonTangentPoint x h - newtonArcPoint x` is
orthogonal to the radius vector `newtonArcPoint x - newtonCenter`. -/
theorem newtonTangentPoint_orthogonal {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (h : ℝ) :
    ⟪newtonArcPoint x - newtonCenter, newtonTangentPoint x h - newtonArcPoint x⟫_ℝ = 0 := by
  have hx_pos : 0 < x - x ^ 2 := by nlinarith
  have hsqrt_ne : √(x - x ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hx_pos
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, newtonArcPoint_apply_zero,
    newtonArcPoint_apply_one, newtonCenter_apply_zero, newtonCenter_apply_one,
    newtonTangentPoint_apply_zero, newtonTangentPoint_apply_one, sub_zero]
  field_simp
  ring

/-- Newton's tangent similarity ratio: for `0 < x < 1` and `h ≠ 0`, the ratio of the tangent
segment `‖HD‖` to the base increment `‖BK‖` equals `1 / (2 * √(x - x ^ 2))`. -/
theorem newton_moment_ratio {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {h : ℝ} (hh : h ≠ 0) :
    ‖newtonTangentPoint x h - newtonArcPoint x‖ / ‖newtonBase x - newtonProjX x h‖ =
      1 / (2 * √(x - x ^ 2)) := by
  have hx_pos : 0 < x - x ^ 2 := by nlinarith
  have hsqrt_pos : 0 < √(x - x ^ 2) := Real.sqrt_pos.mpr hx_pos
  have hsqrt_sq : √(x - x ^ 2) ^ 2 = x - x ^ 2 := Real.sq_sqrt hx_pos.le
  have hnum : ‖newtonTangentPoint x h - newtonArcPoint x‖ = |h| / (2 * √(x - x ^ 2)) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity)]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, newtonTangentPoint_apply_zero, newtonTangentPoint_apply_one,
      newtonArcPoint_apply_zero, newtonArcPoint_apply_one, add_sub_cancel_left]
    have h4 : (2 * √(x - x ^ 2)) ^ 2 = 4 * (x - x ^ 2) := by
      calc
        (2 * √(x - x ^ 2)) ^ 2 = 4 * √(x - x ^ 2) ^ 2 := by ring
        _ = 4 * (x - x ^ 2) := by rw [hsqrt_sq]
    rw [div_pow, div_pow, sq_abs, h4]
    have hx_ne : x - x ^ 2 ≠ 0 := hx_pos.ne'
    field_simp
    ring
  have hden : ‖newtonBase x - newtonProjX x h‖ = |h| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg h)]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, newtonBase_apply_zero, newtonBase_apply_one,
      newtonProjX_apply_zero, newtonProjX_apply_one, sub_self]
    rw [sq_abs]
    ring
  rw [hnum, hden]
  have habs_ne : |h| ≠ 0 := abs_ne_zero.mpr hh
  field_simp

/-- For `0 < x < 1` with `x ≠ 1 / 2`, the displacement `newtonTangentIntercept x - newtonArcPoint x`
along the tangent line is orthogonal to the radius vector `newtonArcPoint x - newtonCenter`. -/
theorem newtonTangentIntercept_orthogonal {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hx_ne : x ≠ 1 / 2) :
    ⟪newtonArcPoint x - newtonCenter, newtonTangentIntercept x - newtonArcPoint x⟫_ℝ = 0 := by
  have hx_nonneg : 0 ≤ x - x ^ 2 := by nlinarith
  have hsqrt_sq : √(x - x ^ 2) ^ 2 = x - x ^ 2 := Real.sq_sqrt hx_nonneg
  have hden : 2 * x - 1 ≠ 0 := by intro h; apply hx_ne; linarith
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, newtonArcPoint_apply_zero,
    newtonArcPoint_apply_one, newtonCenter_apply_zero, newtonCenter_apply_one,
    newtonTangentIntercept_apply_zero, newtonTangentIntercept_apply_one, sub_zero, zero_sub]
  have hx_diff : x / (2 * x - 1) - x = 2 * (x - x ^ 2) / (2 * x - 1) := by
    rw [div_sub' hden]
    ring
  have hmul : -√(x - x ^ 2) * √(x - x ^ 2) = -(x - x ^ 2) := by
    rw [neg_mul, ← sq, hsqrt_sq]
  rw [hx_diff, hmul]
  have hhalf : 2 * (x - x ^ 2) / (2 * x - 1) * (x - 1 / 2) = x - x ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hden]
    ring
  rw [hhalf]
  ring

/-- Triangle similarity proportions `BK : HD :: BT : DT` and `BT : DT :: BD : DC` for the
similar right triangles in Newton's semicircle tangent diagram. -/
theorem newton_triangle_similarity_proportions {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hx_ne : x ≠ 1 / 2) {h : ℝ} (hh : h ≠ 0) :
    ‖newtonBase x - newtonProjX x h‖ / ‖newtonTangentPoint x h - newtonArcPoint x‖ =
        ‖newtonBase x - newtonTangentIntercept x‖ /
          ‖newtonArcPoint x - newtonTangentIntercept x‖ ∧
      ‖newtonBase x - newtonTangentIntercept x‖ /
          ‖newtonArcPoint x - newtonTangentIntercept x‖ =
        ‖newtonArcPoint x - newtonBase x‖ / ‖newtonArcPoint x - newtonCenter‖ := by
  have hx_pos : 0 < x - x ^ 2 := by nlinarith
  have hsqrt_pos : 0 < √(x - x ^ 2) := Real.sqrt_pos.mpr hx_pos
  have hsqrt_sq : √(x - x ^ 2) ^ 2 = x - x ^ 2 := Real.sq_sqrt hx_pos.le
  have h2x_ne : 2 * x - 1 ≠ 0 := by intro heq; apply hx_ne; linarith
  have h2x_sq : (2 * x - 1) ^ 2 ≠ 0 := pow_ne_zero 2 h2x_ne
  have habs_pos : 0 < |2 * x - 1| := abs_pos.mpr h2x_ne
  have hx_sub : x - x / (2 * x - 1) = -2 * (x - x ^ 2) / (2 * x - 1) := by
    rw [sub_div' h2x_ne]
    ring
  have hBT : ‖newtonBase x - newtonTangentIntercept x‖ = 2 * (x - x ^ 2) / |2 * x - 1| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity)]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, newtonBase_apply_zero, newtonBase_apply_one,
      newtonTangentIntercept_apply_zero, newtonTangentIntercept_apply_one, sub_self]
    rw [hx_sub, div_pow, div_pow, sq_abs]
    ring
  have hDT : ‖newtonArcPoint x - newtonTangentIntercept x‖ = √(x - x ^ 2) / |2 * x - 1| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity)]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, newtonArcPoint_apply_zero, newtonArcPoint_apply_one,
      newtonTangentIntercept_apply_zero, newtonTangentIntercept_apply_one, sub_zero]
    rw [hx_sub, div_pow, div_pow, sq_abs, hsqrt_sq, div_add' _ _ _ h2x_sq]
    congr 1
    ring
  have hmid : ‖newtonBase x - newtonTangentIntercept x‖ /
      ‖newtonArcPoint x - newtonTangentIntercept x‖ = 2 * √(x - x ^ 2) := by
    rw [hBT, hDT, div_div_div_cancel_right₀ habs_pos.ne']
    have hmul : 2 * (x - x ^ 2) = 2 * √(x - x ^ 2) * √(x - x ^ 2) := by
      rw [mul_assoc, ← sq, hsqrt_sq]
    rw [hmul, mul_div_cancel_right₀ _ hsqrt_pos.ne']
  have hlhs : ‖newtonBase x - newtonProjX x h‖ / ‖newtonTangentPoint x h - newtonArcPoint x‖ =
      2 * √(x - x ^ 2) := by
    have hratio := newton_moment_ratio hx0 hx1 hh
    rw [← inv_div, hratio, one_div, inv_inv]
  have hrhs : ‖newtonArcPoint x - newtonBase x‖ / ‖newtonArcPoint x - newtonCenter‖ =
      2 * √(x - x ^ 2) := by
    have ⟨hDC, hBD⟩ := newtonArcPoint_on_semicircle hx0.le hx1.le
    rw [hBD, hDC]
    ring
  exact ⟨hlhs.trans hmid.symm, hmid.trans hrhs.symm⟩

/-- Right triangle `HDG` in Newton's semicircle diagram: for `0 < x < 1` and `h ≠ 0`, `HG` is
orthogonal to `DG`, `‖HG‖ = ‖BK‖`, and the moment ratio `‖HD‖ / ‖HG‖` equals
`1 / (2 * √(x - x ^ 2))`. -/
theorem newton_rightTriangle_HDG {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {h : ℝ} (hh : h ≠ 0) :
    ⟪newtonTangentPoint x h - newtonProjY x h, newtonArcPoint x - newtonProjY x h⟫_ℝ = 0 ∧
      ‖newtonTangentPoint x h - newtonProjY x h‖ = ‖newtonBase x - newtonProjX x h‖ ∧
      ‖newtonTangentPoint x h - newtonArcPoint x‖ /
        ‖newtonTangentPoint x h - newtonProjY x h‖ = 1 / (2 * √(x - x ^ 2)) := by
  have horth : ⟪newtonTangentPoint x h - newtonProjY x h,
      newtonArcPoint x - newtonProjY x h⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, newtonTangentPoint_apply_zero,
      newtonTangentPoint_apply_one, newtonProjY_apply_zero, newtonProjY_apply_one,
      newtonArcPoint_apply_zero, newtonArcPoint_apply_one, sub_self, mul_zero, zero_mul,
      add_zero]
  have hHG : ‖newtonTangentPoint x h - newtonProjY x h‖ =
      ‖newtonBase x - newtonProjX x h‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, newtonTangentPoint_apply_zero, newtonTangentPoint_apply_one,
      newtonProjY_apply_zero, newtonProjY_apply_one, newtonBase_apply_zero, newtonBase_apply_one,
      newtonProjX_apply_zero, newtonProjX_apply_one, sub_self]
    ring
  have hratio : ‖newtonTangentPoint x h - newtonArcPoint x‖ /
      ‖newtonTangentPoint x h - newtonProjY x h‖ = 1 / (2 * √(x - x ^ 2)) := by
    rw [hHG]
    exact newton_moment_ratio hx0 hx1 hh
  exact ⟨horth, hHG, hratio⟩

/-- Three-triangle similarity `△HDG ∼ △TDB ∼ △CDB`: for `0 < x < 1` with `x ≠ 1 / 2` and
`h ≠ 0`, `‖HG‖ / ‖HD‖ = ‖BT‖ / ‖DT‖` and `‖BT‖ / ‖DT‖ = ‖BD‖ / ‖DC‖`. -/
theorem newton_three_triangle_similarity {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hx_ne : x ≠ 1 / 2) {h : ℝ} (hh : h ≠ 0) :
    ‖newtonTangentPoint x h - newtonProjY x h‖ / ‖newtonTangentPoint x h - newtonArcPoint x‖ =
        ‖newtonBase x - newtonTangentIntercept x‖ /
          ‖newtonArcPoint x - newtonTangentIntercept x‖ ∧
      ‖newtonBase x - newtonTangentIntercept x‖ /
          ‖newtonArcPoint x - newtonTangentIntercept x‖ =
        ‖newtonArcPoint x - newtonBase x‖ / ‖newtonArcPoint x - newtonCenter‖ := by
  have hHG := (newton_rightTriangle_HDG hx0 hx1 hh).2.1
  have hsim := newton_triangle_similarity_proportions hx0 hx1 hx_ne hh
  rw [hHG]
  exact hsim

private lemma descPochhammer_smeval_add_one (r : ℝ) (k : ℕ) :
    (descPochhammer ℤ (k + 1)).smeval (r + 1) =
      (r + 1) * (descPochhammer ℤ k).smeval r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih,
      descPochhammer_succ_right, Polynomial.smeval_mul]
    simp only [Polynomial.smeval_sub, Polynomial.smeval_X, ← Polynomial.C_eq_natCast,
      Polynomial.smeval_C]
    push_cast
    ring

private lemma ringChoose_half_add_sub_one (k : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + k - 1) k = (Nat.centralBinom k : ℝ) / 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Ring.choose_eq_smul, smul_eq_mul] at ih ⊢
    have hpoch : (descPochhammer ℤ (k + 1)).smeval ((1 / 2 : ℝ) + ↑(k + 1) - 1) =
        ((2 * (k : ℝ) + 1) / 2) * (descPochhammer ℤ k).smeval ((1 / 2 : ℝ) + k - 1) := by
      have harg : (1 / 2 : ℝ) + ↑(k + 1) - 1 = ((1 / 2 : ℝ) + k - 1) + 1 := by
        push_cast; ring
      rw [harg, descPochhammer_smeval_add_one]
      congr 1
      ring
    have hcb : ((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    rw [hpoch]
    have hfac : (((k + 1)! : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h4 : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hre : ((k + 1 : ℕ) : ℝ)⁻¹ * (k ! : ℝ)⁻¹ *
        (((2 * (k : ℝ) + 1) / 2) * (descPochhammer ℤ k).smeval ((1 / 2 : ℝ) + k - 1)) =
        ((k + 1 : ℕ) : ℝ)⁻¹ * ((2 * (k : ℝ) + 1) / 2) *
          ((k ! : ℝ)⁻¹ * (descPochhammer ℤ k).smeval ((1 / 2 : ℝ) + k - 1)) := by
      ring
    rw [hfac, mul_inv, hre, ih, pow_succ']
    field_simp
    linarith

/-- Binomial series expansion `1 / √(1 - x) = ∑ k, ((2k)! / (4^k (k!)^2)) * x^k` for `|x| < 1`. -/
theorem newton_inv_sqrt_one_sub_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ ((Nat.centralBinom k : ℝ) / 4 ^ k) * x ^ k) (1 / √(1 - x)) := by
  have hps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)
  have hmem : x - 0 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [sub_zero, Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hx
  have hsum := hps.hasSum_sub hmem
  simp only [sub_zero] at hsum
  convert hsum using 1
  · ext k
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ringChoose_half_add_sub_one]
  · rw [Real.sqrt_eq_rpow]

/-- Newton's moment series expansion for `1 / (2 * √(x - x ^ 2))` on `0 < x < 1`. -/
theorem newton_moment_series {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun k : ℕ ↦ ((Nat.centralBinom k : ℝ) / (2 * 4 ^ k)) * x ^ k / √x)
      (1 / (2 * √(x - x ^ 2))) := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  have hsum := (newton_inv_sqrt_one_sub_hasSum hx_abs).div_const (2 * √x)
  convert hsum using 1
  · ext k
    ring
  · have hsqrt_mul : √x * √(1 - x) = √(x - x ^ 2) := by
      rw [← Real.sqrt_mul hx0.le]
      congr 1
      ring
    rw [← hsqrt_mul]
    ring

/-- Verification of the first six coefficients `1 / 2`, `1 / 4`, `3 / 16`, `5 / 32`, `35 / 256`,
and `63 / 512` in Newton's moment series `newton_moment_series`. -/
theorem newton_moment_coeff_initial :
    ((Nat.centralBinom 0 : ℝ) / (2 * 4 ^ 0)) = 1 / 2 ∧
      ((Nat.centralBinom 1 : ℝ) / (2 * 4 ^ 1)) = 1 / 4 ∧
      ((Nat.centralBinom 2 : ℝ) / (2 * 4 ^ 2)) = 3 / 16 ∧
      ((Nat.centralBinom 3 : ℝ) / (2 * 4 ^ 3)) = 5 / 32 ∧
      ((Nat.centralBinom 4 : ℝ) / (2 * 4 ^ 4)) = 35 / 256 ∧
      ((Nat.centralBinom 5 : ℝ) / (2 * 4 ^ 5)) = 63 / 512 := by
  have h4 : Nat.centralBinom 4 = 70 := by decide
  have h5 : Nat.centralBinom 5 = 252 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.centralBinom_eq_two_mul_choose]
    norm_num [Nat.choose]
  · simp only [Nat.centralBinom_eq_two_mul_choose]
    norm_num [Nat.choose]
  · simp only [Nat.centralBinom_eq_two_mul_choose]
    norm_num [Nat.choose]
  · simp only [Nat.centralBinom_eq_two_mul_choose]
    norm_num [Nat.choose]
  · rw [h4]; norm_num
  · rw [h5]; norm_num

/-- Omitting the `k = 4` term `(35 / 256) * x ^ 4 / √x` in Newton's moment series strictly changes
the infinite sum for every `0 < x < 1`. -/
theorem newton_moment_omitted_term_ne {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (∑' k : ℕ, (if k = 4 then 0 else ((Nat.centralBinom k : ℝ) / (2 * 4 ^ k)) * x ^ k / √x)) ≠
      1 / (2 * √(x - x ^ 2)) := by
  let f : ℕ → ℝ := fun k ↦ ((Nat.centralBinom k : ℝ) / (2 * 4 ^ k)) * x ^ k / √x
  have hsum : HasSum f (1 / (2 * √(x - x ^ 2))) := newton_moment_series hx0 hx1
  have hs : Summable f := ⟨1 / (2 * √(x - x ^ 2)), hsum⟩
  have hsplit : ∑' k : ℕ, f k = f 4 + ∑' k : ℕ, (if k = 4 then 0 else f k) :=
    hs.tsum_eq_add_tsum_ite 4
  have hfull : ∑' k : ℕ, f k = 1 / (2 * √(x - x ^ 2)) := hsum.tsum_eq
  have hf4_pos : 0 < f 4 := by
    have hcoeff : ((Nat.centralBinom 4 : ℝ) / (2 * 4 ^ 4)) = 35 / 256 :=
      newton_moment_coeff_initial.2.2.2.2.1
    change 0 < ((Nat.centralBinom 4 : ℝ) / (2 * 4 ^ 4)) * x ^ 4 / √x
    rw [hcoeff]
    positivity
  intro heq
  have hsum_ite : (∑' k : ℕ, (if k = 4 then 0 else f k)) = 1 / (2 * √(x - x ^ 2)) := heq
  have hlin : f 4 + (1 / (2 * √(x - x ^ 2))) = 1 / (2 * √(x - x ^ 2)) := by
    calc
      f 4 + (1 / (2 * √(x - x ^ 2))) = f 4 + ∑' k : ℕ, (if k = 4 then 0 else f k) := by
        rw [hsum_ite]
      _ = ∑' k : ℕ, f k := hsplit.symm
      _ = 1 / (2 * √(x - x ^ 2)) := hfull
  linarith

/-- Newton's inverse sine series (eq. `Narc`): for `|x| < 1`,
`Real.arcsin x = ∑ k : ℕ, (Nat.centralBinom k / (4 ^ k * (2 * k + 1))) * x ^ (2 * k + 1)`. -/
theorem newton_arcsin_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ ((Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1))) * x ^ (2 * k + 1))
      (Real.arcsin x) := by
  let r : ℝ := (|x| + 1) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  let g : ℕ → ℝ → ℝ := fun k y ↦
    ((Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1))) * y ^ (2 * k + 1)
  let g' : ℕ → ℝ → ℝ := fun k y ↦
    ((Nat.centralBinom k : ℝ) / 4 ^ k) * y ^ (2 * k)
  let u : ℕ → ℝ := fun k ↦ (r ^ 2) ^ k
  have hu : Summable u := summable_geometric_of_lt_one (by positivity) (by nlinarith)
  have hg_summable : ∀ y ∈ Set.Ioo (-r) r, Summable (fun k ↦ g k y) := by
    intro y hy
    refine Summable.of_norm_bounded hu fun k ↦ ?_
    have hyr : |y| ≤ r := (abs_lt.mpr hy).le
    have hcb : (Nat.centralBinom k : ℝ) / 4 ^ k ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.centralBinom_le_four_pow k
    have h2k1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpow : |y| ^ (2 * k + 1) ≤ (r ^ 2) ^ k := by
      calc
        |y| ^ (2 * k + 1) ≤ r ^ (2 * k + 1) := by gcongr
        _ = r ^ (2 * k) * r := by rw [pow_succ]
        _ ≤ r ^ (2 * k) * 1 := by gcongr
        _ = (r ^ 2) ^ k := by rw [mul_one, pow_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
    have hden_le : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ k * (2 * (k : ℝ) + 1) :=
      le_mul_of_one_le_right (pow_nonneg (by norm_num) k) h2k1
    have hcoeff : (Nat.centralBinom k : ℝ) / ((4 : ℝ) ^ k * (2 * (k : ℝ) + 1)) ≤
        (Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (by norm_num) k) hden_le
    calc
      (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1)) * |y| ^ (2 * k + 1)
          ≤ ((Nat.centralBinom k : ℝ) / 4 ^ k) * |y| ^ (2 * k + 1) := by gcongr
      _ ≤ 1 * (r ^ 2) ^ k := by gcongr
      _ = u k := one_mul _
  have hderiv_sum : ∀ y ∈ Set.Ioo (-r) r,
      HasDerivAt (fun z ↦ ∑' k, g k z) (1 / √(1 - y ^ 2)) y := by
    intro y hy
    have hg_deriv : ∀ k z, z ∈ Set.Ioo (-r) r → HasDerivAt (g k) (g' k z) z := by
      intro k z _
      have hd := (hasDerivAt_pow (2 * k + 1) z).const_mul
        ((Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1)))
      convert hd using 1
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      simp only [g', Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp
    have hg'_bound : ∀ k z, z ∈ Set.Ioo (-r) r → ‖g' k z‖ ≤ u k := by
      intro k z hz
      have hzr : |z| ≤ r := (abs_lt.mpr hz).le
      have hcb : (Nat.centralBinom k : ℝ) / 4 ^ k ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.centralBinom_le_four_pow k
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
      calc
        (Nat.centralBinom k : ℝ) / 4 ^ k * |z| ^ (2 * k)
            ≤ 1 * r ^ (2 * k) := by gcongr
        _ = u k := by dsimp [u]; rw [one_mul, ← pow_mul]
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
    have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
      (convex_Ioo (-r) r).isPreconnected hg_deriv hg'_bound h0_mem (hg_summable 0 h0_mem) hy
    have hy2_abs : |y ^ 2| < 1 := by
      rw [abs_pow]
      have hy1 : |y| < 1 := (abs_lt.mpr hy).trans hr_lt1
      nlinarith [abs_nonneg y]
    have hsum_y2 := newton_inv_sqrt_one_sub_hasSum hy2_abs
    have htsum_eq : ∑' k, g' k y = 1 / √(1 - y ^ 2) := by
      convert hsum_y2.tsum_eq using 1
      refine tsum_congr fun k ↦ ?_
      simp only [g', pow_mul]
    rwa [htsum_eq] at htsum
  let diff : ℝ → ℝ := fun z ↦ (∑' k, g k z) - Real.arcsin z
  have hdiff_deriv : ∀ y ∈ Set.Ioo (-r) r, HasDerivAt diff 0 y := by
    intro y hy
    have hy1 : |y| < 1 := (abs_lt.mpr hy).trans hr_lt1
    have hne_neg1 : y ≠ -1 := by linarith [abs_lt.mp hy1]
    have hne_one : y ≠ 1 := by linarith [abs_lt.mp hy1]
    convert (hderiv_sum y hy).sub (Real.hasDerivAt_arcsin hne_neg1 hne_one) using 1
    exact (sub_self _).symm
  have hdiff_on : DifferentiableOn ℝ diff (Set.Ioo (-r) r) :=
    fun y hy ↦ (hdiff_deriv y hy).differentiableAt.differentiableWithinAt
  have hdiff_zero : ∀ y ∈ Set.Ioo (-r) r, fderivWithin ℝ diff (Set.Ioo (-r) r) y = 0 := by
    intro y hy
    rw [fderivWithin_of_isOpen isOpen_Ioo hy]
    simp [(hdiff_deriv y hy).hasFDerivAt.fderiv]
  have hx_mem : x ∈ Set.Ioo (-r) r := by
    rw [Set.mem_Ioo, ← abs_lt]
    dsimp [r]
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
  have hconst := (convex_Ioo (-r) r).is_const_of_fderivWithin_eq_zero hdiff_on hdiff_zero
    hx_mem h0_mem
  have hdiff0 : diff 0 = 0 := by
    simp only [diff, g, zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero, Real.arcsin_zero,
      sub_zero]
  have htsum_x : ∑' k, g k x = Real.arcsin x := sub_eq_zero.mp (hconst.trans hdiff0)
  rw [← htsum_x]
  exact (hg_summable x hx_mem).hasSum

/-- Verification of the initial coefficients `1`, `1 / 6`, `3 / 40`, and `5 / 112` in Newton's
inverse sine series (eq. `Narc`). -/
theorem newton_arcsin_coeff_initial :
    ((Nat.centralBinom 0 : ℝ) / (4 ^ 0 * (2 * 0 + 1))) = 1 ∧
      ((Nat.centralBinom 1 : ℝ) / (4 ^ 1 * (2 * 1 + 1))) = 1 / 6 ∧
      ((Nat.centralBinom 2 : ℝ) / (4 ^ 2 * (2 * 2 + 1))) = 3 / 40 ∧
      ((Nat.centralBinom 3 : ℝ) / (4 ^ 3 * (2 * 3 + 1))) = 5 / 112 := by
  simp only [Nat.centralBinom_eq_two_mul_choose]
  norm_num [Nat.choose]

/-- Newton's semicircle arc-length series: for `0 ≤ x < 1`,
`Real.arcsin (√x) = ∑ k : ℕ, (Nat.centralBinom k / (4 ^ k * (2 * k + 1))) * x ^ k * √x`. -/
theorem newton_arc_length_hasSum {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun k : ℕ ↦ ((Nat.centralBinom k : ℝ) / (4 ^ k * (2 * k + 1))) * x ^ k * √x)
      (Real.arcsin (√x)) := by
  have hsqrt_lt : √x < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    simpa using hx1
  have habs : |√x| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg x)]
    exact hsqrt_lt
  have hsum := newton_arcsin_hasSum habs
  convert hsum using 1
  ext k
  rw [pow_succ, pow_mul, Real.sq_sqrt hx0, mul_assoc]

/-- Verification of the six initial coefficients `1`, `1 / 6`, `3 / 40`, `5 / 112`, `35 / 1152`,
and `63 / 2816` in Newton's semicircle arc-length series. -/
theorem newton_arc_length_coeff_initial :
    ((Nat.centralBinom 0 : ℝ) / (4 ^ 0 * (2 * 0 + 1))) = 1 ∧
      ((Nat.centralBinom 1 : ℝ) / (4 ^ 1 * (2 * 1 + 1))) = 1 / 6 ∧
      ((Nat.centralBinom 2 : ℝ) / (4 ^ 2 * (2 * 2 + 1))) = 3 / 40 ∧
      ((Nat.centralBinom 3 : ℝ) / (4 ^ 3 * (2 * 3 + 1))) = 5 / 112 ∧
      ((Nat.centralBinom 4 : ℝ) / (4 ^ 4 * (2 * 4 + 1))) = 35 / 1152 ∧
      ((Nat.centralBinom 5 : ℝ) / (4 ^ 5 * (2 * 5 + 1))) = 63 / 2816 := by
  have h4 : Nat.centralBinom 4 = 70 := by decide
  have h5 : Nat.centralBinom 5 = 252 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact newton_arcsin_coeff_initial.1
  · exact newton_arcsin_coeff_initial.2.1
  · exact newton_arcsin_coeff_initial.2.2.1
  · exact newton_arcsin_coeff_initial.2.2.2
  · rw [h4]; norm_num
  · rw [h5]; norm_num

/-- Infinite power series expansion for `Real.sin z`. -/
theorem newton_sin_hasSum (z : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) (Real.sin z) :=
  Real.hasSum_sin z

/-- Infinite power series expansion for `Real.cos z`. -/
theorem newton_cos_hasSum (z : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * z ^ (2 * k) / ((2 * k)! : ℝ)) (Real.cos z) :=
  Real.hasSum_cos z

/-- Verification of the initial four coefficients `1`, `-1 / 6`, `1 / 120`, and `-1 / 5040` in
Newton's sine series `newton_sin_hasSum`. -/
theorem newton_sin_coeff_initial :
    ((-1 : ℝ) ^ 0 / (((2 * 0 + 1)! : ℕ) : ℝ)) = 1 ∧
      ((-1 : ℝ) ^ 1 / (((2 * 1 + 1)! : ℕ) : ℝ)) = -(1 / 6) ∧
      ((-1 : ℝ) ^ 2 / (((2 * 2 + 1)! : ℕ) : ℝ)) = 1 / 120 ∧
      ((-1 : ℝ) ^ 3 / (((2 * 3 + 1)! : ℕ) : ℝ)) = -(1 / 5040) := by
  norm_num [Nat.factorial]

/-- Verification of the initial four coefficients `1`, `-1 / 2`, `1 / 24`, and `-1 / 720` in
Newton's cosine series `newton_cos_hasSum`. -/
theorem newton_cos_coeff_initial :
    ((-1 : ℝ) ^ 0 / (((2 * 0)! : ℕ) : ℝ)) = 1 ∧
      ((-1 : ℝ) ^ 1 / (((2 * 1)! : ℕ) : ℝ)) = -(1 / 2) ∧
      ((-1 : ℝ) ^ 2 / (((2 * 2)! : ℕ) : ℝ)) = 1 / 24 ∧
      ((-1 : ℝ) ^ 3 / (((2 * 3)! : ℕ) : ℝ)) = -(1 / 720) := by
  norm_num [Nat.factorial]

/-- Mutual inverse cancellation identities between `Real.sin` and `Real.arcsin` on `|x| ≤ 1` and
`z ∈ [-π / 2, π / 2]`. -/
theorem newton_arcsin_sin_inversion :
    (∀ x : ℝ, |x| ≤ 1 → Real.sin (Real.arcsin x) = x) ∧
      (∀ z : ℝ, -(Real.pi / 2) ≤ z → z ≤ Real.pi / 2 → Real.arcsin (Real.sin z) = z) := by
  refine ⟨fun x hx ↦ ?_, fun z hz1 hz2 ↦ ?_⟩
  · have hx' := abs_le.mp hx
    exact Real.sin_arcsin hx'.1 hx'.2
  · exact Real.arcsin_sin hz1 hz2

/-! ### Section 3 & Section 4 Opening: Euler's Unit Circle and Complex Identities -/

/-- Point `P = (cos z, sin z)` on the unit circle. -/
noncomputable def unitCirclePoint (z : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos z, Real.sin z]

/-- First coordinate of `unitCirclePoint z`. -/
@[simp, grind =]
theorem unitCirclePoint_apply_zero (z : ℝ) : unitCirclePoint z 0 = Real.cos z :=
  rfl

/-- Second coordinate of `unitCirclePoint z`. -/
@[simp, grind =]
theorem unitCirclePoint_apply_one (z : ℝ) : unitCirclePoint z 1 = Real.sin z :=
  rfl

/-- Cosine projection `A = (cos z, 0)` on the horizontal axis of the unit circle. -/
noncomputable def unitCircleCosProj (z : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos z, 0]

/-- First coordinate of `unitCircleCosProj z`. -/
@[simp, grind =]
theorem unitCircleCosProj_apply_zero (z : ℝ) : unitCircleCosProj z 0 = Real.cos z :=
  rfl

/-- Second coordinate of `unitCircleCosProj z`. -/
@[simp, grind =]
theorem unitCircleCosProj_apply_one (z : ℝ) : unitCircleCosProj z 1 = 0 :=
  rfl

/-- Base point `B = (1, 0)` where the vertical tangent line meets the unit circle. -/
noncomputable def unitCircleBase : EuclideanSpace ℝ (Fin 2) :=
  !₂[1, 0]

/-- First coordinate of `unitCircleBase`. -/
@[simp, grind =]
theorem unitCircleBase_apply_zero : unitCircleBase 0 = 1 :=
  rfl

/-- Second coordinate of `unitCircleBase`. -/
@[simp, grind =]
theorem unitCircleBase_apply_one : unitCircleBase 1 = 0 :=
  rfl

/-- Tangent point `C = (1, tan z)` where the ray through `P` meets the vertical tangent line. -/
noncomputable def unitCircleTanPoint (z : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1, Real.tan z]

/-- First coordinate of `unitCircleTanPoint z`. -/
@[simp, grind =]
theorem unitCircleTanPoint_apply_zero (z : ℝ) : unitCircleTanPoint z 0 = 1 :=
  rfl

/-- Second coordinate of `unitCircleTanPoint z`. -/
@[simp, grind =]
theorem unitCircleTanPoint_apply_one (z : ℝ) : unitCircleTanPoint z 1 = Real.tan z :=
  rfl

/-- Euler's unit-circle setup identities (Section 3, Euler *Introductio* Ch. VIII): tabulated
values at `0`, `π / 2`, `π`, `3 * π / 2`, and `2 * π`, `[-1, 1]` bounds for sine and cosine,
cofunction shift identities, and quotient definitions of `Real.tan` and `Real.cot`. -/
theorem euler_unitCircle_standard_identities :
    (Real.sin 0 = 0 ∧ Real.cos 0 = 1 ∧ Real.sin (Real.pi / 2) = 1 ∧
        Real.cos (Real.pi / 2) = 0 ∧ Real.sin Real.pi = 0 ∧ Real.cos Real.pi = -1 ∧
        Real.sin (3 * Real.pi / 2) = -1 ∧ Real.cos (3 * Real.pi / 2) = 0 ∧
        Real.sin (2 * Real.pi) = 0 ∧ Real.cos (2 * Real.pi) = 1) ∧
      (∀ z : ℝ, -1 ≤ Real.sin z ∧ Real.sin z ≤ 1 ∧ -1 ≤ Real.cos z ∧ Real.cos z ≤ 1) ∧
      (∀ z : ℝ, Real.cos z = Real.sin (Real.pi / 2 - z) ∧
        Real.sin z = Real.cos (Real.pi / 2 - z)) ∧
      (∀ z : ℝ, Real.tan z = Real.sin z / Real.cos z ∧
        Real.cot z = Real.cos z / Real.sin z ∧ Real.cot z = 1 / Real.tan z) := by
  have h3pi2 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  have hsin3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [h3pi2, Real.sin_add_pi, Real.sin_pi_div_two]
  have hcos3pi2 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [h3pi2, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  refine ⟨⟨Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Real.sin_pi, Real.cos_pi, hsin3pi2, hcos3pi2, Real.sin_two_pi, Real.cos_two_pi⟩,
    fun z ↦ ⟨Real.neg_one_le_sin z, Real.sin_le_one z, Real.neg_one_le_cos z, Real.cos_le_one z⟩,
    fun z ↦ ⟨(Real.sin_pi_div_two_sub z).symm, (Real.cos_pi_div_two_sub z).symm⟩,
    fun z ↦ ?_⟩
  refine ⟨Real.tan_eq_sin_div_cos z, Real.cot_eq_cos_div_sin z, ?_⟩
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, one_div_div]

/-- Pythagorean identity `sin z ^ 2 + cos z ^ 2 = 1` and unit norm of `unitCirclePoint z`
(eq. `E1`). -/
theorem unitCircle_pythagorean (z : ℝ) :
    Real.sin z ^ 2 + Real.cos z ^ 2 = 1 ∧ ‖unitCirclePoint z‖ = 1 := by
  have hpyth : Real.sin z ^ 2 + Real.cos z ^ 2 = 1 := Real.sin_sq_add_cos_sq z
  refine ⟨hpyth, ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [unitCirclePoint_apply_zero, unitCirclePoint_apply_one]
  linarith

/-- For `cos z ≠ 0`, `unitCircleTanPoint z` is collinear with `unitCirclePoint z` via scaling
by `(cos z)⁻¹`, and the tangent segment `‖C - B‖` has length `|tan z|`. -/
theorem unitCircle_tangent_collinear {z : ℝ} (hz : Real.cos z ≠ 0) :
    unitCircleTanPoint z = (Real.cos z)⁻¹ • unitCirclePoint z ∧
      ‖unitCircleTanPoint z - unitCircleBase‖ = |Real.tan z| := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · simp [inv_mul_cancel₀ hz]
    · simp [Real.tan_eq_sin_div_cos, div_eq_inv_mul]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, unitCircleTanPoint_apply_zero, unitCircleTanPoint_apply_one,
      unitCircleBase_apply_zero, unitCircleBase_apply_one, sub_self, sub_zero, sq_abs]
    ring

/-- Complex factorization `(cos z + i sin z)(cos z - i sin z) = 1` of the Pythagorean identity
(eq. `E2`). -/
theorem complex_pythagorean_factor (z : ℂ) :
    (Complex.cos z + Complex.I * Complex.sin z) *
      (Complex.cos z - Complex.I * Complex.sin z) = 1 := by
  calc
    (Complex.cos z + Complex.I * Complex.sin z) *
        (Complex.cos z - Complex.I * Complex.sin z)
        = Complex.cos z ^ 2 - Complex.I ^ 2 * Complex.sin z ^ 2 := by ring
    _ = Complex.cos z ^ 2 + Complex.sin z ^ 2 := by rw [Complex.I_sq]; ring
    _ = 1 := Complex.cos_sq_add_sin_sq z

/-- Multiplicative angle-addition identity `(cos x + i sin x)(cos y + i sin y) =
cos (x + y) + i sin (x + y)`. -/
theorem euler_trig_mul_add (x y : ℂ) :
    (Complex.cos x + Complex.I * Complex.sin x) *
      (Complex.cos y + Complex.I * Complex.sin y) =
      Complex.cos (x + y) + Complex.I * Complex.sin (x + y) := by
  rw [Complex.cos_add, Complex.sin_add]
  calc
    (Complex.cos x + Complex.I * Complex.sin x) *
        (Complex.cos y + Complex.I * Complex.sin y)
        = Complex.cos x * Complex.cos y + Complex.I ^ 2 * (Complex.sin x * Complex.sin y) +
          Complex.I * (Complex.sin x * Complex.cos y + Complex.cos x * Complex.sin y) := by ring
    _ = Complex.cos x * Complex.cos y - Complex.sin x * Complex.sin y +
          Complex.I * (Complex.sin x * Complex.cos y + Complex.cos x * Complex.sin y) := by
        rw [Complex.I_sq]; ring

/-- Multiplicative angle-addition identity with conjugate sign `(cos x - i sin x)(cos y - i sin y) =
cos (x + y) - i sin (x + y)`. -/
theorem euler_trig_mul_sub (x y : ℂ) :
    (Complex.cos x - Complex.I * Complex.sin x) *
      (Complex.cos y - Complex.I * Complex.sin y) =
      Complex.cos (x + y) - Complex.I * Complex.sin (x + y) := by
  rw [Complex.cos_add, Complex.sin_add]
  calc
    (Complex.cos x - Complex.I * Complex.sin x) *
        (Complex.cos y - Complex.I * Complex.sin y)
        = Complex.cos x * Complex.cos y + Complex.I ^ 2 * (Complex.sin x * Complex.sin y) -
          Complex.I * (Complex.sin x * Complex.cos y + Complex.cos x * Complex.sin y) := by ring
    _ = Complex.cos x * Complex.cos y - Complex.sin x * Complex.sin y -
          Complex.I * (Complex.sin x * Complex.cos y + Complex.cos x * Complex.sin y) := by
        rw [Complex.I_sq]; ring

/-- Three-factor multiplicative angle-addition identity with `+` sign. -/
theorem euler_trig_mul_add_three (x y z : ℂ) :
    (Complex.cos x + Complex.I * Complex.sin x) *
      (Complex.cos y + Complex.I * Complex.sin y) *
      (Complex.cos z + Complex.I * Complex.sin z) =
      Complex.cos (x + y + z) + Complex.I * Complex.sin (x + y + z) := by
  rw [euler_trig_mul_add x y, euler_trig_mul_add (x + y) z]

/-- Three-factor multiplicative angle-addition identity with `-` sign. -/
theorem euler_trig_mul_sub_three (x y z : ℂ) :
    (Complex.cos x - Complex.I * Complex.sin x) *
      (Complex.cos y - Complex.I * Complex.sin y) *
      (Complex.cos z - Complex.I * Complex.sin z) =
      Complex.cos (x + y + z) - Complex.I * Complex.sin (x + y + z) := by
  rw [euler_trig_mul_sub x y, euler_trig_mul_sub (x + y) z]

/-- De Moivre's formula `(cos z + i sin z) ^ n = cos (n * z) + i sin (n * z)` for `n : ℕ`
(eqs. `E3`–`E4`). -/
theorem euler_deMoivre_plus (n : ℕ) (z : ℂ) :
    (Complex.cos z + Complex.I * Complex.sin z) ^ n =
      Complex.cos (n * z) + Complex.I * Complex.sin (n * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ((n + 1 : ℕ) : ℂ) * z = (n : ℂ) * z + z := by push_cast; ring
    rw [pow_succ, ih, euler_trig_mul_add, hn]

/-- De Moivre's formula `(cos z - i sin z) ^ n = cos (n * z) - i sin (n * z)` for `n : ℕ`
(eqs. `E3`–`E4`). -/
theorem euler_deMoivre_minus (n : ℕ) (z : ℂ) :
    (Complex.cos z - Complex.I * Complex.sin z) ^ n =
      Complex.cos (n * z) - Complex.I * Complex.sin (n * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ((n + 1 : ℕ) : ℂ) * z = (n : ℂ) * z + z := by push_cast; ring
    rw [pow_succ, ih, euler_trig_mul_sub, hn]

/-- Euler's exponential identity `exp (i * z) = cos z + i * sin z`. -/
theorem euler_exp_I_mul (z : ℂ) :
    Complex.exp (Complex.I * z) = Complex.cos z + Complex.I * Complex.sin z := by
  rw [mul_comm Complex.I z, Complex.exp_mul_I, mul_comm (Complex.sin z) Complex.I]

/-- Euler's conjugate exponential identity `exp (-i * z) = cos z - i * sin z`. -/
theorem euler_exp_neg_I_mul (z : ℂ) :
    Complex.exp (-Complex.I * z) = Complex.cos z - Complex.I * Complex.sin z := by
  have h := euler_exp_I_mul (-z)
  rw [mul_neg, ← neg_mul, Complex.cos_neg, Complex.sin_neg] at h
  simpa [sub_eq_add_neg] using h

/-- De Moivre's formula `(cos z + i sin z) ^ n = cos (n * z) + i sin (n * z)` for `n : ℤ`
(eqs. `E3`–`E4`). -/
theorem euler_deMoivre_plus_int (n : ℤ) (z : ℂ) :
    (Complex.cos z + Complex.I * Complex.sin z) ^ n =
      Complex.cos (n * z) + Complex.I * Complex.sin (n * z) := by
  rw [← euler_exp_I_mul, ← Complex.exp_int_mul, mul_left_comm, euler_exp_I_mul]

/-- De Moivre's formula `(cos z - i sin z) ^ n = cos (n * z) - i sin (n * z)` for `n : ℤ`
(eqs. `E3`–`E4`). -/
theorem euler_deMoivre_minus_int (n : ℤ) (z : ℂ) :
    (Complex.cos z - Complex.I * Complex.sin z) ^ n =
      Complex.cos (n * z) - Complex.I * Complex.sin (n * z) := by
  rw [← euler_exp_neg_I_mul, ← Complex.exp_int_mul, mul_left_comm, euler_exp_neg_I_mul]

/-- Cosine of a multiple angle `n * z` (`n : ℕ`) as the average of `(cos z ± i sin z) ^ n`
(eq. `E5`). -/
theorem euler_cos_eq_average (n : ℕ) (z : ℂ) :
    Complex.cos (n * z) =
      ((Complex.cos z + Complex.I * Complex.sin z) ^ n +
        (Complex.cos z - Complex.I * Complex.sin z) ^ n) / 2 := by
  rw [euler_deMoivre_plus, euler_deMoivre_minus]
  ring

/-- Sine of a multiple angle `n * z` (`n : ℕ`) as the complex-power difference divided by `2 * i`
(eq. `E5`). -/
theorem euler_sin_eq_average (n : ℕ) (z : ℂ) :
    Complex.sin (n * z) =
      ((Complex.cos z + Complex.I * Complex.sin z) ^ n -
        (Complex.cos z - Complex.I * Complex.sin z) ^ n) / (2 * Complex.I) := by
  rw [euler_deMoivre_plus, euler_deMoivre_minus]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

/-- Cosine of a multiple angle `n * z` (`n : ℤ`) as the average of `(cos z ± i sin z) ^ n`
(eq. `E5`). -/
theorem euler_cos_eq_average_int (n : ℤ) (z : ℂ) :
    Complex.cos (n * z) =
      ((Complex.cos z + Complex.I * Complex.sin z) ^ n +
        (Complex.cos z - Complex.I * Complex.sin z) ^ n) / 2 := by
  rw [euler_deMoivre_plus_int, euler_deMoivre_minus_int]
  ring

/-- Sine of a multiple angle `n * z` (`n : ℤ`) as the complex-power difference divided by `2 * i`
(eq. `E5`). -/
theorem euler_sin_eq_average_int (n : ℤ) (z : ℂ) :
    Complex.sin (n * z) =
      ((Complex.cos z + Complex.I * Complex.sin z) ^ n -
        (Complex.cos z - Complex.I * Complex.sin z) ^ n) / (2 * Complex.I) := by
  rw [euler_deMoivre_plus_int, euler_deMoivre_minus_int]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

/-- Euler's exponential formula `cos z = (exp (i * z) + exp (-i * z)) / 2`. -/
theorem euler_cos_eq_exp (z : ℂ) :
    Complex.cos z = (Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z)) / 2 := by
  rw [euler_exp_I_mul, euler_exp_neg_I_mul]
  ring

/-- Euler's exponential formula `sin z = (exp (i * z) - exp (-i * z)) / (2 * i)`. -/
theorem euler_sin_eq_exp (z : ℂ) :
    Complex.sin z =
      (Complex.exp (Complex.I * z) - Complex.exp (-Complex.I * z)) / (2 * Complex.I) := by
  rw [euler_exp_I_mul, euler_exp_neg_I_mul]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

/-- Explicit evaluation at `j = 1`, `ω = 0` of the plus-sign variant of the multiple-angle sine
formula: the left-hand side equals `-Complex.I` while the right-hand side `Complex.sin (1 * 0)`
equals `0`. -/
theorem summary_sin_plus_sign_eval :
    ((Complex.cos 0 + Complex.I * Complex.sin 0) ^ (1 : ℕ) +
        (Complex.cos 0 - Complex.I * Complex.sin 0) ^ (1 : ℕ)) / (2 * Complex.I) = -Complex.I ∧
      Complex.sin ((1 : ℕ) * (0 : ℂ)) = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [Complex.cos_zero, Complex.sin_zero, mul_zero, add_zero, sub_zero, pow_one]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp
    norm_num [Complex.I_sq]
  · simp

/-- Counterexample showing that replacing the minus sign with a plus sign in Euler's complex
formula for sine fails at `j = 1`, `ω = 0` (the repaired identity is `euler_sin_eq_average`). -/
theorem summary_sin_plus_sign_counterexample :
    ((Complex.cos 0 + Complex.I * Complex.sin 0) ^ (1 : ℕ) +
        (Complex.cos 0 - Complex.I * Complex.sin 0) ^ (1 : ℕ)) / (2 * Complex.I) ≠
      Complex.sin ((1 : ℕ) * (0 : ℂ)) := by
  have ⟨hlhs, hrhs⟩ := summary_sin_plus_sign_eval
  rw [hlhs, hrhs]
  exact neg_ne_zero.mpr Complex.I_ne_zero

end Papers.arxiv_2304_01353
