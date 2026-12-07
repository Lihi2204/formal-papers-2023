module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirong Chen, Yi C. Huang, Shaozhen Xu, "On
   the bilinear estimate of Ozawa and Rogers for the one-dimensional Klein-Gordon equation and
   some related lower Jacobian estimates", arXiv:2305.12339, https://arxiv.org/abs/2305.12339v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Elementary Convexity Inequalities for the 1D Klein–Gordon Equation

This module formalizes Sections 2, 3, and 5 of Chen, Huang, and Xu (`arXiv:2305.12339`):
1. The convexity proof via second derivatives of the elementary inequality of Ozawa and Rogers
   used in their 1D Klein–Gordon bilinear estimate.
2. Optimality of the exponent `3 / 4` in that inequality.
3. The concavity/derivative proof of the spherical unit-vector inequality comparing the
   1D Klein–Gordon Jacobian determinant with the chordal inner product on $S^1 \subset
   \mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2305_12339.unitSlope`: the slope function $g(x) = x / \sqrt{1 + x^2}$, with
  positivity bounds `one_add_sq_pos` and `sqrt_one_add_sq_pos`.
* `Papers.arxiv_2305_12339.ozawaRogersAux`: the auxiliary convex function $f(x)$ of Section 2.
* `Papers.arxiv_2305_12339.ozawa_rogers_elementary_ineq`: Lemma `lemA` / equation `E2`.
* `Papers.arxiv_2305_12339.ozawa_rogers_exponent_optimal`: Proposition `remark1` showing
  optimality of the exponent `3 / 4`.
* `Papers.arxiv_2305_12339.kgUnitAux`: the auxiliary concave function $f(x)$ of Section 5.
* `Papers.arxiv_2305_12339.kg_unit_vector_ineq`: Lemma `lemKGunit` / equation `E5`.
* `Papers.arxiv_2305_12339.kg_unit_vector_inner_ineq`: spherical inner-product formulation on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `main.tex` (`arXiv:2305.12339`):
  * , , Section 2: `ozawaRogersAux`, `ozawaRogersAuxDeriv`,
    `ozawaRogersAuxSecondDeriv`, `ozawa_rogers_elementary_ineq`
  * , Section 3: `optimalityAux`, `optimalityAuxDeriv`,
    `optimalityAuxDeriv_self`, `hasDerivAt_optimalityAux`,
    `ozawa_rogers_exponent_lt_three_fourths_fails`, `ozawa_rogers_elementary_ineq_of_ge`,
    `ozawa_rogers_exponent_optimal`, `ozawa_rogers_exponent_optimal_of_one_le`,
    `tendsto_ozawa_rogers_lhs_atTop_of_gt_half`, `tendsto_ozawa_rogers_lhs_atTop_half`,
    `ozawa_rogers_exponent_lt_half_fails`
  * , , Section 5: `kgUnitAux`, `kgUnitAuxDeriv`,
    `kgUnitAuxDeriv_self`, `kgUnitAuxSecondDeriv`, `kg_unit_vector_ineq`, `inner_kgUnitVec`,
    `inner_kgUnitVec_le_one`, `inner_kgUnitVec_lt_one_of_ne`, `kg_unit_vector_inner_ineq`
-/

@[expose] public section

noncomputable section

open Real Filter Topology Set
open scoped RealInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2305_12339

section UnitSlope

/-- The slope function $g(x) = x / \sqrt{1 + x^2}$ appearing as the Klein–Gordon group velocity
and in the Jacobian determinant $\eta_2'(\xi)$. -/
def unitSlope (x : ℝ) : ℝ :=
  x / Real.sqrt (1 + x ^ 2)

/-- Definitional unfolding of `unitSlope`. -/
theorem unitSlope_def (x : ℝ) : unitSlope x = x / Real.sqrt (1 + x ^ 2) :=
  rfl

/-- `unitSlope` vanishes at `0`. -/
@[simp]
theorem unitSlope_zero : unitSlope 0 = 0 := by
  simp [unitSlope]

/-- `unitSlope` is an odd function. -/
@[simp]
theorem unitSlope_neg (x : ℝ) : unitSlope (-x) = -unitSlope x := by
  simp [unitSlope, neg_div]

/-- Positivity of $1 + x^2$ for every real $x$. -/
theorem one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by
  positivity

/-- Positivity of $\sqrt{1 + x^2}$ for every real $x$. -/
theorem sqrt_one_add_sq_pos (x : ℝ) : 0 < Real.sqrt (1 + x ^ 2) :=
  Real.sqrt_pos.mpr (one_add_sq_pos x)

/-- Strict inequality $|x| < \sqrt{1 + x^2}$. -/
theorem abs_lt_sqrt_one_add_sq (x : ℝ) : |x| < Real.sqrt (1 + x ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

/-- Strict bound $|g(x)| < 1$ for all $x \in \mathbb{R}$. -/
theorem abs_unitSlope_lt_one (x : ℝ) : |unitSlope x| < 1 := by
  rw [unitSlope_def, abs_div, abs_of_pos (sqrt_one_add_sq_pos x),
    div_lt_one (sqrt_one_add_sq_pos x)]
  exact abs_lt_sqrt_one_add_sq x

/-- Strict upper bound $g(x) < 1$ for all $x \in \mathbb{R}$. -/
theorem unitSlope_lt_one (x : ℝ) : unitSlope x < 1 :=
  (abs_lt.mp (abs_unitSlope_lt_one x)).2

/-- Strict lower bound $-1 < g(x)$ for all $x \in \mathbb{R}$. -/
theorem neg_one_lt_unitSlope (x : ℝ) : -1 < unitSlope x :=
  (abs_lt.mp (abs_unitSlope_lt_one x)).1

private lemma hasDerivAt_sq_real (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
  have h := (hasDerivAt_id x).mul (hasDerivAt_id x)
  have hfn : (fun t : ℝ ↦ t ^ 2) = (fun t : ℝ ↦ id t * id t) := by
    ext t
    simp [sq]
  rw [hfn]
  exact h.congr_deriv (by simp [two_mul])

private lemma hasDerivAt_rpow_quad (p x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) ^ p) (2 * p * x * (x ^ 2 + 1) ^ (p - 1)) x := by
  have hpos : 0 < x ^ 2 + 1 := by positivity
  have hbase : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * x) x :=
    (hasDerivAt_sq_real x).add_const (1 : ℝ)
  exact (hbase.rpow_const (Or.inl hpos.ne')).congr_deriv (by ring)

private lemma hasDerivAt_sqrt_quad (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 1)) (x / Real.sqrt (x ^ 2 + 1)) x := by
  have hpos : 0 < x ^ 2 + 1 := by positivity
  have hfn : (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 1)) =
      (fun t : ℝ ↦ (t ^ 2 + 1) ^ ((1 : ℝ) / 2)) := by
    ext t
    exact Real.sqrt_eq_rpow _
  rw [hfn]
  refine (hasDerivAt_rpow_quad ((1 : ℝ) / 2) x).congr_deriv ?_
  have hneg : (x ^ 2 + 1) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (x ^ 2 + 1))⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hpos.le,
      ← Real.sqrt_eq_rpow]
  rw [hneg]
  ring

/-- Derivative of $g(x) = x / \sqrt{1 + x^2}$, equal to $(1 + x^2)^{-3/2}$. -/
theorem hasDerivAt_unitSlope (x : ℝ) :
    HasDerivAt unitSlope (1 / (1 + x ^ 2) ^ ((3 : ℝ) / 2)) x := by
  have hpos : 0 < 1 + x ^ 2 := one_add_sq_pos x
  have hfn : unitSlope = (fun t : ℝ ↦ id t / Real.sqrt (t ^ 2 + 1)) := by
    ext t
    simp [unitSlope, add_comm]
  rw [hfn]
  have hrt : Real.sqrt (x ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ((hasDerivAt_id x).div (hasDerivAt_sqrt_quad x) hrt).congr_deriv ?_
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hpos.le
  have hrpow : (1 + x ^ 2) ^ ((3 : ℝ) / 2) = (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hrpow, add_comm (x ^ 2) 1]
  simp only [id_eq]
  have hsne : Real.sqrt (1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  calc
    (1 * Real.sqrt (1 + x ^ 2) - x * (x / Real.sqrt (1 + x ^ 2))) /
        Real.sqrt (1 + x ^ 2) ^ 2
      = (Real.sqrt (1 + x ^ 2) ^ 2 - x ^ 2) /
          ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) := by
        field_simp [hsne]
        rw [hsq]
    _ = 1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) := by
        rw [hsq]
        ring_nf

/-- $g(x) = x / \sqrt{1 + x^2}$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_unitSlope : StrictMono unitSlope := by
  refine strictMono_of_deriv_pos (fun x ↦ ?_)
  rw [(hasDerivAt_unitSlope x).deriv]
  have hpos : 0 < 1 + x ^ 2 := one_add_sq_pos x
  positivity

/-- Monotonicity of $g(x) = x / \sqrt{1 + x^2}$. -/
theorem unitSlope_le_unitSlope {x y : ℝ} (hxy : x ≤ y) : unitSlope x ≤ unitSlope y :=
  strictMono_unitSlope.monotone hxy

/-- Cross-multiplied monotonicity: for $x \leq y$, $x \sqrt{1 + y^2} \leq y \sqrt{1 + x^2}$. -/
theorem mul_sqrt_le_mul_sqrt (x y : ℝ) (hxy : x ≤ y) :
    x * Real.sqrt (1 + y ^ 2) ≤ y * Real.sqrt (1 + x ^ 2) := by
  have h := unitSlope_le_unitSlope hxy
  rw [unitSlope_def, unitSlope_def, div_le_div_iff₀ (sqrt_one_add_sq_pos x)
    (sqrt_one_add_sq_pos y)] at h
  exact h

/-- Limit of $g(x)$ as $x \to +\infty$ is $1$. -/
theorem tendsto_unitSlope_atTop : Tendsto unitSlope atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹ ^ 2 + 1) atTop (𝓝 (0 ^ 2 + 1)) :=
    (tendsto_inv_atTop_zero.pow 2).add_const 1
  have h1 : Tendsto (fun x : ℝ ↦ (Real.sqrt (x⁻¹ ^ 2 + 1))⁻¹) atTop
      (𝓝 ((Real.sqrt (0 ^ 2 + 1))⁻¹)) :=
    hinv.sqrt.inv₀ (by norm_num)
  have h1' : Tendsto (fun x : ℝ ↦ (Real.sqrt (x⁻¹ ^ 2 + 1))⁻¹) atTop (𝓝 1) := by
    simpa using h1
  refine h1'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hrew : 1 + x ^ 2 = x ^ 2 * (x⁻¹ ^ 2 + 1) := by
    field_simp [hx.ne']
  rw [unitSlope_def, hrew, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  field_simp [hx.ne']

/-- Limit of $g(x)$ as $x \to -\infty$ is $-1$. -/
theorem tendsto_unitSlope_atBot : Tendsto unitSlope atBot (𝓝 (-1)) := by
  have h := tendsto_unitSlope_atTop.neg.comp tendsto_neg_atBot_atTop
  refine h.congr fun x ↦ ?_
  simp

end UnitSlope

section Section2

/-- The auxiliary convex function of Section 2 of Chen–Huang–Xu (`arXiv:2305.12339`):
$$f(x) = (\xi_1^2 + 1)^{3/4} x (x^2 + 1)^{1/4} - \xi_1 (\xi_1^2 + 1)^{1/4} (x^2 + 1)^{3/4}
- (x - \xi_1).$$ -/
def ozawaRogersAux (ξ₁ x : ℝ) : ℝ :=
  (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) * x * (x ^ 2 + 1) ^ ((1 : ℝ) / 4) -
    ξ₁ * (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) * (x ^ 2 + 1) ^ ((3 : ℝ) / 4) - (x - ξ₁)

/-- `ozawaRogersAux ξ₁` vanishes at `x = ξ₁`. -/
@[simp]
theorem ozawaRogersAux_self (ξ₁ : ℝ) : ozawaRogersAux ξ₁ ξ₁ = 0 := by
  simp only [ozawaRogersAux, sub_self, sub_zero]
  ring

/-- The explicit first derivative $f'(x)$ of `ozawaRogersAux ξ₁` from Section 2. -/
def ozawaRogersAuxDeriv (ξ₁ x : ℝ) : ℝ :=
  (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) * (x ^ 2 + 1) ^ ((1 : ℝ) / 4) +
    (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) * x ^ 2 / (2 * (x ^ 2 + 1) ^ ((3 : ℝ) / 4)) -
    3 * ξ₁ * (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) * x / (2 * (x ^ 2 + 1) ^ ((1 : ℝ) / 4)) - 1

/-- `ozawaRogersAuxDeriv ξ₁` vanishes at `x = ξ₁`. -/
@[simp]
theorem ozawaRogersAuxDeriv_self (ξ₁ : ℝ) : ozawaRogersAuxDeriv ξ₁ ξ₁ = 0 := by
  have hpos : 0 < ξ₁ ^ 2 + 1 := by positivity
  have hp1 : (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hp3 : (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have h34 : (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) * (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) = ξ₁ ^ 2 + 1 := by
    rw [← Real.rpow_add hpos]
    norm_num
  have hdiv1 : (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) * ξ₁ ^ 2 / (2 * (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4)) =
      ξ₁ ^ 2 / 2 := by
    field_simp [hp3]
  have hdiv2 : 3 * ξ₁ * (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) * ξ₁ / (2 * (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4)) =
      3 * ξ₁ ^ 2 / 2 := by
    field_simp [hp1]
  unfold ozawaRogersAuxDeriv
  rw [h34, hdiv1, hdiv2]
  ring

/-- `ozawaRogersAux ξ₁` has derivative `ozawaRogersAuxDeriv ξ₁ x` at every `x : ℝ`. -/
theorem hasDerivAt_ozawaRogersAux (ξ₁ x : ℝ) :
    HasDerivAt (ozawaRogersAux ξ₁) (ozawaRogersAuxDeriv ξ₁ x) x := by
  have hpos : 0 < x ^ 2 + 1 := by positivity
  have hp14 := hasDerivAt_rpow_quad ((1 : ℝ) / 4) x
  have hp34 := hasDerivAt_rpow_quad ((3 : ℝ) / 4) x
  have hterm1 : HasDerivAt (fun t : ℝ ↦ id t * (t ^ 2 + 1) ^ ((1 : ℝ) / 4))
      (1 * (x ^ 2 + 1) ^ ((1 : ℝ) / 4) +
        x * (2 * ((1 : ℝ) / 4) * x * (x ^ 2 + 1) ^ ((1 : ℝ) / 4 - 1))) x :=
    (hasDerivAt_id x).mul hp14
  have hlin : HasDerivAt (fun t : ℝ ↦ id t - ξ₁) 1 x :=
    (hasDerivAt_id x).sub_const ξ₁
  have hall := ((hterm1.const_mul ((ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4))).sub
    (hp34.const_mul (ξ₁ * (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4)))).sub hlin
  have hfn : ozawaRogersAux ξ₁ =
      (fun t : ℝ ↦ (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) * (id t * (t ^ 2 + 1) ^ ((1 : ℝ) / 4)) -
        ξ₁ * (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) * (t ^ 2 + 1) ^ ((3 : ℝ) / 4) - (id t - ξ₁)) := by
    ext t
    simp only [ozawaRogersAux, id_eq]
    ring
  rw [hfn]
  refine hall.congr_deriv ?_
  have hneg34 : (x ^ 2 + 1) ^ ((1 : ℝ) / 4 - 1) = ((x ^ 2 + 1) ^ ((3 : ℝ) / 4))⁻¹ := by
    rw [show (1 : ℝ) / 4 - 1 = -((3 : ℝ) / 4) by norm_num, Real.rpow_neg hpos.le]
  have hneg14 : (x ^ 2 + 1) ^ ((3 : ℝ) / 4 - 1) = ((x ^ 2 + 1) ^ ((1 : ℝ) / 4))⁻¹ := by
    rw [show (3 : ℝ) / 4 - 1 = -((1 : ℝ) / 4) by norm_num, Real.rpow_neg hpos.le]
  have hp1 : (x ^ 2 + 1) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hp3 : (x ^ 2 + 1) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  unfold ozawaRogersAuxDeriv
  rw [hneg34, hneg14]
  field_simp [hp1, hp3]
  ring

/-- The explicit second derivative $f''(x)$ of `ozawaRogersAux ξ₁` from Section 2:
$$f''(x) = \frac{3(\xi_1^2 + 1)^{1/4}(x^2 + 2)(\sqrt{\xi_1^2 + 1}\, x - \xi_1\sqrt{x^2 + 1})}
{4(x^2 + 1)^{7/4}}.$$ -/
def ozawaRogersAuxSecondDeriv (ξ₁ x : ℝ) : ℝ :=
  3 * (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) * (x ^ 2 + 2) *
    (Real.sqrt (ξ₁ ^ 2 + 1) * x - ξ₁ * Real.sqrt (x ^ 2 + 1)) /
    (4 * (x ^ 2 + 1) ^ ((7 : ℝ) / 4))

/-- `ozawaRogersAuxDeriv ξ₁` has derivative `ozawaRogersAuxSecondDeriv ξ₁ x` at every `x : ℝ`. -/
theorem hasDerivAt_ozawaRogersAuxDeriv (ξ₁ x : ℝ) :
    HasDerivAt (ozawaRogersAuxDeriv ξ₁) (ozawaRogersAuxSecondDeriv ξ₁ x) x := by
  have hpos : 0 < x ^ 2 + 1 := by positivity
  have hpos1 : 0 < ξ₁ ^ 2 + 1 := by positivity
  have hp14 := hasDerivAt_rpow_quad ((1 : ℝ) / 4) x
  have hp34 := hasDerivAt_rpow_quad ((3 : ℝ) / 4) x
  have hsq := hasDerivAt_sq_real x
  have hp1ne : (x ^ 2 + 1) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hp3ne : (x ^ 2 + 1) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hp7ne : (x ^ 2 + 1) ^ ((7 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hq1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4)))
      ((2 * x * (2 * (x ^ 2 + 1) ^ ((3 : ℝ) / 4)) -
        x ^ 2 * (2 * (2 * ((3 : ℝ) / 4) * x * (x ^ 2 + 1) ^ ((3 : ℝ) / 4 - 1)))) /
        (2 * (x ^ 2 + 1) ^ ((3 : ℝ) / 4)) ^ 2) x :=
    hsq.div (hp34.const_mul 2) (mul_ne_zero two_ne_zero hp3ne)
  have hq2 : HasDerivAt (fun t : ℝ ↦ id t / (2 * (t ^ 2 + 1) ^ ((1 : ℝ) / 4)))
      ((1 * (2 * (x ^ 2 + 1) ^ ((1 : ℝ) / 4)) -
        x * (2 * (2 * ((1 : ℝ) / 4) * x * (x ^ 2 + 1) ^ ((1 : ℝ) / 4 - 1)))) /
        (2 * (x ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 2) x :=
    (hasDerivAt_id x).div (hp14.const_mul 2) (mul_ne_zero two_ne_zero hp1ne)
  have hall := (((hp14.const_mul ((ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4))).add
    (hq1.const_mul ((ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4)))).sub
    (hq2.const_mul (3 * ξ₁ * (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4)))).sub_const 1
  have hfn : ozawaRogersAuxDeriv ξ₁ =
      (fun t : ℝ ↦ (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) * (t ^ 2 + 1) ^ ((1 : ℝ) / 4) +
        (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) * (t ^ 2 / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4))) -
        3 * ξ₁ * (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) *
          (id t / (2 * (t ^ 2 + 1) ^ ((1 : ℝ) / 4))) - 1) := by
    ext t
    simp only [ozawaRogersAuxDeriv, id_eq]
    ring
  rw [hfn]
  refine hall.congr_deriv ?_
  have hneg34 : (x ^ 2 + 1) ^ ((1 : ℝ) / 4 - 1) = ((x ^ 2 + 1) ^ ((3 : ℝ) / 4))⁻¹ := by
    rw [show (1 : ℝ) / 4 - 1 = -((3 : ℝ) / 4) by norm_num, Real.rpow_neg hpos.le]
  have hneg14 : (x ^ 2 + 1) ^ ((3 : ℝ) / 4 - 1) = ((x ^ 2 + 1) ^ ((1 : ℝ) / 4))⁻¹ := by
    rw [show (3 : ℝ) / 4 - 1 = -((1 : ℝ) / 4) by norm_num, Real.rpow_neg hpos.le]
  have hsum : (x ^ 2 + 1) ^ ((3 : ℝ) / 4) * (x ^ 2 + 1) ^ ((1 : ℝ) / 4) = x ^ 2 + 1 := by
    rw [← Real.rpow_add hpos]
    norm_num
  have h34_ξ : (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) =
      (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ξ₁ ^ 2 + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos1]
    norm_num
  have hsqrt_x : Real.sqrt (x ^ 2 + 1) = ((x ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((x ^ 2 + 1) ^ ((1 : ℝ) / 4)) 2,
      ← Real.rpow_mul hpos.le]
    norm_num
  have h34_x : (x ^ 2 + 1) ^ ((3 : ℝ) / 4) = ((x ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 3 := by
    rw [← Real.rpow_natCast ((x ^ 2 + 1) ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul hpos.le]
    norm_num
  have h74 : (x ^ 2 + 1) ^ ((7 : ℝ) / 4) = ((x ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 7 := by
    rw [← Real.rpow_natCast ((x ^ 2 + 1) ^ ((1 : ℝ) / 4)) 7, ← Real.rpow_mul hpos.le]
    norm_num
  have h14_pow4 : ((x ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 4 = x ^ 2 + 1 := by
    rw [← Real.rpow_natCast ((x ^ 2 + 1) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hpos.le]
    norm_num
  have ht1 : (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) * (2 * (1 / 4) * x * (x ^ 2 + 1) ^ ((1 : ℝ) / 4 - 1)) =
      (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ξ₁ ^ 2 + 1) * (2 * x * (x ^ 2 + 1)) /
        (4 * ((x ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 7) := by
    rw [hneg34, h34_ξ, h34_x]
    field_simp [hp1ne]
    rw [h14_pow4]
  have ht2 : (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) *
      ((2 * x * (2 * (x ^ 2 + 1) ^ ((3 : ℝ) / 4)) -
        x ^ 2 * (2 * (2 * ((3 : ℝ) / 4) * x * (x ^ 2 + 1) ^ ((3 : ℝ) / 4 - 1)))) /
        (2 * (x ^ 2 + 1) ^ ((3 : ℝ) / 4)) ^ 2) =
      (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ξ₁ ^ 2 + 1) * (x * (x ^ 2 + 4)) /
        (4 * ((x ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 7) := by
    rw [hneg14, h34_ξ, h34_x]
    field_simp [hp1ne]
    rw [h14_pow4]
    ring
  have ht3 : 3 * ξ₁ * (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) *
      ((1 * (2 * (x ^ 2 + 1) ^ ((1 : ℝ) / 4)) -
        x * (2 * (2 * ((1 : ℝ) / 4) * x * (x ^ 2 + 1) ^ ((1 : ℝ) / 4 - 1)))) /
        (2 * (x ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 2) =
      3 * ξ₁ * (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) * (x ^ 2 + 2) * ((x ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 2 /
        (4 * ((x ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 7) := by
    rw [hneg34, h34_x]
    field_simp [hp1ne]
    rw [h14_pow4]
    ring
  rw [ht1, ht2, ht3]
  unfold ozawaRogersAuxSecondDeriv
  rw [hsqrt_x, h74]
  have hden : 4 * ((x ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 7 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 7 hp1ne)
  field_simp [hden]
  ring

/-- Nonnegativity of $f''(x)$ for $x \geq \xi_1$. -/
theorem ozawaRogersAuxSecondDeriv_nonneg (ξ₁ x : ℝ) (hx : ξ₁ ≤ x) :
    0 ≤ ozawaRogersAuxSecondDeriv ξ₁ x := by
  unfold ozawaRogersAuxSecondDeriv
  have h1 : 0 ≤ (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) := by positivity
  have h2 : 0 ≤ x ^ 2 + 2 := by positivity
  have h3 : 0 ≤ Real.sqrt (ξ₁ ^ 2 + 1) * x - ξ₁ * Real.sqrt (x ^ 2 + 1) := by
    have hmul := mul_sqrt_le_mul_sqrt ξ₁ x hx
    rw [add_comm 1 (ξ₁ ^ 2), add_comm 1 (x ^ 2)] at hmul
    linarith
  have h4 : 0 < 4 * (x ^ 2 + 1) ^ ((7 : ℝ) / 4) := by positivity
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) h2) h3) h4.le

/-- Nonnegativity of the first derivative $f'(x)$ for $x \geq \xi_1$. -/
theorem ozawaRogersAuxDeriv_nonneg (ξ₁ x : ℝ) (hx : ξ₁ ≤ x) :
    0 ≤ ozawaRogersAuxDeriv ξ₁ x := by
  have hmono : MonotoneOn (ozawaRogersAuxDeriv ξ₁) (Ici (ξ₁ : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (ξ₁ : ℝ))
      (fun y _ ↦ (hasDerivAt_ozawaRogersAuxDeriv ξ₁ y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hasDerivAt_ozawaRogersAuxDeriv ξ₁ y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ ?_)
    rw [(hasDerivAt_ozawaRogersAuxDeriv ξ₁ y).deriv]
    have hy' : y ∈ Ioi (ξ₁ : ℝ) := by rwa [interior_Ici] at hy
    exact ozawaRogersAuxSecondDeriv_nonneg ξ₁ y hy'.le
  calc
    0 = ozawaRogersAuxDeriv ξ₁ ξ₁ := (ozawaRogersAuxDeriv_self ξ₁).symm
    _ ≤ ozawaRogersAuxDeriv ξ₁ x := hmono (show ξ₁ ∈ Ici (ξ₁ : ℝ) from le_rfl) hx hx

/-- Nonnegativity of the auxiliary function $f(\xi_2) \geq f(\xi_1) = 0$ for $\xi_2 \geq \xi_1$. -/
theorem ozawaRogersAux_nonneg {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) :
    0 ≤ ozawaRogersAux ξ₁ ξ₂ := by
  have hmono : MonotoneOn (ozawaRogersAux ξ₁) (Ici (ξ₁ : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (ξ₁ : ℝ))
      (fun y _ ↦ (hasDerivAt_ozawaRogersAux ξ₁ y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hasDerivAt_ozawaRogersAux ξ₁ y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ ?_)
    rw [(hasDerivAt_ozawaRogersAux ξ₁ y).deriv]
    have hy' : y ∈ Ioi (ξ₁ : ℝ) := by rwa [interior_Ici] at hy
    exact ozawaRogersAuxDeriv_nonneg ξ₁ y hy'.le
  calc
    0 = ozawaRogersAux ξ₁ ξ₁ := (ozawaRogersAux_self ξ₁).symm
    _ ≤ ozawaRogersAux ξ₁ ξ₂ := hmono (show ξ₁ ∈ Ici (ξ₁ : ℝ) from le_rfl) hξ hξ

/-- **Lemma `lemA` / Equation `E2` (Ozawa–Rogers elementary inequality)**:
For all real $\xi_2 \geq \xi_1$,
$$\frac{\xi_2 - \xi_1}{(1 + \xi_2^2)^{3/4}(1 + \xi_1^2)^{3/4}} \leq
\frac{\xi_2}{\sqrt{1 + \xi_2^2}} - \frac{\xi_1}{\sqrt{1 + \xi_1^2}}.$$ -/
theorem ozawa_rogers_elementary_ineq {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) :
    (ξ₂ - ξ₁) / ((1 + ξ₂ ^ 2) ^ ((3 : ℝ) / 4) * (1 + ξ₁ ^ 2) ^ ((3 : ℝ) / 4)) ≤
      ξ₂ / Real.sqrt (1 + ξ₂ ^ 2) - ξ₁ / Real.sqrt (1 + ξ₁ ^ 2) := by
  have haux := ozawaRogersAux_nonneg hξ
  unfold ozawaRogersAux at haux
  have hpos1 : 0 < ξ₁ ^ 2 + 1 := by positivity
  have hpos2 : 0 < ξ₂ ^ 2 + 1 := by positivity
  have hp1_34 : 0 < (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hpos1 _
  have hp2_34 : 0 < (ξ₂ ^ 2 + 1) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hpos2 _
  have hden : 0 < (ξ₂ ^ 2 + 1) ^ ((3 : ℝ) / 4) * (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) :=
    mul_pos hp2_34 hp1_34
  rw [add_comm 1 (ξ₁ ^ 2), add_comm 1 (ξ₂ ^ 2)]
  rw [div_le_iff₀ hden]
  have h1_split : (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) =
      (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ξ₁ ^ 2 + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos1]
    norm_num
  have h2_split : (ξ₂ ^ 2 + 1) ^ ((3 : ℝ) / 4) =
      (ξ₂ ^ 2 + 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ξ₂ ^ 2 + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos2]
    norm_num
  have hsqrt1 : Real.sqrt (ξ₁ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos1).ne'
  have hsqrt2 : Real.sqrt (ξ₂ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos2).ne'
  calc
    ξ₂ - ξ₁ ≤ (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4) * ξ₂ * (ξ₂ ^ 2 + 1) ^ ((1 : ℝ) / 4) -
        ξ₁ * (ξ₁ ^ 2 + 1) ^ ((1 : ℝ) / 4) * (ξ₂ ^ 2 + 1) ^ ((3 : ℝ) / 4) := by linarith
    _ = (ξ₂ / Real.sqrt (ξ₂ ^ 2 + 1) - ξ₁ / Real.sqrt (ξ₁ ^ 2 + 1)) *
        ((ξ₂ ^ 2 + 1) ^ ((3 : ℝ) / 4) * (ξ₁ ^ 2 + 1) ^ ((3 : ℝ) / 4)) := by
      rw [h1_split, h2_split]
      field_simp [hsqrt1, hsqrt2]

end Section2

section Section3

/-- The auxiliary function of Section 3 for testing optimality of the exponent `3 / 4`:
$$f(x) = C\left(x(\xi_1^2+1)^\alpha(x^2+1)^{\alpha-1/2} -
\xi_1(\xi_1^2+1)^{\alpha-1/2}(x^2+1)^\alpha\right) - (x - \xi_1).$$ -/
def optimalityAux (α C ξ₁ x : ℝ) : ℝ :=
  C * (x * (ξ₁ ^ 2 + 1) ^ α * (x ^ 2 + 1) ^ (α - 1 / 2) -
    ξ₁ * (ξ₁ ^ 2 + 1) ^ (α - 1 / 2) * (x ^ 2 + 1) ^ α) - (x - ξ₁)

/-- `optimalityAux α C ξ₁` vanishes at `x = ξ₁`. -/
@[simp]
theorem optimalityAux_self (α C ξ₁ : ℝ) : optimalityAux α C ξ₁ ξ₁ = 0 := by
  simp only [optimalityAux, sub_self, sub_zero]
  ring

/-- The explicit first derivative $f'(x)$ of `optimalityAux α C ξ₁` from Section 3:
$$f'(x) = C\Bigl(2\alpha x(\xi_1^2 + 1)^{\alpha - 1/2}(x^2 + 1)^{\alpha - 3/2}
(\sqrt{\xi_1^2 + 1}\, x - \xi_1\sqrt{x^2 + 1}) +
(\xi_1^2 + 1)^\alpha (x^2 + 1)^{\alpha - 3/2}\Bigr) - 1.$$ -/
def optimalityAuxDeriv (α C ξ₁ x : ℝ) : ℝ :=
  C * (2 * α * x * (ξ₁ ^ 2 + 1) ^ (α - 1 / 2) * (x ^ 2 + 1) ^ (α - 3 / 2) *
      (Real.sqrt (ξ₁ ^ 2 + 1) * x - ξ₁ * Real.sqrt (x ^ 2 + 1)) +
    (ξ₁ ^ 2 + 1) ^ α * (x ^ 2 + 1) ^ (α - 3 / 2)) - 1

/-- `optimalityAuxDeriv α C ξ₁` at `x = ξ₁` equals $C(\xi_1^2 + 1)^{2\alpha - 3/2} - 1$. -/
@[simp]
theorem optimalityAuxDeriv_self (α C ξ₁ : ℝ) :
    optimalityAuxDeriv α C ξ₁ ξ₁ = C * (ξ₁ ^ 2 + 1) ^ (2 * α - 3 / 2) - 1 := by
  have hpos : 0 < ξ₁ ^ 2 + 1 := by positivity
  unfold optimalityAuxDeriv
  rw [mul_comm (Real.sqrt (ξ₁ ^ 2 + 1)) ξ₁, sub_self, mul_zero, zero_add,
    ← Real.rpow_add hpos, show α + (α - 3 / 2) = 2 * α - 3 / 2 by ring]

/-- `optimalityAux α C ξ₁` has derivative `optimalityAuxDeriv α C ξ₁ x` at every `x : ℝ`. -/
theorem hasDerivAt_optimalityAux (α C ξ₁ x : ℝ) :
    HasDerivAt (optimalityAux α C ξ₁) (optimalityAuxDeriv α C ξ₁ x) x := by
  have hpos : 0 < x ^ 2 + 1 := by positivity
  have hpos1 : 0 < ξ₁ ^ 2 + 1 := by positivity
  have hpa := hasDerivAt_rpow_quad α x
  have hpah := hasDerivAt_rpow_quad (α - 1 / 2) x
  have hterm1 : HasDerivAt (fun t : ℝ ↦ id t * (t ^ 2 + 1) ^ (α - 1 / 2))
      (1 * (x ^ 2 + 1) ^ (α - 1 / 2) +
        x * (2 * (α - 1 / 2) * x * (x ^ 2 + 1) ^ (α - 1 / 2 - 1))) x :=
    (hasDerivAt_id x).mul hpah
  have hlin : HasDerivAt (fun t : ℝ ↦ id t - ξ₁) 1 x :=
    (hasDerivAt_id x).sub_const ξ₁
  have hall := (((hterm1.const_mul ((ξ₁ ^ 2 + 1) ^ α)).sub
    (hpa.const_mul (ξ₁ * (ξ₁ ^ 2 + 1) ^ (α - 1 / 2)))).const_mul C).sub hlin
  have hfn : optimalityAux α C ξ₁ =
      (fun t : ℝ ↦ C * ((ξ₁ ^ 2 + 1) ^ α * (id t * (t ^ 2 + 1) ^ (α - 1 / 2)) -
        ξ₁ * (ξ₁ ^ 2 + 1) ^ (α - 1 / 2) * (t ^ 2 + 1) ^ α) - (id t - ξ₁)) := by
    ext t
    simp only [optimalityAux, id_eq]
    ring
  rw [hfn]
  refine hall.congr_deriv ?_
  have hx1 : (x ^ 2 + 1) ^ (α - 1 / 2) = (x ^ 2 + 1) ^ (α - 3 / 2) * (x ^ 2 + 1) := by
    rw [← Real.rpow_add_one hpos.ne']
    congr 1
    ring
  have hx2 : (x ^ 2 + 1) ^ (α - 1 / 2 - 1) = (x ^ 2 + 1) ^ (α - 3 / 2) := by
    congr 1
    ring
  have hx3 : (x ^ 2 + 1) ^ (α - 1) = (x ^ 2 + 1) ^ (α - 3 / 2) * Real.sqrt (x ^ 2 + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
    congr 1
    ring
  have hξ1 : (ξ₁ ^ 2 + 1) ^ α = (ξ₁ ^ 2 + 1) ^ (α - 1 / 2) * Real.sqrt (ξ₁ ^ 2 + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos1]
    congr 1
    ring
  unfold optimalityAuxDeriv
  rw [hx1, hx2, hx3, hξ1]
  ring

/-- Derivative of `optimalityAux α C ξ₁` at `x = ξ₁` equals $C(\xi_1^2 + 1)^{2\alpha - 3/2} - 1$. -/
theorem hasDerivAt_optimalityAux_self (α C ξ₁ : ℝ) :
    HasDerivAt (optimalityAux α C ξ₁) (C * (ξ₁ ^ 2 + 1) ^ (2 * α - 3 / 2) - 1) ξ₁ :=
  (hasDerivAt_optimalityAux α C ξ₁ ξ₁).congr_deriv (optimalityAuxDeriv_self α C ξ₁)

/-- For $\alpha < 3 / 4$, $\lim_{\xi_1 \to +\infty} (C(\xi_1^2 + 1)^{2\alpha - 3/2} - 1) = -1$. -/
theorem tendsto_optimalityAuxDeriv_self_atTop {α : ℝ} (hα : α < 3 / 4) (C : ℝ) :
    Tendsto (fun ξ₁ : ℝ ↦ C * (ξ₁ ^ 2 + 1) ^ (2 * α - 3 / 2) - 1) atTop (𝓝 (-1)) := by
  have hexp : 2 * α - 3 / 2 < 0 := by linarith
  have hquad : Tendsto (fun ξ₁ : ℝ ↦ ξ₁ ^ 2 + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_pow_atTop (by norm_num))
  have hrpow : Tendsto (fun ξ₁ : ℝ ↦ (ξ₁ ^ 2 + 1) ^ (2 * α - 3 / 2)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp hquad
    refine h.congr fun ξ₁ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [neg_neg]
  simpa using (hrpow.const_mul C).sub_const 1

/-- For any exponent $\alpha < 3/4$ and any constant $C \in \mathbb{R}$, there exist
$\xi_1 < \xi_2$ in $\mathbb{R}$ violating the Ozawa–Rogers inequality with exponent $\alpha$ and
constant $C$. -/
theorem ozawa_rogers_exponent_lt_three_fourths_fails {α : ℝ} (hα : α < 3 / 4) (C : ℝ) :
    ∃ ξ₁ ξ₂ : ℝ, ξ₁ < ξ₂ ∧
      C * (ξ₂ / Real.sqrt (1 + ξ₂ ^ 2) - ξ₁ / Real.sqrt (1 + ξ₁ ^ 2)) <
        (ξ₂ - ξ₁) / ((1 + ξ₂ ^ 2) ^ α * (1 + ξ₁ ^ 2) ^ α) := by
  have hlim := tendsto_optimalityAuxDeriv_self_atTop hα C
  obtain ⟨ξ₁, hderiv_neg⟩ :=
    (hlim.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).exists
  have hd := hasDerivAt_optimalityAux_self α C ξ₁
  have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ hx ↦ ne_of_gt hx
  have hslope := hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub)
  obtain ⟨t, ht_neg, ht_pos⟩ :=
    ((hslope.eventually (gt_mem_nhds hderiv_neg)).and self_mem_nhdsWithin).exists
  have hf_neg : optimalityAux α C ξ₁ (ξ₁ + t) < 0 := by
    rw [optimalityAux_self, sub_zero, smul_eq_mul] at ht_neg
    have hmul := (inv_mul_lt_iff₀ ht_pos).mp ht_neg
    rwa [mul_zero] at hmul
  refine ⟨ξ₁, ξ₁ + t, by linarith, ?_⟩
  set ξ₂ := ξ₁ + t
  unfold optimalityAux at hf_neg
  have hpos1 : 0 < ξ₁ ^ 2 + 1 := by positivity
  have hpos2 : 0 < ξ₂ ^ 2 + 1 := by positivity
  have hp1_a : 0 < (ξ₁ ^ 2 + 1) ^ α := Real.rpow_pos_of_pos hpos1 _
  have hp2_a : 0 < (ξ₂ ^ 2 + 1) ^ α := Real.rpow_pos_of_pos hpos2 _
  have hden : 0 < (ξ₂ ^ 2 + 1) ^ α * (ξ₁ ^ 2 + 1) ^ α := mul_pos hp2_a hp1_a
  rw [add_comm 1 (ξ₁ ^ 2), add_comm 1 (ξ₂ ^ 2)]
  rw [lt_div_iff₀ hden]
  have h1_split : (ξ₁ ^ 2 + 1) ^ α =
      (ξ₁ ^ 2 + 1) ^ (α - 1 / 2) * Real.sqrt (ξ₁ ^ 2 + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos1]
    congr 1
    ring
  have h2_split : (ξ₂ ^ 2 + 1) ^ α =
      (ξ₂ ^ 2 + 1) ^ (α - 1 / 2) * Real.sqrt (ξ₂ ^ 2 + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos2]
    congr 1
    ring
  have hsqrt1 : Real.sqrt (ξ₁ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos1).ne'
  have hsqrt2 : Real.sqrt (ξ₂ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos2).ne'
  have hrew : C * (ξ₂ / Real.sqrt (ξ₂ ^ 2 + 1) - ξ₁ / Real.sqrt (ξ₁ ^ 2 + 1)) *
      ((ξ₂ ^ 2 + 1) ^ α * (ξ₁ ^ 2 + 1) ^ α) =
      C * (ξ₂ * (ξ₁ ^ 2 + 1) ^ α * (ξ₂ ^ 2 + 1) ^ (α - 1 / 2) -
        ξ₁ * (ξ₁ ^ 2 + 1) ^ (α - 1 / 2) * (ξ₂ ^ 2 + 1) ^ α) := by
    rw [h1_split, h2_split]
    field_simp [hsqrt1, hsqrt2]
  linarith

/-- Monotonicity extension of Lemma `lemA`: for every exponent $\alpha \geq 3 / 4$ and all real
$\xi_1 \leq \xi_2$, the Ozawa–Rogers inequality holds with exponent $\alpha$. -/
theorem ozawa_rogers_elementary_ineq_of_ge {α : ℝ} (hα : 3 / 4 ≤ α)
    {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) :
    (ξ₂ - ξ₁) / ((1 + ξ₂ ^ 2) ^ α * (1 + ξ₁ ^ 2) ^ α) ≤
      ξ₂ / Real.sqrt (1 + ξ₂ ^ 2) - ξ₁ / Real.sqrt (1 + ξ₁ ^ 2) := by
  have h1_ge : 1 ≤ 1 + ξ₁ ^ 2 := by linarith [sq_nonneg ξ₁]
  have h2_ge : 1 ≤ 1 + ξ₂ ^ 2 := by linarith [sq_nonneg ξ₂]
  have h1_le : (1 + ξ₁ ^ 2) ^ ((3 : ℝ) / 4) ≤ (1 + ξ₁ ^ 2) ^ α :=
    Real.rpow_le_rpow_of_exponent_le h1_ge hα
  have h2_le : (1 + ξ₂ ^ 2) ^ ((3 : ℝ) / 4) ≤ (1 + ξ₂ ^ 2) ^ α :=
    Real.rpow_le_rpow_of_exponent_le h2_ge hα
  have h1_pos : 0 < (1 + ξ₁ ^ 2) ^ ((3 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (one_add_sq_pos ξ₁) _
  have h2_pos : 0 < (1 + ξ₂ ^ 2) ^ ((3 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (one_add_sq_pos ξ₂) _
  have hden_le : (1 + ξ₂ ^ 2) ^ ((3 : ℝ) / 4) * (1 + ξ₁ ^ 2) ^ ((3 : ℝ) / 4) ≤
      (1 + ξ₂ ^ 2) ^ α * (1 + ξ₁ ^ 2) ^ α :=
    mul_le_mul h2_le h1_le h1_pos.le (h2_pos.le.trans h2_le)
  have hfrac : (ξ₂ - ξ₁) / ((1 + ξ₂ ^ 2) ^ α * (1 + ξ₁ ^ 2) ^ α) ≤
      (ξ₂ - ξ₁) / ((1 + ξ₂ ^ 2) ^ ((3 : ℝ) / 4) * (1 + ξ₁ ^ 2) ^ ((3 : ℝ) / 4)) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hξ) (mul_pos h2_pos h1_pos) hden_le
  exact hfrac.trans (ozawa_rogers_elementary_ineq hξ)

/-- **Proposition `remark1` (Optimality of exponent `3 / 4`)**:
The Ozawa–Rogers elementary inequality with exponent $\alpha \in \mathbb{R}$ holds for all real
$\xi_1 \leq \xi_2$ if and only if $\alpha \geq 3 / 4$. -/
theorem ozawa_rogers_exponent_optimal {α : ℝ} :
    (∀ ξ₁ ξ₂ : ℝ, ξ₁ ≤ ξ₂ →
      (ξ₂ - ξ₁) / ((1 + ξ₂ ^ 2) ^ α * (1 + ξ₁ ^ 2) ^ α) ≤
        ξ₂ / Real.sqrt (1 + ξ₂ ^ 2) - ξ₁ / Real.sqrt (1 + ξ₁ ^ 2)) ↔
      3 / 4 ≤ α := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨ξ₁, ξ₂, hltξ, hfail⟩ :=
      ozawa_rogers_exponent_lt_three_fourths_fails (not_le.mp hlt) 1
    rw [one_mul] at hfail
    linarith [h ξ₁ ξ₂ hltξ.le]
  · intro hα ξ₁ ξ₂ hξ
    exact ozawa_rogers_elementary_ineq_of_ge hα hξ

/-- **Proposition `remark1` (Constant-explicit optimality of exponent `3 / 4`)**:
For any constant $C \geq 1$, the Ozawa–Rogers inequality with exponent $\alpha \in \mathbb{R}$
and right-hand side multiplied by $C$ holds for all real $\xi_1 \leq \xi_2$ if and only if
$\alpha \geq 3 / 4$. -/
theorem ozawa_rogers_exponent_optimal_of_one_le {α C : ℝ} (hC : 1 ≤ C) :
    (∀ ξ₁ ξ₂ : ℝ, ξ₁ ≤ ξ₂ →
      (ξ₂ - ξ₁) / ((1 + ξ₂ ^ 2) ^ α * (1 + ξ₁ ^ 2) ^ α) ≤
        C * (ξ₂ / Real.sqrt (1 + ξ₂ ^ 2) - ξ₁ / Real.sqrt (1 + ξ₁ ^ 2))) ↔
      3 / 4 ≤ α := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨ξ₁, ξ₂, hltξ, hfail⟩ :=
      ozawa_rogers_exponent_lt_three_fourths_fails (not_le.mp hlt) C
    linarith [h ξ₁ ξ₂ hltξ.le]
  · intro hα ξ₁ ξ₂ hξ
    have hineq := ozawa_rogers_elementary_ineq_of_ge hα hξ
    have hlhs : 0 ≤ (ξ₂ - ξ₁) / ((1 + ξ₂ ^ 2) ^ α * (1 + ξ₁ ^ 2) ^ α) :=
      div_nonneg (sub_nonneg.mpr hξ) (by positivity)
    exact hineq.trans (le_mul_of_one_le_left (hlhs.trans hineq) hC)

private lemma tendsto_unitSlope_sub_div_sqrt_atTop (ξ₁ : ℝ) :
    Tendsto (fun ξ₂ : ℝ ↦ unitSlope ξ₂ - ξ₁ / Real.sqrt (1 + ξ₂ ^ 2)) atTop (𝓝 1) := by
  have hsqrt : Tendsto (fun ξ₂ : ℝ ↦ Real.sqrt (1 + ξ₂ ^ 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num)))
  have hsub : Tendsto (fun ξ₂ : ℝ ↦ unitSlope ξ₂ - ξ₁ / Real.sqrt (1 + ξ₂ ^ 2)) atTop (𝓝 (1 - 0)) :=
    tendsto_unitSlope_atTop.sub ((tendsto_const_nhds (x := ξ₁)).div_atTop hsqrt)
  simpa using hsub

/-- Footnote 3 limit (for $\alpha > 1/2$): for fixed $\xi_1 \in \mathbb{R}$,
$$\lim_{\xi_2 \to +\infty} \frac{\xi_2 - \xi_1}{(1 + \xi_2^2)^\alpha (1 + \xi_1^2)^\alpha} = 0.$$ -/
theorem tendsto_ozawa_rogers_lhs_atTop_of_gt_half {α : ℝ} (hα : 1 / 2 < α) (ξ₁ : ℝ) :
    Tendsto (fun ξ₂ : ℝ ↦ (ξ₂ - ξ₁) / ((1 + ξ₂ ^ 2) ^ α * (1 + ξ₁ ^ 2) ^ α)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun ξ₂ : ℝ ↦ (1 + ξ₂ ^ 2) ^ (α - 1 / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < α - 1 / 2)).comp
      (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num)))
  have hc : 0 < (1 + ξ₁ ^ 2) ^ α := Real.rpow_pos_of_pos (one_add_sq_pos ξ₁) α
  have hden : Tendsto (fun ξ₂ : ℝ ↦ (1 + ξ₂ ^ 2) ^ (α - 1 / 2) * (1 + ξ₁ ^ 2) ^ α)
      atTop atTop := hpow.atTop_mul_const hc
  have hlim : Tendsto (fun ξ₂ : ℝ ↦
      (unitSlope ξ₂ - ξ₁ / Real.sqrt (1 + ξ₂ ^ 2)) /
        ((1 + ξ₂ ^ 2) ^ (α - 1 / 2) * (1 + ξ₁ ^ 2) ^ α)) atTop (𝓝 0) :=
    (tendsto_unitSlope_sub_div_sqrt_atTop ξ₁).div_atTop hden
  refine hlim.congr fun ξ₂ ↦ ?_
  have hpos2 : 0 < 1 + ξ₂ ^ 2 := one_add_sq_pos ξ₂
  have hsplit : (1 + ξ₂ ^ 2) ^ α = Real.sqrt (1 + ξ₂ ^ 2) * (1 + ξ₂ ^ 2) ^ (α - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos2]
    congr 1
    ring
  rw [hsplit, unitSlope_def, sub_div, div_div]
  ring

/-- Footnote 3 boundary limit ($\alpha = 1/2$): for fixed $\xi_1 \in \mathbb{R}$,
$$\lim_{\xi_2 \to +\infty} \frac{\xi_2 - \xi_1}{(1 + \xi_2^2)^{1/2} (1 + \xi_1^2)^{1/2}} =
\frac{1}{\sqrt{1 + \xi_1^2}}.$$ -/
theorem tendsto_ozawa_rogers_lhs_atTop_half (ξ₁ : ℝ) :
    Tendsto (fun ξ₂ : ℝ ↦
      (ξ₂ - ξ₁) / ((1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2) * (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2)))
      atTop (𝓝 (1 / Real.sqrt (1 + ξ₁ ^ 2))) := by
  have hlim := (tendsto_unitSlope_sub_div_sqrt_atTop ξ₁).div_const (Real.sqrt (1 + ξ₁ ^ 2))
  refine hlim.congr fun ξ₂ ↦ ?_
  rw [← Real.sqrt_eq_rpow (1 + ξ₂ ^ 2), ← Real.sqrt_eq_rpow (1 + ξ₁ ^ 2), unitSlope_def,
    sub_div, div_div]
  ring

/-- Footnote 3 observation: for $\alpha < 1/2$, the inequality already fails as
$\xi_2 \to +\infty$ with $\xi_1 = 0$ (for any constant $C \in \mathbb{R}$). -/
theorem ozawa_rogers_exponent_lt_half_fails {α : ℝ} (hα : α < 1 / 2) (C : ℝ) :
    ∃ ξ₁ ξ₂ : ℝ, ξ₁ < ξ₂ ∧
      C * (ξ₂ / Real.sqrt (1 + ξ₂ ^ 2) - ξ₁ / Real.sqrt (1 + ξ₁ ^ 2)) <
        (ξ₂ - ξ₁) / ((1 + ξ₂ ^ 2) ^ α * (1 + ξ₁ ^ 2) ^ α) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ (1 / 2 - α)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 / 2 - α)).comp
      (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num)))
  have hbound : Tendsto (fun x : ℝ ↦ (|C| + 1) / (1 + x ^ 2) ^ (1 / 2 - α)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  obtain ⟨R, hR_pos, hR_lt⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hbound.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨0, R, hR_pos, ?_⟩
  have hp : 0 < 1 + R ^ 2 := one_add_sq_pos R
  have hs : 0 < Real.sqrt (1 + R ^ 2) := sqrt_one_add_sq_pos R
  have hrpow_pos : 0 < (1 + R ^ 2) ^ α := Real.rpow_pos_of_pos hp α
  have hsplit : (1 + R ^ 2) ^ (1 / 2 - α) * (1 + R ^ 2) ^ α = Real.sqrt (1 + R ^ 2) := by
    rw [← Real.rpow_add hp, Real.sqrt_eq_rpow]
    congr 1
    ring
  have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [h0, add_zero, Real.sqrt_one, zero_div, sub_zero, Real.one_rpow, mul_one, sub_zero]
  rw [lt_div_iff₀ hrpow_pos, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ hs]
  have hC_le : C ≤ |C| + 1 := by linarith [le_abs_self C]
  have hC_mul : C * (R * (1 + R ^ 2) ^ α) ≤ (|C| + 1) * (R * (1 + R ^ 2) ^ α) :=
    mul_le_mul_of_nonneg_right hC_le (mul_pos hR_pos hrpow_pos).le
  have hdiv := (div_lt_one (Real.rpow_pos_of_pos hp (1 / 2 - α))).mp hR_lt
  have hmul : (|C| + 1) * (R * (1 + R ^ 2) ^ α) <
      R * (1 + R ^ 2) ^ α * (1 + R ^ 2) ^ (1 / 2 - α) := by
    have hlt := mul_lt_mul_of_pos_right hdiv (mul_pos hR_pos hrpow_pos)
    linarith
  calc
    C * R * (1 + R ^ 2) ^ α = C * (R * (1 + R ^ 2) ^ α) := by ring
    _ ≤ (|C| + 1) * (R * (1 + R ^ 2) ^ α) := hC_mul
    _ < R * (1 + R ^ 2) ^ α * (1 + R ^ 2) ^ (1 / 2 - α) := hmul
    _ = R * ((1 + R ^ 2) ^ (1 / 2 - α) * (1 + R ^ 2) ^ α) := by ring
    _ = R * Real.sqrt (1 + R ^ 2) := by rw [hsplit]

end Section3

section Section5

/-- The auxiliary concave function of Section 5 of Chen–Huang–Xu (`arXiv:2305.12339`):
$$f(x) = -\sqrt{\xi_1^2 + 1}\sqrt{x^2 + 1} - \xi_1\sqrt{x^2 + 1} +
\sqrt{\xi_1^2 + 1}\, x + \xi_1 x + 1.$$ -/
def kgUnitAux (ξ₁ x : ℝ) : ℝ :=
  -Real.sqrt (ξ₁ ^ 2 + 1) * Real.sqrt (x ^ 2 + 1) -
    ξ₁ * Real.sqrt (x ^ 2 + 1) + Real.sqrt (ξ₁ ^ 2 + 1) * x + ξ₁ * x + 1

/-- `kgUnitAux ξ₁` vanishes at `x = ξ₁`. -/
@[simp]
theorem kgUnitAux_self (ξ₁ : ℝ) : kgUnitAux ξ₁ ξ₁ = 0 := by
  unfold kgUnitAux
  have hsq : Real.sqrt (ξ₁ ^ 2 + 1) * Real.sqrt (ξ₁ ^ 2 + 1) = ξ₁ ^ 2 + 1 :=
    Real.mul_self_sqrt (by positivity)
  linear_combination -hsq

/-- The explicit first derivative $f'(x)$ of `kgUnitAux ξ₁` from Section 5:
$$f'(x) = \frac{(\sqrt{\xi_1^2 + 1} + \xi_1)(\sqrt{x^2 + 1} - x)}{\sqrt{x^2 + 1}}.$$ -/
def kgUnitAuxDeriv (ξ₁ x : ℝ) : ℝ :=
  (Real.sqrt (ξ₁ ^ 2 + 1) + ξ₁) * (Real.sqrt (x ^ 2 + 1) - x) / Real.sqrt (x ^ 2 + 1)

/-- `kgUnitAux ξ₁` has derivative `kgUnitAuxDeriv ξ₁ x` at every `x : ℝ`. -/
theorem hasDerivAt_kgUnitAux (ξ₁ x : ℝ) :
    HasDerivAt (kgUnitAux ξ₁) (kgUnitAuxDeriv ξ₁ x) x := by
  have hpos : 0 < x ^ 2 + 1 := by positivity
  have hsq := hasDerivAt_sqrt_quad x
  have hall := ((((hsq.const_mul (-Real.sqrt (ξ₁ ^ 2 + 1))).sub (hsq.const_mul ξ₁)).add
    ((hasDerivAt_id x).const_mul (Real.sqrt (ξ₁ ^ 2 + 1)))).add
    ((hasDerivAt_id x).const_mul ξ₁)).add_const 1
  have hfn : kgUnitAux ξ₁ =
      (fun t : ℝ ↦ -Real.sqrt (ξ₁ ^ 2 + 1) * Real.sqrt (t ^ 2 + 1) -
        ξ₁ * Real.sqrt (t ^ 2 + 1) + Real.sqrt (ξ₁ ^ 2 + 1) * id t + ξ₁ * id t + 1) := rfl
  rw [hfn]
  refine hall.congr_deriv ?_
  have hrt : Real.sqrt (x ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  unfold kgUnitAuxDeriv
  field_simp [hrt]
  ring

/-- `kgUnitAuxDeriv ξ₁` at `x = ξ₁` equals $1 / \sqrt{\xi_1^2 + 1}$. -/
theorem kgUnitAuxDeriv_self (ξ₁ : ℝ) :
    kgUnitAuxDeriv ξ₁ ξ₁ = 1 / Real.sqrt (ξ₁ ^ 2 + 1) := by
  unfold kgUnitAuxDeriv
  have hsq : Real.sqrt (ξ₁ ^ 2 + 1) * Real.sqrt (ξ₁ ^ 2 + 1) = ξ₁ ^ 2 + 1 :=
    Real.mul_self_sqrt (by positivity)
  have hnum : (Real.sqrt (ξ₁ ^ 2 + 1) + ξ₁) * (Real.sqrt (ξ₁ ^ 2 + 1) - ξ₁) = 1 := by
    linear_combination hsq
  rw [hnum]

/-- The explicit second derivative $f''(x)$ of `kgUnitAux ξ₁` from Section 5:
$$f''(x) = \frac{-\sqrt{\xi_1^2 + 1} - \xi_1}{(x^2 + 1)^{3/2}}.$$ -/
def kgUnitAuxSecondDeriv (ξ₁ x : ℝ) : ℝ :=
  (-Real.sqrt (ξ₁ ^ 2 + 1) - ξ₁) / (x ^ 2 + 1) ^ ((3 : ℝ) / 2)

/-- `kgUnitAuxDeriv ξ₁` has derivative `kgUnitAuxSecondDeriv ξ₁ x` at every `x : ℝ`. -/
theorem hasDerivAt_kgUnitAuxDeriv (ξ₁ x : ℝ) :
    HasDerivAt (kgUnitAuxDeriv ξ₁) (kgUnitAuxSecondDeriv ξ₁ x) x := by
  have hrew : kgUnitAuxDeriv ξ₁ = fun t : ℝ ↦
      (Real.sqrt (ξ₁ ^ 2 + 1) + ξ₁) * (1 - unitSlope t) := by
    ext t
    have ht : Real.sqrt (t ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    unfold kgUnitAuxDeriv unitSlope
    rw [add_comm 1 (t ^ 2)]
    field_simp [ht]
  rw [hrew]
  have hd := ((hasDerivAt_unitSlope x).const_sub 1).const_mul (Real.sqrt (ξ₁ ^ 2 + 1) + ξ₁)
  refine hd.congr_deriv ?_
  unfold kgUnitAuxSecondDeriv
  rw [add_comm 1 (x ^ 2)]
  ring

/-- Positivity of $\sqrt{\xi_1^2 + 1} + \xi_1$ for every $\xi_1 \in \mathbb{R}$. -/
theorem sqrt_sq_add_one_add_pos (ξ₁ : ℝ) : 0 < Real.sqrt (ξ₁ ^ 2 + 1) + ξ₁ := by
  have h := abs_lt_sqrt_one_add_sq ξ₁
  rw [add_comm 1 (ξ₁ ^ 2)] at h
  linarith [(abs_lt.mp h).1]

/-- Nonpositivity of $f''(x)$ for all $x \in \mathbb{R}$. -/
theorem kgUnitAuxSecondDeriv_nonpos (ξ₁ x : ℝ) :
    kgUnitAuxSecondDeriv ξ₁ x ≤ 0 := by
  unfold kgUnitAuxSecondDeriv
  have hnum : -Real.sqrt (ξ₁ ^ 2 + 1) - ξ₁ ≤ 0 := by
    linarith [sqrt_sq_add_one_add_pos ξ₁]
  have hden : 0 < (x ^ 2 + 1) ^ ((3 : ℝ) / 2) := by positivity
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

/-- Limit of $f'(x)$ as $x \to +\infty$ is $0$. -/
theorem tendsto_kgUnitAuxDeriv_atTop (ξ₁ : ℝ) :
    Tendsto (kgUnitAuxDeriv ξ₁) atTop (𝓝 0) := by
  have hrew : kgUnitAuxDeriv ξ₁ = fun t : ℝ ↦
      (Real.sqrt (ξ₁ ^ 2 + 1) + ξ₁) * (1 - unitSlope t) := by
    ext t
    have ht : Real.sqrt (t ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    unfold kgUnitAuxDeriv unitSlope
    rw [add_comm 1 (t ^ 2)]
    field_simp [ht]
  rw [hrew]
  have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - unitSlope t) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub tendsto_unitSlope_atTop
  simpa using h1.const_mul (Real.sqrt (ξ₁ ^ 2 + 1) + ξ₁)

/-- Nonnegativity of $f'(x)$ for all $x \in \mathbb{R}$ (and in particular for $x \geq \xi_1$). -/
theorem kgUnitAuxDeriv_nonneg (ξ₁ x : ℝ) : 0 ≤ kgUnitAuxDeriv ξ₁ x := by
  have hanti : Antitone (kgUnitAuxDeriv ξ₁) := by
    refine antitone_of_deriv_nonpos
      (fun y ↦ (hasDerivAt_kgUnitAuxDeriv ξ₁ y).differentiableAt) (fun y ↦ ?_)
    rw [(hasDerivAt_kgUnitAuxDeriv ξ₁ y).deriv]
    exact kgUnitAuxSecondDeriv_nonpos ξ₁ y
  exact le_of_tendsto (tendsto_kgUnitAuxDeriv_atTop ξ₁)
    ((eventually_ge_atTop x).mono fun y hy ↦ hanti hy)

/-- Nonnegativity of the auxiliary function $f(\xi_2) \geq f(\xi_1) = 0$ for $\xi_2 \geq \xi_1$. -/
theorem kgUnitAux_nonneg {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) : 0 ≤ kgUnitAux ξ₁ ξ₂ := by
  have hmono : Monotone (kgUnitAux ξ₁) := by
    refine monotone_of_deriv_nonneg
      (fun y ↦ (hasDerivAt_kgUnitAux ξ₁ y).differentiableAt) (fun y ↦ ?_)
    rw [(hasDerivAt_kgUnitAux ξ₁ y).deriv]
    exact kgUnitAuxDeriv_nonneg ξ₁ y
  calc
    0 = kgUnitAux ξ₁ ξ₁ := (kgUnitAux_self ξ₁).symm
    _ ≤ kgUnitAux ξ₁ ξ₂ := hmono hξ

/-- **Lemma `lemKGunit` / Equation `E5`**:
For all real $\xi_2 \geq \xi_1$,
$$\frac{\xi_2}{\sqrt{1 + \xi_2^2}} - \frac{\xi_1}{\sqrt{1 + \xi_1^2}} \geq
1 - \frac{1 + \xi_1 \xi_2}{\sqrt{1 + \xi_1^2}\sqrt{1 + \xi_2^2}}.$$ -/
theorem kg_unit_vector_ineq {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) :
    1 - (1 + ξ₁ * ξ₂) / (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) ≤
      ξ₂ / Real.sqrt (1 + ξ₂ ^ 2) - ξ₁ / Real.sqrt (1 + ξ₁ ^ 2) := by
  have haux := kgUnitAux_nonneg hξ
  unfold kgUnitAux at haux
  have hpos1 : 0 < 1 + ξ₁ ^ 2 := one_add_sq_pos ξ₁
  have hpos2 : 0 < 1 + ξ₂ ^ 2 := one_add_sq_pos ξ₂
  have hs1 : Real.sqrt (1 + ξ₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos1).ne'
  have hs2 : Real.sqrt (1 + ξ₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos2).ne'
  have hden : 0 < Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr hpos1) (Real.sqrt_pos.mpr hpos2)
  have hr1 : Real.sqrt (ξ₁ ^ 2 + 1) = Real.sqrt (1 + ξ₁ ^ 2) := by rw [add_comm]
  have hr2 : Real.sqrt (ξ₂ ^ 2 + 1) = Real.sqrt (1 + ξ₂ ^ 2) := by rw [add_comm]
  rw [hr1, hr2] at haux
  have hrew1 : 1 - (1 + ξ₁ * ξ₂) / (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) =
      (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2) - 1 - ξ₁ * ξ₂) /
        (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) := by
    field_simp [hs1, hs2]
    ring
  have hrew2 : ξ₂ / Real.sqrt (1 + ξ₂ ^ 2) - ξ₁ / Real.sqrt (1 + ξ₁ ^ 2) =
      (Real.sqrt (1 + ξ₁ ^ 2) * ξ₂ - ξ₁ * Real.sqrt (1 + ξ₂ ^ 2)) /
        (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) := by
    field_simp [hs1, hs2]
  rw [hrew1, hrew2]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- The unit vector $(1, \xi) / \sqrt{1 + \xi^2} \in \mathbb{R}^2$ associated with frequency
$\xi \in \mathbb{R}$. -/
def kgUnitVec (ξ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / Real.sqrt (1 + ξ ^ 2), ξ / Real.sqrt (1 + ξ ^ 2)]

/-- `kgUnitVec ξ` has unit Euclidean norm. -/
theorem norm_kgUnitVec (ξ : ℝ) : ‖kgUnitVec ξ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [kgUnitVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (one_add_sq_pos ξ).le]
  have hsum : 1 / (1 + ξ ^ 2) + ξ ^ 2 / (1 + ξ ^ 2) = 1 := by
    rw [← add_div, div_self (one_add_sq_pos ξ).ne']
  rw [hsum, Real.sqrt_one]

/-- Euclidean inner product of `kgUnitVec ξ₁` and `kgUnitVec ξ₂`. -/
theorem inner_kgUnitVec (ξ₁ ξ₂ : ℝ) :
    ⟪kgUnitVec ξ₁, kgUnitVec ξ₂⟫_ℝ =
      (1 + ξ₁ * ξ₂) / (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) := by
  simp only [kgUnitVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
  ring

/-- The Euclidean inner product of two Klein–Gordon unit vectors is at most `1`. -/
theorem inner_kgUnitVec_le_one (ξ₁ ξ₂ : ℝ) : ⟪kgUnitVec ξ₁, kgUnitVec ξ₂⟫_ℝ ≤ 1 := by
  have hcs := real_inner_le_norm (kgUnitVec ξ₁) (kgUnitVec ξ₂)
  rw [norm_kgUnitVec, norm_kgUnitVec, mul_one] at hcs
  exact hcs

/-- For distinct frequencies $\xi_1 \neq \xi_2$, the Euclidean inner product of `kgUnitVec ξ₁` and
`kgUnitVec ξ₂` is strictly less than `1`. -/
theorem inner_kgUnitVec_lt_one_of_ne {ξ₁ ξ₂ : ℝ} (hne : ξ₁ ≠ ξ₂) :
    ⟪kgUnitVec ξ₁, kgUnitVec ξ₂⟫_ℝ < 1 := by
  have hvec : kgUnitVec ξ₁ ≠ kgUnitVec ξ₂ := by
    intro heq
    have hcoord : (kgUnitVec ξ₁) 1 = (kgUnitVec ξ₂) 1 :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp only [kgUnitVec, Matrix.cons_val_one] at hcoord
    exact hne (strictMono_unitSlope.injective hcoord)
  have hnorm_pos : 0 < ‖kgUnitVec ξ₁ - kgUnitVec ξ₂‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvec))
  rw [norm_sub_sq_real, norm_kgUnitVec, norm_kgUnitVec] at hnorm_pos
  linarith

/-- Spherical unit-vector formulation of Lemma `lemKGunit` on `EuclideanSpace ℝ (Fin 2)`:
for $\xi_2 \geq \xi_1$,
$$1 - \left\langle \frac{(1, \xi_1)}{\sqrt{1 + \xi_1^2}}, \frac{(1, \xi_2)}{\sqrt{1 + \xi_2^2}}
\right\rangle \leq \frac{\xi_2}{\sqrt{1 + \xi_2^2}} - \frac{\xi_1}{\sqrt{1 + \xi_1^2}}.$$ -/
theorem kg_unit_vector_inner_ineq {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) :
    1 - ⟪kgUnitVec ξ₁, kgUnitVec ξ₂⟫_ℝ ≤
      ξ₂ / Real.sqrt (1 + ξ₂ ^ 2) - ξ₁ / Real.sqrt (1 + ξ₁ ^ 2) := by
  rw [inner_kgUnitVec]
  exact kg_unit_vector_ineq hξ

end Section5

end Papers.arxiv_2305_12339
