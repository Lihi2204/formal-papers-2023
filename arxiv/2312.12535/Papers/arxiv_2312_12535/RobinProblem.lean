module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, "Integral means of
   solutions of the one-dimensional Poisson equation with Robin boundary conditions",
   arXiv:2312.12535v1, https://arxiv.org/abs/2312.12535, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128706. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The One-Dimensional Robin Poisson Problem and Green's Function

This module formalizes the one-dimensional Poisson equation `-u'' = f` on `[-π, π]` with Robin
boundary conditions `-u'(-π) + α u(-π) = 0` and `u'(π) + α u(π) = 0` (`α > 0`), its explicit
Green's function representation, qualitative properties of Green's function and solutions for
non-negative integrable sources, and the reflection inequalities for Green's function used in
polarization arguments.

## Main declarations

* `Papers.«arxiv-2312.12535».robinConst`: the Robin parameter `c_α = α / (1 + α π)`.
* `Papers.«arxiv-2312.12535».greenRobin`: the Robin Green's function `G(x, y)` on `[-π, π]`.
* `Papers.«arxiv-2312.12535».IsRobinSolution`: strong `C¹` solution predicate with absolutely
  continuous derivative on `[-π, π]`, `-u'' = f` a.e. on `(-π, π)`, and Robin boundary values.
* `Papers.«arxiv-2312.12535».robinSolution`: Green's integral operator
  `u_f(x) = ∫ y in [-π, π], G(x, y) f(y)`.
* `Papers.«arxiv-2312.12535».isRobinSolution_robinSolution` and
  `Papers.«arxiv-2312.12535».exists_unique_isRobinSolution`: existence, Green's representation,
  and uniqueness on `[-π, π]`.
* `Papers.«arxiv-2312.12535».greenRobin_pos`, `Papers.«arxiv-2312.12535».concaveOn_robinSolution`,
  `Papers.«arxiv-2312.12535».robinSolution_pos`,
  `Papers.«arxiv-2312.12535».robinSolution_isMinOn_endpoints`,
  `Papers.«arxiv-2312.12535».not_isMaxOn_robinSolution_endpoints`,
  `Papers.«arxiv-2312.12535».robinSolution_const_on_Icc_of_isMaxOn`, and
  `Papers.«arxiv-2312.12535».robinSolution_linear`: qualitative properties and linearity of `u_f`.
* `Papers.«arxiv-2312.12535».polarInterval`,
  `Papers.«arxiv-2312.12535».greenRobin_add_reflect_le`,
  `Papers.«arxiv-2312.12535».greenRobin_reflect_left_add_le`,
  `Papers.«arxiv-2312.12535».greenRobin_le_reflect_of_neg`, and
  `Papers.«arxiv-2312.12535».greenRobin_le_reflect_of_pos`: reflection inequalities for `G(x, y)`.

## Source correspondence

* `arXiv:2312.12535v1`, Section 1 (`\label{Poisson}`, `\label{Robin}`), Section 2.1 (`\label{uf}`,
  `\label{green}`, `\label{anaparastash}`, `\label{idiotitesuf}`), and Section 5
  (`\label{karamata green}`, `\label{5.2}`, `\label{5.3}` and the tail inequality in the proof of
  `\label{karamata uf}`(b)).
-/

public noncomputable section

namespace Papers.arxiv_2312_12535

open MeasureTheory Set Filter
open scoped Topology

/-! ### Robin constant and Green's function -/

/-- The Robin parameter `c_α = α / (1 + α π)` appearing in the Green's function on `[-π, π]`. -/
def robinConst (α : ℝ) : ℝ :=
  α / (1 + α * Real.pi)

theorem robinConst_def : robinConst = fun α ↦ α / (1 + α * Real.pi) := by
  rfl

@[simp, grind =]
theorem robinConst_apply (α : ℝ) : robinConst α = α / (1 + α * Real.pi) := by
  rfl

/-- For `α > 0`, the Robin constant `c_α` is strictly positive. -/
theorem robinConst_pos {α : ℝ} (hα : 0 < α) : 0 < robinConst α := by
  rw [robinConst_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- For `α > 0`, the product `c_α π` is strictly less than `1`. -/
theorem robinConst_mul_pi_lt_one {α : ℝ} (hα : 0 < α) : robinConst α * Real.pi < 1 := by
  rw [robinConst_apply, div_mul_eq_mul_div, div_lt_one (by have := Real.pi_pos; positivity)]
  linarith

/-- For `α > 0`, the Robin constant satisfies `c_α < 1 / π`. -/
theorem robinConst_lt_inv_pi {α : ℝ} (hα : 0 < α) : robinConst α < 1 / Real.pi :=
  (lt_div_iff₀ Real.pi_pos).mpr (robinConst_mul_pi_lt_one hα)

/-- For `α > 0`, the Robin constant lies in `(0, 1 / π)`. -/
theorem robinConst_mem_Ioo {α : ℝ} (hα : 0 < α) : robinConst α ∈ Ioo 0 (1 / Real.pi) :=
  ⟨robinConst_pos hα, robinConst_lt_inv_pi hα⟩

/-- Algebraic relation `1 - c_α π = c_α / α` for `α > 0`. -/
theorem one_sub_robinConst_mul_pi {α : ℝ} (hα : 0 < α) :
    1 - robinConst α * Real.pi = robinConst α / α := by
  have hden : 1 + α * Real.pi ≠ 0 := by have := Real.pi_pos; positivity
  have hα0 : α ≠ 0 := hα.ne'
  rw [robinConst_apply]
  field_simp
  ring

/-- Reciprocal identity `c_α⁻¹ = α⁻¹ + π` for `α > 0`. -/
theorem inv_robinConst {α : ℝ} (hα : 0 < α) : (robinConst α)⁻¹ = α⁻¹ + Real.pi := by
  have hden : 1 + α * Real.pi ≠ 0 := by have := Real.pi_pos; positivity
  have hα0 : α ≠ 0 := hα.ne'
  rw [robinConst_apply]
  field_simp

/-- Green's function `G(x, y) = -(1/2) c_α x y - (1/2) |x - y| + 1 / (2 c_α)` for the
one-dimensional Poisson problem on `[-π, π]` with Robin boundary conditions. -/
def greenRobin (α x y : ℝ) : ℝ :=
  -(1 / 2) * robinConst α * x * y - (1 / 2) * |x - y| + 1 / (2 * robinConst α)

theorem greenRobin_def :
    greenRobin = fun α x y ↦
      -(1 / 2) * robinConst α * x * y - (1 / 2) * |x - y| + 1 / (2 * robinConst α) := by
  rfl

@[simp, grind =]
theorem greenRobin_apply (α x y : ℝ) :
    greenRobin α x y =
      -(1 / 2) * robinConst α * x * y - (1 / 2) * |x - y| + 1 / (2 * robinConst α) := by
  rfl

/-- Simultaneous negation invariance `G(-x, -y) = G(x, y)`. -/
theorem greenRobin_neg_neg (α x y : ℝ) : greenRobin α (-x) (-y) = greenRobin α x y := by
  rw [greenRobin_apply, greenRobin_apply]
  have habs : |-x - -y| = |x - y| := by
    rw [show -x - -y = -(x - y) by ring, abs_neg]
  rw [habs]
  ring

/-- Symmetry `G(x, y) = G(y, x)` of the Robin Green's function. -/
theorem greenRobin_symm (α x y : ℝ) : greenRobin α x y = greenRobin α y x := by
  rw [greenRobin_apply, greenRobin_apply, abs_sub_comm]
  ring

/-- Value `G(0, 0) = 1 / (2 c_α)` of the Robin Green's function at the origin. -/
theorem greenRobin_zero_zero (α : ℝ) : greenRobin α 0 0 = 1 / (2 * robinConst α) := by
  simp [greenRobin_apply]

/-- Joint continuity of `(x, y) ↦ G(x, y)` on `ℝ × ℝ`. -/
theorem continuous_greenRobin (α : ℝ) : Continuous (fun p : ℝ × ℝ ↦ greenRobin α p.1 p.2) := by
  simp only [greenRobin_apply]
  fun_prop

/-- Factored Sturm-Liouville representation of `G(x, y)` when `c_α ≠ 0`. -/
private lemma greenRobin_eq_factored {α x y : ℝ} (hc : robinConst α ≠ 0) :
    greenRobin α x y =
      (1 + robinConst α * min x y) * (1 - robinConst α * max x y) / (2 * robinConst α) := by
  rw [greenRobin_apply]
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]
    field_simp [hc]
    ring
  · rw [min_eq_right hyx, max_eq_left hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
    field_simp [hc]
    ring

/-- Strict positivity `G(x, y) > 0` for all `x, y ∈ [-π, π]` when `α > 0`. -/
theorem greenRobin_pos {α x y : ℝ} (hα : 0 < α) (hx : x ∈ Icc (-Real.pi) Real.pi)
    (hy : y ∈ Icc (-Real.pi) Real.pi) : 0 < greenRobin α x y := by
  have hc : 0 < robinConst α := robinConst_pos hα
  have hcpi : robinConst α * Real.pi < 1 := robinConst_mul_pi_lt_one hα
  rw [greenRobin_eq_factored hc.ne']
  have hmin : -Real.pi ≤ min x y := le_min hx.1 hy.1
  have hmax : max x y ≤ Real.pi := max_le hx.2 hy.2
  have h1 : 0 < 1 + robinConst α * min x y := by nlinarith
  have h2 : 0 < 1 - robinConst α * max x y := by nlinarith
  positivity

/-- Global upper bound `G(x, y) ≤ G(0, 0)` on `[-π, π] × [-π, π]` when `α > 0`. -/
theorem greenRobin_le_zero_zero {α x y : ℝ} (hα : 0 < α) (hx : x ∈ Icc (-Real.pi) Real.pi)
    (hy : y ∈ Icc (-Real.pi) Real.pi) : greenRobin α x y ≤ greenRobin α 0 0 := by
  have hc : 0 < robinConst α := robinConst_pos hα
  have hcpi : robinConst α * Real.pi < 1 := robinConst_mul_pi_lt_one hα
  rw [greenRobin_zero_zero, greenRobin_apply]
  suffices h : -(robinConst α * x * y) ≤ |x - y| by linarith
  rcases le_total 0 (x * y) with hxy | hxy
  · have hnonpos : -(robinConst α * x * y) ≤ 0 := by nlinarith
    exact hnonpos.trans (abs_nonneg (x - y))
  · rcases le_total x y with hle | hle
    · have hx_neg : x ≤ 0 := by
        by_contra hx_pos
        push Not at hx_pos
        have hy_pos : 0 < y := hx_pos.trans_le hle
        nlinarith
      have hy_nonneg : 0 ≤ y := by
        by_contra hy_neg
        push Not at hy_neg
        have hx_neg' : x < 0 := hle.trans_lt hy_neg
        nlinarith
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      have hcy : robinConst α * y ≤ 1 := by nlinarith [hy.2]
      nlinarith
    · have hy_neg : y ≤ 0 := by
        by_contra hy_pos
        push Not at hy_pos
        have hx_pos : 0 < x := hy_pos.trans_le hle
        nlinarith
      have hx_nonneg : 0 ≤ x := by
        by_contra hx_neg
        push Not at hx_neg
        have hy_neg' : y < 0 := hle.trans_lt hx_neg
        nlinarith
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have hcx : robinConst α * x ≤ 1 := by nlinarith [hx.2]
      nlinarith

/-! ### Strong Robin problem and Green's integral operator -/

/-- Strong solution predicate on `[-π, π]` for the Poisson equation `-u'' = f` a.e. on `(-π, π)`
with Robin boundary conditions `-u'(-π) + α u(-π) = 0` and `u'(π) + α u(π) = 0`. -/
structure IsRobinSolution (α : ℝ) (f u : ℝ → ℝ) : Prop where
  /-- Continuous differentiability of `u` on the closed interval `[-π, π]`. -/
  contDiffOn : ContDiffOn ℝ 1 u (Icc (-Real.pi) Real.pi)
  /-- Absolute continuity of the derivative of `u` on `[-π, π]`. -/
  deriv_absCont :
    AbsolutelyContinuousOnInterval (derivWithin u (Icc (-Real.pi) Real.pi)) (-Real.pi) Real.pi
  /-- Almost-everywhere satisfaction of `-u'' = f` on `(-π, π)`. -/
  neg_second_deriv_ae :
    ∀ᵐ x ∂volume.restrict (Ioo (-Real.pi) Real.pi),
      -deriv (derivWithin u (Icc (-Real.pi) Real.pi)) x = f x
  /-- Left Robin boundary condition `-u'(-π) + α u(-π) = 0`. -/
  robin_left : -derivWithin u (Icc (-Real.pi) Real.pi) (-Real.pi) + α * u (-Real.pi) = 0
  /-- Right Robin boundary condition `u'(π) + α u(π) = 0`. -/
  robin_right : derivWithin u (Icc (-Real.pi) Real.pi) Real.pi + α * u Real.pi = 0

@[simp, grind =]
theorem isRobinSolution_iff (α : ℝ) (f u : ℝ → ℝ) :
    IsRobinSolution α f u ↔
      ContDiffOn ℝ 1 u (Icc (-Real.pi) Real.pi) ∧
        AbsolutelyContinuousOnInterval (derivWithin u (Icc (-Real.pi) Real.pi))
          (-Real.pi) Real.pi ∧
        (∀ᵐ x ∂volume.restrict (Ioo (-Real.pi) Real.pi),
          -deriv (derivWithin u (Icc (-Real.pi) Real.pi)) x = f x) ∧
        -derivWithin u (Icc (-Real.pi) Real.pi) (-Real.pi) + α * u (-Real.pi) = 0 ∧
        derivWithin u (Icc (-Real.pi) Real.pi) Real.pi + α * u Real.pi = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Green's integral operator `u_f(x) = ∫ y in [-π, π], G(x, y) f(y) dy` on `[-π, π]`. -/
def robinSolution (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Icc (-Real.pi) Real.pi, greenRobin α x y * f y

theorem robinSolution_def :
    robinSolution = fun α f x ↦ ∫ y in Icc (-Real.pi) Real.pi, greenRobin α x y * f y := by
  rfl

@[simp, grind =]
theorem robinSolution_apply (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    robinSolution α f x = ∫ y in Icc (-Real.pi) Real.pi, greenRobin α x y * f y := by
  rfl

/-- Almost-everywhere congruence of `robinSolution` with respect to Lebesgue measure on
`[-π, π]`. -/
theorem robinSolution_congr_ae {α : ℝ} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)] g) :
    robinSolution α f = robinSolution α g := by
  funext x
  rw [robinSolution_apply, robinSolution_apply]
  exact integral_congr_ae (hfg.mono fun y hy ↦ by dsimp only; rw [hy])

/-- The Green's solution operator maps the zero source to the zero function. -/
theorem robinSolution_zero (α : ℝ) : robinSolution α 0 = 0 := by
  funext x
  simp [robinSolution_apply]

/-- Reflection equivariance `u_{f(-·)}(-x) = u_f(x)` of the Green's integral operator. -/
theorem robinSolution_neg_symm (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    robinSolution α (fun y ↦ f (-y)) (-x) = robinSolution α f x := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [robinSolution_apply, robinSolution_apply, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_of_le hle]
  let g : ℝ → ℝ := fun t ↦ greenRobin α x t * f t
  have h1 : (fun y ↦ greenRobin α (-x) y * f (-y)) = fun y ↦ g (-y) := by
    funext y
    dsimp only [g]
    rw [← greenRobin_neg_neg α x (-y), neg_neg]
  rw [h1, intervalIntegral.integral_comp_neg, neg_neg]

/-! ### Integrability and differentiation of Green's integral representation -/

private lemma integrableOn_mul_of_continuousOn {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume)
    (hg : ContinuousOn g (Icc (-Real.pi) Real.pi)) :
    IntegrableOn (fun y ↦ g y * f y) (Icc (-Real.pi) Real.pi) volume :=
  (hf.mul_continuousOn hg isCompact_Icc).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc

private lemma integrableOn_greenRobin_mul (α x : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume) :
    IntegrableOn (fun y ↦ greenRobin α x y * f y) (Icc (-Real.pi) Real.pi) volume :=
  integrableOn_mul_of_continuousOn hf
    ((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id)).continuousOn

private lemma intervalIntegrable_sub_mul (x : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume) {a b : ℝ}
    (ha : a ∈ Icc (-Real.pi) Real.pi) (hb : b ∈ Icc (-Real.pi) Real.pi) :
    IntervalIntegrable (fun y ↦ (x - y) * f y) volume a b := by
  have hint : IntegrableOn (fun y ↦ (x - y) * f y) (Icc (-Real.pi) Real.pi) volume :=
    integrableOn_mul_of_continuousOn hf (by fun_prop)
  rw [intervalIntegrable_iff]
  exact hint.mono_set ((uIoc_subset_uIcc).trans (uIcc_subset_Icc ha hb))

private lemma intervalIntegrable_of_mem_Icc {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume) {a b : ℝ}
    (ha : a ∈ Icc (-Real.pi) Real.pi) (hb : b ∈ Icc (-Real.pi) Real.pi) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact hf.mono_set ((uIoc_subset_uIcc).trans (uIcc_subset_Icc ha hb))

/-- Derivative within `[-π, π]` of the truncated Volterra kernel `x ↦ ∫ y in c..x, (x - y) f(y)`. -/
private lemma hasDerivWithinAt_volterra {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume) {c x : ℝ}
    (hc : c ∈ Icc (-Real.pi) Real.pi) (hx : x ∈ Icc (-Real.pi) Real.pi) :
    HasDerivWithinAt (fun t ↦ ∫ y in c..t, (t - y) * f y) (∫ y in c..x, f y)
      (Icc (-Real.pi) Real.pi) x := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hf_norm_int : IntervalIntegrable (fun y ↦ ‖f y‖) volume (-Real.pi) Real.pi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr hf.norm
  have hG_ac :
      AbsolutelyContinuousOnInterval (fun t ↦ ∫ y in (-Real.pi)..t, ‖f y‖) (-Real.pi) Real.pi :=
    hf_norm_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hG_cont :
      ContinuousWithinAt (fun t ↦ ∫ y in (-Real.pi)..t, ‖f y‖) (Icc (-Real.pi) Real.pi) x := by
    have hc_u : ContinuousOn (fun t ↦ ∫ y in (-Real.pi)..t, ‖f y‖)
        (uIcc (-Real.pi) Real.pi) := hG_ac.continuousOn
    rw [uIcc_of_le hpi] at hc_u
    exact hc_u x hx
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_norm_right ?_
  have hbound :
      ∀ᶠ t in 𝓝[Icc (-Real.pi) Real.pi] x,
        ‖(∫ y in c..t, (t - y) * f y) - (∫ y in c..x, (x - y) * f y) -
            (t - x) • (∫ y in c..x, f y)‖ ≤
          |(∫ y in (-Real.pi)..t, ‖f y‖) - (∫ y in (-Real.pi)..x, ‖f y‖)| * ‖t - x‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hadj :
        (∫ y in c..t, (t - y) * f y) =
          (∫ y in c..x, (t - y) * f y) + ∫ y in x..t, (t - y) * f y :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub_mul t hf hc hx)
        (intervalIntegrable_sub_mul t hf hx ht)).symm
    have hdiff :
        (∫ y in c..x, (t - y) * f y) - (∫ y in c..x, (x - y) * f y) =
          (t - x) * ∫ y in c..x, f y := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_sub_mul t hf hc hx)
        (intervalIntegrable_sub_mul x hf hc hx), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring
    have hrem :
        (∫ y in c..t, (t - y) * f y) - (∫ y in c..x, (x - y) * f y) -
            (t - x) • (∫ y in c..x, f y) =
          ∫ y in x..t, (t - y) * f y := by
      rw [smul_eq_mul, hadj]
      linarith
    rw [hrem]
    have hxt_norm : IntervalIntegrable (fun y ↦ ‖f y‖) volume x t :=
      intervalIntegrable_of_mem_Icc hf.norm hx ht
    have hle1 :
        ‖∫ y in x..t, (t - y) * f y‖ ≤ |∫ y in x..t, ‖(t - y) * f y‖| :=
      intervalIntegral.norm_integral_le_abs_integral_norm
    have hle2 :
        |∫ y in x..t, ‖(t - y) * f y‖| ≤ |∫ y in x..t, ‖t - x‖ * ‖f y‖| := by
      rcases le_total x t with hxt | htx
      · have hnn1 : 0 ≤ ∫ y in x..t, ‖(t - y) * f y‖ :=
          intervalIntegral.integral_nonneg hxt fun y _ ↦ norm_nonneg _
        have hnn2 : 0 ≤ ∫ y in x..t, ‖t - x‖ * ‖f y‖ :=
          intervalIntegral.integral_nonneg hxt fun y _ ↦ by positivity
        rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
        refine intervalIntegral.integral_mono_on hxt
          ((intervalIntegrable_sub_mul t hf hx ht).norm) (hxt_norm.const_mul _) fun y hy ↦ ?_
        have hn1 : ‖t - y‖ = t - y := Real.norm_of_nonneg (by linarith [hy.2])
        have hn2 : ‖t - x‖ = t - x := Real.norm_of_nonneg (by linarith)
        rw [norm_mul, hn1, hn2]
        exact mul_le_mul_of_nonneg_right (by linarith [hy.1]) (norm_nonneg _)
      · rw [intervalIntegral.integral_symm t x,
          intervalIntegral.integral_symm t x (f := fun y ↦ ‖t - x‖ * ‖f y‖), abs_neg, abs_neg]
        have hnn1 : 0 ≤ ∫ y in t..x, ‖(t - y) * f y‖ :=
          intervalIntegral.integral_nonneg htx fun y _ ↦ norm_nonneg _
        have hnn2 : 0 ≤ ∫ y in t..x, ‖t - x‖ * ‖f y‖ :=
          intervalIntegral.integral_nonneg htx fun y _ ↦ by positivity
        rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
        refine intervalIntegral.integral_mono_on htx
          ((intervalIntegrable_sub_mul t hf ht hx).norm)
          ((intervalIntegrable_of_mem_Icc hf.norm ht hx).const_mul _) fun y hy ↦ ?_
        have hn1 : ‖t - y‖ = y - t := by
          rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [hy.1])]
          ring
        have hn2 : ‖t - x‖ = x - t := by
          rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          ring
        rw [norm_mul, hn1, hn2]
        exact mul_le_mul_of_nonneg_right (by linarith [hy.2]) (norm_nonneg _)
    have hG_sub :
        ∫ y in x..t, ‖f y‖ =
          (∫ y in (-Real.pi)..t, ‖f y‖) - ∫ y in (-Real.pi)..x, ‖f y‖ := by
      have hadj' := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem_Icc hf.norm ⟨le_rfl, hpi⟩ hx) hxt_norm
      linarith
    calc ‖∫ y in x..t, (t - y) * f y‖
      _ ≤ |∫ y in x..t, ‖t - x‖ * ‖f y‖| := hle1.trans hle2
      _ = ‖t - x‖ * |∫ y in x..t, ‖f y‖| := by
        rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
      _ = |(∫ y in (-Real.pi)..t, ‖f y‖) - (∫ y in (-Real.pi)..x, ‖f y‖)| * ‖t - x‖ := by
        rw [hG_sub, mul_comm]
  have htend :
      Tendsto (fun t ↦ |(∫ y in (-Real.pi)..t, ‖f y‖) - (∫ y in (-Real.pi)..x, ‖f y‖)|)
        (𝓝[Icc (-Real.pi) Real.pi] x) (𝓝 0) := by
    have hsub :=
      ((hG_cont.sub (continuousWithinAt_const (b := ∫ y in (-Real.pi)..x, ‖f y‖))).abs).tendsto
    simpa only [Pi.sub_apply, sub_self, abs_zero] using hsub
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hbound, (tendsto_order.mp htend).2 ε hε] with t hbt htε
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hbt.trans (mul_le_mul_of_nonneg_right htε.le (norm_nonneg _))

private lemma robinSolution_decomp (α : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume) {x : ℝ}
    (hx : x ∈ Icc (-Real.pi) Real.pi) :
    robinSolution α f x =
      (-(1 / 2) * robinConst α * ∫ y in (-Real.pi)..Real.pi, y * f y) * x -
        (1 / 2) * ((∫ y in (-Real.pi)..x, (x - y) * f y) + ∫ y in Real.pi..x, (x - y) * f y) +
        1 / (2 * robinConst α) * ∫ y in (-Real.pi)..Real.pi, f y := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hyf : IntegrableOn (fun y ↦ y * f y) (Icc (-Real.pi) Real.pi) volume :=
    integrableOn_mul_of_continuousOn hf continuousOn_id
  have habsf : IntegrableOn (fun y ↦ |x - y| * f y) (Icc (-Real.pi) Real.pi) volume :=
    integrableOn_mul_of_continuousOn hf (by fun_prop)
  let g1 : ℝ → ℝ := fun y ↦ -(1 / 2) * robinConst α * x * (y * f y)
  let g2 : ℝ → ℝ := fun y ↦ (1 / 2) * (|x - y| * f y)
  let g3 : ℝ → ℝ := fun y ↦ 1 / (2 * robinConst α) * f y
  have hterm1 : IntegrableOn g1 (Icc (-Real.pi) Real.pi) volume := hyf.const_mul _
  have hterm2 : IntegrableOn g2 (Icc (-Real.pi) Real.pi) volume := habsf.const_mul _
  have hterm3 : IntegrableOn g3 (Icc (-Real.pi) Real.pi) volume := hf.const_mul _
  rw [robinSolution_apply]
  have hrew : (fun y ↦ greenRobin α x y * f y) = fun y ↦ (g1 - g2) y + g3 y := by
    funext y
    simp only [Pi.sub_apply, g1, g2, g3, greenRobin_apply]
    ring
  rw [hrew, integral_add (hterm1.sub hterm2) hterm3]
  simp only [Pi.sub_apply]
  rw [integral_sub hterm1 hterm2]
  simp only [g1, g2, g3, integral_const_mul]
  have hI1 : (∫ y in Icc (-Real.pi) Real.pi, y * f y) = ∫ y in (-Real.pi)..Real.pi, y * f y := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hpi]
  have hI3 : (∫ y in Icc (-Real.pi) Real.pi, f y) = ∫ y in (-Real.pi)..Real.pi, f y := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hpi]
  have hI2 :
      (∫ y in Icc (-Real.pi) Real.pi, |x - y| * f y) =
        (∫ y in (-Real.pi)..x, (x - y) * f y) + ∫ y in Real.pi..x, (x - y) * f y := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi]
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc habsf ⟨le_rfl, hpi⟩ hx)
      (intervalIntegrable_of_mem_Icc habsf hx ⟨hpi, le_rfl⟩)).symm
    rw [hadj]
    have hleft :
        (∫ y in (-Real.pi)..x, |x - y| * f y) = ∫ y in (-Real.pi)..x, (x - y) * f y := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hx.1] at hy
      rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
    have hright :
        (∫ y in x..Real.pi, |x - y| * f y) = ∫ y in Real.pi..x, (x - y) * f y := by
      rw [intervalIntegral.integral_symm x Real.pi, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hx.2] at hy
      rw [abs_of_nonpos (sub_nonpos.mpr hy.1)]
      ring
    rw [hleft, hright]
  rw [hI1, hI2, hI3]
  ring

/-- Explicit within-interval derivative formula for `robinSolution α f` at every point of
`[-π, π]`. -/
theorem hasDerivWithinAt_robinSolution {α : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume) {x : ℝ}
    (hx : x ∈ Icc (-Real.pi) Real.pi) :
    HasDerivWithinAt (robinSolution α f)
      (-(1 / 2) * robinConst α * (∫ y in (-Real.pi)..Real.pi, y * f y) -
        (1 / 2) * (∫ y in (-Real.pi)..x, f y) +
        (1 / 2) * (∫ y in x..Real.pi, f y))
      (Icc (-Real.pi) Real.pi) x := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let g : ℝ → ℝ := fun t ↦
    (-(1 / 2) * robinConst α * ∫ y in (-Real.pi)..Real.pi, y * f y) * t -
      (1 / 2) * ((∫ y in (-Real.pi)..t, (t - y) * f y) + ∫ y in Real.pi..t, (t - y) * f y) +
      1 / (2 * robinConst α) * ∫ y in (-Real.pi)..Real.pi, f y
  have hg_eq : EqOn (robinSolution α f) g (Icc (-Real.pi) Real.pi) :=
    fun t ht ↦ robinSolution_decomp α hf ht
  have hd1 :
      HasDerivWithinAt
        (fun t ↦ (-(1 / 2) * robinConst α * ∫ y in (-Real.pi)..Real.pi, y * f y) * t)
        (-(1 / 2) * robinConst α * ∫ y in (-Real.pi)..Real.pi, y * f y)
        (Icc (-Real.pi) Real.pi) x := by
    simpa using (hasDerivWithinAt_id x (Icc (-Real.pi) Real.pi)).const_mul
      (-(1 / 2) * robinConst α * ∫ y in (-Real.pi)..Real.pi, y * f y)
  have hd2 := hasDerivWithinAt_volterra hf ⟨le_rfl, hpi⟩ hx
  have hd3 := hasDerivWithinAt_volterra hf ⟨hpi, le_rfl⟩ hx
  have hd_g :
      HasDerivWithinAt g
        ((-(1 / 2) * robinConst α * ∫ y in (-Real.pi)..Real.pi, y * f y) -
          (1 / 2) * ((∫ y in (-Real.pi)..x, f y) + ∫ y in Real.pi..x, f y) + 0)
        (Icc (-Real.pi) Real.pi) x :=
    ((hd1.sub ((hd2.add hd3).const_mul (1 / 2))).add (hasDerivWithinAt_const _ _ _))
  have hd_val :
      (-(1 / 2) * robinConst α * ∫ y in (-Real.pi)..Real.pi, y * f y) -
          (1 / 2) * ((∫ y in (-Real.pi)..x, f y) + ∫ y in Real.pi..x, f y) + 0 =
        -(1 / 2) * robinConst α * (∫ y in (-Real.pi)..Real.pi, y * f y) -
          (1 / 2) * (∫ y in (-Real.pi)..x, f y) +
          (1 / 2) * (∫ y in x..Real.pi, f y) := by
    rw [intervalIntegral.integral_symm x Real.pi]
    ring
  rw [hd_val] at hd_g
  exact hd_g.congr hg_eq (hg_eq hx)

/-- Explicit formula for `derivWithin (robinSolution α f) [-π, π]` on `[-π, π]`. -/
theorem derivWithin_robinSolution {α : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume) {x : ℝ}
    (hx : x ∈ Icc (-Real.pi) Real.pi) :
    derivWithin (robinSolution α f) (Icc (-Real.pi) Real.pi) x =
      -(1 / 2) * robinConst α * (∫ y in (-Real.pi)..Real.pi, y * f y) -
        (1 / 2) * (∫ y in (-Real.pi)..x, f y) +
        (1 / 2) * (∫ y in x..Real.pi, f y) :=
  (hasDerivWithinAt_robinSolution hf hx).derivWithin
    (uniqueDiffOn_Icc (by linarith [Real.pi_pos]) x hx)

private lemma derivWithin_robinSolution_eq_const_sub {α : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume) {x : ℝ}
    (hx : x ∈ Icc (-Real.pi) Real.pi) :
    derivWithin (robinSolution α f) (Icc (-Real.pi) Real.pi) x =
      (-(1 / 2) * robinConst α * (∫ y in (-Real.pi)..Real.pi, y * f y) +
          (1 / 2) * (∫ y in (-Real.pi)..Real.pi, f y)) -
        ∫ y in (-Real.pi)..x, f y := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [derivWithin_robinSolution hf hx]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc hf ⟨le_rfl, hpi⟩ hx)
    (intervalIntegrable_of_mem_Icc hf hx ⟨hpi, le_rfl⟩)
  linarith

/-! ### Existence, Green's representation, and uniqueness -/

/-- For `α > 0` and `f` integrable on `[-π, π]`, the Green's integral `robinSolution α f` is a
strong solution of the Robin Poisson problem on `[-π, π]`. -/
theorem isRobinSolution_robinSolution {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume) :
    IsRobinSolution α f (robinSolution α f) := by
  have hpi_lt : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hpi : -Real.pi ≤ Real.pi := hpi_lt.le
  let C₀ : ℝ :=
    -(1 / 2) * robinConst α * (∫ y in (-Real.pi)..Real.pi, y * f y) +
      (1 / 2) * (∫ y in (-Real.pi)..Real.pi, f y)
  have hderiv_eq :
      EqOn (fun x ↦ C₀ - ∫ y in (-Real.pi)..x, f y)
        (derivWithin (robinSolution α f) (Icc (-Real.pi) Real.pi))
        (Icc (-Real.pi) Real.pi) :=
    fun x hx ↦ (derivWithin_robinSolution_eq_const_sub hf hx).symm
  have hf_int : IntervalIntegrable f volume (-Real.pi) Real.pi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr hf
  have hac_aux :
      AbsolutelyContinuousOnInterval (fun x ↦ C₀ - ∫ y in (-Real.pi)..x, f y)
        (-Real.pi) Real.pi := by
    have hac_c : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ C₀) (-Real.pi) Real.pi :=
      contDiffOn_const.absolutelyContinuousOnInterval
    have hac_i :
        AbsolutelyContinuousOnInterval (fun x ↦ ∫ y in (-Real.pi)..x, f y)
          (-Real.pi) Real.pi :=
      hf_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    exact hac_c.sub hac_i
  have hac :
      AbsolutelyContinuousOnInterval
        (derivWithin (robinSolution α f) (Icc (-Real.pi) Real.pi)) (-Real.pi) Real.pi :=
    hac_aux.congr (by rwa [uIcc_of_le hpi])
  have hc1 : ContDiffOn ℝ 1 (robinSolution α f) (Icc (-Real.pi) Real.pi) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hpi_lt)]
    refine ⟨fun x hx ↦ (hasDerivWithinAt_robinSolution hf hx).differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    have hcont := hac.continuousOn
    rwa [uIcc_of_le hpi] at hcont
  have hae :
      ∀ᵐ x ∂volume.restrict (Ioo (-Real.pi) Real.pi),
        -deriv (derivWithin (robinSolution α f) (Icc (-Real.pi) Real.pi)) x = f x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hf_int.ae_hasDerivAt_integral] with x hx hx_mem
    have hx_u : x ∈ uIcc (-Real.pi) Real.pi := by
      rw [uIcc_of_le hpi]
      exact Ioo_subset_Icc_self hx_mem
    have hprim : HasDerivAt (fun t ↦ ∫ y in (-Real.pi)..t, f y) (f x) x :=
      hx hx_u (-Real.pi) left_mem_uIcc
    have haux_d : HasDerivAt (fun t ↦ C₀ - ∫ y in (-Real.pi)..t, f y) (-f x) x := by
      have hsub := (hasDerivAt_const x C₀).sub hprim
      rwa [zero_sub] at hsub
    have hev :
        derivWithin (robinSolution α f) (Icc (-Real.pi) Real.pi) =ᶠ[𝓝 x]
          fun t ↦ C₀ - ∫ y in (-Real.pi)..t, f y := by
      filter_upwards [Ioo_mem_nhds hx_mem.1 hx_mem.2] with t ht
      exact (hderiv_eq (Ioo_subset_Icc_self ht)).symm
    rw [hev.deriv_eq, haux_d.deriv, neg_neg]
  have hyf : IntegrableOn (fun y ↦ y * f y) (Icc (-Real.pi) Real.pi) volume :=
    integrableOn_mul_of_continuousOn hf continuousOn_id
  have hc_pos : 0 < robinConst α := robinConst_pos hα
  have h1sub : 1 - robinConst α * Real.pi = robinConst α / α := one_sub_robinConst_mul_pi hα
  have hrel : α * (1 - robinConst α * Real.pi) = robinConst α := by
    rw [h1sub, mul_div_cancel₀ _ hα.ne']
  have hleft :
      -derivWithin (robinSolution α f) (Icc (-Real.pi) Real.pi) (-Real.pi) +
          α * robinSolution α f (-Real.pi) = 0 := by
    rw [derivWithin_robinSolution_eq_const_sub hf ⟨le_rfl, hpi⟩, intervalIntegral.integral_same,
      sub_zero, robinSolution_apply, ← integral_const_mul]
    let k1 : ℝ → ℝ := fun y ↦ -(1 / 2) * robinConst α * (y * f y)
    let k2 : ℝ → ℝ := fun y ↦ (1 / 2) * f y
    have hker :
        EqOn (fun y ↦ α * (greenRobin α (-Real.pi) y * f y)) (fun y ↦ k1 y + k2 y)
          (Icc (-Real.pi) Real.pi) := by
      intro y hy
      simp only [k1, k2, greenRobin_apply]
      rw [abs_of_nonpos (by linarith [hy.1])]
      have hc0 : robinConst α ≠ 0 := hc_pos.ne'
      have hstep :
          α * ((-(1 / 2) * robinConst α * (-Real.pi) * y - (1 / 2) * -(-Real.pi - y) +
              1 / (2 * robinConst α)) * f y) =
            (-(1 / 2) * (α * (1 - robinConst α * Real.pi)) * y +
              (α * (1 - robinConst α * Real.pi)) / (2 * robinConst α)) * f y := by
        field_simp [hc0]
        ring
      rw [hstep, hrel, div_mul_eq_div_div_swap, div_self hc0]
      ring
    have hint_eq :
        ∫ y in Icc (-Real.pi) Real.pi, α * (greenRobin α (-Real.pi) y * f y) = C₀ := by
      rw [setIntegral_congr_fun measurableSet_Icc hker,
        integral_add (hyf.const_mul _) (hf.const_mul _)]
      simp only [C₀, integral_const_mul, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hpi]
    rw [hint_eq]
    ring
  have hright :
      derivWithin (robinSolution α f) (Icc (-Real.pi) Real.pi) Real.pi +
          α * robinSolution α f Real.pi = 0 := by
    rw [derivWithin_robinSolution_eq_const_sub hf ⟨hpi, le_rfl⟩, robinSolution_apply,
      ← integral_const_mul]
    let k1 : ℝ → ℝ := fun y ↦ (1 / 2) * robinConst α * (y * f y)
    let k2 : ℝ → ℝ := fun y ↦ (1 / 2) * f y
    have hker :
        EqOn (fun y ↦ α * (greenRobin α Real.pi y * f y)) (fun y ↦ k1 y + k2 y)
          (Icc (-Real.pi) Real.pi) := by
      intro y hy
      simp only [k1, k2, greenRobin_apply]
      rw [abs_of_nonneg (by linarith [hy.2])]
      have hc0 : robinConst α ≠ 0 := hc_pos.ne'
      have hstep :
          α * ((-(1 / 2) * robinConst α * Real.pi * y - (1 / 2) * (Real.pi - y) +
              1 / (2 * robinConst α)) * f y) =
            ((1 / 2) * (α * (1 - robinConst α * Real.pi)) * y +
              (α * (1 - robinConst α * Real.pi)) / (2 * robinConst α)) * f y := by
        field_simp [hc0]
        ring
      rw [hstep, hrel, div_mul_eq_div_div_swap, div_self hc0]
      ring
    have hint_eq :
        ∫ y in Icc (-Real.pi) Real.pi, α * (greenRobin α Real.pi y * f y) =
          (1 / 2) * robinConst α * (∫ y in (-Real.pi)..Real.pi, y * f y) +
            (1 / 2) * ∫ y in (-Real.pi)..Real.pi, f y := by
      rw [setIntegral_congr_fun measurableSet_Icc hker,
        integral_add (hyf.const_mul _) (hf.const_mul _)]
      simp only [integral_const_mul, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hpi]
    linarith [hint_eq]
  exact ⟨hc1, hac, hae, hleft, hright⟩

/-- Any two strong solutions of the Robin Poisson problem on `[-π, π]` with `α > 0` agree at
every point of `[-π, π]`. -/
theorem IsRobinSolution.eqOn {α : ℝ} {f u₁ u₂ : ℝ → ℝ} (hα : 0 < α)
    (hu₁ : IsRobinSolution α f u₁) (hu₂ : IsRobinSolution α f u₂) :
    EqOn u₁ u₂ (Icc (-Real.pi) Real.pi) := by
  have hpi_lt : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hpi : -Real.pi ≤ Real.pi := hpi_lt.le
  let s : Set ℝ := Icc (-Real.pi) Real.pi
  have huniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hpi_lt
  let w : ℝ → ℝ := fun x ↦ u₁ x - u₂ x
  let W : ℝ → ℝ := fun x ↦ derivWithin u₁ s x - derivWithin u₂ s x
  have hW_ac : AbsolutelyContinuousOnInterval W (-Real.pi) Real.pi :=
    hu₁.deriv_absCont.sub hu₂.deriv_absCont
  have h1_ae := (ae_restrict_iff' measurableSet_Ioo).mp hu₁.neg_second_deriv_ae
  have h2_ae := (ae_restrict_iff' measurableSet_Ioo).mp hu₂.neg_second_deriv_ae
  have hnot_left : ∀ᵐ x ∂volume, x ≠ -Real.pi := compl_mem_ae_iff.mpr (measure_singleton _)
  have hnot_right : ∀ᵐ x ∂volume, x ≠ Real.pi := compl_mem_ae_iff.mpr (measure_singleton _)
  have hW_zero : ∀ᵐ x ∂volume, x ∈ uIcc (-Real.pi) Real.pi → HasDerivAt W 0 x := by
    filter_upwards [hu₁.deriv_absCont.ae_differentiableAt,
      hu₂.deriv_absCont.ae_differentiableAt, h1_ae, h2_ae, hnot_left, hnot_right]
      with x hd1 hd2 heq1 heq2 hne1 hne2 hx_u
    have hx_s : x ∈ Icc (-Real.pi) Real.pi := by rwa [uIcc_of_le hpi] at hx_u
    have hx_ioo : x ∈ Ioo (-Real.pi) Real.pi :=
      ⟨lt_of_le_of_ne hx_s.1 hne1.symm, lt_of_le_of_ne hx_s.2 hne2⟩
    have hdW : HasDerivAt W
        (deriv (derivWithin u₁ s) x - deriv (derivWithin u₂ s) x) x :=
      (hd1 hx_u).hasDerivAt.sub (hd2 hx_u).hasDerivAt
    have hval : deriv (derivWithin u₁ s) x - deriv (derivWithin u₂ s) x = 0 := by
      linarith [heq1 hx_ioo, heq2 hx_ioo]
    rwa [hval] at hdW
  obtain ⟨A, hA⟩ := hW_ac.const_of_ae_hasDerivAt_zero hW_zero
  have hA_s : ∀ x ∈ s, W x = A := fun x hx ↦ hA x (by rwa [uIcc_of_le hpi])
  let g : ℝ → ℝ := fun x ↦ w x - A * (x + Real.pi)
  have hg_deriv : ∀ x ∈ s, HasDerivWithinAt g 0 s x := by
    intro x hx
    have hu1_d : HasDerivWithinAt u₁ (derivWithin u₁ s x) s x :=
      (hu₁.contDiffOn.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hu2_d : HasDerivWithinAt u₂ (derivWithin u₂ s x) s x :=
      (hu₂.contDiffOn.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hw_d : HasDerivWithinAt w A s x := by
      have h := HasDerivWithinAt.sub (f := u₁) (g := u₂) hu1_d hu2_d
      have hW_eq : derivWithin u₁ s x - derivWithin u₂ s x = A := hA_s x hx
      rwa [hW_eq] at h
    have hlin_d : HasDerivWithinAt (fun t ↦ A * (t + Real.pi)) A s x := by
      simpa using ((hasDerivWithinAt_id x s).add_const Real.pi).const_mul A
    have hg_d := HasDerivWithinAt.sub (f := w) (g := fun t ↦ A * (t + Real.pi)) hw_d hlin_d
    rwa [sub_self] at hg_d
  have hg_const : ∀ x ∈ s, g x = g (-Real.pi) := by
    intro x hx
    refine Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (-Real.pi) Real.pi)
      (fun y hy ↦ (hg_deriv y hy).differentiableWithinAt) (fun y hy ↦ ?_) hx ⟨le_rfl, hpi⟩
    rw [(hg_deriv y hy).hasFDerivWithinAt.fderivWithin (huniq y hy)]
    ext
    simp
  have hw_formula : ∀ x ∈ s, w x = w (-Real.pi) + A * (x + Real.pi) := by
    intro x hx
    have hgx := hg_const x hx
    dsimp [g] at hgx
    linarith
  have hA_left : A = α * (u₁ (-Real.pi) - u₂ (-Real.pi)) := by
    have hW_left : derivWithin u₁ s (-Real.pi) - derivWithin u₂ s (-Real.pi) = A :=
      hA_s (-Real.pi) ⟨le_rfl, hpi⟩
    have hr1 : -derivWithin u₁ s (-Real.pi) + α * u₁ (-Real.pi) = 0 := hu₁.robin_left
    have hr2 : -derivWithin u₂ s (-Real.pi) + α * u₂ (-Real.pi) = 0 := hu₂.robin_left
    linarith
  have hA_right : A + α * (u₁ Real.pi - u₂ Real.pi) = 0 := by
    have hW_right : derivWithin u₁ s Real.pi - derivWithin u₂ s Real.pi = A :=
      hA_s Real.pi ⟨hpi, le_rfl⟩
    have hr1 : derivWithin u₁ s Real.pi + α * u₁ Real.pi = 0 := hu₁.robin_right
    have hr2 : derivWithin u₂ s Real.pi + α * u₂ Real.pi = 0 := hu₂.robin_right
    linarith
  have hw_pi : u₁ Real.pi - u₂ Real.pi = (u₁ (-Real.pi) - u₂ (-Real.pi)) + 2 * Real.pi * A := by
    have := hw_formula Real.pi ⟨hpi, le_rfl⟩
    dsimp [w] at this
    linarith
  have hw_zero_left : u₁ (-Real.pi) - u₂ (-Real.pi) = 0 := by
    have hprod : α * (2 + 2 * α * Real.pi) * (u₁ (-Real.pi) - u₂ (-Real.pi)) = 0 := by
      calc α * (2 + 2 * α * Real.pi) * (u₁ (-Real.pi) - u₂ (-Real.pi))
        _ = α * (u₁ (-Real.pi) - u₂ (-Real.pi)) +
              α * ((u₁ (-Real.pi) - u₂ (-Real.pi)) +
                2 * Real.pi * (α * (u₁ (-Real.pi) - u₂ (-Real.pi)))) := by ring
        _ = A + α * (u₁ Real.pi - u₂ Real.pi) := by rw [← hA_left, ← hw_pi]
        _ = 0 := hA_right
    have hpos : 0 < α * (2 + 2 * α * Real.pi) := by have := Real.pi_pos; positivity
    exact (mul_eq_zero.mp hprod).resolve_left hpos.ne'
  have hA0 : A = 0 := by rw [hA_left, hw_zero_left, mul_zero]
  intro x hx
  have hwx := hw_formula x hx
  dsimp only [w] at hwx
  rw [hw_zero_left, hA0, zero_mul, add_zero] at hwx
  exact sub_eq_zero.mp hwx

/-- Every strong solution `u` of the Robin Poisson problem on `[-π, π]` coincides on `[-π, π]`
with `robinSolution α f`. -/
theorem IsRobinSolution.eqOn_robinSolution {α : ℝ} {f u : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume) (hu : IsRobinSolution α f u) :
    EqOn u (robinSolution α f) (Icc (-Real.pi) Real.pi) :=
  hu.eqOn hα (isRobinSolution_robinSolution hα hf)

/-- Existence and uniqueness on `[-π, π]` of a strong solution to the Robin Poisson problem for
every `α > 0` and `f ∈ L¹[-π, π]`. -/
theorem exists_unique_isRobinSolution {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume) :
    ∃ u, IsRobinSolution α f u ∧
      ∀ v, IsRobinSolution α f v → EqOn v u (Icc (-Real.pi) Real.pi) :=
  ⟨robinSolution α f, isRobinSolution_robinSolution hα hf,
    fun _ hv ↦ hv.eqOn_robinSolution hα hf⟩

/-! ### Qualitative properties and linearity of `robinSolution` -/

/-- Continuity of `robinSolution α f` on `[-π, π]` for integrable `f`. -/
theorem continuousOn_robinSolution {α : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume) :
    ContinuousOn (robinSolution α f) (Icc (-Real.pi) Real.pi) :=
  fun _ hx ↦ (hasDerivWithinAt_robinSolution hf hx).continuousWithinAt

/-- Uniform `L¹`-to-`L^∞` bound `|u_f(x)| ≤ G(0, 0) ∫_{[-π, π]} |f|` on `[-π, π]`. -/
theorem robinSolution_bound {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume) {x : ℝ}
    (hx : x ∈ Icc (-Real.pi) Real.pi) :
    |robinSolution α f x| ≤ greenRobin α 0 0 * ∫ y in Icc (-Real.pi) Real.pi, |f y| := by
  rw [robinSolution_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  have hf_abs : IntegrableOn (fun y ↦ |f y|) (Icc (-Real.pi) Real.pi) volume := hf.norm
  refine setIntegral_mono_on (integrableOn_greenRobin_mul α x hf).norm
    (hf_abs.const_mul _) measurableSet_Icc fun y hy ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (greenRobin_pos hα hx hy)]
  exact mul_le_mul_of_nonneg_right (greenRobin_le_zero_zero hα hx hy) (abs_nonneg _)

/-- Non-negativity of `robinSolution α f` on `[-π, π]` for a.e. non-negative sources `f`. -/
theorem robinSolution_nonneg {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)] f) {x : ℝ}
    (hx : x ∈ Icc (-Real.pi) Real.pi) :
    0 ≤ robinSolution α f x := by
  rw [robinSolution_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf_nn, ae_restrict_mem measurableSet_Icc] with y hy_nn hy_mem
  exact mul_nonneg (greenRobin_pos hα hx hy_mem).le hy_nn

/-- Concavity of `robinSolution α f` on `[-π, π]` for a.e. non-negative integrable sources `f`. -/
theorem concaveOn_robinSolution {α : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)] f) :
    ConcaveOn ℝ (Icc (-Real.pi) Real.pi) (robinSolution α f) := by
  refine ⟨convex_Icc (-Real.pi) Real.pi, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, robinSolution_apply]
  have hint1 := (integrableOn_greenRobin_mul α x₁ hf).const_mul a
  have hint2 := (integrableOn_greenRobin_mul α x₂ hf).const_mul b
  have hint12 := integrableOn_greenRobin_mul α (a * x₁ + b * x₂) hf
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint1 hint2]
  refine integral_mono_ae (hint1.add hint2) hint12 ?_
  filter_upwards [hf_nn] with y hy
  have hker :
      a * greenRobin α x₁ y + b * greenRobin α x₂ y ≤ greenRobin α (a * x₁ + b * x₂) y := by
    simp only [greenRobin_apply]
    have hsplit : a * x₁ + b * x₂ - y = a * (x₁ - y) + b * (x₂ - y) := by
      calc a * x₁ + b * x₂ - y = a * x₁ + b * x₂ - (a + b) * y := by rw [hab, one_mul]
        _ = a * (x₁ - y) + b * (x₂ - y) := by ring
    have habs : |a * x₁ + b * x₂ - y| ≤ a * |x₁ - y| + b * |x₂ - y| := by
      rw [hsplit]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hc_part :
        a * (-(1 / 2) * robinConst α * x₁ * y + 1 / (2 * robinConst α)) +
            b * (-(1 / 2) * robinConst α * x₂ * y + 1 / (2 * robinConst α)) =
          -(1 / 2) * robinConst α * (a * x₁ + b * x₂) * y + 1 / (2 * robinConst α) := by
      calc a * (-(1 / 2) * robinConst α * x₁ * y + 1 / (2 * robinConst α)) +
              b * (-(1 / 2) * robinConst α * x₂ * y + 1 / (2 * robinConst α))
        _ = -(1 / 2) * robinConst α * (a * x₁ + b * x₂) * y +
              (a + b) * (1 / (2 * robinConst α)) := by ring
        _ = -(1 / 2) * robinConst α * (a * x₁ + b * x₂) * y + 1 / (2 * robinConst α) := by
          rw [hab, one_mul]
    linarith
  calc a * (greenRobin α x₁ y * f y) + b * (greenRobin α x₂ y * f y)
    _ = (a * greenRobin α x₁ y + b * greenRobin α x₂ y) * f y := by ring
    _ ≤ greenRobin α (a * x₁ + b * x₂) y * f y := mul_le_mul_of_nonneg_right hker hy

/-- Strict positivity of `robinSolution α f` on `[-π, π]` when `α > 0`, `0 ≤ᵐ f`, and `f` is not
a.e. zero on `[-π, π]`. -/
theorem robinSolution_pos {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)] f)
    (hf_ne : ¬ f =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)] 0) {x : ℝ}
    (hx : x ∈ Icc (-Real.pi) Real.pi) :
    0 < robinSolution α f x := by
  let μ := volume.restrict (Icc (-Real.pi) Real.pi)
  rw [robinSolution_apply, setIntegral_pos_iff_support_of_nonneg_ae]
  · refine pos_iff_ne_zero.mpr fun hsupp ↦ hf_ne ?_
    have hprod_zero : (fun y ↦ greenRobin α x y * f y) =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Icc]
      exact hsupp
    filter_upwards [hprod_zero, ae_restrict_mem measurableSet_Icc] with y hy hy_mem
    exact (mul_eq_zero.mp hy).resolve_left (greenRobin_pos hα hx hy_mem).ne'
  · filter_upwards [hf_nn, ae_restrict_mem measurableSet_Icc] with y hy_nn hy_mem
    exact mul_nonneg (greenRobin_pos hα hx hy_mem).le hy_nn
  · exact integrableOn_greenRobin_mul α x hf

/-- For a.e. non-negative integrable `f`, `robinSolution α f` attains its minimum over `[-π, π]`
at `-π` or at `π`. -/
theorem robinSolution_isMinOn_endpoints {α : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)] f) :
    IsMinOn (robinSolution α f) (Icc (-Real.pi) Real.pi) (-Real.pi) ∨
      IsMinOn (robinSolution α f) (Icc (-Real.pi) Real.pi) Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hconc := concaveOn_robinSolution (α := α) hf hf_nn
  have hmin_le :
      ∀ x ∈ Icc (-Real.pi) Real.pi,
        min (robinSolution α f (-Real.pi)) (robinSolution α f Real.pi) ≤
          robinSolution α f x := by
    intro x hx
    let a : ℝ := (Real.pi - x) / (2 * Real.pi)
    let b : ℝ := (x + Real.pi) / (2 * Real.pi)
    have ha : 0 ≤ a := div_nonneg (by linarith [hx.2]) (by positivity)
    have hb : 0 ≤ b := div_nonneg (by linarith [hx.1]) (by positivity)
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp [hpi.ne']
      ring
    have hcomb : a * (-Real.pi) + b * Real.pi = x := by
      dsimp [a, b]
      field_simp [hpi.ne']
      ring
    have hval := hconc.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ ha hb hab
    simp only [smul_eq_mul, hcomb] at hval
    have hm1 : min (robinSolution α f (-Real.pi)) (robinSolution α f Real.pi) ≤
        robinSolution α f (-Real.pi) := min_le_left _ _
    have hm2 : min (robinSolution α f (-Real.pi)) (robinSolution α f Real.pi) ≤
        robinSolution α f Real.pi := min_le_right _ _
    calc min (robinSolution α f (-Real.pi)) (robinSolution α f Real.pi)
      _ = (a + b) * min (robinSolution α f (-Real.pi)) (robinSolution α f Real.pi) := by
        rw [hab, one_mul]
      _ ≤ a * robinSolution α f (-Real.pi) + b * robinSolution α f Real.pi := by
        nlinarith
      _ ≤ robinSolution α f x := hval
  rcases le_total (robinSolution α f (-Real.pi)) (robinSolution α f Real.pi) with hle | hle
  · left
    intro x hx
    have h := hmin_le x hx
    rwa [min_eq_left hle] at h
  · right
    intro x hx
    have h := hmin_le x hx
    rwa [min_eq_right hle] at h

/-- For `α > 0`, `0 ≤ᵐ f`, and `f` not a.e. zero on `[-π, π]`, `robinSolution α f` does not
attain its maximum over `[-π, π]` at either endpoint `-π` or `π`. -/
theorem not_isMaxOn_robinSolution_endpoints {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)] f)
    (hf_ne : ¬ f =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)] 0) :
    ¬ IsMaxOn (robinSolution α f) (Icc (-Real.pi) Real.pi) (-Real.pi) ∧
      ¬ IsMaxOn (robinSolution α f) (Icc (-Real.pi) Real.pi) Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let u := robinSolution α f
  let s := Icc (-Real.pi) Real.pi
  have hsol := isRobinSolution_robinSolution hα hf
  have hdiv_zero : Tendsto (fun n : ℕ ↦ Real.pi / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  constructor
  · intro hmax
    have hu_pos : 0 < u (-Real.pi) := robinSolution_pos hα hf hf_nn hf_ne ⟨le_rfl, by linarith⟩
    have hd_pos : 0 < derivWithin u s (-Real.pi) := by
      have := hsol.robin_left
      nlinarith
    have hd_at : HasDerivWithinAt u (derivWithin u s (-Real.pi)) s (-Real.pi) := by
      rw [derivWithin_robinSolution hf ⟨le_rfl, by linarith⟩]
      exact hasDerivWithinAt_robinSolution hf ⟨le_rfl, by linarith⟩
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd_at
    let seq : ℕ → ℝ := fun n ↦ -Real.pi + Real.pi / ((n : ℝ) + 1)
    have hseq_nhds : Tendsto seq atTop (𝓝 (-Real.pi)) := by
      simpa using (tendsto_const_nhds (x := -Real.pi)).add hdiv_zero
    have hseq_mem : ∀ n : ℕ, seq n ∈ s \ {-Real.pi} := by
      intro n
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < Real.pi / ((n : ℝ) + 1) := by positivity
      have hdiv_le : Real.pi / ((n : ℝ) + 1) ≤ Real.pi := div_le_self hpi.le hn1
      refine ⟨⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩, ?_⟩
      simp only [mem_singleton_iff]
      dsimp [seq]
      linarith
    have hseq_within : Tendsto seq atTop (𝓝[s \ {-Real.pi}] (-Real.pi)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_nhds, Eventually.of_forall hseq_mem⟩
    have hlim : Tendsto (slope u (-Real.pi) ∘ seq) atTop (𝓝 (derivWithin u s (-Real.pi))) :=
      hslope.comp hseq_within
    have hnonpos : ∀ n : ℕ, (slope u (-Real.pi) ∘ seq) n ≤ 0 := by
      intro n
      have hmem := hseq_mem n
      have hle : u (seq n) ≤ u (-Real.pi) := hmax hmem.1
      have hgt : -Real.pi < seq n := by
        dsimp [seq]
        have : 0 < Real.pi / ((n : ℝ) + 1) := by positivity
        linarith
      simp only [Function.comp_apply, slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hd_nonpos : derivWithin u s (-Real.pi) ≤ 0 :=
      le_of_tendsto hlim (Eventually.of_forall hnonpos)
    linarith
  · intro hmax
    have hu_pos : 0 < u Real.pi := robinSolution_pos hα hf hf_nn hf_ne ⟨by linarith, le_rfl⟩
    have hd_neg : derivWithin u s Real.pi < 0 := by
      have := hsol.robin_right
      nlinarith
    have hd_at : HasDerivWithinAt u (derivWithin u s Real.pi) s Real.pi := by
      rw [derivWithin_robinSolution hf ⟨by linarith, le_rfl⟩]
      exact hasDerivWithinAt_robinSolution hf ⟨by linarith, le_rfl⟩
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd_at
    let seq : ℕ → ℝ := fun n ↦ Real.pi - Real.pi / ((n : ℝ) + 1)
    have hseq_nhds : Tendsto seq atTop (𝓝 Real.pi) := by
      simpa using (tendsto_const_nhds (x := Real.pi)).sub hdiv_zero
    have hseq_mem : ∀ n : ℕ, seq n ∈ s \ {Real.pi} := by
      intro n
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < Real.pi / ((n : ℝ) + 1) := by positivity
      have hdiv_le : Real.pi / ((n : ℝ) + 1) ≤ Real.pi := div_le_self hpi.le hn1
      refine ⟨⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩, ?_⟩
      simp only [mem_singleton_iff]
      dsimp [seq]
      linarith
    have hseq_within : Tendsto seq atTop (𝓝[s \ {Real.pi}] Real.pi) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_nhds, Eventually.of_forall hseq_mem⟩
    have hlim : Tendsto (slope u Real.pi ∘ seq) atTop (𝓝 (derivWithin u s Real.pi)) :=
      hslope.comp hseq_within
    have hnonneg : ∀ n : ℕ, 0 ≤ (slope u Real.pi ∘ seq) n := by
      intro n
      have hmem := hseq_mem n
      have hle : u (seq n) ≤ u Real.pi := hmax hmem.1
      have hlt : seq n < Real.pi := by
        dsimp [seq]
        have : 0 < Real.pi / ((n : ℝ) + 1) := by positivity
        linarith
      simp only [Function.comp_apply, slope_def_field]
      exact div_nonneg_of_nonpos (by linarith) (by linarith)
    have hd_nonneg : 0 ≤ derivWithin u s Real.pi :=
      ge_of_tendsto hlim (Eventually.of_forall hnonneg)
    linarith

/-- If `x₁ < x₂` in `(-π, π)` are both points of maximum of `robinSolution α f` on `[-π, π]` for
an a.e. non-negative integrable source `f`, then `robinSolution α f` is constant on `[x₁, x₂]`. -/
theorem robinSolution_const_on_Icc_of_isMaxOn {α : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-Real.pi) Real.pi) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)] f) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Ioo (-Real.pi) Real.pi) (hx₂ : x₂ ∈ Ioo (-Real.pi) Real.pi) (hlt : x₁ < x₂)
    (hmax₁ : IsMaxOn (robinSolution α f) (Icc (-Real.pi) Real.pi) x₁)
    (hmax₂ : IsMaxOn (robinSolution α f) (Icc (-Real.pi) Real.pi) x₂) :
    ∀ x ∈ Icc x₁ x₂, robinSolution α f x = robinSolution α f x₁ := by
  have hconc := concaveOn_robinSolution (α := α) hf hf_nn
  have hx₁_s : x₁ ∈ Icc (-Real.pi) Real.pi := Ioo_subset_Icc_self hx₁
  have hx₂_s : x₂ ∈ Icc (-Real.pi) Real.pi := Ioo_subset_Icc_self hx₂
  have heq₁₂ : robinSolution α f x₁ = robinSolution α f x₂ :=
    le_antisymm (hmax₂ hx₁_s) (hmax₁ hx₂_s)
  intro x hx
  have hx_s : x ∈ Icc (-Real.pi) Real.pi := ⟨hx₁.1.le.trans hx.1, hx.2.trans hx₂.2.le⟩
  have hupper : robinSolution α f x ≤ robinSolution α f x₁ := hmax₁ hx_s
  let a : ℝ := (x₂ - x) / (x₂ - x₁)
  let b : ℝ := (x - x₁) / (x₂ - x₁)
  have hden : 0 < x₂ - x₁ := sub_pos.mpr hlt
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx.2) hden.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx.1) hden.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hden.ne']
    ring
  have hcomb : a * x₁ + b * x₂ = x := by
    dsimp [a, b]
    field_simp [hden.ne']
    ring
  have hlower := hconc.2 hx₁_s hx₂_s ha hb hab
  simp only [smul_eq_mul, hcomb, ← heq₁₂] at hlower
  have hlower' : robinSolution α f x₁ ≤ robinSolution α f x := by
    calc robinSolution α f x₁ = (a + b) * robinSolution α f x₁ := by rw [hab, one_mul]
      _ = a * robinSolution α f x₁ + b * robinSolution α f x₁ := by ring
      _ ≤ robinSolution α f x := hlower
  exact le_antisymm hupper hlower'

/-- Linearity `u_{c₁ f₁ + c₂ f₂} = c₁ u_{f₁} + c₂ u_{f₂}` of `robinSolution` for integrable
sources on `[-π, π]`. -/
theorem robinSolution_linear (α c₁ c₂ : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntegrableOn f₁ (Icc (-Real.pi) Real.pi) volume)
    (hf₂ : IntegrableOn f₂ (Icc (-Real.pi) Real.pi) volume) (x : ℝ) :
    robinSolution α (fun y ↦ c₁ * f₁ y + c₂ * f₂ y) x =
      c₁ * robinSolution α f₁ x + c₂ * robinSolution α f₂ x := by
  simp only [robinSolution_apply]
  have hi₁ := (integrableOn_greenRobin_mul α x hf₁).const_mul c₁
  have hi₂ := (integrableOn_greenRobin_mul α x hf₂).const_mul c₂
  have hrew :
      (fun y ↦ greenRobin α x y * (c₁ * f₁ y + c₂ * f₂ y)) =
        fun y ↦ c₁ * (greenRobin α x y * f₁ y) + c₂ * (greenRobin α x y * f₂ y) := by
    funext y
    ring
  rw [hrew, integral_add hi₁ hi₂, integral_const_mul, integral_const_mul]

/-! ### Reflection inequalities for Green's function -/

/-- The reflected half-interval `I` in polarization inequalities: `[b, π]` for `b > 0` and
`[-π, b]` for `b ≤ 0`. -/
def polarInterval (b : ℝ) : Set ℝ :=
  if 0 < b then Icc b Real.pi else Icc (-Real.pi) b

theorem polarInterval_def :
    polarInterval = fun b ↦ if 0 < b then Icc b Real.pi else Icc (-Real.pi) b := by
  rfl

@[simp, grind =]
theorem polarInterval_of_pos {b : ℝ} (hb : 0 < b) : polarInterval b = Icc b Real.pi := by
  simp [polarInterval, hb]

@[simp, grind =]
theorem polarInterval_of_nonpos {b : ℝ} (hb : b ≤ 0) : polarInterval b = Icc (-Real.pi) b := by
  simp [polarInterval, not_lt.mpr hb]

/-- For `b < 0`, `polarInterval b` is `[-π, b]`. -/
theorem polarInterval_of_neg {b : ℝ} (hb : b < 0) : polarInterval b = Icc (-Real.pi) b :=
  polarInterval_of_nonpos hb.le

private lemma mul_sub_nonneg_of_mem_polarInterval {b z : ℝ}
    (hb : b ∈ Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi) (hz : z ∈ polarInterval b) :
    0 ≤ b * (z - b) := by
  rcases hb with hb_neg | hb_pos
  · rw [polarInterval_of_neg hb_neg.2] at hz
    exact mul_nonneg_of_nonpos_of_nonpos hb_neg.2.le (sub_nonpos.mpr hz.2)
  · rw [polarInterval_of_pos hb_pos.1] at hz
    exact mul_nonneg hb_pos.1.le (sub_nonneg.mpr hz.1)

/-- Symmetric sum reflection inequality
`G(x, y) + G(2b - x, y) ≤ G(x, 2b - y) + G(2b - x, 2b - y)` for `y ∈ polarInterval b`. -/
theorem greenRobin_add_reflect_le {α b x y : ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi) (hy : y ∈ polarInterval b) :
    greenRobin α x y + greenRobin α (2 * b - x) y ≤
      greenRobin α x (2 * b - y) + greenRobin α (2 * b - x) (2 * b - y) := by
  have hc : 0 < robinConst α := robinConst_pos hα
  have hby : 0 ≤ b * (y - b) := mul_sub_nonneg_of_mem_polarInterval hb hy
  have habs1 : |2 * b - x - (2 * b - y)| = |x - y| := by
    rw [show 2 * b - x - (2 * b - y) = -(x - y) by ring, abs_neg]
  have habs2 : |2 * b - x - y| = |x - (2 * b - y)| := by
    rw [show 2 * b - x - y = -(x - (2 * b - y)) by ring, abs_neg]
  have hdiff :
      (greenRobin α x (2 * b - y) + greenRobin α (2 * b - x) (2 * b - y)) -
          (greenRobin α x y + greenRobin α (2 * b - x) y) =
        2 * robinConst α * (b * (y - b)) := by
    simp only [greenRobin_apply]
    rw [habs1, habs2]
    ring
  nlinarith

/-- Left-reflection sum inequality
`G(x, y) + G(x, 2b - y) ≤ G(2b - x, y) + G(2b - x, 2b - y)` for `x ∈ polarInterval b`. -/
theorem greenRobin_reflect_left_add_le {α b x y : ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi) (hx : x ∈ polarInterval b) :
    greenRobin α x y + greenRobin α x (2 * b - y) ≤
      greenRobin α (2 * b - x) y + greenRobin α (2 * b - x) (2 * b - y) := by
  have h := greenRobin_add_reflect_le (x := y) hα hb hx
  simpa only [greenRobin_symm α y x, greenRobin_symm α (2 * b - y) x,
    greenRobin_symm α y (2 * b - x), greenRobin_symm α (2 * b - y) (2 * b - x)] using h

/-- Tail reflection inequality `G(x, y) ≤ G(2b - x, y)` for `b ∈ (-π, 0)`, `x ∈ [-π, b]`, and
`y ∈ [2b + π, π]`. -/
theorem greenRobin_le_reflect_of_neg {α b x y : ℝ} (hα : 0 < α) (hb : b ∈ Ioo (-Real.pi) 0)
    (hx : x ∈ Icc (-Real.pi) b) (hy : y ∈ Icc (2 * b + Real.pi) Real.pi) :
    greenRobin α x y ≤ greenRobin α (2 * b - x) y := by
  have hc : 0 < robinConst α := robinConst_pos hα
  have hcpi : robinConst α * Real.pi < 1 := robinConst_mul_pi_lt_one hα
  have hxy : x ≤ y := by linarith [hb.1, hx.1, hx.2, hy.1]
  have hx'y : 2 * b - x ≤ y := by linarith [hx.1, hy.1]
  rw [greenRobin_apply, greenRobin_apply, abs_of_nonpos (sub_nonpos.mpr hxy),
    abs_of_nonpos (sub_nonpos.mpr hx'y)]
  have hdiff :
      (-(1 / 2) * robinConst α * (2 * b - x) * y - (1 / 2) * (-(2 * b - x - y)) +
          1 / (2 * robinConst α)) -
        (-(1 / 2) * robinConst α * x * y - (1 / 2) * (-(x - y)) +
          1 / (2 * robinConst α)) =
        (b - x) * (1 - robinConst α * y) := by
    ring
  have h1 : 0 ≤ b - x := sub_nonneg.mpr hx.2
  have h2 : 0 ≤ 1 - robinConst α * y := by nlinarith [hy.2]
  nlinarith

/-- Tail reflection inequality `G(x, y) ≤ G(2b - x, y)` for `b ∈ (0, π)`, `x ∈ [b, π]`, and
`y ∈ [-π, 2b - π]`. -/
theorem greenRobin_le_reflect_of_pos {α b x y : ℝ} (hα : 0 < α) (hb : b ∈ Ioo 0 Real.pi)
    (hx : x ∈ Icc b Real.pi) (hy : y ∈ Icc (-Real.pi) (2 * b - Real.pi)) :
    greenRobin α x y ≤ greenRobin α (2 * b - x) y := by
  have hb' : -b ∈ Ioo (-Real.pi) 0 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hx' : -x ∈ Icc (-Real.pi) (-b) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : -y ∈ Icc (2 * (-b) + Real.pi) Real.pi := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h := greenRobin_le_reflect_of_neg hα hb' hx' hy'
  rw [greenRobin_neg_neg, show 2 * (-b) - -x = -(2 * b - x) by ring, greenRobin_neg_neg] at h
  exact h

end Papers.arxiv_2312_12535

end
