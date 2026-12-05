module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helder Rojas, Cirilo Alvarez, Nilton Rojas,
   "Statistical Hypothesis Testing for Information Value (IV)", arXiv:2309.13183,
   https://arxiv.org/abs/2309.13183. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13183.Defs
public import TauCeti.Probability.Distributions.Categorical.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.LiminfLimsup

import TauCeti.Probability.StrongLaw
import TauCeti.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Almost Sure Consistency of the Empirical Jeffreys Divergence Estimator

This file formalizes the almost sure consistency result of Rojas, Alvarez, and Rojas
(`arXiv:2309.13183`) for the empirical Jeffreys divergence (Information Value) estimator on finite
positive categorical distributions:

1. **First-order derivatives and second-order Taylor remainder for `jeffreysScalarPhi`**:
   Explicit partial derivatives `jeffreysScalarPhiDx` and `jeffreysScalarPhiDy`, differentiability
   on $(0, \infty)^2$, the quadratic Taylor remainder estimate
   `jeffreysScalarPhi_taylor_remainder_bound` on neighborhoods of positive points, the deterministic
   ratio bound `abs_sum_jeffreysScalarPhi_sub_div_le`, and the asymptotic upper-bound expression
   `theorem1RHS`.
2. **Independent-stream strong law and bivariate consistency**:
   Pointwise and uniform strong laws (`tendsto_streamFreq_ae`, `tendsto_streamSupDev_ae`,
   `tendsto_streamSupDevC_ae`), convergence of the empirical Jeffreys divergence
   `tendsto_streamJeffreysDiv_ae`, and the bivariate `atTop ×ˢ atTop` `limsup` bound
   `stream_jeffreysDiv_asymptotic_consistency` under the product of independent infinite product
   categorical measures.
3. **Joint i.i.d. sample strong law and consistency**:
   Strong laws for class counts and empirical conditional frequencies
   (`tendsto_jointPosCount_div_ae`, `tendsto_jointNegCount_div_ae`,
   `tendsto_jointPosCount_atTop_ae`, `tendsto_jointNegCount_atTop_ae`, `tendsto_jointEmpP_ae`,
   `tendsto_jointEmpQ_ae`), uniform deviation convergence (`tendsto_supDevA_ae`,
   `tendsto_supDevB_ae`, `tendsto_supDevC_ae`), estimator convergence
   `tendsto_jointEmpJeffreysDiv_ae`, and the joint sample consistency theorem
   `joint_jeffreysDiv_asymptotic_consistency` (plus the `jointSimplex` corollary
   `jointSimplex_jeffreysDiv_asymptotic_consistency`).
4. **Non-vacuity witnesses**:
   Explicit instantiations of both consistency results on concrete positive `binomTiltStdSimplex`
   distributions and on strictly positive-divergence distributions.

## Main declarations

- `Papers.arxiv_2309_13183.jeffreysScalarPhiDx`,
  `Papers.arxiv_2309_13183.jeffreysScalarPhiDy`,
  `Papers.arxiv_2309_13183.hasDerivAt_jeffreysScalarPhi_left`,
  `Papers.arxiv_2309_13183.hasDerivAt_jeffreysScalarPhi_right`,
  `Papers.arxiv_2309_13183.jeffreysScalarPhi_taylor_remainder_bound`,
  `Papers.arxiv_2309_13183.theorem1RHS`,
  `Papers.arxiv_2309_13183.abs_sum_jeffreysScalarPhi_sub_div_le`,
  `Papers.arxiv_2309_13183.abs_jeffreysDivReal_sub_div_le`.
- `Papers.arxiv_2309_13183.tendsto_streamFreq_ae`,
  `Papers.arxiv_2309_13183.tendsto_streamSupDev_ae`,
  `Papers.arxiv_2309_13183.tendsto_streamSupDevC_ae`,
  `Papers.arxiv_2309_13183.tendsto_streamJeffreysDiv_ae`,
  `Papers.arxiv_2309_13183.isBoundedUnder_stream_jeffreysDiv_ratio_ae`,
  `Papers.arxiv_2309_13183.stream_jeffreysDiv_asymptotic_consistency`.
- `Papers.arxiv_2309_13183.tendsto_jointPosCount_div_ae`,
  `Papers.arxiv_2309_13183.tendsto_jointNegCount_div_ae`,
  `Papers.arxiv_2309_13183.tendsto_jointPosCount_atTop_ae`,
  `Papers.arxiv_2309_13183.tendsto_jointNegCount_atTop_ae`,
  `Papers.arxiv_2309_13183.tendsto_jointEmpP_ae`,
  `Papers.arxiv_2309_13183.tendsto_jointEmpQ_ae`,
  `Papers.arxiv_2309_13183.tendsto_supDevA_ae`,
  `Papers.arxiv_2309_13183.tendsto_supDevB_ae`,
  `Papers.arxiv_2309_13183.tendsto_supDevC_ae`,
  `Papers.arxiv_2309_13183.tendsto_jointEmpJeffreysDiv_ae`,
  `Papers.arxiv_2309_13183.isBoundedUnder_joint_jeffreysDiv_ratio_ae`,
  `Papers.arxiv_2309_13183.joint_jeffreysDiv_asymptotic_consistency`,
  `Papers.arxiv_2309_13183.jointSimplex_jeffreysDiv_asymptotic_consistency`,
  `Papers.arxiv_2309_13183.nonvacuity_binomTiltStdSimplex_consistency`,
  `Papers.arxiv_2309_13183.exists_positiveSimplex_jeffreysDiv_pos_consistency`.

## Source correspondence

Corresponds to `sample.tex`:
- Hypothesis-testing section (`\label{test}`, almost sure consistency result) and consistency
  proof appendix: Taylor expansion and remainder bound on `jeffreysScalarPhi`, strong law
  convergence of class counts and empirical distributions, and the normalized `limsup` bound
  `theorem1RHS`.

## Formalization Notes

None. (The consistency proof in the appendix of `arXiv:2309.13183` writes independent midpoint
parameters `\theta_j, \eta_j` in the multivariate Taylor remainder and several `n`/`m` subscript
typos in intermediate steps; the formalization avoids those issues by expanding along the segment
`[0, 1]` and working directly with the exact `n`, `m` indices.)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Convexity
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_13183

/-! ### Derivatives, Taylor remainder, and deterministic consistency bound -/

section TaylorAndDeterministic

/-- First partial derivative `\partial_x \phi(x, y) = 1 + \log(x / y) - y / x` of
`jeffreysScalarPhi` for `x, y > 0`. -/
noncomputable def jeffreysScalarPhiDx (x y : ℝ) : ℝ :=
  1 + Real.log (x / y) - y / x

/-- First partial derivative `\partial_y \phi(x, y) = 1 + \log(y / x) - x / y` of
`jeffreysScalarPhi` for `x, y > 0`. -/
noncomputable def jeffreysScalarPhiDy (x y : ℝ) : ℝ :=
  1 + Real.log (y / x) - x / y

/-- Definitional unfolding of `jeffreysScalarPhiDx`. -/
theorem jeffreysScalarPhiDx_def (x y : ℝ) :
    jeffreysScalarPhiDx x y = 1 + Real.log (x / y) - y / x := rfl

/-- Definitional unfolding of `jeffreysScalarPhiDy`. -/
theorem jeffreysScalarPhiDy_def (x y : ℝ) :
    jeffreysScalarPhiDy x y = 1 + Real.log (y / x) - x / y := rfl

/-- Symmetry relating the two partial derivatives of `jeffreysScalarPhi`. -/
theorem jeffreysScalarPhiDy_eq_dx_swap (x y : ℝ) :
    jeffreysScalarPhiDy x y = jeffreysScalarPhiDx y x := rfl

/-- Triangle-inequality upper bound on `|jeffreysScalarPhiDx x y|` for positive reals. -/
theorem abs_jeffreysScalarPhiDx_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |jeffreysScalarPhiDx x y| ≤ |1 + Real.log (x / y)| + y / x := by
  rw [jeffreysScalarPhiDx_def]
  calc
    |1 + Real.log (x / y) - y / x| ≤ |1 + Real.log (x / y)| + |y / x| := abs_sub _ _
    _ = |1 + Real.log (x / y)| + y / x := by rw [abs_of_pos (div_pos hy hx)]

/-- Triangle-inequality upper bound on `|jeffreysScalarPhiDy x y|` for positive reals. -/
theorem abs_jeffreysScalarPhiDy_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |jeffreysScalarPhiDy x y| ≤ |1 + Real.log (y / x)| + x / y :=
  abs_jeffreysScalarPhiDx_le hy hx

/-- Partial derivative of `x ↦ jeffreysScalarPhi x y₀` at `x₀ > 0` for `y₀ > 0`. -/
theorem hasDerivAt_jeffreysScalarPhi_left {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    HasDerivAt (fun x ↦ jeffreysScalarPhi x y₀) (jeffreysScalarPhiDx x₀ y₀) x₀ := by
  have hsub : HasDerivAt (fun x ↦ x - y₀) 1 x₀ := (hasDerivAt_id x₀).sub_const y₀
  have hlog : HasDerivAt (fun x ↦ Real.log x - Real.log y₀) (1 / x₀) x₀ := by
    simpa using ((hasDerivAt_id x₀).log hx₀.ne').sub_const (Real.log y₀)
  have hmul : HasDerivAt (fun x ↦ (x - y₀) * (Real.log x - Real.log y₀))
      (1 * (Real.log x₀ - Real.log y₀) + (x₀ - y₀) * (1 / x₀)) x₀ :=
    hsub.fun_mul hlog
  have hderiv : 1 * (Real.log x₀ - Real.log y₀) + (x₀ - y₀) * (1 / x₀) =
      jeffreysScalarPhiDx x₀ y₀ := by
    rw [jeffreysScalarPhiDx_def, Real.log_div hx₀.ne' hy₀.ne']
    field_simp [hx₀.ne']
    ring
  rw [hderiv] at hmul
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx₀] with x hx
  rw [jeffreysScalarPhi_def, Real.log_div hx.ne' hy₀.ne']

/-- Partial derivative of `y ↦ jeffreysScalarPhi x₀ y` at `y₀ > 0` for `x₀ > 0`. -/
theorem hasDerivAt_jeffreysScalarPhi_right {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    HasDerivAt (fun y ↦ jeffreysScalarPhi x₀ y) (jeffreysScalarPhiDy x₀ y₀) y₀ := by
  have hcomm : (fun y ↦ jeffreysScalarPhi x₀ y) = (fun y ↦ jeffreysScalarPhi y x₀) := by
    funext y; exact jeffreysScalarPhi_comm x₀ y
  rw [hcomm, jeffreysScalarPhiDy_eq_dx_swap]
  exact hasDerivAt_jeffreysScalarPhi_left hy₀ hx₀

private lemma segment_mem_half_to_three_halves {a b t : ℝ} (ha : 0 < a) (hb : |b - a| ≤ a / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a / 2 ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ 3 / 2 * a := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hb
  have ht_lo : t * (-(a / 2)) ≤ t * (b - a) := mul_le_mul_of_nonneg_left hlo ht0
  have ht_hi : t * (b - a) ≤ t * (a / 2) := mul_le_mul_of_nonneg_left hhi ht0
  have hhalf : 0 ≤ a / 2 := by positivity
  have ht_hi' : t * (a / 2) ≤ 1 * (a / 2) := mul_le_mul_of_nonneg_right ht1 hhalf
  constructor <;> linarith

private lemma segment_pos {a b t : ℝ} (ha : 0 < a) (hb : |b - a| ≤ a / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < a + t * (b - a) := by
  have h := (segment_mem_half_to_three_halves ha hb ht0 ht1).1
  linarith

private lemma jeffreys_segment_hasDerivAt {x₀ y₀ x₁ y₁ t : ℝ}
    (hu_pos : 0 < x₀ + t * (x₁ - x₀)) (hv_pos : 0 < y₀ + t * (y₁ - y₀)) :
    HasDerivAt (fun s ↦ jeffreysScalarPhi (x₀ + s * (x₁ - x₀)) (y₀ + s * (y₁ - y₀)))
      ((x₁ - x₀) * (1 + Real.log (x₀ + t * (x₁ - x₀)) - Real.log (y₀ + t * (y₁ - y₀)) -
          (y₀ + t * (y₁ - y₀)) / (x₀ + t * (x₁ - x₀))) +
        (y₁ - y₀) * (1 + Real.log (y₀ + t * (y₁ - y₀)) - Real.log (x₀ + t * (x₁ - x₀)) -
          (x₀ + t * (x₁ - x₀)) / (y₀ + t * (y₁ - y₀)))) t := by
  set dx := x₁ - x₀
  set dy := y₁ - y₀
  let u : ℝ → ℝ := fun s ↦ x₀ + s * dx
  let v : ℝ → ℝ := fun s ↦ y₀ + s * dy
  have hu0 : u t ≠ 0 := hu_pos.ne'
  have hv0 : v t ≠ 0 := hv_pos.ne'
  have hu : HasDerivAt u dx t := by
    simpa [u] using ((hasDerivAt_id t).mul_const dx).const_add x₀
  have hv : HasDerivAt v dy t := by
    simpa [v] using ((hasDerivAt_id t).mul_const dy).const_add y₀
  have hprod : HasDerivAt (fun s ↦ (u s - v s) * (Real.log (u s) - Real.log (v s)))
      ((dx - dy) * (Real.log (u t) - Real.log (v t)) +
        (u t - v t) * (dx / u t - dy / v t)) t :=
    (hu.fun_sub hv).fun_mul ((hu.log hu0).fun_sub (hv.log hv0))
  have hderiv : (dx - dy) * (Real.log (u t) - Real.log (v t)) +
      (u t - v t) * (dx / u t - dy / v t) =
      dx * (1 + Real.log (u t) - Real.log (v t) - v t / u t) +
        dy * (1 + Real.log (v t) - Real.log (u t) - u t / v t) := by
    field_simp [hu0, hv0]
    ring
  rw [hderiv] at hprod
  refine hprod.congr_of_eventuallyEq ?_
  have hu_cont : Continuous u := by fun_prop
  have hv_cont : Continuous v := by fun_prop
  have hopen : IsOpen {s : ℝ | 0 < u s ∧ 0 < v s} :=
    (isOpen_lt continuous_const hu_cont).inter (isOpen_lt continuous_const hv_cont)
  filter_upwards [hopen.mem_nhds ⟨hu_pos, hv_pos⟩] with s hs
  rw [jeffreysScalarPhi_def, Real.log_div hs.1.ne' hs.2.ne']

private lemma jeffreys_segment_deriv_hasDerivAt {x₀ y₀ x₁ y₁ t : ℝ}
    (hu_pos : 0 < x₀ + t * (x₁ - x₀)) (hv_pos : 0 < y₀ + t * (y₁ - y₀)) :
    HasDerivAt
      (fun s ↦ (x₁ - x₀) * (1 + Real.log (x₀ + s * (x₁ - x₀)) - Real.log (y₀ + s * (y₁ - y₀)) -
          (y₀ + s * (y₁ - y₀)) / (x₀ + s * (x₁ - x₀))) +
        (y₁ - y₀) * (1 + Real.log (y₀ + s * (y₁ - y₀)) - Real.log (x₀ + s * (x₁ - x₀)) -
          (x₀ + s * (x₁ - x₀)) / (y₀ + s * (y₁ - y₀))))
      (((x₀ + t * (x₁ - x₀)) + (y₀ + t * (y₁ - y₀))) *
        ((x₁ - x₀) / (x₀ + t * (x₁ - x₀)) - (y₁ - y₀) / (y₀ + t * (y₁ - y₀))) ^ 2) t := by
  set dx := x₁ - x₀
  set dy := y₁ - y₀
  let u : ℝ → ℝ := fun s ↦ x₀ + s * dx
  let v : ℝ → ℝ := fun s ↦ y₀ + s * dy
  have hu0 : u t ≠ 0 := hu_pos.ne'
  have hv0 : v t ≠ 0 := hv_pos.ne'
  have hu : HasDerivAt u dx t := by
    simpa [u] using ((hasDerivAt_id t).mul_const dx).const_add x₀
  have hv : HasDerivAt v dy t := by
    simpa [v] using ((hasDerivAt_id t).mul_const dy).const_add y₀
  have h1 : HasDerivAt (fun s ↦ 1 + Real.log (u s) - Real.log (v s) - v s / u s)
      (dx / u t - dy / v t - (dy * u t - v t * dx) / (u t) ^ 2) t := by
    have hlog :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add (hu.log hu0)).fun_sub (hv.log hv0)
    have hdiv := hv.fun_div hu hu0
    simpa only [zero_add] using hlog.fun_sub hdiv
  have h2 : HasDerivAt (fun s ↦ 1 + Real.log (v s) - Real.log (u s) - u s / v s)
      (dy / v t - dx / u t - (dx * v t - u t * dy) / (v t) ^ 2) t := by
    have hlog :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add (hv.log hv0)).fun_sub (hu.log hu0)
    have hdiv := hu.fun_div hv hv0
    simpa only [zero_add] using hlog.fun_sub hdiv
  have htot := (h1.const_mul dx).fun_add (h2.const_mul dy)
  have hderiv : dx * (dx / u t - dy / v t - (dy * u t - v t * dx) / (u t) ^ 2) +
      dy * (dy / v t - dx / u t - (dx * v t - u t * dy) / (v t) ^ 2) =
      (u t + v t) * (dx / u t - dy / v t) ^ 2 := by
    field_simp [hu0, hv0]
    ring
  rwa [hderiv] at htot

/-- Second-order Taylor remainder bound for `jeffreysScalarPhi` on a neighborhood of `(x₀, y₀)`
with `0 < x₀`, `0 < y₀`, `|x₁ - x₀| ≤ x₀ / 2`, and `|y₁ - y₀| ≤ y₀ / 2`. -/
theorem jeffreysScalarPhi_taylor_remainder_bound {x₀ y₀ x₁ y₁ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hx : |x₁ - x₀| ≤ x₀ / 2) (hy : |y₁ - y₀| ≤ y₀ / 2) :
    |jeffreysScalarPhi x₁ y₁ - jeffreysScalarPhi x₀ y₀ -
        ((x₁ - x₀) * jeffreysScalarPhiDx x₀ y₀ + (y₁ - y₀) * jeffreysScalarPhiDy x₀ y₀)| ≤
      3 * (x₀ + y₀) * (1 / x₀ + 1 / y₀) ^ 2 * (max |x₁ - x₀| |y₁ - y₀|) ^ 2 := by
  set dx := x₁ - x₀
  set dy := y₁ - y₀
  let u : ℝ → ℝ := fun t ↦ x₀ + t * dx
  let v : ℝ → ℝ := fun t ↦ y₀ + t * dy
  let g : ℝ → ℝ := fun t ↦ jeffreysScalarPhi (u t) (v t)
  let g₁ : ℝ → ℝ := fun t ↦
    dx * (1 + Real.log (u t) - Real.log (v t) - v t / u t) +
      dy * (1 + Real.log (v t) - Real.log (u t) - u t / v t)
  let g₂ : ℝ → ℝ := fun t ↦ (u t + v t) * (dx / u t - dy / v t) ^ 2
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g₁ t) t := by
    intro t ht
    exact jeffreys_segment_hasDerivAt (segment_pos hx₀ hx ht.1 ht.2)
      (segment_pos hy₀ hy ht.1 ht.2)
  have hg₁_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g₁ (g₂ t) t := by
    intro t ht
    exact jeffreys_segment_deriv_hasDerivAt (segment_pos hx₀ hx ht.1 ht.2)
      (segment_pos hy₀ hy ht.1 ht.2)
  let F : ℝ → ℝ := fun t ↦ g 1 - g t - (1 - t) * g₁ t
  let F' : ℝ → ℝ := fun t ↦ -(1 - t) * g₂ t
  let G : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
  let G' : ℝ → ℝ := fun t ↦ -2 * (1 - t)
  have hFc : ContinuousOn F (Set.Icc 0 1) := by
    intro t ht
    have hgc : ContinuousAt g t := (hg_deriv t ht).continuousAt
    have hg₁c : ContinuousAt g₁ t := (hg₁_deriv t ht).continuousAt
    exact ((continuousAt_const.sub hgc).sub
      ((continuousAt_const.sub continuousAt_id).mul hg₁c)).continuousWithinAt
  have hFF' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hmul := hsub.fun_mul (hg₁_deriv t ht')
    have hF := ((hasDerivAt_const t (g 1)).fun_sub (hg_deriv t ht')).fun_sub hmul
    have hF_eq : 0 - g₁ t - (-1 * g₁ t + (1 - t) * g₂ t) = F' t := by dsimp [F']; ring
    rwa [hF_eq] at hF
  have hGc : ContinuousOn G (Set.Icc 0 1) := by fun_prop
  have hGG' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (G' t) t := by
    intro t _
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hpow := hsub.fun_pow 2
    have hG_eq : ((2 : ℕ) : ℝ) * (1 - t) ^ (2 - 1) * (-1) = G' t := by dsimp [G']; norm_num
    rwa [hG_eq] at hpow
  obtain ⟨c, hc, hcmvt⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope F F' zero_lt_one hFc hFF' G G' hGc hGG'
  have hF1 : F 1 = 0 := by simp [F]
  have hF0 : F 0 = g 1 - g 0 - g₁ 0 := by simp [F]
  have hG1 : G 1 = 0 := by simp [G]
  have hG0 : G 0 = 1 := by simp [G]
  have hc_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc.2.ne'
  have hrem_eq : (1 - c) * g₂ c = (1 - c) * (2 * (g 1 - g 0 - g₁ 0)) := by
    rw [hG1, hG0, hF1, hF0] at hcmvt
    dsimp [F', G'] at hcmvt
    linarith
  have hrem : g 1 - g 0 - g₁ 0 = g₂ c / 2 := by
    have := mul_left_cancel₀ hc_ne hrem_eq
    linarith
  have hc_icc : c ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hc
  have hu_bds := segment_mem_half_to_three_halves hx₀ hx hc_icc.1 hc_icc.2
  have hv_bds := segment_mem_half_to_three_halves hy₀ hy hc_icc.1 hc_icc.2
  have hu_pos : 0 < u c := by linarith
  have hv_pos : 0 < v c := by linarith
  set δ := max |dx| |dy|
  have hdx_le : |dx| ≤ δ := le_max_left _ _
  have hdy_le : |dy| ≤ δ := le_max_right _ _
  have hδ_nonneg : 0 ≤ δ := le_max_of_le_left (abs_nonneg dx)
  have hdiff_abs : |dx / u c - dy / v c| ≤ 2 * (1 / x₀ + 1 / y₀) * δ := by
    calc
      |dx / u c - dy / v c| ≤ |dx / u c| + |dy / v c| := abs_sub _ _
      _ = |dx| / u c + |dy| / v c := by
        rw [abs_div, abs_div, abs_of_pos hu_pos, abs_of_pos hv_pos]
      _ ≤ δ / (x₀ / 2) + δ / (y₀ / 2) := by
        gcongr
        · exact hu_bds.1
        · exact hv_bds.1
      _ = 2 * (1 / x₀ + 1 / y₀) * δ := by ring
  have hsq : (dx / u c - dy / v c) ^ 2 ≤ 4 * (1 / x₀ + 1 / y₀) ^ 2 * δ ^ 2 := by
    rw [← sq_abs (dx / u c - dy / v c)]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
    linarith [show (2 * (1 / x₀ + 1 / y₀) * δ) ^ 2 =
      4 * (1 / x₀ + 1 / y₀) ^ 2 * δ ^ 2 by ring]
  have hg₂_nonneg : 0 ≤ g₂ c := by dsimp [g₂]; positivity
  have hg₂_bound : g₂ c / 2 ≤ 3 * (x₀ + y₀) * (1 / x₀ + 1 / y₀) ^ 2 * δ ^ 2 := by
    have huv_sum : u c + v c ≤ 3 / 2 * (x₀ + y₀) := by linarith [hu_bds.2, hv_bds.2]
    have hmul : (u c + v c) * (dx / u c - dy / v c) ^ 2 ≤
        (3 / 2 * (x₀ + y₀)) * (4 * (1 / x₀ + 1 / y₀) ^ 2 * δ ^ 2) := by
      exact mul_le_mul huv_sum hsq (sq_nonneg _) (by positivity)
    change g₂ c ≤ (3 / 2 * (x₀ + y₀)) * (4 * (1 / x₀ + 1 / y₀) ^ 2 * δ ^ 2) at hmul
    linarith
  have hg1 : g 1 = jeffreysScalarPhi x₁ y₁ := by simp [g, u, v, dx, dy]
  have hg0 : g 0 = jeffreysScalarPhi x₀ y₀ := by simp [g, u, v]
  have hg₁0 : g₁ 0 = dx * jeffreysScalarPhiDx x₀ y₀ + dy * jeffreysScalarPhiDy x₀ y₀ := by
    simp only [g₁, u, v, zero_mul, add_zero, jeffreysScalarPhiDx_def, jeffreysScalarPhiDy_def,
      Real.log_div hx₀.ne' hy₀.ne', Real.log_div hy₀.ne' hx₀.ne']
    ring
  rw [← hg1, ← hg0, ← hg₁0, hrem, abs_of_nonneg (by positivity)]
  exact hg₂_bound

/-- Absolute difference bound for `jeffreysScalarPhi` on a neighborhood of `(x₀, y₀)`. -/
theorem abs_jeffreysScalarPhi_sub_le {x₀ y₀ x₁ y₁ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hx : |x₁ - x₀| ≤ x₀ / 2) (hy : |y₁ - y₀| ≤ y₀ / 2) :
    |jeffreysScalarPhi x₁ y₁ - jeffreysScalarPhi x₀ y₀| ≤
      |x₁ - x₀| * |jeffreysScalarPhiDx x₀ y₀| + |y₁ - y₀| * |jeffreysScalarPhiDy x₀ y₀| +
        3 * (x₀ + y₀) * (1 / x₀ + 1 / y₀) ^ 2 * (max |x₁ - x₀| |y₁ - y₀|) ^ 2 := by
  set lin := (x₁ - x₀) * jeffreysScalarPhiDx x₀ y₀ + (y₁ - y₀) * jeffreysScalarPhiDy x₀ y₀
  have hrem := jeffreysScalarPhi_taylor_remainder_bound hx₀ hy₀ hx hy
  calc
    |jeffreysScalarPhi x₁ y₁ - jeffreysScalarPhi x₀ y₀|
      = |(jeffreysScalarPhi x₁ y₁ - jeffreysScalarPhi x₀ y₀ - lin) + lin| := by ring_nf
    _ ≤ |jeffreysScalarPhi x₁ y₁ - jeffreysScalarPhi x₀ y₀ - lin| + |lin| := abs_add_le _ _
    _ ≤ 3 * (x₀ + y₀) * (1 / x₀ + 1 / y₀) ^ 2 * (max |x₁ - x₀| |y₁ - y₀|) ^ 2 +
          (|(x₁ - x₀) * jeffreysScalarPhiDx x₀ y₀| + |(y₁ - y₀) * jeffreysScalarPhiDy x₀ y₀|) :=
        add_le_add hrem (abs_add_le _ _)
    _ = |x₁ - x₀| * |jeffreysScalarPhiDx x₀ y₀| + |y₁ - y₀| * |jeffreysScalarPhiDy x₀ y₀| +
          3 * (x₀ + y₀) * (1 / x₀ + 1 / y₀) ^ 2 * (max |x₁ - x₀| |y₁ - y₀|) ^ 2 := by
        rw [abs_mul, abs_mul]; ring

/-- Asymptotic upper-bound expression for the normalized deviation of the empirical Jeffreys
divergence between categorical distributions `p` and `q`. -/
noncomputable def theorem1RHS {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) : ℝ :=
  ∑ j : Fin r,
    (|1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))| +
      |1 + Real.log ((q.weights j : ℝ) / (p.weights j : ℝ))| +
      ((p.weights j : ℝ) ^ 2 + (q.weights j : ℝ) ^ 2) /
        ((p.weights j : ℝ) * (q.weights j : ℝ)))

/-- Definitional unfolding of `theorem1RHS`. -/
theorem theorem1RHS_def {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    theorem1RHS p q =
      ∑ j : Fin r,
        (|1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))| +
          |1 + Real.log ((q.weights j : ℝ) / (p.weights j : ℝ))| +
          ((p.weights j : ℝ) ^ 2 + (q.weights j : ℝ) ^ 2) /
            ((p.weights j : ℝ) * (q.weights j : ℝ))) := rfl

/-- Nonnegativity of `theorem1RHS`. -/
theorem theorem1RHS_nonneg {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    0 ≤ theorem1RHS p q := by
  rw [theorem1RHS_def]
  exact Finset.sum_nonneg fun j _ ↦ by positivity

/-- Alternative expanded form of `theorem1RHS` for positive simplices. -/
theorem theorem1RHS_eq_sum_add_div {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) :
    theorem1RHS p q =
      ∑ j : Fin r,
        (|1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))| +
          |1 + Real.log ((q.weights j : ℝ) / (p.weights j : ℝ))| +
          (q.weights j : ℝ) / (p.weights j : ℝ) + (p.weights j : ℝ) / (q.weights j : ℝ)) := by
  rw [theorem1RHS_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp0 : (p.weights j : ℝ) ≠ 0 := hp.ne_zero j
  have hq0 : (q.weights j : ℝ) ≠ 0 := hq.ne_zero j
  field_simp [hp0, hq0]
  ring

/-- The sum of the first-order derivative magnitudes of `jeffreysScalarPhi` at `(p, q)` is bounded
above by `theorem1RHS p q`. -/
theorem sum_abs_jeffreysScalarPhi_deriv_le {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) :
    ∑ j : Fin r,
        (|jeffreysScalarPhiDx (p.weights j : ℝ) (q.weights j : ℝ)| +
          |jeffreysScalarPhiDy (p.weights j : ℝ) (q.weights j : ℝ)|) ≤
      theorem1RHS p q := by
  rw [theorem1RHS_eq_sum_add_div hp hq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdx := abs_jeffreysScalarPhiDx_le (hp.pos j) (hq.pos j)
  have hdy := abs_jeffreysScalarPhiDy_le (hp.pos j) (hq.pos j)
  linarith

/-- Deterministic normalized deviation bound for any real vector pair `(u, v)` within half the
minimum positive coordinate of `(p, q)`. -/
theorem abs_sum_jeffreysScalarPhi_sub_div_le {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) (u v : Fin r → ℝ)
    (hu : ∀ j : Fin r, |u j - (p.weights j : ℝ)| ≤ (p.weights j : ℝ) / 2)
    (hv : ∀ j : Fin r, |v j - (q.weights j : ℝ)| ≤ (q.weights j : ℝ) / 2) :
    |(∑ j : Fin r, jeffreysScalarPhi (u j) (v j)) - jeffreysDivReal p q| /
        max (supDev u fun j ↦ (p.weights j : ℝ)) (supDev v fun j ↦ (q.weights j : ℝ)) ≤
      theorem1RHS p q +
        (∑ j : Fin r, 3 * ((p.weights j : ℝ) + (q.weights j : ℝ)) *
          (1 / (p.weights j : ℝ) + 1 / (q.weights j : ℝ)) ^ 2) *
          max (supDev u fun j ↦ (p.weights j : ℝ)) (supDev v fun j ↦ (q.weights j : ℝ)) := by
  set a : ℝ := supDev u fun j ↦ (p.weights j : ℝ)
  set b : ℝ := supDev v fun j ↦ (q.weights j : ℝ)
  set c : ℝ := max a b
  set K : ℝ := ∑ j : Fin r, 3 * ((p.weights j : ℝ) + (q.weights j : ℝ)) *
    (1 / (p.weights j : ℝ) + 1 / (q.weights j : ℝ)) ^ 2
  have ha_nonneg : 0 ≤ a := supDev_nonneg _ _
  have hc_nonneg : 0 ≤ c := le_max_of_le_left ha_nonneg
  have hK_nonneg : 0 ≤ K := Finset.sum_nonneg fun j _ ↦ by positivity
  rcases eq_or_lt_of_le hc_nonneg with hc0 | hc_pos
  · have h_rhs : 0 ≤ theorem1RHS p q + K * c :=
      add_nonneg (theorem1RHS_nonneg p q) (mul_nonneg hK_nonneg hc_nonneg)
    simpa [← hc0] using h_rhs
  · rw [div_le_iff₀ hc_pos]
    have hsum_le :
        |(∑ j : Fin r, jeffreysScalarPhi (u j) (v j)) - jeffreysDivReal p q| ≤
          ∑ j : Fin r, |jeffreysScalarPhi (u j) (v j) -
            jeffreysScalarPhi (p.weights j : ℝ) (q.weights j : ℝ)| := by
      rw [jeffreysDivReal_eq_sum_phi, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have hterm_le : ∀ j : Fin r,
        |jeffreysScalarPhi (u j) (v j) - jeffreysScalarPhi (p.weights j : ℝ) (q.weights j : ℝ)| ≤
          c * (|jeffreysScalarPhiDx (p.weights j : ℝ) (q.weights j : ℝ)| +
              |jeffreysScalarPhiDy (p.weights j : ℝ) (q.weights j : ℝ)|) +
            3 * ((p.weights j : ℝ) + (q.weights j : ℝ)) *
              (1 / (p.weights j : ℝ) + 1 / (q.weights j : ℝ)) ^ 2 * c ^ 2 := by
      intro j
      have hloc := abs_jeffreysScalarPhi_sub_le (hp.pos j) (hq.pos j) (hu j) (hv j)
      have huj : |u j - (p.weights j : ℝ)| ≤ c :=
        (abs_sub_le_supDev u (fun i ↦ (p.weights i : ℝ)) j).trans (le_max_left a b)
      have hvj : |v j - (q.weights j : ℝ)| ≤ c :=
        (abs_sub_le_supDev v (fun i ↦ (q.weights i : ℝ)) j).trans (le_max_right a b)
      have hmax : max |u j - (p.weights j : ℝ)| |v j - (q.weights j : ℝ)| ≤ c := max_le huj hvj
      have hsq : (max |u j - (p.weights j : ℝ)| |v j - (q.weights j : ℝ)|) ^ 2 ≤ c ^ 2 :=
        pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax 2
      have h1 :
          |u j - (p.weights j : ℝ)| * |jeffreysScalarPhiDx (p.weights j : ℝ) (q.weights j : ℝ)| ≤
            c * |jeffreysScalarPhiDx (p.weights j : ℝ) (q.weights j : ℝ)| :=
        mul_le_mul_of_nonneg_right huj (abs_nonneg _)
      have h2 :
          |v j - (q.weights j : ℝ)| * |jeffreysScalarPhiDy (p.weights j : ℝ) (q.weights j : ℝ)| ≤
            c * |jeffreysScalarPhiDy (p.weights j : ℝ) (q.weights j : ℝ)| :=
        mul_le_mul_of_nonneg_right hvj (abs_nonneg _)
      have h3 : 3 * ((p.weights j : ℝ) + (q.weights j : ℝ)) *
          (1 / (p.weights j : ℝ) + 1 / (q.weights j : ℝ)) ^ 2 *
          (max |u j - (p.weights j : ℝ)| |v j - (q.weights j : ℝ)|) ^ 2 ≤
          3 * ((p.weights j : ℝ) + (q.weights j : ℝ)) *
            (1 / (p.weights j : ℝ) + 1 / (q.weights j : ℝ)) ^ 2 * c ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
    have hagg := hsum_le.trans (Finset.sum_le_sum fun j _ ↦ hterm_le j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hagg
    have hderiv_le :=
      mul_le_mul_of_nonneg_left (sum_abs_jeffreysScalarPhi_deriv_le hp hq) hc_nonneg
    have hfinal : c * theorem1RHS p q + K * c ^ 2 = (theorem1RHS p q + K * c) * c := by ring
    linarith

/-- Epsilon-delta form of the deterministic ratio bound: for any `ε > 0`, sufficiently small
combined supremum deviation forces the normalized divergence error below `theorem1RHS p q + ε`. -/
theorem exists_pos_abs_sum_jeffreysScalarPhi_sub_div_le {r : ℕ}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v : Fin r → ℝ,
      max (supDev u fun j ↦ (p.weights j : ℝ)) (supDev v fun j ↦ (q.weights j : ℝ)) < δ →
        |(∑ j : Fin r, jeffreysScalarPhi (u j) (v j)) - jeffreysDivReal p q| /
            max (supDev u fun j ↦ (p.weights j : ℝ)) (supDev v fun j ↦ (q.weights j : ℝ)) ≤
          theorem1RHS p q + ε := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := Finset.univ_nonempty_iff.mpr p.nonempty
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin r ↦ min ((p.weights j : ℝ) / 2) ((q.weights j : ℝ) / 2)) hne
  set δ₀ : ℝ := min ((p.weights j₀ : ℝ) / 2) ((q.weights j₀ : ℝ) / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos (hp.pos j₀)) (half_pos (hq.pos j₀))
  set K : ℝ := ∑ j : Fin r, 3 * ((p.weights j : ℝ) + (q.weights j : ℝ)) *
    (1 / (p.weights j : ℝ) + 1 / (q.weights j : ℝ)) ^ 2
  have hK_nonneg : 0 ≤ K := Finset.sum_nonneg fun j _ ↦ by positivity
  refine ⟨min δ₀ (ε / (K + 1)), lt_min hδ₀_pos (div_pos hε (by linarith)), fun u v huv ↦ ?_⟩
  set c := max (supDev u fun j ↦ (p.weights j : ℝ)) (supDev v fun j ↦ (q.weights j : ℝ))
  have hc_lt_δ₀ : c < δ₀ := huv.trans_le (min_le_left _ _)
  have hc_lt_ε : c < ε / (K + 1) := huv.trans_le (min_le_right _ _)
  have hu : ∀ j : Fin r, |u j - (p.weights j : ℝ)| ≤ (p.weights j : ℝ) / 2 := fun j ↦ by
    have hj := hj₀ j (Finset.mem_univ j)
    exact (abs_sub_le_supDev u (fun i ↦ (p.weights i : ℝ)) j).trans
      ((le_max_left _ _).trans (hc_lt_δ₀.le.trans (hj.trans (min_le_left _ _))))
  have hv : ∀ j : Fin r, |v j - (q.weights j : ℝ)| ≤ (q.weights j : ℝ) / 2 := fun j ↦ by
    have hj := hj₀ j (Finset.mem_univ j)
    exact (abs_sub_le_supDev v (fun i ↦ (q.weights i : ℝ)) j).trans
      ((le_max_right _ _).trans (hc_lt_δ₀.le.trans (hj.trans (min_le_right _ _))))
  have hbound := abs_sum_jeffreysScalarPhi_sub_div_le hp hq u v hu hv
  have hKc : K * c ≤ ε := by
    have hmul : K * c ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hc_lt_ε.le hK_nonneg
    have hfrac : K * (ε / (K + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    exact hmul.trans hfrac
  exact hbound.trans (add_le_add_right hKc _)

/-- Simplex-level epsilon-delta deterministic ratio bound comparing `jeffreysDivReal p' q'` to
`jeffreysDivReal p q` near positive categorical distributions `p, q`. -/
theorem abs_jeffreysDivReal_sub_div_le {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p' q' : Convexity.StdSimplex ℝ≥0 (Fin r),
      max (supDev (fun j ↦ (p'.weights j : ℝ)) (fun j ↦ (p.weights j : ℝ)))
          (supDev (fun j ↦ (q'.weights j : ℝ)) (fun j ↦ (q.weights j : ℝ))) < δ →
        |jeffreysDivReal p' q' - jeffreysDivReal p q| /
            max (supDev (fun j ↦ (p'.weights j : ℝ)) (fun j ↦ (p.weights j : ℝ)))
              (supDev (fun j ↦ (q'.weights j : ℝ)) (fun j ↦ (q.weights j : ℝ))) ≤
          theorem1RHS p q + ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_abs_sum_jeffreysScalarPhi_sub_div_le hp hq hε
  refine ⟨δ, hδ_pos, fun p' q' hpq' ↦ ?_⟩
  rw [jeffreysDivReal_eq_sum_phi p' q']
  exact hδ (fun j ↦ (p'.weights j : ℝ)) (fun j ↦ (q'.weights j : ℝ)) hpq'

/-- Continuity of the finite sum of `jeffreysScalarPhi` along coordinatewise convergence to
positive categorical distributions. -/
theorem tendsto_sum_jeffreysScalarPhi_of_tendsto {ι : Type*} {F : Filter ι} {r : ℕ}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) {u v : ι → Fin r → ℝ}
    (hu : ∀ j : Fin r, Tendsto (fun i ↦ u i j) F (𝓝 (p.weights j : ℝ)))
    (hv : ∀ j : Fin r, Tendsto (fun i ↦ v i j) F (𝓝 (q.weights j : ℝ))) :
    Tendsto (fun i ↦ ∑ j : Fin r, jeffreysScalarPhi (u i j) (v i j)) F
      (𝓝 (jeffreysDivReal p q)) := by
  rw [jeffreysDivReal_eq_sum_phi]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  simp_rw [jeffreysScalarPhi_def]
  have hdiv : Tendsto (fun i ↦ u i j / v i j) F
      (𝓝 ((p.weights j : ℝ) / (q.weights j : ℝ))) :=
    (hu j).div (hv j) (hq.ne_zero j)
  have hlog : Tendsto (fun i ↦ Real.log (u i j / v i j)) F
      (𝓝 (Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)))) :=
    (Real.continuousAt_log (div_pos (hp.pos j) (hq.pos j)).ne').tendsto.comp hdiv
  exact ((hu j).sub (hv j)).mul hlog

private lemma limsup_ratio_le_theorem1RHS_of_tendsto_zero {ι : Type*} {F : Filter ι} [F.NeBot]
    {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) {u v : ι → Fin r → ℝ}
    (hC : Tendsto (fun i ↦
      max (supDev (u i) fun j ↦ (p.weights j : ℝ)) (supDev (v i) fun j ↦ (q.weights j : ℝ)))
      F (𝓝 0)) :
    Filter.IsBoundedUnder (· ≤ ·) F
        (fun i ↦ |(∑ j : Fin r, jeffreysScalarPhi (u i j) (v i j)) - jeffreysDivReal p q| /
          max (supDev (u i) fun j ↦ (p.weights j : ℝ))
            (supDev (v i) fun j ↦ (q.weights j : ℝ))) ∧
      Filter.limsup
          (fun i ↦ |(∑ j : Fin r, jeffreysScalarPhi (u i j) (v i j)) - jeffreysDivReal p q| /
            max (supDev (u i) fun j ↦ (p.weights j : ℝ))
              (supDev (v i) fun j ↦ (q.weights j : ℝ)))
          F ≤
        theorem1RHS p q := by
  set f : ι → ℝ := fun i ↦
    |(∑ j : Fin r, jeffreysScalarPhi (u i j) (v i j)) - jeffreysDivReal p q| /
      max (supDev (u i) fun j ↦ (p.weights j : ℝ)) (supDev (v i) fun j ↦ (q.weights j : ℝ))
  have hf_nonneg : ∀ i, 0 ≤ f i := fun i ↦
    div_nonneg (abs_nonneg _) (le_max_of_le_left (supDev_nonneg _ _))
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) F f :=
    Filter.isCoboundedUnder_le_of_le F hf_nonneg
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, f i ≤ theorem1RHS p q + ε := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_abs_sum_jeffreysScalarPhi_sub_div_le hp hq hε
    filter_upwards [hC.eventually (gt_mem_nhds hδ_pos)] with i hi
    exact hδ (u i) (v i) hi
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) F f := ⟨theorem1RHS p q + 1, hev 1 zero_lt_one⟩
  refine ⟨hbdd, ?_⟩
  refine (Filter.limsup_le_iff' hcob hbdd).mpr fun y hy ↦ ?_
  have hy' : theorem1RHS p q + (y - theorem1RHS p q) = y := by ring
  simpa only [hy'] using hev (y - theorem1RHS p q) (sub_pos.mpr hy)

end TaylorAndDeterministic

/-! ### Strong laws and consistency for independent streams -/

section IndependentStreams

private lemma streamJeffreysDiv_eq_sum_phi {r : ℕ} (n m : ℕ) (x y : ℕ → Fin r) :
    streamJeffreysDiv n m x y =
      ∑ j : Fin r, jeffreysScalarPhi (streamFreq n x j) (streamFreq m y j) := by
  simp only [streamJeffreysDiv_def, jeffreysScalarPhi_def]

private lemma tendsto_supDev_zero_of_tendsto {ι : Type*} {F : Filter ι} {r : ℕ}
    {u : ι → Fin r → ℝ} {v : Fin r → ℝ}
    (hu : ∀ j : Fin r, Tendsto (fun i ↦ u i j) F (𝓝 (v j))) :
    Tendsto (fun i ↦ supDev (u i) v) F (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hcoord : ∀ j : Fin r, ∀ᶠ i in F, |u i j - v j| < ε / 2 := fun j ↦
    Metric.tendsto_nhds.mp (hu j) (ε / 2) (half_pos hε)
  have hall : ∀ᶠ i in F, ∀ j : Fin r, |u i j - v j| < ε / 2 :=
    Filter.eventually_all.mpr hcoord
  filter_upwards [hall] with i hi
  have hle : supDev (u i) v ≤ ε / 2 :=
    (supDev_le_iff (u i) v).mpr ⟨(half_pos hε).le, fun j ↦ (hi j).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (supDev_nonneg _ _)]
  linarith

/-- Strong law of large numbers for all bin empirical frequencies of an i.i.d. categorical
stream. -/
theorem tendsto_streamFreq_ae {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p),
      ∀ j : Fin r, Tendsto (fun n : ℕ ↦ streamFreq n x j) atTop (𝓝 (p.weights j : ℝ)) := by
  refine ae_all_iff.mpr fun j ↦ ?_
  let Q := TauCeti.Probability.categoricalMeasure p
  let f : Fin r → ℝ := fun y ↦ if y = j then 1 else 0
  have hint : Integrable f Q := Integrable.of_finite
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi Q hint
  have hmean : ∫ y, f y ∂Q = (p.weights j : ℝ) := by
    rw [TauCeti.Probability.integral_categoricalMeasure]
    simp [f]
  rw [hmean] at hslln
  filter_upwards [hslln] with x hx
  have hfun : (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (x i)) =
      fun n : ℕ ↦ streamFreq n x j := by
    funext n
    rw [streamFreq_def, streamCount_eq_sum_ite, smul_eq_mul, inv_mul_eq_div]
    push_cast
    rfl
  rwa [hfun] at hx

/-- Almost sure convergence of the supremum deviation `streamSupDev` to `0` for an i.i.d.
categorical stream. -/
theorem tendsto_streamSupDev_ae {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p),
      Tendsto (fun n : ℕ ↦ streamSupDev p n x) atTop (𝓝 0) := by
  filter_upwards [tendsto_streamFreq_ae p] with x hx
  simpa only [streamSupDev_def] using tendsto_supDev_zero_of_tendsto hx

/-- Almost sure convergence of the combined supremum deviation `streamSupDevC` to `0` along
`(atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)` for two independent categorical streams. -/
theorem tendsto_streamSupDevC_ae {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    ∀ᵐ ω ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)),
      Tendsto (fun nm : ℕ × ℕ ↦ streamSupDevC p q nm.1 nm.2 ω.1 ω.2)
        (atTop ×ˢ atTop) (𝓝 0) := by
  filter_upwards [TauCeti.ae_of_ae_fst (tendsto_streamSupDev_ae p),
    TauCeti.ae_of_ae_snd (tendsto_streamSupDev_ae q)] with ω h1 h2
  simp_rw [streamSupDevC_def]
  have hmax := (h1.comp Filter.tendsto_fst).max (h2.comp Filter.tendsto_snd)
  simpa only [max_self, Function.comp_apply] using hmax

/-- Almost sure convergence of the two-stream empirical Jeffreys divergence `streamJeffreysDiv`
to `jeffreysDivReal p q` along `atTop ×ˢ atTop`. -/
theorem tendsto_streamJeffreysDiv_ae {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) :
    ∀ᵐ ω ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)),
      Tendsto (fun nm : ℕ × ℕ ↦ streamJeffreysDiv nm.1 nm.2 ω.1 ω.2)
        (atTop ×ˢ atTop) (𝓝 (jeffreysDivReal p q)) := by
  filter_upwards [TauCeti.ae_of_ae_fst (tendsto_streamFreq_ae p),
    TauCeti.ae_of_ae_snd (tendsto_streamFreq_ae q)] with ω h1 h2
  simp_rw [streamJeffreysDiv_eq_sum_phi]
  exact tendsto_sum_jeffreysScalarPhi_of_tendsto hp hq
    (fun j ↦ (h1 j).comp Filter.tendsto_fst)
    (fun j ↦ (h2 j).comp Filter.tendsto_snd)

/-- Almost sure eventual boundedness (below by `0` and above) of the normalized two-stream Jeffreys
divergence error along `atTop ×ˢ atTop`. -/
theorem isBoundedUnder_stream_jeffreysDiv_ratio_ae {r : ℕ}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) :
    ∀ᵐ ω ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)),
      Filter.IsBoundedUnder (· ≥ ·) (atTop ×ˢ atTop)
          (fun nm : ℕ × ℕ ↦
            |streamJeffreysDiv nm.1 nm.2 ω.1 ω.2 - jeffreysDivReal p q| /
              streamSupDevC p q nm.1 nm.2 ω.1 ω.2) ∧
        Filter.IsBoundedUnder (· ≤ ·) (atTop ×ˢ atTop)
          (fun nm : ℕ × ℕ ↦
            |streamJeffreysDiv nm.1 nm.2 ω.1 ω.2 - jeffreysDivReal p q| /
              streamSupDevC p q nm.1 nm.2 ω.1 ω.2) := by
  filter_upwards [tendsto_streamSupDevC_ae p q] with ω hC
  refine ⟨Filter.isBoundedUnder_of
    ⟨0, fun nm ↦ div_nonneg (abs_nonneg _) (streamSupDevC_nonneg _ _ _ _ _ _)⟩, ?_⟩
  simp_rw [streamJeffreysDiv_eq_sum_phi, streamSupDevC_def, streamSupDev_def] at hC ⊢
  exact (limsup_ratio_le_theorem1RHS_of_tendsto_zero hp hq hC).1

/-- Almost sure consistency of the empirical Jeffreys divergence for two independent categorical
streams along `(n, m) → (∞, ∞)` (`atTop ×ˢ atTop`). -/
theorem stream_jeffreysDiv_asymptotic_consistency {r : ℕ}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) :
    ∀ᵐ ω ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)),
      Filter.limsup
          (fun nm : ℕ × ℕ ↦
            |streamJeffreysDiv nm.1 nm.2 ω.1 ω.2 - jeffreysDivReal p q| /
              streamSupDevC p q nm.1 nm.2 ω.1 ω.2)
          (atTop ×ˢ atTop) ≤
        theorem1RHS p q := by
  filter_upwards [tendsto_streamSupDevC_ae p q] with ω hC
  simp_rw [streamJeffreysDiv_eq_sum_phi, streamSupDevC_def, streamSupDev_def] at hC ⊢
  exact (limsup_ratio_le_theorem1RHS_of_tendsto_zero hp hq hC).2

end IndependentStreams

/-! ### Strong laws and consistency for joint i.i.d. samples -/

section JointSamples

private lemma jointEmpJeffreysDiv_eq_sum_phi {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) :
    jointEmpJeffreysDiv N z =
      ∑ j : Fin r, jeffreysScalarPhi (jointEmpP N z j) (jointEmpQ N z j) := by
  simp only [jointEmpJeffreysDiv_def, jeffreysScalarPhi_def]

/-- Strong law of large numbers for the positive-target sample fraction `jointPosCount N z / N`.
-/
theorem tendsto_jointPosCount_div_ae {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure μ),
      Tendsto (fun N : ℕ ↦ (jointPosCount N z : ℝ) / (N : ℝ)) atTop (𝓝 (posMargin μ : ℝ)) := by
  let Q := TauCeti.Probability.categoricalMeasure μ
  let f : Fin r × Bool → ℝ := fun y ↦ if y.2 = true then 1 else 0
  have hint : Integrable f Q := Integrable.of_finite
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi Q hint
  have hmean : ∫ y, f y ∂Q = (posMargin μ : ℝ) := by
    rw [TauCeti.Probability.integral_categoricalMeasure, Fintype.sum_prod_type]
    simp [f, posMargin_def]
  rw [hmean] at hslln
  filter_upwards [hslln] with z hz
  have hfun : (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, f (z i)) =
      fun N : ℕ ↦ (jointPosCount N z : ℝ) / (N : ℝ) := by
    funext N
    rw [jointPosCount_eq_sum_ite, smul_eq_mul, inv_mul_eq_div]
    push_cast
    rfl
  rwa [hfun] at hz

/-- Strong law of large numbers for the negative-target sample fraction `jointNegCount N z / N`.
-/
theorem tendsto_jointNegCount_div_ae {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure μ),
      Tendsto (fun N : ℕ ↦ (jointNegCount N z : ℝ) / (N : ℝ)) atTop (𝓝 (negMargin μ : ℝ)) := by
  let Q := TauCeti.Probability.categoricalMeasure μ
  let f : Fin r × Bool → ℝ := fun y ↦ if y.2 = false then 1 else 0
  have hint : Integrable f Q := Integrable.of_finite
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi Q hint
  have hmean : ∫ y, f y ∂Q = (negMargin μ : ℝ) := by
    rw [TauCeti.Probability.integral_categoricalMeasure, Fintype.sum_prod_type]
    simp [f, negMargin_def]
  rw [hmean] at hslln
  filter_upwards [hslln] with z hz
  have hfun : (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, f (z i)) =
      fun N : ℕ ↦ (jointNegCount N z : ℝ) / (N : ℝ) := by
    funext N
    rw [jointNegCount_eq_sum_ite, smul_eq_mul, inv_mul_eq_div]
    push_cast
    rfl
  rwa [hfun] at hz

private lemma tendsto_nat_atTop_of_div_tendsto_pos {c : ℝ} (hc : 0 < c) {u : ℕ → ℕ}
    (hu : Tendsto (fun N : ℕ ↦ (u N : ℝ) / (N : ℝ)) atTop (𝓝 c)) :
    Tendsto u atTop atTop := by
  have hev : ∀ᶠ N : ℕ in atTop, (c / 2) * (N : ℝ) ≤ (u N : ℝ) := by
    have hlt := hu.eventually (lt_mem_nhds (half_lt_self hc))
    filter_upwards [hlt, eventually_ge_atTop 1] with N hN hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    exact (le_div_iff₀ hN_pos).mp hN.le
  have hlin : Tendsto (fun N : ℕ ↦ (c / 2) * (N : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (half_pos hc) tendsto_natCast_atTop_atTop
  exact tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' atTop hev hlin)

/-- Almost sure divergence of the positive-target sample count `jointPosCount N z → ∞` when
`0 < posMargin μ`. -/
theorem tendsto_jointPosCount_atTop_ae {r : ℕ} {μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)}
    (hpos : 0 < posMargin μ) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure μ),
      Tendsto (fun N : ℕ ↦ jointPosCount N z) atTop atTop := by
  filter_upwards [tendsto_jointPosCount_div_ae μ] with z hz
  exact tendsto_nat_atTop_of_div_tendsto_pos (NNReal.coe_pos.mpr hpos) hz

/-- Almost sure divergence of the negative-target sample count `jointNegCount N z → ∞` when
`0 < negMargin μ`. -/
theorem tendsto_jointNegCount_atTop_ae {r : ℕ} {μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)}
    (hneg : 0 < negMargin μ) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure μ),
      Tendsto (fun N : ℕ ↦ jointNegCount N z) atTop atTop := by
  filter_upwards [tendsto_jointNegCount_div_ae μ] with z hz
  exact tendsto_nat_atTop_of_div_tendsto_pos (NNReal.coe_pos.mpr hneg) hz

private lemma tendsto_jointBinPosCount_div_ae {r : ℕ}
    (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure μ),
      ∀ j : Fin r,
        Tendsto (fun N : ℕ ↦ (jointBinPosCount N z j : ℝ) / (N : ℝ)) atTop
          (𝓝 (μ.weights (j, true) : ℝ)) := by
  refine ae_all_iff.mpr fun j ↦ ?_
  let Q := TauCeti.Probability.categoricalMeasure μ
  let f : Fin r × Bool → ℝ := fun y ↦ if y = (j, true) then 1 else 0
  have hint : Integrable f Q := Integrable.of_finite
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi Q hint
  have hmean : ∫ y, f y ∂Q = (μ.weights (j, true) : ℝ) := by
    rw [TauCeti.Probability.integral_categoricalMeasure]
    simp [f]
  rw [hmean] at hslln
  filter_upwards [hslln] with z hz
  have hfun : (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, f (z i)) =
      fun N : ℕ ↦ (jointBinPosCount N z j : ℝ) / (N : ℝ) := by
    funext N
    rw [jointBinPosCount_eq_sum_ite, smul_eq_mul, inv_mul_eq_div]
    push_cast
    rfl
  rwa [hfun] at hz

private lemma tendsto_jointBinNegCount_div_ae {r : ℕ}
    (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure μ),
      ∀ j : Fin r,
        Tendsto (fun N : ℕ ↦ (jointBinNegCount N z j : ℝ) / (N : ℝ)) atTop
          (𝓝 (μ.weights (j, false) : ℝ)) := by
  refine ae_all_iff.mpr fun j ↦ ?_
  let Q := TauCeti.Probability.categoricalMeasure μ
  let f : Fin r × Bool → ℝ := fun y ↦ if y = (j, false) then 1 else 0
  have hint : Integrable f Q := Integrable.of_finite
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi Q hint
  have hmean : ∫ y, f y ∂Q = (μ.weights (j, false) : ℝ) := by
    rw [TauCeti.Probability.integral_categoricalMeasure]
    simp [f]
  rw [hmean] at hslln
  filter_upwards [hslln] with z hz
  have hfun : (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, f (z i)) =
      fun N : ℕ ↦ (jointBinNegCount N z j : ℝ) / (N : ℝ) := by
    funext N
    rw [jointBinNegCount_eq_sum_ite, smul_eq_mul, inv_mul_eq_div]
    push_cast
    rfl
  rwa [hfun] at hz

/-- Almost sure convergence of all positive-class empirical conditional bin probabilities
`jointEmpP N z j` to `(condPosSimplex μ hpos).weights j`. -/
theorem tendsto_jointEmpP_ae {r : ℕ} {μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)}
    (hpos : 0 < posMargin μ) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure μ),
      ∀ j : Fin r,
        Tendsto (fun N : ℕ ↦ jointEmpP N z j) atTop
          (𝓝 ((condPosSimplex μ hpos).weights j : ℝ)) := by
  filter_upwards [tendsto_jointPosCount_div_ae μ, tendsto_jointBinPosCount_div_ae μ]
    with z hz_pos hz_bin j
  have hlim : Tendsto
      (fun N : ℕ ↦ ((jointBinPosCount N z j : ℝ) / (N : ℝ)) / ((jointPosCount N z : ℝ) / (N : ℝ)))
      atTop (𝓝 ((μ.weights (j, true) : ℝ) / (posMargin μ : ℝ))) :=
    (hz_bin j).div hz_pos (NNReal.coe_pos.mpr hpos).ne'
  rw [weights_condPosSimplex, NNReal.coe_div]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [jointEmpP_def, div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Almost sure convergence of all negative-class empirical conditional bin probabilities
`jointEmpQ N z j` to `(condNegSimplex μ hneg).weights j`. -/
theorem tendsto_jointEmpQ_ae {r : ℕ} {μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)}
    (hneg : 0 < negMargin μ) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure μ),
      ∀ j : Fin r,
        Tendsto (fun N : ℕ ↦ jointEmpQ N z j) atTop
          (𝓝 ((condNegSimplex μ hneg).weights j : ℝ)) := by
  filter_upwards [tendsto_jointNegCount_div_ae μ, tendsto_jointBinNegCount_div_ae μ]
    with z hz_neg hz_bin j
  have hlim : Tendsto
      (fun N : ℕ ↦ ((jointBinNegCount N z j : ℝ) / (N : ℝ)) / ((jointNegCount N z : ℝ) / (N : ℝ)))
      atTop (𝓝 ((μ.weights (j, false) : ℝ) / (negMargin μ : ℝ))) :=
    (hz_bin j).div hz_neg (NNReal.coe_pos.mpr hneg).ne'
  rw [weights_condNegSimplex, NNReal.coe_div]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [jointEmpQ_def, div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Almost sure convergence of the positive-class supremum deviation `supDevA` to `0`. -/
theorem tendsto_supDevA_ae {r : ℕ} {μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)}
    (hpos : 0 < posMargin μ) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure μ),
      Tendsto (fun N : ℕ ↦ supDevA (condPosSimplex μ hpos) N z) atTop (𝓝 0) := by
  filter_upwards [tendsto_jointEmpP_ae hpos] with z hz
  simpa only [supDevA_def] using tendsto_supDev_zero_of_tendsto hz

/-- Almost sure convergence of the negative-class supremum deviation `supDevB` to `0`. -/
theorem tendsto_supDevB_ae {r : ℕ} {μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)}
    (hneg : 0 < negMargin μ) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure μ),
      Tendsto (fun N : ℕ ↦ supDevB (condNegSimplex μ hneg) N z) atTop (𝓝 0) := by
  filter_upwards [tendsto_jointEmpQ_ae hneg] with z hz
  simpa only [supDevB_def] using tendsto_supDev_zero_of_tendsto hz

/-- Almost sure convergence of the combined supremum deviation `supDevC` to `0`. -/
theorem tendsto_supDevC_ae {r : ℕ} {μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)}
    (hpos : 0 < posMargin μ) (hneg : 0 < negMargin μ) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure μ),
      Tendsto (fun N : ℕ ↦ supDevC (condPosSimplex μ hpos) (condNegSimplex μ hneg) N z)
        atTop (𝓝 0) := by
  filter_upwards [tendsto_supDevA_ae hpos, tendsto_supDevB_ae hneg] with z hA hB
  simp_rw [supDevC_def]
  simpa only [max_self] using hA.max hB

/-- Almost sure convergence of the joint-sample empirical Jeffreys divergence `jointEmpJeffreysDiv`
to `jeffreysDivReal (condPosSimplex μ hpos) (condNegSimplex μ hneg)`. -/
theorem tendsto_jointEmpJeffreysDiv_ae {r : ℕ} {μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)}
    (hpos : 0 < posMargin μ) (hneg : 0 < negMargin μ)
    (hp : IsPositiveSimplex (condPosSimplex μ hpos))
    (hq : IsPositiveSimplex (condNegSimplex μ hneg)) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure μ),
      Tendsto (fun N : ℕ ↦ jointEmpJeffreysDiv N z) atTop
        (𝓝 (jeffreysDivReal (condPosSimplex μ hpos) (condNegSimplex μ hneg))) := by
  filter_upwards [tendsto_jointEmpP_ae hpos, tendsto_jointEmpQ_ae hneg] with z hP hQ
  simp_rw [jointEmpJeffreysDiv_eq_sum_phi]
  exact tendsto_sum_jeffreysScalarPhi_of_tendsto hp hq hP hQ

/-- Almost sure eventual boundedness (below by `0` and above) of the normalized joint-sample
Jeffreys divergence error as `N → ∞`. -/
theorem isBoundedUnder_joint_jeffreysDiv_ratio_ae {r : ℕ}
    {μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)}
    (hpos : 0 < posMargin μ) (hneg : 0 < negMargin μ)
    (hp : IsPositiveSimplex (condPosSimplex μ hpos))
    (hq : IsPositiveSimplex (condNegSimplex μ hneg)) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure μ),
      Filter.IsBoundedUnder (· ≥ ·) atTop
          (fun N : ℕ ↦
            |jointEmpJeffreysDiv N z -
                jeffreysDivReal (condPosSimplex μ hpos) (condNegSimplex μ hneg)| /
              supDevC (condPosSimplex μ hpos) (condNegSimplex μ hneg) N z) ∧
        Filter.IsBoundedUnder (· ≤ ·) atTop
          (fun N : ℕ ↦
            |jointEmpJeffreysDiv N z -
                jeffreysDivReal (condPosSimplex μ hpos) (condNegSimplex μ hneg)| /
              supDevC (condPosSimplex μ hpos) (condNegSimplex μ hneg) N z) := by
  filter_upwards [tendsto_supDevC_ae hpos hneg] with z hC
  refine ⟨Filter.isBoundedUnder_of ⟨0, fun N ↦ div_nonneg (abs_nonneg _) (supDevC_nonneg _ _ _ _)⟩,
    ?_⟩
  simp_rw [jointEmpJeffreysDiv_eq_sum_phi, supDevC_def, supDevA_def, supDevB_def] at hC ⊢
  exact (limsup_ratio_le_theorem1RHS_of_tendsto_zero hp hq hC).1

/-- Almost sure consistency of the empirical Jeffreys divergence for a joint i.i.d. sample
`(X_i, Y_i) ~ categoricalMeasure μ` as the total sample size `N → ∞` (with both class counts
tending to `∞` almost surely). -/
theorem joint_jeffreysDiv_asymptotic_consistency {r : ℕ}
    {μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)}
    (hpos : 0 < posMargin μ) (hneg : 0 < negMargin μ)
    (hp : IsPositiveSimplex (condPosSimplex μ hpos))
    (hq : IsPositiveSimplex (condNegSimplex μ hneg)) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure μ),
      Filter.limsup
          (fun N : ℕ ↦
            |jointEmpJeffreysDiv N z -
                jeffreysDivReal (condPosSimplex μ hpos) (condNegSimplex μ hneg)| /
              supDevC (condPosSimplex μ hpos) (condNegSimplex μ hneg) N z)
          atTop ≤
        theorem1RHS (condPosSimplex μ hpos) (condNegSimplex μ hneg) := by
  filter_upwards [tendsto_supDevC_ae hpos hneg] with z hC
  simp_rw [jointEmpJeffreysDiv_eq_sum_phi, supDevC_def, supDevA_def, supDevB_def] at hC ⊢
  exact (limsup_ratio_le_theorem1RHS_of_tendsto_zero hp hq hC).2

/-- Corollary of `joint_jeffreysDiv_asymptotic_consistency` for a joint distribution
`jointSimplex π₁ hπ₁ p q` constructed from class weight `π₁ ∈ (0, 1)` and positive conditional
distributions `p, q`. -/
theorem jointSimplex_jeffreysDiv_asymptotic_consistency {r : ℕ} (π₁ : ℝ≥0) (hπ₁ : π₁ ≤ 1)
    (hπ₁_pos : 0 < π₁) (hπ₁_lt : π₁ < 1) {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦
        TauCeti.Probability.categoricalMeasure (jointSimplex π₁ hπ₁ p q)),
      Filter.limsup
          (fun N : ℕ ↦
            |jointEmpJeffreysDiv N z - jeffreysDivReal p q| / supDevC p q N z)
          atTop ≤
        theorem1RHS p q := by
  have hpos : 0 < posMargin (jointSimplex π₁ hπ₁ p q) := by simpa using hπ₁_pos
  have hneg : 0 < negMargin (jointSimplex π₁ hπ₁ p q) := by simpa [tsub_pos_iff_lt] using hπ₁_lt
  have hcp : condPosSimplex (jointSimplex π₁ hπ₁ p q) hpos = p :=
    condPosSimplex_jointSimplex hπ₁ hπ₁_pos p q
  have hcq : condNegSimplex (jointSimplex π₁ hπ₁ p q) hneg = q :=
    condNegSimplex_jointSimplex hπ₁ hπ₁_lt p q
  have hmain := joint_jeffreysDiv_asymptotic_consistency hpos hneg (hcp.symm ▸ hp) (hcq.symm ▸ hq)
  simpa only [hcp, hcq] using hmain

end JointSamples

/-! ### Non-vacuity witnesses on concrete positive simplices -/

section NonVacuity

/-- Concrete non-vacuity check instantiating both `stream_jeffreysDiv_asymptotic_consistency` and
`jointSimplex_jeffreysDiv_asymptotic_consistency` on distinct positive `binomTiltStdSimplex`
distributions (`r = 2`, `θ₁ = 1/2`, `θ₀ = 1/3`, imbalanced class rate `π₁ = 1/4`). -/
theorem nonvacuity_binomTiltStdSimplex_consistency :
    let p := binomTiltStdSimplex (r := 2) (by decide) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    let q := binomTiltStdSimplex (r := 2) (by decide) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
    (∀ᵐ ω ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)),
      Filter.limsup
          (fun nm : ℕ × ℕ ↦
            |streamJeffreysDiv nm.1 nm.2 ω.1 ω.2 - jeffreysDivReal p q| /
              streamSupDevC p q nm.1 nm.2 ω.1 ω.2)
          (atTop ×ˢ atTop) ≤
        theorem1RHS p q) ∧
      (∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦
          TauCeti.Probability.categoricalMeasure
            (jointSimplex (1 / 4 : ℝ≥0) (by rw [← NNReal.coe_le_coe]; norm_num) p q)),
        Filter.limsup
            (fun N : ℕ ↦
              |jointEmpJeffreysDiv N z - jeffreysDivReal p q| / supDevC p q N z)
            atTop ≤
          theorem1RHS p q) := by
  intro p q
  have hp : IsPositiveSimplex p :=
    isPositiveSimplex_binomTiltStdSimplex (r := 2) (by decide)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hq : IsPositiveSimplex q :=
    isPositiveSimplex_binomTiltStdSimplex (r := 2) (by decide)
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  have h14_le : (1 / 4 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have h14_pos : (0 : ℝ≥0) < 1 / 4 := by rw [← NNReal.coe_lt_coe]; norm_num
  have h14_lt : (1 / 4 : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; norm_num
  exact ⟨stream_jeffreysDiv_asymptotic_consistency hp hq,
    jointSimplex_jeffreysDiv_asymptotic_consistency (1 / 4 : ℝ≥0) h14_le h14_pos h14_lt hp hq⟩

/-- Non-vacuity witness with strictly positive divergence `0 < jeffreysDivReal p q`, verifying
both consistency statements on distinct positive distributions over `Fin 2`. -/
theorem exists_positiveSimplex_jeffreysDiv_pos_consistency :
    ∃ p q : Convexity.StdSimplex ℝ≥0 (Fin 2),
      IsPositiveSimplex p ∧ IsPositiveSimplex q ∧ 0 < jeffreysDivReal p q ∧
        (∀ᵐ ω ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
            (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)),
          Filter.limsup
              (fun nm : ℕ × ℕ ↦
                |streamJeffreysDiv nm.1 nm.2 ω.1 ω.2 - jeffreysDivReal p q| /
                  streamSupDevC p q nm.1 nm.2 ω.1 ω.2)
              (atTop ×ˢ atTop) ≤
            theorem1RHS p q) ∧
        (∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦
            TauCeti.Probability.categoricalMeasure
              (jointSimplex (1 / 4 : ℝ≥0) (by rw [← NNReal.coe_le_coe]; norm_num) p q)),
          Filter.limsup
              (fun N : ℕ ↦
                |jointEmpJeffreysDiv N z - jeffreysDivReal p q| / supDevC p q N z)
              atTop ≤
            theorem1RHS p q) := by
  obtain ⟨p, q, hp, hq, hpos⟩ := exists_positiveSimplex_jeffreysDivReal_pos
  have h14_le : (1 / 4 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have h14_pos : (0 : ℝ≥0) < 1 / 4 := by rw [← NNReal.coe_lt_coe]; norm_num
  have h14_lt : (1 / 4 : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; norm_num
  exact ⟨p, q, hp, hq, hpos, stream_jeffreysDiv_asymptotic_consistency hp hq,
    jointSimplex_jeffreysDiv_asymptotic_consistency (1 / 4 : ℝ≥0) h14_le h14_pos h14_lt hp hq⟩

end NonVacuity

end Papers.arxiv_2309_13183
