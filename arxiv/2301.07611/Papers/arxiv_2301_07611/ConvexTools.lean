module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2301_07611.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Convex.Strong
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Convex Analysis Tools (Appendix A) for $PV_e$-and-$M$ Inversion

This module formalizes Appendix A (`sec:tools_convex_ana`, lines 1628–1727) of
`JMFM_resubmission.tex` (`arXiv:2301.07611v2`), under standard
Lean axioms:

1. **First-order characterizations of strong convexity** (`lemma:equiv_charac_strg_conv`,
   lines 1637–1650): `equiv_charac_strg_conv` and `strongConvexOn_univ_iff_*` establish the
   mutual equivalence of `StrongConvexOn Set.univ μ f`, the tangent paraboloid lower bound,
   and gradient strong monotonicity on any real inner product space.
2. **Second-order characterization and Formalization Note #1**
   (`lemma:second_order_charac_strg_conv`, lines 1654–1661):
   `second_order_charac_strg_conv_counterexample` exhibits `fun _ : ℝ ↦ (0 : ℝ)`
   with `μ = 1` showing `D²f ≥ 0` does not imply `μ`-strong convexity, while
   `second_order_charac_strg_conv` proves the sharp repaired equivalence
   `StrongConvexOn Set.univ μ f ↔ ∀ x ξ, μ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x ξ ξ`.
3. **Gradient norm near a minimizer** (`cor:strong_convex_is_norm_near_minimizer`,
   lines 1665–1685): `strong_convex_is_norm_near_minimizer` proves
   `f x - f y ≤ (1 / (2 * μ)) * ‖fderiv ℝ f x‖ ^ 2`.
4. **Weak lower semi-continuity of convex integral functionals on $\mathring{H}^1(\mathbb{T}^3)$**
   (`lemma:cvx_en_implies_wk_lsc`, lines 1689–1727): `cvx_en_implies_wk_lsc` proves sequential
   weak lower semi-continuity on `ZeroMeanH1Dot`, establishing both lower and upper bounds on
   the sequence via Baire category on $L^2(\mathbb{T}^3, \mathbb{R}^3)$, Uniform Boundedness,
   and a measurable torus partition so `Filter.liminf` on `ℝ` is sound.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

/-! ### 1. First-Order Characterizations of Strong Convexity -/

section FirstOrderStrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equivalence between `StrongConvexOn Set.univ μ f` and the explicit `[0, 1]` inequality. -/
theorem strongConvexOn_univ_iff_ineq (μ : ℝ) (f : H → ℝ) :
    StrongConvexOn Set.univ μ f ↔
      ∀ x y : H, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        f (θ • x + (1 - θ) • y) ≤
          θ * f x + (1 - θ) * f y - θ * (1 - θ) * (μ / 2) * ‖x - y‖ ^ 2 := by
  constructor
  · intro hf x y θ hθ
    have h := hf.2 (Set.mem_univ x) (Set.mem_univ y) hθ.1 (sub_nonneg.mpr hθ.2)
      (add_sub_cancel θ 1)
    simpa only [smul_eq_mul, mul_assoc, mul_left_comm] using h
  · intro h
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hab_eq : b = 1 - a := eq_sub_of_add_eq' hab
    subst hab_eq
    simpa only [smul_eq_mul, mul_assoc, mul_left_comm] using h x y a ⟨ha, by linarith⟩

private lemma hasFDerivAt_sub_half_norm_sq {f : H → ℝ} (hf : Differentiable ℝ f) (μ : ℝ) (x : H) :
    HasFDerivAt (fun z : H ↦ f z - (μ / 2) * ‖z‖ ^ 2)
      (fderiv ℝ f x - μ • innerSL ℝ x) x := by
  have hnorm : HasFDerivAt (fun z : H ↦ (μ / 2) * ‖z‖ ^ 2) (μ • innerSL ℝ x) x := by
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (μ / 2) using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  exact (hf x).hasFDerivAt.sub hnorm

/-- Equivalence between `StrongConvexOn Set.univ μ f` and the first-order tangent paraboloid
lower bound for a Fréchet differentiable function `f : H → ℝ`. -/
theorem strongConvexOn_univ_iff_firstOrder {μ : ℝ} {f : H → ℝ} (hf : Differentiable ℝ f) :
    StrongConvexOn Set.univ μ f ↔
      ∀ x y : H, f x + fderiv ℝ f x (y - x) + (μ / 2) * ‖x - y‖ ^ 2 ≤ f y := by
  constructor
  · intro hstrong x y
    have h := hstrong.add_add_le_of_hasFDerivWithinAt (Set.mem_univ x) (Set.mem_univ y)
      (hf x).hasFDerivAt.hasFDerivWithinAt
    rwa [norm_sub_rev] at h
  · intro hfo
    rw [strongConvexOn_univ_iff_ineq]
    intro x y θ hθ
    let z : H := θ • x + (1 - θ) • y
    have hzx := hfo z x
    have hzy := hfo z y
    have hxz : x - z = (1 - θ) • (x - y) := by simp only [z]; module
    have hyz : y - z = (-θ) • (x - y) := by simp only [z]; module
    have hzx' : ‖z - x‖ ^ 2 = (1 - θ) ^ 2 * ‖x - y‖ ^ 2 := by
      rw [norm_sub_rev, hxz, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ.2), mul_pow]
    have hzy' : ‖z - y‖ ^ 2 = θ ^ 2 * ‖x - y‖ ^ 2 := by
      rw [norm_sub_rev, hyz, norm_smul, norm_neg, Real.norm_of_nonneg hθ.1, mul_pow]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hzx hθ.1)
      (mul_le_mul_of_nonneg_left hzy (sub_nonneg.mpr hθ.2))
    have hlin : θ * fderiv ℝ f z (x - z) + (1 - θ) * fderiv ℝ f z (y - z) = 0 := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      have hzero : θ • (x - z) + (1 - θ) • (y - z) = 0 := by simp only [z]; module
      rw [hzero, map_zero]
    rw [hzx', hzy'] at hcomb
    linarith [hcomb, hlin]

/-- Equivalence between `StrongConvexOn Set.univ μ f` and strong monotonicity of `fderiv ℝ f`. -/
theorem strongConvexOn_univ_iff_monotone_fderiv {μ : ℝ} {f : H → ℝ} (hf : Differentiable ℝ f) :
    StrongConvexOn Set.univ μ f ↔
      ∀ x y : H, μ * ‖x - y‖ ^ 2 ≤ fderiv ℝ f x (x - y) - fderiv ℝ f y (x - y) := by
  constructor
  · intro hstrong x y
    have hfo := (strongConvexOn_univ_iff_firstOrder hf).1 hstrong
    have h1 := hfo x y
    have h2 := hfo y x
    have hneg : fderiv ℝ f x (y - x) = -fderiv ℝ f x (x - y) := by rw [← neg_sub x y, map_neg]
    rw [norm_sub_rev] at h2
    linarith
  · intro hmono
    rw [strongConvexOn_iff_convex]
    let g : H → ℝ := fun z ↦ f z - (μ / 2) * ‖z‖ ^ 2
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    let φ : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
    have hderiv : ∀ t : ℝ, HasDerivAt φ
        (fderiv ℝ f (x + t • (y - x)) (y - x) - μ * ⟪x + t • (y - x), y - x⟫_ℝ) t := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      have hcomp := (hasFDerivAt_sub_half_norm_sq hf μ (x + t • (y - x))).comp_hasDerivAt t hline
      have hderiv_eq :
          (fderiv ℝ f (x + t • (y - x)) - μ • innerSL ℝ (x + t • (y - x))) (y - x) =
            fderiv ℝ f (x + t • (y - x)) (y - x) - μ * ⟪x + t • (y - x), y - x⟫_ℝ := by
        simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      rwa [hderiv_eq] at hcomp
    have hmono_φ : Monotone (deriv φ) := by
      intro s t hst
      rcases eq_or_lt_of_le hst with rfl | hlt
      · rfl
      rw [(hderiv s).deriv, (hderiv t).deriv]
      set u : H := x + t • (y - x)
      set v : H := x + s • (y - x)
      have huv : u - v = (t - s) • (y - x) := by simp only [u, v]; module
      have hm := hmono u v
      have hin : ⟪u, u - v⟫_ℝ - ⟪v, u - v⟫_ℝ = ‖u - v‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      rw [← hin, mul_sub] at hm
      have hnonneg : 0 ≤ (fderiv ℝ f u (u - v) - μ * ⟪u, u - v⟫_ℝ) -
          (fderiv ℝ f v (u - v) - μ * ⟪v, u - v⟫_ℝ) := by linarith
      rw [huv, map_smul, map_smul, inner_smul_right, inner_smul_right, smul_eq_mul,
        smul_eq_mul] at hnonneg
      have hfac : (t - s) * ((fderiv ℝ f u (y - x) - μ * ⟪u, y - x⟫_ℝ) -
          (fderiv ℝ f v (y - x) - μ * ⟪v, y - x⟫_ℝ)) =
          ((t - s) * fderiv ℝ f u (y - x) - μ * ((t - s) * ⟪u, y - x⟫_ℝ)) -
          ((t - s) * fderiv ℝ f v (y - x) - μ * ((t - s) * ⟪v, y - x⟫_ℝ)) := by ring
      rw [← hfac] at hnonneg
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg (sub_pos.mpr hlt))
    have hconv_φ := hmono_φ.convexOn_univ_of_deriv (fun t ↦ (hderiv t).differentiableAt)
    have hline_eval := hconv_φ.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
    have hpt : x + (a * (0 : ℝ) + b * (1 : ℝ)) • (y - x) = a • x + b • y := by
      rw [eq_sub_of_add_eq hab]; simp only [mul_zero, mul_one, zero_add]; module
    simpa only [φ, g, smul_eq_mul, hpt, zero_smul, add_zero, one_smul, add_sub_cancel]
      using hline_eval

/-- Equivalent first-order characterizations of `μ`-strong convexity for a Fréchet differentiable
function `f : H → ℝ` on an inner product space. -/
theorem equiv_charac_strg_conv (μ : ℝ) {f : H → ℝ} (hf : Differentiable ℝ f) :
    List.TFAE
      [ ∀ x y : H, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          f (θ • x + (1 - θ) • y) ≤
            θ * f x + (1 - θ) * f y - θ * (1 - θ) * (μ / 2) * ‖x - y‖ ^ 2,
        ∀ x y : H, f x + fderiv ℝ f x (y - x) + (μ / 2) * ‖x - y‖ ^ 2 ≤ f y,
        ∀ x y : H, μ * ‖x - y‖ ^ 2 ≤ fderiv ℝ f x (x - y) - fderiv ℝ f y (x - y) ] := by
  have h1 := (strongConvexOn_univ_iff_ineq μ f).symm
  have h2 := @strongConvexOn_univ_iff_firstOrder _ _ _ μ f hf
  have h3 := @strongConvexOn_univ_iff_monotone_fderiv _ _ _ μ f hf
  tfae_have 1 ↔ 2 := h1.trans h2
  tfae_have 1 ↔ 3 := h1.trans h3
  tfae_finish

end FirstOrderStrongConvexity

/-! ### 2. Second-Order Characterization of Strong Convexity and Formalization Note #1 -/

section SecondOrderStrongConvexity

/-- Counterexample showing that nonnegativity of the second Fréchet derivative does not imply
`μ`-strong convexity: `fun _ : ℝ ↦ (0 : ℝ)` is `C²` with `D²f(x)(ξ, ξ) = 0 ≥ 0`, yet is not
`1`-strongly convex. -/
theorem second_order_charac_strg_conv_counterexample :
    ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) ∧
      (∀ x ξ : ℝ, 0 ≤ fderiv ℝ (fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ))) x ξ ξ) ∧
      ¬ StrongConvexOn Set.univ (1 : ℝ) (fun _ : ℝ ↦ (0 : ℝ)) := by
  refine ⟨contDiff_const, fun x ξ ↦ ?_, fun h ↦ ?_⟩
  · have hz : fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext z; simp
    simp [hz]
  · have hineq := h.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at hineq

section RepairedSecondOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma fderiv_fderiv_sub_half_norm_sq {f : H → ℝ} (hf : ContDiff ℝ 2 f) (μ : ℝ) (x ξ : H) :
    fderiv ℝ (fderiv ℝ (fun z : H ↦ f z - (μ / 2) * ‖z‖ ^ 2)) x ξ ξ =
      fderiv ℝ (fderiv ℝ f) x ξ ξ - μ * ‖ξ‖ ^ 2 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hfd_eq : fderiv ℝ (fun z : H ↦ f z - (μ / 2) * ‖z‖ ^ 2) =
      fun z : H ↦ fderiv ℝ f z - μ • innerSL ℝ z := by
    ext z v
    rw [(hasFDerivAt_sub_half_norm_sq hf1 μ z).fderiv]
  let B : H →L[ℝ] (H →L[ℝ] ℝ) := μ • (innerSL ℝ (E := H))
  have hB : fderiv ℝ (fun z : H ↦ fderiv ℝ f z - B z) x = fderiv ℝ (fderiv ℝ f) x - B :=
    ((hf2 x).hasFDerivAt.sub B.hasFDerivAt).fderiv
  rw [hfd_eq]
  change fderiv ℝ (fun z : H ↦ fderiv ℝ f z - B z) x ξ ξ = _
  rw [hB, sub_apply, sub_apply]
  have hBξ : B ξ ξ = μ * ‖ξ‖ ^ 2 := by
    simp only [B, smul_apply, smul_eq_mul]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [hBξ]

private lemma convexOn_univ_iff_hessian_nonneg {g : H → ℝ} (hg : ContDiff ℝ 2 g) :
    ConvexOn ℝ Set.univ g ↔ ∀ x ξ : H, 0 ≤ fderiv ℝ (fderiv ℝ g) x ξ ξ := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hφ_d1 : ∀ (x ξ : H) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ g (x + s • ξ)) (fderiv ℝ g (x + t • ξ) ξ) t := fun x ξ t ↦
    (hg1 (x + t • ξ)).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const ξ).const_add x)
  have hφ_d2 : ∀ (x ξ : H) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ g (x + s • ξ) ξ)
        (fderiv ℝ (fderiv ℝ g) (x + t • ξ) ξ ξ) t := fun x ξ t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • ξ) ξ t := by
      simpa using ((hasDerivAt_id t).smul_const ξ).const_add x
    simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ ξ).hasFDerivAt.comp_hasDerivAt
      t ((hg2 (x + t • ξ)).hasFDerivAt.comp_hasDerivAt t hline)
  constructor
  · intro hconv x ξ
    let φ : ℝ → ℝ := fun s ↦ g (x + s • ξ)
    have hconv_φ : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
      have hpt : x + (a * s + b * t) • ξ = a • (x + s • ξ) + b • (x + t • ξ) := by
        rw [eq_sub_of_add_eq hab]; module
      simpa only [φ, smul_eq_mul, hpt] using
        hconv.2 (Set.mem_univ (x + s • ξ)) (Set.mem_univ (x + t • ξ)) ha hb hab
    have hderiv_eq : deriv φ = fun s ↦ fderiv ℝ g (x + s • ξ) ξ := by
      ext s; exact (hφ_d1 x ξ s).deriv
    have hmono : Monotone (deriv φ) := fun s t hst ↦
      hconv_φ.monotoneOn_deriv (fun r _ ↦ (hφ_d1 x ξ r).differentiableAt)
        (Set.mem_univ s) (Set.mem_univ t) hst
    have hnonneg : 0 ≤ deriv (deriv φ) 0 := hmono.deriv_nonneg
    rw [hderiv_eq, (hφ_d2 x ξ 0).deriv, zero_smul, add_zero] at hnonneg
    exact hnonneg
  · intro hnn
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    let ξ : H := y - x
    let φ : ℝ → ℝ := fun s ↦ g (x + s • ξ)
    have hderiv_eq : deriv φ = fun s ↦ fderiv ℝ g (x + s • ξ) ξ := by
      ext s; exact (hφ_d1 x ξ s).deriv
    have hconv_φ : ConvexOn ℝ Set.univ φ := by
      refine convexOn_of_deriv2_nonneg convex_univ
        (fun s _ ↦ (hφ_d1 x ξ s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hφ_d1 x ξ s).differentiableAt.differentiableWithinAt) ?_ ?_
      · rw [hderiv_eq]; exact fun s _ ↦ (hφ_d2 x ξ s).differentiableAt.differentiableWithinAt
      · intro s _
        change 0 ≤ deriv (deriv φ) s
        rw [hderiv_eq, (hφ_d2 x ξ s).deriv]
        exact hnn (x + s • ξ) ξ
    have heval := hconv_φ.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
    have hpt : x + (a * (0 : ℝ) + b * (1 : ℝ)) • ξ = a • x + b • y := by
      rw [eq_sub_of_add_eq hab]; simp only [ξ, mul_zero, mul_one, zero_add]; module
    simpa only [φ, smul_eq_mul, hpt, zero_smul, add_zero, one_smul, ξ, add_sub_cancel]
      using heval

/-- Second-order Hessian characterization of strong convexity for general `μ : ℝ`. -/
theorem strongConvexOn_univ_iff_hessian {μ : ℝ} {f : H → ℝ} (hf : ContDiff ℝ 2 f) :
    StrongConvexOn Set.univ μ f ↔
      ∀ x ξ : H, μ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x ξ ξ := by
  rw [strongConvexOn_iff_convex]
  have hg : ContDiff ℝ 2 (fun x : H ↦ f x - (μ / 2) * ‖x‖ ^ 2) :=
    hf.sub (contDiff_const.mul (contDiff_id.norm_sq ℝ))
  rw [convexOn_univ_iff_hessian_nonneg hg]
  refine forall₂_congr fun x ξ ↦ ?_
  rw [fderiv_fderiv_sub_half_norm_sq hf μ x ξ, sub_nonneg]

/-- Repaired second-order characterization of strong convexity: a `C²` function `f : H → ℝ` is
`μ`-strongly convex if and only if `D²f(x)(ξ, ξ) ≥ μ * ‖ξ‖ ^ 2` for all `x, ξ : H`. -/
theorem second_order_charac_strg_conv {μ : ℝ} {f : H → ℝ} (hf : ContDiff ℝ 2 f) :
    StrongConvexOn Set.univ μ f ↔
      ∀ x ξ : H, μ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x ξ ξ :=
  strongConvexOn_univ_iff_hessian hf

end RepairedSecondOrder

end SecondOrderStrongConvexity

/-! ### 3. Derivative Norm Bound Near a Minimizer -/

section NearMinimizer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Gradient norm bound near a minimizer: for a Fréchet differentiable `μ`-strongly convex
function `f : H → ℝ` (`μ > 0`), `f x - f y ≤ (1 / (2 * μ)) * ‖fderiv ℝ f x‖ ^ 2` for all
`x, y : H`. -/
theorem strong_convex_is_norm_near_minimizer {μ : ℝ} {f : H → ℝ} (hf : Differentiable ℝ f)
    (hμ : 0 < μ) (hstrong : StrongConvexOn Set.univ μ f) (x y : H) :
    f x - f y ≤ (1 / (2 * μ)) * ‖fderiv ℝ f x‖ ^ 2 := by
  have hfo := (strongConvexOn_univ_iff_firstOrder hf).1 hstrong x y
  have hlin : -fderiv ℝ f x (y - x) ≤ ‖fderiv ℝ f x‖ * ‖x - y‖ := by
    calc -fderiv ℝ f x (y - x)
        ≤ |fderiv ℝ f x (y - x)| := neg_le_abs _
      _ ≤ ‖fderiv ℝ f x‖ * ‖y - x‖ := (fderiv ℝ f x).le_opNorm (y - x)
      _ = ‖fderiv ℝ f x‖ * ‖x - y‖ := by rw [norm_sub_rev]
  have hquad : ‖fderiv ℝ f x‖ * ‖x - y‖ - (μ / 2) * ‖x - y‖ ^ 2 ≤
      (1 / (2 * μ)) * ‖fderiv ℝ f x‖ ^ 2 := by
    have hsq : 0 ≤ (μ * ‖x - y‖ - ‖fderiv ℝ f x‖) ^ 2 := sq_nonneg _
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * μ)]
    nlinarith
  linarith

end NearMinimizer

/-! ### 4. Weak Lower Semi-Continuity of Convex Energy Functionals on $\mathring{H}^1$ -/

section WeakLowerSemicontinuous

/-- The weak gradient `gradH1 u` of `u : H1Torus` belongs to `L²(𝕋³, ℝ³)`. -/
theorem memLp_gradH1 (u : H1Torus) : MemLp (gradH1 u) 2 torusMeasure := by
  let term : Fin 3 → T3 → EuclideanSpace ℝ (Fin 3) := fun j ↦
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.single j (1 : ℝ))) ∘ (partialDeriv j u).val
  have hterm : ∀ j : Fin 3, MemLp (term j) 2 torusMeasure := fun j ↦
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.single j (1 : ℝ))).comp_memLp' (Lp.memLp (partialDeriv j u).val)
  have heq : gradH1 u = fun x ↦ term 0 x + term 1 x + term 2 x := by
    ext x i
    simp only [gradH1_apply, term, Function.comp_apply, Pi.add_apply, WithLp.ofLp_add,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one,
      mul_zero]
    fin_cases i <;> simp
  rw [heq]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

/-- Almost-everywhere linearity of `gradH1` under subtraction. -/
theorem gradH1_sub_ae (u v : H1Torus) :
    gradH1 (u - v) =ᵐ[torusMeasure] fun x ↦ gradH1 u x - gradH1 v x := by
  have hcomp : ∀ j : Fin 3, ∀ᵐ x ∂torusMeasure,
      (partialDeriv j (u - v)).val x = (partialDeriv j u).val x - (partialDeriv j v).val x :=
    fun j ↦ by rw [map_sub]; exact Lp.coeFn_sub (partialDeriv j u).val (partialDeriv j v).val
  rw [← ae_all_iff] at hcomp
  filter_upwards [hcomp] with x hx
  apply WithLp.ofLp_injective 2
  funext j
  simp only [gradH1_apply, WithLp.ofLp_sub, Pi.sub_apply]
  exact hx j

private lemma gradH1_add_ae (u v : H1Torus) :
    gradH1 (u + v) =ᵐ[torusMeasure] fun x ↦ gradH1 u x + gradH1 v x := by
  have hcomp : ∀ j : Fin 3, ∀ᵐ x ∂torusMeasure,
      (partialDeriv j (u + v)).val x = (partialDeriv j u).val x + (partialDeriv j v).val x :=
    fun j ↦ by rw [map_add]; exact Lp.coeFn_add (partialDeriv j u).val (partialDeriv j v).val
  rw [← ae_all_iff] at hcomp
  filter_upwards [hcomp] with x hx
  apply WithLp.ofLp_injective 2
  funext j
  simp only [gradH1_apply, WithLp.ofLp_add, Pi.add_apply]
  exact hx j

private lemma gradH1_smul_ae (c : ℝ) (u : H1Torus) :
    gradH1 (c • u) =ᵐ[torusMeasure] fun x ↦ c • gradH1 u x := by
  have hcomp : ∀ j : Fin 3, ∀ᵐ x ∂torusMeasure,
      (partialDeriv j (c • u)).val x = c * (partialDeriv j u).val x := fun j ↦ by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (partialDeriv j u).val] with x hx
    simpa [smul_eq_mul] using hx
  rw [← ae_all_iff] at hcomp
  filter_upwards [hcomp] with x hx
  apply WithLp.ofLp_injective 2
  funext j
  simp only [gradH1_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact hx j

/-- Equivalence between `L²` membership of the Fréchet derivative and the gradient vector
field. -/
theorem memLp_gradient_iff_memLp_fderiv (f : T3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : T3 → EuclideanSpace ℝ (Fin 3)) :
    MemLp (fun x ↦ gradient (f x) (u x)) 2 torusMeasure ↔
      MemLp (fun x ↦ fderiv ℝ (f x) (u x)) 2 torusMeasure := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap
  let R : EuclideanSpace ℝ (Fin 3) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).toContinuousLinearMap
  constructor
  · intro hg
    have heq : (fun x ↦ fderiv ℝ (f x) (u x)) = R ∘ (fun x ↦ gradient (f x) (u x)) := by
      funext x
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).apply_symm_apply
        (fderiv ℝ (f x) (u x))).symm
    rw [heq]
    exact R.comp_memLp' hg
  · intro hd
    exact L.comp_memLp' hd

/-- Equivalence between weak convergence in `ZeroMeanH1Dot` tested against inner products and
tested against all elements of `HMinus1 = StrongDual ℝ ZeroMeanH1Dot`. -/
theorem tendsto_inner_iff_tendsto_strongDual (p : ℕ → ZeroMeanH1Dot) (pLim : ZeroMeanH1Dot) :
    (∀ w : ZeroMeanH1Dot, Tendsto (fun n ↦ ⟪p n, w⟫_ℝ) atTop (𝓝 ⟪pLim, w⟫_ℝ)) ↔
      ∀ φ : HMinus1, Tendsto (fun n ↦ φ (p n)) atTop (𝓝 (φ pLim)) := by
  constructor
  · intro hp φ
    let w : ZeroMeanH1Dot := (InnerProductSpace.toDual ℝ ZeroMeanH1Dot).symm φ
    have hφ : ∀ q : ZeroMeanH1Dot, φ q = ⟪q, w⟫_ℝ := fun q ↦ by
      rw [real_inner_comm]
      exact ((InnerProductSpace.toDual ℝ ZeroMeanH1Dot).apply_symm_apply φ ▸ rfl)
    simpa only [hφ] using hp w
  · intro hφ w
    simpa only [innerSL_apply_apply, real_inner_comm] using hφ (innerSL ℝ w)

private abbrev L2GradTorus : Type := Lp (EuclideanSpace ℝ (Fin 3)) 2 torusMeasure

private lemma memLp_toLp_gradH1 (q : ZeroMeanH1Dot) :
    (memLp_gradH1 q.toH1).toLp (gradH1 q.toH1) =ᵐ[torusMeasure] gradH1 q.toH1 :=
  MemLp.coeFn_toLp (memLp_gradH1 q.toH1)

private lemma norm_toLp_gradH1 (q : ZeroMeanH1Dot) :
    ‖(memLp_gradH1 q.toH1).toLp (gradH1 q.toH1)‖ = ‖q‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ZeroMeanH1Dot.norm_sq_eq_integral,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [memLp_toLp_gradH1 q] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private lemma convex_integral_sub_le (f : T3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hconv : ∀ x : T3, ConvexOn ℝ Set.univ (f x))
    (hcd : ∀ x : T3, ContDiff ℝ 1 (f x))
    (hint : ∀ u : T3 → EuclideanSpace ℝ (Fin 3), MemLp u 2 torusMeasure →
      Integrable (fun x ↦ f x (u x)) torusMeasure)
    (hgrad : ∀ u : T3 → EuclideanSpace ℝ (Fin 3), MemLp u 2 torusMeasure →
      MemLp (fun x ↦ gradient (f x) (u x)) 2 torusMeasure)
    (u v : L2GradTorus) :
    (∫ x : T3, f x (u x) ∂torusMeasure) - (∫ x : T3, f x (v x) ∂torusMeasure) ≤
      ⟪(hgrad u (Lp.memLp u)).toLp (fun x ↦ gradient (f x) (u x)), u - v⟫_ℝ := by
  let gu : L2GradTorus := (hgrad u (Lp.memLp u)).toLp (fun x ↦ gradient (f x) (u x))
  have hgu_ae : gu =ᵐ[torusMeasure] fun x ↦ gradient (f x) (u x) :=
    MemLp.coeFn_toLp (hgrad u (Lp.memLp u))
  have huv_ae : (u - v : L2GradTorus) =ᵐ[torusMeasure] fun x ↦ u x - v x := Lp.coeFn_sub u v
  have hpt : ∀ x : T3, f x (u x) ≤ f x (v x) + ⟪gradient (f x) (u x), u x - v x⟫_ℝ := fun x ↦ by
    have hfo := (strongConvexOn_univ_iff_firstOrder
      ((hcd x).differentiable one_ne_zero)).1 (strongConvexOn_zero.mpr (hconv x)) (u x) (v x)
    have h1 : -⟪gradient (f x) (u x), u x - v x⟫_ℝ = fderiv ℝ (f x) (u x) (v x - u x) := by
      rw [← inner_neg_right, neg_sub, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), gradient,
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).apply_symm_apply]
    simp only [zero_div, zero_mul, add_zero] at hfo
    linarith
  have hint_in : Integrable (fun x : T3 ↦ ⟪gradient (f x) (u x), u x - v x⟫_ℝ) torusMeasure := by
    have hmem : Integrable (fun x : T3 ↦ ‖gu x‖ * ‖(u - v : L2GradTorus) x‖) torusMeasure :=
      (Lp.memLp gu).norm.integrable_mul (Lp.memLp (u - v)).norm
    refine (hmem.mono' ((Lp.aestronglyMeasurable gu).inner (Lp.aestronglyMeasurable (u - v)))
      (Eventually.of_forall fun x ↦ abs_real_inner_le_norm _ _)).congr ?_
    filter_upwards [hgu_ae, huv_ae] with x hx1 hx2
    rw [hx1, hx2]
  have hmono := integral_mono (hint u (Lp.memLp u)) ((hint v (Lp.memLp v)).add hint_in) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add (hint v (Lp.memLp v)) hint_in] at hmono
  have hinner : ∫ x : T3, ⟪gradient (f x) (u x), u x - v x⟫_ℝ ∂torusMeasure = ⟪gu, u - v⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgu_ae, huv_ae] with x hx1 hx2
    rw [hx1, hx2]
  linarith

private lemma torusMeasure_equivIoc_coord_eq_zero (t : ℝ) :
    torusMeasure {x : T3 | (AddCircle.equivIoc 1 0 (x 0) : ℝ) = t} = 0 := by
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · let a : UnitAddCircle := (AddCircle.equivIoc 1 0).symm ⟨t, by simpa using ht⟩
    have hsub : {x : T3 | (AddCircle.equivIoc 1 0 (x 0) : ℝ) = t} ⊆ {x : T3 | x 0 = a} := by
      intro x hx
      have hcoe : AddCircle.equivIoc 1 0 (x 0) = ⟨t, by simpa using ht⟩ := Subtype.ext hx
      simpa [a] using congrArg (AddCircle.equivIoc 1 0).symm hcoe
    have hset : {x : T3 | x 0 = a} =
        Set.univ.pi (fun i : Fin 3 ↦ if i = 0 then {a} else Set.univ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun hx i ↦ by split_ifs with hi <;> simp_all, fun h ↦ by simpa using h 0⟩
    have ha_sing : AddCircle.haarAddCircle ({a} : Set UnitAddCircle) = 0 := by
      have hvol_eq : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
        rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
      have hpre : ({a} : Set UnitAddCircle) =
          (AddCircle.equivIoc 1 0) ⁻¹' {AddCircle.equivIoc 1 0 a} := by
        ext y; simp
      rw [hvol_eq, hpre, (AddCircle.measurePreserving_equivIoc 1 (a := 0)).measure_preimage
          (MeasurableSet.singleton _).nullMeasurableSet,
        Measure.comap_apply _ Subtype.val_injective
          (fun _ hs ↦ measurableSet_Ioc.subtype_image hs) _ (MeasurableSet.singleton _),
        Set.image_singleton, Real.volume_singleton]
    refine measure_mono_null hsub ?_
    change periodicBoxMeasure 3 (2 * Real.pi) {x : T3 | x 0 = a} = 0
    rw [hset, periodicBoxMeasure_def, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle,
      Measure.pi_pi (fun _ : Fin 3 ↦ AddCircle.haarAddCircle) _]
    have hprod :
        (∏ i : Fin 3, AddCircle.haarAddCircle (if i = 0 then {a} else Set.univ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) ?_
      simp [ha_sing]
    rw [hprod, mul_zero]
  · have hemp : {x : T3 | (AddCircle.equivIoc 1 0 (x 0) : ℝ) = t} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact ht (hx ▸ by simpa using (AddCircle.equivIoc 1 0 (x 0)).2)
    rw [hemp, measure_empty]

private lemma exists_torus_partition {h : T3 → ℝ} (hh_nn : ∀ x, 0 ≤ h x)
    (hh_int : Integrable h torusMeasure) {m : ℕ} (hm : 0 < m) :
    ∃ E : Fin m → Set T3, (∀ j, MeasurableSet (E j)) ∧
      Pairwise (fun i j ↦ Disjoint (E i) (E j)) ∧ (⋃ j, E j = Set.univ) ∧
      ∀ j, ∫ x in E j, h x ∂torusMeasure = (∫ x, h x ∂torusMeasure) / (m : ℝ) := by
  classical
  let θ : T3 → ℝ := fun x ↦ (AddCircle.equivIoc 1 0 (x 0) : ℝ)
  have hθ_meas : Measurable θ := measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc 1 0).measurable.comp (measurable_pi_apply 0))
  have hθ_mem : ∀ x : T3, θ x ∈ Set.Ioc (0 : ℝ) 1 := fun x ↦ by
    simpa [θ] using (AddCircle.equivIoc 1 0 (x 0)).2
  let S : ℝ → Set T3 := fun t ↦ {x : T3 | θ x ≤ t}
  have hS_meas : ∀ t : ℝ, MeasurableSet (S t) := fun t ↦ hθ_meas measurableSet_Iic
  let φ : ℝ → ℝ := fun t ↦ ∫ x in S t, h x ∂torusMeasure
  have hS0 : S 0 = ∅ := Set.eq_empty_of_forall_notMem fun x (hx : θ x ≤ 0) ↦
    not_le.mpr (hθ_mem x).1 hx
  have hφ0 : φ 0 = 0 := by simp [φ, hS0]
  have hS1 : S 1 = Set.univ := Set.eq_univ_of_forall fun x ↦ (hθ_mem x).2
  have hφ1 : φ 1 = ∫ x, h x ∂torusMeasure := by simp [φ, hS1]
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro t
    have h_ae : ∀ᵐ x ∂torusMeasure, θ x ≠ t := by
      change torusMeasure {x : T3 | ¬θ x ≠ t} = 0
      simpa only [ne_eq, not_not] using torusMeasure_equivIoc_coord_eq_zero t
    have hφ_eq : ∀ s : ℝ, φ s = ∫ x : T3, (S s).indicator h x ∂torusMeasure := fun s ↦ by
      simp [φ, integral_indicator (hS_meas s)]
    rw [ContinuousAt, show φ = fun s ↦ ∫ x : T3, (S s).indicator h x ∂torusMeasure from
      funext hφ_eq]
    refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝 t)
      (f := (S t).indicator h) (fun x ↦ ‖h x‖)
      (Eventually.of_forall fun s ↦ hh_int.1.indicator (hS_meas s))
      (Eventually.of_forall fun s ↦ Eventually.of_forall fun x ↦
        norm_indicator_le_norm_self h x)
      hh_int.norm ?_
    filter_upwards [h_ae] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioi_mem_nhds hlt] with s hs
      simp [Set.indicator_of_mem (show x ∈ S s from le_of_lt hs),
        Set.indicator_of_mem (show x ∈ S t from le_of_lt hlt)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_nhds hgt] with s hs
      simp [Set.indicator_of_notMem (show x ∉ S s from not_le_of_gt hs),
        Set.indicator_of_notMem (show x ∉ S t from not_le_of_gt hgt)]
  have hI_nn : 0 ≤ φ 1 := hφ1 ▸ integral_nonneg hh_nn
  let c : ℕ → ℝ := fun k ↦ (k : ℝ) / (m : ℝ) * φ 1
  let K : ℕ → Set ℝ := fun k ↦ Set.Icc (0 : ℝ) 1 ∩ {s | c k ≤ φ s}
  have hK1 : ∀ k ≤ m, (1 : ℝ) ∈ K k := fun k hk ↦ ⟨⟨zero_le_one, le_rfl⟩, show c k ≤ φ 1 by
    have hkm : (k : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast hk)
    simpa only [c, one_mul] using mul_le_mul_of_nonneg_right hkm hI_nn⟩
  have hK_bdd : ∀ k, BddBelow (K k) := fun k ↦ ⟨0, fun _ hs ↦ hs.1.1⟩
  let t : ℕ → ℝ := fun k ↦ if m ≤ k then 1 else sInf (K k)
  have ht_mem : ∀ k ≤ m, t k ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦ by
    dsimp only [t]; split_ifs with hmk
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ((isClosed_Icc.inter (isClosed_le continuous_const hφ_cont)).csInf_mem
        ⟨1, hK1 k hk⟩ (hK_bdd k)).1
  have ht_mono : Monotone t := fun k₁ k₂ hk ↦ by
    dsimp only [t]; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · have ht_eq : t k₁ = sInf (K k₁) := by dsimp only [t]; split_ifs; rfl
      rw [← ht_eq]
      exact (ht_mem k₁ (not_le.mp h1).le).2
    · refine csInf_le_csInf (hK_bdd k₁) ⟨1, hK1 k₂ (not_le.mp h2).le⟩
        fun s hs ↦ ⟨hs.1, show c k₁ ≤ φ s from le_trans ?_ hs.2⟩
      refine mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)) hI_nn
      exact_mod_cast hk
  have ht_val : ∀ k ≤ m, φ (t k) = c k := fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp only [t, le_refl, ↓reduceIte, c]; rw [div_self (Nat.cast_ne_zero.mpr hm.ne'), one_mul]
    · have hnot : ¬ m ≤ k := not_le.mpr hlt
      have hK_closed : IsClosed (K k) := isClosed_Icc.inter (isClosed_le continuous_const hφ_cont)
      have hge : c k ≤ φ (t k) := by
        have ht_eq : t k = sInf (K k) := by dsimp only [t]; split_ifs; rfl
        rw [ht_eq]
        exact (hK_closed.csInf_mem ⟨1, hK1 k hk⟩ (hK_bdd k)).2
      refine le_antisymm ?_ hge
      rcases eq_or_lt_of_le (ht_mem k hk).1 with h0 | hpos
      · rw [← h0, hφ0]
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg m)) hI_nn
      · let seq : ℕ → ℝ := fun n ↦ max 0 (t k - 1 / ((n : ℝ) + 1))
        have hseq_tend : Tendsto seq atTop (𝓝 (t k)) := by
          have hsub :=
            (tendsto_const_nhds (x := t k)).sub tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [seq, sub_zero, max_eq_right hpos.le] using
            (tendsto_const_nhds (x := (0 : ℝ))).max hsub
        refine le_of_tendsto (hφ_cont.continuousAt.tendsto.comp hseq_tend)
          (Eventually.of_forall fun n ↦ ?_)
        have hlt_s : seq n < t k := max_lt hpos (sub_lt_self _ (by positivity))
        have hnot_mem : seq n ∉ K k := fun hmemK ↦ by
          have hle := csInf_le (hK_bdd k) hmemK
          simp only [t, hnot, ↓reduceIte] at hlt_s
          exact (hlt_s.trans_le hle).false
        exact le_of_lt (not_le.mp fun hle ↦
          hnot_mem ⟨⟨le_max_left _ _, hlt_s.le.trans (ht_mem k hk).2⟩, hle⟩)
  let E : Fin m → Set T3 := fun j ↦ {x : T3 | θ x ∈ Set.Ioc (t j.val) (t (j.val + 1))}
  refine ⟨E, fun j ↦ hθ_meas measurableSet_Ioc, fun i j hij ↦ ?_, ?_, fun j ↦ ?_⟩
  · dsimp only; rw [Set.disjoint_left]
    intro x hxi hxj
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hxj hxi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    exact (lt_of_le_of_lt hxi.2 (lt_of_le_of_lt (ht_mono (Nat.succ_le_of_lt hlt)) hxj.1)).false
  · apply Set.eq_univ_of_forall; intro x
    have ht0 : t 0 = 0 := by
      have h0le : t 0 ≤ 0 := by
        simpa [t, Nat.not_le.mpr hm] using
          csInf_le (hK_bdd 0) (⟨⟨le_rfl, zero_le_one⟩, by simp [c, hφ0]⟩)
      exact le_antisymm h0le (ht_mem 0 (Nat.zero_le m)).1
    have htm : t m = 1 := by simp [t]
    let S_x : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ θ x ≤ t (j.val + 1)
    have hSx_ne : S_x.Nonempty := ⟨⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, by
      simp only [S_x, Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_add_cancel hm, htm]
      exact (hθ_mem x).2⟩
    let j₀ : Fin m := S_x.min' hSx_ne
    refine Set.mem_iUnion.mpr ⟨j₀, ?_, (Finset.mem_filter.mp (Finset.min'_mem S_x hSx_ne)).2⟩
    rcases Nat.eq_zero_or_pos j₀.val with hj0 | hjpos
    · rw [hj0, ht0]; exact (hθ_mem x).1
    · let jprev : Fin m := ⟨j₀.val - 1, by omega⟩
      have hnot : jprev ∉ S_x := fun hmem ↦
        not_lt.mpr (Finset.min'_le S_x jprev hmem) (Nat.sub_lt hjpos Nat.one_pos)
      simp only [S_x, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      have hjprev_eq : jprev.val + 1 = j₀.val := by dsimp only [jprev]; omega
      rwa [hjprev_eq] at hnot
  · have hdiff : E j = S (t (j.val + 1)) \ S (t j.val) := by
      ext x
      change (t j.val < θ x ∧ θ x ≤ t (j.val + 1)) ↔ (θ x ≤ t (j.val + 1) ∧ ¬ θ x ≤ t j.val)
      rw [not_le]
      exact and_comm
    have hsub : S (t j.val) ⊆ S (t (j.val + 1)) := fun _ hx ↦
      le_trans hx (ht_mono (Nat.le_succ _))
    rw [hdiff, setIntegral_sdiff (hS_meas _) hh_int.integrableOn hsub]
    change φ (t (j.val + 1)) - φ (t j.val) = (∫ x, h x ∂torusMeasure) / (m : ℝ)
    rw [ht_val (j.val + 1) j.isLt, ht_val j.val j.isLt.le, ← hφ1]
    simp only [c, Nat.cast_add, Nat.cast_one]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm0]; ring

private lemma convex_integral_bddAbove_on_weakly_tendsto
    (f : T3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hconv : ∀ x : T3, ConvexOn ℝ Set.univ (f x)) (hcd : ∀ x : T3, ContDiff ℝ 1 (f x))
    (hint : ∀ u : T3 → EuclideanSpace ℝ (Fin 3), MemLp u 2 torusMeasure →
      Integrable (fun x ↦ f x (u x)) torusMeasure)
    (hgrad : ∀ u : T3 → EuclideanSpace ℝ (Fin 3), MemLp u 2 torusMeasure →
      MemLp (fun x ↦ gradient (f x) (u x)) 2 torusMeasure)
    (p : ℕ → ZeroMeanH1Dot) (pLim : ZeroMeanH1Dot)
    (hp : ∀ w : ZeroMeanH1Dot, Tendsto (fun n ↦ ⟪p n, w⟫_ℝ) atTop (𝓝 ⟪pLim, w⟫_ℝ)) :
    ∃ M : ℝ, ∀ n : ℕ, ∫ x : T3, f x (gradH1 (p n).toH1 x) ∂torusMeasure ≤ M := by
  classical
  have hnorm_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖p n‖ ≤ C := by
    let T : ℕ → StrongDual ℝ ZeroMeanH1Dot := fun n ↦ innerSL ℝ (p n)
    have hpt : ∀ w : ZeroMeanH1Dot, ∃ Cw : ℝ, ∀ n : ℕ, ‖T n w‖ ≤ Cw := fun w ↦ by
      have hconv_w : Tendsto (fun n ↦ T n w) atTop (𝓝 ⟪pLim, w⟫_ℝ) := by
        simpa [T, innerSL_apply_apply, real_inner_comm] using hp w
      obtain ⟨Cw, hCw⟩ := hconv_w.cauchySeq.isBounded_range.exists_norm_le
      exact ⟨Cw, fun n ↦ hCw (T n w) ⟨n, rfl⟩⟩
    obtain ⟨C, hC⟩ := banach_steinhaus hpt
    exact ⟨C, fun n ↦ by simpa [T, innerSL_apply_norm] using hC n⟩
  obtain ⟨C, hC⟩ := hnorm_bdd
  let 𝒢 : L2GradTorus → ℝ := fun u ↦ ∫ x : T3, f x (u x) ∂torusMeasure
  let S : ℕ → Set L2GradTorus := fun k ↦ {v : L2GradTorus | 𝒢 v ≤ (k : ℝ)}
  have hS_closed : ∀ k : ℕ, IsClosed (S k) := fun k ↦ by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro u hu
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hu
    let gu : L2GradTorus := (hgrad u (Lp.memLp u)).toLp (fun x ↦ gradient (f x) (u x))
    let ε : ℝ := (𝒢 u - (k : ℝ)) / (‖gu‖ + 1)
    refine ⟨ε, div_pos (sub_pos.mpr hu) (by positivity), fun v hv ↦ ?_⟩
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hv
    have hbd := (convex_integral_sub_le f hconv hcd hint hgrad u v).trans
      ((le_abs_self _).trans (abs_real_inner_le_norm gu (u - v)))
    have hmul : ‖gu‖ * ‖u - v‖ < 𝒢 u - (k : ℝ) := by
      calc ‖gu‖ * ‖u - v‖
          ≤ (‖gu‖ + 1) * ‖u - v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖gu‖ + 1) * ε := mul_lt_mul_of_pos_left hv (by positivity)
        _ = 𝒢 u - (k : ℝ) := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨k, u₀, hu₀⟩ := nonempty_interior_of_iUnion_of_closed hS_closed
    (Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr (exists_nat_ge (𝒢 u)))
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior u₀ hu₀
  have hball : ∀ v : L2GradTorus, ‖v - u₀‖ < r → 𝒢 v ≤ (k : ℝ) := fun v hv ↦
    interior_subset (hr_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hv))
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((max C 0 + ‖u₀‖) ^ 2 / r ^ 2)
  have hm_pos : 0 < m := by
    by_contra hm0
    rw [Nat.eq_zero_of_not_pos hm0, Nat.cast_zero] at hm_gt
    linarith [show 0 ≤ (max C 0 + ‖u₀‖) ^ 2 / r ^ 2 by positivity]
  refine ⟨(m : ℝ) * (k : ℝ) - ((m : ℝ) - 1) * 𝒢 u₀, fun n ↦ ?_⟩
  let wn : L2GradTorus := (memLp_gradH1 (p n).toH1).toLp (gradH1 (p n).toH1)
  have hwn_norm : ‖wn‖ ≤ max C 0 := (norm_toLp_gradH1 (p n)).symm ▸ (hC n).trans (le_max_left _ _)
  have hdiff_sq : ‖wn - u₀‖ ^ 2 < (m : ℝ) * r ^ 2 := by
    have hdiff_norm : ‖wn - u₀‖ ≤ max C 0 + ‖u₀‖ := (norm_sub_le wn u₀).trans (by gcongr)
    calc ‖wn - u₀‖ ^ 2 ≤ (max C 0 + ‖u₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2
      _ < (m : ℝ) * r ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hr)).mp hm_gt
  let hsq : T3 → ℝ := fun x ↦ ‖(wn - u₀ : L2GradTorus) x‖ ^ 2
  have hhsq_int : Integrable hsq torusMeasure := by
    have hmem := (Lp.memLp (wn - u₀)).norm
    exact (hmem.integrable_mul hmem).congr (Eventually.of_forall fun x ↦ by simp [hsq, sq])
  have hhsq_integral : ∫ x : T3, hsq x ∂torusMeasure = ‖wn - u₀‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm)
  obtain ⟨E, hE_meas, hE_disj, hE_univ, hE_int⟩ :=
    exists_torus_partition (fun x ↦ sq_nonneg _) hhsq_int hm_pos
  have hwj_mem : ∀ j : Fin m,
      MemLp ((E j).piecewise (wn : T3 → EuclideanSpace ℝ (Fin 3)) u₀) 2 torusMeasure := fun j ↦
    MeasureTheory.MemLp.piecewise (hE_meas j).nullMeasurableSet
      ((Lp.memLp wn).restrict (E j)) ((Lp.memLp u₀).restrict (E j)ᶜ)
  let wj : Fin m → L2GradTorus := fun j ↦
    (hwj_mem j).toLp ((E j).piecewise (wn : T3 → EuclideanSpace ℝ (Fin 3)) u₀)
  have hwj_ball : ∀ j : Fin m, ‖wj j - u₀‖ < r := fun j ↦ by
    rw [← sq_lt_sq₀ (norm_nonneg _) hr.le]
    have hnorm_wj : ‖wj j - u₀‖ ^ 2 = ∫ x in E j, hsq x ∂torusMeasure := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator (hE_meas j)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (wj j) u₀,
        MemLp.coeFn_toLp (hwj_mem j), Lp.coeFn_sub wn u₀] with x hx1 hx2 hx3
      dsimp only [wj] at hx1 ⊢
      rw [hx1, Pi.sub_apply, hx2, real_inner_self_eq_norm_sq]
      by_cases hxj : x ∈ E j
      · rw [Set.piecewise_eq_of_mem _ _ _ hxj, Set.indicator_of_mem hxj]
        simp only [hsq, hx3, Pi.sub_apply]
      · simp [Set.piecewise_eq_of_notMem _ _ _ hxj, Set.indicator_of_notMem hxj]
    rw [hnorm_wj, hE_int j, hhsq_integral, div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)]
    linarith [hdiff_sq]
  have hsum_le : ∑ j : Fin m, 𝒢 (wj j) ≤ (m : ℝ) * (k : ℝ) := by
    calc ∑ j : Fin m, 𝒢 (wj j) ≤ ∑ j : Fin m, (k : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ hball (wj j) (hwj_ball j)
      _ = (m : ℝ) * (k : ℝ) := by simp
  have hsum_eq : ∑ j : Fin m, 𝒢 (wj j) = 𝒢 wn + ((m : ℝ) - 1) * 𝒢 u₀ := by
    have hint_diff : Integrable (fun x : T3 ↦ f x (wn x) - f x (u₀ x)) torusMeasure :=
      (hint wn (Lp.memLp wn)).sub (hint u₀ (Lp.memLp u₀))
    have hwj_split : ∀ j : Fin m, 𝒢 (wj j) =
        𝒢 u₀ + ∫ x in E j, (f x (wn x) - f x (u₀ x)) ∂torusMeasure := fun j ↦ by
      have hf_wj : (fun x : T3 ↦ f x ((wj j) x)) =ᵐ[torusMeasure]
          fun x ↦ f x (u₀ x) + (E j).indicator (fun y ↦ f y (wn y) - f y (u₀ y)) x := by
        filter_upwards [MemLp.coeFn_toLp (hwj_mem j)] with x hx
        dsimp only [wj]
        rw [hx]; by_cases hxj : x ∈ E j <;> simp [hxj]
      change ∫ x : T3, f x ((wj j) x) ∂torusMeasure = _
      rw [integral_congr_ae hf_wj, integral_add (hint u₀ (Lp.memLp u₀))
        (hint_diff.indicator (hE_meas j)), integral_indicator (hE_meas j)]
    simp_rw [hwj_split, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hpart := integral_iUnion_fintype hE_meas hE_disj (fun _ ↦ hint_diff.integrableOn)
    rw [hE_univ, setIntegral_univ, integral_sub (hint wn (Lp.memLp wn))
      (hint u₀ (Lp.memLp u₀))] at hpart
    rw [← hpart]; change (m : ℝ) * 𝒢 u₀ + (𝒢 wn - 𝒢 u₀) = 𝒢 wn + ((m : ℝ) - 1) * 𝒢 u₀; ring
  have hwn_eq : 𝒢 wn = ∫ x : T3, f x (gradH1 (p n).toH1 x) ∂torusMeasure :=
    integral_congr_ae (by filter_upwards [memLp_toLp_gradH1 (p n)] with x hx; rw [hx])
  linarith

/-- Sequential weak lower semi-continuity of convex integral functionals on `ZeroMeanH1Dot`. -/
theorem cvx_en_implies_wk_lsc (f : T3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hconv : ∀ x : T3, ConvexOn ℝ Set.univ (f x)) (hcd : ∀ x : T3, ContDiff ℝ 1 (f x))
    (hint : ∀ u : T3 → EuclideanSpace ℝ (Fin 3), MemLp u 2 torusMeasure →
      Integrable (fun x ↦ f x (u x)) torusMeasure)
    (hgrad : ∀ u : T3 → EuclideanSpace ℝ (Fin 3), MemLp u 2 torusMeasure →
      MemLp (fun x ↦ gradient (f x) (u x)) 2 torusMeasure)
    (p : ℕ → ZeroMeanH1Dot) (pLim : ZeroMeanH1Dot)
    (hp : ∀ w : ZeroMeanH1Dot, Tendsto (fun n ↦ ⟪p n, w⟫_ℝ) atTop (𝓝 ⟪pLim, w⟫_ℝ)) :
    ∫ x : T3, f x (gradH1 pLim.toH1 x) ∂torusMeasure ≤
      Filter.liminf (fun n ↦ ∫ x : T3, f x (gradH1 (p n).toH1 x) ∂torusMeasure) atTop := by
  let gradLp : ZeroMeanH1Dot → L2GradTorus := fun q ↦ (memLp_gradH1 q.toH1).toLp (gradH1 q.toH1)
  let gLp : L2GradTorus := (hgrad (gradLp pLim) (Lp.memLp _)).toLp
    (fun x ↦ gradient (f x) ((gradLp pLim) x))
  let L_fun : ZeroMeanH1Dot →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ ⟪gLp, gradLp q⟫_ℝ
      map_add' := fun q₁ q₂ ↦ by
        have hsum : gradLp (q₁ + q₂) = gradLp q₁ + gradLp q₂ := by
          rw [Lp.ext_iff]
          filter_upwards [memLp_toLp_gradH1 (q₁ + q₂), Lp.coeFn_add (gradLp q₁) (gradLp q₂),
            memLp_toLp_gradH1 q₁, memLp_toLp_gradH1 q₂, gradH1_add_ae q₁.toH1 q₂.toH1] with
            x hx1 hx2 hx3 hx4 hadd
          rw [hx1, hx2, Pi.add_apply, hx3, hx4, ZeroMeanH1Dot.toH1_add]; exact hadd
        rw [hsum, inner_add_right]
      map_smul' := fun c q ↦ by
        have hsmul : gradLp (c • q) = c • gradLp q := by
          rw [Lp.ext_iff]
          filter_upwards [memLp_toLp_gradH1 (c • q), Lp.coeFn_smul c (gradLp q),
            memLp_toLp_gradH1 q, gradH1_smul_ae c q.toH1] with x hx1 hx2 hx3 hsmul
          rw [hx1, hx2, Pi.smul_apply, hx3, ZeroMeanH1Dot.toH1_smul]; exact hsmul
        rw [hsmul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  let L : HMinus1 := LinearMap.mkContinuous L_fun ‖gLp‖ fun q ↦ by
    change |⟪gLp, gradLp q⟫_ℝ| ≤ ‖gLp‖ * ‖q‖
    rw [← norm_toLp_gradH1 q]
    exact abs_real_inner_le_norm gLp _
  have hL_tendsto : Tendsto (fun n ↦ L (pLim - p n)) atTop (𝓝 0) := by
    have hp_dual := (tendsto_inner_iff_tendsto_strongDual p pLim).1 hp L
    simpa only [sub_self, map_sub] using (tendsto_const_nhds (x := L pLim)).sub hp_dual
  let a : ℕ → ℝ := fun n ↦ ∫ x : T3, f x (gradH1 (p n).toH1 x) ∂torusMeasure
  let A : ℝ := ∫ x : T3, f x (gradH1 pLim.toH1 x) ∂torusMeasure
  have hle_n : ∀ n : ℕ, A - L (pLim - p n) ≤ a n := fun n ↦ by
    have hsub := convex_integral_sub_le f hconv hcd hint hgrad (gradLp pLim) (gradLp (p n))
    have hA_eq : ∫ x : T3, f x ((gradLp pLim) x) ∂torusMeasure = A :=
      integral_congr_ae (by filter_upwards [memLp_toLp_gradH1 pLim] with x hx; rw [hx])
    have han_eq : ∫ x : T3, f x ((gradLp (p n)) x) ∂torusMeasure = a n :=
      integral_congr_ae (by filter_upwards [memLp_toLp_gradH1 (p n)] with x hx; rw [hx])
    have hLp_sub : gradLp pLim - gradLp (p n) = gradLp (pLim - p n) := by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_sub (gradLp pLim) (gradLp (p n)), memLp_toLp_gradH1 pLim,
        memLp_toLp_gradH1 (p n), memLp_toLp_gradH1 (pLim - p n),
        gradH1_sub_ae pLim.toH1 (p n).toH1] with x hx1 hx2 hx3 hx4 hxsub
      rw [hx1, Pi.sub_apply, hx2, hx3, hx4, ZeroMeanH1Dot.toH1_sub, hxsub]
    rw [hA_eq, han_eq, hLp_sub] at hsub
    change A - a n ≤ L (pLim - p n) at hsub
    linarith
  obtain ⟨M, hM⟩ := convex_integral_bddAbove_on_weakly_tendsto f hconv hcd hint hgrad p pLim hp
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop a :=
    (Filter.isBoundedUnder_of ⟨M, hM⟩).isCoboundedUnder_ge
  have hsub_tendsto : Tendsto (fun n ↦ A - L (pLim - p n)) atTop (𝓝 A) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hL_tendsto
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  have hev_y : ∀ᶠ n in atTop, y ≤ A - L (pLim - p n) :=
    (hsub_tendsto.eventually (lt_mem_nhds hy)).mono fun n hn ↦ hn.le
  exact Filter.le_liminf_of_le hcobdd (hev_y.mono fun n hn ↦ hn.trans (hle_n n))

end WeakLowerSemicontinuous

end Papers.arxiv_2301_07611
