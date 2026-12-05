module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Quadruple Inequalities:
Between Cauchy--Schwarz and Triangle", arXiv:2307.01361, https://arxiv.org/abs/2307.01361.
Original paper copyright (c) 2023-2026 Christof Schötz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2307_01361.ConvexConcave

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.FourPoint
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Concave-Derivative, Square-Root, Merging Inequalities, and Benchmark Examples

This module builds on `Papers.arxiv_2307_01361.ConvexConcave` to formalize the redistribution and
concave-derivative properties, regularity and concavity of the square-root composition
$\tau_{\sqrt{}}(x) = \tau(\sqrt{x})$, four-point and six-point merging inequalities, and concrete
benchmark examples ($\tau_1$, $\tau_2$, $\tau_\alpha$, shifted power functions, Huber loss, and
Pseudo-Huber loss) from Christof Schötz, *Quadruple Inequalities: Between Cauchy--Schwarz and
Triangle* (`arXiv:2307.01361`).

## Main declarations

* Redistribution and concave-derivative inequalities:
  `antitoneOn_add_add_sub_of_concaveOn`, `apply_add_le_of_concaveOn`,
  `monotoneOn_add_add_sub_of_convexOn`,
  `IsConvexConcaveDeriv.derivWithin_add_and_midpoint_bounds`,
  `IsConvexConcaveDeriv.mul_derivWithin_le_derivWithin_mul_of_le_one`,
  `IsConvexConcaveDeriv.derivWithin_mul_le_mul_derivWithin_of_one_le`,
  `IsConvexConcaveDeriv.mul_derivWithin_le_mul_derivWithin`.
* Square-root composition $\tau_{\sqrt{}}$:
  `IsZeroConvexConcaveDeriv.monotoneOn_sqrtComp`,
  `IsZeroConvexConcaveDeriv.sqrtComp_nonneg`,
  `IsZeroConvexConcaveDeriv.concaveOn_sqrtComp`,
  `IsZeroConvexConcaveDeriv.deriv_sqrtComp`,
  `IsZeroConvexConcaveDeriv.antitoneOn_deriv_sqrtComp`,
  `IsZeroConvexConcaveDeriv.iteratedDeriv_two_sqrtComp_nonpos`,
  `IsZeroConvexConcaveDeriv.derivWithin_sqrtComp_nonneg`,
  `IsZeroConvexConcaveDeriv.antitoneOn_derivWithin_sqrtComp`,
  `IsZeroConvexConcaveDeriv.iteratedDerivWithin_two_sqrtComp_nonpos`,
  `IsZeroSmoothConvexConcaveDeriv.iteratedDeriv_two_sqrtComp`,
  `IsZeroSmoothConvexConcaveDeriv.iteratedDeriv_two_sqrtComp_nonpos`,
  `IsZeroConvexConcaveDeriv.sqrtComp_mul_le_mul_derivWithin_half`.
* Merging inequalities:
  `add_apply_le_four_add_apply_of_concaveOn`,
  `IsConvexConcaveDeriv.derivWithin_add_derivWithin_le`,
  `IsZeroConvexConcaveDeriv.sqrtComp_four_sub_le_two_mul`,
  `IsZeroConvexConcaveDeriv.sqrtComp_four_sub_le`,
  `IsZeroConvexConcaveDeriv.apply_abs_four_sub_le`.
* Concrete benchmark examples:
  `isZeroSmoothConvexConcaveDeriv_id`,
  `isZeroSmoothConvexConcaveDeriv_sq`,
  `isZeroConvexConcaveDeriv_rpow`,
  `isZeroSmoothConvexConcaveDeriv_shiftedRpow`,
  `huberLoss`, `huberLoss_eq_mul_variationalAnalysis_huberLoss`,
  `isZeroSmoothConvexConcaveDeriv_huberLoss`,
  `not_contDiffOn_two_huberLoss`,
  `pseudoHuberLoss`, `isZeroSmoothConvexConcaveDeriv_pseudoHuberLoss`.

## Source correspondence

* `\label{lmm:tranconcave}` (`auxiliary.tex:113`):
  `IsConvexConcaveDeriv.derivWithin_add_and_midpoint_bounds`,
  `IsConvexConcaveDeriv.derivWithin_add_le_add_derivWithin`,
  `IsConvexConcaveDeriv.add_derivWithin_le_two_mul_derivWithin_midpoint`,
  `IsConvexConcaveDeriv.mul_derivWithin_le_derivWithin_mul_of_le_one`,
  `IsConvexConcaveDeriv.derivWithin_mul_le_mul_derivWithin_of_one_le`,
  `IsConvexConcaveDeriv.mul_derivWithin_le_mul_derivWithin`.
* `\label{lmm:ccsqrtprop}` (`proof.tex:11`):
  `IsZeroConvexConcaveDeriv.sqrtComp_nonneg`,
  `IsZeroConvexConcaveDeriv.monotoneOn_sqrtComp`,
  `IsZeroConvexConcaveDeriv.concaveOn_sqrtComp`,
  `IsZeroConvexConcaveDeriv.deriv_sqrtComp`,
  `IsZeroConvexConcaveDeriv.deriv_sqrtComp_nonneg`,
  `IsZeroConvexConcaveDeriv.antitoneOn_deriv_sqrtComp`,
  `IsZeroConvexConcaveDeriv.iteratedDeriv_two_sqrtComp_nonpos`,
  `IsZeroConvexConcaveDeriv.derivWithin_sqrtComp_nonneg`,
  `IsZeroConvexConcaveDeriv.antitoneOn_derivWithin_sqrtComp`,
  `IsZeroConvexConcaveDeriv.iteratedDerivWithin_two_sqrtComp_nonpos`,
  `IsZeroSmoothConvexConcaveDeriv.iteratedDeriv_two_sqrtComp`,
  `IsZeroSmoothConvexConcaveDeriv.iteratedDeriv_two_sqrtComp_nonpos`.
* `\label{lmm:cc:transdtran}` (`auxiliary.tex:145`):
  `IsZeroConvexConcaveDeriv.sqrtComp_mul_le_mul_derivWithin_half`.
* `\label{lmm:aux:redistri}` (`auxiliary.tex:183`):
  `antitoneOn_add_add_sub_of_concaveOn`, `apply_add_le_of_concaveOn`,
  `monotoneOn_add_add_sub_of_convexOn`.
* `\label{lmm:aux:six}` (`auxiliary.tex:209`):
  `add_apply_le_four_add_apply_of_concaveOn`.
* `\label{lmm:aux:extreme}` (`auxiliary.tex:234`):
  `IsConvexConcaveDeriv.derivWithin_add_derivWithin_le`.
* `\label{lmm:f1}` (`auxiliary.tex:247`):
  `IsZeroConvexConcaveDeriv.sqrtComp_four_sub_le_two_mul`.
* `\label{lmm:f2}` (`auxiliary.tex:273`):
  `IsZeroConvexConcaveDeriv.sqrtComp_four_sub_le`.
* `\label{lmm:merging:simple}` (`auxiliary.tex:320`):
  `IsZeroConvexConcaveDeriv.apply_abs_four_sub_le`.
* Benchmark examples (`intro.tex:19, 25, 151, 230–239`):
  `isZeroSmoothConvexConcaveDeriv_id`, `isZeroSmoothConvexConcaveDeriv_sq`,
  `isZeroConvexConcaveDeriv_rpow`, `isZeroSmoothConvexConcaveDeriv_shiftedRpow`,
  `huberLoss_eq_mul_variationalAnalysis_huberLoss`,
  `isZeroSmoothConvexConcaveDeriv_huberLoss`, `not_contDiffOn_two_huberLoss`,
  `isZeroSmoothConvexConcaveDeriv_pseudoHuberLoss`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_01361

open Filter Set
open scoped Topology

/-! ### Redistribution and concave-derivative inequalities -/

/-- Redistribution monotonicity for concave functions on `[0, ∞)`: for `0 ≤ b ≤ a`, the map
`x ↦ f (a + x) + f (b - x)` is nonincreasing on `[0, b]`. -/
theorem antitoneOn_add_add_sub_of_concaveOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    AntitoneOn (fun x ↦ f (a + x) + f (b - x)) (Set.Icc 0 b) := by
  intro x hx y hy hxy
  have h := TauCeti.add_le_add_of_convexOn_of_add_eq hf.neg
    (a := a + x) (b := b - x) (c := b - y) (d := a + y)
    (show b - y ∈ Set.Ici 0 from sub_nonneg.mpr hy.2)
    (show a + y ∈ Set.Ici 0 from add_nonneg (hb.trans hba) hy.1)
    (by linarith [hx.1, hy.1]) (by linarith) (by ring)
  simp only [Pi.neg_apply] at h
  linarith

/-- Subadditivity on `[0, ∞)` of a concave function `f` with `0 ≤ f 0`. -/
theorem apply_add_le_of_concaveOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : 0 ≤ f 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f (x + y) ≤ f x + f y := by
  wlog hyx : y ≤ x generalizing x y
  · rw [add_comm x y, add_comm (f x) (f y)]
    exact this hy hx (le_of_not_ge hyx)
  have hanti := antitoneOn_add_add_sub_of_concaveOn hf hy hyx
  have hle := hanti ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  simp only [add_zero, sub_self, sub_zero] at hle
  linarith

/-- Redistribution monotonicity for convex functions on `[0, ∞)`: for `0 ≤ b ≤ a`, the map
`x ↦ f (a + x) + f (b - x)` is nondecreasing on `[0, b]`. -/
theorem monotoneOn_add_add_sub_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    MonotoneOn (fun x ↦ f (a + x) + f (b - x)) (Set.Icc 0 b) := by
  intro x hx y hy hxy
  have h := antitoneOn_add_add_sub_of_concaveOn hf.neg hb hba hx hy hxy
  simp only [Pi.neg_apply] at h
  linarith

/-- Subadditivity of `derivWithin τ (Set.Ici 0)` on `[0, ∞)` for `τ ∈ S`. -/
theorem IsConvexConcaveDeriv.derivWithin_add_le_add_derivWithin {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    derivWithin τ (Set.Ici 0) (x + y) ≤
      derivWithin τ (Set.Ici 0) x + derivWithin τ (Set.Ici 0) y :=
  apply_add_le_of_concaveOn hτ.concaveOn_derivWithin (hτ.derivWithin_nonneg le_rfl) hx hy

/-- Midpoint concavity bound $\tau'(x) + \tau'(y) \le 2 \tau'(\frac{x + y}{2})$ for `τ ∈ S` and
`x, y ≥ 0`. -/
theorem IsConvexConcaveDeriv.add_derivWithin_le_two_mul_derivWithin_midpoint {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    derivWithin τ (Set.Ici 0) x + derivWithin τ (Set.Ici 0) y ≤
      2 * derivWithin τ (Set.Ici 0) ((x + y) / 2) := by
  have hc := hτ.concaveOn_derivWithin.2 hx hy
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have hmid : 1 / 2 * x + 1 / 2 * y = (x + y) / 2 := by ring
  rw [hmid] at hc
  linarith

/-- Combined subadditivity and midpoint bounds on `derivWithin τ (Set.Ici 0)` for `τ ∈ S`. -/
theorem IsConvexConcaveDeriv.derivWithin_add_and_midpoint_bounds {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    derivWithin τ (Set.Ici 0) (x + y) ≤
        derivWithin τ (Set.Ici 0) x + derivWithin τ (Set.Ici 0) y ∧
      derivWithin τ (Set.Ici 0) x + derivWithin τ (Set.Ici 0) y ≤
        2 * derivWithin τ (Set.Ici 0) ((x + y) / 2) :=
  ⟨hτ.derivWithin_add_le_add_derivWithin hx hy,
    hτ.add_derivWithin_le_two_mul_derivWithin_midpoint hx hy⟩

/-- Sublinear scaling $a \tau'(x) \le \tau'(a x)$ for `τ ∈ S`, `0 ≤ a ≤ 1`, and `0 ≤ x`. -/
theorem IsConvexConcaveDeriv.mul_derivWithin_le_derivWithin_mul_of_le_one {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) {a x : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 ≤ x) :
    a * derivWithin τ (Set.Ici 0) x ≤ derivWithin τ (Set.Ici 0) (a * x) := by
  have hc := hτ.concaveOn_derivWithin.2 (self_mem_Ici (a := (0 : ℝ))) hx
    (sub_nonneg.mpr ha1) ha (sub_add_cancel 1 a)
  simp only [smul_eq_mul, mul_zero, zero_add] at hc
  have h0_nn : 0 ≤ (1 - a) * derivWithin τ (Set.Ici 0) 0 :=
    mul_nonneg (sub_nonneg.mpr ha1) (hτ.derivWithin_nonneg le_rfl)
  linarith

/-- Sublinear scaling $\tau'(a x) \le a \tau'(x)$ for `τ ∈ S`, `1 ≤ a`, and `0 ≤ x`. -/
theorem IsConvexConcaveDeriv.derivWithin_mul_le_mul_derivWithin_of_one_le {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) {a x : ℝ} (ha1 : 1 ≤ a) (hx : 0 ≤ x) :
    derivWithin τ (Set.Ici 0) (a * x) ≤ a * derivWithin τ (Set.Ici 0) x := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  have h1 := hτ.mul_derivWithin_le_derivWithin_mul_of_le_one
    (one_div_nonneg.mpr ha_pos.le) (by rw [one_div_le ha_pos zero_lt_one]; simpa using ha1)
    (mul_nonneg ha_pos.le hx)
  have hmul : 1 / a * (a * x) = x := by field_simp [ha_pos.ne']
  rw [hmul, one_div_mul_eq_div, div_le_iff₀' ha_pos] at h1
  exact h1

/-- Balanced slope inequality $x \tau'(y) \le y \tau'(x)$ for `τ ∈ S` and `0 ≤ x ≤ y`. -/
theorem IsConvexConcaveDeriv.mul_derivWithin_le_mul_derivWithin {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * derivWithin τ (Set.Ici 0) y ≤ y * derivWithin τ (Set.Ici 0) x := by
  rcases (hx.trans hxy).eq_or_lt with hy0 | hy_pos
  · have hx0 : x = 0 := le_antisymm (hxy.trans_eq hy0.symm) hx
    simp [hx0, hy0.symm]
  · have h1 := hτ.mul_derivWithin_le_derivWithin_mul_of_le_one
      (div_nonneg hx hy_pos.le) ((div_le_one hy_pos).mpr hxy) hy_pos.le
    rw [div_mul_cancel₀ x hy_pos.ne', div_mul_eq_mul_div, div_le_iff₀ hy_pos] at h1
    linarith

/-! ### Properties of $\tau_{\sqrt{}}$ -/

/-- Monotonicity of `sqrtComp τ` on `[0, ∞)` for `τ ∈ S_0`. -/
theorem IsZeroConvexConcaveDeriv.monotoneOn_sqrtComp {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) : MonotoneOn (sqrtComp τ) (Set.Ici 0) := by
  intro x _ y _ hxy
  rw [sqrtComp_apply, sqrtComp_apply]
  exact hτ.isConvexConcaveDeriv.monotoneOn
    (Real.sqrt_nonneg x) (Real.sqrt_nonneg y) (Real.sqrt_le_sqrt hxy)

/-- Nonnegativity of `sqrtComp τ` on `[0, ∞)` for `τ ∈ S_0`. -/
theorem IsZeroConvexConcaveDeriv.sqrtComp_nonneg {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sqrtComp τ x := by
  simpa only [sqrtComp_zero, hτ.map_zero] using hτ.monotoneOn_sqrtComp self_mem_Ici hx hx

/-- Continuity of `sqrtComp τ` on `[0, ∞)` for `τ ∈ S_0`. -/
theorem IsZeroConvexConcaveDeriv.continuousOn_sqrtComp {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) : ContinuousOn (sqrtComp τ) (Set.Ici 0) := by
  rw [sqrtComp_def]
  exact hτ.isConvexConcaveDeriv.continuousOn.comp Real.continuous_sqrt.continuousOn
    fun x _ ↦ Real.sqrt_nonneg x

private lemma hasDerivAt_sqrtComp_of_pos {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {x : ℝ} (hx : 0 < x) : HasDerivAt (sqrtComp τ) (deriv τ √x / (2 * √x)) x := by
  have hsq_pos : 0 < √x := Real.sqrt_pos.mpr hx
  have hcomp := (hτ.differentiableAt hsq_pos).hasDerivAt.comp x (Real.hasDerivAt_sqrt hx.ne')
  rw [sqrtComp_def]
  simpa only [Function.comp_def, mul_one_div] using hcomp

/-- Differentiability of `sqrtComp τ` at `x > 0` for `τ ∈ S_0`. -/
theorem IsZeroConvexConcaveDeriv.differentiableAt_sqrtComp {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (sqrtComp τ) x :=
  (hasDerivAt_sqrtComp_of_pos hτ.isConvexConcaveDeriv hx).differentiableAt

/-- First derivative formula $(\tau_{\sqrt{}})'(x) = \frac{\tau'(\sqrt{x})}{2\sqrt{x}}$ for
`τ ∈ S_0` and `x > 0`. -/
theorem IsZeroConvexConcaveDeriv.deriv_sqrtComp {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ)
    {x : ℝ} (hx : 0 < x) : deriv (sqrtComp τ) x = deriv τ √x / (2 * √x) :=
  (hasDerivAt_sqrtComp_of_pos hτ.isConvexConcaveDeriv hx).deriv

/-- First derivative formula for `sqrtComp τ` written with `derivWithin τ (Set.Ici 0)`. -/
theorem IsZeroConvexConcaveDeriv.deriv_sqrtComp_eq_derivWithin {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {x : ℝ} (hx : 0 < x) :
    deriv (sqrtComp τ) x = derivWithin τ (Set.Ici 0) √x / (2 * √x) := by
  rw [hτ.deriv_sqrtComp hx, hτ.isConvexConcaveDeriv.derivWithin_eq_deriv (Real.sqrt_pos.mpr hx)]

/-- Nonnegativity of `deriv (sqrtComp τ) x` for `τ ∈ S_0` and `x > 0`. -/
theorem IsZeroConvexConcaveDeriv.deriv_sqrtComp_nonneg {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {x : ℝ} (hx : 0 < x) :
    0 ≤ deriv (sqrtComp τ) x := by
  rw [hτ.deriv_sqrtComp hx]
  have hsq : 0 < √x := Real.sqrt_pos.mpr hx
  exact div_nonneg (hτ.isConvexConcaveDeriv.deriv_nonneg hsq) (by positivity)

/-- `deriv (sqrtComp τ)` is nonincreasing on `(0, ∞)` for `τ ∈ S_0`. -/
theorem IsZeroConvexConcaveDeriv.antitoneOn_deriv_sqrtComp {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) : AntitoneOn (deriv (sqrtComp τ)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [hτ.deriv_sqrtComp_eq_derivWithin hx, hτ.deriv_sqrtComp_eq_derivWithin hy]
  have hsqx : 0 < √x := Real.sqrt_pos.mpr hx
  have hsqy : 0 < √y := Real.sqrt_pos.mpr hy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hbal := hτ.isConvexConcaveDeriv.mul_derivWithin_le_mul_derivWithin
    hsqx.le (Real.sqrt_le_sqrt hxy)
  linarith

/-- Concavity of `sqrtComp τ` on `[0, ∞)` for `τ ∈ S_0`. -/
theorem IsZeroConvexConcaveDeriv.concaveOn_sqrtComp {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) : ConcaveOn ℝ (Set.Ici 0) (sqrtComp τ) := by
  have hdiff_neg : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (-sqrtComp τ) x :=
    fun x hx ↦ (hτ.differentiableAt_sqrtComp hx).neg
  have hmono_neg : MonotoneOn (deriv (-sqrtComp τ)) (Set.Ioi 0) := by
    intro x hx y hy hxy
    rw [deriv.neg, deriv.neg]
    exact neg_le_neg (hτ.antitoneOn_deriv_sqrtComp hx hy hxy)
  have hconv_Ioi : ConvexOn ℝ (Set.Ioi 0) (-sqrtComp τ) :=
    (hmono_neg.mono interior_subset).convexOn_of_deriv (convex_Ioi 0)
      (hτ.continuousOn_sqrtComp.neg.mono Ioi_subset_Ici_self)
      (fun x hx ↦ by rw [interior_Ioi] at hx; exact (hdiff_neg x hx).differentiableWithinAt)
  have hconv_cl : ConvexOn ℝ (closure (Set.Ioi (0 : ℝ))) (-sqrtComp τ) :=
    ConvexOn.closure_of_continuousOn hconv_Ioi
      (by rw [closure_Ioi]; exact hτ.continuousOn_sqrtComp.neg)
  rw [closure_Ioi] at hconv_cl
  exact neg_convexOn_iff.mp hconv_cl

/-- `C^k` smoothness of `sqrtComp τ` on `(0, ∞)` for `τ ∈ S^k`. -/
theorem IsSmoothConvexConcaveDeriv.contDiffOn_sqrtComp {k : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv k τ) : ContDiffOn ℝ k (sqrtComp τ) (Set.Ioi 0) := by
  have hsqrt_smooth : ContDiffOn ℝ k Real.sqrt (Set.Ioi 0) := by
    intro x hx
    exact ((Real.contDiffAt_sqrt hx.ne').of_le le_top).contDiffWithinAt
  rw [sqrtComp_def]
  exact hτ.contDiffOn.comp hsqrt_smooth fun x _ ↦ Real.sqrt_nonneg x

/-- `C^2` smoothness of `sqrtComp τ` on `(0, ∞)` for `τ ∈ S_0^2`. -/
theorem IsZeroSmoothConvexConcaveDeriv.contDiffOn_two_sqrtComp {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 2 τ) : ContDiffOn ℝ 2 (sqrtComp τ) (Set.Ioi 0) :=
  hτ.isSmoothConvexConcaveDeriv.contDiffOn_sqrtComp

/-- `C^3` smoothness of `sqrtComp τ` on `(0, ∞)` for `τ ∈ S_0^3`. -/
theorem IsZeroSmoothConvexConcaveDeriv.contDiffOn_three_sqrtComp {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) : ContDiffOn ℝ 3 (sqrtComp τ) (Set.Ioi 0) :=
  hτ.isSmoothConvexConcaveDeriv.contDiffOn_sqrtComp

/-- Second derivative formula
$(\tau_{\sqrt{}})''(x) = \frac{\tau''(\sqrt{x}) - \tau'(\sqrt{x}) / \sqrt{x}}{4 x}$
for `τ ∈ S_0^2` and `x > 0`. -/
theorem IsZeroSmoothConvexConcaveDeriv.iteratedDeriv_two_sqrtComp {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 2 τ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (sqrtComp τ) x =
      (iteratedDerivWithin 2 τ (Set.Ici 0) √x -
        derivWithin τ (Set.Ici 0) √x / √x) / (4 * x) := by
  have hsq_pos : 0 < √x := Real.sqrt_pos.mpr hx
  have hdiff1 : DifferentiableOn ℝ (derivWithin τ (Set.Ici 0)) (Set.Ici 0) := by
    simpa only [iteratedDerivWithin_one] using
      hτ.contDiffOn.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
        (uniqueDiffOn_Ici 0)
  have hda_d : DifferentiableAt ℝ (derivWithin τ (Set.Ici 0)) √x :=
    (hdiff1 √x hsq_pos.le).differentiableAt (Ici_mem_nhds hsq_pos)
  have hhd_d : HasDerivAt (derivWithin τ (Set.Ici 0))
      (iteratedDerivWithin 2 τ (Set.Ici 0) √x) √x := by
    have h := hda_d.hasDerivAt
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hsq_pos)] at h
    have hi2 : iteratedDerivWithin 2 τ (Set.Ici 0) √x =
        derivWithin (derivWithin τ (Set.Ici 0)) (Set.Ici 0) √x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rwa [hi2]
  have hhd_num : HasDerivAt (fun z ↦ derivWithin τ (Set.Ici 0) √z)
      (iteratedDerivWithin 2 τ (Set.Ici 0) √x * (1 / (2 * √x))) x :=
    hhd_d.comp x (Real.hasDerivAt_sqrt hx.ne')
  have hhd_den : HasDerivAt (fun z ↦ 2 * √z) (2 * (1 / (2 * √x))) x :=
    (Real.hasDerivAt_sqrt hx.ne').const_mul 2
  have hden_ne : 2 * √x ≠ 0 := by positivity
  have hhd_quot : HasDerivAt (fun z ↦ derivWithin τ (Set.Ici 0) √z / (2 * √z))
      ((iteratedDerivWithin 2 τ (Set.Ici 0) √x * (1 / (2 * √x)) * (2 * √x) -
          derivWithin τ (Set.Ici 0) √x * (2 * (1 / (2 * √x)))) /
        (2 * √x) ^ 2) x :=
    hhd_num.div hhd_den hden_ne
  have heq_ev : deriv (sqrtComp τ) =ᶠ[𝓝 x]
      fun z ↦ derivWithin τ (Set.Ici 0) √z / (2 * √z) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact hτ.isZeroConvexConcaveDeriv.deriv_sqrtComp_eq_derivWithin hz
  have hi2 : iteratedDeriv 2 (sqrtComp τ) x = deriv (deriv (sqrtComp τ)) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hi2, heq_ev.deriv_eq, hhd_quot.deriv]
  have hsq_sq : √x ^ 2 = x := Real.sq_sqrt hx.le
  field_simp [hsq_pos.ne', hx.ne']
  rw [hsq_sq]
  ring

/-- Nonpositivity of `iteratedDeriv 2 (sqrtComp τ) x` for `τ ∈ S_0` and `x > 0`. -/
theorem IsZeroConvexConcaveDeriv.iteratedDeriv_two_sqrtComp_nonpos {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (sqrtComp τ) x ≤ 0 := by
  have hi2 : iteratedDeriv 2 (sqrtComp τ) x = deriv (deriv (sqrtComp τ)) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hi2]
  by_cases hda : DifferentiableAt ℝ (deriv (sqrtComp τ)) x
  · have hslope : Tendsto (slope (deriv (sqrtComp τ)) x) (𝓝[>] x)
        (𝓝 (deriv (deriv (sqrtComp τ)) x)) :=
      (hasDerivAt_iff_tendsto_slope.mp hda.hasDerivAt).mono_left
        (nhdsWithin_mono x fun y (hy : x < y) ↦ ne_of_gt hy)
    refine le_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hτ.antitoneOn_deriv_sqrtComp hx (hx.trans hy) hy.le))
      (sub_pos.mpr hy).le
  · rw [deriv_zero_of_not_differentiableAt hda]

/-- Nonnegativity of `derivWithin (sqrtComp τ) (Set.Ici 0)` on `[0, ∞)` when `sqrtComp τ` is
differentiable on `[0, ∞)` for `τ ∈ S_0`. -/
theorem IsZeroConvexConcaveDeriv.derivWithin_sqrtComp_nonneg {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) (hd : DifferentiableOn ℝ (sqrtComp τ) (Set.Ici 0))
    {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ derivWithin (sqrtComp τ) (Set.Ici 0) x := by
  have hhd := (hd x hx).hasDerivWithinAt
  have hslope : Tendsto (slope (sqrtComp τ) x) (𝓝[>] x)
      (𝓝 (derivWithin (sqrtComp τ) (Set.Ici 0) x)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hhd).mono_left
      (nhdsWithin_mono x fun y (hy : x < y) ↦ ⟨hx.trans hy.le, ne_of_gt hy⟩)
  refine ge_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hτ.monotoneOn_sqrtComp hx (hx.trans hy.le) hy.le))
    (sub_pos.mpr hy).le

/-- `derivWithin (sqrtComp τ) (Set.Ici 0)` is nonincreasing on `[0, ∞)` when `sqrtComp τ` is
differentiable on `[0, ∞)` for `τ ∈ S_0`. -/
theorem IsZeroConvexConcaveDeriv.antitoneOn_derivWithin_sqrtComp {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) (hd : DifferentiableOn ℝ (sqrtComp τ) (Set.Ici 0)) :
    AntitoneOn (derivWithin (sqrtComp τ) (Set.Ici 0)) (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases hx.eq_or_lt with rfl | hx_pos
  · rcases hy.eq_or_lt with rfl | hy_pos
    · exact le_rfl
    · rw [derivWithin_of_mem_nhds (Ici_mem_nhds hy_pos)]
      have hhd := (hd 0 self_mem_Ici).hasDerivWithinAt
      have hslope : Tendsto (slope (sqrtComp τ) 0) (𝓝[>] 0)
          (𝓝 (derivWithin (sqrtComp τ) (Set.Ici 0) 0)) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp hhd).mono_left
          (nhdsWithin_mono 0 fun z (hz : 0 < z) ↦ ⟨hz.le, ne_of_gt hz⟩)
      refine ge_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsGT hy_pos] with z hz
      have hcont : ContinuousOn (sqrtComp τ) (Set.Icc 0 z) :=
        hτ.continuousOn_sqrtComp.mono fun w hw ↦ hw.1
      have hdiff : DifferentiableOn ℝ (sqrtComp τ) (Set.Ioo 0 z) :=
        fun w hw ↦ (hτ.differentiableAt_sqrtComp hw.1).differentiableWithinAt
      obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope (sqrtComp τ) hz.1 hcont hdiff
      rw [slope_def_field, ← hc_eq]
      exact hτ.antitoneOn_deriv_sqrtComp hc.1 hy_pos (hc.2.trans hz.2).le
  · have hy_pos : 0 < y := hx_pos.trans_le hxy
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx_pos),
      derivWithin_of_mem_nhds (Ici_mem_nhds hy_pos)]
    exact hτ.antitoneOn_deriv_sqrtComp hx_pos hy_pos hxy

/-- Nonpositivity of `iteratedDerivWithin 2 (sqrtComp τ) (Set.Ici 0)` on `[0, ∞)` when `sqrtComp τ`
is twice differentiable on `[0, ∞)` for `τ ∈ S_0`. -/
theorem IsZeroConvexConcaveDeriv.iteratedDerivWithin_two_sqrtComp_nonpos {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) (hd1 : DifferentiableOn ℝ (sqrtComp τ) (Set.Ici 0))
    (hd2 : DifferentiableOn ℝ (derivWithin (sqrtComp τ) (Set.Ici 0)) (Set.Ici 0))
    {x : ℝ} (hx : 0 ≤ x) :
    iteratedDerivWithin 2 (sqrtComp τ) (Set.Ici 0) x ≤ 0 := by
  have hi2 : iteratedDerivWithin 2 (sqrtComp τ) (Set.Ici 0) x =
      derivWithin (derivWithin (sqrtComp τ) (Set.Ici 0)) (Set.Ici 0) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  rw [hi2]
  have hhd := (hd2 x hx).hasDerivWithinAt
  have hslope : Tendsto (slope (derivWithin (sqrtComp τ) (Set.Ici 0)) x) (𝓝[>] x)
      (𝓝 (derivWithin (derivWithin (sqrtComp τ) (Set.Ici 0)) (Set.Ici 0) x)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hhd).mono_left
      (nhdsWithin_mono x fun y (hy : x < y) ↦ ⟨hx.trans hy.le, ne_of_gt hy⟩)
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hτ.antitoneOn_derivWithin_sqrtComp hd1 hx (hx.trans hy.le) hy.le))
    (sub_pos.mpr hy).le

/-- Nonpositivity of `iteratedDeriv 2 (sqrtComp τ) x` for `τ ∈ S_0^2` and `x > 0`. -/
theorem IsZeroSmoothConvexConcaveDeriv.iteratedDeriv_two_sqrtComp_nonpos {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 2 τ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (sqrtComp τ) x ≤ 0 :=
  hτ.isZeroConvexConcaveDeriv.iteratedDeriv_two_sqrtComp_nonpos hx

/-- Square-root and derivative bound $\tau(\sqrt{x y}) \le x \tau'(\frac{1}{2} y)$ for `τ ∈ S_0`
and `0 ≤ y ≤ x`. -/
theorem IsZeroConvexConcaveDeriv.sqrtComp_mul_le_mul_derivWithin_half {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    sqrtComp τ (x * y) ≤ x * derivWithin τ (Set.Ici 0) (y / 2) := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp only [mul_zero, sqrtComp_zero, hτ.map_zero, zero_div]
    exact mul_nonneg hyx (hτ.isConvexConcaveDeriv.derivWithin_nonneg le_rfl)
  · let φ : ℝ → ℝ := fun t ↦ t * derivWithin τ (Set.Ici 0) (y / 2) - sqrtComp τ (t * y)
    have hcont : ContinuousOn φ (Set.Ici y) :=
      (continuousOn_id.mul continuousOn_const).sub
        (hτ.continuousOn_sqrtComp.comp (continuousOn_id.mul continuousOn_const)
          fun t (ht : t ∈ Set.Ici y) ↦
            show t * y ∈ Set.Ici 0 from mul_nonneg (hy_pos.le.trans ht) hy_pos.le)
    have hmono : MonotoneOn φ (Set.Ici y) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici y) hcont
        (f' := fun t ↦ derivWithin τ (Set.Ici 0) (y / 2) -
          derivWithin τ (Set.Ici 0) √(t * y) * y / (2 * √(t * y))) ?_ ?_
      · intro t ht
        rw [interior_Ici] at ht
        have ht_pos : 0 < t := hy_pos.trans ht
        have hty_pos : 0 < t * y := mul_pos ht_pos hy_pos
        have hhd_lin : HasDerivAt (fun s ↦ s * derivWithin τ (Set.Ici 0) (y / 2))
            (derivWithin τ (Set.Ici 0) (y / 2)) t := by
          simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const _
        have hhd_sq : HasDerivAt (fun s ↦ sqrtComp τ (s * y))
            (derivWithin τ (Set.Ici 0) √(t * y) * y / (2 * √(t * y))) t := by
          have hc := (hasDerivAt_sqrtComp_of_pos hτ.isConvexConcaveDeriv hty_pos).comp t
            (by simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const y)
          rw [← hτ.isConvexConcaveDeriv.derivWithin_eq_deriv (Real.sqrt_pos.mpr hty_pos)] at hc
          simpa only [Function.comp_def, div_mul_eq_mul_div] using hc
        exact (hhd_lin.sub hhd_sq).hasDerivWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht_pos : 0 < t := hy_pos.trans ht
        have hsqt : 0 < √t := Real.sqrt_pos.mpr ht_pos
        have hsqy : 0 < √y := Real.sqrt_pos.mpr hy_pos
        have ha_le : √y / (2 * √t) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : √y ≤ √t := Real.sqrt_le_sqrt ht.le
          linarith
        have hsc := hτ.isConvexConcaveDeriv.mul_derivWithin_le_derivWithin_mul_of_le_one
          (by positivity) ha_le (Real.sqrt_nonneg (t * y))
        have harg : √y / (2 * √t) * √(t * y) = y / 2 := by
          rw [Real.sqrt_mul ht_pos.le]
          have hy_sq : √y * √y = y := Real.mul_self_sqrt hy_pos.le
          field_simp [hsqt.ne']
          linarith
        have hlhs : derivWithin τ (Set.Ici 0) √(t * y) * y / (2 * √(t * y)) =
            √y / (2 * √t) * derivWithin τ (Set.Ici 0) √(t * y) := by
          rw [Real.sqrt_mul ht_pos.le]
          have hy_sq : √y * √y = y := Real.mul_self_sqrt hy_pos.le
          field_simp [hsqt.ne', hsqy.ne']
          linear_combination -derivWithin τ (Set.Ici 0) (√t * √y) * hy_sq
        rw [harg] at hsc
        rw [hlhs]
        linarith
    have hφy_nn : 0 ≤ φ y := by
      dsimp only [φ]
      rw [← sq, sqrtComp_sq_of_nonneg τ hy_pos.le]
      have hb := hτ.isConvexConcaveDeriv.sub_le_sub_mul_derivWithin_midpoint le_rfl hy_pos.le
      rw [hτ.map_zero, sub_zero, sub_zero, add_zero] at hb
      linarith
    have hle := hmono self_mem_Ici hyx hyx
    dsimp only [φ] at hle
    linarith

/-! ### Merging inequalities -/

private lemma add_apply_le_four_add_apply_ordered {f : ℝ → ℝ}
    (hf0 : 0 ≤ f 0) (hmono : MonotoneOn f (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) f)
    {x₁ x₂ x₃ x₄ x₅ x₆ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hx₄ : 0 ≤ x₄)
    (hx₅ : 0 ≤ x₅) (hx₆ : 0 ≤ x₆)
    (h₂₁ : x₂ ≤ x₁) (h₃₁ : x₃ ≤ x₁) (h₄₁ : x₄ ≤ x₁)
    (h₁₅ : x₁ ≤ x₅) (h₆₅ : x₆ ≤ x₅)
    (hsum : x₅ + x₆ ≤ x₁ + x₂ + x₃ + x₄) :
    f x₅ + f x₆ ≤ f x₁ + f x₂ + f x₃ + f x₄ := by
  rcases le_or_gt x₆ x₁ with h₆₁ | h₁₆
  · let u : ℝ := x₅ + x₆ - x₁
    have hu_nn : 0 ≤ u := by dsimp [u]; linarith
    have h4 := TauCeti.add_le_add_of_convexOn_of_add_eq hconc.neg
      (a := x₁) (b := u) (c := x₆) (d := x₅) hx₆ hx₅ h₆₁ h₁₅ (by dsimp [u]; ring)
    simp only [Pi.neg_apply] at h4
    have hu_le : u ≤ x₂ + x₃ + x₄ := by dsimp [u]; linarith
    have hfu : f u ≤ f (x₂ + x₃ + x₄) :=
      hmono hu_nn (add_nonneg (add_nonneg hx₂ hx₃) hx₄) hu_le
    have hsub1 : f (x₂ + x₃ + x₄) ≤ f (x₂ + x₃) + f x₄ :=
      apply_add_le_of_concaveOn hconc hf0 (add_nonneg hx₂ hx₃) hx₄
    have hsub2 : f (x₂ + x₃) ≤ f x₂ + f x₃ :=
      apply_add_le_of_concaveOn hconc hf0 hx₂ hx₃
    linarith
  · let s : ℝ := (x₅ + x₆) / 2
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs_nn : 0 ≤ s := hs_pos.le
    have hfs_nn : 0 ≤ f s := hf0.trans (hmono self_mem_Ici hs_nn hs_nn)
    have hmid : f x₅ + f x₆ ≤ 2 * f s := by
      have hc := hconc.2 hx₅ hx₆
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hc
      have heq : 1 / 2 * x₅ + 1 / 2 * x₆ = s := by dsimp [s]; ring
      rw [heq] at hc
      linarith
    have hlin : ∀ t, 0 ≤ t → t ≤ s → t / s * f s ≤ f t := by
      intro t ht hts
      have hc := hconc.2 (self_mem_Ici (a := (0 : ℝ))) hs_nn
        (sub_nonneg.mpr ((div_le_one hs_pos).mpr hts)) (div_nonneg ht hs_nn)
        (sub_add_cancel 1 (t / s))
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hs_pos.ne'] at hc
      have h0 : 0 ≤ (1 - t / s) * f 0 :=
        mul_nonneg (sub_nonneg.mpr ((div_le_one hs_pos).mpr hts)) hf0
      linarith
    have h1 := hlin x₁ hx₁ (by dsimp [s]; linarith)
    have h2 := hlin x₂ hx₂ (by dsimp [s]; linarith)
    have h3 := hlin x₃ hx₃ (by dsimp [s]; linarith)
    have h4 := hlin x₄ hx₄ (by dsimp [s]; linarith)
    have hratio : 2 ≤ (x₁ + x₂ + x₃ + x₄) / s := by
      rw [le_div_iff₀ hs_pos]
      dsimp [s]
      linarith
    have hmul : 2 * f s ≤ (x₁ + x₂ + x₃ + x₄) / s * f s :=
      mul_le_mul_of_nonneg_right hratio hfs_nn
    have hadd_div : (x₁ + x₂ + x₃ + x₄) / s * f s =
        x₁ / s * f s + x₂ / s * f s + x₃ / s * f s + x₄ / s * f s := by ring
    linarith

/-- Six-point submajorization inequality for nonnegative, nondecreasing, concave functions on
`[0, ∞)`: if `max (max x₁ x₂) (max x₃ x₄) ≤ max x₅ x₆` and `x₅ + x₆ ≤ x₁ + x₂ + x₃ + x₄`, then
`f x₅ + f x₆ ≤ f x₁ + f x₂ + f x₃ + f x₄`. -/
theorem add_apply_le_four_add_apply_of_concaveOn {f : ℝ → ℝ}
    (hf0 : 0 ≤ f 0) (hmono : MonotoneOn f (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) f)
    {x₁ x₂ x₃ x₄ x₅ x₆ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hx₄ : 0 ≤ x₄)
    (hx₅ : 0 ≤ x₅) (hx₆ : 0 ≤ x₆)
    (hmax : max (max x₁ x₂) (max x₃ x₄) ≤ max x₅ x₆)
    (hsum : x₅ + x₆ ≤ x₁ + x₂ + x₃ + x₄) :
    f x₅ + f x₆ ≤ f x₁ + f x₂ + f x₃ + f x₄ := by
  wlog h₆₅ : x₆ ≤ x₅ generalizing x₅ x₆
  · rw [add_comm (f x₅) (f x₆)]
    exact this hx₆ hx₅ (by rwa [max_comm x₆ x₅]) (by linarith) (le_of_not_ge h₆₅)
  rw [max_eq_left h₆₅] at hmax
  let M : ℝ := max (max x₁ x₂) (max x₃ x₄)
  have hmaxM : M ≤ x₅ := hmax
  have hm1 : x₁ ≤ M := (le_max_left x₁ x₂).trans (le_max_left _ _)
  have hm2 : x₂ ≤ M := (le_max_right x₁ x₂).trans (le_max_left _ _)
  have hm3 : x₃ ≤ M := (le_max_left x₃ x₄).trans (le_max_right _ _)
  have hm4 : x₄ ≤ M := (le_max_right x₃ x₄).trans (le_max_right _ _)
  rcases max_choice (max x₁ x₂) (max x₃ x₄) with h12 | h34
  · rcases max_choice x₁ x₂ with h1 | h2
    · have hM : M = x₁ := by dsimp [M]; rw [h12, h1]
      rw [hM] at hm2 hm3 hm4 hmaxM
      exact add_apply_le_four_add_apply_ordered hf0 hmono hconc hx₁ hx₂ hx₃ hx₄ hx₅ hx₆
        hm2 hm3 hm4 hmaxM h₆₅ hsum
    · have hM : M = x₂ := by dsimp [M]; rw [h12, h2]
      rw [hM] at hm1 hm3 hm4 hmaxM
      have h := add_apply_le_four_add_apply_ordered hf0 hmono hconc hx₂ hx₁ hx₃ hx₄ hx₅ hx₆
        hm1 hm3 hm4 hmaxM h₆₅ (by linarith)
      linarith
  · rcases max_choice x₃ x₄ with h3 | h4
    · have hM : M = x₃ := by dsimp [M]; rw [h34, h3]
      rw [hM] at hm1 hm2 hm4 hmaxM
      have h := add_apply_le_four_add_apply_ordered hf0 hmono hconc hx₃ hx₁ hx₂ hx₄ hx₅ hx₆
        hm1 hm2 hm4 hmaxM h₆₅ (by linarith)
      linarith
    · have hM : M = x₄ := by dsimp [M]; rw [h34, h4]
      rw [hM] at hm1 hm2 hm3 hmaxM
      have h := add_apply_le_four_add_apply_ordered hf0 hmono hconc hx₄ hx₁ hx₂ hx₃ hx₅ hx₆
        hm1 hm2 hm3 hmaxM h₆₅ (by linarith)
      linarith

/-- Four-point extreme bound $\tau'(a) + \tau'(d) \le \tau'(b) + \tau'(c)$ for `τ ∈ S` and
`0 ≤ d ≤ c ≤ b ≤ a` with `a + d ≤ b + c`. -/
theorem IsConvexConcaveDeriv.derivWithin_add_derivWithin_le {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) {a b c d : ℝ}
    (hd : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (hsum : a + d ≤ b + c) :
    derivWithin τ (Set.Ici 0) a + derivWithin τ (Set.Ici 0) d ≤
      derivWithin τ (Set.Ici 0) b + derivWithin τ (Set.Ici 0) c := by
  let b' : ℝ := a + d - c
  have hb'_nn : 0 ≤ b' := by dsimp [b']; linarith
  have h4 := TauCeti.add_le_add_of_convexOn_of_add_eq hτ.concaveOn_derivWithin.neg
    (a := c) (b := b') (c := d) (d := a) hd (hd.trans (hdc.trans (hcb.trans hba)))
    hdc (hcb.trans hba) (by dsimp [b']; ring)
  simp only [Pi.neg_apply] at h4
  have hmono : derivWithin τ (Set.Ici 0) b' ≤ derivWithin τ (Set.Ici 0) b :=
    hτ.monotoneOn_derivWithin hb'_nn (hd.trans (hdc.trans hcb)) (by dsimp [b']; linarith)
  linarith

/-- First four-point merging bound
$\tau_{\sqrt{}}(a) - \tau_{\sqrt{}}(b) - \tau_{\sqrt{}}(c) + \tau_{\sqrt{}}(d) \le
2 \tau_{\sqrt{}}(\frac{1}{2}(a - b + d - c))$ for `τ ∈ S_0`, `0 ≤ b ≤ a`, and `0 ≤ c ≤ d`. -/
theorem IsZeroConvexConcaveDeriv.sqrtComp_four_sub_le_two_mul {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {a b c d : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) (hc : 0 ≤ c) (hcd : c ≤ d) :
    sqrtComp τ a - sqrtComp τ b - sqrtComp τ c + sqrtComp τ d ≤
      2 * sqrtComp τ ((a - b + d - c) / 2) := by
  have hs0 : 0 ≤ sqrtComp τ 0 := by rw [sqrtComp_zero, hτ.map_zero]
  have hab : sqrtComp τ a ≤ sqrtComp τ (a - b) + sqrtComp τ b := by
    simpa only [sub_add_cancel] using
      apply_add_le_of_concaveOn hτ.concaveOn_sqrtComp hs0 (sub_nonneg.mpr hba) hb
  have hdc : sqrtComp τ d ≤ sqrtComp τ (d - c) + sqrtComp τ c := by
    simpa only [sub_add_cancel] using
      apply_add_le_of_concaveOn hτ.concaveOn_sqrtComp hs0 (sub_nonneg.mpr hcd) hc
  have hmid : sqrtComp τ (a - b) + sqrtComp τ (d - c) ≤
      2 * sqrtComp τ ((a - b + d - c) / 2) := by
    have hc_mid := hτ.concaveOn_sqrtComp.2 (sub_nonneg.mpr hba) (sub_nonneg.mpr hcd)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc_mid
    have heq : 1 / 2 * (a - b) + 1 / 2 * (d - c) = (a - b + d - c) / 2 := by ring
    rw [heq] at hc_mid
    linarith
  linarith

/-- Second four-point merging bound
$\tau_{\sqrt{}}(a) - \tau_{\sqrt{}}(b) - \tau_{\sqrt{}}(c) + \tau_{\sqrt{}}(d) \le
\tau_{\sqrt{}}(a - b - c + d)$ for `τ ∈ S_0`, `0 ≤ d ≤ c ≤ b ≤ a`, and `b + c ≤ a + d`. -/
theorem IsZeroConvexConcaveDeriv.sqrtComp_four_sub_le {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {a b c d : ℝ}
    (hd : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (hsum : b + c ≤ a + d) :
    sqrtComp τ a - sqrtComp τ b - sqrtComp τ c + sqrtComp τ d ≤
      sqrtComp τ (a - b - c + d) := by
  let δ : ℝ := a - b
  let ε : ℝ := c - d
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hba
  have hε_nn : 0 ≤ ε := sub_nonneg.mpr hdc
  have hεδ : ε ≤ δ := by dsimp [ε, δ]; linarith
  have hb_nn : 0 ≤ b := hd.trans (hdc.trans hcb)
  have h1 := TauCeti.add_le_add_of_convexOn_of_add_eq hτ.concaveOn_sqrtComp.neg
    (a := b) (b := d + ε) (c := d) (d := b + ε)
    hd (add_nonneg hb_nn hε_nn) (hdc.trans hcb) (le_add_of_nonneg_right hε_nn) (by ring)
  have h2 := TauCeti.add_le_add_of_convexOn_of_add_eq hτ.concaveOn_sqrtComp.neg
    (a := δ) (b := b + ε) (c := ε) (d := b + δ)
    hε_nn (add_nonneg hb_nn hδ_nn) hεδ
    (by linarith) (by ring)
  simp only [Pi.neg_apply] at h1 h2
  have hdε : d + ε = c := by dsimp [ε]; ring
  have hbδ : b + δ = a := by dsimp [δ]; ring
  rw [hdε] at h1
  rw [hbδ] at h2
  have hs0 : 0 ≤ sqrtComp τ 0 := by rw [sqrtComp_zero, hτ.map_zero]
  have hsub : sqrtComp τ δ ≤ sqrtComp τ (δ - ε) + sqrtComp τ ε := by
    simpa only [sub_add_cancel] using
      apply_add_le_of_concaveOn hτ.concaveOn_sqrtComp hs0 (sub_nonneg.mpr hεδ) hε_nn
  have hδε_eq : δ - ε = a - b - c + d := by dsimp [δ, ε]; ring
  rw [hδε_eq] at hsub
  linarith

private lemma monotone_apply_abs_sub_of_nonneg {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {b : ℝ} (hb : 0 ≤ b) : Monotone (fun x ↦ τ |x| - τ |x - b|) := by
  let f : ℝ → ℝ := fun x ↦ τ |x| - τ |x - b|
  have hneg : ∀ {x y : ℝ}, x ≤ y → y ≤ 0 → f x ≤ f y := by
    intro x y hxy hy0
    dsimp only [f]
    rw [abs_of_nonpos (hxy.trans hy0), abs_of_nonpos hy0,
      abs_of_nonpos (by linarith : x - b ≤ 0), abs_of_nonpos (by linarith : y - b ≤ 0)]
    have h4 := TauCeti.add_le_add_of_convexOn_of_add_eq hτ.convexOn
      (a := -x) (b := -(y - b)) (c := -y) (d := -(x - b))
      (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
      (by linarith) (by linarith) (by ring)
    linarith
  have hmid : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ b → f x ≤ f y := by
    intro x y hx0 hxy hyb
    dsimp only [f]
    rw [abs_of_nonneg hx0, abs_of_nonneg (hx0.trans hxy),
      abs_of_nonpos (sub_nonpos.mpr (hxy.trans hyb)), abs_of_nonpos (sub_nonpos.mpr hyb),
      neg_sub, neg_sub]
    have h1 := hτ.monotoneOn hx0 (hx0.trans hxy) hxy
    have h2 := hτ.monotoneOn (sub_nonneg.mpr hyb) (sub_nonneg.mpr (hxy.trans hyb)) (by linarith)
    linarith
  have hpos : ∀ {x y : ℝ}, b ≤ x → x ≤ y → f x ≤ f y := by
    intro x y hbx hxy
    dsimp only [f]
    rw [abs_of_nonneg (hb.trans hbx), abs_of_nonneg (hb.trans (hbx.trans hxy)),
      abs_of_nonneg (sub_nonneg.mpr hbx), abs_of_nonneg (sub_nonneg.mpr (hbx.trans hxy))]
    have h4 := TauCeti.add_le_add_of_convexOn_of_add_eq hτ.convexOn
      (a := y - b) (b := x) (c := x - b) (d := y)
      (sub_nonneg.mpr hbx) (hb.trans (hbx.trans hxy))
      (by linarith) (by linarith) (by ring)
    linarith
  intro x y hxy
  let m₁ : ℝ := max x (min y 0)
  let m₂ : ℝ := max m₁ (min y b)
  have hs1 : f x ≤ f m₁ := by
    rcases le_or_gt (min y 0) x with h | h
    · rw [show m₁ = x from max_eq_left h]
    · exact hneg (le_max_left _ _) (max_le (h.le.trans (min_le_right y 0)) (min_le_right y 0))
  have hs2 : f m₁ ≤ f m₂ := by
    rcases le_or_gt (min y b) m₁ with h | h
    · rw [show m₂ = m₁ from max_eq_left h]
    · have hm₁0 : 0 ≤ m₁ := by
        dsimp [m₁]
        rcases le_total y 0 with hy0 | hy0
        · exfalso
          have h1 : min y 0 = y := min_eq_left hy0
          have h2 : min y b = y := min_eq_left (hy0.trans hb)
          dsimp [m₁] at h
          rw [h1, h2] at h
          linarith [le_max_right x y]
        · rw [min_eq_right hy0]
          exact le_max_right x 0
      exact hmid hm₁0 (le_max_left _ _)
        (max_le (h.le.trans (min_le_right y b)) (min_le_right y b))
  have hs3 : f m₂ ≤ f y := by
    rcases le_or_gt y b with hyb | hby
    · have hm₂_eq : m₂ = y := by
        dsimp [m₂, m₁]
        rw [min_eq_left hyb]
        exact max_eq_right (max_le hxy (min_le_left y 0))
      rw [hm₂_eq]
    · have hbm₂ : b ≤ m₂ := by
        dsimp [m₂]
        rw [min_eq_right hby.le]
        exact le_max_right m₁ b
      have hm₂y : m₂ ≤ y :=
        max_le (max_le hxy (min_le_left y 0)) (min_le_left y b)
      exact hpos hbm₂ hm₂y
  exact (hs1.trans hs2).trans hs3

private lemma apply_abs_merging_step {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {q c u v : ℝ} (hqc : c ≤ q) (hu : 0 ≤ u) (huv : u ≤ v)
    (havoid : ∀ t ∈ Set.Ioo u v, q + t ≠ 0 ∧ c - t ≠ 0) :
    τ |q + v| + τ |c - v| - 2 * τ ((q - c) / 2 + v) ≤
      τ |q + u| + τ |c - u| - 2 * τ ((q - c) / 2 + u) := by
  let G : ℝ → ℝ := fun t ↦ τ |q + t| + τ |c - t| - 2 * τ ((q - c) / 2 + t)
  have hcont_abs1 : ContinuousOn (fun t ↦ τ |q + t|) (Set.Icc u v) :=
    hτ.continuousOn.comp (continuous_const.add continuous_id).abs.continuousOn
      fun t _ ↦ abs_nonneg _
  have hcont_abs2 : ContinuousOn (fun t ↦ τ |c - t|) (Set.Icc u v) :=
    hτ.continuousOn.comp (continuous_const.sub continuous_id).abs.continuousOn
      fun t _ ↦ abs_nonneg _
  have hcont_mid : ContinuousOn (fun t ↦ τ ((q - c) / 2 + t)) (Set.Icc u v) :=
    hτ.continuousOn.comp (continuousOn_const.add continuousOn_id)
      fun t (ht : t ∈ Set.Icc u v) ↦ show (q - c) / 2 + t ∈ Set.Ici 0 from
        add_nonneg (div_nonneg (sub_nonneg.mpr hqc) zero_le_two) (hu.trans ht.1)
  have hG_cont : ContinuousOn G (Set.Icc u v) :=
    (hcont_abs1.add hcont_abs2).sub (continuousOn_const.mul hcont_mid)
  let G' : ℝ → ℝ := fun t ↦
    (if 0 < q + t then derivWithin τ (Set.Ici 0) (q + t)
      else -derivWithin τ (Set.Ici 0) (-(q + t))) +
    (if 0 < c - t then -derivWithin τ (Set.Ici 0) (c - t)
      else derivWithin τ (Set.Ici 0) (t - c)) -
    2 * derivWithin τ (Set.Ici 0) ((q - c) / 2 + t)
  have hanti : AntitoneOn G (Set.Icc u v) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u v) hG_cont (f' := G') ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨hqt_ne, hct_ne⟩ := havoid t ht
      have ht_pos : 0 < t := lt_of_le_of_lt hu ht.1
      have hmid_pos : 0 < (q - c) / 2 + t := by linarith
      have hd1 : HasDerivAt (fun s ↦ τ |q + s|)
          (if 0 < q + t then derivWithin τ (Set.Ici 0) (q + t)
            else -derivWithin τ (Set.Ici 0) (-(q + t))) t := by
        rcases lt_or_gt_of_ne hqt_ne.symm with hpos | hneg
        · simp only [hpos, ↓reduceIte, hτ.derivWithin_eq_deriv hpos]
          have hlin : HasDerivAt (fun s ↦ q + s) 1 t := by
            simpa only [id_eq, zero_add] using (hasDerivAt_id t).const_add q
          have hc := ((hτ.differentiableAt hpos).hasDerivAt.comp t hlin).congr_deriv (mul_one _)
          refine hc.congr_of_eventuallyEq ?_
          have hcont_lin : Continuous fun s : ℝ ↦ q + s := continuous_const.add continuous_id
          filter_upwards [(hcont_lin.tendsto t).eventually (Ioi_mem_nhds hpos)] with s hs
          simp only [Function.comp_def, abs_of_pos hs]
        · simp only [not_lt.mpr hneg.le, ↓reduceIte]
          have hn_pos : 0 < -(q + t) := neg_pos.mpr hneg
          rw [hτ.derivWithin_eq_deriv hn_pos]
          have hlin : HasDerivAt (fun s ↦ -(q + s)) (-1) t := by
            simpa only [Pi.neg_def, id_eq] using ((hasDerivAt_id t).const_add q).neg
          have hc := ((hτ.differentiableAt hn_pos).hasDerivAt.comp t hlin).congr_deriv
            (mul_neg_one _)
          refine hc.congr_of_eventuallyEq ?_
          have hcont_lin : Continuous fun s : ℝ ↦ q + s := continuous_const.add continuous_id
          filter_upwards [(hcont_lin.tendsto t).eventually (Iio_mem_nhds hneg)] with s hs
          simp only [Function.comp_def, abs_of_neg hs]
      have hd2 : HasDerivAt (fun s ↦ τ |c - s|)
          (if 0 < c - t then -derivWithin τ (Set.Ici 0) (c - t)
            else derivWithin τ (Set.Ici 0) (t - c)) t := by
        rcases lt_or_gt_of_ne hct_ne.symm with hpos | hneg
        · simp only [hpos, ↓reduceIte, hτ.derivWithin_eq_deriv hpos]
          have hlin : HasDerivAt (fun s ↦ c - s) (-1) t := by
            simpa only [Pi.sub_def, id_eq, zero_sub] using
              (hasDerivAt_const t c).sub (hasDerivAt_id t)
          have hc := ((hτ.differentiableAt hpos).hasDerivAt.comp t hlin).congr_deriv
            (mul_neg_one _)
          refine hc.congr_of_eventuallyEq ?_
          have hcont_lin : Continuous fun s : ℝ ↦ c - s := continuous_const.sub continuous_id
          filter_upwards [(hcont_lin.tendsto t).eventually (Ioi_mem_nhds hpos)] with s hs
          simp only [Function.comp_def, abs_of_pos hs]
        · simp only [not_lt.mpr hneg.le, ↓reduceIte]
          have hn_pos : 0 < t - c := by linarith
          rw [hτ.derivWithin_eq_deriv hn_pos]
          have hlin : HasDerivAt (fun s ↦ s - c) 1 t := by
            simpa only [id_eq, sub_zero] using (hasDerivAt_id t).sub_const c
          have hc := ((hτ.differentiableAt hn_pos).hasDerivAt.comp t hlin).congr_deriv (mul_one _)
          refine hc.congr_of_eventuallyEq ?_
          have hcont_lin : Continuous fun s : ℝ ↦ c - s := continuous_const.sub continuous_id
          filter_upwards [(hcont_lin.tendsto t).eventually (Iio_mem_nhds hneg)] with s hs
          simp only [Function.comp_def, abs_of_neg hs, neg_sub]
      have hd3 : HasDerivAt (fun s ↦ 2 * τ ((q - c) / 2 + s))
          (2 * derivWithin τ (Set.Ici 0) ((q - c) / 2 + t)) t := by
        rw [hτ.derivWithin_eq_deriv hmid_pos]
        have hlin : HasDerivAt (fun s ↦ (q - c) / 2 + s) 1 t := by
          simpa only [id_eq, zero_add] using (hasDerivAt_id t).const_add ((q - c) / 2)
        have hc := ((hτ.differentiableAt hmid_pos).hasDerivAt.comp t hlin).congr_deriv (mul_one _)
        exact hc.const_mul 2
      exact ((hd1.add hd2).sub hd3).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨hqt_ne, hct_ne⟩ := havoid t ht
      have ht_pos : 0 < t := lt_of_le_of_lt hu ht.1
      dsimp only [G']
      by_cases hqt : 0 < q + t <;> by_cases hct : 0 < c - t
      · simp only [hqt, hct, ↓reduceIte]
        have hsub := hτ.derivWithin_add_le_add_derivWithin hct.le
          (show 0 ≤ 2 * ((q - c) / 2 + t) by linarith)
        have heq1 : c - t + 2 * ((q - c) / 2 + t) = q + t := by ring
        rw [heq1] at hsub
        have hmul := hτ.derivWithin_mul_le_mul_derivWithin_of_one_le (by norm_num : (1 : ℝ) ≤ 2)
          (show 0 ≤ (q - c) / 2 + t by linarith)
        linarith
      · simp only [hqt, hct, ↓reduceIte]
        have htc_nn : 0 ≤ t - c := by linarith
        have hmid := hτ.add_derivWithin_le_two_mul_derivWithin_midpoint hqt.le htc_nn
        have heq1 : (q + t + (t - c)) / 2 = (q - c) / 2 + t := by ring
        rw [heq1] at hmid
        linarith
      · simp only [hqt, hct, ↓reduceIte]
        have h1 := hτ.derivWithin_nonneg (show 0 ≤ -(q + t) by linarith)
        have h2 := hτ.derivWithin_nonneg hct.le
        have h3 := hτ.derivWithin_nonneg (show 0 ≤ (q - c) / 2 + t by linarith)
        linarith
      · simp only [hqt, hct, ↓reduceIte]
        have hq_nn : 0 ≤ -(q + t) := by linarith
        have hsub := hτ.derivWithin_add_le_add_derivWithin hq_nn
          (show 0 ≤ 2 * ((q - c) / 2 + t) by linarith)
        have heq1 : -(q + t) + 2 * ((q - c) / 2 + t) = t - c := by ring
        rw [heq1] at hsub
        have hmul := hτ.derivWithin_mul_le_mul_derivWithin_of_one_le (by norm_num : (1 : ℝ) ≤ 2)
          (show 0 ≤ (q - c) / 2 + t by linarith)
        linarith
  exact hanti ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv

/-- Simple merging inequality: for `τ ∈ S_0`, `0 ≤ b`, and `a, c : ℝ`,
`τ |a| - τ |c| - τ |a - b| + τ |c - b| ≤
  if c < a then 2 * (τ ((a - c + b) / 2) - τ (|a - c - b| / 2)) else 0`. -/
theorem IsZeroConvexConcaveDeriv.apply_abs_four_sub_le {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {b : ℝ} (hb : 0 ≤ b) (a c : ℝ) :
    τ |a| - τ |c| - τ |a - b| + τ |c - b| ≤
      if c < a then 2 * (τ ((a - c + b) / 2) - τ (|a - c - b| / 2)) else 0 := by
  by_cases hca : c < a
  · simp only [hca, ↓reduceIte]
    wlog hbac : b ≤ a - c generalizing a c b
    · have hac_pos : 0 ≤ a - c := (sub_pos.mpr hca).le
      have hb_pos : a - b < a := by linarith [not_le.mp hbac]
      have hrec := this hac_pos a (a - b) hb_pos (by linarith [not_le.mp hbac])
      have h1 : a - (a - c) = c := by ring
      have h2 : |(a - b) - (a - c)| = |c - b| := by
        rw [show (a - b) - (a - c) = c - b by ring]
      have h3 : (a - (a - b) + (a - c)) / 2 = (a - c + b) / 2 := by ring
      have h4 : |a - (a - b) - (a - c)| = |a - c - b| := by
        rw [show a - (a - b) - (a - c) = -(a - c - b) by ring, abs_neg]
      rw [h1, h2, h3, h4] at hrec
      linarith
    let q : ℝ := a - b
    have hqc : c ≤ q := by dsimp [q]; linarith
    let r₁ : ℝ := min (-q) c
    let r₂ : ℝ := max (-q) c
    let p₁ : ℝ := min (max 0 r₁) b
    let p₂ : ℝ := min (max 0 r₂) b
    have hp₁_nn : 0 ≤ p₁ := le_min (le_max_left 0 r₁) hb
    have hp₁₂ : p₁ ≤ p₂ :=
      min_le_min_right b (max_le_max_left 0 (min_le_max (a := -q) (b := c)))
    have hp₂b : p₂ ≤ b := min_le_right _ _
    have hav1 : ∀ t ∈ Set.Ioo 0 p₁, q + t ≠ 0 ∧ c - t ≠ 0 := by
      intro t ht
      have htr₁ : t < r₁ := by
        have hlt : t < max 0 r₁ := ht.2.trans_le (min_le_left _ _)
        rcases max_choice 0 r₁ with h0 | hr
        · linarith [ht.1]
        · linarith
      have ht_lt_nq : t < -q := htr₁.trans_le (min_le_left _ _)
      have ht_lt_c : t < c := htr₁.trans_le (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hav2 : ∀ t ∈ Set.Ioo p₁ p₂, q + t ≠ 0 ∧ c - t ≠ 0 := by
      intro t ht
      have hgt : r₁ < t := by
        have hp₁_lt_b : p₁ < b := ht.1.trans (ht.2.trans_le hp₂b)
        have hp₁_eq : p₁ = max 0 r₁ := by
          rcases min_choice (max 0 r₁) b with h | h
          · exact h
          · exfalso; dsimp [p₁] at hp₁_lt_b; linarith
        exact (le_max_right 0 r₁).trans_lt (hp₁_eq ▸ ht.1)
      have hlt : t < r₂ := by
        have hlt_max : t < max 0 r₂ := ht.2.trans_le (min_le_left _ _)
        rcases max_choice 0 r₂ with h0 | hr
        · linarith [hp₁_nn, ht.1]
        · linarith
      rcases le_total (-q) c with hnq | hcn
      · have hr₁_eq : r₁ = -q := min_eq_left hnq
        have hr₂_eq : r₂ = c := max_eq_right hnq
        exact ⟨by linarith, by linarith⟩
      · have hr₁_eq : r₁ = c := min_eq_right hcn
        have hr₂_eq : r₂ = -q := max_eq_left hcn
        exact ⟨by linarith, by linarith⟩
    have hav3 : ∀ t ∈ Set.Ioo p₂ b, q + t ≠ 0 ∧ c - t ≠ 0 := by
      intro t ht
      have hgt : r₂ < t := by
        have hp₂_lt_b : p₂ < b := ht.1.trans ht.2
        have hp₂_eq : p₂ = max 0 r₂ := by
          rcases min_choice (max 0 r₂) b with h | h
          · exact h
          · exfalso; dsimp [p₂] at hp₂_lt_b; linarith
        exact (le_max_right 0 r₂).trans_lt (hp₂_eq ▸ ht.1)
      have hnq_lt : -q < t := (le_max_left (-q) c).trans_lt hgt
      have hc_lt : c < t := (le_max_right (-q) c).trans_lt hgt
      exact ⟨by linarith, by linarith⟩
    have hs1 := apply_abs_merging_step hτ.isConvexConcaveDeriv hqc le_rfl hp₁_nn hav1
    have hs2 := apply_abs_merging_step hτ.isConvexConcaveDeriv hqc hp₁_nn hp₁₂ hav2
    have hs3 := apply_abs_merging_step hτ.isConvexConcaveDeriv hqc
      (hp₁_nn.trans hp₁₂) hp₂b hav3
    have hG_le : τ |q + b| + τ |c - b| - 2 * τ ((q - c) / 2 + b) ≤
        τ |q + 0| + τ |c - 0| - 2 * τ ((q - c) / 2 + 0) :=
      hs3.trans (hs2.trans hs1)
    have hqb : q + b = a := by dsimp [q]; ring
    have hmid1 : (q - c) / 2 + b = (a - c + b) / 2 := by dsimp [q]; ring
    have hmid2 : (q - c) / 2 = |a - c - b| / 2 := by
      rw [abs_of_nonneg (by linarith : 0 ≤ a - c - b)]
      dsimp [q]; ring
    simp only [add_zero, sub_zero] at hG_le
    rw [hqb, hmid1, hmid2] at hG_le
    linarith
  · simp only [hca, ↓reduceIte]
    have hac : a ≤ c := not_lt.mp hca
    have hmono := monotone_apply_abs_sub_of_nonneg hτ.isConvexConcaveDeriv hb hac
    dsimp only at hmono
    linarith

/-! ### Concrete benchmark examples -/

/-- The identity function $\tau_1(x) = x$ belongs to $\mathcal{S}_0^\infty$. -/
theorem isZeroSmoothConvexConcaveDeriv_id :
    IsZeroSmoothConvexConcaveDeriv ⊤ (fun x : ℝ ↦ x) := by
  rw [isZeroSmoothConvexConcaveDeriv_iff, isZeroConvexConcaveDeriv_iff, isConvexConcaveDeriv_iff]
  refine ⟨⟨⟨monotoneOn_id, convexOn_id (convex_Ici 0), differentiableOn_id, ?_⟩, rfl⟩,
    contDiffOn_id⟩
  simpa only [deriv_id''] using concaveOn_const (1 : ℝ) (convex_Ioi 0)

/-- The squaring function $\tau_2(x) = x^2$ belongs to $\mathcal{S}_0^\infty$. -/
theorem isZeroSmoothConvexConcaveDeriv_sq :
    IsZeroSmoothConvexConcaveDeriv ⊤ (fun x : ℝ ↦ x ^ 2) := by
  rw [isZeroSmoothConvexConcaveDeriv_iff, isZeroConvexConcaveDeriv_iff, isConvexConcaveDeriv_iff]
  refine ⟨⟨⟨?_, convexOn_pow 2, (differentiable_pow 2).differentiableOn, ?_⟩, by norm_num⟩,
    contDiffOn_id.pow 2⟩
  · intro x hx y _ hxy
    exact pow_le_pow_left₀ hx hxy 2
  · have hconc : ConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ (2 : ℝ) * x) :=
      (concaveOn_id (convex_Ioi 0)).smul zero_le_two
    refine hconc.congr fun x _ ↦ ?_
    exact (((hasDerivAt_pow 2 x).congr_deriv (by ring)).deriv).symm

/-- For every $\alpha \in [1, 2]$, the power function $\tau_\alpha(x) = x^\alpha$ belongs to
$\mathcal{S}_0$. -/
theorem isZeroConvexConcaveDeriv_rpow {α : ℝ} (hα : α ∈ Set.Icc 1 2) :
    IsZeroConvexConcaveDeriv (fun x : ℝ ↦ x ^ α) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα.1
  rw [isZeroConvexConcaveDeriv_iff, isConvexConcaveDeriv_iff]
  refine ⟨⟨?_, convexOn_rpow hα.1, ?_, ?_⟩, Real.zero_rpow hα_pos.ne'⟩
  · intro x hx y _ hxy
    exact Real.rpow_le_rpow hx hxy hα_pos.le
  · intro x (hx : 0 < x)
    exact (Real.differentiableAt_rpow_const_of_ne α hx.ne').differentiableWithinAt
  · have hconc : ConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ α * x ^ (α - 1)) :=
      ((Real.concaveOn_rpow (sub_nonneg.mpr hα.1) (by linarith [hα.2])).subset
        Ioi_subset_Ici_self (convex_Ioi 0)).smul hα_pos.le
    refine hconc.congr fun x (hx : 0 < x) ↦ ?_
    exact (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')).deriv.symm

/-- For every $\alpha \in [1, 2]$ and $\varepsilon > 0$, the shifted power function
$x \mapsto (x + \varepsilon)^\alpha - \varepsilon^\alpha$ belongs to $\mathcal{S}_0^\infty$. -/
theorem isZeroSmoothConvexConcaveDeriv_shiftedRpow {α ε : ℝ}
    (hα : α ∈ Set.Icc 1 2) (hε : 0 < ε) :
    IsZeroSmoothConvexConcaveDeriv ⊤ (fun x : ℝ ↦ (x + ε) ^ α - ε ^ α) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα.1
  have hhd : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun z : ℝ ↦ (z + ε) ^ α - ε ^ α) (α * (x + ε) ^ (α - 1)) x := by
    intro x hx
    have hxε : 0 < x + ε := by linarith
    have h1 : HasDerivAt (fun z : ℝ ↦ z + ε) 1 x := by
      simpa only [id_eq, add_zero] using (hasDerivAt_id x).add_const ε
    have h2 := (Real.hasDerivAt_rpow_const (x := x + ε) (p := α) (Or.inl hxε.ne')).comp x h1
    simpa only [Function.comp_def, mul_one] using h2.sub_const (ε ^ α)
  have hmono : MonotoneOn (fun x : ℝ ↦ (x + ε) ^ α - ε ^ α) (Set.Ici 0) := by
    intro x (hx : 0 ≤ x) y _ hxy
    have hle := Real.rpow_le_rpow (by linarith : 0 ≤ x + ε) (by linarith : x + ε ≤ y + ε)
      hα_pos.le
    linarith
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ (x + ε) ^ α - ε ^ α) := by
    have haff : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ (x + ε) ^ α) := by
      refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩
      dsimp only
      have heq : a • x + b • y + ε = a • (x + ε) + b • (y + ε) := by
        simp only [smul_eq_mul]; linear_combination ε * hab.symm
      rw [heq]
      exact (convexOn_rpow hα.1).2 (by change 0 ≤ x + ε; linarith)
        (by change 0 ≤ y + ε; linarith) ha hb hab
    exact (haff.add_const (-(ε ^ α))).congr fun x _ ↦ (sub_eq_add_neg _ _).symm
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ (x + ε) ^ α - ε ^ α) (Set.Ioi 0) :=
    fun x (hx : 0 < x) ↦ (hhd x hx.le).differentiableAt.differentiableWithinAt
  have hconc : ConcaveOn ℝ (Set.Ioi 0) (deriv (fun x : ℝ ↦ (x + ε) ^ α - ε ^ α)) := by
    have hc_base : ConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ (x + ε) ^ (α - 1)) := by
      refine ⟨convex_Ioi 0, fun x (hx : 0 < x) y (hy : 0 < y) a b ha hb hab ↦ ?_⟩
      dsimp only
      have heq : a • x + b • y + ε = a • (x + ε) + b • (y + ε) := by
        simp only [smul_eq_mul]; linear_combination ε * hab.symm
      rw [heq]
      exact (Real.concaveOn_rpow (sub_nonneg.mpr hα.1) (by linarith [hα.2])).2
        (by change 0 ≤ x + ε; linarith) (by change 0 ≤ y + ε; linarith) ha hb hab
    exact (hc_base.smul hα_pos.le).congr fun x (hx : 0 < x) ↦ ((hhd x hx.le).deriv).symm
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (x + ε) ^ α - ε ^ α) (Set.Ici 0) := by
    refine ContDiffOn.sub ?_ contDiffOn_const
    intro x (hx : 0 ≤ x)
    have hxε : x + ε ≠ 0 := by linarith
    have hca : ContDiffAt ℝ ⊤ (fun z : ℝ ↦ (z + ε) ^ α) x :=
      (Real.contDiffAt_rpow_const_of_ne hxε).comp x (contDiffAt_id.add contDiffAt_const)
    exact (hca.of_le le_top).contDiffWithinAt
  rw [isZeroSmoothConvexConcaveDeriv_iff, isZeroConvexConcaveDeriv_iff, isConvexConcaveDeriv_iff]
  exact ⟨⟨⟨hmono, hconv, hdiff, hconc⟩, by simp⟩, hsmooth⟩

/-- Huber loss $\tau_{\mathrm{H},\delta}(x) = \frac{1}{2} x^2$ for $x \le \delta$ and
$\delta (x - \frac{1}{2}\delta)$ for $x > \delta$. -/
noncomputable def huberLoss (δ x : ℝ) : ℝ :=
  if x ≤ δ then x ^ 2 / 2 else δ * (x - δ / 2)

theorem huberLoss_def (δ x : ℝ) :
    huberLoss δ x = if x ≤ δ then x ^ 2 / 2 else δ * (x - δ / 2) := by
  rfl

/-- Evaluation of `huberLoss δ x` in the quadratic regime `x ≤ δ`. -/
theorem huberLoss_of_le {δ x : ℝ} (h : x ≤ δ) : huberLoss δ x = x ^ 2 / 2 := by
  rw [huberLoss_def]
  simp only [h, ↓reduceIte]

/-- Evaluation of `huberLoss δ x` in the linear regime `δ < x`. -/
theorem huberLoss_of_gt {δ x : ℝ} (h : δ < x) : huberLoss δ x = δ * (x - δ / 2) := by
  rw [huberLoss_def]
  simp only [not_le.mpr h, ↓reduceIte]

/-- Evaluation of `huberLoss δ` at `0` for `0 ≤ δ`. -/
theorem huberLoss_zero {δ : ℝ} (hδ : 0 ≤ δ) : huberLoss δ 0 = 0 := by
  rw [huberLoss_of_le hδ]; norm_num

/-- On $[0, \infty)$, the paper's Huber loss $\tau_{\mathrm{H},\delta}(x)$ coincides with
$\delta$ times `VariationalAnalysis.huberLoss δ x`. -/
theorem huberLoss_eq_mul_variationalAnalysis_huberLoss {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    huberLoss δ x = δ * VariationalAnalysis.huberLoss δ x := by
  rw [huberLoss_def, VariationalAnalysis.huberLoss_def, abs_of_nonneg hx]
  split_ifs with h
  · field_simp [hδ.ne']
  · rfl

private lemma hasDerivAt_huberLoss {δ : ℝ} (x : ℝ) :
    HasDerivAt (huberLoss δ) (min x δ) x := by
  rcases lt_trichotomy x δ with hlt | rfl | hgt
  · rw [min_eq_left hlt.le]
    have hquad : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    refine hquad.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y (hy : y < δ)
    exact huberLoss_of_le hy.le
  · rw [min_self, hasDerivAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
      ⟨2 * ε, by positivity, fun y hy hy_ne ↦ ?_⟩)
    rw [slope_def_field, huberLoss_of_le le_rfl]
    rcases le_or_gt y x with hyx | hxy
    · rw [huberLoss_of_le hyx]
      have hne : y - x ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hy_ne)
      have halg : (y ^ 2 / 2 - x ^ 2 / 2) / (y - x) = (y + x) / 2 := by
        field_simp [hne]; ring
      rw [halg, Real.dist_eq]
      rw [Real.dist_eq] at hy
      rw [show (y + x) / 2 - x = (y - x) / 2 by ring, abs_div]
      norm_num
      linarith
    · rw [huberLoss_of_gt hxy]
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
      have halg : (x * (y - x / 2) - x ^ 2 / 2) / (y - x) = x := by
        field_simp [hne]; ring
      rw [halg, dist_self]
      exact hε
  · rw [min_eq_right hgt.le]
    have hlin : HasDerivAt (fun y : ℝ ↦ δ * (y - δ / 2)) δ x := by
      simpa only [id_eq, sub_zero, mul_one] using
        ((hasDerivAt_id x).sub_const (δ / 2)).const_mul δ
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y (hy : δ < y)
    exact huberLoss_of_gt hy

/-- For every $\delta > 0$, the Huber loss `huberLoss δ` belongs to $\mathcal{S}_0^1$. -/
theorem isZeroSmoothConvexConcaveDeriv_huberLoss {δ : ℝ} (hδ : 0 < δ) :
    IsZeroSmoothConvexConcaveDeriv 1 (huberLoss δ) := by
  have hdiff : Differentiable ℝ (huberLoss δ) := fun x ↦ (hasDerivAt_huberLoss x).differentiableAt
  have hderiv_eq : deriv (huberLoss δ) = fun x ↦ min x δ :=
    funext fun x ↦ (hasDerivAt_huberLoss x).deriv
  have hmono : Monotone (fun x : ℝ ↦ min x δ) := fun x y hxy ↦ min_le_min_right δ hxy
  have hconv_univ : ConvexOn ℝ Set.univ (huberLoss δ) :=
    Monotone.convexOn_univ_of_deriv hdiff (by rw [hderiv_eq]; exact hmono)
  have hmono_loss : MonotoneOn (huberLoss δ) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [hderiv_eq]
    exact le_min hx.le hδ.le
  have hconc_d : ConcaveOn ℝ (Set.Ioi 0) (deriv (huberLoss δ)) := by
    rw [hderiv_eq]
    refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, le_min_iff]
    refine ⟨?_, ?_⟩
    · nlinarith [min_le_left x δ, min_le_left y δ]
    · nlinarith [min_le_right x δ, min_le_right y δ]
  have hc1 : ContDiff ℝ 1 (huberLoss δ) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hdiff, by rw [hderiv_eq]; exact continuous_id.min continuous_const⟩
  rw [isZeroSmoothConvexConcaveDeriv_iff, isZeroConvexConcaveDeriv_iff, isConvexConcaveDeriv_iff]
  exact ⟨⟨⟨hmono_loss, hconv_univ.subset (subset_univ _) (convex_Ici 0),
    hdiff.differentiableOn, hconc_d⟩, huberLoss_zero hδ.le⟩, hc1.contDiffOn⟩

/-- For $\delta > 0$, the Huber loss `huberLoss δ` is not $C^2$ on `[0, ∞)` because its first
derivative `x ↦ min x δ` has a corner at `δ > 0`. -/
theorem not_contDiffOn_two_huberLoss {δ : ℝ} (hδ : 0 < δ) :
    ¬ ContDiffOn ℝ 2 (huberLoss δ) (Set.Ici 0) := by
  intro hc2
  have hdwa : DifferentiableWithinAt ℝ (derivWithin (huberLoss δ) (Set.Ici 0)) (Set.Ici 0) δ := by
    simpa only [iteratedDerivWithin_one] using
      hc2.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) (uniqueDiffOn_Ici 0)
        δ hδ.le
  have hda_min : DifferentiableAt ℝ (fun x : ℝ ↦ min x δ) δ := by
    refine (hdwa.differentiableAt (Ici_mem_nhds hδ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hδ] with x hx
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
    exact ((hasDerivAt_huberLoss x).deriv).symm
  have hleft : HasDerivWithinAt (fun x : ℝ ↦ min x δ) 1 (Set.Iio δ) δ :=
    (hasDerivWithinAt_id δ (Set.Iio δ)).congr
      (fun x (hx : x < δ) ↦ min_eq_left hx.le) (min_self δ)
  have hright : HasDerivWithinAt (fun x : ℝ ↦ min x δ) 0 (Set.Ioi δ) δ :=
    (hasDerivWithinAt_const δ (Set.Ioi δ) δ).congr
      (fun x (hx : δ < x) ↦ min_eq_right hx.le) (min_self δ)
  have htL : Tendsto (slope (fun x : ℝ ↦ min x δ) δ) (𝓝[<] δ)
      (𝓝 (deriv (fun x : ℝ ↦ min x δ) δ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hda_min.hasDerivAt).mono_left
      (nhdsWithin_mono δ fun x (hx : x < δ) ↦ hx.ne)
  have htL1 : Tendsto (slope (fun x : ℝ ↦ min x δ) δ) (𝓝[<] δ) (𝓝 1) := by
    have heq : Set.Iio δ \ {δ} = Set.Iio δ := Set.sdiff_singleton_eq_self (by simp)
    simpa only [hasDerivWithinAt_iff_tendsto_slope, heq] using hleft
  have htR : Tendsto (slope (fun x : ℝ ↦ min x δ) δ) (𝓝[>] δ)
      (𝓝 (deriv (fun x : ℝ ↦ min x δ) δ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hda_min.hasDerivAt).mono_left
      (nhdsWithin_mono δ fun x (hx : δ < x) ↦ hx.ne')
  have htR0 : Tendsto (slope (fun x : ℝ ↦ min x δ) δ) (𝓝[>] δ) (𝓝 0) := by
    have heq : Set.Ioi δ \ {δ} = Set.Ioi δ := Set.sdiff_singleton_eq_self (by simp)
    simpa only [hasDerivWithinAt_iff_tendsto_slope, heq] using hright
  have heq1 : deriv (fun x : ℝ ↦ min x δ) δ = 1 := tendsto_nhds_unique htL htL1
  have heq0 : deriv (fun x : ℝ ↦ min x δ) δ = 0 := tendsto_nhds_unique htR htR0
  linarith

/-- Pseudo-Huber loss
$\tau_{\mathrm{pH},\delta}(x) = \delta^2 (\sqrt{1 + x^2 / \delta^2} - 1)$. -/
noncomputable def pseudoHuberLoss (δ x : ℝ) : ℝ :=
  δ ^ 2 * (√(1 + x ^ 2 / δ ^ 2) - 1)

theorem pseudoHuberLoss_def (δ x : ℝ) :
    pseudoHuberLoss δ x = δ ^ 2 * (√(1 + x ^ 2 / δ ^ 2) - 1) := by
  rfl

@[simp, grind =]
theorem pseudoHuberLoss_apply (δ x : ℝ) :
    pseudoHuberLoss δ x = δ ^ 2 * (√(1 + x ^ 2 / δ ^ 2) - 1) := by
  rfl

/-- Evaluating `pseudoHuberLoss δ` at `0` gives `0`. -/
theorem pseudoHuberLoss_zero (δ : ℝ) : pseudoHuberLoss δ 0 = 0 := by simp

/-- For every $\delta > 0$, the Pseudo-Huber loss `pseudoHuberLoss δ` belongs to
$\mathcal{S}_0^\infty$. -/
theorem isZeroSmoothConvexConcaveDeriv_pseudoHuberLoss {δ : ℝ} (hδ : 0 < δ) :
    IsZeroSmoothConvexConcaveDeriv ⊤ (pseudoHuberLoss δ) := by
  have hrad_pos : ∀ x : ℝ, 0 < 1 + x ^ 2 / δ ^ 2 := fun x ↦ by positivity
  have hsmooth : ContDiff ℝ ⊤ (pseudoHuberLoss δ) := by
    rw [funext (pseudoHuberLoss_def δ)]
    exact contDiff_const.mul
      (((contDiff_const.add ((contDiff_id.pow 2).div_const (δ ^ 2))).sqrt
        fun x ↦ (hrad_pos x).ne').sub contDiff_const)
  have hhd1 : ∀ x : ℝ,
      HasDerivAt (pseudoHuberLoss δ) (x / √(1 + x ^ 2 / δ ^ 2)) x := by
    intro x
    set r : ℝ := √(1 + x ^ 2 / δ ^ 2) with hr_def
    have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr (hrad_pos x)).ne'
    have hinner : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2 / δ ^ 2) (2 * x / δ ^ 2) x := by
      simpa only [zero_add] using
        (((hasDerivAt_pow 2 x).div_const (δ ^ 2)).const_add 1).congr_deriv (by ring)
    have hrt := (hinner.sqrt (hrad_pos x).ne').sub_const 1
    have hmul : HasDerivAt (fun z : ℝ ↦ δ ^ 2 * (√(1 + z ^ 2 / δ ^ 2) - 1)) (x / r) x := by
      refine (hrt.const_mul (δ ^ 2)).congr_deriv ?_
      rw [← hr_def]
      field_simp [hδ.ne', hr_ne]
    rw [funext (pseudoHuberLoss_def δ)]
    exact hmul
  have hderiv1 : deriv (pseudoHuberLoss δ) = fun x : ℝ ↦ x / √(1 + x ^ 2 / δ ^ 2) :=
    funext fun x ↦ (hhd1 x).deriv
  have hhd2 : ∀ x : ℝ,
      HasDerivAt (fun z : ℝ ↦ z / √(1 + z ^ 2 / δ ^ 2))
        (1 / √(1 + x ^ 2 / δ ^ 2) ^ 3) x := by
    intro x
    set r : ℝ := √(1 + x ^ 2 / δ ^ 2) with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (hrad_pos x)
    have hinner : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2 / δ ^ 2) (2 * x / δ ^ 2) x := by
      simpa only [zero_add] using
        (((hasDerivAt_pow 2 x).div_const (δ ^ 2)).const_add 1).congr_deriv (by ring)
    have hrt : HasDerivAt (fun z : ℝ ↦ √(1 + z ^ 2 / δ ^ 2)) (x / (δ ^ 2 * r)) x := by
      refine (hinner.sqrt (hrad_pos x).ne').congr_deriv ?_
      rw [← hr_def]
      field_simp [hδ.ne', hr_pos.ne']
    have hquot : HasDerivAt (fun z : ℝ ↦ z / √(1 + z ^ 2 / δ ^ 2))
        ((1 * r - x * (x / (δ ^ 2 * r))) / r ^ 2) x :=
      (hasDerivAt_id x).div hrt hr_pos.ne'
    refine hquot.congr_deriv ?_
    have hsq : r ^ 2 = 1 + x ^ 2 / δ ^ 2 := Real.sq_sqrt (hrad_pos x).le
    field_simp [hδ.ne', hr_pos.ne']
    rw [hsq]
    field_simp [hδ.ne']
    ring
  have hdiff : Differentiable ℝ (pseudoHuberLoss δ) := fun x ↦ (hhd1 x).differentiableAt
  have hmono_d : Monotone (fun x : ℝ ↦ x / √(1 + x ^ 2 / δ ^ 2)) :=
    monotone_of_hasDerivAt_nonneg hhd2 fun x ↦ by
      have : 0 < √(1 + x ^ 2 / δ ^ 2) := Real.sqrt_pos.mpr (hrad_pos x)
      positivity
  have hconv : ConvexOn ℝ (Set.Ici 0) (pseudoHuberLoss δ) :=
    (Monotone.convexOn_univ_of_deriv hdiff (by rw [hderiv1]; exact hmono_d)).subset
      (subset_univ _) (convex_Ici 0)
  have hmono : MonotoneOn (pseudoHuberLoss δ) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [hderiv1]
    exact div_nonneg (le_of_lt hx) (Real.sqrt_nonneg _)
  have hconc_d : ConcaveOn ℝ (Set.Ioi 0) (deriv (pseudoHuberLoss δ)) := by
    rw [hderiv1]
    let g : ℝ → ℝ := fun x ↦ x / √(1 + x ^ 2 / δ ^ 2)
    have hg_diff : Differentiable ℝ g := fun x ↦ (hhd2 x).differentiableAt
    have hmono_neg_d : MonotoneOn (deriv (-g)) (interior (Set.Ioi 0)) := by
      rw [interior_Ioi]
      intro x (hx : 0 < x) y _ hxy
      rw [deriv.neg, deriv.neg, (hhd2 x).deriv, (hhd2 y).deriv]
      refine neg_le_neg (one_div_le_one_div_of_le ?_ ?_)
      · have : 0 < √(1 + x ^ 2 / δ ^ 2) := Real.sqrt_pos.mpr (hrad_pos x)
        positivity
      · refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) 3
        have hsq_le : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.le hxy 2
        have hdiv_le : x ^ 2 / δ ^ 2 ≤ y ^ 2 / δ ^ 2 :=
          div_le_div_of_nonneg_right hsq_le (by positivity)
        linarith
    have hconv_neg : ConvexOn ℝ (Set.Ioi 0) (-g) :=
      hmono_neg_d.convexOn_of_deriv (convex_Ioi 0) hg_diff.neg.continuous.continuousOn
        hg_diff.neg.differentiableOn
    exact neg_convexOn_iff.mp hconv_neg
  rw [isZeroSmoothConvexConcaveDeriv_iff, isZeroConvexConcaveDeriv_iff, isConvexConcaveDeriv_iff]
  exact ⟨⟨⟨hmono, hconv, hdiff.differentiableOn, hconc_d⟩, pseudoHuberLoss_zero δ⟩,
    (hsmooth.of_le le_top).contDiffOn⟩

end Papers.arxiv_2307_01361
