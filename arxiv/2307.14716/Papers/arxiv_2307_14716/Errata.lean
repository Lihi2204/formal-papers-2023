module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Moya, "Vertically invariant minimal
   surfaces in unimodular semidirect products", arXiv:2307.14716 (v1),
   https://arxiv.org/abs/2307.14716. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14716.Geometry
public import Papers.arxiv_2307_14716.Nil
public import Papers.arxiv_2307_14716.E2Minimal
public import Papers.arxiv_2307_14716.E2TypeII
public import Papers.arxiv_2307_14716.E2NonFlatMinimal
public import Papers.arxiv_2307_14716.ZeroGaussianCurvature

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Source Discrepancies and Sharp Repairs for `arXiv:2307.14716v1`

This module formalizes concrete counterexamples and sharp repairs for nine Case-1 discrepancies
in David Moya, *Vertically invariant minimal surfaces in unimodular semidirect products*
(`arXiv:2307.14716v1`), working purely under standard Lean axioms and canonical shared carriers:

1. **Section 5, `main.tex:430` (`(sistemanilbis)` at `a = 0`)**: the text claims that at `a = 0`
   system `(sistemanilbis)` yields `(sol2)` (`\theta = \pi / 2`). In fact `(sol2)` makes the
   denominator `1 - (y')^2 = 0` singular (and violates the cleared-denominator form), whereas every
   regular solution of `(sistemanilbis)` at `a = 0` has `y' = \sin\theta = 0` (`(sol1)` up to
   orientation), matching `(yt)` at `a = 0`.
2. **Section 5, `main.tex:493` (Remark 5(3))**: the first integral is `(1 + y^2)\tan^2\theta = a`
   rather than `(1 + y^2)\cot\theta = a`, so as `a \to +\infty` (for bounded `|y|`), `\theta \to
   \pi / 2` (`(sol2)`), while as `a \to 0^+`, `\theta \to 0` uniformly in `y` (`(sol1)` in
   Proposition 2).
3. **Section 6.2, `main.tex:584, 657` (Theorem 6, Part 6 & proof)**: self-intersections satisfy
   `t_1 + t_2 = 2 t_0` rather than `t_1 = \pm t_2` unless parameter-translated so `t_0 = 0`; and in
   the injectivity proof, `\xi = \langle \gamma, J\gamma'\rangle` (not `\langle \gamma,
   J\gamma \rangle = 0`) and `|\xi| \le |\gamma|` (not `|\gamma|` with
   `\langle \gamma, \gamma \rangle = 0`).
4. **Section 6.3, `main.tex:695` (continuous dependence at `c \to 1^+`)**: the text claims
   uniform `\varepsilon`-closeness of `\gamma_c` to `\gamma` for `c \to 1^+` over arbitrary
   intervals `I \subset \mathbb{R}`. In fact, uniform closeness fails on unbounded intervals such
   as `[0, \infty)` (repaired in `tendsto_nonFlatE2MinimalAngle_c_one` to compact intervals `[a,
   b]`).
5. **Section 7, `main.tex:749` (`(sistemagauss)`)**: the denominator of `K` in flat
   `\widetilde{E}(2)` is `(1 + (x\cos\theta + y\sin\theta)^2)^2`, missing an inner square in print.
6. **Section 7, `main.tex:796` (closed endpoints of maximal intervals `I_1, I_2`)**: the maximal
   intervals of definition of `(sistemagauss2)` for `a \ne 0` are the open intervals `(a / 4 -
   r_0^2 / a, \infty)` (`a > 0`) and `(-\infty, a / 4 - r_0^2 / a)` (`a < 0`), not the closed
   half-lines `I_1, I_2` printed in the source; at `t_* = a / 4 - r_0^2 / a`, `g(t_*) = 0` and
   `(y\cos\theta - x\sin\theta)\theta' = -1` cannot hold.
7. **Section 7, `main.tex:794, 819–820` (missing orientation sign `\varepsilon` in `(at)`)**:
   `(\alpha'(t))^2 = g(t)^2 / (4(a t + r_0^2)^2)` determines `\alpha'(t) = \varepsilon g(t) /
   (2|a t + r_0^2|)` with orientation sign `\varepsilon = \mathrm{sgn}(x_0\sin\theta_0 -
   y_0\cos\theta_0) \in \{-1, 1\}`, not always `+1`.
8. **Section 7, `main.tex:819–820` (initial angle `\arctan(y_0 / x_0)` in `(at)`)**: the formula
   uses `\arctan(y_0 / x_0)` for `\alpha(0)`, which fails for `x_0 \le 0` (`\pi`-shift for
   `x_0 < 0` and undefined `y_0 / 0` at `x_0 = 0`), repaired globally by `zeroGaussInitAngle`.
9. **Section 7, `main.tex:820` (`(at)` prefactor)**: the leading prefactor in the explicit
   antiderivative for `\alpha(t)` is `\mathrm{sgn}(a\tau + r_0^2) / a` rather than `1 / (2a)`.

## Main declarations

* `Papers.arxiv_2307_14716.isNilFirstIntegralSystem_zero_sol1`,
  `Papers.arxiv_2307_14716.nilFirstIntegralSystem_sol2_singular`,
  `Papers.arxiv_2307_14716.isNilFirstIntegralSystem_zero_characterization`,
  `Papers.arxiv_2307_14716.nilExplicitY_zero_const`.
* `Papers.arxiv_2307_14716.nil_large_a_limit_of_firstIntegral`,
  `Papers.arxiv_2307_14716.nil_small_a_limit_of_firstIntegral`.
* `Papers.arxiv_2307_14716.flatE2_typeII_selfIntersection_ne_neg`,
  `Papers.arxiv_2307_14716.flatE2_inner_self_rot90_vs_supportFunction`.
* `Papers.arxiv_2307_14716.nonFlatE2_c_one_unbounded_interval_erratum`.
* `Papers.arxiv_2307_14716.gaussianCurvature_e2Matrix_one_erratum`.
* `Papers.arxiv_2307_14716.printedZeroGaussClosedInterval`,
  `Papers.arxiv_2307_14716.printedZeroGaussClosedInterval_def`,
  `Papers.arxiv_2307_14716.printedZeroGaussClosedInterval_endpoint_erratum`,
  `Papers.arxiv_2307_14716.zeroGauss_closedInterval_erratum_pos`,
  `Papers.arxiv_2307_14716.zeroGauss_closedInterval_erratum_neg`.
* `Papers.arxiv_2307_14716.zeroGauss_missing_orientation_sign_erratum`,
  `Papers.arxiv_2307_14716.zeroGauss_initAngle_arctan_erratum`.
* `Papers.arxiv_2307_14716.printedZeroGaussAnglePrimitive`,
  `Papers.arxiv_2307_14716.hasDerivAt_printedZeroGaussAnglePrimitive`,
  `Papers.arxiv_2307_14716.printedZeroGaussAnglePrimitive_erratum_ne`.
-/

public section

open Filter Topology PaperLib Real
open scoped InnerProductSpace EuclideanSpace

noncomputable section

namespace Papers.arxiv_2307_14716

section Helpers

private lemma e2_stdBasis0_norm : ‖(WithLp.toLp 2 ![1, 0] : E2)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![1, 0] : E2)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : E2)]

private theorem eq_of_hasDerivAt_zero_on_preconnected {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hf : ∀ t ∈ s, HasDerivAt f 0 t) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : f t₁ = f t₂ := by
  have hconv : Convex ℝ s := hs.convex
  suffices hle : ∀ u v, u ∈ s → v ∈ s → u ≤ v → f u = f v by
    rcases le_total t₁ t₂ with h | h
    · exact hle t₁ t₂ ht₁ ht₂ h
    · exact (hle t₂ t₁ ht₂ ht₁ h).symm
  intro u v hu hv huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rfl
  · have hseg : Set.Icc u v ⊆ s := hconv.ordConnected.out hu hv
    have hcont : ContinuousOn f (Set.Icc u v) := fun z hz ↦
      (hf z (hseg hz)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo u v) := fun z hz ↦
      (hf z (hseg (Set.Ioo_subset_Icc_self hz))).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff
    have hc0 : deriv f c = 0 := (hf c (hseg (Set.Ioo_subset_Icc_self hc))).deriv
    rw [hc0, eq_comm, div_eq_zero_iff] at hslope
    rcases hslope with hsub | hden
    · linarith
    · exfalso; linarith

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have hcont : ContinuousOn Real.arctan (Set.Icc 0 x) :=
      fun z _ ↦ (Real.hasDerivAt_arctan z).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Real.arctan (Set.Ioo 0 x) :=
      fun z _ ↦ (Real.hasDerivAt_arctan z).differentiableAt.differentiableWithinAt
    obtain ⟨c, _, hsl⟩ := exists_deriv_eq_slope Real.arctan hpos hcont hdiff
    rw [Real.deriv_arctan, Real.arctan_zero, sub_zero, sub_zero, eq_comm] at hsl
    have hdiv := (div_eq_iff hpos.ne').mp hsl
    have hle : 1 / (1 + c ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [sq_nonneg c]
    nlinarith

end Helpers

/-! ### 1. Section 5, `main.tex:430`: System `(sistemanilbis)` at `a = 0` -/

section NilSystemAtZero

/-- `(sol1)` satisfies `(sistemanilbis)` at `a = 0` with non-vanishing denominator
`1 - (y')^2 = 1 ≠ 0` (`main.tex:430`). -/
theorem isNilFirstIntegralSystem_zero_sol1 (x₀ y₀ : ℝ) :
    IsNilFirstIntegralSystem 0 (fun t ↦ t + x₀) (fun _ ↦ y₀) (fun _ ↦ 0) Set.univ ∧
      1 - Real.sin (0 : ℝ) ^ 2 ≠ 0 ∧
      (1 + y₀ ^ 2) * Real.sin (0 : ℝ) ^ 2 = 0 * (1 - Real.sin (0 : ℝ) ^ 2) := by
  rw [isNilFirstIntegralSystem_iff]
  refine ⟨fun t _ ↦ ⟨?_, ?_, ?_⟩, by norm_num, by norm_num⟩
  · simpa using (hasDerivAt_id t).add_const x₀
  · simpa using hasDerivAt_const t y₀
  · norm_num

/-- `(sol2)` (`\theta = \pi / 2`, `y(t) = t + y₀`) is singular for `(sistemanilbis)` at `a = 0`:
the denominator `1 - \sin^2(\pi / 2)` vanishes identically, and the cleared-denominator equation
`(1 + y^2)\sin^2\theta = 0 \cdot (1 - \sin^2\theta)` fails everywhere (`main.tex:430`). -/
theorem nilFirstIntegralSystem_sol2_singular (y₀ t : ℝ) :
    1 - Real.sin (Real.pi / 2) ^ 2 = 0 ∧
      1 ≤ (1 + (t + y₀) ^ 2) * Real.sin (Real.pi / 2) ^ 2 ∧
      (1 + (t + y₀) ^ 2) * Real.sin (Real.pi / 2) ^ 2 ≠ 0 * (1 - Real.sin (Real.pi / 2) ^ 2) := by
  have h1 : 1 ≤ 1 + (t + y₀) ^ 2 := by linarith [sq_nonneg (t + y₀)]
  simp only [Real.sin_pi_div_two, one_pow, sub_self, mul_one, mul_zero]
  exact ⟨trivial, h1, by linarith⟩

/-- Every regular solution (`1 - \sin^2\theta \ne 0`) of `(sistemanilbis)` at `a = 0` on a
preconnected set `s` has `\sin\theta = 0` and constant `y` (`(sol1)` up to orientation), never
`(sol2)` (`main.tex:430`). -/
theorem isNilFirstIntegralSystem_zero_characterization {x y θ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hsys : IsNilFirstIntegralSystem 0 x y θ s)
    (hreg : ∀ t ∈ s, 1 - Real.sin (θ t) ^ 2 ≠ 0) :
    ∀ t ∈ s, Real.sin (θ t) = 0 ∧ HasDerivAt y 0 t ∧ y t = y t₀ ∧
      (Real.cos (θ t) = 1 ∨ Real.cos (θ t) = -1) := by
  have hsys' := (isNilFirstIntegralSystem_iff 0 x y θ s).mp hsys
  have hsin_zero : ∀ t ∈ s, Real.sin (θ t) = 0 := fun t ht ↦ by
    have heq := (hsys' t ht).2.2
    rw [div_eq_zero_iff] at heq
    have hmul : (1 + y t ^ 2) * Real.sin (θ t) ^ 2 = 0 := heq.resolve_right (hreg t ht)
    have hy_pos : (0 : ℝ) < 1 + y t ^ 2 := by positivity
    have hsq : Real.sin (θ t) ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_left hy_pos.ne'
    exact sq_eq_zero_iff.mp hsq
  have hy_deriv : ∀ t ∈ s, HasDerivAt y 0 t := fun t ht ↦ by
    have h := (hsys' t ht).2.1
    rwa [hsin_zero t ht] at h
  intro t ht
  refine ⟨hsin_zero t ht, hy_deriv t ht,
    eq_of_hasDerivAt_zero_on_preconnected hs hy_deriv ht ht₀, ?_⟩
  have hcs := Real.cos_sq_add_sin_sq (θ t)
  rw [hsin_zero t ht, zero_pow two_ne_zero, add_zero] at hcs
  exact sq_eq_one_iff.mp hcs

/-- Evaluating the explicit formula `(yt)` (`main.tex:428`) at `a = 0` yields the constant
function `y(t) = f_0^{-1}(c_1)` (`(sol1)`), not `(sol2)`. -/
theorem nilExplicitY_zero_const (c₁ t : ℝ) :
    nilExplicitY 0 c₁ t = nilDiffInv 0 c₁ := by
  simp [nilExplicitY_def]

end NilSystemAtZero

/-! ### 2. Section 5, `main.tex:493`: Remark 5(3) Asymptotics -/

section NilRemark5Asymptotics

/-- General `y`-bounded asymptotics for Remark 5(3) (`main.tex:493`): along any family satisfying
`(1 + y(a)^2) \tan^2\theta(a) = a` with `\theta(a) \in (0, \pi / 2)` and `|y(a)| \le M` for large
`a`, `\theta(a) \to \pi / 2` (`(sol2)`) with explicit rate `\sqrt{(1 + M^2) / a}` (and hence does
not tend to `0` (`(sol1)` in Proposition 2)). -/
theorem nil_large_a_limit_of_firstIntegral {M : ℝ} (y θ : ℝ → ℝ)
    (hev : ∀ᶠ a in atTop, θ a ∈ Set.Ioo 0 (Real.pi / 2) ∧ |y a| ≤ M ∧
      (1 + y a ^ 2) * Real.tan (θ a) ^ 2 = a) :
    (∀ᶠ a in atTop, 0 < Real.pi / 2 - θ a ∧
        Real.pi / 2 - θ a ≤ Real.sqrt ((1 + M ^ 2) / a)) ∧
      Tendsto θ atTop (𝓝 (Real.pi / 2)) ∧ ¬Tendsto θ atTop (𝓝 0) := by
  have hbound : ∀ᶠ a in atTop, 0 < Real.pi / 2 - θ a ∧
      Real.pi / 2 - θ a ≤ Real.sqrt ((1 + M ^ 2) / a) := by
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with a ⟨hθ, hyM, hint⟩ ha
    have htan_inv := inv_tan_le_sqrt_of_firstIntegral ha hθ hyM hint
    have hsub_pos : 0 < Real.pi / 2 - θ a := sub_pos.mpr hθ.2
    have htan_sub : Real.tan (Real.pi / 2 - θ a) = (Real.tan (θ a))⁻¹ :=
      Real.tan_pi_div_two_sub (θ a)
    have hmem_l : -(Real.pi / 2) < Real.pi / 2 - θ a := by linarith [hθ.2, Real.pi_pos]
    have hmem_r : Real.pi / 2 - θ a < Real.pi / 2 := by linarith [hθ.1]
    have harctan : Real.pi / 2 - θ a = Real.arctan (Real.tan (θ a))⁻¹ := by
      rw [← htan_sub, Real.arctan_tan hmem_l hmem_r]
    refine ⟨hsub_pos, ?_⟩
    rw [harctan]
    exact (arctan_le_self_of_nonneg htan_inv.1.le).trans htan_inv.2
  have hsqrt_zero : Tendsto (fun a : ℝ ↦ Real.sqrt ((1 + M ^ 2) / a)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun a : ℝ ↦ (1 + M ^ 2) / a) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv
  have hdiff_zero : Tendsto (fun a : ℝ ↦ Real.pi / 2 - θ a) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_zero
      (hbound.mono fun _ h ↦ h.1.le) (hbound.mono fun _ h ↦ h.2)
  have hθ_tend : Tendsto θ atTop (𝓝 (Real.pi / 2)) := by
    have h := tendsto_const_nhds (x := Real.pi / 2) |>.sub hdiff_zero
    simpa [sub_zero] using h
  refine ⟨hbound, hθ_tend, fun h0 ↦ ?_⟩
  have heq := tendsto_nhds_unique hθ_tend h0
  linarith [Real.pi_pos]

/-- Small-`a` uniform convergence for Remark 5(3): along any family satisfying
`(1 + y(a)^2)\tan^2\theta(a) = a` with `\theta(a) \in (0, \pi / 2)` as `a \to 0^+`, `0 < \theta(a)
\le \sqrt{a}` uniformly in `y : \mathbb{R} \to \mathbb{R}`, so `\theta(a) \to 0` (`(sol1)` in
Proposition 2). -/
theorem nil_small_a_limit_of_firstIntegral (y θ : ℝ → ℝ)
    (hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), θ a ∈ Set.Ioo 0 (Real.pi / 2) ∧
      (1 + y a ^ 2) * Real.tan (θ a) ^ 2 = a) :
    (∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < θ a ∧ θ a ≤ Real.sqrt a) ∧
      Tendsto θ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbound : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < θ a ∧ θ a ≤ Real.sqrt a := by
    filter_upwards [hev] with a ⟨hθ, hint⟩
    have htan := tan_le_sqrt_of_firstIntegral hθ hint
    have harctan : θ a = Real.arctan (Real.tan (θ a)) :=
      (Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) hθ.2).symm
    refine ⟨hθ.1, ?_⟩
    rw [harctan]
    exact (arctan_le_self_of_nonneg htan.1.le).trans htan.2
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ⟨hbound, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
    (hbound.mono fun _ h ↦ h.1.le) (hbound.mono fun _ h ↦ h.2)⟩

end NilRemark5Asymptotics

/-! ### 3. Section 6.2, `main.tex:584, 657`: Theorem 6 Part (6) and Proof Discrepancies -/

section FlatE2TypeIIDiscrepancies

/-- Counterexample to the literal statement `\gamma(t_1) = \gamma(t_2) \implies t_1 = \pm t_2`
in Theorem 6, Part (6) (`main.tex:584`) when `t_0 \ne 0`: shifting `t_0 = 1` produces a Type II
minimal curve `\mu` in flat `\widetilde{E}(2)` with unique critical curvature parameter `t_0 = 1`
and distinct self-intersection parameters `t_1, t_2` satisfying `t_1 + t_2 = 2`, hence
`t_1 \ne t_2` and `t_1 \ne -t_2`. -/
theorem flatE2_typeII_selfIntersection_ne_neg :
    ∃ μ : ℝ → E2, IsFlatE2MinimalCurve μ ∧ (∀ t : ℝ, μ t ≠ 0) ∧
      deriv (EuclideanGeometry.planarSignedCurvature μ) 1 = 0 ∧
      ∃ t₁ t₂ : ℝ, μ t₁ = μ t₂ ∧ t₁ ≠ t₂ ∧ t₁ ≠ -t₂ ∧ t₁ + t₂ = 2 := by
  let v₀ : E2 := WithLp.toLp 2 ![1, 0]
  have hv₀ : ‖v₀‖ = 1 := e2_stdBasis0_norm
  obtain ⟨hμ, hμ1, hμ'1, _⟩ := isFlatE2MinimalCurve_flatE2TypeIIProfile 1 1 hv₀
  set μ := flatE2TypeIIProfile 1 1 v₀ (EuclideanGeometry.rot90 v₀)
  have hne : ∀ t : ℝ, μ t ≠ 0 := fun t h0 ↦ by
    obtain ⟨_, t₀, v, _, hline⟩ := (isTypeIFlatE2Minimal_iff μ).mp (eq_line_of_gamma_eq_zero hμ h0)
    have hd_eq : deriv μ 1 = v := by
      have hd : HasDerivAt μ v 1 := by
        have h := ((hasDerivAt_id (1 : ℝ)).sub_const t₀).smul_const v
        change HasDerivAt (fun s ↦ (s - t₀) • v) (1 • v) 1 at h
        have hfun : (fun s ↦ (s - t₀) • v) = μ := funext fun s ↦ (hline s).symm
        rwa [hfun, one_smul] at h
      exact hd.deriv
    have hline1 : inner ℝ (EuclideanGeometry.rot90 (μ 1)) (deriv μ 1) = 0 := by
      rw [hline 1, hd_eq, EuclideanGeometry.rot90_smul, real_inner_smul_left,
        EuclideanGeometry.inner_rot90_self, mul_zero]
    have hmu1 : inner ℝ (EuclideanGeometry.rot90 (μ 1)) (deriv μ 1) = -1 := by
      rw [hμ1, hμ'1, one_smul, EuclideanGeometry.rot90_rot90, inner_neg_left,
        real_inner_self_eq_norm_sq, hv₀, one_pow]
    linarith
  have hκ1 : deriv (EuclideanGeometry.planarSignedCurvature μ) 1 = 0 := by
    have hode := flatE2MinimalCurve_curvature_ode hμ 1
    have hinn : inner ℝ (μ 1) (deriv μ 1) = 0 := by
      rw [hμ1, hμ'1, one_smul, EuclideanGeometry.inner_rot90_self]
    rw [hinn, zero_mul, zero_add, mul_eq_zero] at hode
    exact hode.resolve_left (by positivity : 1 + ‖μ 1‖ ^ 2 ≠ 0)
  obtain ⟨_, _, hex_inf, _⟩ := flatE2MinimalCurve_selfIntersections hμ hne hκ1
  obtain ⟨t₁, t₂, _, ht₁_lt, ht₂_gt, hsum, hμeq, _⟩ := hex_inf 1
  have ht₁₂ : t₁ ≠ t₂ := ne_of_lt (ht₁_lt.trans ht₂_gt)
  have hsum2 : t₁ + t₂ = 2 := by linarith
  have hneg : t₁ ≠ -t₂ := fun h ↦ by rw [h] at hsum2; norm_num at hsum2
  exact ⟨μ, hμ, hne, hκ1, t₁, t₂, hμeq, ht₁₂, hneg, hsum2⟩

/-- Proof discrepancy at `main.tex:657`: `\langle \gamma(t), J\gamma(t)\rangle = 0` identically
for every curve, whereas the support function is `\xi(t) = \langle \gamma(t), J\gamma'(t)\rangle`,
satisfying `|\xi(t)| \le \|\gamma(t)\|` (not `\le 1`); and along any Type II curve `\gamma`,
`\langle \gamma(t), \gamma(t)\rangle \ne 0` for all `t \in \mathbb{R}`. -/
theorem flatE2_inner_self_rot90_vs_supportFunction :
    (∀ (γ : ℝ → E2) (t : ℝ), inner ℝ (γ t) (EuclideanGeometry.rot90 (γ t)) = 0) ∧
      (∀ {γ : ℝ → E2}, IsFlatE2MinimalCurve γ → ∀ t : ℝ,
        |flatE2SupportFunction γ t| ≤ ‖γ t‖) ∧
      ∃ μ : ℝ → E2, IsFlatE2MinimalCurve μ ∧ (∀ t : ℝ, inner ℝ (μ t) (μ t) ≠ 0) ∧
        flatE2SupportFunction μ 0 = 1 ∧
        inner ℝ (μ 0) (EuclideanGeometry.rot90 (μ 0)) = 0 := by
  refine ⟨fun γ t ↦ EuclideanGeometry.inner_self_rot90 (γ t), fun {γ} hγ t ↦ ?_, ?_⟩
  · have hcs := abs_real_inner_le_norm (γ t) (EuclideanGeometry.rot90 (deriv γ t))
    have hunit : ‖EuclideanGeometry.rot90 (deriv γ t)‖ = 1 := by
      rw [EuclideanGeometry.norm_rot90, ((isFlatE2MinimalCurve_iff γ).mp hγ t).2.1]
    rw [hunit, mul_one] at hcs
    simpa [flatE2SupportFunction_def] using hcs
  · let v₀ : E2 := WithLp.toLp 2 ![1, 0]
    have hv₀ : ‖v₀‖ = 1 := e2_stdBasis0_norm
    obtain ⟨hμ₀, h0, h'0, _⟩ := isFlatE2MinimalCurve_flatE2TypeIIProfile 0 1 hv₀
    set μ₀ := flatE2TypeIIProfile 0 1 v₀ (EuclideanGeometry.rot90 v₀)
    have hne₀ : ∀ t : ℝ, μ₀ t ≠ 0 := fun t ht ↦ by
      obtain ⟨_, t₀, v, _, hline⟩ :=
        (isTypeIFlatE2Minimal_iff μ₀).mp (eq_line_of_gamma_eq_zero hμ₀ ht)
      have hd_eq : deriv μ₀ 0 = v := by
        have hd : HasDerivAt μ₀ v 0 := by
          have h := ((hasDerivAt_id (0 : ℝ)).sub_const t₀).smul_const v
          change HasDerivAt (fun s ↦ (s - t₀) • v) (1 • v) 0 at h
          have hfun : (fun s ↦ (s - t₀) • v) = μ₀ := funext fun s ↦ (hline s).symm
          rwa [hfun, one_smul] at h
        exact hd.deriv
      have hl : inner ℝ (EuclideanGeometry.rot90 (μ₀ 0)) (deriv μ₀ 0) = 0 := by
        rw [hline 0, hd_eq, EuclideanGeometry.rot90_smul, real_inner_smul_left,
          EuclideanGeometry.inner_rot90_self, mul_zero]
      have hm : inner ℝ (EuclideanGeometry.rot90 (μ₀ 0)) (deriv μ₀ 0) = -1 := by
        rw [h0, h'0, one_smul, EuclideanGeometry.rot90_rot90, inner_neg_left,
          real_inner_self_eq_norm_sq, hv₀, one_pow]
      linarith
    have hξ0 : flatE2SupportFunction μ₀ 0 = 1 := by
      rw [flatE2SupportFunction_def, h0, h'0, one_smul, real_inner_self_eq_norm_sq,
        EuclideanGeometry.norm_rot90, hv₀, one_pow]
    exact ⟨μ₀, hμ₀, fun t h0' ↦ hne₀ t (by
      rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0'),
      hξ0, EuclideanGeometry.inner_self_rot90 (μ₀ 0)⟩

end FlatE2TypeIIDiscrepancies

/-! ### 4. Section 6.3, `main.tex:695`: Unbounded-Interval Continuous Dependence -/

section NonFlatE2ContinuousDependence

private lemma cos_sin_pi_div_four :
    Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 ∧ Real.sin (Real.pi / 4) = 1 / Real.sqrt 2 := by
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcos : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four, div_eq_div_iff two_ne_zero hsqrt2_pos.ne']
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨hcos, by rw [Real.sin_pi_div_four, ← Real.cos_pi_div_four, hcos]⟩

private lemma abs_le_of_sub_div_sqrt_two {u t : ℝ} (ht1 : 1 ≤ t)
    (hu : |u - t / Real.sqrt 2| < 1 / 4) : |u| ≤ t := by
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht0 : 0 ≤ t := by linarith only [ht1]
  have h34 : 1 / Real.sqrt 2 ≤ 3 / 4 := by
    rw [div_le_div_iff₀ hsqrt2_pos (by norm_num)]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsqrt2_pos]
  have h34_mul : t / Real.sqrt 2 ≤ t * (3 / 4) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa [one_div] using h34) ht0
  have htri : |u| ≤ |u - t / Real.sqrt 2| + |t / Real.sqrt 2| := by
    simpa using abs_add_le (u - t / Real.sqrt 2) (t / Real.sqrt 2)
  have habs_t : |t / Real.sqrt 2| = t / Real.sqrt 2 :=
    abs_of_nonneg (div_nonneg ht0 hsqrt2_pos.le)
  linarith only [htri, habs_t, hu, ht1, h34_mul]

private lemma nonFlatE2_trig_barrier {c : ℝ} (hc1 : 1 < c) (hc_top : c ≤ 11 / 10) :
    ∃ α η : ℝ, 0 < α ∧ α < 1 / 30 ∧ 0 < η ∧
      Real.sin (Real.pi / 4 + α) - c ^ 2 * Real.cos (Real.pi / 4 + α) ≤ -η := by
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc2_gt : 1 < c ^ 2 := by nlinarith only [hc1]
  have hc2_le : c ^ 2 ≤ 121 / 100 := by nlinarith only [hc1, hc_top]
  let α : ℝ := (c ^ 2 - 1) / (4 * (c ^ 2 + 1))
  let η : ℝ := (c ^ 2 - 1) / (2 * Real.sqrt 2)
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 / 30 := by
    dsimp only [α]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [hc2_gt, hc2_le]
  have hη_pos : 0 < η := by positivity
  obtain ⟨hcos4, hsin4⟩ := cos_sin_pi_div_four
  have hsin_add : Real.sin (Real.pi / 4 + α) = (Real.sin α + Real.cos α) / Real.sqrt 2 := by
    rw [Real.sin_add, hsin4, hcos4]; ring
  have hcos_add : Real.cos (Real.pi / 4 + α) = (Real.cos α - Real.sin α) / Real.sqrt 2 := by
    rw [Real.cos_add, hsin4, hcos4]; ring
  have hsinα_le : Real.sin α ≤ α := Real.sin_le hα_pos.le
  have hα_pi6 : α ≤ Real.pi / 6 := by linarith only [hα_lt, Real.two_le_pi]
  have hcosα_ge : 3 / 4 ≤ Real.cos α := by
    have hcos_mono : Real.cos (Real.pi / 6) ≤ Real.cos α :=
      Real.cos_le_cos_of_nonneg_of_le_pi hα_pos.le (by linarith only [Real.two_le_pi]) hα_pi6
    rw [Real.cos_pi_div_six] at hcos_mono
    have h34 : (3 / 4 : ℝ) ≤ Real.sqrt 3 / 2 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    exact h34.trans hcos_mono
  have hnum : (1 + c ^ 2) * Real.sin α - (c ^ 2 - 1) * Real.cos α ≤ -(c ^ 2 - 1) / 2 := by
    have h1 : (1 + c ^ 2) * Real.sin α ≤ (c ^ 2 - 1) / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hsinα_le (by positivity : 0 ≤ 1 + c ^ 2)
      have heq : (1 + c ^ 2) * α = (c ^ 2 - 1) / 4 := by
        dsimp only [α]
        field_simp [show c ^ 2 + 1 ≠ 0 by positivity]
        ring
      linarith only [hmul, heq]
    have h2 : (c ^ 2 - 1) * (3 / 4) ≤ (c ^ 2 - 1) * Real.cos α :=
      mul_le_mul_of_nonneg_left hcosα_ge (by linarith only [hc2_gt])
    linarith only [h1, h2]
  have htrig : Real.sin (Real.pi / 4 + α) - c ^ 2 * Real.cos (Real.pi / 4 + α) ≤ -η := by
    rw [hsin_add, hcos_add]
    have heq : (Real.sin α + Real.cos α) / Real.sqrt 2 -
          c ^ 2 * ((Real.cos α - Real.sin α) / Real.sqrt 2) =
        ((1 + c ^ 2) * Real.sin α - (c ^ 2 - 1) * Real.cos α) / Real.sqrt 2 := by ring
    rw [heq]
    exact (div_le_div_of_nonneg_right hnum hsqrt2_pos.le).trans_eq (by dsimp only [η]; ring)
  exact ⟨α, η, hα_pos, hα_lt, hη_pos, htrig⟩

private lemma nonFlatE2_c_one_deriv_le {c α η T₀ κ : ℝ}
    (hc1 : 1 < c) (hc_top : c ≤ 11 / 10) (hα_pos : 0 < α) (hα_lt : α < 1 / 30)
    (hη_pos : 0 < η)
    (htrigStar : Real.sin (Real.pi / 4 + α) - c ^ 2 * Real.cos (Real.pi / 4 + α) ≤ -η)
    (hT₀_ge1 : 1 ≤ T₀) (hT₀_ge2 : 2 * Real.sqrt 2 / η ≤ T₀) (hκ_eq : κ = η / (14 * Real.sqrt 2))
    {x y θ : ℝ → ℝ} (hsol : IsNonFlatE2MinimalAngle c x y θ Set.univ)
    (hx_bd : ∀ t ≥ (0 : ℝ), |x t - t / Real.sqrt 2| < 1 / 4)
    (hy_bd : ∀ t ≥ (0 : ℝ), |y t - t / Real.sqrt 2| < 1 / 4)
    (hθ_bd : ∀ t ≥ (0 : ℝ), |θ t - Real.pi / 4| < 1 / 4)
    {t : ℝ} (ht : T₀ ≤ t) (hθle : θ t ≤ Real.pi / 4 + α) :
    deriv θ t ≤ -κ / t := by
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc2_gt : 1 < c ^ 2 := by nlinarith only [hc1]
  have hc2_le : c ^ 2 ≤ 121 / 100 := by nlinarith only [hc1, hc_top]
  have hc4_le : c ^ 4 ≤ 2 := by nlinarith only [hc2_gt, hc2_le]
  have ht0 : 0 ≤ t := by linarith only [hT₀_ge1, ht]
  have ht1 : 1 ≤ t := hT₀_ge1.trans ht
  have ht_pos : 0 < t := by linarith only [ht1]
  have hθ_lo : 0 ≤ θ t := by linarith only [(abs_lt.mp (hθ_bd t ht0)).1, Real.two_le_pi]
  have hθStar_le : Real.pi / 4 + α ≤ Real.pi / 2 := by linarith only [hα_lt, Real.two_le_pi]
  have hsin_le : Real.sin (θ t) ≤ Real.sin (Real.pi / 4 + α) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith only [hθ_lo, Real.two_le_pi], hθle.trans hθStar_le⟩
      ⟨by linarith only [hα_pos, Real.two_le_pi], hθStar_le⟩ hθle
  have hcos_ge : Real.cos (Real.pi / 4 + α) ≤ Real.cos (θ t) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hθ_lo (by linarith only [hθStar_le, Real.two_le_pi]) hθle
  have htrig_t : Real.sin (θ t) - c ^ 2 * Real.cos (θ t) ≤ -η := by
    nlinarith only [htrigStar, hsin_le, hcos_ge, hc2_gt]
  have herr_bd : |(x t - t / Real.sqrt 2) * Real.sin (θ t) -
      c ^ 2 * (y t - t / Real.sqrt 2) * Real.cos (θ t)| ≤ 1 := by
    have h1 : |(x t - t / Real.sqrt 2) * Real.sin (θ t)| ≤ 1 / 4 := by
      rw [abs_mul]
      exact (mul_le_mul (hx_bd t ht0).le (Real.abs_sin_le_one _) (abs_nonneg _)
        (by norm_num)).trans_eq (mul_one _)
    have h2 : |c ^ 2 * (y t - t / Real.sqrt 2) * Real.cos (θ t)| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c)]
      have hcy : c ^ 2 * |y t - t / Real.sqrt 2| ≤ 2 * (1 / 4) :=
        mul_le_mul (by linarith only [hc2_le]) (hy_bd t ht0).le (abs_nonneg _) (by norm_num)
      exact (mul_le_mul hcy (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans_eq
        (by norm_num)
    linarith only [abs_sub ((x t - t / Real.sqrt 2) * Real.sin (θ t))
      (c ^ 2 * (y t - t / Real.sqrt 2) * Real.cos (θ t)), h1, h2]
  have hcross_le1 : x t * Real.sin (θ t) - c ^ 2 * y t * Real.cos (θ t) ≤
      -(t / Real.sqrt 2) * η + 1 := by
    have hid : x t * Real.sin (θ t) - c ^ 2 * y t * Real.cos (θ t) =
        (t / Real.sqrt 2) * (Real.sin (θ t) - c ^ 2 * Real.cos (θ t)) +
          ((x t - t / Real.sqrt 2) * Real.sin (θ t) -
            c ^ 2 * (y t - t / Real.sqrt 2) * Real.cos (θ t)) := by ring
    have hmul := mul_le_mul_of_nonneg_left htrig_t (div_nonneg ht0 hsqrt2_pos.le)
    linarith only [hid, hmul, (le_abs_self _).trans herr_bd]
  have hηt : 2 ≤ (t / Real.sqrt 2) * η := by
    have hmul : 2 * Real.sqrt 2 ≤ t * η := (div_le_iff₀ hη_pos).mp (hT₀_ge2.trans ht)
    calc (2 : ℝ) = (2 * Real.sqrt 2) / Real.sqrt 2 := by field_simp [hsqrt2_pos.ne']
      _ ≤ (t * η) / Real.sqrt 2 := div_le_div_of_nonneg_right hmul hsqrt2_pos.le
      _ = (t / Real.sqrt 2) * η := by ring
  have hcross_le2 : x t * Real.sin (θ t) - c ^ 2 * y t * Real.cos (θ t) ≤
      -(t * η / (2 * Real.sqrt 2)) := by
    have h1 : 1 ≤ (t / Real.sqrt 2) * η / 2 := by linarith only [hηt]
    have h2 : (t / Real.sqrt 2) * η / 2 = t * η / (2 * Real.sqrt 2) := by ring
    linarith only [hcross_le1, h1, h2]
  have hden_le : c ^ 2 + x t ^ 2 + c ^ 4 * y t ^ 2 ≤ 7 * t ^ 2 := by
    have hx2 : x t ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_of_sub_div_sqrt_two ht1 (hx_bd t ht0)) 2
    have hy2 : y t ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_of_sub_div_sqrt_two ht1 (hy_bd t ht0)) 2
    nlinarith only [hc2_le, hc4_le, hx2, hy2, one_le_pow₀ (n := 2) ht1]
  have hden_pos : 0 < c ^ 2 + x t ^ 2 + c ^ 4 * y t ^ 2 := by positivity
  have hsol' := (isNonFlatE2MinimalAngle_iff c x y θ Set.univ).mp hsol
  rw [(hsol' t trivial).2.2.deriv, nonFlatE2ThetaRhs_eq]
  have hfac := one_le_cos_sq_add_sq_mul_sin_sq hc1.le (θ t)
  have hnum_le : (Real.cos (θ t) ^ 2 + c ^ 2 * Real.sin (θ t) ^ 2) *
        (x t * Real.sin (θ t) - c ^ 2 * y t * Real.cos (θ t)) ≤
      -(t * η / (2 * Real.sqrt 2)) := by
    have hpos_rhs : 0 ≤ t * η / (2 * Real.sqrt 2) := by positivity
    nlinarith only [hfac, hcross_le2, hpos_rhs]
  have hdiv : ((Real.cos (θ t) ^ 2 + c ^ 2 * Real.sin (θ t) ^ 2) *
        (x t * Real.sin (θ t) - c ^ 2 * y t * Real.cos (θ t))) /
        (c ^ 2 + x t ^ 2 + c ^ 4 * y t ^ 2) ≤
      (-(t * η / (2 * Real.sqrt 2))) / (7 * t ^ 2) := by
    refine (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  refine hdiv.trans_eq ?_
  rw [hκ_eq]
  field_simp [ht_pos.ne', hsqrt2_pos.ne']
  ring

private lemma nonFlatE2_c_one_ode_contradiction {c : ℝ} (hc1 : 1 < c) (hc_top : c ≤ 11 / 10)
    {x y θ : ℝ → ℝ} (hsol : IsNonFlatE2MinimalAngle c x y θ Set.univ)
    (hx_bd : ∀ t ≥ (0 : ℝ), |x t - t / Real.sqrt 2| < 1 / 4)
    (hy_bd : ∀ t ≥ (0 : ℝ), |y t - t / Real.sqrt 2| < 1 / 4)
    (hθ_bd : ∀ t ≥ (0 : ℝ), |θ t - Real.pi / 4| < 1 / 4) : False := by
  have hsol' := (isNonFlatE2MinimalAngle_iff c x y θ Set.univ).mp hsol
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hcos4, hsin4⟩ := cos_sin_pi_div_four
  obtain ⟨α, η, hα_pos, hα_lt, hη_pos, htrigStar⟩ := nonFlatE2_trig_barrier hc1 hc_top
  let θStar : ℝ := Real.pi / 4 + α
  let T₀ : ℝ := max 1 (2 * Real.sqrt 2 / η)
  let κ : ℝ := η / (14 * Real.sqrt 2)
  have hT₀_ge1 : 1 ≤ T₀ := le_max_left _ _
  have hT₀_ge2 : 2 * Real.sqrt 2 / η ≤ T₀ := le_max_right _ _
  have hκ_pos : 0 < κ := by positivity
  have hderiv_le : ∀ t ≥ T₀, θ t ≤ θStar → deriv θ t ≤ -κ / t := fun _ ht hθle ↦
    nonFlatE2_c_one_deriv_le hc1 hc_top hα_pos hα_lt hη_pos htrigStar hT₀_ge1 hT₀_ge2 rfl
      hsol hx_bd hy_bd hθ_bd ht hθle
  by_cases hstay : ∀ t ≥ T₀, θStar < θ t
  · set m : ℝ := Real.sqrt 2 * Real.sin α
    have hm_pos : 0 < m := mul_pos hsqrt2_pos
      (Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith only [hα_lt, Real.two_le_pi]))
    set T : ℝ := T₀ + 2 / m
    have hT_gt : T₀ < T := by linarith only [div_pos (by norm_num : (0 : ℝ) < 2) hm_pos]
    have hdiff_deriv : ∀ τ ∈ Set.Icc T₀ T,
        HasDerivAt (fun u ↦ y u - x u) (Real.sin (θ τ) - Real.cos (θ τ)) τ := fun τ _ ↦
      (hsol' τ trivial).2.1.sub (hsol' τ trivial).1
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun u ↦ y u - x u)
      (fun τ ↦ Real.sin (θ τ) - Real.cos (θ τ)) hT_gt
      (fun τ hτ ↦ (hdiff_deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ hdiff_deriv τ (Set.Ioo_subset_Icc_self hτ))
    have hξ0 : 0 ≤ ξ := by linarith only [hT₀_ge1, hξ.1]
    have hξ_bd : α < θ ξ - Real.pi / 4 ∧ θ ξ - Real.pi / 4 < Real.pi / 2 := by
      have h1 := hstay ξ (by linarith only [hξ.1])
      have h2 := (abs_lt.mp (hθ_bd ξ hξ0)).2
      exact ⟨by dsimp only [θStar] at h1; linarith only [h1],
        by linarith only [h2, Real.two_le_pi]⟩
    have hsin_gt : Real.sin α < Real.sin (θ ξ - Real.pi / 4) :=
      Real.strictMonoOn_sin
        ⟨by linarith only [hα_pos, Real.two_le_pi], by linarith only [hα_lt, Real.two_le_pi]⟩
        ⟨by linarith only [hα_pos, hξ_bd.1, Real.two_le_pi], hξ_bd.2.le⟩ hξ_bd.1
    have htrig_diff : Real.sin (θ ξ) - Real.cos (θ ξ) =
        Real.sqrt 2 * Real.sin (θ ξ - Real.pi / 4) := by
      rw [Real.sin_sub, hsin4, hcos4]
      field_simp [hsqrt2_pos.ne']
    have hsl_ge : m ≤ (y T - x T - (y T₀ - x T₀)) / (T - T₀) := by
      rw [← hsl, htrig_diff]
      exact mul_le_mul_of_nonneg_left hsin_gt.le hsqrt2_pos.le
    have hinc_ge : 2 ≤ (y T - x T) - (y T₀ - x T₀) := by
      have hmul := (le_div_iff₀ (sub_pos.mpr hT_gt)).mp hsl_ge
      have hTm : m * (T - T₀) = 2 := by dsimp only [T]; field_simp [hm_pos.ne']; ring
      linarith only [hmul, hTm]
    have hyx_bd : ∀ t ≥ (0 : ℝ), |y t - x t| < 1 / 2 := fun t ht ↦ by
      have hid : y t - x t = (y t - t / Real.sqrt 2) - (x t - t / Real.sqrt 2) := by ring
      have htri := abs_sub (y t - t / Real.sqrt 2) (x t - t / Real.sqrt 2)
      rw [← hid] at htri
      linarith only [htri, hy_bd t ht, hx_bd t ht]
    have hT_nonneg : 0 ≤ T := by linarith only [hT₀_ge1, hT_gt]
    have hT₀_nonneg : 0 ≤ T₀ := by linarith only [hT₀_ge1]
    linarith only [hinc_ge, (abs_lt.mp (hyx_bd T hT_nonneg)).2,
      (abs_lt.mp (hyx_bd T₀ hT₀_nonneg)).1]
  · push Not at hstay
    obtain ⟨T₁, hT₁, hθT₁⟩ := hstay
    have htrap : ∀ t ≥ T₁, θ t ≤ θStar := fun t ht ↦ by
      by_contra hgt
      push Not at hgt
      let S : Set ℝ := Set.Icc T₁ t ∩ θ ⁻¹' Set.Iic θStar
      have hθ_cont : Continuous θ :=
        continuous_iff_continuousAt.mpr fun u ↦ (hsol' u trivial).2.2.continuousAt
      have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Iic.preimage hθ_cont)
      have hS_ne : S.Nonempty := ⟨T₁, ⟨le_rfl, ht⟩, hθT₁⟩
      have hS_bdd : BddAbove S := ⟨t, fun _ hu ↦ hu.1.2⟩
      set τStar : ℝ := sSup S
      have hτ_mem : τStar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have hτ_lt : τStar < t := lt_of_le_of_ne hτ_mem.1.2 fun heq ↦ by
        rw [heq] at hτ_mem; exact not_le_of_gt hgt hτ_mem.2
      have hτ_ge : T₀ ≤ τStar := hT₁.trans hτ_mem.1.1
      have hder_neg : deriv θ τStar < 0 :=
        (hderiv_le τStar hτ_ge hτ_mem.2).trans_lt
          (div_neg_of_neg_of_pos (neg_neg_of_pos hκ_pos) (by linarith only [hT₀_ge1, hτ_ge]))
      have hslope : Tendsto (slope θ τStar) (𝓝[>] τStar) (𝓝 (deriv θ τStar)) := by
        have h1 : HasDerivAt θ (deriv θ τStar) τStar :=
          (hsol' τStar trivial).2.2.differentiableAt.hasDerivAt
        exact (hasDerivAt_iff_tendsto_slope.mp h1).mono_left
          (nhdsWithin_mono _ fun u hu ↦ ne_of_gt hu)
      have hslope_nonneg : ∀ᶠ u in 𝓝[>] τStar, 0 ≤ slope θ τStar u := by
        filter_upwards [Ioc_mem_nhdsGT hτ_lt] with u hu
        have hu_gt : θStar < θ u := by
          by_contra hu_le
          push Not at hu_le
          have huS : u ∈ S := ⟨⟨hτ_mem.1.1.trans hu.1.le, hu.2⟩, hu_le⟩
          exact not_le_of_gt hu.1 (le_csSup hS_bdd huS)
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.mpr (hτ_mem.2.trans hu_gt.le)) (sub_pos.mpr hu.1).le
      have hder_nonneg : 0 ≤ deriv θ τStar := ge_of_tendsto hslope hslope_nonneg
      linarith only [hder_neg, hder_nonneg]
    have hF_deriv : ∀ u ≥ T₁,
        HasDerivAt (fun v ↦ θ v + κ * Real.log v) (deriv θ u + κ / u) u := fun u hu ↦ by
      have hu_pos : u ≠ 0 := by linarith only [hT₀_ge1, hT₁, hu]
      have hd := (hsol' u trivial).2.2.differentiableAt.hasDerivAt.add
        ((Real.hasDerivAt_log hu_pos).const_mul κ)
      convert hd using 1
      ring
    have hbig : ∀ᶠ T in atTop, T₁ < T ∧
        (θ T₁ + κ * Real.log T₁ - (Real.pi / 4 - 1 / 4)) / κ < Real.log T :=
      (eventually_gt_atTop T₁).and
        (Real.tendsto_log_atTop.eventually_gt_atTop
          ((θ T₁ + κ * Real.log T₁ - (Real.pi / 4 - 1 / 4)) / κ))
    obtain ⟨T, hT_gt, hlogT⟩ := hbig.exists
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun v ↦ θ v + κ * Real.log v)
      (fun u ↦ deriv θ u + κ / u) hT_gt
      (fun u hu ↦ (hF_deriv u hu.1).continuousAt.continuousWithinAt)
      (fun u hu ↦ hF_deriv u hu.1.le)
    have hξ_ge1 : T₁ ≤ ξ := hξ.1.le
    have hξ_der : deriv θ ξ + κ / ξ ≤ 0 := by
      have h1 := hderiv_le ξ (hT₁.trans hξ_ge1) (htrap ξ hξ_ge1)
      have h2 : -κ / ξ = -(κ / ξ) := by ring
      linarith only [h1, h2]
    have hFT : θ T + κ * Real.log T ≤ θ T₁ + κ * Real.log T₁ := by
      have hle : (θ T + κ * Real.log T - (θ T₁ + κ * Real.log T₁)) / (T - T₁) ≤ 0 := by
        rw [← hsl]; exact hξ_der
      rw [div_le_iff₀ (sub_pos.mpr hT_gt), zero_mul] at hle
      linarith only [hle]
    have hθT_lt : θ T < Real.pi / 4 - 1 / 4 := by
      have hκlog : θ T₁ + κ * Real.log T₁ - (Real.pi / 4 - 1 / 4) < κ * Real.log T :=
        (div_lt_iff₀' hκ_pos).mp hlogT
      linarith only [hFT, hκlog]
    have hT_nonneg : 0 ≤ T := by linarith only [hT₀_ge1, hT₁, hT_gt]
    have hθT_ge : -(1 / 4) < θ T - Real.pi / 4 := (abs_lt.mp (hθ_bd T hT_nonneg)).1
    linarith only [hθT_lt, hθT_ge]

/-- Counterexample to unbounded-interval continuous dependence at `c \to 1^+` (`main.tex:695`):
no `\delta > 0` makes every `(x, y, \theta)` solving `(sistemau)` with initial data
`(0, 0, \pi / 4)` and `c \in [1, 1 + \delta)` stay within distance `1 / 4` of the flat line
solution `(t \cos(\pi / 4), t \sin(\pi / 4), \pi / 4)` on the unbounded half-line `[0, \infty)`.
(Continuous dependence holds uniformly on every compact interval `[a, b]`; see
`tendsto_nonFlatE2MinimalAngle_c_one`.) -/
theorem nonFlatE2_c_one_unbounded_interval_erratum :
    ¬ ∃ δ > 0, ∀ c, 1 ≤ c → c < 1 + δ → ∀ x y θ x₁ y₁ θ₁ : ℝ → ℝ,
      IsNonFlatE2MinimalAngle c x y θ Set.univ →
      IsNonFlatE2MinimalAngle 1 x₁ y₁ θ₁ Set.univ →
      x 0 = 0 → y 0 = 0 → θ 0 = Real.pi / 4 →
      x₁ 0 = 0 → y₁ 0 = 0 → θ₁ 0 = Real.pi / 4 →
      ∀ t ∈ Set.Ici (0 : ℝ), dist (x t, y t, θ t) (x₁ t, y₁ t, θ₁ t) < 1 / 4 := by
  rintro ⟨δ, hδ, h⟩
  obtain ⟨c, hc1, hc_lt, hc_top⟩ : ∃ c : ℝ, 1 < c ∧ c < 1 + δ ∧ c ≤ 11 / 10 :=
    ⟨min (1 + δ / 2) (11 / 10), lt_min (by linarith) (by norm_num),
      (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  let x₁ : ℝ → ℝ := fun t ↦ Real.cos (Real.pi / 4) * t
  let y₁ : ℝ → ℝ := fun t ↦ Real.sin (Real.pi / 4) * t
  let θ₁ : ℝ → ℝ := fun _ ↦ Real.pi / 4
  have hsol₁ : IsNonFlatE2MinimalAngle 1 x₁ y₁ θ₁ Set.univ := by
    rw [isNonFlatE2MinimalAngle_iff]
    intro t _
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (hasDerivAt_id t).const_mul (Real.cos (Real.pi / 4))
      change HasDerivAt x₁ (Real.cos (Real.pi / 4) * 1) t at h1
      simpa only [mul_one, θ₁] using h1
    · have h2 := (hasDerivAt_id t).const_mul (Real.sin (Real.pi / 4))
      change HasDerivAt y₁ (Real.sin (Real.pi / 4) * 1) t at h2
      simpa only [mul_one, θ₁] using h2
    · have hzero : nonFlatE2ThetaRhs 1 (x₁ t) (y₁ t) (θ₁ t) = 0 := by
        rw [nonFlatE2ThetaRhs_def]
        simp only [x₁, y₁, θ₁, one_pow, one_mul]
        ring
      rw [hzero]
      exact hasDerivAt_const t (Real.pi / 4)
  obtain ⟨x, y, θ, hsol, hx0, hy0, hθ0, _⟩ :=
    existsUnique_global_nonFlatE2MinimalAngle hc1.le 0 0 0 (Real.pi / 4)
  have hclose := h c hc1.le hc_lt x y θ x₁ y₁ θ₁ hsol hsol₁ hx0 hy0 hθ0
    (by simp [x₁]) (by simp [y₁]) rfl
  obtain ⟨hcos4, hsin4⟩ := cos_sin_pi_div_four
  have hx_bd : ∀ t ≥ (0 : ℝ), |x t - t / Real.sqrt 2| < 1 / 4 := fun t ht ↦ by
    have hd : |x t - x₁ t| < 1 / 4 := by
      have hdist := hclose t ht
      rw [Prod.dist_eq, Real.dist_eq] at hdist
      exact (le_max_left _ _).trans_lt hdist
    have hx1 : x₁ t = t / Real.sqrt 2 := by dsimp only [x₁]; rw [hcos4]; ring
    rwa [hx1] at hd
  have hy_bd : ∀ t ≥ (0 : ℝ), |y t - t / Real.sqrt 2| < 1 / 4 := fun t ht ↦ by
    have hd : |y t - y₁ t| < 1 / 4 := by
      have hdist := hclose t ht
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq] at hdist
      exact (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hdist
    have hy1 : y₁ t = t / Real.sqrt 2 := by dsimp only [y₁]; rw [hsin4]; ring
    rwa [hy1] at hd
  have hθ_bd : ∀ t ≥ (0 : ℝ), |θ t - Real.pi / 4| < 1 / 4 := fun t ht ↦ by
    have hdist := hclose t ht
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq] at hdist
    exact (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hdist
  exact nonFlatE2_c_one_ode_contradiction hc1 hc_top hsol hx_bd hy_bd hθ_bd

end NonFlatE2ContinuousDependence

/-! ### 5. Section 7, `main.tex:749`: Denominator in `(sistemagauss)` -/

section GaussianCurvatureDenominator

/-- Combined discrepancy theorem for eq. `(sistemagauss)` (`main.tex:749`): the true Gaussian
curvature is `-(1 + (y\cos\theta - x\sin\theta)\theta') / (1 + (x\cos\theta + y\sin\theta)^2)^2`,
which differs from the printed `-(1 + (y\cos\theta - x\sin\theta)\theta') /
(1 + (x\cos\theta + y\sin\theta))^2` at `(2, 0, 0, 0)` (`-1 / 25 \ne -1 / 9`); moreover the
printed denominator vanishes at `(-1, 0, 0)`, whereas the true denominator is everywhere `\ge 1`.
-/
theorem gaussianCurvature_e2Matrix_one_erratum :
    (gaussianCurvatureValue (e2Matrix 1) 2 0 0 0 = -1 / 25 ∧
      -(1 + (0 * Real.cos 0 - 2 * Real.sin 0) * 0) /
          (1 + (2 * Real.cos 0 + 0 * Real.sin 0)) ^ 2 = -1 / 9 ∧
      gaussianCurvatureValue (e2Matrix 1) 2 0 0 0 ≠
        -(1 + (0 * Real.cos 0 - 2 * Real.sin 0) * 0) /
          (1 + (2 * Real.cos 0 + 0 * Real.sin 0)) ^ 2) ∧
      (1 + ((-1 : ℝ) * Real.cos 0 + 0 * Real.sin 0)) ^ 2 = 0 ∧
      ∀ x y θ : ℝ, 1 ≤ (1 + (x * Real.cos θ + y * Real.sin θ) ^ 2) ^ 2 := by
  refine ⟨gaussianCurvatureValue_e2Matrix_one_printed_ne, by simp, fun x y θ ↦ ?_⟩
  have h1 : 1 ≤ 1 + (x * Real.cos θ + y * Real.sin θ) ^ 2 := by
    linarith [sq_nonneg (x * Real.cos θ + y * Real.sin θ)]
  nlinarith

end GaussianCurvatureDenominator

/-! ### 6. Section 7, `main.tex:796`: Closed Endpoints of Maximal Intervals `I₁, I₂` -/

section ZeroGaussClosedInterval

/-- The closed maximal existence interval `I_1` (`a > 0`), `I_2` (`a < 0`), or `\mathbb{R}`
(`a = 0`) printed in Section 7 (`main.tex:796`): `[a/4 - r_0^2/a, \infty)` for `a > 0`,
`(-\infty, a/4 - r_0^2/a]` for `a < 0`, and `\mathbb{R}` for `a = 0`. -/
def printedZeroGaussClosedInterval (a r₀Sq : ℝ) : Set ℝ :=
  if 0 < a then Set.Ici (a / 4 - r₀Sq / a)
  else if a < 0 then Set.Iic (a / 4 - r₀Sq / a)
  else Set.univ

theorem printedZeroGaussClosedInterval_def (a r₀Sq : ℝ) :
    printedZeroGaussClosedInterval a r₀Sq =
      if 0 < a then Set.Ici (a / 4 - r₀Sq / a)
      else if a < 0 then Set.Iic (a / 4 - r₀Sq / a)
      else Set.univ := by
  unfold printedZeroGaussClosedInterval; rfl

/-- Endpoint discrepancy for `main.tex:796`: whenever `a \ne 0`, the boundary point
`t_* = a / 4 - r_0^2 / a` lies in `printedZeroGaussClosedInterval a r₀Sq \
zeroGaussOpenInterval a r₀Sq`, and the radicand `-a^2 + 4 a t_* + 4 r_0^2` vanishes there. -/
theorem printedZeroGaussClosedInterval_endpoint_erratum {a : ℝ} (ha : a ≠ 0) (r₀Sq : ℝ) :
    let t₀ := a / 4 - r₀Sq / a
    t₀ ∈ printedZeroGaussClosedInterval a r₀Sq \ zeroGaussOpenInterval a r₀Sq ∧
      zeroGaussRadicand a r₀Sq t₀ = 0 := by
  dsimp only
  have hrad : zeroGaussRadicand a r₀Sq (a / 4 - r₀Sq / a) = 0 := by
    rw [zeroGaussRadicand_def]
    field_simp [ha]
    ring
  refine ⟨⟨?_, ?_⟩, hrad⟩
  · rw [printedZeroGaussClosedInterval_def]
    split_ifs with ha_pos ha_neg
    · exact le_rfl
    · exact le_rfl
    · exact trivial
  · rw [zeroGaussOpenInterval_def]
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · have ha_not : ¬(0 < a) := not_lt.mpr ha_neg.le
      simp [ha_not, ha_neg]
    · simp [ha_pos]

/-- Concrete disproof for `a > 0` (`main.tex:796`): at `(x_0, y_0, \theta_0) = (1, 1, 0)` we have
`a = 2 > 0`, `t_* = -1 / 2`, `0 \in I_1`, and no solution of `(sistemagauss2)` with these
initial data can exist on the closed interval `I_1 = [-1 / 2, \infty)`. -/
theorem zeroGauss_closedInterval_erratum_pos :
    zeroGaussDriftParam 1 1 0 = 2 ∧
      (2 : ℝ) / 4 - ((1 : ℝ) ^ 2 + 1 ^ 2) / 2 = -1 / 2 ∧
      (0 : ℝ) ∈ printedZeroGaussClosedInterval 2 2 ∧
      (-1 / 2 : ℝ) ∈ printedZeroGaussClosedInterval 2 2 ∧
      ¬ ∃ x y θ : ℝ → ℝ,
        IsFlatE2ZeroGauss x y θ (printedZeroGaussClosedInterval 2 2) ∧
          x 0 = 1 ∧ y 0 = 1 ∧ θ 0 = 0 := by
  have ha : zeroGaussDriftParam 1 1 0 = 2 := by
    rw [zeroGaussDriftParam_def]
    norm_num
  have hI : printedZeroGaussClosedInterval 2 2 = Set.Ici (-1 / 2 : ℝ) := by
    simp only [printedZeroGaussClosedInterval_def, show (0 : ℝ) < 2 by norm_num, ↓reduceIte]
    norm_num
  have h0 : (0 : ℝ) ∈ printedZeroGaussClosedInterval 2 2 := by
    rw [hI]; norm_num
  have hpt : (-1 / 2 : ℝ) ∈ printedZeroGaussClosedInterval 2 2 := by
    rw [hI]; exact le_rfl
  refine ⟨ha, by norm_num, h0, hpt, ?_⟩
  rintro ⟨x, y, θ, hsol, hx0, hy0, hθ0⟩
  have hconn : IsConnected (printedZeroGaussClosedInterval 2 2) := by
    rw [hI]; exact isConnected_Ici
  have hrad_pos := zeroGaussRadicand_pos_of_mem hsol hconn h0 hpt
  rw [hx0, hy0, hθ0, ha] at hrad_pos
  have hrad_zero := (printedZeroGaussClosedInterval_endpoint_erratum two_ne_zero 2).2
  norm_num at hrad_zero hrad_pos
  linarith

/-- Concrete disproof for `a < 0` (`main.tex:796`): at `(x_0, y_0, \theta_0) = (-1, 1, 0)` we
have `a = -2 < 0`, `t_* = 1 / 2`, `0 \in I_2`, and no solution of `(sistemagauss2)` with these
initial data can exist on the closed interval `I_2 = (-\infty, 1 / 2]`. -/
theorem zeroGauss_closedInterval_erratum_neg :
    zeroGaussDriftParam (-1) 1 0 = -2 ∧
      (-2 : ℝ) / 4 - ((-1 : ℝ) ^ 2 + 1 ^ 2) / (-2) = 1 / 2 ∧
      (0 : ℝ) ∈ printedZeroGaussClosedInterval (-2) 2 ∧
      (1 / 2 : ℝ) ∈ printedZeroGaussClosedInterval (-2) 2 ∧
      ¬ ∃ x y θ : ℝ → ℝ,
        IsFlatE2ZeroGauss x y θ (printedZeroGaussClosedInterval (-2) 2) ∧
          x 0 = -1 ∧ y 0 = 1 ∧ θ 0 = 0 := by
  have ha : zeroGaussDriftParam (-1) 1 0 = -2 := by
    rw [zeroGaussDriftParam_def]
    norm_num
  have hI : printedZeroGaussClosedInterval (-2) 2 = Set.Iic (1 / 2 : ℝ) := by
    simp only [printedZeroGaussClosedInterval_def, show ¬((0 : ℝ) < -2) by norm_num,
      show (-2 : ℝ) < 0 by norm_num, ↓reduceIte]
    norm_num
  have h0 : (0 : ℝ) ∈ printedZeroGaussClosedInterval (-2) 2 := by
    rw [hI]; norm_num
  have hpt : (1 / 2 : ℝ) ∈ printedZeroGaussClosedInterval (-2) 2 := by
    rw [hI]; exact le_rfl
  refine ⟨ha, by norm_num, h0, hpt, ?_⟩
  rintro ⟨x, y, θ, hsol, hx0, hy0, hθ0⟩
  have hconn : IsConnected (printedZeroGaussClosedInterval (-2) 2) := by
    rw [hI]; exact isConnected_Iic
  have hrad_pos := zeroGaussRadicand_pos_of_mem hsol hconn h0 hpt
  rw [hx0, hy0, hθ0, ha] at hrad_pos
  have hrad_zero :=
    (printedZeroGaussClosedInterval_endpoint_erratum (by norm_num : (-2 : ℝ) ≠ 0) 2).2
  norm_num at hrad_zero hrad_pos
  linarith

end ZeroGaussClosedInterval

/-! ### 7–8. Section 7, `main.tex:794, 819–820`: Sign `\varepsilon` and `\arctan(y_0 / x_0)` -/

section ZeroGaussAngleDiscrepancies

/-- Concrete counterexample to omitting the orientation sign `\varepsilon` in `(at)`
(`main.tex:794, 819–820`): for `(x_0, y_0, \theta_0) = (1, 1, 0)` (`a = 2`,
`\varepsilon = -1`), the true polar angle has `\alpha'(0) = -1 / 2`, whereas the unsigned
primitive `\alpha^+(t)` has `(\alpha^+)'(0) = 1 / 2 \ne -1 / 2` and the resulting curve fails
`y'(0) = \sin \theta(0) = 0`, violating `IsFlatE2ZeroGauss` on `{0}` and on
`zeroGaussOpenInterval 2 2`. -/
theorem zeroGauss_missing_orientation_sign_erratum :
    let α₀ := zeroGaussInitAngle 1 1
    let αPlus : ℝ → ℝ := fun t ↦
      α₀ + (zeroGaussAnglePrimitive 2 2 t - zeroGaussAnglePrimitive 2 2 0)
    let xPlus : ℝ → ℝ := fun t ↦ Real.sqrt (2 * t + 2) * Real.cos (αPlus t)
    let yPlus : ℝ → ℝ := fun t ↦ Real.sqrt (2 * t + 2) * Real.sin (αPlus t)
    zeroGaussDriftParam 1 1 0 = 2 ∧
      zeroGaussOrientationSign 1 1 0 = -1 ∧
      deriv (zeroGaussPolarAngle 1 1 0 α₀) 0 = -1 / 2 ∧
      deriv αPlus 0 = 1 / 2 ∧
      deriv (zeroGaussPolarAngle 1 1 0 α₀) 0 ≠ deriv αPlus 0 ∧
      deriv yPlus 0 = 1 ∧
      deriv yPlus 0 ≠ Real.sin 0 ∧
      ¬ IsFlatE2ZeroGauss xPlus yPlus (zeroGaussSolTheta 1 1 0) {(0 : ℝ)} ∧
      ¬ IsFlatE2ZeroGauss xPlus yPlus (zeroGaussSolTheta 1 1 0) (zeroGaussOpenInterval 2 2) := by
  dsimp only
  set α₀ : ℝ := zeroGaussInitAngle 1 1
  let αPlus : ℝ → ℝ := fun t ↦
    α₀ + (zeroGaussAnglePrimitive 2 2 t - zeroGaussAnglePrimitive 2 2 0)
  let xPlus : ℝ → ℝ := fun t ↦ Real.sqrt (2 * t + 2) * Real.cos (αPlus t)
  let yPlus : ℝ → ℝ := fun t ↦ Real.sqrt (2 * t + 2) * Real.sin (αPlus t)
  have ha : zeroGaussDriftParam 1 1 0 = 2 := by
    rw [zeroGaussDriftParam_def]; norm_num
  have hε : zeroGaussOrientationSign 1 1 0 = -1 := by
    rw [zeroGaussOrientationSign_def]
    exact TauCeti.realSign_of_neg (by norm_num)
  have h0_mem : (0 : ℝ) ∈ zeroGaussOpenInterval 2 2 := by
    rw [mem_zeroGaussOpenInterval_iff_radicand_pos (by norm_num : (0 : ℝ) < 2),
      zeroGaussRadicand_def]
    norm_num
  have hr₀ : (0 : ℝ) < 1 ^ 2 + 1 ^ 2 := by norm_num
  have hα_true_deriv : HasDerivAt (zeroGaussPolarAngle 1 1 0 α₀) (-1 / 2) 0 := by
    have h0_mem' :
        (0 : ℝ) ∈ zeroGaussOpenInterval (zeroGaussDriftParam 1 1 0) (1 ^ 2 + 1 ^ 2) := by
      rw [ha, show (1 : ℝ) ^ 2 + 1 ^ 2 = (2 : ℝ) by norm_num]
      exact h0_mem
    have h := hasDerivAt_zeroGaussPolarAngle (x₀ := 1) (y₀ := 1) (θ₀ := 0) (α₀ := α₀) (t := 0)
      hr₀ h0_mem'
    convert h using 1
    rw [ha, hε, zeroGaussG_def, zeroGaussRadicand_def]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hαPlus_deriv : HasDerivAt αPlus (1 / 2) 0 := by
    have hp := hasDerivAt_zeroGaussAnglePrimitive (a := 2) (r₀Sq := 2) (t := 0)
      two_ne_zero (by norm_num) h0_mem
    have h1 := (hp.sub (hasDerivAt_const 0 (zeroGaussAnglePrimitive 2 2 0))).const_add α₀
    convert h1 using 1
    rw [zeroGaussG_def, zeroGaussRadicand_def]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hderiv_true : deriv (zeroGaussPolarAngle 1 1 0 α₀) 0 = -1 / 2 := hα_true_deriv.deriv
  have hderiv_plus : deriv αPlus 0 = 1 / 2 := hαPlus_deriv.deriv
  have hderiv_ne : deriv (zeroGaussPolarAngle 1 1 0 α₀) 0 ≠ deriv αPlus 0 := by
    rw [hderiv_true, hderiv_plus]; norm_num
  have hinit := zeroGaussInitAngle_cos_sin hr₀
  have hr₀_eq : (1 : ℝ) ^ 2 + 1 ^ 2 = 2 := by norm_num
  have hcos_α₀ : Real.sqrt 2 * Real.cos α₀ = 1 := by
    have h1 := hinit.1.symm
    rwa [hr₀_eq] at h1
  have hsin_α₀ : Real.sqrt 2 * Real.sin α₀ = 1 := by
    have h2 := hinit.2.symm
    rwa [hr₀_eq] at h2
  have hr_deriv : HasDerivAt (fun t ↦ Real.sqrt (2 * t + 2)) (1 / Real.sqrt 2) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t + 2) 2 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).add (hasDerivAt_const 0 2)
      change HasDerivAt (fun t : ℝ ↦ 2 * t + 2) (2 * 1 + 0) 0 at h1
      simpa using h1
    have hsq := hlin.sqrt (by norm_num : (2 : ℝ) * 0 + 2 ≠ 0)
    convert hsq using 1
    ring
  have hαPlus0 : αPlus 0 = α₀ := by simp [αPlus]
  have hyPlus_deriv : HasDerivAt yPlus 1 0 := by
    have hsin_d := (Real.hasDerivAt_sin (αPlus 0)).comp 0 hαPlus_deriv
    have hmul := hr_deriv.mul hsin_d
    change HasDerivAt yPlus _ 0 at hmul
    convert hmul using 1
    simp only [Function.comp_apply, hαPlus0, mul_zero, zero_add]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    symm
    calc (1 / Real.sqrt 2) * Real.sin α₀ + Real.sqrt 2 * (Real.cos α₀ * (1 / 2))
        = (Real.sqrt 2 * Real.sin α₀) / (Real.sqrt 2 ^ 2) +
            (Real.sqrt 2 * Real.cos α₀) / 2 := by field_simp [hsqrt2_ne]
      _ = 1 / 2 + 1 / 2 := by
          rw [hsin_α₀, hcos_α₀, Real.sq_sqrt (by norm_num)]
      _ = 1 := by norm_num
  have hyPlus0 : deriv yPlus 0 = 1 := hyPlus_deriv.deriv
  have hyPlus_ne : deriv yPlus 0 ≠ Real.sin 0 := by rw [hyPlus0, Real.sin_zero]; norm_num
  have hθ0 : zeroGaussSolTheta 1 1 0 0 = 0 :=
    (zeroGaussSol_init (x₀ := 1) (y₀ := 1) (θ₀ := 0) (by norm_num)).2.2
  have hnot_sing : ¬ IsFlatE2ZeroGauss xPlus yPlus (zeroGaussSolTheta 1 1 0) {(0 : ℝ)} := by
    intro hsol
    have hy := ((isFlatE2ZeroGauss_iff _ _ _ _).mp hsol 0 rfl).2.1
    rw [hθ0, Real.sin_zero] at hy
    have heq := hy.deriv
    linarith
  have hnot_open :
      ¬ IsFlatE2ZeroGauss xPlus yPlus (zeroGaussSolTheta 1 1 0) (zeroGaussOpenInterval 2 2) := by
    intro hsol
    have hy := ((isFlatE2ZeroGauss_iff _ _ _ _).mp hsol 0 h0_mem).2.1
    rw [hθ0, Real.sin_zero] at hy
    have heq := hy.deriv
    linarith
  exact ⟨ha, hε, hderiv_true, hderiv_plus, hderiv_ne, hyPlus0, hyPlus_ne, hnot_sing, hnot_open⟩

/-- Counterexamples showing that `\arctan(y_0 / x_0)` in `(at)` (`main.tex:819–820`) fails for
`x_0 \le 0`, whereas `zeroGaussInitAngle` recovers `(x_0, y_0)` everywhere on
`\mathbb{R}^2 \setminus \{(0, 0)\}`:
- at `(-1, 0)`, `\arctan(0 / (-1)) = 0` yields `(1, 0) \ne (-1, 0)`;
- at `(0, 1)`, totalized `\arctan(1 / 0) = 0` yields `(1, 0) \ne (0, 1)`. -/
theorem zeroGauss_initAngle_arctan_erratum :
    Real.arctan ((0 : ℝ) / (-1)) = 0 ∧
      Real.sqrt ((-1 : ℝ) ^ 2 + 0 ^ 2) * Real.cos (Real.arctan ((0 : ℝ) / (-1))) = 1 ∧
      Real.sqrt ((-1 : ℝ) ^ 2 + 0 ^ 2) * Real.cos (Real.arctan ((0 : ℝ) / (-1))) ≠ -1 ∧
      (Real.sqrt ((-1 : ℝ) ^ 2 + 0 ^ 2) * Real.cos (zeroGaussInitAngle (-1) 0) = -1 ∧
        Real.sqrt ((-1 : ℝ) ^ 2 + 0 ^ 2) * Real.sin (zeroGaussInitAngle (-1) 0) = 0) ∧
      Real.arctan ((1 : ℝ) / 0) = 0 ∧
      Real.sqrt ((0 : ℝ) ^ 2 + 1 ^ 2) * Real.sin (Real.arctan ((1 : ℝ) / 0)) = 0 ∧
      Real.sqrt ((0 : ℝ) ^ 2 + 1 ^ 2) * Real.sin (Real.arctan ((1 : ℝ) / 0)) ≠ 1 ∧
      (Real.sqrt ((0 : ℝ) ^ 2 + 1 ^ 2) * Real.cos (zeroGaussInitAngle 0 1) = 0 ∧
        Real.sqrt ((0 : ℝ) ^ 2 + 1 ^ 2) * Real.sin (zeroGaussInitAngle 0 1) = 1) := by
  have h1 := zeroGaussInitAngle_cos_sin (x₀ := -1) (y₀ := 0) (by norm_num)
  have h2 := zeroGaussInitAngle_cos_sin (x₀ := 0) (y₀ := 1) (by norm_num)
  refine ⟨by simp, by simp, by simp; norm_num, ⟨h1.1.symm, h1.2.symm⟩,
    by simp, by simp, by simp, ⟨h2.1.symm, h2.2.symm⟩⟩

end ZeroGaussAngleDiscrepancies

/-! ### 9. Section 7, `main.tex:820`: Polar Angle Antiderivative Factor in `(at)` -/

section ZeroGaussPrimitiveFactor

/-- The antiderivative term printed in eq. `(at)` (`main.tex:820`) with factor `1 / (2a)` instead
of `1 / a`: `\frac{\mathrm{sgn}(a\tau + r_0^2)}{2a}(g(\tau) - a\,\mathrm{arccot}(a / g(\tau)))`.
-/
def printedZeroGaussAnglePrimitive (a r₀Sq τ : ℝ) : ℝ :=
  (TauCeti.realSign (a * τ + r₀Sq) / (2 * a)) *
    (zeroGaussG a r₀Sq τ - a * Real.arccot (a / zeroGaussG a r₀Sq τ))

theorem printedZeroGaussAnglePrimitive_def (a r₀Sq τ : ℝ) :
    printedZeroGaussAnglePrimitive a r₀Sq τ =
      (TauCeti.realSign (a * τ + r₀Sq) / (2 * a)) *
        (zeroGaussG a r₀Sq τ - a * Real.arccot (a / zeroGaussG a r₀Sq τ)) := by
  unfold printedZeroGaussAnglePrimitive; rfl

/-- `printedZeroGaussAnglePrimitive` equals one half of the repaired `zeroGaussAnglePrimitive`. -/
theorem printedZeroGaussAnglePrimitive_eq_half (a r₀Sq τ : ℝ) :
    printedZeroGaussAnglePrimitive a r₀Sq τ = (1 / 2) * zeroGaussAnglePrimitive a r₀Sq τ := by
  rw [printedZeroGaussAnglePrimitive_def, zeroGaussAnglePrimitive_def]
  ring

/-- The printed primitive `(at)` differentiates to half the integrand `g(t) / (4 |a t + r_0^2|)`
rather than `g(t) / (2 |a t + r_0^2|)`. -/
theorem hasDerivAt_printedZeroGaussAnglePrimitive {a r₀Sq t : ℝ}
    (ha : a ≠ 0) (hr : 0 < r₀Sq) (ht : t ∈ zeroGaussOpenInterval a r₀Sq) :
    HasDerivAt (printedZeroGaussAnglePrimitive a r₀Sq)
      (zeroGaussG a r₀Sq t / (4 * |a * t + r₀Sq|)) t := by
  have hfun : printedZeroGaussAnglePrimitive a r₀Sq =
      fun τ ↦ (1 / 2) * zeroGaussAnglePrimitive a r₀Sq τ :=
    funext fun τ ↦ printedZeroGaussAnglePrimitive_eq_half a r₀Sq τ
  rw [hfun]
  have h := (hasDerivAt_zeroGaussAnglePrimitive ha hr ht).const_mul (1 / 2 : ℝ)
  convert h using 1
  ring

/-- Concrete discrepancy witness for eq. `(at)` (`main.tex:820`) at `(a, r_0^2) = (1, 1)`:
at `t = 0`, the derivative of the printed expression is `\sqrt{3} / 4` rather than `\sqrt{3} / 2`,
and on `[0, 1]` the definite increment of the printed expression differs from the true polar angle
increment `zeroGaussAnglePrimitive 1 1 1 - zeroGaussAnglePrimitive 1 1 0`. -/
theorem printedZeroGaussAnglePrimitive_erratum_ne :
    deriv (printedZeroGaussAnglePrimitive 1 1) 0 = Real.sqrt 3 / 4 ∧
      deriv (zeroGaussAnglePrimitive 1 1) 0 = Real.sqrt 3 / 2 ∧
      deriv (printedZeroGaussAnglePrimitive 1 1) 0 ≠ deriv (zeroGaussAnglePrimitive 1 1) 0 ∧
      printedZeroGaussAnglePrimitive 1 1 1 - printedZeroGaussAnglePrimitive 1 1 0 ≠
        zeroGaussAnglePrimitive 1 1 1 - zeroGaussAnglePrimitive 1 1 0 := by
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ zeroGaussOpenInterval (1 : ℝ) 1 := fun t ht ↦ by
    rw [mem_zeroGaussOpenInterval_iff_radicand_pos zero_lt_one, zeroGaussRadicand_def]
    linarith [ht.1]
  have h0 : (0 : ℝ) ∈ zeroGaussOpenInterval (1 : ℝ) 1 := hmem 0 ⟨le_rfl, zero_le_one⟩
  have hd_print : deriv (printedZeroGaussAnglePrimitive 1 1) 0 = Real.sqrt 3 / 4 := by
    rw [(hasDerivAt_printedZeroGaussAnglePrimitive one_ne_zero zero_lt_one h0).deriv,
      zeroGaussG_def, zeroGaussRadicand_def]
    norm_num
  have hd_true : deriv (zeroGaussAnglePrimitive 1 1) 0 = Real.sqrt 3 / 2 := by
    rw [(hasDerivAt_zeroGaussAnglePrimitive one_ne_zero zero_lt_one h0).deriv,
      zeroGaussG_def, zeroGaussRadicand_def]
    norm_num
  have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hder_ne : deriv (printedZeroGaussAnglePrimitive 1 1) 0 ≠
      deriv (zeroGaussAnglePrimitive 1 1) 0 := by
    rw [hd_print, hd_true]
    intro heq
    have hmul : Real.sqrt 3 = 2 * Real.sqrt 3 := by linarith
    exact hsq3_ne (by linarith)
  have hinc_pos : 0 < zeroGaussAnglePrimitive 1 1 1 - zeroGaussAnglePrimitive 1 1 0 := by
    have hd_all : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (zeroGaussAnglePrimitive 1 1)
          (zeroGaussG 1 1 t / (2 * |1 * t + 1|)) t :=
      fun t ht ↦ hasDerivAt_zeroGaussAnglePrimitive one_ne_zero zero_lt_one (hmem t ht)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (zeroGaussAnglePrimitive 1 1)
      (fun t ↦ zeroGaussG 1 1 t / (2 * |1 * t + 1|)) zero_lt_one
      (fun t ht ↦ (hd_all t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd_all t (Set.Ioo_subset_Icc_self ht))
    rw [sub_zero, div_one] at hslope
    have hrad : 0 < zeroGaussRadicand 1 1 c :=
      (mem_zeroGaussOpenInterval_iff_radicand_pos zero_lt_one).mp
        (hmem c (Set.Ioo_subset_Icc_self hc))
    have hlin : 0 < (1 : ℝ) * c + 1 := by linarith [hc.1]
    have hg : 0 < zeroGaussG 1 1 c := by
      rw [zeroGaussG_def]
      exact Real.sqrt_pos.mpr hrad
    have hderiv_pos : 0 < zeroGaussG 1 1 c / (2 * |1 * c + 1|) := by
      rw [abs_of_pos hlin]
      positivity
    linarith
  have hinc_ne : printedZeroGaussAnglePrimitive 1 1 1 - printedZeroGaussAnglePrimitive 1 1 0 ≠
      zeroGaussAnglePrimitive 1 1 1 - zeroGaussAnglePrimitive 1 1 0 := by
    rw [printedZeroGaussAnglePrimitive_eq_half 1 1 1, printedZeroGaussAnglePrimitive_eq_half 1 1 0]
    intro heq
    linarith
  exact ⟨hd_print, hd_true, hder_ne, hinc_ne⟩

end ZeroGaussPrimitiveFactor

end Papers.arxiv_2307_14716
