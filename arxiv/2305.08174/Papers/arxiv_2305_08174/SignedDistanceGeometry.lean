module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yesom Park, Chang hoon Song, Jooyoung Hahn,
   Myungjoo Kang, "ReSDF: Redistancing Implicit Surfaces using Neural Networks",
   arXiv:2305.08174 (v1), https://arxiv.org/abs/2305.08174v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Papers.arxiv_2305_08174.Defs

import PaperLib.Geometry.Euclidean.FedererReach
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Signed Distance Geometry: Closest-Point Projection and Constant-Gradient Rays

This module formalizes the geometric properties of the signed distance function used in Park, Song,
Hahn, and Kang, *ReSDF: Redistancing Implicit Surfaces using Neural Networks*
(`arXiv:2305.08174v1`), Section 3.2 and Appendix B, under standard Lean axioms:

1. **Differentiability of unsigned distance**: exact characterization of `DifferentiableAt` for
   `Metric.infDist · Γ` via `Metric.unpSet Γ`, exact gradient formula, unit gradient norm off `Γ`,
   and uniqueness of the metric projection `x - d(x, Γ) • ∇ d(·, Γ)(x)`.
2. **Closest-point projection of the signed distance function** (`prop:SDF`, `eq:condition1`,
   `eq:back_to_interface`): a.e. differentiability via Rademacher's theorem, differentiability and
   eikonal norm off `Γ`, identification of `EuclideanGeometry.closestPointMap (signedDistance φ Γ)`
   with the unique metric projection onto `Γ`, and the interface pullback equivalence.
3. **Constant gradient along signed normal rays** (`prop:HJB`, `eq:condition2`, `appen:prop2`):
   `normalRaySigned`, convex-combination reduction to `Metric.metricProjSet_combo_eq_singleton`,
   sign invariance via the intermediate value theorem, sharp ray-in-domain constant-gradient
   theorem, convex-domain `proposition_hjb`, and the `η`-step corollary for `lossRS`.

## Source correspondence

Compiled source: `main.tex` and `appendix.tex`
(`arXiv:2305.08174v1`):

- `\label{prop:SDF}`, `\label{eq:condition1}` (`main.tex:333-339`): `proposition_sdf`,
  `ae_differentiableAt_signedDistance`, `metricProjSet_eq_singleton_closestPointMap_signedDistance`,
  `closestPointMap_signedDistance_eq_nearestPointProj`.
- `\label{eq:back_to_interface}` (`main.tex:342`): `back_to_interface_iff`,
  `phi_closestPointMap_signedDistance_eq_zero`.
- `\label{prop:HJB}`, `\label{appen:prop2}` (`main.tex:352-357`,
  `appendix.tex:50-78`): `normalRaySigned`, `signedDistance_normalRaySigned`,
  `differentiableAt_and_gradient_signedDistance_normalRaySigned`, `proposition_hjb`,
  `gradient_signedDistance_eta_step`.

## Formalization Notes

Proposition 2 (`prop:HJB`, `main.tex:352-357`) requires the normal ray segment from `x` toward its
closest point on `Γ` to remain inside `Ω` (automatically satisfied when `Ω` is convex); both the
sharp ray-in-domain form and the convex-domain form are proved here.
-/

public section

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2305_08174

private lemma realSign_mul_abs (a : ℝ) : Real.sign a * |a| = a := by
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  · simp
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]

private lemma pos_of_sign_eq_one {a : ℝ} (h : Real.sign a = 1) : 0 < a := by
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg] at h; norm_num at h
  · rw [Real.sign_zero] at h; norm_num at h
  · exact hpos

private lemma neg_of_sign_eq_neg_one {a : ℝ} (h : Real.sign a = -1) : a < 0 := by
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · exact hneg
  · rw [Real.sign_zero] at h; norm_num at h
  · rw [Real.sign_of_pos hpos] at h; norm_num at h

/-! ### Part 1: Differentiability Characterization of Unsigned Distance -/

section UnsignedDistance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a unique-nearest-point locus point $x \notin \Gamma$ of a nonempty closed subset $\Gamma$,
$d(\cdot, \Gamma)$ has gradient $d(x, \Gamma)^{-1} (x - \pi_\Gamma(x))$. -/
theorem hasGradientAt_infDist_of_mem_unpSet [ProperSpace E] {Γ : Set E} (hΓ_ne : Γ.Nonempty)
    (hΓ_cl : IsClosed Γ) {x : E} (hx : x ∈ Metric.unpSet Γ) (hxΓ : x ∉ Γ) :
    HasGradientAt (fun y ↦ Metric.infDist y Γ)
      ((Metric.infDist x Γ)⁻¹ • (x - Metric.nearestPointProj Γ x)) x := by
  have hdual : InnerProductSpace.toDual ℝ E ((2 : ℝ) • (x - Metric.nearestPointProj Γ x)) =
      (2 : ℝ) • innerSL ℝ (x - Metric.nearestPointProj Γ x) := by
    ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hsq_grad : HasGradientAt (fun y ↦ Metric.infDist y Γ ^ 2)
      ((2 : ℝ) • (x - Metric.nearestPointProj Γ x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, hdual]
    exact Metric.hasFDerivAt_infDist_sq hΓ_ne hΓ_cl hx
  have hd_pos : 0 < Metric.infDist x Γ := (hΓ_cl.notMem_iff_infDist_pos hΓ_ne).mp hxΓ
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (Metric.infDist x Γ ^ 2)))
      (Metric.infDist x Γ ^ 2) := Real.hasDerivAt_sqrt (pow_ne_zero 2 hd_pos.ne')
  have hcomp := hsqrt.comp_hasGradientAt (g := fun y ↦ Metric.infDist y Γ ^ 2) hsq_grad
  have hfun : (Real.sqrt ∘ fun y ↦ Metric.infDist y Γ ^ 2) = fun y ↦ Metric.infDist y Γ := by
    funext y; exact Real.sqrt_sq Metric.infDist_nonneg
  rw [hfun, Real.sqrt_sq Metric.infDist_nonneg, smul_smul] at hcomp
  convert hcomp using 1
  congr 1; field_simp [hd_pos.ne']

/-- Exact gradient formula for $d(\cdot, \Gamma)$ at $x \in \mathrm{Unp}(\Gamma) \setminus \Gamma$.
-/
theorem gradient_infDist_of_mem_unpSet [ProperSpace E] {Γ : Set E} (hΓ_ne : Γ.Nonempty)
    (hΓ_cl : IsClosed Γ) {x : E} (hx : x ∈ Metric.unpSet Γ) (hxΓ : x ∉ Γ) :
    gradient (fun y ↦ Metric.infDist y Γ) x =
      (Metric.infDist x Γ)⁻¹ • (x - Metric.nearestPointProj Γ x) :=
  (hasGradientAt_infDist_of_mem_unpSet hΓ_ne hΓ_cl hx hxΓ).gradient

/-- At $x \in \mathrm{Unp}(\Gamma) \setminus \Gamma$, the gradient of $d(\cdot, \Gamma)$ has unit
norm. -/
theorem norm_gradient_infDist_of_mem_unpSet [ProperSpace E] {Γ : Set E} (hΓ_ne : Γ.Nonempty)
    (hΓ_cl : IsClosed Γ) {x : E} (hx : x ∈ Metric.unpSet Γ) (hxΓ : x ∉ Γ) :
    ‖gradient (fun y ↦ Metric.infDist y Γ) x‖ = 1 := by
  have hd_pos : 0 < Metric.infDist x Γ := (hΓ_cl.notMem_iff_infDist_pos hΓ_ne).mp hxΓ
  rw [gradient_infDist_of_mem_unpSet hΓ_ne hΓ_cl hx hxΓ, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm,
    Metric.dist_nearestPointProj_of_mem_unpSet hx, inv_mul_cancel₀ hd_pos.ne']

/-- Whenever $d(\cdot, \Gamma)$ is differentiable at $x$, every nearest point
$p \in \Pi_\Gamma(x)$ satisfies $p = x - d(x, \Gamma)\,\nabla d(\cdot, \Gamma)(x)$. -/
theorem eq_closestPointMap_infDist_of_mem_metricProjSet [CompleteSpace E] {Γ : Set E} {x p : E}
    (hdiff : DifferentiableAt ℝ (fun y ↦ Metric.infDist y Γ) x)
    (hp : p ∈ Metric.metricProjSet Γ x) :
    p = x - Metric.infDist x Γ • gradient (fun y ↦ Metric.infDist y Γ) x := by
  obtain ⟨hpΓ, hdist⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp
  have hmin : IsLocalMin (fun z ↦ ‖z - p‖ ^ 2 - Metric.infDist z Γ ^ 2) x := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have hx0 : ‖x - p‖ ^ 2 - Metric.infDist x Γ ^ 2 = 0 := by rw [← dist_eq_norm, hdist, sub_self]
    have hz : Metric.infDist z Γ ≤ ‖z - p‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hpΓ
    have hz_sq : Metric.infDist z Γ ^ 2 ≤ ‖z - p‖ ^ 2 := by
      have := Metric.infDist_nonneg (x := z) (s := Γ); gcongr
    linarith
  have hd_sq_grad : HasGradientAt (fun z ↦ Metric.infDist z Γ ^ 2)
      ((2 * Metric.infDist x Γ) • gradient (fun y ↦ Metric.infDist y Γ) x) x := by
    have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * Metric.infDist x Γ) (Metric.infDist x Γ) := by
      simpa [pow_one] using hasDerivAt_pow 2 (Metric.infDist x Γ)
    exact hpow.comp_hasGradientAt (g := fun y ↦ Metric.infDist y Γ) hdiff.hasGradientAt
  have heq_dual : InnerProductSpace.toDual ℝ E ((2 : ℝ) • (x - p)) =
      InnerProductSpace.toDual ℝ E
        ((2 * Metric.infDist x Γ) • gradient (fun y ↦ Metric.infDist y Γ) x) :=
    sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero
      ((TauCeti.hasGradientAt_norm_sq_sub p x).hasFDerivAt.sub hd_sq_grad.hasFDerivAt))
  have heq : (2 : ℝ) • (x - p) =
      (2 : ℝ) • (Metric.infDist x Γ • gradient (fun y ↦ Metric.infDist y Γ) x) := by
    simpa [mul_smul] using (InnerProductSpace.toDual ℝ E).injective heq_dual
  have hxp : x - p = Metric.infDist x Γ • gradient (fun y ↦ Metric.infDist y Γ) x :=
    smul_right_injective E (two_ne_zero' ℝ) heq
  exact eq_sub_of_add_eq' (by rw [← hxp]; abel)

/-- If $d(\cdot, \Gamma)$ is differentiable at $x$, then $\Pi_\Gamma(x)$ is the singleton
$\{x - d(x, \Gamma)\,\nabla d(\cdot, \Gamma)(x)\}$. -/
theorem metricProjSet_eq_singleton_closestPointMap_infDist [ProperSpace E] {Γ : Set E}
    (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ) {x : E}
    (hdiff : DifferentiableAt ℝ (fun y ↦ Metric.infDist y Γ) x) :
    Metric.metricProjSet Γ x =
      {x - Metric.infDist x Γ • gradient (fun y ↦ Metric.infDist y Γ) x} := by
  obtain ⟨p, hp⟩ := Metric.metricProjSet_nonempty hΓ_ne hΓ_cl x
  have hp_eq := eq_closestPointMap_infDist_of_mem_metricProjSet hdiff hp
  ext q
  simp only [mem_singleton_iff]
  exact ⟨fun hq ↦ eq_closestPointMap_infDist_of_mem_metricProjSet hdiff hq,
    fun hq ↦ by rwa [hq, ← hp_eq]⟩

/-- Differentiability of $d(\cdot, \Gamma)$ at $x$ implies $x \in \mathrm{Unp}(\Gamma)$. -/
theorem mem_unpSet_of_differentiableAt_infDist [ProperSpace E] {Γ : Set E} (hΓ_ne : Γ.Nonempty)
    (hΓ_cl : IsClosed Γ) {x : E} (hdiff : DifferentiableAt ℝ (fun y ↦ Metric.infDist y Γ) x) :
    x ∈ Metric.unpSet Γ := by
  rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
  refine ⟨x - Metric.infDist x Γ • gradient (fun y ↦ Metric.infDist y Γ) x, ?_,
    fun _ hq ↦ eq_closestPointMap_infDist_of_mem_metricProjSet hdiff hq⟩
  rw [metricProjSet_eq_singleton_closestPointMap_infDist hΓ_ne hΓ_cl hdiff]
  exact mem_singleton _

/-- At any differentiability point of $d(\cdot, \Gamma)$,
$x - d(x, \Gamma)\,\nabla d(\cdot, \Gamma)(x) = \pi_\Gamma(x)$. -/
theorem closestPointMap_infDist_eq_nearestPointProj [ProperSpace E] {Γ : Set E}
    (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ) {x : E}
    (hdiff : DifferentiableAt ℝ (fun y ↦ Metric.infDist y Γ) x) :
    x - Metric.infDist x Γ • gradient (fun y ↦ Metric.infDist y Γ) x =
      Metric.nearestPointProj Γ x :=
  (eq_closestPointMap_infDist_of_mem_metricProjSet hdiff
    (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet
      (mem_unpSet_of_differentiableAt_infDist hΓ_ne hΓ_cl hdiff))).symm

/-- Off $\Gamma$, differentiability of $d(\cdot, \Gamma)$ at $x$ implies
$\|\nabla d(\cdot, \Gamma)(x)\| = 1$. -/
theorem norm_gradient_infDist_of_differentiableAt [ProperSpace E] {Γ : Set E} (hΓ_ne : Γ.Nonempty)
    (hΓ_cl : IsClosed Γ) {x : E} (hdiff : DifferentiableAt ℝ (fun y ↦ Metric.infDist y Γ) x)
    (hxΓ : x ∉ Γ) : ‖gradient (fun y ↦ Metric.infDist y Γ) x‖ = 1 :=
  norm_gradient_infDist_of_mem_unpSet hΓ_ne hΓ_cl
    (mem_unpSet_of_differentiableAt_infDist hΓ_ne hΓ_cl hdiff) hxΓ

/-- Off a nonempty closed set $\Gamma$, $d(\cdot, \Gamma)$ is differentiable at $x$ if and only if
$x \in \mathrm{Unp}(\Gamma)$. -/
theorem differentiableAt_infDist_iff_mem_unpSet [ProperSpace E] {Γ : Set E} (hΓ_ne : Γ.Nonempty)
    (hΓ_cl : IsClosed Γ) {x : E} (hxΓ : x ∉ Γ) :
    DifferentiableAt ℝ (fun y ↦ Metric.infDist y Γ) x ↔ x ∈ Metric.unpSet Γ :=
  ⟨mem_unpSet_of_differentiableAt_infDist hΓ_ne hΓ_cl,
    fun hx ↦ (hasGradientAt_infDist_of_mem_unpSet hΓ_ne hΓ_cl hx hxΓ).differentiableAt⟩

end UnsignedDistance

/-! ### Part 2: Closest-Point Projection of the Signed Distance Function (`prop:SDF`) -/

section SignedDistanceAEMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- On an open domain $\Omega$, the signed distance function is differentiable almost everywhere
on $\Omega$ with respect to any additive Haar measure. -/
theorem ae_differentiableAt_signedDistance {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) (hsub : zeroLevelSet Ω φ ⊆ Γ) :
    ∀ᵐ x ∂μ, x ∈ Ω → DifferentiableAt ℝ (signedDistance φ Γ) x :=
  (locallyLipschitzOn_signedDistance hΩ hφ hsub).ae_differentiableAt_of_mem hΩ

/-- The nondifferentiability locus of `signedDistance φ Γ` inside an open domain $\Omega$ has
additive Haar measure zero. -/
theorem measure_not_differentiableAt_signedDistance {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) (hsub : zeroLevelSet Ω φ ⊆ Γ) :
    μ {x ∈ Ω | ¬ DifferentiableAt ℝ (signedDistance φ Γ) x} = 0 := by
  have hae := ae_differentiableAt_signedDistance (μ := μ) hΩ hφ hsub
  rw [ae_iff] at hae
  convert hae using 2; ext x; simp

end SignedDistanceAEMeasure

section SignedDistanceLocal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- On a neighborhood of any point of $\Omega^+$, `signedDistance φ Γ` equals $d(\cdot, \Gamma)$.
-/
theorem signedDistance_eventuallyEq_infDist_of_pos {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) {x : E} (hxΩ : x ∈ Ω) (hx : 0 < φ x) :
    signedDistance φ Γ =ᶠ[𝓝 x] fun y ↦ Metric.infDist y Γ := by
  filter_upwards [(isOpen_outerRegion hΩ hφ).mem_nhds (mem_outerRegion_iff.mpr ⟨hxΩ, hx⟩)] with y hy
  exact signedDistance_of_pos (mem_outerRegion_iff.mp hy).2

omit [InnerProductSpace ℝ E] in
/-- On a neighborhood of any point of $\Omega^-$, `signedDistance φ Γ` equals $-d(\cdot, \Gamma)$.
-/
theorem signedDistance_eventuallyEq_neg_infDist_of_neg {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) {x : E} (hxΩ : x ∈ Ω) (hx : φ x < 0) :
    signedDistance φ Γ =ᶠ[𝓝 x] fun y ↦ -Metric.infDist y Γ := by
  filter_upwards [(isOpen_innerRegion hΩ hφ).mem_nhds (mem_innerRegion_iff.mpr ⟨hxΩ, hx⟩)] with y hy
  exact signedDistance_of_neg (mem_innerRegion_iff.mp hy).2

/-- At any point of $\Omega^+$, `HasGradientAt` for `signedDistance φ Γ` agrees with that of
$d(\cdot, \Gamma)$. -/
theorem hasGradientAt_signedDistance_iff_of_pos [CompleteSpace E] {Ω Γ : Set E} {φ : E → ℝ}
    (hΩ : IsOpen Ω) (hφ : ContinuousOn φ Ω) {x g : E} (hxΩ : x ∈ Ω) (hx : 0 < φ x) :
    HasGradientAt (signedDistance φ Γ) g x ↔ HasGradientAt (fun y ↦ Metric.infDist y Γ) g x := by
  have heq := signedDistance_eventuallyEq_infDist_of_pos (Γ := Γ) hΩ hφ hxΩ hx
  exact heq.hasGradientAtFilter_iff heq.self_of_nhds rfl

/-- At any point of $\Omega^-$, `HasGradientAt` for `signedDistance φ Γ` agrees with that of
$-d(\cdot, \Gamma)$. -/
theorem hasGradientAt_signedDistance_iff_of_neg [CompleteSpace E] {Ω Γ : Set E} {φ : E → ℝ}
    (hΩ : IsOpen Ω) (hφ : ContinuousOn φ Ω) {x g : E} (hxΩ : x ∈ Ω) (hx : φ x < 0) :
    HasGradientAt (signedDistance φ Γ) g x ↔ HasGradientAt (fun y ↦ -Metric.infDist y Γ) g x := by
  have heq := signedDistance_eventuallyEq_neg_infDist_of_neg (Γ := Γ) hΩ hφ hxΩ hx
  exact heq.hasGradientAtFilter_iff heq.self_of_nhds rfl

/-- In $\Omega^+$, $\nabla u(x) = \nabla d(\cdot, \Gamma)(x)$. -/
theorem gradient_signedDistance_of_pos [CompleteSpace E] {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) {x : E} (hxΩ : x ∈ Ω) (hx : 0 < φ x) :
    gradient (signedDistance φ Γ) x = gradient (fun y ↦ Metric.infDist y Γ) x := by
  have heq := signedDistance_eventuallyEq_infDist_of_pos (Γ := Γ) hΩ hφ hxΩ hx
  simp only [gradient, heq.fderiv_eq]

/-- In $\Omega^-$, $\nabla u(x) = -\nabla d(\cdot, \Gamma)(x)$. -/
theorem gradient_signedDistance_of_neg [CompleteSpace E] {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) {x : E} (hxΩ : x ∈ Ω) (hx : φ x < 0) :
    gradient (signedDistance φ Γ) x = -gradient (fun y ↦ Metric.infDist y Γ) x := by
  have heq := signedDistance_eventuallyEq_neg_infDist_of_neg (Γ := Γ) hΩ hφ hxΩ hx
  have hf : gradient (signedDistance φ Γ) x = gradient (fun y ↦ -Metric.infDist y Γ) x := by
    simp only [gradient, heq.fderiv_eq]
  rw [hf]; exact TauCeti.gradient_neg (f := fun y ↦ Metric.infDist y Γ) (x := x)

/-- Off $\Gamma$, `signedDistance φ Γ` is differentiable at $x \in \Omega$ if and only if
$x \in \mathrm{Unp}(\Gamma)$. -/
theorem differentiableAt_signedDistance_iff_mem_unpSet [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ}
    (hΩ : IsOpen Ω) (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    (hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0) {x : E} (hxΩ : x ∈ Ω) (hxΓ : x ∉ Γ) :
    DifferentiableAt ℝ (signedDistance φ Γ) x ↔ x ∈ Metric.unpSet Γ := by
  rcases lt_or_gt_of_ne (fun h0 ↦ hxΓ ((hΓ_iff x hxΩ).mpr h0)) with hneg | hpos
  · have heq := signedDistance_eventuallyEq_neg_infDist_of_neg (Γ := Γ) hΩ hφ hxΩ hneg
    have hneg_iff : DifferentiableAt ℝ (fun y ↦ -Metric.infDist y Γ) x ↔
        DifferentiableAt ℝ (fun y ↦ Metric.infDist y Γ) x :=
      ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
    rw [heq.differentiableAt_iff, hneg_iff, differentiableAt_infDist_iff_mem_unpSet hΓ_ne hΓ_cl hxΓ]
  · rw [(signedDistance_eventuallyEq_infDist_of_pos (Γ := Γ) hΩ hφ hxΩ hpos).differentiableAt_iff,
      differentiableAt_infDist_iff_mem_unpSet hΓ_ne hΓ_cl hxΓ]

/-- Off $\Gamma$, every differentiability point $x \in \Omega$ of the signed distance function
satisfies $\|\nabla u(x)\| = 1$. -/
theorem norm_gradient_signedDistance_eq_one [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ}
    (hΩ : IsOpen Ω) (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    (hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0) {x : E} (hxΩ : x ∈ Ω) (hxΓ : x ∉ Γ)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x) :
    ‖gradient (signedDistance φ Γ) x‖ = 1 := by
  have hx_unp := (differentiableAt_signedDistance_iff_mem_unpSet
    hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hxΓ).mp hdiff
  rcases lt_or_gt_of_ne (fun h0 ↦ hxΓ ((hΓ_iff x hxΩ).mpr h0)) with hneg | hpos
  · rw [gradient_signedDistance_of_neg hΩ hφ hxΩ hneg, norm_neg]
    exact norm_gradient_infDist_of_mem_unpSet hΓ_ne hΓ_cl hx_unp hxΓ
  · rw [gradient_signedDistance_of_pos hΩ hφ hxΩ hpos]
    exact norm_gradient_infDist_of_mem_unpSet hΓ_ne hΓ_cl hx_unp hxΓ

/-- At any differentiability point $x \in \Omega$ of `signedDistance φ Γ`, the metric projection
set $\Pi_\Gamma(x)$ is the singleton $\{x - u(x)\,\nabla u(x)\}$. -/
theorem metricProjSet_eq_singleton_closestPointMap_signedDistance [ProperSpace E] {Ω Γ : Set E}
    {φ : E → ℝ} (hΩ : IsOpen Ω) (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    (hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x) :
    Metric.metricProjSet Γ x = {EuclideanGeometry.closestPointMap (signedDistance φ Γ) x} := by
  rw [EuclideanGeometry.closestPointMap_def]
  rcases lt_trichotomy (φ x) 0 with hneg | hzero | hpos
  · have hdiff_d : DifferentiableAt ℝ (fun y ↦ Metric.infDist y Γ) x := by
      simpa using ((signedDistance_eventuallyEq_neg_infDist_of_neg
        (Γ := Γ) hΩ hφ hxΩ hneg).differentiableAt_iff.mp hdiff).neg
    rw [signedDistance_of_neg hneg, gradient_signedDistance_of_neg hΩ hφ hxΩ hneg, smul_neg,
      neg_smul, neg_neg]
    exact metricProjSet_eq_singleton_closestPointMap_infDist hΓ_ne hΓ_cl hdiff_d
  · rw [signedDistance_of_zero hzero, zero_smul, sub_zero]
    exact Metric.metricProjSet_eq_singleton_of_mem ((hΓ_iff x hxΩ).mpr hzero)
  · have hdiff_d := (signedDistance_eventuallyEq_infDist_of_pos
      (Γ := Γ) hΩ hφ hxΩ hpos).differentiableAt_iff.mp hdiff
    rw [signedDistance_of_pos hpos, gradient_signedDistance_of_pos hΩ hφ hxΩ hpos]
    exact metricProjSet_eq_singleton_closestPointMap_infDist hΓ_ne hΓ_cl hdiff_d

/-- At any differentiability point $x \in \Omega$ of `signedDistance φ Γ`,
`EuclideanGeometry.closestPointMap (signedDistance φ Γ) x ∈ Metric.metricProjSet Γ x`. -/
theorem closestPointMap_signedDistance_mem_metricProjSet [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ}
    (hΩ : IsOpen Ω) (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    (hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x) :
    EuclideanGeometry.closestPointMap (signedDistance φ Γ) x ∈ Metric.metricProjSet Γ x := by
  rw [metricProjSet_eq_singleton_closestPointMap_signedDistance hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff]
  exact mem_singleton _

/-- At any differentiability point $x \in \Omega$ of `signedDistance φ Γ`,
$x - u(x)\,\nabla u(x) \in \Gamma$. -/
theorem closestPointMap_signedDistance_mem [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ}
    (hΩ : IsOpen Ω) (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    (hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x) :
    EuclideanGeometry.closestPointMap (signedDistance φ Γ) x ∈ Γ :=
  Metric.metricProjSet_subset Γ x
    (closestPointMap_signedDistance_mem_metricProjSet hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff)

/-- At any differentiability point $x \in \Omega$ of `signedDistance φ Γ`,
$x - u(x)\,\nabla u(x) = \pi_\Gamma(x)$. -/
theorem closestPointMap_signedDistance_eq_nearestPointProj [ProperSpace E] {Ω Γ : Set E}
    {φ : E → ℝ} (hΩ : IsOpen Ω) (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    (hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x) :
    EuclideanGeometry.closestPointMap (signedDistance φ Γ) x = Metric.nearestPointProj Γ x := by
  have hmem :=
    Metric.nearestPointProj_mem_metricProjSet (Metric.metricProjSet_nonempty hΓ_ne hΓ_cl x)
  rw [metricProjSet_eq_singleton_closestPointMap_signedDistance
    hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff, mem_singleton_iff] at hmem
  exact hmem.symm

/-- Bundled closest-point and almost-everywhere differentiability theorem for the signed distance
function to a nonempty compact zero level set $\Gamma = \{x \in \Omega \mid \phi(x) = 0\}$. -/
theorem proposition_sdf [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) (hΓ_comp : IsCompact Γ) (hΓ_ne : Γ.Nonempty)
    (hΓ_eq : Γ = zeroLevelSet Ω φ) :
    μ {x ∈ Ω | ¬ DifferentiableAt ℝ (signedDistance φ Γ) x} = 0 ∧
      ∀ x ∈ Ω, DifferentiableAt ℝ (signedDistance φ Γ) x →
        EuclideanGeometry.closestPointMap (signedDistance φ Γ) x ∈ Γ ∧
        EuclideanGeometry.closestPointMap (signedDistance φ Γ) x ∈ Metric.metricProjSet Γ x ∧
        Metric.metricProjSet Γ x =
          {EuclideanGeometry.closestPointMap (signedDistance φ Γ) x} := by
  have hΓ_cl : IsClosed Γ := hΓ_comp.isClosed
  have hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0 := fun y hy ↦ by
    rw [hΓ_eq, mem_zeroLevelSet_iff, and_iff_right hy]
  exact ⟨measure_not_differentiableAt_signedDistance hΩ hφ hΓ_eq.symm.subset, fun x hxΩ hdiff ↦
    ⟨closestPointMap_signedDistance_mem hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff,
      closestPointMap_signedDistance_mem_metricProjSet hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff,
      metricProjSet_eq_singleton_closestPointMap_signedDistance
        hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff⟩⟩

/-- Interface pullback equivalence: whenever $x - u(x)\,\nabla u(x) \in \Omega$ and
$\Gamma = \{y \in \Omega \mid \phi(y) = 0\}$, membership in $\Gamma$ is equivalent to
$\phi(x - u(x)\,\nabla u(x)) = 0$. -/
theorem back_to_interface_iff [CompleteSpace E] {Ω Γ : Set E} {φ u : E → ℝ}
    (hΓ_eq : Γ = zeroLevelSet Ω φ) {x : E} (hmem : x - u x • gradient u x ∈ Ω) :
    x - u x • gradient u x ∈ Γ ↔ φ (x - u x • gradient u x) = 0 := by
  rw [hΓ_eq, mem_zeroLevelSet_iff, and_iff_right hmem]

/-- At any differentiability point $x \in \Omega$ of `signedDistance φ Γ`, the level set function
vanishes at $x - u(x)\,\nabla u(x)$. -/
theorem phi_closestPointMap_signedDistance_eq_zero [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ}
    (hΩ : IsOpen Ω) (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    (hΓ_eq : Γ = zeroLevelSet Ω φ) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x) :
    φ (x - signedDistance φ Γ x • gradient (signedDistance φ Γ) x) = 0 := by
  have hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0 := fun y hy ↦ by
    rw [hΓ_eq, mem_zeroLevelSet_iff, and_iff_right hy]
  have hpΓ : x - signedDistance φ Γ x • gradient (signedDistance φ Γ) x ∈ Γ := by
    rw [← EuclideanGeometry.closestPointMap_def]
    exact closestPointMap_signedDistance_mem hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff
  exact (mem_zeroLevelSet_iff.mp (hΓ_eq.subset hpΓ)).2

end SignedDistanceLocal

/-! ### Part 3: Constant Gradient Along Signed Normal Rays (`prop:HJB`) -/

section SignedNormalRay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Signed normal ray $s(t) = x - t\,\mathrm{sgn}(u(x))\,\nabla u(x)$ emanating from $x$ toward
the zero level set of $u$. -/
noncomputable def normalRaySigned [CompleteSpace E] (u : E → ℝ) (x : E) (t : ℝ) : E :=
  x - (t * Real.sign (u x)) • gradient u x

lemma normalRaySigned_def [CompleteSpace E] (u : E → ℝ) (x : E) :
    normalRaySigned u x = fun t ↦ x - (t * Real.sign (u x)) • gradient u x := by rfl

lemma normalRaySigned_apply [CompleteSpace E] (u : E → ℝ) (x : E) (t : ℝ) :
    normalRaySigned u x t = x - (t * Real.sign (u x)) • gradient u x := by rfl

@[simp]
lemma normalRaySigned_zero [CompleteSpace E] (u : E → ℝ) (x : E) :
    normalRaySigned u x 0 = x := by
  simp [normalRaySigned_apply]

/-- Evaluating `normalRaySigned u x` at $t = \eta |u(x)|$ yields $x - \eta u(x)\,\nabla u(x)$. -/
lemma normalRaySigned_eq_eta [CompleteSpace E] (u : E → ℝ) (x : E) (η : ℝ) :
    normalRaySigned u x (η * |u x|) = x - (η * u x) • gradient u x := by
  rw [normalRaySigned_apply, mul_assoc, mul_comm |u x|, realSign_mul_abs]

/-- Whenever $u(x) \neq 0$, `normalRaySigned u x t` is the affine combination of
`EuclideanGeometry.closestPointMap u x` and $x$ with weights $t / |u(x)|$ and $1 - t / |u(x)|$.
-/
theorem normalRaySigned_eq_convexCombo [CompleteSpace E] {u : E → ℝ} {x : E} (hu : u x ≠ 0)
    (t : ℝ) :
    normalRaySigned u x t =
      (t / |u x|) • EuclideanGeometry.closestPointMap u x + (1 - t / |u x|) • x := by
  have habs : |u x| ≠ 0 := abs_ne_zero.mpr hu
  have hcoef : (t / |u x|) * u x = t * Real.sign (u x) := by
    calc (t / |u x|) * u x = (t / |u x|) * (Real.sign (u x) * |u x|) := by rw [realSign_mul_abs]
      _ = t * Real.sign (u x) := by field_simp [habs]
  rw [normalRaySigned_apply, EuclideanGeometry.closestPointMap_def, smul_sub, sub_smul, one_smul,
    smul_smul, hcoef]
  abel

private lemma normalRaySigned_sub_closestPointMap [CompleteSpace E] {u : E → ℝ} {x : E}
    (hu : u x ≠ 0) (t : ℝ) :
    normalRaySigned u x t - EuclideanGeometry.closestPointMap u x =
      (1 - t / |u x|) • (x - EuclideanGeometry.closestPointMap u x) := by
  rw [normalRaySigned_eq_convexCombo hu t]
  module

/-- Along $t \in [0, |u(x)|)$, the metric projection set onto $\Gamma$ remains the constant
singleton $\{x - u(x)\,\nabla u(x)\}$. -/
theorem metricProjSet_normalRaySigned [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    (hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) |signedDistance φ Γ x|) :
    Metric.metricProjSet Γ (normalRaySigned (signedDistance φ Γ) x t) =
      {EuclideanGeometry.closestPointMap (signedDistance φ Γ) x} := by
  have hu_pos : 0 < |signedDistance φ Γ x| := lt_of_le_of_lt ht.1 ht.2
  have hu_ne : signedDistance φ Γ x ≠ 0 := abs_pos.mp hu_pos
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [normalRaySigned_zero]
    exact metricProjSet_eq_singleton_closestPointMap_signedDistance
      hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff
  · have hp := closestPointMap_signedDistance_mem_metricProjSet hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff
    have hlam : 1 - t / |signedDistance φ Γ x| ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ((div_le_one hu_pos).mpr ht.2.le), sub_lt_self 1 (div_pos ht_pos hu_pos)⟩
    have hcombo : normalRaySigned (signedDistance φ Γ) x t =
        (1 - (1 - t / |signedDistance φ Γ x|)) •
          EuclideanGeometry.closestPointMap (signedDistance φ Γ) x +
          (1 - t / |signedDistance φ Γ x|) • x := by
      rw [sub_sub_cancel]; exact normalRaySigned_eq_convexCombo hu_ne t
    rw [hcombo]
    exact Metric.metricProjSet_combo_eq_singleton hp hlam

/-- Along $t \in [0, |u(x)|)$, every point of `normalRaySigned` lies in $\mathrm{Unp}(\Gamma)$. -/
theorem normalRaySigned_mem_unpSet [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    (hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) |signedDistance φ Γ x|) :
    normalRaySigned (signedDistance φ Γ) x t ∈ Metric.unpSet Γ := by
  have hsing := metricProjSet_normalRaySigned hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff ht
  rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
  exact ⟨EuclideanGeometry.closestPointMap (signedDistance φ Γ) x,
    by rw [hsing]; exact mem_singleton _, fun _ hq ↦ by rwa [hsing, mem_singleton_iff] at hq⟩

/-- Along $t \in [0, |u(x)|)$, the nearest-point projection onto $\Gamma$ is constant. -/
theorem nearestPointProj_normalRaySigned [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    (hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) |signedDistance φ Γ x|) :
    Metric.nearestPointProj Γ (normalRaySigned (signedDistance φ Γ) x t) =
      EuclideanGeometry.closestPointMap (signedDistance φ Γ) x := by
  have hmem := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet
    (normalRaySigned_mem_unpSet hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff ht)
  rw [metricProjSet_normalRaySigned hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff ht,
    mem_singleton_iff] at hmem
  exact hmem

/-- Along $t \in [0, |u(x)|)$, $d(s(t), \Gamma) = |u(x)| - t$. -/
theorem infDist_normalRaySigned [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    (hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) |signedDistance φ Γ x|) :
    Metric.infDist (normalRaySigned (signedDistance φ Γ) x t) Γ =
      |signedDistance φ Γ x| - t := by
  have hu_pos : 0 < |signedDistance φ Γ x| := lt_of_le_of_lt ht.1 ht.2
  have hu_ne : signedDistance φ Γ x ≠ 0 := abs_pos.mp hu_pos
  have hp_mem : EuclideanGeometry.closestPointMap (signedDistance φ Γ) x ∈
      Metric.metricProjSet Γ (normalRaySigned (signedDistance φ Γ) x t) := by
    rw [metricProjSet_normalRaySigned hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff ht]; exact mem_singleton _
  have hp_x := closestPointMap_signedDistance_mem_metricProjSet hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff
  have hdist_x : ‖x - EuclideanGeometry.closestPointMap (signedDistance φ Γ) x‖ =
      |signedDistance φ Γ x| := by
    rw [← dist_eq_norm, (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp_x).2,
      abs_signedDistance (fun h0 ↦ (hΓ_iff x hxΩ).mpr h0)]
  have hnonneg : 0 ≤ 1 - t / |signedDistance φ Γ x| :=
    sub_nonneg.mpr ((div_le_one hu_pos).mpr ht.2.le)
  rw [← (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp_mem).2, dist_eq_norm,
    normalRaySigned_sub_closestPointMap hu_ne t, norm_smul, Real.norm_of_nonneg hnonneg, hdist_x]
  field_simp [hu_pos.ne']

/-- Along $t \in [0, |u(x)|)$, the signed normal ray never meets $\Gamma$. -/
theorem normalRaySigned_notMem [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    (hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) |signedDistance φ Γ x|) :
    normalRaySigned (signedDistance φ Γ) x t ∉ Γ := by
  intro hmem
  have hd0 := Metric.infDist_zero_of_mem hmem
  rw [infDist_normalRaySigned hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff ht] at hd0
  linarith [ht.2]

/-- If the ray segment $\{s(r) \mid r \in [0, t]\}$ stays in $\Omega$ for $t \in [0, |u(x)|)$,
then $\mathrm{sgn}(\phi(s(t))) = \mathrm{sgn}(\phi(x))$. -/
theorem sign_phi_normalRaySigned [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    (hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) |signedDistance φ Γ x|)
    (hray : ∀ r ∈ Set.Icc (0 : ℝ) t, normalRaySigned (signedDistance φ Γ) x r ∈ Ω) :
    Real.sign (φ (normalRaySigned (signedDistance φ Γ) x t)) = Real.sign (φ x) := by
  have hcont : Continuous (normalRaySigned (signedDistance φ Γ) x) := by
    rw [normalRaySigned_def]; fun_prop
  have hcomp : ContinuousOn (φ ∘ normalRaySigned (signedDistance φ Γ) x) (Set.Icc 0 t) :=
    hφ.comp hcont.continuousOn hray
  have hne : ∀ r ∈ Set.Icc (0 : ℝ) t, φ (normalRaySigned (signedDistance φ Γ) x r) ≠ 0 := by
    intro r hr h0
    exact normalRaySigned_notMem hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff
      ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩ ((hΓ_iff _ (hray r hr)).mpr h0)
  have hx_ne : φ x ≠ 0 := by simpa [normalRaySigned_zero] using hne 0 ⟨le_rfl, ht.1⟩
  rcases lt_or_gt_of_ne hx_ne with hneg | hpos
  · have ht_neg : φ (normalRaySigned (signedDistance φ Γ) x t) < 0 := by
      by_contra hge; push Not at hge
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc ht.1 hcomp
        (by simpa [normalRaySigned_zero] using And.intro hneg.le hge)
      exact hne r hr hr0
    rw [Real.sign_of_neg ht_neg, Real.sign_of_neg hneg]
  · have ht_pos : 0 < φ (normalRaySigned (signedDistance φ Γ) x t) := by
      by_contra hle; push Not at hle
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' ht.1 hcomp
        (by simpa [normalRaySigned_zero] using And.intro hle hpos.le)
      exact hne r hr hr0
    rw [Real.sign_of_pos ht_pos, Real.sign_of_pos hpos]

/-- Along any signed normal ray segment $[0, t]$ with $t < |u(x)|$ contained in $\Omega$,
$u(s(t)) = \mathrm{sgn}(u(x))\,(|u(x)| - t)$. -/
theorem signedDistance_normalRaySigned [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    (hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) |signedDistance φ Γ x|)
    (hray : ∀ r ∈ Set.Icc (0 : ℝ) t, normalRaySigned (signedDistance φ Γ) x r ∈ Ω) :
    signedDistance φ Γ (normalRaySigned (signedDistance φ Γ) x t) =
      Real.sign (signedDistance φ Γ x) * (|signedDistance φ Γ x| - t) := by
  rw [signedDistance_apply, sign_phi_normalRaySigned hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff ht hray,
    ← sign_signedDistance hΓ_ne hΓ_cl (hΓ_iff x hxΩ),
    infDist_normalRaySigned hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff ht]

/-- Sharp ray-in-domain constant-gradient theorem: if $u = \mathrm{signedDistance}\,\phi\,\Gamma$
is differentiable at $x \in \Omega$, $t \in [0, |u(x)|)$, and the ray segment $\{s(r) \mid r \in
[0, t]\}$ stays in $\Omega$, then $u$ is differentiable at $s(t)$ and $\nabla u(s(t)) = \nabla
u(x)$. -/
theorem differentiableAt_and_gradient_signedDistance_normalRaySigned [ProperSpace E]
    {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω) (hφ : ContinuousOn φ Ω) (hΓ_ne : Γ.Nonempty)
    (hΓ_cl : IsClosed Γ) (hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) |signedDistance φ Γ x|)
    (hray : ∀ r ∈ Set.Icc (0 : ℝ) t, normalRaySigned (signedDistance φ Γ) x r ∈ Ω) :
    DifferentiableAt ℝ (signedDistance φ Γ) (normalRaySigned (signedDistance φ Γ) x t) ∧
      gradient (signedDistance φ Γ) (normalRaySigned (signedDistance φ Γ) x t) =
        gradient (signedDistance φ Γ) x := by
  have hyΩ := hray t ⟨ht.1, le_rfl⟩
  have hyΓ := normalRaySigned_notMem hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff ht
  have hy_unp := normalRaySigned_mem_unpSet hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff ht
  refine ⟨(differentiableAt_signedDistance_iff_mem_unpSet
    hΩ hφ hΓ_ne hΓ_cl hΓ_iff hyΩ hyΓ).mpr hy_unp, ?_⟩
  have hu_pos : 0 < |signedDistance φ Γ x| := lt_of_le_of_lt ht.1 ht.2
  have hu_ne : signedDistance φ Γ x ≠ 0 := abs_pos.mp hu_pos
  have hxΓ : x ∉ Γ := fun hm ↦
    hu_ne ((signedDistance_eq_zero_iff hΓ_ne hΓ_cl (hΓ_iff x hxΩ)).mpr hm)
  have hx_unp := (differentiableAt_signedDistance_iff_mem_unpSet
    hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hxΓ).mp hdiff
  have hgrad_d : gradient (fun z ↦ Metric.infDist z Γ)
      (normalRaySigned (signedDistance φ Γ) x t) = gradient (fun z ↦ Metric.infDist z Γ) x := by
    rw [gradient_infDist_of_mem_unpSet hΓ_ne hΓ_cl hy_unp hyΓ,
      gradient_infDist_of_mem_unpSet hΓ_ne hΓ_cl hx_unp hxΓ,
      nearestPointProj_normalRaySigned hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff ht,
      ← closestPointMap_signedDistance_eq_nearestPointProj hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff,
      infDist_normalRaySigned hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff ht,
      ← abs_signedDistance (fun h0 ↦ (hΓ_iff x hxΩ).mpr h0),
      normalRaySigned_sub_closestPointMap hu_ne t, smul_smul]
    congr 1
    have hsub_ne : |signedDistance φ Γ x| - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    field_simp [hu_pos.ne', hsub_ne]
  have hsign := sign_phi_normalRaySigned hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff ht hray
  rcases lt_or_gt_of_ne (fun h0 ↦ hxΓ ((hΓ_iff x hxΩ).mpr h0)) with hneg | hpos
  · have hy_neg := neg_of_sign_eq_neg_one (by rw [hsign, Real.sign_of_neg hneg])
    rw [gradient_signedDistance_of_neg hΩ hφ hyΩ hy_neg,
      gradient_signedDistance_of_neg hΩ hφ hxΩ hneg, hgrad_d]
  · have hy_pos := pos_of_sign_eq_one (by rw [hsign, Real.sign_of_pos hpos])
    rw [gradient_signedDistance_of_pos hΩ hφ hyΩ hy_pos,
      gradient_signedDistance_of_pos hΩ hφ hxΩ hpos, hgrad_d]

/-- Constant-gradient ray theorem on a convex open domain: for a nonempty compact zero level set
$\Gamma = \{x \in \Omega \mid \phi(x) = 0\}$ inside an open convex domain $\Omega$, at every
differentiability point $x \in \Omega$ of $u = \mathrm{signedDistance}\,\phi\,\Gamma$ and every
$t \in [0, |u(x)|)$, $s(t) \in \Omega$, $u$ is differentiable at $s(t)$, and
$\nabla u(s(t)) = \nabla u(x)$. -/
theorem proposition_hjb [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) (hφ : ContinuousOn φ Ω) (hΓ_comp : IsCompact Γ) (hΓ_ne : Γ.Nonempty)
    (hΓ_eq : Γ = zeroLevelSet Ω φ) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) |signedDistance φ Γ x|) :
    normalRaySigned (signedDistance φ Γ) x t ∈ Ω ∧
      DifferentiableAt ℝ (signedDistance φ Γ) (normalRaySigned (signedDistance φ Γ) x t) ∧
      gradient (signedDistance φ Γ) (normalRaySigned (signedDistance φ Γ) x t) =
        gradient (signedDistance φ Γ) x := by
  have hΓ_cl : IsClosed Γ := hΓ_comp.isClosed
  have hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0 := fun y hy ↦ by
    rw [hΓ_eq, mem_zeroLevelSet_iff, and_iff_right hy]
  have hu_pos : 0 < |signedDistance φ Γ x| := lt_of_le_of_lt ht.1 ht.2
  have hu_ne : signedDistance φ Γ x ≠ 0 := abs_pos.mp hu_pos
  have hpΩ : EuclideanGeometry.closestPointMap (signedDistance φ Γ) x ∈ Ω :=
    zeroLevelSet_subset Ω φ (hΓ_eq.subset
      (closestPointMap_signedDistance_mem hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff))
  have hray : ∀ r ∈ Set.Icc (0 : ℝ) t, normalRaySigned (signedDistance φ Γ) x r ∈ Ω := by
    intro r hr
    rw [normalRaySigned_eq_convexCombo hu_ne r]
    exact hΩ_conv hpΩ hxΩ (div_nonneg hr.1 hu_pos.le)
      (sub_nonneg.mpr ((div_le_one hu_pos).mpr (hr.2.trans_lt ht.2).le)) (add_sub_cancel _ _)
  obtain ⟨hdiff_t, hgrad_t⟩ := differentiableAt_and_gradient_signedDistance_normalRaySigned
    hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff ht hray
  exact ⟨hray t ⟨ht.1, le_rfl⟩, hdiff_t, hgrad_t⟩

/-- Step-size corollary for the singularity-regularizing loss: on a convex open domain $\Omega$,
for $0 \le \eta < 1$ and every differentiability point $x \in \Omega \setminus \Gamma$, the step
$x - \eta u(x)\,\nabla u(x)$ remains in $\Omega \setminus \Gamma$, $u$ is differentiable there,
and $\nabla u(x - \eta u(x)\,\nabla u(x)) = \nabla u(x)$. -/
theorem gradient_signedDistance_eta_step [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) (hφ : ContinuousOn φ Ω) (hΓ_comp : IsCompact Γ) (hΓ_ne : Γ.Nonempty)
    (hΓ_eq : Γ = zeroLevelSet Ω φ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {x : E} (hxΩ : x ∈ Ω)
    (hxΓ : x ∉ Γ) (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x) :
    x - (η * signedDistance φ Γ x) • gradient (signedDistance φ Γ) x ∈ Ω \ Γ ∧
      DifferentiableAt ℝ (signedDistance φ Γ)
        (x - (η * signedDistance φ Γ x) • gradient (signedDistance φ Γ) x) ∧
      gradient (signedDistance φ Γ)
        (x - (η * signedDistance φ Γ x) • gradient (signedDistance φ Γ) x) =
        gradient (signedDistance φ Γ) x := by
  have hΓ_cl : IsClosed Γ := hΓ_comp.isClosed
  have hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0 := fun y hy ↦ by
    rw [hΓ_eq, mem_zeroLevelSet_iff, and_iff_right hy]
  have hu_pos : 0 < |signedDistance φ Γ x| := abs_pos.mpr fun h0 ↦
    hxΓ ((signedDistance_eq_zero_iff hΓ_ne hΓ_cl (hΓ_iff x hxΩ)).mp h0)
  have ht : η * |signedDistance φ Γ x| ∈ Set.Ico (0 : ℝ) |signedDistance φ Γ x| :=
    ⟨mul_nonneg hη0 hu_pos.le, by simpa only [one_mul] using mul_lt_mul_of_pos_right hη1 hu_pos⟩
  obtain ⟨hmemΩ, hdiff_t, hgrad_t⟩ :=
    proposition_hjb hΩ hΩ_conv hφ hΓ_comp hΓ_ne hΓ_eq hxΩ hdiff ht
  have hnotΓ := normalRaySigned_notMem hΩ hφ hΓ_ne hΓ_cl hΓ_iff hxΩ hdiff ht
  rw [normalRaySigned_eq_eta] at hmemΩ hdiff_t hgrad_t hnotΓ
  exact ⟨⟨hmemΩ, hnotΓ⟩, hdiff_t, hgrad_t⟩

/-- Pointwise gradient invariance under the $\eta$-step at every differentiability point
$x \in \Omega$, including points on $\Gamma$. -/
theorem gradient_signedDistance_eta_eq [ProperSpace E] {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) (hφ : ContinuousOn φ Ω) (hΓ_comp : IsCompact Γ) (hΓ_ne : Γ.Nonempty)
    (hΓ_eq : Γ = zeroLevelSet Ω φ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {x : E} (hxΩ : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x) :
    gradient (signedDistance φ Γ)
        (x - (η * signedDistance φ Γ x) • gradient (signedDistance φ Γ) x) =
      gradient (signedDistance φ Γ) x := by
  by_cases hxΓ : x ∈ Γ
  · rw [signedDistance_of_zero (mem_zeroLevelSet_iff.mp (hΓ_eq.subset hxΓ)).2,
      mul_zero, zero_smul, sub_zero]
  · exact (gradient_signedDistance_eta_step hΩ hΩ_conv hφ hΓ_comp hΓ_ne hΓ_eq
      hη0 hη1 hxΩ hxΓ hdiff).2.2

end SignedNormalRay

end Papers.arxiv_2305_08174
