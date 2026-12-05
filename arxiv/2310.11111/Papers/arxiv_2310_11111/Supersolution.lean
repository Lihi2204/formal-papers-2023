module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Yannick
   Sire, "Nonlocal degenerate Isaacs operators: H&ouml;lder regularity", arXiv:2310.11111,
   https://arxiv.org/abs/2310.11111, DOI: https://doi.org/10.4310/mrl.260112002107. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11111.Defs
public import Papers.arxiv_2310_11111.SupersolIntegral

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bounded Nonconstant Viscosity Supersolutions and Failure of the Unilateral Liouville Property

This module formalizes the first part of Section 5 of Birindelli, Galise, and Sire, showing that
for every dimension $N \ge 2$ and fractional order $s \in (0, 1)$, the strongly degenerate
nonlocal Isaacs equation $\mathcal{I} u = 0$ in $\mathbb{R}^N$ admits bounded, continuous,
nonconstant viscosity supersolutions of the radial power-decay form
$u_\varepsilon(x) = (1 + \|x\|)^{-\varepsilon}$ for sufficiently small $\varepsilon \in (0, 1)$.

## Main declarations

* **Radial profile and two-dimensional Pucci-type operator**: `radialSupersol`,
  `truncatedLaplacian2Plus` (`_def` and `@[simp, grind =]` `_apply`), `radialSupersol_pos`,
  `radialSupersol_le_one`, `continuous_radialSupersol`, `measurable_radialSupersol`,
  `isBounded_range_radialSupersol`, `radialSupersol_zero`, `radialSupersol_single_one`,
  `exists_ne_radialSupersol`, `contDiffOn_radialSupersol`, `exists_unit_orthogonal`.
* **Extremal directional identities**: `sInf_directionalFracOp_radialSupersol_eq`,
  `sSup_directionalFracOp_radialSupersol_eq`, `isaacsOp_radialSupersol_eq`,
  `truncatedLaplacian2Plus_radialSupersol_eq`,
  `isaacsOp_radialSupersol_eq_truncatedLaplacian2Plus`.
* **Pointwise supersolution bound, corner non-touching, and entire supersolution**:
  `isaacsOp_radialSupersol_le`, `not_touch_below_radialSupersol_zero`,
  `isViscositySupersolution_radialSupersol_of_supersolIntegral_nonpos`,
  `exists_nontrivial_bounded_isViscositySupersolution`.

## Source correspondence

Read against `main.tex` (Section 5, lines 828–865):

* `\label{funz}`: `radialSupersol`.
* `\label{Leq3}`: `sInf_directionalFracOp_radialSupersol_eq`,
  `sSup_directionalFracOp_radialSupersol_eq`, `isaacsOp_radialSupersol_eq`.
* `\label{Leq4}`: `truncatedLaplacian2Plus`, `truncatedLaplacian2Plus_radialSupersol_eq`.
* `\label{Leq5}`: `isaacsOp_radialSupersol_eq_truncatedLaplacian2Plus`.
* `\label{Leq2}` (unilateral Liouville counterexample): `isaacsOp_radialSupersol_le`,
  `not_touch_below_radialSupersol_zero`,
  `isViscositySupersolution_radialSupersol_of_supersolIntegral_nonpos`,
  `exists_nontrivial_bounded_isViscositySupersolution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_11111

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace

/-! ### 1. Radial supersolution profile and two-dimensional Pucci-type operator -/

/-- Radial power-decay profile $u_\varepsilon(x) = 1 / (1 + \|x\|)^\varepsilon$ on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def radialSupersol {N : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  1 / (1 + ‖x‖) ^ ε

/-- Definitional formula for `radialSupersol`. -/
theorem radialSupersol_def {N : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    radialSupersol ε x = 1 / (1 + ‖x‖) ^ ε := by rfl

/-- Evaluation lemma for `radialSupersol`. -/
@[simp, grind =]
theorem radialSupersol_apply {N : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    radialSupersol ε x = 1 / (1 + ‖x‖) ^ ε := by rfl

/-- Two-dimensional nonlocal Pucci-type operator $\mathcal{I}_2^+ u(x)$, taking the supremum of
$\mathcal{I}_{\xi_1} u(x) + \mathcal{I}_{\xi_2} u(x)$ over pairs of orthogonal unit directions
$\xi_1, \xi_2 \in \mathbb{S}^{N-1}$. -/
noncomputable def truncatedLaplacian2Plus {N : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sSup {v : ℝ | ∃ ξ₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
    ∃ ξ₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
    ⟪ξ₁, ξ₂⟫_ℝ = 0 ∧ v = directionalFracOp s ξ₁ u x + directionalFracOp s ξ₂ u x}

/-- Definitional formula for `truncatedLaplacian2Plus`. -/
theorem truncatedLaplacian2Plus_def {N : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    truncatedLaplacian2Plus s u x =
      sSup {v : ℝ | ∃ ξ₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∃ ξ₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        ⟪ξ₁, ξ₂⟫_ℝ = 0 ∧ v = directionalFracOp s ξ₁ u x + directionalFracOp s ξ₂ u x} := by rfl

/-- Evaluation lemma for `truncatedLaplacian2Plus`. -/
@[simp, grind =]
theorem truncatedLaplacian2Plus_apply {N : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    truncatedLaplacian2Plus s u x =
      sSup {v : ℝ | ∃ ξ₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∃ ξ₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        ⟪ξ₁, ξ₂⟫_ℝ = 0 ∧ v = directionalFracOp s ξ₁ u x + directionalFracOp s ξ₂ u x} := by rfl

private lemma radialSupersol_eq_rpow_neg {N : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    radialSupersol ε x = (1 + ‖x‖) ^ (-ε) := by
  rw [radialSupersol_apply, one_div, Real.rpow_neg (by positivity)]

/-- `radialSupersol ε` is strictly positive everywhere. -/
theorem radialSupersol_pos {N : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    0 < radialSupersol ε x := by
  rw [radialSupersol_eq_rpow_neg]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- For `0 ≤ ε`, `radialSupersol ε` is bounded above by `1`. -/
theorem radialSupersol_le_one {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin N)) :
    radialSupersol ε x ≤ 1 := by
  rw [radialSupersol_eq_rpow_neg]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith)

/-- `radialSupersol ε` is continuous on `ℝ^N`. -/
theorem continuous_radialSupersol {N : ℕ} (ε : ℝ) :
    Continuous (radialSupersol (N := N) ε) := by
  have heq : radialSupersol (N := N) ε = fun x ↦ (1 + ‖x‖) ^ (-ε) :=
    funext (radialSupersol_eq_rpow_neg ε)
  rw [heq]
  exact (continuous_const.fun_add continuous_norm).rpow_const fun x ↦
    Or.inl (by linarith [norm_nonneg x])

/-- `radialSupersol ε` is Borel measurable on `ℝ^N`. -/
theorem measurable_radialSupersol {N : ℕ} (ε : ℝ) :
    Measurable (radialSupersol (N := N) ε) :=
  (continuous_radialSupersol ε).measurable

/-- For `0 ≤ ε`, `radialSupersol ε` has bounded range in `[0, 1]`. -/
theorem isBounded_range_radialSupersol {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    Bornology.IsBounded (Set.range (radialSupersol (N := N) ε)) := by
  refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨(radialSupersol_pos ε x).le, radialSupersol_le_one hε x⟩

/-- At the origin, `radialSupersol ε 0 = 1`. -/
theorem radialSupersol_zero {N : ℕ} (ε : ℝ) :
    radialSupersol (N := N) ε 0 = 1 := by
  simp [radialSupersol_apply]

/-- Along the first standard basis vector `e₀`, `radialSupersol ε e₀ = 2 ^ (-ε)` when `1 ≤ N`. -/
theorem radialSupersol_single_one {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) :
    radialSupersol ε (EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)) = (2 : ℝ) ^ (-ε) := by
  rw [radialSupersol_eq_rpow_neg]
  simp [show (1 : ℝ) + 1 = 2 by norm_num]

/-- For `1 ≤ N` and `0 < ε`, `radialSupersol ε` is nonconstant on `ℝ^N`. -/
theorem exists_ne_radialSupersol {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : EuclideanSpace ℝ (Fin N), radialSupersol ε x ≠ radialSupersol ε y := by
  refine ⟨0, EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ), ?_⟩
  rw [radialSupersol_zero, radialSupersol_single_one hN]
  exact (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)).ne'

/-- `radialSupersol ε` is $C^2$ on `ℝ^N \ {0}`. -/
theorem contDiffOn_radialSupersol {N : ℕ} (ε : ℝ) :
    ContDiffOn ℝ 2 (radialSupersol (N := N) ε) {x | x ≠ 0} := by
  have heq : radialSupersol (N := N) ε = fun x ↦ (1 + ‖x‖) ^ (-ε) :=
    funext (radialSupersol_eq_rpow_neg ε)
  rw [heq]
  intro x (hx : x ≠ 0)
  exact ((contDiffAt_const.add (contDiffAt_norm ℝ hx)).rpow_const_of_ne
    (by positivity)).contDiffWithinAt

/-- In dimension `N ≥ 2`, every vector `x` admits a unit vector `ξ ∈ S^{N-1}` orthogonal to `x`. -/
theorem exists_unit_orthogonal {N : ℕ} (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ∃ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪x, ξ⟫_ℝ = 0 := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i₀ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i₁ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by rw [EuclideanSpace.inner_single_right]; simp [e₀, i₀, i₁]
  let w : EuclideanSpace ℝ (Fin N) := (-⟪x, e₁⟫_ℝ) • e₀ + ⟪x, e₀⟫_ℝ • e₁
  have hxw : ⟪x, w⟫_ℝ = 0 := by
    simp only [w, inner_add_right, inner_smul_right]
    ring
  by_cases hw : w = 0
  · refine ⟨e₀, by simpa [mem_sphere_zero_iff_norm] using he₀, ?_⟩
    have hw_e₁ : ⟪w, e₁⟫_ℝ = ⟪x, e₀⟫_ℝ := by
      simp only [w, inner_add_left, inner_smul_left, RCLike.conj_to_real, he₀₁,
        real_inner_self_eq_norm_sq, he₁]
      ring
    rw [← hw_e₁, hw, inner_zero_left]
  · refine ⟨‖w‖⁻¹ • w, ?_, by rw [inner_smul_right, hxw, mul_zero]⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

/-! ### 2. Convexity of the radial profile and extremal directional identities -/

section ConvexProfile

private noncomputable def radialSqProfile (ε t : ℝ) : ℝ :=
  (1 + Real.sqrt t) ^ (-ε)

private lemma mul_nonneg_antitoneOn_convexOn {s : Set ℝ} (hs : Convex ℝ s) {f₁ f₂ : ℝ → ℝ}
    (hf₁_nn : ∀ x ∈ s, 0 ≤ f₁ x) (hf₂_nn : ∀ x ∈ s, 0 ≤ f₂ x)
    (hf₁_anti : AntitoneOn f₁ s) (hf₂_anti : AntitoneOn f₂ s)
    (hf₁_conv : ConvexOn ℝ s f₁) (hf₂_conv : ConvexOn ℝ s f₂) :
    (∀ x ∈ s, 0 ≤ (f₁ * f₂) x) ∧ AntitoneOn (f₁ * f₂) s ∧ ConvexOn ℝ s (f₁ * f₂) := by
  refine ⟨fun x hx ↦ mul_nonneg (hf₁_nn x hx) (hf₂_nn x hx),
    fun x hx y hy hxy ↦ mul_le_mul (hf₁_anti hx hy hxy) (hf₂_anti hx hy hxy)
      (hf₂_nn y hy) (hf₁_nn x hx), hs, ?_⟩
  intro x hx y hy a b ha hb hab
  have hmem : a • x + b • y ∈ s := hs hx hy ha hb hab
  have h1 := hf₁_conv.2 hx hy ha hb hab
  have h2 := hf₂_conv.2 hx hy ha hb hab
  simp only [smul_eq_mul, Pi.mul_apply] at h1 h2 ⊢
  have hprod : (f₁ x - f₁ y) * (f₂ x - f₂ y) ≥ 0 := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg (sub_nonneg.mpr (hf₁_anti hx hy hxy))
        (sub_nonneg.mpr (hf₂_anti hx hy hxy))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf₁_anti hy hx hyx))
        (sub_nonpos.mpr (hf₂_anti hy hx hyx))
  have hle₁ : f₁ (a * x + b * y) * f₂ (a * x + b * y) ≤
      (a * f₁ x + b * f₁ y) * (a * f₂ x + b * f₂ y) :=
    mul_le_mul h1 h2 (hf₂_nn _ hmem)
      (add_nonneg (mul_nonneg ha (hf₁_nn x hx)) (mul_nonneg hb (hf₁_nn y hy)))
  have hident : a * (f₁ x * f₂ x) + b * (f₁ y * f₂ y) -
      (a * f₁ x + b * f₁ y) * (a * f₂ x + b * f₂ y) =
      a * b * ((f₁ x - f₁ y) * (f₂ x - f₂ y)) := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    ring
  nlinarith [mul_nonneg ha hb]

private lemma rpow_neg_Ioi_props {q : ℝ} (hq : 0 ≤ q) :
    (∀ x ∈ Ioi (0 : ℝ), 0 ≤ x ^ (-q)) ∧
    AntitoneOn (fun x : ℝ ↦ x ^ (-q)) (Ioi 0) ∧
    ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ x ^ (-q)) := by
  refine ⟨fun x (hx : 0 < x) ↦ Real.rpow_nonneg hx.le _,
    fun x (hx : 0 < x) y _ hxy ↦ Real.rpow_le_rpow_of_nonpos hx hxy (by linarith), ?_⟩
  let f : ℝ → ℝ := fun x ↦ x ^ (-q)
  let f' : ℝ → ℝ := fun x ↦ -q * x ^ (-q - 1)
  let f'' : ℝ → ℝ := fun x ↦ -q * (-q - 1) * x ^ (-q - 2)
  have hd1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x := fun x (hx : 0 < x) ↦ by
    refine ((hasDerivAt_id' x).rpow_const (p := -q) (Or.inl hx.ne')).congr_deriv ?_
    dsimp only [f']; ring
  have hd2 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f' (f'' x) x := fun x (hx : 0 < x) ↦ by
    refine (((hasDerivAt_id' x).rpow_const (p := -q - 1) (Or.inl hx.ne')).const_mul (-q)
      |>.congr_deriv ?_)
    dsimp only [f'']; rw [show -q - 1 - 1 = -q - 2 by ring]; ring
  have hderiv_eq : EqOn (deriv f) f' (Ioi 0) := fun x hx ↦ (hd1 x hx).deriv
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0)
    (fun x hx ↦ (hd1 x hx).continuousAt.continuousWithinAt) ?_ ?_ ?_
  · rw [interior_Ioi]
    exact fun x hx ↦ (hd1 x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    exact ((hd2 x hx).congr_of_eventuallyEq
      (hderiv_eq.eventuallyEq_of_mem (Ioi_mem_nhds hx))).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x (hx : 0 < x)
    have hd2' := (hd2 x hx).congr_of_eventuallyEq
      (hderiv_eq.eventuallyEq_of_mem (Ioi_mem_nhds hx))
    rw [Function.iterate_succ_apply', Function.iterate_one, hd2'.deriv]
    dsimp only [f'']
    have hcoeff : 0 ≤ -q * (-q - 1) := by nlinarith
    exact mul_nonneg hcoeff (Real.rpow_nonneg hx.le _)

private lemma radialSqProfile_Ici_props {q : ℝ} (hq : 0 ≤ q) :
    (∀ t ∈ Ici (0 : ℝ), 0 ≤ radialSqProfile q t) ∧
    AntitoneOn (radialSqProfile q) (Ici 0) ∧
    ConvexOn ℝ (Ici 0) (radialSqProfile q) := by
  obtain ⟨_, hanti_pow, hconv_pow⟩ := rpow_neg_Ioi_props hq
  refine ⟨fun t _ ↦ Real.rpow_nonneg (by positivity) _,
    fun x _ y _ hxy ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [Real.sqrt_le_sqrt hxy]) (by linarith),
    convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hconc := Real.strictConcaveOn_sqrt.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hconc
  have hmid : a * (1 + Real.sqrt x) + b * (1 + Real.sqrt y) ≤
      1 + Real.sqrt (a * x + b * y) := by linarith
  have hx1 : 1 + Real.sqrt x ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by positivity)
  have hy1 : 1 + Real.sqrt y ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by positivity)
  have hcomb_pos : a * (1 + Real.sqrt x) + b * (1 + Real.sqrt y) ∈ Ioi (0 : ℝ) :=
    (convex_Ioi 0) hx1 hy1 ha hb hab
  have hstep1 : radialSqProfile q (a * x + b * y) ≤
      (a * (1 + Real.sqrt x) + b * (1 + Real.sqrt y)) ^ (-q) :=
    hanti_pow hcomb_pos (mem_Ioi.mpr (by positivity)) hmid
  have hstep2 := hconv_pow.2 hx1 hy1 ha hb hab
  simp only [smul_eq_mul] at hstep2
  exact hstep1.trans hstep2

private noncomputable def radialSqProfileDeriv1 (ε t : ℝ) : ℝ :=
  -(ε / 2) * (t ^ (-1 / 2 : ℝ) * (1 + Real.sqrt t) ^ (-ε - 1))

private noncomputable def radialSqProfileDeriv2 (ε t : ℝ) : ℝ :=
  (ε / 4) * (t ^ (-3 / 2 : ℝ) * (1 + Real.sqrt t) ^ (-ε - 1)) +
    (ε * (ε + 1) / 4) * (t ^ (-1 : ℝ) * (1 + Real.sqrt t) ^ (-ε - 2))

private lemma hasDerivAt_one_add_sqrt_rpow {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ (1 + Real.sqrt x) ^ p)
      ((p / 2) * t ^ (-1 / 2 : ℝ) * (1 + Real.sqrt t) ^ (p - 1)) t := by
  have hsqrt_eq : (fun x : ℝ ↦ 1 + Real.sqrt x) =ᶠ[𝓝 t] fun x : ℝ ↦ 1 + x ^ (1 / 2 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with x (_ : 0 < x)
    rw [Real.sqrt_eq_rpow]
  have hd_in : HasDerivAt (fun x : ℝ ↦ 1 + x ^ (1 / 2 : ℝ))
      ((1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) t := by
    refine (((hasDerivAt_id' t).rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht.ne')).const_add 1
      |>.congr_deriv ?_)
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by ring]; ring
  have hd_in' : HasDerivAt (fun x : ℝ ↦ 1 + Real.sqrt x)
      ((1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) t := hd_in.congr_of_eventuallyEq hsqrt_eq
  refine (hd_in'.rpow_const (p := p) (Or.inl (by positivity))).congr_deriv ?_
  ring

private lemma hasDerivAt_radialSqProfile {ε t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialSqProfile ε) (radialSqProfileDeriv1 ε t) t ∧
      HasDerivAt (radialSqProfileDeriv1 ε) (radialSqProfileDeriv2 ε t) t := by
  refine ⟨?_, ?_⟩
  · refine (hasDerivAt_one_add_sqrt_rpow (p := -ε) ht).congr_deriv ?_
    dsimp only [radialSqProfileDeriv1]
    ring
  · have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ))
        ((-1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ)) t := by
      refine ((hasDerivAt_id' t).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl ht.ne')).congr_deriv ?_
      rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by ring]; ring
    have hd_comp := hasDerivAt_one_add_sqrt_rpow (p := -ε - 1) ht
    have hd_prod : HasDerivAt (radialSqProfileDeriv1 ε)
        (-(ε / 2) * (((-1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ)) * (1 + Real.sqrt t) ^ (-ε - 1) +
          t ^ (-1 / 2 : ℝ) * (((-ε - 1) / 2) * t ^ (-1 / 2 : ℝ) *
            (1 + Real.sqrt t) ^ (-ε - 1 - 1)))) t :=
      (hd_pow.fun_mul hd_comp).const_mul (-(ε / 2))
    refine hd_prod.congr_deriv ?_
    dsimp only [radialSqProfileDeriv2]
    have ht_mul : t ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) = t ^ (-1 : ℝ) := by
      rw [← Real.rpow_add ht]
      norm_num
    rw [show -ε - 1 - 1 = -ε - 2 by ring]
    calc -(ε / 2) * (-1 / 2 * t ^ (-3 / 2 : ℝ) * (1 + Real.sqrt t) ^ (-ε - 1) +
            t ^ (-1 / 2 : ℝ) * ((-ε - 1) / 2 * t ^ (-1 / 2 : ℝ) *
              (1 + Real.sqrt t) ^ (-ε - 2)))
        = -(ε / 2) * (-1 / 2 * t ^ (-3 / 2 : ℝ) * (1 + Real.sqrt t) ^ (-ε - 1) +
            ((-ε - 1) / 2) * (t ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) *
              (1 + Real.sqrt t) ^ (-ε - 2)) := by ring
      _ = (ε / 4) * (t ^ (-3 / 2 : ℝ) * (1 + Real.sqrt t) ^ (-ε - 1)) +
            (ε * (ε + 1) / 4) * (t ^ (-1 : ℝ) * (1 + Real.sqrt t) ^ (-ε - 2)) := by
          rw [ht_mul]; ring

private lemma radialSqProfileDeriv2_nonneg_and_convexOn {ε : ℝ} (hε : 0 < ε) :
    (∀ t ∈ Ioi (0 : ℝ), 0 ≤ radialSqProfileDeriv2 ε t) ∧
    ConvexOn ℝ (Ioi 0) (radialSqProfileDeriv2 ε) := by
  have hp1 := rpow_neg_Ioi_props (q := 3 / 2) (by norm_num)
  have hp2 := rpow_neg_Ioi_props (q := 1) (by norm_num)
  have hq1_all := radialSqProfile_Ici_props (q := ε + 1) (by linarith)
  have hq2_all := radialSqProfile_Ici_props (q := ε + 2) (by linarith)
  have hsub : Ioi (0 : ℝ) ⊆ Ici 0 := Ioi_subset_Ici_self
  have hm1 := mul_nonneg_antitoneOn_convexOn (convex_Ioi 0)
    (fun t ht ↦ by simpa [show -(3 / 2 : ℝ) = -3 / 2 by ring] using hp1.1 t ht)
    (fun t ht ↦ hq1_all.1 t (hsub ht))
    (fun x hx y hy hxy ↦ by
      simpa [show -(3 / 2 : ℝ) = -3 / 2 by ring] using hp1.2.1 hx hy hxy)
    (hq1_all.2.1.mono hsub)
    (by simpa [show -(3 / 2 : ℝ) = -3 / 2 by ring] using hp1.2.2)
    (hq1_all.2.2.subset hsub (convex_Ioi 0))
  have hm2 := mul_nonneg_antitoneOn_convexOn (convex_Ioi 0)
    hp2.1 (fun t ht ↦ hq2_all.1 t (hsub ht))
    hp2.2.1 (hq2_all.2.1.mono hsub)
    hp2.2.2 (hq2_all.2.2.subset hsub (convex_Ioi 0))
  have hconv := (hm1.2.2.smul (by positivity : 0 ≤ ε / 4)).add
    (hm2.2.2.smul (by positivity : 0 ≤ ε * (ε + 1) / 4))
  have hfun_eq :
      ((fun x ↦ (ε / 4) • ((fun t : ℝ ↦ t ^ (-3 / 2 : ℝ)) * radialSqProfile (ε + 1)) x) +
        fun x ↦ (ε * (ε + 1) / 4) •
          ((fun t : ℝ ↦ t ^ (-1 : ℝ)) * radialSqProfile (ε + 2)) x) =
      radialSqProfileDeriv2 ε := by
    ext t
    simp only [Pi.add_apply, Pi.mul_apply, smul_eq_mul, radialSqProfile,
      radialSqProfileDeriv2]
    rw [show -(ε + 1) = -ε - 1 by ring, show -(ε + 2) = -ε - 2 by ring]
  rw [hfun_eq] at hconv
  refine ⟨fun t ht ↦ ?_, hconv⟩
  dsimp only [radialSqProfileDeriv2]
  have h1 := hm1.1 t ht
  have h2 := hm2.1 t ht
  simp only [Pi.mul_apply, radialSqProfile, show -(ε + 1) = -ε - 1 by ring,
    show -(ε + 2) = -ε - 2 by ring] at h1 h2
  exact add_nonneg (mul_nonneg (by positivity) h1) (mul_nonneg (by positivity) h2)

private lemma monotoneOn_radialSqProfileDeriv1 {ε : ℝ} (hε : 0 < ε) :
    MonotoneOn (radialSqProfileDeriv1 ε) (Ioi 0) := by
  obtain ⟨hnn, _⟩ := radialSqProfileDeriv2_nonneg_and_convexOn hε
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun t ht ↦ (hasDerivAt_radialSqProfile ht).2.continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ioi] at ht
      exact (hasDerivAt_radialSqProfile ht).2.differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_)
  rw [interior_Ioi] at ht
  rw [(hasDerivAt_radialSqProfile ht).2.deriv]
  exact hnn t ht

private lemma deriv1_diff_le_mul_deriv2_sum {ε a z : ℝ} (hε : 0 < ε) (hz : 0 < z) (hza : z < a) :
    radialSqProfileDeriv1 ε (a + z) - radialSqProfileDeriv1 ε (a - z) ≤
      z * (radialSqProfileDeriv2 ε (a + z) + radialSqProfileDeriv2 ε (a - z)) := by
  obtain ⟨_, hconv⟩ := radialSqProfileDeriv2_nonneg_and_convexOn hε
  set M : ℝ := radialSqProfileDeriv2 ε (a + z) + radialSqProfileDeriv2 ε (a - z)
  let H : ℝ → ℝ := fun u ↦
    radialSqProfileDeriv1 ε (a + u) - radialSqProfileDeriv1 ε (a - u) - u * M
  have hH_deriv : ∀ u ∈ Icc (0 : ℝ) z, HasDerivAt H
      (radialSqProfileDeriv2 ε (a + u) + radialSqProfileDeriv2 ε (a - u) - M) u := by
    intro u hu
    have hp : HasDerivAt (fun x ↦ radialSqProfileDeriv1 ε (a + x))
        (radialSqProfileDeriv2 ε (a + u) * 1) u :=
      ((hasDerivAt_radialSqProfile (ε := ε) (by linarith [hu.1, hz, hza] : 0 < a + u)).2).comp
        u ((hasDerivAt_id' u).const_add a)
    have hm : HasDerivAt (fun x ↦ radialSqProfileDeriv1 ε (a - x))
        (radialSqProfileDeriv2 ε (a - u) * -1) u :=
      ((hasDerivAt_radialSqProfile (ε := ε) (by linarith [hu.2, hza] : 0 < a - u)).2).comp
        u ((hasDerivAt_id' u).const_sub a)
    have hlin : HasDerivAt (fun x : ℝ ↦ x * M) (1 * M) u := (hasDerivAt_id' u).mul_const M
    refine ((hp.fun_sub hm).fun_sub hlin).congr_deriv ?_
    ring
  have hsum_le : ∀ u ∈ Icc (0 : ℝ) z,
      radialSqProfileDeriv2 ε (a + u) + radialSqProfileDeriv2 ε (a - u) ≤ M := by
    intro u hu
    set p : ℝ := (z + u) / (2 * z)
    set q : ℝ := (z - u) / (2 * z)
    have hp_nn : 0 ≤ p := div_nonneg (by linarith [hu.1]) (by positivity)
    have hq_nn : 0 ≤ q := div_nonneg (by linarith [hu.2]) (by positivity)
    have hpq : p + q = 1 := by dsimp [p, q]; field_simp [hz.ne']; ring
    have ha_pos : a + z ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
    have ha_neg : a - z ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
    have hc1 := hconv.2 ha_pos ha_neg hp_nn hq_nn hpq
    have hc2 := hconv.2 ha_pos ha_neg hq_nn hp_nn (by linarith)
    simp only [smul_eq_mul] at hc1 hc2
    have heq1 : p * (a + z) + q * (a - z) = a + u := by
      dsimp [p, q]; field_simp [hz.ne']; ring
    have heq2 : q * (a + z) + p * (a - z) = a - u := by
      dsimp [p, q]; field_simp [hz.ne']; ring
    rw [heq1] at hc1
    rw [heq2] at hc2
    have hadd := add_le_add hc1 hc2
    have hrhs : p * radialSqProfileDeriv2 ε (a + z) + q * radialSqProfileDeriv2 ε (a - z) +
        (q * radialSqProfileDeriv2 ε (a + z) + p * radialSqProfileDeriv2 ε (a - z)) = M := by
      dsimp [M]
      calc p * radialSqProfileDeriv2 ε (a + z) + q * radialSqProfileDeriv2 ε (a - z) +
              (q * radialSqProfileDeriv2 ε (a + z) + p * radialSqProfileDeriv2 ε (a - z))
          = (p + q) * (radialSqProfileDeriv2 ε (a + z) + radialSqProfileDeriv2 ε (a - z)) := by ring
        _ = radialSqProfileDeriv2 ε (a + z) + radialSqProfileDeriv2 ε (a - z) := by
          rw [hpq, one_mul]
    linarith
  have hanti : AntitoneOn H (Icc 0 z) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 z)
      (fun u hu ↦ (hH_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hH_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hH_deriv u (interior_subset hu)).deriv]
        linarith [hsum_le u (interior_subset hu)])
  have hle := hanti ⟨le_rfl, hz.le⟩ ⟨hz.le, le_rfl⟩ hz.le
  have hH0 : H 0 = 0 := by simp [H]
  dsimp only [H, M] at hle
  linarith

private noncomputable def symmAngularProfile (ε a b w : ℝ) : ℝ :=
  radialSqProfile ε (a + b * Real.sqrt w) + radialSqProfile ε (a - b * Real.sqrt w)

private lemma monotoneOn_and_convexOn_symmAngularProfile {ε a b : ℝ} (hε : 0 < ε)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    MonotoneOn (symmAngularProfile ε a b) (Icc 0 1) ∧
    ConvexOn ℝ (Icc 0 1) (symmAngularProfile ε a b) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hconst : symmAngularProfile ε a 0 = fun _ ↦ 2 * radialSqProfile ε a := by
      ext w; simp [symmAngularProfile]; ring
    rw [hconst]
    exact ⟨fun _ _ _ _ _ ↦ le_rfl, convexOn_const _ (convex_Icc 0 1)⟩
  · have hcont : ContinuousOn (symmAngularProfile ε a b) (Icc 0 1) := by
      have hc : Continuous (symmAngularProfile ε a b) := by
        change Continuous fun w ↦ (1 + Real.sqrt (a + b * Real.sqrt w)) ^ (-ε) +
          (1 + Real.sqrt (a - b * Real.sqrt w)) ^ (-ε)
        have h1 : Continuous fun w ↦ 1 + Real.sqrt (a + b * Real.sqrt w) :=
          continuous_const.fun_add (Real.continuous_sqrt.comp
            (continuous_const.fun_add (continuous_const.fun_mul Real.continuous_sqrt)))
        have h2 : Continuous fun w ↦ 1 + Real.sqrt (a - b * Real.sqrt w) :=
          continuous_const.fun_add (Real.continuous_sqrt.comp
            (continuous_const.fun_sub (continuous_const.fun_mul Real.continuous_sqrt)))
        exact (h1.rpow_const fun _ ↦ Or.inl (by positivity)).fun_add
          (h2.rpow_const fun _ ↦ Or.inl (by positivity))
      exact hc.continuousOn
    let Φ' : ℝ → ℝ := fun w ↦
      (b / 2) * (w ^ (-1 / 2 : ℝ) *
        (radialSqProfileDeriv1 ε (a + b * Real.sqrt w) -
          radialSqProfileDeriv1 ε (a - b * Real.sqrt w)))
    let Φ'' : ℝ → ℝ := fun w ↦
      (b / 4) * w ^ (-3 / 2 : ℝ) *
        ((b * Real.sqrt w) *
          (radialSqProfileDeriv2 ε (a + b * Real.sqrt w) +
            radialSqProfileDeriv2 ε (a - b * Real.sqrt w)) -
          (radialSqProfileDeriv1 ε (a + b * Real.sqrt w) -
            radialSqProfileDeriv1 ε (a - b * Real.sqrt w)))
    have hz_bounds : ∀ w ∈ Ioo (0 : ℝ) 1,
        0 < b * Real.sqrt w ∧ b * Real.sqrt w < a ∧
        0 < a - b * Real.sqrt w ∧ 0 < a + b * Real.sqrt w := by
      intro w hw
      have hsw_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw.1
      have hsw_lt : Real.sqrt w < 1 := by
        calc Real.sqrt w < Real.sqrt 1 := Real.sqrt_lt_sqrt hw.1.le hw.2
          _ = 1 := Real.sqrt_one
      have hz_pos : 0 < b * Real.sqrt w := mul_pos hb_pos hsw_pos
      have hz_lt_b : b * Real.sqrt w < b := by nlinarith
      exact ⟨hz_pos, hz_lt_b.trans_le hba, by linarith, by linarith⟩
    have hd_z : ∀ w ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ b * Real.sqrt x) ((b / 2) * w ^ (-1 / 2 : ℝ)) w := by
      intro w hw
      have hsq_eq : (fun x : ℝ ↦ b * Real.sqrt x) =ᶠ[𝓝 w] fun x : ℝ ↦ b * x ^ (1 / 2 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hw.1] with x (_ : 0 < x)
        rw [Real.sqrt_eq_rpow]
      have hd := ((hasDerivAt_id' w).rpow_const (p := (1 / 2 : ℝ))
        (Or.inl hw.1.ne')).const_mul b
      refine (hd.congr_of_eventuallyEq hsq_eq).congr_deriv ?_
      rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by ring]
      ring
    have hd1 : ∀ w ∈ Ioo (0 : ℝ) 1, HasDerivAt (symmAngularProfile ε a b) (Φ' w) w := by
      intro w hw
      obtain ⟨_, _, hm_pos, hp_pos⟩ := hz_bounds w hw
      have hdz := hd_z w hw
      have hp : HasDerivAt (fun x ↦ radialSqProfile ε (a + b * Real.sqrt x))
          (radialSqProfileDeriv1 ε (a + b * Real.sqrt w) * ((b / 2) * w ^ (-1 / 2 : ℝ))) w :=
        HasDerivAt.comp (h₂ := radialSqProfile ε) w
          (hasDerivAt_radialSqProfile hp_pos).1 (hdz.const_add a)
      have hm : HasDerivAt (fun x ↦ radialSqProfile ε (a - b * Real.sqrt x))
          (radialSqProfileDeriv1 ε (a - b * Real.sqrt w) * -((b / 2) * w ^ (-1 / 2 : ℝ))) w :=
        HasDerivAt.comp (h₂ := radialSqProfile ε) w
          (hasDerivAt_radialSqProfile hm_pos).1 (hdz.const_sub a)
      refine (hp.fun_add hm).congr_deriv ?_
      dsimp only [Φ']
      ring
    have hd2 : ∀ w ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ' (Φ'' w) w := by
      intro w hw
      obtain ⟨_, _, hm_pos, hp_pos⟩ := hz_bounds w hw
      have hdz := hd_z w hw
      have hdw : HasDerivAt (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ))
          ((-1 / 2 : ℝ) * w ^ (-3 / 2 : ℝ)) w := by
        refine ((hasDerivAt_id' w).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hw.1.ne')).congr_deriv ?_
        rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by ring]; ring
      have hp : HasDerivAt (fun x ↦ radialSqProfileDeriv1 ε (a + b * Real.sqrt x))
          (radialSqProfileDeriv2 ε (a + b * Real.sqrt w) * ((b / 2) * w ^ (-1 / 2 : ℝ))) w :=
        HasDerivAt.comp (h₂ := radialSqProfileDeriv1 ε) w
          (hasDerivAt_radialSqProfile hp_pos).2 (hdz.const_add a)
      have hm : HasDerivAt (fun x ↦ radialSqProfileDeriv1 ε (a - b * Real.sqrt x))
          (radialSqProfileDeriv2 ε (a - b * Real.sqrt w) * -((b / 2) * w ^ (-1 / 2 : ℝ))) w :=
        HasDerivAt.comp (h₂ := radialSqProfileDeriv1 ε) w
          (hasDerivAt_radialSqProfile hm_pos).2 (hdz.const_sub a)
      have hprod : HasDerivAt Φ'
          ((b / 2) * ((-1 / 2 : ℝ) * w ^ (-3 / 2 : ℝ) *
              (radialSqProfileDeriv1 ε (a + b * Real.sqrt w) -
                radialSqProfileDeriv1 ε (a - b * Real.sqrt w)) +
            w ^ (-1 / 2 : ℝ) *
              (radialSqProfileDeriv2 ε (a + b * Real.sqrt w) * ((b / 2) * w ^ (-1 / 2 : ℝ)) -
                radialSqProfileDeriv2 ε (a - b * Real.sqrt w) *
                  -((b / 2) * w ^ (-1 / 2 : ℝ))))) w :=
        (hdw.fun_mul (hp.fun_sub hm)).const_mul (b / 2)
      refine hprod.congr_deriv ?_
      dsimp only [Φ'']
      have hw_sqrt : Real.sqrt w = w ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow w
      have hw_pow : w ^ (1 / 2 : ℝ) * w ^ (-3 / 2 : ℝ) =
          w ^ (-1 / 2 : ℝ) * w ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_add hw.1, ← Real.rpow_add hw.1]
        norm_num
      rw [hw_sqrt]
      calc (b / 2) * ((-1 / 2 : ℝ) * w ^ (-3 / 2 : ℝ) *
              (radialSqProfileDeriv1 ε (a + b * w ^ (1 / 2 : ℝ)) -
                radialSqProfileDeriv1 ε (a - b * w ^ (1 / 2 : ℝ))) +
              w ^ (-1 / 2 : ℝ) *
                (radialSqProfileDeriv2 ε (a + b * w ^ (1 / 2 : ℝ)) *
                    (b / 2 * w ^ (-1 / 2 : ℝ)) -
                  radialSqProfileDeriv2 ε (a - b * w ^ (1 / 2 : ℝ)) *
                    -(b / 2 * w ^ (-1 / 2 : ℝ))))
          = (b / 2) ^ 2 * (w ^ (-1 / 2 : ℝ) * w ^ (-1 / 2 : ℝ)) *
              (radialSqProfileDeriv2 ε (a + b * w ^ (1 / 2 : ℝ)) +
                radialSqProfileDeriv2 ε (a - b * w ^ (1 / 2 : ℝ))) -
              (b / 4) * w ^ (-3 / 2 : ℝ) *
                (radialSqProfileDeriv1 ε (a + b * w ^ (1 / 2 : ℝ)) -
                  radialSqProfileDeriv1 ε (a - b * w ^ (1 / 2 : ℝ))) := by ring
        _ = (b / 4) * w ^ (-3 / 2 : ℝ) *
              (b * w ^ (1 / 2 : ℝ) *
                (radialSqProfileDeriv2 ε (a + b * w ^ (1 / 2 : ℝ)) +
                  radialSqProfileDeriv2 ε (a - b * w ^ (1 / 2 : ℝ))) -
                (radialSqProfileDeriv1 ε (a + b * w ^ (1 / 2 : ℝ)) -
                  radialSqProfileDeriv1 ε (a - b * w ^ (1 / 2 : ℝ)))) := by
          rw [← hw_pow]; ring
    have hΦ'_nn : ∀ w ∈ Ioo (0 : ℝ) 1, 0 ≤ Φ' w := by
      intro w hw
      obtain ⟨hz_pos, _, hm_pos, hp_pos⟩ := hz_bounds w hw
      have hmono := monotoneOn_radialSqProfileDeriv1 hε hm_pos hp_pos (by linarith)
      dsimp only [Φ']
      exact mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg hw.1.le _) (sub_nonneg.mpr hmono))
    have hΦ''_nn : ∀ w ∈ Ioo (0 : ℝ) 1, 0 ≤ Φ'' w := by
      intro w hw
      obtain ⟨hz_pos, hz_lt_a, _, _⟩ := hz_bounds w hw
      have hslope := deriv1_diff_le_mul_deriv2_sum hε hz_pos hz_lt_a
      dsimp only [Φ'']
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hw.1.le _))
        (sub_nonneg.mpr hslope)
    have hderiv_eq : EqOn (deriv (symmAngularProfile ε a b)) Φ' (Ioo 0 1) :=
      fun w hw ↦ (hd1 w hw).deriv
    refine ⟨monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
        (fun w hw ↦ by
          rw [interior_Icc] at hw
          exact (hd1 w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ by
          rw [interior_Icc] at hw
          rw [(hd1 w hw).deriv]
          exact hΦ'_nn w hw),
      convexOn_of_deriv2_nonneg (convex_Icc 0 1) hcont
        (fun w hw ↦ by
          rw [interior_Icc] at hw
          exact (hd1 w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ by
          rw [interior_Icc] at hw
          exact ((hd2 w hw).congr_of_eventuallyEq
            (hderiv_eq.eventuallyEq_of_mem
              (Ioo_mem_nhds hw.1 hw.2))).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ ?_)⟩
    rw [interior_Icc] at hw
    have hd2' := (hd2 w hw).congr_of_eventuallyEq
      (hderiv_eq.eventuallyEq_of_mem (Ioo_mem_nhds hw.1 hw.2))
    rw [Function.iterate_succ_apply', Function.iterate_one, hd2'.deriv]
    exact hΦ''_nn w hw

private lemma symmAngularProfile_add_le {ε a b u₁ u₂ : ℝ} (hε : 0 < ε)
    (hb : 0 ≤ b) (hba : b ≤ a) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hsum : u₁ + u₂ ≤ 1) :
    symmAngularProfile ε a b u₁ + symmAngularProfile ε a b u₂ ≤
      symmAngularProfile ε a b 0 + symmAngularProfile ε a b 1 := by
  obtain ⟨hmono, hconv⟩ := monotoneOn_and_convexOn_symmAngularProfile hε hb hba
  set s_u : ℝ := u₁ + u₂
  rcases (add_nonneg hu₁ hu₂).eq_or_lt with hs0 | hs_pos
  · have hu₁0 : u₁ = 0 := by linarith
    have hu₂0 : u₂ = 0 := by linarith
    rw [hu₁0, hu₂0]
    linarith [hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one]
  · set p : ℝ := u₁ / s_u
    set q : ℝ := u₂ / s_u
    have hp : 0 ≤ p := div_nonneg hu₁ hs_pos.le
    have hq : 0 ≤ q := div_nonneg hu₂ hs_pos.le
    have hpq : p + q = 1 := by dsimp [p, q, s_u]; field_simp [hs_pos.ne']
    have hs_mem : s_u ∈ Icc (0 : ℝ) 1 := ⟨hs_pos.le, hsum⟩
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    have hc1 := hconv.2 hs_mem h0_mem hp hq hpq
    have hc2 := hconv.2 hs_mem h0_mem hq hp (by linarith)
    simp only [smul_eq_mul, mul_zero, add_zero] at hc1 hc2
    have hp_mul : p * s_u = u₁ := div_mul_cancel₀ u₁ hs_pos.ne'
    have hq_mul : q * s_u = u₂ := div_mul_cancel₀ u₂ hs_pos.ne'
    rw [hp_mul] at hc1
    rw [hq_mul] at hc2
    have hcomb : symmAngularProfile ε a b u₁ + symmAngularProfile ε a b u₂ ≤
        symmAngularProfile ε a b s_u + symmAngularProfile ε a b 0 := by
      have hadd := add_le_add hc1 hc2
      calc symmAngularProfile ε a b u₁ + symmAngularProfile ε a b u₂
          ≤ (p + q) * symmAngularProfile ε a b s_u + (q + p) * symmAngularProfile ε a b 0 := by
            linarith
        _ = symmAngularProfile ε a b s_u + symmAngularProfile ε a b 0 := by
            rw [hpq, add_comm q p, hpq, one_mul, one_mul]
    linarith [hmono hs_mem h1_mem hsum]

private lemma secondDiff_radialSupersol_eq_symmAngularProfile {N : ℕ} {ε τ : ℝ}
    {x ξ : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (hτ : 0 ≤ τ)
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    secondDiff (radialSupersol ε) x (τ • ξ) =
      symmAngularProfile ε (‖x‖ ^ 2 + τ ^ 2) (2 * ‖x‖ * τ) (⟪‖x‖⁻¹ • x, ξ⟫_ℝ ^ 2) -
        2 * radialSupersol ε x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hξ_norm : ‖ξ‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ
  have hval : ∀ y : EuclideanSpace ℝ (Fin N),
      radialSupersol ε y = radialSqProfile ε (‖y‖ ^ 2) := fun y ↦ by
    rw [radialSupersol_eq_rpow_neg, radialSqProfile, Real.sqrt_sq (norm_nonneg y)]
  have hx_inner : ⟪x, τ • ξ⟫_ℝ = ‖x‖ * τ * ⟪‖x‖⁻¹ • x, ξ⟫_ℝ := by
    rw [inner_smul_right, inner_smul_left, RCLike.conj_to_real]
    field_simp [hr.ne']
  have hτ_norm : ‖τ • ξ‖ ^ 2 = τ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hτ, hξ_norm, mul_one]
  have hnp : ‖x + τ • ξ‖ ^ 2 = ‖x‖ ^ 2 + τ ^ 2 + 2 * ‖x‖ * τ * ⟪‖x‖⁻¹ • x, ξ⟫_ℝ := by
    rw [norm_add_sq_real, hx_inner, hτ_norm]; ring
  have hnm : ‖x - τ • ξ‖ ^ 2 = ‖x‖ ^ 2 + τ ^ 2 - 2 * ‖x‖ * τ * ⟪‖x‖⁻¹ • x, ξ⟫_ℝ := by
    rw [norm_sub_sq_real, hx_inner, hτ_norm]; ring
  rw [secondDiff_apply, hval (x + τ • ξ), hval (x - τ • ξ), hnp, hnm,
    symmAngularProfile, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 ⟪‖x‖⁻¹ • x, ξ⟫_ℝ with hnn | hneg
  · rw [abs_of_nonneg hnn]
  · rw [abs_of_neg hneg]
    ring_nf

private lemma closedBall_half_norm_subset_ne_zero {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ 0) :
    Metric.closedBall x (‖x‖ / 2) ⊆ {y : EuclideanSpace ℝ (Fin N) | y ≠ 0} := by
  intro y hy rfl
  rw [Metric.mem_closedBall, dist_zero_left] at hy
  linarith [norm_pos_iff.mpr hx]

private lemma integrableOn_secondDiff_radialSupersol {N : ℕ} {s ε : ℝ}
    {x ξ : EuclideanSpace ℝ (Fin N)} (hs₀ : 0 < s) (hs₁ : s < 1) (hε : 0 ≤ ε)
    (hx : x ≠ 0) (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    IntegrableOn (fun τ : ℝ ↦ secondDiff (radialSupersol ε) x (τ • ξ) / τ ^ (1 + 2 * s))
      (Set.Ioi 0) :=
  integrableOn_secondDiff_div_rpow_of_c2_near hs₀ hs₁ (measurable_radialSupersol ε)
    ⟨1, fun y ↦ by rw [abs_of_pos (radialSupersol_pos ε y)]; exact radialSupersol_le_one hε y⟩
    isOpen_ne (half_pos (norm_pos_iff.mpr hx)) (closedBall_half_norm_subset_ne_zero hx)
    (contDiffOn_radialSupersol ε) (fun _ _ ↦ rfl) hξ

private lemma unit_smul_mem_sphere {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma inner_unit_smul_sq_mem_Icc {N : ℕ} {x ξ : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0)
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ⟪‖x‖⁻¹ • x, ξ⟫_ℝ ^ 2 ∈ Icc (0 : ℝ) 1 := by
  have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by
    simpa only [mem_sphere_zero_iff_norm] using unit_smul_mem_sphere hx
  have h2 : ‖ξ‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ
  refine ⟨sq_nonneg _, ?_⟩
  have hcs := abs_real_inner_le_norm (‖x‖⁻¹ • x) ξ
  rw [h1, h2, mul_one] at hcs
  nlinarith [abs_le.mp hcs]

/-- For `x ≠ 0`, any orthogonal unit direction `x_perp` minimizes `directionalFracOp s · u x`
among all unit directions `ξ ∈ S^{N-1}` for `u = radialSupersol ε` (`0 < s < 1`, `0 < ε`). -/
theorem sInf_directionalFracOp_radialSupersol_eq {N : ℕ} {s ε : ℝ}
    {x x_perp : EuclideanSpace ℝ (Fin N)} (hs₀ : 0 < s) (hs₁ : s < 1) (hε : 0 < ε)
    (hx : x ≠ 0) (hx_perp : x_perp ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (horth : ⟪x, x_perp⟫_ℝ = 0) :
    sInf ((fun ξ ↦ directionalFracOp s ξ (radialSupersol ε) x) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) =
      directionalFracOp s x_perp (radialSupersol ε) x := by
  refine IsLeast.csInf_eq ⟨⟨x_perp, hx_perp, rfl⟩, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  dsimp only
  rw [directionalFracOp_apply, directionalFracOp_apply]
  refine mul_le_mul_of_nonneg_left ?_
    (Real.fracLaplacianConst_pos (by linarith) (by linarith)).le
  refine setIntegral_mono_on
    (integrableOn_secondDiff_radialSupersol hs₀ hs₁ hε.le hx hx_perp)
    (integrableOn_secondDiff_radialSupersol hs₀ hs₁ hε.le hx hξ)
    measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hτ _).le
  rw [secondDiff_radialSupersol_eq_symmAngularProfile hx hτ.le hx_perp,
    secondDiff_radialSupersol_eq_symmAngularProfile hx hτ.le hξ]
  have horth' : ⟪‖x‖⁻¹ • x, x_perp⟫_ℝ ^ 2 = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real, horth, mul_zero, zero_pow two_ne_zero]
  rw [horth']
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hba : 2 * ‖x‖ * τ ≤ ‖x‖ ^ 2 + τ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - τ)]
  have hmono := (monotoneOn_and_convexOn_symmAngularProfile hε (by positivity) hba).1
  have hmem := inner_unit_smul_sq_mem_Icc hx hξ
  linarith [hmono (left_mem_Icc.mpr zero_le_one) hmem hmem.1]

/-- For `x ≠ 0`, the radial unit direction `‖x‖⁻¹ • x` maximizes `directionalFracOp s · u x`
among all unit directions `ξ ∈ S^{N-1}` for `u = radialSupersol ε` (`0 < s < 1`, `0 < ε`). -/
theorem sSup_directionalFracOp_radialSupersol_eq {N : ℕ} {s ε : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hs₀ : 0 < s) (hs₁ : s < 1) (hε : 0 < ε) (hx : x ≠ 0) :
    sSup ((fun ξ ↦ directionalFracOp s ξ (radialSupersol ε) x) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) =
      directionalFracOp s (‖x‖⁻¹ • x) (radialSupersol ε) x := by
  have hx_hat := unit_smul_mem_sphere hx
  refine IsGreatest.csSup_eq ⟨⟨‖x‖⁻¹ • x, hx_hat, rfl⟩, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  dsimp only
  rw [directionalFracOp_apply, directionalFracOp_apply]
  refine mul_le_mul_of_nonneg_left ?_
    (Real.fracLaplacianConst_pos (by linarith) (by linarith)).le
  refine setIntegral_mono_on
    (integrableOn_secondDiff_radialSupersol hs₀ hs₁ hε.le hx hξ)
    (integrableOn_secondDiff_radialSupersol hs₀ hs₁ hε.le hx hx_hat)
    measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hτ _).le
  rw [secondDiff_radialSupersol_eq_symmAngularProfile hx hτ.le hξ,
    secondDiff_radialSupersol_eq_symmAngularProfile hx hτ.le hx_hat]
  have hself : ⟪‖x‖⁻¹ • x, ‖x‖⁻¹ • x⟫_ℝ ^ 2 = 1 := by
    have hn : ‖‖x‖⁻¹ • x‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hx_hat
    rw [real_inner_self_eq_norm_sq, hn, one_pow, one_pow]
  rw [hself]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hba : 2 * ‖x‖ * τ ≤ ‖x‖ ^ 2 + τ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - τ)]
  have hmono := (monotoneOn_and_convexOn_symmAngularProfile hε (by positivity) hba).1
  have hmem := inner_unit_smul_sq_mem_Icc hx hξ
  linarith [hmono hmem (right_mem_Icc.mpr zero_le_one) hmem.2]

/-- At any `x ≠ 0`, `isaacsOp s (radialSupersol ε) x` equals the sum of the directional operators
along any orthogonal unit vector `x_perp` and the radial unit vector `‖x‖⁻¹ • x`. -/
theorem isaacsOp_radialSupersol_eq {N : ℕ} {s ε : ℝ}
    {x x_perp : EuclideanSpace ℝ (Fin N)} (hs₀ : 0 < s) (hs₁ : s < 1) (hε : 0 < ε)
    (hx : x ≠ 0) (hx_perp : x_perp ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (horth : ⟪x, x_perp⟫_ℝ = 0) :
    isaacsOp s (radialSupersol ε) x =
      directionalFracOp s x_perp (radialSupersol ε) x +
        directionalFracOp s (‖x‖⁻¹ • x) (radialSupersol ε) x := by
  rw [isaacsOp_apply, sInf_directionalFracOp_radialSupersol_eq hs₀ hs₁ hε hx hx_perp horth,
    sSup_directionalFracOp_radialSupersol_eq hs₀ hs₁ hε hx]

/-- At any `x ≠ 0`, `truncatedLaplacian2Plus s (radialSupersol ε) x` is attained by the orthogonal
pair `(x_perp, ‖x‖⁻¹ • x)`. -/
theorem truncatedLaplacian2Plus_radialSupersol_eq {N : ℕ} {s ε : ℝ}
    {x x_perp : EuclideanSpace ℝ (Fin N)} (hs₀ : 0 < s) (hs₁ : s < 1) (hε : 0 < ε)
    (hx : x ≠ 0) (hx_perp : x_perp ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (horth : ⟪x, x_perp⟫_ℝ = 0) :
    truncatedLaplacian2Plus s (radialSupersol ε) x =
      directionalFracOp s x_perp (radialSupersol ε) x +
        directionalFracOp s (‖x‖⁻¹ • x) (radialSupersol ε) x := by
  have hx_hat := unit_smul_mem_sphere hx
  have horth_hat : ⟪x_perp, ‖x‖⁻¹ • x⟫_ℝ = 0 := by
    rw [inner_smul_right, real_inner_comm, horth, mul_zero]
  rw [truncatedLaplacian2Plus_apply]
  refine IsGreatest.csSup_eq ⟨⟨x_perp, hx_perp, ‖x‖⁻¹ • x, hx_hat, horth_hat, rfl⟩, ?_⟩
  rintro _ ⟨ξ₁, hξ₁, ξ₂, hξ₂, hξ_orth, rfl⟩
  have h1_int := integrableOn_secondDiff_radialSupersol hs₀ hs₁ hε.le hx hξ₁
  have h2_int := integrableOn_secondDiff_radialSupersol hs₀ hs₁ hε.le hx hξ₂
  have hp_int := integrableOn_secondDiff_radialSupersol hs₀ hs₁ hε.le hx hx_perp
  have hh_int := integrableOn_secondDiff_radialSupersol hs₀ hs₁ hε.le hx hx_hat
  simp only [directionalFracOp_apply, ← mul_add, ← integral_add h1_int h2_int,
    ← integral_add hp_int hh_int]
  refine mul_le_mul_of_nonneg_left ?_
    (Real.fracLaplacianConst_pos (by linarith) (by linarith)).le
  have hbessel : ⟪‖x‖⁻¹ • x, ξ₁⟫_ℝ ^ 2 + ⟪‖x‖⁻¹ • x, ξ₂⟫_ℝ ^ 2 ≤ 1 := by
    set u₀ : EuclideanSpace ℝ (Fin N) := ‖x‖⁻¹ • x
    have hu₀ : ‖u₀‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hx_hat
    have hn₁ : ‖ξ₁‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ₁
    have hn₂ : ‖ξ₂‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ₂
    set c₁ : ℝ := ⟪u₀, ξ₁⟫_ℝ
    set c₂ : ℝ := ⟪u₀, ξ₂⟫_ℝ
    have hnn : 0 ≤ ⟪u₀ - c₁ • ξ₁ - c₂ • ξ₂, u₀ - c₁ • ξ₁ - c₂ • ξ₂⟫_ℝ :=
      real_inner_self_nonneg
    have hexp : ⟪u₀ - c₁ • ξ₁ - c₂ • ξ₂, u₀ - c₁ • ξ₁ - c₂ • ξ₂⟫_ℝ = 1 - c₁ ^ 2 - c₂ ^ 2 := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu₀, hn₁, hn₂, hξ_orth,
        show ⟪ξ₂, ξ₁⟫_ℝ = 0 by rw [real_inner_comm, hξ_orth],
        show ⟪ξ₁, u₀⟫_ℝ = c₁ by rw [real_inner_comm],
        show ⟪ξ₂, u₀⟫_ℝ = c₂ by rw [real_inner_comm]]
      ring
    linarith
  refine setIntegral_mono_on (h1_int.add h2_int) (hp_int.add hh_int) measurableSet_Ioi
    fun τ (hτ : 0 < τ) ↦ ?_
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hτ _).le
  rw [secondDiff_radialSupersol_eq_symmAngularProfile hx hτ.le hξ₁,
    secondDiff_radialSupersol_eq_symmAngularProfile hx hτ.le hξ₂,
    secondDiff_radialSupersol_eq_symmAngularProfile hx hτ.le hx_perp,
    secondDiff_radialSupersol_eq_symmAngularProfile hx hτ.le hx_hat]
  have horth' : ⟪‖x‖⁻¹ • x, x_perp⟫_ℝ ^ 2 = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real, horth, mul_zero, zero_pow two_ne_zero]
  have hself : ⟪‖x‖⁻¹ • x, ‖x‖⁻¹ • x⟫_ℝ ^ 2 = 1 := by
    have hn : ‖‖x‖⁻¹ • x‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hx_hat
    rw [real_inner_self_eq_norm_sq, hn, one_pow, one_pow]
  rw [horth', hself]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hba : 2 * ‖x‖ * τ ≤ ‖x‖ ^ 2 + τ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - τ)]
  have hineq := symmAngularProfile_add_le hε (by positivity) hba (sq_nonneg _) (sq_nonneg _)
    hbessel
  linarith

/-- In dimension `N ≥ 2`, `isaacsOp s (radialSupersol ε) x` agrees with
`truncatedLaplacian2Plus s (radialSupersol ε) x` at every `x ≠ 0` (`0 < s < 1`, `0 < ε`). -/
theorem isaacsOp_radialSupersol_eq_truncatedLaplacian2Plus {N : ℕ} (hN : 2 ≤ N)
    {s ε : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hε : 0 < ε) (hx : x ≠ 0) :
    isaacsOp s (radialSupersol ε) x =
      truncatedLaplacian2Plus s (radialSupersol ε) x := by
  obtain ⟨x_perp, hx_perp, horth⟩ := exists_unit_orthogonal hN x
  rw [isaacsOp_radialSupersol_eq hs₀ hs₁ hε hx hx_perp horth,
    truncatedLaplacian2Plus_radialSupersol_eq hs₀ hs₁ hε hx hx_perp horth]

end ConvexProfile

/-! ### 3. Pointwise supersolution bound, corner non-touching at `0`, and main theorem -/

section SupersolutionProof

/-- Pointwise supersolution inequality for `radialSupersol ε` away from the origin (`N ≥ 2`,
`s, ε ∈ (0, 1)`):
`isaacsOp s (radialSupersol ε) x ≤ C_{2s} / (1 + ‖x‖)^(ε + 2s) * supersolIntegral s ε`. -/
theorem isaacsOp_radialSupersol_le {N : ℕ} (hN : 2 ≤ N) {s ε : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hx : x ≠ 0) :
    isaacsOp s (radialSupersol ε) x ≤
      Real.fracLaplacianConst (2 * s) / (1 + ‖x‖) ^ (ε + 2 * s) * supersolIntegral s ε := by
  obtain ⟨x_perp, hx_perp, horth⟩ := exists_unit_orthogonal hN x
  rw [isaacsOp_radialSupersol_eq hs₀ hs₁ hε₀ hx hx_perp horth, supersolIntegral_def]
  set r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  set R : ℝ := 1 + r
  have hR : 0 < R := by positivity
  set x_hat : EuclideanSpace ℝ (Fin N) := r⁻¹ • x
  have hx_hat : x_hat ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    unit_smul_mem_sphere hx
  have hx_hat_norm : ‖x_hat‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hx_hat
  have hx_perp_norm : ‖x_perp‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hx_perp
  have hx_eq : x = r • x_hat := (smul_inv_smul₀ hr.ne' x).symm
  -- First bound: radial direction x_hat
  have hhat_le :
      ∫ τ in Ioi (0 : ℝ), secondDiff (radialSupersol ε) x (τ • x_hat) / τ ^ (1 + 2 * s) ≤
        R ^ (-(ε + 2 * s)) *
          ∫ t in Ioi (0 : ℝ), ((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / t ^ (1 + 2 * s) := by
    let f_hat : ℝ → ℝ := fun τ ↦ secondDiff (radialSupersol ε) x (τ • x_hat) / τ ^ (1 + 2 * s)
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi f_hat 0 hR
    rw [mul_zero, smul_eq_mul] at hcomp
    have hsub_eq : ∫ τ in Ioi (0 : ℝ), f_hat τ = R * ∫ t in Ioi (0 : ℝ), f_hat (R * t) := by
      rw [hcomp, mul_inv_cancel_left₀ hR.ne']
    rw [hsub_eq]
    have hf_int : IntegrableOn (fun t : ℝ ↦ f_hat (R * t)) (Ioi 0) :=
      (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff f_hat 0 hR).mpr
        (by rw [mul_zero]; exact integrableOn_secondDiff_radialSupersol hs₀ hs₁ hε₀.le hx hx_hat)
    have hg_int := (integrableOn_supersolIntegral_first hs₀ hs₁ hε₀ hε₁).const_mul
      (R ^ (-ε - 1 - 2 * s))
    have hae_ne : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact (ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ 1} = 0)).mono fun _ h _ ↦ h
    have hmono : ∫ t in Ioi (0 : ℝ), f_hat (R * t) ≤
        ∫ t in Ioi (0 : ℝ),
          R ^ (-ε - 1 - 2 * s) * (((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / t ^ (1 + 2 * s)) := by
      refine integral_mono_ae hf_int hg_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_ne] with t (ht : 0 < t) hne
      dsimp only [f_hat]
      have hnp : ‖x + (R * t) • x_hat‖ = r + R * t := by
        rw [hx_eq, ← add_smul, norm_smul, Real.norm_of_nonneg (by positivity), hx_hat_norm, mul_one]
      have hnm : ‖x - (R * t) • x_hat‖ = |r - R * t| := by
        rw [hx_eq, ← sub_smul, norm_smul, Real.norm_eq_abs, hx_hat_norm, mul_one]
      rw [secondDiff_apply, radialSupersol_eq_rpow_neg, radialSupersol_eq_rpow_neg,
        radialSupersol_eq_rpow_neg, hnp, hnm, Real.mul_rpow hR.le ht.le]
      have hterm1 : (1 + (r + R * t)) ^ (-ε) = R ^ (-ε) * (1 + t) ^ (-ε) := by
        rw [show 1 + (r + R * t) = R * (1 + t) by dsimp [R]; ring,
          Real.mul_rpow hR.le (by positivity)]
      have h1mt_pos : 0 < |1 - t| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      have hbase_le : R * |1 - t| ≤ 1 + |r - R * t| := by
        have htri := abs_add_le 1 (r - R * t)
        rw [abs_one, show 1 + (r - R * t) = R * (1 - t) by dsimp [R]; ring,
          abs_mul, abs_of_pos hR] at htri
        exact htri
      have hterm2 : (1 + |r - R * t|) ^ (-ε) ≤ R ^ (-ε) * |1 - t| ^ (-ε) := by
        calc (1 + |r - R * t|) ^ (-ε)
            ≤ (R * |1 - t|) ^ (-ε) :=
              Real.rpow_le_rpow_of_nonpos (mul_pos hR h1mt_pos) hbase_le (by linarith)
          _ = R ^ (-ε) * |1 - t| ^ (-ε) := Real.mul_rpow hR.le h1mt_pos.le
      have hterm3 : 2 * (1 + r) ^ (-ε) = 2 * R ^ (-ε) := rfl
      have hnum_le : (1 + (r + R * t)) ^ (-ε) + (1 + |r - R * t|) ^ (-ε) - 2 * (1 + r) ^ (-ε) ≤
          R ^ (-ε) * ((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) := by
        linarith
      have hden_pos : 0 < R ^ (1 + 2 * s) * t ^ (1 + 2 * s) := by positivity
      calc ((1 + (r + R * t)) ^ (-ε) + (1 + |r - R * t|) ^ (-ε) - 2 * (1 + r) ^ (-ε)) /
              (R ^ (1 + 2 * s) * t ^ (1 + 2 * s))
          ≤ (R ^ (-ε) * ((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2)) /
              (R ^ (1 + 2 * s) * t ^ (1 + 2 * s)) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ = (R ^ (-ε) / R ^ (1 + 2 * s)) *
              (((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / t ^ (1 + 2 * s)) :=
            mul_div_mul_comm _ _ _ _
        _ = R ^ (-ε - 1 - 2 * s) *
              (((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / t ^ (1 + 2 * s)) := by
            rw [← Real.rpow_sub hR, show -ε - (1 + 2 * s) = -ε - 1 - 2 * s by ring]
    rw [MeasureTheory.integral_const_mul] at hmono
    have hR_exp : R * R ^ (-ε - 1 - 2 * s) = R ^ (-(ε + 2 * s)) := by
      calc R * R ^ (-ε - 1 - 2 * s)
          = R ^ (1 : ℝ) * R ^ (-ε - 1 - 2 * s) := by rw [Real.rpow_one]
        _ = R ^ (-(ε + 2 * s)) := by rw [← Real.rpow_add hR]; congr 1; ring
    calc R * ∫ t in Ioi (0 : ℝ), f_hat (R * t)
        ≤ R * (R ^ (-ε - 1 - 2 * s) *
            ∫ t in Ioi (0 : ℝ), ((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / t ^ (1 + 2 * s)) :=
          mul_le_mul_of_nonneg_left hmono hR.le
      _ = R ^ (-(ε + 2 * s)) *
            ∫ t in Ioi (0 : ℝ), ((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / t ^ (1 + 2 * s) := by
          rw [← mul_assoc, hR_exp]
  -- Second bound: orthogonal direction x_perp
  have hperp_le :
      ∫ τ in Ioi (0 : ℝ), secondDiff (radialSupersol ε) x (τ • x_perp) / τ ^ (1 + 2 * s) ≤
        R ^ (-(ε + 2 * s)) *
          (2 * ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2) ^ (-ε / 2) - 1) / t ^ (1 + 2 * s)) := by
    let f_perp : ℝ → ℝ := fun τ ↦
      secondDiff (radialSupersol ε) x (τ • x_perp) / τ ^ (1 + 2 * s)
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi f_perp 0 hR
    rw [mul_zero, smul_eq_mul] at hcomp
    have hsub_eq : ∫ τ in Ioi (0 : ℝ), f_perp τ = R * ∫ t in Ioi (0 : ℝ), f_perp (R * t) := by
      rw [hcomp, mul_inv_cancel_left₀ hR.ne']
    rw [hsub_eq]
    have hf_int : IntegrableOn (fun t : ℝ ↦ f_perp (R * t)) (Ioi 0) :=
      (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff f_perp 0 hR).mpr
        (by rw [mul_zero]; exact integrableOn_secondDiff_radialSupersol hs₀ hs₁ hε₀.le hx hx_perp)
    have hg_int := (integrableOn_supersolIntegral_second hs₀ hs₁ hε₀).const_mul
      (2 * R ^ (-ε - 1 - 2 * s))
    have hmono : ∫ t in Ioi (0 : ℝ), f_perp (R * t) ≤
        ∫ t in Ioi (0 : ℝ),
          (2 * R ^ (-ε - 1 - 2 * s)) * (((1 + t ^ 2) ^ (-ε / 2) - 1) / t ^ (1 + 2 * s)) := by
      refine setIntegral_mono_on hf_int hg_int measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      dsimp only [f_perp]
      have hnp : ‖x + (R * t) • x_perp‖ = Real.sqrt (r ^ 2 + (R * t) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg (x + (R * t) • x_perp)), norm_add_sq_real,
          inner_smul_right, horth, mul_zero, mul_zero, add_zero, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hR.le ht.le), hx_perp_norm, mul_one]
      have hnm : ‖x - (R * t) • x_perp‖ = Real.sqrt (r ^ 2 + (R * t) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg (x - (R * t) • x_perp)), norm_sub_sq_real,
          inner_smul_right, horth, mul_zero, mul_zero, sub_zero, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hR.le ht.le), hx_perp_norm, mul_one]
      rw [secondDiff_apply, radialSupersol_eq_rpow_neg, radialSupersol_eq_rpow_neg,
        radialSupersol_eq_rpow_neg, hnp, hnm, Real.mul_rpow hR.le ht.le]
      have hsq_le : R * Real.sqrt (1 + t ^ 2) ≤ 1 + Real.sqrt (r ^ 2 + (R * t) ^ 2) := by
        have h1 : 0 ≤ R * Real.sqrt (1 + t ^ 2) := by positivity
        have h2 : 0 ≤ 1 + Real.sqrt (r ^ 2 + (R * t) ^ 2) := by positivity
        have hr_le : r ≤ Real.sqrt (r ^ 2 + (R * t) ^ 2) := by
          calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr.le).symm
            _ ≤ Real.sqrt (r ^ 2 + (R * t) ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        have hsq1 : (R * Real.sqrt (1 + t ^ 2)) ^ 2 = R ^ 2 * (1 + t ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hsq2 : (1 + Real.sqrt (r ^ 2 + (R * t) ^ 2)) ^ 2 =
            1 + 2 * Real.sqrt (r ^ 2 + (R * t) ^ 2) + (r ^ 2 + (R * t) ^ 2) := by
          have hs := Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + (R * t) ^ 2)
          nlinarith
        have hR2 : R ^ 2 * (1 + t ^ 2) = 1 + 2 * r + r ^ 2 + (R * t) ^ 2 := by
          dsimp [R]; ring
        nlinarith
      have hpow_le : (1 + Real.sqrt (r ^ 2 + (R * t) ^ 2)) ^ (-ε) ≤
          R ^ (-ε) * (1 + t ^ 2) ^ (-ε / 2) := by
        calc (1 + Real.sqrt (r ^ 2 + (R * t) ^ 2)) ^ (-ε)
            ≤ (R * Real.sqrt (1 + t ^ 2)) ^ (-ε) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hsq_le (by linarith)
          _ = R ^ (-ε) * (Real.sqrt (1 + t ^ 2)) ^ (-ε) :=
              Real.mul_rpow hR.le (by positivity)
          _ = R ^ (-ε) * (1 + t ^ 2) ^ (-ε / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
              congr 2; ring
      have hnum_le : (1 + Real.sqrt (r ^ 2 + (R * t) ^ 2)) ^ (-ε) +
          (1 + Real.sqrt (r ^ 2 + (R * t) ^ 2)) ^ (-ε) - 2 * (1 + r) ^ (-ε) ≤
          2 * R ^ (-ε) * ((1 + t ^ 2) ^ (-ε / 2) - 1) := by
        have hR_def : (1 + r) ^ (-ε) = R ^ (-ε) := rfl
        linarith
      have hden_pos : 0 < R ^ (1 + 2 * s) * t ^ (1 + 2 * s) := by positivity
      calc ((1 + Real.sqrt (r ^ 2 + (R * t) ^ 2)) ^ (-ε) +
              (1 + Real.sqrt (r ^ 2 + (R * t) ^ 2)) ^ (-ε) - 2 * (1 + r) ^ (-ε)) /
              (R ^ (1 + 2 * s) * t ^ (1 + 2 * s))
          ≤ (2 * R ^ (-ε) * ((1 + t ^ 2) ^ (-ε / 2) - 1)) /
              (R ^ (1 + 2 * s) * t ^ (1 + 2 * s)) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ = ((2 * R ^ (-ε)) / R ^ (1 + 2 * s)) *
              (((1 + t ^ 2) ^ (-ε / 2) - 1) / t ^ (1 + 2 * s)) :=
            mul_div_mul_comm _ _ _ _
        _ = (2 * R ^ (-ε - 1 - 2 * s)) *
              (((1 + t ^ 2) ^ (-ε / 2) - 1) / t ^ (1 + 2 * s)) := by
            rw [mul_div_assoc, ← Real.rpow_sub hR,
              show -ε - (1 + 2 * s) = -ε - 1 - 2 * s by ring]
    rw [MeasureTheory.integral_const_mul] at hmono
    have hR_exp : R * (2 * R ^ (-ε - 1 - 2 * s)) = 2 * R ^ (-(ε + 2 * s)) := by
      calc R * (2 * R ^ (-ε - 1 - 2 * s))
          = 2 * (R ^ (1 : ℝ) * R ^ (-ε - 1 - 2 * s)) := by rw [Real.rpow_one]; ring
        _ = 2 * R ^ (-(ε + 2 * s)) := by
          rw [← Real.rpow_add hR]; congr 2; ring
    calc R * ∫ t in Ioi (0 : ℝ), f_perp (R * t)
        ≤ R * ((2 * R ^ (-ε - 1 - 2 * s)) *
            ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2) ^ (-ε / 2) - 1) / t ^ (1 + 2 * s)) :=
          mul_le_mul_of_nonneg_left hmono hR.le
      _ = R ^ (-(ε + 2 * s)) *
            (2 * ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2) ^ (-ε / 2) - 1) / t ^ (1 + 2 * s)) := by
          rw [← mul_assoc, hR_exp]; ring
  -- Combine both directions and multiply by C_{2s} > 0
  rw [directionalFracOp_apply, directionalFracOp_apply, ← mul_add]
  have hC : 0 ≤ Real.fracLaplacianConst (2 * s) :=
    (Real.fracLaplacianConst_pos (by linarith) (by linarith)).le
  have hsum := add_le_add hperp_le hhat_le
  have hR_div : R ^ (-(ε + 2 * s)) = 1 / (1 + ‖x‖) ^ (ε + 2 * s) := by
    rw [one_div, Real.rpow_neg hR.le]
  calc Real.fracLaplacianConst (2 * s) *
          ((∫ τ in Ioi (0 : ℝ),
              secondDiff (radialSupersol ε) x (τ • x_perp) / τ ^ (1 + 2 * s)) +
            ∫ τ in Ioi (0 : ℝ),
              secondDiff (radialSupersol ε) x (τ • x_hat) / τ ^ (1 + 2 * s))
      ≤ Real.fracLaplacianConst (2 * s) *
          (R ^ (-(ε + 2 * s)) *
            ((∫ t in Ioi (0 : ℝ), ((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / t ^ (1 + 2 * s)) +
              2 * ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2) ^ (-ε / 2) - 1) / t ^ (1 + 2 * s))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        linarith
    _ = Real.fracLaplacianConst (2 * s) / (1 + ‖x‖) ^ (ε + 2 * s) *
          ((∫ t in Ioi (0 : ℝ), ((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / t ^ (1 + 2 * s)) +
            2 * ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2) ^ (-ε / 2) - 1) / t ^ (1 + 2 * s)) := by
        rw [hR_div]; ring

/-- No $C^2$ function can touch `radialSupersol ε` (`ε > 0`, `N ≥ 1`) from below at the origin on
any closed ball `Metric.closedBall 0 r` (`r > 0`). -/
theorem not_touch_below_radialSupersol_zero {N : ℕ} (hN : 1 ≤ N) {ε r : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N))} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hU : IsOpen U)
    (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) r ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hφ0 : φ 0 = radialSupersol (N := N) ε 0) :
    ¬ ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) r, φ x ≤ radialSupersol ε x := by
  intro htouch
  have h0U : (0 : EuclideanSpace ℝ (Fin N)) ∈ U := hsub (Metric.mem_closedBall_self hr.le)
  have hdiff : DifferentiableAt ℝ φ 0 :=
    (hφ.contDiffAt (hU.mem_nhds h0U)).differentiableAt two_ne_zero
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := fderiv ℝ φ 0
  have hfd : HasFDerivAt φ L 0 := hdiff.hasFDerivAt
  have hdir_le : ∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 → L v ≤ -ε := by
    intro v hv
    have hline : HasDerivAt (fun t : ℝ ↦ φ (t • v)) (L v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
        simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
      have hfd0 : HasFDerivAt φ L ((0 : ℝ) • v) := by simpa only [zero_smul] using hfd
      exact hfd0.comp_hasDerivAt (0 : ℝ) h1
    have hrad : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-ε)) (-ε) 0 := by
      refine (((hasDerivAt_id' (0 : ℝ)).const_add 1).rpow_const (p := -ε)
        (Or.inl (by norm_num))).congr_deriv ?_
      rw [add_zero, Real.one_rpow]; ring
    have hlim_φ := hline.tendsto_slope_zero_right
    have hlim_u := hrad.tendsto_slope_zero_right
    refine le_of_tendsto_of_tendsto hlim_φ hlim_u ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    simp only [zero_smul, zero_add, add_zero, Real.one_rpow, smul_eq_mul]
    have ht_mem : t • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le, hv,
        mul_one]
      exact ht.2.le
    have hle := htouch (t • v) ht_mem
    rw [radialSupersol_eq_rpow_neg, norm_smul, Real.norm_of_nonneg ht.1.le, hv, mul_one] at hle
    have hφ0' : φ 0 = 1 := by rw [hφ0, radialSupersol_zero]
    rw [hφ0']
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.1.le)
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hpos := hdir_le e₀ he₀
  have hneg := hdir_le (-e₀) (by rw [norm_neg, he₀])
  rw [map_neg] at hneg
  linarith

/-- Whenever `supersolIntegral s ε ≤ 0` (`N ≥ 2`, `s, ε ∈ (0, 1)`), `radialSupersol ε` is an
entire viscosity supersolution of `isaacsOp s u = 0` on `ℝ^N`. -/
theorem isViscositySupersolution_radialSupersol_of_supersolIntegral_nonpos {N : ℕ} (hN : 2 ≤ N)
    {s ε : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hI : supersolIntegral s ε ≤ 0) :
    IsViscositySupersolution s Set.univ 0 (radialSupersol (N := N) ε) := by
  rw [isViscositySupersolution_iff]
  refine ⟨(continuous_radialSupersol ε).continuousOn.lowerSemicontinuousOn,
    measurable_radialSupersol ε, fun x₀ _ r hr U hU hsub φ hφ hφx₀ htouch ↦ ?_⟩
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    exact False.elim (not_touch_below_radialSupersol_zero (by omega) hε₀ hr hU hsub hφ hφx₀ htouch)
  · simp only [Pi.zero_apply]
    have hle_global : ∀ y, patchTest x₀ r φ (radialSupersol ε) y ≤ radialSupersol ε y := fun y ↦ by
      by_cases hy : y ∈ Metric.closedBall x₀ r
      · rw [patchTest_of_mem_closedBall hy]
        exact htouch y hy
      · rw [patchTest_of_notMem_closedBall hy]
    have hstep1 := isaacsOp_le_of_c2_near hs₀ hs₁ hle_global
      (by rw [patchTest_self hr.le, hφx₀])
      (measurable_patchTest (hφ.continuousOn.mono hsub) (measurable_radialSupersol ε))
      (isBounded_range_patchTest (hφ.continuousOn.mono hsub)
        (isBounded_range_radialSupersol hε₀.le))
      hU hr hsub hφ (fun _ hx ↦ patchTest_of_mem_closedBall hx)
      (measurable_radialSupersol ε) (isBounded_range_radialSupersol hε₀.le)
      isOpen_ne (half_pos (norm_pos_iff.mpr hx₀)) (closedBall_half_norm_subset_ne_zero hx₀)
      (contDiffOn_radialSupersol ε) (fun _ _ ↦ rfl)
    have hstep2 := isaacsOp_radialSupersol_le hN hs₀ hs₁ hε₀ hε₁ hx₀
    have hcoeff_nn : 0 ≤ Real.fracLaplacianConst (2 * s) / (1 + ‖x₀‖) ^ (ε + 2 * s) :=
      div_nonneg (Real.fracLaplacianConst_pos (by linarith) (by linarith)).le (by positivity)
    exact hstep1.trans (hstep2.trans (mul_nonpos_of_nonneg_of_nonpos hcoeff_nn hI))

/-- Failure of the unilateral Liouville property for the nonlocal degenerate Isaacs operator:
in every dimension `N ≥ 2` and for every `s ∈ (0, 1)`, there exists `ε ∈ (0, 1)` such that
`radialSupersol ε` is continuous, has bounded range, is nonconstant, and is an entire viscosity
supersolution of `isaacsOp s u = 0` on `ℝ^N`. -/
theorem exists_nontrivial_bounded_isViscositySupersolution {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      Continuous (radialSupersol (N := N) ε) ∧
      Bornology.IsBounded (Set.range (radialSupersol (N := N) ε)) ∧
      (∃ x y : EuclideanSpace ℝ (Fin N), radialSupersol ε x ≠ radialSupersol ε y) ∧
      IsViscositySupersolution s Set.univ 0 (radialSupersol (N := N) ε) := by
  obtain ⟨ε, ⟨hε₀, hε₁⟩, hneg⟩ := exists_eps_supersolIntegral_neg hs₀ hs₁
  exact ⟨ε, ⟨hε₀, hε₁⟩, continuous_radialSupersol ε, isBounded_range_radialSupersol hε₀.le,
    exists_ne_radialSupersol (by omega) hε₀,
    isViscositySupersolution_radialSupersol_of_supersolIntegral_nonpos hN hs₀ hs₁ hε₀ hε₁ hneg.le⟩

end SupersolutionProof

end Papers.arxiv_2310_11111
