module

/-
Source paper attribution (adapted work):
Title: A geometric approach to second-order differentiability of convex functions
Authors: Daniel Azagra, Anthony Cappello, Piotr Hajłasz
Source: arXiv:2303.06265v2 (https://arxiv.org/abs/2303.06265), DOI: 10.1090/bproc/190
Copyright © 2023 Daniel Azagra, Anthony Cappello, Piotr Hajłasz (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see Section 5
of the CC BY 4.0 legal code for the disclaimer of warranties).
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source paper.
No endorsement by the authors is implied.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2303_06265.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Differentiability of the Subdifferential at Second-Order Taylor Points (`arXiv:2303.06265v2`)

This file formalizes Section 5 of Daniel Azagra, Anthony Cappello, and Piotr Hajłasz,
*A geometric approach to second-order differentiability of convex functions* (`arXiv:2303.06265v2`),
proving that wherever a real-valued function $f : \mathbb{R}^n \to \mathbb{R}$ admits a
second-order Taylor expansion at $x$ with symmetric Hessian $H$, the subdifferential $\partial f$
is differentiable at $x$ with derivative $H$:
$$
  \lim_{y \to x} \sup_{\sigma_y \in \partial f(y)}
    \frac{|\sigma_y - \nabla f(x) - H(y - x)|}{|y - x|} = 0.
$$

Following Section 5 directly from `Papers.arxiv_2303_06265.HasSecondOrderTaylorAt`, the uniform
bound over all subgradients $\sigma \in \partial f(y)$ does not require convexity of $f$; convexity
on $\mathbb{R}^n$ ensures that $\partial f(y)$ is nonempty at every point $y$, making the supremum
over $\partial f(y)$ non-vacuous. To cover the case where the Taylor remainder vanishes
identically near $x$ without case-splitting on zero supremum remainders, the proof fixes a small
positive step ratio $t \in (0, 1]$ depending only on $\varepsilon$ and $\|H\|$.

## Main declarations

- `Papers.arxiv_2303_06265.nonempty_subdifferential_of_convexOn`: every globally convex
  real-valued function on a finite-dimensional real inner product space has a nonempty
  subdifferential at every point.
- `Papers.arxiv_2303_06265.eventually_forall_mem_subdifferential_norm_sub_div_le`: uniform
  $\varepsilon$-$\delta$ bound for every subgradient $\sigma \in \partial f(y)$ near a second-order
  Taylor point $x$.
- `Papers.arxiv_2303_06265.tendsto_sSup_subdifferential_div_norm`: the exact supremum limit over
  $\partial f(y)$ as $y \to x$ ($y \neq x$) for a globally convex function $f$ admitting a
  second-order Taylor expansion at $x$.
- `Papers.arxiv_2303_06265.tendsto_subgradient_selection_div_norm`: convergence to $0$ of the
  normalized first-order subgradient remainder along any local selection of subgradients.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.06265v2`), Section 1 and
Section 5:
- Theorem `\label{T8}` and equation `\eqref{eq13}` (lines 213–220, 661–736):
  `Papers.arxiv_2303_06265.tendsto_sSup_subdifferential_div_norm`,
  `Papers.arxiv_2303_06265.eventually_forall_mem_subdifferential_norm_sub_div_le`,
  `Papers.arxiv_2303_06265.tendsto_subgradient_selection_div_norm`,
  `Papers.arxiv_2303_06265.nonempty_subdifferential_of_convexOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open Filter Metric Set Topology
open scoped Asymptotics InnerProductSpace Matrix

/-! ### Private linear-algebra and remainder helpers -/

private lemma inner_toEuclideanLin_symm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (u w : EuclideanSpace ℝ (Fin n)) :
    ⟪H.toEuclideanLin u, w⟫_ℝ = ⟪u, H.toEuclideanLin w⟫_ℝ := by
  rw [real_inner_comm (H.toEuclideanLin w) u, inner_toEuclideanLin_eq_dotProduct,
    inner_toEuclideanLin_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hH.eq, dotProduct_comm]

private lemma quadratic_add_sub_self {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (u w : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * ⟪H.toEuclideanLin (u + w), u + w⟫_ℝ -
        (1 / 2 : ℝ) * ⟪H.toEuclideanLin u, u⟫_ℝ =
      ⟪H.toEuclideanLin u, w⟫_ℝ + (1 / 2 : ℝ) * ⟪H.toEuclideanLin w, w⟫_ℝ := by
  have hsym : ⟪H.toEuclideanLin w, u⟫_ℝ = ⟪H.toEuclideanLin u, w⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hH w u, real_inner_comm]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym]
  ring

private lemma fderiv_eq_inner_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x w : E) :
    fderiv ℝ f x w = ⟪gradient f x, w⟫_ℝ := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]

/-! ### Nonemptiness of the subdifferential and differentiability at Taylor points -/

/-- Every globally convex real-valued function on a finite-dimensional real inner product space
has a nonempty subdifferential at every point. -/
theorem nonempty_subdifferential_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (y : E) :
    (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) y).Nonempty := by
  obtain ⟨σ, hσ⟩ := hf.exists_forall_add_inner_le isOpen_univ (Set.mem_univ y)
  exact ⟨σ, (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).mpr fun z ↦ by
    simpa only [innerₗ_apply_apply] using hσ z (Set.mem_univ z)⟩

/-- Uniform quantitative differentiability of the subdifferential at a second-order Taylor point:
if `f : EuclideanSpace ℝ (Fin n) → ℝ` has a second-order Taylor expansion at `x` with symmetric
Hessian `H`, then for every `ε > 0`, eventually as `y → x` (`y ≠ x`), every subgradient
`σ ∈ ∂f(y)` satisfies `‖σ - gradient f x - H.toEuclideanLin (y - x)‖ / ‖y - x‖ ≤ ε`. -/
theorem eventually_forall_mem_subdifferential_norm_sub_div_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : HasSecondOrderTaylorAt f x H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[≠] x, ∀ σ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (f z : EReal)) y,
      ‖σ - gradient f x - H.toEuclideanLin (y - x)‖ / ‖y - x‖ ≤ ε := by
  let R : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    f z - f x - fderiv ℝ f x (z - x) - (1 / 2 : ℝ) * ⟪H.toEuclideanLin (z - x), z - x⟫_ℝ
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    H.toEuclideanLin.toContinuousLinearMap
  let M : ℝ := (1 / 2 : ℝ) * ‖L‖ + 5
  have hM_pos : 0 < M := by positivity
  let t : ℝ := min 1 (ε / M)
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε hM_pos)
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have hMt_le : M * t ≤ ε := by
    calc
      M * t ≤ M * (ε / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  have hR_o : R =o[𝓝 x] (fun z ↦ ‖z - x‖ ^ 2) := (hasSecondOrderTaylorAt_iff_isLittleO.mp hH).2.2
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hR_o.def (sq_pos_of_pos ht_pos))
  have hR_bound : ∀ z : EuclideanSpace ℝ (Fin n), dist z x < r → |R z| ≤ t ^ 2 * ‖z - x‖ ^ 2 := by
    intro z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z - x‖)] using hr hz
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨r / 2, half_pos hr_pos, fun y hy_ball hy_ne σ hσ ↦ ?_⟩
  have hyx : y ≠ x := hy_ne
  let u : EuclideanSpace ℝ (Fin n) := y - x
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have hu_lt : ‖u‖ < r / 2 := by simpa only [dist_eq_norm] using hy_ball
  let v : EuclideanSpace ℝ (Fin n) := σ - gradient f x - H.toEuclideanLin u
  change ‖v‖ / ‖u‖ ≤ ε
  by_cases hv : v = 0
  · simp [hv, hε.le]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : EuclideanSpace ℝ (Fin n) := (t * ‖u‖ / ‖v‖) • v
  have hw_norm : ‖w‖ = t * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hv_pos.ne']
  have hw_le_u : ‖w‖ ≤ ‖u‖ := by
    calc
      ‖w‖ = t * ‖u‖ := hw_norm
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ht_le_one hu_pos.le
      _ = ‖u‖ := one_mul _
  have hyw_sub : (y + w) - x = u + w := by simp only [u]; abel
  have huw_le : ‖u + w‖ ≤ 2 * ‖u‖ := by
    calc
      ‖u + w‖ ≤ ‖u‖ + ‖w‖ := norm_add_le u w
      _ ≤ ‖u‖ + ‖u‖ := by gcongr
      _ = 2 * ‖u‖ := by ring
  have hdist_y : dist y x < r := by
    rw [dist_eq_norm]
    exact hu_lt.trans (half_lt_self hr_pos)
  have hdist_yw : dist (y + w) x < r := by
    rw [dist_eq_norm, hyw_sub]
    calc
      ‖u + w‖ ≤ 2 * ‖u‖ := huw_le
      _ < 2 * (r / 2) := mul_lt_mul_of_pos_left hu_lt two_pos
      _ = r := by ring
  have hRy : |R y| ≤ t ^ 2 * ‖u‖ ^ 2 := hR_bound y hdist_y
  have hRyw : |R (y + w)| ≤ 4 * t ^ 2 * ‖u‖ ^ 2 := by
    calc
      |R (y + w)| ≤ t ^ 2 * ‖(y + w) - x‖ ^ 2 := hR_bound (y + w) hdist_yw
      _ = t ^ 2 * ‖u + w‖ ^ 2 := by rw [hyw_sub]
      _ ≤ t ^ 2 * (2 * ‖u‖) ^ 2 := by gcongr
      _ = 4 * t ^ 2 * ‖u‖ ^ 2 := by ring
  have hR_diff : R (y + w) - R y ≤ 5 * t ^ 2 * ‖u‖ ^ 2 := by
    linarith [(abs_le.mp hRyw).2, (abs_le.mp hRy).1]
  have hsubgrad : ⟪σ, w⟫_ℝ ≤ f (y + w) - f y := by
    have h := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin n))) f).mp hσ
      (y + w)
    simp only [innerₗ_apply_apply, add_sub_cancel_left] at h
    rw [real_inner_comm σ w] at h
    linarith
  have hf_diff : f (y + w) - f y =
      ⟪gradient f x, w⟫_ℝ + ⟪H.toEuclideanLin u, w⟫_ℝ +
        (1 / 2 : ℝ) * ⟪H.toEuclideanLin w, w⟫_ℝ + (R (y + w) - R y) := by
    have hquad := quadratic_add_sub_self hH.isSymm u w
    have hfd_add : fderiv ℝ f x (u + w) - fderiv ℝ f x u = ⟪gradient f x, w⟫_ℝ := by
      rw [map_add, add_sub_cancel_left, fderiv_eq_inner_gradient]
    have hRy_eq : f y = f x + fderiv ℝ f x u +
        (1 / 2 : ℝ) * ⟪H.toEuclideanLin u, u⟫_ℝ + R y := by
      dsimp only [R, u]; ring
    have hRyw_eq : f (y + w) = f x + fderiv ℝ f x (u + w) +
        (1 / 2 : ℝ) * ⟪H.toEuclideanLin (u + w), u + w⟫_ℝ + R (y + w) := by
      dsimp only [R]; rw [hyw_sub]; ring
    linarith
  have hquad_w : (1 / 2 : ℝ) * ⟪H.toEuclideanLin w, w⟫_ℝ ≤ (1 / 2 : ℝ) * ‖L‖ * t ^ 2 * ‖u‖ ^ 2 := by
    have h1 : ⟪H.toEuclideanLin w, w⟫_ℝ ≤ ‖L w‖ * ‖w‖ := by
      simpa only [L, LinearMap.coe_toContinuousLinearMap'] using
        real_inner_le_norm (H.toEuclideanLin w) w
    have h2 : ‖L w‖ * ‖w‖ ≤ ‖L‖ * ‖w‖ ^ 2 := by
      calc
        ‖L w‖ * ‖w‖ ≤ (‖L‖ * ‖w‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (L.le_opNorm w) (norm_nonneg w)
        _ = ‖L‖ * ‖w‖ ^ 2 := by ring
    have h3 : ⟪H.toEuclideanLin w, w⟫_ℝ ≤ ‖L‖ * (t * ‖u‖) ^ 2 := by
      rw [← hw_norm]; exact h1.trans h2
    nlinarith
  have hinner_vw : ⟪v, w⟫_ℝ = t * ‖u‖ * ‖v‖ := by
    rw [show w = (t * ‖u‖ / ‖v‖) • v from rfl, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hv_pos.ne']
  have hinner_vw_expand : ⟪v, w⟫_ℝ =
      ⟪σ, w⟫_ℝ - ⟪gradient f x, w⟫_ℝ - ⟪H.toEuclideanLin u, w⟫_ℝ := by
    simp only [v, inner_sub_left]
  have hkey : t * ‖u‖ * ‖v‖ ≤ (t * ‖u‖) * (M * t * ‖u‖) := by
    have hle : ⟪v, w⟫_ℝ ≤ (1 / 2 : ℝ) * ⟪H.toEuclideanLin w, w⟫_ℝ + (R (y + w) - R y) := by
      linarith
    have hbound : (1 / 2 : ℝ) * ⟪H.toEuclideanLin w, w⟫_ℝ + (R (y + w) - R y) ≤
        M * t ^ 2 * ‖u‖ ^ 2 := by
      dsimp only [M]
      linarith
    calc
      t * ‖u‖ * ‖v‖ = ⟪v, w⟫_ℝ := hinner_vw.symm
      _ ≤ M * t ^ 2 * ‖u‖ ^ 2 := hle.trans hbound
      _ = (t * ‖u‖) * (M * t * ‖u‖) := by ring
  have hv_le : ‖v‖ ≤ ε * ‖u‖ := by
    have htu_pos : 0 < t * ‖u‖ := mul_pos ht_pos hu_pos
    have h1 : ‖v‖ ≤ M * t * ‖u‖ :=
      le_of_mul_le_mul_left (by simpa only [mul_assoc] using hkey) htu_pos
    exact h1.trans (mul_le_mul_of_nonneg_right hMt_le hu_pos.le)
  exact (div_le_iff₀ hu_pos).mpr hv_le

/-- Differentiability of the subdifferential in supremum form: if `f : EuclideanSpace ℝ (Fin n) → ℝ`
is convex on the whole space and admits a second-order Taylor expansion at `x` with symmetric
Hessian `H`, then `sup_{σ ∈ ∂f(y)} ‖σ - gradient f x - H.toEuclideanLin (y - x)‖ / ‖y - x‖ → 0`
as `y → x` (`y ≠ x`). -/
theorem tendsto_sSup_subdifferential_div_norm {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : HasSecondOrderTaylorAt f x H) :
    Filter.Tendsto
      (fun y ↦ sSup ((fun σ ↦ ‖σ - gradient f x - H.toEuclideanLin (y - x)‖ / ‖y - x‖) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (f z : EReal)) y))
      (𝓝[≠] x) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_forall_mem_subdifferential_norm_sub_div_le hH (half_pos hε)] with y hy
  let S : Set ℝ := (fun σ ↦ ‖σ - gradient f x - H.toEuclideanLin (y - x)‖ / ‖y - x‖) ''
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (f z : EReal)) y
  have hne_sub :
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (f z : EReal)) y).Nonempty :=
    nonempty_subdifferential_of_convexOn hf y
  have hne : S.Nonempty := hne_sub.image _
  have hle : ∀ s ∈ S, s ≤ ε / 2 := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact hy σ hσ
  have hbdd : BddAbove S := ⟨ε / 2, hle⟩
  obtain ⟨σ₀, hσ₀⟩ := hne_sub
  have hsup_nonneg : 0 ≤ sSup S :=
    le_csSup_of_le hbdd ⟨σ₀, hσ₀, rfl⟩ (div_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsup_le : sSup S ≤ ε / 2 := csSup_le hne hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  exact hsup_le.trans_lt (half_lt_self hε)

/-- Along any local selection `σ` of subgradients of `f` near a second-order Taylor point `x` with
symmetric Hessian `H`, the normalized remainder
`‖σ y - gradient f x - H.toEuclideanLin (y - x)‖ / ‖y - x‖` tends to `0` as `y → x` (`y ≠ x`). -/
theorem tendsto_subgradient_selection_div_norm {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : HasSecondOrderTaylorAt f x H)
    {σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hσ : ∀ᶠ y in 𝓝[≠] x,
      σ y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (f z : EReal)) y) :
    Filter.Tendsto
      (fun y ↦ ‖σ y - gradient f x - H.toEuclideanLin (y - x)‖ / ‖y - x‖)
      (𝓝[≠] x) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_forall_mem_subdifferential_norm_sub_div_le hH (half_pos hε), hσ]
    with y hy hσy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (hy (σ y) hσy).trans_lt (half_lt_self hε)

end Papers.arxiv_2303_06265
