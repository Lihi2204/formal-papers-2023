/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Alyaseen, Nikolay Atanasov, Jorge
   Cortes, "Continuity and Boundedness of Minimum-Norm CBF-Safe Controllers", arXiv:2306.07398v1,
   https://arxiv.org/abs/2306.07398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07398.Appendix
public import Papers.arxiv_2306_07398.Discontinuity

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Boundedness and Unboundedness Conditions for Minimum-Norm Safe Controllers

First-order linearized conditions for local and global boundedness and unboundedness of the
minimum-norm CBF-safe feedback controller $u^*(x)$ near the boundary discontinuity locus
$\mathcal{Z}_h$, including both the sharp pointwise-differentiable ray-contrapositive derivation
and the Appendix A unit-sphere and Stolz–Cesàro derivation, neighborhood-ball and arbitrary-curve
boundedness, global boundedness on compact safe sets, and inevitability of unbounded controllers
under row-space independence (`arXiv:2306.07398v1`, Section 5).

## Main declarations

* `Papers.arxiv_2306_07398.tendsto_norm_minNormSafeController_comp_atTop_of_hasDerivAt`,
  `Papers.arxiv_2306_07398.tendsto_norm_minNormSafeController_ray_atTop_of_pos`,
  `Papers.arxiv_2306_07398.exists_curve_tendsto_norm_minNormSafeController_atTop`: unboundedness
  of $u^*$ along smooth curves tangent to $v$ (and along straight rays when $c_1 > 0$) whenever the
  first-order linear test $A(\bar{x}) v = [c_1, c_2, \mathbf{0}]^T$ admits a solution with
  $c_1 \ge 0$ and $c_2 < 0$.
* `Papers.arxiv_2306_07398.cbfLinearTest_of_limsup_norm_ray_eq_top_of_mem_domain`,
  `Papers.arxiv_2306_07398.cbfLinearTest_of_limsup_norm_ray_eq_top`,
  `Papers.arxiv_2306_07398.cbfLinearTest_of_limsup_norm_ray_eq_top_via_stolz_cesaro`,
  `Papers.arxiv_2306_07398.isBounded_minNormSafeController_ray_of_no_nontrivial_sol`:
  ray-contrapositive derivation showing that $\limsup_{t \to 0^+} \|u^*(\bar{x} + t v)\| = \infty$
  along a ray in $\mathcal{D}$ (or $\mathcal{C}$) forces $v$ to solve the first-order linear test
  with $c_2 \le 0$ (and $c_1 \ge 0$ when approaching from within $\mathcal{C}$ or tangentially),
  together with the resulting ray-boundedness criterion.
* `Papers.arxiv_2306_07398.isBounded_image_minNormSafeController_near_of_no_nontrivial_sol`,
  `Papers.arxiv_2306_07398.isBounded_minNormSafeController_along_curve_of_no_nontrivial_sol`, and
`Papers.arxiv_2306_07398.isBounded_image_minNormSafeController_of_no_nontrivial_sol_on_discontSet`
  — local boundedness of $u^*$ on $\mathcal{C} \cap B(\bar{x}, r)$ and along arbitrary curves in
  $\mathcal{C}$ approaching $\bar{x}$, and global boundedness on compact $\mathcal{C}$ when
  $\mathcal{Z}_{h,\alpha} \subseteq \partial \mathcal{C}$ and the linear test has no nontrivial
  solution with $c_1 \ge 0$ and $c_2 \le 0$ on $\mathcal{Z}_h$.
* `Papers.arxiv_2306_07398.exists_cbfLinearTest_of_row_disjoint`,
  `Papers.arxiv_2306_07398.unbounded_minNormSafeController_of_row_disjoint`: solvability of the
  linear test for arbitrary $(c_1, c_2) \in \mathbb{R}^2$ and inevitability of unbounded $u^*$ when
  the first two rows of $A(\bar{x})$ are linearly independent and their span is disjoint from the
  span of the input-gain rows.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.07398v1`, Section 5):
* `\label{thm:mimoBoundedness}`(i) (`main.tex:1233-1236, 1267-1315`, repaired for $c_1 = 0$):
  `Papers.arxiv_2306_07398.tendsto_norm_minNormSafeController_comp_atTop_of_hasDerivAt`,
  `Papers.arxiv_2306_07398.tendsto_norm_minNormSafeController_ray_atTop_of_pos`,
  `Papers.arxiv_2306_07398.exists_curve_tendsto_norm_minNormSafeController_atTop`.
* `\label{thm:mimoBoundedness}`(ii) (`main.tex:1238-1240, 1316-1377`):
  `Papers.arxiv_2306_07398.cbfLinearTest_of_limsup_norm_ray_eq_top_of_mem_domain`,
  `Papers.arxiv_2306_07398.cbfLinearTest_of_limsup_norm_ray_eq_top`,
  `Papers.arxiv_2306_07398.cbfLinearTest_of_limsup_norm_ray_eq_top_via_stolz_cesaro`,
  `Papers.arxiv_2306_07398.isBounded_minNormSafeController_ray_of_no_nontrivial_sol`,
  `Papers.arxiv_2306_07398.isBounded_image_minNormSafeController_near_of_no_nontrivial_sol`,
  `Papers.arxiv_2306_07398.isBounded_minNormSafeController_along_curve_of_no_nontrivial_sol`.
* Section 5 Corollary (`main.tex:1534-1538`, repaired):
`Papers.arxiv_2306_07398.isBounded_image_minNormSafeController_of_no_nontrivial_sol_on_discontSet`
* `\label{rem:inevitable}` (`main.tex:1596-1606`):
  `Papers.arxiv_2306_07398.exists_cbfLinearTest_of_row_disjoint`,
  `Papers.arxiv_2306_07398.unbounded_minNormSafeController_of_row_disjoint`.

## Formalization Notes

Two statement discrepancies in Section 5 of `arXiv:2306.07398v1` are repaired here (with
counterexamples documented in `README.md#formalization-notes`):
* `\label{thm:mimoBoundedness}`(i) (`main.tex:1233-1236`): when $c_1 = 0$ and $c_2 < 0$, the
  straight ray $\bar{x} + t v$ is tangent to $\partial \mathcal{C}$ and can leave both
  $\mathcal{C}$ and the CBF domain $\mathcal{D}$ for all $t > 0$ (for example on the strictly
  convex unit disk). For $c_1 > 0$, the straight ray remains inside $\mathcal{C}$ for small
  $t > 0$ and $\|u^*(\bar{x} + t v)\| \to \infty$; for all $c_1 \ge 0$ (including $c_1 = 0$), a
  smooth curve $\gamma(t) \in \mathcal{C}$ with $\gamma(0) = \bar{x}$ and $\gamma'(0) = v$ yields
  $\|u^*(\gamma(t))\| \to \infty$ as $t \to 0^+$, so $u^*$ is unbounded on
  $\mathcal{C} \cap B(\bar{x}, r)$ for every $r > 0$.
* Section 5 Corollary (`main.tex:1534-1538`): global boundedness of $u^*$ on a compact safe set
  $\mathcal{C}$ from the linear test on $\mathcal{Z}_h$ requires excluding interior points of
  $\mathcal{Z}_{h,\alpha}$ via $\mathcal{Z}_{h,\alpha} \subseteq \partial \mathcal{C}$ (achieved,
  when $h > 0$ on $\mathrm{interior}(\mathcal{C})$, by redesigning $\alpha$ as in
  `Papers.arxiv_2306_07398.exists_isCBFOn_cbfDiscontSetAlpha_subset_frontier`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07398

open Bornology Filter InnerProductSpace Metric Set
open scoped InnerProductSpace NNReal Topology

private lemma tendsto_div_nhdsGT_zero_of_hasDerivAt {φ : ℝ → ℝ} {c : ℝ}
    (h0 : φ 0 = 0) (hd : HasDerivAt φ c 0) :
    Tendsto (fun t : ℝ ↦ φ t / t) (𝓝[>] 0) (𝓝 c) :=
  ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)).congr fun t ↦ by
    rw [slope_def_field, h0, sub_zero, sub_zero]

private lemma tendsto_barrier_ray_slope {n m : ℕ}
    {X D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set ℝ} {α : ℝ → ℝ}
    (hcbf : IsCBFOn X f g h s α D) (hh : ContDiffOn ℝ 2 h X)
    {xBar v : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ cbfDiscontSet X f g h) (hxBar_X : xBar ∈ X) :
    Tendsto (fun t : ℝ ↦ h (xBar + t • v) / t) (𝓝[>] 0) (𝓝 ⟪gradient h xBar, v⟫_ℝ) := by
  obtain ⟨hh0, _, _⟩ := cbfDiscontSet_boundary_values hcbf hxBar hxBar_X
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xBar + t • v
  have hγ0 : γ 0 = xBar := by simp [γ]
  have hh_diff : DifferentiableAt ℝ h xBar :=
    ((hh xBar hxBar_X).contDiffAt (hcbf.isOpen_domain.mem_nhds hxBar_X)).differentiableAt
      two_ne_zero
  have hγ_deriv : HasDerivAt γ v 0 := by
    simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xBar
  have hhγ_deriv : HasDerivAt (h ∘ γ) ⟪gradient h xBar, v⟫_ℝ 0 := by
    have hd : HasFDerivAt h (fderiv ℝ h xBar) (γ 0) := by rw [hγ0]; exact hh_diff.hasFDerivAt
    have hc := hd.comp_hasDerivAt 0 hγ_deriv
    rwa [← inner_gradient_left] at hc
  exact tendsto_div_nhdsGT_zero_of_hasDerivAt (by rw [zero_smul, add_zero, hh0]) hhγ_deriv

/-! ### 1. Unboundedness along curves and rays -/

section UnboundedDirections

variable {n m : ℕ}
  {X D : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set ℝ} {α : ℝ → ℝ}

/-- If `xBar ∈ cbfDiscontSet X f g h ∩ X`, `h ∈ C²(X)`, `f`, each `g i`, and `α` are differentiable
at `xBar` (resp. `0`), and `γ : ℝ → EuclideanSpace ℝ (Fin n)` satisfies `γ 0 = xBar`,
`HasDerivAt γ v 0`, and `γ t ∈ D` for sufficiently small `t > 0`, where
`⟪cbfBetaDrift f h α xBar, v⟫_ℝ < 0` and `cbfBetaGMap g h xBar v = 0`, then
`‖minNormSafeController f g h α (γ t)‖ → +∞` as `t → 0⁺`. -/
theorem tendsto_norm_minNormSafeController_comp_atTop_of_hasDerivAt
    (hcbf : IsCBFOn X f g h s α D) (hh : ContDiffOn ℝ 2 h X)
    {xBar v : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ cbfDiscontSet X f g h) (hxBar_X : xBar ∈ X)
    (hf : DifferentiableAt ℝ f xBar) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) xBar)
    (hα : DifferentiableAt ℝ α 0)
    (hneg : ⟪cbfBetaDrift f h α xBar, v⟫_ℝ < 0) (hG : cbfBetaGMap g h xBar v = 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ0 : γ 0 = xBar) (hγ_deriv : HasDerivAt γ v 0)
    (hγD : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ D) :
    Tendsto (fun t : ℝ ↦ ‖minNormSafeController f g h α (γ t)‖) (𝓝[>] 0) atTop := by
  obtain ⟨hh0, hN0, hG0⟩ := cbfDiscontSet_boundary_values hcbf hxBar hxBar_X
  have hN_fd : HasFDerivAt (cbfDriftMargin f h α) (innerSL ℝ (cbfBetaDrift f h α xBar)) (γ 0) := by
    rw [hγ0]
    exact hasFDerivAt_cbfDriftMargin hcbf.isOpen_domain hxBar_X hh hf (by rwa [hh0])
  have hG_fd : HasFDerivAt (gradG g h) (cbfBetaGCLM g h xBar) (γ 0) := by
    rw [hγ0]
    exact hasFDerivAt_gradG hcbf.isOpen_domain hxBar_X hh hg
  have hN_deriv : HasDerivAt (cbfDriftMargin f h α ∘ γ) ⟪cbfBetaDrift f h α xBar, v⟫_ℝ 0 := by
    simpa only [innerSL_apply_apply] using hN_fd.comp_hasDerivAt 0 hγ_deriv
  have hG_deriv : HasDerivAt (gradG g h ∘ γ) (0 : EuclideanSpace ℝ (Fin m)) 0 := by
    simpa only [cbfBetaGCLM_apply, hG] using hG_fd.comp_hasDerivAt 0 hγ_deriv
  have hN_slope : Tendsto (fun t : ℝ ↦ cbfDriftMargin f h α (γ t) / t) (𝓝[>] 0)
      (𝓝 ⟪cbfBetaDrift f h α xBar, v⟫_ℝ) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt (by rw [hγ0, hN0]) hN_deriv
  have hG_slope : Tendsto (fun t : ℝ ↦ ‖gradG g h (γ t)‖ / t) (𝓝[>] 0) (𝓝 0) := by
    have hnorm := ((hasDerivAt_iff_tendsto_slope.mp hG_deriv).mono_left (nhdsGT_le_nhdsNE 0)).norm
    rw [norm_zero] at hnorm
    refine hnorm.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
    rw [slope_def_module, Function.comp_apply, Function.comp_apply, hγ0, hG0, sub_zero, sub_zero,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_eq_div]
  have hneg_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, cbfDriftMargin f h α (γ t) < 0 := by
    filter_upwards [self_mem_nhdsWithin, hN_slope.eventually (Iio_mem_nhds hneg)] with t ht hsl
    have hmul : cbfDriftMargin f h α (γ t) / t * t < 0 := mul_neg_of_neg_of_pos hsl ht
    rwa [div_mul_cancel₀ _ ht.ne'] at hmul
  have hden_nhdsGT : Tendsto (fun t : ℝ ↦ ‖gradG g h (γ t)‖ / t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hG_slope ?_
    filter_upwards [self_mem_nhdsWithin, hγD, hneg_ev] with t ht htD htneg
    exact div_pos (norm_pos_iff.mpr (gradG_ne_zero_of_mem_nonzeroControlSet hcbf
      (mem_nonzeroControlSet_iff.mpr ⟨htD, htneg⟩))) ht
  have hprod_top := Filter.Tendsto.pos_mul_atTop (neg_pos.mpr hneg)
    (hN_slope.neg.congr fun t ↦ (neg_div _ _).symm) (tendsto_inv_nhdsGT_zero.comp hden_nhdsGT)
  refine hprod_top.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hγD, hneg_ev] with t ht htD htneg
  rw [norm_minNormSafeController_of_neg hcbf (mem_nonzeroControlSet_iff.mpr ⟨htD, htneg⟩)]
  change -cbfDriftMargin f h α (γ t) / t * (‖gradG g h (γ t)‖ / t)⁻¹ =
    -cbfDriftMargin f h α (γ t) / ‖gradG g h (γ t)‖
  rw [inv_div, div_mul_div_cancel₀ ht.ne']

/-- If `v` solves `cbfLinearTest f g h α xBar v c₁ c₂` at `xBar ∈ cbfDiscontSet X f g h ∩ X` with
`0 < c₁` and `c₂ < 0`, then the straight ray `xBar + t • v` lies in `cbfSafeSet X h` for
sufficiently small `t > 0`, `‖minNormSafeController f g h α (xBar + t • v)‖ → +∞` as `t → 0⁺`, and
`minNormSafeController f g h α` is unbounded on `cbfSafeSet X h`. -/
theorem tendsto_norm_minNormSafeController_ray_atTop_of_pos
    (hcbf : IsCBFOn X f g h s α D) (hh : ContDiffOn ℝ 2 h X)
    {xBar v : EuclideanSpace ℝ (Fin n)} {c₁ c₂ : ℝ}
    (hxBar : xBar ∈ cbfDiscontSet X f g h) (hxBar_X : xBar ∈ X)
    (hf : DifferentiableAt ℝ f xBar) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) xBar)
    (hα : DifferentiableAt ℝ α 0)
    (htest : cbfLinearTest f g h α xBar v c₁ c₂) (hc₁ : 0 < c₁) (hc₂ : c₂ < 0) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, xBar + t • v ∈ cbfSafeSet X h) ∧
      Tendsto (fun t : ℝ ↦ ‖minNormSafeController f g h α (xBar + t • v)‖) (𝓝[>] 0) atTop ∧
      ¬ Bornology.IsBounded (minNormSafeController f g h α '' cbfSafeSet X h) := by
  obtain ⟨h1, h2, h3⟩ := (cbfLinearTest_iff f g h α xBar v c₁ c₂).mp htest
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xBar + t • v
  have hγ0 : γ 0 = xBar := by simp [γ]
  have hγ_deriv : HasDerivAt γ v 0 := by
    simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xBar
  have hγ_tend : Tendsto γ (𝓝[>] 0) (𝓝 xBar) :=
    (hγ0 ▸ hγ_deriv.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hh_slope : Tendsto (fun t : ℝ ↦ h (γ t) / t) (𝓝[>] 0) (𝓝 c₁) := by
    simpa [γ, h1] using tendsto_barrier_ray_slope hcbf hh hxBar hxBar_X (v := v)
  have hrayC : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ cbfSafeSet X h := by
    filter_upwards [self_mem_nhdsWithin, hγ_tend.eventually (hcbf.isOpen_domain.mem_nhds hxBar_X),
      hh_slope.eventually (Ioi_mem_nhds hc₁)] with t ht htX hsl
    have hpos : 0 < h (γ t) := by
      have hmul : 0 < h (γ t) / t * t := mul_pos hsl ht
      rwa [div_mul_cancel₀ _ ht.ne'] at hmul
    exact mem_cbfSafeSet_iff.mpr ⟨htX, hpos.le⟩
  have htop := tendsto_norm_minNormSafeController_comp_atTop_of_hasDerivAt hcbf hh hxBar hxBar_X
    hf hg hα (by rwa [h2]) h3 hγ0 hγ_deriv (hrayC.mono fun _ ht ↦ hcbf.cbfSafeSet_subset ht)
  refine ⟨hrayC, htop, fun hbdd ↦ ?_⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))).mp hbdd
  obtain ⟨t, htC, htR⟩ := (hrayC.and (htop.eventually (Ici_mem_atTop (R + 1)))).exists
  have hmem := hR ⟨γ t, htC, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith

/-- If `v` solves `cbfLinearTest f g h α xBar v c₁ c₂` at `xBar ∈ cbfDiscontSet X f g h ∩ X` with
`0 ≤ c₁` and `c₂ < 0`, then there exists a smooth curve `γ : ℝ → EuclideanSpace ℝ (Fin n)` with
`γ 0 = xBar` and `HasDerivAt γ v 0` staying in `cbfSafeSet X h` for sufficiently small `t > 0` along
which `‖minNormSafeController f g h α (γ t)‖ → +∞` as `t → 0⁺`. Consequently,
`minNormSafeController f g h α` is unbounded on `cbfSafeSet X h ∩ Metric.ball xBar r` for every
`r > 0`, and unbounded on `cbfSafeSet X h`. -/
theorem exists_curve_tendsto_norm_minNormSafeController_atTop
    (hcbf : IsCBFOn X f g h s α D) (hh : ContDiffOn ℝ 2 h X)
    {xBar v : EuclideanSpace ℝ (Fin n)} {c₁ c₂ : ℝ}
    (hxBar : xBar ∈ cbfDiscontSet X f g h) (hxBar_X : xBar ∈ X)
    (hf : DifferentiableAt ℝ f xBar) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) xBar)
    (hα : DifferentiableAt ℝ α 0)
    (htest : cbfLinearTest f g h α xBar v c₁ c₂) (hc₁ : 0 ≤ c₁) (hc₂ : c₂ < 0) :
    (∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        γ 0 = xBar ∧ HasDerivAt γ v 0 ∧
        (∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ cbfSafeSet X h) ∧
        Tendsto (fun t : ℝ ↦ ‖minNormSafeController f g h α (γ t)‖) (𝓝[>] 0) atTop) ∧
      (∀ r > (0 : ℝ),
        ¬ Bornology.IsBounded (minNormSafeController f g h α ''
          (cbfSafeSet X h ∩ Metric.ball xBar r))) ∧
      ¬ Bornology.IsBounded (minNormSafeController f g h α '' cbfSafeSet X h) := by
  obtain ⟨hh0, _, _⟩ := cbfDiscontSet_boundary_values hcbf hxBar hxBar_X
  obtain ⟨hxfr, _, _⟩ := mem_cbfDiscontSet_iff.mp hxBar
  obtain ⟨h1, h2, h3⟩ := (cbfLinearTest_iff f g h α xBar v c₁ c₂).mp htest
  have hcurve : ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      γ 0 = xBar ∧ HasDerivAt γ v 0 ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ cbfSafeSet X h) ∧
      Tendsto (fun t : ℝ ↦ ‖minNormSafeController f g h α (γ t)‖) (𝓝[>] 0) atTop := by
    rcases lt_or_eq_of_le hc₁ with hc₁_pos | hc₁_zero
    · obtain ⟨hrayC, htop, _⟩ := tendsto_norm_minNormSafeController_ray_atTop_of_pos hcbf hh
        hxBar hxBar_X hf hg hα htest hc₁_pos hc₂
      exact ⟨fun t ↦ xBar + t • v, by simp,
        by simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xBar,
        hrayC, htop⟩
    · have hgv0 : ⟪gradient h xBar, v⟫_ℝ = 0 := h1.trans hc₁_zero.symm
      set w : EuclideanSpace ℝ (Fin n) := gradient h xBar
      set q : ℝ := ⟪fderiv ℝ (gradient h) xBar v, v⟫_ℝ
      set M : ℝ := (|q| + 1) / (2 * ‖w‖ ^ 2)
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xBar + t • v + (M * t ^ 2) • w
      have hγ0 : γ 0 = xBar := by simp [γ]
      have hγ_hasDeriv : ∀ t : ℝ, HasDerivAt γ (v + (2 * M * t) • w) t := fun t ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ xBar + s • v) v t := by
          simpa [one_smul] using ((hasDerivAt_id t).smul_const v).const_add xBar
        have hquad : HasDerivAt (fun s : ℝ ↦ M * s ^ 2) (2 * M * t) t := by
          convert (hasDerivAt_pow 2 t).const_mul M using 1
          ring
        exact hlin.add (hquad.smul_const w)
      have hγ_deriv0 : HasDerivAt γ v 0 := by simpa using hγ_hasDeriv 0
      have hγX_nhds : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ X :=
        (hγ0 ▸ hγ_deriv0.continuousAt.tendsto).eventually (hcbf.isOpen_domain.mem_nhds hxBar_X)
      let φ : ℝ → ℝ := h ∘ γ
      let φ' : ℝ → ℝ := fun t ↦ ⟪gradient h (γ t), v + (2 * M * t) • w⟫_ℝ
      have hφ_deriv : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt φ (φ' t) t := by
        filter_upwards [hγX_nhds] with t htX
        have hd := (((hh (γ t) htX).contDiffAt (hcbf.isOpen_domain.mem_nhds htX)).differentiableAt
          two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ_hasDeriv t)
        simpa [φ, φ', inner_gradient_left] using hd
      have hφ'0 : φ' 0 = 0 := by
        dsimp only [φ']; rw [hγ0, mul_zero, zero_smul, add_zero]; exact hgv0
      have hgrad_γ_deriv : HasDerivAt (fun t : ℝ ↦ gradient h (γ t))
          (fderiv ℝ (gradient h) xBar v) 0 := by
        have hgd : HasFDerivAt (gradient h) (fderiv ℝ (gradient h) xBar) (γ 0) := by
          rw [hγ0]
          exact (differentiableAt_gradient_of_contDiffOn hcbf.isOpen_domain hxBar_X hh).hasFDerivAt
        exact hgd.comp_hasDerivAt 0 hγ_deriv0
      have hvel_deriv : HasDerivAt (fun t : ℝ ↦ v + (2 * M * t) • w) ((2 * M) • w) 0 :=
        ((by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * M) :
          HasDerivAt (fun t : ℝ ↦ 2 * M * t) (2 * M) 0).smul_const w).const_add v
      have hφ'_deriv : HasDerivAt φ' (q + 2 * M * ‖w‖ ^ 2) 0 := by
        convert hgrad_γ_deriv.inner ℝ hvel_deriv using 1
        simp only [hγ0, mul_zero, zero_smul, add_zero, real_inner_smul_right, q, w,
          real_inner_self_eq_norm_sq, add_comm]
      have hw_ne : ‖w‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (hcbf.gradient_ne_zero_of_mem_frontier hxfr)
      have hsec_pos : 0 < q + 2 * M * ‖w‖ ^ 2 := by
        have hM_mul : 2 * M * ‖w‖ ^ 2 = |q| + 1 := by dsimp only [M]; field_simp [hw_ne]
        linarith [hM_mul, neg_abs_le q]
      have hφ'_slope := tendsto_div_nhdsGT_zero_of_hasDerivAt hφ'0 hφ'_deriv
      have hφ'_pos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < φ' t := by
        filter_upwards [self_mem_nhdsWithin, hφ'_slope.eventually (Ioi_mem_nhds hsec_pos)] with t
          ht hsl
        have hmul : 0 < φ' t / t * t := mul_pos hsl ht
        rwa [div_mul_cancel₀ _ ht.ne'] at hmul
      obtain ⟨δ₁, hδ₁_pos, hδ₁_deriv⟩ := Metric.mem_nhds_iff.mp hφ_deriv
      obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhdsWithin_iff.mp hφ'_pos_ev
      obtain ⟨δ₃, hδ₃_pos, hδ₃_X⟩ := Metric.mem_nhds_iff.mp hγX_nhds
      let δ : ℝ := min δ₁ (min δ₂ δ₃)
      have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
      have hrayC : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ cbfSafeSet X h := by
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
        have ht_lt₁ : t < δ₁ := lt_of_lt_of_le ht.2 (min_le_left _ _)
        have ht_lt₂ : t < δ₂ := lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_left _ _))
        have ht_lt₃ : t < δ₃ := lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_right _ _))
        have ht_X : γ t ∈ X := hδ₃_X (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht_lt₃)
        have hcont_Icc : ContinuousOn φ (Icc 0 t) := fun s hs ↦
          (hδ₁_deriv (by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
            exact lt_of_le_of_lt hs.2 ht_lt₁)).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' ht.1 hcont_Icc fun s hs ↦
          hδ₁_deriv (by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
            exact lt_trans hs.2 ht_lt₁)
        have hφ'c_pos : 0 < φ' c := hδ₂_sub ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
          exact lt_trans hc.2 ht_lt₂, hc.1⟩
        have hφt_pos : 0 < h (γ t) := by
          have hmul : 0 < (φ t - φ 0) / (t - 0) * t := mul_pos (hslope ▸ hφ'c_pos) ht.1
          rw [sub_zero, show φ 0 = 0 by simp [φ, hγ0, hh0], sub_zero,
            div_mul_cancel₀ _ ht.1.ne'] at hmul
          exact hmul
        exact mem_cbfSafeSet_iff.mpr ⟨ht_X, hφt_pos.le⟩
      have htop := tendsto_norm_minNormSafeController_comp_atTop_of_hasDerivAt hcbf hh hxBar hxBar_X
        hf hg hα (by rwa [h2]) h3 hγ0 hγ_deriv0 (hrayC.mono fun _ ht ↦ hcbf.cbfSafeSet_subset ht)
      exact ⟨γ, hγ0, hγ_deriv0, hrayC, htop⟩
  obtain ⟨γ, hγ0, hγ_deriv, hγC, htop⟩ := hcurve
  have hγ_tend : Tendsto γ (𝓝[>] 0) (𝓝 xBar) :=
    (hγ0 ▸ hγ_deriv.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hunbdd_ball : ∀ r > (0 : ℝ),
      ¬ Bornology.IsBounded (minNormSafeController f g h α ''
        (cbfSafeSet X h ∩ Metric.ball xBar r)) := by
    intro r hr hbdd
    obtain ⟨R, hR⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))).mp hbdd
    obtain ⟨t, ⟨htC, htB⟩, htR⟩ :=
      ((hγC.and (hγ_tend.eventually (Metric.ball_mem_nhds xBar hr))).and
        (htop.eventually (Ici_mem_atTop (R + 1)))).exists
    have hmem := hR ⟨γ t, ⟨htC, htB⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith
  refine ⟨⟨γ, hγ0, hγ_deriv, hγC, htop⟩, hunbdd_ball, fun hbdd ↦ hunbdd_ball 1 zero_lt_one ?_⟩
  exact hbdd.subset (Set.image_mono inter_subset_left)

end UnboundedDirections

/-! ### 2. Ray-contrapositive derivation of the first-order linear test -/

section RayContrapositive

variable {n m : ℕ}
  {X D : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set ℝ} {α : ℝ → ℝ}

private lemma mvt_slope_dist_lt {F F' : ℝ → ℝ} {δ ε x y : ℝ}
    (hderiv : ∀ t ∈ Icc 0 δ, HasDerivAt F (F' t) t)
    (hclose : ∀ s ∈ Ioo 0 δ, dist (F' s) (F' 0) < ε)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ δ) :
    dist ((F y - F x) / (y - x)) (F' 0) < ε := by
  have hcont : ContinuousOn F (Icc x y) := fun t ht ↦
    (hderiv t ⟨hx.trans ht.1, ht.2.trans hy⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hxy hcont fun t ht ↦
    hderiv t ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩
  rw [← hslope]
  exact hclose c ⟨lt_of_le_of_lt hx hc.1, lt_of_lt_of_le hc.2 hy⟩

private lemma tendsto_diff_quot_along_pos_null {F F' : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hderiv : ∀ t ∈ Icc 0 δ, HasDerivAt F (F' t) t)
    (hF'_cont : ContinuousAt F' 0) {τ : ℕ → ℝ}
    (hτ_pos : ∀ r, 0 < τ r) (hτ_zero : Tendsto τ atTop (𝓝 0))
    (hτ_diff_ne : ∀ᶠ r in atTop, τ r - τ (r + 1) ≠ 0) :
    Tendsto (fun r ↦ (F (τ r) - F (τ (r + 1))) / (τ r - τ (r + 1))) atTop (𝓝 (F' 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp hF'_cont ε hε
  let η : ℝ := min δ η₁
  have hη_pos : 0 < η := lt_min hδ hη₁_pos
  have hclose : ∀ s ∈ Ioo 0 η, dist (F' s) (F' 0) < ε := fun s hs ↦ hη₁ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact lt_of_lt_of_le hs.2 (min_le_right _ _))
  have hderiv_η : ∀ t ∈ Icc 0 η, HasDerivAt F (F' t) t := fun t ht ↦
    hderiv t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  filter_upwards [hτ_diff_ne, hτ_zero.eventually (Iio_mem_nhds hη_pos),
    (hτ_zero.comp (tendsto_add_atTop_nat 1)).eventually (Iio_mem_nhds hη_pos)] with r hne hr0 hr1
  rcases lt_or_gt_of_ne (sub_ne_zero.mp hne) with hlt | hgt
  · have hswap : (F (τ r) - F (τ (r + 1))) / (τ r - τ (r + 1)) =
        (F (τ (r + 1)) - F (τ r)) / (τ (r + 1) - τ r) := by
      rw [← neg_sub (F (τ (r + 1))), ← neg_sub (τ (r + 1)), neg_div_neg_eq]
    rw [hswap]
    exact mvt_slope_dist_lt hderiv_η hclose (hτ_pos r).le hlt (le_of_lt hr1)
  · exact mvt_slope_dist_lt hderiv_η hclose (hτ_pos (r + 1)).le hgt (le_of_lt hr0)

/-- Let `h ∈ C²(X)` be a Control Barrier Function on `D`, with `f` and each `g i` differentiable
at `xBar ∈ cbfDiscontSet X f g h ∩ X`, `α` differentiable at `0`, and the ray `xBar + t • v`
lying in `D` for sufficiently small `t > 0`. If
`Filter.limsup (fun t ↦ (‖minNormSafeController f g h α (xBar + t • v)‖ : EReal)) (𝓝[>] 0) = ⊤`,
then `⟪cbfBetaDrift f h α xBar, v⟫_ℝ ≤ 0` and `v` solves
`cbfLinearTest f g h α xBar v ⟪gradient h xBar, v⟫_ℝ ⟪cbfBetaDrift f h α xBar, v⟫_ℝ`
(so `cbfBetaGMap g h xBar v = 0`). -/
theorem cbfLinearTest_of_limsup_norm_ray_eq_top_of_mem_domain
    (hcbf : IsCBFOn X f g h s α D) (hh : ContDiffOn ℝ 2 h X)
    {xBar v : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ cbfDiscontSet X f g h) (hxBar_X : xBar ∈ X)
    (hf : DifferentiableAt ℝ f xBar) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) xBar)
    (hα : DifferentiableAt ℝ α 0)
    (hray_D : ∀ᶠ t : ℝ in 𝓝[>] 0, xBar + t • v ∈ D)
    (hlim : Filter.limsup
      (fun t : ℝ ↦ (‖minNormSafeController f g h α (xBar + t • v)‖ : EReal)) (𝓝[>] 0) = ⊤) :
    ⟪cbfBetaDrift f h α xBar, v⟫_ℝ ≤ 0 ∧
      cbfLinearTest f g h α xBar v ⟪gradient h xBar, v⟫_ℝ ⟪cbfBetaDrift f h α xBar, v⟫_ℝ := by
  obtain ⟨hh0, hN0, _⟩ := cbfDiscontSet_boundary_values hcbf hxBar hxBar_X
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xBar + t • v
  have hγ0 : γ 0 = xBar := by simp [γ]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ, one_smul] using ((hasDerivAt_id t).smul_const v).const_add xBar
  have hc₂_np : ⟪cbfBetaDrift f h α xBar, v⟫_ℝ ≤ 0 := by
    by_contra hpos
    replace hpos : 0 < ⟪cbfBetaDrift f h α xBar, v⟫_ℝ := not_le.mp hpos
    have hN_fd : HasFDerivAt (cbfDriftMargin f h α)
        (innerSL ℝ (cbfBetaDrift f h α xBar)) (γ 0) := by
      rw [hγ0]
      exact hasFDerivAt_cbfDriftMargin hcbf.isOpen_domain hxBar_X hh hf (by rwa [hh0])
    have hN_deriv : HasDerivAt (cbfDriftMargin f h α ∘ γ) ⟪cbfBetaDrift f h α xBar, v⟫_ℝ 0 := by
      simpa only [innerSL_apply_apply] using hN_fd.comp_hasDerivAt 0 (hγ_deriv 0)
    have hN_slope :=
      tendsto_div_nhdsGT_zero_of_hasDerivAt (by rw [Function.comp_apply, hγ0, hN0]) hN_deriv
    have hle : Filter.limsup
        (fun t : ℝ ↦ (‖minNormSafeController f g h α (γ t)‖ : EReal)) (𝓝[>] 0) ≤ (0 : EReal) := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [self_mem_nhdsWithin, hN_slope.eventually (Ioi_mem_nhds hpos)] with t ht hsl
      have hpos_t : 0 < cbfDriftMargin f h α (γ t) := by
        have hmul : 0 < cbfDriftMargin f h α (γ t) / t * t := mul_pos hsl ht
        rwa [div_mul_cancel₀ _ ht.ne'] at hmul
      rw [minNormSafeController_of_nonneg hpos_t.le, norm_zero, EReal.coe_zero]
    rw [hlim] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top 0)
  have hG_zero : cbfBetaGMap g h xBar v = 0 :=
    cbfBetaGMap_eq_zero_of_limsup_ray_eq_top hcbf hh hxBar hxBar_X hf hg hα hray_D hlim
  exact ⟨hc₂_np, (cbfLinearTest_iff f g h α xBar v _ _).mpr ⟨rfl, rfl, hG_zero⟩⟩

/-- Unit-sphere subsequence and converse Stolz–Cesàro proof (`main.tex:1334-1377`) of the
ray-contrapositive linear test under local `C¹` regularity on `g i`. -/
theorem cbfLinearTest_of_limsup_norm_ray_eq_top_via_stolz_cesaro
    (hcbf : IsCBFOn X f g h s α D) (hh : ContDiffOn ℝ 2 h X)
    {xBar v : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ cbfDiscontSet X f g h) (hxBar_X : xBar ∈ X)
    (hf : DifferentiableAt ℝ f xBar) (hg : ∀ i : Fin m, ContDiffAt ℝ 1 (g i) xBar)
    (hα : DifferentiableAt ℝ α 0)
    (hray_D : ∀ᶠ t : ℝ in 𝓝[>] 0, xBar + t • v ∈ D)
    (hlim : Filter.limsup
      (fun t : ℝ ↦ (‖minNormSafeController f g h α (xBar + t • v)‖ : EReal)) (𝓝[>] 0) = ⊤) :
    ⟪cbfBetaDrift f h α xBar, v⟫_ℝ ≤ 0 ∧
      cbfLinearTest f g h α xBar v ⟪gradient h xBar, v⟫_ℝ ⟪cbfBetaDrift f h α xBar, v⟫_ℝ := by
  obtain ⟨hh0, hN0, hG0⟩ := cbfDiscontSet_boundary_values hcbf hxBar hxBar_X
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xBar + t • v
  have hγ0 : γ 0 = xBar := by simp [γ]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ, one_smul] using ((hasDerivAt_id t).smul_const v).const_add xBar
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_tend0 : Tendsto γ (𝓝 0) (𝓝 xBar) := hγ0 ▸ hγ_cont.continuousAt.tendsto
  -- Step 1: `⟪cbfBetaDrift f h α xBar, v⟫_ℝ ≤ 0`, else `u* = 0` eventually as `t → 0⁺`.
  have hc₂_np : ⟪cbfBetaDrift f h α xBar, v⟫_ℝ ≤ 0 := by
    by_contra hpos
    replace hpos : 0 < ⟪cbfBetaDrift f h α xBar, v⟫_ℝ := not_le.mp hpos
    have hN_fd : HasFDerivAt (cbfDriftMargin f h α)
        (innerSL ℝ (cbfBetaDrift f h α xBar)) (γ 0) := by
      rw [hγ0]
      exact hasFDerivAt_cbfDriftMargin hcbf.isOpen_domain hxBar_X hh hf (by rwa [hh0])
    have hN_deriv : HasDerivAt (cbfDriftMargin f h α ∘ γ) ⟪cbfBetaDrift f h α xBar, v⟫_ℝ 0 := by
      simpa only [innerSL_apply_apply] using hN_fd.comp_hasDerivAt 0 (hγ_deriv 0)
    have hN_slope :=
      tendsto_div_nhdsGT_zero_of_hasDerivAt (by rw [Function.comp_apply, hγ0, hN0]) hN_deriv
    have hle : Filter.limsup
        (fun t : ℝ ↦ (‖minNormSafeController f g h α (γ t)‖ : EReal)) (𝓝[>] 0) ≤ (0 : EReal) := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [self_mem_nhdsWithin, hN_slope.eventually (Ioi_mem_nhds hpos)] with t ht hsl
      have hpos_t : 0 < cbfDriftMargin f h α (γ t) := by
        have hmul : 0 < cbfDriftMargin f h α (γ t) / t * t := mul_pos hsl ht
        rwa [div_mul_cancel₀ _ ht.ne'] at hmul
      rw [minNormSafeController_of_nonneg hpos_t.le, norm_zero, EReal.coe_zero]
    rw [hlim] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top 0)
  -- Step 2: extract `tSeq → 0⁺` inside `nonzeroControlSet` along which `(d/dt)‖gradG‖ → 0`.
  obtain ⟨tSeq, ht_pos, ht_zero, ht_nz, _, ht_deriv0⟩ :=
    exists_seq_deriv_norm_gradG_tendsto_zero hcbf hh hxBar hxBar_X hf hg hα hray_D hlim
  let bSeq : ℕ → ℝ := fun k ↦ ‖gradG g h (γ (tSeq k))‖
  have hbSeq_pos : ∀ k, 0 < bSeq k := fun k ↦
    norm_pos_iff.mpr (gradG_ne_zero_of_mem_nonzeroControlSet hcbf (ht_nz k))
  have hbSeq_zero : Tendsto bSeq atTop (𝓝 0) := by
    have hG_cont : ContinuousAt (gradG g h) xBar :=
      (hasFDerivAt_gradG hcbf.isOpen_domain hxBar_X hh
        fun i ↦ (hg i).differentiableAt one_ne_zero).continuousAt
    have htend := hG_cont.norm.tendsto.comp (hγ_tend0.comp ht_zero)
    rwa [hG0, norm_zero] at htend
  -- Step 3: extract a unit-sphere limit `ζ` of `(bSeq k)⁻¹ • gradG (γ (tSeq k))` with `⟪L, ζ⟫ = 0`.
  let ζSeq : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (bSeq k)⁻¹ • gradG g h (γ (tSeq k))
  have hζSeq_sphere : ∀ k, ζSeq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hbSeq_pos k).le), inv_mul_cancel₀ (hbSeq_pos k).ne']
  obtain ⟨ζ, hζ_sphere, ψ, hψ_mono, hζ_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).tendsto_subseq hζSeq_sphere
  have hζ_norm : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ_sphere
  let L : EuclideanSpace ℝ (Fin m) := cbfBetaGMap g h xBar v
  have hβG_cont : ContinuousAt (fun t : ℝ ↦ cbfBetaGMap g h (γ t) v) 0 :=
    (hγ0 ▸ continuousAt_cbfBetaGMap_of_contDiffAt hcbf.isOpen_domain hxBar_X hh hg).comp
      hγ_cont.continuousAt
  have hLζ : ⟪L, ζ⟫_ℝ = 0 := by
    have hβ_sub : Tendsto (fun j ↦ cbfBetaGMap g h (γ (tSeq (ψ j))) v) atTop (𝓝 L) := by
      simpa [Function.comp_def, L, hγ0] using
        hβG_cont.tendsto.comp (ht_zero.comp hψ_mono.tendsto_atTop)
    exact tendsto_nhds_unique (hβ_sub.inner hζ_tend) (ht_deriv0.comp hψ_mono.tendsto_atTop)
  -- Step 4: pass to a rapidly decaying subsequence and apply converse Stolz–Cesàro.
  obtain ⟨φ, hφ_mono, hb_pos, _, hratio⟩ :=
    cbf_subseq_ratio_tendsto_atTop (fun j ↦ hbSeq_pos (ψ j))
      (hbSeq_zero.comp hψ_mono.tendsto_atTop)
  let τ : ℕ → ℝ := fun r ↦ tSeq (ψ (φ r))
  let a : ℕ → EuclideanSpace ℝ (Fin m) := fun r ↦ gradG g h (γ (τ r))
  let b : ℕ → ℝ := fun r ↦ bSeq (ψ (φ r))
  have hτ_pos : ∀ r, 0 < τ r := fun r ↦ ht_pos (ψ (φ r))
  have hτ_zero : Tendsto τ atTop (𝓝 0) := ht_zero.comp (hψ_mono.comp hφ_mono).tendsto_atTop
  obtain ⟨hb_diff_ne, hq_tend⟩ := cbf_converse_stolz_cesaro_normed (fun r ↦ (hb_pos r).ne')
    (hζ_tend.comp hφ_mono.tendsto_atTop) hratio
  let q : ℕ → EuclideanSpace ℝ (Fin m) := fun r ↦ (b r - b (r + 1))⁻¹ • (a r - a (r + 1))
  have hτ_diff_ne : ∀ᶠ r in atTop, τ r - τ (r + 1) ≠ 0 := by
    filter_upwards [hb_diff_ne] with r hbr hτ_eq
    exact hbr (by simp only [bSeq, τ, sub_eq_zero.mp hτ_eq, sub_self])
  -- Step 5: coordinatewise Lagrange MVT shows `(τ r - τ (r + 1))⁻¹ • (a r - a (r + 1)) → L`.
  have hgood_nhds : ∀ᶠ t : ℝ in 𝓝 0,
      γ t ∈ X ∧ ∀ i : Fin m, ContDiffAt ℝ 1 (g i) (γ t) :=
    hγ_tend0.eventually (Eventually.and (hcbf.isOpen_domain.mem_nhds hxBar_X)
      (eventually_all.mpr fun i ↦ (hg i).eventually (by simp)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hgood_nhds
  let δ : ℝ := δ₁ / 2
  have hδ_pos : 0 < δ := half_pos hδ₁_pos
  have hG_vec_deriv : ∀ t ∈ Icc 0 δ,
      HasDerivAt (fun s : ℝ ↦ gradG g h (γ s)) (cbfBetaGMap g h (γ t) v) t := fun t ht ↦ by
    obtain ⟨htX, hgt⟩ := hδ₁ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 (half_lt_self hδ₁_pos))
    have hd := (hasFDerivAt_gradG hcbf.isOpen_domain htX hh
      fun i ↦ (hgt i).differentiableAt one_ne_zero).comp_hasDerivAt t (hγ_deriv t)
    rwa [cbfBetaGCLM_apply] at hd
  let d : ℕ → EuclideanSpace ℝ (Fin m) := fun r ↦ (τ r - τ (r + 1))⁻¹ • (a r - a (r + 1))
  let e := EuclideanSpace.equiv (Fin m) ℝ
  have hd_tend : Tendsto d atTop (𝓝 L) := by
    have hpi : Tendsto (fun r (i : Fin m) ↦ (a r i - a (r + 1) i) / (τ r - τ (r + 1)))
        atTop (𝓝 fun i : Fin m ↦ L i) := tendsto_pi_nhds.mpr fun i ↦ by
      let proj_i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
      have hcoord_deriv : ∀ t ∈ Icc 0 δ,
          HasDerivAt (fun s : ℝ ↦ gradG g h (γ s) i) (cbfBetaGMap g h (γ t) v i) t :=
        fun t ht ↦ proj_i.hasFDerivAt.comp_hasDerivAt t (hG_vec_deriv t ht)
      have hcoord_cont : ContinuousAt (fun s : ℝ ↦ cbfBetaGMap g h (γ s) v i) 0 :=
        proj_i.continuous.continuousAt.comp hβG_cont
      simpa only [L, hγ0] using tendsto_diff_quot_along_pos_null hδ_pos hcoord_deriv hcoord_cont
        hτ_pos hτ_zero hτ_diff_ne
    have hcomp := e.symm.continuous.continuousAt.tendsto.comp hpi
    rw [show e.symm (fun i : Fin m ↦ L i) = L by ext; rfl] at hcomp
    exact hcomp.congr fun r ↦ by ext i; simp [d, e, div_eq_inv_mul]
  -- Step 6: collinearity `q r = λ r • d r` yields `|⟪L, ζ⟫| = ‖ζ‖ * ‖L‖`, hence `L = 0`.
  have hcollin_ev : (fun r ↦ |⟪d r, q r⟫_ℝ|) =ᶠ[atTop] fun r ↦ ‖q r‖ * ‖d r‖ := by
    filter_upwards [hb_diff_ne, hτ_diff_ne] with r hbr hτr
    set lam : ℝ := (τ r - τ (r + 1)) / (b r - b (r + 1))
    have hq_eq : q r = lam • d r := by
      dsimp only [q, d, lam]; rw [smul_smul]; congr 1; field_simp [hbr, hτr]
    rw [hq_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, abs_mul,
      abs_of_nonneg (sq_nonneg ‖d r‖), norm_smul lam (d r), Real.norm_eq_abs]
    ring
  have hnorm_eq : |⟪L, ζ⟫_ℝ| = ‖ζ‖ * ‖L‖ :=
    tendsto_nhds_unique ((hd_tend.inner hq_tend).abs)
      ((hq_tend.norm.mul hd_tend.norm).congr' hcollin_ev.symm)
  rw [hLζ, abs_zero, hζ_norm, one_mul] at hnorm_eq
  exact ⟨hc₂_np,
    (cbfLinearTest_iff f g h α xBar v _ _).mpr ⟨rfl, rfl, norm_eq_zero.mp hnorm_eq.symm⟩⟩

/-- Let `h ∈ C²(X)` be a Control Barrier Function on `D`, with `f` and each `g i` differentiable
at `xBar ∈ cbfDiscontSet X f g h ∩ X`, `α` differentiable at `0`, and the ray `xBar + t • v`
approaching `xBar` from within `cbfSafeSet X h` for sufficiently small `t > 0`. If
`Filter.limsup (fun t ↦ (‖minNormSafeController f g h α (xBar + t • v)‖ : EReal)) (𝓝[>] 0) = ⊤`,
then `0 ≤ ⟪gradient h xBar, v⟫_ℝ`, `⟪cbfBetaDrift f h α xBar, v⟫_ℝ ≤ 0`, and `v` solves
`cbfLinearTest f g h α xBar v ⟪gradient h xBar, v⟫_ℝ ⟪cbfBetaDrift f h α xBar, v⟫_ℝ`. -/
theorem cbfLinearTest_of_limsup_norm_ray_eq_top
    (hcbf : IsCBFOn X f g h s α D) (hh : ContDiffOn ℝ 2 h X)
    {xBar v : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ cbfDiscontSet X f g h) (hxBar_X : xBar ∈ X)
    (hf : DifferentiableAt ℝ f xBar) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) xBar)
    (hα : DifferentiableAt ℝ α 0)
    (hray_C : ∀ᶠ t : ℝ in 𝓝[>] 0, xBar + t • v ∈ cbfSafeSet X h)
    (hlim : Filter.limsup
      (fun t : ℝ ↦ (‖minNormSafeController f g h α (xBar + t • v)‖ : EReal)) (𝓝[>] 0) = ⊤) :
    0 ≤ ⟪gradient h xBar, v⟫_ℝ ∧
      ⟪cbfBetaDrift f h α xBar, v⟫_ℝ ≤ 0 ∧
      cbfLinearTest f g h α xBar v ⟪gradient h xBar, v⟫_ℝ ⟪cbfBetaDrift f h α xBar, v⟫_ℝ := by
  have hc₁_nn : 0 ≤ ⟪gradient h xBar, v⟫_ℝ := by
    refine ge_of_tendsto (tendsto_barrier_ray_slope hcbf hh hxBar hxBar_X) ?_
    filter_upwards [self_mem_nhdsWithin, hray_C] with t (ht : 0 < t) htC
    exact div_nonneg (mem_cbfSafeSet_iff.mp htC).2 ht.le
  obtain ⟨hc₂_np, htest⟩ := cbfLinearTest_of_limsup_norm_ray_eq_top_of_mem_domain hcbf hh
    hxBar hxBar_X hf hg hα (hray_C.mono fun _ ht ↦ hcbf.cbfSafeSet_subset ht) hlim
  exact ⟨hc₁_nn, hc₂_np, htest⟩

/-- Under pointwise differentiability of `f`, each `g i`, and `α` at
`xBar ∈ cbfDiscontSet X f g h ∩ X`, if `cbfLinearTest` admits no nontrivial solution `w ≠ 0` with
`0 ≤ c₁` and `c₂ ≤ 0`, then along every ray `xBar + t • v` lying in `D` for small `t > 0` with
`0 ≤ ⟪gradient h xBar, v⟫_ℝ` (covering both rays inside `cbfSafeSet X h` and tangential rays in
`D`), the controller `t ↦ minNormSafeController f g h α (xBar + t • v)` is bounded on `Ioo 0 δ`
for some `δ > 0`. -/
theorem isBounded_minNormSafeController_ray_of_no_nontrivial_sol
    (hcbf : IsCBFOn X f g h s α D) (hh : ContDiffOn ℝ 2 h X)
    {xBar v : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ cbfDiscontSet X f g h) (hxBar_X : xBar ∈ X)
    (hf : DifferentiableAt ℝ f xBar) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) xBar)
    (hα : DifferentiableAt ℝ α 0)
    (hno : ∀ w : EuclideanSpace ℝ (Fin n), ∀ c₁ c₂ : ℝ,
      0 ≤ c₁ → c₂ ≤ 0 → cbfLinearTest f g h α xBar w c₁ c₂ → w = 0)
    (hc₁ : 0 ≤ ⟪gradient h xBar, v⟫_ℝ)
    (hray_D : ∀ᶠ t : ℝ in 𝓝[>] 0, xBar + t • v ∈ D) :
    ∃ δ > (0 : ℝ),
      Bornology.IsBounded
        ((fun t : ℝ ↦ minNormSafeController f g h α (xBar + t • v)) '' Ioo (0 : ℝ) δ) := by
  by_cases hv : v = 0
  · obtain ⟨_, hN0, _⟩ := cbfDiscontSet_boundary_values hcbf hxBar hxBar_X
    refine ⟨1, zero_lt_one, (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨0, ?_⟩⟩
    rintro u ⟨t, _, rfl⟩
    simp [hv, minNormSafeController_of_nonneg hN0.ge]
  · set L : EReal := Filter.limsup
      (fun t : ℝ ↦ (‖minNormSafeController f g h α (xBar + t • v)‖ : EReal)) (𝓝[>] 0)
    have hL_ne_top : L ≠ ⊤ := fun htop ↦ by
      obtain ⟨hc₂_np, htest⟩ := cbfLinearTest_of_limsup_norm_ray_eq_top_of_mem_domain hcbf hh
        hxBar hxBar_X hf hg hα hray_D htop
      exact hv (hno v ⟪gradient h xBar, v⟫_ℝ ⟪cbfBetaDrift f h α xBar, v⟫_ℝ hc₁ hc₂_np htest)
    let R : ℝ := max L.toReal 0 + 1
    have hL_lt : L < (R : EReal) := by
      cases hL : L using EReal.rec with
      | bot => exact EReal.bot_lt_coe R
      | top => exact absurd hL hL_ne_top
      | coe r =>
        refine EReal.coe_lt_coe_iff.mpr ?_
        dsimp only [R]
        rw [hL, EReal.toReal_coe]
        linarith [le_max_left r 0]
    have hev_lt : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (‖minNormSafeController f g h α (xBar + t • v)‖ : EReal) < (R : EReal) :=
      Filter.eventually_lt_of_limsup_lt hL_lt (by isBoundedDefault)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev_lt
    refine ⟨δ, hδ_pos, (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, ?_⟩⟩
    rintro u ⟨t, ht, rfl⟩
    have ht_lt : (‖minNormSafeController f g h α (xBar + t • v)‖ : EReal) < (R : EReal) :=
      hδ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2, ht.1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (EReal.coe_lt_coe_iff.mp ht_lt).le

end RayContrapositive

/-! ### 3. Neighborhood-ball, curve, and global boundedness -/

section BoundednessCriteria

variable {n m : ℕ}
  {X D : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set ℝ} {α : ℝ → ℝ}

private lemma tendsto_inv_smul_sub_of_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} {L : E →L[ℝ] F} {x₀ v : E} (hd : HasFDerivAt φ L x₀)
    {x : ℕ → E} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_zero : Tendsto r atTop (𝓝 0))
    (hx_eq : ∀ k, r k = ‖x k - x₀‖)
    (hv_tend : Tendsto (fun k ↦ (r k)⁻¹ • (x k - x₀)) atTop (𝓝 v)) :
    Tendsto (fun k ↦ (r k)⁻¹ • (φ (x k) - φ x₀)) atTop (𝓝 (L v)) := by
  have hx_tend : Tendsto x atTop (𝓝 x₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hr_zero.congr hx_eq
  have ho := hd.isLittleO.comp_tendsto hx_tend
  have hrem_zero : Tendsto (fun k ↦ (r k)⁻¹ • (φ (x k) - φ x₀ - L (x k - x₀))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun k ↦ ‖φ (x k) - φ x₀ - L (x k - x₀)‖ / r k) (fun k ↦ ?_) ?_
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos k).le), inv_mul_eq_div]
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (ho.bound (half_pos hε))
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (hr_pos k).le)]
      have hbk := hN k hk
      dsimp only [Function.comp_apply] at hbk
      rw [← hx_eq k] at hbk
      have hle : ‖φ (x k) - φ x₀ - L (x k - x₀)‖ / r k ≤ ε / 2 := (div_le_iff₀ (hr_pos k)).mpr hbk
      linarith
  have hsum := hrem_zero.add (L.continuous.continuousAt.tendsto.comp hv_tend)
  rw [zero_add] at hsum
  exact hsum.congr fun k ↦ by
    dsimp only [Function.comp_apply]
    rw [map_smul, ← smul_add, sub_add_cancel]

/-- If `xBar ∈ cbfDiscontSet X f g h ∩ X`, `h ∈ C²(X)`, `f`, each `g i`, and `α` are differentiable
at `xBar` (resp. `0`), and `cbfLinearTest f g h α xBar v c₁ c₂` admits no nontrivial solution
`v ≠ 0` with `0 ≤ c₁` and `c₂ ≤ 0`, then `minNormSafeController f g h α` is bounded on
`cbfSafeSet X h ∩ Metric.ball xBar r` for some `r > 0`. -/
theorem isBounded_image_minNormSafeController_near_of_no_nontrivial_sol
    (hcbf : IsCBFOn X f g h s α D) (hh : ContDiffOn ℝ 2 h X)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ cbfDiscontSet X f g h) (hxBar_X : xBar ∈ X)
    (hf : DifferentiableAt ℝ f xBar) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) xBar)
    (hα : DifferentiableAt ℝ α 0)
    (hno : ∀ v : EuclideanSpace ℝ (Fin n), ∀ c₁ c₂ : ℝ,
      0 ≤ c₁ → c₂ ≤ 0 → cbfLinearTest f g h α xBar v c₁ c₂ → v = 0) :
    ∃ r > (0 : ℝ),
      Bornology.IsBounded (minNormSafeController f g h α ''
        (cbfSafeSet X h ∩ Metric.ball xBar r)) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hh0, hN0, hG0⟩ := cbfDiscontSet_boundary_values hcbf hxBar hxBar_X
  have hh_fd : HasFDerivAt h (innerSL ℝ (gradient h xBar)) xBar := by
    have hdiff : DifferentiableAt ℝ h xBar :=
      ((hh xBar hxBar_X).contDiffAt (hcbf.isOpen_domain.mem_nhds hxBar_X)).differentiableAt
        two_ne_zero
    have hEq : fderiv ℝ h xBar = innerSL ℝ (gradient h xBar) := by ext v; simp [inner_gradient_left]
    exact hEq ▸ hdiff.hasFDerivAt
  have hN_fd := hasFDerivAt_cbfDriftMargin hcbf.isOpen_domain hxBar_X hh hf (by rwa [hh0])
  have hG_fd := hasFDerivAt_gradG hcbf.isOpen_domain hxBar_X hh hg
  have hex_seq : ∀ k : ℕ, ∃ x ∈ cbfSafeSet X h ∩ Metric.ball xBar (1 / ((k : ℝ) + 1)),
      ((k : ℝ) + 1) < ‖minNormSafeController f g h α x‖ := fun k ↦ by
    have hunbdd := hnot (1 / ((k : ℝ) + 1)) (by positivity)
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))] at hunbdd
    push Not at hunbdd
    obtain ⟨u, ⟨x, hx, rfl⟩, hu⟩ := Set.not_subset.mp (hunbdd ((k : ℝ) + 1))
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hu
    exact ⟨x, hx, hu⟩
  choose xSeq hxSeq_mem hxSeq_norm using hex_seq
  have hxSeq_Nneg : ∀ k : ℕ, cbfDriftMargin f h α (xSeq k) < 0 := fun k ↦ by_contra fun hnn ↦ by
    have hlt := hxSeq_norm k
    rw [minNormSafeController_of_nonneg (not_lt.mp hnn), norm_zero] at hlt
    linarith [show (0 : ℝ) < (k : ℝ) + 1 by positivity]
  have hxSeq_ne : ∀ k : ℕ, xSeq k ≠ xBar := fun k hEq ↦ lt_irrefl 0 (hN0 ▸ hEq ▸ hxSeq_Nneg k)
  have hxSeq_Gne : ∀ k : ℕ, gradG g h (xSeq k) ≠ 0 := fun k ↦
    gradG_ne_zero_of_mem_nonzeroControlSet hcbf
      (mem_nonzeroControlSet_iff.mpr ⟨hcbf.cbfSafeSet_subset (hxSeq_mem k).1, hxSeq_Nneg k⟩)
  let r : ℕ → ℝ := fun k ↦ ‖xSeq k - xBar‖
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hxSeq_ne k))
  have hr_zero : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hr_pos k).le)
      (fun k ↦ by have hb := (hxSeq_mem k).2; rw [Metric.mem_ball, dist_eq_norm] at hb; exact hb.le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let vSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (r k)⁻¹ • (xSeq k - xBar)
  have hvSeq_sphere : ∀ k : ℕ, vSeq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos k).le), inv_mul_cancel₀ (hr_pos k).ne']
  obtain ⟨v, hv_sphere, φ, hφ_mono, hv_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hvSeq_sphere
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_sphere
  have hrφ_zero : Tendsto (r ∘ φ) atTop (𝓝 0) := hr_zero.comp hφ_mono.tendsto_atTop
  have hh_lim := tendsto_inv_smul_sub_of_hasFDerivAt hh_fd (fun k ↦ hr_pos (φ k)) hrφ_zero
    (fun _ ↦ rfl) hv_tend
  have hN_lim := tendsto_inv_smul_sub_of_hasFDerivAt hN_fd (fun k ↦ hr_pos (φ k)) hrφ_zero
    (fun _ ↦ rfl) hv_tend
  have hG_lim := tendsto_inv_smul_sub_of_hasFDerivAt hG_fd (fun k ↦ hr_pos (φ k)) hrφ_zero
    (fun _ ↦ rfl) hv_tend
  have hc₁_nn : 0 ≤ ⟪gradient h xBar, v⟫_ℝ :=
    ge_of_tendsto (by simpa only [innerSL_apply_apply] using hh_lim)
      (Eventually.of_forall fun k ↦ by
        rw [hh0, sub_zero, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (hr_pos (φ k)).le)
          (mem_cbfSafeSet_iff.mp (hxSeq_mem (φ k)).1).2)
  have hc₂_np : ⟪cbfBetaDrift f h α xBar, v⟫_ℝ ≤ 0 :=
    le_of_tendsto (by simpa only [innerSL_apply_apply] using hN_lim)
      (Eventually.of_forall fun k ↦ by
        rw [hN0, sub_zero, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hr_pos (φ k)).le)
          (hxSeq_Nneg (φ k)).le)
  have hG_norm_tend : Tendsto (fun k : ℕ ↦ ‖gradG g h (xSeq (φ k))‖ / r (φ k)) atTop
      (𝓝 ‖cbfBetaGMap g h xBar v‖) := by
    have hnorm := hG_lim.norm
    rw [cbfBetaGCLM_apply] at hnorm
    exact hnorm.congr fun k ↦ by
      rw [hG0, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos (φ k)).le),
        inv_mul_eq_div]
  have hG_zero : cbfBetaGMap g h xBar v = 0 := by
    apply norm_eq_zero.mp
    have hN_abs : Tendsto (fun k : ℕ ↦ (-cbfDriftMargin f h α (xSeq (φ k))) / r (φ k)) atTop
        (𝓝 (-⟪cbfBetaDrift f h α xBar, v⟫_ℝ)) := by
      have hneg := hN_lim.neg
      simp only [innerSL_apply_apply] at hneg
      exact hneg.congr fun k ↦ by rw [hN0, sub_zero, smul_eq_mul, inv_mul_eq_div, neg_div]
    have hinv_u : Tendsto (fun k : ℕ ↦ ‖minNormSafeController f g h α (xSeq (φ k))‖⁻¹)
        atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun k ↦ (hxSeq_norm (φ k)).le)
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds))
    have hprod := hN_abs.mul hinv_u
    rw [mul_zero] at hprod
    refine tendsto_nhds_unique hG_norm_tend (hprod.congr fun k ↦ ?_)
    have hu_eq := norm_minNormSafeController_of_neg hcbf
      (mem_nonzeroControlSet_iff.mpr
        ⟨hcbf.cbfSafeSet_subset (hxSeq_mem (φ k)).1, hxSeq_Nneg (φ k)⟩)
    have hNne : cbfDriftMargin f h α (xSeq (φ k)) ≠ 0 := (hxSeq_Nneg (φ k)).ne
    have hGne : ‖gradG g h (xSeq (φ k))‖ ≠ 0 := norm_ne_zero_iff.mpr (hxSeq_Gne (φ k))
    have hrne : r (φ k) ≠ 0 := (hr_pos (φ k)).ne'
    rw [hu_eq, inv_div]
    field_simp [hNne, hGne, hrne]
  exact hv_ne (hno v ⟪gradient h xBar, v⟫_ℝ ⟪cbfBetaDrift f h α xBar, v⟫_ℝ hc₁_nn hc₂_np
    ((cbfLinearTest_iff f g h α xBar v _ _).mpr ⟨rfl, rfl, hG_zero⟩))

/-- If `xBar ∈ cbfDiscontSet X f g h ∩ X`, `h ∈ C²(X)`, `f`, each `g i`, and `α` are differentiable
at `xBar` (resp. `0`), and `cbfLinearTest f g h α xBar v c₁ c₂` admits no nontrivial solution
`v ≠ 0` with `0 ≤ c₁` and `c₂ ≤ 0`, then along every curve `γ : ℝ → EuclideanSpace ℝ (Fin n)`
converging to `xBar` as `t → 0⁺` within `cbfSafeSet X h`, the composition
`minNormSafeController f g h α ∘ γ` is bounded on `Ioo 0 δ` for some `δ > 0`. -/
theorem isBounded_minNormSafeController_along_curve_of_no_nontrivial_sol
    (hcbf : IsCBFOn X f g h s α D) (hh : ContDiffOn ℝ 2 h X)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ cbfDiscontSet X f g h) (hxBar_X : xBar ∈ X)
    (hf : DifferentiableAt ℝ f xBar) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) xBar)
    (hα : DifferentiableAt ℝ α 0)
    (hno : ∀ v : EuclideanSpace ℝ (Fin n), ∀ c₁ c₂ : ℝ,
      0 ≤ c₁ → c₂ ≤ 0 → cbfLinearTest f g h α xBar v c₁ c₂ → v = 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ_tend : Tendsto γ (𝓝[>] 0) (𝓝 xBar))
    (hγC : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ cbfSafeSet X h) :
    ∃ δ > (0 : ℝ),
      Bornology.IsBounded ((minNormSafeController f g h α ∘ γ) '' Ioo (0 : ℝ) δ) := by
  obtain ⟨r, hr_pos, hbdd⟩ := isBounded_image_minNormSafeController_near_of_no_nontrivial_sol
    hcbf hh hxBar hxBar_X hf hg hα hno
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hγC.and (hγ_tend.eventually (Metric.ball_mem_nhds xBar hr_pos)))
  refine ⟨δ, hδ_pos, hbdd.subset ?_⟩
  rintro u ⟨t, ht, rfl⟩
  refine ⟨γ t, hδ ⟨?_, ht.1⟩, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
  exact ht.2

/-- Let `h ∈ C²(X)` be a Control Barrier Function with compact safe set `cbfSafeSet X h`,
`cbfDiscontSetAlpha X f g h α ⊆ frontier (cbfSafeSet X h)`, and `α` differentiable at `0`. If at
every `xBar ∈ cbfDiscontSet X f g h`, `f` and each `g i` are differentiable at `xBar` and
`cbfLinearTest f g h α xBar v c₁ c₂` admits no nontrivial solution `v ≠ 0` with `0 ≤ c₁` and
`c₂ ≤ 0`, then `minNormSafeController f g h α '' cbfSafeSet X h` is bounded. -/
theorem isBounded_image_minNormSafeController_of_no_nontrivial_sol_on_discontSet
    (hcbf : IsCBFOn X f g h s α D) (hcomp : IsCompact (cbfSafeSet X h))
    (hsub : cbfDiscontSetAlpha X f g h α ⊆ frontier (cbfSafeSet X h))
    (hh : ContDiffOn ℝ 2 h X) (hα : DifferentiableAt ℝ α 0)
    (hdiscont : ∀ xBar ∈ cbfDiscontSet X f g h,
      DifferentiableAt ℝ f xBar ∧
      (∀ i : Fin m, DifferentiableAt ℝ (g i) xBar) ∧
      ∀ v : EuclideanSpace ℝ (Fin n), ∀ c₁ c₂ : ℝ,
        0 ≤ c₁ → c₂ ≤ 0 → cbfLinearTest f g h α xBar v c₁ c₂ → v = 0) :
    Bornology.IsBounded (minNormSafeController f g h α '' cbfSafeSet X h) := by
  let C := cbfSafeSet X h
  have hfrX : frontier C ⊆ X :=
    (frontier_cbfSafeSet_subset_of_isClosed hcomp.isClosed).trans
      fun _ hx ↦ (mem_cbfSafeSet_iff.mp hx).1
  have hZ_eq : cbfDiscontSetAlpha X f g h α = cbfDiscontSet X f g h :=
    (inter_eq_left.mpr hsub).symm.trans (cbfDiscontSetAlpha_inter_frontier_eq hcbf hfrX)
  have hZ_closed : IsClosed (cbfDiscontSet X f g h) := by
    have hcontN : ContinuousOn (cbfDriftMargin f h α) C :=
      (continuousOn_cbfDriftMargin hcbf).mono hcbf.cbfSafeSet_subset
    have hcontG : ContinuousOn (gradG g h) C :=
      (continuousOn_gradG hcbf.isOpen_domain hcbf.contDiffOn
        fun i ↦ (hcbf.locallyLipschitzOn_input i).continuousOn).mono
        (hcbf.cbfSafeSet_subset.trans hcbf.subset_domain)
    have hEq : cbfDiscontSet X f g h =
        (C ∩ (cbfDriftMargin f h α) ⁻¹' {0}) ∩ (C ∩ (gradG g h) ⁻¹' {0}) := by
      rw [← hZ_eq]; ext x
      simp only [mem_cbfDiscontSetAlpha_iff, mem_inter_iff, mem_preimage, mem_singleton_iff, C]
      tauto
    rw [hEq]
    exact (hcontN.preimage_isClosed_of_isClosed hcomp.isClosed isClosed_singleton).inter
      (hcontG.preimage_isClosed_of_isClosed hcomp.isClosed isClosed_singleton)
  have hloc : ∀ x ∈ C, ∃ r > (0 : ℝ),
      Bornology.IsBounded (minNormSafeController f g h α '' (C ∩ Metric.ball x r)) := by
    intro x hxC
    by_cases hxZ : x ∈ cbfDiscontSet X f g h
    · obtain ⟨hf_x, hg_x, hno_x⟩ := hdiscont x hxZ
      exact isBounded_image_minNormSafeController_near_of_no_nontrivial_sol hcbf hh hxZ
        (mem_cbfSafeSet_iff.mp hxC).1 hf_x hg_x hα hno_x
    · obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hZ_closed.isOpen_compl x hxZ
      let r : ℝ := r₀ / 2
      have hcb_sub : C ∩ Metric.closedBall x r ⊆ C \ cbfDiscontSetAlpha X f g h α := by
        rintro y ⟨hyC, hycb⟩
        refine ⟨hyC, hZ_eq ▸ hr₀_sub (Metric.mem_ball.mpr ?_)⟩
        exact lt_of_le_of_lt (Metric.mem_closedBall.mp hycb) (half_lt_self hr₀_pos)
      have hcomp_cb := hcomp.inter_right (isClosed_closedBall (x := x) (ε := r))
      have hcont_cb := (continuousOn_minNormSafeController_sdiff_discontSetAlpha hcbf).mono hcb_sub
      exact ⟨r, half_pos hr₀_pos, (hcomp_cb.image_of_continuousOn hcont_cb).isBounded.subset
        (Set.image_mono (inter_subset_inter_right C Metric.ball_subset_closedBall))⟩
  choose r hr_pos hr_bdd using hloc
  let U : C → Set (EuclideanSpace ℝ (Fin n)) := fun x ↦ Metric.ball x.1 (r x.1 x.2)
  obtain ⟨t, ht_cov⟩ := hcomp.elim_finite_subcover U (fun _ ↦ Metric.isOpen_ball)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
  have hfin_bdd : Bornology.IsBounded (⋃ x ∈ t, minNormSafeController f g h α '' (C ∩ U x)) :=
    (Bornology.isBounded_biUnion_finset t).mpr fun x _ ↦ hr_bdd x.1 x.2
  refine hfin_bdd.subset ?_
  rintro u ⟨y, hyC, rfl⟩
  have hy_cov := ht_cov hyC
  simp only [mem_iUnion] at hy_cov ⊢
  obtain ⟨x, hxt, hyU⟩ := hy_cov
  exact ⟨x, hxt, ⟨y, ⟨hyC, hyU⟩, rfl⟩⟩

end BoundednessCriteria

/-! ### 4. Inevitability of unbounded controllers under row-space independence -/

section RowDisjointInevitability

variable {n m : ℕ}
  {X D : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set ℝ} {α : ℝ → ℝ}

/-- If `gradient h xBar` and `cbfBetaDrift f h α xBar` are linearly independent and their span is
disjoint from the span of `{cbfBetaInput g h i xBar | i : Fin m}`, then for every
`(c₁, c₂) ∈ ℝ × ℝ` there exists `v : EuclideanSpace ℝ (Fin n)` solving
`cbfLinearTest f g h α xBar v c₁ c₂` (with `v ≠ 0` whenever `c₁ ≠ 0 ∨ c₂ ≠ 0`). -/
theorem exists_cbfLinearTest_of_row_disjoint
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n))
    (hind : LinearIndependent ℝ ![gradient h xBar, cbfBetaDrift f h α xBar])
    (hdisj : Disjoint
      (Submodule.span ℝ ({gradient h xBar, cbfBetaDrift f h α xBar} :
        Set (EuclideanSpace ℝ (Fin n))))
      (Submodule.span ℝ (Set.range fun i : Fin m ↦ cbfBetaInput g h i xBar)))
    (c₁ c₂ : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin n),
      cbfLinearTest f g h α xBar v c₁ c₂ ∧ ((c₁ ≠ 0 ∨ c₂ ≠ 0) → v ≠ 0) := by
  let a₁ := gradient h xBar
  let a₂ := cbfBetaDrift f h α xBar
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (Set.range fun i : Fin m ↦ cbfBetaInput g h i xBar)
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - W.starProjection
  have hP_orth : ∀ u, P u ∈ Wᗮ := fun u ↦ Submodule.sub_starProjection_mem_orthogonal u
  have hP_inner_eq : ∀ u w, ⟪u, P w⟫_ℝ = ⟪P u, P w⟫_ℝ := fun u w ↦ by
    conv_lhs => rw [show u = W.starProjection u + P u by simp [P]]
    rw [inner_add_left,
      (Submodule.mem_orthogonal W (P w)).mp (hP_orth w) (W.starProjection u)
        (W.starProjection_apply_mem u), zero_add]
  have hP_ind : LinearIndependent ℝ ![P a₁, P a₂] := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have hmap : P (coeff 0 • a₁ + coeff 1 • a₂) = 0 := by
      rw [map_add, map_smul, map_smul]; simpa [Fin.sum_univ_two] using hsum
    have hmemW : coeff 0 • a₁ + coeff 1 • a₂ ∈ W := by
      have hEq : coeff 0 • a₁ + coeff 1 • a₂ = W.starProjection (coeff 0 • a₁ + coeff 1 • a₂) :=
        sub_eq_zero.mp hmap
      rw [hEq]; exact W.starProjection_apply_mem _
    have hmemSpan : coeff 0 • a₁ + coeff 1 • a₂ ∈ Submodule.span ℝ ({a₁, a₂} : Set _) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hzero : coeff 0 • a₁ + coeff 1 • a₂ = 0 :=
      Submodule.disjoint_def.mp hdisj _ hmemSpan hmemW
    have hsum' : ∑ i : Fin 2, coeff i • ![a₁, a₂] i = 0 := by simpa [Fin.sum_univ_two] using hzero
    exact Fintype.linearIndependent_iff.mp hind coeff hsum'
  set b₁ := P a₁
  set b₂ := P a₂
  have hb₁_sq_pos : 0 < ⟪b₁, b₁⟫_ℝ :=
    real_inner_self_eq_norm_sq b₁ ▸ sq_pos_of_pos (norm_pos_iff.mpr (hP_ind.ne_zero (0 : Fin 2)))
  set w₂ := b₂ - (⟪b₁, b₂⟫_ℝ / ⟪b₁, b₁⟫_ℝ) • b₁
  have hw₂_orth : ⟪b₁, w₂⟫_ℝ = 0 := by
    dsimp only [w₂]
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hb₁_sq_pos.ne', sub_self]
  have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ by
    have hsum : (-(⟪b₁, b₂⟫_ℝ / ⟪b₁, b₁⟫_ℝ)) • b₁ + (1 : ℝ) • b₂ = 0 := by
      rw [one_smul, neg_smul, add_comm, ← sub_eq_add_neg]; exact h0
    have hc := Fintype.linearIndependent_iff.mp hP_ind
      ![-(⟪b₁, b₂⟫_ℝ / ⟪b₁, b₁⟫_ℝ), (1 : ℝ)] (by simpa [Fin.sum_univ_two] using hsum) (1 : Fin 2)
    simp at hc
  have hw₂_sq_pos : 0 < ⟪w₂, w₂⟫_ℝ :=
    real_inner_self_eq_norm_sq w₂ ▸ sq_pos_of_pos (norm_pos_iff.mpr hw₂_ne)
  have hw₂_b₂ : ⟪b₂, w₂⟫_ℝ = ⟪w₂, w₂⟫_ℝ := by
    conv_lhs => rw [show b₂ = w₂ + (⟪b₁, b₂⟫_ℝ / ⟪b₁, b₁⟫_ℝ) • b₁ by dsimp only [w₂]; abel]
    rw [inner_add_left, real_inner_smul_left, hw₂_orth, mul_zero, add_zero]
  set t₁ : ℝ := c₁ / ⟪b₁, b₁⟫_ℝ
  set t₂ : ℝ := (c₂ - t₁ * ⟪b₂, b₁⟫_ℝ) / ⟪w₂, w₂⟫_ℝ
  let v := t₁ • b₁ + t₂ • w₂
  have hv_mem : v ∈ Wᗮ :=
    Wᗮ.add_mem (Wᗮ.smul_mem _ (hP_orth a₁))
      (Wᗮ.smul_mem _ (Wᗮ.sub_mem (hP_orth a₂) (Wᗮ.smul_mem _ (hP_orth a₁))))
  have hv_P : P v = v := by simp [P, (Submodule.starProjection_apply_eq_zero_iff W).mpr hv_mem]
  have h1 : ⟪a₁, v⟫_ℝ = c₁ := by
    rw [← hv_P, hP_inner_eq a₁ v, hv_P]
    change ⟪b₁, t₁ • b₁ + t₂ • w₂⟫_ℝ = c₁
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hw₂_orth, mul_zero, add_zero]
    exact div_mul_cancel₀ c₁ hb₁_sq_pos.ne'
  have h2 : ⟪a₂, v⟫_ℝ = c₂ := by
    rw [← hv_P, hP_inner_eq a₂ v, hv_P]
    change ⟪b₂, t₁ • b₁ + t₂ • w₂⟫_ℝ = c₂
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hw₂_b₂,
      div_mul_cancel₀ _ hw₂_sq_pos.ne']
    ring
  have h3 : cbfBetaGMap g h xBar v = 0 := cbfBetaGMap_eq_zero_iff.mpr fun i ↦
    (Submodule.mem_orthogonal W v).mp hv_mem (cbfBetaInput g h i xBar)
      (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨v, (cbfLinearTest_iff f g h α xBar v c₁ c₂).mpr ⟨h1, h2, h3⟩, fun hne hv0 ↦ ?_⟩
  rw [hv0, inner_zero_right] at h1 h2
  exact hne.elim (fun hc1 ↦ hc1 h1.symm) (fun hc2 ↦ hc2 h2.symm)

/-- If `xBar ∈ cbfDiscontSet X f g h ∩ X`, `h ∈ C²(X)`, `f`, each `g i`, and `α` are differentiable
at `xBar` (resp. `0`), and `gradient h xBar` and `cbfBetaDrift f h α xBar` are linearly independent
with span disjoint from the span of `{cbfBetaInput g h i xBar | i : Fin m}`, then there exists a
direction `v` such that the ray `xBar + t • v` lies in `cbfSafeSet X h` for small `t > 0`,
`‖minNormSafeController f g h α (xBar + t • v)‖ → +∞` as `t → 0⁺`, and
`minNormSafeController f g h α` is unbounded on `cbfSafeSet X h`. -/
theorem unbounded_minNormSafeController_of_row_disjoint
    (hcbf : IsCBFOn X f g h s α D) (hh : ContDiffOn ℝ 2 h X)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ cbfDiscontSet X f g h) (hxBar_X : xBar ∈ X)
    (hf : DifferentiableAt ℝ f xBar) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) xBar)
    (hα : DifferentiableAt ℝ α 0)
    (hind : LinearIndependent ℝ ![gradient h xBar, cbfBetaDrift f h α xBar])
    (hdisj : Disjoint
      (Submodule.span ℝ ({gradient h xBar, cbfBetaDrift f h α xBar} :
        Set (EuclideanSpace ℝ (Fin n))))
      (Submodule.span ℝ (Set.range fun i : Fin m ↦ cbfBetaInput g h i xBar))) :
    (∃ v : EuclideanSpace ℝ (Fin n),
        (∀ᶠ t : ℝ in 𝓝[>] 0, xBar + t • v ∈ cbfSafeSet X h) ∧
        Tendsto (fun t : ℝ ↦ ‖minNormSafeController f g h α (xBar + t • v)‖) (𝓝[>] 0) atTop) ∧
      ¬ Bornology.IsBounded (minNormSafeController f g h α '' cbfSafeSet X h) := by
  obtain ⟨v, htest, _⟩ := exists_cbfLinearTest_of_row_disjoint f g h α xBar hind hdisj 1 (-1)
  obtain ⟨hrayC, htop, hunbdd⟩ := tendsto_norm_minNormSafeController_ray_atTop_of_pos hcbf hh
    hxBar hxBar_X hf hg hα htest zero_lt_one (by norm_num)
  exact ⟨⟨v, hrayC, htop⟩, hunbdd⟩

end RowDisjointInevitability

end Papers.arxiv_2306_07398

end
