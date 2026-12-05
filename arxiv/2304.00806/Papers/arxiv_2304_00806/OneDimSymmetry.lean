module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Celentano, Alba Lia Masiello,
   Gloria Paoli, "A remark on solutions to semilinear equations with Robin boundary conditions",
   arXiv:2304.00806v2, https://arxiv.org/abs/2304.00806v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00806.Defs

import PaperLib.Analysis.PDE.MovingPlanes.BallSymmetry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Symmetry for Semilinear Robin Problems

This module formalizes Section 2 (Theorem 2.1) of Celentano, Masiello, and Paoli
(`arXiv:2304.00806v2`): for `R > 0`, `β > 0`, and a nontrivial nonnegative nonlinearity
`f = f₁ + f₂` (`f₁` locally Lipschitz, `f₂` monotone), every `C²([-R, R])` solution `u` to
`-u'' = f(u)` in `(-R, R)` with Robin boundary conditions `∂u/∂ν(±R) + β u(±R) = 0` is strictly
positive on `[-R, R]`, satisfies `u(-R) = u(R)`, is even (`u(-x) = u(x)` on `[-R, R]`), has a
critical point at `x = 0` (`u'(0) = 0`), and is strictly decreasing on `(0, R]`.

We also record the explicit quadratic Robin solution `u(x) = 3 - x^2` on `[-1, 1]` with `β = 1`
and `f(t) = 2`, demonstrating that `u'(0) = 0` at the center `x = 0` so the strict inequality
`u'(x) < 0` holds on `(0, R]` rather than `[0, R]`.

## Main declarations

* `Papers.arxiv_2304_00806.one_dim_robin_pos_on_Icc`: Step 1 of Theorem 2.1
  (`0 < u x` on `[-R, R]`).
* `Papers.arxiv_2304_00806.one_dim_robin_eq_endpoints`: Step 2 of Theorem 2.1 (`u(R) = u(-R)`).
* `Papers.arxiv_2304_00806.one_dim_robin_symmetry`: Theorem 2.1, even symmetry
  on `[-R, R]`, `deriv u 0 = 0`, and strict decrease on `(0, R]`.
* `Papers.arxiv_2304_00806.one_dim_robin_zero_endpoint_counterexample`: disproof of `u'(0) < 0`
  on the genuine Robin solution `u(x) = 3 - x^2` on `[-1, 1]`.

## Source correspondence

* `main.tex`, Section 2, Theorem 2.1:
  `one_dim_robin_pos_on_Icc`, `one_dim_robin_eq_endpoints`, `one_dim_robin_symmetry`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_00806

open Filter Metric PaperLib Set Topology
open scoped ContDiff

section OneDimHelpers

private lemma derivWithin_Icc_eventuallyEq_deriv {a b : ℝ} (u : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo a b) :
    derivWithin u (Set.Icc a b) =ᶠ[𝓝 x] deriv u := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)

private lemma differentiableAt_of_contDiffOn_Icc_mem_Ioo {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    DifferentiableAt ℝ u x :=
  (hu.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by simp)

private lemma locallyLipschitz_comp_add_right {g : ℝ → ℝ} (hg : LocallyLipschitz g) (c : ℝ) :
    LocallyLipschitz (fun t : ℝ ↦ g (t + c)) := by
  have hshift : LocallyLipschitz (fun t : ℝ ↦ t + c) :=
    (LipschitzWith.of_edist_le fun x y ↦ by simp [edist_add_right]).locallyLipschitz
  exact hg.comp hshift

private lemma refl_nontriv {R : ℝ} {f u : ℝ → ℝ}
    (h : ∃ x ∈ Set.Ioo (-R) R, f (u x) ≠ 0) :
    ∃ x ∈ Set.Ioo (-R) R, f (u (-x)) ≠ 0 := by
  obtain ⟨x₀, hx₀, hne⟩ := h
  exact ⟨-x₀, ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩, by simpa using hne⟩

private lemma antitoneOn_derivWithin_of_nonpos {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} {u : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Icc (-R) R))
    (hu_ode : ∀ x ∈ Set.Ioo (-R) R, -deriv (deriv u) x = f (u x))
    (hf_nonneg : ∀ t : ℝ, 0 ≤ f t) :
    AntitoneOn (derivWithin u (Set.Icc (-R) R)) (Set.Icc (-R) R) := by
  have hU : UniqueDiffOn ℝ (Set.Icc (-R) R) := uniqueDiffOn_Icc (by linarith)
  have hd_c1 : ContDiffOn ℝ 1 (derivWithin u (Set.Icc (-R) R)) (Set.Icc (-R) R) :=
    hu_c2.derivWithin hU le_rfl
  refine antitoneOn_of_deriv_nonpos (convex_Icc (-R) R) hd_c1.continuousOn ?_ ?_
  · rw [interior_Icc]
    intro x hx
    exact ((hd_c1.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt
      one_ne_zero).differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(derivWithin_Icc_eventuallyEq_deriv u hx).deriv_eq]
    have h1 := hu_ode x hx
    have h2 := hf_nonneg (u x)
    linarith

private lemma min_endpoint_le_of_antitone_deriv {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Icc a b))
    (hant : AntitoneOn (derivWithin u (Set.Icc a b)) (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    min (u a) (u b) ≤ u x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact min_le_left _ _
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · exact min_le_right _ _
  have hdiff : ∀ y ∈ Set.Ioo a b, DifferentiableAt ℝ u y := fun y hy ↦
    differentiableAt_of_contDiffOn_Icc_mem_Ioo hu_c2 hy
  obtain ⟨c₁, hc₁, hdc₁⟩ := exists_deriv_eq_slope u hax
    (hu_c2.continuousOn.mono (Icc_subset_Icc_right hxb.le))
    (fun y hy ↦ (hdiff y ⟨hy.1, hy.2.trans hxb⟩).differentiableWithinAt)
  obtain ⟨c₂, hc₂, hdc₂⟩ := exists_deriv_eq_slope u hxb
    (hu_c2.continuousOn.mono (Icc_subset_Icc_left hax.le))
    (fun y hy ↦ (hdiff y ⟨hax.trans hy.1, hy.2⟩).differentiableWithinAt)
  have hc₁_mem : c₁ ∈ Set.Ioo a b := ⟨hc₁.1, hc₁.2.trans hxb⟩
  have hc₂_mem : c₂ ∈ Set.Ioo a b := ⟨hax.trans hc₂.1, hc₂.2⟩
  have hle_d : deriv u c₂ ≤ deriv u c₁ := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hc₁_mem.1 hc₁_mem.2),
        ← derivWithin_of_mem_nhds (Icc_mem_nhds hc₂_mem.1 hc₂_mem.2)]
    exact hant (Ioo_subset_Icc_self hc₁_mem) (Ioo_subset_Icc_self hc₂_mem)
      (hc₁.2.trans hc₂.1).le
  rw [hdc₁, hdc₂] at hle_d
  have h1 : 0 < x - a := sub_pos.mpr hax
  have h2 : 0 < b - x := sub_pos.mpr hxb
  have hmul : (u b - u x) * (x - a) ≤ (u x - u a) * (b - x) := by
    have hdiv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_d h2.le) h1.le
    field_simp at hdiv
    linarith
  have hmin1 : min (u a) (u b) ≤ u a := min_le_left _ _
  have hmin2 : min (u a) (u b) ≤ u b := min_le_right _ _
  have hcomb : (b - a) * min (u a) (u b) ≤ (b - a) * u x := by nlinarith
  exact le_of_mul_le_mul_left hcomb (sub_pos.mpr hab)

private lemma not_u_neg_R_nonpos {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) {f : ℝ → ℝ} {u : ℝ → ℝ}
    (hu : IsSemilinearRobinIntervalSol R β f u)
    (hf_nonneg : ∀ t : ℝ, 0 ≤ f t)
    (hf_nontriv : ∃ x ∈ Set.Ioo (-R) R, f (u x) ≠ 0) :
    0 < u (-R) := by
  by_contra! hle
  obtain ⟨hu_c2, hu_ode, hbc_pos, hbc_neg⟩ := isSemilinearRobinIntervalSol_iff.mp hu
  have hant := antitoneOn_derivWithin_of_nonpos hR hu_c2 hu_ode hf_nonneg
  have hnegR_mem : -R ∈ Set.Icc (-R) R := left_mem_Icc.mpr (by linarith)
  have hposR_mem : R ∈ Set.Icc (-R) R := right_mem_Icc.mpr (by linarith)
  have hd_negR_le : derivWithin u (Set.Icc (-R) R) (-R) ≤ 0 := by
    have h1 : derivWithin u (Set.Icc (-R) R) (-R) = β * u (-R) := by linarith
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos hβ.le hle
  have hd_nonpos : ∀ x ∈ Set.Icc (-R) R, derivWithin u (Set.Icc (-R) R) x ≤ 0 := fun x hx ↦
    (hant hnegR_mem hx hx.1).trans hd_negR_le
  have hu_ant : AntitoneOn u (Set.Icc (-R) R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-R) R) hu_c2.continuousOn ?_ ?_
    · rw [interior_Icc]
      intro x hx
      exact (differentiableAt_of_contDiffOn_Icc_mem_Ioo hu_c2 hx).differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact hd_nonpos x (Ioo_subset_Icc_self hx)
  have huR_le : u R ≤ 0 := (hu_ant hnegR_mem hposR_mem (by linarith)).trans hle
  have hd_posR_ge : 0 ≤ derivWithin u (Set.Icc (-R) R) R := by
    have h1 : derivWithin u (Set.Icc (-R) R) R = -(β * u R) := by linarith
    have h2 : β * u R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le huR_le
    linarith
  have hd_zero : ∀ x ∈ Set.Ioo (-R) R, deriv u x = 0 := by
    intro x hx
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact le_antisymm (hd_nonpos x (Ioo_subset_Icc_self hx))
      (hd_posR_ge.trans (hant (Ioo_subset_Icc_self hx) hposR_mem hx.2.le))
  obtain ⟨x₀, hx₀, hf_ne⟩ := hf_nontriv
  have hmem₀ : Set.Ioo (-R) R ∈ 𝓝 x₀ := Ioo_mem_nhds hx₀.1 hx₀.2
  have hd2_zero : deriv (deriv u) x₀ = 0 := by
    have hev : deriv u =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem hmem₀ hd_zero
    rw [hev.deriv_eq, deriv_const]
  have hpde := hu_ode x₀ hx₀
  rw [hd2_zero, neg_zero] at hpde
  exact hf_ne hpde.symm

private lemma refl_isSemilinearRobinIntervalSol {R β : ℝ} (hR : 0 < R) {f : ℝ → ℝ} {u : ℝ → ℝ}
    (hu : IsSemilinearRobinIntervalSol R β f u) :
    IsSemilinearRobinIntervalSol R β f (fun x ↦ u (-x)) := by
  obtain ⟨hu_c2, hu_ode, hbc_pos, hbc_neg⟩ := isSemilinearRobinIntervalSol_iff.mp hu
  have hmaps : MapsTo (fun x : ℝ ↦ -x) (Set.Icc (-R) R) (Set.Icc (-R) R) := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hU : UniqueDiffOn ℝ (Set.Icc (-R) R) := uniqueDiffOn_Icc (by linarith)
  have hu_diff : DifferentiableOn ℝ u (Set.Icc (-R) R) := hu_c2.differentiableOn (by simp)
  have hd_c1 : ContDiffOn ℝ 1 (derivWithin u (Set.Icc (-R) R)) (Set.Icc (-R) R) :=
    hu_c2.derivWithin hU le_rfl
  have hd_eq : ∀ y ∈ Set.Ioo (-R) R, deriv (fun t : ℝ ↦ u (-t)) y = -deriv u (-y) := by
    intro y hy
    have hny : -y ∈ Set.Ioo (-R) R := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h1 : HasDerivAt (fun t : ℝ ↦ u (-t)) (deriv u (-y) * (-1)) y :=
      (differentiableAt_of_contDiffOn_Icc_mem_Ioo hu_c2 hny).hasDerivAt.comp y
        (hasDerivAt_id y).neg
    simpa using h1.deriv
  have hnegR_mem : -R ∈ Set.Icc (-R) R := left_mem_Icc.mpr (by linarith)
  have hposR_mem : R ∈ Set.Icc (-R) R := right_mem_Icc.mpr (by linarith)
  refine isSemilinearRobinIntervalSol_iff.mpr
    ⟨hu_c2.comp contDiff_neg.contDiffOn hmaps, fun x hx ↦ ?_, ?_, ?_⟩
  · have hnx : -x ∈ Set.Ioo (-R) R := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hev : deriv (fun t : ℝ ↦ u (-t)) =ᶠ[𝓝 x] fun t : ℝ ↦ -deriv u (-t) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hd_eq
    have hd_diff : DifferentiableAt ℝ (deriv u) (-x) :=
      ((hd_c1.contDiffAt (Icc_mem_nhds hnx.1 hnx.2)).congr_of_eventuallyEq
        (derivWithin_Icc_eventuallyEq_deriv u hnx).symm).differentiableAt one_ne_zero
    have h2 : HasDerivAt (fun t : ℝ ↦ -deriv u (-t)) (-(deriv (deriv u) (-x) * (-1))) x :=
      (hd_diff.hasDerivAt.comp x (hasDerivAt_id x).neg).neg
    rw [hev.deriv_eq, h2.deriv]
    have hode := hu_ode (-x) hnx
    linarith
  · have hcomp : HasDerivWithinAt (fun t : ℝ ↦ u (-t))
        (derivWithin u (Set.Icc (-R) R) (-R) * (-1)) (Set.Icc (-R) R) R :=
      (hu_diff (-R) hnegR_mem).hasDerivWithinAt.comp R
        (hasDerivAt_id R).neg.hasDerivWithinAt hmaps
    rw [hcomp.derivWithin (hU R hposR_mem)]
    linarith
  · have h1 : HasDerivWithinAt u (derivWithin u (Set.Icc (-R) R) R) (Set.Icc (-R) R) (-(-R)) := by
      simpa using (hu_diff R hposR_mem).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun t : ℝ ↦ u (-t))
        (derivWithin u (Set.Icc (-R) R) R * (-1)) (Set.Icc (-R) R) (-R) :=
      h1.comp (-R) (hasDerivAt_id (-R)).neg.hasDerivWithinAt hmaps
    rw [hcomp.derivWithin (hU (-R) hnegR_mem)]
    simp only [neg_neg]
    linarith

end OneDimHelpers

/-- **Strict positivity on `[-R, R]`.** For `R > 0`, `β > 0`, and a nonnegative nonlinearity
`f` not identically zero on `u((-R, R))`, every classical solution `u` to `-u'' = f(u)` in
`(-R, R)` with Robin boundary conditions at `±R` is strictly positive on `[-R, R]`. -/
theorem one_dim_robin_pos_on_Icc {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) {f u : ℝ → ℝ}
    (hu : IsSemilinearRobinIntervalSol R β f u)
    (hf_nonneg : ∀ t : ℝ, 0 ≤ f t)
    (hf_nontriv : ∃ x ∈ Set.Ioo (-R) R, f (u x) ≠ 0) :
    ∀ x ∈ Set.Icc (-R) R, 0 < u x := by
  have hneg : 0 < u (-R) := not_u_neg_R_nonpos hR hβ hu hf_nonneg hf_nontriv
  have hpos : 0 < u R := by
    simpa using not_u_neg_R_nonpos hR hβ (refl_isSemilinearRobinIntervalSol hR hu)
      hf_nonneg (refl_nontriv hf_nontriv)
  obtain ⟨hu_c2, hu_ode, _, _⟩ := isSemilinearRobinIntervalSol_iff.mp hu
  have hant := antitoneOn_derivWithin_of_nonpos hR hu_c2 hu_ode hf_nonneg
  intro x hx
  exact (lt_min hneg hpos).trans_le
    (min_endpoint_le_of_antitone_deriv (by linarith : -R < R) hu_c2 hant hx)

section EndpointSymmetryHelpers

private lemma exists_right_nhd_gt_of_derivWithin_pos {R : ℝ} (hR : 0 < R) {u : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Icc (-R) R))
    (hd_pos : 0 < derivWithin u (Set.Icc (-R) R) (-R)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ R ∧ ∀ z ∈ Set.Ioo (-R) (-R + η), u (-R) < u z := by
  have hnegR_mem : -R ∈ Set.Icc (-R) R := left_mem_Icc.mpr (by linarith)
  have hdw : HasDerivWithinAt u (derivWithin u (Set.Icc (-R) R) (-R)) (Set.Icc (-R) R) (-R) :=
    (hu_c2.differentiableOn (by simp) (-R) hnegR_mem).hasDerivWithinAt
  have h_ev : ∀ᶠ z in 𝓝[Set.Icc (-R) R \ {-R}] (-R), 0 < slope u (-R) z :=
    hasDerivWithinAt_iff_tendsto_slope.1 hdw (Ioi_mem_nhds hd_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp h_ev
  refine ⟨min R δ, lt_min hR hδ_pos, min_le_left R δ, fun z hz ↦ ?_⟩
  have hz_ball : z ∈ Metric.ball (-R) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
    linarith [hz.2, min_le_right R δ]
  have hz_mem : z ∈ Set.Icc (-R) R \ {-R} :=
    ⟨⟨hz.1.le, by linarith [hz.2, min_le_left R δ]⟩, hz.1.ne'⟩
  have hsl : 0 < slope u (-R) z := hδ ⟨hz_ball, hz_mem⟩
  rw [slope_def_field] at hsl
  have hsub_pos : 0 < z - (-R) := sub_pos.mpr hz.1
  by_contra! hle
  have hdiv_nonpos : (u z - u (-R)) / (z - -R) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hsub_pos.le
  linarith

private lemma not_u_R_lt_u_neg_R {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) {f u : ℝ → ℝ}
    (hu : IsSemilinearRobinIntervalSol R β f u)
    (hf_nonneg : ∀ t : ℝ, 0 ≤ f t)
    (hf_nontriv : ∃ x ∈ Set.Ioo (-R) R, f (u x) ≠ 0)
    (hf : IsGNNNonlinearity f)
    (hlt : u R < u (-R)) : False := by
  have hu_pos := one_dim_robin_pos_on_Icc hR hβ hu hf_nonneg hf_nontriv
  have hnegR_mem : -R ∈ Set.Icc (-R) R := left_mem_Icc.mpr (by linarith)
  have hposR_mem : R ∈ Set.Icc (-R) R := right_mem_Icc.mpr (by linarith)
  obtain ⟨hu_c2, hu_ode, hbc_pos, hbc_neg⟩ := isSemilinearRobinIntervalSol_iff.mp hu
  have hd_negR : derivWithin u (Set.Icc (-R) R) (-R) = β * u (-R) := by linarith
  have hd_negR_pos : 0 < derivWithin u (Set.Icc (-R) R) (-R) := by
    rw [hd_negR]
    exact mul_pos hβ (hu_pos (-R) hnegR_mem)
  obtain ⟨η, hη_pos, hη_le, h_right⟩ :=
    exists_right_nhd_gt_of_derivWithin_pos hR hu_c2 hd_negR_pos
  let y₀ : ℝ := -R + η / 2
  have hy₀_mem : y₀ ∈ Set.Ioo (-R) (-R + η) := by
    dsimp only [y₀]
    exact ⟨by linarith, by linarith⟩
  have hy₀_Ioo : y₀ ∈ Set.Ioo (-R) R := ⟨hy₀_mem.1, by linarith [hy₀_mem.2]⟩
  have h_ivt := intermediate_value_Ioo' hy₀_Ioo.2.le
    (hu_c2.continuousOn.mono (Icc_subset_Icc_left hy₀_Ioo.1.le))
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := h_ivt ⟨hlt, h_right y₀ hy₀_mem⟩
  let Λ : Set ℝ := {t ∈ Set.Ioo (-R) R | u t = u (-R)}
  have hz₀_Λ : z₀ ∈ Λ := ⟨⟨hy₀_Ioo.1.trans hz₀_mem.1, hz₀_mem.2⟩, hz₀_eq⟩
  have hΛ_ne : Λ.Nonempty := ⟨z₀, hz₀_Λ⟩
  have hΛ_bdd : BddBelow Λ := ⟨-R, fun t ht ↦ ht.1.1.le⟩
  let lam : ℝ := sInf Λ
  have h_lower : -R + η ≤ lam := by
    refine le_csInf hΛ_ne fun t ht ↦ ?_
    by_contra! hlt_t
    have : u (-R) < u t := h_right t ⟨ht.1.1, hlt_t⟩
    linarith [ht.2]
  have h_negR_lt_lam : -R < lam := by linarith
  have hlam_lt_R : lam < R := (csInf_le hΛ_bdd hz₀_Λ).trans_lt hz₀_Λ.1.2
  have hlam_cl : lam ∈ closure Λ := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, ht_Λ, ht_lt⟩ := exists_lt_of_csInf_lt hΛ_ne (lt_add_of_pos_right lam hε)
    have hlam_le_t : lam ≤ t := csInf_le hΛ_bdd ht_Λ
    refine ⟨t, ht_Λ, ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlam_le_t)]
    linarith
  have hu_lam : u lam = u (-R) := by
    have h_nebot : (𝓝[Λ] lam).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hlam_cl
    have h_cont : ContinuousAt u lam :=
      hu_c2.continuousOn.continuousAt (Icc_mem_nhds h_negR_lt_lam hlam_lt_R)
    have ht1 : Tendsto u (𝓝[Λ] lam) (𝓝 (u lam)) :=
      h_cont.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto u (𝓝[Λ] lam) (𝓝 (u (-R))) :=
      tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ht.2.symm)
    exact tendsto_nhds_unique ht1 ht2
  have hv_pos : ∀ x ∈ Set.Ioo (-R) lam, u (-R) < u x := by
    intro x hx
    have hne : u x ≠ u (-R) := by
      intro heq
      have hx_Λ : x ∈ Λ := ⟨⟨hx.1, hx.2.trans hlam_lt_R⟩, heq⟩
      exact absurd (csInf_le hΛ_bdd hx_Λ) (not_le_of_gt hx.2)
    have hle : u (-R) ≤ u x := by
      by_contra! hlt_x
      let y₁ : ℝ := (-R + min x (-R + η)) / 2
      have hy₁_lt_x : y₁ < x := by
        dsimp only [y₁]
        linarith [hx.1, min_le_left x (-R + η)]
      have hy₁_mem : y₁ ∈ Set.Ioo (-R) (-R + η) := by
        dsimp only [y₁]
        exact ⟨by linarith [lt_min hx.1 (by linarith : -R < -R + η)],
          by linarith [min_le_right x (-R + η)]⟩
      have h_ivt₁ := intermediate_value_Ioo' hy₁_lt_x.le
        (hu_c2.continuousOn.mono (Icc_subset_Icc hy₁_mem.1.le (hx.2.le.trans hlam_lt_R.le)))
      obtain ⟨w, hw_mem, hw_eq⟩ := h_ivt₁ ⟨hlt_x, h_right y₁ hy₁_mem⟩
      have hw_Λ : w ∈ Λ :=
        ⟨⟨hy₁_mem.1.trans hw_mem.1, hw_mem.2.trans (hx.2.trans hlam_lt_R)⟩, hw_eq⟩
      have hlam_le_w : lam ≤ w := csInf_le hΛ_bdd hw_Λ
      linarith [hw_mem.2, hx.2]
    exact lt_of_le_of_ne hle hne.symm
  let v : ℝ → ℝ := fun x ↦ u x - u (-R)
  obtain ⟨f₁, f₂, hf₁, hf₂, hfeq⟩ := isGNNNonlinearity_iff.mp hf
  let g₁ : ℝ → ℝ := fun t ↦ f₁ (t + u (-R))
  let g₂ : ℝ → ℝ := fun t ↦ f₂ (t + u (-R))
  have hg₁ : LocallyLipschitz g₁ := locallyLipschitz_comp_add_right hf₁ (u (-R))
  have hg₂ : Monotone g₂ := fun a b hab ↦ hf₂ (by linarith)
  have hv_c2 : ContDiffOn ℝ 2 v (Set.Icc (-R) lam) :=
    (hu_c2.mono (Icc_subset_Icc_right hlam_lt_R.le)).sub contDiffOn_const
  have hv_ode : ∀ x ∈ Set.Ioo (-R) lam, -deriv (deriv v) x = g₁ (v x) + g₂ (v x) := by
    intro x hx
    have hdv : deriv v = deriv u := by ext z; exact deriv_sub_const (u (-R))
    rw [hdv, hu_ode x ⟨hx.1, hx.2.trans hlam_lt_R⟩, hfeq]
    simp only [g₁, g₂, v, sub_add_cancel]
  have hsym : ∀ x ∈ Set.Icc (-R) lam, u (-R + lam - x) = u x := by
    intro x hx
    have h := MovingPlanes.eq_sub_symm_of_Ioo_laplacian_eq_add h_negR_lt_lam hg₁ hg₂ hv_c2
      (fun z hz ↦ sub_pos.mpr (hv_pos z hz)) (sub_self _) (by simp [v, hu_lam]) hv_ode hx
    dsimp only [v] at h
    linarith
  have hd_lam : deriv u lam = -derivWithin u (Set.Icc (-R) R) (-R) := by
    let φ : ℝ → ℝ := fun t ↦ -R + lam - t
    have hφ_maps : MapsTo φ (Set.Icc (-R) lam) (Set.Icc (-R) R) := fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1, hlam_lt_R]⟩
    have hφ_deriv : HasDerivAt φ (-1) lam := by
      simpa [φ] using (hasDerivAt_id lam).const_sub (-R + lam)
    have hdw_negR : HasDerivWithinAt u (derivWithin u (Set.Icc (-R) R) (-R))
        (Set.Icc (-R) R) (-R) :=
      (hu_c2.differentiableOn (by simp) (-R) hnegR_mem).hasDerivWithinAt
    have hdw_negR' : HasDerivWithinAt u (derivWithin u (Set.Icc (-R) R) (-R))
        (Set.Icc (-R) R) (φ lam) := by
      simpa [φ] using hdw_negR
    have hcomp : HasDerivWithinAt (fun t ↦ u (φ t))
        (derivWithin u (Set.Icc (-R) R) (-R) * (-1)) (Set.Icc (-R) lam) lam :=
      hdw_negR'.comp lam hφ_deriv.hasDerivWithinAt hφ_maps
    have hcongr : HasDerivWithinAt u (-derivWithin u (Set.Icc (-R) R) (-R))
        (Set.Icc (-R) lam) lam := by
      have h1 : HasDerivWithinAt (fun t ↦ u (φ t)) (-derivWithin u (Set.Icc (-R) R) (-R))
          (Set.Icc (-R) lam) lam := by
        simpa using hcomp
      exact h1.congr (fun t ht ↦ (hsym t ht).symm)
        (hsym lam (right_mem_Icc.mpr h_negR_lt_lam.le)).symm
    have h_at_lam : HasDerivWithinAt u (deriv u lam) (Set.Icc (-R) lam) lam :=
      (differentiableAt_of_contDiffOn_Icc_mem_Ioo hu_c2
        ⟨h_negR_lt_lam, hlam_lt_R⟩).hasDerivAt.hasDerivWithinAt
    have hU_lam : UniqueDiffWithinAt ℝ (Set.Icc (-R) lam) lam :=
      uniqueDiffOn_Icc h_negR_lt_lam lam (right_mem_Icc.mpr h_negR_lt_lam.le)
    rw [← h_at_lam.derivWithin hU_lam, hcongr.derivWithin hU_lam]
  have hant := antitoneOn_derivWithin_of_nonpos hR hu_c2 hu_ode hf_nonneg
  have hle_R : derivWithin u (Set.Icc (-R) R) R ≤ derivWithin u (Set.Icc (-R) R) lam :=
    hant ⟨h_negR_lt_lam.le, hlam_lt_R.le⟩ hposR_mem hlam_lt_R.le
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds h_negR_lt_lam hlam_lt_R), hd_lam] at hle_R
  have hβ_le : β * u (-R) ≤ β * u R := by linarith
  have hu_le : u (-R) ≤ u R := le_of_mul_le_mul_left hβ_le hβ
  linarith

private lemma gt_endpoint_on_Ioo_of_eq_endpoints {R β : ℝ} (hR : 0 < R) (hβ : 0 < β)
    {f u : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Icc (-R) R))
    (hu_ode : ∀ x ∈ Set.Ioo (-R) R, -deriv (deriv u) x = f (u x))
    (hf_nonneg : ∀ t : ℝ, 0 ≤ f t)
    (hbc_pos : derivWithin u (Set.Icc (-R) R) R + β * u R = 0)
    (hu_R_pos : 0 < u R) (hu_eq : u R = u (-R)) :
    ∀ x ∈ Set.Ioo (-R) R, u R < u x := by
  have hant := antitoneOn_derivWithin_of_nonpos hR hu_c2 hu_ode hf_nonneg
  have hposR_mem : R ∈ Set.Icc (-R) R := right_mem_Icc.mpr (by linarith)
  intro x hx
  by_contra! hle
  have hx_le_negR : u x ≤ u (-R) := hle.trans_eq hu_eq
  have hdiff_Ioo : ∀ y ∈ Set.Ioo (-R) R, DifferentiableAt ℝ u y := fun y hy ↦
    differentiableAt_of_contDiffOn_Icc_mem_Ioo hu_c2 hy
  obtain ⟨c, hc_mem, hdc⟩ := exists_deriv_eq_slope u hx.1
    (hu_c2.continuousOn.mono (Icc_subset_Icc_right hx.2.le))
    (fun y hy ↦ (hdiff_Ioo y ⟨hy.1, hy.2.trans hx.2⟩).differentiableWithinAt)
  have hc_Ioo : c ∈ Set.Ioo (-R) R := ⟨hc_mem.1, hc_mem.2.trans hx.2⟩
  have hdc_nonpos : deriv u c ≤ 0 := by
    rw [hdc]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx_le_negR) (sub_pos.mpr hx.1).le
  have hdw_nonpos : ∀ t ∈ Set.Icc x R, derivWithin u (Set.Icc (-R) R) t ≤ 0 := by
    intro t ht
    have hle_c : derivWithin u (Set.Icc (-R) R) t ≤ derivWithin u (Set.Icc (-R) R) c :=
      hant (Ioo_subset_Icc_self hc_Ioo) ⟨hx.1.le.trans ht.1, ht.2⟩
        (hc_mem.2.le.trans ht.1)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2)] at hle_c
    exact hle_c.trans hdc_nonpos
  have hu_ant_xR : AntitoneOn u (Set.Icc x R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x R)
      (hu_c2.continuousOn.mono (Icc_subset_Icc_left hx.1.le)) ?_ ?_
    · rw [interior_Icc]
      intro y hy
      exact (hdiff_Ioo y ⟨hx.1.trans hy.1, hy.2⟩).differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      have hy_Ioo : y ∈ Set.Ioo (-R) R := ⟨hx.1.trans hy.1, hy.2⟩
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hy_Ioo.1 hy_Ioo.2)]
      exact hdw_nonpos y (Ioo_subset_Icc_self hy)
  have hu_const_xR : ∀ t ∈ Set.Icc x R, u t = u R := by
    intro t ht
    exact le_antisymm ((hu_ant_xR ⟨le_rfl, hx.2.le⟩ ht ht.1).trans hle)
      (hu_ant_xR ht ⟨hx.2.le, le_rfl⟩ ht.2)
  have hev_R : u =ᶠ[𝓝[Set.Icc (-R) R] R] fun _ ↦ u R :=
    eventually_nhdsWithin_iff.mpr
      (Filter.eventually_of_mem (Ioi_mem_nhds hx.2) fun z hz hz_Icc ↦
        hu_const_xR z ⟨hz.le, hz_Icc.2⟩)
  have hdw_R : HasDerivWithinAt u 0 (Set.Icc (-R) R) R :=
    (hasDerivWithinAt_const R (Set.Icc (-R) R) (u R)).congr_of_eventuallyEq hev_R rfl
  have hU : UniqueDiffWithinAt ℝ (Set.Icc (-R) R) R :=
    uniqueDiffOn_Icc (by linarith) R hposR_mem
  have hd_R_zero : derivWithin u (Set.Icc (-R) R) R = 0 := hdw_R.derivWithin hU
  have hβuR : 0 < β * u R := mul_pos hβ hu_R_pos
  linarith

end EndpointSymmetryHelpers

/-- **Equality at the endpoints `±R`.** Under the hypotheses of `one_dim_robin_pos_on_Icc`
together with a Gidas–Ni–Nirenberg splitting `f = f₁ + f₂` (`f₁` locally Lipschitz, `f₂` monotone),
any solution `u` satisfies `u R = u (-R)`. -/
theorem one_dim_robin_eq_endpoints {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) {f u : ℝ → ℝ}
    (hu : IsSemilinearRobinIntervalSol R β f u)
    (hf_nonneg : ∀ t : ℝ, 0 ≤ f t)
    (hf_nontriv : ∃ x ∈ Set.Ioo (-R) R, f (u x) ≠ 0)
    (hf : IsGNNNonlinearity f) :
    u R = u (-R) := by
  have h1 : ¬ u R < u (-R) :=
    fun hlt ↦ not_u_R_lt_u_neg_R hR hβ hu hf_nonneg hf_nontriv hf hlt
  have h2 : ¬ u (-R) < u R := fun hlt ↦
    not_u_R_lt_u_neg_R hR hβ (refl_isSemilinearRobinIntervalSol hR hu)
      hf_nonneg (refl_nontriv hf_nontriv) hf (by simpa using hlt)
  exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)

/-- **One-dimensional Robin symmetry and monotonicity.** Let `R > 0`, `β > 0`, and let `f ≥ 0`
admit a decomposition `f = f₁ + f₂` with `f₁` locally Lipschitz and `f₂` non-decreasing. For every
`C²([-R, R])` solution `u` to `-u'' = f(u)` on `(-R, R)` satisfying Robin boundary conditions
`u'(R) + β u(R) = 0` and `-u'(-R) + β u(-R) = 0` such that `f ∘ u` does not vanish identically
on `(-R, R)`, `u` is even (`u x = u (-x)` on `[-R, R]`), satisfies `deriv u 0 = 0`, and is
strictly decreasing on `(0, R]` (`deriv u x < 0` on `(0, R)` and
`derivWithin u (Set.Icc (-R) R) x < 0` on `(0, R]`). -/
theorem one_dim_robin_symmetry {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) {f u : ℝ → ℝ}
    (hf_nonneg : ∀ t : ℝ, 0 ≤ f t)
    (hf_nontriv : ∃ x ∈ Set.Ioo (-R) R, f (u x) ≠ 0)
    (hf : IsGNNNonlinearity f)
    (hu : IsSemilinearRobinIntervalSol R β f u) :
    (∀ x ∈ Set.Icc (-R) R, u x = u (-x)) ∧
      deriv u 0 = 0 ∧
      (∀ x ∈ Set.Ioo 0 R, deriv u x < 0) ∧
      (∀ x ∈ Set.Ioc 0 R, derivWithin u (Set.Icc (-R) R) x < 0) := by
  have hu_pos := one_dim_robin_pos_on_Icc hR hβ hu hf_nonneg hf_nontriv
  have hu_eq := one_dim_robin_eq_endpoints hR hβ hu hf_nonneg hf_nontriv hf
  obtain ⟨hu_c2, hu_ode, hbc_pos, _⟩ := isSemilinearRobinIntervalSol_iff.mp hu
  have hu_R_pos : 0 < u R := hu_pos R (right_mem_Icc.mpr (by linarith))
  have hu_gt_R : ∀ x ∈ Set.Ioo (-R) R, u R < u x :=
    gt_endpoint_on_Ioo_of_eq_endpoints hR hβ hu_c2 hu_ode hf_nonneg hbc_pos hu_R_pos hu_eq
  let v : ℝ → ℝ := fun x ↦ u x - u R
  obtain ⟨f₁, f₂, hf₁, hf₂, hfeq⟩ := isGNNNonlinearity_iff.mp hf
  let g₁ : ℝ → ℝ := fun t ↦ f₁ (t + u R)
  let g₂ : ℝ → ℝ := fun t ↦ f₂ (t + u R)
  have h_lt : -R < R := by linarith
  have hg₁ : LocallyLipschitz g₁ := locallyLipschitz_comp_add_right hf₁ (u R)
  have hg₂ : Monotone g₂ := fun a b hab ↦ hf₂ (by linarith)
  have hv_c2 : ContDiffOn ℝ 2 v (Set.Icc (-R) R) := hu_c2.sub contDiffOn_const
  have hv_pos : ∀ x ∈ Set.Ioo (-R) R, 0 < v x := fun x hx ↦ sub_pos.mpr (hu_gt_R x hx)
  have hv_a : v (-R) = 0 := by simp [v, hu_eq]
  have hv_b : v R = 0 := sub_self (u R)
  have hdv : deriv v = deriv u := by ext z; exact deriv_sub_const (u R)
  have hv_ode : ∀ x ∈ Set.Ioo (-R) R, -deriv (deriv v) x = g₁ (v x) + g₂ (v x) := by
    intro x hx
    rw [hdv, hu_ode x hx, hfeq]
    simp only [g₁, g₂, v, sub_add_cancel]
  have hsym : ∀ x ∈ Set.Icc (-R) R, u x = u (-x) := by
    intro x hx
    have h := MovingPlanes.eq_sub_symm_of_Ioo_laplacian_eq_add h_lt hg₁ hg₂ hv_c2 hv_pos
      hv_a hv_b hv_ode hx
    have h_eq : -R + R - x = -x := by ring
    rw [h_eq] at h
    dsimp only [v] at h
    linarith
  have hd0 : deriv u 0 = 0 := by
    have hc := MovingPlanes.deriv_center_eq_zero_of_Ioo_laplacian_eq_add h_lt hg₁ hg₂ hv_c2 hv_pos
      hv_a hv_b hv_ode
    have h_mid : (-R + R) / 2 = 0 := by ring
    rwa [h_mid, hdv] at hc
  have hd_neg : ∀ x ∈ Set.Ioo 0 R, deriv u x < 0 := by
    intro x hx
    have h_mid : (-R + R) / 2 = 0 := by ring
    have hneg := MovingPlanes.deriv_neg_of_Ioo_laplacian_eq_add h_lt hg₁ hg₂ hv_c2 hv_pos
      hv_a hv_b hv_ode (x := x) (by rwa [h_mid])
    rwa [hdv] at hneg
  have hdw_neg : ∀ x ∈ Set.Ioc 0 R, derivWithin u (Set.Icc (-R) R) x < 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with hx_eq | hxR
    · rw [hx_eq]
      have : derivWithin u (Set.Icc (-R) R) R = -(β * u R) := by linarith
      rw [this]
      exact neg_lt_zero.mpr (mul_pos hβ hu_R_pos)
    · have hx_Ioo : x ∈ Set.Ioo (-R) R := ⟨by linarith [hx.1], hxR⟩
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2)]
      exact hd_neg x ⟨hx.1, hxR⟩
  exact ⟨hsym, hd0, hd_neg, hdw_neg⟩

/-- **Endpoint strictness disproof at `x = 0`.** The quadratic function `u(x) := 3 - x^2` on
`[-1, 1]` with `β = 1` and `f(t) = 2` satisfies all hypotheses of `one_dim_robin_symmetry` yet
has `deriv u 0 = 0` and `derivWithin u (Set.Icc (-1) 1) 0 = 0`, refuting strict inequality at the
left endpoint `0` of `[0, R]`. -/
theorem one_dim_robin_zero_endpoint_counterexample :
    let u : ℝ → ℝ := fun x ↦ 3 - x ^ 2
    let f : ℝ → ℝ := fun _ ↦ 2
    (0 : ℝ) < 1 ∧
      (∀ t : ℝ, 0 ≤ f t) ∧
      (∃ x ∈ Set.Ioo (-1 : ℝ) 1, f (u x) ≠ 0) ∧
      IsGNNNonlinearity f ∧
      IsSemilinearRobinIntervalSol 1 1 f u ∧
      deriv u 0 = 0 ∧
      derivWithin u (Set.Icc (-1 : ℝ) 1) 0 = 0 ∧
      ¬ (deriv u 0 < 0) ∧
      ¬ (derivWithin u (Set.Icc (-1 : ℝ) 1) 0 < 0) := by
  intro u f
  have hf_nonneg : ∀ t : ℝ, 0 ≤ f t := fun _ ↦ by norm_num
  have hf_nontriv : ∃ x ∈ Set.Ioo (-1 : ℝ) 1, f (u x) ≠ 0 :=
    ⟨0, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hf : IsGNNNonlinearity f :=
    IsGNNNonlinearity.of_locallyLipschitz (LocallyLipschitz.const 2)
  have hu_c2 : ContDiffOn ℝ 2 u (Set.Icc (-1 : ℝ) 1) :=
    (contDiff_const.sub (contDiff_id.pow 2)).contDiffOn
  have hd1 : deriv u = fun x : ℝ ↦ -2 * x := by
    ext x
    have h1 : HasDerivAt u (-2 * x) x := by
      simpa [u] using (hasDerivAt_pow 2 x).const_sub (3 : ℝ)
    exact h1.deriv
  have hu_ode : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, -deriv (deriv u) x = f (u x) := by
    intro x _
    rw [hd1]
    have h2 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
    rw [h2.deriv]
    norm_num
  have hU : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hd_within : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin u (Set.Icc (-1 : ℝ) 1) x = -2 * x := by
    intro x hx
    have h1 : HasDerivAt u (-2 * x) x := by
      simpa [u] using (hasDerivAt_pow 2 x).const_sub (3 : ℝ)
    exact h1.hasDerivWithinAt.derivWithin (hU x hx)
  have hbc_pos : derivWithin u (Set.Icc (-1 : ℝ) 1) 1 + 1 * u 1 = 0 := by
    rw [hd_within 1 (right_mem_Icc.mpr (by norm_num))]
    dsimp only [u]
    norm_num
  have hbc_neg : -derivWithin u (Set.Icc (-1 : ℝ) 1) (-1) + 1 * u (-1) = 0 := by
    rw [hd_within (-1) (left_mem_Icc.mpr (by norm_num))]
    dsimp only [u]
    norm_num
  have hu : IsSemilinearRobinIntervalSol 1 1 f u :=
    isSemilinearRobinIntervalSol_iff.mpr ⟨hu_c2, hu_ode, hbc_pos, hbc_neg⟩
  have hsym := one_dim_robin_symmetry zero_lt_one zero_lt_one hf_nonneg hf_nontriv hf hu
  have hd0 : deriv u 0 = 0 := hsym.2.1
  have hdw0 : derivWithin u (Set.Icc (-1 : ℝ) 1) 0 = 0 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)), hd0]
  refine ⟨zero_lt_one, hf_nonneg, hf_nontriv, hf, hu, hd0, hdw0, ?_, ?_⟩
  · rw [hd0]; exact lt_irrefl 0
  · rw [hdw0]; exact lt_irrefl 0

end Papers.arxiv_2304_00806

end

end
