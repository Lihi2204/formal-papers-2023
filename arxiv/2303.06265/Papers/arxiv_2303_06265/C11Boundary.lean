module

/-
Source paper attribution (adapted work):
Title: A geometric approach to second-order differentiability of convex functions
Authors: Daniel Azagra, Anthony Cappello, Piotr Hajłasz
Source: arXiv:2303.06265v1 (https://arxiv.org/abs/2303.06265), DOI: 10.1090/bproc/190
Copyright © 2023 Daniel Azagra, Anthony Cappello, Piotr Hajłasz (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see Section 5
of the CC BY 4.0 legal code for the disclaimer of warranties).
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source paper.
No endorsement by the authors is implied.
-/

public import PaperLib.Analysis.Convex.BoundaryC1
public import Papers.arxiv_2303_06265.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous

/-!
# $C^{1,1}$ Boundaries of Convex Bodies and Rolling-Ball Characterization (`arXiv:2303.06265v1`)

This file proves Lemma `\label{T3}` of Azagra–Cappello–Hajłasz (`arXiv:2303.06265v1`) in both
directions—a compact convex body $W$ has locally $C^{1,1}$ boundary iff $W = W(r)$ for some
$r > 0$—together with the supporting-field $C^{1,1}$ graph criteria used in
`Papers.arxiv_2303_06265.C11BoundaryBridge`.

## Main declarations

- **Boundary inclusion and $C^{1,1}$ subgradient / graph criteria**:
  `Papers.arxiv_2303_06265.subset_of_frontier_subset_of_convex`,
  `Papers.arxiv_2303_06265.isC11On_of_subgradient_lipschitzOnWith`,
  `Papers.arxiv_2303_06265.isC11On_graph_of_supporting_field`.
- **Inward unit normals of $C^{1,1}_{\mathrm{loc}}$ convex hypersurfaces**:
  `Papers.arxiv_2303_06265.hasUniqueInwardNormal_of_hasC11LocGraph`,
  `Papers.arxiv_2303_06265.locallyLipschitzOn_inwardUnitNormal_of_hasC11LocGraph`,
  `Papers.arxiv_2303_06265.exists_lipschitzOnWith_inwardUnitNormal_of_hasC11LocGraph`.
- **Rolling-ball characterization of $C^{1,1}$ boundaries**:
  `Papers.arxiv_2303_06265.hasC11LocGraph_frontier_of_ballUnionBody_eq`,
  `Papers.arxiv_2303_06265.exists_ballUnionBody_eq_of_hasC11LocGraph_frontier`,
  `Papers.arxiv_2303_06265.hasC11LocGraph_frontier_iff_exists_ballUnionBody_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.06265v1`):
- Lemma `\label{T3}` (Section 3, lines 504–554):
  `Papers.arxiv_2303_06265.hasC11LocGraph_frontier_of_ballUnionBody_eq`
  (Second Proof, lines 515–554),
  `Papers.arxiv_2303_06265.exists_ballUnionBody_eq_of_hasC11LocGraph_frontier`
  (converse implication),
  `Papers.arxiv_2303_06265.hasC11LocGraph_frontier_iff_exists_ballUnionBody_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open Convex Filter Metric Set Topology
open Optimization (metricProj)
open scoped InnerProductSpace NNReal

/-! ### 1. Orthogonal Decomposition and Norm Estimates -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def orthProj {ν : E} (hν : ‖ν‖ = 1) (v : E) :
    (Submodule.span ℝ {ν})ᗮ :=
  ⟨v - ⟪v, ν⟫_ℝ • ν, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hν]; simp⟩

private lemma orthProj_add_inner_smul {ν : E} (hν : ‖ν‖ = 1) (v : E) :
    ((orthProj hν v : (Submodule.span ℝ {ν})ᗮ) : E) + ⟪v, ν⟫_ℝ • ν = v :=
  sub_add_cancel _ _

private lemma inner_coe_orth {ν : E} (u : (Submodule.span ℝ {ν})ᗮ) : ⟪(u : E), ν⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2

private lemma inner_add_smul_unit {ν : E} (hν : ‖ν‖ = 1) (u : (Submodule.span ℝ {ν})ᗮ) (t : ℝ) :
    ⟪(u : E) + t • ν, ν⟫_ℝ = t := by
  rw [inner_add_left, inner_coe_orth, zero_add, inner_smul_left, real_inner_self_eq_norm_sq, hν]
  simp

private lemma orthProj_add_smul {ν : E} (hν : ‖ν‖ = 1) (u : (Submodule.span ℝ {ν})ᗮ) (t : ℝ) :
    orthProj hν ((u : E) + t • ν) = u := Subtype.ext <| by
  change (u : E) + t • ν - _ = _; rw [inner_add_smul_unit hν, add_sub_cancel_right]

/-- Pythagorean norm-squared identity `‖u + t • ν‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2` for `u ⟂ ν` and
`‖ν‖ = 1`. -/
theorem norm_sq_add_smul_unit {ν : E} (hν : ‖ν‖ = 1)
    (u : (Submodule.span ℝ {ν})ᗮ) (t : ℝ) : ‖(u : E) + t • ν‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, inner_coe_orth, mul_zero, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs]; rfl

private lemma norm_orthProj_le {ν : E} (hν : ‖ν‖ = 1) (v : E) : ‖orthProj hν v‖ ≤ ‖v‖ := by
  have h : ‖orthProj hν v‖ ^ 2 + ⟪v, ν⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
    rw [← norm_sq_add_smul_unit hν (orthProj hν v) ⟪v, ν⟫_ℝ, orthProj_add_inner_smul hν v]
  nlinarith [sq_nonneg ⟪v, ν⟫_ℝ, norm_nonneg (orthProj hν v), norm_nonneg v]

private lemma norm_orthProj_sub_le {ν : E} (hν : ‖ν‖ = 1) (v₁ v₂ : E) :
    ‖orthProj hν v₁ - orthProj hν v₂‖ ≤ ‖v₁ - v₂‖ := by
  have hsub : orthProj hν (v₁ - v₂) = orthProj hν v₁ - orthProj hν v₂ :=
    Subtype.ext <| by
      change v₁ - v₂ - ⟪v₁ - v₂, ν⟫_ℝ • ν = (v₁ - ⟪v₁, ν⟫_ℝ • ν) - (v₂ - ⟪v₂, ν⟫_ℝ • ν)
      rw [inner_sub_left, sub_smul]; abel
  rw [← hsub]; exact norm_orthProj_le hν (v₁ - v₂)

private lemma inner_eq_inner_orthProj_add {ν : E} (hν : ‖ν‖ = 1) (v : E)
    (u : (Submodule.span ℝ {ν})ᗮ) (t : ℝ) :
    ⟪v, (u : E) + t • ν⟫_ℝ = ⟪orthProj hν v, u⟫_ℝ + t * ⟪v, ν⟫_ℝ := by
  rw [inner_add_right, inner_smul_right]
  have h1 : ⟪v, (u : E)⟫_ℝ = ⟪orthProj hν v, u⟫_ℝ := by
    change ⟪v, (u : E)⟫_ℝ = ⟪v - ⟪v, ν⟫_ℝ • ν, (u : E)⟫_ℝ
    rw [inner_sub_left, inner_smul_left, real_inner_comm (u : E) ν, inner_coe_orth]; simp
  rw [h1]

private lemma continuous_orthProj {ν : E} (hν : ‖ν‖ = 1) : Continuous (orthProj hν) :=
  LipschitzWith.continuous (K := 1) <| LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using norm_orthProj_sub_le hν v₁ v₂

/-- Quantitative Lipschitz bound for `-(α⁻¹ • u)` when `α ≥ c > 0` and `‖u₂‖ ≤ M`. -/
theorem norm_neg_inv_smul_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α₁ α₂ c M : ℝ} {u₁ u₂ : V} (hc : 0 < c) (hα₁ : c ≤ α₁) (hα₂ : c ≤ α₂) (hu₂ : ‖u₂‖ ≤ M) :
    ‖-(α₁⁻¹ • u₁) - -(α₂⁻¹ • u₂)‖ ≤ c⁻¹ * ‖u₁ - u₂‖ + (M / c ^ 2) * |α₁ - α₂| := by
  have hα₁pos : 0 < α₁ := lt_of_lt_of_le hc hα₁; have hα₂pos : 0 < α₂ := lt_of_lt_of_le hc hα₂
  rw [show -(α₁⁻¹ • u₁) - -(α₂⁻¹ • u₂) = -(α₁⁻¹ • (u₁ - u₂) + (α₁⁻¹ - α₂⁻¹) • u₂) by
    rw [smul_sub, sub_smul]; abel, norm_neg]
  have hinv_le : α₁⁻¹ ≤ c⁻¹ := inv_anti₀ hc hα₁
  have hinv_diff : |α₁⁻¹ - α₂⁻¹| ≤ |α₁ - α₂| / c ^ 2 := by
    rw [show α₁⁻¹ - α₂⁻¹ = (α₂ - α₁) / (α₁ * α₂) by field_simp [hα₁pos.ne', hα₂pos.ne'],
      abs_div, abs_sub_comm, abs_of_pos (mul_pos hα₁pos hα₂pos)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hc) (by nlinarith)
  calc ‖α₁⁻¹ • (u₁ - u₂) + (α₁⁻¹ - α₂⁻¹) • u₂‖
      ≤ ‖α₁⁻¹ • (u₁ - u₂)‖ + ‖(α₁⁻¹ - α₂⁻¹) • u₂‖ := norm_add_le _ _
    _ = α₁⁻¹ * ‖u₁ - u₂‖ + |α₁⁻¹ - α₂⁻¹| * ‖u₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hα₁pos)]
    _ ≤ c⁻¹ * ‖u₁ - u₂‖ + (|α₁ - α₂| / c ^ 2) * M := by gcongr
    _ = c⁻¹ * ‖u₁ - u₂‖ + (M / c ^ 2) * |α₁ - α₂| := by ring

private lemma norm_inv_norm_smul_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : V} {c : ℝ} (hc : 0 < c) (ha : c ≤ ‖a‖) (hb : c ≤ ‖b‖) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ (2 / c) * ‖a - b‖ := by
  have hapos : 0 < ‖a‖ := lt_of_lt_of_le hc ha; have hbpos : 0 < ‖b‖ := lt_of_lt_of_le hc hb
  rw [show ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b by
    rw [smul_sub, sub_smul]; abel]
  have hdiff : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
    rw [show ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) by field_simp [hapos.ne', hbpos.ne'],
      abs_div, abs_of_pos (mul_pos hapos hbpos)]; field_simp [hbpos.ne']
  have htri : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
  calc ‖‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b‖
      ≤ ‖‖a‖⁻¹ • (a - b)‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ := norm_add_le _ _
    _ = ‖a‖⁻¹ * ‖a - b‖ + |‖b‖ - ‖a‖| / ‖a‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hapos), hdiff]
    _ ≤ ‖a‖⁻¹ * ‖a - b‖ + ‖a - b‖ / ‖a‖ := by gcongr
    _ = (2 / ‖a‖) * ‖a - b‖ := by ring
    _ ≤ (2 / c) * ‖a - b‖ := by gcongr

/-- For a closed convex body `W`, inward supporting normals to `interior W` at `p` are unit
vectors `n` with `0 ≤ ⟪n, z - p⟫_ℝ` for all `z ∈ W`. -/
theorem isInwardSupportingNormal_interior_iff {W : Set E} (hW : IsClosedConvexBody W)
    {p n : E} :
    (interior W).IsInwardSupportingNormal p n ↔ ‖n‖ = 1 ∧ ∀ z ∈ W, 0 ≤ ⟪n, z - p⟫_ℝ := by
  rw [Set.isInwardSupportingNormal_iff_closure isOpen_interior, hW.closure_interior_eq]

private def cyl {ν : E} (hν : ‖ν‖ = 1) (p : E) (a b : ℝ) : Set E :=
  {z | ‖orthProj hν (z - p)‖ < b ∧ -a < ⟪z - p, ν⟫_ℝ ∧ ⟪z - p, ν⟫_ℝ < a}

private lemma isOpen_cyl {ν : E} (hν : ‖ν‖ = 1) (p : E) (a b : ℝ) : IsOpen (cyl hν p a b) := by
  have hc1 : Continuous fun z : E ↦ ‖orthProj hν (z - p)‖ :=
    ((continuous_orthProj hν).comp (continuous_id.sub continuous_const)).norm
  have hc2 : Continuous fun z : E ↦ ⟪z - p, ν⟫_ℝ :=
    (continuous_id.sub continuous_const).inner continuous_const
  exact (isOpen_lt hc1 continuous_const).inter
    ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const))

private lemma self_mem_cyl {ν : E} (hν : ‖ν‖ = 1) (p : E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    p ∈ cyl hν p a b := by
  have h0 : orthProj hν (p - p) = 0 := Subtype.ext <| by simp [orthProj]
  exact ⟨by rw [h0, norm_zero]; exact hb, by simp [ha], by simp [ha]⟩

private lemma isPreconnected_cylStrip {ν : E} (hν : ‖ν‖ = 1) (p : E) {b : ℝ}
    {f₁ f₂ : (Submodule.span ℝ {ν})ᗮ → ℝ}
    (hf₁ : ContinuousOn f₁ (ball 0 b)) (hf₂ : ContinuousOn f₂ (ball 0 b))
    (hlt : ∀ u ∈ ball 0 b, f₁ u < f₂ u) :
    IsPreconnected {z : E | ‖orthProj hν (z - p)‖ < b ∧
      f₁ (orthProj hν (z - p)) < ⟪z - p, ν⟫_ℝ ∧ ⟪z - p, ν⟫_ℝ < f₂ (orthProj hν (z - p))} := by
  let V := (Submodule.span ℝ {ν})ᗮ; let D : Set (V × ℝ) := ball (0 : V) b ×ˢ Ioo (0 : ℝ) 1
  let F : V × ℝ → E := fun q ↦ p + (q.1 : E) + ((1 - q.2) * f₁ q.1 + q.2 * f₂ q.1) • ν
  have hF_cont : ContinuousOn F D :=
    (continuousOn_const.add (continuous_subtype_val.comp continuous_fst).continuousOn).add
      ((((continuousOn_const.sub continuous_snd.continuousOn).mul
          (hf₁.comp continuous_fst.continuousOn fun (q : V × ℝ) (hq : q ∈ D) ↦ hq.1)).add
        (continuous_snd.continuousOn.mul
          (hf₂.comp continuous_fst.continuousOn fun (q : V × ℝ) (hq : q ∈ D) ↦ hq.1))).smul
        continuousOn_const)
  have hF_img : F '' D = {z : E | ‖orthProj hν (z - p)‖ < b ∧
      f₁ (orthProj hν (z - p)) < ⟪z - p, ν⟫_ℝ ∧ ⟪z - p, ν⟫_ℝ < f₂ (orthProj hν (z - p))} := by
    ext z; constructor
    · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
      have hsub : F (u, s) - p = (u : E) + ((1 - s) * f₁ u + s * f₂ u) • ν := by
        simp only [F, add_assoc, add_sub_cancel_left]
      have hlt_u := hlt u hu
      exact ⟨by rw [hsub, orthProj_add_smul hν]; exact mem_ball_zero_iff.mp hu,
        by rw [hsub, orthProj_add_smul hν, inner_add_smul_unit hν]; nlinarith [hs.1, hs.2],
        by rw [hsub, orthProj_add_smul hν, inner_add_smul_unit hν]; nlinarith [hs.1, hs.2]⟩
    · rintro ⟨hub, hlt₁, hlt₂⟩
      let u : V := orthProj hν (z - p); let t : ℝ := ⟪z - p, ν⟫_ℝ
      have hden : 0 < f₂ u - f₁ u := sub_pos.mpr (hlt₁.trans hlt₂)
      let s : ℝ := (t - f₁ u) / (f₂ u - f₁ u)
      refine ⟨(u, s), ⟨mem_ball_zero_iff.mpr hub, div_pos (sub_pos.mpr hlt₁) hden,
        (div_lt_one hden).mpr (sub_lt_sub_right hlt₂ _)⟩, ?_⟩
      have ht : (1 - s) * f₁ u + s * f₂ u = t := by dsimp only [s]; field_simp [hden.ne']; ring
      change p + (u : E) + ((1 - s) * f₁ u + s * f₂ u) • ν = z
      rw [ht, add_assoc, orthProj_add_inner_smul hν (z - p), add_sub_cancel]
  rw [← hF_img]
  exact ((convex_ball (0 : V) b).prod (convex_Ioo (0 : ℝ) 1)).isPreconnected.image _ hF_cont

end Helpers

private lemma mem_interior_or_compl_of_isPreconnected {E : Type*} [TopologicalSpace E]
    {W S : Set E} (hW : IsClosed W) (hS : IsPreconnected S) (hdisj : Disjoint S (frontier W)) :
    S ⊆ interior W ∨ S ⊆ Wᶜ := by
  have hcover : S ⊆ interior W ∪ Wᶜ := fun z hz ↦ by
    by_cases hzW : z ∈ W
    · left; by_contra hzi; exact Set.disjoint_left.mp hdisj hz ⟨subset_closure hzW, hzi⟩
    · exact Or.inr hzW
  by_cases hne : (S ∩ interior W).Nonempty
  · exact Or.inl <| hS.subset_left_of_subset_union isOpen_interior hW.isOpen_compl
      (Set.disjoint_left.mpr fun _ hzi hzW ↦ hzW (interior_subset hzi)) hcover hne
  · exact Or.inr fun z hz ↦ (hcover hz).resolve_left fun hzi ↦ hne ⟨z, hz, hzi⟩

/-! ### 2. Convexity of Inner Parallel Sets, Rolling-Ball Unions, and $C^{1,1}$ Criterion -/

section BasicConvexGeometry

private lemma closedBall_combo_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : Convex ℝ W) {x₁ x₂ : E} {r a b : ℝ} (h₁ : closedBall x₁ r ⊆ W)
    (h₂ : closedBall x₂ r ⊆ W) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    closedBall (a • x₁ + b • x₂) r ⊆ W := fun z hz ↦ by
  let w : E := z - (a • x₁ + b • x₂)
  have hw : ‖w‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm, w] using hz
  have hz_eq : z = a • (x₁ + w) + b • (x₂ + w) := by
    calc z = (a • x₁ + b • x₂) + (a + b) • w := by rw [hab, one_smul, add_sub_cancel]
      _ = a • (x₁ + w) + b • (x₂ + w) := by rw [add_smul, smul_add, smul_add]; abel
  rw [hz_eq]
  exact hW (h₁ (by simpa [mem_closedBall, dist_eq_norm] using hw))
    (h₂ (by simpa [mem_closedBall, dist_eq_norm] using hw)) ha hb hab

private lemma convex_innerParallelBody_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsClosedConvexBody W) (hfr : (frontier W).Nonempty) {r : ℝ} (hr : 0 < r) :
    Convex ℝ (innerParallelBody W r) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_innerParallelBody_iff_closedBall_subset hW hfr hr] at hx₁ hx₂ ⊢
  exact closedBall_combo_subset hW.convex hx₁ hx₂ ha hb hab

private lemma convex_ballUnionBody_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : Convex ℝ W) (r : ℝ) : Convex ℝ (ballUnionBody W r) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rcases mem_ballUnionBody_iff.mp hy₁ with ⟨x₁, hx₁sub, hy₁x₁⟩
  rcases mem_ballUnionBody_iff.mp hy₂ with ⟨x₂, hx₂sub, hy₂x₂⟩
  refine mem_ballUnionBody_iff.mpr
    ⟨a • x₁ + b • x₂, closedBall_combo_subset hW hx₁sub hx₂sub ha hb hab, ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hy₁x₁ hy₂x₂ ⊢
  rw [show a • y₁ + b • y₂ - (a • x₁ + b • x₂) = a • (y₁ - x₁) + b • (y₂ - x₂) by
    rw [smul_sub, smul_sub]; abel]
  calc ‖a • (y₁ - x₁) + b • (y₂ - x₂)‖ ≤ ‖a • (y₁ - x₁)‖ + ‖b • (y₂ - x₂)‖ := norm_add_le _ _
    _ = a * ‖y₁ - x₁‖ + b * ‖y₂ - x₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hy₁x₁ ha)
        (mul_le_mul_of_nonneg_left hy₂x₂ hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- In a nontrivial real normed space, if `W` is compact and `K` is convex with `frontier W ⊆ K`,
then `W ⊆ K`. -/
theorem subset_of_frontier_subset_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {W K : Set E} (hW : IsCompact W) (hK : Convex ℝ K) (hfr : frontier W ⊆ K) :
    W ⊆ K := by
  intro x hxW
  by_cases hxfr : x ∈ frontier W
  · exact hfr hxfr
  have hxint : x ∈ interior W := by by_contra hni; exact hxfr ⟨subset_closure hxW, hni⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let v : E := ‖v₀‖⁻¹ • v₀
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hW.isBounded
  have hex_exit : ∀ w : E, ‖w‖ = 1 → ∃ t : ℝ, 0 < t ∧ x + t • w ∈ frontier W := fun w hw ↦ by
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • w ∈ W}
    have hSne : S.Nonempty := ⟨0, le_rfl, by simpa using hxW⟩
    have hSbdd : BddAbove S := ⟨R + ‖x‖, fun t ⟨ht0, htW⟩ ↦ by
      have htw : t = ‖t • w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, hw, mul_one]
      have htri : ‖t • w‖ ≤ ‖x + t • w‖ + ‖x‖ := by simpa using norm_sub_le (x + t • w) x
      linarith [hR _ htW]⟩
    let t : ℝ := sSup S
    have htS : t ∈ S := (isClosed_Ici.inter (hW.isClosed.preimage (by fun_prop))).csSup_mem
      hSne hSbdd
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
    have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hε) <| le_csSup hSbdd
      ⟨(half_pos hε).le, hball <| by
        rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hε), hw, mul_one]; linarith⟩
    refine ⟨t, ht_pos, ⟨subset_closure htS.2, fun hti ↦ ?_⟩⟩
    obtain ⟨δ, hδ, hball'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hti)
    have hmem' : t + δ / 2 ∈ S := ⟨by linarith, hball' <| by
      rw [mem_ball, dist_eq_norm,
        show x + (t + δ / 2) • w - (x + t • w) = (δ / 2) • w by rw [add_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ), hw, mul_one]; linarith⟩
    linarith [le_csSup hSbdd hmem']
  obtain ⟨t₁, ht₁, hp₁⟩ := hex_exit v hv
  obtain ⟨t₂, ht₂, hp₂⟩ := hex_exit (-v) (by simpa using hv)
  have hden : 0 < t₁ + t₂ := add_pos ht₁ ht₂
  have hsum : t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂) = 1 := by field_simp [hden.ne']; ring
  have hcomb : (t₂ / (t₁ + t₂)) • (x + t₁ • v) + (t₁ / (t₁ + t₂)) • (x + t₂ • (-v)) = x := by
    have hcoef : t₂ / (t₁ + t₂) * t₁ = t₁ / (t₁ + t₂) * t₂ := by ring
    have hs1 : (t₂ / (t₁ + t₂)) • (t₁ • v) = (t₂ / (t₁ + t₂) * t₁) • v := smul_smul _ _ _
    have hs2 : (t₁ / (t₁ + t₂)) • (t₂ • (-v)) = -((t₁ / (t₁ + t₂) * t₂) • v) := by
      rw [smul_neg, smul_neg, smul_smul]
    calc _ = (t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂)) • x +
            ((t₂ / (t₁ + t₂) * t₁) • v - (t₁ / (t₁ + t₂) * t₂) • v) := by
          rw [smul_add, smul_add, hs1, hs2, add_smul]; abel
      _ = x := by rw [hsum, one_smul, hcoef, sub_self, add_zero]
  rw [← hcomb]
  exact hK (hfr hp₁) (hfr hp₂) (div_nonneg ht₂.le hden.le) (div_nonneg ht₁.le hden.le) hsum

/-- **Master $C^{1,1}$ subgradient criterion**: if `U` is an open subset of a real Hilbert space
and `G : V → V` is an `L`-Lipschitz subgradient selection for `φ : V → ℝ` on `U`, then `φ` has
Fréchet derivative `toDual ℝ V (G u)` at every `u ∈ U` and is `C^{1,1}` on `U`. -/
theorem isC11On_of_subgradient_lipschitzOnWith {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {U : Set V} {φ : V → ℝ} {G : V → V} {L : ℝ≥0}
    (hU : IsOpen U) (hsub : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ⟪G u₁, u₂ - u₁⟫_ℝ ≤ φ u₂ - φ u₁)
    (hLip : LipschitzOnWith L G U) :
    (∀ u ∈ U, HasFDerivAt φ (InnerProductSpace.toDual ℝ V (G u)) u) ∧ IsC11On U φ := by
  have hfd : ∀ u₁ ∈ U, HasFDerivAt φ (InnerProductSpace.toDual ℝ V (G u₁)) u₁ := by
    intro u₁ hu₁
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    filter_upwards [hU.mem_nhds hu₁, Metric.ball_mem_nhds u₁ (div_pos hc hL1)] with u₂ hu₂ hdist
    have hlo : 0 ≤ φ u₂ - φ u₁ - ⟪G u₁, u₂ - u₁⟫_ℝ := by linarith [hsub u₁ hu₁ u₂ hu₂]
    have hhi : φ u₂ - φ u₁ - ⟪G u₁, u₂ - u₁⟫_ℝ ≤ (L : ℝ) * ‖u₂ - u₁‖ ^ 2 := by
      have h1 : φ u₂ - φ u₁ ≤ ⟪G u₂, u₂ - u₁⟫_ℝ := by
        have := hsub u₂ hu₂ u₁ hu₁; rw [← neg_sub u₂ u₁, inner_neg_right] at this; linarith
      have h2 : ‖G u₂ - G u₁‖ ≤ (L : ℝ) * ‖u₂ - u₁‖ := by
        simpa only [dist_eq_norm] using hLip.dist_le_mul u₂ hu₂ u₁ hu₁
      calc
        φ u₂ - φ u₁ - ⟪G u₁, u₂ - u₁⟫_ℝ ≤ ⟪G u₂ - G u₁, u₂ - u₁⟫_ℝ := by
          rw [inner_sub_left]; linarith
        _ ≤ ‖G u₂ - G u₁‖ * ‖u₂ - u₁‖ := real_inner_le_norm _ _
        _ ≤ ((L : ℝ) * ‖u₂ - u₁‖) * ‖u₂ - u₁‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = (L : ℝ) * ‖u₂ - u₁‖ ^ 2 := by ring
    have hnorm : ‖u₂ - u₁‖ < c / ((L : ℝ) + 1) := by simpa only [mem_ball, dist_eq_norm] using hdist
    have hLmul : (L : ℝ) * ‖u₂ - u₁‖ ≤ c := by
      calc
        (L : ℝ) * ‖u₂ - u₁‖ ≤ ((L : ℝ) + 1) * (c / ((L : ℝ) + 1)) := by gcongr; linarith
        _ = c := mul_div_cancel₀ c hL1.ne'
    rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_of_nonneg hlo]
    calc
      φ u₂ - φ u₁ - ⟪G u₁, u₂ - u₁⟫_ℝ ≤ ((L : ℝ) * ‖u₂ - u₁‖) * ‖u₂ - u₁‖ := by linarith
      _ ≤ c * ‖u₂ - u₁‖ := mul_le_mul_of_nonneg_right hLmul (norm_nonneg _)
  have hfderiv_eq : ∀ u ∈ U, fderiv ℝ φ u = InnerProductSpace.toDual ℝ V (G u) :=
    fun u hu ↦ (hfd u hu).fderiv
  have hLip_fd : LipschitzOnWith L (fderiv ℝ φ) U :=
    LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ by
      rw [hfderiv_eq u₁ hu₁, hfderiv_eq u₂ hu₂, (InnerProductSpace.toDual ℝ V).isometry.dist_eq]
      exact hLip.dist_le_mul u₁ hu₁ u₂ hu₂
  have hcd : ContDiffOn ℝ 1 φ U := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1) by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨fun u hu ↦ (hfd u hu).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr hLip_fd.continuousOn⟩
  exact ⟨hfd, hU, hcd, L, hLip_fd⟩

/-- If a graph `p + u + φ u • ν` over an open set `U` admits a Lipschitz inward supporting vector
field `n` with `⟪n, ν⟫_ℝ ≥ c > 0`, then `φ` is $C^{1,1}$ on `U`. -/
theorem isC11On_graph_of_supporting_field {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ν : E} (hν : ‖ν‖ = 1) (p : E)
    {U : Set (Submodule.span ℝ {ν})ᗮ} (hU : IsOpen U) {φ : (Submodule.span ℝ {ν})ᗮ → ℝ}
    {n : E → E} {c M Ln : ℝ} (hc : 0 < c) (hLn : 0 ≤ Ln)
    (hα : ∀ u ∈ U, c ≤ ⟪n (p + (u : E) + φ u • ν), ν⟫_ℝ)
    (hM : ∀ u ∈ U, ‖n (p + (u : E) + φ u • ν)‖ ≤ M)
    (hsup : ∀ u₁ ∈ U, ∀ u₂ ∈ U, 0 ≤ ⟪n (p + (u₁ : E) + φ u₁ • ν),
      (p + (u₂ : E) + φ u₂ • ν) - (p + (u₁ : E) + φ u₁ • ν)⟫_ℝ)
    (hlip : ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖n (p + (u₁ : E) + φ u₁ • ν) - n (p + (u₂ : E) + φ u₂ • ν)‖ ≤
        Ln * ‖(p + (u₁ : E) + φ u₁ • ν) - (p + (u₂ : E) + φ u₂ • ν)‖) :
    IsC11On U φ := by
  let V := (Submodule.span ℝ {ν})ᗮ
  let q : V → E := fun u ↦ p + (u : E) + φ u • ν
  let α : V → ℝ := fun u ↦ ⟪n (q u), ν⟫_ℝ
  let vq : V → V := fun u ↦ orthProj hν (n (q u))
  let G : V → V := fun u ↦ -((α u)⁻¹ • vq u)
  have hsubG : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ⟪G u₁, u₂ - u₁⟫_ℝ ≤ φ u₂ - φ u₁ := fun u₁ hu₁ u₂ hu₂ ↦ by
    have h0 := hsup u₁ hu₁ u₂ hu₂
    rw [show q u₂ - q u₁ = ((u₂ - u₁ : V) : E) + (φ u₂ - φ u₁) • ν by
      simp only [q, AddSubgroupClass.coe_sub, sub_smul]; abel, inner_eq_inner_orthProj_add hν] at h0
    have hαpos : 0 < α u₁ := lt_of_lt_of_le hc (hα u₁ hu₁)
    change 0 ≤ ⟪vq u₁, u₂ - u₁⟫_ℝ + (φ u₂ - φ u₁) * α u₁ at h0
    rw [show ⟪G u₁, u₂ - u₁⟫_ℝ = -((α u₁)⁻¹ * ⟪vq u₁, u₂ - u₁⟫_ℝ) by
      simp only [G, inner_neg_left, inner_smul_left, conj_trivial]]
    have h1 := mul_nonneg (inv_nonneg.mpr hαpos.le) h0
    have h2 : (α u₁)⁻¹ * (⟪vq u₁, u₂ - u₁⟫_ℝ + (φ u₂ - φ u₁) * α u₁) =
        (α u₁)⁻¹ * ⟪vq u₁, u₂ - u₁⟫_ℝ + (φ u₂ - φ u₁) := by field_simp [hαpos.ne']
    linarith
  have hG_bound : ∀ u ∈ U, ‖G u‖ ≤ M / c := fun u hu ↦ by
    have hαpos : 0 < α u := lt_of_lt_of_le hc (hα u hu)
    have hvle : ‖vq u‖ ≤ M := (norm_orthProj_le hν _).trans (hM u hu)
    rw [show ‖G u‖ = (α u)⁻¹ * ‖vq u‖ by
      simp only [G, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hαpos)]]
    calc (α u)⁻¹ * ‖vq u‖ ≤ c⁻¹ * M := by gcongr; exact hα u hu
      _ = M / c := by ring
  have hφ_lip : ∀ u₁ ∈ U, ∀ u₂ ∈ U, |φ u₁ - φ u₂| ≤ (M / c) * ‖u₁ - u₂‖ := fun u₁ hu₁ u₂ hu₂ ↦ by
    have hb : ∀ x ∈ U, ∀ y ∈ U, -⟪G x, y - x⟫_ℝ ≤ (M / c) * ‖x - y‖ := fun x hx y _ ↦
      calc -⟪G x, y - x⟫_ℝ = ⟪G x, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
        _ ≤ ‖G x‖ * ‖x - y‖ := real_inner_le_norm _ _
        _ ≤ (M / c) * ‖x - y‖ := mul_le_mul_of_nonneg_right (hG_bound x hx) (norm_nonneg _)
    have hb2 := hb u₂ hu₂ u₁ hu₁; rw [norm_sub_rev] at hb2
    exact abs_le.mpr ⟨by linarith [hsubG u₂ hu₂ u₁ hu₁, hb2],
      by linarith [hsubG u₁ hu₁ u₂ hu₂, hb u₁ hu₁ u₂ hu₂]⟩
  let M' : ℝ := max M 0
  let LG : ℝ≥0 := ⟨(c⁻¹ + M' / c ^ 2) * (Ln * (1 + M' / c)), by positivity⟩
  have hG_lip : LipschitzOnWith LG G U := by
    refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hMM' : M = M' := (max_eq_left ((norm_nonneg _).trans (hM u₂ hu₂))).symm
    have hq_d : ‖q u₁ - q u₂‖ ≤ (1 + M' / c) * ‖u₁ - u₂‖ := by
      rw [show q u₁ - q u₂ = ((u₁ - u₂ : V) : E) + (φ u₁ - φ u₂) • ν by
        simp only [q, AddSubgroupClass.coe_sub, sub_smul]; abel]
      have htri := norm_add_le ((u₁ - u₂ : V) : E) ((φ u₁ - φ u₂) • ν)
      rw [norm_smul, Real.norm_eq_abs, hν, mul_one] at htri
      calc ‖((u₁ - u₂ : V) : E) + (φ u₁ - φ u₂) • ν‖ ≤ ‖u₁ - u₂‖ + |φ u₁ - φ u₂| := htri
        _ ≤ ‖u₁ - u₂‖ + (M / c) * ‖u₁ - u₂‖ := by gcongr; exact hφ_lip u₁ hu₁ u₂ hu₂
        _ = (1 + M' / c) * ‖u₁ - u₂‖ := by rw [hMM']; ring
    have hn_d : ‖n (q u₁) - n (q u₂)‖ ≤ (Ln * (1 + M' / c)) * ‖u₁ - u₂‖ :=
      (hlip u₁ hu₁ u₂ hu₂).trans <| (mul_le_mul_of_nonneg_left hq_d hLn).trans_eq (by ring)
    have hα_d : |α u₁ - α u₂| ≤ (Ln * (1 + M' / c)) * ‖u₁ - u₂‖ := by
      calc |α u₁ - α u₂| = |⟪n (q u₁) - n (q u₂), ν⟫_ℝ| := by simp only [α, inner_sub_left]
        _ ≤ ‖n (q u₁) - n (q u₂)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
        _ ≤ (Ln * (1 + M' / c)) * ‖u₁ - u₂‖ := by rw [hν, mul_one]; exact hn_d
    have hstep := norm_neg_inv_smul_sub_le (u₁ := vq u₁) hc (hα u₁ hu₁) (hα u₂ hu₂)
      ((norm_orthProj_le hν _).trans (hM u₂ hu₂))
    have hvq_d := (norm_orthProj_sub_le hν (n (q u₁)) (n (q u₂))).trans hn_d
    have hLG : (LG : ℝ) = (c⁻¹ + M' / c ^ 2) * (Ln * (1 + M' / c)) := rfl
    calc ‖G u₁ - G u₂‖ ≤ c⁻¹ * ‖vq u₁ - vq u₂‖ + (M' / c ^ 2) * |α u₁ - α u₂| := by rwa [← hMM']
      _ ≤ c⁻¹ * ((Ln * (1 + M' / c)) * ‖u₁ - u₂‖) +
            (M' / c ^ 2) * ((Ln * (1 + M' / c)) * ‖u₁ - u₂‖) := by gcongr
      _ = (LG : ℝ) * ‖u₁ - u₂‖ := by rw [hLG]; ring
  exact (isC11On_of_subgradient_lipschitzOnWith hU hsubG hG_lip).2

end BasicConvexGeometry

/-! ### 3. Oriented $C^{1,1}$ Charts and Inward Unit Normals of Convex Hypersurfaces -/

section InwardNormals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Subgradient inequality for a convex function differentiable at `u₀ ∈ U`. -/
theorem subgradient_le_of_convexOn_hasFDerivAt {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {U : Set V} {φ : V → ℝ} {u₀ g : V}
    (hφ : ConvexOn ℝ U φ) (hu₀ : u₀ ∈ U)
    (hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ V g) u₀) :
    ∀ u ∈ U, φ u₀ + ⟪g, u - u₀⟫_ℝ ≤ φ u := by
  intro u hu
  let γ : ℝ → V := fun s ↦ u₀ + s • (u - u₀)
  have hderiv : HasDerivAt (φ ∘ γ) ⟪g, u - u₀⟫_ℝ 0 := by
    have hγ : HasDerivAt γ (u - u₀) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (u - u₀)).const_add u₀
    have hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa [γ] using hfd) hγ
    rwa [InnerProductSpace.toDual_apply_apply] at hd
  have hle : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      s⁻¹ • ((φ ∘ γ) (0 + s) - (φ ∘ γ) 0) ≤ φ u - φ u₀ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hγ_eq : γ s = (1 - s) • u₀ + s • u := by
      simp only [γ, sub_smul, one_smul, smul_sub]; abel
    have hcvx := hφ.2 hu₀ hu (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
    rw [← hγ_eq] at hcvx
    simp only [Function.comp_apply, zero_add, smul_eq_mul, γ, zero_smul, add_zero] at hcvx ⊢
    rw [inv_mul_le_iff₀ hs.1]; linarith
  linarith [le_of_tendsto hderiv.tendsto_slope_zero_right hle]

omit [FiniteDimensional ℝ E] in
private lemma exists_oriented_chart {W : Set E} (hW : IsClosedConvexBody W)
    (hC11 : HasC11LocGraph (frontier W)) {p : E} (hp : p ∈ frontier W) :
    ∃ (ν : E) (_ : ‖ν‖ = 1) (a b : ℝ) (_ : 0 < a) (_ : 0 < b)
      (φ : (Submodule.span ℝ {ν})ᗮ → ℝ),
      IsC11On (ball 0 b) φ ∧ φ 0 = 0 ∧ (∀ u ∈ ball 0 b, |φ u| < a) ∧
      (∀ u : (Submodule.span ℝ {ν})ᗮ, ‖u‖ < b → ∀ t ∈ Ioo (-a) a,
        p + (u : E) + t • ν ∈ frontier W ↔ t = φ u) ∧
      (∀ u : (Submodule.span ℝ {ν})ᗮ, ‖u‖ < b → ∀ t : ℝ, φ u < t → t < a →
        p + (u : E) + t • ν ∈ interior W) ∧
      (∀ u : (Submodule.span ℝ {ν})ᗮ, ‖u‖ < b → ∀ t : ℝ, -a < t → t < φ u →
        p + (u : E) + t • ν ∉ W) := by
  rcases (hasC11LocGraph_iff.mp hC11) p hp with
    ⟨ν₀, hν₀, a, b, ha, hb, φ₀, hφ₀_c11, hφ₀0, hφ₀a, hgraph₀⟩
  let V₀ := (Submodule.span ℝ {ν₀})ᗮ
  let Spos : Set E := {z | ‖orthProj hν₀ (z - p)‖ < b ∧
    φ₀ (orthProj hν₀ (z - p)) < ⟪z - p, ν₀⟫_ℝ ∧ ⟪z - p, ν₀⟫_ℝ < a}
  let Sneg : Set E := {z | ‖orthProj hν₀ (z - p)‖ < b ∧
    -a < ⟪z - p, ν₀⟫_ℝ ∧ ⟪z - p, ν₀⟫_ℝ < φ₀ (orthProj hν₀ (z - p))}
  have hSpos_pre := isPreconnected_cylStrip hν₀ p hφ₀_c11.continuousOn continuousOn_const
    fun u hu ↦ (abs_lt.mp (hφ₀a u hu)).2
  have hSneg_pre := isPreconnected_cylStrip hν₀ p continuousOn_const hφ₀_c11.continuousOn
    fun u hu ↦ (abs_lt.mp (hφ₀a u hu)).1
  have hSpos_disj : Disjoint Spos (frontier W) := Set.disjoint_left.mpr fun z ⟨hub, h1, h2⟩ hzf ↦ by
    have hφ1 := (abs_lt.mp (hφ₀a (orthProj hν₀ (z - p)) (mem_ball_zero_iff.mpr hub))).1
    have hz_eq : p + (orthProj hν₀ (z - p) : E) + ⟪z - p, ν₀⟫_ℝ • ν₀ = z := by
      rw [add_assoc, orthProj_add_inner_smul hν₀ (z - p), add_sub_cancel]
    linarith [(hgraph₀ _ hub _ ⟨hφ1.trans h1, h2⟩).mp (hz_eq.symm ▸ hzf)]
  have hSneg_disj : Disjoint Sneg (frontier W) := Set.disjoint_left.mpr fun z ⟨hub, h1, h2⟩ hzf ↦ by
    have hφ2 := (abs_lt.mp (hφ₀a (orthProj hν₀ (z - p)) (mem_ball_zero_iff.mpr hub))).2
    have hz_eq : p + (orthProj hν₀ (z - p) : E) + ⟪z - p, ν₀⟫_ℝ • ν₀ = z := by
      rw [add_assoc, orthProj_add_inner_smul hν₀ (z - p), add_sub_cancel]
    linarith [(hgraph₀ _ hub _ ⟨h1, h2.trans hφ2⟩).mp (hz_eq.symm ▸ hzf)]
  have hpos_mem : p + (a / 2) • ν₀ ∈ Spos := by
    have hsub : p + (a / 2) • ν₀ - p = ((0 : V₀) : E) + (a / 2) • ν₀ := by simp
    exact ⟨by rw [hsub, orthProj_add_smul hν₀]; simpa using hb,
      by rw [hsub, orthProj_add_smul hν₀, inner_add_smul_unit hν₀, hφ₀0]; linarith,
      by rw [hsub, inner_add_smul_unit hν₀]; linarith⟩
  have hneg_mem : p + (-(a / 2)) • ν₀ ∈ Sneg := by
    have hsub : p + (-(a / 2)) • ν₀ - p = ((0 : V₀) : E) + (-(a / 2)) • ν₀ := by simp
    exact ⟨by rw [hsub, orthProj_add_smul hν₀]; simpa using hb,
      by rw [hsub, inner_add_smul_unit hν₀]; linarith,
      by rw [hsub, orthProj_add_smul hν₀, inner_add_smul_unit hν₀, hφ₀0]; linarith⟩
  have hnot_both_int : ¬ (Spos ⊆ interior W ∧ Sneg ⊆ interior W) := fun ⟨h1, h2⟩ ↦
    hp.2 <| (show (1 / 2 : ℝ) • (p + (a / 2) • ν₀) +
        (1 / 2 : ℝ) • (p + (-(a / 2)) • ν₀) = p by module) ▸
      hW.convex.interior (h1 hpos_mem) (h2 hneg_mem) (by norm_num) (by norm_num) (by norm_num)
  have hnot_both_compl : ¬ (Spos ⊆ Wᶜ ∧ Sneg ⊆ Wᶜ) := fun ⟨h1, h2⟩ ↦ by
    have hpcl : p ∈ closure (interior W) := by
      rw [hW.closure_interior_eq]; exact hW.isClosed.closure_eq ▸ hp.1
    obtain ⟨z, hzC, hzi⟩ := mem_closure_iff.mp hpcl (cyl hν₀ p a b) (isOpen_cyl hν₀ p a b)
      (self_mem_cyl hν₀ p ha hb)
    have hz_eq : p + (orthProj hν₀ (z - p) : E) + ⟪z - p, ν₀⟫_ℝ • ν₀ = z := by
      rw [add_assoc, orthProj_add_inner_smul hν₀ (z - p), add_sub_cancel]
    have htne : ⟪z - p, ν₀⟫_ℝ ≠ φ₀ (orthProj hν₀ (z - p)) := fun hteq ↦
      ((hz_eq ▸ (hgraph₀ _ hzC.1 _ hzC.2).mpr hteq).2) hzi
    rcases lt_or_gt_of_ne htne with hlt | hgt
    · exact h2 ⟨hzC.1, hzC.2.1, hlt⟩ (interior_subset hzi)
    · exact h1 ⟨hzC.1, hgt, hzC.2.2⟩ (interior_subset hzi)
  rcases mem_interior_or_compl_of_isPreconnected hW.isClosed hSpos_pre hSpos_disj with
    hPosInt | hPosCompl
  · rcases mem_interior_or_compl_of_isPreconnected hW.isClosed hSneg_pre hSneg_disj with
      hNegInt | hNegCompl
    · exact (hnot_both_int ⟨hPosInt, hNegInt⟩).elim
    · refine ⟨ν₀, hν₀, a, b, ha, hb, φ₀, hφ₀_c11, hφ₀0, hφ₀a, hgraph₀,
        fun u hu t ht1 ht2 ↦ hPosInt ?_, fun u hu t ht1 ht2 ↦ hNegCompl ?_⟩
      · have hsub : p + (u : E) + t • ν₀ - p = (u : E) + t • ν₀ := by simp [add_assoc]
        exact ⟨by rw [hsub, orthProj_add_smul hν₀]; exact hu,
          by rw [hsub, orthProj_add_smul hν₀, inner_add_smul_unit hν₀]; exact ht1,
          by rw [hsub, inner_add_smul_unit hν₀]; exact ht2⟩
      · have hsub : p + (u : E) + t • ν₀ - p = (u : E) + t • ν₀ := by simp [add_assoc]
        exact ⟨by rw [hsub, orthProj_add_smul hν₀]; exact hu,
          by rw [hsub, inner_add_smul_unit hν₀]; exact ht1,
          by rw [hsub, orthProj_add_smul hν₀, inner_add_smul_unit hν₀]; exact ht2⟩
  · rcases mem_interior_or_compl_of_isPreconnected hW.isClosed hSneg_pre hSneg_disj with
      hNegInt | hNegCompl
    · have hν_neg : ‖-ν₀‖ = 1 := by simpa using hν₀
      have hspan_eq : (Submodule.span ℝ {-ν₀})ᗮ = (Submodule.span ℝ {ν₀})ᗮ := by
        congr 1; refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro x hx; rw [mem_singleton_iff.mp hx]
          exact Submodule.neg_mem _ (Submodule.subset_span (mem_singleton ν₀))
        · rintro x hx; rw [mem_singleton_iff.mp hx]
          have h := Submodule.neg_mem (Submodule.span ℝ {-ν₀})
            (Submodule.subset_span (mem_singleton (-ν₀)))
          rwa [neg_neg] at h
      let e : (Submodule.span ℝ {-ν₀})ᗮ ≃ₗᵢ[ℝ] (Submodule.span ℝ {ν₀})ᗮ :=
        { toFun := fun u ↦ ⟨u.1, by simpa [hspan_eq] using u.2⟩,
          invFun := fun u ↦ ⟨u.1, by simpa [← hspan_eq] using u.2⟩,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, norm_map' := fun _ ↦ rfl }
      have he_coe : ∀ u : (Submodule.span ℝ {-ν₀})ᗮ, ((e u : V₀) : E) = (u : E) := fun _ ↦ rfl
      let φ : (Submodule.span ℝ {-ν₀})ᗮ → ℝ := fun u ↦ -φ₀ (e u)
      have he_ball : MapsTo e (ball 0 b) (ball 0 b) := fun u hu ↦ by
        simpa only [mem_ball_zero_iff, e.norm_map] using hu
      let eCLM := e.toLinearIsometry.toContinuousLinearMap
      have hφ_fd : ∀ u ∈ ball 0 b, fderiv ℝ φ u = -((fderiv ℝ φ₀ (e u)).comp eCLM) := fun u hu ↦
        ((hφ₀_c11.differentiableAt (he_ball hu)).hasFDerivAt.comp u eCLM.hasFDerivAt).neg.fderiv
      obtain ⟨L₀, hL₀⟩ := hφ₀_c11.exists_lipschitzOnWith
      have hφ_c11 : IsC11On (ball 0 b) φ := by
        refine ⟨isOpen_ball, (hφ₀_c11.contDiffOn.comp eCLM.contDiff.contDiffOn he_ball).neg, L₀,
          LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
        rw [hφ_fd u₁ hu₁, hφ_fd u₂ hu₂, dist_neg_neg, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
        have he_norm : ‖eCLM‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [eCLM]
        calc ‖(fderiv ℝ φ₀ (e u₁) - fderiv ℝ φ₀ (e u₂)).comp eCLM‖
            ≤ ‖fderiv ℝ φ₀ (e u₁) - fderiv ℝ φ₀ (e u₂)‖ * ‖eCLM‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ φ₀ (e u₁) - fderiv ℝ φ₀ (e u₂)‖ :=
              mul_le_of_le_one_right (norm_nonneg _) he_norm
          _ ≤ (L₀ : ℝ) * ‖e u₁ - e u₂‖ := by
              simpa only [dist_eq_norm] using
                hL₀.dist_le_mul (e u₁) (he_ball hu₁) (e u₂) (he_ball hu₂)
          _ = (L₀ : ℝ) * dist u₁ u₂ := by rw [← dist_eq_norm, e.isometry.dist_eq]
      refine ⟨-ν₀, hν_neg, a, b, ha, hb, φ, hφ_c11, by simp [φ, e, hφ₀0],
        fun u hu ↦ by simpa [φ] using hφ₀a (e u) (he_ball hu),
        fun u hu t ht ↦ ?_, fun u hu t ht1 ht2 ↦ hNegInt ?_, fun u hu t ht1 ht2 ↦ hPosCompl ?_⟩
      · have heq : p + (u : E) + t • (-ν₀) = p + ((e u : V₀) : E) + (-t) • ν₀ := by
          rw [he_coe, smul_neg, neg_smul]
        rw [heq, hgraph₀ (e u) (by simpa [e] using hu) (-t)
          ⟨by linarith [ht.2], by linarith [ht.1]⟩]
        dsimp only [φ]; constructor <;> intro h <;> linarith
      · have hsub : p + (u : E) + t • (-ν₀) - p = ((e u : V₀) : E) + (-t) • ν₀ := by
          rw [he_coe, smul_neg, neg_smul, add_assoc, add_sub_cancel_left]
        exact ⟨by rw [hsub, orthProj_add_smul hν₀]; simpa [e] using hu,
          by rw [hsub, inner_add_smul_unit hν₀]; linarith, by
          rw [hsub, orthProj_add_smul hν₀, inner_add_smul_unit hν₀]
          dsimp only [φ] at ht1; linarith⟩
      · have hsub : p + (u : E) + t • (-ν₀) - p = ((e u : V₀) : E) + (-t) • ν₀ := by
          rw [he_coe, smul_neg, neg_smul, add_assoc, add_sub_cancel_left]
        exact ⟨by rw [hsub, orthProj_add_smul hν₀]; simpa [e] using hu, by
          rw [hsub, orthProj_add_smul hν₀, inner_add_smul_unit hν₀]
          dsimp only [φ] at ht2; linarith,
          by rw [hsub, inner_add_smul_unit hν₀]; linarith⟩
    · exact (hnot_both_compl ⟨hPosCompl, hNegCompl⟩).elim

/-- Oriented local $C^{1,1}$ chart around a boundary point `p ∈ frontier W` of a closed convex
body, yielding unique inward normal, local Lipschitzness of the inward unit normal, and an
interior ray along the inward normal. -/
theorem exists_oriented_chart_props {W : Set E} (hW : IsClosedConvexBody W)
    (hC11 : HasC11LocGraph (frontier W)) {p : E} (hp : p ∈ frontier W) :
    (interior W).HasUniqueInwardNormal p ∧
    (∃ (U : Set E) (L : ℝ≥0), IsOpen U ∧ p ∈ U ∧
      LipschitzOnWith L (interior W).inwardUnitNormal (frontier W ∩ U)) ∧
    (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p + t • (interior W).inwardUnitNormal p ∈ interior W) := by
  rcases exists_oriented_chart hW hC11 hp with
    ⟨ν, hν, a, b, ha, hb, φ, hφ_c11, hφ0, hφa, hgraph, hpos_int, hneg_nW⟩
  let V := (Submodule.span ℝ {ν})ᗮ
  have hφ_conv : ConvexOn ℝ (ball (0 : V) b) φ := by
    refine ⟨convex_ball 0 b, fun u₁ hu₁ u₂ hu₂ c₁ c₂ hc₁ hc₂ hc12 ↦ ?_⟩
    have h1 := abs_lt.mp (hφa u₁ hu₁); have h2 := abs_lt.mp (hφa u₂ hu₂)
    let δ : ℝ := min (a - φ u₁) (a - φ u₂)
    have hδ : 0 < δ := lt_min (sub_pos.mpr h1.2) (sub_pos.mpr h2.2)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let η : ℝ := min ε (δ / 2)
    have hη : 0 < η := lt_min hε (half_pos hδ)
    have hz₁ := hpos_int u₁ (mem_ball_zero_iff.mp hu₁) (φ u₁ + η) (by linarith)
      (by linarith [min_le_right ε (δ / 2), min_le_left (a - φ u₁) (a - φ u₂)])
    have hz₂ := hpos_int u₂ (mem_ball_zero_iff.mp hu₂) (φ u₂ + η) (by linarith)
      (by linarith [min_le_right ε (δ / 2), min_le_right (a - φ u₁) (a - φ u₂)])
    let u : V := c₁ • u₁ + c₂ • u₂; let t : ℝ := c₁ * φ u₁ + c₂ * φ u₂ + η
    have hz_eq : c₁ • (p + (u₁ : E) + (φ u₁ + η) • ν) +
        c₂ • (p + (u₂ : E) + (φ u₂ + η) • ν) = p + (u : E) + t • ν := by
      have hp_comb : c₁ • p + c₂ • p = p := by rw [← add_smul, hc12, one_smul]
      have ht_eq : c₁ * (φ u₁ + η) + c₂ * (φ u₂ + η) = t := by dsimp only [t]; nlinarith
      simp only [u, Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add, smul_smul]
      rw [← ht_eq, add_smul]
      calc _ = (c₁ • p + c₂ • p) + (c₁ • (u₁ : E) + c₂ • (u₂ : E)) +
            ((c₁ * (φ u₁ + η)) • ν + (c₂ * (φ u₂ + η)) • ν) := by abel
        _ = _ := by rw [hp_comb]
    have hz_int := hz_eq ▸ hW.convex.interior hz₁ hz₂ hc₁ hc₂ hc12
    have hle : φ u ≤ t := by
      by_contra hlt; push Not at hlt
      exact hneg_nW u (mem_ball_zero_iff.mp ((convex_ball (0 : V) b) hu₁ hu₂ hc₁ hc₂ hc12)) t
        (by nlinarith [h1.1, h2.1]) hlt (interior_subset hz_int)
    simp only [smul_eq_mul]; linarith [min_le_left ε (δ / 2)]
  let nForm : V → E := fun u ↦
    (Real.sqrt (1 + ‖(gradient φ u : V)‖ ^ 2))⁻¹ • (ν - ((gradient φ u : V) : E))
  have hnorm_vec : ∀ g : V, ‖ν - (g : E)‖ = Real.sqrt (1 + ‖g‖ ^ 2) := fun g ↦ by
    have h1 := norm_sq_add_smul_unit hν (-g) 1
    simp only [Submodule.coe_neg, one_smul, norm_neg, one_pow] at h1
    rw [← Real.sqrt_sq (norm_nonneg _), show ν - (g : E) = -(g : E) + ν by abel, h1, add_comm]
  have hnForm_norm : ∀ u : V, ‖nForm u‖ = 1 := fun u ↦ by
    have hpos : 0 < 1 + ‖(gradient φ u : V)‖ ^ 2 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos)),
      hnorm_vec (gradient φ u : V), inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
  let C : Set E := cyl hν p a b
  have huniq_chart : ∀ u₀ ∈ ball (0 : V) b,
      (interior W).HasUniqueInwardNormal (p + (u₀ : E) + φ u₀ • ν) ∧
      (interior W).inwardUnitNormal (p + (u₀ : E) + φ u₀ • ν) = nForm u₀ := fun u₀ hu₀ ↦ by
    let q : E := p + (u₀ : E) + φ u₀ • ν
    let g : V := gradient φ u₀
    have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ V g) u₀ :=
      (hφ_c11.differentiableAt hu₀).hasGradientAt
    have hsubg := subgradient_le_of_convexOn_hasFDerivAt hφ_conv hu₀ hfd
    have hq_fr : q ∈ frontier W :=
      (hgraph u₀ (mem_ball_zero_iff.mp hu₀) (φ u₀) (abs_lt.mp (hφa u₀ hu₀))).mpr rfl
    have hqC : q ∈ C := by
      have hsub : q - p = (u₀ : E) + φ u₀ • ν := by simp [q, add_assoc]
      exact ⟨by rw [hsub, orthProj_add_smul hν]; exact mem_ball_zero_iff.mp hu₀,
        by rw [hsub, inner_add_smul_unit hν]; exact (abs_lt.mp (hφa u₀ hu₀)).1,
        by rw [hsub, inner_add_smul_unit hν]; exact (abs_lt.mp (hφa u₀ hu₀)).2⟩
    have hsup : (interior W).IsInwardSupportingNormal q (nForm u₀) := by
      refine ⟨hnForm_norm u₀, fun z hz ↦ ?_⟩
      have hcont : Continuous (fun s : ℝ ↦ (1 - s) • q + s • z) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      obtain ⟨r, hr, hrC⟩ :=
        Metric.isOpen_iff.mp ((isOpen_cyl hν p a b).preimage hcont) 0 (by simpa using hqC)
      let s : ℝ := min (1 / 2) (r / 2)
      have hs0 : 0 < s := lt_min (by norm_num) (half_pos hr)
      have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let w : E := (1 - s) • q + s • z
      have hwC : w ∈ C := hrC <| by
        rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hs0.le]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hw_int : w ∈ interior W :=
        hW.convex.openSegment_interior_closure_subset_interior hz
          (subset_closure (hW.isClosed.closure_eq ▸ hq_fr.1))
          ⟨s, 1 - s, hs0, sub_pos.mpr hs1, by ring, by rw [add_comm]⟩
      let u : V := orthProj hν (w - p); let t : ℝ := ⟪w - p, ν⟫_ℝ
      have hw_eq : p + (u : E) + t • ν = w := by
        rw [add_assoc, orthProj_add_inner_smul hν (w - p), add_sub_cancel]
      have hφ_lt : φ u < t := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with ht_eq | hlt
        · exact ((hw_eq ▸ (hgraph u hwC.1 t hwC.2).mpr ht_eq).2) hw_int
        · exact hneg_nW u hwC.1 t hwC.2.1 hlt (interior_subset (hw_eq ▸ hw_int))
      have hpos_v : 0 < ⟪ν - (g : E), w - q⟫_ℝ := by
        rw [show w - q = ((u - u₀ : V) : E) + (t - φ u₀) • ν by
            rw [← hw_eq, sub_smul, AddSubgroupClass.coe_sub]; dsimp only [q]; abel,
          inner_sub_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_comm ((u - u₀ : V) : E) ν, inner_coe_orth, real_inner_self_eq_norm_sq, hν,
          inner_coe_orth]
        have := hsubg u (mem_ball_zero_iff.mpr hwC.1)
        change 0 < 0 + (t - φ u₀) * 1 ^ 2 - (⟪g, u - u₀⟫_ℝ + (t - φ u₀) * 0); linarith
      rw [show w - q = s • (z - q) by simp only [w, sub_smul, one_smul, smul_sub]; abel,
        inner_smul_right] at hpos_v
      simpa only [nForm, g, inner_smul_left, conj_trivial] using mul_pos
        (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (pos_of_mul_pos_right hpos_v hs0.le)
    have huniq : (interior W).HasUniqueInwardNormal q := by
      refine ⟨nForm u₀, hsup, fun n hn ↦ ?_⟩
      let α : ℝ := ⟪n, ν⟫_ℝ; let v : V := orthProj hν n
      have hα_pos : 0 < α := by
        have hφu := (abs_lt.mp (hφa u₀ hu₀)).2
        let δ : ℝ := (a - φ u₀) / 2
        have hmem : q + δ • ν ∈ interior W := by
          rw [show q + δ • ν = p + (u₀ : E) + (φ u₀ + δ) • ν by simp [q, add_smul, add_assoc]]
          exact hpos_int u₀ (mem_ball_zero_iff.mp hu₀) (φ u₀ + δ) (by dsimp [δ]; linarith)
            (by dsimp [δ]; linarith)
        have hpos := hn.2 (q + δ • ν) hmem
        rw [add_sub_cancel_left, inner_smul_right] at hpos
        exact pos_of_mul_pos_right hpos (half_pos (sub_pos.mpr hφu)).le
      have hsub_n : ∀ u ∈ ball (0 : V) b, φ u₀ + ⟪-(α⁻¹ • v), u - u₀⟫_ℝ ≤ φ u := fun u hu ↦ by
        have hle := ((isInwardSupportingNormal_interior_iff hW).mp hn).2 (p + (u : E) + φ u • ν)
          (hW.isClosed.closure_eq ▸
            ((hgraph u (mem_ball_zero_iff.mp hu) (φ u) (abs_lt.mp (hφa u hu))).mpr rfl).1)
        rw [show p + (u : E) + φ u • ν - q = ((u - u₀ : V) : E) + (φ u - φ u₀) • ν by
            simp only [q, AddSubgroupClass.coe_sub, sub_smul]; abel,
          inner_eq_inner_orthProj_add hν] at hle
        change 0 ≤ ⟪v, u - u₀⟫_ℝ + (φ u - φ u₀) * α at hle
        rw [inner_neg_left, inner_smul_left, conj_trivial]
        have h1 := mul_nonneg (inv_nonneg.mpr hα_pos.le) hle
        have h2 : α⁻¹ * (⟪v, u - u₀⟫_ℝ + (φ u - φ u₀) * α) =
            α⁻¹ * ⟪v, u - u₀⟫_ℝ + (φ u - φ u₀) := by field_simp [hα_pos.ne']
        linarith
      have hv_eq : -(α⁻¹ • v) = g := by
        refine ext_inner_right ℝ fun w ↦ ?_
        have hdir : ∀ z : V, ⟪-(α⁻¹ • v), z⟫_ℝ ≤ ⟪g, z⟫_ℝ := fun z ↦ by
          let γ : ℝ → V := fun s ↦ u₀ + s • z
          have hderiv : HasDerivAt (φ ∘ γ) ⟪g, z⟫_ℝ 0 := by
            have hγ : HasDerivAt γ z 0 := by
              simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add u₀
            have hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa [γ] using hfd) hγ
            rwa [InnerProductSpace.toDual_apply_apply] at hd
          have hmem : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), γ s ∈ ball (0 : V) b :=
            (show ContinuousAt γ 0 by fun_prop) (isOpen_ball.mem_nhds (by simpa [γ] using hu₀))
          refine ge_of_tendsto hderiv.tendsto_slope_zero_right ?_
          filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs hs0
          have h1 := hsub_n (γ s) hs
          simp only [γ, add_sub_cancel_left, inner_smul_right, Function.comp_apply, zero_add,
            zero_smul, add_zero, smul_eq_mul] at h1 ⊢
          rw [le_inv_mul_iff₀ hs0]; linarith
        have h2 := hdir (-w); rw [inner_neg_right, inner_neg_right] at h2; linarith [hdir w]
      have hn_eq : n = α • (ν - (g : E)) := by
        have hv_sol : v = -(α • g) := by
          have h1 := congrArg (fun x : V ↦ -(α • x)) hv_eq
          rw [smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul] at h1
          exact h1
        calc n = (v : E) + α • ν := (orthProj_add_inner_smul hν n).symm
          _ = (-(α • g) : V) + α • ν := by rw [hv_sol]
          _ = -(α • (g : E)) + α • ν := rfl
          _ = α • (ν - (g : E)) := by rw [smul_sub]; abel
      have hα_val : α = (Real.sqrt (1 + ‖g‖ ^ 2))⁻¹ := by
        have h1 : 1 = α * Real.sqrt (1 + ‖g‖ ^ 2) := calc
          1 = ‖n‖ := hn.1.symm
          _ = α * Real.sqrt (1 + ‖g‖ ^ 2) := by
              rw [hn_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, hnorm_vec g]
        exact eq_inv_of_mul_eq_one_left h1.symm
      rw [hn_eq, hα_val]
    exact ⟨huniq, Set.inwardUnitNormal_eq_of_isInwardSupportingNormal huniq hsup⟩
  obtain ⟨Lφ, hLφ⟩ := hφ_c11.exists_lipschitzOnWith
  have hLip_n : LipschitzOnWith (2 * Lφ) (interior W).inwardUnitNormal (frontier W ∩ C) := by
    refine LipschitzOnWith.of_dist_le_mul fun q₁ ⟨hq₁F, hq₁C⟩ q₂ ⟨hq₂F, hq₂C⟩ ↦ ?_
    let u₁ : V := orthProj hν (q₁ - p); let u₂ : V := orthProj hν (q₂ - p)
    have hq_eq : ∀ {q : E}, q ∈ frontier W → q ∈ C →
        (interior W).inwardUnitNormal q = nForm (orthProj hν (q - p)) := fun {q} hqF hqC ↦ by
      have hde : p + (orthProj hν (q - p) : E) + ⟪q - p, ν⟫_ℝ • ν = q := by
        rw [add_assoc, orthProj_add_inner_smul hν (q - p), add_sub_cancel]
      have ht := (hgraph _ hqC.1 _ hqC.2).mp (hde.symm ▸ hqF)
      have hq' : p + (orthProj hν (q - p) : E) + φ (orthProj hν (q - p)) • ν = q := ht ▸ hde
      calc (interior W).inwardUnitNormal q
          = (interior W).inwardUnitNormal
              (p + (orthProj hν (q - p) : E) + φ (orthProj hν (q - p)) • ν) := by rw [hq']
        _ = nForm (orthProj hν (q - p)) := (huniq_chart _ (mem_ball_zero_iff.mpr hqC.1)).2
    rw [hq_eq hq₁F hq₁C, hq_eq hq₂F hq₂C, dist_eq_norm]
    let g₁ : V := gradient φ u₁; let g₂ : V := gradient φ u₂
    let a₁ : E := ν - (g₁ : E); let a₂ : E := ν - (g₂ : E)
    have ha₁ := hnorm_vec g₁; have ha₂ := hnorm_vec g₂
    have h1a₁ : 1 ≤ ‖a₁‖ := ha₁ ▸ Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖g₁‖])
    have h1a₂ : 1 ≤ ‖a₂‖ := ha₂ ▸ Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖g₂‖])
    have hnorm_a : ‖a₁ - a₂‖ = ‖g₁ - g₂‖ := by
      rw [show a₁ - a₂ = -((g₁ - g₂ : V) : E) by simp only [a₁, a₂, AddSubgroupClass.coe_sub]; abel,
        norm_neg]; rfl
    have hgrad_d : ‖g₁ - g₂‖ ≤ (Lφ : ℝ) * ‖u₁ - u₂‖ := by
      rw [← dist_eq_norm, ← (InnerProductSpace.toDual ℝ V).isometry.dist_eq,
        show InnerProductSpace.toDual ℝ V g₁ = fderiv ℝ φ u₁ from toDual_gradient,
        show InnerProductSpace.toDual ℝ V g₂ = fderiv ℝ φ u₂ from toDual_gradient]
      simpa only [dist_eq_norm] using
        hLφ.dist_le_mul u₁ (mem_ball_zero_iff.mpr hq₁C.1) u₂ (mem_ball_zero_iff.mpr hq₂C.1)
    have hu_d : ‖u₁ - u₂‖ ≤ ‖q₁ - q₂‖ := by
      simpa only [u₁, u₂, sub_sub_sub_cancel_right] using norm_orthProj_sub_le hν (q₁ - p) (q₂ - p)
    calc ‖nForm u₁ - nForm u₂‖
        = ‖‖a₁‖⁻¹ • a₁ - ‖a₂‖⁻¹ • a₂‖ := by simp only [nForm, a₁, a₂, g₁, g₂, ha₁, ha₂]
      _ ≤ (2 / 1) * ‖a₁ - a₂‖ := norm_inv_norm_smul_sub_le zero_lt_one h1a₁ h1a₂
      _ = 2 * ‖g₁ - g₂‖ := by rw [div_one, hnorm_a]
      _ ≤ 2 * ((Lφ : ℝ) * ‖q₁ - q₂‖) := by gcongr; exact hgrad_d.trans (by gcongr)
      _ = ((2 * Lφ : ℝ≥0) : ℝ) * dist q₁ q₂ := by rw [dist_eq_norm]; push_cast; ring
  have hp_uniq := huniq_chart 0 (mem_ball_self hb)
  rw [show p + ((0 : V) : E) + φ 0 • ν = p by simp [hφ0]] at hp_uniq
  have hray : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p + t • (interior W).inwardUnitNormal p ∈ interior W := by
    rw [hp_uniq.2]
    let g : V := gradient φ 0; let c₀ : ℝ := (Real.sqrt (1 + ‖g‖ ^ 2))⁻¹
    have hc₀ : 0 < c₀ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    let ψ : ℝ → ℝ := fun t ↦ t * c₀ - φ (-(t * c₀) • g)
    have hψ_deriv : HasDerivAt ψ (c₀ * (1 + ‖g‖ ^ 2)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * c₀) c₀ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const c₀
      have h2 : HasDerivAt (fun t : ℝ ↦ -(t * c₀) • g) (-(c₀ • g)) 0 := by
        simpa [neg_smul] using h1.neg.smul_const g
      have h3 : HasDerivAt (fun t : ℝ ↦ φ (-(t * c₀) • g)) (-(c₀ * ‖g‖ ^ 2)) 0 := by
        have hfd0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ V g) (-(0 * c₀) • g) := by
          have h0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ V g) 0 :=
            (hφ_c11.differentiableAt (mem_ball_self hb)).hasGradientAt
          simpa using h0
        have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd0 h2
        rw [show InnerProductSpace.toDual ℝ V g (-(c₀ • g)) = -(c₀ * ‖g‖ ^ 2) by
          rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, inner_smul_right,
            real_inner_self_eq_norm_sq]] at hcomp
        exact hcomp
      convert h1.sub h3 using 1; ring
    have hψ_pos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < ψ t := by
      filter_upwards [hψ_deriv.tendsto_slope_zero_right.eventually (Ioi_mem_nhds (by positivity)),
        self_mem_nhdsWithin] with t ht ht0
      simp only [zero_add, show ψ 0 = 0 by simp [ψ, hφ0], sub_zero, smul_eq_mul] at ht
      exact pos_of_mul_pos_right ht (inv_nonneg.mpr ht0.le)
    have hnorm_lt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖-(t * c₀) • g‖ < b := nhdsWithin_le_nhds <|
      (show ContinuousAt (fun t : ℝ ↦ ‖-(t * c₀) • g‖) 0 by fun_prop)
        (Iio_mem_nhds (by simpa using hb))
    have htc_lt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t * c₀ < a := nhdsWithin_le_nhds <|
      (show ContinuousAt (fun t : ℝ ↦ t * c₀) 0 by fun_prop) (Iio_mem_nhds (by simpa using ha))
    filter_upwards [hψ_pos, hnorm_lt, htc_lt] with t hψt hnt hta
    have heq : p + t • nForm 0 = p + ((-(t * c₀) • g : V) : E) + (t * c₀) • ν := by
      change p + t • (c₀ • (ν - (g : E))) = p + (-(t * c₀)) • (g : E) + (t * c₀) • ν
      rw [smul_smul, smul_sub, neg_smul]; abel
    rw [heq]; exact hpos_int (-(t * c₀) • g) hnt (t * c₀) (by dsimp only [ψ] at hψt; linarith) hta
  exact ⟨hp_uniq.1, ⟨C, 2 * Lφ, isOpen_cyl hν p a b, self_mem_cyl hν p ha hb, hLip_n⟩, hray⟩

/-- Every boundary point of a closed convex body with locally $C^{1,1}$ boundary admits a unique
inward supporting unit normal. -/
theorem hasUniqueInwardNormal_of_hasC11LocGraph {W : Set E} (hW : IsClosedConvexBody W)
    (hC11 : HasC11LocGraph (frontier W)) {p : E} (hp : p ∈ frontier W) :
    (interior W).HasUniqueInwardNormal p :=
  (exists_oriented_chart_props hW hC11 hp).1

/-- The inward unit normal map `(interior W).inwardUnitNormal` of a closed convex body with locally
$C^{1,1}$ boundary is locally Lipschitz on `frontier W`. -/
theorem locallyLipschitzOn_inwardUnitNormal_of_hasC11LocGraph {W : Set E}
    (hW : IsClosedConvexBody W) (hC11 : HasC11LocGraph (frontier W)) :
    LocallyLipschitzOn (frontier W) (interior W).inwardUnitNormal := by
  intro p hp
  rcases (exists_oriented_chart_props hW hC11 hp).2.1 with ⟨U, L, hU_open, hpU, hLip⟩
  refine ⟨L, frontier W ∩ U, ?_, hLip⟩
  rw [nhdsWithin]
  exact Filter.inter_mem (Filter.mem_inf_of_right (mem_principal_self _))
    (Filter.mem_inf_of_left (hU_open.mem_nhds hpU))

/-- For a compact convex body with locally $C^{1,1}$ boundary, the inward unit normal map is
globally Lipschitz on `frontier W`. -/
theorem exists_lipschitzOnWith_inwardUnitNormal_of_hasC11LocGraph {W : Set E} (hW : IsConvexBody W)
    (hC11 : HasC11LocGraph (frontier W)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (interior W).inwardUnitNormal (frontier W) := by
  have hWcl : IsClosedConvexBody W := IsConvexBody.isClosedConvexBody hW
  have hloc := locallyLipschitzOn_inwardUnitNormal_of_hasC11LocGraph hWcl hC11
  have hcomp : IsCompact (frontier W) :=
    hW.isCompact.of_isClosed_subset isClosed_frontier
      (by rw [hWcl.frontier_eq_diff_interior]; exact Set.sdiff_subset)
  exact hloc.exists_lipschitzOnWith_of_compact hcomp

end InwardNormals

/-! ### 4. Lemma `\label{T3}`: Rolling-Ball Characterization of $C^{1,1}$ Convex Boundaries -/

section LemmaT3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If a compact convex body `W` equals its rolling-ball union `ballUnionBody W r` for some
`r > 0`, then `frontier W` has locally $C^{1,1}$ graph representation. -/
theorem hasC11LocGraph_frontier_of_ballUnionBody_eq {W : Set E}
    (hW : IsConvexBody W) {r : ℝ} (hr : 0 < r) (hWeq : W = ballUnionBody W r) :
    HasC11LocGraph (frontier W) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · obtain ⟨x₀, hx₀⟩ := hW.nonempty_interior
    have hint : interior W = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ hsub.elim x x₀ ▸ hx₀
    have hWuniv : W = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ interior_subset (hint ▸ Set.mem_univ x)
    intro p hp
    exfalso
    rw [hWuniv, frontier_univ] at hp
    exact hp
  · have hWcl : IsClosedConvexBody W := IsConvexBody.isClosedConvexBody hW
    have hfr : (frontier W).Nonempty := IsConvexBody.frontier_nonempty hW
    let Wr : Set E := innerParallelBody W r
    have hWr_cl : IsClosed Wr := isClosed_innerParallelBody hW.isClosed r
    have hWr_cvx : Convex ℝ Wr := convex_innerParallelBody_aux hWcl hfr hr
    have hWr_ne : Wr.Nonempty := by
      obtain ⟨p, hp⟩ := IsConvexBody.frontier_nonempty hW
      rcases mem_ballUnionBody_iff.mp (hWeq ▸ (hWcl.frontier_eq_diff_interior ▸ hp).1) with
        ⟨c, hsub, _⟩
      exact ⟨c, (mem_innerParallelBody_iff_closedBall_subset hWcl hfr hr).mpr hsub⟩
    have hproj_dist : ∀ p ∈ frontier W, ‖Optimization.metricProj Wr p - p‖ = r := fun p hp ↦ by
      rcases mem_ballUnionBody_iff.mp (hWeq ▸ (hWcl.frontier_eq_diff_interior ▸ hp).1) with
        ⟨c₀, hc₀sub, hpc₀⟩
      have hinf_le : Metric.infDist p Wr ≤ r := (Metric.infDist_le_dist_of_mem
        ((mem_innerParallelBody_iff_closedBall_subset hWcl hfr hr).mpr hc₀sub)).trans
        (mem_closedBall.mp hpc₀)
      have hle_inf : r ≤ Metric.infDist p Wr := (Metric.le_infDist hWr_ne).mpr fun x hx ↦
        (mem_innerParallelBody_iff.mp hx).2.trans
          (by simpa only [dist_comm] using Metric.infDist_le_dist_of_mem hp)
      have hdist := (dist_metricProj_eq_infDist hWr_ne hWr_cl hWr_cvx p).trans
        (le_antisymm hinf_le hle_inf)
      rwa [dist_comm, dist_eq_norm] at hdist
    let νMap : E → E := fun p ↦ r⁻¹ • (Optimization.metricProj Wr p - p)
    have hνMap_norm : ∀ p ∈ frontier W, ‖νMap p‖ = 1 := fun p hp ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hproj_dist p hp,
        inv_mul_cancel₀ hr.ne']
    have hνMap_ball : ∀ p ∈ frontier W, closedBall (p + r • νMap p) r ⊆ W := fun p hp ↦ by
      rw [show p + r • νMap p = Optimization.metricProj Wr p by
        simp only [νMap, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]]
      exact (mem_innerParallelBody_iff_closedBall_subset hWcl hfr hr).mp
        (Optimization.metricProj_mem hWr_ne hWr_cl hWr_cvx p)
    have hνMap_sup : ∀ p ∈ frontier W, ∀ z ∈ W, 0 ≤ ⟪νMap p, z - p⟫_ℝ := fun p hp z hz ↦ by
      by_contra hlt; push Not at hlt
      let v : E := z - p; let c : E := p + r • νMap p
      let s : ℝ := (-r * ⟪νMap p, v⟫_ℝ) / (‖v‖ ^ 2 + 1)
      have hs : 0 < s := div_pos (by nlinarith) (by positivity)
      let y : E := p - s • v
      have hy_int : y ∈ interior W :=
        interior_maximal (ball_subset_closedBall.trans (hνMap_ball p hp)) isOpen_ball <| by
          rw [mem_ball, dist_eq_norm, show y - c = -(r • νMap p + s • v) by simp only [y, c]; abel,
            norm_neg]
          have h1 : ‖r • νMap p‖ = r := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hνMap_norm p hp, mul_one]
          have h2 : ‖s • v‖ = s * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
          have h3 : ⟪r • νMap p, s • v⟫_ℝ = r * s * ⟪νMap p, v⟫_ℝ := by
            rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
          have hsq : ‖r • νMap p + s • v‖ ^ 2 < r ^ 2 := by
            rw [norm_add_sq_real, h1, h2, h3]
            have hs_mul : s * (‖v‖ ^ 2 + 1) = -r * ⟪νMap p, v⟫_ℝ :=
              div_mul_cancel₀ _ (by positivity)
            nlinarith [show s ^ 2 * ‖v‖ ^ 2 < s * (s * (‖v‖ ^ 2 + 1)) by nlinarith]
          nlinarith [norm_nonneg (r • νMap p + s • v)]
      have hden : (1 + s) ≠ 0 := by linarith
      have hp_comb : (1 / (1 + s)) • y + (s / (1 + s)) • z = p := by
        have h1 : 1 / (1 + s) + 1 / (1 + s) * s = 1 := by field_simp [hden]
        have h2 : s / (1 + s) - 1 / (1 + s) * s = 0 := by ring
        calc (1 / (1 + s)) • y + (s / (1 + s)) • z
            = (1 / (1 + s) + 1 / (1 + s) * s) • p + (s / (1 + s) - 1 / (1 + s) * s) • z := by
              simp only [y, v, smul_sub, smul_smul, add_smul, sub_smul]; abel
          _ = p := by rw [h1, h2, one_smul, zero_smul, add_zero]
      exact hp.2 <| hW.convex.openSegment_interior_closure_subset_interior hy_int
        (subset_closure hz)
        ⟨1 / (1 + s), s / (1 + s), by positivity, by positivity, by field_simp [hden], hp_comb⟩
    have hνMap_lip : ∀ x y : E, ‖νMap x - νMap y‖ ≤ (2 / r) * ‖x - y‖ := fun x y ↦ by
      rw [show νMap x - νMap y =
          r⁻¹ • ((Optimization.metricProj Wr x - Optimization.metricProj Wr y) - (x - y)) by
        simp only [νMap, smul_sub]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      calc r⁻¹ * ‖(Optimization.metricProj Wr x - Optimization.metricProj Wr y) - (x - y)‖
          ≤ r⁻¹ * (‖Optimization.metricProj Wr x - Optimization.metricProj Wr y‖ + ‖x - y‖) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ r⁻¹ * (‖x - y‖ + ‖x - y‖) := by
            gcongr; exact norm_metricProj_sub_le Wr x y
        _ = (2 / r) * ‖x - y‖ := by ring
    rw [hasC11LocGraph_iff]; intro p₀ hp₀
    let ν₀ : E := νMap p₀; have hν₀ : ‖ν₀‖ = 1 := hνMap_norm p₀ hp₀
    let V := (Submodule.span ℝ {ν₀})ᗮ; let a : ℝ := r / 2; have ha : 0 < a := half_pos hr
    let φ : V → ℝ := fun u ↦ sInf {t : ℝ | p₀ + (u : E) + t • ν₀ ∈ W}
    have htop_int : ∀ u ∈ ball (0 : V) a, p₀ + (u : E) + a • ν₀ ∈ interior W := fun u hu ↦
      interior_maximal (ball_subset_closedBall.trans (hνMap_ball p₀ hp₀)) isOpen_ball <| by
        rw [mem_ball, dist_eq_norm,
          show p₀ + (u : E) + a • ν₀ - (p₀ + r • ν₀) =
            (u : E) + (a - r) • ν₀ by rw [sub_smul]; abel]
        have hsq : ‖(u : E) + (a - r) • ν₀‖ ^ 2 < r ^ 2 := by
          rw [norm_sq_add_smul_unit hν₀ u (a - r)]
          have hu_sq : ‖u‖ ^ 2 < a ^ 2 :=
            sq_lt_sq' (by linarith [norm_nonneg u]) (mem_ball_zero_iff.mp hu)
          dsimp only [a] at hu_sq ⊢; nlinarith
        nlinarith [norm_nonneg ((u : E) + (a - r) • ν₀)]
    have hS_bdd : ∀ u : V, BddBelow {t : ℝ | p₀ + (u : E) + t • ν₀ ∈ W} := fun u ↦
      ⟨0, fun t ht ↦ by
        have hsup := hνMap_sup p₀ hp₀ _ ht
        rwa [add_assoc, add_sub_cancel_left, real_inner_comm, inner_add_smul_unit hν₀ u t] at hsup⟩
    have hlt_of_int : ∀ (u : V) (t : ℝ), p₀ + (u : E) + t • ν₀ ∈ interior W → φ u < t := by
      intro u t hint
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      have hmem : t - δ / 2 ∈ {s : ℝ | p₀ + (u : E) + s • ν₀ ∈ W} := hball <| by
        rw [mem_ball, dist_eq_norm,
          show p₀ + (u : E) + (t - δ / 2) • ν₀ - (p₀ + (u : E) + t • ν₀) = -(δ / 2) • ν₀ by
            rw [sub_smul, neg_smul]; abel,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ), hν₀, mul_one]; linarith
      exact lt_of_le_of_lt (csInf_le (hS_bdd u) hmem) (by linarith)
    have hφ_mem : ∀ u ∈ ball (0 : V) a, p₀ + (u : E) + φ u • ν₀ ∈ frontier W := fun u hu ↦
      ⟨subset_closure <| (hW.isClosed.preimage (by fun_prop)).csInf_mem
          ⟨a, interior_subset (s := W) (htop_int u hu)⟩ (hS_bdd u),
        fun hint ↦ (hlt_of_int u (φ u) hint).ne rfl⟩
    have hφ_bounds : ∀ u ∈ ball (0 : V) a, 0 ≤ φ u ∧ φ u < a := fun u hu ↦
      ⟨le_csInf ⟨a, interior_subset (s := W) (htop_int u hu)⟩ fun t ht ↦ by
          have hsup := hνMap_sup p₀ hp₀ _ ht
          rwa [add_assoc, add_sub_cancel_left, real_inner_comm,
            inner_add_smul_unit hν₀ u t] at hsup,
        hlt_of_int u a (htop_int u hu)⟩
    have hφ0 : φ 0 = 0 :=
      le_antisymm (csInf_le (hS_bdd 0) (by simpa using (hWcl.frontier_eq_diff_interior ▸ hp₀).1))
        (hφ_bounds 0 (mem_ball_self ha)).1
    have hgraph : ∀ u : V, ‖u‖ < a → ∀ t ∈ Ioo (-a) a,
        p₀ + (u : E) + t • ν₀ ∈ frontier W ↔ t = φ u := fun u hu t ht ↦ by
      have huB : u ∈ ball (0 : V) a := mem_ball_zero_iff.mpr hu
      refine ⟨fun hfr_t ↦ ?_, fun h ↦ h ▸ hφ_mem u huB⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [csInf_le (hS_bdd u) (hWcl.frontier_eq_diff_interior ▸ hfr_t).1]
      · have hden : 0 < a - φ u := sub_pos.mpr (hφ_bounds u huB).2
        let c₁ : ℝ := (a - t) / (a - φ u); let c₂ : ℝ := (t - φ u) / (a - φ u)
        have hsum : c₂ + c₁ = 1 := by dsimp only [c₁, c₂]; field_simp [hden.ne']; ring
        have ht_eq : c₂ * a + c₁ * φ u = t := by dsimp only [c₁, c₂]; field_simp [hden.ne']; ring
        have hcomb : c₂ • (p₀ + (u : E) + a • ν₀) + c₁ • (p₀ + (u : E) + φ u • ν₀) =
            p₀ + (u : E) + t • ν₀ := by
          have hs1 : c₂ • (a • ν₀) = (c₂ * a) • ν₀ := smul_smul _ _ _
          have hs2 : c₁ • (φ u • ν₀) = (c₁ * φ u) • ν₀ := smul_smul _ _ _
          calc c₂ • (p₀ + (u : E) + a • ν₀) + c₁ • (p₀ + (u : E) + φ u • ν₀)
              = (c₂ + c₁) • (p₀ + (u : E)) + (c₂ * a + c₁ * φ u) • ν₀ := by
                rw [smul_add c₂, smul_add c₁, hs1, hs2, add_smul, add_smul]; abel
            _ = p₀ + (u : E) + t • ν₀ := by rw [hsum, one_smul, ht_eq]
        exact hfr_t.2 <| hW.convex.openSegment_interior_closure_subset_interior (htop_int u huB)
          (hφ_mem u huB).1 ⟨c₂, c₁, div_pos (sub_pos.mpr hgt) hden, div_pos (sub_pos.mpr ht.2) hden,
            hsum, hcomb⟩
    have hα_ge : ∀ u ∈ ball (0 : V) a, (1 / 2 : ℝ) ≤ ⟪νMap (p₀ + (u : E) + φ u • ν₀), ν₀⟫_ℝ := by
      intro u hu
      let q := p₀ + (u : E) + φ u • ν₀
      have hqu : q ∈ frontier W := hφ_mem u hu
      let z : E := (p₀ + r • ν₀) - r • νMap q
      have hzW : z ∈ W := hνMap_ball p₀ hp₀ <| by
        rw [mem_closedBall, dist_eq_norm, show z - (p₀ + r • ν₀) = -(r • νMap q) by simp [z],
          norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hνMap_norm q hqu, mul_one]
      have hsup := hνMap_sup q hqu z hzW
      rw [show z - q = (r - φ u) • ν₀ - (u : E) - r • νMap q by simp only [z, q, sub_smul]; abel,
        inner_sub_right, inner_sub_right] at hsup
      have hi1 : ⟪νMap q, (r - φ u) • ν₀⟫_ℝ = (r - φ u) * ⟪νMap q, ν₀⟫_ℝ := inner_smul_right _ _ _
      have hi2 : ⟪νMap q, r • νMap q⟫_ℝ = r := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hνMap_norm q hqu]; ring
      rw [hi1, hi2] at hsup
      have hcs : |⟪νMap q, (u : E)⟫_ℝ| ≤ ‖u‖ :=
        (abs_real_inner_le_norm _ _).trans_eq (by rw [hνMap_norm q hqu, one_mul]; rfl)
      have hcs_lo : -‖u‖ ≤ ⟪νMap q, (u : E)⟫_ℝ := (abs_le.mp hcs).1
      have hub : ‖u‖ < r / 2 := mem_ball_zero_iff.mp hu
      have hφ_b := hφ_bounds u hu
      have hrφ_pos : 0 < r - φ u := by dsimp only [a] at hφ_b; linarith
      have hprod : r / 2 < (r - φ u) * ⟪νMap q, ν₀⟫_ℝ := by linarith
      have hα_pos : 0 < ⟪νMap q, ν₀⟫_ℝ :=
        pos_of_mul_pos_right (lt_trans (half_pos hr) hprod) hrφ_pos.le
      nlinarith [mul_le_mul_of_nonneg_right (show r - φ u ≤ r by linarith) hα_pos.le]
    have hφ_c11 : IsC11On (ball (0 : V) a) φ :=
      isC11On_graph_of_supporting_field hν₀ p₀ isOpen_ball (c := 1 / 2) (M := 1) (Ln := 2 / r)
        (by norm_num) (by positivity) hα_ge (fun u hu ↦ (hνMap_norm _ (hφ_mem u hu)).le)
        (fun u₁ hu₁ u₂ hu₂ ↦ hνMap_sup _ (hφ_mem u₁ hu₁) _
          (hWcl.frontier_eq_diff_interior ▸ hφ_mem u₂ hu₂).1)
        (fun _ _ _ _ ↦ hνMap_lip _ _)
    refine ⟨ν₀, hν₀, a, a, ha, ha, φ, hφ_c11, hφ0, fun u hu ↦ ?_, hgraph⟩
    rw [abs_of_nonneg (hφ_bounds u hu).1]; exact (hφ_bounds u hu).2

/-- If a compact convex body `W` has locally $C^{1,1}$ boundary, then `W = ballUnionBody W r` for
some `r > 0`. -/
theorem exists_ballUnionBody_eq_of_hasC11LocGraph_frontier {W : Set E}
    (hW : IsConvexBody W) (hC11 : HasC11LocGraph (frontier W)) :
    ∃ r > 0, W = ballUnionBody W r := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · obtain ⟨x₀, hx₀⟩ := hW.nonempty
    have hWuniv : W = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ hsub.elim x x₀ ▸ hx₀
    have hsub_ball : closedBall (0 : E) 1 ⊆ W := hWuniv ▸ Set.subset_univ _
    refine ⟨1, zero_lt_one, le_antisymm (fun x _ ↦ ?_) (ballUnionBody_subset W 1)⟩
    exact closedBall_subset_ballUnionBody hsub_ball
      (hsub.elim x 0 ▸ mem_closedBall_self zero_le_one)
  · have hWcl : IsClosedConvexBody W := IsConvexBody.isClosedConvexBody hW
    obtain ⟨L, hL⟩ := exists_lipschitzOnWith_inwardUnitNormal_of_hasC11LocGraph hW hC11
    let L' : ℝ := max (L : ℝ) 1; have hL'_pos : 0 < L' := by positivity
    let r : ℝ := (2 * L')⁻¹; have hr : 0 < r := inv_pos.mpr (by positivity)
    refine ⟨r, hr, le_antisymm ?_ (ballUnionBody_subset W r)⟩
    refine subset_of_frontier_subset_of_convex hW.isCompact
      (convex_ballUnionBody_aux hW.convex r) ?_
    intro p hp
    have hprops := exists_oriented_chart_props hWcl hC11 hp
    let n : E := (interior W).inwardUnitNormal p
    have hn_sup := Set.isInwardSupportingNormal_inwardUnitNormal hprops.1
    have hn_norm : ‖n‖ = 1 := hn_sup.1; let c : E := p + r • n
    have hdisj : Disjoint (ball c r) (frontier W) := Set.disjoint_left.mpr fun q hqb hqF ↦ by
      let nq : E := (interior W).inwardUnitNormal q
      have h1 := ((isInwardSupportingNormal_interior_iff hWcl).mp hn_sup).2 q
        (hWcl.frontier_eq_diff_interior ▸ hqF).1
      have h2 := ((isInwardSupportingNormal_interior_iff hWcl).mp
        (Set.isInwardSupportingNormal_inwardUnitNormal
          (hasUniqueInwardNormal_of_hasC11LocGraph hWcl hC11 hqF))).2 p
        (hWcl.frontier_eq_diff_interior ▸ hp).1
      have h2' : ⟪nq, q - p⟫_ℝ ≤ 0 := by rw [← neg_sub p q, inner_neg_right]; linarith
      have hlip : ‖n - nq‖ ≤ L' * ‖q - p‖ := by
        have h0 : ‖n - nq‖ ≤ (L : ℝ) * ‖p - q‖ := by
          simpa only [dist_eq_norm] using hL.dist_le_mul p hp q hqF
        rw [norm_sub_rev p q] at h0
        exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have hinner : ⟪n, q - p⟫_ℝ ≤ L' * ‖q - p‖ ^ 2 := by
        calc ⟪n, q - p⟫_ℝ ≤ ⟪n - nq, q - p⟫_ℝ := by rw [inner_sub_left]; linarith
          _ ≤ ‖n - nq‖ * ‖q - p‖ := real_inner_le_norm _ _
          _ ≤ (L' * ‖q - p‖) * ‖q - p‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
          _ = L' * ‖q - p‖ ^ 2 := by ring
      have hsq : r ^ 2 ≤ ‖q - c‖ ^ 2 := by
        rw [show q - c = (q - p) - r • n by simp only [c]; abel, norm_sub_sq_real,
          inner_smul_right, real_inner_comm n (q - p), norm_smul, Real.norm_eq_abs,
          abs_of_pos hr, hn_norm, mul_one]
        have h2rL : 2 * r * L' = 1 := by dsimp only [r]; field_simp [hL'_pos.ne']
        nlinarith
      have hlt : ‖q - c‖ < r := by simpa only [mem_ball, dist_eq_norm] using hqb
      nlinarith [norm_nonneg (q - c)]
    have hmeet : (ball c r ∩ interior W).Nonempty := by
      obtain ⟨t, htIoo, ht_int⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hr) hprops.2.2).exists
      refine ⟨p + t • n, ?_, ht_int⟩
      rw [mem_ball, dist_eq_norm, show p + t • n - c = (t - r) • n by simp only [c, sub_smul]; abel,
        norm_smul, Real.norm_eq_abs, hn_norm, mul_one, abs_of_neg (sub_neg.mpr htIoo.2)]
      linarith [htIoo.1]
    have hball_int : ball c r ⊆ interior W :=
      (mem_interior_or_compl_of_isPreconnected hW.isClosed (convex_ball c r).isPreconnected
        hdisj).resolve_right fun hcompl ↦ let ⟨z, hz1, hz2⟩ :=
          hmeet; hcompl hz1 (interior_subset hz2)
    refine mem_ballUnionBody_iff.mpr ⟨c, (closure_ball c hr.ne').symm ▸
        hW.isClosed.closure_subset_iff.mpr (hball_int.trans interior_subset), ?_⟩
    rw [mem_closedBall, dist_eq_norm, show p - c = -(r • n) by simp only [c]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn_norm, mul_one]

/-- A compact convex body `W` in a finite-dimensional real inner product space has locally
$C^{1,1}$ boundary if and only if `W = ballUnionBody W r` for some `r > 0`. -/
theorem hasC11LocGraph_frontier_iff_exists_ballUnionBody_eq {W : Set E}
    (hW : IsConvexBody W) :
    HasC11LocGraph (frontier W) ↔ ∃ r > 0, W = ballUnionBody W r :=
  ⟨exists_ballUnionBody_eq_of_hasC11LocGraph_frontier hW,
    fun ⟨_, hr, hWeq⟩ ↦ hasC11LocGraph_frontier_of_ballUnionBody_eq hW hr hWeq⟩

end LemmaT3

end Papers.arxiv_2303_06265
