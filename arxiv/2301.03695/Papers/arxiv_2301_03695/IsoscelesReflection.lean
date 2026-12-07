module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajeev D. S. Raizada, "A simpler
   explanation of the reflective properties of conic sections, by following light rays along
   local isosceles paths", arXiv:2301.03695 (v1), https://arxiv.org/abs/2301.03695. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Isosceles Triangle Reflection and Orthogonal Projection Symmetry

Formalizes the foundational geometric lemmas of Raizada (`arXiv:2301.03695v2`):
1. **Isosceles-triangle mirror reflection**: in a triangle `A B C` with equal legs
   `dist A C = dist B C`, reflecting a ray traveling along `A C` off the line through the apex `C`
   parallel to the base `A B` yields four equal angles (`θ_in = α = β = θ_reflect`) and sends the
   reflected ray directly along the second leg `C B`.
2. **Orthogonal projection symmetry**: in an isosceles triangle `A D B` with `dist A D = dist B D`,
   the orthogonal projections (`Submodule.starProjection`) of the two equal legs onto each other
   have equal length.
3. **First-order norm expansion**: quantitative `O(δ ^ 2)` expansion of `‖x + δ • v‖` and
   `‖x + δ • v δ‖` as `δ → 0` for `x ≠ 0`, plus a shared quadratic-perturbation IVT lemma and
   `unitDir` unit-direction API used for ellipses, parabolas, and hyperbolas.

## Main declarations

- `Papers.arxiv_2301_03695.isosceles_four_angles_eq`: equality of the incidence angle `θ_in`,
  base angles `α` and `β`, and reflection angle `θ_reflect` for reflection off the mirror through
  the apex `C` parallel to the base `A B`.
- `Papers.arxiv_2301_03695.isosceles_reflected_ray_along_leg`: uniqueness of the reflected ray in
  the plane of `A B C` on the triangle's side of the mirror, showing it points along `B - C`.
- `Papers.arxiv_2301_03695.isosceles_orthog_proj_eq`: equality of the orthogonal projection
  lengths of the two equal legs onto one another in an isosceles triangle `A D B`.
- `Papers.arxiv_2301_03695.norm_add_smul_sub_isBigO` and
  `Papers.arxiv_2301_03695.norm_add_smul_varying_sub_isBigO`: `O(δ ^ 2)` first-order norm
  expansions as `δ → 0`.

## Source correspondence

- `raj_conic_reflect_draft_Jan9b.tex`:
  - Section "A simpler approach: bouncing light off the base of an isosceles triangle" (lines 43–52)
    and Figure `fig:isosc` (`Figs/isosceles_reflect.pdf`).
  - Section "The second step returns exactly to the path of the curve, as the triangle shrinks
    towards zero size" (lines 88–90) and Figure `fig:orthog` (`Figs/orthog_proj.pdf`).

## Formalization Notes

None.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2301_03695

section IsoscelesReflection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In a triangle `A B C` with equal legs `dist A C = dist B C`, consider the mirror line passing
through the apex `C` parallel to the base `A B`, oriented by `M_in = C + (A - B)` on the `A`-side
and `M_out = C + (B - A)` on the `B`-side. Then the incidence angle `θ_in = ∠ M_in C A`, the two
base angles `α = ∠ C A B` and `β = ∠ C B A`, and the angle `θ_reflect = ∠ M_out C B` made by the
second leg `C B` with the mirror are all equal. -/
theorem isosceles_four_angles_eq {A B C : V} (h_iso : dist A C = dist B C) :
    let M_in : V := C + (A - B)
    let M_out : V := C + (B - A)
    let α : ℝ := ∠ C A B
    let β : ℝ := ∠ C B A
    let θ_in : ℝ := ∠ M_in C A
    let θ_reflect : ℝ := ∠ M_out C B
    θ_in = α ∧ α = β ∧ β = θ_reflect := by
  intro M_in M_out α β θ_in θ_reflect
  have hαβ : α = β := by
    apply EuclideanGeometry.angle_eq_angle_of_dist_eq
    simpa only [dist_comm] using h_iso
  have hθ_in : θ_in = α := by
    simp only [θ_in, α, M_in, EuclideanGeometry.angle, vsub_eq_sub, add_sub_cancel_left]
    have h1 : A - B = -(B - A) := (neg_sub B A).symm
    have h2 : A - C = -(C - A) := (neg_sub C A).symm
    rw [h1, h2, InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_comm]
  have hθ_ref : θ_reflect = β := by
    simp only [θ_reflect, β, M_out, EuclideanGeometry.angle, vsub_eq_sub, add_sub_cancel_left]
    have h1 : B - A = -(A - B) := (neg_sub A B).symm
    have h2 : B - C = -(C - B) := (neg_sub C B).symm
    rw [h1, h2, InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_comm]
  exact ⟨hθ_in, hαβ, hθ_ref.symm⟩

/-- Uniqueness of the reflected ray in the plane of the isosceles triangle `A B C`: if a nonzero
ray direction `r` lies in `Submodule.span ℝ {A - C, B - C}` on the same side of the mirror line
through `C` (parallel to `A B`) as `A` and `B`, and obeys the law of reflection
`InnerProductGeometry.angle r (B - A) = ∠ (C + (A - B)) C A`, then `r` is a positive scalar
multiple of the second leg direction `B - C` (for a non-degenerate triangle where `A`, `B`, `C`
are not collinear). -/
theorem isosceles_reflected_ray_along_leg {A B C r : V}
    (h_iso : dist A C = dist B C) (hAB : A ≠ B) (hAC : A ≠ C)
    (h_not_col : ¬ Collinear ℝ ({A, B, C} : Set V))
    (hr_ne : r ≠ 0) (hr_span : r ∈ Submodule.span ℝ ({A - C, B - C} : Set V))
    (hr_side : 0 ≤ ⟪r, (A - C) + (B - C)⟫)
    (hr_law : InnerProductGeometry.angle r (B - A) = ∠ (C + (A - B)) C A) :
    ∃ t : ℝ, 0 < t ∧ r = t • (B - C) := by
  have hBC : B ≠ C := by
    intro h
    apply hAC
    rw [← dist_eq_zero, h_iso, dist_eq_zero]
    exact h
  have hfour := isosceles_four_angles_eq h_iso
  have h_ang_BC : InnerProductGeometry.angle (B - C) (B - A) = ∠ (C + (A - B)) C A := by
    have h1 : ∠ (C + (B - A)) C B = InnerProductGeometry.angle (B - C) (B - A) := by
      simp only [EuclideanGeometry.angle, vsub_eq_sub, add_sub_cancel_left,
        InnerProductGeometry.angle_comm]
    linarith [hfour.1, hfour.2.1, hfour.2.2, h1]
  have h_cos_eq :
      Real.cos (InnerProductGeometry.angle r (B - A)) =
        Real.cos (InnerProductGeometry.angle (B - C) (B - A)) := by
    rw [hr_law, h_ang_BC]
  have h_norm_leg : ‖A - C‖ = ‖B - C‖ := by
    simpa only [dist_eq_norm] using h_iso
  set d : V := B - A
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hd_eq : d = (B - C) - (A - C) := by
    simp only [d]
    abel
  set s : V := (A - C) + (B - C)
  have hsd_orth : ⟪s, d⟫ = 0 := by
    have h_diff_sq : ∀ p q : V, ⟪p + q, q - p⟫ = ‖q‖ ^ 2 - ‖p‖ ^ 2 := by
      intro p q
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm q p,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    calc
      ⟪s, d⟫ = ⟪(A - C) + (B - C), (B - C) - (A - C)⟫ := by rw [← hd_eq]
      _ = ‖B - C‖ ^ 2 - ‖A - C‖ ^ 2 := h_diff_sq (A - C) (B - C)
      _ = 0 := by rw [h_norm_leg, sub_self]
  have hs_ne : s ≠ 0 := by
    intro hs0
    apply h_not_col
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨C, A - C, ?_⟩
    intro p hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨1, ?_⟩
      simp
    · refine ⟨-1, ?_⟩
      have hBC_neg : p - C = -(A - C) := eq_neg_of_add_eq_zero_right hs0
      rw [neg_one_smul, vadd_eq_add, ← hBC_neg]
      abel
    · refine ⟨0, ?_⟩
      simp
  rw [Submodule.mem_span_pair] at hr_span
  obtain ⟨a, b, hab⟩ := hr_span
  set u : ℝ := (b + a) / 2
  set v : ℝ := (b - a) / 2
  have hr_decomp : r = u • s + v • d := by
    calc
      r = a • (A - C) + b • (B - C) := hab.symm
      _ = u • ((A - C) + (B - C)) + v • ((B - C) - (A - C)) := by
          simp only [u, v]
          module
      _ = u • s + v • d := by rw [← hd_eq]
  have hu_nonneg : 0 ≤ u := by
    have h_in : ⟪r, s⟫ = u * ‖s‖ ^ 2 := by
      have hds : ⟪d, s⟫ = 0 := by rw [real_inner_comm, hsd_orth]
      rw [hr_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hds, mul_zero, add_zero]
    have h_s_sq_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
    rw [h_in] at hr_side
    exact nonneg_of_mul_nonneg_left hr_side h_s_sq_pos
  have hBC_decomp : B - C = ((1 : ℝ) / 2) • s + ((1 : ℝ) / 2) • d := by
    simp only [s, hd_eq]
    module
  have hds_orth : ⟪d, s⟫ = 0 := by rw [real_inner_comm, hsd_orth]
  have h_inner_rd : ⟪r, d⟫ = v * ‖d‖ ^ 2 := by
    rw [hr_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left, hsd_orth,
      mul_zero, zero_add, real_inner_self_eq_norm_sq]
  have h_inner_BCd : ⟪B - C, d⟫ = ((1 : ℝ) / 2) * ‖d‖ ^ 2 := by
    rw [hBC_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left, hsd_orth,
      mul_zero, zero_add, real_inner_self_eq_norm_sq]
  have h_norm_r_sq : ‖r‖ ^ 2 = u ^ 2 * ‖s‖ ^ 2 + v ^ 2 * ‖d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hr_decomp, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hsd_orth, hds_orth, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have h_norm_BC_sq : ‖B - C‖ ^ 2 = ((1 : ℝ) / 2) ^ 2 * ‖s‖ ^ 2 + ((1 : ℝ) / 2) ^ 2 * ‖d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hBC_decomp, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hsd_orth, hds_orth, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, h_inner_rd,
    h_inner_BCd] at h_cos_eq
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr_ne
  have hBC_pos : 0 < ‖B - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBC)
  have h_ratio : v / ‖r‖ = ((1 : ℝ) / 2) / ‖B - C‖ := by
    have h1 : (v * ‖d‖ ^ 2) / (‖r‖ * ‖d‖) = (v / ‖r‖) * ‖d‖ := by
      field_simp
    have h2 : (((1 : ℝ) / 2) * ‖d‖ ^ 2) / (‖B - C‖ * ‖d‖) = (((1 : ℝ) / 2) / ‖B - C‖) * ‖d‖ := by
      field_simp
    rw [h1, h2] at h_cos_eq
    exact mul_right_cancel₀ hd_pos.ne' h_cos_eq
  have hv_pos : 0 < v := by
    have hpos_rhs : 0 < ((1 : ℝ) / 2) / ‖B - C‖ := by positivity
    rw [← h_ratio] at hpos_rhs
    exact (div_pos_iff_of_pos_right hr_pos).mp hpos_rhs
  have hu_eq_v : u = v := by
    have h_sq : v ^ 2 * ‖B - C‖ ^ 2 = ((1 : ℝ) / 2) ^ 2 * ‖r‖ ^ 2 := by
      have h_cross : v * ‖B - C‖ = ((1 : ℝ) / 2) * ‖r‖ := by
        rw [div_eq_div_iff hr_pos.ne' hBC_pos.ne'] at h_ratio
        exact h_ratio
      calc
        v ^ 2 * ‖B - C‖ ^ 2 = (v * ‖B - C‖) ^ 2 := by ring
        _ = (((1 : ℝ) / 2) * ‖r‖) ^ 2 := by rw [h_cross]
        _ = ((1 : ℝ) / 2) ^ 2 * ‖r‖ ^ 2 := by ring
    rw [h_norm_BC_sq, h_norm_r_sq] at h_sq
    have hs_sq_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
    have huv_sq : u ^ 2 = v ^ 2 := by
      have : ((1 : ℝ) / 2) ^ 2 * (u ^ 2 - v ^ 2) * ‖s‖ ^ 2 = 0 := by linarith
      have hzero : u ^ 2 - v ^ 2 = 0 := by
        rcases mul_eq_zero.mp this with h1 | h2
        · rcases mul_eq_zero.mp h1 with h1a | h1b
          · norm_num at h1a
          · exact h1b
        · exact absurd h2 hs_sq_pos.ne'
      linarith
    have hu_eq : u = v := by
      have h_fac : (u - v) * (u + v) = 0 := by linarith
      rcases mul_eq_zero.mp h_fac with h1 | h2
      · linarith
      · linarith
    exact hu_eq
  refine ⟨2 * v, by positivity, ?_⟩
  rw [hr_decomp, hu_eq_v, hBC_decomp]
  module

/-- Orthogonal projection symmetry in an isosceles triangle `A D B` with `dist A D = dist B D`:
the orthogonal projection of leg `B - D` onto leg `A - D` has the same signed length and the same
absolute length as the orthogonal projection of leg `A - D` onto leg `B - D`, and the
`Submodule.starProjection` vectors `(ℝ ∙ (A - D)).starProjection (B - D)` and
`(ℝ ∙ (B - D)).starProjection (A - D)` have equal norm (`‖...‖`). -/
theorem isosceles_orthog_proj_eq {A B D : V}
    (h_iso : dist A D = dist B D) :
    ⟪B - D, (‖A - D‖)⁻¹ • (A - D)⟫ = ⟪A - D, (‖B - D‖)⁻¹ • (B - D)⟫ ∧
      |⟪B - D, (‖A - D‖)⁻¹ • (A - D)⟫| = |⟪A - D, (‖B - D‖)⁻¹ • (B - D)⟫| ∧
      ‖(ℝ ∙ (A - D)).starProjection (B - D)‖ =
        ‖(ℝ ∙ (B - D)).starProjection (A - D)‖ := by
  have hnorm : ‖A - D‖ = ‖B - D‖ := by simpa only [dist_eq_norm] using h_iso
  have h_signed : ⟪B - D, (‖A - D‖)⁻¹ • (A - D)⟫ = ⟪A - D, (‖B - D‖)⁻¹ • (B - D)⟫ := by
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (B - D) (A - D), hnorm]
  refine ⟨h_signed, congrArg abs h_signed, ?_⟩
  rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, real_inner_comm (B - D) (A - D), hnorm]

/-- Quantitative quadratic bound for the first-order norm expansion of `‖x + δ • v‖` around
`x ≠ 0`: whenever `|δ| * ‖v‖ ≤ ‖x‖ / 2`, we have
`0 ≤ ‖x + δ • v‖ - ‖x‖ - δ * ⟪‖x‖⁻¹ • x, v⟫ ≤ (‖v‖ ^ 2 / ‖x‖) * δ ^ 2`. -/
lemma norm_add_smul_sub_bounds {x v : V} (hx : x ≠ 0) {δ : ℝ}
    (hδ : |δ| * ‖v‖ ≤ ‖x‖ / 2) :
    0 ≤ ‖x + δ • v‖ - ‖x‖ - δ * ⟪‖x‖⁻¹ • x, v⟫ ∧
      ‖x + δ • v‖ - ‖x‖ - δ * ⟪‖x‖⁻¹ • x, v⟫ ≤ (‖v‖ ^ 2 / ‖x‖) * δ ^ 2 := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set u : V := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx_pos.ne']
  have h_inner_bound : |δ * ⟪u, v⟫| ≤ ‖x‖ / 2 := by
    rw [abs_mul]
    calc
      |δ| * |⟪u, v⟫| ≤ |δ| * (‖u‖ * ‖v‖) := by
        gcongr
        exact abs_real_inner_le_norm u v
      _ = |δ| * ‖v‖ := by rw [hu_norm, one_mul]
      _ ≤ ‖x‖ / 2 := hδ
  have h_norm_lower : ‖x‖ / 2 ≤ ‖x + δ • v‖ := by
    have htri := norm_sub_norm_le x (-(δ • v))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs] at htri
    linarith
  set S : ℝ := ‖x + δ • v‖ + (‖x‖ + δ * ⟪u, v⟫)
  have hS_ge : ‖x‖ ≤ S := by
    have h1 : ‖x‖ / 2 ≤ ‖x‖ + δ * ⟪u, v⟫ := by
      linarith [(abs_le.mp h_inner_bound).1]
    simp only [S]
    linarith
  have hS_pos : 0 < S := lt_of_lt_of_le hx_pos hS_ge
  have h_diff_sq :
      (‖x + δ • v‖ - (‖x‖ + δ * ⟪u, v⟫)) * S = δ ^ 2 * (‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by
    have h1 :
        (‖x + δ • v‖ - (‖x‖ + δ * ⟪u, v⟫)) * S =
          ‖x + δ • v‖ ^ 2 - (‖x‖ + δ * ⟪u, v⟫) ^ 2 := by
      simp only [S]
      ring
    rw [h1, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h_xv : ⟪x, v⟫ = ‖x‖ * ⟪u, v⟫ := by
      simp only [u, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
    have h_vx : ⟪v, x⟫ = ‖x‖ * ⟪u, v⟫ := by
      rw [real_inner_comm, h_xv]
    rw [h_xv, h_vx]
    ring
  have h_cs : ⟪u, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
    have h := abs_real_inner_le_norm u v
    rw [hu_norm, one_mul] at h
    calc
      ⟪u, v⟫ ^ 2 = |⟪u, v⟫| ^ 2 := (sq_abs _).symm
      _ ≤ ‖v‖ ^ 2 := by gcongr
  have h_nonneg : 0 ≤ ‖x + δ • v‖ - ‖x‖ - δ * ⟪u, v⟫ := by
    have hprod : 0 ≤ (‖x + δ • v‖ - (‖x‖ + δ * ⟪u, v⟫)) * S := by
      rw [h_diff_sq]
      have : 0 ≤ ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := sub_nonneg.mpr h_cs
      positivity
    have hfact := nonneg_of_mul_nonneg_left hprod hS_pos
    linarith
  refine ⟨h_nonneg, ?_⟩
  have h_le : (‖x + δ • v‖ - (‖x‖ + δ * ⟪u, v⟫)) * S ≤ ‖v‖ ^ 2 * δ ^ 2 := by
    rw [h_diff_sq]
    have h1 : ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := sub_le_self _ (sq_nonneg _)
    calc
      δ ^ 2 * (‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) ≤ δ ^ 2 * ‖v‖ ^ 2 := by gcongr
      _ = ‖v‖ ^ 2 * δ ^ 2 := by ring
  calc
    ‖x + δ • v‖ - ‖x‖ - δ * ⟪u, v⟫
      = ((‖x + δ • v‖ - (‖x‖ + δ * ⟪u, v⟫)) * S) / S := by
          rw [mul_div_cancel_right₀ _ hS_pos.ne']
          ring
    _ ≤ (‖v‖ ^ 2 * δ ^ 2) / S := by gcongr
    _ ≤ (‖v‖ ^ 2 * δ ^ 2) / ‖x‖ := by gcongr
    _ = (‖v‖ ^ 2 / ‖x‖) * δ ^ 2 := by ring

/-- First-order norm expansion `‖x + δ • v‖ = ‖x‖ + δ * ⟪‖x‖⁻¹ • x, v⟫ + O(δ ^ 2)` as `δ → 0`. -/
theorem norm_add_smul_sub_isBigO {x : V} (hx : x ≠ 0) (v : V) (l : Filter ℝ)
    (hl0 : Filter.Tendsto (fun δ : ℝ => δ) l (nhds 0)) :
    (fun δ : ℝ => ‖x + δ • v‖ - ‖x‖ - δ * ⟪‖x‖⁻¹ • x, v⟫) =O[l] (fun δ : ℝ => δ ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖v‖ ^ 2 / ‖x‖, ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hev : ∀ᶠ δ : ℝ in nhds 0, |δ| * ‖v‖ ≤ ‖x‖ / 2 := by
    by_cases hv : v = 0
    · filter_upwards with δ
      simp only [hv, norm_zero, mul_zero]
      positivity
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h_rad : 0 < (‖x‖ / 2) / ‖v‖ := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h_rad] with δ hδ
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
      exact (le_div_iff₀ hv_pos).mp hδ.le
  filter_upwards [hl0 hev] with δ hδ
  have hb := norm_add_smul_sub_bounds hx hδ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb.1, abs_of_nonneg (sq_nonneg δ)]
  exact hb.2

/-- First-order norm expansion `‖x + δ • v δ‖ = ‖x‖ + δ * ⟪‖x‖⁻¹ • x, v₀⟫ + O(δ ^ 2)` when
`v δ - v₀ = O(δ)` along a filter `l` tending to `0`. -/
theorem norm_add_smul_varying_sub_isBigO {x v₀ : V} (hx : x ≠ 0) (v : ℝ → V) (l : Filter ℝ)
    (hl0 : Filter.Tendsto (fun δ : ℝ => δ) l (nhds 0))
    (hv_diff : (fun δ : ℝ => v δ - v₀) =O[l] (fun δ : ℝ => δ)) :
    (fun δ : ℝ => ‖x + δ • v δ‖ - ‖x‖ - δ * ⟪‖x‖⁻¹ • x, v₀⟫) =O[l] (fun δ : ℝ => δ ^ 2) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set u : V := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx_pos.ne']
  rw [Asymptotics.isBigO_iff] at hv_diff ⊢
  obtain ⟨C, hC⟩ := hv_diff
  set C' : ℝ := max C 0
  have hC' : ∀ᶠ δ : ℝ in l, ‖v δ - v₀‖ ≤ C' * |δ| := by
    filter_upwards [hC] with δ hδ
    rw [Real.norm_eq_abs] at hδ
    exact hδ.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg δ))
  have hv_bound : ∀ᶠ δ : ℝ in l, ‖v δ‖ ≤ ‖v₀‖ + C' * |δ| := by
    filter_upwards [hC'] with δ hδ
    calc
      ‖v δ‖ = ‖v₀ + (v δ - v₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v₀‖ + ‖v δ - v₀‖ := norm_add_le _ _
      _ ≤ ‖v₀‖ + C' * |δ| := by linarith
  have h_small : ∀ᶠ δ : ℝ in nhds 0, |δ| * (‖v₀‖ + C' * |δ|) ≤ ‖x‖ / 2 ∧ |δ| ≤ 1 := by
    have h1 : ContinuousAt (fun δ : ℝ => |δ| * (‖v₀‖ + C' * |δ|)) 0 := by fun_prop
    have h1_mem : {δ : ℝ | |δ| * (‖v₀‖ + C' * |δ|) ≤ ‖x‖ / 2} ∈ nhds (0 : ℝ) := by
      have h0 : |(0 : ℝ)| * (‖v₀‖ + C' * |(0 : ℝ)|) < ‖x‖ / 2 := by simp [hx_pos]
      exact h1.preimage_mem_nhds (Iic_mem_nhds h0)
    have h2_mem : Metric.ball (0 : ℝ) 1 ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
    filter_upwards [h1_mem, h2_mem] with δ hδ1 hδ2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ2
    exact ⟨hδ1, hδ2.le⟩
  set M : ℝ := ‖v₀‖ + C'
  refine ⟨M ^ 2 / ‖x‖ + C', ?_⟩
  filter_upwards [hC', hv_bound, hl0 h_small] with δ hδ_diff hδ_v ⟨hδ_prod, hδ_le1⟩
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hv_le_M : ‖v δ‖ ≤ M := by
    calc
      ‖v δ‖ ≤ ‖v₀‖ + C' * |δ| := hδ_v
      _ ≤ ‖v₀‖ + C' * 1 := by gcongr
      _ = M := by simp [M]
  have h_step_small : |δ| * ‖v δ‖ ≤ ‖x‖ / 2 := by
    calc
      |δ| * ‖v δ‖ ≤ |δ| * (‖v₀‖ + C' * |δ|) := by gcongr
      _ ≤ ‖x‖ / 2 := hδ_prod
  have hb := norm_add_smul_sub_bounds hx h_step_small
  have h_decomp :
      ‖x + δ • v δ‖ - ‖x‖ - δ * ⟪u, v₀⟫ =
        (‖x + δ • v δ‖ - ‖x‖ - δ * ⟪u, v δ⟫) + δ * ⟪u, v δ - v₀⟫ := by
    rw [inner_sub_right]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δ), h_decomp]
  calc
    |(‖x + δ • v δ‖ - ‖x‖ - δ * ⟪u, v δ⟫) + δ * ⟪u, v δ - v₀⟫|
      ≤ |‖x + δ • v δ‖ - ‖x‖ - δ * ⟪u, v δ⟫| + |δ * ⟪u, v δ - v₀⟫| := abs_add_le _ _
    _ ≤ (‖v δ‖ ^ 2 / ‖x‖) * δ ^ 2 + |δ| * (‖u‖ * ‖v δ - v₀‖) := by
        rw [abs_of_nonneg hb.1, abs_mul]
        gcongr
        · exact hb.2
        · exact abs_real_inner_le_norm u (v δ - v₀)
    _ ≤ (M ^ 2 / ‖x‖) * δ ^ 2 + |δ| * (1 * (C' * |δ|)) := by
        rw [hu_norm]
        gcongr
    _ = (M ^ 2 / ‖x‖ + C') * δ ^ 2 := by
        rw [one_mul]
        have : |δ| * (C' * |δ|) = C' * δ ^ 2 := by
          calc
            |δ| * (C' * |δ|) = C' * (|δ| * |δ|) := by ring
            _ = C' * |δ| ^ 2 := by ring
            _ = C' * δ ^ 2 := by rw [sq_abs]
        linarith

/-- Quantitative Lipschitz stability of unit vector normalization `x ↦ ‖x‖⁻¹ • x` near a nonzero
vector `x₀`: whenever `‖x - x₀‖ ≤ ‖x₀‖ / 2`, we have
`‖‖x‖⁻¹ • x - ‖x₀‖⁻¹ • x₀‖ ≤ (4 / ‖x₀‖) * ‖x - x₀‖`. -/
lemma unitVec_sub_norm_le {x₀ x : V} (hx₀ : x₀ ≠ 0) (hx : ‖x - x₀‖ ≤ ‖x₀‖ / 2) :
    ‖‖x‖⁻¹ • x - ‖x₀‖⁻¹ • x₀‖ ≤ (4 / ‖x₀‖) * ‖x - x₀‖ := by
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hx_ge : ‖x₀‖ / 2 ≤ ‖x‖ := by
    have h := norm_sub_norm_le x₀ x
    rw [norm_sub_rev] at h
    linarith
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (half_pos hx₀_pos) hx_ge
  have h_id :
      ‖x‖⁻¹ • x - ‖x₀‖⁻¹ • x₀ =
        ‖x‖⁻¹ • ((x - x₀) + (‖x₀‖ - ‖x‖) • (‖x₀‖⁻¹ • x₀)) := by
    rw [smul_add, smul_smul, ← smul_assoc, smul_eq_mul,
      show ‖x‖⁻¹ * (‖x₀‖ - ‖x‖) * ‖x₀‖⁻¹ = ‖x‖⁻¹ - ‖x₀‖⁻¹ by field_simp]
    rw [sub_smul]
    module
  rw [h_id, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos)]
  have hu₀_norm : ‖‖x₀‖⁻¹ • x₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx₀_pos.ne']
  have h_num : ‖(x - x₀) + (‖x₀‖ - ‖x‖) • (‖x₀‖⁻¹ • x₀)‖ ≤ 2 * ‖x - x₀‖ := by
    calc
      ‖(x - x₀) + (‖x₀‖ - ‖x‖) • (‖x₀‖⁻¹ • x₀)‖
        ≤ ‖x - x₀‖ + ‖(‖x₀‖ - ‖x‖) • (‖x₀‖⁻¹ • x₀)‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + |‖x₀‖ - ‖x‖| * ‖‖x₀‖⁻¹ • x₀‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖x - x₀‖ + |‖x₀‖ - ‖x‖| := by rw [hu₀_norm, mul_one]
      _ ≤ ‖x - x₀‖ + ‖x₀ - x‖ := by gcongr; exact abs_norm_sub_norm_le x₀ x
      _ = 2 * ‖x - x₀‖ := by rw [norm_sub_rev]; ring
  calc
    ‖x‖⁻¹ * ‖(x - x₀) + (‖x₀‖ - ‖x‖) • (‖x₀‖⁻¹ • x₀)‖
      ≤ (‖x₀‖ / 2)⁻¹ * (2 * ‖x - x₀‖) := by
          exact mul_le_mul (inv_anti₀ (half_pos hx₀_pos) hx_ge) h_num (norm_nonneg _)
            (inv_nonneg.mpr (half_pos hx₀_pos).le)
    _ = (4 / ‖x₀‖) * ‖x - x₀‖ := by ring

/-- Unit vector pointing from `p` to `q` (`‖q - p‖⁻¹ • (q - p)`). -/
@[expose] noncomputable def unitDir (p q : V) : V :=
  ‖q - p‖⁻¹ • (q - p)

lemma unitDir_def (p q : V) : unitDir p q = ‖q - p‖⁻¹ • (q - p) :=
  rfl

lemma norm_unitDir {p q : V} (hpq : p ≠ q) : ‖unitDir p q‖ = 1 := by
  have hne : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm)
  rw [unitDir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hne]

lemma unitDir_ne_zero {p q : V} (hpq : p ≠ q) : unitDir p q ≠ 0 := by
  intro h
  have hn := norm_unitDir hpq
  rw [h, norm_zero] at hn
  norm_num at hn

lemma smul_unitDir {p q : V} (hpq : p ≠ q) : ‖q - p‖ • unitDir p q = q - p := by
  have hne : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm)
  rw [unitDir_def, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Shared quadratic-perturbation IVT lemma: if `f δ t` is continuous in `t` and satisfies
`|f δ t - s * t| ≤ K * (a * |δ| + b * |t|) ^ 2` whenever `a * |δ| + b * |t| ≤ r` (with
`0 < s`, `0 < r`, `0 ≤ K`, `0 ≤ a`, `0 ≤ b`), then for all sufficiently small `δ` near `0`,
there exists `t(δ)` with `f δ (t δ) = 0` and `t = O(δ ^ 2)` as `δ → 0`. -/
lemma quad_root_exists_isBigO {f : ℝ → ℝ → ℝ} (hf_cont : ∀ δ : ℝ, Continuous (f δ))
    {s r K a b : ℝ} (hs : 0 < s) (hr : 0 < r) (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf_approx : ∀ δ t : ℝ, a * |δ| + b * |t| ≤ r →
      |f δ t - s * t| ≤ K * (a * |δ| + b * |t|) ^ 2) :
    ∃ t_sol : ℝ → ℝ, (∀ᶠ δ : ℝ in nhds 0, f δ (t_sol δ) = 0) ∧
      t_sol =O[nhds 0] (fun δ : ℝ => δ ^ 2) := by
  set A : ℝ := K * (a + 1) ^ 2 + 1
  set M : ℝ := (2 * A) / s + 1
  have hA_pos : 0 < A := by positivity
  have hM_pos : 0 < M := by positivity
  have h_small_nhds : ∀ᶠ δ : ℝ in nhds 0,
      a * |δ| + b * (M * δ ^ 2) ≤ r ∧ |δ| ≤ 1 ∧ b * (M * |δ|) ≤ 1 := by
    have hc1 : ContinuousAt (fun δ : ℝ => a * |δ| + b * (M * δ ^ 2)) 0 := by fun_prop
    have hm1 : {δ : ℝ | a * |δ| + b * (M * δ ^ 2) ≤ r} ∈ nhds (0 : ℝ) :=
      hc1.preimage_mem_nhds (Iic_mem_nhds (by simp [hr]))
    have hm2 : {δ : ℝ | |δ| ≤ 1} ∈ nhds (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
      exact hδ.le
    have hc3 : ContinuousAt (fun δ : ℝ => b * (M * |δ|)) 0 := by fun_prop
    have hm3 : {δ : ℝ | b * (M * |δ|) ≤ 1} ∈ nhds (0 : ℝ) :=
      hc3.preimage_mem_nhds (Iic_mem_nhds (by simp))
    filter_upwards [hm1, hm2, hm3] with δ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have h_exists_t : ∀ᶠ δ : ℝ in nhds (0 : ℝ),
      ∃ t ∈ Set.Icc (-(M * δ ^ 2)) (M * δ ^ 2), f δ t = 0 := by
    filter_upwards [h_small_nhds] with δ ⟨h_small, _, hbM⟩
    set T : ℝ := M * δ ^ 2
    have hT_nonneg : 0 ≤ T := by positivity
    have h_abs_T : |T| = T := abs_of_nonneg hT_nonneg
    have h_sq : (a * |δ| + b * T) ^ 2 ≤ (a + 1) ^ 2 * δ ^ 2 := by
      have h_eq : a * |δ| + b * T = (a + b * (M * |δ|)) * |δ| := by
        simp only [T]
        calc
          a * |δ| + b * (M * δ ^ 2) = a * |δ| + b * (M * |δ| ^ 2) := by rw [sq_abs]
          _ = (a + b * (M * |δ|)) * |δ| := by ring
      rw [h_eq, mul_pow, sq_abs]
      gcongr
    have h_pos_bound : |f δ T - s * T| ≤ A * δ ^ 2 := by
      have h_app := hf_approx δ T (by simpa only [h_abs_T] using h_small)
      calc
        |f δ T - s * T| ≤ K * (a * |δ| + b * |T|) ^ 2 := h_app
        _ = K * (a * |δ| + b * T) ^ 2 := by rw [h_abs_T]
        _ ≤ K * ((a + 1) ^ 2 * δ ^ 2) := by gcongr
        _ = (K * (a + 1) ^ 2) * δ ^ 2 := by ring
        _ ≤ A * δ ^ 2 := by
            gcongr
            simp [A]
    have h_neg_bound : |f δ (-T) - s * (-T)| ≤ A * δ ^ 2 := by
      have h_app := hf_approx δ (-T) (by simpa only [abs_neg, h_abs_T] using h_small)
      calc
        |f δ (-T) - s * (-T)| ≤ K * (a * |δ| + b * |-T|) ^ 2 := h_app
        _ = K * (a * |δ| + b * T) ^ 2 := by rw [abs_neg, h_abs_T]
        _ ≤ K * ((a + 1) ^ 2 * δ ^ 2) := by gcongr
        _ = (K * (a + 1) ^ 2) * δ ^ 2 := by ring
        _ ≤ A * δ ^ 2 := by
            gcongr
            simp [A]
    have h_AM : A ≤ M * s := by
      have h1 : M * s = 2 * A + s := by
        simp only [M]
        rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul]
      linarith
    have h_AT : A * δ ^ 2 ≤ s * T := by
      simp only [T]
      calc
        A * δ ^ 2 ≤ (M * s) * δ ^ 2 := by gcongr
        _ = s * (M * δ ^ 2) := by ring
    have h_fT_nonneg : 0 ≤ f δ T := by
      linarith [(abs_le.mp h_pos_bound).1]
    have h_fnT_nonpos : f δ (-T) ≤ 0 := by
      linarith [(abs_le.mp h_neg_bound).2]
    have hivt := intermediate_value_Icc (neg_le_self hT_nonneg) (hf_cont δ).continuousOn
    exact hivt ⟨h_fnT_nonpos, h_fT_nonneg⟩
  classical
  let t_choice : ℝ → ℝ := fun δ =>
    if h : ∃ t ∈ Set.Icc (-(M * δ ^ 2)) (M * δ ^ 2), f δ t = 0
    then Classical.choose h else 0
  refine ⟨t_choice, ?_, ?_⟩
  · filter_upwards [h_exists_t] with δ hδ
    have h_spec := Classical.choose_spec hδ
    have h_eq : t_choice δ = Classical.choose hδ := by simp only [t_choice, hδ, ↓reduceDIte]
    rw [h_eq]
    exact h_spec.2
  · rw [Asymptotics.isBigO_iff]
    refine ⟨M, ?_⟩
    filter_upwards [h_exists_t] with δ hδ
    have h_spec := Classical.choose_spec hδ
    have h_eq : t_choice δ = Classical.choose hδ := by simp only [t_choice, hδ, ↓reduceDIte]
    have ht_abs : |t_choice δ| ≤ M * δ ^ 2 := by
      rw [h_eq]
      exact abs_le.mpr h_spec.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δ)]
    exact ht_abs

end IsoscelesReflection

end Papers.arxiv_2301_03695
