module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos G. Horváth, "Elementary Constructions
   of conic sections", arXiv:2310.08919 (v1), https://arxiv.org/abs/2310.08919v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08919.ApolloniusConstructions
import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane
import Mathlib.Geometry.Euclidean.Projection

/-!
# Apollonius Circle-Tangency Reductions (PLC, PPC, CCC)

This module formalizes the Remark and Apollonius circle-tangency reductions (PLC, PPC, and CCC)
from Section 3 of Ákos G. Horváth, *Elementary Constructions of conic sections*,
`arXiv:2310.08919v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_08919.apollonius_plc_on_line`: perpendicular-bisector characterization of
  circles centered on a line `t` through `P ∈ t` and tangent to a circle `k`.
* `Papers.arxiv_2310_08919.apollonius_plc_inversion_on_line_counterexample`: concrete
  counterexample showing that inverting `(P, t, k)` in a circle centered at `O ∈ t` through
  `P ∉ t` fixes `P` and maps `t` onto itself as an unbounded line rather than a circle.
* `Papers.arxiv_2310_08919.apollonius_plc_reduction`: general PLC reduction via inversion
  centered at `P ∉ t`, `P ∉ k`, reducing to common tangents of `invertLine P r t` and
  `invertCircle P r k`.
* `Papers.arxiv_2310_08919.apollonius_ppc_on_circle_to_plc_on_line`: reduction of circles
  tangent to `c₁` at a given point `P ∈ c₁` and tangent to `c₂` directly to
  `apollonius_plc_on_line` on the radial line `lineThrough c₁.center P`.
* `Papers.arxiv_2310_08919.apollonius_ppc_reduction`,
  `Papers.arxiv_2310_08919.apollonius_ppc_to_plc_reduction`: Apollonius PPC reductions via
  inversion centered at `P` (to common tangents of two inverted circles) and via inversion
  centered at `O ∈ c₁` (to PLC).
* `Papers.arxiv_2310_08919.IsTangentOfSign`,
  `Papers.arxiv_2310_08919.apollonius_ccc_reduction`: concentric radius-shifting reduction of
  Apollonius's CCC problem to PPC covering all tangency sign combinations (`r ± r₁`,
  `r₂ ± r₁`, `r₃ ± r₁`).
* `Papers.arxiv_2310_08919.apollonius_plc_on_line_nonvacuous`,
  `Papers.arxiv_2310_08919.apollonius_plc_reduction_nonvacuous`,
  `Papers.arxiv_2310_08919.apollonius_ppc_on_circle_to_plc_on_line_nonvacuous`,
  `Papers.arxiv_2310_08919.apollonius_ppc_reduction_nonvacuous`,
  `Papers.arxiv_2310_08919.apollonius_ppc_to_plc_reduction_nonvacuous`,
  `Papers.arxiv_2310_08919.apollonius_ccc_reduction_nonvacuous`: concrete rational
  non-vacuity witnesses.

## Source correspondence

* Remark (`hardconicconstructions_basic.tex`, lines 163–165): `apollonius_plc_on_line`,
  `apollonius_plc_inversion_on_line_counterexample`, `apollonius_plc_reduction`,
  `apollonius_ppc_on_circle_to_plc_on_line`.
* Apollonius PLC/PPC/CCC reductions (`hardconicconstructions_basic.tex`, lines 171–175):
  `apollonius_plc_reduction`, `apollonius_ppc_reduction`, `apollonius_ppc_to_plc_reduction`,
  `apollonius_ccc_reduction`.

## Formalization notes

* Remark (`hardconicconstructions_basic.tex`, line 164, `arXiv:2310.08919v1`): the second
  sentence states that inverting with respect to a circle centered on the given line `t` and
  passing through `P` transforms the PLC problem into two circles with `P` lying on the first
  circle. Because an inversion centered at `O ∈ t` leaves the line `t` invariant as an unbounded
  line rather than mapping it to a circle (and fixes `P` when `P ∉ t` and `r = dist O P`), this
  inversion does not produce two circles (`apollonius_plc_inversion_on_line_counterexample`). We
  formalize both the general PLC reduction via inversion centered at `P`
  (`apollonius_plc_reduction`, reducing to common tangents of `invertLine P r t` and
  `invertCircle P r k`) and the intended specialization from two circles with `P ∈ c₁` to
  `apollonius_plc_on_line` on the radial line `lineThrough c₁.center P`
  (`apollonius_ppc_on_circle_to_plc_on_line`).
-/

namespace Papers.arxiv_2310_08919

open scoped RealInnerProductSpace

public section

private theorem dist_sq_ne_radius_sq {F : Plane} {c : EuclideanGeometry.Sphere Plane}
    (hc : 0 ≤ c.radius) (hF : dist c.center F ≠ c.radius) :
    dist c.center F ^ 2 - c.radius ^ 2 ≠ 0 := by
  intro h0
  exact hF ((sq_eq_sq₀ dist_nonneg hc).mp (sub_eq_zero.mp h0))

private theorem areTangentCircles_symm {s₁ s₂ : EuclideanGeometry.Sphere Plane}
    (h : AreTangentCircles s₁ s₂) : AreTangentCircles s₂ s₁ := by
  rw [areTangentCircles_iff] at h ⊢
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private theorem areTangentCircles_comm (s₁ s₂ : EuclideanGeometry.Sphere Plane) :
    AreTangentCircles s₁ s₂ ↔ AreTangentCircles s₂ s₁ :=
  ⟨areTangentCircles_symm, areTangentCircles_symm⟩

private theorem ncard_inter_eq_one_of_isIntTangent {a b : EuclideanGeometry.Sphere Plane}
    (ha : 0 < a.radius) (hb : 0 < b.radius) (hne : a ≠ b) (h : a.IsIntTangent b) :
    ((a : Set Plane) ∩ (b : Set Plane)).ncard = 1 := by
  rcases h with ⟨p, hp⟩
  rw [Set.ncard_eq_one]
  refine ⟨p, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hp.mem_left, hp.mem_right⟩, ?_⟩⟩
  intro x ⟨hx₁, hx₂⟩
  have hcc_dist := hp.isIntTangent.dist_center
  have hcc_ne : a.center ≠ b.center := by
    intro hcen
    rw [hcen, dist_self] at hcc_dist
    have hrad : a.radius = b.radius := by linarith
    rcases a with ⟨c1, r1⟩; rcases b with ⟨c2, r2⟩
    simp only at hcen hrad
    exact hne (by rw [hcen, hrad])
  have hdiff_pos : 0 < b.radius - a.radius := by
    rw [← hcc_dist]; exact dist_pos.mpr hcc_ne
  have hcc : ‖b.center - a.center‖ = b.radius - a.radius := by
    rw [← dist_eq_norm, dist_comm]; exact hcc_dist
  have hlin : ∀ z : Plane, z ∈ a → z ∈ b →
      b.radius • (z - a.center) - a.radius • (z - b.center) = 0 := by
    intro z hz₁ hz₂
    have hd1 : ‖z - a.center‖ = a.radius := by
      rw [← dist_eq_norm]; exact EuclideanGeometry.mem_sphere.mp hz₁
    have hd2 : ‖z - b.center‖ = b.radius := by
      rw [← dist_eq_norm]; exact EuclideanGeometry.mem_sphere.mp hz₂
    have hin : ⟪z - a.center, z - b.center⟫ = a.radius * b.radius := by
      have hsub : (z - a.center) - (z - b.center) = b.center - a.center := by abel
      have hsq := norm_sub_sq_real (z - a.center) (z - b.center)
      rw [hsub, hcc, hd1, hd2] at hsq
      linarith
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hb, abs_of_pos ha, hd1, hd2,
      real_inner_smul_left, real_inner_smul_right, hin]
    ring
  have hxp : (b.radius - a.radius) • (x - p) = 0 := by
    have h1 := hlin x hx₁ hx₂
    have h2 := hlin p hp.mem_left hp.mem_right
    calc
      (b.radius - a.radius) • (x - p)
          = (b.radius • (x - a.center) - a.radius • (x - b.center)) -
              (b.radius • (p - a.center) - a.radius • (p - b.center)) := by module
      _ = 0 - 0 := by rw [h1, h2]
      _ = 0 := sub_zero 0
  exact sub_eq_zero.mp ((smul_eq_zero.mp hxp).resolve_left hdiff_pos.ne')

private theorem areTangentCircles_invertCircle_iff {O : Plane} {r_inv : ℝ}
    {c k : EuclideanGeometry.Sphere Plane}
    (hr : r_inv ≠ 0) (hc : 0 < c.radius) (hOc : O ∉ c) (hk : 0 < k.radius) (hOk : O ∉ k) :
    AreTangentCircles c k ↔
      AreTangentCircles (invertCircle O r_inv c) (invertCircle O r_inv k) := by
  have hOk_dist : dist k.center O ≠ k.radius := by
    intro h; rw [dist_comm, ← EuclideanGeometry.mem_sphere] at h; exact hOk h
  have hOc_dist : dist c.center O ≠ c.radius := by
    intro h; rw [dist_comm, ← EuclideanGeometry.mem_sphere] at h; exact hOc h
  have step_dir : ∀ {s₁ s₂ : EuclideanGeometry.Sphere Plane},
      0 < s₁.radius → dist s₁.center O ≠ s₁.radius →
      0 < s₂.radius → dist s₂.center O ≠ s₂.radius →
      AreTangentCircles s₁ s₂ →
      AreTangentCircles (invertCircle O r_inv s₁) (invertCircle O r_inv s₂) := by
    intro s₁ s₂ hs₁ hO₁ hs₂ hO₂ htan
    by_cases h_eq : s₁ = s₂
    · subst h_eq
      have hr_nonneg : 0 ≤ (invertCircle O r_inv s₁).radius := by
        rw [invertCircle_radius]; positivity
      obtain ⟨q, hq⟩ := EuclideanGeometry.Sphere.nonempty_iff.mpr hr_nonneg
      rw [areTangentCircles_iff]
      exact Or.inr (Or.inl ⟨q, hq, hq, by simp⟩)
    have hsub_to_tan : ∀ {a b : EuclideanGeometry.Sphere Plane},
        0 < a.radius → 0 < b.radius →
        ((a : Set Plane) ∩ (b : Set Plane)).ncard = 1 →
        AreTangentCircles a b := by
      intro a b ha hb hcard
      rw [Set.ncard_eq_one] at hcard
      rcases hcard with ⟨q, hq⟩
      have hqa : q ∈ a := by
        have : q ∈ (a : Set Plane) ∩ (b : Set Plane) := by rw [hq]; exact Set.mem_singleton q
        exact this.1
      have hqb : q ∈ b := by
        have : q ∈ (a : Set Plane) ∩ (b : Set Plane) := by rw [hq]; exact Set.mem_singleton q
        exact this.2
      by_contra hnot
      have hab : a.center ≠ b.center := by
        intro hcen
        have heq_ab : a = b :=
          (EuclideanGeometry.Sphere.center_eq_iff_eq_of_mem hqa hqb).mp hcen
        rw [heq_ab, areTangentCircles_iff] at hnot
        exact hnot (Or.inr (Or.inl ⟨q, hqb, hqb, by simp⟩))
      set l_ab := lineThrough a.center b.center
      have hl_ab : IsLine l_ab := lineThrough_isLine hab
      have : Nonempty l_ab := hl_ab.nonempty.to_subtype
      set q' := EuclideanGeometry.reflection l_ab q
      have hq'a : q' ∈ a := by
        rw [EuclideanGeometry.mem_sphere, dist_comm,
          EuclideanGeometry.dist_reflection_eq_of_mem l_ab
            (left_mem_lineThrough a.center b.center),
          dist_comm]
        exact EuclideanGeometry.mem_sphere.mp hqa
      have hq'b : q' ∈ b := by
        rw [EuclideanGeometry.mem_sphere, dist_comm,
          EuclideanGeometry.dist_reflection_eq_of_mem l_ab
            (right_mem_lineThrough a.center b.center),
          dist_comm]
        exact EuclideanGeometry.mem_sphere.mp hqb
      have hq'q : q' ≠ q := by
        intro heq
        have hql : q ∈ l_ab := (EuclideanGeometry.reflection_eq_self_iff q).mp heq
        rw [mem_lineThrough_iff] at hql
        rcases hql with ⟨t, htq⟩
        rw [areTangentCircles_iff, EuclideanGeometry.Sphere.isExtTangent_iff_dist_center,
          EuclideanGeometry.Sphere.isIntTangent_iff_dist_center,
          EuclideanGeometry.Sphere.isIntTangent_iff_dist_center] at hnot
        push Not at hnot
        rw [htq, EuclideanGeometry.mem_sphere, dist_lineMap_left, Real.norm_eq_abs] at hqa
        rw [htq, EuclideanGeometry.mem_sphere, dist_lineMap_right, Real.norm_eq_abs] at hqb
        rcases le_total 0 t with ht0 | ht0
        · rcases le_total t 1 with ht1 | ht1
          · rw [abs_of_nonneg ht0] at hqa
            rw [abs_of_nonneg (by linarith)] at hqb
            have hlt := hnot.1 (by nlinarith [dist_pos.mpr hab]) ha.le
            linarith
          · rw [abs_of_nonneg ht0] at hqa
            rw [abs_of_nonpos (by linarith)] at hqb
            have hlt := hnot.2.2 (by rw [dist_comm]; nlinarith [dist_pos.mpr hab]) hb.le
            linarith
        · rw [abs_of_nonpos ht0] at hqa
          rw [abs_of_nonneg (by linarith)] at hqb
          have hlt := hnot.2.1 (by nlinarith [dist_pos.mpr hab]) ha.le
          linarith
      have hq'_in : q' ∈ (a : Set Plane) ∩ (b : Set Plane) := ⟨hq'a, hq'b⟩
      rw [hq, Set.mem_singleton_iff] at hq'_in
      exact hq'q hq'_in
    have hcard_orig : ((s₁ : Set Plane) ∩ (s₂ : Set Plane)).ncard = 1 := by
      rw [areTangentCircles_iff] at htan
      rcases htan with ⟨p, hp⟩ | hint | hint
      · rw [Set.ncard_eq_one]
        refine ⟨p, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hp.mem_left, hp.mem_right⟩, ?_⟩⟩
        intro x ⟨hx₁, hx₂⟩
        have hcc : ‖s₂.center - s₁.center‖ = s₁.radius + s₂.radius := by
          rw [← dist_eq_norm, dist_comm]; exact hp.isExtTangent.dist_center
        have hlin : ∀ z : Plane, z ∈ s₁ → z ∈ s₂ →
            s₂.radius • (z - s₁.center) + s₁.radius • (z - s₂.center) = 0 := by
          intro z hz₁ hz₂
          have hd1 : ‖z - s₁.center‖ = s₁.radius := by
            rw [← dist_eq_norm]; exact EuclideanGeometry.mem_sphere.mp hz₁
          have hd2 : ‖z - s₂.center‖ = s₂.radius := by
            rw [← dist_eq_norm]; exact EuclideanGeometry.mem_sphere.mp hz₂
          have hin : ⟪z - s₁.center, z - s₂.center⟫ = -(s₁.radius * s₂.radius) := by
            have hsub : (z - s₁.center) - (z - s₂.center) = s₂.center - s₁.center := by abel
            have hsq := norm_sub_sq_real (z - s₁.center) (z - s₂.center)
            rw [hsub, hcc, hd1, hd2] at hsq
            linarith
          rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_add_sq_real, norm_smul, norm_smul,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs₂, abs_of_pos hs₁, hd1, hd2,
            real_inner_smul_left, real_inner_smul_right, hin]
          ring
        have hxp : (s₁.radius + s₂.radius) • (x - p) = 0 := by
          have h1 := hlin x hx₁ hx₂
          have h2 := hlin p hp.mem_left hp.mem_right
          calc
            (s₁.radius + s₂.radius) • (x - p)
                = (s₂.radius • (x - s₁.center) + s₁.radius • (x - s₂.center)) -
                    (s₂.radius • (p - s₁.center) + s₁.radius • (p - s₂.center)) := by module
            _ = 0 - 0 := by rw [h1, h2]
            _ = 0 := sub_zero 0
        exact sub_eq_zero.mp ((smul_eq_zero.mp hxp).resolve_left (by positivity))
      · exact ncard_inter_eq_one_of_isIntTangent hs₁ hs₂ h_eq hint
      · rw [Set.inter_comm]
        exact ncard_inter_eq_one_of_isIntTangent hs₂ hs₁ (Ne.symm h_eq) hint
    have himg_inter :
        ((invertCircle O r_inv s₁ : EuclideanGeometry.Sphere Plane) : Set Plane) ∩
          ((invertCircle O r_inv s₂ : EuclideanGeometry.Sphere Plane) : Set Plane) =
          EuclideanGeometry.inversion O r_inv '' ((s₁ : Set Plane) ∩ (s₂ : Set Plane)) := by
      rw [← inversion_circle_not_through_center hr hs₁.le hO₁,
        ← inversion_circle_not_through_center hr hs₂.le hO₂,
        Set.image_inter (EuclideanGeometry.inversion_injective O hr)]
    have hs₁' : 0 < (invertCircle O r_inv s₁).radius := by
      rw [invertCircle_radius]
      exact div_pos (mul_pos (sq_pos_of_ne_zero hr) hs₁)
        (abs_pos.mpr (dist_sq_ne_radius_sq hs₁.le hO₁))
    have hs₂' : 0 < (invertCircle O r_inv s₂).radius := by
      rw [invertCircle_radius]
      exact div_pos (mul_pos (sq_pos_of_ne_zero hr) hs₂)
        (abs_pos.mpr (dist_sq_ne_radius_sq hs₂.le hO₂))
    refine hsub_to_tan hs₁' hs₂' ?_
    rw [himg_inter, Set.ncard_image_of_injective _ (EuclideanGeometry.inversion_injective O hr),
      hcard_orig]
  constructor
  · exact step_dir hc hOc_dist hk hOk_dist
  · intro htan'
    have hc' : 0 < (invertCircle O r_inv c).radius := by
      rw [invertCircle_radius]
      exact div_pos (mul_pos (sq_pos_of_ne_zero hr) hc)
        (abs_pos.mpr (dist_sq_ne_radius_sq hc.le hOc_dist))
    have hk' : 0 < (invertCircle O r_inv k).radius := by
      rw [invertCircle_radius]
      exact div_pos (mul_pos (sq_pos_of_ne_zero hr) hk)
        (abs_pos.mpr (dist_sq_ne_radius_sq hk.le hOk_dist))
    have hOc' : dist (invertCircle O r_inv c).center O ≠ (invertCircle O r_inv c).radius := by
      intro h
      have hmem : O ∈ invertCircle O r_inv c := by
        rw [EuclideanGeometry.mem_sphere, dist_comm]; exact h
      change O ∈ ((invertCircle O r_inv c : EuclideanGeometry.Sphere Plane) : Set Plane) at hmem
      rw [← inversion_circle_not_through_center hr hc.le hOc_dist] at hmem
      rcases hmem with ⟨x, hxc, hxO⟩
      rw [EuclideanGeometry.inversion_eq_center hr] at hxO
      rw [hxO] at hxc
      exact hOc_dist (by rw [dist_comm]; exact EuclideanGeometry.mem_sphere.mp hxc)
    have hOk' : dist (invertCircle O r_inv k).center O ≠ (invertCircle O r_inv k).radius := by
      intro h
      have hmem : O ∈ invertCircle O r_inv k := by
        rw [EuclideanGeometry.mem_sphere, dist_comm]; exact h
      change O ∈ ((invertCircle O r_inv k : EuclideanGeometry.Sphere Plane) : Set Plane) at hmem
      rw [← inversion_circle_not_through_center hr hk.le hOk_dist] at hmem
      rcases hmem with ⟨x, hxk, hxO⟩
      rw [EuclideanGeometry.inversion_eq_center hr] at hxO
      rw [hxO] at hxk
      exact hOk_dist (by rw [dist_comm]; exact EuclideanGeometry.mem_sphere.mp hxk)
    have hback := step_dir hc' hOc' hk' hOk' htan'
    rwa [invertCircle_invertCircle hr hc.le hOc_dist,
      invertCircle_invertCircle hr hk.le hOk_dist] at hback

/-! ### 1. Apollonius PLC Constructions and Reductions -/

/-- **PLC on a line**: Given a line `t` (`IsLine t`) with unit direction `u`, a point `P ∈ t`,
and a circle `k = ⟨K, r⟩` (`0 < r`), a circle `⟨C, dist C P⟩` centered on `t` and passing
through `P` is tangent to `k` if and only if `C` lies on the perpendicular bisector of `K` and
one of the two points `P ± r • u` on `t` at distance `r` from `P`. -/
theorem apollonius_plc_on_line {t : AffineSubspace ℝ Plane} {P u C : Plane}
    {k : EuclideanGeometry.Sphere Plane}
    (ht : IsLine t) (hP : P ∈ t) (hu_dir : u ∈ t.direction) (hu_norm : ‖u‖ = 1)
    (hk : 0 < k.radius) (hC : C ∈ t) :
    AreTangentCircles ⟨C, dist C P⟩ k ↔
      C ∈ AffineSubspace.perpBisector k.center (P + k.radius • u) ∨
        C ∈ AffineSubspace.perpBisector k.center (P - k.radius • u) := by
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  have hspan : ℝ ∙ u = t.direction := by
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hu_dir)
    rw [isLine_iff] at ht
    rw [finrank_span_singleton hu_ne, ht]
  have hCP_dir : C - P ∈ t.direction := AffineSubspace.vsub_mem_direction hC hP
  rw [← hspan, Submodule.mem_span_singleton] at hCP_dir
  rcases hCP_dir with ⟨s, hs⟩
  have hC_eq : C = P + s • u := by
    calc
      C = (C - P) + P := by abel
      _ = s • u + P := by rw [hs]
      _ = P + s • u := add_comm _ _
  have hdCP : dist C P = |s| := by
    rw [hC_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
  have hdQ1 : dist C (P + k.radius • u) = |s - k.radius| := by
    rw [hC_eq, dist_eq_norm]
    have : P + s • u - (P + k.radius • u) = (s - k.radius) • u := by module
    rw [this, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
  have hdQ2 : dist C (P - k.radius • u) = |s + k.radius| := by
    rw [hC_eq, dist_eq_norm]
    have : P + s • u - (P - k.radius • u) = (s + k.radius) • u := by module
    rw [this, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq, AffineSubspace.mem_perpBisector_iff_dist_eq,
    hdQ1, hdQ2, areTangentCircles_iff, EuclideanGeometry.Sphere.isExtTangent_iff_dist_center,
    EuclideanGeometry.Sphere.isIntTangent_iff_dist_center,
    EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
  simp only [hk.le, and_true, hdCP, abs_nonneg]
  have hCk : 0 ≤ dist C k.center := dist_nonneg
  constructor
  · rintro (h | h | h)
    · rcases le_total 0 s with hs0 | hs0
      · right; rw [h, abs_of_nonneg hs0, abs_of_nonneg (by linarith)]
      · left; rw [h, abs_of_nonpos hs0, abs_of_nonpos (by linarith)]; ring
    · rcases le_total 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0] at h
        left; rw [h, abs_of_nonpos (by linarith)]; ring
      · rw [abs_of_nonpos hs0] at h
        right; rw [h, abs_of_nonneg (by linarith)]; ring
    · rw [dist_comm k.center C] at h
      rcases le_total 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0] at h
        left; rw [h, abs_of_nonneg (by linarith)]
      · rw [abs_of_nonpos hs0] at h
        right; rw [h, abs_of_nonpos (by linarith)]; ring
  · rintro (h | h)
    · rcases le_total k.radius s with hsr | hsr
      · rcases le_total 0 s with hs0 | hs0
        · right; right
          rw [dist_comm k.center C, h, abs_of_nonneg (by linarith), abs_of_nonneg hs0]
        · exfalso; linarith
      · rcases le_total 0 s with hs0 | hs0
        · right; left; rw [h, abs_of_nonpos (by linarith), abs_of_nonneg hs0]; ring
        · left; rw [h, abs_of_nonpos (by linarith), abs_of_nonpos hs0]; ring
    · rcases le_total (-k.radius) s with hsr | hsr
      · rcases le_total 0 s with hs0 | hs0
        · left; rw [h, abs_of_nonneg (by linarith), abs_of_nonneg hs0]
        · right; left; rw [h, abs_of_nonneg (by linarith), abs_of_nonpos hs0]; ring
      · rcases le_total 0 s with hs0 | hs0
        · exfalso; linarith
        · right; right
          rw [dist_comm k.center C, h, abs_of_nonpos (by linarith), abs_of_nonpos hs0]; ring

/-- **Counterexample to PLC inversion centered on the line**: For `t` the x-axis, `O = (0, 0) ∈ t`,
`P = (0, 1) ∉ t`, `r = dist O P = 1`, and `k = ⟨(3, 0), 1⟩`, inversion centered at `O` of radius
`r` fixes `P` and maps both `t` and `t \ {O}` onto themselves; in particular, the image of
`t \ {O}` is unbounded and is not contained in (nor equal to) any circle
`s : EuclideanGeometry.Sphere Plane`. -/
theorem apollonius_plc_inversion_on_line_counterexample :
    let t := lineThrough (mkPlane 0 0) (mkPlane 1 0)
    let O := mkPlane 0 0
    let P := mkPlane 0 1
    let r := dist O P
    let k : EuclideanGeometry.Sphere Plane := ⟨mkPlane 3 0, 1⟩
    IsLine t ∧ O ∈ t ∧ P ∉ t ∧ 0 < k.radius ∧ O ∉ k ∧ P ∉ k ∧ r = 1 ∧
      EuclideanGeometry.inversion O r P = P ∧
      EuclideanGeometry.inversion O r '' (t : Set Plane) = (t : Set Plane) ∧
      EuclideanGeometry.inversion O r '' ((t : Set Plane) \ {O}) = (t : Set Plane) \ {O} ∧
      (∀ s : EuclideanGeometry.Sphere Plane,
        ¬ (EuclideanGeometry.inversion O r '' ((t : Set Plane) \ {O}) ⊆ (s : Set Plane))) ∧
      (∀ s : EuclideanGeometry.Sphere Plane,
        EuclideanGeometry.inversion O r '' (t : Set Plane) ≠ (s : Set Plane)) := by
  intro t O P r k
  have ht : IsLine t :=
    lineThrough_isLine (fun h ↦ by have := congrArg (fun p : Plane ↦ p 0) h; norm_num at this)
  have hmem_t : ∀ X : Plane, X ∈ t ↔ X 1 = 0 := by
    intro X; rw [mem_lineThrough_iff]
    exact ⟨fun ⟨_, h⟩ ↦ by rw [h]; simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add],
      fun h1 ↦ ⟨X 0, by ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h1]⟩⟩
  have hO : O ∈ t := left_mem_lineThrough _ _
  have hPt : P ∉ t := by rw [hmem_t]; norm_num [P]
  have hk : 0 < k.radius := by norm_num [k]
  have hdist_sq : ∀ x₁ y₁ x₂ y₂ d : ℝ, 0 ≤ d → (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = d ^ 2 →
      dist (mkPlane x₁ y₁) (mkPlane x₂ y₂) = d := by
    intro x₁ y₁ x₂ y₂ d hd h
    refine (sq_eq_sq₀ dist_nonneg hd).mp ?_; rw [dist_sq_plane_eq]; simpa using h
  have hOk : O ∉ k := by
    rw [EuclideanGeometry.mem_sphere, hdist_sq 0 0 3 0 3 (by norm_num) (by norm_num)]
    norm_num [k]
  have hPk : P ∉ k := by
    rw [EuclideanGeometry.mem_sphere]
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [dist_sq_plane_eq] at hsq
    simp only [P, k, mkPlane_apply_zero, mkPlane_apply_one] at hsq
    norm_num at hsq
  have hr1 : r = 1 := hdist_sq 0 0 0 1 1 (by norm_num) (by norm_num)
  have hr : r ≠ 0 := by rw [hr1]; exact one_ne_zero
  have hfixP : EuclideanGeometry.inversion O r P = P := by
    rw [EuclideanGeometry.inversion_def]
    dsimp only
    rw [dist_comm P O, div_self hr, one_pow, one_smul, vsub_vadd]
  have himg_t : EuclideanGeometry.inversion O r '' (t : Set Plane) = (t : Set Plane) :=
    EuclideanGeometry.image_inversion_affineSubspace_of_mem hr hO
  have himg_diff :
      EuclideanGeometry.inversion O r '' ((t : Set Plane) \ {O}) = (t : Set Plane) \ {O} := by
    rw [Set.image_sdiff (EuclideanGeometry.inversion_injective O hr), himg_t, Set.image_singleton,
      EuclideanGeometry.inversion_self]
  have hnot_sub : ∀ s : EuclideanGeometry.Sphere Plane,
      ¬ (EuclideanGeometry.inversion O r '' ((t : Set Plane) \ {O}) ⊆ (s : Set Plane)) := by
    intro s hsub
    rw [himg_diff] at hsub
    set X : Plane := mkPlane (|s.center 0| + |s.radius| + 2) 0
    have hXt : X ∈ (t : Set Plane) \ {O} := by
      refine ⟨(hmem_t X).mpr (by simp [X]), ?_⟩
      intro hXO
      have h0 := congrArg (fun p : Plane ↦ p 0) hXO
      simp only [X, O, mkPlane_apply_zero] at h0
      linarith [abs_nonneg (s.center 0), abs_nonneg s.radius]
    have hXs : X ∈ s := hsub hXt
    rw [EuclideanGeometry.mem_sphere] at hXs
    have hsq : (X 0 - s.center 0) ^ 2 + (X 1 - s.center 1) ^ 2 = s.radius ^ 2 := by
      rw [← dist_sq_plane_eq, hXs]
    have hbig : |s.radius| + 2 ≤ X 0 - s.center 0 := by
      simp only [X, mkPlane_apply_zero]
      linarith [le_abs_self (s.center 0)]
    have hsq_gt : s.radius ^ 2 < (X 0 - s.center 0) ^ 2 := by
      have h1 : (|s.radius| + 2) ^ 2 ≤ (X 0 - s.center 0) ^ 2 := by
        nlinarith [abs_nonneg s.radius]
      nlinarith [abs_nonneg s.radius, sq_abs s.radius]
    nlinarith [sq_nonneg (X 1 - s.center 1)]
  have hnot_eq : ∀ s : EuclideanGeometry.Sphere Plane,
      EuclideanGeometry.inversion O r '' (t : Set Plane) ≠ (s : Set Plane) := by
    intro s heq
    apply hnot_sub s
    rw [← heq]
    exact Set.image_mono Set.sdiff_subset
  exact ⟨ht, hO, hPt, hk, hOk, hPk, hr1, hfixP, himg_t, himg_diff, hnot_sub, hnot_eq⟩

/-- **Apollonius PLC reduction**: Given a line `t` (`IsLine t`), a point `P ∉ t`, a circle `k`
(`0 < k.radius`, `P ∉ k`), and `r ≠ 0`, a circle `⟨C, dist C P⟩` passing through `P` (`C ≠ P`) is
tangent to both `t` and `k` if and only if the inverted line
`perpBisector P (inversion P r C)` is a common tangent to the two inverted circles
`invertLine P r t` and `invertCircle P r k`. -/
theorem apollonius_plc_reduction {t : AffineSubspace ℝ Plane} {P C : Plane} {r : ℝ}
    {k : EuclideanGeometry.Sphere Plane}
    (ht : IsLine t) (hPt : P ∉ t) (hk : 0 < k.radius) (hPk : P ∉ k)
    (hr : r ≠ 0) (hCP : C ≠ P) :
    have : Nonempty t := ht.nonempty.to_subtype
    ((⟨C, dist C P⟩ : EuclideanGeometry.Sphere Plane).IsTangent t ∧
      AreTangentCircles ⟨C, dist C P⟩ k) ↔
      (invertLine P r t).IsTangent
          (AffineSubspace.perpBisector P (EuclideanGeometry.inversion P r C)) ∧
        (invertCircle P r k).IsTangent
          (AffineSubspace.perpBisector P (EuclideanGeometry.inversion P r C)) := by
  dsimp only
  have : Nonempty t := ht.nonempty.to_subtype
  have hline :
      (⟨C, dist C P⟩ : EuclideanGeometry.Sphere Plane).IsTangent t ↔
        (invertLine P r t).IsTangent
          (AffineSubspace.perpBisector P (EuclideanGeometry.inversion P r C)) := by
    rw [← mem_leadingLineConicLocus_iff]
    exact leadingLineConic_iff_invertLine_isTangent ht hr hCP hPt
  rw [hline, areTangentCircles_focus_iff_invertCircle_isTangent hr hCP hk hPk]

/-- **Reduction of PPC with `P ∈ c₁` to PLC on the radial line**: Given circles `c₁, c₂`
(`0 < c₁.radius`, `0 < c₂.radius`), a point `P`, and any circle `c` tangent to `c₁` at `P`
(externally or internally), the center of `c` lies on the radial line `t = lineThrough c₁.center P`
with `c.radius = dist c.center P`, so tangency of `c` to `c₂` reduces directly via
`apollonius_plc_on_line` to perpendicular bisectors on `t`. -/
theorem apollonius_ppc_on_circle_to_plc_on_line {c₁ c₂ c : EuclideanGeometry.Sphere Plane}
    {P : Plane} (hc₁ : 0 < c₁.radius) (hc₂ : 0 < c₂.radius)
    (htan₁ : c.IsExtTangentAt c₁ P ∨ c.IsIntTangentAt c₁ P ∨ c₁.IsIntTangentAt c P) :
    let t := lineThrough c₁.center P
    let u : Plane := c₁.radius⁻¹ • (P - c₁.center)
    IsLine t ∧ P ∈ c₁ ∧ P ∈ t ∧ u ∈ t.direction ∧ ‖u‖ = 1 ∧
      c.center ∈ t ∧ c.radius = dist c.center P ∧
      (AreTangentCircles c c₂ ↔
        c.center ∈ AffineSubspace.perpBisector c₂.center (P + c₂.radius • u) ∨
          c.center ∈ AffineSubspace.perpBisector c₂.center (P - c₂.radius • u)) := by
  intro t u
  have hPc₁ : P ∈ c₁ := by
    rcases htan₁ with h | h | h
    · exact h.mem_right
    · exact h.mem_right
    · exact h.mem_left
  have hPc : P ∈ c := by
    rcases htan₁ with h | h | h
    · exact h.mem_left
    · exact h.mem_left
    · exact h.mem_right
  have hdPc₁ : dist P c₁.center = c₁.radius := EuclideanGeometry.mem_sphere.mp hPc₁
  have hne : c₁.center ≠ P := by
    intro h; rw [h, dist_self] at hdPc₁; linarith
  have ht : IsLine t := lineThrough_isLine hne
  have hPt : P ∈ t := right_mem_lineThrough _ _
  have hu_dir : u ∈ t.direction := by
    have hsub : P -ᵥ c₁.center ∈ t.direction :=
      AffineSubspace.vsub_mem_direction hPt (left_mem_lineThrough _ _)
    exact Submodule.smul_mem _ _ hsub
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc₁, ← dist_eq_norm, hdPc₁,
      inv_mul_cancel₀ hc₁.ne']
  have hcen_mem : c.center ∈ t := by
    rw [mem_lineThrough_iff]
    rcases htan₁ with h | h | h
    · rcases h.wbtw with ⟨s, ⟨_, _⟩, hs⟩
      have hs1 : s ≠ 1 := by
        intro h1; rw [h1, AffineMap.lineMap_apply_one] at hs; exact hne hs
      have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
      refine ⟨(1 - s)⁻¹, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hs ⊢
      have hdiff : P - c₁.center = (1 - s) • (c.center - c₁.center) := by
        rw [← hs]; module
      rw [hdiff, smul_smul, inv_mul_cancel₀ h1s, one_smul]
      abel
    · rcases h.wbtw with ⟨s, _, hs⟩
      exact ⟨s, hs.symm⟩
    · rcases h.wbtw with ⟨s, ⟨_, _⟩, hs⟩
      have hs1 : s ≠ 1 := by
        intro h1; rw [h1, AffineMap.lineMap_apply_one] at hs; exact hne hs.symm
      have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
      refine ⟨-s / (1 - s), ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hs ⊢
      have hdiff : P - c₁.center = (1 - s) • (P - c.center) := by
        rw [← hs]; module
      have hcc : c.center - c₁.center = (-s / (1 - s)) • (P - c₁.center) := by
        rw [hdiff, smul_smul, div_mul_cancel₀ _ h1s]
        have : c₁.center - c.center = s • (P - c.center) := by
          rw [← hs]; module
        calc
          c.center - c₁.center = -(c₁.center - c.center) := by abel
          _ = -(s • (P - c.center)) := by rw [this]
          _ = (-s) • (P - c.center) := by module
      rw [← hcc]; abel
  have hrad : c.radius = dist c.center P := by
    rw [dist_comm]; exact (EuclideanGeometry.mem_sphere.mp hPc).symm
  have hc_mk : c = ⟨c.center, dist c.center P⟩ := by
    rcases c with ⟨cen, rad⟩
    simp only [EuclideanGeometry.Sphere.mk.injEq, true_and] at hrad ⊢
    exact hrad
  have hiff : AreTangentCircles c c₂ ↔
      c.center ∈ AffineSubspace.perpBisector c₂.center (P + c₂.radius • u) ∨
        c.center ∈ AffineSubspace.perpBisector c₂.center (P - c₂.radius • u) := by
    conv_lhs => rw [hc_mk]
    exact apollonius_plc_on_line ht hPt hu_dir hu_norm hc₂ hcen_mem
  exact ⟨ht, hPc₁, hPt, hu_dir, hu_norm, hcen_mem, hrad, hiff⟩

/-! ### 2. Apollonius PPC Reductions -/

/-- **Apollonius PPC reduction via inversion at `P`**: Given a point `P` and two circles `c₁, c₂`
(`P ∉ c₁`, `P ∉ c₂`), a circle `⟨C, dist C P⟩` passing through `P` (`C ≠ P`) is tangent to `c₁`
and `c₂` if and only if the inverted line `perpBisector P (inversion P r C)` is tangent to both
inverted circles `invertCircle P r c₁` and `invertCircle P r c₂`. -/
theorem apollonius_ppc_reduction {P C : Plane} {r : ℝ}
    {c₁ c₂ : EuclideanGeometry.Sphere Plane}
    (hr : r ≠ 0) (hCP : C ≠ P) (hc₁ : 0 < c₁.radius) (hc₂ : 0 < c₂.radius)
    (hP₁ : P ∉ c₁) (hP₂ : P ∉ c₂) :
    (AreTangentCircles ⟨C, dist C P⟩ c₁ ∧ AreTangentCircles ⟨C, dist C P⟩ c₂) ↔
      (invertCircle P r c₁).IsTangent
          (AffineSubspace.perpBisector P (EuclideanGeometry.inversion P r C)) ∧
        (invertCircle P r c₂).IsTangent
          (AffineSubspace.perpBisector P (EuclideanGeometry.inversion P r C)) := by
  rw [areTangentCircles_focus_iff_invertCircle_isTangent hr hCP hc₁ hP₁,
    areTangentCircles_focus_iff_invertCircle_isTangent hr hCP hc₂ hP₂]

/-- **Apollonius PPC to PLC reduction via inversion at `O ∈ c₁`**: Inverting a point `P` and two
circles `c₁, c₂` in a circle centered at `O ∈ c₁` (`O ≠ P`, `O ∉ c₂`, `r ≠ 0`) transforms any
circle `c` (`0 < c.radius`, `O ∉ c`) through `P` tangent to `c₁` and `c₂` into a circle
`invertCircle O r c` passing through `inversion O r P` and tangent to the inverted line
`perpBisector O (inversion O r c₁.center)` and the inverted circle `invertCircle O r c₂`. -/
theorem apollonius_ppc_to_plc_reduction {O P : Plane} {r : ℝ}
    {c₁ c₂ c : EuclideanGeometry.Sphere Plane}
    (hr : r ≠ 0) (hc₁ : 0 < c₁.radius) (hc₂ : 0 < c₂.radius) (hc : 0 < c.radius)
    (hOc₁ : O ∈ c₁) (hOP : O ≠ P) (hOc₂ : O ∉ c₂) (hOc : O ∉ c) :
    (P ∈ c ∧ AreTangentCircles c c₁ ∧ AreTangentCircles c c₂) ↔
      EuclideanGeometry.inversion O r P ∈ invertCircle O r c ∧
        (invertCircle O r c).IsTangent
          (AffineSubspace.perpBisector O (EuclideanGeometry.inversion O r c₁.center)) ∧
        AreTangentCircles (invertCircle O r c) (invertCircle O r c₂) := by
  have hOc_dist : dist c.center O ≠ c.radius := by
    intro h; rw [dist_comm, ← EuclideanGeometry.mem_sphere] at h; exact hOc h
  have hP_iff : P ∈ c ↔ EuclideanGeometry.inversion O r P ∈ invertCircle O r c :=
    (mem_invertCircle_iff hr hc.le hOc_dist hOP.symm).symm
  have hc₁_rad : c₁.radius = dist c₁.center O := by
    rw [dist_comm]; exact (EuclideanGeometry.mem_sphere.mp hOc₁).symm
  have hc₁_ne : c₁.center ≠ O := by
    intro h; rw [h, dist_self] at hc₁_rad; linarith
  have hc₁_mk : c₁ = ⟨c₁.center, dist c₁.center O⟩ := by
    rcases c₁ with ⟨cen, rad⟩
    simp only [EuclideanGeometry.Sphere.mk.injEq, true_and] at hc₁_rad ⊢
    exact hc₁_rad
  have htan₁_iff :
      AreTangentCircles c c₁ ↔
        (invertCircle O r c).IsTangent
          (AffineSubspace.perpBisector O (EuclideanGeometry.inversion O r c₁.center)) := by
    rw [areTangentCircles_comm]
    conv_lhs => rw [hc₁_mk]
    exact areTangentCircles_focus_iff_invertCircle_isTangent hr hc₁_ne hc hOc
  have htan₂_iff :
      AreTangentCircles c c₂ ↔
        AreTangentCircles (invertCircle O r c) (invertCircle O r c₂) :=
    areTangentCircles_invertCircle_iff hr hc hOc hc₂ hOc₂
  rw [hP_iff, htan₁_iff, htan₂_iff]

/-! ### 3. Complete Apollonius CCC Reduction -/

/-- Signed circle-tangency predicate: `ext = true` selects external tangency
(`c.IsExtTangent s`), while `ext = false` selects internal tangency
(`c.IsIntTangent s ∨ s.IsIntTangent c`). -/
def IsTangentOfSign (ext : Bool) (c s : EuclideanGeometry.Sphere Plane) : Prop :=
  if ext then c.IsExtTangent s else c.IsIntTangent s ∨ s.IsIntTangent c

@[simp]
theorem isTangentOfSign_true (c s : EuclideanGeometry.Sphere Plane) :
    IsTangentOfSign true c s ↔ c.IsExtTangent s := by
  unfold IsTangentOfSign; simp

@[simp]
theorem isTangentOfSign_false (c s : EuclideanGeometry.Sphere Plane) :
    IsTangentOfSign false c s ↔ c.IsIntTangent s ∨ s.IsIntTangent c := by
  unfold IsTangentOfSign; simp

theorem exists_isTangentOfSign_iff (c s : EuclideanGeometry.Sphere Plane) :
    (∃ ext : Bool, IsTangentOfSign ext c s) ↔ AreTangentCircles c s := by
  rw [areTangentCircles_iff]
  constructor
  · rintro ⟨ext, h⟩
    cases ext
    · exact Or.inr ((isTangentOfSign_false c s).mp h)
    · exact Or.inl ((isTangentOfSign_true c s).mp h)
  · rintro (h | h | h)
    · exact ⟨true, (isTangentOfSign_true c s).mpr h⟩
    · exact ⟨false, (isTangentOfSign_false c s).mpr (Or.inl h)⟩
    · exact ⟨false, (isTangentOfSign_false c s).mpr (Or.inr h)⟩

private lemma isTangentOfSign_iff_dist {ext : Bool} {K₁ K₂ : Plane} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    IsTangentOfSign ext ⟨K₁, r₁⟩ ⟨K₂, r₂⟩ ↔
      dist K₁ K₂ = if ext then r₁ + r₂ else |r₁ - r₂| := by
  cases ext
  · rw [isTangentOfSign_false, EuclideanGeometry.Sphere.isIntTangent_iff_dist_center,
      EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
    simp only [Bool.false_eq_true, ↓reduceIte, hr₁, hr₂, and_true, dist_comm K₂ K₁]
    rcases le_total r₁ r₂ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      constructor
      · rintro (h | h)
        · linarith
        · have : dist K₁ K₂ ≥ 0 := dist_nonneg; linarith
      · intro h; left; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      constructor
      · rintro (h | h)
        · have : dist K₁ K₂ ≥ 0 := dist_nonneg; linarith
        · exact h
      · intro h; right; exact h
  · rw [isTangentOfSign_true, EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
    simp only [↓reduceIte, hr₁, hr₂, and_true]

/-- **Complete Apollonius CCC reduction**: For three circles `cᵢ = ⟨Kᵢ, rᵢ⟩` with
`0 < r₁ ≤ r₂ ≤ r₃`, any positive-radius circle `⟨K, r⟩`, and any choice of tangency signs
`s₂, s₃ : Bool` (`true` = external, `false` = internal) with `c₂, c₃`:
1. External tangency with `c₁` reduces via `r ↦ r + r₁` to a circle through `K₁` with shifted
   radii `r₂ ± r₁` and `r₃ ± r₁` (`-` for external, `+` for internal).
2. Internal tangency with `c₁` inside `⟨K, r⟩` (`r₁ ≤ r`) reduces via `r ↦ r - r₁` to a circle
   through `K₁` with shifted radii `r₂ ± r₁` and `r₃ ± r₁` (`+` for external, `-` for internal).
3. Internal tangency with `⟨K, r⟩` inside `c₁` (`r ≤ r₁`) reduces via `r ↦ r₁ - r` to a circle
   through `K₁` with shifted radii `r₂ ± r₁` and `r₃ ± r₁` and inverted tangency signs
   `!s₂, !s₃`. -/
theorem apollonius_ccc_reduction {K₁ K₂ K₃ K : Plane} {r₁ r₂ r₃ r : ℝ}
    (s₂ s₃ : Bool) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) (hr : 0 < r) :
    let r₂_ext := if s₂ then r₂ - r₁ else r₂ + r₁
    let r₃_ext := if s₃ then r₃ - r₁ else r₃ + r₁
    let r₂_int := if s₂ then r₂ + r₁ else r₂ - r₁
    let r₃_int := if s₃ then r₃ + r₁ else r₃ - r₁
    (((⟨K, r⟩ : EuclideanGeometry.Sphere Plane).IsExtTangent ⟨K₁, r₁⟩ ∧
        IsTangentOfSign s₂ ⟨K, r⟩ ⟨K₂, r₂⟩ ∧ IsTangentOfSign s₃ ⟨K, r⟩ ⟨K₃, r₃⟩) ↔
      (K₁ ∈ (⟨K, r + r₁⟩ : EuclideanGeometry.Sphere Plane) ∧
        IsTangentOfSign s₂ ⟨K, r + r₁⟩ ⟨K₂, r₂_ext⟩ ∧
        IsTangentOfSign s₃ ⟨K, r + r₁⟩ ⟨K₃, r₃_ext⟩)) ∧
    (r₁ ≤ r →
      (((⟨K₁, r₁⟩ : EuclideanGeometry.Sphere Plane).IsIntTangent ⟨K, r⟩ ∧
          IsTangentOfSign s₂ ⟨K, r⟩ ⟨K₂, r₂⟩ ∧ IsTangentOfSign s₃ ⟨K, r⟩ ⟨K₃, r₃⟩) ↔
        (K₁ ∈ (⟨K, r - r₁⟩ : EuclideanGeometry.Sphere Plane) ∧
          IsTangentOfSign s₂ ⟨K, r - r₁⟩ ⟨K₂, r₂_int⟩ ∧
          IsTangentOfSign s₃ ⟨K, r - r₁⟩ ⟨K₃, r₃_int⟩))) ∧
    (r ≤ r₁ →
      (((⟨K, r⟩ : EuclideanGeometry.Sphere Plane).IsIntTangent ⟨K₁, r₁⟩ ∧
          IsTangentOfSign s₂ ⟨K, r⟩ ⟨K₂, r₂⟩ ∧ IsTangentOfSign s₃ ⟨K, r⟩ ⟨K₃, r₃⟩) ↔
        (K₁ ∈ (⟨K, r₁ - r⟩ : EuclideanGeometry.Sphere Plane) ∧
          IsTangentOfSign (!s₂) ⟨K, r₁ - r⟩ ⟨K₂, r₂_int⟩ ∧
          IsTangentOfSign (!s₃) ⟨K, r₁ - r⟩ ⟨K₃, r₃_int⟩))) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  have hr₃ : 0 < r₃ := lt_of_lt_of_le hr₂ hr₂₃
  have hshift_ext : ∀ {Kj : Plane} {rj : ℝ} (s : Bool), r₁ ≤ rj →
      (IsTangentOfSign s ⟨K, r⟩ ⟨Kj, rj⟩ ↔
        IsTangentOfSign s ⟨K, r + r₁⟩ ⟨Kj, if s then rj - r₁ else rj + r₁⟩) := by
    intro Kj rj s hrj
    have hrj_pos : 0 < rj := lt_of_lt_of_le hr₁ hrj
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [isTangentOfSign_iff_dist hr.le hrj_pos.le,
        isTangentOfSign_iff_dist (by linarith) (by linarith)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have : r + r₁ - (rj + r₁) = r - rj := by ring
      rw [this]
    · simp only [↓reduceIte]
      rw [isTangentOfSign_iff_dist hr.le hrj_pos.le,
        isTangentOfSign_iff_dist (by linarith) (by linarith)]
      simp only [↓reduceIte]
      have : r + r₁ + (rj - r₁) = r + rj := by ring
      rw [this]
  have hshift_int_ge : ∀ {Kj : Plane} {rj : ℝ} (s : Bool), r₁ ≤ r → r₁ ≤ rj →
      (IsTangentOfSign s ⟨K, r⟩ ⟨Kj, rj⟩ ↔
        IsTangentOfSign s ⟨K, r - r₁⟩ ⟨Kj, if s then rj + r₁ else rj - r₁⟩) := by
    intro Kj rj s hrr₁ hrj
    have hrj_pos : 0 < rj := lt_of_lt_of_le hr₁ hrj
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [isTangentOfSign_iff_dist hr.le hrj_pos.le,
        isTangentOfSign_iff_dist (by linarith) (by linarith)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have : r - r₁ - (rj - r₁) = r - rj := by ring
      rw [this]
    · simp only [↓reduceIte]
      rw [isTangentOfSign_iff_dist hr.le hrj_pos.le,
        isTangentOfSign_iff_dist (by linarith) (by linarith)]
      simp only [↓reduceIte]
      have : r - r₁ + (rj + r₁) = r + rj := by ring
      rw [this]
  have hshift_int_le : ∀ {Kj : Plane} {rj : ℝ} (s : Bool), r ≤ r₁ → r₁ ≤ rj →
      (IsTangentOfSign s ⟨K, r⟩ ⟨Kj, rj⟩ ↔
        IsTangentOfSign (!s) ⟨K, r₁ - r⟩ ⟨Kj, if s then rj + r₁ else rj - r₁⟩) := by
    intro Kj rj s hrr₁ hrj
    have hrj_pos : 0 < rj := lt_of_lt_of_le hr₁ hrj
    cases s
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      rw [isTangentOfSign_iff_dist hr.le hrj_pos.le,
        isTangentOfSign_iff_dist (by linarith) (by linarith)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_nonpos (by linarith)]
      have : -(r - rj) = r₁ - r + (rj - r₁) := by ring
      rw [this]
    · simp only [Bool.not_true, ↓reduceIte]
      rw [isTangentOfSign_iff_dist hr.le hrj_pos.le,
        isTangentOfSign_iff_dist (by linarith) (by linarith)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have : r₁ - r - (rj + r₁) = -(r + rj) := by ring
      rw [this, abs_neg, abs_of_pos (by linarith)]
  refine ⟨?_, fun hrr₁ ↦ ?_, fun hrr₁ ↦ ?_⟩
  · rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center, EuclideanGeometry.mem_sphere,
      dist_comm K₁ K, hshift_ext s₂ hr₁₂, hshift_ext s₃ (le_trans hr₁₂ hr₂₃)]
    simp only [hr.le, hr₁.le, and_true]
  · rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center, EuclideanGeometry.mem_sphere,
      hshift_int_ge s₂ hrr₁ hr₁₂, hshift_int_ge s₃ hrr₁ (le_trans hr₁₂ hr₂₃)]
    simp only [hr.le, hr₁.le, and_true]
  · rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center, EuclideanGeometry.mem_sphere,
      dist_comm K₁ K, hshift_int_le s₂ hrr₁ hr₁₂, hshift_int_le s₃ hrr₁ (le_trans hr₁₂ hr₂₃)]
    simp only [hr.le, hr₁.le, and_true]

/-! ### 4. Non-vacuity Witnesses -/

private lemma dist_mkPlane_eq {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    dist (mkPlane x₁ y₁) (mkPlane x₂ y₂) = r := by
  refine (sq_eq_sq₀ dist_nonneg hr).mp ?_; rw [dist_sq_plane_eq]; simpa using h

private lemma xAxis_isLine : IsLine (lineThrough (mkPlane 0 0) (mkPlane 1 0)) :=
  lineThrough_isLine (fun h ↦ by have := congrArg (fun p : Plane ↦ p 0) h; norm_num at this)

private lemma mem_xAxis_iff (X : Plane) :
    X ∈ lineThrough (mkPlane 0 0) (mkPlane 1 0) ↔ X 1 = 0 := by
  rw [mem_lineThrough_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by rw [h]; simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add],
    fun h1 ↦ ⟨X 0, by ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h1]⟩⟩

private lemma infDist_xAxis (x y : ℝ) :
    have : Nonempty (lineThrough (mkPlane 0 0) (mkPlane 1 0)) :=
      xAxis_isLine.nonempty.to_subtype
    Metric.infDist (mkPlane x y) (lineThrough (mkPlane 0 0) (mkPlane 1 0)) = |y| := by
  have : Nonempty (lineThrough (mkPlane 0 0) (mkPlane 1 0)) :=
    xAxis_isLine.nonempty.to_subtype
  apply le_antisymm
  · calc
      Metric.infDist (mkPlane x y) (lineThrough (mkPlane 0 0) (mkPlane 1 0))
          ≤ dist (mkPlane x y) (mkPlane x 0) :=
            Metric.infDist_le_dist_of_mem ((mem_xAxis_iff _).mpr (by simp))
      _ = |y| := dist_mkPlane_eq (abs_nonneg y) (by simp [sq_abs])
  · rw [Metric.le_infDist ⟨mkPlane x 0, (mem_xAxis_iff _).mpr (by simp)⟩]
    intro q hq
    have hq1 : q 1 = 0 := (mem_xAxis_iff q).mp hq
    refine (sq_le_sq₀ (abs_nonneg y) dist_nonneg).mp ?_
    rw [dist_sq_plane_eq, sq_abs]
    simp only [mkPlane_apply_zero, mkPlane_apply_one, hq1, sub_zero]
    nlinarith [sq_nonneg (x - q 0)]

/-- Concrete rational non-vacuity witness for `apollonius_plc_on_line` on the x-axis with
`P = (0, 0)`, `u = (1, 0)`, `k = ⟨(0, 4), 2⟩`, and `C = (3, 0)`. -/
theorem apollonius_plc_on_line_nonvacuous :
    let t := lineThrough (mkPlane 0 0) (mkPlane 1 0)
    let P := mkPlane 0 0
    let u := mkPlane 1 0
    let C := mkPlane 3 0
    let k : EuclideanGeometry.Sphere Plane := ⟨mkPlane 0 4, 2⟩
    IsLine t ∧ P ∈ t ∧ u ∈ t.direction ∧ ‖u‖ = 1 ∧ 0 < k.radius ∧ C ∈ t ∧
      AreTangentCircles ⟨C, dist C P⟩ k ∧
      (C ∈ AffineSubspace.perpBisector k.center (P + k.radius • u) ∨
        C ∈ AffineSubspace.perpBisector k.center (P - k.radius • u)) := by
  intro t P u C k
  have hP : P ∈ t := left_mem_lineThrough _ _
  have hu_dir : u ∈ t.direction := by
    have h1 : mkPlane 1 0 ∈ t := right_mem_lineThrough _ _
    have hsub : mkPlane 1 0 -ᵥ mkPlane 0 0 = u := by ext <;> simp [vsub_eq_sub, u]
    rw [← hsub]; exact AffineSubspace.vsub_mem_direction h1 hP
  have hu_norm : ‖u‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_sq_plane_eq]; simp [u]
  have hk : 0 < k.radius := by norm_num [k]
  have hC : C ∈ t := (mem_xAxis_iff _).mpr (by simp [C])
  have htan : AreTangentCircles ⟨C, dist C P⟩ k := by
    rw [areTangentCircles_iff]; left
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
    refine ⟨?_, dist_nonneg, hk.le⟩
    dsimp only [k]
    rw [dist_mkPlane_eq (r := 5) (by norm_num) (by norm_num),
      dist_mkPlane_eq (r := 3) (by norm_num) (by norm_num)]
    norm_num
  have hbis := (apollonius_plc_on_line xAxis_isLine hP hu_dir hu_norm hk hC).mp htan
  exact ⟨xAxis_isLine, hP, hu_dir, hu_norm, hk, hC, htan, hbis⟩

/-- Concrete rational non-vacuity witness for `apollonius_plc_reduction` with `t` the x-axis,
`P = (0, 2) ∉ t`, `C = (4, 5)`, `k = ⟨(4, 12), 2⟩`, and inversion radius `r = 1`. -/
theorem apollonius_plc_reduction_nonvacuous :
    let t := lineThrough (mkPlane 0 0) (mkPlane 1 0)
    let P := mkPlane 0 2
    let C := mkPlane 4 5
    let k : EuclideanGeometry.Sphere Plane := ⟨mkPlane 4 12, 2⟩
    ∃ (ht : IsLine t),
      have : Nonempty t := ht.nonempty.to_subtype
      P ∉ t ∧ 0 < k.radius ∧ P ∉ k ∧ (1 : ℝ) ≠ 0 ∧ C ≠ P ∧
        (invertLine P 1 t).IsTangent
          (AffineSubspace.perpBisector P (EuclideanGeometry.inversion P 1 C)) ∧
        (invertCircle P 1 k).IsTangent
          (AffineSubspace.perpBisector P (EuclideanGeometry.inversion P 1 C)) := by
  intro t P C k
  refine ⟨xAxis_isLine, ?_⟩
  have : Nonempty t := xAxis_isLine.nonempty.to_subtype
  have hPt : P ∉ t := by rw [mem_xAxis_iff]; norm_num [P]
  have hk : 0 < k.radius := by norm_num [k]
  have hPk : P ∉ k := by
    rw [EuclideanGeometry.mem_sphere]
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [dist_sq_plane_eq] at hsq
    simp only [P, k, mkPlane_apply_zero, mkPlane_apply_one] at hsq
    norm_num at hsq
  have hCP : C ≠ P := fun h ↦ by have := congrArg (fun p : Plane ↦ p 0) h; norm_num [C, P] at this
  have hdCP : dist C P = 5 := dist_mkPlane_eq (by norm_num) (by norm_num)
  have htan_t : (⟨C, dist C P⟩ : EuclideanGeometry.Sphere Plane).IsTangent t := by
    rw [← EuclideanGeometry.Sphere.infDist_eq_radius_iff_isTangent]
    dsimp only [C, t]
    rw [infDist_xAxis 4 5, hdCP]
    norm_num
  have htan_k : AreTangentCircles ⟨C, dist C P⟩ k := by
    rw [areTangentCircles_iff]; left
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
    refine ⟨?_, dist_nonneg, hk.le⟩
    dsimp only [k]
    rw [hdCP, dist_mkPlane_eq (r := 7) (by norm_num) (by norm_num)]
    norm_num
  have hres := (apollonius_plc_reduction xAxis_isLine hPt hk hPk one_ne_zero hCP).mp
    ⟨htan_t, htan_k⟩
  exact ⟨hPt, hk, hPk, one_ne_zero, hCP, hres.1, hres.2⟩

/-- Concrete rational non-vacuity witness for `apollonius_ppc_on_circle_to_plc_on_line` with
`c₁ = ⟨(-2, 0), 2⟩`, `P = (0, 0) ∈ c₁`, `c = ⟨(3, 0), 3⟩`, and `c₂ = ⟨(0, 4), 2⟩`. -/
theorem apollonius_ppc_on_circle_to_plc_on_line_nonvacuous :
    let c₁ : EuclideanGeometry.Sphere Plane := ⟨mkPlane (-2) 0, 2⟩
    let c₂ : EuclideanGeometry.Sphere Plane := ⟨mkPlane 0 4, 2⟩
    let c : EuclideanGeometry.Sphere Plane := ⟨mkPlane 3 0, 3⟩
    let P := mkPlane 0 0
    let u : Plane := c₁.radius⁻¹ • (P - c₁.center)
    0 < c₁.radius ∧ 0 < c₂.radius ∧ 0 < c.radius ∧
      c.IsExtTangentAt c₁ P ∧ AreTangentCircles c c₂ ∧
      c.center ∈ lineThrough c₁.center P ∧ c.radius = dist c.center P ∧
      (c.center ∈ AffineSubspace.perpBisector c₂.center (P + c₂.radius • u) ∨
        c.center ∈ AffineSubspace.perpBisector c₂.center (P - c₂.radius • u)) := by
  intro c₁ c₂ c P u
  have hc₁ : 0 < c₁.radius := by norm_num [c₁]
  have hc₂ : 0 < c₂.radius := by norm_num [c₂]
  have hc : 0 < c.radius := by norm_num [c]
  have htan₁ : c.IsExtTangentAt c₁ P := by
    refine ⟨?_, ?_, ?_⟩
    · rw [EuclideanGeometry.mem_sphere]
      exact dist_mkPlane_eq (by norm_num) (by norm_num)
    · rw [EuclideanGeometry.mem_sphere]
      exact dist_mkPlane_eq (by norm_num) (by norm_num)
    · refine ⟨3 / 5, ⟨by norm_num, by norm_num⟩, ?_⟩
      apply plane_ext
      · simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, c, c₁, P]; norm_num
      · simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, c, c₁, P]
  have htan₂ : AreTangentCircles c c₂ := by
    rw [areTangentCircles_iff]; left
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
    exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), hc.le, hc₂.le⟩
  have hred := apollonius_ppc_on_circle_to_plc_on_line (c₂ := c₂) hc₁ hc₂ (Or.inl htan₁)
  exact ⟨hc₁, hc₂, hc, htan₁, htan₂, hred.2.2.2.2.2.1, hred.2.2.2.2.2.2.1,
    hred.2.2.2.2.2.2.2.mp htan₂⟩

/-- Concrete rational non-vacuity witness for `apollonius_ppc_reduction` with `P = (0, 5)`,
`C = (0, 0)`, `c₁ = ⟨(7, 0), 2⟩`, `c₂ = ⟨(-8, 0), 3⟩`, and inversion radius `r = 1`. -/
theorem apollonius_ppc_reduction_nonvacuous :
    let P := mkPlane 0 5
    let C := mkPlane 0 0
    let c₁ : EuclideanGeometry.Sphere Plane := ⟨mkPlane 7 0, 2⟩
    let c₂ : EuclideanGeometry.Sphere Plane := ⟨mkPlane (-8) 0, 3⟩
    (1 : ℝ) ≠ 0 ∧ C ≠ P ∧ 0 < c₁.radius ∧ 0 < c₂.radius ∧ P ∉ c₁ ∧ P ∉ c₂ ∧
      (invertCircle P 1 c₁).IsTangent
        (AffineSubspace.perpBisector P (EuclideanGeometry.inversion P 1 C)) ∧
      (invertCircle P 1 c₂).IsTangent
        (AffineSubspace.perpBisector P (EuclideanGeometry.inversion P 1 C)) := by
  intro P C c₁ c₂
  have hCP : C ≠ P := fun h ↦ by have := congrArg (fun p : Plane ↦ p 1) h; norm_num [C, P] at this
  have hc₁ : 0 < c₁.radius := by norm_num [c₁]
  have hc₂ : 0 < c₂.radius := by norm_num [c₂]
  have hP₁ : P ∉ c₁ := by
    rw [EuclideanGeometry.mem_sphere]
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [dist_sq_plane_eq] at hsq
    simp only [P, c₁, mkPlane_apply_zero, mkPlane_apply_one] at hsq
    norm_num at hsq
  have hP₂ : P ∉ c₂ := by
    rw [EuclideanGeometry.mem_sphere]
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [dist_sq_plane_eq] at hsq
    simp only [P, c₂, mkPlane_apply_zero, mkPlane_apply_one] at hsq
    norm_num at hsq
  have hdCP : dist C P = 5 := dist_mkPlane_eq (by norm_num) (by norm_num)
  have htan₁ : AreTangentCircles ⟨C, dist C P⟩ c₁ := by
    rw [areTangentCircles_iff]; left
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
    refine ⟨?_, dist_nonneg, hc₁.le⟩
    dsimp only [c₁]; rw [hdCP, dist_mkPlane_eq (r := 7) (by norm_num) (by norm_num)]; norm_num
  have htan₂ : AreTangentCircles ⟨C, dist C P⟩ c₂ := by
    rw [areTangentCircles_iff]; left
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
    refine ⟨?_, dist_nonneg, hc₂.le⟩
    dsimp only [c₂]; rw [hdCP, dist_mkPlane_eq (r := 8) (by norm_num) (by norm_num)]; norm_num
  have hres := (apollonius_ppc_reduction one_ne_zero hCP hc₁ hc₂ hP₁ hP₂).mp ⟨htan₁, htan₂⟩
  exact ⟨one_ne_zero, hCP, hc₁, hc₂, hP₁, hP₂, hres.1, hres.2⟩

/-- Concrete rational non-vacuity witness for `apollonius_ppc_to_plc_reduction` with
`c = ⟨(0, 0), 5⟩`, `P = (0, 5) ∈ c`, `c₁ = ⟨(7, 0), 2⟩`, `O = (9, 0) ∈ c₁`,
`c₂ = ⟨(-8, 0), 3⟩`, and inversion radius `r = 1`. -/
theorem apollonius_ppc_to_plc_reduction_nonvacuous :
    let O := mkPlane 9 0
    let P := mkPlane 0 5
    let c₁ : EuclideanGeometry.Sphere Plane := ⟨mkPlane 7 0, 2⟩
    let c₂ : EuclideanGeometry.Sphere Plane := ⟨mkPlane (-8) 0, 3⟩
    let c : EuclideanGeometry.Sphere Plane := ⟨mkPlane 0 0, 5⟩
    (1 : ℝ) ≠ 0 ∧ 0 < c₁.radius ∧ 0 < c₂.radius ∧ 0 < c.radius ∧
      O ∈ c₁ ∧ O ≠ P ∧ O ∉ c₂ ∧ O ∉ c ∧
      EuclideanGeometry.inversion O 1 P ∈ invertCircle O 1 c ∧
      (invertCircle O 1 c).IsTangent
        (AffineSubspace.perpBisector O (EuclideanGeometry.inversion O 1 c₁.center)) ∧
      AreTangentCircles (invertCircle O 1 c) (invertCircle O 1 c₂) := by
  intro O P c₁ c₂ c
  have hc₁ : 0 < c₁.radius := by norm_num [c₁]
  have hc₂ : 0 < c₂.radius := by norm_num [c₂]
  have hc : 0 < c.radius := by norm_num [c]
  have hOc₁ : O ∈ c₁ := by
    rw [EuclideanGeometry.mem_sphere]
    exact dist_mkPlane_eq (by norm_num) (by norm_num)
  have hOP : O ≠ P := fun h ↦ by have := congrArg (fun p : Plane ↦ p 0) h; norm_num [O, P] at this
  have hOc₂ : O ∉ c₂ := by
    rw [EuclideanGeometry.mem_sphere, dist_mkPlane_eq (r := 17) (by norm_num) (by norm_num)]
    norm_num [c₂]
  have hOc : O ∉ c := by
    rw [EuclideanGeometry.mem_sphere, dist_mkPlane_eq (r := 9) (by norm_num) (by norm_num)]
    norm_num [c]
  have hPc : P ∈ c := by
    rw [EuclideanGeometry.mem_sphere]
    exact dist_mkPlane_eq (by norm_num) (by norm_num)
  have htan₁ : AreTangentCircles c c₁ := by
    rw [areTangentCircles_iff]; left
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
    exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), hc.le, hc₁.le⟩
  have htan₂ : AreTangentCircles c c₂ := by
    rw [areTangentCircles_iff]; left
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
    exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), hc.le, hc₂.le⟩
  have hres := (apollonius_ppc_to_plc_reduction one_ne_zero hc₁ hc₂ hc hOc₁ hOP hOc₂ hOc).mp
    ⟨hPc, htan₁, htan₂⟩
  exact ⟨one_ne_zero, hc₁, hc₂, hc, hOc₁, hOP, hOc₂, hOc, hres.1, hres.2.1, hres.2.2⟩

/-- Concrete rational non-vacuity witness for `apollonius_ccc_reduction` exercising pure external,
pure internal, mixed external/internal (`r + r₁` with `r₂ - r₁` and `r₃ + r₁`), and small-radius
internal (`r ≤ r₁`, `r₁ - r` with `r₂ + r₁` and `r₃ - r₁`) tangency sign combinations. -/
theorem apollonius_ccc_reduction_nonvacuous :
    let K := mkPlane 0 0
    (mkPlane 5 0 ∈ (⟨K, 4 + 1⟩ : EuclideanGeometry.Sphere Plane) ∧
      IsTangentOfSign true ⟨K, 4 + 1⟩ ⟨mkPlane 0 6, 2 - 1⟩ ∧
      IsTangentOfSign true ⟨K, 4 + 1⟩ ⟨mkPlane (-7) 0, 3 - 1⟩) ∧
    (mkPlane 9 0 ∈ (⟨K, 10 - 1⟩ : EuclideanGeometry.Sphere Plane) ∧
      IsTangentOfSign false ⟨K, 10 - 1⟩ ⟨mkPlane 0 8, 2 - 1⟩ ∧
      IsTangentOfSign false ⟨K, 10 - 1⟩ ⟨mkPlane (-7) 0, 3 - 1⟩) ∧
    (mkPlane 5 0 ∈ (⟨K, 4 + 1⟩ : EuclideanGeometry.Sphere Plane) ∧
      IsTangentOfSign true ⟨K, 4 + 1⟩ ⟨mkPlane 0 6, 2 - 1⟩ ∧
      IsTangentOfSign false ⟨K, 4 + 1⟩ ⟨mkPlane (-1) 0, 3 + 1⟩) ∧
    (mkPlane 1 0 ∈ (⟨K, 2 - 1⟩ : EuclideanGeometry.Sphere Plane) ∧
      IsTangentOfSign false ⟨K, 2 - 1⟩ ⟨mkPlane 0 4, 3 + 2⟩ ∧
      IsTangentOfSign true ⟨K, 2 - 1⟩ ⟨mkPlane (-4) 0, 5 - 2⟩) := by
  intro K
  have h1 := (apollonius_ccc_reduction (K₁ := mkPlane 5 0) (K₂ := mkPlane 0 6)
    (K₃ := mkPlane (-7) 0) (K := K) (r₁ := 1) (r₂ := 2) (r₃ := 3) (r := 4)
    true true (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.mp
    ⟨by rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
        exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), by norm_num, by norm_num⟩,
      by rw [isTangentOfSign_true, EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
         exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), by norm_num, by norm_num⟩,
      by rw [isTangentOfSign_true, EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
         exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), by norm_num, by norm_num⟩⟩
  have h2 := ((apollonius_ccc_reduction (K₁ := mkPlane 9 0) (K₂ := mkPlane 0 8)
    (K₃ := mkPlane (-7) 0) (K := K) (r₁ := 1) (r₂ := 2) (r₃ := 3) (r := 10)
    false false (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 (by norm_num)).mp
    ⟨by rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
        exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), by norm_num, by norm_num⟩,
      by rw [isTangentOfSign_false]; right
         rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
         exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), by norm_num, by norm_num⟩,
      by rw [isTangentOfSign_false]; right
         rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
         exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), by norm_num, by norm_num⟩⟩
  have h3 := (apollonius_ccc_reduction (K₁ := mkPlane 5 0) (K₂ := mkPlane 0 6)
    (K₃ := mkPlane (-1) 0) (K := K) (r₁ := 1) (r₂ := 2) (r₃ := 3) (r := 4)
    true false (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.mp
    ⟨by rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
        exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), by norm_num, by norm_num⟩,
      by rw [isTangentOfSign_true, EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
         exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), by norm_num, by norm_num⟩,
      by rw [isTangentOfSign_false]; right
         rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
         exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), by norm_num, by norm_num⟩⟩
  have h4 := ((apollonius_ccc_reduction (K₁ := mkPlane 1 0) (K₂ := mkPlane 0 4)
    (K₃ := mkPlane (-4) 0) (K := K) (r₁ := 2) (r₂ := 3) (r₃ := 5) (r := 1)
    true false (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2 (by norm_num)).mp
    ⟨by rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
        exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), by norm_num, by norm_num⟩,
      by rw [isTangentOfSign_true, EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
         exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), by norm_num, by norm_num⟩,
      by rw [isTangentOfSign_false]; left
         rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
         exact ⟨dist_mkPlane_eq (by norm_num) (by norm_num), by norm_num, by norm_num⟩⟩
  exact ⟨h1, h2, h3, h4⟩

end

end Papers.arxiv_2310_08919
