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

public import Papers.arxiv_2310_08919.InversionConstructions
import Mathlib.Geometry.Euclidean.Projection

/-!
# Tangency, Homothety, and Apollonius PLL/LLL Constructions

This module formalizes Subsection 3.2 (*Conic section with a focus, two points and a tangent*),
Apollonius's PLL homothety construction, and the elementary four-circle Apollonius LLL
construction of Section 3 of Ákos G. Horváth, *Elementary Constructions of conic sections*,
`arXiv:2310.08919v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_08919.tangent_leadingCircleConic_iff_reflection_mem`,
  `Papers.arxiv_2310_08919.tangent_leadingLineConic_iff_reflection_mem`: characterization of
  tangent lines to central conics and parabolas via focal reflection.
* `Papers.arxiv_2310_08919.conic_from_focus_two_points_and_tangent`,
  `Papers.arxiv_2310_08919.conic_from_focus_two_points_and_tangent_line`: reduction of
  constructing a central conic or parabola from a focus, two points, and a tangent to two lines
  and a point via inversion at the focus.
* `Papers.arxiv_2310_08919.homothety_preserves_line_and_tangency`,
  `Papers.arxiv_2310_08919.apollonius_pll_homothety`,
  `Papers.arxiv_2310_08919.apollonius_pll_intersecting`: Apollonius's PLL construction by
  homothety for two intersecting lines and a point.
* `Papers.arxiv_2310_08919.apollonius_lll_four_circles`: existence of the four pairwise
  distinct tritangent circles (incircle and three excircles) of a non-degenerate triangle
  (Apollonius's LLL problem).
* `Papers.arxiv_2310_08919.tangent_leadingCircleConic_iff_reflection_mem_nonvacuous`,
  `Papers.arxiv_2310_08919.tangent_leadingLineConic_iff_reflection_mem_nonvacuous`,
  `Papers.arxiv_2310_08919.conic_from_focus_two_points_and_tangent_nonvacuous`,
  `Papers.arxiv_2310_08919.conic_from_focus_two_points_and_tangent_line_nonvacuous`,
  `Papers.arxiv_2310_08919.apollonius_lll_four_circles_nonvacuous`: concrete rational
  non-vacuity witnesses.

## Source correspondence

* Subsection 3.1 & Section 3 (`hardconicconstructions_basic.tex`, lines 139, 169, 174):
  `apollonius_lll_four_circles`.
* Subsection 3.2 (`hardconicconstructions_basic.tex`, lines 153–161, 170,
  `fig:twopointsandatangent`): `tangent_leadingCircleConic_iff_reflection_mem`,
  `tangent_leadingLineConic_iff_reflection_mem`, `conic_from_focus_two_points_and_tangent`,
  `conic_from_focus_two_points_and_tangent_line`, `homothety_preserves_line_and_tangency`,
  `apollonius_pll_homothety`, `apollonius_pll_intersecting`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2310_08919

open scoped RealInnerProductSpace

public section

private theorem infDist_eq_dist_affineProj {l : AffineSubspace ℝ Plane} [Nonempty l] (X : Plane) :
    Metric.infDist X l = dist X (affineProj l X) := by
  apply le_antisymm
  · exact Metric.infDist_le_dist_of_mem (affineProj_mem l X)
  · rw [Metric.le_infDist ⟨affineProj l X, affineProj_mem l X⟩]
    intro y hy
    have hdir : y - affineProj l X ∈ l.direction :=
      AffineSubspace.vsub_mem_direction hy (affineProj_mem l X)
    have horth : X - affineProj l X ∈ l.directionᗮ :=
      sub_affineProj_mem_orthogonal l X
    have hinner : ⟪X - affineProj l X, y - affineProj l X⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal l.direction (X - affineProj l X)).mp horth
        (y - affineProj l X) hdir
    have hsub : X - y = (X - affineProj l X) - (y - affineProj l X) := by abel
    have hpyth : dist X y ^ 2 = dist X (affineProj l X) ^ 2 + dist y (affineProj l X) ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hsub, norm_sub_sq_real, hinner]
      ring
    have hsq : dist X (affineProj l X) ^ 2 ≤ dist X y ^ 2 := by
      nlinarith [sq_nonneg (dist y (affineProj l X))]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq

/-! ### 4. Subsection 3.2: Conic Section with a Focus, Two Points, and a Tangent -/

private theorem inter_lines_nonempty_of_dir_ne {l₁ l₂ : AffineSubspace ℝ Plane}
    (hl₁ : IsLine l₁) (hl₂ : IsLine l₂) (hdir : l₁.direction ≠ l₂.direction) :
    ((l₁ : Set Plane) ∩ (l₂ : Set Plane)).Nonempty := by
  obtain ⟨p₁, hp₁⟩ := hl₁.nonempty
  obtain ⟨p₂, hp₂⟩ := hl₂.nonempty
  have hsup : l₁.direction ⊔ l₂.direction = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
    have hinf : l₁.direction ⊓ l₂.direction = ⊥ := by
      by_contra hbot
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hbot
      have hpos : 0 < Module.finrank ℝ ↥(l₁.direction ⊓ l₂.direction) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, Subtype.coe_ne_coe.mp hv0⟩
      have hle1 :=
        Submodule.finrank_mono (inf_le_left : l₁.direction ⊓ l₂.direction ≤ l₁.direction)
      have hle2 :=
        Submodule.finrank_mono (inf_le_right : l₁.direction ⊓ l₂.direction ≤ l₂.direction)
      rw [isLine_iff] at hl₁ hl₂
      have heq1 : l₁.direction ⊓ l₂.direction = l₁.direction :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
      have heq2 : l₁.direction ⊓ l₂.direction = l₂.direction :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
      exact hdir (heq1.symm.trans heq2)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq l₁.direction l₂.direction
    rw [isLine_iff] at hl₁ hl₂
    rw [hinf, finrank_bot, add_zero, hl₁, hl₂] at hmod
    omega
  have hmem_sup : p₂ - p₁ ∈ l₁.direction ⊔ l₂.direction := by
    rw [hsup]; exact trivial
  rw [Submodule.mem_sup] at hmem_sup
  rcases hmem_sup with ⟨v₁, hv₁, v₂, hv₂, hvsum⟩
  refine ⟨p₁ + v₁, ?_, ?_⟩
  · have hmem1 : v₁ +ᵥ p₁ ∈ l₁ := AffineSubspace.vadd_mem_of_mem_direction hv₁ hp₁
    rwa [vadd_eq_add, add_comm] at hmem1
  · have heq : p₁ + v₁ = (-v₂) +ᵥ p₂ := by
      rw [vadd_eq_add]
      calc
        p₁ + v₁ = p₁ + (v₁ + v₂) - v₂ := by module
        _ = p₁ + (p₂ - p₁) - v₂ := by rw [hvsum]
        _ = -v₂ + p₂ := by module
    change p₁ + v₁ ∈ l₂
    rw [heq]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.neg_mem _ hv₂) hp₂

/-- **Tangent characterization for central conics**: A line `t` (`IsLine t`, `F ∉ t`) is tangent
to `leadingCircleConicLocus L F` (`0 < L.radius`) at a point `P ∈ t` (so `P` lies on the conic
branch matching the betweenness order of `F' = reflection t F`, `P`, and `L.center`) if and only
if `reflection t F ∈ L` and `L.center - reflection t F ∉ t.direction`. -/
theorem tangent_leadingCircleConic_iff_reflection_mem {F : Plane}
    {L : EuclideanGeometry.Sphere Plane} {t : AffineSubspace ℝ Plane}
    (ht : IsLine t) (hL : 0 < L.radius) (hFt : F ∉ t) :
    have : Nonempty t := ht.nonempty.to_subtype
    (∃ P : Plane, P ∈ t ∧
      L.center ≠ EuclideanGeometry.reflection t F ∧
      ((EuclideanGeometry.Sphere.IsExtTangent ⟨P, dist P F⟩ L ∧
          Wbtw ℝ P (EuclideanGeometry.reflection t F) L.center) ∨
        (EuclideanGeometry.Sphere.IsIntTangent ⟨P, dist P F⟩ L ∧
          Wbtw ℝ (EuclideanGeometry.reflection t F) P L.center) ∨
        (EuclideanGeometry.Sphere.IsIntTangent L ⟨P, dist P F⟩ ∧
          Wbtw ℝ (EuclideanGeometry.reflection t F) L.center P))) ↔
      EuclideanGeometry.reflection t F ∈ L ∧
        L.center - EuclideanGeometry.reflection t F ∉ t.direction := by
  have : Nonempty t := ht.nonempty.to_subtype
  set F' := EuclideanGeometry.reflection t F
  have hF't : F' ∉ t := by
    intro h
    have h1 : EuclideanGeometry.reflection t F' = F' :=
      (EuclideanGeometry.reflection_eq_self_iff F').mpr h
    have h2 : F' = F := (EuclideanGeometry.reflection t).injective h1
    exact hFt ((EuclideanGeometry.reflection_eq_self_iff F).mp h2)
  have hdist_ref : ∀ X ∈ t, dist X F = dist X F' := by
    intro X hX
    exact (EuclideanGeometry.dist_reflection_eq_of_mem t hX F).symm
  constructor
  · rintro ⟨P, hPt, hLcF', hcase⟩
    have hPF' : P ≠ F' := fun h ↦ hF't (h ▸ hPt)
    have hF'_def : EuclideanGeometry.reflection t F = F' := rfl
    have hcol : Collinear ℝ ({F', P, L.center} : Set Plane) := by
      rcases hcase with ⟨_, hw⟩ | ⟨_, hw⟩ | ⟨_, hw⟩
      · convert hw.collinear using 1; ext; simp [hF'_def]; tauto
      · exact hw.collinear
      · convert hw.collinear using 1; ext; simp [hF'_def]; tauto
    have hnot_par : L.center - F' ∉ t.direction := by
      intro hpar
      rw [collinear_iff_of_mem (Set.mem_insert F' _)] at hcol
      rcases hcol with ⟨v, hv⟩
      rcases hv P (by simp) with ⟨sP, hsP⟩
      rcases hv L.center (by simp) with ⟨sL, hsL⟩
      have hP_sub : P - F' = sP • v := by rw [hsP, vadd_eq_add]; abel
      have hL_sub : L.center - F' = sL • v := by rw [hsL, vadd_eq_add]; abel
      have hv0 : v ≠ 0 := by
        intro hvz
        rw [hvz, smul_zero] at hP_sub
        exact hPF' (sub_eq_zero.mp hP_sub)
      have hsL0 : sL ≠ 0 := by
        intro hsLz
        rw [hsLz, zero_smul] at hL_sub
        exact hLcF' (sub_eq_zero.mp hL_sub)
      have hv_dir : v ∈ t.direction := by
        have : v = sL⁻¹ • (L.center - F') := by
          rw [hL_sub, smul_smul, inv_mul_cancel₀ hsL0, one_smul]
        rw [this]
        exact Submodule.smul_mem _ sL⁻¹ hpar
      have hPF'_dir : P - F' ∈ t.direction := by
        rw [hP_sub]; exact Submodule.smul_mem _ sP hv_dir
      have hF'_in : F' ∈ t := by
        have : F' = (-(P - F')) +ᵥ P := by rw [vadd_eq_add]; abel
        rw [this]
        exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.neg_mem _ hPF'_dir) hPt
      exact hF't hF'_in
    refine ⟨?_, hnot_par⟩
    rw [EuclideanGeometry.mem_sphere]
    have hwbtw_add : ∀ {A B C : Plane}, Wbtw ℝ A B C → dist A B + dist B C = dist A C := by
      intro A B C ⟨u, ⟨hu0, hu1⟩, hu_eq⟩
      rw [← hu_eq, dist_comm A _, dist_lineMap_left, dist_lineMap_right,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu0, abs_of_nonneg (by linarith)]
      ring
    rcases hcase with ⟨htan, hw⟩ | ⟨htan, hw⟩ | ⟨htan, hw⟩
    · rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center, hdist_ref P hPt] at htan
      have hadd := hwbtw_add hw
      dsimp only at htan
      rw [hF'_def] at hadd
      rw [hF'_def]
      linarith [htan.1]
    · rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center, hdist_ref P hPt] at htan
      have hadd := hwbtw_add hw
      dsimp only at htan
      rw [hF'_def, dist_comm F' P] at hadd
      rw [hF'_def]
      linarith [htan.1]
    · rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center, hdist_ref P hPt] at htan
      have hadd := hwbtw_add hw
      dsimp only at htan
      rw [hF'_def, dist_comm F' P] at hadd
      rw [hF'_def]
      linarith [htan.1]
  · rintro ⟨hF'L, hnot_par⟩
    have hF'Lc : F' ≠ L.center := by
      intro h
      apply hnot_par
      change L.center - F' ∈ t.direction
      rw [h, sub_self]
      exact zero_mem _
    have hdir_ne : (lineThrough F' L.center).direction ≠ t.direction := by
      intro heq
      have hmem : L.center - F' ∈ t.direction := by
        rw [← heq, lineThrough_def, direction_affineSpan, vectorSpan_pair]
        have hneg : L.center - F' = -(F' -ᵥ L.center) := by
          rw [vsub_eq_sub]
          abel
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self (F' -ᵥ L.center))
      exact hnot_par hmem
    obtain ⟨P, hP_line, hPt⟩ :=
      inter_lines_nonempty_of_dir_ne (lineThrough_isLine hF'Lc) ht hdir_ne
    change P ∈ lineThrough F' L.center at hP_line
    refine ⟨P, hPt, hF'Lc.symm, ?_⟩
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center,
      EuclideanGeometry.Sphere.isIntTangent_iff_dist_center,
      EuclideanGeometry.Sphere.isIntTangent_iff_dist_center, hdist_ref P hPt]
    simp only [dist_nonneg, hL.le, and_true]
    rw [mem_lineThrough_iff] at hP_line
    rcases hP_line with ⟨s, hs⟩
    have hF'L_rad : dist F' L.center = L.radius := EuclideanGeometry.mem_sphere.mp hF'L
    have hdPF' : dist P F' = |s| * L.radius := by
      rw [hs, dist_lineMap_left, Real.norm_eq_abs, hF'L_rad]
    have hdPL : dist P L.center = |1 - s| * L.radius := by
      rw [hs, dist_lineMap_right, Real.norm_eq_abs, hF'L_rad]
    have hF'_def : EuclideanGeometry.reflection t F = F' := rfl
    rw [hF'_def]
    rcases le_total 0 s with hs0 | hs0
    · rcases le_total s 1 with hs1 | hs1
      · right; left
        refine ⟨?_, ?_⟩
        · rw [hdPL, hdPF', abs_of_nonneg (by linarith), abs_of_nonneg hs0]; ring
        · exact ⟨s, ⟨hs0, hs1⟩, hs.symm⟩
      · right; right
        refine ⟨?_, ?_⟩
        · rw [dist_comm L.center P, hdPL, hdPF', abs_of_nonpos (by linarith), abs_of_nonneg hs0]
          ring
        · refine ⟨1 / s, ⟨by positivity, (div_le_one (by linarith)).mpr hs1⟩, ?_⟩
          rw [hs, AffineMap.lineMap_apply, AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub,
            vadd_eq_add, vadd_eq_add, add_sub_cancel_right, smul_smul,
            one_div_mul_cancel (by linarith), one_smul, sub_add_cancel]
    · left
      refine ⟨?_, ?_⟩
      · rw [hdPL, hdPF', abs_of_nonneg (by linarith), abs_of_nonpos hs0]; ring
      · refine ⟨-s / (1 - s), ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [hs, AffineMap.lineMap_apply, AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub,
          vadd_eq_add, vadd_eq_add]
        have h1s : 1 - s ≠ 0 := by linarith
        have hcoeff : (-s / (1 - s)) * (1 - s) + s = 0 := by
          rw [div_mul_cancel₀ _ h1s]; ring
        calc (-s / (1 - s)) • (L.center - (s • (L.center - F') + F')) +
              (s • (L.center - F') + F') =
              ((-s / (1 - s)) * (1 - s) + s) • (L.center - F') + F' := by module
          _ = (0 : ℝ) • (L.center - F') + F' := by rw [hcoeff]
          _ = F' := by module

/-- **Tangent characterization for parabolas**: A line `t` (`IsLine t`, `F ∉ t`) is tangent to
`leadingLineConicLocus d F` (`IsLine d`, `F ∉ d`) at a point `P ∈ t` (satisfying the focal
reflection property `affineProj d P = reflection t F`) if and only if `reflection t F ∈ d`. -/
theorem tangent_leadingLineConic_iff_reflection_mem {F : Plane}
    {d t : AffineSubspace ℝ Plane}
    (hd : IsLine d) (ht : IsLine t) (hFd : F ∉ d) (hFt : F ∉ t) :
    have : Nonempty d := hd.nonempty.to_subtype
    have : Nonempty t := ht.nonempty.to_subtype
    (∃ P : Plane, P ∈ t ∧ P ∈ leadingLineConicLocus d F ∧
      affineProj d P = EuclideanGeometry.reflection t F) ↔
      EuclideanGeometry.reflection t F ∈ d := by
  have : Nonempty d := hd.nonempty.to_subtype
  have : Nonempty t := ht.nonempty.to_subtype
  set F' := EuclideanGeometry.reflection t F
  constructor
  · rintro ⟨P, _, _, hproj⟩
    rw [← hproj]
    exact affineProj_mem d P
  · intro hF'd
    have hF'F : F' ≠ F := fun h ↦ hFt ((EuclideanGeometry.reflection_eq_self_iff F).mp h)
    have ht_eq : t = AffineSubspace.perpBisector F F' := by
      refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ht.nonempty
        (EuclideanGeometry.le_perpBisector_self_reflection t F)
      apply Submodule.eq_of_le_of_finrank_eq
        (AffineSubspace.direction_le (EuclideanGeometry.le_perpBisector_self_reflection t F))
      rw [AffineSubspace.direction_perpBisector]
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (F' -ᵥ F))
      have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
      have hspan : Module.finrank ℝ (ℝ ∙ (F' -ᵥ F)) = 1 :=
        finrank_span_singleton (vsub_ne_zero.mpr hF'F)
      rw [isLine_iff] at ht
      linarith
    have hdir_ne : (perpLineThrough d F').direction ≠ t.direction := by
      intro heq
      rw [perpLineThrough_def, AffineSubspace.direction_mk', ht_eq,
        AffineSubspace.direction_perpBisector] at heq
      have horth := congrArg (fun K : Submodule ℝ Plane ↦ Kᗮ) heq
      rw [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at horth
      have hmem : F' - F ∈ d.direction := by
        change F' -ᵥ F ∈ d.direction
        rw [horth]
        exact Submodule.mem_span_singleton_self (F' -ᵥ F)
      have hFin : F ∈ d := by
        have : F = (-(F' - F)) +ᵥ F' := by rw [vadd_eq_add]; abel
        rw [this]
        exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.neg_mem _ hmem) hF'd
      exact hFd hFin
    obtain ⟨P, hP_perp, hPt⟩ :=
      inter_lines_nonempty_of_dir_ne (perpLineThrough_isLine hd F') ht hdir_ne
    have hproj : affineProj d P = F' := by
      change P ∈ perpLineThrough d F' at hP_perp
      rw [mem_perpLineThrough_iff] at hP_perp
      calc
        affineProj d P = affineProj d (F' + (P - F')) := by congr 1; abel
        _ = F' := affineProj_add_orthogonal hF'd hP_perp
    refine ⟨P, hPt, ?_, hproj⟩
    rw [mem_leadingLineConicLocus_iff, ← EuclideanGeometry.Sphere.infDist_eq_radius_iff_isTangent,
      infDist_eq_dist_affineProj, hproj]
    dsimp only
    exact EuclideanGeometry.dist_reflection_eq_of_mem t hPt F

/-- **Subsection 3.2**: Given focus `F`, two points `P₁, P₂ ≠ F`, and tangent line `t`
(`IsLine t`, `F ∉ t`), constructing a leading circle `L` (`0 < L.radius`, `F ∉ L`) for a conic
through `P₁, P₂` tangent to `t` (`F' = reflection t F ∈ L`) is equivalent via inversion at `F`
to constructing a circle `L'` passing through `Q' = inversion F r F'` and tangent to the two
inverted lines `ℓ₁, ℓ₂`. -/
theorem conic_from_focus_two_points_and_tangent {F P₁ P₂ : Plane} {r : ℝ}
    {L : EuclideanGeometry.Sphere Plane} {t : AffineSubspace ℝ Plane}
    (ht : IsLine t) (hr : r ≠ 0) (h₁ : P₁ ≠ F) (h₂ : P₂ ≠ F)
    (hL : 0 < L.radius) (hFL : F ∉ L) (hFt : F ∉ t) :
    have : Nonempty t := ht.nonempty.to_subtype
    (P₁ ∈ leadingCircleConicLocus L F ∧
      P₂ ∈ leadingCircleConicLocus L F ∧
      EuclideanGeometry.reflection t F ∈ L) ↔
      EuclideanGeometry.inversion F r (EuclideanGeometry.reflection t F) ∈ invertCircle F r L ∧
        (invertCircle F r L).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₁)) ∧
        (invertCircle F r L).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₂)) := by
  dsimp only
  have : Nonempty t := ht.nonempty.to_subtype
  have hF'F : EuclideanGeometry.reflection t F ≠ F :=
    fun h ↦ hFt ((EuclideanGeometry.reflection_eq_self_iff F).mp h)
  have hFL_dist : dist L.center F ≠ L.radius := by
    intro h
    rw [dist_comm, ← EuclideanGeometry.mem_sphere] at h
    exact hFL h
  rw [mem_leadingCircleConicLocus_iff, mem_leadingCircleConicLocus_iff,
    areTangentCircles_focus_iff_invertCircle_isTangent hr h₁ hL hFL,
    areTangentCircles_focus_iff_invertCircle_isTangent hr h₂ hL hFL,
    mem_invertCircle_iff hr hL.le hFL_dist hF'F]
  tauto

/-- **Parabola from focus, two points, and a tangent**: Given focus `F`, two points `P₁, P₂ ≠ F`,
and a tangent line `t` (`IsLine t`, `F ∉ t`), a directrix line `d` (`IsLine d`, `F ∉ d`) defines
a parabola through `P₁, P₂` tangent to `t` (`reflection t F ∈ d`) if and only if its inverted
circle `invertLine F r d` passes through `F` and `inversion F r (reflection t F)` and is tangent
to both inverted lines `perpBisector F (inversion F r P₁)` and
`perpBisector F (inversion F r P₂)`. -/
theorem conic_from_focus_two_points_and_tangent_line {F P₁ P₂ : Plane} {r : ℝ}
    {d t : AffineSubspace ℝ Plane}
    (hd : IsLine d) (ht : IsLine t) (hr : r ≠ 0) (h₁ : P₁ ≠ F) (h₂ : P₂ ≠ F)
    (hFd : F ∉ d) (hFt : F ∉ t) :
    have : Nonempty d := hd.nonempty.to_subtype
    have : Nonempty t := ht.nonempty.to_subtype
    (P₁ ∈ leadingLineConicLocus d F ∧
      P₂ ∈ leadingLineConicLocus d F ∧
      EuclideanGeometry.reflection t F ∈ d) ↔
      F ∈ invertLine F r d ∧
        EuclideanGeometry.inversion F r (EuclideanGeometry.reflection t F) ∈ invertLine F r d ∧
        (invertLine F r d).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₁)) ∧
        (invertLine F r d).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₂)) := by
  dsimp only
  have : Nonempty d := hd.nonempty.to_subtype
  have : Nonempty t := ht.nonempty.to_subtype
  have hFin : F ∈ invertLine F r d := by
    rw [EuclideanGeometry.mem_sphere, invertLine_center, invertLine_radius, dist_comm]
  have hF'F : EuclideanGeometry.reflection t F ≠ F :=
    fun h ↦ hFt ((EuclideanGeometry.reflection_eq_self_iff F).mp h)
  have hFd_ne : EuclideanGeometry.reflection d F ≠ F :=
    fun h ↦ hFd ((EuclideanGeometry.reflection_eq_self_iff F).mp h)
  have hd_eq : d = AffineSubspace.perpBisector F (EuclideanGeometry.reflection d F) := by
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ hd.nonempty
      (EuclideanGeometry.le_perpBisector_self_reflection d F)
    apply Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le (EuclideanGeometry.le_perpBisector_self_reflection d F))
    rw [AffineSubspace.direction_perpBisector]
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (ℝ ∙ (EuclideanGeometry.reflection d F -ᵥ F))
    have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
    have hspan : Module.finrank ℝ (ℝ ∙ (EuclideanGeometry.reflection d F -ᵥ F)) = 1 :=
      finrank_span_singleton (vsub_ne_zero.mpr hFd_ne)
    rw [isLine_iff] at hd
    linarith
  have hmem_iff :
      EuclideanGeometry.reflection t F ∈ d ↔
        EuclideanGeometry.inversion F r (EuclideanGeometry.reflection t F) ∈ invertLine F r d := by
    set y := EuclideanGeometry.inversion F r (EuclideanGeometry.reflection d F)
    have hyF : y ≠ F := by
      intro h
      dsimp [y] at h
      exact hFd_ne ((EuclideanGeometry.inversion_eq_center hr).mp h)
    have hinv_eq :
        EuclideanGeometry.inversion F r ''
            ((invertLine F r d : EuclideanGeometry.Sphere Plane) : Set Plane) =
          insert F (d : Set Plane) := by
      have hmk : invertLine F r d = ⟨y, dist y F⟩ := by
        cases h : invertLine F r d with
        | mk c rad =>
          have hc : c = y := by
            have := invertLine_center F r d; rw [h] at this; exact this
          have hrad : rad = dist y F := by
            have := invertLine_radius F r d; rw [h] at this; exact this
          rw [hc, hrad]
      rw [hmk, inversion_circle_through_center_eq_perpBisector hr hyF,
        EuclideanGeometry.inversion_inversion F hr, ← hd_eq]
    constructor
    · intro hmem
      have hmem_ins : EuclideanGeometry.reflection t F ∈ insert F (d : Set Plane) :=
        Set.mem_insert_of_mem F hmem
      rw [← hinv_eq] at hmem_ins
      rcases hmem_ins with ⟨q, hq, hq_eq⟩
      have hq' : q = EuclideanGeometry.inversion F r (EuclideanGeometry.reflection t F) := by
        rw [← hq_eq, EuclideanGeometry.inversion_inversion F hr]
      rwa [← hq']
    · intro hmem
      have himg :
          EuclideanGeometry.inversion F r
              (EuclideanGeometry.inversion F r (EuclideanGeometry.reflection t F)) ∈
            insert F (d : Set Plane) := by
        rw [← hinv_eq]
        exact Set.mem_image_of_mem _ hmem
      rw [EuclideanGeometry.inversion_inversion F hr] at himg
      exact (Set.mem_insert_iff.mp himg).resolve_left hF'F
  have hiff₁ : P₁ ∈ leadingLineConicLocus d F ↔
      (invertLine F r d).IsTangent
        (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₁)) :=
    leadingLineConic_iff_invertLine_isTangent hd hr h₁ hFd
  have hiff₂ : P₂ ∈ leadingLineConicLocus d F ↔
      (invertLine F r d).IsTangent
        (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₂)) :=
    leadingLineConic_iff_invertLine_isTangent hd hr h₂ hFd
  rw [hiff₁, hiff₂, hmem_iff]
  exact ⟨fun ⟨hp1, hp2, hrefl⟩ ↦ ⟨hFin, hrefl, hp1, hp2⟩,
    fun ⟨_, hrefl, hp1, hp2⟩ ↦ ⟨hp1, hp2, hrefl⟩⟩

/-- **Homothety scaling step (Subsection 3.2)**: If two lines `ℓ₁, ℓ₂` intersect at `V` and a
circle `c₀` is tangent to both `ℓ₁` and `ℓ₂`, then for any `lam : ℝ`, the homothetic circle
`⟨AffineMap.homothety V lam c₀.center, |lam| * c₀.radius⟩` is also tangent to `ℓ₁` and `ℓ₂`. -/
theorem homothety_preserves_line_and_tangency {V : Plane} {lam : ℝ}
    {ℓ₁ ℓ₂ : AffineSubspace ℝ Plane} {c₀ : EuclideanGeometry.Sphere Plane}
    (hℓ₁ : IsLine ℓ₁) (hℓ₂ : IsLine ℓ₂) (hV₁ : V ∈ ℓ₁) (hV₂ : V ∈ ℓ₂)
    (ht₁ : c₀.IsTangent ℓ₁) (ht₂ : c₀.IsTangent ℓ₂) :
    let c₁ : EuclideanGeometry.Sphere Plane :=
      ⟨AffineMap.homothety V lam c₀.center, |lam| * c₀.radius⟩
    c₁.IsTangent ℓ₁ ∧ c₁.IsTangent ℓ₂ := by
  have : Nonempty ℓ₁ := hℓ₁.nonempty.to_subtype
  have : Nonempty ℓ₂ := hℓ₂.nonempty.to_subtype
  have step : ∀ {ℓ : AffineSubspace ℝ Plane} [Nonempty ℓ],
      V ∈ ℓ → c₀.IsTangent ℓ →
      (⟨AffineMap.homothety V lam c₀.center, |lam| * c₀.radius⟩ :
        EuclideanGeometry.Sphere Plane).IsTangent ℓ := by
    intro ℓ _ hV ht
    rw [← EuclideanGeometry.Sphere.infDist_eq_radius_iff_isTangent] at ht ⊢
    rw [infDist_eq_dist_affineProj] at ht ⊢
    set q₀ := affineProj ℓ c₀.center
    have hq₀ : q₀ ∈ ℓ := affineProj_mem ℓ c₀.center
    set q₁ := AffineMap.homothety V lam q₀
    have hq₁_mem : q₁ ∈ ℓ := AffineMap.homothety_mem hV lam hq₀
    have horth₀ : c₀.center - q₀ ∈ ℓ.directionᗮ := sub_affineProj_mem_orthogonal ℓ c₀.center
    have hdiff : AffineMap.homothety V lam c₀.center - q₁ = lam • (c₀.center - q₀) := by
      dsimp [q₁]
      rw [AffineMap.homothety_apply, AffineMap.homothety_apply]
      change lam • (c₀.center - V) + V - (lam • (q₀ - V) + V) = lam • (c₀.center - q₀)
      module
    have horth₁ : AffineMap.homothety V lam c₀.center - q₁ ∈ ℓ.directionᗮ := by
      rw [hdiff]
      exact Submodule.smul_mem _ lam horth₀
    have hproj_eq : affineProj ℓ (AffineMap.homothety V lam c₀.center) = q₁ := by
      have :
          AffineMap.homothety V lam c₀.center =
            q₁ + (AffineMap.homothety V lam c₀.center - q₁) := by
        abel
      rw [this, affineProj_add_orthogonal hq₁_mem horth₁]
    rw [hproj_eq, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, ht]
  exact ⟨step hV₁ ht₁, step hV₂ ht₂⟩

/-- **Apollonius PLL construction via homothety (Subsection 3.2 & line 170)**: Given two lines
`ℓ₁, ℓ₂` intersecting at `V`, a positive-radius circle `c₀` tangent to both `ℓ₁` and `ℓ₂`,
a point `Q ∈ c₀`, and `P = AffineMap.homothety V lam Q` with `lam ≠ 0`, the homothetic circle
`⟨AffineMap.homothety V lam c₀.center, |lam| * c₀.radius⟩` has positive radius, passes through
`P`, and is tangent to both `ℓ₁` and `ℓ₂`. -/
theorem apollonius_pll_homothety {V Q P : Plane} {lam : ℝ}
    {ℓ₁ ℓ₂ : AffineSubspace ℝ Plane} {c₀ : EuclideanGeometry.Sphere Plane}
    (hℓ₁ : IsLine ℓ₁) (hℓ₂ : IsLine ℓ₂) (hV₁ : V ∈ ℓ₁) (hV₂ : V ∈ ℓ₂)
    (hc₀ : 0 < c₀.radius) (ht₁ : c₀.IsTangent ℓ₁) (ht₂ : c₀.IsTangent ℓ₂)
    (hlam : lam ≠ 0) (hQ : Q ∈ c₀) (hP : P = AffineMap.homothety V lam Q) :
    let c₁ : EuclideanGeometry.Sphere Plane :=
      ⟨AffineMap.homothety V lam c₀.center, |lam| * c₀.radius⟩
    0 < c₁.radius ∧ P ∈ c₁ ∧ c₁.IsTangent ℓ₁ ∧ c₁.IsTangent ℓ₂ := by
  have hrad : 0 < |lam| * c₀.radius := mul_pos (abs_pos.mpr hlam) hc₀
  have hmem : P ∈ (⟨AffineMap.homothety V lam c₀.center, |lam| * c₀.radius⟩ :
      EuclideanGeometry.Sphere Plane) := by
    rw [EuclideanGeometry.mem_sphere]
    dsimp only
    rw [hP, AffineMap.homothety_apply, AffineMap.homothety_apply]
    have hsub :
        (lam • (Q -ᵥ V) +ᵥ V) - (lam • (c₀.center -ᵥ V) +ᵥ V) = lam • (Q - c₀.center) := by
      simp only [vsub_eq_sub, vadd_eq_add]
      module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
      EuclideanGeometry.mem_sphere.mp hQ]
  obtain ⟨htan₁, htan₂⟩ := homothety_preserves_line_and_tangency hℓ₁ hℓ₂ hV₁ hV₂ ht₁ ht₂
  exact ⟨hrad, hmem, htan₁, htan₂⟩

/-- **Apollonius PLL existence for intersecting lines (lines 155–156, 170, 174)**: Given two
distinct lines `ℓ₁, ℓ₂` intersecting at `V` and any point `P ≠ V`, there exists a positive-radius
circle passing through `P` and tangent to both `ℓ₁` and `ℓ₂`, constructed by homothety from an
inscribed circle in the angular sector containing `P`. -/
theorem apollonius_pll_intersecting {V P : Plane} {ℓ₁ ℓ₂ : AffineSubspace ℝ Plane}
    (hℓ₁ : IsLine ℓ₁) (hℓ₂ : IsLine ℓ₂) (hne : ℓ₁ ≠ ℓ₂)
    (hV₁ : V ∈ ℓ₁) (hV₂ : V ∈ ℓ₂) (hPV : P ≠ V) :
    ∃ c : EuclideanGeometry.Sphere Plane,
      0 < c.radius ∧ P ∈ c ∧ c.IsTangent ℓ₁ ∧ c.IsTangent ℓ₂ := by
  have unit_dir : ∀ {ℓ : AffineSubspace ℝ Plane}, IsLine ℓ →
      ∃ v ∈ ℓ.direction, ‖v‖ = 1 := by
    intro ℓ hℓ
    rw [isLine_iff] at hℓ
    have hpos : 0 < Module.finrank ℝ ℓ.direction := by omega
    obtain ⟨w, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hw_ne : (w : Plane) ≠ 0 := Subtype.coe_ne_coe.mpr hw0
    refine ⟨‖(w : Plane)‖⁻¹ • (w : Plane), Submodule.smul_mem _ _ w.property, ?_⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  obtain ⟨v₁, hv₁_dir, hv₁_norm⟩ := unit_dir hℓ₁
  obtain ⟨v₂, hv₂_dir, hv₂_norm⟩ := unit_dir hℓ₂
  have hdir_ne : ℓ₁.direction ≠ ℓ₂.direction := by
    intro heq
    have hle : ℓ₁ ≤ ℓ₂ := by
      intro x hx
      have hxv : x -ᵥ V ∈ ℓ₁.direction := AffineSubspace.vsub_mem_direction hx hV₁
      rw [heq] at hxv
      simpa using AffineSubspace.vadd_mem_of_mem_direction hxv hV₂
    exact hne (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le heq hℓ₁.nonempty hle)
  have hspan_eq : ∀ {ℓ : AffineSubspace ℝ Plane} {v : Plane},
      IsLine ℓ → v ∈ ℓ.direction → ‖v‖ = 1 → ℝ ∙ v = ℓ.direction := by
    intro ℓ v hℓ hv hvn
    have hv0 : v ≠ 0 := fun h ↦ by rw [h, norm_zero] at hvn; exact zero_ne_one hvn
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
    rw [isLine_iff] at hℓ
    rw [finrank_span_singleton hv0, hℓ]
  have hv₁₂_sq_lt : ⟪v₁, v₂⟫ ^ 2 < 1 := by
    have hle : |⟪v₁, v₂⟫| ≤ 1 := by
      simpa [hv₁_norm, hv₂_norm] using abs_real_inner_le_norm v₁ v₂
    have hsq : ⟪v₁, v₂⟫ ^ 2 ≤ 1 := by
      have : |⟪v₁, v₂⟫| ^ 2 ≤ 1 ^ 2 :=
        sq_le_sq₀ (abs_nonneg _) zero_le_one |>.mpr hle
      simpa [sq_abs] using this
    by_contra hnot
    have heq1 : ⟪v₁, v₂⟫ ^ 2 = 1 := le_antisymm hsq (not_lt.mp hnot)
    rcases sq_eq_one_iff.mp heq1 with hc1 | hc1
    · have hnorm0 : ‖v₁ - v₂‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hv₁_norm, hv₂_norm, hc1]; ring
      have heq_v : v₁ = v₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
      rw [← hspan_eq hℓ₁ hv₁_dir hv₁_norm, ← hspan_eq hℓ₂ hv₂_dir hv₂_norm, heq_v] at hdir_ne
      exact hdir_ne rfl
    · have hnorm0 : ‖v₁ + v₂‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hv₁_norm, hv₂_norm, hc1]; ring
      have heq_v : v₂ = -v₁ :=
        eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
      have hv₂_in : v₂ ∈ ℓ₁.direction := heq_v ▸ Submodule.neg_mem _ hv₁_dir
      rw [← hspan_eq hℓ₂ hv₂_dir hv₂_norm] at hdir_ne
      have hle21 : ℝ ∙ v₂ ≤ ℓ₁.direction := (Submodule.span_singleton_le_iff_mem _ _).mpr hv₂_in
      have hfin1 : Module.finrank ℝ ℓ₁.direction = 1 := (isLine_iff ℓ₁).mp hℓ₁
      have hv₂0 : v₂ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv₂_norm; exact zero_ne_one hv₂_norm
      exact hdir_ne (Submodule.eq_of_le_of_finrank_eq hle21 (by rw [finrank_span_singleton hv₂0,
        hfin1])).symm
  set j : Plane := mkPlane (-v₁ 1) (v₁ 0)
  have hv₁_sq : v₁ 0 ^ 2 + v₁ 1 ^ 2 = 1 := by
    rw [← norm_sq_plane_eq v₁, hv₁_norm, one_pow]
  have hexpand : ∀ x : Plane, x = ⟪x, v₁⟫ • v₁ + ⟪x, j⟫ • j := by
    intro x
    apply plane_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_plane_eq,
      mkPlane_apply_zero, mkPlane_apply_one, j]
    · linear_combination -x 0 * hv₁_sq
    · linear_combination -x 1 * hv₁_sq
  have hvj : ⟪v₁, j⟫ = 0 := by
    rw [inner_plane_eq]; simp [j]; ring
  have hj_norm : ‖j‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_plane_eq]
    simp [j]; linear_combination hv₁_sq
  have hv₂_sq_inner : ⟪v₂, v₁⟫ ^ 2 + ⟪v₂, j⟫ ^ 2 = 1 := by
    have h1 : ⟪v₂, v₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv₂_norm, one_pow]
    conv_lhs at h1 => rhs; rw [hexpand v₂]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h1
    nlinarith
  have hv₂j_ne : ⟪v₂, j⟫ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, add_zero, real_inner_comm v₁ v₂] at hv₂_sq_inner
    linarith [hv₁₂_sq_lt]
  set b : ℝ := ⟪P - V, j⟫ / ⟪v₂, j⟫
  set a : ℝ := ⟪P - V, v₁⟫ - b * ⟪v₂, v₁⟫
  have hPV_comb : P - V = a • v₁ + b • v₂ := by
    have hb : b * ⟪v₂, j⟫ = ⟪P - V, j⟫ := div_mul_cancel₀ _ hv₂j_ne
    calc
      P - V = ⟪P - V, v₁⟫ • v₁ + ⟪P - V, j⟫ • j := hexpand (P - V)
      _ = (a + b * ⟪v₂, v₁⟫) • v₁ + (b * ⟪v₂, j⟫) • j := by simp only [a, sub_add_cancel, hb]
      _ = a • v₁ + b • (⟪v₂, v₁⟫ • v₁ + ⟪v₂, j⟫ • j) := by module
      _ = a • v₁ + b • v₂ := by rw [← hexpand v₂]
  set u₁ : Plane := if 0 ≤ a then v₁ else -v₁
  set u₂ : Plane := if 0 ≤ b then v₂ else -v₂
  set a' : ℝ := |a|
  set b' : ℝ := |b|
  have hu₁_dir : u₁ ∈ ℓ₁.direction := by
    dsimp [u₁]; split_ifs <;> [exact hv₁_dir; exact Submodule.neg_mem _ hv₁_dir]
  have hu₂_dir : u₂ ∈ ℓ₂.direction := by
    dsimp [u₂]; split_ifs <;> [exact hv₂_dir; exact Submodule.neg_mem _ hv₂_dir]
  have hu₁_norm : ‖u₁‖ = 1 := by
    dsimp [u₁]; split_ifs <;> simp [hv₁_norm]
  have hu₂_norm : ‖u₂‖ = 1 := by
    dsimp [u₂]; split_ifs <;> simp [hv₂_norm]
  have hPV_cone : P - V = a' • u₁ + b' • u₂ := by
    have ha_eq : a' • u₁ = a • v₁ := by
      dsimp [a', u₁]
      split_ifs with ha
      · rw [abs_of_nonneg ha]
      · rw [abs_of_neg (lt_of_not_ge ha), smul_neg, neg_smul, neg_neg]
    have hb_eq : b' • u₂ = b • v₂ := by
      dsimp [b', u₂]
      split_ifs with hb
      · rw [abs_of_nonneg hb]
      · rw [abs_of_neg (lt_of_not_ge hb), smul_neg, neg_smul, neg_neg]
    rw [ha_eq, hb_eq, hPV_comb]
  have ha'_nn : 0 ≤ a' := abs_nonneg a
  have hb'_nn : 0 ≤ b' := abs_nonneg b
  have hab_pos : 0 < a' + b' := by
    rcases eq_or_lt_of_le (add_nonneg ha'_nn hb'_nn) with h0 | hpos
    · exfalso
      have ha0 : a' = 0 := by linarith
      have hb0 : b' = 0 := by linarith
      rw [ha0, hb0, zero_smul, zero_smul, add_zero] at hPV_cone
      exact hPV (sub_eq_zero.mp hPV_cone)
    · exact hpos
  set c_ang : ℝ := ⟪u₁, u₂⟫
  have hc_sq : c_ang ^ 2 = ⟪v₁, v₂⟫ ^ 2 := by
    dsimp [c_ang, u₁, u₂]
    split_ifs <;> simp [inner_neg_left, inner_neg_right]
  have hc_lt1 : c_ang ^ 2 < 1 := hc_sq ▸ hv₁₂_sq_lt
  have hc_pos1 : 0 < 1 + c_ang := by nlinarith
  have hc_pos2 : 0 < 1 - c_ang := by nlinarith
  have hc_pos3 : 0 < 1 - c_ang ^ 2 := by nlinarith
  set r₀ : ℝ := Real.sqrt (1 - c_ang ^ 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hc_pos3
  have hr₀_sq : r₀ ^ 2 = 1 - c_ang ^ 2 := Real.sq_sqrt hc_pos3.le
  set C₀ : Plane := V + (u₁ + u₂)
  set c₀ : EuclideanGeometry.Sphere Plane := ⟨C₀, r₀⟩
  have htan : ∀ {ℓ : AffineSubspace ℝ Plane} {u w : Plane},
      IsLine ℓ → V ∈ ℓ → u ∈ ℓ.direction → ‖u‖ = 1 → ‖w‖ = 1 → ⟪u, w⟫ = c_ang →
      (⟨V + (u + w), r₀⟩ : EuclideanGeometry.Sphere Plane).IsTangent ℓ := by
    intro ℓ u w hℓ hV hu hun hwn hin
    have : Nonempty ℓ := hℓ.nonempty.to_subtype
    rw [← EuclideanGeometry.Sphere.infDist_eq_radius_iff_isTangent, infDist_eq_dist_affineProj]
    set q : Plane := ((1 + c_ang) • u) +ᵥ V
    have hq_mem : q ∈ ℓ := AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ _ hu) hV
    have horth : (V + (u + w)) - q ∈ ℓ.directionᗮ := by
      have hsub : (V + (u + w)) - q = w - c_ang • u := by
        dsimp [q]; module
      rw [hsub, ← hspan_eq hℓ hu hun, Submodule.mem_orthogonal]
      intro z hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨s, rfl⟩
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hun, one_pow, mul_one, hin, sub_self, mul_zero]
    have hproj : affineProj ℓ (V + (u + w)) = q := by
      have heq : V + (u + w) = q + ((V + (u + w)) - q) := by abel
      rw [heq, affineProj_add_orthogonal hq_mem horth]
    rw [hproj, dist_eq_norm]
    have hsub : (V + (u + w)) - q = w - c_ang • u := by
      dsimp [q]; module
    rw [hsub]
    refine (sq_eq_sq₀ (norm_nonneg _) hr₀_pos.le).mp ?_
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hun, hwn, real_inner_smul_right,
      real_inner_comm u w, hin, hr₀_sq, mul_one, sq_abs]
    ring
  have ht₁ : c₀.IsTangent ℓ₁ := htan hℓ₁ hV₁ hu₁_dir hu₁_norm hu₂_norm rfl
  have ht₂ : c₀.IsTangent ℓ₂ := by
    have hswap : V + (u₁ + u₂) = V + (u₂ + u₁) := by rw [add_comm u₁ u₂]
    change (⟨V + (u₁ + u₂), r₀⟩ : EuclideanGeometry.Sphere Plane).IsTangent ℓ₂
    rw [hswap]
    exact htan hℓ₂ hV₂ hu₂_dir hu₂_norm hu₁_norm (real_inner_comm u₁ u₂)
  set A : ℝ := ‖P - V‖ ^ 2
  set B : ℝ := (a' + b') * (1 + c_ang)
  set D : ℝ := (1 + c_ang) ^ 2
  have hA_pos : 0 < A := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hPV))
  have hB_pos : 0 < B := mul_pos hab_pos hc_pos1
  have hA_eq : A = a' ^ 2 + 2 * c_ang * a' * b' + b' ^ 2 := by
    dsimp [A]
    rw [hPV_cone, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hu₁_norm, hu₂_norm, real_inner_smul_left, real_inner_smul_right, abs_of_nonneg ha'_nn,
      abs_of_nonneg hb'_nn]
    change (a' * 1) ^ 2 + 2 * (a' * (b' * c_ang)) + (b' * 1) ^ 2 = _
    ring
  have hdisc_nn : 0 ≤ B ^ 2 - A * D := by
    have hident : B ^ 2 - A * D = 2 * a' * b' * (1 - c_ang) * (1 + c_ang) ^ 2 := by
      rw [hA_eq]; dsimp [B, D]; ring
    rw [hident]
    positivity
  set t : ℝ := (B + Real.sqrt (B ^ 2 - A * D)) / A
  have ht_pos : 0 < t := div_pos (add_pos_of_pos_of_nonneg hB_pos (Real.sqrt_nonneg _)) hA_pos
  have hquad : A * t ^ 2 - 2 * B * t + D = 0 := by
    have hsq : Real.sqrt (B ^ 2 - A * D) ^ 2 = B ^ 2 - A * D := Real.sq_sqrt hdisc_nn
    dsimp [t]
    field_simp [hA_pos.ne']
    linarith
  set Q : Plane := V + t • (P - V)
  have hQ_mem : Q ∈ c₀ := by
    rw [EuclideanGeometry.mem_sphere, dist_eq_norm]
    have hsub : Q - c₀.center = t • (P - V) - (u₁ + u₂) := by
      dsimp [Q, c₀, C₀]; abel
    have hnorm_u : ‖u₁ + u₂‖ ^ 2 = 2 + 2 * c_ang := by
      rw [norm_add_sq_real, hu₁_norm, hu₂_norm]
      change 1 ^ 2 + 2 * c_ang + 1 ^ 2 = _
      ring
    have hin_PV_u : ⟪P - V, u₁ + u₂⟫ = B := by
      rw [hPV_cone, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁_norm, hu₂_norm,
        real_inner_comm u₁ u₂]
      change a' * 1 ^ 2 + a' * c_ang + (b' * c_ang + b' * 1 ^ 2) = (a' + b') * (1 + c_ang)
      ring
    refine (sq_eq_sq₀ (norm_nonneg _) hr₀_pos.le).mp ?_
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      real_inner_smul_left, hnorm_u, hin_PV_u, hr₀_sq]
    have hsqt : (t * ‖P - V‖) ^ 2 = A * t ^ 2 := by dsimp [A]; ring
    rw [hsqt]
    dsimp [D] at hquad
    linarith
  set lam : ℝ := t⁻¹
  have hlam : lam ≠ 0 := inv_ne_zero ht_pos.ne'
  have hP_hom : P = AffineMap.homothety V lam Q := by
    rw [AffineMap.homothety_apply]
    simp only [Q, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul, lam,
      inv_mul_cancel₀ ht_pos.ne', one_smul]
    abel
  obtain ⟨hc₁_pos, hPc₁, htan₁, htan₂⟩ :=
    apollonius_pll_homothety hℓ₁ hℓ₂ hV₁ hV₂ hr₀_pos ht₁ ht₂ hlam hQ_mem hP_hom
  exact ⟨_, hc₁_pos, hPc₁, htan₁, htan₂⟩

/-! ### 5. Elementary Apollonius LLL Four-Circle Construction -/

private def cross2 (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private lemma cross2_ne_zero_of_not_collinear {A B C : Plane}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    cross2 (B - A) (C - A) ≠ 0 := by
  intro h0
  apply hnc
  rw [collinear_iff_of_mem (Set.mem_insert A _)]
  by_cases hBA : B = A
  · refine ⟨C - A, ?_⟩
    intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [hBA]⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
  · refine ⟨B - A, ?_⟩
    intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with hPA | hPB | hPC
    · exact ⟨0, by simp [hPA]⟩
    · exact ⟨1, by simp [hPB, vadd_eq_add]⟩
    · rw [hPC]
      have h0' : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) = 0 := by
        simpa [cross2] using h0
      by_cases hx : B 0 - A 0 ≠ 0
      · refine ⟨(C 0 - A 0) / (B 0 - A 0), ?_⟩
        apply plane_ext <;> simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        · rw [div_mul_cancel₀ _ hx]; ring
        · field_simp [hx]; linarith
      · push Not at hx
        have hy : B 1 - A 1 ≠ 0 := by
          intro hy
          apply hBA
          apply plane_ext <;> linarith
        have hcx : C 0 - A 0 = 0 := by
          rw [hx, zero_mul, zero_sub, neg_eq_zero] at h0'
          exact (mul_eq_zero.mp h0').resolve_left hy
        refine ⟨(C 1 - A 1) / (B 1 - A 1), ?_⟩
        apply plane_ext <;> simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        · rw [hx, mul_zero, zero_add]; linarith
        · rw [div_mul_cancel₀ _ hy]; ring

private lemma infDist_lineThrough {P Q : Plane} (hPQ : P ≠ Q) (X : Plane) :
    Metric.infDist X (lineThrough P Q) = |cross2 (Q - P) (X - P)| / dist P Q := by
  have : Nonempty (lineThrough P Q) := (lineThrough_isLine hPQ).nonempty.to_subtype
  rw [infDist_eq_dist_affineProj]
  set u : Plane := Q - P
  set n : Plane := mkPlane (-u 1) (u 0)
  have hu_norm : ‖u‖ = dist P Q := by
    rw [dist_comm, dist_eq_norm]
  have hu_pos : 0 < ‖u‖ := by
    rw [hu_norm]; exact dist_pos.mpr hPQ
  have hn_norm : ‖n‖ = ‖u‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_plane_eq, norm_sq_plane_eq]
    simp only [n, mkPlane_apply_zero, mkPlane_apply_one]
    ring
  have hinner_un : ⟪u, n⟫ = 0 := by
    rw [inner_plane_eq]
    simp only [n, mkPlane_apply_zero, mkPlane_apply_one]
    ring
  have hinner_Xn : ⟪X - P, n⟫ = cross2 (Q - P) (X - P) := by
    rw [inner_plane_eq]
    simp only [n, u, cross2, mkPlane_apply_zero, mkPlane_apply_one, PiLp.sub_apply]
    ring
  set t : ℝ := ⟪X - P, u⟫ / ‖u‖ ^ 2
  set s : ℝ := ⟪X - P, n⟫ / ‖u‖ ^ 2
  set p₀ : Plane := P + t • u
  have hp₀_mem : p₀ ∈ lineThrough P Q := by
    rw [mem_lineThrough_iff]
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have hv_orth : s • n ∈ (lineThrough P Q).directionᗮ := by
    rw [lineThrough_def, direction_affineSpan, vectorSpan_pair, Submodule.mem_orthogonal]
    intro z hz
    rw [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    have hPQ_eq : P -ᵥ Q = -u := by rw [vsub_eq_sub]; dsimp [u]; abel
    rw [hPQ_eq, real_inner_smul_left, real_inner_smul_right, inner_neg_left, hinner_un,
      neg_zero, mul_zero, mul_zero]
  have hdecomp : X = p₀ + s • n := by
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := (norm_sq_plane_eq u).symm
    have hden : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
    apply plane_ext <;>
      simp only [p₀, t, s, n, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkPlane_apply_zero, mkPlane_apply_one, inner_plane_eq, PiLp.sub_apply]
    · field_simp [hden]
      linear_combination -(X 0 - P 0) * hu_sq
    · field_simp [hden]
      linear_combination -(X 1 - P 1) * hu_sq
  have hproj : affineProj (lineThrough P Q) X = p₀ := by
    conv_lhs => rw [hdecomp]
    exact affineProj_add_orthogonal hp₀_mem hv_orth
  have hdist : dist X p₀ = |s| * ‖n‖ := by
    conv_lhs => rw [hdecomp]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  rw [hproj, hdist, hn_norm]
  dsimp only [s]
  rw [abs_div, abs_of_pos (sq_pos_of_ne_zero hu_pos.ne'), hinner_Xn, sq, div_mul_eq_mul_div,
    mul_div_mul_right _ _ hu_pos.ne', hu_norm]

/-- **Apollonius LLL four-circle existence**: For any three non-collinear points `A, B, C` in
`Plane`, there exist four pairwise distinct positive-radius circles (the incircle and the three
excircles of triangle `ABC`) each tangent to all three side lines `lineThrough B C`,
`lineThrough C A`, and `lineThrough A B`. -/
theorem apollonius_lll_four_circles {A B C : Plane}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    ∃ c₀ c₁ c₂ c₃ : EuclideanGeometry.Sphere Plane,
      c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
      (∀ c ∈ ({c₀, c₁, c₂, c₃} : Set (EuclideanGeometry.Sphere Plane)),
        0 < c.radius ∧
        c.IsTangent (lineThrough B C) ∧
        c.IsTangent (lineThrough C A) ∧
        c.IsTangent (lineThrough A B)) := by
  set a : ℝ := dist B C; set b : ℝ := dist C A; set c : ℝ := dist A B
  set Δ : ℝ := cross2 (B - A) (C - A)
  have hΔ : Δ ≠ 0 := cross2_ne_zero_of_not_collinear hnc
  have hBC : B ≠ C := fun h ↦ hΔ (by dsimp [Δ, cross2]; rw [h]; ring)
  have hCA : C ≠ A := fun h ↦ hΔ (by dsimp [Δ, cross2]; rw [h]; ring)
  have hAB : A ≠ B := fun h ↦ hΔ (by dsimp [Δ, cross2]; rw [h]; ring)
  have ha : 0 < a := dist_pos.mpr hBC
  have hb : 0 < b := dist_pos.mpr hCA
  have hc : 0 < c := dist_pos.mpr hAB
  have hlag : c ^ 2 * b ^ 2 - ⟪B - A, C - A⟫ ^ 2 = Δ ^ 2 := by
    dsimp [a, b, c, Δ, cross2]; rw [dist_sq_plane_eq, dist_sq_plane_eq, inner_plane_eq]
    simp only [PiLp.sub_apply]; ring
  have hcos : a ^ 2 = c ^ 2 + b ^ 2 - 2 * ⟪B - A, C - A⟫ := by
    dsimp [a, b, c]; rw [dist_sq_plane_eq, dist_sq_plane_eq, dist_sq_plane_eq, inner_plane_eq]
    simp only [PiLp.sub_apply]; ring
  have hΔsq : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  have hbc_pos : 0 < b * c := mul_pos hb hc
  have hin_lt : ⟪B - A, C - A⟫ < b * c := by nlinarith
  have hin_gt : -(b * c) < ⟪B - A, C - A⟫ := by nlinarith
  have htri_a : a < b + c := by nlinarith
  have htri_b : b < c + a := by nlinarith
  have htri_c : c < a + b := by nlinarith
  let mkCirc : ℝ → ℝ → ℝ → EuclideanGeometry.Sphere Plane := fun εA εB εC ↦
    let D := εA * a + εB * b + εC * c
    ⟨(D⁻¹ * (εA * a)) • A + (D⁻¹ * (εB * b)) • B + (D⁻¹ * (εC * c)) • C, |Δ| / D⟩
  have hcross_A : ∀ εA εB εC : ℝ, εA * a + εB * b + εC * c ≠ 0 →
      cross2 (C - B) ((mkCirc εA εB εC).center - B) =
        ((εA * a + εB * b + εC * c)⁻¹ * (εA * a)) * Δ := by
    intro εA εB εC hD; dsimp only [mkCirc, cross2, Δ]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hD]; ring
  have hcross_B : ∀ εA εB εC : ℝ, εA * a + εB * b + εC * c ≠ 0 →
      cross2 (A - C) ((mkCirc εA εB εC).center - C) =
        ((εA * a + εB * b + εC * c)⁻¹ * (εB * b)) * Δ := by
    intro εA εB εC hD; dsimp only [mkCirc, cross2, Δ]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hD]; ring
  have hcross_C : ∀ εA εB εC : ℝ, εA * a + εB * b + εC * c ≠ 0 →
      cross2 (B - A) ((mkCirc εA εB εC).center - A) =
        ((εA * a + εB * b + εC * c)⁻¹ * (εC * c)) * Δ := by
    intro εA εB εC hD; dsimp only [mkCirc, cross2, Δ]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hD]; ring
  have htritan : ∀ {εA εB εC : ℝ}, |εA| = 1 → |εB| = 1 → |εC| = 1 →
      0 < εA * a + εB * b + εC * c →
      0 < (mkCirc εA εB εC).radius ∧
        (mkCirc εA εB εC).IsTangent (lineThrough B C) ∧
        (mkCirc εA εB εC).IsTangent (lineThrough C A) ∧
        (mkCirc εA εB εC).IsTangent (lineThrough A B) := by
    intro εA εB εC hεA hεB hεC hD
    have : Nonempty (lineThrough B C) := (lineThrough_isLine hBC).nonempty.to_subtype
    have : Nonempty (lineThrough C A) := (lineThrough_isLine hCA).nonempty.to_subtype
    have : Nonempty (lineThrough A B) := (lineThrough_isLine hAB).nonempty.to_subtype
    refine ⟨div_pos (abs_pos.mpr hΔ) hD, ?_, ?_, ?_⟩
    · rw [← EuclideanGeometry.Sphere.infDist_eq_radius_iff_isTangent, infDist_lineThrough hBC,
        hcross_A εA εB εC hD.ne']
      dsimp only [mkCirc]
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos hD, abs_mul, hεA, one_mul, abs_of_pos ha]
      change (εA * a + εB * b + εC * c)⁻¹ * a * |Δ| / a = |Δ| / (εA * a + εB * b + εC * c)
      field_simp [ha.ne', hD.ne']
    · rw [← EuclideanGeometry.Sphere.infDist_eq_radius_iff_isTangent, infDist_lineThrough hCA,
        hcross_B εA εB εC hD.ne']
      dsimp only [mkCirc]
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos hD, abs_mul, hεB, one_mul, abs_of_pos hb]
      change (εA * a + εB * b + εC * c)⁻¹ * b * |Δ| / b = |Δ| / (εA * a + εB * b + εC * c)
      field_simp [hb.ne', hD.ne']
    · rw [← EuclideanGeometry.Sphere.infDist_eq_radius_iff_isTangent, infDist_lineThrough hAB,
        hcross_C εA εB εC hD.ne']
      dsimp only [mkCirc]
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos hD, abs_mul, hεC, one_mul, abs_of_pos hc]
      change (εA * a + εB * b + εC * c)⁻¹ * c * |Δ| / c = |Δ| / (εA * a + εB * b + εC * c)
      field_simp [hc.ne', hD.ne']
  have hne_sign : ∀ {s₁ s₂ : EuclideanGeometry.Sphere Plane} {P Q : Plane} {x y : ℝ},
      cross2 (Q - P) (s₁.center - P) = x * Δ →
      cross2 (Q - P) (s₂.center - P) = y * Δ → 0 < x → y < 0 → s₁ ≠ s₂ := by
    intro s₁ s₂ P Q x y h1 h2 hx hy heq
    have hc := congrArg (fun X ↦ cross2 (Q - P) (X - P))
      (congrArg EuclideanGeometry.Sphere.center heq)
    rw [h1, h2] at hc
    linarith [mul_right_cancel₀ hΔ hc]
  have h0D : 0 < (1 : ℝ) * a + 1 * b + 1 * c := by linarith
  have h1D : 0 < (-1 : ℝ) * a + 1 * b + 1 * c := by linarith
  have h2D : 0 < (1 : ℝ) * a + (-1) * b + 1 * c := by linarith
  have h3D : 0 < (1 : ℝ) * a + 1 * b + (-1) * c := by linarith
  have hneg_prod : ∀ {D s : ℝ}, 0 < D → 0 < s → D⁻¹ * ((-1 : ℝ) * s) < 0 := by
    intro D s hD hs; linarith [mul_pos (inv_pos.mpr hD) hs]
  refine ⟨mkCirc 1 1 1, mkCirc (-1) 1 1, mkCirc 1 (-1) 1, mkCirc 1 1 (-1),
    hne_sign (hcross_A _ _ _ h0D.ne') (hcross_A _ _ _ h1D.ne') (by positivity) (hneg_prod h1D ha),
    hne_sign (hcross_B _ _ _ h0D.ne') (hcross_B _ _ _ h2D.ne') (by positivity) (hneg_prod h2D hb),
    hne_sign (hcross_C _ _ _ h0D.ne') (hcross_C _ _ _ h3D.ne') (by positivity) (hneg_prod h3D hc),
    hne_sign (hcross_B _ _ _ h1D.ne') (hcross_B _ _ _ h2D.ne') (by positivity) (hneg_prod h2D hb),
    hne_sign (hcross_C _ _ _ h1D.ne') (hcross_C _ _ _ h3D.ne') (by positivity) (hneg_prod h3D hc),
    hne_sign (hcross_C _ _ _ h2D.ne') (hcross_C _ _ _ h3D.ne') (by positivity) (hneg_prod h3D hc),
    fun s hs ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl <;>
    exact htritan (by norm_num) (by norm_num) (by norm_num) (by linarith)

/-! ### 6. Non-vacuity Witnesses -/

private lemma dist_mkPlane_eq {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    dist (mkPlane x₁ y₁) (mkPlane x₂ y₂) = r := by
  refine (sq_eq_sq₀ dist_nonneg hr).mp ?_; rw [dist_sq_plane_eq]; simpa using h

private lemma vertLine_isLine (a : ℝ) : IsLine (lineThrough (mkPlane a 0) (mkPlane a 1)) :=
  lineThrough_isLine (fun h ↦ by have := congrArg (fun p : Plane ↦ p 1) h; norm_num at this)

private lemma mem_vertLine_iff (a : ℝ) (X : Plane) :
    X ∈ lineThrough (mkPlane a 0) (mkPlane a 1) ↔ X 0 = a := by
  rw [mem_lineThrough_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by rw [h]; simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add],
    fun h0 ↦ ⟨X 1, by ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h0]⟩⟩

private lemma mem_vertLine_dir_iff (a : ℝ) (v : Plane) :
    v ∈ (lineThrough (mkPlane a 0) (mkPlane a 1)).direction ↔ v 0 = 0 := by
  have h0 : mkPlane a 0 ∈ lineThrough (mkPlane a 0) (mkPlane a 1) := left_mem_lineThrough _ _
  refine ⟨fun hv ↦ ?_, fun hv0 ↦ ?_⟩
  · have h := (mem_vertLine_iff a _).mp (AffineSubspace.vadd_mem_of_mem_direction hv h0)
    simp only [vadd_eq_add, PiLp.add_apply, mkPlane_apply_zero] at h; linarith
  · have hmem : mkPlane a (v 1) ∈ lineThrough (mkPlane a 0) (mkPlane a 1) :=
      (mem_vertLine_iff a _).mpr (by simp)
    have hsub : mkPlane a (v 1) -ᵥ mkPlane a 0 = v := by ext <;> simp [vsub_eq_sub, hv0]
    rw [← hsub]; exact AffineSubspace.vsub_mem_direction hmem h0

private lemma vertLine_orth (a d : ℝ) :
    mkPlane d 0 ∈ (lineThrough (mkPlane a 0) (mkPlane a 1)).directionᗮ := by
  rw [Submodule.mem_orthogonal]; intro w hw
  rw [inner_plane_eq, (mem_vertLine_dir_iff a w).mp hw]; simp

private lemma reflection_vertLine (a x y : ℝ) :
    have : Nonempty (lineThrough (mkPlane a 0) (mkPlane a 1)) :=
      (vertLine_isLine a).nonempty.to_subtype
    EuclideanGeometry.reflection (lineThrough (mkPlane a 0) (mkPlane a 1)) (mkPlane x y) =
      mkPlane (2 * a - x) y := by
  have : Nonempty (lineThrough (mkPlane a 0) (mkPlane a 1)) :=
    (vertLine_isLine a).nonempty.to_subtype
  have hsplit : mkPlane x y = mkPlane (x - a) 0 +ᵥ mkPlane a y := by ext <;> simp [vadd_eq_add]
  dsimp only
  rw [hsplit, EuclideanGeometry.reflection_orthogonal_vadd
    ((mem_vertLine_iff a _).mpr (by simp)) (vertLine_orth a (x - a))]
  ext <;> simp [vadd_eq_add]; ring

private lemma affineProj_vertLine (a x y : ℝ) :
    have : Nonempty (lineThrough (mkPlane a 0) (mkPlane a 1)) :=
      (vertLine_isLine a).nonempty.to_subtype
    affineProj (lineThrough (mkPlane a 0) (mkPlane a 1)) (mkPlane x y) = mkPlane a y := by
  have : Nonempty (lineThrough (mkPlane a 0) (mkPlane a 1)) :=
    (vertLine_isLine a).nonempty.to_subtype
  have hsplit : mkPlane x y = mkPlane a y + mkPlane (x - a) 0 := by ext <;> simp
  dsimp only; rw [hsplit]
  exact affineProj_add_orthogonal ((mem_vertLine_iff a _).mpr (by simp)) (vertLine_orth a (x - a))

/-- Concrete rational non-vacuity witness for `tangent_leadingCircleConic_iff_reflection_mem` on
the ellipse with focus `F = (3, 0)`, leading circle `L = ⟨(-3, 0), 10⟩`, and vertex tangent
`t : x = 5`. -/
theorem tangent_leadingCircleConic_iff_reflection_mem_nonvacuous :
    let F := mkPlane 3 0
    let L : EuclideanGeometry.Sphere Plane := ⟨mkPlane (-3) 0, 10⟩
    let t := lineThrough (mkPlane 5 0) (mkPlane 5 1)
    ∃ (ht : IsLine t),
      have : Nonempty t := ht.nonempty.to_subtype
      0 < L.radius ∧ F ∉ t ∧
        EuclideanGeometry.reflection t F ∈ L ∧
        L.center - EuclideanGeometry.reflection t F ∉ t.direction ∧
        (∃ P : Plane, P ∈ t ∧ L.center ≠ EuclideanGeometry.reflection t F ∧
          ((EuclideanGeometry.Sphere.IsExtTangent ⟨P, dist P F⟩ L ∧
              Wbtw ℝ P (EuclideanGeometry.reflection t F) L.center) ∨
            (EuclideanGeometry.Sphere.IsIntTangent ⟨P, dist P F⟩ L ∧
              Wbtw ℝ (EuclideanGeometry.reflection t F) P L.center) ∨
            (EuclideanGeometry.Sphere.IsIntTangent L ⟨P, dist P F⟩ ∧
              Wbtw ℝ (EuclideanGeometry.reflection t F) L.center P))) := by
  intro F L t
  refine ⟨vertLine_isLine 5, ?_⟩
  have : Nonempty t := (vertLine_isLine 5).nonempty.to_subtype
  have hL : 0 < L.radius := by norm_num [L]
  have hFt : F ∉ t := by rw [mem_vertLine_iff]; norm_num [F]
  have hrefl : EuclideanGeometry.reflection t F = mkPlane 7 0 := by
    rw [reflection_vertLine 5 3 0]; norm_num
  have hmem : EuclideanGeometry.reflection t F ∈ L := by
    rw [hrefl, EuclideanGeometry.mem_sphere]
    exact dist_mkPlane_eq (by norm_num) (by norm_num)
  have hdir : L.center - EuclideanGeometry.reflection t F ∉ t.direction := by
    rw [hrefl, mem_vertLine_dir_iff]
    norm_num [L]
  have hex := (tangent_leadingCircleConic_iff_reflection_mem (vertLine_isLine 5) hL hFt).mpr
    ⟨hmem, hdir⟩
  exact ⟨hL, hFt, hmem, hdir, hex⟩

/-- Concrete rational non-vacuity witness for `tangent_leadingLineConic_iff_reflection_mem` on
the parabola `y² = 4x` with focus `F = (1, 0)`, directrix `d : x = -1`, and vertex tangent
`t : x = 0`. -/
theorem tangent_leadingLineConic_iff_reflection_mem_nonvacuous :
    let F := mkPlane 1 0
    let d := lineThrough (mkPlane (-1) 0) (mkPlane (-1) 1)
    let t := lineThrough (mkPlane 0 0) (mkPlane 0 1)
    ∃ (hd : IsLine d) (ht : IsLine t),
      have : Nonempty d := hd.nonempty.to_subtype
      have : Nonempty t := ht.nonempty.to_subtype
      F ∉ d ∧ F ∉ t ∧ EuclideanGeometry.reflection t F ∈ d ∧
        ∃ P : Plane, P ∈ t ∧ P ∈ leadingLineConicLocus d F ∧
          affineProj d P = EuclideanGeometry.reflection t F := by
  intro F d t
  refine ⟨vertLine_isLine (-1), vertLine_isLine 0, ?_⟩
  have : Nonempty d := (vertLine_isLine (-1)).nonempty.to_subtype
  have : Nonempty t := (vertLine_isLine 0).nonempty.to_subtype
  have hFd : F ∉ d := by rw [mem_vertLine_iff]; norm_num [F]
  have hFt : F ∉ t := by rw [mem_vertLine_iff]; norm_num [F]
  have hrefl : EuclideanGeometry.reflection t F = mkPlane (-1) 0 := by
    rw [reflection_vertLine 0 1 0]; norm_num
  have hmem : EuclideanGeometry.reflection t F ∈ d := by
    rw [hrefl, mem_vertLine_iff]; norm_num
  have hex := (tangent_leadingLineConic_iff_reflection_mem
    (vertLine_isLine (-1)) (vertLine_isLine 0) hFd hFt).mpr hmem
  exact ⟨hFd, hFt, hmem, hex⟩

/-- Concrete rational non-vacuity witness for `conic_from_focus_two_points_and_tangent` on the
ellipse with focus `F = (3, 0)`, leading circle `L = ⟨(-3, 0), 10⟩`, points `(5, 0)` and `(0, 4)`,
and vertex tangent `t : x = 5`. -/
theorem conic_from_focus_two_points_and_tangent_nonvacuous :
    let F := mkPlane 3 0
    let P₁ := mkPlane 5 0
    let P₂ := mkPlane 0 4
    let L : EuclideanGeometry.Sphere Plane := ⟨mkPlane (-3) 0, 10⟩
    let t := lineThrough (mkPlane 5 0) (mkPlane 5 1)
    ∃ (ht : IsLine t),
      have : Nonempty t := ht.nonempty.to_subtype
      (1 : ℝ) ≠ 0 ∧ P₁ ≠ F ∧ P₂ ≠ F ∧ 0 < L.radius ∧ F ∉ L ∧ F ∉ t ∧
        EuclideanGeometry.inversion F 1 (EuclideanGeometry.reflection t F) ∈ invertCircle F 1 L ∧
        (invertCircle F 1 L).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F 1 P₁)) ∧
        (invertCircle F 1 L).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F 1 P₂)) := by
  intro F P₁ P₂ L t
  refine ⟨vertLine_isLine 5, ?_⟩
  have : Nonempty t := (vertLine_isLine 5).nonempty.to_subtype
  have h₁ : P₁ ≠ F := fun h ↦ by have := congrArg (fun p : Plane ↦ p 0) h; norm_num [P₁, F] at this
  have h₂ : P₂ ≠ F := fun h ↦ by have := congrArg (fun p : Plane ↦ p 0) h; norm_num [P₂, F] at this
  have hL : 0 < L.radius := by norm_num [L]
  have hFL : F ∉ L := by
    rw [EuclideanGeometry.mem_sphere, dist_mkPlane_eq (r := 6) (by norm_num) (by norm_num)]
    norm_num [L]
  have hFt : F ∉ t := by rw [mem_vertLine_iff]; norm_num [F]
  have hmem : ∀ P : Plane, dist P F + dist P L.center = 10 → P ∈ leadingCircleConicLocus L F := by
    intro P hsum
    rw [mem_leadingCircleConicLocus_iff, areTangentCircles_iff]
    right; left
    rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
    exact ⟨by linarith, dist_nonneg, hL.le⟩
  have hm₁ : P₁ ∈ leadingCircleConicLocus L F := hmem P₁ (by
    rw [dist_mkPlane_eq (r := 2) (by norm_num) (by norm_num),
      dist_mkPlane_eq (r := 8) (by norm_num) (by norm_num)]; norm_num)
  have hm₂ : P₂ ∈ leadingCircleConicLocus L F := hmem P₂ (by
    rw [dist_mkPlane_eq (r := 5) (by norm_num) (by norm_num),
      dist_mkPlane_eq (r := 5) (by norm_num) (by norm_num)]; norm_num)
  have hrefl : EuclideanGeometry.reflection t F ∈ L := by
    rw [reflection_vertLine 5 3 0, EuclideanGeometry.mem_sphere]
    exact dist_mkPlane_eq (by norm_num) (by norm_num)
  have hres := (conic_from_focus_two_points_and_tangent (vertLine_isLine 5) one_ne_zero
    h₁ h₂ hL hFL hFt).mp ⟨hm₁, hm₂, hrefl⟩
  exact ⟨one_ne_zero, h₁, h₂, hL, hFL, hFt, hres.1, hres.2.1, hres.2.2⟩

/-- Concrete rational non-vacuity witness for `conic_from_focus_two_points_and_tangent_line` on the
parabola `y² = 4x` with focus `F = (1, 0)`, directrix `d : x = -1`, points `(0, 0)` and `(1, 2)`,
and vertex tangent `t : x = 0`. -/
theorem conic_from_focus_two_points_and_tangent_line_nonvacuous :
    let F := mkPlane 1 0
    let P₁ := mkPlane 0 0
    let P₂ := mkPlane 1 2
    let d := lineThrough (mkPlane (-1) 0) (mkPlane (-1) 1)
    let t := lineThrough (mkPlane 0 0) (mkPlane 0 1)
    ∃ (hd : IsLine d) (ht : IsLine t),
      have : Nonempty d := hd.nonempty.to_subtype
      have : Nonempty t := ht.nonempty.to_subtype
      (1 : ℝ) ≠ 0 ∧ P₁ ≠ F ∧ P₂ ≠ F ∧ F ∉ d ∧ F ∉ t ∧
        F ∈ invertLine F 1 d ∧
        EuclideanGeometry.inversion F 1 (EuclideanGeometry.reflection t F) ∈ invertLine F 1 d ∧
        (invertLine F 1 d).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F 1 P₁)) ∧
        (invertLine F 1 d).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F 1 P₂)) := by
  intro F P₁ P₂ d t
  refine ⟨vertLine_isLine (-1), vertLine_isLine 0, ?_⟩
  have : Nonempty d := (vertLine_isLine (-1)).nonempty.to_subtype
  have : Nonempty t := (vertLine_isLine 0).nonempty.to_subtype
  have h₁ : P₁ ≠ F := fun h ↦ by have := congrArg (fun p : Plane ↦ p 0) h; norm_num [P₁, F] at this
  have h₂ : P₂ ≠ F := fun h ↦ by have := congrArg (fun p : Plane ↦ p 1) h; norm_num [P₂, F] at this
  have hFd : F ∉ d := by rw [mem_vertLine_iff]; norm_num [F]
  have hFt : F ∉ t := by rw [mem_vertLine_iff]; norm_num [F]
  have hpar : ∀ x y r : ℝ, 0 ≤ r → (x - 1) ^ 2 + y ^ 2 = r ^ 2 → (x + 1) ^ 2 = r ^ 2 →
      mkPlane x y ∈ leadingLineConicLocus d F := by
    intro x y r hr0 h1 h2
    rw [mem_leadingLineConicLocus_iff, ← EuclideanGeometry.Sphere.infDist_eq_radius_iff_isTangent,
      infDist_eq_dist_affineProj, affineProj_vertLine (-1) x y]
    dsimp only
    rw [dist_mkPlane_eq hr0 (by linarith), dist_mkPlane_eq hr0 (by linarith)]
  have hrefl : EuclideanGeometry.reflection t F ∈ d := by
    rw [reflection_vertLine 0 1 0, mem_vertLine_iff]; norm_num
  have hres := (conic_from_focus_two_points_and_tangent_line (vertLine_isLine (-1))
    (vertLine_isLine 0) one_ne_zero h₁ h₂ hFd hFt).mp
    ⟨hpar 0 0 1 (by norm_num) (by norm_num) (by norm_num),
      hpar 1 2 2 (by norm_num) (by norm_num) (by norm_num), hrefl⟩
  exact ⟨one_ne_zero, h₁, h₂, hFd, hFt, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-- Concrete rational non-vacuity witness for `apollonius_lll_four_circles` on the right triangle
with vertices `(0, 0)`, `(3, 0)`, `(0, 4)`. -/
theorem apollonius_lll_four_circles_nonvacuous :
    let A := mkPlane 0 0
    let B := mkPlane 3 0
    let C := mkPlane 0 4
    ¬ Collinear ℝ ({A, B, C} : Set Plane) ∧
      ∃ c₀ c₁ c₂ c₃ : EuclideanGeometry.Sphere Plane,
        c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
        (∀ c ∈ ({c₀, c₁, c₂, c₃} : Set (EuclideanGeometry.Sphere Plane)),
          0 < c.radius ∧
          c.IsTangent (lineThrough B C) ∧
          c.IsTangent (lineThrough C A) ∧
          c.IsTangent (lineThrough A B)) := by
  intro A B C
  have hnc : ¬ Collinear ℝ ({A, B, C} : Set Plane) := by
    intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert A _)] at hcol
    rcases hcol with ⟨v, hv⟩
    rcases hv B (by simp) with ⟨sB, hsB⟩
    rcases hv C (by simp) with ⟨sC, hsC⟩
    have hB0 : sB * v 0 = 3 := by
      have := congrArg (fun p : Plane ↦ p 0) hsB
      simpa [vadd_eq_add, A, B] using this.symm
    have hB1 : sB * v 1 = 0 := by
      have := congrArg (fun p : Plane ↦ p 1) hsB
      simpa [vadd_eq_add, A, B] using this.symm
    have hC0 : sC * v 0 = 0 := by
      have := congrArg (fun p : Plane ↦ p 0) hsC
      simpa [vadd_eq_add, A, C] using this.symm
    have hC1 : sC * v 1 = 4 := by
      have := congrArg (fun p : Plane ↦ p 1) hsC
      simpa [vadd_eq_add, A, C] using this.symm
    have hprod : (sB * v 0) * (sC * v 1) = (sB * v 1) * (sC * v 0) := by ring
    rw [hB0, hB1, hC0, hC1] at hprod
    norm_num at hprod
  exact ⟨hnc, apollonius_lll_four_circles hnc⟩

end

end Papers.arxiv_2310_08919
