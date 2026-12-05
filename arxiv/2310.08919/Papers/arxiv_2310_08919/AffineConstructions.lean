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

public import Papers.arxiv_2310_08919.Defs
public import Mathlib.Geometry.Euclidean.Sphere.Power
public import Mathlib.Geometry.Euclidean.Projection

/-!
# Affine Conic Constructions

This module formalizes Section 4 (*The role of the affinities*) of Ákos G. Horváth,
*Elementary Constructions of conic sections*, `arXiv:2310.08919v1`:

1. Construction of an ellipse from an axis line and two points via an orthogonal affinity
   determined by a Thales circle on the line of the two points (`subsec:ellipse`).
2. Construction of a hyperbola from two asymptotes and a known point, proving that the
   vertex tangent meets the asymptotes on the focal circle (`subsec:hyperbola`).
   3. Construction of a parabola from its axis and two points via an auxiliary parabola and
      an orthogonal affinity perpendicular to the axis, together with the tangent and focus
      reflection property (`subsec:parabola`).

   (See `Papers.arxiv_2310_08919.BuddenConstructions` for Subsection 4.4.)

## Main declarations

* `Papers.arxiv_2310_08919.ellipse_from_axis_and_two_points`: orthogonal affinity reducing two
  ellipse points to equidistant points on an auxiliary circle (`subsec:ellipse`).
* `Papers.arxiv_2310_08919.hyperbola_from_asymptotes_and_point`: geometric-mean vertex and
  focal-circle intersection of the vertex tangent with the asymptotes (`subsec:hyperbola`).
* `Papers.arxiv_2310_08919.parabola_from_axis_and_two_points`: auxiliary-parabola affinity
  construction and tangent-reflection focus property (`subsec:parabola`).

## Source correspondence

* Subsection 4.1 (`hardconicconstructions_basic.tex`, lines 180–188, `fig:ellipsefromaxes`):
  `ellipse_from_axis_and_two_points`.
* Subsection 4.2 (`hardconicconstructions_basic.tex`, lines 189–197,
  `fig:hyperbolafromasymptotes`): `hyperbola_from_asymptotes_and_point`.
* Subsection 4.3 (`hardconicconstructions_basic.tex`, lines 198–206, `fig:parabolafromaxis`):
  `parabola_from_axis_and_two_points`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2310_08919

open scoped RealInnerProductSpace

section Helpers

private lemma inner_plane_swap (u v : Plane) : ⟪u, v⟫ = ⟪v, u⟫ :=
  real_inner_comm v u

private lemma norm_sq_of_unit {u : Plane} (hu : ‖u‖ = 1) : ⟪u, u⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu, one_pow]

private lemma midpoint_plane (X Y : Plane) :
    midpoint ℝ X Y = (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y := by
  rw [midpoint_eq_smul_add]; norm_num

private lemma lineMap_plane (P Q : Plane) (t : ℝ) :
    AffineMap.lineMap P Q t = (1 - t) • P + t • Q := by
  rw [AffineMap.lineMap_apply]; simp [vsub_eq_sub]; module

private lemma exists_ne_zero_of_finrank_eq_one {K : Submodule ℝ Plane}
    (h : Module.finrank ℝ K = 1) : ∃ v ∈ K, v ≠ 0 := by
  have hne : K ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at h; omega
  exact (Submodule.ne_bot_iff K).mp hne

private lemma span_eq_of_mem_of_finrank_eq_one {K : Submodule ℝ Plane} {u : Plane}
    (hu : u ∈ K) (hu0 : u ≠ 0) (h : Module.finrank ℝ K = 1) : K = ℝ ∙ u :=
  (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem u K).mpr hu)
    (by rw [finrank_span_singleton hu0, h])).symm

private lemma lineThrough_eq_of_mem {l : AffineSubspace ℝ Plane} (hl : IsLine l)
    {A B : Plane} (hA : A ∈ l) (hB : B ∈ l) (hAB : A ≠ B) : l = lineThrough A B := by
  refine (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    ?_ ⟨A, left_mem_lineThrough A B⟩ ?_).symm
  · refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [lineThrough_def, direction_affineSpan, vectorSpan_pair,
        Submodule.span_singleton_le_iff_mem]
      exact AffineSubspace.vsub_mem_direction hA hB
    · rw [(isLine_iff _).mp (lineThrough_isLine hAB), (isLine_iff l).mp hl]
  · rw [lineThrough_def]
    refine affineSpan_le.mpr ?_
    rintro z (rfl | rfl) <;> assumption

private lemma inner_frame {u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0)
    (a₁ b₁ a₂ b₂ : ℝ) : ⟪a₁ • u + b₁ • n, a₂ • u + b₂ • n⟫ = a₁ * a₂ + b₁ * b₂ := by
  rw [inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    norm_sq_of_unit hu, norm_sq_of_unit hn, hun, inner_plane_swap n u]
  ring

private lemma inner_frame_u {u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0)
    (a b : ℝ) : ⟪a • u + b • n, u⟫ = a := by
  have h := inner_frame hu hn hun a b 1 0; simpa using h

private lemma inner_frame_n {u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0)
    (a b : ℝ) : ⟪a • u + b • n, n⟫ = b := by
  have h := inner_frame hu hn hun a b 0 1; simpa using h

private lemma dist_sq_frame {O u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0)
    (x₁ y₁ x₂ y₂ : ℝ) :
    dist (O + x₁ • u + y₁ • n) (O + x₂ • u + y₂ • n) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
  have hdiff : (O + x₁ • u + y₁ • n) - (O + x₂ • u + y₂ • n) =
      (x₁ - x₂) • u + (y₁ - y₂) • n := by module
  rw [hdiff, inner_frame hu hn hun]; ring

private lemma thales_inner_eq_zero {O G F' : Plane}
    (hF' : F' ∈ EuclideanGeometry.Sphere.ofDiameter O G) : ⟪F' - O, F' - G⟫ = 0 := by
  set S := EuclideanGeometry.Sphere.ofDiameter O G
  have hdiam := EuclideanGeometry.Sphere.isDiameter_ofDiameter O G
  have hrO : ‖O - S.center‖ = S.radius :=
    EuclideanGeometry.norm_vsub_center_eq_radius hdiam.left_mem
  have hrF' : ‖F' - S.center‖ = S.radius := EuclideanGeometry.norm_vsub_center_eq_radius hF'
  have hOG : O - S.center = -(G - S.center) := by
    rw [← hdiam.midpoint_eq_center, midpoint_plane]; module
  have h1 : F' - O = (F' - S.center) - (O - S.center) := by abel
  have h2 : F' - G = (F' - S.center) + (O - S.center) := by rw [hOG]; abel
  rw [h1, h2, inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, inner_plane_swap (O - S.center) (F' - S.center), hrF', hrO]
  ring

private lemma exists_unit_frame_of_isLine {l : AffineSubspace ℝ Plane} (hl : IsLine l)
    [Nonempty l] {O : Plane} (hO : O ∈ l) :
    ∃ u n : Plane,
      ‖u‖ = 1 ∧ ‖n‖ = 1 ∧ u ∈ l.direction ∧ n ∈ l.directionᗮ ∧ ⟪u, n⟫ = 0 ∧
      (∀ X : Plane, X = O + ⟪X - O, u⟫ • u + ⟪X - O, n⟫ • n) ∧
      (∀ x y : ℝ, affineProj l (O + x • u + y • n) = O + x • u) ∧
      (∀ (k : ℝ) (hk : k ≠ 0) (x y : ℝ),
        orthogonalAffinity l k hk (O + x • u + y • n) = O + x • u + (k * y) • n) := by
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_ne_zero_of_finrank_eq_one ((isLine_iff l).mp hl)
  let u : Plane := ‖u₀‖⁻¹ • u₀
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hu₀_ne
  have hu_mem : u ∈ l.direction := Submodule.smul_mem _ _ hu₀_mem
  have hfin_orth : Module.finrank ℝ l.directionᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal l.direction
    have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
    rw [(isLine_iff l).mp hl] at hsum; omega
  obtain ⟨n₀, hn₀_mem, hn₀_ne⟩ := exists_ne_zero_of_finrank_eq_one hfin_orth
  let n : Plane := ‖n₀‖⁻¹ • n₀
  have hn_norm : ‖n‖ = 1 := norm_smul_inv_norm hn₀_ne
  have hn_mem : n ∈ l.directionᗮ := Submodule.smul_mem _ _ hn₀_mem
  have hun : ⟪u, n⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hu_mem hn_mem
  have hproj : ∀ x y : ℝ, affineProj l (O + x • u + y • n) = O + x • u := by
    intro x y
    have hx_mem : O + x • u ∈ l := by
      rw [add_comm, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ x hu_mem) hO
    exact affineProj_add_orthogonal hx_mem (Submodule.smul_mem _ y hn_mem)
  refine ⟨u, n, hu_norm, hn_norm, hu_mem, hn_mem, hun, ?_, hproj, ?_⟩
  · intro X
    let v : Plane := X - O - ⟪X - O, u⟫ • u - ⟪X - O, n⟫ • n
    have hvu : ⟪v, u⟫ = 0 := by
      have hv_eq : v = (X - O) - (⟪X - O, u⟫ • u + ⟪X - O, n⟫ • n) := by dsimp [v]; module
      rw [hv_eq, inner_sub_left, inner_frame_u hu_norm hn_norm hun, sub_self]
    have hvn : ⟪v, n⟫ = 0 := by
      have hv_eq : v = (X - O) - (⟪X - O, u⟫ • u + ⟪X - O, n⟫ • n) := by dsimp [v]; module
      rw [hv_eq, inner_sub_left, inner_frame_n hu_norm hn_norm hun, sub_self]
    have hdir : l.direction = ℝ ∙ u := span_eq_of_mem_of_finrank_eq_one hu_mem
      (norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)) ((isLine_iff l).mp hl)
    have horth_dir : l.directionᗮ = ℝ ∙ n := span_eq_of_mem_of_finrank_eq_one hn_mem
      (norm_ne_zero_iff.mp (by rw [hn_norm]; norm_num)) hfin_orth
    have hv_orth : v ∈ l.directionᗮ := by
      rw [hdir, Submodule.mem_orthogonal_singleton_iff_inner_left]; exact hvu
    rw [horth_dir, Submodule.mem_span_singleton] at hv_orth
    rcases hv_orth with ⟨c, hc⟩
    have hc0 : c = 0 := by
      have h1 : ⟪c • n, n⟫ = c := by
        rw [inner_smul_left, RCLike.conj_to_real, norm_sq_of_unit hn_norm, mul_one]
      rw [← h1, hc, hvn]
    have hv0 : v = 0 := by rw [← hc, hc0, zero_smul]
    calc X = O + ⟪X - O, u⟫ • u + ⟪X - O, n⟫ • n + v := by dsimp [v]; module
      _ = O + ⟪X - O, u⟫ • u + ⟪X - O, n⟫ • n := by rw [hv0, add_zero]
  · intro k hk x y; rw [orthogonalAffinity_apply, hproj]
    have hsub : O + x • u + y • n - (O + x • u) = y • n := by abel
    rw [hsub]; module

private lemma dist_affineProj_eq_infDist (l : AffineSubspace ℝ Plane) [Nonempty l] (P : Plane) :
    dist P (affineProj l P) = Metric.infDist P l := by
  apply le_antisymm _ (Metric.infDist_le_dist_of_mem (affineProj_mem l P))
  rw [Metric.le_infDist ⟨affineProj l P, affineProj_mem l P⟩]
  intro X hX
  have hdir : X - affineProj l P ∈ l.direction :=
    AffineSubspace.vsub_mem_direction hX (affineProj_mem l P)
  have horth : P - affineProj l P ∈ l.directionᗮ :=
    sub_affineProj_mem_orthogonal l P
  have hinner : ⟪P - affineProj l P, X - affineProj l P⟫ = 0 := by
    rw [inner_plane_swap]
    exact (Submodule.mem_orthogonal l.direction (P - affineProj l P)).mp horth
      (X - affineProj l P) hdir
  have hsub : P - X = (P - affineProj l P) - (X - affineProj l P) := by abel
  have hpyth : dist P X ^ 2 = dist P (affineProj l P) ^ 2 + dist X (affineProj l P) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hsub, norm_sub_sq_real, hinner]
    ring
  have hsq : dist P (affineProj l P) ^ 2 ≤ dist P X ^ 2 := by
    nlinarith [sq_nonneg (dist X (affineProj l P))]
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq

private lemma mem_ellipseFociLocus_frame_iff {O u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (hun : ⟪u, n⟫ = 0) {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (x y : ℝ) :
    O + x • u + y • n ∈
        ellipseFociLocus (O - Real.sqrt (a ^ 2 - b ^ 2) • u)
          (O + Real.sqrt (a ^ 2 - b ^ 2) • u) a ↔
      (x / a) ^ 2 + (y / b) ^ 2 = 1 := by
  set c := Real.sqrt (a ^ 2 - b ^ 2)
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hc_sq : c ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [mem_ellipseFociLocus_iff]
  have hd1 : dist (O + x • u + y • n) (O - c • u) ^ 2 = (x + c) ^ 2 + y ^ 2 := by
    have heq : O - c • u = O + (-c) • u + (0 : ℝ) • n := by module
    rw [heq, dist_sq_frame hu hn hun]; ring
  have hd2 : dist (O + x • u + y • n) (O + c • u) ^ 2 = (x - c) ^ 2 + y ^ 2 := by
    have heq : O + c • u = O + c • u + (0 : ℝ) • n := by module
    rw [heq, dist_sq_frame hu hn hun]; ring
  have hd1_nonneg : 0 ≤ dist (O + x • u + y • n) (O - c • u) := dist_nonneg
  have hd2_nonneg : 0 ≤ dist (O + x • u + y • n) (O + c • u) := dist_nonneg
  generalize dist (O + x • u + y • n) (O - c • u) = d₁ at hd1 hd1_nonneg ⊢
  generalize dist (O + x • u + y • n) (O + c • u) = d₂ at hd2 hd2_nonneg ⊢
  refine ⟨?_, ?_⟩
  · intro hsum
    have hdiff : d₁ - d₂ = 2 * (c * x / a) := by
      have hprod : (d₁ - d₂) * (2 * a) = 4 * c * x := by
        calc (d₁ - d₂) * (2 * a) = (d₁ - d₂) * (d₁ + d₂) := by rw [hsum]
          _ = d₁ ^ 2 - d₂ ^ 2 := by ring
          _ = 4 * c * x := by linarith
      field_simp [ha.ne'] at hprod ⊢; linarith
    have hd1_eq : d₁ = a + c * x / a := by linarith
    have hsq1 : (a + c * x / a) ^ 2 = (x + c) ^ 2 + y ^ 2 := by rw [← hd1_eq, hd1]
    field_simp [ha.ne', hb.ne'] at hsq1 ⊢
    nlinarith only [hsq1, hc_sq]
  · intro heq
    have hquad : b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2 = a ^ 2 * b ^ 2 := by
      field_simp [ha.ne', hb.ne'] at heq; linarith
    have h1 : d₁ ^ 2 = (a + c * x / a) ^ 2 := by
      rw [hd1]; field_simp [ha.ne']; nlinarith only [hc_sq, hquad]
    have h2 : d₂ ^ 2 = (a - c * x / a) ^ 2 := by
      rw [hd2]; field_simp [ha.ne']; nlinarith only [hc_sq, hquad]
    have hx2 : x ^ 2 ≤ a ^ 2 := by
      have : b ^ 2 * x ^ 2 ≤ b ^ 2 * a ^ 2 := by nlinarith only [hquad, sq_nonneg a, sq_nonneg y]
      exact le_of_mul_le_mul_left this (sq_pos_of_pos hb)
    have hc2 : c ^ 2 ≤ a ^ 2 := by nlinarith only [hc_sq, sq_nonneg b]
    have hcx2 : (c * x) ^ 2 ≤ (a ^ 2) ^ 2 := by
      calc (c * x) ^ 2 = c ^ 2 * x ^ 2 := by ring
        _ ≤ a ^ 2 * a ^ 2 := mul_le_mul hc2 hx2 (sq_nonneg x) (sq_nonneg a)
        _ = (a ^ 2) ^ 2 := by ring
    have hcx_bounds : -a ^ 2 ≤ c * x ∧ c * x ≤ a ^ 2 :=
      ⟨by nlinarith only [hcx2, sq_nonneg a], by nlinarith only [hcx2, sq_nonneg a]⟩
    have hpos1 : 0 ≤ a + c * x / a := by
      have hdiv : 0 ≤ (a ^ 2 + c * x) / a := div_nonneg (by linarith [hcx_bounds.1]) ha.le
      have hrew : a + c * x / a = (a ^ 2 + c * x) / a := by field_simp [ha.ne']
      linarith
    have hpos2 : 0 ≤ a - c * x / a := by
      have hdiv : 0 ≤ (a ^ 2 - c * x) / a := div_nonneg (by linarith [hcx_bounds.2]) ha.le
      have hrew : a - c * x / a = (a ^ 2 - c * x) / a := by field_simp [ha.ne']
      linarith
    have hd1_val : d₁ = a + c * x / a := (sq_eq_sq₀ hd1_nonneg hpos1).mp h1
    have hd2_val : d₂ = a - c * x / a := (sq_eq_sq₀ hd2_nonneg hpos2).mp h2
    linarith

private lemma mem_hyperbolaFociLocus_frame_iff {O e₁ e₂ : Plane} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he12 : ⟪e₁, e₂⟫ = 0) {a b_semi : ℝ} (ha : 0 < a) (hb : 0 < b_semi) (ξ η : ℝ)
    (hquad : b_semi ^ 2 * ξ ^ 2 - a ^ 2 * η ^ 2 = a ^ 2 * b_semi ^ 2) :
    let c := Real.sqrt (a ^ 2 + b_semi ^ 2)
    O + ξ • e₁ + η • e₂ ∈ hyperbolaFociLocus (O - c • e₁) (O + c • e₁) a := by
  intro c
  rw [mem_hyperbolaFociLocus_iff]
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = a ^ 2 + b_semi ^ 2 := Real.sq_sqrt (by positivity)
  have hd1_sq : dist (O + ξ • e₁ + η • e₂) (O - c • e₁) ^ 2 = (c * ξ / a + a) ^ 2 := by
    have hF1_eq : O - c • e₁ = O + (-c) • e₁ + (0 : ℝ) • e₂ := by module
    rw [hF1_eq, dist_sq_frame he₁ he₂ he12]; field_simp [ha.ne']
    nlinarith only [hc_sq, hquad]
  have hd2_sq : dist (O + ξ • e₁ + η • e₂) (O + c • e₁) ^ 2 = (c * ξ / a - a) ^ 2 := by
    have hF2_eq : O + c • e₁ = O + c • e₁ + (0 : ℝ) • e₂ := by module
    rw [hF2_eq, dist_sq_frame he₁ he₂ he12]; field_simp [ha.ne']
    nlinarith only [hc_sq, hquad]
  have hξ_ge : a ^ 2 ≤ ξ ^ 2 := by
    have : b_semi ^ 2 * a ^ 2 ≤ b_semi ^ 2 * ξ ^ 2 := by
      nlinarith only [hquad, sq_nonneg a, sq_nonneg η]
    exact le_of_mul_le_mul_left this (sq_pos_of_pos hb)
  have hc2_gt : a ^ 2 < c ^ 2 := by rw [hc_sq]; linarith [sq_pos_of_pos hb]
  have hcξ2 : (a ^ 2) ^ 2 ≤ (c * ξ) ^ 2 := by
    calc (a ^ 2) ^ 2 = a ^ 2 * a ^ 2 := by ring
      _ ≤ c ^ 2 * ξ ^ 2 := mul_le_mul hc2_gt.le hξ_ge (sq_nonneg a) (sq_nonneg c)
      _ = (c * ξ) ^ 2 := by ring
  have hd1_nonneg : 0 ≤ dist (O + ξ • e₁ + η • e₂) (O - c • e₁) := dist_nonneg
  have hd2_nonneg : 0 ≤ dist (O + ξ • e₁ + η • e₂) (O + c • e₁) := dist_nonneg
  generalize dist (O + ξ • e₁ + η • e₂) (O - c • e₁) = d₁ at hd1_sq hd1_nonneg ⊢
  generalize dist (O + ξ • e₁ + η • e₂) (O + c • e₁) = d₂ at hd2_sq hd2_nonneg ⊢
  rcases le_total 0 ξ with hξ_nonneg | hξ_neg
  · have hcx_nonneg : 0 ≤ c * ξ := mul_nonneg hc_pos.le hξ_nonneg
    have hcx_ge : a ^ 2 ≤ c * ξ := by nlinarith only [hcξ2, hcx_nonneg, sq_nonneg a]
    have hpos1 : 0 ≤ c * ξ / a + a := by positivity
    have hpos2 : 0 ≤ c * ξ / a - a := by
      have hdiv : 0 ≤ (c * ξ - a ^ 2) / a := div_nonneg (by linarith) ha.le
      have hrew : c * ξ / a - a = (c * ξ - a ^ 2) / a := by field_simp [ha.ne']
      linarith
    have h1 : d₁ = c * ξ / a + a := (sq_eq_sq₀ hd1_nonneg hpos1).mp hd1_sq
    have h2 : d₂ = c * ξ / a - a := (sq_eq_sq₀ hd2_nonneg hpos2).mp hd2_sq
    rw [h1, h2, abs_of_pos (by linarith)]; ring
  · have hcx_nonpos : c * ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_pos.le hξ_neg
    have hcx_le : c * ξ ≤ -a ^ 2 := by nlinarith only [hcξ2, hcx_nonpos, sq_nonneg a]
    have hpos1 : 0 ≤ -(c * ξ / a + a) := by
      have hdiv : 0 ≤ (-(c * ξ + a ^ 2)) / a := div_nonneg (by linarith) ha.le
      have hrew : -(c * ξ / a + a) = (-(c * ξ + a ^ 2)) / a := by field_simp [ha.ne']
      linarith
    have hpos2 : 0 ≤ a - c * ξ / a := by
      have hdiv : 0 ≤ (a ^ 2 - c * ξ) / a := div_nonneg (by linarith [sq_nonneg a]) ha.le
      have hrew : a - c * ξ / a = (a ^ 2 - c * ξ) / a := by field_simp [ha.ne']
      linarith
    have h1 : d₁ = -(c * ξ / a + a) := (sq_eq_sq₀ hd1_nonneg hpos1).mp (by linarith [hd1_sq])
    have h2 : d₂ = a - c * ξ / a := (sq_eq_sq₀ hd2_nonneg hpos2).mp (by linarith [hd2_sq])
    rw [h1, h2, abs_of_neg (by linarith)]; ring

private lemma mem_parabolaFocusLineLocus_frame_iff {C u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (hun : ⟪u, n⟫ = 0) {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    C + x • u + y • n ∈
        parabolaFocusLineLocus (C + p • u)
          (perpLineThrough (lineThrough C (C + p • u)) (C - p • u)) ↔
      y ^ 2 = 4 * p * x := by
  let l := lineThrough C (C + p • u)
  have hl : IsLine l := lineThrough_isLine (by
    intro h; have hpu : p • u = 0 := by convert sub_eq_zero.mpr h.symm using 1; abel
    rcases smul_eq_zero.mp hpu with rfl | hu0
    · exact hp rfl
    · rw [hu0, norm_zero] at hu; norm_num at hu)
  let d := perpLineThrough l (C - p • u)
  have : Nonempty d := (perpLineThrough_isLine hl _).nonempty.to_subtype
  have hu_dir : u ∈ l.direction := by
    have hmem : (C + p • u) -ᵥ C ∈ l.direction :=
      AffineSubspace.vsub_mem_direction (right_mem_lineThrough _ _) (left_mem_lineThrough _ _)
    have hpu : p • u ∈ l.direction := by convert hmem using 1; simp [vsub_eq_sub]
    simpa [hp] using Submodule.smul_mem l.direction p⁻¹ hpu
  have hn_orth : n ∈ l.directionᗮ := by
    rw [span_eq_of_mem_of_finrank_eq_one hu_dir
      (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) ((isLine_iff l).mp hl),
      Submodule.mem_orthogonal_singleton_iff_inner_left, inner_plane_swap, hun]
  have hproj : affineProj d (C + x • u + y • n) = C - p • u + y • n := by
    have hbase : C - p • u + y • n ∈ d := by
      dsimp [d]; rw [add_comm, ← vadd_eq_add]
      refine AffineSubspace.vadd_mem_of_mem_direction ?_ (self_mem_perpLineThrough _ _)
      rw [perpLineThrough_def, AffineSubspace.direction_mk']
      exact Submodule.smul_mem _ y hn_orth
    have horth : (x + p) • u ∈ d.directionᗮ := by
      dsimp [d]; rw [perpLineThrough_def, AffineSubspace.direction_mk', Submodule.mem_orthogonal]
      intro w hw; rw [inner_plane_swap]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.smul_mem l.direction _ hu_dir) hw
    have heq : C + x • u + y • n = (C - p • u + y • n) + (x + p) • u := by module
    rw [heq]; exact affineProj_add_orthogonal hbase horth
  rw [mem_parabolaFocusLineLocus_iff, ← dist_affineProj_eq_infDist, hproj]
  have hf_sq : dist (C + x • u + y • n) (C + p • u) ^ 2 = (x - p) ^ 2 + y ^ 2 := by
    have heq : C + p • u = C + p • u + (0 : ℝ) • n := by module
    rw [heq, dist_sq_frame hu hn hun]; ring
  have hd_sq : dist (C + x • u + y • n) (C - p • u + y • n) ^ 2 = (x + p) ^ 2 := by
    have heq : C - p • u + y • n = C + (-p) • u + y • n := by module
    rw [heq, dist_sq_frame hu hn hun]; ring
  have h1 : 0 ≤ dist (C + x • u + y • n) (C + p • u) := dist_nonneg
  have h2 : 0 ≤ dist (C + x • u + y • n) (C - p • u + y • n) := dist_nonneg
  refine ⟨?_, ?_⟩
  · intro h
    have hsq : dist (C + x • u + y • n) (C + p • u) ^ 2 =
        dist (C + x • u + y • n) (C - p • u + y • n) ^ 2 := by rw [h]
    rw [hf_sq, hd_sq] at hsq; linarith
  · intro h
    have hsq : dist (C + x • u + y • n) (C + p • u) ^ 2 =
        dist (C + x • u + y • n) (C - p • u + y • n) ^ 2 := by rw [hf_sq, hd_sq]; linarith
    exact (sq_eq_sq₀ h1 h2).mp hsq

end Helpers

public section

/-! ### Subsection 4.1: Ellipse from the line of the axes and two known points -/

/-- **Subsection 4.1 (`subsec:ellipse`, `fig:ellipsefromaxes`)**:
Given an axis line `t` through center `O`, two points `P, Q` with `P ∉ t` and midpoint
`F = midpoint ℝ P Q ∉ t`, `G ∈ t ∩ lineThrough P Q`, and `F'` on the perpendicular through `F`
lying on the Thales circle `EuclideanGeometry.Sphere.ofDiameter O G`, the orthogonal affinity
`orthogonalAffinity t k hk` sending `F ↦ F'` maps `P, Q` to points `P', Q'` equidistant from `O`
(`dist O P' = dist O Q' = a`). Its inverse maps the circle `EuclideanGeometry.Sphere.mk O a` onto
the ellipse passing through `P` and `Q` with semi-axes `a` and `b = a / k` (and foci `F₁, F₂ ∈ t`
at distance `c = √(a ^ 2 - b ^ 2)` from `O` when `b ≤ a`). -/
theorem ellipse_from_axis_and_two_points
    {t : AffineSubspace ℝ Plane} (ht : IsLine t)
    {O P Q F G F' : Plane} (hO : O ∈ t)
    (hF : F = midpoint ℝ P Q)
    (hGt : G ∈ t) (hGPQ : G ∈ lineThrough P Q)
    (hF'_thales : F' ∈ EuclideanGeometry.Sphere.ofDiameter O G)
    (hP_not_t : P ∉ t) (hF_not_t : F ∉ t)
    {k : ℝ} (hk : k ≠ 0) (hk_pos : 0 < k)
    (hkF :
      have : Nonempty t := ht.nonempty.to_subtype
      orthogonalAffinity t k hk F = F') :
    have : Nonempty t := ht.nonempty.to_subtype
    let P' := orthogonalAffinity t k hk P
    let Q' := orthogonalAffinity t k hk Q
    let a := dist O P'
    let b := a / k
    dist O P' = dist O Q' ∧
    0 < a ∧
    (∀ X ∈ (orthogonalAffinity t k hk).symm '' (EuclideanGeometry.Sphere.mk O a : Set Plane),
      (dist (affineProj t X) O / a) ^ 2 + (dist X (affineProj t X) / b) ^ 2 = 1) ∧
    (b ≤ a →
      ∃ F₁ F₂ : Plane, F₁ ∈ t ∧ F₂ ∈ t ∧
        dist F₁ O = Real.sqrt (a ^ 2 - b ^ 2) ∧
        dist F₂ O = Real.sqrt (a ^ 2 - b ^ 2) ∧
        (orthogonalAffinity t k hk).symm '' (EuclideanGeometry.Sphere.mk O a : Set Plane) =
          ellipseFociLocus F₁ F₂ a ∧
        P ∈ ellipseFociLocus F₁ F₂ a ∧
        Q ∈ ellipseFociLocus F₁ F₂ a) := by
  have : Nonempty t := ht.nonempty.to_subtype
  obtain ⟨u, n, hu, hn, hu_dir, hn_orth, hun, hdecomp, hproj_frame, haff_frame⟩ :=
    exists_unit_frame_of_isLine ht hO
  set xP := ⟪P - O, u⟫
  set yP := ⟪P - O, n⟫
  set xQ := ⟪Q - O, u⟫
  set yQ := ⟪Q - O, n⟫
  have hP_eq : P = O + xP • u + yP • n := hdecomp P
  have hQ_eq : Q = O + xQ • u + yQ • n := hdecomp Q
  have hF_eq : F = O + ((xP + xQ) / 2) • u + ((yP + yQ) / 2) • n := by
    rw [hF, midpoint_plane, hP_eq, hQ_eq]; module
  have hyP_ne : yP ≠ 0 := by
    intro h0; apply hP_not_t
    rw [hP_eq, h0, zero_smul, add_zero, add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ xP hu_dir) hO
  have hyF_ne : yP + yQ ≠ 0 := by
    intro h0; apply hF_not_t
    rw [hF_eq, h0, zero_div, zero_smul, add_zero, add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ hu_dir) hO
  have hF'_eq : F' = O + ((xP + xQ) / 2) • u + (k * ((yP + yQ) / 2)) • n := by
    rw [← hkF, hF_eq, haff_frame]
  set xG := ⟪G - O, u⟫
  have hG_eq : G = O + xG • u := by
    have hG0 := hdecomp G
    have hyG : ⟪G - O, n⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (AffineSubspace.vsub_mem_direction hGt hO) hn_orth
    rw [hyG, zero_smul, add_zero] at hG0; exact hG0
  obtain ⟨s, hs⟩ := mem_lineThrough_iff.mp hGPQ
  have hGO_vec : G - O = ((1 - s) * xP + s * xQ) • u + ((1 - s) * yP + s * yQ) • n := by
    rw [hs, lineMap_plane, hP_eq, hQ_eq]; module
  have hs_n : (1 - s) * yP + s * yQ = 0 := by
    have h2 : ⟪G - O, n⟫ = 0 := by
      rw [hG_eq, add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real, hun, mul_zero]
    rw [hGO_vec, inner_frame_n hu hn hun] at h2; exact h2
  have hs_u : xG = (1 - s) * xP + s * xQ := by
    have h2 : ⟪G - O, u⟫ = xG := rfl
    rw [hGO_vec, inner_frame_u hu hn hun] at h2; exact h2.symm
  have hxG_rel : xG * (yP - yQ) = yP * xQ - yQ * xP := by
    calc xG * (yP - yQ) = ((1 - s) * xP + s * xQ) * (yP - yQ) := by rw [hs_u]
      _ = yP * xQ - yQ * xP - (xQ - xP) * ((1 - s) * yP + s * yQ) := by ring
      _ = yP * xQ - yQ * xP := by rw [hs_n]; ring
  have hthales_coord :
      ((xP + xQ) / 2) * ((xP + xQ) / 2 - xG) + (k * ((yP + yQ) / 2)) ^ 2 = 0 := by
    have hth := thales_inner_eq_zero hF'_thales
    rw [hF'_eq, hG_eq] at hth
    have hv1 : O + ((xP + xQ) / 2) • u + (k * ((yP + yQ) / 2)) • n - O =
        ((xP + xQ) / 2) • u + (k * ((yP + yQ) / 2)) • n := by abel
    have hv2 : O + ((xP + xQ) / 2) • u + (k * ((yP + yQ) / 2)) • n - (O + xG • u) =
        ((xP + xQ) / 2 - xG) • u + (k * ((yP + yQ) / 2)) • n := by module
    rw [hv1, hv2, inner_frame hu hn hun] at hth; linarith
  have hk_sq_rel : xQ ^ 2 - xP ^ 2 = k ^ 2 * (yP ^ 2 - yQ ^ 2) := by
    have hmult : (((xP + xQ) / 2) * ((xP + xQ) / 2 - xG) +
        (k * ((yP + yQ) / 2)) ^ 2) * (4 * (yP - yQ)) = 0 := by rw [hthales_coord, zero_mul]
    have hexp : (((xP + xQ) / 2) * ((xP + xQ) / 2 - xG) +
        (k * ((yP + yQ) / 2)) ^ 2) * (4 * (yP - yQ)) =
        (xP + xQ) * ((xP + xQ) * (yP - yQ) - 2 * (xG * (yP - yQ))) +
          k ^ 2 * (yP + yQ) ^ 2 * (yP - yQ) := by ring
    rw [hexp, hxG_rel] at hmult
    have hfac : (xP + xQ) * ((xP + xQ) * (yP - yQ) - 2 * (yP * xQ - yQ * xP)) +
        k ^ 2 * (yP + yQ) ^ 2 * (yP - yQ) =
        (yP + yQ) * (-(xQ ^ 2 - xP ^ 2) + k ^ 2 * (yP ^ 2 - yQ ^ 2)) := by ring
    rw [hfac] at hmult
    rcases mul_eq_zero.mp hmult with h0 | h0
    · exact absurd h0 hyF_ne
    · linarith
  intro _ P' Q' a b
  have hP'_eq : P' = O + xP • u + (k * yP) • n := by dsimp [P']; rw [hP_eq, haff_frame]
  have hQ'_eq : Q' = O + xQ • u + (k * yQ) • n := by dsimp [Q']; rw [hQ_eq, haff_frame]
  have ha_sq : a ^ 2 = xP ^ 2 + (k * yP) ^ 2 := by
    dsimp [a]; have hO0 : O = O + (0 : ℝ) • u + (0 : ℝ) • n := by module
    rw [hO0, hP'_eq, dist_sq_frame hu hn hun]; ring
  have hQ'_sq : dist O Q' ^ 2 = xQ ^ 2 + (k * yQ) ^ 2 := by
    have hO0 : O = O + (0 : ℝ) • u + (0 : ℝ) • n := by module
    rw [hO0, hQ'_eq, dist_sq_frame hu hn hun]; ring
  have hdist_eq : dist O P' = dist O Q' := by
    have hsq : dist O P' ^ 2 = dist O Q' ^ 2 :=
      calc dist O P' ^ 2 = a ^ 2 := rfl
        _ = xP ^ 2 + (k * yP) ^ 2 := ha_sq
        _ = xQ ^ 2 + (k * yQ) ^ 2 := by linarith [hk_sq_rel]
        _ = dist O Q' ^ 2 := hQ'_sq.symm
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have ha_pos : 0 < a := by
    have hkyP_ne : k * yP ≠ 0 := mul_ne_zero hk hyP_ne
    have hpos : 0 < a ^ 2 := by rw [ha_sq]; positivity
    nlinarith only [hpos, dist_nonneg (x := O) (y := P')]
  have hb_pos : 0 < b := div_pos ha_pos hk_pos
  have hmem_iff : ∀ x y : ℝ,
      O + x • u + y • n ∈
        (orthogonalAffinity t k hk).symm '' (EuclideanGeometry.Sphere.mk O a : Set Plane) ↔
      (x / a) ^ 2 + (y / b) ^ 2 = 1 := by
    intro x y
    rw [AffineEquiv.image_symm, Set.mem_preimage, EuclideanGeometry.Sphere.mem_coe,
      EuclideanGeometry.mem_sphere', haff_frame]
    have hdist_iff : dist O (O + x • u + (k * y) • n) = a ↔
        dist O (O + x • u + (k * y) • n) ^ 2 = a ^ 2 :=
      ⟨fun h ↦ by rw [h], fun h ↦ (sq_eq_sq₀ dist_nonneg ha_pos.le).mp h⟩
    have hd_sq : dist O (O + x • u + (k * y) • n) ^ 2 = x ^ 2 + (k * y) ^ 2 := by
      have h0 : dist O (O + x • u + (k * y) • n) ^ 2 =
          dist (O + (0 : ℝ) • u + (0 : ℝ) • n) (O + x • u + (k * y) • n) ^ 2 := by simp
      rw [h0, dist_sq_frame hu hn hun]; simp [sq]
    rw [hdist_iff, hd_sq]
    dsimp [b]; field_simp [ha_pos.ne', hk]
  refine ⟨hdist_eq, ha_pos, ?_, ?_⟩
  · intro X hX
    rw [hdecomp X] at hX ⊢
    rw [hproj_frame]
    have h1 : dist (O + ⟪X - O, u⟫ • u) O ^ 2 = ⟪X - O, u⟫ ^ 2 := by
      calc dist (O + ⟪X - O, u⟫ • u) O ^ 2 =
            dist (O + ⟪X - O, u⟫ • u + (0 : ℝ) • n) (O + (0 : ℝ) • u + (0 : ℝ) • n) ^ 2 := by
              congr 2 <;> module
        _ = ⟪X - O, u⟫ ^ 2 := by rw [dist_sq_frame hu hn hun]; ring
    have h2 : dist (O + ⟪X - O, u⟫ • u + ⟪X - O, n⟫ • n) (O + ⟪X - O, u⟫ • u) ^ 2 =
        ⟪X - O, n⟫ ^ 2 := by
      calc dist (O + ⟪X - O, u⟫ • u + ⟪X - O, n⟫ • n) (O + ⟪X - O, u⟫ • u) ^ 2 =
            dist (O + ⟪X - O, u⟫ • u + ⟪X - O, n⟫ • n)
              (O + ⟪X - O, u⟫ • u + (0 : ℝ) • n) ^ 2 := by congr 2; module
        _ = ⟪X - O, n⟫ ^ 2 := by rw [dist_sq_frame hu hn hun]; ring
    have heq := (hmem_iff ⟪X - O, u⟫ ⟪X - O, n⟫).mp hX
    rw [div_pow, div_pow, h1, h2, ← div_pow, ← div_pow]; exact heq
  · intro hba
    set c := Real.sqrt (a ^ 2 - b ^ 2)
    refine ⟨O - c • u, O + c • u, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sub_eq_add_neg, add_comm, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.neg_mem _ (Submodule.smul_mem _ c hu_dir)) hO
    · rw [add_comm, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ c hu_dir) hO
    · have hsub : O - c • u - O = (-c) • u := by module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, hu, mul_one,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu, mul_one,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    · ext X; rw [hdecomp X, hmem_iff, mem_ellipseFociLocus_frame_iff hu hn hun hb_pos hba]
    · rw [hP_eq, mem_ellipseFociLocus_frame_iff hu hn hun hb_pos hba,
        ← hmem_iff, AffineEquiv.image_symm, Set.mem_preimage, EuclideanGeometry.Sphere.mem_coe,
        EuclideanGeometry.mem_sphere', ← hP_eq]
    · rw [hQ_eq, mem_ellipseFociLocus_frame_iff hu hn hun hb_pos hba,
        ← hmem_iff, AffineEquiv.image_symm, Set.mem_preimage, EuclideanGeometry.Sphere.mem_coe,
        EuclideanGeometry.mem_sphere', ← hQ_eq]
      exact hdist_eq.symm

/-! ### Subsection 4.2: Hyperbola from two asymptotes and a known point -/

/-- **Subsection 4.2 (`subsec:hyperbola`, `fig:hyperbolafromasymptotes`)**:
Given asymptotes through `O` with distinct non-opposite unit directions `u₁, u₂` and a point
`P = O + x • u₁ + y • u₂` (`0 < x`, `0 < y`), let `s = √(x * y)` and `B = O + s • (u₁ + u₂)`.
Then `B` lies on the angle bisector of the asymptote sector containing `P` with `s * s = x * y`,
the vertex tangent `b = perpLineThrough (lineThrough O B) B` meets the asymptotes
`AffineSubspace.mk' O (ℝ ∙ u₁)` and `AffineSubspace.mk' O (ℝ ∙ u₂)` uniquely at
`T₁ = O + (2 * s) • u₁` and `T₂ = O + (2 * s) • u₂`, and both `T₁, T₂` lie on the focal circle
`EuclideanGeometry.Sphere.mk O c` (`dist T₁ O = dist T₂ O = c`) where `a = dist B O`,
`b_semi = s * ‖u₁ - u₂‖`, and `c = √(a ^ 2 + b_semi ^ 2)` is the focal distance of the hyperbola
passing through `P` and `B`. -/
theorem hyperbola_from_asymptotes_and_point
    {O u₁ u₂ P : Plane} {x y : ℝ}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ ≠ u₂) (hnopp : u₁ ≠ -u₂)
    (hx : 0 < x) (hy : 0 < y) (hP : P = O + x • u₁ + y • u₂) :
    let s := Real.sqrt (x * y)
    let B := O + s • (u₁ + u₂)
    let b := perpLineThrough (lineThrough O B) B
    let T₁ := O + (2 * s) • u₁
    let T₂ := O + (2 * s) • u₂
    let a := dist B O
    let b_semi := s * ‖u₁ - u₂‖
    let c := Real.sqrt (a ^ 2 + b_semi ^ 2)
    let e₁ := ‖u₁ + u₂‖⁻¹ • (u₁ + u₂)
    let F₁ := O - c • e₁
    let F₂ := O + c • e₁
    ⟪B - O, u₁⟫ = ⟪B - O, u₂⟫ ∧
    s * s = x * y ∧
    ({T₁} : Set Plane) = (b : Set Plane) ∩ (AffineSubspace.mk' O (ℝ ∙ u₁) : Set Plane) ∧
    ({T₂} : Set Plane) = (b : Set Plane) ∩ (AffineSubspace.mk' O (ℝ ∙ u₂) : Set Plane) ∧
    dist T₁ O = c ∧
    dist T₂ O = c ∧
    P ∈ hyperbolaFociLocus F₁ F₂ a ∧
    B ∈ hyperbolaFociLocus F₁ F₂ a := by
  intro s B b T₁ T₂ a b_semi c e₁ F₁ F₂
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hx hy)
  have hs_sq : s * s = x * y := Real.mul_self_sqrt (mul_pos hx hy).le
  have hsum_ne : u₁ + u₂ ≠ 0 := fun h ↦ hnopp (eq_neg_of_add_eq_zero_left h)
  have hsub_ne : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
  have horth_sum_sub : ⟪u₁ + u₂, u₁ - u₂⟫ = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, norm_sq_of_unit hu₁,
      norm_sq_of_unit hu₂, inner_plane_swap u₂ u₁]; ring
  have hinner_u1_sum : ⟪u₁, u₁ + u₂⟫ = 1 + ⟪u₁, u₂⟫ := by
    rw [inner_add_right, norm_sq_of_unit hu₁]
  have hinner_u2_sum : ⟪u₂, u₁ + u₂⟫ = 1 + ⟪u₁, u₂⟫ := by
    rw [inner_add_right, norm_sq_of_unit hu₂, inner_plane_swap u₂ u₁]; ring
  have hpos_angle : 0 < 1 + ⟪u₁, u₂⟫ := by
    have hnorm_sum_sq : 0 < ‖u₁ + u₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum_ne)
    have hexp : ‖u₁ + u₂‖ ^ 2 = 2 * (1 + ⟪u₁, u₂⟫) := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        norm_sq_of_unit hu₁, norm_sq_of_unit hu₂, inner_plane_swap u₂ u₁]; ring
    linarith
  have hOB_dir : (lineThrough O B).direction = ℝ ∙ (u₁ + u₂) := by
    rw [lineThrough_def, direction_affineSpan, vectorSpan_pair]
    have hOB : O -ᵥ B = (-s) • (u₁ + u₂) := by simp [B, vsub_eq_sub]; module
    rw [hOB, Submodule.span_singleton_smul_eq (IsUnit.mk0 (-s) (neg_ne_zero.mpr hs_pos.ne'))]
  have hb_iff : ∀ X : Plane, X ∈ b ↔ ⟪X - B, u₁ + u₂⟫ = 0 := fun X ↦ by
    dsimp [b]; rw [mem_perpLineThrough_iff, vsub_eq_sub, hOB_dir,
      Submodule.mem_orthogonal_singleton_iff_inner_left]
  have hT1_inter : ({T₁} : Set Plane) =
      (b : Set Plane) ∩ (AffineSubspace.mk' O (ℝ ∙ u₁) : Set Plane) := by
    ext X
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, SetLike.mem_coe, hb_iff,
      AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro rfl
      refine ⟨?_, 2 * s, by dsimp [T₁]; abel⟩
      have hdiff : T₁ - B = s • (u₁ - u₂) := by dsimp [T₁, B]; module
      rw [hdiff, inner_smul_left, RCLike.conj_to_real, inner_plane_swap, horth_sum_sub, mul_zero]
    · rintro ⟨horth, r, hr⟩
      have hX : X = O + r • u₁ := by rw [hr]; abel
      have hdiff : X - B = (r - s) • u₁ - s • u₂ := by rw [hX]; dsimp [B]; module
      rw [hdiff, inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, hinner_u1_sum, hinner_u2_sum] at horth
      have hr_eq : r = 2 * s := by
        have hfac : (r - 2 * s) * (1 + ⟪u₁, u₂⟫) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h0
        · linarith
        · exact absurd h0 hpos_angle.ne'
      rw [hX, hr_eq]
  have hT2_inter : ({T₂} : Set Plane) =
      (b : Set Plane) ∩ (AffineSubspace.mk' O (ℝ ∙ u₂) : Set Plane) := by
    ext X
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, SetLike.mem_coe, hb_iff,
      AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro rfl
      refine ⟨?_, 2 * s, by dsimp [T₂]; abel⟩
      have hdiff : T₂ - B = (-s) • (u₁ - u₂) := by dsimp [T₂, B]; module
      rw [hdiff, inner_smul_left, RCLike.conj_to_real, inner_plane_swap, horth_sum_sub, mul_zero]
    · rintro ⟨horth, r, hr⟩
      have hX : X = O + r • u₂ := by rw [hr]; abel
      have hdiff : X - B = (-s) • u₁ + (r - s) • u₂ := by rw [hX]; dsimp [B]; module
      rw [hdiff, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, hinner_u1_sum, hinner_u2_sum] at horth
      have hr_eq : r = 2 * s := by
        have hfac : (r - 2 * s) * (1 + ⟪u₁, u₂⟫) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h0
        · linarith
        · exact absurd h0 hpos_angle.ne'
      rw [hX, hr_eq]
  have ha_val : a = s * ‖u₁ + u₂‖ := by
    dsimp [a, B]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs_pos]
  have hc_val : c = 2 * s := by
    have hpara : ‖u₁ + u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 = 4 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_add_left, inner_add_right, inner_add_right, inner_sub_left, inner_sub_right,
        inner_sub_right, norm_sq_of_unit hu₁, norm_sq_of_unit hu₂, inner_plane_swap u₂ u₁]; ring
    have hsq : a ^ 2 + b_semi ^ 2 = (2 * s) ^ 2 := by
      rw [ha_val]; dsimp [b_semi]
      calc (s * ‖u₁ + u₂‖) ^ 2 + (s * ‖u₁ - u₂‖) ^ 2 =
            s ^ 2 * (‖u₁ + u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2) := by ring
        _ = (2 * s) ^ 2 := by rw [hpara]; ring
    dsimp [c]; rw [hsq, Real.sqrt_sq (by linarith)]
  have he1_norm : ‖e₁‖ = 1 := norm_smul_inv_norm hsum_ne
  let e₂ := ‖u₁ - u₂‖⁻¹ • (u₁ - u₂)
  have he2_norm : ‖e₂‖ = 1 := norm_smul_inv_norm hsub_ne
  have he12_orth : ⟪e₁, e₂⟫ = 0 := by
    dsimp [e₁, e₂]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth_sum_sub, mul_zero]
  have hmem_hyp : ∀ u_c v_c : ℝ, u_c * v_c = s ^ 2 →
      O + u_c • u₁ + v_c • u₂ ∈ hyperbolaFociLocus F₁ F₂ a := by
    intro u_c v_c huv
    let ξ := ((u_c + v_c) / 2) * ‖u₁ + u₂‖
    let η := ((u_c - v_c) / 2) * ‖u₁ - u₂‖
    have hcoord : O + u_c • u₁ + v_c • u₂ = O + ξ • e₁ + η • e₂ := by
      dsimp [ξ, η, e₁, e₂]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hsum_ne), mul_one,
        smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hsub_ne), mul_one]
      module
    have ha_pos : 0 < a := by rw [ha_val]; exact mul_pos hs_pos (norm_pos_iff.mpr hsum_ne)
    have hb_pos : 0 < b_semi := mul_pos hs_pos (norm_pos_iff.mpr hsub_ne)
    have hquad : b_semi ^ 2 * ξ ^ 2 - a ^ 2 * η ^ 2 = a ^ 2 * b_semi ^ 2 := by
      dsimp [ξ, η, b_semi]; rw [ha_val]
      calc (s * ‖u₁ - u₂‖) ^ 2 * (((u_c + v_c) / 2) * ‖u₁ + u₂‖) ^ 2 -
            (s * ‖u₁ + u₂‖) ^ 2 * (((u_c - v_c) / 2) * ‖u₁ - u₂‖) ^ 2 =
            s ^ 2 * ‖u₁ + u₂‖ ^ 2 * ‖u₁ - u₂‖ ^ 2 * (u_c * v_c) := by ring
        _ = (s * ‖u₁ + u₂‖) ^ 2 * (s * ‖u₁ - u₂‖) ^ 2 := by rw [huv]; ring
    rw [hcoord]
    exact mem_hyperbolaFociLocus_frame_iff he1_norm he2_norm he12_orth ha_pos hb_pos ξ η hquad
  refine ⟨?_, hs_sq, hT1_inter, hT2_inter, ?_, ?_, ?_, ?_⟩
  · dsimp [B]; rw [add_sub_cancel_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      inner_plane_swap (u₁ + u₂) u₁, inner_plane_swap (u₁ + u₂) u₂,
      hinner_u1_sum, hinner_u2_sum]
  · dsimp [T₁]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu₁, mul_one,
      abs_of_pos (by linarith), hc_val]
  · dsimp [T₂]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu₂, mul_one,
      abs_of_pos (by linarith), hc_val]
  · rw [hP]; exact hmem_hyp x y (by linarith [hs_sq])
  · have hB_eq : B = O + s • u₁ + s • u₂ := by dsimp [B]; module
    rw [hB_eq]; exact hmem_hyp s s (by ring)

/-! ### Subsection 4.3: Parabola from its axis and two of its points -/

/-- **Subsection 4.3 (`subsec:parabola`, `fig:parabolafromaxis`)**:
Given axis line `t` and two points `P, Q ∉ t` with distinct orthogonal projections onto `t` and
distinct distances to `t`, take an auxiliary parabola `parabolaFocusLineLocus F' d'` with focus
`F' ∈ t`, directrix `d' = perpLineThrough t D'` (`F' ≠ D'`), and vertex `C' = midpoint ℝ F' D'`,
passing through `P`. For `q = parallelLineThrough t Q`, `E ∈ q ∩ d'`, and
`Q' ∈ q ∩ AffineSubspace.perpBisector F' E`, we have `Q' ∈ parabolaFocusLineLocus F' d'`.
The orthogonal affinity `α = orthogonalAffinity (perpLineThrough t P) k hk` sending `Q' ↦ Q`
fixes `P`, maps `parabolaFocusLineLocus F' d'` onto `parabolaFocusLineLocus F d` passing through
`P` and `Q` with vertex `C = α C' ∈ t`, focus `F ∈ t`, and directrix
`d = perpLineThrough t (EuclideanGeometry.reflection (perpLineThrough t C) F)`. Moreover, for `R`
at the intersection of the vertex tangent `c = perpLineThrough t C` with the midline of `t` and
`p_line = parallelLineThrough t P`, `lineThrough R P` intersects the parabola uniquely at `P`,
and reflecting `p_line` across `lineThrough R P` passes through `F`. -/
theorem parabola_from_axis_and_two_points
    {t : AffineSubspace ℝ Plane} (ht : IsLine t)
    {P Q F' D' E Q' : Plane}
    (hP_not_t : P ∉ t) (hQ_not_t : Q ∉ t)
    (hproj_ne :
      have : Nonempty t := ht.nonempty.to_subtype
      affineProj t P ≠ affineProj t Q)
    (hdist_ne :
      have : Nonempty t := ht.nonempty.to_subtype
      dist P (affineProj t P) ≠ dist Q (affineProj t Q))
    (hF'_t : F' ∈ t) (hD'_t : D' ∈ t) (hF'D' : F' ≠ D')
    (hP_par : P ∈ parabolaFocusLineLocus F' (perpLineThrough t D'))
    (hE_q : E ∈ parallelLineThrough t Q) (hE_d' : E ∈ perpLineThrough t D')
    (hQ'_q : Q' ∈ parallelLineThrough t Q)
    (hQ'_bis : Q' ∈ AffineSubspace.perpBisector F' E) :
    have : Nonempty t := ht.nonempty.to_subtype
    let C' := midpoint ℝ F' D'
    let s := perpLineThrough t P
    have : Nonempty s := (perpLineThrough_isLine ht P).nonempty.to_subtype
    ∃ (k : ℝ) (hk : k ≠ 0) (F : Plane),
      let α := orthogonalAffinity s k hk
      let C := α C'
      let c := perpLineThrough t C
      have : Nonempty c := (perpLineThrough_isLine ht C).nonempty.to_subtype
      let d := perpLineThrough t (EuclideanGeometry.reflection c F)
      let p_line := parallelLineThrough t P
      let R := affineProj c (midpoint ℝ P (affineProj t P))
      have : Nonempty (lineThrough R P) := ⟨⟨P, right_mem_lineThrough R P⟩⟩
      Q' ∈ parabolaFocusLineLocus F' (perpLineThrough t D') ∧
      α Q' = Q ∧
      α P = P ∧
      C ∈ t ∧
      F ∈ t ∧
      α '' parabolaFocusLineLocus F' (perpLineThrough t D') = parabolaFocusLineLocus F d ∧
      P ∈ parabolaFocusLineLocus F d ∧
      Q ∈ parabolaFocusLineLocus F d ∧
      (parabolaFocusLineLocus F d ∩ (lineThrough R P : Set Plane) = {P}) ∧
      F ∈ AffineSubspace.map
        (EuclideanGeometry.reflection (lineThrough R P)).toAffineMap p_line := by
  have : Nonempty t := ht.nonempty.to_subtype
  have : Nonempty (perpLineThrough t P) := (perpLineThrough_isLine ht P).nonempty.to_subtype
  let C' := midpoint ℝ F' D'
  have hC'_t : C' ∈ t := by
    have hmid : C' = ((1 / 2 : ℝ) • (D' -ᵥ F')) +ᵥ F' := by
      dsimp [C']; rw [midpoint_plane]; module
    rw [hmid]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hD'_t hF'_t)) hF'_t
  obtain ⟨u, n, hu, hn, hu_dir, hn_orth, hun, hdecomp, hproj_frame, _⟩ :=
    exists_unit_frame_of_isLine ht hC'_t
  have ht_eq_dir : ∀ {X : Plane} {r : ℝ}, X ∈ t → r ≠ 0 → t = lineThrough X (X + r • u) := by
    intro X r hX hr
    have hXr : X + r • u ∈ t := by
      rw [add_comm, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ r hu_dir) hX
    have hne : X ≠ X + r • u := by
      intro h; have hru : r • u = 0 := by convert sub_eq_zero.mpr h.symm using 1; abel
      rcases smul_eq_zero.mp hru with rfl | hu0
      · exact hr rfl
      · rw [hu0, norm_zero] at hu; norm_num at hu
    exact lineThrough_eq_of_mem ht hX hXr hne
  set p₀ := ⟪F' - C', u⟫
  have hF'_eq : F' = C' + p₀ • u := by
    have h0 := hdecomp F'
    have hy : ⟪F' - C', n⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (AffineSubspace.vsub_mem_direction hF'_t hC'_t) hn_orth
    rw [hy, zero_smul, add_zero] at h0; exact h0
  have hp0_ne : p₀ ≠ 0 := by
    intro h0; apply hF'D'
    have hF'C' : F' = C' := by rw [hF'_eq, h0, zero_smul, add_zero]
    have hmid : C' = (1 / 2 : ℝ) • F' + (1 / 2 : ℝ) • D' := midpoint_plane F' D'
    rw [hF'C'] at hmid
    have : F' - D' = (2 : ℝ) • (C' - ((1 / 2 : ℝ) • C' + (1 / 2 : ℝ) • D')) := by
      rw [hF'C']; module
    rw [← hmid, sub_self, smul_zero] at this; exact sub_eq_zero.mp this
  have hD'_eq : D' = C' - p₀ • u := by
    have hmid : C' = (1 / 2 : ℝ) • F' + (1 / 2 : ℝ) • D' := midpoint_plane F' D'
    rw [hF'_eq] at hmid
    have : D' - (C' - p₀ • u) =
        (2 : ℝ) • (((1 / 2 : ℝ) • (C' + p₀ • u) + (1 / 2 : ℝ) • D') - C') := by module
    rw [← hmid, sub_self, smul_zero] at this; exact sub_eq_zero.mp this
  have hd'_eq : perpLineThrough t D' =
      perpLineThrough (lineThrough C' (C' + p₀ • u)) (C' - p₀ • u) := by
    rw [hD'_eq, ht_eq_dir hC'_t hp0_ne]
  set xP := ⟪P - C', u⟫
  set yP := ⟪P - C', n⟫
  set xQ := ⟪Q - C', u⟫
  set yQ := ⟪Q - C', n⟫
  have hP_eq : P = C' + xP • u + yP • n := hdecomp P
  have hQ_eq : Q = C' + xQ • u + yQ • n := hdecomp Q
  have hyP_ne : yP ≠ 0 := by
    intro h0; apply hP_not_t
    rw [hP_eq, h0, zero_smul, add_zero, add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ xP hu_dir) hC'_t
  have hyQ_ne : yQ ≠ 0 := by
    intro h0; apply hQ_not_t
    rw [hQ_eq, h0, zero_smul, add_zero, add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ xQ hu_dir) hC'_t
  have hP_quad : yP ^ 2 = 4 * p₀ * xP := by
    have hP_mem := hP_par
    rw [hP_eq, hF'_eq, hd'_eq, mem_parabolaFocusLineLocus_frame_iff hu hn hun hp0_ne] at hP_mem
    exact hP_mem
  have hxP_ne : xP ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hP_quad; exact hyP_ne (sq_eq_zero_iff.mp hP_quad)
  have hQ'_par : Q' ∈ parabolaFocusLineLocus F' (perpLineThrough t D') := by
    have : Nonempty (perpLineThrough t D') := (perpLineThrough_isLine ht D').nonempty.to_subtype
    have hproj_E : affineProj (perpLineThrough t D') Q' = E := by
      have hQE : Q' - E ∈ (perpLineThrough t D').directionᗮ := by
        have h3 : Q' - E ∈ t.direction := by
          have : Q' - E = (Q' -ᵥ Q) - (E -ᵥ Q) := by simp [vsub_eq_sub]
          rw [this]; exact Submodule.sub_mem _ (mem_parallelLineThrough_iff.mp hQ'_q)
            (mem_parallelLineThrough_iff.mp hE_q)
        rw [perpLineThrough_def, AffineSubspace.direction_mk', Submodule.mem_orthogonal]
        intro w hw; rw [inner_plane_swap]
        exact Submodule.inner_right_of_mem_orthogonal h3 hw
      have heq : Q' = E + (Q' - E) := by abel
      conv_lhs => rw [heq]; exact affineProj_add_orthogonal hE_d' hQE
    rw [mem_parabolaFocusLineLocus_iff, ← dist_affineProj_eq_infDist, hproj_E]
    exact AffineSubspace.mem_perpBisector_iff_dist_eq.mp hQ'_bis
  set xQ' := ⟪Q' - C', u⟫
  have hQ'_eq : Q' = C' + xQ' • u + yQ • n := by
    have h0 := hdecomp Q'
    have hy : ⟪Q' - C', n⟫ = yQ := by
      have horth : ⟪Q' - Q, n⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (mem_parallelLineThrough_iff.mp hQ'_q) hn_orth
      have : Q' - C' = (Q' - Q) + (Q - C') := by abel
      rw [this, inner_add_left, horth, zero_add]
    rw [hy] at h0; exact h0
  have hQ'_quad : yQ ^ 2 = 4 * p₀ * xQ' := by
    have hmem := hQ'_par
    rw [hQ'_eq, hF'_eq, hd'_eq, mem_parabolaFocusLineLocus_frame_iff hu hn hun hp0_ne] at hmem
    exact hmem
  have hxQ'_ne_xP : xQ' ≠ xP := by
    intro h0; apply hdist_ne
    have hp1 : affineProj t P = C' + xP • u := by conv_lhs => rw [hP_eq]; exact hproj_frame xP yP
    have hp2 : affineProj t Q = C' + xQ • u := by conv_lhs => rw [hQ_eq]; exact hproj_frame xQ yQ
    have hdP : dist P (affineProj t P) ^ 2 = yP ^ 2 := by
      calc dist P (affineProj t P) ^ 2 =
            dist (C' + xP • u + yP • n) (C' + xP • u + (0 : ℝ) • n) ^ 2 := by
              congr 2; rw [hp1]; module
        _ = yP ^ 2 := by rw [dist_sq_frame hu hn hun]; ring
    have hdQ : dist Q (affineProj t Q) ^ 2 = yQ ^ 2 := by
      calc dist Q (affineProj t Q) ^ 2 =
            dist (C' + xQ • u + yQ • n) (C' + xQ • u + (0 : ℝ) • n) ^ 2 := by
              congr 2; rw [hp2]; module
        _ = yQ ^ 2 := by rw [dist_sq_frame hu hn hun]; ring
    have hy_sq_eq : yQ ^ 2 = yP ^ 2 := by rw [hQ'_quad, h0, hP_quad]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hdP.trans (hy_sq_eq.symm.trans hdQ.symm))
  have hxQ_ne_xP : xQ ≠ xP := by
    intro h0; apply hproj_ne
    have hp1 : affineProj t P = C' + xP • u := by conv_lhs => rw [hP_eq]; exact hproj_frame xP yP
    have hp2 : affineProj t Q = C' + xQ • u := by conv_lhs => rw [hQ_eq]; exact hproj_frame xQ yQ
    rw [hp1, hp2, h0]
  let k := (xQ - xP) / (xQ' - xP)
  have hk : k ≠ 0 := div_ne_zero (sub_ne_zero.mpr hxQ_ne_xP) (sub_ne_zero.mpr hxQ'_ne_xP)
  have hs_proj : ∀ x y : ℝ, affineProj (perpLineThrough t P) (C' + x • u + y • n) =
      C' + xP • u + y • n := by
    intro x y
    have hbase : C' + xP • u + y • n ∈ perpLineThrough t P := by
      rw [mem_perpLineThrough_iff, vsub_eq_sub, hP_eq]
      have hsub : C' + xP • u + y • n - (C' + xP • u + yP • n) = (y - yP) • n := by module
      rw [hsub]; exact Submodule.smul_mem _ _ hn_orth
    have horth : (x - xP) • u ∈ (perpLineThrough t P).directionᗮ := by
      rw [perpLineThrough_def, AffineSubspace.direction_mk', Submodule.mem_orthogonal]
      intro w hw; rw [inner_plane_swap]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.smul_mem t.direction _ hu_dir) hw
    have heq : C' + x • u + y • n = (C' + xP • u + y • n) + (x - xP) • u := by module
    conv_lhs => rw [heq]; exact affineProj_add_orthogonal hbase horth
  have hα_frame : ∀ x y : ℝ,
      orthogonalAffinity (perpLineThrough t P) k hk (C' + x • u + y • n) =
        C' + (xP + k * (x - xP)) • u + y • n := by
    intro x y; rw [orthogonalAffinity_apply, hs_proj]
    have hsub : C' + x • u + y • n - (C' + xP • u + y • n) = (x - xP) • u := by module
    rw [hsub, smul_smul]; module
  let p := p₀ / k
  have hp_ne : p ≠ 0 := div_ne_zero hp0_ne hk
  let α := orthogonalAffinity (perpLineThrough t P) k hk
  let C := α C'
  let F := C + p • u
  refine ⟨k, hk, F, ?_⟩
  dsimp only
  have hαQ' : α Q' = Q := by
    dsimp [α]; rw [hQ'_eq, hα_frame, hQ_eq]
    have hk_mul : xP + k * (xQ' - xP) = xQ := by
      dsimp [k]; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hxQ'_ne_xP)]; ring
    rw [hk_mul]
  have hαP : α P = P := orthogonalAffinity_apply_of_mem k hk (self_mem_perpLineThrough t P)
  have hC_eq : C = C' + (xP - k * xP) • u := by
    have h0 : C' = C' + (0 : ℝ) • u + (0 : ℝ) • n := by module
    dsimp [C, α]; (conv_lhs => rw [h0]); rw [hα_frame]; module
  have hC_t : C ∈ t := by
    rw [hC_eq, add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ hu_dir) hC'_t
  have hF_t : F ∈ t := by
    dsimp [F]; rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ p hu_dir) hC_t
  have : Nonempty (perpLineThrough t C) := (perpLineThrough_isLine ht C).nonempty.to_subtype
  have hrefl_F : EuclideanGeometry.reflection (perpLineThrough t C) F = C - p • u := by
    have horth : p • u ∈ (perpLineThrough t C).directionᗮ := by
      rw [perpLineThrough_def, AffineSubspace.direction_mk', Submodule.mem_orthogonal]
      intro w hw; rw [inner_plane_swap]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.smul_mem t.direction _ hu_dir) hw
    dsimp [F]
    rw [add_comm C, ← vadd_eq_add,
      EuclideanGeometry.reflection_orthogonal_vadd (self_mem_perpLineThrough t C) horth,
      vadd_eq_add]; module
  have hd_eq : perpLineThrough t (EuclideanGeometry.reflection (perpLineThrough t C) F) =
      perpLineThrough (lineThrough C (C + p • u)) (C - p • u) := by
    rw [hrefl_F, ht_eq_dir hC_t hp_ne]
  have hpar_eq : α '' parabolaFocusLineLocus F' (perpLineThrough t D') =
      parabolaFocusLineLocus F
        (perpLineThrough t (EuclideanGeometry.reflection (perpLineThrough t C) F)) := by
    ext Y
    rw [Set.mem_image, hd_eq]
    have hY_rel : Y = C + (⟪Y - C', u⟫ - (xP - k * xP)) • u + ⟪Y - C', n⟫ • n := by
      have h0 := hdecomp Y; rw [hC_eq]; convert h0 using 1; module
    have hY_mem_iff : Y ∈ parabolaFocusLineLocus F
          (perpLineThrough (lineThrough C (C + p • u)) (C - p • u)) ↔
        ⟪Y - C', n⟫ ^ 2 = 4 * p * (⟪Y - C', u⟫ - (xP - k * xP)) := by
      conv_lhs => rw [hY_rel]
      exact mem_parabolaFocusLineLocus_frame_iff hu hn hun hp_ne _ _
    have hX_mem_iff : ∀ X : Plane, α X = Y →
        (X ∈ parabolaFocusLineLocus F' (perpLineThrough t D') ↔
          ⟪Y - C', n⟫ ^ 2 = 4 * p₀ * (xP + k⁻¹ * (⟪Y - C', u⟫ - xP))) := by
      intro X hXY
      have hX_eq : X = C' + (xP + k⁻¹ * (⟪Y - C', u⟫ - xP)) • u + ⟪Y - C', n⟫ • n := by
        apply α.injective
        rw [hXY, hα_frame, add_sub_cancel_left, mul_inv_cancel_left₀ hk]
        have : xP + (⟪Y - C', u⟫ - xP) = ⟪Y - C', u⟫ := by ring
        rw [this]; exact hdecomp Y
      rw [hX_eq, hF'_eq, hd'_eq, mem_parabolaFocusLineLocus_frame_iff hu hn hun hp0_ne]
    constructor
    · rintro ⟨X, hX, hXY⟩
      rw [hX_mem_iff X hXY] at hX
      rw [hY_mem_iff]; dsimp [p] at *; field_simp [hk] at hX ⊢; linarith
    · intro hY
      refine ⟨α.symm Y, ?_, AffineEquiv.apply_symm_apply α Y⟩
      rw [hX_mem_iff (α.symm Y) (AffineEquiv.apply_symm_apply α Y)]
      rw [hY_mem_iff] at hY; dsimp [p] at *; field_simp [hk] at hY ⊢; linarith
  let xRel := k * xP
  have hxRel_ne : xRel ≠ 0 := mul_ne_zero hk hxP_ne
  have hP_rel : P = C + xRel • u + yP • n := by rw [hP_eq, hC_eq]; dsimp [xRel]; module
  have hyP_rel_quad : yP ^ 2 = 4 * p * xRel := by
    dsimp [p, xRel]; rw [hP_quad]; field_simp [hk]
  let R := affineProj (perpLineThrough t C) (midpoint ℝ P (affineProj t P))
  have hR_eq : R = C + (yP / 2) • n := by
    dsimp [R]
    have hprojP : affineProj t P = C + xRel • u := by
      rw [hP_eq, hproj_frame, hC_eq]; dsimp [xRel]; module
    have hmid : midpoint ℝ P (affineProj t P) = C + (yP / 2) • n + xRel • u := by
      rw [hprojP, hP_rel, midpoint_plane]; module
    have hbase : C + (yP / 2) • n ∈ perpLineThrough t C := by
      rw [mem_perpLineThrough_iff, vsub_eq_sub, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ hn_orth
    have horth : xRel • u ∈ (perpLineThrough t C).directionᗮ := by
      rw [perpLineThrough_def, AffineSubspace.direction_mk', Submodule.mem_orthogonal]
      intro w hw; rw [inner_plane_swap]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.smul_mem t.direction _ hu_dir) hw
    rw [hmid]; exact affineProj_add_orthogonal hbase horth
  have htan_inter :
      parabolaFocusLineLocus F
          (perpLineThrough t (EuclideanGeometry.reflection (perpLineThrough t C) F)) ∩
        (lineThrough R P : Set Plane) = {P} := by
    ext Z
    simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_lineThrough_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hZ_par, lam, rfl⟩
      have hZ_eq : AffineMap.lineMap R P lam =
          C + (lam * xRel) • u + ((1 + lam) * yP / 2) • n := by
        rw [lineMap_plane, hR_eq, hP_rel]; module
      rw [hZ_eq, hd_eq, mem_parabolaFocusLineLocus_frame_iff hu hn hun hp_ne] at hZ_par
      have hsq0 : (lam - 1) ^ 2 * yP ^ 2 = 0 := by
        calc (lam - 1) ^ 2 * yP ^ 2 =
              4 * (((1 + lam) * yP / 2) ^ 2 - lam * yP ^ 2) := by ring
          _ = 4 * (4 * p * (lam * xRel) - lam * (4 * p * xRel)) := by rw [hZ_par, hyP_rel_quad]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hsq0 with hlam | hy0
      · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hlam), AffineMap.lineMap_apply_one]
      · exact absurd (sq_eq_zero_iff.mp hy0) hyP_ne
    · intro hZ; rw [hZ]
      refine ⟨?_, 1, (AffineMap.lineMap_apply_one R P).symm⟩
      rw [← hpar_eq, ← hαP]; exact Set.mem_image_of_mem _ hP_par
  have : Nonempty (lineThrough R P) := ⟨⟨P, right_mem_lineThrough R P⟩⟩
  have hrefl_F_mem :
      F ∈ AffineSubspace.map (EuclideanGeometry.reflection (lineThrough R P)).toAffineMap
        (parallelLineThrough t P) := by
    let w := P - R
    have hw_eq : w = xRel • u + (yP / 2) • n := by dsimp [w]; rw [hP_rel, hR_eq]; module
    have hRP_ne : R ≠ P := by
      intro h; have h1 : ⟪w, u⟫ = 0 := by dsimp [w]; rw [h, sub_self, inner_zero_left]
      rw [hw_eq, inner_frame_u hu hn hun] at h1; exact hxRel_ne h1
    have hw_norm_sq : ⟪w, w⟫ = xRel * (xRel + p) := by
      rw [hw_eq, inner_frame hu hn hun]; linarith [hyP_rel_quad]
    let Q_on_p := P - (xRel + p) • u
    have hQ_on_p_mem : Q_on_p ∈ parallelLineThrough t P := by
      rw [mem_parallelLineThrough_iff, vsub_eq_sub]; dsimp [Q_on_p]
      have : P - (xRel + p) • u - P = (-(xRel + p)) • u := by module
      rw [this]; exact Submodule.smul_mem _ _ hu_dir
    rw [AffineSubspace.mem_map]
    refine ⟨Q_on_p, hQ_on_p_mem, ?_⟩
    change EuclideanGeometry.reflection (lineThrough R P) Q_on_p = F
    rw [EuclideanGeometry.reflection_apply_of_mem _ _ (right_mem_lineThrough R P), vadd_eq_add]
    have hdir_RP : (lineThrough R P).direction = ℝ ∙ w := by
      rw [lineThrough_def, direction_affineSpan, vectorSpan_pair]
      have hRP : R -ᵥ P = (-1 : ℝ) • w := by dsimp [w]; module
      rw [hRP, Submodule.span_singleton_smul_eq (IsUnit.mk0 (-1) (by norm_num))]
    have hwu_inner : ⟪(-(xRel + p)) • u, w⟫ = -xRel * (xRel + p) := by
      have hu_vec : (-(xRel + p)) • u = (-(xRel + p)) • u + (0 : ℝ) • n := by module
      rw [hu_vec, hw_eq, inner_frame hu hn hun]; ring
    have hrefl_vec : (lineThrough R P).direction.reflection (Q_on_p -ᵥ P) =
        (p - xRel) • u - yP • n := by
      have hv : Q_on_p -ᵥ P = (-(xRel + p)) • u := by dsimp [Q_on_p]; module
      rw [hv]
      let proj_v := (-1 : ℝ) • w
      have hproj_mem : proj_v ∈ (lineThrough R P).direction := by
        rw [hdir_RP]; exact Submodule.mem_span_singleton.mpr ⟨-1, rfl⟩
      have horth_v : (-(xRel + p)) • u - proj_v ∈ (lineThrough R P).directionᗮ := by
        rw [hdir_RP, Submodule.mem_orthogonal_singleton_iff_inner_left]
        dsimp [proj_v]
        rw [inner_sub_left, hwu_inner, inner_smul_left, RCLike.conj_to_real, hw_norm_sq]; ring
      have horth_proj :
          (lineThrough R P).direction.starProjection ((-(xRel + p)) • u - proj_v) = 0 := by
        apply (@inner_self_eq_zero ℝ Plane _ _ _ _).mp
        have hself :
            ⟪(lineThrough R P).direction.starProjection ((-(xRel + p)) • u - proj_v),
              (-(xRel + p)) • u - proj_v⟫ = 0 :=
          Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _) horth_v
        have hdiff_orth :
            ((-(xRel + p)) • u - proj_v) -
              (lineThrough R P).direction.starProjection ((-(xRel + p)) • u - proj_v) ∈
                (lineThrough R P).directionᗮ :=
          Submodule.sub_starProjection_mem_orthogonal _
        have h2 :
            ⟪(lineThrough R P).direction.starProjection ((-(xRel + p)) • u - proj_v),
              ((-(xRel + p)) • u - proj_v) -
                (lineThrough R P).direction.starProjection ((-(xRel + p)) • u - proj_v)⟫ = 0 :=
          Submodule.inner_right_of_mem_orthogonal
            (Submodule.starProjection_apply_mem _ _) hdiff_orth
        rw [inner_sub_right] at h2
        linarith
      have hproj_apply : (lineThrough R P).direction.starProjection ((-(xRel + p)) • u) =
          proj_v := by
        have hdecomp_v : (-(xRel + p)) • u = proj_v + ((-(xRel + p)) • u - proj_v) := by abel
        conv_lhs => rw [hdecomp_v]
        rw [map_add, Submodule.starProjection_eq_self_iff.mpr hproj_mem, horth_proj, add_zero]
      rw [Submodule.reflection_apply, hproj_apply]
      dsimp [proj_v]; rw [hw_eq]; module
    rw [hrefl_vec, hP_rel]; dsimp [F]; module
  refine ⟨hQ'_par, hαQ', hαP, hC_t, hF_t, hpar_eq, ?_, ?_, htan_inter, hrefl_F_mem⟩
  · rw [← hpar_eq, ← hαP]; exact Set.mem_image_of_mem _ hP_par
  · rw [← hpar_eq, ← hαQ']; exact Set.mem_image_of_mem _ hQ'_par

/-! ### Non-vacuity Witnesses -/

private lemma dist_mkPlane_eq {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    dist (mkPlane x₁ y₁) (mkPlane x₂ y₂) = r := by
  refine (sq_eq_sq₀ dist_nonneg hr).mp ?_
  rw [dist_sq_plane_eq]
  simpa using h

private lemma xAxis_isLine : IsLine (lineThrough (mkPlane 0 0) (mkPlane 1 0)) :=
  lineThrough_isLine (fun h ↦ by have := congrArg (fun p : Plane ↦ p 0) h; norm_num at this)

private lemma mem_xAxis_iff (X : Plane) :
    X ∈ lineThrough (mkPlane 0 0) (mkPlane 1 0) ↔ X 1 = 0 := by
  rw [mem_lineThrough_iff]
  constructor
  · rintro ⟨s, rfl⟩
    simp [lineMap_plane]
  · intro h1
    refine ⟨X 0, ?_⟩
    ext <;> simp [lineMap_plane, h1]

private lemma mem_xAxis_direction_iff (v : Plane) :
    v ∈ (lineThrough (mkPlane 0 0) (mkPlane 1 0)).direction ↔ v 1 = 0 := by
  have h0 : mkPlane 0 0 ∈ lineThrough (mkPlane 0 0) (mkPlane 1 0) :=
    left_mem_lineThrough _ _
  constructor
  · intro hv
    have hmem : v +ᵥ mkPlane 0 0 ∈ lineThrough (mkPlane 0 0) (mkPlane 1 0) :=
      AffineSubspace.vadd_mem_of_mem_direction hv h0
    simpa [vadd_eq_add] using (mem_xAxis_iff _).mp hmem
  · intro hv1
    have hmem : mkPlane (v 0) 0 ∈ lineThrough (mkPlane 0 0) (mkPlane 1 0) :=
      (mem_xAxis_iff _).mpr (by simp)
    have hsub : mkPlane (v 0) 0 -ᵥ mkPlane 0 0 = v := by
      ext <;> simp [vsub_eq_sub, hv1]
    rw [← hsub]
    exact AffineSubspace.vsub_mem_direction hmem h0

private lemma affineProj_xAxis (x y : ℝ) :
    have : Nonempty (lineThrough (mkPlane 0 0) (mkPlane 1 0)) := xAxis_isLine.nonempty.to_subtype
    affineProj (lineThrough (mkPlane 0 0) (mkPlane 1 0)) (mkPlane x y) = mkPlane x 0 := by
  have : Nonempty (lineThrough (mkPlane 0 0) (mkPlane 1 0)) := xAxis_isLine.nonempty.to_subtype
  have hbase : mkPlane x 0 ∈ lineThrough (mkPlane 0 0) (mkPlane 1 0) :=
    (mem_xAxis_iff _).mpr (by simp)
  have horth : mkPlane 0 y ∈ (lineThrough (mkPlane 0 0) (mkPlane 1 0)).directionᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [inner_plane_eq, (mem_xAxis_direction_iff w).mp hw]
    simp
  have hsplit : mkPlane x y = mkPlane x 0 + mkPlane 0 y := by ext <;> simp
  rw [hsplit]
  exact affineProj_add_orthogonal hbase horth

/-- Concrete rational non-vacuity witness for `ellipse_from_axis_and_two_points` on the
horizontal axis with `O = (0, 0)`, `P = (0, 10)`, `Q = (12, 8)`, `F = (6, 9)`, `G = (60, 0)`,
`F' = (6, 18)`, and scaling ratio `k = 2`. -/
theorem ellipse_from_axis_and_two_points_nonvacuous :
    let t := lineThrough (mkPlane 0 0) (mkPlane 1 0)
    let O := mkPlane 0 0
    let P := mkPlane 0 10
    let Q := mkPlane 12 8
    let F := mkPlane 6 9
    let G := mkPlane 60 0
    let F' := mkPlane 6 18
    ∃ (ht : IsLine t),
      have : Nonempty t := ht.nonempty.to_subtype
      O ∈ t ∧ F = midpoint ℝ P Q ∧ G ∈ t ∧ G ∈ lineThrough P Q ∧
      F' ∈ EuclideanGeometry.Sphere.ofDiameter O G ∧ P ∉ t ∧ F ∉ t ∧
      (2 : ℝ) ≠ 0 ∧ (0 : ℝ) < 2 ∧ orthogonalAffinity t 2 (by norm_num) F = F' ∧
      dist O (orthogonalAffinity t 2 (by norm_num) P) =
        dist O (orthogonalAffinity t 2 (by norm_num) Q) ∧
      0 < dist O (orthogonalAffinity t 2 (by norm_num) P) := by
  intro t O P Q F G F'
  refine ⟨xAxis_isLine, ?_⟩
  have : Nonempty t := xAxis_isLine.nonempty.to_subtype
  have hO : O ∈ t := (mem_xAxis_iff _).mpr (by simp [O])
  have hF : F = midpoint ℝ P Q := by
    rw [midpoint_plane]; ext <;> simp [F, P, Q] <;> norm_num
  have hGt : G ∈ t := (mem_xAxis_iff _).mpr (by simp [G])
  have hGPQ : G ∈ lineThrough P Q := by
    rw [mem_lineThrough_iff]
    refine ⟨5, ?_⟩
    rw [lineMap_plane]; ext <;> simp [G, P, Q] <;> norm_num
  have hF'_thales : F' ∈ EuclideanGeometry.Sphere.ofDiameter O G := by
    have hdiam := EuclideanGeometry.Sphere.isDiameter_ofDiameter O G
    have hmid : midpoint ℝ O G = mkPlane 30 0 := by
      rw [midpoint_plane]; ext <;> simp [O, G]; norm_num
    have hrad : (EuclideanGeometry.Sphere.ofDiameter O G).radius = 30 := by
      rw [← EuclideanGeometry.mem_sphere.mp hdiam.left_mem, ← hdiam.midpoint_eq_center, hmid]
      exact dist_mkPlane_eq (by norm_num) (by norm_num)
    rw [EuclideanGeometry.mem_sphere, ← hdiam.midpoint_eq_center, hmid, hrad]
    exact dist_mkPlane_eq (by norm_num) (by norm_num)
  have hP_not_t : P ∉ t := by rw [mem_xAxis_iff]; simp [P]
  have hF_not_t : F ∉ t := by rw [mem_xAxis_iff]; simp [F]
  have hk : (2 : ℝ) ≠ 0 := by norm_num
  have hk_pos : (0 : ℝ) < 2 := by norm_num
  have hkF : orthogonalAffinity t 2 hk F = F' := by
    rw [orthogonalAffinity_apply]
    have hproj : affineProj t F = mkPlane 6 0 := affineProj_xAxis 6 9
    rw [hproj]
    ext <;> simp [F, F']; norm_num
  have hres := ellipse_from_axis_and_two_points xAxis_isLine hO hF hGt hGPQ hF'_thales
    hP_not_t hF_not_t hk hk_pos hkF
  exact ⟨hO, hF, hGt, hGPQ, hF'_thales, hP_not_t, hF_not_t, hk, hk_pos, hkF, hres.1, hres.2.1⟩

/-- Concrete rational non-vacuity witness for `hyperbola_from_asymptotes_and_point` with
orthogonal unit asymptote directions `(1, 0)` and `(0, 1)` and point `P = (1, 4)`. -/
theorem hyperbola_from_asymptotes_and_point_nonvacuous :
    let O := mkPlane 0 0
    let u₁ := mkPlane 1 0
    let u₂ := mkPlane 0 1
    let P := mkPlane 1 4
    ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ u₁ ≠ u₂ ∧ u₁ ≠ -u₂ ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 4 ∧ P = O + (1 : ℝ) • u₁ + (4 : ℝ) • u₂ ∧
      let s := Real.sqrt ((1 : ℝ) * 4)
      let B := O + s • (u₁ + u₂)
      let a := dist B O
      let c := Real.sqrt (a ^ 2 + (s * ‖u₁ - u₂‖) ^ 2)
      let e₁ := ‖u₁ + u₂‖⁻¹ • (u₁ + u₂)
      P ∈ hyperbolaFociLocus (O - c • e₁) (O + c • e₁) a ∧
      B ∈ hyperbolaFociLocus (O - c • e₁) (O + c • e₁) a := by
  intro O u₁ u₂ P
  have hu₁ : ‖u₁‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_sq_plane_eq]; simp [u₁]
  have hu₂ : ‖u₂‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_sq_plane_eq]; simp [u₂]
  have hne : u₁ ≠ u₂ := fun h ↦ by
    have := congrArg (fun p : Plane ↦ p 0) h; norm_num [u₁, u₂] at this
  have hnopp : u₁ ≠ -u₂ := fun h ↦ by
    have := congrArg (fun p : Plane ↦ p 0) h; norm_num [u₁, u₂] at this
  have hx : (0 : ℝ) < 1 := by norm_num
  have hy : (0 : ℝ) < 4 := by norm_num
  have hP : P = O + (1 : ℝ) • u₁ + (4 : ℝ) • u₂ := by ext <;> simp [O, u₁, u₂, P]
  have hres := hyperbola_from_asymptotes_and_point hu₁ hu₂ hne hnopp hx hy hP
  exact ⟨hu₁, hu₂, hne, hnopp, hx, hy, hP, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2⟩

/-- Concrete rational non-vacuity witness for `parabola_from_axis_and_two_points` on the
horizontal axis with auxiliary parabola `y² = 4x` (`F' = (1, 0)`, `D' = (-1, 0)`), `P = (1, 2)`,
`Q = (2, 4)`, `E = (-1, 4)`, and `Q' = (4, 4)`. -/
theorem parabola_from_axis_and_two_points_nonvacuous :
    let t := lineThrough (mkPlane 0 0) (mkPlane 1 0)
    let P := mkPlane 1 2
    let Q := mkPlane 2 4
    let F' := mkPlane 1 0
    let D' := mkPlane (-1) 0
    let E := mkPlane (-1) 4
    let Q' := mkPlane 4 4
    ∃ (ht : IsLine t),
      have : Nonempty t := ht.nonempty.to_subtype
      P ∉ t ∧ Q ∉ t ∧ affineProj t P ≠ affineProj t Q ∧
      dist P (affineProj t P) ≠ dist Q (affineProj t Q) ∧
      F' ∈ t ∧ D' ∈ t ∧ F' ≠ D' ∧
      P ∈ parabolaFocusLineLocus F' (perpLineThrough t D') ∧
      E ∈ parallelLineThrough t Q ∧ E ∈ perpLineThrough t D' ∧
      Q' ∈ parallelLineThrough t Q ∧ Q' ∈ AffineSubspace.perpBisector F' E ∧
      Q' ∈ parabolaFocusLineLocus F' (perpLineThrough t D') := by
  intro t P Q F' D' E Q'
  refine ⟨xAxis_isLine, ?_⟩
  have : Nonempty t := xAxis_isLine.nonempty.to_subtype
  have hP_not_t : P ∉ t := by rw [mem_xAxis_iff]; simp [P]
  have hQ_not_t : Q ∉ t := by rw [mem_xAxis_iff]; simp [Q]
  have hprojP : affineProj t P = mkPlane 1 0 := affineProj_xAxis 1 2
  have hprojQ : affineProj t Q = mkPlane 2 0 := affineProj_xAxis 2 4
  have hproj_ne : affineProj t P ≠ affineProj t Q := by
    rw [hprojP, hprojQ]
    intro h; have := congrArg (fun p : Plane ↦ p 0) h; norm_num at this
  have hdist_ne : dist P (affineProj t P) ≠ dist Q (affineProj t Q) := by
    rw [hprojP, hprojQ]
    have hdP : dist P (mkPlane 1 0) = 2 := dist_mkPlane_eq (by norm_num) (by norm_num)
    have hdQ : dist Q (mkPlane 2 0) = 4 := dist_mkPlane_eq (by norm_num) (by norm_num)
    rw [hdP, hdQ]; norm_num
  have hF'_t : F' ∈ t := (mem_xAxis_iff _).mpr (by simp [F'])
  have hD'_t : D' ∈ t := (mem_xAxis_iff _).mpr (by simp [D'])
  have hF'D' : F' ≠ D' := fun h ↦ by
    have := congrArg (fun p : Plane ↦ p 0) h; norm_num [F', D'] at this
  have hmem_perpD' : ∀ X : Plane, X ∈ perpLineThrough t D' ↔ X 0 = -1 := by
    intro X
    rw [mem_perpLineThrough_iff, Submodule.mem_orthogonal]
    constructor
    · intro h
      have h1 := h (mkPlane 1 0) ((mem_xAxis_direction_iff _).mpr (by simp))
      rw [inner_plane_eq] at h1
      simp only [mkPlane_apply_zero, mkPlane_apply_one, vsub_eq_sub, PiLp.sub_apply,
        D', one_mul] at h1
      linarith
    · intro hX0 w hw
      rw [inner_plane_eq, (mem_xAxis_direction_iff w).mp hw]
      simp [vsub_eq_sub, D', hX0]
  have hP_par : P ∈ parabolaFocusLineLocus F' (perpLineThrough t D') := by
    have : Nonempty (perpLineThrough t D') :=
      (perpLineThrough_isLine xAxis_isLine D').nonempty.to_subtype
    rw [mem_parabolaFocusLineLocus_iff, ← dist_affineProj_eq_infDist]
    have hbase : mkPlane (-1) 2 ∈ perpLineThrough t D' := (hmem_perpD' _).mpr (by simp)
    have horth : mkPlane 2 0 ∈ (perpLineThrough t D').directionᗮ := by
      rw [perpLineThrough_def, AffineSubspace.direction_mk', Submodule.mem_orthogonal]
      intro w hw
      rw [inner_plane_swap]
      exact Submodule.inner_right_of_mem_orthogonal ((mem_xAxis_direction_iff _).mpr (by simp)) hw
    have hsplit : P = mkPlane (-1) 2 + mkPlane 2 0 := by ext <;> simp [P]; norm_num
    have hproj : affineProj (perpLineThrough t D') P = mkPlane (-1) 2 := by
      conv_lhs => rw [hsplit]
      exact affineProj_add_orthogonal hbase horth
    rw [hproj]
    have h1 : dist P F' = 2 := dist_mkPlane_eq (by norm_num) (by norm_num)
    have h2 : dist P (mkPlane (-1) 2) = 2 := dist_mkPlane_eq (by norm_num) (by norm_num)
    rw [h1, h2]
  have hE_q : E ∈ parallelLineThrough t Q := by
    rw [mem_parallelLineThrough_iff, mem_xAxis_direction_iff]; simp [E, Q, vsub_eq_sub]
  have hE_d' : E ∈ perpLineThrough t D' := (hmem_perpD' _).mpr (by simp [E])
  have hQ'_q : Q' ∈ parallelLineThrough t Q := by
    rw [mem_parallelLineThrough_iff, mem_xAxis_direction_iff]; simp [Q', Q, vsub_eq_sub]
  have hQ'_bis : Q' ∈ AffineSubspace.perpBisector F' E := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    have h1 : dist Q' F' = 5 := dist_mkPlane_eq (by norm_num) (by norm_num)
    have h2 : dist Q' E = 5 := dist_mkPlane_eq (by norm_num) (by norm_num)
    rw [h1, h2]
  obtain ⟨_, _, _, hres⟩ := parabola_from_axis_and_two_points xAxis_isLine hP_not_t hQ_not_t
    hproj_ne hdist_ne hF'_t hD'_t hF'D' hP_par hE_q hE_d' hQ'_q hQ'_bis
  exact ⟨hP_not_t, hQ_not_t, hproj_ne, hdist_ne, hF'_t, hD'_t, hF'D',
    hP_par, hE_q, hE_d', hQ'_q, hQ'_bis, hres.1⟩

end

end Papers.arxiv_2310_08919
