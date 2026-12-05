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
public import Papers.arxiv_2310_08919.QuadraticConicDefs

/-!
# Hyperbola Asymptotes from Three Points and Center

Formalization of the third part of Subsection 5.2, Part 2 of Ákos G. Horváth, *Elementary
Constructions of conic sections*, `arXiv:2310.08919v1` (`hardconicconstructions_basic.tex`,
lines 288–294):

Construction of the asymptotes `OA, OB` of a hyperbola from three points `P, Q, R` and center
`O` via a shear `σ` along `OF` (`F = midpoint ℝ P Q`) orthogonalizing `PQ` to `OF`, the
circumcircle of `△ O A' B'`, and pulling back `{A', B'}` along `σ`
(`fig:asymptotesofthehyperbola`), for a general quadratic hyperbola `q` centered at
`O = q.center`.

## Main declarations

* `Papers.arxiv_2310_08919.hyperbola_asymptotes_from_three_points_and_center`
* `Papers.arxiv_2310_08919.hyperbola_asymptotes_from_three_points_and_center_nonvacuous`

## Formalization notes

None.
-/

namespace Papers.arxiv_2310_08919

open scoped RealInnerProductSpace

public section

/-! ### Plane Coordinates, Orthonormal Line Frames, and Affine Helpers -/

private def det2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma lineThrough_direction_eq (A B : Plane) :
    (lineThrough A B).direction = ℝ ∙ (B - A) := by
  rw [lineThrough_def, direction_affineSpan, vectorSpan_pair, vsub_eq_sub,
    show A - B = (-1 : ℝ) • (B - A) by module]
  exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)) _

private lemma mem_span_orthogonal_iff {u v : Plane} :
    v ∈ (ℝ ∙ u)ᗮ ↔ ⟪v, u⟫ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h ↦ by rw [real_inner_comm]; exact h u (Submodule.mem_span_singleton_self u),
    fun h w hw ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, h, mul_zero]

private lemma exists_line_frame {l : AffineSubspace ℝ Plane} (hl : IsLine l) :
    ∃ (p₀ u n : Plane), p₀ ∈ l ∧ u ∈ l.direction ∧ n ∈ l.directionᗮ ∧
      ‖u‖ = 1 ∧ ‖n‖ = 1 ∧ ⟪u, n⟫ = 0 ∧
      (∀ X : Plane, X = p₀ + ⟪X - p₀, u⟫ • u + ⟪X - p₀, n⟫ • n) ∧
      (∀ X : Plane, X ∈ l ↔ ⟪X - p₀, n⟫ = 0) ∧
      (∀ v : Plane, v ∈ l.direction ↔ ⟪v, n⟫ = 0) := by
  obtain ⟨p₀, hp₀⟩ := hl.nonempty
  have hdir_ne : l.direction ≠ ⊥ := by
    intro hbot; have := (isLine_iff l).mp hl; rw [hbot, finrank_bot] at this; omega
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
  have hnorm_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let u : Plane := ‖u₀‖⁻¹ • u₀
  have hu_mem : u ∈ l.direction := l.direction.smul_mem _ hu₀_mem
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_plane_eq, hu_norm, one_pow]
  let n : Plane := mkPlane (-u 1) (u 0)
  have hun : ⟪u, n⟫ = 0 := by rw [inner_plane_eq]; simp [n]; ring
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 = 1 := by simp [n]; linarith
  have hn_norm : ‖n‖ = 1 := by
    have h1 : ‖n‖ ^ 2 = 1 := by rw [norm_sq_plane_eq]; exact hn_sq
    nlinarith [norm_nonneg n]
  have hspan : l.direction = ℝ ∙ u :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem u _).mpr hu_mem)
      (by rw [finrank_span_singleton (norm_ne_zero_iff.mp (by simp [hu_norm]))]
          exact ((isLine_iff l).mp hl).symm)).symm
  have hdir_iff : ∀ v : Plane, v ∈ l.direction ↔ ⟪v, n⟫ = 0 := fun v ↦ by
    rw [hspan, Submodule.mem_span_singleton]
    refine ⟨?_, fun hvn ↦ ?_⟩
    · rintro ⟨c, rfl⟩; rw [inner_smul_left, RCLike.conj_to_real, hun, mul_zero]
    · rw [inner_plane_eq] at hvn; simp only [n, mkPlane_apply_zero, mkPlane_apply_one] at hvn
      refine ⟨⟪v, u⟫, ?_⟩; ext <;>
        simp only [PiLp.smul_apply, smul_eq_mul, inner_plane_eq] <;>
        [linear_combination u 1 * hvn + v 0 * hu_sq; linear_combination -u 0 * hvn + v 1 * hu_sq]
  have hn_mem : n ∈ l.directionᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv; exact (hdir_iff v).mp hv
  have hdecomp : ∀ X : Plane, X = p₀ + ⟪X - p₀, u⟫ • u + ⟪X - p₀, n⟫ • n := fun X ↦ by
    ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      inner_plane_eq, n, mkPlane_apply_zero, mkPlane_apply_one] <;>
      [linear_combination -(X 0 - p₀ 0) * hu_sq; linear_combination -(X 1 - p₀ 1) * hu_sq]
  have hmem_iff : ∀ X : Plane, X ∈ l ↔ ⟪X - p₀, n⟫ = 0 := fun X ↦ by
    rw [← AffineSubspace.vsub_left_mem_direction_iff_mem hp₀ X, vsub_eq_sub, hdir_iff,
      show p₀ - X = -(X - p₀) by abel, inner_neg_left, neg_eq_zero]
  exact ⟨p₀, u, n, hp₀, hu_mem, hn_mem, hu_norm, hn_norm, hun, hdecomp, hmem_iff, hdir_iff⟩

private lemma basis_coords_of_det2_ne_zero {e₁ e₂ v : Plane} (hdet : det2 e₁ e₂ ≠ 0) :
    ∃ a b : ℝ, v = a • e₁ + b • e₂ := by
  refine ⟨(v 0 * e₂ 1 - v 1 * e₂ 0) / det2 e₁ e₂, (e₁ 0 * v 1 - e₁ 1 * v 0) / det2 e₁ e₂, ?_⟩
  ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    field_simp [hdet] <;> simp only [det2] <;> ring

private lemma orthonormal_det2_ne_zero {u n : Plane} (hu1 : ‖u‖ = 1) (hn1 : ‖n‖ = 1)
    (hun : ⟪u, n⟫ = 0) : det2 u n ≠ 0 := by
  have hun' : u 0 * n 0 + u 1 * n 1 = 0 := by rwa [inner_plane_eq] at hun
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_plane_eq, hu1, one_pow]
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 = 1 := by rw [← norm_sq_plane_eq, hn1, one_pow]
  have hdet_sq : (u 0 * n 1 - u 1 * n 0) ^ 2 = 1 := by
    linear_combination (u 0 ^ 2 + u 1 ^ 2) * hn_sq + hu_sq - (u 0 * n 0 + u 1 * n 1) * hun'
  intro h0; simp only [det2] at h0; rw [h0] at hdet_sq; norm_num at hdet_sq

private lemma orthonormal_inner_linComb {u n : Plane} (hu1 : ‖u‖ = 1) (hn1 : ‖n‖ = 1)
    (hun : ⟪u, n⟫ = 0) (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪a₁ • u + b₁ • n, a₂ • u + b₂ • n⟫ = a₁ * a₂ + b₁ * b₂ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu1, hn1]
  rw [real_inner_comm u n, hun]; ring

private lemma orthonormal_decomp {u n : Plane} (hu1 : ‖u‖ = 1) (hn1 : ‖n‖ = 1)
    (hun : ⟪u, n⟫ = 0) (v : Plane) : v = ⟪v, u⟫ • u + ⟪v, n⟫ • n := by
  obtain ⟨a, b, hab⟩ := basis_coords_of_det2_ne_zero (v := v) (orthonormal_det2_ne_zero hu1 hn1 hun)
  have ha : ⟪v, u⟫ = a := by
    have h1 := orthonormal_inner_linComb hu1 hn1 hun a b 1 0
    rw [one_smul, zero_smul, add_zero, ← hab] at h1; linarith
  have hb : ⟪v, n⟫ = b := by
    have h1 := orthonormal_inner_linComb hu1 hn1 hun a b 0 1
    rw [zero_smul, one_smul, zero_add, ← hab] at h1; linarith
  rw [ha, hb]; exact hab

private lemma orthonormal_inner {u n : Plane} (hu1 : ‖u‖ = 1) (hn1 : ‖n‖ = 1)
    (hun : ⟪u, n⟫ = 0) (v₁ v₂ : Plane) :
    ⟪v₁, v₂⟫ = ⟪v₁, u⟫ * ⟪v₂, u⟫ + ⟪v₁, n⟫ * ⟪v₂, n⟫ := by
  conv_lhs => rw [orthonormal_decomp hu1 hn1 hun v₁, orthonormal_decomp hu1 hn1 hun v₂]
  exact orthonormal_inner_linComb hu1 hn1 hun _ _ _ _

private lemma orthonormal_dist_sq {u n : Plane} (hu1 : ‖u‖ = 1) (hn1 : ‖n‖ = 1)
    (hun : ⟪u, n⟫ = 0) (X Y : Plane) :
    dist X Y ^ 2 = ⟪X - Y, u⟫ ^ 2 + ⟪X - Y, n⟫ ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, orthonormal_inner hu1 hn1 hun]; ring

private lemma lineMap_dist_sq (A B C : Plane) (s : ℝ) :
    dist (AffineMap.lineMap A B s) C ^ 2 =
      dist A C ^ 2 + 2 * s * ⟪A - C, B - A⟫ + s ^ 2 * dist B A ^ 2 := by
  rw [dist_sq_plane_eq, dist_sq_plane_eq, dist_sq_plane_eq, inner_plane_eq]
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  ring

private lemma sphere_line_inter_pair {A' B' C_circ : Plane} (R : ℝ) (hR : 0 ≤ R)
    (hAB' : A' ≠ B') (hA_d : dist A' C_circ ^ 2 = R ^ 2) (hB_d : dist B' C_circ ^ 2 = R ^ 2) :
    (EuclideanGeometry.Sphere.mk C_circ R : Set Plane) ∩
      (lineThrough A' B' : Set Plane) = {A', B'} := by
  ext X
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨hX_s, hX_l⟩
    rw [mem_lineThrough_iff] at hX_l; rcases hX_l with ⟨t, htX⟩
    have hX_d : dist (AffineMap.lineMap A' B' t) C_circ ^ 2 = R ^ 2 := by
      have hX_dist : dist X C_circ = R := Metric.mem_sphere.mp hX_s
      rw [← htX, hX_dist]
    have h1 := lineMap_dist_sq A' B' C_circ 1
    rw [AffineMap.lineMap_apply_one, hB_d, hA_d] at h1
    have ht := lineMap_dist_sq A' B' C_circ t
    rw [hX_d, hA_d] at ht
    have hlin : t * (t - 1) * dist B' A' ^ 2 = 0 := by linear_combination t * h1 - ht
    have ht01 := (mul_eq_zero.mp hlin).resolve_right
      (pow_ne_zero 2 (dist_ne_zero.mpr hAB'.symm))
    rcases mul_eq_zero.mp ht01 with rfl | ht1
    · left; exact htX.trans (AffineMap.lineMap_apply_zero A' B')
    · right; rw [htX, sub_eq_zero.mp ht1]; exact AffineMap.lineMap_apply_one A' B'
  · rcases h with hXA | hXB
    · rw [hXA]
      exact ⟨Metric.mem_sphere.mpr ((sq_eq_sq₀ dist_nonneg hR).mp hA_d),
        left_mem_lineThrough A' B'⟩
    · rw [hXB]
      exact ⟨Metric.mem_sphere.mpr ((sq_eq_sq₀ dist_nonneg hR).mp hB_d),
        right_mem_lineThrough A' B'⟩

private lemma affineEquiv_sub (f : Plane ≃ᵃ[ℝ] Plane) (X Y : Plane) :
    f.linear (Y - X) = f Y - f X := by
  have h1 := f.map_vadd X (Y - X)
  rw [vadd_eq_add, vadd_eq_add, sub_add_cancel] at h1; exact eq_sub_of_add_eq h1.symm

private lemma affineEquiv_mem_lineThrough {f : Plane ≃ᵃ[ℝ] Plane} {X Y Z : Plane}
    (hZ : Z ∈ lineThrough X Y) : f Z ∈ lineThrough (f X) (f Y) := by
  rw [mem_lineThrough_iff] at hZ ⊢; rcases hZ with ⟨r, rfl⟩; refine ⟨r, ?_⟩
  rw [AffineMap.lineMap_apply, f.map_vadd, map_smul, vsub_eq_sub, affineEquiv_sub,
    AffineMap.lineMap_apply, vsub_eq_sub]

private lemma lineThrough_eq_of_two_mem {A B C D : Plane} (hCD : C ≠ D)
    (hC : C ∈ lineThrough A B) (hD : D ∈ lineThrough A B) :
    lineThrough A B = lineThrough C D := by
  have hAB : A ≠ B := fun h0 ↦ by
    rw [h0, mem_lineThrough_iff] at hC hD
    rcases hC with ⟨t₁, rfl⟩; rcases hD with ⟨t₂, rfl⟩; simp at hCD
  have hDC : D - C ∈ (lineThrough A B).direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hD hC
  refine AffineSubspace.ext_of_direction_eq ?_ ⟨C, hC, left_mem_lineThrough C D⟩
  have hle : (lineThrough C D).direction ≤ (lineThrough A B).direction := by
    rw [lineThrough_direction_eq]; exact (Submodule.span_singleton_le_iff_mem _ _).mpr hDC
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (((isLine_iff _).mp (lineThrough_isLine hCD)).trans
      ((isLine_iff _).mp (lineThrough_isLine hAB)).symm)).symm

/-! ### Quadratic Conic Center, Symmetry Axes, and Affine Pullback -/

private lemma center_grad_zero {q : QuadraticConic} (hdisc : q.discriminant ≠ 0) :
    2 * q.A * q.center 0 + q.B * q.center 1 + q.D = 0 ∧
      q.B * q.center 0 + 2 * q.C * q.center 1 + q.E = 0 := by
  simp only [QuadraticConic.center_apply_zero, QuadraticConic.center_apply_one]
  constructor <;> field_simp [hdisc] <;>
    simp only [QuadraticConic.discriminant_apply] <;> ring

private lemma eval_center_add {q : QuadraticConic} (hdisc : q.discriminant ≠ 0) (v : Plane) :
    q.eval (q.center + v) = q.asymptoteQuad v + q.eval q.center := by
  obtain ⟨hg0, hg1⟩ := center_grad_zero hdisc
  simp only [QuadraticConic.eval_apply, QuadraticConic.asymptoteQuad_apply, PiLp.add_apply]
  linear_combination v 0 * hg0 + v 1 * hg1

private lemma chord_midpoint_conjugate {q : QuadraticConic} (hdisc : q.discriminant ≠ 0)
    {P Q : Plane} (hP : P ∈ q.locus) (hQ : Q ∈ q.locus) :
    q.IsConjugateDirections (midpoint ℝ P Q - q.center) (P - Q) := by
  obtain ⟨hg0, hg1⟩ := center_grad_zero hdisc
  simp only [QuadraticConic.mem_locus_iff, QuadraticConic.eval_apply] at hP hQ
  simp only [QuadraticConic.isConjugateDirections_iff, midpoint_eq_smul_add, invOf_eq_inv,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  linear_combination (hP - hQ) - (P 0 - Q 0) * hg0 - (P 1 - Q 1) * hg1

private lemma isSymmetryAxis_of_conjugate_orth {q : QuadraticConic}
    (hdisc : q.discriminant ≠ 0)
    {l : AffineSubspace ℝ Plane} (hl : IsLine l) (hO : q.center ∈ l)
    {u n : Plane} (hu : u ∈ l.direction) (hn : n ∈ l.directionᗮ)
    (hu1 : ‖u‖ = 1) (hn1 : ‖n‖ = 1)
    (hconj : q.IsConjugateDirections u n) : q.IsSymmetryAxis l := by
  refine (QuadraticConic.isSymmetryAxis_def q l).mpr ⟨hl, fun P ↦ ?_⟩
  have : Nonempty l := hl.nonempty.to_subtype
  have hspan : l.direction = ℝ ∙ u :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem u _).mpr hu)
      (by rw [finrank_span_singleton (norm_ne_zero_iff.mp (by simp [hu1]))]
          exact ((isLine_iff l).mp hl).symm)).symm
  have hun : ⟪u, n⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hu hn
  have hproj_mem : affineProj l P - q.center ∈ l.direction :=
    AffineSubspace.vsub_mem_direction (affineProj_mem l P) hO
  rw [hspan, Submodule.mem_span_singleton] at hproj_mem; obtain ⟨a, ha⟩ := hproj_mem
  have horth_u : ⟪P - affineProj l P, u⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hu (sub_affineProj_mem_orthogonal l P)
  let b : ℝ := ⟪P - affineProj l P, n⟫
  have hperp_eq : P - affineProj l P = b • n := by
    conv_lhs => rw [orthonormal_decomp hu1 hn1 hun (P - affineProj l P)]
    rw [horth_u, zero_smul, zero_add]
  have hproj_eq : affineProj l P = q.center + a • u := by rw [ha]; abel
  have hP_eq : P = q.center + (a • u + b • n) := by
    have h1 : P = affineProj l P + (P - affineProj l P) := (add_sub_cancel _ _).symm
    rw [hperp_eq, hproj_eq] at h1
    rw [h1]; module
  have hrefl_eq : reflectAcross l P = q.center + (a • u - b • n) := by
    calc reflectAcross l P = 2 • affineProj l P - P := reflectAcross_apply l P
      _ = 2 • (q.center + a • u) - (q.center + (a • u + b • n)) := by rw [hproj_eq, hP_eq]
      _ = q.center + (a • u - b • n) := by module
  intro
  rw [hrefl_eq, hP_eq, eval_center_add hdisc, eval_center_add hdisc]
  simp only [QuadraticConic.isConjugateDirections_iff] at hconj
  simp only [QuadraticConic.asymptoteQuad_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  linear_combination -2 * a * b * hconj

private noncomputable def pullConic (q : QuadraticConic) (f : Plane ≃ᵃ[ℝ] Plane)
    : QuadraticConic where
  A := q.asymptoteQuad (f.linear (mkPlane 1 0))
  B := 2 * q.A * f.linear (mkPlane 1 0) 0 * f.linear (mkPlane 0 1) 0 +
       q.B * (f.linear (mkPlane 1 0) 0 * f.linear (mkPlane 0 1) 1 +
              f.linear (mkPlane 1 0) 1 * f.linear (mkPlane 0 1) 0) +
       2 * q.C * f.linear (mkPlane 1 0) 1 * f.linear (mkPlane 0 1) 1
  C := q.asymptoteQuad (f.linear (mkPlane 0 1))
  D := (2 * q.A * f (mkPlane 0 0) 0 + q.B * f (mkPlane 0 0) 1 + q.D) * f.linear (mkPlane 1 0) 0 +
       (q.B * f (mkPlane 0 0) 0 + 2 * q.C * f (mkPlane 0 0) 1 + q.E) * f.linear (mkPlane 1 0) 1
  E := (2 * q.A * f (mkPlane 0 0) 0 + q.B * f (mkPlane 0 0) 1 + q.D) * f.linear (mkPlane 0 1) 0 +
       (q.B * f (mkPlane 0 0) 0 + 2 * q.C * f (mkPlane 0 0) 1 + q.E) * f.linear (mkPlane 0 1) 1
  F := q.eval (f (mkPlane 0 0))

private lemma pullConic_eval (q : QuadraticConic) (f : Plane ≃ᵃ[ℝ] Plane) (X : Plane) :
    (pullConic q f).eval X = q.eval (f X) := by
  have hX : f X =
      f (mkPlane 0 0) + X 0 • f.linear (mkPlane 1 0) + X 1 • f.linear (mkPlane 0 1) := by
    have h1 : X = (X 0 • mkPlane 1 0 + X 1 • mkPlane 0 1) +ᵥ mkPlane 0 0 := by
      ext <;> simp [vadd_eq_add]
    conv_lhs => rw [h1, f.map_vadd, map_add, map_smul, map_smul, vadd_eq_add]
    abel
  rw [hX]
  simp only [pullConic, QuadraticConic.eval_apply, QuadraticConic.asymptoteQuad_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma pullConic_asymptoteQuad (q : QuadraticConic) (f : Plane ≃ᵃ[ℝ] Plane) (v : Plane) :
    (pullConic q f).asymptoteQuad v = q.asymptoteQuad (f.linear v) := by
  have hv : v = v 0 • mkPlane 1 0 + v 1 • mkPlane 0 1 := by ext <;> simp
  conv_rhs => rw [hv, map_add, map_smul, map_smul]
  simp only [pullConic, QuadraticConic.asymptoteQuad_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

private lemma pullConic_isConjugateDirections (q : QuadraticConic) (f : Plane ≃ᵃ[ℝ] Plane)
    (u v : Plane) :
    (pullConic q f).IsConjugateDirections u v ↔
      q.IsConjugateDirections (f.linear u) (f.linear v) := by
  have h : (pullConic q f).asymptoteQuad (u + v) - (pullConic q f).asymptoteQuad u -
      (pullConic q f).asymptoteQuad v = q.asymptoteQuad (f.linear (u + v)) -
      q.asymptoteQuad (f.linear u) - q.asymptoteQuad (f.linear v) := by
    simp only [pullConic_asymptoteQuad]
  rw [map_add] at h
  simp only [QuadraticConic.asymptoteQuad_apply, QuadraticConic.isConjugateDirections_iff,
    PiLp.add_apply] at h ⊢
  constructor <;> intro hc <;> linarith

private lemma linearEquiv_det2_ne_zero (e : Plane ≃ₗ[ℝ] Plane) :
    det2 (e (mkPlane 1 0)) (e (mkPlane 0 1)) ≠ 0 := by
  intro hdet; set u := e (mkPlane 1 0); set v := e (mkPlane 0 1)
  have hu : u ≠ 0 := fun h0 ↦ by
    have h1 : (mkPlane 1 0) 0 = (0 : Plane) 0 :=
      congrArg (fun p ↦ p 0) (e.injective (h0.trans e.map_zero.symm))
    simp at h1
  have hv : v ≠ 0 := fun h0 ↦ by
    have h1 : (mkPlane 0 1) 1 = (0 : Plane) 1 :=
      congrArg (fun p ↦ p 1) (e.injective (h0.trans e.map_zero.symm))
    simp at h1
  have hlin : v 0 • u - u 0 • v = 0 := by
    ext <;> simp [smul_eq_mul] <;> [ring; linarith [show u 0 * v 1 - u 1 * v 0 = 0 from hdet]]
  have hzero : e (v 0 • mkPlane 1 0 - u 0 • mkPlane 0 1) = 0 := by
    rw [map_sub, map_smul, map_smul]; exact hlin
  have harg := e.injective (hzero.trans e.map_zero.symm)
  have hv0 : v 0 = 0 := by have h1 := congrArg (fun p ↦ p 0) harg; simpa using h1
  have hu0 : u 0 = 0 := by have h1 := congrArg (fun p ↦ p 1) harg; simpa using h1
  have hlin2 : v 1 • u - u 1 • v = 0 := by
    ext <;> [simp [hu0, hv0]; (simp [smul_eq_mul]; ring)]
  have hzero2 : e (v 1 • mkPlane 1 0 - u 1 • mkPlane 0 1) = 0 := by
    rw [map_sub, map_smul, map_smul]; exact hlin2
  have harg2 := e.injective (hzero2.trans e.map_zero.symm)
  have hv1 : v 1 = 0 := by have h1 := congrArg (fun p ↦ p 0) harg2; simpa using h1
  exact hv (plane_ext hv0 hv1)

private lemma pullConic_discriminant_eq (q : QuadraticConic) (f : Plane ≃ᵃ[ℝ] Plane) :
    (pullConic q f).discriminant =
      (det2 (f.linear (mkPlane 1 0)) (f.linear (mkPlane 0 1))) ^ 2 * q.discriminant := by
  simp only [pullConic, QuadraticConic.discriminant_apply, QuadraticConic.asymptoteQuad_apply,
    det2]; ring

private lemma pullConic_isHyperbola {q : QuadraticConic} (hq : q.IsHyperbola)
    (f : Plane ≃ᵃ[ℝ] Plane) : (pullConic q f).IsHyperbola := by
  have hd_pos : 0 < (det2 (f.linear (mkPlane 1 0)) (f.linear (mkPlane 0 1))) ^ 2 :=
    sq_pos_of_ne_zero (linearEquiv_det2_ne_zero f.linear)
  have hdet_eq : (pullConic q f).det3 =
      (det2 (f.linear (mkPlane 1 0)) (f.linear (mkPlane 0 1))) ^ 2 * q.det3 := by
    simp only [pullConic, QuadraticConic.det3_apply, QuadraticConic.eval_apply,
      QuadraticConic.asymptoteQuad_apply, det2]; ring
  rw [QuadraticConic.isHyperbola_iff, QuadraticConic.isNonDegenerate_iff, hdet_eq,
    pullConic_discriminant_eq]
  have hhyp := (QuadraticConic.isHyperbola_iff q).mp hq
  exact ⟨mul_ne_zero hd_pos.ne' ((QuadraticConic.isNonDegenerate_iff q).mp hhyp.1),
    mul_pos hd_pos hhyp.2⟩

private lemma pullConic_center_eq {q : QuadraticConic} (hdisc : q.discriminant ≠ 0)
    {f : Plane ≃ᵃ[ℝ] Plane} (hfO : f q.center = q.center) :
    (pullConic q f).center = q.center := by
  set q' := pullConic q f
  set O := q.center
  have hq'_disc : q'.discriminant ≠ 0 := by
    rw [show q' = pullConic q f from rfl, pullConic_discriminant_eq]
    exact mul_ne_zero (pow_ne_zero 2 (linearEquiv_det2_ne_zero f.linear)) hdisc
  have hev : ∀ v : Plane, q'.eval (O + v) = q'.asymptoteQuad v + q'.eval O := fun v ↦ by
    have hf_add : f (O + v) = O + f.linear v := by
      rw [add_comm O v, ← vadd_eq_add, f.map_vadd, hfO, vadd_eq_add, add_comm]
    rw [show q' = pullConic q f from rfl, pullConic_eval, hf_add, eval_center_add hdisc,
      ← pullConic_asymptoteQuad q f v, pullConic_eval q f O, hfO]
  have hg0 : 2 * q'.A * O 0 + q'.B * O 1 + q'.D = 0 := by
    have h1 := hev (mkPlane 1 0)
    simp only [QuadraticConic.eval_apply, QuadraticConic.asymptoteQuad_apply, PiLp.add_apply,
      mkPlane_apply_zero, mkPlane_apply_one] at h1
    linarith
  have hg1 : q'.B * O 0 + 2 * q'.C * O 1 + q'.E = 0 := by
    have h1 := hev (mkPlane 0 1)
    simp only [QuadraticConic.eval_apply, QuadraticConic.asymptoteQuad_apply, PiLp.add_apply,
      mkPlane_apply_zero, mkPlane_apply_one] at h1
    linarith
  ext <;> simp only [QuadraticConic.center_apply_zero, QuadraticConic.center_apply_one] <;>
    field_simp [hq'_disc] <;> simp only [QuadraticConic.discriminant_apply]
  · linear_combination 2 * q'.C * hg0 - q'.B * hg1
  · linear_combination 2 * q'.A * hg1 - q'.B * hg0

/-! ### Hyperbola Asymptotes from Three Points and Center -/

private lemma symmetric_hyperbola_secant_midpoint {q' : QuadraticConic} (hq' : q'.IsHyperbola)
    {O u n : Plane} (hO : O = q'.center) (hu1 : ‖u‖ = 1) (hn1 : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0)
    (hconj_un : q'.IsConjugateDirections u n)
    {Q' R' A' B' : Plane}
    (hQ'_mem : Q' ∈ q'.locus) (hR'_mem : R' ∈ q'.locus) (hQR' : Q' ≠ R')
    (hA'_line : A' ∈ lineThrough Q' R') (hB'_line : B' ∈ lineThrough Q' R') (hAB' : A' ≠ B')
    (hO_notMem : O ∉ lineThrough Q' R')
    (hA'_asym : q'.IsAsymptote (lineThrough O A'))
    (hB'_asym : q'.IsAsymptote (lineThrough O B')) :
    midpoint ℝ Q' R' = midpoint ℝ A' B' := by
  have hdisc_pos : 0 < q'.discriminant := ((QuadraticConic.isHyperbola_iff q').mp hq').2
  have hdet_ne : det2 u n ≠ 0 := orthonormal_det2_ne_zero hu1 hn1 hun
  have haq_decomp : ∀ x y : ℝ,
      q'.asymptoteQuad (x • u + y • n) = q'.asymptoteQuad u * x ^ 2 + q'.asymptoteQuad n * y ^ 2 :=
        fun x y ↦ by
    simp only [QuadraticConic.isConjugateDirections_iff] at hconj_un
    simp only [QuadraticConic.asymptoteQuad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination x * y * hconj_un
  have hac_ne : q'.asymptoteQuad u ≠ 0 ∧ q'.asymptoteQuad n ≠ 0 := by
    have hconj' := (QuadraticConic.isConjugateDirections_iff).mp hconj_un
    have hprod2 : 4 * q'.asymptoteQuad u * q'.asymptoteQuad n =
        -q'.discriminant * (det2 u n) ^ 2 := by
      simp only [QuadraticConic.asymptoteQuad_apply, QuadraticConic.discriminant_apply, det2]
      linear_combination (2 * q'.A * u 0 * n 0 + q'.B * (u 0 * n 1 + u 1 * n 0) +
        2 * q'.C * u 1 * n 1) * hconj'
    have hrhs_ne : -q'.discriminant * (det2 u n) ^ 2 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hdisc_pos.ne') (pow_ne_zero 2 hdet_ne)
    rw [← hprod2] at hrhs_ne
    exact ⟨fun h0 ↦ hrhs_ne (by rw [h0]; ring), fun h0 ↦ hrhs_ne (by rw [h0]; ring)⟩
  set G' := midpoint ℝ Q' R'
  obtain ⟨g₁, g₂, hg_coords⟩ := basis_coords_of_det2_ne_zero (v := G' - O) hdet_ne
  obtain ⟨d₁, d₂, hd_coords⟩ := basis_coords_of_det2_ne_zero (v := R' - Q') hdet_ne
  have hQ'_eq : Q' = O + (g₁ - d₁ / 2) • u + (g₂ - d₂ / 2) • n := by
    have h1 : Q' = G' - (1 / 2 : ℝ) • (R' - Q') := by
      simp only [G', midpoint_eq_smul_add]; ext <;> simp <;> ring
    have h2 : G' = O + (g₁ • u + g₂ • n) := by rw [← hg_coords]; abel
    rw [h1, h2, hd_coords]; ext <;> simp <;> ring
  have hR'_eq : R' = O + (g₁ + d₁ / 2) • u + (g₂ + d₂ / 2) • n := by
    have h1 : R' = G' + (1 / 2 : ℝ) • (R' - Q') := by
      simp only [G', midpoint_eq_smul_add]; ext <;> simp <;> ring
    have h2 : G' = O + (g₁ • u + g₂ • n) := by rw [← hg_coords]; abel
    rw [h1, h2, hd_coords]; ext <;> simp <;> ring
  have horth_g_d : q'.asymptoteQuad u * g₁ * d₁ + q'.asymptoteQuad n * g₂ * d₂ = 0 := by
    have hQR_eval : q'.eval Q' - q'.eval R' = 0 := by
      simp only [QuadraticConic.mem_locus_iff] at hQ'_mem hR'_mem; linarith
    have hQ1 : Q' = q'.center + ((g₁ - d₁ / 2) • u + (g₂ - d₂ / 2) • n) := by
      rw [← hO, hQ'_eq]; module
    have hR1 : R' = q'.center + ((g₁ + d₁ / 2) • u + (g₂ + d₂ / 2) • n) := by
      rw [← hO, hR'_eq]; module
    rw [hQ1, hR1, eval_center_add hdisc_pos.ne', eval_center_add hdisc_pos.ne',
      haq_decomp, haq_decomp] at hQR_eval
    linarith
  have hline_param : ∀ X ∈ lineThrough Q' R', ∃ s : ℝ,
      X - O = (g₁ + s * d₁) • u + (g₂ + s * d₂) • n := fun X hX ↦ by
    rw [mem_lineThrough_iff] at hX; rcases hX with ⟨t, rfl⟩; refine ⟨t - 1 / 2, ?_⟩
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, hd_coords]
    have hQ1 : Q' - O = (g₁ - d₁ / 2) • u + (g₂ - d₂ / 2) • n := by rw [hQ'_eq]; module
    calc (t • (d₁ • u + d₂ • n) + Q') - O = (Q' - O) + t • (d₁ • u + d₂ • n) := by abel
      _ = (g₁ + (t - 1 / 2) * d₁) • u + (g₂ + (t - 1 / 2) * d₂) • n := by rw [hQ1]; module
  obtain ⟨sA, hsA⟩ := hline_param A' hA'_line; obtain ⟨sB, hsB⟩ := hline_param B' hB'_line
  have hsAB : sA ≠ sB := fun h0 ↦ hAB' (sub_left_inj.mp (by rw [hsA, hsB, h0]))
  have hasym_quad : ∀ X : Plane, q'.IsAsymptote (lineThrough O X) →
      q'.asymptoteQuad (X - O) = 0 := fun X hX ↦
    ((QuadraticConic.isAsymptote_iff).mp hX).2.2.2 (X - O)
      (by rw [lineThrough_direction_eq]; exact Submodule.mem_span_singleton_self _)
  have hA_aq := hasym_quad A' hA'_asym; have hB_aq := hasym_quad B' hB'_asym
  rw [hsA, haq_decomp] at hA_aq; rw [hsB, haq_decomp] at hB_aq
  have hd_aq_ne : q'.asymptoteQuad u * d₁ ^ 2 + q'.asymptoteQuad n * d₂ ^ 2 ≠ 0 := by
    intro h0
    have hA_c : q'.asymptoteQuad u * g₁ ^ 2 + q'.asymptoteQuad n * g₂ ^ 2 = 0 := by
      linear_combination hA_aq - sA ^ 2 * h0 - 2 * sA * horth_g_d
    have hdet_gd : (q'.asymptoteQuad u * g₁ * d₁ + q'.asymptoteQuad n * g₂ * d₂) ^ 2 -
        (q'.asymptoteQuad u * g₁ ^ 2 + q'.asymptoteQuad n * g₂ ^ 2) *
          (q'.asymptoteQuad u * d₁ ^ 2 + q'.asymptoteQuad n * d₂ ^ 2) =
        -(q'.asymptoteQuad u * q'.asymptoteQuad n) * (g₁ * d₂ - g₂ * d₁) ^ 2 := by ring
    rw [horth_g_d, hA_c, h0] at hdet_gd
    have hgd0 : g₁ * d₂ - g₂ * d₁ = 0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith)).resolve_left
        (neg_ne_zero.mpr (mul_ne_zero hac_ne.1 hac_ne.2)))
    have hd12 : d₁ ≠ 0 ∨ d₂ ≠ 0 := by
      by_contra h12; push Not at h12
      exact hQR' (sub_eq_zero.mp (by rw [hd_coords, h12.1, h12.2]; simp)).symm
    apply hO_notMem; rw [mem_lineThrough_iff]
    rcases hd12 with hd1 | hd2
    · refine ⟨1 / 2 - g₁ / d₁, ?_⟩
      rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, hd_coords, hQ'_eq,
        show g₂ = g₁ * d₂ / d₁ by field_simp [hd1]; linarith]
      ext <;> simp <;> field_simp [hd1] <;> ring
    · refine ⟨1 / 2 - g₂ / d₂, ?_⟩
      rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, hd_coords, hQ'_eq,
        show g₁ = g₂ * d₁ / d₂ by field_simp [hd2]; linarith]
      ext <;> simp <;> field_simp [hd2] <;> ring
  have hsum_sq : (q'.asymptoteQuad u * d₁ ^ 2 + q'.asymptoteQuad n * d₂ ^ 2) * (sA ^ 2 - sB ^ 2) =
    0 := by
    linear_combination hA_aq - hB_aq - 2 * (sA - sB) * horth_g_d
  have hs_sum : sA + sB = 0 := by
    have hs_sq_eq := sub_eq_zero.mp ((mul_eq_zero.mp hsum_sq).resolve_left hd_aq_ne)
    have hprod : (sA - sB) * (sA + sB) = 0 := by
      have hid : (sA - sB) * (sA + sB) - (sA ^ 2 - sB ^ 2) = 0 := by ring
      linarith
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hsAB)
  have hAB_mid : midpoint ℝ A' B' - O = g₁ • u + g₂ • n := by
    have h1 : midpoint ℝ A' B' - O = (1 / 2 : ℝ) • ((A' - O) + (B' - O)) := by
      simp only [midpoint_eq_smul_add, invOf_eq_inv]; ext <;> simp <;> ring
    rw [h1, hsA, hsB]; ext <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      [linear_combination (1 / 2 * d₁ * u 0 + 1 / 2 * d₂ * n 0) * hs_sum;
       linear_combination (1 / 2 * d₁ * u 1 + 1 / 2 * d₂ * n 1) * hs_sum]
  exact sub_left_inj.mp (hg_coords.trans hAB_mid.symm)

private lemma det3_eq_zero_of_isotropic_line {q : QuadraticConic} {A v : Plane}
    (hv : v ≠ 0) (heA : q.eval A = 0)
    (hlin : (2 * q.A * v 0 + q.B * v 1) * A 0 + (q.B * v 0 + 2 * q.C * v 1) * A 1 +
      (q.D * v 0 + q.E * v 1) = 0)
    (hquad : q.asymptoteQuad v = 0) :
    q.det3 = 0 := by
  let a : Fin 3 → ℝ := ![A 0, A 1, 1]
  let w : Fin 3 → ℝ := ![v 0, v 1, 0]
  let e : Fin 3 → ℝ := if v 1 ≠ 0 then ![1, 0, 0] else ![0, 1, 0]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
    ![q.A, q.B / 2, q.D / 2],
    ![q.B / 2, q.C, q.E / 2],
    ![q.D / 2, q.E / 2, q.F]
  ]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![a, w, e]
  have hMdet : M.det = q.det3 / 4 := by
    rw [Matrix.det_fin_three, QuadraticConic.det3_apply]
    simp only [M, Matrix.of_apply, Matrix.cons_val]; ring
  have hBdet : B.det ≠ 0 := by
    by_cases hv1 : v 1 ≠ 0
    · have hd : B.det = -v 1 := by
        dsimp only [B]; rw [Matrix.det_fin_three]; simp [a, w, e, hv1]
      rw [hd]; exact neg_ne_zero.mpr hv1
    · push Not at hv1
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (plane_ext h0 hv1)
      have hd : B.det = v 0 := by
        dsimp only [B]; rw [Matrix.det_fin_three]; simp [a, w, e, hv1]
      rw [hd]; exact hv0
  have hBMB : (B * M * Matrix.transpose B).det = 0 := by
    let α : ℝ := dotProduct a (M.mulVec e)
    let β : ℝ := dotProduct w (M.mulVec e)
    let γ : ℝ := dotProduct e (M.mulVec e)
    have heq : B * M * Matrix.transpose B =
        Matrix.of ![![0, 0, α], ![0, 0, β], ![α, β, γ]] := by
      have haa : dotProduct a (M.mulVec a) = 0 := by
        rw [QuadraticConic.eval_apply] at heA
        simp only [a, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val]
        linarith
      have haw : dotProduct a (M.mulVec w) = 0 := by
        simp only [a, w, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val]
        linarith
      have hww : dotProduct w (M.mulVec w) = 0 := by
        rw [QuadraticConic.asymptoteQuad_apply] at hquad
        simp only [w, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val]
        linarith
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [B, α, β, γ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.cons_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          M, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at haa haw hww ⊢ <;>
        linarith
    rw [heq, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val]; ring
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hMdet] at hBMB
  rcases mul_eq_zero.mp hBMB with h1 | hB2
  · rcases mul_eq_zero.mp h1 with hB1 | hq4
    · exact absurd hB1 hBdet
    · linarith
  · exact absurd hB2 hBdet

private lemma asymptoteQuad_sub_ne_zero_of_isHyperbola {q : QuadraticConic} (hq : q.IsHyperbola)
    {A B : Plane} (hA : A ∈ q.locus) (hB : B ∈ q.locus) (hAB : A ≠ B) :
    q.asymptoteQuad (B - A) ≠ 0 := by
  intro hquad
  set v : Plane := B - A
  have hv : v ≠ 0 := sub_ne_zero.mpr hAB.symm
  have heA : q.eval A = 0 := QuadraticConic.mem_locus_iff.mp hA
  have heB : q.eval (A + (1 : ℝ) • v) = 0 := by
    rw [one_smul, show A + (B - A) = B by abel]
    exact QuadraticConic.mem_locus_iff.mp hB
  have heval : q.eval (A + (1 : ℝ) • v) = q.eval A +
      ((2 * q.A * v 0 + q.B * v 1) * A 0 + (q.B * v 0 + 2 * q.C * v 1) * A 1 +
        (q.D * v 0 + q.E * v 1)) +
      q.asymptoteQuad v := by
    simp only [QuadraticConic.eval_apply, QuadraticConic.asymptoteQuad_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [heval, heA, hquad] at heB
  have hlin : (2 * q.A * v 0 + q.B * v 1) * A 0 + (q.B * v 0 + 2 * q.C * v 1) * A 1 +
      (q.D * v 0 + q.E * v 1) = 0 := by linarith
  have hnd := ((QuadraticConic.isHyperbola_iff q).mp hq).1
  exact (QuadraticConic.isNonDegenerate_iff q).mp hnd
    (det3_eq_zero_of_isotropic_line hv heA hlin hquad)

private lemma symmetric_hyperbola_secant_asymptote_intersections {q' : QuadraticConic}
    (hq' : q'.IsHyperbola)
    {O u n : Plane} (hO : O = q'.center) (hu1 : ‖u‖ = 1) (hn1 : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0)
    (hconj_un : q'.IsConjugateDirections u n)
    {Q' R' : Plane} (hQ'_mem : Q' ∈ q'.locus) (hR'_mem : R' ∈ q'.locus) (hQR' : Q' ≠ R')
    (hO_notMem : O ∉ lineThrough Q' R') :
    ∃ A' B' : Plane,
      A' ≠ B' ∧ A' ∈ lineThrough Q' R' ∧ B' ∈ lineThrough Q' R' ∧
      q'.IsAsymptote (lineThrough O A') ∧ q'.IsAsymptote (lineThrough O B') := by
  have hdisc_pos : 0 < q'.discriminant := ((QuadraticConic.isHyperbola_iff q').mp hq').2
  have hdet_ne : det2 u n ≠ 0 := orthonormal_det2_ne_zero hu1 hn1 hun
  set a : ℝ := q'.asymptoteQuad u
  set c : ℝ := q'.asymptoteQuad n
  have hac_neg : a * c < 0 := by
    have hprod2 : 4 * a * c -
        (2 * q'.A * u 0 * n 0 + q'.B * (u 0 * n 1 + u 1 * n 0) + 2 * q'.C * u 1 * n 1) ^ 2 =
        -q'.discriminant * (det2 u n) ^ 2 := by
      simp only [a, c, QuadraticConic.asymptoteQuad_apply, QuadraticConic.discriminant_apply,
        det2]
      ring
    simp only [QuadraticConic.isConjugateDirections_iff] at hconj_un
    rw [hconj_un, sq, zero_mul, sub_zero] at hprod2
    have hneg : -q'.discriminant * (det2 u n) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hdisc_pos) (sq_pos_of_ne_zero hdet_ne)
    linarith
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hac_neg; exact lt_irrefl 0 hac_neg
  have hac_ratio_pos : 0 < -a / c := by
    rw [neg_div, neg_pos, div_neg_iff]
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · left; exact ⟨by nlinarith, hc_neg⟩
    · right; exact ⟨by nlinarith, hc_pos⟩
  set m : ℝ := Real.sqrt (-a / c)
  have hm_pos : 0 < m := Real.sqrt_pos.mpr hac_ratio_pos
  have hm_sq : m ^ 2 = -a / c := Real.sq_sqrt hac_ratio_pos.le
  obtain ⟨q₁, q₂, hQ'_coords⟩ := basis_coords_of_det2_ne_zero (v := Q' - O) hdet_ne
  obtain ⟨d₁, d₂, hd_coords⟩ := basis_coords_of_det2_ne_zero (v := R' - Q') hdet_ne
  have haq_decomp : ∀ x y : ℝ, q'.asymptoteQuad (x • u + y • n) = a * x ^ 2 + c * y ^ 2 :=
      fun x y ↦ by
    simp only [QuadraticConic.isConjugateDirections_iff] at hconj_un
    simp only [a, c, QuadraticConic.asymptoteQuad_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    linear_combination x * y * hconj_un
  have hd_aq_ne : a * d₁ ^ 2 + c * d₂ ^ 2 ≠ 0 := by
    rw [← haq_decomp, ← hd_coords]
    exact asymptoteQuad_sub_ne_zero_of_isHyperbola hq' hQ'_mem hR'_mem hQR'
  have hden_prod : (d₂ - m * d₁) * (d₂ + m * d₁) ≠ 0 := by
    have hid : c * ((d₂ - m * d₁) * (d₂ + m * d₁)) = a * d₁ ^ 2 + c * d₂ ^ 2 := by
      calc c * ((d₂ - m * d₁) * (d₂ + m * d₁)) = c * d₂ ^ 2 - c * m ^ 2 * d₁ ^ 2 := by ring
        _ = c * d₂ ^ 2 - c * (-a / c) * d₁ ^ 2 := by rw [hm_sq]
        _ = a * d₁ ^ 2 + c * d₂ ^ 2 := by field_simp [hc_ne]; ring
    intro h0
    rw [h0, mul_zero] at hid
    exact hd_aq_ne hid.symm
  have hden₁ : d₂ - m * d₁ ≠ 0 := (mul_ne_zero_iff.mp hden_prod).1
  have hden₂ : d₂ + m * d₁ ≠ 0 := (mul_ne_zero_iff.mp hden_prod).2
  set t₁ : ℝ := (m * q₁ - q₂) / (d₂ - m * d₁)
  set t₂ : ℝ := (-m * q₁ - q₂) / (d₂ + m * d₁)
  set A' : Plane := AffineMap.lineMap Q' R' t₁
  set B' : Plane := AffineMap.lineMap Q' R' t₂
  have hA'_line : A' ∈ lineThrough Q' R' := mem_lineThrough_iff.mpr ⟨t₁, rfl⟩
  have hB'_line : B' ∈ lineThrough Q' R' := mem_lineThrough_iff.mpr ⟨t₂, rfl⟩
  have hA'_sub : A' - O = (q₁ + t₁ * d₁) • u + (m * (q₁ + t₁ * d₁)) • n := by
    have hy : q₂ + t₁ * d₂ = m * (q₁ + t₁ * d₁) := by
      simp only [t₁]; field_simp [hden₁]; ring
    calc A' - O = (Q' - O) + t₁ • (R' - Q') := by
          simp only [A', AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; abel
      _ = (q₁ • u + q₂ • n) + t₁ • (d₁ • u + d₂ • n) := by rw [hQ'_coords, hd_coords]
      _ = (q₁ + t₁ * d₁) • u + (q₂ + t₁ * d₂) • n := by module
      _ = (q₁ + t₁ * d₁) • u + (m * (q₁ + t₁ * d₁)) • n := by rw [hy]
  have hB'_sub : B' - O = (q₁ + t₂ * d₁) • u + (-m * (q₁ + t₂ * d₁)) • n := by
    have hy : q₂ + t₂ * d₂ = -m * (q₁ + t₂ * d₁) := by
      simp only [t₂]; field_simp [hden₂]; ring
    calc B' - O = (Q' - O) + t₂ • (R' - Q') := by
          simp only [B', AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]; abel
      _ = (q₁ • u + q₂ • n) + t₂ • (d₁ • u + d₂ • n) := by rw [hQ'_coords, hd_coords]
      _ = (q₁ + t₂ * d₁) • u + (q₂ + t₂ * d₂) • n := by module
      _ = (q₁ + t₂ * d₁) • u + (-m * (q₁ + t₂ * d₁)) • n := by rw [hy]
  have hA'_ne_O : A' ≠ O := fun h0 ↦ hO_notMem (h0 ▸ hA'_line)
  have hB'_ne_O : B' ≠ O := fun h0 ↦ hO_notMem (h0 ▸ hB'_line)
  have hAB' : A' ≠ B' := by
    intro hAB_eq
    have hsub_eq : A' - O = B' - O := by rw [hAB_eq]
    rw [hA'_sub, hB'_sub] at hsub_eq
    have hcoord_eq : ∀ x y : ℝ, x • u + y • n = 0 → x = 0 ∧ y = 0 := fun x y hxy ↦ by
      have hu0 : ⟪x • u + y • n, u⟫ = 0 := by rw [hxy, inner_zero_left]
      have hn0 : ⟪x • u + y • n, n⟫ = 0 := by rw [hxy, inner_zero_left]
      have h1 := orthonormal_inner_linComb hu1 hn1 hun x y 1 0
      have h2 := orthonormal_inner_linComb hu1 hn1 hun x y 0 1
      rw [one_smul, zero_smul, add_zero, hu0, mul_one, mul_zero, add_zero] at h1
      rw [zero_smul, one_smul, zero_add, hn0, mul_zero, mul_one, zero_add] at h2
      exact ⟨h1.symm, h2.symm⟩
    have hdiff : ((q₁ + t₁ * d₁) - (q₁ + t₂ * d₁)) • u +
        (m * (q₁ + t₁ * d₁) - -m * (q₁ + t₂ * d₁)) • n = 0 := by
      calc ((q₁ + t₁ * d₁) - (q₁ + t₂ * d₁)) • u +
            (m * (q₁ + t₁ * d₁) - -m * (q₁ + t₂ * d₁)) • n =
          ((q₁ + t₁ * d₁) • u + (m * (q₁ + t₁ * d₁)) • n) -
            ((q₁ + t₂ * d₁) • u + (-m * (q₁ + t₂ * d₁)) • n) := by module
        _ = 0 := sub_eq_zero.mpr hsub_eq
    obtain ⟨hx_eq, hy_eq⟩ := hcoord_eq _ _ hdiff
    have hx_val : q₁ + t₁ * d₁ = 0 := by nlinarith [hm_pos]
    apply hA'_ne_O
    rw [← sub_eq_zero, hA'_sub, hx_val, zero_smul, mul_zero, zero_smul, add_zero]
  have hmk_asym : ∀ X : Plane, X ≠ O → (∃ k : ℝ, X - O = k • u + (m * k) • n ∨
      X - O = k • u + (-m * k) • n) → q'.IsAsymptote (lineThrough O X) := by
    rintro X hXO ⟨k, hk⟩
    refine (QuadraticConic.isAsymptote_iff).mpr
      ⟨hq', lineThrough_isLine hXO.symm, hO ▸ left_mem_lineThrough O X, fun v hv ↦ ?_⟩
    rw [lineThrough_direction_eq, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨s, rfl⟩
    have haq_XO : q'.asymptoteQuad (X - O) = 0 := by
      rcases hk with hk | hk <;> rw [hk, haq_decomp]
      · calc a * k ^ 2 + c * (m * k) ^ 2 = (a + c * m ^ 2) * k ^ 2 := by ring
          _ = (a + c * (-a / c)) * k ^ 2 := by rw [hm_sq]
          _ = 0 := by field_simp [hc_ne]; ring
      · calc a * k ^ 2 + c * (-m * k) ^ 2 = (a + c * m ^ 2) * k ^ 2 := by ring
          _ = (a + c * (-a / c)) * k ^ 2 := by rw [hm_sq]
          _ = 0 := by field_simp [hc_ne]; ring
    have hsmul : q'.asymptoteQuad (s • (X - O)) = s ^ 2 * q'.asymptoteQuad (X - O) := by
      simp only [QuadraticConic.asymptoteQuad_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsmul, haq_XO, mul_zero]
  exact ⟨A', B', hAB', hA'_line, hB'_line,
    hmk_asym A' hA'_ne_O ⟨q₁ + t₁ * d₁, Or.inl hA'_sub⟩,
    hmk_asym B' hB'_ne_O ⟨q₁ + t₂ * d₁, Or.inr hB'_sub⟩⟩

private lemma triangle_circumcircle_from_angle_bisector {O A' B' G' : Plane}
    {u n : Plane} (hu1 : ‖u‖ = 1) (hn1 : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0)
    (hG'_mid : G' = midpoint ℝ A' B')
    (hG'_not_axis : ⟪G' - O, n⟫ ≠ 0)
    (hAB'_not_par : ⟪A' - B', n⟫ ≠ 0)
    (hO_notMem : O ∉ lineThrough A' B')
    (hAB' : A' ≠ B')
    {a c : ℝ} (hc : c ≠ 0) (hac : a * c < 0)
    (hA'_asym : a * ⟪A' - O, u⟫ ^ 2 + c * ⟪A' - O, n⟫ ^ 2 = 0)
    (hB'_asym : a * ⟪B' - O, u⟫ ^ 2 + c * ⟪B' - O, n⟫ ^ 2 = 0) :
    let lOF := AffineSubspace.mk' O (ℝ ∙ u)
    let pG' := perpLineThrough (lineThrough A' B') G'
    ∃ M_arc C_circ : Plane,
      M_arc ∈ lOF ∧ M_arc ∈ pG' ∧ M_arc ≠ O ∧
      C_circ ∈ pG' ∧ C_circ ∈ AffineSubspace.perpBisector O M_arc ∧
      O ∈ EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) ∧
      A' ∈ EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) ∧
      B' ∈ EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) ∧
      M_arc ∈ EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) ∧
      (EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) : Set Plane) ∩
        (lineThrough A' B' : Set Plane) = {A', B'} := by
  intro lOF pG'
  set xA := ⟪A' - O, u⟫; set yA := ⟪A' - O, n⟫
  set xB := ⟪B' - O, u⟫; set yB := ⟪B' - O, n⟫
  have hA'_eq : A' = O + xA • u + yA • n := by
    have h1 := orthonormal_decomp hu1 hn1 hun (A' - O)
    calc A' = O + (A' - O) := by abel
      _ = O + xA • u + yA • n := by rw [h1]; module
  have hB'_eq : B' = O + xB • u + yB • n := by
    have h1 := orthonormal_decomp hu1 hn1 hun (B' - O)
    calc B' = O + (B' - O) := by abel
      _ = O + xB • u + yB • n := by rw [h1]; module
  have hG'_eq : G' = O + ((xA + xB) / 2) • u + ((yA + yB) / 2) • n := by
    rw [hG'_mid, midpoint_eq_smul_add, hA'_eq, hB'_eq]; ext <;> simp <;> ring
  have hcoord : ∀ p q : ℝ, ⟪p • u + q • n, u⟫ = p ∧ ⟪p • u + q • n, n⟫ = q := fun p q ↦
    ⟨by have h1 := orthonormal_inner_linComb hu1 hn1 hun p q 1 0
        rw [one_smul, zero_smul, add_zero] at h1; linarith,
     by have h1 := orthonormal_inner_linComb hu1 hn1 hun p q 0 1
        rw [zero_smul, one_smul, zero_add] at h1; linarith⟩
  have hy_sum : yA + yB ≠ 0 := fun h0 ↦ hG'_not_axis (by
    rw [show G' - O = ((xA + xB) / 2) • u + ((yA + yB) / 2) • n by rw [hG'_eq]; module,
      (hcoord _ _).2]; linarith)
  have hy_diff : yA - yB ≠ 0 := fun h0 ↦ hAB'_not_par (by
    rw [show A' - B' = (xA - xB) • u + (yA - yB) • n by rw [hA'_eq, hB'_eq]; module,
      (hcoord _ _).2]; linarith)
  have hy_sq_diff : yA ^ 2 - yB ^ 2 ≠ 0 := by
    rw [show yA ^ 2 - yB ^ 2 = (yA - yB) * (yA + yB) by ring]; exact mul_ne_zero hy_diff hy_sum
  have hx_diff : xA - xB ≠ 0 := fun h0 ↦ by
    have hx_sq : xA ^ 2 - xB ^ 2 = 0 := by
      rw [show xA ^ 2 - xB ^ 2 = (xA - xB) * (xA + xB) by ring, h0, zero_mul]
    have h1 : a * (xA ^ 2 - xB ^ 2) + c * (yA ^ 2 - yB ^ 2) = 0 := by
      linear_combination hA'_asym - hB'_asym
    rw [hx_sq, mul_zero, zero_add] at h1; exact (mul_ne_zero hc hy_sq_diff) h1
  have hcross : xA * yB + yA * xB = 0 := by
    have hprod : (xA * yB - yA * xB) * (xA * yB + yA * xB) = 0 := by
      have h1 : a * c * (xA ^ 2 * yB ^ 2 - yA ^ 2 * xB ^ 2) = 0 := by
        linear_combination (c * yB ^ 2) * hA'_asym - (c * yA ^ 2) * hB'_asym
      have h2 := (mul_eq_zero.mp h1).resolve_left hac.ne
      linarith [show (xA * yB - yA * xB) * (xA * yB + yA * xB) =
        xA ^ 2 * yB ^ 2 - yA ^ 2 * xB ^ 2 by ring]
    rcases mul_eq_zero.mp hprod with hneg | hpos
    · exfalso; apply hO_notMem; rw [mem_lineThrough_iff]; refine ⟨yA / (yA - yB), ?_⟩
      have hsc_x : yA * (yA - yB)⁻¹ * (xB - xA) + xA = 0 := by
        rw [← div_eq_mul_inv]; field_simp [hy_diff]; linear_combination -hneg
      have hsc_y : yA * (yA - yB)⁻¹ * (yB - yA) + yA = 0 := by
        rw [← div_eq_mul_inv]; field_simp [hy_diff]; ring
      rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, hA'_eq, hB'_eq]
      ext <;>
        simp only [div_eq_mul_inv, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;>
        [linear_combination -(u 0 * hsc_x + n 0 * hsc_y);
         linear_combination -(u 1 * hsc_x + n 1 * hsc_y)]
    · exact hpos
  set num : ℝ := (xA ^ 2 - xB ^ 2) + (yA ^ 2 - yB ^ 2)
  have hnum_ne : num ≠ 0 := fun h0 ↦ by
    have ha_c : a - c ≠ 0 := fun hac_eq ↦ by
      have : a ^ 2 = a * c := by linear_combination a * hac_eq
      nlinarith [sq_nonneg a]
    have h1 : a * num = (a - c) * (yA ^ 2 - yB ^ 2) := by
      simp only [num]; linear_combination hA'_asym - hB'_asym
    rw [h0, mul_zero] at h1; exact (mul_ne_zero ha_c hy_sq_diff) h1.symm
  set xM : ℝ := num / (2 * (xA - xB)); set yC : ℝ := num / (4 * (yA - yB))
  set M_arc : Plane := O + xM • u; set C_circ : Plane := O + (xM / 2) • u + yC • n
  have hxM_ne : xM ≠ 0 := div_ne_zero hnum_ne (mul_ne_zero two_ne_zero hx_diff)
  have hMarc_lOF : M_arc ∈ lOF := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub, show M_arc - O = xM • u by simp [M_arc]]
    exact Submodule.mem_span_singleton.mpr ⟨xM, rfl⟩
  have hMarc_ne_O : M_arc ≠ O := fun h0 ↦ hxM_ne (by
    have h1 : M_arc - O = xM • u + (0 : ℝ) • n := by simp [M_arc]
    have h2 := (hcoord xM 0).1; rw [← h1, h0, sub_self, inner_zero_left] at h2; exact h2.symm)
  have hBA_eq : B' - A' = (xB - xA) • u + (yB - yA) • n := by rw [hA'_eq, hB'_eq]; module
  have horth_BA : ∀ Z : Plane, ⟪Z - G', B' - A'⟫ = 0 → Z ∈ pG' := fun Z hZ ↦ by
    rw [mem_perpLineThrough_iff, vsub_eq_sub, lineThrough_direction_eq, mem_span_orthogonal_iff]
    exact hZ
  have hMarc_pG' : M_arc ∈ pG' := horth_BA M_arc (by
    rw [show M_arc - G' =
      (xM - (xA + xB) / 2) • u + (-(yA + yB) / 2) • n by simp [M_arc, hG'_eq]; module,
      hBA_eq, orthonormal_inner_linComb hu1 hn1 hun]; simp only [xM,
        num]; field_simp [hx_diff]; ring)
  have hC_pG' : C_circ ∈ pG' := horth_BA C_circ (by
    rw [show C_circ - G' =
      (xM / 2 - (xA + xB) / 2) • u + (yC - (yA + yB) / 2) • n by simp [C_circ, hG'_eq]; module,
      hBA_eq, orthonormal_inner_linComb hu1 hn1 hun]; simp only [xM, yC, num]; field_simp [hx_diff,
        hy_diff]; ring)
  have hdist_CO_sq : dist C_circ O ^ 2 = (xM / 2) ^ 2 + yC ^ 2 := by
    rw [orthonormal_dist_sq hu1 hn1 hun, show C_circ - O =
      (xM / 2) • u + yC • n by simp [C_circ]; module,
      (hcoord _ _).1, (hcoord _ _).2]
  have hdist_CM : dist C_circ M_arc = dist C_circ O := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by
    rw [orthonormal_dist_sq hu1 hn1 hun, show C_circ - M_arc =
      (-xM / 2) • u + yC • n by simp [C_circ, M_arc]; module,
      (hcoord _ _).1, (hcoord _ _).2, hdist_CO_sq]; ring)
  have hden_prod : 2 * (xA - xB) * (yA - yB) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hx_diff) hy_diff
  have hA'_sph : A' ∈ EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) := by
    rw [EuclideanGeometry.mem_sphere, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
      orthonormal_dist_sq hu1 hn1 hun, hdist_CO_sq,
      show A' - C_circ = (xA - xM / 2) • u + (yA - yC) • n by rw [hA'_eq]; simp [C_circ]; module,
      (hcoord _ _).1, (hcoord _ _).2]
    apply sub_eq_zero.mp
    rw [show (xA - xM / 2) ^ 2 + (yA - yC) ^ 2 - ((xM / 2) ^ 2 + yC ^ 2) =
      xA ^ 2 - xA * xM + yA ^ 2 - 2 * yA * yC by ring]
    have hid : 2 * (xA - xB) * (yA - yB) * (xA ^ 2 - xA * xM + yA ^ 2 - 2 * yA * yC) =
        (xA * yB + yA * xB) *
          (2 * (xA * xB + yA * yB) - (xA ^ 2 + yA ^ 2 + xB ^ 2 + yB ^ 2)) := by
      simp only [xM, yC, num]; field_simp [hx_diff, hy_diff]; ring
    rw [hcross, zero_mul] at hid
    exact (mul_eq_zero.mp hid).resolve_left hden_prod
  have hB'_sph : B' ∈ EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) := by
    rw [EuclideanGeometry.mem_sphere, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
      orthonormal_dist_sq hu1 hn1 hun, hdist_CO_sq,
      show B' - C_circ = (xB - xM / 2) • u + (yB - yC) • n by rw [hB'_eq]; simp [C_circ]; module,
      (hcoord _ _).1, (hcoord _ _).2]
    apply sub_eq_zero.mp
    rw [show (xB - xM / 2) ^ 2 + (yB - yC) ^ 2 - ((xM / 2) ^ 2 + yC ^ 2) =
      xB ^ 2 - xB * xM + yB ^ 2 - 2 * yB * yC by ring]
    have hid : 2 * (xA - xB) * (yA - yB) * (xB ^ 2 - xB * xM + yB ^ 2 - 2 * yB * yC) =
        (xA * yB + yA * xB) *
          (2 * (xA * xB + yA * yB) - (xA ^ 2 + yA ^ 2 + xB ^ 2 + yB ^ 2)) := by
      simp only [xM, yC, num]; field_simp [hx_diff, hy_diff]; ring
    rw [hcross, zero_mul] at hid
    exact (mul_eq_zero.mp hid).resolve_left hden_prod
  have hinter : (EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) : Set Plane) ∩
      (lineThrough A' B' : Set Plane) = {A', B'} :=
    sphere_line_inter_pair (dist C_circ O) dist_nonneg hAB'
      ((sq_eq_sq₀ dist_nonneg dist_nonneg).mpr (EuclideanGeometry.mem_sphere.mp hA'_sph))
      ((sq_eq_sq₀ dist_nonneg dist_nonneg).mpr (EuclideanGeometry.mem_sphere.mp hB'_sph))
  exact ⟨M_arc, C_circ, hMarc_lOF, hMarc_pG', hMarc_ne_O, hC_pG',
    AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hdist_CM.symm,
    by rw [EuclideanGeometry.mem_sphere, dist_comm], hA'_sph, hB'_sph,
    by rw [EuclideanGeometry.mem_sphere, dist_comm, hdist_CM], hinter⟩

/-- **Asymptotes of a hyperbola from three points and center** (`fig:asymptotesofthehyperbola`,
lines 288–294): given `P, Q, R ∈ q.locus` and center `O = q.center`, constructs the shear `σ`
along `OF` orthogonalizing `PQ` to `OF`, the circumcircle `S_circ` of `△ O A' B'` intersecting
`lineThrough Q' R'` at `{A', B'}`, and pulls back `{A', B'}` along `σ` to obtain the points `A, B`
on `lineThrough Q R` determining the two asymptotes `OA, OB` of `q`. -/
theorem hyperbola_asymptotes_from_three_points_and_center (q : QuadraticConic) (hq : q.IsHyperbola)
    (P Q R : Plane)
    (hP_mem : P ∈ q.locus) (hQ_mem : Q ∈ q.locus) (hR_mem : R ∈ q.locus)
    (hQR : Q ≠ R)
    (hOF : q.center ≠ midpoint ℝ P Q)
    (hP_OF : P ∉ lineThrough q.center (midpoint ℝ P Q))
    (hG_OF : midpoint ℝ Q R ∉ lineThrough q.center (midpoint ℝ P Q))
    (hO_QR : q.center ∉ lineThrough Q R)
    (hQR_OF : Q - R ∉ (lineThrough q.center (midpoint ℝ P Q)).direction) :
    let O := q.center
    let F := midpoint ℝ P Q
    let G := midpoint ℝ Q R
    let lOF := lineThrough O F
    ∃ (w n : Plane) (hn : n ∈ lOF.directionᗮ) (hdet : 1 + ⟪w, n⟫ ≠ 0) (q' : QuadraticConic),
      have : Nonempty lOF := (lineThrough_isLine hOF).nonempty.to_subtype
      let σ := axialAffinity lOF w n hn hdet
      ∃ A B : Plane,
        σ O = O ∧ σ F = F ∧
        (∀ X : Plane, q'.eval (σ X) = q.eval X) ∧
        q'.IsHyperbola ∧ q'.center = O ∧
        ⟪σ P - σ Q, F - O⟫ = 0 ∧
        q'.IsSymmetryAxis lOF ∧
        σ G = midpoint ℝ (σ Q) (σ R) ∧
        σ G = midpoint ℝ (σ A) (σ B) ∧
        (∃ M_arc C_circ : Plane,
          M_arc ∈ lOF ∧
          M_arc ∈ perpLineThrough (lineThrough (σ Q) (σ R)) (σ G) ∧
          M_arc ≠ O ∧
          C_circ ∈ perpLineThrough (lineThrough (σ Q) (σ R)) (σ G) ∧
          C_circ ∈ AffineSubspace.perpBisector O M_arc ∧
          O ∈ EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) ∧
          σ A ∈ EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) ∧
          σ B ∈ EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) ∧
          M_arc ∈ EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) ∧
          (EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) : Set Plane) ∩
            (lineThrough (σ Q) (σ R) : Set Plane) = {σ A, σ B}) ∧
        A ≠ B ∧
        σ.symm (σ A) = A ∧ σ.symm (σ B) = B ∧
        A ∈ lineThrough Q R ∧ B ∈ lineThrough Q R ∧
        q.IsAsymptote (lineThrough O A) ∧ q.IsAsymptote (lineThrough O B) := by
  intro O F G lOF
  have hlOF : IsLine lOF := lineThrough_isLine hOF
  have : Nonempty lOF := hlOF.nonempty.to_subtype
  obtain ⟨_, u, n, _, hu, hn, hu1, hn1, hun, _, _, hdir_iff⟩ := exists_line_frame hlOF
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu1])
  have hO_lOF : O ∈ lOF := left_mem_lineThrough O F; have hF_lOF : F ∈ lOF :=
    right_mem_lineThrough O F
  have hlOF_mk : lOF = AffineSubspace.mk' O (ℝ ∙ u) := by
    refine AffineSubspace.ext_of_direction_eq ?_ ⟨O, hO_lOF, AffineSubspace.self_mem_mk' O _⟩
    rw [AffineSubspace.direction_mk']
    exact (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem u _).mpr hu)
      (by rw [finrank_span_singleton hu_ne]; exact ((isLine_iff lOF).mp hlOF).symm)).symm
  set s : ℝ := ⟪P - F, u⟫; set t : ℝ := ⟪P - F, n⟫
  have hPF_decomp : P - F = s • u + t • n := orthonormal_decomp hu1 hn1 hun (P - F)
  have ht_ne : t ≠ 0 := fun ht0 ↦ hP_OF
    ((AffineSubspace.vsub_left_mem_direction_iff_mem hF_lOF P).mp (by
      rw [vsub_eq_sub, show F - P = -(P - F) by abel]
      exact lOF.direction.neg_mem ((hdir_iff (P - F)).mpr ht0)))
  set w : Plane := (-s / t) • u
  have hwn : ⟪w, n⟫ = 0 := (hdir_iff w).mp (lOF.direction.smul_mem _ hu)
  have hdet : 1 + ⟪w, n⟫ ≠ 0 := by rw [hwn]; norm_num
  set σ := axialAffinity lOF w n hn hdet; set q' := pullConic q σ.symm
  have hσ_O : σ O = O := axialAffinity_apply_of_mem w n hn hdet hO_lOF
  have hσ_F : σ F = F := axialAffinity_apply_of_mem w n hn hdet hF_lOF
  have hq'_eval : ∀ X : Plane, q'.eval (σ X) = q.eval X := fun X ↦ by
    rw [pullConic_eval, σ.symm_apply_apply]
  have hdisc : q.discriminant ≠ 0 := ((QuadraticConic.isHyperbola_iff q).mp hq).2.ne'
  have hq'_hyp : q'.IsHyperbola := pullConic_isHyperbola hq σ.symm
  have hdisc'_pos : 0 < q'.discriminant := ((QuadraticConic.isHyperbola_iff q').mp hq'_hyp).2
  have hσ_symm_O : σ.symm O = O := σ.symm_apply_eq.mpr hσ_O.symm
  have hq'_center : q'.center = O := pullConic_center_eq hdisc hσ_symm_O
  have hproj_n : ∀ X : Plane, ⟪X - affineProj lOF X, n⟫ = ⟪X - F, n⟫ := fun X ↦ by
    have hdiff : affineProj lOF X - F ∈ lOF.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (affineProj_mem lOF X) hF_lOF
    rw [show X - F = (X - affineProj lOF X) + (affineProj lOF X - F) by abel, inner_add_left,
      Submodule.inner_right_of_mem_orthogonal hdiff hn, add_zero]
  have hPn : ⟪P - F, n⟫ = t := rfl
  have hσ_P : σ P = F + t • n := by
    simp only [σ, axialAffinity_apply, hproj_n, hPn]
    have h1 : P = F + (P - F) := by abel
    rw [h1, hPF_decomp]
    simp only [w, smul_smul, mul_div_cancel₀ _ ht_ne]; module
  have hQF : Q - F = (-s) • u + (-t) • n := by
    rw [show Q - F = -(P - F) by simp only [F, midpoint_eq_smul_add]; ext <;> simp <;> ring,
      hPF_decomp]; module
  have hQn : ⟪Q - F, n⟫ = -t := by
    have h1 := orthonormal_inner_linComb hu1 hn1 hun (-s) (-t) 0 1
    simp only [zero_smul, one_smul, zero_add] at h1; rw [hQF]; linarith
  have hσ_Q : σ Q = F - t • n := by
    simp only [σ, axialAffinity_apply, hproj_n, hQn]
    have h1 : Q = F + (Q - F) := by abel
    rw [h1, hQF]
    simp only [w, smul_smul, show (-t) * (-s / t) = s by field_simp [ht_ne]]
    module
  have hPQ'_orth : ⟪σ P - σ Q, F - O⟫ = 0 := by
    have hFO : F - O ∈ lOF.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hF_lOF hO_lOF
    rw [show σ P - σ Q = (2 * t) • n by rw [hσ_P, hσ_Q]; module,
      inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      Submodule.inner_right_of_mem_orthogonal hFO hn, mul_zero]
  have hconj_un' : q'.IsConjugateDirections u n := by
    have hconj_img : q'.IsConjugateDirections (F - O) ((2 * t) • n) := by
      have hFO_symm : σ.linear.symm (F - O) = F - O :=
        σ.linear.symm_apply_eq.mpr (by rw [affineEquiv_sub, hσ_O, hσ_F])
      have h2t_symm : σ.linear.symm ((2 * t) • n) = P - Q :=
        σ.linear.symm_apply_eq.mpr (by rw [affineEquiv_sub, hσ_Q, hσ_P]; module)
      rw [pullConic_isConjugateDirections, AffineEquiv.linear_symm, hFO_symm, h2t_symm]
      exact chord_midpoint_conjugate hdisc hP_mem hQ_mem
    have hFO_dir := AffineSubspace.vsub_mem_direction hF_lOF hO_lOF
    rw [hlOF_mk, AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hFO_dir
    rcases hFO_dir with ⟨cF, hcF⟩; rw [vsub_eq_sub] at hcF
    have hcF_ne : cF ≠ 0 := fun h0 ↦ hOF (sub_eq_zero.mp (by rw [← hcF, h0, zero_smul])).symm
    have hci := (QuadraticConic.isConjugateDirections_iff).mp hconj_img
    rw [← hcF] at hci; simp only [PiLp.smul_apply, smul_eq_mul] at hci
    simp only [QuadraticConic.isConjugateDirections_iff]
    exact (mul_eq_zero.mp (by linear_combination hci : cF * (2 * t) *
      (2 * q'.A * u 0 * n 0 + q'.B * (u 0 * n 1 + u 1 * n 0) + 2 * q'.C * u 1 * n 1) =
        0)).resolve_left
      (mul_ne_zero hcF_ne (mul_ne_zero two_ne_zero ht_ne))
  have hq'_axis : q'.IsSymmetryAxis lOF :=
    isSymmetryAxis_of_conjugate_orth hdisc'_pos.ne' hlOF (hq'_center ▸ hO_lOF)
      hu hn hu1 hn1 hconj_un'
  have hσG_QR : σ G = midpoint ℝ (σ Q) (σ R) := by
    have hG1 : G = ((1 / 2 : ℝ) • (R - Q)) +ᵥ Q := by
      simp only [G, midpoint_eq_smul_add, vadd_eq_add]; ext <;> simp <;> ring
    rw [hG1, σ.map_vadd, map_smul,
      affineEquiv_sub]; simp only [midpoint_eq_smul_add, vadd_eq_add]; ext <;> simp <;> ring
  have hQ'_mem : σ Q ∈ q'.locus := by
    rw [QuadraticConic.mem_locus_iff, hq'_eval]; exact QuadraticConic.mem_locus_iff.mp hQ_mem
  have hR'_mem : σ R ∈ q'.locus := by
    rw [QuadraticConic.mem_locus_iff, hq'_eval]; exact QuadraticConic.mem_locus_iff.mp hR_mem
  have hQR' : σ Q ≠ σ R := fun h ↦ hQR (σ.injective h)
  have hO_notMem_QR' : O ∉ lineThrough (σ Q) (σ R) := fun hO' ↦ hO_QR (by
    have h1 := affineEquiv_mem_lineThrough (f := σ.symm) hO'
    rwa [σ.symm_apply_eq.mpr hσ_O.symm, σ.symm_apply_apply, σ.symm_apply_apply] at h1)
  obtain ⟨A', B', hAB', hA'_line, hB'_line, hA'_asym, hB'_asym⟩ :=
    symmetric_hyperbola_secant_asymptote_intersections hq'_hyp hq'_center.symm
      hu1 hn1 hun hconj_un' hQ'_mem hR'_mem hQR' hO_notMem_QR'
  set A : Plane := σ.symm A'
  set B : Plane := σ.symm B'
  have hA_eq : σ A = A' := σ.apply_symm_apply A'
  have hB_eq : σ B = B' := σ.apply_symm_apply B'
  have hAB : A ≠ B := fun h ↦ hAB' (by rw [← hA_eq, ← hB_eq, h])
  have hA_line : A ∈ lineThrough Q R := by
    have h1 := affineEquiv_mem_lineThrough (f := σ.symm) hA'_line
    rwa [σ.symm_apply_apply, σ.symm_apply_apply] at h1
  have hB_line : B ∈ lineThrough Q R := by
    have h1 := affineEquiv_mem_lineThrough (f := σ.symm) hB'_line
    rwa [σ.symm_apply_apply, σ.symm_apply_apply] at h1
  have hasym_pullback : ∀ X' : Plane, q'.IsAsymptote (lineThrough O X') →
      q.IsAsymptote (lineThrough O (σ.symm X')) := fun X' hX' ↦ by
    have hX'' := (QuadraticConic.isAsymptote_iff).mp hX'
    have hOX'_ne : O ≠ X' := fun h0 ↦ by
      have hlO := (isLine_iff _).mp hX''.2.1
      rw [← h0, lineThrough_direction_eq, sub_self, Submodule.span_singleton_eq_bot.mpr rfl,
        finrank_bot] at hlO
      omega
    have hsymm_XO : σ.linear (σ.symm X' - O) = X' - O := by
      rw [affineEquiv_sub, hσ_O, σ.apply_symm_apply]
    refine (QuadraticConic.isAsymptote_iff).mpr
      ⟨hq, lineThrough_isLine (fun h0 ↦ hOX'_ne (σ.symm.injective (hσ_symm_O.trans h0))),
        left_mem_lineThrough O (σ.symm X'), fun v hv ↦ ?_⟩
    rw [lineThrough_direction_eq, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    have hpull : q'.asymptoteQuad (σ.linear (c • (σ.symm X' - O))) =
        q.asymptoteQuad (c • (σ.symm X' - O)) := by
      have h1 := pullConic_asymptoteQuad q σ.symm (σ.linear (c • (σ.symm X' - O)))
      rw [show q' = pullConic q σ.symm from rfl, h1]
      congr 1
      exact σ.linear.symm_apply_apply _
    rw [← hpull, map_smul, hsymm_XO]
    exact hX''.2.2.2 (c • (X' - O)) (by
      rw [lineThrough_direction_eq]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))
  have hA_asym : q.IsAsymptote (lineThrough O A) := hasym_pullback A' hA'_asym
  have hB_asym : q.IsAsymptote (lineThrough O B) := hasym_pullback B' hB'_asym
  have hσG_AB : σ G = midpoint ℝ (σ A) (σ B) := by
    rw [hA_eq, hB_eq]
    exact hσG_QR.trans
      (symmetric_hyperbola_secant_midpoint hq'_hyp hq'_center.symm hu1 hn1 hun hconj_un'
        hQ'_mem hR'_mem hQR' hA'_line hB'_line hAB' hO_notMem_QR' hA'_asym hB'_asym)
  have hline_QR_AB : lineThrough (σ Q) (σ R) = lineThrough A' B' :=
    lineThrough_eq_of_two_mem hAB' hA'_line hB'_line
  have hG'_not_axis : ⟪σ G - O, n⟫ ≠ 0 := by
    rw [show σ G - O =
      (G - O) + ⟪G - affineProj lOF G, n⟫ • w by simp [σ, axialAffinity_apply]; abel,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, hwn, mul_zero, add_zero]
    exact fun h0 ↦ hG_OF ((AffineSubspace.vsub_left_mem_direction_iff_mem hO_lOF G).mp (by
      rw [vsub_eq_sub, show O - G = -(G - O) by abel]
      exact lOF.direction.neg_mem ((hdir_iff (G - O)).mpr h0)))
  have hQR'_not_par : ⟪σ Q - σ R, n⟫ ≠ 0 := by
    rw [show σ Q - σ R = (Q - R) + (⟪Q - affineProj lOF Q, n⟫ - ⟪R - affineProj lOF R, n⟫) • w by
        simp [σ, axialAffinity_apply]; module,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, hwn, mul_zero, add_zero]
    exact fun h0 ↦ hQR_OF ((hdir_iff (Q - R)).mpr h0)
  have hAB'_not_par : ⟪A' - B', n⟫ ≠ 0 := by
    have hmem := AffineSubspace.vsub_mem_direction hA'_line hB'_line
    rw [lineThrough_direction_eq, Submodule.mem_span_singleton] at hmem; rcases hmem with ⟨c, hc⟩
    rw [vsub_eq_sub] at hc
    have hc_ne : c ≠ 0 := fun h0 ↦ hAB' (sub_eq_zero.mp (by rw [← hc, h0, zero_smul]))
    rw [← hc, inner_smul_left, RCLike.conj_to_real, show ⟪σ R - σ Q, n⟫ = -⟪σ Q - σ R, n⟫ by
      rw [show σ R - σ Q = -(σ Q - σ R) by abel, inner_neg_left]]
    exact mul_ne_zero hc_ne (neg_ne_zero.mpr hQR'_not_par)
  have hac_neg : q'.asymptoteQuad u * q'.asymptoteQuad n < 0 := by
    have hprod2 : 4 * q'.asymptoteQuad u * q'.asymptoteQuad n -
        (2 * q'.A * u 0 * n 0 + q'.B * (u 0 * n 1 + u 1 * n 0) + 2 * q'.C * u 1 * n 1) ^ 2 =
        -q'.discriminant * (det2 u n) ^ 2 := by
      simp only [QuadraticConic.asymptoteQuad_apply, QuadraticConic.discriminant_apply, det2]; ring
    simp only [QuadraticConic.isConjugateDirections_iff] at hconj_un'
    rw [hconj_un', sq, zero_mul, sub_zero] at hprod2
    have hneg : -q'.discriminant * (det2 u n) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hdisc'_pos)
        (sq_pos_of_ne_zero (orthonormal_det2_ne_zero hu1 hn1 hun))
    linarith
  have hasym_coord : ∀ X : Plane, q'.IsAsymptote (lineThrough O X) →
      q'.asymptoteQuad u * ⟪X - O, u⟫ ^ 2 + q'.asymptoteQuad n * ⟪X - O, n⟫ ^ 2 = 0 := fun X hX ↦ by
    have h0 := ((QuadraticConic.isAsymptote_iff).mp hX).2.2.2 (X - O)
      (by rw [lineThrough_direction_eq]; exact Submodule.mem_span_singleton_self _)
    conv_lhs at h0 => rw [orthonormal_decomp hu1 hn1 hun (X - O)]
    simp only [QuadraticConic.isConjugateDirections_iff] at hconj_un'
    simp only [QuadraticConic.asymptoteQuad_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at h0 ⊢
    linear_combination h0 - ⟪X - O, u⟫ * ⟪X - O, n⟫ * hconj_un'
  have hσG_AB' : σ G = midpoint ℝ A' B' := by rwa [← hA_eq, ← hB_eq]
  obtain ⟨M_arc, C_circ, hM_lOF, hM_pG, hM_ne, hC_pG, hC_pb, hO_s, hA_s, hB_s, hM_s, hinter⟩ :=
    triangle_circumcircle_from_angle_bisector hu1 hn1 hun hσG_AB' hG'_not_axis hAB'_not_par
      (hline_QR_AB ▸ hO_notMem_QR') hAB' (fun h0 ↦ by rw [h0] at hac_neg; simp at hac_neg) hac_neg
      (hasym_coord A' hA'_asym) (hasym_coord B' hB'_asym)
  have hM_lOF' : M_arc ∈ lOF := by rwa [hlOF_mk]
  have hM_pG' : M_arc ∈ perpLineThrough (lineThrough (σ Q) (σ R)) (σ G) := by rwa [hline_QR_AB]
  have hC_pG' : C_circ ∈ perpLineThrough (lineThrough (σ Q) (σ R)) (σ G) := by rwa [hline_QR_AB]
  have hA_s' : σ A ∈ EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) := by rwa [hA_eq]
  have hB_s' : σ B ∈ EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) := by rwa [hB_eq]
  have hinter' : (EuclideanGeometry.Sphere.mk C_circ (dist C_circ O) : Set Plane) ∩
      (lineThrough (σ Q) (σ R) : Set Plane) = {σ A, σ B} := by
    rw [hline_QR_AB, hA_eq, hB_eq]; exact hinter
  exact ⟨w, n, hn, hdet, q', A, B, hσ_O, hσ_F, hq'_eval, hq'_hyp, hq'_center, hPQ'_orth,
    hq'_axis, hσG_QR, hσG_AB, ⟨M_arc, C_circ, hM_lOF', hM_pG', hM_ne, hC_pG', hC_pb, hO_s, hA_s',
      hB_s', hM_s, hinter'⟩,
    hAB, σ.symm_apply_apply A, σ.symm_apply_apply B, hA_line, hB_line, hA_asym, hB_asym⟩

/-! ### Concrete Non-Vacuity Witness -/

private lemma mkPlane_ne_zero (x₁ x₂ y₁ y₂ : ℝ) (h : x₁ ≠ x₂) :
    mkPlane x₁ y₁ ≠ mkPlane x₂ y₂ :=
  fun heq ↦ h (by simpa using congrArg (fun p ↦ p 0) heq)

private lemma mkPlane_ne_one (x₁ x₂ y₁ y₂ : ℝ) (h : y₁ ≠ y₂) :
    mkPlane x₁ y₁ ≠ mkPlane x₂ y₂ :=
  fun heq ↦ h (by simpa using congrArg (fun p ↦ p 1) heq)

private lemma mkPlane_notMem_lineThrough {x₁ y₁ x₂ y₂ x y : ℝ}
    (h : (x - x₁) * (y₂ - y₁) ≠ (y - y₁) * (x₂ - x₁)) :
    mkPlane x y ∉ lineThrough (mkPlane x₁ y₁) (mkPlane x₂ y₂) := by
  rw [mem_lineThrough_iff]; rintro ⟨t, ht⟩
  have h0 := congrArg (fun p ↦ p 0) ht; have h1 := congrArg (fun p ↦ p 1) ht
  rw [AffineMap.lineMap_apply] at h0 h1; simp at h0 h1
  apply h; linear_combination (y₂ - y₁) * h0 - (x₂ - x₁) * h1

/-- Concrete non-vacuity witness for `hyperbola_asymptotes_from_three_points_and_center` on
`x^2 - y^2 = 1` with `P = (5/3, 4/3)`, `Q = (5/3, -4/3)`, and `R = (13/5, 12/5)`. -/
theorem hyperbola_asymptotes_from_three_points_and_center_nonvacuous :
    ∃ (q : QuadraticConic) (P Q R : Plane),
      q.IsHyperbola ∧
      P ∈ q.locus ∧ Q ∈ q.locus ∧ R ∈ q.locus ∧
      Q ≠ R ∧
      q.center ≠ midpoint ℝ P Q ∧ P ∉ lineThrough q.center (midpoint ℝ P Q) ∧
      midpoint ℝ Q R ∉ lineThrough q.center (midpoint ℝ P Q) ∧
      q.center ∉ lineThrough Q R ∧
      Q - R ∉ (lineThrough q.center (midpoint ℝ P Q)).direction := by
  let q : QuadraticConic := ⟨1, 0, -1, 0, 0, -1⟩
  let P : Plane := mkPlane (5 / 3) (4 / 3); let Q : Plane := mkPlane (5 / 3) (-4 / 3)
  let R : Plane := mkPlane (13 / 5) (12 / 5)
  have hq : q.IsHyperbola := by
    rw [QuadraticConic.isHyperbola_iff, QuadraticConic.isNonDegenerate_iff,
      QuadraticConic.det3_apply, QuadraticConic.discriminant_apply]; norm_num [q]
  have hO : q.center = mkPlane 0 0 := by ext <;> simp [q]
  have hF : midpoint ℝ P Q = mkPlane (5 / 3) 0 := by
    simp only [midpoint_eq_smul_add]; ext <;> norm_num [P, Q]
  have hG : midpoint ℝ Q R = mkPlane (32 / 15) (8 / 15) := by
    simp only [midpoint_eq_smul_add]; ext <;> norm_num [Q, R]
  have hQR_OF : Q - R ∉ (lineThrough q.center (midpoint ℝ P Q)).direction := by
    rw [hO, hF, lineThrough_direction_eq, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩; have h1 := congrArg (fun p ↦ p 1) hc; norm_num [Q, R] at h1
  exact ⟨q, P, Q, R, hq,
    by simp [q, P]; norm_num, by simp [q, Q]; norm_num, by simp [q, R]; norm_num,
    mkPlane_ne_zero (5 / 3) (13 / 5) (-4 / 3) (12 / 5) (by norm_num),
    by rw [hO, hF]; exact mkPlane_ne_zero 0 (5 / 3) 0 0 (by norm_num),
    by rw [hO, hF]; exact mkPlane_notMem_lineThrough (by norm_num),
    by rw [hO, hF, hG]; exact mkPlane_notMem_lineThrough (by norm_num),
    by rw [hO]; exact mkPlane_notMem_lineThrough (by norm_num), hQR_OF⟩

end

end Papers.arxiv_2310_08919
