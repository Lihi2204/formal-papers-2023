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
public import Mathlib.Geometry.Euclidean.Sphere.Power

/-!
# Central Conic Classification and Ellipse Principal Axes

Formalization of the first two parts of Subsection 5.2, Part 2 of Ákos G. Horváth, *Elementary
Constructions of conic sections*, `arXiv:2310.08919v1` (`hardconicconstructions_basic.tex`,
lines 277–288):

1. Cross-product sign classification of central conics into ellipses and hyperbolas from two
   pairs of conjugate diameters meeting a transversal line (lines 277–288).
2. Construction of the principal axes `OF, OG` of an ellipse from two conjugate diameter pairs
   via Thales circles, an axial (skew) affinity `O ↦ K`, and a circle through `O, K` centered on
   the transversal line (`fig:axesoftheellipse`, lines 280–287), centered at `q.center`.

## Main declarations

* `Papers.arxiv_2310_08919.central_conic_type_from_conjugate_diameters`
* `Papers.arxiv_2310_08919.central_conic_type_from_conjugate_diameters_nonvacuous`
* `Papers.arxiv_2310_08919.ellipse_axes_from_thales_center`
* `Papers.arxiv_2310_08919.ellipse_axes_from_conjugate_diameters`
* `Papers.arxiv_2310_08919.ellipse_axes_from_conjugate_diameters_nonvacuous`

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

private lemma det2_ne_zero_of_notMem_lineThrough {p₀ d O : Plane} (hd : d ≠ 0)
    (hO : O ∉ lineThrough p₀ (p₀ + d)) : det2 (p₀ - O) d ≠ 0 := by
  intro hdet; apply hO; rw [mem_lineThrough_iff]
  have hd0 : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra h; push Not at h; exact hd (plane_ext h.1 h.2)
  have hdet' : (p₀ 0 - O 0) * d 1 = (p₀ 1 - O 1) * d 0 := sub_eq_zero.mp hdet
  rcases hd0 with h0 | h1
  · refine ⟨-(p₀ 0 - O 0) / d 0, ?_⟩
    rw [AffineMap.lineMap_apply]; ext <;>
      simp only [vsub_eq_sub, add_sub_cancel_left, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] <;> field_simp [h0] <;> [ring; linarith]
  · refine ⟨-(p₀ 1 - O 1) / d 1, ?_⟩
    rw [AffineMap.lineMap_apply]; ext <;>
      simp only [vsub_eq_sub, add_sub_cancel_left, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] <;> field_simp [h1] <;> [linarith; ring]

private lemma sphere_ofDiameter_mem_iff {P Q K : Plane} :
    K ∈ EuclideanGeometry.Sphere.ofDiameter P Q ↔ ⟪P - K, Q - K⟫ = 0 := by
  simp only [EuclideanGeometry.Sphere.ofDiameter, EuclideanGeometry.mem_sphere]
  have hnonneg : 0 ≤ dist P Q / 2 := by positivity
  rw [← sq_eq_sq₀ dist_nonneg hnonneg, div_pow, dist_sq_plane_eq, dist_sq_plane_eq, inner_plane_eq]
  simp only [midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
    smul_eq_mul]
  have hid :
      4 * ((K 0 - 2⁻¹ * (P 0 + Q 0)) ^ 2 + (K 1 - 2⁻¹ * (P 1 + Q 1)) ^ 2) -
        ((P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2) =
      4 * ((P 0 - K 0) * (Q 0 - K 0) + (P 1 - K 1) * (Q 1 - K 1)) := by
    ring
  constructor <;> intro h <;> linarith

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

private lemma affineEquiv_sub (f : Plane ≃ᵃ[ℝ] Plane) (X Y : Plane) :
    f.linear (Y - X) = f Y - f X := by
  have h1 := f.map_vadd X (Y - X)
  rw [vadd_eq_add, vadd_eq_add, sub_add_cancel] at h1; exact eq_sub_of_add_eq h1.symm

/-! ### Quadratic Conic Center and Symmetry Axes -/

private lemma center_grad_zero {q : QuadraticConic} (hdisc : q.discriminant ≠ 0) :
    2 * q.A * q.center 0 + q.B * q.center 1 + q.D = 0 ∧
      q.B * q.center 0 + 2 * q.C * q.center 1 + q.E = 0 := by
  simp only [QuadraticConic.center_apply_zero, QuadraticConic.center_apply_one]
  constructor <;> · field_simp [hdisc]; rw [QuadraticConic.discriminant_apply]; ring

private lemma eval_center_add {q : QuadraticConic} (hdisc : q.discriminant ≠ 0) (v : Plane) :
    q.eval (q.center + v) = q.asymptoteQuad v + q.eval q.center := by
  obtain ⟨hg0, hg1⟩ := center_grad_zero hdisc
  simp only [QuadraticConic.eval_apply, QuadraticConic.asymptoteQuad_apply, PiLp.add_apply]
  linear_combination v 0 * hg0 + v 1 * hg1

private lemma asymptoteQuad_eq_zero_imp_zero_of_disc_lt {q : QuadraticConic}
    (hdisc : q.discriminant < 0) {v : Plane} (hv : q.asymptoteQuad v = 0) : v = 0 := by
  simp only [QuadraticConic.asymptoteQuad_apply, QuadraticConic.discriminant_apply] at hdisc hv
  have hdisc' : 0 < 4 * q.A * q.C - q.B ^ 2 := by linarith
  have h1 : (2 * q.A * v 0 + q.B * v 1) ^ 2 + (4 * q.A * q.C - q.B ^ 2) * v 1 ^ 2 = 0 := by
    linear_combination 4 * q.A * hv
  have h2 : (q.B * v 0 + 2 * q.C * v 1) ^ 2 + (4 * q.A * q.C - q.B ^ 2) * v 0 ^ 2 = 0 := by
    linear_combination 4 * q.C * hv
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
    linarith [sq_nonneg (2 * q.A * v 0 + q.B * v 1),
      mul_nonneg hdisc'.le (sq_nonneg (v 1))])).resolve_left hdisc'.ne')
  have hv0 : v 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
    linarith [sq_nonneg (q.B * v 0 + 2 * q.C * v 1),
      mul_nonneg hdisc'.le (sq_nonneg (v 0))])).resolve_left hdisc'.ne')
  exact plane_ext hv0 hv1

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

/-! ### 1. Central Conic Type from Two Pairs of Conjugate Diameters -/

private lemma conj_param_iff (q : QuadraticConic) (u₀ d : Plane) (t₁ t₂ : ℝ) :
    q.IsConjugateDirections (u₀ + t₁ • d) (u₀ + t₂ • d) ↔
      (2 * q.asymptoteQuad d) * t₁ * t₂ +
        (2 * q.A * u₀ 0 * d 0 + q.B * (u₀ 0 * d 1 + u₀ 1 * d 0) + 2 * q.C * u₀ 1 * d 1) *
          (t₁ + t₂) + (2 * q.asymptoteQuad u₀) = 0 := by
  simp only [QuadraticConic.isConjugateDirections_iff, QuadraticConic.asymptoteQuad_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

private lemma cross_product_formula {α β γ t₁ t₂ s₁ s₂ : ℝ}
    (ht : α * t₁ * t₂ + β * (t₁ + t₂) + γ = 0)
    (hs : α * s₁ * s₂ + β * (s₁ + s₂) + γ = 0) :
    α ^ 2 * ((t₁ - s₁) * (t₂ - s₁) * (t₁ - s₂) * (t₂ - s₂)) =
      (β ^ 2 - α * γ) * (s₁ + s₂ - t₁ - t₂) ^ 2 := by
  linear_combination
    (α * (t₁ * t₂ - s₁ * s₂ + (s₁ + s₂) ^ 2 - (t₁ + t₂) * (s₁ + s₂)) -
      β * (t₁ + t₂ - s₁ - s₂)) * ht +
    (α * (s₁ * s₂ - t₁ * t₂ + (t₁ + t₂) ^ 2 - (t₁ + t₂) * (s₁ + s₂)) -
      β * (s₁ + s₂ - t₁ - t₂)) * hs

/-- **Central conic classification from two pairs of conjugate diameters** (`§5.2`, lines 277–288):
given two distinct pairs of conjugate diameters meeting a transversal line `p₀ + t • d`
(`O ∉ lineThrough p₀ (p₀ + d)`) at parameters `(t₁, t₂)` and `(s₁, s₂)`, the cross-product
`(t₁ - s₁) * (t₂ - s₁) * (t₁ - s₂) * (t₂ - s₂)` is strictly negative iff `q` is an ellipse,
and strictly positive iff `q` is a hyperbola. -/
theorem central_conic_type_from_conjugate_diameters (q : QuadraticConic)
    (hq : q.IsNonDegenerate) (hdisc : q.discriminant ≠ 0)
    (p₀ d : Plane) (hd : d ≠ 0) (hO : q.center ∉ lineThrough p₀ (p₀ + d))
    (t₁ t₂ s₁ s₂ : ℝ)
    (ht : q.IsConjugateDirections (p₀ + t₁ • d - q.center) (p₀ + t₂ • d - q.center))
    (hs : q.IsConjugateDirections (p₀ + s₁ • d - q.center) (p₀ + s₂ • d - q.center))
    (ht₁s₁ : t₁ ≠ s₁) (ht₁s₂ : t₁ ≠ s₂) :
    ((t₁ - s₁) * (t₂ - s₁) * (t₁ - s₂) * (t₂ - s₂) < 0 ↔ q.IsEllipse) ∧
      (0 < (t₁ - s₁) * (t₂ - s₁) * (t₁ - s₂) * (t₂ - s₂) ↔ q.IsHyperbola) := by
  let u₀ := p₀ - q.center
  have hdet_pos : 0 < (det2 u₀ d) ^ 2 :=
    sq_pos_of_ne_zero (det2_ne_zero_of_notMem_lineThrough hd hO)
  rw [show p₀ + t₁ • d - q.center = u₀ + t₁ • d by simp [u₀]; abel,
    show p₀ + t₂ • d - q.center = u₀ + t₂ • d by simp [u₀]; abel, conj_param_iff] at ht
  rw [show p₀ + s₁ • d - q.center = u₀ + s₁ • d by simp [u₀]; abel,
    show p₀ + s₂ • d - q.center = u₀ + s₂ • d by simp [u₀]; abel, conj_param_iff] at hs
  set α := 2 * q.asymptoteQuad d
  set β := 2 * q.A * u₀ 0 * d 0 + q.B * (u₀ 0 * d 1 + u₀ 1 * d 0) + 2 * q.C * u₀ 1 * d 1
  set γ := 2 * q.asymptoteQuad u₀
  have hdisc_id : β ^ 2 - α * γ = q.discriminant * (det2 u₀ d) ^ 2 := by
    simp only [α, β, γ, QuadraticConic.asymptoteQuad_apply, QuadraticConic.discriminant_apply,
      det2]; ring
  set CP := (t₁ - s₁) * (t₂ - s₁) * (t₁ - s₂) * (t₂ - s₂)
  have hCP_sign : (CP < 0 ↔ q.discriminant < 0) ∧ (0 < CP ↔ 0 < q.discriminant) := by
    by_cases hα : α = 0
    · have haq : q.asymptoteQuad d = 0 := by linarith [show α = 2 * q.asymptoteQuad d from rfl]
      have hdisc_pos : 0 < q.discriminant := by
        by_contra hle; push Not at hle
        exact hd (asymptoteQuad_eq_zero_imp_zero_of_disc_lt (lt_of_le_of_ne hle hdisc) haq)
      have hβ_ne : β ≠ 0 := fun hβ0 ↦
        (mul_ne_zero hdisc_pos.ne' hdet_pos.ne') (by rw [← hdisc_id, hβ0, hα]; ring)
      have hsum_eq : t₁ + t₂ = s₁ + s₂ := sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination ht - hs - (t₁ * t₂ - s₁ * s₂) * hα :
          β * (t₁ + t₂ - (s₁ + s₂)) = 0)).resolve_left hβ_ne)
      have hCP_pos : 0 < CP := by
        have hCP_eq : CP = ((t₁ - s₁) * (t₁ - s₂)) ^ 2 := by
          simp only [CP, show t₂ - s₁ = -(t₁ - s₂) by linarith,
            show t₂ - s₂ = -(t₁ - s₁) by linarith]; ring
        rw [hCP_eq]
        exact sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht₁s₁) (sub_ne_zero.mpr ht₁s₂))
      refine ⟨⟨fun h ↦ absurd h (not_lt.mpr hCP_pos.le),
        fun h ↦ absurd h (not_lt.mpr hdisc_pos.le)⟩, ⟨fun _ ↦ hdisc_pos, fun _ ↦ hCP_pos⟩⟩
    · have hα_pos : 0 < α ^ 2 := sq_pos_of_ne_zero hα
      have hsum_ne : s₁ + s₂ ≠ t₁ + t₂ := fun hsum ↦ by
        have hprod_eq := sub_eq_zero.mp ((mul_eq_zero.mp
          (by linear_combination ht - hs + β * hsum : α * (t₁ * t₂ - s₁ * s₂) = 0)).resolve_left hα)
        have hzero : (t₁ - s₁) * (t₁ - s₂) = 0 := by
          have hid : (t₁ - s₁) * (t₁ - s₂) - (t₁ ^ 2 - (s₁ + s₂) * t₁ + s₁ * s₂) = 0 := by ring
          linarith [show -t₁ * (s₁ + s₂ - (t₁ + t₂)) + (t₁ * t₂ - s₁ * s₂) = 0 by
            linear_combination -t₁ * hsum + hprod_eq]
        rcases mul_eq_zero.mp hzero with h1 | h2
        · exact ht₁s₁ (sub_eq_zero.mp h1)
        · exact ht₁s₂ (sub_eq_zero.mp h2)
      have hfac_pos : 0 < (det2 u₀ d) ^ 2 * (s₁ + s₂ - t₁ - t₂) ^ 2 :=
        mul_pos hdet_pos (sq_pos_of_ne_zero (by intro h0; exact hsum_ne (by linarith)))
      have hformula : α ^ 2 * CP = q.discriminant * (det2 u₀ d) ^ 2 * (s₁ + s₂ - t₁ - t₂) ^ 2 := by
        rw [← hdisc_id]; exact cross_product_formula ht hs
      refine ⟨⟨fun hCP_lt ↦ ?_, fun hd_lt ↦ ?_⟩, ⟨fun hCP_gt ↦ ?_, fun hd_gt ↦ ?_⟩⟩
      · have hneg : q.discriminant * ((det2 u₀ d) ^ 2 * (s₁ + s₂ - t₁ - t₂) ^ 2) < 0 := by
          rw [← mul_assoc, ← hformula]; exact mul_neg_of_pos_of_neg hα_pos hCP_lt
        exact neg_of_mul_neg_left hneg hfac_pos.le
      · have hneg : α ^ 2 * CP < 0 := by
          rw [hformula, mul_assoc]; exact mul_neg_of_neg_of_pos hd_lt hfac_pos
        exact neg_of_mul_neg_right hneg hα_pos.le
      · have hpos : 0 < q.discriminant * ((det2 u₀ d) ^ 2 * (s₁ + s₂ - t₁ - t₂) ^ 2) := by
          rw [← mul_assoc, ← hformula]; exact mul_pos hα_pos hCP_gt
        exact pos_of_mul_pos_left hpos hfac_pos.le
      · have hpos : 0 < α ^ 2 * CP := by
          rw [hformula, mul_assoc]; exact mul_pos hd_gt hfac_pos
        exact pos_of_mul_pos_right hpos hα_pos.le
  rw [QuadraticConic.isEllipse_iff, QuadraticConic.isHyperbola_iff]
  exact ⟨⟨fun h ↦ ⟨hq, hCP_sign.1.mp h⟩, fun h ↦ hCP_sign.1.mpr h.2⟩,
    ⟨fun h ↦ ⟨hq, hCP_sign.2.mp h⟩, fun h ↦ hCP_sign.2.mpr h.2⟩⟩

/-! ### 2. Ellipse Principal Axes from Two Pairs of Conjugate Diameters -/

private lemma ellipse_thales_and_affinity (q : QuadraticConic) (hq : q.IsEllipse)
    (ℓ : AffineSubspace ℝ Plane) (hℓ : IsLine ℓ) (hO : q.center ∉ ℓ)
    (P' Q' P Q : Plane) (hP' : P' ∈ ℓ) (hQ' : Q' ∈ ℓ) (hP : P ∈ ℓ) (hQ : Q ∈ ℓ)
    (hconj' : q.IsConjugateDirections (P' - q.center) (Q' - q.center))
    (hconj : q.IsConjugateDirections (P - q.center) (Q - q.center))
    (hP'P : P' ≠ P) (hP'Q : P' ≠ Q) :
    ∃ K : Plane, K ∉ ℓ ∧
      K ∈ EuclideanGeometry.Sphere.ofDiameter P' Q' ∧
      K ∈ EuclideanGeometry.Sphere.ofDiameter P Q ∧
      ⟪P' - K, Q' - K⟫ = 0 ∧
      ⟪P - K, Q - K⟫ = 0 ∧
      ∃ (w n : Plane) (hn : n ∈ ℓ.directionᗮ) (hdet : 1 + ⟪w, n⟫ ≠ 0),
        have : Nonempty ℓ := hℓ.nonempty.to_subtype
        let σ := axialAffinity ℓ w n hn hdet
        σ q.center = K ∧
        (∀ X ∈ ℓ, σ X = X) ∧
        (∀ X ∈ ℓ, ∀ Y ∈ ℓ,
          q.IsConjugateDirections (X - q.center) (Y - q.center) ↔ ⟪X - K, Y - K⟫ = 0) ∧
        (∃ c : ℝ, c ≠ 0 ∧ ∀ Z : Plane, q.eval Z - q.eval q.center = c * dist (σ Z) K ^ 2) := by
  have : Nonempty ℓ := hℓ.nonempty.to_subtype
  have hell := (QuadraticConic.isEllipse_iff q).mp hq
  obtain ⟨p₀, u, n, hp₀, hu, hn, hu1, hn1, hun, hdecomp, hmem_iff, _⟩ := exists_line_frame hℓ
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu1])
  have hℓ_param : ∀ X ∈ ℓ, X = p₀ + ⟪X - p₀, u⟫ • u := fun X hX ↦ by
    calc X = p₀ + ⟪X - p₀, u⟫ • u + ⟪X - p₀, n⟫ • n := hdecomp X
      _ = p₀ + ⟪X - p₀, u⟫ • u := by rw [(hmem_iff X).mp hX, zero_smul, add_zero]
  set t₁ := ⟪P' - p₀, u⟫; set t₂ := ⟪Q' - p₀, u⟫
  set s₁ := ⟪P - p₀, u⟫; set s₂ := ⟪Q - p₀, u⟫
  have hP'_eq := hℓ_param P' hP'; have hQ'_eq := hℓ_param Q' hQ'
  have hP_eq := hℓ_param P hP; have hQ_eq := hℓ_param Q hQ
  have hline_eq : lineThrough p₀ (p₀ + u) = ℓ := by
    refine AffineSubspace.ext_of_direction_eq ?_ ⟨p₀, left_mem_lineThrough _ _, hp₀⟩
    rw [lineThrough_direction_eq, add_sub_cancel_left]
    exact (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem u _).mpr hu)
      (by rw [finrank_span_singleton hu_ne]; exact ((isLine_iff ℓ).mp hℓ).symm))
  have hO_line : q.center ∉ lineThrough p₀ (p₀ + u) := by rwa [hline_eq]
  have hcp : (t₁ - s₁) * (t₂ - s₁) * (t₁ - s₂) * (t₂ - s₂) < 0 :=
    ((central_conic_type_from_conjugate_diameters q hell.1 hell.2.ne p₀ u hu_ne hO_line
      t₁ t₂ s₁ s₂ (by rwa [← hP'_eq, ← hQ'_eq]) (by rwa [← hP_eq, ← hQ_eq])
      (fun h ↦ hP'P (hP'_eq.trans ((congrArg (fun x ↦ p₀ + x • u) h).trans hP_eq.symm)))
      (fun h ↦ hP'Q (hP'_eq.trans ((congrArg (fun x ↦ p₀ + x • u) h).trans hQ_eq.symm)))).1).mpr
      hq
  have hden_ne : t₁ + t₂ - s₁ - s₂ ≠ 0 := fun h0 ↦ by
    have h1 : t₂ - s₁ = -(t₁ - s₂) := by linarith
    have h2 : t₂ - s₂ = -(t₁ - s₁) := by linarith
    have hsq : (t₁ - s₁) * (t₂ - s₁) * (t₁ - s₂) * (t₂ - s₂) = ((t₁ - s₁) * (t₁ - s₂)) ^ 2 := by
      rw [h1, h2]; ring
    linarith [sq_nonneg ((t₁ - s₁) * (t₁ - s₂))]
  set xK : ℝ := (t₁ * t₂ - s₁ * s₂) / (t₁ + t₂ - s₁ - s₂)
  have hprod_t : (t₁ - xK) * (t₂ - xK) =
      ((t₁ - s₁) * (t₂ - s₁) * (t₁ - s₂) * (t₂ - s₂)) / (t₁ + t₂ - s₁ - s₂) ^ 2 := by
    simp only [xK]; field_simp [hden_ne]; ring
  have hprod_s : (s₁ - xK) * (s₂ - xK) = (t₁ - xK) * (t₂ - xK) := by
    simp only [xK]; field_simp [hden_ne]; ring
  have hyK_sq_pos : 0 < -((t₁ - xK) * (t₂ - xK)) := by
    rw [hprod_t, show -(((t₁ - s₁) * (t₂ - s₁) * (t₁ - s₂) * (t₂ - s₂)) /
      (t₁ + t₂ - s₁ - s₂) ^ 2) = (-((t₁ - s₁) * (t₂ - s₁) * (t₁ - s₂) * (t₂ - s₂))) /
      (t₁ + t₂ - s₁ - s₂) ^ 2 by ring]
    exact div_pos (neg_pos.mpr hcp) (sq_pos_of_ne_zero hden_ne)
  set yK : ℝ := Real.sqrt (-((t₁ - xK) * (t₂ - xK)))
  have hyK_pos : 0 < yK := Real.sqrt_pos.mpr hyK_sq_pos
  have hyK_sq : yK ^ 2 = -((t₁ - xK) * (t₂ - xK)) := Real.sq_sqrt hyK_sq_pos.le
  set K : Plane := p₀ + xK • u + yK • n
  have hK_n : ⟪K - p₀, n⟫ = yK := by
    have h1 := orthonormal_inner_linComb hu1 hn1 hun xK yK 0 1
    simp only [zero_smul, one_smul, zero_add] at h1
    rw [show K - p₀ = xK • u + yK • n by simp [K]; abel]; linarith
  have hK_notMem : K ∉ ℓ := by rw [hmem_iff, hK_n]; exact hyK_pos.ne'
  have hinner_K : ∀ a b : ℝ,
      ⟪(p₀ + a • u) - K, (p₀ + b • u) - K⟫ = (a - xK) * (b - xK) + yK ^ 2 := fun a b ↦ by
    rw [show (p₀ + a • u) - K = (a - xK) • u + (-yK) • n by simp [K]; module,
      show (p₀ + b • u) - K = (b - xK) • u + (-yK) • n by simp [K]; module,
      orthonormal_inner_linComb hu1 hn1 hun]; ring
  have hP'Q'_orth : ⟪P' - K, Q' - K⟫ = 0 := by rw [hP'_eq, hQ'_eq, hinner_K, hyK_sq]; ring
  have hPQ_orth : ⟪P - K, Q - K⟫ = 0 := by rw [hP_eq, hQ_eq, hinner_K, hprod_s, hyK_sq]; ring
  set O := q.center
  have hO_n_ne : ⟪O - p₀, n⟫ ≠ 0 := fun h0 ↦ hO ((hmem_iff O).mpr h0)
  have hdiff_O : affineProj ℓ O - p₀ ∈ ℓ.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (affineProj_mem ℓ O) hp₀
  have hO_proj_n : ⟪O - affineProj ℓ O, n⟫ = ⟪O - p₀, n⟫ := by
    rw [show O - p₀ = (O - affineProj ℓ O) + (affineProj ℓ O - p₀) by abel, inner_add_left,
      Submodule.inner_right_of_mem_orthogonal hdiff_O hn, add_zero]
  set w : Plane := (⟪O - p₀, n⟫)⁻¹ • (K - O)
  have hdet : 1 + ⟪w, n⟫ ≠ 0 := by
    rw [show ⟪w, n⟫ = (⟪K - p₀, n⟫ - ⟪O - p₀, n⟫) / ⟪O - p₀, n⟫ by
      simp only [w, inner_smul_left, RCLike.conj_to_real, show K - O = (K - p₀) - (O - p₀) by abel,
        inner_sub_left, div_eq_inv_mul],
      show 1 + (⟪K - p₀, n⟫ - ⟪O - p₀, n⟫) / ⟪O - p₀, n⟫ = ⟪K - p₀, n⟫ / ⟪O - p₀, n⟫ by
        field_simp [hO_n_ne]; ring, hK_n]
    exact div_ne_zero hyK_pos.ne' hO_n_ne
  set σ := axialAffinity ℓ w n hn hdet
  have hσ_O : σ O = K := by
    simp only [σ, axialAffinity_apply, hO_proj_n, w]
    rw [smul_smul, mul_inv_cancel₀ hO_n_ne, one_smul, add_sub_cancel]
  set u₀ := p₀ - O; set α := 2 * q.asymptoteQuad u
  set β := 2 * q.A * u₀ 0 * u 0 + q.B * (u₀ 0 * u 1 + u₀ 1 * u 0) + 2 * q.C * u₀ 1 * u 1
  set γ := 2 * q.asymptoteQuad u₀
  have hα_ne : α ≠ 0 := fun h0 ↦ hu_ne (asymptoteQuad_eq_zero_imp_zero_of_disc_lt hell.2
    (by linarith [show α = 2 * q.asymptoteQuad u from rfl]))
  have ht_eq : α * t₁ * t₂ + β * (t₁ + t₂) + γ = 0 := by
    rw [show P' - O = u₀ + t₁ • u by rw [hP'_eq]; simp [u₀]; abel,
      show Q' - O = u₀ + t₂ • u by rw [hQ'_eq]; simp [u₀]; abel, conj_param_iff] at hconj'
    exact hconj'
  have hs_eq : α * s₁ * s₂ + β * (s₁ + s₂) + γ = 0 := by
    rw [show P - O = u₀ + s₁ • u by rw [hP_eq]; simp [u₀]; abel,
      show Q - O = u₀ + s₂ • u by rw [hQ_eq]; simp [u₀]; abel, conj_param_iff] at hconj
    exact hconj
  have hβ_eq : β = -α * xK := by
    simp only [xK]; field_simp [hden_ne]; linear_combination ht_eq - hs_eq
  have hγ_eq : γ = α * (xK ^ 2 + yK ^ 2) := by
    rw [hyK_sq]; linear_combination ht_eq - (t₁ + t₂) * hβ_eq
  have hconj_iff_ℓ : ∀ X ∈ ℓ, ∀ Y ∈ ℓ,
      q.IsConjugateDirections (X - O) (Y - O) ↔ ⟪X - K, Y - K⟫ = 0 := fun X hX Y hY ↦ by
    set x := ⟪X - p₀, u⟫; set y := ⟪Y - p₀, u⟫
    rw [show X - O = u₀ + x • u by rw [hℓ_param X hX]; simp [u₀]; abel,
      show Y - O = u₀ + y • u by rw [hℓ_param Y hY]; simp [u₀]; abel,
      conj_param_iff, hℓ_param X hX, hℓ_param Y hY, hinner_K,
      show α * x * y + β * (x + y) + γ = α * ((x - xK) * (y - xK) + yK ^ 2) by
        rw [hβ_eq, hγ_eq]; ring]
    exact mul_eq_zero_iff_left hα_ne
  have hσ_u : σ.linear u = u := by
    have hdiff : affineProj ℓ (p₀ + u) - p₀ ∈ ℓ.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (affineProj_mem ℓ (p₀ + u)) hp₀
    have hproj_u : ⟪(p₀ + u) - affineProj ℓ (p₀ + u), n⟫ = 0 := by
      have h1 : ⟪(p₀ + u) - p₀, n⟫ = 0 := by rw [add_sub_cancel_left]; exact hun
      rw [show (p₀ + u) - p₀ = ((p₀ + u) - affineProj ℓ (p₀ + u)) +
        (affineProj ℓ (p₀ + u) - p₀) by abel, inner_add_left,
        Submodule.inner_right_of_mem_orthogonal hdiff hn, add_zero] at h1
      exact h1
    have h1 := affineEquiv_sub σ p₀ (p₀ + u)
    rw [add_sub_cancel_left, axialAffinity_apply_of_mem w n hn hdet hp₀,
      axialAffinity_apply, hproj_u, zero_smul, add_zero, add_sub_cancel_left] at h1
    exact h1
  have hσ_u₀ : σ.linear u₀ = p₀ - K := by
    have h1 := affineEquiv_sub σ O p₀
    rw [axialAffinity_apply_of_mem w n hn hdet hp₀, hσ_O] at h1; exact h1
  have hquad_circle : ∀ Z : Plane, q.eval Z - q.eval O = (α / 2) * dist (σ Z) K ^ 2 := fun Z ↦ by
    obtain ⟨a, b, hab⟩ := basis_coords_of_det2_ne_zero (v := Z - O)
      (det2_ne_zero_of_notMem_lineThrough hu_ne hO_line)
    have hZ : Z = O + (a • u₀ + b • u) := by rw [← hab]; abel
    have hσZ : σ Z - K = (b - a * xK) • u + (-a * yK) • n := by
      rw [← hσ_O, ← affineEquiv_sub, hab, map_add, map_smul, map_smul, hσ_u₀, hσ_u,
        show p₀ - K = (-xK) • u - yK • n by simp [K]; module]; module
    have hdist_sq : dist (σ Z) K ^ 2 = a ^ 2 * (xK ^ 2 + yK ^ 2) - 2 * a * b * xK + b ^ 2 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, hσZ,
        orthonormal_inner_linComb hu1 hn1 hun]; ring
    have hevalZ : 2 * (q.eval Z - q.eval O) = a ^ 2 * γ + 2 * a * b * β + b ^ 2 * α := by
      rw [hZ, eval_center_add hell.2.ne]
      simp only [α, β, γ, QuadraticConic.asymptoteQuad_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
    rw [hdist_sq]
    rw [hβ_eq, hγ_eq] at hevalZ
    linarith
  exact ⟨K, hK_notMem, sphere_ofDiameter_mem_iff.mpr hP'Q'_orth,
    sphere_ofDiameter_mem_iff.mpr hPQ_orth, hP'Q'_orth, hPQ_orth,
    w, n, hn, hdet, hσ_O, fun X hX ↦ axialAffinity_apply_of_mem w n hn hdet hX, hconj_iff_ℓ,
    ⟨α / 2, div_ne_zero hα_ne two_ne_zero, hquad_circle⟩⟩

/-- **Principal axes of an ellipse from the Thales-circle intersection `K`**
(`fig:axesoftheellipse`, lines 284–285): if `K ∉ ℓ` realizes the orthogonal polar involution
`q.IsConjugateDirections (X - O) (Y - O) ↔ ⟪X - K, Y - K⟫ = 0` on `ℓ`, then for
`O - K ∉ ℓ.directionᗮ` the unique circle through `O, K` centered on `ℓ` cuts `ℓ` at distinct
points `F, G` with `OF, OG` orthogonal symmetry axes of `q` (and in the orthogonal limit
`O - K ∈ ℓ.directionᗮ`, `lineThrough O (affineProj ℓ O)` and `parallelLineThrough ℓ O` are). -/
theorem ellipse_axes_from_thales_center (q : QuadraticConic) (hq : q.IsEllipse)
    (ℓ : AffineSubspace ℝ Plane) (hℓ : IsLine ℓ) (hO : q.center ∉ ℓ)
    (K : Plane) (hK : K ∉ ℓ)
    (hconj_iff : ∀ X ∈ ℓ, ∀ Y ∈ ℓ,
      q.IsConjugateDirections (X - q.center) (Y - q.center) ↔ ⟪X - K, Y - K⟫ = 0) :
    (q.center - K ∉ ℓ.directionᗮ →
      ∃ M_c F G : Plane,
        M_c ∈ ℓ ∧ M_c ∈ AffineSubspace.perpBisector q.center K ∧
        (∀ M ∈ ℓ, M ∈ AffineSubspace.perpBisector q.center K → M = M_c) ∧
        F ∈ ℓ ∧ G ∈ ℓ ∧ F ≠ G ∧ M_c = midpoint ℝ F G ∧
        q.center ∈ EuclideanGeometry.Sphere.mk M_c (dist M_c q.center) ∧
        K ∈ EuclideanGeometry.Sphere.mk M_c (dist M_c q.center) ∧
        F ∈ EuclideanGeometry.Sphere.mk M_c (dist M_c q.center) ∧
        G ∈ EuclideanGeometry.Sphere.mk M_c (dist M_c q.center) ∧
        ⟪F - q.center, G - q.center⟫ = 0 ∧ ⟪F - K, G - K⟫ = 0 ∧
        q.IsConjugateDirections (F - q.center) (G - q.center) ∧
        q.IsSymmetryAxis (lineThrough q.center F) ∧
        q.IsSymmetryAxis (lineThrough q.center G)) ∧
    (q.center - K ∈ ℓ.directionᗮ →
      have : Nonempty ℓ := hℓ.nonempty.to_subtype
      q.IsSymmetryAxis (lineThrough q.center (affineProj ℓ q.center)) ∧
        q.IsSymmetryAxis (parallelLineThrough ℓ q.center)) := by
  have : Nonempty ℓ := hℓ.nonempty.to_subtype
  have hdisc : q.discriminant ≠ 0 := ((QuadraticConic.isEllipse_iff q).mp hq).2.ne
  obtain ⟨p₀, u, n, hp₀, hu, hn, hu1, hn1, hun, hdecomp, hmem_iff, _⟩ := exists_line_frame hℓ
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu1])
  set O := q.center
  set xO := ⟪O - p₀, u⟫; set yO := ⟪O - p₀, n⟫
  set xK := ⟪K - p₀, u⟫; set yK := ⟪K - p₀, n⟫
  have hO_eq := hdecomp O; have hK_eq := hdecomp K
  have hyO_ne : yO ≠ 0 := fun h0 ↦ hO ((hmem_iff O).mpr h0)
  have hyK_ne : yK ≠ 0 := fun h0 ↦ hK ((hmem_iff K).mpr h0)
  have hdist_pt : ∀ (m : ℝ) (P : Plane) (xP yP : ℝ), P = p₀ + xP • u + yP • n →
      dist (p₀ + m • u) P ^ 2 = (m - xP) ^ 2 + yP ^ 2 := fun m P xP yP hP ↦ by
    have hdiff : (p₀ + m • u) - P = (m - xP) • u + (-yP) • n := by rw [hP]; module
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, hdiff,
      orthonormal_inner_linComb hu1 hn1 hun]; ring
  have hℓ_mem : ∀ m : ℝ, p₀ + m • u ∈ ℓ := fun m ↦ by
    rw [hmem_iff]; have hsub : (p₀ + m • u) - p₀ = m • u := by abel
    rw [hsub, inner_smul_left, RCLike.conj_to_real, hun, mul_zero]
  have hℓ_param : ∀ X ∈ ℓ, X = p₀ + ⟪X - p₀, u⟫ • u := fun X hX ↦ by
    calc X = p₀ + ⟪X - p₀, u⟫ • u + ⟪X - p₀, n⟫ • n := hdecomp X
      _ = p₀ + ⟪X - p₀, u⟫ • u := by rw [(hmem_iff X).mp hX, zero_smul, add_zero]
  have horth_iff_x : O - K ∈ ℓ.directionᗮ ↔ xO = xK := by
    have hOK : O - K = (xO - xK) • u + (yO - yK) • n := by rw [hO_eq, hK_eq]; module
    refine ⟨fun hmem ↦ ?_, fun hxeq ↦ ?_⟩
    · have h0 := Submodule.inner_left_of_mem_orthogonal hu hmem
      have h1 := orthonormal_inner_linComb hu1 hn1 hun (xO - xK) (yO - yK) 1 0
      rw [one_smul, zero_smul, add_zero, ← hOK] at h1; linarith
    · rw [hOK, hxeq, sub_self, zero_smul, zero_add]; exact ℓ.directionᗮ.smul_mem _ hn
  have haxis_of_orth_pair : ∀ {A B : Plane}, A ∈ ℓ → B ∈ ℓ →
      ⟪A - O, B - O⟫ = 0 → q.IsConjugateDirections (A - O) (B - O) →
      q.IsSymmetryAxis (lineThrough O A) := fun {A B} hA hB horth hconj ↦ by
    have hOA : O ≠ A := fun h0 ↦ hO (h0 ▸ hA)
    have hOB : O ≠ B := fun h0 ↦ hO (h0 ▸ hB)
    have hAO : A - O ≠ 0 := sub_ne_zero.mpr hOA.symm
    have hBO : B - O ≠ 0 := sub_ne_zero.mpr hOB.symm
    let uA : Plane := ‖A - O‖⁻¹ • (A - O); let nA : Plane := ‖B - O‖⁻¹ • (B - O)
    have hdirA : (lineThrough O A).direction = ℝ ∙ (A - O) := lineThrough_direction_eq O A
    have hconj' := (QuadraticConic.isConjugateDirections_iff).mp hconj
    refine isSymmetryAxis_of_conjugate_orth (u := uA) (n := nA) hdisc (lineThrough_isLine hOA)
      (left_mem_lineThrough O A)
      (by rw [hdirA]; exact Submodule.mem_span_singleton.mpr ⟨‖A - O‖⁻¹, rfl⟩)
      (by rw [hdirA, mem_span_orthogonal_iff]; simp only [nA, inner_smul_left, RCLike.conj_to_real]
          rw [real_inner_comm, horth, mul_zero])
      (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hAO),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hAO)])
      (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hBO),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hBO)])
      (by simp only [uA, nA, QuadraticConic.isConjugateDirections_iff, PiLp.smul_apply, smul_eq_mul]
          linear_combination (‖A - O‖⁻¹ * ‖B - O‖⁻¹) * hconj')
  constructor
  · intro hnot_orth
    have hx_ne : xO ≠ xK := fun h ↦ hnot_orth (horth_iff_x.mpr h)
    have hden_ne : 2 * (xK - xO) ≠ 0 := by intro h0; exact hx_ne (by linarith)
    set mc : ℝ := (xK ^ 2 + yK ^ 2 - xO ^ 2 - yO ^ 2) / (2 * (xK - xO))
    set M_c : Plane := p₀ + mc • u
    have hMc_mem : M_c ∈ ℓ := hℓ_mem mc
    have hMc_dist : dist M_c O = dist M_c K := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      (by rw [hdist_pt mc O xO yO hO_eq,
        hdist_pt mc K xK yK hK_eq]; simp only [mc]; field_simp [hden_ne]; ring)
    have hMc_uniq : ∀ M ∈ ℓ, M ∈ AffineSubspace.perpBisector O K → M = M_c := fun M hM hM_pb ↦ by
      have hM_eq := hℓ_param M hM; set m := ⟪M - p₀, u⟫
      have hd : dist M O ^ 2 = dist M K ^ 2 := by
        rw [AffineSubspace.mem_perpBisector_iff_dist_eq.mp hM_pb]
      rw [hM_eq, hdist_pt m O xO yO hO_eq, hdist_pt m K xK yK hK_eq] at hd
      rw [hM_eq, show m = mc by simp only [mc]; field_simp [hden_ne]; linarith]
    set R : ℝ := dist M_c O
    have hR_pos : 0 < R := dist_pos.mpr (fun h0 ↦ hO (h0 ▸ hMc_mem))
    set F : Plane := p₀ + (mc - R) • u; set G : Plane := p₀ + (mc + R) • u
    have hF_mem : F ∈ ℓ := hℓ_mem (mc - R); have hG_mem : G ∈ ℓ := hℓ_mem (mc + R)
    have hFG_ne : F ≠ G := fun hFG ↦ by
      have h1 := congrArg (fun X ↦ ⟪X - p₀, u⟫) hFG
      have hFu : F - p₀ = (mc - R) • u := by simp [F]
      have hGu : G - p₀ = (mc + R) • u := by simp [G]
      rw [hFu, hGu, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu1] at h1; linarith
    have hF_sph : F ∈ EuclideanGeometry.Sphere.mk M_c R := by
      rw [EuclideanGeometry.mem_sphere, dist_eq_norm, show F - M_c =
        (-R) • u by simp [F, M_c]; module,
        norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hR_pos]
    have hG_sph : G ∈ EuclideanGeometry.Sphere.mk M_c R := by
      rw [EuclideanGeometry.mem_sphere, dist_eq_norm, show G - M_c = R • u by simp [G, M_c]; module,
        norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_pos hR_pos]
    have hO_sph : O ∈ EuclideanGeometry.Sphere.mk M_c R := by
      rw [EuclideanGeometry.mem_sphere, dist_comm]
    have hK_sph : K ∈ EuclideanGeometry.Sphere.mk M_c R := by
      rw [EuclideanGeometry.mem_sphere, dist_comm, ← hMc_dist]
    have hThales_orth : ∀ Z ∈ EuclideanGeometry.Sphere.mk M_c R, ⟪F - Z, G - Z⟫ = 0 := fun Z hZ ↦ by
      rw [EuclideanGeometry.mem_sphere] at hZ
      have h1 : ⟪M_c - Z, M_c - Z⟫ = R ^ 2 := by
        rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm, hZ]
      have h2 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu1, one_pow]
      rw [show F - Z = (M_c - Z) - R • u by simp [F, M_c]; module,
        show G - Z = (M_c - Z) + R • u by simp [G, M_c]; module,
        inner_sub_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, RCLike.conj_to_real, h1, h2,
        real_inner_comm (M_c - Z) u]; ring
    have hFG_O_orth := hThales_orth O hO_sph
    have hFG_K_orth := hThales_orth K hK_sph
    have hFG_conj := (hconj_iff F hF_mem G hG_mem).mpr hFG_K_orth
    have hGF_conj : q.IsConjugateDirections (G - O) (F - O) := by
      simp only [QuadraticConic.isConjugateDirections_iff] at hFG_conj ⊢; linarith
    have hMc_mid : M_c = midpoint ℝ F G := by
      simp only [M_c, F, G, midpoint_eq_smul_add, invOf_eq_inv]
      ext <;> simp <;> ring
    exact ⟨M_c, F, G, hMc_mem, AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hMc_dist, hMc_uniq,
      hF_mem, hG_mem, hFG_ne, hMc_mid,
      hO_sph, hK_sph, hF_sph, hG_sph, hFG_O_orth, hFG_K_orth, hFG_conj,
      haxis_of_orth_pair hF_mem hG_mem hFG_O_orth hFG_conj,
      haxis_of_orth_pair hG_mem hF_mem (real_inner_comm (F - O) (G - O) ▸ hFG_O_orth) hGF_conj⟩
  · intro horth
    have hxeq : xO = xK := horth_iff_x.mp horth
    set F₀ := affineProj ℓ O
    have hF₀_mem : F₀ ∈ ℓ := affineProj_mem ℓ O
    have hF₀_eq : F₀ = p₀ + xO • u := by
      have hproj := affineProj_add_orthogonal (hℓ_mem xO) (ℓ.directionᗮ.smul_mem yO hn)
      rwa [show (p₀ + xO • u) + yO • n = O by rw [hO_eq]] at hproj
    have hF₀_O : F₀ - O = (-yO) • n := by rw [hF₀_eq, hO_eq]; module
    have hF₀_K : F₀ - K = (-yK) • n := by rw [hF₀_eq, hK_eq, hxeq]; module
    have hconj_un : q.IsConjugateDirections u n := by
      set c₁ := (-yO) * (2 * q.A * u 0 * n 0 + q.B * (u 0 * n 1 + u 1 * n 0) + 2 * q.C * u 1 * n 1)
      set c₀ := yO ^ 2 * (2 * q.asymptoteQuad n)
      by_contra hnc; simp only [QuadraticConic.isConjugateDirections_iff] at hnc
      have hc₁_ne : c₁ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hyO_ne) hnc
      set t := -c₀ / c₁
      have hFt_O : (F₀ + t • u) - O = t • u + (-yO) • n := by
        calc (F₀ + t • u) - O = (F₀ - O) + t • u := by abel
          _ = (-yO) • n + t • u := by rw [hF₀_O]
          _ = t • u + (-yO) • n := by abel
      have hg := (hconj_iff F₀ hF₀_mem (F₀ + t • u)
        (by rw [show F₀ + t • u =
          p₀ + (xO + t) • u by rw [hF₀_eq]; module]; exact hℓ_mem (xO + t))).mp (by
        rw [hFt_O, hF₀_O]
        simp only [QuadraticConic.isConjugateDirections_iff, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        have hlin : c₁ * t + c₀ = 0 := by simp only [t]; field_simp [hc₁_ne]; ring
        simp only [c₁, c₀, QuadraticConic.asymptoteQuad_apply] at hlin; linarith)
      have h0K : F₀ - K = (0 : ℝ) • u + (-yK) • n := by rw [hF₀_K]; module
      have h2 : (F₀ + t • u) - K = t • u + (-yK) • n := by rw [hF₀_eq, hK_eq, hxeq]; module
      rw [h0K, h2, orthonormal_inner_linComb hu1 hn1 hun] at hg
      exact hyK_ne (sq_eq_zero_iff.mp (by linarith))
    have hdir₁ : (lineThrough O F₀).direction = ℝ ∙ n := by
      rw [lineThrough_direction_eq, hF₀_O]
      exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hyO_ne)) _
    have hdir₂ : (parallelLineThrough ℓ O).direction = ℝ ∙ u := by
      rw [parallelLineThrough_def, AffineSubspace.direction_mk']
      have hle : ℝ ∙ u ≤ ℓ.direction := (Submodule.span_singleton_le_iff_mem u _).mpr hu
      have hfr : Module.finrank ℝ (ℝ ∙ u) = Module.finrank ℝ ℓ.direction := by
        rw [finrank_span_singleton hu_ne]; exact ((isLine_iff ℓ).mp hℓ).symm
      exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm
    exact ⟨isSymmetryAxis_of_conjugate_orth hdisc
        (lineThrough_isLine (fun h0 ↦ hO (h0 ▸ hF₀_mem))) (left_mem_lineThrough O F₀)
        (by rw [hdir₁]; exact Submodule.mem_span_singleton_self n)
        (by rw [hdir₁, mem_span_orthogonal_iff]; exact hun)
        hn1 hu1 (by simp only [QuadraticConic.isConjugateDirections_iff] at hconj_un ⊢; linarith),
      isSymmetryAxis_of_conjugate_orth hdisc
        (parallelLineThrough_isLine hℓ O) (self_mem_parallelLineThrough ℓ O)
        (by rw [hdir₂]; exact Submodule.mem_span_singleton_self u)
        (by rw [hdir₂, mem_span_orthogonal_iff, real_inner_comm]; exact hun)
        hu1 hn1 hconj_un⟩

/-- **Principal axes of an ellipse from two pairs of conjugate diameters** (`fig:axesoftheellipse`,
lines 280–287): combines the Thales-circle intersection `K ∉ ℓ`, axial affinity `O ↦ K`, and the
circle through `O, K` centered on `ℓ` cutting `ℓ` at principal axis points `F, G`. -/
theorem ellipse_axes_from_conjugate_diameters (q : QuadraticConic) (hq : q.IsEllipse)
    (ℓ : AffineSubspace ℝ Plane) (hℓ : IsLine ℓ) (hO : q.center ∉ ℓ)
    (P' Q' P Q : Plane) (hP' : P' ∈ ℓ) (hQ' : Q' ∈ ℓ) (hP : P ∈ ℓ) (hQ : Q ∈ ℓ)
    (hconj' : q.IsConjugateDirections (P' - q.center) (Q' - q.center))
    (hconj : q.IsConjugateDirections (P - q.center) (Q - q.center))
    (hP'P : P' ≠ P) (hP'Q : P' ≠ Q) :
    ∃ K : Plane, K ∉ ℓ ∧
      K ∈ EuclideanGeometry.Sphere.ofDiameter P' Q' ∧
      K ∈ EuclideanGeometry.Sphere.ofDiameter P Q ∧
      ⟪P' - K, Q' - K⟫ = 0 ∧
      ⟪P - K, Q - K⟫ = 0 ∧
      (∃ (w n : Plane) (hn : n ∈ ℓ.directionᗮ) (hdet : 1 + ⟪w, n⟫ ≠ 0),
        have : Nonempty ℓ := hℓ.nonempty.to_subtype
        let σ := axialAffinity ℓ w n hn hdet
        σ q.center = K ∧
        (∀ X ∈ ℓ, σ X = X) ∧
        (∀ X ∈ ℓ, ∀ Y ∈ ℓ,
          q.IsConjugateDirections (X - q.center) (Y - q.center) ↔ ⟪X - K, Y - K⟫ = 0) ∧
        (∃ c : ℝ, c ≠ 0 ∧ ∀ Z : Plane, q.eval Z - q.eval q.center = c * dist (σ Z) K ^ 2)) ∧
      (q.center - K ∉ ℓ.directionᗮ →
        ∃ M_c F G : Plane,
          M_c ∈ ℓ ∧ M_c ∈ AffineSubspace.perpBisector q.center K ∧
          F ∈ ℓ ∧ G ∈ ℓ ∧ F ≠ G ∧ M_c = midpoint ℝ F G ∧
          q.center ∈ EuclideanGeometry.Sphere.mk M_c (dist M_c q.center) ∧
          K ∈ EuclideanGeometry.Sphere.mk M_c (dist M_c q.center) ∧
          F ∈ EuclideanGeometry.Sphere.mk M_c (dist M_c q.center) ∧
          G ∈ EuclideanGeometry.Sphere.mk M_c (dist M_c q.center) ∧
          ⟪F - q.center, G - q.center⟫ = 0 ∧ ⟪F - K, G - K⟫ = 0 ∧
          q.IsConjugateDirections (F - q.center) (G - q.center) ∧
          q.IsSymmetryAxis (lineThrough q.center F) ∧
          q.IsSymmetryAxis (lineThrough q.center G)) ∧
      (q.center - K ∈ ℓ.directionᗮ →
        have : Nonempty ℓ := hℓ.nonempty.to_subtype
        q.IsSymmetryAxis (lineThrough q.center (affineProj ℓ q.center)) ∧
          q.IsSymmetryAxis (parallelLineThrough ℓ q.center)) := by
  obtain ⟨K, hK, hTh1, hTh2, ho1, ho2, w, n, hn, hdet, hσO, hσ_fix, hconj_iff, hcirc⟩ :=
    ellipse_thales_and_affinity q hq ℓ hℓ hO P' Q' P Q hP' hQ' hP hQ hconj' hconj hP'P hP'Q
  obtain ⟨hgen, horth⟩ := ellipse_axes_from_thales_center q hq ℓ hℓ hO K hK hconj_iff
  refine ⟨K, hK, hTh1, hTh2, ho1, ho2, ⟨w, n, hn, hdet, hσO, hσ_fix, hconj_iff, hcirc⟩, ?_, horth⟩
  intro hnot
  obtain ⟨M_c, F, G, hMc1, hMc2, _, hF1, hG1, hFG, hmid, hO_s, hK_s, hF_s, hG_s, hoO, hoK, hconjFG,
    haxF, haxG⟩ := hgen hnot
  exact ⟨M_c, F, G, hMc1, hMc2, hF1, hG1, hFG, hmid, hO_s, hK_s, hF_s, hG_s, hoO, hoK, hconjFG,
    haxF, haxG⟩

/-! ### 3. Concrete Non-Vacuity Witness -/

private lemma mkPlane_ne_zero (x₁ x₂ y₁ y₂ : ℝ) (h : x₁ ≠ x₂) :
    mkPlane x₁ y₁ ≠ mkPlane x₂ y₂ :=
  fun heq ↦ h (by simpa using congrArg (fun p ↦ p 0) heq)

private lemma mkPlane_mem_lineThrough {x₁ y₁ x₂ y₂ x y : ℝ} (t : ℝ)
    (hx : x = x₁ + t * (x₂ - x₁)) (hy : y = y₁ + t * (y₂ - y₁)) :
    mkPlane x y ∈ lineThrough (mkPlane x₁ y₁) (mkPlane x₂ y₂) := by
  rw [mem_lineThrough_iff]; refine ⟨t, ?_⟩
  rw [AffineMap.lineMap_apply]; ext <;> simp [hx, hy] <;> ring

private lemma mkPlane_notMem_lineThrough {x₁ y₁ x₂ y₂ x y : ℝ}
    (h : (x - x₁) * (y₂ - y₁) ≠ (y - y₁) * (x₂ - x₁)) :
    mkPlane x y ∉ lineThrough (mkPlane x₁ y₁) (mkPlane x₂ y₂) := by
  rw [mem_lineThrough_iff]; rintro ⟨t, ht⟩
  have h0 := congrArg (fun p ↦ p 0) ht; have h1 := congrArg (fun p ↦ p 1) ht
  rw [AffineMap.lineMap_apply] at h0 h1; simp at h0 h1
  apply h; linear_combination (y₂ - y₁) * h0 - (x₂ - x₁) * h1

/-- Concrete non-vacuity witness for `central_conic_type_from_conjugate_diameters` covering both
the ellipse branch (`x^2 + y^2 = 1`) and the hyperbola branch (`x^2 - y^2 = 1`) along `y = 1`. -/
theorem central_conic_type_from_conjugate_diameters_nonvacuous :
    (∃ (q : QuadraticConic) (p₀ d : Plane) (t₁ t₂ s₁ s₂ : ℝ),
      q.IsNonDegenerate ∧ q.discriminant ≠ 0 ∧ d ≠ 0 ∧
      q.center ∉ lineThrough p₀ (p₀ + d) ∧
      q.IsConjugateDirections (p₀ + t₁ • d - q.center) (p₀ + t₂ • d - q.center) ∧
      q.IsConjugateDirections (p₀ + s₁ • d - q.center) (p₀ + s₂ • d - q.center) ∧
      t₁ ≠ s₁ ∧ t₁ ≠ s₂ ∧
      (t₁ - s₁) * (t₂ - s₁) * (t₁ - s₂) * (t₂ - s₂) < 0 ∧ q.IsEllipse) ∧
    (∃ (q : QuadraticConic) (p₀ d : Plane) (t₁ t₂ s₁ s₂ : ℝ),
      q.IsNonDegenerate ∧ q.discriminant ≠ 0 ∧ d ≠ 0 ∧
      q.center ∉ lineThrough p₀ (p₀ + d) ∧
      q.IsConjugateDirections (p₀ + t₁ • d - q.center) (p₀ + t₂ • d - q.center) ∧
      q.IsConjugateDirections (p₀ + s₁ • d - q.center) (p₀ + s₂ • d - q.center) ∧
      t₁ ≠ s₁ ∧ t₁ ≠ s₂ ∧
      0 < (t₁ - s₁) * (t₂ - s₁) * (t₁ - s₂) * (t₂ - s₂) ∧ q.IsHyperbola) := by
  let p₀ : Plane := mkPlane 0 1
  let d : Plane := mkPlane 1 0
  have hd : d ≠ 0 := fun h ↦ by simpa [d] using congrArg (fun p : Plane ↦ p 0) h
  have hp₀d : p₀ + d = mkPlane 1 1 := by ext <;> simp [p₀, d]
  have hO : mkPlane 0 0 ∉ lineThrough p₀ (p₀ + d) := by
    rw [hp₀d]; exact mkPlane_notMem_lineThrough (by norm_num)
  let q₁ : QuadraticConic := ⟨1, 0, 1, 0, 0, -1⟩
  have hq₁ : q₁.IsNonDegenerate := by
    rw [QuadraticConic.isNonDegenerate_iff, QuadraticConic.det3_apply]; norm_num [q₁]
  have hdisc₁ : q₁.discriminant ≠ 0 := by rw [QuadraticConic.discriminant_apply]; norm_num [q₁]
  have hO₁ : q₁.center ∉ lineThrough p₀ (p₀ + d) := by
    rw [show q₁.center = mkPlane 0 0 by ext <;> simp [q₁]]; exact hO
  have ht₁ : q₁.IsConjugateDirections (p₀ + (1 : ℝ) • d - q₁.center)
      (p₀ + (-1 : ℝ) • d - q₁.center) := by
    rw [QuadraticConic.isConjugateDirections_iff]; norm_num [q₁, p₀, d]
  have hs₁ : q₁.IsConjugateDirections (p₀ + (2 : ℝ) • d - q₁.center)
      (p₀ + (-1 / 2 : ℝ) • d - q₁.center) := by
    rw [QuadraticConic.isConjugateDirections_iff]; norm_num [q₁, p₀, d]
  have hell : q₁.IsEllipse :=
    ((central_conic_type_from_conjugate_diameters q₁ hq₁ hdisc₁ p₀ d hd hO₁
      1 (-1) 2 (-1 / 2) ht₁ hs₁ (by norm_num) (by norm_num)).1).mp (by norm_num)
  let q₂ : QuadraticConic := ⟨1, 0, -1, 0, 0, -1⟩
  have hq₂ : q₂.IsNonDegenerate := by
    rw [QuadraticConic.isNonDegenerate_iff, QuadraticConic.det3_apply]; norm_num [q₂]
  have hdisc₂ : q₂.discriminant ≠ 0 := by rw [QuadraticConic.discriminant_apply]; norm_num [q₂]
  have hO₂ : q₂.center ∉ lineThrough p₀ (p₀ + d) := by
    rw [show q₂.center = mkPlane 0 0 by ext <;> simp [q₂]]; exact hO
  have ht₂ : q₂.IsConjugateDirections (p₀ + (2 : ℝ) • d - q₂.center)
      (p₀ + (1 / 2 : ℝ) • d - q₂.center) := by
    rw [QuadraticConic.isConjugateDirections_iff]; norm_num [q₂, p₀, d]
  have hs₂ : q₂.IsConjugateDirections (p₀ + (3 : ℝ) • d - q₂.center)
      (p₀ + (1 / 3 : ℝ) • d - q₂.center) := by
    rw [QuadraticConic.isConjugateDirections_iff]; norm_num [q₂, p₀, d]
  have hhyp : q₂.IsHyperbola :=
    ((central_conic_type_from_conjugate_diameters q₂ hq₂ hdisc₂ p₀ d hd hO₂
      2 (1 / 2) 3 (1 / 3) ht₂ hs₂ (by norm_num) (by norm_num)).2).mp (by norm_num)
  exact ⟨⟨q₁, p₀, d, 1, -1, 2, -1 / 2, hq₁, hdisc₁, hd, hO₁, ht₁, hs₁,
      by norm_num, by norm_num, by norm_num, hell⟩,
    ⟨q₂, p₀, d, 2, 1 / 2, 3, 1 / 3, hq₂, hdisc₂, hd, hO₂, ht₂, hs₂,
      by norm_num, by norm_num, by norm_num, hhyp⟩⟩

/-- Concrete non-vacuity witness for `ellipse_axes_from_conjugate_diameters` on `x^2 + 4 * y^2 = 4`
and transversal `x + y = 2` (`O - K ∉ ℓᗮ`). -/
theorem ellipse_axes_from_conjugate_diameters_nonvacuous :
    ∃ (q : QuadraticConic) (ℓ : AffineSubspace ℝ Plane) (P' Q' P Q : Plane),
      q.IsEllipse ∧ IsLine ℓ ∧ q.center ∉ ℓ ∧
      P' ∈ ℓ ∧ Q' ∈ ℓ ∧ P ∈ ℓ ∧ Q ∈ ℓ ∧
      q.IsConjugateDirections (P' - q.center) (Q' - q.center) ∧
      q.IsConjugateDirections (P - q.center) (Q - q.center) ∧
      P' ≠ P ∧ P' ≠ Q ∧ Q' ≠ P ∧ Q' ≠ Q ∧
      (∃ K M_c F G : Plane,
        K ∉ ℓ ∧
        K ∈ EuclideanGeometry.Sphere.ofDiameter P' Q' ∧
        K ∈ EuclideanGeometry.Sphere.ofDiameter P Q ∧
        q.center - K ∉ ℓ.directionᗮ ∧
        M_c ∈ ℓ ∧ M_c ∈ AffineSubspace.perpBisector q.center K ∧
        F ∈ ℓ ∧ G ∈ ℓ ∧ F ≠ G ∧
        q.IsSymmetryAxis (lineThrough q.center F) ∧
        q.IsSymmetryAxis (lineThrough q.center G)) := by
  let q : QuadraticConic := ⟨1, 0, 4, 0, 0, -4⟩
  let P' : Plane := mkPlane 2 0; let Q' : Plane := mkPlane 0 2
  let P : Plane := mkPlane 1 1; let Q : Plane := mkPlane (8 / 3) (-2 / 3)
  let ℓ : AffineSubspace ℝ Plane := lineThrough P' Q'
  have hq : q.IsEllipse := by
    rw [QuadraticConic.isEllipse_iff, QuadraticConic.isNonDegenerate_iff,
      QuadraticConic.det3_apply, QuadraticConic.discriminant_apply]; norm_num [q]
  have hO : q.center = mkPlane 0 0 := by ext <;> simp [q]
  have hℓ : IsLine ℓ := lineThrough_isLine (mkPlane_ne_zero 2 0 0 2 (by norm_num))
  have hP' : P' ∈ ℓ := left_mem_lineThrough P' Q'; have hQ' : Q' ∈ ℓ := right_mem_lineThrough P' Q'
  have hP : P ∈ ℓ := mkPlane_mem_lineThrough (1 / 2) (by norm_num) (by norm_num)
  have hQ : Q ∈ ℓ := mkPlane_mem_lineThrough (-1 / 3) (by norm_num) (by norm_num)
  have hO_not : q.center ∉ ℓ := by rw [hO]; exact mkPlane_notMem_lineThrough (by norm_num)
  have hconj' : q.IsConjugateDirections (P' - q.center) (Q' - q.center) := by
    rw [hO, QuadraticConic.isConjugateDirections_iff]; norm_num [q, P', Q']
  have hconj : q.IsConjugateDirections (P - q.center) (Q - q.center) := by
    rw [hO, QuadraticConic.isConjugateDirections_iff]; norm_num [q, P, Q]
  have hP'P := mkPlane_ne_zero 2 1 0 1 (by norm_num)
  have hP'Q := mkPlane_ne_zero 2 (8 / 3) 0 (-2 / 3) (by norm_num)
  have hQ'P := mkPlane_ne_zero 0 1 2 1 (by norm_num)
  have hQ'Q := mkPlane_ne_zero 0 (8 / 3) 2 (-2 / 3) (by norm_num)
  obtain ⟨K, hK, hTh1, hTh2, ho1, ho2, _, hgen, _⟩ := ellipse_axes_from_conjugate_diameters
    q hq ℓ hℓ hO_not P' Q' P Q hP' hQ' hP hQ hconj' hconj hP'P hP'Q
  have hnot_orth : q.center - K ∉ ℓ.directionᗮ := fun horth ↦ by
    have h0 := Submodule.inner_left_of_mem_orthogonal
      (AffineSubspace.vsub_mem_direction hQ' hP') horth
    rw [hO, inner_plane_eq] at h0; norm_num [P', Q'] at h0
    have hKx : K 0 = K 1 := by linarith
    rw [inner_plane_eq] at ho1 ho2; norm_num [P', Q', P, Q] at ho1 ho2
    have hK1 : K 0 = 1 := by nlinarith
    linarith
  obtain ⟨M_c, F, G, hMc1, hMc2, hF1, hG1, hFG, _, _, _, _, _, _, _, _, haxF, haxG⟩ :=
    hgen hnot_orth
  exact ⟨q, ℓ, P', Q', P, Q, hq, hℓ, hO_not, hP', hQ', hP, hQ, hconj', hconj,
    hP'P, hP'Q, hQ'P, hQ'Q,
    ⟨K, M_c, F, G, hK, hTh1, hTh2, hnot_orth, hMc1, hMc2, hF1, hG1, hFG, haxF, haxG⟩⟩

end

end Papers.arxiv_2310_08919
