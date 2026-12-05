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

/-!
# Equivalence of Classical and Budden Definitions of Conic Sections

This module establishes the equivalences among the four classical and metric/affine definitions
of conic sections presented in Section 2 of Ákos G. Horváth, *Elementary Constructions of conic
sections*, `arXiv:2310.08919v1`: the focus-foci/directrix definitions, the focus-leading-circle
definitions, the focus-directrix-eccentricity definition, and Budden's metric/affine coordinate
definitions.

## Main declarations

* `Papers.arxiv_2310_08919.ellipseFociLocus_eq_leadingCircleConicLocus`: equivalence between the
  two-foci definition of an ellipse and tangency to a leading circle centered at the second focus.
* `Papers.arxiv_2310_08919.hyperbolaFociLocus_eq_leadingCircleConicLocus`: equivalence between
  the two-foci definition of a hyperbola and tangency to a leading circle centered at the second
  focus.
* `Papers.arxiv_2310_08919.parabolaFocusLineLocus_eq_leadingLineConicLocus`: equivalence between
  equidistance from focus and directrix and tangency to the leading line.
* `Papers.arxiv_2310_08919.ellipseFociLocus_eq_focusDirectrixLocus`,
  `Papers.arxiv_2310_08919.hyperbolaFociLocus_eq_focusDirectrixLocus`,
  `Papers.arxiv_2310_08919.parabolaFocusLineLocus_eq_focusDirectrixLocus`: equivalences between
  the focus/semi-axis definitions and the focus-directrix-eccentricity definition.
* `Papers.arxiv_2310_08919.buddenCentralLocus_iff_affine_coords`,
  `Papers.arxiv_2310_08919.ellipse_affine_budden_derivation`: centered affine coordinate
  characterization of Budden's central conic locus and derivation from an orthogonal affinity of a
  circle.
* `Papers.arxiv_2310_08919.buddenCentralLocus_eq_ellipseFociLocus_of_axes`,
  `Papers.arxiv_2310_08919.buddenCentralLocus_eq_hyperbolaFociLocus_of_axes`,
  `Papers.arxiv_2310_08919.buddenParabolaLocus_eq_parabolaFocusLineLocus`: equivalences between
  Budden's definitions along principal axes and the focus definitions of ellipses, hyperbolas,
  and parabolas.
* `Papers.arxiv_2310_08919.buddenCentralLocus_is_ellipse`,
  `Papers.arxiv_2310_08919.buddenCentralLocus_is_hyperbola`,
  `Papers.arxiv_2310_08919.buddenParabolaLocus_is_parabola`: general non-orthogonal equivalence
  theorems showing that Budden's central and parabolic loci in arbitrary skew conjugate frames
  coincide with classical focus-defined ellipses, hyperbolas, and parabolas.

## Source correspondence

* `def:fociandsemiaxes`, `def:focusandleadingcircle`, `def:focusandleadingline`
  (`hardconicconstructions_basic.tex`, lines 84–96): equivalence of the focus, leading-circle,
  and focus-directrix definitions.
* `def:budden` and `fig:affineequation` (`hardconicconstructions_basic.tex`, lines 98–123):
  affine equation derivation and equivalence of Budden's definitions with the classical
  definitions.

## Formalization notes

None.
-/

namespace Papers.arxiv_2310_08919

open scoped RealInnerProductSpace

public section

/-! ### Orthonormal Frame and Distance-to-Line Helpers -/

private theorem plane_orthonormal_decomp {u₀ v₀ : Plane}
    (hu₀ : ‖u₀‖ = 1) (hv₀ : ‖v₀‖ = 1) (huv : ⟪u₀, v₀⟫ = 0) (w : Plane) :
    w = ⟪w, u₀⟫ • u₀ + ⟪w, v₀⟫ • v₀ := by
  have hli : LinearIndependent ℝ ![u₀, v₀] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • u₀ + c 1 • v₀ = 0 := by simpa [Fin.sum_univ_two] using hc
    have h0 : c 0 = 0 := by
      have hinner := congrArg (fun x ↦ ⟪x, u₀⟫) hsum
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
        real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one] at hinner
      rw [real_inner_comm _ _, huv, mul_zero, add_zero] at hinner
      exact hinner
    have h1 : c 1 = 0 := by
      have hinner := congrArg (fun x ↦ ⟪x, v₀⟫) hsum
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
        real_inner_self_eq_norm_sq, hv₀, one_pow, mul_one, huv, mul_zero, zero_add] at hinner
      exact hinner
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span ℝ (Set.range ![u₀, v₀]) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  have hvu₀ : ⟪v₀, u₀⟫ = 0 := by rw [real_inner_comm]; exact huv
  set z : Plane := w - (⟪w, u₀⟫ • u₀ + ⟪w, v₀⟫ • v₀)
  have hzu : ⟪z, u₀⟫ = 0 := by
    simp only [z, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one, hvu₀, mul_zero, add_zero, sub_self]
  have hzv : ⟪z, v₀⟫ = 0 := by
    simp only [z, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hv₀, one_pow, mul_one, huv, mul_zero, zero_add, sub_self]
  have hz_orth : ∀ y ∈ Submodule.span ℝ (Set.range ![u₀, v₀]), ⟪z, y⟫ = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
      rw [inner_add_right, ha, hb, add_zero]) (fun r a _ ha ↦ by
      rw [inner_smul_right, ha, mul_zero]) hy
    rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
  have hzz : ⟪z, z⟫ = 0 := hz_orth z (hspan ▸ Submodule.mem_top)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzz)

private theorem plane_orth_norm_sq {u v : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (x y : ℝ) :
    ‖x • u + y • v‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hu, hv, one_pow, mul_one, huv, hvu, mul_zero]
  ring

private theorem plane_orth_decomp_scaled (u v O : Plane) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : ‖u‖ = a) (hv : ‖v‖ = b) (huv : ⟪u, v⟫ = 0) (P : Plane) :
    P = O + (⟪P - O, u⟫ / a ^ 2) • u + (⟪P - O, v⟫ / b ^ 2) • v := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hu₀ : ‖(1 / a) • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ha), hu, one_div_mul_cancel ha_ne]
  have hv₀ : ‖(1 / b) • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hb), hv, one_div_mul_cancel hb_ne]
  have hu₀v₀ : ⟪(1 / a) • u, (1 / b) • v⟫ = 0 := by
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, huv, mul_zero]
  have hd := plane_orthonormal_decomp hu₀ hv₀ hu₀v₀ (P - O)
  simp only [inner_smul_right, smul_smul] at hd
  have h1 : (⟪P - O, u⟫ / a ^ 2) • u = (1 / a * ⟪P - O, u⟫ * (1 / a)) • u := by
    congr 1; field_simp
  have h2 : (⟪P - O, v⟫ / b ^ 2) • v = (1 / b * ⟪P - O, v⟫ * (1 / b)) • v := by
    congr 1; field_simp
  rw [add_assoc, h1, h2, ← hd, add_sub_cancel]

private theorem plane_orth_coords_iff (u v O P : Plane) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : ‖u‖ = a) (hv : ‖v‖ = b) (huv : ⟪u, v⟫ = 0)
    (Φ : ℝ → ℝ → Prop) :
    (∃ x' y' : ℝ, P = O + x' • u + y' • v ∧ Φ x' y') ↔
      Φ (⟪P - O, u⟫ / a ^ 2) (⟪P - O, v⟫ / b ^ 2) := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  constructor
  · rintro ⟨x', y', hP', hΦ⟩
    have hsub : P - O = x' • u + y' • v := by rw [hP']; abel
    have hx' : ⟪P - O, u⟫ / a ^ 2 = x' := by
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, hvu, mul_zero, add_zero]
      field_simp
    have hy' : ⟪P - O, v⟫ / b ^ 2 = y' := by
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv, huv, mul_zero, zero_add]
      field_simp
    rwa [hx', hy']
  · exact fun hΦ ↦ ⟨_, _, plane_orth_decomp_scaled u v O ha hb hu hv huv P, hΦ⟩

private theorem plane_orth_coords_and_iff (u v O P : Plane) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : ‖u‖ = a) (hv : ‖v‖ = b) (huv : ⟪u, v⟫ = 0)
    (R Φ : ℝ → ℝ → Prop) :
    (∃ x' y' : ℝ, R x' y' ∧ P = O + x' • u + y' • v ∧ Φ x' y') ↔
      R (⟪P - O, u⟫ / a ^ 2) (⟪P - O, v⟫ / b ^ 2) ∧
        Φ (⟪P - O, u⟫ / a ^ 2) (⟪P - O, v⟫ / b ^ 2) := by
  have h := plane_orth_coords_iff u v O P ha hb hu hv huv (fun x' y' ↦ R x' y' ∧ Φ x' y')
  refine Iff.trans ?_ h
  constructor <;> rintro ⟨x', y', h1, h2, h3⟩
  · exact ⟨x', y', h2, h1, h3⟩
  · exact ⟨x', y', h2, h1, h3⟩

private theorem lineThrough_direction_eq_span (O u₀ : Plane) :
    (lineThrough O (O + u₀)).direction = ℝ ∙ u₀ := by
  rw [lineThrough_def, direction_affineSpan, vectorSpan_pair, vsub_eq_sub, sub_add_cancel_left]
  exact Submodule.span_singleton_eq_span_singleton.mpr
    ⟨Units.mk0 (-1) (by norm_num), by simp⟩

private theorem perpLineThrough_lineThrough_eq_mk' (O u₀ D₀ : Plane) :
    perpLineThrough (lineThrough O (O + u₀)) D₀ = AffineSubspace.mk' D₀ (ℝ ∙ u₀)ᗮ := by
  rw [perpLineThrough_def, lineThrough_direction_eq_span]

private theorem infDist_perpLineThrough_eq {O u₀ : Plane} (hu₀ : ‖u₀‖ = 1) (δ : ℝ) (P : Plane) :
    Metric.infDist P (perpLineThrough (lineThrough O (O + u₀)) (O + δ • u₀)) =
      |⟪P - O, u₀⟫ - δ| := by
  set d := perpLineThrough (lineThrough O (O + u₀)) (O + δ • u₀)
  set Q : Plane := P - (⟪P - O, u₀⟫ - δ) • u₀
  have hQ_mem : Q ∈ d := by
    rw [show d = AffineSubspace.mk' (O + δ • u₀) (ℝ ∙ u₀)ᗮ from
      perpLineThrough_lineThrough_eq_mk' O u₀ (O + δ • u₀), AffineSubspace.mem_mk',
      Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hdiff : Q -ᵥ (O + δ • u₀) = (P - O) - ⟪P - O, u₀⟫ • u₀ := by
      simp only [Q, vsub_eq_sub]; module
    rw [hdiff, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one, sub_self]
  have hdistPQ : dist P Q = |⟪P - O, u₀⟫ - δ| := by
    rw [dist_eq_norm, show P - Q = (⟪P - O, u₀⟫ - δ) • u₀ by simp only [Q]; abel,
      norm_smul, Real.norm_eq_abs, hu₀, mul_one]
  refine le_antisymm ?_ ?_
  · rw [← hdistPQ]; exact Metric.infDist_le_dist_of_mem hQ_mem
  · have hne : Nonempty d := ⟨⟨Q, hQ_mem⟩⟩
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun R ↦ ?_
    rw [← hdistPQ]
    have hRQ_orth : R.1 -ᵥ Q ∈ (ℝ ∙ u₀)ᗮ := by
      have hR' : R.1 ∈ AffineSubspace.mk' (O + δ • u₀) (ℝ ∙ u₀)ᗮ := by
        rw [← perpLineThrough_lineThrough_eq_mk']; exact R.2
      have hQ' : Q ∈ AffineSubspace.mk' (O + δ • u₀) (ℝ ∙ u₀)ᗮ := by
        rw [← perpLineThrough_lineThrough_eq_mk']; exact hQ_mem
      convert Submodule.sub_mem _ (AffineSubspace.mem_mk'.mp hR')
        (AffineSubspace.mem_mk'.mp hQ') using 1
      simp only [vsub_eq_sub]; abel
    have hinner : ⟪P - Q, Q - R.1⟫ = 0 := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, vsub_eq_sub,
        real_inner_comm] at hRQ_orth
      rw [show P - Q = (⟪P - O, u₀⟫ - δ) • u₀ by simp only [Q]; abel, inner_smul_left,
        RCLike.conj_to_real, show Q - R.1 = -(R.1 - Q) by abel, inner_neg_right,
        hRQ_orth, neg_zero, mul_zero]
    have hpyth : dist P R.1 ^ 2 = dist P Q ^ 2 + dist Q R.1 ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
        show P - R.1 = (P - Q) + (Q - R.1) by abel, norm_add_sq_real, hinner]
      ring
    refine le_of_sq_le_sq ?_ dist_nonneg
    nlinarith [sq_nonneg (dist Q R.1)]

/-! ### Focus-Foci and Focus-Leading-Circle/Line Equivalences (`def:fociandsemiaxes` ↔
`def:focusandleadingcircle`) -/

/-- An ellipse with foci `F₁, F₂` and semi-major axis `a` (`dist F₁ F₂ < 2 * a`) coincides with the
locus of centers of circles passing through `F₁` and tangent to the leading circle centered at `F₂`
of radius `2 * a`. -/
theorem ellipseFociLocus_eq_leadingCircleConicLocus {F₁ F₂ : Plane} {a : ℝ}
    (ha : dist F₁ F₂ < 2 * a) :
    ellipseFociLocus F₁ F₂ a = leadingCircleConicLocus ⟨F₂, 2 * a⟩ F₁ := by
  have ha_pos : 0 ≤ 2 * a := le_trans dist_nonneg (le_of_lt ha)
  ext P
  rw [mem_ellipseFociLocus_iff, mem_leadingCircleConicLocus_iff, areTangentCircles_iff,
    EuclideanGeometry.Sphere.isExtTangent_iff_dist_center,
    EuclideanGeometry.Sphere.isIntTangent_iff_dist_center,
    EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
  dsimp only
  constructor
  · intro hsum
    exact Or.inr (Or.inl ⟨by linarith, dist_nonneg, ha_pos⟩)
  · rintro (⟨hext, _, _⟩ | ⟨hint₁, _, _⟩ | ⟨hint₂, _, _⟩)
    · exfalso
      have htri : dist P F₂ ≤ dist P F₁ + dist F₁ F₂ := dist_triangle P F₁ F₂
      linarith
    · linarith
    · exfalso
      rw [dist_comm F₂ P] at hint₂
      have htri : dist P F₁ ≤ dist P F₂ + dist F₁ F₂ := by
        rw [dist_comm F₁ F₂]; exact dist_triangle P F₂ F₁
      linarith

/-- A hyperbola with foci `F₁, F₂` and semi-transverse axis `a` (`0 < a`, `2 * a < dist F₁ F₂`)
coincides with the locus of centers of circles passing through `F₁` and tangent to the leading
circle centered at `F₂` of radius `2 * a`. -/
theorem hyperbolaFociLocus_eq_leadingCircleConicLocus {F₁ F₂ : Plane} {a : ℝ}
    (ha : 0 < a) (hF : 2 * a < dist F₁ F₂) :
    hyperbolaFociLocus F₁ F₂ a = leadingCircleConicLocus ⟨F₂, 2 * a⟩ F₁ := by
  have ha2 : 0 ≤ 2 * a := by linarith
  ext P
  rw [mem_hyperbolaFociLocus_iff, mem_leadingCircleConicLocus_iff, areTangentCircles_iff,
    EuclideanGeometry.Sphere.isExtTangent_iff_dist_center,
    EuclideanGeometry.Sphere.isIntTangent_iff_dist_center,
    EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
  dsimp only
  constructor
  · intro habs
    rcases abs_eq ha2 |>.mp habs with hpos | hneg
    · right; right; rw [dist_comm F₂ P]; exact ⟨by linarith, ha2, dist_nonneg⟩
    · left; exact ⟨by linarith, dist_nonneg, ha2⟩
  · rintro (⟨hext, _, _⟩ | ⟨hint₁, _, _⟩ | ⟨hint₂, _, _⟩)
    · rw [show dist P F₁ - dist P F₂ = -(2 * a) by linarith, abs_neg, abs_of_nonneg ha2]
    · exfalso
      have htri : dist F₁ F₂ ≤ dist P F₁ + dist P F₂ := by
        rw [dist_comm P F₁]; exact dist_triangle F₁ P F₂
      linarith
    · rw [dist_comm F₂ P] at hint₂
      rw [show dist P F₁ - dist P F₂ = 2 * a by linarith, abs_of_nonneg ha2]

/-- A parabola with focus `F` and directrix line `l` coincides with the locus of centers of
circles passing through `F` and tangent to the leading line `l`. -/
theorem parabolaFocusLineLocus_eq_leadingLineConicLocus {F : Plane} {l : AffineSubspace ℝ Plane}
    (hl : IsLine l) :
    parabolaFocusLineLocus F l = leadingLineConicLocus l F := by
  have hne : Nonempty l := hl.nonempty.to_subtype
  ext P
  rw [mem_parabolaFocusLineLocus_iff, mem_leadingLineConicLocus_iff,
    ← EuclideanGeometry.Sphere.infDist_eq_radius_iff_isTangent]
  dsimp only
  exact eq_comm

/-! ### Focus-Foci and Focus-Directrix Equivalences (`def:fociandsemiaxes` ↔
`def:focusandleadingline`) -/

private theorem foci_shift_norm_sq (O u₀ P : Plane) (hu₀ : ‖u₀‖ = 1) (s : ℝ) :
    dist P (O + s • u₀) ^ 2 =
      (⟪P - O, u₀⟫ - s) ^ 2 + ‖(P - O) - ⟪P - O, u₀⟫ • u₀‖ ^ 2 := by
  set x : ℝ := ⟪P - O, u₀⟫
  set w : Plane := (P - O) - x • u₀
  have hwu : ⟪w, u₀⟫ = 0 := by
    simp only [w, x, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one, sub_self]
  have huw : ⟪u₀, w⟫ = 0 := by rw [real_inner_comm]; exact hwu
  rw [dist_eq_norm, show P - (O + s • u₀) = (x - s) • u₀ + w by simp only [w]; module,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one, hwu, huw, mul_zero]
  ring

private theorem ecc_directrix_abs_eq {a c x : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (c / a) * |x - a ^ 2 / c| = |(c / a) * x - a| := by
  have hca_pos : 0 < c / a := div_pos hc ha
  calc
    (c / a) * |x - a ^ 2 / c| = |c / a| * |x - a ^ 2 / c| := by rw [abs_of_pos hca_pos]
    _ = |(c / a) * (x - a ^ 2 / c)| := (abs_mul _ _).symm
    _ = |(c / a) * x - a| := by congr 1; field_simp

private theorem ellipse_foci_iff_coord {O u₀ P : Plane} (hu₀ : ‖u₀‖ = 1) {a c : ℝ}
    (hc : 0 < c) (hca : c < a) :
    dist P (O + c • u₀) + dist P (O - c • u₀) = 2 * a ↔
      dist P (O + c • u₀) = (c / a) * |⟪P - O, u₀⟫ - a ^ 2 / c| := by
  have ha : 0 < a := lt_trans hc hca
  have hr1_sq := foci_shift_norm_sq O u₀ P hu₀ c
  have hr2_sq : dist P (O - c • u₀) ^ 2 =
      (⟪P - O, u₀⟫ + c) ^ 2 + ‖(P - O) - ⟪P - O, u₀⟫ • u₀‖ ^ 2 := by
    have h := foci_shift_norm_sq O u₀ P hu₀ (-c)
    rw [neg_smul, ← sub_eq_add_neg, sub_neg_eq_add] at h
    exact h
  rw [ecc_directrix_abs_eq ha hc, abs_sub_comm]
  set x := ⟪P - O, u₀⟫
  set wn := ‖(P - O) - x • u₀‖
  set r₁ := dist P (O + c • u₀)
  set r₂ := dist P (O - c • u₀)
  constructor
  · intro hsum
    have hdiff_sq : r₂ ^ 2 - r₁ ^ 2 = 4 * c * x := by rw [hr2_sq, hr1_sq]; ring
    have hdiff : r₂ - r₁ = 2 * (c / a) * x := by
      have hfac : (r₂ - r₁) * (r₂ + r₁) = 4 * c * x := by linarith
      have hrsum : r₂ + r₁ = 2 * a := by linarith
      rw [hrsum] at hfac
      field_simp at hfac ⊢
      linarith
    have hr1_eq : r₁ = a - (c / a) * x := by linarith
    rw [hr1_eq, abs_of_nonneg (by rw [← hr1_eq]; exact dist_nonneg)]
  · intro hr1_abs
    have hr1_sq' : r₁ ^ 2 = (a - (c / a) * x) ^ 2 := by rw [hr1_abs, sq_abs]
    have hw_sq : wn ^ 2 = (a ^ 2 - c ^ 2) * (1 - (x / a) ^ 2) := by
      have h1 : (x - c) ^ 2 + wn ^ 2 = (a - (c / a) * x) ^ 2 := by linarith
      field_simp at h1 ⊢
      linarith
    have hr2_sq' : r₂ ^ 2 = (a + (c / a) * x) ^ 2 := by
      rw [hr2_sq, hw_sq]; field_simp; ring
    have hx_bound : x ^ 2 ≤ a ^ 2 := by
      have hnn : 0 ≤ (a ^ 2 - c ^ 2) * (1 - (x / a) ^ 2) := hw_sq ▸ sq_nonneg wn
      have h1 : 0 ≤ 1 - (x / a) ^ 2 := nonneg_of_mul_nonneg_right hnn (by nlinarith)
      rwa [div_pow, sub_nonneg, div_le_one (sq_pos_of_pos ha)] at h1
    have hcx_bound : |(c / a) * x| < a := by
      rw [abs_mul, abs_of_pos (div_pos hc ha)]
      have hxa : |x| ≤ a := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hmul := mul_le_mul_of_nonneg_left hxa (le_of_lt (div_pos hc ha))
      rw [div_mul_cancel₀ _ (ne_of_gt ha)] at hmul
      exact lt_of_le_of_lt hmul hca
    have hr1_eq : r₁ = a - (c / a) * x := by
      rw [hr1_abs, abs_of_pos (by linarith [(abs_lt.mp hcx_bound).2])]
    have hr2_eq : r₂ = a + (c / a) * x := by
      have hpos2 : 0 < a + (c / a) * x := by linarith [(abs_lt.mp hcx_bound).1]
      nlinarith [dist_nonneg (x := P) (y := O - c • u₀)]
    linarith

private theorem hyperbola_foci_iff_coord {O u₀ P : Plane} (hu₀ : ‖u₀‖ = 1) {a c : ℝ}
    (ha : 0 < a) (hac : a < c) :
    |dist P (O + c • u₀) - dist P (O - c • u₀)| = 2 * a ↔
      dist P (O + c • u₀) = (c / a) * |⟪P - O, u₀⟫ - a ^ 2 / c| := by
  have hc : 0 < c := lt_trans ha hac
  have hr1_sq := foci_shift_norm_sq O u₀ P hu₀ c
  have hr2_sq : dist P (O - c • u₀) ^ 2 =
      (⟪P - O, u₀⟫ + c) ^ 2 + ‖(P - O) - ⟪P - O, u₀⟫ • u₀‖ ^ 2 := by
    have h := foci_shift_norm_sq O u₀ P hu₀ (-c)
    rw [neg_smul, ← sub_eq_add_neg, sub_neg_eq_add] at h
    exact h
  rw [ecc_directrix_abs_eq ha hc]
  set x := ⟪P - O, u₀⟫
  set wn := ‖(P - O) - x • u₀‖
  set r₁ := dist P (O + c • u₀)
  set r₂ := dist P (O - c • u₀)
  have ha2 : 0 ≤ 2 * a := by linarith
  constructor
  · intro habs
    have hdiff_sq : r₂ ^ 2 - r₁ ^ 2 = 4 * c * x := by rw [hr2_sq, hr1_sq]; ring
    rcases abs_eq ha2 |>.mp habs with hpos | hneg
    · have hsum : r₁ + r₂ = -2 * (c / a) * x := by
        have hfac : -(r₁ - r₂) * (r₁ + r₂) = 4 * c * x := by linarith
        rw [hpos] at hfac; field_simp at hfac ⊢; linarith
      have hr1_eq : r₁ = a - (c / a) * x := by linarith
      rw [abs_sub_comm, hr1_eq, abs_of_nonneg (by rw [← hr1_eq]; exact dist_nonneg)]
    · have hsum : r₁ + r₂ = 2 * (c / a) * x := by
        have hfac : (r₂ - r₁) * (r₂ + r₁) = 4 * c * x := by linarith
        rw [show r₂ - r₁ = 2 * a by linarith] at hfac; field_simp at hfac ⊢; linarith
      have hr1_eq : r₁ = (c / a) * x - a := by linarith
      rw [hr1_eq, abs_of_nonneg (by rw [← hr1_eq]; exact dist_nonneg)]
  · intro hr1_abs
    have hr1_sq' : r₁ ^ 2 = ((c / a) * x - a) ^ 2 := by rw [hr1_abs, sq_abs]
    have hw_sq : wn ^ 2 = (c ^ 2 - a ^ 2) * ((x / a) ^ 2 - 1) := by
      have h1 : (x - c) ^ 2 + wn ^ 2 = ((c / a) * x - a) ^ 2 := by linarith
      field_simp at h1 ⊢; linarith
    have hr2_sq' : r₂ ^ 2 = ((c / a) * x + a) ^ 2 := by
      rw [hr2_sq, hw_sq]; field_simp; ring
    have hx_bound : a ^ 2 ≤ x ^ 2 := by
      have hnn : 0 ≤ (c ^ 2 - a ^ 2) * ((x / a) ^ 2 - 1) := hw_sq ▸ sq_nonneg wn
      have h1 : 0 ≤ (x / a) ^ 2 - 1 := nonneg_of_mul_nonneg_right hnn (by nlinarith)
      rwa [div_pow, sub_nonneg, one_le_div (sq_pos_of_pos ha)] at h1
    rcases le_or_gt a x with hxa | hxa
    · have hcx : c ≤ (c / a) * x := by
        have hmul := mul_le_mul_of_nonneg_left hxa (le_of_lt (div_pos hc ha))
        rwa [div_mul_cancel₀ _ (ne_of_gt ha)] at hmul
      have hr1_eq : r₁ = (c / a) * x - a := by rw [hr1_abs, abs_of_pos (by linarith)]
      have hr2_eq : r₂ = (c / a) * x + a := by
        have hpos2 : 0 < (c / a) * x + a := by linarith
        nlinarith [dist_nonneg (x := P) (y := O - c • u₀)]
      rw [show r₁ - r₂ = -(2 * a) by linarith, abs_neg, abs_of_nonneg ha2]
    · have hxa' : x ≤ -a := by nlinarith
      have hcx : (c / a) * x ≤ -c := by
        have hmul := mul_le_mul_of_nonneg_left hxa' (le_of_lt (div_pos hc ha))
        have heq : (c / a) * (-a) = -c := by field_simp
        linarith
      have hr1_eq : r₁ = a - (c / a) * x := by rw [hr1_abs, abs_of_neg (by linarith)]; ring
      have hr2_eq : r₂ = -((c / a) * x + a) := by
        have hneg2 : (c / a) * x + a < 0 := by linarith
        nlinarith [dist_nonneg (x := P) (y := O - c • u₀)]
      rw [show r₁ - r₂ = 2 * a by linarith, abs_of_nonneg ha2]

private theorem foci_axis_decomposition {F₁ F₂ : Plane} (hF : F₁ ≠ F₂) :
    ‖(1 / dist F₁ F₂) • (F₁ - F₂)‖ = 1 ∧
      F₁ = midpoint ℝ F₁ F₂ + (dist F₁ F₂ / 2) • ((1 / dist F₁ F₂) • (F₁ - F₂)) ∧
      F₂ = midpoint ℝ F₁ F₂ - (dist F₁ F₂ / 2) • ((1 / dist F₁ F₂) • (F₁ - F₂)) ∧
      lineThrough F₁ F₂ =
        lineThrough (midpoint ℝ F₁ F₂)
          (midpoint ℝ F₁ F₂ + (1 / dist F₁ F₂) • (F₁ - F₂)) := by
  have hd_pos : 0 < dist F₁ F₂ := dist_pos.mpr hF
  have hd_ne : dist F₁ F₂ ≠ 0 := ne_of_gt hd_pos
  have hu₀ : ‖(1 / dist F₁ F₂) • (F₁ - F₂)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd_pos),
      ← dist_eq_norm, one_div_mul_cancel hd_ne]
  have hhalf : (⅟2 : ℝ) = 1 / 2 := by norm_num
  have hmid : midpoint ℝ F₁ F₂ = (1 / 2 : ℝ) • (F₁ + F₂) := by
    rw [midpoint_eq_smul_add, hhalf]
  have hsc : (dist F₁ F₂ / 2) * (1 / dist F₁ F₂) = 1 / 2 := by field_simp
  refine ⟨hu₀, ?_, ?_, ?_⟩
  · rw [hmid, smul_smul, hsc]; module
  · rw [hmid, smul_smul, hsc]; module
  · have hO_mem : midpoint ℝ F₁ F₂ ∈ lineThrough F₁ F₂ := by
      rw [mem_lineThrough_iff]
      exact ⟨1 / 2, by rw [AffineMap.lineMap_apply, hmid, vadd_eq_add, vsub_eq_sub]; module⟩
    have hOu_mem : midpoint ℝ F₁ F₂ + (1 / dist F₁ F₂) • (F₁ - F₂) ∈ lineThrough F₁ F₂ := by
      rw [mem_lineThrough_iff]
      refine ⟨1 / 2 - 1 / dist F₁ F₂, ?_⟩
      rw [AffineMap.lineMap_apply, hmid, vadd_eq_add, vsub_eq_sub]; module
    have hdir : (lineThrough F₁ F₂).direction =
        (lineThrough (midpoint ℝ F₁ F₂)
          (midpoint ℝ F₁ F₂ + (1 / dist F₁ F₂) • (F₁ - F₂))).direction := by
      rw [lineThrough_direction_eq_span, lineThrough_def, direction_affineSpan,
        vectorSpan_pair, vsub_eq_sub]
      refine Submodule.span_singleton_eq_span_singleton.mpr
        ⟨Units.mk0 (1 / dist F₁ F₂) (one_div_ne_zero hd_ne), ?_⟩
      simp only [Units.smul_def, Units.val_mk0]
    exact AffineSubspace.ext_of_direction_eq hdir
      ⟨midpoint ℝ F₁ F₂, hO_mem, left_mem_lineThrough _ _⟩

private theorem ellipseFociLocus_eq_focusDirectrixLocus_axis (O : Plane) {u₀ : Plane}
    (hu₀ : ‖u₀‖ = 1) {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    ellipseFociLocus (O + c • u₀) (O - c • u₀) a =
      focusDirectrixLocus (O + c • u₀)
        (perpLineThrough (lineThrough O (O + u₀)) (O + (a ^ 2 / c) • u₀))
        (c / a) := by
  ext P
  rw [mem_ellipseFociLocus_iff, mem_focusDirectrixLocus_iff, infDist_perpLineThrough_eq hu₀]
  exact ellipse_foci_iff_coord hu₀ hc hca

private theorem hyperbolaFociLocus_eq_focusDirectrixLocus_axis (O : Plane) {u₀ : Plane}
    (hu₀ : ‖u₀‖ = 1) {a c : ℝ} (ha : 0 < a) (hac : a < c) :
    hyperbolaFociLocus (O + c • u₀) (O - c • u₀) a =
      focusDirectrixLocus (O + c • u₀)
        (perpLineThrough (lineThrough O (O + u₀)) (O + (a ^ 2 / c) • u₀))
        (c / a) := by
  ext P
  rw [mem_hyperbolaFociLocus_iff, mem_focusDirectrixLocus_iff, infDist_perpLineThrough_eq hu₀]
  exact hyperbola_foci_iff_coord hu₀ ha hac

/-- An ellipse with distinct foci `F₁, F₂` and semi-major axis `a` (`dist F₁ F₂ < 2 * a`) coincides
with the focus-directrix locus for focus `F₁`, eccentricity `e = (dist F₁ F₂ / 2) / a < 1`, and
directrix perpendicular to `F₁F₂` at signed distance `a ^ 2 / (dist F₁ F₂ / 2)` from the center
`midpoint ℝ F₁ F₂` toward `F₁`. -/
theorem ellipseFociLocus_eq_focusDirectrixLocus {F₁ F₂ : Plane} (hF : F₁ ≠ F₂) {a : ℝ}
    (ha : dist F₁ F₂ < 2 * a) :
    ellipseFociLocus F₁ F₂ a =
      focusDirectrixLocus F₁
        (perpLineThrough (lineThrough F₁ F₂)
          (midpoint ℝ F₁ F₂ +
            (a ^ 2 / (dist F₁ F₂ / 2)) • ((1 / dist F₁ F₂) • (F₁ - F₂))))
        ((dist F₁ F₂ / 2) / a) := by
  rcases foci_axis_decomposition hF with ⟨hu₀, hF₁, hF₂, hline⟩
  have hd_pos : 0 < dist F₁ F₂ := dist_pos.mpr hF
  have h := ellipseFociLocus_eq_focusDirectrixLocus_axis (midpoint ℝ F₁ F₂) hu₀
    (a := a) (c := dist F₁ F₂ / 2) (by linarith) (by linarith)
  rwa [← hF₁, ← hF₂, ← hline] at h

/-- A hyperbola with foci `F₁, F₂` and semi-transverse axis `a` (`0 < a`, `2 * a < dist F₁ F₂`)
coincides with the focus-directrix locus for focus `F₁`, eccentricity
`e = (dist F₁ F₂ / 2) / a > 1`, and directrix perpendicular to `F₁F₂` at signed distance
`a ^ 2 / (dist F₁ F₂ / 2)` from the center `midpoint ℝ F₁ F₂` toward `F₁`. -/
theorem hyperbolaFociLocus_eq_focusDirectrixLocus {F₁ F₂ : Plane} {a : ℝ}
    (ha : 0 < a) (hF : 2 * a < dist F₁ F₂) :
    hyperbolaFociLocus F₁ F₂ a =
      focusDirectrixLocus F₁
        (perpLineThrough (lineThrough F₁ F₂)
          (midpoint ℝ F₁ F₂ +
            (a ^ 2 / (dist F₁ F₂ / 2)) • ((1 / dist F₁ F₂) • (F₁ - F₂))))
        ((dist F₁ F₂ / 2) / a) := by
  have hd_pos : 0 < dist F₁ F₂ := by linarith
  rcases foci_axis_decomposition (dist_pos.mp hd_pos) with ⟨hu₀, hF₁, hF₂, hline⟩
  have h := hyperbolaFociLocus_eq_focusDirectrixLocus_axis (midpoint ℝ F₁ F₂) hu₀ ha
    (c := dist F₁ F₂ / 2) (by linarith)
  rwa [← hF₁, ← hF₂, ← hline] at h

/-- A parabola with focus `F` and directrix `l` coincides with the focus-directrix locus of
eccentricity `1`. -/
theorem parabolaFocusLineLocus_eq_focusDirectrixLocus {F : Plane} {l : AffineSubspace ℝ Plane} :
    parabolaFocusLineLocus F l = focusDirectrixLocus F l 1 := by
  ext P; simp

/-! ### Budden's Metric/Affine Definition and Affine Equation (`def:budden` &
`fig:affineequation`) -/

private theorem lineMap_eq_midpoint_add_centered (Q Q' : Plane) (x_c : ℝ) :
    AffineMap.lineMap Q Q' ((1 + x_c) / 2) =
      midpoint ℝ Q Q' + x_c • ((1 / 2 : ℝ) • (Q' - Q)) := by
  have hhalf : (⅟2 : ℝ) = 1 / 2 := by norm_num
  rw [AffineMap.lineMap_apply, midpoint_eq_smul_add, hhalf, vadd_eq_add, vsub_eq_sub]
  module

/-- Centered affine coordinate characterization of Budden's central conic locus (`def:budden`) in
the frame `(O, u, v)` with center `O = midpoint ℝ Q Q'` and `u = (1 / 2 : ℝ) • (Q' - Q)`. -/
theorem buddenCentralLocus_iff_centered (Q Q' v P : Plane) (ν : ℝ) :
    P ∈ buddenCentralLocus Q Q' v ν ↔
      ∃ x_c y : ℝ,
        P = midpoint ℝ Q Q' + x_c • ((1 / 2 : ℝ) • (Q' - Q)) + y • v ∧
        y ^ 2 * ‖v‖ ^ 2 = ν * (x_c ^ 2 - 1) * ‖(1 / 2 : ℝ) • (Q' - Q)‖ ^ 2 := by
  rw [mem_buddenCentralLocus_iff]
  have hdist : dist Q Q' ^ 2 = 4 * ‖(1 / 2 : ℝ) • (Q' - Q)‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_rev, norm_smul, Real.norm_eq_abs]; norm_num; ring
  constructor
  · rintro ⟨x, y, hP, heq⟩
    refine ⟨2 * x - 1, y, ?_, ?_⟩
    · have hx : (1 + (2 * x - 1)) / 2 = x := by ring
      calc
        P = AffineMap.lineMap Q Q' x + y • v := hP
        _ = AffineMap.lineMap Q Q' ((1 + (2 * x - 1)) / 2) + y • v := by rw [hx]
        _ = midpoint ℝ Q Q' + (2 * x - 1) • ((1 / 2 : ℝ) • (Q' - Q)) + y • v := by
            rw [lineMap_eq_midpoint_add_centered]
    · rw [hdist] at heq
      linarith [show ν * (-x * (1 - x)) * (4 * ‖(1 / 2 : ℝ) • (Q' - Q)‖ ^ 2) =
        ν * ((2 * x - 1) ^ 2 - 1) * ‖(1 / 2 : ℝ) • (Q' - Q)‖ ^ 2 by ring]
  · rintro ⟨x_c, y, hP, heq⟩
    refine ⟨(1 + x_c) / 2, y, ?_, ?_⟩
    · rw [hP, lineMap_eq_midpoint_add_centered]
    · rw [hdist]
      linarith [show ν * (-((1 + x_c) / 2) * (1 - (1 + x_c) / 2)) *
        (4 * ‖(1 / 2 : ℝ) • (Q' - Q)‖ ^ 2) =
        ν * (x_c ^ 2 - 1) * ‖(1 / 2 : ℝ) • (Q' - Q)‖ ^ 2 by ring]

/-- Normalized affine coordinate characterization `x_c ^ 2 + (-ν)⁻¹ * y ^ 2 = 1` of Budden's
central conic locus (`def:budden`) for `ν ≠ 0` when the frame vectors `u = (1 / 2 : ℝ) • (Q' - Q)`
and `v ≠ 0` have equal norm. -/
theorem buddenCentralLocus_iff_affine_coords {Q Q' v : Plane} {ν : ℝ}
    (hν : ν ≠ 0) (hv : v ≠ 0) (huv : ‖(1 / 2 : ℝ) • (Q' - Q)‖ = ‖v‖) (P : Plane) :
    P ∈ buddenCentralLocus Q Q' v ν ↔
      ∃ x_c y : ℝ,
        P = midpoint ℝ Q Q' + x_c • ((1 / 2 : ℝ) • (Q' - Q)) + y • v ∧
        x_c ^ 2 + (-ν)⁻¹ * y ^ 2 = 1 := by
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hnegν : -ν ≠ 0 := neg_ne_zero.mpr hν
  rw [buddenCentralLocus_iff_centered, huv]
  constructor <;> rintro ⟨x_c, y, hP, heq⟩ <;> refine ⟨x_c, y, hP, ?_⟩
  · have h1 : y ^ 2 = ν * (x_c ^ 2 - 1) := mul_right_cancel₀ hv_sq (by linarith)
    rw [h1]; field_simp; ring
  · have h1 : y ^ 2 = ν * (x_c ^ 2 - 1) := by
      have h2 := congrArg (fun t ↦ (-ν) * t) heq
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hnegν, one_mul, mul_one] at h2
      linarith
    rw [h1]

/-- Algebraic derivation of Budden's ellipse equation (`fig:affineequation`,
`hardconicconstructions_basic.tex`, lines 118–122): under the affine rescaling `x = (OQ / a) * η`
and `y = (OR / a) * ξ` of the circle `η ^ 2 + ξ ^ 2 = a ^ 2`, `(x, y)` satisfies
`x ^ 2 / OQ ^ 2 + y ^ 2 / OR ^ 2 = 1` and `y ^ 2 = ν * (OQ - x) * (OQ + x)` with
`ν = OR ^ 2 / OQ ^ 2`. -/
theorem ellipse_affine_budden_derivation {a OQ OR η ξ x y : ℝ}
    (ha : a ≠ 0) (hOQ : OQ ≠ 0) (hOR : OR ≠ 0)
    (hcirc : η ^ 2 + ξ ^ 2 = a ^ 2)
    (hx : x = (OQ / a) * η) (hy : y = (OR / a) * ξ) :
    x ^ 2 / OQ ^ 2 + y ^ 2 / OR ^ 2 = 1 ∧
      y ^ 2 = (OR ^ 2 / OQ ^ 2) * (OQ ^ 2 - x ^ 2) ∧
      y ^ 2 = (OR ^ 2 / OQ ^ 2) * (OQ - x) * (OQ + x) := by
  have h1 : x ^ 2 / OQ ^ 2 + y ^ 2 / OR ^ 2 = 1 := by
    rw [hx, hy]; field_simp; linarith
  have h2 : y ^ 2 = (OR ^ 2 / OQ ^ 2) * (OQ ^ 2 - x ^ 2) := by
    field_simp at h1 ⊢; linarith
  exact ⟨h1, h2, by rw [h2]; ring⟩

private theorem norm_half_sub_of_dist_midpoint {Q Q' : Plane} {a : ℝ}
    (hQ : dist (midpoint ℝ Q Q') Q = a) :
    ‖(1 / 2 : ℝ) • (Q' - Q)‖ = a := by
  have hhalf : (⅟2 : ℝ) = 1 / 2 := by norm_num
  have hOQ : Q - midpoint ℝ Q Q' = -((1 / 2 : ℝ) • (Q' - Q)) := by
    rw [midpoint_eq_smul_add, hhalf]; module
  rw [dist_eq_norm, norm_sub_rev, hOQ, norm_neg] at hQ
  exact hQ

private theorem axis_focus_dist_sq {O u v P : Plane} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : ‖u‖ = a) (hv : ‖v‖ = b) (huv : ⟪u, v⟫ = 0) :
    dist P (O + (c / a) • u) ^ 2 =
      ((⟪P - O, u⟫ / a ^ 2) * a - c) ^ 2 + ((⟪P - O, v⟫ / b ^ 2) * b) ^ 2 := by
  have hu₀ : ‖(1 / a) • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ha), hu,
      one_div_mul_cancel (ne_of_gt ha)]
  have hv₀ : ‖(1 / b) • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hb), hv,
      one_div_mul_cancel (ne_of_gt hb)]
  have hu₀v₀ : ⟪(1 / a) • u, (1 / b) • v⟫ = 0 := by
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, huv, mul_zero]
  have hP := plane_orth_decomp_scaled u v O ha hb hu hv huv P
  have hsub : P - (O + (c / a) • u) =
      (((⟪P - O, u⟫ / a ^ 2) * a - c)) • ((1 / a) • u) +
        ((⟪P - O, v⟫ / b ^ 2) * b) • ((1 / b) • v) := by
    have h1 : (((⟪P - O, u⟫ / a ^ 2) * a - c)) • ((1 / a) • u) =
        (⟪P - O, u⟫ / a ^ 2) • u - (c / a) • u := by
      rw [sub_smul, smul_smul, smul_smul]; congr 1
      · congr 1; field_simp
      · congr 1; field_simp
    have h2 : ((⟪P - O, v⟫ / b ^ 2) * b) • ((1 / b) • v) =
        (⟪P - O, v⟫ / b ^ 2) • v := by
      rw [smul_smul]; congr 1; field_simp
    rw [h1, h2]
    conv_lhs => rw [hP]
    abel
  rw [dist_eq_norm, hsub, plane_orth_norm_sq hu₀ hv₀ hu₀v₀]

/-- Budden's central conic locus along perpendicular principal semi-axes `a > b > 0` with
parameter `ν = -(b / a) ^ 2` coincides with the ellipse having foci
`F₁ = O + (√(a^2 - b^2) / a) • u` and `F₂ = O - (√(a^2 - b^2) / a) • u`. -/
theorem buddenCentralLocus_eq_ellipseFociLocus_of_axes {Q Q' v : Plane} {a b : ℝ}
    (hb : 0 < b) (hba : b < a)
    (hQ : dist (midpoint ℝ Q Q') Q = a) (hv : ‖v‖ = b)
    (huv : ⟪(1 / 2 : ℝ) • (Q' - Q), v⟫ = 0) :
    buddenCentralLocus Q Q' v (-(b / a) ^ 2) =
      ellipseFociLocus
        (midpoint ℝ Q Q' + (Real.sqrt (a ^ 2 - b ^ 2) / a) • ((1 / 2 : ℝ) • (Q' - Q)))
        (midpoint ℝ Q Q' - (Real.sqrt (a ^ 2 - b ^ 2) / a) • ((1 / 2 : ℝ) • (Q' - Q)))
        a := by
  have ha : 0 < a := lt_trans hb hba
  have hu : ‖(1 / 2 : ℝ) • (Q' - Q)‖ = a := norm_half_sub_of_dist_midpoint hQ
  set O := midpoint ℝ Q Q'
  set u := (1 / 2 : ℝ) • (Q' - Q)
  set u₀ := (1 / a) • u
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ha), hu,
      one_div_mul_cancel (ne_of_gt ha)]
  set c := Real.sqrt (a ^ 2 - b ^ 2)
  have hc_sq : c ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hca : c < a := by nlinarith
  have hF₁ : O + (c / a) • u = O + c • u₀ := by
    simp only [u₀, smul_smul]; congr 2; field_simp
  have hF₂ : O - (c / a) • u = O - c • u₀ := by
    simp only [u₀, smul_smul]; congr 2; field_simp
  ext P
  rw [buddenCentralLocus_iff_centered, plane_orth_coords_iff u v O P ha hb hu hv huv,
    mem_ellipseFociLocus_iff, hF₁, hF₂, ellipse_foci_iff_coord hu₀ hc_pos hca, ← hF₁]
  have hinner_u₀ : ⟪P - O, u₀⟫ = (⟪P - O, u⟫ / a ^ 2) * a := by
    simp only [u₀, inner_smul_right]; field_simp
  have hnonneg : 0 ≤ (c / a) * |⟪P - O, u₀⟫ - a ^ 2 / c| :=
    mul_nonneg (le_of_lt (div_pos hc_pos ha)) (abs_nonneg _)
  rw [← sq_eq_sq₀ dist_nonneg hnonneg, axis_focus_dist_sq ha hb hu hv huv, mul_pow (c / a),
    sq_abs, hinner_u₀, hu, hv]
  have hb_sq : b ^ 2 = a ^ 2 - c ^ 2 := by linarith
  set x_c := ⟪P - O, u⟫ / a ^ 2
  set y := ⟪P - O, v⟫ / b ^ 2
  constructor
  · intro heq'
    have hxy : x_c ^ 2 + y ^ 2 = 1 := by field_simp at heq'; linarith
    rw [mul_pow y b, hb_sq]
    field_simp at hxy ⊢
    linear_combination (a ^ 2 - c ^ 2) * hxy
  · intro hdist
    rw [mul_pow y b, hb_sq] at hdist
    field_simp at hdist ⊢
    exact mul_right_cancel₀ (show a ^ 2 - c ^ 2 ≠ 0 by nlinarith) (by linear_combination hdist)

/-- Budden's central conic locus along perpendicular principal semi-axes `a, b > 0` with
parameter `ν = (b / a) ^ 2` coincides with the hyperbola having foci
`F₁ = O + (√(a^2 + b^2) / a) • u` and `F₂ = O - (√(a^2 + b^2) / a) • u`. -/
theorem buddenCentralLocus_eq_hyperbolaFociLocus_of_axes {Q Q' v : Plane} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hQ : dist (midpoint ℝ Q Q') Q = a) (hv : ‖v‖ = b)
    (huv : ⟪(1 / 2 : ℝ) • (Q' - Q), v⟫ = 0) :
    buddenCentralLocus Q Q' v ((b / a) ^ 2) =
      hyperbolaFociLocus
        (midpoint ℝ Q Q' + (Real.sqrt (a ^ 2 + b ^ 2) / a) • ((1 / 2 : ℝ) • (Q' - Q)))
        (midpoint ℝ Q Q' - (Real.sqrt (a ^ 2 + b ^ 2) / a) • ((1 / 2 : ℝ) • (Q' - Q)))
        a := by
  have hu : ‖(1 / 2 : ℝ) • (Q' - Q)‖ = a := norm_half_sub_of_dist_midpoint hQ
  set O := midpoint ℝ Q Q'
  set u := (1 / 2 : ℝ) • (Q' - Q)
  set u₀ := (1 / a) • u
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ha), hu,
      one_div_mul_cancel (ne_of_gt ha)]
  set c := Real.sqrt (a ^ 2 + b ^ 2)
  have hc_sq : c ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hac : a < c := by nlinarith
  have hF₁ : O + (c / a) • u = O + c • u₀ := by
    simp only [u₀, smul_smul]; congr 2; field_simp
  have hF₂ : O - (c / a) • u = O - c • u₀ := by
    simp only [u₀, smul_smul]; congr 2; field_simp
  ext P
  rw [buddenCentralLocus_iff_centered, plane_orth_coords_iff u v O P ha hb hu hv huv,
    mem_hyperbolaFociLocus_iff, hF₁, hF₂, hyperbola_foci_iff_coord hu₀ ha hac, ← hF₁]
  have hinner_u₀ : ⟪P - O, u₀⟫ = (⟪P - O, u⟫ / a ^ 2) * a := by
    simp only [u₀, inner_smul_right]; field_simp
  have hnonneg : 0 ≤ (c / a) * |⟪P - O, u₀⟫ - a ^ 2 / c| :=
    mul_nonneg (le_of_lt (div_pos hc_pos ha)) (abs_nonneg _)
  rw [← sq_eq_sq₀ dist_nonneg hnonneg, axis_focus_dist_sq ha hb hu hv huv, mul_pow (c / a),
    sq_abs, hinner_u₀, hu, hv]
  have hb_sq : b ^ 2 = c ^ 2 - a ^ 2 := by linarith
  set x_c := ⟪P - O, u⟫ / a ^ 2
  set y := ⟪P - O, v⟫ / b ^ 2
  constructor
  · intro heq'
    have hxy : x_c ^ 2 - y ^ 2 = 1 := by field_simp at heq'; linarith
    rw [mul_pow y b, hb_sq]
    field_simp at hxy ⊢
    linear_combination -(c ^ 2 - a ^ 2) * hxy
  · intro hdist
    rw [mul_pow y b, hb_sq] at hdist
    field_simp at hdist ⊢
    exact mul_right_cancel₀ (show -(c ^ 2 - a ^ 2) ≠ 0 by nlinarith)
      (by linear_combination -hdist)

/-- Budden's parabola locus (`def:budden`) with vertex `Q`, unit axis direction `u`, unit tangent
direction `v` perpendicular to `u`, and focal parameter `ν = 4 * p` (`p > 0`) coincides with the
parabola having focus `F = Q + p • u` and directrix `perpLineThrough (lineThrough Q (Q + u))
(Q - p • u)`. -/
theorem buddenParabolaLocus_eq_parabolaFocusLineLocus {Q u v : Plane} {p : ℝ}
    (hp : 0 < p) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    buddenParabolaLocus Q u v (4 * p) =
      parabolaFocusLineLocus (Q + p • u)
        (perpLineThrough (lineThrough Q (Q + u)) (Q - p • u)) := by
  ext P
  rw [mem_buddenParabolaLocus_iff, mem_parabolaFocusLineLocus_iff,
    show Q - p • u = Q + (-p) • u by rw [neg_smul, sub_eq_add_neg],
    infDist_perpLineThrough_eq hu,
    plane_orth_coords_and_iff u v Q P zero_lt_one zero_lt_one hu hv huv]
  simp only [one_pow, div_one, hu, hv]
  have hP_eq : P = Q + ⟪P - Q, u⟫ • u + ⟪P - Q, v⟫ • v := by
    have hd := plane_orth_decomp_scaled u v Q zero_lt_one zero_lt_one hu hv huv P
    simp only [one_pow, div_one] at hd
    exact hd
  have hdist_sq : dist P (Q + p • u) ^ 2 = (⟪P - Q, u⟫ - p) ^ 2 + ⟪P - Q, v⟫ ^ 2 := by
    rw [dist_eq_norm, show P - (Q + p • u) = (⟪P - Q, u⟫ - p) • u + ⟪P - Q, v⟫ • v by
      rw [sub_smul]
      conv_lhs => rw [hP_eq]
      module, plane_orth_norm_sq hu hv huv]
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), hdist_sq, sq_abs]
  set x := ⟪P - Q, u⟫
  set y := ⟪P - Q, v⟫
  constructor
  · rintro ⟨_, hyx⟩
    linarith [show (x - p) ^ 2 + y ^ 2 - (x - -p) ^ 2 = y ^ 2 - 4 * p * x by ring]
  · intro hdist
    have hyx : y ^ 2 = 4 * p * x := by
      linarith [show (x - p) ^ 2 + y ^ 2 - (x - -p) ^ 2 = y ^ 2 - 4 * p * x by ring]
    exact ⟨by nlinarith [sq_nonneg y],
      by linarith [show y ^ 2 * 1 = y ^ 2 by ring, show 4 * p * (x * 1) = 4 * p * x by ring]⟩

/-! ### General Non-Orthogonal Budden Equivalences -/

private theorem det2_ne_zero_of_not_mem_span {u v : Plane} (hu : u ≠ 0) (hv : v ∉ ℝ ∙ u) :
    u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  intro hdet
  apply hv
  rw [Submodule.mem_span_singleton]
  by_cases hu0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := fun hu1 ↦ hu (plane_ext hu0 hu1)
    have hv0 : v 0 = 0 := by
      rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left hu1
    refine ⟨v 1 / u 1, plane_ext ?_ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, hu0, mul_zero, hv0]
    · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hu1]
  · refine ⟨v 0 / u 0, plane_ext ?_ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hu0]
    · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp; linarith

private theorem lineThrough_direction_eq_span_half (Q Q' : Plane) :
    (lineThrough Q Q').direction = ℝ ∙ ((1 / 2 : ℝ) • (Q' - Q)) := by
  rw [lineThrough_def, direction_affineSpan, vectorSpan_pair, vsub_eq_sub]
  refine Submodule.span_singleton_eq_span_singleton.mpr
    ⟨Units.mk0 (-1 / 2 : ℝ) (by norm_num), ?_⟩
  simp only [Units.smul_def, Units.val_mk0]
  module

private theorem plane_skew_coords_iff {u w X : Plane} (hdet : u 0 * w 1 - u 1 * w 0 ≠ 0)
    (Φ : ℝ → ℝ → Prop) :
    (∃ x y : ℝ, X = x • u + y • w ∧ Φ x y) ↔
      Φ ((w 1 * X 0 - w 0 * X 1) / (u 0 * w 1 - u 1 * w 0))
        ((-u 1 * X 0 + u 0 * X 1) / (u 0 * w 1 - u 1 * w 0)) := by
  constructor
  · rintro ⟨x, y, hX, hΦ⟩
    have h0 : X 0 = x * u 0 + y * w 0 := by
      rw [hX]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : X 1 = x * u 1 + y * w 1 := by
      rw [hX]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hx : (w 1 * X 0 - w 0 * X 1) / (u 0 * w 1 - u 1 * w 0) = x := by
      rw [div_eq_iff hdet, h0, h1]; ring
    have hy : (-u 1 * X 0 + u 0 * X 1) / (u 0 * w 1 - u 1 * w 0) = y := by
      rw [div_eq_iff hdet, h0, h1]; ring
    rwa [hx, hy]
  · intro hΦ
    refine ⟨(w 1 * X 0 - w 0 * X 1) / (u 0 * w 1 - u 1 * w 0),
      (-u 1 * X 0 + u 0 * X 1) / (u 0 * w 1 - u 1 * w 0), ?_, hΦ⟩
    refine plane_ext ?_ ?_ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet] <;> ring

private theorem unit_mkPlane_orthonormal {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ‖mkPlane c s‖ = 1 ∧ ‖mkPlane (-s) c‖ = 1 ∧ ⟪mkPlane c s, mkPlane (-s) c⟫ = 0 := by
  have h1 : ‖mkPlane c s‖ ^ 2 = 1 := by
    rw [norm_sq_plane_eq, mkPlane_apply_zero, mkPlane_apply_one]; exact hcs
  have h2 : ‖mkPlane (-s) c‖ ^ 2 = 1 := by
    rw [norm_sq_plane_eq, mkPlane_apply_zero, mkPlane_apply_one]; linarith
  refine ⟨by nlinarith [norm_nonneg (mkPlane c s)],
    by nlinarith [norm_nonneg (mkPlane (-s) c)], ?_⟩
  rw [inner_plane_eq, mkPlane_apply_zero, mkPlane_apply_one, mkPlane_apply_zero, mkPlane_apply_one]
  ring

private theorem inner_orth_comb {e₁ e₂ : Plane}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h : ⟪e₁, e₂⟫ = 0) (x y : ℝ) :
    ⟪x • e₁ + y • e₂, e₁⟫ = x ∧ ⟪x • e₁ + y • e₂, e₂⟫ = y := by
  have h' : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h
  constructor
  · simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, he₁, one_pow, mul_one, h', mul_zero, add_zero]
  · simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, he₂, one_pow, mul_one, h, mul_zero, zero_add]

private theorem quadForm2_diag (A B C : ℝ) :
    ∃ (e₁ e₂ : Plane) (μ₁ μ₂ : ℝ),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      μ₁ + μ₂ = A + C ∧ μ₁ * μ₂ = A * C - B ^ 2 ∧ μ₁ ≤ μ₂ ∧
      ∀ X : Plane,
        A * X 0 ^ 2 + 2 * B * X 0 * X 1 + C * X 1 ^ 2 =
          μ₁ * ⟪X, e₁⟫ ^ 2 + μ₂ * ⟪X, e₂⟫ ^ 2 := by
  set D := Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2)
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = (A - C) ^ 2 + 4 * B ^ 2 := Real.sq_sqrt (by positivity)
  set μ₁ := (A + C - D) / 2
  set μ₂ := (A + C + D) / 2
  have hsum : μ₁ + μ₂ = A + C := by dsimp only [μ₁, μ₂]; ring
  have hprod : μ₁ * μ₂ = A * C - B ^ 2 := by dsimp only [μ₁, μ₂]; nlinarith
  have hle : μ₁ ≤ μ₂ := by dsimp only [μ₁, μ₂]; linarith
  by_cases hD0 : D = 0
  · have hAC : A = C := by nlinarith
    have hB : B = 0 := by nlinarith
    have hmu : μ₁ = A ∧ μ₂ = A := by dsimp only [μ₁, μ₂]; exact ⟨by linarith, by linarith⟩
    rcases unit_mkPlane_orthonormal (c := 1) (s := 0) (by norm_num) with ⟨he₁, he₂, he₁₂⟩
    refine ⟨mkPlane 1 0, mkPlane (-0) 1, μ₁, μ₂, he₁, he₂, he₁₂, hsum, hprod, hle, fun X ↦ ?_⟩
    rw [inner_plane_eq, inner_plane_eq, mkPlane_apply_zero, mkPlane_apply_one,
      mkPlane_apply_zero, mkPlane_apply_one, hmu.1, hmu.2, hAC, hB]
    ring
  · have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
    have hD_ge1 : 0 ≤ D + (C - A) := by nlinarith [sq_nonneg B]
    have hD_ge2 : 0 ≤ D - (C - A) := by nlinarith [sq_nonneg B]
    set c := Real.sqrt ((D + (C - A)) / (2 * D))
    set s₀ := Real.sqrt ((D - (C - A)) / (2 * D))
    set σ : ℝ := if B ≤ 0 then 1 else -1
    set s := σ * s₀
    have hc_sq : c ^ 2 = (D + (C - A)) / (2 * D) :=
      Real.sq_sqrt (div_nonneg hD_ge1 (by positivity))
    have hs₀_sq : s₀ ^ 2 = (D - (C - A)) / (2 * D) :=
      Real.sq_sqrt (div_nonneg hD_ge2 (by positivity))
    have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
    have hs_sq : s ^ 2 = (D - (C - A)) / (2 * D) := by rw [mul_pow, hσ_sq, one_mul, hs₀_sq]
    have hcs_norm : c ^ 2 + s ^ 2 = 1 := by rw [hc_sq, hs_sq]; field_simp; ring
    have hcs₀ : c * s₀ = |B| / D := by
      have hmul : c * s₀ =
          Real.sqrt (((D + (C - A)) / (2 * D)) * ((D - (C - A)) / (2 * D))) :=
        (Real.sqrt_mul (div_nonneg hD_ge1 (by positivity)) _).symm
      have harg : ((D + (C - A)) / (2 * D)) * ((D - (C - A)) / (2 * D)) = (B / D) ^ 2 := by
        field_simp; linear_combination hD_sq
      rw [hmul, harg, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hD_pos]
    have hcs_prod : c * s = -B / D := by
      rw [show c * s = σ * (c * s₀) by dsimp only [s]; ring, hcs₀]
      dsimp only [σ]
      split_ifs with hB
      · rw [one_mul, abs_of_nonpos hB]
      · push Not at hB; rw [abs_of_pos hB]; ring
    have hcoeffA : μ₁ * c ^ 2 + μ₂ * s ^ 2 = A := by
      rw [hc_sq, hs_sq]; dsimp only [μ₁, μ₂]; field_simp; ring
    have hcoeffB : (μ₁ - μ₂) * c * s = B := by
      rw [show μ₁ - μ₂ = -D by dsimp only [μ₁, μ₂]; ring, mul_assoc, hcs_prod]; field_simp
    have hcoeffC : μ₁ * s ^ 2 + μ₂ * c ^ 2 = C := by
      linear_combination hsum - hcoeffA + (μ₁ + μ₂) * hcs_norm
    rcases unit_mkPlane_orthonormal hcs_norm with ⟨he₁, he₂, he₁₂⟩
    refine ⟨mkPlane c s, mkPlane (-s) c, μ₁, μ₂, he₁, he₂, he₁₂, hsum, hprod, hle, fun X ↦ ?_⟩
    rw [inner_plane_eq, inner_plane_eq, mkPlane_apply_zero, mkPlane_apply_one,
      mkPlane_apply_zero, mkPlane_apply_one]
    linear_combination -X 0 ^ 2 * hcoeffA - 2 * X 0 * X 1 * hcoeffB - X 1 ^ 2 * hcoeffC

private theorem orthonormal_proj_perp_sq {O e₁ e₂ P : Plane}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0) :
    ‖(P - O) - ⟪P - O, e₁⟫ • e₁‖ ^ 2 = ⟪P - O, e₂⟫ ^ 2 := by
  have hd := plane_orthonormal_decomp he₁ he₂ he₁₂ (P - O)
  have hsub : (P - O) - ⟪P - O, e₁⟫ • e₁ = ⟪P - O, e₂⟫ • e₂ := by nth_rw 1 [hd]; abel
  rw [hsub, norm_smul, Real.norm_eq_abs, he₂, mul_one, sq_abs]

private theorem orthonormal_ellipse_iff {O e₁ e₂ P : Plane}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    ⟪P - O, e₁⟫ ^ 2 / a ^ 2 + ⟪P - O, e₂⟫ ^ 2 / b ^ 2 = 1 ↔
      P ∈ ellipseFociLocus
        (O + Real.sqrt (a ^ 2 - b ^ 2) • e₁)
        (O - Real.sqrt (a ^ 2 - b ^ 2) • e₁) a := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp only [sub_self, Real.sqrt_zero, zero_smul, add_zero, sub_zero, mem_ellipseFociLocus_iff]
    have hnorm : dist P O ^ 2 = ⟪P - O, e₁⟫ ^ 2 + ⟪P - O, e₂⟫ ^ 2 := by
      rw [dist_eq_norm]
      conv_lhs => rw [plane_orthonormal_decomp he₁ he₂ he₁₂ (P - O)]
      exact plane_orth_norm_sq he₁ he₂ he₁₂ _ _
    constructor
    · intro heq
      have hsq : dist P O ^ 2 = b ^ 2 := by rw [hnorm]; field_simp at heq; linarith
      have hd : dist P O = b := by nlinarith [dist_nonneg (x := P) (y := O)]
      linarith
    · intro hsum
      have hd : dist P O = b := by linarith
      have hsq : ⟪P - O, e₁⟫ ^ 2 + ⟪P - O, e₂⟫ ^ 2 = b ^ 2 := by rw [← hnorm, hd]
      field_simp; linarith
  · set c := Real.sqrt (a ^ 2 - b ^ 2)
    have hc_sq : c ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
    have hca : c < a := by nlinarith
    rw [mem_ellipseFociLocus_iff, ellipse_foci_iff_coord he₁ hc_pos hca]
    have hnn : 0 ≤ (c / a) * |⟪P - O, e₁⟫ - a ^ 2 / c| :=
      mul_nonneg (le_of_lt (div_pos hc_pos ha)) (abs_nonneg _)
    rw [← sq_eq_sq₀ dist_nonneg hnn, foci_shift_norm_sq O e₁ P he₁ c,
      orthonormal_proj_perp_sq he₁ he₂ he₁₂, mul_pow, sq_abs]
    set x := ⟪P - O, e₁⟫
    set y := ⟪P - O, e₂⟫
    have hdiff : (x - c) ^ 2 + y ^ 2 - (c / a) ^ 2 * (x - a ^ 2 / c) ^ 2 =
        b ^ 2 * (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1) := by
      field_simp
      linear_combination (a ^ 2 - x ^ 2) * hc_sq
    constructor
    · intro heq
      have h0 : b ^ 2 * (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1) = 0 := by rw [heq]; ring
      linarith [hdiff]
    · intro heq
      have h0 : b ^ 2 * (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1) = 0 := by linarith [hdiff]
      linarith [(mul_eq_zero.mp h0).resolve_left (ne_of_gt (sq_pos_of_pos hb))]

private theorem orthonormal_hyperbola_iff {O e₁ e₂ P : Plane}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ⟪P - O, e₁⟫ ^ 2 / a ^ 2 - ⟪P - O, e₂⟫ ^ 2 / b ^ 2 = 1 ↔
      P ∈ hyperbolaFociLocus
        (O + Real.sqrt (a ^ 2 + b ^ 2) • e₁)
        (O - Real.sqrt (a ^ 2 + b ^ 2) • e₁) a := by
  set c := Real.sqrt (a ^ 2 + b ^ 2)
  have hc_sq : c ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hac : a < c := by nlinarith
  rw [mem_hyperbolaFociLocus_iff, hyperbola_foci_iff_coord he₁ ha hac]
  have hnn : 0 ≤ (c / a) * |⟪P - O, e₁⟫ - a ^ 2 / c| :=
    mul_nonneg (le_of_lt (div_pos hc_pos ha)) (abs_nonneg _)
  rw [← sq_eq_sq₀ dist_nonneg hnn, foci_shift_norm_sq O e₁ P he₁ c,
    orthonormal_proj_perp_sq he₁ he₂ he₁₂, mul_pow, sq_abs]
  set x := ⟪P - O, e₁⟫
  set y := ⟪P - O, e₂⟫
  have hdiff : (x - c) ^ 2 + y ^ 2 - (c / a) ^ 2 * (x - a ^ 2 / c) ^ 2 =
      -(b ^ 2 * (x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2 - 1)) := by
    field_simp
    linear_combination (a ^ 2 - x ^ 2) * hc_sq
  constructor
  · intro heq
    have h0 : b ^ 2 * (x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2 - 1) = 0 := by rw [heq]; ring
    linarith [hdiff]
  · intro heq
    have h0 : b ^ 2 * (x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2 - 1) = 0 := by linarith [hdiff]
    linarith [(mul_eq_zero.mp h0).resolve_left (ne_of_gt (sq_pos_of_pos hb))]

private theorem orthonormal_parabola_iff {V₀ e_u e_perp P : Plane}
    (heu : ‖e_u‖ = 1) (hep : ‖e_perp‖ = 1) (huv : ⟪e_u, e_perp⟫ = 0) (p : ℝ) :
    ⟪P - V₀, e_perp⟫ ^ 2 = 4 * p * ⟪P - V₀, e_u⟫ ↔
      P ∈ parabolaFocusLineLocus (V₀ + p • e_u)
        (perpLineThrough (lineThrough V₀ (V₀ + e_u)) (V₀ - p • e_u)) := by
  rw [mem_parabolaFocusLineLocus_iff,
    show V₀ - p • e_u = V₀ + (-p) • e_u by rw [neg_smul, sub_eq_add_neg],
    infDist_perpLineThrough_eq heu, ← sq_eq_sq₀ dist_nonneg (abs_nonneg _),
    foci_shift_norm_sq V₀ e_u P heu p, orthonormal_proj_perp_sq heu hep huv, sq_abs]
  constructor <;> intro h <;> linarith

private theorem buddenCentralLocus_iff_quadForm2 {Q Q' v : Plane} {ν : ℝ}
    (hQ : Q ≠ Q') (hv : v ∉ (lineThrough Q Q').direction) (hν : ν ≠ 0) :
    ∃ A B C : ℝ,
      (ν < 0 → 0 < A * C - B ^ 2 ∧ 0 < A + C) ∧
      (0 < ν → A * C - B ^ 2 < 0) ∧
      ∀ P : Plane, P ∈ buddenCentralLocus Q Q' v ν ↔
        A * (P - midpoint ℝ Q Q') 0 ^ 2 +
          2 * B * (P - midpoint ℝ Q Q') 0 * (P - midpoint ℝ Q Q') 1 +
          C * (P - midpoint ℝ Q Q') 1 ^ 2 = 1 := by
  set O := midpoint ℝ Q Q'
  set u := (1 / 2 : ℝ) • (Q' - Q)
  have hu_ne : u ≠ 0 := by
    intro h0
    have h2 := congrArg (fun x : Plane ↦ (2 : ℝ) • x) h0
    rw [smul_smul, smul_zero] at h2; norm_num at h2
    exact hQ (sub_eq_zero.mp h2).symm
  have hv_span : v ∉ ℝ ∙ u := by rwa [← lineThrough_direction_eq_span_half]
  have hv_ne : v ≠ 0 := fun h0 ↦ hv_span (h0 ▸ Submodule.zero_mem _)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have habsν : 0 < |ν| := abs_pos.mpr hν
  set s := Real.sqrt |ν| * ‖u‖ / ‖v‖
  have hs_pos : 0 < s := by positivity
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 * ‖v‖ ^ 2 = |ν| * ‖u‖ ^ 2 := by
    dsimp only [s]; rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt habsν)]; field_simp
  set w := s • v
  have hdet_uw : u 0 * w 1 - u 1 * w 0 ≠ 0 := by
    rw [show u 0 * w 1 - u 1 * w 0 = s * (u 0 * v 1 - u 1 * v 0) by
      dsimp only [w]; simp only [PiLp.smul_apply, smul_eq_mul]; ring]
    exact mul_ne_zero hs_ne (det2_ne_zero_of_not_mem_span hu_ne hv_span)
  set d := u 0 * w 1 - u 1 * w 0
  set α₁ := w 1 / d; set β₁ := -w 0 / d; set α₂ := -u 1 / d; set β₂ := u 0 / d
  set σ : ℝ := if ν < 0 then 1 else -1
  set A := α₁ ^ 2 + σ * α₂ ^ 2
  set B := α₁ * β₁ + σ * α₂ * β₂
  set C := β₁ ^ 2 + σ * β₂ ^ 2
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hν_eq : ν = -σ * |ν| := by
    dsimp only [σ]; split_ifs with hlt
    · rw [abs_of_neg hlt]; ring
    · push Not at hlt; rw [abs_of_pos (lt_of_le_of_ne hlt (Ne.symm hν))]; ring
  have hdet_ab : α₁ * β₂ - α₂ * β₁ = 1 / d := by dsimp only [α₁, β₁, α₂, β₂, d]; field_simp
  have hdisc : A * C - B ^ 2 = σ * (1 / d) ^ 2 := by rw [← hdet_ab]; dsimp only [A, B, C]; ring
  have hd_inv_sq : 0 < (1 / d) ^ 2 := sq_pos_of_ne_zero (one_div_ne_zero hdet_uw)
  refine ⟨A, B, C, ?_, ?_, ?_⟩
  · intro hlt
    have hσ1 : σ = 1 := by dsimp only [σ]; exact ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)
    have hdisc_pos : 0 < A * C - B ^ 2 := by rw [hdisc, hσ1, one_mul]; exact hd_inv_sq
    have hA_nn : 0 ≤ A := by dsimp only [A]; rw [hσ1, one_mul]; positivity
    have hC_nn : 0 ≤ C := by dsimp only [C]; rw [hσ1, one_mul]; positivity
    exact ⟨hdisc_pos, by nlinarith [sq_nonneg B]⟩
  · intro hgt
    have hσm : σ = -1 := by dsimp only [σ]; exact ite_eq_right_iff.mpr (fun h ↦ by linarith)
    rw [hdisc, hσm]; linarith
  · intro P
    rw [buddenCentralLocus_iff_centered]
    have hpos_au : 0 < |ν| * ‖u‖ ^ 2 := mul_pos habsν (sq_pos_of_pos hu_pos)
    have hstep1 :
        (∃ x_c y : ℝ, P = O + x_c • u + y • v ∧ y ^ 2 * ‖v‖ ^ 2 = ν * (x_c ^ 2 - 1) * ‖u‖ ^ 2) ↔
          ∃ x_c y' : ℝ, P - O = x_c • u + y' • w ∧ x_c ^ 2 + σ * y' ^ 2 = 1 := by
      constructor
      · rintro ⟨x_c, y, hP, heq⟩
        refine ⟨x_c, y / s, ?_, ?_⟩
        · have hsmul : (y / s) • w = y • v := by
            dsimp only [w]; rw [smul_smul, div_mul_cancel₀ _ hs_ne]
          rw [hsmul, hP]; abel
        · have hys : (y / s) ^ 2 * (|ν| * ‖u‖ ^ 2) = y ^ 2 * ‖v‖ ^ 2 := by
            rw [← hs_sq, div_pow]; field_simp
          have h1 : ((y / s) ^ 2 + σ * (x_c ^ 2 - 1)) * (|ν| * ‖u‖ ^ 2) = 0 := by
            conv_rhs at heq => rw [hν_eq]
            linarith
          have h2 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt hpos_au)
          linear_combination σ * h2 - (x_c ^ 2 - 1) * hσ_sq
      · rintro ⟨x_c, y', hP, heq⟩
        refine ⟨x_c, y' * s, ?_, ?_⟩
        · have hsmul : (y' * s) • v = y' • w := by dsimp only [w]; rw [mul_smul]
          rw [hsmul, add_assoc, ← hP]; abel
        · have h1 : (y' * s) ^ 2 * ‖v‖ ^ 2 = y' ^ 2 * (|ν| * ‖u‖ ^ 2) := by
            rw [mul_pow, mul_assoc, hs_sq]
          rw [h1]
          conv_rhs => rw [hν_eq]
          linear_combination |ν| * ‖u‖ ^ 2 * (σ * heq - y' ^ 2 * hσ_sq)
    rw [hstep1, plane_skew_coords_iff hdet_uw]
    have hX : ((w 1 * (P - O) 0 - w 0 * (P - O) 1) / d) ^ 2 +
        σ * ((-u 1 * (P - O) 0 + u 0 * (P - O) 1) / d) ^ 2 =
        A * (P - O) 0 ^ 2 + 2 * B * (P - O) 0 * (P - O) 1 + C * (P - O) 1 ^ 2 := by
      dsimp only [A, B, C, α₁, β₁, α₂, β₂]; ring
    rw [hX]

/-- Budden's central conic locus for any non-collinear pair of conjugate directions and negative
parameter `ν < 0` is a classical two-foci ellipse (including the circle case when the two
principal eigenvalues coincide). -/
theorem buddenCentralLocus_is_ellipse {Q Q' v : Plane} {ν : ℝ}
    (hQ : Q ≠ Q') (hv : v ∉ (lineThrough Q Q').direction) (hν : ν < 0) :
    ∃ (F₁ F₂ : Plane) (a : ℝ), dist F₁ F₂ < 2 * a ∧
      buddenCentralLocus Q Q' v ν = ellipseFociLocus F₁ F₂ a := by
  set O := midpoint ℝ Q Q'
  rcases buddenCentralLocus_iff_quadForm2 hQ hv (ne_of_lt hν) with ⟨A, B, C, hneg, _, hmem⟩
  rcases hneg hν with ⟨hdisc_pos, htr_pos⟩
  rcases quadForm2_diag A B C with
    ⟨e₁, e₂, μ₁, μ₂, he₁, he₂, he₁₂, hsum, hprod, hle, hquad⟩
  have hμ₁_pos : 0 < μ₁ := by nlinarith
  have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hμ₁_pos hle
  set a := 1 / Real.sqrt μ₁
  set b := 1 / Real.sqrt μ₂
  have hb_pos : 0 < b := one_div_pos.mpr (Real.sqrt_pos.mpr hμ₂_pos)
  have ha_sq : a ^ 2 = 1 / μ₁ := by
    dsimp only [a]; rw [one_div_pow, Real.sq_sqrt (le_of_lt hμ₁_pos)]
  have hb_sq : b ^ 2 = 1 / μ₂ := by
    dsimp only [b]; rw [one_div_pow, Real.sq_sqrt (le_of_lt hμ₂_pos)]
  have hba : b ≤ a :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hμ₁_pos) (Real.sqrt_le_sqrt hle)
  set c := Real.sqrt (a ^ 2 - b ^ 2)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hca : c < a := by nlinarith
  refine ⟨O + c • e₁, O - c • e₁, a, ?_, ?_⟩
  · have hdist : dist (O + c • e₁) (O - c • e₁) = 2 * c := by
      rw [dist_eq_norm, show (O + c • e₁) - (O - c • e₁) = (2 * c) • e₁ by module,
        norm_smul, Real.norm_eq_abs, he₁, mul_one, abs_of_nonneg (by linarith)]
    linarith
  · ext P
    rw [hmem P, hquad (P - O), ← orthonormal_ellipse_iff he₁ he₂ he₁₂ hb_pos hba, ha_sq, hb_sq]
    simp only [one_div, div_inv_eq_mul, mul_comm]

/-- Budden's central conic locus for any non-collinear pair of conjugate directions and positive
parameter `ν > 0` is a classical two-foci hyperbola. -/
theorem buddenCentralLocus_is_hyperbola {Q Q' v : Plane} {ν : ℝ}
    (hQ : Q ≠ Q') (hv : v ∉ (lineThrough Q Q').direction) (hν : 0 < ν) :
    ∃ (F₁ F₂ : Plane) (a : ℝ), 0 < a ∧ 2 * a < dist F₁ F₂ ∧
      buddenCentralLocus Q Q' v ν = hyperbolaFociLocus F₁ F₂ a := by
  set O := midpoint ℝ Q Q'
  rcases buddenCentralLocus_iff_quadForm2 hQ hv (ne_of_gt hν) with ⟨A, B, C, _, hpos, hmem⟩
  have hdisc_neg : A * C - B ^ 2 < 0 := hpos hν
  rcases quadForm2_diag A B C with
    ⟨e₁, e₂, μ₁, μ₂, he₁, he₂, he₁₂, _, hprod, hle, hquad⟩
  have hμ₁_neg : μ₁ < 0 := by nlinarith
  have hμ₂_pos : 0 < μ₂ := by nlinarith
  have hnegμ₁ : 0 < -μ₁ := neg_pos.mpr hμ₁_neg
  set a := 1 / Real.sqrt μ₂
  set b := 1 / Real.sqrt (-μ₁)
  have ha_pos : 0 < a := one_div_pos.mpr (Real.sqrt_pos.mpr hμ₂_pos)
  have hb_pos : 0 < b := one_div_pos.mpr (Real.sqrt_pos.mpr hnegμ₁)
  have ha_sq : a ^ 2 = 1 / μ₂ := by
    dsimp only [a]; rw [one_div_pow, Real.sq_sqrt (le_of_lt hμ₂_pos)]
  have hb_sq : b ^ 2 = 1 / (-μ₁) := by
    dsimp only [b]; rw [one_div_pow, Real.sq_sqrt (le_of_lt hnegμ₁)]
  set c := Real.sqrt (a ^ 2 + b ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hac : a < c := by nlinarith
  have he₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁₂
  refine ⟨O + c • e₂, O - c • e₂, a, ha_pos, ?_, ?_⟩
  · have hdist : dist (O + c • e₂) (O - c • e₂) = 2 * c := by
      rw [dist_eq_norm, show (O + c • e₂) - (O - c • e₂) = (2 * c) • e₂ by module,
        norm_smul, Real.norm_eq_abs, he₂, mul_one, abs_of_pos (by linarith)]
    linarith
  · ext P
    rw [hmem P, hquad (P - O), ← orthonormal_hyperbola_iff he₂ he₁ he₂₁ ha_pos hb_pos, ha_sq, hb_sq]
    simp only [one_div, div_inv_eq_mul]
    constructor <;> intro h <;> linarith

/-- Budden's parabola locus for any non-collinear pair of axis and tangent directions `u, v` and
positive parameter `ν > 0` is a classical focus-directrix parabola with focus off the directrix. -/
theorem buddenParabolaLocus_is_parabola {Q u v : Plane} {ν : ℝ}
    (hu : u ≠ 0) (hv : v ∉ ℝ ∙ u) (hν : 0 < ν) :
    ∃ (F : Plane) (l : AffineSubspace ℝ Plane), IsLine l ∧ F ∉ l ∧
      buddenParabolaLocus Q u v ν = parabolaFocusLineLocus F l := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu_ne : ‖u‖ ≠ 0 := ne_of_gt hu_pos
  have hv_ne : v ≠ 0 := fun h0 ↦ hv (h0 ▸ Submodule.zero_mem _)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set e_u := (1 / ‖u‖) • u
  have heu : ‖e_u‖ = 1 := by
    dsimp only [e_u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hu_pos), one_div_mul_cancel hu_ne]
  have heu_sq : e_u 0 ^ 2 + e_u 1 ^ 2 = 1 := by rw [← norm_sq_plane_eq, heu, one_pow]
  set e_perp := mkPlane (-e_u 1) (e_u 0)
  have hep : ‖e_perp‖ = 1 := by
    have hsq : ‖e_perp‖ ^ 2 = 1 := by
      rw [norm_sq_plane_eq, mkPlane_apply_zero, mkPlane_apply_one]; linarith
    nlinarith [norm_nonneg e_perp]
  have huv_orth : ⟪e_u, e_perp⟫ = 0 := by
    rw [inner_plane_eq, mkPlane_apply_zero, mkPlane_apply_one]; ring
  set α := ⟪v, e_u⟫; set β := ⟪v, e_perp⟫
  have hv_decomp : v = α • e_u + β • e_perp := plane_orthonormal_decomp heu hep huv_orth v
  have hβ_ne : β ≠ 0 := by
    intro hβ0; apply hv; rw [Submodule.mem_span_singleton]
    refine ⟨α / ‖u‖, ?_⟩
    rw [hv_decomp, hβ0, zero_smul, add_zero]
    dsimp only [e_u]; rw [smul_smul]; congr 1; field_simp
  have hu_eq : u = ‖u‖ • e_u := by
    dsimp only [e_u]; rw [smul_smul, mul_one_div_cancel hu_ne, one_smul]
  set p := ν * β ^ 2 / (4 * ‖v‖ ^ 2)
  have hp_pos : 0 < p := by positivity
  set X₀ := -(ν * α ^ 2) / (4 * ‖v‖ ^ 2)
  set Y₀ := -(ν * α * β) / (2 * ‖v‖ ^ 2)
  set V₀ := Q + X₀ • e_u + Y₀ • e_perp
  set F := V₀ + p • e_u
  set l := perpLineThrough (lineThrough V₀ (V₀ + e_u)) (V₀ - p • e_u)
  have heu_ne : e_u ≠ 0 := norm_ne_zero_iff.mp (by rw [heu]; norm_num)
  have hline : IsLine l :=
    perpLineThrough_isLine (lineThrough_isLine (fun h ↦ heu_ne (by
      have h1 : V₀ + e_u - V₀ = 0 := by rw [← h, sub_self]
      simpa using h1))) _
  have hF_notMem : F ∉ l := by
    intro hmem
    rw [mem_perpLineThrough_iff, lineThrough_direction_eq_span,
      Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
    have hdiff : F -ᵥ (V₀ - p • e_u) = (2 * p) • e_u + (0 : ℝ) • e_perp := by
      dsimp only [F]; rw [vsub_eq_sub, zero_smul, add_zero]; module
    rw [hdiff, (inner_orth_comb heu hep huv_orth (2 * p) 0).1] at hmem
    linarith
  refine ⟨F, l, hline, hF_notMem, ?_⟩
  ext P
  rw [mem_buddenParabolaLocus_iff, ← orthonormal_parabola_iff heu hep huv_orth p]
  set X := ⟪P - Q, e_u⟫; set Y := ⟪P - Q, e_perp⟫
  have hPQ := plane_orthonormal_decomp heu hep huv_orth (P - Q)
  have hcoord :
      (∃ x y : ℝ, 0 ≤ x ∧ P = Q + x • u + y • v ∧ y ^ 2 * ‖v‖ ^ 2 = ν * (x * ‖u‖)) ↔
        (Y / β) ^ 2 * ‖v‖ ^ 2 = ν * (X - (α / β) * Y) := by
    constructor
    · rintro ⟨x, y, _, hP, heq⟩
      have hsub : P - Q = (x * ‖u‖ + y * α) • e_u + (y * β) • e_perp := by
        rw [hP]; nth_rw 1 [hu_eq]; rw [hv_decomp]; module
      have hXY := inner_orth_comb heu hep huv_orth (x * ‖u‖ + y * α) (y * β)
      have hX : X = x * ‖u‖ + y * α := by dsimp only [X]; rw [hsub]; exact hXY.1
      have hY : Y = y * β := by dsimp only [Y]; rw [hsub]; exact hXY.2
      rw [show Y / β = y by rw [hY, mul_div_cancel_right₀ _ hβ_ne],
        show X - (α / β) * Y = x * ‖u‖ by rw [hX, hY]; field_simp; ring]
      exact heq
    · intro heq
      set y := Y / β; set x := (X - (α / β) * Y) / ‖u‖
      have hx_mul : x * ‖u‖ = X - (α / β) * Y := div_mul_cancel₀ _ hu_ne
      have hx_nn : 0 ≤ x :=
        nonneg_of_mul_nonneg_left
          (nonneg_of_mul_nonneg_right (by rw [hx_mul, ← heq]; positivity) hν) hu_pos
      refine ⟨x, y, hx_nn, ?_, by rw [hx_mul]; exact heq⟩
      have hcomb : x • u + y • v = X • e_u + Y • e_perp := by
        nth_rw 1 [hu_eq]; rw [hv_decomp]
        have h1 : x * ‖u‖ + y * α = X := by rw [hx_mul]; dsimp only [y]; field_simp; ring
        have h2 : y * β = Y := div_mul_cancel₀ _ hβ_ne
        calc
          x • (‖u‖ • e_u) + y • (α • e_u + β • e_perp)
              = (x * ‖u‖ + y * α) • e_u + (y * β) • e_perp := by module
          _ = X • e_u + Y • e_perp := by rw [h1, h2]
      calc
        P = Q + (P - Q) := by abel
        _ = Q + (X • e_u + Y • e_perp) := by rw [hPQ]
        _ = Q + (x • u + y • v) := by rw [← hcomb]
        _ = Q + x • u + y • v := by abel
  rw [hcoord]
  have hsubV : P - V₀ = (X - X₀) • e_u + (Y - Y₀) • e_perp := by
    have h1 : P - V₀ = (P - Q) - X₀ • e_u - Y₀ • e_perp := by dsimp only [V₀]; abel
    rw [h1]; nth_rw 1 [hPQ]; module
  have hPV := inner_orth_comb heu hep huv_orth (X - X₀) (Y - Y₀)
  rw [hsubV, hPV.1, hPV.2]
  have halg : (Y - Y₀) ^ 2 - 4 * p * (X - X₀) =
      (β ^ 2 / ‖v‖ ^ 2) * ((Y / β) ^ 2 * ‖v‖ ^ 2 - ν * (X - (α / β) * Y)) := by
    dsimp only [p, X₀, Y₀]; field_simp; ring
  have hfac_pos : 0 < β ^ 2 / ‖v‖ ^ 2 := by positivity
  constructor
  · intro heq
    have h0 : (β ^ 2 / ‖v‖ ^ 2) * ((Y / β) ^ 2 * ‖v‖ ^ 2 - ν * (X - (α / β) * Y)) = 0 := by
      rw [heq]; ring
    linarith [halg]
  · intro heq
    have h0 : (β ^ 2 / ‖v‖ ^ 2) * ((Y / β) ^ 2 * ‖v‖ ^ 2 - ν * (X - (α / β) * Y)) = 0 := by
      linarith [halg]
    linarith [(mul_eq_zero.mp h0).resolve_left (ne_of_gt hfac_pos)]

end

end Papers.arxiv_2310_08919
