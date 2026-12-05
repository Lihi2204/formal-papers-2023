module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyvindur A. Palsson, Edward Yu, "On Optimal
   Point Sets Determining Distinct Triangles", arXiv:2308.13107 (v1),
   https://arxiv.org/abs/2308.13107v1, DOI: https://doi.org/10.37236/12360. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13107.ThreeTrianglesRhombusKite
public import Papers.arxiv_2308_13107.ThreeTrianglesParaTrap

/-!
# Maximum Point Sets with at Most Three Distinct Triangles (`thm.3-triangles`)

Formalization of Theorem 1.1 and the regular-heptagon benchmark from
Section 2 and Section 4 of Palsson and Yu, *On Optimal Point Sets Determining Distinct Triangles*
(`arXiv:2308.13107v1`):

1. **Six-point rigidity (`three_triangles_six_points`)**: every six-point subset of `ℝ²`
   spanning at most `3` congruence classes of triangles is the vertex set of a non-degenerate
   regular hexagon, combining similarity normalization, the case-splitter lemma, and Cases 1–4.
2. **Seven-point impossibility and Theorem 1.1 (`thm_3_triangles`)**: no seven-point planar set
   spans at most `3` distinct triangles (`not_distinctTriangleCount_le_three_of_ncard_seven`),
   every planar set `P` with `P.distinctTriangleCount ≤ 3` satisfies `P.encard ≤ 6`
   (`three_triangles_encard_le_six`), and `P.distinctTriangleCount ≤ 3 ∧ P.encard = 6` holds if
   and only if `P` is a regular hexagon vertex set.
3. **Regular heptagon benchmark (`regular_heptagon_distinctTriangleCount_eq_four`,
   `not_three_triangles_le_seven_witness`)**: the unit regular heptagon has `7` points and spans
   exactly `4` congruence classes of triangles, witnessing sharpness of `thm_3_triangles`.

## Main declarations

* `Papers.arxiv_2308_13107.three_triangles_six_points`
* `Papers.arxiv_2308_13107.not_distinctTriangleCount_le_three_of_ncard_seven`
* `Papers.arxiv_2308_13107.three_triangles_encard_le_six`
* `Papers.arxiv_2308_13107.thm_3_triangles`
* `Papers.arxiv_2308_13107.regular_heptagon_distinctTriangleCount_eq_four`
* `Papers.arxiv_2308_13107.regular_heptagon_distinctTriangleNatCard_eq_four`
* `Papers.arxiv_2308_13107.regular_heptagon_encard_eq_seven`
* `Papers.arxiv_2308_13107.not_three_triangles_le_seven_witness`

## Source correspondence

`DistinctTriangles.tex` (`arXiv:2308.13107v1`):
* Section 1 (`\label{thm.3-triangles}`, lines 127–129) and Section 2 (lines 217–233):
  `three_triangles_six_points`, `not_distinctTriangleCount_le_three_of_ncard_seven`,
  `three_triangles_encard_le_six`, `thm_3_triangles`.
* Section 4 (lines 690–694): `regular_heptagon_distinctTriangleCount_eq_four`,
  `regular_heptagon_distinctTriangleNatCard_eq_four`, `regular_heptagon_encard_eq_seven`,
  `not_three_triangles_le_seven_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_13107

open AffineSubspace
open scoped Congruent InnerProductSpace EuclideanGeometry

/-! ### Section 1: Similarity, Reflection, and Partition Helpers -/

private lemma eq_reflection_line_iff_of_ne {P Q R T : Plane} (hPQ : P ≠ Q) (hRT : R ≠ T) :
    T = EuclideanGeometry.reflection (affineSpan ℝ ({P, Q} : Set Plane)) R ↔
      dist P T = dist P R ∧ dist Q T = dist Q R := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hPT, hQT⟩ ↦ ?_⟩
  · rw [h]
    exact EuclideanGeometry.dist_reflection_eq_of_mem _ (left_mem_affineSpan_pair ℝ P Q) R
  · rw [h]
    exact EuclideanGeometry.dist_reflection_eq_of_mem _ (right_mem_affineSpan_pair ℝ P Q) R
  · have hcong : ![P, Q, R] ≅ ![P, Q, T] :=
      EuclideanGeometry.side_side_side rfl hQT.symm
        (by rw [dist_comm R P, dist_comm T P, hPT])
    obtain ⟨e, he⟩ := hcong.exists_affineIsometryEquiv
    rcases EuclideanGeometry.eq_refl_or_reflection_of_fixes_pair hPQ e (he 0) (he 1) with
      rfl | rfl
    · exact absurd (he 2) hRT
    · exact (he 2).symm

private lemma norm_sq_add_sub_add_eq (P Q R T : Plane) :
    ‖T + R - (P + Q)‖ ^ 2 =
      dist P T ^ 2 + dist Q T ^ 2 + dist P R ^ 2 + dist Q R ^ 2 -
        dist P Q ^ 2 - dist R T ^ 2 := by
  rw [← pt_eta P, ← pt_eta Q, ← pt_eta R, ← pt_eta T]
  simp only [pt_add, pt_sub, norm_pt_sq, dist_pt_sq]; ring

private lemma eq_pointReflection_midpoint_iff (P Q R T : Plane) :
    T = Equiv.pointReflection (midpoint ℝ P Q) R ↔
      dist R T ^ 2 =
        dist P T ^ 2 + dist Q T ^ 2 + dist P R ^ 2 + dist Q R ^ 2 - dist P Q ^ 2 := by
  have hpt : Equiv.pointReflection (midpoint ℝ P Q) R = P + Q - R := by
    rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [hpt, ← sub_eq_zero, show T - (P + Q - R) = T + R - (P + Q) by abel,
    ← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_add_sub_add_eq, sub_eq_zero, eq_comm]

private lemma isDiameter_image_of_sim {g : Plane → Plane} (hb : Function.Bijective g)
    {c : ℝ} (hc : 0 < c) (hdist : ∀ X Y : Plane, dist (g X) (g Y) = c * dist X Y)
    {S : Set Plane} {P Q : Plane} :
    IsDiameter (g '' S) (g P) (g Q) ↔ IsDiameter S P Q := by
  simp only [isDiameter_iff, hb.injective.mem_set_image]
  refine ⟨fun ⟨hP, hQ, hmax⟩ ↦ ⟨hP, hQ, fun X hX Y hY ↦ ?_⟩,
    fun ⟨hP, hQ, hmax⟩ ↦ ⟨hP, hQ, ?_⟩⟩
  · have hle := hmax (g X) ⟨X, hX, rfl⟩ (g Y) ⟨Y, hY, rfl⟩
    rw [hdist, hdist] at hle
    exact le_of_mul_le_mul_left hle hc
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    rw [hdist, hdist]
    exact mul_le_mul_of_nonneg_left (hmax X hX Y hY) hc.le

private lemma noDiameterKite_image_of_sim {g : Plane → Plane} (hb : Function.Bijective g)
    {c : ℝ} (hc : 0 < c) (hdist : ∀ X Y : Plane, dist (g X) (g Y) = c * dist X Y)
    {S : Set Plane} : NoDiameterKite (g '' S) ↔ NoDiameterKite S := by
  simp only [noDiameterKite_iff]
  refine ⟨fun h P hP Q hQ R hR T hT hPQ hPR hPT hQR hQT hRT hdiam heq ↦ ?_,
    fun h P' hP' Q' hQ' R' hR' T' hT' hPQ hPR hPT hQR hQT hRT hdiam heq ↦ ?_⟩
  · refine h (g P) ⟨P, hP, rfl⟩ (g Q) ⟨Q, hQ, rfl⟩ (g R) ⟨R, hR, rfl⟩ (g T) ⟨T, hT, rfl⟩
      (hb.injective.ne hPQ) (hb.injective.ne hPR) (hb.injective.ne hPT)
      (hb.injective.ne hQR) (hb.injective.ne hQT) (hb.injective.ne hRT)
      ((isDiameter_image_of_sim hb hc hdist).mpr hdiam) ?_
    rw [eq_reflection_line_iff_of_ne (hb.injective.ne hPQ) (hb.injective.ne hRT),
      hdist, hdist, hdist, hdist, mul_right_inj' hc.ne', mul_right_inj' hc.ne']
    exact (eq_reflection_line_iff_of_ne hPQ hRT).mp heq
  · rcases hP' with ⟨P, hP, rfl⟩; rcases hQ' with ⟨Q, hQ, rfl⟩
    rcases hR' with ⟨R, hR, rfl⟩; rcases hT' with ⟨T, hT, rfl⟩
    have hPQ' : P ≠ Q := fun e ↦ hPQ (congrArg g e)
    have hRT' : R ≠ T := fun e ↦ hRT (congrArg g e)
    refine h P hP Q hQ R hR T hT hPQ' (fun e ↦ hPR (congrArg g e))
      (fun e ↦ hPT (congrArg g e)) (fun e ↦ hQR (congrArg g e))
      (fun e ↦ hQT (congrArg g e)) hRT'
      ((isDiameter_image_of_sim hb hc hdist).mp hdiam) ?_
    rw [eq_reflection_line_iff_of_ne hPQ' hRT']
    have hd := (eq_reflection_line_iff_of_ne hPQ hRT).mp heq
    rw [hdist, hdist, hdist, hdist, mul_right_inj' hc.ne', mul_right_inj' hc.ne'] at hd
    exact hd

private lemma noDiameterParallelogram_image_of_sim {g : Plane → Plane}
    (hb : Function.Bijective g) {c : ℝ} (hc : 0 < c)
    (hdist : ∀ X Y : Plane, dist (g X) (g Y) = c * dist X Y) {S : Set Plane} :
    NoDiameterParallelogram (g '' S) ↔ NoDiameterParallelogram S := by
  simp only [noDiameterParallelogram_iff]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  refine ⟨fun h P hP Q hQ R hR T hT hPQ hPR hPT hQR hQT hRT hdiam heq ↦ ?_,
    fun h P' hP' Q' hQ' R' hR' T' hT' hPQ hPR hPT hQR hQT hRT hdiam heq ↦ ?_⟩
  · refine h (g P) ⟨P, hP, rfl⟩ (g Q) ⟨Q, hQ, rfl⟩ (g R) ⟨R, hR, rfl⟩ (g T) ⟨T, hT, rfl⟩
      (hb.injective.ne hPQ) (hb.injective.ne hPR) (hb.injective.ne hPT)
      (hb.injective.ne hQR) (hb.injective.ne hQT) (hb.injective.ne hRT)
      ((isDiameter_image_of_sim hb hc hdist).mpr hdiam) ?_
    rw [eq_pointReflection_midpoint_iff]
    have hd := (eq_pointReflection_midpoint_iff P Q R T).mp heq
    rw [hdist, hdist, hdist, hdist, hdist, hdist]
    linear_combination c ^ 2 * hd
  · rcases hP' with ⟨P, hP, rfl⟩; rcases hQ' with ⟨Q, hQ, rfl⟩
    rcases hR' with ⟨R, hR, rfl⟩; rcases hT' with ⟨T, hT, rfl⟩
    refine h P hP Q hQ R hR T hT (fun e ↦ hPQ (congrArg g e))
      (fun e ↦ hPR (congrArg g e)) (fun e ↦ hPT (congrArg g e))
      (fun e ↦ hQR (congrArg g e)) (fun e ↦ hQT (congrArg g e))
      (fun e ↦ hRT (congrArg g e))
      ((isDiameter_image_of_sim hb hc hdist).mp hdiam) ?_
    rw [eq_pointReflection_midpoint_iff]
    have hd := (eq_pointReflection_midpoint_iff (g P) (g Q) (g R) (g T)).mp heq
    rw [hdist, hdist, hdist, hdist, hdist, hdist] at hd
    exact mul_left_cancel₀ hc2 (by linear_combination hd)

private noncomputable def refX (P : Plane) : Plane := pt (P 0) (-P 1)

private noncomputable def refY (P : Plane) : Plane := pt (-P 0) (P 1)

private lemma refX_invol (P : Plane) : refX (refX P) = P :=
  plane_ext (by simp [refX]) (by simp [refX])

private lemma refY_invol (P : Plane) : refY (refY P) = P :=
  plane_ext (by simp [refY]) (by simp [refY])

private lemma refX_bijective : Function.Bijective refX :=
  Function.Involutive.bijective refX_invol

private lemma refY_bijective : Function.Bijective refY :=
  Function.Involutive.bijective refY_invol

private lemma isometry_refX : Isometry refX := by
  refine Isometry.of_dist_eq fun P Q ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← pt_eta P, ← pt_eta Q]
  simp only [refX, pt_apply_zero, pt_apply_one, dist_pt_sq]; ring

private lemma isometry_refY : Isometry refY := by
  refine Isometry.of_dist_eq fun P Q ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← pt_eta P, ← pt_eta Q]
  simp only [refY, pt_apply_zero, pt_apply_one, dist_pt_sq]; ring

private lemma angle_neg_fin_mod {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    ∃ m : ℤ, 2 * Real.pi * ((-k : Fin n) : ℕ) / n =
      -(2 * Real.pi * (k : ℕ) / n) + m * (2 * Real.pi) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hk : k = 0
  · subst hk; exact ⟨0, by simp⟩
  · have hval : ((-k : Fin n) : ℕ) = n - (k : ℕ) := by
      rw [Fin.val_neg, ite_eq_right_iff]; exact fun h ↦ absurd h hk
    refine ⟨1, ?_⟩
    rw [hval, Nat.cast_sub k.isLt.le]; field_simp [hn0]; ring

private lemma isRegularPolygonVertexSet_refX_iff {n : ℕ} (hn : 3 ≤ n) (S : Set Plane) :
    EuclideanGeometry.IsRegularPolygonVertexSet n (refX '' S) ↔
      EuclideanGeometry.IsRegularPolygonVertexSet n S := by
  have hfwd : ∀ T : Set Plane, EuclideanGeometry.IsRegularPolygonVertexSet n T →
      EuclideanGeometry.IsRegularPolygonVertexSet n (refX '' T) := by
    intro T hT
    obtain ⟨c, r, θ₀, hr, rfl⟩ :=
      (EuclideanGeometry.isRegularPolygonVertexSet_iff_exists_regular hn).mp hT
    refine (EuclideanGeometry.isRegularPolygonVertexSet_iff_exists_regular hn).mpr
      ⟨refX c, r, -θ₀, hr, ?_⟩
    have hvert : ∀ k : Fin n,
        Polygon.regular n (refX c) r (-θ₀) (-k) = refX (Polygon.regular n c r θ₀ k) := by
      intro k
      obtain ⟨m, hm⟩ := angle_neg_fin_mod hn k
      have hang : -θ₀ + 2 * Real.pi * ((-k : Fin n) : ℕ) / n =
          -(θ₀ + 2 * Real.pi * (k : ℕ) / n) + m * (2 * Real.pi) := by
        linarith [hm]
      refine plane_ext ?_ ?_
      · simp only [Polygon.regular_apply, refX, pt_apply_zero, ↓reduceIte, hang,
          Real.cos_add_int_mul_two_pi, Real.cos_neg]
      · simp only [Polygon.regular_apply, refX, pt_apply_one, one_ne_zero, ↓reduceIte, hang,
          Real.sin_add_int_mul_two_pi, Real.sin_neg]
        ring
    ext x
    simp only [Polygon.mem_vertexSet_iff, Set.mem_image]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨Polygon.regular n c r θ₀ (-k), ⟨-k, rfl⟩, ?_⟩, ?_⟩
    · have := hvert (-k); rw [neg_neg] at this; exact this.symm.trans hk
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨-k, hvert k⟩
  refine ⟨fun h ↦ ?_, hfwd S⟩
  have h2 := hfwd (refX '' S) h
  rwa [show refX '' (refX '' S) = S from by
    ext x; simp [refX_invol]] at h2

private lemma isRegularPolygonVertexSet_refY_iff {n : ℕ} (hn : 3 ≤ n) (S : Set Plane) :
    EuclideanGeometry.IsRegularPolygonVertexSet n (refY '' S) ↔
      EuclideanGeometry.IsRegularPolygonVertexSet n S := by
  have hfwd : ∀ T : Set Plane, EuclideanGeometry.IsRegularPolygonVertexSet n T →
      EuclideanGeometry.IsRegularPolygonVertexSet n (refY '' T) := by
    intro T hT
    obtain ⟨c, r, θ₀, hr, rfl⟩ :=
      (EuclideanGeometry.isRegularPolygonVertexSet_iff_exists_regular hn).mp hT
    refine (EuclideanGeometry.isRegularPolygonVertexSet_iff_exists_regular hn).mpr
      ⟨refY c, r, Real.pi - θ₀, hr, ?_⟩
    have hvert : ∀ k : Fin n,
        Polygon.regular n (refY c) r (Real.pi - θ₀) (-k) =
          refY (Polygon.regular n c r θ₀ k) := by
      intro k
      obtain ⟨m, hm⟩ := angle_neg_fin_mod hn k
      have hang : (Real.pi - θ₀) + 2 * Real.pi * ((-k : Fin n) : ℕ) / n =
          (Real.pi - (θ₀ + 2 * Real.pi * (k : ℕ) / n)) + m * (2 * Real.pi) := by
        linarith [hm]
      refine plane_ext ?_ ?_
      · simp only [Polygon.regular_apply, refY, pt_apply_zero, ↓reduceIte, hang,
          Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
        ring
      · simp only [Polygon.regular_apply, refY, pt_apply_one, one_ne_zero, ↓reduceIte, hang,
          Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
    ext x
    simp only [Polygon.mem_vertexSet_iff, Set.mem_image]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨Polygon.regular n c r θ₀ (-k), ⟨-k, rfl⟩, ?_⟩, ?_⟩
    · have := hvert (-k); rw [neg_neg] at this; exact this.symm.trans hk
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨-k, hvert k⟩
  refine ⟨fun h ↦ ?_, hfwd S⟩
  have h2 := hfwd (refY '' S) h
  rwa [show refY '' (refY '' S) = S from by
    ext x; simp [refY_invol]] at h2

private lemma exists_pair_of_four_mem_ncard_six {Q : Set Plane} (hcard : Q.ncard = 6)
    {P₁ P₂ P₃ P₄ : Plane} (h₁ : P₁ ∈ Q) (h₂ : P₂ ∈ Q) (h₃ : P₃ ∈ Q) (h₄ : P₄ ∈ Q)
    (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h14 : P₁ ≠ P₄)
    (h23 : P₂ ≠ P₃) (h24 : P₂ ≠ P₄) (h34 : P₃ ≠ P₄) :
    ∃ E F : Plane, Q = {P₁, P₂, P₃, P₄, E, F} := by
  classical
  have hfin : Q.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let s₀ : Finset Plane := hfin.toFinset
  let s₁ := s₀.erase P₁
  let s₂ := s₁.erase P₂
  let s₃ := s₂.erase P₃
  let s₄ := s₃.erase P₄
  have hc0 : s₀.card = 6 := by rw [← Set.ncard_eq_toFinset_card Q hfin, hcard]
  have hm1 : P₁ ∈ s₀ := hfin.mem_toFinset.mpr h₁
  have hm2 : P₂ ∈ s₁ := Finset.mem_erase.mpr ⟨h12.symm, hfin.mem_toFinset.mpr h₂⟩
  have hm3 : P₃ ∈ s₂ := Finset.mem_erase.mpr
    ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, hfin.mem_toFinset.mpr h₃⟩⟩
  have hm4 : P₄ ∈ s₃ := Finset.mem_erase.mpr
    ⟨h34.symm, Finset.mem_erase.mpr
      ⟨h24.symm, Finset.mem_erase.mpr ⟨h14.symm, hfin.mem_toFinset.mpr h₄⟩⟩⟩
  have hc4 : s₄.card = 2 := by
    rw [Finset.card_erase_of_mem hm4, Finset.card_erase_of_mem hm3,
      Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, hc0]
  obtain ⟨E, F, -, hEF⟩ := Finset.card_eq_two.mp hc4
  refine ⟨E, F, Set.ext fun X ↦ ?_⟩
  have hmem4 : X = E ∨ X = F ↔ X ∈ Q ∧ X ≠ P₁ ∧ X ≠ P₂ ∧ X ≠ P₃ ∧ X ≠ P₄ := by
    have h1 : X ∈ s₄ ↔ X ∈ Q ∧ X ≠ P₁ ∧ X ≠ P₂ ∧ X ≠ P₃ ∧ X ≠ P₄ := by
      simp only [s₄, s₃, s₂, s₁, s₀, Finset.mem_erase, hfin.mem_toFinset]; tauto
    have h2 : X ∈ s₄ ↔ X = E ∨ X = F := by rw [hEF]; simp
    exact h2.symm.trans h1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hX
    by_cases hX1 : X = P₁; · exact Or.inl hX1
    by_cases hX2 : X = P₂; · exact Or.inr (Or.inl hX2)
    by_cases hX3 : X = P₃; · exact Or.inr (Or.inr (Or.inl hX3))
    by_cases hX4 : X = P₄; · exact Or.inr (Or.inr (Or.inr (Or.inl hX4)))
    rcases hmem4.mpr ⟨hX, hX1, hX2, hX3, hX4⟩ with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact (hmem4.mp (Or.inl rfl)).1
    · exact (hmem4.mp (Or.inr rfl)).1

/-! ### Section 2: Six-Point Rigidity (`three_triangles_six_points`) -/

private lemma three_triangles_six_points_kite {Q : Set Plane} (hcard : Q.ncard = 6)
    (hcount : Q.distinctTriangleCount ≤ 3) {P' Q' R' T' : Plane}
    (hP' : P' ∈ Q) (hQ' : Q' ∈ Q) (hR' : R' ∈ Q) (hT' : T' ∈ Q)
    (hP'Q' : P' ≠ Q') (hP'R' : P' ≠ R') (hP'T' : P' ≠ T')
    (hQ'R' : Q' ≠ R') (hQ'T' : Q' ≠ T') (hR'T' : R' ≠ T')
    (hdiam : IsDiameter Q P' Q')
    (hkite : T' = EuclideanGeometry.reflection (affineSpan ℝ ({P', Q'} : Set Plane)) R') :
    EuclideanGeometry.IsRegularPolygonVertexSet 6 Q := by
  obtain ⟨E', F', hQ_eq⟩ := exists_pair_of_four_mem_ncard_six hcard hP' hQ' hR' hT'
    hP'Q' hP'R' hP'T' hQ'R' hQ'T' hR'T'
  obtain ⟨g, hg_bij, ⟨c, hc, hg_dist⟩, hgP, hgQ, -, -, hgdiam, -, hg_count, hg_reg, -, -⟩ :=
    exists_similarity_map_diameter_endpoints hP' hQ' hP'Q'
  rw [← (hg_reg 6)]
  have hg_diam : IsDiameter (g '' Q) (pt (-1) 0) (pt 1 0) := by
    simpa [hgP, hgQ] using (hgdiam hdiam).1
  have hg_card : (g '' Q).ncard = 6 := by
    rw [Set.ncard_image_of_injective _ hg_bij.injective, hcard]
  have hg_count' : (g '' Q).distinctTriangleCount ≤ 3 := hg_count ▸ hcount
  have hg_kite : g T' = EuclideanGeometry.reflection
      (affineSpan ℝ ({pt (-1) 0, pt 1 0} : Set Plane)) (g R') := by
    rw [← hgP, ← hgQ,
      eq_reflection_line_iff_of_ne (hg_bij.injective.ne hP'Q') (hg_bij.injective.ne hR'T'),
      hg_dist, hg_dist, hg_dist, hg_dist, mul_right_inj' hc.ne', mul_right_inj' hc.ne']
    exact (eq_reflection_line_iff_of_ne hP'Q' hR'T').mp hkite
  rw [← pt_eta (g R'), reflection_affineSpan_neg_one_one_pt] at hg_kite
  have hy_ne : (g R') 1 ≠ 0 := fun hy0 ↦ by
    have hRT' : g T' = g R' := plane_ext (by simp [hg_kite]) (by simp [hg_kite, hy0])
    exact hR'T' (hg_bij.injective hRT'.symm)
  have h_pos : ∀ (x₀ y₀ : ℝ) (E F : Plane), 0 < y₀ →
      ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt x₀ (-y₀), E, F} : Set Plane).ncard = 6 →
      IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt x₀ (-y₀), E, F} : Set Plane)
        (pt (-1) 0) (pt 1 0) →
      ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt x₀ (-y₀), E, F} : Set Plane).distinctTriangleCount ≤ 3 →
      EuclideanGeometry.IsRegularPolygonVertexSet 6
        ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt x₀ (-y₀), E, F} : Set Plane) := by
    intro x₀ y₀ E F hy₀ hc_S hd_S hcnt_S
    rcases lt_trichotomy x₀ 0 with hx_neg | rfl | hx_pos
    · exact three_triangles_case2_kite hx_neg hy₀ hc_S hd_S hcnt_S
    · have hdCD := (isDiameter_iff.mp hd_S).2.2 (pt 0 y₀) (by simp) (pt 0 (-y₀)) (by simp)
      have hy_sq : (2 * y₀) ^ 2 ≤ 2 ^ 2 := by
        have h2 : dist (pt (-1) 0) (pt 1 0) = 2 := by
          refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
          rw [dist_pt_sq]; norm_num
        have hsq := pow_le_pow_left₀ dist_nonneg (h2 ▸ hdCD) 2
        rw [dist_pt_sq] at hsq; linarith
      have hy₁ : y₀ ≤ 1 := by nlinarith
      exact False.elim (three_triangles_case1_rhombus hy₀ hy₁ hc_S hd_S hcnt_S)
    · have himgY : refY '' ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt x₀ (-y₀), E, F} : Set Plane) =
          {pt (-1) 0, pt 1 0, pt (-x₀) y₀, pt (-x₀) (-y₀), refY E, refY F} := by
        simp only [Set.image_insert_eq, Set.image_singleton, refY, pt_apply_zero, pt_apply_one]
        ext P; simp; tauto
      have hcY :
          ({pt (-1) 0, pt 1 0, pt (-x₀) y₀, pt (-x₀) (-y₀), refY E, refY F} :
            Set Plane).ncard = 6 := by
        rw [← himgY, Set.ncard_image_of_injective _ refY_bijective.injective]; exact hc_S
      have hdY : IsDiameter
          ({pt (-1) 0, pt 1 0, pt (-x₀) y₀, pt (-x₀) (-y₀), refY E, refY F} : Set Plane)
          (pt (-1) 0) (pt 1 0) := by
        have h := (isDiameter_image_of_sim refY_bijective one_pos
          (fun X Y ↦ by rw [one_mul, isometry_refY.dist_eq])).mpr hd_S
        rw [himgY, show refY (pt (-1) 0) = pt 1 0 by simp [refY],
          show refY (pt 1 0) = pt (-1) 0 by simp [refY]] at h
        exact h.symm
      have hcntY :
          ({pt (-1) 0, pt 1 0, pt (-x₀) y₀, pt (-x₀) (-y₀), refY E, refY F} :
            Set Plane).distinctTriangleCount ≤ 3 := by
        rw [← himgY, isometry_refY.distinctTriangleCount_image]; exact hcnt_S
      rw [← isRegularPolygonVertexSet_refY_iff (by decide : 3 ≤ 6), himgY]
      exact three_triangles_case2_kite (neg_lt_zero.mpr hx_pos) hy₀ hcY hdY hcntY
  have hg_set : g '' Q =
      {pt (-1) 0, pt 1 0, pt ((g R') 0) ((g R') 1), pt ((g R') 0) (-((g R') 1)),
        g E', g F'} := by
    rw [hQ_eq]; simp only [Set.image_insert_eq, Set.image_singleton, hgP, hgQ, hg_kite, pt_eta]
  rw [hg_set] at hg_card hg_diam hg_count' ⊢
  rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
  · have himgX : refX '' ({pt (-1) 0, pt 1 0, pt ((g R') 0) ((g R') 1),
        pt ((g R') 0) (-((g R') 1)), g E', g F'} : Set Plane) =
        {pt (-1) 0, pt 1 0, pt ((g R') 0) (-((g R') 1)), pt ((g R') 0) (-(-((g R') 1))),
          refX (g E'), refX (g F')} := by
      simp only [Set.image_insert_eq, Set.image_singleton, refX, pt_apply_zero, pt_apply_one,
        neg_zero]
    have hcX :
        ({pt (-1) 0, pt 1 0, pt ((g R') 0) (-((g R') 1)), pt ((g R') 0) (-(-((g R') 1))),
          refX (g E'), refX (g F')} : Set Plane).ncard = 6 := by
      rw [← himgX, Set.ncard_image_of_injective _ refX_bijective.injective]; exact hg_card
    have hdX : IsDiameter
        ({pt (-1) 0, pt 1 0, pt ((g R') 0) (-((g R') 1)), pt ((g R') 0) (-(-((g R') 1))),
          refX (g E'), refX (g F')} : Set Plane) (pt (-1) 0) (pt 1 0) := by
      have h := (isDiameter_image_of_sim refX_bijective one_pos
        (fun X Y ↦ by rw [one_mul, isometry_refX.dist_eq])).mpr hg_diam
      rwa [himgX, show refX (pt (-1) 0) = pt (-1) 0 by simp [refX],
        show refX (pt 1 0) = pt 1 0 by simp [refX]] at h
    have hcntX :
        ({pt (-1) 0, pt 1 0, pt ((g R') 0) (-((g R') 1)), pt ((g R') 0) (-(-((g R') 1))),
          refX (g E'), refX (g F')} : Set Plane).distinctTriangleCount ≤ 3 := by
      rw [← himgX, isometry_refX.distinctTriangleCount_image]; exact hg_count'
    rw [← isRegularPolygonVertexSet_refX_iff (by decide : 3 ≤ 6), himgX]
    exact h_pos ((g R') 0) (-((g R') 1)) (refX (g E')) (refX (g F'))
      (neg_pos.mpr hy_neg) hcX hdX hcntX
  · exact h_pos ((g R') 0) ((g R') 1) (g E') (g F') hy_pos hg_card hg_diam hg_count'

private lemma three_triangles_six_points_para {Q : Set Plane} (hcard : Q.ncard = 6)
    (hcount : Q.distinctTriangleCount ≤ 3) (hnokite : NoDiameterKite Q)
    {P' Q' R' T' : Plane} (hP' : P' ∈ Q) (hQ' : Q' ∈ Q) (hR' : R' ∈ Q) (hT' : T' ∈ Q)
    (hP'Q' : P' ≠ Q') (hP'R' : P' ≠ R') (hP'T' : P' ≠ T')
    (hQ'R' : Q' ≠ R') (hQ'T' : Q' ≠ T') (hR'T' : R' ≠ T')
    (hdiam : IsDiameter Q P' Q')
    (hpara : T' = Equiv.pointReflection (midpoint ℝ P' Q') R') : False := by
  obtain ⟨E', F', hQ_eq⟩ := exists_pair_of_four_mem_ncard_six hcard hP' hQ' hR' hT'
    hP'Q' hP'R' hP'T' hQ'R' hQ'T' hR'T'
  obtain ⟨g, hg_bij, ⟨c, hc, hg_dist⟩, hgP, hgQ, -, -, hgdiam, -, hg_count, -, -, -⟩ :=
    exists_similarity_map_diameter_endpoints hP' hQ' hP'Q'
  have hg_diam : IsDiameter (g '' Q) (pt (-1) 0) (pt 1 0) := by
    simpa [hgP, hgQ] using (hgdiam hdiam).1
  have hg_card : (g '' Q).ncard = 6 := by
    rw [Set.ncard_image_of_injective _ hg_bij.injective, hcard]
  have hg_count' : (g '' Q).distinctTriangleCount ≤ 3 := hg_count ▸ hcount
  have hg_nokite : NoDiameterKite (g '' Q) :=
    (noDiameterKite_image_of_sim hg_bij hc hg_dist).mpr hnokite
  have hg_para : g T' = pt (-((g R') 0)) (-((g R') 1)) := by
    have hpt := (eq_pointReflection_midpoint_iff (g P') (g Q') (g R') (g T')).mpr (by
      have hd := (eq_pointReflection_midpoint_iff P' Q' R' T').mp hpara
      rw [hg_dist, hg_dist, hg_dist, hg_dist, hg_dist, hg_dist]
      linear_combination c ^ 2 * hd)
    rw [hgP, hgQ, ← pt_eta (g R'), pointReflection_midpoint_neg_one_one_pt] at hpt
    exact hpt
  have hg_set : g '' Q =
      {pt (-1) 0, pt 1 0, pt ((g R') 0) ((g R') 1), pt (-((g R') 0)) (-((g R') 1)),
        g E', g F'} := by
    rw [hQ_eq]; simp only [Set.image_insert_eq, Set.image_singleton, hgP, hgQ, hg_para, pt_eta]
  rw [hg_set] at hg_card hg_diam hg_count' hg_nokite
  by_cases hy0 : (g R') 1 = 0
  · rw [hy0, neg_zero] at hg_card hg_diam hg_count'
    have hx_ne : (g R') 0 ≠ 0 := fun hx0 ↦ hR'T' <| hg_bij.injective <| by
      rw [← pt_eta (g R'), hg_para, hx0, hy0, neg_zero]
    have hx_ne_m1 : (g R') 0 ≠ -1 := fun hx ↦ hP'R' <| hg_bij.injective <| by
      rw [hgP, ← pt_eta (g R'), hx, hy0]
    have hx_ne_1 : (g R') 0 ≠ 1 := fun hx ↦ hQ'R' <| hg_bij.injective <| by
      rw [hgQ, ← pt_eta (g R'), hx, hy0]
    have h2 : dist (pt (-1) 0) (pt 1 0) = 2 := by
      refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
      rw [dist_pt_sq]; norm_num
    have hdA := (isDiameter_iff.mp hg_diam).2.2 (pt (-1) 0) (by simp)
      (pt ((g R') 0) 0) (by simp)
    have hdB := (isDiameter_iff.mp hg_diam).2.2 (pt 1 0) (by simp)
      (pt ((g R') 0) 0) (by simp)
    have hsqA := pow_le_pow_left₀ dist_nonneg (h2 ▸ hdA) 2
    have hsqB := pow_le_pow_left₀ dist_nonneg (h2 ▸ hdB) 2
    rw [dist_pt_sq] at hsqA hsqB
    have hx_gt : -1 < (g R') 0 := lt_of_le_of_ne (by nlinarith) hx_ne_m1.symm
    have hx_lt : (g R') 0 < 1 := lt_of_le_of_ne (by nlinarith) hx_ne_1
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · have hswap :
          ({pt (-1) 0, pt 1 0, pt (-((g R') 0)) 0, pt (-(-((g R') 0))) 0, g E', g F'} :
            Set Plane) =
          {pt (-1) 0, pt 1 0, pt ((g R') 0) 0, pt (-((g R') 0)) 0, g E', g F'} := by
        ext P; simp; tauto
      rw [← hswap] at hg_card hg_count'
      have h4 := three_triangles_collinear_abcd_impossible (neg_pos.mpr hx_neg)
        (by linarith [hx_gt]) hg_card
      exact absurd (h4.trans hg_count') (by norm_num)
    · have h4 := three_triangles_collinear_abcd_impossible hx_pos hx_lt hg_card
      exact absurd (h4.trans hg_count') (by norm_num)
  · have h_y_pos : ∀ (x₀ y₀ : ℝ) (E F : Plane), 0 < y₀ →
        ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt (-x₀) (-y₀), E, F} : Set Plane).ncard = 6 →
        IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt (-x₀) (-y₀), E, F} : Set Plane)
          (pt (-1) 0) (pt 1 0) →
        ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt (-x₀) (-y₀), E, F} :
          Set Plane).distinctTriangleCount ≤ 3 →
        NoDiameterKite ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt (-x₀) (-y₀), E, F} : Set Plane) →
        False := by
      intro x₀ y₀ E F hy₀ hc_S hd_S hcnt_S hnk_S
      by_cases hx0 : x₀ = 0
      · subst hx0; rw [neg_zero] at hc_S hd_S hcnt_S
        have hdCD := (isDiameter_iff.mp hd_S).2.2 (pt 0 y₀) (by simp) (pt 0 (-y₀)) (by simp)
        have h2 : dist (pt (-1) 0) (pt 1 0) = 2 := by
          refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
          rw [dist_pt_sq]; norm_num
        have hsq := pow_le_pow_left₀ dist_nonneg (h2 ▸ hdCD) 2
        rw [dist_pt_sq] at hsq
        exact three_triangles_case1_rhombus hy₀ (by nlinarith) hc_S hd_S hcnt_S
      · exact three_triangles_case3_parallelogram hx0 hy₀ hc_S hd_S hcnt_S hnk_S
    rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
    · have hswap :
          ({pt (-1) 0, pt 1 0, pt (-((g R') 0)) (-((g R') 1)),
              pt (-(-((g R') 0))) (-(-((g R') 1))), g E', g F'} : Set Plane) =
            {pt (-1) 0, pt 1 0, pt ((g R') 0) ((g R') 1),
              pt (-((g R') 0)) (-((g R') 1)), g E', g F'} := by
        ext P; simp; tauto
      rw [← hswap] at hg_card hg_diam hg_count' hg_nokite
      exact h_y_pos (-((g R') 0)) (-((g R') 1)) (g E') (g F') (neg_pos.mpr hy_neg)
        hg_card hg_diam hg_count' hg_nokite
    · exact h_y_pos ((g R') 0) ((g R') 1) (g E') (g F') hy_pos
        hg_card hg_diam hg_count' hg_nokite

private lemma three_triangles_six_points_normalized {Q : Set Plane} (hcard : Q.ncard = 6)
    (hdiam : IsDiameter Q (pt (-1) 0) (pt 1 0)) (hcount : Q.distinctTriangleCount ≤ 3) :
    EuclideanGeometry.IsRegularPolygonVertexSet 6 Q := by
  classical
  by_cases hnokite : NoDiameterKite Q
  · by_cases hnopara : NoDiameterParallelogram Q
    · exfalso
      set A : Plane := pt (-1) 0
      set B : Plane := pt 1 0
      have hAB : A ≠ B := fun h ↦ by rw [pt_ext_iff] at h; norm_num at h
      have hA : A ∈ Q := (isDiameter_iff.mp hdiam).1
      have hB : B ∈ Q := (isDiameter_iff.mp hdiam).2.1
      have hfin : Q.Finite := Set.finite_of_ncard_ne_zero (by omega)
      let Rset : Finset Plane := (hfin.toFinset.erase A).erase B
      have hRcard : Rset.card = 4 := by
        have hc0 : hfin.toFinset.card = 6 := by rw [← Set.ncard_eq_toFinset_card Q hfin, hcard]
        have hB1 : B ∈ hfin.toFinset.erase A :=
          Finset.mem_erase.mpr ⟨hAB.symm, hfin.mem_toFinset.mpr hB⟩
        rw [Finset.card_erase_of_mem hB1,
          Finset.card_erase_of_mem (hfin.mem_toFinset.mpr hA), hc0]
      have hmemQ : ∀ x : Rset, x.1 ∈ Q := fun x ↦
        hfin.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.2))
      have hneA : ∀ x : Rset, x.1 ≠ A := fun x ↦
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase x.2)
      have hneB : ∀ x : Rset, x.1 ≠ B := fun x ↦ Finset.ne_of_mem_erase x.2
      let φ : Rset → Quotient (Set.distinctTriangleSetoid Q) := fun x ↦
        Quotient.mk'' (Set.PointTriple.ofTriple hA hB (hmemQ x) hAB (hneB x).symm (hneA x))
      have _ := hfin.finite_quotient_distinctTriangleSetoid
      let _ : Fintype (Quotient (Set.distinctTriangleSetoid Q)) := Fintype.ofFinite _
      have hlt : Fintype.card (Quotient (Set.distinctTriangleSetoid Q)) < Fintype.card Rset := by
        rw [Fintype.card_coe, hRcard, ← Nat.card_eq_fintype_card,
          ← Set.distinctTriangleNatCard_def]
        have hle := hcount
        rw [Set.distinctTriangleCount_eq_natCast_of_finite hfin] at hle
        exact Nat.lt_succ_of_le (Nat.cast_le.mp hle)
      obtain ⟨c₁, c₂, hc₁₂, hqeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hlt
      set C : Plane := c₁.1
      set D : Plane := c₂.1
      have hCD : C ≠ D := fun h ↦ hc₁₂ (Subtype.ext h)
      have hcong : ({A, B, C} : Set Plane).AreCongruent {A, B, D} := by
        have hrel := (Set.distinctTriangleSetoid_rel _ _).mp (Quotient.exact hqeq)
        simpa only [Set.PointTriple.val_ofTriple] using hrel
      rcases case_splitter_quad_shapes hAB hCD hcong with h1 | h2 | h3
      · exact (noDiameterKite_iff.mp hnokite) A hA B hB C (hmemQ c₁) D (hmemQ c₂)
          hAB (hneA c₁).symm (hneA c₂).symm (hneB c₁).symm (hneB c₂).symm hCD hdiam h1.1
      · exact (noDiameterParallelogram_iff.mp hnopara) A hA B hB C (hmemQ c₁) D (hmemQ c₂)
          hAB (hneA c₁).symm (hneA c₂).symm (hneB c₁).symm (hneB c₂).symm hCD hdiam h2.1
      · obtain ⟨hD_eq, hdist_ne, -⟩ := h3
        rw [← pt_eta C, reflection_perpBisector_neg_one_one_pt] at hD_eq
        have hC0_ne : C 0 ≠ 0 := fun h0 ↦ hCD <|
          plane_ext (by simp [hD_eq, h0]) (by simp [hD_eq])
        have hdAC := (isDiameter_iff.mp hdiam).2.2 A hA C (hmemQ c₁)
        have hdBC := (isDiameter_iff.mp hdiam).2.2 B hB C (hmemQ c₁)
        have h2 : dist A B = 2 := by
          refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
          simp only [A, B, dist_pt_sq]; norm_num
        have hsqAC := pow_le_pow_left₀ dist_nonneg (h2 ▸ hdAC) 2
        have hsqBC := pow_le_pow_left₀ dist_nonneg (h2 ▸ hdBC) 2
        rw [← pt_eta C] at hsqAC hsqBC
        simp only [A, B, dist_pt_sq] at hsqAC hsqBC
        have hC0_gt : -1 < C 0 := lt_of_le_of_ne (by nlinarith [sq_nonneg (C 1)]) fun hm1 ↦
          have hCA : C = A := plane_ext (by simp [A, ← hm1])
            (by simp [A]; nlinarith [sq_nonneg (C 1)])
          hneA c₁ hCA
        have hC0_lt : C 0 < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg (C 1)]) fun h1 ↦
          have hCB : C = B := plane_ext (by simp [B, h1])
            (by simp [B]; nlinarith [sq_nonneg (C 1)])
          hneB c₁ hCB
        obtain ⟨E, F, hQ_eq⟩ := exists_pair_of_four_mem_ncard_six hcard hA hB
          (show C ∈ Q from hmemQ c₁) (show D ∈ Q from hmemQ c₂)
          hAB (hneA c₁).symm (hneA c₂).symm (hneB c₁).symm (hneB c₂).symm hCD
        by_cases hC1 : C 1 = 0
        · have hC_eq : C = pt (C 0) 0 := plane_ext (by simp) (by simp [hC1])
          have hD_eq' : D = pt (-C 0) 0 := by rw [hD_eq, hC1]
          rw [hC_eq, hD_eq'] at hQ_eq
          rcases lt_or_gt_of_ne hC0_ne with hc_neg | hc_pos
          · have hswap : ({A, B, pt (-C 0) 0, pt (-(-C 0)) 0, E, F} : Set Plane) = Q := by
              rw [hQ_eq]; ext P; simp; tauto
            have h4 := three_triangles_collinear_abcd_impossible (neg_pos.mpr hc_neg)
              (by linarith) (by rw [hswap, hcard])
            have hle : ({A, B, pt (-C 0) 0, pt (-(-C 0)) 0, E, F} :
                Set Plane).distinctTriangleCount ≤ 3 := by rw [hswap]; exact hcount
            exact absurd (h4.trans hle) (by norm_num)
          · rw [hQ_eq] at hcard hcount
            exact absurd ((three_triangles_collinear_abcd_impossible hc_pos hC0_lt hcard).trans
              hcount) (by norm_num)
        · have h_trap : ∀ (x₀ y₀ : ℝ) (E' F' : Plane), x₀ ≠ 0 → -1 < x₀ → x₀ < 1 → 0 < y₀ →
              let S := ({A, B, pt x₀ y₀, pt (-x₀) y₀, E', F'} : Set Plane)
              S.ncard = 6 → IsDiameter S A B → S.distinctTriangleCount ≤ 3 →
              NoDiameterKite S → NoDiameterParallelogram S → False := by
            intro x₀ y₀ E' F' hx0 hx_gt hx_lt hy₀ S hc_S hd_S hcnt_S hnk_S hnp_S
            rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
            · have hS' : ({A, B, pt (-(-x₀)) y₀, pt (-x₀) y₀, E', F'} : Set Plane) = S := by
                simp only [S, neg_neg]
              rw [← hS'] at hc_S hd_S hcnt_S hnk_S hnp_S
              exact three_triangles_case4_trapezoid (neg_pos.mpr hx_neg) (by linarith) hy₀
                hc_S hd_S hcnt_S hnk_S hnp_S
            · have hS' : ({A, B, pt (-x₀) y₀, pt x₀ y₀, E', F'} : Set Plane) = S := by
                ext P; simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              rw [← hS'] at hc_S hd_S hcnt_S hnk_S hnp_S
              exact three_triangles_case4_trapezoid hx_pos hx_lt hy₀
                hc_S hd_S hcnt_S hnk_S hnp_S
          rw [hD_eq] at hQ_eq; nth_rw 1 [← pt_eta C] at hQ_eq
          rcases lt_or_gt_of_ne hC1 with hc1_neg | hc1_pos
          · have himgX : refX '' Q =
                {A, B, pt (C 0) (-C 1), pt (-C 0) (-C 1), refX E, refX F} := by
              rw [hQ_eq]; simp only [Set.image_insert_eq, Set.image_singleton, A, B, refX,
                pt_apply_zero, pt_apply_one, neg_zero]
            have hcX : ({A, B, pt (C 0) (-C 1), pt (-C 0) (-C 1), refX E, refX F} :
                Set Plane).ncard = 6 := by
              rw [← himgX, Set.ncard_image_of_injective _ refX_bijective.injective]; exact hcard
            have hdX : IsDiameter
                ({A, B, pt (C 0) (-C 1), pt (-C 0) (-C 1), refX E, refX F} : Set Plane) A B := by
              have h := (isDiameter_image_of_sim refX_bijective one_pos
                (fun X Y ↦ by rw [one_mul, isometry_refX.dist_eq])).mpr hdiam
              rwa [himgX, show refX A = A by simp [A, refX],
                show refX B = B by simp [B, refX]] at h
            have hcntX :
                ({A, B, pt (C 0) (-C 1), pt (-C 0) (-C 1), refX E, refX F} :
                  Set Plane).distinctTriangleCount ≤ 3 := by
              rw [← himgX, isometry_refX.distinctTriangleCount_image]; exact hcount
            have hnkX : NoDiameterKite
                ({A, B, pt (C 0) (-C 1), pt (-C 0) (-C 1), refX E, refX F} : Set Plane) := by
              rw [← himgX]
              exact (noDiameterKite_image_of_sim refX_bijective one_pos
                (fun X Y ↦ by rw [one_mul, isometry_refX.dist_eq])).mpr hnokite
            have hnpX : NoDiameterParallelogram
                ({A, B, pt (C 0) (-C 1), pt (-C 0) (-C 1), refX E, refX F} : Set Plane) := by
              rw [← himgX]
              exact (noDiameterParallelogram_image_of_sim refX_bijective one_pos
                (fun X Y ↦ by rw [one_mul, isometry_refX.dist_eq])).mpr hnopara
            exact h_trap (C 0) (-C 1) (refX E) (refX F) hC0_ne hC0_gt hC0_lt
              (neg_pos.mpr hc1_neg) hcX hdX hcntX hnkX hnpX
          · rw [hQ_eq] at hcard hdiam hcount hnokite hnopara
            exact h_trap (C 0) (C 1) E F hC0_ne hC0_gt hC0_lt hc1_pos
              hcard hdiam hcount hnokite hnopara
    · rw [noDiameterParallelogram_iff] at hnopara
      push Not at hnopara
      obtain ⟨P', hP', Q', hQ', R', hR', T', hT', hPQ, hPR, hPT, hQR, hQT, hRT, hdp, hp⟩ :=
        hnopara
      exact False.elim (three_triangles_six_points_para hcard hcount hnokite hP' hQ' hR' hT'
        hPQ hPR hPT hQR hQT hRT hdp hp)
  · rw [noDiameterKite_iff] at hnokite
    push Not at hnokite
    obtain ⟨P', hP', Q', hQ', R', hR', T', hT', hPQ, hPR, hPT, hQR, hQT, hRT, hdk, hk⟩ :=
      hnokite
    exact three_triangles_six_points_kite hcard hcount hP' hQ' hR' hT'
      hPQ hPR hPT hQR hQT hRT hdk hk

/-- **Six-point rigidity for `thm.3-triangles`**: every six-point subset of the Euclidean plane
spanning at most `3` congruence classes of triangles is the vertex set of a non-degenerate regular
hexagon. -/
theorem three_triangles_six_points {P : Set Plane} (hcard : P.ncard = 6)
    (hcount : P.distinctTriangleCount ≤ 3) :
    EuclideanGeometry.IsRegularPolygonVertexSet 6 P := by
  have hfin : P.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hne : P.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨A', B', hdiam⟩ := exists_isDiameter_of_finite hfin hne
  have hcard_fin : 1 < hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card P hfin, hcard]; omega
  obtain ⟨X, hX, Y, hY, hXY⟩ := Finset.one_lt_card.mp hcard_fin
  have hAB' : A' ≠ B' :=
    hdiam.ne_of_exists_ne (hfin.mem_toFinset.mp hX) (hfin.mem_toFinset.mp hY) hXY
  have hdiam' := isDiameter_iff.mp hdiam
  obtain ⟨g, hg_bij, -, -, -, -, -, hgdiam, -, hg_count, hg_reg, -, -⟩ :=
    exists_similarity_map_diameter_endpoints hdiam'.1 hdiam'.2.1 hAB'
  rw [← (hg_reg 6)]
  exact three_triangles_six_points_normalized
    (by rw [Set.ncard_image_of_injective _ hg_bij.injective, hcard])
    (hgdiam hdiam).1 (hg_count ▸ hcount)

/-! ### Section 3: Seven-Point Impossibility and Theorem 1.1 (`thm.3-triangles`) -/

private lemma rotateOrigin_smul_local (θ s : ℝ) (u : Plane) :
    rotateOrigin θ (s • u) = s • rotateOrigin θ u := by
  rw [rotateOrigin_def, map_smul, ← rotateOrigin_def]

private noncomputable def hexSimMap (c₀ : Plane) (r₀ θ₀ : ℝ) (x : Plane) : Plane :=
  r₀⁻¹ • rotateOrigin (-θ₀) (x - c₀)

private lemma hexSimMap_bijective (c₀ : Plane) {r₀ : ℝ} (hr₀ : 0 < r₀) (θ₀ : ℝ) :
    Function.Bijective (hexSimMap c₀ r₀ θ₀) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ c₀ + r₀ • rotateOrigin θ₀ y, ?_, ?_⟩
  · intro x
    dsimp only [hexSimMap]
    rw [rotateOrigin_smul_local, smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul,
      ← rotateOrigin_add_angle, add_neg_cancel, rotateOrigin_zero_angle, add_sub_cancel]
  · intro y
    dsimp only [hexSimMap]
    rw [add_sub_cancel_left, rotateOrigin_smul_local, smul_smul, inv_mul_cancel₀ hr₀.ne',
      one_smul, ← rotateOrigin_add_angle, neg_add_cancel, rotateOrigin_zero_angle]

private lemma hexSimMap_regular_six (c₀ : Plane) {r₀ : ℝ} (hr₀ : 0 < r₀) (θ₀ : ℝ) (k : Fin 6) :
    hexSimMap c₀ r₀ θ₀ (Polygon.regular 6 c₀ r₀ θ₀ k) = Polygon.regular 6 0 1 0 k := by
  have hsub : Polygon.regular 6 c₀ r₀ θ₀ k - c₀ =
      r₀ • pt (Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / 6))
        (Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / 6)) := by
    refine plane_ext ?_ ?_ <;> simp [Polygon.regular_apply]
  have hrot : rotateOrigin (-θ₀) (pt (Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / 6))
      (Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / 6))) =
      pt (Real.cos (2 * Real.pi * (k : ℕ) / 6)) (Real.sin (2 * Real.pi * (k : ℕ) / 6)) := by
    rw [rotateOrigin_pt]
    refine plane_ext ?_ ?_
    · simp only [pt_apply_zero, ← Real.cos_add]; congr 1; ring
    · simp only [pt_apply_one]; rw [add_comm, ← Real.sin_add]; congr 1; ring
  have hrhs : Polygon.regular 6 0 1 0 k =
      pt (Real.cos (2 * Real.pi * (k : ℕ) / 6)) (Real.sin (2 * Real.pi * (k : ℕ) / 6)) := by
    refine plane_ext ?_ ?_ <;> simp [Polygon.regular_apply]
  dsimp only [hexSimMap]
  rw [hsub, rotateOrigin_smul_local, hrot, smul_smul, inv_mul_cancel₀ hr₀.ne', one_smul, hrhs]

private lemma hexSimMap_distinctTriangleCount (c₀ : Plane) {r₀ : ℝ} (hr₀ : 0 < r₀) (θ₀ : ℝ)
    (Q : Set Plane) :
    (hexSimMap c₀ r₀ θ₀ '' Q).distinctTriangleCount = Q.distinctTriangleCount := by
  have hcmp : hexSimMap c₀ r₀ θ₀ '' Q =
      (r₀⁻¹ • ·) '' (rotateOrigin (-θ₀) '' ((· + -c₀) '' Q)) := by
    ext y; simp only [hexSimMap, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rotateOrigin (-θ₀) (x - c₀), ⟨x - c₀, ⟨x, hx, sub_eq_add_neg x c₀⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, by rw [sub_eq_add_neg]⟩
  rw [hcmp, Set.distinctTriangleCount_image_smul (inv_ne_zero hr₀.ne'),
    (isometry_rotateOrigin (-θ₀)).distinctTriangleCount_image,
    Set.distinctTriangleCount_image_add]

private lemma unitHex_four_pts :
    Polygon.regular 6 0 1 0 0 = pt 1 0 ∧
    Polygon.regular 6 0 1 0 1 = pt (1 / 2) (Real.sqrt 3 / 2) ∧
    Polygon.regular 6 0 1 0 3 = pt (-1) 0 ∧
    Polygon.regular 6 0 1 0 5 = pt (1 / 2) (-Real.sqrt 3 / 2) := by
  have hc1 : Real.cos (0 + 2 * Real.pi * 1 / 6) = 1 / 2 := by
    rw [show (0 : ℝ) + 2 * Real.pi * 1 / 6 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have hs1 : Real.sin (0 + 2 * Real.pi * 1 / 6) = Real.sqrt 3 / 2 := by
    rw [show (0 : ℝ) + 2 * Real.pi * 1 / 6 = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have hc5 : Real.cos (0 + 2 * Real.pi * 5 / 6) = 1 / 2 := by
    rw [show (0 : ℝ) + 2 * Real.pi * 5 / 6 = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hs5 : Real.sin (0 + 2 * Real.pi * 5 / 6) = -Real.sqrt 3 / 2 := by
    rw [show (0 : ℝ) + 2 * Real.pi * 5 / 6 = 2 * Real.pi - Real.pi / 3 by ring,
      Real.sin_two_pi_sub, Real.sin_pi_div_three]; ring
  refine ⟨plane_ext (by simp) (by simp),
    plane_ext (by simpa using hc1) (by simpa using hs1),
    plane_ext (by simp [show (0 : ℝ) + 2 * Real.pi * 3 / 6 = Real.pi by ring])
      (by simp [show (0 : ℝ) + 2 * Real.pi * 3 / 6 = Real.pi by ring]),
    plane_ext (by simpa using hc5) (by simpa [neg_div] using hs5)⟩

/-- **Seventh-point impossibility**: no seven-point planar set can span at most `3` congruence
classes of triangles. -/
theorem not_distinctTriangleCount_le_three_of_ncard_seven {Q : Set Plane}
    (hcard : Q.ncard = 7) : ¬ Q.distinctTriangleCount ≤ 3 := by
  intro hcount
  have hQ_ne : Q.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨x₀, hx₀⟩ := hQ_ne
  set H : Set Plane := Q \ {x₀}
  have hH_card : H.ncard = 6 := by
    have hd : H.ncard = Q.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hx₀
    omega
  have hH_count : H.distinctTriangleCount ≤ 3 :=
    (Set.distinctTriangleCount_mono Set.sdiff_subset).trans hcount
  have hH_reg := three_triangles_six_points hH_card hH_count
  obtain ⟨c₀, r₀, θ₀, hr₀, hH_vs⟩ :=
    (EuclideanGeometry.isRegularPolygonVertexSet_iff_exists_regular (by decide : 3 ≤ 6)).mp hH_reg
  let g := hexSimMap c₀ r₀ θ₀
  have hg_bij := hexSimMap_bijective c₀ hr₀ θ₀
  set H₁ : Set Plane := (Polygon.regular 6 0 1 0).vertexSet
  have hgH : g '' H = H₁ := by
    ext y; simp only [Set.mem_image, ← hH_vs, Polygon.mem_vertexSet_iff, H₁]
    refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨Polygon.regular 6 c₀ r₀ θ₀ k, ⟨k, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, (hexSimMap_regular_six c₀ hr₀ θ₀ k).symm⟩
    · exact (hexSimMap_regular_six c₀ hr₀ θ₀ k).trans hk
  set y₀ : Plane := g x₀
  have hy₀_not : y₀ ∉ H₁ := by
    rw [← hgH]; rintro ⟨x, hx, hxy⟩
    exact hx.2 (Set.mem_singleton_iff.mpr (hg_bij.injective hxy))
  set Q₁ : Set Plane := g '' Q
  have hQ₁_eq : Q₁ = insert y₀ H₁ := by
    rw [← hgH, ← Set.image_insert_eq, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx₀]
  have hQ₁_count : Q₁.distinctTriangleCount ≤ 3 := by
    rwa [show Q₁.distinctTriangleCount = Q.distinctTriangleCount from
      hexSimMap_distinctTriangleCount c₀ hr₀ θ₀ Q]
  rcases unitHex_four_pts with ⟨hv0, hv1, hv3, hv5⟩
  have h10_mem : pt 1 0 ∈ H₁ := ⟨0, hv0⟩
  have hm10_mem : pt (-1) 0 ∈ H₁ := ⟨3, hv3⟩
  have hv1_mem : pt (1 / 2) (Real.sqrt 3 / 2) ∈ H₁ := ⟨1, hv1⟩
  have hv5_mem : pt (1 / 2) (-Real.sqrt 3 / 2) ∈ H₁ := ⟨5, hv5⟩
  set H' : Set Plane := insert y₀ (H₁ \ {pt 1 0})
  have hH'_sub : H' ⊆ Q₁ := by
    rw [hQ₁_eq]; exact Set.insert_subset_insert Set.sdiff_subset
  have hH'_fin : (H₁ \ {pt 1 0}).Finite := (Polygon.finite_vertexSet _).sdiff
  have hH'_card : H'.ncard = 6 := by
    have h1 := EuclideanGeometry.ncard_vertexSet_regular (n := 6) (by decide) 0 zero_lt_one 0
    have h2 := Set.ncard_sdiff_singleton_of_mem h10_mem
    have hy₀_diff : y₀ ∉ H₁ \ {pt 1 0} := fun h ↦ hy₀_not h.1
    rw [Set.ncard_insert_of_notMem hy₀_diff hH'_fin, h2, h1]
  have hH'_count : H'.distinctTriangleCount ≤ 3 :=
    (Set.distinctTriangleCount_mono hH'_sub).trans hQ₁_count
  have hH'_reg := three_triangles_six_points hH'_card hH'_count
  obtain ⟨c, r, θ₁, hr, hH'_vs⟩ :=
    (EuclideanGeometry.isRegularPolygonVertexSet_iff_exists_regular (by decide : 3 ≤ 6)).mp
      hH'_reg
  have hm10_H' : pt (-1) 0 ∈ H' := Set.mem_insert_of_mem y₀ ⟨hm10_mem, fun h ↦ by
    rw [Set.mem_singleton_iff, pt_ext_iff] at h; linarith⟩
  have hv1_H' : pt (1 / 2) (Real.sqrt 3 / 2) ∈ H' :=
    Set.mem_insert_of_mem y₀ ⟨hv1_mem, fun h ↦ by
      rw [Set.mem_singleton_iff, pt_ext_iff] at h; linarith⟩
  have hv5_H' : pt (1 / 2) (-Real.sqrt 3 / 2) ∈ H' :=
    Set.mem_insert_of_mem y₀ ⟨hv5_mem, fun h ↦ by
      rw [Set.mem_singleton_iff, pt_ext_iff] at h; linarith⟩
  have hdist_mem : ∀ P ∈ H', dist P c = r := fun P hP ↦ by
    rw [← hH'_vs, Polygon.mem_vertexSet_iff] at hP
    obtain ⟨k, rfl⟩ := hP
    exact Polygon.dist_regular_center 6 c hr.le θ₁ k
  have hd1 := congrArg (· ^ 2) (hdist_mem (pt (-1) 0) hm10_H')
  have hd2 := congrArg (· ^ 2) (hdist_mem (pt (1 / 2) (Real.sqrt 3 / 2)) hv1_H')
  have hd3 := congrArg (· ^ 2) (hdist_mem (pt (1 / 2) (-Real.sqrt 3 / 2)) hv5_H')
  rw [← pt_eta c, dist_pt_sq] at hd1 hd2 hd3
  have hc1 : c 1 = 0 := by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : 2 * Real.sqrt 3 * c 1 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hc1] at hd1 hd2
  have hc0 : c 0 = 0 := by
    have h1 : (-1 - c 0) ^ 2 + (0 - 0) ^ 2 = (1 / 2 - c 0) ^ 2 + (Real.sqrt 3 / 2 - 0) ^ 2 := by
      linarith
    have h2 : (Real.sqrt 3 / 2 - 0) ^ 2 = 3 / 4 := by
      rw [sub_zero, div_pow, hsq3]; norm_num
    linarith
  have hc_zero : c = 0 := plane_ext (by simpa using hc0) (by simpa using hc1)
  have hr_one : r = 1 := by
    rw [hc0] at hd1
    exact (sq_eq_sq₀ hr.le zero_le_one).mp (by linarith)
  subst hc_zero hr_one
  have h_opp : ∀ k : Fin 6,
      Polygon.regular 6 0 1 θ₁ (k + 3) = -Polygon.regular 6 0 1 θ₁ k := fun k ↦ by
    have hang : ∃ m : ℤ, θ₁ + 2 * Real.pi * ((k + 3 : Fin 6) : ℕ) / 6 =
        (θ₁ + 2 * Real.pi * (k : ℕ) / 6 + Real.pi) + m * (2 * Real.pi) := by
      fin_cases k
      · exact ⟨0, by simp; ring⟩
      · exact ⟨0, by simp; ring⟩
      · exact ⟨0, by simp; ring⟩
      · exact ⟨-1, by simp; ring⟩
      · exact ⟨-1, by simp; ring⟩
      · exact ⟨-1, by simp; ring⟩
    obtain ⟨m, hm⟩ := hang
    refine plane_ext ?_ ?_
    · simp only [Polygon.regular_apply, PiLp.neg_apply, PiLp.zero_apply, zero_add, one_mul,
        ↓reduceIte, Nat.cast_ofNat]
      rw [hm, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    · simp only [Polygon.regular_apply, PiLp.neg_apply, PiLp.zero_apply, zero_add, one_mul,
        one_ne_zero, ↓reduceIte, Nat.cast_ofNat]
      rw [hm, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
  obtain ⟨k, hk⟩ := (Polygon.mem_vertexSet_iff).mp (hH'_vs ▸ hm10_H')
  have h10_H' : pt 1 0 ∈ H' := by
    rw [← hH'_vs, Polygon.mem_vertexSet_iff]
    refine ⟨k + 3, ?_⟩
    rw [h_opp k, hk]; simp
  rcases h10_H' with h10_y0 | h10_diff
  · exact hy₀_not (h10_y0 ▸ h10_mem)
  · exact h10_diff.2 rfl

/-- Any planar point set determining at most `3` congruence classes of triangles has extended
cardinality at most `6`. -/
theorem three_triangles_encard_le_six {P : Set Plane} (h : P.distinctTriangleCount ≤ 3) :
    P.encard ≤ 6 := by
  by_contra! hgt
  have h7 : (7 : ℕ∞) ≤ P.encard := Order.succ_le_of_lt hgt
  obtain ⟨Q, hQP, hQcard⟩ := Set.exists_subset_encard_eq h7
  have hQfin : Q.Finite := Set.encard_ne_top_iff.mp (by simp [hQcard])
  have hQncard : Q.ncard = 7 := Nat.cast_injective (by rwa [hQfin.cast_ncard_eq])
  exact not_distinctTriangleCount_le_three_of_ncard_seven hQncard
    ((Set.distinctTriangleCount_mono hQP).trans h)

/-- **Theorem 1.1 (`thm.3-triangles`)**: any subset of the Euclidean plane spanning at most `3`
congruence classes of triangles has at most `6` points, and equality
(`P.distinctTriangleCount ≤ 3` and `P.encard = 6`) holds if and only if `P` is the vertex set
of a non-degenerate regular hexagon. -/
theorem thm_3_triangles :
    (∀ P : Set Plane, P.distinctTriangleCount ≤ 3 → P.encard ≤ 6) ∧
      ∀ P : Set Plane,
        (P.distinctTriangleCount ≤ 3 ∧ P.encard = 6) ↔
          EuclideanGeometry.IsRegularPolygonVertexSet 6 P := by
  refine ⟨fun _ h ↦ three_triangles_encard_le_six h,
    fun P ↦ ⟨fun ⟨hcount, henc⟩ ↦ ?_, fun h ↦ ?_⟩⟩
  · have hfin : P.Finite := Set.encard_ne_top_iff.mp (by simp [henc])
    have hncard : P.ncard = 6 := Nat.cast_injective (by rwa [hfin.cast_ncard_eq])
    exact three_triangles_six_points hncard hcount
  · refine ⟨(distinctTriangleCount_regular_six_of_isRegularPolygonVertexSet h).le, ?_⟩
    obtain ⟨c, r, θ₀, hr, rfl⟩ :=
      (EuclideanGeometry.isRegularPolygonVertexSet_iff_exists_regular (by decide : 3 ≤ 6)).mp h
    rw [← (Polygon.finite_vertexSet _).cast_ncard_eq,
      EuclideanGeometry.ncard_vertexSet_regular (by decide) c hr θ₀]
    rfl

/-! ### Section 4: Regular Heptagon Benchmark and Sharpness Witness -/

private noncomputable def heptDistVal : Fin 4 → ℝ
  | 0 => 0
  | 1 => 2 * Real.sin (Real.pi / 7)
  | 2 => 2 * Real.sin (2 * Real.pi / 7)
  | 3 => 2 * Real.sin (3 * Real.pi / 7)

private def heptDistIdx : Fin 7 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 3
  | 5 => 2
  | 6 => 1

private noncomputable def heptDist (m : Fin 7) : ℝ := heptDistVal (heptDistIdx m)

private lemma heptDistVal_strictMono : StrictMono heptDistVal := by
  have hpi := Real.pi_pos
  have hs0 : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hs1 : Real.pi / 7 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hs2 : 2 * Real.pi / 7 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hs3 : 3 * Real.pi / 7 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have h01 : (0 : ℝ) < 2 * Real.sin (Real.pi / 7) := by
    have := Real.strictMonoOn_sin hs0 hs1 (by linarith); rw [Real.sin_zero] at this; linarith
  have h12 : 2 * Real.sin (Real.pi / 7) < 2 * Real.sin (2 * Real.pi / 7) := by
    linarith [Real.strictMonoOn_sin hs1 hs2 (by linarith)]
  have h23 : 2 * Real.sin (2 * Real.pi / 7) < 2 * Real.sin (3 * Real.pi / 7) := by
    linarith [Real.strictMonoOn_sin hs2 hs3 (by linarith)]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [heptDistVal] <;> linarith

private lemma dist_one_zero_polar (θ : ℝ) :
    dist (pt 1 0) (pt (Real.cos (2 * θ)) (Real.sin (2 * θ))) = 2 * |Real.sin θ| := by
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [dist_pt_sq, Real.cos_two_mul']
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq (2 * θ)
  rw [Real.cos_two_mul'] at h2
  have h3 : (1 - (Real.cos θ ^ 2 - Real.sin θ ^ 2)) ^ 2 + (0 - Real.sin (2 * θ)) ^ 2 =
      4 * Real.sin θ ^ 2 := by
    linear_combination h2 - 2 * h1
  rw [h3, mul_pow, sq_abs]; ring

private lemma dist_regular_seven_eq (i j : Fin 7) :
    dist (Polygon.regular 7 0 1 0 i) (Polygon.regular 7 0 1 0 j) = heptDist (j - i) := by
  have hrot : ∀ k : Fin 7, rotateOrigin (-(2 * Real.pi * (i : ℕ) / 7))
      (Polygon.regular 7 0 1 0 k) = Polygon.regular 7 0 1 0 (k - i) := fun k ↦ by
    have hk : Polygon.regular 7 0 1 0 k =
        pt (Real.cos (2 * Real.pi * (k : ℕ) / 7)) (Real.sin (2 * Real.pi * (k : ℕ) / 7)) := by
      refine plane_ext ?_ ?_ <;> simp [Polygon.regular_apply]
    have hki : Polygon.regular 7 0 1 0 (k - i) =
        pt (Real.cos (2 * Real.pi * ((k - i : Fin 7) : ℕ) / 7))
          (Real.sin (2 * Real.pi * ((k - i : Fin 7) : ℕ) / 7)) := by
      refine plane_ext ?_ ?_ <;> simp [Polygon.regular_apply]
    rw [hk, rotateOrigin_pt, hki]
    have hmod : ∃ m : ℤ, 2 * Real.pi * (k : ℕ) / 7 + -(2 * Real.pi * (i : ℕ) / 7) =
        2 * Real.pi * ((k - i : Fin 7) : ℕ) / 7 + m * (2 * Real.pi) := by
      by_cases hik : (i : ℕ) ≤ (k : ℕ)
      · exact ⟨0, by rw [Fin.coe_sub_iff_le.mpr hik, Nat.cast_sub hik]; push_cast; ring⟩
      · have hlt : (k : ℕ) < (i : ℕ) := Nat.lt_of_not_le hik
        have hv : ((k - i : Fin 7) : ℕ) = 7 + (k : ℕ) - (i : ℕ) := by simp [Fin.val_sub]; omega
        exact ⟨-1, by rw [hv, Nat.cast_sub (by omega), Nat.cast_add]; push_cast; ring⟩
    obtain ⟨m, hm⟩ := hmod
    refine plane_ext ?_ ?_
    · simp only [pt_apply_zero, ← Real.cos_add]
      rw [hm, Real.cos_add_int_mul_two_pi]
    · simp only [pt_apply_one]
      rw [add_comm, ← Real.sin_add, hm, Real.sin_add_int_mul_two_pi]
  rw [← dist_rotateOrigin (-(2 * Real.pi * (i : ℕ) / 7)), hrot i, sub_self, hrot j]
  have h0 : Polygon.regular 7 0 1 0 0 = pt 1 0 := plane_ext (by simp) (by simp)
  have hm : ∀ m : Fin 7, Polygon.regular 7 0 1 0 m =
      pt (Real.cos (2 * (Real.pi * (m : ℕ) / 7)))
        (Real.sin (2 * (Real.pi * (m : ℕ) / 7))) := fun m ↦ by
    refine plane_ext ?_ ?_ <;>
      simp [Polygon.regular_apply, show 2 * Real.pi * (m : ℕ) / 7 = 2 * (Real.pi * (m : ℕ) / 7) by
        ring]
  rw [h0, hm (j - i), dist_one_zero_polar]
  have hpi := Real.pi_pos
  have hs1 : 0 ≤ Real.sin (Real.pi / 7) :=
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hs2 : 0 ≤ Real.sin (2 * Real.pi / 7) :=
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hs3 : 0 ≤ Real.sin (3 * Real.pi / 7) :=
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  generalize j - i = m
  fin_cases m
  · change 2 * |Real.sin (Real.pi * ((0 : Fin 7) : ℕ) / 7)| = heptDist 0
    simp [heptDist, heptDistIdx, heptDistVal]
  · change 2 * |Real.sin (Real.pi * ((1 : Fin 7) : ℕ) / 7)| = heptDist 1
    rw [show heptDist 1 = 2 * Real.sin (Real.pi / 7) from rfl,
      show Real.pi * ((1 : Fin 7) : ℕ) / 7 = Real.pi / 7 by norm_num, abs_of_nonneg hs1]
  · change 2 * |Real.sin (Real.pi * ((2 : Fin 7) : ℕ) / 7)| = heptDist 2
    rw [show heptDist 2 = 2 * Real.sin (2 * Real.pi / 7) from rfl,
      show Real.pi * ((2 : Fin 7) : ℕ) / 7 = 2 * Real.pi / 7 by norm_num; ring,
      abs_of_nonneg hs2]
  · change 2 * |Real.sin (Real.pi * ((3 : Fin 7) : ℕ) / 7)| = heptDist 3
    rw [show heptDist 3 = 2 * Real.sin (3 * Real.pi / 7) from rfl,
      show Real.pi * ((3 : Fin 7) : ℕ) / 7 = 3 * Real.pi / 7 by norm_num; ring,
      abs_of_nonneg hs3]
  · change 2 * |Real.sin (Real.pi * ((4 : Fin 7) : ℕ) / 7)| = heptDist 4
    rw [show heptDist 4 = 2 * Real.sin (3 * Real.pi / 7) from rfl,
      show Real.pi * ((4 : Fin 7) : ℕ) / 7 = Real.pi - 3 * Real.pi / 7 by norm_num; ring,
      Real.sin_pi_sub, abs_of_nonneg hs3]
  · change 2 * |Real.sin (Real.pi * ((5 : Fin 7) : ℕ) / 7)| = heptDist 5
    rw [show heptDist 5 = 2 * Real.sin (2 * Real.pi / 7) from rfl,
      show Real.pi * ((5 : Fin 7) : ℕ) / 7 = Real.pi - 2 * Real.pi / 7 by norm_num; ring,
      Real.sin_pi_sub, abs_of_nonneg hs2]
  · change 2 * |Real.sin (Real.pi * ((6 : Fin 7) : ℕ) / 7)| = heptDist 6
    rw [show heptDist 6 = 2 * Real.sin (Real.pi / 7) from rfl,
      show Real.pi * ((6 : Fin 7) : ℕ) / 7 = Real.pi - Real.pi / 7 by norm_num; ring,
      Real.sin_pi_sub, abs_of_nonneg hs1]

private lemma heptDist_triple_cases (a b : Fin 7) (ha : a ≠ 0) (hb : b ≠ 0) (hc : -(a + b) ≠ 0) :
    ({heptDist a, heptDist b, heptDist (-(a + b))} : Multiset ℝ) =
      ({1, 1, 2} : Multiset (Fin 4)).map heptDistVal ∨
    ({heptDist a, heptDist b, heptDist (-(a + b))} : Multiset ℝ) =
      ({1, 2, 3} : Multiset (Fin 4)).map heptDistVal ∨
    ({heptDist a, heptDist b, heptDist (-(a + b))} : Multiset ℝ) =
      ({1, 3, 3} : Multiset (Fin 4)).map heptDistVal ∨
    ({heptDist a, heptDist b, heptDist (-(a + b))} : Multiset ℝ) =
      ({2, 2, 3} : Multiset (Fin 4)).map heptDistVal := by
  have hmap : ({heptDist a, heptDist b, heptDist (-(a + b))} : Multiset ℝ) =
      ({heptDistIdx a, heptDistIdx b, heptDistIdx (-(a + b))} :
        Multiset (Fin 4)).map heptDistVal := by
    simp [Multiset.insert_eq_cons, heptDist]
  have hfin : ∀ a b : Fin 7, a ≠ 0 → b ≠ 0 → -(a + b) ≠ 0 →
      ({heptDistIdx a, heptDistIdx b, heptDistIdx (-(a + b))} : Multiset (Fin 4)) =
        {1, 1, 2} ∨
      ({heptDistIdx a, heptDistIdx b, heptDistIdx (-(a + b))} : Multiset (Fin 4)) =
        {1, 2, 3} ∨
      ({heptDistIdx a, heptDistIdx b, heptDistIdx (-(a + b))} : Multiset (Fin 4)) =
        {1, 3, 3} ∨
      ({heptDistIdx a, heptDistIdx b, heptDistIdx (-(a + b))} : Multiset (Fin 4)) =
        {2, 2, 3} := by
    decide
  rcases hfin a b ha hb hc with h | h | h | h <;> rw [hmap, h] <;> simp

/-- The vertex set of the unit regular heptagon `Polygon.regular 7 0 1 0` spans exactly `4`
congruence classes of triangles (`distinctTriangleCount = 4`). -/
theorem regular_heptagon_distinctTriangleCount_eq_four :
    (Polygon.regular 7 0 1 0).vertexSet.distinctTriangleCount = 4 := by
  set P := (Polygon.regular 7 (0 : Plane) 1 0).vertexSet
  have hinj :=
    (Polygon.isStrictlyPosConvex_regular (n := 7) (by decide) 0 zero_lt_one 0).injective
  have hv : ∀ k : Fin 7, Polygon.regular 7 0 1 0 k ∈ P := fun k ↦ ⟨k, rfl⟩
  let T₁ := Set.PointTriple.ofTriple (hv 0) (hv 1) (hv 2) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide))
  let T₂ := Set.PointTriple.ofTriple (hv 0) (hv 1) (hv 3) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide))
  let T₃ := Set.PointTriple.ofTriple (hv 0) (hv 1) (hv 4) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide))
  let T₄ := Set.PointTriple.ofTriple (hv 0) (hv 2) (hv 4) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide))
  have hT_m : ∀ {a b : Fin 7} {ha0 : a ≠ 0} {hab : a ≠ b} {hb0 : b ≠ 0},
      ({dist (Polygon.regular 7 0 1 0 0) (Polygon.regular 7 0 1 0 a),
        dist (Polygon.regular 7 0 1 0 a) (Polygon.regular 7 0 1 0 b),
        dist (Polygon.regular 7 0 1 0 b) (Polygon.regular 7 0 1 0 0)} : Multiset ℝ) =
      ({heptDistIdx a, heptDistIdx (b - a), heptDistIdx (-b)} :
        Multiset (Fin 4)).map heptDistVal := fun {a b _ _ _} ↦ by
    simp only [dist_regular_seven_eq, sub_zero, zero_sub, heptDist, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton]
  have hT₁_m : ({dist (Polygon.regular 7 0 1 0 0) (Polygon.regular 7 0 1 0 1),
      dist (Polygon.regular 7 0 1 0 1) (Polygon.regular 7 0 1 0 2),
      dist (Polygon.regular 7 0 1 0 2) (Polygon.regular 7 0 1 0 0)} : Multiset ℝ) =
      ({1, 1, 2} : Multiset (Fin 4)).map heptDistVal := by
    rw [hT_m (ha0 := by decide) (hab := by decide) (hb0 := by decide)]
    exact congrArg (Multiset.map heptDistVal) (by decide)
  have hT₂_m : ({dist (Polygon.regular 7 0 1 0 0) (Polygon.regular 7 0 1 0 1),
      dist (Polygon.regular 7 0 1 0 1) (Polygon.regular 7 0 1 0 3),
      dist (Polygon.regular 7 0 1 0 3) (Polygon.regular 7 0 1 0 0)} : Multiset ℝ) =
      ({1, 2, 3} : Multiset (Fin 4)).map heptDistVal := by
    rw [hT_m (ha0 := by decide) (hab := by decide) (hb0 := by decide)]
    exact congrArg (Multiset.map heptDistVal) (by decide)
  have hT₃_m : ({dist (Polygon.regular 7 0 1 0 0) (Polygon.regular 7 0 1 0 1),
      dist (Polygon.regular 7 0 1 0 1) (Polygon.regular 7 0 1 0 4),
      dist (Polygon.regular 7 0 1 0 4) (Polygon.regular 7 0 1 0 0)} : Multiset ℝ) =
      ({1, 3, 3} : Multiset (Fin 4)).map heptDistVal := by
    rw [hT_m (ha0 := by decide) (hab := by decide) (hb0 := by decide)]
    exact congrArg (Multiset.map heptDistVal) (by decide)
  have hT₄_m : ({dist (Polygon.regular 7 0 1 0 0) (Polygon.regular 7 0 1 0 2),
      dist (Polygon.regular 7 0 1 0 2) (Polygon.regular 7 0 1 0 4),
      dist (Polygon.regular 7 0 1 0 4) (Polygon.regular 7 0 1 0 0)} : Multiset ℝ) =
      ({2, 2, 3} : Multiset (Fin 4)).map heptDistVal := by
    rw [hT_m (ha0 := by decide) (hab := by decide) (hb0 := by decide)]
    exact congrArg (Multiset.map heptDistVal) (by decide)
  have hmap_ne : ∀ {m₁ m₂ : Multiset (Fin 4)}, m₁ ≠ m₂ →
      m₁.map heptDistVal ≠ m₂.map heptDistVal := fun {m₁ m₂} hne heq ↦
    hne (Multiset.map_injective heptDistVal_strictMono.injective heq)
  let f : Fin 4 → P.PointTriple
    | ⟨0, _⟩ => T₁
    | ⟨1, _⟩ => T₂
    | ⟨2, _⟩ => T₃
    | ⟨3, _⟩ => T₄
  have hnot : ∀ {i j : Fin 4}, i ≠ j → ¬ (f i).1.AreCongruent (f j).1 := by
    intro i j hij hc
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hij rfl
      | (dsimp only [f] at hc; rw [Set.PointTriple.val_ofTriple,
          Set.PointTriple.val_ofTriple, Set.areCongruent_triple_iff_multiset_dist] at hc)
    all_goals first
      | exact hmap_ne (by decide) (hT₁_m.symm.trans (hc.trans hT₂_m))
      | exact hmap_ne (by decide) (hT₁_m.symm.trans (hc.trans hT₃_m))
      | exact hmap_ne (by decide) (hT₁_m.symm.trans (hc.trans hT₄_m))
      | exact hmap_ne (by decide) (hT₂_m.symm.trans (hc.trans hT₁_m))
      | exact hmap_ne (by decide) (hT₂_m.symm.trans (hc.trans hT₃_m))
      | exact hmap_ne (by decide) (hT₂_m.symm.trans (hc.trans hT₄_m))
      | exact hmap_ne (by decide) (hT₃_m.symm.trans (hc.trans hT₁_m))
      | exact hmap_ne (by decide) (hT₃_m.symm.trans (hc.trans hT₂_m))
      | exact hmap_ne (by decide) (hT₃_m.symm.trans (hc.trans hT₄_m))
      | exact hmap_ne (by decide) (hT₄_m.symm.trans (hc.trans hT₁_m))
      | exact hmap_ne (by decide) (hT₄_m.symm.trans (hc.trans hT₂_m))
      | exact hmap_ne (by decide) (hT₄_m.symm.trans (hc.trans hT₃_m))
  have hle := Set.le_distinctTriangleCount_of_pairwise_not_areCongruent f fun _ _ hij ↦ hnot hij
  have hge : P.distinctTriangleCount ≤ 4 := by
    have hsurj : Function.Surjective (fun i : Fin 4 ↦
        Quotient.mk'' (s₁ := Set.distinctTriangleSetoid P) (f i)) := by
      rintro ⟨T⟩
      obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.mp
        (by rw [← Set.ncard_eq_toFinset_card T.1 T.finite, T.2.2])
      have hT_eq : T.1 = {x, y, z} := by rw [← T.finite.coe_toFinset, hxyz]; simp
      obtain ⟨i, hi⟩ := (Polygon.mem_vertexSet_iff).mp (T.2.1 (by rw [hT_eq]; simp : x ∈ T.1))
      subst hi
      obtain ⟨j, hj⟩ := (Polygon.mem_vertexSet_iff).mp (T.2.1 (by rw [hT_eq]; simp : y ∈ T.1))
      subst hj
      obtain ⟨k, hk⟩ := (Polygon.mem_vertexSet_iff).mp (T.2.1 (by rw [hT_eq]; simp : z ∈ T.1))
      subst hk
      have hc_eq : i - k = -((j - i) + (k - j)) := by abel
      have hcases := heptDist_triple_cases (j - i) (k - j)
        (sub_ne_zero.mpr (fun h ↦ hxy (congrArg _ h.symm)))
        (sub_ne_zero.mpr (fun h ↦ hyz (congrArg _ h.symm)))
        (by rw [← hc_eq]; exact sub_ne_zero.mpr (fun h ↦ hxz (congrArg _ h)))
      rw [← hc_eq, ← dist_regular_seven_eq i j, ← dist_regular_seven_eq j k,
        ← dist_regular_seven_eq k i] at hcases
      rcases hcases with hm | hm | hm | hm
      · refine ⟨0, Quotient.sound ?_⟩
        exact (Set.distinctTriangleSetoid_rel T₁ T).mpr (by
          rw [Set.PointTriple.val_ofTriple, hT_eq,
            Set.areCongruent_triple_iff_multiset_dist, hm, hT₁_m])
      · refine ⟨1, Quotient.sound ?_⟩
        exact (Set.distinctTriangleSetoid_rel T₂ T).mpr (by
          rw [Set.PointTriple.val_ofTriple, hT_eq,
            Set.areCongruent_triple_iff_multiset_dist, hm, hT₂_m])
      · refine ⟨2, Quotient.sound ?_⟩
        exact (Set.distinctTriangleSetoid_rel T₃ T).mpr (by
          rw [Set.PointTriple.val_ofTriple, hT_eq,
            Set.areCongruent_triple_iff_multiset_dist, hm, hT₃_m])
      · refine ⟨3, Quotient.sound ?_⟩
        exact (Set.distinctTriangleSetoid_rel T₄ T).mpr (by
          rw [Set.PointTriple.val_ofTriple, hT_eq,
            Set.areCongruent_triple_iff_multiset_dist, hm, hT₄_m])
    have := (Polygon.finite_vertexSet
      (Polygon.regular 7 (0 : Plane) 1 0)).finite_quotient_distinctTriangleSetoid
    rw [Set.distinctTriangleCount_def, ENat.card_eq_coe_natCard]
    exact Nat.cast_le.mpr (by simpa using Nat.card_le_card_of_surjective _ hsurj)
  exact le_antisymm hge hle

/-- Natural-number form of `regular_heptagon_distinctTriangleCount_eq_four`. -/
theorem regular_heptagon_distinctTriangleNatCard_eq_four :
    (Polygon.regular 7 0 1 0).vertexSet.distinctTriangleNatCard = 4 := by
  simpa using congrArg ENat.toNat regular_heptagon_distinctTriangleCount_eq_four

/-- Extended cardinality of the unit regular heptagon vertex set. -/
theorem regular_heptagon_encard_eq_seven :
    (Polygon.regular 7 0 1 0).vertexSet.encard = 7 := by
  rw [← (Polygon.finite_vertexSet _).cast_ncard_eq,
    EuclideanGeometry.ncard_vertexSet_regular (by decide) 0 zero_lt_one 0]
  rfl

/-- **Sharpness and non-vacuity witness for `thm_3_triangles`**: the unit regular hexagon attains
`(3, 6)` and the unit regular heptagon attains `(4, 7)`, proving that `6` points with `3`
distinct triangles is sharp and cannot be extended to `7` points. -/
theorem not_three_triangles_le_seven_witness :
    ∃ H₆ H₇ : Set Plane,
      H₆.distinctTriangleCount = 3 ∧ H₆.encard = 6 ∧
        EuclideanGeometry.IsRegularPolygonVertexSet 6 H₆ ∧
      H₇.distinctTriangleCount = 4 ∧ H₇.encard = 7 ∧
        EuclideanGeometry.IsRegularPolygonVertexSet 7 H₇ ∧
        ¬ H₇.distinctTriangleCount ≤ 3 := by
  refine ⟨(Polygon.regular 6 0 1 0).vertexSet, (Polygon.regular 7 0 1 0).vertexSet,
    distinctTriangleCount_regular_six 0 zero_lt_one 0, ?_, ?_,
    regular_heptagon_distinctTriangleCount_eq_four, regular_heptagon_encard_eq_seven, ?_, ?_⟩
  · rw [← (Polygon.finite_vertexSet _).cast_ncard_eq,
      EuclideanGeometry.ncard_vertexSet_regular (by decide) 0 zero_lt_one 0]
    rfl
  · exact (EuclideanGeometry.isRegularPolygonVertexSet_iff_exists_regular
      (by decide : 3 ≤ 6)).mpr ⟨0, 1, 0, zero_lt_one, rfl⟩
  · exact (EuclideanGeometry.isRegularPolygonVertexSet_iff_exists_regular
      (by decide : 3 ≤ 7)).mpr ⟨0, 1, 0, zero_lt_one, rfl⟩
  · rw [regular_heptagon_distinctTriangleCount_eq_four]; norm_num

end Papers.arxiv_2308_13107
