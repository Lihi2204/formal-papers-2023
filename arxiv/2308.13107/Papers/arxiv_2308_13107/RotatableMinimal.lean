module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyvindur A. Palsson, Edward Yu, "On Optimal
   Point Sets Determining Distinct Triangles", arXiv:2308.13107 (v2),
   https://arxiv.org/abs/2308.13107v2, DOI: https://doi.org/10.37236/12360. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13107.Defs

/-!
# Minimal Congruency Classes of Lattice Triangles

Formalization of `\label{lem.rotatable-minimal}` and its boundary counterexamples from Section 3
of Palsson and Yu, *On Optimal Point Sets Determining Distinct Triangles* (`arXiv:2308.13107v2`):

* `minimalCongruencySet_subset_originCongruencyClass`: unconditional lower inclusion
  `minimalCongruencySet A B ⊆ originCongruencyClass N A B` for any scalene grid triangle
  `{0, A, B}` in `gridPoints N` with no axis-parallel sides.
* `card_minimalCongruencySet_eq_four_of_bb_two` and
  `card_minimalCongruencySet_eq_two_of_bb_three`: exact cardinalities (`4` for Type 1 whenever
  `A` and `B` do not both lie on the `y = x` diagonal, and `2` unconditionally for Type 2) and
  bounding-box vertex-count preservation.
* `rotatable_minimal`: repaired `lem.rotatable-minimal` under `HasNoAxisParallelSides 0 A B`.
* `not_lem_rotatable_minimal_literal` and `not_lem_rotatable_minimal_collinear`: compiling
  counterexamples showing the necessity of `HasNoAxisParallelSides` for minimality (`N = 6`,
  `(0, 1), (1, 2)`) and of excluding the `y = x` symmetry diagonal `a₁ = a₂ ∧ b₁ = b₂` for Type 1
  cardinality `4` (`N = 6`, `(1, 1), (3, 3)`).

## Main declarations

* `Papers.arxiv_2308_13107.minimalCongruencySet_subset_originCongruencyClass`
* `Papers.arxiv_2308_13107.not_diag_of_not_collinear`
* `Papers.arxiv_2308_13107.card_minimalCongruencySet_eq_four_of_bb_two`
* `Papers.arxiv_2308_13107.card_minimalCongruencySet_eq_two_of_bb_three`
* `Papers.arxiv_2308_13107.rotatable_minimal`
* `Papers.arxiv_2308_13107.not_lem_rotatable_minimal_literal`
* `Papers.arxiv_2308_13107.not_lem_rotatable_minimal_collinear`

## Source correspondence

`DistinctTriangles.tex` (`arXiv:2308.13107v2`):
* `\label{lem.rotatable-minimal}` (lines 483–501): `rotatable_minimal`,
  `minimalCongruencySet_subset_originCongruencyClass`,
  `card_minimalCongruencySet_eq_four_of_bb_two`, `card_minimalCongruencySet_eq_two_of_bb_three`,
  `not_lem_rotatable_minimal_literal`, `not_lem_rotatable_minimal_collinear`.

## Formalization Notes

* `lem.rotatable-minimal`: requires `HasNoAxisParallelSides 0 A B` for `IsMinimalCongruencyClass`
  (`not_lem_rotatable_minimal_literal`), and Type 1 (`boundingBoxVertexCount = 2`) collapses from
  `4` to `2` when `A` and `B` both lie on `y = x` (`not_lem_rotatable_minimal_collinear`).
-/

public section

namespace Papers.arxiv_2308_13107

open scoped Real InnerProductSpace EuclideanGeometry

private lemma rotateOrigin_eq_real_mul_pi_div_two (k : ℤ) (P : Plane) :
    (k % 4 = 0 ∧ rotateOrigin (k * (Real.pi / 2)) P = P) ∨
    (k % 4 = 1 ∧ rotateOrigin (k * (Real.pi / 2)) P = pt (-P 1) (P 0)) ∨
    (k % 4 = 2 ∧ rotateOrigin (k * (Real.pi / 2)) P = -P) ∨
    (k % 4 = 3 ∧ rotateOrigin (k * (Real.pi / 2)) P = pt (P 1) (-P 0)) := by
  have hper : ∀ m : ℤ, rotateOrigin ((4 * m : ℤ) * (Real.pi / 2)) P = P := fun m ↦ by
    rw [rotateOrigin_def, show ((4 * m : ℤ) : ℝ) * (Real.pi / 2) = (m : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.Angle.intCast_mul_eq_zsmul, Real.Angle.coe_two_pi, zsmul_zero]
    simp
  have hadd : rotateOrigin (k * (Real.pi / 2)) P =
      rotateOrigin ((k % 4 : ℤ) * (Real.pi / 2)) P := by
    conv_lhs => rw [(Int.mul_ediv_add_emod k 4).symm]
    rw [show ((4 * (k / 4) + k % 4 : ℤ) : ℝ) * (Real.pi / 2) =
        ((k % 4 : ℤ) : ℝ) * (Real.pi / 2) + ((4 * (k / 4) : ℤ) : ℝ) * (Real.pi / 2) by
      push_cast; ring, rotateOrigin_add_angle, hper]
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h0 | h1 | h2 | h3
  · exact Or.inl ⟨h0, by rw [hadd, h0, Int.cast_zero, zero_mul, rotateOrigin_zero_angle]⟩
  · refine Or.inr (Or.inl ⟨h1, ?_⟩)
    rw [hadd, h1, Int.cast_one, one_mul, ← pt_eta P, rotateOrigin_pt, Real.cos_pi_div_two,
      Real.sin_pi_div_two]; simp
  · refine Or.inr (Or.inr (Or.inl ⟨h2, ?_⟩))
    rw [hadd, h2, Int.cast_ofNat, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, ← pt_eta P,
      rotateOrigin_pt, Real.cos_pi, Real.sin_pi]; simp [pt_neg]
  · refine Or.inr (Or.inr (Or.inr ⟨h3, ?_⟩))
    rw [hadd, h3, Int.cast_ofNat, show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
      rotateOrigin_add_angle, ← pt_eta P, rotateOrigin_pt, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp [rotateOrigin_pt, Real.cos_pi, Real.sin_pi]

private lemma linearIsometryEquiv_plane_eq_rotation_or_swap (L : Plane ≃ₗᵢ[ℝ] Plane) :
    (∃ θ : ℝ, ∀ P : Plane, L P = rotateOrigin θ P) ∨
      (∃ θ : ℝ, ∀ P : Plane, L P = rotateOrigin θ (swapCoords P)) := by
  let swapLin : Plane →ₗ[ℝ] Plane :=
    { toFun := swapCoords
      map_add' := swapCoords_add
      map_smul' := fun r P ↦ by rw [← pt_eta P]; simp [swapCoords_pt, pt_smul] }
  let S : Plane ≃ₗᵢ[ℝ] Plane := LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := swapLin, norm_map' := fun P ↦ by simp [swapLin] }
    swapLin (by ext P; simp [swapLin]) (by ext P; simp [swapLin])
  have hS_det : LinearMap.det S.toLinearMap = -1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b]
    have hm : LinearMap.toMatrix b b S.toLinearMap = Matrix.of ![![0, 1], ![1, 0]] := by
      ext i j; rw [LinearMap.toMatrix_apply]
      change (swapCoords (EuclideanSpace.basisFun (Fin 2) ℝ j)) i = _
      fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]
    rw [hm, Matrix.det_fin_two]; norm_num
  have hne : LinearMap.det L.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]; exact (L.toLinearEquiv.det : ℝˣ).ne_zero
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · right
    have hdet : 0 < LinearMap.det (S.trans L).toLinearMap := by
      rw [show (S.trans L).toLinearMap = L.toLinearMap ∘ₗ S.toLinearMap from rfl,
        LinearMap.det_comp, hS_det]; linarith
    obtain ⟨θ, hθ⟩ :=
      EuclideanGeometry.stdPlaneOrientation.exists_linearIsometryEquiv_eq_of_det_pos
        (f := S.trans L) hdet
    induction θ using Real.Angle.induction_on with | _ t =>
    refine ⟨t, fun P ↦ ?_⟩
    have happ := congrArg (fun f : Plane ≃ₗᵢ[ℝ] Plane ↦ f (S P)) hθ
    have hSS : S (S P) = P := swapCoords_swapCoords P
    simp only [LinearIsometryEquiv.trans_apply, hSS] at happ
    rw [happ, rotateOrigin_def]; rfl
  · left
    obtain ⟨θ, hθ⟩ :=
      EuclideanGeometry.stdPlaneOrientation.exists_linearIsometryEquiv_eq_of_det_pos
        (f := L) hpos
    induction θ using Real.Angle.induction_on with | _ t =>
    exact ⟨t, fun P ↦ by rw [hθ, rotateOrigin_def]⟩

private lemma not_isTriRotatable_of_swapCoords {A B : Plane} (h : ¬ IsTriRotatable A B) :
    ¬ IsTriRotatable (swapCoords A) (swapCoords B) := by
  intro hrot; rw [isTriRotatable_iff] at hrot
  rcases hrot with ⟨θ, hnq, htri⟩
  rw [isTriRotatableBy_iff, isPointRotatableBy_iff, isPointRotatableBy_iff] at htri
  rcases htri with ⟨⟨hLA, hrA⟩, ⟨hLB, hrB⟩⟩
  apply h; rw [isTriRotatable_iff]
  refine ⟨-θ, ?_, ?_⟩
  · rw [isNonQuadrantalAngle_iff] at hnq ⊢
    intro k hk; exact hnq (-k) (by push_cast; linarith)
  have hswap_neg : ∀ P : Plane,
      rotateOrigin (-θ) P = swapCoords (rotateOrigin θ (swapCoords P)) := fun P ↦ by
    rw [← pt_eta P, swapCoords_pt, rotateOrigin_pt, rotateOrigin_pt, swapCoords_pt, Real.cos_neg,
      Real.sin_neg]
    congr 1 <;> ring
  rw [isTriRotatableBy_iff, isPointRotatableBy_iff, isPointRotatableBy_iff]
  exact ⟨⟨by simpa using hLA.swapCoords, by rw [hswap_neg]; exact hrA.swapCoords⟩,
    ⟨by simpa using hLB.swapCoords, by rw [hswap_neg]; exact hrB.swapCoords⟩⟩

private lemma swapCoords_mem_gridPoints {N : ℕ} {P : Plane} (hP : P ∈ gridPoints N) :
    swapCoords P ∈ gridPoints N := by
  rcases mem_gridPoints_iff.mp hP with ⟨a, b, ha0, haN, hb0, hbN, rfl⟩
  exact mem_gridPoints_iff.mpr ⟨b, a, hb0, hbN, ha0, haN, by simp⟩

private lemma hasNoAxisParallelSides_swapCoords {A B : Plane}
    (hno : HasNoAxisParallelSides 0 A B) :
    HasNoAxisParallelSides 0 (swapCoords A) (swapCoords B) := by
  rw [hasNoAxisParallelSides_iff] at hno ⊢
  rcases hno with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨by simpa using h2, by simpa using h1, by simpa using h4, by simpa using h3,
    by simpa using h6, by simpa using h5⟩

private lemma first_quadrant_of_mem_gridPoints {N : ℕ} {P : Plane} (hP : P ∈ gridPoints N) :
    0 ≤ P 0 ∧ 0 ≤ P 1 := by
  rcases mem_gridPoints_iff.mp hP with ⟨a, b, ha0, _, hb0, _, rfl⟩
  exact ⟨by simpa using (by exact_mod_cast ha0 : (0 : ℝ) ≤ a),
    by simpa using (by exact_mod_cast hb0 : (0 : ℝ) ≤ b)⟩

private lemma rot_quadrantal_pos_iff {P Q : Plane} (hPx : 0 < P 0) (hPy : 0 < P 1)
    (hQ0 : 0 ≤ Q 0) (hQ1 : 0 ≤ Q 1) (k : ℤ)
    (hrot : Q = rotateOrigin (k * (Real.pi / 2)) P) : k % 4 = 0 ∧ Q = P := by
  rcases rotateOrigin_eq_real_mul_pi_div_two k P with
    ⟨hk, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨hk, hrot.trans h⟩
  · have : Q 0 = -P 1 := by rw [hrot, h, pt_apply_zero]
    linarith
  · have : Q 0 = -P 0 := by rw [hrot, h, PiLp.neg_apply]
    linarith
  · have : Q 1 = -P 0 := by rw [hrot, h, pt_apply_one]
    linarith

private lemma rot_quadrantal_neg_eq_two {P X : Plane} (hPx : 0 < P 0) (hPy : 0 < P 1)
    (hX0 : 0 ≤ X 0) (hX1 : 0 ≤ X 1) (k : ℤ)
    (hrot : -X = rotateOrigin (k * (Real.pi / 2)) P) : k % 4 = 2 ∧ X = P := by
  rcases rotateOrigin_eq_real_mul_pi_div_two k P with
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨hk, h⟩ | ⟨_, h⟩
  · have : (-X) 0 = P 0 := by rw [hrot, h]
    simp only [PiLp.neg_apply] at this; linarith
  · have : (-X) 1 = P 0 := by rw [hrot, h, pt_apply_one]
    simp only [PiLp.neg_apply] at this; linarith
  · exact ⟨hk, by have hneg := hrot.trans h; simpa using congrArg (-·) hneg⟩
  · have : (-X) 0 = P 1 := by rw [hrot, h, pt_apply_zero]
    simp only [PiLp.neg_apply] at this; linarith

private lemma rot_quadrantal_same_quadrant {A B U V : Plane}
    (hAx : 0 < A 0) (hAy : 0 < A 1) (hBx : 0 < B 0) (hBy : 0 < B 1)
    (hU0 : 0 ≤ U 0) (hU1 : 0 ≤ U 1) (hV0 : 0 ≤ V 0) (hV1 : 0 ≤ V 1)
    (hrot : ¬ IsTriRotatable A B) (hLA : IsLatticePoint A) (hLB : IsLatticePoint B)
    (hLU : IsLatticePoint U) (hLV : IsLatticePoint V)
    (e : Plane ≃ₗᵢ[ℝ] Plane) (heU : e A = U) (heV : e B = V) :
    (U = A ∧ V = B) ∨ (U = swapCoords A ∧ V = swapCoords B) := by
  rcases linearIsometryEquiv_plane_eq_rotation_or_swap e with ⟨θ, hθ⟩ | ⟨θ, hθ⟩
  · have htri : IsTriRotatableBy θ A B := isTriRotatableBy_iff.mpr
      ⟨isPointRotatableBy_iff.mpr ⟨hLA, by rw [← hθ, heU]; exact hLU⟩,
       isPointRotatableBy_iff.mpr ⟨hLB, by rw [← hθ, heV]; exact hLV⟩⟩
    have hq : ¬ IsNonQuadrantalAngle θ := fun hnq ↦ hrot (isTriRotatable_iff.mpr ⟨θ, hnq, htri⟩)
    simp only [isNonQuadrantalAngle_iff, not_forall, not_not] at hq
    obtain ⟨k, rfl⟩ := hq
    exact Or.inl ⟨(rot_quadrantal_pos_iff hAx hAy hU0 hU1 k (by rw [← heU, hθ])).2,
      (rot_quadrantal_pos_iff hBx hBy hV0 hV1 k (by rw [← heV, hθ])).2⟩
  · have htri : IsTriRotatableBy θ (swapCoords A) (swapCoords B) := isTriRotatableBy_iff.mpr
      ⟨isPointRotatableBy_iff.mpr ⟨hLA.swapCoords, by rw [← hθ, heU]; exact hLU⟩,
       isPointRotatableBy_iff.mpr ⟨hLB.swapCoords, by rw [← hθ, heV]; exact hLV⟩⟩
    have hq : ¬ IsNonQuadrantalAngle θ := fun hnq ↦
      not_isTriRotatable_of_swapCoords hrot (isTriRotatable_iff.mpr ⟨θ, hnq, htri⟩)
    simp only [isNonQuadrantalAngle_iff, not_forall, not_not] at hq
    obtain ⟨k, rfl⟩ := hq
    exact Or.inr ⟨(rot_quadrantal_pos_iff (by simpa using hAy) (by simpa using hAx) hU0 hU1 k
      (by rw [← heU, hθ])).2, (rot_quadrantal_pos_iff (by simpa using hBy) (by simpa using hBx)
      hV0 hV1 k (by rw [← heV, hθ])).2⟩

private lemma originGridTriangles_mem_of_gridPoints {N : ℕ} {U V : Plane}
    (hU : U ∈ gridPoints N) (hV : V ∈ gridPoints N)
    (h0U : (0 : Plane) ≠ U) (hUV : U ≠ V) (hV0 : V ≠ 0) :
    {0, U, V} ∈ originGridTriangles N := by
  refine mem_originGridTriangles_iff.mpr ⟨?_, by simp, ?_⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rw [gridSet_def, Finset.mem_coe]
    rcases hx with rfl | rfl | rfl
    · rcases mem_gridPoints_iff.mp hU with ⟨a, _, ha0, haN, _⟩
      exact mem_gridPoints_iff.mpr ⟨0, 0, le_rfl, lt_of_le_of_lt ha0 haN, le_rfl,
        lt_of_le_of_lt ha0 haN, by simp⟩
    · exact hU
    · exact hV
  · rw [Finset.card_insert_of_notMem (by simp [h0U, hV0.symm]), Finset.card_pair hUV]

private lemma sub_mem_gridPoints_of_type_one {N : ℕ} {P Q : Plane}
    (hP : P ∈ gridPoints N) (hQ : Q ∈ gridPoints N) (hQP0 : Q 0 < P 0) (hQP1 : Q 1 < P 1) :
    P - Q ∈ gridPoints N := by
  rcases mem_gridPoints_iff.mp hP with ⟨p₁, p₂, hp₁0, hp₁N, hp₂0, hp₂N, rfl⟩
  rcases mem_gridPoints_iff.mp hQ with ⟨q₁, q₂, hq₁0, hq₁N, hq₂0, hq₂N, rfl⟩
  have h1 : q₁ < p₁ := by exact_mod_cast (by simpa using hQP0)
  have h2 : q₂ < p₂ := by exact_mod_cast (by simpa using hQP1)
  exact mem_gridPoints_iff.mpr ⟨p₁ - q₁, p₂ - q₂, by omega, by omega, by omega, by omega, by simp⟩

/-- Unconditional lower inclusion `minimalCongruencySet A B ⊆ originCongruencyClass N A B` for
any scalene grid triangle `{0, A, B}` in `gridPoints N` with no axis-parallel sides. -/
theorem minimalCongruencySet_subset_originCongruencyClass {N : ℕ} {A B : Plane}
    (hA : A ∈ gridPoints N) (hB : B ∈ gridPoints N)
    (hscal : IsScaleneTriangle 0 A B) (hno : HasNoAxisParallelSides 0 A B) :
    minimalCongruencySet A B ⊆ originCongruencyClass N A B := by
  have hpair : ∀ P Q : Plane, P ∈ gridPoints N → Q ∈ gridPoints N →
      (0 : Plane) ≠ P → P ≠ Q → Q ≠ 0 →
      ∀ T ∈ ({{0, P, Q}, {0, swapCoords P, swapCoords Q}} : Finset (Finset Plane)),
        T ∈ originGridTriangles N := by
    intro P Q hP hQ h0P hPQ hQ0 T hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact originGridTriangles_mem_of_gridPoints hP hQ h0P hPQ hQ0
    · rw [Finset.mem_singleton.mp hT]
      exact originGridTriangles_mem_of_gridPoints (swapCoords_mem_gridPoints hP)
        (swapCoords_mem_gridPoints hQ) (fun h ↦ h0P (swapCoords_injective (by simpa using h)))
        (fun h ↦ hPQ (swapCoords_injective h))
        (fun h ↦ hQ0 (swapCoords_injective (by simpa using h)))
  have htype1 : ∀ P Q : Plane, P ∈ gridPoints N → Q ∈ gridPoints N →
      (0 : Plane) ≠ P → P ≠ Q → Q ≠ 0 → Q 0 < P 0 → Q 1 < P 1 →
      ∀ T ∈ ({{0, P, Q}, {0, swapCoords P, swapCoords Q},
          {0, P, P - Q}, {0, swapCoords P, swapCoords (P - Q)}} : Finset (Finset Plane)),
        T ∈ originGridTriangles N := by
    intro P Q hP hQ h0P hPQ hQ0 hQP0 hQP1 T hT
    have hsub := sub_mem_gridPoints_of_type_one hP hQ hQP0 hQP1
    have hPsub : P ≠ P - Q := fun h ↦ hQ0 (by
      have h' := congrArg (P - ·) h; simpa [sub_sub_cancel, sub_self] using h'.symm)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact hpair P Q hP hQ h0P hPQ hQ0 _ (by simp)
    · exact hpair P Q hP hQ h0P hPQ hQ0 _ (by simp)
    · exact hpair P (P - Q) hP hsub h0P hPsub (sub_ne_zero.mpr hPQ) _ (by simp)
    · exact hpair P (P - Q) hP hsub h0P hPsub (sub_ne_zero.mpr hPQ) _ (by simp)
  have hscal' := isScaleneTriangle_iff.mp hscal
  have hno' := hasNoAxisParallelSides_iff.mp hno
  have hAnn := first_quadrant_of_mem_gridPoints hA
  have hBnn := first_quadrant_of_mem_gridPoints hB
  intro T hT
  refine mem_originCongruencyClass_iff.mpr ⟨?_, areCongruent_of_mem_minimalCongruencySet hT⟩
  by_cases hbb : boundingBoxVertexCount ({0, A, B} : Finset Plane) = 2
  · rcases (boundingBoxVertexCount_eq_two_iff hAnn.1 hAnn.2 hBnn.1 hBnn.2 hno).mp hbb with
      ⟨hBA0, hBA1⟩ | ⟨hAB0, hAB1⟩
    · have hB0 : 0 < B 0 := lt_of_le_of_ne hBnn.1 (by simpa using hno'.2.2.2.2.1.symm)
      have hB1 : 0 < B 1 := lt_of_le_of_ne hBnn.2 (by simpa using hno'.2.2.2.2.2.symm)
      rw [minimalCongruencySet_of_type_one hB0 hBA0 hB1 hBA1] at hT
      exact htype1 A B hA hB hscal'.1 hscal'.2.1 hscal'.2.2.1 hBA0 hBA1 T hT
    · have hA0 : 0 < A 0 := lt_of_le_of_ne hAnn.1 (by simpa using hno'.1)
      have hA1 : 0 < A 1 := lt_of_le_of_ne hAnn.2 (by simpa using hno'.2.1)
      rw [minimalCongruencySet_comm, minimalCongruencySet_of_type_one hA0 hAB0 hA1 hAB1] at hT
      exact htype1 B A hB hA hscal'.2.2.1.symm hscal'.2.1.symm hscal'.1.symm hAB0 hAB1 T hT
  · rw [minimalCongruencySet_def] at hT; simp only [hbb, ↓reduceIte] at hT
    exact hpair A B hA hB hscal'.1 hscal'.2.1 hscal'.2.2.1 T hT

private lemma swapCoords_ne_self_of_not_collinear_and_on_diag {A B : Plane}
    (hnc : ¬ Collinear ℝ ({0, A, B} : Set Plane)) (hA : swapCoords A = A) :
    swapCoords B ≠ B := by
  intro hB; apply hnc
  have hAeq : A = (A 0) • pt 1 1 :=
    plane_ext (by simp) (by simp [(congrArg (· 0) hA).symm.trans (swapCoords_apply_zero A)])
  have hBeq : B = (B 0) • pt 1 1 :=
    plane_ext (by simp) (by simp [(congrArg (· 0) hB).symm.trans (swapCoords_apply_zero B)])
  refine (collinear_iff_exists_forall_eq_smul_vadd ({0, A, B} : Set Plane)).mpr
    ⟨0, pt 1 1, fun p hp ↦ ?_⟩
  rcases hp with hp0 | hpA | hpB
  · rw [hp0]; exact ⟨0, by simp⟩
  · rw [hpA]; exact ⟨A 0, by simpa using hAeq⟩
  · rw [hpB]; exact ⟨B 0, by simpa using hBeq⟩

/-- Non-collinearity of `{0, A, B}` implies at least one of `A, B` lies off the `y = x`
diagonal. -/
theorem not_diag_of_not_collinear {A B : Plane} (hnc : ¬ Collinear ℝ ({0, A, B} : Set Plane)) :
    A 0 ≠ A 1 ∨ B 0 ≠ B 1 := by
  by_contra h
  push Not at h
  have hA : swapCoords A = A := plane_ext (by simp [h.1]) (by simp [h.1])
  have hB : swapCoords B = B := plane_ext (by simp [h.2]) (by simp [h.2])
  exact swapCoords_ne_self_of_not_collinear_and_on_diag hnc hA hB

private lemma triple_eq_iff_of_scalene {P Q U V : Plane} (hscal : IsScaleneTriangle 0 P Q)
    (heq : ({0, P, Q} : Finset Plane) = {0, U, V}) :
    (P = U ∧ Q = V) ∨ (P = V ∧ Q = U) := by
  have hscal' := isScaleneTriangle_iff.mp hscal
  have hset : ({0, P, Q} : Set Plane) = {0, U, V} := by
    simpa using congrArg (fun S : Finset Plane ↦ (S : Set Plane)) heq
  have hPmem : P ∈ ({0, U, V} : Set Plane) := by rw [← hset]; simp
  have hQmem : Q ∈ ({0, U, V} : Set Plane) := by rw [← hset]; simp
  rcases hPmem with rfl | rfl | rfl
  · exact absurd rfl hscal'.1
  · rcases hQmem with rfl | rfl | rfl
    · exact absurd rfl hscal'.2.2.1
    · exact absurd rfl hscal'.2.1
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases hQmem with rfl | rfl | rfl
    · exact absurd rfl hscal'.2.2.1
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hscal'.2.1

private lemma triple_ne_swapCoords {P Q : Plane} (hscal : IsScaleneTriangle 0 P Q)
    (hdiag : P 0 ≠ P 1 ∨ Q 0 ≠ Q 1) :
    ({0, P, Q} : Finset Plane) ≠ {0, swapCoords P, swapCoords Q} := by
  intro heq
  have hd : dist (0 : Plane) P ≠ dist 0 Q := by
    simpa [dist_comm] using (isScaleneTriangle_iff.mp hscal).2.2.2.2.2.symm
  rcases triple_eq_iff_of_scalene hscal heq with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · have hP01 : P 0 = P 1 := (congrArg (· 0) hP).trans (swapCoords_apply_zero P)
    have hQ01 : Q 0 = Q 1 := (congrArg (· 0) hQ).trans (swapCoords_apply_zero Q)
    rcases hdiag with h | h
    · exact h hP01
    · exact h hQ01
  · exact hd (by rw [hP]; simp)

private lemma triple_ne_of_dist_zero_ne {P Q U V : Plane} (hP : P ≠ 0)
    (hPU : dist (0 : Plane) P ≠ dist 0 U) (hPV : dist (0 : Plane) P ≠ dist 0 V) :
    ({0, P, Q} : Finset Plane) ≠ {0, U, V} := by
  intro heq
  have hm : P ∈ ({0, U, V} : Finset Plane) := by rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact hP rfl
  · exact hPU rfl
  · exact hPV rfl

private lemma card_minimalCongruencySet_of_type_one_ordered {A B : Plane}
    (hscal : IsScaleneTriangle 0 A B) (hdiag : A 0 ≠ A 1 ∨ B 0 ≠ B 1)
    (hA0 : 0 ≤ A 0) (hA1 : 0 ≤ A 1)
    (hB0 : 0 < B 0) (hBA0 : B 0 < A 0) (hB1 : 0 < B 1) (hBA1 : B 1 < A 1) :
    (minimalCongruencySet A B).card = 4 ∧
      ∀ T ∈ minimalCongruencySet A B, boundingBoxVertexCount T = 2 := by
  have hno : HasNoAxisParallelSides 0 A B := by
    rw [hasNoAxisParallelSides_iff]; simp only [PiLp.zero_apply]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hm := minimalCongruencySet_of_type_one hB0 hBA0 hB1 hBA1
  have hscal' := isScaleneTriangle_iff.mp hscal
  have hdistBA : dist (0 : Plane) B ≠ dist 0 A := by
    simpa [dist_comm] using hscal'.2.2.2.2.2
  have hdistBsub : dist (0 : Plane) B ≠ dist 0 (A - B) := by
    simpa [dist_eq_norm, dist_comm, norm_sub_rev] using hscal'.2.2.2.2.1.symm
  have hdistAsub : dist (0 : Plane) A ≠ dist 0 (A - B) := by
    simpa [dist_eq_norm, dist_comm, norm_sub_rev] using hscal'.2.2.2.1
  have hswapB_ne : swapCoords B ≠ 0 :=
    fun h ↦ hscal'.2.2.1 (swapCoords_injective (by simpa using h))
  have hdz : ∀ P : Plane, dist (0 : Plane) (swapCoords P) = dist 0 P := fun P ↦ by simp
  have hne12 : ({0, A, B} : Finset Plane) ≠ {0, swapCoords A, swapCoords B} :=
    triple_ne_swapCoords hscal hdiag
  have hne13 : ({0, A, B} : Finset Plane) ≠ {0, A, A - B} := by
    rw [Finset.pair_comm A B, Finset.pair_comm A (A - B)]
    exact triple_ne_of_dist_zero_ne hscal'.2.2.1 hdistBsub hdistBA
  have hne14 : ({0, A, B} : Finset Plane) ≠ {0, swapCoords A, swapCoords (A - B)} := by
    rw [Finset.pair_comm A B]
    exact triple_ne_of_dist_zero_ne hscal'.2.2.1
      (by rw [hdz]; exact hdistBA) (by rw [hdz]; exact hdistBsub)
  have hne23 : ({0, swapCoords A, swapCoords B} : Finset Plane) ≠ {0, A, A - B} := by
    rw [Finset.pair_comm (swapCoords A) (swapCoords B)]
    exact triple_ne_of_dist_zero_ne hswapB_ne
      (by rw [hdz]; exact hdistBA) (by rw [hdz]; exact hdistBsub)
  have hne24 : ({0, swapCoords A, swapCoords B} : Finset Plane) ≠
      {0, swapCoords A, swapCoords (A - B)} := by
    rw [Finset.pair_comm (swapCoords A) (swapCoords B),
      Finset.pair_comm (swapCoords A) (swapCoords (A - B))]
    exact triple_ne_of_dist_zero_ne hswapB_ne
      (by simp_rw [hdz]; exact hdistBsub) (by simp_rw [hdz]; exact hdistBA)
  have hne34 : ({0, A, A - B} : Finset Plane) ≠ {0, swapCoords A, swapCoords (A - B)} := by
    refine triple_ne_swapCoords ?_ ?_
    · rw [isScaleneTriangle_iff]
      have hAsub : A ≠ A - B := fun h ↦ hscal'.2.2.1 (by
        have h' := congrArg (A - ·) h; simpa [sub_sub_cancel, sub_self] using h'.symm)
      refine ⟨hscal'.1, hAsub, sub_ne_zero.mpr hscal'.2.1, ?_, ?_, ?_⟩
      · simpa [dist_eq_norm, norm_sub_rev] using hdistBA.symm
      · simpa [dist_eq_norm, norm_sub_rev] using hdistBsub
      · simpa [dist_eq_norm, dist_comm, norm_sub_rev] using hdistAsub.symm
    · by_cases hA : A 0 = A 1
      · rcases hdiag with h | h
        · exact absurd hA h
        · exact Or.inr fun hsub ↦ h (by simp only [PiLp.sub_apply] at hsub; linarith)
      · exact Or.inl hA
  refine ⟨?_, ?_⟩
  · rw [hm, Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne12, hne13, hne14⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne23, hne24⟩),
      Finset.card_insert_of_notMem (Finset.mem_singleton.not.mpr hne34), Finset.card_singleton]
  · intro T hT; rw [hm] at hT
    have hno_s := hasNoAxisParallelSides_swapCoords hno
    have hno_sub : HasNoAxisParallelSides 0 A (A - B) := by
      rw [hasNoAxisParallelSides_iff]; simp only [PiLp.zero_apply, PiLp.sub_apply]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hno_ssub := hasNoAxisParallelSides_swapCoords hno_sub
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact (boundingBoxVertexCount_eq_two_iff hA0 hA1 hB0.le hB1.le hno).mpr
        (Or.inl ⟨hBA0, hBA1⟩)
    · rcases Finset.mem_insert.mp hT with rfl | hT
      · exact (boundingBoxVertexCount_eq_two_iff (by simpa using hA1) (by simpa using hA0)
          (by simpa using hB1.le) (by simpa using hB0.le) hno_s).mpr
          (Or.inl ⟨by simpa using hBA1, by simpa using hBA0⟩)
      · rcases Finset.mem_insert.mp hT with rfl | hT
        · exact (boundingBoxVertexCount_eq_two_iff hA0 hA1
            (by simp only [PiLp.sub_apply]; linarith)
            (by simp only [PiLp.sub_apply]; linarith) hno_sub).mpr
            (Or.inl ⟨by simp only [PiLp.sub_apply, sub_lt_self_iff]; exact hB0,
              by simp only [PiLp.sub_apply, sub_lt_self_iff]; exact hB1⟩)
        · rw [Finset.mem_singleton.mp hT]
          exact (boundingBoxVertexCount_eq_two_iff (by simpa using hA1) (by simpa using hA0)
            (by simp only [swapCoords_sub, PiLp.sub_apply, swapCoords_apply_zero]; linarith)
            (by simp only [swapCoords_sub, PiLp.sub_apply, swapCoords_apply_one]; linarith)
            hno_ssub).mpr
            (Or.inl ⟨by simp only [swapCoords_sub, PiLp.sub_apply, swapCoords_apply_zero,
                sub_lt_self_iff]; exact hB1,
              by simp only [swapCoords_sub, PiLp.sub_apply, swapCoords_apply_one,
                sub_lt_self_iff]; exact hB0⟩)

/-- Exact Type 1 cardinality (`4`) and bounding-box vertex count (`2`) preservation for
`minimalCongruencySet A B` when `A` and `B` do not both lie on the `y = x` diagonal. -/
theorem card_minimalCongruencySet_eq_four_of_bb_two {A B : Plane}
    (hscal : IsScaleneTriangle 0 A B) (hdiag : A 0 ≠ A 1 ∨ B 0 ≠ B 1)
    (hno : HasNoAxisParallelSides 0 A B) (hA0 : 0 ≤ A 0) (hA1 : 0 ≤ A 1)
    (hB0 : 0 ≤ B 0) (hB1 : 0 ≤ B 1)
    (hbb : boundingBoxVertexCount ({0, A, B} : Finset Plane) = 2) :
    (minimalCongruencySet A B).card = 4 ∧
      ∀ T ∈ minimalCongruencySet A B, boundingBoxVertexCount T = 2 := by
  have hno' := hasNoAxisParallelSides_iff.mp hno
  rcases (boundingBoxVertexCount_eq_two_iff hA0 hA1 hB0 hB1 hno).mp hbb with
    ⟨hBA0, hBA1⟩ | ⟨hAB0, hAB1⟩
  · exact card_minimalCongruencySet_of_type_one_ordered hscal hdiag hA0 hA1
      (lt_of_le_of_ne hB0 (by simpa using hno'.2.2.2.2.1.symm)) hBA0
      (lt_of_le_of_ne hB1 (by simpa using hno'.2.2.2.2.2.symm)) hBA1
  · have h := isScaleneTriangle_iff.mp hscal
    have hscal_sym : IsScaleneTriangle 0 B A := isScaleneTriangle_iff.mpr
      ⟨h.2.2.1.symm, h.2.1.symm, h.1.symm, by simpa [dist_comm] using h.2.2.2.2.1.symm,
        by simpa [dist_comm] using h.2.2.2.1.symm, by simpa [dist_comm] using h.2.2.2.2.2.symm⟩
    rw [minimalCongruencySet_comm]
    exact card_minimalCongruencySet_of_type_one_ordered hscal_sym hdiag.symm hB0 hB1
      (lt_of_le_of_ne hA0 (by simpa using hno'.1)) hAB0
      (lt_of_le_of_ne hA1 (by simpa using hno'.2.1)) hAB1

/-- Exact Type 2 cardinality (`2`) and bounding-box vertex count (`3`) preservation for
`minimalCongruencySet A B` (requiring no non-collinearity hypothesis). -/
theorem card_minimalCongruencySet_eq_two_of_bb_three {A B : Plane}
    (hscal : IsScaleneTriangle 0 A B)
    (hno : HasNoAxisParallelSides 0 A B) (hA0 : 0 ≤ A 0) (hA1 : 0 ≤ A 1)
    (hB0 : 0 ≤ B 0) (hB1 : 0 ≤ B 1)
    (hbb : boundingBoxVertexCount ({0, A, B} : Finset Plane) = 3) :
    (minimalCongruencySet A B).card = 2 ∧
      ∀ T ∈ minimalCongruencySet A B, boundingBoxVertexCount T = 3 := by
  have hc := (boundingBoxVertexCount_eq_three_iff hA0 hA1 hB0 hB1 hno).mp hbb
  have hdiag : A 0 ≠ A 1 ∨ B 0 ≠ B 1 := by
    by_contra h; push Not at h
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hne2 : boundingBoxVertexCount ({0, A, B} : Finset Plane) ≠ 2 := by omega
  have hdef : minimalCongruencySet A B = {{0, A, B}, {0, swapCoords A, swapCoords B}} := by
    rw [minimalCongruencySet_def]; simp only [hne2, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · rw [hdef, Finset.card_pair (triple_ne_swapCoords hscal hdiag)]
  · intro T hT; rw [hdef] at hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact hbb
    · rw [Finset.mem_singleton.mp hT]
      refine (boundingBoxVertexCount_eq_three_iff (by simpa using hA1) (by simpa using hA0)
        (by simpa using hB1) (by simpa using hB0) (hasNoAxisParallelSides_swapCoords hno)).mpr ?_
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by simpa using h2, by simpa using h1⟩
      · exact Or.inl ⟨by simpa using h2, by simpa using h1⟩

private lemma shift_origin_rot_quad_aux {Q₁ Q₂ X Y : Plane}
    (hQ1x : 0 < Q₁ 0) (hQ1y : 0 < Q₁ 1) (hX0 : 0 ≤ X 0) (hX1 : 0 ≤ X 1)
    (hrot : ¬ IsTriRotatable Q₁ Q₂) (hLQ1 : IsLatticePoint Q₁) (hLQ2 : IsLatticePoint Q₂)
    (hLX : IsLatticePoint X) (hLY : IsLatticePoint Y) (θ : ℝ)
    (hr1 : rotateOrigin θ Q₁ = -X) (hr2 : rotateOrigin θ Q₂ = Y - X)
    (hr12 : rotateOrigin θ (Q₁ - Q₂) = -Y) : X = Q₁ ∧ Y = Q₁ - Q₂ := by
  have htri : IsTriRotatableBy θ Q₁ Q₂ := isTriRotatableBy_iff.mpr
    ⟨isPointRotatableBy_iff.mpr ⟨hLQ1, by rw [hr1]; exact hLX.neg⟩,
     isPointRotatableBy_iff.mpr ⟨hLQ2, by rw [hr2]; exact hLY.sub hLX⟩⟩
  have hq : ¬ IsNonQuadrantalAngle θ := fun hnq ↦ hrot (isTriRotatable_iff.mpr ⟨θ, hnq, htri⟩)
  simp only [isNonQuadrantalAngle_iff, not_forall, not_not] at hq
  obtain ⟨k, rfl⟩ := hq
  obtain ⟨hk2, hX_eq⟩ := rot_quadrantal_neg_eq_two hQ1x hQ1y hX0 hX1 k hr1.symm
  rcases rotateOrigin_eq_real_mul_pi_div_two k (Q₁ - Q₂) with
    ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, hr⟩ | ⟨hk, _⟩
  · omega
  · omega
  · exact ⟨hX_eq, by simpa using congrArg (-·) (hr12.symm.trans hr)⟩
  · omega

private lemma shift_origin_rotatable_case {N : ℕ} {A B : Plane}
    (hA : A ∈ gridPoints N) (hB : B ∈ gridPoints N) (hno : HasNoAxisParallelSides 0 A B)
    (hrot : ¬ IsTriRotatable A B) {P₁ P₂ X Y : Plane}
    (hP : (P₁ = A ∧ P₂ = B) ∨ (P₁ = B ∧ P₂ = A))
    (hX : X ∈ gridPoints N) (hY : Y ∈ gridPoints N)
    (e : Plane ≃ᵃⁱ[ℝ] Plane) (he0 : e 0 = X) (he1 : e P₁ = 0) (he2 : e P₂ = Y) :
    {0, X, Y} ∈ minimalCongruencySet A B := by
  have hP₁ : P₁ ∈ gridPoints N := by rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hP₂ : P₂ ∈ gridPoints N := by rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hPno : HasNoAxisParallelSides 0 P₁ P₂ := by
    rw [hasNoAxisParallelSides_iff] at hno ⊢
    rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hno
    · exact ⟨hno.2.2.2.2.1.symm, hno.2.2.2.2.2.symm, hno.2.2.1.symm, hno.2.2.2.1.symm,
        hno.1.symm, hno.2.1.symm⟩
  have hProt : ¬ IsTriRotatable P₁ P₂ := by
    rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hrot
    · intro h; apply hrot; rw [isTriRotatable_iff] at h ⊢
      rcases h with ⟨θ, hnq, htri⟩; rw [isTriRotatableBy_iff] at htri
      exact ⟨θ, hnq, isTriRotatableBy_iff.mpr ⟨htri.2, htri.1⟩⟩
  have hPno' := hasNoAxisParallelSides_iff.mp hPno
  have hP1nn := first_quadrant_of_mem_gridPoints hP₁
  have hP2nn := first_quadrant_of_mem_gridPoints hP₂
  have hXnn := first_quadrant_of_mem_gridPoints hX
  have hYnn := first_quadrant_of_mem_gridPoints hY
  have hP1x : 0 < P₁ 0 := lt_of_le_of_ne hP1nn.1 (by simpa using hPno'.1)
  have hP1y : 0 < P₁ 1 := lt_of_le_of_ne hP1nn.2 (by simpa using hPno'.2.1)
  have hP2x : 0 < P₂ 0 := lt_of_le_of_ne hP2nn.1 (by simpa using hPno'.2.2.2.2.1.symm)
  have hP2y : 0 < P₂ 1 := lt_of_le_of_ne hP2nn.2 (by simpa using hPno'.2.2.2.2.2.symm)
  have hLP₁ := isLatticePoint_of_mem_gridPoints hP₁
  have hLP₂ := isLatticePoint_of_mem_gridPoints hP₂
  have hLX := isLatticePoint_of_mem_gridPoints hX
  have hLY := isLatticePoint_of_mem_gridPoints hY
  let L := e.linearIsometryEquiv
  have hLP1 : L P₁ = -X := by
    have hv := e.map_vsub P₁ (0 : Plane)
    rw [he1, he0, vsub_eq_sub, vsub_eq_sub, zero_sub, sub_zero] at hv; exact hv
  have hLP2 : L P₂ = Y - X := by
    have hv := e.map_vsub P₂ (0 : Plane)
    rw [he2, he0, vsub_eq_sub, vsub_eq_sub, sub_zero] at hv; exact hv
  have hLP12 : L (P₁ - P₂) = -Y := by
    have hv := e.map_vsub P₁ P₂
    rw [he1, he2, vsub_eq_sub, vsub_eq_sub, zero_sub] at hv; exact hv
  have hXY_eq : (X = P₁ ∧ Y = P₁ - P₂) ∨
      (X = swapCoords P₁ ∧ Y = swapCoords (P₁ - P₂)) := by
    rcases linearIsometryEquiv_plane_eq_rotation_or_swap L with ⟨θ, hθ⟩ | ⟨θ, hθ⟩
    · exact Or.inl (shift_origin_rot_quad_aux hP1x hP1y hXnn.1 hXnn.2 hProt hLP₁ hLP₂ hLX hLY θ
        (by rw [← hθ, hLP1]) (by rw [← hθ, hLP2]) (by rw [← hθ, hLP12]))
    · obtain ⟨hX', hY'⟩ := shift_origin_rot_quad_aux (by simpa using hP1y)
        (by simpa using hP1x) hXnn.1 hXnn.2 (not_isTriRotatable_of_swapCoords hProt)
        hLP₁.swapCoords hLP₂.swapCoords hLX hLY θ (by rw [← hθ, hLP1]) (by rw [← hθ, hLP2])
        (by rw [← swapCoords_sub, ← hθ, hLP12])
      exact Or.inr ⟨hX', by simpa [swapCoords_sub] using hY'⟩
  have hXY_rel : P₂ 0 < P₁ 0 ∧ P₂ 1 < P₁ 1 := by
    rcases hXY_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨lt_of_le_of_ne (by simpa [PiLp.sub_apply] using hYnn.1)
          (by simpa [sub_ne_zero] using hPno'.2.2.1.symm),
        lt_of_le_of_ne (by simpa [PiLp.sub_apply] using hYnn.2)
          (by simpa [sub_ne_zero] using hPno'.2.2.2.1.symm)⟩
    · exact ⟨lt_of_le_of_ne (by simpa [swapCoords_sub, PiLp.sub_apply] using hYnn.2)
          (by simpa [sub_ne_zero] using hPno'.2.2.1.symm),
        lt_of_le_of_ne (by simpa [swapCoords_sub, PiLp.sub_apply] using hYnn.1)
          (by simpa [sub_ne_zero] using hPno'.2.2.2.1.symm)⟩
  rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [minimalCongruencySet_of_type_one hP2x hXY_rel.1 hP2y hXY_rel.2]
    rcases hXY_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [minimalCongruencySet_comm, minimalCongruencySet_of_type_one hP2x hXY_rel.1 hP2y hXY_rel.2]
    rcases hXY_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- **Repaired `lem.rotatable-minimal`**: every non-rotatable scalene origin triangle `{0, A, B}`
in `gridPoints N` with no axis-parallel sides has minimal congruency class. -/
theorem rotatable_minimal {N : ℕ} {A B : Plane}
    (hA : A ∈ gridPoints N) (hB : B ∈ gridPoints N)
    (hscal : IsScaleneTriangle 0 A B) (hno : HasNoAxisParallelSides 0 A B)
    (hrot : ¬ IsTriRotatable A B) :
    IsMinimalCongruencyClass N A B := by
  rw [isMinimalCongruencyClass_iff]
  refine Finset.Subset.antisymm ?_
    (minimalCongruencySet_subset_originCongruencyClass hA hB hscal hno)
  intro T hT
  rw [mem_originCongruencyClass_iff, mem_originGridTriangles_iff] at hT
  rcases hT with ⟨⟨hTsub, h0T, hTcard⟩, hcong⟩
  obtain ⟨U, V, _, hTe_eq⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem h0T, hTcard])
  have hT_eq : T = {0, U, V} := by rw [← Finset.insert_erase h0T, hTe_eq]
  have hU_mem : U ∈ gridPoints N := by
    have h : U ∈ (T : Set Plane) := by rw [hT_eq]; simp
    exact Finset.mem_coe.mp (by rw [← gridSet_def]; exact hTsub h)
  have hV_mem : V ∈ gridPoints N := by
    have h : V ∈ (T : Set Plane) := by rw [hT_eq]; simp
    exact Finset.mem_coe.mp (by rw [← gridSet_def]; exact hTsub h)
  have hAnn := first_quadrant_of_mem_gridPoints hA
  have hBnn := first_quadrant_of_mem_gridPoints hB
  have hno' := hasNoAxisParallelSides_iff.mp hno
  have hAx : 0 < A 0 := lt_of_le_of_ne hAnn.1 (by simpa using hno'.1)
  have hAy : 0 < A 1 := lt_of_le_of_ne hAnn.2 (by simpa using hno'.2.1)
  have hBx : 0 < B 0 := lt_of_le_of_ne hBnn.1 (by simpa using hno'.2.2.2.2.1.symm)
  have hBy : 0 < B 1 := lt_of_le_of_ne hBnn.2 (by simpa using hno'.2.2.2.2.2.symm)
  have hcong' : ({0, A, B} : Set Plane).AreCongruent {0, U, V} := by
    have hset : (T : Set Plane) = {0, U, V} := by
      simpa using congrArg (fun S : Finset Plane ↦ (S : Set Plane)) hT_eq
    rw [← hset]; exact hcong.symm
  obtain ⟨σ, hσ⟩ := Set.areCongruent_triple_iff_perm.mp hcong'
  obtain ⟨e, he⟩ := hσ.exists_affineIsometryEquiv
  have hfin : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨
      (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨
      (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by decide
  have hperm_cases :
      (e 0 = 0 ∧ e A = U ∧ e B = V) ∨ (e 0 = 0 ∧ e A = V ∧ e B = U) ∨
      (e 0 = U ∧ e A = 0 ∧ e B = V) ∨ (e 0 = V ∧ e A = 0 ∧ e B = U) ∨
      (e 0 = U ∧ e A = V ∧ e B = 0) ∨ (e 0 = V ∧ e A = U ∧ e B = 0) := by
    have h0' := he 0; have h1' := he 1; have h2' := he 2
    have hcases := hfin (σ 0) (σ 1) (σ 2)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    rcases hcases with ⟨hs0, hs1, hs2⟩ | ⟨hs0, hs1, hs2⟩ | ⟨hs0, hs1, hs2⟩ |
      ⟨hs0, hs1, hs2⟩ | ⟨hs0, hs1, hs2⟩ | ⟨hs0, hs1, hs2⟩ <;>
      simp only [Function.comp_apply, hs0, hs1, hs2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h0' h1' h2' <;>
      [exact Or.inl ⟨h0', h1', h2'⟩; exact Or.inr (Or.inl ⟨h0', h1', h2'⟩);
       exact Or.inr (Or.inr (Or.inl ⟨h0', h1', h2'⟩));
       exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0', h1', h2'⟩)));
       exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0', h1', h2'⟩))));
       exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0', h1', h2'⟩))))]
  have hlin_case : ∀ X Y : Plane, X ∈ gridPoints N → Y ∈ gridPoints N →
      e 0 = 0 → e A = X → e B = Y → {0, X, Y} ∈ minimalCongruencySet A B := by
    intro X Y hX hY he0 heX heY
    let L := e.linearIsometryEquiv
    have hLX : L A = X := by
      have hv := e.map_vsub A (0 : Plane)
      rw [heX, he0, vsub_eq_sub, sub_zero, vsub_eq_sub, sub_zero] at hv; exact hv
    have hLY : L B = Y := by
      have hv := e.map_vsub B (0 : Plane)
      rw [heY, he0, vsub_eq_sub, sub_zero, vsub_eq_sub, sub_zero] at hv; exact hv
    have hXnn := first_quadrant_of_mem_gridPoints hX
    have hYnn := first_quadrant_of_mem_gridPoints hY
    rcases rot_quadrantal_same_quadrant hAx hAy hBx hBy hXnn.1 hXnn.2 hYnn.1 hYnn.2 hrot
      (isLatticePoint_of_mem_gridPoints hA) (isLatticePoint_of_mem_gridPoints hB)
      (isLatticePoint_of_mem_gridPoints hX) (isLatticePoint_of_mem_gridPoints hY)
      L hLX hLY with ⟨hXA, hYB⟩ | ⟨hXA, hYB⟩
    · rw [hXA, hYB]; exact self_mem_minimalCongruencySet A B
    · rw [hXA, hYB, minimalCongruencySet_def]; split_ifs <;> simp [Finset.pair_comm]
  rw [hT_eq]
  rcases hperm_cases with ⟨he0, heA, heB⟩ | ⟨he0, heA, heB⟩ | ⟨he0, heA, heB⟩ |
    ⟨he0, heA, heB⟩ | ⟨he0, heA, heB⟩ | ⟨he0, heA, heB⟩
  · exact hlin_case U V hU_mem hV_mem he0 heA heB
  · rw [Finset.pair_comm U V]; exact hlin_case V U hV_mem hU_mem he0 heA heB
  · exact shift_origin_rotatable_case hA hB hno hrot (Or.inl ⟨rfl, rfl⟩)
      hU_mem hV_mem e he0 heA heB
  · rw [Finset.pair_comm U V]
    exact shift_origin_rotatable_case hA hB hno hrot (Or.inl ⟨rfl, rfl⟩)
      hV_mem hU_mem e he0 heA heB
  · exact shift_origin_rotatable_case hA hB hno hrot (Or.inr ⟨rfl, rfl⟩)
      hU_mem hV_mem e he0 heB heA
  · rw [Finset.pair_comm U V]
    exact shift_origin_rotatable_case hA hB hno hrot (Or.inr ⟨rfl, rfl⟩)
      hV_mem hU_mem e he0 heB heA

private lemma not_isNonQuadrantal_of_cos_sin_zero {θ : ℝ}
    (h : Real.cos θ = 0 ∨ Real.sin θ = 0) : ¬ IsNonQuadrantalAngle θ := by
  intro hnq; rcases h with h0 | h0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (by rw [Real.sin_add_pi_div_two, h0])
    exact (isNonQuadrantalAngle_iff.mp hnq) (2 * k - 1) (by push_cast; linarith)
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
    exact (isNonQuadrantalAngle_iff.mp hnq) (2 * k) (by push_cast; linarith)

private lemma not_isTriRotatable_of_left_not_rot {A B : Plane}
    (h : ∀ θ : ℝ, IsNonQuadrantalAngle θ → ¬ IsPointRotatableBy θ A) : ¬ IsTriRotatable A B := by
  intro htri; rw [isTriRotatable_iff] at htri
  rcases htri with ⟨θ, hnq, hrot⟩
  exact h θ hnq (isTriRotatableBy_iff.mp hrot).1

private lemma isScalene_of_sq_dists {A B : Plane} {d1 d2 d3 : ℝ}
    (h1 : dist (0 : Plane) A ^ 2 = d1) (h2 : dist A B ^ 2 = d2) (h3 : dist B (0 : Plane) ^ 2 = d3)
    (h0A : (0 : Plane) ≠ A) (hAB : A ≠ B) (hB0 : B ≠ 0)
    (h12 : d1 ≠ d2) (h23 : d2 ≠ d3) (h31 : d3 ≠ d1) : IsScaleneTriangle 0 A B := by
  rw [isScaleneTriangle_iff]
  refine ⟨h0A, hAB, hB0, fun hd ↦ h12 ?_, fun hd ↦ h23 ?_, fun hd ↦ h31 ?_⟩ <;>
    { have := congrArg (· ^ 2) hd; linarith }

private lemma mem_gridPoints_six_of_le (a b : ℤ) (ha0 : 0 ≤ a) (ha6 : a < 6)
    (hb0 : 0 ≤ b) (hb6 : b < 6) : pt (a : ℝ) (b : ℝ) ∈ gridPoints 6 :=
  mem_gridPoints_iff.mpr ⟨a, b, ha0, ha6, hb0, hb6, rfl⟩

/-- Compiling counterexample to the literal statement of `lem.rotatable-minimal` when side `OA`
lies on the `y`-axis: `N = 6`, `A = (0, 1)`, `B = (1, 2)` is non-collinear, scalene, non-right,
and non-rotatable, yet has `4` congruent origin triangles instead of `2`
(`{0, (1, 1), (1, 2)} ∈ originCongruencyClass 6 A B \ minimalCongruencySet A B`). -/
theorem not_lem_rotatable_minimal_literal :
    let A := pt 0 1
    let B := pt 1 2
    A ∈ gridNonOriginPoints 6 ∧ B ∈ gridNonOriginPoints 6 ∧
      IsScaleneTriangle 0 A B ∧ ¬ IsRightTriangle 0 A B ∧
      ¬ Collinear ℝ ({0, A, B} : Set Plane) ∧ ¬ IsTriRotatable A B ∧
      ¬ IsMinimalCongruencyClass 6 A B := by
  intro A B
  have hA_grid : A ∈ gridPoints 6 := by
    simpa [A] using mem_gridPoints_six_of_le 0 1 (by omega) (by omega) (by omega) (by omega)
  have hB_grid : B ∈ gridPoints 6 := by
    simpa [B] using mem_gridPoints_six_of_le 1 2 (by omega) (by omega) (by omega) (by omega)
  have h0A : (0 : Plane) ≠ A := fun h ↦ by have := congrArg (· 1) h; simp [A] at this
  have h0B : (0 : Plane) ≠ B := fun h ↦ by have := congrArg (· 0) h; simp [B] at this
  have hAB : A ≠ B := fun h ↦ by have := congrArg (· 0) h; norm_num [A, B] at this
  have hd0A : dist (0 : Plane) A ^ 2 = 1 := by
    rw [show (0 : Plane) = pt 0 0 by simp, dist_pt_sq]; norm_num [A]
  have hdAB : dist A B ^ 2 = 2 := by rw [dist_pt_sq]; norm_num [A, B]
  have hdB0 : dist B (0 : Plane) ^ 2 = 5 := by
    rw [show (0 : Plane) = pt 0 0 by simp, dist_pt_sq]; norm_num [B]
  have hscal := isScalene_of_sq_dists hd0A hdAB hdB0 h0A hAB h0B.symm
    (by norm_num) (by norm_num) (by norm_num)
  have hnr : ¬ IsRightTriangle 0 A B := by
    rw [isRightTriangle_iff]; rintro ⟨_, _, _, h | h | h⟩ <;>
      { simp only [sub_zero, zero_sub, A, B, pt_neg, pt_sub, inner_pt] at h; norm_num at h }
  have hnc : ¬ Collinear ℝ ({0, A, B} : Set Plane) := by
    intro h
    have h0' := (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
      0 A B).not.mpr (collinear_iff_not_affineIndependent_set.mp h)
    simp only [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, A, B] at h0'; norm_num at h0'
  have hrot : ¬ IsTriRotatable A B := not_isTriRotatable_of_left_not_rot fun θ hnq hr ↦ by
    rw [isPointRotatableBy_iff] at hr
    rcases isLatticePoint_iff.mp hr.2 with ⟨⟨c, d⟩, hcd⟩
    dsimp only [A] at hcd
    rw [rotateOrigin_pt, latticePt_def, pt_ext_iff] at hcd
    simp only [zero_mul, one_mul, zero_sub, zero_add] at hcd
    have hsq : c ^ 2 + d ^ 2 = 1 := by
      exact_mod_cast (by rw [← hcd.1, ← hcd.2, neg_sq]; exact Real.sin_sq_add_cos_sq θ :
        (c : ℝ) ^ 2 + (d : ℝ) ^ 2 = 1)
    have hcbd : c = 0 ∨ c = 1 ∨ c = -1 := by
      have h1 : c ^ 2 ≤ 1 := by linarith [sq_nonneg d]
      have hbd : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    apply not_isNonQuadrantal_of_cos_sin_zero _ hnq
    rcases hcbd with rfl | rfl | rfl
    · right; simpa using hcd.1
    · left; have hd0 : d = 0 := by nlinarith
      rw [hd0, Int.cast_zero] at hcd; exact hcd.2
    · left; have hd0 : d = 0 := by nlinarith
      rw [hd0, Int.cast_zero] at hcd; exact hcd.2
  refine ⟨mem_gridNonOriginPoints_iff.mpr ⟨h0A.symm, hA_grid⟩,
    mem_gridNonOriginPoints_iff.mpr ⟨h0B.symm, hB_grid⟩, hscal, hnr, hnc, hrot, ?_⟩
  intro hmin; rw [isMinimalCongruencyClass_iff] at hmin
  have hT_mem : ({0, pt 1 1, pt 1 2} : Finset Plane) ∈ originCongruencyClass 6 A B := by
    refine mem_originCongruencyClass_iff.mpr ⟨originGridTriangles_mem_of_gridPoints
      (by simpa using mem_gridPoints_six_of_le 1 1 (by omega) (by omega) (by omega) (by omega))
      hB_grid (fun h ↦ by have := congrArg (· 0) h; simp at this)
      (fun h ↦ by have := congrArg (· 1) h; norm_num [B] at this) h0B.symm, ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.areCongruent_triple_iff_multiset_dist]
    have hd1 : dist (0 : Plane) (pt 1 1) = dist A B :=
      (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by
        rw [show (0 : Plane) = pt 0 0 by simp, dist_pt_sq, hdAB]; norm_num)
    have hd2 : dist (pt 1 1) (pt 1 2) = dist 0 A :=
      (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [dist_pt_sq, hd0A]; norm_num)
    rw [hd1, hd2, show dist (pt 1 2) (0 : Plane) = dist B 0 from rfl]
    simp only [Multiset.insert_eq_cons]; exact Multiset.cons_swap (dist A B) (dist 0 A) {dist B 0}
  rw [hmin, minimalCongruencySet_def] at hT_mem
  have hbb3 : boundingBoxVertexCount ({0, A, B} : Finset Plane) = 3 := by
    have hne : ({0, A, B} : Finset Plane).Nonempty := ⟨0, by simp⟩
    have hmin0 : (({0, A, B} : Finset Plane).image (· 0)).min' (hne.image _) = 0 :=
      le_antisymm (Finset.min'_le _ 0 (Finset.mem_image.mpr ⟨0, by simp, by simp⟩))
        (Finset.le_min' _ _ _ fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨P, hP, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hP
          rcases hP with rfl | rfl | rfl <;> norm_num [A, B])
    have hmax0 : (({0, A, B} : Finset Plane).image (· 0)).max' (hne.image _) = 1 :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨P, hP, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hP
          rcases hP with rfl | rfl | rfl <;> norm_num [A, B])
        (Finset.le_max' _ 1 (Finset.mem_image.mpr ⟨B, by simp, by simp [B]⟩))
    have hon : ∀ P ∈ ({0, A, B} : Finset Plane), OnBoundingBox {0, A, B} P := fun P hP ↦ by
      refine onBoundingBox_iff.mpr ⟨hne, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl
      · exact Or.inl (by rw [hmin0]; simp)
      · exact Or.inl (by rw [hmin0]; simp [A])
      · exact Or.inr (Or.inl (by rw [hmax0]; simp [B]))
    rw [boundingBoxVertexCount_def, Finset.filter_true_of_mem hon,
      Finset.card_insert_of_notMem (by simp [h0A, h0B]), Finset.card_pair hAB]
  have hne2 : boundingBoxVertexCount ({0, A, B} : Finset Plane) ≠ 2 := by omega
  simp only [hne2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hT_mem
  rcases hT_mem with h1 | h2
  · have hm : pt 1 1 ∈ ({0, A, B} : Finset Plane) := by rw [← h1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm <;>
      [have := congrArg (· 0) hm; have := congrArg (· 0) hm; have := congrArg (· 1) hm] <;>
      norm_num [A, B] at *
  · have hm : pt 1 1 ∈ ({0, swapCoords A, swapCoords B} : Finset Plane) := by rw [← h2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, swapCoords_pt, A, B] at hm
    rcases hm with hm | hm | hm <;>
      [have := congrArg (· 0) hm; have := congrArg (· 1) hm; have := congrArg (· 0) hm] <;>
      norm_num at *

/-- Compiling counterexample showing that when both vertices lie on the `y = x` symmetry diagonal
(`A 0 = A 1 ∧ B 0 = B 1`), Type 1 `minimalCongruencySet` and `originCongruencyClass` collapse from
cardinality `4` to `2` even when `HasNoAxisParallelSides 0 A B`, scalene, non-right, and
non-rotatable hold (`N = 6`, `A = (1, 1)`, `B = (3, 3)`). -/
theorem not_lem_rotatable_minimal_collinear :
    let A := pt 1 1
    let B := pt 3 3
    A ∈ gridNonOriginPoints 6 ∧ B ∈ gridNonOriginPoints 6 ∧
      IsScaleneTriangle 0 A B ∧ ¬ IsRightTriangle 0 A B ∧
      HasNoAxisParallelSides 0 A B ∧ ¬ IsTriRotatable A B ∧
      Collinear ℝ ({0, A, B} : Set Plane) ∧
      boundingBoxVertexCount ({0, A, B} : Finset Plane) = 2 ∧
      (originCongruencyClass 6 A B).card = 2 ∧
      (minimalCongruencySet A B).card = 2 := by
  intro A B
  have hA_grid : A ∈ gridPoints 6 := by
    simpa [A] using mem_gridPoints_six_of_le 1 1 (by omega) (by omega) (by omega) (by omega)
  have hB_grid : B ∈ gridPoints 6 := by
    simpa [B] using mem_gridPoints_six_of_le 3 3 (by omega) (by omega) (by omega) (by omega)
  have h0A : (0 : Plane) ≠ A := fun h ↦ by have := congrArg (· 0) h; simp [A] at this
  have h0B : (0 : Plane) ≠ B := fun h ↦ by have := congrArg (· 0) h; simp [B] at this
  have hAB : A ≠ B := fun h ↦ by have := congrArg (· 0) h; norm_num [A, B] at this
  have hd0A : dist (0 : Plane) A ^ 2 = 2 := by
    rw [show (0 : Plane) = pt 0 0 by simp, dist_pt_sq]; norm_num [A]
  have hdAB : dist A B ^ 2 = 8 := by rw [dist_pt_sq]; norm_num [A, B]
  have hdB0 : dist B (0 : Plane) ^ 2 = 18 := by
    rw [show (0 : Plane) = pt 0 0 by simp, dist_pt_sq]; norm_num [B]
  have hscal := isScalene_of_sq_dists hd0A hdAB hdB0 h0A hAB h0B.symm
    (by norm_num) (by norm_num) (by norm_num)
  have hnr : ¬ IsRightTriangle 0 A B := by
    rw [isRightTriangle_iff]; rintro ⟨_, _, _, h | h | h⟩ <;>
      { simp only [sub_zero, zero_sub, A, B, pt_neg, pt_sub, inner_pt] at h; norm_num at h }
  have hno : HasNoAxisParallelSides 0 A B := by
    rw [hasNoAxisParallelSides_iff]
    simp only [PiLp.zero_apply, A, B, pt_apply_zero, pt_apply_one]; norm_num
  have hrot : ¬ IsTriRotatable A B := not_isTriRotatable_of_left_not_rot fun θ hnq hr ↦ by
    rw [isPointRotatableBy_iff] at hr
    rcases isLatticePoint_iff.mp hr.2 with ⟨⟨c, d⟩, hcd⟩
    have hnorm : ‖rotateOrigin θ A‖ ^ 2 = 2 := by
      rw [norm_rotateOrigin, ← dist_zero_right, dist_comm]; exact hd0A
    rw [hcd, latticePt_def, norm_pt_sq] at hnorm
    have hcd_sq : c ^ 2 + d ^ 2 = 2 := by exact_mod_cast hnorm
    have hc_bd : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith [sq_nonneg d], by nlinarith [sq_nonneg d]⟩
    have hd_bd : -1 ≤ d ∧ d ≤ 1 := ⟨by nlinarith [sq_nonneg c], by nlinarith [sq_nonneg c]⟩
    dsimp only [A] at hcd
    rw [rotateOrigin_pt, latticePt_def, pt_ext_iff] at hcd
    have hcs : Real.cos θ - Real.sin θ = (c : ℝ) ∧ Real.sin θ + Real.cos θ = (d : ℝ) := by
      simpa [one_mul] using hcd
    apply not_isNonQuadrantal_of_cos_sin_zero _ hnq
    rcases (by omega : c = -1 ∨ c = 0 ∨ c = 1) with rfl | rfl | rfl <;>
      rcases (by omega : d = -1 ∨ d = 0 ∨ d = 1) with rfl | rfl | rfl <;>
      norm_num at hcd_sq <;> push_cast at hcs
    · right; linarith [hcs.1, hcs.2]
    · left; linarith [hcs.1, hcs.2]
    · left; linarith [hcs.1, hcs.2]
    · right; linarith [hcs.1, hcs.2]
  have hcol : Collinear ℝ ({0, A, B} : Set Plane) := by
    refine (collinear_iff_exists_forall_eq_smul_vadd ({0, A, B} : Set Plane)).mpr
      ⟨0, A, fun p hp ↦ ?_⟩
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨3, by simp [A, B, show (3 : ℝ) * 1 = 3 by norm_num]⟩
  have hbb2 : boundingBoxVertexCount ({0, A, B} : Finset Plane) = 2 :=
    (boundingBoxVertexCount_eq_two_iff (by simp [A]) (by simp [A]) (by simp [B]) (by simp [B])
      hno).mpr (Or.inr ⟨by norm_num [A, B], by norm_num [A, B]⟩)
  have hm_eq : minimalCongruencySet A B = {{0, B, A}, {0, B, B - A}} := by
    rw [minimalCongruencySet_comm, minimalCongruencySet_of_type_one (by simp [A])
      (by norm_num [A, B]) (by simp [A]) (by norm_num [A, B])]
    have hsB : swapCoords B = B := by simp [B]
    have hsA : swapCoords A = A := by simp [A]
    have hsBA : swapCoords (B - A) = B - A := by rw [swapCoords_sub, hsB, hsA]
    rw [hsB, hsA, hsBA]; ext T; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hne_pair : ({0, B, A} : Finset Plane) ≠ {0, B, B - A} := by
    intro h; have hm : A ∈ ({0, B, B - A} : Finset Plane) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, A, B, pt_sub] at hm
    rcases hm with hm | hm | hm <;> have := congrArg (· 0) hm <;> norm_num at this
  have hcard_m : (minimalCongruencySet A B).card = 2 := by
    rw [hm_eq, Finset.card_pair hne_pair]
  have hmin_cls : originCongruencyClass 6 A B = minimalCongruencySet A B :=
    (isMinimalCongruencyClass_iff).mp (rotatable_minimal hA_grid hB_grid hscal hno hrot)
  exact ⟨mem_gridNonOriginPoints_iff.mpr ⟨h0A.symm, hA_grid⟩,
    mem_gridNonOriginPoints_iff.mpr ⟨h0B.symm, hB_grid⟩,
    hscal, hnr, hno, hrot, hcol, hbb2, by rw [hmin_cls, hcard_m], hcard_m⟩

end Papers.arxiv_2308_13107
