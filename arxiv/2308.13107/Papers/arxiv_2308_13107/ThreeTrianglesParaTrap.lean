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

public import Papers.arxiv_2308_13107.CaseSplitterHexagon
public import Papers.arxiv_2308_13107.RegularPentagon

/-!
# Three-Triangle Six-Point Analysis: Parallelogram and Trapezoid Cases

Formalization of Cases 3 and 4 of `\label{thm.3-triangles}` in Section 2 of
`DistinctTriangles.tex` (`arXiv:2308.13107v1`):

* `three_triangles_case3_parallelogram`: elimination of six-point sets with at most `3` distinct
  triangles when four points form a non-rhombus parallelogram `ACBD` on diameter `AB` and no
  diameter forms a kite.
* `three_triangles_case4_trapezoid`: elimination of six-point sets with at most `3` distinct
  triangles when four points form an isosceles trapezoid `ACDB` on diameter `AB` and no
  diameter forms a kite or parallelogram (Subcases 4a, 4b(i), and 4b(ii)).

## Main declarations

* `Papers.arxiv_2308_13107.three_triangles_case3_parallelogram`: Case 3 (parallelogram `ACBD`).
* `Papers.arxiv_2308_13107.three_triangles_case4_trapezoid`: Case 4 (isosceles trapezoid `ACDB`,
  Subcases 4a, 4b(i), and 4b(ii)).

## Source correspondence

`DistinctTriangles.tex` (`arXiv:2308.13107v1`):
* Section 2 (`\label{thm.3-triangles}`, Case 3): `three_triangles_case3_parallelogram`.
* Section 2 (`\label{thm.3-triangles}`, Case 4): `three_triangles_case4_trapezoid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_13107

open AffineSubspace
open scoped Congruent InnerProductSpace EuclideanGeometry

/-! ### Section 1: Multiset, Cardinality, and Symmetry Helpers -/

private lemma ne_of_ncard_six {P₀ P₁ P₂ P₃ P₄ P₅ : Plane}
    (hcard : ({P₀, P₁, P₂, P₃, P₄, P₅} : Set Plane).ncard = 6) :
    ∀ i j : Fin 6, i ≠ j → ![P₀, P₁, P₂, P₃, P₄, P₅] i ≠ ![P₀, P₁, P₂, P₃, P₄, P₅] j := by
  let f := ![P₀, P₁, P₂, P₃, P₄, P₅]
  have hr : Set.range f = {P₀, P₁, P₂, P₃, P₄, P₅} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp [← hk, f],
      by rintro (rfl | rfl | rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩,
        ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]⟩
  intro i j hij heq
  have hsub : Set.range f ⊆ ((Finset.univ.erase i).image f : Set Plane) := by
    rintro _ ⟨k, rfl⟩; rw [Finset.mem_coe, Finset.mem_image]
    by_cases hki : k = i
    · exact ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, hki ▸ heq.symm⟩
    · exact ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, rfl⟩
  have hle : (Set.range f).ncard ≤ (Finset.univ.erase i).card := by
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]; exact Finset.card_image_le
  rw [hr, hcard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hle
  omega

private noncomputable def sqMs (P Q R : Plane) : Multiset ℝ :=
  {dist P Q ^ 2, dist Q R ^ 2, dist R P ^ 2}

private lemma sqMs_pt (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    sqMs (pt x₁ y₁) (pt x₂ y₂) (pt x₃ y₃) =
      {(x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2, (x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2,
        (x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2} := by
  simp only [sqMs, dist_pt_sq]

private lemma areCongruent_iff_sqMs {a b c a' b' c' : Plane} :
    ({a, b, c} : Set Plane).AreCongruent {a', b', c'} ↔ sqMs a b c = sqMs a' b' c' := by
  rw [Set.areCongruent_triple_iff_multiset_dist]
  have hmap : ∀ u v w : Plane,
      sqMs u v w = ({dist u v, dist v w, dist w u} : Multiset ℝ).map (· ^ 2) := fun u v w ↦ by
    simp [sqMs, Multiset.insert_eq_cons]
  have hinv : ∀ u v w : Plane,
      (sqMs u v w).map Real.sqrt = {dist u v, dist v w, dist w u} := fun u v w ↦ by
    rw [hmap, Multiset.map_map]
    simp [Real.sqrt_sq dist_nonneg, Multiset.insert_eq_cons]
  refine ⟨fun h ↦ by rw [hmap, hmap, h], fun h ↦ ?_⟩
  rw [← hinv a b c, ← hinv a' b' c', h]

private lemma ms_pair_eq_iff {a b x y : ℝ} :
    ({a, b} : Multiset ℝ) = {x, y} ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' : (a ::ₘ {b} : Multiset ℝ) = x ::ₘ {y} := by simpa [Multiset.insert_eq_cons] using h
    have ha : a ∈ (x ::ₘ {y} : Multiset ℝ) := h' ▸ Multiset.mem_cons_self a {b}
    rcases Multiset.mem_cons.mp ha with rfl | ha'
    · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp h')⟩
    · have hay : a = y := Multiset.mem_singleton.mp ha'
      have hswap : (x ::ₘ {y} : Multiset ℝ) = y ::ₘ {x} := by
        simp only [← Multiset.singleton_add]; ac_rfl
      rw [hay] at h' ⊢
      exact Or.inr
        ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right y).mp (h'.trans hswap))⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

private lemma ms3_swap12 (a b c : ℝ) : ({a, b, c} : Multiset ℝ) = {b, a, c} := by
  simpa only [Multiset.insert_eq_cons] using Multiset.cons_swap a b {c}

private lemma ms3_swap23 (a b c : ℝ) : ({a, b, c} : Multiset ℝ) = {a, c, b} := by
  simp only [Multiset.insert_eq_cons]
  exact congrArg (a ::ₘ ·) (Multiset.cons_swap b c 0)

private lemma ms3_rot (a b c : ℝ) : ({a, b, c} : Multiset ℝ) = {b, c, a} := by
  rw [ms3_swap12, ms3_swap23]

private lemma ms_triple_cancel_left {a b c x y : ℝ}
    (h : ({a, b, c} : Multiset ℝ) = {a, x, y}) :
    ({b, c} : Multiset ℝ) = {x, y} := by
  have h1 : (a ::ₘ {b, c} : Multiset ℝ) = a ::ₘ {x, y} := by
    simpa only [Multiset.insert_eq_cons] using h
  exact (Multiset.cons_inj_right a).mp h1

private lemma ms_triple_cancel_last {a b c x y : ℝ}
    (h : ({a, b, c} : Multiset ℝ) = {x, y, c}) :
    ({a, b} : Multiset ℝ) = {x, y} :=
  ms_triple_cancel_left ((ms3_rot c a b).trans (h.trans (ms3_rot c x y).symm))

private lemma ms3_max_eq {a b m a' b' m' : ℝ}
    (ha : a ≤ m) (hb : b ≤ m) (ha' : a' ≤ m') (hb' : b' ≤ m')
    (h : ({a, b, m} : Multiset ℝ) = {a', b', m'}) : m = m' := by
  have hm1 : m ∈ ({a', b', m'} : Multiset ℝ) := by rw [← h]; simp
  have hm2 : m' ∈ ({a, b, m} : Multiset ℝ) := by rw [h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm1 hm2
  have h1 : m ≤ m' := by rcases hm1 with h1 | h1 | h1 <;> linarith
  have h2 : m' ≤ m := by rcases hm2 with h2 | h2 | h2 <;> linarith
  linarith

private lemma ms_isos_ne_scalene {u v a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ({u, u, v} : Multiset ℝ) ≠ {a, b, c} := by
  intro h
  have ha : a ∈ ({u, u, v} : Multiset ℝ) := by rw [h]; exact Multiset.mem_cons_self _ _
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · rcases ms_pair_eq_iff.mp (ms_triple_cancel_left h.symm) with ⟨rfl, _⟩ | ⟨_, rfl⟩
    exacts [hab rfl, hca rfl]
  · rcases ms_pair_eq_iff.mp (ms_triple_cancel_left h.symm) with ⟨rfl, _⟩ | ⟨_, rfl⟩
    exacts [hab rfl, hca rfl]
  · have h' : ({a, b, c} : Multiset ℝ) = {a, u, u} := h.symm.trans (ms3_rot _ _ _).symm
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left h') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact hbc rfl

private lemma set3_swap12 (a b c : Plane) : ({a, b, c} : Set Plane) = {b, a, c} :=
  Set.insert_comm a b {c}
private lemma set3_swap23 (a b c : Plane) : ({a, b, c} : Set Plane) = {a, c, b} := by
  rw [Set.pair_comm b c]
private lemma set3_rot (a b c : Plane) : ({a, b, c} : Set Plane) = {b, c, a} := by
  rw [set3_swap12, set3_swap23]

private abbrev mkT (S : Set Plane) (a b c : Plane) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : Set.PointTriple S :=
  Set.PointTriple.ofTriple ha hb hc hab hbc hca

private lemma four_ge_false_of_le {S : Set Plane} (hcount : S.distinctTriangleCount ≤ 3)
    (T₁ T₂ T₃ T₄ : Set.PointTriple S)
    (h12 : ¬ T₁.1.AreCongruent T₂.1) (h13 : ¬ T₁.1.AreCongruent T₃.1)
    (h14 : ¬ T₁.1.AreCongruent T₄.1) (h23 : ¬ T₂.1.AreCongruent T₃.1)
    (h24 : ¬ T₂.1.AreCongruent T₄.1) (h34 : ¬ T₃.1.AreCongruent T₄.1) : False :=
  absurd ((Set.four_le_distinctTriangleCount_of_pairwise_not_areCongruent T₁ T₂ T₃ T₄
    h12 h13 h14 h23 h24 h34).trans hcount) (by norm_num)

private lemma distinctTriangleCount_drop6 {A B C D E F : Plane}
    (h : ({A, B, C, D, E, F} : Set Plane).distinctTriangleCount ≤ 3) :
    ({A, B, C, D, E} : Set Plane).distinctTriangleCount ≤ 3 :=
  (Set.distinctTriangleCount_mono (by rintro X (rfl | rfl | rfl | rfl | rfl) <;> simp)).trans h

private lemma triple_not_cong {S : Set Plane} {a b c a' b' c' : Plane}
    {ha : a ∈ S} {hb : b ∈ S} {hc : c ∈ S} {ha' : a' ∈ S} {hb' : b' ∈ S} {hc' : c' ∈ S}
    {hab hbc hca hab' hbc' hca'}
    (h : ¬ ({a, b, c} : Set Plane).AreCongruent {a', b', c'}) :
    ¬ (Set.PointTriple.ofTriple ha hb hc hab hbc hca).1.AreCongruent
      (Set.PointTriple.ofTriple ha' hb' hc' hab' hbc' hca').1 := by
  rwa [Set.PointTriple.val_ofTriple, Set.PointTriple.val_ofTriple]

private lemma not_cong_of_sqMs_sum_ne {P Q R P' Q' R' : Plane} {a b c a' b' c' : ℝ}
    (h1 : sqMs P Q R = {a, b, c}) (h2 : sqMs P' Q' R' = {a', b', c'})
    (hsum : a + b + c ≠ a' + b' + c') :
    ¬ ({P, Q, R} : Set Plane).AreCongruent {P', Q', R'} := by
  rw [areCongruent_iff_sqMs, h1, h2]
  intro heq
  have hs := congrArg Multiset.sum heq
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs
  exact hsum (by linarith)

private lemma not_cong_of_area_zero {P Q R X Y Z : Plane}
    (hne : EuclideanGeometry.stdPlaneOrientation.areaForm (Q - P) (R - P) ≠ 0)
    (h0 : EuclideanGeometry.stdPlaneOrientation.areaForm (Y - X) (Z - X) = 0) :
    ¬ ({P, Q, R} : Set Plane).AreCongruent {X, Y, Z} := fun hc ↦ by
  have ha := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple hc
  rw [h0, abs_zero] at ha; exact hne (abs_eq_zero.mp ha)

private lemma para_ne_base {x₀ y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    let A := pt (-1) 0; let B := pt 1 0; let C := pt x₀ y₀; let D := pt (-x₀) (-y₀)
    A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    rw [pt_ext_iff] at h <;> first | linarith | exact hy₀ (by linarith)

private lemma dist_sq_le_four_of_diam {S : Set Plane}
    (hdiam : IsDiameter S (pt (-1) 0) (pt 1 0)) {X Y : Plane} (hX : X ∈ S) (hY : Y ∈ S) :
    dist X Y ^ 2 ≤ 4 := by
  have hle := (isDiameter_iff.mp hdiam).2.2 X hX Y hY
  have h2 : dist (pt (-1) 0) (pt 1 0) = 2 := by
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_pt_sq]; norm_num
  rw [h2] at hle
  nlinarith [dist_nonneg (x := X) (y := Y)]

private lemma noKite_neg_y {S : Set Plane} (hnokite : NoDiameterKite S)
    (hdiam : IsDiameter S (pt (-1) 0) (pt 1 0)) {R T : Plane}
    (hR : R ∈ S) (hT : T ∈ S) (hRA : pt (-1) 0 ≠ R) (hTA : pt (-1) 0 ≠ T)
    (hRB : pt 1 0 ≠ R) (hTB : pt 1 0 ≠ T) (hRT : R ≠ T) :
    T ≠ pt (R 0) (-R 1) := by
  have hAB : pt (-1) 0 ≠ pt 1 0 := by intro h; rw [pt_ext_iff] at h; linarith
  have h := (noDiameterKite_iff.mp hnokite) (pt (-1) 0) (isDiameter_iff.mp hdiam).1 (pt 1 0)
    (isDiameter_iff.mp hdiam).2.1 R hR T hT hAB hRA hTA hRB hTB hRT hdiam
  rwa [← pt_eta R, reflection_affineSpan_neg_one_one_pt] at h

private lemma noPara_neg_xy {S : Set Plane} (hnopara : NoDiameterParallelogram S)
    (hdiam : IsDiameter S (pt (-1) 0) (pt 1 0)) {R T : Plane}
    (hR : R ∈ S) (hT : T ∈ S) (hRA : pt (-1) 0 ≠ R) (hTA : pt (-1) 0 ≠ T)
    (hRB : pt 1 0 ≠ R) (hTB : pt 1 0 ≠ T) (hRT : R ≠ T) :
    T ≠ pt (-R 0) (-R 1) := by
  have hAB : pt (-1) 0 ≠ pt 1 0 := by intro h; rw [pt_ext_iff] at h; linarith
  have h := (noDiameterParallelogram_iff.mp hnopara) (pt (-1) 0) (isDiameter_iff.mp hdiam).1
    (pt 1 0) (isDiameter_iff.mp hdiam).2.1 R hR T hT hAB hRA hTA hRB hTB hRT hdiam
  rwa [← pt_eta R, pointReflection_midpoint_neg_one_one_pt] at h

private noncomputable def reflectX (P : Plane) : Plane := pt (-P 0) (P 1)

private lemma isometry_reflectX : Isometry reflectX := by
  refine Isometry.of_dist_eq fun P Q ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← pt_eta P, ← pt_eta Q]
  simp only [reflectX, pt_apply_zero, pt_apply_one, dist_pt_sq]; ring

private lemma isometry_neg_plane : Isometry (fun P : Plane ↦ -P) := by
  refine Isometry.of_dist_eq fun P Q ↦ ?_
  simp only [dist_eq_norm]
  rw [show -P - -Q = Q - P by abel, norm_sub_rev]

private lemma triple_cong_of_isometry {f : Plane → Plane} (hf : Isometry f)
    {P Q R P' Q' R' : Plane} (h : ({P, Q, R} : Set Plane).AreCongruent {P', Q', R'}) :
    ({f P, f Q, f R} : Set Plane).AreCongruent {f P', f Q', f R'} := by
  have h1 := Set.AreCongruent.of_isometry hf hf.injective (X := ({P, Q, R} : Set Plane))
  have h2 := Set.AreCongruent.of_isometry hf hf.injective (X := ({P', Q', R'} : Set Plane))
  simp only [Set.image_insert_eq, Set.image_singleton] at h1 h2
  exact h1.symm.trans (h.trans h2)

/-! ### Section 2: Case 3 — Parallelogram (`three_triangles_case3_parallelogram`) -/

private lemma case3_no_eac_ebc {x₀ y₀ : ℝ} (hx₀ : x₀ ≠ 0) {E : Plane}
    (hEC : E ≠ pt x₀ y₀) (hED : E ≠ pt (-x₀) (-y₀)) (hEk : E ≠ pt (-x₀) y₀) :
    ¬ ({E, pt (-1) 0, pt x₀ y₀} : Set Plane).AreCongruent {E, pt 1 0, pt x₀ y₀} := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt x₀ y₀
  have hAB : A ≠ B := fun h ↦ by rw [pt_ext_iff] at h; linarith
  intro hcong
  rw [set3_swap23 E A C, set3_swap23 E B C] at hcong
  rcases case_splitter_quad_shapes hEC hAB hcong with h1 | h2 | h3
  · have hsq := congrArg (· ^ 2) h1.2.2.2.1; simp only [A, B, C, dist_pt_sq] at hsq
    exact hx₀ (by linarith)
  · have hm : E = A + B - C := by
      calc E = (E - A) + A := by abel
        _ = (B - C) + A := by rw [← h2.2.2.1]
        _ = A + B - C := by abel
    refine hED (by rw [hm]; ext i; fin_cases i <;> simp [A, B, C])
  · obtain ⟨_, _, hdEA, hdEB, t, ht⟩ := h3
    have hsqEA := congrArg (· ^ 2) hdEA; have hsqEB := congrArg (· ^ 2) hdEB
    rw [← pt_eta E] at hsqEA hsqEB; simp only [A, B, C, dist_pt_sq] at hsqEA hsqEB
    have hE0 : E 0 = -x₀ := by linarith
    have ht0 := congrArg (fun P : Plane ↦ P 0) ht; have ht1 := congrArg (fun P : Plane ↦ P 1) ht
    simp only [A, B, C, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_apply_zero,
      pt_apply_one] at ht0 ht1
    rw [hE0] at ht0
    have ht_ne : t ≠ 0 := by intro h0; rw [h0, zero_mul] at ht0; norm_num at ht0
    have hE1 : E 1 = y₀ := (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      t * (y₀ - E 1) = 0)).resolve_left ht_ne)).symm
    exact hEk (plane_ext (by simpa using hE0) (by simpa using hE1))

private lemma case3_no_ebc_ebd {x₀ y₀ : ℝ} (hx₀ : x₀ ≠ 0) (hy₀ : 0 < y₀) {E : Plane}
    (hEA : E ≠ pt (-1) 0) (hEB : E ≠ pt 1 0) (hEC : E ≠ pt x₀ y₀) (hED : E ≠ pt (-x₀) (-y₀))
    (hEkC : E ≠ pt x₀ (-y₀)) (hEkD : E ≠ pt (-x₀) y₀)
    (hcount : ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt (-x₀) (-y₀), E} :
      Set Plane).distinctTriangleCount ≤ 3) :
    ¬ ({E, pt 1 0, pt x₀ y₀} : Set Plane).AreCongruent {E, pt 1 0, pt (-x₀) (-y₀)} := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt x₀ y₀; set D := pt (-x₀) (-y₀)
  set S5 : Set Plane := {A, B, C, D, E}
  obtain ⟨hAB, hAC, hAD, hBC, _, hCD⟩ := para_ne_base (x₀ := x₀) hy₀.ne'
  intro hcong
  rcases case_splitter_quad_shapes hEB hCD hcong with h1 | h2 | h3
  · have hsq := congrArg (· ^ 2) h1.2.2.2.1; simp only [B, dist_pt_sq] at hsq
    exact hx₀ (by linarith)
  · have hm : E = C + D - B := by
      calc E = (E - C) + C := by abel
        _ = (D - B) + C := by rw [← h2.2.2.1]
        _ = C + D - B := by abel
    exact hEA (by rw [hm]; ext i; fin_cases i <;> simp [A, B, C, D])
  · obtain ⟨_, _, hdEC', hdED', _⟩ := h3
    have hsqEC := congrArg (· ^ 2) hdEC'; have hsqED := congrArg (· ^ 2) hdED'
    rw [← pt_eta E] at hsqEC hsqED; simp only [B, dist_pt_sq] at hsqEC hsqED
    have hnorm : E 0 ^ 2 + E 1 ^ 2 = 1 := by linarith
    have hlin : E 0 * x₀ + E 1 * y₀ = -x₀ := by linarith
    set r2 : ℝ := x₀ ^ 2 + y₀ ^ 2
    have hr2_pos : 0 < r2 := by positivity
    have hE0_eq : r2 * E 0 = y₀ ^ 2 - x₀ ^ 2 := by
      have hlin2 : (y₀ * E 1) ^ 2 = (-x₀ - x₀ * E 0) ^ 2 := by
        rw [show y₀ * E 1 = -x₀ - x₀ * E 0 by linarith]
      have hfac : (E 0 + 1) * (r2 * E 0 - (y₀ ^ 2 - x₀ ^ 2)) = 0 := by
        have hid : (-x₀ - x₀ * E 0) ^ 2 - y₀ ^ 2 * (1 - E 0 ^ 2) =
            (E 0 + 1) * ((x₀ ^ 2 + y₀ ^ 2) * E 0 - (y₀ ^ 2 - x₀ ^ 2)) := by ring
        dsimp only [r2]; nlinarith [hnorm, hlin2]
      rcases mul_eq_zero.mp hfac with h0 | h0
      · have hE0_neg1 : E 0 = -1 := by linarith
        exact absurd (plane_ext (by simpa [A] using hE0_neg1)
          (by simpa [A] using sq_eq_zero_iff.mp (by rw [hE0_neg1] at hnorm; linarith))) hEA
      · linarith
    have hE1_eq : r2 * E 1 = -2 * x₀ * y₀ := by
      have h1 : r2 * (y₀ * E 1) = y₀ * (-2 * x₀ * y₀) := by
        calc r2 * (y₀ * E 1) = r2 * (-x₀ - x₀ * E 0) := by
              rw [show y₀ * E 1 = -x₀ - x₀ * E 0 by linarith]
          _ = -x₀ * r2 - x₀ * (r2 * E 0) := by ring
          _ = -x₀ * (x₀ ^ 2 + y₀ ^ 2) - x₀ * (y₀ ^ 2 - x₀ ^ 2) := by rw [hE0_eq]
          _ = y₀ * (-2 * x₀ * y₀) := by ring
      exact mul_left_cancel₀ hy₀.ne' (by linear_combination h1)
    set p2 : ℝ := 4 * y₀ ^ 2 / r2; set q2 : ℝ := 4 * x₀ ^ 2 / r2
    set a2 : ℝ := (x₀ + 1) ^ 2 + y₀ ^ 2; set b2 : ℝ := (x₀ - 1) ^ 2 + y₀ ^ 2
    have hp2_pos : 0 < p2 := by positivity
    have hq2_pos : 0 < q2 := by positivity
    have hpq_sum : p2 + q2 = 4 := by
      dsimp only [p2, q2]; field_simp [hr2_pos.ne']; dsimp only [r2]; ring
    have hp2_lt : p2 < 4 := by linarith
    have hE0' : E 0 = (y₀ ^ 2 - x₀ ^ 2) / r2 := eq_div_of_mul_eq hr2_pos.ne' (by linarith)
    have hE1' : E 1 = -2 * x₀ * y₀ / r2 := eq_div_of_mul_eq hr2_pos.ne' (by linarith)
    have hEA_sq : dist E A ^ 2 = p2 := by
      rw [← pt_eta E]; simp only [A, dist_pt_sq, p2, hE0', hE1']
      field_simp [hr2_pos.ne']; dsimp only [r2]; ring
    have hEB_sq : dist E B ^ 2 = q2 := by
      rw [← pt_eta E]; simp only [B, dist_pt_sq, q2, hE0', hE1']
      field_simp [hr2_pos.ne']; dsimp only [r2]; ring
    have hEC_sq : dist E C ^ 2 = a2 := by rw [← pt_eta E]; simp only [C, dist_pt_sq, a2]; linarith
    have hED_sq : dist E D ^ 2 = b2 := by rw [← pt_eta E]; simp only [D, dist_pt_sq, b2]; linarith
    have hAC_sq : dist A C ^ 2 = a2 := by simp only [A, C, dist_pt_sq, a2]; ring
    have hBC_sq : dist B C ^ 2 = b2 := by simp only [B, C, dist_pt_sq, b2]; ring
    have hAD_sq : dist A D ^ 2 = b2 := by simp only [A, D, dist_pt_sq, b2]; ring
    have hAB_sq : dist A B ^ 2 = 4 := by simp only [A, B, dist_pt_sq]; norm_num
    let T_EAB := mkT S5 E A B (by simp [S5]) (by simp [S5]) (by simp [S5]) hEA hAB hEB.symm
    let T_EAC := mkT S5 E A C (by simp [S5]) (by simp [S5]) (by simp [S5]) hEA hAC hEC.symm
    let T_EAD := mkT S5 E A D (by simp [S5]) (by simp [S5]) (by simp [S5]) hEA hAD hED.symm
    let T_ABC := mkT S5 A B C (by simp [S5]) (by simp [S5]) (by simp [S5]) hAB hBC hAC.symm
    have h_EAC_EAD : ¬ ({E, A, C} : Set Plane).AreCongruent {E, A, D} := by
      refine not_cong_of_sqMs_sum_ne (by rw [sqMs, dist_comm C E, hEA_sq, hAC_sq, hEC_sq])
        (by rw [sqMs, dist_comm D E, hEA_sq, hAD_sq, hED_sq]) (fun hs ↦ hx₀ ?_)
      have hab : a2 = b2 := by linarith
      dsimp only [a2, b2] at hab; linarith
    have h_EAB_EAC : ¬ ({E, A, B} : Set Plane).AreCongruent {E, A, C} := by
      rw [areCongruent_iff_sqMs]
      simp only [sqMs, dist_comm B E, dist_comm C E, hEA_sq, hAB_sq, hEB_sq, hAC_sq, hEC_sq]
      intro heq
      rcases ms_pair_eq_iff.mp (ms_triple_cancel_left heq) with ⟨h4a, _⟩ | ⟨h4a, _⟩ <;> linarith
    have h_EAB_EAD : ¬ ({E, A, B} : Set Plane).AreCongruent {E, A, D} := by
      rw [areCongruent_iff_sqMs]
      simp only [sqMs, dist_comm B E, dist_comm D E, hEA_sq, hAB_sq, hEB_sq, hAD_sq, hED_sq]
      intro heq
      rcases ms_pair_eq_iff.mp (ms_triple_cancel_left heq) with ⟨h4b, _⟩ | ⟨h4b, _⟩ <;> linarith
    have h_ABC_in : ({A, B, C} : Set Plane).AreCongruent {E, A, B} ∨
        ({A, B, C} : Set Plane).AreCongruent {E, A, C} ∨
        ({A, B, C} : Set Plane).AreCongruent {E, A, D} := by
      by_contra! hnot
      exact four_ge_false_of_le hcount T_EAB T_EAC T_EAD T_ABC (triple_not_cong h_EAB_EAC)
        (triple_not_cong h_EAB_EAD) (triple_not_cong (fun h ↦ hnot.1 h.symm))
        (triple_not_cong h_EAC_EAD) (triple_not_cong (fun h ↦ hnot.2.1 h.symm))
        (triple_not_cong (fun h ↦ hnot.2.2 h.symm))
    rcases h_ABC_in with h1' | h2' | h3'
    · rw [areCongruent_iff_sqMs] at h1'
      simp only [sqMs, dist_comm C A, dist_comm B E, hAB_sq, hBC_sq, hAC_sq, hEA_sq, hEB_sq]
        at h1'
      have hpair := ms_pair_eq_iff.mp (ms_triple_cancel_left (h1'.trans (ms3_rot p2 4 q2)))
      have hr2_eq : r2 = 1 := by
        have hs : b2 + a2 = p2 + q2 := by rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        dsimp only [a2, b2] at hs; linarith
      have hx_sq : 4 * x₀ ^ 2 = 1 := by
        have hprod : b2 * a2 = p2 * q2 := by
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2, mul_comm]; rw [h1, h2]]
        have hba : b2 * a2 = (r2 + 1) ^ 2 - 4 * x₀ ^ 2 := by dsimp only [a2, b2, r2]; ring
        have hpq : p2 * q2 = 16 * x₀ ^ 2 * y₀ ^ 2 / r2 ^ 2 := by dsimp only [p2, q2]; ring_nf
        have hy2 : y₀ ^ 2 = 1 - x₀ ^ 2 := by dsimp only [r2] at hr2_eq; linarith
        rw [hr2_eq] at hba hpq; rw [hba, hpq, one_pow, div_one, hy2] at hprod
        rcases mul_eq_zero.mp (by linarith : (1 - x₀ ^ 2) * (4 * x₀ ^ 2 - 1) = 0) with hy | hx
        · exact absurd (by linarith : y₀ ^ 2 = 0) (sq_pos_of_pos hy₀).ne'
        · linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : (2 * x₀) ^ 2 = 1 ^ 2) with h | h
      · have hx : x₀ = 1 / 2 := by linarith
        rw [hx] at hE0_eq hE1_eq
        exact hEkC (plane_ext
          (by simpa [hx] using mul_left_cancel₀ hr2_pos.ne' (by rw [hE0_eq, hr2_eq]; linarith))
          (by simpa using mul_left_cancel₀ hr2_pos.ne' (by rw [hE1_eq, hr2_eq]; ring)))
      · have hx : x₀ = -(1 / 2) := by linarith
        rw [hx] at hE0_eq hE1_eq
        exact hEkD (plane_ext
          (by simpa [hx] using mul_left_cancel₀ hr2_pos.ne' (by rw [hE0_eq, hr2_eq]; linarith))
          (by simpa using mul_left_cancel₀ hr2_pos.ne' (by rw [hE1_eq, hr2_eq]; ring)))
    · rw [areCongruent_iff_sqMs] at h2'
      simp only [sqMs, dist_comm C A, dist_comm C E, hAB_sq, hBC_sq, hAC_sq, hEA_sq, hEC_sq]
        at h2'
      rcases ms_pair_eq_iff.mp (ms_triple_cancel_last (h2'.trans (ms3_swap23 p2 a2 a2))) with
        ⟨_, _⟩ | ⟨h4a, hbp⟩
      · linarith
      · have hr2_eq : r2 = 3 - 2 * x₀ := by dsimp only [a2, r2] at h4a ⊢; linarith
        have hy2_eq : y₀ ^ 2 = 3 - 2 * x₀ - x₀ ^ 2 := by dsimp only [r2] at hr2_eq; linarith
        have hb_eq : b2 = 4 - 4 * x₀ := by dsimp only [b2, r2] at hr2_eq ⊢; linarith
        rw [hb_eq] at hbp; dsimp only [p2] at hbp
        have hcross : (4 - 4 * x₀) * r2 = 4 * y₀ ^ 2 := (eq_div_iff hr2_pos.ne').mp hbp
        rw [hr2_eq, hy2_eq] at hcross
        rcases mul_eq_zero.mp (by linarith : 12 * x₀ * (x₀ - 1) = 0) with hx | hx
        · exact hx₀ (by linarith)
        · rw [show x₀ = 1 by linarith] at hy2_eq; exact (sq_pos_of_pos hy₀).ne' (by linarith)
    · rw [areCongruent_iff_sqMs] at h3'
      simp only [sqMs, dist_comm C A, dist_comm D E, hAB_sq, hBC_sq, hAC_sq, hEA_sq, hAD_sq,
        hED_sq] at h3'
      have h3'' := ms_triple_cancel_last
        ((ms3_swap23 4 a2 b2).trans (h3'.trans (ms3_swap23 p2 b2 b2)))
      rcases ms_pair_eq_iff.mp h3'' with ⟨_, _⟩ | ⟨h4b, hap⟩
      · linarith
      · have hr2_eq : r2 = 3 + 2 * x₀ := by dsimp only [b2, r2] at h4b ⊢; linarith
        have hy2_eq : y₀ ^ 2 = 3 + 2 * x₀ - x₀ ^ 2 := by dsimp only [r2] at hr2_eq; linarith
        have ha_eq : a2 = 4 + 4 * x₀ := by dsimp only [a2, r2] at hr2_eq ⊢; linarith
        rw [ha_eq] at hap; dsimp only [p2] at hap
        have hcross : (4 + 4 * x₀) * r2 = 4 * y₀ ^ 2 := (eq_div_iff hr2_pos.ne').mp hap
        rw [hr2_eq, hy2_eq] at hcross
        rcases mul_eq_zero.mp (by linarith : 12 * x₀ * (x₀ + 1) = 0) with hx | hx
        · exact hx₀ (by linarith)
        · rw [show x₀ = -1 by linarith] at hy2_eq; exact (sq_pos_of_pos hy₀).ne' (by linarith)

private lemma case3_e_eq_zero_impossible {x₀ y₀ : ℝ} (hx₀ : x₀ ≠ 0) (hy₀ : 0 < y₀)
    (hdCD : dist (pt x₀ y₀) (pt (-x₀) (-y₀)) ^ 2 ≤ 4)
    (hdAC : dist (pt (-1) 0) (pt x₀ y₀) ^ 2 ≤ 4)
    (hdBC : dist (pt 1 0) (pt x₀ y₀) ^ 2 ≤ 4)
    (hcount : ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt (-x₀) (-y₀), (0 : Plane)} :
      Set Plane).distinctTriangleCount ≤ 3) : False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt x₀ y₀; set D := pt (-x₀) (-y₀)
  set S5 : Set Plane := {A, B, C, D, (0 : Plane)}
  have h0A : (0 : Plane) ≠ A := fun h ↦ by rw [← pt_zero_zero, pt_ext_iff] at h; linarith
  have h0B : (0 : Plane) ≠ B := fun h ↦ by rw [← pt_zero_zero, pt_ext_iff] at h; linarith
  have h0C : (0 : Plane) ≠ C := fun h ↦ by rw [← pt_zero_zero, pt_ext_iff] at h; linarith
  have h0D : (0 : Plane) ≠ D := fun h ↦ by rw [← pt_zero_zero, pt_ext_iff] at h; linarith
  obtain ⟨hAB, hAC, hAD, hBC, _, hCD⟩ := para_ne_base (x₀ := x₀) hy₀.ne'
  set r2 : ℝ := x₀ ^ 2 + y₀ ^ 2; set a2 : ℝ := (x₀ + 1) ^ 2 + y₀ ^ 2
  set b2 : ℝ := (x₀ - 1) ^ 2 + y₀ ^ 2
  have hr2_pos : 0 < r2 := by positivity
  have hr2_le : r2 ≤ 1 := by simp only [C, D, dist_pt_sq] at hdCD; dsimp only [r2]; linarith
  have ha2_le : a2 ≤ 4 := by simp only [A, C, dist_pt_sq] at hdAC; dsimp only [a2]; linarith
  have hb2_le : b2 ≤ 4 := by simp only [B, C, dist_pt_sq] at hdBC; dsimp only [b2]; linarith
  have hab_ne : a2 ≠ b2 := fun h ↦ hx₀ (by dsimp only [a2, b2] at h; linarith)
  have hEAB_ms : sqMs (0 : Plane) A B = {1, 4, 1} := by
    rw [← pt_zero_zero, sqMs_pt]; norm_num [Multiset.insert_eq_cons]
  have hEAC_ms : sqMs (0 : Plane) A C = {1, a2, r2} := by
    rw [← pt_zero_zero, sqMs_pt]; simp only [a2, r2]; ring_nf
  have hEBC_ms : sqMs (0 : Plane) B C = {1, b2, r2} := by
    rw [← pt_zero_zero, sqMs_pt]; simp only [b2, r2]; ring_nf
  have hACD_ms : sqMs A C D = {a2, 4 * r2, b2} := by
    rw [sqMs_pt]; simp only [a2, b2, r2]; ring_nf
  let T_EAB := mkT S5 0 A B (by simp [S5]) (by simp [S5]) (by simp [S5]) h0A hAB h0B.symm
  let T_EAC := mkT S5 0 A C (by simp [S5]) (by simp [S5]) (by simp [S5]) h0A hAC h0C.symm
  let T_EBC := mkT S5 0 B C (by simp [S5]) (by simp [S5]) (by simp [S5]) h0B hBC h0C.symm
  let T_ACD := mkT S5 A C D (by simp [S5]) (by simp [S5]) (by simp [S5]) hAC hCD hAD.symm
  refine four_ge_false_of_le hcount T_EAB T_EAC T_EBC T_ACD ?_ ?_ ?_ ?_ ?_ ?_
  · refine triple_not_cong (fun h ↦ ?_)
    rw [areCongruent_iff_sqMs, hEAB_ms, hEAC_ms] at h
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left h) with ⟨h4a, h1r⟩ | ⟨_, _⟩
    · dsimp only [a2, r2] at h4a h1r; nlinarith [sq_pos_of_pos hy₀]
    · linarith
  · refine triple_not_cong (fun h ↦ ?_)
    rw [areCongruent_iff_sqMs, hEAB_ms, hEBC_ms] at h
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left h) with ⟨h4b, h1r⟩ | ⟨_, _⟩
    · dsimp only [b2, r2] at h4b h1r; nlinarith [sq_pos_of_pos hy₀]
    · linarith
  · refine triple_not_cong (fun h ↦ ?_)
    rw [areCongruent_iff_sqMs, hEAB_ms, hACD_ms] at h
    have hsum := congrArg Multiset.sum h
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
    have hr2_eq : r2 = 2 / 3 := by dsimp only [a2, b2, r2] at hsum ⊢; linarith
    have h4mem : (4 : ℝ) ∈ ({a2, 4 * r2, b2} : Multiset ℝ) := by rw [← h]; simp
    have h1mem : (1 : ℝ) ∈ ({a2, 4 * r2, b2} : Multiset ℝ) := by rw [← h]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h4mem h1mem
    rcases h4mem with h4a | h4r | h4b <;> rcases h1mem with h1 | h1 | h1 <;> linarith
  · refine triple_not_cong (fun h ↦ ?_)
    rw [areCongruent_iff_sqMs, hEAC_ms, hEBC_ms] at h
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left h) with ⟨h1, _⟩ | ⟨hr, _⟩
    · exact hab_ne h1
    · exact hab_ne (by dsimp only [a2, b2, r2] at hr ⊢; linarith)
  · refine triple_not_cong (fun h ↦ ?_)
    rw [areCongruent_iff_sqMs, hEAC_ms, hACD_ms] at h
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left ((ms3_swap12 a2 1 r2).trans h)) with
      ⟨h1, hr⟩ | ⟨_, hr⟩
    · dsimp only [b2, r2] at h1 hr; nlinarith [sq_pos_of_pos hy₀]
    · linarith [hr2_pos, hr]
  · refine triple_not_cong (fun h ↦ ?_)
    rw [areCongruent_iff_sqMs, hEBC_ms, hACD_ms] at h
    have heq' := ((ms3_swap12 b2 1 r2).trans h).trans
      ((ms3_swap23 a2 (4 * r2) b2).trans (ms3_rot a2 b2 (4 * r2)))
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left heq') with ⟨h1, hr⟩ | ⟨_, hr⟩
    · dsimp only [a2, r2] at h1 hr; nlinarith [sq_pos_of_pos hy₀]
    · linarith [hr2_pos, hr]

private lemma case3_eac_eq_ebd_impossible {x₀ y₀ : ℝ} (hx₀ : x₀ ≠ 0) (hy₀ : 0 < y₀) {E : Plane}
    (hEA : E ≠ pt (-1) 0) (hEB : E ≠ pt 1 0) (hEC : E ≠ pt x₀ y₀) (hED : E ≠ pt (-x₀) (-y₀))
    (hEkD : E ≠ pt (-x₀) y₀) (hdCD : dist (pt x₀ y₀) (pt (-x₀) (-y₀)) ^ 2 ≤ 4)
    (hdAC : dist (pt (-1) 0) (pt x₀ y₀) ^ 2 ≤ 4) (hdBC : dist (pt 1 0) (pt x₀ y₀) ^ 2 ≤ 4)
    (h_EAD_EAC : ¬ ({E, pt (-1) 0, pt (-x₀) (-y₀)} : Set Plane).AreCongruent
      {E, pt (-1) 0, pt x₀ y₀})
    (hcong : ({E, pt (-1) 0, pt x₀ y₀} : Set Plane).AreCongruent {E, pt 1 0, pt (-x₀) (-y₀)})
    (hcount : ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt (-x₀) (-y₀), E} :
      Set Plane).distinctTriangleCount ≤ 3) : False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt x₀ y₀; set D := pt (-x₀) (-y₀)
  set S5 : Set Plane := {A, B, C, D, E}
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩ := para_ne_base (x₀ := x₀) hy₀.ne'
  have hcong' : ({A, C, E} : Set Plane).AreCongruent {B, D, E} := by
    rwa [← set3_rot E A C, ← set3_rot E B D]
  have harea := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
    hcong'
  rw [← pt_eta E] at harea; simp only [A, B, C, D, pt_sub, areaForm_pt] at harea
  have hmid : (x₀ + 1) * E 1 = y₀ * E 0 := by
    rcases abs_eq_abs.mp harea with h | h
    · linarith
    · exact absurd (by linarith : y₀ = 0) hy₀.ne'
  obtain ⟨t, hE1_t⟩ : ∃ t : ℝ, E 1 = t * y₀ := ⟨E 1 / y₀, by field_simp [hy₀.ne']⟩
  have hE0_t : E 0 = t * (x₀ + 1) :=
    mul_right_cancel₀ hy₀.ne' (by linear_combination -hmid + (x₀ + 1) * hE1_t)
  have hms := areCongruent_iff_sqMs.mp hcong
  have hAC_BD : dist A C ^ 2 = dist B D ^ 2 := by simp only [A, B, C, D, dist_pt_sq]; ring
  have hpair : ({dist E A ^ 2, dist E C ^ 2} : Multiset ℝ) = {dist E B ^ 2, dist E D ^ 2} := by
    have hL : sqMs E A C = {dist A C ^ 2, dist E A ^ 2, dist E C ^ 2} := by
      rw [sqMs, dist_comm C E, ms3_swap12]
    have hR : sqMs E B D = {dist A C ^ 2, dist E B ^ 2, dist E D ^ 2} := by
      rw [sqMs, dist_comm D E, hAC_BD, ms3_swap12]
    exact ms_triple_cancel_left (hL.symm.trans (hms.trans hR))
  rcases ms_pair_eq_iff.mp hpair with ⟨hAB_sq, hCD_sq⟩ | ⟨hAD_sq, hCB_sq⟩
  · rw [← pt_eta E, hE0_t, hE1_t] at hAB_sq hCD_sq
    simp only [A, B, C, D, dist_pt_sq] at hAB_sq hCD_sq
    have ht0 : 4 * t * ((x₀ + 1) ^ 2 + y₀ ^ 2) = 0 := by linarith
    have hpos : 0 < (x₀ + 1) ^ 2 + y₀ ^ 2 := by positivity
    have ht : t = 0 := by rcases mul_eq_zero.mp ht0 with h | h <;> linarith
    have hE0 : E = 0 := plane_ext (by simp [hE0_t, ht]) (by simp [hE1_t, ht])
    exact case3_e_eq_zero_impossible hx₀ hy₀ hdCD hdAC hdBC (by simpa [S5, hE0] using hcount)
  · rw [← pt_eta E, hE0_t, hE1_t] at hAD_sq hCB_sq
    simp only [A, B, C, D, dist_pt_sq] at hAD_sq hCB_sq
    have hrect : x₀ ^ 2 + y₀ ^ 2 = 1 := by linarith
    have hEBC_isos : dist E B ^ 2 = dist E C ^ 2 := by
      rw [← pt_eta E, hE0_t, hE1_t]; simp only [B, C, dist_pt_sq]
      linear_combination (2 * t - 1) * hrect
    have hEAD_isos : dist E A ^ 2 = dist E D ^ 2 := by
      rw [← pt_eta E, hE0_t, hE1_t]; simp only [A, D, dist_pt_sq]
      linear_combination (-2 * t - 1) * hrect
    have hACD_sc : dist A C ^ 2 ≠ dist C D ^ 2 ∧ dist C D ^ 2 ≠ dist D A ^ 2 ∧
        dist D A ^ 2 ≠ dist A C ^ 2 := by
      simp only [A, C, D, dist_pt_sq]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ hx₀ (by linarith)⟩
      · rw [show x₀ = 1 by linarith] at hrect; exact (sq_pos_of_pos hy₀).ne' (by linarith)
      · rw [show x₀ = -1 by linarith] at hrect; exact (sq_pos_of_pos hy₀).ne' (by linarith)
    let T_ACD := mkT S5 A C D (by simp [S5]) (by simp [S5]) (by simp [S5]) hAC hCD hAD.symm
    let T_ACE := mkT S5 A C E (by simp [S5]) (by simp [S5]) (by simp [S5]) hAC hEC.symm hEA
    let T_BCE := mkT S5 B C E (by simp [S5]) (by simp [S5]) (by simp [S5]) hBC hEC.symm hEB
    let T_ADE := mkT S5 A D E (by simp [S5]) (by simp [S5]) (by simp [S5]) hAD hED.symm hEA
    have h_ACD_ACE : ¬ ({A, C, D} : Set Plane).AreCongruent {A, C, E} := fun hc ↦ by
      have ha := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
        hc
      rw [← pt_eta E, hE0_t, hE1_t] at ha; simp only [A, C, D, pt_sub, areaForm_pt] at ha
      rw [show (x₀ - -1) * (-y₀ - 0) - (y₀ - 0) * (-x₀ - -1) = -2 * y₀ by ring,
        show (x₀ - -1) * (t * y₀ - 0) - (y₀ - 0) * (t * (x₀ + 1) - -1) = -y₀ by ring,
        abs_of_neg (by linarith), abs_of_neg (by linarith)] at ha
      linarith
    have h_BCE_ACD : ¬ ({B, C, E} : Set Plane).AreCongruent {A, C, D} := fun hc ↦ by
      have hms' : sqMs B C E = sqMs A C D := areCongruent_iff_sqMs.mp hc
      rw [sqMs, sqMs, dist_comm C E, hEBC_isos, ms3_rot] at hms'
      exact ms_isos_ne_scalene hACD_sc.1 hACD_sc.2.1 hACD_sc.2.2 hms'
    have h_ADE_ACD : ¬ ({A, D, E} : Set Plane).AreCongruent {A, C, D} := fun hc ↦ by
      have hms' : sqMs A D E = sqMs A C D := areCongruent_iff_sqMs.mp hc
      rw [sqMs, sqMs, dist_comm D E, hEAD_isos, ms3_rot] at hms'
      exact ms_isos_ne_scalene hACD_sc.1 hACD_sc.2.1 hACD_sc.2.2 hms'
    have h_ACE_BCE : ¬ ({A, C, E} : Set Plane).AreCongruent {B, C, E} := fun hc ↦
      case3_no_eac_ebc hx₀ hEC hED hEkD (by rwa [set3_rot E A C, set3_rot E B C])
    have h_ADE_ACE : ¬ ({A, D, E} : Set Plane).AreCongruent {A, C, E} := fun hc ↦
      h_EAD_EAC (by rwa [set3_rot E A D, set3_rot E A C])
    have h_BCE_ADE : ({B, C, E} : Set Plane).AreCongruent {A, D, E} := by
      by_contra hne
      exact four_ge_false_of_le hcount T_ACD T_ACE T_BCE T_ADE (triple_not_cong h_ACD_ACE)
        (triple_not_cong (fun h ↦ h_BCE_ACD h.symm))
        (triple_not_cong (fun h ↦ h_ADE_ACD h.symm)) (triple_not_cong h_ACE_BCE)
        (triple_not_cong (fun h ↦ h_ADE_ACE h.symm)) (triple_not_cong hne)
    have harea2 :=
      EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple h_BCE_ADE
    rw [← pt_eta E, hE0_t, hE1_t] at harea2; simp only [A, B, C, D, pt_sub, areaForm_pt] at harea2
    rw [show (x₀ - 1) * (t * y₀ - 0) - (y₀ - 0) * (t * (x₀ + 1) - 1) = y₀ * (1 - 2 * t) by ring,
      show (-x₀ - -1) * (t * y₀ - 0) - (-y₀ - 0) * (t * (x₀ + 1) - -1) =
        y₀ * (2 * t + 1) by ring] at harea2
    have hsq := congrArg (· ^ 2) harea2; rw [sq_abs, sq_abs] at hsq
    have ht : t = 0 := (mul_eq_zero.mp (by linarith : 8 * y₀ ^ 2 * t = 0)).resolve_left
      (by positivity)
    have hE0 : E = 0 := plane_ext (by simp [hE0_t, ht]) (by simp [hE1_t, ht])
    exact case3_e_eq_zero_impossible hx₀ hy₀ hdCD hdAC hdBC (by simpa [S5, hE0] using hcount)

/-- **Case 3 (`thm.3-triangles`, `fig-12`)**: no six-point set with `distinctTriangleCount ≤ 3`
and `NoDiameterKite` can contain a non-rhombus parallelogram `ACBD` on diameter `AB`. -/
theorem three_triangles_case3_parallelogram {x₀ y₀ : ℝ} (hx₀ : x₀ ≠ 0) (hy₀ : 0 < y₀)
    {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt (-x₀) (-y₀), E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt (-x₀) (-y₀), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt (-x₀) (-y₀), E, F} :
      Set Plane).distinctTriangleCount ≤ 3)
    (hnokite : NoDiameterKite ({pt (-1) 0, pt 1 0, pt x₀ y₀, pt (-x₀) (-y₀), E, F} :
      Set Plane)) : False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt x₀ y₀; set D := pt (-x₀) (-y₀)
  set S : Set Plane := {A, B, C, D, E, F}
  have hne := ne_of_ncard_six hcard
  have hEA := (hne 0 4 (by decide)).symm; have hEB := (hne 1 4 (by decide)).symm
  have hEC := (hne 2 4 (by decide)).symm; have hED := (hne 3 4 (by decide)).symm
  obtain ⟨hAB, hAC, hAD, hBC, hBD, _⟩ := para_ne_base (x₀ := x₀) hy₀.ne'
  have hEkC : E ≠ pt x₀ (-y₀) := by
    simpa [C] using noKite_neg_y hnokite hdiam (by simp [S, C]) (by simp [S])
      hAC hEA.symm hBC hEB.symm hEC.symm
  have hEkD : E ≠ pt (-x₀) y₀ := by
    simpa [D] using noKite_neg_y hnokite hdiam (by simp [S, D]) (by simp [S])
      hAD hEA.symm hBD hEB.symm hED.symm
  have hdBC := dist_sq_le_four_of_diam hdiam (by simp [S] : B ∈ S) (by simp [S] : C ∈ S)
  have hdAC := dist_sq_le_four_of_diam hdiam (by simp [S] : A ∈ S) (by simp [S] : C ∈ S)
  have hdCD := dist_sq_le_four_of_diam hdiam (by simp [S] : C ∈ S) (by simp [S] : D ∈ S)
  have hcount5 : ({A, B, C, D, E} : Set Plane).distinctTriangleCount ≤ 3 :=
    distinctTriangleCount_drop6 hcount
  have h_EAC_EBC : ¬ ({E, A, C} : Set Plane).AreCongruent {E, B, C} :=
    case3_no_eac_ebc hx₀ hEC hED hEkD
  have h_EBC_EBD : ¬ ({E, B, C} : Set Plane).AreCongruent {E, B, D} :=
    case3_no_ebc_ebd hx₀ hy₀ hEA hEB hEC hED hEkC hEkD hcount5
  have hA_neg : -A = B := by simp [A, B]
  have hB_neg : -B = A := by simp [A, B]
  have hC_neg : -C = D := by simp [C, D]
  have hD_neg : -D = C := by simp [C, D]
  have h_EBD_EAD : ¬ ({E, B, D} : Set Plane).AreCongruent {E, A, D} := fun hc ↦ by
    have hc' := triple_cong_of_isometry isometry_neg_plane hc
    rw [hA_neg, hB_neg, hD_neg] at hc'; dsimp only [A, B, C] at hc'
    exact case3_no_eac_ebc hx₀ (fun h ↦ hED (by rw [← neg_neg E, h]; simp [D]))
      (fun h ↦ hEC (by rw [← neg_neg E, h]; simp [C]))
      (fun h ↦ hEkC (by rw [← neg_neg E, h]; simp)) hc'
  have h_EAD_EAC : ¬ ({E, A, D} : Set Plane).AreCongruent {E, A, C} := fun hc ↦ by
    have hc' := triple_cong_of_isometry isometry_neg_plane hc
    rw [hA_neg, hC_neg, hD_neg] at hc'; dsimp only [B, C, D] at hc'
    have himg : (fun P : Plane ↦ -P) '' ({A, B, C, D, E} : Set Plane) = {A, B, C, D, -E} := by
      simp only [Set.image_insert_eq, Set.image_singleton, hA_neg, hB_neg, hC_neg, hD_neg]
      rw [Set.insert_comm B A, Set.insert_comm D C]
    have hcount5' : ({A, B, C, D, -E} : Set Plane).distinctTriangleCount ≤ 3 := by
      rw [← himg, isometry_neg_plane.distinctTriangleCount_image]; exact hcount5
    exact case3_no_ebc_ebd hx₀ hy₀ (fun h ↦ hEB (by rw [← neg_neg E, h]; simp [B]))
      (fun h ↦ hEA (by rw [← neg_neg E, h]; simp [A]))
      (fun h ↦ hED (by rw [← neg_neg E, h]; simp [D]))
      (fun h ↦ hEC (by rw [← neg_neg E, h]; simp [C]))
      (fun h ↦ hEkD (by rw [← neg_neg E, h]; simp))
      (fun h ↦ hEkC (by rw [← neg_neg E, h]; simp)) hcount5' hc'
  let S5 := ({A, B, C, D, E} : Set Plane)
  let T_EAC := mkT S5 E A C (by simp [S5]) (by simp [S5]) (by simp [S5]) hEA hAC hEC.symm
  let T_EBC := mkT S5 E B C (by simp [S5]) (by simp [S5]) (by simp [S5]) hEB hBC hEC.symm
  let T_EBD := mkT S5 E B D (by simp [S5]) (by simp [S5]) (by simp [S5]) hEB hBD hED.symm
  let T_EAD := mkT S5 E A D (by simp [S5]) (by simp [S5]) (by simp [S5]) hEA hAD hED.symm
  have h_opp : ({E, A, C} : Set Plane).AreCongruent {E, B, D} ∨
      ({E, B, C} : Set Plane).AreCongruent {E, A, D} := by
    by_contra! hnot
    exact four_ge_false_of_le hcount5 T_EAC T_EBC T_EBD T_EAD (triple_not_cong h_EAC_EBC)
      (triple_not_cong hnot.1) (triple_not_cong (fun h ↦ h_EAD_EAC h.symm))
      (triple_not_cong h_EBC_EBD) (triple_not_cong hnot.2) (triple_not_cong h_EBD_EAD)
  rcases h_opp with h1 | h2
  · exact case3_eac_eq_ebd_impossible hx₀ hy₀ hEA hEB hEC hED hEkD hdCD hdAC hdBC h_EAD_EAC
      h1 hcount5
  · have hrA : reflectX A = B := by simp [reflectX, A, B]
    have hrB : reflectX B = A := by simp [reflectX, A, B]
    have hrC : reflectX C = pt (-x₀) y₀ := by simp [reflectX, C]
    have hrD : reflectX D = pt x₀ (-y₀) := by simp [reflectX, D]
    have himg : reflectX '' ({A, B, C, D, E} : Set Plane) =
        {A, B, pt (-x₀) y₀, pt x₀ (-y₀), reflectX E} := by
      simp only [Set.image_insert_eq, Set.image_singleton, hrA, hrB, hrC, hrD]
      rw [Set.insert_comm B A]
    have hcount5' : ({A, B, pt (-x₀) y₀, pt x₀ (-y₀), reflectX E} :
        Set Plane).distinctTriangleCount ≤ 3 := by
      rw [← himg, isometry_reflectX.distinctTriangleCount_image]; exact hcount5
    have hrx_inj := isometry_reflectX.injective
    have hEAD_EAC' : ¬ ({reflectX E, pt (-1) 0, pt (- -x₀) (-y₀)} : Set Plane).AreCongruent
        {reflectX E, pt (-1) 0, pt (-x₀) y₀} := by
      rw [neg_neg]; intro hc
      have h' := triple_cong_of_isometry isometry_reflectX hc
      rw [show reflectX (reflectX E) = E by simp [reflectX, pt_eta], hrA,
        show reflectX (pt x₀ (-y₀)) = D by simp [reflectX, D],
        show reflectX (pt (-x₀) y₀) = C by simp [reflectX, C]] at h'
      exact h_EBC_EBD h'.symm
    have hcong_rx : ({reflectX E, pt (-1) 0, pt (-x₀) y₀} : Set Plane).AreCongruent
        {reflectX E, pt 1 0, pt (- -x₀) (-y₀)} := by
      rw [neg_neg]; have h' := triple_cong_of_isometry isometry_reflectX h2
      rwa [hrB, hrC, hrA, hrD] at h'
    exact case3_eac_eq_ebd_impossible (neg_ne_zero.mpr hx₀) hy₀
      (fun h ↦ hEB (hrx_inj (h.trans hrB.symm))) (fun h ↦ hEA (hrx_inj (h.trans hrA.symm)))
      (fun h ↦ hEC (hrx_inj (h.trans hrC.symm)))
      (by rw [neg_neg]; exact fun h ↦ hED (hrx_inj (h.trans hrD.symm)))
      (by rw [neg_neg]; exact fun h ↦ hEkD (hrx_inj (h.trans (by simp [reflectX]))))
      (by rw [neg_neg]; have := dist_pt_sq (-x₀) y₀ x₀ (-y₀)
          have := dist_pt_sq x₀ y₀ (-x₀) (-y₀); linarith [hdCD])
      (by have := dist_pt_sq (-1) 0 (-x₀) y₀; have := dist_pt_sq 1 0 x₀ y₀; linarith [hdBC])
      (by have := dist_pt_sq 1 0 (-x₀) y₀; have := dist_pt_sq (-1) 0 x₀ y₀; linarith [hdAC])
      hEAD_EAC' hcong_rx (by simpa [neg_neg] using hcount5')

/-! ### Section 3: Case 4 — Isosceles Trapezoid (`three_triangles_case4_trapezoid`) -/

private lemma trap_ne_base {u v : ℝ} (hu₀ : 0 < u) (hv : v ≠ 0) :
    let A := pt (-1) 0; let B := pt 1 0; let C := pt (-u) v; let D := pt u v
    A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    rw [pt_ext_iff] at h <;> first | linarith | exact hv (by linarith)

private lemma case4_abc_ne_acd {u v : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    ¬ ({pt (-1) 0, pt 1 0, pt (-u) v} : Set Plane).AreCongruent
      {pt (-1) 0, pt (-u) v, pt u v} := by
  refine not_cong_of_sqMs_sum_ne (by rw [sqMs_pt]) (by rw [sqMs_pt]) ?_
  nlinarith

private lemma case4_no_xab_abc {u v : ℝ} (S : Set Plane) (X : Plane)
    (hX : X ∈ S) (hC : pt (-u) v ∈ S) (hXA : X ≠ pt (-1) 0) (hXB : X ≠ pt 1 0)
    (hXC : X ≠ pt (-u) v) (hXD : X ≠ pt u v) (hCA : pt (-u) v ≠ pt (-1) 0)
    (hCB : pt (-u) v ≠ pt 1 0) (hdiam : IsDiameter S (pt (-1) 0) (pt 1 0))
    (hnokite : NoDiameterKite S) (hnopara : NoDiameterParallelogram S) :
    ¬ ({X, pt (-1) 0, pt 1 0} : Set Plane).AreCongruent {pt (-1) 0, pt 1 0, pt (-u) v} := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt (-u) v
  have hAB : A ≠ B := fun h ↦ by rw [pt_ext_iff] at h; linarith
  intro hcong; rw [set3_rot X A B] at hcong
  rcases case_splitter_quad_shapes hAB hXC.symm hcong.symm with h1 | h2 | h3
  · rw [reflection_affineSpan_neg_one_one_pt] at h1
    exact noKite_neg_y hnokite hdiam hC hX hCA.symm hXA.symm hCB.symm hXB.symm hXC.symm
      (by simpa [C] using h1.1)
  · rw [pointReflection_midpoint_neg_one_one_pt] at h2
    exact noPara_neg_xy hnopara hdiam hC hX hCA.symm hXA.symm hCB.symm hXB.symm hXC.symm
      (by simpa [C] using h2.1)
  · rw [reflection_perpBisector_neg_one_one_pt] at h3
    exact hXD (by simpa [C] using h3.1)

private lemma case4_eab_eq_fab_coords (S : Set Plane) (E F : Plane)
    (hE : E ∈ S) (hF : F ∈ S) (hEA : E ≠ pt (-1) 0) (hEB : E ≠ pt 1 0)
    (hFA : F ≠ pt (-1) 0) (hFB : F ≠ pt 1 0) (hEF : E ≠ F)
    (hdiam : IsDiameter S (pt (-1) 0) (pt 1 0))
    (hnokite : NoDiameterKite S) (hnopara : NoDiameterParallelogram S)
    (hcong : ({E, pt (-1) 0, pt 1 0} : Set Plane).AreCongruent {F, pt (-1) 0, pt 1 0}) :
    F = pt (-E 0) (E 1) ∧ E 0 ≠ 0 ∧ -1 < E 0 ∧ E 0 < 1 := by
  set A := pt (-1) 0; set B := pt 1 0
  have hAB : A ≠ B := fun h ↦ by rw [pt_ext_iff] at h; linarith
  rw [set3_rot E A B, set3_rot F A B] at hcong
  rcases case_splitter_quad_shapes hAB hEF hcong with h1 | h2 | h3
  · rw [← pt_eta E, reflection_affineSpan_neg_one_one_pt] at h1
    exact absurd h1.1 (noKite_neg_y hnokite hdiam hE hF hEA.symm hFA.symm hEB.symm hFB.symm hEF)
  · rw [← pt_eta E, pointReflection_midpoint_neg_one_one_pt] at h2
    exact absurd h2.1 (noPara_neg_xy hnopara hdiam hE hF hEA.symm hFA.symm hEB.symm hFB.symm hEF)
  · obtain ⟨hF_eq, hne_d, _⟩ := h3
    rw [← pt_eta E, reflection_perpBisector_neg_one_one_pt] at hF_eq
    have hE0_ne : E 0 ≠ 0 := fun h0 ↦ hne_d <| by
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← pt_eta E, h0]; simp only [A, B, dist_pt_sq]; ring
    have hdAE := dist_sq_le_four_of_diam hdiam (isDiameter_iff.mp hdiam).1 hE
    have hdBE := dist_sq_le_four_of_diam hdiam (isDiameter_iff.mp hdiam).2.1 hE
    rw [← pt_eta E] at hdAE hdBE; simp only [A, B, dist_pt_sq] at hdAE hdBE
    have hE0_lt : E 0 < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg (E 1)]) fun h1' ↦
      hEB (plane_ext (by simpa [B] using h1') (by simpa [B] using (by nlinarith : E 1 = 0)))
    have hE0_gt : -1 < E 0 := lt_of_le_of_ne (by nlinarith [sq_nonneg (E 1)]) fun hm1' ↦
      hEA (plane_ext (by simpa [A] using hm1'.symm) (by simpa [A] using (by nlinarith : E 1 = 0)))
    exact ⟨hF_eq, hE0_ne, hE0_gt, hE0_lt⟩

private lemma not_cong_of_four_mem {a b c : ℝ} {X Y Z P Q R : Plane}
    (hms : sqMs X Y Z = {a, b, c}) (ha : a < 4) (hb : b < 4) (hc : c < 4)
    (h4 : (4 : ℝ) ∈ sqMs P Q R) : ¬ ({X, Y, Z} : Set Plane).AreCongruent {P, Q, R} := by
  intro hcong; rw [areCongruent_iff_sqMs, hms] at hcong; rw [← hcong] at h4
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h4
  rcases h4 with h | h | h <;> linarith

private lemma case4_subcase4a_z0 {u v w : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) (hv : v ≠ 0)
    (hw₀ : 0 < w) (hw₁ : w < 1)
    (hcount : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, pt (-w) 0, pt w 0} :
      Set Plane).distinctTriangleCount ≤ 3) : False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt (-u) v; set D := pt u v
  set E := pt (-w) 0; set F := pt w 0; set S : Set Plane := {A, B, C, D, E, F}
  obtain ⟨hAB, hAC, hAD, hBC, _, hCD⟩ := trap_ne_base hu₀ hv
  have hAE : A ≠ E := fun h ↦ by rw [pt_ext_iff] at h; linarith
  have hEB : E ≠ B := fun h ↦ by rw [pt_ext_iff] at h; linarith
  have hEF : E ≠ F := fun h ↦ by rw [pt_ext_iff] at h; linarith
  have hAF : A ≠ F := fun h ↦ by rw [pt_ext_iff] at h; linarith
  have hEB0 : EuclideanGeometry.stdPlaneOrientation.areaForm (E - A) (B - A) = 0 := by
    simp only [A, B, E, pt_sub, areaForm_pt]; ring
  have hEF0 : EuclideanGeometry.stdPlaneOrientation.areaForm (E - A) (F - A) = 0 := by
    simp only [A, E, F, pt_sub, areaForm_pt]; ring
  have hABC_a : EuclideanGeometry.stdPlaneOrientation.areaForm (B - A) (C - A) ≠ 0 := by
    simp only [A, B, C, pt_sub, areaForm_pt]
    rw [show (1 - -1) * (v - 0) - (0 - 0) * (-u - -1) = 2 * v by ring]
    exact mul_ne_zero two_ne_zero hv
  have hACD_a : EuclideanGeometry.stdPlaneOrientation.areaForm (C - A) (D - A) ≠ 0 := by
    simp only [A, C, D, pt_sub, areaForm_pt]
    rw [show (-u - -1) * (v - 0) - (v - 0) * (u - -1) = -2 * u * v by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hu₀.ne') hv
  let T_ABC := mkT S A B C (by simp [S]) (by simp [S]) (by simp [S]) hAB hBC hAC.symm
  let T_ACD := mkT S A C D (by simp [S]) (by simp [S]) (by simp [S]) hAC hCD hAD.symm
  let T_AEB := mkT S A E B (by simp [S]) (by simp [S]) (by simp [S]) hAE hEB hAB.symm
  let T_AEF := mkT S A E F (by simp [S]) (by simp [S]) (by simp [S]) hAE hEF hAF.symm
  exact four_ge_false_of_le hcount T_ABC T_ACD T_AEB T_AEF
    (triple_not_cong (case4_abc_ne_acd hu₀ hu₁))
    (triple_not_cong (not_cong_of_area_zero hABC_a hEB0))
    (triple_not_cong (not_cong_of_area_zero hABC_a hEF0))
    (triple_not_cong (not_cong_of_area_zero hACD_a hEB0))
    (triple_not_cong (not_cong_of_area_zero hACD_a hEF0))
    (triple_not_cong (not_cong_of_sqMs_sum_ne (by rw [sqMs_pt]) (by rw [sqMs_pt])
      (by nlinarith)))

private lemma case4_subcase4a {u v w z : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) (hv : v ≠ 0)
    (hsub4a : (1 + u) ^ 2 + v ^ 2 < 4) (hw₀ : 0 < w) (hw₁ : w < 1)
    (hcard : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, pt (-w) z, pt w z} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, pt (-w) z, pt w z} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, pt (-w) z, pt w z} :
      Set Plane).distinctTriangleCount ≤ 3)
    (hnokite : NoDiameterKite ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, pt (-w) z, pt w z} :
      Set Plane))
    (hnopara : NoDiameterParallelogram ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, pt (-w) z,
      pt w z} : Set Plane)) : False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt (-u) v; set D := pt u v
  set E := pt (-w) z; set F := pt w z; set S : Set Plane := {A, B, C, D, E, F}
  have hne := ne_of_ncard_six hcard
  obtain ⟨hAB, hAC, hAD, hBC, _, hCD⟩ := trap_ne_base hu₀ hv
  have hAE := hne 0 4 (by decide); have hAF := hne 0 5 (by decide)
  have hBE := hne 1 4 (by decide); have hCE := hne 2 4 (by decide)
  have hCF := hne 2 5 (by decide); have hDE := hne 3 4 (by decide)
  have hDF := hne 3 5 (by decide); have hEF := hne 4 5 (by decide)
  have h_ABC_ACD := case4_abc_ne_acd (v := v) hu₀ hu₁
  have h_EAB_ABC := case4_no_xab_abc S E (by simp [S]) (by simp [S, C]) hAE.symm hBE.symm hCE.symm
    hDE.symm hAC.symm hBC.symm hdiam hnokite hnopara
  have hACD_ms : sqMs A C D = {(1 - u) ^ 2 + v ^ 2, 4 * u ^ 2, (1 + u) ^ 2 + v ^ 2} := by
    rw [sqMs_pt, show (-1 - -u) ^ 2 + (0 - v) ^ 2 = (1 - u) ^ 2 + v ^ 2 by ring,
      show (-u - u) ^ 2 + (v - v) ^ 2 = 4 * u ^ 2 by ring,
      show (u - -1) ^ 2 + (v - 0) ^ 2 = (1 + u) ^ 2 + v ^ 2 by ring]
  have h4ACD : ∀ P Q R : Plane, (4 : ℝ) ∈ sqMs P Q R →
      ¬ ({P, Q, R} : Set Plane).AreCongruent {A, C, D} := fun P Q R h4 hc ↦
    not_cong_of_four_mem hACD_ms (by nlinarith) (by nlinarith) hsub4a h4 hc.symm
  have h_EAB_ACD : ¬ ({E, A, B} : Set Plane).AreCongruent {A, C, D} :=
    h4ACD E A B (by rw [sqMs_pt, show (-1 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 = 4 by norm_num]; simp)
  have h_AEF_AEB : ¬ ({A, E, F} : Set Plane).AreCongruent {A, E, B} :=
    not_cong_of_sqMs_sum_ne (by rw [sqMs_pt]) (by rw [sqMs_pt]) (by nlinarith)
  let T_ABC := mkT S A B C (by simp [S]) (by simp [S]) (by simp [S]) hAB hBC hAC.symm
  let T_ACD := mkT S A C D (by simp [S]) (by simp [S]) (by simp [S]) hAC hCD hAD.symm
  let T_AEB := mkT S A E B (by simp [S]) (by simp [S]) (by simp [S]) hAE hBE.symm hAB.symm
  have h_bot : ∀ (X Y Z : Plane) (hX : X ∈ S) (hY : Y ∈ S) (hZ : Z ∈ S)
      (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hZX : Z ≠ X),
      ¬ ({X, Y, Z} : Set Plane).AreCongruent {A, B, C} →
      ¬ ({X, Y, Z} : Set Plane).AreCongruent {A, C, D} →
      ¬ ({X, Y, Z} : Set Plane).AreCongruent {A, E, B} → False :=
    fun X Y Z hX hY hZ hXY hYZ hZX hc1 hc2 hc3 ↦
      four_ge_false_of_le hcount T_ABC T_ACD T_AEB (mkT S X Y Z hX hY hZ hXY hYZ hZX)
        (triple_not_cong h_ABC_ACD)
        (triple_not_cong (fun h ↦ h_EAB_ABC (by rw [set3_swap12 A E B] at h; exact h.symm)))
        (triple_not_cong (fun h ↦ hc1 h.symm))
        (triple_not_cong (fun h ↦ h_EAB_ACD (by rw [set3_swap12 A E B] at h; exact h.symm)))
        (triple_not_cong (fun h ↦ hc2 h.symm)) (triple_not_cong (fun h ↦ hc3 h.symm))
  have h_AEF_in : ({A, E, F} : Set Plane).AreCongruent {A, B, C} ∨
      ({A, E, F} : Set Plane).AreCongruent {A, C, D} := by
    by_contra! hnot
    exact h_bot A E F (by simp [S]) (by simp [S]) (by simp [S]) hAE hEF hAF.symm
      hnot.1 hnot.2 h_AEF_AEB
  have hdAF := dist_sq_le_four_of_diam hdiam (by simp [S] : A ∈ S) (by simp [S] : F ∈ S)
  simp only [A, F, dist_pt_sq] at hdAF
  rcases h_AEF_in with h_abc | h_acd
  · have hms := areCongruent_iff_sqMs.mp h_abc
    have h4mem : (4 : ℝ) ∈ sqMs A E F := by
      rw [hms, sqMs_pt, show (-1 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 = 4 by norm_num]; simp
    rw [sqMs_pt] at h4mem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h4mem
    have hAF4 : (1 + w) ^ 2 + z ^ 2 = 4 := by rcases h4mem with h | h | h <;> nlinarith
    have hz2 : z ^ 2 = 3 - 2 * w - w ^ 2 := by linarith
    have hw1' : 0 < 1 - w := sub_pos.mpr hw₁
    have ha := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
      h_abc
    simp only [A, B, C, E, F, pt_sub, areaForm_pt] at ha
    rw [show (-w - -1) * (z - 0) - (z - 0) * (w - -1) = -2 * w * z by ring,
      show (1 - -1) * (v - 0) - (0 - 0) * (-u - -1) = 2 * v by ring] at ha
    have hsq := congrArg (· ^ 2) ha; rw [sq_abs, sq_abs] at hsq
    have hv2 : v ^ 2 = (w * z) ^ 2 := by linarith
    have hmsL : sqMs A E F = {4 - 4 * w, 4 * w ^ 2, 4} := by
      rw [sqMs_pt, show (-1 - -w) ^ 2 + (0 - z) ^ 2 = 4 - 4 * w by linarith [hAF4],
        show (-w - w) ^ 2 + (z - z) ^ 2 = 4 * w ^ 2 by ring,
        show (w - -1) ^ 2 + (z - 0) ^ 2 = 4 by linarith [hAF4]]
    have hmsR : sqMs A B C = {4, (1 + u) ^ 2 + v ^ 2, (1 - u) ^ 2 + v ^ 2} := by
      rw [sqMs_pt, show (-1 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 = 4 by norm_num,
        show (1 - -u) ^ 2 + (0 - v) ^ 2 = (1 + u) ^ 2 + v ^ 2 by ring,
        show (-u - -1) ^ 2 + (v - 0) ^ 2 = (1 - u) ^ 2 + v ^ 2 by ring]
    rw [hmsL, hmsR] at hms
    have hms_AEB : sqMs A E B = {4 - 4 * w, 4, 4} := by
      rw [sqMs_pt, show (-1 - -w) ^ 2 + (0 - z) ^ 2 = 4 - 4 * w by linarith [hAF4],
        show (-w - 1) ^ 2 + (z - 0) ^ 2 = 4 by linarith [hAF4],
        show (1 - -1 : ℝ) ^ 2 + (0 - 0) ^ 2 = 4 by norm_num]
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left ((ms3_rot 4 _ _).trans hms)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hu_eq : u = 1 - w - w ^ 2 := by linarith
      have hms_ACF : sqMs A C F = {4 * w ^ 2, dist C F ^ 2, 4} := by
        rw [sqMs, dist_comm F A,
          show dist A C ^ 2 = 4 * w ^ 2 by simp only [A, C, dist_pt_sq]; linarith,
          show dist A F ^ 2 = 4 by simp only [A, F, dist_pt_sq]; linarith]
      have hms_ABC' : sqMs A B C = {4, 4 - 4 * w, 4 * w ^ 2} := by rw [hmsR, h1, h2]
      have h_ACF_AEB : ¬ ({A, C, F} : Set Plane).AreCongruent {A, E, B} := fun hc ↦ by
        have hm := areCongruent_iff_sqMs.mp hc; rw [hms_ACF, hms_AEB] at hm
        rcases ms_pair_eq_iff.mp (ms_triple_cancel_last hm) with ⟨hc1, _⟩ | ⟨hc1, _⟩ <;> nlinarith
      have h_ACF_ABC : ¬ ({A, C, F} : Set Plane).AreCongruent {A, B, C} := fun hc ↦ by
        have hm := areCongruent_iff_sqMs.mp hc; rw [hms_ACF, hms_ABC'] at hm
        have hp := ms_pair_eq_iff.mp (ms_triple_cancel_left
          ((ms3_rot 4 _ _).trans (hm.trans (ms3_swap23 4 _ _))))
        have hCF4 : dist C F ^ 2 = 4 - 4 * w := by rcases hp with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
        simp only [C, F, dist_pt_sq] at hCF4
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv2 with hvz | hvz
        · have : (u + w) ^ 2 + (z - v) ^ 2 - (4 - 4 * w) = 4 * w * (w - 1) := by
            rw [hu_eq, hvz]; linear_combination (1 - w) ^ 2 * hz2
          nlinarith [mul_pos hw₀ hw1']
        · have : (u + w) ^ 2 + (z - v) ^ 2 - (4 - 4 * w) = 4 * w * (w + 2) * (1 - w) := by
            rw [hu_eq, hvz]; linear_combination (w + 1) ^ 2 * hz2
          linarith [show 0 < 4 * w * (w + 2) * (1 - w) by positivity]
      exact h_bot A C F (by simp [S]) (by simp [S]) (by simp [S]) hAC hCF hAF.symm
        h_ACF_ABC (h4ACD A C F (by rw [hms_ACF]; simp)) h_ACF_AEB
    · have hu_eq : u = w ^ 2 + w - 1 := by linarith
      have hms_ABC' : sqMs A B C = {4, 4 * w ^ 2, 4 - 4 * w} := by rw [hmsR, h1, h2]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv2 with hvz | hvz
      · have hms_ACF : sqMs A C F = {4 - 4 * w, dist C F ^ 2, 4} := by
          rw [sqMs, dist_comm F A,
            show dist A C ^ 2 = 4 - 4 * w by simp only [A, C, dist_pt_sq]; linarith,
            show dist A F ^ 2 = 4 by simp only [A, F, dist_pt_sq]; linarith]
        have h_ACF_AEB : ¬ ({A, C, F} : Set Plane).AreCongruent {A, E, B} := fun hc ↦ by
          have hm := areCongruent_iff_sqMs.mp hc; rw [hms_ACF, hms_AEB] at hm
          have hCF4 : dist C F ^ 2 = 4 := ms_pair_eq_iff.mp
            (ms_triple_cancel_left hm) |>.elim (fun ⟨h, _⟩ ↦ h) (fun ⟨h, _⟩ ↦ h)
          simp only [C, F, dist_pt_sq] at hCF4
          have : 4 - ((u + w) ^ 2 + (z - v) ^ 2) = 4 * w * (1 - w) * (3 + w) := by
            rw [hu_eq, hvz]; linear_combination -(1 - w) ^ 2 * hz2
          linarith [show 0 < 4 * w * (1 - w) * (3 + w) by positivity]
        have h_ACF_ABC : ¬ ({A, C, F} : Set Plane).AreCongruent {A, B, C} := fun hc ↦ by
          have hm := areCongruent_iff_sqMs.mp hc; rw [hms_ACF, hms_ABC'] at hm
          have hp := ms_pair_eq_iff.mp (ms_triple_cancel_last
            ((ms3_rot (4 - 4 * w) _ _).symm.trans hm))
          have hCFw : dist C F ^ 2 = 4 * w ^ 2 := by
            rcases hp with ⟨_, h⟩ | ⟨h, _⟩ <;> nlinarith
          simp only [C, F, dist_pt_sq] at hCFw
          have : (u + w) ^ 2 + (z - v) ^ 2 - 4 * w ^ 2 = 4 * (w - 1) * (u + w) := by
            rw [hu_eq, hvz]; linear_combination (1 - w) ^ 2 * hz2
          linarith [show 0 < 4 * (1 - w) * (u + w) by positivity]
        exact h_bot A C F (by simp [S]) (by simp [S]) (by simp [S]) hAC hCF hAF.symm
          h_ACF_ABC (h4ACD A C F (by rw [hms_ACF]; simp)) h_ACF_AEB
      · have hms_DEF : sqMs D E F = {4, 4 * w ^ 2, dist F D ^ 2} := by
          rw [sqMs, show dist D E ^ 2 = 4 by
              simp only [D, E, dist_pt_sq]; rw [hu_eq, hvz]; linear_combination (w + 1) ^ 2 * hz2,
            show dist E F ^ 2 = 4 * w ^ 2 by simp only [E, F, dist_pt_sq]; ring]
        have h_DEF_AEB : ¬ ({D, E, F} : Set Plane).AreCongruent {A, E, B} := fun hc ↦ by
          have hm := areCongruent_iff_sqMs.mp hc; rw [hms_DEF, hms_AEB] at hm
          rcases ms_pair_eq_iff.mp (ms_triple_cancel_left (hm.trans (ms3_swap12 _ 4 4))) with
            ⟨hw4, _⟩ | ⟨hw4, _⟩ <;> nlinarith
        have h_DEF_ABC : ¬ ({D, E, F} : Set Plane).AreCongruent {A, B, C} := fun hc ↦ by
          have hm := areCongruent_iff_sqMs.mp hc; rw [hms_DEF, hms_ABC'] at hm
          have hFD_eq : dist F D ^ 2 = 4 - 4 * w := by
            rcases ms_pair_eq_iff.mp (ms_triple_cancel_left hm) with ⟨_, h⟩ | ⟨h1, h2⟩ <;>
              linarith
          simp only [F, D, dist_pt_sq] at hFD_eq
          have : (w - u) ^ 2 + (z - v) ^ 2 - (4 - 4 * w) = 4 * w * (w + 2) * (1 - w) := by
            rw [hu_eq, hvz]; linear_combination (w + 1) ^ 2 * hz2
          linarith [show 0 < 4 * w * (w + 2) * (1 - w) by positivity]
        exact h_bot D E F (by simp [S]) (by simp [S]) (by simp [S]) hDE hEF hDF.symm
          h_DEF_ABC (h4ACD D E F (by rw [hms_DEF]; simp)) h_DEF_AEB
  · have hms := areCongruent_iff_sqMs.mp h_acd; rw [sqMs_pt, sqMs_pt] at hms
    have hms' : ({(1 - w) ^ 2 + z ^ 2, 4 * w ^ 2, (1 + w) ^ 2 + z ^ 2} : Multiset ℝ) =
        {(1 - u) ^ 2 + v ^ 2, 4 * u ^ 2, (1 + u) ^ 2 + v ^ 2} := by
      convert hms using 2 <;> ring_nf
    have hmax := ms3_max_eq (by nlinarith) (by nlinarith [sq_nonneg z])
      (by nlinarith) (by nlinarith [sq_nonneg v]) hms'
    rw [hmax] at hms'
    have hpair := ms_pair_eq_iff.mp (ms_triple_cancel_last hms')
    have hwu_case : (w = u) ∨ (w = 1 - u ∧ v ^ 2 = 3 * (1 - u) ^ 2 ∧ z ^ 2 = 3 * u ^ 2) := by
      rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Or.inl (by nlinarith)
      · rcases mul_eq_zero.mp (by linarith : (w - u) * (w + u - 1) = 0) with hw_eq | hwu
        · exact Or.inl (by linarith)
        · have hw_eq : w = 1 - u := by linarith
          exact Or.inr ⟨hw_eq, by rw [hw_eq] at h2; linarith, by rw [hw_eq] at h1; linarith⟩
    rcases hwu_case with hw_eq | ⟨hw_eq, hv_eq, hz_eq⟩
    · have hz2 : z ^ 2 = v ^ 2 := by rw [hw_eq] at hmax; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2 with hz_v | hz_nv
      · exact hCE (plane_ext (by simp [C, E, hw_eq]) (by simp [C, E, hz_v]))
      · exact noKite_neg_y hnokite hdiam (by simp [S] : C ∈ S) (by simp [S] : E ∈ S)
          hAC hAE hBC hBE hCE
          (plane_ext (by simp [C, E, hw_eq]) (by simp [C, E, hz_nv]))
    · have hms_AFD : sqMs A F D =
          {4 - 4 * u + 4 * u ^ 2, dist F D ^ 2, 4 - 4 * u + 4 * u ^ 2} := by
        rw [sqMs, dist_comm D A,
          show dist A F ^ 2 = 4 - 4 * u + 4 * u ^ 2 by
            simp only [A, F, dist_pt_sq]; rw [hw_eq]; linear_combination hz_eq,
          show dist A D ^ 2 = 4 - 4 * u + 4 * u ^ 2 by
            simp only [A, D, dist_pt_sq]; linear_combination hv_eq]
      have h_AFD_ABC : ¬ ({A, F, D} : Set Plane).AreCongruent {A, B, C} := fun hc ↦ by
        have hm := areCongruent_iff_sqMs.mp hc
        rw [hms_AFD, sqMs_pt, show (-1 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 = 4 by norm_num,
          show (1 - -u) ^ 2 + (0 - v) ^ 2 = 4 - 4 * u + 4 * u ^ 2 by linear_combination hv_eq,
          show (-u - -1) ^ 2 + (v - 0) ^ 2 = 4 * (1 - u) ^ 2 by
            linear_combination hv_eq] at hm
        rcases ms_pair_eq_iff.mp (ms_triple_cancel_left (hm.trans (ms3_swap12 _ _ _))) with
          ⟨_, h⟩ | ⟨_, h⟩ <;> nlinarith only [hu₀, hu₁, h]
      have h_AFD_ACD : ¬ ({A, F, D} : Set Plane).AreCongruent {A, C, D} := fun hc ↦ by
        have hm := areCongruent_iff_sqMs.mp hc
        rw [hms_AFD, sqMs_pt,
          show (-1 - -u) ^ 2 + (0 - v) ^ 2 = 4 * (1 - u) ^ 2 by linear_combination hv_eq,
          show (-u - u) ^ 2 + (v - v) ^ 2 = 4 * u ^ 2 by ring,
          show (u - -1) ^ 2 + (v - 0) ^ 2 = 4 - 4 * u + 4 * u ^ 2 by
            linear_combination hv_eq] at hm
        rcases ms_pair_eq_iff.mp (ms_triple_cancel_last hm) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          nlinarith only [hu₀, hu₁, h]
      have h_AFD_AEB : ¬ ({A, F, D} : Set Plane).AreCongruent {A, E, B} := fun hc ↦ by
        have hm := areCongruent_iff_sqMs.mp hc
        rw [hms_AFD, sqMs_pt, hw_eq,
          show (-1 - -(1 - u)) ^ 2 + (0 - z) ^ 2 = 4 * u ^ 2 by linear_combination hz_eq,
          show (-(1 - u) - 1) ^ 2 + (z - 0) ^ 2 = 4 - 4 * u + 4 * u ^ 2 by
            linear_combination hz_eq,
          show (1 - -1 : ℝ) ^ 2 + (0 - 0) ^ 2 = 4 by norm_num] at hm
        rcases ms_pair_eq_iff.mp (ms_triple_cancel_left (hm.trans (ms3_swap12 _ _ _))) with
          ⟨_, h⟩ | ⟨_, h⟩ <;> nlinarith only [hu₀, hu₁, h]
      exact h_bot A F D (by simp [S]) (by simp [S]) (by simp [S]) hAF hDF.symm hAD.symm
        h_AFD_ABC h_AFD_ACD h_AFD_AEB

private lemma trap4b_abc_ms {u v : ℝ} (hv2 : v ^ 2 = 3 - 2 * u - u ^ 2) :
    sqMs (pt (-1) 0) (pt 1 0) (pt (-u) v) = {4, 4, 4 - 4 * u} := by
  rw [sqMs_pt, show (-1 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 = 4 by norm_num,
    show (1 - -u) ^ 2 + (0 - v) ^ 2 = 4 by linarith [hv2],
    show (-u - -1) ^ 2 + (v - 0) ^ 2 = 4 - 4 * u by linarith [hv2]]

private lemma trap4b_acd_ms {u v : ℝ} (hv2 : v ^ 2 = 3 - 2 * u - u ^ 2) :
    sqMs (pt (-1) 0) (pt (-u) v) (pt u v) = {4 - 4 * u, 4 * u ^ 2, 4} := by
  rw [sqMs_pt, show (-1 - -u) ^ 2 + (0 - v) ^ 2 = 4 - 4 * u by linarith [hv2],
    show (-u - u) ^ 2 + (v - v) ^ 2 = 4 * u ^ 2 by ring,
    show (u - -1) ^ 2 + (v - 0) ^ 2 = 4 by linarith [hv2]]

private lemma case4_subcase4b_i {u v : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) (hv : 0 < v)
    (hv2 : v ^ 2 = 3 - 2 * u - u ^ 2)
    (hcount : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v,
      pt (1 - u - u ^ 2) (u * v)} : Set Plane).distinctTriangleCount ≤ 3) : False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt (-u) v; set D := pt u v
  set E := pt (1 - u - u ^ 2) (u * v); set S5 : Set Plane := {A, B, C, D, E}
  obtain ⟨hAB, hAC, hAD, hBC, _, hCD⟩ := trap_ne_base hu₀ hv.ne'
  have hEA_sq : dist E A ^ 2 = 4 - 4 * u := by
    simp only [E, A, dist_pt_sq]; linear_combination u ^ 2 * hv2
  have hEB_sq : dist E B ^ 2 = 4 * u ^ 2 := by
    simp only [E, B, dist_pt_sq]; linear_combination u ^ 2 * hv2
  have hCE_sq : dist C E ^ 2 = 4 * (1 - u) ^ 2 := by
    simp only [C, E, dist_pt_sq]; linear_combination (1 - u) ^ 2 * hv2
  have hEA : E ≠ A := fun h ↦ by rw [h, dist_self, zero_pow two_ne_zero] at hEA_sq; linarith
  have hEB : E ≠ B := fun h ↦ by
    rw [h, dist_self, zero_pow two_ne_zero] at hEB_sq; nlinarith [sq_pos_of_pos hu₀]
  have hCE : C ≠ E := fun h ↦ by
    rw [h, dist_self, zero_pow two_ne_zero] at hCE_sq; nlinarith [sq_pos_of_pos (sub_pos.mpr hu₁)]
  let T_BCE := mkT S5 B C E (by simp [S5]) (by simp [S5]) (by simp [S5]) hBC hCE hEB
  let T_ACE := mkT S5 A C E (by simp [S5]) (by simp [S5]) (by simp [S5]) hAC hCE hEA
  let T_ABC := mkT S5 A B C (by simp [S5]) (by simp [S5]) (by simp [S5]) hAB hBC hAC.symm
  let T_ACD := mkT S5 A C D (by simp [S5]) (by simp [S5]) (by simp [S5]) hAC hCD hAD.symm
  have hBCE0 : EuclideanGeometry.stdPlaneOrientation.areaForm (C - B) (E - B) = 0 := by
    simp only [B, C, E, pt_sub, areaForm_pt]; ring
  have hBCE_zero : ∀ X Y Z : Plane,
      EuclideanGeometry.stdPlaneOrientation.areaForm (Y - X) (Z - X) ≠ 0 →
      ¬ ({B, C, E} : Set Plane).AreCongruent {X, Y, Z} := fun _ _ _ hne hc ↦
    not_cong_of_area_zero hne hBCE0 hc.symm
  have hACE_ms : sqMs A C E = {4 - 4 * u, 4 * (1 - u) ^ 2, 4 - 4 * u} := by
    have hAC_sq : dist A C ^ 2 = 4 - 4 * u := by simp only [A, C, dist_pt_sq]; linarith [hv2]
    rw [sqMs, hAC_sq, hCE_sq, hEA_sq]
  refine four_ge_false_of_le hcount T_BCE T_ACE T_ABC T_ACD
    (triple_not_cong (hBCE_zero A C E (by
      simp only [A, C, E, pt_sub, areaForm_pt]
      rw [show (-u - -1) * (u * v - 0) - (v - 0) * (1 - u - u ^ 2 - -1) =
        2 * v * (u - 1) by ring]
      exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hu₁.ne))))
    (triple_not_cong (hBCE_zero A B C (by
      simp only [A, B, C, pt_sub, areaForm_pt]
      rw [show (1 - -1) * (v - 0) - (0 - 0) * (-u - -1) = 2 * v by ring]; linarith)))
    (triple_not_cong (hBCE_zero A C D (by
      simp only [A, C, D, pt_sub, areaForm_pt]
      rw [show (-u - -1) * (v - 0) - (v - 0) * (u - -1) = -2 * u * v by ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hu₀.ne') hv.ne')))
    (triple_not_cong (not_cong_of_four_mem hACE_ms (by linarith) (by nlinarith) (by linarith)
      (by rw [trap4b_abc_ms hv2]; simp)))
    (triple_not_cong (not_cong_of_four_mem hACE_ms (by linarith) (by nlinarith) (by linarith)
      (by rw [trap4b_acd_ms hv2]; simp)))
    (triple_not_cong (case4_abc_ne_acd hu₀ hu₁))

private lemma case4_subcase4b_ii_ne {u v : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) (hv : 0 < v)
    (hv2 : v ^ 2 = 3 - 2 * u - u ^ 2) (hphi : 1 - u - u ^ 2 ≠ 0)
    (hdED : dist (pt (u ^ 2 + u - 1) (-u * v)) (pt u v) ^ 2 ≤ 4)
    (hcount : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v,
      pt (u ^ 2 + u - 1) (-u * v)} : Set Plane).distinctTriangleCount ≤ 3) : False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt (-u) v; set D := pt u v
  set E := pt (u ^ 2 + u - 1) (-u * v); set S5 : Set Plane := {A, B, C, D, E}
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩ := trap_ne_base hu₀ hv.ne'
  have hED_sq : dist E D ^ 2 = 4 * (1 + u) ^ 2 * (1 - u) := by
    simp only [E, D, dist_pt_sq]; linear_combination (1 + u) ^ 2 * hv2
  have hED_pos : 0 < dist E D ^ 2 := by rw [hED_sq]; positivity
  have hED_lt : dist E D ^ 2 < 4 := by
    have hdiff : dist E D ^ 2 - 4 = 4 * u * (1 - u - u ^ 2) := by rw [hED_sq]; ring
    exact lt_of_le_of_ne hdED (fun h ↦ hphi (by nlinarith))
  have hEC_sq : dist E C ^ 2 = 4 := by
    simp only [E, C, dist_pt_sq]; linear_combination (1 + u) ^ 2 * hv2
  have hBE_sq : dist B E ^ 2 = 4 - 4 * u := by
    simp only [B, E, dist_pt_sq]; linear_combination u ^ 2 * hv2
  have hBD_sq : dist B D ^ 2 = 4 - 4 * u := by simp only [B, D, dist_pt_sq]; linarith [hv2]
  have hDE : D ≠ E := fun h ↦ hED_pos.ne' (by rw [h, dist_self, zero_pow two_ne_zero])
  have hCE : C ≠ E := fun h ↦ by
    rw [h, dist_self, zero_pow two_ne_zero] at hEC_sq; norm_num at hEC_sq
  have hBE : B ≠ E := fun h ↦ by rw [h, dist_self, zero_pow two_ne_zero] at hBE_sq; linarith
  let T_ABC := mkT S5 A B C (by simp [S5]) (by simp [S5]) (by simp [S5]) hAB hBC hAC.symm
  let T_ACD := mkT S5 A C D (by simp [S5]) (by simp [S5]) (by simp [S5]) hAC hCD hAD.symm
  let T_BDE := mkT S5 B D E (by simp [S5]) (by simp [S5]) (by simp [S5]) hBD hDE hBE.symm
  let T_DEC := mkT S5 D E C (by simp [S5]) (by simp [S5]) (by simp [S5]) hDE hCE.symm hCD
  have hBDE_ms : sqMs B D E = {4 - 4 * u, dist E D ^ 2, 4 - 4 * u} := by
    rw [sqMs, dist_comm D E, dist_comm E B, hBD_sq, hBE_sq]
  have hDEC_ms : sqMs D E C = {dist E D ^ 2, 4, 4 * u ^ 2} := by
    have hCD_sq : dist C D ^ 2 = 4 * u ^ 2 := by simp only [C, D, dist_pt_sq]; ring
    rw [sqMs, dist_comm D E, hEC_sq, hCD_sq]
  have hDEC_ABC : ¬ ({D, E, C} : Set Plane).AreCongruent {A, B, C} := fun hc ↦ by
    have hm := areCongruent_iff_sqMs.mp hc; rw [hDEC_ms, trap4b_abc_ms hv2] at hm
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_left ((ms3_swap12 _ _ _).trans hm)) with
      ⟨h, _⟩ | ⟨_, h⟩ <;> nlinarith
  have hDEC_ACD : ¬ ({D, E, C} : Set Plane).AreCongruent {A, C, D} := fun hc ↦ by
    have hm := areCongruent_iff_sqMs.mp hc; rw [hDEC_ms, trap4b_acd_ms hv2] at hm
    have hp := ms_pair_eq_iff.mp (ms_triple_cancel_last (hm.trans (ms3_swap23 _ _ _)))
    have hed : dist E D ^ 2 = 4 - 4 * u :=
      hp.elim (fun ⟨h, _⟩ ↦ h) (fun ⟨_, _⟩ ↦ by exfalso; nlinarith)
    rw [hED_sq] at hed
    have hpos : 0 < 4 * u * (u + 2) * (1 - u) := by positivity
    nlinarith [show 4 * (1 + u) ^ 2 * (1 - u) - (4 - 4 * u) =
      4 * u * (u + 2) * (1 - u) by ring]
  refine four_ge_false_of_le hcount T_ABC T_ACD T_BDE T_DEC
    (triple_not_cong (case4_abc_ne_acd hu₀ hu₁))
    (triple_not_cong (fun h ↦ not_cong_of_four_mem hBDE_ms (by linarith) hED_lt (by linarith)
      (by rw [trap4b_abc_ms hv2]; simp) h.symm))
    (triple_not_cong (fun h ↦ hDEC_ABC h.symm))
    (triple_not_cong (fun h ↦ not_cong_of_four_mem hBDE_ms (by linarith) hED_lt (by linarith)
      (by rw [trap4b_acd_ms hv2]; simp) h.symm))
    (triple_not_cong (fun h ↦ hDEC_ACD h.symm))
    (triple_not_cong (not_cong_of_four_mem hBDE_ms (by linarith) hED_lt (by linarith)
      (by rw [hDEC_ms]; simp)))

private lemma case4_subcase4b_ii_pent {u v : ℝ} (hu₀ : 0 < u) (hv : 0 < v)
    (hv2 : v ^ 2 = 3 - 2 * u - u ^ 2) (hphi : 1 - u - u ^ 2 = 0) {F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v,
      pt (u ^ 2 + u - 1) (-u * v), F} : Set Plane).ncard = 6)
    (hcount : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v,
      pt (u ^ 2 + u - 1) (-u * v), F} : Set Plane).distinctTriangleCount ≤ 3) : False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt (-u) v; set D := pt u v
  set E := pt (u ^ 2 + u - 1) (-u * v)
  have hu_sq : u ^ 2 = 1 - u := by linarith
  have h5 : (2 * u + 1) ^ 2 = 5 := by linear_combination 4 * hu_sq
  have hq : Real.sqrt 5 = 2 * u + 1 :=
    (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr (by nlinarith)
  set C₁ := Real.cos (2 * Real.pi / 5); set S₁ := Real.sin (2 * Real.pi / 5)
  have hS1_pos : 0 < S₁ :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hC1 : C₁ = u / 2 := by
    dsimp only [C₁]
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five,
      hq]; linear_combination (1 / 2 : ℝ) * hu_sq
  have hS1_sq : S₁ ^ 2 = (3 + u) / 4 := by
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
    change S₁ ^ 2 + C₁ ^ 2 = 1 at h; rw [hC1] at h; linear_combination h - (1 / 4 : ℝ) * hu_sq
  have hC2 : Real.cos (4 * Real.pi / 5) = -(u + 1) / 2 := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five, hq]; ring
  have hS2 : Real.sin (4 * Real.pi / 5) = S₁ * u := by
    rw [show 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) by ring, Real.sin_two_mul]
    change 2 * S₁ * C₁ = S₁ * u; rw [hC1]; ring
  have hv_eq : v = (2 * u + 1) / (2 * S₁) := by
    refine eq_div_of_mul_eq (by positivity) ((sq_eq_sq₀ (by positivity) (by positivity)).mp ?_)
    calc (v * (2 * S₁)) ^ 2 = 4 * S₁ ^ 2 * v ^ 2 := by ring
      _ = (3 + u) * (3 - 2 * u - u ^ 2) := by rw [hS1_sq, hv2]; ring
      _ = (2 * u + 1) ^ 2 := by linear_combination (u + 8) * hphi
  have h_uv : (C₁ - 1) / S₁ = -u * v := by
    rw [hC1, hv_eq, show u / 2 - 1 = -u * (2 * u + 1) / 2 by linear_combination -hphi]; ring
  set p := Polygon.regular 5 (pt 0 (C₁ / S₁)) (1 / S₁) (-Real.pi / 2)
  have hp_eval : ∀ k : Fin 5, p k = pt (Real.sin (2 * Real.pi * (k : ℕ) / 5) / S₁)
      ((C₁ - Real.cos (2 * Real.pi * (k : ℕ) / 5)) / S₁) := fun k ↦ by
    refine plane_ext ?_ ?_
    · simp only [p, Polygon.regular_apply, pt_apply_zero, zero_add, ↓reduceIte]
      rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_add, Real.cos_neg,
        Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]; ring_nf
    · simp only [p, Polygon.regular_apply, pt_apply_one, one_ne_zero, ↓reduceIte]
      rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_add, Real.sin_neg,
        Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two]; ring_nf
  have hp0 : p 0 = E := by
    rw [hp_eval 0]; simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.sin_zero,
      Real.cos_zero, zero_div]
    exact plane_ext (by simp [E]; linarith [hphi]) (by simp [E, h_uv])
  have hp1 : p 1 = B := by
    rw [hp_eval 1]; exact plane_ext (by simp [B, S₁, div_self hS1_pos.ne']) (by simp [B, C₁])
  have hp2 : p 2 = D := by
    rw [hp_eval 2, show 2 * Real.pi * ((2 : Fin 5) : ℕ) / 5 =
      4 * Real.pi / 5 by norm_num; ring, hS2, hC2]
    exact plane_ext (by simp only [D, pt_apply_zero]; field_simp [hS1_pos.ne'])
      (by simp only [D, pt_apply_one]; rw [hC1, hv_eq]; field_simp [hS1_pos.ne']; ring)
  have hp3 : p 3 = C := by
    rw [hp_eval 3, show 2 * Real.pi * ((3 : Fin 5) : ℕ) / 5 =
      2 * Real.pi - 4 * Real.pi / 5 by norm_num; ring,
      Real.sin_two_pi_sub, Real.cos_two_pi_sub, hS2, hC2]
    exact plane_ext (by simp only [C, pt_apply_zero]; field_simp [hS1_pos.ne'])
      (by simp only [C, pt_apply_one]; rw [hC1, hv_eq]; field_simp [hS1_pos.ne']; ring)
  have hp4 : p 4 = A := by
    rw [hp_eval 4, show 2 * Real.pi * ((4 : Fin 5) : ℕ) / 5 =
      2 * Real.pi - 2 * Real.pi / 5 by norm_num; ring, Real.sin_two_pi_sub, Real.cos_two_pi_sub]
    exact plane_ext (by simp [A, S₁, neg_div, div_self hS1_pos.ne']) (by simp [A, C₁])
  have hne := ne_of_ncard_six hcard
  have hF_not : F ∉ p.vertexSet := by
    rintro ⟨k, hk⟩; fin_cases k
    exacts [hne 4 5 (by decide) (hp0.symm.trans hk), hne 1 5 (by decide) (hp1.symm.trans hk),
      hne 3 5 (by decide) (hp2.symm.trans hk), hne 2 5 (by decide) (hp3.symm.trans hk),
      hne 0 5 (by decide) (hp4.symm.trans hk)]
  have hvs : p.vertexSet = {A, B, C, D, E} := by
    ext P; simp only [Polygon.mem_vertexSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
    · fin_cases k <;> simp [← hk, hp0, hp1, hp2, hp3, hp4]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      exacts [⟨4, hp4⟩, ⟨1, hp1⟩, ⟨3, hp3⟩, ⟨2, hp2⟩, ⟨0, hp0⟩]
  have h4 := regular_pentagon_add_point_four_triangles (pt 0 (C₁ / S₁)) (by positivity)
    (-Real.pi / 2) hF_not
  rw [hvs, show insert F ({A, B, C, D, E} : Set Plane) = {A, B, C, D, E, F} by
    ext P; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] at h4
  exact absurd (h4.trans hcount) (by norm_num)

private lemma case4_subcase4b_norm {u v : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) (hv : 0 < v)
    (hv2 : v ^ 2 = 3 - 2 * u - u ^ 2) {E F : Plane}
    (hEA_sq : dist E (pt (-1) 0) ^ 2 = 4 * u ^ 2) (hEB_sq : dist E (pt 1 0) ^ 2 = 4 - 4 * u)
    (hcard : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} :
      Set Plane).distinctTriangleCount ≤ 3) : False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt (-u) v; set D := pt u v
  rw [← pt_eta E] at hEA_sq hEB_sq; simp only [A, B, dist_pt_sq] at hEA_sq hEB_sq
  have hE0 : E 0 = u ^ 2 + u - 1 := by linarith
  have hE1_sq : E 1 ^ 2 = (u * v) ^ 2 := by
    rw [hE0] at hEA_sq; linear_combination hEA_sq - u ^ 2 * hv2
  have hcount5 : ({A, B, C, D, E} : Set Plane).distinctTriangleCount ≤ 3 :=
    distinctTriangleCount_drop6 hcount
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hE1_sq with hE1 | hE1
  · have hE_eq : E = pt (u ^ 2 + u - 1) (u * v) := plane_ext (by simp [hE0]) (by simp [hE1])
    have himg : reflectX '' ({A, B, C, D, E} : Set Plane) =
        {A, B, C, D, pt (1 - u - u ^ 2) (u * v)} := by
      have hrxE : reflectX E = pt (1 - u - u ^ 2) (u * v) := by
        rw [hE_eq]; exact plane_ext (by simp [reflectX]; ring) (by simp [reflectX])
      simp only [Set.image_insert_eq, Set.image_singleton, hrxE,
        show reflectX A = B by simp [reflectX, A, B],
        show reflectX B = A by simp [reflectX, A, B],
        show reflectX C = D by simp [reflectX, C, D],
        show reflectX D = C by simp [reflectX, C, D]]
      rw [Set.insert_comm B A, Set.insert_comm D C]
    have hcount5' : ({A, B, C, D, pt (1 - u - u ^ 2) (u * v)} :
        Set Plane).distinctTriangleCount ≤ 3 := by
      rw [← himg, isometry_reflectX.distinctTriangleCount_image]; exact hcount5
    exact case4_subcase4b_i hu₀ hu₁ hv hv2 hcount5'
  · have hE_eq : E = pt (u ^ 2 + u - 1) (-u * v) :=
      plane_ext (by simp [hE0]) (by simp [hE1])
    by_cases hphi : 1 - u - u ^ 2 = 0
    · exact case4_subcase4b_ii_pent hu₀ hv hv2 hphi (by rwa [← hE_eq]) (by rwa [← hE_eq])
    · have hdED : dist (pt (u ^ 2 + u - 1) (-u * v)) D ^ 2 ≤ 4 := by
        rw [← hE_eq]; exact dist_sq_le_four_of_diam hdiam (by simp) (by simp)
      rw [hE_eq] at hcount5; exact case4_subcase4b_ii_ne hu₀ hu₁ hv hv2 hphi hdED hcount5

private lemma case4_subcase4b_one {u v : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) (hv : 0 < v)
    (hv2 : v ^ 2 = 3 - 2 * u - u ^ 2) {E F : Plane}
    (hcong : ({E, pt (-1) 0, pt 1 0} : Set Plane).AreCongruent {pt (-1) 0, pt (-u) v, pt u v})
    (hcard : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} :
      Set Plane).distinctTriangleCount ≤ 3) : False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt (-u) v; set D := pt u v
  have hm := areCongruent_iff_sqMs.mp hcong
  have hEAB : sqMs E A B = {4, dist E A ^ 2, dist E B ^ 2} := by
    rw [sqMs, dist_comm B E, show dist A B ^ 2 = 4 by simp only [A, B, dist_pt_sq]; norm_num]
    exact ms3_swap12 _ _ _
  rw [hEAB, trap4b_acd_ms hv2] at hm
  rcases ms_pair_eq_iff.mp (ms_triple_cancel_left (hm.trans (ms3_rot 4 _ _).symm)) with
    ⟨hEA, hEB⟩ | ⟨hEA, hEB⟩
  · have himg : reflectX '' ({A, B, C, D, E, F} : Set Plane) =
        {A, B, C, D, reflectX E, reflectX F} := by
      simp only [Set.image_insert_eq, Set.image_singleton,
        show reflectX A = B by simp [reflectX, A, B],
        show reflectX B = A by simp [reflectX, A, B],
        show reflectX C = D by simp [reflectX, C, D],
        show reflectX D = C by simp [reflectX, C, D]]
      rw [Set.insert_comm B A, Set.insert_comm D C]
    have hcard' : ({A, B, C, D, reflectX E, reflectX F} : Set Plane).ncard = 6 := by
      rw [← himg, isometry_reflectX.injective.injOn.ncard_image]; exact hcard
    have hdiam' : IsDiameter ({A, B, C, D, reflectX E, reflectX F} : Set Plane) A B := by
      refine isDiameter_iff.mpr ⟨by simp, by simp, fun X hX Y hY ↦ ?_⟩
      rw [← himg] at hX hY
      rcases hX with ⟨X', hX', rfl⟩; rcases hY with ⟨Y', hY', rfl⟩
      rw [isometry_reflectX.dist_eq]
      exact (isDiameter_iff.mp hdiam).2.2 X' hX' Y' hY'
    have hcount' : ({A, B, C, D, reflectX E, reflectX F} : Set Plane).distinctTriangleCount ≤ 3 :=
      by rw [← himg, isometry_reflectX.distinctTriangleCount_image]; exact hcount
    have hEA' : dist (reflectX E) A ^ 2 = 4 * u ^ 2 := by
      rw [← show reflectX B = A by simp [reflectX, A, B], isometry_reflectX.dist_eq, hEB]
    have hEB' : dist (reflectX E) B ^ 2 = 4 - 4 * u := by
      rw [← show reflectX A = B by simp [reflectX, A, B], isometry_reflectX.dist_eq, hEA]
    exact case4_subcase4b_norm hu₀ hu₁ hv hv2 hEA' hEB' hcard' hdiam' hcount'
  · exact case4_subcase4b_norm hu₀ hu₁ hv hv2 hEA hEB hcard hdiam hcount

private lemma case4_eab_fab_neg_pair {u v : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) (hv : 0 < v)
    {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} :
      Set Plane).distinctTriangleCount ≤ 3)
    (hnokite : NoDiameterKite ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} : Set Plane))
    (hnopara : NoDiameterParallelogram ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} :
      Set Plane))
    (h_EAB_ACD : ¬ ({E, pt (-1) 0, pt 1 0} : Set Plane).AreCongruent
      {pt (-1) 0, pt (-u) v, pt u v})
    (h_FAB_ACD : ¬ ({F, pt (-1) 0, pt 1 0} : Set Plane).AreCongruent
      {pt (-1) 0, pt (-u) v, pt u v}) :
    ∃ w z : ℝ, 0 < w ∧ w < 1 ∧ z ≠ 0 ∧ ({E, F} : Set Plane) = {pt (-w) z, pt w z} := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt (-u) v; set D := pt u v
  set S : Set Plane := {A, B, C, D, E, F}
  obtain ⟨hAB, hAC, hAD, hBC, _, hCD⟩ := trap_ne_base hu₀ hv.ne'
  have hne := ne_of_ncard_six hcard
  have hAE := hne 0 4 (by decide); have hAF := hne 0 5 (by decide)
  have hBE := hne 1 4 (by decide); have hBF := hne 1 5 (by decide)
  have hCE := hne 2 4 (by decide); have hCF := hne 2 5 (by decide)
  have hDE := hne 3 4 (by decide); have hDF := hne 3 5 (by decide)
  have hEF := hne 4 5 (by decide)
  have h_EAB_ABC := case4_no_xab_abc S E (by simp [S]) (by simp [S, C]) hAE.symm hBE.symm hCE.symm
    hDE.symm hAC.symm hBC.symm hdiam hnokite hnopara
  have h_FAB_ABC := case4_no_xab_abc S F (by simp [S]) (by simp [S, C]) hAF.symm hBF.symm hCF.symm
    hDF.symm hAC.symm hBC.symm hdiam hnokite hnopara
  let T_ABC := mkT S A B C (by simp [S]) (by simp [S]) (by simp [S]) hAB hBC hAC.symm
  let T_ACD := mkT S A C D (by simp [S]) (by simp [S]) (by simp [S]) hAC hCD hAD.symm
  let T_EAB := mkT S E A B (by simp [S]) (by simp [S]) (by simp [S]) hAE.symm hAB hBE
  let T_FAB := mkT S F A B (by simp [S]) (by simp [S]) (by simp [S]) hAF.symm hAB hBF
  have h_EAB_FAB : ({E, A, B} : Set Plane).AreCongruent {F, A, B} := by
    by_contra hnot
    exact four_ge_false_of_le hcount T_ABC T_ACD T_EAB T_FAB
      (triple_not_cong (case4_abc_ne_acd hu₀ hu₁))
      (triple_not_cong (fun h ↦ h_EAB_ABC h.symm)) (triple_not_cong (fun h ↦ h_FAB_ABC h.symm))
      (triple_not_cong (fun h ↦ h_EAB_ACD h.symm)) (triple_not_cong (fun h ↦ h_FAB_ACD h.symm))
      (triple_not_cong hnot)
  obtain ⟨hF_eq, hE0_ne, _, hE0_lt⟩ := case4_eab_eq_fab_coords S E F (by simp [S]) (by simp [S])
    hAE.symm hBE.symm hAF.symm hBF.symm hEF hdiam hnokite hnopara h_EAB_FAB
  have hex : ∃ w : ℝ, 0 < w ∧ w < 1 ∧ ({E, F} : Set Plane) = {pt (-w) (E 1), pt w (E 1)} := by
    rcases lt_or_gt_of_ne hE0_ne with hneg | hpos
    · refine ⟨-E 0, neg_pos.mpr hneg, by linarith, ?_⟩; rw [neg_neg, pt_eta, hF_eq]
    · refine ⟨E 0, hpos, hE0_lt, ?_⟩; rw [hF_eq, pt_eta, Set.pair_comm]
  obtain ⟨w, hw₀, hw₁, hEF⟩ := hex
  by_cases hz : E 1 = 0
  · rw [hz] at hEF
    have hS_eq : S = {A, B, C, D, pt (-w) 0, pt w 0} := by dsimp only [S]; rw [hEF]
    exfalso
    exact case4_subcase4a_z0 hu₀ hu₁ hv.ne' hw₀ hw₁
      ((Set.distinctTriangleCount_mono (by rw [hS_eq])).trans hcount)
  · exact ⟨w, E 1, hw₀, hw₁, hz, hEF⟩

private lemma case4_subcase4b_both_eq4 {u v w z : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) (hv : 0 < v)
    (hv2 : v ^ 2 = 3 - 2 * u - u ^ 2) (hw₀ : 0 < w) (hw₁ : w < 1) (hw2 : (1 + w) ^ 2 + z ^ 2 = 4)
    (hcard : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, pt (-w) z, pt w z} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, pt (-w) z, pt w z} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, pt (-w) z, pt w z} :
      Set Plane).distinctTriangleCount ≤ 3)
    (hnokite : NoDiameterKite ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, pt (-w) z, pt w z} :
      Set Plane))
    (hnopara : NoDiameterParallelogram ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, pt (-w) z,
      pt w z} : Set Plane)) : False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt (-u) v; set D := pt u v
  set E := pt (-w) z; set F := pt w z; set S : Set Plane := {A, B, C, D, E, F}
  obtain ⟨hAB, hAC, hAD, hBC, _, hCD⟩ := trap_ne_base hu₀ hv.ne'
  have hne := ne_of_ncard_six hcard
  have hAE := hne 0 4 (by decide); have hAF := hne 0 5 (by decide)
  have hBE := hne 1 4 (by decide); have hCE := hne 2 4 (by decide)
  have hDE := hne 3 4 (by decide); have hEF := hne 4 5 (by decide)
  have h_EAB_ABC := case4_no_xab_abc S E (by simp [S]) (by simp [S, C]) hAE.symm hBE.symm hCE.symm
    hDE.symm hAC.symm hBC.symm hdiam hnokite hnopara
  have hEAB_ms : sqMs E A B = {4 - 4 * w, 4, 4} := by
    rw [sqMs_pt, show (-w - -1) ^ 2 + (z - 0) ^ 2 = 4 - 4 * w by linarith [hw2],
      show (-1 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 = 4 by norm_num,
      show (1 - -w) ^ 2 + (0 - z) ^ 2 = 4 by linarith [hw2]]
  have hAEF_ms : sqMs A E F = {4 - 4 * w, 4 * w ^ 2, 4} := by
    rw [sqMs_pt, show (-1 - -w) ^ 2 + (0 - z) ^ 2 = 4 - 4 * w by linarith [hw2],
      show (-w - w) ^ 2 + (z - z) ^ 2 = 4 * w ^ 2 by ring,
      show (w - -1) ^ 2 + (z - 0) ^ 2 = 4 by linarith [hw2]]
  have hwu : w ≠ u := fun h ↦ h_EAB_ABC (areCongruent_iff_sqMs.mpr
    (by rw [hEAB_ms, trap4b_abc_ms hv2, h, ms3_rot]))
  have h_EAB_ACD : ¬ ({E, A, B} : Set Plane).AreCongruent {A, C, D} := fun hc ↦ by
    have hm := areCongruent_iff_sqMs.mp hc; rw [hEAB_ms, trap4b_acd_ms hv2] at hm
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_last hm) with ⟨_, h⟩ | ⟨h, _⟩ <;> nlinarith
  have h_AEF_ABC : ¬ ({A, E, F} : Set Plane).AreCongruent {A, B, C} := fun hc ↦ by
    have hm := areCongruent_iff_sqMs.mp hc; rw [hAEF_ms, trap4b_abc_ms hv2] at hm
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_last
      ((ms3_swap12 _ _ _).trans (hm.trans (ms3_rot _ _ _)))) with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith
  have h_AEF_EAB : ¬ ({A, E, F} : Set Plane).AreCongruent {E, A, B} := fun hc ↦ by
    have hm := areCongruent_iff_sqMs.mp hc; rw [hAEF_ms, hEAB_ms] at hm
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_last hm) with ⟨_, h⟩ | ⟨h, _⟩ <;> nlinarith
  have h_AEF_ACD : ¬ ({A, E, F} : Set Plane).AreCongruent {A, C, D} := fun hc ↦ by
    have hm := areCongruent_iff_sqMs.mp hc; rw [hAEF_ms, trap4b_acd_ms hv2] at hm
    rcases ms_pair_eq_iff.mp (ms_triple_cancel_last hm) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hwu (by linarith)
    · have hw_eq : w = 1 - u ^ 2 := by linarith
      have hw_sq : w ^ 2 = 1 - u := by linarith
      have hfac : u * (1 - u) * (1 - u - u ^ 2) = 0 := by
        calc u * (1 - u) * (1 - u - u ^ 2) = (1 - u ^ 2) ^ 2 - (1 - u) := by ring
          _ = w ^ 2 - (1 - u) := by rw [← hw_eq]
          _ = 0 := by linarith [hw_sq]
      have hphi : 1 - u - u ^ 2 = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (mul_pos hu₀ (sub_pos.mpr hu₁)).ne'
      exact hwu (by linarith)
  let T_ABC := mkT S A B C (by simp [S]) (by simp [S]) (by simp [S]) hAB hBC hAC.symm
  let T_ACD := mkT S A C D (by simp [S]) (by simp [S]) (by simp [S]) hAC hCD hAD.symm
  let T_EAB := mkT S E A B (by simp [S]) (by simp [S]) (by simp [S]) hAE.symm hAB hBE
  let T_AEF := mkT S A E F (by simp [S]) (by simp [S]) (by simp [S]) hAE hEF hAF.symm
  exact four_ge_false_of_le hcount T_ABC T_ACD T_EAB T_AEF
    (triple_not_cong (case4_abc_ne_acd hu₀ hu₁))
    (triple_not_cong (fun h ↦ h_EAB_ABC h.symm)) (triple_not_cong (fun h ↦ h_AEF_ABC h.symm))
    (triple_not_cong (fun h ↦ h_EAB_ACD h.symm)) (triple_not_cong (fun h ↦ h_AEF_ACD h.symm))
    (triple_not_cong (fun h ↦ h_AEF_EAB h.symm))

/-- **Case 4 (`thm.3-triangles`, `fig-13`–`fig-16`)**: no six-point set with
`distinctTriangleCount ≤ 3`, `NoDiameterKite`, and `NoDiameterParallelogram` can contain an
isosceles trapezoid `ACDB` on diameter `AB`. -/
theorem three_triangles_case4_trapezoid {u v : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) (hv : 0 < v)
    {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} :
      Set Plane).distinctTriangleCount ≤ 3)
    (hnokite : NoDiameterKite ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} : Set Plane))
    (hnopara : NoDiameterParallelogram ({pt (-1) 0, pt 1 0, pt (-u) v, pt u v, E, F} :
      Set Plane)) : False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt (-u) v; set D := pt u v
  set S : Set Plane := {A, B, C, D, E, F}
  have hdAD := dist_sq_le_four_of_diam hdiam (by simp [S] : A ∈ S) (by simp [S] : D ∈ S)
  simp only [A, D, dist_pt_sq] at hdAD
  rcases lt_or_eq_of_le (by linarith : (1 + u) ^ 2 + v ^ 2 ≤ 4) with hlt | heq
  · have hno4 : ∀ X : Plane, ¬ ({X, A, B} : Set Plane).AreCongruent {A, C, D} := fun X hc ↦
      not_cong_of_four_mem (sqMs_pt (-1) 0 (-u) v u v) (by nlinarith) (by nlinarith)
        (by nlinarith) (by rw [sqMs, dist_pt_sq]; norm_num) hc.symm
    obtain ⟨w, z, hw₀, hw₁, _, hEF⟩ :=
      case4_eab_fab_neg_pair hu₀ hu₁ hv hcard hdiam hcount hnokite hnopara (hno4 E) (hno4 F)
    have hS_eq : S = {A, B, C, D, pt (-w) z, pt w z} := by dsimp only [S]; rw [hEF]
    rw [hS_eq] at hcard hdiam hcount hnokite hnopara
    exact case4_subcase4a hu₀ hu₁ hv.ne' hlt hw₀ hw₁ hcard hdiam hcount hnokite hnopara
  · have hv2 : v ^ 2 = 3 - 2 * u - u ^ 2 := by linarith
    by_cases hE : ({E, A, B} : Set Plane).AreCongruent {A, C, D}
    · exact case4_subcase4b_one hu₀ hu₁ hv hv2 hE hcard hdiam hcount
    · by_cases hF : ({F, A, B} : Set Plane).AreCongruent {A, C, D}
      · have hS_swap : S = {A, B, C, D, F, E} := by simp only [S]; rw [Set.pair_comm E F]
        rw [hS_swap] at hcard hdiam hcount
        exact case4_subcase4b_one hu₀ hu₁ hv hv2 hF hcard hdiam hcount
      · obtain ⟨w, z, hw₀, hw₁, hz, hEF⟩ :=
          case4_eab_fab_neg_pair hu₀ hu₁ hv hcard hdiam hcount hnokite hnopara hE hF
        have hS_eq : S = {A, B, C, D, pt (-w) z, pt w z} := by dsimp only [S]; rw [hEF]
        rw [hS_eq] at hcard hdiam hcount hnokite hnopara
        have hdAF := dist_sq_le_four_of_diam hdiam (by simp : A ∈ _) (by simp : pt w z ∈ _)
        simp only [A, dist_pt_sq] at hdAF
        rcases lt_or_eq_of_le (by linarith : (1 + w) ^ 2 + z ^ 2 ≤ 4) with hwlt | hweq
        · have hswap : ({A, B, pt (-u) v, pt u v, pt (-w) z, pt w z} : Set Plane) =
              {A, B, pt (-w) z, pt w z, pt (-u) v, pt u v} := by
            ext P; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [hswap] at hcard hdiam hcount hnokite hnopara
          exact case4_subcase4a hw₀ hw₁ hz hwlt hu₀ hu₁ hcard hdiam hcount hnokite hnopara
        · exact case4_subcase4b_both_eq4 hu₀ hu₁ hv hv2 hw₀ hw₁ hweq hcard hdiam hcount
            hnokite hnopara

end Papers.arxiv_2308_13107
