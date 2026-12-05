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

import Mathlib.Data.Finset.Sort

/-!
# Three-Triangle Six-Point Analysis: Collinear, Rhombus, and Kite Cases

Formalization of the squared-side-length multiset criterion, collinear four-point elimination, and
Cases 1 (rhombus) and 2 (non-rhombus kite) of `\label{thm.3-triangles}` in Section 2 of
`DistinctTriangles.tex` (`arXiv:2308.13107v1`).

## Main declarations

* `Papers.arxiv_2308_13107.sqSideMultiset`,
  `Papers.arxiv_2308_13107.areCongruent_triple_iff_sqSideMultiset`,
  `Papers.arxiv_2308_13107.three_point_subset_count_four`: squared side-length multiset
  invariant and four-triangle lower bound from pairwise distinct multisets.
* `Papers.arxiv_2308_13107.six_collinear_distinctTriangleCount_ge_four`,
  `Papers.arxiv_2308_13107.three_triangles_collinear_abcd_impossible`: elimination of six
  collinear points on a line and of collinear four-point configurations `{(-1,0), (1,0), (c,0),
  (-c,0)}` (`0 < c < 1`).
* `Papers.arxiv_2308_13107.three_triangles_case1_rhombus`: impossibility of six-point sets
  spanning at most `3` distinct triangles when `ACBD` is a rhombus (Subcases 1a–1d).
* `Papers.arxiv_2308_13107.three_triangles_case2_kite`: reduction of six-point sets spanning at
  most `3` distinct triangles with a non-rhombus kite `ACBD` to a regular hexagon vertex set
  (Subcase 2a via `hexagon_regularizer`) and impossibility of Subcases 2b–2d.

## Source correspondence

`DistinctTriangles.tex` (`arXiv:2308.13107v1`):
* Section 2 (`\label{thm.3-triangles}`, Case 1): `three_triangles_case1_rhombus`.
* Section 2 (`\label{thm.3-triangles}`, Case 2): `three_triangles_case2_kite`.
* Collinear complement to `\label{lem.case-splitter}` in `\label{thm.3-triangles}`:
  `three_triangles_collinear_abcd_impossible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_13107

open scoped Congruent InnerProductSpace EuclideanGeometry

/-! ### Section 1: Squared Side-Length Multisets, Symmetries, and Cardinality Helpers -/

/-- Unordered multiset `{‖P - Q‖², ‖Q - R‖², ‖R - P‖²}` of squared side lengths of three
planar points. -/
noncomputable def sqSideMultiset (P Q R : Plane) : Multiset ℝ :=
  {‖P - Q‖ ^ 2, ‖Q - R‖ ^ 2, ‖R - P‖ ^ 2}

/-- Definitional expansion of `sqSideMultiset`. -/
theorem sqSideMultiset_def (P Q R : Plane) :
    sqSideMultiset P Q R = {‖P - Q‖ ^ 2, ‖Q - R‖ ^ 2, ‖R - P‖ ^ 2} := by rfl

/-- Coordinate expansion of `sqSideMultiset` on `pt`. -/
@[simp] theorem sqSideMultiset_pt (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    sqSideMultiset (pt x₁ y₁) (pt x₂ y₂) (pt x₃ y₃) =
      {(x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2, (x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2,
        (x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2} := by
  simp only [sqSideMultiset_def, ← dist_eq_norm, dist_pt_sq]

/-- Three-point subset congruence in `Plane` is equivalent to equality of squared side-length
multisets. -/
theorem areCongruent_triple_iff_sqSideMultiset {a b c a' b' c' : Plane} :
    ({a, b, c} : Set Plane).AreCongruent {a', b', c'} ↔
      sqSideMultiset a b c = sqSideMultiset a' b' c' := by
  rw [Set.areCongruent_triple_iff_multiset_dist]
  have hmap : ∀ u v w : Plane,
      sqSideMultiset u v w = ({dist u v, dist v w, dist w u} : Multiset ℝ).map (· ^ 2) := by
    intro u v w
    simp [sqSideMultiset_def, dist_eq_norm, Multiset.insert_eq_cons]
  have hinv : ∀ u v w : Plane,
      (sqSideMultiset u v w).map Real.sqrt = {dist u v, dist v w, dist w u} := by
    intro u v w
    rw [hmap, Multiset.map_map]
    simp [Real.sqrt_sq dist_nonneg, Multiset.insert_eq_cons]
  refine ⟨fun h ↦ by rw [hmap, hmap, h], fun h ↦ ?_⟩
  rw [← hinv a b c, ← hinv a' b' c', h]

/-- Four three-point subsets of `S` with pairwise distinct squared-side-length multisets witness
`4 ≤ S.distinctTriangleCount`. -/
theorem three_point_subset_count_four {S : Set Plane}
    (T₁ T₂ T₃ T₄ : Set.PointTriple S)
    {p₁ q₁ r₁ p₂ q₂ r₂ p₃ q₃ r₃ p₄ q₄ r₄ : Plane}
    (hT₁ : T₁.1 = {p₁, q₁, r₁}) (hT₂ : T₂.1 = {p₂, q₂, r₂})
    (hT₃ : T₃.1 = {p₃, q₃, r₃}) (hT₄ : T₄.1 = {p₄, q₄, r₄})
    (h₁₂ : sqSideMultiset p₁ q₁ r₁ ≠ sqSideMultiset p₂ q₂ r₂)
    (h₁₃ : sqSideMultiset p₁ q₁ r₁ ≠ sqSideMultiset p₃ q₃ r₃)
    (h₁₄ : sqSideMultiset p₁ q₁ r₁ ≠ sqSideMultiset p₄ q₄ r₄)
    (h₂₃ : sqSideMultiset p₂ q₂ r₂ ≠ sqSideMultiset p₃ q₃ r₃)
    (h₂₄ : sqSideMultiset p₂ q₂ r₂ ≠ sqSideMultiset p₄ q₄ r₄)
    (h₃₄ : sqSideMultiset p₃ q₃ r₃ ≠ sqSideMultiset p₄ q₄ r₄) :
    4 ≤ S.distinctTriangleCount := by
  refine Set.four_le_distinctTriangleCount_of_pairwise_not_areCongruent T₁ T₂ T₃ T₄
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hT₁, hT₂, areCongruent_triple_iff_sqSideMultiset]; exact h₁₂
  · rw [hT₁, hT₃, areCongruent_triple_iff_sqSideMultiset]; exact h₁₃
  · rw [hT₁, hT₄, areCongruent_triple_iff_sqSideMultiset]; exact h₁₄
  · rw [hT₂, hT₃, areCongruent_triple_iff_sqSideMultiset]; exact h₂₃
  · rw [hT₂, hT₄, areCongruent_triple_iff_sqSideMultiset]; exact h₂₄
  · rw [hT₃, hT₄, areCongruent_triple_iff_sqSideMultiset]; exact h₃₄

private lemma mem_sqSideMultiset_iff {u : ℝ} {p q r : Plane} :
    u ∈ sqSideMultiset p q r ↔
      u = ‖p - q‖ ^ 2 ∨ u = ‖q - r‖ ^ 2 ∨ u = ‖r - p‖ ^ 2 := by
  simp [sqSideMultiset_def]

private lemma multiset_pair_eq_iff {a b x y : ℝ} :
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

private lemma cancel_triple_pair {u a b x y : ℝ}
    (h : ({u, a, b} : Multiset ℝ) = {u, x, y}) : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  simp only [Multiset.insert_eq_cons] at h
  exact multiset_pair_eq_iff.mp ((Multiset.cons_inj_right u).mp h)

private lemma eq_pt_of_coords {P : Plane} {x y : ℝ} (hx : P 0 = x) (hy : P 1 = y) :
    P = pt x y :=
  plane_ext (by simp [hx]) (by simp [hy])

private lemma injective_of_ncard_six {A B C D E F : Plane}
    (hcard : ({A, B, C, D, E, F} : Set Plane).ncard = 6) :
    Function.Injective ![A, B, C, D, E, F] := by
  let v : Fin 6 → Plane := ![A, B, C, D, E, F]
  have hrange : Set.range v = {A, B, C, D, E, F} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp [v], fun hx ↦ ?_⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  intro i j hij
  by_contra hne
  have hsub : Set.range v = (((Finset.univ.erase i).image v : Finset Plane) : Set Plane) := by
    ext x; simp only [Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨?_, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
    rintro ⟨k, rfl⟩
    by_cases hki : k = i
    · exact ⟨j, Ne.symm hne, hki ▸ hij.symm⟩
    · exact ⟨k, hki, rfl⟩
  have hle : ({A, B, C, D, E, F} : Set Plane).ncard ≤ 5 := by
    rw [← hrange, hsub, Set.ncard_coe_finset]
    calc ((Finset.univ.erase i).image v).card
        ≤ (Finset.univ.erase i).card := Finset.card_image_le
      _ = 5 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  omega

private lemma mem_six_pt {A B C D E F : Plane} (i : Fin 6) :
    ![A, B, C, D, E, F] i ∈ ({A, B, C, D, E, F} : Set Plane) := by
  fin_cases i <;> simp

private lemma ne_of_ncard_six {A B C D E F : Plane}
    (hcard : ({A, B, C, D, E, F} : Set Plane).ncard = 6) (i j : Fin 6)
    (hij : i ≠ j := by decide) :
    ![A, B, C, D, E, F] i ≠ ![A, B, C, D, E, F] j :=
  (injective_of_ncard_six hcard).ne hij

private lemma triple_of_six {A B C D E F : Plane}
    (hcard : ({A, B, C, D, E, F} : Set Plane).ncard = 6) (i j k : Fin 6)
    (hij : i ≠ j := by decide) (hjk : j ≠ k := by decide) (hki : k ≠ i := by decide) :
    ![A, B, C, D, E, F] i ∈ ({A, B, C, D, E, F} : Set Plane) ∧
      ![A, B, C, D, E, F] j ∈ ({A, B, C, D, E, F} : Set Plane) ∧
      ![A, B, C, D, E, F] k ∈ ({A, B, C, D, E, F} : Set Plane) ∧
      ![A, B, C, D, E, F] i ≠ ![A, B, C, D, E, F] j ∧
      ![A, B, C, D, E, F] j ≠ ![A, B, C, D, E, F] k ∧
      ![A, B, C, D, E, F] k ≠ ![A, B, C, D, E, F] i :=
  let hinj := injective_of_ncard_six hcard
  ⟨mem_six_pt i, mem_six_pt j, mem_six_pt k, hinj.ne hij, hinj.ne hjk, hinj.ne hki⟩

private lemma norm_sub_pt_sq_left (P : Plane) (x y : ℝ) :
    ‖P - pt x y‖ ^ 2 = (P 0 - x) ^ 2 + (P 1 - y) ^ 2 := by
  rw [← dist_eq_norm]; conv_lhs => rw [← pt_eta P]
  rw [dist_pt_sq]

private lemma norm_pt_sub_pt_sq (x₁ y₁ x₂ y₂ : ℝ) :
    ‖pt x₁ y₁ - pt x₂ y₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [← dist_eq_norm, dist_pt_sq]

private lemma norm_sq_le_four_of_isDiameter {S : Set Plane}
    (hdiam : IsDiameter S (pt (-1) 0) (pt 1 0)) {P Q : Plane} (hP : P ∈ S) (hQ : Q ∈ S) :
    ‖P - Q‖ ^ 2 ≤ 4 := by
  have hle := (isDiameter_iff.mp hdiam).2.2 P hP Q hQ
  have hAB : dist (pt (-1) 0) (pt 1 0) = 2 := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_pt_sq]; norm_num
  rw [hAB, dist_eq_norm] at hle
  nlinarith [norm_nonneg (P - Q)]

private lemma four_le_of_sqSideMultisets {S : Set Plane}
    {p₁ q₁ r₁ p₂ q₂ r₂ p₃ q₃ r₃ p₄ q₄ r₄ : Plane}
    (h1 : p₁ ∈ S ∧ q₁ ∈ S ∧ r₁ ∈ S ∧ p₁ ≠ q₁ ∧ q₁ ≠ r₁ ∧ r₁ ≠ p₁)
    (h2 : p₂ ∈ S ∧ q₂ ∈ S ∧ r₂ ∈ S ∧ p₂ ≠ q₂ ∧ q₂ ≠ r₂ ∧ r₂ ≠ p₂)
    (h3 : p₃ ∈ S ∧ q₃ ∈ S ∧ r₃ ∈ S ∧ p₃ ≠ q₃ ∧ q₃ ≠ r₃ ∧ r₃ ≠ p₃)
    (h4 : p₄ ∈ S ∧ q₄ ∈ S ∧ r₄ ∈ S ∧ p₄ ≠ q₄ ∧ q₄ ≠ r₄ ∧ r₄ ≠ p₄)
    (h12 : sqSideMultiset p₁ q₁ r₁ ≠ sqSideMultiset p₂ q₂ r₂)
    (h13 : sqSideMultiset p₁ q₁ r₁ ≠ sqSideMultiset p₃ q₃ r₃)
    (h14 : sqSideMultiset p₁ q₁ r₁ ≠ sqSideMultiset p₄ q₄ r₄)
    (h23 : sqSideMultiset p₂ q₂ r₂ ≠ sqSideMultiset p₃ q₃ r₃)
    (h24 : sqSideMultiset p₂ q₂ r₂ ≠ sqSideMultiset p₄ q₄ r₄)
    (h34 : sqSideMultiset p₃ q₃ r₃ ≠ sqSideMultiset p₄ q₄ r₄) :
    4 ≤ S.distinctTriangleCount :=
  three_point_subset_count_four
    (Set.PointTriple.ofTriple h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2)
    (Set.PointTriple.ofTriple h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2)
    (Set.PointTriple.ofTriple h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2)
    (Set.PointTriple.ofTriple h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2.1 h4.2.2.2.2.2)
    (by rw [Set.PointTriple.val_ofTriple]) (by rw [Set.PointTriple.val_ofTriple])
    (by rw [Set.PointTriple.val_ofTriple]) (by rw [Set.PointTriple.val_ofTriple])
    h12 h13 h14 h23 h24 h34

private lemma four_le_of_not_areCongruent {S : Set Plane}
    {p₁ q₁ r₁ p₂ q₂ r₂ p₃ q₃ r₃ p₄ q₄ r₄ : Plane}
    (h1 : p₁ ∈ S ∧ q₁ ∈ S ∧ r₁ ∈ S ∧ p₁ ≠ q₁ ∧ q₁ ≠ r₁ ∧ r₁ ≠ p₁)
    (h2 : p₂ ∈ S ∧ q₂ ∈ S ∧ r₂ ∈ S ∧ p₂ ≠ q₂ ∧ q₂ ≠ r₂ ∧ r₂ ≠ p₂)
    (h3 : p₃ ∈ S ∧ q₃ ∈ S ∧ r₃ ∈ S ∧ p₃ ≠ q₃ ∧ q₃ ≠ r₃ ∧ r₃ ≠ p₃)
    (h4 : p₄ ∈ S ∧ q₄ ∈ S ∧ r₄ ∈ S ∧ p₄ ≠ q₄ ∧ q₄ ≠ r₄ ∧ r₄ ≠ p₄)
    (h12 : ¬ ({p₁, q₁, r₁} : Set Plane).AreCongruent {p₂, q₂, r₂})
    (h13 : ¬ ({p₁, q₁, r₁} : Set Plane).AreCongruent {p₃, q₃, r₃})
    (h14 : ¬ ({p₁, q₁, r₁} : Set Plane).AreCongruent {p₄, q₄, r₄})
    (h23 : ¬ ({p₂, q₂, r₂} : Set Plane).AreCongruent {p₃, q₃, r₃})
    (h24 : ¬ ({p₂, q₂, r₂} : Set Plane).AreCongruent {p₄, q₄, r₄})
    (h34 : ¬ ({p₃, q₃, r₃} : Set Plane).AreCongruent {p₄, q₄, r₄}) :
    4 ≤ S.distinctTriangleCount :=
  Set.four_le_distinctTriangleCount_of_pairwise_not_areCongruent
    (Set.PointTriple.ofTriple h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2)
    (Set.PointTriple.ofTriple h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2)
    (Set.PointTriple.ofTriple h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2)
    (Set.PointTriple.ofTriple h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2.1 h4.2.2.2.2.2)
    (by simpa [Set.PointTriple.val_ofTriple] using h12)
    (by simpa [Set.PointTriple.val_ofTriple] using h13)
    (by simpa [Set.PointTriple.val_ofTriple] using h14)
    (by simpa [Set.PointTriple.val_ofTriple] using h23)
    (by simpa [Set.PointTriple.val_ofTriple] using h24)
    (by simpa [Set.PointTriple.val_ofTriple] using h34)

private lemma not_areCongruent_of_sqSideMultiset_ne {p₁ q₁ r₁ p₂ q₂ r₂ : Plane}
    (hne : sqSideMultiset p₁ q₁ r₁ ≠ sqSideMultiset p₂ q₂ r₂) :
    ¬ ({p₁, q₁, r₁} : Set Plane).AreCongruent {p₂, q₂, r₂} :=
  fun hc ↦ hne (areCongruent_triple_iff_sqSideMultiset.mp hc)

private lemma not_areCongruent_of_areaForm_ne {p₁ q₁ r₁ p₂ q₂ r₂ : Plane}
    (hne : |EuclideanGeometry.stdPlaneOrientation.areaForm (q₁ - p₁) (r₁ - p₁)| ≠
      |EuclideanGeometry.stdPlaneOrientation.areaForm (q₂ - p₂) (r₂ - p₂)|) :
    ¬ ({p₁, q₁, r₁} : Set Plane).AreCongruent {p₂, q₂, r₂} := fun hc ↦
  hne (EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple hc)

private noncomputable def refX (P : Plane) : Plane := pt (P 0) (-P 1)

private noncomputable def refY (P : Plane) : Plane := pt (-P 0) (P 1)

private lemma isometry_refX : Isometry refX := by
  refine Isometry.of_dist_eq fun P Q ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← pt_eta P, ← pt_eta Q]
  simp only [refX, pt_apply_zero, pt_apply_one, dist_pt_sq]; ring

private lemma isometry_refY : Isometry refY := by
  refine Isometry.of_dist_eq fun P Q ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← pt_eta P, ← pt_eta Q]
  simp only [refY, pt_apply_zero, pt_apply_one, dist_pt_sq]; ring

private lemma refX_image_set (x₀ h : ℝ) (E F : Plane) :
    refX '' ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane) =
      {pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), refX E, refX F} := by
  simp only [Set.image_insert_eq, Set.image_singleton, refX]; ext; simp; tauto

private lemma refY_image_rhombus (h : ℝ) (E F : Plane) :
    refY '' ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E, F} : Set Plane) =
      {pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), refY E, refY F} := by
  simp only [Set.image_insert_eq, Set.image_singleton, refY]; ext; simp; tauto

private lemma isometry_preserves_diam {f : Plane → Plane} (hf : Isometry f) {S : Set Plane}
    (hdiam : IsDiameter S (pt (-1) 0) (pt 1 0))
    (hA : pt (-1) 0 ∈ f '' S) (hB : pt 1 0 ∈ f '' S) :
    IsDiameter (f '' S) (pt (-1) 0) (pt 1 0) := by
  refine isDiameter_iff.mpr ⟨hA, hB, ?_⟩
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
  rw [hf.dist_eq]
  exact (isDiameter_iff.mp hdiam).2.2 X hX Y hY

private lemma refX_bundle (x₀ h : ℝ) {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).distinctTriangleCount
      ≤ 3) :
    ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), refX E, refX F} : Set Plane).ncard = 6 ∧
    IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), refX E, refX F} : Set Plane)
      (pt (-1) 0) (pt 1 0) ∧
    ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), refX E, refX F} : Set Plane).distinctTriangleCount
      ≤ 3 := by
  have himg := refX_image_set x₀ h E F
  refine ⟨?_, ?_, ?_⟩
  · rw [← himg, Set.ncard_image_of_injective _ isometry_refX.injective]; exact hcard
  · exact himg ▸ isometry_preserves_diam isometry_refX hdiam
      (by rw [himg]; simp) (by rw [himg]; simp)
  · rw [← himg, isometry_refX.distinctTriangleCount_image]; exact hcount

private lemma refY_bundle_rhombus (h : ℝ) {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E, F} : Set Plane).distinctTriangleCount
      ≤ 3) :
    ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), refY E, refY F} : Set Plane).ncard = 6 ∧
    IsDiameter ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), refY E, refY F} : Set Plane)
      (pt (-1) 0) (pt 1 0) ∧
    ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), refY E, refY F} : Set Plane).distinctTriangleCount
      ≤ 3 := by
  have himg := refY_image_rhombus h E F
  refine ⟨?_, ?_, ?_⟩
  · rw [← himg, Set.ncard_image_of_injective _ isometry_refY.injective]; exact hcard
  · exact himg ▸ isometry_preserves_diam isometry_refY hdiam (by rw [himg]; simp)
      (by rw [himg]; simp)
  · rw [← himg, isometry_refY.distinctTriangleCount_image]; exact hcount

private lemma case_splitter_neg_one_one {C Z : Plane} (hCZ : C ≠ Z)
    (hcong : ({pt (-1) 0, pt 1 0, C} : Set Plane).AreCongruent {pt (-1) 0, pt 1 0, Z}) :
    Z = pt (C 0) (-C 1) ∨ Z = pt (-C 0) (-C 1) ∨ Z = pt (-C 0) (C 1) := by
  have hAB : pt (-1) 0 ≠ pt 1 0 := by intro h; rw [pt_ext_iff] at h; norm_num at h
  rcases (case_splitter hAB hCZ hcong).2 with h | h | h
  · rw [← pt_eta C] at h; exact Or.inl (by simpa using h)
  · rw [← pt_eta C] at h; exact Or.inr (Or.inl (by simpa using h))
  · rw [← pt_eta C] at h; exact Or.inr (Or.inr (by simpa using h))

/-! ### Section 2: Collinear Four-Point Elimination -/

/-- Any six distinct collinear points on the horizontal axis `y = 0` span at least four
congruence classes of triangles. -/
theorem six_collinear_distinctTriangleCount_ge_four {S : Set Plane} (hfin : S.Finite)
    (hcard : S.ncard = 6) (hcol : ∀ P ∈ S, P 1 = 0) :
    4 ≤ S.distinctTriangleCount := by
  let X : Finset ℝ := hfin.toFinset.image (· 0)
  have hXcard : X.card = 6 := by
    rw [Finset.card_image_of_injOn, ← Set.ncard_coe_finset, hfin.coe_toFinset, hcard]
    intro P hP Q hQ hPQ
    exact plane_ext hPQ ((hcol P (hfin.mem_toFinset.mp hP)).trans
      (hcol Q (hfin.mem_toFinset.mp hQ)).symm)
  let e : Fin 6 ↪o ℝ := X.orderEmbOfFin hXcard
  let p : Fin 6 → Plane := fun i ↦ pt (e i) 0
  have hp_mem : ∀ i : Fin 6, p i ∈ S := fun i ↦ by
    rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem X hXcard i) with ⟨P, hP, hPi⟩
    have hPS := hfin.mem_toFinset.mp hP
    rwa [show p i = P from plane_ext (by simp [p, e, hPi]) (by simp [p, hcol P hPS])]
  have hp_ne : ∀ {i j : Fin 6}, i ≠ j → p i ≠ p j := fun {i j} hij heq ↦
    hij (e.injective (by simpa [p] using congrArg (fun P : Plane ↦ P 0) heq))
  have htri : ∀ j k : Fin 6, 1 < j → j < k →
      sqSideMultiset (p 0) (p 1) (p j) ≠ sqSideMultiset (p 0) (p 1) (p k) := by
    intro j k hj hjk heq
    have hmem : ‖p k - p 0‖ ^ 2 ∈ sqSideMultiset (p 0) (p 1) (p j) := by
      rw [heq]; exact mem_sqSideMultiset_iff.mpr (Or.inr (Or.inr rfl))
    have h01 := e.strictMono (by decide : (0 : Fin 6) < 1)
    have h1j := e.strictMono hj; have hjk' := e.strictMono hjk
    simp only [mem_sqSideMultiset_iff, p, ← dist_eq_norm, dist_pt_sq] at hmem
    rcases hmem with h | h | h <;> nlinarith
  refine four_le_of_sqSideMultisets
    ⟨hp_mem 0, hp_mem 1, hp_mem 2, hp_ne (by decide), hp_ne (by decide), hp_ne (by decide)⟩
    ⟨hp_mem 0, hp_mem 1, hp_mem 3, hp_ne (by decide), hp_ne (by decide), hp_ne (by decide)⟩
    ⟨hp_mem 0, hp_mem 1, hp_mem 4, hp_ne (by decide), hp_ne (by decide), hp_ne (by decide)⟩
    ⟨hp_mem 0, hp_mem 1, hp_mem 5, hp_ne (by decide), hp_ne (by decide), hp_ne (by decide)⟩
    (htri 2 3 (by decide) (by decide)) (htri 2 4 (by decide) (by decide))
    (htri 2 5 (by decide) (by decide)) (htri 3 4 (by decide) (by decide))
    (htri 3 5 (by decide) (by decide)) (htri 4 5 (by decide) (by decide))

private lemma three_triangles_collinear_off_axis {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {E F : Plane} (hcard : ({pt (-1) 0, pt 1 0, pt c 0, pt (-c) 0, E, F} : Set Plane).ncard = 6)
    (hEy : E 1 ≠ 0) :
    4 ≤ ({pt (-1) 0, pt 1 0, pt c 0, pt (-c) 0, E, F} : Set Plane).distinctTriangleCount := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt c 0; set D := pt (-c) 0
  have h12 : ¬ ({A, B, C} : Set Plane).AreCongruent {A, C, D} :=
    not_areCongruent_of_sqSideMultiset_ne fun hc ↦ by
      have h4 : (4 : ℝ) ∈ sqSideMultiset A C D := by
        rw [← hc, mem_sqSideMultiset_iff]; left; rw [← dist_eq_norm, dist_pt_sq]; norm_num
      simp only [A, C, D, mem_sqSideMultiset_iff, ← dist_eq_norm, dist_pt_sq] at h4
      rcases h4 with h | h | h <;> nlinarith
  have h13 : ¬ ({A, B, C} : Set Plane).AreCongruent {E, A, B} :=
    not_areCongruent_of_areaForm_ne fun h ↦ by
      rw [← pt_eta E] at h; simp only [A, B, C, pt_sub, areaForm_pt] at h
      ring_nf at h; rw [abs_zero, eq_comm, abs_eq_zero] at h; exact hEy (by linarith)
  have h14 : ¬ ({A, B, C} : Set Plane).AreCongruent {E, A, C} :=
    not_areCongruent_of_areaForm_ne fun h ↦ by
      rw [← pt_eta E] at h; simp only [A, B, C, pt_sub, areaForm_pt] at h
      ring_nf at h; rw [abs_zero, eq_comm, abs_eq_zero] at h
      rcases mul_eq_zero.mp (by linarith : (1 + c) * E 1 = 0) with h1 | h2
      · linarith
      · exact hEy h2
  have h23 : ¬ ({A, C, D} : Set Plane).AreCongruent {E, A, B} :=
    not_areCongruent_of_areaForm_ne fun h ↦ by
      rw [← pt_eta E] at h; simp only [A, B, C, D, pt_sub, areaForm_pt] at h
      ring_nf at h; rw [abs_zero, eq_comm, abs_eq_zero] at h; exact hEy (by linarith)
  have h24 : ¬ ({A, C, D} : Set Plane).AreCongruent {E, A, C} :=
    not_areCongruent_of_areaForm_ne fun h ↦ by
      rw [← pt_eta E] at h; simp only [A, C, D, pt_sub, areaForm_pt] at h
      ring_nf at h; rw [abs_zero, eq_comm, abs_eq_zero] at h
      rcases mul_eq_zero.mp (by linarith : (1 + c) * E 1 = 0) with h1 | h2
      · linarith
      · exact hEy h2
  have h34 : ¬ ({E, A, B} : Set Plane).AreCongruent {E, A, C} :=
    not_areCongruent_of_areaForm_ne fun h ↦ by
      rw [← pt_eta E] at h; simp only [A, B, C, pt_sub, areaForm_pt] at h
      rcases abs_eq_abs.mp h with heq | heq <;> ring_nf at heq
      · rcases mul_eq_zero.mp (by linarith : (1 - c) * E 1 = 0) with h1 | h2
        · linarith
        · exact hEy h2
      · rcases mul_eq_zero.mp (by linarith : (3 + c) * E 1 = 0) with h1 | h2
        · linarith
        · exact hEy h2
  exact four_le_of_not_areCongruent (triple_of_six hcard 0 1 2) (triple_of_six hcard 0 2 3)
    (triple_of_six hcard 4 0 1) (triple_of_six hcard 4 0 2) h12 h13 h14 h23 h24 h34

/-- **Collinear four-point elimination**: if `A = (-1, 0)`, `B = (1, 0)`, `C = (c, 0)`,
`D = (-c, 0)` with `0 < c < 1`, then any six-point set `{A, B, C, D, E, F}` spans at least four
congruence classes of triangles. -/
theorem three_triangles_collinear_abcd_impossible {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt c 0, pt (-c) 0, E, F} : Set Plane).ncard = 6) :
    4 ≤ ({pt (-1) 0, pt 1 0, pt c 0, pt (-c) 0, E, F} : Set Plane).distinctTriangleCount := by
  by_cases hEy : E 1 = 0
  · by_cases hFy : F 1 = 0
    · refine six_collinear_distinctTriangleCount_ge_four ?_ hcard ?_
      · exact (((((Set.finite_singleton F).insert E).insert _).insert _).insert _).insert _
      · rintro P (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [hEy, hFy]
    · have hswap : ({pt (-1) 0, pt 1 0, pt c 0, pt (-c) 0, F, E} : Set Plane) =
          {pt (-1) 0, pt 1 0, pt c 0, pt (-c) 0, E, F} := by ext; simp; tauto
      rw [← hswap]
      exact three_triangles_collinear_off_axis hc0 hc1 (by rwa [hswap]) hFy
  · exact three_triangles_collinear_off_axis hc0 hc1 hcard hEy

/-! ### Section 3: Case 1 — Rhombus `ACBD` (`three_triangles_case1_rhombus`) -/

private lemma multiset_eq_of_eq3 {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) :
    ({a₁, a₂, a₃} : Multiset ℝ) = {b₁, b₂, b₃} := by rw [h₁, h₂, h₃]

private lemma case1_line_dichotomy {h : ℝ} (hh0 : 0 < h) {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E, F} : Set Plane).ncard = 6)
    (hcount : ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E, F} : Set Plane).distinctTriangleCount
      ≤ 3) :
    E 1 = 0 ∨ E 0 = 0 ∨ E 0 = 1 ∨ E 0 = -1 ∨ E 1 = h ∨ E 1 = -h ∨
      h * E 0 - E 1 = 0 ∨ h * E 0 + E 1 = 0 := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt 0 h; set D := pt 0 (-h)
  have h402 := triple_of_six hcard 4 0 2
  have h421 := triple_of_six hcard 4 2 1
  have h413 := triple_of_six hcard 4 1 3
  have h430 := triple_of_six hcard 4 3 0
  let T₁ := Set.PointTriple.ofTriple h402.1 h402.2.1 h402.2.2.1 h402.2.2.2.1
    h402.2.2.2.2.1 h402.2.2.2.2.2
  let T₂ := Set.PointTriple.ofTriple h421.1 h421.2.1 h421.2.2.1 h421.2.2.2.1
    h421.2.2.2.2.1 h421.2.2.2.2.2
  let T₃ := Set.PointTriple.ofTriple h413.1 h413.2.1 h413.2.2.1 h413.2.2.2.1
    h413.2.2.2.2.1 h413.2.2.2.2.2
  let T₄ := Set.PointTriple.ofTriple h430.1 h430.2.1 h430.2.2.1 h430.2.2.2.1
    h430.2.2.2.2.1 h430.2.2.2.2.2
  have hnot : ¬ (¬ T₁.1.AreCongruent T₂.1 ∧ ¬ T₁.1.AreCongruent T₃.1 ∧
      ¬ T₁.1.AreCongruent T₄.1 ∧ ¬ T₂.1.AreCongruent T₃.1 ∧
      ¬ T₂.1.AreCongruent T₄.1 ∧ ¬ T₃.1.AreCongruent T₄.1) := by
    rintro ⟨h12, h13, h14, h23, h24, h34⟩
    exact absurd ((Set.four_le_distinctTriangleCount_of_pairwise_not_areCongruent
      T₁ T₂ T₃ T₄ h12 h13 h14 h23 h24 h34).trans hcount) (by norm_num)
  have ha12 : T₁.1.AreCongruent T₂.1 → E 1 = h ∨ E 0 = 0 := fun hc ↦ by
    have ha := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
      (by simpa [T₁, T₂] using hc)
    rw [← pt_eta E] at ha; simp only [A, B, C, pt_sub, areaForm_pt] at ha
    rcases abs_eq_abs.mp ha with heq | heq <;> ring_nf at heq
    · right; exact (mul_eq_zero.mp (by linarith : h * E 0 = 0)).resolve_left hh0.ne'
    · left; linarith
  have ha13 : T₁.1.AreCongruent T₃.1 → h * E 0 - E 1 = 0 := fun hc ↦ by
    have ha := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
      (by simpa [T₁, T₃] using hc)
    rw [← pt_eta E] at ha; simp only [A, B, C, D, pt_sub, areaForm_pt] at ha
    rcases abs_eq_abs.mp ha with heq | heq <;> ring_nf at heq <;> linarith
  have ha14 : T₁.1.AreCongruent T₄.1 → E 1 = 0 ∨ E 0 = -1 := fun hc ↦ by
    have ha := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
      (by simpa [T₁, T₄] using hc)
    rw [← pt_eta E] at ha; simp only [A, C, D, pt_sub, areaForm_pt] at ha
    rcases abs_eq_abs.mp ha with heq | heq <;> ring_nf at heq
    · left; linarith
    · right; linarith [(mul_eq_zero.mp (by linarith : h * (E 0 + 1) = 0)).resolve_left hh0.ne']
  have ha23 : T₂.1.AreCongruent T₃.1 → E 1 = 0 ∨ E 0 = 1 := fun hc ↦ by
    have ha := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
      (by simpa [T₂, T₃] using hc)
    rw [← pt_eta E] at ha; simp only [B, C, D, pt_sub, areaForm_pt] at ha
    rcases abs_eq_abs.mp ha with heq | heq <;> ring_nf at heq
    · left; linarith
    · right; linarith [(mul_eq_zero.mp (by linarith : h * (E 0 - 1) = 0)).resolve_left hh0.ne']
  have ha24 : T₂.1.AreCongruent T₄.1 → h * E 0 + E 1 = 0 := fun hc ↦ by
    have ha := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
      (by simpa [T₂, T₄] using hc)
    rw [← pt_eta E] at ha; simp only [A, B, C, D, pt_sub, areaForm_pt] at ha
    rcases abs_eq_abs.mp ha with heq | heq <;> ring_nf at heq <;> linarith
  have ha34 : T₃.1.AreCongruent T₄.1 → E 1 = -h ∨ E 0 = 0 := fun hc ↦ by
    have ha := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
      (by simpa [T₃, T₄] using hc)
    rw [← pt_eta E] at ha; simp only [A, B, D, pt_sub, areaForm_pt] at ha
    rcases abs_eq_abs.mp ha with heq | heq <;> ring_nf at heq
    · right; exact (mul_eq_zero.mp (by linarith : h * E 0 = 0)).resolve_left hh0.ne'
    · left; linarith
  by_contra! hnone; apply hnot
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rcases ha12 hc with h1 | h2 <;> [exact hnone.2.2.2.2.1 h1; exact hnone.2.1 h2]
  · exact hnone.2.2.2.2.2.2.1 (ha13 hc)
  · rcases ha14 hc with h1 | h2 <;> [exact hnone.1 h1; exact hnone.2.2.2.1 h2]
  · rcases ha23 hc with h1 | h2 <;> [exact hnone.1 h1; exact hnone.2.2.1 h2]
  · exact hnone.2.2.2.2.2.2.2 (ha24 hc)
  · rcases ha34 hc with h1 | h2 <;> [exact hnone.2.2.2.2.2.1 h1; exact hnone.2.1 h2]

private lemma case1_subcase_1a_ab {h x : ℝ} (hh0 : 0 < h) (hx0 : 0 < x) (hx1 : x < 1) {F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), pt x 0, F} : Set Plane).ncard = 6) :
    4 ≤ ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), pt x 0, F} :
      Set Plane).distinctTriangleCount := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt 0 h; set D := pt 0 (-h); set E := pt x 0
  have h12 : ¬ ({A, B, E} : Set Plane).AreCongruent {A, C, E} :=
    not_areCongruent_of_areaForm_ne (by
      simp only [A, B, C, E, pt_sub, areaForm_pt]; ring_nf
      rw [abs_zero]; exact ne_of_lt (abs_pos.mpr (by nlinarith)))
  have h13 : ¬ ({A, B, E} : Set Plane).AreCongruent {B, C, E} :=
    not_areCongruent_of_areaForm_ne (by
      simp only [A, B, C, E, pt_sub, areaForm_pt]; ring_nf
      rw [abs_zero]; exact ne_of_lt (abs_pos.mpr (by nlinarith)))
  have h14 : ¬ ({A, B, E} : Set Plane).AreCongruent {A, C, D} :=
    not_areCongruent_of_areaForm_ne (by
      simp only [A, B, C, D, E, pt_sub, areaForm_pt]; ring_nf
      rw [abs_zero]; exact ne_of_lt (abs_pos.mpr (by nlinarith)))
  have h23 : ¬ ({A, C, E} : Set Plane).AreCongruent {B, C, E} :=
    not_areCongruent_of_areaForm_ne (by
      simp only [A, B, C, E, pt_sub, areaForm_pt]; ring_nf
      intro ha; have hsq := congrArg (· ^ 2) ha; simp only [sq_abs] at hsq
      have hfac : h * (h * x) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hh' | hhx
      · linarith
      · rcases mul_eq_zero.mp hhx with hh' | hx' <;> linarith)
  have h24 : ¬ ({A, C, E} : Set Plane).AreCongruent {A, C, D} :=
    not_areCongruent_of_sqSideMultiset_ne fun hm ↦ by
      simp only [A, C, D, E, sqSideMultiset_pt] at hm
      have hm' : ({1 + h ^ 2, x ^ 2 + h ^ 2, (x + 1) ^ 2} : Multiset ℝ) =
          {1 + h ^ 2, 4 * h ^ 2, 1 + h ^ 2} :=
        (multiset_eq_of_eq3 (by ring) (by ring) (by ring)).symm.trans
          (hm.trans (multiset_eq_of_eq3 (by ring) (by ring) (by ring)))
      rcases cancel_triple_pair hm' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith
  have h34 : ¬ ({B, C, E} : Set Plane).AreCongruent {A, C, D} :=
    not_areCongruent_of_sqSideMultiset_ne fun hm ↦ by
      simp only [A, B, C, D, E, sqSideMultiset_pt] at hm
      have hm' : ({1 + h ^ 2, x ^ 2 + h ^ 2, (x - 1) ^ 2} : Multiset ℝ) =
          {1 + h ^ 2, 4 * h ^ 2, 1 + h ^ 2} :=
        (multiset_eq_of_eq3 (by ring) (by ring) (by ring)).symm.trans
          (hm.trans (multiset_eq_of_eq3 (by ring) (by ring) (by ring)))
      rcases cancel_triple_pair hm' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith
  exact four_le_of_not_areCongruent (triple_of_six hcard 0 1 4) (triple_of_six hcard 0 2 4)
    (triple_of_six hcard 1 2 4) (triple_of_six hcard 0 2 3) h12 h13 h14 h23 h24 h34

private lemma case1_subcase_1a_cd {h y : ℝ} (hh0 : 0 < h) (hy0 : 0 < y) (hyh : y ≠ h) {F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), pt 0 y, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), pt 0 y, F} : Set Plane)
      (pt (-1) 0) (pt 1 0)) :
    4 ≤ ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), pt 0 y, F} :
      Set Plane).distinctTriangleCount := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt 0 h; set D := pt 0 (-h); set E := pt 0 y
  have hED_sq : (y + h) ^ 2 ≤ 4 := by
    have hle :=
      norm_sq_le_four_of_isDiameter hdiam (by simp [E] : E ∈ _) (by simp [D] : D ∈ _)
    dsimp only [E, D] at hle; rw [norm_pt_sub_pt_sq] at hle; linarith
  have h12 : ¬ ({C, D, E} : Set Plane).AreCongruent {A, C, E} :=
    not_areCongruent_of_areaForm_ne (by
      simp only [A, C, D, E, pt_sub, areaForm_pt]; ring_nf
      rw [abs_zero]; exact ne_of_lt (abs_pos.mpr (sub_ne_zero.mpr hyh)))
  have h13 : ¬ ({C, D, E} : Set Plane).AreCongruent {A, D, E} :=
    not_areCongruent_of_areaForm_ne (by
      simp only [A, C, D, E, pt_sub, areaForm_pt]; ring_nf
      rw [abs_zero]; exact ne_of_lt (abs_pos.mpr (by linarith)))
  have h14 : ¬ ({C, D, E} : Set Plane).AreCongruent {A, B, C} :=
    not_areCongruent_of_areaForm_ne (by
      simp only [A, B, C, D, E, pt_sub, areaForm_pt]; ring_nf
      rw [abs_zero]; exact ne_of_lt (abs_pos.mpr (by linarith)))
  have h23 : ¬ ({A, C, E} : Set Plane).AreCongruent {A, D, E} :=
    not_areCongruent_of_areaForm_ne (by
      simp only [A, C, D, E, pt_sub, areaForm_pt]; ring_nf
      intro ha; rcases abs_eq_abs.mp ha with heq | heq <;> linarith)
  have hABC : sqSideMultiset A B C = {1 + h ^ 2, 1 + h ^ 2, 4} := by
    have hR : ({4, 1 + h ^ 2, 1 + h ^ 2} : Multiset ℝ) = {1 + h ^ 2, 1 + h ^ 2, 4} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    simp only [A, B, C, sqSideMultiset_pt]
    exact (multiset_eq_of_eq3 (by ring) (by ring) (by ring)).trans hR
  have h24 : ¬ ({A, C, E} : Set Plane).AreCongruent {A, B, C} :=
    not_areCongruent_of_sqSideMultiset_ne fun hm ↦ by
      rw [hABC] at hm; simp only [A, C, E, sqSideMultiset_pt] at hm
      have hm' : ({1 + h ^ 2, (h - y) ^ 2, y ^ 2 + 1} : Multiset ℝ) =
          {1 + h ^ 2, 1 + h ^ 2, 4} :=
        (multiset_eq_of_eq3 (by ring) (by ring) (by ring)).symm.trans hm
      rcases cancel_triple_pair hm' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · nlinarith
      · exact hyh ((sq_eq_sq₀ hy0.le hh0.le).mp (by linarith))
  have h34 : ¬ ({A, D, E} : Set Plane).AreCongruent {A, B, C} :=
    not_areCongruent_of_sqSideMultiset_ne fun hm ↦ by
      rw [hABC] at hm; simp only [A, D, E, sqSideMultiset_pt] at hm
      have hm' : ({1 + h ^ 2, (h + y) ^ 2, y ^ 2 + 1} : Multiset ℝ) =
          {1 + h ^ 2, 1 + h ^ 2, 4} :=
        (multiset_eq_of_eq3 (by ring) (by ring) (by ring)).symm.trans hm
      rcases cancel_triple_pair hm' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · nlinarith [mul_pos hh0 hy0]
      · exact hyh ((sq_eq_sq₀ hy0.le hh0.le).mp (by linarith))
  exact four_le_of_not_areCongruent (triple_of_six hcard 2 3 4) (triple_of_six hcard 0 2 4)
    (triple_of_six hcard 0 3 4) (triple_of_six hcard 0 1 2) h12 h13 h14 h23 h24 h34

private lemma case1_subcase_1c {h x : ℝ} (hh0 : 0 < h) (hx0 : 0 < x) {F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), pt x h, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), pt x h, F} : Set Plane)
      (pt (-1) 0) (pt 1 0)) :
    4 ≤ ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), pt x h, F} :
      Set Plane).distinctTriangleCount := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt 0 h; set D := pt 0 (-h); set E := pt x h
  have hED_sq : x ^ 2 + 4 * h ^ 2 ≤ 4 := by
    have hle :=
      norm_sq_le_four_of_isDiameter hdiam (by simp [E] : E ∈ _) (by simp [D] : D ∈ _)
    dsimp only [E, D] at hle; rw [norm_pt_sub_pt_sq] at hle; linarith
  have hEA_sq : (x + 1) ^ 2 + h ^ 2 ≤ 4 := by
    have hle :=
      norm_sq_le_four_of_isDiameter hdiam (by simp [E] : E ∈ _) (by simp [A] : A ∈ _)
    dsimp only [E, A] at hle; rw [norm_pt_sub_pt_sq] at hle; linarith
  have hh_lt : h ^ 2 < 1 := by nlinarith [sq_nonneg x]
  have hABC : sqSideMultiset A B C = {1 + h ^ 2, 1 + h ^ 2, 4} := by
    have hR : ({4, 1 + h ^ 2, 1 + h ^ 2} : Multiset ℝ) = {1 + h ^ 2, 1 + h ^ 2, 4} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    simp only [A, B, C, sqSideMultiset_pt]
    exact (multiset_eq_of_eq3 (by ring) (by ring) (by ring)).trans hR
  have hACD : sqSideMultiset A C D = {1 + h ^ 2, 1 + h ^ 2, 4 * h ^ 2} := by
    have hR : ({1 + h ^ 2, 4 * h ^ 2, 1 + h ^ 2} : Multiset ℝ) =
        {1 + h ^ 2, 1 + h ^ 2, 4 * h ^ 2} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    simp only [A, C, D, sqSideMultiset_pt]
    exact (multiset_eq_of_eq3 (by ring) (by ring) (by ring)).trans hR
  have hECD : sqSideMultiset E C D = {x ^ 2, 4 * h ^ 2, x ^ 2 + 4 * h ^ 2} := by
    simp only [C, D, E, sqSideMultiset_pt]
    exact multiset_eq_of_eq3 (by ring) (by ring) (by ring)
  have hEAC : sqSideMultiset E A C = {1 + h ^ 2, (x + 1) ^ 2 + h ^ 2, x ^ 2} := by
    have hR : ({(x + 1) ^ 2 + h ^ 2, 1 + h ^ 2, x ^ 2} : Multiset ℝ) =
        {1 + h ^ 2, (x + 1) ^ 2 + h ^ 2, x ^ 2} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    simp only [A, C, E, sqSideMultiset_pt]
    exact (multiset_eq_of_eq3 (by ring) (by ring) (by ring)).trans hR
  have hm12 : sqSideMultiset A B C ≠ sqSideMultiset A C D := fun hm ↦ by
    rw [hABC, hACD] at hm
    rcases cancel_triple_pair hm with ⟨_, hb⟩ | ⟨_, hb⟩ <;> nlinarith
  have hm13 : sqSideMultiset A B C ≠ sqSideMultiset E C D := fun hm ↦ by
    have h4 : (4 : ℝ) ∈ sqSideMultiset E C D := by
      rw [← hm, hABC]; simp
    rw [hECD] at h4
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h4
    rcases h4 with h4' | h4' | h4'
    · nlinarith [sq_pos_of_pos hh0]
    · linarith
    · have hL : ({1 + h ^ 2, 1 + h ^ 2, 4} : Multiset ℝ) = {4, 1 + h ^ 2, 1 + h ^ 2} := by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      have hR : ({x ^ 2, 4 * h ^ 2, x ^ 2 + 4 * h ^ 2} : Multiset ℝ) =
          {4, x ^ 2, 4 * h ^ 2} := by
        rw [← h4']; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      rw [hABC, hECD, hL, hR] at hm
      have hx2 : x ^ 2 = 1 + h ^ 2 := by
        rcases cancel_triple_pair hm with ⟨ha, _⟩ | ⟨_, hb⟩ <;> linarith
      have hx1 : 1 < x := by by_contra!; nlinarith [sq_pos_of_pos hh0]
      nlinarith
  have hm14 : sqSideMultiset A B C ≠ sqSideMultiset E A C := fun hm ↦ by
    rw [hABC, hEAC] at hm
    rcases cancel_triple_pair hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith
  have hm23 : sqSideMultiset A C D ≠ sqSideMultiset E C D := fun hm ↦ by
    have hL : ({1 + h ^ 2, 1 + h ^ 2, 4 * h ^ 2} : Multiset ℝ) =
        {4 * h ^ 2, 1 + h ^ 2, 1 + h ^ 2} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    have hR : ({x ^ 2, 4 * h ^ 2, x ^ 2 + 4 * h ^ 2} : Multiset ℝ) =
        {4 * h ^ 2, x ^ 2, x ^ 2 + 4 * h ^ 2} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    rw [hACD, hECD, hL, hR] at hm
    rcases cancel_triple_pair hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith [sq_pos_of_pos hh0]
  have hm24 : sqSideMultiset A C D ≠ sqSideMultiset E A C := fun hm ↦ by
    rw [hACD, hEAC] at hm
    rcases cancel_triple_pair hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith
  have hm34 : sqSideMultiset E C D ≠ sqSideMultiset E A C := fun hm ↦ by
    have hR : ({1 + h ^ 2, (x + 1) ^ 2 + h ^ 2, x ^ 2} : Multiset ℝ) =
        {x ^ 2, (x + 1) ^ 2 + h ^ 2, 1 + h ^ 2} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    rw [hECD, hEAC, hR] at hm
    rcases cancel_triple_pair hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith
  exact four_le_of_sqSideMultisets (triple_of_six hcard 0 1 2) (triple_of_six hcard 0 2 3)
    (triple_of_six hcard 4 2 3) (triple_of_six hcard 4 0 2) hm12 hm13 hm14 hm23 hm24 hm34

private lemma case1_subcase_1d {h x : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hx0 : 0 < x) {F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), pt x (h * x), F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter
      ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), pt x (h * x), F} : Set Plane)
      (pt (-1) 0) (pt 1 0)) :
    4 ≤ ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), pt x (h * x), F} :
      Set Plane).distinctTriangleCount := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt 0 h; set D := pt 0 (-h)
  set E := pt x (h * x)
  have hEA_sq : (x + 1) ^ 2 + (h * x) ^ 2 ≤ 4 := by
    have hle :=
      norm_sq_le_four_of_isDiameter hdiam (by simp [E] : E ∈ _) (by simp [A] : A ∈ _)
    dsimp only [E, A] at hle; rw [norm_pt_sub_pt_sq] at hle; linarith
  have hx_lt_one : x < 1 := by nlinarith [sq_pos_of_pos (mul_pos hh0 hx0)]
  have h12 : ¬ ({E, B, C} : Set Plane).AreCongruent {E, D, A} :=
    not_areCongruent_of_areaForm_ne (by
      simp only [A, B, C, D, E, pt_sub, areaForm_pt]; ring_nf
      intro ha; rcases abs_eq_abs.mp ha with heq | heq <;> nlinarith)
  have h13 : ¬ ({E, B, C} : Set Plane).AreCongruent {E, A, C} :=
    not_areCongruent_of_areaForm_ne (by
      simp only [A, B, C, E, pt_sub, areaForm_pt]; ring_nf
      intro ha; rcases abs_eq_abs.mp ha with heq | heq
      · have : x = 1 := mul_left_cancel₀ hh0.ne' (by linarith); linarith
      · exact (mul_pos hh0 hx0).ne' (by linarith))
  have h14 : ¬ ({E, B, C} : Set Plane).AreCongruent {A, B, C} :=
    not_areCongruent_of_areaForm_ne (by
      simp only [A, B, C, E, pt_sub, areaForm_pt]; ring_nf
      intro ha; rcases abs_eq_abs.mp ha with heq | heq <;> nlinarith)
  have h23 : ¬ ({E, D, A} : Set Plane).AreCongruent {E, A, C} :=
    not_areCongruent_of_areaForm_ne (by
      simp only [A, C, D, E, pt_sub, areaForm_pt]; ring_nf
      intro ha; rcases abs_eq_abs.mp ha with heq | heq <;> nlinarith)
  have h24 : ¬ ({E, D, A} : Set Plane).AreCongruent {A, B, C} := fun hc ↦ by
    have ha := EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple hc
    simp only [A, B, C, D, E, pt_sub, areaForm_pt] at ha
    have hx_half : x = 1 / 2 := by
      rcases abs_eq_abs.mp ha with heq | heq <;> ring_nf at heq
      · exfalso; nlinarith
      · have : h * (2 * x - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with hh' | hx' <;> linarith
    rw [areCongruent_triple_iff_sqSideMultiset] at hc
    have h4 : (4 : ℝ) ∈ sqSideMultiset E D A := by
      rw [hc, mem_sqSideMultiset_iff]; left; rw [norm_pt_sub_pt_sq]; norm_num
    simp only [A, D, E, mem_sqSideMultiset_iff, ← dist_eq_norm, dist_pt_sq, hx_half] at h4
    rcases h4 with h | h | h <;> nlinarith
  have h34 : ¬ ({E, A, C} : Set Plane).AreCongruent {A, B, C} :=
    not_areCongruent_of_areaForm_ne (by
      simp only [A, B, C, E, pt_sub, areaForm_pt]; ring_nf
      intro ha; rcases abs_eq_abs.mp ha with heq | heq <;> nlinarith)
  exact four_le_of_not_areCongruent (triple_of_six hcard 4 1 2) (triple_of_six hcard 4 3 0)
    (triple_of_six hcard 4 0 2) (triple_of_six hcard 0 1 2) h12 h13 h14 h23 h24 h34

private lemma case1_quadrant_contradiction {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) {E F : Plane}
    (hE0 : 0 ≤ E 0) (hE1 : 0 ≤ E 1) (hEne : E ≠ 0)
    (hcard : ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E, F} : Set Plane).distinctTriangleCount
      ≤ 3) :
    False := by
  have hEB : E ≠ pt 1 0 := ne_of_ncard_six hcard 4 1
  have hEC : E ≠ pt 0 h := ne_of_ncard_six hcard 4 2
  have hEA_sq : ‖E - pt (-1) 0‖ ^ 2 ≤ 4 :=
    norm_sq_le_four_of_isDiameter hdiam (by simp : E ∈ _) (by simp : pt (-1) 0 ∈ _)
  have hEB_sq : ‖E - pt 1 0‖ ^ 2 ≤ 4 :=
    norm_sq_le_four_of_isDiameter hdiam (by simp : E ∈ _) (by simp : pt 1 0 ∈ _)
  rw [norm_sub_pt_sq_left] at hEA_sq hEB_sq
  rcases case1_line_dichotomy hh0 hcard hcount with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · have hxpos : 0 < E 0 := lt_of_le_of_ne hE0 fun he ↦
      hEne ((eq_pt_of_coords he.symm h1).trans pt_zero_zero)
    have hxlt : E 0 < 1 := lt_of_le_of_ne (by nlinarith) fun he ↦ hEB (eq_pt_of_coords he h1)
    have hE_eq : E = pt (E 0) 0 := eq_pt_of_coords rfl h1
    rw [hE_eq] at hcard
    have h4 := case1_subcase_1a_ab hh0 hxpos hxlt hcard
    rw [← hE_eq] at h4; exact absurd (h4.trans hcount) (by norm_num)
  · have hypos : 0 < E 1 := lt_of_le_of_ne hE1 fun he ↦
      hEne ((eq_pt_of_coords h2 he.symm).trans pt_zero_zero)
    have hE_eq : E = pt 0 (E 1) := eq_pt_of_coords h2 rfl
    rw [hE_eq] at hcard hdiam
    have h4 := case1_subcase_1a_cd hh0 hypos (fun he ↦ hEC (eq_pt_of_coords h2 he)) hcard hdiam
    rw [← hE_eq] at h4; exact absurd (h4.trans hcount) (by norm_num)
  · nlinarith [sq_pos_of_ne_zero (fun hy ↦ hEB (eq_pt_of_coords h3 hy) : E 1 ≠ 0)]
  · linarith
  · have hxpos : 0 < E 0 := lt_of_le_of_ne hE0 fun hx ↦ hEC (eq_pt_of_coords hx.symm h5)
    have hE_eq : E = pt (E 0) h := eq_pt_of_coords rfl h5
    rw [hE_eq] at hcard hdiam
    have h4 := case1_subcase_1c hh0 hxpos hcard hdiam
    rw [← hE_eq] at h4; exact absurd (h4.trans hcount) (by norm_num)
  · linarith
  · have hxpos : 0 < E 0 := lt_of_le_of_ne hE0 fun hx ↦
      hEne ((eq_pt_of_coords hx.symm (by simpa [← hx] using h7)).trans pt_zero_zero)
    have hE_eq : E = pt (E 0) (h * E 0) := eq_pt_of_coords rfl (by linarith)
    rw [hE_eq] at hcard hdiam
    have h4 := case1_subcase_1d hh0 hh1 hxpos hcard hdiam
    rw [← hE_eq] at h4; exact absurd (h4.trans hcount) (by norm_num)
  · have hxpos : 0 < E 0 := lt_of_le_of_ne hE0 fun hx ↦
      hEne ((eq_pt_of_coords hx.symm (by simpa [← hx] using h8)).trans pt_zero_zero)
    nlinarith

/-- **Case 1 of `thm.3-triangles` (Rhombus)**: if `A = (-1, 0)`, `B = (1, 0)`, `C = (0, h)`,
`D = (0, -h)` with `0 < h ≤ 1`, then no six-point set `{A, B, C, D, E, F}` with diameter `AB`
spans at most `3` distinct triangles. -/
theorem three_triangles_case1_rhombus {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E, F} : Set Plane).distinctTriangleCount
      ≤ 3) :
    False := by
  have hEF : E ≠ F := ne_of_ncard_six hcard 4 5
  have hne0 : ∀ E' F' : Plane, E' ≠ 0 →
      ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E', F'} : Set Plane).ncard = 6 →
      IsDiameter ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E', F'} : Set Plane)
        (pt (-1) 0) (pt 1 0) →
      ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E', F'} : Set Plane).distinctTriangleCount ≤ 3 →
      False := by
    intro E' F' hE'ne hcard' hdiam' hcount'
    have hstepX : ∀ E₁ F₁ : Plane, 0 ≤ E₁ 0 → E₁ ≠ 0 →
        ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E₁, F₁} : Set Plane).ncard = 6 →
        IsDiameter ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E₁, F₁} : Set Plane)
          (pt (-1) 0) (pt 1 0) →
        ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E₁, F₁} : Set Plane).distinctTriangleCount ≤ 3 →
        False := by
      intro E₁ F₁ hE10 hE1ne hc₁ hd₁ hcnt₁
      by_cases hE11 : 0 ≤ E₁ 1
      · exact case1_quadrant_contradiction hh0 hh1 hE10 hE11 hE1ne hc₁ hd₁ hcnt₁
      · rcases refX_bundle 0 h hc₁ hd₁ hcnt₁ with ⟨hc', hd', hcnt'⟩
        exact case1_quadrant_contradiction hh0 hh1 (by simp [refX, hE10])
          (by simp [refX]; linarith)
          (fun h0 ↦ hE1ne (isometry_refX.injective (h0.trans (by simp [refX])))) hc' hd' hcnt'
    by_cases hE'0 : 0 ≤ E' 0
    · exact hstepX E' F' hE'0 hE'ne hcard' hdiam' hcount'
    · rcases refY_bundle_rhombus h hcard' hdiam' hcount' with ⟨hc', hd', hcnt'⟩
      exact hstepX (refY E') (refY F') (by simp [refY]; linarith)
        (fun h0 ↦ hE'ne (isometry_refY.injective (h0.trans (by simp [refY])))) hc' hd' hcnt'
  by_cases hE0 : E = 0
  · have hswap : ({pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), F, E} : Set Plane) =
        {pt (-1) 0, pt 1 0, pt 0 h, pt 0 (-h), E, F} := by ext; simp; tauto
    exact hne0 F E (fun hF ↦ hEF (hE0.trans hF.symm))
      (by rwa [hswap]) (by rwa [hswap]) (by rwa [hswap])
  · exact hne0 E F hE0 hcard hdiam hcount

/-! ### Section 4: Case 2 — Non-Rhombus Kite `ACBD` (`three_triangles_case2_kite`) -/

private lemma case2_three_classes {x₀ h : ℝ} (hx₀ : x₀ < 0) (hh : 0 < h) {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).distinctTriangleCount
      ≤ 3) :
    ∀ {P Q R : Plane}, P ∈ ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane) →
      Q ∈ ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane) →
      R ∈ ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane) →
      P ≠ Q → Q ≠ R → R ≠ P →
      sqSideMultiset P Q R = sqSideMultiset (pt (-1) 0) (pt 1 0) (pt x₀ h) ∨
      sqSideMultiset P Q R = sqSideMultiset (pt (-1) 0) (pt x₀ h) (pt x₀ (-h)) ∨
      sqSideMultiset P Q R = sqSideMultiset (pt 1 0) (pt x₀ h) (pt x₀ (-h)) := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt x₀ h; set D := pt x₀ (-h)
  have hBC_sq : (x₀ - 1) ^ 2 + h ^ 2 ≤ 4 := by
    have hle :=
      norm_sq_le_four_of_isDiameter hdiam (by simp [B] : B ∈ _) (by simp [C] : C ∈ _)
    dsimp only [B, C] at hle; rw [norm_pt_sub_pt_sq] at hle; linarith
  have hx₀_gt : -1 < x₀ := by nlinarith [sq_pos_of_pos hh]
  have hm12 : sqSideMultiset A B C ≠ sqSideMultiset A C D := fun hm ↦ by
    simp only [A, B, C, D, sqSideMultiset_pt] at hm
    have hL : ({4, (1 - x₀) ^ 2 + h ^ 2, (x₀ + 1) ^ 2 + h ^ 2} : Multiset ℝ) =
        {(x₀ + 1) ^ 2 + h ^ 2, 4, (1 - x₀) ^ 2 + h ^ 2} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    have hm' : ({(x₀ + 1) ^ 2 + h ^ 2, 4, (1 - x₀) ^ 2 + h ^ 2} : Multiset ℝ) =
        {(x₀ + 1) ^ 2 + h ^ 2, 4 * h ^ 2, (x₀ + 1) ^ 2 + h ^ 2} :=
      hL.symm.trans ((multiset_eq_of_eq3 (by ring) (by ring) (by ring)).symm.trans
        (hm.trans (multiset_eq_of_eq3 (by ring) (by ring) (by ring))))
    rcases cancel_triple_pair hm' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith
  have hm23 : sqSideMultiset A C D ≠ sqSideMultiset B C D := fun hm ↦ by
    have hsum := congrArg Multiset.sum hm
    simp only [A, B, C, D, sqSideMultiset_pt, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton] at hsum
    nlinarith
  have hm13 : sqSideMultiset A B C ≠ sqSideMultiset B C D := fun hm ↦ by
    simp only [A, B, C, D, sqSideMultiset_pt] at hm
    have hL : ({4, (1 - x₀) ^ 2 + h ^ 2, (x₀ + 1) ^ 2 + h ^ 2} : Multiset ℝ) =
        {(1 - x₀) ^ 2 + h ^ 2, 4, (x₀ + 1) ^ 2 + h ^ 2} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    have hm' : ({(1 - x₀) ^ 2 + h ^ 2, 4, (x₀ + 1) ^ 2 + h ^ 2} : Multiset ℝ) =
        {(1 - x₀) ^ 2 + h ^ 2, 4 * h ^ 2, (1 - x₀) ^ 2 + h ^ 2} :=
      hL.symm.trans ((multiset_eq_of_eq3 (by ring) (by ring) (by ring)).symm.trans
        (hm.trans (multiset_eq_of_eq3 (by ring) (by ring) (by ring))))
    rcases cancel_triple_pair hm' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · nlinarith
    · rcases mul_eq_zero.mp (by linarith : (x₀ - 2) * (x₀ + 1) = 0) with h1 | h2 <;> linarith
  intro P Q R hP hQ hR hPQ hQR hRP
  by_contra! hnone
  have h4 := four_le_of_sqSideMultisets (triple_of_six hcard 0 1 2) (triple_of_six hcard 0 2 3)
    (triple_of_six hcard 1 2 3) ⟨hP, hQ, hR, hPQ, hQR, hRP⟩
    hm12 hm13 hnone.1.symm hm23 hnone.2.1.symm hnone.2.2.symm
  exact absurd (h4.trans hcount) (by norm_num)

private lemma kite_hex_edge_nonpos {x₀ h : ℝ} (hx₀ : x₀ < 0) (hx₀_gt : -1 < x₀) (hh : 0 < h)
    (i k : Fin 6) :
    EuclideanGeometry.stdPlaneOrientation.areaForm
      (![pt (-1) 0, pt x₀ h, pt (-x₀) h, pt 1 0, pt (-x₀) (-h), pt x₀ (-h)] (i + 1) -
       ![pt (-1) 0, pt x₀ h, pt (-x₀) h, pt 1 0, pt (-x₀) (-h), pt x₀ (-h)] i)
      (![pt (-1) 0, pt x₀ h, pt (-x₀) h, pt 1 0, pt (-x₀) (-h), pt x₀ (-h)] k -
       ![pt (-1) 0, pt x₀ h, pt (-x₀) h, pt 1 0, pt (-x₀) (-h), pt x₀ (-h)] i) ≤ 0 := by
  fin_cases i <;> fin_cases k <;>
    (change EuclideanGeometry.stdPlaneOrientation.areaForm
        (pt _ _ - pt _ _) (pt _ _ - pt _ _) ≤ 0
     simp only [pt_sub, areaForm_pt]; nlinarith)

private lemma case2_subcase_2a {x₀ h : ℝ} (hx₀ : x₀ < 0) (hh : 0 < h) {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).distinctTriangleCount
      ≤ 3)
    (hCD_ne : ‖pt x₀ h - pt x₀ (-h)‖ ^ 2 ≠ 4)
    (hBC_ne : ‖pt 1 0 - pt x₀ h‖ ^ 2 ≠ 4) :
    EuclideanGeometry.IsRegularPolygonVertexSet 6
      ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane) := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt x₀ h; set D := pt x₀ (-h)
  set S : Set Plane := {A, B, C, D, E, F}
  have hinj := injective_of_ncard_six hcard
  have hAB : A ≠ B := hinj.ne (by decide : (0 : Fin 6) ≠ 1)
  have hCE : C ≠ E := hinj.ne (by decide : (2 : Fin 6) ≠ 4)
  have hCF : C ≠ F := hinj.ne (by decide : (2 : Fin 6) ≠ 5)
  have hDE : D ≠ E := hinj.ne (by decide : (3 : Fin 6) ≠ 4)
  have hDF : D ≠ F := hinj.ne (by decide : (3 : Fin 6) ≠ 5)
  have hEF : E ≠ F := hinj.ne (by decide : (4 : Fin 6) ≠ 5)
  have hBC_sq : (x₀ - 1) ^ 2 + h ^ 2 ≤ 4 := by
    have hle := norm_sq_le_four_of_isDiameter hdiam (by simp [S] : B ∈ S) (by simp [S] : C ∈ S)
    rw [← dist_eq_norm, dist_pt_sq] at hle; linarith
  have hx₀_gt : -1 < x₀ := by nlinarith [sq_pos_of_pos hh]
  have hAC_lt : ‖A - C‖ ^ 2 < 4 := by rw [← dist_eq_norm, dist_pt_sq]; nlinarith
  have hcong_AB : ∀ Z ∈ ({E, F} : Set Plane), Z ≠ A → Z ≠ B →
      ({A, B, C} : Set Plane).AreCongruent {A, B, Z} := fun Z hZ hZA hZB ↦ by
    have hZS : Z ∈ S := by rcases hZ with rfl | rfl <;> simp [S]
    have hm := case2_three_classes hx₀ hh hcard hdiam hcount (by simp [A]) (by simp [B]) hZS
      hAB hZB.symm hZA
    have h4 : (4 : ℝ) ∈ sqSideMultiset A B Z := by
      rw [mem_sqSideMultiset_iff]; left; rw [← dist_eq_norm, dist_pt_sq]; norm_num
    rcases hm with h1 | h2 | h3
    · rw [areCongruent_triple_iff_sqSideMultiset]; exact h1.symm
    · rw [h2] at h4; simp only [mem_sqSideMultiset_iff] at h4
      rcases h4 with h | h | h
      · exact absurd h.symm hAC_lt.ne
      · exact absurd h.symm hCD_ne
      · have hAD_eq : ‖A - D‖ ^ 2 = ‖A - C‖ ^ 2 := by
          rw [norm_pt_sub_pt_sq, norm_pt_sub_pt_sq]; ring
        rw [norm_sub_rev] at h; exact absurd (hAD_eq ▸ h.symm) hAC_lt.ne
    · rw [h3] at h4; simp only [mem_sqSideMultiset_iff] at h4
      rcases h4 with h | h | h
      · exact absurd h.symm hBC_ne
      · exact absurd h.symm hCD_ne
      · rw [norm_sub_rev, ← dist_eq_norm, dist_pt_sq] at h
        rw [← dist_eq_norm, dist_pt_sq] at hBC_ne; exact absurd (by linarith) hBC_ne
  have hE_c : E = pt (-x₀) (-h) ∨ E = pt (-x₀) h := by
    rcases case_splitter_neg_one_one hCE (hcong_AB E (by simp)
      (hinj.ne (by decide : (4 : Fin 6) ≠ 0)) (hinj.ne (by decide : (4 : Fin 6) ≠ 1))) with
      h1 | h2 | h3
    · exfalso; apply hDE; simp [D, h1, C]
    · left; simpa [C] using h2
    · right; simpa [C] using h3
  have hF_c : F = pt (-x₀) (-h) ∨ F = pt (-x₀) h := by
    rcases case_splitter_neg_one_one hCF (hcong_AB F (by simp)
      (hinj.ne (by decide : (5 : Fin 6) ≠ 0)) (hinj.ne (by decide : (5 : Fin 6) ≠ 1))) with
      h1 | h2 | h3
    · exfalso; apply hDF; simp [D, h1, C]
    · left; simpa [C] using h2
    · right; simpa [C] using h3
  set Ep := pt (-x₀) h; set Fp := pt (-x₀) (-h)
  have hS_eq : ({A, C, Ep, B, Fp, D} : Set Plane) = S := by
    rcases hE_c with rfl | rfl <;> rcases hF_c with rfl | rfl
    · exact absurd rfl hEF
    · ext; simp [S, Ep, Fp]; tauto
    · ext; simp [S, Ep, Fp]; tauto
    · exact absurd rfl hEF
  let poly : Polygon Plane 6 := ⟨![A, C, Ep, B, Fp, D]⟩
  have hpoly_inj : Function.Injective ![A, C, Ep, B, Fp, D] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [Ep, Fp, A, B, C, D, pt_ext_iff] at hij <;>
      first | rfl | exfalso; linarith
  have hrot : ∀ i : Fin 6, finRotate 6 i = i + 1 := fun i ↦ by fin_cases i <;> decide
  have hneg : poly.IsWeaklyPosConvex (-EuclideanGeometry.stdPlaneOrientation) := by
    refine ⟨fun i ↦ hpoly_inj.ne (by fin_cases i <;> decide), fun i k ↦ ?_⟩
    rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
      Orientation.areaForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply, neg_nonneg,
      hrot]
    exact kite_hex_edge_nonpos hx₀ hx₀_gt hh i k
  have hconv : IsWeaklyConvexPolygon poly :=
    isWeaklyConvexPolygon_iff.mpr ⟨hpoly_inj, Or.inr hneg⟩
  have hD_c : ({A, B, C} : Set Plane).AreCongruent {A, B, Fp} :=
    hcong_AB Fp (by rcases hE_c with rfl | rfl <;> [exact Or.inl rfl;
      rcases hF_c with rfl | rfl <;> [exact Or.inr rfl; exact absurd rfl hEF]])
      (by intro he; rw [pt_ext_iff] at he; linarith)
      (by intro he; rw [pt_ext_iff] at he; linarith)
  have hE_c' : ({A, B, C} : Set Plane).AreCongruent {A, B, Ep} :=
    hcong_AB Ep (by rcases hE_c with rfl | rfl <;> [
      rcases hF_c with rfl | rfl <;> [exact absurd rfl hEF; exact Or.inr rfl]; exact Or.inl rfl])
      (by intro he; rw [pt_ext_iff] at he; linarith)
      (by intro he; rw [pt_ext_iff] at he; linarith)
  have hF_c' : ({A, B, C} : Set Plane).AreCongruent {A, B, D} := by
    rw [areCongruent_triple_iff_sqSideMultiset]
    simp only [A, B, C, D, sqSideMultiset_pt]
    exact multiset_eq_of_eq3 (by ring) (by ring) (by ring)
  have hreg := (hexagon_regularizer hconv (by rwa [hS_eq]) (by rwa [hS_eq]) hD_c hE_c' hF_c').2
  rwa [hS_eq] at hreg

private lemma case2_both_cong_abc_impossible {x₀ h : ℝ} (hx₀ : x₀ < 0) (hh : 0 < h) {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hdisj : ‖pt x₀ h - pt x₀ (-h)‖ ^ 2 = 4 ∨ ‖pt 1 0 - pt x₀ h‖ ^ 2 = 4)
    (hE : ({pt (-1) 0, pt 1 0, pt x₀ h} : Set Plane).AreCongruent {pt (-1) 0, pt 1 0, E})
    (hF : ({pt (-1) 0, pt 1 0, pt x₀ h} : Set Plane).AreCongruent {pt (-1) 0, pt 1 0, F}) :
    False := by
  set C := pt x₀ h; set D := pt x₀ (-h)
  set S : Set Plane := {pt (-1) 0, pt 1 0, C, D, E, F}
  have hinj := injective_of_ncard_six hcard
  have hCE : C ≠ E := hinj.ne (by decide : (2 : Fin 6) ≠ 4)
  have hCF : C ≠ F := hinj.ne (by decide : (2 : Fin 6) ≠ 5)
  have hDE : D ≠ E := hinj.ne (by decide : (3 : Fin 6) ≠ 4)
  have hDF : D ≠ F := hinj.ne (by decide : (3 : Fin 6) ≠ 5)
  have hEF : E ≠ F := hinj.ne (by decide : (4 : Fin 6) ≠ 5)
  have hmem : pt (-x₀) h = E ∨ pt (-x₀) h = F := by
    rcases case_splitter_neg_one_one hCE hE with h1 | h2 | h3
    · exact absurd (by simpa [C, D] using h1.symm) hDE
    · rcases case_splitter_neg_one_one hCF hF with g1 | g2 | g3
      · exact absurd (by simpa [C, D] using g1.symm) hDF
      · exact absurd (h2.trans g2.symm) hEF
      · right; simpa [C] using g3.symm
    · left; simpa [C] using h3.symm
  have hEp_in : pt (-x₀) h ∈ S := by rcases hmem with h1 | h2 <;> [rw [h1]; rw [h2]] <;> simp [S]
  have hED_sq := norm_sq_le_four_of_isDiameter hdiam hEp_in (by simp [S] : D ∈ S)
  rw [← dist_eq_norm, dist_pt_sq] at hED_sq
  have hsum_le : x₀ ^ 2 + h ^ 2 ≤ 1 := by linarith
  rcases hdisj with hcd | hbc
  · rw [← dist_eq_norm, dist_pt_sq] at hcd; nlinarith [sq_pos_of_neg hx₀]
  · rw [← dist_eq_norm, dist_pt_sq] at hbc; ring_nf at hbc
    have hx₀_le : x₀ ≤ -1 := by linarith
    nlinarith [sq_pos_of_pos hh]

private lemma case2_subcase_2b_br1_neg {x₀ h : ℝ} (hx₀ : x₀ < 0) (hh : 0 < h)
    (hbc : (x₀ - 1) ^ 2 + h ^ 2 = 4) (hcd : 4 * h ^ 2 < 4) {E F : Plane} (hEy : E 1 < 0)
    (hE_eq : ‖E - pt 1 0‖ ^ 2 = 4 ∧ ‖E - pt (-1) 0‖ ^ 2 = 4 * h ^ 2)
    (hcard : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).distinctTriangleCount
      ≤ 3) :
    False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt x₀ h; set D := pt x₀ (-h)
  set S : Set Plane := {A, B, C, D, E, F}
  have hinj := injective_of_ncard_six hcard
  have hBC : B ≠ C := hinj.ne (by decide : (1 : Fin 6) ≠ 2)
  have hCE : C ≠ E := hinj.ne (by decide : (2 : Fin 6) ≠ 4)
  have hEB : E ≠ B := hinj.ne (by decide : (4 : Fin 6) ≠ 1)
  set s : ℝ := 1 - x₀
  have hs1 : 1 < s := by linarith
  have hs2 : s < 2 := by nlinarith [sq_pos_of_pos hh]
  have hs_h : s ^ 2 + h ^ 2 = 4 := by dsimp [s]; linarith
  have h1 : (E 0 - 1) ^ 2 + E 1 ^ 2 = 4 := by
    have h' := hE_eq.1; rw [norm_sub_pt_sq_left] at h'; linarith
  have h2 : (E 0 + 1) ^ 2 + E 1 ^ 2 = 4 * h ^ 2 := by
    have h' := hE_eq.2; dsimp only [A] at h'; rw [norm_sub_pt_sq_left] at h'; linarith
  have hx : E 0 = h ^ 2 - 1 := by linarith
  have hy_sq : E 1 ^ 2 = (h * s) ^ 2 := by
    have : E 1 ^ 2 = h ^ 2 * (4 - h ^ 2) := by rw [hx] at h1; linarith
    rw [this, show 4 - h ^ 2 = s ^ 2 by linarith]; ring
  have hy : E 1 = -(h * s) := (sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq).resolve_left fun heq ↦ by
    nlinarith [mul_pos hh (by linarith : 0 < s)]
  have hEC_sq : ‖E - C‖ ^ 2 = 4 * (2 - s) * (s + 1) ^ 2 := by
    have hh2 : h ^ 2 = 4 - s ^ 2 := by linarith
    have hh4 : h ^ 4 = (4 - s ^ 2) ^ 2 := by rw [show h ^ 4 = (h ^ 2) ^ 2 by ring, hh2]
    dsimp only [C]
    rw [norm_sub_pt_sq_left, hx, hy, show x₀ = 1 - s by dsimp only [s]; ring]
    ring_nf; rw [hh4, hh2]; ring
  have hac2 : ‖A - C‖ ^ 2 = 4 * (2 - s) := by
    rw [← dist_eq_norm, dist_pt_sq]; dsimp [s]; linarith
  have hbc2 : ‖B - C‖ ^ 2 = 4 := by rw [← dist_eq_norm, dist_pt_sq]; linarith
  have hcd2 : ‖C - D‖ ^ 2 = 4 * h ^ 2 := by rw [← dist_eq_norm, dist_pt_sq]; ring
  have hbd2 : ‖B - D‖ ^ 2 = 4 := by rw [← dist_eq_norm, dist_pt_sq]; linarith
  have hAB2 : ‖A - B‖ ^ 2 = 4 := by rw [← dist_eq_norm, dist_pt_sq]; norm_num
  have hBCE : sqSideMultiset B C E = {4, 4, 4 * (2 - s) * (s + 1) ^ 2} := by
    simp only [sqSideMultiset_def, hbc2, norm_sub_rev C E, hEC_sq, hE_eq.1,
      Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have hm := case2_three_classes hx₀ hh hcard hdiam hcount (by simp [S] : B ∈ S)
    (by simp [S] : C ∈ S) (by simp [S] : E ∈ S) hBC hCE hEB
  rcases hm with hm1 | hm2 | hm3
  · have hABC : sqSideMultiset A B C = {4, 4, 4 * (2 - s)} := by
      simp only [sqSideMultiset_def, hAB2, hbc2, norm_sub_rev C A, hac2]
    rcases cancel_triple_pair (hBCE.symm.trans (hm1.trans hABC)) with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
      nlinarith
  · have h4 : (4 : ℝ) ∈ sqSideMultiset A C D := by
      rw [← hm2, mem_sqSideMultiset_iff]; left; exact hbc2.symm
    simp only [A, C, D, mem_sqSideMultiset_iff, ← dist_eq_norm, dist_pt_sq] at h4
    rcases h4 with h | h | h <;> nlinarith
  · have hBCD : sqSideMultiset B C D = {4, 4, 4 * h ^ 2} := by
      simp only [sqSideMultiset_def, hbc2, hcd2, norm_sub_rev D B, hbd2,
        Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl
    have heq : 4 * (2 - s) * (s + 1) ^ 2 = 4 * h ^ 2 := by
      rcases cancel_triple_pair (hBCE.symm.trans (hm3.trans hBCD)) with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
        linarith
    have hdiff : 4 * (2 - s) * (s + 1) ^ 2 - 4 * h ^ 2 = 4 * (2 - s) * (s ^ 2 + s - 1) := by
      rw [show h ^ 2 = 4 - s ^ 2 by linarith]; ring
    have hpos : 0 < 4 * (2 - s) * (s ^ 2 + s - 1) := mul_pos (by linarith) (by nlinarith)
    linarith

private lemma case2_subcase_2b_br2_pos {x₀ h : ℝ} (hx₀ : x₀ < 0) (hh : 0 < h)
    (hbc : (x₀ - 1) ^ 2 + h ^ 2 = 4) {E F : Plane} (hEy : 0 < E 1)
    (hE_eq : ‖E - pt (-1) 0‖ ^ 2 = 4 ∧ ‖E - pt 1 0‖ ^ 2 = 4 * h ^ 2)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0)) :
    False := by
  set A := pt (-1) 0; set B := pt 1 0; set D := pt x₀ (-h)
  set S : Set Plane := {A, B, pt x₀ h, D, E, F}
  set s : ℝ := 1 - x₀
  have hs1 : 1 < s := by linarith
  have hs_h : s ^ 2 + h ^ 2 = 4 := by dsimp [s]; linarith
  have h1 : (E 0 + 1) ^ 2 + E 1 ^ 2 = 4 := by
    have h' := hE_eq.1; dsimp only [A] at h'; rw [norm_sub_pt_sq_left] at h'; linarith
  have h2 : (E 0 - 1) ^ 2 + E 1 ^ 2 = 4 * h ^ 2 := by
    have h' := hE_eq.2; rw [norm_sub_pt_sq_left] at h'; linarith
  have hx : E 0 = 1 - h ^ 2 := by linarith
  have hy_sq : E 1 ^ 2 = (h * s) ^ 2 := by
    have : E 1 ^ 2 = h ^ 2 * (4 - h ^ 2) := by rw [hx] at h2; linarith
    rw [this, show 4 - h ^ 2 = s ^ 2 by linarith]; ring
  have hy : E 1 = h * s := (sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq).resolve_right fun heq ↦ by
    nlinarith [mul_pos hh (by linarith : 0 < s)]
  have hED_le := norm_sq_le_four_of_isDiameter hdiam (by simp [S] : E ∈ S) (by simp [S] : D ∈ S)
  have hED_eq : ‖E - D‖ ^ 2 = 4 + 4 * h ^ 2 := by
    have hh2 : h ^ 2 = 4 - s ^ 2 := by linarith
    have hh4 : h ^ 4 = (4 - s ^ 2) ^ 2 := by rw [show h ^ 4 = (h ^ 2) ^ 2 by ring, hh2]
    dsimp only [D]
    rw [norm_sub_pt_sq_left, hx, hy, show x₀ = 1 - s by dsimp only [s]; ring]
    ring_nf; rw [hh4, hh2]; ring
  nlinarith [sq_pos_of_pos hh]

private lemma case2_subcase_2b {x₀ h : ℝ} (hx₀ : x₀ < 0) (hh : 0 < h)
    (hbc : ‖pt 1 0 - pt x₀ h‖ ^ 2 = 4) (hcd : ‖pt x₀ h - pt x₀ (-h)‖ ^ 2 < 4) {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).distinctTriangleCount
      ≤ 3) :
    False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt x₀ h; set D := pt x₀ (-h)
  have hbc' : (x₀ - 1) ^ 2 + h ^ 2 = 4 := by
    rw [← dist_eq_norm, dist_pt_sq] at hbc; linear_combination hbc
  have hcd' : 4 * h ^ 2 < 4 := by
    rw [← dist_eq_norm, dist_pt_sq] at hcd; linarith
  have hnot_both : ¬ (({A, B, C} : Set Plane).AreCongruent {A, B, E} ∧
      ({A, B, C} : Set Plane).AreCongruent {A, B, F}) :=
    fun ⟨hE, hF⟩ ↦ case2_both_cong_abc_impossible hx₀ hh hcard hdiam (Or.inr hbc) hE hF
  have hmain : ∀ E' F' : Plane, ¬ ({A, B, C} : Set Plane).AreCongruent {A, B, E'} →
      ({A, B, C, D, E', F'} : Set Plane).ncard = 6 →
      IsDiameter ({A, B, C, D, E', F'} : Set Plane) A B →
      ({A, B, C, D, E', F'} : Set Plane).distinctTriangleCount ≤ 3 → False := by
    intro E' F' hnotE' hcard' hdiam' hcount'
    set S' : Set Plane := {A, B, C, D, E', F'}
    have hinj' := injective_of_ncard_six hcard'
    have hAB' : A ≠ B := hinj'.ne (by decide : (0 : Fin 6) ≠ 1)
    have hAE' : A ≠ E' := hinj'.ne (by decide : (0 : Fin 6) ≠ 4)
    have hBE' : B ≠ E' := hinj'.ne (by decide : (1 : Fin 6) ≠ 4)
    have hm := case2_three_classes hx₀ hh hcard' hdiam' hcount' (by simp [S'] : E' ∈ S')
      (by simp [S'] : A ∈ S') (by simp [S'] : B ∈ S') hAE'.symm hAB' hBE'
    have hAB_4 : ‖A - B‖ ^ 2 = 4 := by rw [← dist_eq_norm, dist_pt_sq]; norm_num
    have hE'AB_4 : (4 : ℝ) ∈ sqSideMultiset E' A B := by
      rw [mem_sqSideMultiset_iff]; right; left; exact hAB_4.symm
    have hne_ACD : sqSideMultiset E' A B ≠ sqSideMultiset A C D := fun heq ↦ by
      rw [heq] at hE'AB_4
      simp only [A, C, D, mem_sqSideMultiset_iff, ← dist_eq_norm, dist_pt_sq] at hE'AB_4
      rcases hE'AB_4 with h1 | h2 | h3 <;> nlinarith
    have hne_ABC : sqSideMultiset E' A B ≠ sqSideMultiset A B C := fun heq ↦
      hnotE' (areCongruent_triple_iff_sqSideMultiset.mpr (by
        rw [← heq]; simp [sqSideMultiset_def, Multiset.insert_eq_cons, ← Multiset.singleton_add]
        ac_rfl))
    have hBCD : sqSideMultiset E' A B = sqSideMultiset B C D := by tauto
    have hBCD' : ({4, ‖E' - A‖ ^ 2, ‖B - E'‖ ^ 2} : Multiset ℝ) = {4, 4, 4 * h ^ 2} := by
      have hbd2 : ‖D - B‖ ^ 2 = 4 := by rw [← dist_eq_norm, dist_pt_sq]; linarith
      have hcd2 : ‖C - D‖ ^ 2 = 4 * h ^ 2 := by rw [← dist_eq_norm, dist_pt_sq]; ring
      calc ({4, ‖E' - A‖ ^ 2, ‖B - E'‖ ^ 2} : Multiset ℝ)
          = sqSideMultiset E' A B := by
              simp [sqSideMultiset_def, hAB_4, Multiset.insert_eq_cons, ← Multiset.singleton_add]
              ac_rfl
        _ = sqSideMultiset B C D := hBCD
        _ = {4, 4, 4 * h ^ 2} := by
              simp [sqSideMultiset_def, hbc, hcd2, hbd2, Multiset.insert_eq_cons,
                ← Multiset.singleton_add]
              ac_rfl
    have hyne : E' 1 ≠ 0 := fun hy0 ↦ by
      rcases cancel_triple_pair hBCD' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hsq : (E' 0 + 1) ^ 2 = 2 ^ 2 := by
          dsimp only [A] at ha; rw [norm_sub_pt_sq_left, hy0] at ha; linear_combination ha
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h0 | h0
        · exact hBE' (eq_pt_of_coords (by linarith) hy0).symm
        · have hle := norm_sq_le_four_of_isDiameter hdiam' (by simp [S'] : E' ∈ S')
            (by simp [S'] : B ∈ S')
          dsimp only [B] at hle; rw [norm_sub_pt_sq_left, hy0] at hle; linarith
      · have hsq : (E' 0 - 1) ^ 2 = 2 ^ 2 := by
          rw [norm_sub_rev] at hb
          dsimp only [B] at hb; rw [norm_sub_pt_sq_left, hy0] at hb; linear_combination hb
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h0 | h0
        · have hle := norm_sq_le_four_of_isDiameter hdiam' (by simp [S'] : E' ∈ S')
            (by simp [S'] : A ∈ S')
          dsimp only [A] at hle; rw [norm_sub_pt_sq_left, hy0] at hle; linarith
        · exact hAE' (eq_pt_of_coords (by linarith) hy0).symm
    rcases cancel_triple_pair hBCD' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [norm_sub_rev] at hb
      rcases lt_or_gt_of_ne hyne with hyn | hyp
      · rcases refX_bundle x₀ h hcard' hdiam' hcount' with ⟨_, hd'', _⟩
        rw [← dist_eq_norm, ← isometry_refX.dist_eq E' A, dist_eq_norm] at ha
        rw [← dist_eq_norm, ← isometry_refX.dist_eq E' B, dist_eq_norm] at hb
        exact case2_subcase_2b_br2_pos hx₀ hh hbc' (by simp [refX]; linarith)
          ⟨by simpa [refX, A] using ha, by simpa [refX, B] using hb⟩ hd''
      · exact case2_subcase_2b_br2_pos hx₀ hh hbc' hyp ⟨ha, hb⟩ hdiam'
    · rw [norm_sub_rev] at hb
      rcases lt_or_gt_of_ne hyne with hyn | hyp
      · exact case2_subcase_2b_br1_neg hx₀ hh hbc' hcd' hyn ⟨hb, ha⟩ hcard' hdiam' hcount'
      · rcases refX_bundle x₀ h hcard' hdiam' hcount' with ⟨hc'', hd'', hcnt''⟩
        rw [← dist_eq_norm, ← isometry_refX.dist_eq E' A, dist_eq_norm] at ha
        rw [← dist_eq_norm, ← isometry_refX.dist_eq E' B, dist_eq_norm] at hb
        exact case2_subcase_2b_br1_neg hx₀ hh hbc' hcd' (by simp [refX]; linarith)
          ⟨by simpa [refX, B] using hb, by simpa [refX, A] using ha⟩ hc'' hd'' hcnt''
  by_cases hE_abc : ({A, B, C} : Set Plane).AreCongruent {A, B, E}
  · have hswap : ({A, B, C, D, F, E} : Set Plane) = {A, B, C, D, E, F} := by ext; simp; tauto
    exact hmain F E (fun hF ↦ hnot_both ⟨hE_abc, hF⟩)
      (by rwa [hswap]) (by rwa [hswap]) (by rwa [hswap])
  · exact hmain E F hE_abc hcard hdiam hcount

private lemma case2_mid_pos_impossible {x₀ : ℝ} (hx₀ : x₀ < 0)
    {E F : Plane} (hE_sq : ‖E - pt (-1) 0‖ ^ 2 = (x₀ + 1) ^ 2 + 1 ∧
      ‖E - pt 1 0‖ ^ 2 = (x₀ + 1) ^ 2 + 1)
    (hbc_le : (x₀ - 1) ^ 2 + 1 ≤ 4)
    (hcard : ({pt (-1) 0, pt 1 0, pt x₀ 1, pt x₀ (-1), E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ 1, pt x₀ (-1), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt x₀ 1, pt x₀ (-1), E, F} : Set Plane).distinctTriangleCount
      ≤ 3) :
    False := by
  set A := pt (-1) 0; set B := pt 1 0; set C := pt x₀ 1; set D := pt x₀ (-1)
  have hxE : E 0 = 0 := by
    have h1 := hE_sq.1; have h2 := hE_sq.2
    dsimp only [A] at h1; dsimp only [B] at h2
    rw [norm_sub_pt_sq_left] at h1 h2; linarith
  have hy_sq : E 1 ^ 2 = (x₀ + 1) ^ 2 := by
    have h1 := hE_sq.1; dsimp only [A] at h1
    rw [norm_sub_pt_sq_left, hxE] at h1; linarith
  have hcheck : ∀ E₂ F₂ : Plane, E₂ = pt 0 (x₀ + 1) →
      ({A, B, C, D, E₂, F₂} : Set Plane).ncard = 6 →
      IsDiameter ({A, B, C, D, E₂, F₂} : Set Plane) A B →
      ({A, B, C, D, E₂, F₂} : Set Plane).distinctTriangleCount ≤ 3 → False := by
    intro E₂ F₂ hE2 hc2 hd2 hcnt2
    have hinj2 := injective_of_ncard_six hc2
    have hm2 := case2_three_classes hx₀ one_pos hc2 hd2 hcnt2 (by simp : E₂ ∈ _)
      (by simp [A] : A ∈ _) (by simp [C] : C ∈ _) (hinj2.ne (by decide : (4 : Fin 6) ≠ 0))
      (hinj2.ne (by decide : (0 : Fin 6) ≠ 2)) (hinj2.ne (by decide : (2 : Fin 6) ≠ 4))
    have h4_in : ∀ {P Q R : Plane}, sqSideMultiset E₂ A C = sqSideMultiset P Q R →
        (4 : ℝ) ∈ sqSideMultiset P Q R → False := fun heq h4 ↦ by
      rw [← heq, hE2] at h4
      simp only [A, C, mem_sqSideMultiset_iff, ← dist_eq_norm, dist_pt_sq] at h4
      rcases h4 with h1 | h2 | h3 <;> nlinarith
    have hAB_4 : (4 : ℝ) ∈ sqSideMultiset A B C := by
      rw [mem_sqSideMultiset_iff]; left; rw [← dist_eq_norm, dist_pt_sq]; norm_num
    have hCD_4 : (4 : ℝ) ∈ sqSideMultiset A C D := by
      rw [mem_sqSideMultiset_iff]; right; left; rw [← dist_eq_norm, dist_pt_sq]; norm_num
    have hCD_4' : (4 : ℝ) ∈ sqSideMultiset B C D := by
      rw [mem_sqSideMultiset_iff]; right; left; rw [← dist_eq_norm, dist_pt_sq]; norm_num
    rcases hm2 with hm_a | hm_b | hm_c
    · exact h4_in hm_a hAB_4
    · exact h4_in hm_b hCD_4
    · exact h4_in hm_c hCD_4'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy | hy
  · exact hcheck E F (eq_pt_of_coords hxE hy) hcard hdiam hcount
  · rcases refX_bundle x₀ 1 hcard hdiam hcount with ⟨hc2, hd2, hcnt2⟩
    exact hcheck (refX E) (refX F) (eq_pt_of_coords (by simp [refX, hxE]) (by simp [refX, hy]))
      hc2 hd2 hcnt2

private lemma case2_mid_bc_impossible {x₀ : ℝ} (hx₀ : x₀ < 0)
    {E F : Plane} (hE_sq : ‖E - pt (-1) 0‖ ^ 2 = (x₀ - 1) ^ 2 + 1 ∧
      ‖E - pt 1 0‖ ^ 2 = (x₀ - 1) ^ 2 + 1)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ 1, pt x₀ (-1), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0)) :
    False := by
  set S : Set Plane := {pt (-1) 0, pt 1 0, pt x₀ 1, pt x₀ (-1), E, F}
  have h1 := hE_sq.1; have h2 := hE_sq.2
  rw [norm_sub_pt_sq_left] at h1 h2
  have hxE : E 0 = 0 := by linarith
  have hy_sq : E 1 ^ 2 = (1 - x₀) ^ 2 := by rw [hxE] at h1; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy | hy
  · have hle :=
      norm_sq_le_four_of_isDiameter hdiam (by simp [S] : E ∈ S) (by simp [S] : pt x₀ (-1) ∈ S)
    rw [norm_sub_pt_sq_left, hxE, hy] at hle; nlinarith
  · have hle :=
      norm_sq_le_four_of_isDiameter hdiam (by simp [S] : E ∈ S) (by simp [S] : pt x₀ 1 ∈ S)
    rw [norm_sub_pt_sq_left, hxE, hy] at hle; nlinarith

private lemma case2_subcase_2c {x₀ h : ℝ} (hx₀ : x₀ < 0) (hh : 0 < h)
    (hcd : ‖pt x₀ h - pt x₀ (-h)‖ ^ 2 = 4) (hbc : ‖pt 1 0 - pt x₀ h‖ ^ 2 < 4) {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).distinctTriangleCount
      ≤ 3) :
    False := by
  have hh1 : h = 1 := by
    rw [← dist_eq_norm, dist_pt_sq] at hcd; nlinarith [sq_nonneg (h - 1)]
  subst hh1
  set A := pt (-1) 0; set B := pt 1 0; set C := pt x₀ 1; set D := pt x₀ (-1)
  have hbc' : (x₀ - 1) ^ 2 + 1 < 4 := by
    rw [← dist_eq_norm, dist_pt_sq] at hbc
    linarith [show (x₀ - 1) ^ 2 + 1 = (1 - x₀) ^ 2 + (0 - 1) ^ 2 by ring]
  have hnot_both : ¬ (({A, B, C} : Set Plane).AreCongruent {A, B, E} ∧
      ({A, B, C} : Set Plane).AreCongruent {A, B, F}) :=
    fun ⟨hE, hF⟩ ↦ case2_both_cong_abc_impossible hx₀ one_pos hcard hdiam (Or.inl hcd) hE hF
  have hmain : ∀ E' F' : Plane, ¬ ({A, B, C} : Set Plane).AreCongruent {A, B, E'} →
      ({A, B, C, D, E', F'} : Set Plane).ncard = 6 →
      IsDiameter ({A, B, C, D, E', F'} : Set Plane) A B →
      ({A, B, C, D, E', F'} : Set Plane).distinctTriangleCount ≤ 3 → False := by
    intro E' F' hnotE' hcard' hdiam' hcount'
    set S' : Set Plane := {A, B, C, D, E', F'}
    have hinj' := injective_of_ncard_six hcard'
    have hm := case2_three_classes hx₀ one_pos hcard' hdiam' hcount' (by simp [S'] : E' ∈ S')
      (by simp [S'] : A ∈ S') (by simp [S'] : B ∈ S')
      (hinj'.ne (by decide : (4 : Fin 6) ≠ 0))
      (hinj'.ne (by decide : (0 : Fin 6) ≠ 1))
      (hinj'.ne (by decide : (1 : Fin 6) ≠ 4))
    have hne_ABC : sqSideMultiset E' A B ≠ sqSideMultiset A B C := fun heq ↦
      hnotE' (areCongruent_triple_iff_sqSideMultiset.mpr (by
        rw [← heq]; simp [sqSideMultiset_def, Multiset.insert_eq_cons, ← Multiset.singleton_add]
        ac_rfl))
    have hAB_4 : ‖A - B‖ ^ 2 = 4 := by rw [← dist_eq_norm, dist_pt_sq]; norm_num
    have hE'AB : sqSideMultiset E' A B = {4, ‖E' - A‖ ^ 2, ‖E' - B‖ ^ 2} := by
      simp only [sqSideMultiset_def, hAB_4, norm_sub_rev B E', Multiset.insert_eq_cons,
        ← Multiset.singleton_add]
      abel
    have hCD_4 : ‖C - D‖ ^ 2 = 4 := by rw [norm_pt_sub_pt_sq]; norm_num
    rcases (by tauto : sqSideMultiset E' A B = sqSideMultiset A C D ∨
        sqSideMultiset E' A B = sqSideMultiset B C D) with h_acd | h_bcd
    · have hRHS : sqSideMultiset A C D = {4, (x₀ + 1) ^ 2 + 1, (x₀ + 1) ^ 2 + 1} := by
        simp [sqSideMultiset_def, hCD_4,
          show ‖A - C‖ ^ 2 = (x₀ + 1) ^ 2 + 1 by rw [norm_pt_sub_pt_sq]; ring,
          show ‖D - A‖ ^ 2 = (x₀ + 1) ^ 2 + 1 by rw [norm_pt_sub_pt_sq]; ring,
          Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      rcases cancel_triple_pair (hE'AB.symm.trans (h_acd.trans hRHS)) with h | h <;>
        exact case2_mid_pos_impossible hx₀ h hbc'.le hcard' hdiam' hcount'
    · have hRHS : sqSideMultiset B C D = {4, (x₀ - 1) ^ 2 + 1, (x₀ - 1) ^ 2 + 1} := by
        simp [sqSideMultiset_def, hCD_4,
          show ‖B - C‖ ^ 2 = (x₀ - 1) ^ 2 + 1 by rw [norm_pt_sub_pt_sq]; ring,
          show ‖D - B‖ ^ 2 = (x₀ - 1) ^ 2 + 1 by rw [norm_pt_sub_pt_sq]; ring,
          Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      rcases cancel_triple_pair (hE'AB.symm.trans (h_bcd.trans hRHS)) with h | h <;>
        exact case2_mid_bc_impossible hx₀ h hdiam'
  by_cases hE_abc : ({A, B, C} : Set Plane).AreCongruent {A, B, E}
  · have hswap : ({A, B, C, D, F, E} : Set Plane) = {A, B, C, D, E, F} := by ext; simp; tauto
    exact hmain F E (fun hF ↦ hnot_both ⟨hE_abc, hF⟩)
      (by rwa [hswap]) (by rwa [hswap]) (by rwa [hswap])
  · exact hmain E F hE_abc hcard hdiam hcount

private lemma case2_subcase_2d {x₀ h : ℝ} (hx₀ : x₀ < 0) (hh : 0 < h)
    (hcd : ‖pt x₀ h - pt x₀ (-h)‖ ^ 2 = 4) (hbc : ‖pt 1 0 - pt x₀ h‖ ^ 2 = 4) {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).distinctTriangleCount
      ≤ 3) :
    False := by
  have hh1 : h = 1 := by
    rw [← dist_eq_norm, dist_pt_sq] at hcd; nlinarith [sq_nonneg (h - 1)]
  subst hh1
  set A := pt (-1) 0; set B := pt 1 0; set C := pt x₀ 1; set D := pt x₀ (-1)
  set S : Set Plane := {A, B, C, D, E, F}
  have hbc' : (x₀ - 1) ^ 2 + 1 = 4 := by
    rw [← dist_eq_norm, dist_pt_sq] at hbc; linear_combination hbc
  have hinj := injective_of_ncard_six hcard
  have hEC : E ≠ C := hinj.ne (by decide : (4 : Fin 6) ≠ 2)
  have hED : E ≠ D := hinj.ne (by decide : (4 : Fin 6) ≠ 3)
  have hAB_4 : ‖A - B‖ ^ 2 = 4 := by rw [← dist_eq_norm, dist_pt_sq]; norm_num
  have hEAB : sqSideMultiset E A B = {4, ‖E - A‖ ^ 2, ‖E - B‖ ^ 2} := by
    simp only [sqSideMultiset_def, hAB_4, norm_sub_rev B E, Multiset.insert_eq_cons,
      ← Multiset.singleton_add]
    abel
  have hm := case2_three_classes hx₀ one_pos hcard hdiam hcount (by simp [S] : E ∈ S)
    (by simp [S] : A ∈ S) (by simp [S] : B ∈ S) (hinj.ne (by decide : (4 : Fin 6) ≠ 0))
    (hinj.ne (by decide : (0 : Fin 6) ≠ 1)) (hinj.ne (by decide : (1 : Fin 6) ≠ 4))
  rcases hm with hm_abc | hm_acd | hm_bcd
  · have hRHS : sqSideMultiset A B C = {4, 4, (x₀ + 1) ^ 2 + 1} := by
      simp [sqSideMultiset_def, hAB_4, hbc, norm_sub_rev C A,
        show ‖A - C‖ ^ 2 = (x₀ + 1) ^ 2 + 1 by rw [norm_pt_sub_pt_sq]; ring]
    rcases cancel_triple_pair (hEAB.symm.trans (hm_abc.trans hRHS)) with ⟨hEA, hEB⟩ | ⟨hEA, hEB⟩
    · dsimp only [A] at hEA; dsimp only [B] at hEB
      rw [norm_sub_pt_sq_left] at hEA hEB
      have hxE : E 0 = -x₀ := by linarith
      have hy_sq : E 1 ^ 2 = 1 := by rw [hxE] at hEA; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : E 1 ^ 2 = 1 ^ 2) with hy | hy
      · have hle :=
          norm_sq_le_four_of_isDiameter hdiam (by simp [S] : E ∈ S) (by simp [S] : D ∈ S)
        dsimp only [D] at hle; rw [norm_sub_pt_sq_left, hxE, hy] at hle
        nlinarith [sq_pos_of_neg hx₀]
      · have hle :=
          norm_sq_le_four_of_isDiameter hdiam (by simp [S] : E ∈ S) (by simp [S] : C ∈ S)
        dsimp only [C] at hle; rw [norm_sub_pt_sq_left, hxE, hy] at hle
        nlinarith [sq_pos_of_neg hx₀]
    · dsimp only [A] at hEA; dsimp only [B] at hEB
      rw [norm_sub_pt_sq_left] at hEA hEB
      have hxE : E 0 = x₀ := by linarith
      have hy_sq : E 1 ^ 2 = 1 := by rw [hxE] at hEB; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : E 1 ^ 2 = 1 ^ 2) with hy | hy
      · exact hEC (eq_pt_of_coords hxE hy)
      · exact hED (eq_pt_of_coords hxE hy)
  · have hRHS : sqSideMultiset A C D = {4, (x₀ + 1) ^ 2 + 1, (x₀ + 1) ^ 2 + 1} := by
      simp [sqSideMultiset_def, hcd,
        show ‖A - C‖ ^ 2 = (x₀ + 1) ^ 2 + 1 by rw [norm_pt_sub_pt_sq]; ring,
        show ‖D - A‖ ^ 2 = (x₀ + 1) ^ 2 + 1 by rw [norm_pt_sub_pt_sq]; ring,
        Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    rcases cancel_triple_pair (hEAB.symm.trans (hm_acd.trans hRHS)) with h | h <;>
      exact case2_mid_pos_impossible hx₀ h hbc'.le hcard hdiam hcount
  · have hRHS : sqSideMultiset B C D = {4, (x₀ - 1) ^ 2 + 1, (x₀ - 1) ^ 2 + 1} := by
      simp [sqSideMultiset_def, hcd,
        show ‖B - C‖ ^ 2 = (x₀ - 1) ^ 2 + 1 by rw [norm_pt_sub_pt_sq]; ring,
        show ‖D - B‖ ^ 2 = (x₀ - 1) ^ 2 + 1 by rw [norm_pt_sub_pt_sq]; ring,
        Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    rcases cancel_triple_pair (hEAB.symm.trans (hm_bcd.trans hRHS)) with h | h <;>
      exact case2_mid_bc_impossible hx₀ h hdiam

/-- **Case 2 of `thm.3-triangles` (Non-Rhombus Kite)**: if `A = (-1, 0)`, `B = (1, 0)`,
`C = (x₀, h)`, `D = (x₀, -h)` with `x₀ < 0` and `h > 0`, and `{A, B, C, D, E, F}` is a six-point
set with diameter `AB` spanning at most `3` distinct triangles, then `{A, B, C, D, E, F}` is the
vertex set of a regular hexagon (via Subcase 2a and `hexagon_regularizer`; Subcases 2b–2d yield
contradictions). -/
theorem three_triangles_case2_kite {x₀ h : ℝ} (hx₀ : x₀ < 0) (hh : 0 < h) {E F : Plane}
    (hcard : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).ncard = 6)
    (hdiam : IsDiameter ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane)
      (pt (-1) 0) (pt 1 0))
    (hcount : ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane).distinctTriangleCount
      ≤ 3) :
    EuclideanGeometry.IsRegularPolygonVertexSet 6
      ({pt (-1) 0, pt 1 0, pt x₀ h, pt x₀ (-h), E, F} : Set Plane) := by
  have hCD_le : ‖pt x₀ h - pt x₀ (-h)‖ ^ 2 ≤ 4 :=
    norm_sq_le_four_of_isDiameter hdiam (by simp) (by simp)
  have hBC_le : ‖pt 1 0 - pt x₀ h‖ ^ 2 ≤ 4 :=
    norm_sq_le_four_of_isDiameter hdiam (by simp) (by simp)
  by_cases hCD : ‖pt x₀ h - pt x₀ (-h)‖ ^ 2 = 4 <;>
    by_cases hBC : ‖pt 1 0 - pt x₀ h‖ ^ 2 = 4
  · exact False.elim (case2_subcase_2d hx₀ hh hCD hBC hcard hdiam hcount)
  · exact False.elim (case2_subcase_2c hx₀ hh hCD (lt_of_le_of_ne hBC_le hBC) hcard hdiam hcount)
  · exact False.elim (case2_subcase_2b hx₀ hh hBC (lt_of_le_of_ne hCD_le hCD) hcard hdiam hcount)
  · exact case2_subcase_2a hx₀ hh hcard hdiam hcount hCD hBC

end Papers.arxiv_2308_13107
