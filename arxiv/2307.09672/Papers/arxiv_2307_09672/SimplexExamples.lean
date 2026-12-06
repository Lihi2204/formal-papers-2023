module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Haider, Martin Ehler, Peter Balazs,
   "Convex Geometry of ReLU-layers, Injectivity on the Ball and Local Reconstruction",
   arXiv:2307.09672 (v1), https://arxiv.org/abs/2307.09672. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09672.FrameDefs
public import Papers.arxiv_2307_09672.PolytopeFacets
public import Papers.arxiv_2307_09672.PolytopeBiasEstimation
public import Papers.arxiv_2307_09672.Reconstruction

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Simplicial Polytope Frames and Non-Negative Omnidirectionality Witness

Formalization of the simplicial regular-polytope frame examples and the 3D non-omnidirectional yet
non-negatively omnidirectional witness from Haider, Ehler, and Balazs (`arXiv:2307.09672v1`),
proved under standard Lean axioms:

* The 2D Mercedes-Benz frame `mercedesBenzFrame` (equilateral triangle, tight frame bound `3 / 2`,
  sharp bias `-1 / 2`, PBE biases `pbeVertexBias = pbeSphereBias = pbeBallBias = -1 / 2`, ball
  injectivity, and local reconstruction via facets).
* The 3D Tetrahedron frame `tetrahedronFrame` (regular tetrahedron, facet classification via
  `Convex.isFace_closedSimplex_iff`, `pbeVertexBias = -1 / 3`,
  `pbeSphereBias = pbeBallBias = -1 / √3`, sharp `(-1 / √3)`-rectifying ball injectivity, and local
  reconstruction via facets).
* The 3D non-omnidirectional yet non-negatively omnidirectional frame `nonnegCone3DFrame`
  (`0`-rectifying, injective, and locally reconstructible via positive facets on
  `nonnegClosedBall (Fin 3) 1`).

## Main declarations

* Conical helper: `mem_facetCone_convexHull_three`.
* Mercedes-Benz frame: `mercedesBenzFrame`, `sum_norm_inner_sq_mercedesBenzFrame`,
  `isOmnidirectional_mercedesBenzFrame`, `facet_mercedesBenzFrame_iff`,
  `pbeVertexBias_mercedesBenzFrame`, `pbeSphereBias_mercedesBenzFrame`,
  `pbeBallBias_mercedesBenzFrame`, `isAlphaRectifying_mercedesBenzFrame`,
  `not_isAlphaRectifying_mercedesBenzFrame_of_gt`, `injOn_reluLayer_mercedesBenzFrame`,
  `exists_isFacet_facetLeftInverse_reluLayer_eq_mercedesBenzFrame`.
* Tetrahedron frame: `tetrahedronFrame`, `isOmnidirectional_tetrahedronFrame`,
  `facet_tetrahedronFrame_iff`, `pbeVertexBias_tetrahedronFrame`,
  `pbeSphereBias_tetrahedronFrame`, `pbeBallBias_tetrahedronFrame`,
  `isAlphaRectifying_tetrahedronFrame`, `not_isAlphaRectifying_tetrahedronFrame_of_gt`,
  `injOn_reluLayer_tetrahedronFrame`,
  `exists_isFacet_facetLeftInverse_reluLayer_eq_tetrahedronFrame`.
* Non-negative witness: `nonnegCone3DFrame`, `not_isOmnidirectional_nonnegCone3DFrame`,
  `isNonnegOmnidirectional_nonnegCone3DFrame`, `isAlphaRectifying_nonnegCone3DFrame`,
  `injOn_reluLayer_nonnegCone3DFrame`,
  `exists_mem_posFacetSet_facetLeftInverse_reluLayer_eq_nonnegCone3DFrame`.

## Source correspondence

Corresponds to `camera_ready.tex` (`arXiv:2307.09672v1`,
Sections 3, 4.1, 4.2, and 4.4): Mercedes-Benz and Tetrahedron frames (`camera_ready.tex:343–390`,
Figure 1, Example 1(a) at `camera_ready.tex:594–595`) and the non-negative
omnidirectionality witness (`camera_ready.tex:704–717`, Figure 3 right, and
Remark 4.7).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09672

noncomputable section

open Module (finrank)
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Shared Simplex, Index, and Conical-Hull Helpers -/

section SharedHelpers

private lemma isFacet_closedSimplex_iff {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {F : Set (EuclideanSpace ℝ (Fin n))} :
    Convex.IsFacet s.closedSimplex F ↔
      ∃ k : Fin (n + 1), F = convexHull ℝ (s.points '' ({k}ᶜ : Set (Fin (n + 1)))) := by
  have hPdim : finrank ℝ (vectorSpan ℝ s.closedSimplex) = n := by
    rw [Affine.Simplex.closedSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan]
    exact s.independent.finrank_vectorSpan (Fintype.card_fin (n + 1))
  rw [Convex.isFacet_iff_finrank_vectorSpan, Convex.isFace_closedSimplex_iff s, hPdim]
  constructor
  · rintro ⟨⟨I, rfl⟩, hFne, hFdim⟩
    have hI_ne : I.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hFne
    have hdimI : finrank ℝ (vectorSpan ℝ (convexHull ℝ (s.points '' I))) = I.ncard - 1 := by
      rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
      exact (s.independent.affineIndepOn I).finrank_vectorSpan_image I.toFinite hI_ne
    have hI_card : I.ncard = n := by
      have hpos : 0 < I.ncard := (Set.ncard_pos I.toFinite).mpr hI_ne; omega
    have hcompl_card : Iᶜ.ncard = 1 := by
      have hadd := Set.ncard_add_ncard_compl I
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hadd; omega
    obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp hcompl_card
    exact ⟨k, by rw [← compl_compl I, hk]⟩
  · rintro ⟨k, rfl⟩
    have hIc_card : ({k}ᶜ : Set (Fin (n + 1))).ncard = n := by
      have hadd := Set.ncard_add_ncard_compl ({k} : Set (Fin (n + 1)))
      rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at hadd; omega
    have hIc_ne : ({k}ᶜ : Set (Fin (n + 1))).Nonempty :=
      (Set.ncard_pos ({k}ᶜ : Set (Fin (n + 1))).toFinite).mp (by omega)
    refine ⟨⟨{k}ᶜ, rfl⟩, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := hIc_ne; exact ⟨s.points j, subset_convexHull ℝ _ ⟨j, hj, rfl⟩⟩
    · rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
        (s.independent.affineIndepOn ({k}ᶜ : Set (Fin (n + 1)))).finrank_vectorSpan_image
          ({k}ᶜ : Set (Fin (n + 1))).toFinite hIc_ne, hIc_card]
      omega

private lemma mem_closedSimplex_face_compl_iff {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (i k : Fin (n + 1)) :
    s.points i ∈ convexHull ℝ (s.points '' ({k}ᶜ : Set (Fin (n + 1)))) ↔ i ≠ k := by
  have h := s.point_mem_faceSet_iff (K := ({k}ᶜ : Finset (Fin (n + 1)))) (i := i)
  simpa [Affine.Simplex.faceSet_def] using h

private lemma isOmnidirectional_of_simplex_pos_combo {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) {w : Fin (n + 1) → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hw_zero : ∑ i, w i • s.points i = 0) :
    IsOmnidirectional s.points := by
  have hspan : affineSpan ℝ (Set.range s.points) = ⊤ := by
    refine (AffineSubspace.direction_eq_top_iff_of_nonempty
      ⟨s.points 0, subset_affineSpan ℝ (Set.range s.points) (Set.mem_range_self 0)⟩).mp ?_
    rw [direction_affineSpan]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [s.independent.finrank_vectorSpan (Fintype.card_fin (n + 1)), finrank_euclideanSpace_fin]
  let b : AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n)) := ⟨s.points, s.independent, hspan⟩
  rw [isOmnidirectional_iff, framePolytope_def]
  change (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range b))
  rw [b.interior_convexHull]
  intro i
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) = Finset.univ.affineCombination ℝ b w := by
    rw [Finset.affineCombination_eq_linear_combination Finset.univ b w hw_sum]; exact hw_zero.symm
  rw [h0, b.coord_apply_combination_of_mem (Finset.mem_univ i) hw_sum]
  exact hw_pos i

private lemma not_isFrame_subframe_of_card_lt {n : ℕ} {ι : Type*}
    {X : ι → EuclideanSpace ℝ (Fin n)} {S : Finset ι} (hcard : S.card < n) :
    ¬ FiniteFrame.IsFrame ℝ (subframe X S) := by
  intro hfr
  have hle : finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ S.card := by
    calc finrank ℝ (EuclideanSpace ℝ (Fin n))
        = finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := (finrank_top _ _).symm
      _ = finrank ℝ (Submodule.span ℝ (Set.range (subframe X S))) := by
          rw [FiniteFrame.isFrame_iff_span_range_eq_top.mp hfr]
      _ ≤ Fintype.card S := finrank_range_le_card _
      _ = S.card := Fintype.card_coe S
  rw [finrank_euclideanSpace_fin] at hle; omega

/-- Any nonnegative linear combination `a • u + b • v + c • w` lies in the conical hull
`facetCone (convexHull ℝ {u, v, w})`. -/
theorem mem_facetCone_convexHull_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v w x : E} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a • u + b • v + c • w = x) :
    x ∈ facetCone (convexHull ℝ ({u, v, w} : Set E)) := by
  let t : ℝ := a + b + c
  have ht : 0 ≤ t := by linarith
  rcases eq_or_lt_of_le ht with ht0 | ht_pos
  · have hx0 : x = 0 := by
      rw [← hsum, show a = 0 by linarith, show b = 0 by linarith, show c = 0 by linarith]; simp
    exact hx0 ▸ zero_mem_facetCone ⟨u, subset_convexHull ℝ _ (by simp)⟩
  · refine mem_facetCone.mpr ⟨t, ht, (a / t) • u + (b / t) • v + (c / t) • w, ?_, ?_⟩
    · have h1 : (a / t) • u + (b / t) • v + (c / t) • w =
          ∑ i : Fin 3, (![a / t, b / t, c / t] i) • (![u, v, w] i) := by simp [Fin.sum_univ_three]
      rw [h1]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ ?_) ?_ fun i _ ↦ ?_
      · fin_cases i
        · exact div_nonneg ha ht
        · exact div_nonneg hb ht
        · exact div_nonneg hc ht
      · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        dsimp only [t]; rw [← add_div, ← add_div, div_self ht_pos.ne']
      · fin_cases i <;> exact subset_convexHull ℝ _ (by simp)
    · rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        mul_div_cancel₀ _ ht_pos.ne', mul_div_cancel₀ _ ht_pos.ne',
        mul_div_cancel₀ _ ht_pos.ne', hsum]

private lemma fin3_sum_compl {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) {i k : Fin 3}
    (hik : i ≠ k) (hfk : f k = 0) :
    ∃ j : Fin 3, i ≠ j ∧ ∑ m : Fin 3, f m = f i + f j := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases k <;> try exact absurd rfl hik
  · exact ⟨2, by decide, by change f 1 = 0 at hfk; change _ = f 0 + f 2; rw [hfk, add_zero]⟩
  · exact ⟨1, by decide, by change f 2 = 0 at hfk; change _ = f 0 + f 1; rw [hfk, add_zero]⟩
  · exact ⟨2, by decide, by change f 0 = 0 at hfk; change _ = f 1 + f 2; rw [hfk, zero_add]⟩
  · exact ⟨0, by decide, by change f 2 = 0 at hfk; change _ = f 1 + f 0; rw [hfk, add_zero]; ac_rfl⟩
  · exact ⟨1, by decide, by change f 0 = 0 at hfk; change _ = f 2 + f 1; rw [hfk, zero_add]; ac_rfl⟩
  · exact ⟨0, by decide, by change f 1 = 0 at hfk; change _ = f 2 + f 0; rw [hfk, add_zero]; ac_rfl⟩

private lemma fin4_sum_compl {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) {i k : Fin 4}
    (hik : i ≠ k) (hfk : f k = 0) :
    ∃ j₁ j₂ : Fin 4, i ≠ j₁ ∧ i ≠ j₂ ∧ j₁ ≠ j₂ ∧ ∑ m : Fin 4, f m = f i + f j₁ + f j₂ := by
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases k <;> try exact absurd rfl hik
  · exact ⟨2, 3, by decide, by decide, by decide, by change f 1 = 0 at hfk; simp [hfk, add_assoc]⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by change f 2 = 0 at hfk; simp [hfk, add_assoc]⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by change f 3 = 0 at hfk; simp [hfk, add_assoc]⟩
  · exact ⟨2, 3, by decide, by decide, by decide, by change f 0 = 0 at hfk; simp [hfk, add_assoc]⟩
  · exact ⟨0, 3, by decide, by decide, by decide,
      by change f 2 = 0 at hfk; change _ = f 1 + f 0 + f 3; rw [hfk, add_zero]; ac_rfl⟩
  · exact ⟨0, 2, by decide, by decide, by decide,
      by change f 3 = 0 at hfk; change _ = f 1 + f 0 + f 2; rw [hfk, add_zero]; ac_rfl⟩
  · exact ⟨1, 3, by decide, by decide, by decide,
      by change f 0 = 0 at hfk; change _ = f 2 + f 1 + f 3; rw [hfk, zero_add]; ac_rfl⟩
  · exact ⟨0, 3, by decide, by decide, by decide,
      by change f 1 = 0 at hfk; change _ = f 2 + f 0 + f 3; simp only [hfk, add_zero]; ac_rfl⟩
  · exact ⟨0, 1, by decide, by decide, by decide,
      by change f 3 = 0 at hfk; change _ = f 2 + f 0 + f 1; rw [hfk, add_zero]; ac_rfl⟩
  · exact ⟨1, 2, by decide, by decide, by decide,
      by change f 0 = 0 at hfk; change _ = f 3 + f 1 + f 2; rw [hfk, zero_add]; ac_rfl⟩
  · exact ⟨0, 2, by decide, by decide, by decide,
      by change f 1 = 0 at hfk; change _ = f 3 + f 0 + f 2; simp only [hfk, add_zero]; ac_rfl⟩
  · exact ⟨0, 1, by decide, by decide, by decide,
      by change f 2 = 0 at hfk; change _ = f 3 + f 0 + f 1; simp only [hfk, add_zero]; ac_rfl⟩

end SharedHelpers

/-! ### 1. Mercedes-Benz Frame in `ℝ²` -/

section MercedesBenz

/-- The 2D Mercedes-Benz frame with unit vectors `(0, 1)`, `(-√3 / 2, -1 / 2)`, and
`(√3 / 2, -1 / 2)`. -/
@[nolint defsWithUnderscore]
def mercedesBenzFrame : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-(Real.sqrt 3 / 2), -1 / 2],
    WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2]]

/-- Definitional equation for `mercedesBenzFrame`. -/
theorem mercedesBenzFrame_def :
    mercedesBenzFrame =
      ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-(Real.sqrt 3 / 2), -1 / 2],
        WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2]] := by rfl

/-- First vector of `mercedesBenzFrame`. -/
@[simp, grind =]
theorem mercedesBenzFrame_zero :
    mercedesBenzFrame 0 = WithLp.toLp 2 ![0, 1] := by rfl

/-- Second vector of `mercedesBenzFrame`. -/
@[simp, grind =]
theorem mercedesBenzFrame_one :
    mercedesBenzFrame 1 = WithLp.toLp 2 ![-(Real.sqrt 3 / 2), -1 / 2] := by rfl

/-- Third vector of `mercedesBenzFrame`. -/
@[simp, grind =]
theorem mercedesBenzFrame_two :
    mercedesBenzFrame 2 = WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2] := by rfl

private lemma mercedesBenzFrame_inner (i j : Fin 3) :
    ⟪mercedesBenzFrame i, mercedesBenzFrame j⟫_ℝ = if i = j then 1 else -1 / 2 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;>
    simp [mercedesBenzFrame, dotProduct, Fin.sum_univ_two] <;> nlinarith [hsq3]

private lemma mercedesBenzFrame_inner_self (i : Fin 3) :
    ⟪mercedesBenzFrame i, mercedesBenzFrame i⟫_ℝ = 1 := by
  rw [mercedesBenzFrame_inner, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma mercedesBenzFrame_inner_ne {i j : Fin 3} (h : i ≠ j) :
    ⟪mercedesBenzFrame i, mercedesBenzFrame j⟫_ℝ = -1 / 2 := by
  rw [mercedesBenzFrame_inner, ite_eq_right_iff.mpr fun heq ↦ absurd heq h]

/-- Every vector of `mercedesBenzFrame` has unit Euclidean norm. -/
theorem norm_mercedesBenzFrame (i : Fin 3) : ‖mercedesBenzFrame i‖ = 1 := by
  have hsq : ‖mercedesBenzFrame i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, mercedesBenzFrame_inner_self]
  nlinarith [norm_nonneg (mercedesBenzFrame i)]

/-- `mercedesBenzFrame` is a `(3 / 2)`-tight frame on `EuclideanSpace ℝ (Fin 2)`:
`∑ i, ‖⟪mercedesBenzFrame i, y⟫_ℝ‖ ^ 2 = (3 / 2) * ‖y‖ ^ 2`. -/
theorem sum_norm_inner_sq_mercedesBenzFrame (y : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, ‖⟪mercedesBenzFrame i, y⟫_ℝ‖ ^ 2 = (3 / 2 : ℝ) * ‖y‖ ^ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [mercedesBenzFrame, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]
  nlinarith [hsq3]

/-- `mercedesBenzFrame` is a finite frame of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_mercedesBenzFrame : FiniteFrame.IsFrame ℝ mercedesBenzFrame :=
  FiniteFrame.isFrame_iff.mpr ⟨3 / 2, 3 / 2, FiniteFrame.hasBounds_iff.mpr
    ⟨by norm_num, le_rfl, fun y ↦ by
      rw [sum_norm_inner_sq_mercedesBenzFrame y]; exact ⟨le_rfl, le_rfl⟩⟩⟩

private def mercedesBenzSimplex : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  Affine.Simplex.ofLinearIndependentSubZero mercedesBenzFrame (by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    rw [Fin.sum_univ_two] at hc
    have h0 : c 0 * (-(Real.sqrt 3 / 2)) + c 1 * (Real.sqrt 3 / 2) = 0 := by
      simpa [mercedesBenzFrame] using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hc
    have h1 : c 0 * (-1 / 2 - 1) + c 1 * (-1 / 2 - 1) = 0 := by
      simpa [mercedesBenzFrame] using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hc
    have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hc0 : c 0 = 0 := by nlinarith
    have hc1 : c 1 = 0 := by nlinarith
    fin_cases i <;> assumption)

/-- `mercedesBenzFrame` is omnidirectional (`0 ∈ interior (framePolytope mercedesBenzFrame)`). -/
theorem isOmnidirectional_mercedesBenzFrame : IsOmnidirectional mercedesBenzFrame := by
  refine isOmnidirectional_of_simplex_pos_combo mercedesBenzSimplex (w := fun _ ↦ (1 / 3 : ℝ))
    (fun _ ↦ by norm_num) (by rw [Fin.sum_univ_three]; norm_num) ?_
  ext j; rw [Fin.sum_univ_three]
  fin_cases j
  · simp [mercedesBenzSimplex, mercedesBenzFrame]
  · simp [mercedesBenzSimplex, mercedesBenzFrame]; norm_num

/-- Classification of the edge facets of `framePolytope mercedesBenzFrame`. -/
theorem facet_mercedesBenzFrame_iff {F : Set (EuclideanSpace ℝ (Fin 2))} :
    Convex.IsFacet (framePolytope mercedesBenzFrame) F ↔
      ∃ k : Fin 3, F = convexHull ℝ (mercedesBenzFrame '' ({k}ᶜ : Set (Fin 3))) :=
  isFacet_closedSimplex_iff (by omega) mercedesBenzSimplex

/-- The vertex-correlation PBE bias of `mercedesBenzFrame` is identically `-1 / 2`. -/
theorem pbeVertexBias_mercedesBenzFrame (i : Fin 3) :
    pbeVertexBias mercedesBenzFrame i = -1 / 2 := by
  obtain ⟨F, hF, hiF, ℓ, hℓF, heq⟩ :=
    exists_eq_pbeVertexBias isOmnidirectional_mercedesBenzFrame norm_mercedesBenzFrame i
  refine le_antisymm ?_ ?_
  · obtain ⟨j, k, hji, hik, hjk⟩ : ∃ j k : Fin 3, j ≠ i ∧ i ≠ k ∧ j ≠ k := by
      fin_cases i
      · exact ⟨1, 2, by decide⟩
      · exact ⟨0, 2, by decide⟩
      · exact ⟨0, 1, by decide⟩
    let F₀ := convexHull ℝ (mercedesBenzFrame '' ({k}ᶜ : Set (Fin 3)))
    have hF₀ := facet_mercedesBenzFrame_iff.mpr ⟨k, rfl⟩
    calc pbeVertexBias mercedesBenzFrame i
        ≤ ⟪mercedesBenzFrame j, mercedesBenzFrame i⟫_ℝ :=
          pbeVertexBias_le_inner_of_mem hF₀ (subset_convexHull ℝ _ ⟨i, hik, rfl⟩)
            (subset_convexHull ℝ _ ⟨j, hjk, rfl⟩)
      _ = -1 / 2 := mercedesBenzFrame_inner_ne hji
  · rw [heq, mercedesBenzFrame_inner]; split_ifs <;> norm_num

/-- The spherical PBE bias of `mercedesBenzFrame` is identically `-1 / 2`. -/
theorem pbeSphereBias_mercedesBenzFrame (i : Fin 3) :
    pbeSphereBias mercedesBenzFrame i = -1 / 2 := by
  have h_omni := isOmnidirectional_mercedesBenzFrame
  have hunit := norm_mercedesBenzFrame
  refine le_antisymm
    ((pbeSphereBias_le_pbeVertexBias h_omni hunit i).trans (pbeVertexBias_mercedesBenzFrame i).le)
    ?_
  obtain ⟨F, hF, hiF, y, hyS, heq⟩ := exists_eq_pbeSphereBias h_omni hunit i
  rw [heq]
  obtain ⟨k, rfl⟩ := facet_mercedesBenzFrame_iff.mp hF
  have hik : i ≠ k := (mem_closedSimplex_face_compl_iff mercedesBenzSimplex i k).mp hiF
  obtain ⟨⟨t, ht0, p, hpF, rfl⟩, hy_norm⟩ := mem_facetSpherePiece.mp hyS
  obtain ⟨c, hc0, hc_out, _, hcp⟩ := (mem_face_iff_convexCombo hF.isFace).mp hpF
  have hck : c k = 0 := hc_out k fun hk_in ↦
    ((mem_closedSimplex_face_compl_iff mercedesBenzSimplex k k).mp (mem_facetIndices.mp hk_in)) rfl
  obtain ⟨j, hij, hsum⟩ :=
    fin3_sum_compl (fun m ↦ c m • mercedesBenzFrame m) hik (by rw [hck, zero_smul])
  have hy_eq : t • p = (t * c i) • mercedesBenzFrame i + (t * c j) • mercedesBenzFrame j := by
    rw [← hcp, hsum, smul_add, smul_smul, smul_smul]
  have ha : 0 ≤ t * c i := mul_nonneg ht0 (hc0 i)
  have hb : 0 ≤ t * c j := mul_nonneg ht0 (hc0 j)
  have hnorm_sq : (t * c i) ^ 2 + (t * c j) ^ 2 - (t * c i) * (t * c j) = 1 := by
    have h1 : ‖t • p‖ ^ 2 = 1 := by rw [hy_norm, one_pow]
    rw [hy_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, hunit i, hunit j, mul_one, mul_one, real_inner_smul_left,
      real_inner_smul_right, mercedesBenzFrame_inner_ne hij] at h1
    linarith
  have hinner_eq : ⟪t • p, mercedesBenzFrame i⟫_ℝ = t * c i - (1 / 2 : ℝ) * (t * c j) := by
    rw [hy_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      mercedesBenzFrame_inner_self, mercedesBenzFrame_inner_ne hij.symm]
    ring
  rw [hinner_eq]
  nlinarith [sq_nonneg (t * c j - 1), sq_nonneg (t * c i)]

/-- The unit-ball PBE bias of `mercedesBenzFrame` is identically `-1 / 2`. -/
theorem pbeBallBias_mercedesBenzFrame (i : Fin 3) :
    pbeBallBias mercedesBenzFrame i = -1 / 2 := by
  rw [pbeBallBias_eq_ite isOmnidirectional_mercedesBenzFrame norm_mercedesBenzFrame i,
    pbeVertexBias_mercedesBenzFrame i, pbeSphereBias_mercedesBenzFrame i]
  norm_num

/-- `mercedesBenzFrame` is `(-1 / 2)`-rectifying on the unit closed ball. -/
theorem isAlphaRectifying_mercedesBenzFrame :
    IsAlphaRectifying mercedesBenzFrame (fun _ ↦ -1 / 2) (Metric.closedBall 0 1) := by
  have h := isOmnidirectional_mercedesBenzFrame.isAlphaRectifying_pbeBallBias norm_mercedesBenzFrame
  simpa only [funext pbeBallBias_mercedesBenzFrame] using h

/-- Optimality of `-1 / 2` for `mercedesBenzFrame`: no constant bias `c > -1 / 2` makes
`mercedesBenzFrame` `c`-rectifying on `Metric.closedBall 0 1`. -/
theorem not_isAlphaRectifying_mercedesBenzFrame_of_gt {c : ℝ} (hc : -1 / 2 < c) :
    ¬ IsAlphaRectifying mercedesBenzFrame (fun _ ↦ c) (Metric.closedBall 0 1) := by
  intro hrect
  have hx₀ : mercedesBenzFrame 0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_closedBall_zero_iff]; exact (norm_mercedesBenzFrame 0).le
  have hact : activeIndices mercedesBenzFrame (fun _ ↦ c) (mercedesBenzFrame 0) ⊆ {0} := by
    intro i hi; rw [mem_activeIndices] at hi; rw [Finset.mem_singleton]
    by_contra hi0; linarith [mercedesBenzFrame_inner_ne (Ne.symm hi0)]
  exact not_isFrame_subframe_of_card_lt (S := ({0} : Finset (Fin 3))) (by decide)
    (isFrame_subframe_mono hact (hrect _ hx₀))

/-- The ReLU-layer of `mercedesBenzFrame` with constant bias `-1 / 2` is injective on the unit
closed ball. -/
theorem injOn_reluLayer_mercedesBenzFrame :
    Set.InjOn (reluLayer mercedesBenzFrame (fun _ ↦ -1 / 2)) (Metric.closedBall 0 1) :=
  isAlphaRectifying_mercedesBenzFrame.injOn_reluLayer_closedBall

/-- Local reconstruction via facets on the unit closed ball for `mercedesBenzFrame` at its sharp
bias `-1 / 2`. -/
theorem exists_isFacet_facetLeftInverse_reluLayer_eq_mercedesBenzFrame
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall 0 1) :
    ∃ F : Set (EuclideanSpace ℝ (Fin 2)), Convex.IsFacet (framePolytope mercedesBenzFrame) F ∧
      facetLeftInverse mercedesBenzFrame (fun _ ↦ -1 / 2)
        (facetIndices mercedesBenzFrame F)
        (reluLayer mercedesBenzFrame (fun _ ↦ -1 / 2) x) = x := by
  have h :=
    isOmnidirectional_mercedesBenzFrame.exists_isFacet_facetLeftInverse_reluLayer_eq_pbeBallBias
      norm_mercedesBenzFrame hx
  simpa only [funext pbeBallBias_mercedesBenzFrame] using h

end MercedesBenz

/-! ### 2. Tetrahedron Frame in `ℝ³` -/

section Tetrahedron

/-- The 3D Tetrahedron frame with unit vertices `(1 / √3) • (±1, ±1, ±1)` of even
negative-sign parity. -/
@[nolint defsWithUnderscore]
def tetrahedronFrame : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![(1 / Real.sqrt 3) • WithLp.toLp 2 ![1, 1, 1],
    (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, -1, -1],
    (1 / Real.sqrt 3) • WithLp.toLp 2 ![-1, 1, -1],
    (1 / Real.sqrt 3) • WithLp.toLp 2 ![-1, -1, 1]]

/-- Definitional equation for `tetrahedronFrame`. -/
theorem tetrahedronFrame_def :
    tetrahedronFrame =
      ![(1 / Real.sqrt 3) • WithLp.toLp 2 ![1, 1, 1],
        (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, -1, -1],
        (1 / Real.sqrt 3) • WithLp.toLp 2 ![-1, 1, -1],
        (1 / Real.sqrt 3) • WithLp.toLp 2 ![-1, -1, 1]] := by rfl

private lemma tetrahedronFrame_inner (i j : Fin 4) :
    ⟪tetrahedronFrame i, tetrahedronFrame j⟫_ℝ = if i = j then 1 else -1 / 3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;>
    simp [tetrahedronFrame, dotProduct, Fin.sum_univ_three] <;>
    field_simp [hpos3.ne'] <;>
    nlinarith [hsq3]

private lemma tetrahedronFrame_inner_self (i : Fin 4) :
    ⟪tetrahedronFrame i, tetrahedronFrame i⟫_ℝ = 1 := by
  rw [tetrahedronFrame_inner, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma tetrahedronFrame_inner_ne {i j : Fin 4} (h : i ≠ j) :
    ⟪tetrahedronFrame i, tetrahedronFrame j⟫_ℝ = -1 / 3 := by
  rw [tetrahedronFrame_inner, ite_eq_right_iff.mpr fun heq ↦ absurd heq h]

/-- Every vector of `tetrahedronFrame` has unit Euclidean norm. -/
theorem norm_tetrahedronFrame (i : Fin 4) : ‖tetrahedronFrame i‖ = 1 := by
  have hsq : ‖tetrahedronFrame i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, tetrahedronFrame_inner_self]
  nlinarith [norm_nonneg (tetrahedronFrame i)]

/-- `tetrahedronFrame` is a finite frame of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isFrame_tetrahedronFrame : FiniteFrame.IsFrame ℝ tetrahedronFrame := by
  rw [FiniteFrame.isFrame_iff_span_range_eq_top, eq_top_iff]
  intro v _
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hv : v = ((Real.sqrt 3 / 2) * v 0) • (tetrahedronFrame 0 + tetrahedronFrame 1) +
      ((Real.sqrt 3 / 2) * v 1) • (tetrahedronFrame 0 + tetrahedronFrame 2) +
      ((Real.sqrt 3 / 2) * v 2) • (tetrahedronFrame 0 + tetrahedronFrame 3) := by
    ext j; fin_cases j <;> simp [tetrahedronFrame] <;> field_simp [hpos3.ne'] <;> ring
  rw [hv]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
      (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
      (Submodule.subset_span ⟨2, rfl⟩))))
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
      (Submodule.subset_span ⟨3, rfl⟩)))

private def tetrahedronSimplex : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  Affine.Simplex.ofLinearIndependentSubZero tetrahedronFrame (by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    rw [Fin.sum_univ_three] at hc
    have hinv : (Real.sqrt 3)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hcoord : ∀ j : Fin 3, (c 0 • (tetrahedronFrame 1 - tetrahedronFrame 0) +
        c 1 • (tetrahedronFrame 2 - tetrahedronFrame 0) +
        c 2 • (tetrahedronFrame 3 - tetrahedronFrame 0)) j = 0 := fun j ↦ by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q j) hc
    have h0 : (Real.sqrt 3)⁻¹ * (-(2 * (c 1 + c 2))) = 0 := by
      have h := hcoord 0; simp [tetrahedronFrame] at h; linarith
    have h1 : (Real.sqrt 3)⁻¹ * (-(2 * (c 0 + c 2))) = 0 := by
      have h := hcoord 1; simp [tetrahedronFrame] at h; linarith
    have h2 : (Real.sqrt 3)⁻¹ * (-(2 * (c 0 + c 1))) = 0 := by
      have h := hcoord 2; simp [tetrahedronFrame] at h; linarith
    have h0' : c 1 + c 2 = 0 := by linarith [(mul_eq_zero.mp h0).resolve_left hinv]
    have h1' : c 0 + c 2 = 0 := by linarith [(mul_eq_zero.mp h1).resolve_left hinv]
    have h2' : c 0 + c 1 = 0 := by linarith [(mul_eq_zero.mp h2).resolve_left hinv]
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    fin_cases i <;> assumption)

/-- `tetrahedronFrame` is omnidirectional (`0 ∈ interior (framePolytope tetrahedronFrame)`). -/
theorem isOmnidirectional_tetrahedronFrame : IsOmnidirectional tetrahedronFrame := by
  refine isOmnidirectional_of_simplex_pos_combo tetrahedronSimplex (w := fun _ ↦ (1 / 4 : ℝ))
    (fun _ ↦ by norm_num) (by rw [Fin.sum_univ_four]; norm_num) ?_
  ext j; rw [Fin.sum_univ_four]
  fin_cases j <;> simp [tetrahedronSimplex, tetrahedronFrame]

/-- Complete classification of the triangular facets of `framePolytope tetrahedronFrame`. -/
theorem facet_tetrahedronFrame_iff {F : Set (EuclideanSpace ℝ (Fin 3))} :
    Convex.IsFacet (framePolytope tetrahedronFrame) F ↔
      ∃ k : Fin 4, F = convexHull ℝ (tetrahedronFrame '' ({k}ᶜ : Set (Fin 4))) :=
  isFacet_closedSimplex_iff (by omega) tetrahedronSimplex

/-- The vertex-correlation PBE bias of `tetrahedronFrame` is identically `-1 / 3`. -/
theorem pbeVertexBias_tetrahedronFrame (i : Fin 4) :
    pbeVertexBias tetrahedronFrame i = -1 / 3 := by
  obtain ⟨F, hF, hiF, ℓ, hℓF, heq⟩ :=
    exists_eq_pbeVertexBias isOmnidirectional_tetrahedronFrame norm_tetrahedronFrame i
  refine le_antisymm ?_ ?_
  · obtain ⟨j, k, hji, hik, hjk⟩ : ∃ j k : Fin 4, j ≠ i ∧ i ≠ k ∧ j ≠ k := by
      fin_cases i
      · exact ⟨1, 2, by decide⟩
      · exact ⟨0, 2, by decide⟩
      · exact ⟨0, 1, by decide⟩
      · exact ⟨0, 1, by decide⟩
    let F₀ := convexHull ℝ (tetrahedronFrame '' ({k}ᶜ : Set (Fin 4)))
    have hF₀ := facet_tetrahedronFrame_iff.mpr ⟨k, rfl⟩
    calc pbeVertexBias tetrahedronFrame i
        ≤ ⟪tetrahedronFrame j, tetrahedronFrame i⟫_ℝ :=
          pbeVertexBias_le_inner_of_mem hF₀ (subset_convexHull ℝ _ ⟨i, hik, rfl⟩)
            (subset_convexHull ℝ _ ⟨j, hjk, rfl⟩)
      _ = -1 / 3 := tetrahedronFrame_inner_ne hji
  · rw [heq, tetrahedronFrame_inner]; split_ifs <;> norm_num

private lemma tetrahedron_facet_lower_bound {a b c : ℝ} (ha : 0 ≤ a)
    (hnorm : 3 * (a ^ 2 + b ^ 2 + c ^ 2) - 2 * a * b - 2 * a * c - 2 * b * c = 3) :
    -1 / Real.sqrt 3 ≤ a - (b + c) / 3 := by
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [show (-1 : ℝ) / Real.sqrt 3 = -(Real.sqrt 3 / 3) by field_simp [hpos3.ne']; linarith [hsq3]]
  suffices h : b + c - 3 * a ≤ Real.sqrt 3 by linarith
  rcases le_or_gt (b + c - 3 * a) 0 with hnp | hpos
  · exact hnp.trans hpos3.le
  · have hsq_le : (b + c - 3 * a) ^ 2 ≤ Real.sqrt 3 ^ 2 := by
      have hid : 3 * (a ^ 2 + b ^ 2 + c ^ 2) - 2 * a * b - 2 * a * c - 2 * b * c -
          (b + c - 3 * a) ^ 2 = 2 * (b - c) ^ 2 + 4 * a * (b + c - 3 * a) + 6 * a ^ 2 := by ring
      have hnn : 0 ≤ 2 * (b - c) ^ 2 + 4 * a * (b + c - 3 * a) + 6 * a ^ 2 := by
        nlinarith [sq_nonneg (b - c), sq_nonneg a]
      linarith
    exact (sq_le_sq₀ hpos.le hpos3.le).mp hsq_le

/-- The spherical PBE bias of `tetrahedronFrame` is identically `-1 / √3`. -/
theorem pbeSphereBias_tetrahedronFrame (i : Fin 4) :
    pbeSphereBias tetrahedronFrame i = -1 / Real.sqrt 3 := by
  have h_omni := isOmnidirectional_tetrahedronFrame
  have hunit := norm_tetrahedronFrame
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine le_antisymm ?_ ?_
  · obtain ⟨j₁, j₂, k, hik, hj₁k, hj₂k, hj₁j₂, hij₁, hij₂⟩ :
        ∃ j₁ j₂ k : Fin 4, i ≠ k ∧ j₁ ≠ k ∧ j₂ ≠ k ∧ j₁ ≠ j₂ ∧ i ≠ j₁ ∧ i ≠ j₂ := by
      fin_cases i
      · exact ⟨1, 2, 3, by decide⟩
      · exact ⟨2, 3, 0, by decide⟩
      · exact ⟨1, 3, 0, by decide⟩
      · exact ⟨1, 2, 0, by decide⟩
    let F₀ := convexHull ℝ (tetrahedronFrame '' ({k}ᶜ : Set (Fin 4)))
    have hF₀ := facet_tetrahedronFrame_iff.mpr ⟨k, rfl⟩
    let p₀ : EuclideanSpace ℝ (Fin 3) :=
      (1 / 2 : ℝ) • tetrahedronFrame j₁ + (1 / 2 : ℝ) • tetrahedronFrame j₂
    have hj₁F₀ : tetrahedronFrame j₁ ∈ F₀ := subset_convexHull ℝ _ ⟨j₁, hj₁k, rfl⟩
    have hj₂F₀ : tetrahedronFrame j₂ ∈ F₀ := subset_convexHull ℝ _ ⟨j₂, hj₂k, rfl⟩
    have hp₀F₀ : p₀ ∈ F₀ :=
      (convex_convexHull ℝ _) hj₁F₀ hj₂F₀ (by norm_num) (by norm_num) (by norm_num)
    let y₀ : EuclideanSpace ℝ (Fin 3) := Real.sqrt 3 • p₀
    have hy₀_norm : ‖y₀‖ = 1 := by
      have hsq : ‖y₀‖ ^ 2 = 1 := by
        rw [norm_smul, Real.norm_of_nonneg hpos3.le, mul_pow, hsq3]
        have hp_sq : ‖p₀‖ ^ 2 = 1 / 3 := by
          dsimp only [p₀]
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
            hunit j₁, hunit j₂, mul_one, real_inner_smul_left, real_inner_smul_right,
            tetrahedronFrame_inner_ne hj₁j₂]
          norm_num
        rw [hp_sq]; norm_num
      nlinarith [norm_nonneg y₀]
    have hy₀S : y₀ ∈ facetSpherePiece F₀ :=
      mem_facetSpherePiece.mpr ⟨⟨Real.sqrt 3, hpos3.le, p₀, hp₀F₀, rfl⟩, hy₀_norm⟩
    have hy₀_inner : ⟪y₀, tetrahedronFrame i⟫_ℝ = -1 / Real.sqrt 3 := by
      dsimp only [y₀, p₀]
      rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        tetrahedronFrame_inner_ne hij₁.symm, tetrahedronFrame_inner_ne hij₂.symm]
      field_simp [hpos3.ne']; linarith [hsq3]
    exact hy₀_inner ▸
      pbeSphereBias_le_inner_of_mem hF₀ (subset_convexHull ℝ _ ⟨i, hik, rfl⟩) hy₀S
  · obtain ⟨F, hF, hiF, y, hyS, heq⟩ := exists_eq_pbeSphereBias h_omni hunit i
    rw [heq]
    obtain ⟨k, rfl⟩ := facet_tetrahedronFrame_iff.mp hF
    have hik : i ≠ k := (mem_closedSimplex_face_compl_iff tetrahedronSimplex i k).mp hiF
    obtain ⟨⟨t, ht0, p, hpF, rfl⟩, hy_norm⟩ := mem_facetSpherePiece.mp hyS
    obtain ⟨c, hc0, hc_out, _, hcp⟩ := (mem_face_iff_convexCombo hF.isFace).mp hpF
    have hck : c k = 0 := hc_out k fun hk_in ↦
      ((mem_closedSimplex_face_compl_iff tetrahedronSimplex k k).mp (mem_facetIndices.mp hk_in)) rfl
    obtain ⟨j₁, j₂, hij₁, hij₂, hj₁j₂, hsum⟩ :=
      fin4_sum_compl (fun m ↦ c m • tetrahedronFrame m) hik (by rw [hck, zero_smul])
    let a : ℝ := t * c i; let b : ℝ := t * c j₁; let d : ℝ := t * c j₂
    have hy_eq : t • p = a • tetrahedronFrame i + b • tetrahedronFrame j₁ +
        d • tetrahedronFrame j₂ := by
      rw [← hcp, hsum, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have hnorm_eq : 3 * (a ^ 2 + b ^ 2 + d ^ 2) - 2 * a * b - 2 * a * d - 2 * b * d = 3 := by
      have h1 : ⟪t • p, t • p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy_norm, one_pow]
      rw [hy_eq] at h1
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        tetrahedronFrame_inner_self, tetrahedronFrame_inner_ne hij₁,
        tetrahedronFrame_inner_ne hij₁.symm, tetrahedronFrame_inner_ne hij₂,
        tetrahedronFrame_inner_ne hij₂.symm, tetrahedronFrame_inner_ne hj₁j₂,
        tetrahedronFrame_inner_ne hj₁j₂.symm] at h1
      linarith
    have hinner_eq : ⟪t • p, tetrahedronFrame i⟫_ℝ = a - (b + d) / 3 := by
      rw [hy_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, tetrahedronFrame_inner_self, tetrahedronFrame_inner_ne hij₁.symm,
        tetrahedronFrame_inner_ne hij₂.symm]
      ring
    rw [hinner_eq]
    exact tetrahedron_facet_lower_bound (mul_nonneg ht0 (hc0 i)) hnorm_eq

/-- The unit-ball PBE bias of `tetrahedronFrame` is identically `-1 / √3`. -/
theorem pbeBallBias_tetrahedronFrame (i : Fin 4) :
    pbeBallBias tetrahedronFrame i = -1 / Real.sqrt 3 := by
  rw [pbeBallBias_eq_ite isOmnidirectional_tetrahedronFrame norm_tetrahedronFrame i,
    pbeVertexBias_tetrahedronFrame i, pbeSphereBias_tetrahedronFrame i]
  norm_num

/-- `tetrahedronFrame` is `(-1 / √3)`-rectifying on the unit closed ball. -/
theorem isAlphaRectifying_tetrahedronFrame :
    IsAlphaRectifying tetrahedronFrame (fun _ ↦ -1 / Real.sqrt 3) (Metric.closedBall 0 1) := by
  have h := isOmnidirectional_tetrahedronFrame.isAlphaRectifying_pbeBallBias norm_tetrahedronFrame
  simpa only [funext pbeBallBias_tetrahedronFrame] using h

/-- Optimality of `-1 / √3` for `tetrahedronFrame`: no constant bias `c > -1 / √3` makes
`tetrahedronFrame` `c`-rectifying on `Metric.closedBall 0 1`. -/
theorem not_isAlphaRectifying_tetrahedronFrame_of_gt {c : ℝ} (hc : -1 / Real.sqrt 3 < c) :
    ¬ IsAlphaRectifying tetrahedronFrame (fun _ ↦ c) (Metric.closedBall 0 1) := by
  intro hrect
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -1]
  have hx₀ : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]; simp [x₀, Fin.sum_univ_three]
  have hact : activeIndices tetrahedronFrame (fun _ ↦ c) x₀ ⊆ {1, 2} := by
    intro i hi; rw [mem_activeIndices] at hi
    fin_cases i
    · change c ≤ ⟪x₀, tetrahedronFrame 0⟫_ℝ at hi
      have hdot : ⟪x₀, tetrahedronFrame 0⟫_ℝ = -1 / Real.sqrt 3 := by
        simp [x₀, tetrahedronFrame, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three]; ring
      linarith
    · simp
    · simp
    · change c ≤ ⟪x₀, tetrahedronFrame 3⟫_ℝ at hi
      have hdot : ⟪x₀, tetrahedronFrame 3⟫_ℝ = -1 / Real.sqrt 3 := by
        simp [x₀, tetrahedronFrame, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three]; ring
      linarith
  exact not_isFrame_subframe_of_card_lt (S := ({1, 2} : Finset (Fin 4))) (by decide)
    (isFrame_subframe_mono hact (hrect x₀ hx₀))

/-- The ReLU-layer of `tetrahedronFrame` with constant bias `-1 / √3` is injective on the unit
closed ball. -/
theorem injOn_reluLayer_tetrahedronFrame :
    Set.InjOn (reluLayer tetrahedronFrame (fun _ ↦ -1 / Real.sqrt 3)) (Metric.closedBall 0 1) :=
  isAlphaRectifying_tetrahedronFrame.injOn_reluLayer_closedBall

/-- Local reconstruction via facets on the unit closed ball for `tetrahedronFrame` at its sharp
bias `-1 / √3`. -/
theorem exists_isFacet_facetLeftInverse_reluLayer_eq_tetrahedronFrame
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.closedBall 0 1) :
    ∃ F : Set (EuclideanSpace ℝ (Fin 3)), Convex.IsFacet (framePolytope tetrahedronFrame) F ∧
      facetLeftInverse tetrahedronFrame (fun _ ↦ -1 / Real.sqrt 3)
        (facetIndices tetrahedronFrame F)
        (reluLayer tetrahedronFrame (fun _ ↦ -1 / Real.sqrt 3) x) = x := by
  have h :=
    isOmnidirectional_tetrahedronFrame.exists_isFacet_facetLeftInverse_reluLayer_eq_pbeBallBias
      norm_tetrahedronFrame hx
  simpa only [funext pbeBallBias_tetrahedronFrame] using h

end Tetrahedron

/-! ### 3. Non-Omnidirectional Non-Negatively Omnidirectional 3D Witness -/

section NonnegWitness

/-- A 3D unit-norm frame that is not omnidirectional (`0 ∉ framePolytope`) yet is non-negatively
omnidirectional (covering `ℝ³₊` with its outer facets). -/
@[nolint defsWithUnderscore]
def nonnegCone3DFrame : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
    WithLp.toLp 2 ![0, 0, 1], (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, 1, 1]]

/-- Definitional equation for `nonnegCone3DFrame`. -/
theorem nonnegCone3DFrame_def :
    nonnegCone3DFrame =
      ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
        WithLp.toLp 2 ![0, 0, 1], (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, 1, 1]] := by rfl

/-- Every vector of `nonnegCone3DFrame` has unit Euclidean norm. -/
theorem norm_nonnegCone3DFrame (i : Fin 4) : ‖nonnegCone3DFrame i‖ = 1 := by
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · rw [EuclideanSpace.norm_eq]; simp [nonnegCone3DFrame, Fin.sum_univ_three]
  · rw [EuclideanSpace.norm_eq]; simp [nonnegCone3DFrame, Fin.sum_univ_three]
  · rw [EuclideanSpace.norm_eq]; simp [nonnegCone3DFrame, Fin.sum_univ_three]
  · change ‖nonnegCone3DFrame 3‖ = 1
    have hsq : ‖nonnegCone3DFrame 3‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [nonnegCone3DFrame, Fin.sum_univ_three]
      field_simp [hpos3.ne']; nlinarith [hsq3]
    nlinarith [norm_nonneg (nonnegCone3DFrame 3)]

/-- `nonnegCone3DFrame` is a finite frame of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isFrame_nonnegCone3DFrame : FiniteFrame.IsFrame ℝ nonnegCone3DFrame := by
  rw [FiniteFrame.isFrame_iff_span_range_eq_top, eq_top_iff]
  intro v _
  rw [show v = v 0 • nonnegCone3DFrame 0 + v 1 • nonnegCone3DFrame 1 +
      v 2 • nonnegCone3DFrame 2 by ext j; fin_cases j <;> simp [nonnegCone3DFrame]]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

private lemma nonnegCone3DFrame_sum_pos {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ framePolytope nonnegCone3DFrame) : 1 ≤ p 0 + p 1 + p 2 := by
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1le : (1 : ℝ) ≤ 3 / Real.sqrt 3 := by
    rw [le_div_iff₀ hpos3]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), hpos3]
  let φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).toLinearMap +
      (EuclideanSpace.proj (1 : Fin 3)).toLinearMap +
      (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
  have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin 3) | 1 ≤ q 0 + q 1 + q 2} :=
    (convex_Ici (1 : ℝ)).linear_preimage φ
  refine convexHull_min ?_ hconv hp
  rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [nonnegCone3DFrame]
  rw [div_eq_mul_inv] at h1le; linarith

/-- `nonnegCone3DFrame` is not omnidirectional (`0 ∉ framePolytope nonnegCone3DFrame`). -/
theorem not_isOmnidirectional_nonnegCone3DFrame : ¬ IsOmnidirectional nonnegCone3DFrame := by
  intro h; have h0 := nonnegCone3DFrame_sum_pos h.zero_mem_framePolytope; norm_num at h0

private def nonnegCone3DSimplex : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  Affine.Simplex.ofLinearIndependentSubZero nonnegCone3DFrame (by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    rw [Fin.sum_univ_three] at hc
    have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hcoord : ∀ j : Fin 3, (c 0 • (nonnegCone3DFrame 1 - nonnegCone3DFrame 0) +
        c 1 • (nonnegCone3DFrame 2 - nonnegCone3DFrame 0) +
        c 2 • (nonnegCone3DFrame 3 - nonnegCone3DFrame 0)) j = 0 := fun j ↦ by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q j) hc
    have h0 : -c 0 - c 1 + c 2 * ((Real.sqrt 3)⁻¹ - 1) = 0 := by
      have h := hcoord 0; simp [nonnegCone3DFrame] at h; linarith
    have h1 : c 0 + c 2 * (Real.sqrt 3)⁻¹ = 0 := by
      have h := hcoord 1; simp [nonnegCone3DFrame] at h; linarith
    have h2 : c 1 + c 2 * (Real.sqrt 3)⁻¹ = 0 := by
      have h := hcoord 2; simp [nonnegCone3DFrame] at h; linarith
    have hne : 3 * (Real.sqrt 3)⁻¹ - 1 ≠ 0 := by
      have : (1 : ℝ) < 3 / Real.sqrt 3 := by
        rw [lt_div_iff₀ hpos3]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), hpos3]
      rw [div_eq_mul_inv] at this; linarith
    have hc2 : c 2 = 0 := (mul_eq_zero.mp (show (3 * (Real.sqrt 3)⁻¹ - 1) * c 2 = 0 by
      linarith)).resolve_left hne
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    fin_cases i <;> assumption)

/-- `nonnegCone3DFrame` is non-negatively omnidirectional. -/
theorem isNonnegOmnidirectional_nonnegCone3DFrame :
    IsNonnegOmnidirectional nonnegCone3DFrame := by
  refine ⟨fun x hx ↦ ?_, fun F hF h0F ↦ ?_⟩
  · let F₃ : Set (EuclideanSpace ℝ (Fin 3)) :=
      convexHull ℝ (nonnegCone3DFrame '' ({3}ᶜ : Set (Fin 4)))
    have hF₃_fac : Convex.IsFacet (framePolytope nonnegCone3DFrame) F₃ :=
      (isFacet_closedSimplex_iff (by omega) nonnegCone3DSimplex).mpr ⟨3, rfl⟩
    have hF₃_eq : F₃ = convexHull ℝ
        ({nonnegCone3DFrame 0, nonnegCone3DFrame 1, nonnegCone3DFrame 2} :
          Set (EuclideanSpace ℝ (Fin 3))) := by
      dsimp only [F₃]; congr 1; ext y
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
      refine ⟨fun ⟨i, hi, hiy⟩ ↦ ?_, ?_⟩
      · subst hiy; fin_cases i <;> simp at hi ⊢
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    have hF₃_pos : F₃ ∈ posFacetSet nonnegCone3DFrame :=
      mem_posFacetSet.mpr ⟨hF₃_fac, ⟨nonnegCone3DFrame 0,
        subset_convexHull ℝ _ ⟨0, by decide, rfl⟩,
        mem_nonnegOrthant.mpr fun j ↦ by fin_cases j <;> simp [nonnegCone3DFrame]⟩⟩
    refine Set.mem_biUnion hF₃_pos (hF₃_eq ▸ mem_facetCone_convexHull_three
      (mem_nonnegOrthant.mp hx 0) (mem_nonnegOrthant.mp hx 1) (mem_nonnegOrthant.mp hx 2) ?_)
    ext j; fin_cases j <;> simp [nonnegCone3DFrame]
  · have h0 := nonnegCone3DFrame_sum_pos (hF.1.isFace.subset h0F); norm_num at h0

private lemma nonneg_pbeBallBias_nonnegCone3DFrame {i : Fin 4}
    (hi : i ∈ posVertexIndices nonnegCone3DFrame) :
    0 ≤ pbeBallBias nonnegCone3DFrame i := by
  rw [pbeBallBias_def]; refine le_csInf ?_ ?_
  · obtain ⟨F, hF_pos, hiF⟩ := mem_posVertexIndices.mp hi
    exact ⟨0, F, hF_pos.1, mem_facetIndices.mp hiF, 0, zero_mem_facetBallPiece hF_pos.1.nonempty,
      by simp⟩
  · rintro _ ⟨F, hF, _, y, hy, rfl⟩
    obtain ⟨t, ht0, p, hpF, rfl⟩ := (mem_facetBallPiece.mp hy).1
    rw [real_inner_smul_left]; refine mul_nonneg ht0 ?_
    have hp_nn : ∀ j : Fin 3, 0 ≤ p j := fun j ↦ convexHull_min
      (by rintro _ ⟨k, rfl⟩; fin_cases k <;> fin_cases j <;> simp [nonnegCone3DFrame])
      ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj j).toLinearMap)
      (hF.isFace.subset hpF)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    fin_cases i <;> simp [nonnegCone3DFrame] <;>
      nlinarith [hp_nn 0, hp_nn 1, hp_nn 2, inv_pos.mpr hpos3]

/-- `nonnegCone3DFrame` is `0`-rectifying on `nonnegClosedBall (Fin 3) 1`. -/
theorem isAlphaRectifying_nonnegCone3DFrame :
    IsAlphaRectifying nonnegCone3DFrame 0 (nonnegClosedBall (Fin 3) 1) := by
  refine (isNonnegOmnidirectional_nonnegCone3DFrame.isAlphaRectifying_pbeNonnegBallBias 0).mono
    fun i ↦ ?_
  rw [pbeNonnegBallBias_apply]; split_ifs with hi
  · exact nonneg_pbeBallBias_nonnegCone3DFrame hi
  · simp

/-- The ReLU-layer of `nonnegCone3DFrame` with zero bias is injective on
`nonnegClosedBall (Fin 3) 1`. -/
theorem injOn_reluLayer_nonnegCone3DFrame :
    Set.InjOn (reluLayer nonnegCone3DFrame 0) (nonnegClosedBall (Fin 3) 1) :=
  isAlphaRectifying_nonnegCone3DFrame.injOn_reluLayer_nonnegClosedBall

/-- Local reconstruction via positive facets on `nonnegClosedBall (Fin 3) 1` for
`nonnegCone3DFrame` with zero bias. -/
theorem exists_mem_posFacetSet_facetLeftInverse_reluLayer_eq_nonnegCone3DFrame
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ nonnegClosedBall (Fin 3) 1) :
    ∃ F ∈ posFacetSet nonnegCone3DFrame,
      facetLeftInverse nonnegCone3DFrame 0 (facetIndices nonnegCone3DFrame F)
        (reluLayer nonnegCone3DFrame 0 x) = x :=
  isNonnegOmnidirectional_nonnegCone3DFrame.exists_mem_posFacetSet_facetLeftInverse_reluLayer_eq
    (fun _ hi ↦ nonneg_pbeBallBias_nonnegCone3DFrame hi) hx

end NonnegWitness

end

end Papers.arxiv_2307_09672
