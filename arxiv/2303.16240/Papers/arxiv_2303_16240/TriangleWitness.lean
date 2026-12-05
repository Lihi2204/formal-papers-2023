module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shira Zerbib, "Bounds on piercing and
   line-piercing numbers in families of convex sets in the plane", arXiv:2303.16240,
   https://arxiv.org/abs/2303.16240, DOI: https://doi.org/10.1016/j.disc.2023.113787. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_16240/README.md.
-/

public import PaperLib.Geometry.Convex.Piercing.LinePiercing
public import Mathlib.Analysis.Convex.Body

/-!
# Planar Six-Segment Intended-Domain Piercing Witness

This module constructs an explicit six-segment compact convex family in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` (both as a raw set family `Finset (Set (EuclideanSpace ℝ (Fin 2)))`
and as a family of convex bodies `Finset (ConvexBody (EuclideanSpace ℝ (Fin 2)))`) witnessing
joint satisfiability of all hypotheses of the planar pairwise-intersection piercing bound from
Shira Zerbib's paper *Bounds on piercing and line-piercing numbers in families of convex sets in
the plane* (`arXiv:2303.16240`) in the nontrivial regime `2 ≤ r` (`p = 2`, `r = 6`), proved under
standard Lean axioms.

## Main declarations

- **Pairwise intersections of the standard right-triangle edge family**:
  `Papers.arxiv_2303_16240.pairwiseIntersections_planarTriangleEdges`.
- **Six-segment planar witness family (`p = 2`, `r = 6`)**:
  `Papers.arxiv_2303_16240.twoDisjointTrianglesFamily`,
  `Papers.arxiv_2303_16240.twoDisjointTrianglesFamily_def`,
  `Papers.arxiv_2303_16240.mem_twoDisjointTrianglesFamily_iff`,
  `Papers.arxiv_2303_16240.twoDisjointTrianglesFamily_joint_spec`.
- **`ConvexBody` lifting of the six-segment planar witness**:
  `Papers.arxiv_2303_16240.twoDisjointTrianglesConvexBodies`,
  `Papers.arxiv_2303_16240.twoDisjointTrianglesConvexBodies_def`,
  `Papers.arxiv_2303_16240.map_coe_twoDisjointTrianglesConvexBodies`,
  `Papers.arxiv_2303_16240.mem_twoDisjointTrianglesConvexBodies_iff`,
  `Papers.arxiv_2303_16240.twoDisjointTrianglesConvexBodies_joint_spec`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2303.16240`,
lines 200–206): provides a genuine planar compact convex witness in `EuclideanSpace ℝ (Fin 2)`
with no isolated sets, `(2 + 1, 2)` property (`p = 2`), six nonempty pairwise intersections
satisfying the `(6 + 1, 2)` property (`r = 6 ≥ 2`), and exact point-piercing number `4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16240

open SetFamily

/-! ### 1. Disjoint-union and bijection lemmas for piercing and pairwise intersections -/

section DisjointUnionHelpers

private lemma hasNoIsolatedSets_union {α : Type*} [DecidableEq (Set α)]
    {ℱ₁ ℱ₂ : Finset (Set α)}
    (h₁ : HasNoIsolatedSets ℱ₁) (h₂ : HasNoIsolatedSets ℱ₂) :
    HasNoIsolatedSets (ℱ₁ ∪ ℱ₂) := by
  rw [hasNoIsolatedSets_iff]
  intro S hS
  rcases Finset.mem_union.mp hS with hS₁ | hS₂
  · obtain ⟨S', hS', hne, hinter⟩ := hasNoIsolatedSets_iff.mp h₁ S hS₁
    exact ⟨S', Finset.mem_union_left ℱ₂ hS', hne, hinter⟩
  · obtain ⟨S', hS', hne, hinter⟩ := hasNoIsolatedSets_iff.mp h₂ S hS₂
    exact ⟨S', Finset.mem_union_right ℱ₁ hS', hne, hinter⟩

private lemma hasNoIsolatedSets_mapFamily_equiv {α β : Type*} (e : α ≃ β)
    {ℱ : Finset (Set α)} (h : HasNoIsolatedSets ℱ) :
    HasNoIsolatedSets (mapFamily e ℱ) := by
  rw [hasNoIsolatedSets_iff]
  intro T hT
  obtain ⟨S, hS, rfl⟩ := mem_mapFamily_iff.mp hT
  obtain ⟨S', hS', hne, ⟨x, hxS, hxS'⟩⟩ := hasNoIsolatedSets_iff.mp h S hS
  refine ⟨e '' S', mem_mapFamily_iff.mpr ⟨S', hS', rfl⟩,
    (Set.image_injective.mpr e.injective).ne hne,
    ⟨e x, Set.mem_image_of_mem e hxS, Set.mem_image_of_mem e hxS'⟩⟩

private lemma matchingNumber_union_le {α : Type*} [DecidableEq (Set α)]
    (ℱ₁ ℱ₂ : Finset (Set α)) :
    matchingNumber (ℱ₁ ∪ ℱ₂) ≤ matchingNumber ℱ₁ + matchingNumber ℱ₂ := by
  rw [matchingNumber_le_iff]
  intro ℳ hℳ hdisj
  let ℳ₁ : Finset (Set α) := ℳ.filter (· ∈ ℱ₁)
  let ℳ₂ : Finset (Set α) := ℳ.filter (· ∉ ℱ₁)
  have hℳ₂_sub : ℳ₂ ⊆ ℱ₂ := by
    intro S hS
    obtain ⟨hSℳ, hSnot₁⟩ := Finset.mem_filter.mp hS
    exact (Finset.mem_union.mp (hℳ hSℳ)).resolve_left hSnot₁
  have h₁ : ℳ₁.card ≤ matchingNumber ℱ₁ :=
    card_le_matchingNumber_of_pairwiseDisjoint
      (fun _ hS ↦ (Finset.mem_filter.mp hS).2)
      (hdisj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ ℳ)))
  have h₂ : ℳ₂.card ≤ matchingNumber ℱ₂ :=
    card_le_matchingNumber_of_pairwiseDisjoint hℳ₂_sub
      (hdisj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ ℳ)))
  have hcard : ℳ₁.card + ℳ₂.card = ℳ.card := Finset.card_filter_add_card_filter_not _
  omega

private lemma piercingNumber_union_eq_add_of_disjoint {α : Type*} [DecidableEq (Set α)]
    {ℱ₁ ℱ₂ : Finset (Set α)}
    (hemp₁ : ∅ ∉ ℱ₁) (hemp₂ : ∅ ∉ ℱ₂)
    (hdisj : ∀ A ∈ ℱ₁, ∀ B ∈ ℱ₂, Disjoint A B) :
    piercingNumber (ℱ₁ ∪ ℱ₂) = piercingNumber ℱ₁ + piercingNumber ℱ₂ := by
  classical
  apply le_antisymm
  · obtain ⟨C₁, -, hC₁_card, hC₁_hit⟩ :=
      isPiercedByPoints_iff.mp (isPiercedByPoints_natPiercingNumber hemp₁)
    obtain ⟨C₂, -, hC₂_card, hC₂_hit⟩ :=
      isPiercedByPoints_iff.mp (isPiercedByPoints_natPiercingNumber hemp₂)
    rw [← coe_natPiercingNumber hemp₁, ← coe_natPiercingNumber hemp₂]
    change piercingNumber (ℱ₁ ∪ ℱ₂) ≤
      ((natPiercingNumber ℱ₁ + natPiercingNumber ℱ₂ : ℕ) : ℕ∞)
    rw [piercingNumber_le_natCast_iff]
    refine ⟨C₁ ∪ C₂, (Finset.card_union_le C₁ C₂).trans (by omega), fun F hF ↦ ?_⟩
    rcases Finset.mem_union.mp hF with hF₁ | hF₂
    · obtain ⟨x, hxF, hxC₁⟩ := hC₁_hit F hF₁
      exact ⟨x, hxF, Finset.mem_coe.mpr (Finset.mem_union_left C₂ (Finset.mem_coe.mp hxC₁))⟩
    · obtain ⟨x, hxF, hxC₂⟩ := hC₂_hit F hF₂
      exact ⟨x, hxF, Finset.mem_coe.mpr (Finset.mem_union_right C₁ (Finset.mem_coe.mp hxC₂))⟩
  · have hemp_u : ∅ ∉ ℱ₁ ∪ ℱ₂ := fun h0 ↦
      (Finset.mem_union.mp h0).elim hemp₁ hemp₂
    obtain ⟨C, -, hC_card, hC_hit⟩ :=
      isPiercedByPoints_iff.mp (isPiercedByPoints_natPiercingNumber hemp_u)
    let C₁ : Finset α := C.filter fun x ↦ ∃ A ∈ ℱ₁, x ∈ A
    let C₂ : Finset α := C.filter fun x ↦ ∃ B ∈ ℱ₂, x ∈ B
    have hdisj_C : Disjoint C₁ C₂ := by
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      obtain ⟨-, A, hA, hxA⟩ := Finset.mem_filter.mp hx₁
      obtain ⟨-, B, hB, hxB⟩ := Finset.mem_filter.mp hx₂
      exact Set.disjoint_left.mp (hdisj A hA B hB) hxA hxB
    have hhit₁ : ∀ A ∈ ℱ₁, (A ∩ (C₁ : Set α)).Nonempty := by
      intro A hA
      obtain ⟨x, hxA, hxC⟩ := hC_hit A (Finset.mem_union_left ℱ₂ hA)
      exact ⟨x, hxA, Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxC, A, hA, hxA⟩)⟩
    have hhit₂ : ∀ B ∈ ℱ₂, (B ∩ (C₂ : Set α)).Nonempty := by
      intro B hB
      obtain ⟨x, hxB, hxC⟩ := hC_hit B (Finset.mem_union_right ℱ₁ hB)
      exact ⟨x, hxB, Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxC, B, hB, hxB⟩)⟩
    have hle₁ : piercingNumber ℱ₁ ≤ (C₁.card : ℕ∞) :=
      piercingNumber_le_natCast_iff.mpr ⟨C₁, le_rfl, hhit₁⟩
    have hle₂ : piercingNumber ℱ₂ ≤ (C₂.card : ℕ∞) :=
      piercingNumber_le_natCast_iff.mpr ⟨C₂, le_rfl, hhit₂⟩
    have hcard_le : C₁.card + C₂.card ≤ natPiercingNumber (ℱ₁ ∪ ℱ₂) := by
      have hsub_C : C₁ ∪ C₂ ⊆ C :=
        Finset.union_subset (Finset.filter_subset _ C) (Finset.filter_subset _ C)
      have h1 := Finset.card_le_card hsub_C
      rw [Finset.card_union_of_disjoint hdisj_C, hC_card] at h1
      exact h1
    calc
      piercingNumber ℱ₁ + piercingNumber ℱ₂ ≤ (C₁.card : ℕ∞) + (C₂.card : ℕ∞) :=
        add_le_add hle₁ hle₂
      _ = ((C₁.card + C₂.card : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
      _ ≤ (natPiercingNumber (ℱ₁ ∪ ℱ₂) : ℕ∞) := Nat.cast_le.mpr hcard_le
      _ = piercingNumber (ℱ₁ ∪ ℱ₂) := coe_natPiercingNumber hemp_u

private lemma pairwiseIntersections_union_of_disjoint {α : Type*} [DecidableEq (Set α)]
    {ℱ₁ ℱ₂ : Finset (Set α)}
    (hdisj : ∀ A ∈ ℱ₁, ∀ B ∈ ℱ₂, Disjoint A B) :
    pairwiseIntersections (ℱ₁ ∪ ℱ₂) =
      pairwiseIntersections ℱ₁ ∪ pairwiseIntersections ℱ₂ ∧
      Disjoint (pairwiseIntersections ℱ₁) (pairwiseIntersections ℱ₂) := by
  refine ⟨?_, ?_⟩
  · ext T
    rw [mem_pairwiseIntersections_iff, Finset.mem_union,
      mem_pairwiseIntersections_iff, mem_pairwiseIntersections_iff]
    constructor
    · rintro ⟨S, hS, S', hS', hne, hinter, rfl⟩
      rcases Finset.mem_union.mp hS with hS₁ | hS₂ <;>
        rcases Finset.mem_union.mp hS' with hS'₁ | hS'₂
      · exact Or.inl ⟨S, hS₁, S', hS'₁, hne, hinter, rfl⟩
      · exact False.elim (Set.not_disjoint_iff_nonempty_inter.mpr hinter (hdisj S hS₁ S' hS'₂))
      · exact False.elim (Set.not_disjoint_iff_nonempty_inter.mpr
          (Set.inter_comm S S' ▸ hinter) (hdisj S' hS'₁ S hS₂))
      · exact Or.inr ⟨S, hS₂, S', hS'₂, hne, hinter, rfl⟩
    · rintro (⟨S, hS, S', hS', hne, hinter, rfl⟩ | ⟨S, hS, S', hS', hne, hinter, rfl⟩)
      · exact ⟨S, Finset.mem_union_left ℱ₂ hS, S', Finset.mem_union_left ℱ₂ hS',
          hne, hinter, rfl⟩
      · exact ⟨S, Finset.mem_union_right ℱ₁ hS, S', Finset.mem_union_right ℱ₁ hS',
          hne, hinter, rfl⟩
  · refine Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ ?_
    obtain ⟨A, hA, A', -, -, hneT, rfl⟩ := mem_pairwiseIntersections_iff.mp hT₁
    obtain ⟨B, hB, B', -, -, -, hEq⟩ := mem_pairwiseIntersections_iff.mp hT₂
    obtain ⟨x, hxAA'⟩ := hneT
    have hxBB' : x ∈ B ∩ B' := hEq ▸ hxAA'
    exact Set.disjoint_left.mp (hdisj A hA B hB) hxAA'.1 hxBB'.1

private lemma pairwiseIntersections_mapFamily_equiv {α β : Type*} (e : α ≃ β)
    (ℱ : Finset (Set α)) :
    pairwiseIntersections (mapFamily e ℱ) = mapFamily e (pairwiseIntersections ℱ) := by
  ext U
  rw [mem_pairwiseIntersections_iff, mem_mapFamily_iff]
  constructor
  · rintro ⟨T₁, hT₁, T₂, hT₂, hneT, hinterT, rfl⟩
    obtain ⟨S₁, hS₁, rfl⟩ := mem_mapFamily_iff.mp hT₁
    obtain ⟨S₂, hS₂, rfl⟩ := mem_mapFamily_iff.mp hT₂
    have hneS : S₁ ≠ S₂ := fun hEq ↦ hneT (congrArg (Set.image e) hEq)
    have himg : e '' (S₁ ∩ S₂) = (e '' S₁) ∩ (e '' S₂) := Set.image_inter e.injective
    have hinterS : (S₁ ∩ S₂).Nonempty := by
      obtain ⟨y, hy⟩ := hinterT
      rcases (himg ▸ hy) with ⟨x, hx, rfl⟩
      exact ⟨x, hx⟩
    exact ⟨S₁ ∩ S₂,
      mem_pairwiseIntersections_iff.mpr ⟨S₁, hS₁, S₂, hS₂, hneS, hinterS, rfl⟩, himg⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨S₁, hS₁, S₂, hS₂, hneS, hinterS, rfl⟩ := mem_pairwiseIntersections_iff.mp hT
    have himg : e '' (S₁ ∩ S₂) = (e '' S₁) ∩ (e '' S₂) := Set.image_inter e.injective
    exact ⟨e '' S₁, mem_mapFamily_iff.mpr ⟨S₁, hS₁, rfl⟩,
      e '' S₂, mem_mapFamily_iff.mpr ⟨S₂, hS₂, rfl⟩,
      (Set.image_injective.mpr e.injective).ne hneS,
      himg ▸ hinterS.image e, himg⟩

end DisjointUnionHelpers

/-! ### 2. Six-segment planar triangle witness (`twoDisjointTrianglesFamily`) -/

section PlanarTriangleWitness

/-- Exact computation of `pairwiseIntersections planarTriangleEdges`: the nonempty pairwise
intersections of the three edges of the standard right triangle are the three vertex singletons
`planarTriangleVertices`, of cardinality `3`. -/
theorem pairwiseIntersections_planarTriangleEdges :
    pairwiseIntersections planarTriangleEdges = planarTriangleVertices ∧
      (pairwiseIntersections planarTriangleEdges).card = 3 := by
  classical
  let E01 : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ 0 planarBasisZero
  let E02 : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ 0 planarBasisOne
  let E12 : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ planarBasisZero planarBasisOne
  have hedges_eq : planarTriangleEdges = {E01, E02, E12} := planarTriangleEdges_def
  have hverts_eq : planarTriangleVertices = {{0}, {planarBasisZero}, {planarBasisOne}} :=
    planarTriangleVertices_def
  have hv₀₁ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ planarBasisZero := fun h ↦ by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have hv₀₂ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ planarBasisOne := fun h ↦ by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
  have hv₁₂ : planarBasisZero ≠ planarBasisOne := fun h ↦ by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have hinter_01_02 : E01 ∩ E02 = {0} := by
    refine Set.Subset.antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_)
      (by rintro _ rfl; exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
    change x ∈ segment ℝ 0 planarBasisZero at hx1
    change x ∈ segment ℝ 0 planarBasisOne at hx2
    rw [segment_eq_image] at hx1 hx2
    obtain ⟨t₁, -, rfl⟩ := hx1; obtain ⟨t₂, -, ht₂⟩ := hx2
    have hc0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ht₂
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, planarBasisZero_zero,
      planarBasisOne_zero, smul_eq_mul, mul_zero, zero_add, mul_one] at hc0
    ext k; fin_cases k <;> simp [hc0.symm]
  have hinter_01_12 : E01 ∩ E12 = {planarBasisZero} := by
    refine Set.Subset.antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_)
      (by rintro _ rfl; exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
    change x ∈ segment ℝ 0 planarBasisZero at hx1
    change x ∈ segment ℝ planarBasisZero planarBasisOne at hx2
    rw [segment_eq_image] at hx1 hx2
    obtain ⟨t₁, -, rfl⟩ := hx1; obtain ⟨t₂, -, ht₂⟩ := hx2
    have hc0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ht₂
    have hc1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ht₂
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, planarBasisZero_zero,
      planarBasisZero_one, planarBasisOne_zero, planarBasisOne_one, smul_eq_mul, mul_zero,
      add_zero, zero_add, mul_one] at hc0 hc1
    have ht₁1 : t₁ = 1 := by linarith
    ext k; fin_cases k <;> simp [ht₁1]
  have hinter_02_12 : E02 ∩ E12 = {planarBasisOne} := by
    refine Set.Subset.antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_)
      (by rintro _ rfl; exact ⟨right_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩)
    change x ∈ segment ℝ 0 planarBasisOne at hx1
    change x ∈ segment ℝ planarBasisZero planarBasisOne at hx2
    rw [segment_eq_image] at hx1 hx2
    obtain ⟨t₁, -, rfl⟩ := hx1; obtain ⟨t₂, -, ht₂⟩ := hx2
    have hc0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ht₂
    have hc1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ht₂
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, planarBasisZero_zero,
      planarBasisZero_one, planarBasisOne_zero, planarBasisOne_one, smul_eq_mul, mul_zero,
      add_zero, zero_add, mul_one] at hc0 hc1
    have ht₁1 : t₁ = 1 := by linarith
    ext k; fin_cases k <;> simp [ht₁1]
  have hE01_ne_E02 : E01 ≠ E02 := fun h ↦ hv₀₁ (Set.mem_singleton_iff.mp
    (hinter_01_02 ▸ ⟨right_mem_segment ℝ 0 planarBasisZero, h ▸ right_mem_segment ℝ 0 _⟩)).symm
  have hE01_ne_E12 : E01 ≠ E12 := fun h ↦ hv₀₁ <| Set.mem_singleton_iff.mp <|
    hinter_01_12 ▸ ⟨left_mem_segment ℝ 0 planarBasisZero, h ▸ left_mem_segment ℝ 0 _⟩
  have hE02_ne_E12 : E02 ≠ E12 := fun h ↦ hv₀₂ <| Set.mem_singleton_iff.mp <|
    hinter_02_12 ▸ ⟨left_mem_segment ℝ 0 planarBasisOne, h ▸ left_mem_segment ℝ 0 _⟩
  have hEq_pair : pairwiseIntersections planarTriangleEdges = planarTriangleVertices := by
    rw [hedges_eq, hverts_eq]; ext T; rw [mem_pairwiseIntersections_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨S, hS, S', hS', hne, -, rfl⟩
      rcases hS with rfl | rfl | rfl <;> rcases hS' with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inl hinter_01_02
      · exact Or.inr (Or.inl hinter_01_12)
      · exact Or.inl (Set.inter_comm E02 E01 ▸ hinter_01_02)
      · exact (hne rfl).elim
      · exact Or.inr (Or.inr hinter_02_12)
      · exact Or.inr (Or.inl (Set.inter_comm E12 E01 ▸ hinter_01_12))
      · exact Or.inr (Or.inr (Set.inter_comm E12 E02 ▸ hinter_02_12))
      · exact (hne rfl).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨E01, Or.inl rfl, E02, Or.inr (Or.inl rfl), hE01_ne_E02,
          hinter_01_02 ▸ Set.singleton_nonempty 0, hinter_01_02.symm⟩
      · exact ⟨E01, Or.inl rfl, E12, Or.inr (Or.inr rfl), hE01_ne_E12,
          hinter_01_12 ▸ Set.singleton_nonempty _, hinter_01_12.symm⟩
      · exact ⟨E02, Or.inr (Or.inl rfl), E12, Or.inr (Or.inr rfl), hE02_ne_E12,
          hinter_02_12 ▸ Set.singleton_nonempty _, hinter_02_12.symm⟩
  refine ⟨hEq_pair, ?_⟩
  rw [hEq_pair, hverts_eq]
  have hnot0 : ({(0 : EuclideanSpace ℝ (Fin 2))} : Set _) ∉
      ({{planarBasisZero}, {planarBasisOne}} : Finset _) := by
    simp [Set.singleton_eq_singleton_iff, hv₀₁, hv₀₂]
  have hnot1 : ({planarBasisZero} : Set _) ∉ ({{planarBasisOne}} : Finset _) := by
    simp [Set.singleton_eq_singleton_iff, hv₁₂]
  rw [Finset.card_insert_of_notMem hnot0, Finset.card_insert_of_notMem hnot1,
    Finset.card_singleton]

/-- Six-segment planar family consisting of `planarTriangleEdges` together with its translate by
`(10, 0)` in `EuclideanSpace ℝ (Fin 2)`, serving as an intended-domain witness in the `2 ≤ r`
regime (`p = 2`, `r = 6`). -/
noncomputable def twoDisjointTrianglesFamily : Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact planarTriangleEdges ∪
    mapFamily (fun z ↦ z + WithLp.toLp 2 ![10, 0]) planarTriangleEdges

/-- Definitional formula for `twoDisjointTrianglesFamily`. -/
theorem twoDisjointTrianglesFamily_def
    [DecidableEq (Set (EuclideanSpace ℝ (Fin 2)))] :
    twoDisjointTrianglesFamily =
      planarTriangleEdges ∪
        mapFamily (fun z ↦ z + WithLp.toLp 2 ![10, 0]) planarTriangleEdges := by
  ext S
  simp [twoDisjointTrianglesFamily]

/-- Membership characterization for `twoDisjointTrianglesFamily`. -/
@[simp, grind =]
theorem mem_twoDisjointTrianglesFamily_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    S ∈ twoDisjointTrianglesFamily ↔
      S ∈ planarTriangleEdges ∨
        ∃ T ∈ planarTriangleEdges, (fun z ↦ z + WithLp.toLp 2 ![10, 0]) '' T = S := by
  classical
  simp [twoDisjointTrianglesFamily]

private lemma fst_mem_Icc_of_mem_planarTriangleEdges {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ∈ planarTriangleEdges) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S) :
    x 0 ∈ Set.Icc (0 : ℝ) 1 := by
  rcases mem_planarTriangleEdges_iff.mp hS with rfl | rfl | rfl
  · rw [segment_eq_image] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    simp only [PiLp.zero_apply, planarBasisZero_zero, smul_eq_mul, mul_zero, zero_add, mul_one]
    exact ⟨ht0, ht1⟩
  · rw [segment_eq_image] at hx
    obtain ⟨t, -, rfl⟩ := hx
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    simp only [PiLp.zero_apply, planarBasisOne_zero, smul_eq_mul, mul_zero, add_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [segment_eq_image] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    simp only [planarBasisZero_zero, planarBasisOne_zero, smul_eq_mul, mul_one, mul_zero,
      add_zero]
    exact ⟨by linarith, by linarith⟩

/-- **Joint intended-domain non-vacuity witness for planar piercing via pairwise intersections
(`p = 2`, `r = 6 ≥ 2`)**: the `6`-segment planar family `twoDisjointTrianglesFamily` consists of
compact convex sets with no isolated sets, satisfies `HasPQProperty (2 + 1) 2`, has `6`-element
pairwise-intersection family satisfying `HasPQProperty (6 + 1) 2`, and achieves exact
point-piercing number `4` (`≤ ((6 / 2)^2 + 6 / 2) * 2 = 24`). -/
theorem twoDisjointTrianglesFamily_joint_spec :
    twoDisjointTrianglesFamily.card = 6 ∧
      (∀ S ∈ twoDisjointTrianglesFamily, IsCompact S ∧ Convex ℝ S) ∧
      HasNoIsolatedSets twoDisjointTrianglesFamily ∧
      HasPQProperty (2 + 1) 2 twoDisjointTrianglesFamily ∧
      (pairwiseIntersections twoDisjointTrianglesFamily).card = 6 ∧
      HasPQProperty (6 + 1) 2 (pairwiseIntersections twoDisjointTrianglesFamily) ∧
      piercingNumber twoDisjointTrianglesFamily = 4 := by
  classical
  obtain ⟨hT_cc, hT_iso, hT_pq, -, hT_pierce⟩ := piercingNumber_planarTriangleEdges
  obtain ⟨_, hT_pair_card⟩ := pairwiseIntersections_planarTriangleEdges
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
  let e : EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2) := Equiv.addRight w
  let 𝒯₁ : Finset (Set (EuclideanSpace ℝ (Fin 2))) := planarTriangleEdges
  let 𝒯₂ : Finset (Set (EuclideanSpace ℝ (Fin 2))) := mapFamily e 𝒯₁
  have hfam_eq : twoDisjointTrianglesFamily = 𝒯₁ ∪ 𝒯₂ := twoDisjointTrianglesFamily_def
  have hcross_disj : ∀ A ∈ 𝒯₁, ∀ B ∈ 𝒯₂, Disjoint A B := by
    intro A hA B hB
    obtain ⟨A', hA', rfl⟩ := mem_mapFamily_iff.mp hB
    refine Set.disjoint_left.mpr fun x hxA ⟨z, hzA', hzx⟩ ↦ ?_
    have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := fst_mem_Icc_of_mem_planarTriangleEdges hA hxA
    have hz0 : z 0 ∈ Set.Icc (0 : ℝ) 1 := fst_mem_Icc_of_mem_planarTriangleEdges hA' hzA'
    have hwx : (z + w) 0 = x 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hzx
    have hw0 : w 0 = 10 := by simp [w]
    rw [PiLp.add_apply, hw0] at hwx
    linarith [hx0.2, hz0.1]
  have hdisj_fin : Disjoint 𝒯₁ 𝒯₂ := by
    refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ ?_
    obtain ⟨x, hx⟩ := hT_iso.nonempty_of_mem hS₁
    exact Set.disjoint_left.mp (hcross_disj S hS₁ S hS₂) hx hx
  have h𝒯₁_card : 𝒯₁.card = 3 := by
    have hle : 𝒯₁.card ≤ 3 := by
      rw [show 𝒯₁ = _ from planarTriangleEdges_def]
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    have hoff : 3 ≤ 𝒯₁.card * 𝒯₁.card - 𝒯₁.card := by
      rw [← Finset.offDiag_card, ← hT_pair_card, pairwiseIntersections_def]
      exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
    interval_cases 𝒯₁.card <;> omega
  have h𝒯₂_card : 𝒯₂.card = 3 := by
    have hinj : Function.Injective (Set.image e) := Set.image_injective.mpr e.injective
    have heq_img : 𝒯₂ = 𝒯₁.image (Set.image e) := by ext U; simp [𝒯₂]
    rw [heq_img, Finset.card_image_of_injective _ hinj, h𝒯₁_card]
  have hcard6 : twoDisjointTrianglesFamily.card = 6 := by
    rw [hfam_eq, Finset.card_union_of_disjoint hdisj_fin, h𝒯₁_card, h𝒯₂_card]
  have hcc : ∀ S ∈ twoDisjointTrianglesFamily, IsCompact S ∧ Convex ℝ S := by
    intro S hS
    rcases mem_twoDisjointTrianglesFamily_iff.mp hS with hS₁ | ⟨T, hT, rfl⟩
    · exact hT_cc S hS₁
    · obtain ⟨hTc, hTconv⟩ := hT_cc T hT
      refine ⟨hTc.image (continuous_id.add continuous_const), ?_⟩
      simpa [add_comm] using hTconv.translate w
  have hiso : HasNoIsolatedSets twoDisjointTrianglesFamily := by
    rw [hfam_eq]
    exact hasNoIsolatedSets_union hT_iso (hasNoIsolatedSets_mapFamily_equiv e hT_iso)
  have hpq3 : HasPQProperty (2 + 1) 2 twoDisjointTrianglesFamily := by
    rw [hfam_eq, hasPQProperty_succ_two_iff_matchingNumber_le]
    have hν₁ : matchingNumber 𝒯₁ ≤ 1 := hasPQProperty_succ_two_iff_matchingNumber_le.mp hT_pq
    have hν₂ : matchingNumber 𝒯₂ ≤ 1 := by
      rw [matchingNumber_mapFamily_equiv e 𝒯₁]
      exact hν₁
    exact (matchingNumber_union_le 𝒯₁ 𝒯₂).trans (by omega)
  obtain ⟨hpair_union, hpair_disj⟩ := pairwiseIntersections_union_of_disjoint hcross_disj
  have hpair_card6 : (pairwiseIntersections twoDisjointTrianglesFamily).card = 6 := by
    rw [hfam_eq, hpair_union, Finset.card_union_of_disjoint hpair_disj, hT_pair_card,
      pairwiseIntersections_mapFamily_equiv e 𝒯₁]
    have hinj : Function.Injective (Set.image e) := Set.image_injective.mpr e.injective
    have heq_img : mapFamily e (pairwiseIntersections 𝒯₁) =
        (pairwiseIntersections 𝒯₁).image (Set.image e) := by ext U; simp
    rw [heq_img, Finset.card_image_of_injective _ hinj, hT_pair_card]
  have hpair_pq7 : HasPQProperty (6 + 1) 2 (pairwiseIntersections twoDisjointTrianglesFamily) :=
    hasPQProperty_of_card_lt (by omega)
  have hpierce4 : piercingNumber twoDisjointTrianglesFamily = 4 := by
    rw [hfam_eq, piercingNumber_union_eq_add_of_disjoint hT_iso.empty_notMem
      (hasNoIsolatedSets_mapFamily_equiv e hT_iso).empty_notMem hcross_disj,
      piercingNumber_mapFamily_equiv e 𝒯₁, hT_pierce]
    rfl
  exact ⟨hcard6, hcc, hiso, hpq3, hpair_card6, hpair_pq7, hpierce4⟩

/-- Lifting of `twoDisjointTrianglesFamily` to a six-element finite family of planar convex bodies
`Finset (ConvexBody (EuclideanSpace ℝ (Fin 2)))`. -/
noncomputable def twoDisjointTrianglesConvexBodies :
    Finset (ConvexBody (EuclideanSpace ℝ (Fin 2))) :=
  twoDisjointTrianglesFamily.attach.map
    ⟨fun S ↦ ⟨S.1, (twoDisjointTrianglesFamily_joint_spec.2.1 S.1 S.2).2,
        (twoDisjointTrianglesFamily_joint_spec.2.1 S.1 S.2).1,
        twoDisjointTrianglesFamily_joint_spec.2.2.1.nonempty_of_mem S.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg SetLike.coe h)⟩

/-- Definitional formula for `twoDisjointTrianglesConvexBodies`. -/
theorem twoDisjointTrianglesConvexBodies_def :
    twoDisjointTrianglesConvexBodies =
      twoDisjointTrianglesFamily.attach.map
        ⟨fun S ↦ ⟨S.1, (twoDisjointTrianglesFamily_joint_spec.2.1 S.1 S.2).2,
            (twoDisjointTrianglesFamily_joint_spec.2.1 S.1 S.2).1,
            twoDisjointTrianglesFamily_joint_spec.2.2.1.nonempty_of_mem S.2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg SetLike.coe h)⟩ := by
  rfl

/-- Mapping `twoDisjointTrianglesConvexBodies` to underlying sets via `SetLike.coe` recovers
`twoDisjointTrianglesFamily`. -/
@[simp, grind =]
theorem map_coe_twoDisjointTrianglesConvexBodies :
    twoDisjointTrianglesConvexBodies.map ⟨SetLike.coe, SetLike.coe_injective⟩ =
      twoDisjointTrianglesFamily := by
  ext S
  simp only [twoDisjointTrianglesConvexBodies, Finset.map_map, Finset.mem_map, Finset.mem_attach,
    Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, true_and, Subtype.exists]
  exact ⟨fun ⟨T, hT, hEq⟩ ↦ hEq ▸ hT, fun hS ↦ ⟨S, hS, rfl⟩⟩

/-- Membership characterization for `twoDisjointTrianglesConvexBodies`. -/
@[simp, grind =]
theorem mem_twoDisjointTrianglesConvexBodies_iff
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))} :
    K ∈ twoDisjointTrianglesConvexBodies ↔
      (K : Set (EuclideanSpace ℝ (Fin 2))) ∈ twoDisjointTrianglesFamily := by
  constructor
  · intro hK
    rw [← map_coe_twoDisjointTrianglesConvexBodies]
    exact Finset.mem_map_of_mem ⟨SetLike.coe, SetLike.coe_injective⟩ hK
  · intro hK
    rw [← map_coe_twoDisjointTrianglesConvexBodies] at hK
    obtain ⟨K', hK', hEq⟩ := Finset.mem_map.mp hK
    dsimp only [Function.Embedding.coeFn_mk] at hEq
    exact SetLike.coe_injective hEq ▸ hK'

/-- Joint intended-domain witness specification stated directly on
`twoDisjointTrianglesConvexBodies : Finset (ConvexBody (EuclideanSpace ℝ (Fin 2)))`. -/
theorem twoDisjointTrianglesConvexBodies_joint_spec :
    twoDisjointTrianglesConvexBodies.card = 6 ∧
      twoDisjointTrianglesConvexBodies.map ⟨SetLike.coe, SetLike.coe_injective⟩ =
        twoDisjointTrianglesFamily ∧
      HasNoIsolatedSets
        (twoDisjointTrianglesConvexBodies.map ⟨SetLike.coe, SetLike.coe_injective⟩) ∧
      HasPQProperty (2 + 1) 2
        (twoDisjointTrianglesConvexBodies.map ⟨SetLike.coe, SetLike.coe_injective⟩) ∧
      (pairwiseIntersections
        (twoDisjointTrianglesConvexBodies.map ⟨SetLike.coe, SetLike.coe_injective⟩)).card = 6 ∧
      HasPQProperty (6 + 1) 2
        (pairwiseIntersections
          (twoDisjointTrianglesConvexBodies.map ⟨SetLike.coe, SetLike.coe_injective⟩)) ∧
      piercingNumber
        (twoDisjointTrianglesConvexBodies.map ⟨SetLike.coe, SetLike.coe_injective⟩) = 4 := by
  obtain ⟨hcard, -, hiso, hpq3, hpair_card, hpair_pq7, hpierce⟩ :=
    twoDisjointTrianglesFamily_joint_spec
  have hbody_card : twoDisjointTrianglesConvexBodies.card = 6 := by
    rw [← Finset.card_map ⟨SetLike.coe, SetLike.coe_injective⟩,
      map_coe_twoDisjointTrianglesConvexBodies, hcard]
  rw [map_coe_twoDisjointTrianglesConvexBodies]
  exact ⟨hbody_card, rfl, hiso, hpq3, hpair_card, hpair_pq7, hpierce⟩

end PlanarTriangleWitness

end Papers.arxiv_2303_16240
