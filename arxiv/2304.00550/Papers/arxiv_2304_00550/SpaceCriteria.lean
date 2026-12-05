module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil A. Ilyukhin,
   "The Fermat-Torricelli problem in normed spaces", arXiv:2304.00550 (v1),
   https://arxiv.org/abs/2304.00550. Original paper copyright (c) 2023 Daniil A. Ilyukhin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_00550.Faces

/-!
# Fermat--Torricelli Uniqueness Criteria in Three-Dimensional Normed Spaces

Characterization of non-uniqueness and uniqueness of the Fermat--Torricelli solution locus in
three-dimensional real normed spaces (`arXiv:2304.00550v1`).

## Main declarations

* `Papers.arxiv_2304_00550.isPointFace_or_isSegmentFace_or_isMaximalUnitSphereFace`:
  trichotomy of exposed unit-sphere faces in a three-dimensional real normed space into point
  faces, segment faces, and maximal faces.
* `Papers.arxiv_2304_00550.strictConvexSpace_iff_forall_isUnitSphereFace_isPointFace`,
  `Papers.arxiv_2304_00550.not_strictConvexSpace_iff_exists_isSegmentFace_or_isMaximal`:
  strict convexity in three dimensions in terms of unit-sphere face dimensions.
* `Papers.arxiv_2304_00550.finrank_span_union_eq_two_iff_span_le`,
  `Papers.arxiv_2304_00550.finrank_span_union_eq_two_iff_span_le_at`:
  two-dimensional span criterion for a pair consisting of a point face and a segment face.
* `Papers.arxiv_2304_00550.exists_line_le_span_threeDim_iff`,
  `Papers.arxiv_2304_00550.exists_tuple_not_subsingleton_fermatTorricelli_threeDim_odd_iff`,
  `Papers.arxiv_2304_00550.exists_finset_not_subsingleton_fermatTorricelli_threeDim_odd_iff`,
  `Papers.arxiv_2304_00550.exists_tuple_not_subsingleton_fermatTorricelli_threeDim_odd_iInf_iff`,
  `Papers.arxiv_2304_00550.exists_finset_not_subsingleton_fermatTorricelli_threeDim_odd_iInf_iff`,
  `Papers.arxiv_2304_00550.forall_tuple_subsingleton_fermatTorricelli_threeDim_even_iff`,
  `Papers.arxiv_2304_00550.forall_finset_subsingleton_fermatTorricelli_threeDim_even_iff`:
  three-dimensional Fermat--Torricelli uniqueness and non-uniqueness criteria for odd and even
  point counts.

## Source correspondence

Source paper: `main.tex` (`arXiv:2304.00550v1`).

* `\label{thm:criterianx3}` (Section 3.3):
  `Papers.arxiv_2304_00550.exists_tuple_not_subsingleton_fermatTorricelli_threeDim_odd_iff`,
  `Papers.arxiv_2304_00550.exists_finset_not_subsingleton_fermatTorricelli_threeDim_odd_iff`,
  `Papers.arxiv_2304_00550.exists_tuple_not_subsingleton_fermatTorricelli_threeDim_odd_iInf_iff`,
  `Papers.arxiv_2304_00550.exists_finset_not_subsingleton_fermatTorricelli_threeDim_odd_iInf_iff`,
  `Papers.arxiv_2304_00550.forall_tuple_subsingleton_fermatTorricelli_threeDim_even_iff`,
  `Papers.arxiv_2304_00550.forall_finset_subsingleton_fermatTorricelli_threeDim_even_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_00550

open NormedSpace

/-! ### 1. Unit-Sphere Face Classification in Three Dimensions -/

section ThreeDimFaces

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- No point face of the unit sphere is a segment face. -/
theorem IsPointFace.not_isSegmentFace {F : Set X} (hpt : IsPointFace F) : ¬ IsSegmentFace F := by
  intro hseg
  have h1 : Module.finrank ℝ (Submodule.span ℝ F) = 1 := (isPointFace_iff.mp hpt).2
  have h2 : Module.finrank ℝ (Submodule.span ℝ F) = 2 := (isSegmentFace_iff.mp hseg).2
  omega

/-- A real normed space is strictly convex if and only if every unit-sphere face is a point face. -/
theorem strictConvexSpace_iff_forall_isUnitSphereFace_isPointFace :
    StrictConvexSpace ℝ X ↔ ∀ F, IsUnitSphereFace X F → IsPointFace F := by
  rw [strictConvexSpace_iff_forall_isUnitSphereFace_subsingleton]
  refine ⟨fun hall F hF ↦ ?_, fun hall F hF ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hF.nonempty
    exact isPointFace_iff_exists_singleton.mpr
      ⟨hF, u, hF.subset_sphere hu, (hall F hF).eq_singleton_of_mem hu⟩
  · obtain ⟨-, u, -, rfl⟩ := isPointFace_iff_exists_singleton.mp (hall F hF)
    exact Set.subsingleton_singleton

variable [FiniteDimensional ℝ X]

/-- In a three-dimensional real normed space, the linear span of any subset has dimension at
most three. -/
theorem finrank_span_le_three (hdim : Module.finrank ℝ X = 3) (F : Set X) :
    Module.finrank ℝ (Submodule.span ℝ F) ≤ 3 :=
  (Submodule.finrank_le (Submodule.span ℝ F)).trans_eq hdim

/-- In a three-dimensional real normed space, every unit-sphere face is a point face, a segment
face, or a maximal face. -/
theorem isPointFace_or_isSegmentFace_or_isMaximalUnitSphereFace
    (hdim : Module.finrank ℝ X = 3) {F : Set X} (hF : IsUnitSphereFace X F) :
    IsPointFace F ∨ IsSegmentFace F ∨ IsMaximalUnitSphereFace F := by
  have hlo : 1 ≤ Module.finrank ℝ (Submodule.span ℝ F) := hF.one_le_finrank_span
  have hhi : Module.finrank ℝ (Submodule.span ℝ F) ≤ 3 := finrank_span_le_three hdim F
  have hcases : Module.finrank ℝ (Submodule.span ℝ F) = 1 ∨
      Module.finrank ℝ (Submodule.span ℝ F) = 2 ∨
      Module.finrank ℝ (Submodule.span ℝ F) = 3 := by omega
  rcases hcases with hd | hd | hd
  · exact Or.inl (isPointFace_iff.mpr ⟨hF, hd⟩)
  · exact Or.inr (Or.inl (isSegmentFace_iff.mpr ⟨hF, hd⟩))
  · exact Or.inr (Or.inr (isMaximalUnitSphereFace_iff_finrank_eq.mpr ⟨hF, hd.trans hdim.symm⟩))

/-- In a three-dimensional real normed space, no point face is a maximal unit-sphere face. -/
theorem IsPointFace.not_isMaximalUnitSphereFace (hdim : Module.finrank ℝ X = 3)
    {F : Set X} (hpt : IsPointFace F) : ¬ IsMaximalUnitSphereFace F := by
  intro hmax
  have h1 : Module.finrank ℝ (Submodule.span ℝ F) = 1 := (isPointFace_iff.mp hpt).2
  have h3 : Module.finrank ℝ (Submodule.span ℝ F) = 3 :=
    (isMaximalUnitSphereFace_iff_finrank_eq.mp hmax).2.trans hdim
  omega

/-- In a three-dimensional real normed space, no segment face is a maximal unit-sphere face. -/
theorem IsSegmentFace.not_isMaximalUnitSphereFace (hdim : Module.finrank ℝ X = 3)
    {F : Set X} (hseg : IsSegmentFace F) : ¬ IsMaximalUnitSphereFace F := by
  intro hmax
  have h2 : Module.finrank ℝ (Submodule.span ℝ F) = 2 := (isSegmentFace_iff.mp hseg).2
  have h3 : Module.finrank ℝ (Submodule.span ℝ F) = 3 :=
    (isMaximalUnitSphereFace_iff_finrank_eq.mp hmax).2.trans hdim
  omega

/-- A three-dimensional real normed space fails to be strictly convex if and only if its unit
sphere admits a segment face or a maximal face. -/
theorem not_strictConvexSpace_iff_exists_isSegmentFace_or_isMaximal
    (hdim : Module.finrank ℝ X = 3) :
    ¬ StrictConvexSpace ℝ X ↔ ∃ F : Set X, IsSegmentFace F ∨ IsMaximalUnitSphereFace F := by
  rw [strictConvexSpace_iff_forall_isUnitSphereFace_isPointFace]
  push Not
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hF, hnpt⟩
    rcases isPointFace_or_isSegmentFace_or_isMaximalUnitSphereFace hdim hF with hpt | hseg | hmax
    · exact absurd hpt hnpt
    · exact ⟨F, Or.inl hseg⟩
    · exact ⟨F, Or.inr hmax⟩
  · rintro ⟨F, hseg | hmax⟩
    · exact ⟨F, (isSegmentFace_iff.mp hseg).1, fun hpt ↦ hpt.not_isSegmentFace hseg⟩
    · exact ⟨F, (isMaximalUnitSphereFace_iff.mp hmax).1,
        fun hpt ↦ hpt.not_isMaximalUnitSphereFace hdim hmax⟩

end ThreeDimFaces

/-! ### 2. Two-Dimensional Span Characterization and Line Containment -/

section SpanCharacterization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- For a point face `F₁` and a segment face `F₂`, the linear span of `F₁ ∪ F₂` has dimension two
if and only if the linear span of `F₁` is contained in that of `F₂`. -/
theorem finrank_span_union_eq_two_iff_span_le {F₁ F₂ : Set X}
    (h₁ : IsPointFace F₁) (h₂ : IsSegmentFace F₂) :
    Module.finrank ℝ (Submodule.span ℝ (F₁ ∪ F₂)) = 2 ↔
      Submodule.span ℝ F₁ ≤ Submodule.span ℝ F₂ := by
  have hf₁ : Module.finrank ℝ (Submodule.span ℝ F₁) = 1 := (isPointFace_iff.mp h₁).2
  have hf₂ : Module.finrank ℝ (Submodule.span ℝ F₂) = 2 := (isSegmentFace_iff.mp h₂).2
  have hgrass :
      Module.finrank ℝ (Submodule.span ℝ (F₁ ∪ F₂)) +
        Module.finrank ℝ ↥(Submodule.span ℝ F₁ ⊓ Submodule.span ℝ F₂) = 3 := by
    rw [Submodule.span_union]
    have hsum :=
      Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ F₁) (Submodule.span ℝ F₂)
    omega
  constructor
  · intro hunion
    have hinf_one : Module.finrank ℝ ↥(Submodule.span ℝ F₁ ⊓ Submodule.span ℝ F₂) = 1 := by omega
    have hinf_eq : Submodule.span ℝ F₁ ⊓ Submodule.span ℝ F₂ = Submodule.span ℝ F₁ :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (hinf_one.trans hf₁.symm)
    exact inf_eq_left.mp hinf_eq
  · intro hle
    have hinf_eq : Submodule.span ℝ F₁ ⊓ Submodule.span ℝ F₂ = Submodule.span ℝ F₁ :=
      inf_eq_left.mpr hle
    have hinf_one : Module.finrank ℝ ↥(Submodule.span ℝ F₁ ⊓ Submodule.span ℝ F₂) = 1 := by
      rw [hinf_eq, hf₁]
    omega

/-- Indexed form of `finrank_span_union_eq_two_iff_span_le` for a point face `F i` and a segment
face `F j` in a family `F : ι → Set X`. -/
theorem finrank_span_union_eq_two_iff_span_le_at {ι : Type*} {F : ι → Set X} {i j : ι}
    (hi : IsPointFace (F i)) (hj : IsSegmentFace (F j)) :
    Module.finrank ℝ (Submodule.span ℝ (F i ∪ F j)) = 2 ↔
      Submodule.span ℝ (F i) ≤ Submodule.span ℝ (F j) :=
  finrank_span_union_eq_two_iff_span_le hi hj

/-- A submodule `M` of a finite-dimensional real vector space contains a one-dimensional subspace
if and only if `1 ≤ Module.finrank ℝ M`. -/
theorem one_le_finrank_iff_exists_line_le (M : Submodule ℝ X) :
    1 ≤ Module.finrank ℝ M ↔ ∃ L : Submodule ℝ X, Module.finrank ℝ L = 1 ∧ L ≤ M := by
  constructor
  · intro hpos
    have hnt : Nontrivial M := Module.finrank_pos_iff.mp (Nat.succ_le_iff.mp hpos)
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    have hv_ne : (v : X) ≠ 0 := fun h0 ↦ hv (Subtype.ext h0)
    exact ⟨ℝ ∙ (v : X), finrank_span_singleton hv_ne,
      (Submodule.span_singleton_le_iff_mem (v : X) M).mpr v.2⟩
  · rintro ⟨L, hL, hLM⟩
    exact hL.symm.trans_le (Submodule.finrank_mono hLM)

/-- For any family of sets `F : ι → Set X` and predicate `P : ι → Prop`, the intersection of the
linear spans of `F i` over all `i` satisfying `P i` has dimension at least one if and only if
some one-dimensional subspace lies in `Submodule.span ℝ (F i)` for all such `i`. -/
theorem one_le_finrank_iInf_span_iff_exists_line_le {ι : Type*} (F : ι → Set X) (P : ι → Prop) :
    1 ≤ Module.finrank ℝ ↥(⨅ (i : ι) (_ : P i), Submodule.span ℝ (F i)) ↔
      ∃ L : Submodule ℝ X, Module.finrank ℝ L = 1 ∧ ∀ i, P i → L ≤ Submodule.span ℝ (F i) := by
  rw [one_le_finrank_iff_exists_line_le]
  simp only [le_iInf₂_iff]

end SpanCharacterization

/-! ### 3. Three-Dimensional Fermat--Torricelli Uniqueness Criteria -/

section ThreeDimCriteria

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- In a three-dimensional real normed space, the linear spans of a consistent face family share
a one-dimensional subspace if and only if:
1. the linear spans of its point faces contain a common one-dimensional subspace,
2. every pair of a point face and a segment face has two-dimensional linear span, and
3. the linear spans of its segment faces contain a common one-dimensional subspace. -/
theorem exists_line_le_span_threeDim_iff (hdim : Module.finrank ℝ X = 3)
    {ι : Type*} [Fintype ι] {F : ι → Set X} (hF : IsConsistentFaceFamily F) :
    (∃ L : Submodule ℝ X, Module.finrank ℝ L = 1 ∧ ∀ i, L ≤ Submodule.span ℝ (F i)) ↔
      (∃ L : Submodule ℝ X, Module.finrank ℝ L = 1 ∧
        ∀ i, IsPointFace (F i) → L ≤ Submodule.span ℝ (F i)) ∧
      (∀ i j, IsPointFace (F i) → IsSegmentFace (F j) →
        Module.finrank ℝ (Submodule.span ℝ (F i ∪ F j)) = 2) ∧
      (∃ L : Submodule ℝ X, Module.finrank ℝ L = 1 ∧
        ∀ j, IsSegmentFace (F j) → L ≤ Submodule.span ℝ (F j)) := by
  have hfaces : ∀ i, IsUnitSphereFace X (F i) := (isConsistentFaceFamily_iff.mp hF).1
  constructor
  · rintro ⟨L, hL, hsub⟩
    refine ⟨⟨L, hL, fun i _ ↦ hsub i⟩, fun i j hi hj ↦ ?_, ⟨L, hL, fun j _ ↦ hsub j⟩⟩
    have hL_eq : L = Submodule.span ℝ (F i) :=
      Submodule.eq_of_le_of_finrank_eq (hsub i) (hL.trans (isPointFace_iff.mp hi).2.symm)
    exact (finrank_span_union_eq_two_iff_span_le hi hj).mpr (hL_eq ▸ hsub j)
  · rintro ⟨⟨L₁, hL₁, hpts⟩, hpair, ⟨L₂, hL₂, hsegs⟩⟩
    by_cases hex : ∃ i₀ : ι, IsPointFace (F i₀)
    · obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨Submodule.span ℝ (F i₀), (isPointFace_iff.mp hi₀).2, fun k ↦ ?_⟩
      rcases isPointFace_or_isSegmentFace_or_isMaximalUnitSphereFace hdim (hfaces k) with
        hk | hk | hk
      · have hL₁_eq : L₁ = Submodule.span ℝ (F i₀) :=
          Submodule.eq_of_le_of_finrank_eq (hpts i₀ hi₀)
            (hL₁.trans (isPointFace_iff.mp hi₀).2.symm)
        exact hL₁_eq ▸ hpts k hk
      · exact (finrank_span_union_eq_two_iff_span_le hi₀ hk).mp (hpair i₀ k hi₀ hk)
      · rw [(isMaximalUnitSphereFace_iff.mp hk).2]
        exact le_top
    · refine ⟨L₂, hL₂, fun k ↦ ?_⟩
      rcases isPointFace_or_isSegmentFace_or_isMaximalUnitSphereFace hdim (hfaces k) with
        hk | hk | hk
      · exact absurd ⟨k, hk⟩ hex
      · exact hsegs k hk
      · rw [(isMaximalUnitSphereFace_iff.mp hk).2]
        exact le_top

/-- In a three-dimensional real normed space, for any odd integer `n ≥ 3`, there exists an
`n`-tuple `p : Fin n → X` with non-unique Fermat--Torricelli solution if and only if there exists
a consistent `n`-face family `F` satisfying the three-dimensional line-intersection and
span-dimension conditions. -/
theorem exists_tuple_not_subsingleton_fermatTorricelli_threeDim_odd_iff
    (hdim : Module.finrank ℝ X = 3) {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (∃ p : Fin n → X, ¬ (fermatTorricelliSet p).Subsingleton) ↔
      ∃ F : Fin n → Set X, IsConsistentFaceFamily F ∧
        (∃ L : Submodule ℝ X, Module.finrank ℝ L = 1 ∧
          ∀ i, IsPointFace (F i) → L ≤ Submodule.span ℝ (F i)) ∧
        (∀ i j, IsPointFace (F i) → IsSegmentFace (F j) →
          Module.finrank ℝ (Submodule.span ℝ (F i ∪ F j)) = 2) ∧
        (∃ L : Submodule ℝ X, Module.finrank ℝ L = 1 ∧
          ∀ j, IsSegmentFace (F j) → L ≤ Submodule.span ℝ (F j)) := by
  rw [exists_tuple_not_subsingleton_fermatTorricelli_odd_iff hn hodd]
  exact exists_congr fun F ↦ and_congr_right fun hF ↦ exists_line_le_span_threeDim_iff hdim hF

/-- `Finset` form of the three-dimensional Fermat--Torricelli non-uniqueness criterion for odd
point counts `n ≥ 3`. -/
theorem exists_finset_not_subsingleton_fermatTorricelli_threeDim_odd_iff
    (hdim : Module.finrank ℝ X = 3) {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (∃ A : Finset X, A.card = n ∧ ¬ (fermatTorricelliFinset A).Subsingleton) ↔
      ∃ F : Fin n → Set X, IsConsistentFaceFamily F ∧
        (∃ L : Submodule ℝ X, Module.finrank ℝ L = 1 ∧
          ∀ i, IsPointFace (F i) → L ≤ Submodule.span ℝ (F i)) ∧
        (∀ i j, IsPointFace (F i) → IsSegmentFace (F j) →
          Module.finrank ℝ (Submodule.span ℝ (F i ∪ F j)) = 2) ∧
        (∃ L : Submodule ℝ X, Module.finrank ℝ L = 1 ∧
          ∀ j, IsSegmentFace (F j) → L ≤ Submodule.span ℝ (F j)) := by
  rw [exists_finset_not_subsingleton_fermatTorricelli_odd_iff hn hodd]
  exact exists_congr fun F ↦ and_congr_right fun hF ↦ exists_line_le_span_threeDim_iff hdim hF

/-- Intersection-dimension form of the three-dimensional Fermat--Torricelli non-uniqueness
criterion for odd `n ≥ 3`, stating that the intersections of the linear spans of point faces and
of segment faces each have dimension at least one. -/
theorem exists_tuple_not_subsingleton_fermatTorricelli_threeDim_odd_iInf_iff
    (hdim : Module.finrank ℝ X = 3) {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (∃ p : Fin n → X, ¬ (fermatTorricelliSet p).Subsingleton) ↔
      ∃ F : Fin n → Set X, IsConsistentFaceFamily F ∧
        1 ≤ Module.finrank ℝ ↥(⨅ (i : Fin n) (_ : IsPointFace (F i)), Submodule.span ℝ (F i)) ∧
        (∀ i j, IsPointFace (F i) → IsSegmentFace (F j) →
          Module.finrank ℝ (Submodule.span ℝ (F i ∪ F j)) = 2) ∧
        1 ≤ Module.finrank ℝ
          ↥(⨅ (j : Fin n) (_ : IsSegmentFace (F j)), Submodule.span ℝ (F j)) := by
  rw [exists_tuple_not_subsingleton_fermatTorricelli_threeDim_odd_iff hdim hn hodd]
  refine exists_congr fun F ↦ and_congr_right fun _ ↦ ?_
  rw [one_le_finrank_iInf_span_iff_exists_line_le F (fun i ↦ IsPointFace (F i)),
    one_le_finrank_iInf_span_iff_exists_line_le F (fun j ↦ IsSegmentFace (F j))]

/-- `Finset` form of the intersection-dimension three-dimensional Fermat--Torricelli
non-uniqueness criterion for odd `n ≥ 3`. -/
theorem exists_finset_not_subsingleton_fermatTorricelli_threeDim_odd_iInf_iff
    (hdim : Module.finrank ℝ X = 3) {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (∃ A : Finset X, A.card = n ∧ ¬ (fermatTorricelliFinset A).Subsingleton) ↔
      ∃ F : Fin n → Set X, IsConsistentFaceFamily F ∧
        1 ≤ Module.finrank ℝ ↥(⨅ (i : Fin n) (_ : IsPointFace (F i)), Submodule.span ℝ (F i)) ∧
        (∀ i j, IsPointFace (F i) → IsSegmentFace (F j) →
          Module.finrank ℝ (Submodule.span ℝ (F i ∪ F j)) = 2) ∧
        1 ≤ Module.finrank ℝ
          ↥(⨅ (j : Fin n) (_ : IsSegmentFace (F j)), Submodule.span ℝ (F j)) := by
  rw [exists_finset_not_subsingleton_fermatTorricelli_threeDim_odd_iff hdim hn hodd]
  refine exists_congr fun F ↦ and_congr_right fun _ ↦ ?_
  rw [one_le_finrank_iInf_span_iff_exists_line_le F (fun i ↦ IsPointFace (F i)),
    one_le_finrank_iInf_span_iff_exists_line_le F (fun j ↦ IsSegmentFace (F j))]

/-- In a three-dimensional real normed space, for any even integer `n ≥ 4`, every non-collinear
`n`-tuple has at most one Fermat--Torricelli point if and only if the space is strictly convex. -/
theorem forall_tuple_subsingleton_fermatTorricelli_threeDim_even_iff
    (hdim : Module.finrank ℝ X = 3) {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (∀ p : Fin n → X, ¬ Collinear ℝ (Set.range p) → (fermatTorricelliSet p).Subsingleton) ↔
      StrictConvexSpace ℝ X := by
  refine ⟨fun hall ↦ ?_, fun _ p hp ↦ subsingleton_fermatTorricelliSet_of_not_collinear hp⟩
  by_contra hnot
  obtain ⟨F, hF_cases⟩ :=
    (not_strictConvexSpace_iff_exists_isSegmentFace_or_isMaximal hdim).mp hnot
  have hF : IsUnitSphereFace X F := hF_cases.elim
    (fun hseg ↦ (isSegmentFace_iff.mp hseg).1) (fun hmax ↦ (isMaximalUnitSphereFace_iff.mp hmax).1)
  have hF_not_sub : ¬ F.Subsingleton := by
    intro hsub
    obtain ⟨u, hu⟩ := hF.nonempty
    have hpt : IsPointFace F :=
      isPointFace_iff_exists_singleton.mpr
        ⟨hF, u, hF.subset_sphere hu, hsub.eq_singleton_of_mem hu⟩
    exact hF_cases.elim (fun hseg ↦ hpt.not_isSegmentFace hseg)
      (fun hmax ↦ hpt.not_isMaximalUnitSphereFace hdim hmax)
  have hnot_all : ¬ ∀ G, IsUnitSphereFace X G → G.Subsingleton := fun h ↦ hF_not_sub (h F hF)
  exact hnot_all (strictConvexSpace_iff_forall_isUnitSphereFace_subsingleton.mp
    ((forall_tuple_subsingleton_fermatTorricelli_even_iff hn heven).mp hall))

/-- `Finset` form of the three-dimensional Fermat--Torricelli uniqueness criterion for even
point counts `n ≥ 4`. -/
theorem forall_finset_subsingleton_fermatTorricelli_threeDim_even_iff
    (hdim : Module.finrank ℝ X = 3) {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (∀ A : Finset X, A.card = n → ¬ Collinear ℝ (A : Set X) →
      (fermatTorricelliFinset A).Subsingleton) ↔ StrictConvexSpace ℝ X := by
  rw [← forall_tuple_subsingleton_fermatTorricelli_threeDim_even_iff hdim hn heven]
  exact (forall_finset_subsingleton_fermatTorricelli_even_iff hn heven).trans
    (forall_tuple_subsingleton_fermatTorricelli_even_iff hn heven).symm

end ThreeDimCriteria

end Papers.arxiv_2304_00550
