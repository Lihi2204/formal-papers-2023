module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiden A Bruen, "The Extension of the
   Desargues Theorem, the Converse, Symmetry and Enumeration", arXiv:2302.03243v1,
   https://arxiv.org/abs/2302.03243v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03243.ArcSections
public import Papers.arxiv_2302_03243.SimplexBasics
public import PaperLib.LinearAlgebra.Projectivization.Collineation.Lattice
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.LinearAlgebra.Projectivization.Subspace

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Arc-Section Perspective Simplexes and the Extended Desargues Theorem

Formalization of Sections 6–8 of Aiden A. Bruen, *"The Extension of the Desargues Theorem, the
Converse, Symmetry and Enumeration"* (`arXiv:2302.03243v1`), unified on the shared simplex,
perspectivity, and hyperplane-section foundations of `SimplexBasics`, `ArcCoords`, and
`ArcSections` under standard Lean axioms.

## Main declarations

* `arcSectionSimplexLeft`, `arcSectionSimplexRight`, `arcSectionVertex`: the two `n`-simplexes and
  perspectivity center induced on a hyperplane section `H` of an `(n + 3)`-arc `Γ`.
* `arcSectionSimplexLeft_isSimplex`, `arcSectionSimplexRight_isSimplex`,
  `arcSectionSimplexLeft_augmented_isCoordSystem`,
  `arcSectionSimplexRight_augmented_isCoordSystem`, `arcSectionSimplexes_perspective`,
  `arcSectionSimplexes_disjoint_points`, `arcSectionSimplexes_disjoint_faces`,
  `arcSectionSimplexes_pullback_inPerspective`: coordinate-system augmentation, point/face
  disjointness, vertex perspectivity, and intrinsic `ℙ F H.submodule` pullback (`2 ≤ n`).
* `noCommonFace_iff_notMem_face`, `disjoint_and_notMem_range_of_notMem_simplexFace`,
  `exists_arc_section_of_perspective`, `not_exists_arc_section_of_mem_range`,
  `not_exists_disjoint_triangles_inPerspective_card_two`: face-avoidance characterization, lift of
  disjoint perspective `n`-simplexes (`V₀ ∉ range A ∪ range B`) to an `(n + 3)`-arc section in
  `ℙ F (V × F)`, converse impossibility when `V₀ ∈ range A ∪ range B`, and nonexistence over
  fields of order `2` at `n = 2`.
* `perspectiveFromHyperplane_of_perspectiveFromPoint`,
  `perspectiveFromPoint_of_perspectiveFromHyperplane`: the extended Desargues theorem via arc
  sections and its projective dual converse over arbitrary fields.

## Source correspondence

Citing `BruenDesarguesExtension.tex` (`arXiv:2302.03243v1`):

* Section 6:
  * Theorem 6.1: `arcSectionSimplexLeft`,
    `arcSectionSimplexLeft_isSimplex`.
  * Theorem 6.2: `arcSectionSimplexRight`,
    `arcSectionSimplexRight_isSimplex`.
  * Theorem 6.3: `arcSectionVertex`,
    `arcSectionSimplexLeft_augmented_isCoordSystem`,
    `arcSectionSimplexRight_augmented_isCoordSystem`.
  * Theorem 6.4: `arcSectionSimplexes_perspective`,
    `arcSectionSimplexes_disjoint_points`, `arcSectionSimplexes_disjoint_faces`,
    `arcSectionSimplexes_pullback_inPerspective`.
* Section 7 (, Theorem 7.1
  ): `noCommonFace_iff_notMem_face`,
  `disjoint_and_notMem_range_of_notMem_simplexFace`, `exists_arc_section_of_perspective`,
  `not_exists_arc_section_of_mem_range`, `not_exists_disjoint_triangles_inPerspective_card_two`.
* Section 8:
  * Definition 8.1: `InPerspectiveFromHyperplane` (in `SimplexBasics`).
  * Theorem 8.2:
    `perspectiveFromHyperplane_of_perspectiveFromPoint`.
  * Theorem 8.3: `perspectiveFromPoint_of_perspectiveFromHyperplane`.

## Formalization Notes

* In Section 7, Theorem 7.1, both the
  equivalence between having no common face and `V₀` avoiding all faces of `A` and `B` and the
  realizability of `(A, B, V₀)` as an `(n + 3)`-arc section require `V₀ ∉ Set.range A` and
  `V₀ ∉ Set.range B` (`Erratum #2` in `README.md#formalization-notes`); when `V₀` lies on a
  vertex of `A` or `B`, `not_exists_arc_section_of_mem_range` proves no such `(n + 3)`-arc section
  exists, while `disjoint_and_notMem_range_of_notMem_simplexFace` shows the face-avoidance
  condition `∀ i, V₀ ∉ simplexFace A i ∧ V₀ ∉ simplexFace B i` unconditionally implies both
  `DisjointSimplexes A B` and `V₀ ∉ Set.range A ∧ V₀ ∉ Set.range B`.
* Combining `exists_arc_section_of_perspective` at `n = 2` with
  `not_exists_five_arc_disjoint_hyperplane_card_two` yields
  `not_exists_disjoint_triangles_inPerspective_card_two` (`PG(2, 2)` cannot contain two disjoint
  triangles in perspective from an external point `V₀`), whereas Theorem 8.2
  (`perspectiveFromHyperplane_of_perspectiveFromPoint`) holds unconditionally over every field `F`
  (`Erratum #3` in `README.md#formalization-notes`).
-/

public section

open scoped LinearAlgebra.Projectivization
open Projectivization hiding Subspace

namespace Papers.arxiv_2302_03243

open ArcSectionInternal

section Helpers

private lemma subspace_eq_of_le_of_finrank_eq {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {L M : Projectivization.Subspace F V} [Module.Finite F M.submodule]
    (hLM : L ≤ M) (hdim : Module.finrank F L.submodule = Module.finrank F M.submodule) : L = M :=
  Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hLM) hdim)

private lemma mem_span_point_iff_eq {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {p q : ℙ F V} : q ∈ Projectivization.Subspace.span {p} ↔ q = p := by
  rw [← joinLine_self]; exact mem_joinLine_self_iff

private lemma subspace_inf_le_right {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (A B : Projectivization.Subspace F V) : A ⊓ B ≤ B := fun _ h ↦ h.2

private lemma subspace_le_inf {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {C A B : Projectivization.Subspace F V} (hCA : C ≤ A) (hCB : C ≤ B) : C ≤ A ⊓ B :=
  fun _ hx ↦ ⟨hCA hx, hCB hx⟩

private lemma simplexFace_eq_span_ne {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {n : ℕ} (A : Fin (n + 1) → ℙ F V) (i : Fin (n + 1)) :
    simplexFace A i = Projectivization.Subspace.span (A '' {k : Fin (n + 1) | k ≠ i}) := by
  rw [simplexFace_def]; congr 1; ext x; simp

private lemma subspace_map_inf {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (hf : Function.Injective f)
    (L₁ L₂ : Projectivization.Subspace F V) :
    Projectivization.Subspace.map f hf (L₁ ⊓ L₂) =
      Projectivization.Subspace.map f hf L₁ ⊓ Projectivization.Subspace.map f hf L₂ :=
  Projectivization.Subspace.submodule.injective (by
    rw [Projectivization.Subspace.submodule_map, Projectivization.Subspace.submodule_inf,
      Projectivization.Subspace.submodule_inf, Projectivization.Subspace.submodule_map,
      Projectivization.Subspace.submodule_map]
    exact Submodule.map_inf (p := L₁.submodule) (q := L₂.submodule) f hf)

private lemma subspace_map_span {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (hf : Function.Injective f) (S : Set (ℙ F V)) :
    Projectivization.Subspace.map f hf (Projectivization.Subspace.span S) =
      Projectivization.Subspace.span (Projectivization.map f hf '' S) :=
  le_antisymm
    ((Projectivization.Subspace.map_le_iff_le_comap f hf).mpr
      (Projectivization.Subspace.span_le_subspace_iff.mpr fun p hp ↦
        (Projectivization.Subspace.mem_comap_iff f hf _).mpr
          (Projectivization.Subspace.subset_span _ ⟨p, hp, rfl⟩)))
    (Projectivization.Subspace.span_le_subspace_iff.mpr fun _ ⟨p, hp, hpe⟩ ↦ hpe ▸
      (Projectivization.Subspace.mem_map_iff f hf _).mpr
        ⟨p, Projectivization.Subspace.subset_span _ hp, rfl⟩)

private lemma subspace_map_mono {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (hf : Function.Injective f)
    {L₁ L₂ : Projectivization.Subspace F V} (h : L₁ ≤ L₂) :
    Projectivization.Subspace.map f hf L₁ ≤ Projectivization.Subspace.map f hf L₂ :=
  (Projectivization.Subspace.map_le_iff_le_comap f hf).mpr
    (h.trans ((Projectivization.Subspace.map_le_iff_le_comap f hf).mp le_rfl))

private lemma subspace_map_injective {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (hf : Function.Injective f) :
    Function.Injective (Projectivization.Subspace.map f hf) := fun L₁ L₂ h ↦
  Projectivization.Subspace.submodule.injective <| Submodule.map_injective_of_injective hf <| by
    simpa only [Projectivization.Subspace.submodule_map] using
      congrArg Projectivization.Subspace.submodule h

end Helpers

/-! ### Perspective Simplexes from an Arc Section -/

section ArcsToSimplexes

/-- The left `n`-simplex in `H` induced by an `(n + 3)`-arc `Γ`: `k ↦ (Γ 0 ∨ Γ (k + 2)) ∩ H`. -/
noncomputable def arcSectionSimplexLeft {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (H : Projectivization.Subspace F V) (Γ : Fin (n + 3) → ℙ F V) (k : Fin (n + 1)) :
    ℙ F V := hyperplaneSectionPoint H (Γ 0) (Γ k.succ.succ)

/-- Unapplied definitional unfolding of `arcSectionSimplexLeft`. -/
theorem arcSectionSimplexLeft_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (H : Projectivization.Subspace F V) (Γ : Fin (n + 3) → ℙ F V) :
    arcSectionSimplexLeft H Γ = fun k ↦ hyperplaneSectionPoint H (Γ 0) (Γ k.succ.succ) := by rfl

/-- Evaluation of `arcSectionSimplexLeft H Γ` at vertex index `k`. -/
@[simp, grind =]
theorem arcSectionSimplexLeft_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (H : Projectivization.Subspace F V) (Γ : Fin (n + 3) → ℙ F V) (k : Fin (n + 1)) :
    arcSectionSimplexLeft H Γ k = hyperplaneSectionPoint H (Γ 0) (Γ k.succ.succ) := by rfl

/-- The right `n`-simplex in `H` induced by an `(n + 3)`-arc `Γ`: `k ↦ (Γ 1 ∨ Γ (k + 2)) ∩ H`. -/
noncomputable def arcSectionSimplexRight {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (H : Projectivization.Subspace F V) (Γ : Fin (n + 3) → ℙ F V) (k : Fin (n + 1)) :
    ℙ F V := hyperplaneSectionPoint H (Γ 1) (Γ k.succ.succ)

/-- Unapplied definitional unfolding of `arcSectionSimplexRight`. -/
theorem arcSectionSimplexRight_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (H : Projectivization.Subspace F V) (Γ : Fin (n + 3) → ℙ F V) :
    arcSectionSimplexRight H Γ = fun k ↦ hyperplaneSectionPoint H (Γ 1) (Γ k.succ.succ) := by rfl

/-- Evaluation of `arcSectionSimplexRight H Γ` at vertex index `k`. -/
@[simp, grind =]
theorem arcSectionSimplexRight_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (H : Projectivization.Subspace F V) (Γ : Fin (n + 3) → ℙ F V) (k : Fin (n + 1)) :
    arcSectionSimplexRight H Γ k = hyperplaneSectionPoint H (Γ 1) (Γ k.succ.succ) := by rfl

/-- The vertex of perspectivity `(Γ 0 ∨ Γ 1) ∩ H` between the left and right arc-section
simplexes. -/
noncomputable def arcSectionVertex {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (H : Projectivization.Subspace F V) (Γ : Fin (n + 3) → ℙ F V) : ℙ F V :=
  hyperplaneSectionPoint H (Γ 0) (Γ 1)

/-- Definitional unfolding of `arcSectionVertex`. -/
theorem arcSectionVertex_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (H : Projectivization.Subspace F V) (Γ : Fin (n + 3) → ℙ F V) :
    arcSectionVertex H Γ = hyperplaneSectionPoint H (Γ 0) (Γ 1) := by rfl

/-- Evaluation of `arcSectionVertex H Γ` as `hyperplaneSectionPoint H (Γ 0) (Γ 1)`. -/
@[simp, grind =]
theorem arcSectionVertex_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (H : Projectivization.Subspace F V) (Γ : Fin (n + 3) → ℙ F V) :
    arcSectionVertex H Γ = hyperplaneSectionPoint H (Γ 0) (Γ 1) := by rfl

private lemma fin_zero_ne_one {n : ℕ} : (0 : Fin (n + 3)) ≠ 1 :=
  Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3)])

private def equivAvoid01 {n : ℕ} : Fin (n + 1) ≃ {j : Fin (n + 3) // j ≠ 0 ∧ j ≠ 1} :=
  ⟨fun k ↦ ⟨k.succ.succ, Fin.succ_ne_zero _, fun h ↦ Fin.succ_ne_zero k (Fin.succ_inj.mp h)⟩,
   fun j ↦ (j.1.pred j.2.1).pred (fun h ↦ j.2.2 (by
     have := congrArg Fin.succ h; rwa [Fin.succ_pred] at this)),
   fun k ↦ by simp, fun j ↦ Subtype.ext (by simp)⟩

private def equivAvoid10 {n : ℕ} : Fin (n + 1) ≃ {j : Fin (n + 3) // j ≠ 1 ∧ j ≠ 0} :=
  equivAvoid01.trans ⟨fun j ↦ ⟨j.1, j.2.2, j.2.1⟩, fun j ↦ ⟨j.1, j.2.2, j.2.1⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma arcSectionSimplex_isSimplex_aux {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ i, Γ i ∉ H)
    {base omitted : Fin (n + 3)} (hbo : base ≠ omitted)
    (e : Fin (n + 1) ≃ {j : Fin (n + 3) // j ≠ base ∧ j ≠ omitted}) :
    (∀ k : Fin (n + 1), hyperplaneSectionPoint H (Γ base) (Γ (e k).1) ∈ H) ∧
      Independent (fun k : Fin (n + 1) ↦ hyperplaneSectionPoint H (Γ base) (Γ (e k).1)) ∧
      Projectivization.Subspace.span
        (Set.range fun k : Fin (n + 1) ↦ hyperplaneSectionPoint H (Γ base) (Γ (e k).1)) = H := by
  classical
  have hHq := hH.finrank_quotient_eq_one
  let U : Finset (Fin (n + 3)) := Finset.univ.erase omitted
  have hUcard : U.card = n + 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have hthm := section_subset_finrank (t := n + 1) (by omega) le_rfl hH hΓ hΓH hUcard
  have hproj := hthm.2.2.2.2 base (Finset.mem_erase.mpr ⟨hbo, Finset.mem_univ _⟩)
  let e' : Fin (n + 1) ≃ {j : Fin (n + 3) // j ∈ U ∧ j ≠ base} :=
    e.trans ⟨fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2.2, Finset.mem_univ _⟩, j.2.1⟩,
      fun j ↦ ⟨j.1, j.2.2, (Finset.mem_erase.mp j.2.1).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨fun k ↦ hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne (e k).2.1.symm)
      (hΓH base), hproj.2.comp_injective e'.injective, ?_⟩
  have hMS : Projectivization.Subspace.span (Γ '' (U : Set (Fin (n + 3)))) ⊓ H = H := by
    rw [hΓ.span_eq_top_of_card_eq hUcard, ← Projectivization.Subspace.submodule.injective.eq_iff,
      Projectivization.Subspace.submodule_inf, Projectivization.Subspace.submodule.map_top,
      top_inf_eq]
  conv_rhs => rw [← hMS, hproj.1]
  congr 1; ext y; constructor
  · rintro ⟨k, rfl⟩; exact ⟨e' k, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨e'.symm j, by dsimp only [e']; simp⟩

/-- The `n + 1` section points `arcSectionSimplexLeft H Γ` lie in `H`, are projectively
independent, and span `H`. -/
theorem arcSectionSimplexLeft_isSimplex {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ i, Γ i ∉ H) :
    (∀ k : Fin (n + 1), arcSectionSimplexLeft H Γ k ∈ H) ∧
      Independent (arcSectionSimplexLeft H Γ) ∧
      Projectivization.Subspace.span (Set.range (arcSectionSimplexLeft H Γ)) = H :=
  arcSectionSimplex_isSimplex_aux hH hΓ hΓH fin_zero_ne_one equivAvoid01

/-- The `n + 1` section points `arcSectionSimplexRight H Γ` lie in `H`, are projectively
independent, and span `H`. -/
theorem arcSectionSimplexRight_isSimplex {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ i, Γ i ∉ H) :
    (∀ k : Fin (n + 1), arcSectionSimplexRight H Γ k ∈ H) ∧
      Independent (arcSectionSimplexRight H Γ) ∧
      Projectivization.Subspace.span (Set.range (arcSectionSimplexRight H Γ)) = H :=
  arcSectionSimplex_isSimplex_aux hH hΓ hΓH fin_zero_ne_one.symm equivAvoid10

private lemma augmented_inGeneralPosition_aux {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 1 ≤ n) {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ i, Γ i ∉ H)
    {a b : Fin (n + 3)} (hab : a ≠ b) (e : Fin (n + 1) ≃ {j : Fin (n + 3) // j ≠ a ∧ j ≠ b}) :
    let f : Fin (n + 2) → ℙ F V := Fin.cons (hyperplaneSectionPoint H (Γ a) (Γ b))
      (fun k ↦ hyperplaneSectionPoint H (Γ a) (Γ (e k).1))
    (∀ i, f i ∈ H) ∧ Function.Injective f ∧ InGeneralPosition (n + 1) f := by
  classical
  have hHq := hH.finrank_quotient_eq_one
  let f : Fin (n + 2) → ℙ F V := Fin.cons (hyperplaneSectionPoint H (Γ a) (Γ b))
    (fun k ↦ hyperplaneSectionPoint H (Γ a) (Γ (e k).1))
  have hfH : ∀ i, f i ∈ H := fun i ↦ by
    induction i using Fin.cases with
    | zero => exact hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne hab) (hΓH a)
    | succ k =>
      exact hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne (e k).2.1.symm) (hΓH a)
  have hgp : InGeneralPosition (n + 1) f := by
    intro s hs; have hlt : s.card < Fintype.card (Fin (n + 2)) := by simp; omega
    obtain ⟨i₀, _, hi₀s⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ s, fun h ↦ by simp [h] at hlt⟩)
    have hind_erase : Independent (fun j : {j : Fin (n + 2) // j ≠ i₀} ↦ f j.1) := by
      induction i₀ using Fin.cases with
      | zero =>
        let e0 : {j : Fin (n + 2) // j ≠ 0} ≃ Fin (n + 1) :=
          ⟨fun j ↦ j.1.pred j.2, fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩,
           fun j ↦ Subtype.ext (Fin.succ_pred _ j.2), fun k ↦ Fin.pred_succ k⟩
        have hcomp : (fun j : {j : Fin (n + 2) // j ≠ 0} ↦ f j.1) =
            (fun k ↦ hyperplaneSectionPoint H (Γ a) (Γ (e k).1)) ∘ e0 := by
          ext j; obtain ⟨jval, hj⟩ := j; induction jval using Fin.cases with
          | zero => exact absurd rfl hj
          | succ k => simp [f, e0]
        rw [hcomp]
        exact (arcSectionSimplex_isSimplex_aux hH hΓ hΓH hab e).2.1.comp_injective e0.injective
      | succ k₀ =>
        let U : Finset (Fin (n + 3)) := Finset.univ.erase (e k₀).1
        have hUcard : U.card = n + 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
        have hthm := section_subset_finrank (t := n + 1) (by omega) le_rfl hH hΓ hΓH hUcard
        have hind_a := (hthm.2.2.2.2 a
          (Finset.mem_erase.mpr ⟨(e k₀).2.1.symm, Finset.mem_univ _⟩)).2
        let g : {j : Fin (n + 2) // j ≠ k₀.succ} → {x : Fin (n + 3) // x ∈ U ∧ x ≠ a} :=
          fun j ↦ if hj0 : j.1 = 0 then
              ⟨b, Finset.mem_erase.mpr ⟨(e k₀).2.2.symm, Finset.mem_univ _⟩, hab.symm⟩
            else ⟨(e (j.1.pred hj0)).1, Finset.mem_erase.mpr ⟨fun h ↦ j.2 (by
              have := e.injective (Subtype.ext h)
              simpa [this] using (Fin.succ_pred j.1 hj0).symm), Finset.mem_univ _⟩,
              (e (j.1.pred hj0)).2.1⟩
        have hg_inj : Function.Injective g := by
          rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
          by_cases h₁ : j₁ = 0 <;> by_cases h₂ : j₂ = 0
          · subst h₁ h₂; rfl
          · exfalso; have hv := congrArg Subtype.val h
            dsimp only [g] at hv; split_ifs at hv
            exact (e (j₂.pred h₂)).2.2 hv.symm
          · exfalso; have hv := congrArg Subtype.val h
            dsimp only [g] at hv; split_ifs at hv
            exact (e (j₁.pred h₁)).2.2 hv
          · apply Subtype.ext; have hv := congrArg Subtype.val h
            dsimp only [g] at hv; split_ifs at hv
            simpa [Fin.succ_pred] using congrArg Fin.succ (e.injective (Subtype.ext hv))
        have hcomp : (fun j : {j : Fin (n + 2) // j ≠ k₀.succ} ↦ f j.1) =
            (fun x : {x : Fin (n + 3) // x ∈ U ∧ x ≠ a} ↦
              hyperplaneSectionPoint H (Γ a) (Γ x.1)) ∘ g := by
          ext ⟨j, hj⟩; by_cases hj0 : j = 0
          · subst hj0; simp [f, g]
          · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0; simp [f, g, Fin.succ_ne_zero]
        rw [hcomp]; exact hind_a.comp_injective hg_inj
    exact hind_erase.comp_injective (h := fun x : s ↦ ⟨x.1, fun h ↦ hi₀s (h ▸ x.2)⟩)
      (fun a b h ↦ Subtype.ext (congrArg (fun x : {j : Fin (n + 2) // j ≠ i₀} ↦ x.1) h))
  exact ⟨hfH, inGeneralPosition_two_iff_injective.mp (hgp.mono (by omega)), hgp⟩

private lemma pullback_hyperplane_point {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {H : Projectivization.Subspace F V} {p : ℙ F V} (hp : p ∈ H) :
    ∃ q : ℙ F H.submodule,
      Projectivization.map H.submodule.subtype H.submodule.injective_subtype q = p :=
  ⟨mk F ⟨p.rep, (Projectivization.Subspace.mem_submodule_iff H p.rep_ne_zero).mpr
      (by simpa [mk_rep] using hp)⟩ (mt (congrArg Subtype.val) p.rep_ne_zero),
    by simp [Projectivization.map_mk]⟩

private lemma isCoordSystem_in_hyperplane_iff {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {f : Fin (n + 2) → ℙ F V} (hfH : ∀ i, f i ∈ H)
    (hf_inj : Function.Injective f) (hf_gp : InGeneralPosition (n + 1) f) :
    ∃ g : Fin (n + 2) → ℙ F H.submodule,
      (∀ i, Projectivization.map H.submodule.subtype H.submodule.injective_subtype (g i) = f i) ∧
      IsCoordSystem n g := by
  classical
  choose g hg using fun i ↦ pullback_hyperplane_point (hfH i)
  refine ⟨g, hg, isCoordSystem_iff.mpr ⟨by simp, isArc_iff.mpr
    ⟨hH.finrank_submodule, by simp, fun i j hij ↦ hf_inj (by rw [← hg i, ← hg j, hij]), ?_⟩⟩⟩
  intro s hs; have hind := hf_gp s hs
  have hcomp : (fun i : s ↦ f i.1) = fun i : s ↦
      Projectivization.map H.submodule.subtype H.submodule.injective_subtype (g i.1) := by
    ext i; exact (hg i.1).symm
  rw [hcomp, independent_iff] at hind; rw [independent_iff]
  have hinj := H.submodule.injective_subtype
  choose a ha using fun i : s ↦ exists_smul_eq_mk_rep F (H.submodule.subtype (g i.1).rep)
    (map_zero H.submodule.subtype ▸ hinj.ne (g i.1).rep_ne_zero)
  have heq : (Projectivization.rep ∘ fun i : s ↦
        Projectivization.map H.submodule.subtype hinj (g i.1)) =
      fun i : s ↦ (a i : F) • H.submodule.subtype (g i.1).rep := by
    ext i; change (Projectivization.map H.submodule.subtype hinj (g i.1)).rep = _
    conv_lhs => rw [← (g i.1).mk_rep, Projectivization.map_mk]
    exact (ha i).symm
  rw [heq] at hind
  exact (by convert hind.units_smul a⁻¹ using 1; ext i; simp [← Units.smul_def] :
    LinearIndependent F (fun i : s ↦ H.submodule.subtype (g i.1).rep)).of_comp H.submodule.subtype

/-- Augmenting `arcSectionSimplexLeft H Γ` by `arcSectionVertex H Γ` yields a coordinate system of
size `n + 2` in `H` (`1 ≤ n`). -/
theorem arcSectionSimplexLeft_augmented_isCoordSystem {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 1 ≤ n) {H : Projectivization.Subspace F V}
    (hH : IsHyperplane (n + 1) H) {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ)
    (hΓH : ∀ i, Γ i ∉ H) :
    let S_aug : Fin (n + 2) → ℙ F V := Fin.cons (arcSectionVertex H Γ) (arcSectionSimplexLeft H Γ)
    (∀ i, S_aug i ∈ H) ∧ Function.Injective S_aug ∧ InGeneralPosition (n + 1) S_aug ∧
      ∃ g : Fin (n + 2) → ℙ F H.submodule,
        (∀ i, Projectivization.map H.submodule.subtype H.submodule.injective_subtype (g i) =
          S_aug i) ∧ IsCoordSystem n g := by
  have haux := augmented_inGeneralPosition_aux hn hH hΓ hΓH fin_zero_ne_one equivAvoid01
  let S_aug : Fin (n + 2) → ℙ F V := Fin.cons (arcSectionVertex H Γ) (arcSectionSimplexLeft H Γ)
  change (∀ i, S_aug i ∈ H) ∧ Function.Injective S_aug ∧ InGeneralPosition (n + 1) S_aug at haux
  exact ⟨haux.1, haux.2.1, haux.2.2, isCoordSystem_in_hyperplane_iff hH haux.1 haux.2.1 haux.2.2⟩

/-- Augmenting `arcSectionSimplexRight H Γ` by `arcSectionVertex H Γ` yields a coordinate system of
size `n + 2` in `H` (`1 ≤ n`). -/
theorem arcSectionSimplexRight_augmented_isCoordSystem {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 1 ≤ n) {H : Projectivization.Subspace F V}
    (hH : IsHyperplane (n + 1) H) {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ)
    (hΓH : ∀ i, Γ i ∉ H) :
    let T_aug : Fin (n + 2) → ℙ F V := Fin.cons (arcSectionVertex H Γ) (arcSectionSimplexRight H Γ)
    (∀ i, T_aug i ∈ H) ∧ Function.Injective T_aug ∧ InGeneralPosition (n + 1) T_aug ∧
      ∃ g : Fin (n + 2) → ℙ F H.submodule,
        (∀ i, Projectivization.map H.submodule.subtype H.submodule.injective_subtype (g i) =
          T_aug i) ∧ IsCoordSystem n g := by
  have haux := augmented_inGeneralPosition_aux hn hH hΓ hΓH fin_zero_ne_one.symm equivAvoid10
  let T_aug : Fin (n + 2) → ℙ F V := Fin.cons (arcSectionVertex H Γ) (arcSectionSimplexRight H Γ)
  have heq : Fin.cons (hyperplaneSectionPoint H (Γ 1) (Γ 0))
      (fun k ↦ hyperplaneSectionPoint H (Γ 1) (Γ (equivAvoid10 k).1)) = T_aug := by
    dsimp only [T_aug]; congr 1
    exact hyperplaneSectionPoint_comm hH.finrank_quotient_eq_one
      (hΓ.injective.ne fin_zero_ne_one.symm) (hΓH 1) (hΓH 0)
  rw [heq] at haux
  exact ⟨haux.1, haux.2.1, haux.2.2, isCoordSystem_in_hyperplane_iff hH haux.1 haux.2.1 haux.2.2⟩

/-- The induced simplexes `arcSectionSimplexLeft H Γ` and `arcSectionSimplexRight H Γ` are in
perspective from `arcSectionVertex H Γ` (`1 ≤ n`). -/
theorem arcSectionSimplexes_perspective {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 1 ≤ n) {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ i, Γ i ∉ H) :
    InPerspectiveFromPoint (arcSectionSimplexLeft H Γ) (arcSectionSimplexRight H Γ)
      (arcSectionVertex H Γ) :=
  inPerspectiveFromPoint_iff.mpr fun k ↦ by
    have hcol := hyperplaneSectionPoint_arc_collinear_triple hn hH hΓ hΓH
      fin_zero_ne_one (Fin.succ_ne_zero _).symm
      (fun h ↦ Fin.succ_ne_zero k (Fin.succ_inj.mp h.symm))
    change hyperplaneSectionPoint H (Γ 0) (Γ 1) ∈
      joinLine (hyperplaneSectionPoint H (Γ 0) (Γ k.succ.succ))
        (hyperplaneSectionPoint H (Γ 1) (Γ k.succ.succ))
    rw [joinLine_comm (hyperplaneSectionPoint H (Γ 0) (Γ k.succ.succ))]
    have hjl : joinLine (hyperplaneSectionPoint H (Γ 1) (Γ k.succ.succ))
        (hyperplaneSectionPoint H (Γ 0) (Γ k.succ.succ)) =
        joinLine (hyperplaneSectionPoint H (Γ 0) (Γ 1))
          (hyperplaneSectionPoint H (Γ 0) (Γ k.succ.succ)) := by
      rw [joinLine_comm (hyperplaneSectionPoint H (Γ 0) (Γ 1)),
        joinLine_comm (hyperplaneSectionPoint H (Γ 1) (Γ k.succ.succ))]
      exact joinLine_eq_of_mem_ne (joinLine_comm (hyperplaneSectionPoint H (Γ 0) (Γ 1))
        (hyperplaneSectionPoint H (Γ 0) (Γ k.succ.succ)) ▸ hcol.2.2.2) hcol.2.2.1 hcol.1.symm
    rw [hjl]; exact mem_joinLine_left _ _

/-- For `2 ≤ n`, `arcSectionSimplexLeft H Γ` and `arcSectionSimplexRight H Γ` share no vertex. -/
theorem arcSectionSimplexes_disjoint_points {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ i, Γ i ∉ H) :
    ∀ j k : Fin (n + 1), arcSectionSimplexLeft H Γ j ≠ arcSectionSimplexRight H Γ k := by
  intro j k heq
  have hset := (hyperplaneSectionPoint_arc_eq_iff hn hH hΓ hΓH
    (Fin.succ_ne_zero _).symm (fun h ↦ Fin.succ_ne_zero k (Fin.succ_inj.mp h.symm))).mp heq
  have h0 : (0 : Fin (n + 3)) ∈ ({1, k.succ.succ} : Finset (Fin (n + 3))) :=
    hset ▸ Finset.mem_insert_self _ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0
  rcases h0 with h | h <;> [exact absurd h fin_zero_ne_one; exact Fin.succ_ne_zero _ h.symm]

/-- For `2 ≤ n`, `arcSectionSimplexLeft H Γ` and `arcSectionSimplexRight H Γ` share no face. -/
theorem arcSectionSimplexes_disjoint_faces {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ i, Γ i ∉ H) :
    ∀ i j : Fin (n + 1),
      simplexFace (arcSectionSimplexLeft H Γ) i ≠ simplexFace (arcSectionSimplexRight H Γ) j := by
  classical
  intro i j heq
  rw [simplexFace_eq_span_ne, simplexFace_eq_span_ne] at heq
  have hne : (Finset.univ \ ({i, j} : Finset (Fin (n + 1)))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    have h2 : ({i, j} : Finset (Fin (n + 1))).card ≤ 2 := Finset.card_le_two; omega
  obtain ⟨k, hk⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hk
  have hBk : arcSectionSimplexRight H Γ k ∈
      Projectivization.Subspace.span (arcSectionSimplexLeft H Γ '' {m | m ≠ i}) := by
    rw [heq]; exact Projectivization.Subspace.subset_span
      (arcSectionSimplexRight H Γ '' {k | k ≠ j}) ⟨k, hk.2, rfl⟩
  have hV_mem : arcSectionVertex H Γ ∈
      Projectivization.Subspace.span (arcSectionSimplexLeft H Γ '' {m | m ≠ i}) :=
    joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span
      (arcSectionSimplexLeft H Γ '' {m | m ≠ i}) ⟨k, hk.1, rfl⟩, hBk⟩
      ((arcSectionSimplexes_perspective (by omega) hH hΓ hΓH).mem_joinLine k)
  have haug := (arcSectionSimplexLeft_augmented_isCoordSystem (by omega) hH hΓ hΓH).2.2.1
  let s : Finset (Fin (n + 2)) := Finset.univ.erase i.succ
  have hlin := independent_iff.mp
    (haug s (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp))
  let S_aug : Fin (n + 2) → ℙ F V := Fin.cons (arcSectionVertex H Γ) (arcSectionSimplexLeft H Γ)
  have hspan_eq : (Projectivization.Subspace.span
      (arcSectionSimplexLeft H Γ '' {m | m ≠ i})).submodule =
      Submodule.span F ((fun x : s ↦ (S_aug x.1).rep) '' {x : s | x.1 ≠ 0}) := by
    rw [Projectivization.Subspace.submodule_span_eq_span_rep]; congr 1; ext y; constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨⟨m.succ, Finset.mem_erase.mpr ⟨fun h ↦ hm (Fin.succ_inj.mp h), Finset.mem_univ _⟩⟩,
        Fin.succ_ne_zero _, rfl⟩
    · rintro ⟨⟨x, hxs⟩, hx0, rfl⟩; obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.mpr hx0
      exact ⟨_, ⟨m, fun h ↦ (Finset.mem_erase.mp hxs).1 (congrArg Fin.succ h), rfl⟩, rfl⟩
  have hV_in : (S_aug 0).rep ∈ Submodule.span F
      ((fun x : s ↦ (S_aug x.1).rep) '' {x : s | x.1 ≠ 0}) := by
    rw [← hspan_eq]; exact (Projectivization.Subspace.mem_submodule_iff _ (rep_ne_zero _)).mpr
      (by simpa [S_aug, mk_rep] using hV_mem)
  exact hlin.notMem_span_image (by simp : (⟨0, Finset.mem_erase.mpr
    ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩⟩ : s) ∉ {x : s | x.1 ≠ 0}) hV_in

/-- Intrinsic pullback of `arcSectionSimplexLeft H Γ`, `arcSectionSimplexRight H Γ`, and
`arcSectionVertex H Γ` to `ℙ F H.submodule` (`2 ≤ n`), yielding two vertex- and face-disjoint
`n`-simplexes in perspective from an external vertex `V₀`. -/
theorem arcSectionSimplexes_pullback_inPerspective {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V}
    (hH : IsHyperplane (n + 1) H) {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ)
    (hΓH : ∀ i, Γ i ∉ H) :
    ∃ (S T : Fin (n + 1) → ℙ F H.submodule) (V₀ : ℙ F H.submodule),
      Projectivization.map H.submodule.subtype H.submodule.injective_subtype ∘ S =
        arcSectionSimplexLeft H Γ ∧
      Projectivization.map H.submodule.subtype H.submodule.injective_subtype ∘ T =
        arcSectionSimplexRight H Γ ∧
      Projectivization.map H.submodule.subtype H.submodule.injective_subtype V₀ =
        arcSectionVertex H Γ ∧
      IsSimplex S ∧ IsSimplex T ∧ DisjointSimplexes S T ∧
      InPerspectiveFromPoint S T V₀ ∧ V₀ ∉ Set.range S ∧ V₀ ∉ Set.range T := by
  classical
  let ι := H.submodule.subtype
  have hι := H.submodule.injective_subtype
  have hL := arcSectionSimplexLeft_isSimplex hH hΓ hΓH
  have hR := arcSectionSimplexRight_isSimplex hH hΓ hΓH
  have hVH : arcSectionVertex H Γ ∈ H := hyperplaneSectionPoint_mem_hyperplane
    hH.finrank_quotient_eq_one (hΓ.injective.ne fin_zero_ne_one) (hΓH 0)
  choose S hS using fun k ↦ pullback_hyperplane_point (hL.1 k)
  choose T hT using fun k ↦ pullback_hyperplane_point (hR.1 k)
  obtain ⟨V₀, hV₀⟩ := pullback_hyperplane_point hVH
  have hS_comp : Projectivization.map ι hι ∘ S = arcSectionSimplexLeft H Γ := funext hS
  have hT_comp : Projectivization.map ι hι ∘ T = arcSectionSimplexRight H Γ := funext hT
  have hmap_top : Projectivization.Subspace.map ι hι ⊤ = H :=
    Projectivization.Subspace.submodule.injective <| by
      rw [Projectivization.Subspace.submodule_map, Projectivization.Subspace.submodule.map_top,
        Submodule.map_top, Submodule.range_subtype]
  have hS_sim : IsSimplex S := (isSimplex_iff_span_eq_top_of_finrank hH.finrank_submodule S).mpr <|
    subspace_map_injective ι hι <| by
      rw [subspace_map_span, ← Set.range_comp, hS_comp, hL.2.2, hmap_top]
  have hT_sim : IsSimplex T := (isSimplex_iff_span_eq_top_of_finrank hH.finrank_submodule T).mpr <|
    subspace_map_injective ι hι <| by
      rw [subspace_map_span, ← Set.range_comp, hT_comp, hR.2.2, hmap_top]
  have hdisj : DisjointSimplexes S T := disjointSimplexes_iff.mpr
    ⟨fun i j hij ↦ arcSectionSimplexes_disjoint_points hn hH hΓ hΓH i j
        (by rw [← hS i, ← hT j, hij]),
      fun i j hface ↦ arcSectionSimplexes_disjoint_faces hn hH hΓ hΓH i j <| by
        have hm := congrArg (Projectivization.Subspace.map ι hι) hface
        have hface_map : ∀ (U : Fin (n + 1) → ℙ F H.submodule) (m : Fin (n + 1)),
            Projectivization.Subspace.map ι hι (simplexFace U m) =
              simplexFace (Projectivization.map ι hι ∘ U) m := fun U m ↦ by
          rw [simplexFace_eq_span_ne, simplexFace_eq_span_ne, subspace_map_span, Set.image_image]
          rfl
        rwa [hface_map S i, hface_map T j, hS_comp, hT_comp] at hm⟩
  have hpersp : InPerspectiveFromPoint S T V₀ := inPerspectiveFromPoint_iff.mpr fun k ↦ by
    have hm : Projectivization.map ι hι V₀ ∈
        Projectivization.Subspace.map ι hι (joinLine (S k) (T k)) := by
      rw [joinLine_def, subspace_map_span, Set.image_pair, ← joinLine_def, hV₀, hS k, hT k]
      exact (arcSectionSimplexes_perspective (by omega) hH hΓ hΓH).mem_joinLine k
    rw [Projectivization.Subspace.mem_map_iff] at hm
    obtain ⟨q, hq, hqe⟩ := hm
    exact (Projectivization.map_injective ι hι hqe) ▸ hq
  have hVS : V₀ ∉ Set.range S := by
    rintro ⟨k, rfl⟩
    have hinj := (arcSectionSimplexLeft_augmented_isCoordSystem (by omega) hH hΓ hΓH).2.1
    have h0 : Fin.cons (α := fun _ ↦ ℙ F V)
          (arcSectionVertex H Γ) (arcSectionSimplexLeft H Γ) 0 =
        Fin.cons (α := fun _ ↦ ℙ F V)
          (arcSectionVertex H Γ) (arcSectionSimplexLeft H Γ) k.succ := by
      rw [Fin.cons_zero, Fin.cons_succ, ← hV₀, hS k]
    exact Fin.succ_ne_zero k (hinj h0).symm
  have hVT : V₀ ∉ Set.range T := by
    rintro ⟨k, rfl⟩
    have hinj := (arcSectionSimplexRight_augmented_isCoordSystem (by omega) hH hΓ hΓH).2.1
    have h0 : Fin.cons (α := fun _ ↦ ℙ F V)
          (arcSectionVertex H Γ) (arcSectionSimplexRight H Γ) 0 =
        Fin.cons (α := fun _ ↦ ℙ F V)
          (arcSectionVertex H Γ) (arcSectionSimplexRight H Γ) k.succ := by
      rw [Fin.cons_zero, Fin.cons_succ, ← hV₀, hT k]
    exact Fin.succ_ne_zero k (hinj h0).symm
  exact ⟨S, T, V₀, hS_comp, hT_comp, hV₀, hS_sim, hT_sim, hdisj, hpersp, hVS, hVT⟩

end ArcsToSimplexes

/-! ### Lifting Perspective Simplexes to an Arc Section -/

section SimplexesToArcs

/-- For two vertex-disjoint `n`-simplexes (`2 ≤ n`) in perspective from a point `V₀` outside both
vertex sets, having no face in common is equivalent to `V₀` lying on no face of `A` or `B`. -/
theorem noCommonFace_iff_notMem_face {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 2 ≤ n) {A B : Fin (n + 1) → ℙ F V} (hA : IsSimplex A) (hB : IsSimplex B)
    {V₀ : ℙ F V} (hpersp : InPerspectiveFromPoint A B V₀) (hdisj : ∀ j k, A j ≠ B k)
    (hVA : V₀ ∉ Set.range A) (hVB : V₀ ∉ Set.range B) :
    (∀ i j : Fin (n + 1), simplexFace A i ≠ simplexFace B j) ↔
      ∀ i : Fin (n + 1), V₀ ∉ simplexFace A i ∧ V₀ ∉ simplexFace B i := by
  classical
  have : FiniteDimensional F V := hA.finiteDimensional
  constructor
  · intro hface i; refine ⟨fun hVmem ↦ ?_, fun hVmem ↦ ?_⟩
    · have hle : simplexFace B i ≤ simplexFace A i := by
        rw [simplexFace_eq_span_ne, Projectivization.Subspace.span_le_subspace_iff]
        rintro _ ⟨k, hk, rfl⟩
        have hjl := joinLine_eq_of_mem_ne (hpersp.mem_joinLine k)
          (fun h ↦ hVA ⟨k, h⟩) (hdisj k k)
        exact (hjl ▸ joinLine_le_iff.mpr
          ⟨hA.mem_simplexFace_self_iff.mpr hk, hVmem⟩) (mem_joinLine_right _ _)
      exact hface i i (subspace_eq_of_le_of_finrank_eq hle
        ((hB.finrank_simplexFace i).trans (hA.finrank_simplexFace i).symm)).symm
    · have hle : simplexFace A i ≤ simplexFace B i := by
        rw [simplexFace_eq_span_ne, Projectivization.Subspace.span_le_subspace_iff]
        rintro _ ⟨k, hk, rfl⟩
        have hjl := joinLine_eq_of_mem_ne (a := B k) (b := A k) (c := V₀)
          (by rw [joinLine_comm]; exact hpersp.mem_joinLine k)
          (fun h ↦ hVB ⟨k, h⟩) (hdisj k k).symm
        exact (hjl ▸ joinLine_le_iff.mpr
          ⟨hB.mem_simplexFace_self_iff.mpr hk, hVmem⟩) (mem_joinLine_right _ _)
      exact hface i i (subspace_eq_of_le_of_finrank_eq hle
        ((hA.finrank_simplexFace i).trans (hB.finrank_simplexFace i).symm))
  · intro hnot i j heq
    have hne : (Finset.univ \ ({i, j} : Finset (Fin (n + 1)))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      have h2 : ({i, j} : Finset (Fin (n + 1))).card ≤ 2 := Finset.card_le_two; omega
    obtain ⟨k, hk⟩ := hne
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hk
    have hBk : B k ∈ simplexFace A i := heq ▸ hB.mem_simplexFace_self_iff.mpr hk.2
    exact (hnot i).1 (joinLine_le_iff.mpr
      ⟨hA.mem_simplexFace_self_iff.mpr hk.1, hBk⟩ (hpersp.mem_joinLine k))

/-- If `2 ≤ n` and two vertex-disjoint `n`-simplexes `A, B` are in perspective from a point `V₀`
lying on no face of `A` or `B`, then `A` and `B` share no face and `V₀` lies outside both vertex
sets. -/
theorem disjoint_and_notMem_range_of_notMem_simplexFace {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 2 ≤ n) {A B : Fin (n + 1) → ℙ F V}
    (hA : IsSimplex A) (hB : IsSimplex B) {V₀ : ℙ F V}
    (hpersp : InPerspectiveFromPoint A B V₀) (hpt : ∀ j k, A j ≠ B k)
    (hfaceV : ∀ i : Fin (n + 1), V₀ ∉ simplexFace A i ∧ V₀ ∉ simplexFace B i) :
    DisjointSimplexes A B ∧ V₀ ∉ Set.range A ∧ V₀ ∉ Set.range B := by
  have hVA : V₀ ∉ Set.range A := by
    rintro ⟨k, rfl⟩
    let i : Fin (n + 1) := if k = 0 then 1 else ⟨0, by omega⟩
    have hik : k ≠ i := by
      dsimp only [i]; split_ifs with hk0
      · subst hk0; exact Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)])
      · exact hk0
    exact (hfaceV i).1 (hA.mem_simplexFace_self_iff.mpr hik)
  have hVB : V₀ ∉ Set.range B := by
    rintro ⟨k, rfl⟩
    let i : Fin (n + 1) := if k = 0 then 1 else ⟨0, by omega⟩
    have hik : k ≠ i := by
      dsimp only [i]; split_ifs with hk0
      · subst hk0; exact Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)])
      · exact hk0
    exact (hfaceV i).2 (hB.mem_simplexFace_self_iff.mpr hik)
  exact ⟨disjointSimplexes_iff.mpr ⟨hpt,
    (noCommonFace_iff_notMem_face hn hA hB hpersp hpt hVA hVB).mpr hfaceV⟩, hVA, hVB⟩

private lemma mem_joinLine_sub {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    {u v w : W} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (huv : w = u - v) :
    mk F w hw ∈ joinLine (mk F u hu) (mk F v hv) := by
  have hu_mem : u ∈ (joinLine (mk F u hu) (mk F v hv)).submodule :=
    (Projectivization.Subspace.mem_submodule_iff _ hu).mpr (mem_joinLine_left _ _)
  have hv_mem : v ∈ (joinLine (mk F u hu) (mk F v hv)).submodule :=
    (Projectivization.Subspace.mem_submodule_iff _ hv).mpr (mem_joinLine_right _ _)
  rw [← Projectivization.Subspace.mem_submodule_iff _ hw, huv]
  exact Submodule.sub_mem _ hu_mem hv_mem

/-- Every pair of vertex- and face-disjoint `n`-simplexes (`2 ≤ n`) in perspective from an external
point `V₀` (`V₀ ∉ Set.range A`, `V₀ ∉ Set.range B`) arises as the hyperplane section of a
coordinate-system `(n + 3)`-arc in `ℙ F (V × F)` avoiding `H`. -/
theorem exists_arc_section_of_perspective {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 2 ≤ n) {A B : Fin (n + 1) → ℙ F V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B) {V₀ : ℙ F V} (hpersp : InPerspectiveFromPoint A B V₀)
    (hVA : V₀ ∉ Set.range A) (hVB : V₀ ∉ Set.range B) :
    let ιH := LinearMap.inl F V F
    let H : Projectivization.Subspace F (V × F) := (LinearMap.range ιH).projectivization
    IsHyperplane (n + 1) H ∧
      ∃ Γ : Fin (n + 3) → ℙ F (V × F), IsCoordSystem (n + 1) Γ ∧ (∀ i, Γ i ∉ H) ∧
        Projectivization.map ιH LinearMap.inl_injective ∘ A = arcSectionSimplexLeft H Γ ∧
        Projectivization.map ιH LinearMap.inl_injective ∘ B = arcSectionSimplexRight H Γ ∧
        Projectivization.map ιH LinearMap.inl_injective V₀ = arcSectionVertex H Γ := by
  classical
  have : FiniteDimensional F V := hA.finiteDimensional
  have hV := hA.finrank_eq
  let ιH := LinearMap.inl F V F; have hι := LinearMap.inl_injective (R := F) (M := V) (M₂ := F)
  let H : Projectivization.Subspace F (V × F) := (LinearMap.range ιH).projectivization
  have hH_sub : H.submodule = LinearMap.range ιH :=
    Projectivization.Subspace.submodule.apply_symm_apply _
  have hH : IsHyperplane (n + 1) H := isHyperplane_iff.mpr
    ⟨by rw [Module.finrank_prod, hV, Module.finrank_self],
      by rw [hH_sub]; exact (LinearEquiv.ofInjective ιH hι).finrank_eq.symm.trans hV⟩
  have hHq := hH.finrank_quotient_eq_one
  have hmap_mem : ∀ p : ℙ F V, Projectivization.map ιH hι p ∈ H := fun p ↦ by
    induction p using Projectivization.ind with | h v hv =>
    rw [Projectivization.map_mk, ← Projectivization.Subspace.mem_submodule_iff H, hH_sub]
    exact ⟨v, rfl⟩
  have hnot_H_one : ∀ u : V, (u, (1 : F)) ≠ 0 ∧
      mk F (u, (1 : F)) (fun h ↦ one_ne_zero (congrArg Prod.snd h)) ∉ H := fun u ↦
    ⟨fun h ↦ one_ne_zero (congrArg Prod.snd h), fun hm ↦ by
      rw [← Projectivization.Subspace.mem_submodule_iff H, hH_sub] at hm
      obtain ⟨w, hw⟩ := hm; exact one_ne_zero (congrArg Prod.snd hw).symm⟩
  have hcoeff : ∀ k : Fin (n + 1), ∃ α β : F, α ≠ 0 ∧ β ≠ 0 ∧
      α • (A k).rep + β • (B k).rep = V₀.rep := fun k ↦ by
    have hv₀ : V₀.rep ∈ (joinLine (A k) (B k)).submodule :=
      (Projectivization.Subspace.mem_submodule_iff _ (rep_ne_zero V₀)).mpr
        (by rw [mk_rep]; exact hpersp.mem_joinLine k)
    rw [joinLine_def, Projectivization.Subspace.submodule_span_eq_span_rep,
      show Projectivization.rep '' ({A k, B k} : Set (ℙ F V)) = {(A k).rep, (B k).rep} from by
        ext x; simp, Submodule.mem_span_pair] at hv₀
    obtain ⟨α, β, hsum⟩ := hv₀
    refine ⟨α, β, fun hα ↦ ?_, fun hβ ↦ ?_, hsum⟩
    · subst hα; rw [zero_smul, zero_add] at hsum
      have hβ0 : β ≠ 0 := fun h ↦ by rw [h, zero_smul] at hsum; exact rep_ne_zero V₀ hsum.symm
      refine hVB ⟨k, ?_⟩; rw [← (B k).mk_rep, ← V₀.mk_rep]
      exact (mk_eq_mk_iff' F _ _ _ _).mpr ⟨β⁻¹, by rw [← hsum, inv_smul_smul₀ hβ0]⟩
    · subst hβ; rw [zero_smul, add_zero] at hsum
      have hα0 : α ≠ 0 := fun h ↦ by rw [h, zero_smul] at hsum; exact rep_ne_zero V₀ hsum.symm
      refine hVA ⟨k, ?_⟩; rw [← (A k).mk_rep, ← V₀.mk_rep]
      exact (mk_eq_mk_iff' F _ _ _ _).mpr ⟨α⁻¹, by rw [← hsum, inv_smul_smul₀ hα0]⟩
  choose α β hα_ne hβ_ne hsum_eq using hcoeff
  let Γ : Fin (n + 3) → ℙ F (V × F) :=
    Fin.cons (mk F (V₀.rep, 1) (hnot_H_one V₀.rep).1)
      (Fin.cons (mk F (0, 1) (hnot_H_one 0).1) (fun k ↦ mk F (β k • (B k).rep, 1) (hnot_H_one _).1))
  have hΓH : ∀ i : Fin (n + 3), Γ i ∉ H := fun i ↦ by
    induction i using Fin.cases with
    | zero => exact (hnot_H_one V₀.rep).2
    | succ j => induction j using Fin.cases with
      | zero => exact (hnot_H_one 0).2
      | succ k => exact (hnot_H_one (β k • (B k).rep)).2
  have h01 : Γ 0 ≠ Γ 1 := fun h ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h
    have hfst : c • (0 : V) = V₀.rep := congrArg Prod.fst hc
    rw [smul_zero] at hfst; exact rep_ne_zero V₀ hfst.symm
  have h0k : ∀ k : Fin (n + 1), Γ 0 ≠ Γ k.succ.succ := fun k h ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h
    have hsnd : c = 1 := by simpa using congrArg Prod.snd hc
    have hfst : c • (β k • (B k).rep) = V₀.rep := congrArg Prod.fst hc
    rw [hsnd, one_smul] at hfst
    have ha0 : α k • (A k).rep = 0 := by
      calc α k • (A k).rep = α k • (A k).rep + β k • (B k).rep - β k • (B k).rep :=
          (add_sub_cancel_right _ _).symm
        _ = 0 := by rw [hsum_eq k, hfst, sub_self]
    exact (smul_eq_zero.mp ha0).elim (hα_ne k) (rep_ne_zero _)
  have h1k : ∀ k : Fin (n + 1), Γ 1 ≠ Γ k.succ.succ := fun k h ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h
    have hsnd : c = 1 := by simpa using congrArg Prod.snd hc
    have hfst : c • (β k • (B k).rep) = 0 := congrArg Prod.fst hc
    rw [hsnd, one_smul] at hfst; exact (smul_eq_zero.mp hfst).elim (hβ_ne k) (rep_ne_zero _)
  have hsec01 : hyperplaneSectionPoint H (Γ 0) (Γ 1) = Projectivization.map ιH hι V₀ := by
    rw [hyperplaneSectionPoint_eq_iff hHq h01 (hΓH 0)]; refine ⟨?_, hmap_mem V₀⟩
    rw [← V₀.mk_rep, Projectivization.map_mk]
    exact mem_joinLine_sub _ _ _ (by ext <;> simp [ιH])
  have hsec0k : ∀ k : Fin (n + 1), hyperplaneSectionPoint H (Γ 0) (Γ k.succ.succ) =
      Projectivization.map ιH hι (A k) := fun k ↦ by
    rw [hyperplaneSectionPoint_eq_iff hHq (h0k k) (hΓH 0)]; refine ⟨?_, hmap_mem (A k)⟩
    have hmk : Projectivization.map ιH hι (A k) =
        mk F (α k • (A k).rep, 0) (by simp [hα_ne k, rep_ne_zero (A k)]) := by
      rw [← (A k).mk_rep, Projectivization.map_mk]
      exact (mk_eq_mk_iff' F _ _ _ _).mpr ⟨(α k)⁻¹, by
        ext <;> simp [ιH, smul_smul, inv_mul_cancel₀ (hα_ne k)]⟩
    rw [hmk]; exact mem_joinLine_sub _ _ _ (by ext <;> simp [← hsum_eq k])
  have hsec1k : ∀ k : Fin (n + 1), hyperplaneSectionPoint H (Γ 1) (Γ k.succ.succ) =
      Projectivization.map ιH hι (B k) := fun k ↦ by
    rw [hyperplaneSectionPoint_eq_iff hHq (h1k k) (hΓH 1)]; refine ⟨?_, hmap_mem (B k)⟩
    have hmk : Projectivization.map ιH hι (B k) =
        mk F (β k • (B k).rep, 0) (by simp [hβ_ne k, rep_ne_zero (B k)]) := by
      rw [← (B k).mk_rep, Projectivization.map_mk]
      exact (mk_eq_mk_iff' F _ _ _ _).mpr ⟨(β k)⁻¹, by
        ext <;> simp [ιH, smul_smul, inv_mul_cancel₀ (hβ_ne k)]⟩
    rw [hmk, joinLine_comm]; exact mem_joinLine_sub _ _ _ (by ext <;> simp)
  have hspan_erase : ∀ i₀ : Fin (n + 3),
      Projectivization.Subspace.span (Γ '' (Finset.univ.erase i₀ : Set (Fin (n + 3)))) = ⊤ := by
    have hno_face := (noCommonFace_iff_notMem_face hn hA hB hpersp hdisj.ne_point hVA hVB).mp
      hdisj.ne_face
    have hH_of_le : ∀ {W : Projectivization.Subspace F (V × F)} {j : Fin (n + 3)},
        H ≤ W → Γ j ∈ W → W = ⊤ := fun {W j} hHW hjW ↦ by
      have : FiniteDimensional F (V × F) := hH.finiteDimensional
      apply subspace_eq_of_le_of_finrank_eq le_top
      have hlt : H < W := lt_of_le_of_ne hHW fun h ↦ hΓH j (h ▸ hjW)
      have hdim_lt := Submodule.finrank_lt_finrank_of_lt
        (Projectivization.Subspace.submodule.lt_iff_lt.mpr hlt)
      have hle_top := Submodule.finrank_le W.submodule
      rw [hH.finrank_submodule, Projectivization.Subspace.submodule.map_top, finrank_top,
        hH.finrank_ambient] at *
      omega
    have hmap_top : Projectivization.Subspace.map ιH hι ⊤ = H := by
      apply Projectivization.Subspace.submodule.injective
      rw [Projectivization.Subspace.submodule_map, Projectivization.Subspace.submodule.map_top,
        Submodule.map_top, hH_sub]
    intro i₀
    set W := Projectivization.Subspace.span
      (Γ '' (Finset.univ.erase i₀ : Set (Fin (n + 3))))
    induction i₀ using Fin.cases with
    | zero =>
      have h1W : Γ 1 ∈ W := Projectivization.Subspace.subset_span _
        ⟨1, Finset.mem_erase.mpr ⟨fin_zero_ne_one.symm, Finset.mem_univ _⟩, rfl⟩
      have hHW : H ≤ W := by
        rw [← hmap_top, ← hB.span_eq_top, subspace_map_span,
          Projectivization.Subspace.span_le_subspace_iff]
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        have hkW : Γ k.succ.succ ∈ W := Projectivization.Subspace.subset_span _
          ⟨k.succ.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _, Finset.mem_univ _⟩, rfl⟩
        rw [← hsec1k k]; exact joinLine_le_iff.mpr ⟨h1W, hkW⟩
          (hyperplaneSectionPoint_mem_joinLine hHq (h1k k) (hΓH 1))
      exact hH_of_le hHW h1W
    | succ j =>
      induction j using Fin.cases with
      | zero =>
        have h0W : Γ 0 ∈ W := Projectivization.Subspace.subset_span _
          ⟨0, Finset.mem_erase.mpr ⟨fin_zero_ne_one, Finset.mem_univ _⟩, rfl⟩
        have hHW : H ≤ W := by
          rw [← hmap_top, ← hA.span_eq_top, subspace_map_span,
            Projectivization.Subspace.span_le_subspace_iff]
          rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
          have hkW : Γ k.succ.succ ∈ W := Projectivization.Subspace.subset_span _
            ⟨k.succ.succ, Finset.mem_erase.mpr
              ⟨fun h ↦ Fin.succ_ne_zero k (Fin.succ_inj.mp h), Finset.mem_univ _⟩, rfl⟩
          rw [← hsec0k k]; exact joinLine_le_iff.mpr ⟨h0W, hkW⟩
            (hyperplaneSectionPoint_mem_joinLine hHq (h0k k) (hΓH 0))
        exact hH_of_le hHW h0W
      | succ k₀ =>
        have h0W : Γ 0 ∈ W := Projectivization.Subspace.subset_span _
          ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero _).symm, Finset.mem_univ _⟩, rfl⟩
        have h1W : Γ 1 ∈ W := Projectivization.Subspace.subset_span _
          ⟨1, Finset.mem_erase.mpr ⟨fun h ↦ Fin.succ_ne_zero k₀ (Fin.succ_inj.mp h.symm),
            Finset.mem_univ _⟩, rfl⟩
        have hV₀W : Projectivization.map ιH hι V₀ ∈ W := by
          rw [← hsec01]; exact joinLine_le_iff.mpr ⟨h0W, h1W⟩
            (hyperplaneSectionPoint_mem_joinLine hHq h01 (hΓH 0))
        let F₀ := Projectivization.Subspace.map ιH hι (simplexFace A k₀)
        have hF₀_le : F₀ ≤ W := by
          dsimp only [F₀]
          rw [simplexFace_eq_span_ne, subspace_map_span,
            Projectivization.Subspace.span_le_subspace_iff]
          rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
          have hkW : Γ k.succ.succ ∈ W := Projectivization.Subspace.subset_span _
            ⟨k.succ.succ, Finset.mem_erase.mpr
              ⟨fun h ↦ hk (Fin.succ_inj.mp (Fin.succ_inj.mp h)), Finset.mem_univ _⟩, rfl⟩
          rw [← hsec0k k]; exact joinLine_le_iff.mpr ⟨h0W, hkW⟩
            (hyperplaneSectionPoint_mem_joinLine hHq (h0k k) (hΓH 0))
        have hV_not_F₀ : Projectivization.map ιH hι V₀ ∉ F₀ := fun hm ↦ by
          rw [Projectivization.Subspace.mem_map_iff] at hm; obtain ⟨q, hq, hqe⟩ := hm
          exact (hno_face k₀).1 ((Projectivization.map_injective ιH hι hqe) ▸ hq)
        have hdimF₀ : Module.finrank F F₀.submodule = n := by
          dsimp only [F₀]; rw [Projectivization.Subspace.submodule_map]
          have he := Submodule.equivMapOfInjective ιH hι (simplexFace A k₀).submodule
          exact he.finrank_eq.symm.trans (hA.finrank_simplexFace k₀)
        have hH_eq : Projectivization.Subspace.span {Projectivization.map ιH hι V₀} ⊔ F₀ = H := by
          have : FiniteDimensional F (V × F) := hH.finiteDimensional
          apply subspace_eq_of_le_of_finrank_eq
            (sup_le (Projectivization.Subspace.span_le_subspace_iff.mpr
                (Set.singleton_subset_iff.mpr (hmap_mem V₀)))
              (hmap_top ▸ subspace_map_mono ιH hι le_top))
          rw [span_point_sup_finrank hV_not_F₀, hdimF₀, hH.finrank_submodule]
        exact hH_of_le (hH_eq ▸ sup_le (Projectivization.Subspace.span_le_subspace_iff.mpr
          (Set.singleton_subset_iff.mpr hV₀W)) hF₀_le) h0W
  have hgp : InGeneralPosition (n + 2) Γ := by
    intro s hs; have hlt : s.card < Fintype.card (Fin (n + 3)) := by simp; omega
    obtain ⟨i₀, _, hi₀s⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ s, fun h ↦ by simp [h] at hlt⟩)
    have : FiniteDimensional F (V × F) := hH.finiteDimensional
    have hcard_e : Fintype.card (Finset.univ.erase i₀) = n + 2 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    have htop_e := hspan_erase i₀
    have himg : Γ '' (Finset.univ.erase i₀ : Set (Fin (n + 3))) =
        Set.range (fun x : Finset.univ.erase i₀ ↦ Γ x.1) := by ext y; simp
    rw [himg] at htop_e
    have hind_e : Independent (fun x : Finset.univ.erase i₀ ↦ Γ x.1) :=
      independent_of_span_finrank_eq (by
        rw [htop_e, Projectivization.Subspace.submodule.map_top, finrank_top,
          hH.finrank_ambient, hcard_e])
    exact hind_e.comp_injective (h := fun x : s ↦ ⟨x.1, Finset.mem_erase.mpr
      ⟨fun h ↦ hi₀s (h ▸ x.2), Finset.mem_univ _⟩⟩)
      (fun a b h ↦ Subtype.ext (congrArg (fun x : Finset.univ.erase i₀ ↦ x.1) h))
  refine ⟨hH, Γ, (isCoordSystem_fin_iff_inGeneralPosition (by omega) hH.finrank_ambient Γ).mpr hgp,
    hΓH, funext fun k ↦ (hsec0k k).symm, funext fun k ↦ (hsec1k k).symm, hsec01.symm⟩

/-- If `V₀ ∈ Set.range A ∪ Set.range B` (`2 ≤ n`), no hyperplane `H` and `(n + 3)`-arc `Γ`
avoiding `H` in `ℙ F (V × F)` can realize `(A, B, V₀)` as its canonical arc-section simplex pair
and perspectivity vertex. -/
theorem not_exists_arc_section_of_mem_range {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 2 ≤ n) {A B : Fin (n + 1) → ℙ F V} {V₀ : ℙ F V}
    (hmem : V₀ ∈ Set.range A ∪ Set.range B) :
    let ιH := LinearMap.inl F V F
    ¬∃ (H : Projectivization.Subspace F (V × F)) (Γ : Fin (n + 3) → ℙ F (V × F)),
      IsHyperplane (n + 1) H ∧ IsArc (n + 1) Γ ∧ (∀ i, Γ i ∉ H) ∧
        Projectivization.map ιH LinearMap.inl_injective ∘ A = arcSectionSimplexLeft H Γ ∧
        Projectivization.map ιH LinearMap.inl_injective ∘ B = arcSectionSimplexRight H Γ ∧
        Projectivization.map ιH LinearMap.inl_injective V₀ = arcSectionVertex H Γ := by
  dsimp only
  rintro ⟨H, Γ, hH, hΓ, hΓH, hAeq, hBeq, hVeq⟩
  rcases hmem with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have heq : hyperplaneSectionPoint H (Γ 0) (Γ 1) =
        hyperplaneSectionPoint H (Γ 0) (Γ k.succ.succ) := by
      rw [← arcSectionVertex_apply, ← hVeq, ← arcSectionSimplexLeft_apply, ← hAeq]; rfl
    have hset := (hyperplaneSectionPoint_arc_eq_iff hn hH hΓ hΓH
      fin_zero_ne_one (Fin.succ_ne_zero _).symm).mp heq
    have h1 : (1 : Fin (n + 3)) ∈ ({0, k.succ.succ} : Finset (Fin (n + 3))) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h
    · exact fin_zero_ne_one h.symm
    · exact Fin.succ_ne_zero k (Fin.succ_inj.mp h.symm)
  · have heq : hyperplaneSectionPoint H (Γ 0) (Γ 1) =
        hyperplaneSectionPoint H (Γ 1) (Γ k.succ.succ) := by
      rw [← arcSectionVertex_apply, ← hVeq, ← arcSectionSimplexRight_apply, ← hBeq]; rfl
    have hset := (hyperplaneSectionPoint_arc_eq_iff hn hH hΓ hΓH
      fin_zero_ne_one (fun h ↦ Fin.succ_ne_zero k (Fin.succ_inj.mp h.symm))).mp heq
    have h0 : (0 : Fin (n + 3)) ∈ ({1, k.succ.succ} : Finset (Fin (n + 3))) :=
      hset ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0
    rcases h0 with h | h
    · exact fin_zero_ne_one h
    · exact Fin.succ_ne_zero _ h.symm

/-- Over a field `F` of order `2`, there do not exist two vertex- and face-disjoint triangles
`A, B : Fin 3 → ℙ F V` in perspective from a point `V₀` outside `Set.range A` and `Set.range B`. -/
theorem not_exists_disjoint_triangles_inPerspective_card_two {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (hF : ENat.card F = 2) :
    ¬∃ (A B : Fin 3 → ℙ F V) (V₀ : ℙ F V),
      IsSimplex A ∧ IsSimplex B ∧ DisjointSimplexes A B ∧
        InPerspectiveFromPoint A B V₀ ∧ V₀ ∉ Set.range A ∧ V₀ ∉ Set.range B := by
  rintro ⟨A, B, V₀, hA, hB, hdisj, hpersp, hVA, hVB⟩
  obtain ⟨hH, Γ, hΓc, hΓH, _, _, _⟩ :=
    exists_arc_section_of_perspective (n := 2) (by decide) hA hB hdisj hpersp hVA hVB
  exact not_exists_five_arc_disjoint_hyperplane_card_two hF hH hΓc.isArc hΓH

end SimplexesToArcs

/-! ### Extended Desargues Theorem and Projective Duality -/

section ExtendedDesargues

private lemma perspective_vertex_on_simplex_case {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (_hn : 2 ≤ n) {A B : Fin (n + 1) → ℙ F V}
    (hA : IsSimplex A) (hB : IsSimplex B) (hdisj : DisjointSimplexes A B)
    {k₀ : Fin (n + 1)} (hpersp : InPerspectiveFromPoint A B (A k₀)) :
    InPerspectiveFromHyperplane A B (simplexFace B k₀) := by
  classical
  have : FiniteDimensional F V := hA.finiteDimensional
  have hBk₀_not_faceA : ∀ i : Fin (n + 1), i ≠ k₀ → B k₀ ∉ simplexFace A i := fun i hik hmem ↦ by
    have hle : simplexFace B i ≤ simplexFace A i := by
      rw [simplexFace_eq_span_ne, Projectivization.Subspace.span_le_subspace_iff]
      rintro _ ⟨k, hki, rfl⟩
      by_cases hkk₀ : k = k₀
      · subst hkk₀; exact hmem
      · have hjl := joinLine_eq_of_mem_ne (hpersp.mem_joinLine k)
          (hA.injective.ne hkk₀) (hdisj.ne_point k k)
        exact (hjl ▸ joinLine_le_iff.mpr
          ⟨hA.mem_simplexFace_self_iff.mpr hki, hA.mem_simplexFace_self_iff.mpr hik.symm⟩)
          (mem_joinLine_right _ _)
    exact hdisj.ne_face i i (subspace_eq_of_le_of_finrank_eq hle
      ((hB.finrank_simplexFace i).trans (hA.finrank_simplexFace i).symm)).symm
  refine inPerspectiveFromHyperplane_iff.mpr ⟨hB.finrank_quotient_simplexFace k₀,
    fun Q hs2 hsn ↦ ?_⟩
  have hdimA := hA.finrank_simplexSubspan Q
  have hdimB := hB.finrank_simplexSubspan Q
  by_cases hk₀Q : k₀ ∈ Q
  · obtain ⟨i, hiQ⟩ : ∃ i : Fin (n + 1), i ∉ Q := by
      by_contra! hall
      have hcard : Q.card = n + 1 := by
        have hu : Q = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [hu, Finset.card_univ, Fintype.card_fin]
      omega
    have hSA_sub : simplexSubspan A Q ≤ simplexFace A i := by
      rw [simplexFace_eq_simplexSubspan]
      exact simplexSubspan_mono A fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxe ↦ hiQ (hxe ▸ hx), Finset.mem_univ x⟩
    have hBk₀_not_SA : B k₀ ∉ simplexSubspan A Q := fun h ↦
      hBk₀_not_faceA i (fun e ↦ hiQ (e ▸ hk₀Q)) (hSA_sub h)
    have hB_erase_le : simplexSubspan B (Q.erase k₀) ≤
        simplexSubspan A Q ⊓ simplexSubspan B Q := by
      refine subspace_le_inf ?_ (simplexSubspan_mono B (Finset.erase_subset _ _))
      rw [simplexSubspan_def, Projectivization.Subspace.span_le_subspace_iff]
      rintro _ ⟨k, hk, rfl⟩
      have hjl := joinLine_eq_of_mem_ne (hpersp.mem_joinLine k)
        (hA.injective.ne (Finset.mem_erase.mp hk).1) (hdisj.ne_point k k)
      exact (hjl ▸ joinLine_le_iff.mpr
        ⟨mem_simplexSubspan_of_mem A (Finset.mem_erase.mp hk).2,
          mem_simplexSubspan_of_mem A hk₀Q⟩) (mem_joinLine_right _ _)
    have hlt_SB : simplexSubspan A Q ⊓ simplexSubspan B Q < simplexSubspan B Q :=
      lt_of_le_of_ne (subspace_inf_le_right _ _) fun heq ↦ by
        have hBmem : B k₀ ∈ simplexSubspan A Q ⊓ simplexSubspan B Q := by
          rw [heq]; exact mem_simplexSubspan_of_mem B hk₀Q
        exact hBk₀_not_SA hBmem.1
    have hdim_lt := Submodule.finrank_lt_finrank_of_lt
      (Projectivization.Subspace.submodule.lt_iff_lt.mpr hlt_SB)
    have hdim_er : Module.finrank F (simplexSubspan B (Q.erase k₀)).submodule = Q.card - 1 := by
      rw [hB.finrank_simplexSubspan, Finset.card_erase_of_mem hk₀Q]
    have hdim_le_er := Submodule.finrank_mono
      (Projectivization.Subspace.submodule.monotone hB_erase_le)
    have heq_inf := subspace_eq_of_le_of_finrank_eq hB_erase_le (by omega)
    refine ⟨by rw [← heq_inf, hdim_er], heq_inf ▸ ?_⟩
    rw [simplexFace_eq_simplexSubspan]
    exact simplexSubspan_mono B fun k hk ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ k⟩
  · have hSB_le_A : simplexSubspan B Q ≤ simplexSubspan A (insert k₀ Q) := by
      rw [simplexSubspan_def, Projectivization.Subspace.span_le_subspace_iff]
      rintro _ ⟨k, hkQ, rfl⟩
      have hjl := joinLine_eq_of_mem_ne (hpersp.mem_joinLine k)
        (hA.injective.ne fun h ↦ hk₀Q (h ▸ hkQ)) (hdisj.ne_point k k)
      exact (hjl ▸ joinLine_le_iff.mpr
        ⟨mem_simplexSubspan_of_mem A (Finset.mem_insert_of_mem hkQ),
          mem_simplexSubspan_of_mem A (Finset.mem_insert_self _ _)⟩)
        (mem_joinLine_right _ _)
    have hsup_le : simplexSubspan A Q ⊔ simplexSubspan B Q ≤ simplexSubspan A (insert k₀ Q) :=
      sup_le (simplexSubspan_mono A (Finset.subset_insert _ _)) hSB_le_A
    have hdim_ins : Module.finrank F (simplexSubspan A (insert k₀ Q)).submodule = Q.card + 1 := by
      rw [hA.finrank_simplexSubspan, Finset.card_insert_of_notMem hk₀Q]
    have hSA_ne_SB : simplexSubspan A Q ≠ simplexSubspan B Q := fun heq ↦ by
      obtain ⟨k, hkQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
      have hBk_SA : B k ∈ simplexSubspan A Q := heq ▸ mem_simplexSubspan_of_mem B hkQ
      have hAk₀_SA : A k₀ ∈ simplexSubspan A Q := joinLine_le_iff.mpr
        ⟨mem_simplexSubspan_of_mem A hkQ, hBk_SA⟩ (hpersp.mem_joinLine k)
      exact hk₀Q (hA.mem_simplexSubspan_self_iff.mp hAk₀_SA)
    have hSA_lt_sup : simplexSubspan A Q < simplexSubspan A Q ⊔ simplexSubspan B Q :=
      lt_of_le_of_ne le_sup_left fun heq ↦ hSA_ne_SB (subspace_eq_of_le_of_finrank_eq
        (le_sup_right.trans heq.symm.le) (hdimB.trans hdimA.symm)).symm
    have hsup_gt := Submodule.finrank_lt_finrank_of_lt
      (Projectivization.Subspace.submodule.lt_iff_lt.mpr hSA_lt_sup)
    have hsup_le_dim := Submodule.finrank_mono
      (Projectivization.Subspace.submodule.monotone hsup_le)
    rw [hdim_ins] at hsup_le_dim
    have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq
      (simplexSubspan A Q) (simplexSubspan B Q)
    refine ⟨by omega, (subspace_inf_le_right _ _).trans ?_⟩
    rw [simplexFace_eq_simplexSubspan]
    exact simplexSubspan_mono B fun k hk ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hk₀Q (h ▸ hk), Finset.mem_univ k⟩

/-- Two vertex- and face-disjoint `n`-simplexes (`2 ≤ n`) over a field `F` that are in perspective
from a point `V₀` are in perspective from a hyperplane `H`. -/
theorem perspectiveFromHyperplane_of_perspectiveFromPoint {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 2 ≤ n) {A B : Fin (n + 1) → ℙ F V}
    (hA : IsSimplex A) (hB : IsSimplex B) (hdisj : DisjointSimplexes A B)
    {V₀ : ℙ F V} (hpersp : InPerspectiveFromPoint A B V₀) :
    ∃ H : Projectivization.Subspace F V, InPerspectiveFromHyperplane A B H := by
  classical
  have : FiniteDimensional F V := hA.finiteDimensional
  by_cases hVA : V₀ ∈ Set.range A
  · obtain ⟨k₀, hk₀⟩ := hVA
    exact ⟨_, perspective_vertex_on_simplex_case hn hA hB hdisj (hk₀ ▸ hpersp)⟩
  · by_cases hVB : V₀ ∈ Set.range B
    · obtain ⟨k₀, hk₀⟩ := hVB
      exact ⟨_, (perspective_vertex_on_simplex_case hn hB hA hdisj.symm
        (hk₀ ▸ hpersp.symm)).symm⟩
    · obtain ⟨hH, Γ, hΓc, hΓH, hsec0k, hsec1k, _⟩ :=
        exists_arc_section_of_perspective hn hA hB hdisj hpersp hVA hVB
      let ιH := LinearMap.inl F V F
      have hι := LinearMap.inl_injective (R := F) (M := V) (M₂ := F)
      let H₀ : Projectivization.Subspace F (V × F) := (LinearMap.range ιH).projectivization
      let U : Finset (Fin (n + 3)) := (Finset.univ.erase 0).erase 1
      have hUcard : U.card = n + 1 := by
        rw [Finset.card_erase_of_mem
            (Finset.mem_erase.mpr ⟨fin_zero_ne_one.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
      have hthmU := section_subset_finrank (t := n) (by omega) (by omega) hH hΓc.isArc hΓH hUcard
      let M_U := Projectivization.Subspace.span (Γ '' (U : Set (Fin (n + 3)))) ⊓ H₀
      let H : Projectivization.Subspace F V := Projectivization.Subspace.comap ιH hι M_U
      have hmap_H : Projectivization.Subspace.map ιH hι H = M_U := by
        apply Projectivization.Subspace.submodule.injective
        rw [Projectivization.Subspace.submodule_map, Projectivization.Subspace.submodule_comap,
          Submodule.map_comap_eq, inf_eq_right]
        have hsub := Projectivization.Subspace.submodule.monotone
          (subspace_inf_le_right _ _ : M_U ≤ H₀)
        rwa [Projectivization.Subspace.submodule.apply_symm_apply] at hsub
      have hH_hyp : IsHyperplane n H := isHyperplane_iff.mpr ⟨hA.finrank_eq, by
        have he := Submodule.equivMapOfInjective ιH hι H.submodule
        rw [← Projectivization.Subspace.submodule_map ιH hι H, hmap_H] at he
        exact he.finrank_eq.trans hthmU.2.2.1⟩
      refine ⟨H, inPerspectiveFromHyperplane_iff.mpr ⟨hH_hyp.finrank_quotient_eq_one,
        fun Q hs2 hsn ↦ ?_⟩⟩
      let t := Q.card - 1
      have hQ : Q.card = t + 1 := by omega
      let Q_Γ : Finset (Fin (n + 3)) := Q.image (fun k : Fin (n + 1) ↦ k.succ.succ)
      have hQ_card : Q_Γ.card = t + 1 := by
        rw [Finset.card_image_of_injective _
          (fun a b h ↦ Fin.succ_inj.mp (Fin.succ_inj.mp h)), hQ]
      have hQ_sub_U : Q_Γ ⊆ U := fun x hx ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_erase.mpr ⟨fun h ↦ Fin.succ_ne_zero k (Fin.succ_inj.mp h),
          Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _, Finset.mem_univ _⟩⟩
      have h0Q : (0 : Fin (n + 3)) ∉ Q_Γ := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hQ_sub_U h)).2).1 rfl
      have h1Q : (1 : Fin (n + 3)) ∉ Q_Γ := fun h ↦ (Finset.mem_erase.mp (hQ_sub_U h)).1 rfl
      let S₁ := insert 0 Q_Γ; let S₂ := insert 1 Q_Γ
      have hS₁card : S₁.card = t + 2 := by rw [Finset.card_insert_of_notMem h0Q, hQ_card]
      have hS₂card : S₂.card = t + 2 := by rw [Finset.card_insert_of_notMem h1Q, hQ_card]
      have hthm₁ := (section_subset_finrank (t := t + 1) (by omega) (by omega)
        hH hΓc.isArc hΓH hS₁card).2.2.2.2 0 (Finset.mem_insert_self _ _)
      have hthm₂ := (section_subset_finrank (t := t + 1) (by omega) (by omega)
        hH hΓc.isArc hΓH hS₂card).2.2.2.2 1 (Finset.mem_insert_self _ _)
      have hthmQ := section_subset_finrank (t := t) (by omega) (by omega) hH hΓc.isArc hΓH hQ_card
      have hmap_SA : Projectivization.Subspace.map ιH hι (simplexSubspan A Q) =
          Projectivization.Subspace.span (Γ '' (S₁ : Set (Fin (n + 3)))) ⊓ H₀ := by
        rw [simplexSubspan_def, hthm₁.1, subspace_map_span]; congr 1; ext y; constructor
        · rintro ⟨_, ⟨k, hkQ, rfl⟩, rfl⟩
          refine ⟨⟨k.succ.succ, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hkQ),
            Fin.succ_ne_zero _⟩, ?_⟩
          simpa using (congrFun hsec0k k).symm
        · rintro ⟨⟨x, hxS, hx0⟩, rfl⟩; rcases Finset.mem_insert.mp hxS with rfl | hxQ
          · exact absurd rfl hx0
          · obtain ⟨k, hkQ, rfl⟩ := Finset.mem_image.mp hxQ
            exact ⟨A k, ⟨k, hkQ, rfl⟩, by simpa using congrFun hsec0k k⟩
      have hmap_SB : Projectivization.Subspace.map ιH hι (simplexSubspan B Q) =
          Projectivization.Subspace.span (Γ '' (S₂ : Set (Fin (n + 3)))) ⊓ H₀ := by
        rw [simplexSubspan_def, hthm₂.1, subspace_map_span]; congr 1; ext y; constructor
        · rintro ⟨_, ⟨k, hkQ, rfl⟩, rfl⟩
          refine ⟨⟨k.succ.succ, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hkQ),
            fun h ↦ Fin.succ_ne_zero k (Fin.succ_inj.mp h)⟩, ?_⟩
          simpa using (congrFun hsec1k k).symm
        · rintro ⟨⟨x, hxS, hx1⟩, rfl⟩; rcases Finset.mem_insert.mp hxS with rfl | hxQ
          · exact absurd rfl hx1
          · obtain ⟨k, hkQ, rfl⟩ := Finset.mem_image.mp hxQ
            exact ⟨B k, ⟨k, hkQ, rfl⟩, by simpa using congrFun hsec1k k⟩
      have hU_card_le : (S₁ ∪ S₂).card ≤ n + 2 := by
        have hsub_u : S₁ ∪ S₂ = insert 0 (insert 1 Q_Γ) := by ext x; simp [S₁, S₂]; tauto
        rw [hsub_u, Finset.card_insert_of_notMem (by simp [h0Q]),
          Finset.card_insert_of_notMem h1Q, hQ_card]; omega
      have hspan_S₁₂ : Projectivization.Subspace.span (Γ '' (S₁ : Set (Fin (n + 3)))) ⊓
          Projectivization.Subspace.span (Γ '' (S₂ : Set (Fin (n + 3)))) =
          Projectivization.Subspace.span (Γ '' (Q_Γ : Set (Fin (n + 3)))) := by
        rw [span_image_inf_of_subset (hΓc.isArc.independent_subset hU_card_le)
          Finset.subset_union_left Finset.subset_union_right]
        have hinter : S₁ ∩ S₂ = Q_Γ := by
          ext x; simp only [S₁, S₂, Finset.mem_inter, Finset.mem_insert]; constructor
          · rintro ⟨hx0 | hxQ, hx1 | hxQ'⟩
            · exact absurd (hx0.symm.trans hx1) fin_zero_ne_one
            · exact hxQ'
            · exact hxQ
            · exact hxQ
          · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
        rw [hinter]
      have hmap_inf : Projectivization.Subspace.map ιH hι
          (simplexSubspan A Q ⊓ simplexSubspan B Q) =
          Projectivization.Subspace.span (Γ '' (Q_Γ : Set (Fin (n + 3)))) ⊓ H₀ := by
        rw [subspace_map_inf ιH hι, hmap_SA, hmap_SB,
          show (Projectivization.Subspace.span (Γ '' (S₁ : Set (Fin (n + 3)))) ⊓ H₀) ⊓
            (Projectivization.Subspace.span (Γ '' (S₂ : Set (Fin (n + 3)))) ⊓ H₀) =
            (Projectivization.Subspace.span (Γ '' (S₁ : Set (Fin (n + 3)))) ⊓
              Projectivization.Subspace.span (Γ '' (S₂ : Set (Fin (n + 3))))) ⊓ H₀ from by
            ext x; simp; tauto, hspan_S₁₂]
      have he := Submodule.equivMapOfInjective ιH hι
        (simplexSubspan A Q ⊓ simplexSubspan B Q).submodule
      rw [← Projectivization.Subspace.submodule_map ιH hι, hmap_inf] at he
      refine ⟨he.finrank_eq.trans hthmQ.2.2.1, ?_⟩
      rw [← Projectivization.Subspace.map_le_iff_le_comap, hmap_inf]
      exact fun x ⟨hx1, hx2⟩ ↦ ⟨Projectivization.Subspace.span_le_span
        (Set.image_mono (Finset.coe_subset.mpr hQ_sub_U)) hx1, hx2⟩

private lemma point_of_finrank_eq_one {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    {L : Projectivization.Subspace F W} [Module.Finite F L.submodule]
    (hL : Module.finrank F L.submodule = 1) :
    ∃ p : ℙ F W, L = Projectivization.Subspace.span {p} := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := L.submodule)
    (fun hb ↦ by rw [hb, finrank_bot] at hL; omega)
  refine ⟨mk F v hv0, (subspace_eq_of_le_of_finrank_eq
    (Projectivization.Subspace.span_le_subspace_iff.mpr
      (Set.singleton_subset_iff.mpr ((Projectivization.Subspace.mem_submodule_iff L hv0).mp hv)))
    (by rw [Projectivization.Subspace.submodule_span_singleton, finrank_submodule, hL])).symm⟩

/-- Projective dual converse of the extended Desargues theorem: two vertex- and face-disjoint
`n`-simplexes (`2 ≤ n`) over a field `F` that are in perspective from a hyperplane `H` are in
perspective from a point `V₀`. -/
theorem perspectiveFromPoint_of_perspectiveFromHyperplane {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 2 ≤ n) {A B : Fin (n + 1) → ℙ F V}
    (hA : IsSimplex A) (hB : IsSimplex B) (hdisj : DisjointSimplexes A B)
    {H : Projectivization.Subspace F V} (hpersp : InPerspectiveFromHyperplane A B H) :
    ∃ V₀ : ℙ F V, InPerspectiveFromPoint A B V₀ := by
  classical
  have : FiniteDimensional F V := hA.finiteDimensional
  have hV := hA.finrank_eq
  have hH_hyp : IsHyperplane n H :=
    (isHyperplane_iff_finrank_quotient_eq_one hV H).mpr hpersp.finrank_quotient
  obtain ⟨v', hv'⟩ : ∃ p : ℙ F (Module.Dual F V),
      H.dualAnnihilator = Projectivization.Subspace.span {p} := by
    have hdim := Projectivization.Subspace.finrank_submodule_add_finrank_dualAnnihilator H
    rw [hH_hyp.finrank_submodule, hV] at hdim
    exact point_of_finrank_eq_one (by omega)
  have hpersp' : InPerspectiveFromPoint hA.dualSimplex hB.dualSimplex v' :=
    inPerspectiveFromPoint_iff.mpr fun k ↦ by
      have hle := Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr
        (hpersp.face_inter_le hn k)
      rw [Projectivization.Subspace.dualAnnihilator_inf, ← hA.span_dualSimplex_singleton k,
        ← hB.span_dualSimplex_singleton k, ← joinLine_eq_sup, hv'] at hle
      exact hle (mem_span_point_iff_eq.mpr rfl)
  obtain ⟨Λ, hΛ⟩ := perspectiveFromHyperplane_of_perspectiveFromPoint hn
    hA.dualSimplex_isSimplex hB.dualSimplex_isSimplex (hdisj.dualSimplex hA hB) hpersp'
  have hV_dual : Module.finrank F (Module.Dual F V) = n + 1 := by
    rw [Subspace.dual_finrank_eq, hV]
  have hΛ_hyp : IsHyperplane n Λ :=
    (isHyperplane_iff_finrank_quotient_eq_one hV_dual Λ).mpr hΛ.finrank_quotient
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : ℙ F V,
      Λ.dualCoannihilator = Projectivization.Subspace.span {V₀} := by
    have hdim := Projectivization.Subspace.finrank_submodule_add_finrank_dualCoannihilator Λ
    rw [hΛ_hyp.finrank_submodule, hV] at hdim
    exact point_of_finrank_eq_one (by omega)
  refine ⟨V₀, (inPerspectiveFromPoint_iff_dualSimplex_face_le hA hB V₀).mpr fun i ↦ ?_⟩
  rw [← hV₀, Projectivization.Subspace.dualAnnihilator_dualCoannihilator]
  exact hΛ.face_inter_le hn i

end ExtendedDesargues

end Papers.arxiv_2302_03243
