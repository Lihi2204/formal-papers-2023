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

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Semi-Simplexes, Low-Dimensional Realizations, and Subspace Perspectivity

Foundations for semi-simplexes inside projective subspaces `H` and normalized arc-lift
perspectivity in Section 10 of Aiden A. Bruen,
*"The Extension of the Desargues Theorem, the Converse, Symmetry and Enumeration"*
(`arXiv:2302.03243v1`), unified on the canonical carriers `IsHyperplane`, `IsArc`,
`hyperplaneSectionPoint`, `pairSectionPoint`, and `InPerspectiveFromPoint` under standard Lean
axioms.

## Main declarations

* `SemiSimplex`, `semiSimplex_finrank`: `k`-point projectively independent configurations inside a
  projective subspace `H`, spanning a `(k - 1)`-dimensional projective subspace (`finrank = k`).
* `semiSimplex_one_three_collinear`, `semiSimplex_two_complete_quadrilateral`,
  `semiSimplex_two_complete_quadrilateral_arc`, `semiSimplex_three_noncoplanar_triangles`:
  low-dimensional semi-simplex configurations in `Σ_1` (`3` collinear points), `Σ_2` (`6`-point
  complete quadrilateral and its arc realization), and `Σ_3` (two non-coplanar perspective
  triangles meeting in `3` collinear edge intersections).
* `arc_subspace_persp_core`: recursive subspace perspectivity core for an arc subset `S`
  (`4 ≤ S.card ≤ n + 2`) with two distinguished vertices `i ≠ j`.

## Source correspondence

Citing `BruenDesarguesExtension.tex` (`arXiv:2302.03243v1`):

* Section 10 (, unnamed block lines 1222–1252):
  `SemiSimplex`, `semiSimplex_finrank`, `semiSimplex_one_three_collinear`,
  `semiSimplex_two_complete_quadrilateral`, `semiSimplex_two_complete_quadrilateral_arc`,
  `semiSimplex_three_noncoplanar_triangles`.

## Formalization Notes

None in the semi-simplex definitions and low-dimensional realizations; errata in Theorem 10.2(c)
are documented in `Papers/arxiv_2302_03243/SelfReplication.lean` and
`README.md#formalization-notes` (Erratum #4).
-/

public section

open scoped LinearAlgebra.Projectivization
open Projectivization hiding Subspace

namespace Papers.arxiv_2302_03243

open ArcSectionInternal

/-! ### Subspace Lattice and Dimension Helpers -/

section Helpers

private lemma subspace_inf_le_left {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (A B : Projectivization.Subspace F V) : A ⊓ B ≤ A := by
  rw [← Projectivization.Subspace.submodule.le_iff_le, Projectivization.Subspace.submodule_inf]
  exact inf_le_left

private lemma subspace_inf_le_right {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (A B : Projectivization.Subspace F V) : A ⊓ B ≤ B := by
  rw [← Projectivization.Subspace.submodule.le_iff_le, Projectivization.Subspace.submodule_inf]
  exact inf_le_right

private lemma subspace_le_inf {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {C A B : Projectivization.Subspace F V} (hCA : C ≤ A) (hCB : C ≤ B) : C ≤ A ⊓ B := by
  rw [← Projectivization.Subspace.submodule.le_iff_le, Projectivization.Subspace.submodule_inf]
  exact le_inf (Projectivization.Subspace.submodule.monotone hCA)
    (Projectivization.Subspace.submodule.monotone hCB)

private lemma map_comap_subtype_eq {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {H K : Projectivization.Subspace F V} (hKH : K ≤ H) :
    (K.submodule.comap H.submodule.subtype).map H.submodule.subtype = K.submodule :=
  Submodule.map_comap_eq_self (by
    rw [Submodule.range_subtype]; exact Projectivization.Subspace.submodule.monotone hKH)

private lemma finrank_comap_subtype_eq {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {H K : Projectivization.Subspace F V} (hKH : K ≤ H) :
    Module.finrank F (K.submodule.comap H.submodule.subtype) = Module.finrank F K.submodule := by
  have h := ((K.submodule.comap H.submodule.subtype).equivMapOfInjective H.submodule.subtype
    Subtype.val_injective).finrank_eq
  rwa [map_comap_subtype_eq hKH] at h

private lemma subspace_eq_of_le_of_finrank_ge {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {H K : Projectivization.Subspace F V}
    (hHpos : 0 < Module.finrank F H.submodule) (hKH : K ≤ H)
    (hfr : Module.finrank F H.submodule ≤ Module.finrank F K.submodule) : K = H := by
  have : FiniteDimensional F H.submodule := Module.finite_of_finrank_pos hHpos
  have hK'eq : K.submodule.comap H.submodule.subtype = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (by rw [finrank_comap_subtype_eq hKH]; exact hfr))
  apply Projectivization.Subspace.submodule.injective
  rw [← map_comap_subtype_eq hKH, hK'eq, Submodule.map_top, Submodule.range_subtype]

private lemma grassmann_finrank_of_le {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {H K₁ K₂ : Projectivization.Subspace F V}
    (hHpos : 0 < Module.finrank F H.submodule) (h₁ : K₁ ≤ H) (h₂ : K₂ ≤ H) :
    Module.finrank F (K₁ ⊔ K₂).submodule + Module.finrank F (K₁ ⊓ K₂).submodule =
      Module.finrank F K₁.submodule + Module.finrank F K₂.submodule := by
  have : FiniteDimensional F H.submodule := Module.finite_of_finrank_pos hHpos
  have hsup : (K₁.submodule.comap H.submodule.subtype ⊔
      K₂.submodule.comap H.submodule.subtype).map H.submodule.subtype = (K₁ ⊔ K₂).submodule := by
    rw [Submodule.map_sup, map_comap_subtype_eq h₁, map_comap_subtype_eq h₂,
      OrderIso.map_sup Projectivization.Subspace.submodule K₁ K₂]
  have hinf : (K₁.submodule.comap H.submodule.subtype ⊓
      K₂.submodule.comap H.submodule.subtype).map H.submodule.subtype = (K₁ ⊓ K₂).submodule := by
    rw [Submodule.map_inf _ Subtype.val_injective, map_comap_subtype_eq h₁,
      map_comap_subtype_eq h₂, Projectivization.Subspace.submodule_inf]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (K₁.submodule.comap H.submodule.subtype) (K₂.submodule.comap H.submodule.subtype)
  rw [finrank_comap_subtype_eq h₁, finrank_comap_subtype_eq h₂,
    ((K₁.submodule.comap H.submodule.subtype ⊔
      K₂.submodule.comap H.submodule.subtype).equivMapOfInjective
      H.submodule.subtype Subtype.val_injective).finrank_eq, hsup,
    ((K₁.submodule.comap H.submodule.subtype ⊓
      K₂.submodule.comap H.submodule.subtype).equivMapOfInjective
      H.submodule.subtype Subtype.val_injective).finrank_eq, hinf] at hsum
  exact hsum

private lemma mem_joinLine_swap {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {a b v : ℙ F V} (hv : v ∈ joinLine a b) (hva : v ≠ a) (hba : b ≠ a) :
    b ∈ joinLine a v := by
  have heq : joinLine a v = joinLine a b := subspace_eq_of_le_of_finrank_ge
    (by rw [finrank_submodule_joinLine_eq_two_iff.mpr hba.symm]; decide)
    (joinLine_le_iff.mpr ⟨mem_joinLine_left _ _, hv⟩)
    (by rw [finrank_submodule_joinLine_eq_two_iff.mpr hva.symm,
      finrank_submodule_joinLine_eq_two_iff.mpr hba.symm])
  exact heq ▸ mem_joinLine_right a b

end Helpers

namespace ArcSectionInternal

/-- Membership of `mk F z hz` in `joinLine (mk F x hx) (mk F y hy)` when `z = x - y` or
`z = y - x`. -/
theorem mk_diff_mem_joinLine {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {x y z : V} {hx : x ≠ 0} {hy : y ≠ 0} {hz : z ≠ 0} (h : z = x - y ∨ z = y - x) :
    Projectivization.mk F z hz ∈
      joinLine (Projectivization.mk F x hx) (Projectivization.mk F y hy) := by
  rw [← Projectivization.Subspace.mem_submodule_iff _ hz, submodule_joinLine,
    submodule_mk, submodule_mk]
  rcases h with rfl | rfl
  · exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))

end ArcSectionInternal

/-! ### Semi-Simplexes and Dimension API -/

section SemiSimplexDefs

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- A `k`-point semi-simplex in a projective subspace `H` is an indexed family of `k` projectively
independent points contained in `H`, spanning a `(k - 1)`-dimensional projective subspace. -/
def SemiSimplex (H : Projectivization.Subspace F V) (k : ℕ) (A : Fin k → ℙ F V) : Prop :=
  (∀ i, A i ∈ H) ∧ Independent A

/-- Definitional unfolding of `SemiSimplex`. -/
theorem semiSimplex_def (H : Projectivization.Subspace F V) (k : ℕ) (A : Fin k → ℙ F V) :
    SemiSimplex H k A = ((∀ i, A i ∈ H) ∧ Independent A) := by rfl

/-- Characterization of `SemiSimplex` by membership in `H` and projective independence. -/
@[simp, grind =]
theorem semiSimplex_iff {H : Projectivization.Subspace F V} {k : ℕ} {A : Fin k → ℙ F V} :
    SemiSimplex H k A ↔ (∀ i, A i ∈ H) ∧ Independent A := by rfl

/-- Pointwise containment in `H` extracted from `SemiSimplex`. -/
theorem SemiSimplex.mem {H : Projectivization.Subspace F V} {k : ℕ} {A : Fin k → ℙ F V}
    (hA : SemiSimplex H k A) (i : Fin k) : A i ∈ H := by exact hA.1 i

/-- Projective independence extracted from `SemiSimplex`. -/
theorem SemiSimplex.independent {H : Projectivization.Subspace F V} {k : ℕ} {A : Fin k → ℙ F V}
    (hA : SemiSimplex H k A) : Independent A := by exact hA.2

/-- Injectivity of the vertex family of a `SemiSimplex`. -/
theorem SemiSimplex.injective {H : Projectivization.Subspace F V} {k : ℕ} {A : Fin k → ℙ F V}
    (hA : SemiSimplex H k A) : Function.Injective A :=
  independent_injective hA.2

/-- A `k`-semi-simplex in `H` spans a subspace of `H` of vector `finrank = k` and projective
dimension `(k : ℤ) - 1`. -/
theorem semiSimplex_finrank {H : Projectivization.Subspace F V} {k : ℕ} {A : Fin k → ℙ F V}
    (hA : SemiSimplex H k A) :
    Projectivization.Subspace.span (Set.range A) ≤ H ∧
      Module.finrank F (Projectivization.Subspace.span (Set.range A)).submodule = k ∧
      projDim (Projectivization.Subspace.span (Set.range A)) = (k : ℤ) - 1 := by
  have hle : Projectivization.Subspace.span (Set.range A) ≤ H :=
    Projectivization.Subspace.span_le_subspace_iff.mpr (Set.range_subset_iff.mpr hA.1)
  have hfr : Module.finrank F (Projectivization.Subspace.span (Set.range A)).submodule = k := by
    rw [independent_finrank_span hA.2, Fintype.card_fin]
  exact ⟨hle, hfr, by rw [projDim_def, hfr]⟩

/-- On a projective line `H` (`Module.finrank F H.submodule = 2`), two distinct `1`-point
semi-simplexes `A, B` and a third distinct point `V₀ ∈ H` form three collinear points spanning `H`,
with `A, B` in perspective from `V₀`. -/
theorem semiSimplex_one_three_collinear {H : Projectivization.Subspace F V}
    (hH : Module.finrank F H.submodule = 2) {A B : Fin 1 → ℙ F V}
    (hA : SemiSimplex H 1 A) (hB : SemiSimplex H 1 B) (hAB : A 0 ≠ B 0)
    {V₀ : ℙ F V} (hV₀ : V₀ ∈ H) (hV₀A : V₀ ≠ A 0) (hV₀B : V₀ ≠ B 0) :
    joinLine (A 0) (B 0) = H ∧
      InPerspectiveFromPoint A B V₀ ∧
      (by classical exact ({A 0, B 0, V₀} : Finset (ℙ F V)).card = 3) ∧
      ∀ p, p ∈ ({A 0, B 0, V₀} : Set (ℙ F V)) → p ∈ joinLine (A 0) (B 0) := by
  have hLH : joinLine (A 0) (B 0) ≤ H := joinLine_le_iff.mpr ⟨hA.1 0, hB.1 0⟩
  have hL2 : Module.finrank F (joinLine (A 0) (B 0)).submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr hAB
  have hLH_eq : joinLine (A 0) (B 0) = H :=
    subspace_eq_of_le_of_finrank_ge (by omega) hLH (by omega)
  refine ⟨hLH_eq, inPerspectiveFromPoint_iff.mpr fun i ↦ ?_, ?_, fun p hp ↦ ?_⟩
  · fin_cases i; exact hLH_eq.symm ▸ hV₀
  · classical
    rw [Finset.card_insert_of_notMem, Finset.card_pair hV₀B.symm]
    simp [hAB, hV₀A.symm]
  · rcases hp with rfl | rfl | rfl
    · exact mem_joinLine_left _ _
    · exact mem_joinLine_right _ _
    · exact hLH_eq.symm ▸ hV₀

/-- For `n = 2` (`Σ_2`, a projective plane `H`), two `2`-semi-simplexes `A, B` spanning distinct
lines `L₁ ≠ L₂` in perspective from a vertex `V₀ ∉ range A ∪ range B` determine a unique line
intersection `C₃ ∈ L₁ ⊓ L₂` distinct from `A 0, A 1, B 0, B 1, V₀`, yielding `6` distinct points of
a complete quadrilateral in `H`. -/
theorem semiSimplex_two_complete_quadrilateral {H : Projectivization.Subspace F V}
    (hH : Module.finrank F H.submodule = 3) {A B : Fin 2 → ℙ F V}
    (hA : SemiSimplex H 2 A) (hB : SemiSimplex H 2 B)
    (hLne : Projectivization.Subspace.span (Set.range A) ≠
      Projectivization.Subspace.span (Set.range B))
    (hdisj : ∀ i j, A i ≠ B j) {V₀ : ℙ F V} (hV0A : V₀ ∉ Set.range A)
    (hV0B : V₀ ∉ Set.range B) (hpersp : InPerspectiveFromPoint A B V₀) :
    ∃! C₃ : ℙ F V, C₃ ∈ Projectivization.Subspace.span (Set.range A) ⊓
        Projectivization.Subspace.span (Set.range B) ∧
      C₃ ∈ H ∧ C₃ ∉ Set.range A ∧ C₃ ∉ Set.range B ∧ C₃ ≠ V₀ ∧
      (by classical exact ({A 0, A 1, B 0, B 1, V₀, C₃} : Finset (ℙ F V)).card = 6) := by
  classical
  let L₁ := Projectivization.Subspace.span (Set.range A)
  let L₂ := Projectivization.Subspace.span (Set.range B)
  obtain ⟨hL₁H, hfr₁, _⟩ := semiSimplex_finrank hA
  obtain ⟨hL₂H, hfr₂, _⟩ := semiSimplex_finrank hB
  have h1 : Module.finrank F L₁.submodule = 2 := hfr₁
  have h2 : Module.finrank F L₂.submodule = 2 := hfr₂
  have hfin : FiniteDimensional F H.submodule := Module.finite_of_finrank_pos (by omega)
  have hlt : L₁ < L₁ ⊔ L₂ := lt_of_le_of_ne le_sup_left fun (h : L₁ = L₁ ⊔ L₂) ↦ hLne <|
    (subspace_eq_of_le_of_finrank_ge (by rw [h1]; decide)
      ((le_sup_right : L₂ ≤ L₁ ⊔ L₂).trans (Eq.le h.symm)) (by rw [h1, h2])).symm
  have hfinSup : FiniteDimensional F (L₁ ⊔ L₂).submodule :=
    FiniteDimensional.of_injective (Submodule.inclusion
      (Projectivization.Subspace.submodule.monotone (sup_le hL₁H hL₂H)))
      (Submodule.inclusion_injective _)
  have hsup_fr : Module.finrank F H.submodule ≤ Module.finrank F (L₁ ⊔ L₂).submodule := by
    have := Submodule.finrank_lt_finrank_of_lt (Projectivization.Subspace.submodule.strictMono hlt)
    omega
  have hsup_eq : L₁ ⊔ L₂ = H :=
    subspace_eq_of_le_of_finrank_ge (by omega) (sup_le hL₁H hL₂H) hsup_fr
  have hgr := grassmann_finrank_of_le (by omega : 0 < Module.finrank F H.submodule) hL₁H hL₂H
  change Module.finrank F (L₁ ⊔ L₂).submodule + Module.finrank F (L₁ ⊓ L₂).submodule =
    Module.finrank F L₁.submodule + Module.finrank F L₂.submodule at hgr
  rw [hsup_eq, hH, h1, h2] at hgr
  have hinf1 : Module.finrank F (L₁ ⊓ L₂).submodule = 1 := by omega
  have hne0 : (L₁ ⊓ L₂).submodule ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hinf1; omega
  obtain ⟨v₃, hv₃, hv₃0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne0
  let C₃ := Projectivization.mk F v₃ hv₃0
  have hC₃ : C₃ ∈ L₁ ⊓ L₂ := (Projectivization.Subspace.mem_submodule_iff _ hv₃0).mp hv₃
  have hfinInf : FiniteDimensional F (L₁ ⊓ L₂).submodule :=
    FiniteDimensional.of_injective (Submodule.inclusion
      (Projectivization.Subspace.submodule.monotone
        ((subspace_inf_le_left L₁ L₂).trans hL₁H)))
      (Submodule.inclusion_injective _)
  have hC₃_uniq : ∀ q : ℙ F V, q ∈ L₁ ⊓ L₂ → q = C₃ := fun q hq ↦ by
    by_contra hne
    have hle : joinLine q C₃ ≤ L₁ ⊓ L₂ := joinLine_le_iff.mpr ⟨hq, hC₃⟩
    have hq2 : Module.finrank F (joinLine q C₃).submodule = 2 :=
      finrank_submodule_joinLine_eq_two_iff.mpr hne
    have := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hle)
    omega
  have hA_not_L₂ : ∀ i, A i ∉ L₂ := fun i hi ↦ by
    have hL₁_join : ∀ x y : Fin 2, x ≠ y → L₁ = joinLine (A x) (A y) := fun x y hxy ↦ by
      refine Projectivization.Subspace.submodule.injective ?_
      rw [submodule_joinLine, Projectivization.Subspace.submodule_span, iSup_range]
      apply le_antisymm
      · refine iSup_le fun k ↦ ?_
        fin_cases k <;> fin_cases x <;> fin_cases y <;> try exact absurd rfl hxy
        all_goals first | exact le_sup_left | exact le_sup_right
      · exact sup_le (le_iSup (fun k ↦ (A k).submodule) x) (le_iSup (fun k ↦ (A k).submodule) y)
    have hp := inPerspectiveFromPoint_iff.mp hpersp
    have hV_L₂ : V₀ ∈ L₂ := joinLine_le_iff.mpr
      ⟨hi, Projectivization.Subspace.subset_span (Set.range B) ⟨i, rfl⟩⟩ (hp i)
    have hA_other : ∀ j : Fin 2, j ≠ i → A j ∈ L₂ := fun j _ ↦ by
      have h := hp j; rw [joinLine_comm] at h
      have hmem := mem_joinLine_swap h (fun he ↦ hV0B ⟨j, he.symm⟩) (hdisj j j)
      rw [joinLine_comm] at hmem
      exact joinLine_le_iff.mpr
        ⟨hV_L₂, Projectivization.Subspace.subset_span (Set.range B) ⟨j, rfl⟩⟩ hmem
    fin_cases i
    · have hle : L₁ ≤ L₂ := (hL₁_join 0 1 (by decide)).le.trans
        (joinLine_le_iff.mpr ⟨hi, hA_other 1 (by decide)⟩)
      exact hLne (subspace_eq_of_le_of_finrank_ge (by omega) hle (by rw [h1, h2]))
    · have hle : L₁ ≤ L₂ := (hL₁_join 1 0 (by decide)).le.trans
        (joinLine_le_iff.mpr ⟨hi, hA_other 0 (by decide)⟩)
      exact hLne (subspace_eq_of_le_of_finrank_ge (by omega) hle (by rw [h1, h2]))
  have hB_not_L₁ : ∀ j, B j ∉ L₁ := fun j hj ↦ by
    have hp := inPerspectiveFromPoint_iff.mp hpersp
    have hV_L₁ : V₀ ∈ L₁ := joinLine_le_iff.mpr
      ⟨Projectivization.Subspace.subset_span (Set.range A) ⟨j, rfl⟩, hj⟩ (hp j)
    have hB_other : ∀ i : Fin 2, i ≠ j → B i ∈ L₁ := fun i _ ↦
      joinLine_le_iff.mpr
        ⟨Projectivization.Subspace.subset_span (Set.range A) ⟨i, rfl⟩, hV_L₁⟩
        (mem_joinLine_swap (hp i) (fun he ↦ hV0A ⟨i, he.symm⟩) (hdisj i i).symm)
    have hle : L₂ ≤ L₁ := Projectivization.Subspace.span_le_subspace_iff.mpr <| by
      rintro _ ⟨i, rfl⟩; by_cases hij : i = j <;> [exact hij ▸ hj; exact hB_other i hij]
    exact hLne (subspace_eq_of_le_of_finrank_ge (by omega) hle (by rw [h1, h2])).symm
  have hC₃A : C₃ ∉ Set.range A := by rintro ⟨i, hi⟩; exact hA_not_L₂ i (hi ▸ hC₃.2)
  have hC₃B : C₃ ∉ Set.range B := by rintro ⟨j, hj⟩; exact hB_not_L₁ j (hj ▸ hC₃.1)
  have hC₃V : C₃ ≠ V₀ := fun heq ↦ by
    have hp := inPerspectiveFromPoint_iff.mp hpersp
    rw [heq] at hC₃
    have hle : L₂ ≤ L₁ := Projectivization.Subspace.span_le_subspace_iff.mpr <| by
      rintro _ ⟨i, rfl⟩
      exact joinLine_le_iff.mpr
        ⟨Projectivization.Subspace.subset_span (Set.range A) ⟨i, rfl⟩, hC₃.1⟩
        (mem_joinLine_swap (hp i) (fun he ↦ hV0A ⟨i, he.symm⟩) (hdisj i i).symm)
    exact hLne (subspace_eq_of_le_of_finrank_ge (by omega) hle (by rw [h1, h2])).symm
  have hA01 : A 0 ≠ A 1 := hA.injective.ne (by decide)
  have hB01 : B 0 ≠ B 1 := hB.injective.ne (by decide)
  refine ⟨C₃, ⟨hC₃, hL₁H hC₃.1, hC₃A, hC₃B, hC₃V, ?_⟩, fun q hq ↦ hC₃_uniq q hq.1⟩
  have hn1 : A 0 ∉ ({A 1, B 0, B 1, V₀, C₃} : Finset (ℙ F V)) := fun h ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h
    · exact hA01 h
    · exact hdisj 0 0 h
    · exact hdisj 0 1 h
    · exact hV0A ⟨0, h⟩
    · exact hC₃A ⟨0, h⟩
  have hn2 : A 1 ∉ ({B 0, B 1, V₀, C₃} : Finset (ℙ F V)) := fun h ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hdisj 1 0 h
    · exact hdisj 1 1 h
    · exact hV0A ⟨1, h⟩
    · exact hC₃A ⟨1, h⟩
  have hn3 : B 0 ∉ ({B 1, V₀, C₃} : Finset (ℙ F V)) := fun h ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact hB01 h
    · exact hV0B ⟨0, h⟩
    · exact hC₃B ⟨0, h⟩
  have hn4 : B 1 ∉ ({V₀, C₃} : Finset (ℙ F V)) := fun h ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact hV0B ⟨1, h⟩
    · exact hC₃B ⟨1, h⟩
  have hn5 : V₀ ∉ ({C₃} : Finset (ℙ F V)) := by simp [hC₃V.symm]
  rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
    Finset.card_insert_of_notMem hn3, Finset.card_insert_of_notMem hn4,
    Finset.card_insert_of_notMem hn5, Finset.card_singleton]

/-- For `n = 3` (`Σ_3`), two non-coplanar triangles (`SemiSimplex H 3`) `A, B` (`P_A ≠ P_B`)
in perspective from `V₀ ∉ P_A ∪ P_B` span `H` together (`finrank (P_A ⊔ P_B) = 4`), intersect in
a line `P_A ⊓ P_B` (`finrank = 2`), and each pair of corresponding sides meets uniquely on
`P_A ⊓ P_B`. -/
theorem semiSimplex_three_noncoplanar_triangles {H : Projectivization.Subspace F V}
    (hH : Module.finrank F H.submodule = 4) {A B : Fin 3 → ℙ F V}
    (hA : SemiSimplex H 3 A) (hB : SemiSimplex H 3 B)
    (hPne : Projectivization.Subspace.span (Set.range A) ≠
      Projectivization.Subspace.span (Set.range B))
    {V₀ : ℙ F V} (hV0A : V₀ ∉ Projectivization.Subspace.span (Set.range A))
    (hV0B : V₀ ∉ Projectivization.Subspace.span (Set.range B))
    (hpersp : InPerspectiveFromPoint A B V₀) :
    let P_A := Projectivization.Subspace.span (Set.range A)
    let P_B := Projectivization.Subspace.span (Set.range B)
    Module.finrank F (P_A ⊔ P_B).submodule = 4 ∧
      Module.finrank F (P_A ⊓ P_B).submodule = 2 ∧
      ∀ i j : Fin 3, i ≠ j → ∃! q : ℙ F V,
        q ∈ joinLine (A i) (A j) ⊓ joinLine (B i) (B j) ∧ q ∈ P_A ⊓ P_B := by
  classical
  dsimp only
  let P_A := Projectivization.Subspace.span (Set.range A)
  let P_B := Projectivization.Subspace.span (Set.range B)
  obtain ⟨hAH, hfrA, _⟩ := semiSimplex_finrank hA
  obtain ⟨hBH, hfrB, _⟩ := semiSimplex_finrank hB
  have h1A : Module.finrank F P_A.submodule = 3 := hfrA
  have h1B : Module.finrank F P_B.submodule = 3 := hfrB
  have hfin : FiniteDimensional F H.submodule := Module.finite_of_finrank_pos (by omega)
  have hlt : P_A < P_A ⊔ P_B := lt_of_le_of_ne le_sup_left fun (h : P_A = P_A ⊔ P_B) ↦ hPne <|
    (subspace_eq_of_le_of_finrank_ge (by rw [h1A]; decide)
      ((le_sup_right : P_B ≤ P_A ⊔ P_B).trans (Eq.le h.symm)) (by rw [h1A, h1B])).symm
  have hfinSup : FiniteDimensional F (P_A ⊔ P_B).submodule :=
    FiniteDimensional.of_injective (Submodule.inclusion
      (Projectivization.Subspace.submodule.monotone (sup_le hAH hBH)))
      (Submodule.inclusion_injective _)
  have hsup_fr : Module.finrank F H.submodule ≤ Module.finrank F (P_A ⊔ P_B).submodule := by
    have := Submodule.finrank_lt_finrank_of_lt (Projectivization.Subspace.submodule.strictMono hlt)
    omega
  have hsup_eq : P_A ⊔ P_B = H :=
    subspace_eq_of_le_of_finrank_ge (by omega) (sup_le hAH hBH) hsup_fr
  have hgr := grassmann_finrank_of_le (by omega : 0 < Module.finrank F H.submodule) hAH hBH
  rw [hsup_eq, hH, h1A, h1B] at hgr
  refine ⟨by rw [hsup_eq, hH], by omega, fun i j hij ↦ ?_⟩
  have hpersp' := inPerspectiveFromPoint_iff.mp hpersp
  have hlift : ∀ k : Fin 3, ∃ (a b : V) (ha : a ≠ 0) (hb : b ≠ 0),
      Projectivization.mk F a ha = A k ∧ Projectivization.mk F b hb = B k ∧
      a - b = V₀.rep := fun k ↦ by
    have hk := hpersp' k
    rw [← (A k).mk_rep, ← (B k).mk_rep, ← V₀.mk_rep,
      ← Projectivization.Subspace.mem_submodule_iff _ V₀.rep_ne_zero,
      submodule_joinLine, submodule_mk, submodule_mk, Submodule.mem_sup] at hk
    obtain ⟨_, hu, _, hw, heq⟩ := hk
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hα : α ≠ 0 := fun h ↦ hV0B <| by
      rw [h, zero_smul, zero_add] at heq
      have hβ0 : β ≠ 0 := fun hβ ↦ V₀.rep_ne_zero (by rw [← heq, hβ, zero_smul])
      have hm : B k = V₀ := by
        rw [← (B k).mk_rep, ← V₀.mk_rep]
        exact (mk_eq_mk_iff' F (B k).rep V₀.rep (B k).rep_ne_zero V₀.rep_ne_zero).mpr
          ⟨β⁻¹, by rw [← heq, smul_smul, inv_mul_cancel₀ hβ0, one_smul]⟩
      exact hm ▸ Projectivization.Subspace.subset_span (Set.range B) ⟨k, rfl⟩
    have hβ : β ≠ 0 := fun h ↦ hV0A <| by
      rw [h, zero_smul, add_zero] at heq
      have hm : A k = V₀ := by
        rw [← (A k).mk_rep, ← V₀.mk_rep]
        exact (mk_eq_mk_iff' F (A k).rep V₀.rep (A k).rep_ne_zero V₀.rep_ne_zero).mpr
          ⟨α⁻¹, by rw [← heq, smul_smul, inv_mul_cancel₀ hα, one_smul]⟩
      exact hm ▸ Projectivization.Subspace.subset_span (Set.range A) ⟨k, rfl⟩
    exact ⟨α • (A k).rep, (-β) • (B k).rep, smul_ne_zero hα (A k).rep_ne_zero,
      smul_ne_zero (neg_ne_zero.mpr hβ) (B k).rep_ne_zero,
      by conv_rhs => rw [← (A k).mk_rep]
         exact (mk_eq_mk_iff' F _ _ _ (A k).rep_ne_zero).mpr ⟨α, rfl⟩,
      by conv_rhs => rw [← (B k).mk_rep]
         exact (mk_eq_mk_iff' F _ _ _ (B k).rep_ne_zero).mpr ⟨-β, rfl⟩,
      by rw [neg_smul, sub_neg_eq_add, heq]⟩
  choose a b ha hb hmkA hmkB heqv using hlift
  have hliA : LinearIndependent F a := by
    choose u hu using fun k ↦ exists_smul_eq_mk_rep F (a k) (ha k)
    have hrep : a = fun k ↦ (u k)⁻¹ • (A k).rep := by
      ext k; rw [← hmkA k, ← hu k, inv_smul_smul]
    rw [hrep]; exact (independent_iff.mp hA.2).units_smul fun k ↦ (u k)⁻¹
  have hdiff0 : a i - a j ≠ 0 := fun h0 ↦ hij <| by
    have hc := Fintype.linearIndependent_iff.mp hliA
      (fun k ↦ (if k = i then (1 : F) else 0) - (if k = j then 1 else 0))
      (by simp [sub_smul, Finset.sum_ite_eq', sub_eq_zero.mp h0]) i
    simp [hij] at hc
  let q := Projectivization.mk F (a i - a j) hdiff0
  have hqA : q ∈ joinLine (A i) (A j) := by
    rw [← hmkA i, ← hmkA j]; exact mk_diff_mem_joinLine (Or.inl rfl)
  have hqB : q ∈ joinLine (B i) (B j) := by
    have hdiffB : a i - a j = b i - b j := by
      have hi := heqv i; have hj := heqv j
      calc a i - a j = (b i + (a i - b i)) - (b j + (a j - b j)) := by simp only [add_sub_cancel]
        _ = (b i + V₀.rep) - (b j + V₀.rep) := by rw [hi, hj]
        _ = b i - b j := by abel
    rw [← hmkB i, ← hmkB j]; exact mk_diff_mem_joinLine (Or.inl hdiffB)
  have hqAB : q ∈ P_A ⊓ P_B :=
    ⟨joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span (Set.range A) ⟨i, rfl⟩,
        Projectivization.Subspace.subset_span (Set.range A) ⟨j, rfl⟩⟩ hqA,
      joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span (Set.range B) ⟨i, rfl⟩,
        Projectivization.Subspace.subset_span (Set.range B) ⟨j, rfl⟩⟩ hqB⟩
  refine ⟨q, ⟨⟨hqA, hqB⟩, hqAB⟩, fun q' ⟨⟨hq'A, hq'B⟩, _⟩ ↦ ?_⟩
  by_contra hqq'
  have hAi_ne_Aj : A i ≠ A j := hA.injective.ne hij
  have hleA : joinLine (A i) (A j) ≤ joinLine q q' := by
    have := subspace_eq_of_le_of_finrank_ge
      (by rw [finrank_submodule_joinLine_eq_two_iff.mpr hAi_ne_Aj]; decide)
      (joinLine_le_iff.mpr ⟨hqA, hq'A⟩)
      (by rw [finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm hqq'),
        finrank_submodule_joinLine_eq_two_iff.mpr hAi_ne_Aj])
    exact this.symm.le
  have hAi_PB : A i ∈ P_B := joinLine_le_iff.mpr
    ⟨joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span (Set.range B) ⟨i, rfl⟩,
        Projectivization.Subspace.subset_span (Set.range B) ⟨j, rfl⟩⟩ hqB,
      joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span (Set.range B) ⟨i, rfl⟩,
        Projectivization.Subspace.subset_span (Set.range B) ⟨j, rfl⟩⟩ hq'B⟩
    (hleA (mem_joinLine_left _ _))
  exact hV0B (joinLine_le_iff.mpr
    ⟨hAi_PB, Projectivization.Subspace.subset_span (Set.range B) ⟨i, rfl⟩⟩ (hpersp' i))

end SemiSimplexDefs

section SemiSimplexArc

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Arc realization of the `n = 2` complete quadrilateral: for a plane `H` (`IsHyperplane 3 H`)
and a `5`-arc `Γ : Fin 5 → ℙ F V` avoiding `H`, the two `2`-semi-simplexes `{(0, 2), (0, 3)}` and
`{(1, 2), (1, 3)}` span distinct lines in `H` perspective from `(0, 1)`, their edges meet uniquely
at `(2, 3)`, and the `6` points form a complete quadrilateral. -/
theorem semiSimplex_two_complete_quadrilateral_arc {H : Projectivization.Subspace F V}
    (hH : IsHyperplane 3 H) {Γ : Fin 5 → ℙ F V} (hΓ : IsArc 3 Γ) (hΓH : ∀ k, Γ k ∉ H) :
    let A : Fin 2 → ℙ F V := fun k ↦ hyperplaneSectionPoint H (Γ 0) (Γ ⟨k.1 + 2, by omega⟩)
    let B : Fin 2 → ℙ F V := fun k ↦ hyperplaneSectionPoint H (Γ 1) (Γ ⟨k.1 + 2, by omega⟩)
    let V₀ := hyperplaneSectionPoint H (Γ 0) (Γ 1)
    let C₃ := hyperplaneSectionPoint H (Γ 2) (Γ 3)
    SemiSimplex H 2 A ∧ SemiSimplex H 2 B ∧
      Projectivization.Subspace.span (Set.range A) ≠
        Projectivization.Subspace.span (Set.range B) ∧
      InPerspectiveFromPoint A B V₀ ∧
      C₃ ∈ Projectivization.Subspace.span (Set.range A) ⊓
        Projectivization.Subspace.span (Set.range B) ∧
      (by classical exact ({A 0, A 1, B 0, B 1, V₀, C₃} : Finset (ℙ F V)).card = 6) := by
  classical
  have hHq := hH.finrank_quotient_eq_one
  let A : Fin 2 → ℙ F V := fun k ↦ hyperplaneSectionPoint H (Γ 0) (Γ ⟨k.1 + 2, by omega⟩)
  let B : Fin 2 → ℙ F V := fun k ↦ hyperplaneSectionPoint H (Γ 1) (Γ ⟨k.1 + 2, by omega⟩)
  let V₀ := hyperplaneSectionPoint H (Γ 0) (Γ 1)
  let C₃ := hyperplaneSectionPoint H (Γ 2) (Γ 3)
  have hneq : ∀ {i j k l : Fin 5}, i ≠ j → k ≠ l → ({i, j} : Finset (Fin 5)) ≠ {k, l} →
      hyperplaneSectionPoint H (Γ i) (Γ j) ≠ hyperplaneSectionPoint H (Γ k) (Γ l) := by
    intro i j k l hij hkl hset heq
    exact hset ((hyperplaneSectionPoint_arc_eq_iff (n := 2) (by decide) hH hΓ hΓH hij hkl).mp heq)
  have hpair_ne : ∀ {a b c d : Fin 5},
      (a.1 ≠ c.1 ∧ a.1 ≠ d.1) ∨ (b.1 ≠ c.1 ∧ b.1 ≠ d.1) →
      ({a, b} : Finset (Fin 5)) ≠ {c, d} := fun {a b c d} hor heq ↦ by
    rcases hor with ⟨hac, had⟩ | ⟨hbc, hbd⟩
    · have ha : a ∈ ({c, d} : Finset (Fin 5)) := heq ▸ Finset.mem_insert_self a _
      rcases Finset.mem_insert.mp ha with ha' | ha'
      · exact hac (congrArg Fin.val ha')
      · exact had (congrArg Fin.val (Finset.mem_singleton.mp ha'))
    · have hb : b ∈ ({c, d} : Finset (Fin 5)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      rcases Finset.mem_insert.mp hb with hb' | hb'
      · exact hbc (congrArg Fin.val hb')
      · exact hbd (congrArg Fin.val (Finset.mem_singleton.mp hb'))
  have hA_ne : ∀ k : Fin 2, (0 : Fin 5) ≠ ⟨k.1 + 2, by omega⟩ :=
    fun k ↦ Fin.ne_of_val_ne (by change 0 ≠ k.1 + 2; omega)
  have hB_ne : ∀ k : Fin 2, (1 : Fin 5) ≠ ⟨k.1 + 2, by omega⟩ :=
    fun k ↦ Fin.ne_of_val_ne (by change 1 ≠ k.1 + 2; omega)
  have hA01 : A 0 ≠ A 1 :=
    hneq (hA_ne 0) (hA_ne 1) (hpair_ne (Or.inr ⟨by simp, by simp⟩))
  have hB01 : B 0 ≠ B 1 :=
    hneq (hB_ne 0) (hB_ne 1) (hpair_ne (Or.inr ⟨by simp, by simp⟩))
  have ind_pair : ∀ {p q : ℙ F V}, p ≠ q → Independent ![p, q] := fun {p q} hpq ↦ by
    apply independent_of_span_finrank_eq
    have hsp : Projectivization.Subspace.span (Set.range ![p, q]) = joinLine p q := by
      rw [joinLine_def]; congr 1; ext x; simp [or_comm]
    rw [hsp, finrank_submodule_joinLine_eq_two_iff.mpr hpq, Fintype.card_fin]
  have hA : SemiSimplex H 2 A := by
    refine ⟨fun k ↦ hyperplaneSectionPoint_mem_hyperplane hHq
      (hΓ.injective.ne (hA_ne k)) (hΓH 0), ?_⟩
    have hA_eq : A = ![A 0, A 1] := by ext k; fin_cases k <;> rfl
    rw [hA_eq]; exact ind_pair hA01
  have hB : SemiSimplex H 2 B := by
    refine ⟨fun k ↦ hyperplaneSectionPoint_mem_hyperplane hHq
      (hΓ.injective.ne (hB_ne k)) (hΓH 1), ?_⟩
    have hB_eq : B = ![B 0, B 1] := by ext k; fin_cases k <;> rfl
    rw [hB_eq]; exact ind_pair hB01
  have hABne : ∀ i j : Fin 2, A i ≠ B j := fun i j ↦
    hneq (hA_ne i) (hB_ne j) (hpair_ne (Or.inl ⟨by decide, by simp⟩))
  have hV0A : V₀ ∉ Set.range A := by
    rintro ⟨i, hi⟩
    exact hneq (by decide) (hA_ne i) (hpair_ne (Or.inr ⟨by simp, by simp⟩)) hi.symm
  have hV0B : V₀ ∉ Set.range B := by
    rintro ⟨i, hi⟩
    exact hneq (by decide) (hB_ne i) (hpair_ne (Or.inl ⟨by decide, by simp⟩)) hi.symm
  have hpersp : InPerspectiveFromPoint A B V₀ := inPerspectiveFromPoint_iff.mpr fun k ↦ by
    fin_cases k
    · have h2 := (hyperplaneSectionPoint_arc_collinear_triple (by decide) hH hΓ hΓH
        (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)).2.2.2
      rw [hyperplaneSectionPoint_comm hHq (hΓ.injective.ne (by decide)) (hΓH 2) (hΓH 1)] at h2
      exact mem_joinLine_swap h2 (hABne 0 0).symm (fun h ↦ hV0A ⟨0, h.symm⟩)
    · have h3 := (hyperplaneSectionPoint_arc_collinear_triple (by decide) hH hΓ hΓH
        (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide)).2.2.2
      rw [hyperplaneSectionPoint_comm hHq (hΓ.injective.ne (by decide)) (hΓH 3) (hΓH 0),
        hyperplaneSectionPoint_comm hHq (hΓ.injective.ne (by decide)) (hΓH 3) (hΓH 1)] at h3
      exact h3
  have hLne : Projectivization.Subspace.span (Set.range A) ≠
      Projectivization.Subspace.span (Set.range B) := by
    intro heq
    have hA_in : A 0 ∈ Projectivization.Subspace.span
        (Γ '' (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5))) := by
      have hB_le : Projectivization.Subspace.span (Set.range B) ≤
          Projectivization.Subspace.span (Γ '' (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5))) := by
        rw [Projectivization.Subspace.span_le_subspace_iff]; rintro _ ⟨k, rfl⟩
        fin_cases k
        · exact joinLine_le_iff.mpr
            ⟨Projectivization.Subspace.subset_span
                (Γ '' (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5))) ⟨1, by simp, rfl⟩,
              Projectivization.Subspace.subset_span
                (Γ '' (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5))) ⟨2, by simp, rfl⟩⟩
            (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne (hB_ne 0)) (hΓH 1))
        · exact joinLine_le_iff.mpr
            ⟨Projectivization.Subspace.subset_span
                (Γ '' (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5))) ⟨1, by simp, rfl⟩,
              Projectivization.Subspace.subset_span
                (Γ '' (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5))) ⟨3, by simp, rfl⟩⟩
            (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne (hB_ne 1)) (hΓH 1))
      exact hB_le (heq ▸ Projectivization.Subspace.subset_span (Set.range A) ⟨0, rfl⟩)
    have h20_le : joinLine (Γ 2) (A 0) ≤ Projectivization.Subspace.span
        (Γ '' (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5))) :=
      joinLine_le_iff.mpr
        ⟨Projectivization.Subspace.subset_span
          (Γ '' (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5))) ⟨2, by simp, rfl⟩, hA_in⟩
    have h20 := joinLine_right_hyperplaneSectionPoint hHq (hΓ.injective.ne (by decide))
      (hΓH 0) (hΓH 2)
    have h0_in : Γ 0 ∈ Projectivization.Subspace.span
        (Γ '' (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5))) :=
      h20_le (h20 ▸ mem_joinLine_left (Γ 0) (Γ 2))
    have hind4 := hΓ.independent_subset (S := {0, 1, 2, 3}) (by decide)
    exact (independent_iff.mp hind4).notMem_span_image
      (by simp : (⟨0, by simp⟩ : ({0, 1, 2, 3} : Finset (Fin 5))) ∉ {x | x.1 ≠ 0}) (by
        have : FiniteDimensional F V := hΓ.finiteDimensional
        have h0_in' : Projectivization.mk F (Γ 0).rep (Γ 0).rep_ne_zero ∈
            Projectivization.Subspace.span
              (Γ '' (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5))) := by
          rwa [(Γ 0).mk_rep]
        have hsp := (Projectivization.Subspace.mem_submodule_iff _ (Γ 0).rep_ne_zero).mpr h0_in'
        rw [Projectivization.Subspace.submodule_span_eq_span_rep] at hsp
        have hset : (Projectivization.rep ∘
            fun i : ({0, 1, 2, 3} : Finset (Fin 5)) ↦ Γ i.1) '' {x | x.1 ≠ 0} =
            Projectivization.rep '' (Γ '' (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5))) := by
          ext w; constructor
          · rintro ⟨⟨x, hx⟩, hx0, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact absurd rfl hx0
            · exact ⟨Γ 1, ⟨1, by simp, rfl⟩, rfl⟩
            · exact ⟨Γ 2, ⟨2, by simp, rfl⟩, rfl⟩
            · exact ⟨Γ 3, ⟨3, by simp, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact ⟨⟨1, by simp⟩, by decide, rfl⟩
            · exact ⟨⟨2, by simp⟩, by decide, rfl⟩
            · exact ⟨⟨3, by simp⟩, by decide, rfl⟩
        change (Projectivization.rep ∘
          fun i : ({0, 1, 2, 3} : Finset (Fin 5)) ↦ Γ i.1) ⟨0, by simp⟩ ∈ Submodule.span F _
        rw [hset]; exact hsp)
  obtain ⟨C', hC'spec, hC'uniq⟩ :=
    semiSimplex_two_complete_quadrilateral hH.finrank_submodule hA hB hLne hABne hV0A hV0B hpersp
  have hC3_mem : C₃ ∈ Projectivization.Subspace.span (Set.range A) ⊓
      Projectivization.Subspace.span (Set.range B) := by
    have h023 := (hyperplaneSectionPoint_arc_collinear_triple (by decide) hH hΓ hΓH
      (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide)).2.2.2
    have h123 := (hyperplaneSectionPoint_arc_collinear_triple (by decide) hH hΓ hΓH
      (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide)).2.2.2
    exact ⟨joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span (Set.range A) ⟨0, rfl⟩,
        Projectivization.Subspace.subset_span (Set.range A) ⟨1, rfl⟩⟩ h023,
      joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span (Set.range B) ⟨0, rfl⟩,
        Projectivization.Subspace.subset_span (Set.range B) ⟨1, rfl⟩⟩ h123⟩
  have hC3A : ∀ i : Fin 2, C₃ ≠ A i := fun i ↦ by
    fin_cases i
    · exact hneq (by decide) (hA_ne 0) (hpair_ne (Or.inr ⟨by simp, by simp⟩))
    · exact hneq (by decide) (hA_ne 1) (hpair_ne (Or.inl ⟨by simp, by simp⟩))
  have hC3B : ∀ i : Fin 2, C₃ ≠ B i := fun i ↦ by
    fin_cases i
    · exact hneq (by decide) (hB_ne 0) (hpair_ne (Or.inr ⟨by simp, by simp⟩))
    · exact hneq (by decide) (hB_ne 1) (hpair_ne (Or.inl ⟨by simp, by simp⟩))
  have hC3V : C₃ ≠ V₀ := hneq (by decide) (by decide) (by decide)
  have hC3_eq : C₃ = C' := hC'uniq C₃ ⟨hC3_mem,
    hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne (by decide)) (hΓH 2),
    by rintro ⟨i, hi⟩; exact (hC3A i).symm hi,
    by rintro ⟨i, hi⟩; exact (hC3B i).symm hi,
    hC3V, by
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hA01, hABne 0 0, hABne 0 1, fun h ↦ hV0A ⟨0, h⟩, (hC3A 0).symm⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hABne 1 0, hABne 1 1, fun h ↦ hV0A ⟨1, h⟩, (hC3A 1).symm⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hB01, fun h ↦ hV0B ⟨0, h⟩, (hC3B 0).symm⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hV0B ⟨1, h⟩, (hC3B 1).symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hC3V.symm),
        Finset.card_singleton]⟩
  exact ⟨hA, hB, hLne, hpersp, hC3_mem, by rw [← hC3_eq] at hC'spec; exact hC'spec.2.2.2.2.2⟩

end SemiSimplexArc

/-! ### Normalized Arc-Lift and Subspace Perspectivity Core -/

namespace ArcSectionInternal

/-- Normalized linear-functional lift of an `(n + 3)`-arc avoiding a hyperplane `H`: all arc
points lift to vectors evaluating to `1` under a functional with kernel `H.submodule`, and any
pairwise difference `v i - v j` projects to `hyperplaneSectionPoint H (Γ i) (Γ j)`. -/
theorem exists_normalized_arc_lift {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ k, Γ k ∉ H) :
    ∃ (φ : V →ₗ[F] F) (v : Fin (n + 3) → V) (hv0 : ∀ k, v k ≠ 0),
      LinearMap.ker φ = H.submodule ∧
      (∀ k, Projectivization.mk F (v k) (hv0 k) = Γ k) ∧
      (∀ k, φ (v k) = 1) ∧
      (∀ s : Finset (Fin (n + 3)), s.card ≤ n + 2 → LinearIndependent F (fun i : s ↦ v i.1)) ∧
      (∀ {i j : Fin (n + 3)}, i ≠ j →
        ∃ (hdiff : v i - v j ≠ 0),
          Projectivization.mk F (v i - v j) hdiff = hyperplaneSectionPoint H (Γ i) (Γ j)) := by
  have : FiniteDimensional F V := hΓ.finiteDimensional
  have hHq := hH.finrank_quotient_eq_one
  let e1 := LinearEquiv.ofFinrankEq (V ⧸ H.submodule) F (by rw [hHq, Module.finrank_self])
  let φ : V →ₗ[F] F := e1.toLinearMap.comp H.submodule.mkQ
  have hφ : LinearMap.ker φ = H.submodule := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      have hm : H.submodule.mkQ x = 0 := e1.injective (by simpa [φ] using h)
      exact (Submodule.Quotient.mk_eq_zero H.submodule).mp hm
    · intro hx
      change e1 (H.submodule.mkQ x) = 0
      rw [show H.submodule.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero H.submodule).mpr hx,
        map_zero]
  have hφ_ne : ∀ k, φ (Γ k).rep ≠ 0 := fun k h ↦ hΓH k
    ((Γ k).mk_rep ▸ (Projectivization.Subspace.mem_submodule_iff H (Γ k).rep_ne_zero).mp
      (hφ ▸ LinearMap.mem_ker.mpr h))
  let v : Fin (n + 3) → V := fun k ↦ (φ (Γ k).rep)⁻¹ • (Γ k).rep
  have hv0 : ∀ k, v k ≠ 0 := fun k ↦ smul_ne_zero (inv_ne_zero (hφ_ne k)) (Γ k).rep_ne_zero
  have hvmk : ∀ k, Projectivization.mk F (v k) (hv0 k) = Γ k := fun k ↦ by
    conv_rhs => rw [← (Γ k).mk_rep]
    exact (mk_eq_mk_iff' F (v k) (Γ k).rep (hv0 k) (Γ k).rep_ne_zero).mpr
      ⟨(φ (Γ k).rep)⁻¹, rfl⟩
  have hv1 : ∀ k, φ (v k) = 1 := fun k ↦ by
    dsimp only [v]; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hφ_ne k)]
  have hvli : ∀ s : Finset (Fin (n + 3)), s.card ≤ n + 2 →
      LinearIndependent F (fun i : s ↦ v i.1) := fun s hs ↦ by
    choose u hu using fun i : s ↦ exists_smul_eq_mk_rep F (v i.1) (hv0 i.1)
    have hrep : (fun i : s ↦ v i.1) = fun i : s ↦ (u i)⁻¹ • (Γ i.1).rep := by
      ext i; rw [← hvmk i.1, ← hu i, inv_smul_smul]
    rw [hrep]
    exact (independent_iff.mp (hΓ.independent_subset hs)).units_smul fun i ↦ (u i)⁻¹
  refine ⟨φ, v, hv0, hφ, hvmk, hv1, hvli, fun {i j} hij ↦ ?_⟩
  have hdiff : v i - v j ≠ 0 := fun h0 ↦ hij <| hΓ.injective <| by
    rw [← hvmk i, ← hvmk j]
    exact (mk_eq_mk_iff' F _ _ (hv0 i) (hv0 j)).mpr ⟨1, by simp [sub_eq_zero.mp h0]⟩
  refine ⟨hdiff, ?_⟩
  symm
  rw [hyperplaneSectionPoint_eq_iff hHq (hΓ.injective.ne hij) (hΓH i)]
  refine ⟨?_, ?_⟩
  · rw [← Projectivization.Subspace.mem_submodule_iff _ hdiff, submodule_joinLine,
      ← hvmk i, ← hvmk j, submodule_mk, submodule_mk]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · rw [← Projectivization.Subspace.mem_submodule_iff H hdiff, ← hφ, LinearMap.mem_ker, map_sub,
      hv1 i, hv1 j, sub_self]

/-- Linear independence of vertex differences `v j - v i₀` for `j ∈ s \ {i₀}` whenever
`s.card ≤ n + 2`. -/
theorem diff_linearIndependent_of_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} {v : Fin (n + 3) → V}
    (hvli : ∀ s : Finset (Fin (n + 3)), s.card ≤ n + 2 → LinearIndependent F (fun i : s ↦ v i.1))
    {s : Finset (Fin (n + 3))} (hs : s.card ≤ n + 2) {i₀ : Fin (n + 3)} (hi₀ : i₀ ∈ s) :
    LinearIndependent F (fun j : {j : Fin (n + 3) // j ∈ s ∧ j ≠ i₀} ↦ v j.1 - v i₀) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro g hg j
  let e : {x : s // x ≠ ⟨i₀, hi₀⟩} ≃ {j : Fin (n + 3) // j ∈ s ∧ j ≠ i₀} :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩,
      fun y ↦ ⟨⟨y.1, y.2.1⟩, fun h ↦ y.2.2 (congrArg Subtype.val h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let c : s → F := fun x ↦ if hx : x = ⟨i₀, hi₀⟩ then -(∑ k, g k) else g (e ⟨x, hx⟩)
  have hsum : ∑ x : s, c x • v x.1 = 0 := by
    have ht : (∑ x : {x : s // x ≠ ⟨i₀, hi₀⟩}, c x.1 • v x.1.1) =
        ∑ x : {x : s // x ≠ ⟨i₀, hi₀⟩}, g (e x) • v (e x).1 :=
      Finset.sum_congr rfl fun x _ ↦ by dsimp only [c, e]; rw [dite_eq_right x.2]; rfl
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun x : s ↦ c x • v x.1) ⟨i₀, hi₀⟩, ht,
      e.sum_comp (fun k ↦ g k • v k.1), show c ⟨i₀, hi₀⟩ = -(∑ k, g k) by simp [c], neg_smul,
      Finset.sum_smul, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    simpa [smul_sub] using hg
  have hne : (⟨j.1, j.2.1⟩ : s) ≠ ⟨i₀, hi₀⟩ := fun h ↦ j.2.2 (congrArg Subtype.val h)
  simpa [c, dite_eq_right hne, e] using Fintype.linearIndependent_iff.mp (hvli s hs) c hsum
    ⟨j.1, j.2.1⟩

end ArcSectionInternal

section ArcSubspaceCore

/-- Helper lemma on arc section subspaces for `S ⊆ Fin (n + 3)` (`4 ≤ S.card ≤ n + 2`) and two
distinct vertices `i, j ∈ S`: the remaining points `R = (S.erase i).erase j` generate two
`(S.card - 3)`-dimensional perspective semi-simplexes inside `span (Γ '' S) ⊓ H` whose edge meets
and subspace intersection equal `span (Γ '' R) ⊓ H`. -/
lemma arc_subspace_persp_core {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ k, Γ k ∉ H)
    {S : Finset (Fin (n + 3))} (hS4 : 4 ≤ S.card) (hSn : S.card ≤ n + 2)
    {i j : Fin (n + 3)} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    let R := (S.erase i).erase j
    let A : R → ℙ F V := fun r ↦ hyperplaneSectionPoint H (Γ i) (Γ r.1)
    let B : R → ℙ F V := fun r ↦ hyperplaneSectionPoint H (Γ j) (Γ r.1)
    let K_S := Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) ⊓ H
    let K_R := Projectivization.Subspace.span (Γ '' (R : Set (Fin (n + 3)))) ⊓ H
    let P_A := Projectivization.Subspace.span (Set.range A)
    let P_B := Projectivization.Subspace.span (Set.range B)
    (∀ r, A r ∈ K_S) ∧ (∀ r, B r ∈ K_S) ∧ hyperplaneSectionPoint H (Γ i) (Γ j) ∈ K_S ∧
      Independent A ∧ Independent B ∧
      P_A = Projectivization.Subspace.span (Γ '' (insert i R : Set (Fin (n + 3)))) ⊓ H ∧
      P_B = Projectivization.Subspace.span (Γ '' (insert j R : Set (Fin (n + 3)))) ⊓ H ∧
      Module.finrank F K_S.submodule = S.card - 1 ∧
      Module.finrank F P_A.submodule = S.card - 2 ∧
      Module.finrank F P_B.submodule = S.card - 2 ∧
      Module.finrank F K_R.submodule = S.card - 3 ∧
      P_A ≠ P_B ∧ P_A ≤ K_S ∧ P_B ≤ K_S ∧ P_A ⊓ P_B = K_R ∧
      (∀ a b, A a ≠ B b) ∧
      (∀ r : R, hyperplaneSectionPoint H (Γ i) (Γ j) ∈ joinLine (A r) (B r)) ∧
      (∀ r s : R, r ≠ s → hyperplaneSectionPoint H (Γ r.1) (Γ s.1) ∈
        joinLine (A r) (A s) ⊓ joinLine (B r) (B s)) ∧
      K_R = Projectivization.Subspace.span
        (pairSectionPoint H Γ '' (R.powersetCard 2 : Set (Finset (Fin (n + 3))))) := by
  classical
  dsimp only
  have : FiniteDimensional F V := hΓ.finiteDimensional
  have hHq := hH.finrank_quotient_eq_one
  obtain ⟨_, v, _, _, _, _, hvli, hvdiff⟩ := exists_normalized_arc_lift hH hΓ hΓH
  have hRcard : ((S.erase i).erase j).card = S.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
      Finset.card_erase_of_mem hi]; omega
  have hRne : ((S.erase i).erase j).Nonempty := Finset.card_pos.mp (by omega)
  have hRsub : (S.erase i).erase j ⊆ S :=
    Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hiR : i ∉ (S.erase i).erase j := fun h ↦ Finset.notMem_erase i S (Finset.erase_subset _ _ h)
  have hjR : j ∉ (S.erase i).erase j := Finset.notMem_erase j _
  have hr_ne_i : ∀ r : (S.erase i).erase j, i ≠ r.1 :=
    fun r ↦ (Finset.mem_erase.mp (Finset.erase_subset _ _ r.2)).1.symm
  have hr_ne_j : ∀ r : (S.erase i).erase j, j ≠ r.1 :=
    fun r ↦ (Finset.mem_erase.mp r.2).1.symm
  have star_ind : ∀ {c d : Fin (n + 3)}, c ∈ S → d ∈ S → c ≠ d →
      (∀ r : (S.erase i).erase j, r.1 ≠ c ∧ r.1 ≠ d) →
      Independent (fun r : (S.erase i).erase j ↦ hyperplaneSectionPoint H (Γ c) (Γ r.1)) := by
    intro c d hc hd hcd hrd
    let e : ((S.erase i).erase j) → {x : Fin (n + 3) // x ∈ S.erase d ∧ x ≠ c} := fun r ↦
      ⟨r.1, Finset.mem_erase.mpr ⟨(hrd r).2, hRsub r.2⟩, (hrd r).1⟩
    have he : Function.Injective e := fun a b h ↦
      Subtype.ext (congrArg (fun x : {x : Fin (n + 3) // x ∈ S.erase d ∧ x ≠ c} ↦ x.1) h)
    have hli := (diff_linearIndependent_of_le hvli ((Finset.card_erase_le).trans hSn)
      (Finset.mem_erase.mpr ⟨hcd, hc⟩)).comp e he
    have hli' : LinearIndependent F (fun r : (S.erase i).erase j ↦ v c - v r.1) := by
      convert hli.units_smul (fun _ ↦ (-1 : Fˣ)) using 1; ext r; simp [e, Units.smul_def]
    convert Independent.mk _ (fun r ↦ (hvdiff (hrd r).1.symm).choose) hli' using 1
    ext r; exact ((hvdiff (hrd r).1.symm).choose_spec).symm
  have star_span : ∀ {c : Fin (n + 3)}, c ∉ (S.erase i).erase j →
      Projectivization.Subspace.span
        (Set.range (fun r : (S.erase i).erase j ↦ hyperplaneSectionPoint H (Γ c) (Γ r.1))) =
      Projectivization.Subspace.span
        (Γ '' (↑(insert c ((S.erase i).erase j)) : Set (Fin (n + 3)))) ⊓ H := by
    intro c hc
    have hcard_c : (insert c ((S.erase i).erase j)).card = S.card - 2 + 1 := by
      rw [Finset.card_insert_of_notMem hc, hRcard]
    have hsec := section_subset_finrank (t := S.card - 2) (by omega) (by omega) hH hΓ hΓH hcard_c
    rw [(hsec.2.2.2.2 c (Finset.mem_insert_self _ _)).1]
    congr 1; ext p; simp only [Set.mem_range]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨⟨r.1, Finset.mem_insert_of_mem r.2, fun h ↦ by
        have hr' := r.2; rw [h] at hr'; exact hc hr'⟩, hr⟩,
      fun ⟨⟨x, hx, hxc⟩, hp⟩ ↦ ⟨⟨x, (Finset.mem_insert.mp hx).resolve_left hxc⟩, hp⟩⟩
  have hPA := star_span hiR; have hPB := star_span hjR
  have hiR_card : (insert i ((S.erase i).erase j)).card = S.card - 1 := by
    rw [Finset.card_insert_of_notMem hiR, hRcard]; omega
  have hjR_card : (insert j ((S.erase i).erase j)).card = S.card - 1 := by
    rw [Finset.card_insert_of_notMem hjR, hRcard]; omega
  have hsec_KS := section_subset_finrank (t := S.card - 1) (by omega) (by omega) hH hΓ hΓH
    (show S.card = S.card - 1 + 1 by omega)
  have hsec_PA := section_subset_finrank (t := S.card - 2) (by omega) (by omega) hH hΓ hΓH
    (show (insert i ((S.erase i).erase j)).card = S.card - 2 + 1 by omega)
  have hsec_PB := section_subset_finrank (t := S.card - 2) (by omega) (by omega) hH hΓ hΓH
    (show (insert j ((S.erase i).erase j)).card = S.card - 2 + 1 by omega)
  have hsec_KR := section_subset_finrank (t := S.card - 3) (by omega) (by omega) hH hΓ hΓH
    (show ((S.erase i).erase j).card = S.card - 3 + 1 by omega)
  have hPA_fr : Module.finrank F (Projectivization.Subspace.span
      (Set.range (fun r : (S.erase i).erase j ↦
        hyperplaneSectionPoint H (Γ i) (Γ r.1)))).submodule = S.card - 2 := by
    rw [hPA]; exact hsec_PA.2.2.1
  have hPB_fr : Module.finrank F (Projectivization.Subspace.span
      (Set.range (fun r : (S.erase i).erase j ↦
        hyperplaneSectionPoint H (Γ j) (Γ r.1)))).submodule = S.card - 2 := by
    rw [hPB]; exact hsec_PB.2.2.1
  have hPA_ne_PB : Projectivization.Subspace.span
      (Set.range (fun r : (S.erase i).erase j ↦ hyperplaneSectionPoint H (Γ i) (Γ r.1))) ≠
      Projectivization.Subspace.span
        (Set.range (fun r : (S.erase i).erase j ↦
          hyperplaneSectionPoint H (Γ j) (Γ r.1))) := fun heq ↦ by
    have hsp_eq : Projectivization.Subspace.span
          (Γ '' ((insert i ((S.erase i).erase j) : Finset _) : Set (Fin (n + 3)))) ⊓ H =
        Projectivization.Subspace.span
          (Γ '' ((insert j ((S.erase i).erase j) : Finset _) : Set (Fin (n + 3)))) ⊓ H :=
      hPA.symm.trans (heq.trans hPB)
    have hinj := section_subspace_injOn hn (k := S.card - 1) (by omega) (by omega) hH hΓ hΓH
      hiR_card hjR_card hsp_eq
    rcases Finset.mem_insert.mp (hinj ▸ Finset.mem_insert_self i _) with hij' | hiR' <;>
      [exact hij hij'; exact hiR hiR']
  have hmeet : Projectivization.Subspace.span
        (Set.range (fun r : (S.erase i).erase j ↦ hyperplaneSectionPoint H (Γ i) (Γ r.1))) ⊓
      Projectivization.Subspace.span
        (Set.range (fun r : (S.erase i).erase j ↦ hyperplaneSectionPoint H (Γ j) (Γ r.1))) =
      Projectivization.Subspace.span
        (Γ '' ((S.erase i).erase j : Set (Fin (n + 3)))) ⊓ H := by
    have hPA_le : Projectivization.Subspace.span
          (Γ '' ((S.erase i).erase j : Set (Fin (n + 3)))) ⊓ H ≤
        Projectivization.Subspace.span
          (Set.range (fun r : (S.erase i).erase j ↦ hyperplaneSectionPoint H (Γ i) (Γ r.1))) := by
      rw [hPA]
      exact subspace_le_inf ((subspace_inf_le_left _ _).trans
        (Projectivization.Subspace.span_le_span
          (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert i _)))))
        (subspace_inf_le_right _ _)
    have hPB_le : Projectivization.Subspace.span
          (Γ '' ((S.erase i).erase j : Set (Fin (n + 3)))) ⊓ H ≤
        Projectivization.Subspace.span
          (Set.range (fun r : (S.erase i).erase j ↦ hyperplaneSectionPoint H (Γ j) (Γ r.1))) := by
      rw [hPB]
      exact subspace_le_inf ((subspace_inf_le_left _ _).trans
        (Projectivization.Subspace.span_le_span
          (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert j _)))))
        (subspace_inf_le_right _ _)
    have hle_KR := subspace_le_inf hPA_le hPB_le
    have hlt_A : _ < Projectivization.Subspace.span
        (Set.range (fun r : (S.erase i).erase j ↦ hyperplaneSectionPoint H (Γ i) (Γ r.1))) :=
      lt_of_le_of_ne (subspace_inf_le_left _ _) fun heq ↦ hPA_ne_PB <|
        Projectivization.Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq
          (Projectivization.Subspace.submodule.monotone (heq ▸ (subspace_inf_le_right _ _)))
          (by rw [hPA_fr, hPB_fr]))
    have hfr_lt := Submodule.finrank_lt_finrank_of_lt
      (Projectivization.Subspace.submodule.strictMono hlt_A)
    have hle_fr := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hle_KR)
    exact (Projectivization.Subspace.submodule.injective
      (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle_KR)
        (by rw [hsec_KR.2.2.1]; rw [hPA_fr] at hfr_lt; omega))).symm
  have hmem_KS : ∀ {x y : Fin (n + 3)}, x ∈ S → y ∈ S → x ≠ y →
      hyperplaneSectionPoint H (Γ x) (Γ y) ∈
        Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) ⊓ H :=
    fun {x y} hx hy hxy ↦ ⟨joinLine_le_iff.mpr
        ⟨Projectivization.Subspace.subset_span (Γ '' _) ⟨x, hx, rfl⟩,
          Projectivization.Subspace.subset_span (Γ '' _) ⟨y, hy, rfl⟩⟩
        (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne hxy) (hΓH x)),
      hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne hxy) (hΓH x)⟩
  have hKR_pair : Projectivization.Subspace.span
        (Γ '' ((S.erase i).erase j : Set (Fin (n + 3)))) ⊓ H =
      Projectivization.Subspace.span (pairSectionPoint H Γ ''
        (((S.erase i).erase j).powersetCard 2 : Set (Finset (Fin (n + 3))))) := by
    rw [hsec_KR.2.2.2.1]; congr 1; ext p; constructor
    · rintro ⟨a, ha, b, hb, hab, rfl⟩
      exact ⟨{a, b}, Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩,
          Finset.card_pair hab⟩, pairSectionPoint_pair hHq hΓ.injective hΓH hab⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hsR, a, b, hab, rfl⟩ := by
        rw [Finset.mem_coe, Finset.mem_powersetCard, Finset.card_eq_two] at hs; exact hs
      exact ⟨a, hsR (by simp), b, hsR (by simp), hab,
        pairSectionPoint_pair hHq hΓ.injective hΓH hab⟩
  have hPA_le_KS : Projectivization.Subspace.span
        (Set.range (fun r : (S.erase i).erase j ↦ hyperplaneSectionPoint H (Γ i) (Γ r.1))) ≤
      Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) ⊓ H := by
    rw [hPA]
    exact subspace_le_inf ((subspace_inf_le_left _ _).trans (Projectivization.Subspace.span_le_span
      (Set.image_mono (Finset.coe_subset.mpr (Finset.insert_subset_iff.mpr ⟨hi, hRsub⟩)))))
      (subspace_inf_le_right _ _)
  have hPB_le_KS : Projectivization.Subspace.span
        (Set.range (fun r : (S.erase i).erase j ↦ hyperplaneSectionPoint H (Γ j) (Γ r.1))) ≤
      Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) ⊓ H := by
    rw [hPB]
    exact subspace_le_inf ((subspace_inf_le_left _ _).trans (Projectivization.Subspace.span_le_span
      (Set.image_mono (Finset.coe_subset.mpr (Finset.insert_subset_iff.mpr ⟨hj, hRsub⟩)))))
      (subspace_inf_le_right _ _)
  refine ⟨fun r ↦ hmem_KS hi (hRsub r.2) (hr_ne_i r),
    fun r ↦ hmem_KS hj (hRsub r.2) (hr_ne_j r), hmem_KS hi hj hij,
    star_ind hi hj hij (fun r ↦ ⟨(hr_ne_i r).symm, (hr_ne_j r).symm⟩),
    star_ind hj hi hij.symm (fun r ↦ ⟨(hr_ne_j r).symm, (hr_ne_i r).symm⟩),
    by simpa only [Finset.coe_insert] using hPA,
    by simpa only [Finset.coe_insert] using hPB,
    hsec_KS.2.2.1, hPA_fr, hPB_fr, hsec_KR.2.2.1, hPA_ne_PB, hPA_le_KS, hPB_le_KS,
    hmeet, fun a b heq ↦ ?_, fun r ↦ ?_, fun r s hrs ↦ ?_, hKR_pair⟩
  · have hp := (hyperplaneSectionPoint_arc_eq_iff hn hH hΓ hΓH (hr_ne_i a) (hr_ne_j b)).mp heq
    rcases Finset.mem_insert.mp (show i ∈ ({j, b.1} : Finset _) by rw [← hp]; simp) with h | h <;>
      [exact hij h; exact hr_ne_i b (Finset.mem_singleton.mp h)]
  · rw [← (hvdiff hij).choose_spec, ← (hvdiff (hr_ne_i r)).choose_spec,
      ← (hvdiff (hr_ne_j r)).choose_spec]
    exact mk_diff_mem_joinLine (Or.inl (by abel))
  · have hrs' : r.1 ≠ s.1 := fun h ↦ hrs (Subtype.ext h)
    refine ⟨?_, ?_⟩ <;> [change hyperplaneSectionPoint H (Γ r.1) (Γ s.1) ∈
        joinLine (hyperplaneSectionPoint H (Γ i) (Γ r.1))
          (hyperplaneSectionPoint H (Γ i) (Γ s.1));
      change hyperplaneSectionPoint H (Γ r.1) (Γ s.1) ∈
        joinLine (hyperplaneSectionPoint H (Γ j) (Γ r.1))
          (hyperplaneSectionPoint H (Γ j) (Γ s.1))]
    · rw [← (hvdiff hrs').choose_spec, ← (hvdiff (hr_ne_i r)).choose_spec,
        ← (hvdiff (hr_ne_i s)).choose_spec]
      exact mk_diff_mem_joinLine (Or.inr (by abel))
    · rw [← (hvdiff hrs').choose_spec, ← (hvdiff (hr_ne_j r)).choose_spec,
        ← (hvdiff (hr_ne_j s)).choose_spec]
      exact mk_diff_mem_joinLine (Or.inr (by abel))

end ArcSubspaceCore

end Papers.arxiv_2302_03243
