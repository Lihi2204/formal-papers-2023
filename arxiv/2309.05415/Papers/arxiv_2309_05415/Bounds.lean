module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, P. Niroomand, "On the
   Schur multipliers of Lie superalgebras of maximal class", arXiv:2309.05415v2,
   https://arxiv.org/abs/2309.05415v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05415/README.md.
-/

public import Papers.arxiv_2309_05415.BoundsBasic

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Free
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Nilpotent Bounds, Exact `H(1, 0) ⊕ A(p | q)` Multiplier, and Equality Case

This module proves the general nilpotent Schur multiplier upper bound (`theorem_1_12`), the
non-negativity of `s(L)` for non-abelian nilpotent Lie superalgebras, the exact computation for
`H(1, 0) ⊕ A(p | q)` and the `r + s = 1` equality characterization (`theorem_1_12_eq_iff`), plus
graded quotient and central-derived helper API for maximal-class bounds.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations
- `isGradedIdeal_lowerCentralSeries`, `lowerCentralSeries_quotient`, `isNilpotent_quotient`,
  `finrank_derivedSubmodule_quotient`, `finrank_quotientGrading_of_span_homogeneous`.
- `exists_homogeneous_center_derived_of_nilpotent`, `superWedge_derived_center_eq_zero`,
  `finrank_span_wedge_le_codim_ker_flip`, `isGradedIdeal_span_homogeneous_center`.
- `theorem_1_12`, `sInvariant_nonneg_of_nonabelian`: general upper bound and `0 ≤ s(L)`.
- `schurDim_heisenbergPlusAbelian`, `schurDim_specialHeisenberg`, `theorem_1_12_eq_iff`.

## Source correspondence
- `main.tex` (`arXiv:2309.05415v2`): Theorem `t1.12` and `s(L)`
  (L122-133).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2309_05415

open Superalgebra LieSuperalgebra
open scoped LieSuperalgebra

/-! ### Graded central series, quotients, and central-derived elements -/

section NilpotentQuotients

/-- The bracket of elements in submodules `A` and `B` lies in `bracketSubmodule ℒ A B`. -/
theorem bracket_mem_bracketSubmodule_of_mem {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {A B : Submodule R L} {a b : L} (ha : a ∈ A) (hb : b ∈ B) :
    LieSuperalgebra.bracket ℒ a b ∈ bracketSubmodule ℒ A B := by
  rw [bracketSubmodule_def]
  exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

/-- The bracket submodule `[A, B]` of two graded submodules is a graded submodule. -/
theorem isGradedSubmodule_bracketSubmodule {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {A B : Submodule R L} (hA : IsGradedSubmodule ℒ A) (hB : IsGradedSubmodule ℒ B) :
    IsGradedSubmodule ℒ (bracketSubmodule ℒ A B) := by
  intro i x hx
  rw [bracketSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    have hterm : ∀ {p q : ZMod 2} {u v : L}, u ∈ ℒ p → v ∈ ℒ q → u ∈ A → v ∈ B →
        proj ℒ i (LieSuperalgebra.bracket ℒ u v) ∈ bracketSubmodule ℒ A B := by
      intro p q u v hu hv huA hvB
      by_cases hpq : p + q = i
      · rw [proj_of_mem_same ℒ (hpq ▸ bracket_mem_grading hu hv)]
        exact bracket_mem_bracketSubmodule_of_mem huA hvB
      · rw [proj_of_mem_ne ℒ (bracket_mem_grading hu hv) hpq]
        exact zero_mem _
    rw [← proj_zero_add_proj_one ℒ a, ← proj_zero_add_proj_one ℒ b]
    simp only [map_add, LinearMap.add_apply]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
    · exact hterm (proj_mem ℒ 0 a) (proj_mem ℒ 0 b) (hA 0 a ha) (hB 0 b hb)
    · exact hterm (proj_mem ℒ 1 a) (proj_mem ℒ 0 b) (hA 1 a ha) (hB 0 b hb)
    · exact hterm (proj_mem ℒ 0 a) (proj_mem ℒ 1 b) (hA 0 a ha) (hB 1 b hb)
    · exact hterm (proj_mem ℒ 1 a) (proj_mem ℒ 1 b) (hA 1 a ha) (hB 1 b hb)
  | zero => simp [zero_mem]
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- Symmetry of membership in `[A, B]` for graded submodules `A` and `B`. -/
theorem bracket_mem_bracketSubmodule_symm {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {A B : Submodule R L} (hA : IsGradedSubmodule ℒ A) (hB : IsGradedSubmodule ℒ B)
    {a : L} (ha : a ∈ A) {b : L} (hb : b ∈ B) :
    LieSuperalgebra.bracket ℒ b a ∈ bracketSubmodule ℒ A B := by
  have hhom : ∀ {p q : ZMod 2} {u v : L}, u ∈ ℒ p → v ∈ ℒ q → u ∈ A → v ∈ B →
      LieSuperalgebra.bracket ℒ v u ∈ bracketSubmodule ℒ A B := fun {p q u v} hu hv huA hvB ↦ by
    rw [bracket_skew hv hu]
    have hm : LieSuperalgebra.bracket ℒ u v ∈ bracketSubmodule ℒ A B :=
      bracket_mem_bracketSubmodule_of_mem huA hvB
    rcases Int.units_eq_one_or (koszulSign q p) with h | h
    · simpa [h] using neg_mem hm
    · simpa [h] using hm
  rw [← proj_zero_add_proj_one ℒ a, ← proj_zero_add_proj_one ℒ b]
  simp only [map_add, LinearMap.add_apply]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
  · exact hhom (proj_mem ℒ 0 a) (proj_mem ℒ 0 b) (hA 0 a ha) (hB 0 b hb)
  · exact hhom (proj_mem ℒ 0 a) (proj_mem ℒ 1 b) (hA 0 a ha) (hB 1 b hb)
  · exact hhom (proj_mem ℒ 1 a) (proj_mem ℒ 0 b) (hA 1 a ha) (hB 0 b hb)
  · exact hhom (proj_mem ℒ 1 a) (proj_mem ℒ 1 b) (hA 1 a ha) (hB 1 b hb)

theorem isGradedIdeal_lowerCentralSeries {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] (n : ℕ)
    (hn : 1 ≤ n) :
    IsGradedIdeal ℒ (lowerCentralSeries ℒ n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [lowerCentralSeries_one]
    exact isGradedIdeal_top ℒ
  | succ m hm ih =>
    rw [lowerCentralSeries_add_one ℒ m hm, isGradedIdeal_iff]
    refine ⟨isGradedSubmodule_bracketSubmodule ih.isGradedSubmodule (fun _ _ _ ↦ trivial), ?_⟩
    intro x hx y
    rw [bracketSubmodule_def] at hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, ha, b, _, rfl⟩ := h
      have hterm : ∀ {p q : ZMod 2} {u v : L}, u ∈ ℒ p → v ∈ ℒ q →
          u ∈ lowerCentralSeries ℒ m →
          LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ u v) y ∈
            bracketSubmodule ℒ (lowerCentralSeries ℒ m) ⊤ := by
        intro p q u v hu hv huM
        rw [bracket_bracket_left ℒ y hu hv]
        refine sub_mem (bracket_mem_bracketSubmodule_of_mem huM trivial) ?_
        have huy : LieSuperalgebra.bracket ℒ u y ∈ lowerCentralSeries ℒ m :=
          ih.bracket_mem_left huM y
        have hmem := bracket_mem_bracketSubmodule_symm ih.isGradedSubmodule
          (fun _ _ _ ↦ trivial) huy (Submodule.mem_top (x := v))
        rcases Int.units_eq_one_or (koszulSign p q) with h | h <;> simpa [h] using hmem
      rw [← proj_zero_add_proj_one ℒ a, ← proj_zero_add_proj_one ℒ b]
      simp only [map_add, LinearMap.add_apply]
      refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
      · exact hterm (proj_mem ℒ 0 a) (proj_mem ℒ 0 b) (ih.isGradedSubmodule 0 a ha)
      · exact hterm (proj_mem ℒ 1 a) (proj_mem ℒ 0 b) (ih.isGradedSubmodule 1 a ha)
      · exact hterm (proj_mem ℒ 0 a) (proj_mem ℒ 1 b) (ih.isGradedSubmodule 0 a ha)
      · exact hterm (proj_mem ℒ 1 a) (proj_mem ℒ 1 b) (ih.isGradedSubmodule 1 a ha)
    | zero => simp [zero_mem]
    | add _ _ _ _ hx1 hx2 =>
      rw [map_add, LinearMap.add_apply]; exact add_mem hx1 hx2
    | smul r _ _ hx1 =>
      rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx1

theorem lowerCentralSeries_antitone {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    AntitoneOn (lowerCentralSeries ℒ) {n : ℕ | 1 ≤ n} := by
  intro a ha b hb hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ?_ (ih (le_trans ha hm))
    rw [lowerCentralSeries_add_one ℒ m (le_trans ha hm), bracketSubmodule_le_iff]
    intro x hx y _
    exact (isGradedIdeal_lowerCentralSeries ℒ m (le_trans ha hm)).bracket_mem_left hx y

/-- The derived submodule of a quotient Lie superalgebra `L / I` is the image of `L²`. -/
theorem derivedSubmodule_quotient {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    derivedSubmodule (quotientGrading ℒ I) = (derivedSubmodule ℒ).map I.mkQ := by
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI
  refine le_antisymm ?_ ?_
  · rw [derivedSubmodule_def, Submodule.span_le]
    rintro _ ⟨q₁, q₂, rfl⟩
    obtain ⟨x₁, hx₁⟩ := Submodule.mkQ_surjective I q₁
    obtain ⟨x₂, hx₂⟩ := Submodule.mkQ_surjective I q₂
    rw [← hx₁, ← hx₂, Submodule.mkQ_apply, Submodule.mkQ_apply,
      quotientLieSuperalgebra_bracket_mk]
    exact Submodule.mem_map_of_mem (bracket_mem_derivedSubmodule ℒ x₁ x₂)
  · rw [Submodule.map_le_iff_le_comap, derivedSubmodule_def, Submodule.span_le]
    rintro _ ⟨x₁, x₂, rfl⟩
    change Submodule.Quotient.mk (p := I) (LieSuperalgebra.bracket ℒ x₁ x₂) ∈
      derivedSubmodule (quotientGrading ℒ I)
    rw [← quotientLieSuperalgebra_bracket_mk ℒ hI x₁ x₂]
    exact bracket_mem_derivedSubmodule (quotientGrading ℒ I) _ _

/-- The lower central series of a quotient `L / I` is the image of the lower central series. -/
theorem lowerCentralSeries_quotient {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {I : Submodule R L} (hI : IsGradedIdeal ℒ I) (k : ℕ) (hk : 1 ≤ k) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    lowerCentralSeries (quotientGrading ℒ I) k = (lowerCentralSeries ℒ k).map I.mkQ := by
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI
  change lowerCentralSeries (quotientGrading ℒ I) k = (lowerCentralSeries ℒ k).map I.mkQ
  induction k, hk using Nat.le_induction with
  | base =>
    rw [lowerCentralSeries_one, lowerCentralSeries_one, Submodule.map_top,
      LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective I)]
  | succ m hm ih =>
    rw [lowerCentralSeries_add_one _ m hm, lowerCentralSeries_add_one ℒ m hm, ih]
    refine le_antisymm ?_ ?_
    · rw [bracketSubmodule_le_iff]
      rintro _ ⟨a, ha, rfl⟩ q _
      obtain ⟨b, hb⟩ := Submodule.mkQ_surjective I q
      rw [← hb, Submodule.mkQ_apply, Submodule.mkQ_apply, quotientLieSuperalgebra_bracket_mk]
      exact Submodule.mem_map_of_mem (bracket_mem_bracketSubmodule_of_mem ha trivial)
    · rw [Submodule.map_le_iff_le_comap, bracketSubmodule_le_iff]
      intro a ha b _
      change Submodule.Quotient.mk (p := I) (LieSuperalgebra.bracket ℒ a b) ∈
        bracketSubmodule (quotientGrading ℒ I) ((lowerCentralSeries ℒ m).map I.mkQ) ⊤
      rw [← quotientLieSuperalgebra_bracket_mk ℒ hI a b]
      exact bracket_mem_bracketSubmodule_of_mem (Submodule.mem_map_of_mem ha)
        (Submodule.mem_top (x := Submodule.Quotient.mk b))

/-- Any quotient of a nilpotent Lie superalgebra by a graded ideal is nilpotent. -/
theorem isNilpotent_quotient {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {I : Submodule R L} (hI : IsGradedIdeal ℒ I) (hnil : IsNilpotent ℒ) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    IsNilpotent (quotientGrading ℒ I) := by
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI
  obtain ⟨c, hc, hbot⟩ := isNilpotent_iff.mp hnil
  refine isNilpotent_iff.mpr ⟨c, hc, ?_⟩
  rw [lowerCentralSeries_quotient ℒ hI (c + 1) (by omega), hbot, Submodule.map_bot]

/-- Dimension formula `dim (L / I)² + dim I = dim L²` for a graded ideal `I ≤ L²`. -/
theorem finrank_derivedSubmodule_quotient {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] {I : Submodule K L}
    (hI : IsGradedIdeal ℒ I) (hIle : I ≤ derivedSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    Module.finrank K ↥(derivedSubmodule (quotientGrading ℒ I)) + Module.finrank K ↥I =
      Module.finrank K ↥(derivedSubmodule ℒ) := by
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI
  let f : ↥(derivedSubmodule ℒ) →ₗ[K] (L ⧸ I) := I.mkQ.comp (derivedSubmodule ℒ).subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = derivedSubmodule (quotientGrading ℒ I) := by
    rw [derivedSubmodule_quotient ℒ hI, LinearMap.range_comp, Submodule.range_subtype]
  have hker_eq : Module.finrank K ↥(LinearMap.ker f) = Module.finrank K ↥I := by
    refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      (((derivedSubmodule ℒ).subtype.comp (LinearMap.ker f).subtype).codRestrict I fun x ↦ by
        have hx := x.2
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
        exact hx)
      ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥I → L) h)),
       fun ⟨z, hz⟩ ↦ ⟨⟨⟨z, hIle hz⟩, by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hz⟩, rfl⟩⟩)
  rw [hrange, hker_eq] at hrk
  exact hrk

/-- Quotienting by a nonzero homogeneous span lowers that parity's dimension by `1`. -/
theorem finrank_quotientGrading_of_span_homogeneous {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] {i : ZMod 2} {z : L} (hz0 : z ≠ 0) (hzi : z ∈ ℒ i) :
    let I := Submodule.span K {z}
    (Module.finrank K ↥(quotientGrading ℒ I i) + 1 = Module.finrank K ↥(ℒ i)) ∧
      (∀ j : ZMod 2, j ≠ i → Module.finrank K ↥(quotientGrading ℒ I j) = Module.finrank K ↥(ℒ j))
    := by
  intro I
  have hsurj : ∀ k : ZMod 2, Function.Surjective
      ((I.mkQ.comp (ℒ k).subtype).codRestrict (quotientGrading ℒ I k) fun x ↦
        mem_quotientGrading_iff.mpr ⟨x.1, x.2, rfl⟩) := by
    intro k ⟨q, hq⟩
    obtain ⟨x, hx, rfl⟩ := mem_quotientGrading_iff.mp hq
    exact ⟨⟨x, hx⟩, rfl⟩
  have hk_eq : ∀ k : ZMod 2, Module.finrank K ↥(quotientGrading ℒ I k) +
      Module.finrank K ↥(LinearMap.ker ((I.mkQ.comp (ℒ k).subtype).codRestrict
        (quotientGrading ℒ I k) fun x ↦ mem_quotientGrading_iff.mpr ⟨x.1, x.2, rfl⟩)) =
      Module.finrank K ↥(ℒ k) := by
    intro k
    let g := (I.mkQ.comp (ℒ k).subtype).codRestrict (quotientGrading ℒ I k) fun x ↦
      mem_quotientGrading_iff.mpr ⟨x.1, x.2, rfl⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker g
    rwa [LinearMap.range_eq_top.mpr (hsurj k), finrank_top] at hrk
  refine ⟨?_, ?_⟩
  · have hk := hk_eq i
    have hker1 : Module.finrank K ↥(LinearMap.ker ((I.mkQ.comp (ℒ i).subtype).codRestrict
        (quotientGrading ℒ I i) fun x ↦ mem_quotientGrading_iff.mpr ⟨x.1, x.2, rfl⟩)) = 1 := by
      have hIle : I ≤ ℒ i := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzi)
      have heq := LinearEquiv.finrank_eq (LinearEquiv.ofBijective
          (((ℒ i).subtype.comp (LinearMap.ker ((I.mkQ.comp (ℒ i).subtype).codRestrict
            (quotientGrading ℒ I i) fun x ↦
              mem_quotientGrading_iff.mpr ⟨x.1, x.2, rfl⟩)).subtype).codRestrict I fun x ↦ by
            have hx := congrArg Subtype.val x.2
            change I.mkQ x.1.1 = 0 at hx
            rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx)
          ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥I → L) h)),
           fun ⟨w, hw⟩ ↦ ⟨⟨⟨w, hIle hw⟩, Subtype.ext <| by
            change I.mkQ w = 0
            rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]⟩, rfl⟩⟩)
      rw [heq]
      exact finrank_span_singleton hz0
    omega
  · intro j hji
    have hk := hk_eq j
    have hker0 : LinearMap.ker ((I.mkQ.comp (ℒ j).subtype).codRestrict
        (quotientGrading ℒ I j) fun x ↦ mem_quotientGrading_iff.mpr ⟨x.1, x.2, rfl⟩) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hmem : (x : L) ∈ I := by
        have hq := congrArg Subtype.val hx
        change I.mkQ x.1 = 0 at hq
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hxi : (x : L) ∈ ℒ i := hc ▸ Submodule.smul_mem _ c hzi
      have hne : j = i + 1 := by
        rcases eq_zero_or_eq_one i with rfl | rfl <;>
          rcases eq_zero_or_eq_one j with rfl | rfl <;>
          first | exact absurd rfl hji | decide
      exact (Submodule.mem_bot K).mpr (Subtype.ext (eq_zero_of_mem_of_mem_add_one ℒ hxi
        (hne ▸ x.2)))
    rw [hker0, finrank_bot, add_zero] at hk
    exact hk

/-- A nonzero nilpotent Lie superalgebra has a nonzero homogeneous element in `Z(L) ∩ L²`. -/
theorem exists_homogeneous_center_derived_of_nilpotent {K L : Type*} [Field K]
    [AddCommGroup L] [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] (hnil : IsNilpotent ℒ) (hder : derivedSubmodule ℒ ≠ ⊥) :
    ∃ (i : ZMod 2) (z : L), z ≠ 0 ∧ z ∈ ℒ i ∧ z ∈ centerSubmodule ℒ ∧
      z ∈ derivedSubmodule ℒ := by
  classical
  obtain ⟨c, hc1, hcbot⟩ := isNilpotent_iff.mp hnil
  have hc2 : 2 ≤ c := by
    by_contra hlt
    have hc_eq : c = 1 := by omega
    subst hc_eq
    rw [lowerCentralSeries_two] at hcbot
    exact hder hcbot
  have hex : ∃ k : ℕ, 2 ≤ k ∧ lowerCentralSeries ℒ (k + 1) = ⊥ := ⟨c, hc2, hcbot⟩
  let k₀ := Nat.find hex
  have hk₀_spec : 2 ≤ k₀ ∧ lowerCentralSeries ℒ (k₀ + 1) = ⊥ := Nat.find_spec hex
  have hk₀_ne : lowerCentralSeries ℒ k₀ ≠ ⊥ := by
    by_cases h2 : k₀ = 2
    · rwa [h2, lowerCentralSeries_two]
    · have hk₀_gt : 2 ≤ k₀ - 1 := by omega
      intro hbot
      have hle : k₀ ≤ k₀ - 1 := Nat.find_min' hex ⟨hk₀_gt, by rwa [Nat.sub_add_cancel (by omega)]⟩
      omega
  have hle_der : lowerCentralSeries ℒ k₀ ≤ derivedSubmodule ℒ := by
    rw [← lowerCentralSeries_two]
    exact lowerCentralSeries_antitone ℒ (show 1 ≤ 2 by decide)
      (le_trans (by decide : 1 ≤ 2) hk₀_spec.1) hk₀_spec.1
  have hle_ctr : lowerCentralSeries ℒ k₀ ≤ centerSubmodule ℒ := by
    intro x hx
    rw [mem_centerSubmodule_iff]
    intro y
    have hmem : LieSuperalgebra.bracket ℒ x y ∈ lowerCentralSeries ℒ (k₀ + 1) := by
      rw [lowerCentralSeries_add_one ℒ k₀ (by omega)]
      exact bracket_mem_bracketSubmodule_of_mem hx (Submodule.mem_top (x := y))
    rw [hk₀_spec.2, Submodule.mem_bot] at hmem
    exact hmem
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hk₀_ne
  have hgrad := (isGradedIdeal_lowerCentralSeries ℒ k₀ (by omega)).isGradedSubmodule
  have h01 : proj ℒ 0 w + proj ℒ 1 w = w := proj_zero_add_proj_one ℒ w
  by_cases hp0 : proj ℒ 0 w = 0
  · rw [hp0, zero_add] at h01
    have hp1 : proj ℒ 1 w ≠ 0 := fun h ↦ hw0 (h01 ▸ h)
    have hm := hgrad 1 w hw
    exact ⟨1, proj ℒ 1 w, hp1, proj_mem ℒ 1 w, hle_ctr hm, hle_der hm⟩
  · have hm := hgrad 0 w hw
    exact ⟨0, proj ℒ 0 w, hp0, proj_mem ℒ 0 w, hle_ctr hm, hle_der hm⟩

private lemma finrank_derivedSubmodule_lt_finrank_of_isNilpotent {K L : Type*} [Field K]
    [AddCommGroup L] [Module K L] [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] (hnil : IsNilpotent ℒ)
    (hd : 1 ≤ Module.finrank K ↥(derivedSubmodule ℒ)) :
    Module.finrank K ↥(derivedSubmodule ℒ) <
      Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1) := by
  rw [← finrank_eq_even_add_odd ℒ]
  have hle : Module.finrank K ↥(derivedSubmodule ℒ) ≤ Module.finrank K L :=
    Submodule.finrank_le _
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have htop : derivedSubmodule ℒ = ⊤ := Submodule.eq_top_of_finrank_eq heq
  have hlcs : ∀ k : ℕ, 1 ≤ k → lowerCentralSeries ℒ k = ⊤ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact lowerCentralSeries_one ℒ
    | succ m hm ih =>
      rw [lowerCentralSeries_add_one ℒ m hm, ih]
      have h2 : bracketSubmodule ℒ ⊤ ⊤ = derivedSubmodule ℒ := by
        rw [← lowerCentralSeries_two ℒ, lowerCentralSeries_add_one ℒ 1 le_rfl,
          lowerCentralSeries_one ℒ]
      rw [h2, htop]
  obtain ⟨c, hc, hbot⟩ := isNilpotent_iff.mp hnil
  rw [hlcs (c + 1) (by omega)] at hbot
  have hnt : Nontrivial L := by
    have : 0 < Module.finrank K L := by omega
    exact Module.finrank_pos_iff.mp this
  exact top_ne_bot hbot

/-- For a central element `z ∈ Z(L)` and derived element `w ∈ L²`, `w ∧ z = 0`. -/
theorem superWedge_derived_center_eq_zero {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {z : L} (hz : z ∈ centerSubmodule ℒ) {w : L} (hw : w ∈ derivedSubmodule ℒ) :
    superWedge ℒ w z = 0 := by
  have hctr : ∀ x : L, LieSuperalgebra.bracket ℒ x z = 0 := fun x ↦ by
    have hhom : ∀ {i : ZMod 2} {a : L}, a ∈ ℒ i → LieSuperalgebra.bracket ℒ a z = 0 := by
      intro i a ha
      rw [← proj_zero_add_proj_one ℒ z, map_add]
      have step : ∀ {j : ZMod 2} {b : L}, b ∈ ℒ j → b ∈ centerSubmodule ℒ →
          LieSuperalgebra.bracket ℒ a b = 0 := fun {j b} hb hbC ↦ by
        rw [bracket_skew ha hb, (mem_centerSubmodule_iff ℒ).mp hbC a, smul_zero, neg_zero]
      have hz0 := (isGradedIdeal_centerSubmodule ℒ).isGradedSubmodule 0 z hz
      have hz1 := (isGradedIdeal_centerSubmodule ℒ).isGradedSubmodule 1 z hz
      rw [step (proj_mem ℒ 0 z) hz0, step (proj_mem ℒ 1 z) hz1, add_zero]
    rw [← proj_zero_add_proj_one ℒ x, map_add, LinearMap.add_apply,
      hhom (proj_mem ℒ 0 x), hhom (proj_mem ℒ 1 x), add_zero]
  rw [derivedSubmodule_def] at hw
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, v, rfl⟩ := h
    have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j →
        superWedge ℒ (LieSuperalgebra.bracket ℒ a b) z = 0 := fun {i j a b} ha hb ↦ by
      rw [superWedge_jacobi ℒ z ha hb, hctr b, hctr a, map_zero, map_zero, smul_zero, sub_self]
    rw [← proj_zero_add_proj_one ℒ u, ← proj_zero_add_proj_one ℒ v]
    simp only [map_add, LinearMap.add_apply]
    rw [hhom (proj_mem ℒ 0 u) (proj_mem ℒ 0 v), hhom (proj_mem ℒ 1 u) (proj_mem ℒ 0 v),
      hhom (proj_mem ℒ 0 u) (proj_mem ℒ 1 v), hhom (proj_mem ℒ 1 u) (proj_mem ℒ 1 v)]
    simp only [add_zero]
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul r _ _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]

private lemma finrank_derivedSubmodule_eq_even_add_odd {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] :
    Module.finrank K ↥(derivedSubmodule ℒ) =
      Module.finrank K ↥(derivedSubmodule ℒ ⊓ ℒ 0) +
        Module.finrank K ↥(derivedSubmodule ℒ ⊓ ℒ 1) := by
  let _ := decompositionSubGrading ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  have h := finrank_eq_even_add_odd (subGrading ℒ (derivedSubmodule ℒ))
  have e0 : ↥(subGrading ℒ (derivedSubmodule ℒ) 0) ≃ₗ[K] ↥(derivedSubmodule ℒ ⊓ ℒ 0) :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, mem_subGrading_iff.mp x.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, mem_subGrading_iff.mpr y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have e1 : ↥(subGrading ℒ (derivedSubmodule ℒ) 1) ≃ₗ[K] ↥(derivedSubmodule ℒ ⊓ ℒ 1) :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, mem_subGrading_iff.mp x.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, mem_subGrading_iff.mpr y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rwa [e0.finrank_eq, e1.finrank_eq] at h

end NilpotentQuotients

/-! ### Theorem `t1.12` and `s(L) ≥ 0` (`main.tex:122-133`) -/

section Theorem112

private lemma two_dvd_nilpotent_num (N d : ℤ) : 2 ∣ (N + d - 2) * (N - d - 1) := by
  rcases Int.even_or_odd (N + d - 2) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (N - d - 1), by rw [hk]; ring⟩
  · have h2 : N - d - 1 = 2 * (N - k - 2) := by omega
    exact ⟨(N + d - 2) * (N - k - 2), by rw [h2]; ring⟩

/-- Dimension of `{x ∧ z}` equals `dim L - dim ker (· ∧ z)`. -/
theorem finrank_span_wedge_le_codim_ker_flip {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] (z : L) :
    Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ w ∈ Submodule.span K {z},
        u = superWedge ℒ x w}) =
      Module.finrank K L -
        Module.finrank K ↥(LinearMap.ker (LinearMap.flip (superWedge ℒ) z)) := by
  have heq : Submodule.span K {u | ∃ x : L, ∃ w ∈ Submodule.span K {z},
      u = superWedge ℒ x w} = LinearMap.range (LinearMap.flip (superWedge ℒ) z) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro u ⟨x, w, hw, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      exact ⟨c • x, by simp⟩
    · rintro u ⟨x, rfl⟩
      exact Submodule.subset_span ⟨x, z, Submodule.subset_span (Set.mem_singleton z), rfl⟩
  rw [heq]
  have hrk := LinearMap.finrank_range_add_finrank_ker (LinearMap.flip (superWedge ℒ) z)
  omega

/-- The span of a homogeneous central element is a graded ideal. -/
theorem isGradedIdeal_span_homogeneous_center {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {i : ZMod 2} {z : L} (hzi : z ∈ ℒ i) (hzC : z ∈ centerSubmodule ℒ) :
    IsGradedIdeal ℒ (Submodule.span K {z}) := by
  rw [isGradedIdeal_iff]
  refine ⟨fun j x hx ↦ ?_, fun x hx y ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    by_cases hji : j = i
    · rw [hji, proj_of_mem_same ℒ (Submodule.smul_mem _ c hzi)]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton z))
    · rw [proj_of_mem_ne ℒ (Submodule.smul_mem _ c hzi) (Ne.symm hji)]
      exact zero_mem _
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, LinearMap.smul_apply, (mem_centerSubmodule_iff ℒ).mp hzC y, smul_zero]
    exact zero_mem _

private lemma ker_beta_graded_split {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {z : L} (hz0 : z ≠ 0) (β : L →ₗ[K] L →ₗ[K] K)
    (hβ : ∀ x y : L, LieSuperalgebra.bracket ℒ x y = β x y • z)
    {r : ZMod 2} {u : L} (hu : u ∈ ℒ r) {w : L} (hw : β u w = 0) (k : ZMod 2) :
    β u (proj ℒ k w) = 0 := by
  have huw : LieSuperalgebra.bracket ℒ u w = 0 := by rw [hβ, hw, zero_smul]
  have hsum : LieSuperalgebra.bracket ℒ u (proj ℒ 0 w) +
      LieSuperalgebra.bracket ℒ u (proj ℒ 1 w) = 0 := by
    rw [← map_add, proj_zero_add_proj_one, huw]
  have hm0 := bracket_mem_grading hu (proj_mem ℒ 0 w)
  have hm1 := bracket_mem_grading hu (proj_mem ℒ 1 w)
  have hp := congrArg (proj ℒ (r + k)) hsum
  rw [map_add, map_zero] at hp
  have hzero : LieSuperalgebra.bracket ℒ u (proj ℒ k w) = 0 := by
    rcases eq_zero_or_eq_one k with rfl | rfl
    · rw [add_zero] at hp hm0
      rwa [proj_of_mem_same ℒ hm0, proj_of_mem_ne ℒ hm1 (by
        rcases eq_zero_or_eq_one r with rfl | rfl <;> decide), add_zero] at hp
    · rwa [proj_of_mem_ne ℒ hm0 (by
        rcases eq_zero_or_eq_one r with rfl | rfl <;> decide),
        proj_of_mem_same ℒ hm1, zero_add] at hp
  rw [hβ] at hzero
  exact (smul_eq_zero.mp hzero).resolve_right hz0

private lemma derived_one_dim_setup {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] (hnil : IsNilpotent ℒ)
    (hd : Module.finrank K ↥(derivedSubmodule ℒ) = 1) :
    ∃ (i : ZMod 2) (z : L) (β : L →ₗ[K] L →ₗ[K] K),
      z ≠ 0 ∧ z ∈ ℒ i ∧ z ∈ centerSubmodule ℒ ∧ z ∈ derivedSubmodule ℒ ∧
      (∀ x y : L, LieSuperalgebra.bracket ℒ x y = β x y • z) ∧
      Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ w ∈ Submodule.span K {z},
        u = superWedge ℒ x w}) ≤ 2 ∧
      (∀ y ∈ ℒ 1, β y y ≠ 0 →
        Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ w ∈ Submodule.span K {z},
          u = superWedge ℒ x w}) ≤ 1) := by
  have hne : derivedSubmodule ℒ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hd; omega
  obtain ⟨i, z, hz0, hzi, hzC, hzD⟩ :=
    exists_homogeneous_center_derived_of_nilpotent ℒ hnil hne
  have hI_der : Submodule.span K {z} = derivedSubmodule ℒ :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzD))
      (by rw [finrank_span_singleton hz0, hd])
  let e : K ≃ₗ[K] ↥(derivedSubmodule ℒ) :=
    LinearEquiv.ofBijective
      ((LinearMap.toSpanSingleton K L z).codRestrict (derivedSubmodule ℒ) fun c ↦
        Submodule.smul_mem _ c hzD)
      ⟨fun a b h ↦ by
        have h1 : a • z = b • z := congrArg Subtype.val h
        rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h1
        exact sub_eq_zero.mp (h1.resolve_right hz0),
       fun ⟨w, hw⟩ ↦ by
        rw [← hI_der] at hw
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        exact ⟨c, rfl⟩⟩
  let β : L →ₗ[K] L →ₗ[K] K :=
    LinearMap.mk₂ K (fun x y ↦ e.symm ⟨LieSuperalgebra.bracket ℒ x y,
        bracket_mem_derivedSubmodule ℒ x y⟩)
      (fun x₁ x₂ y ↦ by
        have h : (⟨LieSuperalgebra.bracket ℒ (x₁ + x₂) y,
              bracket_mem_derivedSubmodule ℒ (x₁ + x₂) y⟩ : ↥(derivedSubmodule ℒ)) =
            ⟨LieSuperalgebra.bracket ℒ x₁ y, bracket_mem_derivedSubmodule ℒ x₁ y⟩ +
              ⟨LieSuperalgebra.bracket ℒ x₂ y, bracket_mem_derivedSubmodule ℒ x₂ y⟩ :=
          Subtype.ext (by simp)
        rw [h, map_add])
      (fun c x y ↦ by
        have h : (⟨LieSuperalgebra.bracket ℒ (c • x) y,
              bracket_mem_derivedSubmodule ℒ (c • x) y⟩ : ↥(derivedSubmodule ℒ)) =
            c • ⟨LieSuperalgebra.bracket ℒ x y, bracket_mem_derivedSubmodule ℒ x y⟩ :=
          Subtype.ext (by simp)
        rw [h, map_smul])
      (fun x y₁ y₂ ↦ by
        have h : (⟨LieSuperalgebra.bracket ℒ x (y₁ + y₂),
              bracket_mem_derivedSubmodule ℒ x (y₁ + y₂)⟩ : ↥(derivedSubmodule ℒ)) =
            ⟨LieSuperalgebra.bracket ℒ x y₁, bracket_mem_derivedSubmodule ℒ x y₁⟩ +
              ⟨LieSuperalgebra.bracket ℒ x y₂, bracket_mem_derivedSubmodule ℒ x y₂⟩ :=
          Subtype.ext (by simp)
        rw [h, map_add])
      (fun c x y ↦ by
        have h : (⟨LieSuperalgebra.bracket ℒ x (c • y),
              bracket_mem_derivedSubmodule ℒ x (c • y)⟩ : ↥(derivedSubmodule ℒ)) =
            c • ⟨LieSuperalgebra.bracket ℒ x y, bracket_mem_derivedSubmodule ℒ x y⟩ :=
          Subtype.ext (by simp)
        rw [h, map_smul])
  have hβ : ∀ x y : L, LieSuperalgebra.bracket ℒ x y = β x y • z := fun x y ↦ by
    have h := congrArg (fun t : ↥(derivedSubmodule ℒ) ↦ (t : L))
      (e.apply_symm_apply ⟨LieSuperalgebra.bracket ℒ x y, bracket_mem_derivedSubmodule ℒ x y⟩)
    exact h.symm
  have hnz : ∃ (p q : ZMod 2) (a b : L), a ∈ ℒ p ∧ b ∈ ℒ q ∧ β a b ≠ 0 := by
    by_contra hall; push Not at hall
    refine hne (eq_bot_iff.mpr ?_)
    rw [derivedSubmodule_def, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot, hβ x y, ← proj_zero_add_proj_one ℒ x,
      ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply]
    rw [hall 0 0 _ _ (proj_mem ℒ 0 x) (proj_mem ℒ 0 y),
      hall 1 0 _ _ (proj_mem ℒ 1 x) (proj_mem ℒ 0 y),
      hall 0 1 _ _ (proj_mem ℒ 0 x) (proj_mem ℒ 1 y),
      hall 1 1 _ _ (proj_mem ℒ 1 x) (proj_mem ℒ 1 y)]
    simp
  obtain ⟨p, q, a₀, b, ha₀, hb, hβ0⟩ := hnz
  let a : L := (β a₀ b)⁻¹ • a₀
  have ha : a ∈ ℒ p := Submodule.smul_mem _ _ ha₀
  have hab : LieSuperalgebra.bracket ℒ a b = z := by
    rw [hβ a b, show β a b = (β a₀ b)⁻¹ * β a₀ b from by simp [a],
      inv_mul_cancel₀ hβ0, one_smul]
  let U₀ : Submodule K L := LinearMap.ker (β a) ⊓ LinearMap.ker (β b)
  have hU₀_codim : Module.finrank K L ≤ Module.finrank K ↥U₀ + 2 := by
    let T : L →ₗ[K] K × K := (β a).prod (β b)
    have hker : LinearMap.ker T = U₀ := by ext w; simp [T, U₀]
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    have hle : Module.finrank K ↥(LinearMap.range T) ≤ 2 := by
      simpa using Submodule.finrank_le (LinearMap.range T)
    rw [hker] at hrk; omega
  have hU₀_le : U₀ ≤ LinearMap.ker (LinearMap.flip (superWedge ℒ) z) := by
    intro w hw
    rw [LinearMap.mem_ker, LinearMap.flip_apply]
    have hzw : ∀ k : ZMod 2, superWedge ℒ (proj ℒ k w) z = 0 := fun k ↦ by
      have hpa := ker_beta_graded_split ℒ hz0 β hβ ha hw.1 k
      have hpb := ker_beta_graded_split ℒ hz0 β hβ hb hw.2 k
      have hzw0 : superWedge ℒ z (proj ℒ k w) = 0 := by
        rw [← hab, superWedge_jacobi ℒ (proj ℒ k w) ha hb, hβ a (proj ℒ k w),
          hβ b (proj ℒ k w), hpa, hpb, zero_smul, map_zero, map_zero, smul_zero, sub_self]
      rw [superWedge_skew ℒ (proj_mem ℒ k w) hzi, hzw0, smul_zero, neg_zero]
    rw [← proj_zero_add_proj_one ℒ w, map_add, LinearMap.add_apply, hzw 0, hzw 1, add_zero]
  have hWz2 : Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ w ∈ Submodule.span K {z},
      u = superWedge ℒ x w}) ≤ 2 := by
    rw [finrank_span_wedge_le_codim_ker_flip ℒ z]
    have := Submodule.finrank_mono hU₀_le; omega
  refine ⟨i, z, β, hz0, hzi, hzC, hzD, hβ, hWz2, fun y hy hyy ↦ ?_⟩
  let U₁ : Submodule K L := LinearMap.ker (β y)
  have hU₁_codim : Module.finrank K L ≤ Module.finrank K ↥U₁ + 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (β y)
    have hle : Module.finrank K ↥(LinearMap.range (β y)) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range (β y))
    change Module.finrank K ↥(LinearMap.range (β y)) + Module.finrank K ↥U₁ =
      Module.finrank K L at hrk
    omega
  have hU₁_le : U₁ ≤ LinearMap.ker (LinearMap.flip (superWedge ℒ) z) := by
    intro w hw
    rw [LinearMap.mem_ker, LinearMap.flip_apply]
    have hzw : ∀ k : ZMod 2, superWedge ℒ (proj ℒ k w) z = 0 := fun k ↦ by
      have hpy := ker_beta_graded_split ℒ hz0 β hβ hy hw k
      have hbr : superWedge ℒ (LieSuperalgebra.bracket ℒ y y) (proj ℒ k w) = 0 := by
        rw [superWedge_jacobi ℒ (proj ℒ k w) hy hy, hβ y (proj ℒ k w), hpy, zero_smul,
          map_zero, smul_zero, sub_self]
      rw [hβ y y, map_smul, LinearMap.smul_apply, smul_eq_zero] at hbr
      rw [superWedge_skew ℒ (proj_mem ℒ k w) hzi, hbr.resolve_left hyy, smul_zero, neg_zero]
    rw [← proj_zero_add_proj_one ℒ w, map_add, LinearMap.add_apply, hzw 0, hzw 1, add_zero]
  rw [finrank_span_wedge_le_codim_ker_flip ℒ z]
  have := Submodule.finrank_mono hU₁_le; omega

private lemma finrank_superExteriorSquare_le_of_homogeneous_center {K L : Type*} [Field K]
    [AddCommGroup L] [Module K L] [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {i : ZMod 2} {z : L} (hz0 : z ≠ 0) (hzi : z ∈ ℒ i) (hzC : z ∈ centerSubmodule ℒ) :
    let m : ℤ := (Module.finrank K ↥(ℒ 0) : ℤ)
    let n : ℤ := (Module.finrank K ↥(ℒ 1) : ℤ)
    (Module.finrank K (SuperExteriorSquare K ℒ) : ℤ) ≤
      ((m + n - 2) * (m + n - 1)) / 2 + n - (if i = 0 then 0 else 1) +
        (Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ w ∈ Submodule.span K {z},
          u = superWedge ℒ x w}) : ℤ) := by
  intro m n
  let I : Submodule K L := Submodule.span K {z}
  have hI_ideal := isGradedIdeal_span_homogeneous_center ℒ hzi hzC
  let _ := decompositionQuotientGrading ℒ hI_ideal.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI_ideal
  have hquot := finrank_superExteriorSquare_le_quotient_add ℒ hI_ideal
  dsimp only at hquot
  change Module.finrank K (SuperExteriorSquare K ℒ) ≤
    Module.finrank K (SuperExteriorSquare K (quotientGrading ℒ I)) +
      Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ w ∈ I, u = superWedge ℒ x w}) at hquot
  have hq_le := finrank_superExteriorSquare_le (quotientGrading ℒ I)
  have hdim_q := finrank_quotientGrading_of_span_homogeneous ℒ hz0 hzi
  dsimp only at hdim_q
  change (Module.finrank K ↥(quotientGrading ℒ I i) + 1 = Module.finrank K ↥(ℒ i)) ∧
    (∀ j : ZMod 2, j ≠ i →
      Module.finrank K ↥(quotientGrading ℒ I j) = Module.finrank K ↥(ℒ j)) at hdim_q
  rcases eq_zero_or_eq_one i with rfl | rfl
  · have hm0 : Module.finrank K ↥(quotientGrading ℒ I 0) = Module.finrank K ↥(ℒ 0) - 1 := by
      have := hdim_q.1; omega
    have hm1 : Module.finrank K ↥(quotientGrading ℒ I 1) = Module.finrank K ↥(ℒ 1) :=
      hdim_q.2 1 (by decide)
    have h1m : 1 ≤ Module.finrank K ↥(ℒ 0) := by have := hdim_q.1; omega
    rw [hm0, hm1] at hq_le
    have hcast : ((Module.finrank K ↥(ℒ 0) - 1 : ℕ) : ℤ) = m - 1 := by simp [m]; omega
    rw [hcast] at hq_le
    change (Module.finrank K (SuperExteriorSquare K (quotientGrading ℒ I)) : ℤ) ≤
      ((n + (m - 1)) ^ 2 + (n - (m - 1))) / 2 at hq_le
    have hid : (n + (m - 1)) ^ 2 + (n - (m - 1)) = (m + n - 2) * (m + n - 1) + 2 * n := by ring
    have hdiv : ((n + (m - 1)) ^ 2 + (n - (m - 1))) / 2 =
        ((m + n - 2) * (m + n - 1)) / 2 + n := by
      rw [hid, Int.add_ediv_of_dvd_right (dvd_mul_right 2 _),
        Int.mul_ediv_cancel_left _ (by decide)]
    simp only [↓reduceIte]
    dsimp only [I] at hquot hq_le
    omega
  · have hm0 : Module.finrank K ↥(quotientGrading ℒ I 0) = Module.finrank K ↥(ℒ 0) :=
      hdim_q.2 0 (by decide)
    have hm1 : Module.finrank K ↥(quotientGrading ℒ I 1) = Module.finrank K ↥(ℒ 1) - 1 := by
      have := hdim_q.1; omega
    have h1n : 1 ≤ Module.finrank K ↥(ℒ 1) := by have := hdim_q.1; omega
    rw [hm0, hm1] at hq_le
    have hcast : ((Module.finrank K ↥(ℒ 1) - 1 : ℕ) : ℤ) = n - 1 := by simp [n]; omega
    rw [hcast] at hq_le
    change (Module.finrank K (SuperExteriorSquare K (quotientGrading ℒ I)) : ℤ) ≤
      (((n - 1) + m) ^ 2 + ((n - 1) - m)) / 2 at hq_le
    have hid : ((n - 1) + m) ^ 2 + ((n - 1) - m) = (m + n - 2) * (m + n - 1) + 2 * (n - 1) := by
      ring
    have hdiv : (((n - 1) + m) ^ 2 + ((n - 1) - m)) / 2 =
        ((m + n - 2) * (m + n - 1)) / 2 + n - 1 := by
      rw [hid, Int.add_ediv_of_dvd_right (dvd_mul_right 2 _),
        Int.mul_ediv_cancel_left _ (by decide)]
      omega
    simp only [one_ne_zero, ↓reduceIte]
    dsimp only [I] at hquot hq_le
    omega

private lemma theorem_1_12_base {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] (hnil : IsNilpotent ℒ)
    (hd : Module.finrank K ↥(derivedSubmodule ℒ) = 1) :
    let m : ℤ := (Module.finrank K ↥(ℒ 0) : ℤ)
    let n : ℤ := (Module.finrank K ↥(ℒ 1) : ℤ)
    (schurDim ℒ : ℤ) ≤ ((m + n - 1) * (m + n - 2)) / 2 + n + 1 := by
  intro m n
  obtain ⟨i, z, _, hz0, hzi, hzC, _, _, hWz_le, _⟩ := derived_one_dim_setup ℒ hnil hd
  have hle := finrank_superExteriorSquare_le_of_homogeneous_center ℒ hz0 hzi hzC
  change (Module.finrank K (SuperExteriorSquare K ℒ) : ℤ) ≤
    ((m + n - 2) * (m + n - 1)) / 2 + n - (if i = 0 then 0 else 1) +
      (Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ w ∈ Submodule.span K {z},
        u = superWedge ℒ x w}) : ℤ) at hle
  have hsum := finrank_derivedSubmodule_add_schurDim ℒ
  rw [mul_comm (m + n - 1) (m + n - 2)]
  split_ifs at hle <;> omega

private lemma theorem_1_12_aux (K : Type*) [Field K] [Invertible (2 : K)] :
    ∀ (d : ℕ), 1 ≤ d → ∀ {L : Type*} [AddCommGroup L] [Module K L] [FiniteDimensional K L]
      (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ],
      IsNilpotent ℒ → Module.finrank K ↥(derivedSubmodule ℒ) = d →
      (schurDim ℒ : ℤ) ≤
        (((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) + (d : ℤ) - 2) *
          ((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) - (d : ℤ) - 1)) / 2 +
          (Module.finrank K ↥(ℒ 1) : ℤ) + 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd L _ _ _ ℒ _ _ hnil hder
    rcases eq_or_lt_of_le hd with rfl | hgt
    · have hb := theorem_1_12_base ℒ hnil hder
      dsimp only at hb
      have hnum : ((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) + (1 : ℕ) - 2) *
          ((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) - (1 : ℕ) - 1) =
          ((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) - 1) *
            ((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) - 2) := by
        push_cast; ring
      rw [hnum]; exact hb
    · have hne : derivedSubmodule ℒ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hder; omega
      obtain ⟨i, z, hz0, hzi, hzC, hzD⟩ :=
        exists_homogeneous_center_derived_of_nilpotent ℒ hnil hne
      let I : Submodule K L := Submodule.span K {z}
      have hI_ideal := isGradedIdeal_span_homogeneous_center ℒ hzi hzC
      have hI_der : I ≤ derivedSubmodule ℒ :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzD)
      have hder_le : derivedSubmodule ℒ ≤ LinearMap.ker (LinearMap.flip (superWedge ℒ) z) := by
        intro w hw; rw [LinearMap.mem_ker, LinearMap.flip_apply]
        exact superWedge_derived_center_eq_zero ℒ hzC hw
      have hWz_le : Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ w ∈ I,
          u = superWedge ℒ x w}) ≤
          Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1) - d := by
        rw [finrank_span_wedge_le_codim_ker_flip ℒ z, finrank_eq_even_add_odd ℒ, ← hder]
        have := Submodule.finrank_mono hder_le; omega
      let _ := decompositionQuotientGrading ℒ hI_ideal.isGradedSubmodule
      let _ := quotientLieSuperalgebra ℒ hI_ideal
      have hquot := finrank_superExteriorSquare_le_quotient_add ℒ hI_ideal
      dsimp only at hquot
      change Module.finrank K (SuperExteriorSquare K ℒ) ≤
        Module.finrank K (SuperExteriorSquare K (quotientGrading ℒ I)) +
          Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ w ∈ I, u = superWedge ℒ x w})
        at hquot
      have hsum := finrank_derivedSubmodule_add_schurDim ℒ
      have hq_sum := finrank_derivedSubmodule_add_schurDim (quotientGrading ℒ I)
      have hq_der : Module.finrank K ↥(derivedSubmodule (quotientGrading ℒ I)) = d - 1 := by
        have hfq := finrank_derivedSubmodule_quotient ℒ hI_ideal hI_der
        dsimp only at hfq
        change Module.finrank K ↥(derivedSubmodule (quotientGrading ℒ I)) +
          Module.finrank K ↥I = Module.finrank K ↥(derivedSubmodule ℒ) at hfq
        rw [show Module.finrank K ↥I = 1 from finrank_span_singleton hz0, hder] at hfq
        omega
      have hq_nil := isNilpotent_quotient ℒ hI_ideal hnil
      have hih := ih (d - 1) (by omega) (by omega) (quotientGrading ℒ I) hq_nil hq_der
      have hdim_q := finrank_quotientGrading_of_span_homogeneous ℒ hz0 hzi
      dsimp only at hdim_q
      change (Module.finrank K ↥(quotientGrading ℒ I i) + 1 = Module.finrank K ↥(ℒ i)) ∧
        (∀ j : ZMod 2, j ≠ i →
          Module.finrank K ↥(quotientGrading ℒ I j) = Module.finrank K ↥(ℒ j)) at hdim_q
      have hm_sum : Module.finrank K ↥(quotientGrading ℒ I 0) +
          Module.finrank K ↥(quotientGrading ℒ I 1) =
          Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1) - 1 := by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · have h0 := hdim_q.1; have h1 := hdim_q.2 1 (by decide); omega
        · have h0 := hdim_q.2 0 (by decide); have h1 := hdim_q.1; omega
      have hn_le : Module.finrank K ↥(quotientGrading ℒ I 1) ≤ Module.finrank K ↥(ℒ 1) := by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · exact (hdim_q.2 1 (by decide)).le
        · have := hdim_q.1; omega
      have hd_lt := finrank_derivedSubmodule_lt_finrank_of_isNilpotent ℒ hnil (by omega)
      set m : ℤ := (Module.finrank K ↥(ℒ 0) : ℤ)
      set n : ℤ := (Module.finrank K ↥(ℒ 1) : ℤ)
      set m' : ℤ := (Module.finrank K ↥(quotientGrading ℒ I 0) : ℤ)
      set n' : ℤ := (Module.finrank K ↥(quotientGrading ℒ I 1) : ℤ)
      have hmn' : m' + n' = m + n - 1 := by
        zify [show 1 ≤ Module.finrank K ↥(ℒ 0) + Module.finrank K ↥(ℒ 1) by omega] at hm_sum
        exact hm_sum
      have hd' : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
      rw [hmn', hd'] at hih
      have hid : (m + n + (d : ℤ) - 2) * (m + n - (d : ℤ) - 1) =
          (m + n - 1 + ((d : ℤ) - 1) - 2) * (m + n - 1 - ((d : ℤ) - 1) - 1) +
            2 * (m + n - (d : ℤ) - 1) := by ring
      have hdiv : ((m + n + (d : ℤ) - 2) * (m + n - (d : ℤ) - 1)) / 2 =
          ((m + n - 1 + ((d : ℤ) - 1) - 2) * (m + n - 1 - ((d : ℤ) - 1) - 1)) / 2 +
            (m + n - (d : ℤ) - 1) := by
        rw [hid, Int.add_ediv_of_dvd_right (dvd_mul_right 2 _),
          Int.mul_ediv_cancel_left _ (by decide)]
      omega

/-- Theorem `t1.12` (`main.tex:122-127`, Nayak [11, Theorem 5.1]): for a finite-dimensional
nilpotent Lie superalgebra `L` of superdimension `(m | n)` with `d = dim L² ≥ 1`,
`dim M(L) ≤ ((m + n + d - 2)(m + n - d - 1))/2 + n + 1`. -/
theorem theorem_1_12 {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] (hnil : IsNilpotent ℒ)
    (hd : 1 ≤ Module.finrank K ↥(derivedSubmodule ℒ)) :
    (schurDim ℒ : ℤ) ≤
      (((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) +
          (Module.finrank K ↥(derivedSubmodule ℒ) : ℤ) - 2) *
        ((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) -
          (Module.finrank K ↥(derivedSubmodule ℒ) : ℤ) - 1)) / 2 +
        (Module.finrank K ↥(ℒ 1) : ℤ) + 1 :=
  theorem_1_12_aux K (Module.finrank K ↥(derivedSubmodule ℒ)) hd ℒ hnil rfl

/-- Non-negativity of `s(L)` for non-abelian nilpotent Lie superalgebras (`main.tex:133`). -/
theorem sInvariant_nonneg_of_nonabelian {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] (hnil : IsNilpotent ℒ)
    (hd : 1 ≤ Module.finrank K ↥(derivedSubmodule ℒ)) :
    0 ≤ sInvariant ℒ := by
  rw [sInvariant_def]
  have h12 := theorem_1_12 ℒ hnil hd
  set m : ℤ := (Module.finrank K ↥(ℒ 0) : ℤ)
  set n : ℤ := (Module.finrank K ↥(ℒ 1) : ℤ)
  set d : ℤ := (Module.finrank K ↥(derivedSubmodule ℒ) : ℤ)
  have hd_le : ((m + n + d - 2) * (m + n - d - 1)) / 2 ≤ ((m + n - 2) * (m + n - 1)) / 2 := by
    have hmul : (m + n + d - 2) * (m + n - d - 1) ≤ (m + n - 2) * (m + n - 1) := by
      have hd1 : (1 : ℤ) ≤ d := Int.ofNat_le.mpr hd
      have hdiff : (m + n - 2) * (m + n - 1) - (m + n + d - 2) * (m + n - d - 1) =
          d * (d - 1) := by ring
      nlinarith
    exact Int.ediv_le_ediv (by decide) hmul
  linarith

end Theorem112

/-! ### `H(1, 0) ⊕ A(p | q)` and equality in `t1.12` for `dim L² = 1` (`main.tex:129`) -/

section EqualityCase

private lemma mem_abelianGrading_zero_iff {K : Type*} [Field K] {m n : ℕ}
    {x : (Fin m → K) × (Fin n → K)} : x ∈ abelianGrading K m n 0 ↔ x.2 = 0 := by
  rw [abelianGrading_def, mem_prodGrading_zero_iff]

private lemma mem_abelianGrading_one_iff {K : Type*} [Field K] {m n : ℕ}
    {x : (Fin m → K) × (Fin n → K)} : x ∈ abelianGrading K m n 1 ↔ x.1 = 0 := by
  rw [abelianGrading_def, mem_prodGrading_one_iff]

/-- Exact Schur multiplier dimension of `H(1, 0) ⊕ A(p | q)` (`main.tex:129`). -/
theorem schurDim_heisenbergPlusAbelian (K : Type*) [Field K] [Invertible (2 : K)] (p q : ℕ) :
    (schurDim (heisenbergPlusAbelianGrading K p q) : ℤ) =
      (((p : ℤ) + q + 1) * ((p : ℤ) + q + 2)) / 2 + q + 1 := by
  have hnil := (hasNilpotencyClass_heisenbergPlusAbelian K p q).isNilpotent
  have hd := finrank_derivedSubmodule_heisenbergPlusAbelian K p q
  have hup := theorem_1_12 (heisenbergPlusAbelianGrading K p q) hnil (by omega)
  rw [finrank_heisenbergPlusAbelian_zero, finrank_heisenbergPlusAbelian_one, hd] at hup
  have hup' : (schurDim (heisenbergPlusAbelianGrading K p q) : ℤ) ≤
      (((p : ℤ) + q + 1) * ((p : ℤ) + q + 2)) / 2 + q + 1 := by
    have h1 : (((3 + p : ℕ) : ℤ) + q + (1 : ℕ) - 2) *
        (((3 + p : ℕ) : ℤ) + q - (1 : ℕ) - 1) = ((p : ℤ) + q + 2) * ((p : ℤ) + q + 1) := by
      push_cast; ring
    rw [h1, mul_comm ((p : ℤ) + q + 2)] at hup
    exact hup
  refine le_antisymm hup' ?_
  let _ := abelianModel K (2 + p) q
  let π : heisenbergPlusAbelianGrading K p q →ₗₛ[K] abelianGrading K (2 + p) q :=
    { toLinearMap :=
        { toFun := fun a ↦
            (fun i ↦ if _ : i.val = 0 then a.1.1.1 0 else if _ : i.val = 1 then a.1.1.2.1 0
              else a.2.1 ⟨i.val - 2, by have := i.isLt; omega⟩, a.2.2)
          map_add' := fun _ _ ↦ Prod.ext (funext fun i ↦ by dsimp; split_ifs <;> rfl) rfl
          map_smul' := fun _ _ ↦ Prod.ext (funext fun i ↦ by dsimp; split_ifs <;> rfl) rfl }
      map_mem' := fun i a hx ↦ by
        obtain ⟨hx1, hx2⟩ := mem_directProdGrading_iff.mp hx
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [mem_abelianGrading_zero_iff] at hx2 ⊢
          exact hx2
        · rw [evenHeisenbergGrading_def, mem_prodGrading_one_iff] at hx1
          rw [mem_abelianGrading_one_iff] at hx2 ⊢
          ext k; dsimp; split_ifs
          · exact congrFun (congrArg Prod.fst hx1) 0
          · exact congrFun (congrArg (fun t ↦ t.2.1) hx1) 0
          · exact congrFun hx2 _
      map_bracket' := fun x y ↦ by
        rw [heisenbergPlusAbelianLieSuperalgebra_bracket, abelianModel_bracket_apply]
        refine Prod.ext (funext fun i ↦ ?_) rfl
        dsimp; split_ifs <;> rfl }
  let H := (((Fin 1 → K) × (Fin 1 → K) × K) × (Fin 0 → K)) × ((Fin p → K) × (Fin q → K))
  have hπ_apply : ∀ (a : H) (i : Fin (2 + p)),
      (π a).1 i = if _ : i.val = 0 then a.1.1.1 0 else if _ : i.val = 1 then a.1.1.2.1 0
        else a.2.1 ⟨i.val - 2, by have := i.isLt; omega⟩ := fun _ _ ↦ rfl
  have hπ_surj : Function.Surjective π := by
    intro ⟨u, v⟩
    refine ⟨((((fun _ ↦ u ⟨0, by omega⟩, fun _ ↦ u ⟨1, by omega⟩, 0)), 0),
      (fun j ↦ u ⟨2 + j.val, by omega⟩, v)), ?_⟩
    refine Prod.ext (funext fun i ↦ ?_) rfl
    rw [hπ_apply]
    split_ifs with h0 h1
    · exact congrArg u (Fin.ext h0.symm)
    · exact congrArg u (Fin.ext h1.symm)
    · exact congrArg u (Fin.ext (by dsimp; omega))
  let eval2 : H → H → K × K := fun a b ↦
    (a.1.1.1 0 * b.1.1.2.2 - a.1.1.2.2 * b.1.1.1 0,
     a.1.1.2.1 0 * b.1.1.2.2 - a.1.1.2.2 * b.1.1.2.1 0)
  let φ : H →ₗ[K] H →ₗ[K] K × K := LinearMap.mk₂ K eval2
    (fun _ _ _ ↦ Prod.ext (by simp [H, eval2]; ring) (by simp [H, eval2]; ring))
    (fun _ _ _ ↦ Prod.ext (by simp [H, eval2]; ring) (by simp [H, eval2]; ring))
    (fun _ _ _ ↦ Prod.ext (by simp [H, eval2]; ring) (by simp [H, eval2]; ring))
    (fun _ _ _ ↦ Prod.ext (by simp [H, eval2]; ring) (by simp [H, eval2]; ring))
  have hskew : ∀ ⦃i j : ZMod 2⦄ ⦃a b : H⦄,
      a ∈ heisenbergPlusAbelianGrading K p q i →
      b ∈ heisenbergPlusAbelianGrading K p q j →
      φ a b = -(koszulSign i j • φ b a) := by
    intro i j a b ha hb
    obtain ⟨ha1, _⟩ := mem_directProdGrading_iff.mp ha
    obtain ⟨hb1, _⟩ := mem_directProdGrading_iff.mp hb
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · ext <;> simp [φ, eval2] <;> ring
    all_goals
      simp only [evenHeisenbergGrading_def, mem_prodGrading_one_iff] at *
      ext <;> simp [φ, eval2, *]
  have hself : ∀ ⦃a : H⦄, a ∈ heisenbergPlusAbelianGrading K p q 0 → φ a a = 0 := fun _ _ ↦ by
    ext <;> simp [φ, eval2] <;> ring
  have hjac : ∀ ⦃i j : ZMod 2⦄ ⦃a b : H⦄ (w : H),
      a ∈ heisenbergPlusAbelianGrading K p q i →
      b ∈ heisenbergPlusAbelianGrading K p q j →
      φ (LieSuperalgebra.bracket (heisenbergPlusAbelianGrading K p q) a b) w =
        φ a (LieSuperalgebra.bracket (heisenbergPlusAbelianGrading K p q) b w) -
          koszulSign i j •
            φ b (LieSuperalgebra.bracket (heisenbergPlusAbelianGrading K p q) a w) := by
    intro i j a b w ha hb
    obtain ⟨ha1, _⟩ := mem_directProdGrading_iff.mp ha
    obtain ⟨hb1, _⟩ := mem_directProdGrading_iff.mp hb
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · ext <;> simp [φ, eval2] <;> ring
    all_goals
      simp only [evenHeisenbergGrading_def, mem_prodGrading_one_iff] at *
      ext <;> simp [φ, eval2, *]
  let ψ : SuperExteriorSquare K (heisenbergPlusAbelianGrading K p q) →ₗ[K] K × K :=
    SuperExteriorSquare.lift (heisenbergPlusAbelianGrading K p q) φ hskew hself hjac
  let comb := (superExteriorMap π).prod ψ
  have hcomb_surj : Function.Surjective comb := by
    intro ⟨u, (c₁, c₂)⟩
    obtain ⟨w, hw⟩ := superExteriorMap_surjective π hπ_surj u
    let e₀₂ := superWedge (heisenbergPlusAbelianGrading K p q)
      ((((fun _ ↦ 1, 0, 0)), 0), 0) ((((0, 0, 1)), 0), 0)
    let e₁₂ := superWedge (heisenbergPlusAbelianGrading K p q)
      ((((0, fun _ ↦ 1, 0)), 0), 0) ((((0, 0, 1)), 0), 0)
    have hπ_zero : π (((((0 : Fin 1 → K), (0 : Fin 1 → K), (1 : K)), (0 : Fin 0 → K)),
        (0 : (Fin p → K) × (Fin q → K)))) = 0 := by
      refine Prod.ext (funext fun i ↦ ?_) rfl
      rw [hπ_apply]; split_ifs <;> rfl
    have he₀₂_π : superExteriorMap π e₀₂ = 0 := by
      dsimp [e₀₂]; rw [superExteriorMap_superWedge, hπ_zero, map_zero]
    have he₁₂_π : superExteriorMap π e₁₂ = 0 := by
      dsimp [e₁₂]; rw [superExteriorMap_superWedge, hπ_zero, map_zero]
    have he₀₂_ψ : ψ e₀₂ = (1, 0) := by
      dsimp [e₀₂, ψ]; rw [SuperExteriorSquare.lift_superWedge]; ext <;> simp [φ, eval2]
    have he₁₂_ψ : ψ e₁₂ = (0, 1) := by
      dsimp [e₁₂, ψ]; rw [SuperExteriorSquare.lift_superWedge]; ext <;> simp [φ, eval2]
    refine ⟨w + (c₁ - (ψ w).1) • e₀₂ + (c₂ - (ψ w).2) • e₁₂, ?_⟩
    refine Prod.ext ?_ ?_
    · change superExteriorMap π _ = u
      simp only [map_add, map_smul, he₀₂_π, he₁₂_π, smul_zero, add_zero, hw]
    · change ψ _ = (c₁, c₂)
      simp only [map_add, map_smul, he₀₂_ψ, he₁₂_ψ]; ext <;> simp
  have : Module.Finite K (SuperExteriorSquare K (heisenbergPlusAbelianGrading K p q)) :=
    Module.Finite.quotient K _
  have : Module.Finite K (SuperExteriorSquare K (abelianGrading K (2 + p) q)) :=
    Module.Finite.quotient K _
  have hrk := comb.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hcomb_surj, finrank_top, Module.finrank_prod] at hrk
  have hA := finrank_superExteriorSquare_of_abelian (abelianGrading K (2 + p) q)
    (fun _ _ _ _ ↦ abelianModel_bracket_apply K (2 + p) q _ _)
  rw [finrank_abelianGrading_zero, finrank_abelianGrading_one] at hA
  have hsum := finrank_derivedSubmodule_add_schurDim (heisenbergPlusAbelianGrading K p q)
  rw [hd] at hsum
  have hprod : Module.finrank K (K × K) = 2 := by simp
  have hA_id : ((((q : ℤ) + (2 + p : ℕ)) ^ 2 + ((q : ℤ) - (2 + p : ℕ))) / 2) =
      (((p : ℤ) + q + 1) * ((p : ℤ) + q + 2)) / 2 + q := by
    have hnum : ((q : ℤ) + (2 + p : ℕ)) ^ 2 + ((q : ℤ) - (2 + p : ℕ)) =
        ((p : ℤ) + q + 1) * ((p : ℤ) + q + 2) + 2 * q := by push_cast; ring
    rw [hnum, Int.add_ediv_of_dvd_right (dvd_mul_right 2 _),
      Int.mul_ediv_cancel_left _ (by decide)]
  omega

/-- Exact Schur multiplier dimension of `H(1, 0)` equals `2`. -/
theorem schurDim_specialHeisenberg (K : Type*) [Field K] [Invertible (2 : K)] :
    let _ := evenHeisenbergModel K 1 0
    schurDim (evenHeisenbergGrading K 1 0) = 2 := by
  let _ := evenHeisenbergModel K 1 0
  let e : evenHeisenbergGrading K 1 0 ≃ₗₛ[K] heisenbergPlusAbelianGrading K 0 0 :=
    LieSuperalgebra.Equiv.ofHom
      { toLinearMap := LinearMap.inl K _ ((Fin 0 → K) × (Fin 0 → K))
        map_mem' := fun _ _ hx ↦ mem_directProdGrading_iff.mpr ⟨hx, zero_mem _⟩
        map_bracket' := fun x y ↦ by
          change (LieSuperalgebra.bracket (evenHeisenbergGrading K 1 0) x y,
            (0 : (Fin 0 → K) × (Fin 0 → K))) = _
          rw [heisenbergPlusAbelianLieSuperalgebra_bracket]
          change ((evenHeisenbergModel K 1 0).bracket x y, 0) = _
          rw [evenHeisenbergModel_bracket_apply]
          exact Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (by simp))) rfl) rfl }
      { toLinearMap := LinearMap.fst K _ ((Fin 0 → K) × (Fin 0 → K))
        map_mem' := fun _ _ hx ↦ (mem_directProdGrading_iff.mp hx).1
        map_bracket' := fun x y ↦ by
          rw [heisenbergPlusAbelianLieSuperalgebra_bracket]
          change _ = (evenHeisenbergModel K 1 0).bracket x.1 y.1
          rw [evenHeisenbergModel_bracket_apply]
          exact Prod.ext (Prod.ext rfl (Prod.ext rfl (by simp))) rfl }
      (fun _ ↦ rfl)
      (fun ⟨_, (_, _)⟩ ↦
        Prod.ext rfl (Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun j ↦ Fin.elim0 j)))
  have h1 := schurDim_eq_of_equiv_lie e
  have h2 := schurDim_heisenbergPlusAbelian K 0 0
  omega

/-- Equality characterization in `t1.12` when `dim L² = 1` (`main.tex:129`): equality holds iff
`3 ≤ m` and `L ≃ H(1, 0) ⊕ A(m - 3 | n)`. -/
theorem theorem_1_12_eq_iff {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] (hnil : IsNilpotent ℒ)
    (hd : Module.finrank K ↥(derivedSubmodule ℒ) = 1) :
    (schurDim ℒ : ℤ) =
        (((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) - 2) *
          ((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) - 1)) / 2 +
          (Module.finrank K ↥(ℒ 1) : ℤ) + 1 ↔
      3 ≤ Module.finrank K ↥(ℒ 0) ∧
        Nonempty (ℒ ≃ₗₛ[K]
          heisenbergPlusAbelianGrading K (Module.finrank K ↥(ℒ 0) - 3)
            (Module.finrank K ↥(ℒ 1))) := by
  constructor
  · intro heq
    set m : ℤ := (Module.finrank K ↥(ℒ 0) : ℤ)
    set n : ℤ := (Module.finrank K ↥(ℒ 1) : ℤ)
    obtain ⟨i, z, β, hz0, hzi, hzC, _, hβ, hWz_le, hodd_Wz⟩ := derived_one_dim_setup ℒ hnil hd
    let I : Submodule K L := Submodule.span K {z}
    have hle := finrank_superExteriorSquare_le_of_homogeneous_center ℒ hz0 hzi hzC
    dsimp only at hle
    have hsum := finrank_derivedSubmodule_add_schurDim ℒ
    change Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ w ∈ I, u = superWedge ℒ x w}) ≤ 2
      at hWz_le
    change (Module.finrank K (SuperExteriorSquare K ℒ) : ℤ) ≤
      ((m + n - 2) * (m + n - 1)) / 2 + n - (if i = 0 then 0 else 1) +
        (Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ w ∈ I, u = superWedge ℒ x w}) : ℤ)
      at hle
    have hz_even : i = 0 := by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rfl
      · exfalso
        simp only [one_ne_zero, ↓reduceIte] at hle
        omega
    subst hz_even
    have hWz_ge2 : 2 ≤ Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ w ∈ I,
        u = superWedge ℒ x w}) := by
      simp only [↓reduceIte] at hle
      omega
    have hβ_mixed01 : ∀ x ∈ ℒ 0, ∀ y ∈ ℒ 1, β x y = 0 := fun x hx y hy ↦ by
      have hm1 : LieSuperalgebra.bracket ℒ x y ∈ ℒ 1 := by
        simpa using bracket_mem_grading hx hy
      have hm0 : LieSuperalgebra.bracket ℒ x y ∈ ℒ 0 := by
        rw [hβ]; exact Submodule.smul_mem _ _ hzi
      have h0 := eq_zero_of_mem_of_mem_add_one ℒ hm0 (by simpa using hm1)
      rw [hβ] at h0
      exact (smul_eq_zero.mp h0).resolve_right hz0
    have hβ_mixed10 : ∀ x ∈ ℒ 1, ∀ y ∈ ℒ 0, β x y = 0 := fun x hx y hy ↦ by
      have hm1 : LieSuperalgebra.bracket ℒ x y ∈ ℒ 1 := by
        simpa using bracket_mem_grading hx hy
      have hm0 : LieSuperalgebra.bracket ℒ x y ∈ ℒ 0 := by
        rw [hβ]; exact Submodule.smul_mem _ _ hzi
      have h0 := eq_zero_of_mem_of_mem_add_one ℒ hm0 (by simpa using hm1)
      rw [hβ] at h0
      exact (smul_eq_zero.mp h0).resolve_right hz0
    have hβ_odd_diag : ∀ y ∈ ℒ 1, β y y = 0 := fun y hy ↦ by
      by_contra hne
      have hle1 := hodd_Wz y hy hne
      change Module.finrank K ↥(Submodule.span K {u | ∃ x : L, ∃ w ∈ I, u = superWedge ℒ x w}) ≤ 1
        at hle1
      omega
    have hβ_odd_symm : ∀ u ∈ ℒ 1, ∀ v ∈ ℒ 1, β u v = β v u := fun u hu v hv ↦ by
      have hsk := bracket_skew hu hv
      have hk11 : koszulSign (1 : ZMod 2) 1 = -1 := by decide
      simp only [hk11, Units.neg_smul, one_smul, neg_neg, hβ] at hsk
      have hsub : (β u v - β v u) • z = 0 := by rw [sub_smul, hsk, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hz0)
    have hβ_odd : ∀ u ∈ ℒ 1, ∀ v ∈ ℒ 1, β u v = 0 := fun u hu v hv ↦ by
      have hadd := hβ_odd_diag (u + v) (add_mem hu hv)
      simp only [map_add, LinearMap.add_apply, hβ_odd_diag u hu, hβ_odd_diag v hv,
        hβ_odd_symm v hv u hu, zero_add, add_zero] at hadd
      have h2 : (2 : K) * β u v = 0 := by rw [two_mul]; exact hadd
      have := congrArg (⅟(2 : K) * ·) h2
      simpa [← mul_assoc] using this
    have hβ_one_left : ∀ x ∈ ℒ 1, ∀ y : L, β x y = 0 := fun x hx y ↦ by
      rw [← proj_zero_add_proj_one ℒ y, map_add, hβ_mixed10 x hx _ (proj_mem ℒ 0 y),
        hβ_odd x hx _ (proj_mem ℒ 1 y), add_zero]
    have hβ_one_right : ∀ x : L, ∀ y ∈ ℒ 1, β x y = 0 := fun x y hy ↦ by
      rw [← proj_zero_add_proj_one ℒ x, map_add, LinearMap.add_apply,
        hβ_mixed01 _ (proj_mem ℒ 0 x) y hy, hβ_odd _ (proj_mem ℒ 1 x) y hy, add_zero]
    have hβ_even_skew : ∀ x ∈ ℒ 0, ∀ y ∈ ℒ 0, β y x = -β x y := fun x hx y hy ↦ by
      have hsk := bracket_skew hy hx
      have hk00 : koszulSign (0 : ZMod 2) 0 = 1 := by decide
      simp only [hk00, one_smul, hβ] at hsk
      have hsub : (β y x - -β x y) • z = 0 := by rw [sub_smul, neg_smul, hsk, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hz0)
    have hβ_even_self : ∀ x ∈ ℒ 0, β x x = 0 := fun x hx ↦ by
      have h := hβ_even_skew x hx x hx
      have h2 : (2 : K) * β x x = 0 := by
        rw [two_mul]
        exact add_eq_zero_iff_eq_neg.mpr h
      have := congrArg (⅟(2 : K) * ·) h2
      simpa [← mul_assoc] using this
    have hβ_z_left : ∀ y : L, β z y = 0 := fun y ↦ by
      have h0 : LieSuperalgebra.bracket ℒ z y = 0 := (mem_centerSubmodule_iff ℒ).mp hzC y
      rw [hβ] at h0
      exact (smul_eq_zero.mp h0).resolve_right hz0
    have hβ_z_right : ∀ x : L, β x z = 0 := fun x ↦ by
      rw [← proj_zero_add_proj_one ℒ x, map_add, LinearMap.add_apply,
        hβ_one_left _ (proj_mem ℒ 1 x) z, add_zero]
      have hsk := hβ_even_skew z hzi (proj ℒ 0 x) (proj_mem ℒ 0 x)
      rw [hβ_z_left, neg_zero] at hsk
      exact hsk
    have hnz_even : ∃ a₀ ∈ ℒ 0, ∃ b ∈ ℒ 0, β a₀ b ≠ 0 := by
      by_contra hall; push Not at hall
      have hbot : derivedSubmodule ℒ = ⊥ := by
        rw [eq_bot_iff, derivedSubmodule_def, Submodule.span_le]
        rintro _ ⟨x, y, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_bot, hβ x y, ← proj_zero_add_proj_one ℒ x,
          ← proj_zero_add_proj_one ℒ y]
        simp only [map_add, LinearMap.add_apply]
        rw [hall _ (proj_mem ℒ 0 x) _ (proj_mem ℒ 0 y),
          hβ_one_left _ (proj_mem ℒ 1 x), hβ_one_right _ _ (proj_mem ℒ 1 y),
          hβ_one_right _ _ (proj_mem ℒ 1 y)]
        simp
      rw [hbot, finrank_bot] at hd; omega
    obtain ⟨a₀, ha₀, b, hb, hβab0⟩ := hnz_even
    let a : L := (β a₀ b)⁻¹ • a₀
    have ha : a ∈ ℒ 0 := Submodule.smul_mem _ _ ha₀
    have hab : β a b = 1 := by
      change β ((β a₀ b)⁻¹ • a₀) b = 1
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hβab0]
    have hba : β b a = -1 := by rw [hβ_even_skew a ha b hb, hab]
    have haa : β a a = 0 := hβ_even_self a ha
    have hbb : β b b = 0 := hβ_even_self b hb
    have hbr_ab : LieSuperalgebra.bracket ℒ a b = z := by rw [hβ, hab, one_smul]
    let U₀ : Submodule K L := LinearMap.ker (β a) ⊓ LinearMap.ker (β b)
    have hU₀_wedge : ∀ w ∈ U₀, superWedge ℒ w z = 0 := fun w hw ↦ by
      have hzw : ∀ k : ZMod 2, superWedge ℒ (proj ℒ k w) z = 0 := fun k ↦ by
        have hpa := ker_beta_graded_split ℒ hz0 β hβ ha hw.1 k
        have hpb := ker_beta_graded_split ℒ hz0 β hβ hb hw.2 k
        have hzw0 : superWedge ℒ z (proj ℒ k w) = 0 := by
          rw [← hbr_ab, superWedge_jacobi ℒ (proj ℒ k w) ha hb, hβ a (proj ℒ k w),
            hβ b (proj ℒ k w), hpa, hpb, zero_smul, map_zero, map_zero, smul_zero, sub_self]
        rw [superWedge_skew ℒ (proj_mem ℒ k w) hzi, hzw0, smul_zero, neg_zero]
      rw [← proj_zero_add_proj_one ℒ w, map_add, LinearMap.add_apply, hzw 0, hzw 1, add_zero]
    have hdecomp_U₀ : ∀ x : L, x + β b x • a - β a x • b ∈ U₀ := fun x ↦
      Submodule.mem_inf.mpr
        ⟨by simp [LinearMap.mem_ker, haa, hab, smul_eq_mul],
         by simp [LinearMap.mem_ker, hba, hbb, smul_eq_mul]⟩
    have hβ_U₀ : ∀ c ∈ U₀, ∀ d ∈ U₀, β c d = 0 := by
      intro c hc d hd_U
      by_contra hcd
      have hc0 : proj ℒ 0 c ∈ U₀ :=
        Submodule.mem_inf.mpr
          ⟨ker_beta_graded_split ℒ hz0 β hβ ha hc.1 0,
           ker_beta_graded_split ℒ hz0 β hβ hb hc.2 0⟩
      have hd0 : proj ℒ 0 d ∈ U₀ :=
        Submodule.mem_inf.mpr
          ⟨ker_beta_graded_split ℒ hz0 β hβ ha hd_U.1 0,
           ker_beta_graded_split ℒ hz0 β hβ hb hd_U.2 0⟩
      have hcd0 : β (proj ℒ 0 c) (proj ℒ 0 d) ≠ 0 := by
        have heq_cd : β c d = β (proj ℒ 0 c) (proj ℒ 0 d) := by
          conv_lhs => rw [← proj_zero_add_proj_one ℒ c, ← proj_zero_add_proj_one ℒ d]
          simp only [map_add, LinearMap.add_apply]
          rw [hβ_one_left _ (proj_mem ℒ 1 c), hβ_one_right _ _ (proj_mem ℒ 1 d),
            hβ_one_right _ _ (proj_mem ℒ 1 d), add_zero, add_zero, add_zero]
        rwa [← heq_cd]
      let c' : L := (β (proj ℒ 0 c) (proj ℒ 0 d))⁻¹ • proj ℒ 0 c
      have hc'0 : c' ∈ ℒ 0 := Submodule.smul_mem _ _ (proj_mem ℒ 0 c)
      have hc'U : c' ∈ U₀ := Submodule.smul_mem _ _ hc0
      have hbr_cd : LieSuperalgebra.bracket ℒ c' (proj ℒ 0 d) = z := by
        rw [hβ, show β c' (proj ℒ 0 d) =
            (β (proj ℒ 0 c) (proj ℒ 0 d))⁻¹ * β (proj ℒ 0 c) (proj ℒ 0 d) from by simp [c'],
          inv_mul_cancel₀ hcd0, one_smul]
      have hwa : superWedge ℒ a z = 0 := by
        have hza : superWedge ℒ z a = 0 := by
          rw [← hbr_cd, superWedge_jacobi ℒ a hc'0 (proj_mem ℒ 0 d),
            hβ (proj ℒ 0 d) a, hβ c' a,
            hβ_even_skew a ha _ (proj_mem ℒ 0 d), hβ_even_skew a ha c' hc'0,
            hd0.1, hc'U.1, neg_zero, zero_smul, map_zero, map_zero, smul_zero, sub_self]
        rw [superWedge_skew ℒ ha hzi, hza, smul_zero, neg_zero]
      have hwb : superWedge ℒ b z = 0 := by
        have hzb : superWedge ℒ z b = 0 := by
          rw [← hbr_cd, superWedge_jacobi ℒ b hc'0 (proj_mem ℒ 0 d),
            hβ (proj ℒ 0 d) b, hβ c' b,
            hβ_even_skew b hb _ (proj_mem ℒ 0 d), hβ_even_skew b hb c' hc'0,
            hd0.2, hc'U.2, neg_zero, zero_smul, map_zero, map_zero, smul_zero, sub_self]
        rw [superWedge_skew ℒ hb hzi, hzb, smul_zero, neg_zero]
      have hall_w : ∀ x : L, superWedge ℒ x z = 0 := fun x ↦ by
        have hx_eq : x = (-β b x) • a + (β a x) • b + (x + β b x • a - β a x • b) := by module
        rw [hx_eq]
        simp only [map_add, LinearMap.add_apply]
        rw [map_smul (superWedge ℒ) (-β b x) a, LinearMap.smul_apply, hwa,
          map_smul (superWedge ℒ) (β a x) b, LinearMap.smul_apply, hwb,
          hU₀_wedge _ (hdecomp_U₀ x)]
        simp
      have hWz_bot : Submodule.span K {u | ∃ x : L, ∃ w ∈ I, u = superWedge ℒ x w} = ⊥ := by
        rw [eq_bot_iff, Submodule.span_le]
        rintro _ ⟨x, w, hw, rfl⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [SetLike.mem_coe, Submodule.mem_bot, map_smul, hall_w x, smul_zero]
      rw [hWz_bot, finrank_bot] at hWz_ge2
      omega
    let U0_even : Submodule K ↥(ℒ 0) := U₀.comap (ℒ 0).subtype
    have hzU₀ : ⟨z, hzi⟩ ∈ U0_even := ⟨hβ_z_right a, hβ_z_right b⟩
    let e_split : ↥(ℒ 0) ≃ₗ[K] ((Fin 2 → K) × ↥U0_even) :=
      { toFun := fun x ↦
          (fun j ↦ if j = 0 then -β b x.1 else β a x.1,
           ⟨⟨x.1 + β b x.1 • a - β a x.1 • b,
             sub_mem (add_mem x.2 (Submodule.smul_mem _ _ ha)) (Submodule.smul_mem _ _ hb)⟩,
            hdecomp_U₀ x.1⟩)
        invFun := fun p ↦ p.1 0 • ⟨a, ha⟩ + p.1 1 • ⟨b, hb⟩ + p.2.1
        map_add' := fun x y ↦ Prod.ext (funext fun j ↦ by
          dsimp; split_ifs <;> simp; ring)
          (Subtype.ext (Subtype.ext (by simp; module)))
        map_smul' := fun c x ↦ Prod.ext (funext fun j ↦ by
          dsimp; split_ifs <;> simp [smul_eq_mul])
          (Subtype.ext (Subtype.ext (by simp; module)))
        left_inv := fun x ↦ Subtype.ext (by simp)
        right_inv := fun ⟨v, ⟨u, hu⟩⟩ ↦ by
          have hua : β a u.1 = 0 := hu.1
          have hub : β b u.1 = 0 := hu.2
          refine Prod.ext (funext fun j ↦ ?_) (Subtype.ext (Subtype.ext ?_))
          · fin_cases j <;> simp [haa, hab, hba, hbb, hua, hub, smul_eq_mul]
          · simp [haa, hab, hba, hbb, hua, hub, smul_eq_mul]; module }
    let z_u0 : ↥U0_even := ⟨⟨z, hzi⟩, hzU₀⟩
    have hz_u0_ne : z_u0 ≠ 0 := fun h ↦ hz0 (congrArg (fun t : ↥U0_even ↦ (t.1 : L)) h)
    let Kz : Submodule K ↥U0_even := Submodule.span K {z_u0}
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl Kz
    let eKzW : (↥Kz × ↥W) ≃ₗ[K] ↥U0_even := Submodule.prodEquivOfIsCompl Kz W hW
    let eKz : K ≃ₗ[K] ↥Kz :=
      LinearEquiv.ofBijective
        ((LinearMap.toSpanSingleton K ↥U0_even z_u0).codRestrict Kz fun c ↦
          Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton z_u0)))
        ⟨fun r s h ↦ by
          have h1 : (r - s) • z = 0 := by
            rw [sub_smul, sub_eq_zero]
            exact congrArg (fun t : ↥Kz ↦ (t.1.1 : L)) h
          exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hz0),
         fun ⟨w, hw⟩ ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
          exact ⟨c, rfl⟩⟩
    have hfin_split : Module.finrank K ↥(ℒ 0) = 2 + Module.finrank K ↥U0_even := by
      rw [e_split.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]
    let _ : Module.Free K ↥Kz := Module.Free.of_divisionRing K ↥Kz
    let _ : Module.Free K ↥W := Module.Free.of_divisionRing K ↥W
    have hfin_u0 : 1 + Module.finrank K ↥W = Module.finrank K ↥U0_even := by
      have h := eKzW.finrank_eq
      rw [Module.finrank_prod, ← eKz.finrank_eq, Module.finrank_self] at h
      exact h
    have hm3 : 3 ≤ Module.finrank K ↥(ℒ 0) := by omega
    have hfinW : Module.finrank K ↥W = Module.finrank K ↥(ℒ 0) - 3 := by omega
    let eW : ↥W ≃ₗ[K] (Fin (Module.finrank K ↥(ℒ 0) - 3) → K) :=
      (Module.finBasisOfFinrankEq K ↥W hfinW).equivFun
    let e1 : ↥(ℒ 1) ≃ₗ[K] (Fin (Module.finrank K ↥(ℒ 1)) → K) :=
      (Module.finBasis K ↥(ℒ 1)).equivFun
    let e_u0_split : ↥U0_even ≃ₗ[K] (K × (Fin (Module.finrank K ↥(ℒ 0) - 3) → K)) :=
      eKzW.symm.trans (eKz.symm.prodCongr eW)
    let e_heis0 : ((Fin 2 → K) × K) ≃ₗ[K] ((Fin 1 → K) × (Fin 1 → K) × K) :=
      { toFun := fun p ↦ (fun _ ↦ p.1 0, fun _ ↦ p.1 1, p.2)
        invFun := fun t ↦ (fun j ↦ if j = 0 then t.1 0 else t.2.1 0, t.2.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun j ↦ by fin_cases j <;> rfl) rfl
        right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (funext fun i ↦ by fin_cases i; rfl)
          (Prod.ext (funext fun i ↦ by fin_cases i; rfl) rfl) }
    let e_even : ↥(ℒ 0) ≃ₗ[K]
        (((Fin 1 → K) × (Fin 1 → K) × K) × (Fin (Module.finrank K ↥(ℒ 0) - 3) → K)) :=
      ((e_split.trans ((LinearEquiv.refl K (Fin 2 → K)).prodCongr e_u0_split)).trans
        (LinearEquiv.prodAssoc K (Fin 2 → K) K _).symm).trans
        (e_heis0.prodCongr (LinearEquiv.refl K _))
    let e_decomp : L ≃ₗ[K] (↥(ℒ 0) × ↥(ℒ 1)) :=
      { toFun := fun x ↦ (⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩, ⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩)
        invFun := fun p ↦ p.1.1 + p.2.1
        map_add' := fun _ _ ↦ Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _))
        map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext (map_smul _ _ _))
          (Subtype.ext (map_smul _ _ _))
        left_inv := fun x ↦ proj_zero_add_proj_one ℒ x
        right_inv := fun ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩⟩ ↦ by
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
          · change proj ℒ 0 (x0 + x1) = x0
            rw [map_add, proj_of_mem_same ℒ hx0, proj_of_mem_ne ℒ hx1 (by decide), add_zero]
          · change proj ℒ 1 (x0 + x1) = x1
            rw [map_add, proj_of_mem_ne ℒ hx0 (by decide), proj_of_mem_same ℒ hx1, zero_add] }
    let e_reassoc :
        ((((Fin 1 → K) × (Fin 1 → K) × K) × (Fin (Module.finrank K ↥(ℒ 0) - 3) → K)) ×
          (Fin (Module.finrank K ↥(ℒ 1)) → K)) ≃ₗ[K]
        ((((Fin 1 → K) × (Fin 1 → K) × K) × (Fin 0 → K)) ×
          ((Fin (Module.finrank K ↥(ℒ 0) - 3) → K) × (Fin (Module.finrank K ↥(ℒ 1)) → K))) :=
      { toFun := fun p ↦ ((p.1.1, 0), (p.1.2, p.2))
        invFun := fun q ↦ ((q.1.1, q.2.1), q.2.2)
        map_add' := fun _ _ ↦ Prod.ext (Prod.ext rfl (funext fun j ↦ Fin.elim0 j)) rfl
        map_smul' := fun _ _ ↦ Prod.ext (Prod.ext rfl (funext fun j ↦ Fin.elim0 j)) rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦
          Prod.ext (Prod.ext rfl (funext fun j ↦ Fin.elim0 j)) rfl }
    let e_full := (e_decomp.trans (e_even.prodCongr e1)).trans e_reassoc
    have he_full_0 : ∀ x : L, (e_full x).1.1.1 0 = -β b (proj ℒ 0 x) := fun _ ↦ rfl
    have he_full_1 : ∀ x : L, (e_full x).1.1.2.1 0 = β a (proj ℒ 0 x) := fun _ ↦ rfl
    have he_full_z : e_full z = ((((0, 0, 1)), 0), 0) := by
      have hdz : e_decomp z = (⟨z, hzi⟩, 0) := by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact proj_of_mem_same ℒ hzi
        · exact proj_of_mem_ne ℒ hzi (by decide)
      have hsz : e_split ⟨z, hzi⟩ = (0, z_u0) := by
        refine Prod.ext (funext fun j ↦ ?_) (Subtype.ext (Subtype.ext ?_))
        · fin_cases j <;> simp [e_split, hβ_z_right]
        · simp [e_split, z_u0, hβ_z_right]
      have hkz : eKzW.symm z_u0 = (⟨z_u0, Submodule.subset_span (Set.mem_singleton z_u0)⟩, 0) := by
        apply eKzW.injective
        rw [eKzW.apply_symm_apply]
        change z_u0 = z_u0 + 0
        exact (add_zero z_u0).symm
      have hkz1 : eKz.symm ⟨z_u0, Submodule.subset_span (Set.mem_singleton z_u0)⟩ = 1 := by
        apply eKz.injective
        rw [eKz.apply_symm_apply]
        exact Subtype.ext (one_smul K z_u0).symm
      have h_even_z : e_even ⟨z, hzi⟩ = (((0, 0, 1)), 0) := by
        change (e_heis0 ((e_split ⟨z, hzi⟩).1, (e_u0_split (e_split ⟨z, hzi⟩).2).1),
          (e_u0_split (e_split ⟨z, hzi⟩).2).2) = _
        rw [hsz]
        have hu0z : e_u0_split z_u0 = (1, 0) := by
          change (eKz.symm (eKzW.symm z_u0).1, eW (eKzW.symm z_u0).2) = (1, 0)
          rw [hkz, hkz1, map_zero]
        rw [hu0z]
        rfl
      change (((e_even (e_decomp z).1).1, 0), ((e_even (e_decomp z).1).2, e1 (e_decomp z).2)) = _
      rw [hdz, h_even_z, map_zero]
      rfl
    have he_full_bracket : ∀ x y : L, e_full (LieSuperalgebra.bracket ℒ x y) =
        LieSuperalgebra.bracket
          (heisenbergPlusAbelianGrading K (Module.finrank K ↥(ℒ 0) - 3)
            (Module.finrank K ↥(ℒ 1))) (e_full x) (e_full y) := fun x y ↦ by
      have hβ_xy : β x y =
          (e_full x).1.1.1 0 * (e_full y).1.1.2.1 0 -
            (e_full x).1.1.2.1 0 * (e_full y).1.1.1 0 := by
        rw [he_full_0, he_full_1, he_full_0, he_full_1]
        set x0 := proj ℒ 0 x
        set y0 := proj ℒ 0 y
        have hxy0 : β x y = β x0 y0 := by
          rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
          simp only [map_add, LinearMap.add_apply]
          rw [hβ_one_left _ (proj_mem ℒ 1 x), hβ_one_right _ _ (proj_mem ℒ 1 y),
            hβ_one_right _ _ (proj_mem ℒ 1 y), add_zero, add_zero, add_zero]
        rw [hxy0]
        set ux := x0 + β b x0 • a - β a x0 • b
        set uy := y0 + β b y0 • a - β a y0 • b
        have hux : ux ∈ U₀ := hdecomp_U₀ x0
        have huy : uy ∈ U₀ := hdecomp_U₀ y0
        have hux_e : ux ∈ ℒ 0 :=
          sub_mem (add_mem (proj_mem ℒ 0 x) (Submodule.smul_mem _ _ ha)) (Submodule.smul_mem _ _ hb)
        have hux_a : β ux a = 0 := by rw [hβ_even_skew a ha ux hux_e, hux.1, neg_zero]
        have hux_b : β ux b = 0 := by rw [hβ_even_skew b hb ux hux_e, hux.2, neg_zero]
        have hx0_eq : x0 = (-β b x0) • a + (β a x0) • b + ux := by simp only [ux]; module
        have hy0_eq : y0 = (-β b y0) • a + (β a y0) • b + uy := by simp only [uy]; module
        conv_lhs => rw [hx0_eq, hy0_eq]
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          haa, hab, hba, hbb, hux_a, hux_b, hβ_U₀ ux hux uy huy]
        have huy1 : β a uy = 0 := huy.1
        have huy2 : β b uy = 0 := huy.2
        rw [huy1, huy2]; ring
      rw [hβ x y, map_smul, he_full_z, hβ_xy, heisenbergPlusAbelianLieSuperalgebra_bracket]
      refine Prod.ext (Prod.ext (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
        (funext fun j ↦ Fin.elim0 j)) (by simp)
    refine ⟨hm3, ⟨LieSuperalgebra.Equiv.ofHom
      { toLinearMap := e_full.toLinearMap
        map_mem' := fun k x hx ↦ by
          rw [heisenbergPlusAbelianGrading_def, mem_directProdGrading_iff]
          rcases eq_zero_or_eq_one k with rfl | rfl
          · refine ⟨by rw [evenHeisenbergGrading_def, mem_prodGrading_zero_iff]; rfl, ?_⟩
            rw [mem_abelianGrading_zero_iff]
            change e1 ⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩ = 0
            have hp1 : (⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩ : ↥(ℒ 1)) = 0 :=
              Subtype.ext (proj_of_mem_ne ℒ hx (by decide))
            rw [hp1, map_zero]
          · refine ⟨?_, ?_⟩
            · rw [evenHeisenbergGrading_def, mem_prodGrading_one_iff]
              change (e_even ⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩).1 = 0
              have hp0 : (⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩ : ↥(ℒ 0)) = 0 :=
                Subtype.ext (proj_of_mem_ne ℒ hx (by decide))
              rw [hp0, map_zero]; rfl
            · rw [mem_abelianGrading_one_iff]
              change (e_even ⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩).2 = 0
              have hp0 : (⟨proj ℒ 0 x, proj_mem ℒ 0 x⟩ : ↥(ℒ 0)) = 0 :=
                Subtype.ext (proj_of_mem_ne ℒ hx (by decide))
              rw [hp0, map_zero]; rfl
        map_bracket' := he_full_bracket }
      { toLinearMap := e_full.symm.toLinearMap
        map_mem' := fun k y hy ↦ by
          rw [heisenbergPlusAbelianGrading_def, mem_directProdGrading_iff] at hy
          rcases eq_zero_or_eq_one k with rfl | rfl
          · rw [mem_abelianGrading_zero_iff] at hy
            have hy2 : y.2.2 = 0 := hy.2
            change (e_even.symm (y.1.1, y.2.1)).1 + (e1.symm y.2.2).1 ∈ ℒ 0
            rw [hy2, map_zero, Submodule.coe_zero, add_zero]
            exact (e_even.symm (y.1.1, y.2.1)).2
          · rw [evenHeisenbergGrading_def, mem_prodGrading_one_iff,
              mem_abelianGrading_one_iff] at hy
            change (e_even.symm (y.1.1, y.2.1)).1 + (e1.symm y.2.2).1 ∈ ℒ 1
            rw [show (y.1.1, y.2.1) = 0 from Prod.ext hy.1 hy.2, map_zero,
              Submodule.coe_zero, zero_add]
            exact (e1.symm y.2.2).2
        map_bracket' := fun x y ↦ by
          apply e_full.injective
          change e_full (e_full.symm _) = e_full (LieSuperalgebra.bracket ℒ (e_full.symm x)
            (e_full.symm y))
          rw [e_full.apply_symm_apply, he_full_bracket, e_full.apply_symm_apply,
            e_full.apply_symm_apply] }
      (fun x ↦ e_full.symm_apply_apply x)
      (fun y ↦ e_full.apply_symm_apply y)⟩⟩
  · rintro ⟨hm3, ⟨e⟩⟩
    have h1 := schurDim_eq_of_equiv_lie e
    have h2 := schurDim_heisenbergPlusAbelian K (Module.finrank K ↥(ℒ 0) - 3)
      (Module.finrank K ↥(ℒ 1))
    rw [h1]
    have hcast : ((Module.finrank K ↥(ℒ 0) - 3 : ℕ) : ℤ) =
        (Module.finrank K ↥(ℒ 0) : ℤ) - 3 := by omega
    rw [hcast] at h2
    have hnum : ((Module.finrank K ↥(ℒ 0) : ℤ) - 3 + (Module.finrank K ↥(ℒ 1) : ℤ) + 1) *
        ((Module.finrank K ↥(ℒ 0) : ℤ) - 3 + (Module.finrank K ↥(ℒ 1) : ℤ) + 2) =
        ((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) - 2) *
          ((Module.finrank K ↥(ℒ 0) : ℤ) + (Module.finrank K ↥(ℒ 1) : ℤ) - 1) := by ring
    rw [hnum] at h2
    exact h2

end EqualityCase

end Papers.arxiv_2309_05415
