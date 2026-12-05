module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahem Yakzan Hasan, Rudra Narayan Padhan,
   "Finite-dimensional nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear
   maps", arXiv:2303.15088, https://arxiv.org/abs/2303.15088. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.15088/README.md.
-/

public import Papers.arxiv_2303_15088.CategoryEquivalenceDefs

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Functorial Properties and Dimension Restrictions for Class-Two Nilpotent Lie Superalgebras

Main theorems, dimension-graded restrictions, and counterexamples from Section 2 of Ibrahem
Yakzan Hasan and Rudra Narayan Padhan, "Finite-dimensional nilpotent Lie superalgebras of class two
and skew-supersymmetric bilinear maps" (`arXiv:2303.15088`, lines 539–628):

1. Fullness (`functorB_full`), essential surjectivity (`functorB_essSurj`), isomorphism
   reflection (`isIso_iff_functorB_map_isIso`, `functorB_reflectsIsomorphisms`), and
   isomorphism-class equivalence (`nonempty_iso_iff_functorB`) for the functor
   $\mathcal{B} : \mathcal{SN}_2 \to \mathcal{SSKE}$.
2. Dimension-graded subcategories `SN2DimObj F m n r s` ($\mathcal{SN}_2(m \mid n, r \mid s)$)
   and `SSKEDimObj F (m - r) (n - s) r s` ($\mathcal{SSKE}(m - r \mid n - s, r \mid s)$),
   restricted functors `restrictedFunctorB` and `restrictedFunctorL`, fullness, essential
   surjectivity, isomorphism reflection, and isomorphism-class equivalence.
3. Formal counterexamples (`exists_isDecomposableSSKE_subsingleton_W₂`, `not_faithful_functorB`,
   and `not_faithful_restrictedFunctorB`) documenting two discrepancies in Section 2 of the source
   preprint.

## Main declarations

- `Papers.«arxiv-2303.15088».mem_ofSSKEDerivedSubmodule_iff`,
  `Papers.«arxiv-2303.15088».functorL_comp_functorB_iso`,
  `Papers.«arxiv-2303.15088».obj_iso_functorL_functorB`,
  `Papers.«arxiv-2303.15088».functorB_full`, `Papers.«arxiv-2303.15088».functorB_essSurj`,
  `Papers.«arxiv-2303.15088».functorB_reflectsIsomorphisms`,
  `Papers.«arxiv-2303.15088».isIso_iff_functorB_map_isIso`,
  `Papers.«arxiv-2303.15088».nonempty_iso_iff_functorB`: properties of $\mathcal{B}$.
- `Papers.«arxiv-2303.15088».SN2DimObj`, `Papers.«arxiv-2303.15088».instCategorySN2DimObj`,
  `Papers.«arxiv-2303.15088».SSKEDimObj`, `Papers.«arxiv-2303.15088».instCategorySSKEDimObj`,
  `Papers.«arxiv-2303.15088».restrictedFunctorB`,
  `Papers.«arxiv-2303.15088».restrictedFunctorL`,
  `Papers.«arxiv-2303.15088».restrictedFunctorB_full`,
  `Papers.«arxiv-2303.15088».restrictedFunctorB_essSurj`,
  `Papers.«arxiv-2303.15088».isIso_iff_restrictedFunctorB_map_isIso`,
  `Papers.«arxiv-2303.15088».restrictedFunctorB_reflectsIsomorphisms`,
  `Papers.«arxiv-2303.15088».nonempty_dimIso_iff_restrictedFunctorB`: dimension-graded restrictions.
- `Papers.«arxiv-2303.15088».exists_isDecomposableSSKE_subsingleton_W₂`,
  `Papers.«arxiv-2303.15088».not_faithful_functorB`,
  `Papers.«arxiv-2303.15088».not_faithful_restrictedFunctorB`: formal counterexamples documenting
  two discrepancies in Section 2 of the source preprint.

## Source correspondence

- `main.tex` (Section 2, lines 539–628):
  - Theorem `\label{th33}` and Corollary (lines 539–595): `functorB_full`, `functorB_essSurj`,
    `functorB_reflectsIsomorphisms`, `isIso_iff_functorB_map_isIso`, `nonempty_iso_iff_functorB`.
  - Restricted Theorem and Corollary on $\mathcal{SN}_2(m \mid n, r \mid s)$ and
    $\mathcal{SSKE}(m - r \mid n - s, r \mid s)$ (lines 600–628): `SN2DimObj`, `SSKEDimObj`,
    `restrictedFunctorB`, `restrictedFunctorL`, `restrictedFunctorB_full`,
    `restrictedFunctorB_essSurj`, `isIso_iff_restrictedFunctorB_map_isIso`,
    `restrictedFunctorB_reflectsIsomorphisms`, `nonempty_dimIso_iff_restrictedFunctorB`.
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra CategoryTheory
open LieSuperalgebra hiding Module Subalgebra Equiv

private lemma zmod2_ne_add_one (i : ZMod 2) : i ≠ i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma bracket_eq_zero_of_mem_center_right {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (x : L) {y : L} (hy : y ∈ centerSubmodule ℒ) : bracket ℒ x y = 0 := by
  have hhom : ∀ {i j : ZMod 2} {a b : L},
      a ∈ ℒ i → b ∈ ℒ j → b ∈ centerSubmodule ℒ → bracket ℒ a b = 0 :=
    fun {i j a b} ha hb hbZ ↦ by
      rw [bracket_skew ha hb, (mem_centerSubmodule_iff ℒ).mp hbZ a, smul_zero, neg_zero]
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy)]
  simp

/-! ### Section 4: Properties of $\mathcal{B}$ (Theorem `\label{th33}` and Corollary) -/

section FunctorProperties

universe u

open CategoryTheory

/-- Membership characterization for the derived subalgebra of `L_f = ofSSKEObj A`:
`(v, w) ∈ [L_f, L_f]` if and only if `v = 0`. -/
theorem mem_ofSSKEDerivedSubmodule_iff {F : Type u} [Field F] (A : SSKEObj F)
    (p : A.V × A.W) :
    ((ofSSKECarrierEquiv A).symm p : (ofSSKEObj A).carrier) ∈
      derivedSubmodule (ofSSKEObj A).grading ↔ p.1 = 0 := by
  constructor
  · intro hp
    have hle : derivedSubmodule (ofSSKEObj A).grading ≤
        (LinearMap.ker (LinearMap.fst F A.V A.W)).comap
          (ofSSKECarrierEquiv A).toLinearMap := by
      rw [derivedSubmodule_le_iff]
      intro x y
      change (ofSSKECarrierEquiv A (bracket (ofSSKEObj A).grading x y)).1 = 0
      rw [ofSSKEObj_bracket, LinearEquiv.apply_symm_apply]
    simpa using hle hp
  · rcases p with ⟨v, w⟩
    rintro rfl
    have hw : w ∈ Submodule.span F {y : A.W | ∃ u v : A.V, A.f u v = y} := by
      rw [A.span_range]; trivial
    refine Submodule.span_induction
      (p := fun z _ ↦ ((ofSSKECarrierEquiv A).symm ((0 : A.V), z)) ∈
        derivedSubmodule (ofSSKEObj A).grading)
      ?_ (zero_mem _)
      (fun z₁ z₂ _ _ ha hb ↦ by
        have heq : (ofSSKECarrierEquiv A).symm ((0 : A.V), z₁ + z₂) =
            (ofSSKECarrierEquiv A).symm (0, z₁) + (ofSSKECarrierEquiv A).symm (0, z₂) := by
          rw [← map_add]
          exact congrArg (ofSSKECarrierEquiv A).symm (Prod.ext (add_zero 0).symm rfl)
        rw [heq]; exact add_mem ha hb)
      (fun c z _ ha ↦ by
        have heq : (ofSSKECarrierEquiv A).symm ((0 : A.V), c • z) =
            c • (ofSSKECarrierEquiv A).symm (0, z) := by
          rw [← map_smul]
          exact congrArg (ofSSKECarrierEquiv A).symm (Prod.ext (smul_zero c).symm rfl)
        rw [heq]; exact Submodule.smul_mem _ c ha) hw
    rintro _ ⟨u, v, rfl⟩
    have hbr := ofSSKEObj_bracket A
      ((ofSSKECarrierEquiv A).symm (u, 0)) ((ofSSKECarrierEquiv A).symm (v, 0))
    simp only [LinearEquiv.apply_symm_apply] at hbr
    rw [← hbr]
    exact bracket_mem_derivedSubmodule (ofSSKEObj A).grading
      ((ofSSKECarrierEquiv A).symm (u, 0)) ((ofSSKECarrierEquiv A).symm (v, 0))

private def functorLCompFunctorBApp {F : Type u} [Field F] (A : SSKEObj F) :
    (functorL (F := F) ⋙ functorB (F := F)).obj A ≅ A where
  hom :=
    { δ₁ := ((derivedSubmodule (ofSSKEObj A).grading).liftQ
          ((LinearMap.fst F A.V A.W).comp (ofSSKECarrierEquiv A).toLinearMap) fun p hp ↦ by
            have hp' : (ofSSKECarrierEquiv A).symm (ofSSKECarrierEquiv A p) ∈
                derivedSubmodule (ofSSKEObj A).grading := by
              rw [LinearEquiv.symm_apply_apply]; exact hp
            exact (mem_ofSSKEDerivedSubmodule_iff A (ofSSKECarrierEquiv A p)).mp hp').comp
        (toSSKEVEquiv (ofSSKEObj A)).toLinearMap
      δ₂ := ((LinearMap.snd F A.V A.W).comp (ofSSKECarrierEquiv A).toLinearMap).comp
        ((derivedSubmodule (ofSSKEObj A).grading).subtype.comp
          (toSSKEWEquiv (ofSSKEObj A)).toLinearMap)
      isHomogeneous₁ := TauCeti.LinearMap.isHomogeneous_def.mpr fun i q hq ↦ by
        rcases (mem_quotientGrading_iff).mp hq with ⟨p, hp, rfl⟩
        have hp' : ofSSKECarrierEquiv A p ∈ directProdGrading A.𝒱 A.𝒲 i := hp
        rw [mem_directProdGrading_iff] at hp'; rw [add_zero]; exact hp'.1
      isHomogeneous₂ := TauCeti.LinearMap.isHomogeneous_def.mpr fun i w hw ↦ by
        have hw' : ofSSKECarrierEquiv A (toSSKEWEquiv (ofSSKEObj A) w).1 ∈
            directProdGrading A.𝒱 A.𝒲 i := hw
        rw [mem_directProdGrading_iff] at hw'; rw [add_zero]; exact hw'.2
      map_f := fun u v ↦ by
        let I := derivedSubmodule (ofSSKEObj A).grading
        let eV := toSSKEVEquiv (ofSSKEObj A)
        obtain ⟨p₁, hp₁⟩ := Submodule.Quotient.mk_surjective I (eV u)
        obtain ⟨p₂, hp₂⟩ := Submodule.Quotient.mk_surjective I (eV v)
        have hu : u = eV.symm (Submodule.Quotient.mk p₁) :=
          eV.injective (hp₁.symm.trans (eV.apply_symm_apply _).symm)
        have hv : v = eV.symm (Submodule.Quotient.mk p₂) :=
          eV.injective (hp₂.symm.trans (eV.apply_symm_apply _).symm)
        rw [hu, hv]
        have h1 : (((functorL (F := F) ⋙ functorB (F := F)).obj A).f
            (eV.symm (Submodule.Quotient.mk p₁)) (eV.symm (Submodule.Quotient.mk p₂))) =
            (toSSKEWEquiv (ofSSKEObj A)).symm
              ⟨bracket (ofSSKEObj A).grading p₁ p₂,
                bracket_mem_derivedSubmodule (ofSSKEObj A).grading p₁ p₂⟩ :=
          toSSKEObj_f_mkQ (ofSSKEObj A) p₁ p₂
        change ((ofSSKECarrierEquiv A
            (toSSKEWEquiv (ofSSKEObj A)
              (((functorL (F := F) ⋙ functorB (F := F)).obj A).f
                (eV.symm (Submodule.Quotient.mk p₁))
                (eV.symm (Submodule.Quotient.mk p₂)))).1)).2 =
          A.f (ofSSKECarrierEquiv A p₁).1 (ofSSKECarrierEquiv A p₂).1
        rw [h1, LinearEquiv.apply_symm_apply]
        change (ofSSKECarrierEquiv A (bracket (ofSSKEObj A).grading p₁ p₂)).2 =
          A.f (ofSSKECarrierEquiv A p₁).1 (ofSSKECarrierEquiv A p₂).1
        rw [ofSSKEObj_bracket, LinearEquiv.apply_symm_apply] }
  inv :=
    { δ₁ := (toSSKEVEquiv (ofSSKEObj A)).symm.toLinearMap.comp
        ((derivedSubmodule (ofSSKEObj A).grading).mkQ.comp
          ((ofSSKECarrierEquiv A).symm.toLinearMap.comp (LinearMap.inl F A.V A.W)))
      δ₂ := (toSSKEWEquiv (ofSSKEObj A)).symm.toLinearMap.comp
        (((ofSSKECarrierEquiv A).symm.toLinearMap.comp (LinearMap.inr F A.V A.W)).codRestrict _
          fun w ↦ (mem_ofSSKEDerivedSubmodule_iff A (0, w)).mpr rfl)
      isHomogeneous₁ := TauCeti.LinearMap.isHomogeneous_def.mpr fun i u hu ↦ by
        rw [add_zero]
        exact (mem_quotientGrading_iff).mpr
          ⟨(ofSSKECarrierEquiv A).symm (u, 0),
            (mem_directProdGrading_iff).mpr ⟨hu, zero_mem _⟩, rfl⟩
      isHomogeneous₂ := TauCeti.LinearMap.isHomogeneous_def.mpr fun i w hw ↦ by
        rw [add_zero]; exact (mem_directProdGrading_iff).mpr ⟨zero_mem _, hw⟩
      map_f := fun u v ↦ by
        have h1 : (((functorL (F := F) ⋙ functorB (F := F)).obj A).f
            ((toSSKEVEquiv (ofSSKEObj A)).symm
              (Submodule.Quotient.mk ((ofSSKECarrierEquiv A).symm (u, 0))))
            ((toSSKEVEquiv (ofSSKEObj A)).symm
              (Submodule.Quotient.mk ((ofSSKECarrierEquiv A).symm (v, 0))))) =
            (toSSKEWEquiv (ofSSKEObj A)).symm
              ⟨bracket (ofSSKEObj A).grading ((ofSSKECarrierEquiv A).symm (u, 0))
                  ((ofSSKECarrierEquiv A).symm (v, 0)),
                bracket_mem_derivedSubmodule (ofSSKEObj A).grading
                  ((ofSSKECarrierEquiv A).symm (u, 0)) ((ofSSKECarrierEquiv A).symm (v, 0))⟩ :=
          toSSKEObj_f_mkQ (ofSSKEObj A) ((ofSSKECarrierEquiv A).symm (u, 0))
            ((ofSSKECarrierEquiv A).symm (v, 0))
        refine (toSSKEWEquiv (ofSSKEObj A)).injective (Subtype.ext ?_)
        change (toSSKEWEquiv (ofSSKEObj A)
          ((toSSKEWEquiv (ofSSKEObj A)).symm
            ⟨(ofSSKECarrierEquiv A).symm (0, A.f u v),
              (mem_ofSSKEDerivedSubmodule_iff A (0, A.f u v)).mpr rfl⟩)).1 =
          (toSSKEWEquiv (ofSSKEObj A)
            (((functorL (F := F) ⋙ functorB (F := F)).obj A).f
              ((toSSKEVEquiv (ofSSKEObj A)).symm
                (Submodule.Quotient.mk ((ofSSKECarrierEquiv A).symm (u, 0))))
              ((toSSKEVEquiv (ofSSKEObj A)).symm
                (Submodule.Quotient.mk ((ofSSKECarrierEquiv A).symm (v, 0)))))).1
        rw [h1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        change (ofSSKECarrierEquiv A).symm (0, A.f u v) =
          bracket (ofSSKEObj A).grading ((ofSSKECarrierEquiv A).symm (u, 0))
            ((ofSSKECarrierEquiv A).symm (v, 0))
        rw [ofSSKEObj_bracket, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] }
  hom_inv_id := SSKEHom.ext
    (LinearMap.ext fun q ↦ by
      let I := derivedSubmodule (ofSSKEObj A).grading
      let eV := toSSKEVEquiv (ofSSKEObj A)
      obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective I (eV q)
      have hq : q = eV.symm (Submodule.Quotient.mk p) :=
        eV.injective (hp.symm.trans (eV.apply_symm_apply _).symm)
      rw [hq]
      change eV.symm (I.mkQ ((ofSSKECarrierEquiv A).symm ((ofSSKECarrierEquiv A p).1, 0))) =
        eV.symm (Submodule.Quotient.mk p)
      refine congrArg eV.symm ((Submodule.Quotient.eq I).mpr ?_)
      have h0 : (ofSSKECarrierEquiv A
          ((ofSSKECarrierEquiv A).symm ((ofSSKECarrierEquiv A p).1, 0) - p)).1 = 0 := by
        simp
      have hmem := (mem_ofSSKEDerivedSubmodule_iff A _).mpr h0
      rw [LinearEquiv.symm_apply_apply] at hmem
      exact hmem)
    (LinearMap.ext fun w ↦ (toSSKEWEquiv (ofSSKEObj A)).injective (Subtype.ext <| by
      let eW := toSSKEWEquiv (ofSSKEObj A)
      change (eW (eW.symm ⟨(ofSSKECarrierEquiv A).symm
          (0, (ofSSKECarrierEquiv A (eW w).1).2), _⟩)).1 = (eW w).1
      rw [eW.apply_symm_apply]
      have hw2 : (ofSSKECarrierEquiv A).symm (ofSSKECarrierEquiv A (eW w).1) ∈
          derivedSubmodule (ofSSKEObj A).grading := by
        rw [LinearEquiv.symm_apply_apply]; exact (eW w).2
      have hw1 : (ofSSKECarrierEquiv A (eW w).1).1 = 0 :=
        (mem_ofSSKEDerivedSubmodule_iff A (ofSSKECarrierEquiv A (eW w).1)).mp hw2
      exact (ofSSKECarrierEquiv A).injective (Prod.ext hw1.symm rfl)))
  inv_hom_id := SSKEHom.ext
    (LinearMap.ext fun u ↦ by
      have hker : derivedSubmodule (ofSSKEObj A).grading ≤
          ((LinearMap.fst F A.V A.W).comp (ofSSKECarrierEquiv A).toLinearMap).ker :=
        fun p hp ↦ by
          have hp' : (ofSSKECarrierEquiv A).symm (ofSSKECarrierEquiv A p) ∈
              derivedSubmodule (ofSSKEObj A).grading := by
            rw [LinearEquiv.symm_apply_apply]; exact hp
          exact (mem_ofSSKEDerivedSubmodule_iff A (ofSSKECarrierEquiv A p)).mp hp'
      have hq : (toSSKEVEquiv (ofSSKEObj A))
          ((toSSKEVEquiv (ofSSKEObj A)).symm
            ((derivedSubmodule (ofSSKEObj A).grading).mkQ
              ((ofSSKECarrierEquiv A).symm (u, 0)))) =
          (derivedSubmodule (ofSSKEObj A).grading).mkQ
            ((ofSSKECarrierEquiv A).symm (u, 0)) :=
        LinearEquiv.apply_symm_apply _ _
      change ((derivedSubmodule (ofSSKEObj A).grading).liftQ
          ((LinearMap.fst F A.V A.W).comp (ofSSKECarrierEquiv A).toLinearMap) hker)
        ((toSSKEVEquiv (ofSSKEObj A))
          ((toSSKEVEquiv (ofSSKEObj A)).symm
            ((derivedSubmodule (ofSSKEObj A).grading).mkQ
              ((ofSSKECarrierEquiv A).symm (u, 0))))) = u
      rw [hq]
      rfl)
    (LinearMap.ext fun w ↦ by
      have hw : (toSSKEWEquiv (ofSSKEObj A))
          ((toSSKEWEquiv (ofSSKEObj A)).symm
            ⟨(ofSSKECarrierEquiv A).symm (0, w),
              (mem_ofSSKEDerivedSubmodule_iff A (0, w)).mpr rfl⟩) =
          ⟨(ofSSKECarrierEquiv A).symm (0, w),
            (mem_ofSSKEDerivedSubmodule_iff A (0, w)).mpr rfl⟩ :=
        LinearEquiv.apply_symm_apply _ _
      change (ofSSKECarrierEquiv A
        ((toSSKEWEquiv (ofSSKEObj A)
          ((toSSKEWEquiv (ofSSKEObj A)).symm
            ⟨(ofSSKECarrierEquiv A).symm (0, w),
              (mem_ofSSKEDerivedSubmodule_iff A (0, w)).mpr rfl⟩)).1)).2 = w
      rw [hw]
      rfl)

/-- Natural isomorphism `functorL ⋙ functorB ≅ 𝟭 (SSKEObj F)`. -/
def functorL_comp_functorB_iso {F : Type u} [Field F] :
    functorL (F := F) ⋙ functorB (F := F) ≅ 𝟭 (SSKEObj F) :=
  NatIso.ofComponents functorLCompFunctorBApp fun {A B} φ ↦ SSKEHom.ext
    (LinearMap.ext fun q ↦ by
      obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective
        (derivedSubmodule (ofSSKEObj A).grading) (toSSKEVEquiv (ofSSKEObj A) q)
      have hq : q = (toSSKEVEquiv (ofSSKEObj A)).symm (Submodule.Quotient.mk p) :=
        (toSSKEVEquiv (ofSSKEObj A)).injective
          (hp.symm.trans ((toSSKEVEquiv (ofSSKEObj A)).apply_symm_apply _).symm)
      have hp' : p = (ofSSKECarrierEquiv A).symm (ofSSKECarrierEquiv A p) :=
        ((ofSSKECarrierEquiv A).symm_apply_apply p).symm
      rw [hq]
      have h1 : ((functorL (F := F) ⋙ functorB (F := F)).map φ).δ₁
          ((toSSKEVEquiv (ofSSKEObj A)).symm (Submodule.Quotient.mk p)) =
          (toSSKEVEquiv (ofSSKEObj B)).symm
            (Submodule.Quotient.mk (SN2Obj.homVal (ofSSKEHom φ) p)) :=
        toSSKEHom_δ₁_apply (ofSSKEHom φ) p
      change (functorLCompFunctorBApp B).hom.δ₁
          (((functorL (F := F) ⋙ functorB (F := F)).map φ).δ₁
            ((toSSKEVEquiv (ofSSKEObj A)).symm (Submodule.Quotient.mk p))) =
        φ.δ₁ (ofSSKECarrierEquiv A p).1
      rw [h1]
      change (ofSSKECarrierEquiv B (SN2Obj.homVal (ofSSKEHom φ) p)).1 =
        φ.δ₁ (ofSSKECarrierEquiv A p).1
      conv_lhs => rw [hp', ofSSKEHom_apply])
    (LinearMap.ext fun w ↦ by
      have hw : w = (toSSKEWEquiv (ofSSKEObj A)).symm (toSSKEWEquiv (ofSSKEObj A) w) :=
        ((toSSKEWEquiv (ofSSKEObj A)).symm_apply_apply w).symm
      have hp' : (toSSKEWEquiv (ofSSKEObj A) w).1 =
          (ofSSKECarrierEquiv A).symm
            (ofSSKECarrierEquiv A (toSSKEWEquiv (ofSSKEObj A) w).1) :=
        ((ofSSKECarrierEquiv A).symm_apply_apply _).symm
      have h2 : toSSKEWEquiv (ofSSKEObj B)
          (((functorL (F := F) ⋙ functorB (F := F)).map φ).δ₂
            ((toSSKEWEquiv (ofSSKEObj A)).symm (toSSKEWEquiv (ofSSKEObj A) w))) =
          ⟨SN2Obj.homVal (ofSSKEHom φ) (toSSKEWEquiv (ofSSKEObj A) w).1,
            hom_map_derivedSubmodule_le (ofSSKEHom φ) (toSSKEWEquiv (ofSSKEObj A) w).2⟩ :=
        toSSKEHom_δ₂_apply (ofSSKEHom φ) (toSSKEWEquiv (ofSSKEObj A) w)
      change (ofSSKECarrierEquiv B ((toSSKEWEquiv (ofSSKEObj B)
          (((functorL (F := F) ⋙ functorB (F := F)).map φ).δ₂ w)).1)).2 =
        φ.δ₂ (ofSSKECarrierEquiv A ((toSSKEWEquiv (ofSSKEObj A) w).1)).2
      conv_lhs => rw [hw, h2]
      change (ofSSKECarrierEquiv B
        (SN2Obj.homVal (ofSSKEHom φ) (toSSKEWEquiv (ofSSKEObj A) w).1)).2 =
        φ.δ₂ (ofSSKECarrierEquiv A (toSSKEWEquiv (ofSSKEObj A) w).1).2
      conv_lhs => rw [hp', ofSSKEHom_apply])

/-- The functor $\mathcal{B} : \mathcal{SN}_2 \to \mathcal{SSKE}$ is essentially surjective
(Theorem `\label{th33}`(1)). -/
theorem functorB_essSurj {F : Type u} [Field F] : (functorB (F := F)).EssSurj where
  mem_essImage A := ⟨(functorL (F := F)).obj A, ⟨functorL_comp_functorB_iso.app A⟩⟩

private lemma exists_graded_compl_derived {F : Type u} [Field F] (L : SN2Obj F) :
    ∃ U : Submodule F L.carrier,
      IsCompl (derivedSubmodule L.grading) U ∧ Superalgebra.IsGradedSubmodule L.grading U := by
  let I := derivedSubmodule L.grading
  have hI := isGradedSubmodule_derivedSubmodule L.grading
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (I.comap (L.grading 0).subtype)
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (I.comap (L.grading 1).subtype)
  let U₀ : Submodule F L.carrier := C₀.map (L.grading 0).subtype
  let U₁ : Submodule F L.carrier := C₁.map (L.grading 1).subtype
  have hp01 : ∀ {v₀ v₁ : L.carrier}, v₀ ∈ L.grading 0 → v₁ ∈ L.grading 1 →
      proj L.grading 0 (v₀ + v₁) = v₀ ∧ proj L.grading 1 (v₀ + v₁) = v₁ := fun hv₀ hv₁ ↦
    ⟨by rw [map_add, proj_of_mem_same L.grading hv₀,
          proj_of_mem_ne L.grading hv₁ (by decide : (1 : ZMod 2) ≠ 0), add_zero],
     by rw [map_add, proj_of_mem_ne L.grading hv₀ (by decide : (0 : ZMod 2) ≠ 1),
          proj_of_mem_same L.grading hv₁, zero_add]⟩
  refine ⟨U₀ ⊔ U₁,
    ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_), codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩, ?_⟩
  · rintro x ⟨hxI, hxU⟩
    rcases Submodule.mem_sup.mp hxU with ⟨_, ⟨⟨v₀, hv₀⟩, hv₀C, rfl⟩, _, ⟨⟨v₁, hv₁⟩, hv₁C, rfl⟩, rfl⟩
    simp only [Submodule.coe_subtype] at hxI ⊢
    obtain ⟨hp₀, hp₁⟩ := hp01 hv₀ hv₁
    have hv₀I : (⟨v₀, hv₀⟩ : L.grading 0) ∈ I.comap (L.grading 0).subtype := by
      change v₀ ∈ I; simpa only [hp₀] using hI 0 (v₀ + v₁) hxI
    have hv₁I : (⟨v₁, hv₁⟩ : L.grading 1) ∈ I.comap (L.grading 1).subtype := by
      change v₁ ∈ I; simpa only [hp₁] using hI 1 (v₀ + v₁) hxI
    have hv₀0 : v₀ = 0 :=
      congrArg Subtype.val ((Submodule.mem_bot F).mp (hC₀.disjoint.le_bot ⟨hv₀I, hv₀C⟩))
    have hv₁0 : v₁ = 0 :=
      congrArg Subtype.val ((Submodule.mem_bot F).mp (hC₁.disjoint.le_bot ⟨hv₁I, hv₁C⟩))
    simp [hv₀0, hv₁0]
  · have hLi : ∀ (i : ZMod 2) (C : Submodule F (L.grading i)),
        IsCompl (I.comap (L.grading i).subtype) C → L.grading i ≤ I ⊔ C.map (L.grading i).subtype :=
      fun i C hC x hx ↦ by
        rcases Submodule.mem_sup.mp (by rw [hC.codisjoint.eq_top]; trivial :
            (⟨x, hx⟩ : L.grading i) ∈ I.comap (L.grading i).subtype ⊔ C) with ⟨a, ha, b, hb, hab⟩
        have hx' : x = (a : L.carrier) + (b : L.carrier) := (congrArg Subtype.val hab).symm
        rw [hx']; exact Submodule.add_mem_sup ha (Submodule.mem_map_of_mem hb)
    have htop : (⊤ : Submodule F L.carrier) ≤ (I ⊔ U₀) ⊔ (I ⊔ U₁) := by
      rw [← Superalgebra.sup_eq_top L.grading]
      exact sup_le (le_trans (hLi 0 C₀ hC₀) le_sup_left) (le_trans (hLi 1 C₁ hC₁) le_sup_right)
    have hassoc : (I ⊔ U₀) ⊔ (I ⊔ U₁) = I ⊔ (U₀ ⊔ U₁) := by ac_rfl
    exact fun x hx ↦ hassoc ▸ htop hx
  · intro i x hxU
    rcases Submodule.mem_sup.mp hxU with ⟨_, ⟨⟨v₀, hv₀⟩, hv₀C, rfl⟩, _, ⟨⟨v₁, hv₁⟩, hv₁C, rfl⟩, rfl⟩
    simp only [Submodule.coe_subtype]
    obtain ⟨hp₀, hp₁⟩ := hp01 hv₀ hv₁
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [hp₀]; exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hv₀C)
    · rw [hp₁]; exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hv₁C)

/-- Every class-two nilpotent Lie superalgebra `L` is isomorphic in $\mathcal{SN}_2$ to
`L_{f_L} = functorL.obj (functorB.obj L)`. -/
theorem obj_iso_functorL_functorB {F : Type u} [Field F] (L : SN2Obj F) :
    Nonempty (L ≅ (functorL (F := F)).obj ((functorB (F := F)).obj L)) := by
  have hI := isGradedSubmodule_derivedSubmodule L.grading
  obtain ⟨U, hcompl, hU⟩ := exists_graded_compl_derived L
  let eQ : (L.carrier ⧸ derivedSubmodule L.grading) ≃ₗ[F] U :=
    (derivedSubmodule L.grading).quotientEquivOfIsCompl U hcompl
  let pI : L.carrier →ₗ[F] derivedSubmodule L.grading :=
    (derivedSubmodule L.grading).projectionOnto U hcompl
  let pU : L.carrier →ₗ[F] U := U.projectionOnto (derivedSubmodule L.grading) hcompl.symm
  have hp_sum : ∀ x : L.carrier, (pI x : L.carrier) + (pU x : L.carrier) = x :=
    Submodule.projection_add_projection_eq_self hcompl
  have hpU_homog : ∀ (i : ZMod 2) (x : L.carrier),
      x ∈ L.grading i → (pU x : L.carrier) ∈ L.grading i := by
    intro i x hx
    have hdiff_I : proj L.grading (i + 1) (pU x : L.carrier) ∈ derivedSubmodule L.grading := by
      have ha := hI (i + 1) (pI x : L.carrier) (pI x).2
      have hb : proj L.grading (i + 1) ((pI x : L.carrier) + (pU x : L.carrier)) = 0 := by
        rw [hp_sum x]; exact proj_of_mem_ne L.grading hx (zmod2_ne_add_one i)
      rw [map_add, add_eq_zero_iff_eq_neg] at hb
      rw [← neg_neg (proj L.grading (i + 1) (pU x : L.carrier)), ← hb]
      exact (derivedSubmodule L.grading).neg_mem ha
    have hzero : proj L.grading (i + 1) (pU x : L.carrier) = 0 :=
      (Submodule.mem_bot F).mp (hcompl.disjoint.le_bot ⟨hdiff_I, hU (i + 1) _ (pU x).2⟩)
    rw [← proj_zero_add_proj_one L.grading (pU x : L.carrier)]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [show (0 : ZMod 2) + 1 = 1 by decide] at hzero
      rw [hzero, add_zero]; exact proj_mem L.grading 0 _
    · rw [show (1 : ZMod 2) + 1 = 0 by decide] at hzero
      rw [hzero, zero_add]; exact proj_mem L.grading 1 _
  have hpI_homog : ∀ (i : ZMod 2) (x : L.carrier),
      x ∈ L.grading i → (pI x : L.carrier) ∈ L.grading i := fun i x hx ↦ by
    rw [eq_sub_of_add_eq (hp_sum x)]; exact Submodule.sub_mem _ hx (hpU_homog i x hx)
  have hcl2 := (LieSuperalgebra.isNilpotentOfClassTwo_iff L.grading).mp L.isNilpotentOfClassTwo
  let homMap : L ⟶ (functorL (F := F)).obj ((functorB (F := F)).obj L) :=
    { toLinearMap := (ofSSKECarrierEquiv (toSSKEObj L)).symm.toLinearMap.comp
        (((toSSKEVEquiv L).symm.toLinearMap.comp (derivedSubmodule L.grading).mkQ).prod
          ((toSSKEWEquiv L).symm.toLinearMap.comp pI))
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i x hx ↦ by
        rw [add_zero]
        exact (mem_directProdGrading_iff).mpr
          ⟨(mem_quotientGrading_iff).mpr ⟨x, hx, rfl⟩, hpI_homog i x hx⟩
      map_bracket' := fun x y ↦ by
        have hbr := ofSSKEObj_bracket (toSSKEObj L)
          ((ofSSKECarrierEquiv (toSSKEObj L)).symm
            ((toSSKEVEquiv L).symm (Submodule.Quotient.mk x),
             (toSSKEWEquiv L).symm (pI x)))
          ((ofSSKECarrierEquiv (toSSKEObj L)).symm
            ((toSSKEVEquiv L).symm (Submodule.Quotient.mk y),
             (toSSKEWEquiv L).symm (pI y)))
        simp only [LinearEquiv.apply_symm_apply, toSSKEObj_f_mkQ] at hbr
        change (ofSSKECarrierEquiv (toSSKEObj L)).symm
            ((toSSKEVEquiv L).symm (Submodule.Quotient.mk (bracket L.grading x y)),
             (toSSKEWEquiv L).symm (pI (bracket L.grading x y))) =
          bracket (ofSSKEObj (toSSKEObj L)).grading
            ((ofSSKECarrierEquiv (toSSKEObj L)).symm
              ((toSSKEVEquiv L).symm (Submodule.Quotient.mk x),
               (toSSKEWEquiv L).symm (pI x)))
            ((ofSSKECarrierEquiv (toSSKEObj L)).symm
              ((toSSKEVEquiv L).symm (Submodule.Quotient.mk y),
               (toSSKEWEquiv L).symm (pI y)))
        rw [hbr]
        refine congrArg (ofSSKECarrierEquiv (toSSKEObj L)).symm (Prod.ext ?_ ?_)
        · rw [(Submodule.Quotient.mk_eq_zero (derivedSubmodule L.grading)).mpr
            (bracket_mem_derivedSubmodule L.grading x y), map_zero]
        · exact congrArg (toSSKEWEquiv L).symm
            (Submodule.projectionOnto_apply_of_mem_left hcompl
              (bracket_mem_derivedSubmodule L.grading x y)) }
  let invMap : (functorL (F := F)).obj ((functorB (F := F)).obj L) ⟶ L :=
    { toLinearMap :=
        ((U.subtype.comp (eQ.toLinearMap.comp (toSSKEVEquiv L).toLinearMap)).coprod
          ((derivedSubmodule L.grading).subtype.comp (toSSKEWEquiv L).toLinearMap)).comp
          (ofSSKECarrierEquiv (toSSKEObj L)).toLinearMap
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i p hp ↦ by
        rw [add_zero]
        have hp' := mem_directProdGrading_iff.mp hp
        rcases (mem_quotientGrading_iff).mp hp'.1 with ⟨x, hx, hxq⟩
        have hq : toSSKEVEquiv L (ofSSKECarrierEquiv (toSSKEObj L) p).1 =
            Submodule.Quotient.mk x := hxq.symm
        have heq : (eQ (toSSKEVEquiv L (ofSSKECarrierEquiv (toSSKEObj L) p).1) : L.carrier) =
            (pU x : L.carrier) := by
          rw [hq]
          exact congrArg Subtype.val
            ((derivedSubmodule L.grading).quotientEquivOfIsCompl_apply_mk hcompl x)
        change (eQ (toSSKEVEquiv L (ofSSKECarrierEquiv (toSSKEObj L) p).1) : L.carrier) +
          (toSSKEWEquiv L (ofSSKECarrierEquiv (toSSKEObj L) p).2).1 ∈ L.grading i
        rw [heq]
        exact Submodule.add_mem _ (hpU_homog i x hx) hp'.2
      map_bracket' := fun p q ↦ by
        let q₁ := toSSKEVEquiv L (ofSSKECarrierEquiv (toSSKEObj L) p).1
        let q₂ := toSSKEVEquiv L (ofSSKECarrierEquiv (toSSKEObj L) q).1
        let w₁ := toSSKEWEquiv L (ofSSKECarrierEquiv (toSSKEObj L) p).2
        let w₂ := toSSKEWEquiv L (ofSSKECarrierEquiv (toSSKEObj L) q).2
        have hbr0 : bracket ((functorL (F := F)).obj ((functorB (F := F)).obj L)).grading p q =
            (ofSSKECarrierEquiv (toSSKEObj L)).symm (0, toSSKEBilinearMap L q₁ q₂) :=
          ofSSKEObj_bracket (toSSKEObj L) p q
        rw [hbr0]
        change (eQ 0 : L.carrier) + (toSSKEBilinearMap L q₁ q₂ : L.carrier) =
          bracket L.grading ((eQ q₁ : L.carrier) + w₁.1) ((eQ q₂ : L.carrier) + w₂.1)
        have hbr : (toSSKEBilinearMap L q₁ q₂ : L.carrier) =
            bracket L.grading (eQ q₁ : L.carrier) (eQ q₂ : L.carrier) := by
          conv_lhs =>
            rw [← (derivedSubmodule L.grading).mk_quotientEquivOfIsCompl_apply hcompl q₁,
              ← (derivedSubmodule L.grading).mk_quotientEquivOfIsCompl_apply hcompl q₂,
              toSSKEBilinearMap_mkQ]
        rw [map_zero, Submodule.coe_zero, zero_add, hbr]
        simp only [map_add, LinearMap.add_apply]
        rw [bracket_eq_zero_of_mem_center_right L.grading (eQ q₁ : L.carrier) (hcl2.2 w₂.2),
          (mem_centerSubmodule_iff L.grading).mp (hcl2.2 w₁.2) (eQ q₂ : L.carrier),
          (mem_centerSubmodule_iff L.grading).mp (hcl2.2 w₁.2) w₂.1,
          add_zero, zero_add, add_zero] }
  refine ⟨{
    hom := homMap
    inv := invMap
    hom_inv_id := SN2Obj.hom_ext fun x ↦ by
      rw [SN2Obj.comp_apply, SN2Obj.id_apply]
      change (eQ (Submodule.Quotient.mk x) : L.carrier) + (pI x : L.carrier) = x
      rw [congrArg Subtype.val
        ((derivedSubmodule L.grading).quotientEquivOfIsCompl_apply_mk hcompl x), add_comm]
      exact hp_sum x
    inv_hom_id := SN2Obj.hom_ext fun p ↦ by
      rw [SN2Obj.comp_apply, SN2Obj.id_apply]
      refine congrArg (ofSSKECarrierEquiv (toSSKEObj L)).symm
        (Prod.ext (congrArg (toSSKEVEquiv L).symm ?_) (congrArg (toSSKEWEquiv L).symm ?_))
      · change Submodule.Quotient.mk
          ((eQ (toSSKEVEquiv L (ofSSKECarrierEquiv (toSSKEObj L) p).1) : L.carrier) +
            (toSSKEWEquiv L (ofSSKECarrierEquiv (toSSKEObj L) p).2).1) =
          toSSKEVEquiv L (ofSSKECarrierEquiv (toSSKEObj L) p).1
        rw [Submodule.Quotient.mk_add,
          (derivedSubmodule L.grading).mk_quotientEquivOfIsCompl_apply hcompl _,
          (Submodule.Quotient.mk_eq_zero (derivedSubmodule L.grading)).mpr
            (toSSKEWEquiv L (ofSSKECarrierEquiv (toSSKEObj L) p).2).2, add_zero]
      · change pI ((eQ (toSSKEVEquiv L (ofSSKECarrierEquiv (toSSKEObj L) p).1) : L.carrier) +
            (toSSKEWEquiv L (ofSSKECarrierEquiv (toSSKEObj L) p).2).1) =
          toSSKEWEquiv L (ofSSKECarrierEquiv (toSSKEObj L) p).2
        rw [map_add, (derivedSubmodule L.grading).projectionOnto_apply_right hcompl _,
          (derivedSubmodule L.grading).projectionOnto_apply_left hcompl _, zero_add] }⟩

/-- The functor $\mathcal{B} : \mathcal{SN}_2 \to \mathcal{SSKE}$ is full
(Theorem `\label{th33}`(1)). -/
theorem functorB_full {F : Type u} [Field F] : (functorB (F := F)).Full where
  map_surjective {L₁ L₂} φ := by
    obtain ⟨e₁⟩ := obj_iso_functorL_functorB L₁
    obtain ⟨e₂⟩ := obj_iso_functorL_functorB L₂
    let A₁ := (functorB (F := F)).obj L₁
    let A₂ := (functorB (F := F)).obj L₂
    let ψ := (functorB (F := F)).map e₁.inv ≫ φ ≫ (functorB (F := F)).map e₂.hom
    let ψ' :=
      (functorL_comp_functorB_iso.app A₁).inv ≫ ψ ≫ (functorL_comp_functorB_iso.app A₂).hom
    refine ⟨e₁.hom ≫ (functorL (F := F)).map ψ' ≫ e₂.inv, ?_⟩
    have hnat : ((functorL (F := F) ⋙ functorB (F := F)).map ψ') ≫
        (functorL_comp_functorB_iso.app A₂).hom =
        (functorL_comp_functorB_iso.app A₁).hom ≫ ψ' :=
      functorL_comp_functorB_iso.hom.naturality ψ'
    have hBψ' : (functorB (F := F)).map ((functorL (F := F)).map ψ') = ψ := by
      calc (functorB (F := F)).map ((functorL (F := F)).map ψ')
          = ((functorL (F := F) ⋙ functorB (F := F)).map ψ') ≫
              ((functorL_comp_functorB_iso.app A₂).hom ≫
                (functorL_comp_functorB_iso.app A₂).inv) := by simp
        _ = (functorL_comp_functorB_iso.app A₁).hom ≫ ψ' ≫
              (functorL_comp_functorB_iso.app A₂).inv := by
            rw [← Category.assoc, hnat, Category.assoc]
        _ = ψ := by
            dsimp only [ψ']
            rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
              Iso.hom_inv_id_assoc]
    rw [Functor.map_comp, Functor.map_comp, hBψ']
    dsimp only [ψ]
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      (functorB (F := F)).map_id, Category.id_comp, Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id, (functorB (F := F)).map_id, Category.comp_id]

/-- A morphism `δ : L ⟶ H` in $\mathcal{SN}_2$ is an isomorphism if and only if
$\mathcal{B}(\delta)$ is an isomorphism in $\mathcal{SSKE}$ (Theorem `\label{th33}`(2)). -/
theorem isIso_iff_functorB_map_isIso {F : Type u} [Field F] {L H : SN2Obj F} (δ : L ⟶ H) :
    CategoryTheory.IsIso δ ↔ CategoryTheory.IsIso ((functorB (F := F)).map δ) := by
  refine ⟨fun _ ↦ (functorB (F := F)).map_isIso δ, fun hB ↦ ?_⟩
  have : CategoryTheory.IsIso ((functorB (F := F)).map δ) := hB
  let ψ : (functorB (F := F)).obj H ⟶ (functorB (F := F)).obj L :=
    CategoryTheory.inv ((functorB (F := F)).map δ)
  let ψ₁ : (toSSKEObj H).V →ₗ[F] (toSSKEObj L).V := ψ.δ₁
  let ψ₂ : (toSSKEObj H).W →ₗ[F] (toSSKEObj L).W := ψ.δ₂
  let eVL := toSSKEVEquiv L
  let eVH := toSSKEVEquiv H
  let eWL := toSSKEWEquiv L
  let eWH := toSSKEWEquiv H
  have h1_inv : ∀ q, ψ₁ ((toSSKEHom δ).δ₁ q) = q := fun q ↦
    congrArg (fun α : (functorB (F := F)).obj L ⟶ (functorB (F := F)).obj L ↦ α.δ₁ q)
      (CategoryTheory.IsIso.hom_inv_id ((functorB (F := F)).map δ))
  have h1_surj : ∀ q, (toSSKEHom δ).δ₁ (ψ₁ q) = q := fun q ↦
    congrArg (fun α : (functorB (F := F)).obj H ⟶ (functorB (F := F)).obj H ↦ α.δ₁ q)
      (CategoryTheory.IsIso.inv_hom_id ((functorB (F := F)).map δ))
  have h2_inv : ∀ w, ψ₂ ((toSSKEHom δ).δ₂ w) = w := fun w ↦
    congrArg (fun α : (functorB (F := F)).obj L ⟶ (functorB (F := F)).obj L ↦ α.δ₂ w)
      (CategoryTheory.IsIso.hom_inv_id ((functorB (F := F)).map δ))
  have h2_surj : ∀ w, (toSSKEHom δ).δ₂ (ψ₂ w) = w := fun w ↦
    congrArg (fun α : (functorB (F := F)).obj H ⟶ (functorB (F := F)).obj H ↦ α.δ₂ w)
      (CategoryTheory.IsIso.inv_hom_id ((functorB (F := F)).map δ))
  have hinj : Function.Injective (SN2Obj.homVal δ) :=
    (injective_iff_map_eq_zero (SN2Obj.homVal δ).toLinearMap).mpr fun x hx ↦ by
      change SN2Obj.homVal δ x = 0 at hx
      have hxI : x ∈ derivedSubmodule L.grading := by
        have hq := congrArg eVL (h1_inv (eVL.symm (Submodule.Quotient.mk x)))
        rw [eVL.apply_symm_apply, toSSKEHom_δ₁_apply, hx, Submodule.Quotient.mk_zero] at hq
        have hzero : eVH.symm (0 : H.carrier ⧸ derivedSubmodule H.grading) = 0 :=
          map_zero eVH.symm
        rw [hzero, map_zero, map_zero] at hq
        exact (Submodule.Quotient.mk_eq_zero _).mp hq.symm
      have hw0 : (⟨x, hxI⟩ : ↥(derivedSubmodule L.grading)) = 0 := by
        have hw := congrArg eWL (h2_inv (eWL.symm ⟨x, hxI⟩))
        rw [eWL.apply_symm_apply] at hw
        have hzero : (toSSKEHom δ).δ₂ (eWL.symm ⟨x, hxI⟩) = 0 :=
          eWH.injective (Subtype.ext <| by rw [toSSKEHom_δ₂_apply]; exact hx)
        rw [hzero, map_zero, map_zero] at hw
        exact hw.symm
      exact congrArg Subtype.val hw0
  have hsurj : Function.Surjective (SN2Obj.homVal δ) := fun y ↦ by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (derivedSubmodule L.grading)
      (eVL (ψ₁ (eVH.symm (Submodule.Quotient.mk y))))
    have hdiff_mem : y - SN2Obj.homVal δ x ∈ derivedSubmodule H.grading := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      have hq := congrArg eVH (h1_surj (eVH.symm (Submodule.Quotient.mk y)))
      rw [eVH.apply_symm_apply] at hq
      have hxq : ψ₁ (eVH.symm (Submodule.Quotient.mk y)) = eVL.symm (Submodule.Quotient.mk x) :=
        eVL.injective (hx.symm.trans (eVL.apply_symm_apply _).symm)
      rw [hxq, toSSKEHom_δ₁_apply, eVH.apply_symm_apply] at hq
      exact hq.symm
    let wH : ↥(derivedSubmodule H.grading) := ⟨y - SN2Obj.homVal δ x, hdiff_mem⟩
    refine ⟨x + (eWL (ψ₂ (eWH.symm wH))).1, ?_⟩
    have hw := congrArg (fun z : (toSSKEObj H).W ↦ (eWH z).1) (h2_surj (eWH.symm wH))
    have hψw : ψ₂ (eWH.symm wH) = eWL.symm (eWL (ψ₂ (eWH.symm wH))) :=
      (eWL.symm_apply_apply _).symm
    rw [hψw, toSSKEHom_δ₂_apply, eWH.apply_symm_apply] at hw
    change SN2Obj.homVal δ (eWL (ψ₂ (eWH.symm wH))).1 = wH.1 at hw
    rw [map_add, hw, add_sub_cancel]
  let eLin : L.carrier ≃ₗ[F] H.carrier :=
    LinearEquiv.ofBijective (SN2Obj.homVal δ).toLinearMap ⟨hinj, hsurj⟩
  refine ⟨⟨
    { toLinearMap := eLin.symm.toLinearMap
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i y hy ↦ by
        rw [add_zero]
        have hmem : SN2Obj.homVal δ (eLin.symm y) ∈ H.grading i := by
          change eLin (eLin.symm y) ∈ H.grading i; rwa [eLin.apply_symm_apply]
        have hproj : ∀ j : ZMod 2, j ≠ i → proj L.grading j (eLin.symm y) = 0 := by
          intro j hji; apply hinj; rw [map_zero]
          have hj := (SN2Obj.homVal δ).map_mem_grading (proj_mem L.grading j (eLin.symm y))
          have hi := (SN2Obj.homVal δ).map_mem_grading (proj_mem L.grading i (eLin.symm y))
          have hsum : proj L.grading i (eLin.symm y) + proj L.grading j (eLin.symm y) =
              eLin.symm y := by
            rcases eq_zero_or_eq_one i with rfl | rfl <;>
              rcases eq_zero_or_eq_one j with rfl | rfl
            · exact absurd rfl hji
            · exact proj_zero_add_proj_one L.grading _
            · rw [add_comm]; exact proj_zero_add_proj_one L.grading _
            · exact absurd rfl hji
          have hsub : SN2Obj.homVal δ (proj L.grading j (eLin.symm y)) =
              SN2Obj.homVal δ (eLin.symm y) - SN2Obj.homVal δ (proj L.grading i (eLin.symm y)) :=
            eq_sub_of_add_eq' (by rw [← map_add, hsum])
          have hboth : SN2Obj.homVal δ (proj L.grading j (eLin.symm y)) ∈
              H.grading i ⊓ H.grading j := ⟨hsub ▸ Submodule.sub_mem _ hmem hi, hj⟩
          have hdisj : H.grading i ⊓ H.grading j = ⊥ := by
            rcases eq_zero_or_eq_one i with rfl | rfl <;>
              rcases eq_zero_or_eq_one j with rfl | rfl
            · exact absurd rfl hji
            · exact Superalgebra.inf_eq_bot H.grading
            · rw [inf_comm]; exact Superalgebra.inf_eq_bot H.grading
            · exact absurd rfl hji
          rwa [hdisj, Submodule.mem_bot] at hboth
        change eLin.symm y ∈ L.grading i
        rw [← proj_zero_add_proj_one L.grading (eLin.symm y)]
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [hproj 1 (by decide), add_zero]; exact proj_mem L.grading 0 _
        · rw [hproj 0 (by decide), zero_add]; exact proj_mem L.grading 1 _
      map_bracket' := fun y₁ y₂ ↦ hinj <| by
        have happly : ∀ z : H.carrier, SN2Obj.homVal δ (eLin.symm z) = z := eLin.apply_symm_apply
        change SN2Obj.homVal δ (eLin.symm (bracket H.grading y₁ y₂)) =
          SN2Obj.homVal δ (bracket L.grading (eLin.symm y₁) (eLin.symm y₂))
        rw [happly, (SN2Obj.homVal δ).map_bracket, happly, happly] },
    SN2Obj.hom_ext fun x ↦ by
      rw [SN2Obj.comp_apply, SN2Obj.id_apply]; exact eLin.symm_apply_apply x,
    SN2Obj.hom_ext fun y ↦ by
      rw [SN2Obj.comp_apply, SN2Obj.id_apply]; exact eLin.apply_symm_apply y⟩⟩

/-- The functor $\mathcal{B} : \mathcal{SN}_2 \to \mathcal{SSKE}$ reflects isomorphisms
(Theorem `\label{th33}`(2)). -/
theorem functorB_reflectsIsomorphisms {F : Type u} [Field F] :
    (functorB (F := F)).ReflectsIsomorphisms where
  reflects δ h := (isIso_iff_functorB_map_isIso δ).mpr h

/-- Two class-two nilpotent Lie superalgebras `L₁, L₂` are isomorphic in $\mathcal{SN}_2$ if
and only if `f_{L₁}` and `f_{L₂}` are isomorphic in $\mathcal{SSKE}$ (Corollary to
Theorem `\label{th33}`). -/
theorem nonempty_iso_iff_functorB {F : Type u} [Field F] (L₁ L₂ : SN2Obj F) :
    Nonempty (L₁ ≅ L₂) ↔ Nonempty ((functorB (F := F)).obj L₁ ≅ (functorB (F := F)).obj L₂) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨(functorB (F := F)).mapIso e⟩, fun ⟨α⟩ ↦ ?_⟩
  obtain ⟨δ, hδ⟩ := (functorB_full (F := F)).map_surjective α.hom
  have hIso : CategoryTheory.IsIso δ := (isIso_iff_functorB_map_isIso δ).mpr (hδ ▸ inferInstance)
  exact ⟨CategoryTheory.asIso δ⟩

end FunctorProperties

/-! ### Section 5: Dimension-graded subcategories $\mathcal{SN}_2(m \mid n, r \mid s)$ and
$\mathcal{SSKE}(m - r \mid n - s, r \mid s)$ -/

section DimensionRestricted

universe u

open CategoryTheory

/-- An object of the full subcategory $\mathcal{SN}_2(m \mid n, r \mid s)$: a class-two nilpotent
Lie superalgebra of superdimension `(m | n)` whose derived subalgebra has superdimension
`(r | s)`. -/
structure SN2DimObj (F : Type u) [Field F] (m n r s : ℕ) extends SN2Obj F where
  /-- Even dimension `dim L₀ = m`. -/
  finrank_even : Module.finrank F (grading 0) = m
  /-- Odd dimension `dim L₁ = n`. -/
  finrank_odd : Module.finrank F (grading 1) = n
  /-- Even dimension `dim L²₀ = r`. -/
  finrank_derived_even :
    Module.finrank F (Superalgebra.subGrading grading (derivedSubmodule grading) 0) = r
  /-- Odd dimension `dim L²₁ = s`. -/
  finrank_derived_odd :
    Module.finrank F (Superalgebra.subGrading grading (derivedSubmodule grading) 1) = s

/-- Full subcategory structure on `SN2DimObj F m n r s`. -/
instance instCategorySN2DimObj {F : Type u} [Field F] {m n r s : ℕ} :
    CategoryTheory.Category (SN2DimObj F m n r s) where
  Hom L₁ L₂ := L₁.toSN2Obj ⟶ L₂.toSN2Obj
  id L := 𝟙 L.toSN2Obj
  comp f g := f ≫ g

/-- An object of the full subcategory $\mathcal{SSKE}(u_0 \mid u_1, r \mid s)$: an object
`f : V × V → W` of $\mathcal{SSKE}$ of dimension `(u₀ | u₁)` and rank `(r | s)`. -/
structure SSKEDimObj (F : Type u) [Field F] (u₀ u₁ r s : ℕ) extends SSKEObj F where
  /-- Even domain dimension `dim V₀ = u₀`. -/
  finrank_V_even : Module.finrank F (𝒱 0) = u₀
  /-- Odd domain dimension `dim V₁ = u₁`. -/
  finrank_V_odd : Module.finrank F (𝒱 1) = u₁
  /-- Even codomain dimension `dim W₀ = r`. -/
  finrank_W_even : Module.finrank F (𝒲 0) = r
  /-- Odd codomain dimension `dim W₁ = s`. -/
  finrank_W_odd : Module.finrank F (𝒲 1) = s

/-- Full subcategory structure on `SSKEDimObj F u₀ u₁ r s`. -/
instance instCategorySSKEDimObj {F : Type u} [Field F] {u₀ u₁ r s : ℕ} :
    CategoryTheory.Category (SSKEDimObj F u₀ u₁ r s) where
  Hom A B := A.toSSKEObj ⟶ B.toSSKEObj
  id A := 𝟙 A.toSSKEObj
  comp f g := f ≫ g

private lemma finrank_prod_eq {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [Module.Finite F M] [AddCommGroup N] [Module F N] [Module.Finite F N] :
    Module.finrank F (M × N) = Module.finrank F M + Module.finrank F N :=
  Module.finrank_prod

private lemma finrank_quotient_eq {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    [Module.Finite F M] (N : Submodule F M) :
    Module.finrank F (M ⧸ N) + Module.finrank F N = Module.finrank F M := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl N
  have hinj : Function.Injective (N.subtype.coprod C.subtype) := by
    refine (injective_iff_map_eq_zero _).mpr fun ⟨x, y⟩ hxy ↦ ?_
    have h1 : (x : M) = -(y : M) := eq_neg_of_add_eq_zero_left hxy
    have hxC : (x : M) ∈ C := h1 ▸ C.neg_mem y.2
    have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot F).mp (hC.disjoint.le_bot ⟨x.2, hxC⟩))
    have hy0 : y = 0 := Subtype.ext (neg_eq_zero.mp (by simpa [hx0] using h1.symm))
    exact Prod.ext hx0 hy0
  have hsurj : Function.Surjective (N.subtype.coprod C.subtype) := fun z ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp
      (by rw [hC.codisjoint.eq_top]; trivial : z ∈ N ⊔ C)
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  let e : (↥N × ↥C) ≃ₗ[F] M := LinearEquiv.ofBijective (N.subtype.coprod C.subtype) ⟨hinj, hsurj⟩
  rw [(N.quotientEquivOfIsCompl C hC).finrank_eq, add_comm, ← finrank_prod_eq, e.finrank_eq]

private noncomputable def subGradingEquivComap {F M : Type*} [Field F] [AddCommGroup M]
    [Module F M] (ℒ : ZMod 2 → Submodule F M) (I : Submodule F M) (i : ZMod 2) :
    ↥(Superalgebra.subGrading ℒ I i) ≃ₗ[F]
      ↥(I.comap (ℒ i).subtype : Submodule F (ℒ i)) where
  toFun w := ⟨⟨w.1.1, w.2⟩, w.1.2⟩
  invFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def quotientGradingEquivQuot {F M : Type*} [Field F] [AddCommGroup M]
    [Module F M] (ℒ : ZMod 2 → Submodule F M) (I : Submodule F M) (i : ZMod 2) :
    ((ℒ i) ⧸ (I.comap (ℒ i).subtype : Submodule F (ℒ i))) ≃ₗ[F]
      ↥(quotientGrading ℒ I i) := by
  let φ : ↥(ℒ i) →ₗ[F] ↥(quotientGrading ℒ I i) :=
    { toFun := fun x ↦ ⟨I.mkQ x.1, (mem_quotientGrading_iff).mpr ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add I.mkQ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul I.mkQ c _) }
  have hker : LinearMap.ker φ = (I.comap (ℒ i).subtype : Submodule F (ℒ i)) := by
    ext x; simp [φ, Submodule.Quotient.mk_eq_zero]
  have hsurj : Function.Surjective φ := by
    rintro ⟨q, hq⟩
    rcases (mem_quotientGrading_iff).mp hq with ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)

private lemma finrank_quotientGrading_eq {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    [Module.Finite F M] (ℒ : ZMod 2 → Submodule F M) (I : Submodule F M) (i : ZMod 2) :
    Module.finrank F (quotientGrading ℒ I i) =
      Module.finrank F (ℒ i) - Module.finrank F (Superalgebra.subGrading ℒ I i) := by
  have h1 := finrank_quotient_eq (I.comap (ℒ i).subtype : Submodule F (ℒ i))
  rw [(quotientGradingEquivQuot ℒ I i).finrank_eq, ← (subGradingEquivComap ℒ I i).finrank_eq] at h1
  exact Nat.eq_sub_of_add_eq h1

private noncomputable def directProdGradingEquiv {F V W : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (𝒱 : ZMod 2 → Submodule F V)
    (𝒲 : ZMod 2 → Submodule F W) (i : ZMod 2) :
    ↥(directProdGrading 𝒱 𝒲 i) ≃ₗ[F] ↥(𝒱 i) × ↥(𝒲 i) where
  toFun p := (⟨p.1.1, (mem_directProdGrading_iff.mp p.2).1⟩,
    ⟨p.1.2, (mem_directProdGrading_iff.mp p.2).2⟩)
  invFun q := ⟨(q.1.1, q.2.1), (mem_directProdGrading_iff).mpr ⟨q.1.2, q.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def ofSSKEDerivedGradingEquiv {F : Type u} [Field F] (A : SSKEObj F)
    (i : ZMod 2) :
    ↥(Superalgebra.subGrading (ofSSKEObj A).grading
        (derivedSubmodule (ofSSKEObj A).grading) i) ≃ₗ[F] ↥(A.𝒲 i) where
  toFun z := ⟨(ofSSKECarrierEquiv A z.1.1).2, (mem_directProdGrading_iff.mp z.2).2⟩
  invFun w := ⟨⟨(ofSSKECarrierEquiv A).symm (0, w.1),
      (mem_ofSSKEDerivedSubmodule_iff A (0, w.1)).mpr rfl⟩,
    (mem_directProdGrading_iff).mpr ⟨zero_mem _, w.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    rcases z with ⟨⟨p, hmem⟩, _⟩
    have hp : (ofSSKECarrierEquiv A).symm (ofSSKECarrierEquiv A p) ∈
        derivedSubmodule (ofSSKEObj A).grading := by simpa using hmem
    have hv : (ofSSKECarrierEquiv A p).1 = 0 :=
      (mem_ofSSKEDerivedSubmodule_iff A (ofSSKECarrierEquiv A p)).mp hp
    ext
    refine (ofSSKECarrierEquiv A).injective (Prod.ext hv.symm rfl)
  right_inv _ := rfl

/-- Restriction of $\mathcal{B}$ to $\mathcal{SN}_2(m \mid n, r \mid s) \to
\mathcal{SSKE}(m - r \mid n - s, r \mid s)$ (Final Theorem of Section 2). -/
@[expose] def restrictedFunctorB {F : Type u} [Field F] (m n r s : ℕ) :
    SN2DimObj F m n r s ⥤ SSKEDimObj F (m - r) (n - s) r s where
  obj L :=
    { toSSKEObj := toSSKEObj L.toSN2Obj
      finrank_V_even := by
        change Module.finrank F
          (quotientGrading L.toSN2Obj.grading (derivedSubmodule L.toSN2Obj.grading) 0) = m - r
        rw [finrank_quotientGrading_eq, L.finrank_even, L.finrank_derived_even]
      finrank_V_odd := by
        change Module.finrank F
          (quotientGrading L.toSN2Obj.grading (derivedSubmodule L.toSN2Obj.grading) 1) = n - s
        rw [finrank_quotientGrading_eq, L.finrank_odd, L.finrank_derived_odd]
      finrank_W_even := by
        change Module.finrank F
          (Superalgebra.subGrading L.toSN2Obj.grading (derivedSubmodule L.toSN2Obj.grading) 0) = r
        exact L.finrank_derived_even
      finrank_W_odd := by
        change Module.finrank F
          (Superalgebra.subGrading L.toSN2Obj.grading (derivedSubmodule L.toSN2Obj.grading) 1) = s
        exact L.finrank_derived_odd }
  map := toSSKEHom
  map_id L := (functorB (F := F)).map_id L.toSN2Obj
  map_comp f g := (functorB (F := F)).map_comp f g

/-- Restriction of $L_{(-)}$ to $\mathcal{SSKE}(m - r \mid n - s, r \mid s) \to
\mathcal{SN}_2(m \mid n, r \mid s)$ for `r ≤ m` and `s ≤ n`. -/
@[expose] def restrictedFunctorL {F : Type u} [Field F] {m n r s : ℕ} (hr : r ≤ m)
    (hs : s ≤ n) :
    SSKEDimObj F (m - r) (n - s) r s ⥤ SN2DimObj F m n r s where
  obj A :=
    { toSN2Obj := ofSSKEObj A.toSSKEObj
      finrank_even := by
        change Module.finrank F (directProdGrading A.𝒱 A.𝒲 0) = m
        rw [(directProdGradingEquiv A.𝒱 A.𝒲 0).finrank_eq, finrank_prod_eq,
          A.finrank_V_even, A.finrank_W_even, Nat.sub_add_cancel hr]
      finrank_odd := by
        change Module.finrank F (directProdGrading A.𝒱 A.𝒲 1) = n
        rw [(directProdGradingEquiv A.𝒱 A.𝒲 1).finrank_eq, finrank_prod_eq,
          A.finrank_V_odd, A.finrank_W_odd, Nat.sub_add_cancel hs]
      finrank_derived_even := by
        rw [(ofSSKEDerivedGradingEquiv A.toSSKEObj 0).finrank_eq, A.finrank_W_even]
      finrank_derived_odd := by
        rw [(ofSSKEDerivedGradingEquiv A.toSSKEObj 1).finrank_eq, A.finrank_W_odd] }
  map := ofSSKEHom
  map_id A := (functorL (F := F)).map_id A.toSSKEObj
  map_comp f g := (functorL (F := F)).map_comp f g

/-- The restricted functor `restrictedFunctorB` is full. -/
theorem restrictedFunctorB_full {F : Type u} [Field F] (m n r s : ℕ) :
    (restrictedFunctorB (F := F) m n r s).Full where
  map_surjective {L₁ L₂} φ := by
    dsimp only [restrictedFunctorB] at φ ⊢
    exact (functorB_full (F := F)).map_surjective φ

/-- The restricted functor `restrictedFunctorB` is essentially surjective whenever `r ≤ m` and
`s ≤ n`. -/
theorem restrictedFunctorB_essSurj {F : Type u} [Field F] {m n r s : ℕ} (hr : r ≤ m) (hs : s ≤ n) :
    (restrictedFunctorB (F := F) m n r s).EssSurj where
  mem_essImage A :=
    ⟨(restrictedFunctorL hr hs).obj A,
      ⟨{ hom := (functorL_comp_functorB_iso.app A.toSSKEObj).hom
         inv := (functorL_comp_functorB_iso.app A.toSSKEObj).inv
         hom_inv_id := (functorL_comp_functorB_iso.app A.toSSKEObj).hom_inv_id
         inv_hom_id := (functorL_comp_functorB_iso.app A.toSSKEObj).inv_hom_id }⟩⟩

private lemma sn2DimObj_isIso_iff {F : Type u} [Field F] {m n r s : ℕ}
    {L H : SN2DimObj F m n r s} (δ : L ⟶ H) :
    @CategoryTheory.IsIso (SN2DimObj F m n r s) _ L H δ ↔
      @CategoryTheory.IsIso (SN2Obj F) _ L.toSN2Obj H.toSN2Obj δ := by
  constructor
  · intro h; obtain ⟨inv, h1, h2⟩ := h.out; exact ⟨⟨inv, h1, h2⟩⟩
  · intro h; obtain ⟨inv, h1, h2⟩ := h.out; exact ⟨⟨inv, h1, h2⟩⟩

private lemma sskeDimObj_isIso_iff {F : Type u} [Field F] {u₀ u₁ r s : ℕ}
    {A B : SSKEDimObj F u₀ u₁ r s} (φ : A ⟶ B) :
    @CategoryTheory.IsIso (SSKEDimObj F u₀ u₁ r s) _ A B φ ↔
      @CategoryTheory.IsIso (SSKEObj F) _ A.toSSKEObj B.toSSKEObj φ := by
  constructor
  · intro h; obtain ⟨inv, h1, h2⟩ := h.out; exact ⟨⟨inv, h1, h2⟩⟩
  · intro h; obtain ⟨inv, h1, h2⟩ := h.out; exact ⟨⟨inv, h1, h2⟩⟩

/-- Isomorphism reflection for `restrictedFunctorB` (Final Theorem (2) of Section 2). -/
theorem isIso_iff_restrictedFunctorB_map_isIso {F : Type u} [Field F] {m n r s : ℕ}
    {L H : SN2DimObj F m n r s} (δ : L ⟶ H) :
    CategoryTheory.IsIso δ ↔
      CategoryTheory.IsIso ((restrictedFunctorB (F := F) m n r s).map δ) := by
  let δ' : L.toSN2Obj ⟶ H.toSN2Obj := δ
  have hmap : ((restrictedFunctorB (F := F) m n r s).map δ :
      (functorB (F := F)).obj L.toSN2Obj ⟶ (functorB (F := F)).obj H.toSN2Obj) =
      (functorB (F := F)).map δ' := by
    rw [functorB_map]; rfl
  exact (sn2DimObj_isIso_iff δ).trans
    ((isIso_iff_functorB_map_isIso δ').trans
      (hmap ▸ (sskeDimObj_isIso_iff ((restrictedFunctorB (F := F) m n r s).map δ)).symm))

/-- `restrictedFunctorB` reflects isomorphisms. -/
theorem restrictedFunctorB_reflectsIsomorphisms {F : Type u} [Field F] (m n r s : ℕ) :
    (restrictedFunctorB (F := F) m n r s).ReflectsIsomorphisms where
  reflects δ h := (isIso_iff_restrictedFunctorB_map_isIso δ).mpr h

/-- Two Lie superalgebras in $\mathcal{SN}_2(m \mid n, r \mid s)$ are isomorphic if and only if
their images in $\mathcal{SSKE}(m - r \mid n - s, r \mid s)$ are isomorphic (Final Corollary of
Section 2). -/
theorem nonempty_dimIso_iff_restrictedFunctorB {F : Type u} [Field F] {m n r s : ℕ}
    (L₁ L₂ : SN2DimObj F m n r s) :
    Nonempty (L₁ ≅ L₂) ↔
      Nonempty ((restrictedFunctorB (F := F) m n r s).obj L₁ ≅
        (restrictedFunctorB (F := F) m n r s).obj L₂) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨(restrictedFunctorB (F := F) m n r s).mapIso e⟩, fun ⟨α⟩ ↦ ?_⟩
  obtain ⟨δ, hδ⟩ := (restrictedFunctorB_full (F := F) m n r s).map_surjective α.hom
  have hIso : CategoryTheory.IsIso δ :=
    (isIso_iff_restrictedFunctorB_map_isIso δ).mpr (hδ ▸ inferInstance)
  exact ⟨CategoryTheory.asIso δ⟩

end DimensionRestricted

/-! ### Section 6: Formal counterexamples for Section 2 source discrepancies -/

section Counterexamples

universe u

private def skew2DBilinear (F : Type u) [Field F] : (F × F) →ₗ[F] (F × F) →ₗ[F] F :=
  LinearMap.mk₂ F (fun a b ↦ a.1 * b.2 - a.2 * b.1)
    (fun _ _ _ ↦ by dsimp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by dsimp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

private abbrev purelyEvenSSKEObj {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] (hnV : Nontrivial V) (f : V →ₗ[F] V →ₗ[F] F)
    (hskew : ∀ x y : V, f x y = -f y x) (hspan : ∀ c : F, ∃ u v : V, f u v = c) :
    SSKEObj F where
  V := V
  addCommGroupV := inferInstance
  moduleV := inferInstance
  finiteDimensionalV := inferInstance
  nontrivialV := hnV
  𝒱 := Superalgebra.purelyEvenGrading F V
  decompositionV := Superalgebra.instDecompositionPurelyEvenGrading F V
  W := F
  addCommGroupW := inferInstance
  moduleW := inferInstance
  finiteDimensionalW := inferInstance
  nontrivialW := ⟨0, 1, zero_ne_one⟩
  𝒲 := Superalgebra.purelyEvenGrading F F
  decompositionW := Superalgebra.instDecompositionPurelyEvenGrading F F
  f := f
  gradingPreserving := isGradingPreservingBilinear_iff.mpr fun i j x y hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · trivial
    · have hy0 : y = 0 := hy; simp [hy0]
    · have hx0 : x = 0 := hx; simp [hx0]
    · have hx0 : x = 0 := hx; simp [hx0]
  skewSuperSymmetric := isSkewSuperSymmetricBilinear_iff.mpr fun i j x y hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [Superalgebra.koszulSign_zero_left, one_smul]; exact hskew x y
    · have hy0 : y = 0 := hy; simp [hy0]
    · have hx0 : x = 0 := hx; simp [hx0]
    · have hx0 : x = 0 := hx; simp [hx0]
  span_range := eq_top_iff.mpr fun c _ ↦ Submodule.subset_span (hspan c)

private abbrev decomposableCounterexampleObj (F : Type u) [Field F] : SSKEObj F :=
  purelyEvenSSKEObj ⟨((0, 0), 0), ((0, 0), 1), by simp⟩
    ((skew2DBilinear F).compl₁₂ (LinearMap.fst F (F × F) F) (LinearMap.fst F (F × F) F))
    (fun x y ↦ by change x.1.1 * y.1.2 - x.1.2 * y.1.1 = -(y.1.1 * x.1.2 - y.1.2 * x.1.1); ring)
    fun c ↦ ⟨((1, 0), 0), ((0, c), 0), by change (1 : F) * c - 0 * 0 = c; ring⟩

private def decomposableCounterexampleWitness (F : Type u) [Field F] :
    IsDecomposableSSKE (decomposableCounterexampleObj F) where
  V₁ := LinearMap.range (LinearMap.inl F (F × F) F)
  V₂ := LinearMap.range (LinearMap.inr F (F × F) F)
  isCompl := by
    refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
    · rintro _ ⟨⟨a, rfl⟩, ⟨c, hc⟩⟩
      rw [Submodule.mem_bot]
      exact Prod.ext (congrArg Prod.fst hc).symm rfl
    · rintro ⟨a, c⟩ _
      exact Submodule.mem_sup.mpr
        ⟨(a, 0), ⟨a, rfl⟩, (0, c), ⟨c, rfl⟩, Prod.ext (add_zero a) (zero_add c)⟩
  isGradedV₁ := fun i x hx ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_of_mem_same (Superalgebra.purelyEvenGrading F _) (by trivial)]; exact hx
    · rw [proj_of_mem_ne (Superalgebra.purelyEvenGrading F _) (by trivial)
        (by decide : (0 : ZMod 2) ≠ 1)]; exact zero_mem _
  isGradedV₂ := fun i x hx ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_of_mem_same (Superalgebra.purelyEvenGrading F _) (by trivial)]; exact hx
    · rw [proj_of_mem_ne (Superalgebra.purelyEvenGrading F _) (by trivial)
        (by decide : (0 : ZMod 2) ≠ 1)]; exact zero_mem _
  nontrivialV₁ :=
    ⟨⟨((1, 0), 0), ⟨(1, 0), rfl⟩⟩, 0, fun h ↦ one_ne_zero (congrArg (fun z ↦ z.1.1.1) h)⟩
  nontrivialV₂ := ⟨⟨((0, 0), 1), ⟨1, rfl⟩⟩, 0, fun h ↦ one_ne_zero (congrArg (fun z ↦ z.1.2) h)⟩
  orthogonal := by
    rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩
    change a.1 * (0 : F) - a.2 * (0 : F) = 0; ring

/-- Counterexample to the claim in Definition `\label{def3222}` that both restricted maps
`f₁, f₂` of a decomposable object `A : SSKEObj F` always belong to $\mathcal{SSKE}$: over any
field `F`, there exists a decomposable object `A` whose second image subspace `h.W₂` is `⊥`
(subsingleton, violating `Nontrivial W`). -/
theorem exists_isDecomposableSSKE_subsingleton_W₂ (F : Type u) [Field F] :
    ∃ (A : SSKEObj F) (h : IsDecomposableSSKE A), Subsingleton h.W₂ := by
  refine ⟨decomposableCounterexampleObj F, decomposableCounterexampleWitness F, ?_⟩
  rw [Submodule.subsingleton_iff_eq_bot, eq_bot_iff, IsDecomposableSSKE.W₂_def, Submodule.span_le]
  rintro _ ⟨_, ⟨c₁, rfl⟩, _, ⟨c₂, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  change (0 : F) * 0 - 0 * 0 = 0; ring

private abbrev heisenbergSSKEObj (F : Type u) [Field F] : SSKEObj F :=
  purelyEvenSSKEObj ⟨(1, 0), (0, 0), by simp⟩ (skew2DBilinear F)
    (fun x y ↦ by change x.1 * y.2 - x.2 * y.1 = -(y.1 * x.2 - y.2 * x.1); ring)
    fun c ↦ ⟨(1, 0), (0, c), by change (1 : F) * c - 0 * 0 = c; ring⟩

private lemma exists_distinct_endomorphisms_same_functorB_heisenberg (F : Type u) [Field F] :
    ∃ (θ ξ : ofSSKEObj (heisenbergSSKEObj F) ⟶ ofSSKEObj (heisenbergSSKEObj F)),
      θ ≠ ξ ∧ (functorB (F := F)).map θ = (functorB (F := F)).map ξ := by
  let H := heisenbergSSKEObj F
  let L := ofSSKEObj H
  let e := ofSSKECarrierEquiv H
  let eV := toSSKEVEquiv L
  let eW := toSSKEWEquiv L
  let φ₀ : ((F × F) × F) →ₗ[F] ((F × F) × F) :=
    (LinearMap.id : (F × F) × F →ₗ[F] (F × F) × F) +
      (LinearMap.inr F (F × F) F).comp
        ((LinearMap.fst F F F).comp (LinearMap.fst F (F × F) F))
  let ξ : L ⟶ L :=
    { toLinearMap := e.symm.toLinearMap.comp (φ₀.comp e.toLinearMap)
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i p hp ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [add_zero]; exact (mem_directProdGrading_iff).mpr ⟨trivial, trivial⟩
        · have hp' := mem_directProdGrading_iff.mp hp
          have hp0 : e p = 0 := Prod.ext hp'.1 hp'.2
          have hpL : p = 0 := e.injective hp0
          change (e.symm.toLinearMap.comp (φ₀.comp e.toLinearMap)) p ∈ _
          rw [hpL, map_zero]; exact zero_mem _
      map_bracket' := fun p q ↦ by
        refine e.injective ?_
        have hp : p = e.symm (e p) := (e.symm_apply_apply p).symm
        have hq : q = e.symm (e q) := (e.symm_apply_apply q).symm
        rw [hp, hq]
        change φ₀ (e (bracket (ofSSKEObj H).grading (e.symm (e p)) (e.symm (e q)))) =
          e (bracket (ofSSKEObj H).grading (e.symm (φ₀ (e p))) (e.symm (φ₀ (e q))))
        rw [ofSSKEObj_bracket_apply, ofSSKEObj_bracket_apply]
        simp [φ₀] }
  have h1 : ∀ q₀ : L.carrier ⧸ derivedSubmodule L.grading,
      (toSSKEHom (𝟙 L)).δ₁ (eV.symm q₀) = (toSSKEHom ξ).δ₁ (eV.symm q₀) := fun q₀ ↦
    Submodule.Quotient.induction_on (derivedSubmodule L.grading) q₀ fun p ↦ by
      rw [toSSKEHom_δ₁_apply, toSSKEHom_δ₁_apply]
      refine congrArg eV.symm ((Submodule.Quotient.eq _).mpr ?_)
      have h0 : (e (SN2Obj.homVal (𝟙 L) p - SN2Obj.homVal ξ p)).1 = 0 := by
        rw [SN2Obj.id_apply]
        change (e p).1 - ((e p).1 + 0) = 0
        simp
      have hmem := (mem_ofSSKEDerivedSubmodule_iff H
        (e (SN2Obj.homVal (𝟙 L) p - SN2Obj.homVal ξ p))).mpr h0
      rw [LinearEquiv.symm_apply_apply] at hmem
      exact hmem
  have hB : (functorB (F := F)).map (𝟙 L) = (functorB (F := F)).map ξ := by
    rw [functorB_map, functorB_map]
    refine SSKEHom.ext
      (LinearMap.ext fun q ↦ by
        have hq : q = eV.symm (eV q) := (eV.symm_apply_apply q).symm
        rw [hq]; exact h1 (eV q))
      (LinearMap.ext fun w ↦ eW.injective (Subtype.ext <| by
        have hw : w = eW.symm (eW w) := (eW.symm_apply_apply w).symm
        rw [hw, toSSKEHom_δ₂_apply, toSSKEHom_δ₂_apply]
        change SN2Obj.homVal (𝟙 L) (eW w).1 = SN2Obj.homVal ξ (eW w).1
        rw [SN2Obj.id_apply]
        have hw2 : e.symm (e (eW w).1) ∈ derivedSubmodule (ofSSKEObj H).grading := by
          rw [LinearEquiv.symm_apply_apply]; exact (eW w).2
        have hw1 : (e (eW w).1).1 = 0 :=
          (mem_ofSSKEDerivedSubmodule_iff H (e (eW w).1)).mp hw2
        refine e.injective (Prod.ext ?_ ?_)
        · change (e (eW w).1).1 = (e (eW w).1).1 + 0; rw [add_zero]
        · change (e (eW w).1).2 = (e (eW w).1).2 + (e (eW w).1).1.1; simp [hw1]))
  refine ⟨𝟙 L, ξ, fun heq ↦ ?_, hB⟩
  have hval := congrArg (fun f : L ⟶ L ↦ (e (SN2Obj.homVal f (e.symm ((1, 0), 0)))).2) heq
  rw [SN2Obj.id_apply] at hval
  change (0 : F) = 0 + 1 at hval
  rw [zero_add] at hval
  exact zero_ne_one hval

/-- Counterexample to the claim in Theorem `\label{th33}`(1) that the functor
$\mathcal{B} : \mathcal{SN}_2 \to \mathcal{SSKE}$ is faithful: over any field `F`, there exist
an object `L : SN2Obj F` and two distinct endomorphisms `θ ≠ ξ` of `L` with
`(functorB (F := F)).map θ = (functorB (F := F)).map ξ`, so `¬ (functorB (F := F)).Faithful`. -/
theorem not_faithful_functorB (F : Type u) [Field F] :
    ¬ (functorB (F := F)).Faithful := fun hFaith ↦ by
  obtain ⟨θ, ξ, hne, hB⟩ := exists_distinct_endomorphisms_same_functorB_heisenberg F
  exact hne (hFaith.map_injective hB)

/-- Counterexample to the claim in the restricted theorem of Section 2 that the dimension-graded
restriction $\tilde{\mathcal{B}} : \mathcal{SN}_2(m \mid n, r \mid s) \to
\mathcal{SSKE}(m - r \mid n - s, r \mid s)$ is faithful: at `(m, n, r, s) = (3, 0, 1, 0)` (the
three-dimensional purely even Heisenberg Lie superalgebra), the same two distinct endomorphisms
`θ ≠ ξ` have identical images under `restrictedFunctorB`. -/
theorem not_faithful_restrictedFunctorB (F : Type u) [Field F] :
    ∃ (m n r s : ℕ), ¬ (restrictedFunctorB (F := F) m n r s).Faithful := by
  let Hdim : SSKEDimObj F (3 - 1) (0 - 0) 1 0 :=
    { toSSKEObj := heisenbergSSKEObj F
      finrank_V_even := by
        change Module.finrank F (Superalgebra.purelyEvenGrading F (F × F) 0) = 2
        rw [Superalgebra.purelyEvenGrading_zero, finrank_top, finrank_prod_eq, Module.finrank_self]
      finrank_V_odd := by
        change Module.finrank F (Superalgebra.purelyEvenGrading F (F × F) 1) = 0
        rw [Superalgebra.purelyEvenGrading_one, finrank_bot]
      finrank_W_even := by
        change Module.finrank F (Superalgebra.purelyEvenGrading F F 0) = 1
        rw [Superalgebra.purelyEvenGrading_zero, finrank_top, Module.finrank_self]
      finrank_W_odd := by
        change Module.finrank F (Superalgebra.purelyEvenGrading F F 1) = 0
        rw [Superalgebra.purelyEvenGrading_one, finrank_bot] }
  let Ldim : SN2DimObj F 3 0 1 0 :=
    (restrictedFunctorL (F := F) (m := 3) (n := 0) (r := 1) (s := 0)
      (by decide) (by decide)).obj Hdim
  refine ⟨3, 0, 1, 0, fun hFaith ↦ ?_⟩
  obtain ⟨θ, ξ, hne, hB⟩ := exists_distinct_endomorphisms_same_functorB_heisenberg F
  exact hne (hFaith.map_injective (X := Ldim) (Y := Ldim) hB)

end Counterexamples

end Papers.arxiv_2303_15088

