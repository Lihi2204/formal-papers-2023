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

public import Papers.arxiv_2309_05415.Defs

/-!
# Capability Helpers and Direct Recall of `[15, Lemma 4.3]`

This module provides lightweight homomorphism, center, and quotient equivalence helpers on top of
`PaperLib.Algebra.LieSuperalgebra.HomQuotient` and recalls `[15, Lemma 4.3]`: a Lie superalgebra
`(L, ℒ)` over any commutative ring `R` is capable if and only if its epicenter `Z*(L)` vanishes.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations
- `Hom.exists_mem_preimage`, `Hom.comp_surjective`.
- `bracket_eq_zero_of_mem_center_right`, `isGradedIdeal_of_le_centerSubmodule`.
- `quotientEquivOfEq`, `quotientBotEquiv`.
- `lemma_4_3`: direct recall of `LieSuperalgebra.isCapable_iff_epicenter_eq_bot`.

## Source correspondence
- `main.tex` (`arXiv:2309.05415v2`): Definition `d1` and `Z*(L)`
  (L143-147), `[15, Lemma 4.3]` (L149-150).

## Formalization notes
- None in this module.
-/

public section

namespace Papers.arxiv_2309_05415

open Superalgebra LieSuperalgebra
open scoped LieSuperalgebra

/-! ### Lightweight homomorphism, center, and quotient helpers -/

section HomHelpers
variable {R L₁ L₂ L₃ : Type*} [CommRing R] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup L₂] [Module R L₂] [AddCommGroup L₃] [Module R L₃]
  {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
  {ℒ₃ : ZMod 2 → Submodule R L₃} [DirectSum.Decomposition ℒ₁]
  [DirectSum.Decomposition ℒ₂] [DirectSum.Decomposition ℒ₃]
  [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] [LieSuperalgebra R ℒ₃]

/-- A surjective Lie superalgebra homomorphism maps each homogeneous piece `ℒ₁ i` surjectively
onto `ℒ₂ i`. -/
theorem Hom.exists_mem_preimage {f : ℒ₁ →ₗₛ[R] ℒ₂} (hf : Function.Surjective f)
    {i : ZMod 2} {y : L₂} (hy : y ∈ ℒ₂ i) : ∃ x ∈ ℒ₁ i, f x = y := by
  obtain ⟨x₀, rfl⟩ := hf y
  exact ⟨proj ℒ₁ i x₀, proj_mem ℒ₁ i x₀, by rw [f.map_proj, proj_of_mem_same ℒ₂ hy]⟩

/-- The composition of two surjective Lie superalgebra homomorphisms is surjective. -/
theorem Hom.comp_surjective {g : ℒ₂ →ₗₛ[R] ℒ₃} {f : ℒ₁ →ₗₛ[R] ℒ₂}
    (hg : Function.Surjective g) (hf : Function.Surjective f) :
    Function.Surjective (g.comp f) := fun z ↦
  let ⟨y, hy⟩ := hg z; let ⟨x, hx⟩ := hf y; ⟨x, by rw [LieSuperalgebra.Hom.comp_apply, hx, hy]⟩

end HomHelpers

section CenterAndQuotientHelpers
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- On any Lie superalgebra, `[x, z] = 0` whenever `z` lies in the center. -/
theorem bracket_eq_zero_of_mem_center_right (x : L) {z : L} (hz : z ∈ centerSubmodule ℒ) :
    LieSuperalgebra.bracket ℒ x z = 0 := by
  have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j → b ∈ centerSubmodule ℒ →
      LieSuperalgebra.bracket ℒ a b = 0 := fun {i j a b} ha hb hbz ↦ by
    rw [LieSuperalgebra.bracket_skew ha hb, (mem_centerSubmodule_iff ℒ).mp hbz a, smul_zero,
      neg_zero]
  have hz0 := isGradedSubmodule_centerSubmodule ℒ 0 z hz
  have hz1 := isGradedSubmodule_centerSubmodule ℒ 1 z hz
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ z]
  simp only [LinearMap.map_add, LinearMap.add_apply,
    hhom (proj_mem ℒ 0 x) (proj_mem ℒ 0 z) hz0, hhom (proj_mem ℒ 1 x) (proj_mem ℒ 0 z) hz0,
    hhom (proj_mem ℒ 0 x) (proj_mem ℒ 1 z) hz1, hhom (proj_mem ℒ 1 x) (proj_mem ℒ 1 z) hz1,
    add_zero]

/-- Any graded submodule contained in the center is a graded ideal. -/
theorem isGradedIdeal_of_le_centerSubmodule {N : Submodule R L} (hNg : IsGradedSubmodule ℒ N)
    (hNZ : N ≤ centerSubmodule ℒ) : IsGradedIdeal ℒ N :=
  (isGradedIdeal_iff ℒ).mpr ⟨hNg, fun _ hx y ↦ by
    rw [(mem_centerSubmodule_iff ℒ).mp (hNZ hx) y]; exact zero_mem _⟩

/-- Congruence of quotient Lie superalgebras along an equality of graded ideals `I = J`. -/
def quotientEquivOfEq {I J : Submodule R L} (hI : IsGradedIdeal ℒ I)
    (hJ : IsGradedIdeal ℒ J) (h : I = J) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    let _ := decompositionQuotientGrading ℒ hJ.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hJ
    quotientGrading ℒ I ≃ₗₛ[R] quotientGrading ℒ J :=
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI
  let _ := decompositionQuotientGrading ℒ hJ.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hJ
  LieSuperalgebra.Equiv.ofHom
    (quotientLift hI (mkQ ℒ hJ) (by rw [kerSubmodule_mkQ, h]))
    (quotientLift hJ (mkQ ℒ hI) (by rw [kerSubmodule_mkQ, h]))
    (fun q ↦ Submodule.Quotient.induction_on I q fun _ ↦ by simp)
    (fun q ↦ Submodule.Quotient.induction_on J q fun _ ↦ by simp)

@[simp]
theorem quotientEquivOfEq_mk {I J : Submodule R L} (hI : IsGradedIdeal ℒ I)
    (hJ : IsGradedIdeal ℒ J) (h : I = J) (x : L) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    let _ := decompositionQuotientGrading ℒ hJ.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hJ
    quotientEquivOfEq ℒ hI hJ h (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI
  let _ := decompositionQuotientGrading ℒ hJ.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hJ
  simp [quotientEquivOfEq, LieSuperalgebra.Equiv.ofHom_apply]

/-- Canonical Lie superalgebra isomorphism `L ⧸ ⊥ ≃ₗₛ[R] L`. -/
def quotientBotEquiv :
    let _ := decompositionQuotientGrading ℒ (isGradedIdeal_bot ℒ).isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ (isGradedIdeal_bot ℒ)
    quotientGrading ℒ (⊥ : Submodule R L) ≃ₗₛ[R] ℒ :=
  let _ := decompositionQuotientGrading ℒ (isGradedIdeal_bot ℒ).isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ (isGradedIdeal_bot ℒ)
  LieSuperalgebra.Equiv.ofHom
    (quotientLift (isGradedIdeal_bot ℒ) (LieSuperalgebra.Hom.id R ℒ) (by simp))
    (mkQ ℒ (isGradedIdeal_bot ℒ))
    (fun q ↦ Submodule.Quotient.induction_on (⊥ : Submodule R L) q fun _ ↦ by simp)
    (fun _ ↦ by simp)

@[simp]
theorem quotientBotEquiv_mk (x : L) :
    let _ := decompositionQuotientGrading ℒ (isGradedIdeal_bot ℒ).isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ (isGradedIdeal_bot ℒ)
    quotientBotEquiv ℒ (Submodule.Quotient.mk x) = x := by
  let _ := decompositionQuotientGrading ℒ (isGradedIdeal_bot ℒ).isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ (isGradedIdeal_bot ℒ)
  simp [quotientBotEquiv, LieSuperalgebra.Equiv.ofHom_apply]

end CenterAndQuotientHelpers

/-! ### Direct recall of `[15, Lemma 4.3]` (`main.tex:149-150`) -/

section Lemma43

/-- `[15, Lemma 4.3]` (`main.tex:149-150`): a Lie superalgebra `(L, ℒ)` over any commutative ring
`R` is capable if and only if its epicenter `Z*(L)` vanishes. -/
theorem lemma_4_3.{u, v} {R : Type v} {L : Type u} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    IsCapable.{u} ℒ ↔ epicenter.{u} ℒ = ⊥ :=
  isCapable_iff_epicenter_eq_bot ℒ

end Lemma43

end Papers.arxiv_2309_05415
