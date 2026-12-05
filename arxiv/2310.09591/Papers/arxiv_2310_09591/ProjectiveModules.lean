module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Dimitrov, Charles Paquette, David
   Wehlau, Tianyuan Xu, "Idempotents in the group algebra of the infinite dihedral group",
   arXiv:2310.09591, https://arxiv.org/abs/2310.09591. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09591.InvolutionClassification
public import Papers.arxiv_2310_09591.SimpleModules
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.Indecomposable
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.FullSubcategory

import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness

/-!
# Indecomposable Projective Modules and Failure of Krull--Schmidt over $K[D_\infty]$

This module classifies the indecomposable projective right modules of the form $x R$ (for an
idempotent $x$) over the infinite dihedral group algebra $R = K[D_\infty]$
(`MonoidAlgebra K (DihedralGroup 0)`) over any field $K$ with $(2 : K) \neq 0$, and establishes
the failure of the Krull--Schmidt theorem in both the category of finitely generated projective
right $R$-modules and the category of finitely generated right $R$-modules:

1. **Canonical primitive right ideals (`dihedRightIdeal (dihedPrimIdem K i)`)**: projectivity
   (`projective_dihedRightIdeal_dihedPrimIdem`), module and categorical indecomposability
   (`isIndecomposableModule_dihedRightIdeal_dihedPrimIdem`,
   `indecomposable_moduleCat_dihedPrimIdem`), and infinite $K$-dimensionality
   (`not_moduleFinite_dihedRightIdeal_dihedPrimIdem`,
   `not_moduleFinite_dihedRightIdeal_of_isIndecomposableModule`).
2. **Classification up to isomorphism and conjugacy equivalence**: pairwise non-isomorphism of the
   four canonical ideals (`nonempty_dihedRightIdeal_dihedPrimIdem_linearEquiv_iff`,
   `nonempty_moduleCat_dihedPrimIdem_iso_iff`), equivalence between right-ideal isomorphism
   $x R \simeq_R y R$ and conjugacy in $R$ for arbitrary idempotents $x, y \in R$
   (`nonempty_dihedRightIdeal_linearEquiv_iff_isConj`), unique classification of indecomposable
   idempotent-generated right ideals (`existsUnique_dihedPrimIdem_linearEquiv`), the four-element
   quotient of isomorphism classes (`DihedIndecIdemProj`, `dihedIndecIdemProjSetoid`,
   `dihedIndecIdemProjIsoClassesEquiv`, `card_dihedIndecIdemProj_isoClasses`), and the categorical
   characterizations in `ModuleCat` (`indecomposable_and_projective_and_exists_iso_iff`,
   `existsUnique_moduleCat_iso_dihedPrimIdem`).
3. **Two distinct indecomposable decompositions and refutation of Krull--Schmidt**: the two
   summand families `dihedDecompE` (`![eR, (1 - e)R]`) and `dihedDecompE'` (`![e'R, (1 - e')R]`),
   their biproduct isomorphisms with $R$ (`biproductDihedDecompEIsoSelf`,
   `biproductDihedDecompE'IsoSelf`, `biproductDihedDecompEIsoE'`), non-existence of a summand-wise
   matching permutation (`not_exists_equiv_iso_dihedDecompE_dihedDecompE'`), categorical
   refutations of `TauCeti.IsKrullSchmidt` on finitely generated projective right $R$-modules
   (`not_isKrullSchmidt_finiteProjectiveModules`) and on `FGModuleCat K[DihedralGroup 0]ᵐᵒᵖ`
   (`not_isKrullSchmidt_fgModuleCat`), and the Grothendieck-group identity
   $[eR] + [(1 - e)R] = [R] = [e'R] + [(1 - e')R]$ in
   `TauCeti.ExactK0 (TauCeti.finiteProjectiveModulesExactStructure K[DihedralGroup 0]ᵐᵒᵖ)`
   (`exactK0_dihedPrimIdem_zero_add_one`, `exactK0_dihedPrimIdem_two_add_three`,
   `exactK0_dihedPrimIdem_zero_add_one_eq_two_add_three`).
4. **Non-vacuity on a non-monomial primitive idempotent**: joint verification on
   `dihedNontrivialPrimIdem K` and unconditionally over `AlgebraicClosure ℚ`
   (`nontrivialPrimIdem_rightIdeal_spec`, `nontrivialPrimIdem_rightIdeal_algClosureRat_spec`).

## Main declarations

* `MonoidAlgebra.projective_dihedRightIdeal_dihedPrimIdem`,
  `MonoidAlgebra.isIndecomposableModule_dihedRightIdeal_dihedPrimIdem`,
  `MonoidAlgebra.indecomposable_moduleCat_dihedPrimIdem`,
  `MonoidAlgebra.not_moduleFinite_dihedRightIdeal_dihedPrimIdem`,
  `MonoidAlgebra.not_moduleFinite_dihedRightIdeal_of_isIndecomposableModule`.
* `MonoidAlgebra.nonempty_dihedRightIdeal_dihedPrimIdem_linearEquiv_iff`,
  `MonoidAlgebra.nonempty_moduleCat_dihedPrimIdem_iso_iff`,
  `MonoidAlgebra.nonempty_dihedRightIdeal_linearEquiv_iff_isConj`,
  `MonoidAlgebra.existsUnique_dihedPrimIdem_linearEquiv`.
* `MonoidAlgebra.DihedIndecIdemProj`, `MonoidAlgebra.dihedIndecIdemProjSetoid`,
  `MonoidAlgebra.dihedIndecIdemProjIsoClassesEquiv`,
  `MonoidAlgebra.card_dihedIndecIdemProj_isoClasses`,
  `MonoidAlgebra.indecomposable_and_projective_and_exists_iso_iff`,
  `MonoidAlgebra.existsUnique_moduleCat_iso_dihedPrimIdem`.
* `MonoidAlgebra.dihedDecompE`, `MonoidAlgebra.dihedDecompE'`,
  `MonoidAlgebra.indecomposable_dihedDecompE`, `MonoidAlgebra.indecomposable_dihedDecompE'`,
  `MonoidAlgebra.finiteProjective_dihedDecompE`, `MonoidAlgebra.finiteProjective_dihedDecompE'`,
  `MonoidAlgebra.biproductDihedDecompEIsoSelf`, `MonoidAlgebra.biproductDihedDecompE'IsoSelf`,
  `MonoidAlgebra.biproductDihedDecompEIsoE'`,
  `MonoidAlgebra.not_exists_equiv_iso_dihedDecompE_dihedDecompE'`,
  `MonoidAlgebra.not_isKrullSchmidt_finiteProjectiveModules`,
  `MonoidAlgebra.not_isKrullSchmidt_fgModuleCat`.
* `MonoidAlgebra.dihedSelfFiniteProjective`, `MonoidAlgebra.dihedPrimIdemFiniteProjective`,
  `MonoidAlgebra.exactK0_dihedPrimIdem_zero_add_one`,
  `MonoidAlgebra.exactK0_dihedPrimIdem_two_add_three`,
  `MonoidAlgebra.exactK0_dihedPrimIdem_zero_add_one_eq_two_add_three`.
* `MonoidAlgebra.nontrivialPrimIdem_rightIdeal_spec`,
  `MonoidAlgebra.nontrivialPrimIdem_rightIdeal_algClosureRat_spec`.

## Source correspondence

Corresponds to `inv.tex`:
* Section 1 (lines 178–187): `MonoidAlgebra.projective_dihedRightIdeal_dihedPrimIdem`,
  `MonoidAlgebra.isIndecomposableModule_dihedRightIdeal_dihedPrimIdem`,
  `MonoidAlgebra.not_moduleFinite_dihedRightIdeal_dihedPrimIdem`,
  `MonoidAlgebra.nonempty_dihedRightIdeal_linearEquiv_iff_isConj`.
* Section 2 (`\label{noniso}`, lines 253–266):
  `MonoidAlgebra.nonempty_dihedRightIdeal_dihedPrimIdem_linearEquiv_iff`,
  `MonoidAlgebra.nonempty_moduleCat_dihedPrimIdem_iso_iff`,
  `MonoidAlgebra.existsUnique_dihedPrimIdem_linearEquiv`,
  `MonoidAlgebra.dihedIndecIdemProjIsoClassesEquiv`,
  `MonoidAlgebra.card_dihedIndecIdemProj_isoClasses`,
  `MonoidAlgebra.indecomposable_and_projective_and_exists_iso_iff`,
  `MonoidAlgebra.existsUnique_moduleCat_iso_dihedPrimIdem`.
* Section 2 (`\label{noKrullSchmidt}`, lines 268–274):
  `MonoidAlgebra.dihedDecompE`, `MonoidAlgebra.dihedDecompE'`,
  `MonoidAlgebra.biproductDihedDecompEIsoSelf`, `MonoidAlgebra.biproductDihedDecompE'IsoSelf`,
  `MonoidAlgebra.biproductDihedDecompEIsoE'`,
  `MonoidAlgebra.not_exists_equiv_iso_dihedDecompE_dihedDecompE'`,
  `MonoidAlgebra.not_isKrullSchmidt_finiteProjectiveModules`,
  `MonoidAlgebra.not_isKrullSchmidt_fgModuleCat`,
  `MonoidAlgebra.exactK0_dihedPrimIdem_zero_add_one`,
  `MonoidAlgebra.exactK0_dihedPrimIdem_two_add_three`,
  `MonoidAlgebra.exactK0_dihedPrimIdem_zero_add_one_eq_two_add_three`.
-/

public section

open scoped MonoidAlgebra
open CategoryTheory CategoryTheory.Limits

namespace Papers.arxiv_2310_09591

namespace MonoidAlgebra

universe u

/-! ### Properties of the four canonical right ideals `dihedRightIdeal (dihedPrimIdem K i)` -/

section CanonicalRightIdeals

variable {K : Type u} [Field K] [NeZero (2 : K)]

/-- Over a field `K` of characteristic not `2`, each canonical principal right ideal
`dihedRightIdeal (dihedPrimIdem K i)` is projective as a right $K[D_\infty]$-module. -/
theorem projective_dihedRightIdeal_dihedPrimIdem (i : Fin 4) :
    Module.Projective K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedPrimIdem K i)) :=
  projective_dihedRightIdeal (isIdempotentElem_dihedPrimIdem i)

/-- Over a field `K` of characteristic not `2`, each canonical principal right ideal
`dihedRightIdeal (dihedPrimIdem K i)` is indecomposable as a right $K[D_\infty]$-module. -/
theorem isIndecomposableModule_dihedRightIdeal_dihedPrimIdem (i : Fin 4) :
    TauCeti.IsIndecomposableModule K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedPrimIdem K i)) :=
  (isIndecomposableModule_dihedRightIdeal_iff (isIdempotentElem_dihedPrimIdem i)).mpr
    (isPrimitiveIdempotent_dihedPrimIdem i)

/-- Over a field `K` of characteristic not `2`, each `dihedRightIdeal (dihedPrimIdem K i)` is an
indecomposable object of `ModuleCat K[DihedralGroup 0]ᵐᵒᵖ`. -/
theorem indecomposable_moduleCat_dihedPrimIdem (i : Fin 4) :
    Indecomposable
      (ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedPrimIdem K i))) :=
  (TauCeti.indecomposable_iff_isIndecomposableModule
    (ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedPrimIdem K i)))).mpr
    (isIndecomposableModule_dihedRightIdeal_dihedPrimIdem i)

/-- Over a field `K` of characteristic not `2`, each canonical principal right ideal
`dihedRightIdeal (dihedPrimIdem K i)` is infinite-dimensional over `K`. -/
theorem not_moduleFinite_dihedRightIdeal_dihedPrimIdem (i : Fin 4) :
    ¬ Module.Finite K ↥(dihedRightIdeal (dihedPrimIdem K i)) := by
  have htr : ∀ {x y : K[DihedralGroup 0]}, x = y →
      ¬ Module.Finite K ↥(dihedRightIdeal y) → ¬ Module.Finite K ↥(dihedRightIdeal x) := by
    rintro _ _ rfl h; exact h
  fin_cases i
  · exact htr (by simp) not_moduleFinite_dihedRightIdeal_dihedIdemE
  · exact htr (by simp) not_moduleFinite_dihedRightIdeal_one_sub_dihedIdemE
  · exact htr (by simp) not_moduleFinite_dihedRightIdeal_dihedIdemE'
  · exact htr (by simp) not_moduleFinite_dihedRightIdeal_one_sub_dihedIdemE'

end CanonicalRightIdeals

/-! ### Pairwise non-isomorphism, conjugacy equivalence, and classification -/

section ClassificationHelpers

private lemma nonempty_moduleCat_of_iso_iff {R : Type u} [Ring R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Nonempty (ModuleCat.of R M ≅ ModuleCat.of R N) ↔ Nonempty (M ≃ₗ[R] N) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toLinearEquiv⟩, fun ⟨e⟩ ↦ ⟨e.toModuleIso⟩⟩

private lemma subsingleton_dihedRightIdeal_zero {K : Type u} [Semiring K] :
    Subsingleton ↥(dihedRightIdeal (0 : K[DihedralGroup 0])) :=
  ⟨fun a b ↦ Subtype.ext <| by
    obtain ⟨ra, hra⟩ := mem_dihedRightIdeal_iff.mp a.2
    obtain ⟨rb, hrb⟩ := mem_dihedRightIdeal_iff.mp b.2
    rw [zero_mul] at hra hrb
    exact hra.symm.trans hrb⟩

private lemma nontrivial_dihedRightIdeal_one {K : Type u} [Semiring K] [Nontrivial K] :
    Nontrivial ↥(dihedRightIdeal (1 : K[DihedralGroup 0])) :=
  ⟨⟨1, self_mem_dihedRightIdeal 1⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩

private lemma not_isIndecomposableModule_dihedRightIdeal_one {K : Type u} [Field K]
    [NeZero (2 : K)] :
    ¬ TauCeti.IsIndecomposableModule K[DihedralGroup 0]ᵐᵒᵖ
        ↥(dihedRightIdeal (1 : K[DihedralGroup 0])) := by
  rw [isIndecomposableModule_dihedRightIdeal_iff _root_.IsIdempotentElem.one,
    isPrimitiveIdempotent_iff_ne_zero_and_ne_one]
  exact fun h ↦ h.2.2 rfl

private noncomputable def dihedRightIdealRestrictScalarsLinearEquiv {K : Type u} [CommSemiring K]
    {x y : K[DihedralGroup 0]}
    (φ : ↥(dihedRightIdeal x) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ] ↥(dihedRightIdeal y)) :
    ↥(dihedRightIdeal x) ≃ₗ[K] ↥(dihedRightIdeal y) where
  toFun := φ
  invFun := φ.symm
  left_inv := φ.left_inv
  right_inv := φ.right_inv
  map_add' := φ.map_add
  map_smul' c m := by
    have hsmul : ∀ {z : K[DihedralGroup 0]} (w : ↥(dihedRightIdeal z)),
        c • w = MulOpposite.op (c • (1 : K[DihedralGroup 0])) • w := fun w ↦
      Subtype.ext <| by
        change c • (w : K[DihedralGroup 0]) = (w : K[DihedralGroup 0]) * (c • 1)
        rw [mul_smul_comm, mul_one]
    simp only [RingHom.id_apply]
    rw [hsmul m, map_smul, ← hsmul (φ m)]

private def idemRepToPrimIdx : Fin 6 → Fin 4 := ![0, 0, 1, 0, 3, 2]

private lemma dihedIdempotentRep_eq_dihedPrimIdem {K : Type u} [Field K] {k : Fin 6}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    dihedIdempotentRep K k = dihedPrimIdem K (idemRepToPrimIdx k) := by
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, idemRepToPrimIdx,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk0 hk1 ⊢
  · exact absurd rfl hk0
  · exact absurd rfl hk1
  · exact (dihedIdempotentRep_two K).trans (dihedPrimIdem_one K).symm
  · exact (dihedIdempotentRep_three K).trans (dihedPrimIdem_zero K).symm
  · exact (dihedIdempotentRep_four K).trans (dihedPrimIdem_three K).symm
  · exact (dihedIdempotentRep_five K).trans (dihedPrimIdem_two K).symm

private lemma eq_of_idemRepToPrimIdx_eq :
    ∀ a b : Fin 6, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 →
      idemRepToPrimIdx a = idemRepToPrimIdx b → a = b := by
  decide

end ClassificationHelpers

section Classification

variable {K : Type u} [Field K] [NeZero (2 : K)]

/-- Over a field `K` of characteristic not `2`, the four canonical right ideals
`dihedRightIdeal (dihedPrimIdem K i)` (`i : Fin 4`) are pairwise non-isomorphic as right
$K[D_\infty]$-modules. -/
theorem nonempty_dihedRightIdeal_dihedPrimIdem_linearEquiv_iff {i j : Fin 4} :
    Nonempty (↥(dihedRightIdeal (dihedPrimIdem K i)) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      ↥(dihedRightIdeal (dihedPrimIdem K j))) ↔ i = j where
  mp := by
    rintro ⟨φ⟩
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at φ ⊢
    · rw [dihedPrimIdem_zero, dihedPrimIdem_one] at φ
      exact isEmpty_dihedRightIdeal_equiv_dihedIdemE_one_sub.elim φ
    · rw [dihedPrimIdem_zero, dihedPrimIdem_two] at φ
      exact isEmpty_dihedRightIdeal_equiv_dihedIdemE_dihedIdemE'.elim φ
    · rw [dihedPrimIdem_zero, dihedPrimIdem_three] at φ
      exact isEmpty_dihedRightIdeal_equiv_dihedIdemE_one_sub_dihedIdemE'.elim φ
    · rw [dihedPrimIdem_one, dihedPrimIdem_zero] at φ
      exact isEmpty_dihedRightIdeal_equiv_dihedIdemE_one_sub.elim φ.symm
    · rw [dihedPrimIdem_one, dihedPrimIdem_two] at φ
      exact isEmpty_dihedRightIdeal_equiv_one_sub_dihedIdemE_dihedIdemE'.elim φ
    · rw [dihedPrimIdem_one, dihedPrimIdem_three] at φ
      exact isEmpty_dihedRightIdeal_equiv_one_sub_dihedIdemE_one_sub_dihedIdemE'.elim φ
    · rw [dihedPrimIdem_two, dihedPrimIdem_zero] at φ
      exact isEmpty_dihedRightIdeal_equiv_dihedIdemE_dihedIdemE'.elim φ.symm
    · rw [dihedPrimIdem_two, dihedPrimIdem_one] at φ
      exact isEmpty_dihedRightIdeal_equiv_one_sub_dihedIdemE_dihedIdemE'.elim φ.symm
    · rw [dihedPrimIdem_two, dihedPrimIdem_three] at φ
      exact isEmpty_dihedRightIdeal_equiv_dihedIdemE'_one_sub.elim φ
    · rw [dihedPrimIdem_three, dihedPrimIdem_zero] at φ
      exact isEmpty_dihedRightIdeal_equiv_dihedIdemE_one_sub_dihedIdemE'.elim φ.symm
    · rw [dihedPrimIdem_three, dihedPrimIdem_one] at φ
      exact isEmpty_dihedRightIdeal_equiv_one_sub_dihedIdemE_one_sub_dihedIdemE'.elim φ.symm
    · rw [dihedPrimIdem_three, dihedPrimIdem_two] at φ
      exact isEmpty_dihedRightIdeal_equiv_dihedIdemE'_one_sub.elim φ.symm
  mpr h := h ▸ ⟨LinearEquiv.refl _ _⟩

/-- Over a field `K` of characteristic not `2`, the four canonical right ideals
`dihedRightIdeal (dihedPrimIdem K i)` (`i : Fin 4`) are pairwise non-isomorphic in
`ModuleCat K[DihedralGroup 0]ᵐᵒᵖ`. -/
theorem nonempty_moduleCat_dihedPrimIdem_iso_iff {i j : Fin 4} :
    Nonempty (ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedPrimIdem K i)) ≅
      ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedPrimIdem K j))) ↔ i = j := by
  rw [nonempty_moduleCat_of_iso_iff, nonempty_dihedRightIdeal_dihedPrimIdem_linearEquiv_iff]

private lemma dihedIdempotentRep_inj_of_linearEquiv {a b : Fin 6}
    (φ : ↥(dihedRightIdeal (dihedIdempotentRep K a)) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      ↥(dihedRightIdeal (dihedIdempotentRep K b))) : a = b := by
  have hnontriv : ∀ k : Fin 6, k ≠ 1 →
      Nontrivial ↥(dihedRightIdeal (dihedIdempotentRep K k)) := fun k hk1 ↦ by
    by_cases hk0 : k = 0
    · subst hk0; rw [dihedIdempotentRep_zero]; exact nontrivial_dihedRightIdeal_one
    · rw [dihedIdempotentRep_eq_dihedPrimIdem hk0 hk1]
      exact (isIndecomposableModule_dihedRightIdeal_dihedPrimIdem (K := K) _).nontrivial
  by_cases ha1 : a = 1
  · subst ha1
    by_cases hb1 : b = 1
    · exact hb1.symm
    · have : Subsingleton ↥(dihedRightIdeal (dihedIdempotentRep K 1)) := by
        rw [dihedIdempotentRep_one]; exact subsingleton_dihedRightIdeal_zero
      have : Subsingleton ↥(dihedRightIdeal (dihedIdempotentRep K b)) :=
        φ.symm.toEquiv.subsingleton
      have := hnontriv b hb1
      exact (false_of_nontrivial_of_subsingleton ↥(dihedRightIdeal (dihedIdempotentRep K b))).elim
  by_cases hb1 : b = 1
  · subst hb1
    have : Subsingleton ↥(dihedRightIdeal (dihedIdempotentRep K 1)) := by
      rw [dihedIdempotentRep_one]; exact subsingleton_dihedRightIdeal_zero
    have : Subsingleton ↥(dihedRightIdeal (dihedIdempotentRep K a)) := φ.toEquiv.subsingleton
    have := hnontriv a ha1
    exact (false_of_nontrivial_of_subsingleton ↥(dihedRightIdeal (dihedIdempotentRep K a))).elim
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · exact hb0.symm
    · have hb_ind : TauCeti.IsIndecomposableModule K[DihedralGroup 0]ᵐᵒᵖ
          ↥(dihedRightIdeal (dihedIdempotentRep K b)) := by
        rw [dihedIdempotentRep_eq_dihedPrimIdem hb0 hb1]
        exact isIndecomposableModule_dihedRightIdeal_dihedPrimIdem (K := K) _
      have h0_ind : TauCeti.IsIndecomposableModule K[DihedralGroup 0]ᵐᵒᵖ
          ↥(dihedRightIdeal (dihedIdempotentRep K 0)) := hb_ind.of_linearEquiv φ.symm
      rw [dihedIdempotentRep_zero] at h0_ind
      exact (not_isIndecomposableModule_dihedRightIdeal_one h0_ind).elim
  by_cases hb0 : b = 0
  · subst hb0
    have ha_ind : TauCeti.IsIndecomposableModule K[DihedralGroup 0]ᵐᵒᵖ
        ↥(dihedRightIdeal (dihedIdempotentRep K a)) := by
      rw [dihedIdempotentRep_eq_dihedPrimIdem ha0 ha1]
      exact isIndecomposableModule_dihedRightIdeal_dihedPrimIdem (K := K) _
    have h0_ind : TauCeti.IsIndecomposableModule K[DihedralGroup 0]ᵐᵒᵖ
        ↥(dihedRightIdeal (dihedIdempotentRep K 0)) := ha_ind.of_linearEquiv φ
    rw [dihedIdempotentRep_zero] at h0_ind
    exact (not_isIndecomposableModule_dihedRightIdeal_one h0_ind).elim
  have heqEquiv : ∀ {x y : K[DihedralGroup 0]}, x = y →
      (↥(dihedRightIdeal x) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ] ↥(dihedRightIdeal y)) := by
    rintro _ _ rfl; exact LinearEquiv.refl _ _
  exact eq_of_idemRepToPrimIdx_eq a b ha0 ha1 hb0 hb1
    ((nonempty_dihedRightIdeal_dihedPrimIdem_linearEquiv_iff (K := K)).mp
      ⟨((heqEquiv (dihedIdempotentRep_eq_dihedPrimIdem ha0 ha1).symm).trans φ).trans
        (heqEquiv (dihedIdempotentRep_eq_dihedPrimIdem hb0 hb1))⟩)

/-- Over a field `K` of characteristic not `2`, for any two idempotents `x` and `y` in
$K[D_\infty]$, the principal right ideals `dihedRightIdeal x` and `dihedRightIdeal y` are
isomorphic as right $K[D_\infty]$-modules if and only if `x` and `y` are conjugate in
$K[D_\infty]$. -/
theorem nonempty_dihedRightIdeal_linearEquiv_iff_isConj {x y : K[DihedralGroup 0]}
    (hx : IsIdempotentElem x) (hy : IsIdempotentElem y) :
    Nonempty (↥(dihedRightIdeal x) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ] ↥(dihedRightIdeal y)) ↔
      IsConj x y where
  mp := by
    rintro ⟨φ⟩
    obtain ⟨a, hxa, -⟩ := existsUnique_dihedIdempotentRep_isConj hx
    obtain ⟨b, hyb, -⟩ := existsUnique_dihedIdempotentRep_isConj hy
    obtain ⟨φa⟩ := nonempty_dihedRightIdeal_linearEquiv_of_isConj
      (isIdempotentElem_dihedIdempotentRep a) hx hxa.symm
    obtain ⟨φb⟩ := nonempty_dihedRightIdeal_linearEquiv_of_isConj
      hy (isIdempotentElem_dihedIdempotentRep b) hyb
    have hab : a = b := dihedIdempotentRep_inj_of_linearEquiv ((φa.trans φ).trans φb)
    exact hxa.trans (hab ▸ hyb.symm)
  mpr := nonempty_dihedRightIdeal_linearEquiv_of_isConj hx hy

/-- Over a field `K` of characteristic not `2`, every indecomposable principal right ideal
`dihedRightIdeal x` generated by an idempotent `x` in $K[D_\infty]$ is isomorphic as a right
$K[D_\infty]$-module to `dihedRightIdeal (dihedPrimIdem K i)` for a unique `i : Fin 4`. -/
theorem existsUnique_dihedPrimIdem_linearEquiv {x : K[DihedralGroup 0]}
    (hx : IsIdempotentElem x)
    (hind : TauCeti.IsIndecomposableModule K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal x)) :
    ∃! i : Fin 4, Nonempty (↥(dihedRightIdeal x) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      ↥(dihedRightIdeal (dihedPrimIdem K i))) := by
  simpa only [fun i ↦ nonempty_dihedRightIdeal_linearEquiv_iff_isConj hx
    (isIdempotentElem_dihedPrimIdem i)] using
    existsUnique_dihedPrimIdem_isConj ((isIndecomposableModule_dihedRightIdeal_iff hx).mp hind)

/-- Over a field `K` of characteristic not `2`, every indecomposable principal right ideal
`dihedRightIdeal x` generated by an idempotent `x` in $K[D_\infty]$ is infinite-dimensional over
`K`. -/
theorem not_moduleFinite_dihedRightIdeal_of_isIndecomposableModule {x : K[DihedralGroup 0]}
    (hx : IsIdempotentElem x)
    (hind : TauCeti.IsIndecomposableModule K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal x)) :
    ¬ Module.Finite K ↥(dihedRightIdeal x) := by
  obtain ⟨i, ⟨φ⟩, -⟩ := existsUnique_dihedPrimIdem_linearEquiv hx hind
  exact fun _ ↦ not_moduleFinite_dihedRightIdeal_dihedPrimIdem i
    (Module.Finite.equiv (dihedRightIdealRestrictScalarsLinearEquiv φ))

end Classification

/-! ### Quotient of isomorphism classes of indecomposable projective modules $x R$ -/

section IsoClasses

/-- Subtype of idempotents `x` in $K[D_\infty]$ whose generated right ideal `dihedRightIdeal x` is
projective and indecomposable as a right $K[D_\infty]$-module. -/
@[expose]
def DihedIndecIdemProj (K : Type u) [Field K] : Type u :=
  {x : K[DihedralGroup 0] //
    IsIdempotentElem x ∧
    Module.Projective K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal x) ∧
    TauCeti.IsIndecomposableModule K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal x)}

/-- Explicit definition of `DihedIndecIdemProj K`. -/
theorem dihedIndecIdemProj_def (K : Type u) [Field K] :
    DihedIndecIdemProj K =
      {x : K[DihedralGroup 0] //
        IsIdempotentElem x ∧
        Module.Projective K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal x) ∧
        TauCeti.IsIndecomposableModule K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal x)} := (rfl)

/-- Right $K[D_\infty]$-module isomorphism `Setoid` on `DihedIndecIdemProj K`. -/
@[expose, instance_reducible]
def dihedIndecIdemProjSetoid (K : Type u) [Field K] : Setoid (DihedIndecIdemProj K) where
  r x y := Nonempty (↥(dihedRightIdeal x.1) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ] ↥(dihedRightIdeal y.1))
  iseqv :=
    { refl := fun _ ↦ ⟨LinearEquiv.refl _ _⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

attribute [instance] dihedIndecIdemProjSetoid

/-- Two elements of `DihedIndecIdemProj K` are `dihedIndecIdemProjSetoid`-equivalent if and only if
their generated principal right ideals are isomorphic as right $K[D_\infty]$-modules. -/
@[simp, grind =]
theorem dihedIndecIdemProjSetoid_equiv_iff {K : Type u} [Field K]
    {x y : DihedIndecIdemProj K} :
    (x ≈ y) ↔
      Nonempty (↥(dihedRightIdeal x.1) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ] ↥(dihedRightIdeal y.1)) :=
  Iff.rfl

section IsoClassesCharNeTwo

variable (K : Type u) [Field K] [NeZero (2 : K)]

/-- Bijection between `Fin 4` and the right-module isomorphism classes of indecomposable projective
modules of the form $x R$ (`Quotient (dihedIndecIdemProjSetoid K)`), sending `i` to the class of
`dihedPrimIdem K i`. -/
noncomputable def dihedIndecIdemProjIsoClassesEquiv :
    Fin 4 ≃ Quotient (dihedIndecIdemProjSetoid K) :=
  Equiv.ofBijective
    (fun i ↦ ⟦⟨dihedPrimIdem K i, isIdempotentElem_dihedPrimIdem i,
      projective_dihedRightIdeal_dihedPrimIdem i,
      isIndecomposableModule_dihedRightIdeal_dihedPrimIdem i⟩⟧)
    ⟨fun i j hij ↦
      nonempty_dihedRightIdeal_dihedPrimIdem_linearEquiv_iff.mp (Quotient.exact hij),
     fun q ↦ Quotient.inductionOn q fun ⟨x, hx, _, hind⟩ ↦ by
      obtain ⟨i, ⟨φ⟩, -⟩ := existsUnique_dihedPrimIdem_linearEquiv hx hind
      exact ⟨i, Quotient.sound ⟨φ.symm⟩⟩⟩

/-- `dihedIndecIdemProjIsoClassesEquiv K` sends `i` to the isomorphism class of
`dihedPrimIdem K i`. -/
@[simp, grind =]
theorem dihedIndecIdemProjIsoClassesEquiv_apply (i : Fin 4) :
    dihedIndecIdemProjIsoClassesEquiv K i =
      ⟦⟨dihedPrimIdem K i, isIdempotentElem_dihedPrimIdem i,
        projective_dihedRightIdeal_dihedPrimIdem i,
        isIndecomposableModule_dihedRightIdeal_dihedPrimIdem i⟩⟧ := (rfl)

/-- Over any field `K` of characteristic not `2`, there are `4` isomorphism classes of
indecomposable projective right $K[D_\infty]$-modules of the form $x R$ (`x` idempotent). -/
theorem card_dihedIndecIdemProj_isoClasses :
    Nat.card (Quotient (dihedIndecIdemProjSetoid K)) = 4 := by
  rw [Nat.card_congr (dihedIndecIdemProjIsoClassesEquiv K).symm, Nat.card_fin]

variable {K}

/-- Categorical characterization in `ModuleCat K[DihedralGroup 0]ᵐᵒᵖ`: an object `M` is
indecomposable, projective, and isomorphic to `dihedRightIdeal x` for some idempotent `x` if and
only if `M` is isomorphic to one of the four canonical right ideals
`dihedRightIdeal (dihedPrimIdem K i)`. -/
theorem indecomposable_and_projective_and_exists_iso_iff
    {M : ModuleCat.{u} K[DihedralGroup 0]ᵐᵒᵖ} :
    (Indecomposable M ∧ Module.Projective K[DihedralGroup 0]ᵐᵒᵖ M ∧
      ∃ x : K[DihedralGroup 0], IsIdempotentElem x ∧
        Nonempty (M ≅ ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal x))) ↔
      ∃ i : Fin 4,
        Nonempty (M ≅ ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ
          ↥(dihedRightIdeal (dihedPrimIdem K i))) where
  mp hM := by
    obtain ⟨x, hx, ⟨e⟩⟩ := hM.2.2
    have hindM : TauCeti.IsIndecomposableModule K[DihedralGroup 0]ᵐᵒᵖ M :=
      (TauCeti.indecomposable_iff_isIndecomposableModule M).mp hM.1
    obtain ⟨i, ⟨φ⟩, -⟩ := existsUnique_dihedPrimIdem_linearEquiv hx
      (hindM.of_linearEquiv e.toLinearEquiv)
    exact ⟨i, ⟨e ≪≫ φ.toModuleIso⟩⟩
  mpr := by
    rintro ⟨i, ⟨e⟩⟩
    have := projective_dihedRightIdeal_dihedPrimIdem (K := K) i
    refine ⟨(indecomposable_moduleCat_dihedPrimIdem i).of_iso e.symm,
      Module.Projective.of_equiv e.symm.toLinearEquiv,
      dihedPrimIdem K i, isIdempotentElem_dihedPrimIdem i, ⟨e⟩⟩

/-- Every indecomposable projective object `M` of `ModuleCat K[DihedralGroup 0]ᵐᵒᵖ` isomorphic to
`dihedRightIdeal x` for an idempotent `x` is isomorphic to
`dihedRightIdeal (dihedPrimIdem K i)` for a unique `i : Fin 4`. -/
theorem existsUnique_moduleCat_iso_dihedPrimIdem
    {M : ModuleCat.{u} K[DihedralGroup 0]ᵐᵒᵖ}
    (hM : Indecomposable M ∧ Module.Projective K[DihedralGroup 0]ᵐᵒᵖ M ∧
      ∃ x : K[DihedralGroup 0], IsIdempotentElem x ∧
        Nonempty (M ≅ ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal x))) :
    ∃! i : Fin 4,
      Nonempty (M ≅ ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ
        ↥(dihedRightIdeal (dihedPrimIdem K i))) := by
  obtain ⟨i, ⟨e⟩⟩ := indecomposable_and_projective_and_exists_iso_iff.mp hM
  refine ⟨i, ⟨e⟩, fun j ⟨ej⟩ ↦ ?_⟩
  exact nonempty_moduleCat_dihedPrimIdem_iso_iff.mp ⟨ej.symm ≪≫ e⟩

end IsoClassesCharNeTwo

end IsoClasses

/-! ### Two distinct indecomposable decompositions and refutation of Krull--Schmidt -/

section DecompDefs

variable (K : Type u) [Field K]

/-- First canonical two-summand decomposition `![eR, (1 - e)R]` of $K[D_\infty]$ in
`ModuleCat K[DihedralGroup 0]ᵐᵒᵖ`. -/
noncomputable def dihedDecompE : Fin 2 → ModuleCat.{u} K[DihedralGroup 0]ᵐᵒᵖ :=
  ![ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedIdemE K)),
    ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (1 - dihedIdemE K))]

/-- Explicit definition of `dihedDecompE K`. -/
theorem dihedDecompE_def :
    dihedDecompE K =
      ![ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedIdemE K)),
        ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (1 - dihedIdemE K))] := (rfl)

/-- First summand of `dihedDecompE K`. -/
@[simp, grind =]
theorem dihedDecompE_zero :
    dihedDecompE K 0 = ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedIdemE K)) :=
  (rfl)

/-- Second summand of `dihedDecompE K`. -/
@[simp, grind =]
theorem dihedDecompE_one :
    dihedDecompE K 1 =
      ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (1 - dihedIdemE K)) :=
  (rfl)

/-- Second canonical two-summand decomposition `![e'R, (1 - e')R]` of $K[D_\infty]$ in
`ModuleCat K[DihedralGroup 0]ᵐᵒᵖ`. -/
noncomputable def dihedDecompE' : Fin 2 → ModuleCat.{u} K[DihedralGroup 0]ᵐᵒᵖ :=
  ![ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedIdemE' K)),
    ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (1 - dihedIdemE' K))]

/-- Explicit definition of `dihedDecompE' K`. -/
theorem dihedDecompE'_def :
    dihedDecompE' K =
      ![ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedIdemE' K)),
        ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (1 - dihedIdemE' K))] := (rfl)

/-- First summand of `dihedDecompE' K`. -/
@[simp, grind =]
theorem dihedDecompE'_zero :
    dihedDecompE' K 0 = ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedIdemE' K)) :=
  (rfl)

/-- Second summand of `dihedDecompE' K`. -/
@[simp, grind =]
theorem dihedDecompE'_one :
    dihedDecompE' K 1 =
      ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (1 - dihedIdemE' K)) :=
  (rfl)

end DecompDefs

section FiniteProductsInstances

/-- `TauCeti.finiteProjectiveModules` over $K[D_\infty]^{\mathrm{op}}$ is closed under finite
products. -/
instance instIsClosedUnderFiniteProductsFiniteProjectiveDihed {K : Type u} [Ring K] :
    (TauCeti.finiteProjectiveModules K[DihedralGroup 0]ᵐᵒᵖ).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- `ModuleCat.isFG` over $K[D_\infty]^{\mathrm{op}}$ is closed under finite products. -/
instance instIsClosedUnderFiniteProductsIsFGDihed {K : Type u} [Ring K] :
    (ModuleCat.isFG.{u} K[DihedralGroup 0]ᵐᵒᵖ).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

private def piFinTwoLinearEquiv {R : Type u} [Semiring R] (P : Fin 2 → Type u)
    [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)] :
    (∀ i : Fin 2, P i) ≃ₗ[R] P 0 × P 1 where
  toFun g := (g 0, g 1)
  invFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  left_inv g := by
    funext ⟨i, hi⟩
    interval_cases i <;> rfl
  right_inv _ := Prod.ext rfl rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma indecomposable_fullSubcategory_of_obj {K : Type u} [Ring K]
    (P : ObjectProperty (ModuleCat.{u} K[DihedralGroup 0]ᵐᵒᵖ)) [P.IsClosedUnderFiniteProducts]
    {X : P.FullSubcategory} (hX : Indecomposable X.obj) :
    let _ : HasBinaryBiproducts P.FullSubcategory := hasBinaryBiproducts_of_finite_biproducts _
    Indecomposable X := by
  let _ : HasBinaryBiproducts P.FullSubcategory := hasBinaryBiproducts_of_finite_biproducts _
  refine TauCeti.indecomposable_of_idempotent_eq_zero_or_id (fun h0 ↦ hX.1 ?_) fun e he ↦ ?_
  · rw [IsZero.iff_id_eq_zero]
    have hm := congrArg P.ι.map ((IsZero.iff_id_eq_zero X).mp h0)
    rw [P.ι.map_id, P.ι.map_zero] at hm
    exact hm
  · have hsq : P.ι.map e ≫ P.ι.map e = P.ι.map e := by rw [← P.ι.map_comp, he]
    exact (TauCeti.idempotent_eq_zero_or_id_of_indecomposable hX hsq).imp
      (fun h ↦ P.ι.map_injective (h.trans (P.ι.map_zero X X).symm))
      (fun h ↦ P.ι.map_injective (h.trans (P.ι.map_id X).symm))

end FiniteProductsInstances

section NoKrullSchmidt

variable {K : Type u} [Field K] [NeZero (2 : K)]

/-- Over a field `K` of characteristic not `2`, both summands `dihedDecompE K i` are indecomposable
in `ModuleCat K[DihedralGroup 0]ᵐᵒᵖ`. -/
theorem indecomposable_dihedDecompE (i : Fin 2) : Indecomposable (dihedDecompE K i) := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, dihedDecompE_zero, dihedDecompE_one]
  · rw [← dihedPrimIdem_zero]
    exact indecomposable_moduleCat_dihedPrimIdem 0
  · rw [← dihedPrimIdem_one]
    exact indecomposable_moduleCat_dihedPrimIdem 1

/-- Over a field `K` of characteristic not `2`, both summands `dihedDecompE' K i` are
indecomposable in `ModuleCat K[DihedralGroup 0]ᵐᵒᵖ`. -/
theorem indecomposable_dihedDecompE' (i : Fin 2) : Indecomposable (dihedDecompE' K i) := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, dihedDecompE'_zero, dihedDecompE'_one]
  · rw [← dihedPrimIdem_two]
    exact indecomposable_moduleCat_dihedPrimIdem 2
  · rw [← dihedPrimIdem_three]
    exact indecomposable_moduleCat_dihedPrimIdem 3

/-- Over a field `K` of characteristic not `2`, both summands `dihedDecompE K i` belong to
`TauCeti.finiteProjectiveModules K[DihedralGroup 0]ᵐᵒᵖ`. -/
theorem finiteProjective_dihedDecompE (i : Fin 2) :
    TauCeti.finiteProjectiveModules K[DihedralGroup 0]ᵐᵒᵖ (dihedDecompE K i) := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, dihedDecompE_zero, dihedDecompE_one]
  · exact TauCeti.finiteProjectiveModules_iff.mpr
      ⟨inferInstance, projective_dihedRightIdeal isIdempotentElem_dihedIdemE⟩
  · exact TauCeti.finiteProjectiveModules_iff.mpr
      ⟨inferInstance, projective_dihedRightIdeal isIdempotentElem_one_sub_dihedIdemE⟩

/-- Over a field `K` of characteristic not `2`, both summands `dihedDecompE' K i` belong to
`TauCeti.finiteProjectiveModules K[DihedralGroup 0]ᵐᵒᵖ`. -/
theorem finiteProjective_dihedDecompE' (i : Fin 2) :
    TauCeti.finiteProjectiveModules K[DihedralGroup 0]ᵐᵒᵖ (dihedDecompE' K i) := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, dihedDecompE'_zero, dihedDecompE'_one]
  · exact TauCeti.finiteProjectiveModules_iff.mpr
      ⟨inferInstance, projective_dihedRightIdeal isIdempotentElem_dihedIdemE'⟩
  · exact TauCeti.finiteProjectiveModules_iff.mpr
      ⟨inferInstance, projective_dihedRightIdeal isIdempotentElem_one_sub_dihedIdemE'⟩

/-- Canonical biproduct isomorphism `⨁ dihedDecompE K ≅ R` in `ModuleCat K[DihedralGroup 0]ᵐᵒᵖ`. -/
noncomputable def biproductDihedDecompEIsoSelf :
    ⨁ dihedDecompE K ≅ ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ K[DihedralGroup 0] :=
  ModuleCat.biproductIsoPi (dihedDecompE K) ≪≫
    ((piFinTwoLinearEquiv (R := K[DihedralGroup 0]ᵐᵒᵖ)
      (fun i ↦ (dihedDecompE K i : Type u))).trans
      (dihedRightIdealProdEquivSelf isIdempotentElem_dihedIdemE)).toModuleIso

/-- Canonical biproduct isomorphism `⨁ dihedDecompE' K ≅ R` in
`ModuleCat K[DihedralGroup 0]ᵐᵒᵖ`. -/
noncomputable def biproductDihedDecompE'IsoSelf :
    ⨁ dihedDecompE' K ≅ ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ K[DihedralGroup 0] :=
  ModuleCat.biproductIsoPi (dihedDecompE' K) ≪≫
    ((piFinTwoLinearEquiv (R := K[DihedralGroup 0]ᵐᵒᵖ)
      (fun i ↦ (dihedDecompE' K i : Type u))).trans
      (dihedRightIdealProdEquivSelf isIdempotentElem_dihedIdemE')).toModuleIso

/-- Canonical biproduct isomorphism `⨁ dihedDecompE K ≅ ⨁ dihedDecompE' K` between the two
indecomposable decompositions of $K[D_\infty]$. -/
noncomputable def biproductDihedDecompEIsoE' :
    ⨁ dihedDecompE K ≅ ⨁ dihedDecompE' K :=
  biproductDihedDecompEIsoSelf ≪≫ biproductDihedDecompE'IsoSelf.symm

/-- No bijection `σ : Fin 2 ≃ Fin 2` matches the summands of `dihedDecompE K` with those of
`dihedDecompE' K` up to isomorphism in `ModuleCat K[DihedralGroup 0]ᵐᵒᵖ`. -/
theorem not_exists_equiv_iso_dihedDecompE_dihedDecompE' :
    ¬ ∃ σ : Fin 2 ≃ Fin 2, ∀ i : Fin 2, Nonempty (dihedDecompE K i ≅ dihedDecompE' K (σ i)) := by
  rintro ⟨σ, hσ⟩
  have h0 := hσ 0
  generalize σ 0 = j at h0
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, dihedDecompE_zero, dihedDecompE'_zero,
      dihedDecompE'_one] at h0
  · rw [← dihedPrimIdem_zero, ← dihedPrimIdem_two, nonempty_moduleCat_dihedPrimIdem_iso_iff] at h0
    exact absurd h0 (by decide)
  · rw [← dihedPrimIdem_zero, ← dihedPrimIdem_three, nonempty_moduleCat_dihedPrimIdem_iso_iff] at h0
    exact absurd h0 (by decide)

private theorem not_isKrullSchmidt_fullSubcategory_of_dihedDecomp
    (P : ObjectProperty (ModuleCat.{u} K[DihedralGroup 0]ᵐᵒᵖ)) [P.IsClosedUnderFiniteProducts]
    (hPE : ∀ i : Fin 2, P (dihedDecompE K i))
    (hPE' : ∀ i : Fin 2, P (dihedDecompE' K i)) :
    ¬ TauCeti.IsKrullSchmidt P.FullSubcategory := by
  intro hKS
  let _ : HasBinaryBiproducts P.FullSubcategory := hasBinaryBiproducts_of_finite_biproducts _
  let F : Fin 2 → P.FullSubcategory := fun i ↦ ⟨dihedDecompE K i, hPE i⟩
  let G : Fin 2 → P.FullSubcategory := fun i ↦ ⟨dihedDecompE' K i, hPE' i⟩
  have hFloc : ∀ i : Fin 2, IsLocalRing (End (F i)) := fun i ↦
    (TauCeti.IsKrullSchmidt.indecomposable_iff_isLocalRing_end (F i)).mp
      (indecomposable_fullSubcategory_of_obj P (indecomposable_dihedDecompE i))
  have hGloc : ∀ j : Fin 2, IsLocalRing (End (G j)) := fun j ↦
    (TauCeti.IsKrullSchmidt.indecomposable_iff_isLocalRing_end (G j)).mp
      (indecomposable_fullSubcategory_of_obj P (indecomposable_dihedDecompE' j))
  let φ : ⨁ F ≅ ⨁ G := P.fullyFaithfulι.preimageIso
    (P.ι.mapBiproduct F ≪≫ biproductDihedDecompEIsoE' ≪≫ (P.ι.mapBiproduct G).symm)
  obtain ⟨σ, hσ⟩ := TauCeti.exists_equiv_iso_of_biproduct_iso_of_isLocalRing F G hFloc hGloc φ
  exact not_exists_equiv_iso_dihedDecompE_dihedDecompE'
    ⟨σ, fun i ↦ ⟨P.ι.mapIso (hσ i).some⟩⟩

variable (K) in
/-- Over any field `K` of characteristic not `2`, the full subcategory of finitely generated
projective right $K[D_\infty]$-modules is not a Krull--Schmidt category. -/
theorem not_isKrullSchmidt_finiteProjectiveModules :
    ¬ TauCeti.IsKrullSchmidt
        (TauCeti.finiteProjectiveModules K[DihedralGroup 0]ᵐᵒᵖ).FullSubcategory :=
  not_isKrullSchmidt_fullSubcategory_of_dihedDecomp
    (TauCeti.finiteProjectiveModules K[DihedralGroup 0]ᵐᵒᵖ)
    finiteProjective_dihedDecompE finiteProjective_dihedDecompE'

variable (K) in
/-- Over any field `K` of characteristic not `2`, the category `FGModuleCat K[DihedralGroup 0]ᵐᵒᵖ`
of finitely generated right $K[D_\infty]$-modules is not a Krull--Schmidt category. -/
theorem not_isKrullSchmidt_fgModuleCat :
    ¬ TauCeti.IsKrullSchmidt (FGModuleCat.{u} K[DihedralGroup 0]ᵐᵒᵖ) :=
  not_isKrullSchmidt_fullSubcategory_of_dihedDecomp
    (ModuleCat.isFG.{u} K[DihedralGroup 0]ᵐᵒᵖ)
    (fun i ↦ TauCeti.finiteProjectiveModules_le_finiteModules _ _ (finiteProjective_dihedDecompE i))
    (fun i ↦
      TauCeti.finiteProjectiveModules_le_finiteModules _ _ (finiteProjective_dihedDecompE' i))

end NoKrullSchmidt

/-! ### Grothendieck-group (`ExactK0`) relation of the two decompositions -/

section ExactK0Relation

section SelfFiniteProjective

variable (K : Type u) [Ring K]

private lemma dihedRightIdeal_one_eq_top :
    dihedRightIdeal (1 : K[DihedralGroup 0]) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  exact mem_dihedRightIdeal_iff.mpr ⟨y, one_mul y⟩

/-- The regular right $K[D_\infty]$-module $K[D_\infty]$ bundled as an object of
`(TauCeti.finiteProjectiveModules K[DihedralGroup 0]ᵐᵒᵖ).FullSubcategory`. -/
noncomputable def dihedSelfFiniteProjective :
    (TauCeti.finiteProjectiveModules K[DihedralGroup 0]ᵐᵒᵖ).FullSubcategory :=
  ⟨ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ K[DihedralGroup 0], by
    let e := LinearEquiv.ofTop (dihedRightIdeal (1 : K[DihedralGroup 0]))
      (dihedRightIdeal_one_eq_top K)
    have := projective_dihedRightIdeal (_root_.IsIdempotentElem.one :
      IsIdempotentElem (1 : K[DihedralGroup 0]))
    exact TauCeti.finiteProjectiveModules_iff.mpr
      ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩⟩

/-- Explicit underlying `ModuleCat` object of `dihedSelfFiniteProjective K`. -/
@[simp, grind =]
theorem dihedSelfFiniteProjective_obj :
    (dihedSelfFiniteProjective K).obj =
      ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ K[DihedralGroup 0] := (rfl)

end SelfFiniteProjective

section PrimIdemExactK0

variable (K : Type u) [Field K] [NeZero (2 : K)]

/-- The four canonical indecomposable projective right ideals `dihedRightIdeal (dihedPrimIdem K i)`
bundled as objects of `(TauCeti.finiteProjectiveModules K[DihedralGroup 0]ᵐᵒᵖ).FullSubcategory`. -/
noncomputable def dihedPrimIdemFiniteProjective (i : Fin 4) :
    (TauCeti.finiteProjectiveModules K[DihedralGroup 0]ᵐᵒᵖ).FullSubcategory :=
  ⟨ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedPrimIdem K i)),
    TauCeti.finiteProjectiveModules_iff.mpr
      ⟨inferInstance, projective_dihedRightIdeal_dihedPrimIdem i⟩⟩

/-- Explicit underlying `ModuleCat` object of `dihedPrimIdemFiniteProjective K i`. -/
@[simp, grind =]
theorem dihedPrimIdemFiniteProjective_obj (i : Fin 4) :
    (dihedPrimIdemFiniteProjective K i).obj =
      ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedPrimIdem K i)) := (rfl)

private lemma dihedPrimIdemFiniteProjective_eq_mk (i : Fin 4) {x : K[DihedralGroup 0]}
    (hx : dihedPrimIdem K i = x)
    (hp : TauCeti.finiteProjectiveModules K[DihedralGroup 0]ᵐᵒᵖ
      (ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal x))) :
    dihedPrimIdemFiniteProjective K i =
      ⟨ModuleCat.of K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal x), hp⟩ := by
  subst hx
  rfl

/-- In `TauCeti.ExactK0 (TauCeti.finiteProjectiveModulesExactStructure K[DihedralGroup 0]ᵐᵒᵖ)`, the
sum of the classes of $e R$ and $(1 - e) R$ equals the class of $R$. -/
theorem exactK0_dihedPrimIdem_zero_add_one :
    (TauCeti.ExactK0.of.{u} (dihedPrimIdemFiniteProjective K 0) +
      TauCeti.ExactK0.of.{u} (dihedPrimIdemFiniteProjective K 1) :
      TauCeti.ExactK0.{u}
        (TauCeti.finiteProjectiveModulesExactStructure K[DihedralGroup 0]ᵐᵒᵖ)) =
    TauCeti.ExactK0.of.{u} (dihedSelfFiniteProjective K) := by
  rw [TauCeti.exactK0_of_eq_add_of_isCompl (dihedSelfFiniteProjective K)
    (isCompl_dihedRightIdeal_dihedIdemE (K := K))]
  congr 2
  · exact dihedPrimIdemFiniteProjective_eq_mk K 0 (dihedPrimIdem_zero K) _
  · exact dihedPrimIdemFiniteProjective_eq_mk K 1 (dihedPrimIdem_one K) _

/-- In `TauCeti.ExactK0 (TauCeti.finiteProjectiveModulesExactStructure K[DihedralGroup 0]ᵐᵒᵖ)`, the
sum of the classes of $e' R$ and $(1 - e') R$ equals the class of $R$. -/
theorem exactK0_dihedPrimIdem_two_add_three :
    (TauCeti.ExactK0.of.{u} (dihedPrimIdemFiniteProjective K 2) +
      TauCeti.ExactK0.of.{u} (dihedPrimIdemFiniteProjective K 3) :
      TauCeti.ExactK0.{u}
        (TauCeti.finiteProjectiveModulesExactStructure K[DihedralGroup 0]ᵐᵒᵖ)) =
    TauCeti.ExactK0.of.{u} (dihedSelfFiniteProjective K) := by
  rw [TauCeti.exactK0_of_eq_add_of_isCompl (dihedSelfFiniteProjective K)
    (isCompl_dihedRightIdeal_dihedIdemE' (K := K))]
  congr 2
  · exact dihedPrimIdemFiniteProjective_eq_mk K 2 (dihedPrimIdem_two K) _
  · exact dihedPrimIdemFiniteProjective_eq_mk K 3 (dihedPrimIdem_three K) _

/-- Grothendieck-group relation $[e R] + [(1 - e) R] = [e' R] + [(1 - e') R]$ in
`TauCeti.ExactK0 (TauCeti.finiteProjectiveModulesExactStructure K[DihedralGroup 0]ᵐᵒᵖ)`. -/
theorem exactK0_dihedPrimIdem_zero_add_one_eq_two_add_three :
    (TauCeti.ExactK0.of.{u} (dihedPrimIdemFiniteProjective K 0) +
      TauCeti.ExactK0.of.{u} (dihedPrimIdemFiniteProjective K 1) :
      TauCeti.ExactK0.{u}
        (TauCeti.finiteProjectiveModulesExactStructure K[DihedralGroup 0]ᵐᵒᵖ)) =
    TauCeti.ExactK0.of.{u} (dihedPrimIdemFiniteProjective K 2) +
      TauCeti.ExactK0.of.{u} (dihedPrimIdemFiniteProjective K 3) :=
  (exactK0_dihedPrimIdem_zero_add_one K).trans (exactK0_dihedPrimIdem_two_add_three K).symm

end PrimIdemExactK0

end ExactK0Relation

/-! ### Non-vacuity witness on a non-monomial primitive idempotent -/

section NonvacuityWitness

/-- Joint intended-domain verification on the non-monomial primitive idempotent
`dihedNontrivialPrimIdem K`: its generated right ideal is idempotent-generated, projective,
indecomposable, and infinite-dimensional over `K`, `dihedNontrivialPrimIdem K` is distinct from all
four canonical representatives `dihedPrimIdem K i`, and yet its right ideal is isomorphic to
`dihedRightIdeal (dihedPrimIdem K i)` for a unique `i : Fin 4`. -/
theorem nontrivialPrimIdem_rightIdeal_spec {K : Type u} [Field K] [NeZero (2 : K)] :
    IsIdempotentElem (dihedNontrivialPrimIdem K) ∧
    Module.Projective K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal (dihedNontrivialPrimIdem K)) ∧
    TauCeti.IsIndecomposableModule K[DihedralGroup 0]ᵐᵒᵖ
      ↥(dihedRightIdeal (dihedNontrivialPrimIdem K)) ∧
    ¬ Module.Finite K ↥(dihedRightIdeal (dihedNontrivialPrimIdem K)) ∧
    (∀ i : Fin 4, dihedNontrivialPrimIdem K ≠ dihedPrimIdem K i) ∧
    (∃! i : Fin 4, Nonempty (↥(dihedRightIdeal (dihedNontrivialPrimIdem K)) ≃ₗ[
      K[DihedralGroup 0]ᵐᵒᵖ] ↥(dihedRightIdeal (dihedPrimIdem K i)))) := by
  have hprim := isPrimitiveIdempotent_dihedNontrivialPrimIdem (K := K)
  have hidem := hprim.isIdempotentElem
  have hind := (isIndecomposableModule_dihedRightIdeal_iff hidem).mpr hprim
  exact ⟨hidem, projective_dihedRightIdeal hidem, hind,
    not_moduleFinite_dihedRightIdeal_of_isIndecomposableModule hidem hind,
    dihedNontrivialPrimIdem_ne_dihedPrimIdem,
    existsUnique_dihedPrimIdem_linearEquiv hidem hind⟩

/-- Concrete unconditional specialization of `nontrivialPrimIdem_rightIdeal_spec` over
`AlgebraicClosure ℚ`. -/
theorem nontrivialPrimIdem_rightIdeal_algClosureRat_spec :
    IsIdempotentElem (dihedNontrivialPrimIdem (AlgebraicClosure ℚ)) ∧
    Module.Projective (AlgebraicClosure ℚ)[DihedralGroup 0]ᵐᵒᵖ
      ↥(dihedRightIdeal (dihedNontrivialPrimIdem (AlgebraicClosure ℚ))) ∧
    TauCeti.IsIndecomposableModule (AlgebraicClosure ℚ)[DihedralGroup 0]ᵐᵒᵖ
      ↥(dihedRightIdeal (dihedNontrivialPrimIdem (AlgebraicClosure ℚ))) ∧
    ¬ Module.Finite (AlgebraicClosure ℚ)
      ↥(dihedRightIdeal (dihedNontrivialPrimIdem (AlgebraicClosure ℚ))) ∧
    (∀ i : Fin 4,
      dihedNontrivialPrimIdem (AlgebraicClosure ℚ) ≠ dihedPrimIdem (AlgebraicClosure ℚ) i) ∧
    (∃! i : Fin 4, Nonempty (↥(dihedRightIdeal (dihedNontrivialPrimIdem (AlgebraicClosure ℚ))) ≃ₗ[
      (AlgebraicClosure ℚ)[DihedralGroup 0]ᵐᵒᵖ]
      ↥(dihedRightIdeal (dihedPrimIdem (AlgebraicClosure ℚ) i)))) :=
  nontrivialPrimIdem_rightIdeal_spec

end NonvacuityWitness

end MonoidAlgebra

end Papers.arxiv_2310_09591

end
