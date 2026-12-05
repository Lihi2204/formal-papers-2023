module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Grimpen, Anastasios Stefanou,
   "Cofiltrations of spanning trees in multiparameter persistent homology", arXiv:2312.00235,
   https://arxiv.org/abs/2312.00235v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalModule
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Adjunction.Whiskering

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Free $k$-Spans and Upper-Set Decomposable Persistence Modules

This module formalizes Section 5.1–5.2 (`\label{sect:r-spans}`, lines 896–941) of Fritz Grimpen
and Anastasios Stefanou, *Cofiltrations of spanning trees in multiparameter persistent homology*
(`arXiv:2312.00235v1`, <https://arxiv.org/abs/2312.00235v1>).

## Main declarations

- **Free $k$-span and forgetful functors on diagrams**:
  - `Papers.arxiv_2312_00235.forgetPersistenceModuleFunctor`,
    `Papers.arxiv_2312_00235.freePersistenceModuleFunctor`: pointwise forgetful functor `U_Q`
    and free $k$-span functor `k_Q` between `Q ⥤ Type u` and `Q ⥤ ModuleCat.{u} k`.
  - `Papers.arxiv_2312_00235.freePersistenceModuleAdjunction`: the sharp repaired adjunction
    `freePersistenceModuleFunctor Q k ⊣ forgetPersistenceModuleFunctor Q k`, together with
    `Papers.arxiv_2312_00235.freePersistenceModuleFunctorSigmaIso`.
  - `Papers.arxiv_2312_00235.isEmpty_forget_adj_free_persistenceModule`: proof that for every
    nonempty category `Q` and every ring `k`, there is no adjunction in the reversed direction
    `forgetPersistenceModuleFunctor Q k ⊣ freePersistenceModuleFunctor Q k`.
- **Upper-set persistent sets and decomposable persistence modules**:
  - `Papers.arxiv_2312_00235.ptUpperSet`,
    `Papers.arxiv_2312_00235.upperSetModule`: the upper-set indicator persistent set
    `pt[U] : Q ⥤ Type u` and its free persistence module
    `upperSetModule k U hU : Q ⥤ ModuleCat.{u} k`.
  - `Papers.arxiv_2312_00235.upperSetModuleIsoIntervalModule`: natural isomorphism
    `upperSetModule k U hU ≅ CategoryTheory.intervalModule k U`.
  - `Papers.arxiv_2312_00235.IsUpperSetDecomposable`,
    `Papers.arxiv_2312_00235.IsUpperSetDecomposable.of_iso`,
    `Papers.arxiv_2312_00235.isUpperSetDecomposable_upperSetModule`,
    `Papers.arxiv_2312_00235.isUpperSetDecomposable_sigma`: upper-set decomposability and
    closure under isomorphisms and indexed coproducts.

## Source correspondence

* `arXiv:2312.00235v1` (`stp.tex`, Section 5 `\label{sect:r-spans}`,
  lines 896–941):
  - Lines 899–923: `forgetPersistenceModuleFunctor`,
    `freePersistenceModuleFunctor`, `freePersistenceModuleAdjunction`,
    `freePersistenceModuleFunctorSigmaIso`, `isEmpty_forget_adj_free_persistenceModule`.
  - Definition 5.2 (lines 924–940): `ptUpperSet`, `upperSetModule`,
    `upperSetModuleIsoIntervalModule`, `IsUpperSetDecomposable`,
    `IsUpperSetDecomposable.of_iso`, `isUpperSetDecomposable_upperSetModule`,
    `isUpperSetDecomposable_sigma`.

## Formalization Notes

* **Reversed adjunction direction in Lemma 5.1 (`\label{lem:adj}`, lines 910–920 of
  `stp.tex`, `arXiv:2312.00235v1`)**: Lines 912 and 918 print `U_Q ⊣ k_Q` ("`U_Q` is left-adjoint
  to `k_Q`"), and line 915 reverses the hom-set equivalence of `k ⊣ U_0`. Elsewhere in the same
  preprint, line 901 states "`U_0` is right-adjoint to the `k`-span functor `k`", line 980 invokes
  that `k_Q` preserves colimits, and lines 1040 and 1050–1053 use `k_Q ⊣ U_Q`. The true adjunction
  is `freePersistenceModuleFunctor Q k ⊣ forgetPersistenceModuleFunctor Q k`
  (`freePersistenceModuleAdjunction`), whereas `isEmpty_forget_adj_free_persistenceModule`
  proves that no adjunction `forgetPersistenceModuleFunctor Q k ⊣ freePersistenceModuleFunctor Q k`
  exists for any nonempty category `Q` and any ring `k`.
-/

public section

universe v u

namespace Papers.arxiv_2312_00235

open CategoryTheory Limits PaperLib.CategoryTheory

section FreeForgetAdjunction

variable (Q : Type u) [Category.{v} Q] (k : Type u) [Ring k]

/-- The pointwise forgetful functor `U_Q : (Q ⥤ ModuleCat.{u} k) ⥤ (Q ⥤ Type u)` obtained by
postcomposing persistence modules with `forget (ModuleCat.{u} k)`. -/
@[expose] noncomputable def forgetPersistenceModuleFunctor :
    (Q ⥤ ModuleCat.{u} k) ⥤ (Q ⥤ Type u) :=
  (Functor.whiskeringRight Q (ModuleCat.{u} k) (Type u)).obj (forget (ModuleCat.{u} k))

/-- Definitional unfolding of `forgetPersistenceModuleFunctor`. -/
lemma forgetPersistenceModuleFunctor_def :
    forgetPersistenceModuleFunctor Q k =
      (Functor.whiskeringRight Q (ModuleCat.{u} k) (Type u)).obj (forget (ModuleCat.{u} k)) :=
  rfl

/-- Object evaluation of `forgetPersistenceModuleFunctor`. -/
@[simp]
lemma forgetPersistenceModuleFunctor_obj_obj (M : Q ⥤ ModuleCat.{u} k) (q : Q) :
    ((forgetPersistenceModuleFunctor Q k).obj M).obj q = (M.obj q : Type u) :=
  rfl

/-- Morphism evaluation of `(forgetPersistenceModuleFunctor Q k).obj M`. -/
@[simp]
lemma forgetPersistenceModuleFunctor_obj_map (M : Q ⥤ ModuleCat.{u} k) {q q' : Q} (f : q ⟶ q') :
    ((forgetPersistenceModuleFunctor Q k).obj M).map f =
      (forget (ModuleCat.{u} k)).map (M.map f) :=
  rfl

/-- Component evaluation of `(forgetPersistenceModuleFunctor Q k).map η`. -/
@[simp]
lemma forgetPersistenceModuleFunctor_map_app {M N : Q ⥤ ModuleCat.{u} k} (η : M ⟶ N) (q : Q) :
    ((forgetPersistenceModuleFunctor Q k).map η).app q =
      (forget (ModuleCat.{u} k)).map (η.app q) :=
  rfl

/-- The pointwise free `k`-span functor `k_Q : (Q ⥤ Type u) ⥤ (Q ⥤ ModuleCat.{u} k)` obtained by
postcomposing persistent sets with `ModuleCat.free k`. -/
@[expose] noncomputable def freePersistenceModuleFunctor :
    (Q ⥤ Type u) ⥤ (Q ⥤ ModuleCat.{u} k) :=
  (Functor.whiskeringRight Q (Type u) (ModuleCat.{u} k)).obj (ModuleCat.free k)

/-- Definitional unfolding of `freePersistenceModuleFunctor`. -/
lemma freePersistenceModuleFunctor_def :
    freePersistenceModuleFunctor Q k =
      (Functor.whiskeringRight Q (Type u) (ModuleCat.{u} k)).obj (ModuleCat.free k) :=
  rfl

/-- Object evaluation of `freePersistenceModuleFunctor`. -/
@[simp]
lemma freePersistenceModuleFunctor_obj_obj (B : Q ⥤ Type u) (q : Q) :
    ((freePersistenceModuleFunctor Q k).obj B).obj q = (ModuleCat.free k).obj (B.obj q) :=
  rfl

/-- Morphism evaluation of `(freePersistenceModuleFunctor Q k).obj B`. -/
@[simp]
lemma freePersistenceModuleFunctor_obj_map (B : Q ⥤ Type u) {q q' : Q} (f : q ⟶ q') :
    ((freePersistenceModuleFunctor Q k).obj B).map f = (ModuleCat.free k).map (B.map f) :=
  rfl

/-- Component evaluation of `(freePersistenceModuleFunctor Q k).map φ`. -/
@[simp]
lemma freePersistenceModuleFunctor_map_app {B B' : Q ⥤ Type u} (φ : B ⟶ B') (q : Q) :
    ((freePersistenceModuleFunctor Q k).map φ).app q = (ModuleCat.free k).map (φ.app q) :=
  rfl

/-- The adjunction `freePersistenceModuleFunctor Q k ⊣ forgetPersistenceModuleFunctor Q k`
obtained by whiskering `ModuleCat.adj k` on the right with `Q`. -/
@[expose] noncomputable def freePersistenceModuleAdjunction :
    freePersistenceModuleFunctor Q k ⊣ forgetPersistenceModuleFunctor Q k :=
  (ModuleCat.adj k).whiskerRight Q

/-- Definitional unfolding of `freePersistenceModuleAdjunction`. -/
lemma freePersistenceModuleAdjunction_def :
    freePersistenceModuleAdjunction Q k = (ModuleCat.adj k).whiskerRight Q :=
  rfl

/-- `freePersistenceModuleFunctor Q k` is a left adjoint. -/
instance instIsLeftAdjointFreePersistenceModuleFunctor :
    (freePersistenceModuleFunctor Q k).IsLeftAdjoint :=
  (freePersistenceModuleAdjunction Q k).isLeftAdjoint

/-- `forgetPersistenceModuleFunctor Q k` is a right adjoint. -/
instance instIsRightAdjointForgetPersistenceModuleFunctor :
    (forgetPersistenceModuleFunctor Q k).IsRightAdjoint :=
  (freePersistenceModuleAdjunction Q k).isRightAdjoint

end FreeForgetAdjunction

section FreeSigmaIso

/-- Since `freePersistenceModuleFunctor Q k` is a left adjoint, it preserves indexed coproducts of
persistent sets. -/
noncomputable def freePersistenceModuleFunctorSigmaIso {Q : Type u} [Category.{v} Q]
    (k : Type u) [Ring k] {I : Type u} (B : I → (Q ⥤ Type u)) :
    (freePersistenceModuleFunctor Q k).obj (∐ B) ≅
      ∐ fun i ↦ (freePersistenceModuleFunctor Q k).obj (B i) :=
  have : PreservesColimitsOfShape (Discrete I) (freePersistenceModuleFunctor Q k) :=
    (freePersistenceModuleAdjunction Q k).leftAdjoint_preservesColimits.preservesColimitsOfShape
  PreservesCoproduct.iso (freePersistenceModuleFunctor Q k) B

/-- Compatibility of the coproduct inclusion with the inverse of
`freePersistenceModuleFunctorSigmaIso`. -/
@[reassoc (attr := simp)]
lemma ι_comp_freePersistenceModuleFunctorSigmaIso_inv {Q : Type u} [Category.{v} Q]
    (k : Type u) [Ring k] {I : Type u} (B : I → (Q ⥤ Type u)) (i : I) :
    Sigma.ι (fun j ↦ (freePersistenceModuleFunctor Q k).obj (B j)) i ≫
        (freePersistenceModuleFunctorSigmaIso k B).inv =
      (freePersistenceModuleFunctor Q k).map (Sigma.ι B i) := by
  have : PreservesColimitsOfShape (Discrete I) (freePersistenceModuleFunctor Q k) :=
    (freePersistenceModuleAdjunction Q k).leftAdjoint_preservesColimits.preservesColimitsOfShape
  dsimp [freePersistenceModuleFunctorSigmaIso]
  simp

/-- Compatibility of the mapped coproduct inclusion with
`freePersistenceModuleFunctorSigmaIso`. -/
@[reassoc (attr := simp)]
lemma map_ι_comp_freePersistenceModuleFunctorSigmaIso_hom {Q : Type u} [Category.{v} Q]
    (k : Type u) [Ring k] {I : Type u} (B : I → (Q ⥤ Type u)) (i : I) :
    (freePersistenceModuleFunctor Q k).map (Sigma.ι B i) ≫
        (freePersistenceModuleFunctorSigmaIso k B).hom =
      Sigma.ι (fun j ↦ (freePersistenceModuleFunctor Q k).obj (B j)) i := by
  rw [← Iso.eq_comp_inv]
  exact (ι_comp_freePersistenceModuleFunctorSigmaIso_inv k B i).symm

/-- For any nonempty category `Q` and any ring `k`, there is no adjunction in the reversed
direction `forgetPersistenceModuleFunctor Q k ⊣ freePersistenceModuleFunctor Q k`. -/
theorem isEmpty_forget_adj_free_persistenceModule (Q : Type u) [Nonempty Q] [Category.{v} Q]
    (k : Type u) [Ring k] :
    IsEmpty (forgetPersistenceModuleFunctor Q k ⊣ freePersistenceModuleFunctor Q k) := by
  refine ⟨fun adj ↦ ?_⟩
  let q₀ : Q := Classical.arbitrary Q
  let M : Q ⥤ ModuleCat.{u} k := (Functor.const Q).obj (ModuleCat.of k PUnit)
  let B : Q ⥤ Type u := (Functor.const Q).obj PEmpty
  let φ : (forgetPersistenceModuleFunctor Q k).obj M ⟶ B :=
    (adj.homEquiv M B).symm (0 : M ⟶ (freePersistenceModuleFunctor Q k).obj B)
  exact PEmpty.elim (φ.app q₀ (0 : ModuleCat.of k PUnit))

end FreeSigmaIso

section UpperSetModules

variable {Q : Type u} [Preorder Q]

/-- The upper-set indicator persistent set `pt[U] : Q ⥤ Type u`, assigning
`{x : Q // x = q ∧ q ∈ U}` to each `q : Q` with transition maps given by upper-set closure. -/
@[expose] def ptUpperSet (U : Set Q) (hU : IsUpperSet U) : Q ⥤ Type u where
  obj q := {x : Q // x = q ∧ q ∈ U}
  map {_ q'} f := ↾fun x ↦ ⟨q', rfl, hU (leOfHom f) x.2.2⟩
  map_id _ := by
    ext x
    exact x.2.1.symm
  map_comp _ _ := by
    ext x
    rfl

/-- Definitional unfolding of `ptUpperSet` on objects and morphisms. -/
lemma ptUpperSet_def (U : Set Q) (hU : IsUpperSet U) :
    (∀ q : Q, (ptUpperSet U hU).obj q = {x : Q // x = q ∧ q ∈ U}) ∧
      ∀ ⦃q q' : Q⦄ (f : q ⟶ q') (x : (ptUpperSet U hU).obj q),
        (ptUpperSet U hU).map f x = ⟨q', rfl, hU (leOfHom f) x.2.2⟩ :=
  ⟨fun _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- Morphism evaluation of `ptUpperSet`. -/
@[simp]
lemma ptUpperSet_map_apply (U : Set Q) (hU : IsUpperSet U) {q q' : Q} (f : q ⟶ q')
    (x : (ptUpperSet U hU).obj q) :
    (ptUpperSet U hU).map f x = ⟨q', rfl, hU (leOfHom f) x.2.2⟩ :=
  rfl

/-- Canonical element of `(ptUpperSet U hU).obj q` when `q ∈ U`. -/
@[expose] def ptUpperSetMk {U : Set Q} (hU : IsUpperSet U) {q : Q} (hq : q ∈ U) :
    (ptUpperSet U hU).obj q :=
  ⟨q, rfl, hq⟩

/-- Membership witness extracted from an element of `(ptUpperSet U hU).obj q`. -/
lemma ptUpperSetMem {U : Set Q} {hU : IsUpperSet U} {q : Q} (x : (ptUpperSet U hU).obj q) :
    q ∈ U :=
  x.2.2

/-- Each stalk `(ptUpperSet U hU).obj q` is nonempty if and only if `q ∈ U`. -/
@[simp]
lemma nonempty_ptUpperSet_obj_iff (U : Set Q) (hU : IsUpperSet U) (q : Q) :
    Nonempty ((ptUpperSet U hU).obj q) ↔ q ∈ U :=
  ⟨fun ⟨x⟩ ↦ x.2.2, fun hq ↦ ⟨ptUpperSetMk hU hq⟩⟩

/-- Every stalk `(ptUpperSet U hU).obj q` is a subsingleton. -/
instance instSubsingletonPtUpperSetObj (U : Set Q) (hU : IsUpperSet U) (q : Q) :
    Subsingleton ((ptUpperSet U hU).obj q) :=
  ⟨fun x y ↦ Subtype.ext (x.2.1.trans y.2.1.symm)⟩

/-- Outside `U`, the stalk `(ptUpperSet U hU).obj q` is empty. -/
@[simp]
lemma isEmpty_ptUpperSet_obj_of_notMem (U : Set Q) (hU : IsUpperSet U) {q : Q} (hq : q ∉ U) :
    IsEmpty ((ptUpperSet U hU).obj q) :=
  ⟨fun x ↦ hq x.2.2⟩

/-- The upper-set persistence module `k_Q(pt[U]) : Q ⥤ ModuleCat.{u} k` generated by an upper set
`U` in `Q`. -/
@[expose] noncomputable def upperSetModule (k : Type u) [Ring k] (U : Set Q) (hU : IsUpperSet U) :
    Q ⥤ ModuleCat.{u} k :=
  (freePersistenceModuleFunctor Q k).obj (ptUpperSet U hU)

/-- Definitional unfolding of `upperSetModule`. -/
lemma upperSetModule_def (k : Type u) [Ring k] (U : Set Q) (hU : IsUpperSet U) :
    upperSetModule k U hU = (freePersistenceModuleFunctor Q k).obj (ptUpperSet U hU) :=
  rfl

/-- Canonical basis generator of `(upperSetModule k U hU).obj q` when `q ∈ U`. -/
@[expose] noncomputable def upperSetModuleMk (k : Type u) [Ring k] {U : Set Q}
    (hU : IsUpperSet U) {q : Q} (hq : q ∈ U) : (upperSetModule k U hU).obj q :=
  ModuleCat.freeMk (ptUpperSetMk hU hq)

/-- Action of structure maps on `upperSetModuleMk`. -/
lemma upperSetModule_map_mk (k : Type u) [Ring k] {U : Set Q} (hU : IsUpperSet U)
    {q q' : Q} (f : q ⟶ q') (hq : q ∈ U) :
    (upperSetModule k U hU).map f (upperSetModuleMk k hU hq) =
      upperSetModuleMk k hU (hU (leOfHom f) hq) :=
  ModuleCat.free_map_apply _ _

/-- Canonical `k`-linear equivalence `(upperSetModule k U hU).obj q ≃ₗ[k] k` for `q ∈ U`. -/
@[expose] noncomputable def upperSetModuleObjLinearEquiv (k : Type u) [Ring k] {U : Set Q}
    (hU : IsUpperSet U) {q : Q} (hq : q ∈ U) :
    ((upperSetModule k U hU).obj q) ≃ₗ[k] k where
  toFun v := let f : (ptUpperSet U hU).obj q →₀ k := v; f (ptUpperSetMk hU hq)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := r • upperSetModuleMk k hU hq
  left_inv v := by
    let f : (ptUpperSet U hU).obj q →₀ k := v
    change (f (ptUpperSetMk hU hq)) • Finsupp.single (ptUpperSetMk hU hq) (1 : k) = f
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    ext x
    obtain rfl : x = ptUpperSetMk hU hq := Subsingleton.elim _ _
    exact Finsupp.single_eq_same
  right_inv r := by
    change (r • Finsupp.single (ptUpperSetMk hU hq) (1 : k)) (ptUpperSetMk hU hq) = r
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]

/-- Inverse evaluation of `upperSetModuleObjLinearEquiv` sends `r` to `r • upperSetModuleMk`. -/
@[simp]
lemma upperSetModuleObjLinearEquiv_symm_apply (k : Type u) [Ring k] {U : Set Q}
    (hU : IsUpperSet U) {q : Q} (hq : q ∈ U) (r : k) :
    (upperSetModuleObjLinearEquiv k hU hq).symm r = r • upperSetModuleMk k hU hq :=
  rfl

/-- Evaluating `upperSetModuleObjLinearEquiv` on the canonical basis element yields `1`. -/
@[simp]
lemma upperSetModuleObjLinearEquiv_mk (k : Type u) [Ring k] {U : Set Q} (hU : IsUpperSet U)
    {q : Q} (hq : q ∈ U) :
    upperSetModuleObjLinearEquiv k hU hq (upperSetModuleMk k hU hq) = 1 :=
  Finsupp.single_eq_same

/-- Decomposition of any element of `(upperSetModule k U hU).obj q` along `upperSetModuleMk`. -/
lemma upperSetModuleObj_eq_smul_mk (k : Type u) [Ring k] {U : Set Q}
    (hU : IsUpperSet U) {q : Q} (hq : q ∈ U) (v : (upperSetModule k U hU).obj q) :
    v = upperSetModuleObjLinearEquiv k hU hq v • upperSetModuleMk k hU hq :=
  ((upperSetModuleObjLinearEquiv k hU hq).symm_apply_apply v).symm

/-- Outside `U`, the stalk `(upperSetModule k U hU).obj q` is a zero object in `ModuleCat.{u} k`. -/
theorem isZero_upperSetModule_obj_of_notMem (k : Type u) [Ring k] {U : Set Q} {hU : IsUpperSet U}
    {q : Q} (hq : q ∉ U) : IsZero ((upperSetModule k U hU).obj q) := by
  have hempty : IsEmpty ((ptUpperSet U hU).obj q) := isEmpty_ptUpperSet_obj_of_notMem U hU hq
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  exact Subsingleton.elim (α := (ptUpperSet U hU).obj q →₀ k) _ _

private noncomputable def upperSetModuleObjIsoIntervalModuleObj (k : Type u) [Ring k]
    (U : Set Q) (hU : IsUpperSet U) (q : Q) :
    have := hU.ordConnected
    (upperSetModule k U hU).obj q ≅ (PaperLib.CategoryTheory.intervalModule k U).obj q := by
  let _ : U.OrdConnected := hU.ordConnected
  classical
  exact if hq : q ∈ U then
    ((upperSetModuleObjLinearEquiv k hU hq).trans
      (intervalModuleObjLinearEquiv k hq).symm).toModuleIso
  else
    (isZero_upperSetModule_obj_of_notMem k hq).iso (isZero_intervalModule_obj_of_notMem k hq)

/-- Natural isomorphism between `upperSetModule k U hU` and `CategoryTheory.intervalModule k U`. -/
noncomputable def upperSetModuleIsoIntervalModule (k : Type u) [Ring k] (U : Set Q)
    (hU : IsUpperSet U) :
    have := hU.ordConnected
    upperSetModule k U hU ≅ PaperLib.CategoryTheory.intervalModule k U := by
  let _ : U.OrdConnected := hU.ordConnected
  classical
  refine NatIso.ofComponents (upperSetModuleObjIsoIntervalModuleObj k U hU) fun {q q'} f ↦ ?_
  by_cases hq : q ∈ U
  · have hq' : q' ∈ U := hU (leOfHom f) hq
    apply ModuleCat.free_hom_ext
    intro x
    obtain rfl : x = ptUpperSetMk hU hq := Subsingleton.elim _ _
    have hlhs : ((upperSetModule k U hU).map f ≫
        (upperSetModuleObjIsoIntervalModuleObj k U hU q').hom)
          (upperSetModuleMk k hU hq) =
        (intervalModuleObjLinearEquiv k hq').symm 1 := by
      rw [ModuleCat.comp_apply, upperSetModule_map_mk]
      simp only [upperSetModuleObjIsoIntervalModuleObj, hq', ↓reduceDIte,
        LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]
      change ((upperSetModuleObjLinearEquiv k hU hq').trans
          (intervalModuleObjLinearEquiv k hq').symm) (upperSetModuleMk k hU hq') = _
      rw [LinearEquiv.trans_apply, upperSetModuleObjLinearEquiv_mk]
    have hrhs : ((upperSetModuleObjIsoIntervalModuleObj k U hU q).hom ≫
        (intervalModule k U).map f) (upperSetModuleMk k hU hq) =
        (intervalModuleObjLinearEquiv k hq').symm 1 := by
      rw [ModuleCat.comp_apply]
      simp only [upperSetModuleObjIsoIntervalModuleObj, hq, ↓reduceDIte,
        LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]
      change (intervalModule k U).map f
          (((upperSetModuleObjLinearEquiv k hU hq).trans
            (intervalModuleObjLinearEquiv k hq).symm) (upperSetModuleMk k hU hq)) = _
      rw [LinearEquiv.trans_apply, upperSetModuleObjLinearEquiv_mk]
      exact intervalModule_map_symm_apply k f hq hq' 1
    exact hlhs.trans hrhs.symm
  · exact (isZero_upperSetModule_obj_of_notMem k hq).eq_of_src _ _

/-- A persistence module `M : Q ⥤ ModuleCat.{u} k` is upper-set decomposable if it is naturally
isomorphic to a coproduct of upper-set modules `upperSetModule k (U i) (hU i)`. -/
@[expose] def IsUpperSetDecomposable {k : Type u} [Ring k] (M : Q ⥤ ModuleCat.{u} k) : Prop :=
  ∃ (I : Type u) (U : I → Set Q) (hU : ∀ i, IsUpperSet (U i)),
    Nonempty (M ≅ ∐ fun i ↦ upperSetModule k (U i) (hU i))

/-- Definitional unfolding of `IsUpperSetDecomposable`. -/
lemma isUpperSetDecomposable_def {k : Type u} [Ring k] (M : Q ⥤ ModuleCat.{u} k) :
    IsUpperSetDecomposable M =
      ∃ (I : Type u) (U : I → Set Q) (hU : ∀ i, IsUpperSet (U i)),
        Nonempty (M ≅ ∐ fun i ↦ upperSetModule k (U i) (hU i)) :=
  rfl

/-- Logical characterization of `IsUpperSetDecomposable`. -/
lemma isUpperSetDecomposable_iff {k : Type u} [Ring k] (M : Q ⥤ ModuleCat.{u} k) :
    IsUpperSetDecomposable M ↔
      ∃ (I : Type u) (U : I → Set Q) (hU : ∀ i, IsUpperSet (U i)),
        Nonempty (M ≅ ∐ fun i ↦ upperSetModule k (U i) (hU i)) :=
  Iff.rfl

/-- Upper-set decomposability transfers across natural isomorphisms of persistence modules. -/
theorem IsUpperSetDecomposable.of_iso {k : Type u} [Ring k] {M N : Q ⥤ ModuleCat.{u} k}
    (hM : IsUpperSetDecomposable M) (e : M ≅ N) : IsUpperSetDecomposable N := by
  obtain ⟨I, U, hU, ⟨iso⟩⟩ := hM
  exact ⟨I, U, hU, ⟨e.symm.trans iso⟩⟩

/-- Naturally isomorphic persistence modules are simultaneously upper-set decomposable. -/
theorem isUpperSetDecomposable_congr_iso {k : Type u} [Ring k] {M N : Q ⥤ ModuleCat.{u} k}
    (e : M ≅ N) : IsUpperSetDecomposable M ↔ IsUpperSetDecomposable N :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every upper-set module `upperSetModule k U hU` is upper-set decomposable. -/
theorem isUpperSetDecomposable_upperSetModule (k : Type u) [Ring k] (U : Set Q)
    (hU : IsUpperSet U) : IsUpperSetDecomposable (upperSetModule k U hU) :=
  ⟨PUnit.{u + 1}, fun _ ↦ U, fun _ ↦ hU,
    ⟨(coproductUniqueIso fun _ : PUnit.{u + 1} ↦ upperSetModule k U hU).symm⟩⟩

/-- Indexed coproducts of upper-set decomposable persistence modules are upper-set decomposable. -/
theorem isUpperSetDecomposable_sigma {k : Type u} [Ring k] {J : Type u}
    (F : J → (Q ⥤ ModuleCat.{u} k)) (hF : ∀ j, IsUpperSetDecomposable (F j)) :
    IsUpperSetDecomposable (∐ F) := by
  classical
  let I : J → Type u := fun j ↦ (hF j).choose
  let U : ∀ j, I j → Set Q := fun j ↦ (hF j).choose_spec.choose
  let hU : ∀ j i, IsUpperSet (U j i) := fun j ↦ (hF j).choose_spec.choose_spec.choose
  let e : ∀ j, F j ≅ ∐ fun i ↦ upperSetModule k (U j i) (hU j i) :=
    fun j ↦ (hF j).choose_spec.choose_spec.choose_spec.some
  refine ⟨Σ j, I j, fun p ↦ U p.1 p.2, fun p ↦ hU p.1 p.2, ⟨?_⟩⟩
  exact (Sigma.mapIso e).trans
    (sigmaSigmaIso I (fun j i ↦ upperSetModule k (U j i) (hU j i)))

end UpperSetModules

end Papers.arxiv_2312_00235
