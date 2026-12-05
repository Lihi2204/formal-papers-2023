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

public import Papers.arxiv_2312_00235.UpperSetDecomposable
public import Mathlib.Algebra.Category.ModuleCat.Colimits

import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Characterization and Finite Generation of Upper-Set Decomposable Modules

This module formalizes Section 5.3–5.5 (`\label{prop:usd}`, lines 942–998) of Fritz Grimpen and
Anastasios Stefanou, *Cofiltrations of spanning trees in multiparameter persistent homology*
(`arXiv:2312.00235v1`, <https://arxiv.org/abs/2312.00235v1>).

## Main declarations

- **Characterization of upper-set decomposable free $k$-spans**:
  - `Papers.arxiv_2312_00235.upperSetDecomposable_free_tfae` and pairwise equivalences
    (`Papers.arxiv_2312_00235.isUpperSetDecomposable_free_iff_injective_colimit_ι`,
    `Papers.arxiv_2312_00235.isUpperSetDecomposable_free_iff_mono_colimit_ι`,
    `Papers.arxiv_2312_00235.mono_colimit_ι_free_iff_injective_colimit_ι`): equivalence between
    injectivity of `colimit.ι B q`, upper-set decomposability of `k_Q(B)`, and `colimit.ι (k_Q B) q`
    being a monomorphism for all `q : Q`.
  - `Papers.arxiv_2312_00235.injective_colimit_ι_of_cocone_injective`,
    `Papers.arxiv_2312_00235.isUpperSetDecomposable_free_of_cocone_injective`: sufficient
    criterion from an injective cocone into a fixed type.
  - `Papers.arxiv_2312_00235.injective_colimit_ι_iff_injective_map_of_isDirected`,
    `Papers.arxiv_2312_00235.isUpperSetDecomposable_free_iff_injective_map_of_isDirected`,
    `Papers.arxiv_2312_00235.mono_free_map_iff_injective_map`,
    `Papers.arxiv_2312_00235.isUpperSetDecomposable_free_iff_mono_map_of_isDirected`:
    directed preorder specialization connecting colimit injectivity to injective / monomorphic
    structure maps (multifiltrations).
- **Non-finitely-generated upper-set module on `ℤ × ℤ`**:
  - `Papers.arxiv_2312_00235.IsFinitelyGeneratedPersistenceModule`,
    `Papers.arxiv_2312_00235.isFinitelyGeneratedPersistenceModule_upperSetModule_Ici`: finite
    generation for persistence modules and positive verification on principal upper sets.
  - `Papers.arxiv_2312_00235.antidiagUpperSetInt2`,
    `Papers.arxiv_2312_00235.isUpperSet_antidiagUpperSetInt2`,
    `Papers.arxiv_2312_00235.not_isFinitelyGeneratedPersistenceModule_upperSetModule_antidiag`:
    proof that `upperSetModule k antidiagUpperSetInt2 _` is not finitely generated over any
    nontrivial ring `k`.

## Source correspondence

* `arXiv:2312.00235v1` (`stp.tex`, Section 5 `\label{sect:r-spans}`,
  lines 942–998):
  - Proposition 5.3 (`\label{prop:usd}`, lines 942–983):
    `IsUpperSetDecomposable.mono_colimit_ι`,
    `isUpperSetDecomposable_free_of_injective_colimit_ι`,
    `injective_colimit_ι_of_mono_colimit_ι_free`,
    `upperSetDecomposable_free_tfae`,
    `isUpperSetDecomposable_free_iff_injective_colimit_ι`,
    `isUpperSetDecomposable_free_iff_mono_colimit_ι`,
    `mono_colimit_ι_free_iff_injective_colimit_ι`,
    `injective_colimit_ι_of_cocone_injective`,
    `isUpperSetDecomposable_free_of_cocone_injective`.
  - Remark 5.4 (lines 985–991):
    `injective_colimit_ι_iff_injective_map_of_isDirected`,
    `isUpperSetDecomposable_free_iff_injective_map_of_isDirected`,
    `mono_free_map_iff_injective_map`,
    `isUpperSetDecomposable_free_iff_mono_map_of_isDirected`.
  - Example 5.5 (lines 993–997): `IsFinitelyGeneratedPersistenceModule`,
    `antidiagUpperSetInt2`, `isUpperSet_antidiagUpperSetInt2`,
    `not_isFinitelyGeneratedPersistenceModule_upperSetModule_antidiag`.

## Formalization Notes

None.
-/

public section

universe v u

namespace Papers.arxiv_2312_00235

open CategoryTheory Limits

section AntidiagonalUpperSet

/-- The antidiagonal upper set `{(a, b) ∈ ℤ × ℤ | 0 ≤ a + b}` in `ℤ × ℤ`. -/
@[expose] def antidiagUpperSetInt2 : Set (ℤ × ℤ) :=
  {x : ℤ × ℤ | 0 ≤ x.1 + x.2}

/-- Definitional unfolding of `antidiagUpperSetInt2`. -/
lemma antidiagUpperSetInt2_def :
    antidiagUpperSetInt2 = {x : ℤ × ℤ | 0 ≤ x.1 + x.2} :=
  rfl

/-- Membership characterization for `antidiagUpperSetInt2`. -/
@[simp]
lemma mem_antidiagUpperSetInt2_iff {x : ℤ × ℤ} :
    x ∈ antidiagUpperSetInt2 ↔ 0 ≤ x.1 + x.2 :=
  Iff.rfl

/-- `antidiagUpperSetInt2` is an upper set in `ℤ × ℤ` with the product partial order. -/
theorem isUpperSet_antidiagUpperSetInt2 : IsUpperSet antidiagUpperSetInt2 := by
  intro x y hxy hx
  rw [mem_antidiagUpperSetInt2_iff] at hx ⊢
  exact le_trans hx (Int.add_le_add hxy.1 hxy.2)

end AntidiagonalUpperSet

section UpperSetDecomposableCharacterization

open scoped DirectSum

variable {Q : Type u} [Preorder Q]

private noncomputable def ptUpperSetCoordEval {k : Type u} [Ring k] (U : Set Q)
    (hU : IsUpperSet U) :
    upperSetModule k U hU ⟶ (Functor.const Q).obj (ModuleCat.of k k) where
  app q := ModuleCat.freeDesc (↾fun _ : (ptUpperSet U hU).obj q ↦ (1 : ModuleCat.of k k))
  naturality _ _ _ := by
    apply ModuleCat.free_hom_ext
    intro x
    change ModuleCat.freeDesc (↾fun _ : (ptUpperSet U hU).obj _ ↦ (1 : ModuleCat.of k k))
        ((ModuleCat.free k).map ((ptUpperSet U hU).map _) (ModuleCat.freeMk x)) =
      ModuleCat.freeDesc (↾fun _ : (ptUpperSet U hU).obj _ ↦ (1 : ModuleCat.of k k))
        (ModuleCat.freeMk x)
    rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
    rfl

private lemma ptUpperSetCoordEval_apply_mem {k : Type u} [Ring k] (U : Set Q) (hU : IsUpperSet U)
    {q : Q} (hq : q ∈ U) (v : (upperSetModule k U hU).obj q) :
    (ptUpperSetCoordEval (k := k) U hU).app q v = upperSetModuleObjLinearEquiv k hU hq v := by
  have hv := upperSetModuleObj_eq_smul_mk k hU hq v
  conv_lhs => rw [hv]
  rw [map_smul]
  have h1 : (ptUpperSetCoordEval (k := k) U hU).app q (upperSetModuleMk k hU hq) =
      (1 : ModuleCat.of k k) :=
    ModuleCat.freeDesc_apply _ _
  rw [h1]
  change upperSetModuleObjLinearEquiv k hU hq v • (1 : k) = _
  exact (smul_eq_mul _ _).trans (mul_one _)

private lemma ptUpperSetCoordEval_injective {k : Type u} [Ring k] (U : Set Q) (hU : IsUpperSet U)
    (q : Q) : Function.Injective ((ptUpperSetCoordEval (k := k) U hU).app q) := by
  by_cases hq : q ∈ U
  · intro x y hxy
    rw [ptUpperSetCoordEval_apply_mem U hU hq, ptUpperSetCoordEval_apply_mem U hU hq] at hxy
    exact (upperSetModuleObjLinearEquiv k hU hq).injective hxy
  · intro x y _
    have hempty : IsEmpty ((ptUpperSet U hU).obj q) := isEmpty_ptUpperSet_obj_of_notMem U hU hq
    exact Subsingleton.elim (α := (ptUpperSet U hU).obj q →₀ k) x y

private noncomputable def sigmaUpperSetCoordCocone {k : Type u} [Ring k] {I : Type u}
    (U : I → Set Q) (hU : ∀ i, IsUpperSet (U i)) (i₀ : I) :
    Cocone (∐ fun i ↦ upperSetModule k (U i) (hU i)) where
  pt := ModuleCat.of k k
  ι := by
    classical
    exact Limits.Sigma.desc fun i ↦
      if i = i₀ then ptUpperSetCoordEval (U i) (hU i) else 0

private lemma sigmaUpperSetCoordCocone_app_of_eq {k : Type u} [Ring k] {I : Type u}
    (U : I → Set Q) (hU : ∀ i, IsUpperSet (U i)) (i₀ : I) (q : Q) :
    (Sigma.ι (fun i ↦ upperSetModule k (U i) (hU i)) i₀).app q ≫
        (sigmaUpperSetCoordCocone (k := k) U hU i₀).ι.app q =
      (ptUpperSetCoordEval (U i₀) (hU i₀)).app q := by
  classical
  change ((Sigma.ι (fun i ↦ upperSetModule k (U i) (hU i)) i₀ ≫
      Limits.Sigma.desc fun i ↦
        if i = i₀ then ptUpperSetCoordEval (U i) (hU i) else 0)).app q = _
  rw [Limits.Sigma.ι_comp_desc]
  simp

private lemma sigmaUpperSetCoordCocone_app_of_ne {k : Type u} [Ring k] {I : Type u}
    (U : I → Set Q) (hU : ∀ i, IsUpperSet (U i)) {i i₀ : I} (hne : i ≠ i₀) (q : Q) :
    (Sigma.ι (fun i ↦ upperSetModule k (U i) (hU i)) i).app q ≫
        (sigmaUpperSetCoordCocone (k := k) U hU i₀).ι.app q = 0 := by
  classical
  change ((Sigma.ι (fun i ↦ upperSetModule k (U i) (hU i)) i ≫
      Limits.Sigma.desc fun j ↦
        if j = i₀ then ptUpperSetCoordEval (U j) (hU j) else 0)).app q = 0
  rw [Limits.Sigma.ι_comp_desc]
  simp [hne]

/-- Every upper-set decomposable persistence module has monomorphic colimit projections
`colimit.ι M q : M.obj q ⟶ colimit M` for all `q : Q`. -/
theorem IsUpperSetDecomposable.mono_colimit_ι {k : Type u} [Ring k] {M : Q ⥤ ModuleCat.{u} k}
    (hM : IsUpperSetDecomposable M) (q : Q) : Mono (Limits.colimit.ι M q) := by
  obtain ⟨I, U, hU, ⟨iso⟩⟩ := hM
  let S : Q ⥤ ModuleCat.{u} k := ∐ fun i ↦ upperSetModule k (U i) (hU i)
  have hcolim_eq : Limits.colimit.ι M q =
      iso.hom.app q ≫ Limits.colimit.ι S q ≫ (colim.mapIso iso).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact Limits.ι_colimMap iso.hom q
  rw [hcolim_eq]
  have hmonoS : Mono (Limits.colimit.ι S q) := by
    rw [ModuleCat.mono_iff_injective]
    intro v₁ v₂ hv
    have hker : Limits.colimit.ι S q (v₁ - v₂) = 0 := by
      rw [map_sub, hv, sub_self]
    suffices hzero : v₁ - v₂ = 0 from sub_eq_zero.mp hzero
    let v : S.obj q := v₁ - v₂
    change Limits.colimit.ι S q v = 0 at hker
    change v = 0
    classical
    let e : S.obj q ≅
        ModuleCat.of k (⨁ i : I, (upperSetModule k (U i) (hU i)).obj q) :=
      (Limits.sigmaObjIso (fun i ↦ upperSetModule k (U i) (hU i)) q).trans
        (ModuleCat.coprodIsoDirectSum fun i ↦ (upperSetModule k (U i) (hU i)).obj q)
    let w : ⨁ i : I, (upperSetModule k (U i) (hU i)).obj q := e.hom v
    have hw : w = 0 := by
      apply DirectSum.ext_component k
      intro i₀
      have hdesc : (sigmaUpperSetCoordCocone (k := k) U hU i₀).ι.app q v = 0 := by
        have hfac := congrArg (fun m ↦ m v)
          (Limits.colimit.ι_desc (sigmaUpperSetCoordCocone (k := k) U hU i₀) q)
        dsimp at hfac
        rw [← hfac, hker, map_zero]
      have hcomp_eq : (e.inv ≫ (sigmaUpperSetCoordCocone (k := k) U hU i₀).ι.app q).hom =
          ((ptUpperSetCoordEval (U i₀) (hU i₀)).app q).hom.comp
            (DirectSum.component k I (fun i ↦ (upperSetModule k (U i) (hU i)).obj q) i₀) := by
        refine DirectSum.linearMap_ext _ fun i ↦ ?_
        ext x
        have hcomp : ModuleCat.ofHom (DirectSum.lof k I
            (fun i ↦ (upperSetModule k (U i) (hU i)).obj q) i) ≫ e.inv =
            (Sigma.ι (fun i ↦ upperSetModule k (U i) (hU i)) i).app q := by
          change ModuleCat.ofHom (DirectSum.lof k I
              (fun i ↦ (upperSetModule k (U i) (hU i)).obj q) i) ≫
            (ModuleCat.coprodIsoDirectSum fun i ↦ (upperSetModule k (U i) (hU i)).obj q).inv ≫
              (Limits.sigmaObjIso (fun i ↦ upperSetModule k (U i) (hU i)) q).inv = _
          rw [← Category.assoc, ModuleCat.lof_coprodIsoDirectSum_inv,
            Limits.ι_comp_sigmaObjIso_inv]
        have hlhs : ((e.inv ≫ (sigmaUpperSetCoordCocone (k := k) U hU i₀).ι.app q).hom.comp
            (DirectSum.lof k I (fun i ↦ (upperSetModule k (U i) (hU i)).obj q) i)) x =
            ((Sigma.ι (fun i ↦ upperSetModule k (U i) (hU i)) i).app q ≫
              (sigmaUpperSetCoordCocone (k := k) U hU i₀).ι.app q) x := by
          rw [← hcomp]
          rfl
        rw [hlhs]
        by_cases hi : i = i₀
        · subst hi
          rw [sigmaUpperSetCoordCocone_app_of_eq]
          have hrhs :
              (((ptUpperSetCoordEval (U i) (hU i)).app q).hom.comp
                  (DirectSum.component k I
                    (fun j ↦ ((upperSetModule k (U j) (hU j)).obj q : Type u)) i))
                (DirectSum.lof k I
                  (fun j ↦ ((upperSetModule k (U j) (hU j)).obj q : Type u)) i x) =
                ((ptUpperSetCoordEval (U i) (hU i)).app q) x := by
            change ((ptUpperSetCoordEval (U i) (hU i)).app q)
                (DirectSum.component k I
                  (fun j ↦ ((upperSetModule k (U j) (hU j)).obj q : Type u)) i
                  (DirectSum.lof k I
                    (fun j ↦ ((upperSetModule k (U j) (hU j)).obj q : Type u)) i x)) = _
            rw [DirectSum.component.lof_self]
          exact hrhs.symm
        · rw [sigmaUpperSetCoordCocone_app_of_ne _ _ hi]
          have hrhs :
              (((ptUpperSetCoordEval (U i₀) (hU i₀)).app q).hom.comp
                  (DirectSum.component k I
                    (fun j ↦ ((upperSetModule k (U j) (hU j)).obj q : Type u)) i₀))
                (DirectSum.lof k I
                  (fun j ↦ ((upperSetModule k (U j) (hU j)).obj q : Type u)) i x) = 0 := by
            change ((ptUpperSetCoordEval (U i₀) (hU i₀)).app q)
                (DirectSum.component k I
                  (fun j ↦ ((upperSetModule k (U j) (hU j)).obj q : Type u)) i₀
                  (DirectSum.lof k I
                    (fun j ↦ ((upperSetModule k (U j) (hU j)).obj q : Type u)) i x)) = 0
            rw [DirectSum.component.of]
            simp [hi]
          exact (by simp :
            (0 : (upperSetModule k (U i) (hU i)).obj q ⟶ ModuleCat.of k k) x = 0).trans hrhs.symm
      have hw0 : (ptUpperSetCoordEval (U i₀) (hU i₀)).app q
          (DirectSum.component k I (fun i ↦ (upperSetModule k (U i) (hU i)).obj q) i₀ w) = 0 := by
        have hlin := congrArg
          (fun f : (⨁ i : I, (upperSetModule k (U i) (hU i)).obj q) →ₗ[k] k ↦ f w) hcomp_eq
        have hevw : e.inv w = v := by
          change (e.hom ≫ e.inv) v = v
          simp
        change (sigmaUpperSetCoordCocone (k := k) U hU i₀).ι.app q (e.inv w) = _ at hlin
        rw [hevw, hdesc] at hlin
        exact hlin.symm
      exact ptUpperSetCoordEval_injective (U i₀) (hU i₀) q (by simpa using hw0)
    have hv0 : v = e.inv w := by
      change v = (e.hom ≫ e.inv) v
      simp
    rw [hv0, hw, map_zero]
  exact mono_comp _ _

/-- If every colimit projection `colimit.ι B q : B.obj q ⟶ colimit B` of a persistent set `B` is
injective, then `(freePersistenceModuleFunctor Q k).obj B` is upper-set decomposable. -/
theorem isUpperSetDecomposable_free_of_injective_colimit_ι {k : Type u} [Ring k] {B : Q ⥤ Type u}
    (hinj : ∀ q : Q, Function.Injective (Limits.colimit.ι B q)) :
    IsUpperSetDecomposable ((freePersistenceModuleFunctor Q k).obj B) := by
  let U : Limits.colimit B → Set Q := fun x ↦ {q : Q | x ∈ Set.range (Limits.colimit.ι B q)}
  have hU : ∀ x : Limits.colimit B, IsUpperSet (U x) := by
    intro x q q' hqq' ⟨b, hb⟩
    exact ⟨B.map (homOfLE hqq') b, by rw [Limits.colimit.w_apply, hb]⟩
  let ι : ∀ x : Limits.colimit B, ptUpperSet (U x) (hU x) ⟶ B := fun x ↦
    { app := fun q ↦ ↾fun p ↦ Classical.choose (ptUpperSetMem p)
      naturality := fun {q q'} f ↦ by
        ext p
        change Classical.choose (ptUpperSetMem ((ptUpperSet (U x) (hU x)).map f p)) =
          B.map f (Classical.choose (ptUpperSetMem p))
        apply hinj q'
        rw [Limits.colimit.w_apply, Classical.choose_spec (ptUpperSetMem p),
          Classical.choose_spec (ptUpperSetMem ((ptUpperSet (U x) (hU x)).map f p))] }
  have hι_congr : ∀ {q : Q} {x₁ x₂ : Limits.colimit B} (hx₁ : q ∈ U x₁) (hx₂ : q ∈ U x₂),
      x₁ = x₂ →
      (Sigma.ι (fun x ↦ ptUpperSet (U x) (hU x)) x₁).app q (ptUpperSetMk (hU x₁) hx₁) =
        (Sigma.ι (fun x ↦ ptUpperSet (U x) (hU x)) x₂).app q (ptUpperSetMk (hU x₂) hx₂) := by
    rintro q x₁ x₂ hx₁ hx₂ rfl
    rfl
  let hom : (∐ fun x : Limits.colimit B ↦ ptUpperSet (U x) (hU x)) ⟶ B := Limits.Sigma.desc ι
  let inv : B ⟶ ∐ fun x : Limits.colimit B ↦ ptUpperSet (U x) (hU x) :=
    { app := fun q ↦ ↾fun b ↦
        (Sigma.ι (fun x ↦ ptUpperSet (U x) (hU x)) (Limits.colimit.ι B q b)).app q
          (ptUpperSetMk (hU (Limits.colimit.ι B q b)) ⟨b, rfl⟩)
      naturality := fun {q q'} f ↦ by
        ext b
        have hnat := congrArg
          (fun m ↦ m (ptUpperSetMk (hU (Limits.colimit.ι B q b)) ⟨b, rfl⟩))
          ((Sigma.ι (fun x ↦ ptUpperSet (U x) (hU x))
            (Limits.colimit.ι B q b)).naturality f)
        change (Sigma.ι (fun x ↦ ptUpperSet (U x) (hU x))
            (Limits.colimit.ι B q' (B.map f b))).app q'
              (ptUpperSetMk (hU _) ⟨B.map f b, rfl⟩) =
          ((Sigma.ι (fun x ↦ ptUpperSet (U x) (hU x))
              (Limits.colimit.ι B q b)).app q ≫
            (∐ fun x ↦ ptUpperSet (U x) (hU x)).map f)
              (ptUpperSetMk (hU _) ⟨b, rfl⟩)
        rw [← hnat]
        change (Sigma.ι (fun x ↦ ptUpperSet (U x) (hU x))
            (Limits.colimit.ι B q' (B.map f b))).app q'
              (ptUpperSetMk (hU _) ⟨B.map f b, rfl⟩) =
          (Sigma.ι (fun x ↦ ptUpperSet (U x) (hU x)) (Limits.colimit.ι B q b)).app q'
            (ptUpperSetMk (hU _) (hU (Limits.colimit.ι B q b) (leOfHom f) ⟨b, rfl⟩))
        exact hι_congr ⟨B.map f b, rfl⟩ (hU (Limits.colimit.ι B q b) (leOfHom f) ⟨b, rfl⟩)
          (Limits.colimit.w_apply B f b) }
  have hB : B ≅ ∐ fun x : Limits.colimit B ↦ ptUpperSet (U x) (hU x) :=
    { hom := inv
      inv := hom
      hom_inv_id := by
        ext q b
        have hfac : (Sigma.ι (fun x ↦ ptUpperSet (U x) (hU x))
            (Limits.colimit.ι B q b)).app q ≫ (Limits.Sigma.desc ι).app q =
            (ι (Limits.colimit.ι B q b)).app q := by
          change ((Sigma.ι (fun x ↦ ptUpperSet (U x) (hU x))
            (Limits.colimit.ι B q b) ≫ Limits.Sigma.desc ι)).app q = _
          rw [Limits.Sigma.ι_comp_desc]
        have hfac' := congrArg
          (fun m ↦ m (ptUpperSetMk (hU (Limits.colimit.ι B q b)) ⟨b, rfl⟩)) hfac
        change ((Limits.Sigma.desc ι).app q)
            ((Sigma.ι (fun x ↦ ptUpperSet (U x) (hU x)) (Limits.colimit.ι B q b)).app q
              (ptUpperSetMk (hU _) ⟨b, rfl⟩)) = b
        change ((Sigma.ι (fun x ↦ ptUpperSet (U x) (hU x)) (Limits.colimit.ι B q b)).app q ≫
            (Limits.Sigma.desc ι).app q) (ptUpperSetMk (hU _) ⟨b, rfl⟩) = b
        rw [hfac']
        apply hinj q
        exact Classical.choose_spec (ptUpperSetMem
          (ptUpperSetMk (hU (Limits.colimit.ι B q b)) ⟨b, rfl⟩))
      inv_hom_id := by
        apply Limits.Sigma.hom_ext
        intro x
        rw [← Category.assoc, Limits.Sigma.ι_comp_desc, Category.comp_id]
        ext q p
        have hx : Limits.colimit.ι B q ((ι x).app q p) = x :=
          Classical.choose_spec (ptUpperSetMem p)
        change (Sigma.ι (fun y ↦ ptUpperSet (U y) (hU y))
            (Limits.colimit.ι B q ((ι x).app q p))).app q
              (ptUpperSetMk (hU _) ⟨(ι x).app q p, rfl⟩) =
          (Sigma.ι (fun y ↦ ptUpperSet (U y) (hU y)) x).app q p
        rw [hι_congr ⟨(ι x).app q p, rfl⟩ (ptUpperSetMem p) hx]
        exact congrArg _ (Subsingleton.elim _ _) }
  refine ⟨Limits.colimit B, U, hU, ⟨?_⟩⟩
  exact ((freePersistenceModuleFunctor Q k).mapIso hB).trans
    (freePersistenceModuleFunctorSigmaIso k fun x ↦ ptUpperSet (U x) (hU x))

/-- Over a nontrivial ring `k`, if every colimit projection of `k_Q(B)` is a monomorphism, then
every colimit projection of `B` is injective. -/
theorem injective_colimit_ι_of_mono_colimit_ι_free {k : Type u} [Ring k] [Nontrivial k]
    {B : Q ⥤ Type u}
    (hmono : ∀ q : Q, Mono (Limits.colimit.ι ((freePersistenceModuleFunctor Q k).obj B) q)) :
    ∀ q : Q, Function.Injective (Limits.colimit.ι B q) := by
  have hadj : (ModuleCat.free k).IsLeftAdjoint := (ModuleCat.adj k).isLeftAdjoint
  intro q b₁ b₂ hb
  have hfree_map :
      (ModuleCat.free k).map (Limits.colimit.ι B q) (ModuleCat.freeMk b₁) =
        (ModuleCat.free k).map (Limits.colimit.ι B q) (ModuleCat.freeMk b₂) := by
    rw [ModuleCat.free_map_apply, ModuleCat.free_map_apply, hb]
  have hiso := congrArg (CategoryTheory.preservesColimitIso (ModuleCat.free k) B).hom hfree_map
  have hι := CategoryTheory.ι_preservesColimitIso_hom (ModuleCat.free k) B q
  have hcolim_eq :
      Limits.colimit.ι ((freePersistenceModuleFunctor Q k).obj B) q (ModuleCat.freeMk b₁) =
        Limits.colimit.ι ((freePersistenceModuleFunctor Q k).obj B) q (ModuleCat.freeMk b₂) := by
    change (Limits.colimit.ι (B ⋙ ModuleCat.free k) q) (ModuleCat.freeMk b₁) =
      (Limits.colimit.ι (B ⋙ ModuleCat.free k) q) (ModuleCat.freeMk b₂)
    rw [← hι]
    exact hiso
  have hinj := (ModuleCat.mono_iff_injective _).mp (hmono q)
  have hmk : ModuleCat.freeMk (R := k) b₁ = ModuleCat.freeMk (R := k) b₂ := hinj hcolim_eq
  exact (Finsupp.single_left_inj (one_ne_zero (α := k))).mp hmk

/-- Equivalence between injectivity of colimit projections on `B`, upper-set decomposability of
`(freePersistenceModuleFunctor Q k).obj B`, and monomorphicity of colimit projections on
`(freePersistenceModuleFunctor Q k).obj B` over any nontrivial ring `k`. -/
theorem upperSetDecomposable_free_tfae (k : Type u) [Ring k] [Nontrivial k] (B : Q ⥤ Type u) :
    List.TFAE
      [ ∀ q : Q, Function.Injective (Limits.colimit.ι B q),
        IsUpperSetDecomposable ((freePersistenceModuleFunctor Q k).obj B),
        ∀ q : Q, Mono (Limits.colimit.ι ((freePersistenceModuleFunctor Q k).obj B) q) ] := by
  tfae_have 1 → 2 := isUpperSetDecomposable_free_of_injective_colimit_ι
  tfae_have 2 → 3 := fun h q ↦ h.mono_colimit_ι q
  tfae_have 3 → 1 := injective_colimit_ι_of_mono_colimit_ι_free
  tfae_finish

/-- Over a nontrivial ring `k`, `(freePersistenceModuleFunctor Q k).obj B` is upper-set
decomposable if and only if every colimit projection `colimit.ι B q` is injective. -/
theorem isUpperSetDecomposable_free_iff_injective_colimit_ι (k : Type u) [Ring k] [Nontrivial k]
    (B : Q ⥤ Type u) :
    IsUpperSetDecomposable ((freePersistenceModuleFunctor Q k).obj B) ↔
      ∀ q : Q, Function.Injective (Limits.colimit.ι B q) :=
  (upperSetDecomposable_free_tfae k B).out 2 1

/-- Over a nontrivial ring `k`, `(freePersistenceModuleFunctor Q k).obj B` is upper-set
decomposable if and only if every colimit projection of `(freePersistenceModuleFunctor Q k).obj B`
is a monomorphism. -/
theorem isUpperSetDecomposable_free_iff_mono_colimit_ι (k : Type u) [Ring k] [Nontrivial k]
    (B : Q ⥤ Type u) :
    IsUpperSetDecomposable ((freePersistenceModuleFunctor Q k).obj B) ↔
      ∀ q : Q, Mono (Limits.colimit.ι ((freePersistenceModuleFunctor Q k).obj B) q) :=
  (upperSetDecomposable_free_tfae k B).out 2 3

/-- Over a nontrivial ring `k`, every colimit projection of
`(freePersistenceModuleFunctor Q k).obj B` is a monomorphism if and only if every colimit
projection `colimit.ι B q` is injective. -/
theorem mono_colimit_ι_free_iff_injective_colimit_ι (k : Type u) [Ring k] [Nontrivial k]
    (B : Q ⥤ Type u) :
    (∀ q : Q, Mono (Limits.colimit.ι ((freePersistenceModuleFunctor Q k).obj B) q)) ↔
      ∀ q : Q, Function.Injective (Limits.colimit.ι B q) :=
  (upperSetDecomposable_free_tfae k B).out 3 1

/-- If a persistent set `B : Q ⥤ Type u` admits a cocone of injective maps into a type `X`, then
every colimit projection `colimit.ι B q` is injective. -/
theorem injective_colimit_ι_of_cocone_injective {B : Q ⥤ Type u} (X : Type u)
    (g : ∀ q : Q, B.obj q → X)
    (hnat : ∀ {q q' : Q} (f : q ⟶ q') (b : B.obj q), g q' (B.map f b) = g q b)
    (hinj : ∀ q : Q, Function.Injective (g q)) :
    ∀ q : Q, Function.Injective (Limits.colimit.ι B q) := by
  let c : Cocone B :=
    { pt := X
      ι :=
        { app := fun q ↦ ↾(g q)
          naturality := fun {q q'} f ↦ by
            ext b
            exact hnat f b } }
  intro q b₁ b₂ hb
  apply hinj q
  have hfac₁ := congrArg (fun m ↦ m b₁) (Limits.colimit.ι_desc c q)
  have hfac₂ := congrArg (fun m ↦ m b₂) (Limits.colimit.ι_desc c q)
  dsimp [c] at hfac₁ hfac₂
  rw [← hfac₁, ← hfac₂, hb]

/-- If a persistent set `B : Q ⥤ Type u` admits a cocone of injective maps into a type `X`, then
`(freePersistenceModuleFunctor Q k).obj B` is upper-set decomposable over any ring `k`. -/
theorem isUpperSetDecomposable_free_of_cocone_injective (k : Type u) [Ring k] {B : Q ⥤ Type u}
    (X : Type u) (g : ∀ q : Q, B.obj q → X)
    (hnat : ∀ {q q' : Q} (f : q ⟶ q') (b : B.obj q), g q' (B.map f b) = g q b)
    (hinj : ∀ q : Q, Function.Injective (g q)) :
    IsUpperSetDecomposable ((freePersistenceModuleFunctor Q k).obj B) :=
  isUpperSetDecomposable_free_of_injective_colimit_ι
    (injective_colimit_ι_of_cocone_injective X g hnat hinj)

/-- Over a nonempty upward-directed preorder `Q` (such as a nonempty lattice), every colimit
projection of `B : Q ⥤ Type u` is injective if and only if all transition maps of `B` are
injective. -/
theorem injective_colimit_ι_iff_injective_map_of_isDirected [Nonempty Q] [IsDirected Q (· ≤ ·)]
    (B : Q ⥤ Type u) :
    (∀ q : Q, Function.Injective (Limits.colimit.ι B q)) ↔
      ∀ {q q' : Q} (h : q ≤ q'), Function.Injective (B.map (homOfLE h)) := by
  constructor
  · intro hinj q q' h b₁ b₂ hb
    apply hinj q
    rw [← Limits.colimit.w_apply B (homOfLE h) b₁, ← Limits.colimit.w_apply B (homOfLE h) b₂, hb]
  · intro hmap q b₁ b₂ hb
    obtain ⟨q', h₁, h₂, heq⟩ :=
      (Limits.Types.FilteredColimit.colimit_eq_iff (F := B)).mp hb
    have h₁le : q ≤ q' := leOfHom h₁
    have hh : h₁ = h₂ := Subsingleton.elim _ _
    subst hh
    exact hmap h₁le heq

/-- Over a nonempty upward-directed preorder `Q` and a nontrivial ring `k`, the free persistence
module `(freePersistenceModuleFunctor Q k).obj B` is upper-set decomposable if and only if all
transition maps of `B` are injective. -/
theorem isUpperSetDecomposable_free_iff_injective_map_of_isDirected [Nonempty Q]
    [IsDirected Q (· ≤ ·)] (k : Type u) [Ring k] [Nontrivial k] (B : Q ⥤ Type u) :
    IsUpperSetDecomposable ((freePersistenceModuleFunctor Q k).obj B) ↔
      ∀ {q q' : Q} (h : q ≤ q'), Function.Injective (B.map (homOfLE h)) :=
  (isUpperSetDecomposable_free_iff_injective_colimit_ι k B).trans
    (injective_colimit_ι_iff_injective_map_of_isDirected B)

/-- Over a nontrivial ring `k`, a transition map of `(freePersistenceModuleFunctor Q k).obj B`
is a monomorphism if and only if the corresponding transition map of `B` is injective. -/
theorem mono_free_map_iff_injective_map (k : Type u) [Ring k] [Nontrivial k] (B : Q ⥤ Type u)
    {q q' : Q} (f : q ⟶ q') :
    Mono (((freePersistenceModuleFunctor Q k).obj B).map f) ↔ Function.Injective (B.map f) := by
  change Mono ((ModuleCat.free k).map (B.map f)) ↔ Function.Injective (B.map f)
  rw [ModuleCat.mono_iff_injective]
  constructor
  · intro hinj b₁ b₂ hb
    have hmk : ModuleCat.freeMk (R := k) b₁ = ModuleCat.freeMk (R := k) b₂ := by
      apply hinj
      rw [ModuleCat.free_map_apply, ModuleCat.free_map_apply, hb]
    exact (Finsupp.single_left_inj (one_ne_zero (α := k))).mp hmk
  · intro hinj x y hxy
    have hmap : ((ModuleCat.free k).map (B.map f)).hom =
        Finsupp.lmapDomain k k (B.map f) := by
      apply Finsupp.lhom_ext'
      intro b
      apply LinearMap.ext_ring
      change (ModuleCat.free k).map (B.map f) (ModuleCat.freeMk b) =
        Finsupp.lmapDomain k k (B.map f) (Finsupp.single b 1)
      rw [ModuleCat.free_map_apply]
      change ModuleCat.freeMk (B.map f b) = Finsupp.mapDomain (B.map f) (Finsupp.single b (1 : k))
      rw [Finsupp.mapDomain_single]
      rfl
    have hx : ((ModuleCat.free k).map (B.map f)) x = Finsupp.mapDomain (B.map f) x :=
      congrFun (congrArg DFunLike.coe hmap) x
    have hy : ((ModuleCat.free k).map (B.map f)) y = Finsupp.mapDomain (B.map f) y :=
      congrFun (congrArg DFunLike.coe hmap) y
    have hxy' : Finsupp.mapDomain (B.map f) x = Finsupp.mapDomain (B.map f) y := by
      rw [← hx, ← hy]
      exact hxy
    exact Finsupp.mapDomain_injective hinj hxy'

/-- Remark 5.4: Over a nonempty upward-directed preorder `Q` and a nontrivial ring `k`,
`(freePersistenceModuleFunctor Q k).obj B` is upper-set decomposable if and only if all of its
transition maps are monomorphisms (i.e. it is a multifiltration). -/
theorem isUpperSetDecomposable_free_iff_mono_map_of_isDirected [Nonempty Q]
    [IsDirected Q (· ≤ ·)] (k : Type u) [Ring k] [Nontrivial k] (B : Q ⥤ Type u) :
    IsUpperSetDecomposable ((freePersistenceModuleFunctor Q k).obj B) ↔
      ∀ {q q' : Q} (h : q ≤ q'),
        Mono (((freePersistenceModuleFunctor Q k).obj B).map (homOfLE h)) := by
  rw [isUpperSetDecomposable_free_iff_injective_map_of_isDirected k B]
  exact forall₂_congr fun q q' ↦ forall_congr' fun h ↦
    (mono_free_map_iff_injective_map k B (homOfLE h)).symm

end UpperSetDecomposableCharacterization

section FinitelyGenerated

/-- A persistence module `M : Q ⥤ ModuleCat.{u} k` is finitely generated if there exist finitely
many degrees `p : Fin n → Q` and elements `v i : M.obj (p i)` whose images under the structure
maps span `M.obj q` at every `q : Q`. -/
@[expose] def IsFinitelyGeneratedPersistenceModule {Q : Type u} [Preorder Q] {k : Type u} [Ring k]
    (M : Q ⥤ ModuleCat.{u} k) : Prop :=
  ∃ (n : ℕ) (p : Fin n → Q) (v : ∀ i, (M.obj (p i) : Type u)),
    ∀ (q : Q) (m : (M.obj q : Type u)),
      m ∈ Submodule.span k
        {x : (M.obj q : Type u) | ∃ (i : Fin n) (h : p i ≤ q), x = M.map (homOfLE h) (v i)}

/-- Definitional unfolding of `IsFinitelyGeneratedPersistenceModule`. -/
lemma isFinitelyGeneratedPersistenceModule_def {Q : Type u} [Preorder Q] {k : Type u} [Ring k]
    (M : Q ⥤ ModuleCat.{u} k) :
    IsFinitelyGeneratedPersistenceModule M =
      ∃ (n : ℕ) (p : Fin n → Q) (v : ∀ i, (M.obj (p i) : Type u)),
        ∀ (q : Q) (m : (M.obj q : Type u)),
          m ∈ Submodule.span k
            {x : (M.obj q : Type u) |
              ∃ (i : Fin n) (h : p i ≤ q), x = M.map (homOfLE h) (v i)} :=
  rfl

/-- Every principal upper-set module `upperSetModule k (Set.Ici p₀) (IsUpperSet.Ici p₀)` is
finitely generated by one generator at `p₀`. -/
theorem isFinitelyGeneratedPersistenceModule_upperSetModule_Ici {Q : Type u} [Preorder Q]
    (k : Type u) [Ring k] (p₀ : Q) :
    IsFinitelyGeneratedPersistenceModule
      (upperSetModule k (Set.Ici p₀) (IsUpperSet.Ici p₀)) := by
  refine ⟨1, fun _ ↦ p₀,
    fun _ ↦ upperSetModuleMk k (IsUpperSet.Ici p₀) (le_rfl : p₀ ∈ Set.Ici p₀),
    fun q m ↦ ?_⟩
  by_cases hq : p₀ ≤ q
  · have hmem : q ∈ Set.Ici p₀ := hq
    rw [upperSetModuleObj_eq_smul_mk k (IsUpperSet.Ici p₀) hmem m]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨0, hq, (upperSetModule_map_mk k (IsUpperSet.Ici p₀) (homOfLE hq) le_rfl).symm⟩
  · have hempty : IsEmpty ((ptUpperSet (Set.Ici p₀) (IsUpperSet.Ici p₀)).obj q) :=
      isEmpty_ptUpperSet_obj_of_notMem (Set.Ici p₀) (IsUpperSet.Ici p₀) hq
    have hm : m = 0 := Subsingleton.elim
      (α := (ptUpperSet (Set.Ici p₀) (IsUpperSet.Ici p₀)).obj q →₀ k) m 0
    rw [hm]
    exact Submodule.zero_mem _

section ExampleAntidiag

/-- Over any nontrivial ring `k`, the antidiagonal upper-set module
`upperSetModule k antidiagUpperSetInt2 isUpperSet_antidiagUpperSetInt2` on `ℤ × ℤ` is not
finitely generated. -/
theorem not_isFinitelyGeneratedPersistenceModule_upperSetModule_antidiag (k : Type) [Ring k]
    [Nontrivial k] :
    ¬ @IsFinitelyGeneratedPersistenceModule (ℤ × ℤ) inferInstance k _
        (@upperSetModule (ℤ × ℤ) inferInstance k _ antidiagUpperSetInt2
          isUpperSet_antidiagUpperSetInt2) := by
  rintro ⟨n, p, v, hspan⟩
  let _ : Category (ℤ × ℤ) := Preorder.smallCategory (ℤ × ℤ)
  let a : ℤ := -(∑ i : Fin n, ((p i).1.natAbs : ℤ)) - 1
  let q : ℤ × ℤ := (a, -a)
  have hq : q ∈ antidiagUpperSetInt2 := by
    rw [mem_antidiagUpperSetInt2_iff]
    simp [q]
  have hnot_le : ∀ i : Fin n, ¬ (p i ≤ q) := by
    intro i hle
    have h1 : (p i).1 ≤ a := hle.1
    have h2 : -((p i).1.natAbs : ℤ) ≤ (p i).1 := by omega
    have h3 : ((p i).1.natAbs : ℤ) ≤ ∑ j : Fin n, ((p j).1.natAbs : ℤ) :=
      Finset.single_le_sum (fun j _ ↦ Int.natCast_nonneg _) (Finset.mem_univ i)
    omega
  let gen : (@upperSetModule (ℤ × ℤ) inferInstance k _ antidiagUpperSetInt2
      isUpperSet_antidiagUpperSetInt2).obj q :=
    @upperSetModuleMk (ℤ × ℤ) inferInstance k _ antidiagUpperSetInt2
      isUpperSet_antidiagUpperSetInt2 q hq
  have hmem := hspan q gen
  have hempty_set :
      {x : ((@upperSetModule (ℤ × ℤ) inferInstance k _ antidiagUpperSetInt2
          isUpperSet_antidiagUpperSetInt2).obj q : Type) |
        ∃ (i : Fin n) (h : p i ≤ q),
          x = (@upperSetModule (ℤ × ℤ) inferInstance k _ antidiagUpperSetInt2
            isUpperSet_antidiagUpperSetInt2).map (homOfLE h) (v i)} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro i hle
    exact (hnot_le i hle).elim
  rw [hempty_set, Submodule.span_empty, Submodule.mem_bot] at hmem
  have h10 : (1 : k) = 0 := by
    have heval := congrArg
      (fun f : (@ptUpperSet (ℤ × ℤ) inferInstance antidiagUpperSetInt2
          isUpperSet_antidiagUpperSetInt2).obj q →₀ k ↦
        f (@ptUpperSetMk (ℤ × ℤ) inferInstance antidiagUpperSetInt2
          isUpperSet_antidiagUpperSetInt2 q hq)) hmem
    change (Finsupp.single (@ptUpperSetMk (ℤ × ℤ) inferInstance antidiagUpperSetInt2
        isUpperSet_antidiagUpperSetInt2 q hq) (1 : k))
        (@ptUpperSetMk (ℤ × ℤ) inferInstance antidiagUpperSetInt2
          isUpperSet_antidiagUpperSetInt2 q hq) =
      (0 : (@ptUpperSet (ℤ × ℤ) inferInstance antidiagUpperSetInt2
          isUpperSet_antidiagUpperSetInt2).obj q →₀ k)
        (@ptUpperSetMk (ℤ × ℤ) inferInstance antidiagUpperSetInt2
          isUpperSet_antidiagUpperSetInt2 q hq) at heval
    rw [Finsupp.single_eq_same, Finsupp.zero_apply] at heval
    exact heval
  exact one_ne_zero h10

end ExampleAntidiag

end FinitelyGenerated

end Papers.arxiv_2312_00235
