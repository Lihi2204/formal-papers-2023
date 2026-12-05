module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eero Hyry, Markus Klemetti, "Finite
   presentation of finitely determined modules", arXiv:2301.08538 (v1),
   https://arxiv.org/abs/2301.08538v1, DOI: https://doi.org/10.1080/00927872.2023.2234034.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Preliminaries on $R\mathcal{C}$-Modules, Determinacy, and $S$-Presentation

This file formalizes the foundational definitions and preliminary results from the Introduction and
Section 1 ("Preliminaries") of Hyry and Klemetti, *Finite presentation of finitely determined
modules* (`arXiv:2301.08538`), together with pointwise finite presentation from Section 4.

Given a commutative ring $R$ and a small category $\mathcal{C}$, an $R\mathcal{C}$-module is
modeled directly as a functor `C ⥤ ModuleCat.{max v u} R`.

## Main declarations

* `Papers.arxiv_2301_08538.RCMod`: Abbreviation for `C ⥤ ModuleCat.{max v u} R`.
* `Papers.arxiv_2301_08538.freeMorMod`: The free representable $R\mathcal{C}$-module
  $R[\mathrm{Mor}_{\mathcal{C}}(c, -)]$, equipped with its Yoneda linear equivalence
  `freeMorModHomEquiv` and poset specialization lemmas.
* `Papers.arxiv_2301_08538.IsFinitelyGeneratedMod`,
  `Papers.arxiv_2301_08538.IsFinitelyPresentedMod`,
  `Papers.arxiv_2301_08538.IsPointwiseFinitelyPresented`: Finite generation, finite presentation,
  and pointwise finite presentation of $R\mathcal{C}$-modules, finite biproduct / cokernel
  characterizations, and the poset implication from finite presentation to pointwise finite
  presentation.
* `Papers.arxiv_2301_08538.resMod`, `Papers.arxiv_2301_08538.indMod`,
  `Papers.arxiv_2301_08538.indResAdjunction`, `Papers.arxiv_2301_08538.canonicalMu`:
  Restriction, left Kan induction, their adjunction, the counit morphism
  $\mu_M \colon \mathrm{ind}_{\varphi}\mathrm{res}_{\varphi} M \to M$, pointwise slice colimit
  isomorphisms, subposet specializations (`subposetIncl`, `resSubposet`, `indSubposet`,
  `canonicalMuSubposet`, `indSubposetObjIsoColimit`), and encodings (`IsEncodedBy`).
* `Papers.arxiv_2301_08538.upset`, `Papers.arxiv_2301_08538.downset`,
  `Papers.arxiv_2301_08538.modSupp`, `Papers.arxiv_2301_08538.IsSDetermined`: Generated upsets,
  cogenerated downsets, module support, and $S$-determined poset modules (`IsSDetermined.mono`).
* `Papers.arxiv_2301_08538.tensorMorMod`, `Papers.arxiv_2301_08538.rhoMod`,
  `Papers.arxiv_2301_08538.IsSGenerated`, `Papers.arxiv_2301_08538.IsSPresented`:
  Pointwise tensor modules $M(s)[\mathrm{Mor}_{\mathcal{C}}(s, -)]$, the natural morphism $\rho_M$,
  $S$-generated and $S$-presented modules, `isSGenerated_iff_epi_counit`, and Djament's counit
  isomorphism characterization `isSPresented_iff_isIso_counit`.

## Source correspondence

* Introduction (lines 117–129): `IsEncodedBy`, `upset`, `downset`, `modSupp`, `IsSDetermined`.
* Section 1, lines 150–165: `RCMod`, `freeMorMod`, `IsFinitelyGeneratedMod`,
  `IsFinitelyPresentedMod`.
* Section 1, lines 167–181: `resMod`, `indMod`, `indResAdjunction`, `canonicalMu`,
  `indModObjIsoColimit`, `subposetIncl`, `resSubposet`, `indSubposet`, `canonicalMuSubposet`,
  `indSubposetObjIsoColimit`.
* Section 1, lines 183–198: `tensorMorMod`, `rhoMod`, `IsSGenerated`,
  `isSGenerated_iff_epi_counit`, `isSGenerated_iff_epi_subposetCounit`, `IsSPresented`,
  `isSPresented_iff_isIso_counit`, `isSPresented_iff_isIso_subposetCounit`.
* Section 4, line 531: `IsPointwiseFinitelyPresented`,
  `IsFinitelyPresentedMod.isPointwiseFinitelyPresented`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_08538

open CategoryTheory CategoryTheory.Limits

universe u v

/-! ### $R\mathcal{C}$-modules and free representable modules -/

section FreeMorMod

/-- An $R\mathcal{C}$-module over a commutative ring $R$ and a small category $\mathcal{C}$ is a
functor from $\mathcal{C}$ to the category of $R$-modules in universe `max v u`. -/
abbrev RCMod (R : Type u) [CommRing R] (C : Type v) [SmallCategory C] :=
  C ⥤ ModuleCat.{max v u} R

/-- The category of $R\mathcal{C}$-modules has finite biproducts. -/
noncomputable instance instHasFiniteBiproductsRCMod (R : Type u) [CommRing R]
    (C : Type v) [SmallCategory C] : HasFiniteBiproducts (C ⥤ ModuleCat.{max v u} R) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable (R : Type u) [CommRing R] {C : Type v} [SmallCategory C]

/-- The free representable $R\mathcal{C}$-module $R[\mathrm{Mor}_{\mathcal{C}}(c, -)]$ sending each
object $x \in \mathcal{C}$ to the finitely supported free $R$-module on $\mathrm{Hom}(c, x)$ and
each morphism $f \colon x \to y$ to postcomposition with $f$. -/
noncomputable def freeMorMod (c : C) : C ⥤ ModuleCat.{max v u} R where
  obj x := ModuleCat.of R ((c ⟶ x) →₀ R)
  map {x y} f := ModuleCat.ofHom (Finsupp.lmapDomain R R (fun g : c ⟶ x ↦ g ≫ f))
  map_id _ := ModuleCat.hom_ext <| Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by simp
  map_comp _ _ := ModuleCat.hom_ext <| Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by simp

theorem freeMorMod_def (c : C) :
    (freeMorMod R c).obj = fun x ↦ ModuleCat.of R ((c ⟶ x) →₀ R) := rfl

@[simp, grind =] theorem freeMorMod_obj (c x : C) :
    (freeMorMod R c).obj x = ModuleCat.of R ((c ⟶ x) →₀ R) := rfl

@[simp, grind =] theorem freeMorMod_map {c x y : C} (f : x ⟶ y) :
    (freeMorMod R c).map f =
      ModuleCat.ofHom (Finsupp.lmapDomain R R (fun g : c ⟶ x ↦ g ≫ f)) := rfl

/-- Action of `(freeMorMod R c).map f` on a basis element `Finsupp.single g r`. -/
theorem freeMorMod_map_single {c x y : C} (f : x ⟶ y) (g : c ⟶ x) (r : R) :
    (freeMorMod R c).map f (Finsupp.single g r) = Finsupp.single (g ≫ f) r :=
  Finsupp.mapDomain_single

/-- The canonical generator $1 \cdot \mathrm{id}_c \in R[\mathrm{Mor}_{\mathcal{C}}(c, c)]$. -/
noncomputable def freeMorGen (c : C) : (freeMorMod R c).obj c := Finsupp.single (𝟙 c) (1 : R)

theorem freeMorGen_def (c : C) :
    freeMorGen R c = (Finsupp.single (𝟙 c) (1 : R) : (c ⟶ c) →₀ R) := rfl

/-- Action of `(freeMorMod R c).map f` on the canonical generator `freeMorGen R c`. -/
theorem freeMorMod_map_freeMorGen {c x : C} (f : c ⟶ x) :
    (freeMorMod R c).map f (freeMorGen R c) = Finsupp.single f (1 : R) := by
  change (freeMorMod R c).map f (Finsupp.single (𝟙 c) (1 : R)) = Finsupp.single f (1 : R)
  rw [freeMorMod_map_single, Category.id_comp]

variable {R}

/-- The morphism $R[\mathrm{Mor}_{\mathcal{C}}(c, -)] \to M$ corresponding to $m \in M(c)$ via
Yoneda's lemma. -/
noncomputable def freeMorDesc {c : C} {M : C ⥤ ModuleCat.{max v u} R} (m : M.obj c) :
    freeMorMod R c ⟶ M where
  app x := ModuleCat.ofHom (Finsupp.linearCombination R (fun g : c ⟶ x ↦ M.map g m))
  naturality {_ _} _ := ModuleCat.hom_ext <| Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by simp

/-- Evaluation of `(freeMorDesc m).app x` on a basis element `Finsupp.single g r`. -/
theorem freeMorDesc_app_single {c x : C} {M : C ⥤ ModuleCat.{max v u} R}
    (m : M.obj c) (g : c ⟶ x) (r : R) :
    (freeMorDesc m).app x (Finsupp.single g r) = r • M.map g m := by
  change (Finsupp.linearCombination R fun h : c ⟶ x ↦ M.map h m) (Finsupp.single g r) = _
  simp

/-- Evaluation of `(freeMorDesc m).app c` at `freeMorGen R c` recovers `m`. -/
theorem freeMorDesc_app_freeMorGen {c : C} {M : C ⥤ ModuleCat.{max v u} R} (m : M.obj c) :
    (freeMorDesc m).app c (freeMorGen R c) = m := by
  rw [freeMorGen_def, freeMorDesc_app_single, one_smul, CategoryTheory.Functor.map_id]; rfl

theorem freeMorMod_hom_ext {c : C} {M : C ⥤ ModuleCat.{max v u} R}
    {α β : freeMorMod R c ⟶ M}
    (h : α.app c (freeMorGen R c) = β.app c (freeMorGen R c)) : α = β := by
  ext x : 2
  refine ModuleCat.hom_ext <| Finsupp.lhom_ext' fun g ↦ LinearMap.ext_ring ?_
  change α.app x (Finsupp.single g (1 : R)) = β.app x (Finsupp.single g (1 : R))
  have hα := ConcreteCategory.congr_hom (α.naturality g) (freeMorGen R c)
  have hβ := ConcreteCategory.congr_hom (β.naturality g) (freeMorGen R c)
  simp only [ModuleCat.comp_apply, freeMorMod_map_freeMorGen] at hα hβ
  rw [hα, hβ, h]

/-- Yoneda $R$-linear equivalence $\mathrm{Hom}_{R\mathcal{C}}(R[\mathrm{Mor}_{\mathcal{C}}(c, -)],
M) \simeq_R M(c)$ given by evaluation at `freeMorGen R c`. -/
noncomputable def freeMorModHomEquiv {c : C} {M : C ⥤ ModuleCat.{max v u} R} :
    (freeMorMod R c ⟶ M) ≃ₗ[R] M.obj c where
  toFun α := α.app c (freeMorGen R c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := freeMorDesc
  left_inv _ := freeMorMod_hom_ext (freeMorDesc_app_freeMorGen _)
  right_inv := freeMorDesc_app_freeMorGen

@[simp, grind =] theorem freeMorModHomEquiv_apply {c : C} {M : C ⥤ ModuleCat.{max v u} R}
    (α : freeMorMod R c ⟶ M) : freeMorModHomEquiv α = α.app c (freeMorGen R c) := rfl

@[simp, grind =] theorem freeMorModHomEquiv_symm_apply {c : C} {M : C ⥤ ModuleCat.{max v u} R}
    (m : M.obj c) : freeMorModHomEquiv.symm m = freeMorDesc m := rfl

/-- Naturality of `freeMorModHomEquiv.symm` under postcomposition with `φ : M ⟶ N`. -/
theorem freeMorModHomEquiv_symm_comp {c : C} {M N : C ⥤ ModuleCat.{max v u} R}
    (m : M.obj c) (φ : M ⟶ N) :
    freeMorModHomEquiv.symm m ≫ φ = freeMorModHomEquiv.symm (φ.app c m) := by
  refine freeMorMod_hom_ext ?_
  simp only [freeMorModHomEquiv_symm_apply, NatTrans.comp_app, ModuleCat.comp_apply,
    freeMorDesc_app_freeMorGen]

end FreeMorMod

/-! ### Poset specialization of free representable modules -/

section FreeMorModPoset

variable (R : Type u) [CommRing R] {C : Type v} [PartialOrder C]

/-- Over a poset $\mathcal{C}$, if $c \le x$, then $R[\mathrm{Mor}_{\mathcal{C}}(c, x)]$ is
$R$-linearly equivalent to $R$. -/
noncomputable def freeMorModObjLinearEquivOfLE {c x : C} (h : c ≤ x) :
    (freeMorMod R c).obj x ≃ₗ[R] R where
  toFun := fun f : (c ⟶ x) →₀ R ↦ f (homOfLE h)
  map_add' := fun f g ↦ Finsupp.add_apply f g (homOfLE h)
  map_smul' := fun r f ↦ Finsupp.smul_apply r f (homOfLE h)
  invFun := fun r ↦ (Finsupp.single (homOfLE h) r : (c ⟶ x) →₀ R)
  left_inv := fun f ↦ Finsupp.ext fun g ↦ by
    rw [Subsingleton.elim g (homOfLE h), Finsupp.single_eq_same]
  right_inv := fun _ ↦ Finsupp.single_eq_same

theorem freeMorModObjLinearEquivOfLE_apply {c x : C} (h : c ≤ x) (f : (c ⟶ x) →₀ R) :
    freeMorModObjLinearEquivOfLE R h f = f (homOfLE h) := rfl

theorem freeMorModObjLinearEquivOfLE_symm_apply {c x : C} (h : c ≤ x) (r : R) :
    (freeMorModObjLinearEquivOfLE R h).symm r =
      (Finsupp.single (homOfLE h) r : (freeMorMod R c).obj x) := rfl

/-- Over a poset $\mathcal{C}$, if $c \le x$, then $R[\mathrm{Mor}_{\mathcal{C}}(c, x)]$ is
isomorphic in `ModuleCat.{max v u} R` to `ModuleCat.of R (ULift.{v} R)`. -/
noncomputable def freeMorModObjIsoOfLE {c x : C} (h : c ≤ x) :
    (freeMorMod R c).obj x ≅ ModuleCat.of R (ULift.{v} R) :=
  ((freeMorModObjLinearEquivOfLE R h).trans ULift.moduleEquiv.symm).toModuleIso

/-- Over a poset $\mathcal{C}$, if $c \not\le x$, then $R[\mathrm{Mor}_{\mathcal{C}}(c, x)]$ is a
zero object in `ModuleCat.{max v u} R`. -/
theorem isZero_freeMorMod_obj_of_not_le {c x : C} (h : ¬ c ≤ x) :
    Limits.IsZero ((freeMorMod R c).obj x) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  exact ModuleCat.hom_ext <| Finsupp.lhom_ext' fun g ↦ False.elim (h g.le)

theorem isZero_freeMorMod_obj_iff [Nontrivial R] {c x : C} :
    Limits.IsZero ((freeMorMod R c).obj x) ↔ ¬ c ≤ x := by
  refine ⟨fun hZero hle ↦ ?_, isZero_freeMorMod_obj_of_not_le R⟩
  have hId : 𝟙 ((freeMorMod R c).obj x) = 0 := Limits.IsZero.eq_of_src hZero _ _
  have h10 : (Finsupp.single (homOfLE hle) (1 : R) : (c ⟶ x) →₀ R) = 0 :=
    ConcreteCategory.congr_hom hId (Finsupp.single (homOfLE hle) (1 : R))
  have h1 : (1 : R) = 0 := by simpa using congr(($h10 : (c ⟶ x) →₀ R) (homOfLE hle))
  exact one_ne_zero h1

/-- Over a poset $\mathcal{C}$, for $x \le y$, the transition map of
$R[\mathrm{Mor}_{\mathcal{C}}(c, -)]$ along $x \le y$ is an isomorphism whenever
$c \le x \leftrightarrow c \le y$. -/
theorem isIso_freeMorMod_map_of_le_iff {c x y : C} (hxy : x ≤ y) (h : c ≤ x ↔ c ≤ y) :
    IsIso ((freeMorMod R c).map (homOfLE hxy)) := by
  by_cases hcx : c ≤ x
  · refine ⟨ModuleCat.ofHom (Finsupp.lmapDomain R R (fun _ : c ⟶ y ↦ homOfLE hcx)), ?_, ?_⟩
    · refine ModuleCat.hom_ext <| Finsupp.lhom_ext' fun g ↦ LinearMap.ext_ring ?_
      change (Finsupp.lmapDomain R R fun _ : c ⟶ y ↦ homOfLE hcx)
        ((Finsupp.lmapDomain R R fun u : c ⟶ x ↦ u ≫ homOfLE hxy)
          (Finsupp.single g (1 : R))) = Finsupp.single g (1 : R)
      simp [Subsingleton.elim g (homOfLE hcx)]
    · refine ModuleCat.hom_ext <| Finsupp.lhom_ext' fun g ↦ LinearMap.ext_ring ?_
      change (Finsupp.lmapDomain R R fun u : c ⟶ x ↦ u ≫ homOfLE hxy)
        ((Finsupp.lmapDomain R R fun _ : c ⟶ y ↦ homOfLE hcx)
          (Finsupp.single g (1 : R))) = Finsupp.single g (1 : R)
      simp [Subsingleton.elim g (homOfLE (hcx.trans hxy))]
  · exact ⟨0, (isZero_freeMorMod_obj_of_not_le R hcx).eq_of_src _ _,
      (isZero_freeMorMod_obj_of_not_le R (mt h.mpr hcx)).eq_of_src _ _⟩

theorem isIso_freeMorMod_map_iff [Nontrivial R] {c x y : C} (hxy : x ≤ y) :
    IsIso ((freeMorMod R c).map (homOfLE hxy)) ↔ (c ≤ x ↔ c ≤ y) := by
  refine ⟨fun _ ↦ ⟨fun hcx ↦ hcx.trans hxy, fun hcy ↦ ?_⟩,
    isIso_freeMorMod_map_of_le_iff R hxy⟩
  by_contra hcx
  have hy0 : Limits.IsZero ((freeMorMod R c).obj y) :=
    (isZero_freeMorMod_obj_of_not_le R hcx).of_iso (asIso ((freeMorMod R c).map (homOfLE hxy))).symm
  exact (isZero_freeMorMod_obj_iff R).mp hy0 hcy

/-- Over a poset $\mathcal{C}$, every value of $R[\mathrm{Mor}_{\mathcal{C}}(c, -)]$ is a finitely
presented $R$-module. -/
instance instFinitePresentationFreeMorModObj (c x : C) :
    Module.FinitePresentation R ((freeMorMod R c).obj x) := by
  change Module.FinitePresentation R ((c ⟶ x) →₀ R)
  infer_instance

end FreeMorModPoset

/-! ### Finitely generated, finitely presented, and pointwise finitely presented modules -/

section FinitePresentation

variable {R : Type u} [CommRing R] {C : Type v} [SmallCategory C]

/-- An $R\mathcal{C}$-module $M$ is finitely generated if there exists a finite indexing type $I$,
objects $c_i \in \mathcal{C}$, and an epimorphism
$\coprod_{i \in I} R[\mathrm{Mor}_{\mathcal{C}}(c_i, -)] \to M$. -/
def IsFinitelyGeneratedMod (M : C ⥤ ModuleCat.{max v u} R) : Prop :=
  ∃ (I : Type) (_ : Finite I) (c : I → C)
    (π : (∐ fun i : I ↦ freeMorMod R (c i)) ⟶ M), Epi π

theorem isFinitelyGeneratedMod_def (M : C ⥤ ModuleCat.{max v u} R) :
    IsFinitelyGeneratedMod M ↔ ∃ (I : Type) (_ : Finite I) (c : I → C)
      (π : (∐ fun i : I ↦ freeMorMod R (c i)) ⟶ M), Epi π := Iff.rfl

private theorem eqToHom_sigma_ι {I : Type} (G : I → (C ⥤ ModuleCat.{max v u} R))
    {i₁ i₂ : I} (h : i₁ = i₂) :
    eqToHom (by subst h; rfl) ≫ Sigma.ι G i₂ = Sigma.ι G i₁ := by
  subst h; simp

private noncomputable def sigmaCongrEquiv {I J : Type} (e : I ≃ J)
    (F : J → (C ⥤ ModuleCat.{max v u} R)) : (∐ fun i : I ↦ F (e i)) ≅ (∐ F) where
  hom := Sigma.desc (fun i ↦ Sigma.ι F (e i))
  inv := Sigma.desc (fun j ↦ eqToHom (by simp) ≫ Sigma.ι (fun i ↦ F (e i)) (e.symm j))
  hom_inv_id := Sigma.hom_ext _ _ fun i ↦ by
    rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc, Category.comp_id]
    exact eqToHom_sigma_ι (fun k ↦ F (e k)) (e.symm_apply_apply i).symm
  inv_hom_id := Sigma.hom_ext _ _ fun j ↦ by simp

/-- Equivalence of `IsFinitelyGeneratedMod` with `Fin n`-indexed coproducts. -/
theorem isFinitelyGeneratedMod_iff_fin_sigma (M : C ⥤ ModuleCat.{max v u} R) :
    IsFinitelyGeneratedMod M ↔
      ∃ (n : ℕ) (c : Fin n → C) (π : (∐ fun i : Fin n ↦ freeMorMod R (c i)) ⟶ M), Epi π := by
  refine ⟨fun ⟨I, _, c, π, _⟩ ↦ ?_, fun ⟨n, c, π, hπ⟩ ↦ ⟨Fin n, inferInstance, c, π, hπ⟩⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  exact ⟨n, c ∘ e.symm, (sigmaCongrEquiv e.symm (fun i : I ↦ freeMorMod R (c i))).hom ≫ π,
    epi_comp _ _⟩

/-- Equivalence of `IsFinitelyGeneratedMod` with `Fin n`-indexed biproducts. -/
theorem isFinitelyGeneratedMod_iff_fin_biproduct (M : C ⥤ ModuleCat.{max v u} R) :
    IsFinitelyGeneratedMod M ↔
      ∃ (n : ℕ) (c : Fin n → C) (π : (⨁ fun i : Fin n ↦ freeMorMod R (c i)) ⟶ M), Epi π := by
  rw [isFinitelyGeneratedMod_iff_fin_sigma]
  exact ⟨fun ⟨n, c, π, _⟩ ↦ ⟨n, c, (biproduct.isoCoproduct _).hom ≫ π, epi_comp _ _⟩,
    fun ⟨n, c, π, _⟩ ↦ ⟨n, c, (biproduct.isoCoproduct _).inv ≫ π, epi_comp _ _⟩⟩

/-- Equivalence of `IsFinitelyGeneratedMod` with `Fintype`-indexed biproducts. -/
theorem isFinitelyGeneratedMod_iff_biproduct (M : C ⥤ ModuleCat.{max v u} R) :
    IsFinitelyGeneratedMod M ↔ ∃ (I : Type) (_ : Fintype I) (c : I → C)
      (π : (⨁ fun i : I ↦ freeMorMod R (c i)) ⟶ M), Epi π := by
  refine ⟨fun h ↦ ?_, fun ⟨I, _, c, π, _⟩ ↦
    ⟨I, inferInstance, c, (biproduct.isoCoproduct _).inv ≫ π, epi_comp _ _⟩⟩
  obtain ⟨n, c, π, hπ⟩ := (isFinitelyGeneratedMod_iff_fin_biproduct M).mp h
  exact ⟨Fin n, inferInstance, c, π, hπ⟩

theorem IsFinitelyGeneratedMod.of_epi {M N : C ⥤ ModuleCat.{max v u} R}
    (hM : IsFinitelyGeneratedMod M) (p : M ⟶ N) [Epi p] : IsFinitelyGeneratedMod N := by
  obtain ⟨I, hI, c, π, _⟩ := hM
  exact ⟨I, hI, c, π ≫ p, epi_comp _ _⟩

theorem IsFinitelyGeneratedMod.of_iso {M₁ M₂ : C ⥤ ModuleCat.{max v u} R}
    (e : M₁ ≅ M₂) (h : IsFinitelyGeneratedMod M₁) : IsFinitelyGeneratedMod M₂ :=
  h.of_epi e.hom

theorem isFinitelyGeneratedMod_iff_of_iso {M₁ M₂ : C ⥤ ModuleCat.{max v u} R} (e : M₁ ≅ M₂) :
    IsFinitelyGeneratedMod M₁ ↔ IsFinitelyGeneratedMod M₂ :=
  ⟨IsFinitelyGeneratedMod.of_iso e, IsFinitelyGeneratedMod.of_iso e.symm⟩

/-- Every free representable module $R[\mathrm{Mor}_{\mathcal{C}}(c, -)]$ is finitely generated. -/
theorem isFinitelyGeneratedMod_freeMorMod (c : C) :
    IsFinitelyGeneratedMod (freeMorMod R c) := by
  refine ⟨PUnit, inferInstance, fun _ ↦ c, Sigma.desc (fun _ ↦ 𝟙 (freeMorMod R c)),
    ⟨fun g₁ g₂ h ↦ ?_⟩⟩
  simpa using Sigma.ι (fun _ : PUnit ↦ freeMorMod R c) PUnit.unit ≫= h

/-- Any zero $R\mathcal{C}$-module is finitely generated. -/
theorem isFinitelyGeneratedMod_of_isZero {M : C ⥤ ModuleCat.{max v u} R} (h : Limits.IsZero M) :
    IsFinitelyGeneratedMod M :=
  ⟨PEmpty, inferInstance, PEmpty.elim, 0, ⟨fun g₁ g₂ _ ↦ h.eq_of_src g₁ g₂⟩⟩

/-- An $R\mathcal{C}$-module $M$ is finitely presented if there exist finite indexing types $I, J$,
objects $c_i, d_j \in \mathcal{C}$, and a right-exact sequence
$\coprod_{j \in J} R[\mathrm{Mor}_{\mathcal{C}}(d_j, -)] \to
\coprod_{i \in I} R[\mathrm{Mor}_{\mathcal{C}}(c_i, -)] \to M \to 0$. -/
def IsFinitelyPresentedMod (M : C ⥤ ModuleCat.{max v u} R) : Prop :=
  ∃ (I J : Type) (_ : Finite I) (_ : Finite J) (c : I → C) (d : J → C)
    (f : (∐ fun j : J ↦ freeMorMod R (d j)) ⟶ (∐ fun i : I ↦ freeMorMod R (c i)))
    (g : (∐ fun i : I ↦ freeMorMod R (c i)) ⟶ M) (w : f ≫ g = 0),
    (ShortComplex.mk f g w).Exact ∧ Epi g

theorem isFinitelyPresentedMod_def (M : C ⥤ ModuleCat.{max v u} R) :
    IsFinitelyPresentedMod M ↔
      ∃ (I J : Type) (_ : Finite I) (_ : Finite J) (c : I → C) (d : J → C)
        (f : (∐ fun j : J ↦ freeMorMod R (d j)) ⟶ (∐ fun i : I ↦ freeMorMod R (c i)))
        (g : (∐ fun i : I ↦ freeMorMod R (c i)) ⟶ M) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).Exact ∧ Epi g := Iff.rfl

private theorem comp_conj_zero {A₁ B₁ M₁ A₂ B₂ M₂ : C ⥤ ModuleCat.{max v u} R}
    (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) (eM : M₁ ≅ M₂) {f : A₁ ⟶ B₁} {g : B₁ ⟶ M₁} (w : f ≫ g = 0) :
    (eA.inv ≫ f ≫ eB.hom) ≫ (eB.inv ≫ g ≫ eM.hom) = 0 := by
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc f g, w,
    zero_comp, comp_zero]

private theorem exact_and_epi_iff_of_iso₁₂₃ {A₁ B₁ M₁ A₂ B₂ M₂ : C ⥤ ModuleCat.{max v u} R}
    (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) (eM : M₁ ≅ M₂) (f : A₁ ⟶ B₁) (g : B₁ ⟶ M₁) (w : f ≫ g = 0) :
    ((ShortComplex.mk f g w).Exact ∧ Epi g) ↔
      ((ShortComplex.mk (eA.inv ≫ f ≫ eB.hom) (eB.inv ≫ g ≫ eM.hom)
          (comp_conj_zero eA eB eM w)).Exact ∧
        Epi (eB.inv ≫ g ≫ eM.hom)) :=
  ShortComplex.exact_and_epi_g_iff_of_iso
    (ShortComplex.isoMk eA eB eM (by simp) (by simp))

/-- Equivalence of `IsFinitelyPresentedMod` with `Fin m` and `Fin n` coproducts. -/
theorem isFinitelyPresentedMod_iff_fin_sigma (M : C ⥤ ModuleCat.{max v u} R) :
    IsFinitelyPresentedMod M ↔
      ∃ (m n : ℕ) (c : Fin n → C) (d : Fin m → C)
        (f : (∐ fun j : Fin m ↦ freeMorMod R (d j)) ⟶ (∐ fun i : Fin n ↦ freeMorMod R (c i)))
        (g : (∐ fun i : Fin n ↦ freeMorMod R (c i)) ⟶ M) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).Exact ∧ Epi g := by
  refine ⟨fun ⟨I, J, _, _, c, d, f, g, w, h⟩ ↦ ?_,
    fun ⟨m, n, c, d, f, g, w, h⟩ ↦ ⟨Fin n, Fin m, inferInstance, inferInstance, c, d, f, g, w, h⟩⟩
  obtain ⟨n, ⟨eI⟩⟩ := Finite.exists_equiv_fin I
  obtain ⟨m, ⟨eJ⟩⟩ := Finite.exists_equiv_fin J
  let isoI := (sigmaCongrEquiv eI.symm (fun i : I ↦ freeMorMod R (c i))).symm
  let isoJ := (sigmaCongrEquiv eJ.symm (fun j : J ↦ freeMorMod R (d j))).symm
  exact ⟨m, n, c ∘ eI.symm, d ∘ eJ.symm, isoJ.inv ≫ f ≫ isoI.hom,
    isoI.inv ≫ g ≫ (Iso.refl M).hom, comp_conj_zero isoJ isoI (Iso.refl M) w,
    (exact_and_epi_iff_of_iso₁₂₃ isoJ isoI (Iso.refl M) f g w).mp h⟩

/-- Equivalence of `IsFinitelyPresentedMod` with `Fin m` and `Fin n` biproducts. -/
theorem isFinitelyPresentedMod_iff_fin_biproduct (M : C ⥤ ModuleCat.{max v u} R) :
    IsFinitelyPresentedMod M ↔
      ∃ (m n : ℕ) (c : Fin n → C) (d : Fin m → C)
        (f : (⨁ fun j : Fin m ↦ freeMorMod R (d j)) ⟶ (⨁ fun i : Fin n ↦ freeMorMod R (c i)))
        (g : (⨁ fun i : Fin n ↦ freeMorMod R (c i)) ⟶ M) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).Exact ∧ Epi g := by
  rw [isFinitelyPresentedMod_iff_fin_sigma]
  constructor
  · rintro ⟨m, n, c, d, f, g, w, h⟩
    let isoI := (biproduct.isoCoproduct (fun i : Fin n ↦ freeMorMod R (c i))).symm
    let isoJ := (biproduct.isoCoproduct (fun j : Fin m ↦ freeMorMod R (d j))).symm
    exact ⟨m, n, c, d, isoJ.inv ≫ f ≫ isoI.hom, isoI.inv ≫ g ≫ (Iso.refl M).hom,
      comp_conj_zero isoJ isoI (Iso.refl M) w,
      (exact_and_epi_iff_of_iso₁₂₃ isoJ isoI (Iso.refl M) f g w).mp h⟩
  · rintro ⟨m, n, c, d, f, g, w, h⟩
    let isoI := biproduct.isoCoproduct (fun i : Fin n ↦ freeMorMod R (c i))
    let isoJ := biproduct.isoCoproduct (fun j : Fin m ↦ freeMorMod R (d j))
    exact ⟨m, n, c, d, isoJ.inv ≫ f ≫ isoI.hom, isoI.inv ≫ g ≫ (Iso.refl M).hom,
      comp_conj_zero isoJ isoI (Iso.refl M) w,
      (exact_and_epi_iff_of_iso₁₂₃ isoJ isoI (Iso.refl M) f g w).mp h⟩

/-- Equivalence of `IsFinitelyPresentedMod` with a cokernel presentation by finite coproducts. -/
theorem isFinitelyPresentedMod_iff_isColimit (M : C ⥤ ModuleCat.{max v u} R) :
    IsFinitelyPresentedMod M ↔
      ∃ (I J : Type) (_ : Finite I) (_ : Finite J) (c : I → C) (d : J → C)
        (f : (∐ fun j : J ↦ freeMorMod R (d j)) ⟶ (∐ fun i : I ↦ freeMorMod R (c i)))
        (g : (∐ fun i : I ↦ freeMorMod R (c i)) ⟶ M) (w : f ≫ g = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ g w)) := by
  refine exists_congr fun I ↦ exists_congr fun J ↦ exists_congr fun _ ↦
    exists_congr fun _ ↦ exists_congr fun c ↦ exists_congr fun d ↦
    exists_congr fun f ↦ exists_congr fun g ↦ exists_congr fun w ↦ ?_
  exact (ShortComplex.mk f g w).exact_and_epi_g_iff_g_is_cokernel

/-- Equivalence of `IsFinitelyPresentedMod` with a cokernel presentation by `Fin`-indexed
biproducts. -/
theorem isFinitelyPresentedMod_iff_fin_biproduct_isColimit (M : C ⥤ ModuleCat.{max v u} R) :
    IsFinitelyPresentedMod M ↔
      ∃ (m n : ℕ) (c : Fin n → C) (d : Fin m → C)
        (f : (⨁ fun j : Fin m ↦ freeMorMod R (d j)) ⟶ (⨁ fun i : Fin n ↦ freeMorMod R (c i)))
        (g : (⨁ fun i : Fin n ↦ freeMorMod R (c i)) ⟶ M) (w : f ≫ g = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ g w)) := by
  rw [isFinitelyPresentedMod_iff_fin_biproduct]
  refine exists_congr fun m ↦ exists_congr fun n ↦ exists_congr fun c ↦
    exists_congr fun d ↦ exists_congr fun f ↦ exists_congr fun g ↦ exists_congr fun w ↦ ?_
  exact (ShortComplex.mk f g w).exact_and_epi_g_iff_g_is_cokernel

/-- Every finitely presented $R\mathcal{C}$-module is finitely generated. -/
theorem IsFinitelyPresentedMod.isFinitelyGeneratedMod {M : C ⥤ ModuleCat.{max v u} R} :
    IsFinitelyPresentedMod M → IsFinitelyGeneratedMod M :=
  fun ⟨I, _, hI, _, c, _, _, g, _, _, hg⟩ ↦ ⟨I, hI, c, g, hg⟩

theorem IsFinitelyPresentedMod.of_iso {M₁ M₂ : C ⥤ ModuleCat.{max v u} R}
    (e : M₁ ≅ M₂) (h : IsFinitelyPresentedMod M₁) : IsFinitelyPresentedMod M₂ := by
  obtain ⟨I, J, hI, hJ, c, d, f, g, w, h'⟩ := h
  exact ⟨I, J, hI, hJ, c, d, (Iso.refl _).inv ≫ f ≫ (Iso.refl _).hom,
    (Iso.refl _).inv ≫ g ≫ e.hom, comp_conj_zero (Iso.refl _) (Iso.refl _) e w,
    (exact_and_epi_iff_of_iso₁₂₃ (Iso.refl _) (Iso.refl _) e f g w).mp h'⟩

theorem isFinitelyPresentedMod_iff_of_iso {M₁ M₂ : C ⥤ ModuleCat.{max v u} R} (e : M₁ ≅ M₂) :
    IsFinitelyPresentedMod M₁ ↔ IsFinitelyPresentedMod M₂ :=
  ⟨IsFinitelyPresentedMod.of_iso e, IsFinitelyPresentedMod.of_iso e.symm⟩

/-- Every free representable module $R[\mathrm{Mor}_{\mathcal{C}}(c, -)]$ is finitely presented. -/
theorem isFinitelyPresentedMod_freeMorMod (c : C) :
    IsFinitelyPresentedMod (freeMorMod R c) := by
  rw [isFinitelyPresentedMod_iff_fin_biproduct_isColimit]
  let π₀ := biproduct.π (fun _ : Fin 1 ↦ freeMorMod R c) 0
  have hIso : IsIso π₀ := ⟨biproduct.ι (fun _ : Fin 1 ↦ freeMorMod R c) 0,
    biproduct.hom_ext _ _ fun j ↦ by rw [Subsingleton.elim j 0]; simp [π₀], by simp [π₀]⟩
  exact ⟨0, 1, fun _ ↦ c, Fin.elim0, 0, π₀, zero_comp,
    ⟨CokernelCofork.IsColimit.ofπ _ _ (fun k _ ↦ inv π₀ ≫ k)
      (fun k _ ↦ IsIso.hom_inv_id_assoc π₀ k)
      (fun _ _ _ hm ↦ by rw [← hm, IsIso.inv_hom_id_assoc])⟩⟩

/-- Any zero $R\mathcal{C}$-module is finitely presented. -/
theorem isFinitelyPresentedMod_of_isZero {M : C ⥤ ModuleCat.{max v u} R} (h : Limits.IsZero M) :
    IsFinitelyPresentedMod M := by
  rw [isFinitelyPresentedMod_iff_fin_biproduct_isColimit]
  exact ⟨0, 0, Fin.elim0, Fin.elim0, 0, 0, zero_comp,
    ⟨CokernelCofork.IsColimit.ofπ _ _ (fun _ _ ↦ 0)
      (fun _ _ ↦ biproduct.hom_ext' _ _ fun i ↦ i.elim0) (fun _ _ m _ ↦ h.eq_of_src m 0)⟩⟩

/-- An $R\mathcal{C}$-module $M$ is pointwise finitely presented if $M(c)$ is a finitely presented
$R$-module for every $c \in \mathcal{C}$. -/
def IsPointwiseFinitelyPresented (M : C ⥤ ModuleCat.{max v u} R) : Prop :=
  ∀ c : C, Module.FinitePresentation R (M.obj c)

theorem isPointwiseFinitelyPresented_def (M : C ⥤ ModuleCat.{max v u} R) :
    IsPointwiseFinitelyPresented M ↔ ∀ c : C, Module.FinitePresentation R (M.obj c) := Iff.rfl

@[simp, grind =] theorem isPointwiseFinitelyPresented_iff (M : C ⥤ ModuleCat.{max v u} R) :
    IsPointwiseFinitelyPresented M ↔ ∀ c : C, Module.FinitePresentation R (M.obj c) := Iff.rfl

theorem IsPointwiseFinitelyPresented.of_iso {M₁ M₂ : C ⥤ ModuleCat.{max v u} R}
    (e : M₁ ≅ M₂) (h : IsPointwiseFinitelyPresented M₁) : IsPointwiseFinitelyPresented M₂ :=
  fun c ↦ have := h c; Module.FinitePresentation.of_equiv (e.app c).toLinearEquiv

theorem isPointwiseFinitelyPresented_iff_of_iso {M₁ M₂ : C ⥤ ModuleCat.{max v u} R}
    (e : M₁ ≅ M₂) : IsPointwiseFinitelyPresented M₁ ↔ IsPointwiseFinitelyPresented M₂ :=
  ⟨IsPointwiseFinitelyPresented.of_iso e, IsPointwiseFinitelyPresented.of_iso e.symm⟩

end FinitePresentation

section FinitePresentationPoset

variable {R : Type u} [CommRing R] {C : Type v} [PartialOrder C]

private theorem finitePresentation_biproduct_freeMorMod_obj {n : ℕ} (c : Fin n → C) (x : C) :
    Module.FinitePresentation R ((⨁ fun i : Fin n ↦ freeMorMod R (c i)).obj x) :=
  Module.FinitePresentation.of_equiv
    (((evaluation C (ModuleCat.{max v u} R)).obj x).mapBiproduct
      (fun i : Fin n ↦ freeMorMod R (c i)) ≪≫
      ModuleCat.biproductIsoPi (fun i : Fin n ↦ (freeMorMod R (c i)).obj x)).symm.toLinearEquiv

/-- Over a poset $\mathcal{C}$, every finitely presented $R\mathcal{C}$-module is pointwise
finitely presented. -/
theorem IsFinitelyPresentedMod.isPointwiseFinitelyPresented
    {M : C ⥤ ModuleCat.{max v u} R} (h : IsFinitelyPresentedMod M) :
    IsPointwiseFinitelyPresented M := by
  obtain ⟨m, n, c, d, f, g, w, hex, hepi⟩ := (isFinitelyPresentedMod_iff_fin_biproduct M).mp h
  intro x
  let ev := (evaluation C (ModuleCat.{max v u} R)).obj x
  have := finitePresentation_biproduct_freeMorMod_obj (R := R) c x
  have := finitePresentation_biproduct_freeMorMod_obj (R := R) d x
  have hsurj : Function.Surjective (g.app x).hom :=
    (ModuleCat.epi_iff_surjective (g.app x)).mp inferInstance
  refine Module.finitePresentation_of_surjective (g.app x).hom hsurj ?_
  have hker := ShortComplex.Exact.moduleCat_range_eq_ker (hex.map ev)
  dsimp [ev] at hker
  exact hker ▸ Submodule.fg_range (f.app x).hom

end FinitePresentationPoset

/-! ### Restriction, induction, canonical morphism $\mu_M$, subposets, and encodings -/

section ResInd

variable (R : Type u) [CommRing R] {D C : Type v} [SmallCategory D] [SmallCategory C]

/-- Restriction $\mathrm{res}_{\varphi} \colon R\mathcal{C}\text{-}\mathbf{Mod} \to
R\mathcal{D}\text{-}\mathbf{Mod}$ along $\varphi \colon \mathcal{D} \to \mathcal{C}$, defined by
precomposition with $\varphi$. -/
@[implicit_reducible]
def resMod (φ : D ⥤ C) : (C ⥤ ModuleCat.{max v u} R) ⥤ (D ⥤ ModuleCat.{max v u} R) :=
  (Functor.whiskeringLeft D C (ModuleCat.{max v u} R)).obj φ

theorem resMod_def (φ : D ⥤ C) :
    resMod R φ = (Functor.whiskeringLeft D C (ModuleCat.{max v u} R)).obj φ := rfl

@[simp, grind =] theorem resMod_obj (φ : D ⥤ C) (M : C ⥤ ModuleCat.{max v u} R) :
    (resMod R φ).obj M = φ ⋙ M := rfl

@[simp, grind =] theorem resMod_obj_obj (φ : D ⥤ C) (M : C ⥤ ModuleCat.{max v u} R) (d : D) :
    ((resMod R φ).obj M).obj d = M.obj (φ.obj d) := rfl

@[simp, grind =] theorem resMod_obj_map (φ : D ⥤ C) (M : C ⥤ ModuleCat.{max v u} R)
    {d₁ d₂ : D} (f : d₁ ⟶ d₂) : ((resMod R φ).obj M).map f = M.map (φ.map f) := rfl

@[simp, grind =] theorem resMod_map (φ : D ⥤ C) {M₁ M₂ : C ⥤ ModuleCat.{max v u} R} (α : M₁ ⟶ M₂) :
    (resMod R φ).map α = Functor.whiskerLeft φ α := rfl

@[simp, grind =] theorem resMod_map_app (φ : D ⥤ C) {M₁ M₂ : C ⥤ ModuleCat.{max v u} R}
    (α : M₁ ⟶ M₂) (d : D) : ((resMod R φ).map α).app d = α.app (φ.obj d) := rfl

/-- Induction $\mathrm{ind}_{\varphi} \colon R\mathcal{D}\text{-}\mathbf{Mod} \to
R\mathcal{C}\text{-}\mathbf{Mod}$ along $\varphi \colon \mathcal{D} \to \mathcal{C}$, defined as
the left Kan extension functor along $\varphi$. -/
noncomputable def indMod (φ : D ⥤ C) :
    (D ⥤ ModuleCat.{max v u} R) ⥤ (C ⥤ ModuleCat.{max v u} R) := φ.lan

theorem indMod_def (φ : D ⥤ C) : indMod R φ = φ.lan := rfl

/-- The adjunction $\mathrm{ind}_{\varphi} \dashv \mathrm{res}_{\varphi}$ between induction and
restriction along $\varphi \colon \mathcal{D} \to \mathcal{C}$. -/
noncomputable def indResAdjunction (φ : D ⥤ C) : indMod R φ ⊣ resMod R φ :=
  φ.lanAdjunction (ModuleCat.{max v u} R)

theorem indResAdjunction_def (φ : D ⥤ C) :
    indResAdjunction R φ = φ.lanAdjunction (ModuleCat.{max v u} R) := rfl

/-- The induction functor is a left adjoint. -/
instance instIsLeftAdjointIndMod (φ : D ⥤ C) : (indMod R φ).IsLeftAdjoint :=
  (indResAdjunction R φ).isLeftAdjoint

/-- The restriction functor is a right adjoint. -/
instance instIsRightAdjointResMod (φ : D ⥤ C) : (resMod R φ).IsRightAdjoint :=
  (indResAdjunction R φ).isRightAdjoint

/-- The induction functor preserves zero morphisms. -/
instance instPreservesZeroMorphismsIndMod (φ : D ⥤ C) : (indMod R φ).PreservesZeroMorphisms where
  map_zero X Y := by
    apply ((indResAdjunction R φ).homEquiv X ((indMod R φ).obj Y)).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    ext d : 2
    have hnat := congr_app ((indResAdjunction R φ).unit.naturality (0 : X ⟶ Y)) d
    simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, zero_comp,
      NatTrans.comp_app, resMod_map_app, NatTrans.app_zero, comp_zero] at hnat ⊢
    exact hnat.symm

variable {R}

/-- The canonical morphism $\mu_M \colon \mathrm{ind}_{\varphi}\mathrm{res}_{\varphi} M \to M$
given by the counit of $\mathrm{ind}_{\varphi} \dashv \mathrm{res}_{\varphi}$. -/
noncomputable def canonicalMu (φ : D ⥤ C) (M : C ⥤ ModuleCat.{max v u} R) :
    (indMod R φ).obj ((resMod R φ).obj M) ⟶ M :=
  (indResAdjunction R φ).counit.app M

theorem canonicalMu_def (φ : D ⥤ C) (M : C ⥤ ModuleCat.{max v u} R) :
    canonicalMu φ M = (indResAdjunction R φ).counit.app M := rfl

/-- Naturality of the canonical counit morphism `canonicalMu φ M` in `M`. -/
@[reassoc] theorem canonicalMu_naturality (φ : D ⥤ C) {M₁ M₂ : C ⥤ ModuleCat.{max v u} R}
    (α : M₁ ⟶ M₂) :
    (indMod R φ).map ((resMod R φ).map α) ≫ canonicalMu φ M₂ = canonicalMu φ M₁ ≫ α :=
  (indResAdjunction R φ).counit.naturality α

/-- Pointwise triangle identity for `indResAdjunction` at `d : D`. -/
@[reassoc] theorem unit_app_app_canonicalMu_app (φ : D ⥤ C) (M : C ⥤ ModuleCat.{max v u} R)
    (d : D) : ((indResAdjunction R φ).unit.app ((resMod R φ).obj M)).app d ≫
      (canonicalMu φ M).app (φ.obj d) = 𝟙 (M.obj (φ.obj d)) :=
  φ.lanUnit_app_app_lanAdjunction_counit_app_app M d

/-- Pointwise slice-colimit formula $(\mathrm{ind}_{\varphi} N)(c) \cong
\mathrm{colim}_{(t, u) \in (\varphi / c)} N(t)$. -/
noncomputable def indModObjIsoColimit (φ : D ⥤ C) (N : D ⥤ ModuleCat.{max v u} R) (c : C) :
    ((indMod R φ).obj N).obj c ≅ colimit (CostructuredArrow.proj φ c ⋙ N) :=
  φ.leftKanExtensionObjIsoColimit N c

@[reassoc (attr := simp)]
theorem ι_indModObjIsoColimit_inv (φ : D ⥤ C) (N : D ⥤ ModuleCat.{max v u} R) (c : C)
    (f : CostructuredArrow φ c) :
    colimit.ι (CostructuredArrow.proj φ c ⋙ N) f ≫ (indModObjIsoColimit φ N c).inv =
      ((indResAdjunction R φ).unit.app N).app f.left ≫ ((indMod R φ).obj N).map f.hom := by
  simp [indModObjIsoColimit, indMod, indResAdjunction, Functor.lan, Functor.lanUnit]

@[reassoc (attr := simp)]
theorem ι_indModObjIsoColimit_hom (φ : D ⥤ C) (N : D ⥤ ModuleCat.{max v u} R) (c : C)
    (f : CostructuredArrow φ c) :
    ((indResAdjunction R φ).unit.app N).app f.left ≫ ((indMod R φ).obj N).map f.hom ≫
      (indModObjIsoColimit φ N c).hom = colimit.ι (CostructuredArrow.proj φ c ⋙ N) f := by
  simp [indModObjIsoColimit, indMod, indResAdjunction, Functor.lan, Functor.lanUnit]

/-- When $\varphi$ is fully faithful, the unit of $\mathrm{ind}_{\varphi} \dashv
\mathrm{res}_{\varphi}$ is an isomorphism. -/
instance instIsIsoIndResAdjunctionUnit (φ : D ⥤ C) [φ.Full] [φ.Faithful] :
    IsIso (indResAdjunction R φ).unit := by
  rw [indResAdjunction_def, Functor.lanAdjunction_unit]
  have : ∀ (F : D ⥤ ModuleCat.{max v u} R) (X : D), IsIso ((φ.lanUnit.app F).app X) :=
    fun F X ↦ (φ.isPointwiseLeftKanExtensionLeftKanExtensionUnit F (φ.obj X)).isIso_hom_app
  have : ∀ (F : D ⥤ ModuleCat.{max v u} R), IsIso (φ.lanUnit.app F) :=
    fun F ↦ NatIso.isIso_of_isIso_app (φ.lanUnit.app F)
  exact NatIso.isIso_of_isIso_app φ.lanUnit

/-- When $\varphi$ is fully faithful, $\mathrm{ind}_{\varphi}$ is fully faithful. -/
noncomputable def fullyFaithfulIndMod (φ : D ⥤ C) [φ.Full] [φ.Faithful] :
    (indMod R φ).FullyFaithful :=
  Adjunction.fullyFaithfulLOfIsIsoUnit (indResAdjunction R φ)

/-- When $\varphi$ is fully faithful, $\mathrm{ind}_{\varphi}$ is full. -/
instance instFullIndMod (φ : D ⥤ C) [φ.Full] [φ.Faithful] : (indMod R φ).Full :=
  (fullyFaithfulIndMod φ).full

/-- When $\varphi$ is fully faithful, $\mathrm{ind}_{\varphi}$ is faithful. -/
instance instFaithfulIndMod (φ : D ⥤ C) [φ.Full] [φ.Faithful] : (indMod R φ).Faithful :=
  (fullyFaithfulIndMod φ).faithful

/-- When $\varphi$ is fully faithful, restricting $\mu_M$ along $\varphi$ is an isomorphism. -/
instance instIsIsoResModMapCanonicalMu (φ : D ⥤ C) [φ.Full] [φ.Faithful]
    (M : C ⥤ ModuleCat.{max v u} R) : IsIso ((resMod R φ).map (canonicalMu φ M)) := by
  rw [canonicalMu_def]; infer_instance

/-- When $\varphi$ is fully faithful, $\mu_{\mathrm{ind}_{\varphi} N}$ is an isomorphism. -/
instance instIsIsoCanonicalMuIndModObj (φ : D ⥤ C) [φ.Full] [φ.Faithful]
    (N : D ⥤ ModuleCat.{max v u} R) : IsIso (canonicalMu φ ((indMod R φ).obj N)) := by
  rw [canonicalMu_def]; infer_instance

end ResInd

/-! ### Subposet restriction, induction, and pointwise colimit formula -/

section Subposet

variable {C : Type v} [PartialOrder C]

/-- The full subposet inclusion functor $S \hookrightarrow \mathcal{C}$ associated to a subset
$S \subseteq \mathcal{C}$ of a partially ordered set. -/
@[implicit_reducible]
def subposetIncl (S : Set C) : ↥S ⥤ C :=
  Monotone.functor (f := (Subtype.val : ↥S → C)) fun _ _ h ↦ h

theorem subposetIncl_def (S : Set C) :
    subposetIncl S = Monotone.functor (f := (Subtype.val : ↥S → C)) (fun _ _ h ↦ h) := rfl

@[simp, grind =] theorem subposetIncl_obj (S : Set C) (s : ↥S) : (subposetIncl S).obj s = s.1 := rfl

@[simp, grind =] theorem subposetIncl_map (S : Set C) {s t : ↥S} (f : s ⟶ t) :
    (subposetIncl S).map f = homOfLE f.le := rfl

/-- The subposet inclusion functor is full. -/
instance instFullSubposetIncl (S : Set C) : (subposetIncl S).Full where
  map_surjective f := ⟨homOfLE f.le, rfl⟩

/-- The subposet inclusion functor is faithful. -/
instance instFaithfulSubposetIncl (S : Set C) : (subposetIncl S).Faithful where
  map_injective _ := Subsingleton.elim _ _

variable (R : Type u) [CommRing R]

/-- Restriction $\mathrm{res}_S$ to a subposet $S \subseteq \mathcal{C}$. -/
@[implicit_reducible]
def resSubposet (S : Set C) : (C ⥤ ModuleCat.{max v u} R) ⥤ (↥S ⥤ ModuleCat.{max v u} R) :=
  resMod R (subposetIncl S)

theorem resSubposet_def (S : Set C) : resSubposet R S = resMod R (subposetIncl S) := rfl

@[simp, grind =] theorem resSubposet_map_app (S : Set C) {M₁ M₂ : C ⥤ ModuleCat.{max v u} R}
    (α : M₁ ⟶ M₂) (s : ↥S) : ((resSubposet R S).map α).app s = α.app s.1 := rfl

/-- Induction $\mathrm{ind}_S$ from a subposet $S \subseteq \mathcal{C}$. -/
@[implicit_reducible]
noncomputable def indSubposet (S : Set C) :
    (↥S ⥤ ModuleCat.{max v u} R) ⥤ (C ⥤ ModuleCat.{max v u} R) :=
  indMod R (subposetIncl S)

theorem indSubposet_def (S : Set C) : indSubposet R S = indMod R (subposetIncl S) := rfl

/-- The adjunction $\mathrm{ind}_S \dashv \mathrm{res}_S$ for $S \subseteq \mathcal{C}$. -/
noncomputable def indResSubposetAdjunction (S : Set C) : indSubposet R S ⊣ resSubposet R S :=
  indResAdjunction R (subposetIncl S)

variable {R}

/-- The canonical counit morphism $\mu_M \colon \mathrm{ind}_S\mathrm{res}_S M \to M$ for a
subposet $S \subseteq \mathcal{C}$. -/
noncomputable def canonicalMuSubposet (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    (indSubposet R S).obj ((resSubposet R S).obj M) ⟶ M :=
  canonicalMu (subposetIncl S) M

theorem canonicalMuSubposet_def (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    canonicalMuSubposet S M = canonicalMu (subposetIncl S) M := rfl

/-- The monotone forgetful functor $\{t \in \mathcal{C} \mid t \in S \wedge t \le c\} \to S$. -/
@[implicit_reducible]
def subposetIicIncl (S : Set C) (c : C) : {t : C // t ∈ S ∧ t ≤ c} ⥤ ↥S :=
  Monotone.functor (f := fun t : {t : C // t ∈ S ∧ t ≤ c} ↦ (⟨t.1, t.2.1⟩ : ↥S)) fun _ _ h ↦ h

@[simp, grind =] theorem subposetIicIncl_obj (S : Set C) (c : C) (t : {t : C // t ∈ S ∧ t ≤ c}) :
    (subposetIicIncl S c).obj t = ⟨t.1, t.2.1⟩ := rfl

@[simp, grind =] theorem subposetIicIncl_map (S : Set C) (c : C)
    {t₁ t₂ : {t : C // t ∈ S ∧ t ≤ c}} (f : t₁ ⟶ t₂) :
    (subposetIicIncl S c).map f = homOfLE f.le := rfl

/-- Equivalence between $\{t \in \mathcal{C} \mid t \in S \wedge t \le c\}$ and the slice category
$(\mathrm{subposetIncl}(S) / c)$. -/
@[implicit_reducible]
def subposetIicEquivCostructuredArrow (S : Set C) (c : C) :
    {t : C // t ∈ S ∧ t ≤ c} ≌ CostructuredArrow (subposetIncl S) c where
  functor :=
    { obj := fun t ↦ CostructuredArrow.mk (Y := (⟨t.1, t.2.1⟩ : ↥S)) (homOfLE t.2.2)
      map := fun f ↦ CostructuredArrow.homMk (homOfLE f.le) }
  inverse :=
    { obj := fun g ↦ ⟨g.left.1, g.left.2, g.hom.le⟩
      map := fun φ ↦ homOfLE φ.left.le }
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents
    (fun g ↦ CostructuredArrow.isoMk (Iso.refl g.left))
    (fun _ ↦ by ext; exact Subsingleton.elim _ _)

/-- Poset pointwise colimit formula $(\mathrm{ind}_S N)(c) \cong
\mathrm{colim}_{t \in S,\, t \le c} N(t)$. -/
noncomputable def indSubposetObjIsoColimit (S : Set C)
    (N : ↥S ⥤ ModuleCat.{max v u} R) (c : C) :
    ((indSubposet R S).obj N).obj c ≅ colimit (subposetIicIncl S c ⋙ N) :=
  have : (subposetIicEquivCostructuredArrow S c).functor.Final :=
    Functor.final_of_adjunction (subposetIicEquivCostructuredArrow S c).symm.toAdjunction
  indModObjIsoColimit (subposetIncl S) N c ≪≫
    (Functor.Final.colimitIso (subposetIicEquivCostructuredArrow S c).functor
      (CostructuredArrow.proj (subposetIncl S) c ⋙ N)).symm

@[reassoc (attr := simp)]
theorem ι_indSubposetObjIsoColimit_inv (S : Set C) (N : ↥S ⥤ ModuleCat.{max v u} R) (c : C)
    (t : {t : C // t ∈ S ∧ t ≤ c}) :
    colimit.ι (subposetIicIncl S c ⋙ N) t ≫ (indSubposetObjIsoColimit S N c).inv =
      ((indResSubposetAdjunction R S).unit.app N).app ⟨t.1, t.2.1⟩ ≫
        ((indSubposet R S).obj N).map (homOfLE t.2.2) := by
  have : (subposetIicEquivCostructuredArrow S c).functor.Final :=
    Functor.final_of_adjunction (subposetIicEquivCostructuredArrow S c).symm.toAdjunction
  rw [indSubposetObjIsoColimit, Iso.trans_inv, Iso.symm_inv, ← Category.assoc,
    Functor.Final.colimitIso_hom]
  change colimit.ι ((subposetIicEquivCostructuredArrow S c).functor ⋙
      CostructuredArrow.proj (subposetIncl S) c ⋙ N) t ≫
    colimit.pre (CostructuredArrow.proj (subposetIncl S) c ⋙ N)
      (subposetIicEquivCostructuredArrow S c).functor ≫
    (indModObjIsoColimit (subposetIncl S) N c).inv = _
  rw [colimit.ι_pre_assoc, ι_indModObjIsoColimit_inv]
  rfl

/-- Compatibility of `indSubposetObjIsoColimit` with the subposet counit `canonicalMuSubposet`. -/
@[reassoc] theorem ι_indSubposetObjIsoColimit_inv_canonicalMuSubposet (S : Set C)
    (M : C ⥤ ModuleCat.{max v u} R) (c : C) (t : {t : C // t ∈ S ∧ t ≤ c}) :
    colimit.ι (subposetIicIncl S c ⋙ (resSubposet R S).obj M) t ≫
      (indSubposetObjIsoColimit S ((resSubposet R S).obj M) c).inv ≫
      (canonicalMuSubposet S M).app c = M.map (homOfLE t.2.2) := by
  rw [ι_indSubposetObjIsoColimit_inv_assoc, (canonicalMuSubposet S M).naturality (homOfLE t.2.2)]
  exact (unit_app_app_canonicalMu_app_assoc (subposetIncl S) M ⟨t.1, t.2.1⟩
    (M.map (homOfLE t.2.2))).trans (Category.id_comp _)

/-- Natural isomorphism comparing $\mathrm{ind}_S\mathrm{res}_S M$ formed via `subposetIncl S` and
via `ObjectProperty.ι (· ∈ S)` over a poset $\mathcal{C}$. -/
noncomputable def indSubposetIsoIndFullSubcategory (S : Set C)
    (M : C ⥤ ModuleCat.{max v u} R) :
    (indSubposet R S).obj ((resSubposet R S).obj M) ≅
      (indMod R (ObjectProperty.ι (· ∈ S))).obj
        ((resMod R (ObjectProperty.ι (· ∈ S))).obj M) := by
  let F : ↥S ⥤ ObjectProperty.FullSubcategory (· ∈ S) :=
    { obj := fun x ↦ ⟨x.1, x.2⟩, map := fun f ↦ ObjectProperty.homMk (homOfLE f.le) }
  let G : ObjectProperty.FullSubcategory (· ∈ S) ⥤ ↥S :=
    { obj := fun x ↦ ⟨x.obj, x.property⟩, map := fun f ↦ homOfLE f.hom.le }
  let adj₁ := indResSubposetAdjunction R S
  let adj₂ := indResAdjunction R (ObjectProperty.ι (· ∈ S))
  let u₁ : (resSubposet R S).obj M ⟶
      (resSubposet R S).obj
        ((indMod R (ObjectProperty.ι (· ∈ S))).obj ((resMod R (ObjectProperty.ι (· ∈ S))).obj M)) :=
    Functor.whiskerLeft F (adj₂.unit.app ((resMod R (ObjectProperty.ι (· ∈ S))).obj M))
  let u₂ : (resMod R (ObjectProperty.ι (· ∈ S))).obj M ⟶
      (resMod R (ObjectProperty.ι (· ∈ S))).obj ((indSubposet R S).obj ((resSubposet R S).obj M)) :=
    Functor.whiskerLeft G (adj₁.unit.app ((resSubposet R S).obj M))
  refine { hom := (adj₁.homEquiv _ _).symm u₁, inv := (adj₂.homEquiv _ _).symm u₂,
           hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (adj₁.homEquiv _ _).injective
    rw [adj₁.homEquiv_naturality_right, Equiv.apply_symm_apply]
    ext s : 2
    simp only [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, Functor.comp_obj,
      NatTrans.comp_app, Category.comp_id, resSubposet_map_app]
    have h₂ := congr_app ((adj₂.homEquiv _ _).apply_symm_apply u₂) (F.obj s)
    rw [Adjunction.homEquiv_unit] at h₂; exact h₂
  · apply (adj₂.homEquiv _ _).injective
    rw [adj₂.homEquiv_naturality_right, Equiv.apply_symm_apply]
    ext s : 2
    simp only [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, Functor.comp_obj,
      NatTrans.comp_app, Category.comp_id, resMod_map_app]
    have h₁ := congr_app ((adj₁.homEquiv _ _).apply_symm_apply u₁) (G.obj s)
    rw [Adjunction.homEquiv_unit] at h₁; exact h₁

@[reassoc (attr := simp)]
theorem indSubposetIsoIndFullSubcategory_hom_canonicalMu (S : Set C)
    (M : C ⥤ ModuleCat.{max v u} R) :
    (indSubposetIsoIndFullSubcategory S M).hom ≫ canonicalMu (ObjectProperty.ι (· ∈ S)) M =
      canonicalMuSubposet S M := by
  let adj₁ := indResSubposetAdjunction R S
  let adj₂ := indResAdjunction R (ObjectProperty.ι (· ∈ S))
  apply (adj₁.homEquiv ((resSubposet R S).obj M) M).injective
  change adj₁.homEquiv _ _
      ((adj₁.homEquiv _ _).symm
        (Functor.whiskerLeft
          { obj := fun x : ↥S ↦ (⟨x.1, x.2⟩ : ObjectProperty.FullSubcategory (· ∈ S))
            map := fun f ↦ ObjectProperty.homMk (homOfLE f.le) }
          (adj₂.unit.app ((resMod R (ObjectProperty.ι (· ∈ S))).obj M))) ≫
        canonicalMu (ObjectProperty.ι (· ∈ S)) M) =
    adj₁.homEquiv _ _ (canonicalMuSubposet S M)
  rw [adj₁.homEquiv_naturality_right, Equiv.apply_symm_apply]
  ext s : 2
  rw [Adjunction.homEquiv_unit, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    resSubposet_map_app, canonicalMuSubposet_def, resSubposet_map_app]
  exact (unit_app_app_canonicalMu_app (ObjectProperty.ι (· ∈ S)) M ⟨s.1, s.2⟩).trans
    (unit_app_app_canonicalMu_app (subposetIncl S) M s).symm

end Subposet

/-! ### Encodings of $R\mathcal{C}$-modules -/

section Encoding

variable {R : Type u} [CommRing R] {C D : Type v} [SmallCategory C] [SmallCategory D]

/-- A functor $f \colon \mathcal{C} \to \mathcal{D}$ is an encoding of an $R\mathcal{C}$-module $M$
if there exists an $R\mathcal{D}$-module $N$ such that $\mathrm{res}_f N \cong M$. -/
def IsEncodedBy (f : C ⥤ D) (M : C ⥤ ModuleCat.{max v u} R) : Prop :=
  ∃ N : D ⥤ ModuleCat.{max v u} R, Nonempty ((resMod R f).obj N ≅ M)

theorem isEncodedBy_def (f : C ⥤ D) (M : C ⥤ ModuleCat.{max v u} R) :
    IsEncodedBy f M ↔ ∃ N : D ⥤ ModuleCat.{max v u} R, Nonempty ((resMod R f).obj N ≅ M) := Iff.rfl

@[simp, grind =] theorem isEncodedBy_iff (f : C ⥤ D) (M : C ⥤ ModuleCat.{max v u} R) :
    IsEncodedBy f M ↔ ∃ N : D ⥤ ModuleCat.{max v u} R, Nonempty ((resMod R f).obj N ≅ M) := Iff.rfl

theorem IsEncodedBy.of_iso {f : C ⥤ D} {M₁ M₂ : C ⥤ ModuleCat.{max v u} R}
    (e : M₁ ≅ M₂) : IsEncodedBy f M₁ → IsEncodedBy f M₂ :=
  fun ⟨N, ⟨iso⟩⟩ ↦ ⟨N, ⟨iso ≪≫ e⟩⟩

theorem isEncodedBy_iff_of_iso {f : C ⥤ D} {M₁ M₂ : C ⥤ ModuleCat.{max v u} R} (e : M₁ ≅ M₂) :
    IsEncodedBy f M₁ ↔ IsEncodedBy f M₂ := ⟨IsEncodedBy.of_iso e, IsEncodedBy.of_iso e.symm⟩

theorem IsEncodedBy.of_natIso {f₁ f₂ : C ⥤ D} (e : f₁ ≅ f₂) {M : C ⥤ ModuleCat.{max v u} R} :
    IsEncodedBy f₁ M → IsEncodedBy f₂ M :=
  fun ⟨N, ⟨iso⟩⟩ ↦ ⟨N, ⟨Functor.isoWhiskerRight e.symm N ≪≫ iso⟩⟩

theorem isEncodedBy_iff_of_natIso {f₁ f₂ : C ⥤ D} (e : f₁ ≅ f₂) (M : C ⥤ ModuleCat.{max v u} R) :
    IsEncodedBy f₁ M ↔ IsEncodedBy f₂ M := ⟨IsEncodedBy.of_natIso e, IsEncodedBy.of_natIso e.symm⟩

theorem isEncodedBy_id (M : C ⥤ ModuleCat.{max v u} R) : IsEncodedBy (𝟭 C) M :=
  ⟨M, ⟨Functor.leftUnitor M⟩⟩

theorem IsEncodedBy.comp_left {E : Type v} [SmallCategory E] (g : E ⥤ C)
    {f : C ⥤ D} {M : C ⥤ ModuleCat.{max v u} R} :
    IsEncodedBy f M → IsEncodedBy (g ⋙ f) ((resMod R g).obj M) :=
  fun ⟨N, ⟨iso⟩⟩ ↦ ⟨N, ⟨Functor.associator g f N ≪≫ (resMod R g).mapIso iso⟩⟩

theorem IsEncodedBy.of_comp_right {E : Type v} [SmallCategory E] {f : C ⥤ D} (g : D ⥤ E)
    {M : C ⥤ ModuleCat.{max v u} R} : IsEncodedBy (f ⋙ g) M → IsEncodedBy f M :=
  fun ⟨N, ⟨iso⟩⟩ ↦ ⟨(resMod R g).obj N, ⟨(Functor.associator f g N).symm ≪≫ iso⟩⟩

/-- Postcomposing $f \colon \mathcal{C} \to \mathcal{D}$ with an equivalence $\mathcal{D} \simeq
\mathcal{E}$ preserves the property of encoding $M$. -/
theorem isEncodedBy_comp_equivalence_iff {E : Type v} [SmallCategory E]
    (f : C ⥤ D) (e : D ≌ E) (M : C ⥤ ModuleCat.{max v u} R) :
    IsEncodedBy (f ⋙ e.functor) M ↔ IsEncodedBy f M := by
  refine ⟨IsEncodedBy.of_comp_right e.functor, fun ⟨N, ⟨iso⟩⟩ ↦
    ⟨(resMod R e.inverse).obj N, ⟨?_ ≪≫ iso⟩⟩⟩
  exact Functor.associator f e.functor (e.inverse ⋙ N) ≪≫
    Functor.isoWhiskerLeft f ((Functor.associator e.functor e.inverse N).symm ≪≫
      Functor.isoWhiskerRight e.unitIso.symm N ≪≫ Functor.leftUnitor N)

/-- Postcomposing a poset functor with an order isomorphism preserves encodings. -/
theorem isEncodedBy_comp_orderIso_iff {P₁ P₂ P₃ : Type v}
    [PartialOrder P₁] [PartialOrder P₂] [PartialOrder P₃]
    (f : P₁ ⥤ P₂) (e : P₂ ≃o P₃) (M : P₁ ⥤ ModuleCat.{max v u} R) :
    IsEncodedBy (f ⋙ e.equivalence.functor) M ↔ IsEncodedBy f M :=
  isEncodedBy_comp_equivalence_iff f e.equivalence M

end Encoding

/-! ### Support, upsets, downsets, and $S$-determined modules -/

section SDetermined

variable {C : Type v} [PartialOrder C]

/-- The upset ${\uparrow} T := \{c \in \mathcal{C} \mid \exists t \in T,\, t \le c\}$ generated by
$T \subseteq \mathcal{C}$. -/
def upset (T : Set C) : Set C := {c : C | ∃ t ∈ T, t ≤ c}

theorem upset_def (T : Set C) : upset T = {c : C | ∃ t ∈ T, t ≤ c} := rfl

@[simp, grind =] theorem mem_upset_iff {T : Set C} {c : C} : c ∈ upset T ↔ ∃ t ∈ T, t ≤ c := Iff.rfl

theorem subset_upset (T : Set C) : T ⊆ upset T := fun t ht ↦ ⟨t, ht, le_rfl⟩

theorem upset_mono {T₁ T₂ : Set C} (h : T₁ ⊆ T₂) : upset T₁ ⊆ upset T₂ :=
  fun _ ⟨t, ht, htc⟩ ↦ ⟨t, h ht, htc⟩

@[simp] theorem upset_empty : upset (∅ : Set C) = ∅ := by ext; simp
@[simp] theorem upset_singleton (t : C) : upset ({t} : Set C) = Set.Ici t := by ext; simp

@[simp] theorem upset_idem (T : Set C) : upset (upset T) = upset T :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨t, ht, htd⟩, hdc⟩ ↦ ⟨t, ht, htd.trans hdc⟩) (subset_upset _)

/-- The downset ${\downarrow} T := \{c \in \mathcal{C} \mid \exists t \in T,\, c \le t\}$
cogenerated by $T \subseteq \mathcal{C}$. -/
def downset (T : Set C) : Set C := {c : C | ∃ t ∈ T, c ≤ t}

theorem downset_def (T : Set C) : downset T = {c : C | ∃ t ∈ T, c ≤ t} := rfl

@[simp, grind =] theorem mem_downset_iff {T : Set C} {c : C} :
    c ∈ downset T ↔ ∃ t ∈ T, c ≤ t := Iff.rfl

theorem subset_downset (T : Set C) : T ⊆ downset T := fun t ht ↦ ⟨t, ht, le_rfl⟩

theorem downset_mono {T₁ T₂ : Set C} (h : T₁ ⊆ T₂) : downset T₁ ⊆ downset T₂ :=
  fun _ ⟨t, ht, hct⟩ ↦ ⟨t, h ht, hct⟩

@[simp] theorem downset_empty : downset (∅ : Set C) = ∅ := by ext; simp
@[simp] theorem downset_singleton (t : C) : downset ({t} : Set C) = Set.Iic t := by ext; simp

@[simp] theorem downset_idem (T : Set C) : downset (downset T) = downset T :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨t, ht, hdt⟩, hcd⟩ ↦ ⟨t, ht, hcd.trans hdt⟩) (subset_downset _)

variable {R : Type u} [CommRing R]

/-- The support $\mathrm{Supp}(M) := \{c \in \mathcal{C} \mid M(c) \not\cong 0\}$ of an
$R\mathcal{C}$-module $M$ over a poset $\mathcal{C}$. -/
def modSupp (M : C ⥤ ModuleCat.{max v u} R) : Set C := {c : C | ¬ Limits.IsZero (M.obj c)}

theorem modSupp_def (M : C ⥤ ModuleCat.{max v u} R) :
    modSupp M = {c : C | ¬ Limits.IsZero (M.obj c)} := rfl

@[simp, grind =] theorem mem_modSupp_iff {M : C ⥤ ModuleCat.{max v u} R} {c : C} :
    c ∈ modSupp M ↔ ¬ Limits.IsZero (M.obj c) := Iff.rfl

theorem notMem_modSupp_iff {M : C ⥤ ModuleCat.{max v u} R} {c : C} :
    c ∉ modSupp M ↔ Limits.IsZero (M.obj c) := not_not

theorem modSupp_congr {M₁ M₂ : C ⥤ ModuleCat.{max v u} R} (e : M₁ ≅ M₂) :
    modSupp M₁ = modSupp M₂ :=
  Set.ext fun c ↦ ⟨fun h₁ h₂ ↦ h₁ (h₂.of_iso (e.app c)), fun h₂ h₁ ↦ h₂ (h₁.of_iso (e.app c).symm)⟩

/-- An $R\mathcal{C}$-module $M$ over a poset $\mathcal{C}$ is $S$-determined for $S \subseteq
\mathcal{C}$ if $\mathrm{Supp}(M) \subseteq {\uparrow} S$ and whenever $c \le d$ satisfies
$S \cap {\downarrow} c = S \cap {\downarrow} d$, the morphism $M(c \le d)$ is an isomorphism. -/
def IsSDetermined (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) : Prop :=
  modSupp M ⊆ upset S ∧
    ∀ ⦃c d : C⦄ (h : c ≤ d), S ∩ Set.Iic c = S ∩ Set.Iic d → IsIso (M.map (homOfLE h))

theorem isSDetermined_def (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    IsSDetermined S M ↔ modSupp M ⊆ upset S ∧
      ∀ ⦃c d : C⦄ (h : c ≤ d), S ∩ Set.Iic c = S ∩ Set.Iic d → IsIso (M.map (homOfLE h)) := Iff.rfl

@[simp, grind =] theorem isSDetermined_iff (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    IsSDetermined S M ↔ modSupp M ⊆ upset S ∧
      ∀ ⦃c d : C⦄ (h : c ≤ d), S ∩ Set.Iic c = S ∩ Set.Iic d → IsIso (M.map (homOfLE h)) := Iff.rfl

theorem IsSDetermined.of_iso {S : Set C} {M₁ M₂ : C ⥤ ModuleCat.{max v u} R}
    (e : M₁ ≅ M₂) (h : IsSDetermined S M₁) : IsSDetermined S M₂ := by
  refine ⟨modSupp_congr e ▸ h.1, fun c d hcd hEq ↦ ?_⟩
  have : IsIso (M₁.map (homOfLE hcd)) := h.2 hcd hEq
  have hcomm : M₂.map (homOfLE hcd) = e.inv.app c ≫ M₁.map (homOfLE hcd) ≫ e.hom.app d := by
    rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
  rw [hcomm]; infer_instance

theorem isSDetermined_iff_of_iso {S : Set C} {M₁ M₂ : C ⥤ ModuleCat.{max v u} R} (e : M₁ ≅ M₂) :
    IsSDetermined S M₁ ↔ IsSDetermined S M₂ :=
  ⟨IsSDetermined.of_iso e, IsSDetermined.of_iso e.symm⟩

/-- Monotonicity of $S$-determinacy in $S$: if $S_1 \subseteq S_2$ and $M$ is $S_1$-determined, then
$M$ is $S_2$-determined. -/
theorem IsSDetermined.mono {S₁ S₂ : Set C} {M : C ⥤ ModuleCat.{max v u} R}
    (hSub : S₁ ⊆ S₂) (hM : IsSDetermined S₁ M) : IsSDetermined S₂ M := by
  refine ⟨hM.1.trans (upset_mono hSub), fun c d hcd hEq ↦ hM.2 hcd ?_⟩
  calc
    S₁ ∩ Set.Iic c = S₁ ∩ (S₂ ∩ Set.Iic c) := by
      rw [← Set.inter_assoc, Set.inter_eq_self_of_subset_left hSub]
    _ = S₁ ∩ (S₂ ∩ Set.Iic d) := by rw [hEq]
    _ = S₁ ∩ Set.Iic d := by rw [← Set.inter_assoc, Set.inter_eq_self_of_subset_left hSub]

/-- Every free representable module $R[\mathrm{Mor}_{\mathcal{C}}(s, -)]$ over a poset is
$\{s\}$-determined. -/
theorem isSDetermined_singleton_freeMorMod (s : C) :
    IsSDetermined ({s} : Set C) (freeMorMod R s) := by
  refine ⟨fun x hx ↦ ?_, fun c d hcd hEq ↦ isIso_freeMorMod_map_of_le_iff R hcd ?_⟩
  · rw [upset_singleton, Set.mem_Ici]; by_contra hsx
    exact hx (isZero_freeMorMod_obj_of_not_le R hsx)
  · simpa using Set.ext_iff.mp hEq s

end SDetermined

/-! ### $S$-generated modules, $S$-presented modules, and Djament's proposition -/

section SPresented

variable {R : Type u} [CommRing R] {C : Type v} [SmallCategory C]

/-- For an $R\mathcal{C}$-module $M$ and $s \in \mathcal{C}$, the pointwise tensor module
$M(s)[\mathrm{Mor}_{\mathcal{C}}(s, -)] := M(s) \otimes_R R[\mathrm{Mor}_{\mathcal{C}}(s, -)]$. -/
@[implicit_reducible]
noncomputable def tensorMorMod (M : C ⥤ ModuleCat.{max v u} R) (s : C) :
    C ⥤ ModuleCat.{max v u} R where
  obj x := ModuleCat.of R (TensorProduct R (M.obj s) ((s ⟶ x) →₀ R))
  map {x y} f := ModuleCat.ofHom
    (TensorProduct.map LinearMap.id (Finsupp.lmapDomain R R (fun g : s ⟶ x ↦ g ≫ f)))
  map_id _ := ModuleCat.hom_ext <| TensorProduct.ext <| LinearMap.ext fun _ ↦
    Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by simp
  map_comp _ _ := ModuleCat.hom_ext <| TensorProduct.ext <| LinearMap.ext fun _ ↦
    Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by simp

theorem tensorMorMod_def (M : C ⥤ ModuleCat.{max v u} R) (s : C) :
    (tensorMorMod M s).obj =
      fun x ↦ ModuleCat.of R (TensorProduct R (M.obj s) ((s ⟶ x) →₀ R)) := rfl

@[simp, grind =] theorem tensorMorMod_obj (M : C ⥤ ModuleCat.{max v u} R) (s x : C) :
    (tensorMorMod M s).obj x = ModuleCat.of R (TensorProduct R (M.obj s) ((s ⟶ x) →₀ R)) := rfl

@[simp, grind =] theorem tensorMorMod_map (M : C ⥤ ModuleCat.{max v u} R) (s : C) {x y : C}
    (f : x ⟶ y) : (tensorMorMod M s).map f = ModuleCat.ofHom
      (TensorProduct.map LinearMap.id (Finsupp.lmapDomain R R (fun g : s ⟶ x ↦ g ≫ f))) := rfl

/-- Action of `(tensorMorMod M s).map f` on an elementary tensor `m ⊗ₜ Finsupp.single u r`. -/
theorem tensorMorMod_map_tmul_single (M : C ⥤ ModuleCat.{max v u} R) (s : C) {x y : C}
    (f : x ⟶ y) (m : M.obj s) (u : s ⟶ x) (r : R) :
    (tensorMorMod M s).map f (m ⊗ₜ[R] Finsupp.single u r) =
      m ⊗ₜ[R] Finsupp.single (u ≫ f) r := by
  change TensorProduct.map LinearMap.id
    (Finsupp.lmapDomain R R (fun g : s ⟶ x ↦ g ≫ f)) (m ⊗ₜ[R] Finsupp.single u r) = _
  simp

/-- Morphism $M(s)[\mathrm{Mor}_{\mathcal{C}}(s, -)] \to K$ induced by $\ell \colon M(s) \to
K(s)$. -/
noncomputable def tensorMorDesc {M K : C ⥤ ModuleCat.{max v u} R} {s : C}
    (ℓ : M.obj s ⟶ K.obj s) : tensorMorMod M s ⟶ K where
  app x := ModuleCat.ofHom <| TensorProduct.lift <|
    (Finsupp.linearCombination R (fun u : s ⟶ x ↦ (ℓ ≫ K.map u).hom)).flip
  naturality {_ _} _ := ModuleCat.hom_ext <| TensorProduct.ext <| LinearMap.ext fun _ ↦
    Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by simp

/-- Evaluation of `(tensorMorDesc ℓ).app x` on an elementary tensor `m ⊗ₜ Finsupp.single u r`. -/
theorem tensorMorDesc_app_tmul_single {M K : C ⥤ ModuleCat.{max v u} R} {s x : C}
    (ℓ : M.obj s ⟶ K.obj s) (m : M.obj s) (u : s ⟶ x) (r : R) :
    (tensorMorDesc ℓ).app x (m ⊗ₜ[R] Finsupp.single u r) = r • K.map u (ℓ m) := by
  change (TensorProduct.lift (Finsupp.linearCombination R
      (fun v : s ⟶ x ↦ (ℓ ≫ K.map v).hom)).flip) (m ⊗ₜ[R] Finsupp.single u r) = r • K.map u (ℓ m)
  rw [TensorProduct.lift.tmul, LinearMap.flip_apply, Finsupp.linearCombination_single,
    LinearMap.smul_apply, ModuleCat.hom_comp, LinearMap.comp_apply]

theorem tensorMorMod_hom_ext {M K : C ⥤ ModuleCat.{max v u} R} {s : C}
    {α β : tensorMorMod M s ⟶ K}
    (h : ∀ m : M.obj s, α.app s (m ⊗ₜ[R] Finsupp.single (𝟙 s) (1 : R)) =
      β.app s (m ⊗ₜ[R] Finsupp.single (𝟙 s) (1 : R))) : α = β := by
  ext x : 2
  refine ModuleCat.hom_ext <| TensorProduct.ext <| LinearMap.ext fun m ↦
    Finsupp.lhom_ext' fun u ↦ LinearMap.ext_ring ?_
  have hα := ConcreteCategory.congr_hom (α.naturality u) (m ⊗ₜ[R] Finsupp.single (𝟙 s) (1 : R))
  have hβ := ConcreteCategory.congr_hom (β.naturality u) (m ⊗ₜ[R] Finsupp.single (𝟙 s) (1 : R))
  simp only [ModuleCat.comp_apply, tensorMorMod_map_tmul_single, Category.id_comp] at hα hβ
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.compr₂ₛₗ_apply,
    TensorProduct.mk_apply]
  exact (hα.trans (congrArg (K.map u) (h m))).trans hβ.symm

/-- Adjunction bijection $\mathrm{Hom}_{R\mathcal{C}}(M(s)[\mathrm{Mor}_{\mathcal{C}}(s, -)], K)
\simeq \mathrm{Hom}_R(M(s), K(s))$. -/
noncomputable def tensorMorModHomEquiv (M : C ⥤ ModuleCat.{max v u} R) (s : C)
    (K : C ⥤ ModuleCat.{max v u} R) : (tensorMorMod M s ⟶ K) ≃ (M.obj s ⟶ K.obj s) where
  toFun α := ModuleCat.ofHom <|
    (α.app s).hom.comp ((TensorProduct.mk R (M.obj s) ((s ⟶ s) →₀ R)).flip
      (Finsupp.single (𝟙 s) (1 : R)))
  invFun := tensorMorDesc
  left_inv α := tensorMorMod_hom_ext fun m ↦ by
    change (tensorMorDesc _).app s (m ⊗ₜ[R] Finsupp.single (𝟙 s) (1 : R)) = _
    rw [tensorMorDesc_app_tmul_single, one_smul, CategoryTheory.Functor.map_id]; rfl
  right_inv ℓ := ModuleCat.hom_ext <| LinearMap.ext fun m ↦ by
    change (tensorMorDesc ℓ).app s (m ⊗ₜ[R] Finsupp.single (𝟙 s) (1 : R)) = ℓ m
    rw [tensorMorDesc_app_tmul_single, one_smul, CategoryTheory.Functor.map_id]; rfl

@[simp] theorem tensorMorModHomEquiv_symm_comp {M K L : C ⥤ ModuleCat.{max v u} R} {s : C}
    (ℓ : M.obj s ⟶ K.obj s) (φ : K ⟶ L) :
    (tensorMorModHomEquiv M s K).symm ℓ ≫ φ =
      (tensorMorModHomEquiv M s L).symm (ℓ ≫ φ.app s) := by
  apply (tensorMorModHomEquiv M s L).injective
  rw [Equiv.apply_symm_apply]
  refine ModuleCat.hom_ext <| LinearMap.ext fun m ↦ ?_
  change (φ.app s) ((tensorMorDesc ℓ).app s (m ⊗ₜ[R] Finsupp.single (𝟙 s) (1 : R))) =
    (ℓ ≫ φ.app s) m
  rw [tensorMorDesc_app_tmul_single, one_smul, CategoryTheory.Functor.map_id]; rfl

/-- The natural morphism $\rho_M \colon \bigoplus_{s \in S} M(s)[\mathrm{Mor}_{\mathcal{C}}(s, -)]
\to M$ sending $m \otimes u$ at $x$ to $M(u)(m)$. -/
noncomputable def rhoMod (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    (∐ fun s : ObjectProperty.FullSubcategory (· ∈ S) ↦ tensorMorMod M s.obj) ⟶ M :=
  Sigma.desc (fun s ↦ (tensorMorModHomEquiv M s.obj M).symm (𝟙 (M.obj s.obj)))

theorem rhoMod_def (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    rhoMod S M = Sigma.desc (fun s : ObjectProperty.FullSubcategory (· ∈ S) ↦
      (tensorMorModHomEquiv M s.obj M).symm (𝟙 (M.obj s.obj))) := rfl

@[simp] theorem ι_rhoMod (S : Set C) (M : C ⥤ ModuleCat.{max v u} R)
    (s : ObjectProperty.FullSubcategory (· ∈ S)) :
    Sigma.ι (fun s : ObjectProperty.FullSubcategory (· ∈ S) ↦ tensorMorMod M s.obj) s ≫
      rhoMod S M = (tensorMorModHomEquiv M s.obj M).symm (𝟙 (M.obj s.obj)) := by simp [rhoMod]

/-- Evaluation of `(rhoMod S M).app x` on a coproduct summand elementary tensor. -/
theorem rhoMod_ι_app_tmul_single (S : Set C) (M : C ⥤ ModuleCat.{max v u} R)
    (s : ObjectProperty.FullSubcategory (· ∈ S)) (x : C) (m : M.obj s.obj)
    (u : s.obj ⟶ x) (r : R) :
    (rhoMod S M).app x
      ((Sigma.ι (fun s : ObjectProperty.FullSubcategory (· ∈ S) ↦ tensorMorMod M s.obj) s).app x
        (m ⊗ₜ[R] Finsupp.single u r)) = r • M.map u m := by
  change ((Sigma.ι (fun s : ObjectProperty.FullSubcategory (· ∈ S) ↦ tensorMorMod M s.obj) s ≫
      rhoMod S M).app x) (m ⊗ₜ[R] Finsupp.single u r) = r • M.map u m
  rw [ι_rhoMod]
  exact tensorMorDesc_app_tmul_single (𝟙 (M.obj s.obj)) m u r

/-- An $R\mathcal{C}$-module $M$ is $S$-generated for $S \subseteq \mathcal{C}$ if
$\rho_M \colon \bigoplus_{s \in S} M(s)[\mathrm{Mor}_{\mathcal{C}}(s, -)] \to M$ is an
epimorphism. -/
def IsSGenerated (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) : Prop := Epi (rhoMod S M)

theorem isSGenerated_def (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    IsSGenerated S M ↔ Epi (rhoMod S M) := Iff.rfl

@[simp, grind =] theorem isSGenerated_iff (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    IsSGenerated S M ↔ Epi (rhoMod S M) := Iff.rfl

private noncomputable def sigmaFactorMod (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    (∐ fun s : ObjectProperty.FullSubcategory (· ∈ S) ↦ tensorMorMod M s.obj) ⟶
      (indMod R (ObjectProperty.ι (· ∈ S))).obj
        ((resMod R (ObjectProperty.ι (· ∈ S))).obj M) :=
  Sigma.desc fun s ↦
    (tensorMorModHomEquiv M s.obj _).symm
      (((indResAdjunction R (ObjectProperty.ι (· ∈ S))).unit.app
        ((resMod R (ObjectProperty.ι (· ∈ S))).obj M)).app s)

private theorem sigmaFactorMod_comp_canonicalMu (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    sigmaFactorMod S M ≫ canonicalMu (ObjectProperty.ι (· ∈ S)) M = rhoMod S M := by
  refine Sigma.hom_ext _ _ fun s ↦ ?_
  rw [sigmaFactorMod, rhoMod, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc,
    tensorMorModHomEquiv_symm_comp]
  congr 1
  exact unit_app_app_canonicalMu_app (ObjectProperty.ι (· ∈ S)) M s

private instance instEpiSigmaFactorMod (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    Epi (sigmaFactorMod S M) := by
  refine ⟨fun {Z} g₁ g₂ hEq ↦ ?_⟩
  let adj := indResAdjunction R (ObjectProperty.ι (· ∈ S))
  apply (adj.homEquiv ((resMod R (ObjectProperty.ι (· ∈ S))).obj M) Z).injective
  ext s : 2
  have hs : Sigma.ι (fun s : ObjectProperty.FullSubcategory (· ∈ S) ↦ tensorMorMod M s.obj) s ≫
      sigmaFactorMod S M ≫ g₁ =
      Sigma.ι (fun s : ObjectProperty.FullSubcategory (· ∈ S) ↦ tensorMorMod M s.obj) s ≫
      sigmaFactorMod S M ≫ g₂ := by rw [hEq]
  rw [sigmaFactorMod, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc,
    tensorMorModHomEquiv_symm_comp, tensorMorModHomEquiv_symm_comp] at hs
  exact (tensorMorModHomEquiv M s.obj Z).symm.injective hs

/-- An $R\mathcal{C}$-module $M$ is $S$-generated if and only if the canonical counit morphism
$\mu_M \colon \mathrm{ind}_S\mathrm{res}_S M \to M$ is an epimorphism. -/
theorem isSGenerated_iff_epi_counit (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    IsSGenerated S M ↔ Epi (canonicalMu (ObjectProperty.ι (· ∈ S)) M) := by
  rw [IsSGenerated, ← sigmaFactorMod_comp_canonicalMu S M]
  exact ⟨fun _ ↦ epi_of_epi (sigmaFactorMod S M) _, fun _ ↦ epi_comp _ _⟩

/-- Over a poset $\mathcal{C}$, an $R\mathcal{C}$-module $M$ is $S$-generated if and only if the
subposet counit morphism `canonicalMuSubposet S M` is an epimorphism. -/
theorem isSGenerated_iff_epi_subposetCounit {P : Type v} [PartialOrder P]
    (S : Set P) (M : P ⥤ ModuleCat.{max v u} R) :
    IsSGenerated S M ↔ Epi (canonicalMuSubposet S M) := by
  rw [isSGenerated_iff_epi_counit, ← indSubposetIsoIndFullSubcategory_hom_canonicalMu]
  exact ⟨fun _ ↦ epi_comp _ _, fun _ ↦ epi_of_epi (indSubposetIsoIndFullSubcategory S M).hom _⟩

theorem IsSGenerated.of_epi {S : Set C} {M N : C ⥤ ModuleCat.{max v u} R}
    (hM : IsSGenerated S M) (p : M ⟶ N) [Epi p] : IsSGenerated S N := by
  rw [isSGenerated_iff_epi_counit] at hM ⊢
  have hepi : Epi (canonicalMu (ObjectProperty.ι (· ∈ S)) M ≫ p) := epi_comp _ _
  rw [← canonicalMu_naturality (ObjectProperty.ι (· ∈ S)) p] at hepi
  exact epi_of_epi ((indMod R (ObjectProperty.ι (· ∈ S))).map
    ((resMod R (ObjectProperty.ι (· ∈ S))).map p)) _

theorem IsSGenerated.of_iso {S : Set C} {M₁ M₂ : C ⥤ ModuleCat.{max v u} R}
    (e : M₁ ≅ M₂) (h : IsSGenerated S M₁) : IsSGenerated S M₂ := h.of_epi e.hom

theorem isSGenerated_iff_of_iso {S : Set C} {M₁ M₂ : C ⥤ ModuleCat.{max v u} R} (e : M₁ ≅ M₂) :
    IsSGenerated S M₁ ↔ IsSGenerated S M₂ :=
  ⟨IsSGenerated.of_iso e, IsSGenerated.of_iso e.symm⟩

theorem isSGenerated_of_isZero (S : Set C) {M : C ⥤ ModuleCat.{max v u} R}
    (h : Limits.IsZero M) : IsSGenerated S M := ⟨fun g₁ g₂ _ ↦ h.eq_of_src g₁ g₂⟩

/-- Every free representable module $R[\mathrm{Mor}_{\mathcal{C}}(s, -)]$ with $s \in S$ is
$S$-generated. -/
theorem isSGenerated_freeMorMod_of_mem {S : Set C} {s : C} (hs : s ∈ S) :
    IsSGenerated S (freeMorMod R s) := by
  refine ⟨fun {Z} g₁ g₂ hEq ↦ freeMorModHomEquiv.injective ?_⟩
  let s₀ : ObjectProperty.FullSubcategory (· ∈ S) := ⟨s, hs⟩
  have h := ConcreteCategory.congr_hom (congr_app hEq s)
    ((Sigma.ι (fun t : ObjectProperty.FullSubcategory (· ∈ S) ↦
      tensorMorMod (freeMorMod R s) t.obj) s₀).app s
      (freeMorGen R s ⊗ₜ[R] Finsupp.single (𝟙 s) (1 : R)))
  rw [NatTrans.comp_app, ModuleCat.comp_apply, NatTrans.comp_app, ModuleCat.comp_apply,
    rhoMod_ι_app_tmul_single, one_smul, CategoryTheory.Functor.map_id] at h
  exact h

/-- Closure of $S$-generation under indexed coproducts. -/
theorem isSGenerated_sigma {S : Set C} {J : Type*} (f : J → (C ⥤ ModuleCat.{max v u} R))
    [HasCoproduct f] (h : ∀ j : J, IsSGenerated S (f j)) : IsSGenerated S (∐ f) := by
  rw [isSGenerated_iff_epi_counit]
  refine ⟨fun {Z} g₁ g₂ hEq ↦ Sigma.hom_ext _ _ fun j ↦ ?_⟩
  have hj : Epi (canonicalMu (ObjectProperty.ι (· ∈ S)) (f j)) :=
    (isSGenerated_iff_epi_counit S (f j)).mp (h j)
  rw [← cancel_epi (canonicalMu (ObjectProperty.ι (· ∈ S)) (f j)),
    ← Category.assoc, ← canonicalMu_naturality, Category.assoc, hEq,
    ← Category.assoc, canonicalMu_naturality, Category.assoc]

/-- Closure of $S$-generation under biproducts. -/
theorem isSGenerated_biproduct {S : Set C} {J : Type*} (f : J → (C ⥤ ModuleCat.{max v u} R))
    [HasBiproduct f] (h : ∀ j : J, IsSGenerated S (f j)) : IsSGenerated S (⨁ f) := by
  rw [isSGenerated_iff_epi_counit]
  refine ⟨fun {Z} g₁ g₂ hEq ↦ biproduct.hom_ext' _ _ fun j ↦ ?_⟩
  have hj : Epi (canonicalMu (ObjectProperty.ι (· ∈ S)) (f j)) :=
    (isSGenerated_iff_epi_counit S (f j)).mp (h j)
  rw [← cancel_epi (canonicalMu (ObjectProperty.ι (· ∈ S)) (f j)),
    ← Category.assoc, ← canonicalMu_naturality, Category.assoc, hEq,
    ← Category.assoc, canonicalMu_naturality, Category.assoc]

theorem IsSGenerated.mono {S₁ S₂ : Set C} {M : C ⥤ ModuleCat.{max v u} R}
    (hSub : S₁ ⊆ S₂) (hM : IsSGenerated S₁ M) : IsSGenerated S₂ M := by
  rw [IsSGenerated] at hM ⊢
  let liftCoprod :
      (∐ fun s : ObjectProperty.FullSubcategory (· ∈ S₁) ↦ tensorMorMod M s.obj) ⟶
      (∐ fun s : ObjectProperty.FullSubcategory (· ∈ S₂) ↦ tensorMorMod M s.obj) :=
    Sigma.desc fun s ↦
      Sigma.ι (fun t : ObjectProperty.FullSubcategory (· ∈ S₂) ↦ tensorMorMod M t.obj)
        ⟨s.obj, hSub s.property⟩
  have hfac : liftCoprod ≫ rhoMod S₂ M = rhoMod S₁ M :=
    Sigma.hom_ext _ _ fun s ↦ by simp [liftCoprod, rhoMod]
  rw [← hfac] at hM
  exact epi_of_epi liftCoprod _

/-- Following Djament, an $R\mathcal{C}$-module $M$ is $S$-presented if $M$ is $S$-generated and
for every short exact sequence $0 \to L \to N \to M \to 0$ with $N$ $S$-generated, $L$ is also
$S$-generated. -/
def IsSPresented (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) : Prop :=
  IsSGenerated S M ∧
    ∀ ⦃L N : C ⥤ ModuleCat.{max v u} R⦄ (f : L ⟶ N) (g : N ⟶ M) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact → IsSGenerated S N → IsSGenerated S L

theorem isSPresented_def (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    IsSPresented S M ↔ IsSGenerated S M ∧
      ∀ ⦃L N : C ⥤ ModuleCat.{max v u} R⦄ (f : L ⟶ N) (g : N ⟶ M) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact → IsSGenerated S N → IsSGenerated S L := Iff.rfl

@[simp, grind =] theorem isSPresented_iff (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    IsSPresented S M ↔ IsSGenerated S M ∧
      ∀ ⦃L N : C ⥤ ModuleCat.{max v u} R⦄ (f : L ⟶ N) (g : N ⟶ M) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact → IsSGenerated S N → IsSGenerated S L := Iff.rfl

private theorem exact_res_ind_of_shortExact (S : Set C)
    {L N M : C ⥤ ModuleCat.{max v u} R} {f : L ⟶ N} {g : N ⟶ M} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) :
    ((ShortComplex.mk f g w).map
      (resMod R (ObjectProperty.ι (· ∈ S)) ⋙ indMod R (ObjectProperty.ι (· ∈ S)))).Exact := by
  let ι := ObjectProperty.ι (· ∈ S)
  have hResColim : PreservesColimit (parallelPair f 0) (resMod R ι) :=
    ⟨fun {c} hc ↦ ⟨evaluationJointlyReflectsColimits _ fun s ↦
      isColimitOfPreserves ((evaluation C (ModuleCat.{max v u} R)).obj (ι.obj s)) hc⟩⟩
  have hIndColim :
      PreservesColimit (parallelPair ((ShortComplex.mk f g w).map (resMod R ι)).f 0)
        (indMod R ι) :=
    (indResAdjunction R ι).leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
  have : (resMod R ι).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  have hT_exact : ((ShortComplex.mk f g w).map (resMod R ι)).Exact :=
    ShortComplex.Exact.map_of_epi_of_preservesCokernel hS.exact (resMod R ι) hS.epi_g hResColim
  have hT_epi : Epi ((ShortComplex.mk f g w).map (resMod R ι)).g := by
    rw [NatTrans.epi_iff_epi_app]
    intro s; have := hS.epi_g; change Epi (g.app (ι.obj s)); infer_instance
  exact ShortComplex.Exact.map_of_epi_of_preservesCokernel hT_exact (indMod R ι) hT_epi hIndColim

/-- Djament's characterization of $S$-presented modules: an $R\mathcal{C}$-module $M$ is
$S$-presented if and only if the canonical counit morphism $\mu_M \colon
\mathrm{ind}_S\mathrm{res}_S M \to M$ is an isomorphism. -/
theorem isSPresented_iff_isIso_counit (S : Set C) (M : C ⥤ ModuleCat.{max v u} R) :
    IsSPresented S M ↔ IsIso (canonicalMu (ObjectProperty.ι (· ∈ S)) M) := by
  let ι := ObjectProperty.ι (· ∈ S)
  let F := resMod R ι ⋙ indMod R ι
  constructor
  · rintro ⟨hGenM, hPres⟩
    have hEpiM : Epi (canonicalMu ι M) := (isSGenerated_iff_epi_counit S M).mp hGenM
    let K := kernel (canonicalMu ι M)
    let iK : K ⟶ F.obj M := kernel.ι (canonicalMu ι M)
    have hShort : (ShortComplex.mk iK (canonicalMu ι M) (kernel.condition _)).ShortExact :=
      { exact := ShortComplex.kernelSequence_exact (canonicalMu ι M)
        mono_f := inferInstance, epi_g := hEpiM }
    have hGenFM : IsSGenerated S (F.obj M) := by
      rw [isSGenerated_iff_epi_counit]
      change Epi (canonicalMu ι ((indMod R ι).obj ((resMod R ι).obj M))); infer_instance
    have hEpiK : Epi (canonicalMu ι K) :=
      (isSGenerated_iff_epi_counit S K).mp (hPres iK _ (kernel.condition _) hShort hGenFM)
    have hZeroResK : Limits.IsZero ((resMod R ι).obj K) := by
      rw [Limits.IsZero.iff_id_eq_zero]; ext s : 2
      have hiso' : IsIso ((canonicalMu ι M).app (ι.obj s)) :=
        (inferInstance : IsIso (((resMod R ι).map (canonicalMu ι M)).app s))
      have hiK0 : iK.app (ι.obj s) = 0 := by
        rw [← cancel_mono ((canonicalMu ι M).app (ι.obj s)), zero_comp]
        exact congr_app (kernel.condition (canonicalMu ι M)) (ι.obj s)
      rw [← cancel_mono (iK.app (ι.obj s)), hiK0, comp_zero, comp_zero]
    have hZeroK : Limits.IsZero K := by
      rw [Limits.IsZero.iff_id_eq_zero, ← cancel_epi (canonicalMu ι K), Category.comp_id, comp_zero]
      exact ((indMod R ι).map_isZero hZeroResK).eq_of_src _ _
    have : Mono (canonicalMu ι M) :=
      (ShortComplex.kernelSequence_exact (canonicalMu ι M)).mono_g (hZeroK.eq_of_src _ _)
    exact isIso_of_mono_of_epi (canonicalMu ι M)
  · intro hIsoM
    refine ⟨(isSGenerated_iff_epi_counit S M).mpr inferInstance, fun L N f g w hS hGenN ↦ ?_⟩
    rw [isSGenerated_iff_epi_counit, NatTrans.epi_iff_epi_app]; intro c
    rw [ModuleCat.epi_iff_surjective]; intro x
    let ev := (evaluation C (ModuleCat.{max v u} R)).obj c
    have hEpiN : Epi (canonicalMu ι N) := (isSGenerated_iff_epi_counit S N).mp hGenN
    obtain ⟨y, hy⟩ := ((ModuleCat.epi_iff_surjective ((canonicalMu ι N).app c)).mp inferInstance)
      (f.app c x)
    have hExF : (((ShortComplex.mk f g w).map F).map ev).Exact :=
      (exact_res_ind_of_shortExact S hS).map ev
    have hgy : (F.map g).app c y = 0 := by
      apply (ModuleCat.mono_iff_injective ((canonicalMu ι M).app c)).mp inferInstance
      have hval := ConcreteCategory.congr_hom (congr_app (canonicalMu_naturality ι g) c) y
      simp only [NatTrans.comp_app, ModuleCat.comp_apply] at hval
      rw [Functor.comp_map, hval, hy, ← ModuleCat.comp_apply, ← NatTrans.comp_app, w,
        NatTrans.app_zero, map_zero]; rfl
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp hExF y hgy
    refine ⟨z, ?_⟩
    have : Mono (f.app c) := by have := hS.mono_f; infer_instance
    apply (ModuleCat.mono_iff_injective (f.app c)).mp inferInstance
    have hvalL := ConcreteCategory.congr_hom (congr_app (canonicalMu_naturality ι f) c) z
    simp only [NatTrans.comp_app, ModuleCat.comp_apply] at hvalL
    change ((indMod R ι).map ((resMod R ι).map f)).app c z = y at hz
    rw [← hvalL, hz, hy]

/-- Over a poset $\mathcal{C}$, an $R\mathcal{C}$-module $M$ is $S$-presented if and only if the
subposet counit morphism `canonicalMuSubposet S M` is an isomorphism. -/
theorem isSPresented_iff_isIso_subposetCounit {P : Type v} [PartialOrder P]
    (S : Set P) (M : P ⥤ ModuleCat.{max v u} R) :
    IsSPresented S M ↔ IsIso (canonicalMuSubposet S M) := by
  rw [isSPresented_iff_isIso_counit, ← indSubposetIsoIndFullSubcategory_hom_canonicalMu]
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  have h : IsIso ((indSubposetIsoIndFullSubcategory S M).inv ≫
      ((indSubposetIsoIndFullSubcategory S M).hom ≫
        canonicalMu (ObjectProperty.ι (· ∈ S)) M)) := inferInstance
  rwa [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h

theorem IsSPresented.of_iso {S : Set C} {M₁ M₂ : C ⥤ ModuleCat.{max v u} R}
    (e : M₁ ≅ M₂) (h : IsSPresented S M₁) : IsSPresented S M₂ := by
  rw [isSPresented_iff_isIso_counit] at h ⊢
  have hcomm := canonicalMu_naturality (ObjectProperty.ι (· ∈ S)) e.hom
  have : IsIso (canonicalMu (ObjectProperty.ι (· ∈ S)) M₁ ≫ e.hom) := inferInstance
  exact IsIso.of_isIso_fac_left hcomm

theorem isSPresented_iff_of_iso {S : Set C} {M₁ M₂ : C ⥤ ModuleCat.{max v u} R} (e : M₁ ≅ M₂) :
    IsSPresented S M₁ ↔ IsSPresented S M₂ :=
  ⟨IsSPresented.of_iso e, IsSPresented.of_iso e.symm⟩

theorem isSPresented_of_isZero (S : Set C) {M : C ⥤ ModuleCat.{max v u} R}
    (h : Limits.IsZero M) : IsSPresented S M := by
  rw [isSPresented_iff_isIso_counit]
  let ι := ObjectProperty.ι (· ∈ S)
  have hRes : Limits.IsZero ((resMod R ι).obj M) := by
    rw [Limits.IsZero.iff_id_eq_zero]; ext s : 2
    simpa using congr_app ((Limits.IsZero.iff_id_eq_zero M).mp h) (ι.obj s)
  exact ⟨0, ((indMod R ι).map_isZero hRes).eq_of_src _ _, h.eq_of_src _ _⟩

/-- Every free representable module $R[\mathrm{Mor}_{\mathcal{C}}(s, -)]$ with $s \in S$ is
$S$-presented. -/
theorem isSPresented_freeMorMod_of_mem {S : Set C} {s : C} (hs : s ∈ S) :
    IsSPresented S (freeMorMod R s) := by
  rw [isSPresented_iff_isIso_counit]
  let ι := ObjectProperty.ι (· ∈ S)
  let adj := indResAdjunction R ι
  let s₀ : ObjectProperty.FullSubcategory (· ∈ S) := ⟨s, hs⟩
  refine (Adjunction.isIso_counit_app_iff_mem_essImage adj).mpr ⟨freeMorMod R s₀, ⟨?_⟩⟩
  let u : freeMorMod R s₀ ⟶ (resMod R ι).obj (freeMorMod R s) :=
    freeMorModHomEquiv.symm (freeMorGen R s)
  let toHom : (indMod R ι).obj (freeMorMod R s₀) ⟶ freeMorMod R s :=
    (adj.homEquiv (freeMorMod R s₀) (freeMorMod R s)).symm u
  let invHom : freeMorMod R s ⟶ (indMod R ι).obj (freeMorMod R s₀) :=
    freeMorModHomEquiv.symm ((adj.unit.app (freeMorMod R s₀)).app s₀ (freeMorGen R s₀))
  refine { hom := toHom, inv := invHom, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (adj.homEquiv (freeMorMod R s₀) _).injective
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
    refine freeMorMod_hom_ext ?_
    simp only [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, Functor.comp_obj,
      NatTrans.comp_app, Category.comp_id, ModuleCat.comp_apply]
    have hu : u.app s₀ (freeMorGen R s₀) = freeMorGen R s := freeMorDesc_app_freeMorGen _
    rw [hu, resMod_map_app]
    exact freeMorDesc_app_freeMorGen _
  · refine freeMorMod_hom_ext ?_
    rw [NatTrans.comp_app, ModuleCat.comp_apply, NatTrans.id_app, ModuleCat.id_apply]
    have hinv : invHom.app s (freeMorGen R s) =
        (adj.unit.app (freeMorMod R s₀)).app s₀ (freeMorGen R s₀) :=
      freeMorDesc_app_freeMorGen _
    rw [hinv]
    have h₁ := ConcreteCategory.congr_hom
      (congr_app ((adj.homEquiv _ _).apply_symm_apply u) s₀) (freeMorGen R s₀)
    rw [Adjunction.homEquiv_unit, NatTrans.comp_app, ModuleCat.comp_apply, resMod_map_app] at h₁
    exact h₁.trans (freeMorDesc_app_freeMorGen _)

end SPresented

end Papers.arxiv_2301_08538
