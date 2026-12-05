module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JuAe Song, "$\boldsymbol{T}$-algebra
   homomorphisms between rational function semifields of tropical curves", arXiv:2304.03508,
   https://arxiv.org/abs/2304.03508. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03508.PullbackEquality
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Isomorphism of Tropical Curve Categories

This module formalizes Corollary 1.2 of JuAe Song, *$\boldsymbol{T}$-algebra
homomorphisms between rational function semifields of tropical curves* (`arXiv:2304.03508`):
the category $\mathscr{C}$ of tropical curves with injective $\boldsymbol{T}$-algebra
homomorphisms $\mathrm{Rat}(\Gamma_1) \hookrightarrow \mathrm{Rat}(\Gamma_2)$ is strictly
isomorphic to the category $\mathscr{D}$ of tropical curves with surjective morphisms
$\Gamma_2 \twoheadrightarrow \Gamma_1$.

## Main declarations

- `InjectiveRatHom`, `SurjectiveMorphism`: Morphism structures for $\mathscr{C}$ and $\mathscr{D}$.
- `maxPrime_pullback`, `constructedMorphism_pullback`, `constructedMorphism_comp`: Fiber
  characterization of pullback homomorphisms, left-inverse identity
  $\varphi(\varphi^*) = \varphi$, and functoriality on composites.
- `TropicalRatCat`, `TropicalSurjCat`: The categories $\mathscr{C}$ and $\mathscr{D}$.
- `ratToSurjFunctor`, `surjToRatFunctor`: Mutually inverse functors between $\mathscr{C}$ and
  $\mathscr{D}$.
- `ratToSurjFunctor_comp_surjToRatFunctor`, `surjToRatFunctor_comp_ratToSurjFunctor`: Strict
  composition-to-identity theorems.
- `tropicalCurvesCategoryIso`, `tropicalCurvesCategory_isIsomorphic`: Corollary 1.2,
  establishing `Cat.of TropicalRatCat ≅ Cat.of TropicalSurjCat`.

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - Corollary 1.2: `TropicalRatCat`, `TropicalSurjCat`, `ratToSurjFunctor`,
    `surjToRatFunctor`, `tropicalCurvesCategoryIso`, `tropicalCurvesCategory_isIsomorphic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03508

open CategoryTheory MaxTropical

universe u v

/-! ### 1. Morphism Structures -/

section MorphismStructures

/-- An injective $\boldsymbol{T}$-algebra homomorphism
$\mathrm{Rat}(\Gamma_1) \hookrightarrow \mathrm{Rat}(\Gamma_2)$ between rational function
semifields of tropical curves. -/
@[ext] structure InjectiveRatHom (Γ₁ Γ₂ : TropicalCurve.{u}) : Type u where
  /-- The underlying $\boldsymbol{T}$-algebra homomorphism. -/
  toAlgHom : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂
  /-- Injectivity of the underlying homomorphism. -/
  injective : Function.Injective toAlgHom

/-- The identity injective $\boldsymbol{T}$-algebra homomorphism on $\mathrm{Rat}(\Gamma)$. -/
noncomputable def InjectiveRatHom.id (Γ : TropicalCurve.{u}) : InjectiveRatHom Γ Γ where
  toAlgHom := AlgHom.id TropicalSemifield (Rat Γ)
  injective := Function.injective_id

@[simp] lemma InjectiveRatHom.id_toAlgHom (Γ : TropicalCurve.{u}) :
    (InjectiveRatHom.id Γ).toAlgHom = AlgHom.id TropicalSemifield (Rat Γ) := by
  rfl

/-- Composition of injective $\boldsymbol{T}$-algebra homomorphisms between rational function
semifields. -/
noncomputable def InjectiveRatHom.comp {Γ₁ Γ₂ Γ₃ : TropicalCurve.{u}}
    (ψ₂ : InjectiveRatHom Γ₂ Γ₃) (ψ₁ : InjectiveRatHom Γ₁ Γ₂) :
    InjectiveRatHom Γ₁ Γ₃ where
  toAlgHom := ψ₂.toAlgHom.comp ψ₁.toAlgHom
  injective := ψ₂.injective.comp ψ₁.injective

@[simp] lemma InjectiveRatHom.comp_toAlgHom {Γ₁ Γ₂ Γ₃ : TropicalCurve.{u}}
    (ψ₂ : InjectiveRatHom Γ₂ Γ₃) (ψ₁ : InjectiveRatHom Γ₁ Γ₂) :
    (ψ₂.comp ψ₁).toAlgHom = ψ₂.toAlgHom.comp ψ₁.toAlgHom := by
  rfl

/-- A surjective morphism $\Gamma_2 \twoheadrightarrow \Gamma_1$ between tropical curves. -/
@[ext] structure SurjectiveMorphism (Γ₂ Γ₁ : TropicalCurve.{u}) : Type u where
  /-- The underlying tropical curve morphism. -/
  toMorphism : TropicalCurve.Morphism Γ₂ Γ₁
  /-- Surjectivity of the underlying map on extended points. -/
  surjective : Function.Surjective toMorphism

/-- The identity surjective morphism on a tropical curve $\Gamma$. -/
noncomputable def SurjectiveMorphism.id (Γ : TropicalCurve.{u}) : SurjectiveMorphism Γ Γ where
  toMorphism := TropicalCurve.Morphism.id Γ
  surjective := Function.surjective_id

@[simp] lemma SurjectiveMorphism.id_toMorphism (Γ : TropicalCurve.{u}) :
    (SurjectiveMorphism.id Γ).toMorphism = TropicalCurve.Morphism.id Γ := by
  rfl

end MorphismStructures

/-! ### 2. Fiber Characterization, Pullback Inverse, and Surjective Composition -/

section PullbackInverse

/-- General fiber characterization: if a $\boldsymbol{T}$-algebra homomorphism `ψ` acts on
evaluations as precomposition with `g`, then `x' ∈ maxPrime ψ x ↔ g x' = x`. -/
private lemma mem_maxPrime_iff_of_eval_eq
    {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (g : Γ₂.ExtPoint → Γ₁.ExtPoint)
    (heval : ∀ (f : Rat Γ₁) (x' : Γ₂.ExtPoint), (ψ f).eval x' = f.eval (g x'))
    (x : Γ₁.ExtPoint) (x' : Γ₂.ExtPoint) :
    x' ∈ maxPrime ψ x ↔ g x' = x := by
  cases x with
  | finite p =>
    rw [maxPrime_finite, mem_maxPrimeFinite_iff, heval]
    cases hg : g x' with
    | finite q =>
      rw [eval_cfPointInf_finite, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
        neg_eq_zero, dist_eq_zero]
      constructor
      · intro hpq; exact congrArg TropicalCurve.ExtPoint.finite hpq.symm
      · intro h; injection h with hqp; exact hqp.symm
    | infty r =>
      rw [eval_cfPointInf_infty]
      simp
  | infty r =>
    rw [maxPrime_infty, mem_maxPrimeInfty_iff_one, heval,
      Rat.eval_inv _ _ (cfRayComplement_ne_zero Γ₁ r 1 zero_lt_one)]
    cases hg : g x' with
    | finite q =>
      have hne : -((cfRayComplement Γ₁ r 1 zero_lt_one).eval (.finite q)) ≠ ⊤ := by
        cases q with
        | vertex v =>
          rw [eval_cfRayComplement_vertex, neg_zero]
          exact EReal.zero_ne_top
        | edge e t =>
          rw [eval_cfRayComplement_edge, neg_zero]
          exact EReal.zero_ne_top
        | ray r' t =>
          by_cases hrr' : r' = r
          · subst hrr'
            rw [eval_cfRayComplement_ray_self, ← EReal.coe_neg]
            exact EReal.coe_ne_top _
          · rw [eval_cfRayComplement_ray_of_ne Γ₁ hrr', neg_zero]
            exact EReal.zero_ne_top
      exact ⟨fun h ↦ absurd h hne, fun h ↦ by cases h⟩
    | infty r' =>
      by_cases hrr' : r' = r
      · subst hrr'
        rw [eval_cfRayComplement_infty_self]
        simp
      · rw [eval_cfRayComplement_infty_of_ne Γ₁ hrr', neg_zero]
        constructor
        · intro h; exact absurd h EReal.zero_ne_top
        · intro h; injection h with h'; exact absurd h' hrr'

/-- The fiber set `maxPrime φ.pullback x` of the pullback along a morphism `φ` equals the
preimage `{x' | φ x' = x}`. -/
theorem maxPrime_pullback
    {Γ₂ : TropicalCurve.{u}} {Γ₁ : TropicalCurve.{v}}
    (φ : TropicalCurve.Morphism Γ₂ Γ₁) (x : Γ₁.ExtPoint) (x' : Γ₂.ExtPoint) :
    x' ∈ maxPrime φ.pullback x ↔ φ x' = x :=
  mem_maxPrime_iff_of_eval_eq φ.pullback φ (fun f y ↦ φ.eval_pullback f y) x x'

/-- Left-inverse identity: applying `constructedMorphism` to the pullback of a surjective
morphism recovers the original morphism. -/
theorem constructedMorphism_pullback
    {Γ₂ : TropicalCurve.{u}} {Γ₁ : TropicalCurve.{v}}
    (φ : TropicalCurve.Morphism Γ₂ Γ₁) (hsurj : Function.Surjective φ) :
    constructedMorphism φ.pullback
      (TropicalCurve.pullback_injective_of_surjective φ hsurj) = φ := by
  ext x'
  rw [constructedMorphism_apply]
  exact constructedFun_eq_of_mem_maxPrime φ.pullback
    (TropicalCurve.pullback_injective_of_surjective φ hsurj)
    ((maxPrime_pullback φ (φ x') x').mpr rfl)

private lemma pullback_comp_injective {Γ₁ Γ₂ Γ₃ : TropicalCurve.{u}}
    (φ₁ : SurjectiveMorphism Γ₂ Γ₁) (φ₂ : SurjectiveMorphism Γ₃ Γ₂) :
    Function.Injective (φ₂.toMorphism.pullback.comp φ₁.toMorphism.pullback) :=
  (TropicalCurve.pullback_injective_of_surjective φ₂.toMorphism φ₂.surjective).comp
    (TropicalCurve.pullback_injective_of_surjective φ₁.toMorphism φ₁.surjective)

/-- Composition of surjective morphisms $\Gamma_3 \twoheadrightarrow \Gamma_2 \twoheadrightarrow
\Gamma_1$, constructed as the morphism associated with the composite pullback
$\varphi_2^* \circ \varphi_1^*$. -/
noncomputable def SurjectiveMorphism.comp {Γ₁ Γ₂ Γ₃ : TropicalCurve.{u}}
    (φ₁ : SurjectiveMorphism Γ₂ Γ₁) (φ₂ : SurjectiveMorphism Γ₃ Γ₂) :
    SurjectiveMorphism Γ₃ Γ₁ where
  toMorphism := constructedMorphism
    (φ₂.toMorphism.pullback.comp φ₁.toMorphism.pullback)
    (pullback_comp_injective φ₁ φ₂)
  surjective := surjective_constructedFun
    (φ₂.toMorphism.pullback.comp φ₁.toMorphism.pullback)
    (pullback_comp_injective φ₁ φ₂)

@[simp] theorem SurjectiveMorphism.comp_apply {Γ₁ Γ₂ Γ₃ : TropicalCurve.{u}}
    (φ₁ : SurjectiveMorphism Γ₂ Γ₁) (φ₂ : SurjectiveMorphism Γ₃ Γ₂) (x : Γ₃.ExtPoint) :
    (φ₁.comp φ₂).toMorphism x = φ₁.toMorphism (φ₂.toMorphism x) := by
  dsimp only [SurjectiveMorphism.comp]
  rw [constructedMorphism_apply (φ₂.toMorphism.pullback.comp φ₁.toMorphism.pullback)
    (pullback_comp_injective φ₁ φ₂)]
  refine constructedFun_eq_of_mem_maxPrime _ _ ?_
  exact (mem_maxPrime_iff_of_eval_eq
    (φ₂.toMorphism.pullback.comp φ₁.toMorphism.pullback)
    (fun y ↦ φ₁.toMorphism (φ₂.toMorphism y))
    (fun f y ↦ by
      simp only [AlgHom.comp_apply, TropicalCurve.Morphism.eval_pullback])
    (φ₁.toMorphism (φ₂.toMorphism x)) x).mpr rfl

@[simp] theorem SurjectiveMorphism.comp_pullback {Γ₁ Γ₂ Γ₃ : TropicalCurve.{u}}
    (φ₁ : SurjectiveMorphism Γ₂ Γ₁) (φ₂ : SurjectiveMorphism Γ₃ Γ₂) :
    (φ₁.comp φ₂).toMorphism.pullback =
      φ₂.toMorphism.pullback.comp φ₁.toMorphism.pullback := by
  apply AlgHom.ext; intro f
  apply Rat.ext_of_eval; intro x
  simp only [TropicalCurve.Morphism.eval_pullback, AlgHom.comp_apply,
    SurjectiveMorphism.comp_apply]

/-- Functoriality of `constructedMorphism` on composites of injective $\boldsymbol{T}$-algebra
homomorphisms. -/
theorem constructedMorphism_comp {Γ₁ Γ₂ Γ₃ : TropicalCurve.{u}}
    (ψ₁ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ₁ : Function.Injective ψ₁)
    (ψ₂ : Rat Γ₂ →ₐ[TropicalSemifield] Rat Γ₃) (hψ₂ : Function.Injective ψ₂) :
    constructedMorphism (ψ₂.comp ψ₁) (hψ₂.comp hψ₁) =
      (SurjectiveMorphism.comp
        ⟨constructedMorphism ψ₁ hψ₁, surjective_constructedFun ψ₁ hψ₁⟩
        ⟨constructedMorphism ψ₂ hψ₂, surjective_constructedFun ψ₂ hψ₂⟩).toMorphism := by
  have hψ₁₂ : Function.Injective (ψ₂.comp ψ₁) := hψ₂.comp hψ₁
  ext x
  rw [SurjectiveMorphism.comp_apply, constructedMorphism_apply (ψ₂.comp ψ₁) hψ₁₂,
    constructedMorphism_apply ψ₂ hψ₂, constructedMorphism_apply ψ₁ hψ₁]
  refine constructedFun_eq_of_mem_maxPrime (ψ₂.comp ψ₁) hψ₁₂ ?_
  have h1 := pullback_constructedMorphism ψ₁ hψ₁
  have h2 := pullback_constructedMorphism ψ₂ hψ₂
  refine (mem_maxPrime_iff_of_eval_eq (ψ₂.comp ψ₁)
    (fun y ↦ constructedFun ψ₁ hψ₁ (constructedFun ψ₂ hψ₂ y))
    (fun f y ↦ ?_) _ x).mpr rfl
  conv_lhs => rw [AlgHom.comp_apply, ← h2, ← h1]
  rw [TropicalCurve.Morphism.eval_pullback, TropicalCurve.Morphism.eval_pullback,
    constructedMorphism_apply, constructedMorphism_apply]

end PullbackInverse

/-! ### 3. Categories of Tropical Curves and Strict Isomorphism -/

section CategoryIsomorphism

/-- Objects of the category of tropical curves with injective $\boldsymbol{T}$-algebra
homomorphisms $\mathrm{Rat}(\Gamma_1) \hookrightarrow \mathrm{Rat}(\Gamma_2)$. -/
@[ext] structure TropicalRatCat : Type (u + 1) where
  /-- The underlying tropical curve. -/
  curve : TropicalCurve.{u}

noncomputable instance instCategoryTropicalRatCat :
    CategoryTheory.Category.{u, u + 1} TropicalRatCat.{u} where
  Hom X Y := InjectiveRatHom X.curve Y.curve
  id X := InjectiveRatHom.id X.curve
  comp f g := InjectiveRatHom.comp g f
  id_comp _ := by apply InjectiveRatHom.ext; ext; rfl
  comp_id _ := by apply InjectiveRatHom.ext; ext; rfl
  assoc _ _ _ := by apply InjectiveRatHom.ext; ext; rfl

/-- Objects of the category of tropical curves with surjective morphisms
$\Gamma_2 \twoheadrightarrow \Gamma_1$ as morphisms from $\Gamma_1$ to $\Gamma_2$. -/
@[ext] structure TropicalSurjCat : Type (u + 1) where
  /-- The underlying tropical curve. -/
  curve : TropicalCurve.{u}

noncomputable instance instCategoryTropicalSurjCat :
    CategoryTheory.Category.{u, u + 1} TropicalSurjCat.{u} where
  Hom X Y := SurjectiveMorphism Y.curve X.curve
  id X := SurjectiveMorphism.id X.curve
  comp f g := SurjectiveMorphism.comp f g
  id_comp f := by
    apply SurjectiveMorphism.ext; ext x
    rw [SurjectiveMorphism.comp_apply, SurjectiveMorphism.id_toMorphism]
    rfl
  comp_id f := by
    apply SurjectiveMorphism.ext; ext x
    rw [SurjectiveMorphism.comp_apply, SurjectiveMorphism.id_toMorphism]
    rfl
  assoc f g h := by
    apply SurjectiveMorphism.ext; ext x
    rw [SurjectiveMorphism.comp_apply, SurjectiveMorphism.comp_apply,
      SurjectiveMorphism.comp_apply, SurjectiveMorphism.comp_apply]

/-- Pullback of the identity tropical curve morphism is the identity $\boldsymbol{T}$-algebra
homomorphism. -/
private lemma pullback_id (Γ : TropicalCurve.{u}) :
    (TropicalCurve.Morphism.id Γ).pullback = AlgHom.id TropicalSemifield (Rat Γ) := by
  apply AlgHom.ext; intro f
  apply Rat.ext_of_eval; intro x
  rw [TropicalCurve.Morphism.eval_pullback]
  rfl

/-- The functor from `TropicalRatCat` to `TropicalSurjCat` sending a tropical curve to itself
and an injective $\boldsymbol{T}$-algebra homomorphism $\psi$ to its induced surjective
morphism $\varphi$. -/
@[expose] noncomputable def ratToSurjFunctor : TropicalRatCat.{u} ⥤ TropicalSurjCat.{u} where
  obj X := ⟨X.curve⟩
  map ψ := ⟨constructedMorphism ψ.toAlgHom ψ.injective,
    surjective_constructedFun ψ.toAlgHom ψ.injective⟩
  map_id X := by
    apply SurjectiveMorphism.ext; ext x
    have hid_inj : Function.Injective (AlgHom.id TropicalSemifield (Rat X.curve)) :=
      Function.injective_id
    change constructedMorphism (AlgHom.id TropicalSemifield (Rat X.curve)) hid_inj x =
      (TropicalCurve.Morphism.id X.curve) x
    rw [constructedMorphism_apply (AlgHom.id TropicalSemifield (Rat X.curve)) hid_inj]
    refine constructedFun_eq_of_mem_maxPrime _ _ ?_
    rw [← pullback_id X.curve]
    exact (maxPrime_pullback (TropicalCurve.Morphism.id X.curve) _ x).mpr rfl
  map_comp f g := by
    apply SurjectiveMorphism.ext; ext x
    change constructedMorphism (g.toAlgHom.comp f.toAlgHom) (g.injective.comp f.injective) x =
      (SurjectiveMorphism.comp
        ⟨constructedMorphism f.toAlgHom f.injective,
          surjective_constructedFun f.toAlgHom f.injective⟩
        ⟨constructedMorphism g.toAlgHom g.injective,
          surjective_constructedFun g.toAlgHom g.injective⟩).toMorphism x
    rw [constructedMorphism_comp f.toAlgHom f.injective g.toAlgHom g.injective]

@[simp] lemma ratToSurjFunctor_obj (X : TropicalRatCat.{u}) :
    ratToSurjFunctor.obj X = ⟨X.curve⟩ := by
  rfl

@[simp] lemma ratToSurjFunctor_map {X Y : TropicalRatCat.{u}} (ψ : X ⟶ Y) :
    ratToSurjFunctor.map ψ =
      ⟨constructedMorphism ψ.toAlgHom ψ.injective,
        surjective_constructedFun ψ.toAlgHom ψ.injective⟩ := by
  rfl

/-- The functor from `TropicalSurjCat` to `TropicalRatCat` sending a tropical curve to itself
and a surjective morphism $\varphi$ to its pullback $\varphi^*$. -/
@[expose] noncomputable def surjToRatFunctor : TropicalSurjCat.{u} ⥤ TropicalRatCat.{u} where
  obj X := ⟨X.curve⟩
  map φ := ⟨φ.toMorphism.pullback,
    TropicalCurve.pullback_injective_of_surjective φ.toMorphism φ.surjective⟩
  map_id X := by
    apply InjectiveRatHom.ext
    exact pullback_id X.curve
  map_comp f g := by
    apply InjectiveRatHom.ext
    exact SurjectiveMorphism.comp_pullback f g

@[simp] lemma surjToRatFunctor_obj (X : TropicalSurjCat.{u}) :
    surjToRatFunctor.obj X = ⟨X.curve⟩ := by
  rfl

@[simp] lemma surjToRatFunctor_map {X Y : TropicalSurjCat.{u}} (φ : X ⟶ Y) :
    surjToRatFunctor.map φ =
      ⟨φ.toMorphism.pullback,
        TropicalCurve.pullback_injective_of_surjective φ.toMorphism φ.surjective⟩ := by
  rfl

/-- The composite `ratToSurjFunctor ⋙ surjToRatFunctor` equals the identity functor on
`TropicalRatCat`. -/
theorem ratToSurjFunctor_comp_surjToRatFunctor :
    ratToSurjFunctor.{u} ⋙ surjToRatFunctor.{u} = 𝟭 TropicalRatCat.{u} := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun X Y ψ ↦ ?_)
  change (⟨(constructedMorphism ψ.toAlgHom ψ.injective).pullback, _⟩ : X ⟶ Y) = 𝟙 X ≫ ψ ≫ 𝟙 Y
  rw [Category.id_comp, Category.comp_id]
  apply InjectiveRatHom.ext
  exact pullback_constructedMorphism ψ.toAlgHom ψ.injective

/-- The composite `surjToRatFunctor ⋙ ratToSurjFunctor` equals the identity functor on
`TropicalSurjCat`. -/
theorem surjToRatFunctor_comp_ratToSurjFunctor :
    surjToRatFunctor.{u} ⋙ ratToSurjFunctor.{u} = 𝟭 TropicalSurjCat.{u} := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun X Y φ ↦ ?_)
  change (⟨constructedMorphism φ.toMorphism.pullback
      (TropicalCurve.pullback_injective_of_surjective φ.toMorphism φ.surjective), _⟩ : X ⟶ Y) =
    𝟙 X ≫ φ ≫ 𝟙 Y
  rw [Category.id_comp, Category.comp_id]
  apply SurjectiveMorphism.ext
  exact constructedMorphism_pullback φ.toMorphism φ.surjective

/-- Strict isomorphism between the category of tropical curves with injective
$\boldsymbol{T}$-algebra homomorphisms on rational function semifields and the category of
tropical curves with reversed surjective morphisms. -/
noncomputable def tropicalCurvesCategoryIso :
    CategoryTheory.Cat.of TropicalRatCat.{u} ≅ CategoryTheory.Cat.of TropicalSurjCat.{u} where
  hom := ratToSurjFunctor.toCatHom
  inv := surjToRatFunctor.toCatHom
  hom_inv_id := CategoryTheory.Cat.ext ratToSurjFunctor_comp_surjToRatFunctor
  inv_hom_id := CategoryTheory.Cat.ext surjToRatFunctor_comp_ratToSurjFunctor

@[simp] lemma tropicalCurvesCategoryIso_hom :
    tropicalCurvesCategoryIso.{u}.hom = ratToSurjFunctor.{u}.toCatHom := by
  rfl

@[simp] lemma tropicalCurvesCategoryIso_inv :
    tropicalCurvesCategoryIso.{u}.inv = surjToRatFunctor.{u}.toCatHom := by
  rfl

/-- The categories `TropicalRatCat` and `TropicalSurjCat` are isomorphic in `Cat`. -/
theorem tropicalCurvesCategory_isIsomorphic :
    CategoryTheory.IsIsomorphic
      (CategoryTheory.Cat.of TropicalRatCat.{u})
      (CategoryTheory.Cat.of TropicalSurjCat.{u}) :=
  ⟨tropicalCurvesCategoryIso⟩

end CategoryIsomorphism

end Papers.arxiv_2304_03508
