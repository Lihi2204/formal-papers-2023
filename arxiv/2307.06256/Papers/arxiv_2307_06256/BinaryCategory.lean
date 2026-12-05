module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel S. Gevorgyan, "Groups of Binary
   Operations and Binary $G$-Spaces", arXiv:2307.06256v1, https://arxiv.org/abs/2307.06256v1, DOI:
   https://doi.org/10.1016/j.topol.2015.12.024. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Category.TopCat.Basic
public import Papers.arxiv_2307_06256.BinaryActions

/-!
# The Category of Binary $G$-Spaces

This module formalizes the topological $G$-space category preliminaries from Section 1 (lines 70–83)
and Section 4 (*The Category of Binary $G$-Spaces*) of Pavel S. Gevorgyan, *Groups of Binary
Operations and Binary $G$-Spaces*, `arXiv:2307.06256v1`, under standard Lean axioms.

For a topological monoid (in particular, a topological group) `G`, a continuous map `f : X → Y`
between binary `G`-spaces `(X, α)` and `(Y, β)` is *bi-equivariant* (`BiEquivariantMap α β`) if
`f (α g t x) = β g (f t) (f x)` for all `g : G` and `t, x : X`. A bi-equivariant homeomorphism
(`BiEquivalence α β`) automatically has a bi-equivariant inverse (`BiEquivalence.symm`), and every
bi-equivariant map `f` induces a `G`-equivariant map `f.toSliceEquivariantMap t` between the slice
`G`-spaces `α.SliceSpace t` and `β.SliceSpace (f t)` for every `t : X`.

Bundling continuous `G`-spaces and equivariant maps yields the concrete category `GTopCat G`
($G\text{-}\mathrm{Top}$), while bundling binary `G`-spaces and bi-equivariant maps yields the
concrete category `BinaryGTopCat G` ($G\text{-}\mathrm{Top}^2$), whose isomorphisms correspond
bijectively to `EquivariantHomeomorph` and `BiEquivalence`, respectively. Equipping a topological
space with the trivial action (`TrivialGSpace`) and viewing a `G`-action as a first-variable-
independent binary action `g(x, x') = g • x'` (`BinaryAction.ofMulAction`) yields the chain of
fully faithful category embeddings `TopCat ⥤ GTopCat G ⥤ BinaryGTopCat G`. Conversely, assigning to
each binary `G`-space `(X, α)` the product space `α.DiagProd` ($X \times X$) with action
`g • (x, x') = (x, α g x x')` and to each bi-equivariant map `f` the product map
`(x, x') ↦ (f x, f x')` defines the covariant functor `BinaryGTopCat.diagProdFunctor` from
`BinaryGTopCat G` to `GTopCat G`.

## Main declarations

- `BiEquivariantMap`, `BiEquivariantMap.id`, `BiEquivariantMap.comp`: bundled continuous
  bi-equivariant maps between binary `G`-spaces with `FunLike`, `ContinuousMapClass`, and
  composition laws.
- `BiEquivalence`, `BiEquivalence.symm_map_act`, `BiEquivalence.symm`, `BiEquivalence.trans`:
  bi-equivariant homeomorphisms, bi-equivariance of the inverse map, and groupoid operations.
- `BiEquivariantMap.toSliceEquivariantMap`, `BiEquivalence.toSliceEquivariantHomeomorph`:
  induced equivariance on the slice `G`-actions `α_t` and `β_{f(t)}` for every `t : X`.
- `GTopCat`, `GTopCat.instCategory`, `GTopCat.instConcreteCategory`,
  `EquivariantHomeomorph.toGTopCatIso`, `CategoryTheory.Iso.toEquivariantHomeomorph`:
  the concrete category $G\text{-}\mathrm{Top}$ and its isomorphism correspondence.
- `BinaryGTopCat`, `BinaryGTopCat.instCategory`, `BinaryGTopCat.instConcreteCategory`,
  `BiEquivalence.toBinaryGTopCatIso`, `CategoryTheory.Iso.toBiEquivalence`:
  the concrete category $G\text{-}\mathrm{Top}^2$ and its isomorphism correspondence.
- `BinaryAction.ofMulAction`, `BinaryAction.equivariantMapEquivBiEquivariantMap`, `TrivialGSpace`,
  `GTopCat.fromTopCat`, `GTopCat.fromTopCatFullyFaithful`, `GTopCat.toBinaryGTopCat`,
  `GTopCat.toBinaryGTopCatFullyFaithful`, `GTopCat.topCatToBinaryGTopCatFullyFaithful`:
  the natural chain of fully faithful embeddings
  $\mathrm{Top} \subset G\text{-}\mathrm{Top} \subset G\text{-}\mathrm{Top}^2$.
- `BinaryAction.DiagProd`, `BinaryAction.diagProdHomeomorph`,
  `BinaryAction.instMulActionDiagProd`, `BinaryAction.instContinuousSMulDiagProd`,
  `BiEquivariantMap.diagProdEquivariantMap`, `BinaryGTopCat.diagProdFunctor`:
  the covariant product-action functor $G\text{-}\mathrm{Top}^2 \to G\text{-}\mathrm{Top}$.

## Source correspondence

Formalizes Section 1 and Section 4 of `arXiv:2307.06256v1` (compiled equation numbers):

- Section 1, $G$-spaces, equivariant maps, and $G\text{-}\mathrm{Top}$:
  `GTopCat`, `GTopCat.Hom`, `GTopCat.instCategory`, `GTopCat.instConcreteCategory`,
  `EquivariantHomeomorph.toGTopCatIso`, `CategoryTheory.Iso.toEquivariantHomeomorph`.
- Section 4, Definition 3 and bi-equivalences:
  `BiEquivariantMap`, `BiEquivariantMap.map_act`, `BiEquivalence`, `BiEquivalence.symm_map_act`,
  `BiEquivalence.symm`.
- Section 4, Theorem 8:
  `BinaryGTopCat`, `BinaryGTopCat.Hom`, `BinaryGTopCat.instCategory`,
  `BinaryGTopCat.instConcreteCategory`, `BiEquivalence.toBinaryGTopCatIso`,
  `CategoryTheory.Iso.toBiEquivalence`.
- Section 4, Proposition 5:
  `BiEquivariantMap.toSliceEquivariantMap`, `BiEquivalence.toSliceEquivariantHomeomorph`.
- Section 4, Eq. (19) and the chain
  $\mathrm{Top} \subset G\text{-}\mathrm{Top} \subset G\text{-}\mathrm{Top}^2$:
  `BinaryAction.ofMulAction`, `BinaryAction.map_ofMulAction_iff_map_smul`,
  `EquivariantMap.toBiEquivariantMap`, `BiEquivariantMap.toEquivariantMap`,
  `BinaryAction.equivariantMapEquivBiEquivariantMap`, `TrivialGSpace`, `GTopCat.fromTopCat`,
  `GTopCat.fromTopCatFullyFaithful`, `GTopCat.toBinaryGTopCat`,
  `GTopCat.toBinaryGTopCatFullyFaithful`, `GTopCat.topCatToBinaryGTopCatFullyFaithful`.
- Section 4, covariant functor $G\text{-}\mathrm{Top}^2 \to G\text{-}\mathrm{Top}$:
  `BinaryAction.DiagProd`, `BinaryAction.diagProdHomeomorph`,
  `BinaryAction.instMulActionDiagProd`, `BinaryAction.instContinuousSMulDiagProd`,
  `BiEquivariantMap.diagProdEquivariantMap`, `BinaryGTopCat.diagProdFunctor`.
-/

@[expose] public section

open CategoryTheory Topology

universe u v

namespace Papers.arxiv_2307_06256

/-! ### 1. Bi-equivariant maps and bi-equivalences -/

/-- A bundled continuous bi-equivariant map `f : X → Y` between binary `G`-spaces `(X, α)` and
`(Y, β)`, satisfying `f (α g t x) = β g (f t) (f x)` for all `g : G` and `t, x : X`. -/
structure BiEquivariantMap {G X Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y]
    (α : BinaryAction G X) (β : BinaryAction G Y) extends C(X, Y) where
  /-- Bi-equivariance of the underlying continuous map with respect to `α` and `β`. -/
  map_act' : ∀ (g : G) (t x : X),
    toContinuousMap (α g t x) = β g (toContinuousMap t) (toContinuousMap x)

namespace BiEquivariantMap

section Basic
variable {G X Y Z W : Type*} [Monoid G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
  {α : BinaryAction G X} {β : BinaryAction G Y} {γ : BinaryAction G Z} {δ : BinaryAction G W}

/-- `BiEquivariantMap α β` coerces to functions `X → Y` via its underlying `ContinuousMap`. -/
instance instFunLike : FunLike (BiEquivariantMap α β) X Y where
  coe f := f.toContinuousMap
  coe_injective f₁ f₂ h := by
    cases f₁; cases f₂; congr
    exact DFunLike.coe_injective h

/-- Every `BiEquivariantMap` belongs to `ContinuousMapClass`. -/
instance instContinuousMapClass : ContinuousMapClass (BiEquivariantMap α β) X Y where
  map_continuous f := f.toContinuousMap.continuous

/-- Pointwise extensionality for `BiEquivariantMap` (`BiEquivariantMap.ext_iff` is generated
alongside). -/
@[ext]
theorem ext {f₁ f₂ : BiEquivariantMap α β} (h : ∀ x, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Coercing `f.toContinuousMap` agrees with coercing `f` directly. -/
theorem coe_toContinuousMap (f : BiEquivariantMap α β) : ⇑f.toContinuousMap = ⇑f := rfl

@[simp, grind =]
theorem toContinuousMap_apply (f : BiEquivariantMap α β) (x : X) :
    f.toContinuousMap x = f x := rfl

@[simp, grind =]
theorem mk_apply (f : C(X, Y))
    (hf : ∀ (g : G) (t x : X), f (α g t x) = β g (f t) (f x)) (x : X) :
    (⟨f, hf⟩ : BiEquivariantMap α β) x = f x := rfl

/-- Continuity of a bundled `BiEquivariantMap`. -/
@[fun_prop]
protected theorem continuous (f : BiEquivariantMap α β) : Continuous f :=
  f.toContinuousMap.continuous

/-- Bi-equivariance of a bundled `BiEquivariantMap`. -/
@[simp, grind =]
theorem map_act (f : BiEquivariantMap α β) (g : G) (t x : X) :
    f (α g t x) = β g (f t) (f x) :=
  f.map_act' g t x

/-- The identity bi-equivariant continuous map on `(X, α)`. -/
protected def id (α : BinaryAction G X) : BiEquivariantMap α α where
  toContinuousMap := ContinuousMap.id X
  map_act' _ _ _ := rfl

/-- Definitional formula for `BiEquivariantMap.id`. -/
theorem id_def (α : BinaryAction G X) :
    BiEquivariantMap.id α = ⟨ContinuousMap.id X, fun _ _ _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem id_apply (α : BinaryAction G X) (x : X) : BiEquivariantMap.id α x = x := rfl

@[simp, grind =]
theorem toContinuousMap_id (α : BinaryAction G X) :
    (BiEquivariantMap.id α).toContinuousMap = ContinuousMap.id X := rfl

/-- Composition of bundled bi-equivariant continuous maps. -/
def comp (g : BiEquivariantMap β γ) (f : BiEquivariantMap α β) : BiEquivariantMap α γ where
  toContinuousMap := g.toContinuousMap.comp f.toContinuousMap
  map_act' k t x := by
    change g (f (α k t x)) = γ k (g (f t)) (g (f x))
    rw [f.map_act, g.map_act]

/-- Definitional underlying-function formula for `BiEquivariantMap.comp`. -/
theorem comp_def (g : BiEquivariantMap β γ) (f : BiEquivariantMap α β) :
    ⇑(g.comp f) = ⇑g ∘ ⇑f := rfl

@[simp, grind =]
theorem comp_apply (g : BiEquivariantMap β γ) (f : BiEquivariantMap α β) (x : X) :
    g.comp f x = g (f x) := rfl

@[simp, grind =]
theorem toContinuousMap_comp (g : BiEquivariantMap β γ) (f : BiEquivariantMap α β) :
    (g.comp f).toContinuousMap = g.toContinuousMap.comp f.toContinuousMap := rfl

@[simp, grind =]
theorem comp_id (f : BiEquivariantMap α β) : f.comp (BiEquivariantMap.id α) = f := by ext x; rfl

@[simp, grind =]
theorem id_comp (f : BiEquivariantMap α β) : (BiEquivariantMap.id β).comp f = f := by ext x; rfl

@[simp, grind =]
theorem comp_assoc (h : BiEquivariantMap γ δ) (g : BiEquivariantMap β γ)
    (f : BiEquivariantMap α β) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Basic

end BiEquivariantMap

/-- A bi-equivalence of binary `G`-spaces `(X, α)` and `(Y, β)`: a homeomorphism `X ≃ₜ Y` that is
bi-equivariant with respect to `α` and `β`. -/
structure BiEquivalence {G X Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y]
    (α : BinaryAction G X) (β : BinaryAction G Y) extends X ≃ₜ Y where
  /-- Bi-equivariance of the underlying homeomorphism with respect to `α` and `β`. -/
  map_act' : ∀ (g : G) (t x : X),
    toHomeomorph (α g t x) = β g (toHomeomorph t) (toHomeomorph x)

namespace BiEquivalence

section Basic
variable {G X Y Z : Type*} [Monoid G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {α : BinaryAction G X} {β : BinaryAction G Y} {γ : BinaryAction G Z}

/-- `BiEquivalence α β` is an `EquivLike` between `X` and `Y`. -/
instance instEquivLike : EquivLike (BiEquivalence α β) X Y where
  coe e := e.toHomeomorph
  inv e := e.toHomeomorph.symm
  left_inv e := e.toHomeomorph.left_inv
  right_inv e := e.toHomeomorph.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr
    exact DFunLike.coe_injective h

/-- Every `BiEquivalence` belongs to `ContinuousMapClass`. -/
instance instContinuousMapClass : ContinuousMapClass (BiEquivalence α β) X Y where
  map_continuous e := e.toHomeomorph.continuous

/-- Pointwise extensionality for `BiEquivalence` (`BiEquivalence.ext_iff` is generated
alongside). -/
@[ext]
theorem ext {e₁ e₂ : BiEquivalence α β} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercing `e.toHomeomorph` agrees with coercing `e` directly. -/
theorem coe_toHomeomorph (e : BiEquivalence α β) : ⇑e.toHomeomorph = ⇑e := rfl

@[simp, grind =]
theorem toHomeomorph_apply (e : BiEquivalence α β) (x : X) : e.toHomeomorph x = e x := rfl

@[simp, grind =]
theorem mk_apply (e : X ≃ₜ Y)
    (he : ∀ (g : G) (t x : X), e (α g t x) = β g (e t) (e x)) (x : X) :
    (⟨e, he⟩ : BiEquivalence α β) x = e x := rfl

/-- Continuity of a `BiEquivalence`. -/
@[fun_prop]
protected theorem continuous (e : BiEquivalence α β) : Continuous e :=
  e.toHomeomorph.continuous

/-- Bi-equivariance of a `BiEquivalence`. -/
@[simp, grind =]
theorem map_act (e : BiEquivalence α β) (g : G) (t x : X) :
    e (α g t x) = β g (e t) (e x) :=
  e.map_act' g t x

/-- Viewing a `BiEquivalence` as a bundled `BiEquivariantMap`. -/
def toBiEquivariantMap (e : BiEquivalence α β) : BiEquivariantMap α β where
  toContinuousMap := ⟨e.toHomeomorph, e.toHomeomorph.continuous⟩
  map_act' := e.map_act'

/-- Definitional formula for `BiEquivalence.toBiEquivariantMap`. -/
theorem toBiEquivariantMap_def (e : BiEquivalence α β) :
    e.toBiEquivariantMap = ⟨⟨e.toHomeomorph, e.toHomeomorph.continuous⟩, e.map_act'⟩ := rfl

@[simp, grind =]
theorem toBiEquivariantMap_apply (e : BiEquivalence α β) (x : X) :
    e.toBiEquivariantMap x = e x := rfl

/-- The identity `BiEquivalence` on `(X, α)`. -/
protected def refl (α : BinaryAction G X) : BiEquivalence α α where
  toHomeomorph := Homeomorph.refl X
  map_act' _ _ _ := rfl

/-- Definitional formula for `BiEquivalence.refl`. -/
theorem refl_def (α : BinaryAction G X) :
    BiEquivalence.refl α = ⟨Homeomorph.refl X, fun _ _ _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem refl_apply (α : BinaryAction G X) (x : X) : BiEquivalence.refl α x = x := rfl

@[simp, grind =]
theorem toBiEquivariantMap_refl (α : BinaryAction G X) :
    (BiEquivalence.refl α).toBiEquivariantMap = BiEquivariantMap.id α := rfl

/-- The inverse homeomorphism of a bi-equivalence `e : BiEquivalence α β` is automatically
bi-equivariant: `e⁻¹(β(g, y, y')) = α(g, e⁻¹(y), e⁻¹(y'))`. -/
theorem symm_map_act (e : BiEquivalence α β) (g : G) (y y' : Y) :
    e.toHomeomorph.symm (β g y y') =
      α g (e.toHomeomorph.symm y) (e.toHomeomorph.symm y') := by
  calc
    e.toHomeomorph.symm (β g y y')
        = e.toHomeomorph.symm
            (β g (e (e.toHomeomorph.symm y)) (e (e.toHomeomorph.symm y'))) := by
          rw [← e.toHomeomorph_apply, ← e.toHomeomorph_apply,
            e.toHomeomorph.apply_symm_apply, e.toHomeomorph.apply_symm_apply]
    _ = e.toHomeomorph.symm
          (e (α g (e.toHomeomorph.symm y) (e.toHomeomorph.symm y'))) := by
          rw [← e.map_act]
    _ = α g (e.toHomeomorph.symm y) (e.toHomeomorph.symm y') := by
          rw [← e.toHomeomorph_apply, e.toHomeomorph.symm_apply_apply]

/-- The inverse `BiEquivalence` of `e : BiEquivalence α β`. -/
def symm (e : BiEquivalence α β) : BiEquivalence β α where
  toHomeomorph := e.toHomeomorph.symm
  map_act' := e.symm_map_act

/-- Definitional underlying-homeomorphism formula for `BiEquivalence.symm`. -/
theorem symm_def (e : BiEquivalence α β) :
    e.symm.toHomeomorph = e.toHomeomorph.symm := rfl

@[simp, grind =]
theorem toHomeomorph_symm_apply (e : BiEquivalence α β) (y : Y) :
    e.toHomeomorph.symm y = e.symm y := rfl

@[simp, grind =]
theorem symm_symm (e : BiEquivalence α β) : e.symm.symm = e := rfl

@[simp, grind =]
theorem symm_apply_apply (e : BiEquivalence α β) (x : X) : e.symm (e x) = x :=
  e.toHomeomorph.symm_apply_apply x

@[simp, grind =]
theorem apply_symm_apply (e : BiEquivalence α β) (y : Y) : e (e.symm y) = y :=
  e.toHomeomorph.apply_symm_apply y

@[simp, grind =]
theorem refl_symm (α : BinaryAction G X) :
    (BiEquivalence.refl α).symm = BiEquivalence.refl α := rfl

/-- Diagrammatic composition of bi-equivalences (`α ≃ β` followed by `β ≃ γ`). -/
def trans (e₁ : BiEquivalence α β) (e₂ : BiEquivalence β γ) : BiEquivalence α γ where
  toHomeomorph := e₁.toHomeomorph.trans e₂.toHomeomorph
  map_act' g t x := by
    change e₂ (e₁ (α g t x)) = γ g (e₂ (e₁ t)) (e₂ (e₁ x))
    rw [e₁.map_act, e₂.map_act]

/-- Definitional underlying-homeomorphism formula for `BiEquivalence.trans`. -/
theorem trans_def (e₁ : BiEquivalence α β) (e₂ : BiEquivalence β γ) :
    (e₁.trans e₂).toHomeomorph = e₁.toHomeomorph.trans e₂.toHomeomorph := rfl

@[simp, grind =]
theorem trans_apply (e₁ : BiEquivalence α β) (e₂ : BiEquivalence β γ) (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp, grind =]
theorem refl_trans (e : BiEquivalence α β) : (BiEquivalence.refl α).trans e = e := by ext x; rfl

@[simp, grind =]
theorem trans_refl (e : BiEquivalence α β) : e.trans (BiEquivalence.refl β) = e := by ext x; rfl

@[simp, grind =]
theorem trans_symm (e : BiEquivalence α β) : e.trans e.symm = BiEquivalence.refl α := by
  ext x; simp

@[simp, grind =]
theorem symm_trans (e : BiEquivalence α β) : e.symm.trans e = BiEquivalence.refl β := by
  ext y; simp

@[simp, grind =]
theorem symm_of_trans (e₁ : BiEquivalence α β) (e₂ : BiEquivalence β γ) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := rfl

@[simp, grind =]
theorem toBiEquivariantMap_trans (e₁ : BiEquivalence α β) (e₂ : BiEquivalence β γ) :
    (e₁.trans e₂).toBiEquivariantMap =
      e₂.toBiEquivariantMap.comp e₁.toBiEquivariantMap := rfl

@[simp, grind =]
theorem toBiEquivariantMap_comp_symm (e : BiEquivalence α β) :
    e.toBiEquivariantMap.comp e.symm.toBiEquivariantMap = BiEquivariantMap.id β := by
  ext y; simp

@[simp, grind =]
theorem symm_toBiEquivariantMap_comp (e : BiEquivalence α β) :
    e.symm.toBiEquivariantMap.comp e.toBiEquivariantMap = BiEquivariantMap.id α := by
  ext x; simp

end Basic

end BiEquivalence

/-! ### 2. Induced equivariance on slice `G`-actions -/

section SliceEquivariance
variable {G X Y Z : Type*} [Monoid G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {α : BinaryAction G X} {β : BinaryAction G Y} {γ : BinaryAction G Z}

/-- Any bi-equivariant map `f : BiEquivariantMap α β` induces a `G`-equivariant continuous map
between the slice `G`-spaces `α.SliceSpace t` and `β.SliceSpace (f t)` for every `t : X`. -/
def BiEquivariantMap.toSliceEquivariantMap (f : BiEquivariantMap α β) (t : X) :
    EquivariantMap G (α.SliceSpace t) (β.SliceSpace (f t)) where
  toContinuousMap :=
    ⟨fun x ↦ BinaryAction.SliceSpace.toSlice (f x.ofSlice),
      (β.continuous_toSlice (f t)).comp (f.continuous.comp (α.continuous_ofSlice t))⟩
  map_smul' g x := by ext; simp

/-- Definitional formula for `BiEquivariantMap.toSliceEquivariantMap`. -/
theorem BiEquivariantMap.toSliceEquivariantMap_def (f : BiEquivariantMap α β) (t : X)
    (x : α.SliceSpace t) :
    f.toSliceEquivariantMap t x = BinaryAction.SliceSpace.toSlice (f x.ofSlice) := rfl

@[simp, grind =]
theorem BiEquivariantMap.ofSlice_toSliceEquivariantMap_apply (f : BiEquivariantMap α β) (t : X)
    (x : α.SliceSpace t) :
    (f.toSliceEquivariantMap t x).ofSlice = f x.ofSlice := rfl

@[simp, grind =]
theorem BiEquivariantMap.toSliceEquivariantMap_id (α : BinaryAction G X) (t : X) :
    (BiEquivariantMap.id α).toSliceEquivariantMap t = EquivariantMap.id G (α.SliceSpace t) := by
  ext x; rfl

@[simp, grind =]
theorem BiEquivariantMap.toSliceEquivariantMap_comp (g : BiEquivariantMap β γ)
    (f : BiEquivariantMap α β) (t : X) :
    (g.comp f).toSliceEquivariantMap t =
      (g.toSliceEquivariantMap (f t)).comp (f.toSliceEquivariantMap t) := by
  ext x; rfl

/-- Any bi-equivalence `e : BiEquivalence α β` induces a `G`-equivariant homeomorphism between
the slice `G`-spaces `α.SliceSpace t` and `β.SliceSpace (e t)` for every `t : X`. -/
def BiEquivalence.toSliceEquivariantHomeomorph (e : BiEquivalence α β) (t : X) :
    EquivariantHomeomorph G (α.SliceSpace t) (β.SliceSpace (e t)) where
  toHomeomorph :=
    { toFun := fun x ↦ BinaryAction.SliceSpace.toSlice (e x.ofSlice)
      invFun := fun y ↦ BinaryAction.SliceSpace.toSlice (e.symm y.ofSlice)
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp
      continuous_toFun :=
        (β.continuous_toSlice (e t)).comp (e.continuous.comp (α.continuous_ofSlice t))
      continuous_invFun :=
        (α.continuous_toSlice t).comp (e.symm.continuous.comp (β.continuous_ofSlice (e t))) }
  map_smul' g x := by ext; simp

/-- Definitional formula for `BiEquivalence.toSliceEquivariantHomeomorph`. -/
theorem BiEquivalence.toSliceEquivariantHomeomorph_def (e : BiEquivalence α β) (t : X)
    (x : α.SliceSpace t) :
    e.toSliceEquivariantHomeomorph t x = BinaryAction.SliceSpace.toSlice (e x.ofSlice) := rfl

@[simp, grind =]
theorem BiEquivalence.ofSlice_toSliceEquivariantHomeomorph_apply (e : BiEquivalence α β) (t : X)
    (x : α.SliceSpace t) :
    (e.toSliceEquivariantHomeomorph t x).ofSlice = e x.ofSlice := rfl

@[simp, grind =]
theorem BiEquivalence.ofSlice_toSliceEquivariantHomeomorph_symm_apply (e : BiEquivalence α β)
    (t : X) (y : β.SliceSpace (e t)) :
    ((e.toSliceEquivariantHomeomorph t).symm y).ofSlice = e.symm y.ofSlice := rfl

@[simp, grind =]
theorem BiEquivalence.toEquivariantMap_toSliceEquivariantHomeomorph (e : BiEquivalence α β)
    (t : X) :
    (e.toSliceEquivariantHomeomorph t).toEquivariantMap =
      e.toBiEquivariantMap.toSliceEquivariantMap t := by
  ext x; rfl

end SliceEquivariance

/-! ### 3. Categories `GTopCat G` and `BinaryGTopCat G` -/

/-- The category `GTopCat G` ($G\text{-}\mathrm{Top}$) of topological `G`-spaces and continuous
`G`-equivariant maps. -/
structure GTopCat (G : Type u) [Monoid G] [TopologicalSpace G] : Type (max u v + 1) where
  /-- Bundle a topological `G`-space into an object of `GTopCat G`. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type v
  /-- The topology on `carrier`. -/
  [str : TopologicalSpace carrier]
  /-- The monoid action of `G` on `carrier`. -/
  [mulAction : MulAction G carrier]
  /-- Joint continuity of the `G`-action on `carrier`. -/
  [continuousSMul : ContinuousSMul G carrier]

namespace GTopCat

section Category
variable {G : Type u} [Monoid G] [TopologicalSpace G]

/-- Coercion from an object of `GTopCat G` to its underlying carrier type. -/
instance instCoeSort : CoeSort (GTopCat.{u, v} G) (Type v) :=
  ⟨GTopCat.carrier⟩

attribute [coe] GTopCat.carrier

/-- Topological space structure on the carrier of an object of `GTopCat G`. -/
instance instTopologicalSpace (X : GTopCat.{u, v} G) : TopologicalSpace X := X.str

/-- Monoid action structure on the carrier of an object of `GTopCat G`. -/
instance instMulAction (X : GTopCat.{u, v} G) : MulAction G X := X.mulAction

/-- Joint continuity of the `G`-action on the carrier of an object of `GTopCat G`. -/
instance instContinuousSMul (X : GTopCat.{u, v} G) : ContinuousSMul G X := X.continuousSMul

@[simp]
theorem coe_of (X : Type v) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    (of (G := G) X : Type v) = X := rfl

/-- Re-bundling an object `X : GTopCat G` via `GTopCat.of` recovers `X` definitionally. -/
theorem of_carrier (X : GTopCat.{u, v} G) : of (G := G) X = X := rfl

/-- The type of morphisms in `GTopCat G`. -/
@[ext]
structure Hom (X Y : GTopCat.{u, v} G) where
  /-- The underlying continuous `G`-equivariant map. -/
  hom' : EquivariantMap G X Y

/-- Category structure on `GTopCat G` with continuous `G`-equivariant maps as morphisms. -/
instance instCategory : Category.{v} (GTopCat.{u, v} G) where
  Hom X Y := Hom X Y
  id X := ⟨EquivariantMap.id G X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `GTopCat G` with bundled `EquivariantMap` morphisms. -/
instance instConcreteCategory :
    ConcreteCategory.{v} (GTopCat.{u, v} G) (fun X Y ↦ EquivariantMap G X Y) where
  hom := Hom.hom'
  ofHom f := ⟨f⟩

/-- View a morphism in `GTopCat G` as its underlying `EquivariantMap`. -/
abbrev Hom.hom {X Y : GTopCat.{u, v} G} (f : Hom X Y) : EquivariantMap G X Y :=
  ConcreteCategory.hom (C := GTopCat.{u, v} G) f

/-- Package a continuous `G`-equivariant map as a morphism in `GTopCat G`. -/
abbrev ofHom {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y]
    (f : EquivariantMap G X Y) :
    of (G := G) X ⟶ of (G := G) Y :=
  ConcreteCategory.ofHom (C := GTopCat.{u, v} G) f

@[simp]
theorem hom_id {X : GTopCat.{u, v} G} : (𝟙 X : X ⟶ X).hom = EquivariantMap.id G X := rfl

@[simp]
theorem hom_comp {X Y Z : GTopCat.{u, v} G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[ext]
theorem hom_ext {X Y : GTopCat.{u, v} G} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[ext]
theorem ext {X Y : GTopCat.{u, v} G} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- Packaging the identity `EquivariantMap` yields the identity morphism in `GTopCat G`. -/
theorem ofHom_id {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    ofHom (EquivariantMap.id G X) = 𝟙 (of (G := G) X) := rfl

/-- Packaging a composition of `EquivariantMap`s agrees with categorical composition in
`GTopCat G`. -/
theorem ofHom_comp {X Y Z : Type v} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G X] [MulAction G Y] [MulAction G Z]
    [ContinuousSMul G X] [ContinuousSMul G Y] [ContinuousSMul G Z]
    (f : EquivariantMap G X Y) (g : EquivariantMap G Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Evaluating a packaged morphism `GTopCat.ofHom f` agrees with evaluating `f`. -/
theorem ofHom_apply {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y]
    (f : EquivariantMap G X Y) (x : X) :
    (ofHom f) x = f x := rfl

/-- Equivalence between morphisms `X ⟶ Y` in `GTopCat G` and bundled `EquivariantMap G X Y`. -/
def Hom.equivEquivariantMap (X Y : GTopCat.{u, v} G) : (X ⟶ Y) ≃ EquivariantMap G X Y where
  toFun f := f.hom
  invFun f := ofHom f
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem Hom.equivEquivariantMap_apply (X Y : GTopCat.{u, v} G) (f : X ⟶ Y) :
    Hom.equivEquivariantMap X Y f = f.hom := rfl

@[simp]
theorem Hom.equivEquivariantMap_symm_apply (X Y : GTopCat.{u, v} G)
    (f : EquivariantMap G X Y) :
    (Hom.equivEquivariantMap X Y).symm f = ofHom f := rfl

end Category

end GTopCat

section GTopCatIso
variable {G : Type u} [Monoid G] [TopologicalSpace G]

section Forward
variable {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y]

/-- Any `G`-equivariant homeomorphism induces an isomorphism in `GTopCat G`. -/
def EquivariantHomeomorph.toGTopCatIso (e : EquivariantHomeomorph G X Y) :
    GTopCat.of (G := G) X ≅ GTopCat.of (G := G) Y where
  hom := GTopCat.ofHom e.toEquivariantMap
  inv := GTopCat.ofHom e.symm.toEquivariantMap
  hom_inv_id := by ext x; simp
  inv_hom_id := by ext y; simp

@[simp]
theorem EquivariantHomeomorph.toGTopCatIso_hom (e : EquivariantHomeomorph G X Y) :
    (EquivariantHomeomorph.toGTopCatIso e).hom = GTopCat.ofHom e.toEquivariantMap := rfl

@[simp]
theorem EquivariantHomeomorph.toGTopCatIso_inv (e : EquivariantHomeomorph G X Y) :
    (EquivariantHomeomorph.toGTopCatIso e).inv = GTopCat.ofHom e.symm.toEquivariantMap := rfl

end Forward

/-- Any isomorphism in `GTopCat G` induces a `G`-equivariant homeomorphism. -/
def CategoryTheory.Iso.toEquivariantHomeomorph {X Y : GTopCat.{u, v} G} (e : X ≅ Y) :
    EquivariantHomeomorph G X Y where
  toHomeomorph :=
    { toFun := e.hom
      invFun := e.inv
      left_inv := fun x ↦ by change (e.hom ≫ e.inv) x = x; simp
      right_inv := fun y ↦ by change (e.inv ≫ e.hom) y = y; simp
      continuous_toFun := e.hom.hom.continuous
      continuous_invFun := e.inv.hom.continuous }
  map_smul' g x := e.hom.hom.map_smul g x

/-- Definitional underlying-function formula for `CategoryTheory.Iso.toEquivariantHomeomorph`. -/
theorem CategoryTheory.Iso.toEquivariantHomeomorph_def {X Y : GTopCat.{u, v} G} (e : X ≅ Y) :
    ⇑(CategoryTheory.Iso.toEquivariantHomeomorph e) = ⇑e.hom := rfl

@[simp]
theorem CategoryTheory.Iso.toEquivariantHomeomorph_apply {X Y : GTopCat.{u, v} G} (e : X ≅ Y)
    (x : X) :
    CategoryTheory.Iso.toEquivariantHomeomorph e x = e.hom x := rfl

@[simp]
theorem CategoryTheory.Iso.toEquivariantHomeomorph_symm_apply {X Y : GTopCat.{u, v} G}
    (e : X ≅ Y) (y : Y) :
    (CategoryTheory.Iso.toEquivariantHomeomorph e).symm y = e.inv y := rfl

@[simp]
theorem EquivariantHomeomorph.toEquivariantHomeomorph_toGTopCatIso {X Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    [ContinuousSMul G X] [ContinuousSMul G Y] (e : EquivariantHomeomorph G X Y) :
    CategoryTheory.Iso.toEquivariantHomeomorph (EquivariantHomeomorph.toGTopCatIso e) = e := by
  ext x; rfl

@[simp]
theorem CategoryTheory.Iso.toGTopCatIso_toEquivariantHomeomorph {X Y : GTopCat.{u, v} G}
    (e : X ≅ Y) :
    EquivariantHomeomorph.toGTopCatIso (CategoryTheory.Iso.toEquivariantHomeomorph e) = e := by
  ext x; rfl

/-- Isomorphisms in `GTopCat G` correspond bijectively to `G`-equivariant homeomorphisms. -/
def GTopCat.isoEquivEquivariantHomeomorph (X Y : GTopCat.{u, v} G) :
    (X ≅ Y) ≃ EquivariantHomeomorph G X Y where
  toFun e := CategoryTheory.Iso.toEquivariantHomeomorph e
  invFun e := EquivariantHomeomorph.toGTopCatIso e
  left_inv e := CategoryTheory.Iso.toGTopCatIso_toEquivariantHomeomorph e
  right_inv e := EquivariantHomeomorph.toEquivariantHomeomorph_toGTopCatIso e

@[simp]
theorem GTopCat.isoEquivEquivariantHomeomorph_apply (X Y : GTopCat.{u, v} G) (e : X ≅ Y) :
    GTopCat.isoEquivEquivariantHomeomorph X Y e =
      CategoryTheory.Iso.toEquivariantHomeomorph e := rfl

@[simp]
theorem GTopCat.isoEquivEquivariantHomeomorph_symm_apply (X Y : GTopCat.{u, v} G)
    (e : EquivariantHomeomorph G X Y) :
    (GTopCat.isoEquivEquivariantHomeomorph X Y).symm e =
      EquivariantHomeomorph.toGTopCatIso e := rfl

end GTopCatIso

/-- The category `BinaryGTopCat G` ($G\text{-}\mathrm{Top}^2$) of binary `G`-spaces and
continuous bi-equivariant maps. -/
structure BinaryGTopCat (G : Type u) [Monoid G] [TopologicalSpace G] : Type (max u v + 1) where
  /-- Bundle a topological space with a binary `G`-action into an object of `BinaryGTopCat G`. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type v
  /-- The topology on `carrier`. -/
  [str : TopologicalSpace carrier]
  /-- The continuous binary action of `G` on `carrier`. -/
  action : BinaryAction G carrier

namespace BinaryGTopCat

section Category
variable {G : Type u} [Monoid G] [TopologicalSpace G]

/-- Coercion from an object of `BinaryGTopCat G` to its underlying carrier type. -/
instance instCoeSort : CoeSort (BinaryGTopCat.{u, v} G) (Type v) :=
  ⟨BinaryGTopCat.carrier⟩

attribute [coe] BinaryGTopCat.carrier

/-- Topological space structure on the carrier of an object of `BinaryGTopCat G`. -/
instance instTopologicalSpace (X : BinaryGTopCat.{u, v} G) : TopologicalSpace X := X.str

@[simp]
theorem coe_of (X : Type v) [TopologicalSpace X] (α : BinaryAction G X) :
    (of X α : Type v) = X := rfl

@[simp]
theorem action_of (X : Type v) [TopologicalSpace X] (α : BinaryAction G X) :
    (of X α).action = α := rfl

/-- Re-bundling an object `X : BinaryGTopCat G` via `BinaryGTopCat.of` recovers `X`
definitionally. -/
theorem of_carrier (X : BinaryGTopCat.{u, v} G) : of X X.action = X := rfl

/-- The type of morphisms in `BinaryGTopCat G`. -/
@[ext]
structure Hom (X Y : BinaryGTopCat.{u, v} G) where
  /-- The underlying continuous bi-equivariant map. -/
  hom' : BiEquivariantMap X.action Y.action

/-- Binary `G`-spaces and bi-equivariant continuous maps form a category `BinaryGTopCat G`. -/
instance instCategory : Category.{v} (BinaryGTopCat.{u, v} G) where
  Hom X Y := Hom X Y
  id X := ⟨BiEquivariantMap.id X.action⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `BinaryGTopCat G` with bundled `BiEquivariantMap` morphisms. -/
instance instConcreteCategory :
    ConcreteCategory.{v} (BinaryGTopCat.{u, v} G) (fun X Y ↦ BiEquivariantMap X.action Y.action)
    where
  hom := Hom.hom'
  ofHom f := ⟨f⟩

/-- View a morphism in `BinaryGTopCat G` as its underlying `BiEquivariantMap`. -/
abbrev Hom.hom {X Y : BinaryGTopCat.{u, v} G} (f : Hom X Y) :
    BiEquivariantMap X.action Y.action :=
  ConcreteCategory.hom (C := BinaryGTopCat.{u, v} G) f

/-- Package a continuous bi-equivariant map as a morphism in `BinaryGTopCat G`. -/
abbrev ofHom {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {α : BinaryAction G X} {β : BinaryAction G Y} (f : BiEquivariantMap α β) :
    of X α ⟶ of Y β :=
  ConcreteCategory.ofHom (C := BinaryGTopCat.{u, v} G) f

@[simp]
theorem hom_id {X : BinaryGTopCat.{u, v} G} :
    (𝟙 X : X ⟶ X).hom = BiEquivariantMap.id X.action := rfl

@[simp]
theorem hom_comp {X Y Z : BinaryGTopCat.{u, v} G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[ext]
theorem hom_ext {X Y : BinaryGTopCat.{u, v} G} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[ext]
theorem ext {X Y : BinaryGTopCat.{u, v} G} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- Packaging the identity `BiEquivariantMap` yields the identity morphism in `BinaryGTopCat G`. -/
theorem ofHom_id {X : Type v} [TopologicalSpace X] (α : BinaryAction G X) :
    ofHom (BiEquivariantMap.id α) = 𝟙 (of X α) := rfl

/-- Packaging a composition of `BiEquivariantMap`s agrees with categorical composition in
`BinaryGTopCat G`. -/
theorem ofHom_comp {X Y Z : Type v} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {α : BinaryAction G X} {β : BinaryAction G Y} {γ : BinaryAction G Z}
    (f : BiEquivariantMap α β) (g : BiEquivariantMap β γ) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Evaluating a packaged morphism `BinaryGTopCat.ofHom f` agrees with evaluating `f`. -/
theorem ofHom_apply {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {α : BinaryAction G X} {β : BinaryAction G Y} (f : BiEquivariantMap α β) (x : X) :
    (ofHom f) x = f x := rfl

/-- Equivalence between morphisms `X ⟶ Y` in `BinaryGTopCat G` and bundled
`BiEquivariantMap X.action Y.action`. -/
def Hom.equivBiEquivariantMap (X Y : BinaryGTopCat.{u, v} G) :
    (X ⟶ Y) ≃ BiEquivariantMap X.action Y.action where
  toFun f := f.hom
  invFun f := ofHom f
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem Hom.equivBiEquivariantMap_apply (X Y : BinaryGTopCat.{u, v} G) (f : X ⟶ Y) :
    Hom.equivBiEquivariantMap X Y f = f.hom := rfl

@[simp]
theorem Hom.equivBiEquivariantMap_symm_apply (X Y : BinaryGTopCat.{u, v} G)
    (f : BiEquivariantMap X.action Y.action) :
    (Hom.equivBiEquivariantMap X Y).symm f = ofHom f := rfl

end Category

end BinaryGTopCat

section BinaryGTopCatIso
variable {G : Type u} [Monoid G] [TopologicalSpace G]

section Forward
variable {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {α : BinaryAction G X} {β : BinaryAction G Y}

/-- Any bi-equivalence `e : BiEquivalence α β` induces an isomorphism in `BinaryGTopCat G`. -/
def BiEquivalence.toBinaryGTopCatIso (e : BiEquivalence α β) :
    BinaryGTopCat.of X α ≅ BinaryGTopCat.of Y β where
  hom := BinaryGTopCat.ofHom e.toBiEquivariantMap
  inv := BinaryGTopCat.ofHom e.symm.toBiEquivariantMap
  hom_inv_id := by ext x; simp
  inv_hom_id := by ext y; simp

@[simp]
theorem BiEquivalence.toBinaryGTopCatIso_hom (e : BiEquivalence α β) :
    e.toBinaryGTopCatIso.hom = BinaryGTopCat.ofHom e.toBiEquivariantMap := rfl

@[simp]
theorem BiEquivalence.toBinaryGTopCatIso_inv (e : BiEquivalence α β) :
    e.toBinaryGTopCatIso.inv = BinaryGTopCat.ofHom e.symm.toBiEquivariantMap := rfl

end Forward

/-- Any isomorphism in `BinaryGTopCat G` induces a `BiEquivalence`. -/
def CategoryTheory.Iso.toBiEquivalence {X Y : BinaryGTopCat.{u, v} G} (e : X ≅ Y) :
    BiEquivalence X.action Y.action where
  toHomeomorph :=
    { toFun := e.hom
      invFun := e.inv
      left_inv := fun x ↦ by change (e.hom ≫ e.inv) x = x; simp
      right_inv := fun y ↦ by change (e.inv ≫ e.hom) y = y; simp
      continuous_toFun := e.hom.hom.continuous
      continuous_invFun := e.inv.hom.continuous }
  map_act' g t x := e.hom.hom.map_act g t x

/-- Definitional underlying-function formula for `CategoryTheory.Iso.toBiEquivalence`. -/
theorem CategoryTheory.Iso.toBiEquivalence_def {X Y : BinaryGTopCat.{u, v} G} (e : X ≅ Y) :
    ⇑(CategoryTheory.Iso.toBiEquivalence e) = ⇑e.hom := rfl

@[simp]
theorem CategoryTheory.Iso.toBiEquivalence_apply {X Y : BinaryGTopCat.{u, v} G} (e : X ≅ Y)
    (x : X) :
    CategoryTheory.Iso.toBiEquivalence e x = e.hom x := rfl

@[simp]
theorem CategoryTheory.Iso.toBiEquivalence_symm_apply {X Y : BinaryGTopCat.{u, v} G}
    (e : X ≅ Y) (y : Y) :
    (CategoryTheory.Iso.toBiEquivalence e).symm y = e.inv y := rfl

@[simp]
theorem BiEquivalence.toBiEquivalence_toBinaryGTopCatIso {X Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {α : BinaryAction G X} {β : BinaryAction G Y}
    (e : BiEquivalence α β) :
    CategoryTheory.Iso.toBiEquivalence e.toBinaryGTopCatIso = e := by
  ext x; rfl

@[simp]
theorem CategoryTheory.Iso.toBinaryGTopCatIso_toBiEquivalence {X Y : BinaryGTopCat.{u, v} G}
    (e : X ≅ Y) :
    (CategoryTheory.Iso.toBiEquivalence e).toBinaryGTopCatIso = e := by
  ext x; rfl

/-- Isomorphisms in `BinaryGTopCat G` correspond bijectively to `BiEquivalence`s. -/
def BinaryGTopCat.isoEquivBiEquivalence (X Y : BinaryGTopCat.{u, v} G) :
    (X ≅ Y) ≃ BiEquivalence X.action Y.action where
  toFun e := CategoryTheory.Iso.toBiEquivalence e
  invFun e := e.toBinaryGTopCatIso
  left_inv e := CategoryTheory.Iso.toBinaryGTopCatIso_toBiEquivalence e
  right_inv e := e.toBiEquivalence_toBinaryGTopCatIso

@[simp]
theorem BinaryGTopCat.isoEquivBiEquivalence_apply (X Y : BinaryGTopCat.{u, v} G) (e : X ≅ Y) :
    BinaryGTopCat.isoEquivBiEquivalence X Y e = CategoryTheory.Iso.toBiEquivalence e := rfl

@[simp]
theorem BinaryGTopCat.isoEquivBiEquivalence_symm_apply (X Y : BinaryGTopCat.{u, v} G)
    (e : BiEquivalence X.action Y.action) :
    (BinaryGTopCat.isoEquivBiEquivalence X Y).symm e = e.toBinaryGTopCatIso := rfl

end BinaryGTopCatIso

/-! ### 4. Natural extension chain `TopCat ⥤ GTopCat G ⥤ BinaryGTopCat G` -/

namespace BinaryAction

section OfMulAction

/-- Every continuous `G`-action on `X` defines a binary action `g(x, x') = g • x'` independent of
the first space argument. -/
def ofMulAction (G X : Type*) [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] : BinaryAction G X where
  act g _ x' := g • x'
  continuous_act :=
    continuous_smul.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  map_mul' g h _ x' := mul_smul g h x'
  map_one' _ x' := one_smul G x'

/-- Definitional formula for `BinaryAction.ofMulAction`. -/
theorem ofMulAction_def (G X : Type*) [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] :
    ⇑(ofMulAction G X) = fun g _ x' ↦ g • x' :=
  BinaryAction.coe_mk _ _ _ _

@[simp, grind =]
theorem ofMulAction_apply {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] (g : G) (x x' : X) :
    ofMulAction G X g x x' = g • x' :=
  congrFun (congrFun (congrFun (ofMulAction_def G X) g) x) x'

/-- A map `f : X → Y` between continuous `G`-spaces is bi-equivariant for `ofMulAction` if and
only if it is `G`-equivariant (without requiring `X` to be nonempty). -/
theorem map_ofMulAction_iff_map_smul {G X Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    [ContinuousSMul G X] [ContinuousSMul G Y] (f : X → Y) :
    (∀ (g : G) (x x' : X), f (ofMulAction G X g x x') = ofMulAction G Y g (f x) (f x')) ↔
      ∀ (g : G) (x' : X), f (g • x') = g • f x' := by
  simp only [ofMulAction_apply]
  exact ⟨fun h g x' ↦ h g x' x', fun h g _ x' ↦ h g x'⟩

end OfMulAction

end BinaryAction

section EquivariantBiEquivariantBridge
variable {G X Y Z : Type*} [Monoid G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]
  [ContinuousSMul G X] [ContinuousSMul G Y] [ContinuousSMul G Z]

/-- Every continuous `G`-equivariant map `f : EquivariantMap G X Y` is bi-equivariant with respect
to the binary actions `BinaryAction.ofMulAction G X` and `BinaryAction.ofMulAction G Y`. -/
def EquivariantMap.toBiEquivariantMap (f : EquivariantMap G X Y) :
    BiEquivariantMap (BinaryAction.ofMulAction G X) (BinaryAction.ofMulAction G Y) where
  toContinuousMap := f.toContinuousMap
  map_act' g _ x' := by
    simp only [BinaryAction.ofMulAction_apply]
    exact f.map_smul g x'

/-- Definitional formula for `EquivariantMap.toBiEquivariantMap`. -/
theorem EquivariantMap.toBiEquivariantMap_def (f : EquivariantMap G X Y) :
    (EquivariantMap.toBiEquivariantMap f).toContinuousMap = f.toContinuousMap := rfl

@[simp, grind =]
theorem EquivariantMap.toBiEquivariantMap_apply (f : EquivariantMap G X Y) (x : X) :
    EquivariantMap.toBiEquivariantMap f x = f x := rfl

@[simp, grind =]
theorem EquivariantMap.toBiEquivariantMap_id :
    EquivariantMap.toBiEquivariantMap (EquivariantMap.id G X) =
      BiEquivariantMap.id (BinaryAction.ofMulAction G X) := rfl

@[simp, grind =]
theorem EquivariantMap.toBiEquivariantMap_comp (g : EquivariantMap G Y Z)
    (f : EquivariantMap G X Y) :
    EquivariantMap.toBiEquivariantMap (g.comp f) =
      (EquivariantMap.toBiEquivariantMap g).comp (EquivariantMap.toBiEquivariantMap f) := rfl

/-- Conversely, every bi-equivariant map between binary actions induced by ordinary `G`-actions is
a `G`-equivariant map (valid even when `X` is empty). -/
def BiEquivariantMap.toEquivariantMap
    (f : BiEquivariantMap (BinaryAction.ofMulAction G X) (BinaryAction.ofMulAction G Y)) :
    EquivariantMap G X Y where
  toContinuousMap := f.toContinuousMap
  map_smul' g x' := by
    change f (g • x') = g • f x'
    have h := f.map_act g x' x'
    simpa only [BinaryAction.ofMulAction_apply] using h

/-- Definitional formula for `BiEquivariantMap.toEquivariantMap`. -/
theorem BiEquivariantMap.toEquivariantMap_def
    (f : BiEquivariantMap (BinaryAction.ofMulAction G X) (BinaryAction.ofMulAction G Y)) :
    f.toEquivariantMap.toContinuousMap = f.toContinuousMap := rfl

@[simp, grind =]
theorem BiEquivariantMap.toEquivariantMap_apply
    (f : BiEquivariantMap (BinaryAction.ofMulAction G X) (BinaryAction.ofMulAction G Y)) (x : X) :
    f.toEquivariantMap x = f x := rfl

/-- Bijection between continuous `G`-equivariant maps `X → Y` and bi-equivariant maps for
`BinaryAction.ofMulAction`, holding for all `G`-spaces `X, Y` (including empty `X`). -/
def BinaryAction.equivariantMapEquivBiEquivariantMap :
    EquivariantMap G X Y ≃
      BiEquivariantMap (BinaryAction.ofMulAction G X) (BinaryAction.ofMulAction G Y) where
  toFun f := EquivariantMap.toBiEquivariantMap f
  invFun f := f.toEquivariantMap
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem BinaryAction.equivariantMapEquivBiEquivariantMap_apply (f : EquivariantMap G X Y) :
    BinaryAction.equivariantMapEquivBiEquivariantMap f =
      EquivariantMap.toBiEquivariantMap f := rfl

@[simp, grind =]
theorem BinaryAction.equivariantMapEquivBiEquivariantMap_symm_apply
    (f : BiEquivariantMap (BinaryAction.ofMulAction G X) (BinaryAction.ofMulAction G Y)) :
    BinaryAction.equivariantMapEquivBiEquivariantMap.symm f = f.toEquivariantMap := rfl

end EquivariantBiEquivariantBridge

/-- Type copy of a topological space `X` carrying the trivial continuous action `g • x = x` of
`G`, avoiding any global `MulAction G X` typeclass diamond. -/
@[ext]
structure TrivialGSpace (G : Type u) (X : Type v) where
  /-- Wrap a point of `X` into `TrivialGSpace G X`. -/
  toTrivial ::
  /-- Underlying point of `X` in `TrivialGSpace G X`. -/
  ofTrivial : X

namespace TrivialGSpace

section Basic
variable {G : Type u} {X Y : Type v}

@[simp]
theorem ofTrivial_toTrivial (x : X) : (toTrivial (G := G) x).ofTrivial = x := rfl

@[simp, grind =]
theorem toTrivial_ofTrivial (x : TrivialGSpace G X) : toTrivial x.ofTrivial = x := rfl

/-- `TrivialGSpace.ofTrivial` is injective. -/
theorem ofTrivial_injective : Function.Injective (ofTrivial : TrivialGSpace G X → X) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg toTrivial h

/-- Topology on `TrivialGSpace G X` induced from `X` along `ofTrivial`. -/
instance instTopologicalSpace [TopologicalSpace X] : TopologicalSpace (TrivialGSpace G X) :=
  TopologicalSpace.induced ofTrivial inferInstance

/-- `TrivialGSpace.ofTrivial` is topology-inducing. -/
theorem isInducing_ofTrivial [TopologicalSpace X] :
    IsInducing (ofTrivial : TrivialGSpace G X → X) := ⟨rfl⟩

/-- `TrivialGSpace.ofTrivial` is a topological embedding into `X`. -/
theorem isEmbedding_ofTrivial [TopologicalSpace X] :
    IsEmbedding (ofTrivial : TrivialGSpace G X → X) :=
  ⟨isInducing_ofTrivial, ofTrivial_injective⟩

/-- `TrivialGSpace.ofTrivial` is continuous. -/
@[fun_prop]
theorem continuous_ofTrivial [TopologicalSpace X] :
    Continuous (ofTrivial : TrivialGSpace G X → X) :=
  isInducing_ofTrivial.continuous

/-- `TrivialGSpace.toTrivial` is continuous. -/
@[fun_prop]
theorem continuous_toTrivial [TopologicalSpace X] :
    Continuous (toTrivial : X → TrivialGSpace G X) :=
  isInducing_ofTrivial.continuous_iff.mpr continuous_id

/-- Canonical homeomorphism identifying `TrivialGSpace G X` with `X`. -/
def homeomorph (G : Type u) (X : Type v) [TopologicalSpace X] : TrivialGSpace G X ≃ₜ X where
  toFun := ofTrivial
  invFun := toTrivial
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_ofTrivial
  continuous_invFun := continuous_toTrivial

/-- Definitional underlying-function formula for `TrivialGSpace.homeomorph`. -/
theorem homeomorph_def (G : Type u) (X : Type v) [TopologicalSpace X] :
    ⇑(homeomorph G X) = ofTrivial := rfl

@[simp, grind =]
theorem homeomorph_apply [TopologicalSpace X] (x : TrivialGSpace G X) :
    homeomorph G X x = x.ofTrivial := rfl

@[simp, grind =]
theorem homeomorph_symm_apply [TopologicalSpace X] (x : X) :
    (homeomorph G X).symm x = toTrivial x := rfl

/-- `TrivialGSpace G X` is Hausdorff whenever `X` is Hausdorff. -/
instance instT2Space [TopologicalSpace X] [T2Space X] : T2Space (TrivialGSpace G X) :=
  isEmbedding_ofTrivial.t2Space

/-- `TrivialGSpace G X` is nonempty whenever `X` is nonempty. -/
instance instNonempty [Nonempty X] : Nonempty (TrivialGSpace G X) :=
  Nonempty.map toTrivial inferInstance

/-- Trivial scalar multiplication `g • x = x` of `G` on `TrivialGSpace G X`. -/
instance instSMul : SMul G (TrivialGSpace G X) where
  smul _ x := x

@[simp, grind =]
theorem smul_eq (g : G) (x : TrivialGSpace G X) : g • x = x := rfl

/-- Trivial `MulAction` of a monoid `G` on `TrivialGSpace G X`. -/
instance instMulAction [Monoid G] : MulAction G (TrivialGSpace G X) where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The trivial `G`-action on `TrivialGSpace G X` is jointly continuous. -/
instance instContinuousSMul [TopologicalSpace G] [TopologicalSpace X] :
    ContinuousSMul G (TrivialGSpace G X) where
  continuous_smul := continuous_snd

/-- Continuous maps `C(X, Y)` correspond bijectively to `G`-equivariant continuous maps between
the trivial `G`-spaces `TrivialGSpace G X` and `TrivialGSpace G Y`. -/
def continuousMapEquivEquivariantMap (G : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    C(X, Y) ≃ EquivariantMap G (TrivialGSpace G X) (TrivialGSpace G Y) where
  toFun f :=
    { toContinuousMap :=
        ⟨fun x ↦ toTrivial (f x.ofTrivial),
          continuous_toTrivial.comp (f.continuous.comp continuous_ofTrivial)⟩
      map_smul' _ _ := rfl }
  invFun f :=
    ⟨fun x ↦ (f (toTrivial x)).ofTrivial,
      continuous_ofTrivial.comp (f.continuous.comp continuous_toTrivial)⟩
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl

/-- Definitional formula for `TrivialGSpace.continuousMapEquivEquivariantMap`. -/
theorem continuousMapEquivEquivariantMap_def (G : Type u) [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : TrivialGSpace G X) :
    continuousMapEquivEquivariantMap G f x = toTrivial (f x.ofTrivial) := rfl

@[simp, grind =]
theorem ofTrivial_continuousMapEquivEquivariantMap_apply (G : Type u) [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : TrivialGSpace G X) :
    (continuousMapEquivEquivariantMap G f x).ofTrivial = f x.ofTrivial := rfl

@[simp, grind =]
theorem continuousMapEquivEquivariantMap_symm_apply (G : Type u) [TopologicalSpace X]
    [TopologicalSpace Y] (f : EquivariantMap G (TrivialGSpace G X) (TrivialGSpace G Y)) (x : X) :
    (continuousMapEquivEquivariantMap G).symm f x = (f (toTrivial x)).ofTrivial := rfl

end Basic

end TrivialGSpace

namespace GTopCat

section Extensions
variable (G : Type u) [Monoid G] [TopologicalSpace G]

/-- The canonical embedding functor `TopCat ⥤ GTopCat G` equipping each topological space with
the trivial continuous `G`-action. -/
def fromTopCat : TopCat.{v} ⥤ GTopCat.{u, v} G where
  obj X := GTopCat.of (TrivialGSpace G X)
  map f := GTopCat.ofHom (TrivialGSpace.continuousMapEquivEquivariantMap G f.hom)
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

@[simp]
theorem fromTopCat_obj (X : TopCat.{v}) :
    (fromTopCat.{u, v} G).obj X = GTopCat.of (TrivialGSpace G X) := rfl

@[simp]
theorem fromTopCat_map {X Y : TopCat.{v}} (f : X ⟶ Y) :
    (fromTopCat.{u, v} G).map f =
      GTopCat.ofHom (TrivialGSpace.continuousMapEquivEquivariantMap G f.hom) := rfl

/-- `GTopCat.fromTopCat G : TopCat ⥤ GTopCat G` is fully faithful. -/
def fromTopCatFullyFaithful : (fromTopCat.{u, v} G).FullyFaithful where
  preimage f := TopCat.ofHom ((TrivialGSpace.continuousMapEquivEquivariantMap G).symm f.hom)
  map_preimage _ := by ext x; rfl
  preimage_map _ := by ext x; rfl

/-- `GTopCat.fromTopCat G` is a full functor. -/
instance instFullFromTopCat : (fromTopCat.{u, v} G).Full :=
  (fromTopCatFullyFaithful G).full

/-- `GTopCat.fromTopCat G` is a faithful functor. -/
instance instFaithfulFromTopCat : (fromTopCat.{u, v} G).Faithful :=
  (fromTopCatFullyFaithful G).faithful

/-- The canonical embedding functor `GTopCat G ⥤ BinaryGTopCat G` equipping each `G`-space with
the first-variable-independent binary action `BinaryAction.ofMulAction G X`. -/
def toBinaryGTopCat : GTopCat.{u, v} G ⥤ BinaryGTopCat.{u, v} G where
  obj X := BinaryGTopCat.of X (BinaryAction.ofMulAction G X)
  map f := BinaryGTopCat.ofHom (EquivariantMap.toBiEquivariantMap f.hom)
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

@[simp]
theorem toBinaryGTopCat_obj (X : GTopCat.{u, v} G) :
    (toBinaryGTopCat.{u, v} G).obj X = BinaryGTopCat.of X (BinaryAction.ofMulAction G X) := rfl

@[simp]
theorem toBinaryGTopCat_map {X Y : GTopCat.{u, v} G} (f : X ⟶ Y) :
    (toBinaryGTopCat.{u, v} G).map f =
      BinaryGTopCat.ofHom (EquivariantMap.toBiEquivariantMap f.hom) := rfl

/-- `GTopCat.toBinaryGTopCat G : GTopCat G ⥤ BinaryGTopCat G` is fully faithful. -/
def toBinaryGTopCatFullyFaithful : (toBinaryGTopCat.{u, v} G).FullyFaithful where
  preimage {X Y} f :=
    let f' : BiEquivariantMap (BinaryAction.ofMulAction G X) (BinaryAction.ofMulAction G Y) := f.hom
    GTopCat.ofHom f'.toEquivariantMap
  map_preimage _ := by ext x; rfl
  preimage_map _ := by ext x; rfl

/-- `GTopCat.toBinaryGTopCat G` is a full functor. -/
instance instFullToBinaryGTopCat : (toBinaryGTopCat.{u, v} G).Full :=
  (toBinaryGTopCatFullyFaithful G).full

/-- `GTopCat.toBinaryGTopCat G` is a faithful functor. -/
instance instFaithfulToBinaryGTopCat : (toBinaryGTopCat.{u, v} G).Faithful :=
  (toBinaryGTopCatFullyFaithful G).faithful

/-- The composite embedding `TopCat ⥤ BinaryGTopCat G` factoring through `GTopCat G` is fully
faithful. -/
def topCatToBinaryGTopCatFullyFaithful :
    (fromTopCat.{u, v} G ⋙ toBinaryGTopCat.{u, v} G).FullyFaithful :=
  (fromTopCatFullyFaithful G).comp (toBinaryGTopCatFullyFaithful G)

end Extensions

end GTopCat

/-! ### 5. Covariant product-action functor `BinaryGTopCat G ⥤ GTopCat G` -/

namespace BinaryAction

/-- Type copy of `X × X` carrying the diagonal-product continuous `G`-action
`g • (x, x') = (x, α g x x')` induced by a binary action `α : BinaryAction G X`. -/
@[ext]
structure DiagProd {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    (α : BinaryAction G X) where
  /-- Wrap a pair `(x, x') : X × X` into `α.DiagProd`. -/
  toDiagProd ::
  /-- Underlying pair `(x, x') : X × X` in `α.DiagProd`. -/
  ofDiagProd : X × X

section DiagProdAPI
variable {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]

@[simp]
theorem ofDiagProd_toDiagProd (α : BinaryAction G X) (p : X × X) :
    (DiagProd.toDiagProd (α := α) p).ofDiagProd = p := rfl

@[simp, grind =]
theorem toDiagProd_ofDiagProd {α : BinaryAction G X} (p : α.DiagProd) :
    DiagProd.toDiagProd p.ofDiagProd = p := rfl

/-- `DiagProd.ofDiagProd` is injective. -/
theorem ofDiagProd_injective (α : BinaryAction G X) :
    Function.Injective (DiagProd.ofDiagProd : α.DiagProd → X × X) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg DiagProd.toDiagProd h

/-- Topology on `α.DiagProd` induced from `X × X` along `DiagProd.ofDiagProd`. -/
instance instTopologicalSpaceDiagProd (α : BinaryAction G X) : TopologicalSpace α.DiagProd :=
  TopologicalSpace.induced DiagProd.ofDiagProd inferInstance

/-- `DiagProd.ofDiagProd` is topology-inducing. -/
theorem isInducing_ofDiagProd (α : BinaryAction G X) :
    IsInducing (DiagProd.ofDiagProd : α.DiagProd → X × X) := ⟨rfl⟩

/-- `DiagProd.ofDiagProd` is a topological embedding into `X × X`. -/
theorem isEmbedding_ofDiagProd (α : BinaryAction G X) :
    IsEmbedding (DiagProd.ofDiagProd : α.DiagProd → X × X) :=
  ⟨α.isInducing_ofDiagProd, α.ofDiagProd_injective⟩

/-- `DiagProd.ofDiagProd` is continuous. -/
@[fun_prop]
theorem continuous_ofDiagProd (α : BinaryAction G X) :
    Continuous (DiagProd.ofDiagProd : α.DiagProd → X × X) :=
  α.isInducing_ofDiagProd.continuous

/-- `DiagProd.toDiagProd` is continuous. -/
@[fun_prop]
theorem continuous_toDiagProd (α : BinaryAction G X) :
    Continuous (DiagProd.toDiagProd : X × X → α.DiagProd) :=
  α.isInducing_ofDiagProd.continuous_iff.mpr continuous_id

/-- Canonical homeomorphism identifying `α.DiagProd` with `X × X`. -/
def diagProdHomeomorph (α : BinaryAction G X) : α.DiagProd ≃ₜ X × X where
  toFun := DiagProd.ofDiagProd
  invFun := DiagProd.toDiagProd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := α.continuous_ofDiagProd
  continuous_invFun := α.continuous_toDiagProd

/-- Definitional underlying-function formula for `BinaryAction.diagProdHomeomorph`. -/
theorem diagProdHomeomorph_def (α : BinaryAction G X) :
    ⇑α.diagProdHomeomorph = DiagProd.ofDiagProd := rfl

@[simp, grind =]
theorem diagProdHomeomorph_apply {α : BinaryAction G X} (p : α.DiagProd) :
    α.diagProdHomeomorph p = p.ofDiagProd := rfl

@[simp, grind =]
theorem diagProdHomeomorph_symm_apply (α : BinaryAction G X) (p : X × X) :
    α.diagProdHomeomorph.symm p = DiagProd.toDiagProd p := rfl

/-- `α.DiagProd` is Hausdorff whenever `X` is Hausdorff. -/
instance instT2SpaceDiagProd [T2Space X] (α : BinaryAction G X) : T2Space α.DiagProd :=
  α.isEmbedding_ofDiagProd.t2Space

/-- `α.DiagProd` is nonempty whenever `X` is nonempty. -/
instance instNonemptyDiagProd [Nonempty X] (α : BinaryAction G X) : Nonempty α.DiagProd :=
  Nonempty.map DiagProd.toDiagProd inferInstance

/-- Scalar multiplication `g • (x, x') = (x, α g x x')` of `G` on `α.DiagProd`. -/
instance instSMulDiagProd (α : BinaryAction G X) : SMul G α.DiagProd where
  smul g p := ⟨(p.ofDiagProd.1, α g p.ofDiagProd.1 p.ofDiagProd.2)⟩

@[simp, grind =]
theorem ofDiagProd_smul {α : BinaryAction G X} (g : G) (p : α.DiagProd) :
    (g • p).ofDiagProd = (p.ofDiagProd.1, α g p.ofDiagProd.1 p.ofDiagProd.2) := rfl

@[simp, grind =]
theorem toDiagProd_smul (α : BinaryAction G X) (g : G) (x x' : X) :
    g • (DiagProd.toDiagProd (x, x') : α.DiagProd) =
      DiagProd.toDiagProd (x, α g x x') := rfl

/-- The diagonal-product formula `g • (x, x') = (x, α g x x')` defines a `MulAction` of `G` on
`α.DiagProd`. -/
instance instMulActionDiagProd (α : BinaryAction G X) : MulAction G α.DiagProd where
  one_smul p := by ext <;> simp
  mul_smul g h p := by ext <;> simp

/-- The diagonal-product action of `G` on `α.DiagProd` is jointly continuous. -/
instance instContinuousSMulDiagProd (α : BinaryAction G X) : ContinuousSMul G α.DiagProd where
  continuous_smul := by
    rw [α.isInducing_ofDiagProd.continuous_iff]
    have hfst : Continuous (fun q : G × α.DiagProd ↦ q.2.ofDiagProd.1) :=
      continuous_fst.comp (α.continuous_ofDiagProd.comp continuous_snd)
    have hsnd : Continuous (fun q : G × α.DiagProd ↦ q.2.ofDiagProd.2) :=
      continuous_snd.comp (α.continuous_ofDiagProd.comp continuous_snd)
    exact hfst.prodMk (α.continuous_comp continuous_fst hfst hsnd)

end DiagProdAPI

end BinaryAction

namespace BiEquivariantMap

section DiagProd
variable {G X Y Z : Type*} [Monoid G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {α : BinaryAction G X} {β : BinaryAction G Y} {γ : BinaryAction G Z}

/-- A bi-equivariant map `f : BiEquivariantMap α β` induces the `G`-equivariant product map
`α.DiagProd → β.DiagProd` sending `(x, x') ↦ (f x, f x')`. -/
def diagProdEquivariantMap (f : BiEquivariantMap α β) :
    EquivariantMap G α.DiagProd β.DiagProd where
  toContinuousMap :=
    ⟨fun p ↦ BinaryAction.DiagProd.toDiagProd (f p.ofDiagProd.1, f p.ofDiagProd.2),
      β.continuous_toDiagProd.comp
        ((f.continuous.comp (continuous_fst.comp α.continuous_ofDiagProd)).prodMk
          (f.continuous.comp (continuous_snd.comp α.continuous_ofDiagProd)))⟩
  map_smul' g p := by ext <;> simp

/-- Definitional formula for `BiEquivariantMap.diagProdEquivariantMap`. -/
theorem diagProdEquivariantMap_def (f : BiEquivariantMap α β) (p : α.DiagProd) :
    f.diagProdEquivariantMap p =
      BinaryAction.DiagProd.toDiagProd (f p.ofDiagProd.1, f p.ofDiagProd.2) := rfl

@[simp, grind =]
theorem ofDiagProd_diagProdEquivariantMap_apply (f : BiEquivariantMap α β) (p : α.DiagProd) :
    (f.diagProdEquivariantMap p).ofDiagProd = (f p.ofDiagProd.1, f p.ofDiagProd.2) := rfl

@[simp, grind =]
theorem diagProdEquivariantMap_id (α : BinaryAction G X) :
    (BiEquivariantMap.id α).diagProdEquivariantMap = EquivariantMap.id G α.DiagProd := by
  ext p <;> rfl

@[simp, grind =]
theorem diagProdEquivariantMap_comp (g : BiEquivariantMap β γ) (f : BiEquivariantMap α β) :
    (g.comp f).diagProdEquivariantMap =
      g.diagProdEquivariantMap.comp f.diagProdEquivariantMap := by
  ext p <;> rfl

end DiagProd

end BiEquivariantMap

namespace BinaryGTopCat

section DiagProdFunctor
variable (G : Type u) [Monoid G] [TopologicalSpace G]

/-- The covariant product-action functor `BinaryGTopCat G ⥤ GTopCat G` sending `(X, α)` to
`α.DiagProd` (`X × X` with `g • (x, x') = (x, α g x x')`) and `f` to `(x, x') ↦ (f x, f x')`. -/
def diagProdFunctor : BinaryGTopCat.{u, v} G ⥤ GTopCat.{u, v} G where
  obj X := GTopCat.of X.action.DiagProd
  map f := GTopCat.ofHom f.hom.diagProdEquivariantMap
  map_id _ := by ext p <;> rfl
  map_comp _ _ := by ext p <;> rfl

@[simp]
theorem diagProdFunctor_obj (X : BinaryGTopCat.{u, v} G) :
    (diagProdFunctor.{u, v} G).obj X = GTopCat.of X.action.DiagProd := rfl

@[simp]
theorem diagProdFunctor_map {X Y : BinaryGTopCat.{u, v} G} (f : X ⟶ Y) :
    (diagProdFunctor.{u, v} G).map f = GTopCat.ofHom f.hom.diagProdEquivariantMap := rfl

end DiagProdFunctor

end BinaryGTopCat

end Papers.arxiv_2307_06256
