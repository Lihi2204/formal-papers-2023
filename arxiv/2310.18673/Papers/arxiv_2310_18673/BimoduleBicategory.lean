/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.Data.Matrix.Basis
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Coherence

/-!
# The Bicategory of Unital Rings and Bimodules

Formalizes the bicategory `RingBimod` of unital rings, `(R, S)`-bimodules, and bimodule
homomorphisms (modeling the bicategory $\mathbf{Mod}$ of Example 3.4 in
*Internalizations of decorated bicategories via $\pi_2$-indexings*, `arXiv:2310.18673`).

Horizontal composition of an `(R, S)`-bimodule `M` and an `(S, T)`-bimodule `N` is given by
the balanced tensor product `TauCeti.BalancedTensorProduct ℤ S.ring M N` equipped with the
induced outer `R.ring`- and `T.ringᵐᵒᵖ`-module structures. The associator, unitors, pentagon,
and triangle axioms follow from `TauCeti.BalancedTensorProduct`. For any unital ring `R`,
`bimodEndIdEquivCenter R` establishes a multiplicative isomorphism between the endomorphisms
`(𝟙 R : Bimod R R) ⟶ 𝟙 R` of the regular `(R, R)`-bimodule and the multiplicative center
`Submonoid.center R.ring`. We verify non-degeneracy and `bimodEndIdEquivCenter` on the
noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ`.

## Main declarations

* `RingBimod`: objects of the bicategory of unital rings and bimodules.
* `Bimod`: bundled `(R.ring, S.ring)`-bimodules (`1`-morphisms).
* `Bimod.id`, `Bimod.comp`: regular bimodule identity and balanced tensor composition.
* `BimodHom`, `Bimod.instCategory`: `(R.ring, S.ring)`-bimodule homomorphisms (`2`-morphisms)
  and their category structure.
* `instBicategoryRingBimod`: the `Bicategory.{u, u + 1}` instance on `RingBimod.{u}`.
* `bimodEndIdEquivCenter`: multiplicative isomorphism
  `((𝟙 R : Bimod R R) ⟶ 𝟙 R) ≃* Submonoid.center R.ring`.
* `matTwoIntRingBimod`, `matTwoIntScaleTwo`: noncommutative `[Nontrivial]` witness over
  $M_2(\mathbb{Z})$.

## Source correspondence

`main.tex` (Section `\ref{s:mainthm}`, Subsection
`\ref{ss:endindexings}`, the $\mathbf{Mod}$ example):
* `RingBimod`, `Bimod`, `Bimod.id`, `Bimod.comp`, `BimodHom`, `instBicategoryRingBimod`:
  the bicategory $\mathbf{Mod}$ of unital rings and bimodules.
* `bimodEndIdEquivCenter`: the identification $\pi_2(\mathbf{Mod}, A) \cong Z(A)$.
* `matTwoIntRingBimod`, `matTwoIntRingBimod_noncomm`, `matTwoIntScaleTwo`:
  noncommutative `[Nontrivial]` witness.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_18673

open CategoryTheory MulOpposite TauCeti

universe u

/-! ### Objects and 1-Morphisms -/

/-- An object of the bicategory of unital rings and bimodules, wrapping a bundled ring in
`RingCat`. -/
@[ext]
structure RingBimod : Type (u + 1) where
  /-- The underlying unital ring in `RingCat`. -/
  ring : RingCat.{u}

/-- `RingBimod` is inhabited via the zero ring `PUnit`. -/
instance : Inhabited RingBimod.{u} :=
  ⟨⟨RingCat.of PUnit⟩⟩

/-- A bundled `(R.ring, S.ring)`-bimodule, forming a `1`-morphism `R ⟶ S` in the bicategory
of unital rings and bimodules. -/
structure Bimod (R S : RingBimod.{u}) : Type (u + 1) where
  /-- The underlying type of elements of the bimodule. -/
  Carrier : Type u
  /-- The additive commutative group structure on the carrier. -/
  [addCommGroup : AddCommGroup Carrier]
  /-- The left `R.ring`-module structure on the carrier. -/
  [leftModule : Module R.ring Carrier]
  /-- The right `S.ring`-module structure (via `S.ringᵐᵒᵖ`) on the carrier. -/
  [rightModule : Module S.ringᵐᵒᵖ Carrier]
  /-- Compatibility of the left `R.ring`-action and right `S.ringᵐᵒᵖ`-action. -/
  [smulComm : SMulCommClass R.ring S.ringᵐᵒᵖ Carrier]

attribute [local instance] Bimod.addCommGroup Bimod.leftModule Bimod.rightModule Bimod.smulComm

/-- Coercion from a bundled bimodule `Bimod R S` to its underlying carrier type. -/
instance {R S : RingBimod.{u}} : CoeSort (Bimod R S) (Type u) :=
  ⟨Bimod.Carrier⟩

attribute [coe] Bimod.Carrier

namespace Bimod

/-- The regular `(R.ring, R.ring)`-bimodule on `R.ring` itself. -/
def id (R : RingBimod.{u}) : Bimod R R where
  Carrier := R.ring

/-- Composition of an `(R.ring, S.ring)`-bimodule `M` and an `(S.ring, T.ring)`-bimodule `N`
via the balanced tensor product over `S.ring`. -/
def comp {R S T : RingBimod.{u}} (M : Bimod R S) (N : Bimod S T) : Bimod R T where
  Carrier := BalancedTensorProduct ℤ S.ring M N
  leftModule := BalancedTensorProduct.leftModule R.ring
  rightModule := BalancedTensorProduct.rightModule T.ringᵐᵒᵖ
  smulComm := BalancedTensorProduct.outerSMulCommClass R.ring T.ringᵐᵒᵖ

/-- A pure tensor in the balanced tensor composition `Bimod.comp M N`. -/
def tmul {R S T : RingBimod.{u}} {M : Bimod R S} {N : Bimod S T}
    (m : M) (n : N) : Bimod.comp M N :=
  BalancedTensorProduct.tmul ℤ S.ring m n

/-- The balancing relation `tmul (op s • m) n = tmul m (s • n)` in `Bimod.comp M N`. -/
theorem tmul_balance {R S T : RingBimod.{u}} {M : Bimod R S} {N : Bimod S T}
    (s : S.ring) (m : M) (n : N) :
    tmul (op s • m) n = tmul m (s • n) :=
  BalancedTensorProduct.balance ℤ S.ring s m n

/-- Left additivity of `Bimod.tmul`. -/
theorem add_tmul {R S T : RingBimod.{u}} {M : Bimod R S} {N : Bimod S T}
    (m₁ m₂ : M) (n : N) :
    tmul (m₁ + m₂) n = tmul m₁ n + tmul m₂ n :=
  BalancedTensorProduct.add_tmul ℤ S.ring m₁ m₂ n

/-- Right additivity of `Bimod.tmul`. -/
theorem tmul_add {R S T : RingBimod.{u}} {M : Bimod R S} {N : Bimod S T}
    (m : M) (n₁ n₂ : N) :
    tmul m (n₁ + n₂) = tmul m n₁ + tmul m n₂ :=
  BalancedTensorProduct.tmul_add ℤ S.ring m n₁ n₂

/-- Induction principle on `Bimod.comp M N` by pure tensors and addition. -/
private theorem comp_induction_on {R S T : RingBimod.{u}} {M : Bimod R S} {N : Bimod S T}
    {P : Bimod.comp M N → Prop} (x : Bimod.comp M N)
    (ht : ∀ (m : M) (n : N), P (tmul m n))
    (ha : ∀ x y : Bimod.comp M N, P x → P y → P (x + y)) : P x := by
  induction x using BalancedTensorProduct.induction_on with
  | ht m n => exact ht m n
  | ha a b ha' hb' => exact ha a b ha' hb'

end Bimod

/-! ### 2-Morphisms and Hom-Categories -/

/-- A homomorphism of `(R.ring, S.ring)`-bimodules, forming a `2`-morphism in `RingBimod`. -/
@[ext]
structure BimodHom {R S : RingBimod.{u}} (M N : Bimod R S) : Type u where
  /-- The underlying additive group homomorphism. -/
  toAddMonoidHom : M →+ N
  /-- Preservation of the left `R.ring`-action. -/
  map_smul_left : ∀ (r : R.ring) (m : M), toAddMonoidHom (r • m) = r • toAddMonoidHom m
  /-- Preservation of the right `S.ringᵐᵒᵖ`-action. -/
  map_smul_right : ∀ (s : S.ringᵐᵒᵖ) (m : M), toAddMonoidHom (s • m) = s • toAddMonoidHom m

namespace BimodHom

/-- Function-like coercion for `(R.ring, S.ring)`-bimodule homomorphisms. -/
instance {R S : RingBimod.{u}} {M N : Bimod R S} : FunLike (BimodHom M N) M N where
  coe f := f.toAddMonoidHom
  coe_injective _ _ h := BimodHom.ext (DFunLike.coe_injective h)

/-- Bimodule homomorphisms preserve addition and zero. -/
instance {R S : RingBimod.{u}} {M N : Bimod R S} : AddMonoidHomClass (BimodHom M N) M N where
  map_add f := f.toAddMonoidHom.map_add'
  map_zero f := f.toAddMonoidHom.map_zero'

@[simp]
theorem coe_toAddMonoidHom {R S : RingBimod.{u}} {M N : Bimod R S} (f : BimodHom M N) :
    (f.toAddMonoidHom : M → N) = f := rfl

@[simp]
theorem coe_mk {R S : RingBimod.{u}} {M N : Bimod R S} (f : M →+ N)
    (hl : ∀ (r : R.ring) (m : M), f (r • m) = r • f m)
    (hr : ∀ (s : S.ringᵐᵒᵖ) (m : M), f (s • m) = s • f m) :
    ((⟨f, hl, hr⟩ : BimodHom M N) : M → N) = f := rfl

/-- The underlying `ℤ`-linear map of a bimodule homomorphism. -/
def toIntLinearMap {R S : RingBimod.{u}} {M N : Bimod R S} (f : BimodHom M N) : M →ₗ[ℤ] N :=
  f.toAddMonoidHom.toIntLinearMap

@[simp]
theorem toIntLinearMap_apply {R S : RingBimod.{u}} {M N : Bimod R S}
    (f : BimodHom M N) (m : M) :
    f.toIntLinearMap m = f m := rfl

/-- Construct a bimodule homomorphism from a `ℤ`-linear map preserving both outer actions. -/
def ofIntLinearMap {R S : RingBimod.{u}} {M N : Bimod R S} (f : M →ₗ[ℤ] N)
    (hl : ∀ (r : R.ring) (m : M), f (r • m) = r • f m)
    (hr : ∀ (s : S.ringᵐᵒᵖ) (m : M), f (s • m) = s • f m) : BimodHom M N where
  toAddMonoidHom := f.toAddMonoidHom
  map_smul_left := hl
  map_smul_right := hr

@[simp]
theorem ofIntLinearMap_apply {R S : RingBimod.{u}} {M N : Bimod R S} (f : M →ₗ[ℤ] N)
    (hl : ∀ (r : R.ring) (m : M), f (r • m) = r • f m)
    (hr : ∀ (s : S.ringᵐᵒᵖ) (m : M), f (s • m) = s • f m) (m : M) :
    ofIntLinearMap f hl hr m = f m := rfl

end BimodHom

namespace Bimod

/-- Category structure on `(R.ring, S.ring)`-bimodules with `BimodHom` as morphisms. -/
instance instCategory {R S : RingBimod.{u}} : Category.{u} (Bimod R S) where
  Hom M N := BimodHom M N
  id M :=
    { toAddMonoidHom := AddMonoidHom.id M
      map_smul_left := fun _ _ ↦ rfl
      map_smul_right := fun _ _ ↦ rfl }
  comp f g :=
    { toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
      map_smul_left := fun r m ↦ by
        dsimp only [AddMonoidHom.comp_apply]
        rw [f.map_smul_left, g.map_smul_left]
      map_smul_right := fun s m ↦ by
        dsimp only [AddMonoidHom.comp_apply]
        rw [f.map_smul_right, g.map_smul_right] }

/-- Concrete category structure on `Bimod R S` via `BimodHom`. -/
instance instConcreteCategory {R S : RingBimod.{u}} :
    ConcreteCategory.{u} (Bimod R S) (fun M N ↦ BimodHom M N) where
  hom f := f
  ofHom f := f

/-- Two morphisms in `Bimod R S` are equal if they agree pointwise. -/
@[ext]
theorem hom_ext {R S : RingBimod.{u}} {M N : Bimod R S} {f g : M ⟶ N}
    (h : ∀ m : M, f m = g m) : f = g :=
  BimodHom.ext (AddMonoidHom.ext h)

@[simp]
theorem id_apply {R S : RingBimod.{u}} (M : Bimod R S) (m : M) :
    (𝟙 M : M ⟶ M) m = m := rfl

@[simp]
theorem comp_apply {R S : RingBimod.{u}} {M N P : Bimod R S}
    (f : M ⟶ N) (g : N ⟶ P) (m : M) :
    (f ≫ g) m = g (f m) := rfl

@[simp]
theorem hom_map_smul_left {R S : RingBimod.{u}} {M N : Bimod R S}
    (f : M ⟶ N) (r : R.ring) (m : M) :
    f (r • m) = r • f m :=
  f.map_smul_left r m

@[simp]
theorem hom_map_smul_right {R S : RingBimod.{u}} {M N : Bimod R S}
    (f : M ⟶ N) (s : S.ringᵐᵒᵖ) (m : M) :
    f (s • m) = s • f m :=
  f.map_smul_right s m

/-- Construct a bimodule isomorphism from a `ℤ`-linear equivalence preserving both actions. -/
def isoOfLinearEquiv {R S : RingBimod.{u}} {M N : Bimod R S}
    (e : M ≃ₗ[ℤ] N)
    (hl : ∀ (r : R.ring) (m : M), e (r • m) = r • e m)
    (hr : ∀ (s : S.ringᵐᵒᵖ) (m : M), e (s • m) = s • e m) : M ≅ N where
  hom := BimodHom.ofIntLinearMap e.toLinearMap hl hr
  inv := BimodHom.ofIntLinearMap e.symm.toLinearMap
    (fun r n ↦ e.injective (by simp [hl]))
    (fun s n ↦ e.injective (by simp [hr]))
  hom_inv_id := hom_ext fun m ↦ e.symm_apply_apply m
  inv_hom_id := hom_ext fun n ↦ e.apply_symm_apply n

@[simp]
theorem isoOfLinearEquiv_hom_apply {R S : RingBimod.{u}} {M N : Bimod R S}
    (e : M ≃ₗ[ℤ] N)
    (hl : ∀ (r : R.ring) (m : M), e (r • m) = r • e m)
    (hr : ∀ (s : S.ringᵐᵒᵖ) (m : M), e (s • m) = s • e m) (m : M) :
    (isoOfLinearEquiv e hl hr).hom m = e m := rfl

@[simp]
theorem isoOfLinearEquiv_inv_apply {R S : RingBimod.{u}} {M N : Bimod R S}
    (e : M ≃ₗ[ℤ] N)
    (hl : ∀ (r : R.ring) (m : M), e (r • m) = r • e m)
    (hr : ∀ (s : S.ringᵐᵒᵖ) (m : M), e (s • m) = s • e m) (n : N) :
    (isoOfLinearEquiv e hl hr).inv n = e.symm n := rfl

/-- Extensionality for bimodule homomorphisms out of a composed bimodule `Bimod.comp M N`. -/
theorem comp_hom_ext {R S T : RingBimod.{u}} {M : Bimod R S} {N : Bimod S T}
    {P : Bimod R T} {f g : Bimod.comp M N ⟶ P}
    (h : ∀ (m : M) (n : N), f (tmul m n) = g (tmul m n)) :
    f = g := by
  have hlin : f.toIntLinearMap = g.toIntLinearMap :=
    BalancedTensorProduct.hom_ext h
  exact hom_ext fun z ↦ congrArg (fun φ ↦ φ z) hlin

/-- Extensionality for bimodule homomorphisms out of `Bimod.comp (Bimod.comp M N) P`. -/
theorem comp_threefold_ext {R S T U : RingBimod.{u}}
    {M : Bimod R S} {N : Bimod S T} {P : Bimod T U} {Q : Bimod R U}
    {f g : Bimod.comp (Bimod.comp M N) P ⟶ Q}
    (h : ∀ (m : M) (n : N) (p : P), f (tmul (tmul m n) p) = g (tmul (tmul m n) p)) :
    f = g := by
  have hlin : f.toIntLinearMap = g.toIntLinearMap :=
    BalancedTensorProduct.ext_threefold h
  exact hom_ext fun z ↦ congrArg (fun φ ↦ φ z) hlin

/-- Extensionality for bimodule homomorphisms out of `Bimod.comp M (Bimod.comp N P)`. -/
theorem comp_right_threefold_ext {R S T U : RingBimod.{u}}
    {M : Bimod R S} {N : Bimod S T} {P : Bimod T U} {Q : Bimod R U}
    {f g : Bimod.comp M (Bimod.comp N P) ⟶ Q}
    (h : ∀ (m : M) (n : N) (p : P), f (tmul m (tmul n p)) = g (tmul m (tmul n p))) :
    f = g := by
  apply comp_hom_ext
  intro m y
  induction y using comp_induction_on with
  | ht n p => exact h m n p
  | ha y z hy hz =>
    rw [tmul_add, map_add, map_add]
    exact congrArg₂ (· + ·) hy hz

/-- Extensionality for bimodule homomorphisms out of a left-associated fourfold composition. -/
theorem comp_fourfold_ext {R S T U V : RingBimod.{u}}
    {M : Bimod R S} {N : Bimod S T} {P : Bimod T U} {Q : Bimod U V} {L : Bimod R V}
    {f g : Bimod.comp (Bimod.comp (Bimod.comp M N) P) Q ⟶ L}
    (h : ∀ (m : M) (n : N) (p : P) (q : Q),
      f (tmul (tmul (tmul m n) p) q) = g (tmul (tmul (tmul m n) p) q)) :
    f = g := by
  have hlin : f.toIntLinearMap = g.toIntLinearMap :=
    BalancedTensorProduct.ext_fourfold h
  exact hom_ext fun z ↦ congrArg (fun φ ↦ φ z) hlin

end Bimod

/-! ### Bicategory Structure on `RingBimod` -/

/-- Underlying `CategoryStruct` on `RingBimod` with bimodules as `1`-morphisms, regular
bimodules as identities, and balanced tensor products as composition. -/
instance instCategoryStructRingBimod : CategoryStruct.{u + 1} RingBimod.{u} where
  Hom := Bimod
  id := Bimod.id
  comp := Bimod.comp

/-- Coercion from a `1`-morphism `M : R ⟶ S` in `RingBimod` to its underlying carrier type. -/
instance {R S : RingBimod.{u}} : CoeSort (R ⟶ S) (Type u) :=
  ⟨Bimod.Carrier⟩

/-- Category structure on the `1`-morphisms `R ⟶ S` in `RingBimod`. -/
instance {R S : RingBimod.{u}} : Category.{u} (R ⟶ S) :=
  inferInstanceAs (Category.{u} (Bimod R S))

/-- Concrete category structure on the `1`-morphisms `R ⟶ S` in `RingBimod`. -/
instance {R S : RingBimod.{u}} :
    ConcreteCategory.{u} (R ⟶ S) (fun M N ↦ BimodHom M N) where
  hom f := f
  ofHom f := f

/-- Multiplicative unit `1` on the carrier of the identity bimodule `𝟙 R`. -/
instance {R : RingBimod.{u}} : One (Bimod.Carrier (𝟙 R)) :=
  inferInstanceAs (One R.ring)

namespace Bimod

/-- Left whiskering for bimodule homomorphisms. -/
def whiskerLeft {R S T : RingBimod.{u}} (M : Bimod R S) {N N' : Bimod S T}
    (η : N ⟶ N') : M.comp N ⟶ M.comp N' :=
  BimodHom.ofIntLinearMap
    (BalancedTensorProduct.map (A := S.ring) LinearMap.id η.toIntLinearMap
      (fun _ _ ↦ rfl) (fun s n ↦ η.map_smul_left s n))
    (fun r z ↦ BalancedTensorProduct.map_smul_left R.ring _ _ _ _ (fun _ _ ↦ rfl) r z)
    (fun t z ↦ BalancedTensorProduct.map_smul_right T.ringᵐᵒᵖ _ _ _ _
      (fun t' n ↦ η.map_smul_right t' n) t z)

private theorem whiskerLeft_tmul_aux {R S T : RingBimod.{u}} (M : Bimod R S) {N N' : Bimod S T}
    (η : N ⟶ N') (m : M) (n : N) :
    whiskerLeft M η (tmul m n) = tmul m (η n) :=
  BalancedTensorProduct.map_tmul LinearMap.id η.toIntLinearMap
    (fun _ _ ↦ rfl) (fun s x ↦ η.map_smul_left s x) m n

/-- Right whiskering for bimodule homomorphisms. -/
def whiskerRight {R S T : RingBimod.{u}} {M M' : Bimod R S}
    (η : M ⟶ M') (N : Bimod S T) : M.comp N ⟶ M'.comp N :=
  BimodHom.ofIntLinearMap
    (BalancedTensorProduct.map (A := S.ring) η.toIntLinearMap LinearMap.id
      (fun s m ↦ η.map_smul_right (op s) m) (fun _ _ ↦ rfl))
    (fun r z ↦ BalancedTensorProduct.map_smul_left R.ring _ _ _ _
      (fun r' m ↦ η.map_smul_left r' m) r z)
    (fun t z ↦ BalancedTensorProduct.map_smul_right T.ringᵐᵒᵖ _ _ _ _
      (fun _ _ ↦ rfl) t z)

private theorem whiskerRight_tmul_aux {R S T : RingBimod.{u}} {M M' : Bimod R S}
    (η : M ⟶ M') (N : Bimod S T) (m : M) (n : N) :
    whiskerRight η N (tmul m n) = tmul (η m) n :=
  BalancedTensorProduct.map_tmul η.toIntLinearMap LinearMap.id
    (fun s x ↦ η.map_smul_right (op s) x) (fun _ _ ↦ rfl) m n

/-- The associator isomorphism `(M ≫ N) ≫ P ≅ M ≫ (N ≫ P)` for balanced tensor composition of
bimodules. -/
def associator {R S T U : RingBimod.{u}}
    (M : Bimod R S) (N : Bimod S T) (P : Bimod T U) :
    (M.comp N).comp P ≅ M.comp (N.comp P) :=
  isoOfLinearEquiv
    (BalancedTensorProduct.assoc (k := ℤ) (B := S.ring) (C := T.ring)
      (M := M) (N := N) (P := P))
    (fun r z ↦ BalancedTensorProduct.assoc_smul_left R.ring r z)
    (fun u z ↦ BalancedTensorProduct.assoc_smul_right U.ringᵐᵒᵖ u z)

private theorem associator_hom_tmul_aux {R S T U : RingBimod.{u}}
    (M : Bimod R S) (N : Bimod S T) (P : Bimod T U) (m : M) (n : N) (p : P) :
    (associator M N P).hom (tmul (tmul m n) p) = tmul m (tmul n p) :=
  BalancedTensorProduct.assoc_tmul m n p

private theorem associator_inv_tmul_aux {R S T U : RingBimod.{u}}
    (M : Bimod R S) (N : Bimod S T) (P : Bimod T U) (m : M) (n : N) (p : P) :
    (associator M N P).inv (tmul m (tmul n p)) = tmul (tmul m n) p :=
  BalancedTensorProduct.assoc_symm_tmul m n p

/-- The left unitor isomorphism `𝟙 R ≫ M ≅ M` for balanced tensor composition. -/
noncomputable def leftUnitor {R S : RingBimod.{u}} (M : Bimod R S) :
    (Bimod.id R).comp M ≅ M :=
  isoOfLinearEquiv
    (BalancedTensorProduct.lid ℤ R.ring M)
    (fun r z ↦ BalancedTensorProduct.lid_smul_left ℤ R.ring M r z)
    (fun s z ↦ BalancedTensorProduct.lid_smul_right ℤ R.ring M S.ringᵐᵒᵖ s z)

private theorem leftUnitor_hom_tmul_aux {R S : RingBimod.{u}} (M : Bimod R S)
    (r : R.ring) (m : M) :
    (leftUnitor M).hom (tmul (M := Bimod.id R) r m) = r • m :=
  BalancedTensorProduct.lid_tmul ℤ R.ring M r m

private theorem leftUnitor_inv_apply_aux {R S : RingBimod.{u}} (M : Bimod R S) (m : M) :
    (leftUnitor M).inv m = tmul (M := Bimod.id R) (1 : R.ring) m :=
  BalancedTensorProduct.lid_symm_apply ℤ R.ring M m

/-- The right unitor isomorphism `M ≫ 𝟙 S ≅ M` for balanced tensor composition. -/
noncomputable def rightUnitor {R S : RingBimod.{u}} (M : Bimod R S) :
    M.comp (Bimod.id S) ≅ M :=
  isoOfLinearEquiv
    (BalancedTensorProduct.rid ℤ S.ring M)
    (fun r z ↦ BalancedTensorProduct.rid_smul_left ℤ S.ring M R.ring r z)
    (fun s z ↦ BalancedTensorProduct.rid_smul_right ℤ S.ring M s z)

private theorem rightUnitor_hom_tmul_aux {R S : RingBimod.{u}} (M : Bimod R S)
    (m : M) (s : S.ring) :
    (rightUnitor M).hom (tmul (N := Bimod.id S) m s) = op s • m :=
  BalancedTensorProduct.rid_tmul ℤ S.ring M m s

private theorem rightUnitor_inv_apply_aux {R S : RingBimod.{u}} (M : Bimod R S) (m : M) :
    (rightUnitor M).inv m = tmul (N := Bimod.id S) m (1 : S.ring) :=
  BalancedTensorProduct.rid_symm_apply ℤ S.ring M m

end Bimod

/-- Unital rings, bimodules, and bimodule homomorphisms form a bicategory with composition
given by `TauCeti.BalancedTensorProduct`. -/
noncomputable instance instBicategoryRingBimod : Bicategory.{u, u + 1} RingBimod.{u} where
  homCategory _ _ := inferInstance
  whiskerLeft M _ _ η := Bimod.whiskerLeft M η
  whiskerRight η N := Bimod.whiskerRight η N
  associator M N P := Bimod.associator M N P
  leftUnitor M := Bimod.leftUnitor M
  rightUnitor M := Bimod.rightUnitor M
  whiskerLeft_id := by
    intro _ _ _ M N
    apply Bimod.comp_hom_ext
    intro m n
    change Bimod.whiskerLeft M (𝟙 N) (Bimod.tmul m n) = (𝟙 (M.comp N)) (Bimod.tmul m n)
    rw [Bimod.whiskerLeft_tmul_aux, Bimod.id_apply, Bimod.id_apply]
  whiskerLeft_comp := by
    intro _ _ _ M N P Q η θ
    apply Bimod.comp_hom_ext
    intro m n
    change Bimod.whiskerLeft M (η ≫ θ) (Bimod.tmul m n) =
      (Bimod.whiskerLeft M η ≫ Bimod.whiskerLeft M θ) (Bimod.tmul m n)
    rw [Bimod.whiskerLeft_tmul_aux, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      Bimod.whiskerLeft_tmul_aux, Bimod.whiskerLeft_tmul_aux]
  id_whiskerLeft := by
    intro R S M N η
    apply Bimod.comp_hom_ext
    intro r m
    let r' : R.ring := r
    change Bimod.whiskerLeft (Bimod.id R) η (Bimod.tmul (M := Bimod.id R) r' m) =
      ((Bimod.leftUnitor M).hom ≫ η ≫ (Bimod.leftUnitor N).inv)
        (Bimod.tmul (M := Bimod.id R) r' m)
    rw [Bimod.whiskerLeft_tmul_aux, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      Bimod.leftUnitor_hom_tmul_aux]
    have hleft : (ConcreteCategory.hom η) (r' • m) = r' • (ConcreteCategory.hom η) m :=
      (ConcreteCategory.hom η).map_smul_left r' m
    rw [hleft, Bimod.leftUnitor_inv_apply_aux]
    have hbal := Bimod.tmul_balance (R := R) (S := R) (T := S)
      (M := Bimod.id R) (N := N) r' (1 : R.ring) ((ConcreteCategory.hom η) m)
    change Bimod.tmul (M := Bimod.id R) r' ((ConcreteCategory.hom η) m) =
      Bimod.tmul (M := Bimod.id R) (1 : R.ring) (r' • (ConcreteCategory.hom η) m)
    rw [← hbal]
    change Bimod.tmul (M := Bimod.id R) r' ((ConcreteCategory.hom η) m) =
      Bimod.tmul (M := Bimod.id R) ((1 : R.ring) * r') ((ConcreteCategory.hom η) m)
    rw [one_mul]
  comp_whiskerLeft := by
    intro _ _ _ _ M N P P' η
    apply Bimod.comp_threefold_ext
    intro m n p
    change Bimod.whiskerLeft (Bimod.comp M N) η (Bimod.tmul (Bimod.tmul m n) p) =
      ((Bimod.associator M N P).hom ≫ Bimod.whiskerLeft M (Bimod.whiskerLeft N η) ≫
        (Bimod.associator M N P').inv) (Bimod.tmul (Bimod.tmul m n) p)
    simp only [Bimod.whiskerLeft_tmul_aux, ConcreteCategory.comp_apply,
      Bimod.associator_hom_tmul_aux, Bimod.associator_inv_tmul_aux]
  id_whiskerRight := by
    intro _ _ _ M N
    apply Bimod.comp_hom_ext
    intro m n
    change Bimod.whiskerRight (𝟙 M) N (Bimod.tmul m n) = (𝟙 (M.comp N)) (Bimod.tmul m n)
    rw [Bimod.whiskerRight_tmul_aux, Bimod.id_apply, Bimod.id_apply]
  comp_whiskerRight := by
    intro _ _ _ M N P η θ Q
    apply Bimod.comp_hom_ext
    intro m p
    change Bimod.whiskerRight (η ≫ θ) Q (Bimod.tmul m p) =
      (Bimod.whiskerRight η Q ≫ Bimod.whiskerRight θ Q) (Bimod.tmul m p)
    rw [Bimod.whiskerRight_tmul_aux, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      Bimod.whiskerRight_tmul_aux, Bimod.whiskerRight_tmul_aux]
  whiskerRight_id := by
    intro R S M N η
    apply Bimod.comp_hom_ext
    intro m s
    let s' : S.ring := s
    change Bimod.whiskerRight η (Bimod.id S) (Bimod.tmul (N := Bimod.id S) m s') =
      ((Bimod.rightUnitor M).hom ≫ η ≫ (Bimod.rightUnitor N).inv)
        (Bimod.tmul (N := Bimod.id S) m s')
    rw [Bimod.whiskerRight_tmul_aux, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      Bimod.rightUnitor_hom_tmul_aux]
    have hright : (ConcreteCategory.hom η) (op s' • m) = op s' • (ConcreteCategory.hom η) m :=
      (ConcreteCategory.hom η).map_smul_right (op s') m
    rw [hright, Bimod.rightUnitor_inv_apply_aux]
    have hbal := Bimod.tmul_balance (R := R) (S := S) (T := S)
      (M := N) (N := Bimod.id S) s' ((ConcreteCategory.hom η) m) (1 : S.ring)
    change Bimod.tmul (N := Bimod.id S) ((ConcreteCategory.hom η) m) s' =
      Bimod.tmul (N := Bimod.id S) (op s' • (ConcreteCategory.hom η) m) (1 : S.ring)
    rw [hbal]
    change Bimod.tmul (N := Bimod.id S) ((ConcreteCategory.hom η) m) s' =
      Bimod.tmul (N := Bimod.id S) ((ConcreteCategory.hom η) m) (s' * (1 : S.ring))
    rw [mul_one]
  whiskerRight_comp := by
    intro _ _ _ _ M M' η N P
    apply Bimod.comp_right_threefold_ext
    intro m n p
    change Bimod.whiskerRight η (Bimod.comp N P) (Bimod.tmul m (Bimod.tmul n p)) =
      ((Bimod.associator M N P).inv ≫ Bimod.whiskerRight (Bimod.whiskerRight η N) P ≫
        (Bimod.associator M' N P).hom) (Bimod.tmul m (Bimod.tmul n p))
    simp only [Bimod.whiskerRight_tmul_aux, ConcreteCategory.comp_apply,
      Bimod.associator_inv_tmul_aux, Bimod.associator_hom_tmul_aux]
  whisker_assoc := by
    intro _ _ _ _ M N N' η P
    apply Bimod.comp_threefold_ext
    intro m n p
    change Bimod.whiskerRight (Bimod.whiskerLeft M η) P (Bimod.tmul (Bimod.tmul m n) p) =
      ((Bimod.associator M N P).hom ≫ Bimod.whiskerLeft M (Bimod.whiskerRight η P) ≫
        (Bimod.associator M N' P).inv) (Bimod.tmul (Bimod.tmul m n) p)
    simp only [Bimod.whiskerRight_tmul_aux, Bimod.whiskerLeft_tmul_aux,
      ConcreteCategory.comp_apply, Bimod.associator_hom_tmul_aux, Bimod.associator_inv_tmul_aux]
  whisker_exchange := by
    intro _ _ _ M M' N N' η θ
    apply Bimod.comp_hom_ext
    intro m n
    change (Bimod.whiskerLeft M θ ≫ Bimod.whiskerRight η N') (Bimod.tmul m n) =
      (Bimod.whiskerRight η N ≫ Bimod.whiskerLeft M' θ) (Bimod.tmul m n)
    simp only [ConcreteCategory.comp_apply, Bimod.whiskerLeft_tmul_aux,
      Bimod.whiskerRight_tmul_aux]
  pentagon := by
    intro _ _ _ _ _ M N P Q
    apply Bimod.comp_fourfold_ext
    intro m n p q
    change (Bimod.whiskerRight (Bimod.associator M N P).hom Q ≫
        (Bimod.associator M (Bimod.comp N P) Q).hom ≫
        Bimod.whiskerLeft M (Bimod.associator N P Q).hom)
        (Bimod.tmul (Bimod.tmul (Bimod.tmul m n) p) q) =
      ((Bimod.associator (Bimod.comp M N) P Q).hom ≫
        (Bimod.associator M N (Bimod.comp P Q)).hom)
        (Bimod.tmul (Bimod.tmul (Bimod.tmul m n) p) q)
    simp only [ConcreteCategory.comp_apply, Bimod.whiskerRight_tmul_aux,
      Bimod.associator_hom_tmul_aux, Bimod.whiskerLeft_tmul_aux]
  triangle := by
    intro R S T M N
    change (Bimod.associator M (Bimod.id S) N).hom ≫ Bimod.whiskerLeft M (Bimod.leftUnitor N).hom =
      Bimod.whiskerRight (Bimod.rightUnitor M).hom N
    apply Bimod.comp_threefold_ext
    intro m s n
    let s' : S.ring := s
    change Bimod.whiskerLeft M (Bimod.leftUnitor N).hom
        ((Bimod.associator M (Bimod.id S) N).hom (Bimod.tmul (Bimod.tmul m s) n)) =
      Bimod.whiskerRight (Bimod.rightUnitor M).hom N (Bimod.tmul (Bimod.tmul m s) n)
    have hL : (Bimod.leftUnitor N).hom (Bimod.tmul (M := Bimod.id S) s' n) = s' • n :=
      Bimod.leftUnitor_hom_tmul_aux N s' n
    have hR : (Bimod.rightUnitor M).hom (Bimod.tmul (N := Bimod.id S) m s') = op s' • m :=
      Bimod.rightUnitor_hom_tmul_aux M m s'
    rw [Bimod.associator_hom_tmul_aux, Bimod.whiskerLeft_tmul_aux, hL,
      Bimod.whiskerRight_tmul_aux, hR]
    exact (Bimod.tmul_balance s' m n).symm

section BicategorySimp

open scoped Bicategory

@[simp]
theorem Bimod.whiskerLeft_tmul {R S T : RingBimod.{u}} (M : R ⟶ S) {N N' : S ⟶ T}
    (η : N ⟶ N') (m : M) (n : N) :
    (M ◁ η) (Bimod.tmul m n) = Bimod.tmul m (η n) :=
  Bimod.whiskerLeft_tmul_aux M η m n

@[simp]
theorem Bimod.whiskerRight_tmul {R S T : RingBimod.{u}} {M M' : R ⟶ S}
    (η : M ⟶ M') (N : S ⟶ T) (m : M) (n : N) :
    (η ▷ N) (Bimod.tmul m n) = Bimod.tmul (η m) n :=
  Bimod.whiskerRight_tmul_aux η N m n

@[simp]
theorem Bimod.associator_hom_tmul {R S T U : RingBimod.{u}}
    (M : R ⟶ S) (N : S ⟶ T) (P : T ⟶ U) (m : M) (n : N) (p : P) :
    (α_ M N P).hom (Bimod.tmul (Bimod.tmul m n) p) = Bimod.tmul m (Bimod.tmul n p) :=
  Bimod.associator_hom_tmul_aux M N P m n p

@[simp]
theorem Bimod.associator_inv_tmul {R S T U : RingBimod.{u}}
    (M : R ⟶ S) (N : S ⟶ T) (P : T ⟶ U) (m : M) (n : N) (p : P) :
    (α_ M N P).inv (Bimod.tmul m (Bimod.tmul n p)) = Bimod.tmul (Bimod.tmul m n) p :=
  Bimod.associator_inv_tmul_aux M N P m n p

@[simp]
theorem Bimod.leftUnitor_hom_tmul {R S : RingBimod.{u}} (M : R ⟶ S)
    (r : R.ring) (m : M) :
    (λ_ M).hom (Bimod.tmul (M := Bimod.id R) r m) = r • m :=
  Bimod.leftUnitor_hom_tmul_aux M r m

@[simp]
theorem Bimod.leftUnitor_inv_apply {R S : RingBimod.{u}} (M : R ⟶ S) (m : M) :
    (λ_ M).inv m = Bimod.tmul (M := Bimod.id R) (1 : R.ring) m :=
  Bimod.leftUnitor_inv_apply_aux M m

@[simp]
theorem Bimod.rightUnitor_hom_tmul {R S : RingBimod.{u}} (M : R ⟶ S)
    (m : M) (s : S.ring) :
    (ρ_ M).hom (Bimod.tmul (N := Bimod.id S) m s) = op s • m :=
  Bimod.rightUnitor_hom_tmul_aux M m s

@[simp]
theorem Bimod.rightUnitor_inv_apply {R S : RingBimod.{u}} (M : R ⟶ S) (m : M) :
    (ρ_ M).inv m = Bimod.tmul (N := Bimod.id S) m (1 : S.ring) :=
  Bimod.rightUnitor_inv_apply_aux M m

end BicategorySimp

/-! ### Endomorphisms of the Identity Bimodule and the Center -/

/-- Endomorphisms of a bimodule form a monoid under functional composition `g ≫ f`. -/
instance instMonoidBimodEnd {R S : RingBimod.{u}} (M : Bimod R S) : Monoid (M ⟶ M) where
  mul f g := g ≫ f
  one := 𝟙 M
  mul_assoc _ _ _ := (Category.assoc _ _ _).symm
  one_mul _ := Category.comp_id _
  mul_one _ := Category.id_comp _

/-- Endomorphisms of a `1`-morphism `M : R ⟶ S` form a monoid under functional composition. -/
instance instMonoidHomEnd {R S : RingBimod.{u}} (M : R ⟶ S) : Monoid (M ⟶ M) where
  mul f g := g ≫ f
  one := 𝟙 M
  mul_assoc _ _ _ := (Category.assoc _ _ _).symm
  one_mul _ := Category.comp_id _
  mul_one _ := Category.id_comp _

@[simp]
theorem bimodHom_one_eq_id {R S : RingBimod.{u}} (M : Bimod R S) :
    (1 : M ⟶ M) = 𝟙 M := rfl

@[simp]
theorem bimodHom_mul_eq_comp {R S : RingBimod.{u}} {M : Bimod R S} (f g : M ⟶ M) :
    f * g = g ≫ f := rfl

/-- Any endomorphism `f` of the regular `(R, R)`-bimodule acts by right multiplication by `f 1`,
expressed via the left `R.ring`-action `a • f 1`. -/
theorem bimodEndId_apply {R : RingBimod.{u}} (f : (𝟙 R : Bimod R R) ⟶ 𝟙 R) (a : R.ring) :
    f a = a • f (1 : R.ring) := by
  have h := (ConcreteCategory.hom f).map_smul_left a (1 : R.ring)
  have h' : f a = f (a • (1 : ↑(𝟙 R : Bimod R R))) :=
    congrArg (fun x : R.ring ↦ f x) (mul_one a).symm
  exact h'.trans h

/-- Any endomorphism `f` of the regular `(R, R)`-bimodule acts by left multiplication by `f 1`,
expressed via the right `R.ring`-action `op a • f 1`. -/
theorem bimodEndId_apply_comm {R : RingBimod.{u}} (f : (𝟙 R : Bimod R R) ⟶ 𝟙 R) (a : R.ring) :
    f a = op a • f (1 : R.ring) := by
  have h := (ConcreteCategory.hom f).map_smul_right (op a) (1 : R.ring)
  have h' : f a = f (op a • (1 : ↑(𝟙 R : Bimod R R))) :=
    congrArg (fun x : R.ring ↦ f x) (one_mul a).symm
  exact h'.trans h

/-- Evaluating an endomorphism `f` of the regular `(R, R)`-bimodule at `1` yields a central
element of `R.ring`. -/
theorem bimodEndId_apply_one_mem_center (R : RingBimod.{u})
    (f : (𝟙 R : Bimod R R) ⟶ 𝟙 R) : (f 1 : R.ring) ∈ Submonoid.center R.ring :=
  (Submonoid.mem_center_iff (M := R.ring)).mpr fun a ↦ by
    let z : R.ring := f 1
    have h1 : (f a : R.ring) = a * z := bimodEndId_apply f a
    have h2 : (f a : R.ring) = z * a := bimodEndId_apply_comm f a
    exact h1.symm.trans h2

/-- The canonical multiplicative isomorphism between endomorphisms of the identity bimodule
`𝟙 R : Bimod R R` and the multiplicative center `Submonoid.center R.ring`. -/
def bimodEndIdEquivCenter (R : RingBimod.{u}) :
    ((𝟙 R : Bimod R R) ⟶ 𝟙 R) ≃* Submonoid.center R.ring where
  toFun f := ⟨f 1, bimodEndId_apply_one_mem_center R f⟩
  invFun z :=
    { toAddMonoidHom := AddMonoidHom.mulRight z.1
      map_smul_left := fun r a ↦ mul_assoc r a z.1
      map_smul_right := fun s a ↦ by
        let a' : R.ring := a
        change (a' * unop s) * z.1 = (a' * z.1) * unop s
        rw [mul_assoc, (z.2.comm (unop s)).symm, ← mul_assoc] }
  left_inv f := Bimod.hom_ext fun a ↦ (bimodEndId_apply f a).symm
  right_inv z := Subtype.ext (one_mul z.1)
  map_mul' f g := Subtype.ext <| by
    let z₁ : R.ring := f 1
    let z₂ : R.ring := g 1
    have hmul : ((f * g) (1 : R.ring) : R.ring) = z₂ * z₁ := bimodEndId_apply f z₂
    change ((f * g) (1 : R.ring) : R.ring) = z₁ * z₂
    rw [hmul]
    exact ((bimodEndId_apply_one_mem_center R f).comm z₂).symm

/-- Endomorphisms of the regular `(R, R)`-bimodule commute under composition. -/
instance instIsMulCommutativeBimodEndId (R : RingBimod.{u}) :
    IsMulCommutative ((𝟙 R : Bimod R R) ⟶ 𝟙 R) :=
  ⟨⟨fun f g ↦ (bimodEndIdEquivCenter R).injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

@[simp]
theorem bimodEndIdEquivCenter_apply_coe (R : RingBimod.{u})
    (f : (𝟙 R : Bimod R R) ⟶ 𝟙 R) :
    ((bimodEndIdEquivCenter R f : Submonoid.center R.ring) : R.ring) = f 1 := rfl

@[simp]
theorem bimodEndIdEquivCenter_symm_apply_apply (R : RingBimod.{u})
    (z : Submonoid.center R.ring) (a : R.ring) :
    (bimodEndIdEquivCenter R).symm z a = a * z.1 := rfl

/-- Composition `f ≫ g` in `𝟙 R ⟶ 𝟙 R` also maps to multiplication in `Submonoid.center R.ring`. -/
theorem bimodEndIdEquivCenter_comp (R : RingBimod.{u})
    (f g : (𝟙 R : Bimod R R) ⟶ 𝟙 R) :
    bimodEndIdEquivCenter R (f ≫ g) =
      bimodEndIdEquivCenter R f * bimodEndIdEquivCenter R g := by
  change bimodEndIdEquivCenter R (g * f) = _
  rw [map_mul, mul_comm]

/-! ### Non-degenerate Noncommutative Witness -/

/-- The `2 × 2` integer matrix ring as a `RingBimod` witness. -/
def matTwoIntRingBimod : RingBimod.{0} :=
  ⟨RingCat.of (Matrix (Fin 2) (Fin 2) ℤ)⟩

/-- `matTwoIntRingBimod.ring` is noncommutative: elementary matrices fail to commute. -/
theorem matTwoIntRingBimod_noncomm :
    ∃ a b : matTwoIntRingBimod.ring, a * b ≠ b * a := by
  let a : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single (0 : Fin 2) 1 (1 : ℤ)
  let b : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single (1 : Fin 2) 0 (1 : ℤ)
  refine ⟨a, b, fun h ↦ ?_⟩
  have h00 : (a * b) 0 0 = (b * a) 0 0 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
  simp [a, b] at h00

/-- Multiplication by the scalar matrix `2 • 1` as an endomorphism of `𝟙 matTwoIntRingBimod`. -/
def matTwoIntScaleTwo :
    (𝟙 matTwoIntRingBimod : Bimod matTwoIntRingBimod matTwoIntRingBimod) ⟶
      𝟙 matTwoIntRingBimod :=
  (bimodEndIdEquivCenter matTwoIntRingBimod).symm
    ⟨Matrix.scalar (Fin 2) (2 : ℤ),
      show Matrix.scalar (Fin 2) (2 : ℤ) ∈ Submonoid.center (Matrix (Fin 2) (Fin 2) ℤ) by
        rw [Matrix.submonoidCenter_eq_scalar_map, Submonoid.center_eq_top]
        exact ⟨2, Submonoid.mem_top 2, rfl⟩⟩

/-- `bimodEndIdEquivCenter matTwoIntRingBimod` sends `matTwoIntScaleTwo` to
`Matrix.scalar (Fin 2) 2`. -/
theorem bimodEndIdEquivCenter_matTwoIntScaleTwo :
    (bimodEndIdEquivCenter matTwoIntRingBimod matTwoIntScaleTwo).1 =
      (Matrix.scalar (Fin 2) (2 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [matTwoIntScaleTwo, MulEquiv.apply_symm_apply]

/-- `matTwoIntScaleTwo` is distinct from the identity `2`-morphism, showing nontriviality of
the center endomorphism monoid of `matTwoIntRingBimod`. -/
theorem matTwoIntScaleTwo_ne_id :
    matTwoIntScaleTwo ≠ 𝟙 (𝟙 matTwoIntRingBimod : Bimod matTwoIntRingBimod matTwoIntRingBimod) := by
  intro h
  have h00 : ((matTwoIntScaleTwo (1 : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 =
      (((𝟙 (𝟙 matTwoIntRingBimod : Bimod matTwoIntRingBimod matTwoIntRingBimod))
        (1 : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 :=
    congrArg (fun φ : (𝟙 matTwoIntRingBimod : Bimod matTwoIntRingBimod matTwoIntRingBimod) ⟶
      𝟙 matTwoIntRingBimod ↦ (φ (1 : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
  have hL : (matTwoIntScaleTwo (1 : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
      2 := by
    change ((1 : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.scalar (Fin 2) (2 : ℤ)) 0 0 = 2
    rw [one_mul, Matrix.scalar_apply]
    simp
  have hR : ((𝟙 (𝟙 matTwoIntRingBimod : Bimod matTwoIntRingBimod matTwoIntRingBimod))
      (1 : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
    change (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1
    simp
  omega

/-- The endomorphism monoid of `𝟙 matTwoIntRingBimod` is nontrivial. -/
instance instNontrivialMatTwoIntEndId :
    Nontrivial ((𝟙 matTwoIntRingBimod : Bimod matTwoIntRingBimod matTwoIntRingBimod) ⟶
      𝟙 matTwoIntRingBimod) :=
  ⟨⟨matTwoIntScaleTwo, 𝟙 _, matTwoIntScaleTwo_ne_id⟩⟩

/-- Negative check: the elementary matrix `E₀₁` does not lie in `Submonoid.center`, hence does
not arise as `f 1` for any `(M₂(ℤ), M₂(ℤ))`-bimodule endomorphism `f` of the regular bimodule. -/
theorem single_zero_one_not_mem_center :
    Matrix.single (0 : Fin 2) 1 (1 : ℤ) ∉ Submonoid.center matTwoIntRingBimod.ring := by
  intro hmem
  let a : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single (0 : Fin 2) 1 (1 : ℤ)
  let b : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single (1 : Fin 2) 0 (1 : ℤ)
  have hcomm : b * a = a * b := Submonoid.mem_center_iff.mp hmem b
  have h00 : (b * a) 0 0 = (a * b) 0 0 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hcomm
  simp [a, b] at h00

end Papers.arxiv_2310_18673
