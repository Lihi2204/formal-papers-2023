module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Fritz, Fabio Gadducci, Paolo
   Perrone, Davide Trotta, "Weakly Markov categories and weakly affine monads",
   arXiv:2303.14049, https://arxiv.org/abs/2303.14049, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2023.16. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.14049/README.md.
-/

public import Papers.arxiv_2303_14049.MeasureMonad
public import Mathlib.CategoryTheory.Monad.Types
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Concrete Monads and Canonical Unit-Object Monoids

This module constructs the concrete lax braided / commutative monads on `Type u` studied in
Section 3.3 of Fritz, Gadducci, Perrone, and Trotta, *Weakly Markov categories and weakly affine
monads* (`arXiv:2303.14049`), together with the canonical monoid structure on `F(1)` induced by a
lax monoidal endofunctor `F` on `Type u` and the explicit multiplicative equivalences identifying
`T(1)` for all five benchmark monads (`M`, `D`, `M*`, `T_A`, and `F`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.14049».NonZeroMeasureCarrier`,
  `Papers.«arxiv-2303.14049».nonZeroMeasureFunctor`,
  `Papers.«arxiv-2303.14049».nonZeroMeasureMonad`,
  `Papers.«arxiv-2303.14049».nonZeroMeasureToMeasure` — the non-zero finitely supported measure
  submonad `M* ⊆ M` on `Type u`, its faithful monoidal submonad inclusion `M* ⟶ M`, and its
  commutative monad instances.
* `Papers.«arxiv-2303.14049».actionFunctor`, `Papers.«arxiv-2303.14049».actionMonad` — the monoid
  action (writer) monad `T_A(X) = A × X` on `Type u`, lax monoidal for `[Monoid A]` and lax
  braided / commutative for `[CommMonoid A]`.
* `Papers.«arxiv-2303.14049».freeAbelianGroupFunctor`,
  `Papers.«arxiv-2303.14049».freeAbelianGroupMonad`,
  `Papers.«arxiv-2303.14049».freeAbelianGroupProd` — the free abelian group monad `F` on `Type u`
  with its bilinear tensor pairing and commutative monad instances.
* `Papers.«arxiv-2303.14049».laxUnitMonoid`,
  `Papers.«arxiv-2303.14049».laxUnitMonoid_one`,
  `Papers.«arxiv-2303.14049».laxUnitMonoid_mul`,
  `Papers.«arxiv-2303.14049».instLaxUnitMonoid`,
  `Papers.«arxiv-2303.14049».instLaxUnitCommMonoid`,
  `Papers.«arxiv-2303.14049».laxUnitMonoidEquivHom` — canonical `Monoid` / `CommMonoid` structure
  on `F(1)` for a lax (braided) monoidal endofunctor `F : Type u ⥤ Type u`, identified with the
  internal monoid structure on `1 ⟶ F(1)`.
* `Papers.«arxiv-2303.14049».measureMonadUnitMulEquiv` (`M(1) ≃* ℝ≥0`),
  `Papers.«arxiv-2303.14049».instUniqueDistMonadUnit`,
  `Papers.«arxiv-2303.14049».distMonadUnitMulEquiv` (`D(1) ≃* PUnit`),
  `Papers.«arxiv-2303.14049».nonZeroMeasureMonadUnitMulEquiv` (`M*(1) ≃* ℝ≥0ˣ`),
  `Papers.«arxiv-2303.14049».instNontrivialNonZeroMeasureMonadUnit`,
  `Papers.«arxiv-2303.14049».actionMonadUnitMulEquiv` (`T_A(1) ≃* A`),
  `Papers.«arxiv-2303.14049».freeAbelianGroupUnitAddEquiv` (`F(1) ≃+ ℤ`),
  `Papers.«arxiv-2303.14049».freeAbelianGroupMonadUnitMulEquiv` (`F(1) ≃* ℤ`).

## Source correspondence

* Section 2.1, Example 2.13 — `instUniqueDistMonadUnit`, `distMonadUnitMulEquiv`,
  `measureMonadUnitMulEquiv`
* Section 3.1 — `laxUnitMonoid`, `instLaxUnitMonoid`, `instLaxUnitCommMonoid`,
  `laxUnitMonoidEquivHom`
* Section 3.3, Example 3.7 (`ex:nonzero_measures`) — `NonZeroMeasureCarrier`,
  `nonZeroMeasureFunctor`, `nonZeroMeasureMonad`, `nonZeroMeasureToMeasure`,
  `nonZeroMeasureMonadUnitMulEquiv`, `instNontrivialNonZeroMeasureMonadUnit`
* Section 3.3, Example 3.8 (`ex:abelian_group`) — `actionFunctor`, `actionMonad`,
  `actionMonadUnitMulEquiv`
* Section 3.3, Example 3.9 (`ex:nonexample`) — `freeAbelianGroupFunctor`, `freeAbelianGroupMonad`,
  `freeAbelianGroupProd`, `freeAbelianGroupUnitAddEquiv`, `freeAbelianGroupMonadUnitMulEquiv`
-/

@[expose] public section

namespace Papers.arxiv_2303_14049

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped NNReal

universe u

attribute [local simp] types_tensorObj_def types_tensorUnit_def

/-! ### The Non-Zero Measure Submonad `M* ⊆ M` -/

/-- The carrier `M*(X) = { m : X →₀ ℝ≥0 // m ≠ 0 }` of finitely supported `[0, ∞)`-valued measures
that are not identically zero. -/
def NonZeroMeasureCarrier (X : Type u) : Type u := { m : X →₀ ℝ≥0 // m ≠ 0 }

@[ext]
theorem NonZeroMeasureCarrier.ext {X : Type u} {m₁ m₂ : NonZeroMeasureCarrier X}
    (h : m₁.val = m₂.val) : m₁ = m₂ := Subtype.ext h

@[simp]
theorem NonZeroMeasureCarrier.val_ne_zero {X : Type u} (m : NonZeroMeasureCarrier X) :
    m.val ≠ 0 := m.property

theorem NonZeroMeasureCarrier.totalMass_ne_zero {X : Type u} (m : NonZeroMeasureCarrier X) :
    totalMass m.val ≠ 0 :=
  _root_.Papers.arxiv_2303_14049.totalMass_ne_zero.mpr m.property

/-- Dirac measure `δ_x ∈ M*(X)` as a non-zero finitely supported measure. -/
noncomputable def NonZeroMeasureCarrier.dirac {X : Type u} (x : X) : NonZeroMeasureCarrier X :=
  ⟨Finsupp.single x 1, _root_.Papers.arxiv_2303_14049.totalMass_ne_zero.mp <| by
    rw [totalMass_single]; exact one_ne_zero⟩

@[simp, grind =]
theorem NonZeroMeasureCarrier.val_dirac {X : Type u} (x : X) :
    (NonZeroMeasureCarrier.dirac x).val = Finsupp.single x 1 := rfl

/-- Pushforward of a non-zero finitely supported measure along `f : X → Y`. -/
noncomputable def NonZeroMeasureCarrier.map {X Y : Type u} (f : X → Y)
    (m : NonZeroMeasureCarrier X) : NonZeroMeasureCarrier Y :=
  ⟨Finsupp.mapDomain f m.val, _root_.Papers.arxiv_2303_14049.totalMass_ne_zero.mp <| by
    rw [totalMass_mapDomain]; exact m.totalMass_ne_zero⟩

@[simp, grind =]
theorem NonZeroMeasureCarrier.val_map {X Y : Type u} (f : X → Y)
    (m : NonZeroMeasureCarrier X) :
    (NonZeroMeasureCarrier.map f m).val = Finsupp.mapDomain f m.val := rfl

/-- Monad multiplication on `M*(M*(X)) → M*(X)`. -/
noncomputable def NonZeroMeasureCarrier.join {X : Type u}
    (Ξ : NonZeroMeasureCarrier (NonZeroMeasureCarrier X)) : NonZeroMeasureCarrier X :=
  ⟨Ξ.val.sum fun m r ↦ r • m.val, _root_.Papers.arxiv_2303_14049.totalMass_ne_zero.mp <| by
    obtain ⟨m₀, hm₀⟩ := Finsupp.support_nonempty_iff.mpr Ξ.val_ne_zero
    have hpos : 0 < Ξ.val m₀ * totalMass m₀.val :=
      mul_pos (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm₀))
        (pos_iff_ne_zero.mpr m₀.totalMass_ne_zero)
    rw [totalMass_finsuppSum]
    simp_rw [totalMass_smul]
    rw [Finsupp.sum]
    exact ne_of_gt (lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun a ↦ Ξ.val a * totalMass a.val) (fun _ _ ↦ zero_le) hm₀))⟩

@[simp, grind =]
theorem NonZeroMeasureCarrier.val_join {X : Type u}
    (Ξ : NonZeroMeasureCarrier (NonZeroMeasureCarrier X)) :
    (NonZeroMeasureCarrier.join Ξ).val = Ξ.val.sum fun m r ↦ r • m.val := rfl

/-- Product of two non-zero finitely supported measures `m₁ ⊗ m₂ ∈ M*(X × Y)`. -/
noncomputable def NonZeroMeasureCarrier.prod {X Y : Type u}
    (m₁ : NonZeroMeasureCarrier X) (m₂ : NonZeroMeasureCarrier Y) :
    NonZeroMeasureCarrier (X × Y) :=
  ⟨measureProd m₁.val m₂.val, measureProd_ne_zero m₁.val_ne_zero m₂.val_ne_zero⟩

@[simp, grind =]
theorem NonZeroMeasureCarrier.val_prod {X Y : Type u}
    (m₁ : NonZeroMeasureCarrier X) (m₂ : NonZeroMeasureCarrier Y) :
    (NonZeroMeasureCarrier.prod m₁ m₂).val = measureProd m₁.val m₂.val := rfl

private theorem mapDomain_val_nonZeroJoin_eq {X : Type u}
    (Ξ : NonZeroMeasureCarrier (NonZeroMeasureCarrier X)) :
    (NonZeroMeasureCarrier.join Ξ).val =
      measureMonad.μ.app X
        (Finsupp.mapDomain (Subtype.val : NonZeroMeasureCarrier X → X →₀ ℝ≥0) Ξ.val) := by
  rw [NonZeroMeasureCarrier.val_join, measureMonad_μ_app]; dsimp
  exact (Finsupp.sum_mapDomain_index
    (h := fun (m : X →₀ ℝ≥0) (r : ℝ≥0) ↦ r • m)
    (fun m ↦ zero_smul ℝ≥0 m) (fun m r₁ r₂ ↦ add_smul r₁ r₂ m)).symm

/-- Underlying endofunctor `M*` of the non-zero measure monad on `Type u`. -/
@[implicit_reducible, simps]
noncomputable def nonZeroMeasureFunctor : Type u ⥤ Type u where
  obj := NonZeroMeasureCarrier
  map f := ↾(NonZeroMeasureCarrier.map f)
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro m
    exact NonZeroMeasureCarrier.ext (Finsupp.mapDomain_id (v := m.val))
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro m
    exact NonZeroMeasureCarrier.ext (Finsupp.mapDomain_fun_comp f g (v := m.val))

/-- The non-zero finitely supported `[0, ∞)`-valued measure monad `M*` on `Type u`. -/
@[implicit_reducible, simps! obj map η_app μ_app]
noncomputable def nonZeroMeasureMonad : Monad (Type u) where
  toFunctor := nonZeroMeasureFunctor
  η :=
    { app _ := ↾NonZeroMeasureCarrier.dirac
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext; intro _
        exact NonZeroMeasureCarrier.ext Finsupp.mapDomain_single.symm }
  μ :=
    { app _ := ↾NonZeroMeasureCarrier.join
      naturality X Y f := by
        apply ConcreteCategory.hom_ext
        intro (Ξ : NonZeroMeasureCarrier (NonZeroMeasureCarrier X))
        dsimp; refine NonZeroMeasureCarrier.ext ?_
        change (NonZeroMeasureCarrier.join
            (NonZeroMeasureCarrier.map (NonZeroMeasureCarrier.map ⇑f) Ξ)).val =
          Finsupp.mapDomain ⇑f (NonZeroMeasureCarrier.join Ξ).val
        simp only [NonZeroMeasureCarrier.val_join, NonZeroMeasureCarrier.val_map]
        have h1 := Finsupp.sum_mapDomain_index (f := NonZeroMeasureCarrier.map ⇑f) (s := Ξ.val)
          (h := fun (m : NonZeroMeasureCarrier Y) (r : ℝ≥0) ↦ r • m.val)
          (fun m ↦ zero_smul ℝ≥0 m.val) (fun m r₁ r₂ ↦ add_smul r₁ r₂ m.val)
        have h2 : Finsupp.mapDomain ⇑f (Ξ.val.sum fun m r ↦ r • m.val) =
            Ξ.val.sum fun m r ↦ Finsupp.mapDomain ⇑f (r • m.val) :=
          map_finsuppSum (Finsupp.mapDomain.addMonoidHom ⇑f) Ξ.val _
        rw [h1, h2]
        exact Finsupp.sum_congr fun _ _ ↦ (Finsupp.mapDomain_smul _ _).symm }
  assoc X := by
    apply ConcreteCategory.hom_ext
    intro (Ψ : NonZeroMeasureCarrier (NonZeroMeasureCarrier (NonZeroMeasureCarrier X)))
    dsimp; refine NonZeroMeasureCarrier.ext (Finsupp.ext fun x ↦ ?_)
    simp only [NonZeroMeasureCarrier.val_join, NonZeroMeasureCarrier.val_map]
    rw [Finsupp.sum_mapDomain_index
        (h := fun (m : NonZeroMeasureCarrier X) (r : ℝ≥0) ↦ r • m.val)
        (fun m ↦ zero_smul ℝ≥0 m.val) (fun m r₁ r₂ ↦ add_smul r₁ r₂ m.val),
      Finsupp.sum_sum_index
        (h := fun (m : NonZeroMeasureCarrier X) (r : ℝ≥0) ↦ r • m.val)
        (fun m ↦ zero_smul ℝ≥0 m.val) (fun m r₁ r₂ ↦ add_smul r₁ r₂ m.val)]
    simp only [Finsupp.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finsupp.sum_congr fun Ξ _ ↦ ?_
    rw [NonZeroMeasureCarrier.val_join, Finsupp.sum_apply, Finsupp.mul_sum,
      Finsupp.sum_smul_index' (fun m ↦ zero_mul (m.val x))]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Finsupp.sum_congr fun _ _ ↦ (mul_assoc _ _ _).symm
  left_unit X := by
    apply ConcreteCategory.hom_ext; intro (m : NonZeroMeasureCarrier X)
    dsimp; refine NonZeroMeasureCarrier.ext ?_
    rw [NonZeroMeasureCarrier.val_join, NonZeroMeasureCarrier.val_dirac,
      Finsupp.sum_single_index (zero_smul ℝ≥0 m.val), one_smul]
  right_unit X := by
    apply ConcreteCategory.hom_ext; intro (m : NonZeroMeasureCarrier X)
    dsimp; refine NonZeroMeasureCarrier.ext ?_
    rw [NonZeroMeasureCarrier.val_join, NonZeroMeasureCarrier.val_map,
      Finsupp.sum_mapDomain_index
        (h := fun (q : NonZeroMeasureCarrier X) (r : ℝ≥0) ↦ r • q.val)
        (fun q ↦ zero_smul ℝ≥0 q.val) (fun q r₁ r₂ ↦ add_smul r₁ r₂ q.val)]
    simp_rw [NonZeroMeasureCarrier.val_dirac, Finsupp.smul_single_one]
    exact Finsupp.sum_single m.val

/-- Faithful monad inclusion morphism `M* ⟶ M` from the non-zero measure monad to `measureMonad`.
-/
noncomputable def nonZeroMeasureToMeasure : nonZeroMeasureMonad.{u} ⟶ measureMonad.{u} where
  app X := ↾(Subtype.val : NonZeroMeasureCarrier X → X →₀ ℝ≥0)
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; rfl
  app_η _ := by apply ConcreteCategory.hom_ext; intro _; rfl
  app_μ X := by
    apply ConcreteCategory.hom_ext
    intro (Ξ : NonZeroMeasureCarrier (NonZeroMeasureCarrier X))
    exact mapDomain_val_nonZeroJoin_eq Ξ

@[simp, grind =]
theorem nonZeroMeasureToMeasure_app_apply {X : Type u} (m : NonZeroMeasureCarrier X) :
    dsimp% nonZeroMeasureToMeasure.app X m = m.val := rfl

theorem nonZeroMeasureToMeasure_app_injective (X : Type u) :
    Function.Injective (nonZeroMeasureToMeasure.app X) := fun _ _ h ↦ Subtype.val_injective h

instance instMonoNonZeroMeasureToMeasureApp (X : Type u) :
    Mono (nonZeroMeasureToMeasure.app X) :=
  (mono_iff_injective _).mpr (nonZeroMeasureToMeasure_app_injective X)

/-- Lax monoidal structure on `nonZeroMeasureMonad.toFunctor` induced by product measures. -/
noncomputable scoped instance instLaxMonoidalNonZeroMeasureMonad :
    nonZeroMeasureMonad.{u}.toFunctor.LaxMonoidal where
  ε := ↾fun (_ : PUnit) ↦ NonZeroMeasureCarrier.dirac PUnit.unit
  μ X Y := ↾fun (p : NonZeroMeasureCarrier X × NonZeroMeasureCarrier Y) ↦
    NonZeroMeasureCarrier.prod p.1 p.2
  μ_natural_left f X' := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨m₁, m₂⟩
    refine NonZeroMeasureCarrier.ext ?_
    have hf : (⇑(f ▷ X') : _ → _) = Prod.map f id := funext fun _ ↦ rfl
    change measureProd (Finsupp.mapDomain ⇑f m₁.val) m₂.val =
      Finsupp.mapDomain ⇑(f ▷ X') (measureProd m₁.val m₂.val)
    rw [hf, measureProd_mapDomain, Finsupp.mapDomain_id]
  μ_natural_right X' f := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨m₁, m₂⟩
    refine NonZeroMeasureCarrier.ext ?_
    have hf : (⇑(X' ◁ f) : _ → _) = Prod.map id f := funext fun _ ↦ rfl
    change measureProd m₁.val (Finsupp.mapDomain ⇑f m₂.val) =
      Finsupp.mapDomain ⇑(X' ◁ f) (measureProd m₁.val m₂.val)
    rw [hf, measureProd_mapDomain, Finsupp.mapDomain_id]
  associativity X Y Z := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨⟨m₁, m₂⟩, m₃⟩
    refine NonZeroMeasureCarrier.ext (Finsupp.ext fun ⟨x, y, z⟩ ↦ ?_)
    let e : (X × Y) × Z ≃ X × Y × Z := Equiv.prodAssoc X Y Z
    change Finsupp.mapDomain e (measureProd (measureProd m₁.val m₂.val) m₃.val) (x, (y, z)) =
      measureProd m₁.val (measureProd m₂.val m₃.val) (x, (y, z))
    rw [Finsupp.mapDomain_equiv_apply]; simp [e, mul_assoc]
  left_unitality X := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨u, m⟩; cases u
    refine NonZeroMeasureCarrier.ext (Finsupp.ext fun x ↦ ?_)
    let e : PUnit × X ≃ X := Equiv.punitProd X
    change m.val x = Finsupp.mapDomain e (measureProd (Finsupp.single PUnit.unit 1) m.val) x
    rw [Finsupp.mapDomain_equiv_apply]; simp [e]
  right_unitality X := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨m, u⟩; cases u
    refine NonZeroMeasureCarrier.ext (Finsupp.ext fun x ↦ ?_)
    let e : X × PUnit ≃ X := Equiv.prodPUnit X
    change m.val x = Finsupp.mapDomain e (measureProd m.val (Finsupp.single PUnit.unit 1)) x
    rw [Finsupp.mapDomain_equiv_apply]; simp [e]

@[simp, grind =]
theorem nonZeroMeasureMonad_ε_apply (u : 𝟙_ (Type u)) :
    dsimp% Functor.LaxMonoidal.ε nonZeroMeasureMonad.toFunctor u =
      NonZeroMeasureCarrier.dirac PUnit.unit := rfl

@[simp, grind =]
theorem nonZeroMeasureMonad_tensorμ_apply {X Y : Type u}
    (m₁ : NonZeroMeasureCarrier X) (m₂ : NonZeroMeasureCarrier Y) :
    dsimp% Functor.LaxMonoidal.μ nonZeroMeasureMonad.toFunctor X Y (m₁, m₂) =
      NonZeroMeasureCarrier.prod m₁ m₂ := rfl

/-- Lax braided monoidal structure on `nonZeroMeasureMonad.toFunctor`. -/
noncomputable scoped instance instLaxBraidedNonZeroMeasureMonad :
    nonZeroMeasureMonad.{u}.toFunctor.LaxBraided where
  braided X Y := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨m₁, m₂⟩
    refine NonZeroMeasureCarrier.ext (Finsupp.ext fun ⟨y, x⟩ ↦ ?_)
    let e : X × Y ≃ Y × X := Equiv.prodComm X Y
    change Finsupp.mapDomain e (measureProd m₁.val m₂.val) (y, x) =
      measureProd m₂.val m₁.val (y, x)
    rw [Finsupp.mapDomain_equiv_apply]; simp [e, mul_comm]

/-- The submonad inclusion `nonZeroMeasureToMeasure : M* ⟶ M` is a monoidal natural
transformation. -/
scoped instance instIsMonoidalNonZeroMeasureToMeasure :
    NatTrans.IsMonoidal
      (F₁ := nonZeroMeasureMonad.{u}.toFunctor)
      (F₂ := measureMonad.{u}.toFunctor)
      nonZeroMeasureToMeasure.toNatTrans where
  unit := by apply ConcreteCategory.hom_ext; intro u; dsimp at u ⊢
  tensor _ _ := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨m₁, m₂⟩; rfl

/-- The unit `η` of `nonZeroMeasureMonad` is a monoidal natural transformation. -/
scoped instance instIsMonoidalEtaNonZeroMeasureMonad :
    NatTrans.IsMonoidal (F₁ := 𝟭 (Type u)) (F₂ := nonZeroMeasureMonad.{u}.toFunctor)
      nonZeroMeasureMonad.{u}.η where
  unit := by apply ConcreteCategory.hom_ext; intro u; dsimp at u ⊢; cases u; rfl
  tensor _ _ := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨x, y⟩
    refine NonZeroMeasureCarrier.ext ?_
    change Finsupp.single (x, y) (1 : ℝ≥0) = measureProd (Finsupp.single x 1) (Finsupp.single y 1)
    rw [measureProd_single, one_mul]

/-- The multiplication `μ` of `nonZeroMeasureMonad` is a monoidal natural transformation. -/
scoped instance instIsMonoidalMuNonZeroMeasureMonad :
    NatTrans.IsMonoidal
      (F₁ := nonZeroMeasureMonad.{u}.toFunctor ⋙ nonZeroMeasureMonad.{u}.toFunctor)
      (F₂ := nonZeroMeasureMonad.{u}.toFunctor)
      nonZeroMeasureMonad.{u}.μ where
  unit := by
    apply ConcreteCategory.hom_ext; intro u; dsimp at u ⊢; cases u
    refine NonZeroMeasureCarrier.ext ?_
    change (NonZeroMeasureCarrier.join
        (NonZeroMeasureCarrier.map (fun _ : PUnit ↦ NonZeroMeasureCarrier.dirac PUnit.unit)
          (NonZeroMeasureCarrier.dirac PUnit.unit))).val =
      (NonZeroMeasureCarrier.dirac PUnit.unit).val
    rw [NonZeroMeasureCarrier.val_join, NonZeroMeasureCarrier.val_map,
      NonZeroMeasureCarrier.val_dirac, Finsupp.mapDomain_single,
      Finsupp.sum_single_index
        (h := fun (m : NonZeroMeasureCarrier PUnit) (r : ℝ≥0) ↦ r • m.val)
        (zero_smul ℝ≥0 _), one_smul]
    rfl
  tensor X Y := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨Ξ₁, Ξ₂⟩
    refine NonZeroMeasureCarrier.ext (Finsupp.ext fun ⟨x, y⟩ ↦ ?_)
    change ((Finsupp.mapDomain
        (fun q : NonZeroMeasureCarrier X × NonZeroMeasureCarrier Y ↦
          NonZeroMeasureCarrier.prod q.1 q.2)
        (measureProd Ξ₁.val Ξ₂.val)).sum fun m r ↦ r • m.val) (x, y) =
      measureProd (Ξ₁.val.sum fun m₁ r₁ ↦ r₁ • m₁.val)
        (Ξ₂.val.sum fun m₂ r₂ ↦ r₂ • m₂.val) (x, y)
    let hsum : NonZeroMeasureCarrier X × NonZeroMeasureCarrier Y → ℝ≥0 → X × Y →₀ ℝ≥0 :=
      fun q r ↦ r • (NonZeroMeasureCarrier.prod q.1 q.2).val
    rw [Finsupp.sum_mapDomain_index
        (h := fun (m : NonZeroMeasureCarrier (X × Y)) (r : ℝ≥0) ↦ r • m.val)
        (fun m ↦ zero_smul ℝ≥0 m.val) (fun m r₁ r₂ ↦ add_smul r₁ r₂ m.val),
      measureProd_def,
      Finsupp.sum_sum_index (h := hsum)
        (fun _ ↦ zero_smul ℝ≥0 _) (fun _ r₁ r₂ ↦ add_smul r₁ r₂ _)]
    simp_rw [Finsupp.sum_sum_index (h := hsum)
        (fun _ ↦ zero_smul ℝ≥0 _) (fun _ r₁ r₂ ↦ add_smul r₁ r₂ _),
      Finsupp.sum_single_index (h := hsum) (zero_smul ℝ≥0 _)]
    simp only [hsum, NonZeroMeasureCarrier.val_prod, Finsupp.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, measureProd_apply]
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### The Monoid Action (Writer) Monad `T_A X = A × X` -/

/-- Underlying endofunctor `T_A(X) = A × X` of the monoid action monad on `Type u`. -/
@[implicit_reducible, simps]
def actionFunctor (A : Type u) : Type u ⥤ Type u where
  obj X := A × X
  map f := ↾fun (p : A × _) ↦ (p.1, f p.2)

/-- The monoid action (writer) monad `T_A(X) = A × X` on `Type u` associated to a monoid `A`. -/
@[implicit_reducible, simps! obj map η_app μ_app]
def actionMonad (A : Type u) [Monoid A] : Monad (Type u) where
  toFunctor := actionFunctor A
  η := { app X := ↾fun (x : X) ↦ ((1, x) : A × X) }
  μ := { app X := ↾fun (q : A × A × X) ↦ ((q.1 * q.2.1, q.2.2) : A × X) }
  assoc _ := by
    apply ConcreteCategory.hom_ext; intro q; dsimp at q ⊢; rcases q with ⟨a₁, a₂, a₃, _⟩
    exact Prod.ext (mul_assoc a₁ a₂ a₃).symm rfl
  left_unit _ := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨a, _⟩
    exact Prod.ext (one_mul a) rfl
  right_unit _ := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨a, _⟩
    exact Prod.ext (mul_one a) rfl

/-- Lax monoidal structure on `(actionMonad A).toFunctor` multiplying `A`-components in order. -/
scoped instance instLaxMonoidalActionMonad (A : Type u) [Monoid A] :
    (actionMonad A).toFunctor.LaxMonoidal where
  ε := ↾fun (u : PUnit) ↦ ((1, u) : A × PUnit)
  μ X Y := ↾fun (p : (A × X) × (A × Y)) ↦ ((p.1.1 * p.2.1, (p.1.2, p.2.2)) : A × (X × Y))
  associativity _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢
    rcases p with ⟨⟨⟨a₁, _⟩, ⟨a₂, _⟩⟩, ⟨a₃, _⟩⟩
    exact Prod.ext (mul_assoc a₁ a₂ a₃) rfl
  left_unitality _ := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨u, ⟨a, _⟩⟩; cases u
    exact Prod.ext (one_mul a).symm rfl
  right_unitality _ := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨⟨a, _⟩, u⟩; cases u
    exact Prod.ext (mul_one a).symm rfl

@[simp, grind =]
theorem actionMonad_ε_apply (A : Type u) [Monoid A] (u : 𝟙_ (Type u)) :
    dsimp% Functor.LaxMonoidal.ε (actionMonad A).toFunctor u = (1, u) := rfl

@[simp, grind =]
theorem actionMonad_tensorμ_apply (A : Type u) [Monoid A] {X Y : Type u}
    (p₁ : A × X) (p₂ : A × Y) :
    dsimp% Functor.LaxMonoidal.μ (actionMonad A).toFunctor X Y (p₁, p₂) =
      (p₁.1 * p₂.1, (p₁.2, p₂.2)) := rfl

/-- When `A` is a commutative monoid, `(actionMonad A).toFunctor` is lax braided. -/
scoped instance instLaxBraidedActionMonad (A : Type u) [CommMonoid A] :
    (actionMonad A).toFunctor.LaxBraided where
  braided _ _ := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨⟨a₁, _⟩, ⟨a₂, _⟩⟩
    exact Prod.ext (mul_comm a₁ a₂) rfl

/-- The unit `η` of `actionMonad A` is a monoidal natural transformation. -/
scoped instance instIsMonoidalEtaActionMonad (A : Type u) [Monoid A] :
    NatTrans.IsMonoidal (F₁ := 𝟭 (Type u)) (F₂ := (actionMonad A).toFunctor)
      (actionMonad A).η where
  unit := by apply ConcreteCategory.hom_ext; intro u; dsimp at u ⊢
  tensor _ _ := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨_, _⟩
    exact Prod.ext (one_mul 1).symm rfl

/-- When `A` is a commutative monoid, the multiplication `μ` of `actionMonad A` is a monoidal
natural transformation, making `actionMonad A` a commutative monad. -/
scoped instance instIsMonoidalMuActionMonad (A : Type u) [CommMonoid A] :
    NatTrans.IsMonoidal
      (F₁ := (actionMonad A).toFunctor ⋙ (actionMonad A).toFunctor)
      (F₂ := (actionMonad A).toFunctor)
      (actionMonad A).μ where
  unit := by
    apply ConcreteCategory.hom_ext; intro u; dsimp at u ⊢
    exact Prod.ext (one_mul 1) rfl
  tensor _ _ := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢
    rcases p with ⟨⟨a₁, b₁, _⟩, ⟨a₂, b₂, _⟩⟩
    exact Prod.ext (mul_mul_mul_comm a₁ a₂ b₁ b₂) rfl

/-- Underlying endofunctor `F(X) = FreeAbelianGroup X` of the free abelian group monad on `Type u`.
-/
@[implicit_reducible, simps]
noncomputable def freeAbelianGroupFunctor : Type u ⥤ Type u where
  obj := FreeAbelianGroup
  map f := ↾(FreeAbelianGroup.map ⇑f)
  map_id _ := by apply ConcreteCategory.hom_ext; intro z; exact FreeAbelianGroup.map_id_apply z
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro z
    exact FreeAbelianGroup.map_comp_apply (f := ⇑f) (g := ⇑g) z

/-- The free abelian group monad `F` on `Type u`. -/
@[implicit_reducible, simps! obj map η_app μ_app]
noncomputable def freeAbelianGroupMonad : Monad (Type u) where
  toFunctor := freeAbelianGroupFunctor
  η :=
    { app _ := ↾FreeAbelianGroup.of
      naturality _ _ f := by
        apply ConcreteCategory.hom_ext; intro x; exact (FreeAbelianGroup.map_of_apply x).symm }
  μ :=
    { app X := ↾(FreeAbelianGroup.lift (id : FreeAbelianGroup X → FreeAbelianGroup X))
      naturality X Y f := by
        apply ConcreteCategory.hom_ext; intro Z
        let L : FreeAbelianGroup (FreeAbelianGroup X) →+ FreeAbelianGroup Y :=
          (FreeAbelianGroup.lift id).comp (FreeAbelianGroup.map (FreeAbelianGroup.map ⇑f))
        let R : FreeAbelianGroup (FreeAbelianGroup X) →+ FreeAbelianGroup Y :=
          (FreeAbelianGroup.map ⇑f).comp (FreeAbelianGroup.lift id)
        have hLR : L = R := by ext z; simp [L, R]
        exact DFunLike.congr_fun hLR Z }
  assoc X := by
    apply ConcreteCategory.hom_ext; intro W
    let L : FreeAbelianGroup (FreeAbelianGroup (FreeAbelianGroup X)) →+ FreeAbelianGroup X :=
      (FreeAbelianGroup.lift id).comp (FreeAbelianGroup.map (FreeAbelianGroup.lift id))
    let R : FreeAbelianGroup (FreeAbelianGroup (FreeAbelianGroup X)) →+ FreeAbelianGroup X :=
      (FreeAbelianGroup.lift id).comp (FreeAbelianGroup.lift id)
    have hLR : L = R := by ext Z; simp [L, R]
    exact DFunLike.congr_fun hLR W
  left_unit X := by
    apply ConcreteCategory.hom_ext; intro (z : FreeAbelianGroup X)
    exact FreeAbelianGroup.lift_apply_of (id : FreeAbelianGroup X → FreeAbelianGroup X) z
  right_unit X := by
    apply ConcreteCategory.hom_ext; intro (z : FreeAbelianGroup X)
    let L : FreeAbelianGroup X →+ FreeAbelianGroup X :=
      (FreeAbelianGroup.lift id).comp (FreeAbelianGroup.map FreeAbelianGroup.of)
    have hL : L = AddMonoidHom.id (FreeAbelianGroup X) := by ext x; simp [L]
    exact DFunLike.congr_fun hL z

/-- Bilinear tensor pairing `FreeAbelianGroup X →+ FreeAbelianGroup Y →+ FreeAbelianGroup (X × Y)`
sending `(of x, of y) ↦ of (x, y)`. -/
noncomputable def freeAbelianGroupProd {X Y : Type u} :
    FreeAbelianGroup X →+ FreeAbelianGroup Y →+ FreeAbelianGroup (X × Y) :=
  FreeAbelianGroup.lift fun x ↦ FreeAbelianGroup.lift fun y ↦ FreeAbelianGroup.of (x, y)

theorem freeAbelianGroupProd_def {X Y : Type u} :
    (freeAbelianGroupProd (X := X) (Y := Y)) =
      FreeAbelianGroup.lift fun x ↦ FreeAbelianGroup.lift fun y ↦ FreeAbelianGroup.of (x, y) := rfl

@[simp, grind =]
theorem freeAbelianGroupProd_of_of {X Y : Type u} (x : X) (y : Y) :
    freeAbelianGroupProd (FreeAbelianGroup.of x) (FreeAbelianGroup.of y) =
      FreeAbelianGroup.of (x, y) := by simp [freeAbelianGroupProd_def]

@[simp, grind =]
theorem freeAbelianGroupProd_map {X X' Y Y' : Type u} (f : X → X') (g : Y → Y')
    (u : FreeAbelianGroup X) (v : FreeAbelianGroup Y) :
    FreeAbelianGroup.map (Prod.map f g) (freeAbelianGroupProd u v) =
      freeAbelianGroupProd (FreeAbelianGroup.map f u) (FreeAbelianGroup.map g v) := by
  let L : FreeAbelianGroup X →+ FreeAbelianGroup Y →+ FreeAbelianGroup (X' × Y') :=
    { toFun := fun a ↦ (FreeAbelianGroup.map (Prod.map f g)).comp (freeAbelianGroupProd a)
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp }
  let R : FreeAbelianGroup X →+ FreeAbelianGroup Y →+ FreeAbelianGroup (X' × Y') :=
    { toFun := fun a ↦ (freeAbelianGroupProd (FreeAbelianGroup.map f a)).comp
        (FreeAbelianGroup.map g)
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp }
  have hLR : L = R := by ext x y; simp [L, R, Prod.map]
  exact DFunLike.congr_fun (DFunLike.congr_fun hLR u) v

/-- Lax monoidal structure on `freeAbelianGroupMonad.toFunctor` via `freeAbelianGroupProd`. -/
noncomputable scoped instance instLaxMonoidalFreeAbelianGroupMonad :
    freeAbelianGroupMonad.{u}.toFunctor.LaxMonoidal where
  ε := ↾fun (u : PUnit) ↦ FreeAbelianGroup.of u
  μ X Y := ↾fun (p : FreeAbelianGroup X × FreeAbelianGroup Y) ↦ freeAbelianGroupProd p.1 p.2
  μ_natural_left f Z := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨u, v⟩
    have hf : (⇑(f ▷ Z) : _ → _) = Prod.map f id := funext fun _ ↦ rfl
    change freeAbelianGroupProd (FreeAbelianGroup.map ⇑f u) v =
      FreeAbelianGroup.map ⇑(f ▷ Z) (freeAbelianGroupProd u v)
    rw [hf, freeAbelianGroupProd_map, FreeAbelianGroup.map_id_apply]
  μ_natural_right Z f := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨u, v⟩
    have hf : (⇑(Z ◁ f) : _ → _) = Prod.map id f := funext fun _ ↦ rfl
    change freeAbelianGroupProd u (FreeAbelianGroup.map ⇑f v) =
      FreeAbelianGroup.map ⇑(Z ◁ f) (freeAbelianGroupProd u v)
    rw [hf, freeAbelianGroupProd_map, FreeAbelianGroup.map_id_apply]
  associativity X Y Z := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨⟨u, v⟩, w⟩
    change FreeAbelianGroup.map (Equiv.prodAssoc X Y Z)
        (freeAbelianGroupProd (freeAbelianGroupProd u v) w) =
      freeAbelianGroupProd u (freeAbelianGroupProd v w)
    let L : FreeAbelianGroup X →+ FreeAbelianGroup Y →+
        FreeAbelianGroup Z →+ FreeAbelianGroup (X × Y × Z) :=
      { toFun := fun a ↦
          { toFun := fun b ↦
              (FreeAbelianGroup.map (Equiv.prodAssoc X Y Z)).comp
                (freeAbelianGroupProd (freeAbelianGroupProd a b))
            map_zero' := by ext; simp
            map_add' := fun _ _ ↦ by ext; simp }
        map_zero' := by ext; simp
        map_add' := fun _ _ ↦ by ext; simp }
    let R : FreeAbelianGroup X →+ FreeAbelianGroup Y →+
        FreeAbelianGroup Z →+ FreeAbelianGroup (X × Y × Z) :=
      { toFun := fun a ↦
          { toFun := fun b ↦ (freeAbelianGroupProd a).comp (freeAbelianGroupProd b)
            map_zero' := by ext; simp
            map_add' := fun _ _ ↦ by ext; simp }
        map_zero' := by ext; simp
        map_add' := fun _ _ ↦ by ext; simp }
    have hLR : L = R := by ext x y z; simp [L, R]
    exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hLR u) v) w
  left_unitality X := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨u, v⟩; cases u
    change v = FreeAbelianGroup.map Prod.snd
      (freeAbelianGroupProd (FreeAbelianGroup.of PUnit.unit) v)
    let R : FreeAbelianGroup X →+ FreeAbelianGroup X :=
      (FreeAbelianGroup.map Prod.snd).comp (freeAbelianGroupProd (FreeAbelianGroup.of PUnit.unit))
    have hR : AddMonoidHom.id (FreeAbelianGroup X) = R := by ext x; simp [R]
    exact DFunLike.congr_fun hR v
  right_unitality X := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨v, u⟩; cases u
    change v = FreeAbelianGroup.map Prod.fst
      (freeAbelianGroupProd v (FreeAbelianGroup.of PUnit.unit))
    let R : FreeAbelianGroup X →+ FreeAbelianGroup X :=
      (FreeAbelianGroup.map Prod.fst).comp
        (freeAbelianGroupProd.flip (FreeAbelianGroup.of PUnit.unit))
    have hR : AddMonoidHom.id (FreeAbelianGroup X) = R := by ext x; simp [R]
    exact DFunLike.congr_fun hR v

@[simp, grind =]
theorem freeAbelianGroupMonad_ε_apply (u : 𝟙_ (Type u)) :
    dsimp% Functor.LaxMonoidal.ε freeAbelianGroupMonad.toFunctor u = FreeAbelianGroup.of u := rfl

@[simp, grind =]
theorem freeAbelianGroupMonad_tensorμ_apply {X Y : Type u}
    (u : FreeAbelianGroup X) (v : FreeAbelianGroup Y) :
    dsimp% Functor.LaxMonoidal.μ freeAbelianGroupMonad.toFunctor X Y (u, v) =
      freeAbelianGroupProd u v := rfl

/-- Lax braided monoidal structure on `freeAbelianGroupMonad.toFunctor`. -/
noncomputable scoped instance instLaxBraidedFreeAbelianGroupMonad :
    freeAbelianGroupMonad.{u}.toFunctor.LaxBraided where
  braided X Y := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨u, v⟩
    change FreeAbelianGroup.map Prod.swap (freeAbelianGroupProd u v) = freeAbelianGroupProd v u
    let L : FreeAbelianGroup X →+ FreeAbelianGroup Y →+ FreeAbelianGroup (Y × X) :=
      { toFun := fun a ↦ (FreeAbelianGroup.map Prod.swap).comp (freeAbelianGroupProd a)
        map_zero' := by ext; simp
        map_add' := fun _ _ ↦ by ext; simp }
    have hLR : L = freeAbelianGroupProd.flip := by ext x y; simp [L]
    exact DFunLike.congr_fun (DFunLike.congr_fun hLR u) v

/-- The unit `η` of `freeAbelianGroupMonad` is a monoidal natural transformation. -/
scoped instance instIsMonoidalEtaFreeAbelianGroupMonad :
    NatTrans.IsMonoidal (F₁ := 𝟭 (Type u)) (F₂ := freeAbelianGroupMonad.{u}.toFunctor)
      freeAbelianGroupMonad.{u}.η where
  unit := by apply ConcreteCategory.hom_ext; intro u; dsimp at u ⊢
  tensor _ _ := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨x, y⟩
    exact (freeAbelianGroupProd_of_of x y).symm

/-- The multiplication `μ` of `freeAbelianGroupMonad` is a monoidal natural transformation,
making `freeAbelianGroupMonad` a commutative monad. -/
scoped instance instIsMonoidalMuFreeAbelianGroupMonad :
    NatTrans.IsMonoidal
      (F₁ := freeAbelianGroupMonad.{u}.toFunctor ⋙ freeAbelianGroupMonad.{u}.toFunctor)
      (F₂ := freeAbelianGroupMonad.{u}.toFunctor)
      freeAbelianGroupMonad.{u}.μ where
  unit := by
    apply ConcreteCategory.hom_ext; intro u; dsimp at u ⊢; cases u
    change FreeAbelianGroup.lift id
        (FreeAbelianGroup.map (fun u : PUnit ↦ FreeAbelianGroup.of u)
          (FreeAbelianGroup.of PUnit.unit)) =
      FreeAbelianGroup.of PUnit.unit
    rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of]
    rfl
  tensor X Y := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨U, V⟩
    change FreeAbelianGroup.lift id
        (FreeAbelianGroup.map (fun q : FreeAbelianGroup X × FreeAbelianGroup Y ↦
          freeAbelianGroupProd q.1 q.2) (freeAbelianGroupProd U V)) =
      freeAbelianGroupProd (FreeAbelianGroup.lift id U) (FreeAbelianGroup.lift id V)
    let L : FreeAbelianGroup (FreeAbelianGroup X) →+
        FreeAbelianGroup (FreeAbelianGroup Y) →+ FreeAbelianGroup (X × Y) :=
      { toFun := fun A ↦
          ((FreeAbelianGroup.lift id).comp
            (FreeAbelianGroup.map fun q : FreeAbelianGroup X × FreeAbelianGroup Y ↦
              freeAbelianGroupProd q.1 q.2)).comp (freeAbelianGroupProd A)
        map_zero' := by ext; simp
        map_add' := fun _ _ ↦ by ext; simp }
    let R : FreeAbelianGroup (FreeAbelianGroup X) →+
        FreeAbelianGroup (FreeAbelianGroup Y) →+ FreeAbelianGroup (X × Y) :=
      { toFun := fun A ↦
          (freeAbelianGroupProd (FreeAbelianGroup.lift id A)).comp (FreeAbelianGroup.lift id)
        map_zero' := by ext; simp
        map_add' := fun _ _ ↦ by ext; simp }
    have hLR : L = R := by ext u v; simp [L, R]
    exact DFunLike.congr_fun (DFunLike.congr_fun hLR U) V

/-! ### Canonical Internal Monoids on `F(1)` and Explicit Multiplicative Equivalences -/

section UnitMonoids

open scoped CategoryTheory.Obj CategoryTheory.MonObj

/-- Canonical `One` on `F.obj (𝟙_ (Type u))` induced by `Functor.LaxMonoidal.ε F`. -/
scoped instance instLaxUnitOne (F : Type u ⥤ Type u) [F.LaxMonoidal] :
    One (F.obj (𝟙_ (Type u))) where
  one := Functor.LaxMonoidal.ε F PUnit.unit

/-- Canonical `Mul` on `F.obj (𝟙_ (Type u))` induced by `Functor.LaxMonoidal.μ F`. -/
scoped instance instLaxUnitMul (F : Type u ⥤ Type u) [F.LaxMonoidal] :
    Mul (F.obj (𝟙_ (Type u))) where
  mul x y := F.map (λ_ (𝟙_ (Type u))).hom
    (Functor.LaxMonoidal.μ F (𝟙_ (Type u)) (𝟙_ (Type u)) (x, y))

theorem laxUnitMonoid_one (F : Type u ⥤ Type u) [F.LaxMonoidal] :
    (1 : F.obj (𝟙_ (Type u))) = Functor.LaxMonoidal.ε F PUnit.unit := rfl

theorem laxUnitMonoid_mul (F : Type u ⥤ Type u) [F.LaxMonoidal] (x y : F.obj (𝟙_ (Type u))) :
    x * y = F.map (λ_ (𝟙_ (Type u))).hom
      (Functor.LaxMonoidal.μ F (𝟙_ (Type u)) (𝟙_ (Type u)) (x, y)) := rfl

private theorem hom_unit_one_apply (F : Type u ⥤ Type u) [F.LaxMonoidal] :
    (1 : 𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u))) PUnit.unit = (1 : F.obj (𝟙_ (Type u))) := by
  simp [Hom.one_def]
  rfl

private theorem hom_unit_mul_apply (F : Type u ⥤ Type u) [F.LaxMonoidal]
    (f g : 𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u))) :
    (f * g) PUnit.unit = f PUnit.unit * g PUnit.unit := by
  simp [Hom.mul_def]
  rfl

/-- Canonical `Monoid` structure on `F.obj (𝟙_ (Type u))` induced by a lax monoidal endofunctor
`F : Type u ⥤ Type u`, with unit `ε F PUnit.unit` and multiplication
`F(λ_ 1) ∘ μ_{1, 1}(x, y)`. -/
@[instance_reducible]
def laxUnitMonoid (F : Type u ⥤ Type u) [F.LaxMonoidal] : Monoid (F.obj (𝟙_ (Type u))) where
  one_mul x := by
    let f : 𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u)) := ↾fun _ ↦ x
    have h := congrArg (fun k : 𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u)) ↦ k PUnit.unit) (one_mul f)
    rwa [hom_unit_mul_apply, hom_unit_one_apply] at h
  mul_one x := by
    let f : 𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u)) := ↾fun _ ↦ x
    have h := congrArg (fun k : 𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u)) ↦ k PUnit.unit) (mul_one f)
    rwa [hom_unit_mul_apply, hom_unit_one_apply] at h
  mul_assoc x y z := by
    let fx : 𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u)) := ↾fun _ ↦ x
    let fy : 𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u)) := ↾fun _ ↦ y
    let fz : 𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u)) := ↾fun _ ↦ z
    have h := congrArg (fun k : 𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u)) ↦ k PUnit.unit)
      (mul_assoc fx fy fz)
    simpa only [hom_unit_mul_apply, fx, fy, fz, ConcreteCategory.hom_ofHom,
      TypeCat.Fun.coe_mk] using h

/-- Scoped `Monoid` instance on `F.obj (𝟙_ (Type u))` for any lax monoidal endofunctor `F` on
`Type u`. -/
scoped instance instLaxUnitMonoid (F : Type u ⥤ Type u) [F.LaxMonoidal] :
    Monoid (F.obj (𝟙_ (Type u))) := laxUnitMonoid F

/-- When `F` is lax braided, `F.obj (𝟙_ (Type u))` is a `CommMonoid`. -/
scoped instance instLaxUnitCommMonoid (F : Type u ⥤ Type u) [F.LaxBraided] :
    CommMonoid (F.obj (𝟙_ (Type u))) where
  __ := laxUnitMonoid F
  mul_comm x y := by
    let fx : 𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u)) := ↾fun _ ↦ x
    let fy : 𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u)) := ↾fun _ ↦ y
    have h := congrArg (fun k : 𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u)) ↦ k PUnit.unit)
      (mul_comm fx fy)
    simpa only [hom_unit_mul_apply, fx, fy, ConcreteCategory.hom_ofHom,
      TypeCat.Fun.coe_mk] using h

/-- Multiplicative equivalence between `Hom.monoid` on `𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u))`
(from the internal monoid `MonObj (F.obj (𝟙_ (Type u)))`) and `laxUnitMonoid F` on
`F.obj (𝟙_ (Type u))`. -/
def laxUnitMonoidEquivHom (F : Type u ⥤ Type u) [F.LaxMonoidal] :
    (𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u))) ≃* F.obj (𝟙_ (Type u)) where
  toFun f := f PUnit.unit
  invFun x := ↾fun _ ↦ x
  left_inv _ := by apply ConcreteCategory.hom_ext; intro u; dsimp at u ⊢; cases u; rfl
  right_inv _ := rfl
  map_mul' f g := by simp [Hom.mul_def]; rfl

@[simp, grind =]
theorem laxUnitMonoidEquivHom_apply (F : Type u ⥤ Type u) [F.LaxMonoidal]
    (f : 𝟙_ (Type u) ⟶ F.obj (𝟙_ (Type u))) : laxUnitMonoidEquivHom F f = f PUnit.unit := rfl

@[simp, grind =]
theorem laxUnitMonoidEquivHom_symm_apply (F : Type u ⥤ Type u) [F.LaxMonoidal]
    (x : F.obj (𝟙_ (Type u))) (u : 𝟙_ (Type u)) :
    dsimp% (laxUnitMonoidEquivHom F).symm x u = x := rfl

/-- Explicit multiplicative equivalence `M(1) ≃* ℝ≥0` for the measure monad. -/
noncomputable def measureMonadUnitMulEquiv : measureMonad.{u}.obj (𝟙_ (Type u)) ≃* ℝ≥0 where
  toFun (m : 𝟙_ (Type u) →₀ ℝ≥0) := m PUnit.unit
  invFun r := Finsupp.single (PUnit.unit : 𝟙_ (Type u)) r
  left_inv (m : 𝟙_ (Type u) →₀ ℝ≥0) := Finsupp.ext fun u ↦ by
    cases u; exact Finsupp.single_eq_same
  right_inv _ := Finsupp.single_eq_same
  map_mul' (m₁ m₂ : 𝟙_ (Type u) →₀ ℝ≥0) := by
    let e : PUnit × PUnit ≃ PUnit := Equiv.punitProd PUnit
    change Finsupp.mapDomain e (measureProd m₁ m₂) PUnit.unit = m₁ PUnit.unit * m₂ PUnit.unit
    rw [Finsupp.mapDomain_equiv_apply]; simp [e]

@[simp, grind =]
theorem measureMonadUnitMulEquiv_apply (m : 𝟙_ (Type u) →₀ ℝ≥0) :
    dsimp% measureMonadUnitMulEquiv m = m PUnit.unit := rfl

@[simp, grind =]
theorem measureMonadUnitMulEquiv_symm_apply (r : ℝ≥0) :
    dsimp% measureMonadUnitMulEquiv.{u}.symm r = Finsupp.single (PUnit.unit : 𝟙_ (Type u)) r := rfl

/-- `D(1)` has a unique element (the Dirac distribution on `PUnit.unit`), witnessing that the
distribution monad `D` is affine. -/
noncomputable instance instUniqueDistMonadUnit : Unique (distMonad.{u}.obj (𝟙_ (Type u))) where
  default := DistCarrier.dirac (PUnit.unit : 𝟙_ (Type u))
  uniq (p : DistCarrier (𝟙_ (Type u))) := DistCarrier.ext <| Finsupp.ext fun u ↦ by
    cases u
    have hp : totalMass p.val = 1 := p.totalMass_val
    have hsupp : p.val.support ⊆ {(PUnit.unit : 𝟙_ (Type u))} := fun v _ ↦ by
      cases v; exact Finset.mem_singleton_self _
    rw [totalMass_def, Finsupp.sum_of_support_subset p.val hsupp _ (fun _ _ ↦ rfl),
      Finset.sum_singleton] at hp
    change p.val PUnit.unit = (Finsupp.single (PUnit.unit : 𝟙_ (Type u)) 1) PUnit.unit
    rw [hp, Finsupp.single_eq_same]

/-- Explicit multiplicative equivalence `D(1) ≃* PUnit` for the distribution monad. -/
noncomputable def distMonadUnitMulEquiv : distMonad.{u}.obj (𝟙_ (Type u)) ≃* PUnit where
  toFun _ := PUnit.unit
  invFun _ := DistCarrier.dirac (PUnit.unit : 𝟙_ (Type u))
  left_inv p := (Unique.eq_default p).symm
  right_inv u := by cases u; rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem distMonadUnitMulEquiv_apply (p : DistCarrier (𝟙_ (Type u))) :
    dsimp% distMonadUnitMulEquiv p = PUnit.unit := rfl

@[simp, grind =]
theorem distMonadUnitMulEquiv_symm_apply (u : PUnit) :
    dsimp% distMonadUnitMulEquiv.{u}.symm u = DistCarrier.dirac (PUnit.unit : 𝟙_ (Type u)) := rfl

/-- Explicit multiplicative equivalence `M*(1) ≃* ℝ≥0ˣ` identifying `M*(1)` with the positive
real multiplicative group `(0, ∞)`. -/
noncomputable def nonZeroMeasureMonadUnitMulEquiv :
    nonZeroMeasureMonad.{u}.obj (𝟙_ (Type u)) ≃* ℝ≥0ˣ where
  toFun (m : NonZeroMeasureCarrier (𝟙_ (Type u))) := Units.mk0 (m.val PUnit.unit) (fun h0 ↦
    m.val_ne_zero (Finsupp.ext fun u ↦ by cases u; exact h0))
  invFun r := ⟨Finsupp.single (PUnit.unit : 𝟙_ (Type u)) r.val,
    _root_.Papers.arxiv_2303_14049.totalMass_ne_zero.mp <| by
      rw [totalMass_single]; exact r.ne_zero⟩
  left_inv (m : NonZeroMeasureCarrier (𝟙_ (Type u))) :=
    NonZeroMeasureCarrier.ext (Finsupp.ext fun u ↦ by cases u; exact Finsupp.single_eq_same)
  right_inv _ := Units.ext Finsupp.single_eq_same
  map_mul' (m₁ m₂ : NonZeroMeasureCarrier (𝟙_ (Type u))) := Units.ext <| by
    change (measureProd m₁.val m₂.val).mapDomain (λ_ (𝟙_ (Type u))).hom PUnit.unit =
      m₁.val PUnit.unit * m₂.val PUnit.unit
    exact measureMonadUnitMulEquiv.map_mul m₁.val m₂.val

@[simp, grind =]
theorem nonZeroMeasureMonadUnitMulEquiv_apply_val (m : NonZeroMeasureCarrier (𝟙_ (Type u))) :
    (dsimp% nonZeroMeasureMonadUnitMulEquiv m : ℝ≥0) = m.val PUnit.unit := rfl

@[grind =]
theorem nonZeroMeasureMonadUnitMulEquiv_symm_apply_val (r : ℝ≥0ˣ) :
    (nonZeroMeasureMonadUnitMulEquiv.{u}.symm r).val =
      Finsupp.single (PUnit.unit : 𝟙_ (Type u)) (r : ℝ≥0) := rfl

/-- `M*(1)` is nontrivial (since `2 ≠ 1` in `ℝ≥0ˣ`), confirming `M*` is not affine. -/
instance instNontrivialNonZeroMeasureMonadUnit :
    Nontrivial (nonZeroMeasureMonad.{u}.obj (𝟙_ (Type u))) := by
  refine ⟨⟨nonZeroMeasureMonadUnitMulEquiv.{u}.symm (Units.mk0 1 one_ne_zero),
    nonZeroMeasureMonadUnitMulEquiv.{u}.symm (Units.mk0 2 two_ne_zero), fun h ↦ ?_⟩⟩
  have h' := congr_arg (fun u : ℝ≥0ˣ ↦ (u : ℝ≥0))
    (nonZeroMeasureMonadUnitMulEquiv.{u}.symm.injective h)
  norm_num at h'

/-- Explicit multiplicative equivalence `T_A(1) ≃* A` for the action monad `actionMonad A`. -/
def actionMonadUnitMulEquiv (A : Type u) [Monoid A] :
    (actionMonad A).obj (𝟙_ (Type u)) ≃* A where
  toFun (p : A × 𝟙_ (Type u)) := p.1
  invFun a := ((a, PUnit.unit) : A × 𝟙_ (Type u))
  left_inv (p : A × 𝟙_ (Type u)) := by rcases p with ⟨_, u⟩; cases u; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem actionMonadUnitMulEquiv_apply (A : Type u) [Monoid A] (p : A × 𝟙_ (Type u)) :
    dsimp% actionMonadUnitMulEquiv A p = p.1 := rfl

@[simp, grind =]
theorem actionMonadUnitMulEquiv_symm_apply (A : Type u) [Monoid A] (a : A) :
    dsimp% (actionMonadUnitMulEquiv A).symm a = ((a, PUnit.unit) : A × 𝟙_ (Type u)) := rfl

/-- Additive group isomorphism `F(1) ≃+ (ℤ, +, 0)` for `FreeAbelianGroup (𝟙_ (Type u))`. -/
noncomputable def freeAbelianGroupUnitAddEquiv : FreeAbelianGroup (𝟙_ (Type u)) ≃+ ℤ :=
  @FreeAbelianGroup.uniqueEquiv (𝟙_ (Type u)) (inferInstanceAs (Unique PUnit))

@[simp, grind =]
theorem freeAbelianGroupUnitAddEquiv_of (u : 𝟙_ (Type u)) :
    freeAbelianGroupUnitAddEquiv (FreeAbelianGroup.of u) = 1 :=
  FreeAbelianGroup.lift_apply_of (fun _ : 𝟙_ (Type u) ↦ (1 : ℤ)) u

@[simp, grind =]
theorem freeAbelianGroupUnitAddEquiv_symm_apply (n : ℤ) :
    freeAbelianGroupUnitAddEquiv.{u}.symm n =
      n • FreeAbelianGroup.of (PUnit.unit : 𝟙_ (Type u)) := rfl

/-- Explicit multiplicative equivalence `F(1) ≃* (ℤ, *, 1)` identifying the lax-monoidal-induced
monoid structure on `F(1)` with integer multiplication (which is not a group). -/
noncomputable def freeAbelianGroupMonadUnitMulEquiv :
    freeAbelianGroupMonad.{u}.obj (𝟙_ (Type u)) ≃* ℤ where
  toFun := freeAbelianGroupUnitAddEquiv.{u}
  invFun := freeAbelianGroupUnitAddEquiv.{u}.symm
  left_inv := freeAbelianGroupUnitAddEquiv.{u}.left_inv
  right_inv := freeAbelianGroupUnitAddEquiv.{u}.right_inv
  map_mul' (x y : FreeAbelianGroup (𝟙_ (Type u))) := by
    let L : FreeAbelianGroup (𝟙_ (Type u)) →+ FreeAbelianGroup (𝟙_ (Type u)) →+ ℤ :=
      { toFun := fun a ↦
          freeAbelianGroupUnitAddEquiv.{u}.toAddMonoidHom.comp
            ((FreeAbelianGroup.map (λ_ (𝟙_ (Type u))).hom).comp (freeAbelianGroupProd a))
        map_zero' := by ext; simp
        map_add' := fun _ _ ↦ by ext; simp }
    let R : FreeAbelianGroup (𝟙_ (Type u)) →+ FreeAbelianGroup (𝟙_ (Type u)) →+ ℤ :=
      (AddMonoidHom.mul.comp freeAbelianGroupUnitAddEquiv.{u}.toAddMonoidHom).compl₂
        freeAbelianGroupUnitAddEquiv.{u}.toAddMonoidHom
    have hLR : L = R := by
      ext u v; cases u; cases v
      let pt : 𝟙_ (Type u) := PUnit.unit
      change freeAbelianGroupUnitAddEquiv.{u}
          (FreeAbelianGroup.map (λ_ (𝟙_ (Type u))).hom
            (freeAbelianGroupProd (FreeAbelianGroup.of pt) (FreeAbelianGroup.of pt))) =
        freeAbelianGroupUnitAddEquiv.{u} (FreeAbelianGroup.of pt) *
          freeAbelianGroupUnitAddEquiv.{u} (FreeAbelianGroup.of pt)
      rw [freeAbelianGroupProd_of_of, FreeAbelianGroup.map_of_apply,
        freeAbelianGroupUnitAddEquiv_of, freeAbelianGroupUnitAddEquiv_of, mul_one]
    change L x y = R x y
    exact DFunLike.congr_fun (DFunLike.congr_fun hLR x) y

@[simp, grind =]
theorem freeAbelianGroupMonadUnitMulEquiv_apply (z : FreeAbelianGroup (𝟙_ (Type u))) :
    dsimp% freeAbelianGroupMonadUnitMulEquiv z = freeAbelianGroupUnitAddEquiv z := rfl

@[simp, grind =]
theorem freeAbelianGroupMonadUnitMulEquiv_symm_apply (n : ℤ) :
    dsimp% freeAbelianGroupMonadUnitMulEquiv.{u}.symm n =
      n • FreeAbelianGroup.of (PUnit.unit : 𝟙_ (Type u)) := rfl

end UnitMonoids

end Papers.arxiv_2303_14049
