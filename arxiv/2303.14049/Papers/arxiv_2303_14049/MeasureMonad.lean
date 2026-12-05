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

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Matrix.Basic

/-!
# The Finitely Supported Measure and Distribution Monads and Their Kleisli Matrices

This module formalizes the finitely supported `[0, ∞)`-valued measure monad `M` and probability
distribution submonad `D ⊆ M` on `Type u`, together with their lax braided monoidal structures and
concrete Kleisli matrix representations, from Section 2 of Tobias Fritz, Fabio Gadducci, Paolo
Perrone, and Davide Trotta, *Weakly Markov categories and weakly affine monads*
(`arXiv:2303.14049`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.14049».totalMass`, `Papers.«arxiv-2303.14049».totalMassAddHom`, and
  `Papers.«arxiv-2303.14049».measureProd`: total mass and product of finitely supported
  `ℝ≥0`-measures.
* `Papers.«arxiv-2303.14049».measureFunctor` and `Papers.«arxiv-2303.14049».measureMonad`: the
  finitely supported `[0, ∞)`-valued measure monad `M` on `Type u`, equipped with its product
  measure lax braided monoidal structure and monoidal unit/multiplication transformations.
* `Papers.«arxiv-2303.14049».DistCarrier`, `Papers.«arxiv-2303.14049».distFunctor`,
  `Papers.«arxiv-2303.14049».distMonad`, and `Papers.«arxiv-2303.14049».distToMeasure`: the
  finitely supported probability distribution submonad `D ⊆ M` of total mass `1`, with faithful
  monoidal monad inclusion `distToMeasure`.
* `Papers.«arxiv-2303.14049».ColFinsuppMatrix` and
  `Papers.«arxiv-2303.14049».StochasticColMatrix`: column-finitely-supported matrices and
  column-stochastic matrices over `ℝ≥0`, together with `kleisliMeasureMatrixEquiv`,
  `kleisliDistMatrixEquiv`, and finite-dimensional bridges `colFinsuppMatrixEquivMatrix` and
  `stochasticColMatrixEquivMatrix`.

## Source correspondence

* Section 2, Definition 2.3 (`monadM`) — `totalMass`, `measureProd`, `measureFunctor`,
  `measureMonad`, `measureMonad_map_ofHom_apply_fiber_sum`, `measureMonad_η_app_apply_apply`,
  `measureMonad_μ_app_apply_apply`, `DistCarrier`, `distFunctor`, `distMonad`, `distToMeasure`,
  and lax braided monoidal instances.
* Section 2.1, Example 2.9 (`kleisliM`) — `ColFinsuppMatrix`, `idColMatrix`, `compColMatrix`,
  `kroneckerColMatrix`, `kleisliMeasureMatrixEquiv`, `StochasticColMatrix`,
  `kleisliDistMatrixEquiv`, `colFinsuppMatrixEquivMatrix`, `stochasticColMatrixEquivMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2303_14049

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped NNReal BigOperators

universe u

attribute [local simp] types_tensorObj_def types_tensorUnit_def

/-! ### Total mass and product of finitely supported `ℝ≥0`-measures -/

/-- The total mass `∑_{x ∈ X} m(x)` of a finitely supported `ℝ≥0`-valued measure `m` on `X`. -/
noncomputable def totalMass {X : Type u} (m : X →₀ ℝ≥0) : ℝ≥0 := m.sum fun _ r ↦ r

theorem totalMass_def {X : Type u} (m : X →₀ ℝ≥0) : totalMass m = m.sum fun _ r ↦ r := rfl

@[simp, grind =]
theorem totalMass_zero {X : Type u} : totalMass (0 : X →₀ ℝ≥0) = 0 := Finsupp.sum_zero_index

@[simp, grind =]
theorem totalMass_single {X : Type u} (x : X) (r : ℝ≥0) :
    totalMass (Finsupp.single x r) = r := Finsupp.sum_single_index rfl

@[simp, grind =]
theorem totalMass_add {X : Type u} (m₁ m₂ : X →₀ ℝ≥0) :
    totalMass (m₁ + m₂) = totalMass m₁ + totalMass m₂ :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp, grind =]
theorem totalMass_smul {X : Type u} (c : ℝ≥0) (m : X →₀ ℝ≥0) :
    totalMass (c • m) = c * totalMass m := by
  rw [totalMass_def, totalMass_def, Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.mul_sum]; rfl

/-- `totalMass` bundled as an additive monoid homomorphism `(X →₀ ℝ≥0) →+ ℝ≥0`. -/
noncomputable def totalMassAddHom (X : Type u) : (X →₀ ℝ≥0) →+ ℝ≥0 where
  toFun := totalMass
  map_zero' := totalMass_zero
  map_add' := totalMass_add

@[simp, grind =]
theorem totalMassAddHom_apply {X : Type u} (m : X →₀ ℝ≥0) : totalMassAddHom X m = totalMass m :=
  rfl

@[simp, grind =]
theorem totalMass_finsetSum {X : Type u} {ι : Type*} (s : Finset ι) (f : ι → X →₀ ℝ≥0) :
    totalMass (∑ i ∈ s, f i) = ∑ i ∈ s, totalMass (f i) :=
  map_sum (totalMassAddHom X) f s

@[simp, grind =]
theorem totalMass_finsuppSum {X : Type u} {Y M : Type*} [Zero M] (f : Y →₀ M)
    (g : Y → M → X →₀ ℝ≥0) :
    totalMass (f.sum g) = f.sum fun y c ↦ totalMass (g y c) :=
  map_finsuppSum (totalMassAddHom X) f g

@[simp, grind =]
theorem totalMass_mapDomain {X Y : Type u} (f : X → Y) (m : X →₀ ℝ≥0) :
    totalMass (Finsupp.mapDomain f m) = totalMass m := by
  rw [totalMass_def, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ← totalMass_def]

@[grind =]
theorem totalMass_bind {X : Type u} (ξ : (X →₀ ℝ≥0) →₀ ℝ≥0) :
    totalMass (ξ.sum fun m r ↦ r • m) = ξ.sum fun m r ↦ r * totalMass m := by
  simp [totalMass_finsuppSum]

@[simp, grind =]
theorem totalMass_eq_zero {X : Type u} {m : X →₀ ℝ≥0} : totalMass m = 0 ↔ m = 0 := by
  classical
  rw [totalMass_def, Finsupp.sum, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ Finsupp.ext fun x ↦ ?_, fun h ↦ by subst h; simp⟩
  exact if hx : x ∈ m.support then h x hx else Finsupp.notMem_support_iff.mp hx

theorem totalMass_ne_zero {X : Type u} {m : X →₀ ℝ≥0} : totalMass m ≠ 0 ↔ m ≠ 0 :=
  not_congr totalMass_eq_zero

theorem totalMass_eq_finsum {X : Type u} (m : X →₀ ℝ≥0) : totalMass m = ∑ᶠ x, m x := by
  rw [totalMass_def, Finsupp.sum, finsum_eq_sum_of_support_subset (s := m.support)]
  exact fun _ hx ↦ Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hx)

theorem totalMass_fintype {X : Type u} [Fintype X] (m : X →₀ ℝ≥0) :
    totalMass m = ∑ x : X, m x :=
  Finsupp.sum_fintype m _ (fun _ ↦ rfl)

/-- The product measure `m₁ ⊗ m₂` on `X × Y` of two finitely supported `ℝ≥0`-measures, defined by
`(m₁ ⊗ m₂)(x, y) = m₁(x) m₂(y)`. -/
noncomputable def measureProd {X Y : Type u} (m₁ : X →₀ ℝ≥0) (m₂ : Y →₀ ℝ≥0) : X × Y →₀ ℝ≥0 :=
  m₁.sum fun x r₁ ↦ m₂.sum fun y r₂ ↦ Finsupp.single (x, y) (r₁ * r₂)

theorem measureProd_def {X Y : Type u} (m₁ : X →₀ ℝ≥0) (m₂ : Y →₀ ℝ≥0) :
    measureProd m₁ m₂ = m₁.sum fun x r₁ ↦ m₂.sum fun y r₂ ↦ Finsupp.single (x, y) (r₁ * r₂) :=
  rfl

@[simp, grind =]
theorem measureProd_apply {X Y : Type u} (m₁ : X →₀ ℝ≥0) (m₂ : Y →₀ ℝ≥0) (p : X × Y) :
    measureProd m₁ m₂ p = m₁ p.1 * m₂ p.2 := by
  classical
  rcases p with ⟨x, y⟩
  rw [measureProd_def, Finsupp.sum_apply]
  have hinner : ∀ a r₁, (m₂.sum fun b r₂ ↦ Finsupp.single (a, b) (r₁ * r₂)) (x, y) =
      if a = x then r₁ * m₂ y else 0 := fun a r₁ ↦ by
    rw [Finsupp.sum_apply, Finsupp.sum]
    split_ifs with hax
    · subst hax
      rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hby; simp [hby]
      · intro hy; simp [Finsupp.notMem_support_iff.mp hy]
    · exact Finset.sum_eq_zero fun b _ ↦ by simp [hax]
  simp_rw [hinner]
  rw [Finsupp.sum, Finset.sum_eq_single x]
  · simp
  · intro a _ hax; simp [hax]
  · intro hx; simp [Finsupp.notMem_support_iff.mp hx]

@[simp, grind =]
theorem measureProd_zero_left {X Y : Type u} (m₂ : Y →₀ ℝ≥0) :
    measureProd (0 : X →₀ ℝ≥0) m₂ = 0 := by ext; simp

@[simp, grind =]
theorem measureProd_zero_right {X Y : Type u} (m₁ : X →₀ ℝ≥0) :
    measureProd m₁ (0 : Y →₀ ℝ≥0) = 0 := by ext; simp

@[simp, grind =]
theorem measureProd_single {X Y : Type u} (x : X) (r₁ : ℝ≥0) (y : Y) (r₂ : ℝ≥0) :
    measureProd (Finsupp.single x r₁) (Finsupp.single y r₂) = Finsupp.single (x, y) (r₁ * r₂) := by
  classical
  ext ⟨x', y'⟩; simp only [measureProd_apply, Finsupp.single_apply, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy]

@[simp, grind =]
theorem measureProd_mapDomain {X X' Y Y' : Type u} (f : X → X') (g : Y → Y')
    (m₁ : X →₀ ℝ≥0) (m₂ : Y →₀ ℝ≥0) :
    Finsupp.mapDomain (Prod.map f g) (measureProd m₁ m₂) =
      measureProd (Finsupp.mapDomain f m₁) (Finsupp.mapDomain g m₂) := by
  have hmap1 : Finsupp.mapDomain (Prod.map f g) (measureProd m₁ m₂) =
      m₁.sum fun x r₁ ↦ Finsupp.mapDomain (Prod.map f g)
        (m₂.sum fun y r₂ ↦ Finsupp.single (x, y) (r₁ * r₂)) :=
    map_finsuppSum (Finsupp.mapDomain.addMonoidHom (Prod.map f g)) m₁ _
  have hmap2 : ∀ x (r₁ : ℝ≥0),
      Finsupp.mapDomain (Prod.map f g) (m₂.sum fun y r₂ ↦ Finsupp.single (x, y) (r₁ * r₂)) =
        m₂.sum fun y r₂ ↦ Finsupp.single (f x, g y) (r₁ * r₂) := fun x r₁ ↦ by
    simpa [Finsupp.mapDomain_single, Prod.map_apply] using
      map_finsuppSum (Finsupp.mapDomain.addMonoidHom (Prod.map f g)) m₂
        (fun y r₂ ↦ Finsupp.single (x, y) (r₁ * r₂))
  rw [hmap1]
  simp_rw [hmap2]
  rw [measureProd_def, Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by
    rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, Finsupp.single_add])]
  refine Finsupp.sum_congr fun x _ ↦ ?_
  exact (Finsupp.sum_mapDomain_index
    (h := fun y r₂ ↦ Finsupp.single (f x, y) (m₁ x * r₂))
    (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [mul_add, Finsupp.single_add])).symm

@[simp, grind =]
theorem totalMass_measureProd {X Y : Type u} (m₁ : X →₀ ℝ≥0) (m₂ : Y →₀ ℝ≥0) :
    totalMass (measureProd m₁ m₂) = totalMass m₁ * totalMass m₂ := by
  rw [measureProd_def, totalMass_finsuppSum]
  simp_rw [totalMass_finsuppSum, totalMass_single, ← Finsupp.mul_sum]
  rw [← Finsupp.sum_mul]; rfl

theorem measureProd_ne_zero {X Y : Type u} {m₁ : X →₀ ℝ≥0} {m₂ : Y →₀ ℝ≥0}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) : measureProd m₁ m₂ ≠ 0 := by
  rw [← totalMass_ne_zero, totalMass_measureProd]
  exact mul_ne_zero (totalMass_ne_zero.mpr hm₁) (totalMass_ne_zero.mpr hm₂)

theorem mapDomain_apply_fiber_sum {X Y : Type u} [DecidableEq Y] (f : X → Y)
    (m : X →₀ ℝ≥0) (y : Y) :
    Finsupp.mapDomain f m y = (m.support.filter fun x ↦ f x = y).sum (fun x ↦ m x) := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.single_apply]

/-! ### The Measure Monad `M` -/

/-- Underlying endofunctor `M(X) = (X →₀ ℝ≥0)` of the measure monad on `Type u`. -/
@[implicit_reducible, simps]
noncomputable def measureFunctor : Type u ⥤ Type u where
  obj X := X →₀ ℝ≥0
  map f := ↾(Finsupp.mapDomain f)
  map_id _ := by apply ConcreteCategory.hom_ext; intro m; exact Finsupp.mapDomain_id (v := m)
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro m; exact Finsupp.mapDomain_fun_comp f g (v := m)

/-- The finitely supported `[0, ∞)`-valued measure monad `M` on `Type u`. -/
@[implicit_reducible, simps! obj map η_app μ_app]
noncomputable def measureMonad : Monad (Type u) where
  toFunctor := measureFunctor
  η :=
    { app X := ↾fun x ↦ (Finsupp.single x (1 : ℝ≥0) : X →₀ ℝ≥0)
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext; intro _; exact Finsupp.mapDomain_single.symm }
  μ :=
    { app X := ↾fun (ξ : (X →₀ ℝ≥0) →₀ ℝ≥0) ↦ (ξ.sum fun m r ↦ r • m : X →₀ ℝ≥0)
      naturality X Y f := by
        apply ConcreteCategory.hom_ext; intro (ξ : (X →₀ ℝ≥0) →₀ ℝ≥0)
        change ((Finsupp.mapDomain (Finsupp.mapDomain f) ξ).sum fun (m : Y →₀ ℝ≥0) r ↦ r • m) =
          Finsupp.mapDomain f (ξ.sum fun (m : X →₀ ℝ≥0) r ↦ r • m)
        have h1 := Finsupp.sum_mapDomain_index (f := Finsupp.mapDomain f) (s := ξ)
          (h := fun (m : Y →₀ ℝ≥0) (r : ℝ≥0) ↦ r • m)
          (fun m ↦ zero_smul ℝ≥0 m) (fun m r₁ r₂ ↦ add_smul r₁ r₂ m)
        have h2 : Finsupp.mapDomain f (ξ.sum fun (m : X →₀ ℝ≥0) r ↦ r • m) =
            ξ.sum fun m r ↦ Finsupp.mapDomain f (r • m) :=
          map_finsuppSum (Finsupp.mapDomain.addMonoidHom f) ξ _
        rw [h1, h2]
        exact Finsupp.sum_congr fun _ _ ↦ (Finsupp.mapDomain_smul _ _).symm }
  assoc X := by
    apply ConcreteCategory.hom_ext; intro (Ψ : ((X →₀ ℝ≥0) →₀ ℝ≥0) →₀ ℝ≥0)
    refine Finsupp.ext fun x ↦ ?_
    change ((Finsupp.mapDomain (fun ξ : (X →₀ ℝ≥0) →₀ ℝ≥0 ↦ ξ.sum fun m r ↦ r • m) Ψ).sum
        fun m r ↦ r • m) x = ((Ψ.sum fun ξ s ↦ s • ξ).sum fun m r ↦ r • m) x
    rw [Finsupp.sum_mapDomain_index (fun m ↦ zero_smul ℝ≥0 m) (fun m r₁ r₂ ↦ add_smul r₁ r₂ m),
      Finsupp.sum_sum_index (fun m ↦ zero_smul ℝ≥0 m) (fun m r₁ r₂ ↦ add_smul r₁ r₂ m)]
    simp only [Finsupp.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finsupp.sum_congr fun ξ _ ↦ ?_
    rw [Finsupp.sum_smul_index' (fun m ↦ zero_mul (m x)), Finsupp.mul_sum]
    exact Finsupp.sum_congr fun _ _ ↦ (mul_assoc _ _ _).symm
  left_unit X := by
    apply ConcreteCategory.hom_ext; intro (m : X →₀ ℝ≥0)
    change (Finsupp.single m (1 : ℝ≥0)).sum (fun m' r ↦ r • m') = m
    rw [Finsupp.sum_single_index (zero_smul ℝ≥0 m), one_smul]
  right_unit X := by
    apply ConcreteCategory.hom_ext; intro (m : X →₀ ℝ≥0)
    change (Finsupp.mapDomain (fun a : X ↦ Finsupp.single a (1 : ℝ≥0)) m).sum
      (fun m' r ↦ r • m') = m
    rw [Finsupp.sum_mapDomain_index (fun m' ↦ zero_smul ℝ≥0 m') (fun m' r₁ r₂ ↦ add_smul r₁ r₂ m')]
    simp_rw [Finsupp.smul_single_one]; exact Finsupp.sum_single m

/-- Explicit fiber-sum pushforward formula `(M f)(m)(y) = ∑_{x ∈ f⁻¹(y)} m(x)` for `measureMonad`.
-/
theorem measureMonad_map_ofHom_apply_fiber_sum {X Y : Type u} [DecidableEq Y]
    (f : X → Y) (m : X →₀ ℝ≥0) (y : Y) :
    (dsimp% measureMonad.map (↾f) m) y =
      (m.support.filter fun x ↦ f x = y).sum (fun x ↦ m x) :=
  mapDomain_apply_fiber_sum f m y

theorem measureMonad_η_app_apply_apply {X : Type u} [DecidableEq X] (x x' : X) :
    (dsimp% measureMonad.η.app X x) x' = if x = x' then 1 else 0 :=
  Finsupp.single_apply

/-- Explicit expectation formula `(E ξ)(x) = ∑_{m ∈ supp(ξ)} ξ(m) m(x)` for `measureMonad.μ`. -/
@[grind =]
theorem measureMonad_μ_app_apply_apply {X : Type u} (ξ : (X →₀ ℝ≥0) →₀ ℝ≥0) (x : X) :
    (dsimp% measureMonad.μ.app X ξ) x = ∑ m ∈ ξ.support, ξ m * m x := by
  rw [Finsupp.sum_apply]; rfl

/-- Lax monoidal structure on `measureMonad.toFunctor` via `measureProd`. -/
noncomputable scoped instance instLaxMonoidalMeasureMonad :
    measureMonad.{u}.toFunctor.LaxMonoidal where
  ε := ↾fun (_ : PUnit) ↦ (Finsupp.single PUnit.unit (1 : ℝ≥0) : PUnit →₀ ℝ≥0)
  μ X Y := ↾fun (p : (X →₀ ℝ≥0) × (Y →₀ ℝ≥0)) ↦ (measureProd p.1 p.2 : X × Y →₀ ℝ≥0)
  μ_natural_left f Z := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨m₁, m₂⟩
    have hf : (⇑(f ▷ Z) : _ → _) = Prod.map f id := funext fun _ ↦ rfl
    rw [hf, measureProd_mapDomain, Finsupp.mapDomain_id]
  μ_natural_right Z f := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨m₁, m₂⟩
    have hf : (⇑(Z ◁ f) : _ → _) = Prod.map id f := funext fun _ ↦ rfl
    rw [hf, measureProd_mapDomain, Finsupp.mapDomain_id]
  associativity X Y Z := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨⟨m₁, m₂⟩, m₃⟩
    refine Finsupp.ext fun ⟨x, y, z⟩ ↦ ?_
    let e : (X × Y) × Z ≃ X × Y × Z := Equiv.prodAssoc X Y Z
    change Finsupp.mapDomain e (measureProd (measureProd m₁ m₂) m₃) (x, (y, z)) =
      measureProd m₁ (measureProd m₂ m₃) (x, (y, z))
    rw [Finsupp.mapDomain_equiv_apply]; simp [e, mul_assoc]
  left_unitality X := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨u, m⟩; cases u
    refine Finsupp.ext fun x ↦ ?_
    let e : PUnit × X ≃ X := Equiv.punitProd X
    change m x = Finsupp.mapDomain e (measureProd (Finsupp.single PUnit.unit 1) m) x
    rw [Finsupp.mapDomain_equiv_apply]; simp [e]
  right_unitality X := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨m, u⟩; cases u
    refine Finsupp.ext fun x ↦ ?_
    let e : X × PUnit ≃ X := Equiv.prodPUnit X
    change m x = Finsupp.mapDomain e (measureProd m (Finsupp.single PUnit.unit 1)) x
    rw [Finsupp.mapDomain_equiv_apply]; simp [e]

@[simp, grind =]
theorem measureMonad_ε_apply (u : 𝟙_ (Type u)) :
    dsimp% Functor.LaxMonoidal.ε measureMonad.toFunctor u =
      Finsupp.single PUnit.unit (1 : ℝ≥0) := rfl

@[simp, grind =]
theorem measureMonad_tensorμ_apply {X Y : Type u} (m₁ : X →₀ ℝ≥0) (m₂ : Y →₀ ℝ≥0) :
    dsimp% Functor.LaxMonoidal.μ measureMonad.toFunctor X Y (m₁, m₂) =
      measureProd m₁ m₂ := rfl

/-- Lax braided monoidal structure on `measureMonad.toFunctor`. -/
noncomputable scoped instance instLaxBraidedMeasureMonad :
    measureMonad.{u}.toFunctor.LaxBraided where
  braided X Y := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨m₁, m₂⟩
    refine Finsupp.ext fun ⟨y, x⟩ ↦ ?_
    let e : X × Y ≃ Y × X := Equiv.prodComm X Y
    change Finsupp.mapDomain e (measureProd m₁ m₂) (y, x) = measureProd m₂ m₁ (y, x)
    rw [Finsupp.mapDomain_equiv_apply]; simp [e, mul_comm]

/-- The unit `η` of `measureMonad` is a monoidal natural transformation. -/
scoped instance instIsMonoidalEtaMeasureMonad :
    NatTrans.IsMonoidal (F₁ := 𝟭 (Type u)) (F₂ := measureMonad.{u}.toFunctor)
      measureMonad.{u}.η where
  unit := by apply ConcreteCategory.hom_ext; intro u; dsimp at u ⊢; cases u; rfl
  tensor _ _ := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨x, y⟩
    rw [measureProd_single, one_mul]

/-- The multiplication `μ` of `measureMonad` is a monoidal natural transformation. -/
scoped instance instIsMonoidalMuMeasureMonad :
    NatTrans.IsMonoidal
      (F₁ := measureMonad.{u}.toFunctor ⋙ measureMonad.{u}.toFunctor)
      (F₂ := measureMonad.{u}.toFunctor)
      measureMonad.{u}.μ where
  unit := by
    apply ConcreteCategory.hom_ext; intro u; dsimp at u ⊢; cases u
    rw [Finsupp.mapDomain_single, measureMonad_ε_apply,
      Finsupp.sum_single_index (zero_smul ℝ≥0 (Finsupp.single PUnit.unit (1 : ℝ≥0))), one_smul]
  tensor X Y := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨ξ₁, ξ₂⟩
    refine Finsupp.ext fun ⟨x, y⟩ ↦ ?_
    change ((Finsupp.mapDomain
        (fun q : (X →₀ ℝ≥0) × (Y →₀ ℝ≥0) ↦ measureProd q.1 q.2)
        (measureProd ξ₁ ξ₂)).sum fun m r ↦ r • m) (x, y) =
      measureProd (ξ₁.sum fun m₁ r₁ ↦ r₁ • m₁) (ξ₂.sum fun m₂ r₂ ↦ r₂ • m₂) (x, y)
    rw [Finsupp.sum_mapDomain_index
        (h := fun (m : X × Y →₀ ℝ≥0) (r : ℝ≥0) ↦ r • m)
        (fun m ↦ zero_smul ℝ≥0 m)
        (fun m r₁ r₂ ↦ add_smul r₁ r₂ m),
      measureProd_def,
      Finsupp.sum_sum_index
        (h := fun (q : (X →₀ ℝ≥0) × (Y →₀ ℝ≥0)) (r : ℝ≥0) ↦ r • measureProd q.1 q.2)
        (fun _ ↦ zero_smul ℝ≥0 _) (fun _ r₁ r₂ ↦ add_smul r₁ r₂ _)]
    simp_rw [Finsupp.sum_sum_index
        (h := fun (q : (X →₀ ℝ≥0) × (Y →₀ ℝ≥0)) (r : ℝ≥0) ↦ r • measureProd q.1 q.2)
        (fun _ ↦ zero_smul ℝ≥0 _) (fun _ r₁ r₂ ↦ add_smul r₁ r₂ _),
      Finsupp.sum_single_index
        (h := fun (q : (X →₀ ℝ≥0) × (Y →₀ ℝ≥0)) (r : ℝ≥0) ↦ r • measureProd q.1 q.2)
        (zero_smul ℝ≥0 _)]
    simp only [Finsupp.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, measureProd_apply]
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### The Distribution Submonad `D ⊆ M` -/

/-- The carrier `D(X) = { p : X →₀ ℝ≥0 // totalMass p = 1 }` of finitely supported probability
distributions on `X`. -/
def DistCarrier (X : Type u) : Type u := { p : X →₀ ℝ≥0 // totalMass p = 1 }

@[ext]
theorem DistCarrier.ext {X : Type u} {p q : DistCarrier X} (h : p.val = q.val) : p = q :=
  Subtype.ext h

@[simp, grind =]
theorem DistCarrier.totalMass_val {X : Type u} (p : DistCarrier X) : totalMass p.val = 1 :=
  p.property

@[simp]
theorem DistCarrier.val_ne_zero {X : Type u} (p : DistCarrier X) : p.val ≠ 0 := by
  rw [← totalMass_ne_zero, p.totalMass_val]; exact one_ne_zero

/-- Dirac probability distribution `δ_x ∈ D(X)`. -/
noncomputable def DistCarrier.dirac {X : Type u} (x : X) : DistCarrier X :=
  ⟨Finsupp.single x 1, totalMass_single x 1⟩

@[simp, grind =]
theorem DistCarrier.val_dirac {X : Type u} (x : X) :
    (DistCarrier.dirac x).val = Finsupp.single x 1 := rfl

/-- Pushforward of a finitely supported probability distribution along `f : X → Y`. -/
noncomputable def DistCarrier.map {X Y : Type u} (f : X → Y) (p : DistCarrier X) :
    DistCarrier Y :=
  ⟨Finsupp.mapDomain f p.val, by rw [totalMass_mapDomain, p.totalMass_val]⟩

@[simp, grind =]
theorem DistCarrier.val_map {X Y : Type u} (f : X → Y) (p : DistCarrier X) :
    (DistCarrier.map f p).val = Finsupp.mapDomain f p.val := rfl

/-- Monad multiplication (barycenter / expectation) on `D(D(X)) → D(X)`. -/
noncomputable def DistCarrier.join {X : Type u} (Ξ : DistCarrier (DistCarrier X)) :
    DistCarrier X :=
  ⟨Ξ.val.sum fun p r ↦ r • p.val, by
    rw [totalMass_finsuppSum]
    simp_rw [totalMass_smul, DistCarrier.totalMass_val, mul_one]
    exact Ξ.totalMass_val⟩

@[simp, grind =]
theorem DistCarrier.val_join {X : Type u} (Ξ : DistCarrier (DistCarrier X)) :
    (DistCarrier.join Ξ).val = Ξ.val.sum fun p r ↦ r • p.val := rfl

/-- Product probability distribution `p₁ ⊗ p₂ ∈ D(X × Y)`. -/
noncomputable def DistCarrier.prod {X Y : Type u} (p₁ : DistCarrier X) (p₂ : DistCarrier Y) :
    DistCarrier (X × Y) :=
  ⟨measureProd p₁.val p₂.val, by
    rw [totalMass_measureProd, p₁.totalMass_val, p₂.totalMass_val, mul_one]⟩

@[simp, grind =]
theorem DistCarrier.val_prod {X Y : Type u} (p₁ : DistCarrier X) (p₂ : DistCarrier Y) :
    (DistCarrier.prod p₁ p₂).val = measureProd p₁.val p₂.val := rfl

private theorem mapDomain_val_join_eq {X : Type u} (Ξ : DistCarrier (DistCarrier X)) :
    (DistCarrier.join Ξ).val =
      measureMonad.μ.app X
        (Finsupp.mapDomain (Subtype.val : DistCarrier X → X →₀ ℝ≥0) Ξ.val) := by
  rw [DistCarrier.val_join, measureMonad_μ_app]; dsimp
  exact (Finsupp.sum_mapDomain_index
    (h := fun (m : X →₀ ℝ≥0) (r : ℝ≥0) ↦ r • m)
    (fun m ↦ zero_smul ℝ≥0 m) (fun m r₁ r₂ ↦ add_smul r₁ r₂ m)).symm

/-- Underlying endofunctor `D` of the distribution monad on `Type u`. -/
@[implicit_reducible, simps]
noncomputable def distFunctor : Type u ⥤ Type u where
  obj := DistCarrier
  map f := ↾(DistCarrier.map f)
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro p
    exact DistCarrier.ext (Finsupp.mapDomain_id (v := p.val))
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro p
    exact DistCarrier.ext (Finsupp.mapDomain_fun_comp f g (v := p.val))

/-- The finitely supported probability distribution monad `D` on `Type u`. -/
@[implicit_reducible, simps! obj map η_app μ_app]
noncomputable def distMonad : Monad (Type u) where
  toFunctor := distFunctor
  η :=
    { app _ := ↾DistCarrier.dirac
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext; intro _
        exact DistCarrier.ext Finsupp.mapDomain_single.symm }
  μ :=
    { app _ := ↾DistCarrier.join
      naturality X Y f := by
        apply ConcreteCategory.hom_ext; intro (Ξ : DistCarrier (DistCarrier X))
        dsimp; refine DistCarrier.ext ?_
        change (DistCarrier.join (DistCarrier.map (DistCarrier.map ⇑f) Ξ)).val =
          Finsupp.mapDomain ⇑f (DistCarrier.join Ξ).val
        simp only [DistCarrier.val_join, DistCarrier.val_map]
        have h1 := Finsupp.sum_mapDomain_index (f := DistCarrier.map ⇑f) (s := Ξ.val)
          (h := fun (p : DistCarrier Y) (r : ℝ≥0) ↦ r • p.val)
          (fun p ↦ zero_smul ℝ≥0 p.val) (fun p r₁ r₂ ↦ add_smul r₁ r₂ p.val)
        have h2 : Finsupp.mapDomain ⇑f (Ξ.val.sum fun p r ↦ r • p.val) =
            Ξ.val.sum fun p r ↦ Finsupp.mapDomain ⇑f (r • p.val) :=
          map_finsuppSum (Finsupp.mapDomain.addMonoidHom ⇑f) Ξ.val _
        rw [h1, h2]
        exact Finsupp.sum_congr fun _ _ ↦ (Finsupp.mapDomain_smul _ _).symm }
  assoc X := by
    apply ConcreteCategory.hom_ext; intro (Ψ : DistCarrier (DistCarrier (DistCarrier X)))
    dsimp; refine DistCarrier.ext (Finsupp.ext fun x ↦ ?_)
    change (DistCarrier.join (DistCarrier.map DistCarrier.join Ψ)).val x =
      (DistCarrier.join (DistCarrier.join Ψ)).val x
    simp only [DistCarrier.val_join, DistCarrier.val_map]
    rw [Finsupp.sum_mapDomain_index
        (h := fun (p : DistCarrier X) (r : ℝ≥0) ↦ r • p.val)
        (fun p ↦ zero_smul ℝ≥0 p.val) (fun p r₁ r₂ ↦ add_smul r₁ r₂ p.val),
      Finsupp.sum_sum_index
        (h := fun (p : DistCarrier X) (r : ℝ≥0) ↦ r • p.val)
        (fun p ↦ zero_smul ℝ≥0 p.val) (fun p r₁ r₂ ↦ add_smul r₁ r₂ p.val)]
    simp only [Finsupp.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finsupp.sum_congr fun Ξ _ ↦ ?_
    rw [DistCarrier.val_join, Finsupp.sum_apply, Finsupp.mul_sum,
      Finsupp.sum_smul_index' (fun p ↦ zero_mul (p.val x))]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Finsupp.sum_congr fun _ _ ↦ (mul_assoc _ _ _).symm
  left_unit X := by
    apply ConcreteCategory.hom_ext; intro (p : DistCarrier X); dsimp; refine DistCarrier.ext ?_
    rw [DistCarrier.val_join, DistCarrier.val_dirac,
      Finsupp.sum_single_index (zero_smul ℝ≥0 p.val), one_smul]
  right_unit X := by
    apply ConcreteCategory.hom_ext; intro (p : DistCarrier X); dsimp; refine DistCarrier.ext ?_
    rw [DistCarrier.val_join, DistCarrier.val_map,
      Finsupp.sum_mapDomain_index
        (h := fun (q : DistCarrier X) (r : ℝ≥0) ↦ r • q.val)
        (fun q ↦ zero_smul ℝ≥0 q.val) (fun q r₁ r₂ ↦ add_smul r₁ r₂ q.val)]
    simp_rw [DistCarrier.val_dirac, Finsupp.smul_single_one]
    exact Finsupp.sum_single p.val

/-- Faithful monad inclusion morphism `D ⟶ M` from the distribution monad to the measure monad. -/
noncomputable def distToMeasure : distMonad.{u} ⟶ measureMonad.{u} where
  app X := ↾(Subtype.val : DistCarrier X → X →₀ ℝ≥0)
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; rfl
  app_η _ := by apply ConcreteCategory.hom_ext; intro _; rfl
  app_μ X := by
    apply ConcreteCategory.hom_ext; intro (Ξ : DistCarrier (DistCarrier X))
    exact mapDomain_val_join_eq Ξ

@[simp, grind =]
theorem distToMeasure_app_apply {X : Type u} (p : DistCarrier X) :
    dsimp% distToMeasure.app X p = p.val := rfl

theorem distToMeasure_app_injective (X : Type u) :
    Function.Injective (distToMeasure.app X) := fun _ _ h ↦ Subtype.val_injective h

instance instMonoDistToMeasureApp (X : Type u) : Mono (distToMeasure.app X) :=
  (mono_iff_injective _).mpr (distToMeasure_app_injective X)

/-- Lax monoidal structure on `distMonad.toFunctor` induced by product distributions. -/
noncomputable scoped instance instLaxMonoidalDistMonad :
    distMonad.{u}.toFunctor.LaxMonoidal where
  ε := ↾fun (_ : PUnit) ↦ DistCarrier.dirac PUnit.unit
  μ X Y := ↾fun (p : DistCarrier X × DistCarrier Y) ↦ DistCarrier.prod p.1 p.2
  μ_natural_left f X' := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨p₁, p₂⟩
    refine DistCarrier.ext ?_
    have hf : (⇑(f ▷ X') : _ → _) = Prod.map f id := funext fun _ ↦ rfl
    change measureProd (Finsupp.mapDomain ⇑f p₁.val) p₂.val =
      Finsupp.mapDomain ⇑(f ▷ X') (measureProd p₁.val p₂.val)
    rw [hf, measureProd_mapDomain, Finsupp.mapDomain_id]
  μ_natural_right X' f := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨p₁, p₂⟩
    refine DistCarrier.ext ?_
    have hf : (⇑(X' ◁ f) : _ → _) = Prod.map id f := funext fun _ ↦ rfl
    change measureProd p₁.val (Finsupp.mapDomain ⇑f p₂.val) =
      Finsupp.mapDomain ⇑(X' ◁ f) (measureProd p₁.val p₂.val)
    rw [hf, measureProd_mapDomain, Finsupp.mapDomain_id]
  associativity X Y Z := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨⟨p₁, p₂⟩, p₃⟩
    refine DistCarrier.ext (Finsupp.ext fun ⟨x, y, z⟩ ↦ ?_)
    let e : (X × Y) × Z ≃ X × Y × Z := Equiv.prodAssoc X Y Z
    change Finsupp.mapDomain e (measureProd (measureProd p₁.val p₂.val) p₃.val) (x, (y, z)) =
      measureProd p₁.val (measureProd p₂.val p₃.val) (x, (y, z))
    rw [Finsupp.mapDomain_equiv_apply]; simp [e, mul_assoc]
  left_unitality X := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨u, p⟩; cases u
    refine DistCarrier.ext (Finsupp.ext fun x ↦ ?_)
    let e : PUnit × X ≃ X := Equiv.punitProd X
    change p.val x = Finsupp.mapDomain e (measureProd (Finsupp.single PUnit.unit 1) p.val) x
    rw [Finsupp.mapDomain_equiv_apply]; simp [e]
  right_unitality X := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨p, u⟩; cases u
    refine DistCarrier.ext (Finsupp.ext fun x ↦ ?_)
    let e : X × PUnit ≃ X := Equiv.prodPUnit X
    change p.val x = Finsupp.mapDomain e (measureProd p.val (Finsupp.single PUnit.unit 1)) x
    rw [Finsupp.mapDomain_equiv_apply]; simp [e]

@[simp, grind =]
theorem distMonad_ε_apply (u : 𝟙_ (Type u)) :
    dsimp% Functor.LaxMonoidal.ε distMonad.toFunctor u =
      DistCarrier.dirac PUnit.unit := rfl

@[simp, grind =]
theorem distMonad_tensorμ_apply {X Y : Type u} (p₁ : DistCarrier X) (p₂ : DistCarrier Y) :
    dsimp% Functor.LaxMonoidal.μ distMonad.toFunctor X Y (p₁, p₂) =
      DistCarrier.prod p₁ p₂ := rfl

/-- Lax braided monoidal structure on `distMonad.toFunctor`. -/
noncomputable scoped instance instLaxBraidedDistMonad :
    distMonad.{u}.toFunctor.LaxBraided where
  braided X Y := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨p₁, p₂⟩
    refine DistCarrier.ext (Finsupp.ext fun ⟨y, x⟩ ↦ ?_)
    let e : X × Y ≃ Y × X := Equiv.prodComm X Y
    change Finsupp.mapDomain e (measureProd p₁.val p₂.val) (y, x) =
      measureProd p₂.val p₁.val (y, x)
    rw [Finsupp.mapDomain_equiv_apply]; simp [e, mul_comm]

/-- The submonad inclusion `distToMeasure : D ⟶ M` is a monoidal natural transformation. -/
scoped instance instIsMonoidalDistToMeasure :
    NatTrans.IsMonoidal
      (F₁ := distMonad.{u}.toFunctor)
      (F₂ := measureMonad.{u}.toFunctor)
      distToMeasure.toNatTrans where
  unit := by apply ConcreteCategory.hom_ext; intro u; dsimp at u ⊢
  tensor _ _ := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨p₁, p₂⟩; rfl

/-- The unit `η` of `distMonad` is a monoidal natural transformation. -/
scoped instance instIsMonoidalEtaDistMonad :
    NatTrans.IsMonoidal (F₁ := 𝟭 (Type u)) (F₂ := distMonad.{u}.toFunctor)
      distMonad.{u}.η where
  unit := by apply ConcreteCategory.hom_ext; intro u; dsimp at u ⊢; cases u; rfl
  tensor _ _ := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨x, y⟩
    refine DistCarrier.ext ?_
    change Finsupp.single (x, y) (1 : ℝ≥0) = measureProd (Finsupp.single x 1) (Finsupp.single y 1)
    rw [measureProd_single, one_mul]

/-- The multiplication `μ` of `distMonad` is a monoidal natural transformation. -/
scoped instance instIsMonoidalMuDistMonad :
    NatTrans.IsMonoidal
      (F₁ := distMonad.{u}.toFunctor ⋙ distMonad.{u}.toFunctor)
      (F₂ := distMonad.{u}.toFunctor)
      distMonad.{u}.μ where
  unit := by
    apply ConcreteCategory.hom_ext; intro u; dsimp at u ⊢; cases u; refine DistCarrier.ext ?_
    change (DistCarrier.join (DistCarrier.map (fun _ : PUnit ↦ DistCarrier.dirac PUnit.unit)
        (DistCarrier.dirac PUnit.unit))).val =
      (DistCarrier.dirac PUnit.unit).val
    rw [DistCarrier.val_join, DistCarrier.val_map, DistCarrier.val_dirac,
      Finsupp.mapDomain_single,
      Finsupp.sum_single_index
        (h := fun (p : DistCarrier PUnit) (r : ℝ≥0) ↦ r • p.val)
        (zero_smul ℝ≥0 _), one_smul]
    rfl
  tensor X Y := by
    apply ConcreteCategory.hom_ext; intro p; dsimp at p ⊢; rcases p with ⟨Ξ₁, Ξ₂⟩
    refine DistCarrier.ext (Finsupp.ext fun ⟨x, y⟩ ↦ ?_)
    change ((Finsupp.mapDomain
        (fun q : DistCarrier X × DistCarrier Y ↦ DistCarrier.prod q.1 q.2)
        (measureProd Ξ₁.val Ξ₂.val)).sum fun p r ↦ r • p.val) (x, y) =
      measureProd (Ξ₁.val.sum fun p₁ r₁ ↦ r₁ • p₁.val)
        (Ξ₂.val.sum fun p₂ r₂ ↦ r₂ • p₂.val) (x, y)
    let hsum : DistCarrier X × DistCarrier Y → ℝ≥0 → X × Y →₀ ℝ≥0 :=
      fun q r ↦ r • (DistCarrier.prod q.1 q.2).val
    rw [Finsupp.sum_mapDomain_index
        (h := fun (p : DistCarrier (X × Y)) (r : ℝ≥0) ↦ r • p.val)
        (fun p ↦ zero_smul ℝ≥0 p.val) (fun p r₁ r₂ ↦ add_smul r₁ r₂ p.val),
      measureProd_def,
      Finsupp.sum_sum_index (h := hsum)
        (fun _ ↦ zero_smul ℝ≥0 _) (fun _ r₁ r₂ ↦ add_smul r₁ r₂ _)]
    simp_rw [Finsupp.sum_sum_index (h := hsum)
        (fun _ ↦ zero_smul ℝ≥0 _) (fun _ r₁ r₂ ↦ add_smul r₁ r₂ _),
      Finsupp.sum_single_index (h := hsum) (zero_smul ℝ≥0 _)]
    simp only [hsum, DistCarrier.val_prod, Finsupp.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, measureProd_apply]
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Matrix and Stochastic Matrix Representations of `Kleisli M` and `Kleisli D` -/

/-- A matrix `k(y | x)` with rows indexed by `Y`, columns indexed by `X`, entries in `ℝ≥0`, and
finite column support `{ y : Y | k(y | x) ≠ 0 }` for every `x : X`. -/
structure ColFinsuppMatrix (X Y : Type u) : Type u where
  /-- Matrix entry `k(y | x)` at row `y : Y` and column `x : X`. -/
  entry : Y → X → ℝ≥0
  /-- Each column `y ↦ k(y | x)` has finite support. -/
  finite_col_support : ∀ x : X, (Function.support fun y ↦ entry y x).Finite

@[ext]
theorem ColFinsuppMatrix.ext {X Y : Type u} {A B : ColFinsuppMatrix X Y}
    (h : ∀ y x, A.entry y x = B.entry y x) : A = B := by
  cases A; cases B; simp only [mk.injEq]; funext y x; exact h y x

/-- Column `x` of a `ColFinsuppMatrix X Y` as a finitely supported measure `Y →₀ ℝ≥0`. -/
noncomputable def ColFinsuppMatrix.col {X Y : Type u} (A : ColFinsuppMatrix X Y) (x : X) :
    Y →₀ ℝ≥0 :=
  Finsupp.onFinset (A.finite_col_support x).toFinset (fun y ↦ A.entry y x) fun _ hy ↦
    (A.finite_col_support x).mem_toFinset.mpr hy

@[simp, grind =]
theorem ColFinsuppMatrix.col_apply {X Y : Type u} (A : ColFinsuppMatrix X Y) (x : X) (y : Y) :
    A.col x y = A.entry y x := rfl

@[simp, grind =]
theorem ColFinsuppMatrix.support_col {X Y : Type u} (A : ColFinsuppMatrix X Y) (x : X) :
    (A.col x).support = (A.finite_col_support x).toFinset := by
  ext y; simp [ColFinsuppMatrix.col, Function.mem_support]

/-- Identity column-finitely-supported matrix `I(y | x) = δ_{x, y}`. -/
noncomputable def idColMatrix (X : Type u) : ColFinsuppMatrix X X where
  entry y x := Finsupp.single x 1 y
  finite_col_support x :=
    (Finsupp.single x (1 : ℝ≥0)).support.finite_toSet.subset fun _ hy ↦ by
      simpa [Function.mem_support] using hy

theorem idColMatrix_entry_def {X : Type u} (y x : X) :
    (idColMatrix X).entry y x = Finsupp.single x 1 y := rfl

@[simp, grind =]
theorem idColMatrix_entry {X : Type u} [DecidableEq X] (y x : X) :
    (idColMatrix X).entry y x = if x = y then 1 else 0 := Finsupp.single_apply

@[simp, grind =]
theorem idColMatrix_col {X : Type u} (x : X) :
    (idColMatrix X).col x = Finsupp.single x 1 := by ext y; rfl

/-- Matrix multiplication `(B * A)(z | x) = ∑ᶠ y, B(z | y) * A(y | x)` of column-finitely-supported
matrices (Kleisli composition `f ≫ g` multiplies `g`'s matrix on the left of `f`'s matrix). -/
noncomputable def compColMatrix {X Y Z : Type u} (A : ColFinsuppMatrix X Y)
    (B : ColFinsuppMatrix Y Z) : ColFinsuppMatrix X Z where
  entry z x := (A.col x).sum fun y r ↦ r * B.entry z y
  finite_col_support x := by
    classical
    refine ((A.col x).support.biUnion fun y ↦ (B.col y).support).finite_toSet.subset fun z hz ↦ ?_
    rw [Function.mem_support, Finsupp.sum] at hz
    obtain ⟨y, hy, hyz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨y, hy, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hyz)⟩)

theorem compColMatrix_entry {X Y Z : Type u} (A : ColFinsuppMatrix X Y)
    (B : ColFinsuppMatrix Y Z) (z : Z) (x : X) :
    (compColMatrix A B).entry z x = (A.col x).sum fun y r ↦ r * B.entry z y := rfl

theorem compColMatrix_entry_eq_finsum {X Y Z : Type u} (A : ColFinsuppMatrix X Y)
    (B : ColFinsuppMatrix Y Z) (z : Z) (x : X) :
    (compColMatrix A B).entry z x = ∑ᶠ y : Y, B.entry z y * A.entry y x := by
  rw [compColMatrix_entry, Finsupp.sum,
    finsum_eq_sum_of_support_subset (s := (A.col x).support)]
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact fun _ hy ↦ Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hy))

theorem compColMatrix_entry_fintype {X Y Z : Type u} [Fintype Y] (A : ColFinsuppMatrix X Y)
    (B : ColFinsuppMatrix Y Z) (z : Z) (x : X) :
    (compColMatrix A B).entry z x = ∑ y : Y, B.entry z y * A.entry y x := by
  rw [compColMatrix_entry_eq_finsum, finsum_eq_sum_of_fintype]

@[simp, grind =]
theorem compColMatrix_col {X Y Z : Type u} (A : ColFinsuppMatrix X Y)
    (B : ColFinsuppMatrix Y Z) (x : X) :
    (compColMatrix A B).col x = (A.col x).sum fun y r ↦ r • B.col y := by
  ext z; simp [compColMatrix_entry]

/-- Kronecker product `(A ⊗ B)((y₁, y₂) | (x₁, x₂)) = A(y₁ | x₁) * B(y₂ | x₂)` of
column-finitely-supported matrices. -/
noncomputable def kroneckerColMatrix {X₁ Y₁ X₂ Y₂ : Type u}
    (A : ColFinsuppMatrix X₁ Y₁) (B : ColFinsuppMatrix X₂ Y₂) :
    ColFinsuppMatrix (X₁ × X₂) (Y₁ × Y₂) where
  entry q p := A.entry q.1 p.1 * B.entry q.2 p.2
  finite_col_support p :=
    ((A.finite_col_support p.1).prod (B.finite_col_support p.2)).subset fun _ h ↦
      ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

@[simp, grind =]
theorem kroneckerColMatrix_entry {X₁ Y₁ X₂ Y₂ : Type u}
    (A : ColFinsuppMatrix X₁ Y₁) (B : ColFinsuppMatrix X₂ Y₂)
    (y₁ : Y₁) (y₂ : Y₂) (x₁ : X₁) (x₂ : X₂) :
    (kroneckerColMatrix A B).entry (y₁, y₂) (x₁, x₂) = A.entry y₁ x₁ * B.entry y₂ x₂ := rfl

@[simp, grind =]
theorem kroneckerColMatrix_col {X₁ Y₁ X₂ Y₂ : Type u}
    (A : ColFinsuppMatrix X₁ Y₁) (B : ColFinsuppMatrix X₂ Y₂) (p : X₁ × X₂) :
    (kroneckerColMatrix A B).col p = measureProd (A.col p.1) (B.col p.2) := by
  rcases p with ⟨x₁, x₂⟩; refine Finsupp.ext fun ⟨y₁, y₂⟩ ↦ ?_; simp

/-- Explicit equivalence between morphisms `X ⟶ Y` in `Kleisli measureMonad` and
column-finitely-supported `ℝ≥0`-matrices `ColFinsuppMatrix X Y`. -/
noncomputable def kleisliMeasureMatrixEquiv (X Y : Type u) :
    (Kleisli.mk measureMonad X ⟶ Kleisli.mk measureMonad Y) ≃ ColFinsuppMatrix X Y where
  toFun f :=
    { entry := fun y x ↦ (dsimp% f.of x) y
      finite_col_support := fun x ↦
        (dsimp% f.of x).support.finite_toSet.subset fun _ hy ↦ by
          simpa [Function.mem_support] using hy }
  invFun A := ⟨↾(A.col : X → Y →₀ ℝ≥0)⟩
  left_inv _ := by
    apply Kleisli.hom_ext; apply ConcreteCategory.hom_ext; intro x; dsimp at x ⊢
    exact Finsupp.ext fun _ ↦ rfl
  right_inv _ := ColFinsuppMatrix.ext fun _ _ ↦ rfl

@[simp, grind =]
theorem kleisliMeasureMatrixEquiv_apply_entry {X Y : Type u}
    (f : Kleisli.mk measureMonad X ⟶ Kleisli.mk measureMonad Y) (y : Y) (x : X) :
    (kleisliMeasureMatrixEquiv X Y f).entry y x = (dsimp% f.of x) y := rfl

@[simp, grind =]
theorem kleisliMeasureMatrixEquiv_symm_apply_of {X Y : Type u}
    (A : ColFinsuppMatrix X Y) (x : X) :
    dsimp% ((kleisliMeasureMatrixEquiv X Y).symm A).of x = A.col x := rfl

@[simp, grind =]
theorem kleisliMeasureMatrixEquiv_id (X : Type u) :
    kleisliMeasureMatrixEquiv X X (𝟙 (Kleisli.mk measureMonad X)) = idColMatrix X :=
  ColFinsuppMatrix.ext fun _ _ ↦ rfl

@[simp, grind =]
theorem kleisliMeasureMatrixEquiv_comp {X Y Z : Type u}
    (f : Kleisli.mk measureMonad X ⟶ Kleisli.mk measureMonad Y)
    (g : Kleisli.mk measureMonad Y ⟶ Kleisli.mk measureMonad Z) :
    kleisliMeasureMatrixEquiv X Z (f ≫ g) =
      compColMatrix (kleisliMeasureMatrixEquiv X Y f) (kleisliMeasureMatrixEquiv Y Z g) := by
  refine ColFinsuppMatrix.ext fun z x ↦ ?_
  have hcol : (kleisliMeasureMatrixEquiv X Y f).col x = f.of x := Finsupp.ext fun _ ↦ rfl
  rw [compColMatrix_entry, hcol]
  let fx : Y →₀ ℝ≥0 := f.of x
  let gof : Y → Z →₀ ℝ≥0 := ⇑g.of
  change ((Finsupp.mapDomain gof fx).sum fun m r ↦ r • m) z =
    fx.sum fun y r ↦ r * gof y z
  rw [Finsupp.sum_mapDomain_index (fun m ↦ zero_smul ℝ≥0 m) (fun m r₁ r₂ ↦ add_smul r₁ r₂ m),
    Finsupp.sum_apply]; rfl

theorem kleisliMeasureMatrixEquiv_prod {X₁ Y₁ X₂ Y₂ : Type u}
    (f₁ : Kleisli.mk measureMonad X₁ ⟶ Kleisli.mk measureMonad Y₁)
    (f₂ : Kleisli.mk measureMonad X₂ ⟶ Kleisli.mk measureMonad Y₂) :
    kleisliMeasureMatrixEquiv (X₁ × X₂) (Y₁ × Y₂)
        ⟨↾fun (p : X₁ × X₂) ↦
          measureProd (dsimp% f₁.of p.1) (dsimp% f₂.of p.2)⟩ =
      kroneckerColMatrix
        (kleisliMeasureMatrixEquiv X₁ Y₁ f₁)
        (kleisliMeasureMatrixEquiv X₂ Y₂ f₂) :=
  ColFinsuppMatrix.ext fun ⟨_, _⟩ ⟨_, _⟩ ↦ by simp

/-- Column-stochastic matrices: column-finitely-supported `ℝ≥0`-matrices whose columns each sum to
`1`. -/
def StochasticColMatrix (X Y : Type u) : Type u :=
  { k : ColFinsuppMatrix X Y // ∀ x : X, ∑ᶠ y : Y, k.entry y x = 1 }

@[ext]
theorem StochasticColMatrix.ext {X Y : Type u} {A B : StochasticColMatrix X Y}
    (h : A.val = B.val) : A = B := Subtype.ext h

theorem StochasticColMatrix.finsum_col {X Y : Type u} (A : StochasticColMatrix X Y) (x : X) :
    ∑ᶠ y : Y, A.val.entry y x = 1 := A.property x

theorem StochasticColMatrix.totalMass_col {X Y : Type u} (A : StochasticColMatrix X Y) (x : X) :
    totalMass (A.val.col x) = 1 := by rw [totalMass_eq_finsum]; exact A.property x

/-- When `Y` is finite (`[Fintype Y]`), every column of a `StochasticColMatrix X Y` has finite sum
`∑ y : Y, k(y | x) = 1`. -/
theorem StochasticColMatrix.sum_col_fintype {X Y : Type u} [Fintype Y]
    (A : StochasticColMatrix X Y) (x : X) :
    ∑ y : Y, A.val.entry y x = 1 := by rw [← finsum_eq_sum_of_fintype]; exact A.property x

/-- Identity column-stochastic matrix on `X`. -/
noncomputable def StochasticColMatrix.id (X : Type u) : StochasticColMatrix X X :=
  ⟨idColMatrix X, fun x ↦ by
    change ∑ᶠ y : X, (idColMatrix X).col x y = 1
    rw [← totalMass_eq_finsum, idColMatrix_col, totalMass_single]⟩

@[simp, grind =]
theorem StochasticColMatrix.val_id (X : Type u) :
    (StochasticColMatrix.id X).val = idColMatrix X := rfl

/-- Composition (matrix product) of column-stochastic matrices. -/
noncomputable def StochasticColMatrix.comp {X Y Z : Type u}
    (A : StochasticColMatrix X Y) (B : StochasticColMatrix Y Z) : StochasticColMatrix X Z :=
  ⟨compColMatrix A.val B.val, fun x ↦ by
    change ∑ᶠ z : Z, (compColMatrix A.val B.val).col x z = 1
    rw [← totalMass_eq_finsum, compColMatrix_col, totalMass_finsuppSum]
    simp_rw [totalMass_smul, B.totalMass_col, mul_one]
    exact A.totalMass_col x⟩

@[simp, grind =]
theorem StochasticColMatrix.val_comp {X Y Z : Type u}
    (A : StochasticColMatrix X Y) (B : StochasticColMatrix Y Z) :
    (StochasticColMatrix.comp A B).val = compColMatrix A.val B.val := rfl

/-- Kronecker product of column-stochastic matrices. -/
noncomputable def StochasticColMatrix.kronecker {X₁ Y₁ X₂ Y₂ : Type u}
    (A : StochasticColMatrix X₁ Y₁) (B : StochasticColMatrix X₂ Y₂) :
    StochasticColMatrix (X₁ × X₂) (Y₁ × Y₂) :=
  ⟨kroneckerColMatrix A.val B.val, fun p ↦ by
    change ∑ᶠ q : Y₁ × Y₂, (kroneckerColMatrix A.val B.val).col p q = 1
    rw [← totalMass_eq_finsum, kroneckerColMatrix_col, totalMass_measureProd,
      A.totalMass_col, B.totalMass_col, mul_one]⟩

@[simp, grind =]
theorem StochasticColMatrix.val_kronecker {X₁ Y₁ X₂ Y₂ : Type u}
    (A : StochasticColMatrix X₁ Y₁) (B : StochasticColMatrix X₂ Y₂) :
    (StochasticColMatrix.kronecker A B).val = kroneckerColMatrix A.val B.val := rfl

/-- Explicit equivalence between morphisms `X ⟶ Y` in `Kleisli distMonad` and column-stochastic
matrices `StochasticColMatrix X Y`. -/
noncomputable def kleisliDistMatrixEquiv (X Y : Type u) :
    (Kleisli.mk distMonad X ⟶ Kleisli.mk distMonad Y) ≃ StochasticColMatrix X Y where
  toFun f :=
    ⟨kleisliMeasureMatrixEquiv X Y ⟨f.of ≫ distToMeasure.app Y⟩, fun x ↦ by
      change ∑ᶠ y : Y, (dsimp% f.of x).val y = 1
      rw [← totalMass_eq_finsum]; exact (dsimp% f.of x).totalMass_val⟩
  invFun A := ⟨↾fun (x : X) ↦ (⟨A.val.col x, A.totalMass_col x⟩ : DistCarrier Y)⟩
  left_inv _ := by
    apply Kleisli.hom_ext; apply ConcreteCategory.hom_ext; intro x; dsimp at x ⊢
    exact DistCarrier.ext (Finsupp.ext fun _ ↦ rfl)
  right_inv _ := StochasticColMatrix.ext (ColFinsuppMatrix.ext fun _ _ ↦ rfl)

@[simp, grind =]
theorem kleisliDistMatrixEquiv_apply_entry {X Y : Type u}
    (f : Kleisli.mk distMonad X ⟶ Kleisli.mk distMonad Y) (y : Y) (x : X) :
    (kleisliDistMatrixEquiv X Y f).val.entry y x = (dsimp% f.of x).val y := rfl

@[simp, grind =]
theorem kleisliDistMatrixEquiv_symm_apply_val {X Y : Type u}
    (A : StochasticColMatrix X Y) (x : X) :
    (dsimp% ((kleisliDistMatrixEquiv X Y).symm A).of x).val = A.val.col x := rfl

@[grind =]
theorem kleisliDistMatrixEquiv_id_val (X : Type u) :
    (kleisliDistMatrixEquiv X X (𝟙 (Kleisli.mk distMonad X))).val = idColMatrix X :=
  ColFinsuppMatrix.ext fun _ _ ↦ rfl

@[simp, grind =]
theorem kleisliDistMatrixEquiv_id (X : Type u) :
    kleisliDistMatrixEquiv X X (𝟙 (Kleisli.mk distMonad X)) = StochasticColMatrix.id X :=
  StochasticColMatrix.ext (kleisliDistMatrixEquiv_id_val X)

@[grind =]
theorem kleisliDistMatrixEquiv_comp_val {X Y Z : Type u}
    (f : Kleisli.mk distMonad X ⟶ Kleisli.mk distMonad Y)
    (g : Kleisli.mk distMonad Y ⟶ Kleisli.mk distMonad Z) :
    (kleisliDistMatrixEquiv X Z (f ≫ g)).val =
      compColMatrix (kleisliDistMatrixEquiv X Y f).val (kleisliDistMatrixEquiv Y Z g).val := by
  refine ColFinsuppMatrix.ext fun z x ↦ ?_
  have hcol : (kleisliDistMatrixEquiv X Y f).val.col x = (dsimp% f.of x).val :=
    Finsupp.ext fun _ ↦ rfl
  rw [compColMatrix_entry, hcol]
  let fx : DistCarrier Y := dsimp% f.of x
  let gof : Y → DistCarrier Z := dsimp% ⇑g.of
  change ((Finsupp.mapDomain gof fx.val).sum fun (m : DistCarrier Z) r ↦ r • m.val) z =
    fx.val.sum fun y r ↦ r * (gof y).val z
  rw [Finsupp.sum_mapDomain_index
    (fun (m : DistCarrier Z) ↦ zero_smul ℝ≥0 m.val)
    (fun (m : DistCarrier Z) r₁ r₂ ↦ add_smul r₁ r₂ m.val),
    Finsupp.sum_apply]; rfl

@[simp, grind =]
theorem kleisliDistMatrixEquiv_comp {X Y Z : Type u}
    (f : Kleisli.mk distMonad X ⟶ Kleisli.mk distMonad Y)
    (g : Kleisli.mk distMonad Y ⟶ Kleisli.mk distMonad Z) :
    kleisliDistMatrixEquiv X Z (f ≫ g) =
      StochasticColMatrix.comp (kleisliDistMatrixEquiv X Y f) (kleisliDistMatrixEquiv Y Z g) :=
  StochasticColMatrix.ext (kleisliDistMatrixEquiv_comp_val f g)

theorem kleisliDistMatrixEquiv_prod_val {X₁ Y₁ X₂ Y₂ : Type u}
    (f₁ : Kleisli.mk distMonad X₁ ⟶ Kleisli.mk distMonad Y₁)
    (f₂ : Kleisli.mk distMonad X₂ ⟶ Kleisli.mk distMonad Y₂) :
    (kleisliDistMatrixEquiv (X₁ × X₂) (Y₁ × Y₂)
        ⟨↾fun (p : X₁ × X₂) ↦
          DistCarrier.prod (dsimp% f₁.of p.1) (dsimp% f₂.of p.2)⟩).val =
      kroneckerColMatrix
        (kleisliDistMatrixEquiv X₁ Y₁ f₁).val
        (kleisliDistMatrixEquiv X₂ Y₂ f₂).val :=
  ColFinsuppMatrix.ext fun ⟨_, _⟩ ⟨_, _⟩ ↦ by simp

theorem kleisliDistMatrixEquiv_prod {X₁ Y₁ X₂ Y₂ : Type u}
    (f₁ : Kleisli.mk distMonad X₁ ⟶ Kleisli.mk distMonad Y₁)
    (f₂ : Kleisli.mk distMonad X₂ ⟶ Kleisli.mk distMonad Y₂) :
    kleisliDistMatrixEquiv (X₁ × X₂) (Y₁ × Y₂)
        ⟨↾fun (p : X₁ × X₂) ↦
          DistCarrier.prod (dsimp% f₁.of p.1) (dsimp% f₂.of p.2)⟩ =
      StochasticColMatrix.kronecker
        (kleisliDistMatrixEquiv X₁ Y₁ f₁)
        (kleisliDistMatrixEquiv X₂ Y₂ f₂) :=
  StochasticColMatrix.ext (kleisliDistMatrixEquiv_prod_val f₁ f₂)

/-! ### Equivalence with Standard `Matrix Y X ℝ≥0` for Finite Codomain -/

/-- When `Y` is finite (in particular when both `X` and `Y` are finite), column-finitely-supported
matrices `ColFinsuppMatrix X Y` are canonically equivalent to standard Mathlib matrices
`Matrix Y X ℝ≥0`. -/
def colFinsuppMatrixEquivMatrix {X Y : Type u} [Fintype Y] :
    ColFinsuppMatrix X Y ≃ Matrix Y X ℝ≥0 where
  toFun A := Matrix.of A.entry
  invFun M :=
    { entry := fun y x ↦ M y x
      finite_col_support := fun _ ↦ Set.toFinite _ }
  left_inv _ := ColFinsuppMatrix.ext fun _ _ ↦ rfl
  right_inv _ := Matrix.ext fun _ _ ↦ rfl

@[simp, grind =]
theorem colFinsuppMatrixEquivMatrix_apply {X Y : Type u} [Fintype Y]
    (A : ColFinsuppMatrix X Y) (y : Y) (x : X) :
    colFinsuppMatrixEquivMatrix A y x = A.entry y x := rfl

@[simp, grind =]
theorem colFinsuppMatrixEquivMatrix_symm_entry {X Y : Type u} [Fintype Y]
    (M : Matrix Y X ℝ≥0) (y : Y) (x : X) :
    (colFinsuppMatrixEquivMatrix.symm M).entry y x = M y x := rfl

@[simp, grind =]
theorem colFinsuppMatrixEquivMatrix_id (X : Type u) [Fintype X] [DecidableEq X] :
    colFinsuppMatrixEquivMatrix (idColMatrix X) = (1 : Matrix X X ℝ≥0) := by
  ext y x
  simp [Matrix.one_apply, eq_comm]

@[simp, grind =]
theorem colFinsuppMatrixEquivMatrix_comp {X Y Z : Type u} [Fintype Y] [Fintype Z]
    (A : ColFinsuppMatrix X Y) (B : ColFinsuppMatrix Y Z) :
    colFinsuppMatrixEquivMatrix (compColMatrix A B) =
      colFinsuppMatrixEquivMatrix B * colFinsuppMatrixEquivMatrix A := by
  ext z x
  simp [Matrix.mul_apply, compColMatrix_entry_fintype]

/-- When `Y` is finite (in particular when both `X` and `Y` are finite), `StochasticColMatrix X Y`
is canonically equivalent to the subtype `{ M : Matrix Y X ℝ≥0 // ∀ x : X, ∑ y : Y, M y x = 1 }` of
column-stochastic `Y × X` matrices. -/
def stochasticColMatrixEquivMatrix {X Y : Type u} [Fintype Y] :
    StochasticColMatrix X Y ≃ { M : Matrix Y X ℝ≥0 // ∀ x : X, ∑ y : Y, M y x = 1 } where
  toFun A := ⟨colFinsuppMatrixEquivMatrix A.val, A.sum_col_fintype⟩
  invFun M :=
    ⟨colFinsuppMatrixEquivMatrix.symm M.val, fun x ↦ by
      rw [finsum_eq_sum_of_fintype]; exact M.property x⟩
  left_inv _ := StochasticColMatrix.ext (ColFinsuppMatrix.ext fun _ _ ↦ rfl)
  right_inv _ := Subtype.ext (Matrix.ext fun _ _ ↦ rfl)

@[simp, grind =]
theorem stochasticColMatrixEquivMatrix_apply_val {X Y : Type u} [Fintype Y]
    (A : StochasticColMatrix X Y) :
    (stochasticColMatrixEquivMatrix A).val = colFinsuppMatrixEquivMatrix A.val := rfl

@[simp, grind =]
theorem stochasticColMatrixEquivMatrix_symm_val {X Y : Type u} [Fintype Y]
    (M : { M : Matrix Y X ℝ≥0 // ∀ x : X, ∑ y : Y, M y x = 1 }) :
    (stochasticColMatrixEquivMatrix.symm M).val = colFinsuppMatrixEquivMatrix.symm M.val := rfl

end Papers.arxiv_2303_14049
