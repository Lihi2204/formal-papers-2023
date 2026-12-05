module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dexter Kozen, Alexandra Silva, "Multisets
   and Distributions", arXiv:2301.10812, https://arxiv.org/abs/2301.10812. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.SMul

/-!
# Monads, Submonads, Distributive Laws, and Epimorphism Preservation

This module formalizes Section 2 (`sec:prelims`), the definition of distributive laws of monads
(Section 3.1, Figure 1), and the Appendix A.2 lemma on preservation of epimorphisms from
Dexter Kozen and Alexandra Silva, *"Multisets and Distributions"* (`arXiv:2301.10812`).

## Main definitions

* `DistributiveLaw T S`: Beck distributive law `T S ⟶ S T` of a monad `T` over a monad `S`.
* `finsuppMonad R`: the free `R`-semimodule monad `X ↦ (X →₀ R)` on `Type u` for a commutative
  semiring `R`.
* `nnrealFinsuppMonad`: the nonnegative finitely supported functions monad `F` (`X ↦ (X →₀ ℝ≥0)`).
* `multisetMonad`: the finite multiset monad `M` (`X ↦ (X →₀ ℕ)`), with submonad embedding
  `multisetToNNRealFinsupp : M ⟶ F` and equivalences to `{ m : X →₀ ℝ≥0 // ∀ a, ∃ n : ℕ, m a = n }`
  and `Multiset X`.
* `FinDist X` and `finDistMonad`: the finite distribution monad `D` (`∑ a, d a = 1`), with
  submonad embedding `finDistToNNRealFinsupp : D ⟶ F`.
* `listMonad`: the list monad `L` (`X ↦ List X`).

## Main results

* `preservesEpimorphisms_of_type`: every functor out of `Type u` preserves epimorphisms
  (Appendix A.2 Lemma).
* `listMonad_preservesEpimorphisms`, `nnrealFinsuppMonad_preservesEpimorphisms`,
  `multisetMonad_preservesEpimorphisms`: `L`, `F`, and `M` preserve epimorphisms.
-/

public section

namespace Papers.arxiv_2301_10812

open CategoryTheory
open scoped NNReal

universe u v

/-! ### Distributive laws of monads (Beck, 1969; Figure 1) -/

/-- A Beck distributive law of a monad `T` over a monad `S` on a category `C`.
In diagrammatic functor composition (`⋙`), `T S` is `S.toFunctor ⋙ T.toFunctor` and
`S T` is `T.toFunctor ⋙ S.toFunctor`. The four axioms match Figure 1 of Kozen and Silva. -/
@[ext]
structure DistributiveLaw {C : Type u} [Category.{v} C] (T S : CategoryTheory.Monad C) where
  /-- The underlying natural transformation `λ : T S ⟶ S T`. -/
  hom : S.toFunctor ⋙ T.toFunctor ⟶ T.toFunctor ⋙ S.toFunctor
  /-- Compatibility with `μ^T`: `S μ^T ∘ λ T ∘ T λ = λ ∘ μ^T S`. -/
  mul_left (X : C) :
    T.map (hom.app X) ≫ hom.app (T.obj X) ≫ S.map (T.μ.app X) =
      T.μ.app (S.obj X) ≫ hom.app X
  /-- Compatibility with `η^S`: `λ ∘ T η^S = η^S T`. -/
  unit_right (X : C) :
    T.map (S.η.app X) ≫ hom.app X = S.η.app (T.obj X)
  /-- Compatibility with `μ^S`: `μ^S T ∘ S λ ∘ λ S = λ ∘ T μ^S`. -/
  mul_right (X : C) :
    hom.app (S.obj X) ≫ S.map (hom.app X) ≫ S.μ.app (T.obj X) =
      T.map (S.μ.app X) ≫ hom.app X
  /-- Compatibility with `η^T`: `λ ∘ η^T S = S η^T`. -/
  unit_left (X : C) :
    T.η.app (S.obj X) ≫ hom.app X = S.map (T.η.app X)

/-! ### Free semimodule monad `X ↦ (X →₀ R)` -/

section FinsuppMonad

variable (R : Type) [CommSemiring R]

/-- The multiplication map `μ_X : ((X →₀ R) →₀ R) → (X →₀ R)` defined by
`μ_X(f)(a) = ∑ g, f(g) * g(a)`. -/
@[expose]
noncomputable def finsuppMul {X : Type u} (f : (X →₀ R) →₀ R) : X →₀ R :=
  f.sum fun g r ↦ r • g

@[simp]
theorem finsuppMul_zero {X : Type u} : finsuppMul R (0 : (X →₀ R) →₀ R) = 0 := by
  simp [finsuppMul]

@[simp]
theorem finsuppMul_single {X : Type u} (g : X →₀ R) (r : R) :
    finsuppMul R (Finsupp.single g r) = r • g := by
  simp [finsuppMul]

@[simp]
theorem finsuppMul_add {X : Type u} (f₁ f₂ : (X →₀ R) →₀ R) :
    finsuppMul R (f₁ + f₂) = finsuppMul R f₁ + finsuppMul R f₂ := by
  simp only [finsuppMul]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)

@[simp]
theorem finsuppMul_smul {X : Type u} (c : R) (f : (X →₀ R) →₀ R) :
    finsuppMul R (c • f) = c • finsuppMul R f := by
  simp only [finsuppMul]
  rw [Finsupp.sum_smul_index (h := fun g r ↦ r • g) (fun _ ↦ zero_smul R _)]
  simp only [Finsupp.sum, Finset.smul_sum, mul_smul]

/-- Pointwise evaluation of `finsuppMul R f` at `a : X`. -/
theorem finsuppMul_apply {X : Type u} (f : (X →₀ R) →₀ R) (a : X) :
    finsuppMul R f a = f.sum fun g r ↦ r * g a := by
  simp only [finsuppMul, Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul]

/-- Naturality of `finsuppMul` with respect to `Finsupp.mapDomain`. -/
theorem mapDomain_finsuppMul {X Y : Type u} (h : X → Y) (f : (X →₀ R) →₀ R) :
    (finsuppMul R f).mapDomain h = finsuppMul R (f.mapDomain (Finsupp.mapDomain h)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [finsuppMul_add, Finsupp.mapDomain_add, ih₁, ih₂, Finsupp.mapDomain_add, finsuppMul_add]
  | single g r =>
    simp [Finsupp.mapDomain_single, Finsupp.mapDomain_smul]

/-- Associativity of `finsuppMul`. -/
theorem finsuppMul_assoc {X : Type u} (F : ((X →₀ R) →₀ R) →₀ R) :
    finsuppMul R (F.mapDomain (finsuppMul R)) = finsuppMul R (finsuppMul R F) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F₁ F₂ ih₁ ih₂ =>
    rw [Finsupp.mapDomain_add, finsuppMul_add, ih₁, ih₂, finsuppMul_add, finsuppMul_add]
  | single f r =>
    simp [Finsupp.mapDomain_single]

/-- Right unit law for `finsuppMul` and `Finsupp.single · 1`. -/
theorem finsuppMul_mapDomain_single {X : Type u} (f : X →₀ R) :
    finsuppMul R (f.mapDomain (fun a ↦ Finsupp.single a (1 : R))) = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [Finsupp.mapDomain_add, finsuppMul_add, ih₁, ih₂]
  | single a r =>
    simp [Finsupp.mapDomain_single]

/-- The free `R`-semimodule monad `X ↦ (X →₀ R)` on `Type u`. -/
@[expose]
noncomputable def finsuppMonad : CategoryTheory.Monad (Type u) where
  obj X := X →₀ R
  map h := TypeCat.ofHom (Finsupp.mapDomain h)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro f
    exact Finsupp.mapDomain_id (v := f)
  map_comp h k := by
    apply ConcreteCategory.hom_ext
    intro f
    exact Finsupp.mapDomain_comp (v := f) (f := h) (g := k)
  η :=
    { app X := TypeCat.ofHom fun a ↦ Finsupp.single a (1 : R)
      naturality X Y h := by
        apply ConcreteCategory.hom_ext
        intro a
        exact (Finsupp.mapDomain_single (f := h) (a := a) (b := (1 : R))).symm }
  μ :=
    { app X := TypeCat.ofHom (finsuppMul R)
      naturality X Y h := by
        apply ConcreteCategory.hom_ext
        intro f
        exact (mapDomain_finsuppMul R h f).symm }
  assoc X := by
    apply ConcreteCategory.hom_ext
    intro F
    exact finsuppMul_assoc R F
  left_unit X := by
    apply ConcreteCategory.hom_ext
    intro f
    change finsuppMul R (Finsupp.single f (1 : R)) = f
    simp
  right_unit X := by
    apply ConcreteCategory.hom_ext
    intro f
    change finsuppMul R (f.mapDomain fun a ↦ Finsupp.single a (1 : R)) = f
    exact finsuppMul_mapDomain_single R f

@[simp]
theorem finsuppMonad_obj (X : Type u) : (finsuppMonad.{u} R).obj X = (X →₀ R) := rfl

theorem finsuppMonad_map_apply {X Y : Type u} (h : X ⟶ Y) (f : X →₀ R) :
    (finsuppMonad.{u} R).map h f = f.mapDomain h := rfl

theorem finsuppMonad_η_apply {X : Type u} (a : X) :
    (finsuppMonad.{u} R).η.app X a = Finsupp.single a (1 : R) := rfl

theorem finsuppMonad_μ_apply {X : Type u} (f : (X →₀ R) →₀ R) :
    (finsuppMonad.{u} R).μ.app X f = finsuppMul R f := rfl

end FinsuppMonad

/-! ### The monads `F`, `M`, `D`, and `L` (Sections 2 and 3.1) -/

/-- The nonnegative finitely supported functions monad `F : Type u ⥤ Type u`,
sending `X` to `X →₀ ℝ≥0` (Section 2). -/
noncomputable abbrev nnrealFinsuppMonad : CategoryTheory.Monad (Type u) :=
  finsuppMonad.{u} ℝ≥0

/-- The total weight `|f| = ∑ a ∈ X, f(a)` of `f ∈ FX` (Section 2). -/
@[expose]
def totalWeight {X : Type u} (f : X →₀ ℝ≥0) : ℝ≥0 :=
  f.sum fun _ r ↦ r

@[simp]
theorem totalWeight_zero {X : Type u} : totalWeight (0 : X →₀ ℝ≥0) = 0 := by
  simp [totalWeight]

@[simp]
theorem totalWeight_single {X : Type u} (a : X) (r : ℝ≥0) :
    totalWeight (Finsupp.single a r) = r := by
  simp [totalWeight]

@[simp]
theorem totalWeight_add {X : Type u} (f g : X →₀ ℝ≥0) :
    totalWeight (f + g) = totalWeight f + totalWeight g :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp]
theorem totalWeight_smul {X : Type u} (c : ℝ≥0) (f : X →₀ ℝ≥0) :
    totalWeight (c • f) = c * totalWeight f := by
  simp only [totalWeight]
  rw [Finsupp.sum_smul_index (h := fun _ r ↦ r) (fun _ ↦ rfl), ← Finsupp.mul_sum]

@[simp]
theorem totalWeight_mapDomain {X Y : Type u} (h : X → Y) (f : X →₀ ℝ≥0) :
    totalWeight (f.mapDomain h) = totalWeight f := by
  simp only [totalWeight]
  exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Total weight of a flattened family `μ_X(f)`. -/
theorem totalWeight_finsuppMul {X : Type u} (f : (X →₀ ℝ≥0) →₀ ℝ≥0) :
    totalWeight (finsuppMul ℝ≥0 f) = f.sum fun g r ↦ r * totalWeight g := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [finsuppMul_add, totalWeight_add, ih₁, ih₂,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  | single g r => simp

/-- The finite multiset monad `M : Type u ⥤ Type u`, sending `X` to `X →₀ ℕ` (Section 2). -/
noncomputable abbrev multisetMonad : CategoryTheory.Monad (Type u) :=
  finsuppMonad.{u} ℕ

private lemma mapRange_natCast_finsuppMul {X : Type u} (mm : (X →₀ ℕ) →₀ ℕ) :
    (finsuppMul ℕ mm).mapRange Nat.cast Nat.cast_zero =
      finsuppMul ℝ≥0 ((mm.mapDomain (Finsupp.mapRange Nat.cast Nat.cast_zero)).mapRange
        Nat.cast Nat.cast_zero) := by
  induction mm using Finsupp.induction_linear with
  | zero => simp
  | add m₁ m₂ ih₁ ih₂ =>
    rw [finsuppMul_add, Finsupp.mapRange_add (fun _ _ ↦ Nat.cast_add _ _), ih₁, ih₂,
      Finsupp.mapDomain_add, Finsupp.mapRange_add (fun _ _ ↦ Nat.cast_add _ _), finsuppMul_add]
  | single m k =>
    rw [finsuppMul_single, Finsupp.mapDomain_single, Finsupp.mapRange_single, finsuppMul_single]
    apply Finsupp.ext
    intro a
    simp [Finsupp.mapRange_apply]

/-- The canonical submonad embedding `M ⟶ F` induced by `ℕ ↪ ℝ≥0` (Section 2). -/
noncomputable def multisetToNNRealFinsupp :
    MonadHom multisetMonad.{u} nnrealFinsuppMonad.{u} where
  app X := TypeCat.ofHom (Finsupp.mapRange Nat.cast Nat.cast_zero)
  naturality X Y h := by
    apply ConcreteCategory.hom_ext
    intro m
    have hhom := Finsupp.mapDomain.addMonoidHom_comp_mapRange (f := h)
      (g := (Nat.castRingHom ℝ≥0).toAddMonoidHom)
    exact (DFunLike.congr_fun hhom m).symm
  app_η X := by
    apply ConcreteCategory.hom_ext
    intro a
    change (Finsupp.single a (1 : ℕ)).mapRange Nat.cast Nat.cast_zero = Finsupp.single a (1 : ℝ≥0)
    simp
  app_μ X := by
    apply ConcreteCategory.hom_ext
    intro mm
    exact mapRange_natCast_finsuppMul mm

/-- The components of `multisetToNNRealFinsupp : M ⟶ F` are injective. -/
theorem multisetToNNRealFinsupp_injective (X : Type u) :
    Function.Injective (multisetToNNRealFinsupp.app X) := by
  intro m₁ m₂ h
  change (m₁ : X →₀ ℕ) = (m₂ : X →₀ ℕ)
  let f₁ : X →₀ ℕ := m₁
  let f₂ : X →₀ ℕ := m₂
  change f₁ = f₂
  apply Finsupp.ext
  intro a
  have h' : f₁.mapRange Nat.cast Nat.cast_zero = f₂.mapRange Nat.cast Nat.cast_zero := h
  have ha : (f₁ a : ℝ≥0) = (f₂ a : ℝ≥0) := DFunLike.congr_fun h' a
  exact Nat.cast_injective ha

/-- Exact equivalence identifying `X →₀ ℕ` with the submonad carrier
`{ m : X →₀ ℝ≥0 // ∀ a, ∃ n : ℕ, m a = (n : ℝ≥0) }` from Section 2. -/
noncomputable def multisetSubmonadEquiv (X : Type u) :
    (X →₀ ℕ) ≃ { m : X →₀ ℝ≥0 // ∀ a, ∃ n : ℕ, m a = (n : ℝ≥0) } where
  toFun m := ⟨m.mapRange Nat.cast Nat.cast_zero, fun a ↦ ⟨m a, rfl⟩⟩
  invFun m :=
    { support := m.1.support
      toFun a := (m.2 a).choose
      mem_support_toFun a := by
        have hspec : m.1 a = ((m.2 a).choose : ℝ≥0) := (m.2 a).choose_spec
        rw [Finsupp.mem_support_iff]
        constructor
        · intro hne h0
          exact hne (by rw [hspec, h0, Nat.cast_zero])
        · intro hne h0
          exact hne (Nat.cast_eq_zero.mp (hspec.symm.trans h0)) }
  left_inv m := by
    ext a
    exact Nat.cast_injective (Exists.choose_spec
      (⟨m a, rfl⟩ : ∃ n : ℕ, ((m.mapRange Nat.cast Nat.cast_zero) a : ℝ≥0) = (n : ℝ≥0))).symm
  right_inv m := by
    apply Subtype.ext
    apply Finsupp.ext
    intro a
    exact (m.2 a).choose_spec.symm

/-- Canonical equivalence between Mathlib's `Multiset X` and the carrier `M X = (X →₀ ℕ)`. -/
noncomputable def multisetEquivMathlib (X : Type u) : Multiset X ≃+ (X →₀ ℕ) := by
  classical
  exact Multiset.toFinsupp

/-- A finite probability distribution on `X`: a finitely supported function `d : X →₀ ℝ≥0`
whose values sum to `1` (Section 2). -/
@[ext]
structure FinDist (X : Type u) where
  /-- The underlying nonnegative finitely supported function in `F X`. -/
  toFinsupp : X →₀ ℝ≥0
  /-- The total probability mass equals `1`. -/
  sum_eq_one : totalWeight toFinsupp = 1

namespace FinDist

instance instFunLike {X : Type u} : FunLike (FinDist X) X ℝ≥0 where
  coe d := d.toFinsupp
  coe_injective d₁ d₂ h := by
    apply FinDist.ext
    apply Finsupp.ext
    intro a
    exact congrFun h a

@[simp]
theorem coe_toFinsupp {X : Type u} (d : FinDist X) (a : X) :
    d.toFinsupp a = d a := rfl

/-- `FinDist.toFinsupp` is injective. -/
theorem toFinsupp_injective {X : Type u} : Function.Injective (@FinDist.toFinsupp X) :=
  fun _ _ h ↦ FinDist.ext h

/-- Pushforward of a finite distribution along `h : X → Y`. -/
@[expose]
noncomputable def map {X Y : Type u} (h : X → Y) (d : FinDist X) : FinDist Y where
  toFinsupp := d.toFinsupp.mapDomain h
  sum_eq_one := by rw [totalWeight_mapDomain, d.sum_eq_one]

/-- Dirac (point-mass) distribution `δ_a` on `a : X`. -/
@[expose]
noncomputable def dirac {X : Type u} (a : X) : FinDist X where
  toFinsupp := Finsupp.single a 1
  sum_eq_one := totalWeight_single a 1

/-- Monad multiplication (flattening) of a distribution over distributions. -/
@[expose]
noncomputable def join {X : Type u} (dd : FinDist (FinDist X)) : FinDist X where
  toFinsupp := finsuppMul ℝ≥0 (dd.toFinsupp.mapDomain FinDist.toFinsupp)
  sum_eq_one := by
    rw [totalWeight_finsuppMul,
      Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    have h1 : (dd.toFinsupp.sum fun d r ↦ r * totalWeight d.toFinsupp) =
        dd.toFinsupp.sum fun _ r ↦ r := by
      refine Finsupp.sum_congr fun d _ ↦ ?_
      rw [d.sum_eq_one, mul_one]
    rw [h1]
    exact dd.sum_eq_one

@[simp]
theorem map_toFinsupp {X Y : Type u} (h : X → Y) (d : FinDist X) :
    (d.map h).toFinsupp = d.toFinsupp.mapDomain h := rfl

@[simp]
theorem dirac_toFinsupp {X : Type u} (a : X) :
    (dirac a).toFinsupp = Finsupp.single a 1 := rfl

@[simp]
theorem join_toFinsupp {X : Type u} (dd : FinDist (FinDist X)) :
    (join dd).toFinsupp = finsuppMul ℝ≥0 (dd.toFinsupp.mapDomain FinDist.toFinsupp) := rfl

/-- Exact equivalence with the set-builder definition `{ d : X →₀ ℝ≥0 // ∑ a, d a = 1 }`. -/
def equivSubtype (X : Type u) : FinDist X ≃ { d : X →₀ ℝ≥0 // totalWeight d = 1 } where
  toFun d := ⟨d.toFinsupp, d.sum_eq_one⟩
  invFun d := ⟨d.1, d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end FinDist

/-- The finite distribution monad `D : Type u ⥤ Type u` (Section 2). -/
@[expose]
noncomputable def finDistMonad : CategoryTheory.Monad (Type u) where
  obj X := FinDist X
  map h := TypeCat.ofHom (FinDist.map h)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro d
    apply FinDist.ext
    exact Finsupp.mapDomain_id (v := d.toFinsupp)
  map_comp h k := by
    apply ConcreteCategory.hom_ext
    intro d
    apply FinDist.ext
    exact Finsupp.mapDomain_comp (v := d.toFinsupp) (f := h) (g := k)
  η :=
    { app X := TypeCat.ofHom FinDist.dirac
      naturality X Y h := by
        apply ConcreteCategory.hom_ext
        intro a
        apply FinDist.ext
        exact (Finsupp.mapDomain_single (f := h) (a := a) (b := (1 : ℝ≥0))).symm }
  μ :=
    { app X := TypeCat.ofHom FinDist.join
      naturality X Y h := by
        apply ConcreteCategory.hom_ext
        intro dd
        apply FinDist.ext
        change finsuppMul ℝ≥0
            ((dd.toFinsupp.mapDomain (FinDist.map h)).mapDomain FinDist.toFinsupp) =
          (finsuppMul ℝ≥0 (dd.toFinsupp.mapDomain FinDist.toFinsupp)).mapDomain h
        rw [mapDomain_finsuppMul, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
        rfl }
  assoc X := by
    apply ConcreteCategory.hom_ext
    intro ddd
    apply FinDist.ext
    change finsuppMul ℝ≥0 ((ddd.toFinsupp.mapDomain FinDist.join).mapDomain FinDist.toFinsupp) =
      finsuppMul ℝ≥0 ((finsuppMul ℝ≥0
        (ddd.toFinsupp.mapDomain FinDist.toFinsupp)).mapDomain FinDist.toFinsupp)
    rw [← Finsupp.mapDomain_comp, mapDomain_finsuppMul]
    have hcomp : (@FinDist.toFinsupp X ∘ @FinDist.join X) =
        (finsuppMul ℝ≥0 ∘ Finsupp.mapDomain (@FinDist.toFinsupp X) ∘
          @FinDist.toFinsupp (FinDist X)) := rfl
    rw [hcomp, Finsupp.mapDomain_comp, Finsupp.mapDomain_comp]
    exact finsuppMul_assoc ℝ≥0 _
  left_unit X := by
    apply ConcreteCategory.hom_ext
    intro d
    apply FinDist.ext
    change finsuppMul ℝ≥0 ((Finsupp.single d (1 : ℝ≥0)).mapDomain FinDist.toFinsupp) = d.toFinsupp
    simp [Finsupp.mapDomain_single]
  right_unit X := by
    apply ConcreteCategory.hom_ext
    intro d
    apply FinDist.ext
    change finsuppMul ℝ≥0 ((d.toFinsupp.mapDomain FinDist.dirac).mapDomain FinDist.toFinsupp) =
      d.toFinsupp
    rw [← Finsupp.mapDomain_comp]
    exact finsuppMul_mapDomain_single ℝ≥0 d.toFinsupp

@[simp]
theorem finDistMonad_obj (X : Type u) : finDistMonad.{u}.obj X = FinDist X := rfl

theorem finDistMonad_map_apply {X Y : Type u} (h : X ⟶ Y) (d : FinDist X) :
    finDistMonad.{u}.map h d = d.map h := rfl

theorem finDistMonad_η_apply {X : Type u} (a : X) :
    finDistMonad.{u}.η.app X a = FinDist.dirac a := rfl

theorem finDistMonad_μ_apply {X : Type u} (dd : FinDist (FinDist X)) :
    finDistMonad.{u}.μ.app X dd = dd.join := rfl

/-- The canonical submonad inclusion `D ⟶ F` sending `d` to `d.toFinsupp` (Section 2). -/
noncomputable def finDistToNNRealFinsupp :
    MonadHom finDistMonad.{u} nnrealFinsuppMonad.{u} where
  app _ := TypeCat.ofHom FinDist.toFinsupp
  naturality _ _ _ := rfl
  app_η _ := rfl
  app_μ _ := rfl

theorem finDistToNNRealFinsupp_app_apply {X : Type u} (d : FinDist X) :
    finDistToNNRealFinsupp.{u}.app X d = d.toFinsupp := by
  unfold finDistToNNRealFinsupp
  rfl

/-- The list monad `(L, μ^L, η^L)` on `Type u` (Section 3.1). -/
@[expose]
def listMonad : CategoryTheory.Monad (Type u) where
  obj X := List X
  map h := TypeCat.ofHom (List.map h)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro l
    exact List.map_id l
  map_comp h k := by
    apply ConcreteCategory.hom_ext
    intro l
    exact (List.map_map (f := h) (g := k) (l := l)).symm
  η :=
    { app X := TypeCat.ofHom fun a ↦ [a]
      naturality _ _ _ := rfl }
  μ :=
    { app X := TypeCat.ofHom List.flatten
      naturality X Y h := by
        apply ConcreteCategory.hom_ext
        intro l
        exact List.map_flatten.symm }
  assoc X := by
    apply ConcreteCategory.hom_ext
    intro l
    change (l.map List.flatten).flatten = l.flatten.flatten
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  left_unit X := by
    apply ConcreteCategory.hom_ext
    intro l
    simp
  right_unit X := by
    apply ConcreteCategory.hom_ext
    intro l
    change (l.map fun a ↦ [a]).flatten = l
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]

@[simp]
theorem listMonad_obj (X : Type u) : listMonad.{u}.obj X = List X := rfl

theorem listMonad_map_apply {X Y : Type u} (h : X ⟶ Y) (l : List X) :
    listMonad.{u}.map h l = l.map h := rfl

theorem listMonad_η_apply {X : Type u} (a : X) :
    listMonad.{u}.η.app X a = [a] := rfl

theorem listMonad_μ_apply {X : Type u} (ll : List (List X)) :
    listMonad.{u}.μ.app X ll = ll.flatten := rfl

/-! ### Preservation of epimorphisms (Appendix A.2 Lemma) -/

/-- Every functor `G : Type u ⥤ C` preserves epimorphisms: by the axiom of choice, every
epimorphism (surjection) in `Type u` is a split epimorphism, and every functor preserves split
epimorphisms (Appendix A.2 Lemma, `main.tex:1041-1054`). -/
theorem preservesEpimorphisms_of_type {C : Type*} [Category* C] (G : Type u ⥤ C) :
    G.PreservesEpimorphisms where
  preserves {X Y} f hf := by
    have hsurj : Function.Surjective f := (CategoryTheory.epi_iff_surjective f).mp hf
    have hsplit : IsSplitEpi f := (CategoryTheory.isSplitEpi_iff_surjective f).mpr hsurj
    infer_instance

/-- The list functor `L` preserves epimorphisms (Appendix A.2 Lemma). -/
theorem listMonad_preservesEpimorphisms :
    listMonad.{u}.toFunctor.PreservesEpimorphisms :=
  preservesEpimorphisms_of_type listMonad.{u}.toFunctor

/-- The nonnegative finitely supported functions functor `F` preserves epimorphisms
(Appendix A.2 Lemma). -/
theorem nnrealFinsuppMonad_preservesEpimorphisms :
    nnrealFinsuppMonad.{u}.toFunctor.PreservesEpimorphisms :=
  preservesEpimorphisms_of_type nnrealFinsuppMonad.{u}.toFunctor

/-- The finite multiset functor `M` preserves epimorphisms (Appendix A.2 Lemma). -/
theorem multisetMonad_preservesEpimorphisms :
    multisetMonad.{u}.toFunctor.PreservesEpimorphisms :=
  preservesEpimorphisms_of_type multisetMonad.{u}.toFunctor

end Papers.arxiv_2301_10812
