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

public import Mathlib.CategoryTheory.Category.RelCat
public import Mathlib.CategoryTheory.CopyDiscardCategory.Basic
public import Mathlib.CategoryTheory.CopyDiscardCategory.Deterministic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Background: Categorical Groups, Yoneda Hom-Monoids, and Relations

This module formalizes the categorical and algebraic background from Section 2 of Fritz, Gadducci,
Perrone, and Trotta, *Weakly Markov categories and weakly affine monads* (`arXiv:2303.14049`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.14049».exists_group_eq_toMonoid_iff_forall_isUnit`: a `Monoid` structure on a
  type `M` extends to a `Group` structure with the same underlying monoid if and only if every
  element of `M` is a unit.
* `Papers.«arxiv-2303.14049».unique_middle_factor_iff_exists_group`: set-theoretic unique middle
  factorization `∀ a g h c, a * g = h * c → ∃! b, g = b * c ∧ h = a * b` characterizes groups among
  monoids.
* `Papers.«arxiv-2303.14049».isPullback_mul_assoc_iff_isGroup` and
  `Papers.«arxiv-2303.14049».isPullback_mul_assoc_right_iff_isGroup`: a monoid in `Type u` is a
  group if and only if its associativity square (in either parenthesization) is a pullback.
* `Papers.«arxiv-2303.14049».NaturalHomMonoid` and
  `Papers.«arxiv-2303.14049».monObjEquivNaturalHomMonoid`: explicit bijection between internal
  monoid structures `MonObj M` in a cartesian monoidal category `D` and families of monoid
  structures on hom-sets `D(X, M)` natural under precomposition.
* `Papers.«arxiv-2303.14049».isPullback_internal_assoc_iff_exists_grpObj` and
  `Papers.«arxiv-2303.14049».isPullback_internal_assoc_right_iff_exists_grpObj`: an internal monoid
  `M` in a cartesian monoidal category extends to an internal group `GrpObj M` if and only if its
  internal associativity square is a pullback.
* `Papers.«arxiv-2303.14049».instMonoidalCategoryRelCat`,
  `Papers.«arxiv-2303.14049».instBraidedCategoryRelCat`,
  `Papers.«arxiv-2303.14049».instSymmetricCategoryRelCat`, and
  `Papers.«arxiv-2303.14049».instCopyDiscardCategoryRelCat`: the category `RelCat` of types and
  binary relations equipped with its cartesian-product gs-monoidal (`CopyDiscardCategory`)
  structure.
* `Papers.«arxiv-2303.14049».relCat_copyable_iff`,
  `Papers.«arxiv-2303.14049».relCat_discardable_iff`, and
  `Papers.«arxiv-2303.14049».relCat_deterministic_iff`: copyable morphisms in `RelCat` are partial
  functions, discardable morphisms are total relations, and deterministic morphisms are graphs of
  functions.

## Source correspondence

* Section 2, Proposition 2.1 (`\label{assoc_group}`, Eq. `\label{assoc}`):
  `exists_group_eq_toMonoid_iff_forall_isUnit`, `unique_middle_factor_iff_exists_group`,
  `isPullback_mul_assoc_iff_isGroup`, `isPullback_mul_assoc_right_iff_isGroup`.
* Section 2, Remark 2.2 (`\label{yonedaremark}`): `NaturalHomMonoid`,
  `monObjEquivNaturalHomMonoid`, `exists_grpObj_eq_toMonObj_iff_forall_hom_isUnit`,
  `isPullback_internal_assoc_iff_exists_grpObj`,
  `isPullback_internal_assoc_right_iff_exists_grpObj`.
* Section 2.1, Example 2.6: `instMonoidalCategoryRelCat`, `instBraidedCategoryRelCat`,
  `instSymmetricCategoryRelCat`, `instCopyDiscardCategoryRelCat`, `relCat_copyable_iff`,
  `relCat_discardable_iff`, `relCat_deterministic_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2303_14049

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonObj ComonObj SetRel

universe v u

/-! ### Set-theoretic characterization of groups via the associativity pullback -/

/-- A fixed monoid structure `inst` on `M` extends to a `Group` structure with underlying monoid
`inst` if and only if every element of `M` is a unit. -/
theorem exists_group_eq_toMonoid_iff_forall_isUnit {M : Type u} [inst : Monoid M] :
    (∃ g : Group M, g.toMonoid = inst) ↔ ∀ a : M, IsUnit a := by
  constructor
  · rintro ⟨g, rfl⟩ a
    exact ⟨⟨a, g.inv a, @mul_inv_cancel M g a, @inv_mul_cancel M g a⟩, rfl⟩
  · intro h
    classical
    exact ⟨{ toMonoid := inst
             inv := fun a ↦ ↑(h a).unit⁻¹
             inv_mul_cancel := fun a ↦ (h a).val_inv_mul }, rfl⟩

/-- A monoid `(M, *, 1)` extends to a group with the same monoid structure if and only if for all
`a, g, h, c : M` satisfying `a * g = h * c`, there exists a unique `b : M` with `g = b * c` and
`h = a * b`. -/
theorem unique_middle_factor_iff_exists_group {M : Type u} [inst : Monoid M] :
    (∀ a g h c : M, a * g = h * c → ∃! b : M, g = b * c ∧ h = a * b) ↔
      (∃ grp : Group M, grp.toMonoid = inst) := by
  rw [exists_group_eq_toMonoid_iff_forall_isUnit]
  constructor
  · intro H a
    have ha : a * 1 = 1 * a := by rw [_root_.mul_one, _root_.one_mul]
    obtain ⟨b, ⟨hba, hab⟩, -⟩ := H a 1 1 a ha
    exact ⟨⟨a, b, hab.symm, hba.symm⟩, rfl⟩
  · intro hUnit a g h c hag
    obtain ⟨ua, rfl⟩ := hUnit a
    refine ⟨↑ua⁻¹ * h, ⟨?_, by simp⟩, ?_⟩
    · calc
        g = ↑ua⁻¹ * (↑ua * g) := by simp
        _ = ↑ua⁻¹ * (h * c) := by rw [hag]
        _ = ↑ua⁻¹ * h * c := (_root_.mul_assoc _ _ _).symm
    · rintro b' ⟨-, rfl⟩
      simp

/-- A monoid `(M, *, 1)` in `Type u` extends to a group if and only if its left-parenthesized
associativity square `(M × M) × M → M × M` over `M` is a pullback square. -/
theorem isPullback_mul_assoc_iff_isGroup {M : Type u} [inst : Monoid M] :
    IsPullback (C := Type u)
      (↾fun x : (M × M) × M ↦ (x.1.1 * x.1.2, x.2))
      (↾fun x : (M × M) × M ↦ (x.1.1, x.1.2 * x.2))
      (↾fun p : M × M ↦ p.1 * p.2)
      (↾fun p : M × M ↦ p.1 * p.2) ↔
      ∃ g : Group M, g.toMonoid = inst := by
  rw [← unique_middle_factor_iff_exists_group, Types.isPullback_iff]
  constructor
  · rintro ⟨-, hinj, hex⟩ a g h c hag
    obtain ⟨⟨⟨a₀, b⟩, c₀⟩, ht, hl⟩ := hex (h, c) (a, g) hag.symm
    simp only [ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk, Prod.mk.injEq] at ht hl
    rcases ht with ⟨hab, rfl⟩
    rcases hl with ⟨rfl, hbc⟩
    refine ⟨b, ⟨hbc.symm, hab.symm⟩, ?_⟩
    rintro b' ⟨rfl, rfl⟩
    have heq := hinj ((a₀, b'), c₀) ((a₀, b), c₀) ⟨by simp [hab], by simp [hbc]⟩
    exact congrArg (fun x : (M × M) × M ↦ x.1.2) heq
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · ext ⟨⟨a, b⟩, c⟩
      exact _root_.mul_assoc a b c
    · rintro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩ ⟨ht, hl⟩
      simp only [ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk, Prod.mk.injEq] at ht hl
      rcases ht with ⟨hh, rfl⟩
      rcases hl with ⟨rfl, hg⟩
      have hcomm : a₁ * (b₁ * c₁) = a₁ * b₁ * c₁ := (_root_.mul_assoc a₁ b₁ c₁).symm
      have hb : b₂ = b₁ :=
        (H a₁ (b₁ * c₁) (a₁ * b₁) c₁ hcomm).unique ⟨hg, hh⟩ ⟨rfl, rfl⟩
      subst hb
      rfl
    · rintro ⟨h, c⟩ ⟨a, g⟩ hcomm
      simp only [ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk] at hcomm
      obtain ⟨b, ⟨hbc, hab⟩, -⟩ := H a g h c hcomm.symm
      exact ⟨((a, b), c), by simp [hab], by simp [hbc]⟩

/-- A monoid `(M, *, 1)` in `Type u` extends to a group if and only if its right-parenthesized
associativity square `M × (M × M) → M × M` over `M` is a pullback square. -/
theorem isPullback_mul_assoc_right_iff_isGroup {M : Type u} [inst : Monoid M] :
    IsPullback (C := Type u)
      (↾fun x : M × M × M ↦ (x.1 * x.2.1, x.2.2))
      (↾fun x : M × M × M ↦ (x.1, x.2.1 * x.2.2))
      (↾fun p : M × M ↦ p.1 * p.2)
      (↾fun p : M × M ↦ p.1 * p.2) ↔
      ∃ g : Group M, g.toMonoid = inst := by
  rw [← isPullback_mul_assoc_iff_isGroup]
  let e : (M × M) × M ≅ M × M × M := (Equiv.prodAssoc M M M).toIso
  constructor
  · intro h
    exact h.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by ext ⟨a, b, c⟩ <;> rfl) (by ext ⟨a, b, c⟩ <;> rfl)
      (by ext ⟨a, b⟩; rfl) (by ext ⟨a, b⟩; rfl)
  · intro h
    exact h.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by ext ⟨⟨a, b⟩, c⟩ <;> rfl) (by ext ⟨⟨a, b⟩, c⟩ <;> rfl)
      (by ext ⟨a, b⟩; rfl) (by ext ⟨a, b⟩; rfl)

/-! ### Yoneda hom-monoids and internal group objects in cartesian monoidal categories -/

private theorem monoid_ext_mul {A : Type*} {m₁ m₂ : Monoid A}
    (h : ∀ x y : A, m₁.mul x y = m₂.mul x y) : m₁ = m₂ := by
  have hmul : m₁.mul = m₂.mul := funext fun x ↦ funext fun y ↦ h x y
  have hone : m₁.one = m₂.one :=
    (m₂.mul_one m₁.one).symm.trans ((h m₁.one m₂.one).symm.trans (m₁.one_mul m₂.one))
  have hpow : m₁.npow = m₂.npow := by
    funext n x
    induction n with
    | zero => exact (m₁.npow_zero x).trans (hone.trans (m₂.npow_zero x).symm)
    | succ n ih =>
      exact (m₁.npow_succ n x).trans
        ((h _ _).trans ((congrArg (fun y ↦ m₂.mul y x) ih).trans (m₂.npow_succ n x).symm))
  rcases m₁ with @⟨⟨one₁⟩, ⟨mul₁⟩, _, _, _, ⟨npow₁⟩, _, _⟩
  rcases m₂ with @⟨⟨one₂⟩, ⟨mul₂⟩, _, _, _, ⟨npow₂⟩, _, _⟩
  subst hmul hone hpow
  rfl

/-- A family of `Monoid` structures on all hom-sets `X ⟶ M` in a category `D` such that
precomposition with every morphism `f : X ⟶ Y` is a monoid homomorphism `(Y ⟶ M) →* (X ⟶ M)`. -/
@[ext]
structure NaturalHomMonoid (D : Type u) [Category.{v} D] (M : D) where
  /-- The monoid structure assigned to each hom-set `X ⟶ M`. -/
  homMonoid : (X : D) → Monoid (X ⟶ M)
  /-- Precomposition with any `f : X ⟶ Y` preserves the unit element. -/
  precomp_one : ∀ {X Y : D} (f : X ⟶ Y),
    f ≫ (homMonoid Y).one = (homMonoid X).one := by cat_disch
  /-- Precomposition with any `f : X ⟶ Y` distributes over multiplication. -/
  precomp_mul : ∀ {X Y : D} (f : X ⟶ Y) (g₁ g₂ : Y ⟶ M),
    f ≫ (homMonoid Y).mul g₁ g₂ = (homMonoid X).mul (f ≫ g₁) (f ≫ g₂) := by cat_disch

namespace NaturalHomMonoid

section Category

variable {D : Type u} [Category.{v} D] {M : D}

/-- Precomposition with `f : X ⟶ Y` packaged as a bundled `MonoidHom` with respect to the
hom-monoid structures of `S`. -/
def precompMonoidHom (S : NaturalHomMonoid D M) {X Y : D} (f : X ⟶ Y) :
    @MonoidHom (Y ⟶ M) (X ⟶ M) (S.homMonoid Y).toMulOne (S.homMonoid X).toMulOne :=
  let _ : Monoid (Y ⟶ M) := S.homMonoid Y
  let _ : Monoid (X ⟶ M) := S.homMonoid X
  { toFun := fun g ↦ f ≫ g
    map_one' := S.precomp_one f
    map_mul' := S.precomp_mul f }

theorem precompMonoidHom_def (S : NaturalHomMonoid D M) {X Y : D} (f : X ⟶ Y) :
    S.precompMonoidHom f =
      @MonoidHom.mk (Y ⟶ M) (X ⟶ M) (S.homMonoid Y).toMulOne (S.homMonoid X).toMulOne
        (@OneHom.mk (Y ⟶ M) (X ⟶ M) (S.homMonoid Y).toOne (S.homMonoid X).toOne
          (fun g ↦ f ≫ g) (S.precomp_one f))
        (S.precomp_mul f) :=
  rfl

@[simp, grind =]
theorem precompMonoidHom_apply (S : NaturalHomMonoid D M) {X Y : D} (f : X ⟶ Y) (g : Y ⟶ M) :
    S.precompMonoidHom f g = f ≫ g :=
  rfl

@[simp, grind =]
theorem precompMonoidHom_id (S : NaturalHomMonoid D M) (X : D) :
    S.precompMonoidHom (𝟙 X) = @MonoidHom.id (X ⟶ M) (S.homMonoid X).toMulOne := by
  let _ : Monoid (X ⟶ M) := S.homMonoid X
  ext g
  exact Category.id_comp g

@[simp, grind =]
theorem precompMonoidHom_comp (S : NaturalHomMonoid D M) {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    S.precompMonoidHom (f ≫ g) =
      @MonoidHom.comp (Z ⟶ M) (Y ⟶ M) (X ⟶ M)
        (S.homMonoid Z).toMulOne (S.homMonoid Y).toMulOne (S.homMonoid X).toMulOne
        (S.precompMonoidHom f) (S.precompMonoidHom g) := by
  let _ : Monoid (Z ⟶ M) := S.homMonoid Z
  let _ : Monoid (Y ⟶ M) := S.homMonoid Y
  let _ : Monoid (X ⟶ M) := S.homMonoid X
  ext h
  exact Category.assoc f g h

/-- Two `NaturalHomMonoid` structures on `M` coincide as soon as they have the same hom-set
multiplications. -/
theorem ext_mul {S₁ S₂ : NaturalHomMonoid D M}
    (h : ∀ (X : D) (g₁ g₂ : X ⟶ M), (S₁.homMonoid X).mul g₁ g₂ = (S₂.homMonoid X).mul g₁ g₂) :
    S₁ = S₂ := by
  ext X
  exact monoid_ext_mul (h X)

end Category

section Cartesian

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D]

/-- The natural hom-set monoid structure induced by an internal monoid structure `MonObj M`. -/
def ofMonObj (M : D) (inst : MonObj M) : NaturalHomMonoid D M :=
  let _ : MonObj M := inst
  { homMonoid := fun X ↦ CategoryTheory.Hom.monoid (X := X) (M := M)
    precomp_one := fun f ↦ MonObj.comp_one f
    precomp_mul := fun f g₁ g₂ ↦ MonObj.comp_mul f g₁ g₂ }

theorem ofMonObj_def (M : D) (inst : MonObj M) :
    ofMonObj M inst =
      let _ : MonObj M := inst
      { homMonoid := fun X ↦ CategoryTheory.Hom.monoid (X := X) (M := M)
        precomp_one := fun f ↦ MonObj.comp_one f
        precomp_mul := fun f g₁ g₂ ↦ MonObj.comp_mul f g₁ g₂ } :=
  rfl

@[simp]
theorem ofMonObj_one (M : D) (inst : MonObj M) (X : D) :
    ((ofMonObj M inst).homMonoid X).one =
      let _ : MonObj M := inst
      toUnit X ≫ η[M] :=
  rfl

@[simp]
theorem ofMonObj_mul (M : D) (inst : MonObj M) (X : D) (g₁ g₂ : X ⟶ M) :
    ((ofMonObj M inst).homMonoid X).mul g₁ g₂ =
      let _ : MonObj M := inst
      lift g₁ g₂ ≫ μ[M] :=
  rfl

/-- Reconstruct an internal monoid structure `MonObj M` from a natural hom-set monoid structure `S`
by evaluating the unit on `𝟙_ D` and multiplying the universal projections `fst M M` and
`snd M M`. -/
@[instance_reducible]
def toMonObj {M : D} (S : NaturalHomMonoid D M) : MonObj M where
  one := (S.homMonoid (𝟙_ D)).one
  mul := (S.homMonoid (M ⊗ M)).mul (fst M M) (snd M M)
  one_mul := by
    have h₁ :
        (S.homMonoid (𝟙_ D)).one ▷ M =
          lift (toUnit (𝟙_ D ⊗ M) ≫ (S.homMonoid (𝟙_ D)).one) (snd (𝟙_ D) M) := by
      ext
      · simp [toUnit_unique (fst (𝟙_ D) M) (toUnit (𝟙_ D ⊗ M))]
      · simp
    rw [h₁, S.precomp_mul, lift_fst, lift_snd, S.precomp_one]
    exact ((S.homMonoid _).one_mul (snd (𝟙_ D) M)).trans (leftUnitor_hom M).symm
  mul_one := by
    have h₁ :
        M ◁ (S.homMonoid (𝟙_ D)).one =
          lift (fst M (𝟙_ D)) (toUnit (M ⊗ 𝟙_ D) ≫ (S.homMonoid (𝟙_ D)).one) := by
      ext
      · simp
      · simp [toUnit_unique (snd M (𝟙_ D)) (toUnit (M ⊗ 𝟙_ D))]
    rw [h₁, S.precomp_mul, lift_fst, lift_snd, S.precomp_one]
    exact ((S.homMonoid _).mul_one (fst M (𝟙_ D))).trans (rightUnitor_hom M).symm
  mul_assoc := by
    let p₁ : (M ⊗ M) ⊗ M ⟶ M := fst (M ⊗ M) M ≫ fst M M
    let p₂ : (M ⊗ M) ⊗ M ⟶ M := fst (M ⊗ M) M ≫ snd M M
    let p₃ : (M ⊗ M) ⊗ M ⟶ M := snd (M ⊗ M) M
    have hfst : fst (M ⊗ M) M = lift p₁ p₂ := by ext <;> simp [p₁, p₂]
    have hlhs :
        (S.homMonoid (M ⊗ M)).mul (fst M M) (snd M M) ▷ M =
          lift ((S.homMonoid ((M ⊗ M) ⊗ M)).mul p₁ p₂) p₃ := by
      ext
      · rw [whiskerRight_fst, lift_fst, hfst, S.precomp_mul, lift_fst, lift_snd]
      · simp [p₃]
    have hrhs :
        (α_ M M M).hom ≫ M ◁ (S.homMonoid (M ⊗ M)).mul (fst M M) (snd M M) =
          lift p₁ ((S.homMonoid ((M ⊗ M) ⊗ M)).mul p₂ p₃) := by
      ext
      · simp [p₁]
      · rw [Category.assoc, whiskerLeft_snd, lift_snd]
        have hsnd : (α_ M M M).hom ≫ snd M (M ⊗ M) = lift p₂ p₃ := by ext <;> simp [p₂, p₃]
        rw [← Category.assoc, hsnd, S.precomp_mul, lift_fst, lift_snd]
    rw [hlhs, S.precomp_mul, lift_fst, lift_snd, ← Category.assoc, hrhs, S.precomp_mul, lift_fst,
      lift_snd]
    exact (S.homMonoid ((M ⊗ M) ⊗ M)).mul_assoc p₁ p₂ p₃

@[simp]
theorem toMonObj_one {M : D} (S : NaturalHomMonoid D M) :
    @MonObj.one D _ _ M S.toMonObj = (S.homMonoid (𝟙_ D)).one :=
  rfl

@[simp]
theorem toMonObj_mul {M : D} (S : NaturalHomMonoid D M) :
    @MonObj.mul D _ _ M S.toMonObj = (S.homMonoid (M ⊗ M)).mul (fst M M) (snd M M) :=
  rfl

end Cartesian

end NaturalHomMonoid

/-- Bijection between internal monoid structures `MonObj M` in a cartesian monoidal category `D`
and natural hom-set monoid structures `NaturalHomMonoid D M`. -/
def monObjEquivNaturalHomMonoid {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D]
    (M : D) : MonObj M ≃ NaturalHomMonoid D M where
  toFun := NaturalHomMonoid.ofMonObj M
  invFun := NaturalHomMonoid.toMonObj
  left_inv inst := by
    refine MonObj.ext _ _ ?_
    change lift (fst M M) (snd M M) ≫ inst.mul = inst.mul
    rw [lift_fst_snd, Category.id_comp]
  right_inv S := by
    refine NaturalHomMonoid.ext_mul fun X g₁ g₂ ↦ ?_
    change lift g₁ g₂ ≫ (S.homMonoid (M ⊗ M)).mul (fst M M) (snd M M) =
      (S.homMonoid X).mul g₁ g₂
    rw [S.precomp_mul, lift_fst, lift_snd]

theorem monObjEquivNaturalHomMonoid_def {D : Type u} [Category.{v} D]
    [CartesianMonoidalCategory.{v} D] (M : D) :
    monObjEquivNaturalHomMonoid M =
      ⟨NaturalHomMonoid.ofMonObj M, NaturalHomMonoid.toMonObj,
        (monObjEquivNaturalHomMonoid M).left_inv, (monObjEquivNaturalHomMonoid M).right_inv⟩ :=
  rfl

@[simp, grind =]
theorem monObjEquivNaturalHomMonoid_apply {D : Type u} [Category.{v} D]
    [CartesianMonoidalCategory.{v} D] (M : D) (inst : MonObj M) :
    monObjEquivNaturalHomMonoid M inst = NaturalHomMonoid.ofMonObj M inst :=
  rfl

@[simp, grind =]
theorem monObjEquivNaturalHomMonoid_symm_apply {D : Type u} [Category.{v} D]
    [CartesianMonoidalCategory.{v} D] (M : D) (S : NaturalHomMonoid D M) :
    (monObjEquivNaturalHomMonoid M).symm S = S.toMonObj :=
  rfl

/-- An internal monoid `(M, inst)` in a cartesian monoidal category `D` extends to an internal
group `GrpObj M` if and only if every morphism `f : X ⟶ M` is a unit in the induced hom-monoid
`Hom.monoid`. -/
theorem exists_grpObj_eq_toMonObj_iff_forall_hom_isUnit {D : Type u} [Category.{v} D]
    [CartesianMonoidalCategory.{v} D] (M : D) [inst : MonObj M] :
    (∃ g : GrpObj M, g.toMonObj = inst) ↔
      ∀ (X : D) (f : X ⟶ M),
        @IsUnit (X ⟶ M) (CategoryTheory.Hom.monoid (X := X) (M := M)) f := by
  let S := NaturalHomMonoid.ofMonObj M inst
  constructor
  · rintro ⟨g, rfl⟩ X f
    let _ : GrpObj M := g
    let _ : Group (X ⟶ M) := CategoryTheory.Hom.group (X := X) (G := M)
    exact ⟨⟨f, f ≫ ι[M],
      by simp [CategoryTheory.Hom.mul_def, CategoryTheory.Hom.one_def],
      by simp [CategoryTheory.Hom.mul_def, CategoryTheory.Hom.one_def]⟩, rfl⟩
  · intro hUnit
    let _ : Monoid (M ⟶ M) := S.homMonoid M
    obtain ⟨u, hu⟩ := hUnit M (𝟙 M)
    refine ⟨{ toMonObj := inst
              inv := ↑u⁻¹
              left_inv := ?_
              right_inv := ?_ }, rfl⟩
    · change (S.homMonoid M).mul (↑u⁻¹) (𝟙 M) = (S.homMonoid M).one
      rw [← hu]
      exact u.inv_mul
    · change (S.homMonoid M).mul (𝟙 M) (↑u⁻¹) = (S.homMonoid M).one
      rw [← hu]
      exact u.mul_inv

/-- An internal monoid `M` in a cartesian monoidal category `D` extends to an internal group
`GrpObj M` with the same monoid structure if and only if its left-parenthesized internal
associativity square is a pullback. -/
theorem isPullback_internal_assoc_iff_exists_grpObj {D : Type u} [Category.{v} D]
    [CartesianMonoidalCategory.{v} D] (M : D) [inst : MonObj M] :
    IsPullback (μ[M] ▷ M) ((α_ M M M).hom ≫ (M ◁ μ[M])) μ[M] μ[M] ↔
      ∃ g : GrpObj M, g.toMonObj = inst := by
  constructor
  · intro hpb
    have hcone : lift (toUnit M ≫ η[M]) (𝟙 M) ≫ μ[M] = lift (𝟙 M) (toUnit M ≫ η[M]) ≫ μ[M] := by
      rw [MonObj.lift_comp_one_left, MonObj.lift_comp_one_right]
    let c : PullbackCone μ[M] μ[M] :=
      PullbackCone.mk (lift (toUnit M ≫ η[M]) (𝟙 M)) (lift (𝟙 M) (toUnit M ≫ η[M])) hcone
    let u : M ⟶ (M ⊗ M) ⊗ M := hpb.isLimit.lift c
    have hu₁ : u ≫ (μ[M] ▷ M) = lift (toUnit M ≫ η[M]) (𝟙 M) := hpb.isLimit.fac c .left
    have hu₂ : u ≫ ((α_ M M M).hom ≫ (M ◁ μ[M])) = lift (𝟙 M) (toUnit M ≫ η[M]) :=
      hpb.isLimit.fac c .right
    have hp₁ : u ≫ fst (M ⊗ M) M ≫ fst M M = 𝟙 M := by
      have h := hu₂ =≫ fst M M
      simpa using h
    have hp₃ : u ≫ snd (M ⊗ M) M = 𝟙 M := by
      have h := hu₁ =≫ snd M M
      simpa using h
    let invM : M ⟶ M := u ≫ fst (M ⊗ M) M ≫ snd M M
    refine ⟨{ toMonObj := inst
              inv := invM
              left_inv := ?_
              right_inv := ?_ }, rfl⟩
    · have h := hu₂ =≫ snd M M
      simp only [Category.assoc, whiskerLeft_snd, lift_snd] at h
      have hsnd : (u ≫ (α_ M M M).hom) ≫ snd M (M ⊗ M) = lift invM (𝟙 M) := by
        ext <;> simp [invM, hp₃]
      have h' : ((u ≫ (α_ M M M).hom) ≫ snd M (M ⊗ M)) ≫ μ[M] = toUnit M ≫ η[M] := by
        simpa [Category.assoc] using h
      rwa [hsnd] at h'
    · have h := hu₁ =≫ fst M M
      simp only [Category.assoc, whiskerRight_fst, lift_fst] at h
      have hfst : u ≫ fst (M ⊗ M) M = lift (𝟙 M) invM := by
        ext <;> simp [invM, hp₁]
      have h' : (u ≫ fst (M ⊗ M) M) ≫ μ[M] = toUnit M ≫ η[M] := by
        simpa [Category.assoc] using h
      rwa [hfst] at h'
  · rintro ⟨g, rfl⟩
    let _ : GrpObj M := g
    exact GrpObj.isPullback M

/-- An internal monoid `M` in a cartesian monoidal category `D` extends to an internal group
`GrpObj M` with the same monoid structure if and only if its right-parenthesized internal
associativity square is a pullback. -/
theorem isPullback_internal_assoc_right_iff_exists_grpObj {D : Type u} [Category.{v} D]
    [CartesianMonoidalCategory.{v} D] (M : D) [inst : MonObj M] :
    IsPullback ((α_ M M M).inv ≫ (μ[M] ▷ M)) (M ◁ μ[M]) μ[M] μ[M] ↔
      ∃ g : GrpObj M, g.toMonObj = inst := by
  rw [← isPullback_internal_assoc_iff_exists_grpObj]
  constructor
  · intro h
    exact h.of_iso (α_ M M M).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  · intro h
    exact h.of_iso (α_ M M M) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)

/-! ### The gs-monoidal (`CopyDiscardCategory`) structure on `RelCat` -/

/-- Two morphisms in `RelCat` are equal iff they relate the same pairs of elements. -/
private theorem relCat_hom_ext {A B : RelCat.{u}} {f g : A ⟶ B}
    (h : ∀ (a : A) (b : B), a ~[f.rel] b ↔ a ~[g.rel] b) : f = g :=
  RelCat.Hom.ext f g (Set.ext fun (p : A × B) ↦ h p.1 p.2)

/-- Cartesian product of objects in `RelCat`. -/
abbrev relCatProd (X Y : RelCat.{u}) : RelCat.{u} :=
  show Type u from X × Y

/-- Monoidal unit `PUnit` in `RelCat`. -/
abbrev relCatUnit : RelCat.{u} :=
  show Type u from PUnit.{u + 1}

/-- Product of two morphisms (binary relations) in `RelCat`. -/
def relCatTensorHom {X₁ Y₁ X₂ Y₂ : RelCat.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    relCatProd X₁ X₂ ⟶ relCatProd Y₁ Y₂ :=
  RelCat.Hom.ofRel { p | p.1.1 ~[f.rel] p.2.1 ∧ p.1.2 ~[g.rel] p.2.2 }

theorem relCatTensorHom_def {X₁ Y₁ X₂ Y₂ : RelCat.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    relCatTensorHom f g =
      RelCat.Hom.ofRel { p | p.1.1 ~[f.rel] p.2.1 ∧ p.1.2 ~[g.rel] p.2.2 } :=
  rfl

/-- Identity in `RelCat` as the graph of `id`. -/
theorem relCat_id_eq_graph (X : RelCat.{u}) :
    (𝟙 X : X ⟶ X) = RelCat.Hom.ofRel (Function.graph id) := by
  apply RelCat.Hom.ext
  rfl

/-- Composition of function graphs in `RelCat` equals the graph of the composite function. -/
theorem relCat_ofRel_graph_comp {A B C : RelCat.{u}} (f : A → B) (g : B → C) :
    @CategoryStruct.comp RelCat.{u} _ A B C
        (RelCat.Hom.ofRel (Function.graph f)) (RelCat.Hom.ofRel (Function.graph g)) =
      RelCat.Hom.ofRel (Function.graph (g ∘ f)) := by
  apply RelCat.Hom.ext
  exact (Function.graph_comp g f).symm

/-- Tensor product of function graphs in `RelCat` equals the graph of `Prod.map`. -/
theorem relCatTensorHom_ofRel_graph {X₁ Y₁ X₂ Y₂ : RelCat.{u}}
    (f : X₁ → Y₁) (g : X₂ → Y₂) :
    relCatTensorHom (RelCat.Hom.ofRel (Function.graph f)) (RelCat.Hom.ofRel (Function.graph g)) =
      RelCat.Hom.ofRel (Function.graph (Prod.map f g)) :=
  relCat_hom_ext fun p q ↦ (@Prod.ext_iff _ _ (Prod.map f g p) q).symm

private def IsGraphRel {A B : RelCat.{u}} (r : A ⟶ B) (φ : A → B) : Prop :=
  ∀ a b, a ~[r.rel] b ↔ φ a = b

private theorem IsGraphRel.eq {A B : RelCat.{u}} {r₁ r₂ : A ⟶ B} {φ₁ φ₂ : A → B}
    (h₁ : IsGraphRel r₁ φ₁) (h₂ : IsGraphRel r₂ φ₂) (heq : ∀ a, φ₁ a = φ₂ a) : r₁ = r₂ :=
  relCat_hom_ext fun a b ↦
    ⟨fun h ↦ (h₂ a b).mpr ((heq a).symm.trans ((h₁ a b).mp h)),
      fun h ↦ (h₁ a b).mpr ((heq a).trans ((h₂ a b).mp h))⟩

private theorem IsGraphRel.comp {A B C : RelCat.{u}} {r : A ⟶ B} {s : B ⟶ C}
    {φ : A → B} {ψ : B → C} (hr : IsGraphRel r φ) (hs : IsGraphRel s ψ) :
    IsGraphRel (r ≫ s) (ψ ∘ φ) :=
  fun a c ↦
    ⟨fun ⟨b, hab, hbc⟩ ↦ (hs b c).mp hbc ▸ congrArg ψ ((hr a b).mp hab),
      fun h ↦ ⟨φ a, (hr a (φ a)).mpr rfl, (hs (φ a) c).mpr h⟩⟩

private theorem isGraphRel_id (X : RelCat.{u}) : IsGraphRel (𝟙 X) id :=
  fun _ _ ↦ Iff.rfl

private theorem isGraphRel_ofRel_graph {A B : RelCat.{u}} (φ : A → B) :
    IsGraphRel (RelCat.Hom.ofRel (Function.graph φ)) φ :=
  fun _ _ ↦ Iff.rfl

private theorem isGraphRel_tensorHom {X₁ Y₁ X₂ Y₂ : RelCat.{u}}
    {r : X₁ ⟶ Y₁} {s : X₂ ⟶ Y₂} {φ : X₁ → Y₁} {ψ : X₂ → Y₂}
    (hr : IsGraphRel r φ) (hs : IsGraphRel s ψ) :
    IsGraphRel (relCatTensorHom r s)
      (fun p : relCatProd X₁ X₂ ↦ ((φ p.1, ψ p.2) : relCatProd Y₁ Y₂)) :=
  fun p q ↦ ((hr p.1 q.1).and (hs p.2 q.2)).trans (@Prod.ext_iff _ _ (φ p.1, ψ p.2) q).symm

/-- Underlying monoidal data on `RelCat.{u}` given by the cartesian product of types and product of
binary relations. -/
scoped instance instMonoidalCategoryStructRelCat : MonoidalCategoryStruct RelCat.{u} where
  tensorObj := relCatProd
  whiskerLeft X {_ _} g := relCatTensorHom (𝟙 X) g
  whiskerRight {_ _} f Y := relCatTensorHom f (𝟙 Y)
  tensorHom := relCatTensorHom
  tensorUnit := relCatUnit
  associator X Y Z :=
    { hom := RelCat.Hom.ofRel
        (Function.graph fun p : relCatProd (relCatProd X Y) Z ↦ (p.1.1, (p.1.2, p.2)))
      inv := RelCat.Hom.ofRel
        (Function.graph fun p : relCatProd X (relCatProd Y Z) ↦ ((p.1, p.2.1), p.2.2))
      hom_inv_id := by
        exact ((isGraphRel_ofRel_graph _).comp (isGraphRel_ofRel_graph _)).eq
          (isGraphRel_id _) (fun _ ↦ rfl)
      inv_hom_id := by
        exact ((isGraphRel_ofRel_graph _).comp (isGraphRel_ofRel_graph _)).eq
          (isGraphRel_id _) (fun _ ↦ rfl) }
  leftUnitor X :=
    { hom := RelCat.Hom.ofRel (Function.graph fun p : relCatProd relCatUnit X ↦ p.2)
      inv := RelCat.Hom.ofRel (Function.graph fun x : X ↦ (PUnit.unit, x))
      hom_inv_id := by
        exact ((isGraphRel_ofRel_graph _).comp (isGraphRel_ofRel_graph _)).eq
          (isGraphRel_id _) (fun _ ↦ rfl)
      inv_hom_id := by
        exact ((isGraphRel_ofRel_graph _).comp (isGraphRel_ofRel_graph _)).eq
          (isGraphRel_id _) (fun _ ↦ rfl) }
  rightUnitor X :=
    { hom := RelCat.Hom.ofRel (Function.graph fun p : relCatProd X relCatUnit ↦ p.1)
      inv := RelCat.Hom.ofRel (Function.graph fun x : X ↦ (x, PUnit.unit))
      hom_inv_id := by
        exact ((isGraphRel_ofRel_graph _).comp (isGraphRel_ofRel_graph _)).eq
          (isGraphRel_id _) (fun _ ↦ rfl)
      inv_hom_id := by
        exact ((isGraphRel_ofRel_graph _).comp (isGraphRel_ofRel_graph _)).eq
          (isGraphRel_id _) (fun _ ↦ rfl) }

private theorem isGraphRel_assoc_hom (X Y Z : RelCat.{u}) :
    IsGraphRel (α_ X Y Z).hom
      (fun p : ((X ⊗ Y) ⊗ Z : RelCat.{u}) ↦
        ((p.1.1, (p.1.2, p.2)) : (X ⊗ (Y ⊗ Z) : RelCat.{u}))) :=
  fun _ _ ↦ Iff.rfl

private theorem isGraphRel_assoc_inv (X Y Z : RelCat.{u}) :
    IsGraphRel (α_ X Y Z).inv
      (fun p : (X ⊗ (Y ⊗ Z) : RelCat.{u}) ↦
        (((p.1, p.2.1), p.2.2) : ((X ⊗ Y) ⊗ Z : RelCat.{u}))) :=
  fun _ _ ↦ Iff.rfl

private theorem isGraphRel_leftUnitor_hom (X : RelCat.{u}) :
    IsGraphRel (λ_ X).hom (fun p : (𝟙_ RelCat.{u} ⊗ X : RelCat.{u}) ↦ p.2) :=
  fun _ _ ↦ Iff.rfl

private theorem isGraphRel_leftUnitor_inv (X : RelCat.{u}) :
    IsGraphRel (λ_ X).inv (fun x : X ↦ ((PUnit.unit, x) : (𝟙_ RelCat.{u} ⊗ X : RelCat.{u}))) :=
  fun _ _ ↦ Iff.rfl

private theorem isGraphRel_rightUnitor_hom (X : RelCat.{u}) :
    IsGraphRel (ρ_ X).hom (fun p : (X ⊗ 𝟙_ RelCat.{u} : RelCat.{u}) ↦ p.1) :=
  fun _ _ ↦ Iff.rfl

private theorem isGraphRel_rightUnitor_inv (X : RelCat.{u}) :
    IsGraphRel (ρ_ X).inv (fun x : X ↦ ((x, PUnit.unit) : (X ⊗ 𝟙_ RelCat.{u} : RelCat.{u}))) :=
  fun _ _ ↦ Iff.rfl

@[scoped simp, scoped grind =]
theorem relCat_tensorHom_rel_iff {X₁ Y₁ X₂ Y₂ : RelCat.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : (X₁ ⊗ X₂ : RelCat.{u})) (q : (Y₁ ⊗ Y₂ : RelCat.{u})) :
    p ~[(f ⊗ₘ g).rel] q ↔ p.1 ~[f.rel] q.1 ∧ p.2 ~[g.rel] q.2 :=
  Iff.rfl

@[scoped simp, scoped grind =]
theorem relCat_whiskerLeft_rel_iff (X : RelCat.{u}) {Y₁ Y₂ : RelCat.{u}} (g : Y₁ ⟶ Y₂)
    (p : (X ⊗ Y₁ : RelCat.{u})) (q : (X ⊗ Y₂ : RelCat.{u})) :
    p ~[(X ◁ g).rel] q ↔ p.1 = q.1 ∧ p.2 ~[g.rel] q.2 :=
  Iff.rfl

@[scoped simp, scoped grind =]
theorem relCat_whiskerRight_rel_iff {X₁ X₂ : RelCat.{u}} (f : X₁ ⟶ X₂) (Y : RelCat.{u})
    (p : (X₁ ⊗ Y : RelCat.{u})) (q : (X₂ ⊗ Y : RelCat.{u})) :
    p ~[(f ▷ Y).rel] q ↔ p.1 ~[f.rel] q.1 ∧ p.2 = q.2 :=
  Iff.rfl

@[scoped simp, scoped grind =]
theorem relCat_associator_hom_rel_iff (X Y Z : RelCat.{u})
    (p : ((X ⊗ Y) ⊗ Z : RelCat.{u})) (q : (X ⊗ (Y ⊗ Z) : RelCat.{u})) :
    p ~[(α_ X Y Z).hom.rel] q ↔ (p.1.1, (p.1.2, p.2)) = q :=
  Iff.rfl

@[scoped simp, scoped grind =]
theorem relCat_associator_inv_rel_iff (X Y Z : RelCat.{u})
    (p : (X ⊗ (Y ⊗ Z) : RelCat.{u})) (q : ((X ⊗ Y) ⊗ Z : RelCat.{u})) :
    p ~[(α_ X Y Z).inv.rel] q ↔ ((p.1, p.2.1), p.2.2) = q :=
  Iff.rfl

@[scoped simp, scoped grind =]
theorem relCat_leftUnitor_hom_rel_iff (X : RelCat.{u})
    (p : (𝟙_ RelCat.{u} ⊗ X : RelCat.{u})) (x : X) :
    p ~[(λ_ X).hom.rel] x ↔ p.2 = x :=
  Iff.rfl

@[scoped simp, scoped grind =]
theorem relCat_leftUnitor_inv_rel_iff (X : RelCat.{u})
    (x : X) (p : (𝟙_ RelCat.{u} ⊗ X : RelCat.{u})) :
    x ~[(λ_ X).inv.rel] p ↔ (PUnit.unit, x) = p :=
  Iff.rfl

@[scoped simp, scoped grind =]
theorem relCat_rightUnitor_hom_rel_iff (X : RelCat.{u})
    (p : (X ⊗ 𝟙_ RelCat.{u} : RelCat.{u})) (x : X) :
    p ~[(ρ_ X).hom.rel] x ↔ p.1 = x :=
  Iff.rfl

@[scoped simp, scoped grind =]
theorem relCat_rightUnitor_inv_rel_iff (X : RelCat.{u})
    (x : X) (p : (X ⊗ 𝟙_ RelCat.{u} : RelCat.{u})) :
    x ~[(ρ_ X).inv.rel] p ↔ (x, PUnit.unit) = p :=
  Iff.rfl

/-- `RelCat.{u}` is a monoidal category under cartesian product of types and product of binary
relations. -/
scoped instance instMonoidalCategoryRelCat : MonoidalCategory RelCat.{u} :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ ↦ by
      refine relCat_hom_ext fun p q ↦ ?_
      rcases p with ⟨x₁, x₂⟩
      rcases q with ⟨y₁, y₂⟩
      exact Prod.ext_iff.symm)
    (id_tensorHom := fun _ {_ _} _ ↦ rfl)
    (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ by
      refine relCat_hom_ext fun p q ↦ ?_
      change (∃ r : (_ ⊗ _ : RelCat.{u}),
          (p.1 ~[f₁.rel] r.1 ∧ p.2 ~[f₂.rel] r.2) ∧ r.1 ~[g₁.rel] q.1 ∧ r.2 ~[g₂.rel] q.2) ↔
        (∃ y₁, p.1 ~[f₁.rel] y₁ ∧ y₁ ~[g₁.rel] q.1) ∧ ∃ y₂, p.2 ~[f₂.rel] y₂ ∧ y₂ ~[g₂.rel] q.2
      exact ⟨fun ⟨r, ⟨h₁, h₂⟩, h₃, h₄⟩ ↦ ⟨⟨r.1, h₁, h₃⟩, ⟨r.2, h₂, h₄⟩⟩,
        fun ⟨⟨y₁, h₁, h₃⟩, ⟨y₂, h₂, h₄⟩⟩ ↦ ⟨(y₁, y₂), ⟨h₁, h₂⟩, h₃, h₄⟩⟩)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ by
      refine relCat_hom_ext fun p q ↦ ?_
      change (∃ r : ((Y₁ ⊗ Y₂) ⊗ Y₃ : RelCat.{u}),
          ((p.1.1 ~[f₁.rel] r.1.1 ∧ p.1.2 ~[f₂.rel] r.1.2) ∧ p.2 ~[f₃.rel] r.2) ∧
            (r.1.1, (r.1.2, r.2)) = q) ↔
        ∃ r : (X₁ ⊗ (X₂ ⊗ X₃) : RelCat.{u}),
          (p.1.1, (p.1.2, p.2)) = r ∧
            r.1 ~[f₁.rel] q.1 ∧ r.2.1 ~[f₂.rel] q.2.1 ∧ r.2.2 ~[f₃.rel] q.2.2
      constructor
      · rintro ⟨r, ⟨⟨ha, hb⟩, hc⟩, rfl⟩
        exact ⟨(p.1.1, (p.1.2, p.2)), rfl, ha, hb, hc⟩
      · rintro ⟨r, hr, ha, hb, hc⟩
        subst hr
        let s : ((Y₁ ⊗ Y₂) ⊗ Y₃ : RelCat.{u}) := ((q.1, q.2.1), q.2.2)
        refine ⟨s, ⟨⟨ha, hb⟩, hc⟩, ?_⟩
        rcases q with ⟨y₁, y₂, y₃⟩
        rfl)
    (leftUnitor_naturality := fun {X Y} f ↦ by
      refine relCat_hom_ext fun p y ↦ ?_
      change (∃ q : (𝟙_ RelCat.{u} ⊗ Y : RelCat.{u}), (p.1 = q.1 ∧ p.2 ~[f.rel] q.2) ∧ q.2 = y) ↔
        ∃ x : X, p.2 = x ∧ x ~[f.rel] y
      exact ⟨fun ⟨q, ⟨_, hxy⟩, hy⟩ ↦ ⟨p.2, rfl, hy ▸ hxy⟩,
        fun ⟨_, hx, hxy⟩ ↦ ⟨(p.1, y), ⟨rfl, hx ▸ hxy⟩, rfl⟩⟩)
    (rightUnitor_naturality := fun {X Y} f ↦ by
      refine relCat_hom_ext fun p y ↦ ?_
      change (∃ q : (Y ⊗ 𝟙_ RelCat.{u} : RelCat.{u}), (p.1 ~[f.rel] q.1 ∧ p.2 = q.2) ∧ q.1 = y) ↔
        ∃ x : X, p.1 = x ∧ x ~[f.rel] y
      exact ⟨fun ⟨q, ⟨hxy, _⟩, hy⟩ ↦ ⟨p.1, rfl, hy ▸ hxy⟩,
        fun ⟨_, hx, hxy⟩ ↦ ⟨(y, p.2), ⟨hx ▸ hxy, rfl⟩, rfl⟩⟩)
    (pentagon := fun W X Y Z ↦ by
      exact ((isGraphRel_tensorHom (isGraphRel_assoc_hom W X Y) (isGraphRel_id Z)).comp
        ((isGraphRel_assoc_hom W (X ⊗ Y) Z).comp
          (isGraphRel_tensorHom (isGraphRel_id W) (isGraphRel_assoc_hom X Y Z)))).eq
        ((isGraphRel_assoc_hom (W ⊗ X) Y Z).comp (isGraphRel_assoc_hom W X (Y ⊗ Z)))
        (fun _ ↦ rfl))
    (triangle := fun X Y ↦ by
      exact ((isGraphRel_assoc_hom X (𝟙_ RelCat.{u}) Y).comp
        (isGraphRel_tensorHom (isGraphRel_id X) (isGraphRel_leftUnitor_hom Y))).eq
        (isGraphRel_tensorHom (isGraphRel_rightUnitor_hom X) (isGraphRel_id Y))
        (fun _ ↦ rfl))

/-- Braided monoidal structure on `RelCat.{u}` given by swapping pair coordinates. -/
scoped instance instBraidedCategoryRelCat : BraidedCategory RelCat.{u} where
  braiding X Y :=
    { hom := RelCat.Hom.ofRel (Function.graph fun p : relCatProd X Y ↦ (p.2, p.1))
      inv := RelCat.Hom.ofRel (Function.graph fun p : relCatProd Y X ↦ (p.2, p.1))
      hom_inv_id := by
        exact ((isGraphRel_ofRel_graph _).comp (isGraphRel_ofRel_graph _)).eq
          (isGraphRel_id (X ⊗ Y)) (fun _ ↦ rfl)
      inv_hom_id := by
        exact ((isGraphRel_ofRel_graph _).comp (isGraphRel_ofRel_graph _)).eq
          (isGraphRel_id (Y ⊗ X)) (fun _ ↦ rfl) }
  braiding_naturality_right X {Y Z} f := by
    refine relCat_hom_ext fun p q ↦ ?_
    change (∃ r : (X ⊗ Z : RelCat.{u}), (p.1 = r.1 ∧ p.2 ~[f.rel] r.2) ∧ (r.2, r.1) = q) ↔
      ∃ r : (Y ⊗ X : RelCat.{u}), (p.2, p.1) = r ∧ r.1 ~[f.rel] q.1 ∧ r.2 = q.2
    constructor
    · rintro ⟨r, ⟨hp₁, hf⟩, rfl⟩
      let s : (Y ⊗ X : RelCat.{u}) := (p.2, p.1)
      exact ⟨s, rfl, hf, hp₁⟩
    · rintro ⟨r, rfl, hf, hq₂⟩
      let s : (X ⊗ Z : RelCat.{u}) := (q.2, q.1)
      refine ⟨s, ⟨hq₂, hf⟩, ?_⟩
      rcases q with ⟨q₁, q₂⟩
      rfl
  braiding_naturality_left {X Y} f Z := by
    refine relCat_hom_ext fun p q ↦ ?_
    change (∃ r : (Y ⊗ Z : RelCat.{u}), (p.1 ~[f.rel] r.1 ∧ p.2 = r.2) ∧ (r.2, r.1) = q) ↔
      ∃ r : (Z ⊗ X : RelCat.{u}), (p.2, p.1) = r ∧ r.1 = q.1 ∧ r.2 ~[f.rel] q.2
    constructor
    · rintro ⟨r, ⟨hf, hp₂⟩, rfl⟩
      let s : (Z ⊗ X : RelCat.{u}) := (p.2, p.1)
      exact ⟨s, rfl, hp₂, hf⟩
    · rintro ⟨r, rfl, hq₁, hf⟩
      let s : (Y ⊗ Z : RelCat.{u}) := (q.2, q.1)
      refine ⟨s, ⟨hf, hq₁⟩, ?_⟩
      rcases q with ⟨q₁, q₂⟩
      rfl
  hexagon_forward X Y Z := by
    let sw (A B : RelCat.{u}) :=
      isGraphRel_ofRel_graph (fun p : (A ⊗ B : RelCat.{u}) ↦ ((p.2, p.1) : (B ⊗ A : RelCat.{u})))
    exact ((isGraphRel_assoc_hom X Y Z).comp ((sw X (Y ⊗ Z)).comp (isGraphRel_assoc_hom Y Z X))).eq
      ((isGraphRel_tensorHom (sw X Y) (isGraphRel_id Z)).comp
        ((isGraphRel_assoc_hom Y X Z).comp (isGraphRel_tensorHom (isGraphRel_id Y) (sw X Z))))
      (fun _ ↦ rfl)
  hexagon_reverse X Y Z := by
    let sw (A B : RelCat.{u}) :=
      isGraphRel_ofRel_graph (fun p : (A ⊗ B : RelCat.{u}) ↦ ((p.2, p.1) : (B ⊗ A : RelCat.{u})))
    exact ((isGraphRel_assoc_inv X Y Z).comp ((sw (X ⊗ Y) Z).comp (isGraphRel_assoc_inv Z X Y))).eq
      ((isGraphRel_tensorHom (isGraphRel_id X) (sw Y Z)).comp
        ((isGraphRel_assoc_inv X Z Y).comp (isGraphRel_tensorHom (sw X Z) (isGraphRel_id Y))))
      (fun _ ↦ rfl)

private theorem isGraphRel_braid_hom (X Y : RelCat.{u}) :
    IsGraphRel (β_ X Y).hom (fun p : (X ⊗ Y : RelCat.{u}) ↦ ((p.2, p.1) : (Y ⊗ X : RelCat.{u}))) :=
  fun _ _ ↦ Iff.rfl

@[scoped simp, scoped grind =]
theorem relCat_braiding_hom_rel_iff (X Y : RelCat.{u})
    (p : (X ⊗ Y : RelCat.{u})) (q : (Y ⊗ X : RelCat.{u})) :
    p ~[(β_ X Y).hom.rel] q ↔ p.swap = q :=
  Iff.rfl

@[scoped simp, scoped grind =]
theorem relCat_braiding_inv_rel_iff (X Y : RelCat.{u})
    (p : (Y ⊗ X : RelCat.{u})) (q : (X ⊗ Y : RelCat.{u})) :
    p ~[(β_ X Y).inv.rel] q ↔ p.swap = q :=
  Iff.rfl

/-- Symmetric monoidal structure on `RelCat.{u}`. -/
scoped instance instSymmetricCategoryRelCat : SymmetricCategory RelCat.{u} where
  symmetry X Y := by
    exact ((isGraphRel_braid_hom X Y).comp (isGraphRel_braid_hom Y X)).eq
      (isGraphRel_id (X ⊗ Y)) (fun _ ↦ rfl)

/-- The diagonal copy morphism on `X` in `RelCat` equals the graph of `x ↦ (x, x)`. -/
theorem relCatComul_eq_graph (X : RelCat.{u}) :
    (RelCat.Hom.ofRel { p : X × (X ⊗ X : RelCat.{u}) | p.2.1 = p.1 ∧ p.2.2 = p.1 } :
        X ⟶ X ⊗ X) =
      RelCat.Hom.ofRel (Function.graph fun x : X ↦ ((x, x) : (X ⊗ X : RelCat.{u}))) :=
  relCat_hom_ext fun _ _ ↦
    ⟨fun ⟨h₁, h₂⟩ ↦ Prod.ext h₁.symm h₂.symm,
      fun h ↦ ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩

/-- The total discard morphism on `X` in `RelCat` equals the graph of `x ↦ PUnit.unit`. -/
theorem relCatCounit_eq_graph (X : RelCat.{u}) :
    (RelCat.Hom.ofRel (@Set.univ (X × (𝟙_ RelCat.{u} : RelCat.{u}))) : X ⟶ 𝟙_ RelCat.{u}) =
      RelCat.Hom.ofRel (Function.graph fun _ : X ↦ (PUnit.unit : (𝟙_ RelCat.{u} : RelCat.{u}))) :=
  relCat_hom_ext fun _ u ↦ ⟨fun _ ↦ Subsingleton.elim _ u, fun _ ↦ trivial⟩

private theorem isGraphRel_comul_raw (X : RelCat.{u}) :
    IsGraphRel
      (RelCat.Hom.ofRel { p : X × (X ⊗ X : RelCat.{u}) | p.2.1 = p.1 ∧ p.2.2 = p.1 } :
        X ⟶ X ⊗ X)
      (fun x : X ↦ ((x, x) : (X ⊗ X : RelCat.{u}))) :=
  fun _ _ ↦
    ⟨fun ⟨h₁, h₂⟩ ↦ Prod.ext h₁.symm h₂.symm,
      fun h ↦ ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩

private theorem isGraphRel_counit_raw (X : RelCat.{u}) :
    IsGraphRel
      (RelCat.Hom.ofRel (@Set.univ (X × (𝟙_ RelCat.{u} : RelCat.{u}))) : X ⟶ 𝟙_ RelCat.{u})
      (fun _ : X ↦ (PUnit.unit : (𝟙_ RelCat.{u} : RelCat.{u}))) :=
  fun _ u ↦ ⟨fun _ ↦ Subsingleton.elim _ u, fun _ ↦ trivial⟩

/-- Diagonal copy relation `Δ[X]` and total discard relation `ε[X]` making each object `X` of
`RelCat.{u}` an internal comonoid. -/
@[instance_reducible]
def relCatComonObj (X : RelCat.{u}) : ComonObj X where
  counit := RelCat.Hom.ofRel (@Set.univ (X × (𝟙_ RelCat.{u} : RelCat.{u})))
  comul := RelCat.Hom.ofRel { p : X × (X ⊗ X : RelCat.{u}) | p.2.1 = p.1 ∧ p.2.2 = p.1 }
  counit_comul := by
    exact ((isGraphRel_comul_raw X).comp
      (isGraphRel_tensorHom (isGraphRel_counit_raw X) (isGraphRel_id X))).eq
      (isGraphRel_leftUnitor_inv X) (fun _ ↦ rfl)
  comul_counit := by
    exact ((isGraphRel_comul_raw X).comp
      (isGraphRel_tensorHom (isGraphRel_id X) (isGraphRel_counit_raw X))).eq
      (isGraphRel_rightUnitor_inv X) (fun _ ↦ rfl)
  comul_assoc := by
    exact ((isGraphRel_comul_raw X).comp
      (isGraphRel_tensorHom (isGraphRel_id X) (isGraphRel_comul_raw X))).eq
      ((isGraphRel_comul_raw X).comp
        ((isGraphRel_tensorHom (isGraphRel_comul_raw X) (isGraphRel_id X)).comp
          (isGraphRel_assoc_hom X X X)))
      (fun _ ↦ rfl)

/-- Every object of `RelCat.{u}` is a commutative comonoid with respect to `relCatComonObj`. -/
theorem relCatIsCommComonObj (X : RelCat.{u}) :
    @IsCommComonObj RelCat.{u} _ _ _ X (relCatComonObj X) := by
  let _ : ComonObj X := relCatComonObj X
  refine { comul_comm := ?_ }
  exact ((isGraphRel_comul_raw X).comp (isGraphRel_braid_hom X X)).eq
    (isGraphRel_comul_raw X) (fun _ ↦ rfl)

private theorem isGraphRel_tensorμ (X₁ X₂ Y₁ Y₂ : RelCat.{u}) :
    IsGraphRel (tensorμ X₁ X₂ Y₁ Y₂)
      (fun p : ((X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) : RelCat.{u}) ↦
        (((p.1.1, p.2.1), (p.1.2, p.2.2)) : ((X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂) : RelCat.{u}))) :=
  (isGraphRel_assoc_hom X₁ X₂ (Y₁ ⊗ Y₂)).comp
    ((isGraphRel_tensorHom (isGraphRel_id X₁) (isGraphRel_assoc_inv X₂ Y₁ Y₂)).comp
      ((isGraphRel_tensorHom (isGraphRel_id X₁)
          (isGraphRel_tensorHom (isGraphRel_braid_hom X₂ Y₁) (isGraphRel_id Y₂))).comp
        ((isGraphRel_tensorHom (isGraphRel_id X₁) (isGraphRel_assoc_hom Y₁ X₂ Y₂)).comp
          (isGraphRel_assoc_inv X₁ Y₁ (X₂ ⊗ Y₂)))))

/-- `RelCat.{u}` is a gs-monoidal (`CopyDiscardCategory`) category whose copy map relates `x` to
`(x₁, x₂)` iff `x₁ = x ∧ x₂ = x` and whose discard map relates every `x` to `PUnit.unit`. -/
scoped instance instCopyDiscardCategoryRelCat : CopyDiscardCategory RelCat.{u} where
  comonObj := relCatComonObj
  isCommComonObj := relCatIsCommComonObj
  copy_tensor X Y := by
    exact (isGraphRel_comul_raw (X ⊗ Y)).eq
      ((isGraphRel_tensorHom (isGraphRel_comul_raw X) (isGraphRel_comul_raw Y)).comp
        (isGraphRel_tensorμ X X Y Y))
      (fun _ ↦ rfl)
  discard_tensor X Y := by
    refine relCat_hom_ext fun _ u ↦ ?_
    rcases u with ⟨⟩
    let pu : (𝟙_ RelCat.{u} ⊗ 𝟙_ RelCat.{u} : RelCat.{u}) := (PUnit.unit, PUnit.unit)
    exact ⟨fun _ ↦ ⟨pu, ⟨trivial, trivial⟩, rfl⟩, fun _ ↦ trivial⟩
  copy_unit := by
    refine relCat_hom_ext fun u q ↦ ?_
    rcases u with ⟨⟩
    rcases q with ⟨⟨⟩, ⟨⟩⟩
    exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩
  discard_unit := by
    refine relCat_hom_ext fun u₁ u₂ ↦ ?_
    rcases u₁ with ⟨⟩
    rcases u₂ with ⟨⟩
    exact ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩

@[scoped simp]
theorem relCat_comul_rel (X : RelCat.{u}) :
    (Δ[X] : X ⟶ X ⊗ X).rel = { p : X × (X ⊗ X : RelCat.{u}) | p.2.1 = p.1 ∧ p.2.2 = p.1 } :=
  rfl

@[scoped simp, scoped grind =]
theorem relCat_comul_rel_iff {X : RelCat.{u}} (x : X) (p : (X ⊗ X : RelCat.{u})) :
    x ~[Δ[X].rel] p ↔ p.1 = x ∧ p.2 = x :=
  Iff.rfl

@[scoped simp]
theorem relCat_counit_rel (X : RelCat.{u}) :
    (ε[X] : X ⟶ 𝟙_ RelCat.{u}).rel = @Set.univ (X × (𝟙_ RelCat.{u} : RelCat.{u})) :=
  rfl

@[scoped grind =]
theorem relCat_counit_rel_iff {X : RelCat.{u}} (x : X) (u : (𝟙_ RelCat.{u} : RelCat.{u})) :
    x ~[ε[X].rel] u ↔ True :=
  Iff.rfl

/-- A morphism `r : X ⟶ Y` in `RelCat.{u}` is copyable (`r ≫ Δ[Y] = Δ[X] ≫ (r ⊗ₘ r)`) if and
only if `r` is single-valued (a partial function). -/
theorem relCat_copyable_iff {X Y : RelCat.{u}} (r : X ⟶ Y) :
    r ≫ Δ[Y] = Δ[X] ≫ (r ⊗ₘ r) ↔
      ∀ x y₁ y₂, x ~[r.rel] y₁ → x ~[r.rel] y₂ → y₁ = y₂ := by
  constructor
  · intro h x y₁ y₂ hy₁ hy₂
    let px : (X ⊗ X : RelCat.{u}) := (x, x)
    let q : (Y ⊗ Y : RelCat.{u}) := (y₁, y₂)
    have hmem : x ~[(Δ[X] ≫ (r ⊗ₘ r)).rel] q :=
      ⟨px, ⟨rfl, rfl⟩, hy₁, hy₂⟩
    rw [← h] at hmem
    rcases hmem with ⟨y, -, hy₁', hy₂'⟩
    exact hy₁'.trans hy₂'.symm
  · intro h
    refine relCat_hom_ext fun x q ↦ ?_
    change (∃ y : Y, x ~[r.rel] y ∧ q.1 = y ∧ q.2 = y) ↔
      ∃ px : (X ⊗ X : RelCat.{u}), (px.1 = x ∧ px.2 = x) ∧ px.1 ~[r.rel] q.1 ∧ px.2 ~[r.rel] q.2
    constructor
    · rintro ⟨y, hxy, hq₁, hq₂⟩
      let px : (X ⊗ X : RelCat.{u}) := (x, x)
      exact ⟨px, ⟨rfl, rfl⟩, hq₁.symm ▸ hxy, hq₂.symm ▸ hxy⟩
    · rintro ⟨px, ⟨hpx₁, hpx₂⟩, hr₁, hr₂⟩
      rw [hpx₁] at hr₁
      rw [hpx₂] at hr₂
      exact ⟨q.1, hr₁, rfl, (h x q.1 q.2 hr₁ hr₂).symm⟩

/-- A morphism `r : X ⟶ Y` in `RelCat.{u}` is discardable (`r ≫ ε[Y] = ε[X]`) if and only if `r`
is a total relation (`∀ x, ∃ y, x ~[r.rel] y`). -/
theorem relCat_discardable_iff {X Y : RelCat.{u}} (r : X ⟶ Y) :
    r ≫ ε[Y] = ε[X] ↔ ∀ x, ∃ y, x ~[r.rel] y := by
  constructor
  · intro h x
    let pt : (𝟙_ RelCat.{u} : RelCat.{u}) := PUnit.unit
    have hmem : x ~[(ε[X] : X ⟶ 𝟙_ RelCat.{u}).rel] pt := trivial
    rw [← h] at hmem
    rcases hmem with ⟨y, hxy, -⟩
    exact ⟨y, hxy⟩
  · intro h
    refine relCat_hom_ext fun x _ ↦ ?_
    exact ⟨fun _ ↦ trivial, fun _ ↦ let ⟨y, hy⟩ := h x; ⟨y, hy, trivial⟩⟩

/-- A morphism `r : X ⟶ Y` in `RelCat.{u}` is deterministic (both copyable and discardable) if and
only if it is the graph of a function `f : X → Y`. -/
theorem relCat_deterministic_iff {X Y : RelCat.{u}} (r : X ⟶ Y) :
    Deterministic r ↔ ∃ f : X → Y, RelCat.graphFunctor.map (↾f) = r := by
  constructor
  · intro hr
    have htot : ∀ x, ∃ y, x ~[r.rel] y :=
      (relCat_discardable_iff r).mp (Deterministic.discard_natural r)
    have hpart : ∀ x y₁ y₂, x ~[r.rel] y₁ → x ~[r.rel] y₂ → y₁ = y₂ :=
      (relCat_copyable_iff r).mp (Deterministic.copy_natural r)
    classical
    let g : X → Y := fun x ↦ (htot x).choose
    refine ⟨g, RelCat.Hom.ext _ _ (Set.ext fun (p : X × Y) ↦ ?_)⟩
    change g p.1 = p.2 ↔ p.1 ~[r.rel] p.2
    exact ⟨fun hxy ↦ hxy ▸ (htot p.1).choose_spec,
      fun hxy ↦ hpart p.1 (g p.1) p.2 (htot p.1).choose_spec hxy⟩
  · rintro ⟨f, hf⟩
    have hrel : Function.graph f = r.rel := congrArg RelCat.Hom.rel hf
    refine { hom_counit := ?_, hom_comul := ?_ }
    · rw [relCat_discardable_iff]
      intro x
      exact ⟨f x, hrel ▸ rfl⟩
    · rw [relCat_copyable_iff]
      intro x y₁ y₂ hy₁ hy₂
      rw [← hrel] at hy₁ hy₂
      exact hy₁.symm.trans hy₂

end Papers.arxiv_2303_14049
