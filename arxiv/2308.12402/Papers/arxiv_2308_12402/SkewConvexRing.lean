module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Skew-convex function
   rings and evaluation of skew rational functions", arXiv:2308.12402,
   https://arxiv.org/abs/2308.12402, DOI: https://doi.org/10.1080/00927872.2024.2324307.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Skew-Convex Function Rings

For a division ring `K` and a type `X` equipped with a left action of the multiplicative group
`Kˣ`, this module defines the left and right skew products on `X → K`, the monoid wrapper
`SkewConvex.SkewFuncMonoid`, the predicate `SkewConvex.IsSkewConvex` of skew-convex functions, and
the ring `SkewConvex.SkewConvexRing K X` of skew-convex functions under pointwise addition and the
left skew product. It also establishes the canonical isomorphisms for trivial actions and for the
left regular action of `Kˣ` on itself.

## Main declarations

- `SkewConvex.leftSkewProd`: the left skew product `f ⋄ g` on `X → K`, sending `x` to `0` if
  `g x = 0` and to `f (g(x) • x) * g x` otherwise.
- `SkewConvex.rightSkewProd`: the right skew product `f ⋄_r g` on `X → K`, sending `x` to `0` if
  `f x = 0` and to `f x * g (f(x)⁻¹ • x)` otherwise.
- `SkewConvex.leftSkewProd_one_right`, `SkewConvex.leftSkewProd_one_left`,
  `SkewConvex.leftSkewProd_add_left`, `SkewConvex.leftSkewProd_assoc`: two-sided identity, right
  distributivity, and associativity of the left skew product.
- `SkewConvex.SkewFuncMonoid`: monoid wrapper on `X → K` with multiplication `leftSkewProd` and
  identity `1`.
- `SkewConvex.IsSkewConvex`: skew-convexity predicate `∀ a b : K, f ⋄ (a + b) = f ⋄ a + f ⋄ b`.
- `SkewConvex.isSkewConvex_of_orbit_const`, `SkewConvex.isSkewConvex_of_const_on_orbits`: functions
  constant on every `Kˣ`-orbit are skew-convex.
- `SkewConvex.leftSkewProd_add_right_iff_isSkewConvex`: `h` left-distributes over pointwise
  addition of arbitrary functions if and only if `h` is skew-convex.
- `SkewConvex.SkewConvexRing`: the ring `𝒮(X)` of skew-convex functions `X → K`.
- `SkewConvex.constRingHom`, `SkewConvex.constRingHom_injective`,
  `SkewConvex.constRingHom_injective_iff`, `SkewConvex.not_injective_constRingHom_of_isEmpty`:
  the ring homomorphism `K →+* SkewConvexRing K X` sending scalars to constant functions, injective
  if and only if `X` is nonempty.
- `SkewConvex.skewConvexRingEquivPiOfTrivial`: ring isomorphism `SkewConvexRing K X ≃+* (X → K)`
  when `Kˣ` acts trivially on `X`.
- `SkewConvex.isSkewConvex_units_iff`, `SkewConvex.skewConvexRingUnitsEquivAddEnd`:
  characterization of skew-convex functions on `Kˣ` under the left regular action and the ring
  isomorphism `SkewConvexRing K Kˣ ≃+* AddMonoid.End K`.

## Source correspondence

- `SkewConvexFunctionRings.tex`:
  - Standing section setup (line 76, `Let $K$ be a skew field and $X$ be a (nonempty) set...`):
    dropped everywhere except `SkewConvex.constRingHom_injective` and `SkewConvex.instNontrivial`
    (sharpness proved in `SkewConvex.constRingHom_injective_iff` and
    `SkewConvex.not_injective_constRingHom_of_isEmpty`).
  - Definition `\label{(D)product}` (lines 79–87): `SkewConvex.leftSkewProd`.
  - Formula `\label{(D)rightproduct}` (lines 88–94): `SkewConvex.rightSkewProd`.
  - Constant left-multiplication remark (line 98): `SkewConvex.leftSkewProd_const_left`.
  - Lemma `\label{(L)propertiesofsproduct}` (lines 100–105):
    `SkewConvex.leftSkewProd_one_right`, `SkewConvex.leftSkewProd_one_left`,
    `SkewConvex.leftSkewProd_add_left`, `SkewConvex.leftSkewProd_assoc`.
  - Definition `\label{(D)skew convex}` (lines 108–111): `SkewConvex.IsSkewConvex`.
  - Proposition `\label{(P)constantskewfunction}` (lines 113–115):
    `SkewConvex.isSkewConvex_of_orbit_const`, `SkewConvex.isSkewConvex_of_const_on_orbits`.
  - Lemma `\label{(L)leftdist}` (lines 117–124):
    `SkewConvex.leftSkewProd_apply_eq_const`,
    `SkewConvex.leftSkewProd_add_right_iff_isSkewConvex`.
  - Theorem `\label{(T)Thetwistedring}` (lines 126–132):
    `SkewConvex.SkewConvexRing`, `SkewConvex.SkewConvexRing.instRing`,
    `SkewConvex.constRingHom`, `SkewConvex.constRingHom_injective`,
    `SkewConvex.constRingHom_injective_iff`, `SkewConvex.not_injective_constRingHom_of_isEmpty`.
  - Trivial-action example (lines 134–136): `SkewConvex.skewConvexRingEquivPiOfTrivial`.
  - Example `\label{(Ex)regularaction}` (lines 147–149):
    `SkewConvex.isSkewConvex_units_iff`, `SkewConvex.isSkewConvex_units_iff_existsUnique`,
    `SkewConvex.skewConvexRingUnitsEquivAddEnd`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_12402

namespace SkewConvex

section SkewProd

variable {K : Type*} [DivisionRing K] {X : Type*} [MulAction Kˣ X]

/-- The left skew product `f ⋄ g` of two functions `f, g : X → K`, sending `x` to `0` when
`g x = 0` and to `f (Units.mk0 (g x) hg • x) * g x` when `g x ≠ 0`. -/
def leftSkewProd (f g : X → K) : X → K :=
  fun x ↦
    @dite _ (g x = 0) (Classical.propDecidable _) (fun _ ↦ 0)
      (fun hg ↦ f (Units.mk0 (g x) hg • x) * g x)

/-- The right skew product `f ⋄_r g` of two functions `f, g : X → K`, sending `x` to `0` when
`f x = 0` and to `f x * g ((Units.mk0 (f x) hf)⁻¹ • x)` when `f x ≠ 0`. -/
def rightSkewProd (f g : X → K) : X → K :=
  fun x ↦
    @dite _ (f x = 0) (Classical.propDecidable _) (fun _ ↦ 0)
      (fun hf ↦ f x * g ((Units.mk0 (f x) hf)⁻¹ • x))

lemma leftSkewProd_def (f g : X → K) :
    leftSkewProd f g =
      fun x ↦
        @dite _ (g x = 0) (Classical.propDecidable _) (fun _ ↦ 0)
          (fun hg ↦ f (Units.mk0 (g x) hg • x) * g x) :=
  rfl

lemma leftSkewProd_apply (f g : X → K) (x : X) :
    leftSkewProd f g x =
      @dite _ (g x = 0) (Classical.propDecidable _) (fun _ ↦ 0)
        (fun hg ↦ f (Units.mk0 (g x) hg • x) * g x) :=
  rfl

lemma leftSkewProd_of_eq_zero {f g : X → K} {x : X} (hg : g x = 0) :
    leftSkewProd f g x = 0 := by
  simp [leftSkewProd_apply, hg]

lemma leftSkewProd_of_ne_zero {f g : X → K} {x : X} (hg : g x ≠ 0) :
    leftSkewProd f g x = f (Units.mk0 (g x) hg • x) * g x := by
  simp [leftSkewProd_apply, hg]

lemma rightSkewProd_def (f g : X → K) :
    rightSkewProd f g =
      fun x ↦
        @dite _ (f x = 0) (Classical.propDecidable _) (fun _ ↦ 0)
          (fun hf ↦ f x * g ((Units.mk0 (f x) hf)⁻¹ • x)) :=
  rfl

lemma rightSkewProd_apply (f g : X → K) (x : X) :
    rightSkewProd f g x =
      @dite _ (f x = 0) (Classical.propDecidable _) (fun _ ↦ 0)
        (fun hf ↦ f x * g ((Units.mk0 (f x) hf)⁻¹ • x)) :=
  rfl

lemma rightSkewProd_of_eq_zero {f g : X → K} {x : X} (hf : f x = 0) :
    rightSkewProd f g x = 0 := by
  simp [rightSkewProd_apply, hf]

lemma rightSkewProd_of_ne_zero {f g : X → K} {x : X} (hf : f x ≠ 0) :
    rightSkewProd f g x = f x * g ((Units.mk0 (f x) hf)⁻¹ • x) := by
  simp [rightSkewProd_apply, hf]

/-- Left skew multiplication by a constant function `Function.const X a` agrees with pointwise left
scalar multiplication `a • f`. -/
lemma leftSkewProd_const_left (a : K) (f : X → K) :
    leftSkewProd (Function.const X a) f = a • f := by
  ext x
  by_cases hf : f x = 0 <;> simp [leftSkewProd_apply, hf]

/-- The left skew product of two constant functions with values `a` and `b` is the constant
function with value `a * b`. -/
lemma leftSkewProd_const_const (a b : K) :
    leftSkewProd (Function.const X a) (Function.const X b) = Function.const X (a * b) := by
  ext x
  by_cases hb : b = 0 <;> simp [leftSkewProd_apply, hb]

@[simp, grind =]
lemma leftSkewProd_zero_left (f : X → K) : leftSkewProd 0 f = 0 := by
  ext x
  by_cases hf : f x = 0 <;> simp [leftSkewProd_apply, hf]

@[simp, grind =]
lemma leftSkewProd_zero_right (f : X → K) : leftSkewProd f 0 = 0 := by
  ext x
  simp [leftSkewProd_apply]

@[simp, grind =]
lemma rightSkewProd_zero_left (f : X → K) : rightSkewProd 0 f = 0 := by
  ext x
  simp [rightSkewProd_apply]

@[simp, grind =]
lemma rightSkewProd_zero_right (f : X → K) : rightSkewProd f 0 = 0 := by
  ext x
  by_cases hf : f x = 0 <;> simp [rightSkewProd_apply, hf]

/-- Pointwise evaluation of `leftSkewProd h f` at `x` depends on `f` only through its constant
value `Function.const X (f x)` at `x`. -/
lemma leftSkewProd_apply_eq_const (h f : X → K) (x : X) :
    leftSkewProd h f x = leftSkewProd h (Function.const X (f x)) x := by
  by_cases hf : f x = 0 <;> simp [leftSkewProd_apply, hf]

/-- The constant function `1` is a right identity for `leftSkewProd`. -/
@[simp, grind =]
lemma leftSkewProd_one_right (f : X → K) : leftSkewProd f 1 = f := by
  ext x
  have h1 : (1 : K) ≠ 0 := one_ne_zero
  have hu : Units.mk0 (1 : K) h1 = 1 := by ext; rfl
  simp [leftSkewProd_apply, hu]

/-- The constant function `1` is a left identity for `leftSkewProd`. -/
@[simp, grind =]
lemma leftSkewProd_one_left (f : X → K) : leftSkewProd 1 f = f := by
  have h1 : (1 : X → K) = Function.const X 1 := rfl
  rw [h1, leftSkewProd_const_left, one_smul]

/-- Right distributivity of `leftSkewProd` over pointwise addition in the first argument. -/
lemma leftSkewProd_add_left (f g h : X → K) :
    leftSkewProd (f + g) h = leftSkewProd f h + leftSkewProd g h := by
  ext x
  by_cases hh : h x = 0 <;> simp [leftSkewProd_apply, hh, add_mul]

lemma leftSkewProd_neg_left (f h : X → K) :
    leftSkewProd (-f) h = -leftSkewProd f h := by
  ext x
  by_cases hh : h x = 0 <;> simp [leftSkewProd_apply, hh]

lemma leftSkewProd_sub_left (f g h : X → K) :
    leftSkewProd (f - g) h = leftSkewProd f h - leftSkewProd g h := by
  rw [sub_eq_add_neg, leftSkewProd_add_left, leftSkewProd_neg_left, ← sub_eq_add_neg]

lemma leftSkewProd_smul_left (a : K) (f g : X → K) :
    leftSkewProd (a • f) g = a • leftSkewProd f g := by
  ext x
  by_cases hg : g x = 0 <;> simp [leftSkewProd_apply, hg, mul_assoc]

/-- Associativity of the left skew product `leftSkewProd`. -/
lemma leftSkewProd_assoc (f g h : X → K) :
    leftSkewProd (leftSkewProd f g) h = leftSkewProd f (leftSkewProd g h) := by
  ext x
  by_cases hh : h x = 0
  · rw [leftSkewProd_of_eq_zero hh, leftSkewProd_of_eq_zero (leftSkewProd_of_eq_zero hh)]
  · rw [leftSkewProd_of_ne_zero hh]
    set uh : Kˣ := Units.mk0 (h x) hh
    have hgh_val : leftSkewProd g h x = g (uh • x) * h x := leftSkewProd_of_ne_zero hh
    by_cases hg : g (uh • x) = 0
    · have hgh0 : leftSkewProd g h x = 0 := by rw [hgh_val, hg, zero_mul]
      rw [leftSkewProd_of_eq_zero hg, zero_mul, leftSkewProd_of_eq_zero hgh0]
    · have hgh_ne : leftSkewProd g h x ≠ 0 := by
        rw [hgh_val]
        exact mul_ne_zero hg hh
      rw [leftSkewProd_of_ne_zero hg, leftSkewProd_of_ne_zero hgh_ne]
      have hu_eq : Units.mk0 (leftSkewProd g h x) hgh_ne = Units.mk0 (g (uh • x)) hg * uh := by
        ext
        exact hgh_val
      rw [hu_eq, mul_smul, hgh_val, mul_assoc]

end SkewProd

/-- Wrapper equipping functions `X → K` with the monoid structure given by `leftSkewProd` and unit
`1`. -/
@[ext]
structure SkewFuncMonoid (K X : Type*) where
  /-- Wrap a function `X → K` as an element of `SkewFuncMonoid K X`. -/
  ofFun ::
  /-- Underlying function `X → K` of an element of `SkewFuncMonoid K X`. -/
  toFun : X → K

namespace SkewFuncMonoid

section One

variable {K : Type*} [One K] {X : Type*}

/-- Multiplicative identity `1` on `SkewFuncMonoid K X`, given by the constant function `1`. -/
instance instOne : One (SkewFuncMonoid K X) where
  one := ⟨1⟩

@[simp, grind =]
lemma toFun_one : (1 : SkewFuncMonoid K X).toFun = 1 := rfl

end One

section Monoid

variable {K : Type*} [DivisionRing K] {X : Type*} [MulAction Kˣ X]

/-- Multiplication on `SkewFuncMonoid K X`, given by `leftSkewProd`. -/
instance instMul : Mul (SkewFuncMonoid K X) where
  mul f g := ⟨leftSkewProd f.toFun g.toFun⟩

@[simp, grind =]
lemma toFun_mul (f g : SkewFuncMonoid K X) :
    (f * g).toFun = leftSkewProd f.toFun g.toFun := rfl

/-- Monoid structure on `SkewFuncMonoid K X` induced by `leftSkewProd`. -/
instance instMonoid : Monoid (SkewFuncMonoid K X) where
  mul_assoc f g h := SkewFuncMonoid.ext (leftSkewProd_assoc f.toFun g.toFun h.toFun)
  one_mul f := SkewFuncMonoid.ext (leftSkewProd_one_left f.toFun)
  mul_one f := SkewFuncMonoid.ext (leftSkewProd_one_right f.toFun)

end Monoid

end SkewFuncMonoid

section IsSkewConvex

variable {K : Type*} [DivisionRing K] {X : Type*} [MulAction Kˣ X]

/-- A function `f : X → K` is skew-convex if left skew multiplication by `f` distributes over sums
of constant functions: `f ⋄ (a + b) = f ⋄ a + f ⋄ b` for all `a, b : K`. -/
def IsSkewConvex (f : X → K) : Prop :=
  ∀ a b : K,
    leftSkewProd f (Function.const X (a + b)) =
      leftSkewProd f (Function.const X a) + leftSkewProd f (Function.const X b)

lemma isSkewConvex_def (f : X → K) :
    IsSkewConvex f ↔
      ∀ a b : K,
        leftSkewProd f (Function.const X (a + b)) =
          leftSkewProd f (Function.const X a) + leftSkewProd f (Function.const X b) :=
  Iff.rfl

/-- Every constant function `X → K` is skew-convex. -/
lemma isSkewConvex_const (a : K) : IsSkewConvex (Function.const X a) := by
  intro b c
  rw [leftSkewProd_const_const, leftSkewProd_const_const, leftSkewProd_const_const, mul_add]
  rfl

@[simp]
lemma isSkewConvex_zero : IsSkewConvex (0 : X → K) :=
  isSkewConvex_const 0

@[simp]
lemma isSkewConvex_one : IsSkewConvex (1 : X → K) :=
  isSkewConvex_const 1

/-- Any function `f : X → K` invariant under the `Kˣ`-action on `X` is skew-convex. -/
theorem isSkewConvex_of_orbit_const {f : X → K} (hf : ∀ (u : Kˣ) (x : X), f (u • x) = f x) :
    IsSkewConvex f := by
  have hconst : ∀ (c : K) (x : X), leftSkewProd f (Function.const X c) x = f x * c := by
    intro c x
    by_cases hc : c = 0 <;> simp [leftSkewProd_apply, hc, hf]
  intro a b
  ext x
  simp only [Pi.add_apply, hconst, mul_add]

/-- Any function `f : X → K` that is constant on every `Kˣ`-orbit in `X` is skew-convex. -/
theorem isSkewConvex_of_const_on_orbits {f : X → K}
    (hf : ∀ x : X, ∀ y ∈ MulAction.orbit Kˣ x, f y = f x) :
    IsSkewConvex f :=
  isSkewConvex_of_orbit_const fun u x ↦ hf x (u • x) (MulAction.mem_orbit x u)

/-- Left skew multiplication by `h : X → K` distributes over pointwise addition of arbitrary
functions `X → K` if and only if `h` is skew-convex. -/
theorem leftSkewProd_add_right_iff_isSkewConvex {h : X → K} :
    (∀ f g : X → K, leftSkewProd h (f + g) = leftSkewProd h f + leftSkewProd h g) ↔
      IsSkewConvex h := by
  constructor
  · intro hdist a b
    exact hdist (Function.const X a) (Function.const X b)
  · intro hh f g
    ext x
    rw [leftSkewProd_apply_eq_const h (f + g) x, Pi.add_apply, Pi.add_apply,
      leftSkewProd_apply_eq_const h f x, leftSkewProd_apply_eq_const h g x]
    exact congrFun (hh (f x) (g x)) x

lemma IsSkewConvex.leftSkewProd_add_right {h : X → K} (hh : IsSkewConvex h) (f g : X → K) :
    leftSkewProd h (f + g) = leftSkewProd h f + leftSkewProd h g :=
  leftSkewProd_add_right_iff_isSkewConvex.mpr hh f g

lemma IsSkewConvex.leftSkewProd_neg_right {h : X → K} (hh : IsSkewConvex h) (f : X → K) :
    leftSkewProd h (-f) = -leftSkewProd h f := by
  apply eq_neg_of_add_eq_zero_right
  rw [← hh.leftSkewProd_add_right, add_neg_cancel, leftSkewProd_zero_right]

lemma IsSkewConvex.leftSkewProd_sub_right {h : X → K} (hh : IsSkewConvex h) (f g : X → K) :
    leftSkewProd h (f - g) = leftSkewProd h f - leftSkewProd h g := by
  rw [sub_eq_add_neg, hh.leftSkewProd_add_right, hh.leftSkewProd_neg_right, ← sub_eq_add_neg]

/-- A skew-convex function takes equal values at `(-a) • x` and `a • x` for every `a : Kˣ` and
`x : X`. -/
lemma IsSkewConvex.apply_neg_smul {f : X → K} (hf : IsSkewConvex f) (a : Kˣ) (x : X) :
    f ((-a) • x) = f (a • x) := by
  have hneg : leftSkewProd f (-Function.const X (a : K)) x =
      -leftSkewProd f (Function.const X (a : K)) x :=
    congrFun (hf.leftSkewProd_neg_right (Function.const X (a : K))) x
  have ha : (a : K) ≠ 0 := a.ne_zero
  have hpa : Function.const X (a : K) x ≠ 0 := ha
  have hna : (-Function.const X (a : K)) x ≠ 0 := by simp [ha]
  have hu_pos : Units.mk0 (Function.const X (a : K) x) hpa = a := by ext; rfl
  have hu_neg : Units.mk0 ((-Function.const X (a : K)) x) hna = -a := by ext; rfl
  rw [leftSkewProd_of_ne_zero hna, leftSkewProd_of_ne_zero hpa, hu_pos, hu_neg] at hneg
  simp only [Pi.neg_apply, Function.const_apply, mul_neg, neg_inj] at hneg
  exact mul_right_cancel₀ ha hneg

lemma IsSkewConvex.add {f g : X → K} (hf : IsSkewConvex f) (hg : IsSkewConvex g) :
    IsSkewConvex (f + g) := by
  intro a b
  rw [leftSkewProd_add_left, leftSkewProd_add_left, leftSkewProd_add_left, hf a b, hg a b]
  exact add_add_add_comm _ _ _ _

lemma IsSkewConvex.neg {f : X → K} (hf : IsSkewConvex f) : IsSkewConvex (-f) := by
  intro a b
  rw [leftSkewProd_neg_left, leftSkewProd_neg_left, leftSkewProd_neg_left, hf a b, neg_add]

lemma IsSkewConvex.sub {f g : X → K} (hf : IsSkewConvex f) (hg : IsSkewConvex g) :
    IsSkewConvex (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma IsSkewConvex.leftSkewProd {f g : X → K} (hf : IsSkewConvex f) (hg : IsSkewConvex g) :
    IsSkewConvex (SkewConvex.leftSkewProd f g) := by
  rw [← leftSkewProd_add_right_iff_isSkewConvex]
  intro h₁ h₂
  rw [leftSkewProd_assoc, hg.leftSkewProd_add_right, hf.leftSkewProd_add_right,
    ← leftSkewProd_assoc, ← leftSkewProd_assoc]

lemma IsSkewConvex.smul {f : X → K} (a : K) (hf : IsSkewConvex f) : IsSkewConvex (a • f) := by
  rw [← leftSkewProd_const_left]
  exact (isSkewConvex_const a).leftSkewProd hf

end IsSkewConvex

/-- The ring `𝒮(X)` of skew-convex functions `X → K` for a division ring `K` with a left action of
`Kˣ` on `X`, equipped with pointwise addition and the left skew product. -/
structure SkewConvexRing (K X : Type*) [DivisionRing K] [MulAction Kˣ X] where
  /-- Underlying function `X → K` of a skew-convex function. -/
  toFun : X → K
  /-- Skew-convexity of the underlying function. -/
  isSkewConvex' : IsSkewConvex toFun

namespace SkewConvexRing

section Ring

variable {K : Type*} [DivisionRing K] {X : Type*} [MulAction Kˣ X]

/-- Function coercion from `SkewConvexRing K X` to `X → K`. -/
instance instDFunLike : DFunLike (SkewConvexRing K X) X fun _ ↦ K where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
lemma coe_mk (f : X → K) (hf : IsSkewConvex f) :
    ((⟨f, hf⟩ : SkewConvexRing K X) : X → K) = f :=
  rfl

@[simp, grind =]
lemma mk_apply (f : X → K) (hf : IsSkewConvex f) (x : X) :
    (⟨f, hf⟩ : SkewConvexRing K X) x = f x :=
  rfl

/-- Every element of `SkewConvexRing K X` is skew-convex as a function `X → K`. -/
lemma isSkewConvex (f : SkewConvexRing K X) : IsSkewConvex (f : X → K) :=
  f.isSkewConvex'

@[ext]
theorem ext {f g : SkewConvexRing K X} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Zero element of `SkewConvexRing K X`. -/
instance instZero : Zero (SkewConvexRing K X) where
  zero := ⟨0, isSkewConvex_zero⟩

/-- Multiplicative identity of `SkewConvexRing K X`, given by the constant function `1`. -/
instance instOne : One (SkewConvexRing K X) where
  one := ⟨1, isSkewConvex_one⟩

/-- Pointwise addition on `SkewConvexRing K X`. -/
instance instAdd : Add (SkewConvexRing K X) where
  add f g := ⟨f + g, f.isSkewConvex.add g.isSkewConvex⟩

/-- Pointwise negation on `SkewConvexRing K X`. -/
instance instNeg : Neg (SkewConvexRing K X) where
  neg f := ⟨-f, f.isSkewConvex.neg⟩

/-- Pointwise subtraction on `SkewConvexRing K X`. -/
instance instSub : Sub (SkewConvexRing K X) where
  sub f g := ⟨f - g, f.isSkewConvex.sub g.isSkewConvex⟩

/-- Multiplication on `SkewConvexRing K X`, given by `leftSkewProd`. -/
instance instMul : Mul (SkewConvexRing K X) where
  mul f g := ⟨leftSkewProd f g, f.isSkewConvex.leftSkewProd g.isSkewConvex⟩

/-- Natural-number scalar multiplication on `SkewConvexRing K X`. -/
instance instSMulNat : SMul ℕ (SkewConvexRing K X) where
  smul n f := ⟨(n : K) • (f : X → K), f.isSkewConvex.smul (n : K)⟩

/-- Integer scalar multiplication on `SkewConvexRing K X`. -/
instance instSMulInt : SMul ℤ (SkewConvexRing K X) where
  smul z f := ⟨(z : K) • (f : X → K), f.isSkewConvex.smul (z : K)⟩

/-- Natural-number cast into `SkewConvexRing K X`. -/
instance instNatCast : NatCast (SkewConvexRing K X) where
  natCast n := ⟨Function.const X (n : K), isSkewConvex_const (n : K)⟩

/-- Integer cast into `SkewConvexRing K X`. -/
instance instIntCast : IntCast (SkewConvexRing K X) where
  intCast z := ⟨Function.const X (z : K), isSkewConvex_const (z : K)⟩

@[simp, grind =]
lemma zero_apply (x : X) : (0 : SkewConvexRing K X) x = 0 := rfl

@[simp, grind =]
lemma one_apply (x : X) : (1 : SkewConvexRing K X) x = 1 := rfl

@[simp, grind =]
lemma add_apply (f g : SkewConvexRing K X) (x : X) : (f + g) x = f x + g x := rfl

@[simp, grind =]
lemma neg_apply (f : SkewConvexRing K X) (x : X) : (-f) x = -f x := rfl

@[simp, grind =]
lemma sub_apply (f g : SkewConvexRing K X) (x : X) : (f - g) x = f x - g x := rfl

@[simp, grind =]
lemma mul_apply (f g : SkewConvexRing K X) (x : X) : (f * g) x = leftSkewProd f g x := rfl

lemma coe_zero : ((0 : SkewConvexRing K X) : X → K) = 0 := rfl

lemma coe_one : ((1 : SkewConvexRing K X) : X → K) = 1 := rfl

lemma coe_add (f g : SkewConvexRing K X) : ((f + g : SkewConvexRing K X) : X → K) = f + g := rfl

lemma coe_neg (f : SkewConvexRing K X) : ((-f : SkewConvexRing K X) : X → K) = -f := rfl

lemma coe_sub (f g : SkewConvexRing K X) : ((f - g : SkewConvexRing K X) : X → K) = f - g := rfl

lemma coe_mul (f g : SkewConvexRing K X) :
    ((f * g : SkewConvexRing K X) : X → K) = leftSkewProd f g :=
  rfl

/-- Ring structure on `SkewConvexRing K X` under pointwise addition and the left skew product. -/
instance instRing : Ring (SkewConvexRing K X) where
  add_assoc f g h := ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x ↦ zero_add (f x)
  add_zero f := ext fun x ↦ add_zero (f x)
  nsmul n f := n • f
  nsmul_zero f := ext fun x ↦ by change ((0 : ℕ) : K) * f x = 0; simp
  nsmul_succ n f := ext fun x ↦ by
    change ((n + 1 : ℕ) : K) * f x = (n : K) * f x + f x
    push_cast
    exact add_one_mul (n : K) (f x)
  zsmul z f := z • f
  zsmul_zero' f := ext fun x ↦ by change ((0 : ℤ) : K) * f x = 0; simp
  zsmul_succ' n f := ext fun x ↦ by
    change ((Nat.succ n : ℤ) : K) * f x = ((n : ℤ) : K) * f x + f x
    push_cast
    exact add_one_mul (n : K) (f x)
  zsmul_neg' n f := ext fun x ↦ by
    change (Int.negSucc n : K) * f x = -((((n + 1 : ℕ) : ℤ) : K) * f x)
    push_cast
    rw [neg_mul]
  neg_add_cancel f := ext fun x ↦ neg_add_cancel (f x)
  add_comm f g := ext fun x ↦ add_comm (f x) (g x)
  sub_eq_add_neg f g := ext fun x ↦ sub_eq_add_neg (f x) (g x)
  mul_assoc f g h := ext fun x ↦ congrFun (leftSkewProd_assoc f g h) x
  one_mul f := ext fun x ↦ congrFun (leftSkewProd_one_left f) x
  mul_one f := ext fun x ↦ congrFun (leftSkewProd_one_right f) x
  zero_mul f := ext fun x ↦ congrFun (leftSkewProd_zero_left f) x
  mul_zero f := ext fun x ↦ congrFun (leftSkewProd_zero_right f) x
  left_distrib f g h := ext fun x ↦ congrFun (f.isSkewConvex.leftSkewProd_add_right g h) x
  right_distrib f g h := ext fun x ↦ congrFun (leftSkewProd_add_left f g h) x
  natCast n := n
  natCast_zero := ext fun _ ↦ Nat.cast_zero
  natCast_succ n := ext fun _ ↦ Nat.cast_succ n
  intCast z := z
  intCast_ofNat n := ext fun _ ↦ Int.cast_natCast n
  intCast_negSucc n := ext fun _ ↦ Int.cast_negSucc n

end Ring

end SkewConvexRing

section ConstAndTrivial

variable {K : Type*} [DivisionRing K] {X : Type*} [MulAction Kˣ X]

/-- Ring homomorphism `K →+* SkewConvexRing K X` embedding `K` as constant functions on `X`. -/
def constRingHom : K →+* SkewConvexRing K X where
  toFun a := ⟨Function.const X a, isSkewConvex_const a⟩
  map_one' := SkewConvexRing.ext fun _ ↦ rfl
  map_mul' a b := SkewConvexRing.ext fun x ↦ (congrFun (leftSkewProd_const_const a b) x).symm
  map_zero' := SkewConvexRing.ext fun _ ↦ rfl
  map_add' _ _ := SkewConvexRing.ext fun _ ↦ rfl

@[simp, grind =]
lemma constRingHom_apply (a : K) (x : X) : constRingHom a x = a :=
  rfl

lemma coe_constRingHom (a : K) :
    ((constRingHom a : SkewConvexRing K X) : X → K) = Function.const X a :=
  rfl

/-- When `X` is nonempty, the constant-function ring homomorphism `K →+* SkewConvexRing K X` is
injective, realizing `K` as a subring of `SkewConvexRing K X`. -/
theorem constRingHom_injective [Nonempty X] :
    Function.Injective (constRingHom (K := K) (X := X)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro a b hab
  exact DFunLike.congr_fun hab x

/-- When `X` is nonempty, `SkewConvexRing K X` is a nontrivial ring. -/
instance instNontrivial [Nonempty X] : Nontrivial (SkewConvexRing K X) :=
  (constRingHom_injective (K := K) (X := X)).nontrivial

/-- Sharpness of `[Nonempty X]` in `constRingHom_injective`: when `X` is empty, `SkewConvexRing K X`
is a subsingleton while `0 ≠ 1` in `K`, so `constRingHom` is not injective. -/
theorem not_injective_constRingHom_of_isEmpty [IsEmpty X] :
    ¬ Function.Injective (constRingHom (K := K) (X := X)) := fun hinj ↦
  zero_ne_one (hinj (SkewConvexRing.ext fun x ↦ IsEmpty.elim ‹IsEmpty X› x))

/-- The constant-function ring homomorphism `K →+* SkewConvexRing K X` is injective if and only if
`X` is nonempty. -/
theorem constRingHom_injective_iff :
    Function.Injective (constRingHom (K := K) (X := X)) ↔ Nonempty X :=
  ⟨fun hinj ↦ Classical.byContradiction fun hne ↦
    have : IsEmpty X := not_nonempty_iff.mp hne
    not_injective_constRingHom_of_isEmpty hinj,
   fun ⟨x⟩ _ _ hab ↦ DFunLike.congr_fun hab x⟩

/-- When `Kˣ` acts trivially on `X`, the ring `SkewConvexRing K X` of skew-convex functions is
canonically isomorphic to the full function ring `X → K` with pointwise operations. -/
def skewConvexRingEquivPiOfTrivial (htriv : ∀ (u : Kˣ) (x : X), u • x = x) :
    SkewConvexRing K X ≃+* (X → K) where
  toFun f := f
  invFun f := ⟨f, isSkewConvex_of_orbit_const fun u x ↦ congrArg f (htriv u x)⟩
  left_inv f := SkewConvexRing.ext fun _ ↦ rfl
  right_inv _ := rfl
  map_mul' f g := by
    ext x
    by_cases hg : g x = 0 <;> simp [SkewConvexRing.mul_apply, leftSkewProd_apply, hg, htriv]
  map_add' _ _ := rfl

@[simp, grind =]
lemma skewConvexRingEquivPiOfTrivial_apply (htriv : ∀ (u : Kˣ) (x : X), u • x = x)
    (f : SkewConvexRing K X) (x : X) :
    skewConvexRingEquivPiOfTrivial htriv f x = f x :=
  rfl

@[simp, grind =]
lemma skewConvexRingEquivPiOfTrivial_symm_apply (htriv : ∀ (u : Kˣ) (x : X), u • x = x)
    (f : X → K) (x : X) :
    (skewConvexRingEquivPiOfTrivial htriv).symm f x = f x :=
  rfl

end ConstAndTrivial

section RegularAction

variable {K : Type*} [DivisionRing K]

/-- Auxiliary map `K → K` associated to `f : Kˣ → K`, sending `0` to `0` and `a ≠ 0` to
`f (Units.mk0 a ha) * a`. -/
private def unitsAssocFun (f : Kˣ → K) (a : K) : K :=
  @dite _ (a = 0) (Classical.propDecidable _) (fun _ ↦ 0) (fun ha ↦ f (Units.mk0 a ha) * a)

private lemma unitsAssocFun_zero (f : Kˣ → K) : unitsAssocFun f 0 = 0 := by
  simp [unitsAssocFun]

private lemma unitsAssocFun_coe_unit (f : Kˣ → K) (x : Kˣ) :
    unitsAssocFun f (x : K) = f x * (x : K) := by
  have hx : (x : K) ≠ 0 := x.ne_zero
  have hu : Units.mk0 (x : K) hx = x := by ext; rfl
  simp [unitsAssocFun, hu]

private lemma leftSkewProd_const_units_apply (f : Kˣ → K) (a : K) (x : Kˣ) :
    leftSkewProd f (Function.const Kˣ a) x = unitsAssocFun f (a * (x : K)) * (↑x⁻¹ : K) := by
  by_cases ha : a = 0
  · simp [leftSkewProd_apply, ha, unitsAssocFun_zero]
  · have hca : Function.const Kˣ a x ≠ 0 := ha
    rw [leftSkewProd_of_ne_zero hca]
    have hax : Units.mk0 (Function.const Kˣ a x) hca • x = Units.mk0 a ha * x := rfl
    have hcoe : ((Units.mk0 a ha * x : Kˣ) : K) = a * (x : K) := rfl
    rw [hax, ← hcoe, unitsAssocFun_coe_unit]
    simp [Function.const_apply, hcoe, mul_assoc]

private lemma leftSkewProd_const_units_one (f : Kˣ → K) (a : K) :
    leftSkewProd f (Function.const Kˣ a) 1 = unitsAssocFun f a := by
  simpa using leftSkewProd_const_units_apply f a 1

/-- Under the left regular action of `Kˣ` on itself, a function `f : Kˣ → K` is skew-convex if and
only if there exists a unique additive endomorphism `φ : K →+ K` such that
`f x = φ (x : K) * (↑x⁻¹ : K)` for all `x : Kˣ`. -/
theorem isSkewConvex_units_iff_existsUnique (f : Kˣ → K) :
    IsSkewConvex f ↔ ∃! φ : K →+ K, ∀ x : Kˣ, f x = φ (x : K) * (↑x⁻¹ : K) := by
  constructor
  · intro hf
    let φ : K →+ K := AddMonoidHom.mk' (unitsAssocFun f) fun a b ↦ by
      rw [← leftSkewProd_const_units_one, ← leftSkewProd_const_units_one,
        ← leftSkewProd_const_units_one]
      exact congrFun (hf a b) 1
    refine ⟨φ, fun x ↦ ?_, fun ψ hψ ↦ ?_⟩
    · change f x = unitsAssocFun f (x : K) * (↑x⁻¹ : K)
      rw [unitsAssocFun_coe_unit, mul_assoc, Units.mul_inv, mul_one]
    · ext a
      by_cases ha : a = 0
      · subst ha
        simp [φ, unitsAssocFun_zero]
      · let x : Kˣ := Units.mk0 a ha
        have hx : (x : K) = a := rfl
        have hfx : f x = ψ (x : K) * (↑x⁻¹ : K) := hψ x
        calc
          ψ a = ψ (x : K) * (↑x⁻¹ : K) * (x : K) := by
            rw [mul_assoc, Units.inv_mul, mul_one, hx]
          _ = f x * (x : K) := by rw [← hfx]
          _ = φ a := by
            change f x * (x : K) = unitsAssocFun f a
            rw [← hx, unitsAssocFun_coe_unit]
  · rintro ⟨φ, hφ, -⟩
    have hφ_eq : ∀ a : K, unitsAssocFun f a = φ a := by
      intro a
      by_cases ha : a = 0
      · subst ha
        simp [unitsAssocFun_zero]
      · let x : Kˣ := Units.mk0 a ha
        have hx : (x : K) = a := rfl
        rw [← hx, unitsAssocFun_coe_unit, hφ x, mul_assoc, Units.inv_mul, mul_one]
    intro a b
    ext x
    simp only [Pi.add_apply, leftSkewProd_const_units_apply, hφ_eq, add_mul, map_add]

/-- Under the left regular action of `Kˣ` on itself, a function `f : Kˣ → K` is skew-convex if and
only if there exists an additive endomorphism `φ : K →+ K` such that
`f x = φ (x : K) * (↑x⁻¹ : K)` for all `x : Kˣ`. -/
theorem isSkewConvex_units_iff (f : Kˣ → K) :
    IsSkewConvex f ↔ ∃ φ : K →+ K, ∀ x : Kˣ, f x = φ (x : K) * (↑x⁻¹ : K) := by
  constructor
  · intro hf
    obtain ⟨φ, hφ, -⟩ := (isSkewConvex_units_iff_existsUnique f).mp hf
    exact ⟨φ, hφ⟩
  · rintro ⟨φ, hφ⟩
    have hφ_eq : ∀ a : K, unitsAssocFun f a = φ a := by
      intro a
      by_cases ha : a = 0
      · subst ha
        simp [unitsAssocFun_zero]
      · let x : Kˣ := Units.mk0 a ha
        have hx : (x : K) = a := rfl
        rw [← hx, unitsAssocFun_coe_unit, hφ x, mul_assoc, Units.inv_mul, mul_one]
    intro a b
    ext x
    simp only [Pi.add_apply, leftSkewProd_const_units_apply, hφ_eq, add_mul, map_add]

/-- Ring isomorphism between the skew-convex function ring `SkewConvexRing K Kˣ` (for the left
regular action of `Kˣ` on `Kˣ`) and the additive endomorphism ring `AddMonoid.End K`. -/
def skewConvexRingUnitsEquivAddEnd : SkewConvexRing K Kˣ ≃+* AddMonoid.End K where
  toFun f := AddMonoidHom.mk' (fun a ↦ leftSkewProd f (Function.const Kˣ a) 1) fun a b ↦
    congrFun (f.isSkewConvex a b) 1
  invFun φ := ⟨fun x : Kˣ ↦ φ (x : K) * (↑x⁻¹ : K),
    (isSkewConvex_units_iff _).mpr ⟨(φ : K →+ K), fun _ ↦ rfl⟩⟩
  left_inv f := by
    ext x
    change leftSkewProd f (Function.const Kˣ (x : K)) 1 * (↑x⁻¹ : K) = f x
    rw [leftSkewProd_const_units_one, unitsAssocFun_coe_unit, mul_assoc, Units.mul_inv, mul_one]
  right_inv φ := by
    ext a
    change leftSkewProd (fun x : Kˣ ↦ φ (x : K) * (↑x⁻¹ : K)) (Function.const Kˣ a) 1 = φ a
    rw [leftSkewProd_const_units_one]
    by_cases ha : a = 0
    · subst ha
      simp [unitsAssocFun_zero]
    · let x : Kˣ := Units.mk0 a ha
      have hx : (x : K) = a := rfl
      rw [← hx, unitsAssocFun_coe_unit, mul_assoc, Units.inv_mul, mul_one]
  map_mul' f g := by
    ext a
    change leftSkewProd (leftSkewProd f g) (Function.const Kˣ a) 1 =
      leftSkewProd f (Function.const Kˣ (leftSkewProd g (Function.const Kˣ a) 1)) 1
    rw [leftSkewProd_assoc, leftSkewProd_apply_eq_const]
  map_add' f g := by
    ext a
    exact congrFun (leftSkewProd_add_left f g (Function.const Kˣ a)) 1

@[simp, grind =]
lemma skewConvexRingUnitsEquivAddEnd_apply_coe_unit (f : SkewConvexRing K Kˣ) (x : Kˣ) :
    skewConvexRingUnitsEquivAddEnd f (x : K) = f x * (x : K) :=
  (leftSkewProd_const_units_one f (x : K)).trans (unitsAssocFun_coe_unit f x)

@[simp, grind =]
lemma skewConvexRingUnitsEquivAddEnd_symm_apply (φ : AddMonoid.End K) (x : Kˣ) :
    skewConvexRingUnitsEquivAddEnd.symm φ x = φ (x : K) * (↑x⁻¹ : K) :=
  rfl

end RegularAction

end SkewConvex

end Papers.arxiv_2308_12402

end
