module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Yuji
Kobayashi and Sin-Ei Takahasi, "Multipliers and weak multipliers of algebras", arXiv:2301.03735
(v1), https://arxiv.org/abs/2301.03735v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_03735/README.md. -/

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Opposites
public import PaperLib.Algebra.NonAssoc.Admissible.JordanAdmissible
public import PaperLib.Topology.ContinuousMap.Ideals.Basic

/-!
# Multipliers, Weak Multipliers, Subalgebras, and Transport

This module formalizes Section 2 (Propositions 2.1 and 2.2) of Yuji Kobayashi and Sin-Ei Takahasi,
*Multipliers and weak multipliers of algebras* (`arXiv:2301.03735v1`):

1. **Function-space carrier `FunMap A`**: the space $A^A$ of all maps $A \to A$ with pointwise
   addition and scalar multiplication and composition as multiplication.
2. **Multipliers and weak multipliers**:
   - `IsWeakMultiplier`, `IsMultiplier` on arbitrary (possibly non-unital, non-associative)
     algebras over a field (or commutative ring) $K$.
   - `weakMultiplierSubmodule` ($M'(A)$), `multiplierSubmodule` ($M(A)$),
     `linearWeakMultiplierSubmodule` ($LM'(A)$), `linearMultiplierSubalgebra` ($LM(A)$),
     with Jordan-subalgebra closure under the anticommutator $T \circ S = TS + ST$
     (`linearWeakMultiplierJordanSubalgebra`) and normalized symmetrized Jordan product
     $(TS + ST)/2$ when `2` is invertible (`linearWeakMultiplierNormSymSubalgebra`).
3. **Opposite algebra invariance (Proposition 2.2)**: `isWeakMultiplier_mulOpposite_iff`,
   `isMultiplier_mulOpposite_iff`, and bundled equivalences `linearMultiplierMulOppositeEquiv`,
   `linearWeakMultiplierMulOppositeEquiv` ($M'(A^{\mathrm{op}}) = M'(A)$ and
   $M(A^{\mathrm{op}}) = M(A)$).
4. **Isomorphism transport**: `conjMap`, `conjLinearMultiplierEquiv`, and
   `conjLinearWeakMultiplierEquiv`.

## Main declarations

- `Papers.arxiv_2301_03735.FunMap`, `Papers.arxiv_2301_03735.IsWeakMultiplier`,
  `Papers.arxiv_2301_03735.IsMultiplier`
- `Papers.arxiv_2301_03735.multiplierSubmodule`,
  `Papers.arxiv_2301_03735.weakMultiplierSubmodule`,
  `Papers.arxiv_2301_03735.linearMultiplierSubalgebra`,
  `Papers.arxiv_2301_03735.linearWeakMultiplierSubmodule`,
  `Papers.arxiv_2301_03735.linearWeakMultiplierJordanSubalgebra`,
  `Papers.arxiv_2301_03735.linearWeakMultiplierNormSymSubalgebra`
- `Papers.arxiv_2301_03735.isWeakMultiplier_mulOpposite_iff`,
  `Papers.arxiv_2301_03735.isMultiplier_mulOpposite_iff`,
  `Papers.arxiv_2301_03735.linearMultiplierMulOppositeEquiv`,
  `Papers.arxiv_2301_03735.linearWeakMultiplierMulOppositeEquiv`
- `Papers.arxiv_2301_03735.conjMap`,
  `Papers.arxiv_2301_03735.conjLinearMultiplierEquiv`,
  `Papers.arxiv_2301_03735.conjLinearWeakMultiplierEquiv`

## Source correspondence

- `main.tex` (`arXiv:2301.03735v1`):
  - Section 2, Proposition 2.1: `multiplierSubmodule`, `weakMultiplierSubmodule`,
    `one_mem_multiplierSubmodule`, `mul_mem_multiplierSubmodule`,
    `one_mem_weakMultiplierSubmodule`, `jordanMul_mem_weakMultiplierSubmodule`,
    `linearMultiplierSubalgebra`, `linearWeakMultiplierJordanSubalgebra`,
    `linearWeakMultiplierNormSymSubalgebra`
  - Section 2, Proposition 2.2: `isWeakMultiplier_mulOpposite_iff`, `isMultiplier_mulOpposite_iff`,
    `linearMultiplierMulOppositeEquiv`, `linearWeakMultiplierMulOppositeEquiv`

## Formalization Notes

Proposition 2.1 states that $A^A$ is an associative algebra over $K$ with pointwise addition and
composition and that $M(A)$ and $M'(A)$ are a unital subalgebra and a Jordan subalgebra of $A^A$;
on nonlinear maps composition is only right-distributive over pointwise addition and $M'(A)$ does
not satisfy the Jordan identity in general (disproved in `Annihilators.lean`; see
`README.md#formalization-notes`).
-/

@[expose] public section

open PaperLib
open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2301_03735

/-! ### 1. Composition structure on arbitrary maps `A → A` -/

/-- The type of all mappings $T : A \to A$, equipped with pointwise addition and scalar action and
composition $(T \cdot U)(x) = T(U(x))$. This models $A^A$ from Section 2 of the paper. -/
structure FunMap (A : Type*) where
  /-- The underlying function $A \to A$. -/
  toFun : A → A

namespace FunMap

variable {K A : Type*}

/-- Function coercion for `FunMap A`. -/
instance : FunLike (FunMap A) A A where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `FunMap A`. -/
@[ext]
theorem ext {f g : FunMap A} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem mk_apply (f : A → A) (x : A) : (⟨f⟩ : FunMap A) x = f x := rfl

/-- Zero map in `FunMap A`. -/
instance [Zero A] : Zero (FunMap A) := ⟨⟨0⟩⟩
/-- Pointwise addition in `FunMap A`. -/
instance [Add A] : Add (FunMap A) := ⟨fun f g ↦ ⟨fun x ↦ f x + g x⟩⟩
/-- Pointwise negation in `FunMap A`. -/
instance [Neg A] : Neg (FunMap A) := ⟨fun f ↦ ⟨fun x ↦ -f x⟩⟩
/-- Pointwise subtraction in `FunMap A`. -/
instance [Sub A] : Sub (FunMap A) := ⟨fun f g ↦ ⟨fun x ↦ f x - g x⟩⟩
/-- Pointwise scalar multiplication in `FunMap A`. -/
instance [SMul K A] : SMul K (FunMap A) := ⟨fun c f ↦ ⟨fun x ↦ c • f x⟩⟩
/-- Identity map as multiplicative unit in `FunMap A`. -/
instance : One (FunMap A) := ⟨⟨id⟩⟩
/-- Composition as multiplication in `FunMap A`. -/
instance : Mul (FunMap A) := ⟨fun f g ↦ ⟨fun x ↦ f (g x)⟩⟩

@[simp, grind =] theorem zero_apply [Zero A] (x : A) : (0 : FunMap A) x = 0 := rfl
@[simp, grind =] theorem add_apply [Add A] (f g : FunMap A) (x : A) :
    (f + g) x = f x + g x := rfl
@[simp, grind =] theorem neg_apply [Neg A] (f : FunMap A) (x : A) : (-f) x = -f x := rfl
@[simp, grind =] theorem sub_apply [Sub A] (f g : FunMap A) (x : A) :
    (f - g) x = f x - g x := rfl
@[simp, grind =] theorem smul_apply [SMul K A] (c : K) (f : FunMap A) (x : A) :
    (c • f) x = c • f x := rfl
@[simp, grind =] theorem one_apply (x : A) : (1 : FunMap A) x = x := rfl
@[simp, grind =] theorem mul_apply (f g : FunMap A) (x : A) : (f * g) x = f (g x) := rfl

/-- Pointwise additive commutative group structure on `FunMap A`. -/
instance [AddCommGroup A] : AddCommGroup (FunMap A) where
  add_assoc f g h := ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x ↦ zero_add (f x)
  add_zero f := ext fun x ↦ add_zero (f x)
  nsmul n f := ⟨fun x ↦ n • f x⟩
  nsmul_zero f := ext fun x ↦ zero_nsmul (f x)
  nsmul_succ n f := ext fun x ↦ succ_nsmul (f x) n
  zsmul z f := ⟨fun x ↦ z • f x⟩
  zsmul_zero' f := ext fun x ↦ zero_zsmul (f x)
  zsmul_succ' n f := ext fun x ↦ by
    change ((n.succ : ℤ) • f x) = (n : ℤ) • f x + f x
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n f := ext fun x ↦ by
    change (Int.negSucc n • f x) = -(((n + 1 : ℕ) : ℤ) • f x)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel f := ext fun x ↦ neg_add_cancel (f x)
  add_comm f g := ext fun x ↦ add_comm (f x) (g x)
  sub_eq_add_neg f g := ext fun x ↦ sub_eq_add_neg (f x) (g x)

/-- Pointwise `K`-module structure on `FunMap A`. -/
instance [Semiring K] [AddCommGroup A] [Module K A] : Module K (FunMap A) where
  one_smul f := ext fun x ↦ one_smul K (f x)
  mul_smul c d f := ext fun x ↦ mul_smul c d (f x)
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c f g := ext fun x ↦ smul_add c (f x) (g x)
  add_smul c d f := ext fun x ↦ add_smul c d (f x)
  zero_smul f := ext fun x ↦ zero_smul K (f x)

/-- Composition monoid structure on `FunMap A`. -/
instance : Monoid (FunMap A) where
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- Composition in `FunMap A` distributes over pointwise addition on the right unconditionally. -/
theorem right_distrib [Add A] (f g h : FunMap A) : (f + g) * h = f * h + g * h := rfl

/-- Zero composed on the left with any map is zero. -/
theorem zero_mul [Zero A] (f : FunMap A) : (0 : FunMap A) * f = 0 := rfl

/-- Scalar multiplication commutes on the left with composition in `FunMap A` unconditionally. -/
theorem smul_mul [SMul K A] (c : K) (f g : FunMap A) : (c • f) * g = c • (f * g) := rfl

/-- The Jordan anticommutator product $T \circ S = TS + ST$ on `FunMap A`. -/
def jordanMul [Add A] (f g : FunMap A) : FunMap A := f * g + g * f

/-- Definitional unfolding of `FunMap.jordanMul`. -/
theorem jordanMul_def [Add A] (f g : FunMap A) : jordanMul f g = f * g + g * f := rfl

@[simp, grind =]
theorem jordanMul_apply [Add A] (f g : FunMap A) (x : A) :
    jordanMul f g x = f (g x) + g (f x) := rfl

/-- Inclusion of linear endomorphisms `Module.End K A` into `FunMap A`. -/
def ofLinearMap [Semiring K] [AddCommGroup A] [Module K A] (f : Module.End K A) : FunMap A :=
  ⟨f⟩

@[simp, grind =]
theorem ofLinearMap_apply [Semiring K] [AddCommGroup A] [Module K A]
    (f : Module.End K A) (x : A) : ofLinearMap f x = f x := rfl

@[simp]
theorem ofLinearMap_zero [Semiring K] [AddCommGroup A] [Module K A] :
    ofLinearMap (0 : Module.End K A) = 0 := rfl

@[simp]
theorem ofLinearMap_one [Semiring K] [AddCommGroup A] [Module K A] :
    ofLinearMap (1 : Module.End K A) = 1 := rfl

@[simp]
theorem ofLinearMap_add [Semiring K] [AddCommGroup A] [Module K A]
    (f g : Module.End K A) : ofLinearMap (f + g) = ofLinearMap f + ofLinearMap g := rfl

@[simp]
theorem ofLinearMap_smul [CommSemiring K] [AddCommGroup A] [Module K A]
    (c : K) (f : Module.End K A) : ofLinearMap (c • f) = c • ofLinearMap f := rfl

@[simp]
theorem ofLinearMap_mul [Semiring K] [AddCommGroup A] [Module K A]
    (f g : Module.End K A) : ofLinearMap (f * g) = ofLinearMap f * ofLinearMap g := rfl

/-- `FunMap.ofLinearMap` is injective. -/
theorem ofLinearMap_injective [Semiring K] [AddCommGroup A] [Module K A] :
    Function.Injective (ofLinearMap (K := K) (A := A)) := fun _ _ h ↦
  LinearMap.ext fun x ↦ DFunLike.congr_fun h x

end FunMap

/-! ### 2. Multipliers and weak multipliers (Section 2) -/

section BasicDefs

variable {A : Type*}

/-- A mapping $T : A \to A$ is a *weak multiplier* of $A$ if $x \cdot T(y) = T(x) \cdot y$ for all
$x, y \in A$. -/
def IsWeakMultiplier [Mul A] (T : A → A) : Prop :=
  ∀ x y : A, x * T y = T x * y

/-- Definitional unfolding of `IsWeakMultiplier`. -/
theorem isWeakMultiplier_def [Mul A] (T : A → A) :
    IsWeakMultiplier T = ∀ x y : A, x * T y = T x * y := rfl

@[simp, grind =]
theorem isWeakMultiplier_iff [Mul A] (T : A → A) :
    IsWeakMultiplier T ↔ ∀ x y : A, x * T y = T x * y := Iff.rfl

/-- A mapping $T : A \to A$ is a *multiplier* of $A$ if $x \cdot T(y) = T(xy) = T(x) \cdot y$ for
all $x, y \in A$. -/
def IsMultiplier [Mul A] (T : A → A) : Prop :=
  ∀ x y : A, x * T y = T (x * y) ∧ T (x * y) = T x * y

/-- Definitional unfolding of `IsMultiplier`. -/
theorem isMultiplier_def [Mul A] (T : A → A) :
    IsMultiplier T = ∀ x y : A, x * T y = T (x * y) ∧ T (x * y) = T x * y := rfl

@[simp, grind =]
theorem isMultiplier_iff [Mul A] (T : A → A) :
    IsMultiplier T ↔ ∀ x y : A, x * T y = T (x * y) ∧ T (x * y) = T x * y := Iff.rfl

/-- Every multiplier is a weak multiplier. -/
theorem IsMultiplier.isWeakMultiplier [Mul A] {T : A → A} (hT : IsMultiplier T) :
    IsWeakMultiplier T := fun x y ↦ (hT x y).1.trans (hT x y).2

/-- A weak multiplier $T$ is a multiplier iff $T(xy) = x T(y)$ for all $x, y \in A$. -/
theorem isMultiplier_iff_isWeakMultiplier_and_map_mul [Mul A] {T : A → A} :
    IsMultiplier T ↔ IsWeakMultiplier T ∧ ∀ x y : A, T (x * y) = x * T y := by
  constructor
  · intro hT
    exact ⟨hT.isWeakMultiplier, fun x y ↦ (hT x y).1.symm⟩
  · rintro ⟨hw, hm⟩ x y
    exact ⟨(hm x y).symm, (hm x y).trans (hw x y)⟩

/-- The set $M'(A)$ of all weak multipliers of $A$ inside `FunMap A`. -/
def weakMultiplierSet [Mul A] : Set (FunMap A) :=
  {T | IsWeakMultiplier T}

/-- Definitional unfolding of `weakMultiplierSet`. -/
theorem weakMultiplierSet_def [Mul A] :
    weakMultiplierSet (A := A) = {T : FunMap A | IsWeakMultiplier T} := rfl

@[simp, grind =]
theorem mem_weakMultiplierSet [Mul A] {T : FunMap A} :
    T ∈ weakMultiplierSet ↔ IsWeakMultiplier T := Iff.rfl

/-- The set $M(A)$ of all multipliers of $A$ inside `FunMap A`. -/
def multiplierSet [Mul A] : Set (FunMap A) :=
  {T | IsMultiplier T}

/-- Definitional unfolding of `multiplierSet`. -/
theorem multiplierSet_def [Mul A] :
    multiplierSet (A := A) = {T : FunMap A | IsMultiplier T} := rfl

@[simp, grind =]
theorem mem_multiplierSet [Mul A] {T : FunMap A} :
    T ∈ multiplierSet ↔ IsMultiplier T := Iff.rfl

/-- Every multiplier belongs to the set of weak multipliers: $M(A) \subseteq M'(A)$. -/
theorem multiplierSet_subset_weakMultiplierSet [Mul A] :
    (multiplierSet (A := A)) ⊆ weakMultiplierSet :=
  fun _ hT ↦ hT.isWeakMultiplier

end BasicDefs

section ClosureProps

variable {K A : Type*} [CommSemiring K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The zero map is a multiplier. -/
theorem isMultiplier_zero : IsMultiplier (0 : A → A) :=
  fun x y ↦ by simp

/-- The identity map is a multiplier. -/
theorem isMultiplier_id : IsMultiplier (id : A → A) :=
  fun _ _ ↦ ⟨rfl, rfl⟩

/-- The sum of two multipliers is a multiplier. -/
theorem IsMultiplier.add {T U : A → A} (hT : IsMultiplier T) (hU : IsMultiplier U) :
    IsMultiplier (fun x ↦ T x + U x) := fun x y ↦ by
  dsimp only
  constructor
  · rw [mul_add, (hT x y).1, (hU x y).1]
  · rw [add_mul, (hT x y).2, (hU x y).2]

/-- The negation of a multiplier is a multiplier. -/
theorem IsMultiplier.neg {T : A → A} (hT : IsMultiplier T) :
    IsMultiplier (fun x ↦ -T x) := fun x y ↦ by
  dsimp only
  constructor
  · rw [mul_neg, (hT x y).1]
  · rw [neg_mul, (hT x y).2]

/-- A scalar multiple of a multiplier is a multiplier. -/
theorem IsMultiplier.smul (c : K) {T : A → A} (hT : IsMultiplier T) :
    IsMultiplier (fun x ↦ c • T x) := fun x y ↦ by
  dsimp only
  constructor
  · rw [mul_smul_comm, (hT x y).1]
  · rw [smul_mul_assoc, (hT x y).2]

/-- The composition of two multipliers is a multiplier. -/
theorem IsMultiplier.comp {T U : A → A} (hT : IsMultiplier T) (hU : IsMultiplier U) :
    IsMultiplier (T ∘ U) := fun x y ↦ by
  simp only [Function.comp_apply]
  constructor
  · rw [(hT x (U y)).1, (hU x y).1]
  · rw [(hU x y).2, (hT (U x) y).2]

/-- Scalar multiplication $x \mapsto c \cdot x$ is a multiplier. -/
theorem isMultiplier_smul_id (c : K) : IsMultiplier (fun x : A ↦ c • x) :=
  isMultiplier_id.smul c

/-- The zero map is a weak multiplier. -/
theorem isWeakMultiplier_zero : IsWeakMultiplier (0 : A → A) :=
  isMultiplier_zero.isWeakMultiplier

/-- The identity map is a weak multiplier. -/
theorem isWeakMultiplier_id : IsWeakMultiplier (id : A → A) :=
  isMultiplier_id.isWeakMultiplier

/-- The sum of two weak multipliers is a weak multiplier. -/
theorem IsWeakMultiplier.add {T U : A → A} (hT : IsWeakMultiplier T) (hU : IsWeakMultiplier U) :
    IsWeakMultiplier (fun x ↦ T x + U x) := fun x y ↦ by
  rw [mul_add, add_mul, hT x y, hU x y]

/-- The negation of a weak multiplier is a weak multiplier. -/
theorem IsWeakMultiplier.neg {T : A → A} (hT : IsWeakMultiplier T) :
    IsWeakMultiplier (fun x ↦ -T x) := fun x y ↦ by
  rw [mul_neg, neg_mul, hT x y]

/-- A scalar multiple of a weak multiplier is a weak multiplier. -/
theorem IsWeakMultiplier.smul (c : K) {T : A → A} (hT : IsWeakMultiplier T) :
    IsWeakMultiplier (fun x ↦ c • T x) := fun x y ↦ by
  rw [mul_smul_comm, smul_mul_assoc, hT x y]

/-- For weak multipliers $T, U$, $x (TU)(y) = (UT)(x) y$ (used for Jordan closure). -/
theorem IsWeakMultiplier.mul_comp_eq_comp_mul {T U : A → A}
    (hT : IsWeakMultiplier T) (hU : IsWeakMultiplier U) (x y : A) :
    x * T (U y) = U (T x) * y := by
  rw [hT x (U y), hU (T x) y]

/-- The anticommutator $T \circ U + U \circ T$ of two weak multipliers is a weak multiplier. -/
theorem IsWeakMultiplier.jordanMul {T U : A → A}
    (hT : IsWeakMultiplier T) (hU : IsWeakMultiplier U) :
    IsWeakMultiplier (fun x ↦ T (U x) + U (T x)) := fun x y ↦ by
  rw [mul_add, add_mul, hT.mul_comp_eq_comp_mul hU x y, hU.mul_comp_eq_comp_mul hT x y, add_comm]

variable (K A)

/-- The $K$-submodule $M(A)$ of multipliers inside `FunMap A`. -/
def multiplierSubmodule : Submodule K (FunMap A) where
  carrier := multiplierSet
  add_mem' hT hU := hT.add hU
  zero_mem' := isMultiplier_zero
  smul_mem' c _ hT := hT.smul c

@[simp, grind =]
theorem mem_multiplierSubmodule {T : FunMap A} :
    T ∈ multiplierSubmodule K A ↔ IsMultiplier T := Iff.rfl

/-- `multiplierSubmodule K A` contains the identity map (Proposition 2.1 for $M(A)$). -/
theorem one_mem_multiplierSubmodule : (1 : FunMap A) ∈ multiplierSubmodule K A :=
  isMultiplier_id

/-- `multiplierSubmodule K A` is closed under composition (Proposition 2.1 for $M(A)$). -/
theorem mul_mem_multiplierSubmodule {T U : FunMap A}
    (hT : T ∈ multiplierSubmodule K A) (hU : U ∈ multiplierSubmodule K A) :
    T * U ∈ multiplierSubmodule K A :=
  hT.comp hU

/-- The $K$-submodule $M'(A)$ of weak multipliers inside `FunMap A`. -/
def weakMultiplierSubmodule : Submodule K (FunMap A) where
  carrier := weakMultiplierSet
  add_mem' hT hU := hT.add hU
  zero_mem' := isWeakMultiplier_zero
  smul_mem' c _ hT := hT.smul c

@[simp, grind =]
theorem mem_weakMultiplierSubmodule {T : FunMap A} :
    T ∈ weakMultiplierSubmodule K A ↔ IsWeakMultiplier T := Iff.rfl

/-- `weakMultiplierSubmodule K A` contains the identity map (Proposition 2.1 for $M'(A)$). -/
theorem one_mem_weakMultiplierSubmodule : (1 : FunMap A) ∈ weakMultiplierSubmodule K A :=
  isWeakMultiplier_id

/-- `weakMultiplierSubmodule K A` is closed under the Jordan product $T \circ S = TS + ST$
(Proposition 2.1 for $M'(A)$). -/
theorem jordanMul_mem_weakMultiplierSubmodule {T U : FunMap A}
    (hT : T ∈ weakMultiplierSubmodule K A) (hU : U ∈ weakMultiplierSubmodule K A) :
    FunMap.jordanMul T U ∈ weakMultiplierSubmodule K A :=
  hT.jordanMul hU

/-- The unital $K$-subalgebra $LM(A) \subseteq \mathrm{End}_K(A)$ of linear multipliers
(Proposition 2.1). -/
def linearMultiplierSubalgebra : Subalgebra K (Module.End K A) where
  carrier := {T | IsMultiplier T}
  mul_mem' hT hU := hT.comp hU
  one_mem' := isMultiplier_id
  add_mem' hT hU := hT.add hU
  zero_mem' := isMultiplier_zero
  algebraMap_mem' c := isMultiplier_smul_id c

@[simp, grind =]
theorem mem_linearMultiplierSubalgebra {T : Module.End K A} :
    T ∈ linearMultiplierSubalgebra K A ↔ IsMultiplier T := Iff.rfl

/-- The $K$-submodule $LM'(A) \subseteq \mathrm{End}_K(A)$ of linear weak multipliers. -/
def linearWeakMultiplierSubmodule : Submodule K (Module.End K A) where
  carrier := {T | IsWeakMultiplier T}
  add_mem' hT hU := hT.add hU
  zero_mem' := isWeakMultiplier_zero
  smul_mem' c _ hT := hT.smul c

@[simp, grind =]
theorem mem_linearWeakMultiplierSubmodule {T : Module.End K A} :
    T ∈ linearWeakMultiplierSubmodule K A ↔ IsWeakMultiplier T := Iff.rfl

/-- `linearWeakMultiplierSubmodule K A` contains the identity endomorphism. -/
theorem one_mem_linearWeakMultiplierSubmodule :
    (1 : Module.End K A) ∈ linearWeakMultiplierSubmodule K A :=
  isWeakMultiplier_id

/-- The non-unital $K$-subalgebra $LM'(A)$ inside the anticommutator Jordan algebra
`AntiCommutator (Module.End K A)` (Proposition 2.1). -/
def linearWeakMultiplierJordanSubalgebra :
    NonUnitalSubalgebra K (AntiCommutator (Module.End K A)) where
  carrier := {T | IsWeakMultiplier (⇑(AntiCommutator.ofAntiComm T))}
  add_mem' hT hU := hT.add hU
  zero_mem' := isWeakMultiplier_zero
  smul_mem' c _ hT := hT.smul c
  mul_mem' hT hU := hT.jordanMul hU

@[simp, grind =]
theorem mem_linearWeakMultiplierJordanSubalgebra {T : AntiCommutator (Module.End K A)} :
    T ∈ linearWeakMultiplierJordanSubalgebra K A ↔
      IsWeakMultiplier (⇑(AntiCommutator.ofAntiComm T)) := Iff.rfl

/-- `linearWeakMultiplierJordanSubalgebra K A` is a commutative Jordan algebra
(`IsCommJordan`, via `AntiCommutator (Module.End K A)` being special Jordan). -/
instance instIsCommJordanLinearWeakMultiplier :
    IsCommJordan (linearWeakMultiplierJordanSubalgebra K A) where
  lmul_comm_rmul_rmul T U := by
    apply Subtype.ext
    have hAssoc : IsJordanAdmissible (Module.End K A) :=
      IsAlternative.toIsJordanAdmissible
    have hJ : IsCommJordan (AntiCommutator (Module.End K A)) :=
      hAssoc.toIsCommJordanAntiCommutator
    exact hJ.lmul_comm_rmul_rmul T.1 U.1

end ClosureProps

section NormSymJordan

variable (K A : Type*) [CommRing K] [Invertible (2 : K)] [NonUnitalNonAssocRing A]
  [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]

/-- `linearWeakMultiplierNormSymSubalgebra` inside the normalized symmetrized Jordan algebra
`NormSymAlg K (Module.End K A)` when `2` is invertible in `K` (footnote to Proposition 2.1). -/
def linearWeakMultiplierNormSymSubalgebra :
    NonUnitalSubalgebra K (NormSymAlg K (Module.End K A)) where
  carrier := {T | IsWeakMultiplier (⇑(NormSymAlg.ofNormSym T))}
  add_mem' hT hU := hT.add hU
  zero_mem' := isWeakMultiplier_zero
  smul_mem' c _ hT := hT.smul c
  mul_mem' {T U} hT hU := by
    change IsWeakMultiplier (fun x ↦ (⅟(2 : K) • (NormSymAlg.ofNormSym T *
      NormSymAlg.ofNormSym U + NormSymAlg.ofNormSym U * NormSymAlg.ofNormSym T)) x)
    exact (hT.jordanMul hU).smul (⅟(2 : K))

@[simp, grind =]
theorem mem_linearWeakMultiplierNormSymSubalgebra
    {T : NormSymAlg K (Module.End K A)} :
    T ∈ linearWeakMultiplierNormSymSubalgebra K A ↔
      IsWeakMultiplier (⇑(NormSymAlg.ofNormSym T)) := Iff.rfl

/-- `linearWeakMultiplierNormSymSubalgebra K A` is a commutative Jordan algebra. -/
instance instIsCommJordanLinearWeakMultiplierNormSym :
    IsCommJordan (linearWeakMultiplierNormSymSubalgebra K A) where
  lmul_comm_rmul_rmul T U := by
    apply Subtype.ext
    exact NormSymAlg.instIsCommJordanOfAlternative.lmul_comm_rmul_rmul T.1 U.1

end NormSymJordan

/-! ### 3. Opposite algebra invariance (Proposition 2.2) -/

section Opposite

variable {A : Type*}

/-- Transport of a map $T : A \to A$ to the opposite algebra $A^{\mathrm{op}}$. -/
def toMulOpposite (T : A → A) : Aᵐᵒᵖ → Aᵐᵒᵖ :=
  fun x ↦ MulOpposite.op (T (MulOpposite.unop x))

/-- Definitional unfolding of `toMulOpposite`. -/
theorem toMulOpposite_def (T : A → A) (x : Aᵐᵒᵖ) :
    toMulOpposite T x = MulOpposite.op (T (MulOpposite.unop x)) := rfl

@[simp, grind =]
theorem toMulOpposite_apply (T : A → A) (x : A) :
    toMulOpposite T (MulOpposite.op x) = MulOpposite.op (T x) := rfl

/-- Transport of a map $T : A^{\mathrm{op}} \to A^{\mathrm{op}}$ back to $A$. -/
def ofMulOpposite (T : Aᵐᵒᵖ → Aᵐᵒᵖ) : A → A :=
  fun x ↦ MulOpposite.unop (T (MulOpposite.op x))

@[simp, grind =]
theorem ofMulOpposite_apply (T : Aᵐᵒᵖ → Aᵐᵒᵖ) (x : A) :
    ofMulOpposite T x = MulOpposite.unop (T (MulOpposite.op x)) := rfl

@[simp]
theorem ofMulOpposite_toMulOpposite (T : A → A) : ofMulOpposite (toMulOpposite T) = T := rfl

@[simp]
theorem toMulOpposite_ofMulOpposite (T : Aᵐᵒᵖ → Aᵐᵒᵖ) : toMulOpposite (ofMulOpposite T) = T := by
  ext x
  cases x
  rfl

section MulProp

variable [Mul A]

/-- Proposition 2.2 (weak multipliers): $T$ is a weak multiplier of $A^{\mathrm{op}}$ iff $T$ is a
weak multiplier of $A$. -/
theorem isWeakMultiplier_mulOpposite_iff (T : A → A) :
    IsWeakMultiplier (toMulOpposite T) ↔ IsWeakMultiplier T := by
  constructor
  · intro h x y
    have h' := congrArg MulOpposite.unop (h (MulOpposite.op y) (MulOpposite.op x))
    simpa [toMulOpposite] using h'.symm
  · intro h x y
    rcases MulOpposite.op_surjective x with ⟨a, rfl⟩
    rcases MulOpposite.op_surjective y with ⟨b, rfl⟩
    simp only [toMulOpposite_apply, ← MulOpposite.op_mul, MulOpposite.op_inj]
    exact (h b a).symm

/-- Proposition 2.2 (multipliers): $T$ is a multiplier of $A^{\mathrm{op}}$ iff $T$ is a multiplier
of $A$. -/
theorem isMultiplier_mulOpposite_iff (T : A → A) :
    IsMultiplier (toMulOpposite T) ↔ IsMultiplier T := by
  constructor
  · intro h x y
    have h' := h (MulOpposite.op y) (MulOpposite.op x)
    have h1 := congrArg MulOpposite.unop h'.1
    have h2 := congrArg MulOpposite.unop h'.2
    simp only [toMulOpposite_apply, ← MulOpposite.op_mul, MulOpposite.unop_op] at h1 h2
    exact ⟨h2.symm, h1.symm⟩
  · intro h x y
    rcases MulOpposite.op_surjective x with ⟨a, rfl⟩
    rcases MulOpposite.op_surjective y with ⟨b, rfl⟩
    simp only [toMulOpposite_apply, ← MulOpposite.op_mul, MulOpposite.op_inj]
    exact ⟨(h b a).2.symm, (h b a).1.symm⟩

end MulProp

/-- Linearity is preserved by `toMulOpposite`. -/
theorem isLinearMap_toMulOpposite_iff {K : Type*} [Semiring K] [AddCommMonoid A] [Module K A]
    (T : A → A) : IsLinearMap K (toMulOpposite T) ↔ IsLinearMap K T := by
  constructor
  · intro h
    refine ⟨fun x y ↦ MulOpposite.op_injective ?_, fun c x ↦ MulOpposite.op_injective ?_⟩
    · simpa [toMulOpposite] using h.map_add (MulOpposite.op x) (MulOpposite.op y)
    · simpa [toMulOpposite] using h.map_smul c (MulOpposite.op x)
  · intro h
    refine ⟨fun x y ↦ ?_, fun c x ↦ ?_⟩
    · simp [toMulOpposite, h.map_add]
    · simp [toMulOpposite, h.map_smul]

/-- Proposition 2.2 (weak multipliers, inverse direction): $T$ is a weak multiplier of $A$ iff
$T$ is a weak multiplier of $A^{\mathrm{op}}$. -/
theorem isWeakMultiplier_ofMulOpposite_iff [Mul A] (T : Aᵐᵒᵖ → Aᵐᵒᵖ) :
    IsWeakMultiplier (ofMulOpposite T) ↔ IsWeakMultiplier T := by
  have h := isWeakMultiplier_mulOpposite_iff (ofMulOpposite T)
  simpa only [toMulOpposite_ofMulOpposite] using h.symm

/-- Proposition 2.2 (multipliers, inverse direction): $T$ is a multiplier of $A$ iff $T$ is a
multiplier of $A^{\mathrm{op}}$. -/
theorem isMultiplier_ofMulOpposite_iff [Mul A] (T : Aᵐᵒᵖ → Aᵐᵒᵖ) :
    IsMultiplier (ofMulOpposite T) ↔ IsMultiplier T := by
  have h := isMultiplier_mulOpposite_iff (ofMulOpposite T)
  simpa only [toMulOpposite_ofMulOpposite] using h.symm

end Opposite

section EquivOpposite

variable (K A : Type*) [CommSemiring K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Proposition 2.2 for linear multipliers: $LM(A) \simeq_a LM(A^{\mathrm{op}})$. -/
def linearMultiplierMulOppositeEquiv :
    linearMultiplierSubalgebra K A ≃ₐ[K] linearMultiplierSubalgebra K Aᵐᵒᵖ where
  toFun T :=
    ⟨{ toFun := toMulOpposite (T.1 : A → A)
       map_add' := fun x y ↦ by
         change MulOpposite.op (T.1 (x.unop + y.unop)) =
           MulOpposite.op (T.1 x.unop) + MulOpposite.op (T.1 y.unop)
         rw [map_add]; rfl
       map_smul' := fun c x ↦ by
         change MulOpposite.op (T.1 (c • x.unop)) = c • MulOpposite.op (T.1 x.unop)
         rw [map_smul]; rfl },
      (isMultiplier_mulOpposite_iff (T.1 : A → A)).mpr T.2⟩
  invFun S :=
    ⟨{ toFun := ofMulOpposite (S.1 : Aᵐᵒᵖ → Aᵐᵒᵖ)
       map_add' := fun x y ↦ by
         change MulOpposite.unop (S.1 (MulOpposite.op x + MulOpposite.op y)) =
           MulOpposite.unop (S.1 (MulOpposite.op x)) + MulOpposite.unop (S.1 (MulOpposite.op y))
         rw [map_add]; rfl
       map_smul' := fun c x ↦ by
         change MulOpposite.unop (S.1 (c • MulOpposite.op x)) =
           c • MulOpposite.unop (S.1 (MulOpposite.op x))
         rw [map_smul]; rfl },
      (isMultiplier_ofMulOpposite_iff (S.1 : Aᵐᵒᵖ → Aᵐᵒᵖ)).mpr S.2⟩
  left_inv T := by
    apply Subtype.ext; apply LinearMap.ext; intro x; rfl
  right_inv S := by
    apply Subtype.ext; apply LinearMap.ext; intro x; rfl
  map_mul' T U := by
    apply Subtype.ext; apply LinearMap.ext; intro x; rfl
  map_add' T U := by
    apply Subtype.ext; apply LinearMap.ext; intro x; rfl
  commutes' c := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    rcases MulOpposite.op_surjective x with ⟨a, rfl⟩
    simp [Algebra.algebraMap_eq_smul_one, toMulOpposite]

@[simp, grind =]
theorem linearMultiplierMulOppositeEquiv_apply (T : linearMultiplierSubalgebra K A) (x : Aᵐᵒᵖ) :
    (linearMultiplierMulOppositeEquiv K A T : Module.End K Aᵐᵒᵖ) x =
      MulOpposite.op (T.1 x.unop) := rfl

/-- Proposition 2.2 for linear weak multipliers: $LM'(A) \simeq_{na} LM'(A^{\mathrm{op}})$ as
Jordan algebras under the anticommutator product. -/
def linearWeakMultiplierMulOppositeEquiv :
    linearWeakMultiplierJordanSubalgebra K A ≃ₙₐ[K]
      linearWeakMultiplierJordanSubalgebra K Aᵐᵒᵖ where
  toFun T :=
    ⟨AntiCommutator.toAntiComm
      { toFun := toMulOpposite (⇑(AntiCommutator.ofAntiComm T.1))
        map_add' := fun x y ↦ by
          change MulOpposite.op (AntiCommutator.ofAntiComm T.1 (x.unop + y.unop)) =
            MulOpposite.op (AntiCommutator.ofAntiComm T.1 x.unop) +
              MulOpposite.op (AntiCommutator.ofAntiComm T.1 y.unop)
          rw [map_add]; rfl
        map_smul' := fun c x ↦ by
          change MulOpposite.op (AntiCommutator.ofAntiComm T.1 (c • x.unop)) =
            c • MulOpposite.op (AntiCommutator.ofAntiComm T.1 x.unop)
          rw [map_smul]; rfl },
      (isWeakMultiplier_mulOpposite_iff (⇑(AntiCommutator.ofAntiComm T.1))).mpr T.2⟩
  invFun S :=
    ⟨AntiCommutator.toAntiComm
      { toFun := ofMulOpposite (⇑(AntiCommutator.ofAntiComm S.1))
        map_add' := fun x y ↦ by
          change MulOpposite.unop (AntiCommutator.ofAntiComm S.1
              (MulOpposite.op x + MulOpposite.op y)) =
            MulOpposite.unop (AntiCommutator.ofAntiComm S.1 (MulOpposite.op x)) +
              MulOpposite.unop (AntiCommutator.ofAntiComm S.1 (MulOpposite.op y))
          rw [map_add]; rfl
        map_smul' := fun c x ↦ by
          change MulOpposite.unop (AntiCommutator.ofAntiComm S.1 (c • MulOpposite.op x)) =
            c • MulOpposite.unop (AntiCommutator.ofAntiComm S.1 (MulOpposite.op x))
          rw [map_smul]; rfl },
      (isWeakMultiplier_ofMulOpposite_iff (⇑(AntiCommutator.ofAntiComm S.1))).mpr S.2⟩
  left_inv T := by
    apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro x; rfl
  right_inv S := by
    apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro x; rfl
  map_mul' T U := by
    apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro x; rfl
  map_add' T U := by
    apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro x; rfl
  map_smul' c T := by
    apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro x; rfl

@[simp, grind =]
theorem linearWeakMultiplierMulOppositeEquiv_apply
    (T : linearWeakMultiplierJordanSubalgebra K A) (x : Aᵐᵒᵖ) :
    (AntiCommutator.ofAntiComm
      (linearWeakMultiplierMulOppositeEquiv K A T :
        AntiCommutator (Module.End K Aᵐᵒᵖ))) x =
      MulOpposite.op (AntiCommutator.ofAntiComm T.1 x.unop) := rfl

end EquivOpposite

/-! ### 4. Isomorphism transport -/

section EquivTransport

variable {K A B : Type*}

/-- Transport of a map $T : A \to A$ along an algebra isomorphism $e : A \simeq_{na} B$. -/
def conjMap [Add A] [Add B] [Mul A] [Mul B] [SMul K A] [SMul K B]
    (e : A ≃ₙₐ[K] B) (T : A → A) : B → B :=
  fun b ↦ e (T (e.symm b))

@[simp, grind =]
theorem conjMap_apply [Add A] [Add B] [Mul A] [Mul B] [SMul K A] [SMul K B]
    (e : A ≃ₙₐ[K] B) (T : A → A) (b : B) : conjMap e T b = e (T (e.symm b)) := rfl

/-- Weak multiplier property is preserved under `conjMap`. -/
theorem isWeakMultiplier_conjMap_iff [Add A] [Add B] [Mul A] [Mul B] [SMul K A] [SMul K B]
    (e : A ≃ₙₐ[K] B) (T : A → A) :
    IsWeakMultiplier (conjMap e T) ↔ IsWeakMultiplier T := by
  constructor
  · intro h x y
    have hxy := h (e x) (e y)
    simp only [conjMap_apply, NonUnitalAlgEquiv.symm_apply_apply, ← map_mul e] at hxy
    exact e.injective hxy
  · intro h u v
    have huv := congrArg e (h (e.symm u) (e.symm v))
    rw [map_mul e, map_mul e, NonUnitalAlgEquiv.apply_symm_apply,
      NonUnitalAlgEquiv.apply_symm_apply] at huv
    exact huv

/-- Multiplier property is preserved under `conjMap`. -/
theorem isMultiplier_conjMap_iff [Add A] [Add B] [Mul A] [Mul B] [SMul K A] [SMul K B]
    (e : A ≃ₙₐ[K] B) (T : A → A) :
    IsMultiplier (conjMap e T) ↔ IsMultiplier T := by
  constructor
  · intro h x y
    have hxy := h (e x) (e y)
    simp only [conjMap_apply, NonUnitalAlgEquiv.symm_apply_apply, ← map_mul e] at hxy
    exact ⟨e.injective hxy.1, e.injective hxy.2⟩
  · intro h u v
    have h1 := congrArg e (h (e.symm u) (e.symm v)).1
    have h2 := congrArg e (h (e.symm u) (e.symm v)).2
    simp only [map_mul, NonUnitalAlgEquiv.apply_symm_apply] at h1 h2
    simp only [conjMap_apply, map_mul]
    exact ⟨h1, h2⟩

/-- Transport of linear multipliers $LM(A) \simeq_a LM(B)$ along $e : A \simeq_{na} B$. -/
def conjLinearMultiplierEquiv [CommSemiring K] [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
    [Module K A] [Module K B] [IsScalarTower K A A] [SMulCommClass K A A]
    [IsScalarTower K B B] [SMulCommClass K B B] (e : A ≃ₙₐ[K] B) :
    linearMultiplierSubalgebra K A ≃ₐ[K] linearMultiplierSubalgebra K B where
  toFun T :=
    ⟨{ toFun := conjMap e T.1
       map_add' := fun u v ↦ by simp [conjMap]
       map_smul' := fun c u ↦ by simp [conjMap] },
      (isMultiplier_conjMap_iff e T.1).mpr T.2⟩
  invFun S :=
    ⟨{ toFun := conjMap e.symm S.1
       map_add' := fun u v ↦ by simp [conjMap]
       map_smul' := fun c u ↦ by simp [conjMap] },
      (isMultiplier_conjMap_iff e.symm S.1).mpr S.2⟩
  left_inv T := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    simp [conjMap]
  right_inv S := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    simp [conjMap]
  map_mul' T U := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    simp [conjMap]
  map_add' T U := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    simp [conjMap]
  commutes' c := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    simp [conjMap, Algebra.algebraMap_eq_smul_one]

@[simp, grind =]
theorem conjLinearMultiplierEquiv_apply [CommSemiring K] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module K A] [Module K B] [IsScalarTower K A A]
    [SMulCommClass K A A] [IsScalarTower K B B] [SMulCommClass K B B]
    (e : A ≃ₙₐ[K] B) (T : linearMultiplierSubalgebra K A) (x : B) :
    (conjLinearMultiplierEquiv e T : Module.End K B) x = e (T.1 (e.symm x)) := rfl

/-- Transport of linear weak multipliers $LM'(A) \simeq_{na} LM'(B)$ as Jordan algebras along
$e : A \simeq_{na} B$. -/
def conjLinearWeakMultiplierEquiv [CommSemiring K] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module K A] [Module K B] [IsScalarTower K A A]
    [SMulCommClass K A A] [IsScalarTower K B B] [SMulCommClass K B B] (e : A ≃ₙₐ[K] B) :
    linearWeakMultiplierJordanSubalgebra K A ≃ₙₐ[K]
      linearWeakMultiplierJordanSubalgebra K B where
  toFun T :=
    ⟨AntiCommutator.toAntiComm
      { toFun := conjMap e (⇑(AntiCommutator.ofAntiComm T.1))
        map_add' := fun u v ↦ by simp [conjMap]
        map_smul' := fun c u ↦ by simp [conjMap] },
      (isWeakMultiplier_conjMap_iff e (⇑(AntiCommutator.ofAntiComm T.1))).mpr T.2⟩
  invFun S :=
    ⟨AntiCommutator.toAntiComm
      { toFun := conjMap e.symm (⇑(AntiCommutator.ofAntiComm S.1))
        map_add' := fun u v ↦ by simp [conjMap]
        map_smul' := fun c u ↦ by simp [conjMap] },
      (isWeakMultiplier_conjMap_iff e.symm (⇑(AntiCommutator.ofAntiComm S.1))).mpr S.2⟩
  left_inv T := by
    apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro x
    simp [conjMap]
  right_inv S := by
    apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro x
    simp [conjMap]
  map_mul' T U := by
    apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro x
    simp [conjMap]
  map_add' T U := by
    apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro x
    simp [conjMap]
  map_smul' c T := by
    apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro x
    simp [conjMap]

@[simp, grind =]
theorem conjLinearWeakMultiplierEquiv_apply [CommSemiring K] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module K A] [Module K B] [IsScalarTower K A A]
    [SMulCommClass K A A] [IsScalarTower K B B] [SMulCommClass K B B]
    (e : A ≃ₙₐ[K] B) (T : linearWeakMultiplierJordanSubalgebra K A) (x : B) :
    AntiCommutator.ofAntiComm
      (conjLinearWeakMultiplierEquiv e T : AntiCommutator (Module.End K B)) x =
      e (AntiCommutator.ofAntiComm T.1 (e.symm x)) := rfl

end EquivTransport

end Papers.arxiv_2301_03735
