module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Yu. Shaprynskiǐ, "Semiring
   identities in the semigroup $B_0$", arXiv:2305.17466v1, https://arxiv.org/abs/2305.17466v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.Algebra.Semiring.AddIdempotentWord
public import PaperLib.Algebra.Semiring.AdditivelyIdempotent
public import PaperLib.Algebra.Semiring.Flat
public import Mathlib.Data.Matrix.Basic

/-!
# The Semirings $B_2$ and $B_0$ and the Equational System $\Sigma$

This module constructs the 5-element Brandt semigroup $B_2 = \{0, e_{11}, e_{12}, e_{21}, e_{22}\}$
and its 4-element subsemiring $B_0 = B_2 \setminus \{e_{21}\} = \{0, e_{11}, e_{12}, e_{22}\}$
from Section 1 of Vyacheslav Yu. Shaprynskiǐ, *Semiring identities in the semigroup $B_0$*
(`arXiv:2305.17466`).

We establish:
- faithful realization of $B_2$ and $B_0$ as $2 \times 2$ matrix units over $\mathbb{N}$ under
  matrix multiplication and matrix transposition;
- the inverse-semigroup structure on $B_2$, characterization of its natural partial order
  $x \le y \iff x x^{-1} y = x$, and the induced flat additively idempotent semiring
  (`AddIdempSemiring`, `IsFlatSemiring`) structure on $B_2$ and $B_0$;
- isomorphism between the two 4-element subsemirings $B_2 \setminus \{e_{21}\}$ and
  $B_2 \setminus \{e_{12}\}$;
- the $n$-fold product evaluation principle in $B_0$ (`BrandtB0.listProd_eq_e11_iff`,
  `BrandtB0.listProd_eq_e22_iff`, `BrandtB0.listProd_eq_e12_iff`);
- the finite equational system $\Sigma$ (`sigmaFinEquations`) of identities (1)–(6) and verification
  that $B_0$ satisfies $\Sigma$ (`satisfies_sigmaFinEquations_brandtB0`, Lemma 1).

## Main declarations

- `BrandtB2`, `BrandtB2.toMatrix`, `BrandtB2.toMatrix_injective`, `BrandtB2.toMatrix_mul`,
  `BrandtB2.toMatrix_star`, `BrandtB2.instInverseSemigroup`, `BrandtB2.naturalLE_iff`,
  `BrandtB2.instAddIdempSemiring`, `BrandtB2.instIsFlatSemiring`.
- `BrandtB0`, `BrandtB0.toMatrix`, `BrandtB0.toMatrix_injective`, `BrandtB0.toMatrix_mul`,
  `BrandtB0.instAddIdempSemiring`, `BrandtB0.instIsFlatSemiring`, `brandtB0Substructure`,
  `brandtB0EquivSubstructure`, `brandtB0DualSubstructure`, `brandtB0EquivDualSubstructure`,
  `BrandtB0.listProd_eq_e11_iff`, `BrandtB0.listProd_eq_e22_iff`,
  `BrandtB0.listProd_eq_e12_iff`.
- `periodicityEq`, `semigroupEq₁`, `semigroupEq₁_def`, `semigroupEq₂`, `semigroupEq₂_def`,
  `squareSummandEq`, `squaringEqLeft`, `squaringEqRight`, `rookMonoidEq`,
  `crossingFinEquation`, `sigmaFinEquations`, `satisfies_sigmaFinEquations_brandtB0`.

## Source correspondence

- Source: `main.tex` (`arXiv:2305.17466`).
- Section 1 (lines 52–109): `BrandtB2`, `BrandtB0`, `brandtB0Substructure`,
  `brandtB0EquivDualSubstructure`, `periodicityEq`, `semigroupEq₁`, `semigroupEq₂`,
  `squareSummandEq`, `squaringEqLeft`, `squaringEqRight`, `rookMonoidEq`, `crossingFinEquation`,
  `sigmaFinEquations`.
- Section 2, product characterization (lines 115–128): `BrandtB0.listProd_eq_e11_iff`,
  `BrandtB0.listProd_eq_e22_iff`, `BrandtB0.listProd_eq_e12_iff`.
- Lemma 1 (`\label{sigma holds in b0}`, lines 151–166): `satisfies_sigmaFinEquations_brandtB0`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language AddIdempSemiring

namespace Papers.arxiv_2305_17466

/-! ### The 5-Element Brandt Semigroup $B_2$ -/

/-- The 5-element Brandt semigroup $B_2 = \{0, e_{11}, e_{12}, e_{21}, e_{22}\}$. -/
inductive BrandtB2 : Type
  | zero
  | e11
  | e12
  | e21
  | e22
  deriving DecidableEq

namespace BrandtB2

/-- `Fintype` instance on `BrandtB2`. -/
instance instFintype : Fintype BrandtB2 :=
  ⟨{.zero, .e11, .e12, .e21, .e22}, fun x ↦ by cases x <;> simp⟩

/-- `BrandtB2` is nonempty. -/
instance instNonempty : Nonempty BrandtB2 := ⟨.zero⟩

/-- `BrandtB2` is nontrivial. -/
instance instNontrivial : Nontrivial BrandtB2 := ⟨.zero, .e11, by decide⟩

/-- Cardinality of `BrandtB2` is `5`. -/
@[simp] theorem card_eq : Fintype.card BrandtB2 = 5 := rfl

/-- Faithful representation of `BrandtB2` as $2 \times 2$ matrix units over $\mathbb{N}$. -/
def toMatrix : BrandtB2 → Matrix (Fin 2) (Fin 2) ℕ
  | .zero => fun _ _ ↦ 0
  | .e11 => fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  | .e12 => fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  | .e21 => fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  | .e22 => fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

/-- Definitional equation for `BrandtB2.toMatrix`. -/
theorem toMatrix_def :
    toMatrix = fun x : BrandtB2 ↦ match x with
      | .zero => (fun _ _ ↦ 0 : Matrix (Fin 2) (Fin 2) ℕ)
      | .e11 => fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
      | .e12 => fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
      | .e21 => fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
      | .e22 => fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0 := rfl

/-- `BrandtB2.toMatrix` is injective. -/
theorem toMatrix_injective : Function.Injective toMatrix := by
  intro a b h
  cases a <;> cases b <;> first
    | rfl
    | exact absurd (congrFun (congrFun h 0) 0) (by decide)
    | exact absurd (congrFun (congrFun h 0) 1) (by decide)
    | exact absurd (congrFun (congrFun h 1) 0) (by decide)
    | exact absurd (congrFun (congrFun h 1) 1) (by decide)

/-- Matrix multiplication on `BrandtB2`. -/
def mulOp : BrandtB2 → BrandtB2 → BrandtB2
  | .e11, .e11 => .e11
  | .e11, .e12 => .e12
  | .e12, .e21 => .e11
  | .e12, .e22 => .e12
  | .e21, .e11 => .e21
  | .e21, .e12 => .e22
  | .e22, .e21 => .e21
  | .e22, .e22 => .e22
  | _, _ => .zero

/-- Flat meet-semilattice addition on `BrandtB2`: `x + y = x` if `x = y`, else `0`. -/
def addOp (x y : BrandtB2) : BrandtB2 := if x = y then x else .zero

/-- Semigroup inverse (matrix transpose) on `BrandtB2`. -/
def starOp : BrandtB2 → BrandtB2
  | .zero => .zero
  | .e11 => .e11
  | .e12 => .e21
  | .e21 => .e12
  | .e22 => .e22

instance instMul : Mul BrandtB2 := ⟨mulOp⟩
instance instAdd : Add BrandtB2 := ⟨addOp⟩
instance instStar : Star BrandtB2 := ⟨starOp⟩

/-- `BrandtB2.toMatrix` preserves multiplication. -/
@[simp] theorem toMatrix_mul (a b : BrandtB2) : toMatrix (a * b) = toMatrix a * toMatrix b := by
  cases a <;> cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- `BrandtB2.toMatrix` sends `star` to matrix transpose. -/
@[simp] theorem toMatrix_star (a : BrandtB2) :
    toMatrix (star a) = Matrix.transpose (toMatrix a) := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- `StarMul` instance on `BrandtB2`. -/
instance instStarMul : StarMul BrandtB2 where
  star_involutive a := by cases a <;> rfl
  star_mul a b := by cases a <;> cases b <;> rfl

/-- `Semigroup` instance on `BrandtB2`. -/
instance instSemigroup : Semigroup BrandtB2 where
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- `BrandtB2` is an inverse semigroup under matrix multiplication and transpose. -/
instance instInverseSemigroup : InverseSemigroup BrandtB2 where
  mul_star_mul_self a := by cases a <;> rfl
  comm_of_idempotent {e f} he hf := by
    cases e <;> cases f <;> first | exact absurd he (by decide) | exact absurd hf (by decide) | rfl

/-- Natural inverse-semigroup partial order $x \le y \iff x x^{-1} y = x$ on `BrandtB2`. -/
def naturalLE (x y : BrandtB2) : Prop := x * star x * y = x

/-- Definitional characterization of `BrandtB2.naturalLE`. -/
theorem naturalLE_def (x y : BrandtB2) : naturalLE x y = (x * star x * y = x) := rfl

/-- In `BrandtB2`, $x \le y$ in the natural partial order iff $x = 0$ or $x = y$. -/
@[simp, grind =] theorem naturalLE_iff {x y : BrandtB2} :
    naturalLE x y ↔ x = .zero ∨ x = y := by
  dsimp [naturalLE]; cases x <;> cases y <;> decide

/-- `BrandtB2` is an additively idempotent semiring under meet and matrix multiplication. -/
instance instAddIdempSemiring : AddIdempSemiring BrandtB2 where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_self a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- `BrandtB2` is a flat additively idempotent semiring with absorbing zero `.zero`. -/
instance instIsFlatSemiring : IsFlatSemiring BrandtB2 where
  nontrivial := instNontrivial
  exists_zero := ⟨.zero, fun a ↦ by cases a <;> exact ⟨rfl, rfl⟩,
    fun _ _ hab ↦ ite_eq_right_iff.mpr fun h ↦ (hab h).elim⟩

end BrandtB2

/-! ### The 4-Element Subsemiring $B_0 = B_2 \setminus \{e_{21}\}$ -/

/-- The 4-element subsemiring $B_0 = B_2 \setminus \{e_{21}\} = \{0, e_{11}, e_{12}, e_{22}\}$. -/
inductive BrandtB0 : Type
  | zero
  | e11
  | e12
  | e22
  deriving DecidableEq

namespace BrandtB0

/-- `Fintype` instance on `BrandtB0`. -/
instance instFintype : Fintype BrandtB0 :=
  ⟨{.zero, .e11, .e12, .e22}, fun x ↦ by cases x <;> simp⟩

/-- `BrandtB0` is nonempty. -/
instance instNonempty : Nonempty BrandtB0 := ⟨.zero⟩

/-- `BrandtB0` is nontrivial. -/
instance instNontrivial : Nontrivial BrandtB0 := ⟨.zero, .e11, by decide⟩

/-- Cardinality of `BrandtB0` is `4`. -/
@[simp] theorem card_eq : Fintype.card BrandtB0 = 4 := rfl

/-- Canonical embedding of `BrandtB0` into `BrandtB2`. -/
def toB2 : BrandtB0 → BrandtB2
  | .zero => .zero
  | .e11 => .e11
  | .e12 => .e12
  | .e22 => .e22

/-- Definitional equation for `BrandtB0.toB2`. -/
theorem toB2_def :
    toB2 = fun x : BrandtB0 ↦ match x with
      | .zero => BrandtB2.zero
      | .e11 => BrandtB2.e11
      | .e12 => BrandtB2.e12
      | .e22 => BrandtB2.e22 := rfl

/-- `BrandtB0.toB2` is injective. -/
theorem toB2_injective : Function.Injective toB2 := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

/-- Faithful $2 \times 2$ matrix representation of `BrandtB0`. -/
def toMatrix (x : BrandtB0) : Matrix (Fin 2) (Fin 2) ℕ := (toB2 x).toMatrix

/-- Definitional equation for `BrandtB0.toMatrix`. -/
theorem toMatrix_def (x : BrandtB0) : toMatrix x = (toB2 x).toMatrix := rfl

/-- `BrandtB0.toMatrix` is injective. -/
theorem toMatrix_injective : Function.Injective toMatrix :=
  BrandtB2.toMatrix_injective.comp toB2_injective

/-- Multiplication in `BrandtB0`. -/
def mulOp : BrandtB0 → BrandtB0 → BrandtB0
  | .e11, .e11 => .e11
  | .e11, .e12 => .e12
  | .e12, .e22 => .e12
  | .e22, .e22 => .e22
  | _, _ => .zero

/-- Addition in `BrandtB0`: `x + y = x` if `x = y`, else `0`. -/
def addOp (x y : BrandtB0) : BrandtB0 := if x = y then x else .zero

instance instMul : Mul BrandtB0 := ⟨mulOp⟩
instance instAdd : Add BrandtB0 := ⟨addOp⟩

theorem add_self_eq (x : BrandtB0) : x + x = x :=
  ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
@[simp, grind =] theorem add_of_ne {x y : BrandtB0} (h : x ≠ y) : x + y = .zero :=
  ite_eq_right_iff.mpr fun heq ↦ (h heq).elim
@[simp, grind =] theorem zero_add (x : BrandtB0) : .zero + x = .zero := by cases x <;> rfl
@[simp, grind =] theorem add_zero (x : BrandtB0) : x + .zero = .zero := by cases x <;> rfl
@[simp, grind =] theorem zero_mul (x : BrandtB0) : .zero * x = .zero := by cases x <;> rfl
@[simp, grind =] theorem mul_zero (x : BrandtB0) : x * .zero = .zero := by cases x <;> rfl
@[simp, grind =] theorem e11_mul_e11 : BrandtB0.e11 * .e11 = .e11 := rfl
@[simp, grind =] theorem e11_mul_e12 : BrandtB0.e11 * .e12 = .e12 := rfl
@[simp, grind =] theorem e12_mul_e22 : BrandtB0.e12 * .e22 = .e12 := rfl
@[simp, grind =] theorem e22_mul_e22 : BrandtB0.e22 * .e22 = .e22 := rfl
@[simp, grind =] theorem e12_mul_e12 : BrandtB0.e12 * .e12 = .zero := rfl
@[simp, grind =] theorem e12_mul_e11 : BrandtB0.e12 * .e11 = .zero := rfl
@[simp, grind =] theorem e22_mul_e11 : BrandtB0.e22 * .e11 = .zero := rfl
@[simp, grind =] theorem e22_mul_e12 : BrandtB0.e22 * .e12 = .zero := rfl
@[simp, grind =] theorem e11_mul_e22 : BrandtB0.e11 * .e22 = .zero := rfl

/-- `BrandtB0.toB2` preserves addition. -/
@[simp] theorem toB2_add (a b : BrandtB0) : toB2 (a + b) = toB2 a + toB2 b := by
  cases a <;> cases b <;> rfl

/-- `BrandtB0.toB2` preserves multiplication. -/
@[simp] theorem toB2_mul (a b : BrandtB0) : toB2 (a * b) = toB2 a * toB2 b := by
  cases a <;> cases b <;> rfl

/-- `BrandtB0.toMatrix` preserves multiplication. -/
@[simp] theorem toMatrix_mul (a b : BrandtB0) : toMatrix (a * b) = toMatrix a * toMatrix b := by
  rw [toMatrix_def, toB2_mul, BrandtB2.toMatrix_mul]; rfl

/-- `BrandtB0` is an additively idempotent semiring. -/
instance instAddIdempSemiring : AddIdempSemiring BrandtB0 where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_self a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- `BrandtB0` is a flat additively idempotent semiring with absorbing zero `.zero`. -/
instance instIsFlatSemiring : IsFlatSemiring BrandtB0 where
  nontrivial := instNontrivial
  exists_zero := ⟨.zero, fun a ↦ ⟨zero_mul a, mul_zero a⟩, fun _ _ h ↦ add_of_ne h⟩

/-- The subsemiring $B_2 \setminus \{e_{21}\}$ as an `addIdempSemiring.Substructure BrandtB2`. -/
def brandtB0Substructure : addIdempSemiring.Substructure BrandtB2 where
  carrier := {x : BrandtB2 | x ≠ .e21}
  fun_mem {n} f xs hxs := by
    cases f with
    | add =>
      have h0 : xs 0 ≠ .e21 := hxs 0
      have h1 : xs 1 ≠ .e21 := hxs 1
      change BrandtB2.addOp (xs 0) (xs 1) ≠ .e21
      unfold BrandtB2.addOp; split_ifs with heq
      · exact h0
      · decide
    | mul =>
      have h0 : xs 0 ≠ .e21 := hxs 0
      have h1 : xs 1 ≠ .e21 := hxs 1
      change BrandtB2.mulOp (xs 0) (xs 1) ≠ .e21
      generalize xs 0 = a at h0 ⊢; generalize xs 1 = b at h1 ⊢
      cases a <;> cases b <;> simp_all [BrandtB2.mulOp]

/-- `BrandtB0` is isomorphic to the subsemiring $B_2 \setminus \{e_{21}\}$ of `BrandtB2`. -/
def brandtB0EquivSubstructure : BrandtB0 ≃[addIdempSemiring] brandtB0Substructure where
  toEquiv :=
    { toFun := fun x ↦ ⟨toB2 x, by change toB2 x ≠ .e21; cases x <;> decide⟩
      invFun := fun y ↦ match hy : y.1 with
        | .zero => .zero
        | .e11 => .e11
        | .e12 => .e12
        | .e21 => False.elim (y.2 hy)
        | .e22 => .e22
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun ⟨y, hy⟩ ↦ by cases y <;> first | exact False.elim (hy rfl) | rfl }
  map_fun' {n} f xs := by
    cases f <;> apply Subtype.ext
    · exact toB2_add (xs 0) (xs 1)
    · exact toB2_mul (xs 0) (xs 1)
  map_rel' {n} r := Empty.elim r

/-- The dual 4-element subsemiring $B_2 \setminus \{e_{12}\}$ of `BrandtB2`. -/
def brandtB0DualSubstructure : addIdempSemiring.Substructure BrandtB2 where
  carrier := {x : BrandtB2 | x ≠ .e12}
  fun_mem {n} f xs hxs := by
    cases f with
    | add =>
      have h0 : xs 0 ≠ .e12 := hxs 0
      have h1 : xs 1 ≠ .e12 := hxs 1
      change BrandtB2.addOp (xs 0) (xs 1) ≠ .e12
      unfold BrandtB2.addOp; split_ifs with heq
      · exact h0
      · decide
    | mul =>
      have h0 : xs 0 ≠ .e12 := hxs 0
      have h1 : xs 1 ≠ .e12 := hxs 1
      change BrandtB2.mulOp (xs 0) (xs 1) ≠ .e12
      generalize xs 0 = a at h0 ⊢; generalize xs 1 = b at h1 ⊢
      cases a <;> cases b <;> simp_all [BrandtB2.mulOp]

/-- Index-swapping map sending `BrandtB0` to $B_2 \setminus \{e_{12}\}$. -/
def swapIndices : BrandtB0 → BrandtB2
  | .zero => .zero
  | .e11 => .e22
  | .e12 => .e21
  | .e22 => .e11

private theorem swapIndices_add (a b : BrandtB0) :
    swapIndices (a + b) = swapIndices a + swapIndices b := by
  cases a <;> cases b <;> rfl

private theorem swapIndices_mul (a b : BrandtB0) :
    swapIndices (a * b) = swapIndices a * swapIndices b := by
  cases a <;> cases b <;> rfl

/-- `BrandtB0` is isomorphic to the other 4-element subsemiring $B_2 \setminus \{e_{12}\}$. -/
def brandtB0EquivDualSubstructure : BrandtB0 ≃[addIdempSemiring] brandtB0DualSubstructure where
  toEquiv :=
    { toFun := fun x ↦ ⟨swapIndices x, by change swapIndices x ≠ .e12; cases x <;> decide⟩
      invFun := fun y ↦ match hy : y.1 with
        | .zero => .zero
        | .e11 => .e22
        | .e12 => False.elim (y.2 hy)
        | .e21 => .e12
        | .e22 => .e11
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun ⟨y, hy⟩ ↦ by cases y <;> first | exact False.elim (hy rfl) | rfl }
  map_fun' {n} f xs := by
    cases f <;> apply Subtype.ext
    · exact swapIndices_add (xs 0) (xs 1)
    · exact swapIndices_mul (xs 0) (xs 1)
  map_rel' {n} r := Empty.elim r

/-! ### $n$-Fold Product Characterization in $B_0$ -/

/-- A nonempty product in `BrandtB0` equals `e11` iff every factor equals `e11`. -/
theorem listProd_eq_e11_iff (l : List BrandtB0) (hl : l ≠ []) :
    listProd l hl = .e11 ↔ ∀ x ∈ l, x = .e11 := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [listProd_cons_cons]
      have hne := List.cons_ne_nil b t'
      generalize hp : listProd (b :: t') hne = p
      have hih : p = .e11 ↔ ∀ x ∈ b :: t', x = .e11 := hp ▸ ih hne
      constructor
      · intro h
        have ha : a = .e11 ∧ p = .e11 := by
          cases a <;> cases p <;> simp_all [HMul.hMul, Mul.mul, mulOp]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha.1
        · exact hih.mp ha.2 x hx'
      · intro hall
        rw [hall a List.mem_cons_self, hih.mpr fun x hx ↦ hall x (List.mem_cons_of_mem a hx)]
        rfl

/-- A nonempty product in `BrandtB0` equals `e22` iff every factor equals `e22`. -/
theorem listProd_eq_e22_iff (l : List BrandtB0) (hl : l ≠ []) :
    listProd l hl = .e22 ↔ ∀ x ∈ l, x = .e22 := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [listProd_cons_cons]
      have hne := List.cons_ne_nil b t'
      generalize hp : listProd (b :: t') hne = p
      have hih : p = .e22 ↔ ∀ x ∈ b :: t', x = .e22 := hp ▸ ih hne
      constructor
      · intro h
        have ha : a = .e22 ∧ p = .e22 := by
          cases a <;> cases p <;> simp_all [HMul.hMul, Mul.mul, mulOp]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha.1
        · exact hih.mp ha.2 x hx'
      · intro hall
        rw [hall a List.mem_cons_self, hih.mpr fun x hx ↦ hall x (List.mem_cons_of_mem a hx)]
        rfl

/-- A nonempty product in `BrandtB0` equals `e12` iff it splits as `l₁ ++ [.e12] ++ l₂` where
all elements of `l₁` equal `e11` and all elements of `l₂` equal `e22`. -/
theorem listProd_eq_e12_iff (l : List BrandtB0) (hl : l ≠ []) :
    listProd l hl = .e12 ↔
      ∃ l₁ l₂ : List BrandtB0, l = l₁ ++ [.e12] ++ l₂ ∧
        (∀ x ∈ l₁, x = .e11) ∧ (∀ x ∈ l₂, x = .e22) := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      rw [listProd_singleton]
      constructor
      · intro ha
        exact ⟨[], [], by simp [ha], by simp, by simp⟩
      · rintro ⟨l₁, l₂, hsplit, _, _⟩
        cases l₁ with
        | nil =>
          cases l₂ with
          | nil => simpa using hsplit
          | cons _ _ => simp at hsplit
        | cons _ _ => simp at hsplit
    | cons b t' =>
      rw [listProd_cons_cons]
      have hne := List.cons_ne_nil b t'
      generalize hp : listProd (b :: t') hne = p
      have hih := hp ▸ ih hne
      constructor
      · intro h
        have hcases : (a = .e11 ∧ p = .e12) ∨ (a = .e12 ∧ p = .e22) := by
          cases a <;> cases p <;> simp_all [HMul.hMul, Mul.mul, mulOp]
        rcases hcases with ⟨rfl, hp12⟩ | ⟨rfl, hp22⟩
        · rcases hih.mp hp12 with ⟨l₁, l₂, hsplit, h1, h2⟩
          refine ⟨.e11 :: l₁, l₂, by simp [hsplit], ?_, h2⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · exact h1 x hx'
        · have hall22 : ∀ x ∈ b :: t', x = .e22 :=
            (listProd_eq_e22_iff (b :: t') hne).mp (hp.trans hp22)
          exact ⟨[], b :: t', rfl, by simp, hall22⟩
      · rintro ⟨l₁, l₂, hsplit, h1, h2⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hsplit
          rcases hsplit with ⟨rfl, htail⟩
          have hp22 : p = .e22 :=
            hp.symm.trans ((listProd_eq_e22_iff (b :: t') hne).mpr (htail ▸ h2))
          rw [hp22]; rfl
        | cons c l₁' =>
          simp only [List.cons_append, List.cons.injEq] at hsplit
          rcases hsplit with ⟨hac, htail⟩
          have ha11 : a = .e11 := hac.trans (h1 c List.mem_cons_self)
          have hp12 : p = .e12 :=
            hih.mpr ⟨l₁', l₂, htail, fun x hx ↦ h1 x (List.mem_cons_of_mem c hx), h2⟩
          rw [ha11, hp12]; rfl

/-- Evaluating `FreeSemigroup.lift v w` in `BrandtB0` equals `listProd (w.toList.map v)`. -/
theorem lift_eq_listProd {α : Type*} (v : α → BrandtB0) (w : FreeSemigroup α) :
    FreeSemigroup.lift v w = listProd (w.toList.map v) (by simp) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => rfl
  | ih2 u w' ihu ihw =>
    rw [map_mul, ihu, ihw, ← listProd_append]
    exact listProd_eq_of_eq (by simp) _ _

end BrandtB0

/-! ### The Finite Equational System $\Sigma$ and Lemma 1 -/

/-- Identity (1) `\label{periodicity}`: $x^2 \approx x^3$. -/
def periodicityEq : addIdempSemiring.FinEquation :=
  ⟨1, powSuccTerm (.var 0) 1, powSuccTerm (.var 0) 2⟩

/-- Definitional characterization of `periodicityEq`. -/
theorem periodicityEq_def :
    periodicityEq = ⟨1, powSuccTerm (.var 0) 1, powSuccTerm (.var 0) 2⟩ := rfl

/-- Identity (2a) `\label{semigroup identities}`: $x^2 y^2 \approx y^2 x^2$. -/
def semigroupEq₁ : addIdempSemiring.FinEquation :=
  ⟨2, mulTerm (powSuccTerm (.var 0) 1) (powSuccTerm (.var 1) 1),
      mulTerm (powSuccTerm (.var 1) 1) (powSuccTerm (.var 0) 1)⟩

/-- Definitional characterization of `semigroupEq₁`. -/
theorem semigroupEq₁_def :
    semigroupEq₁ = ⟨2, mulTerm (powSuccTerm (.var 0) 1) (powSuccTerm (.var 1) 1),
      mulTerm (powSuccTerm (.var 1) 1) (powSuccTerm (.var 0) 1)⟩ := rfl

/-- Identity (2b) `\label{semigroup identities}`: $y^2 x^2 \approx x y x$. -/
def semigroupEq₂ : addIdempSemiring.FinEquation :=
  ⟨2, mulTerm (powSuccTerm (.var 1) 1) (powSuccTerm (.var 0) 1),
      mulTerm (mulTerm (.var 0) (.var 1)) (.var 0)⟩

/-- Definitional characterization of `semigroupEq₂`. -/
theorem semigroupEq₂_def :
    semigroupEq₂ = ⟨2, mulTerm (powSuccTerm (.var 1) 1) (powSuccTerm (.var 0) 1),
      mulTerm (mulTerm (.var 0) (.var 1)) (.var 0)⟩ := rfl

/-- Identity (3) `\label{square summand}`: $x + y^2 \approx x^2 y^2$. -/
def squareSummandEq : addIdempSemiring.FinEquation :=
  ⟨2, addTerm (.var 0) (powSuccTerm (.var 1) 1),
      mulTerm (powSuccTerm (.var 0) 1) (powSuccTerm (.var 1) 1)⟩

/-- Definitional characterization of `squareSummandEq`. -/
theorem squareSummandEq_def :
    squareSummandEq = ⟨2, addTerm (.var 0) (powSuccTerm (.var 1) 1),
      mulTerm (powSuccTerm (.var 0) 1) (powSuccTerm (.var 1) 1)⟩ := rfl

/-- Identity (4a) `\label{squaring eq}`: $x y + x \approx x y^2$. -/
def squaringEqLeft : addIdempSemiring.FinEquation :=
  ⟨2, addTerm (mulTerm (.var 0) (.var 1)) (.var 0),
      mulTerm (.var 0) (powSuccTerm (.var 1) 1)⟩

/-- Definitional characterization of `squaringEqLeft`. -/
theorem squaringEqLeft_def :
    squaringEqLeft = ⟨2, addTerm (mulTerm (.var 0) (.var 1)) (.var 0),
      mulTerm (.var 0) (powSuccTerm (.var 1) 1)⟩ := rfl

/-- Identity (4b) `\label{squaring eq}`: $y x + x \approx y^2 x$. -/
def squaringEqRight : addIdempSemiring.FinEquation :=
  ⟨2, addTerm (mulTerm (.var 1) (.var 0)) (.var 0),
      mulTerm (powSuccTerm (.var 1) 1) (.var 0)⟩

/-- Definitional characterization of `squaringEqRight`. -/
theorem squaringEqRight_def :
    squaringEqRight = ⟨2, addTerm (mulTerm (.var 1) (.var 0)) (.var 0),
      mulTerm (powSuccTerm (.var 1) 1) (.var 0)⟩ := rfl

/-- Identity (5) `\label{rook monoid}`: $x y + z y + z t \le x t$, encoded as
$(x y + z y + z t) + x t \approx x y + z y + z t$. -/
def rookMonoidEq : addIdempSemiring.FinEquation :=
  let lhs := addTerm (addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 2) (.var 1)))
    (mulTerm (.var 2) (.var 3))
  let rhs := mulTerm (.var 0) (.var 3)
  ⟨4, addTerm lhs rhs, lhs⟩

/-- Definitional characterization of `rookMonoidEq`. -/
theorem rookMonoidEq_def :
    rookMonoidEq =
      let lhs := addTerm (addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 2) (.var 1)))
        (mulTerm (.var 2) (.var 3))
      let rhs := mulTerm (.var 0) (.var 3)
      ⟨4, addTerm lhs rhs, lhs⟩ := rfl

/-- Optional left multiplication by `x` when `present = true`. -/
def optLeftMul {β : Type*} (present : Bool) (x y : addIdempSemiring.Term β) :
    addIdempSemiring.Term β :=
  if present then mulTerm x y else y

/-- Definitional characterization of `optLeftMul`. -/
theorem optLeftMul_def {β : Type*} (present : Bool) (x y : addIdempSemiring.Term β) :
    optLeftMul present x y = if present then mulTerm x y else y := rfl

/-- Optional right multiplication by `z` when `present = true`. -/
def optRightMul {β : Type*} (present : Bool) (y z : addIdempSemiring.Term β) :
    addIdempSemiring.Term β :=
  if present then mulTerm y z else y

/-- Definitional characterization of `optRightMul`. -/
theorem optRightMul_def {β : Type*} (present : Bool) (y z : addIdempSemiring.Term β) :
    optRightMul present y z = if present then mulTerm y z else y := rfl

/-- One of the 16 instances of Identity (6) `\label{crossing}`:
$x_1 y z_1 + x_2 y z_2 \le x_1 y z_2$, where booleans `(bx1, bz1, bx2, bz2)` indicate whether
each of $x_1, z_1, x_2, z_2$ is present (`true`) or empty (`false`). -/
def crossingFinEquation (b : Bool × Bool × Bool × Bool) : addIdempSemiring.FinEquation :=
  let x₁ : addIdempSemiring.Term (Fin 5) := .var 0
  let y : addIdempSemiring.Term (Fin 5) := .var 1
  let z₁ : addIdempSemiring.Term (Fin 5) := .var 2
  let x₂ : addIdempSemiring.Term (Fin 5) := .var 3
  let z₂ : addIdempSemiring.Term (Fin 5) := .var 4
  let t₁ := optRightMul b.2.1 (optLeftMul b.1 x₁ y) z₁
  let t₂ := optRightMul b.2.2.2 (optLeftMul b.2.2.1 x₂ y) z₂
  let t₃ := optRightMul b.2.2.2 (optLeftMul b.1 x₁ y) z₂
  ⟨5, addTerm (addTerm t₁ t₂) t₃, addTerm t₁ t₂⟩

/-- Definitional characterization of `crossingFinEquation`. -/
theorem crossingFinEquation_def (b : Bool × Bool × Bool × Bool) :
    crossingFinEquation b =
      let x₁ : addIdempSemiring.Term (Fin 5) := .var 0
      let y : addIdempSemiring.Term (Fin 5) := .var 1
      let z₁ : addIdempSemiring.Term (Fin 5) := .var 2
      let x₂ : addIdempSemiring.Term (Fin 5) := .var 3
      let z₂ : addIdempSemiring.Term (Fin 5) := .var 4
      let t₁ := optRightMul b.2.1 (optLeftMul b.1 x₁ y) z₁
      let t₂ := optRightMul b.2.2.2 (optLeftMul b.2.2.1 x₂ y) z₂
      let t₃ := optRightMul b.2.2.2 (optLeftMul b.1 x₁ y) z₂
      ⟨5, addTerm (addTerm t₁ t₂) t₃, addTerm t₁ t₂⟩ := rfl

/-- The finite system $\Sigma$ of identities (1)–(6) in Theorem 1. -/
def sigmaFinEquations : Finset addIdempSemiring.FinEquation :=
  {periodicityEq, semigroupEq₁, semigroupEq₂, squareSummandEq, squaringEqLeft,
   squaringEqRight, rookMonoidEq} ∪
    (Finset.univ.image crossingFinEquation)

/-- Definitional characterization of `sigmaFinEquations`. -/
theorem sigmaFinEquations_def :
    sigmaFinEquations =
      {periodicityEq, semigroupEq₁, semigroupEq₂, squareSummandEq, squaringEqLeft,
       squaringEqRight, rookMonoidEq} ∪
        (Finset.univ.image crossingFinEquation) := rfl

private theorem satisfies_rookMonoidEq_brandtB0 :
    SatisfiesEquation BrandtB0 rookMonoidEq.2.1 rookMonoidEq.2.2 := by
  rw [rookMonoidEq_def]
  intro v
  simp only [realize_addTerm, realize_mulTerm, Term.realize_var]
  generalize hx : v 0 = x; generalize hy : v 1 = y
  generalize hz : v 2 = z; generalize ht : v 3 = t
  cases x <;> cases y <;> cases z <;> cases t <;> rfl

private def evalOptLeft (b : Bool) (x y : BrandtB0) : BrandtB0 := if b then x * y else y
private def evalOptRight (b : Bool) (y z : BrandtB0) : BrandtB0 := if b then y * z else y

private lemma realize_optLeftMul (b : Bool) (x y : addIdempSemiring.Term (Fin 5))
    (v : Fin 5 → BrandtB0) :
    (optLeftMul b x y).realize v = evalOptLeft b (x.realize v) (y.realize v) := by
  cases b <;> rfl

private lemma realize_optRightMul (b : Bool) (y z : addIdempSemiring.Term (Fin 5))
    (v : Fin 5 → BrandtB0) :
    (optRightMul b y z).realize v = evalOptRight b (y.realize v) (z.realize v) := by
  cases b <;> rfl

private lemma evalOptLeft_eq_e11_iff (b : Bool) (x y : BrandtB0) :
    evalOptLeft b x y = .e11 ↔ (b = false ∧ y = .e11) ∨ (b = true ∧ x = .e11 ∧ y = .e11) := by
  cases b <;> cases x <;> cases y <;> decide

private lemma evalOptLeft_eq_e22_iff (b : Bool) (x y : BrandtB0) :
    evalOptLeft b x y = .e22 ↔ (b = false ∧ y = .e22) ∨ (b = true ∧ x = .e22 ∧ y = .e22) := by
  cases b <;> cases x <;> cases y <;> decide

private lemma evalOptLeft_eq_e12_iff (b : Bool) (x y : BrandtB0) :
    evalOptLeft b x y = .e12 ↔
      (b = false ∧ y = .e12) ∨ (b = true ∧ ((x = .e11 ∧ y = .e12) ∨ (x = .e12 ∧ y = .e22))) := by
  cases b <;> cases x <;> cases y <;> decide

private lemma evalOptRight_eq_e11_iff (b : Bool) (u z : BrandtB0) :
    evalOptRight b u z = .e11 ↔ (b = false ∧ u = .e11) ∨ (b = true ∧ u = .e11 ∧ z = .e11) := by
  cases b <;> cases u <;> cases z <;> decide

private lemma evalOptRight_eq_e22_iff (b : Bool) (u z : BrandtB0) :
    evalOptRight b u z = .e22 ↔ (b = false ∧ u = .e22) ∨ (b = true ∧ u = .e22 ∧ z = .e22) := by
  cases b <;> cases u <;> cases z <;> decide

private lemma evalOptRight_eq_e12_iff (b : Bool) (u z : BrandtB0) :
    evalOptRight b u z = .e12 ↔
      (b = false ∧ u = .e12) ∨ (b = true ∧ ((u = .e11 ∧ z = .e12) ∨ (u = .e12 ∧ z = .e22))) := by
  cases b <;> cases u <;> cases z <;> decide

private lemma crossing_eval_brandtB0 (bx1 bz1 bx2 bz2 : Bool) (x₁ y z₁ x₂ z₂ : BrandtB0) :
    let t₁ := evalOptRight bz1 (evalOptLeft bx1 x₁ y) z₁
    let t₂ := evalOptRight bz2 (evalOptLeft bx2 x₂ y) z₂
    let t₃ := evalOptRight bz2 (evalOptLeft bx1 x₁ y) z₂
    (t₁ + t₂) + t₃ = t₁ + t₂ := by
  intro t₁ t₂ t₃
  by_cases h12 : t₁ = t₂
  · rw [← h12, BrandtB0.add_self_eq]
    cases hval : t₁
    · exact BrandtB0.zero_add t₃
    · have hv2 : t₂ = .e11 := h12.symm.trans hval
      simp only [t₁, evalOptRight_eq_e11_iff, evalOptLeft_eq_e11_iff] at hval
      simp only [t₂, evalOptRight_eq_e11_iff, evalOptLeft_eq_e11_iff] at hv2
      have h13 : t₃ = .e11 := by
        simp only [t₃, evalOptRight_eq_e11_iff, evalOptLeft_eq_e11_iff]
        rcases hval with ⟨rfl, hx1y⟩ | ⟨rfl, hx1y, rfl⟩ <;>
          rcases hv2 with ⟨rfl, hx2y⟩ | ⟨rfl, hx2y, rfl⟩ <;> simp_all
      rw [h13, BrandtB0.add_self_eq]
    · have hv2 : t₂ = .e12 := h12.symm.trans hval
      simp only [t₁, evalOptRight_eq_e12_iff, evalOptLeft_eq_e12_iff,
        evalOptLeft_eq_e11_iff] at hval
      simp only [t₂, evalOptRight_eq_e12_iff, evalOptLeft_eq_e12_iff,
        evalOptLeft_eq_e11_iff] at hv2
      have h13 : t₃ = .e12 := by
        simp only [t₃, evalOptRight_eq_e12_iff, evalOptLeft_eq_e12_iff,
          evalOptLeft_eq_e11_iff]
        cases y <;> cases bx1 <;> cases bz1 <;> cases bx2 <;> cases bz2 <;> simp_all
      rw [h13, BrandtB0.add_self_eq]
    · have hv2 : t₂ = .e22 := h12.symm.trans hval
      simp only [t₁, evalOptRight_eq_e22_iff, evalOptLeft_eq_e22_iff] at hval
      simp only [t₂, evalOptRight_eq_e22_iff, evalOptLeft_eq_e22_iff] at hv2
      have h13 : t₃ = .e22 := by
        simp only [t₃, evalOptRight_eq_e22_iff, evalOptLeft_eq_e22_iff]
        rcases hval with ⟨rfl, hx1y⟩ | ⟨rfl, hx1y, rfl⟩ <;>
          rcases hv2 with ⟨rfl, hx2y⟩ | ⟨rfl, hx2y, rfl⟩ <;> simp_all
      rw [h13, BrandtB0.add_self_eq]
  · rw [BrandtB0.add_of_ne h12, BrandtB0.zero_add]

private theorem satisfies_crossingFinEquation_brandtB0 (b : Bool × Bool × Bool × Bool) :
    SatisfiesEquation BrandtB0 (crossingFinEquation b).2.1 (crossingFinEquation b).2.2 := by
  rcases b with ⟨bx1, bz1, bx2, bz2⟩
  rw [crossingFinEquation_def]
  intro v
  simp only [realize_addTerm, realize_optRightMul, realize_optLeftMul, Term.realize_var]
  exact crossing_eval_brandtB0 bx1 bz1 bx2 bz2 (v 0) (v 1) (v 2) (v 3) (v 4)

/-- **Lemma 1** (`\label{sigma holds in b0}`): The semiring $B_0$ satisfies every equation in
$\Sigma$ (and hence every equation in `aiAxioms ∪ sigmaFinEquations`). -/
theorem satisfies_sigmaFinEquations_brandtB0 :
    ∀ e ∈ (aiAxioms : Set addIdempSemiring.FinEquation) ∪ sigmaFinEquations,
      SatisfiesEquation BrandtB0 e.2.1 e.2.2 := by
  intro e he
  rcases he with hai | hsig
  · exact satisfies_aiAxioms e (Finset.mem_coe.mp hai)
  · simp only [sigmaFinEquations_def, Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hsig
    rcases hsig with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨b, rfl⟩
    · rw [periodicityEq_def]; intro v
      simp only [realize_powSuccTerm, Term.realize_var]
      generalize hx : v 0 = x; cases x <;> rfl
    · rw [semigroupEq₁_def]; intro v
      simp only [realize_mulTerm, realize_powSuccTerm, Term.realize_var]
      generalize hx : v 0 = x; generalize hy : v 1 = y; cases x <;> cases y <;> rfl
    · rw [semigroupEq₂_def]; intro v
      simp only [realize_mulTerm, realize_powSuccTerm, Term.realize_var]
      generalize hx : v 0 = x; generalize hy : v 1 = y; cases x <;> cases y <;> rfl
    · rw [squareSummandEq_def]; intro v
      simp only [realize_addTerm, realize_mulTerm, realize_powSuccTerm, Term.realize_var]
      generalize hx : v 0 = x; generalize hy : v 1 = y; cases x <;> cases y <;> rfl
    · rw [squaringEqLeft_def]; intro v
      simp only [realize_addTerm, realize_mulTerm, realize_powSuccTerm, Term.realize_var]
      generalize hx : v 0 = x; generalize hy : v 1 = y; cases x <;> cases y <;> rfl
    · rw [squaringEqRight_def]; intro v
      simp only [realize_addTerm, realize_mulTerm, realize_powSuccTerm, Term.realize_var]
      generalize hx : v 0 = x; generalize hy : v 1 = y; cases x <;> cases y <;> rfl
    · exact satisfies_rookMonoidEq_brandtB0
    · exact satisfies_crossingFinEquation_brandtB0 b

end Papers.arxiv_2305_17466
