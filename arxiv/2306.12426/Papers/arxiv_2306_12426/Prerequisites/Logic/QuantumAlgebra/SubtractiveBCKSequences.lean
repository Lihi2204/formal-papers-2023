module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zelent, "On Traczyk's BCK-sequences",
   arXiv:2306.12426, https://arxiv.org/abs/2306.12426, DOI:
   https://doi.org/10.2478/aupcsm-2022-0004. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.SubtractiveBCK
public import Mathlib.Data.Fintype.Option

/-!
# Top-Element Adjunction, Alternating BCK-Sequences, Prolongation, and Varieties $\mathbf{V}_n$

This module extends `PaperLib.Logic.QuantumAlgebra.SubtractiveBCK` with:
- Imai--Iséki axiom constructor (`SubtractiveBCKAlgebra.ofImaiIseki`) and order
  lemmas (`bckSub_eq_zero_of_le`, `le_of_bckSub_eq_zero`),
- bundled BCK-algebra isomorphisms (`BCKEquiv`) with `EquivLike`, `@[ext]`, and order/maximal
  element preservation (`BCKEquiv.map_le_iff`, `BCKEquiv.isMax_iff`),
- top-element adjunction $X \cup \{\top\}$ (`SubtractiveBCKAlgebra.WithTop`) and $k$-fold iterated
  top extensions (`WithTop.iterate`, `WithTop.iterateHom`, `WithTop.card_iterate`),
- Traczyk's iterated and coupled alternating BCK-sequences (`SubtractiveBCKAlgebra.bckSeq`,
  `SubtractiveBCKAlgebra.bckSeqX`, `SubtractiveBCKAlgebra.bckSeqY`), antitonicity and stabilization
  (`bckSeq_antitone`, `bckSeq_eq_of_eq_succ`), and the universal four-term alternating chains
  (`bckSeqX_four_chain`, `bckSeqY_four_chain`),
- prolongation predicates (`CanProlongStep4`, `CanProlong`), Traczyk's varieties $\mathbf{V}_n$
  (`IsNCommutative`, `IsStrictlyNCommutative`), Dudek's positive prolongation theorems for
  commutative and linearly ordered subtractive BCK-algebras (`canProlong_of_isCommutative`,
  `canProlong_of_linearOrder`), homomorphism/isomorphism invariance (`BCKHom.map_bckSeq`,
  `BCKHom.not_canProlongStep4_of_injective`, `BCKEquiv.isNCommutative_iff`), and a canonical
  nontrivial commutative linearly ordered witness on `Bool`.

## Main declarations

- `SubtractiveBCKAlgebra.ofImaiIseki`: constructor from Imai--Iséki's five axioms.
- `BCKEquiv`: bundled isomorphism of subtractive BCK-algebras.
- `SubtractiveBCKAlgebra.WithTop`, `SubtractiveBCKAlgebra.WithTop.iterate`,
  `SubtractiveBCKAlgebra.WithTop.iterateHom`, `SubtractiveBCKAlgebra.WithTop.card_iterate`:
  top-element adjunction and finite cardinality law.
- `SubtractiveBCKAlgebra.bckSeq`, `SubtractiveBCKAlgebra.bckSeqX`, `SubtractiveBCKAlgebra.bckSeqY`,
  `SubtractiveBCKAlgebra.bckSeqX_four_chain`, `SubtractiveBCKAlgebra.bckSeqY_four_chain`:
  iterated and coupled BCK-sequences and universal four-term chains.
- `SubtractiveBCKAlgebra.CanProlongStep4`, `SubtractiveBCKAlgebra.CanProlong`,
  `SubtractiveBCKAlgebra.IsNCommutative`, `SubtractiveBCKAlgebra.IsStrictlyNCommutative`,
  `SubtractiveBCKAlgebra.canProlong_of_isCommutative`,
  `SubtractiveBCKAlgebra.canProlong_of_linearOrder`: prolongation predicates, varieties
  $\mathbf{V}_n$, and Dudek's prolongation criteria.
-/

public section

universe u

namespace SubtractiveBCKAlgebra

section ConstructorAndHelpers

/-- Constructs a `SubtractiveBCKAlgebra` from Imai and Iséki's original five axioms
`((x · y) · (z · y)) · (x · z) = 0`, `(x · (x · y)) · y = 0`, `x · 0 = x`, `0 · x = 0`,
and `x · y = 0 → y · x = 0 → x = y`, together with `x ≤ y ↔ x · y = 0`. -/
@[expose, instance_reducible]
def ofImaiIseki {X : Type u} [Zero X] [LE X] (bckSub : X → X → X)
    (h1 : ∀ x y z : X, bckSub (bckSub (bckSub x y) (bckSub z y)) (bckSub x z) = 0)
    (h2 : ∀ x y : X, bckSub (bckSub x (bckSub x y)) y = 0)
    (h3 : ∀ x : X, bckSub x 0 = x)
    (h4 : ∀ x : X, bckSub 0 x = 0)
    (h5 : ∀ {x y : X}, bckSub x y = 0 → bckSub y x = 0 → x = y)
    (hle : ∀ x y : X, x ≤ y ↔ bckSub x y = 0) : SubtractiveBCKAlgebra X where
  bckSub := bckSub
  bckSub_trans x y z := by
    have hswap : ∀ a b c : X, bckSub (bckSub a b) c = 0 → bckSub (bckSub a c) b = 0 := by
      intro a b c habc
      have h_ac_aab : bckSub (bckSub a c) (bckSub a (bckSub a b)) = 0 := by
        have h := h1 a c (bckSub a b)
        rwa [habc, h3] at h
      have h := h1 (bckSub a c) b (bckSub a (bckSub a b))
      rwa [h2 a b, h3, h_ac_aab, h3] at h
    exact hswap (bckSub x y) (bckSub z y) (bckSub x z) (h1 x y z)
  bckSub_bckSub_self := h2
  bckSub_self x := by
    have h := h2 x 0
    rwa [h3, h3] at h
  zero_bckSub := h4
  bckSub_antisymm := h5
  le_iff_bckSub_eq_zero := hle

section Basic

variable {X : Type u} [SubtractiveBCKAlgebra X]

/-- Extracts `bckSub x y = 0` from `x ≤ y`. -/
theorem bckSub_eq_zero_of_le {x y : X} (h : x ≤ y) : bckSub x y = 0 :=
  (le_iff_bckSub_eq_zero x y).1 h

/-- Extracts `x ≤ y` from `bckSub x y = 0`. -/
theorem le_of_bckSub_eq_zero {x y : X} (h : bckSub x y = 0) : x ≤ y :=
  (le_iff_bckSub_eq_zero x y).2 h

end Basic

end ConstructorAndHelpers

end SubtractiveBCKAlgebra

/-! ### Bundled BCK-Algebra Isomorphisms -/

/-- A bundled isomorphism `e : A ≃ B` of subtractive BCK-algebras preserving `bckSub` and `0`. -/
structure BCKEquiv (A B : Type*) [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    extends A ≃ B, BCKHom A B

/-- Underlying bijection of a `BCKEquiv`. -/
add_decl_doc BCKEquiv.toEquiv

/-- Underlying `BCKHom` of a `BCKEquiv`. -/
add_decl_doc BCKEquiv.toBCKHom

namespace BCKEquiv

open SubtractiveBCKAlgebra

/-- Identity isomorphism on a subtractive BCK-algebra. -/
@[expose]
def refl (X : Type*) [SubtractiveBCKAlgebra X] : BCKEquiv X X where
  toEquiv := Equiv.refl X
  map_zero' := rfl
  map_bckSub' _ _ := rfl

section Basic

variable {A B C : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
  [SubtractiveBCKAlgebra C]

/-- `EquivLike` instance for `BCKEquiv`. -/
instance instEquivLike : EquivLike (BCKEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr
    exact Equiv.coe_fn_injective h₁

/-- Extensionality for `BCKEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : BCKEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_zero (e : BCKEquiv A B) : e 0 = 0 :=
  e.map_zero'

@[simp, grind =] theorem map_bckSub (e : BCKEquiv A B) (x y : A) :
    e (bckSub x y) = bckSub (e x) (e y) :=
  e.map_bckSub' x y

@[simp, grind =] theorem refl_apply (x : A) : refl A x = x := rfl

/-- Inverse of a BCK-algebra isomorphism. -/
@[expose]
def symm (e : BCKEquiv A B) : BCKEquiv B A where
  toEquiv := e.toEquiv.symm
  map_zero' := by
    apply e.toEquiv.injective
    change e.toEquiv (e.toEquiv.symm 0) = e.toEquiv 0
    rw [Equiv.apply_symm_apply]
    exact e.map_zero'.symm
  map_bckSub' u v := by
    apply e.toEquiv.injective
    change e.toEquiv (e.toEquiv.symm (bckSub u v)) =
      e.toEquiv (bckSub (e.toEquiv.symm u) (e.toEquiv.symm v))
    have hmul : ∀ a b : A, e.toEquiv (bckSub a b) =
        bckSub (e.toEquiv a) (e.toEquiv b) := e.map_bckSub'
    rw [hmul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

@[simp, grind =] theorem symm_apply_apply (e : BCKEquiv A B) (x : A) :
    (BCKEquiv.symm e) (e x) = x :=
  e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : BCKEquiv A B) (y : B) :
    e ((BCKEquiv.symm e) y) = y :=
  e.right_inv y

@[simp] theorem symm_symm (e : BCKEquiv A B) : BCKEquiv.symm (BCKEquiv.symm e) = e :=
  ext fun _ ↦ rfl

/-- Composition of BCK-algebra isomorphisms. -/
@[expose]
def trans (e₁ : BCKEquiv A B) (e₂ : BCKEquiv B C) : BCKEquiv A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_zero' := by
    change e₂ (e₁ 0) = 0
    rw [e₁.map_zero, e₂.map_zero]
  map_bckSub' x y := by
    change e₂ (e₁ (bckSub x y)) = bckSub (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_bckSub, e₂.map_bckSub]

@[simp, grind =] theorem trans_apply (e₁ : BCKEquiv A B) (e₂ : BCKEquiv B C) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp] theorem coe_toHom (e : BCKEquiv A B) (x : A) : e.toBCKHom x = e x := rfl

/-- A `BCKEquiv` preserves and reflects the BCK partial order `≤`. -/
@[simp, grind =] theorem map_le_iff (e : BCKEquiv A B) (x y : A) :
    e x ≤ e y ↔ x ≤ y := by
  constructor
  · intro h
    simpa [coe_toHom, symm_apply_apply] using (BCKEquiv.symm e).toBCKHom.map_le h
  · exact e.toBCKHom.map_le

/-- Isomorphic subtractive BCK-algebras have the same maximal-element predicate. -/
theorem isMax_iff (e : BCKEquiv A B) (x : A) :
    (∀ z : A, x ≤ z → z = x) ↔ (∀ w : B, e x ≤ w → w = e x) := by
  constructor
  · intro hx w hw
    have h1 : x ≤ (BCKEquiv.symm e) w := by
      simpa [coe_toHom, symm_apply_apply] using (BCKEquiv.symm e).toBCKHom.map_le hw
    have h2 := hx ((BCKEquiv.symm e) w) h1
    simpa [apply_symm_apply] using congrArg e h2
  · intro hy z hz
    exact e.toEquiv.injective (hy (e z) (e.toBCKHom.map_le hz))

end Basic

end BCKEquiv

/-! ### Top-Element Adjunction -/

namespace SubtractiveBCKAlgebra

/-- Top-element adjunction $X \cup \{\top\}$ of a subtractive BCK-algebra `X`. -/
inductive WithTop (X : Type u) : Type u
  /-- Embedded element of `X`. -/
  | coe : X → WithTop X
  /-- Adjoined greatest element $\top$. -/
  | top : WithTop X
  deriving DecidableEq

namespace WithTop

instance instCoe (X : Type u) : Coe X (WithTop X) := ⟨WithTop.coe⟩

instance instTop (X : Type u) : Top (WithTop X) := ⟨WithTop.top⟩

instance instZero (X : Type u) [Zero X] : Zero (WithTop X) := ⟨WithTop.coe 0⟩

section Defs

variable {X : Type u} [SubtractiveBCKAlgebra X]

/-- BCK subtraction on `WithTop X`: `x * y = x · y` on `X`, `x * ⊤ = 0`, and `⊤ * y = ⊤` for
`y ∈ X`. -/
@[expose]
def sub : WithTop X → WithTop X → WithTop X
  | coe x, coe y => coe (bckSub x y)
  | _, top => coe 0
  | top, coe _ => top

/-- Induced partial order on `WithTop X`. -/
@[expose]
def le : WithTop X → WithTop X → Prop
  | _, top => True
  | top, coe _ => False
  | coe x, coe y => x ≤ y

instance instLE : LE (WithTop X) := ⟨le⟩

/-- `WithTop X` is a `SubtractiveBCKAlgebra` with `0 = coe 0` and greatest element `top`. -/
instance instSubtractiveBCKAlgebra : SubtractiveBCKAlgebra (WithTop X) where
  bckSub := sub
  bckSub_trans x y z := by
    cases x with
    | top =>
      cases y with
      | top => cases z <;> simp [sub] <;> rfl
      | coe y => cases z <;> simp [sub] <;> rfl
    | coe x =>
      cases y with
      | top => cases z <;> simp [sub] <;> rfl
      | coe y =>
        cases z with
        | top => rfl
        | coe z => exact congrArg coe (bckSub_trans x y z)
  bckSub_bckSub_self x y := by
    cases x with
    | top => cases y <;> simp [sub] <;> rfl
    | coe x =>
      cases y with
      | top => simp [sub]; rfl
      | coe y => exact congrArg coe (bckSub_bckSub_self x y)
  bckSub_self x := by
    cases x with
    | top => rfl
    | coe x => exact congrArg coe (bckSub_self x)
  zero_bckSub x := by
    cases x with
    | top => rfl
    | coe x => exact congrArg coe (zero_bckSub x)
  bckSub_antisymm {x y} hxy hyx := by
    cases x with
    | top =>
      cases y with
      | top => rfl
      | coe y => exact False.elim (by cases hxy)
    | coe x =>
      cases y with
      | top => exact False.elim (by cases hyx)
      | coe y => exact congrArg coe (bckSub_antisymm (coe.inj hxy) (coe.inj hyx))
  le_iff_bckSub_eq_zero x y := by
    cases x with
    | top =>
      cases y with
      | top => exact ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
      | coe y => exact ⟨False.elim, fun h ↦ False.elim (by cases h)⟩
    | coe x =>
      cases y with
      | top => exact ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
      | coe y =>
        change x ≤ y ↔ coe (bckSub x y) = (coe 0 : WithTop X)
        rw [le_iff_bckSub_eq_zero, coe.injEq]

@[simp, grind =] theorem coe_zero : (coe (0 : X) : WithTop X) = 0 := rfl

@[simp, grind =] theorem coe_bckSub (x y : X) :
    bckSub (coe x : WithTop X) (coe y) = coe (bckSub x y) := rfl

@[simp, grind =] theorem bckSub_top (x : WithTop X) :
    bckSub x (top : WithTop X) = 0 := by cases x <;> rfl

@[simp, grind =] theorem top_bckSub_coe (y : X) :
    bckSub (top : WithTop X) (coe y) = top := rfl

@[simp, grind =] theorem coe_le_coe (x y : X) :
    (coe x : WithTop X) ≤ coe y ↔ x ≤ y := Iff.rfl

@[simp] theorem le_top (x : WithTop X) : x ≤ (top : WithTop X) := by
  cases x <;> trivial

@[simp] theorem not_top_le_coe (x : X) : ¬ ((top : WithTop X) ≤ coe x) :=
  False.elim

/-- Canonical injective BCK-homomorphism embedding `X` into `WithTop X`. -/
@[expose]
def coeHom : BCKHom X (WithTop X) where
  toFun := coe
  map_zero' := rfl
  map_bckSub' _ _ := rfl

@[simp, grind =] theorem coeHom_apply (x : X) : coeHom x = coe x := rfl

/-- The canonical inclusion `coeHom` into `WithTop X` is injective. -/
theorem coeHom_injective : Function.Injective (coeHom (X := X)) :=
  fun _ _ h ↦ coe.inj h

/-- Image of `X` inside `WithTop X` as a `BCKSubalgebra`. -/
def baseSubalgebra : BCKSubalgebra (WithTop X) where
  carrier := Set.range coe
  zero_mem' := ⟨0, rfl⟩
  bckSub_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨bckSub x y, rfl⟩

@[simp] theorem mem_baseSubalgebra (x : WithTop X) :
    x ∈ (baseSubalgebra : BCKSubalgebra (WithTop X)) ↔ x ≠ top := by
  change x ∈ Set.range (coe : X → WithTop X) ↔ x ≠ top
  cases x with
  | coe a => simp
  | top => simp

/-- Iterated top-element adjunction adjoining `k` fresh top elements above `X`. -/
@[expose]
def iterate (X : Type u) : ℕ → Type u
  | 0 => X
  | k + 1 => WithTop (iterate X k)

theorem iterate_zero (X : Type u) : iterate X 0 = X := rfl

theorem iterate_succ (X : Type u) (k : ℕ) :
    iterate X (k + 1) = WithTop (iterate X k) := rfl

/-- `SubtractiveBCKAlgebra` instance on `WithTop.iterate X k`. -/
instance instSubtractiveBCKAlgebraIterate : (k : ℕ) → SubtractiveBCKAlgebra (iterate X k)
  | 0 => ‹SubtractiveBCKAlgebra X›
  | k + 1 => @WithTop.instSubtractiveBCKAlgebra (iterate X k) (instSubtractiveBCKAlgebraIterate k)

/-- Canonical BCK-homomorphism embedding `X` into `WithTop.iterate X k`. -/
@[expose]
def iterateHom : (k : ℕ) → BCKHom X (iterate X k)
  | 0 => BCKHom.id X
  | k + 1 =>
    let _ : SubtractiveBCKAlgebra (iterate X k) := instSubtractiveBCKAlgebraIterate k
    (WithTop.coeHom (X := iterate X k)).comp (iterateHom k)

theorem iterateHom_zero (x : X) : iterateHom (X := X) 0 x = x := rfl

theorem iterateHom_succ (k : ℕ) (x : X) :
    iterateHom (X := X) (k + 1) x = coe (iterateHom (X := X) k x) := rfl

/-- The canonical embedding `iterateHom k` is injective. -/
theorem iterateHom_injective (k : ℕ) : Function.Injective (iterateHom (X := X) k) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih =>
    intro a b hab
    exact ih (coe.inj hab)

end Defs

section Card

variable {X : Type u}

/-- Equivalence between `WithTop X` and `Option X`. -/
@[expose]
def equivOption (X : Type u) : WithTop X ≃ Option X where
  toFun
    | coe x => some x
    | top => none
  invFun
    | some x => coe x
    | none => top
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- `Fintype` instance on `WithTop X` when `X` is finite. -/
instance instFintype [Fintype X] : Fintype (WithTop X) :=
  Fintype.ofEquiv (Option X) (equivOption X).symm

/-- `WithTop X` has cardinality `Fintype.card X + 1` when `X` is finite. -/
@[simp] theorem card_eq_succ [Fintype X] : Fintype.card (WithTop X) = Fintype.card X + 1 := by
  rw [Fintype.card_congr (equivOption X), Fintype.card_option]

/-- `Fintype` instance on `WithTop.iterate X k` when `X` is finite. -/
instance instFintypeIterate [Fintype X] : (k : ℕ) → Fintype (iterate X k)
  | 0 => ‹Fintype X›
  | k + 1 => @WithTop.instFintype (iterate X k) (instFintypeIterate k)

/-- Cardinality of `WithTop.iterate X k` is `Fintype.card X + k`. -/
@[simp] theorem card_iterate [Fintype X] (k : ℕ) :
    Fintype.card (iterate X k) = Fintype.card X + k := by
  induction k with
  | zero => exact (Nat.add_zero _).symm
  | succ k ih =>
    change Fintype.card (WithTop (iterate X k)) = Fintype.card X + (k + 1)
    rw [card_eq_succ, ih, Nat.add_assoc]

end Card

end WithTop

/-! ### Traczyk's BCK-Sequences, Prolongation, and Varieties $\mathbf{V}_n$ -/

section Sequences

variable {X : Type u} [SubtractiveBCKAlgebra X]

/-- Traczyk's iterated BCK-sequence starting from `(a, b)`:
$s_0 = a$, $s_1 = b$, and $s_{k+2} = s_k \cdot (s_k \cdot s_{k+1})$. -/
@[expose]
def bckSeq (a b : X) : ℕ → X
  | 0 => a
  | 1 => b
  | k + 2 => bckSub (bckSeq a b k) (bckSub (bckSeq a b k) (bckSeq a b (k + 1)))

@[simp, grind =] theorem bckSeq_zero (a b : X) : bckSeq a b 0 = a := rfl

@[simp, grind =] theorem bckSeq_one (a b : X) : bckSeq a b 1 = b := rfl

@[simp, grind =] theorem bckSeq_add_two (a b : X) (k : ℕ) :
    bckSeq a b (k + 2) = bckSub (bckSeq a b k) (bckSub (bckSeq a b k) (bckSeq a b (k + 1))) := rfl

/-- First coupled BCK-sequence $(x_k)$ for $(x, y)$: $x_0 = x$, $x_1 = y \cdot (y \cdot x)$,
$x_{k+2} = x_k \cdot (x_k \cdot x_{k+1})$. -/
@[expose]
def bckSeqX (x y : X) : ℕ → X := bckSeq x (bckSub y (bckSub y x))

/-- Second coupled BCK-sequence $(y_k)$ for $(x, y)$: $y_0 = y$, $y_1 = x \cdot (x \cdot y)$,
$y_{k+2} = y_k \cdot (y_k \cdot y_{k+1})$. -/
@[expose]
def bckSeqY (x y : X) : ℕ → X := bckSeq y (bckSub x (bckSub x y))

theorem bckSeqX_def (x y : X) (k : ℕ) : bckSeqX x y k = bckSeq x (bckSub y (bckSub y x)) k := rfl

theorem bckSeqY_def (x y : X) (k : ℕ) : bckSeqY x y k = bckSeq y (bckSub x (bckSub x y)) k := rfl

@[simp, grind =] theorem bckSeqX_zero (x y : X) : bckSeqX x y 0 = x := rfl

@[simp, grind =] theorem bckSeqX_one (x y : X) : bckSeqX x y 1 = bckSub y (bckSub y x) := rfl

@[simp, grind =] theorem bckSeqX_add_two (x y : X) (k : ℕ) :
    bckSeqX x y (k + 2) =
      bckSub (bckSeqX x y k) (bckSub (bckSeqX x y k) (bckSeqX x y (k + 1))) := rfl

@[simp, grind =] theorem bckSeqY_zero (x y : X) : bckSeqY x y 0 = y := rfl

@[simp, grind =] theorem bckSeqY_one (x y : X) : bckSeqY x y 1 = bckSub x (bckSub x y) := rfl

@[simp, grind =] theorem bckSeqY_add_two (x y : X) (k : ℕ) :
    bckSeqY x y (k + 2) =
      bckSub (bckSeqY x y k) (bckSub (bckSeqY x y k) (bckSeqY x y (k + 1))) := rfl

/-- Symmetry between the two coupled BCK-sequences: `bckSeqY x y k = bckSeqX y x k`. -/
theorem bckSeqY_eq_bckSeqX_swap (x y : X) (k : ℕ) :
    bckSeqY x y k = bckSeqX y x k := rfl

/-- Stepwise decrease of `bckSeq` for all indices `k ≥ 1`: $s_{k+2} \le s_{k+1}$. -/
theorem bckSeq_succ_le_of_pos (a b : X) (k : ℕ) :
    bckSeq a b (k + 2) ≤ bckSeq a b (k + 1) :=
  bckSub_bckSub_le (bckSeq a b k) (bckSeq a b (k + 1))

/-- Stepwise decrease of `bckSeq a b` when $b \le a$. -/
theorem bckSeq_succ_le {a b : X} (h : b ≤ a) (k : ℕ) :
    bckSeq a b (k + 1) ≤ bckSeq a b k := by
  cases k with
  | zero => exact h
  | succ k => exact bckSeq_succ_le_of_pos a b k

/-- Full antitonicity of `bckSeq a b` when $b \le a$. -/
theorem bckSeq_antitone {a b : X} (h : b ≤ a) {i j : ℕ} (hij : i ≤ j) :
    bckSeq a b j ≤ bckSeq a b i := by
  induction hij with
  | refl => exact le_refl _
  | @step m _ ih => exact le_trans (bckSeq_succ_le h m) ih

/-- Once `bckSeq a b n = bckSeq a b (n + 1)`, the sequence stabilizes at all $k \ge n$. -/
theorem bckSeq_eq_of_eq_succ {a b : X} {n : ℕ} (h : bckSeq a b n = bckSeq a b (n + 1)) :
    ∀ {k : ℕ}, n ≤ k → bckSeq a b k = bckSeq a b n := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    match d with
    | 0 => rfl
    | 1 => exact h.symm
    | d + 2 =>
      rw [show n + (d + 2) = (n + d) + 2 by omega, bckSeq_add_two]
      rw [ih d (by omega), show n + d + 1 = n + (d + 1) by omega, ih (d + 1) (by omega),
        bckSub_self, bckSub_zero]

/-- If `bckSeq a b` stabilizes at step `n`, then `bckSeq a b m = bckSeq a b (m + 1)` for `m ≥ n`. -/
theorem bckSeq_eq_succ_of_le {a b : X} {n m : ℕ} (hnm : n ≤ m)
    (h : bckSeq a b n = bckSeq a b (n + 1)) : bckSeq a b m = bckSeq a b (m + 1) := by
  rw [bckSeq_eq_of_eq_succ h hnm, bckSeq_eq_of_eq_succ h (Nat.le_succ_of_le hnm)]

/-- Universal inequality $y_1 \le x_0$ in the $x$-initiated alternating BCK-chain. -/
theorem bckSeqY_one_le_bckSeqX_zero (x y : X) : bckSeqY x y 1 ≤ bckSeqX x y 0 :=
  bckSub_le_self x (bckSub x y)

/-- Universal inequality $x_2 \le y_1$ in the $x$-initiated alternating BCK-chain. -/
theorem bckSeqX_two_le_bckSeqY_one (x y : X) : bckSeqX x y 2 ≤ bckSeqY x y 1 := by
  simp only [bckSeqX_add_two, bckSeqX_zero, bckSeqY_one]
  exact bckSub_anti_left (bckSub_anti_left (bckSub_le_self y (bckSub y x)) x) x

/-- Universal inequality $y_3 \le x_2$ in the $x$-initiated alternating BCK-chain. -/
theorem bckSeqY_three_le_bckSeqX_two (x y : X) : bckSeqY x y 3 ≤ bckSeqX x y 2 := by
  have hy2_le_x1 : bckSeqY x y 2 ≤ bckSeqX x y 1 := bckSeqX_two_le_bckSeqY_one y x
  have hstep2 : bckSub x (bckSub x (bckSeqY x y 2)) ≤ bckSeqX x y 2 := by
    simp only [bckSeqX_add_two, bckSeqX_zero]
    exact bckSub_anti_left (bckSub_anti_left hy2_le_x1 x) x
  have hstep1 : bckSeqY x y 3 ≤ bckSub x (bckSub x (bckSeqY x y 2)) := by
    simp only [bckSeqY_add_two, bckSeqY_one]
    rw [le_iff_bckSub_eq_zero, bckSub_left_comm]
    rw [← le_iff_bckSub_eq_zero]
    have h1 : bckSub (bckSub x (bckSub x y)) (bckSub x (bckSub x (bckSeqY x y 2))) ≤
        bckSub (bckSub x (bckSeqY x y 2)) (bckSub x y) :=
      le_of_bckSub_eq_zero (bckSub_trans x (bckSub x y) (bckSub x (bckSeqY x y 2)))
    rwa [bckSub_left_comm x (bckSeqY x y 2) (bckSub x y)] at h1
  exact le_trans hstep1 hstep2

/-- Universal $x$-initiated four-term alternating chain: $x_0 \ge y_1 \ge x_2 \ge y_3$. -/
theorem bckSeqX_four_chain (x y : X) :
    bckSeqY x y 1 ≤ bckSeqX x y 0 ∧
      bckSeqX x y 2 ≤ bckSeqY x y 1 ∧
      bckSeqY x y 3 ≤ bckSeqX x y 2 :=
  ⟨bckSeqY_one_le_bckSeqX_zero x y, bckSeqX_two_le_bckSeqY_one x y,
    bckSeqY_three_le_bckSeqX_two x y⟩

/-- Universal $y$-initiated four-term alternating chain: $y_0 \ge x_1 \ge y_2 \ge x_3$. -/
theorem bckSeqY_four_chain (x y : X) :
    bckSeqX x y 1 ≤ bckSeqY x y 0 ∧
      bckSeqY x y 2 ≤ bckSeqX x y 1 ∧
      bckSeqX x y 3 ≤ bckSeqY x y 2 :=
  bckSeqX_four_chain y x

/-- Prolongability at step $4$ for $(x, y)$: $x_4 \le y_3$ and $y_4 \le x_3$. -/
@[expose]
def CanProlongStep4 (x y : X) : Prop :=
  bckSeqX x y 4 ≤ bckSeqY x y 3 ∧ bckSeqY x y 4 ≤ bckSeqX x y 3

theorem canProlongStep4_def (x y : X) :
    CanProlongStep4 x y ↔ bckSeqX x y 4 ≤ bckSeqY x y 3 ∧ bckSeqY x y 4 ≤ bckSeqX x y 3 :=
  Iff.rfl

/-- Indefinite prolongability of the coupled alternating BCK-chains for $(x, y)$:
$x_{2m} \ge y_{2m+1} \ge x_{2m+2}$ and $y_{2m} \ge x_{2m+1} \ge y_{2m+2}$ for all $m$. -/
@[expose]
def CanProlong (x y : X) : Prop :=
  ∀ m : ℕ,
    bckSeqY x y (2 * m + 1) ≤ bckSeqX x y (2 * m) ∧
      bckSeqX x y (2 * m + 2) ≤ bckSeqY x y (2 * m + 1) ∧
      bckSeqX x y (2 * m + 1) ≤ bckSeqY x y (2 * m) ∧
      bckSeqY x y (2 * m + 2) ≤ bckSeqX x y (2 * m + 1)

theorem canProlong_def (x y : X) :
    CanProlong x y ↔
      ∀ m : ℕ,
        bckSeqY x y (2 * m + 1) ≤ bckSeqX x y (2 * m) ∧
          bckSeqX x y (2 * m + 2) ≤ bckSeqY x y (2 * m + 1) ∧
          bckSeqX x y (2 * m + 1) ≤ bckSeqY x y (2 * m) ∧
          bckSeqY x y (2 * m + 2) ≤ bckSeqX x y (2 * m + 1) :=
  Iff.rfl

/-- Indefinite prolongability implies step-4 prolongability (taking $m = 1$). -/
theorem CanProlong.step4 {x y : X} (h : CanProlong x y) : CanProlongStep4 x y :=
  ⟨(h 1).2.1, (h 1).2.2.2⟩

end Sequences

section VarietiesAndDudek

/-- Membership in Traczyk's variety $\mathbf{V}_n$ of at-most-$n$-commutative BCK-algebras:
for every $x_0, x_1 \in X$ with $x_1 \le x_0$, the iterated sequence satisfies $x_n = x_{n+1}$. -/
@[expose]
def IsNCommutative (X : Type*) [SubtractiveBCKAlgebra X] (n : ℕ) : Prop :=
  ∀ x₀ x₁ : X, x₁ ≤ x₀ → bckSeq x₀ x₁ n = bckSeq x₀ x₁ (n + 1)

/-- Strict $n$-commutativity: `X` belongs to $\mathbf{V}_n$ and $n$ is minimal with this property
(i.e. `X` does not belong to $\mathbf{V}_m$ for any $m < n$). -/
@[expose]
def IsStrictlyNCommutative (X : Type*) [SubtractiveBCKAlgebra X] (n : ℕ) : Prop :=
  IsNCommutative X n ∧ ∀ m < n, ¬ IsNCommutative X m

variable {X : Type u} [SubtractiveBCKAlgebra X]

theorem isNCommutative_def (n : ℕ) :
    IsNCommutative X n ↔ ∀ x₀ x₁ : X, x₁ ≤ x₀ → bckSeq x₀ x₁ n = bckSeq x₀ x₁ (n + 1) :=
  Iff.rfl

theorem isStrictlyNCommutative_def (n : ℕ) :
    IsStrictlyNCommutative X n ↔ IsNCommutative X n ∧ ∀ m < n, ¬ IsNCommutative X m :=
  Iff.rfl

/-- Monotonicity of the varieties $\mathbf{V}_n$: if $n \le m$,
then $\mathbf{V}_n \subseteq \mathbf{V}_m$. -/
theorem IsNCommutative.mono {n m : ℕ} (hnm : n ≤ m) (h : IsNCommutative X n) :
    IsNCommutative X m :=
  fun x₀ x₁ hx ↦ bckSeq_eq_succ_of_le hnm (h x₀ x₁ hx)

/-- Every commutative subtractive BCK-algebra belongs to $\mathbf{V}_1$. -/
theorem isNCommutative_one_of_isCommutative (hC : IsCommutative X) : IsNCommutative X 1 := by
  intro x₀ x₁ hx
  change x₁ = bckSub x₀ (bckSub x₀ x₁)
  have hc : bckMeet x₀ x₁ = bckMeet x₁ x₀ := hC x₀ x₁
  simp only [bckMeet_def] at hc
  rw [← hc, bckSub_eq_zero_of_le hx, bckSub_zero]

/-- Characterization $\mathbf{V}_1$: `IsNCommutative X 1 ↔ IsCommutative X`. -/
theorem isNCommutative_one_iff_isCommutative : IsNCommutative X 1 ↔ IsCommutative X := by
  refine ⟨fun h1 x y ↦ ?_, isNCommutative_one_of_isCommutative⟩
  have hle : ∀ a b : X, bckSub b (bckSub b a) ≤ bckSub a (bckSub a b) := by
    intro a b
    have hba_a : bckSub b (bckSub b a) ≤ a := bckSub_bckSub_le b a
    have hba_b : bckSub b (bckSub b a) ≤ b := bckSub_le_self b (bckSub b a)
    have hstep := h1 a (bckSub b (bckSub b a)) hba_a
    change bckSub b (bckSub b a) = bckSub a (bckSub a (bckSub b (bckSub b a))) at hstep
    rw [hstep]
    exact bckSub_anti_left (bckSub_anti_left hba_b a) a
  exact le_antisymm (hle x y) (hle y x)

/-- Dudek's theorem (commutative case): in any commutative subtractive BCK-algebra, the coupled
alternating BCK-sequences prolong indefinitely for all $x, y \in X$. -/
theorem canProlong_of_isCommutative (hC : IsCommutative X) (x y : X) : CanProlong x y := by
  have hx1_eq_y1 : bckSeqX x y 1 = bckSeqY x y 1 := by
    simpa [bckSeqX_one, bckSeqY_one, bckMeet_def] using (hC x y)
  have hx_stab : ∀ k ≥ 1, bckSeqX x y k = bckSeqX x y 1 := by
    have h12 : bckSeqX x y 1 = bckSeqX x y 2 :=
      isNCommutative_one_of_isCommutative hC x (bckSeqX x y 1) (bckSub_bckSub_le y x)
    intro k hk
    exact bckSeq_eq_of_eq_succ h12 hk
  have hy_stab : ∀ k ≥ 1, bckSeqY x y k = bckSeqX x y 1 := by
    have h12 : bckSeqY x y 1 = bckSeqY x y 2 :=
      isNCommutative_one_of_isCommutative hC y (bckSeqY x y 1) (bckSub_bckSub_le x y)
    intro k hk
    calc
      bckSeqY x y k = bckSeqY x y 1 := bckSeq_eq_of_eq_succ h12 hk
      _ = bckSeqX x y 1 := hx1_eq_y1.symm
  intro m
  cases m with
  | zero =>
    refine ⟨bckSeqY_one_le_bckSeqX_zero x y, bckSeqX_two_le_bckSeqY_one x y,
      bckSeqY_one_le_bckSeqX_zero y x, bckSeqX_two_le_bckSeqY_one y x⟩
  | succ m =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hy_stab (2 * (m + 1) + 1) (by omega), hx_stab (2 * (m + 1)) (by omega)]
      exact le_refl _
    · rw [hx_stab (2 * (m + 1) + 2) (by omega), hy_stab (2 * (m + 1) + 1) (by omega)]
      exact le_refl _
    · rw [hx_stab (2 * (m + 1) + 1) (by omega), hy_stab (2 * (m + 1)) (by omega)]
      exact le_refl _
    · rw [hy_stab (2 * (m + 1) + 2) (by omega), hx_stab (2 * (m + 1) + 1) (by omega)]
      exact le_refl _

/-- Dudek's theorem (linearly ordered case): if the induced order on `X` is total
($\forall a, b,\ a \le b \lor b \le a$), then the coupled alternating BCK-sequences prolong
indefinitely for all $x, y \in X$. -/
theorem canProlong_of_linearOrder (hLin : ∀ a b : X, a ≤ b ∨ b ≤ a) (x y : X) :
    CanProlong x y := by
  have haux : ∀ a b : X, a ≤ b →
      (∀ k : ℕ, bckSeqY a b (k + 1) = bckSeqX a b k) ∧
      (∀ {i j : ℕ}, i ≤ j → bckSeqX a b j ≤ bckSeqX a b i) := by
    intro a b hab
    have hxy : bckSeqX a b 1 ≤ bckSeqX a b 0 := bckSub_bckSub_le b a
    have hshift : ∀ k : ℕ, bckSeqY a b (k + 1) = bckSeqX a b k := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        match k with
        | 0 =>
          change bckSub a (bckSub a b) = a
          rw [bckSub_eq_zero_of_le hab, bckSub_zero]
        | 1 =>
          change bckSub b (bckSub b (bckSub a (bckSub a b))) = bckSub b (bckSub b a)
          rw [bckSub_eq_zero_of_le hab, bckSub_zero]
        | k + 2 =>
          rw [show k + 2 + 1 = (k + 1) + 2 by omega, bckSeqY_add_two, bckSeqX_add_two]
          rw [ih k (by omega), ih (k + 1) (by omega)]
    exact ⟨hshift, fun hij ↦ bckSeq_antitone hxy hij⟩
  rcases hLin x y with hxy | hyx
  · obtain ⟨hshift, hanti⟩ := haux x y hxy
    intro m
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hshift (2 * m)]; exact le_refl _
    · rw [hshift (2 * m)]; exact hanti (by omega)
    · cases m with
      | zero => exact bckSeqY_one_le_bckSeqX_zero y x
      | succ m =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, hshift (2 * m + 1)]
        exact hanti (by omega)
    · rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, hshift (2 * m + 1)]
      exact le_refl _
  · obtain ⟨hshift, hanti⟩ := haux y x hyx
    intro m
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases m with
      | zero => exact bckSeqY_one_le_bckSeqX_zero x y
      | succ m =>
        rw [show bckSeqX x y (2 * (m + 1)) = bckSeqY y x ((2 * m + 1) + 1) by rfl,
          hshift (2 * m + 1)]
        exact hanti (by omega)
    · rw [show bckSeqX x y (2 * m + 2) = bckSeqY y x ((2 * m + 1) + 1) by rfl,
        hshift (2 * m + 1)]
      exact le_refl _
    · rw [show bckSeqX x y (2 * m + 1) = bckSeqY y x (2 * m + 1) by rfl, hshift (2 * m)]
      exact le_refl _
    · rw [show bckSeqX x y (2 * m + 1) = bckSeqY y x (2 * m + 1) by rfl, hshift (2 * m)]
      exact hanti (by omega)

/-- Non-vacuity witness: `Bool` equipped with `OrderBot.toSubtractiveBCKAlgebra Bool` is a
nontrivial commutative linearly ordered subtractive BCK-algebra. -/
theorem exists_nontrivial_commutative_linear :
    ∃ (X : Type) (_ : SubtractiveBCKAlgebra X), Nontrivial X ∧ IsCommutative X ∧
      (∀ a b : X, a ≤ b ∨ b ≤ a) := by
  let inst : SubtractiveBCKAlgebra Bool := OrderBot.toSubtractiveBCKAlgebra Bool
  refine ⟨Bool, inst, inferInstance, ?_, ?_⟩
  · intro x y; cases x <;> cases y <;> rfl
  · intro a b; cases a <;> cases b <;> decide

end VarietiesAndDudek

end SubtractiveBCKAlgebra

/-! ### Morphism and Isomorphism Invariance for Sequences and Varieties -/

namespace BCKHom

open SubtractiveBCKAlgebra

section Sequences

variable {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]

/-- Every BCK-homomorphism commutes with `bckSeq`. -/
@[simp, grind =] theorem map_bckSeq (f : BCKHom A B) (a b : A) (k : ℕ) :
    f (bckSeq a b k) = bckSeq (f a) (f b) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [bckSeq_add_two, f.map_bckSub]
      rw [ih k (by omega), ih (k + 1) (by omega)]

/-- Every BCK-homomorphism commutes with `bckSeqX`. -/
@[simp, grind =] theorem map_bckSeqX (f : BCKHom A B) (x y : A) (k : ℕ) :
    f (bckSeqX x y k) = bckSeqX (f x) (f y) k := by
  simp only [bckSeqX_def, map_bckSeq, f.map_bckSub]

/-- Every BCK-homomorphism commutes with `bckSeqY`. -/
@[simp, grind =] theorem map_bckSeqY (f : BCKHom A B) (x y : A) (k : ℕ) :
    f (bckSeqY x y k) = bckSeqY (f x) (f y) k := by
  simp only [bckSeqY_def, map_bckSeq, f.map_bckSub]

/-- An injective `BCKHom` reflects non-inequality `¬ (a ≤ b)`. -/
theorem not_le_of_injective (f : BCKHom A B) (hf : Function.Injective f) {a b : A}
    (h : ¬ (a ≤ b)) : ¬ (f a ≤ f b) := by
  intro h'
  apply h
  apply le_of_bckSub_eq_zero
  apply hf
  rw [f.map_bckSub, f.map_zero]
  exact bckSub_eq_zero_of_le h'

/-- If `f : BCKHom A B` is injective and `(x, y)` fails step-4 prolongation in `A`, then
`(f x, f y)` fails step-4 prolongation in `B`. -/
theorem not_canProlongStep4_of_injective (f : BCKHom A B) (hf : Function.Injective f) {x y : A}
    (h : ¬ CanProlongStep4 x y) : ¬ CanProlongStep4 (f x) (f y) := by
  intro h'
  apply h
  rcases h' with ⟨h1, h2⟩
  constructor
  · by_contra hc
    exact f.not_le_of_injective hf hc (by simpa only [map_bckSeqX, map_bckSeqY] using h1)
  · by_contra hc
    exact f.not_le_of_injective hf hc (by simpa only [map_bckSeqX, map_bckSeqY] using h2)

end Sequences

end BCKHom

namespace BCKEquiv

open SubtractiveBCKAlgebra

/-- Isomorphic subtractive BCK-algebras have the same $n$-commutativity property. -/
theorem isNCommutative_iff {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (e : BCKEquiv A B) (n : ℕ) : IsNCommutative A n ↔ IsNCommutative B n := by
  constructor
  · intro h y₀ y₁ hy
    have hx : (BCKEquiv.symm e) y₁ ≤ (BCKEquiv.symm e) y₀ :=
      (BCKEquiv.symm e).toBCKHom.map_le hy
    have heq := congrArg e (h ((BCKEquiv.symm e) y₀) ((BCKEquiv.symm e) y₁) hx)
    change e.toBCKHom (bckSeq _ _ n) = e.toBCKHom (bckSeq _ _ (n + 1)) at heq
    rw [e.toBCKHom.map_bckSeq, e.toBCKHom.map_bckSeq] at heq
    simpa [BCKEquiv.coe_toHom, BCKEquiv.apply_symm_apply] using heq
  · intro h x₀ x₁ hx
    have hy : e x₁ ≤ e x₀ := e.toBCKHom.map_le hx
    have heq := congrArg (BCKEquiv.symm e) (h (e x₀) (e x₁) hy)
    change (BCKEquiv.symm e).toBCKHom (bckSeq _ _ n) =
      (BCKEquiv.symm e).toBCKHom (bckSeq _ _ (n + 1)) at heq
    rw [(BCKEquiv.symm e).toBCKHom.map_bckSeq, (BCKEquiv.symm e).toBCKHom.map_bckSeq] at heq
    simpa [BCKEquiv.coe_toHom, BCKEquiv.symm_apply_apply] using heq

end BCKEquiv
