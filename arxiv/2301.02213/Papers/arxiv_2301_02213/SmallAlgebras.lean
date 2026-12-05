module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Jipsen, Jaš Šemrl, "Representable and
   diagonally representable weakening relation algebras", arXiv:2301.02213 (v1),
   https://arxiv.org/abs/2301.02213. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02213.DiagonalWRAs
public import Papers.arxiv_2301_02213.AxiomatisationWkRA3
public import Mathlib.Algebra.Order.Ring.Rat

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Small Associative Weakening Relation Algebras (`arXiv:2301.02213v1`, Section 6, Figure 2)

Formalization of the 14 associative bounded cyclic involutive unital $d\ell$-magmas of cardinality
$\le 6$ in $\mathsf{wkRA}_3$ from Section 6 (`main.tex:783-920`, Figure 2) of Peter Jipsen and
Jaš Šemrl, *Representable and diagonally representable weakening relation algebras*
(`arXiv:2301.02213v1`). Representations by weakening relations and the point algebra $\mathbf{P}$
are formalized in `SmallAlgebrasRep.lean`.

## Main declarations

- `DiscreteOrder`: wrapper equipping a carrier with the discrete partial order $x \le y \iff x = y$.
- `FiniteAlgSpec`, `ofFiniteAlgSpec`, `checkPhi3SharpList`, `satisfiesPhi3Sharp_of_checkList`:
  computable specification and $\Phi_3^{\sharp}$ verification machinery for finite bounded cyclic
  involutive unital $d\ell$-magmas.
- `Alg1`, `Alg2`, `Alg2Sq`, `AlgA2`, `AlgA3`, `AlgS4`, `AlgW61`, `AlgW62`, `AlgW63`, `AlgW64`,
  `AlgW65`, `AlgW66`, `AlgWk2`, `AlgS6`: the 14 associative bounded cyclic involutive unital
  $d\ell$-magmas of cardinality $\le 6$ in $\mathsf{wkRA}_3$ (Figure 2, `main.tex:783-920`), with
  cardinality, associativity (`mul_assoc`), and $\Phi_3^{\sharp}$ (`satisfiesPhi3Sharp`) proofs.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 6
(`main.tex:783-920`, Figure 2):
- Classification of all 14 associative algebras of cardinality $\le 6$: `Alg1` through `AlgS6`.

## Formalization notes

None in this module (see `SmallAlgebrasRep.lean` for the representation erratum in
`main.tex:933`).

## Standard axioms

All proofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

universe u

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma

/-! ### Discrete Poset Wrapper and Computable Finite Algebra Machinery -/

/-- Wrapper equipping a type `α` with the discrete partial order $x \le y \iff x = y$. -/
@[ext]
structure DiscreteOrder (α : Type u) : Type u where
  /-- Underlying element of `α`. -/
  val : α
  deriving DecidableEq, Fintype

namespace DiscreteOrder

instance {α : Type u} : PartialOrder (DiscreteOrder α) where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- Order characterization on `DiscreteOrder α`. -/
@[simp, grind =]
theorem le_iff {α : Type u} (x y : DiscreteOrder α) : x ≤ y ↔ x = y := Iff.rfl

/-- Any binary relation on `DiscreteOrder α` is automatically a weakening relation. -/
theorem isWeakeningRelation {α : Type u} (R : Set (DiscreteOrder α × DiscreteOrder α)) :
    IsWeakeningRelation R :=
  (isWeakeningRelation_def _).mpr fun _ _ _ _ hx hxy hy ↦ by
    obtain rfl := hx
    obtain rfl := hy
    exact hxy

end DiscreteOrder

/-- Equivalence between `Fin n` and a finite type indexed by `toIdx`/`ofIdx`. -/
@[expose] def finEquivOfIndex {α : Type} {n : ℕ} (toIdx : α → Fin n) (ofIdx : Fin n → α)
    (hleft : ∀ x : α, ofIdx (toIdx x) = x)
    (hright : ∀ i : Fin n, toIdx (ofIdx i) = i) : Fin n ≃ α where
  toFun := ofIdx
  invFun := toIdx
  left_inv := hright
  right_inv := hleft

/-- Boolean decision procedure checking $\Phi_3^{\sharp}$ over an explicit list of elements. -/
@[expose] def checkPhi3SharpList {A : Type} [CyclicInvolutiveUnitalDLatticeMagma A]
    [DecidableRel ((· ≤ ·) : A → A → Prop)] (elems : List A) : Bool :=
  elems.all (fun s ↦ decide (s ⊓ ~s ≤ zero)) &&
  elems.all (fun s ↦ elems.all (fun t ↦ decide (s ≤ t ↔ (s * ~t) ⊓ 1 ≤ zero))) &&
  elems.all (fun s ↦ elems.all (fun t ↦ elems.all (fun u ↦
    decide (s ≤ t * u → s * t ≤ ~u → s ⊓ 1 ≤ zero)))) &&
  elems.all (fun s ↦ elems.all (fun t ↦ elems.all (fun u ↦
    decide (s ≤ t * u → u * s ≤ ~t → s ⊓ 1 ≤ zero)))) &&
  elems.all (fun s ↦ elems.all (fun t ↦ elems.all (fun u ↦ elems.all (fun v ↦
    decide (s ≤ t * u →
      (s ⊓ 1 ⊓ (t * v)) ⊔ (1 ⊓ s ⊓ (~v * u)) ≤ zero → s ⊓ 1 ≤ zero))))) &&
  elems.all (fun s ↦ elems.all (fun t ↦ elems.all (fun u ↦
    decide (s * t ≤ ~u → t * u ≤ ~s)))) &&
  elems.all (fun s ↦ elems.all (fun t ↦ elems.all (fun u ↦ elems.all (fun v ↦
    decide (s ⊓ (t * u) ≤ ((s * v) ⊓ t) * u ⊔ t * (u ⊓ ~v)))))) &&
  elems.all (fun s ↦ elems.all (fun s' ↦ elems.all (fun t ↦ elems.all (fun t' ↦
    decide (1 ⊓ (~s' * s) ⊓ (t * ~t') ≤ zero → s * t ≤ (s ⊓ s') * t ⊔ s * (t ⊓ t')))))) &&
  elems.all (fun s ↦ elems.all (fun t ↦ elems.all (fun u ↦
    decide (1 ⊓ s ⊓ ((t * u) * ~(((s ⊓ 1) * t) * u)) ≤ zero)))) &&
  elems.all (fun s ↦ elems.all (fun t ↦ elems.all (fun u ↦
    decide (1 ⊓ u ⊓ (~(s * (t * (u ⊓ 1))) * (s * t)) ≤ zero))))

/-- Soundness of `checkPhi3SharpList` when `elems` contains every element of `A`. -/
theorem satisfiesPhi3Sharp_of_checkList {A : Type} [CyclicInvolutiveUnitalDLatticeMagma A]
    [DecidableRel ((· ≤ ·) : A → A → Prop)]
    (elems : List A) (hall : ∀ x : A, x ∈ elems)
    (h : checkPhi3SharpList elems = true) : SatisfiesPhi3Sharp A := by
  simp only [checkPhi3SharpList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact (satisfiesPhi3Sharp_iff A).mpr
    ⟨(satisfiesPhi2_iff A).mpr
      ⟨fun s ↦ h1 s (hall s),
       fun s t ↦ h2 s (hall s) t (hall t),
       fun s t u ↦ h3 s (hall s) t (hall t) u (hall u),
       fun s t u ↦ h4 s (hall s) t (hall t) u (hall u),
       fun s t u v ↦ h5 s (hall s) t (hall t) u (hall u) v (hall v)⟩,
     fun s t u ↦ h6 s (hall s) t (hall t) u (hall u),
     fun s t u v ↦ h7 s (hall s) t (hall t) u (hall u) v (hall v),
     fun s s' t t' ↦ h8 s (hall s) s' (hall s') t (hall t) t' (hall t'),
     fun s t u ↦ h9 s (hall s) t (hall t) u (hall u),
     fun s t u ↦ h10 s (hall s) t (hall t) u (hall u)⟩

/-- Prime-filter frame soundness $\mathcal{F}(\mathcal{A}) \models \mathrm{frame}(\Phi_3)$
from `checkPhi3SharpList`. -/
theorem satisfiesPhi3Frame_of_checkList {A : Type} [CyclicInvolutiveUnitalDLatticeMagma A]
    [DecidableRel ((· ≤ ·) : A → A → Prop)]
    (elems : List A) (hall : ∀ x : A, x ∈ elems)
    (h : checkPhi3SharpList elems = true) : SatisfiesPhi3Frame (primeFilterFrame A) :=
  (satisfiesPhi3Sharp_iff_satisfiesPhi3Frame A).mp
    (satisfiesPhi3Sharp_of_checkList elems hall h)

/-- Soundness of $\Phi_3$ from `checkPhi3SharpList`. -/
theorem satisfiesPhi3_of_checkList {A : Type} [CyclicInvolutiveUnitalDLatticeMagma A]
    [DecidableRel ((· ≤ ·) : A → A → Prop)]
    (elems : List A) (hall : ∀ x : A, x ∈ elems)
    (h : checkPhi3SharpList elems = true) : SatisfiesPhi3 A :=
  satisfiesPhi3_of_satisfiesPhi3Frame A (satisfiesPhi3Frame_of_checkList elems hall h)

/-- Computable specification structure for finite bounded cyclic involutive unital
$d\ell$-magmas. -/
structure FiniteAlgSpec (α : Type) [Fintype α] [DecidableEq α] where
  /-- Lattice order. -/
  le : α → α → Prop
  /-- Decidability of `le`. -/
  decLe : DecidableRel le := by infer_instance
  /-- Binary join. -/
  sup : α → α → α
  /-- Binary meet. -/
  inf : α → α → α
  /-- Bottom element. -/
  bot : α
  /-- Top element. -/
  top : α
  /-- Composition operation. -/
  mul : α → α → α
  /-- Identity element. -/
  one : α
  /-- Cyclic involution. -/
  tilde : α → α
  /-- Reflexivity of `le`. -/
  le_refl : ∀ x : α, le x x := by decide
  /-- Transitivity of `le`. -/
  le_trans : ∀ x y z : α, le x y → le y z → le x z := by decide
  /-- Antisymmetry of `le`. -/
  le_antisymm : ∀ x y : α, le x y → le y x → x = y := by decide
  /-- Left join bound. -/
  le_sup_left : ∀ x y : α, le x (sup x y) := by decide
  /-- Right join bound. -/
  le_sup_right : ∀ x y : α, le y (sup x y) := by decide
  /-- Join universal property. -/
  sup_le : ∀ x y z : α, le x z → le y z → le (sup x y) z := by decide
  /-- Left meet bound. -/
  inf_le_left : ∀ x y : α, le (inf x y) x := by decide
  /-- Right meet bound. -/
  inf_le_right : ∀ x y : α, le (inf x y) y := by decide
  /-- Meet universal property. -/
  le_inf : ∀ x y z : α, le x y → le x z → le x (inf y z) := by decide
  /-- Distributivity. -/
  le_sup_inf : ∀ x y z : α, le (inf (sup x y) (sup x z)) (sup x (inf y z)) := by decide
  /-- Top bound. -/
  le_top : ∀ x : α, le x top := by decide
  /-- Bottom bound. -/
  bot_le : ∀ x : α, le bot x := by decide
  /-- Bilinearity of composition over joins. -/
  sup_mul_sup : ∀ s t u v : α,
    mul (sup s t) (sup u v) = sup (sup (sup (mul s u) (mul s v)) (mul t u)) (mul t v) := by decide
  /-- Right annihilation by bottom. -/
  mul_bot : ∀ s : α, mul s bot = bot := by decide
  /-- Left annihilation by bottom. -/
  bot_mul : ∀ s : α, mul bot s = bot := by decide
  /-- Right unit law. -/
  mul_one : ∀ s : α, mul s one = s := by decide
  /-- Left unit law. -/
  one_mul : ∀ s : α, mul one s = s := by decide
  /-- Involutivity of `tilde`. -/
  tilde_tilde : ∀ s : α, tilde (tilde s) = s := by decide
  /-- De Morgan law for `tilde`. -/
  tilde_inf : ∀ s t : α, tilde (inf s t) = sup (tilde s) (tilde t) := by decide

/-- Constructs a `CyclicInvolutiveUnitalDLatticeMagma` instance from a `FiniteAlgSpec`. -/
@[expose, instance_reducible]
def ofFiniteAlgSpec {α : Type} [Fintype α] [DecidableEq α]
    (s : FiniteAlgSpec α) : CyclicInvolutiveUnitalDLatticeMagma α where
  le := s.le
  le_refl := s.le_refl
  le_trans := s.le_trans
  le_antisymm := s.le_antisymm
  sup := s.sup
  le_sup_left := s.le_sup_left
  le_sup_right := s.le_sup_right
  sup_le := s.sup_le
  inf := s.inf
  inf_le_left := s.inf_le_left
  inf_le_right := s.inf_le_right
  le_inf := s.le_inf
  le_sup_inf := s.le_sup_inf
  top := s.top
  bot := s.bot
  le_top := s.le_top
  bot_le := s.bot_le
  mul := s.mul
  one := s.one
  tilde := s.tilde
  sup_mul_sup := s.sup_mul_sup
  mul_bot := s.mul_bot
  bot_mul := s.bot_mul
  mul_one := s.mul_one
  one_mul := s.one_mul
  tilde_tilde := s.tilde_tilde
  tilde_inf := s.tilde_inf

/-- Shared 4-element diamond coordinates `Fin 4 → Bool × Bool`. -/
@[expose] def fin4DiamondPair : Fin 4 → Bool × Bool
  | 0 => (false, false)
  | 1 => (true, false)
  | 2 => (false, true)
  | 3 => (true, true)

/-- Inverse 4-element diamond coordinates `Bool × Bool → Fin 4`. -/
@[expose] def pairToFin4 : Bool × Bool → Fin 4
  | (false, false) => 0
  | (true, false) => 1
  | (false, true) => 2
  | (true, true) => 3

/-- Shared 6-element fork coordinates `Fin 6 → Bool × Bool × Bool`. -/
@[expose] def fin6ForkTriple : Fin 6 → Bool × Bool × Bool
  | 0 => (false, false, false)
  | 1 => (true, false, false)
  | 2 => (false, true, false)
  | 3 => (true, true, false)
  | 4 => (false, true, true)
  | 5 => (true, true, true)

/-- Inverse 6-element fork coordinates `Bool × Bool × Bool → Fin 6`. -/
@[expose] def tripleToFin6 : Bool × Bool × Bool → Fin 6
  | (false, false, false) => 0
  | (true, false, false) => 1
  | (false, true, false) => 2
  | (true, true, false) => 3
  | (false, true, true) => 4
  | (true, true, true) => 5
  | _ => 0

/-- Shared 6-element double-diamond coordinates `Fin 6 → ℕ × ℕ`. -/
@[expose] def fin6DiamondPair : Fin 6 → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (1, 1)
  | 2 => (2, 1)
  | 3 => (1, 2)
  | 4 => (2, 2)
  | 5 => (3, 3)

/-- Inverse 6-element double-diamond coordinates `ℕ × ℕ → Fin 6`. -/
@[expose] def natPairToFin6 : ℕ × ℕ → Fin 6
  | (0, 0) => 0
  | (1, 1) => 1
  | (2, 1) => 2
  | (1, 2) => 3
  | (2, 2) => 4
  | _ => 5

/-! ### The 14 Associative Algebras of Cardinality $\le 6$ (Figure 2) -/

/-- The 1-element algebra $\mathbf{1}$ (`main.tex:790-793`), where $0 = 1 = \bot = \top$. -/
inductive Alg1 : Type
  | one
  deriving DecidableEq

namespace Alg1

instance : Fintype Alg1 :=
  Fintype.ofEquiv (Fin 1) (finEquivOfIndex (fun _ ↦ 0) (fun _ ↦ .one)
    (fun x ↦ by
      cases x
      rfl)
    (fun i ↦ by
      fin_cases i
      rfl))

/-- Algebraic specification of `Alg1`. -/
@[expose] def spec : FiniteAlgSpec Alg1 where
  le _ _ := True
  sup _ _ := .one
  inf _ _ := .one
  bot := .one
  top := .one
  mul _ _ := .one
  one := .one
  tilde _ := .one

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma Alg1 := ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : Alg1 → Alg1 → Prop) := spec.decLe

/-- `Alg1` has cardinality 1. -/
theorem card : Fintype.card Alg1 = 1 := by decide

/-- Composition in `Alg1` is associative. -/
theorem mul_assoc (x y z : Alg1) : (x * y) * z = x * (y * z) := rfl

/-- `Alg1` satisfies $\Phi_3^{\sharp}$. -/
theorem satisfiesPhi3Sharp : SatisfiesPhi3Sharp Alg1 :=
  satisfiesPhi3Sharp_of_checkList [.one]
    (fun x ↦ by
      cases x
      exact List.mem_cons_self ..)
    (by decide)

end Alg1

/-- The 2-element Boolean weakening relation algebra $\mathbf{2}$ (`main.tex:796-800`). -/
inductive Alg2 : Type
  | zero
  | one
  deriving DecidableEq

namespace Alg2

/-- Index map `Alg2 → Fin 2`. -/
@[expose] def toFin : Alg2 → Fin 2
  | .zero => 0
  | .one => 1

/-- Inverse index map `Fin 2 → Alg2`. -/
@[expose] def ofFin : Fin 2 → Alg2
  | 0 => .zero
  | 1 => .one

instance : Fintype Alg2 :=
  Fintype.ofEquiv (Fin 2) (finEquivOfIndex toFin ofFin
    (fun x ↦ by cases x <;> rfl) (fun i ↦ by fin_cases i <;> rfl))

/-- Algebraic specification of `Alg2`. -/
@[expose] def spec : FiniteAlgSpec Alg2 where
  le x y := toFin x ≤ toFin y
  sup x y := if toFin x ≤ toFin y then y else x
  inf x y := if toFin x ≤ toFin y then x else y
  bot := .zero
  top := .one
  mul
    | .zero, _ | _, .zero => .zero
    | .one, .one => .one
  one := .one
  tilde
    | .zero => .one
    | .one => .zero

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma Alg2 := ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : Alg2 → Alg2 → Prop) := spec.decLe

/-- `Alg2` has cardinality 2. -/
theorem card : Fintype.card Alg2 = 2 := by decide

/-- Composition in `Alg2` is associative. -/
theorem mul_assoc (x y z : Alg2) : (x * y) * z = x * (y * z) := by
  revert x y z; decide

/-- `Alg2` satisfies $\Phi_3^{\sharp}$. -/
theorem satisfiesPhi3Sharp : SatisfiesPhi3Sharp Alg2 :=
  satisfiesPhi3Sharp_of_checkList [.zero, .one] (fun x ↦ by cases x <;> decide) (by decide)

end Alg2

/-- The 4-element Boolean algebra $\mathbf{2}^2$ (`main.tex:803-808`), where $0 = \bot$,
$1 = \top$, and $x ; y = x \cdot y$. -/
inductive Alg2Sq : Type
  | bot
  | a
  | tildeA
  | top
  deriving DecidableEq

namespace Alg2Sq

/-- Index map `Alg2Sq → Fin 4`. -/
@[expose] def toFin : Alg2Sq → Fin 4
  | .bot => 0
  | .a => 1
  | .tildeA => 2
  | .top => 3

/-- Inverse index map `Fin 4 → Alg2Sq`. -/
@[expose] def ofFin : Fin 4 → Alg2Sq
  | 0 => .bot
  | 1 => .a
  | 2 => .tildeA
  | 3 => .top

instance : Fintype Alg2Sq :=
  Fintype.ofEquiv (Fin 4) (finEquivOfIndex toFin ofFin
    (fun x ↦ by cases x <;> rfl) (fun i ↦ by fin_cases i <;> rfl))

/-- Algebraic specification of `Alg2Sq`. -/
@[expose] def spec : FiniteAlgSpec Alg2Sq where
  le x y := fin4DiamondPair (toFin x) ≤ fin4DiamondPair (toFin y)
  sup x y := ofFin (pairToFin4 (fin4DiamondPair (toFin x) ⊔ fin4DiamondPair (toFin y)))
  inf x y := ofFin (pairToFin4 (fin4DiamondPair (toFin x) ⊓ fin4DiamondPair (toFin y)))
  bot := .bot
  top := .top
  mul x y := ofFin (pairToFin4 (fin4DiamondPair (toFin x) ⊓ fin4DiamondPair (toFin y)))
  one := .top
  tilde
    | .bot => .top
    | .a => .tildeA
    | .tildeA => .a
    | .top => .bot

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma Alg2Sq := ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : Alg2Sq → Alg2Sq → Prop) := spec.decLe

/-- `Alg2Sq` has cardinality 4. -/
theorem card : Fintype.card Alg2Sq = 4 := by decide

/-- Composition in `Alg2Sq` is associative. -/
theorem mul_assoc (x y z : Alg2Sq) : (x * y) * z = x * (y * z) := by
  revert x y z; decide

/-- `Alg2Sq` satisfies $\Phi_3^{\sharp}$. -/
theorem satisfiesPhi3Sharp : SatisfiesPhi3Sharp Alg2Sq :=
  satisfiesPhi3Sharp_of_checkList [.bot, .a, .tildeA,
    .top] (fun x ↦ by cases x <;> decide) (by decide)

end Alg2Sq

/-- The 4-element symmetric relation algebra $\mathbf{A}_2$ (`main.tex:811-816`), the complex
algebra of $\mathbb{Z}_2$ with $0^2 = 1$. -/
inductive AlgA2 : Type
  | bot
  | one
  | zero
  | top
  deriving DecidableEq

namespace AlgA2

/-- Index map `AlgA2 → Fin 4`. -/
@[expose] def toFin : AlgA2 → Fin 4
  | .bot => 0
  | .one => 1
  | .zero => 2
  | .top => 3

/-- Inverse index map `Fin 4 → AlgA2`. -/
@[expose] def ofFin : Fin 4 → AlgA2
  | 0 => .bot
  | 1 => .one
  | 2 => .zero
  | 3 => .top

instance : Fintype AlgA2 :=
  Fintype.ofEquiv (Fin 4) (finEquivOfIndex toFin ofFin
    (fun x ↦ by cases x <;> rfl) (fun i ↦ by fin_cases i <;> rfl))

/-- Algebraic specification of `AlgA2`. -/
@[expose] def spec : FiniteAlgSpec AlgA2 where
  le x y := fin4DiamondPair (toFin x) ≤ fin4DiamondPair (toFin y)
  sup x y := ofFin (pairToFin4 (fin4DiamondPair (toFin x) ⊔ fin4DiamondPair (toFin y)))
  inf x y := ofFin (pairToFin4 (fin4DiamondPair (toFin x) ⊓ fin4DiamondPair (toFin y)))
  bot := .bot
  top := .top
  mul
    | .bot, _ | _, .bot => .bot
    | .one, x | x, .one => x
    | .zero, .zero => .one
    | .zero, .top | .top, .zero | .top, .top => .top
  one := .one
  tilde
    | .bot => .top
    | .one => .zero
    | .zero => .one
    | .top => .bot

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma AlgA2 := ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : AlgA2 → AlgA2 → Prop) := spec.decLe

/-- `AlgA2` has cardinality 4. -/
theorem card : Fintype.card AlgA2 = 4 := by decide

/-- Composition in `AlgA2` is associative. -/
theorem mul_assoc (x y z : AlgA2) : (x * y) * z = x * (y * z) := by
  revert x y z; decide

/-- `AlgA2` satisfies $\Phi_3^{\sharp}$. -/
theorem satisfiesPhi3Sharp : SatisfiesPhi3Sharp AlgA2 :=
  satisfiesPhi3Sharp_of_checkList [.bot, .one, .zero,
    .top] (fun x ↦ by cases x <;> decide) (by decide)

end AlgA2

/-- The 4-element symmetric relation algebra $\mathbf{A}_3$ (`main.tex:819-824`), the symmetric
subalgebra of the complex algebra of $\mathbb{Z}_3$ with $0^2 = \top$. -/
inductive AlgA3 : Type
  | bot
  | one
  | zero
  | top
  deriving DecidableEq

namespace AlgA3

/-- Index map `AlgA3 → Fin 4`. -/
@[expose] def toFin : AlgA3 → Fin 4
  | .bot => 0
  | .one => 1
  | .zero => 2
  | .top => 3

/-- Inverse index map `Fin 4 → AlgA3`. -/
@[expose] def ofFin : Fin 4 → AlgA3
  | 0 => .bot
  | 1 => .one
  | 2 => .zero
  | 3 => .top

instance : Fintype AlgA3 :=
  Fintype.ofEquiv (Fin 4) (finEquivOfIndex toFin ofFin
    (fun x ↦ by cases x <;> rfl) (fun i ↦ by fin_cases i <;> rfl))

/-- Algebraic specification of `AlgA3`. -/
@[expose] def spec : FiniteAlgSpec AlgA3 where
  le x y := fin4DiamondPair (toFin x) ≤ fin4DiamondPair (toFin y)
  sup x y := ofFin (pairToFin4 (fin4DiamondPair (toFin x) ⊔ fin4DiamondPair (toFin y)))
  inf x y := ofFin (pairToFin4 (fin4DiamondPair (toFin x) ⊓ fin4DiamondPair (toFin y)))
  bot := .bot
  top := .top
  mul
    | .bot, _ | _, .bot => .bot
    | .one, x | x, .one => x
    | .zero, .zero | .zero, .top | .top, .zero | .top, .top => .top
  one := .one
  tilde
    | .bot => .top
    | .one => .zero
    | .zero => .one
    | .top => .bot

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma AlgA3 := ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : AlgA3 → AlgA3 → Prop) := spec.decLe

/-- `AlgA3` has cardinality 4. -/
theorem card : Fintype.card AlgA3 = 4 := by decide

/-- Composition in `AlgA3` is associative. -/
theorem mul_assoc (x y z : AlgA3) : (x * y) * z = x * (y * z) := by
  revert x y z; decide

/-- `AlgA3` satisfies $\Phi_3^{\sharp}$. -/
theorem satisfiesPhi3Sharp : SatisfiesPhi3Sharp AlgA3 :=
  satisfiesPhi3Sharp_of_checkList [.bot, .one, .zero,
    .top] (fun x ↦ by cases x <;> decide) (by decide)

end AlgA3

/-- The 4-element Sugihara chain $\mathbf{S}_4$ (`main.tex:827-833`), where
$\bot < 0 < 1 < \top$ and every element is idempotent. -/
inductive AlgS4 : Type
  | bot
  | zero
  | one
  | top
  deriving DecidableEq

namespace AlgS4

/-- Index map `AlgS4 → Fin 4`. -/
@[expose] def toFin : AlgS4 → Fin 4
  | .bot => 0
  | .zero => 1
  | .one => 2
  | .top => 3

/-- Inverse index map `Fin 4 → AlgS4`. -/
@[expose] def ofFin : Fin 4 → AlgS4
  | 0 => .bot
  | 1 => .zero
  | 2 => .one
  | 3 => .top

instance : Fintype AlgS4 :=
  Fintype.ofEquiv (Fin 4) (finEquivOfIndex toFin ofFin
    (fun x ↦ by cases x <;> rfl) (fun i ↦ by fin_cases i <;> rfl))

/-- Algebraic specification of `AlgS4`. -/
@[expose] def spec : FiniteAlgSpec AlgS4 where
  le x y := toFin x ≤ toFin y
  sup x y := if toFin x ≤ toFin y then y else x
  inf x y := if toFin x ≤ toFin y then x else y
  bot := .bot
  top := .top
  mul
    | .bot, _ | _, .bot => .bot
    | .one, x | x, .one => x
    | .zero, .zero => .zero
    | .zero, .top | .top, .zero | .top, .top => .top
  one := .one
  tilde
    | .bot => .top
    | .zero => .one
    | .one => .zero
    | .top => .bot

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma AlgS4 := ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : AlgS4 → AlgS4 → Prop) := spec.decLe

/-- `AlgS4` has cardinality 4. -/
theorem card : Fintype.card AlgS4 = 4 := by decide

/-- Composition in `AlgS4` is associative. -/
theorem mul_assoc (x y z : AlgS4) : (x * y) * z = x * (y * z) := by
  revert x y z; decide

/-- `AlgS4` satisfies $\Phi_3^{\sharp}$. -/
theorem satisfiesPhi3Sharp : SatisfiesPhi3Sharp AlgS4 :=
  satisfiesPhi3Sharp_of_checkList [.bot, .zero, .one,
    .top] (fun x ↦ by cases x <;> decide) (by decide)

end AlgS4

/-- The 6-element weakening subalgebra $\mathbf{W}_{6,1}$ of the point algebra
(`main.tex:836-844`). -/
inductive AlgW61 : Type
  | bot
  | one
  | a
  | tildeA
  | zero
  | top
  deriving DecidableEq

namespace AlgW61

/-- Index map `AlgW61 → Fin 6`. -/
@[expose] def toFin : AlgW61 → Fin 6
  | .bot => 0
  | .one => 1
  | .a => 2
  | .tildeA => 3
  | .zero => 4
  | .top => 5

/-- Inverse index map `Fin 6 → AlgW61`. -/
@[expose] def ofFin : Fin 6 → AlgW61
  | 0 => .bot
  | 1 => .one
  | 2 => .a
  | 3 => .tildeA
  | 4 => .zero
  | 5 => .top

instance : Fintype AlgW61 :=
  Fintype.ofEquiv (Fin 6) (finEquivOfIndex toFin ofFin
    (fun x ↦ by cases x <;> rfl) (fun i ↦ by fin_cases i <;> rfl))

/-- Algebraic specification of `AlgW61`. -/
@[expose] def spec : FiniteAlgSpec AlgW61 where
  le x y := fin6ForkTriple (toFin x) ≤ fin6ForkTriple (toFin y)
  sup x y := ofFin (tripleToFin6 (fin6ForkTriple (toFin x) ⊔ fin6ForkTriple (toFin y)))
  inf x y := ofFin (tripleToFin6 (fin6ForkTriple (toFin x) ⊓ fin6ForkTriple (toFin y)))
  bot := .bot
  top := .top
  mul
    | .bot, _ | _, .bot => .bot
    | .one, x | x, .one => x
    | .a, .a | .a, .tildeA | .tildeA, .a => .a
    | .tildeA, .tildeA => .tildeA
    | .a, .zero | .zero, .a | .tildeA, .zero | .zero, .tildeA | .zero, .zero => .top
    | .top, _ | _, .top => .top
  one := .one
  tilde
    | .bot => .top
    | .one => .zero
    | .a => .tildeA
    | .tildeA => .a
    | .zero => .one
    | .top => .bot

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma AlgW61 := ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : AlgW61 → AlgW61 → Prop) := spec.decLe

/-- `AlgW61` has cardinality 6. -/
theorem card : Fintype.card AlgW61 = 6 := by decide

/-- Composition in `AlgW61` is associative. -/
theorem mul_assoc (x y z : AlgW61) : (x * y) * z = x * (y * z) := by
  revert x y z; decide

/-- `AlgW61` satisfies $\Phi_3^{\sharp}$. -/
theorem satisfiesPhi3Sharp : SatisfiesPhi3Sharp AlgW61 :=
  satisfiesPhi3Sharp_of_checkList [.bot, .one, .a, .tildeA, .zero, .top]
    (fun x ↦ by cases x <;> decide) (by decide)

end AlgW61

/-- The 6-element algebra $\mathbf{W}_{6,2}$ (`main.tex:847-855`), the $\sim$-subreduct of the
complex algebra of $\mathbb{Z}_7$ generated by $1 = \{0\}$ and $a = \{1, 2, 4\}$. -/
inductive AlgW62 : Type
  | bot
  | one
  | a
  | tildeA
  | zero
  | top
  deriving DecidableEq

namespace AlgW62

/-- Index map `AlgW62 → Fin 6`. -/
@[expose] def toFin : AlgW62 → Fin 6
  | .bot => 0
  | .one => 1
  | .a => 2
  | .tildeA => 3
  | .zero => 4
  | .top => 5

/-- Inverse index map `Fin 6 → AlgW62`. -/
@[expose] def ofFin : Fin 6 → AlgW62
  | 0 => .bot
  | 1 => .one
  | 2 => .a
  | 3 => .tildeA
  | 4 => .zero
  | 5 => .top

instance : Fintype AlgW62 :=
  Fintype.ofEquiv (Fin 6) (finEquivOfIndex toFin ofFin
    (fun x ↦ by cases x <;> rfl) (fun i ↦ by fin_cases i <;> rfl))

/-- Algebraic specification of `AlgW62`. -/
@[expose] def spec : FiniteAlgSpec AlgW62 where
  le x y := fin6ForkTriple (toFin x) ≤ fin6ForkTriple (toFin y)
  sup x y := ofFin (tripleToFin6 (fin6ForkTriple (toFin x) ⊔ fin6ForkTriple (toFin y)))
  inf x y := ofFin (tripleToFin6 (fin6ForkTriple (toFin x) ⊓ fin6ForkTriple (toFin y)))
  bot := .bot
  top := .top
  mul
    | .bot, _ | _, .bot => .bot
    | .one, x | x, .one => x
    | .a, .a | .a, .tildeA | .tildeA, .a => .zero
    | .tildeA, .tildeA | .a, .zero | .zero, .a | .tildeA, .zero | .zero, .tildeA
    | .zero, .zero | .top, _ | _, .top => .top
  one := .one
  tilde
    | .bot => .top
    | .one => .zero
    | .a => .tildeA
    | .tildeA => .a
    | .zero => .one
    | .top => .bot

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma AlgW62 := ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : AlgW62 → AlgW62 → Prop) := spec.decLe

/-- `AlgW62` has cardinality 6. -/
theorem card : Fintype.card AlgW62 = 6 := by decide

/-- Composition in `AlgW62` is associative. -/
theorem mul_assoc (x y z : AlgW62) : (x * y) * z = x * (y * z) := by
  revert x y z; decide

/-- `AlgW62` satisfies $\Phi_3^{\sharp}$. -/
theorem satisfiesPhi3Sharp : SatisfiesPhi3Sharp AlgW62 :=
  satisfiesPhi3Sharp_of_checkList [.bot, .one, .a, .tildeA, .zero, .top]
    (fun x ↦ by cases x <;> decide) (by decide)

end AlgW62

/-- The 6-element algebra $\mathbf{W}_{6,3}$ (`main.tex:858-866`), a subdirect product of two
copies of $\mathbf{S}_4$ in which all 6 elements are idempotent. -/
inductive AlgW63 : Type
  | bot
  | zero
  | a
  | tildeA
  | one
  | top
  deriving DecidableEq

namespace AlgW63

/-- Index map `AlgW63 → Fin 6`. -/
@[expose] def toFin : AlgW63 → Fin 6
  | .bot => 0
  | .zero => 1
  | .a => 2
  | .tildeA => 3
  | .one => 4
  | .top => 5

/-- Inverse index map `Fin 6 → AlgW63`. -/
@[expose] def ofFin : Fin 6 → AlgW63
  | 0 => .bot
  | 1 => .zero
  | 2 => .a
  | 3 => .tildeA
  | 4 => .one
  | 5 => .top

instance : Fintype AlgW63 :=
  Fintype.ofEquiv (Fin 6) (finEquivOfIndex toFin ofFin
    (fun x ↦ by cases x <;> rfl) (fun i ↦ by fin_cases i <;> rfl))

/-- Algebraic specification of `AlgW63`. -/
@[expose] def spec : FiniteAlgSpec AlgW63 where
  le x y := fin6DiamondPair (toFin x) ≤ fin6DiamondPair (toFin y)
  sup x y := ofFin (natPairToFin6 (
    max (fin6DiamondPair (toFin x)).1 (fin6DiamondPair (toFin y)).1,
    max (fin6DiamondPair (toFin x)).2 (fin6DiamondPair (toFin y)).2))
  inf x y := ofFin (natPairToFin6 (
    min (fin6DiamondPair (toFin x)).1 (fin6DiamondPair (toFin y)).1,
    min (fin6DiamondPair (toFin x)).2 (fin6DiamondPair (toFin y)).2))
  bot := .bot
  top := .top
  mul
    | .bot, _ | _, .bot => .bot
    | .one, x | x, .one => x
    | .zero, .zero | .zero, .a | .a, .zero | .zero, .tildeA | .tildeA, .zero
    | .a, .tildeA | .tildeA, .a => .zero
    | .a, .a => .a
    | .tildeA, .tildeA => .tildeA
    | .top, _ | _, .top => .top
  one := .one
  tilde
    | .bot => .top
    | .zero => .one
    | .a => .tildeA
    | .tildeA => .a
    | .one => .zero
    | .top => .bot

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma AlgW63 := ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : AlgW63 → AlgW63 → Prop) := spec.decLe

/-- `AlgW63` has cardinality 6. -/
theorem card : Fintype.card AlgW63 = 6 := by decide

/-- Composition in `AlgW63` is associative. -/
theorem mul_assoc (x y z : AlgW63) : (x * y) * z = x * (y * z) := by
  revert x y z; decide

/-- `AlgW63` satisfies $\Phi_3^{\sharp}$. -/
theorem satisfiesPhi3Sharp : SatisfiesPhi3Sharp AlgW63 :=
  satisfiesPhi3Sharp_of_checkList [.bot, .zero, .a, .tildeA, .one, .top]
    (fun x ↦ by cases x <;> decide) (by decide)

end AlgW63

/-- The 6-element algebra $\mathbf{W}_{6,4}$ (`main.tex:869-876`), where $0^2 = 1$ and
$0 ; a = a$. -/
inductive AlgW64 : Type
  | bot
  | a
  | one
  | zero
  | tildeA
  | top
  deriving DecidableEq

namespace AlgW64

/-- Index map `AlgW64 → Fin 6`. -/
@[expose] def toFin : AlgW64 → Fin 6
  | .bot => 0
  | .a => 1
  | .one => 2
  | .zero => 3
  | .tildeA => 4
  | .top => 5

/-- Inverse index map `Fin 6 → AlgW64`. -/
@[expose] def ofFin : Fin 6 → AlgW64
  | 0 => .bot
  | 1 => .a
  | 2 => .one
  | 3 => .zero
  | 4 => .tildeA
  | 5 => .top

instance : Fintype AlgW64 :=
  Fintype.ofEquiv (Fin 6) (finEquivOfIndex toFin ofFin
    (fun x ↦ by cases x <;> rfl) (fun i ↦ by fin_cases i <;> rfl))

/-- Algebraic specification of `AlgW64`. -/
@[expose] def spec : FiniteAlgSpec AlgW64 where
  le x y := fin6DiamondPair (toFin x) ≤ fin6DiamondPair (toFin y)
  sup x y := ofFin (natPairToFin6 (
    max (fin6DiamondPair (toFin x)).1 (fin6DiamondPair (toFin y)).1,
    max (fin6DiamondPair (toFin x)).2 (fin6DiamondPair (toFin y)).2))
  inf x y := ofFin (natPairToFin6 (
    min (fin6DiamondPair (toFin x)).1 (fin6DiamondPair (toFin y)).1,
    min (fin6DiamondPair (toFin x)).2 (fin6DiamondPair (toFin y)).2))
  bot := .bot
  top := .top
  mul
    | .bot, _ | _, .bot => .bot
    | .one, x | x, .one => x
    | .a, .a | .a, .zero | .zero, .a | .a, .tildeA | .tildeA, .a => .a
    | .zero, .zero => .one
    | .zero, .tildeA | .tildeA, .zero | .tildeA, .tildeA => .tildeA
    | .top, _ | _, .top => .top
  one := .one
  tilde
    | .bot => .top
    | .a => .tildeA
    | .one => .zero
    | .zero => .one
    | .tildeA => .a
    | .top => .bot

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma AlgW64 := ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : AlgW64 → AlgW64 → Prop) := spec.decLe

/-- `AlgW64` has cardinality 6. -/
theorem card : Fintype.card AlgW64 = 6 := by decide

/-- Composition in `AlgW64` is associative. -/
theorem mul_assoc (x y z : AlgW64) : (x * y) * z = x * (y * z) := by
  revert x y z; decide

/-- `AlgW64` satisfies $\Phi_3^{\sharp}$. -/
theorem satisfiesPhi3Sharp : SatisfiesPhi3Sharp AlgW64 :=
  satisfiesPhi3Sharp_of_checkList [.bot, .a, .one, .zero, .tildeA, .top]
    (fun x ↦ by cases x <;> decide) (by decide)

end AlgW64

/-- The 6-element algebra $\mathbf{W}_{6,5}$ (`main.tex:879-886`), where $0^2 = {\sim}a$ and
$0 ; a = a$. -/
inductive AlgW65 : Type
  | bot
  | a
  | one
  | zero
  | tildeA
  | top
  deriving DecidableEq

namespace AlgW65

/-- Index map `AlgW65 → Fin 6`. -/
@[expose] def toFin : AlgW65 → Fin 6
  | .bot => 0
  | .a => 1
  | .one => 2
  | .zero => 3
  | .tildeA => 4
  | .top => 5

/-- Inverse index map `Fin 6 → AlgW65`. -/
@[expose] def ofFin : Fin 6 → AlgW65
  | 0 => .bot
  | 1 => .a
  | 2 => .one
  | 3 => .zero
  | 4 => .tildeA
  | 5 => .top

instance : Fintype AlgW65 :=
  Fintype.ofEquiv (Fin 6) (finEquivOfIndex toFin ofFin
    (fun x ↦ by cases x <;> rfl) (fun i ↦ by fin_cases i <;> rfl))

/-- Algebraic specification of `AlgW65`. -/
@[expose] def spec : FiniteAlgSpec AlgW65 where
  le x y := fin6DiamondPair (toFin x) ≤ fin6DiamondPair (toFin y)
  sup x y := ofFin (natPairToFin6 (
    max (fin6DiamondPair (toFin x)).1 (fin6DiamondPair (toFin y)).1,
    max (fin6DiamondPair (toFin x)).2 (fin6DiamondPair (toFin y)).2))
  inf x y := ofFin (natPairToFin6 (
    min (fin6DiamondPair (toFin x)).1 (fin6DiamondPair (toFin y)).1,
    min (fin6DiamondPair (toFin x)).2 (fin6DiamondPair (toFin y)).2))
  bot := .bot
  top := .top
  mul
    | .bot, _ | _, .bot => .bot
    | .one, x | x, .one => x
    | .a, .a | .a, .zero | .zero, .a | .a, .tildeA | .tildeA, .a => .a
    | .zero, .zero | .zero, .tildeA | .tildeA, .zero | .tildeA, .tildeA => .tildeA
    | .top, _ | _, .top => .top
  one := .one
  tilde
    | .bot => .top
    | .a => .tildeA
    | .one => .zero
    | .zero => .one
    | .tildeA => .a
    | .top => .bot

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma AlgW65 := ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : AlgW65 → AlgW65 → Prop) := spec.decLe

/-- `AlgW65` has cardinality 6. -/
theorem card : Fintype.card AlgW65 = 6 := by decide

/-- Composition in `AlgW65` is associative. -/
theorem mul_assoc (x y z : AlgW65) : (x * y) * z = x * (y * z) := by
  revert x y z; decide

/-- `AlgW65` satisfies $\Phi_3^{\sharp}$. -/
theorem satisfiesPhi3Sharp : SatisfiesPhi3Sharp AlgW65 :=
  satisfiesPhi3Sharp_of_checkList [.bot, .a, .one, .zero, .tildeA, .top]
    (fun x ↦ by cases x <;> decide) (by decide)

end AlgW65

/-- The 6-element algebra $\mathbf{W}_{6,6}$ (`main.tex:889-896`), where $0^2 = \top$ and
$0 ; a = 0$. -/
inductive AlgW66 : Type
  | bot
  | a
  | one
  | zero
  | tildeA
  | top
  deriving DecidableEq

namespace AlgW66

/-- Index map `AlgW66 → Fin 6`. -/
@[expose] def toFin : AlgW66 → Fin 6
  | .bot => 0
  | .a => 1
  | .one => 2
  | .zero => 3
  | .tildeA => 4
  | .top => 5

/-- Inverse index map `Fin 6 → AlgW66`. -/
@[expose] def ofFin : Fin 6 → AlgW66
  | 0 => .bot
  | 1 => .a
  | 2 => .one
  | 3 => .zero
  | 4 => .tildeA
  | 5 => .top

instance : Fintype AlgW66 :=
  Fintype.ofEquiv (Fin 6) (finEquivOfIndex toFin ofFin
    (fun x ↦ by cases x <;> rfl) (fun i ↦ by fin_cases i <;> rfl))

/-- Algebraic specification of `AlgW66`. -/
@[expose] def spec : FiniteAlgSpec AlgW66 where
  le x y := fin6DiamondPair (toFin x) ≤ fin6DiamondPair (toFin y)
  sup x y := ofFin (natPairToFin6 (
    max (fin6DiamondPair (toFin x)).1 (fin6DiamondPair (toFin y)).1,
    max (fin6DiamondPair (toFin x)).2 (fin6DiamondPair (toFin y)).2))
  inf x y := ofFin (natPairToFin6 (
    min (fin6DiamondPair (toFin x)).1 (fin6DiamondPair (toFin y)).1,
    min (fin6DiamondPair (toFin x)).2 (fin6DiamondPair (toFin y)).2))
  bot := .bot
  top := .top
  mul
    | .bot, _ | _, .bot => .bot
    | .one, x | x, .one => x
    | .a, .a => .a
    | .a, .zero | .zero, .a | .a, .tildeA | .tildeA, .a => .zero
    | .zero, .zero | .zero, .tildeA | .tildeA, .zero | .tildeA, .tildeA
    | .top, _ | _, .top => .top
  one := .one
  tilde
    | .bot => .top
    | .a => .tildeA
    | .one => .zero
    | .zero => .one
    | .tildeA => .a
    | .top => .bot

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma AlgW66 := ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : AlgW66 → AlgW66 → Prop) := spec.decLe

/-- `AlgW66` has cardinality 6. -/
theorem card : Fintype.card AlgW66 = 6 := by decide

/-- Composition in `AlgW66` is associative. -/
theorem mul_assoc (x y z : AlgW66) : (x * y) * z = x * (y * z) := by
  revert x y z; decide

/-- `AlgW66` satisfies $\Phi_3^{\sharp}$. -/
theorem satisfiesPhi3Sharp : SatisfiesPhi3Sharp AlgW66 :=
  satisfiesPhi3Sharp_of_checkList [.bot, .a, .one, .zero, .tildeA, .top]
    (fun x ↦ by cases x <;> decide) (by decide)

end AlgW66

/-- Abstract 6-element presentation `AlgWk2` of $\mathbf{wk}(\mathbf{2})$ (`main.tex:899-906`),
where $0^2 = \bot$ and $a, {\sim}a$ are non-commuting idempotents. -/
inductive AlgWk2 : Type
  | bot
  | zero
  | a
  | tildeA
  | one
  | top
  deriving DecidableEq

namespace AlgWk2

/-- Index map `AlgWk2 → Fin 6`. -/
@[expose] def toFin : AlgWk2 → Fin 6
  | .bot => 0
  | .zero => 1
  | .a => 2
  | .tildeA => 3
  | .one => 4
  | .top => 5

/-- Inverse index map `Fin 6 → AlgWk2`. -/
@[expose] def ofFin : Fin 6 → AlgWk2
  | 0 => .bot
  | 1 => .zero
  | 2 => .a
  | 3 => .tildeA
  | 4 => .one
  | 5 => .top

instance : Fintype AlgWk2 :=
  Fintype.ofEquiv (Fin 6) (finEquivOfIndex toFin ofFin
    (fun x ↦ by cases x <;> rfl) (fun i ↦ by fin_cases i <;> rfl))

/-- Algebraic specification of `AlgWk2`. -/
@[expose] def spec : FiniteAlgSpec AlgWk2 where
  le x y := fin6DiamondPair (toFin x) ≤ fin6DiamondPair (toFin y)
  sup x y := ofFin (natPairToFin6 (
    max (fin6DiamondPair (toFin x)).1 (fin6DiamondPair (toFin y)).1,
    max (fin6DiamondPair (toFin x)).2 (fin6DiamondPair (toFin y)).2))
  inf x y := ofFin (natPairToFin6 (
    min (fin6DiamondPair (toFin x)).1 (fin6DiamondPair (toFin y)).1,
    min (fin6DiamondPair (toFin x)).2 (fin6DiamondPair (toFin y)).2))
  bot := .bot
  top := .top
  mul
    | .bot, _ | _, .bot | .tildeA, .a => .bot
    | .one, x | x, .one => x
    | .zero, .zero | .zero, .a | .tildeA, .zero => .bot
    | .a, .zero | .zero, .tildeA | .a, .tildeA => .zero
    | .zero, .top | .a, .a | .a, .top => .a
    | .top, .zero | .tildeA, .tildeA | .top, .tildeA => .tildeA
    | .top, .a | .tildeA, .top | .top, .top => .top
  one := .one
  tilde
    | .bot => .top
    | .zero => .one
    | .a => .tildeA
    | .tildeA => .a
    | .one => .zero
    | .top => .bot

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma AlgWk2 := ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : AlgWk2 → AlgWk2 → Prop) := spec.decLe

/-- `AlgWk2` has cardinality 6. -/
theorem card : Fintype.card AlgWk2 = 6 := by decide

/-- Composition in `AlgWk2` is associative. -/
theorem mul_assoc (x y z : AlgWk2) : (x * y) * z = x * (y * z) := by
  revert x y z; decide

/-- `AlgWk2` satisfies $\Phi_3^{\sharp}$. -/
theorem satisfiesPhi3Sharp : SatisfiesPhi3Sharp AlgWk2 :=
  satisfiesPhi3Sharp_of_checkList [.bot, .zero, .a, .tildeA, .one, .top]
    (fun x ↦ by cases x <;> decide) (by decide)

end AlgWk2

/-- The 6-element Sugihara chain $\mathbf{S}_6$ (`main.tex:908-916`), where
$\bot < a < 0 < 1 < {\sim}a < \top$ and all 6 elements are idempotent. -/
inductive AlgS6 : Type
  | bot
  | a
  | zero
  | one
  | tildeA
  | top
  deriving DecidableEq

namespace AlgS6

/-- Index map `AlgS6 → Fin 6`. -/
@[expose] def toFin : AlgS6 → Fin 6
  | .bot => 0
  | .a => 1
  | .zero => 2
  | .one => 3
  | .tildeA => 4
  | .top => 5

/-- Inverse index map `Fin 6 → AlgS6`. -/
@[expose] def ofFin : Fin 6 → AlgS6
  | 0 => .bot
  | 1 => .a
  | 2 => .zero
  | 3 => .one
  | 4 => .tildeA
  | 5 => .top

instance : Fintype AlgS6 :=
  Fintype.ofEquiv (Fin 6) (finEquivOfIndex toFin ofFin
    (fun x ↦ by cases x <;> rfl) (fun i ↦ by fin_cases i <;> rfl))

/-- Algebraic specification of `AlgS6`. -/
@[expose] def spec : FiniteAlgSpec AlgS6 where
  le x y := toFin x ≤ toFin y
  sup x y := if toFin x ≤ toFin y then y else x
  inf x y := if toFin x ≤ toFin y then x else y
  bot := .bot
  top := .top
  mul
    | .bot, _ | _, .bot => .bot
    | .one, x | x, .one => x
    | .a, .a | .a, .zero | .zero, .a | .a, .tildeA | .tildeA, .a => .a
    | .zero, .zero => .zero
    | .zero, .tildeA | .tildeA, .zero | .tildeA, .tildeA => .tildeA
    | .top, _ | _, .top => .top
  one := .one
  tilde
    | .bot => .top
    | .a => .tildeA
    | .zero => .one
    | .one => .zero
    | .tildeA => .a
    | .top => .bot

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma AlgS6 := ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : AlgS6 → AlgS6 → Prop) := spec.decLe

/-- `AlgS6` has cardinality 6. -/
theorem card : Fintype.card AlgS6 = 6 := by decide

/-- Composition in `AlgS6` is associative. -/
theorem mul_assoc (x y z : AlgS6) : (x * y) * z = x * (y * z) := by
  revert x y z; decide

/-- `AlgS6` satisfies $\Phi_3^{\sharp}$. -/
theorem satisfiesPhi3Sharp : SatisfiesPhi3Sharp AlgS6 :=
  satisfiesPhi3Sharp_of_checkList [.bot, .a, .zero, .one, .tildeA, .top]
    (fun x ↦ by cases x <;> decide) (by decide)

end AlgS6

end Papers.arxiv_2301_02213
