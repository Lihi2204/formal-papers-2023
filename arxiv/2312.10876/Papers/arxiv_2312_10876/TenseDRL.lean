module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ismael Calomino, Gustavo Pelaitay, William Zuluaga Botero,
"An alternative definition of tense operators on residuated lattices",
arXiv:2312.10876 (v1), https://arxiv.org/abs/2312.10876.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Order.Lattice.InvolutionLattice
public import Papers.arxiv_2312_10876.TenseICRDL

/-!
# Tense c-Differential Residuated Lattices (Tense DRL-Algebras)

This module formalizes Section 4 of Calomino, Pelaitay, and Zuluaga Botero,
*An alternative definition of tense operators on residuated lattices* (`arXiv:2312.10876v1`):

- `DRLAlgebra`: centered integral involutive residuated distributive lattices satisfying the
  Leibniz condition `(LC)`: `(x * y) ⊓ c = ((x ⊓ c) * y) ⊔ (x * (y ⊓ c))`, canonically carrying
  `InvolutionLattice.DeMorganAlgebra` (`DRLAlgebra.instDeMorganAlgebra`).
- Lemma 17 (`\label{lem: technical DRL}`, lines 401–432): the two centering identities
  `((x ⊔ c) * (y ⊔ c)) ⊔ c = (x * y) ⊔ c` and
  `~((x ⊔ c) * ~(~y ⊔ c)) ⊓ ~((y ⊔ c) * ~(~x ⊔ c)) = ~(x * y) ⊔ c`.
- `TenseDRLAlgebra` (Definition 18, `\label{def: tDRL}`, lines 437–448): DRL-algebras equipped
  with unary operators `G, H` satisfying `(t0)`–`(t5)`, with `F x := ~G(~x)` and `P x := ~H(~x)`.
- Remark 19 (lines 450–452): `TenseDeMorganAlgebra` and the canonical reduct instance
  `TenseDRLAlgebra.instTenseDeMorganAlgebra`.
- Lemma 20 (`\label{Algunos ahorros}`, lines 456–471): equivalence of `(t5)` with `(t6)`, `(t7)`,
  and the past-dualized `(t8)`: `F x * G y ≤ F (x * y)` and `P x * H y ≤ P (x * y)`.
- Proposition 21 (`\label{propiedades tDRLc}`, lines 476–490): centering preservation `(c1)`–`(c3)`.

## Main declarations

- `DRLAlgebra`, `DRLAlgebra.instDeMorganAlgebra`,
  `DRLAlgebra.sup_center_mul_sup_center_sup_center`,
  `DRLAlgebra.inv_mul_inv_sup_center_inf`, `DRLAlgebra.center_himp_mul_bound`.
- `TenseDeMorganAlgebra`, `TenseDeMorganAlgebra.F`, `TenseDeMorganAlgebra.P`.
- `TenseDRLAlgebra`, `TenseDRLAlgebra.F`, `TenseDRLAlgebra.P`,
  `TenseDRLAlgebra.instTenseDeMorganAlgebra`, `TenseDRLAlgebra.toStrongTenseICRDLAlgebra`.
- `TenseDRLAlgebra.t5_iff_t6`, `TenseDRLAlgebra.t5_iff_t7`, `TenseDRLAlgebra.t5_iff_t8`,
  `TenseDRLAlgebra.t5_iff_t6_t7_t8` (Lemma 20).
- `TenseDRLAlgebra.F_center`, `TenseDRLAlgebra.P_center`,
  `TenseDRLAlgebra.G_sup_center`, `TenseDRLAlgebra.H_sup_center`,
  `TenseDRLAlgebra.F_inf_center`, `TenseDRLAlgebra.P_inf_center` (Proposition 21).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.10876v1`), Section 4
(lines 380–490):

- Centered involutive DRL-algebra (lines 384–396, 450–452, 752): `DRLAlgebra`,
  `DRLAlgebra.instDeMorganAlgebra`.
- Lemma 17 (`\label{lem: technical DRL}`, lines 401–432):
  `DRLAlgebra.sup_center_mul_sup_center_sup_center`,
  `DRLAlgebra.inv_mul_inv_sup_center_inf`.
- Definition 18 (`\label{def: tDRL}`, lines 437–448): `TenseDRLAlgebra`.
- Remark 19 (lines 450–452): `TenseDeMorganAlgebra`,
  `TenseDRLAlgebra.instTenseDeMorganAlgebra`.
- Lemma 20 (`\label{Algunos ahorros}`, lines 456–471): `TenseDRLAlgebra.t5_iff_t6`,
  `TenseDRLAlgebra.t5_iff_t7`, `TenseDRLAlgebra.t5_iff_t8`, `TenseDRLAlgebra.t5_iff_t6_t7_t8`.
- Proposition 21 (`\label{propiedades tDRLc}`, lines 476–490):
  `TenseDRLAlgebra.F_center`, `TenseDRLAlgebra.P_center`,
  `TenseDRLAlgebra.G_sup_center`, `TenseDRLAlgebra.H_sup_center`,
  `TenseDRLAlgebra.F_inf_center`, `TenseDRLAlgebra.P_inf_center`.
-/

@[expose] public section

namespace Papers.arxiv_2312_10876

open ICRDLAlgebra

/-! ### c-Differential Residuated Lattices (DRL-Algebras) -/

/-- A c-differential residuated lattice (DRL-algebra): a centered integral involutive residuated
distributive lattice `⟨A, ∨, ∧, *, ~, c, 0, 1⟩` satisfying `x ⇨ y = ~(x * ~y)`, `~c = c`, and the
Leibniz condition `(LC)`: `(x * y) ⊓ c = ((x ⊓ c) * y) ⊔ (x * (y ⊓ c))`. -/
class DRLAlgebra (A : Type*) extends ICRDLAlgebra A where
  /-- De Morgan / involutive negation `~`. -/
  inv : A → A
  /-- Fixed center element `c` of the involution. -/
  center : A
  /-- `inv` is an involution: `~(~x) = x`. -/
  inv_inv (x : A) : inv (inv x) = x
  /-- `inv` is a dual order-automorphism: `~x ≤ ~y ↔ y ≤ x`. -/
  inv_le_inv_iff {x y : A} : inv x ≤ inv y ↔ y ≤ x
  /-- Implication is defined from multiplication and involution: `x ⇨ y = ~(x * ~y)`. -/
  himp_eq_inv_mul_inv (x y : A) : x ⇨ y = inv (x * inv y)
  /-- `center` is a fixed point of `inv`: `~c = c`. -/
  inv_center : inv center = center
  /-- Leibniz condition `(LC)`: `(x * y) ⊓ c = ((x ⊓ c) * y) ⊔ (x * (y ⊓ c))`. -/
  leibniz (x y : A) : (x * y) ⊓ center = ((x ⊓ center) * y) ⊔ (x * (y ⊓ center))

namespace DRLAlgebra

section Basic

variable {A : Type*} [DRLAlgebra A]

attribute [local simp, local grind =] inv_inv
attribute [simp, grind =] inv_center

/-- Antitonicity of `inv`: `x ≤ y → ~y ≤ ~x`. -/
theorem inv_antitone : Antitone (inv : A → A) :=
  fun _ _ h ↦ inv_le_inv_iff.mpr h

/-- Canonical De Morgan algebra structure on any c-differential residuated lattice, equipping the
underlying bounded distributive lattice with `DRLAlgebra.inv`. -/
instance instDeMorganAlgebra : InvolutionLattice.DeMorganAlgebra A where
  inv := inv
  inv_antitone _ _ h := inv_le_inv_iff.mpr h
  inv_inv := inv_inv

/-- On a `DRLAlgebra`, `InvolutionLattice.inv` agrees definitionally with `DRLAlgebra.inv`. -/
theorem involutionLattice_inv_eq (x : A) : InvolutionLattice.inv x = inv x := rfl

/-- `inv` is injective. -/
theorem inv_injective : Function.Injective (inv : A → A) :=
  InvolutionLattice.inv_bijective.injective

/-- Order-reversing equivalence `~x ≤ y ↔ ~y ≤ x`. -/
theorem inv_le_iff_inv_le {x y : A} : inv x ≤ y ↔ inv y ≤ x :=
  InvolutionLattice.inv_le_iff_le_inv

/-- Order-reversing equivalence `x ≤ ~y ↔ y ≤ ~x`. -/
theorem le_inv_iff_le_inv {x y : A} : x ≤ inv y ↔ y ≤ inv x :=
  InvolutionLattice.le_inv_iff_inv_le

/-- `inv` maps `⊥` to `⊤`. -/
@[simp, grind =]
theorem inv_bot : inv (⊥ : A) = ⊤ :=
  InvolutionLattice.inv_bot

/-- `inv` maps `⊤` to `⊥`. -/
@[simp, grind =]
theorem inv_top : inv (⊤ : A) = ⊥ :=
  InvolutionLattice.inv_top

/-- `inv` maps `1` to `⊥`. -/
@[grind =]
theorem inv_one : inv (1 : A) = ⊥ := by
  rw [one_eq_top, inv_top]

/-- De Morgan law for joins: `~(x ⊔ y) = ~x ⊓ ~y`. -/
@[simp, grind =]
theorem inv_sup (x y : A) : inv (x ⊔ y) = inv x ⊓ inv y :=
  InvolutionLattice.inv_sup x y

/-- De Morgan law for meets: `~(x ⊓ y) = ~x ⊔ ~y`. -/
@[simp, grind =]
theorem inv_inf (x y : A) : inv (x ⊓ y) = inv x ⊔ inv y :=
  InvolutionLattice.inv_inf x y

/-- `inv` coincides with `ICRDLAlgebra.neg`: `~x = x ⇨ ⊥`. -/
theorem inv_eq_neg (x : A) : inv x = neg x := by
  rw [neg_def, himp_eq_inv_mul_inv, inv_bot, ← one_eq_top, mul_one]

/-- Multiplication in terms of implication and involution: `x * y = ~(x ⇨ ~y)`. -/
theorem mul_eq_inv_himp_inv (x y : A) : x * y = inv (x ⇨ inv y) := by
  rw [himp_eq_inv_mul_inv, DRLAlgebra.inv_inv, DRLAlgebra.inv_inv]

/-- Negated implication in terms of multiplication: `~(x ⇨ y) = x * ~y`. -/
theorem inv_himp_eq_mul_inv (x y : A) : inv (x ⇨ y) = x * inv y := by
  rw [himp_eq_inv_mul_inv, DRLAlgebra.inv_inv]

/-- Contraposition equality for implication: `~y ⇨ ~x = x ⇨ y`. -/
theorem inv_himp_inv (x y : A) : inv y ⇨ inv x = x ⇨ y := by
  rw [himp_eq_inv_mul_inv, himp_eq_inv_mul_inv, DRLAlgebra.inv_inv, mul_comm]

/-- For every `z ≤ center`, `center * z = ⊥`. -/
theorem center_mul_of_le_center {z : A} (hz : z ≤ center) : center * z = ⊥ := by
  rw [← le_bot_iff, CommResiduatedLattice.mul_le_iff_le_himp]
  calc
    z ≤ center := hz
    _ = inv (center * 1) := by rw [mul_one, inv_center]
    _ = center ⇨ ⊥ := by rw [himp_eq_inv_mul_inv, inv_bot, one_eq_top]

/-- For every `z ≤ center`, `z * center = ⊥`. -/
theorem mul_center_of_le_center {z : A} (hz : z ≤ center) : z * center = ⊥ := by
  rw [mul_comm]
  exact center_mul_of_le_center hz

/-- In particular, `center * (x ⊓ center) = ⊥`. -/
@[simp, grind =]
theorem center_mul_inf_center (x : A) : center * (x ⊓ center) = ⊥ :=
  center_mul_of_le_center inf_le_right

/-- Symmetric form `(x ⊓ center) * center = ⊥`. -/
@[simp, grind =]
theorem inf_center_mul_center (x : A) : (x ⊓ center) * center = ⊥ :=
  mul_center_of_le_center inf_le_right

/-- Upper-cone product identity above the fixed center `c`:
`((x ⊔ c) * (y ⊔ c)) ⊔ c = (x * y) ⊔ c`. -/
theorem sup_center_mul_sup_center_sup_center (x y : A) :
    ((x ⊔ center) * (y ⊔ center)) ⊔ center = (x * y) ⊔ center := by
  rw [ResiduatedLattice.sup_mul, ResiduatedLattice.mul_sup, ResiduatedLattice.mul_sup]
  apply le_antisymm
  · refine sup_le (sup_le ?_ ?_) le_sup_right
    · exact sup_le le_sup_left ((mul_le_right x center).trans le_sup_right)
    · exact sup_le ((mul_le_left center y).trans le_sup_right)
        ((mul_le_left center center).trans le_sup_right)
  · exact sup_le_sup_right (le_sup_left.trans le_sup_left) center

/-- Involution-meet centering identity deduced from the Leibniz condition `(LC)`:
`~((x ⊔ c) * ~(~y ⊔ c)) ⊓ ~((y ⊔ c) * ~(~x ⊔ c)) = ~(x * y) ⊔ c`. -/
theorem inv_mul_inv_sup_center_inf (x y : A) :
    inv ((x ⊔ center) * inv (inv y ⊔ center)) ⊓
      inv ((y ⊔ center) * inv (inv x ⊔ center)) = inv (x * y) ⊔ center := by
  have h1 : (x ⊔ center) * inv (inv y ⊔ center) = x * (y ⊓ center) := by
    rw [inv_sup, DRLAlgebra.inv_inv, inv_center, ResiduatedLattice.sup_mul,
      center_mul_inf_center, sup_bot_eq]
  have h2 : (y ⊔ center) * inv (inv x ⊔ center) = y * (x ⊓ center) := by
    rw [inv_sup, DRLAlgebra.inv_inv, inv_center, ResiduatedLattice.sup_mul,
      center_mul_inf_center, sup_bot_eq]
  rw [h1, h2, ← inv_sup, mul_comm y (x ⊓ center), sup_comm (x * (y ⊓ center)),
    ← leibniz x y, inv_inf, inv_center]

/-- Left join with `center` absorbs into the antecedent when the consequent lies above `center`:
`(u ⊔ c) ⇨ (v ⊔ c) = u ⇨ (v ⊔ c)`. -/
theorem sup_center_himp_sup_center (u v : A) :
    (u ⊔ center) ⇨ (v ⊔ center) = u ⇨ (v ⊔ center) := by
  have hc : center ⇨ (v ⊔ center) = ⊤ := ICRDLAlgebra.himp_eq_top_iff.mpr le_sup_right
  rw [sup_himp, hc, inf_top_eq]

/-- Contrapositive implication identity relative to the center:
`~u ⇨ (~v ⊔ c) = (v ⊓ c) ⇨ u`. -/
theorem inv_himp_inv_sup_center (u v : A) :
    inv u ⇨ (inv v ⊔ center) = (v ⊓ center) ⇨ u := by
  calc
    inv u ⇨ (inv v ⊔ center) = inv u ⇨ inv (v ⊓ center) := by
      rw [inv_inf, inv_center]
    _ = v ⊓ center ⇨ u := inv_himp_inv (v ⊓ center) u

/-- Product bound `(u ⊔ c) * (c ⇨ u) ≤ u` in any DRL-algebra. -/
theorem sup_center_mul_center_himp_le (u : A) :
    (u ⊔ center) * (center ⇨ u) ≤ u := by
  rw [ResiduatedLattice.sup_mul]
  exact sup_le (mul_le_left u _) (CommResiduatedLattice.mul_himp_le center u)

/-- Multiplicative lower bound for `c ⇨ (u * v)`:
`((u ⊔ c) * (c ⇨ v)) * ((v ⊔ c) * (c ⇨ u)) ≤ c ⇨ (u * v)`. -/
theorem center_himp_mul_bound (u v : A) :
    ((u ⊔ center) * (center ⇨ v)) * ((v ⊔ center) * (center ⇨ u)) ≤
      center ⇨ (u * v) := by
  rw [← CommResiduatedLattice.mul_le_iff_le_himp]
  have h1 : center * (center ⇨ u) ≤ u ⊓ center :=
    le_inf (CommResiduatedLattice.mul_himp_le center u) (mul_le_left center _)
  have h2 : (v ⊔ center) * (u ⊓ center) = v * (u ⊓ center) := by
    rw [ResiduatedLattice.sup_mul, center_mul_inf_center, sup_bot_eq]
  calc
    center * (((u ⊔ center) * (center ⇨ v)) * ((v ⊔ center) * (center ⇨ u)))
        ≤ center * ((v ⊔ center) * (center ⇨ u)) :=
          ICRDLAlgebra.mul_le_mul_left center (mul_le_right _ _)
    _ = (v ⊔ center) * (center * (center ⇨ u)) := by ac_rfl
    _ ≤ (v ⊔ center) * (u ⊓ center) := ICRDLAlgebra.mul_le_mul_left _ h1
    _ = v * (u ⊓ center) := h2
    _ ≤ v * u := ICRDLAlgebra.mul_le_mul_left v inf_le_left
    _ = u * v := mul_comm v u

end Basic

end DRLAlgebra

/-! ### Tense De Morgan Algebras (Remark 19) -/

/-- A tense De Morgan algebra (Figallo–Pelaitay 2014): a De Morgan algebra `A` equipped with unary
universal future and past operators `G, H : A → A` satisfying preservation of `⊤` and binary meets,
the residuation inequalities `x ≤ G (~H(~x))` and `x ≤ H (~G(~x))`, and the join-splitting
inequalities `G (x ⊔ y) ≤ G x ⊔ ~G(~y)` and `H (x ⊔ y) ≤ H x ⊔ ~H(~y)`. -/
class TenseDeMorganAlgebra (A : Type*) extends InvolutionLattice.DeMorganAlgebra A where
  /-- Universal future operator `G`. -/
  G : A → A
  /-- Universal past operator `H`. -/
  H : A → A
  /-- Preservation of `⊤` by `G`: `G ⊤ = ⊤`. -/
  G_top : G ⊤ = ⊤
  /-- Preservation of `⊤` by `H`: `H ⊤ = ⊤`. -/
  H_top : H ⊤ = ⊤
  /-- Preservation of binary meets by `G`: `G (x ⊓ y) = G x ⊓ G y`. -/
  G_inf (x y : A) : G (x ⊓ y) = G x ⊓ G y
  /-- Preservation of binary meets by `H`: `H (x ⊓ y) = H x ⊓ H y`. -/
  H_inf (x y : A) : H (x ⊓ y) = H x ⊓ H y
  /-- Future-past residuation inequality: `x ≤ G (~H(~x))`. -/
  le_G_P (x : A) : x ≤ G (InvolutionLattice.inv (H (InvolutionLattice.inv x)))
  /-- Past-future residuation inequality: `x ≤ H (~G(~x))`. -/
  le_H_F (x : A) : x ≤ H (InvolutionLattice.inv (G (InvolutionLattice.inv x)))
  /-- Future join-splitting inequality: `G (x ⊔ y) ≤ G x ⊔ ~G(~y)`. -/
  G_sup_le (x y : A) : G (x ⊔ y) ≤ G x ⊔ InvolutionLattice.inv (G (InvolutionLattice.inv y))
  /-- Past join-splitting inequality: `H (x ⊔ y) ≤ H x ⊔ ~H(~y)`. -/
  H_sup_le (x y : A) : H (x ⊔ y) ≤ H x ⊔ InvolutionLattice.inv (H (InvolutionLattice.inv y))

namespace TenseDeMorganAlgebra

section Basic

variable {A : Type*} [TenseDeMorganAlgebra A]

/-- Dual existential future operator `F x := ~G(~x)` on a tense De Morgan algebra. -/
def F (x : A) : A := InvolutionLattice.inv (G (InvolutionLattice.inv x))

/-- Dual existential past operator `P x := ~H(~x)` on a tense De Morgan algebra. -/
def P (x : A) : A := InvolutionLattice.inv (H (InvolutionLattice.inv x))

/-- Definitional unfolding of `TenseDeMorganAlgebra.F`. -/
theorem F_def (x : A) : F x = InvolutionLattice.inv (G (InvolutionLattice.inv x)) := rfl

/-- Definitional unfolding of `TenseDeMorganAlgebra.P`. -/
theorem P_def (x : A) : P x = InvolutionLattice.inv (H (InvolutionLattice.inv x)) := rfl

end Basic

end TenseDeMorganAlgebra

/-! ### Tense DRL-Algebras (Definition 18) -/

/-- A tense DRL-algebra `⟨A, G, H⟩`: a DRL-algebra `A` equipped with unary operations `G, H`
satisfying `(t0)`–`(t5)`, with dual existential operators `F x := ~G(~x)` and `P x := ~H(~x)`. -/
class TenseDRLAlgebra (A : Type*) extends DRLAlgebra A where
  /-- Universal future operator `G`. -/
  G : A → A
  /-- Universal past operator `H`. -/
  H : A → A
  /-- `(t0)`, future: `G ⊤ = ⊤`. -/
  G_top : G ⊤ = ⊤
  /-- `(t0)`, past: `H ⊤ = ⊤`. -/
  H_top : H ⊤ = ⊤
  /-- `(t1)`, future: `G c = c`. -/
  G_center : G center = center
  /-- `(t1)`, past: `H c = c`. -/
  H_center : H center = center
  /-- `(t2)`, future: `G (x ⊓ y) = G x ⊓ G y`. -/
  G_inf (x y : A) : G (x ⊓ y) = G x ⊓ G y
  /-- `(t2)`, past: `H (x ⊓ y) = H x ⊓ H y`. -/
  H_inf (x y : A) : H (x ⊓ y) = H x ⊓ H y
  /-- `(t3)`, future-past: `x ≤ G (~H(~x))`. -/
  le_G_P (x : A) : x ≤ G (inv (H (inv x)))
  /-- `(t3)`, past-future: `x ≤ H (~G(~x))`. -/
  le_H_F (x : A) : x ≤ H (inv (G (inv x)))
  /-- `(t4)`, future: `G (x ⊔ y) ≤ G x ⊔ ~G(~y)`. -/
  G_sup_le (x y : A) : G (x ⊔ y) ≤ G x ⊔ inv (G (inv y))
  /-- `(t4)`, past: `H (x ⊔ y) ≤ H x ⊔ ~H(~y)`. -/
  H_sup_le (x y : A) : H (x ⊔ y) ≤ H x ⊔ inv (H (inv y))
  /-- `(t5)`, future: `G (x ⇨ y) ≤ G x ⇨ G y`. -/
  G_himp_le (x y : A) : G (x ⇨ y) ≤ G x ⇨ G y
  /-- `(t5)`, past: `H (x ⇨ y) ≤ H x ⇨ H y`. -/
  H_himp_le (x y : A) : H (x ⇨ y) ≤ H x ⇨ H y

namespace TenseDRLAlgebra

section Properties

variable {A : Type*} [TenseDRLAlgebra A]

open DRLAlgebra

/-- Canonical tense De Morgan algebra reduct `⟨A, ∨, ∧, ~, G, H, 0, 1⟩` of any tense DRL-algebra. -/
instance instTenseDeMorganAlgebra : TenseDeMorganAlgebra A where
  G := G
  H := H
  G_top := G_top
  H_top := H_top
  G_inf := G_inf
  H_inf := H_inf
  le_G_P := le_G_P
  le_H_F := le_H_F
  G_sup_le := G_sup_le
  H_sup_le := H_sup_le

/-- Dual existential future operator `F x := ~G(~x)` on a tense DRL-algebra. -/
def F (x : A) : A := inv (G (inv x))

/-- Dual existential past operator `P x := ~H(~x)` on a tense DRL-algebra. -/
def P (x : A) : A := inv (H (inv x))

/-- Definitional unfolding of `TenseDRLAlgebra.F`. -/
theorem F_def (x : A) : F x = inv (G (inv x)) := rfl

/-- Definitional unfolding of `TenseDRLAlgebra.P`. -/
theorem P_def (x : A) : P x = inv (H (inv x)) := rfl

/-- Agreement of `TenseDeMorganAlgebra.F` with `TenseDRLAlgebra.F`. -/
theorem tenseDeMorgan_F_eq (x : A) : TenseDeMorganAlgebra.F x = F x := rfl

/-- Agreement of `TenseDeMorganAlgebra.P` with `TenseDRLAlgebra.P`. -/
theorem tenseDeMorgan_P_eq (x : A) : TenseDeMorganAlgebra.P x = P x := rfl

attribute [simp, grind =] G_top H_top G_center H_center

/-- `G` is monotone (from `(t2)`). -/
theorem G_mono : Monotone (G : A → A) := by
  intro x y h
  have hinf : G x = G x ⊓ G y := by rw [← G_inf, inf_of_le_left h]
  exact hinf ▸ inf_le_right

/-- `H` is monotone (from `(t2)`). -/
theorem H_mono : Monotone (H : A → A) := by
  intro x y h
  have hinf : H x = H x ⊓ H y := by rw [← H_inf, inf_of_le_left h]
  exact hinf ▸ inf_le_right

/-- `F` is monotone. -/
theorem F_mono : Monotone (F : A → A) :=
  fun _ _ h ↦ inv_antitone (G_mono (inv_antitone h))

/-- `P` is monotone. -/
theorem P_mono : Monotone (P : A → A) :=
  fun _ _ h ↦ inv_antitone (H_mono (inv_antitone h))

/-- Galois connection `(P, G)`: `P x ≤ y ↔ x ≤ G y`. -/
theorem P_le_iff_le_G {x y : A} : P x ≤ y ↔ x ≤ G y := by
  constructor
  · intro h
    exact (le_G_P x).trans (G_mono h)
  · intro h
    rw [P_def, inv_le_iff_inv_le]
    have h1 : inv y ≤ H (inv (G (inv (inv y)))) := le_H_F (inv y)
    rw [DRLAlgebra.inv_inv] at h1
    exact h1.trans (H_mono (inv_antitone h))

/-- Galois connection `(F, H)`: `F x ≤ y ↔ x ≤ H y`. -/
theorem F_le_iff_le_H {x y : A} : F x ≤ y ↔ x ≤ H y := by
  constructor
  · intro h
    exact (le_H_F x).trans (H_mono h)
  · intro h
    rw [F_def, inv_le_iff_inv_le]
    have h1 : inv y ≤ G (inv (H (inv (inv y)))) := le_G_P (inv y)
    rw [DRLAlgebra.inv_inv] at h1
    exact h1.trans (G_mono (inv_antitone h))

/-- `F ⊥ = ⊥` in every tense DRL-algebra (from `(t0)`: `G ⊤ = ⊤`). -/
@[simp, grind =]
theorem F_bot : F (⊥ : A) = ⊥ := by
  rw [F_def, inv_bot, G_top, inv_top]

/-- `P ⊥ = ⊥` in every tense DRL-algebra (from `(t0)`: `H ⊤ = ⊤`). -/
@[simp, grind =]
theorem P_bot : P (⊥ : A) = ⊥ := by
  rw [P_def, inv_bot, H_top, inv_top]

/-- `G ⊥ = ⊥` in every tense DRL-algebra (from `(t0)`, `(t1)`, `(t2)`, and `(t4)`). -/
@[simp, grind =]
theorem G_bot : G (⊥ : A) = ⊥ := by
  have hle : G (⊥ : A) ≤ center := G_center (A := A) ▸ G_mono bot_le
  have hle_inv : G (⊥ : A) ≤ inv (G (⊥ : A)) :=
    hle.trans (inv_center (A := A) ▸ inv_antitone hle)
  have htop : (⊤ : A) ≤ inv (G (⊥ : A)) := by
    calc
      (⊤ : A) = G (⊥ ⊔ ⊤) := by rw [bot_sup_eq, G_top]
      _ ≤ G ⊥ ⊔ inv (G (inv ⊤)) := G_sup_le ⊥ ⊤
      _ = G ⊥ ⊔ inv (G ⊥) := by rw [inv_top]
      _ = inv (G ⊥) := sup_of_le_right hle_inv
  have hinv_eq : inv (G (⊥ : A)) = ⊤ := top_unique htop
  calc
    G (⊥ : A) = inv (inv (G ⊥)) := (DRLAlgebra.inv_inv _).symm
    _ = inv ⊤ := by rw [hinv_eq]
    _ = ⊥ := inv_top

/-- `H ⊥ = ⊥` in every tense DRL-algebra (from `(t0)`, `(t1)`, `(t2)`, and `(t4)`). -/
@[simp, grind =]
theorem H_bot : H (⊥ : A) = ⊥ := by
  have hle : H (⊥ : A) ≤ center := H_center (A := A) ▸ H_mono bot_le
  have hle_inv : H (⊥ : A) ≤ inv (H (⊥ : A)) :=
    hle.trans (inv_center (A := A) ▸ inv_antitone hle)
  have htop : (⊤ : A) ≤ inv (H (⊥ : A)) := by
    calc
      (⊤ : A) = H (⊥ ⊔ ⊤) := by rw [bot_sup_eq, H_top]
      _ ≤ H ⊥ ⊔ inv (H (inv ⊤)) := H_sup_le ⊥ ⊤
      _ = H ⊥ ⊔ inv (H ⊥) := by rw [inv_top]
      _ = inv (H ⊥) := sup_of_le_right hle_inv
  have hinv_eq : inv (H (⊥ : A)) = ⊤ := top_unique htop
  calc
    H (⊥ : A) = inv (inv (H ⊥)) := (DRLAlgebra.inv_inv _).symm
    _ = inv ⊤ := by rw [hinv_eq]
    _ = ⊥ := inv_top

/-- `F` preserves binary joins: `F (x ⊔ y) = F x ⊔ F y`. -/
@[simp, grind =]
theorem F_sup (x y : A) : F (x ⊔ y) = F x ⊔ F y := by
  rw [F_def, inv_sup, G_inf, inv_inf, F_def, F_def]

/-- `P` preserves binary joins: `P (x ⊔ y) = P x ⊔ P y`. -/
@[simp, grind =]
theorem P_sup (x y : A) : P (x ⊔ y) = P x ⊔ P y := by
  rw [P_def, inv_sup, H_inf, inv_inf, P_def, P_def]

/-- `F (H x) ≤ x` in every tense DRL-algebra. -/
theorem F_H_le (x : A) : F (H x) ≤ x :=
  F_le_iff_le_H.mpr le_rfl

/-- `P (G x) ≤ x` in every tense DRL-algebra. -/
theorem P_G_le (x : A) : P (G x) ≤ x :=
  P_le_iff_le_G.mpr le_rfl

/-- Dual future operator fixes the center: `F c = c`. -/
@[simp, grind =]
theorem F_center : F (center : A) = center := by
  rw [F_def, inv_center, G_center, inv_center]

/-- Dual past operator fixes the center: `P c = c`. -/
@[simp, grind =]
theorem P_center : P (center : A) = center := by
  rw [P_def, inv_center, H_center, inv_center]

/-- Universal future operator commutes with joining the center: `G (x ⊔ c) = G x ⊔ c`. -/
theorem G_sup_center (x : A) : G (x ⊔ center) = G x ⊔ center := by
  apply le_antisymm
  · exact (G_sup_le x center).trans (by rw [← F_def, F_center])
  · exact sup_le (G_mono le_sup_left) (G_center.symm.trans_le (G_mono le_sup_right))

/-- Universal past operator commutes with joining the center: `H (x ⊔ c) = H x ⊔ c`. -/
theorem H_sup_center (x : A) : H (x ⊔ center) = H x ⊔ center := by
  apply le_antisymm
  · exact (H_sup_le x center).trans (by rw [← P_def, P_center])
  · exact sup_le (H_mono le_sup_left) (H_center.symm.trans_le (H_mono le_sup_right))

/-- Existential future operator commutes with meeting the center: `F (x ⊓ c) = F x ⊓ c`. -/
theorem F_inf_center (x : A) : F (x ⊓ center) = F x ⊓ center := by
  rw [F_def, inv_inf, inv_center, G_sup_center, inv_sup, inv_center, F_def]

/-- Existential past operator commutes with meeting the center: `P (x ⊓ c) = P x ⊓ c`. -/
theorem P_inf_center (x : A) : P (x ⊓ center) = P x ⊓ center := by
  rw [P_def, inv_inf, inv_center, H_sup_center, inv_sup, inv_center, P_def]

/-- Automatic meet-conjunction inequality `(T4_inf)` for `(G, F)` in every tense DRL-algebra:
`G x ⊓ F y ≤ F (x ⊓ y)`. -/
theorem G_inf_F_le (x y : A) : G x ⊓ F y ≤ F (x ⊓ y) := by
  have h : G (inv y ⊔ inv x) ≤ G (inv y) ⊔ inv (G (inv (inv x))) :=
    G_sup_le (inv y) (inv x)
  rw [DRLAlgebra.inv_inv] at h
  calc
    G x ⊓ F y = inv (inv (G x)) ⊓ inv (G (inv y)) := by rw [DRLAlgebra.inv_inv, F_def]
    _ = inv (G (inv y)) ⊓ inv (inv (G x)) := inf_comm _ _
    _ = inv (G (inv y) ⊔ inv (G x)) := (inv_sup _ _).symm
    _ ≤ inv (G (inv y ⊔ inv x)) := inv_antitone h
    _ = F (x ⊓ y) := by rw [F_def, inv_inf, sup_comm]

/-- Automatic meet-conjunction inequality `(T4_inf)` for `(H, P)` in every tense DRL-algebra:
`H x ⊓ P y ≤ P (x ⊓ y)`. -/
theorem H_inf_P_le (x y : A) : H x ⊓ P y ≤ P (x ⊓ y) := by
  have h : H (inv y ⊔ inv x) ≤ H (inv y) ⊔ inv (H (inv (inv x))) :=
    H_sup_le (inv y) (inv x)
  rw [DRLAlgebra.inv_inv] at h
  calc
    H x ⊓ P y = inv (inv (H x)) ⊓ inv (H (inv y)) := by rw [DRLAlgebra.inv_inv, P_def]
    _ = inv (H (inv y)) ⊓ inv (inv (H x)) := inf_comm _ _
    _ = inv (H (inv y) ⊔ inv (H x)) := (inv_sup _ _).symm
    _ ≤ inv (H (inv y ⊔ inv x)) := inv_antitone h
    _ = P (x ⊓ y) := by rw [P_def, inv_inf, sup_comm]

end Properties

/-! ### Lemma 20 (`\label{Algunos ahorros}`): Equivalent Forms of `(t5)` -/

section EquivalentT5

variable {A : Type*} [DRLAlgebra A]

open DRLAlgebra

/-- Equivalence of `(t5)` and `(t7)` for a single operator `U` with dual `V x := ~U(~x)`. -/
theorem t5_iff_t7_single (U : A → A) :
    (∀ x y : A, U (x ⇨ y) ≤ U x ⇨ U y) ↔
      (∀ x y : A, U x * inv (U (inv (inv y))) ≤ inv (U (inv (x * inv y)))) := by
  constructor
  · intro ht5 x y
    have h := ht5 x y
    rw [himp_eq_inv_mul_inv, himp_eq_inv_mul_inv, le_inv_iff_le_inv] at h
    simpa [DRLAlgebra.inv_inv] using h
  · intro ht7 x y
    rw [himp_eq_inv_mul_inv, himp_eq_inv_mul_inv, le_inv_iff_le_inv]
    simpa [DRLAlgebra.inv_inv] using ht7 x y

/-- Equivalence of `(t7)` and `(t8)` (in its past-dualized form `V x * U y ≤ V (x * y)`). -/
theorem t7_iff_t8_single (U : A → A) :
    (∀ x y : A, U x * inv (U (inv (inv y))) ≤ inv (U (inv (x * inv y)))) ↔
      (∀ x y : A, inv (U (inv x)) * U y ≤ inv (U (inv (x * y)))) := by
  constructor
  · intro ht7 x y
    have h := ht7 y (inv x)
    simpa [DRLAlgebra.inv_inv, mul_comm] using h
  · intro ht8 x y
    have h := ht8 (inv y) x
    simpa [DRLAlgebra.inv_inv, mul_comm] using h

/-- Equivalence of `(t8)` (`V x * U y ≤ V (x * y)`) and `(t6)` (`U (x ⇨ y) ≤ V x ⇨ V y`)
whenever `U` is monotone. -/
theorem t8_iff_t6_single {U : A → A} (hU : Monotone U) :
    (∀ x y : A, inv (U (inv x)) * U y ≤ inv (U (inv (x * y)))) ↔
      (∀ x y : A, U (x ⇨ y) ≤ inv (U (inv x)) ⇨ inv (U (inv y))) := by
  have hV : Monotone (fun z : A ↦ inv (U (inv z))) :=
    fun _ _ h ↦ inv_antitone (hU (inv_antitone h))
  constructor
  · intro ht8 x y
    rw [← mul_le_iff_le_himp_left, mul_comm]
    calc
      inv (U (inv x)) * U (x ⇨ y) ≤ inv (U (inv (x * (x ⇨ y)))) := ht8 x (x ⇨ y)
      _ ≤ inv (U (inv y)) := hV (CommResiduatedLattice.mul_himp_le x y)
  · intro ht6 x y
    rw [mul_comm, mul_le_iff_le_himp_left]
    calc
      U y ≤ U (x ⇨ (x * y)) := hU (CommResiduatedLattice.le_himp_mul x y)
      _ ≤ inv (U (inv x)) ⇨ inv (U (inv (x * y))) := ht6 x (x * y)

/-- For monotone operators `G, H` on a DRL-algebra `A` with `F x := ~G(~x)` and `P x := ~H(~x)`,
condition `(t5)` is equivalent to `(t6)`. -/
theorem t5_iff_t6 {G H : A → A} (hG : Monotone G) (hH : Monotone H) :
    let F : A → A := fun x ↦ inv (G (inv x))
    let P : A → A := fun x ↦ inv (H (inv x))
    ((∀ x y : A, G (x ⇨ y) ≤ G x ⇨ G y) ∧ (∀ x y : A, H (x ⇨ y) ≤ H x ⇨ H y)) ↔
    ((∀ x y : A, G (x ⇨ y) ≤ F x ⇨ F y) ∧ (∀ x y : A, H (x ⇨ y) ≤ P x ⇨ P y)) :=
  and_congr
    ((t5_iff_t7_single G).trans ((t7_iff_t8_single G).trans (t8_iff_t6_single hG)))
    ((t5_iff_t7_single H).trans ((t7_iff_t8_single H).trans (t8_iff_t6_single hH)))

/-- On any DRL-algebra `A` with `F x := ~G(~x)` and `P x := ~H(~x)`, condition `(t5)` is
equivalent to `(t7)`. -/
theorem t5_iff_t7 (G H : A → A) :
    let F : A → A := fun x ↦ inv (G (inv x))
    let P : A → A := fun x ↦ inv (H (inv x))
    ((∀ x y : A, G (x ⇨ y) ≤ G x ⇨ G y) ∧ (∀ x y : A, H (x ⇨ y) ≤ H x ⇨ H y)) ↔
    ((∀ x y : A, G x * F (inv y) ≤ F (x * inv y)) ∧
     (∀ x y : A, H x * P (inv y) ≤ P (x * inv y))) :=
  and_congr (t5_iff_t7_single G) (t5_iff_t7_single H)

/-- On any DRL-algebra `A` with `F x := ~G(~x)` and `P x := ~H(~x)`, condition `(t5)` is
equivalent to `(t8)`: `F x * G y ≤ F (x * y)` and `P x * H y ≤ P (x * y)`. -/
theorem t5_iff_t8 (G H : A → A) :
    let F : A → A := fun x ↦ inv (G (inv x))
    let P : A → A := fun x ↦ inv (H (inv x))
    ((∀ x y : A, G (x ⇨ y) ≤ G x ⇨ G y) ∧ (∀ x y : A, H (x ⇨ y) ≤ H x ⇨ H y)) ↔
    ((∀ x y : A, F x * G y ≤ F (x * y)) ∧
     (∀ x y : A, P x * H y ≤ P (x * y))) :=
  and_congr
    ((t5_iff_t7_single G).trans (t7_iff_t8_single G))
    ((t5_iff_t7_single H).trans (t7_iff_t8_single H))

/-- For monotone operators `G, H` on a DRL-algebra `A` with `F x := ~G(~x)` and `P x := ~H(~x)`,
condition `(t5)` is equivalent to the conjunction of `(t6)`, `(t7)`, and `(t8)`. -/
theorem t5_iff_t6_t7_t8 {G H : A → A} (hG : Monotone G) (hH : Monotone H) :
    let F : A → A := fun x ↦ inv (G (inv x))
    let P : A → A := fun x ↦ inv (H (inv x))
    ((∀ x y : A, G (x ⇨ y) ≤ G x ⇨ G y) ∧ (∀ x y : A, H (x ⇨ y) ≤ H x ⇨ H y)) ↔
    (((∀ x y : A, G (x ⇨ y) ≤ F x ⇨ F y) ∧ (∀ x y : A, H (x ⇨ y) ≤ P x ⇨ P y)) ∧
     ((∀ x y : A, G x * F (inv y) ≤ F (x * inv y)) ∧
      (∀ x y : A, H x * P (inv y) ≤ P (x * inv y))) ∧
     ((∀ x y : A, F x * G y ≤ F (x * y)) ∧
      (∀ x y : A, P x * H y ≤ P (x * y)))) :=
  ⟨fun h ↦ ⟨(t5_iff_t6 hG hH).mp h, (t5_iff_t7 G H).mp h, (t5_iff_t8 G H).mp h⟩,
   fun ⟨h6, _, _⟩ ↦ (t5_iff_t6 hG hH).mpr h6⟩

end EquivalentT5

/-- Multiplicative law `G x * F y ≤ F (x * y)` in every `TenseDRLAlgebra`. -/
theorem G_mul_F_le {A : Type*} [TenseDRLAlgebra A] (x y : A) :
    G x * F y ≤ F (x * y) := by
  have h := (t5_iff_t7_single (A := A) G).mp G_himp_le x (DRLAlgebra.inv y)
  simpa [F_def, DRLAlgebra.inv_inv] using h

/-- Multiplicative law `H x * P y ≤ P (x * y)` in every `TenseDRLAlgebra`. -/
theorem H_mul_P_le {A : Type*} [TenseDRLAlgebra A] (x y : A) :
    H x * P y ≤ P (x * y) := by
  have h := (t5_iff_t7_single (A := A) H).mp H_himp_le x (DRLAlgebra.inv y)
  simpa [P_def, DRLAlgebra.inv_inv] using h

/-- Every `TenseDRLAlgebra` is canonically a `StrongTenseICRDLAlgebra` (and hence a
`TenseICRDLAlgebra`) with `F x = ~G(~x)` and `P x = ~H(~x)`. -/
@[instance_reducible]
def toStrongTenseICRDLAlgebra (A : Type*) [TenseDRLAlgebra A] : StrongTenseICRDLAlgebra A where
  G := G
  H := H
  F := F
  P := P
  P_le_iff_le_G := P_le_iff_le_G
  F_le_iff_le_H := F_le_iff_le_H
  G_bot := G_bot
  H_bot := H_bot
  G_mul_F_le := G_mul_F_le
  H_mul_P_le := H_mul_P_le
  G_sup_le := G_sup_le
  H_sup_le := H_sup_le
  G_himp_le := G_himp_le
  H_himp_le := H_himp_le
  G_inf_F_le := G_inf_F_le
  H_inf_P_le := H_inf_P_le

end TenseDRLAlgebra

end Papers.arxiv_2312_10876
