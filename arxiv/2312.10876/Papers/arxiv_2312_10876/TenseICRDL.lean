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

public import Papers.arxiv_2312_10876.ICRDL

/-!
# Tense Operators on ICRDL-Algebras and Connections to Tense Boolean Algebras

This module formalizes Section 1 ((TB1)–(TB3)) and Section 3 of Calomino, Pelaitay, and Zuluaga
Botero, *An alternative definition of tense operators on residuated lattices*
(`arXiv:2312.10876v1`):

- `TenseBooleanAlgebra`: classical tense Boolean algebras `(B, G, H)` satisfying `(TB1)`–`(TB3)`
  (Section 1, lines 61–66).
- `BakhshiTenseRL`: Bakhshi's tense residuated lattices (`(TRL0)`–`(TRL2)`).
- `TenseICRDLAlgebra`: tense ICRDL-algebras `(L, G, H, F, P)` satisfying `(T1)`–`(T6)`
  (Definition 6, `\label{def2}`).
- `StrongTenseICRDLAlgebra`: tense ICRDL-algebras additionally satisfying the meet-conjunction
  condition `(T4_inf)`: `G x ⊓ F y ≤ F (x ⊓ y)` and `H x ⊓ P y ≤ P (x ⊓ y)`, which holds
  automatically on every tense Heyting algebra (`* = ⊓`) and on `C(A)` for every tense DRL-algebra
  `A`, and is necessary and sufficient for the Kalman construction `K(L)` to satisfy `(t4)`.
- Proposition 10 (`(T7)`–`(T19)`), Lemma 11 (`(T6) ↔ (T6')` under monotonicity), Remark 12
  (literature comparison with Chajda–Paseka fuzzy dynamic algebras), Proposition 13
  (`\label{propo_pro}`), and Proposition 14 (`\label{propo_neg}`).
- Section 3.2: regularized operators `regG, regH, regF, regP` on `ICRDLAlgebra.Regular L`,
  conditions `(A1)` and `(A2)`, Remark 15 (`\label{re_A1-A2}`), and Theorem 16.

## Main declarations

- `TenseBooleanAlgebra`, `BakhshiTenseRL`, `TenseICRDLAlgebra`, `StrongTenseICRDLAlgebra`.
- `TenseICRDLAlgebra.G_himp_le_F_himp`, `TenseICRDLAlgebra.H_himp_le_P_himp`,
  `TenseICRDLAlgebra.G_top`, `TenseICRDLAlgebra.H_top`,
  `TenseICRDLAlgebra.G_inf`, `TenseICRDLAlgebra.H_inf`,
  `TenseICRDLAlgebra.le_G_P`, `TenseICRDLAlgebra.le_H_F`,
  `TenseICRDLAlgebra.F_bot`, `TenseICRDLAlgebra.P_bot`,
  `TenseICRDLAlgebra.F_sup`, `TenseICRDLAlgebra.P_sup`,
  `TenseICRDLAlgebra.F_H_le`, `TenseICRDLAlgebra.P_G_le`,
  `TenseICRDLAlgebra.G_mono`, `TenseICRDLAlgebra.H_mono`,
  `TenseICRDLAlgebra.F_mono`, `TenseICRDLAlgebra.P_mono`,
  `TenseICRDLAlgebra.mul_F_le`, `TenseICRDLAlgebra.mul_P_le`,
  `TenseICRDLAlgebra.F_mul_eq_bot_iff`, `TenseICRDLAlgebra.G_sup_H_le`,
  `TenseICRDLAlgebra.H_sup_G_le`, `TenseICRDLAlgebra.sup_H_eq_top_iff`.
- `ICRDLAlgebra.himp_tense_iff_mul_tense`: Lemma 11 (`(T6) ↔ (T6')`).
- `TenseICRDLAlgebra.G_mul_F_himp_le`, `TenseICRDLAlgebra.H_mul_P_himp_le`: Proposition 13.
- `TenseICRDLAlgebra.G_neg_le_neg_G`, `TenseICRDLAlgebra.G_neg_le_neg_F`,
  `TenseICRDLAlgebra.G_le_neg_F_neg`, `TenseICRDLAlgebra.F_neg_le_neg_G`: Proposition 14.
- `TenseICRDLAlgebra.regG`, `TenseICRDLAlgebra.regH`, `TenseICRDLAlgebra.regF`,
  `TenseICRDLAlgebra.regP`, `TenseICRDLAlgebra.HasA1A2`,
  `TenseICRDLAlgebra.isPseudocomplemented_iff_regular_tenseBooleanAlgebra`,
  `TenseICRDLAlgebra.regular_tenseBooleanAlgebra_of_isPseudocomplemented_A1A2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.10876v1`), Section 1
(lines 61–66) and Section 3 (lines 151–373):

- Section 1 (TB1)–(TB3) (lines 61–66): `TenseBooleanAlgebra`.
- Definition 6 (`\label{def2}`, lines 160–171): `TenseICRDLAlgebra`.
- Remark 7 (lines 173–174): `ICRDLAlgebra.ofHeytingAlgebra`,
  `StrongTenseICRDLAlgebra.ofHeytingAlgebra`.
- Remark 8 (`\label{rem1}`, lines 180–230): `BakhshiTenseRL` (and `SixElemRemark1` in
  `TenseICRDLCounterexamples.lean`).
- Remark 9 (`\label{rem2}`, lines 232–254): `FourChainRemark2` in
  `TenseICRDLCounterexamples.lean`.
- Proposition 10 ((T7)–(T19), lines 259–276): `TenseICRDLAlgebra.G_himp_le_F_himp` through
  `TenseICRDLAlgebra.sup_H_eq_top_iff`.
- Lemma 11 ((T6) ↔ (T6'), lines 281–293): `ICRDLAlgebra.himp_tense_iff_mul_tense`,
  `ICRDLAlgebra.himp_tense_iff_mul_tense_pair`.
- Remark 12 (lines 295–297): one-sentence literature note pointing to fuzzy dynamic algebras in
  the sense of Chajda and Paseka (2015), whose external axioms are not stated in `main.tex`.
- Proposition 13 (`\label{propo_pro}`, lines 300–312): `TenseICRDLAlgebra.G_mul_F_himp_le`,
  `TenseICRDLAlgebra.H_mul_P_himp_le`.
- Proposition 14 (`\label{propo_neg}`, lines 324–335): `TenseICRDLAlgebra.G_neg_le_neg_G` through
  `TenseICRDLAlgebra.P_neg_le_neg_H`.
- Remark 15 (`\label{re_A1-A2}`, lines 350–352): `TenseICRDLAlgebra.G_eq_neg_F_neg`,
  `TenseICRDLAlgebra.H_eq_neg_P_neg`.
- Theorem 16 (lines 354–373):
  `TenseICRDLAlgebra.isPseudocomplemented_iff_regular_tenseBooleanAlgebra`,
  `TenseICRDLAlgebra.regular_tenseBooleanAlgebra_of_isPseudocomplemented_A1A2`.
-/

@[expose] public section

namespace Papers.arxiv_2312_10876

open ICRDLAlgebra

/-! ### Classical Tense Boolean Algebras and Bakhshi's Tense Residuated Lattices -/

/-- A classical tense Boolean algebra `(B, G, H)`: a Boolean algebra `B` with unary operators
`G, H` preserving `⊤` and `⊓`, satisfying `x ≤ G (H xᶜ)ᶜ` and `x ≤ H (G xᶜ)ᶜ`. -/
class TenseBooleanAlgebra (B : Type*) extends BooleanAlgebra B where
  /-- Universal future operator `G`. -/
  G : B → B
  /-- Universal past operator `H`. -/
  H : B → B
  /-- `(TB1)`, future: `G ⊤ = ⊤`. -/
  G_top : G ⊤ = ⊤
  /-- `(TB1)`, past: `H ⊤ = ⊤`. -/
  H_top : H ⊤ = ⊤
  /-- `(TB2)`, future: `G (x ⊓ y) = G x ⊓ G y`. -/
  G_inf (x y : B) : G (x ⊓ y) = G x ⊓ G y
  /-- `(TB2)`, past: `H (x ⊓ y) = H x ⊓ H y`. -/
  H_inf (x y : B) : H (x ⊓ y) = H x ⊓ H y
  /-- `(TB3)`, future-past: `x ≤ G (H xᶜ)ᶜ`. -/
  le_G_P (x : B) : x ≤ G (H xᶜ)ᶜ
  /-- `(TB3)`, past-future: `x ≤ H (G xᶜ)ᶜ`. -/
  le_H_F (x : B) : x ≤ H (G xᶜ)ᶜ

namespace TenseBooleanAlgebra

variable {B : Type*} [TenseBooleanAlgebra B]

/-- Dual existential future operator `F x := (G xᶜ)ᶜ` on a tense Boolean algebra. -/
def F (x : B) : B := (G xᶜ)ᶜ

/-- Dual existential past operator `P x := (H xᶜ)ᶜ` on a tense Boolean algebra. -/
def P (x : B) : B := (H xᶜ)ᶜ

/-- Definitional unfolding of `TenseBooleanAlgebra.F`. -/
theorem F_def (x : B) : F x = (G xᶜ)ᶜ := rfl

/-- Definitional unfolding of `TenseBooleanAlgebra.P`. -/
theorem P_def (x : B) : P x = (H xᶜ)ᶜ := rfl

/-- Canonical identity `TenseBooleanAlgebra` structure on `Bool` (`G = H = id`). -/
instance instBool : TenseBooleanAlgebra Bool where
  G := id
  H := id
  G_top := rfl
  H_top := rfl
  G_inf _ _ := rfl
  H_inf _ _ := rfl
  le_G_P x := by cases x <;> decide
  le_H_F x := by cases x <;> decide

end TenseBooleanAlgebra

/-- Bakhshi's tense residuated lattice `(L, G, H)` satisfying `(TRL0)`–`(TRL2)`, instantiated on
an ICRDL-algebra with `F(x) := ¬G(¬x)` and `P(x) := ¬H(¬x)`. -/
class BakhshiTenseRL (L : Type*) extends ICRDLAlgebra L where
  /-- Universal future operator `G`. -/
  G : L → L
  /-- Universal past operator `H`. -/
  H : L → L
  /-- `(TRL0)`, future: `G ⊤ = ⊤`. -/
  G_top : G ⊤ = ⊤
  /-- `(TRL0)`, past: `H ⊤ = ⊤`. -/
  H_top : H ⊤ = ⊤
  /-- `(TRL1)`, future: `G (x ⇨ y) ≤ G x ⇨ G y`. -/
  G_himp_le (x y : L) : G (x ⇨ y) ≤ G x ⇨ G y
  /-- `(TRL1)`, past: `H (x ⇨ y) ≤ H x ⇨ H y`. -/
  H_himp_le (x y : L) : H (x ⇨ y) ≤ H x ⇨ H y
  /-- `(TRL2)`, future-past: `x ≤ G (¬H(¬x))`. -/
  le_G_neg_H_neg (x : L) : x ≤ G (neg (H (neg x)))
  /-- `(TRL2)`, past-future: `x ≤ H (¬G(¬x))`. -/
  le_H_neg_G_neg (x : L) : x ≤ H (neg (G (neg x)))

/-! ### Tense ICRDL-Algebras (Definition 6) and Strong Tense ICRDL-Algebras -/

/-- A tense ICRDL-algebra `(L, G, H, F, P)`: an ICRDL-algebra equipped with unary tense operators
`G, H, F, P` satisfying `(T1)`–`(T6)`. -/
class TenseICRDLAlgebra (L : Type*) extends ICRDLAlgebra L where
  /-- Universal future operator `G`. -/
  G : L → L
  /-- Universal past operator `H`. -/
  H : L → L
  /-- Existential future operator `F`. -/
  F : L → L
  /-- Existential past operator `P`. -/
  P : L → L
  /-- `(T1)`: Galois connection `P x ≤ y ↔ x ≤ G y`. -/
  P_le_iff_le_G {x y : L} : P x ≤ y ↔ x ≤ G y
  /-- `(T2)`: Galois connection `F x ≤ y ↔ x ≤ H y`. -/
  F_le_iff_le_H {x y : L} : F x ≤ y ↔ x ≤ H y
  /-- `(T3)`, future: `G ⊥ = ⊥`. -/
  G_bot : G ⊥ = ⊥
  /-- `(T3)`, past: `H ⊥ = ⊥`. -/
  H_bot : H ⊥ = ⊥
  /-- `(T4)`, future: `G x * F y ≤ F (x * y)`. -/
  G_mul_F_le (x y : L) : G x * F y ≤ F (x * y)
  /-- `(T4)`, past: `H x * P y ≤ P (x * y)`. -/
  H_mul_P_le (x y : L) : H x * P y ≤ P (x * y)
  /-- `(T5)`, future: `G (x ⊔ y) ≤ G x ⊔ F y`. -/
  G_sup_le (x y : L) : G (x ⊔ y) ≤ G x ⊔ F y
  /-- `(T5)`, past: `H (x ⊔ y) ≤ H x ⊔ P y`. -/
  H_sup_le (x y : L) : H (x ⊔ y) ≤ H x ⊔ P y
  /-- `(T6)`, future: `G (x ⇨ y) ≤ G x ⇨ G y`. -/
  G_himp_le (x y : L) : G (x ⇨ y) ≤ G x ⇨ G y
  /-- `(T6)`, past: `H (x ⇨ y) ≤ H x ⇨ H y`. -/
  H_himp_le (x y : L) : H (x ⇨ y) ≤ H x ⇨ H y

/-- A meet-compatible (strong) tense ICRDL-algebra: a tense ICRDL-algebra additionally satisfying
the meet-conjunction inequalities `(T4_inf)`: `G x ⊓ F y ≤ F (x ⊓ y)` and
`H x ⊓ P y ≤ P (x ⊓ y)`. This condition is automatic in tense Heyting algebras (where `* = ⊓`) and
is necessary and sufficient for the Kalman construction `K(L)` to satisfy axiom `(t4)` of tense
DRL-algebras. -/
class StrongTenseICRDLAlgebra (L : Type*) extends TenseICRDLAlgebra L where
  /-- Meet-conjunction law for `(G, F)`: `G x ⊓ F y ≤ F (x ⊓ y)`. -/
  G_inf_F_le (x y : L) : G x ⊓ F y ≤ F (x ⊓ y)
  /-- Meet-conjunction law for `(H, P)`: `H x ⊓ P y ≤ P (x ⊓ y)`. -/
  H_inf_P_le (x y : L) : H x ⊓ P y ≤ P (x ⊓ y)

/-- Every Heyting algebra carries a canonical `ICRDLAlgebra` structure with monoidal product
`* = ⊓`. -/
@[instance_reducible]
def ICRDLAlgebra.ofHeytingAlgebra (A : Type*) [HeytingAlgebra A] : ICRDLAlgebra A where
  mul := (· ⊓ ·)
  one := ⊤
  mul_assoc := inf_assoc
  one_mul := top_inf_eq
  mul_one := inf_top_eq
  mul_comm := inf_comm
  mul_le_iff_le_himp {x y z} := by
    change x ⊓ y ≤ z ↔ y ≤ x ⇨ z
    rw [inf_comm]
    exact le_himp_iff.symm
  one_eq_top := rfl

/-- Every tense Heyting algebra `(A, G, H, F, P)` (satisfying `(T1)`–`(T6)` with respect to
`* = ⊓`) is a `StrongTenseICRDLAlgebra` (hence a `TenseICRDLAlgebra`). -/
@[instance_reducible]
def StrongTenseICRDLAlgebra.ofHeytingAlgebra (A : Type*) [HeytingAlgebra A]
    (G H F P : A → A)
    (hPG : ∀ x y : A, P x ≤ y ↔ x ≤ G y) (hFH : ∀ x y : A, F x ≤ y ↔ x ≤ H y)
    (hGbot : G ⊥ = ⊥) (hHbot : H ⊥ = ⊥)
    (hGF : ∀ x y : A, G x ⊓ F y ≤ F (x ⊓ y)) (hHP : ∀ x y : A, H x ⊓ P y ≤ P (x ⊓ y))
    (hGsup : ∀ x y : A, G (x ⊔ y) ≤ G x ⊔ F y) (hHsup : ∀ x y : A, H (x ⊔ y) ≤ H x ⊔ P y)
    (hGhimp : ∀ x y : A, G (x ⇨ y) ≤ G x ⇨ G y) (hHhimp : ∀ x y : A, H (x ⇨ y) ≤ H x ⇨ H y) :
    StrongTenseICRDLAlgebra A :=
  let inst : ICRDLAlgebra A := ICRDLAlgebra.ofHeytingAlgebra A
  { toICRDLAlgebra := inst
    G := G
    H := H
    F := F
    P := P
    P_le_iff_le_G := @fun x y ↦ hPG x y
    F_le_iff_le_H := @fun x y ↦ hFH x y
    G_bot := hGbot
    H_bot := hHbot
    G_mul_F_le := hGF
    H_mul_P_le := hHP
    G_sup_le := hGsup
    H_sup_le := hHsup
    G_himp_le := hGhimp
    H_himp_le := hHhimp
    G_inf_F_le := hGF
    H_inf_P_le := hHP }

namespace TenseICRDLAlgebra

section Properties

variable {L : Type*} [TenseICRDLAlgebra L]

attribute [simp, grind =] G_bot H_bot

/-- `(P, G)` is a Galois connection on `L`. -/
theorem gc_P_G : GaloisConnection (P : L → L) (G : L → L) :=
  fun _ _ ↦ P_le_iff_le_G

/-- `(F, H)` is a Galois connection on `L`. -/
theorem gc_F_H : GaloisConnection (F : L → L) (H : L → L) :=
  fun _ _ ↦ F_le_iff_le_H

/-- Derived implication law `(T7)`, future: `G (x ⇨ y) ≤ F x ⇨ F y`. -/
theorem G_himp_le_F_himp (x y : L) : G (x ⇨ y) ≤ F x ⇨ F y := by
  rw [← mul_le_iff_le_himp_left]
  calc
    G (x ⇨ y) * F x ≤ F ((x ⇨ y) * x) := G_mul_F_le (x ⇨ y) x
    _ ≤ F y := gc_F_H.monotone_l (CommResiduatedLattice.himp_mul_le x y)

/-- Derived implication law `(T7)`, past: `H (x ⇨ y) ≤ P x ⇨ P y`. -/
theorem H_himp_le_P_himp (x y : L) : H (x ⇨ y) ≤ P x ⇨ P y := by
  rw [← mul_le_iff_le_himp_left]
  calc
    H (x ⇨ y) * P x ≤ P ((x ⇨ y) * x) := H_mul_P_le (x ⇨ y) x
    _ ≤ P y := gc_P_G.monotone_l (CommResiduatedLattice.himp_mul_le x y)

/-- Top preservation `(T8)`, future: `G ⊤ = ⊤`. -/
@[simp, grind =]
theorem G_top : G (⊤ : L) = ⊤ :=
  gc_P_G.u_top

/-- Top preservation `(T8)`, past: `H ⊤ = ⊤`. -/
@[simp, grind =]
theorem H_top : H (⊤ : L) = ⊤ :=
  gc_F_H.u_top

/-- Monoid unit preservation `(T8)`, future: `G 1 = 1`. -/
@[grind =]
theorem G_one : G (1 : L) = 1 := by
  rw [one_eq_top, G_top]

/-- Monoid unit preservation `(T8)`, past: `H 1 = 1`. -/
@[grind =]
theorem H_one : H (1 : L) = 1 := by
  rw [one_eq_top, H_top]

/-- Meet preservation `(T9)`, future: `G (x ⊓ y) = G x ⊓ G y`. -/
@[simp, grind =]
theorem G_inf (x y : L) : G (x ⊓ y) = G x ⊓ G y :=
  gc_P_G.u_inf

/-- Meet preservation `(T9)`, past: `H (x ⊓ y) = H x ⊓ H y`. -/
@[simp, grind =]
theorem H_inf (x y : L) : H (x ⊓ y) = H x ⊓ H y :=
  gc_F_H.u_inf

/-- Galois unit `(T10)`, future-past: `x ≤ G (P x)`. -/
theorem le_G_P (x : L) : x ≤ G (P x) :=
  gc_P_G.le_u_l x

/-- Galois unit `(T10)`, past-future: `x ≤ H (F x)`. -/
theorem le_H_F (x : L) : x ≤ H (F x) :=
  gc_F_H.le_u_l x

/-- Bottom preservation `(T11)`, future: `F ⊥ = ⊥`. -/
@[simp, grind =]
theorem F_bot : F (⊥ : L) = ⊥ :=
  gc_F_H.l_bot

/-- Bottom preservation `(T11)`, past: `P ⊥ = ⊥`. -/
@[simp, grind =]
theorem P_bot : P (⊥ : L) = ⊥ :=
  gc_P_G.l_bot

/-- Join preservation `(T12)`, future: `F (x ⊔ y) = F x ⊔ F y`. -/
@[simp, grind =]
theorem F_sup (x y : L) : F (x ⊔ y) = F x ⊔ F y :=
  gc_F_H.l_sup

/-- Join preservation `(T12)`, past: `P (x ⊔ y) = P x ⊔ P y`. -/
@[simp, grind =]
theorem P_sup (x y : L) : P (x ⊔ y) = P x ⊔ P y :=
  gc_P_G.l_sup

/-- Galois counit `(T13)`, future-past: `F (H x) ≤ x`. -/
theorem F_H_le (x : L) : F (H x) ≤ x :=
  gc_F_H.l_u_le x

/-- Galois counit `(T13)`, past-future: `P (G x) ≤ x`. -/
theorem P_G_le (x : L) : P (G x) ≤ x :=
  gc_P_G.l_u_le x

/-- Monotonicity `(T14)` of `G`. -/
theorem G_mono : Monotone (G : L → L) :=
  gc_P_G.monotone_u

/-- Monotonicity `(T14)` of `H`. -/
theorem H_mono : Monotone (H : L → L) :=
  gc_F_H.monotone_u

/-- Monotonicity `(T15)` of `F`. -/
theorem F_mono : Monotone (F : L → L) :=
  gc_F_H.monotone_l

/-- Monotonicity `(T15)` of `P`. -/
theorem P_mono : Monotone (P : L → L) :=
  gc_P_G.monotone_l

/-- Future universal operator lies below existential operator: `G x ≤ F x`. -/
theorem G_le_F (x : L) : G x ≤ F x := by
  have h := G_sup_le (⊥ : L) x
  simpa [G_bot] using h

/-- Past universal operator lies below existential operator: `H x ≤ P x`. -/
theorem H_le_P (x : L) : H x ≤ P x := by
  have h := H_sup_le (⊥ : L) x
  simpa [H_bot] using h

/-- `F ⊤ = ⊤` in every tense ICRDL-algebra. -/
@[simp, grind =]
theorem F_top : F (⊤ : L) = ⊤ :=
  top_unique (G_top.symm.trans_le (G_le_F ⊤))

/-- `P ⊤ = ⊤` in every tense ICRDL-algebra. -/
@[simp, grind =]
theorem P_top : P (⊤ : L) = ⊤ :=
  top_unique (H_top.symm.trans_le (H_le_P ⊤))

/-- Product-push law `(T16)`, future: `x * F y ≤ F (P x * y)`. -/
theorem mul_F_le (x y : L) : x * F y ≤ F (P x * y) :=
  (ICRDLAlgebra.mul_le_mul_right (le_G_P x) (F y)).trans (G_mul_F_le (P x) y)

/-- Product-push law `(T16)`, past: `x * P y ≤ P (F x * y)`. -/
theorem mul_P_le (x y : L) : x * P y ≤ P (F x * y) :=
  (ICRDLAlgebra.mul_le_mul_right (le_H_F x) (P y)).trans (H_mul_P_le (F x) y)

/-- Orthogonality adjunction `(T17)`: `F x * y = ⊥ ↔ x * P y = ⊥`. -/
theorem F_mul_eq_bot_iff (x y : L) : F x * y = ⊥ ↔ x * P y = ⊥ := by
  constructor
  · intro h
    apply le_bot_iff.mp
    calc
      x * P y ≤ P (F x * y) := mul_P_le x y
      _ = P ⊥ := by rw [h]
      _ = ⊥ := P_bot
  · intro h
    apply le_bot_iff.mp
    calc
      F x * y = y * F x := mul_comm _ _
      _ ≤ F (P y * x) := mul_F_le y x
      _ = F (x * P y) := by rw [mul_comm]
      _ = F ⊥ := by rw [h]
      _ = ⊥ := F_bot

/-- Join-counit inequality `(T18)`, future: `G (x ⊔ H y) ≤ G x ⊔ y`. -/
theorem G_sup_H_le (x y : L) : G (x ⊔ H y) ≤ G x ⊔ y :=
  (G_sup_le x (H y)).trans (sup_le_sup_left (F_H_le y) (G x))

/-- Join-counit inequality `(T18)`, past: `H (x ⊔ G y) ≤ H x ⊔ y`. -/
theorem H_sup_G_le (x y : L) : H (x ⊔ G y) ≤ H x ⊔ y :=
  (H_sup_le x (G y)).trans (sup_le_sup_left (P_G_le y) (H x))

/-- Top-join equivalence `(T19)`: `x ⊔ H y = ⊤ ↔ G x ⊔ y = ⊤`. -/
theorem sup_H_eq_top_iff (x y : L) : x ⊔ H y = ⊤ ↔ G x ⊔ y = ⊤ := by
  constructor
  · intro h
    apply top_unique
    calc
      ⊤ = G ⊤ := G_top.symm
      _ = G (x ⊔ H y) := by rw [h]
      _ ≤ G x ⊔ y := G_sup_H_le x y
  · intro h
    apply top_unique
    calc
      ⊤ = H ⊤ := H_top.symm
      _ = H (y ⊔ G x) := by rw [sup_comm, h]
      _ ≤ H y ⊔ x := H_sup_G_le y x
      _ = x ⊔ H y := sup_comm _ _

/-- Future modus-ponens distribution: `G x * F (x ⇨ y) ≤ F y`. -/
theorem G_mul_F_himp_le (x y : L) : G x * F (x ⇨ y) ≤ F y :=
  (G_mul_F_le x (x ⇨ y)).trans (F_mono (CommResiduatedLattice.mul_himp_le x y))

/-- Past modus-ponens distribution: `H x * P (x ⇨ y) ≤ P y`. -/
theorem H_mul_P_himp_le (x y : L) : H x * P (x ⇨ y) ≤ P y :=
  (H_mul_P_le x (x ⇨ y)).trans (P_mono (CommResiduatedLattice.mul_himp_le x y))

/-- Multiplicative super-distributivity for `G`: `G x * G y ≤ G (x * y)`. -/
theorem G_mul_G_le (x y : L) : G x * G y ≤ G (x * y) := by
  rw [CommResiduatedLattice.mul_le_iff_le_himp]
  calc
    G y ≤ G (x ⇨ (x * y)) := G_mono (CommResiduatedLattice.le_himp_mul x y)
    _ ≤ G x ⇨ G (x * y) := G_himp_le x (x * y)

/-- Multiplicative super-distributivity for `H`: `H x * H y ≤ H (x * y)`. -/
theorem H_mul_H_le (x y : L) : H x * H y ≤ H (x * y) := by
  rw [CommResiduatedLattice.mul_le_iff_le_himp]
  calc
    H y ≤ H (x ⇨ (x * y)) := H_mono (CommResiduatedLattice.le_himp_mul x y)
    _ ≤ H x ⇨ H (x * y) := H_himp_le x (x * y)

/-- Negation inequality for universal future: `G (¬x) ≤ ¬G x`. -/
theorem G_neg_le_neg_G (x : L) : G (neg x) ≤ neg (G x) := by
  rw [le_neg_iff]
  apply le_bot_iff.mp
  calc
    G (neg x) * G x ≤ G (neg x * x) := G_mul_G_le (neg x) x
    _ = G ⊥ := by rw [neg_mul_self]
    _ = ⊥ := G_bot

/-- Negation inequality for universal past: `H (¬x) ≤ ¬H x`. -/
theorem H_neg_le_neg_H (x : L) : H (neg x) ≤ neg (H x) := by
  rw [le_neg_iff]
  apply le_bot_iff.mp
  calc
    H (neg x) * H x ≤ H (neg x * x) := H_mul_H_le (neg x) x
    _ = H ⊥ := by rw [neg_mul_self]
    _ = ⊥ := H_bot

/-- Mixed negation inequality: `G (¬x) ≤ ¬F x`. -/
theorem G_neg_le_neg_F (x : L) : G (neg x) ≤ neg (F x) := by
  rw [le_neg_iff]
  apply le_bot_iff.mp
  calc
    G (neg x) * F x ≤ F (neg x * x) := G_mul_F_le (neg x) x
    _ = F ⊥ := by rw [neg_mul_self]
    _ = ⊥ := F_bot

/-- Mixed negation inequality: `H (¬x) ≤ ¬P x`. -/
theorem H_neg_le_neg_P (x : L) : H (neg x) ≤ neg (P x) := by
  rw [le_neg_iff]
  apply le_bot_iff.mp
  calc
    H (neg x) * P x ≤ P (neg x * x) := H_mul_P_le (neg x) x
    _ = P ⊥ := by rw [neg_mul_self]
    _ = ⊥ := P_bot

/-- Dual negation upper bound: `G x ≤ ¬F (¬x)`. -/
theorem G_le_neg_F_neg (x : L) : G x ≤ neg (F (neg x)) := by
  rw [le_neg_iff]
  apply le_bot_iff.mp
  calc
    G x * F (neg x) ≤ F (x * neg x) := G_mul_F_le x (neg x)
    _ = F ⊥ := by rw [mul_neg_self]
    _ = ⊥ := F_bot

/-- Dual negation upper bound: `H x ≤ ¬P (¬x)`. -/
theorem H_le_neg_P_neg (x : L) : H x ≤ neg (P (neg x)) := by
  rw [le_neg_iff]
  apply le_bot_iff.mp
  calc
    H x * P (neg x) ≤ P (x * neg x) := H_mul_P_le x (neg x)
    _ = P ⊥ := by rw [mul_neg_self]
    _ = ⊥ := P_bot

/-- Existential negation inequality: `F (¬x) ≤ ¬G x`. -/
theorem F_neg_le_neg_G (x : L) : F (neg x) ≤ neg (G x) := by
  rw [le_neg_iff, mul_comm]
  exact le_neg_iff.mp (G_le_neg_F_neg x)

/-- Existential negation inequality: `P (¬x) ≤ ¬H x`. -/
theorem P_neg_le_neg_H (x : L) : P (neg x) ≤ neg (H x) := by
  rw [le_neg_iff, mul_comm]
  exact le_neg_iff.mp (H_le_neg_P_neg x)

/-! ### Section 3.2: Regularized Tense Operators and Tense Boolean Algebras -/

/-- Regularized universal future operator `regG a := ¬¬G(a)` on `Regular L`. -/
def regG (a : Regular L) : Regular L := Regular.toRegular (G a.1)

/-- Regularized universal past operator `regH a := ¬¬H(a)` on `Regular L`. -/
def regH (a : Regular L) : Regular L := Regular.toRegular (H a.1)

/-- Regularized existential future operator `regF a := ¬¬F(a)` on `Regular L`. -/
def regF (a : Regular L) : Regular L := Regular.toRegular (F a.1)

/-- Regularized existential past operator `regP a := ¬¬P(a)` on `Regular L`. -/
def regP (a : Regular L) : Regular L := Regular.toRegular (P a.1)

/-- Definitional unfolding of `regG`. -/
theorem regG_def (a : Regular L) : (regG a).1 = neg (neg (G a.1)) := rfl

/-- Definitional unfolding of `regH`. -/
theorem regH_def (a : Regular L) : (regH a).1 = neg (neg (H a.1)) := rfl

/-- Definitional unfolding of `regF`. -/
theorem regF_def (a : Regular L) : (regF a).1 = neg (neg (F a.1)) := rfl

/-- Definitional unfolding of `regP`. -/
theorem regP_def (a : Regular L) : (regP a).1 = neg (neg (P a.1)) := rfl

@[simp, grind =] lemma regG_val (a : Regular L) : (regG a).1 = neg (neg (G a.1)) := rfl
@[simp, grind =] lemma regH_val (a : Regular L) : (regH a).1 = neg (neg (H a.1)) := rfl
@[simp, grind =] lemma regF_val (a : Regular L) : (regF a).1 = neg (neg (F a.1)) := rfl
@[simp, grind =] lemma regP_val (a : Regular L) : (regP a).1 = neg (neg (P a.1)) := rfl

end Properties

/-- Conditions `(A1)` and `(A2)`: `¬F(¬x) ≤ G x` and `¬P(¬x) ≤ H x`. -/
def HasA1A2 (L : Type*) [TenseICRDLAlgebra L] : Prop :=
  (∀ x : L, neg (F (neg x)) ≤ G x) ∧ (∀ x : L, neg (P (neg x)) ≤ H x)

section A1A2

variable {L : Type*} [TenseICRDLAlgebra L]

/-- Definitional unfolding of `HasA1A2`. -/
theorem hasA1A2_def :
    HasA1A2 L = ((∀ x : L, neg (F (neg x)) ≤ G x) ∧ (∀ x : L, neg (P (neg x)) ≤ H x)) := rfl

@[simp, grind =]
lemma hasA1A2_iff :
    HasA1A2 L ↔ (∀ x : L, neg (F (neg x)) ≤ G x) ∧ (∀ x : L, neg (P (neg x)) ≤ H x) := Iff.rfl

/-- Under `(A1)` and `(A2)`, the future operators satisfy `G x = ¬F(¬x)`. -/
theorem G_eq_neg_F_neg (hA : HasA1A2 L) (x : L) : G x = neg (F (neg x)) :=
  le_antisymm (G_le_neg_F_neg x) (hA.1 x)

/-- Under `(A1)` and `(A2)`, the past operators satisfy `H x = ¬P(¬x)`. -/
theorem H_eq_neg_P_neg (hA : HasA1A2 L) (x : L) : H x = neg (P (neg x)) :=
  le_antisymm (H_le_neg_P_neg x) (hA.2 x)

/-- Under `(A1)` and `(A2)`, `regF a = ¬regG(¬a)` on `Regular L`. -/
theorem regF_eq_neg_regG_neg (hA : HasA1A2 L) (a : Regular L) :
    regF a = Regular.negReg (regG (Regular.negReg a)) := by
  apply Regular.ext
  change neg (neg (F a.1)) = neg (neg (neg (G (neg a.1))))
  rw [neg_neg_neg, G_eq_neg_F_neg hA (neg a.1), a.2]

/-- Under `(A1)` and `(A2)`, `regP a = ¬regH(¬a)` on `Regular L`. -/
theorem regP_eq_neg_regH_neg (hA : HasA1A2 L) (a : Regular L) :
    regP a = Regular.negReg (regH (Regular.negReg a)) := by
  apply Regular.ext
  change neg (neg (P a.1)) = neg (neg (neg (H (neg a.1))))
  rw [neg_neg_neg, H_eq_neg_P_neg hA (neg a.1), a.2]

/-- Whenever a tense ICRDL-algebra `L` is pseudocomplemented, `(Regular L, regG, regH)` is a
classical `TenseBooleanAlgebra` (even without assuming `(A1)` and `(A2)`). -/
@[instance_reducible]
def regularTenseBooleanAlgebra (hpc : IsPseudocomplemented L) :
    TenseBooleanAlgebra (Regular L) where
  toBooleanAlgebra := Regular.toBooleanAlgebra hpc
  G := regG
  H := regH
  G_top := Regular.ext (by simp)
  H_top := Regular.ext (by simp)
  G_inf a b := Regular.ext (by
    change neg (neg (G (a.1 ⊓ b.1))) = neg (neg (G a.1)) ⊓ neg (neg (G b.1))
    rw [G_inf, neg_neg_inf_of_isPseudocomplemented hpc])
  H_inf a b := Regular.ext (by
    change neg (neg (H (a.1 ⊓ b.1))) = neg (neg (H a.1)) ⊓ neg (neg (H b.1))
    rw [H_inf, neg_neg_inf_of_isPseudocomplemented hpc])
  le_G_P a := by
    change a.1 ≤ neg (neg (G (neg (neg (neg (H (neg a.1)))))))
    rw [neg_neg_neg]
    have hP : P a.1 ≤ neg (H (neg a.1)) := by
      have h := P_neg_le_neg_H (neg a.1)
      rwa [a.2] at h
    exact (le_G_P a.1).trans ((G_mono hP).trans (le_neg_neg _))
  le_H_F a := by
    change a.1 ≤ neg (neg (H (neg (neg (neg (G (neg a.1)))))))
    rw [neg_neg_neg]
    have hF : F a.1 ≤ neg (G (neg a.1)) := by
      have h := F_neg_le_neg_G (neg a.1)
      rwa [a.2] at h
    exact (le_H_F a.1).trans ((H_mono hF).trans (le_neg_neg _))

/-- For a tense ICRDL-algebra `L`, `L` is pseudocomplemented if and only if
`(Regular L, regG, regH)` carries a `TenseBooleanAlgebra` structure extending the regular lattice
order. Conditions `(A1)` and `(A2)` are not required for this equivalence and cannot be deduced
from the `TenseBooleanAlgebra` structure on `Regular L` (see `ThreeChainCounterexample`). -/
theorem isPseudocomplemented_iff_regular_tenseBooleanAlgebra :
    IsPseudocomplemented L ↔
      ∃ T : TenseBooleanAlgebra (Regular L),
        T.toLattice = Regular.instLattice ∧ T.top = ⊤ ∧ T.bot = ⊥ ∧
        T.G = regG ∧ T.H = regH := by
  constructor
  · intro hpc
    exact ⟨regularTenseBooleanAlgebra hpc, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨T, hLat, hTop, hBot, _, _⟩
    exact isPseudocomplemented_iff_regular_boolean.mpr ⟨T.toBooleanAlgebra, hLat, hTop, hBot⟩

/-- If `L` is pseudocomplemented and satisfies `(A1)` and `(A2)`, then `(Regular L, regG, regH)`
is a `TenseBooleanAlgebra` whose Boolean dual operators `F` and `P` coincide with `regF` and
`regP`. -/
theorem regular_tenseBooleanAlgebra_of_isPseudocomplemented_A1A2
    (hpc : IsPseudocomplemented L) (hA : HasA1A2 L) :
    let _ := regularTenseBooleanAlgebra hpc
    (∀ a : Regular L, TenseBooleanAlgebra.F a = regF a) ∧
    (∀ a : Regular L, TenseBooleanAlgebra.P a = regP a) := by
  let _ := regularTenseBooleanAlgebra hpc
  exact ⟨fun a ↦ (regF_eq_neg_regG_neg hA a).symm, fun a ↦ (regP_eq_neg_regH_neg hA a).symm⟩

end A1A2

end TenseICRDLAlgebra

/-! ### Lemma 11: Equivalence of `(T6)` and `(T6')` Under Monotonicity -/

namespace ICRDLAlgebra

/-- On an ICRDL-algebra `L`, for any monotone unary operator `U`,
`∀ x y, U (x ⇨ y) ≤ U x ⇨ U y` is equivalent to `∀ x y, U x * U y ≤ U (x * y)`. -/
theorem himp_tense_iff_mul_tense {L : Type*} [ICRDLAlgebra L] {U : L → L} (hU : Monotone U) :
    (∀ x y : L, U (x ⇨ y) ≤ U x ⇨ U y) ↔ (∀ x y : L, U x * U y ≤ U (x * y)) := by
  constructor
  · intro h x y
    rw [CommResiduatedLattice.mul_le_iff_le_himp]
    calc
      U y ≤ U (x ⇨ (x * y)) := hU (CommResiduatedLattice.le_himp_mul x y)
      _ ≤ U x ⇨ U (x * y) := h x (x * y)
  · intro h x y
    rw [← CommResiduatedLattice.mul_le_iff_le_himp]
    exact (h x (x ⇨ y)).trans (hU (CommResiduatedLattice.mul_himp_le x y))

/-- Simultaneous `(G, H)` form of the implication-to-multiplication equivalence: under
monotonicity of `G` and `H`, `(T6)` is equivalent to `(T6')`. -/
theorem himp_tense_iff_mul_tense_pair {L : Type*} [ICRDLAlgebra L] {G H : L → L}
    (hG : Monotone G) (hH : Monotone H) :
    ((∀ x y : L, G (x ⇨ y) ≤ G x ⇨ G y) ∧ (∀ x y : L, H (x ⇨ y) ≤ H x ⇨ H y)) ↔
    ((∀ x y : L, G x * G y ≤ G (x * y)) ∧ (∀ x y : L, H x * H y ≤ H (x * y))) :=
  and_congr (himp_tense_iff_mul_tense hG) (himp_tense_iff_mul_tense hH)

end ICRDLAlgebra

end Papers.arxiv_2312_10876
