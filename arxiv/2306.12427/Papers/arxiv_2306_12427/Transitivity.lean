module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Denis Zelent,
"Transitivity of implicative aBE algebras", arXiv:2306.12427 (v1),
https://arxiv.org/abs/2306.12427v1 (DOI: 10.17951/a.2022.76.2.55-58;
Ann. Univ. Mariae Curie-Sklodowska Sect. A 76(2), 55-58, 2023).
Original paper copyright (c) 2023 Denis Zelent, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Logic.QuantumAlgebra.BCKAlgebra
public import PaperLib.Order.BooleanAlgebra.ImplicationAlgebra
public import Papers.arxiv_2306_12427.Defs

/-!
# Transitivity of Implicative aBE Algebras

This module formalizes Denis Zelent's proof that every implicative antisymmetric BE algebra
(`ImplicativeABEAlgebra`) satisfies the transitivity property (`BEAlgebra.IsImpTransitive`),
together with its algebraic consequences: induced partial order, join-commutativity
(`BEAlgebra.IsSupComm`), self-distributivity (`BEAlgebra.IsSelfDistributive`), the induced
commutative BCK algebra structure (`BCKAlgebra`), and the equivalence between implicative aBE
algebras and nonempty Abbott implication (Tarski) algebras (`ImplicationAlgebra`).

## Main declarations

- Preparatory identities (`ImplicativeABEAlgebra.eq_imp_or_imp_imp_ne_one`,
  `ImplicativeABEAlgebra.eq_imp_imp_self_or_imp_ne_one`,
  `ImplicativeABEAlgebra.imp_eq_imp_imp_self_left`,
  `ImplicativeABEAlgebra.imp_imp_imp_eq_imp_imp_imp`,
  `ImplicativeABEAlgebra.imp_imp_imp_imp_eq_one`,
  `ImplicativeABEAlgebra.imp_imp_cup_imp_eq_one`,
  `ImplicativeABEAlgebra.eq_imp_imp_cup_imp`,
  `ImplicativeABEAlgebra.imp_eq_imp_imp_imp`,
  `ImplicativeABEAlgebra.imp_cup_eq_imp_cup_imp`,
  `ImplicativeABEAlgebra.imp_eq_imp_cup`,
  `ImplicativeABEAlgebra.imp_cup_eq_imp`,
  `ImplicativeABEAlgebra.imp_imp_self_eq_or_imp_ne_one`): the eleven equational and disjunctive
  identities leading to the elimination of `y → x = 1` in favor of `(x → y) → y = x`.
- `ImplicativeABEAlgebra.isImpTransitive`, `ImplicativeABEAlgebra.imp_eq_one_trans`,
  `ImplicativeABEAlgebra.le_trans`, `ImplicativeABEAlgebra.toPartialOrder`: transitivity of
  implication and the resulting partial order on any implicative aBE algebra.
- `ImplicativeABEAlgebra.imp_imp_self_comm`, `ImplicativeABEAlgebra.cup_comm`,
  `ImplicativeABEAlgebra.isSupComm`, `ImplicativeABEAlgebra.isSelfDistributive`:
  quasi-commutativity, join-commutativity, and self-distributivity.
- `ImplicativeABEAlgebra.toBCKAlgebra`, `ImplicativeABEAlgebra.toImplicationAlgebra`,
  `ImplicationAlgebra.toImplicativeABEAlgebra`,
  `ImplicativeABEAlgebra.equivImplicationAlgebra`: induced commutative BCK algebra structure and
  equivalence with nonempty implication (Tarski) algebras.

## Source correspondence

Corresponds to Denis Zelent, *"Transitivity of implicative aBE algebras"*, `arXiv:2306.12427v1`
(`main.tex`, lines 49–63 and 99–213):

- Lemma 1 (`\label{eq136}` and `\label{eq1.538}`, `main.tex`, lines 101–108):
  `ImplicativeABEAlgebra.eq_imp_or_imp_imp_ne_one` and
  `ImplicativeABEAlgebra.eq_imp_imp_self_or_imp_ne_one`.
- Lemma 2 (`\label{eq199}`, `main.tex`, lines 119–123):
  `ImplicativeABEAlgebra.imp_eq_imp_imp_self_left`.
- Lemma 3 (`\label{eq1298}`, `main.tex`, lines 128–132):
  `ImplicativeABEAlgebra.imp_imp_imp_eq_imp_imp_imp`.
- Lemma 4 (`\label{eq368}`, `main.tex`, lines 140–144):
  `ImplicativeABEAlgebra.imp_imp_imp_imp_eq_one`.
- Lemma 5 (`\label{eq3.775}`, `main.tex`, lines 152–156):
  `ImplicativeABEAlgebra.imp_imp_cup_imp_eq_one`.
- Lemma 6 (`\label{eq3.999}`, `main.tex`, lines 161–165):
  `ImplicativeABEAlgebra.eq_imp_imp_cup_imp`.
- Lemma 7 (`\label{eq44}`, `main.tex`, lines 170–174):
  `ImplicativeABEAlgebra.imp_eq_imp_imp_imp`.
- Lemma 8 (`\label{eq3.112}`, `main.tex`, lines 179–183):
  `ImplicativeABEAlgebra.imp_cup_eq_imp_cup_imp`.
- Lemma 9 (`\label{eq3.889}`, `main.tex`, lines 188–192):
  `ImplicativeABEAlgebra.imp_eq_imp_cup` and `ImplicativeABEAlgebra.imp_cup_eq_imp`.
- Lemma 10 (`\label{th1}`, `main.tex`, lines 197–201):
  `ImplicativeABEAlgebra.imp_imp_self_eq_or_imp_ne_one`.
- Theorem 1 (`main.tex`, lines 206–213, transitivity of implicative aBE algebras):
  `ImplicativeABEAlgebra.isImpTransitive`, `ImplicativeABEAlgebra.imp_eq_one_trans`,
  `ImplicativeABEAlgebra.le_trans`, and `ImplicativeABEAlgebra.toPartialOrder`.
- Abstract and Introduction (`main.tex`, lines 50–52 and 62, Tarski and commutative BCK
  consequences): `ImplicativeABEAlgebra.imp_imp_self_comm`, `ImplicativeABEAlgebra.cup_comm`,
  `ImplicativeABEAlgebra.isSupComm`, `ImplicativeABEAlgebra.isSelfDistributive`,
  `ImplicativeABEAlgebra.toBCKAlgebra`, `ImplicativeABEAlgebra.toImplicationAlgebra`,
  `ImplicationAlgebra.toImplicativeABEAlgebra`, and
  `ImplicativeABEAlgebra.equivImplicationAlgebra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_12427

open _root_.BEAlgebra

namespace ImplicativeABEAlgebra

section PreparatoryLemmas

variable {X : Type*} [ImplicativeABEAlgebra X]

/-- Antisymmetry dichotomy applied to $x$ and $y \to x$: either $x = y \to x$ or
$(y \to x) \to x \neq 1$. -/
theorem eq_imp_or_imp_imp_ne_one (x y : X) : x = imp y x ∨ imp (imp y x) x ≠ 1 := by
  rcases ABEAlgebra.eq_or_imp_ne_one_or_imp_ne_one x (imp y x) with h | h | h
  · exact Or.inl h
  · exact absurd (imp_imp_self x y) h
  · exact Or.inr h

/-- Antisymmetry dichotomy applied to $x$ and $(x \to y) \to y$: either $x = (x \to y) \to y$ or
$((x \to y) \to y) \to x \neq 1$. -/
theorem eq_imp_imp_self_or_imp_ne_one (x y : X) :
    x = imp (imp x y) y ∨ imp (imp (imp x y) y) x ≠ 1 := by
  rcases ABEAlgebra.eq_or_imp_ne_one_or_imp_ne_one x (imp (imp x y) y) with h | h | h
  · exact Or.inl h
  · refine absurd ?_ h
    rw [imp_left_comm, _root_.BEAlgebra.imp_self]
  · exact Or.inr h

/-- Left insertion of $z \to x$ before $x \to y$: $x \to y = (z \to x) \to (x \to y)$. -/
theorem imp_eq_imp_imp_self_left (x y z : X) : imp x y = imp (imp z x) (imp x y) := by
  calc
    imp x y = imp (imp (imp x y) (imp z x)) (imp x y) :=
      (imp_contraction (imp x y) (imp z x)).symm
    _ = imp (imp z (imp (imp x y) x)) (imp x y) := by rw [imp_left_comm (imp x y) z x]
    _ = imp (imp z x) (imp x y) := by rw [imp_contraction]

/-- Left antecedent replacement identity:
$((y \to x) \to z) \to t = ((y \to x) \to z) \to ((x \to z) \to t)$. -/
theorem imp_imp_imp_eq_imp_imp_imp (x y z t : X) :
    imp (imp (imp y x) z) t = imp (imp (imp y x) z) (imp (imp x z) t) := by
  let a := imp (imp y x) z
  have hxa : imp x a = imp x z := by
    calc
      imp x a = imp (imp y x) (imp x z) := imp_left_comm x (imp y x) z
      _ = imp x z := (imp_eq_imp_imp_self_left x z y).symm
  calc
    imp a t = imp (imp x a) (imp a t) := imp_eq_imp_imp_self_left a t x
    _ = imp a (imp (imp x a) t) := imp_left_comm (imp x a) a t
    _ = imp a (imp (imp x z) t) := by rw [hxa]

/-- Nested contraction implication identity: $(((x \to y) \to z) \to y) \to (x \to y) = 1$. -/
theorem imp_imp_imp_imp_eq_one (x y z : X) :
    imp (imp (imp (imp x y) z) y) (imp x y) = 1 := by
  let a := imp (imp x y) z
  calc
    imp (imp a y) (imp x y) = imp (imp a y) (imp a (imp x y)) :=
      congrArg (imp (imp a y)) (imp_contraction (imp x y) z).symm
    _ = imp (imp a y) (imp x (imp a y)) := by rw [imp_left_comm a x y]
    _ = imp x (imp (imp a y) (imp a y)) := imp_left_comm (imp a y) x (imp a y)
    _ = imp x 1 := by rw [_root_.BEAlgebra.imp_self]
    _ = 1 := imp_one x

/-- Fivefold implication identity: $((((x \to y) \to y) \to x) \to y) \to y = 1$. -/
theorem imp_imp_cup_imp_eq_one (x y : X) :
    imp (imp (imp (imp (imp x y) y) x) y) y = 1 := by
  calc
    imp (imp (imp (imp (imp x y) y) x) y) y
      = imp (imp (imp (imp (imp x y) y) x) y) (imp (imp x y) y) :=
          imp_imp_imp_eq_imp_imp_imp x (imp (imp x y) y) y y
    _ = 1 := imp_imp_imp_imp_eq_one (imp x y) y x

/-- Fixed-point identity for fourfold iterated implication:
$y = (((x \to y) \to y) \to x) \to y$. -/
theorem eq_imp_imp_cup_imp (x y : X) : y = imp (imp (imp (imp x y) y) x) y := by
  rcases eq_imp_or_imp_imp_ne_one y (imp (imp (imp x y) y) x) with h | h
  · exact h
  · exact absurd (imp_imp_cup_imp_eq_one x y) h

/-- Right insertion identity: $x \to y = x \to (((x \to y) \to z) \to y)$. -/
theorem imp_eq_imp_imp_imp (x y z : X) : imp x y = imp x (imp (imp (imp x y) z) y) := by
  calc
    imp x y = imp (imp (imp x y) z) (imp x y) := (imp_contraction (imp x y) z).symm
    _ = imp x (imp (imp (imp x y) z) y) := imp_left_comm (imp (imp x y) z) x y

/-- Insertion of $y$ in the consequent after $(x \to y) \to y$:
$((x \to y) \to y) \to x = ((x \to y) \to y) \to (y \to x)$. -/
theorem imp_cup_eq_imp_cup_imp (x y : X) :
    imp (imp (imp x y) y) x = imp (imp (imp x y) y) (imp y x) := by
  calc
    imp (imp (imp x y) y) x
      = imp (imp (imp x y) y) (imp (imp (imp (imp (imp x y) y) x) y) x) :=
          imp_eq_imp_imp_imp (imp (imp x y) y) x y
    _ = imp (imp (imp x y) y) (imp y x) := by rw [← eq_imp_imp_cup_imp x y]

/-- Simplification of $((x \to y) \to y) \to x$: $y \to x = ((x \to y) \to y) \to x$. -/
theorem imp_eq_imp_cup (x y : X) : imp y x = imp (imp (imp x y) y) x := by
  calc
    imp y x = imp (imp (imp x y) y) (imp y x) := imp_eq_imp_imp_self_left y x (imp x y)
    _ = imp (imp (imp x y) y) x := (imp_cup_eq_imp_cup_imp x y).symm

/-- Normal-form reduction $((x \to y) \to y) \to x = y \to x$ in any implicative aBE algebra. -/
@[simp, grind =]
theorem imp_cup_eq_imp (x y : X) : imp (imp (imp x y) y) x = imp y x :=
  (imp_eq_imp_cup x y).symm

/-- Dichotomy relating the derived join to implication order: either $(x \to y) \to y = x$ or
$y \to x \neq 1$. -/
theorem imp_imp_self_eq_or_imp_ne_one (x y : X) :
    imp (imp x y) y = x ∨ imp y x ≠ 1 := by
  rcases eq_imp_imp_self_or_imp_ne_one x y with h | h
  · exact Or.inl h.symm
  · rw [imp_cup_eq_imp] at h
    exact Or.inr h

end PreparatoryLemmas

section TransitivityAndOrder

/-- Every implicative aBE algebra satisfies the implication-transitivity property. -/
theorem isImpTransitive (X : Type*) [ImplicativeABEAlgebra X] : BEAlgebra.IsImpTransitive X := by
  refine BEAlgebra.isImpTransitive_iff.2 fun a b c hab hbc ↦ ?_
  have hc : imp (imp c b) b = c := by
    rcases imp_imp_self_eq_or_imp_ne_one c b with h | h
    · exact h
    · exact absurd hbc h
  calc
    imp a c = imp a (imp (imp c b) b) := by rw [hc]
    _ = imp (imp c b) (imp a b) := imp_left_comm a (imp c b) b
    _ = imp (imp c b) 1 := by rw [hab]
    _ = 1 := imp_one (imp c b)

section OrderHelpers

variable {X : Type*} [ImplicativeABEAlgebra X]

/-- Transitivity of implication-one in an implicative aBE algebra: if $x \to y = 1$ and
$y \to z = 1$, then $x \to z = 1$. -/
theorem imp_eq_one_trans {x y z : X} (hxy : imp x y = 1) (hyz : imp y z = 1) :
    imp x z = 1 :=
  (BEAlgebra.isImpTransitive_iff.1 (isImpTransitive X)) x y z hxy hyz

/-- Transitivity of the induced order $\le$ in an implicative aBE algebra. -/
theorem le_trans {x y z : X} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  (BEAlgebra.isImpTransitive_iff_le_trans.1 (isImpTransitive X)) x y z hxy hyz

end OrderHelpers

/-- Canonical `PartialOrder` induced on an implicative aBE algebra, sharing `LE` definitionally
with the underlying BE algebra. -/
@[instance_reducible]
def toPartialOrder (X : Type*) [ImplicativeABEAlgebra X] : PartialOrder X :=
  ABEAlgebra.toPartialOrderOfIsImpTransitive (isImpTransitive X)

end TransitivityAndOrder

section AlgebraicConsequences

section CommutativityAndDistributivity

variable {X : Type*} [ImplicativeABEAlgebra X]

/-- Quasi-commutativity in any implicative aBE algebra: $(x \to y) \to y = (y \to x) \to x$. -/
theorem imp_imp_self_comm (x y : X) : imp (imp x y) y = imp (imp y x) x := by
  have hle (a b : X) : imp (imp (imp a b) b) (imp (imp b a) a) = 1 := by
    rw [imp_left_comm (imp (imp a b) b) (imp b a) a, ← imp_eq_imp_cup a b,
      _root_.BEAlgebra.imp_self]
  exact ABEAlgebra.imp_antisymm (hle x y) (hle y x)

/-- Commutativity of the derived BE join $\sqcup_{\mathrm{BE}}$ in any implicative aBE
algebra. -/
theorem cup_comm (x y : X) : _root_.BEAlgebra.cup x y = _root_.BEAlgebra.cup y x := by
  rw [cup_def, cup_def, imp_imp_self_comm]

end CommutativityAndDistributivity

/-- Every implicative aBE algebra is join-commutative (`_root_.BEAlgebra.IsSupComm`). -/
theorem isSupComm (X : Type*) [ImplicativeABEAlgebra X] : _root_.BEAlgebra.IsSupComm X :=
  _root_.BEAlgebra.isSupComm_iff.2 cup_comm

/-- Every implicative aBE algebra is self-distributive (`_root_.BEAlgebra.IsSelfDistributive`):
$x \to (y \to z) = (x \to y) \to (x \to z)$ for all $x, y, z$. -/
theorem isSelfDistributive (X : Type*) [ImplicativeABEAlgebra X] :
    _root_.BEAlgebra.IsSelfDistributive X := by
  refine _root_.BEAlgebra.isSelfDistributive_iff.2 fun x y z ↦ ?_
  have himp_left (u v : X) : imp u (imp u v) = imp u v :=
    (congrArg (imp · (imp u v)) (imp_contraction u v).symm).trans (imp_contraction (imp u v) u)
  let B := _root_.BEAlgebra.toBCKAlgebraOfIsSupComm (isSupComm X)
  have htrans (a b c : X) : imp (imp a b) (imp (imp b c) (imp a c)) = 1 := by
    simpa only [_root_.BEAlgebra.toBCKAlgebraOfIsSupComm_bckImp] using
      @BCKAlgebra.bckImp_trans X B a b c
  have h1 : imp (imp x (imp y z)) (imp (imp x y) (imp x z)) = 1 := by
    have ht := htrans x y (imp x z)
    rw [himp_left x z, imp_left_comm y x z, imp_left_comm (imp x y)] at ht
    exact ht
  have h2 : imp (imp (imp x y) (imp x z)) (imp x (imp y z)) = 1 := by
    have hy : imp (imp (imp x y) z) (imp y z) = 1 := by
      simpa only [imp_imp_self, one_imp] using htrans y (imp x y) z
    have ht := htrans x (imp (imp x y) z) (imp y z)
    rw [imp_left_comm (imp x (imp (imp x y) z)), hy, one_imp,
      imp_left_comm x (imp x y) z] at ht
    exact ht
  exact ABEAlgebra.imp_antisymm h1 h2

/-- Canonical commutative `BCKAlgebra` structure on an implicative aBE algebra. -/
@[instance_reducible]
def toBCKAlgebra (X : Type*) [ImplicativeABEAlgebra X] : BCKAlgebra X :=
  _root_.BEAlgebra.toBCKAlgebraOfIsSupComm (isSupComm X)

/-- Evaluation of `1` in `ImplicativeABEAlgebra.toBCKAlgebra`. -/
@[simp]
theorem toBCKAlgebra_one (X : Type*) [ImplicativeABEAlgebra X] :
    @One.one X (toBCKAlgebra X).toOne = 1 :=
  rfl

/-- Evaluation of implication in `ImplicativeABEAlgebra.toBCKAlgebra`. -/
@[simp]
theorem toBCKAlgebra_bckImp {X : Type*} [ImplicativeABEAlgebra X] (x y : X) :
    @BCKAlgebra.bckImp X (toBCKAlgebra X) x y = imp x y :=
  rfl

/-- Round-trip identity: converting `ImplicativeABEAlgebra.toBCKAlgebra` back to `_root_.BEAlgebra`
recovers the underlying BE algebra structure. -/
@[simp]
theorem toBCKAlgebra_toBEAlgebra (X : Type*) [A : ImplicativeABEAlgebra X] :
    @BCKAlgebra.toBEAlgebra X (toBCKAlgebra X) = A.toBEAlgebra :=
  _root_.BEAlgebra.toBCKAlgebraOfIsSupComm_toBEAlgebra (isSupComm X)

/-- Canonical Abbott `ImplicationAlgebra` (Tarski algebra) structure on any implicative aBE
algebra, sharing implication definitionally. -/
@[instance_reducible]
def toImplicationAlgebra (X : Type*) [ImplicativeABEAlgebra X] : ImplicationAlgebra X where
  imp := _root_.BEAlgebra.imp
  imp_contraction := imp_contraction
  imp_quasi_comm := imp_imp_self_comm
  imp_exchange := _root_.BEAlgebra.imp_left_comm

/-- Evaluation of implication in `ImplicativeABEAlgebra.toImplicationAlgebra`. -/
@[simp]
theorem toImplicationAlgebra_imp {X : Type*} [ImplicativeABEAlgebra X] (x y : X) :
    @ImplicationAlgebra.imp X (toImplicationAlgebra X) x y = imp x y :=
  rfl

/-- On `ImplicativeABEAlgebra.toImplicationAlgebra`, the unique greatest constant
`ImplicationAlgebra.topElem` coincides with `1`. -/
@[simp]
theorem toImplicationAlgebra_topElem (X : Type*) [ImplicativeABEAlgebra X] (hne : Nonempty X) :
    @ImplicationAlgebra.topElem X (toImplicationAlgebra X) hne = (1 : X) := by
  have h := @ImplicationAlgebra.imp_self X (toImplicationAlgebra X) hne (1 : X)
  rw [toImplicationAlgebra_imp, _root_.BEAlgebra.imp_self] at h
  exact h.symm

/-- On `ImplicativeABEAlgebra.toImplicationAlgebra`, the induced order `ImplicationAlgebra.impLe`
coincides with the BE order `≤`. -/
@[grind =]
theorem toImplicationAlgebra_impLe_iff {X : Type*} [ImplicativeABEAlgebra X] (x y : X) :
    @ImplicationAlgebra.impLe X (toImplicationAlgebra X) x y ↔ x ≤ y := by
  rw [@ImplicationAlgebra.impLe_iff X (toImplicationAlgebra X), toImplicationAlgebra_imp,
    toImplicationAlgebra_imp, _root_.BEAlgebra.imp_self, _root_.BEAlgebra.le_iff_imp_eq_one]

end AlgebraicConsequences

end ImplicativeABEAlgebra

namespace ImplicationAlgebra

open _root_.ImplicationAlgebra

/-- Every nonempty Abbott `_root_.ImplicationAlgebra` (Tarski algebra) induces an
`ImplicativeABEAlgebra` structure with `1 := topElem X` and `→ := imp`. -/
@[instance_reducible]
noncomputable def toImplicativeABEAlgebra (X : Type*) [_root_.ImplicationAlgebra X] [Nonempty X] :
    ImplicativeABEAlgebra X :=
  ImplicativeABEAlgebra.ofImp (topElem X) _root_.ImplicationAlgebra.imp topElem_imp imp_topElem
    _root_.ImplicationAlgebra.imp_self imp_exchange
    (fun x y hxy hyx ↦
      impLe_antisymm ((impLe_iff_eq_topElem x y).2 hxy) ((impLe_iff_eq_topElem y x).2 hyx))
    imp_contraction

/-- Evaluation of `1` in `ImplicationAlgebra.toImplicativeABEAlgebra`. -/
@[simp]
theorem toImplicativeABEAlgebra_one (X : Type*) [_root_.ImplicationAlgebra X] [Nonempty X] :
    @One.one X (toImplicativeABEAlgebra X).toOne = topElem X :=
  rfl

/-- Evaluation of implication in `ImplicationAlgebra.toImplicativeABEAlgebra`. -/
@[simp]
theorem toImplicativeABEAlgebra_imp {X : Type*} [_root_.ImplicationAlgebra X] [Nonempty X]
    (x y : X) :
    @_root_.BEAlgebra.imp X (toImplicativeABEAlgebra X).toBEAlgebra x y =
      _root_.ImplicationAlgebra.imp x y :=
  rfl

/-- Characterization of `≤` in `ImplicationAlgebra.toImplicativeABEAlgebra`. -/
theorem toImplicativeABEAlgebra_le_iff {X : Type*} [_root_.ImplicationAlgebra X] [Nonempty X]
    (x y : X) :
    @LE.le X (toImplicativeABEAlgebra X).toLE x y ↔ impLe x y := by
  have h1 :
      @OfNat.ofNat X 1 (@One.toOfNat1 X (toImplicativeABEAlgebra X).toBEAlgebra.toOne) =
        topElem X :=
    toImplicativeABEAlgebra_one X
  rw [@_root_.BEAlgebra.le_iff_imp_eq_one X (toImplicativeABEAlgebra X).toBEAlgebra,
    toImplicativeABEAlgebra_imp, h1, impLe_iff_eq_topElem]

/-- Round-trip identity: converting `ImplicationAlgebra.toImplicativeABEAlgebra` back to
`_root_.ImplicationAlgebra` recovers the original implication algebra structure. -/
@[simp]
theorem toImplicativeABEAlgebra_toImplicationAlgebra {X : Type*} (I : _root_.ImplicationAlgebra X)
    [Nonempty X] :
    @ImplicativeABEAlgebra.toImplicationAlgebra X (toImplicativeABEAlgebra X) = I :=
  _root_.ImplicationAlgebra.ext fun _ _ ↦ rfl

end ImplicationAlgebra

namespace ImplicativeABEAlgebra

/-- Round-trip identity: converting `ImplicativeABEAlgebra.toImplicationAlgebra` back to
`ImplicativeABEAlgebra` recovers the original implicative aBE algebra structure. -/
@[simp]
theorem toImplicationAlgebra_toImplicativeABEAlgebra {X : Type*}
    (A : ImplicativeABEAlgebra X) [hne : Nonempty X] :
    @ImplicationAlgebra.toImplicativeABEAlgebra X (@toImplicationAlgebra X A) hne = A := by
  refine ImplicativeABEAlgebra.ext ?_ (fun _ _ ↦ rfl)
  exact (@ImplicationAlgebra.toImplicativeABEAlgebra_one X (@toImplicationAlgebra X A) hne).trans
    (@toImplicationAlgebra_topElem X A hne)

/-- Bundled equivalence between `ImplicativeABEAlgebra X` structures and
`_root_.ImplicationAlgebra X` structures on any nonempty carrier `X`. -/
noncomputable def equivImplicationAlgebra (X : Type*) [Nonempty X] :
    ImplicativeABEAlgebra X ≃ _root_.ImplicationAlgebra X where
  toFun A := @toImplicationAlgebra X A
  invFun I := @ImplicationAlgebra.toImplicativeABEAlgebra X I ‹Nonempty X›
  left_inv A := toImplicationAlgebra_toImplicativeABEAlgebra A
  right_inv I := ImplicationAlgebra.toImplicativeABEAlgebra_toImplicationAlgebra I

/-- Evaluation of `ImplicativeABEAlgebra.equivImplicationAlgebra` on an
`ImplicativeABEAlgebra` instance. -/
@[simp]
theorem equivImplicationAlgebra_apply {X : Type*} [Nonempty X]
    (A : ImplicativeABEAlgebra X) :
    equivImplicationAlgebra X A = @toImplicationAlgebra X A :=
  rfl

/-- Evaluation of `(ImplicativeABEAlgebra.equivImplicationAlgebra X).symm` on an
`_root_.ImplicationAlgebra` instance. -/
@[simp]
theorem equivImplicationAlgebra_symm_apply {X : Type*} [Nonempty X]
    (I : _root_.ImplicationAlgebra X) :
    (equivImplicationAlgebra X).symm I = @ImplicationAlgebra.toImplicativeABEAlgebra X I _ :=
  rfl

end ImplicativeABEAlgebra

end Papers.arxiv_2306_12427

end
