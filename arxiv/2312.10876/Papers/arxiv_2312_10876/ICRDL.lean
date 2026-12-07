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

public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import PaperLib.Order.Lattice.ResiduatedNucleus
public import Mathlib.Order.BooleanAlgebra.Defs

/-!
# Integral Commutative Residuated Distributive Lattices and Regular Elements

This module formalizes Section 2 (Preliminaries) of Calomino, Pelaitay, and Zuluaga Botero,
*An alternative definition of tense operators on residuated lattices* (`arXiv:2312.10876v1`):

- `ICRDLAlgebra`: integral commutative residuated distributive lattices, built directly on
  `CommResiduatedLattice` (`PaperLib.Logic.NonClassical.ResiduatedLattice`), `DistribLattice`,
  and `BoundedOrder`, with integrality `1 = ⊤`.
- Basic arithmetic and residuation laws, negation `neg x := x ⇨ ⊥`, double-negation nucleus
  properties, and the regular elements subtype `ICRDLAlgebra.Regular L`.
- The Cignoli–Torrens homomorphism characterization of `x ↦ ¬¬x` onto `Regular L` and the
  pseudocomplementedness characterization `IsPseudocomplemented L ↔` `Regular L` is a Boolean
  algebra.

## Main declarations

- `ICRDLAlgebra`: integral commutative residuated distributive lattice typeclass.
- `ICRDLAlgebra.neg`, `ICRDLAlgebra.IsPseudocomplemented`, `ICRDLAlgebra.Regular`.
- `ICRDLAlgebra.one_himp`, `ICRDLAlgebra.mul_le_left`, `ICRDLAlgebra.mul_le_right`,
  `ICRDLAlgebra.le_himp`, `ICRDLAlgebra.himp_eq_top_iff`, `ICRDLAlgebra.himp_le_mul_himp`,
  `ICRDLAlgebra.mul_le_mul_right`, `ICRDLAlgebra.himp_le_himp_left`,
  `ICRDLAlgebra.himp_le_himp_right`, `ICRDLAlgebra.himp_himp`, `ICRDLAlgebra.sup_himp`.
- `ICRDLAlgebra.neg_antitone`, `ICRDLAlgebra.le_neg_neg`, `ICRDLAlgebra.neg_neg_neg`,
  `ICRDLAlgebra.neg_top`, `ICRDLAlgebra.neg_bot`, `ICRDLAlgebra.mul_neg_self`,
  `ICRDLAlgebra.himp_le_neg_himp`, `ICRDLAlgebra.neg_sup`, `ICRDLAlgebra.neg_sup_neg_neg`,
  `ICRDLAlgebra.neg_neg_inf_le`, `ICRDLAlgebra.neg_neg_inf_of_isPseudocomplemented`.
- `ICRDLAlgebra.Regular.instCommResiduatedLattice`, `ICRDLAlgebra.Regular.instBoundedOrder`,
  `ICRDLAlgebra.neg_neg_hom_iff_neg_neg_himp_eq_top`,
  `ICRDLAlgebra.isPseudocomplemented_iff_regular_boolean`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.10876v1`), Section 2:

- Definition 1 (lines 82–90): `ICRDLAlgebra`.
- Proposition 2 (lines 92–105): `ICRDLAlgebra.one_himp`, `ICRDLAlgebra.mul_le_left`,
  `ICRDLAlgebra.mul_le_right`, `ICRDLAlgebra.le_himp`, `ICRDLAlgebra.himp_eq_top_iff`,
  `ICRDLAlgebra.himp_le_mul_himp`, `ICRDLAlgebra.mul_le_mul_right`,
  `ICRDLAlgebra.himp_le_himp_left`, `ICRDLAlgebra.himp_le_himp_right`, `ICRDLAlgebra.himp_himp`,
  `ICRDLAlgebra.sup_himp`.
- Proposition 3 (lines 109–121): `ICRDLAlgebra.neg_antitone`,
  `ICRDLAlgebra.le_neg_neg`, `ICRDLAlgebra.neg_neg_neg`, `ICRDLAlgebra.neg_top`,
  `ICRDLAlgebra.neg_bot`, `ICRDLAlgebra.mul_neg_self`, `ICRDLAlgebra.himp_le_neg_himp`,
  `ICRDLAlgebra.neg_sup`, `ICRDLAlgebra.neg_sup_neg_neg`, `ICRDLAlgebra.neg_neg_inf_le`,
  `ICRDLAlgebra.neg_neg_inf_of_isPseudocomplemented`.
- Lemma 4 (lines 125–134): `ICRDLAlgebra.neg_neg_hom_iff_neg_neg_himp_eq_top`.
- Theorem 5 (lines 141–143):
  `ICRDLAlgebra.isPseudocomplemented_iff_regular_boolean`.
-/

public section

namespace Papers.arxiv_2312_10876

open ResiduatedLattice

/-- An integral commutative residuated distributive lattice (ICRDL-algebra) is a bounded
distributive lattice equipped with a commutative monoid structure whose identity `1` equals the top
element `⊤`, together with residuation `x * y ≤ z ↔ y ≤ x ⇨ z`. -/
class ICRDLAlgebra (L : Type*) extends
    CommResiduatedLattice L, DistribLattice L, BoundedOrder L where
  /-- Integrality: the monoid identity coincides with the top element. -/
  one_eq_top : (1 : L) = ⊤

namespace ICRDLAlgebra

section Basic

variable {L : Type*} [ICRDLAlgebra L]

attribute [simp, grind =] one_eq_top

/-- In an ICRDL-algebra, every element lies below `1`. -/
lemma le_one (x : L) : x ≤ 1 := by
  rw [one_eq_top]
  exact le_top

/-- The `CommResiduatedLattice` residuation law in left-argument form `x * y ≤ z ↔ x ≤ y ⇨ z`. -/
lemma mul_le_iff_le_himp_left {x y z : L} : x * y ≤ z ↔ x ≤ y ⇨ z := by
  rw [mul_comm, CommResiduatedLattice.mul_le_iff_le_himp]

/-- Every ICRDL-algebra satisfies `ResiduatedLattice.IsIntegral`. -/
lemma isIntegral : ResiduatedLattice.IsIntegral L := le_one

/-- Every ICRDL-algebra satisfies `ResiduatedLattice.IsComm`. -/
lemma isComm : ResiduatedLattice.IsComm L := mul_comm

/-- `1 ⇨ x = x` in any ICRDL-algebra. -/
@[grind =]
theorem one_himp (x : L) : (1 : L) ⇨ x = x :=
  CommResiduatedLattice.one_himp x

/-- Top implication identity `⊤ ⇨ x = x`. -/
@[simp, grind =]
theorem top_himp (x : L) : (⊤ : L) ⇨ x = x := by
  rw [← one_eq_top, one_himp]

/-- Product bound on the left: `x * y ≤ x`. -/
theorem mul_le_left (x y : L) : x * y ≤ x :=
  (ResiduatedLattice.mul_mono (le_rfl : x ≤ x) (le_one y)).trans_eq (mul_one x)

/-- Product bound on the right: `x * y ≤ y`. -/
theorem mul_le_right (x y : L) : x * y ≤ y :=
  (ResiduatedLattice.mul_mono (le_one x) (le_rfl : y ≤ y)).trans_eq (one_mul y)

/-- Monoidal product lies below binary meet: `x * y ≤ x ⊓ y`. -/
theorem mul_le_inf (x y : L) : x * y ≤ x ⊓ y :=
  le_inf (mul_le_left x y) (mul_le_right x y)

/-- Multiplication by bottom annihilates on the left: `⊥ * x = ⊥`. -/
@[simp, grind =]
theorem bot_mul (x : L) : (⊥ : L) * x = ⊥ :=
  le_bot_iff.mp (mul_le_left ⊥ x)

/-- Multiplication by bottom annihilates on the right: `x * ⊥ = ⊥`. -/
@[simp, grind =]
theorem mul_bot (x : L) : x * (⊥ : L) = ⊥ :=
  le_bot_iff.mp (mul_le_right x ⊥)

/-- Implication dominates its consequent: `y ≤ x ⇨ y`. -/
theorem le_himp (x y : L) : y ≤ x ⇨ y :=
  CommResiduatedLattice.mul_le_iff_le_himp.mp (mul_le_right x y)

/-- Characterization of unit implication: `x ⇨ y = 1 ↔ x ≤ y`. -/
@[grind =]
theorem himp_eq_one_iff {x y : L} : x ⇨ y = 1 ↔ x ≤ y := by
  rw [le_antisymm_iff, and_iff_right (le_one _), CommResiduatedLattice.one_le_himp_iff]

/-- Characterization of top implication: `x ⇨ y = ⊤ ↔ x ≤ y`. -/
@[simp, grind =]
theorem himp_eq_top_iff {x y : L} : x ⇨ y = ⊤ ↔ x ≤ y := by
  rw [← one_eq_top, himp_eq_one_iff]

/-- Self-implication equals `⊤`: `x ⇨ x = ⊤`. -/
@[simp, grind =]
theorem himp_self (x : L) : x ⇨ x = ⊤ :=
  himp_eq_top_iff.mpr le_rfl

/-- Bottom implies anything: `⊥ ⇨ x = ⊤`. -/
@[simp, grind =]
theorem bot_himp (x : L) : (⊥ : L) ⇨ x = ⊤ :=
  himp_eq_top_iff.mpr bot_le

/-- Anything implies top: `x ⇨ ⊤ = ⊤`. -/
@[simp, grind =]
theorem himp_top (x : L) : x ⇨ (⊤ : L) = ⊤ :=
  himp_eq_top_iff.mpr le_top

/-- Compatibility of implication with right multiplication: `x ⇨ y ≤ (x * z) ⇨ (y * z)`. -/
theorem himp_le_mul_himp (x y z : L) : x ⇨ y ≤ (x * z) ⇨ (y * z) := by
  rw [← CommResiduatedLattice.mul_le_iff_le_himp]
  calc
    (x * z) * (x ⇨ y) = (x * (x ⇨ y)) * z := by ac_rfl
    _ ≤ y * z := ResiduatedLattice.mul_mono (CommResiduatedLattice.mul_himp_le x y) le_rfl

/-- Monotonicity of multiplication on the right: `x ≤ y → x * z ≤ y * z`. -/
theorem mul_le_mul_right {x y : L} (h : x ≤ y) (z : L) : x * z ≤ y * z :=
  ResiduatedLattice.mul_mono h le_rfl

/-- Monotonicity of multiplication on the left. -/
theorem mul_le_mul_left (z : L) {x y : L} (h : x ≤ y) : z * x ≤ z * y :=
  ResiduatedLattice.mul_mono le_rfl h

/-- Covariance of implication in the consequent: `x ≤ y → z ⇨ x ≤ z ⇨ y`. -/
theorem himp_le_himp_left (z : L) {x y : L} (h : x ≤ y) : z ⇨ x ≤ z ⇨ y :=
  CommResiduatedLattice.mul_le_iff_le_himp.mp ((CommResiduatedLattice.mul_himp_le z x).trans h)

/-- Contravariance of implication in the antecedent: `x ≤ y → y ⇨ z ≤ x ⇨ z`. -/
theorem himp_le_himp_right {x y : L} (h : x ≤ y) (z : L) : y ⇨ z ≤ x ⇨ z :=
  CommResiduatedLattice.mul_le_iff_le_himp.mp
    ((ResiduatedLattice.mul_mono h le_rfl).trans (CommResiduatedLattice.mul_himp_le y z))

/-- Currying identity for implication: `x ⇨ (y ⇨ z) = (x * y) ⇨ z`. -/
theorem himp_himp (x y z : L) : x ⇨ (y ⇨ z) = (x * y) ⇨ z := by
  apply le_antisymm
  · rw [← CommResiduatedLattice.mul_le_iff_le_himp]
    calc
      (x * y) * (x ⇨ (y ⇨ z)) = y * (x * (x ⇨ (y ⇨ z))) := by ac_rfl
      _ ≤ y * (y ⇨ z) := mul_le_mul_left y (CommResiduatedLattice.mul_himp_le x (y ⇨ z))
      _ ≤ z := CommResiduatedLattice.mul_himp_le y z
  · rw [← CommResiduatedLattice.mul_le_iff_le_himp, ← CommResiduatedLattice.mul_le_iff_le_himp]
    calc
      y * (x * ((x * y) ⇨ z)) = (x * y) * ((x * y) ⇨ z) := by ac_rfl
      _ ≤ z := CommResiduatedLattice.mul_himp_le (x * y) z

/-- Exchange law for implication: `x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)`. -/
theorem himp_comm_left (x y z : L) : x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z) := by
  rw [himp_himp, mul_comm, ← himp_himp]

/-- Join-to-meet law in the antecedent: `(x ⊔ y) ⇨ z = (x ⇨ z) ⊓ (y ⇨ z)`. -/
theorem sup_himp (x y z : L) : (x ⊔ y) ⇨ z = (x ⇨ z) ⊓ (y ⇨ z) := by
  apply le_antisymm
  · exact le_inf (himp_le_himp_right le_sup_left z) (himp_le_himp_right le_sup_right z)
  · rw [← CommResiduatedLattice.mul_le_iff_le_himp, ResiduatedLattice.sup_mul]
    exact sup_le
      ((mul_le_mul_left x inf_le_left).trans (CommResiduatedLattice.mul_himp_le x z))
      ((mul_le_mul_left y inf_le_right).trans (CommResiduatedLattice.mul_himp_le y z))

/-- Implication distributes over binary meets in the second argument:
`x ⇨ (y ⊓ z) = (x ⇨ y) ⊓ (x ⇨ z)`. -/
theorem himp_inf (x y z : L) : x ⇨ (y ⊓ z) = (x ⇨ y) ⊓ (x ⇨ z) := by
  apply le_antisymm
  · exact le_inf (himp_le_himp_left x inf_le_left) (himp_le_himp_left x inf_le_right)
  · rw [← CommResiduatedLattice.mul_le_iff_le_himp]
    exact le_inf
      ((mul_le_mul_left x inf_le_left).trans (CommResiduatedLattice.mul_himp_le x y))
      ((mul_le_mul_left x inf_le_right).trans (CommResiduatedLattice.mul_himp_le x z))

/-- Transitivity of implication: `(x ⇨ y) * (y ⇨ z) ≤ x ⇨ z`. -/
theorem himp_mul_himp_le (x y z : L) : (x ⇨ y) * (y ⇨ z) ≤ x ⇨ z := by
  rw [← CommResiduatedLattice.mul_le_iff_le_himp]
  calc
    x * ((x ⇨ y) * (y ⇨ z)) = (x * (x ⇨ y)) * (y ⇨ z) := (mul_assoc _ _ _).symm
    _ ≤ y * (y ⇨ z) := mul_le_mul_right (CommResiduatedLattice.mul_himp_le x y) _
    _ ≤ z := CommResiduatedLattice.mul_himp_le y z

/-- Modus ponens evaluation inequality `x ≤ (x ⇨ y) ⇨ y`. -/
theorem le_himp_himp (x y : L) : x ≤ (x ⇨ y) ⇨ y :=
  CommResiduatedLattice.mul_le_iff_le_himp.mp (CommResiduatedLattice.himp_mul_le x y)

/-! ### Negation and Regular Elements -/

/-- The negation operation `neg x := x ⇨ ⊥` on an ICRDL-algebra. -/
@[expose]
def neg (x : L) : L := x ⇨ ⊥

/-- Definitional unfolding of `ICRDLAlgebra.neg`. -/
theorem neg_def (x : L) : neg x = x ⇨ ⊥ := rfl

/-- Characterization `x ≤ neg y ↔ x * y = ⊥`. -/
lemma le_neg_iff {x y : L} : x ≤ neg y ↔ x * y = ⊥ := by
  rw [neg_def, ← mul_le_iff_le_himp_left, le_bot_iff]

/-- Negation `neg` is antitone. -/
theorem neg_antitone : Antitone (neg : L → L) :=
  fun _ _ h ↦ himp_le_himp_right h ⊥

/-- Congruence form of antitonicity of `neg`. -/
lemma neg_le_neg {x y : L} (h : x ≤ y) : neg y ≤ neg x :=
  neg_antitone h

/-- Double negation dominates every element: `x ≤ neg (neg x)`. -/
theorem le_neg_neg (x : L) : x ≤ neg (neg x) :=
  le_himp_himp x ⊥

/-- Triple negation simplifies to single negation: `neg (neg (neg x)) = neg x`. -/
@[simp, grind =]
theorem neg_neg_neg (x : L) : neg (neg (neg x)) = neg x :=
  le_antisymm (neg_antitone (le_neg_neg x)) (le_neg_neg (neg x))

/-- Double negation is idempotent: `neg (neg (neg (neg x))) = neg (neg x)`. -/
@[grind =]
theorem neg_neg_idem (x : L) : neg (neg (neg (neg x))) = neg (neg x) := by
  rw [neg_neg_neg]

/-- Double negation is monotone. -/
theorem neg_neg_mono : Monotone (fun x : L ↦ neg (neg x)) :=
  fun _ _ h ↦ neg_antitone (neg_antitone h)

/-- Negation sends `⊤` to `⊥`: `neg ⊤ = ⊥`. -/
@[simp, grind =]
theorem neg_top : neg (⊤ : L) = ⊥ := by
  rw [neg_def, top_himp]

/-- Negation sends the monoid unit `1` to `⊥`: `neg 1 = ⊥`. -/
@[grind =]
theorem neg_one : neg (1 : L) = ⊥ := by
  rw [one_eq_top, neg_top]

/-- Negation sends `⊥` to `⊤`: `neg ⊥ = ⊤`. -/
@[simp, grind =]
theorem neg_bot : neg (⊥ : L) = ⊤ := by
  rw [neg_def, bot_himp]

/-- Contradiction law `x * neg x = ⊥`. -/
@[simp, grind =]
theorem mul_neg_self (x : L) : x * neg x = ⊥ :=
  le_bot_iff.mp (CommResiduatedLattice.mul_himp_le x ⊥)

/-- Symmetric contradiction law `neg x * x = ⊥`. -/
@[simp, grind =]
theorem neg_mul_self (x : L) : neg x * x = ⊥ := by
  rw [mul_comm, mul_neg_self]

/-- Contraposition inequality `x ⇨ y ≤ neg y ⇨ neg x`. -/
theorem himp_le_neg_himp (x y : L) : x ⇨ y ≤ neg y ⇨ neg x := by
  rw [neg_def, neg_def, himp_himp, ← CommResiduatedLattice.mul_le_iff_le_himp]
  calc
    ((y ⇨ ⊥) * x) * (x ⇨ y) = (y ⇨ ⊥) * (x * (x ⇨ y)) := mul_assoc _ _ _
    _ ≤ (y ⇨ ⊥) * y := mul_le_mul_left _ (CommResiduatedLattice.mul_himp_le x y)
    _ ≤ ⊥ := CommResiduatedLattice.himp_mul_le y ⊥

/-- De Morgan law `neg (x ⊔ y) = neg x ⊓ neg y`. -/
@[simp, grind =]
theorem neg_sup (x y : L) : neg (x ⊔ y) = neg x ⊓ neg y :=
  sup_himp x y ⊥

/-- Regularized De Morgan join law `neg (neg (neg x) ⊔ neg (neg y)) = neg x ⊓ neg y`. -/
theorem neg_sup_neg_neg (x y : L) : neg (neg (neg x) ⊔ neg (neg y)) = neg x ⊓ neg y := by
  rw [neg_sup, neg_neg_neg, neg_neg_neg]

/-- Double negation is a nucleus: `neg (neg x) * neg (neg y) ≤ neg (neg (x * y))`. -/
theorem neg_neg_mul_le (x y : L) : neg (neg x) * neg (neg y) ≤ neg (neg (x * y)) := by
  rw [le_neg_iff]
  have h1 : x * (y * neg (x * y)) = ⊥ := by
    rw [← mul_assoc, mul_neg_self]
  have h2 : y * neg (x * y) ≤ neg x := le_neg_iff.mpr (by rwa [mul_comm])
  have h3 : neg (neg x) * (y * neg (x * y)) = ⊥ :=
    le_bot_iff.mp ((mul_le_mul_left (neg (neg x)) h2).trans (neg_mul_self (neg x)).le)
  have h4 : neg (neg x) * neg (x * y) ≤ neg y :=
    le_neg_iff.mpr (by
      calc
        neg (neg x) * neg (x * y) * y = neg (neg x) * (y * neg (x * y)) := by ac_rfl
        _ = ⊥ := h3)
  exact le_bot_iff.mp (by
    calc
      neg (neg x) * neg (neg y) * neg (x * y) =
          neg (neg y) * (neg (neg x) * neg (x * y)) := by ac_rfl
      _ ≤ neg (neg y) * neg y := mul_le_mul_left _ h4
      _ = ⊥ := neg_mul_self (neg y))

/-- Double negation is a nucleus on `L` in the sense of `ResiduatedLattice.IsNucleus`. -/
theorem isNucleus_neg_neg : ResiduatedLattice.IsNucleus (fun x : L ↦ neg (neg x)) :=
  ⟨⟨neg_neg_mono, neg_neg_idem, le_neg_neg⟩, neg_neg_mul_le⟩

/-- Double negation absorbs nested double negations inside multiplication. -/
theorem neg_neg_mul_neg_neg (x y : L) :
    neg (neg (neg (neg x) * neg (neg y))) = neg (neg (x * y)) :=
  le_antisymm
    ((neg_neg_mono (neg_neg_mul_le x y)).trans (neg_neg_idem (x * y)).le)
    (neg_neg_mono (ResiduatedLattice.mul_mono (le_neg_neg x) (le_neg_neg y)))

/-- Double negation absorbs nested double negations inside joins. -/
theorem neg_neg_sup_neg_neg (x y : L) :
    neg (neg (neg (neg x) ⊔ neg (neg y))) = neg (neg (x ⊔ y)) := by
  rw [neg_sup_neg_neg, ← neg_sup]

/-- Double negation satisfies `neg (neg (x ⇨ y)) ≤ neg (neg x) ⇨ neg (neg y)`. -/
theorem neg_neg_himp_le (x y : L) : neg (neg (x ⇨ y)) ≤ neg (neg x) ⇨ neg (neg y) := by
  rw [← CommResiduatedLattice.mul_le_iff_le_himp]
  calc
    neg (neg x) * neg (neg (x ⇨ y)) ≤ neg (neg (x * (x ⇨ y))) := neg_neg_mul_le x (x ⇨ y)
    _ ≤ neg (neg y) := neg_neg_mono (CommResiduatedLattice.mul_himp_le x y)

/-- A meet of regular elements is regular. -/
theorem neg_neg_inf_of_regular {a b : L} (ha : neg (neg a) = a) (hb : neg (neg b) = b) :
    neg (neg (a ⊓ b)) = a ⊓ b :=
  le_antisymm
    (le_inf ((neg_neg_mono inf_le_left).trans ha.le) ((neg_neg_mono inf_le_right).trans hb.le))
    (le_neg_neg _)

/-- An implication into a regular element is regular: `neg (neg (a ⇨ b)) = a ⇨ b` when
`neg (neg b) = b`. -/
theorem neg_neg_himp_of_regular (a : L) {b : L} (hb : neg (neg b) = b) :
    neg (neg (a ⇨ b)) = a ⇨ b := by
  apply le_antisymm
  · rw [← CommResiduatedLattice.mul_le_iff_le_himp]
    calc
      a * neg (neg (a ⇨ b)) ≤ neg (neg a) * neg (neg (a ⇨ b)) :=
        mul_le_mul_right (le_neg_neg a) _
      _ ≤ neg (neg (a * (a ⇨ b))) := neg_neg_mul_le a (a ⇨ b)
      _ ≤ neg (neg b) := neg_neg_mono (CommResiduatedLattice.mul_himp_le a b)
      _ = b := hb
  · exact le_neg_neg _

end Basic

/-- An ICRDL-algebra `L` is pseudocomplemented if `x ⊓ neg x = ⊥` for all `x : L`. -/
@[expose]
def IsPseudocomplemented (L : Type*) [ICRDLAlgebra L] : Prop :=
  ∀ x : L, x ⊓ neg x = ⊥

section Pseudocomplement

variable {L : Type*} [ICRDLAlgebra L]

/-- Unfolding lemma for `IsPseudocomplemented`. -/
theorem isPseudocomplemented_def :
    IsPseudocomplemented L = (∀ x : L, x ⊓ neg x = ⊥) := rfl

@[simp, grind =]
lemma isPseudocomplemented_iff :
    IsPseudocomplemented L ↔ ∀ x : L, x ⊓ neg x = ⊥ := Iff.rfl

/-- In a pseudocomplemented ICRDL-algebra, `neg` is the lattice pseudocomplement:
`y ≤ neg x ↔ x ⊓ y = ⊥`. -/
theorem le_neg_iff_inf_eq_bot (hpc : IsPseudocomplemented L) {x y : L} :
    y ≤ neg x ↔ x ⊓ y = ⊥ := by
  constructor
  · intro hy
    exact le_bot_iff.mp ((inf_le_inf_left x hy).trans (hpc x).le)
  · intro hxy
    rw [le_neg_iff]
    exact le_bot_iff.mp ((mul_le_inf y x).trans (by rw [inf_comm, hxy]))

/-- In every ICRDL-algebra, double negation sub-distributes over meets:
`neg (neg (x ⊓ y)) ≤ neg (neg x) ⊓ neg (neg y)`. -/
theorem neg_neg_inf_le (x y : L) : neg (neg (x ⊓ y)) ≤ neg (neg x) ⊓ neg (neg y) :=
  le_inf (neg_neg_mono inf_le_left) (neg_neg_mono inf_le_right)

/-- Under pseudocomplementedness, double negation preserves binary meets:
`neg (neg (x ⊓ y)) = neg (neg x) ⊓ neg (neg y)` (in general this fails; see
`FiveElemDrastic.not_neg_neg_inf`). -/
theorem neg_neg_inf_of_isPseudocomplemented (hpc : IsPseudocomplemented L) (x y : L) :
    neg (neg (x ⊓ y)) = neg (neg x) ⊓ neg (neg y) := by
  apply le_antisymm (neg_neg_inf_le x y)
  rw [le_neg_iff_inf_eq_bot hpc, inf_comm]
  have h1 : x ⊓ (y ⊓ neg (x ⊓ y)) = ⊥ := by
    rw [← inf_assoc]
    exact hpc (x ⊓ y)
  have h2 : y ⊓ neg (x ⊓ y) ≤ neg x := (le_neg_iff_inf_eq_bot hpc).mpr h1
  have h3 : neg (neg x) ⊓ (y ⊓ neg (x ⊓ y)) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left _ h2).trans (by rw [inf_comm]; exact (hpc (neg x)).le))
  have h4 : neg (neg x) ⊓ neg (x ⊓ y) ≤ neg y :=
    (le_neg_iff_inf_eq_bot hpc).mpr (by
      calc
        y ⊓ (neg (neg x) ⊓ neg (x ⊓ y)) = neg (neg x) ⊓ (y ⊓ neg (x ⊓ y)) := by ac_rfl
        _ = ⊥ := h3)
  exact le_bot_iff.mp (by
    calc
      neg (neg x) ⊓ neg (neg y) ⊓ neg (x ⊓ y) =
          neg (neg y) ⊓ (neg (neg x) ⊓ neg (x ⊓ y)) := by ac_rfl
      _ ≤ neg (neg y) ⊓ neg y := inf_le_inf_left _ h4
      _ = ⊥ := by rw [inf_comm]; exact hpc (neg y))

end Pseudocomplement

/-! ### The Regular Algebra `Reg(L)` -/

/-- The regular elements `Reg(L) = {a ∈ L | ¬¬a = a}` of an ICRDL-algebra `L`. -/
@[expose]
def Regular (L : Type*) [ICRDLAlgebra L] : Type _ :=
  {a : L // neg (neg a) = a}

namespace Regular

section

variable {L : Type*} [ICRDLAlgebra L]

/-- Coercion of a regular element to `L`. -/
instance instCoeOut : CoeOut (Regular L) L := ⟨Subtype.val⟩

/-- Extensionality for regular elements. -/
@[ext]
theorem ext {a b : Regular L} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

/-- The underlying element of a regular element is fixed by double negation. -/
@[simp, grind =]
theorem neg_neg_val (a : Regular L) : neg (neg a.1) = a.1 := a.2

/-- Send any element `x : L` to its double-negation regularization `¬¬x ∈ Regular L`. -/
@[expose]
def toRegular (x : L) : Regular L :=
  ⟨neg (neg x), neg_neg_idem x⟩

/-- Definitional unfolding of `toRegular`. -/
theorem toRegular_def (x : L) : (toRegular x).1 = neg (neg x) := rfl

@[simp, grind =]
lemma toRegular_val (x : L) : (toRegular x).1 = neg (neg x) := rfl

/-- `toRegular` is surjective onto `Regular L`. -/
theorem toRegular_surjective : Function.Surjective (toRegular : L → Regular L) :=
  fun a ↦ ⟨a.1, ext a.2⟩

/-- Regular elements inherit the partial order from `L`. -/
instance instPartialOrder : PartialOrder (Regular L) :=
  Subtype.partialOrder _

@[simp, grind =]
lemma le_iff {a b : Regular L} : a ≤ b ↔ a.1 ≤ b.1 := Iff.rfl

/-- `Regular L` is a lattice under `a ⊔_r b = ¬¬(a ⊔ b)` and `a ⊓_r b = a ⊓ b`. -/
instance instLattice : Lattice (Regular L) where
  sup a b := toRegular (a.1 ⊔ b.1)
  le_sup_left _ _ := le_sup_left.trans (le_neg_neg _)
  le_sup_right _ _ := le_sup_right.trans (le_neg_neg _)
  sup_le _ _ c ha hb := (neg_neg_mono (sup_le ha hb)).trans c.2.le
  inf a b := ⟨a.1 ⊓ b.1, neg_neg_inf_of_regular a.2 b.2⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ ha hb := le_inf ha hb

@[simp, grind =]
lemma sup_val (a b : Regular L) : (a ⊔ b).1 = neg (neg (a.1 ⊔ b.1)) := rfl

@[simp, grind =]
lemma inf_val (a b : Regular L) : (a ⊓ b).1 = a.1 ⊓ b.1 := rfl

/-- Bottom element `⊥` of `Regular L`. -/
instance instBot : Bot (Regular L) where
  bot := ⟨⊥, by simp⟩

/-- Top element `⊤` of `Regular L`. -/
instance instTop : Top (Regular L) where
  top := ⟨⊤, by simp⟩

@[simp, grind =]
lemma bot_val : (⊥ : Regular L).1 = ⊥ := rfl

@[simp, grind =]
lemma top_val : (⊤ : Regular L).1 = ⊤ := rfl

/-- `Regular L` is a bounded lattice. -/
instance instBoundedOrder : BoundedOrder (Regular L) where
  le_top _ := le_top
  bot_le _ := bot_le

/-- Regularized multiplication `a *_r b := ¬¬(a * b)` on `Regular L`. -/
instance instMul : Mul (Regular L) where
  mul a b := toRegular (a.1 * b.1)

/-- Monoid unit `1 = ⊤` on `Regular L`. -/
instance instOne : One (Regular L) where
  one := ⟨1, by simp⟩

@[simp, grind =]
lemma mul_val (a b : Regular L) : (a * b).1 = neg (neg (a.1 * b.1)) := rfl

@[simp, grind =]
lemma one_val : (1 : Regular L).1 = 1 := rfl

/-- `Regular L` is a commutative monoid under `*_r`. -/
instance instCommMonoid : CommMonoid (Regular L) where
  mul_assoc a b c := by
    apply ext
    have h1 : neg (neg (neg (neg (a.1 * b.1)) * c.1)) = neg (neg ((a.1 * b.1) * c.1)) := by
      conv_lhs => rw [← c.2]
      exact neg_neg_mul_neg_neg (a.1 * b.1) c.1
    have h2 : neg (neg (a.1 * neg (neg (b.1 * c.1)))) = neg (neg (a.1 * (b.1 * c.1))) := by
      conv_lhs => rw [← a.2]
      exact neg_neg_mul_neg_neg a.1 (b.1 * c.1)
    change neg (neg (neg (neg (a.1 * b.1)) * c.1)) = neg (neg (a.1 * neg (neg (b.1 * c.1))))
    rw [h1, h2, mul_assoc]
  one_mul a := ext (by change neg (neg (1 * a.1)) = a.1; rw [one_mul, a.2])
  mul_one a := ext (by change neg (neg (a.1 * 1)) = a.1; rw [mul_one, a.2])
  mul_comm a b := ext (by change neg (neg (a.1 * b.1)) = neg (neg (b.1 * a.1)); rw [mul_comm])

/-- Implication `a ⇨_r b := a ⇨ b` on `Regular L`. -/
instance instHImp : HImp (Regular L) where
  himp a b := ⟨a.1 ⇨ b.1, neg_neg_himp_of_regular a.1 b.2⟩

@[simp, grind =]
lemma himp_val (a b : Regular L) : (a ⇨ b).1 = a.1 ⇨ b.1 := rfl

/-- `Regular L` is an integral commutative residuated lattice (`CommResiduatedLattice`). -/
instance instCommResiduatedLattice : CommResiduatedLattice (Regular L) where
  mul_le_iff_le_himp {a b c} := by
    constructor
    · intro h
      have h' : neg (neg (a.1 * b.1)) ≤ c.1 := h
      exact CommResiduatedLattice.mul_le_iff_le_himp.mp ((le_neg_neg _).trans h')
    · intro h
      have h' : b.1 ≤ a.1 ⇨ c.1 := h
      exact (neg_neg_mono (CommResiduatedLattice.mul_le_iff_le_himp.mpr h')).trans c.2.le

/-- Negation on `Regular L`: `negReg a = ⟨neg a.1, neg_neg_neg a.1⟩`. -/
@[expose]
def negReg (a : Regular L) : Regular L :=
  ⟨neg a.1, neg_neg_neg a.1⟩

/-- Definitional unfolding of `Regular.negReg`. -/
theorem negReg_def (a : Regular L) : (negReg a).1 = neg a.1 := rfl

@[simp, grind =]
lemma negReg_val (a : Regular L) : (negReg a).1 = neg a.1 := rfl

@[simp, grind =]
lemma negReg_negReg (a : Regular L) : negReg (negReg a) = a := ext a.2

/-- When `L` is pseudocomplemented, `Regular L` is a `BooleanAlgebra` with complement `negReg`. -/
@[expose, instance_reducible]
def toBooleanAlgebra (hpc : IsPseudocomplemented L) : BooleanAlgebra (Regular L) where
  toLattice := instLattice
  top := ⊤
  bot := ⊥
  le_top _ := le_top
  bot_le _ := bot_le
  le_sup_inf a b c := by
    change neg (neg (a.1 ⊔ b.1)) ⊓ neg (neg (a.1 ⊔ c.1)) ≤ neg (neg (a.1 ⊔ (b.1 ⊓ c.1)))
    rw [← neg_neg_inf_of_isPseudocomplemented hpc, sup_inf_left]
  compl := negReg
  sdiff x y := x ⊓ negReg y
  himp x y := negReg x ⊔ y
  inf_compl_le_bot a := by
    change a.1 ⊓ neg a.1 ≤ ⊥
    exact (hpc a.1).le
  top_le_sup_compl a := by
    change ⊤ ≤ neg (neg (a.1 ⊔ neg a.1))
    rw [neg_sup, ← neg_bot]
    exact neg_antitone (by rw [a.2, inf_comm]; exact (hpc a.1).le)
  sdiff_eq _ _ := rfl
  himp_eq x y := by rw [sup_comm]

end

end Regular

/-! ### Lemma 4 (Cignoli–Torrens) and Theorem 5 (Pseudocomplementedness ↔ Boolean `Reg(L)`) -/

section CignoliTorrens

variable {L : Type*} [ICRDLAlgebra L]

/-- Cignoli–Torrens characterization: the regularization map `x ↦ ¬¬x` is a homomorphism of
residuated lattices from `L` onto `Regular L` if and only if `L` satisfies `¬¬(¬¬x ⇨ x) = ⊤` for
all `x`. -/
theorem neg_neg_hom_iff_neg_neg_himp_eq_top :
    ((∀ x y : L, Regular.toRegular (x ⊔ y) = Regular.toRegular x ⊔ Regular.toRegular y) ∧
     (∀ x y : L, Regular.toRegular (x ⊓ y) = Regular.toRegular x ⊓ Regular.toRegular y) ∧
     (∀ x y : L, Regular.toRegular (x * y) = Regular.toRegular x * Regular.toRegular y) ∧
     (∀ x y : L, Regular.toRegular (x ⇨ y) = Regular.toRegular x ⇨ Regular.toRegular y) ∧
     Regular.toRegular (⊥ : L) = ⊥ ∧
     Regular.toRegular (⊤ : L) = ⊤) ↔
    (∀ x : L, neg (neg (neg (neg x) ⇨ x)) = ⊤) := by
  constructor
  · rintro ⟨_, _, _, hhimp, _, _⟩ x
    have h := congrArg Subtype.val (hhimp (neg (neg x)) x)
    simp only [Regular.toRegular_val, Regular.himp_val, neg_neg_idem, himp_self] at h
    exact h
  · intro hreg
    refine ⟨?_, ?_, ?_, ?_, Regular.ext (by simp), Regular.ext (by simp)⟩
    · intro x y
      exact Regular.ext (neg_neg_sup_neg_neg x y).symm
    · intro x y
      apply Regular.ext
      change neg (neg (x ⊓ y)) = neg (neg x) ⊓ neg (neg y)
      apply le_antisymm
      · exact le_inf (neg_neg_mono inf_le_left) (neg_neg_mono inf_le_right)
      · have hle : (neg (neg x) ⊓ neg (neg y)) * ((neg (neg x) ⇨ x) * (neg (neg y) ⇨ y)) ≤
            x ⊓ y := by
          apply le_inf
          · calc
              (neg (neg x) ⊓ neg (neg y)) * ((neg (neg x) ⇨ x) * (neg (neg y) ⇨ y))
                  ≤ neg (neg x) * (neg (neg x) ⇨ x) :=
                    ResiduatedLattice.mul_mono inf_le_left (mul_le_left _ _)
              _ ≤ x := CommResiduatedLattice.mul_himp_le _ _
          · calc
              (neg (neg x) ⊓ neg (neg y)) * ((neg (neg x) ⇨ x) * (neg (neg y) ⇨ y))
                  ≤ neg (neg y) * (neg (neg y) ⇨ y) :=
                    ResiduatedLattice.mul_mono inf_le_right (mul_le_right _ _)
              _ ≤ y := CommResiduatedLattice.mul_himp_le _ _
        have h1 : neg (neg (neg (neg x) ⊓ neg (neg y))) = neg (neg x) ⊓ neg (neg y) :=
          neg_neg_inf_of_regular (neg_neg_idem x) (neg_neg_idem y)
        have h2 : neg (neg ((neg (neg x) ⇨ x) * (neg (neg y) ⇨ y))) = ⊤ := by
          apply le_antisymm le_top
          calc
            (⊤ : L) = 1 * 1 := by rw [one_mul, one_eq_top]
            _ = neg (neg (neg (neg x) ⇨ x)) * neg (neg (neg (neg y) ⇨ y)) := by
              rw [hreg x, hreg y, one_eq_top]
            _ ≤ neg (neg ((neg (neg x) ⇨ x) * (neg (neg y) ⇨ y))) := neg_neg_mul_le _ _
        calc
          neg (neg x) ⊓ neg (neg y)
              = (neg (neg x) ⊓ neg (neg y)) * 1 := (mul_one _).symm
          _ = neg (neg (neg (neg x) ⊓ neg (neg y))) *
                neg (neg ((neg (neg x) ⇨ x) * (neg (neg y) ⇨ y))) := by
              rw [h1, h2, one_eq_top]
          _ ≤ neg (neg ((neg (neg x) ⊓ neg (neg y)) *
                ((neg (neg x) ⇨ x) * (neg (neg y) ⇨ y)))) := neg_neg_mul_le _ _
          _ ≤ neg (neg (x ⊓ y)) := neg_neg_mono hle
    · intro x y
      exact Regular.ext (neg_neg_mul_neg_neg x y).symm
    · intro x y
      apply Regular.ext
      change neg (neg (x ⇨ y)) = neg (neg x) ⇨ neg (neg y)
      apply le_antisymm (neg_neg_himp_le x y)
      have hle : (neg (neg x) ⇨ neg (neg y)) * (neg (neg y) ⇨ y) ≤ x ⇨ y := by
        rw [← CommResiduatedLattice.mul_le_iff_le_himp]
        calc
          x * ((neg (neg x) ⇨ neg (neg y)) * (neg (neg y) ⇨ y))
              ≤ neg (neg x) * ((neg (neg x) ⇨ neg (neg y)) * (neg (neg y) ⇨ y)) :=
                mul_le_mul_right (le_neg_neg x) _
          _ = (neg (neg x) * (neg (neg x) ⇨ neg (neg y))) * (neg (neg y) ⇨ y) :=
                (mul_assoc _ _ _).symm
          _ ≤ neg (neg y) * (neg (neg y) ⇨ y) :=
                mul_le_mul_right (CommResiduatedLattice.mul_himp_le _ _) _
          _ ≤ y := CommResiduatedLattice.mul_himp_le _ _
      have hreg_imp : neg (neg (neg (neg x) ⇨ neg (neg y))) = neg (neg x) ⇨ neg (neg y) :=
        neg_neg_himp_of_regular _ (neg_neg_idem y)
      calc
        neg (neg x) ⇨ neg (neg y)
            = (neg (neg x) ⇨ neg (neg y)) * 1 := (mul_one _).symm
        _ = neg (neg (neg (neg x) ⇨ neg (neg y))) * neg (neg (neg (neg y) ⇨ y)) := by
            rw [hreg_imp, hreg y, one_eq_top]
        _ ≤ neg (neg ((neg (neg x) ⇨ neg (neg y)) * (neg (neg y) ⇨ y))) := neg_neg_mul_le _ _
        _ ≤ neg (neg (x ⇨ y)) := neg_neg_mono hle

/-- An ICRDL-algebra `L` is pseudocomplemented if and only if the bounded lattice `Regular L`
admits a Boolean algebra structure extending its lattice order. -/
theorem isPseudocomplemented_iff_regular_boolean :
    IsPseudocomplemented L ↔
      ∃ B : BooleanAlgebra (Regular L),
        B.toLattice = Regular.instLattice ∧ B.top = ⊤ ∧ B.bot = ⊥ := by
  constructor
  · intro hpc
    exact ⟨Regular.toBooleanAlgebra hpc, rfl, rfl, rfl⟩
  · rintro ⟨B, hLat, hTop, hBot⟩ x
    have hcomp : ∀ d : Regular L, ∃ d' : Regular L, d ⊓ d' = ⊥ ∧ d ⊔ d' = ⊤ := by
      intro d
      refine ⟨B.compl d, ?_, ?_⟩
      · have h1 : B.le (B.inf d (B.compl d)) B.bot := B.inf_compl_le_bot d
        have hle : B.le = Regular.instLattice.le :=
          congrArg (fun lat : Lattice (Regular L) ↦ lat.le) hLat
        have hinf : B.inf = Regular.instLattice.inf :=
          congrArg (fun lat : Lattice (Regular L) ↦ lat.inf) hLat
        rw [hle, hinf, hBot] at h1
        exact le_bot_iff.mp h1
      · have h1 : B.le B.top (B.sup d (B.compl d)) := B.top_le_sup_compl d
        have hle : B.le = Regular.instLattice.le :=
          congrArg (fun lat : Lattice (Regular L) ↦ lat.le) hLat
        have hsup : B.sup = Regular.instLattice.sup :=
          congrArg (fun lat : Lattice (Regular L) ↦ lat.sup) hLat
        rw [hle, hsup, hTop] at h1
        exact top_unique h1
    let d : Regular L :=
      ⟨neg (neg x) ⊓ neg x, neg_neg_inf_of_regular (neg_neg_idem x) (neg_neg_neg x)⟩
    obtain ⟨d', hd_inf, hd_sup⟩ := hcomp d
    have hd_le_neg : d.1 ≤ neg d.1 := by
      rw [le_neg_iff]
      exact le_bot_iff.mp
        ((ResiduatedLattice.mul_mono (inf_le_left : d.1 ≤ neg (neg x))
          (inf_le_right : d.1 ≤ neg x)).trans (neg_mul_self (neg x)).le)
    have hd'_le_neg : d'.1 ≤ neg d.1 := by
      rw [le_neg_iff]
      have hinf_val : d.1 ⊓ d'.1 = ⊥ := congrArg Subtype.val hd_inf
      exact le_bot_iff.mp ((mul_le_inf d'.1 d.1).trans (by rw [inf_comm, hinf_val]))
    have hsup_val : neg (neg (d.1 ⊔ d'.1)) = ⊤ := congrArg Subtype.val hd_sup
    have hneg_d_eq_top : neg d.1 = ⊤ := by
      apply le_antisymm le_top
      calc
        ⊤ = neg (neg (d.1 ⊔ d'.1)) := hsup_val.symm
        _ ≤ neg (neg (neg d.1)) := neg_neg_mono (sup_le hd_le_neg hd'_le_neg)
        _ = neg d.1 := neg_neg_neg d.1
    have hd_eq_bot : d.1 = ⊥ := by
      apply le_bot_iff.mp
      calc
        d.1 ≤ neg (neg d.1) := le_neg_neg d.1
        _ = neg ⊤ := by rw [hneg_d_eq_top]
        _ = ⊥ := neg_top
    exact le_bot_iff.mp ((inf_le_inf_right (neg x) (le_neg_neg x)).trans hd_eq_bot.le)

end CignoliTorrens

end ICRDLAlgebra

end Papers.arxiv_2312_10876
