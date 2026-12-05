module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Quotient
   quantum-Wajsberg algebras", arXiv:2304.01845, https://arxiv.org/abs/2304.01845. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_01845/README.md.
-/

public import PaperLib.Algebra.MVAlgebra.Defs.Wajsberg
public import PaperLib.Logic.QuantumAlgebra.BCKAlgebra
public import PaperLib.Logic.QuantumAlgebra.BEAlgebra
public import PaperLib.Logic.QuantumAlgebra.MBEAlgebra
public import PaperLib.Logic.QuantumAlgebra.QuantumMVAlgebra
public import PaperLib.Logic.QuantumAlgebra.QuantumWajsberg
public import PaperLib.Logic.QuantumAlgebra.WajsbergEquivalence

/-!
# Preliminaries on BE, BCK, Wajsberg, and Quantum-Wajsberg Algebras

This module formalizes Section 2 (Preliminaries) of Lavinia Corina Ciungu, *Quotient
quantum-Wajsberg algebras* (`arXiv:2304.01845`), built directly over the canonical structures in
`PaperLib.Logic.QuantumAlgebra`. It covers dual BCK algebras and their characterization inside BE
algebras, Wajsberg algebras and their boundedness, involutivity, and equivalence with Chang MV
algebras, the fundamental identities of BE, bounded BE, and involutive BE algebras, quantum-Wajsberg
algebras (including their `(QW1)`–`(QW2)` characterization and equivalence with left-quantum-MV
algebras via $\Phi$ and $\Psi$), order and residuation properties of quantum-Wajsberg algebras, the
new exchange/zero/one identities for $\Cap$ and $\Cup$, and the characterization of commutative
quantum-Wajsberg algebras as Wajsberg algebras via coincidence of $\le$ and $\le_Q$.

## Main declarations

- BCK, BE, and Wajsberg foundations: `bckToPartialOrder`, `bckToPartialOrder_le_iff`,
  `bckEquivBEAlgebraSubtype`, `bckEquivBEAlgebraSubtype_apply`,
  `bckEquivBEAlgebraSubtype_symm_apply`, `wajsbergToInvolutiveBEAlgebra`,
  `wajsbergToInvolutiveBEAlgebra_one`, `wajsbergToInvolutiveBEAlgebra_zero`,
  `wajsbergToInvolutiveBEAlgebra_imp`, `wajsbergToInvolutiveBEAlgebra_bCompl`,
  `wajsbergToInvolutiveBEAlgebra_le_iff`, `wajsbergEquivMVAlgebra`,
  `wajsbergEquivMVAlgebra_apply`, `wajsbergEquivMVAlgebra_symm_apply`.
- Basic BE, bounded BE, and involutive BE identities: `imp_imp_self`, `le_imp_imp`,
  `imp_bCompl_comm`, `le_bCompl_bCompl`, `bCompl_imp_comm`, `bCompl_imp_bCompl`,
  `bCompl_imp_bCompl_imp`, `imp_imp_eq_bCompl_imp_bCompl_imp`.
- Involutive BE lattice-like identities and cancellation: `leQ_imp_cap_comm_and_cup`, `leQ_refl`,
  `leQ_antisymm`, `cap_eq_bCompl_cup_bCompl`, `cup_eq_bCompl_cap_bCompl`, `le_of_leQ`, `zero_leQ`,
  `leQ_one`, `zero_cap`, `cap_zero`, `one_cap`, `cap_one`, `cap_cap_right`, `cap_cap_left`,
  `cap_imp`, `imp_cup`, `cap_le_left`, `cap_le_right`, `le_cup_left`, `le_cup_right`,
  `eq_of_leQ_of_imp_eq`, `imp_odot_eq_of_leQ`, `imp_odot_bCompl`.
- Quantum-Wajsberg axioms and equivalences: `qw_iff_satisfiesQW1_and_satisfiesQW2`,
  `qw_satisfiesQW1`, `qw_satisfiesQW2`, `involutiveBEEquivLeftMBEAlgebra`,
  `involutiveBEEquivLeftMBEAlgebra_apply`, `involutiveBEEquivLeftMBEAlgebra_symm_apply`,
  `involutiveBEEquivLeftMBEAlgebra_mOdot`, `involutiveBEEquivLeftMBEAlgebra_symm_imp`,
  `qw_iff_pqmv`, `qwEquivLeftQuantumMVAlgebra`, `qwEquivLeftQuantumMVAlgebra_apply`,
  `qwEquivLeftQuantumMVAlgebra_symm_apply`.
- Quantum-Wajsberg arithmetic, order, and residuation: `imp_cap_right`, `imp_imp_cap`,
  `leQ_bCompl_imp`, `leQ_imp`, `imp_eq_zero_iff`, `bCompl_imp_cap_left`, `cap_cap_self`,
  `cup_cup_self`, `cup_cap_left`, `cap_cup_left`, `cap_leQ_right`, `right_leQ_cup`,
  `cup_imp_left`, `cup_imp_right`, `le_iff_cap_eq`, `cup_eq_left_of_leQ`, `bCompl_leQ_bCompl`,
  `imp_leQ_imp_of_leQ_left`, `imp_leQ_imp_of_leQ_right`, `cap_leQ_cap_right`, `cup_leQ_cup_right`,
  `cap_cap_cap`, `leQ_trans`, `qwLeQPartialOrder`, `qwLeQPartialOrder_le_iff`,
  `cup_leQ_bCompl_imp`, `bCompl_bCompl_imp_imp`, `bCompl_imp_imp_bCompl`, `imp_imp_swap`,
  `imp_cup_imp`, `cap_imp_cap`, `cap_imp_cap_eq_one`, `cap_le_cap_swap`, `cup_imp_cup_eq_one`,
  `cup_le_cup_swap`, `bCompl_cap_imp_bCompl_cap_eq_one`, `bCompl_cap_le_bCompl_cap_swap`,
  `bCompl_cup_imp_bCompl_cup_eq_one`, `bCompl_cup_le_bCompl_cup_swap`, `cap_eq_zero_iff`,
  `cup_eq_one_iff`, `imp_imp_eq_odot_imp`, `odot_le_of_leQ_imp`, `le_imp_of_odot_le`,
  `imp_odot_le`, `odot_leQ_odot_right`.
- Commutative quantum-Wajsberg algebras and Wajsberg characterization:
  `isSupComm_iff_le_iff_leQ`, `wajsbergToQuantumWajsbergAlgebra`,
  `wajsbergToQuantumWajsbergAlgebra_one`, `wajsbergToQuantumWajsbergAlgebra_zero`,
  `wajsbergToQuantumWajsbergAlgebra_imp`, `wajsbergToQuantumWajsbergAlgebra_bCompl`,
  `wajsbergToQuantumWajsbergAlgebra_le_iff`, `supCommBEToBCKAlgebra`,
  `wajsbergEquivSupCommBoundedBEAlgebra`, `wajsbergEquivSupCommBoundedBEAlgebra_apply`,
  `wajsbergEquivSupCommBoundedBEAlgebra_symm_apply`, `wajsbergEquivSupCommBoundedBCKAlgebra`,
  `wajsbergEquivSupCommBoundedBCKAlgebra_apply`,
  `wajsbergEquivSupCommBoundedBCKAlgebra_symm_apply`, `wajsbergEquivSupCommQuantumWajsbergAlgebra`,
  `wajsbergEquivSupCommQuantumWajsbergAlgebra_apply`,
  `wajsbergEquivSupCommQuantumWajsbergAlgebra_symm_apply`,
  `eq_toQuantumWajsbergAlgebra_iff_le_iff_leQ`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (Preliminaries):

- BCK partial order & BCK–BE characterization: `bckToPartialOrder`, `bckToPartialOrder_le_iff`,
  `bckEquivBEAlgebraSubtype`.
- Wajsberg boundedness/involutivity & MV equivalence: `wajsbergToInvolutiveBEAlgebra`,
  `wajsbergEquivMVAlgebra`.
- `\label{qbe-10}` (clauses `(1)`–`(8)`): `imp_imp_self`, `le_imp_imp`, `imp_bCompl_comm`,
  `le_bCompl_bCompl`, `bCompl_imp_comm`, `bCompl_imp_bCompl`, `bCompl_imp_bCompl_imp`,
  `imp_imp_eq_bCompl_imp_bCompl_imp`.
- `\label{qbe-20}` (clauses `(1)`–`(10)`): `leQ_imp_cap_comm_and_cup`, `leQ_refl`, `leQ_antisymm`,
  `cap_eq_bCompl_cup_bCompl`, `cup_eq_bCompl_cap_bCompl`, `le_of_leQ`, `zero_leQ`, `leQ_one`,
  `zero_cap`, `cap_zero`, `one_cap`, `cap_one`, `cap_cap_right`, `cap_cap_left`, `cap_imp`,
  `imp_cup`, `cap_le_left`, `cap_le_right`, `le_cup_left`, `le_cup_right`.
- `\label{qbe-20-10}` (clauses `(1)`–`(3)`): `eq_of_leQ_of_imp_eq`, `imp_odot_eq_of_leQ`,
  `imp_odot_bCompl`.
- `(QW)` ↔ `(QW1) ∧ (QW2)`: `qw_iff_satisfiesQW1_and_satisfiesQW2`, `qw_satisfiesQW1`,
  `qw_satisfiesQW2`.
- `\label{qmv-30}`, $\Phi/\Psi$, `\label{qmv-50}`:
  `involutiveBEEquivLeftMBEAlgebra`, `involutiveBEEquivLeftMBEAlgebra_mOdot`,
  `involutiveBEEquivLeftMBEAlgebra_symm_imp`, `qw_iff_pqmv`, `qwEquivLeftQuantumMVAlgebra`.
- `\label{qbe-60}` (clauses `(1)`–`(10)`): `imp_cap_right`, `imp_imp_cap`, `leQ_bCompl_imp`,
  `leQ_imp`, `imp_eq_zero_iff`, `bCompl_imp_cap_left`, `cap_cap_self`, `cup_cup_self`,
  `cup_cap_left`, `cap_cup_left`, `cap_leQ_right`, `right_leQ_cup`, `cup_imp_left`,
  `cup_imp_right`, `le_iff_cap_eq`.
- `\label{qbe-70}` (clauses `(1)`–`(4)`): `cup_eq_left_of_leQ`, `bCompl_leQ_bCompl`,
  `imp_leQ_imp_of_leQ_left`, `imp_leQ_imp_of_leQ_right`, `cap_leQ_cap_right`, `cup_leQ_cup_right`.
- `\label{qbe-80}` (clauses `(1)`–`(10)`) & $\le_Q$ partial order: `cap_cap_cap`, `leQ_trans`,
  `cup_leQ_bCompl_imp`, `bCompl_bCompl_imp_imp`, `bCompl_imp_imp_bCompl`, `imp_imp_swap`,
  `imp_cup_imp`, `cap_imp_cap`, `cap_imp_cap_eq_one`, `cap_le_cap_swap`, `cup_imp_cup_eq_one`,
  `cup_le_cup_swap`, `qwLeQPartialOrder`.
- `\label{qbe-100}` (clauses `(1)`–`(4)`): `bCompl_cap_imp_bCompl_cap_eq_one`,
  `bCompl_cap_le_bCompl_cap_swap`, `cap_imp_cap_eq_one`, `bCompl_cup_imp_bCompl_cup_eq_one`,
  `bCompl_cup_le_bCompl_cup_swap`, `cup_imp_cup_eq_one`, `cap_eq_zero_iff`, `cup_eq_one_iff`.
- `\label{qbe-120}` (clauses `(1)`–`(5)`): `imp_imp_eq_odot_imp`, `odot_le_of_leQ_imp`,
  `le_imp_of_odot_le`, `imp_odot_le`, `odot_leQ_odot_right`.
- Commutative QW characterization & `\label{qbe-130}`: `isSupComm_iff_le_iff_leQ`,
  `wajsbergToQuantumWajsbergAlgebra`, `supCommBEToBCKAlgebra`,
  `wajsbergEquivSupCommBoundedBEAlgebra`, `wajsbergEquivSupCommBoundedBCKAlgebra`,
  `wajsbergEquivSupCommQuantumWajsbergAlgebra`, `eq_toQuantumWajsbergAlgebra_iff_le_iff_leQ`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_01845

open BEAlgebra (imp cup)
open BoundedBEAlgebra (bCompl)
open InvolutiveBEAlgebra (cap odot leQ SatisfiesQW1 SatisfiesQW2)

/-! ### BCK, Wajsberg, and BE Algebra Foundations -/

section BCKAndWajsberg

/-- Canonical partial order induced by $x \le y \iff x \to y = 1$ on a dual BCK algebra. -/
@[instance_reducible]
def bckToPartialOrder (X : Type*) [BCKAlgebra X] : PartialOrder X :=
  BCKAlgebra.toPartialOrder X

/-- The order relation of `bckToPartialOrder` agrees with the ambient `≤` on `X`. -/
@[simp]
theorem bckToPartialOrder_le_iff {X : Type*} [A : BCKAlgebra X] (x y : X) :
    @LE.le X (bckToPartialOrder X).toLE x y ↔ @LE.le X A.toLE x y :=
  Iff.rfl

/-- Characterization of BCK algebras as BE algebras satisfying prefixing and order antisymmetry. -/
def bckEquivBEAlgebraSubtype (X : Type*) :
    BCKAlgebra X ≃
      { A : BEAlgebra X //
        (∀ x y z : X,
          @BEAlgebra.imp X A (@BEAlgebra.imp X A x y)
            (@BEAlgebra.imp X A (@BEAlgebra.imp X A y z) (@BEAlgebra.imp X A x z)) =
            @One.one X A.toOne) ∧
          ∀ ⦃x y : X⦄, @LE.le X A.toLE x y → @LE.le X A.toLE y x → x = y } :=
  BCKAlgebra.equivBEAlgebraSubtype X

@[simp]
theorem bckEquivBEAlgebraSubtype_apply {X : Type*} (A : BCKAlgebra X) :
    bckEquivBEAlgebraSubtype X A =
      ⟨@BCKAlgebra.toBEAlgebra X A, @BCKAlgebra.bckImp_trans X A, @BCKAlgebra.le_antisymm X A⟩ :=
  rfl

@[simp]
theorem bckEquivBEAlgebraSubtype_symm_apply {X : Type*}
    (A : { A : BEAlgebra X //
      (∀ x y z : X,
        @BEAlgebra.imp X A (@BEAlgebra.imp X A x y)
          (@BEAlgebra.imp X A (@BEAlgebra.imp X A y z) (@BEAlgebra.imp X A x z)) =
          @One.one X A.toOne) ∧
        ∀ ⦃x y : X⦄, @LE.le X A.toLE x y → @LE.le X A.toLE y x → x = y }) :
    (bckEquivBEAlgebraSubtype X).symm A = @BEAlgebra.toBCKAlgebra X A.1 A.2.1 A.2.2 :=
  rfl

/-- Every Wajsberg algebra is bounded with $0 = 1^*$ and involutive, hence an involutive BE
algebra. -/
@[instance_reducible]
def wajsbergToInvolutiveBEAlgebra (X : Type*) [WajsbergAlgebra X] : InvolutiveBEAlgebra X :=
  WajsbergAlgebra.toInvolutiveBEAlgebra X

@[simp]
theorem wajsbergToInvolutiveBEAlgebra_one (X : Type*) [WajsbergAlgebra X] :
    @One.one X (wajsbergToInvolutiveBEAlgebra X).toOne = WajsbergAlgebra.wOne :=
  rfl

@[simp]
theorem wajsbergToInvolutiveBEAlgebra_zero (X : Type*) [WajsbergAlgebra X] :
    @Zero.zero X (wajsbergToInvolutiveBEAlgebra X).toZero =
      WajsbergAlgebra.wNeg WajsbergAlgebra.wOne :=
  rfl

@[simp]
theorem wajsbergToInvolutiveBEAlgebra_imp (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @BEAlgebra.imp X (wajsbergToInvolutiveBEAlgebra X).toBEAlgebra x y =
      WajsbergAlgebra.wImp x y :=
  rfl

/-- Complementation in `wajsbergToInvolutiveBEAlgebra` agrees with Wajsberg negation. -/
theorem wajsbergToInvolutiveBEAlgebra_bCompl (X : Type*) [WajsbergAlgebra X] (x : X) :
    @BoundedBEAlgebra.bCompl X (wajsbergToInvolutiveBEAlgebra X).toBoundedBEAlgebra x =
      WajsbergAlgebra.wNeg x :=
  WajsbergAlgebra.toInvolutiveBEAlgebra_bCompl X x

/-- The BE order of `wajsbergToInvolutiveBEAlgebra` agrees with Wajsberg order `wLe`. -/
theorem wajsbergToInvolutiveBEAlgebra_le_iff (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @LE.le X (wajsbergToInvolutiveBEAlgebra X).toLE x y ↔ WajsbergAlgebra.wLe x y :=
  Iff.rfl

/-- Termwise equivalence between Wajsberg algebras and Chang MV algebras on the same carrier. -/
def wajsbergEquivMVAlgebra (X : Type*) : WajsbergAlgebra X ≃ MVAlgebra X :=
  WajsbergAlgebra.equivMVAlgebra X

@[simp]
theorem wajsbergEquivMVAlgebra_apply {X : Type*} (W : WajsbergAlgebra X) :
    wajsbergEquivMVAlgebra X W = @WajsbergAlgebra.toMVAlgebra X W :=
  rfl

@[simp]
theorem wajsbergEquivMVAlgebra_symm_apply {X : Type*} (M : MVAlgebra X) :
    (wajsbergEquivMVAlgebra X).symm M = @MVAlgebra.toWajsbergAlgebra X M :=
  rfl

end BCKAndWajsberg

/-! ### Basic Identities in BE, Bounded BE, and Involutive BE Algebras -/

section BEIdentities

section PureBE

variable {X : Type*} [BEAlgebra X]

/-- Weakening identity $x \to (y \to x) = 1$ in a BE algebra. -/
theorem imp_imp_self (x y : X) : imp x (imp y x) = 1 :=
  BEAlgebra.imp_imp_self x y

/-- Lower bound $x \le (x \to y) \to y$ in a BE algebra. -/
theorem le_imp_imp (x y : X) : x ≤ imp (imp x y) y := by
  rw [← BEAlgebra.cup_def]
  exact BEAlgebra.le_cup x y

end PureBE

section BoundedBE

variable {X : Type*} [BoundedBEAlgebra X]

/-- Contrapositive exchange $x \to y^* = y \to x^*$ in a bounded BE algebra. -/
theorem imp_bCompl_comm (x y : X) : imp x (bCompl y) = imp y (bCompl x) :=
  BoundedBEAlgebra.imp_bCompl_comm x y

/-- Double-complementation bound $x \le x^{**}$ in a bounded BE algebra. -/
theorem le_bCompl_bCompl (x : X) : x ≤ bCompl (bCompl x) :=
  BoundedBEAlgebra.le_bCompl_bCompl x

end BoundedBE

section InvolutiveBE

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- Antecedent complement exchange $x^* \to y = y^* \to x$ in an involutive BE algebra. -/
theorem bCompl_imp_comm (x y : X) : imp (bCompl x) y = imp (bCompl y) x :=
  InvolutiveBEAlgebra.bCompl_imp_comm x y

/-- Contraposition identity $x^* \to y^* = y \to x$ in an involutive BE algebra. -/
theorem bCompl_imp_bCompl (x y : X) : imp (bCompl x) (bCompl y) = imp y x :=
  InvolutiveBEAlgebra.bCompl_imp_bCompl x y

/-- Implication-complement shift $(x^* \to y)^* \to z = x^* \to (y^* \to z)$ in an involutive BE
algebra. -/
theorem bCompl_imp_bCompl_imp (x y z : X) :
    imp (bCompl (imp (bCompl x) y)) z = imp (bCompl x) (imp (bCompl y) z) :=
  InvolutiveBEAlgebra.bCompl_imp_imp (bCompl x) y z

/-- Exportation-style identity $x \to (y \to z) = (x \to y^*)^* \to z$ in an involutive BE
algebra. -/
theorem imp_imp_eq_bCompl_imp_bCompl_imp (x y z : X) :
    imp x (imp y z) = imp (bCompl (imp x (bCompl y))) z :=
  InvolutiveBEAlgebra.imp_imp_eq_bCompl_imp_bCompl_imp x y z

end InvolutiveBE

end BEIdentities

/-! ### Order, Lattice-Like Operations, and Cancellation in Involutive BE Algebras -/

section InvolutiveBEIdentities

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- If $x \le_Q y$, then $x = y \Cap x$ and $y = x \Cup y$. -/
theorem leQ_imp_cap_comm_and_cup {x y : X} (h : leQ x y) : x = cap y x ∧ y = cup x y :=
  InvolutiveBEAlgebra.leQ_imp_cap_comm_and_cup h

/-- Reflexivity of $\le_Q$ in an involutive BE algebra. -/
theorem leQ_refl (x : X) : leQ x x :=
  InvolutiveBEAlgebra.leQ_refl x

/-- Antisymmetry of $\le_Q$ in an involutive BE algebra. -/
theorem leQ_antisymm {x y : X} (hxy : leQ x y) (hyx : leQ y x) : x = y :=
  InvolutiveBEAlgebra.leQ_antisymm hxy hyx

/-- De Morgan expression $x \Cap y = (x^* \Cup y^*)^*$ in an involutive BE algebra. -/
theorem cap_eq_bCompl_cup_bCompl (x y : X) : cap x y = bCompl (cup (bCompl x) (bCompl y)) :=
  InvolutiveBEAlgebra.cap_eq_bCompl_cup_bCompl x y

/-- De Morgan expression $x \Cup y = (x^* \Cap y^*)^*$ in an involutive BE algebra. -/
theorem cup_eq_bCompl_cap_bCompl (x y : X) : cup x y = bCompl (cap (bCompl x) (bCompl y)) :=
  InvolutiveBEAlgebra.cup_eq_bCompl_cap_bCompl x y

/-- The relation $\le_Q$ refines $\le$: $x \le_Q y$ implies $x \le y$. -/
theorem le_of_leQ {x y : X} (h : leQ x y) : x ≤ y :=
  InvolutiveBEAlgebra.le_of_leQ h

/-- Bottom bound $0 \le_Q x$ in an involutive BE algebra. -/
theorem zero_leQ (x : X) : leQ 0 x :=
  InvolutiveBEAlgebra.zero_leQ x

/-- Top bound $x \le_Q 1$ in an involutive BE algebra. -/
theorem leQ_one (x : X) : leQ x 1 :=
  InvolutiveBEAlgebra.leQ_one x

/-- Left zero absorption $0 \Cap x = 0$. -/
theorem zero_cap (x : X) : cap 0 x = 0 :=
  InvolutiveBEAlgebra.zero_cap x

/-- Right zero absorption $x \Cap 0 = 0$. -/
theorem cap_zero (x : X) : cap x 0 = 0 :=
  InvolutiveBEAlgebra.cap_zero x

/-- Left unit law $1 \Cap x = x$. -/
theorem one_cap (x : X) : cap 1 x = x :=
  InvolutiveBEAlgebra.one_cap x

/-- Right unit law $x \Cap 1 = x$. -/
theorem cap_one (x : X) : cap x 1 = x :=
  InvolutiveBEAlgebra.cap_one x

/-- Left absorption $x \Cap (y \Cap x) = y \Cap x$. -/
theorem cap_cap_right (x y : X) : cap x (cap y x) = cap y x :=
  InvolutiveBEAlgebra.cap_cap_right x y

/-- Left absorption $x \Cap (x \Cap y) = x \Cap y$. -/
theorem cap_cap_left (x y : X) : cap x (cap x y) = cap x y :=
  InvolutiveBEAlgebra.cap_cap_left x y

/-- Implication from a meet: $(x \Cap y) \to z = (y \to x) \to (y \to z)$. -/
theorem cap_imp (x y z : X) : imp (cap x y) z = imp (imp y x) (imp y z) :=
  InvolutiveBEAlgebra.cap_imp x y z

/-- Implication into a join: $z \to (x \Cup y) = (x \to y) \to (z \to y)$. -/
theorem imp_cup (x y z : X) : imp z (cup x y) = imp (imp x y) (imp z y) :=
  InvolutiveBEAlgebra.imp_cup x y z

/-- Left meet bound $x \Cap y \le x$. -/
theorem cap_le_left (x y : X) : cap x y ≤ x :=
  InvolutiveBEAlgebra.cap_le_left x y

/-- Right meet bound $x \Cap y \le y$. -/
theorem cap_le_right (x y : X) : cap x y ≤ y :=
  InvolutiveBEAlgebra.cap_le_right x y

/-- Left join bound $x \le x \Cup y$. -/
theorem le_cup_left (x y : X) : x ≤ cup x y :=
  InvolutiveBEAlgebra.le_cup_left x y

/-- Right join bound $y \le x \Cup y$. -/
theorem le_cup_right (x y : X) : y ≤ cup x y :=
  InvolutiveBEAlgebra.le_cup_right x y

/-- Cancellation law: if $x \le_Q z$, $y \le_Q z$, and $z \to x = z \to y$, then $x = y$. -/
theorem eq_of_leQ_of_imp_eq {x y z : X} (hx : leQ x z) (hy : leQ y z)
    (himp : imp z x = imp z y) : x = y :=
  InvolutiveBEAlgebra.eq_of_leQ_of_imp_eq hx hy himp

/-- Multiplicative cancellation identity: $x \le_Q y$ implies $(y \to x) \odot y = x$. -/
theorem imp_odot_eq_of_leQ {x y : X} (h : leQ x y) : odot (imp y x) y = x :=
  InvolutiveBEAlgebra.imp_odot_eq_of_leQ h

/-- Implication-multiplication adjoint identity: $x \to (z \odot y^*) = ((z \to y) \odot x)^*$. -/
theorem imp_odot_bCompl (x y z : X) :
    imp x (odot z (bCompl y)) = bCompl (odot (imp z y) x) :=
  InvolutiveBEAlgebra.imp_odot_bCompl x y z

end InvolutiveBEIdentities

/-! ### Quantum-Wajsberg Axioms and Definitional Equivalences -/

section QuantumWajsbergEquivalences

/-- Characterization of the quantum-Wajsberg axiom as the conjunction of `(QW1)` and `(QW2)` in
any involutive BE algebra. -/
theorem qw_iff_satisfiesQW1_and_satisfiesQW2 {X : Type*} [InvolutiveBEAlgebra X] :
    (∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)) ↔
      SatisfiesQW1 X ∧ SatisfiesQW2 X :=
  InvolutiveBEAlgebra.qw_iff_satisfiesQW1_and_satisfiesQW2

/-- Every quantum-Wajsberg algebra satisfies `(QW1)`. -/
theorem qw_satisfiesQW1 {X : Type*} [QuantumWajsbergAlgebra X] : SatisfiesQW1 X :=
  QuantumWajsbergAlgebra.satisfiesQW1

/-- Every quantum-Wajsberg algebra satisfies `(QW2)`. -/
theorem qw_satisfiesQW2 {X : Type*} [QuantumWajsbergAlgebra X] : SatisfiesQW2 X :=
  QuantumWajsbergAlgebra.satisfiesQW2

/-- Definitional equivalence between involutive BE algebras and involutive left-m-BE algebras via
the mutually inverse transformations $\Phi$ and $\Psi$. -/
def involutiveBEEquivLeftMBEAlgebra (X : Type*) :
    InvolutiveBEAlgebra X ≃ InvolutiveLeftMBEAlgebra X :=
  InvolutiveBEAlgebra.equivInvolutiveLeftMBEAlgebra X

@[simp]
theorem involutiveBEEquivLeftMBEAlgebra_apply {X : Type*} (A : InvolutiveBEAlgebra X) :
    involutiveBEEquivLeftMBEAlgebra X A = A.toInvolutiveLeftMBEAlgebra :=
  InvolutiveBEAlgebra.equivInvolutiveLeftMBEAlgebra_apply A

@[simp]
theorem involutiveBEEquivLeftMBEAlgebra_symm_apply {X : Type*} (A : InvolutiveLeftMBEAlgebra X) :
    (involutiveBEEquivLeftMBEAlgebra X).symm A = A.toInvolutiveBEAlgebra :=
  InvolutiveBEAlgebra.equivInvolutiveLeftMBEAlgebra_symm_apply A

/-- Under the forward transformation $\Phi$, multiplication agrees with
$x \odot y = (x \to y^*)^*$. -/
theorem involutiveBEEquivLeftMBEAlgebra_mOdot {X : Type*} (A : InvolutiveBEAlgebra X) (x y : X) :
    @LeftMBEAlgebra.mOdot X (involutiveBEEquivLeftMBEAlgebra X A).toLeftMBEAlgebra x y =
      @odot X A x y := by
  rw [involutiveBEEquivLeftMBEAlgebra_apply, InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mOdot]

/-- Under the inverse transformation $\Psi$, implication agrees with $x \to y = (x \odot y^*)^*$. -/
theorem involutiveBEEquivLeftMBEAlgebra_symm_imp {X : Type*} (A : InvolutiveLeftMBEAlgebra X)
    (x y : X) :
    @BEAlgebra.imp X ((involutiveBEEquivLeftMBEAlgebra X).symm A).toBEAlgebra x y =
      @LeftMBEAlgebra.mCompl X A.toLeftMBEAlgebra
        (@LeftMBEAlgebra.mOdot X A.toLeftMBEAlgebra x
          (@LeftMBEAlgebra.mCompl X A.toLeftMBEAlgebra y)) := by
  rw [involutiveBEEquivLeftMBEAlgebra_symm_apply,
    InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_imp]

/-- Equivalence of the quantum-Wajsberg axiom with the left-quantum-MV axiom in any involutive BE
algebra. -/
theorem qw_iff_pqmv {X : Type*} [InvolutiveBEAlgebra X] :
    (∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)) ↔
      (∀ x y z : X, odot x (cup (cup (bCompl x) y) (cup z (bCompl x))) =
        cup (odot x y) (odot x z)) :=
  InvolutiveBEAlgebra.qw_iff_pqmv

/-- Definitional equivalence between quantum-Wajsberg algebras and left-quantum-MV algebras on the
same carrier. -/
def qwEquivLeftQuantumMVAlgebra (X : Type*) :
    QuantumWajsbergAlgebra X ≃ LeftQuantumMVAlgebra X :=
  QuantumWajsbergAlgebra.equivLeftQuantumMVAlgebra X

@[simp]
theorem qwEquivLeftQuantumMVAlgebra_apply {X : Type*} (A : QuantumWajsbergAlgebra X) :
    qwEquivLeftQuantumMVAlgebra X A = A.toLeftQuantumMVAlgebra :=
  rfl

@[simp]
theorem qwEquivLeftQuantumMVAlgebra_symm_apply {X : Type*} (A : LeftQuantumMVAlgebra X) :
    (qwEquivLeftQuantumMVAlgebra X).symm A = A.toQuantumWajsbergAlgebra :=
  rfl

end QuantumWajsbergEquivalences

/-! ### Arithmetic, Order, and Residuation in Quantum-Wajsberg Algebras -/

section QuantumWajsbergProperties

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- Right meet elimination inside implication: $x \to (y \Cap x) = x \to y$. -/
theorem imp_cap_right (x y : X) : imp x (cap y x) = imp x y :=
  QuantumWajsbergAlgebra.imp_cap_right x y

/-- Absorption identity $(x \to y) \to (y \Cap x) = x$. -/
theorem imp_imp_cap (x y : X) : imp (imp x y) (cap y x) = x :=
  QuantumWajsbergAlgebra.imp_imp_cap x y

/-- Quantum order bound $x \le_Q x^* \to y$. -/
theorem leQ_bCompl_imp (x y : X) : leQ x (imp (bCompl x) y) :=
  QuantumWajsbergAlgebra.leQ_bCompl_imp x y

/-- Quantum order bound $x \le_Q y \to x$. -/
theorem leQ_imp (x y : X) : leQ x (imp y x) :=
  QuantumWajsbergAlgebra.leQ_imp x y

/-- Zero implication characterization: $x \to y = 0$ if and only if $x = 1$ and $y = 0$. -/
theorem imp_eq_zero_iff (x y : X) : imp x y = 0 ↔ x = 1 ∧ y = 0 :=
  QuantumWajsbergAlgebra.imp_eq_zero_iff x y

/-- Meet absorption of negated implication: $(x \to y)^* \Cap x = (x \to y)^*$. -/
theorem bCompl_imp_cap_left (x y : X) : cap (bCompl (imp x y)) x = bCompl (imp x y) :=
  QuantumWajsbergAlgebra.bCompl_imp_cap_left x y

/-- Right idempotence-like absorption for $\Cap$: $(x \Cap y) \Cap y = x \Cap y$. -/
theorem cap_cap_self (x y : X) : cap (cap x y) y = cap x y :=
  QuantumWajsbergAlgebra.cap_cap_self x y

/-- Right idempotence-like absorption for $\Cup$: $(x \Cup y) \Cup y = x \Cup y$. -/
theorem cup_cup_self (x y : X) : cup (cup x y) y = cup x y :=
  QuantumWajsbergAlgebra.cup_cup_self x y

/-- Join-meet absorption $x \Cup (y \Cap x) = x$. -/
theorem cup_cap_left (x y : X) : cup x (cap y x) = x :=
  QuantumWajsbergAlgebra.cup_cap_left x y

/-- Meet-join absorption $x \Cap (y \Cup x) = x$. -/
theorem cap_cup_left (x y : X) : cap x (cup y x) = x :=
  QuantumWajsbergAlgebra.cap_cup_left x y

/-- Right $\le_Q$-bound for meet: $x \Cap y \le_Q y$. -/
theorem cap_leQ_right (x y : X) : leQ (cap x y) y :=
  QuantumWajsbergAlgebra.cap_leQ_right x y

/-- Right $\le_Q$-bound for join: $y \le_Q x \Cup y$. -/
theorem right_leQ_cup (x y : X) : leQ y (cup x y) :=
  QuantumWajsbergAlgebra.right_leQ_cup x y

/-- Implication from either join order into $x$: $(x \Cup y) \to x = y \to x$ and
$(y \Cup x) \to x = y \to x$. -/
theorem cup_imp_left (x y : X) :
    imp (cup x y) x = imp y x ∧ imp (cup y x) x = imp y x :=
  QuantumWajsbergAlgebra.cup_imp_left x y

/-- Implication from either join order into $y$: $(x \Cup y) \to y = x \to y$ and
$(y \Cup x) \to y = x \to y$. -/
theorem cup_imp_right (x y : X) :
    imp (cup x y) y = imp x y ∧ imp (cup y x) y = imp x y :=
  QuantumWajsbergAlgebra.cup_imp_right x y

/-- Characterization of the BE order via meet: $x \le y$ if and only if $y \Cap x = x$. -/
theorem le_iff_cap_eq (x y : X) : x ≤ y ↔ cap y x = x :=
  QuantumWajsbergAlgebra.le_iff_cap_eq x y

/-- If $x \le_Q y$, then $y = y \Cup x$. -/
theorem cup_eq_left_of_leQ {x y : X} (h : leQ x y) : y = cup y x :=
  QuantumWajsbergAlgebra.cup_eq_left_of_leQ h

/-- Antitonicity of complementation with respect to $\le_Q$: $x \le_Q y$ implies
$y^* \le_Q x^*$. -/
theorem bCompl_leQ_bCompl {x y : X} (h : leQ x y) : leQ (bCompl y) (bCompl x) :=
  QuantumWajsbergAlgebra.bCompl_leQ_bCompl h

/-- Left antitonicity of implication with respect to $\le_Q$: $x \le_Q y$ implies
$y \to z \le_Q x \to z$. -/
theorem imp_leQ_imp_of_leQ_left {x y : X} (h : leQ x y) (z : X) : leQ (imp y z) (imp x z) :=
  QuantumWajsbergAlgebra.imp_leQ_imp_of_leQ_left h z

/-- Right monotonicity of implication with respect to $\le_Q$: $x \le_Q y$ implies
$z \to x \le_Q z \to y$. -/
theorem imp_leQ_imp_of_leQ_right {x y : X} (h : leQ x y) (z : X) : leQ (imp z x) (imp z y) :=
  QuantumWajsbergAlgebra.imp_leQ_imp_of_leQ_right h z

/-- Monotonicity of meet in its left argument with respect to $\le_Q$: $x \le_Q y$ implies
$x \Cap z \le_Q y \Cap z$. -/
theorem cap_leQ_cap_right {x y : X} (h : leQ x y) (z : X) : leQ (cap x z) (cap y z) :=
  QuantumWajsbergAlgebra.cap_leQ_cap_right h z

/-- Monotonicity of join in its left argument with respect to $\le_Q$: $x \le_Q y$ implies
$x \Cup z \le_Q y \Cup z$. -/
theorem cup_leQ_cup_right {x y : X} (h : leQ x y) (z : X) : leQ (cup x z) (cup y z) :=
  QuantumWajsbergAlgebra.cup_leQ_cup_right h z

/-- Ternary meet identity $(x \Cap y) \Cap (y \Cap z) = (x \Cap y) \Cap z$. -/
theorem cap_cap_cap (x y z : X) : cap (cap x y) (cap y z) = cap (cap x y) z :=
  QuantumWajsbergAlgebra.cap_cap_cap x y z

/-- Transitivity of $\le_Q$ in a quantum-Wajsberg algebra. -/
theorem leQ_trans {x y z : X} (hxy : leQ x y) (hyz : leQ y z) : leQ x z :=
  QuantumWajsbergAlgebra.leQ_trans hxy hyz

end QuantumWajsbergProperties

/-- The partial order induced by $\le_Q$ on a quantum-Wajsberg algebra. -/
@[instance_reducible]
def qwLeQPartialOrder (X : Type*) [QuantumWajsbergAlgebra X] : PartialOrder X where
  le := @leQ X _
  le_refl := InvolutiveBEAlgebra.leQ_refl
  le_trans _ _ _ := QuantumWajsbergAlgebra.leQ_trans
  le_antisymm _ _ := InvolutiveBEAlgebra.leQ_antisymm

@[simp]
theorem qwLeQPartialOrder_le_iff {X : Type*} [QuantumWajsbergAlgebra X] (x y : X) :
    @LE.le X (qwLeQPartialOrder X).toLE x y ↔ leQ x y :=
  Iff.rfl

section QuantumWajsbergFurther

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- Quantum order bound $x \Cup y \le_Q x^* \to y$. -/
theorem cup_leQ_bCompl_imp (x y : X) : leQ (cup x y) (imp (bCompl x) y) :=
  QuantumWajsbergAlgebra.cup_leQ_bCompl_imp x y

/-- Implication identity $(x^* \to y)^* \to (x \to y^*)^* = x^* \to y$. -/
theorem bCompl_bCompl_imp_imp (x y : X) :
    imp (bCompl (imp (bCompl x) y)) (bCompl (imp x (bCompl y))) = imp (bCompl x) y :=
  QuantumWajsbergAlgebra.bCompl_bCompl_imp_imp x y

/-- Implication identity $(x \to y)^* \to (y \to x)^* = x \to y$. -/
theorem bCompl_imp_imp_bCompl (x y : X) :
    imp (bCompl (imp x y)) (bCompl (imp y x)) = imp x y :=
  QuantumWajsbergAlgebra.bCompl_imp_imp_bCompl x y

/-- Implication absorption $(y \to x) \to (x \to y) = x \to y$. -/
theorem imp_imp_swap (x y : X) : imp (imp y x) (imp x y) = imp x y :=
  QuantumWajsbergAlgebra.imp_imp_swap x y

/-- Prelinearity identity $(x \to y) \Cup (y \to x) = 1$. -/
theorem imp_cup_imp (x y : X) : cup (imp x y) (imp y x) = 1 :=
  QuantumWajsbergAlgebra.imp_cup_imp x y

/-- Shared right-meet cancellation inside implication:
$(z \Cap x) \to (y \Cap x) = (z \Cap x) \to y$. -/
theorem cap_imp_cap (x y z : X) : imp (cap z x) (cap y x) = imp (cap z x) y :=
  QuantumWajsbergAlgebra.cap_imp_cap x y z

/-- Negated meet swap implication identity $(x \Cap y)^* \to (y \Cap x)^* = 1$. -/
theorem bCompl_cap_imp_bCompl_cap_eq_one (x y : X) :
    imp (bCompl (cap x y)) (bCompl (cap y x)) = 1 := by
  rw [InvolutiveBEAlgebra.bCompl_cap y x, BEAlgebra.cup_def, BEAlgebra.imp_left_comm,
    InvolutiveBEAlgebra.bCompl_imp_bCompl, InvolutiveBEAlgebra.bCompl_imp_bCompl,
    QuantumWajsbergAlgebra.imp_cap_left, BEAlgebra.imp_self]

/-- Negated meet swap order inequality $(x \Cap y)^* \le (y \Cap x)^*$. -/
theorem bCompl_cap_le_bCompl_cap_swap (x y : X) : bCompl (cap x y) ≤ bCompl (cap y x) :=
  (BEAlgebra.le_iff_imp_eq_one _ _).2 (bCompl_cap_imp_bCompl_cap_eq_one x y)

/-- Meet swap implication identity $(x \Cap y) \to (y \Cap x) = 1$. -/
theorem cap_imp_cap_eq_one (x y : X) : imp (cap x y) (cap y x) = 1 := by
  rw [← InvolutiveBEAlgebra.bCompl_imp_bCompl]
  exact bCompl_cap_imp_bCompl_cap_eq_one y x

/-- Meet swap order inequality $x \Cap y \le y \Cap x$. -/
theorem cap_le_cap_swap (x y : X) : cap x y ≤ cap y x :=
  (BEAlgebra.le_iff_imp_eq_one _ _).2 (cap_imp_cap_eq_one x y)

/-- Negated join swap implication identity $(x \Cup y)^* \to (y \Cup x)^* = 1$. -/
theorem bCompl_cup_imp_bCompl_cup_eq_one (x y : X) :
    imp (bCompl (cup x y)) (bCompl (cup y x)) = 1 := by
  rw [InvolutiveBEAlgebra.bCompl_cup x y, InvolutiveBEAlgebra.bCompl_cup y x]
  exact cap_imp_cap_eq_one (bCompl x) (bCompl y)

/-- Negated join swap order inequality $(x \Cup y)^* \le (y \Cup x)^*$. -/
theorem bCompl_cup_le_bCompl_cup_swap (x y : X) : bCompl (cup x y) ≤ bCompl (cup y x) :=
  (BEAlgebra.le_iff_imp_eq_one _ _).2 (bCompl_cup_imp_bCompl_cup_eq_one x y)

/-- Join swap implication identity $(x \Cup y) \to (y \Cup x) = 1$. -/
theorem cup_imp_cup_eq_one (x y : X) : imp (cup x y) (cup y x) = 1 := by
  rw [← InvolutiveBEAlgebra.bCompl_imp_bCompl]
  exact bCompl_cup_imp_bCompl_cup_eq_one y x

/-- Join swap order inequality $x \Cup y \le y \Cup x$. -/
theorem cup_le_cup_swap (x y : X) : cup x y ≤ cup y x :=
  (BEAlgebra.le_iff_imp_eq_one _ _).2 (cup_imp_cup_eq_one x y)

/-- Zero-meet symmetry: $x \Cap y = 0$ if and only if $y \Cap x = 0$. -/
theorem cap_eq_zero_iff (x y : X) : cap x y = 0 ↔ cap y x = 0 := by
  have step : ∀ a b : X, cap a b = 0 → cap b a = 0 := fun a b h ↦ by
    have h1 := bCompl_cap_imp_bCompl_cap_eq_one a b
    rw [h, BoundedBEAlgebra.bCompl_zero, BEAlgebra.one_imp] at h1
    exact InvolutiveBEAlgebra.bCompl_injective (h1.trans BoundedBEAlgebra.bCompl_zero.symm)
  exact ⟨step x y, step y x⟩

/-- Unit-join symmetry: $x \Cup y = 1$ if and only if $y \Cup x = 1$. -/
theorem cup_eq_one_iff (x y : X) : cup x y = 1 ↔ cup y x = 1 := by
  have step : ∀ a b : X, cup a b = 1 → cup b a = 1 := fun a b h ↦ by
    have h1 := cup_imp_cup_eq_one a b
    rwa [h, BEAlgebra.one_imp] at h1
  exact ⟨step x y, step y x⟩

/-- Currying identity $x \to (y \to z) = (x \odot y) \to z$. -/
theorem imp_imp_eq_odot_imp (x y z : X) : imp x (imp y z) = imp (odot x y) z :=
  QuantumWajsbergAlgebra.imp_imp_eq_odot_imp x y z

/-- Residuation forward bound: $x \le_Q y \to z$ implies $x \odot y \le z$. -/
theorem odot_le_of_leQ_imp {x y z : X} (h : leQ x (imp y z)) : odot x y ≤ z :=
  QuantumWajsbergAlgebra.odot_le_of_leQ_imp h

/-- Residuation backward bound: $x \odot y \le z$ implies $x \le y \to z$. -/
theorem le_imp_of_odot_le {x y z : X} (h : odot x y ≤ z) : x ≤ imp y z :=
  QuantumWajsbergAlgebra.le_imp_of_odot_le h

/-- Modus-ponens bound: $(x \to y) \odot x \le y$. -/
theorem imp_odot_le (x y : X) : odot (imp x y) x ≤ y :=
  QuantumWajsbergAlgebra.imp_odot_le x y

/-- Monotonicity of $\odot$ with respect to $\le_Q$: $x \le_Q y$ implies
$x \odot z \le_Q y \odot z$. -/
theorem odot_leQ_odot_right {x y : X} (h : leQ x y) (z : X) : leQ (odot x z) (odot y z) :=
  QuantumWajsbergAlgebra.odot_leQ_odot_right h z

end QuantumWajsbergFurther

/-! ### Commutative Quantum-Wajsberg Algebras and Wajsberg Characterization -/

section CommutativeQWAndWajsberg

/-- A quantum-Wajsberg algebra is join-commutative (`BEAlgebra.IsSupComm`) if and only if its BE
order $\le$ coincides with its quantum order $\le_Q$. -/
theorem isSupComm_iff_le_iff_leQ (X : Type*) [QuantumWajsbergAlgebra X] :
    BEAlgebra.IsSupComm X ↔ ∀ x y : X, x ≤ y ↔ leQ x y := by
  constructor
  · intro hsup x y
    have hcap : ∀ a b : X, cap a b = cap b a := fun a b ↦ by
      rw [InvolutiveBEAlgebra.cap_eq_bCompl_cup_bCompl,
        (BEAlgebra.isSupComm_iff.mp hsup) (bCompl a) (bCompl b),
        ← InvolutiveBEAlgebra.cap_eq_bCompl_cup_bCompl]
    rw [QuantumWajsbergAlgebra.le_iff_cap_eq x y, hcap y x, eq_comm,
      ← InvolutiveBEAlgebra.leQ_iff x y]
  · intro hord
    rw [BEAlgebra.isSupComm_iff]
    intro x y
    exact InvolutiveBEAlgebra.leQ_antisymm
      ((hord (cup x y) (cup y x)).1 (cup_le_cup_swap x y))
      ((hord (cup y x) (cup x y)).1 (cup_le_cup_swap y x))

/-- Every Wajsberg algebra canonically induces a quantum-Wajsberg algebra on the same carrier. -/
@[instance_reducible]
def wajsbergToQuantumWajsbergAlgebra (X : Type*) [WajsbergAlgebra X] :
    QuantumWajsbergAlgebra X :=
  WajsbergAlgebra.toQuantumWajsbergAlgebra X

@[simp]
theorem wajsbergToQuantumWajsbergAlgebra_one (X : Type*) [WajsbergAlgebra X] :
    @One.one X (wajsbergToQuantumWajsbergAlgebra X).toOne = WajsbergAlgebra.wOne :=
  rfl

@[simp]
theorem wajsbergToQuantumWajsbergAlgebra_zero (X : Type*) [WajsbergAlgebra X] :
    @Zero.zero X (wajsbergToQuantumWajsbergAlgebra X).toZero =
      WajsbergAlgebra.wNeg WajsbergAlgebra.wOne :=
  rfl

@[simp]
theorem wajsbergToQuantumWajsbergAlgebra_imp (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @BEAlgebra.imp X (wajsbergToQuantumWajsbergAlgebra X).toBEAlgebra x y =
      WajsbergAlgebra.wImp x y :=
  rfl

/-- Complementation in `wajsbergToQuantumWajsbergAlgebra` agrees with Wajsberg negation. -/
theorem wajsbergToQuantumWajsbergAlgebra_bCompl (X : Type*) [WajsbergAlgebra X] (x : X) :
    @BoundedBEAlgebra.bCompl X (wajsbergToQuantumWajsbergAlgebra X).toBoundedBEAlgebra x =
      WajsbergAlgebra.wNeg x :=
  WajsbergAlgebra.toQuantumWajsbergAlgebra_bCompl X x

/-- The BE order of `wajsbergToQuantumWajsbergAlgebra` agrees with Wajsberg order `wLe`. -/
theorem wajsbergToQuantumWajsbergAlgebra_le_iff (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @LE.le X (wajsbergToQuantumWajsbergAlgebra X).toLE x y ↔ WajsbergAlgebra.wLe x y :=
  Iff.rfl

/-- Every join-commutative BE algebra induces a BCK algebra with the same implication and top
element. -/
@[instance_reducible]
def supCommBEToBCKAlgebra (X : Type*) [BEAlgebra X] (h : BEAlgebra.IsSupComm X) :
    BCKAlgebra X :=
  @BEAlgebra.toBCKAlgebraOfIsSupComm X _ h

/-- Bundled equivalence between Wajsberg algebra structures and join-commutative bounded BE algebra
structures on `X`. -/
def wajsbergEquivSupCommBoundedBEAlgebra (X : Type*) :
    WajsbergAlgebra X ≃
      { A : BoundedBEAlgebra X // @BEAlgebra.IsSupComm X A.toBEAlgebra } :=
  WajsbergAlgebra.equivSupCommBoundedBEAlgebra X

@[simp]
theorem wajsbergEquivSupCommBoundedBEAlgebra_apply {X : Type*} (W : WajsbergAlgebra X) :
    wajsbergEquivSupCommBoundedBEAlgebra X W =
      ⟨(@WajsbergAlgebra.toInvolutiveBEAlgebra X W).toBoundedBEAlgebra,
        @WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra X W⟩ :=
  rfl

@[simp]
theorem wajsbergEquivSupCommBoundedBEAlgebra_symm_apply {X : Type*}
    (A : { A : BoundedBEAlgebra X // @BEAlgebra.IsSupComm X A.toBEAlgebra }) :
    (wajsbergEquivSupCommBoundedBEAlgebra X).symm A =
      @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X A.1 A.2 :=
  rfl

/-- Bundled equivalence between Wajsberg algebra structures and join-commutative bounded BCK
algebra structures on `X`. -/
def wajsbergEquivSupCommBoundedBCKAlgebra (X : Type*) :
    WajsbergAlgebra X ≃
      { A : BoundedBCKAlgebra X //
        @BEAlgebra.IsSupComm X (@BCKAlgebra.toBEAlgebra X A.toBCKAlgebra) } :=
  WajsbergAlgebra.equivSupCommBoundedBCKAlgebra X

@[simp]
theorem wajsbergEquivSupCommBoundedBCKAlgebra_apply {X : Type*} (W : WajsbergAlgebra X) :
    wajsbergEquivSupCommBoundedBCKAlgebra X W =
      ⟨@WajsbergAlgebra.toBoundedBCKAlgebra X W,
        @WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra X W⟩ :=
  rfl

@[simp]
theorem wajsbergEquivSupCommBoundedBCKAlgebra_symm_apply {X : Type*}
    (A : { A : BoundedBCKAlgebra X //
      @BEAlgebra.IsSupComm X (@BCKAlgebra.toBEAlgebra X A.toBCKAlgebra) }) :
    (wajsbergEquivSupCommBoundedBCKAlgebra X).symm A =
      @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X
        (@BoundedBCKAlgebra.toBoundedBEAlgebra X A.1) A.2 :=
  rfl

/-- Bundled equivalence between Wajsberg algebra structures and join-commutative quantum-Wajsberg
algebra structures on `X`. -/
def wajsbergEquivSupCommQuantumWajsbergAlgebra (X : Type*) :
    WajsbergAlgebra X ≃
      { A : QuantumWajsbergAlgebra X // @BEAlgebra.IsSupComm X A.toBEAlgebra } :=
  WajsbergAlgebra.equivSupCommQuantumWajsbergAlgebra X

@[simp]
theorem wajsbergEquivSupCommQuantumWajsbergAlgebra_apply {X : Type*} (W : WajsbergAlgebra X) :
    wajsbergEquivSupCommQuantumWajsbergAlgebra X W =
      ⟨@WajsbergAlgebra.toQuantumWajsbergAlgebra X W,
        @WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra X W⟩ :=
  rfl

@[simp]
theorem wajsbergEquivSupCommQuantumWajsbergAlgebra_symm_apply {X : Type*}
    (A : { A : QuantumWajsbergAlgebra X // @BEAlgebra.IsSupComm X A.toBEAlgebra }) :
    (wajsbergEquivSupCommQuantumWajsbergAlgebra X).symm A =
      @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X A.1.toBoundedBEAlgebra A.2 :=
  rfl

/-- A quantum-Wajsberg algebra arises from a Wajsberg algebra on the same carrier if and only if
the BE order $\le$ and the quantum order $\le_Q$ coincide. -/
theorem eq_toQuantumWajsbergAlgebra_iff_le_iff_leQ {X : Type*} (Q : QuantumWajsbergAlgebra X) :
    (∃ W : WajsbergAlgebra X, @WajsbergAlgebra.toQuantumWajsbergAlgebra X W = Q) ↔
      ∀ x y : X, @LE.le X Q.toLE x y ↔ @leQ X Q.toInvolutiveBEAlgebra x y := by
  constructor
  · rintro ⟨W, rfl⟩
    exact (@isSupComm_iff_le_iff_leQ X (@WajsbergAlgebra.toQuantumWajsbergAlgebra X W)).1
      (@WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra X W)
  · intro hord
    have hsup : @BEAlgebra.IsSupComm X Q.toBEAlgebra :=
      (@isSupComm_iff_le_iff_leQ X Q).2 hord
    refine ⟨(WajsbergAlgebra.equivSupCommQuantumWajsbergAlgebra X).symm ⟨Q, hsup⟩, ?_⟩
    exact congrArg Subtype.val
      ((WajsbergAlgebra.equivSupCommQuantumWajsbergAlgebra X).right_inv ⟨Q, hsup⟩)

end CommutativeQWAndWajsberg

end Papers.arxiv_2304_01845

end
