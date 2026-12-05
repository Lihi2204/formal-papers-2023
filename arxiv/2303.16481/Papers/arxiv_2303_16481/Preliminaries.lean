module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Quantum-Wajsberg
   algebras", arXiv:2303.16481, https://arxiv.org/abs/2303.16481. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_16481/README.md.
-/

public import Papers.arxiv_2303_16481.Defs

/-!
# Preliminary Results and Upstream Recalls (`arXiv:2303.16481`)

Paper-scoped 1-to-1 recalls inside `namespace Papers.arxiv_2303_16481` for the preliminary
propositions, remarks, lemmas, theorems, and structural equivalences in Sections 2–5 of Lavinia
Corina Ciungu, *Quantum-Wajsberg algebras* (`arXiv:2303.16481`,
`main.tex`) proved under standard Lean axioms in
`PaperLib.Logic.QuantumAlgebra` and `PaperLib.Algebra.MVAlgebra.Defs.Wajsberg`.
-/

public section

namespace Papers.arxiv_2303_16481

/-! ### Section 2: BCK, Wajsberg, Quantum-B, Supplement, and m-BE Recalls -/

section Sec2BCK
open BCKAlgebra
variable {X : Type*} [BCKAlgebra X]

/-- Prop. 2.2(1): right monotonicity of BCK implication. -/
theorem bck_imp_mono_right {x y : X} (h : x ≤ y) (z : X) :
    bckImp z x ≤ bckImp z y := bckImp_mono_right h z
/-- Prop. 2.2(1): left antitonicity of BCK implication. -/
theorem bck_imp_anti_left {x y : X} (h : x ≤ y) (z : X) :
    bckImp y z ≤ bckImp x z := bckImp_anti_left h z
/-- Prop. 2.2(2): $x \le y \to x$ in a BCK algebra. -/
theorem bck_le_imp (x y : X) : x ≤ bckImp y x := le_bckImp x y
/-- Prop. 2.2(3): exchange law $x \to (y \to z) = y \to (x \to z)$. -/
theorem bck_imp_left_comm (x y z : X) :
    bckImp x (bckImp y z) = bckImp y (bckImp x z) := bckImp_left_comm x y z
/-- Prop. 2.2(4): $((y \to x) \to x) \to x = y \to x$. -/
theorem bck_imp_imp_imp (x y : X) :
    bckImp (bckImp (bckImp y x) x) x = bckImp y x := bckImp_bckImp_bckImp x y
/-- Prop. 2.2(5): $z \le y \to x \iff y \le z \to x$. -/
theorem bck_le_imp_comm (x y z : X) : z ≤ bckImp y x ↔ y ≤ bckImp z x := le_bckImp_comm x y z

end Sec2BCK

section Sec2Wajsberg
open WajsbergAlgebra

/-- Def. 2.3 (`\label{pr-70}`, `(W5)`): $x \to x = 1$ in a Wajsberg algebra. -/
theorem wajsberg_imp_self {X : Type*} [WajsbergAlgebra X] (x : X) : wImp x x = wOne := wImp_self x
/-- Def. 2.3 (`\label{pr-70}`, `(W6)`): $x \to 1 = 1$ in a Wajsberg algebra. -/
theorem wajsberg_imp_one {X : Type*} [WajsbergAlgebra X] (x : X) : wImp x wOne = wOne := wImp_one x
/-- Def. 2.3 (`\label{pr-70}`, `(W7)`): exchange law in a Wajsberg algebra. -/
theorem wajsberg_imp_swap {X : Type*} [WajsbergAlgebra X] (x y z : X) :
    wImp x (wImp y z) = wImp y (wImp x z) := wImp_swap x y z
/-- Def. 2.3: term equivalence between Wajsberg and MV algebras. -/
def wajsberg_equiv_mv (X : Type*) : WajsbergAlgebra X ≃ MVAlgebra X := equivMVAlgebra X

end Sec2Wajsberg

section Sec2QuantumBSupplement
open SupplementAlgebra LeftMBEAlgebra InvolutiveLeftMBEAlgebra

/-- Def. 2.4: uniqueness of the unit element in a quantum-B algebra. -/
theorem quantumB_unit_unique {X : Type*} [QuantumBAlgebra X] {u₁ u₂ : X}
    (h₁ : QuantumBAlgebra.IsUnitElem u₁) (h₂ : QuantumBAlgebra.IsUnitElem u₂) : u₁ = u₂ :=
  QuantumBAlgebra.unit_unique h₁ h₂
/-- Def. 2.4: BCK algebras are commutative integral quantum-B algebras. -/
def bck_equiv_commIntegralQuantumB (X : Type*) :
    BCKAlgebra X ≃
      { A : IntegralQuantumBAlgebra X // @QuantumBAlgebra.IsCommutative X A.toQuantumBAlgebra } :=
  BCKAlgebra.equivCommIntegralQuantumBAlgebra X

/-- Rem. 2.7: Łukasiewicz axiom vs. commutativity of $\sqcap_S$. -/
theorem supplement_lukasiewicz_iff_sCap_comm {X : Type*} [SupplementAlgebra X] :
    (∀ x y : X,
      sOplus (sCompl (sOplus (sCompl x) y)) y = sOplus (sCompl (sOplus x (sCompl y))) x) ↔
      (∀ x y : X, sCap x y = sCap y x) := lukasiewicz_iff_sCap_comm
/-- Rem. 2.7: commutativity of $\sqcap_S$ iff commutativity of $\sqcup_S$. -/
theorem supplement_sCap_comm_iff_sCup_comm {X : Type*} [SupplementAlgebra X] :
    (∀ x y : X, sCap x y = sCap y x) ↔ (∀ x y : X, sCup x y = sCup y x) :=
  sCap_comm_iff_sCup_comm

/-- Rem. 2.11: De Morgan equivalence of `(p-qMV)` and `(s-qMV)`. -/
theorem involutiveLeftMBE_pqmv_iff_sqmv {X : Type*} [InvolutiveLeftMBEAlgebra X] :
    (∀ x y z : X,
      mOdot x (mCup (mCup (mCompl x) y) (mCup z (mCompl x))) = mCup (mOdot x y) (mOdot x z)) ↔
      (∀ x y z : X,
        mOplus x (mCap (mCap (mCompl x) y) (mCap z (mCompl x))) = mCap (mOplus x y) (mOplus x z)) :=
  pqmv_iff_sqmv
/-- Rem. 2.11: term equivalence of left- and right-quantum-MV algebras. -/
def leftQMV_equiv_rightQMV (X : Type*) : LeftQuantumMVAlgebra X ≃ RightQuantumMVAlgebra X :=
  LeftQuantumMVAlgebra.equivRightQuantumMVAlgebra X

end Sec2QuantumBSupplement

/-! ### Section 3: BE, Involutive BE, and Quantum-Wajsberg Algebra Recalls -/

section Sec3BE
open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

/-- Sec. 3 (lines 362–364): BCK algebras as BE algebras satisfying prefixing and antisymmetry. -/
def bck_equiv_beSubtype (X : Type*) :
    BCKAlgebra X ≃
      { A : BEAlgebra X //
        (∀ x y z : X,
          @BEAlgebra.imp X A (@BEAlgebra.imp X A x y)
            (@BEAlgebra.imp X A (@BEAlgebra.imp X A y z) (@BEAlgebra.imp X A x z)) =
            @One.one X A.toOne) ∧
          ∀ ⦃x y : X⦄, @LE.le X A.toLE x y → @LE.le X A.toLE y x → x = y } :=
  BCKAlgebra.equivBEAlgebraSubtype X
/-- Rem. 3.1: equivalence of involutive BE and involutive left-m-BE algebras. -/
def involutiveBE_equiv_involutiveLeftMBE (X : Type*) :
    InvolutiveBEAlgebra X ≃ InvolutiveLeftMBEAlgebra X :=
  equivInvolutiveLeftMBEAlgebra X

/-- Lemma 3.2(1): $x \to (y \to x) = 1$ in a BE algebra. -/
theorem be_imp_imp_self {X : Type*} [BEAlgebra X] (x y : X) : imp x (imp y x) = 1 :=
    imp_imp_self x y
/-- Lemma 3.2(2): $x \le x \vee y$ in a BE algebra. -/
theorem be_le_cup {X : Type*} [BEAlgebra X] (x y : X) : x ≤ cup x y := le_cup x y
/-- Lemma 3.2(3): $x \to y^* = y \to x^*$ in a bounded BE algebra. -/
theorem boundedBE_imp_bCompl_comm {X : Type*} [BoundedBEAlgebra X] (x y : X) :
    imp x (bCompl y) = imp y (bCompl x) := imp_bCompl_comm x y
/-- Lemma 3.2(4): $x \le x^{**}$ in a bounded BE algebra. -/
theorem boundedBE_le_bCompl_bCompl {X : Type*} [BoundedBEAlgebra X] (x : X) :
    x ≤ bCompl (bCompl x) := le_bCompl_bCompl x

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- Lemma 3.2(5): $x^* \to y = y^* \to x$ in an involutive BE algebra. -/
theorem involutiveBE_bCompl_imp_comm (x y : X) : imp (bCompl x) y = imp (bCompl y) x :=
  bCompl_imp_comm x y
/-- Lemma 3.2(6): $x^* \to y^* = y \to x$ in an involutive BE algebra. -/
theorem involutiveBE_bCompl_imp_bCompl (x y : X) : imp (bCompl x) (bCompl y) = imp y x :=
  bCompl_imp_bCompl x y

/-- Prop. 3.3(1): $x \le_Q y$ implies $x = y \wedge x$ and $y = x \vee y$. -/
theorem involutiveBE_leQ_imp_cap_comm_and_cup {x y : X} (h : leQ x y) :
    x = cap y x ∧ y = cup x y := leQ_imp_cap_comm_and_cup h
/-- Prop. 3.3(2): reflexivity of $\le_Q$. -/
theorem involutiveBE_leQ_refl (x : X) : leQ x x := leQ_refl x
/-- Prop. 3.3(2): antisymmetry of $\le_Q$. -/
theorem involutiveBE_leQ_antisymm {x y : X} (hxy : leQ x y) (hyx : leQ y x) :
    x = y := leQ_antisymm hxy hyx
/-- Prop. 3.3(3): De Morgan identity $x \vee y = (x^* \wedge y^*)^*$. -/
theorem involutiveBE_cup_eq_bCompl_cap_bCompl (x y : X) :
    cup x y = bCompl (cap (bCompl x) (bCompl y)) := cup_eq_bCompl_cap_bCompl x y
/-- Prop. 3.3(4): $x \le_Q y$ implies $x \le y$. -/
theorem involutiveBE_le_of_leQ {x y : X} (h : leQ x y) : x ≤ y := le_of_leQ h
/-- Prop. 3.3(5): $0 \le_Q x$ in an involutive BE algebra. -/
theorem involutiveBE_zero_leQ (x : X) : leQ 0 x := zero_leQ x
/-- Prop. 3.3(5): $x \le_Q 1$ in an involutive BE algebra. -/
theorem involutiveBE_leQ_one (x : X) : leQ x 1 := leQ_one x
/-- Prop. 3.3(6): $0 \wedge x = 0$. -/
theorem involutiveBE_zero_cap (x : X) : cap 0 x = 0 := zero_cap x
/-- Prop. 3.3(6): $x \wedge 0 = 0$. -/
theorem involutiveBE_cap_zero (x : X) : cap x 0 = 0 := cap_zero x
/-- Prop. 3.3(6): $1 \wedge x = x$. -/
theorem involutiveBE_one_cap (x : X) : cap 1 x = x := one_cap x
/-- Prop. 3.3(6): $x \wedge 1 = x$. -/
theorem involutiveBE_cap_one (x : X) : cap x 1 = x := cap_one x
/-- Prop. 3.3(7): $x \wedge (y \wedge x) = y \wedge x$. -/
theorem involutiveBE_cap_cap_right (x y : X) : cap x (cap y x) = cap y x := cap_cap_right x y
/-- Prop. 3.3(7): $x \wedge (x \wedge y) = x \wedge y$. -/
theorem involutiveBE_cap_cap_left (x y : X) : cap x (cap x y) = cap x y := cap_cap_left x y

/-- Prop. 3.4(1): $(x \wedge y) \to z = (y \to x) \to (y \to z)$. -/
theorem involutiveBE_cap_imp (x y z : X) : imp (cap x y) z = imp (imp y x) (imp y z) :=
  cap_imp x y z
/-- Prop. 3.4(2): $z \to (x \vee y) = (x \to y) \to (z \to y)$. -/
theorem involutiveBE_imp_cup (x y z : X) : imp z (cup x y) = imp (imp x y) (imp z y) :=
  imp_cup x y z
/-- Prop. 3.4(3): $x \wedge y \le x$. -/
theorem involutiveBE_cap_le_left (x y : X) : cap x y ≤ x := cap_le_left x y
/-- Prop. 3.4(3): $x \wedge y \le y$. -/
theorem involutiveBE_cap_le_right (x y : X) : cap x y ≤ y := cap_le_right x y
/-- Prop. 3.4(3): $x \le x \vee y$. -/
theorem involutiveBE_le_cup_left (x y : X) : x ≤ cup x y := le_cup_left x y
/-- Prop. 3.4(3): $y \le x \vee y$. -/
theorem involutiveBE_le_cup_right (x y : X) : y ≤ cup x y := le_cup_right x y
/-- Prop. 3.4(4): self-distributivity implies commutativity of $\wedge$. -/
theorem involutiveBE_cap_comm_of_isSelfDistributive (h : IsSelfDistributive X) (x y : X) :
    cap x y = cap y x := cap_comm_of_isSelfDistributive h x y
/-- Prop. 3.4(4): self-distributivity implies commutativity of $\vee$. -/
theorem involutiveBE_cup_comm_of_isSelfDistributive (h : IsSelfDistributive X) (x y : X) :
    cup x y = cup y x := cup_comm_of_isSelfDistributive h x y

end Sec3BE

section Sec3QW
open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

/-- Prop. 3.7: every quantum-Wajsberg algebra satisfies `(QW1)`. -/
theorem qw_satisfiesQW1 {X : Type*} [QuantumWajsbergAlgebra X] : SatisfiesQW1 X := satisfiesQW1
/-- Cor. 3.9: every quantum-Wajsberg algebra satisfies `(QW2)`. -/
theorem qw_satisfiesQW2 {X : Type*} [QuantumWajsbergAlgebra X] : SatisfiesQW2 X := satisfiesQW2
/-- Thm. 3.10: `(QW)` is equivalent to `(QW1)` and `(QW2)`. -/
theorem involutiveBE_qw_iff_qw1_and_qw2 {X : Type*} [InvolutiveBEAlgebra X] :
    (∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)) ↔
      SatisfiesQW1 X ∧ SatisfiesQW2 X := qw_iff_satisfiesQW1_and_satisfiesQW2

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- Prop. 3.11(1): $x \to (y \wedge x) = x \to y$. -/
theorem qw_imp_cap_right (x y : X) : imp x (cap y x) = imp x y := imp_cap_right x y
/-- Prop. 3.11(2): $x \le_Q x^* \to y$. -/
theorem qw_leQ_bCompl_imp (x y : X) : leQ x (imp (bCompl x) y) := leQ_bCompl_imp x y
/-- Prop. 3.11(2): $x \le_Q y \to x$. -/
theorem qw_leQ_imp (x y : X) : leQ x (imp y x) := leQ_imp x y
/-- Prop. 3.11(3): $x \to y = 0 \iff x = 1 \wedge y = 0$. -/
theorem qw_imp_eq_zero_iff (x y : X) : imp x y = 0 ↔ x = 1 ∧ y = 0 := imp_eq_zero_iff x y
/-- Prop. 3.11(4): $(x \to y)^* \wedge x = (x \to y)^*$. -/
theorem qw_bCompl_imp_cap_left (x y : X) :
    cap (bCompl (imp x y)) x = bCompl (imp x y) := bCompl_imp_cap_left x y
/-- Prop. 3.11(5): $(x \wedge y) \wedge y = x \wedge y$. -/
theorem qw_cap_cap_self (x y : X) : cap (cap x y) y = cap x y := cap_cap_self x y
/-- Prop. 3.11(6): $x \wedge y \le_Q y$. -/
theorem qw_cap_leQ_right (x y : X) : leQ (cap x y) y := cap_leQ_right x y
/-- Prop. 3.11(6): $y \le_Q x \vee y$. -/
theorem qw_right_leQ_cup (x y : X) : leQ y (cup x y) := right_leQ_cup x y
/-- Prop. 3.11(7): $x \vee (y \wedge x) = x$. -/
theorem qw_cup_cap_left (x y : X) : cup x (cap y x) = x := cup_cap_left x y
/-- Prop. 3.11(8): $x \wedge (y \vee x) = x$. -/
theorem qw_cap_cup_left (x y : X) : cap x (cup y x) = x := cap_cup_left x y
/-- Prop. 3.11(9): $(x \to y) \to (y \wedge x) = x$. -/
theorem qw_imp_imp_cap (x y : X) : imp (imp x y) (cap y x) = x := imp_imp_cap x y
/-- Prop. 3.11(10): $(x \vee y) \to y = x \to y = (y \vee x) \to y$. -/
theorem qw_cup_imp_right (x y : X) :
    imp (cup x y) y = imp x y ∧ imp (cup y x) y = imp x y := cup_imp_right x y
/-- Prop. 3.11(11): $(x \vee y) \vee y = x \vee y$. -/
theorem qw_cup_cup_self (x y : X) : cup (cup x y) y = cup x y := cup_cup_self x y
/-- Prop. 3.11(12): $x \le y \iff y \wedge x = x$. -/
theorem qw_le_iff_cap_eq (x y : X) : x ≤ y ↔ cap y x = x := le_iff_cap_eq x y

/-- Prop. 3.12(1): $x \le_Q y$ implies $y = y \vee x$. -/
theorem qw_cup_eq_left_of_leQ {x y : X} (h : leQ x y) : y = cup y x := cup_eq_left_of_leQ h
/-- Prop. 3.12(2): $x \le_Q y$ implies $y^* \le_Q x^*$. -/
theorem qw_bCompl_leQ_bCompl {x y : X} (h : leQ x y) : leQ (bCompl y) (bCompl x) :=
  bCompl_leQ_bCompl h
/-- Prop. 3.12(3): $x \le_Q y$ implies $y \to z \le_Q x \to z$. -/
theorem qw_imp_leQ_imp_of_leQ_left {x y : X} (h : leQ x y) (z : X) :
    leQ (imp y z) (imp x z) := imp_leQ_imp_of_leQ_left h z
/-- Prop. 3.12(4): $x \le_Q y$ implies $z \to x \le_Q z \to y$. -/
theorem qw_imp_leQ_imp_of_leQ_right {x y : X} (h : leQ x y) (z : X) :
    leQ (imp z x) (imp z y) := imp_leQ_imp_of_leQ_right h z
/-- Prop. 3.12(5): $x \le_Q y$ implies $x \wedge z \le_Q y \wedge z$. -/
theorem qw_cap_leQ_cap_right {x y : X} (h : leQ x y) (z : X) :
    leQ (cap x z) (cap y z) := cap_leQ_cap_right h z
/-- Prop. 3.12(6): $x \le_Q y$ implies $x \vee z \le_Q y \vee z$. -/
theorem qw_cup_leQ_cup_right {x y : X} (h : leQ x y) (z : X) :
    leQ (cup x z) (cup y z) := cup_leQ_cup_right h z

/-- Prop. 3.13(1): $(x\wedge y)\wedge(y\wedge z) = (x\wedge y)\wedge z$. -/
theorem qw_cap_cap_cap (x y z : X) : cap (cap x y) (cap y z) = cap (cap x y) z := cap_cap_cap x y z
/-- Prop. 3.13(2): transitivity of $\le_Q$. -/
theorem qw_leQ_trans {x y z : X} (hxy : leQ x y) (hyz : leQ y z) : leQ x z := leQ_trans hxy hyz
/-- Prop. 3.13(3): $x \vee y \le_Q x^* \to y$. -/
theorem qw_cup_leQ_bCompl_imp (x y : X) :
    leQ (cup x y) (imp (bCompl x) y) := cup_leQ_bCompl_imp x y
/-- Prop. 3.13(4): $(x^* \to y)^* \to (x \to y^*)^* = x^* \to y$. -/
theorem qw_bCompl_bCompl_imp_imp (x y : X) :
    imp (bCompl (imp (bCompl x) y)) (bCompl (imp x (bCompl y))) = imp (bCompl x) y :=
  bCompl_bCompl_imp_imp x y
/-- Prop. 3.13(5): $(x \to y)^* \to (y \to x)^* = x \to y$. -/
theorem qw_bCompl_imp_imp_bCompl (x y : X) :
    imp (bCompl (imp x y)) (bCompl (imp y x)) = imp x y := bCompl_imp_imp_bCompl x y
/-- Prop. 3.13(6): $(y \to x) \to (x \to y) = x \to y$. -/
theorem qw_imp_imp_swap (x y : X) : imp (imp y x) (imp x y) = imp x y := imp_imp_swap x y
/-- Prop. 3.13(7): $(x \to y) \vee (y \to x) = 1$. -/
theorem qw_imp_cup_imp (x y : X) : cup (imp x y) (imp y x) = 1 := imp_cup_imp x y
/-- Prop. 3.13(8): $(z \wedge x) \to (y \wedge x) = (z \wedge x) \to y$. -/
theorem qw_cap_imp_cap (x y z : X) : imp (cap z x) (cap y x) = imp (cap z x) y := cap_imp_cap x y z
/-- Cor. 3.14: $\le_Q$ is a partial order on a quantum-Wajsberg algebra. -/
@[instance_reducible] def qw_leQPartialOrder : PartialOrder X := leQPartialOrder

end Sec3QW

/-! ### Sections 4 & 5: Wajsberg, Quantum-MV, and Orthomodular Recalls -/

section Sec4And5

/-- Rem. 4.2: every $\vee$-commutative BE algebra is a BCK algebra. -/
@[instance_reducible] def be_toBCK_of_isSupComm {X : Type*} [BEAlgebra X]
    (h : BEAlgebra.IsSupComm X) : BCKAlgebra X := BEAlgebra.toBCKAlgebraOfIsSupComm h
/-- Rem. 4.2: every $\vee$-commutative bounded BE algebra is involutive. -/
@[instance_reducible] def boundedBE_toInvolutiveBE_of_isSupComm {X : Type*} [BoundedBEAlgebra X]
    (h : BEAlgebra.IsSupComm X) : InvolutiveBEAlgebra X :=
  BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm h
/-- Rem. 4.2: Wajsberg algebras vs. $\vee$-commutative involutive BE. -/
def wajsberg_equiv_supCommInvolutiveBE (X : Type*) :
    WajsbergAlgebra X ≃ { A : InvolutiveBEAlgebra X // @BEAlgebra.IsSupComm X A.toBEAlgebra } :=
  WajsbergAlgebra.equivSupCommInvolutiveBEAlgebra X
/-- Rem. 4.2: Wajsberg algebras vs. $\vee$-commutative bounded BE. -/
def wajsberg_equiv_supCommBoundedBE (X : Type*) :
    WajsbergAlgebra X ≃ { A : BoundedBEAlgebra X // @BEAlgebra.IsSupComm X A.toBEAlgebra } :=
  WajsbergAlgebra.equivSupCommBoundedBEAlgebra X
/-- Rem. 4.2: Wajsberg algebras vs. $\vee$-commutative bounded BCK. -/
def wajsberg_equiv_supCommBoundedBCK (X : Type*) :
    WajsbergAlgebra X ≃
      { A : BoundedBCKAlgebra X //
        @BEAlgebra.IsSupComm X (@BCKAlgebra.toBEAlgebra X A.toBCKAlgebra) } :=
  WajsbergAlgebra.equivSupCommBoundedBCKAlgebra X
/-- Rem. 4.2: Wajsberg algebras vs. $\vee$-commutative quantum-Wajsberg. -/
def wajsberg_equiv_supCommQW (X : Type*) :
    WajsbergAlgebra X ≃
      { A : QuantumWajsbergAlgebra X // @BEAlgebra.IsSupComm X A.toBEAlgebra } :=
  WajsbergAlgebra.equivSupCommQuantumWajsbergAlgebra X
/-- Rem. 4.2: self-distributive involutive BE algebras are Wajsberg. -/
@[instance_reducible] def involutiveBE_toWajsberg_of_isSelfDistributive {X : Type*}
    [InvolutiveBEAlgebra X] (h : BEAlgebra.IsSelfDistributive X) : WajsbergAlgebra X :=
  InvolutiveBEAlgebra.toWajsbergAlgebraOfIsSelfDistributive h
/-- Prop. 4.9: every Wajsberg algebra is a quantum-Wajsberg algebra. -/
@[instance_reducible] def wajsberg_toQW (X : Type*) [WajsbergAlgebra X] :
    QuantumWajsbergAlgebra X := WajsbergAlgebra.toQuantumWajsbergAlgebra X
/-- Thm. 5.1: equivalence of quantum-Wajsberg and left-quantum-MV algebras. -/
def qw_equiv_leftQMV (X : Type*) : QuantumWajsbergAlgebra X ≃ LeftQuantumMVAlgebra X :=
  QuantumWajsbergAlgebra.equivLeftQuantumMVAlgebra X
/-- Rems. 5.3: every left-MV algebra is a left-quantum-MV algebra. -/
@[instance_reducible] def leftMV_toLeftQMV {X : Type*} [LeftMVAlgebra X] :
    LeftQuantumMVAlgebra X := LeftMVAlgebra.toLeftQuantumMVAlgebra
/-- Rems. 5.3: orthomodular lattices yield left-quantum-MV algebras. -/
@[instance_reducible] def orthomodular_toLeftQMV (L : Type*) [ComplOrthomodularLattice L] :
    LeftQuantumMVAlgebra L := ComplOrthomodularLattice.toLeftQuantumMVAlgebra L
/-- Rems. 5.3: orthomodular lattices yield right-quantum-MV algebras. -/
@[instance_reducible] def orthomodular_toRightQMV (L : Type*) [ComplOrthomodularLattice L] :
    RightQuantumMVAlgebra L := ComplOrthomodularLattice.toRightQuantumMVAlgebra L
/-- Rems. 5.3: orthomodular lattices yield quantum-Wajsberg algebras. -/
@[instance_reducible] def orthomodular_toQW (L : Type*) [ComplOrthomodularLattice L] :
    QuantumWajsbergAlgebra L := ComplOrthomodularLattice.toQuantumWajsbergAlgebra L
/-- Rems. 5.3: infinite orthomodular QMV/QW algebras that are not MV. -/
theorem exists_infinite_qmv_and_qw_not_mv :
    ∃ (X : Type) (_ : Infinite X) (R : RightQuantumMVAlgebra X) (L : LeftQuantumMVAlgebra X)
      (Q : QuantumWajsbergAlgebra X),
      R = L.toRightQuantumMVAlgebra ∧
      Q = L.toQuantumWajsbergAlgebra ∧
      (¬ ∃ M : RightMVAlgebra X, M.toSupplementAlgebra = R.toSupplementAlgebra) ∧
      (¬ ∃ M : LeftMVAlgebra X, M.toInvolutiveLeftMBEAlgebra = L.toInvolutiveLeftMBEAlgebra) ∧
      ¬ @BEAlgebra.IsSupComm X Q.toBEAlgebra :=
  ClosedSubmodule.exists_infinite_quantumMV_and_quantumWajsberg_not_mv
/-- Rems. 5.3: closed subspaces of $\mathbb{R}^2$ form no Wajsberg algebra. -/
theorem not_exists_wajsberg_euclideanFin2 :
    ¬ ∃ W : WajsbergAlgebra (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))),
      @WajsbergAlgebra.toQuantumWajsbergAlgebra _ W =
        ComplOrthomodularLattice.toQuantumWajsbergAlgebra _ :=
  ClosedSubmodule.not_exists_wajsbergAlgebra_euclideanFin2

end Sec4And5

end Papers.arxiv_2303_16481

end
