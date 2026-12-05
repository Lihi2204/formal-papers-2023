module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Quantum-Wajsberg
   algebras", arXiv:2303.16481, https://arxiv.org/abs/2303.16481. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_16481/README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.BCKAlgebra
public import PaperLib.Logic.QuantumAlgebra.QuantumMVAlgebra
public import PaperLib.Logic.QuantumAlgebra.QuantumWajsberg
public import PaperLib.Logic.QuantumAlgebra.WajsbergEquivalence

/-!
# Core Definitions and Carrier Recalls (`arXiv:2303.16481`)

Paper-scoped canonical carrier recalls and definitions inside `namespace Papers.arxiv_2303_16481`
for Lavinia Corina Ciungu, *Quantum-Wajsberg algebras* (`arXiv:2303.16481`,
`main.tex`).
-/

public section

namespace Papers.arxiv_2303_16481

/-! ### Section 2 & 3 Canonical Carrier Recalls -/

/-- Def. 2.1: left-BCK algebra $(X, \to, 1)$. -/
abbrev LeftBCKAlgebra (X : Type*) := BCKAlgebra X
/-- Bounded left-BCK algebra $(X, \to, 0, 1)$. -/
abbrev BoundedLeftBCKAlgebra (X : Type*) := BoundedBCKAlgebra X
/-- Def. 2.3: left-Wajsberg algebra $(X, \to, ^*, 1)$. -/
abbrev LeftWajsbergAlgebra (X : Type*) := WajsbergAlgebra X
/-- Def. 2.4: quantum-B algebra $(X, \le, \to, \rightsquigarrow)$. -/
abbrev QuantumBAlg (X : Type*) := QuantumBAlgebra X
/-- Def. 2.4: integral quantum-B algebra. -/
abbrev IntegralQuantumBAlg (X : Type*) := IntegralQuantumBAlgebra X
/-- Def. 2.5: Gudder supplement algebra (S-algebra). -/
abbrev SAlgebra (X : Type*) := SupplementAlgebra X
/-- Def. 2.6: right-MV algebra. -/
abbrev RightMVAlg (X : Type*) := RightMVAlgebra X
/-- Def. 2.8: right-quantum-MV algebra. -/
abbrev RightQMVAlg (X : Type*) := RightQuantumMVAlgebra X
/-- Def. 2.9: left-m-BE algebra $(X, \odot, ^*, 1)$. -/
abbrev LeftMBEAlg (X : Type*) := LeftMBEAlgebra X
/-- Def. 2.9: involutive left-m-BE algebra. -/
abbrev InvolutiveLeftMBEAlg (X : Type*) := InvolutiveLeftMBEAlgebra X
/-- Def. 2.10: left-quantum-MV algebra. -/
abbrev LeftQMVAlg (X : Type*) := LeftQuantumMVAlgebra X
/-- Rem. 2.11: right-m-BE algebra. -/
abbrev RightMBEAlg (X : Type*) := RightMBEAlgebra X
/-- Rem. 2.11: involutive right-m-BE algebra. -/
abbrev InvolutiveRightMBEAlg (X : Type*) := InvolutiveRightMBEAlgebra X
/-- Rems. 2.12: left-MV algebra. -/
abbrev LeftMVAlg (X : Type*) := LeftMVAlgebra X
/-- Sec. 3 (lines 353–365): left-BE algebra $(X, \to, 1)$. -/
abbrev LeftBEAlg (X : Type*) := BEAlgebra X
/-- Sec. 3 (lines 359–360): bounded left-BE algebra $(X, \to, 0, 1)$. -/
abbrev BoundedLeftBEAlg (X : Type*) := BoundedBEAlgebra X
/-- Sec. 3 (line 361): involutive left-BE algebra. -/
abbrev InvolutiveLeftBEAlg (X : Type*) := InvolutiveBEAlgebra X
/-- Def. 3.6: left-quantum-Wajsberg algebra. -/
abbrev QWAlg (X : Type*) := QuantumWajsbergAlgebra X
/-- Def. 4.1: $\vee$-commutativity of a BE algebra. -/
abbrev IsJoinComm (X : Type*) [BEAlgebra X] : Prop := BEAlgebra.IsSupComm X
/-- Sec. 3 (line 453): self-distributivity of a BE algebra. -/
abbrev IsSelfDistrib (X : Type*) [BEAlgebra X] : Prop := BEAlgebra.IsSelfDistributive X

/-! ### Derived Operations on Wajsberg Algebras (Section 4) -/

section WajsbergOps
open WajsbergAlgebra
variable {X : Type*} [WajsbergAlgebra X]

/-- Derived join $x \vee y := (x \to y) \to y$ in a Wajsberg algebra. -/
def wSup (x y : X) : X := wImp (wImp x y) y
theorem wSup_def (x y : X) : wSup x y = wImp (wImp x y) y := by rfl

/-- Derived meet $x \wedge y := \neg((\neg x \to \neg y) \to \neg y)$ in a Wajsberg algebra. -/
def wInf (x y : X) : X := wNeg (wImp (wImp (wNeg x) (wNeg y)) (wNeg y))
theorem wInf_def (x y : X) :
    wInf x y = wNeg (wImp (wImp (wNeg x) (wNeg y)) (wNeg y)) := by rfl

/-- Quantum order relation $x \le_Q y \iff x = x \wedge y$ on a Wajsberg algebra. -/
def wLeQ (x y : X) : Prop := x = wInf x y
theorem wLeQ_def (x y : X) : wLeQ x y = (x = wInf x y) := by rfl
@[simp, grind =] theorem wLeQ_iff {x y : X} : wLeQ x y ↔ x = wInf x y := by rfl

end WajsbergOps

/-! ### Antisymmetry and Multiplicative Axiom Predicates (Section 5) -/

section Predicates
open LeftMBEAlgebra InvolutiveLeftMBEAlgebra

/-- Antisymmetry `(An)` on the BE preorder: $x \to y = 1$ and $y \to x = 1$ imply $x = y$. -/
def IsAntisymmLE (X : Type*) [BEAlgebra X] : Prop :=
  ∀ x y : X, BEAlgebra.imp x y = 1 → BEAlgebra.imp y x = 1 → x = y
theorem isAntisymmLE_def (X : Type*) [BEAlgebra X] :
    IsAntisymmLE X = ∀ x y : X, BEAlgebra.imp x y = 1 → BEAlgebra.imp y x = 1 → x = y := by rfl
@[simp, grind =] theorem isAntisymmLE_iff {X : Type*} [BEAlgebra X] :
    IsAntisymmLE X ↔ ∀ x y : X, BEAlgebra.imp x y = 1 → BEAlgebra.imp y x = 1 → x = y := by rfl

/-- Multiplicative condition `(Pmv)`: $x \odot (x^* \sqcup_m y) = x \odot y$. -/
def SatisfiesPmv (X : Type*) [InvolutiveLeftMBEAlgebra X] : Prop :=
  ∀ x y : X, mOdot x (mCup (mCompl x) y) = mOdot x y
theorem satisfiesPmv_def (X : Type*) [InvolutiveLeftMBEAlgebra X] :
    SatisfiesPmv X = ∀ x y : X, mOdot x (mCup (mCompl x) y) = mOdot x y := by rfl
@[simp, grind =] theorem satisfiesPmv_iff {X : Type*} [InvolutiveLeftMBEAlgebra X] :
    SatisfiesPmv X ↔ ∀ x y : X, mOdot x (mCup (mCompl x) y) = mOdot x y := by rfl

/-- Multiplicative condition `(Pq)`:
$x \odot (y \sqcup_m (z \sqcup_m x^*)) = (x \odot y) \sqcup_m (x \odot z)$. -/
def SatisfiesPq (X : Type*) [InvolutiveLeftMBEAlgebra X] : Prop :=
  ∀ x y z : X, mOdot x (mCup y (mCup z (mCompl x))) = mCup (mOdot x y) (mOdot x z)
theorem satisfiesPq_def (X : Type*) [InvolutiveLeftMBEAlgebra X] :
    SatisfiesPq X =
      ∀ x y z : X, mOdot x (mCup y (mCup z (mCompl x))) = mCup (mOdot x y) (mOdot x z) := by rfl
@[simp, grind =] theorem satisfiesPq_iff {X : Type*} [InvolutiveLeftMBEAlgebra X] :
    SatisfiesPq X ↔
      ∀ x y z : X, mOdot x (mCup y (mCup z (mCompl x))) = mCup (mOdot x y) (mOdot x z) := by rfl

/-- Orthomodular condition `(Pom)`: $(x \odot y) \oplus ((x \odot y)^* \odot x) = x$. -/
def SatisfiesPom (X : Type*) [InvolutiveLeftMBEAlgebra X] : Prop :=
  ∀ x y : X, mOplus (mOdot x y) (mOdot (mCompl (mOdot x y)) x) = x
theorem satisfiesPom_def (X : Type*) [InvolutiveLeftMBEAlgebra X] :
    SatisfiesPom X = ∀ x y : X, mOplus (mOdot x y) (mOdot (mCompl (mOdot x y)) x) = x := by rfl
@[simp, grind =] theorem satisfiesPom_iff {X : Type*} [InvolutiveLeftMBEAlgebra X] :
    SatisfiesPom X ↔ ∀ x y : X, mOplus (mOdot x y) (mOdot (mCompl (mOdot x y)) x) = x := by rfl

/-- Implicative-orthomodular condition `(OM)`: $x \sqcap_m (y \to x) = x$. -/
def SatisfiesOM (X : Type*) [A : InvolutiveLeftMBEAlgebra X] : Prop :=
  ∀ x y : X, mCap x (@BEAlgebra.imp X A.toInvolutiveBEAlgebra.toBEAlgebra y x) = x
theorem satisfiesOM_def (X : Type*) [A : InvolutiveLeftMBEAlgebra X] :
    SatisfiesOM X =
      ∀ x y : X, mCap x (@BEAlgebra.imp X A.toInvolutiveBEAlgebra.toBEAlgebra y x) = x := by rfl
@[simp, grind =] theorem satisfiesOM_iff {X : Type*} [A : InvolutiveLeftMBEAlgebra X] :
    SatisfiesOM X ↔
      ∀ x y : X, mCap x (@BEAlgebra.imp X A.toInvolutiveBEAlgebra.toBEAlgebra y x) = x := by rfl

/-- Multiplicative antisymmetry `(m-An)`: $x \odot y^* = 0$ and $y \odot x^* = 0$ imply $x = y$. -/
def SatisfiesMAn (X : Type*) [InvolutiveLeftMBEAlgebra X] : Prop :=
  ∀ x y : X, mOdot x (mCompl y) = 0 → mOdot y (mCompl x) = 0 → x = y
theorem satisfiesMAn_def (X : Type*) [InvolutiveLeftMBEAlgebra X] :
    SatisfiesMAn X =
      ∀ x y : X, mOdot x (mCompl y) = 0 → mOdot y (mCompl x) = 0 → x = y := by rfl
@[simp, grind =] theorem satisfiesMAn_iff {X : Type*} [InvolutiveLeftMBEAlgebra X] :
    SatisfiesMAn X ↔
      ∀ x y : X, mOdot x (mCompl y) = 0 → mOdot y (mCompl x) = 0 → x = y := by rfl

/-- Commutativity of `mCap`: $x \sqcap_m y = y \sqcap_m x$. -/
def IsMCapComm (X : Type*) [InvolutiveLeftMBEAlgebra X] : Prop :=
  ∀ x y : X, mCap x y = mCap y x
theorem isMCapComm_def (X : Type*) [InvolutiveLeftMBEAlgebra X] :
    IsMCapComm X = ∀ x y : X, mCap x y = mCap y x := by rfl
@[simp, grind =] theorem isMCapComm_iff {X : Type*} [InvolutiveLeftMBEAlgebra X] :
    IsMCapComm X ↔ ∀ x y : X, mCap x y = mCap y x := by rfl

end Predicates

/-! ### Ideals, p-Ideals, Filters, and First Meanders (Section 6) -/

namespace QMV
open LeftMBEAlgebra InvolutiveLeftMBEAlgebra
variable {X : Type*} [LeftQuantumMVAlgebra X]

/-- Ideal (q-ideal) in a left-quantum-MV algebra. -/
def IsIdeal (I : Set X) : Prop :=
  I.Nonempty ∧ (∀ ⦃x : X⦄, x ∈ I → ∀ y : X, mOdot x y ∈ I) ∧
    (∀ ⦃x y : X⦄, x ∈ I → y ∈ I → mOplus x y ∈ I)
theorem isIdeal_def (I : Set X) :
    IsIdeal I = (I.Nonempty ∧ (∀ ⦃x : X⦄, x ∈ I → ∀ y : X, mOdot x y ∈ I) ∧
      (∀ ⦃x y : X⦄, x ∈ I → y ∈ I → mOplus x y ∈ I)) := by rfl
@[simp, grind =] theorem isIdeal_iff {I : Set X} :
    IsIdeal I ↔ I.Nonempty ∧ (∀ ⦃x : X⦄, x ∈ I → ∀ y : X, mOdot x y ∈ I) ∧
      (∀ ⦃x y : X⦄, x ∈ I → y ∈ I → mOplus x y ∈ I) := by rfl

/-- p-ideal in a left-quantum-MV algebra. -/
def IsPIdeal (I : Set X) : Prop := IsIdeal I ∧ ∀ ⦃x : X⦄, x ∈ I → ∀ y : X, mCap x y ∈ I
theorem isPIdeal_def (I : Set X) :
    IsPIdeal I = (IsIdeal I ∧ ∀ ⦃x : X⦄, x ∈ I → ∀ y : X, mCap x y ∈ I) := by rfl
@[simp, grind =] theorem isPIdeal_iff {I : Set X} :
    IsPIdeal I ↔ IsIdeal I ∧ ∀ ⦃x : X⦄, x ∈ I → ∀ y : X, mCap x y ∈ I := by rfl

/-- Filter in a left-quantum-MV algebra. -/
def IsFilter (F : Set X) : Prop :=
  (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → mOdot x y ∈ F) ∧ (∀ ⦃x y : X⦄, x ∈ F → leMM x y → y ∈ F)
theorem isFilter_def (F : Set X) :
    IsFilter F = ((∀ ⦃x y : X⦄, x ∈ F → y ∈ F → mOdot x y ∈ F) ∧
      (∀ ⦃x y : X⦄, x ∈ F → leMM x y → y ∈ F)) := by rfl
@[simp, grind =] theorem isFilter_iff {F : Set X} :
    IsFilter F ↔ (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → mOdot x y ∈ F) ∧
      (∀ ⦃x y : X⦄, x ∈ F → leMM x y → y ∈ F) := by rfl

/-- First meander $F^1 = \{x \in X \mid \forall y,\, x \oplus y \in F \implies y \in F\}$. -/
def firstMeander (F : Set X) : Set X := {x : X | ∀ y : X, mOplus x y ∈ F → y ∈ F}
theorem firstMeander_def (F : Set X) :
    firstMeander F = {x : X | ∀ y : X, mOplus x y ∈ F → y ∈ F} := by rfl
@[simp, grind =] theorem mem_firstMeander_iff {F : Set X} {x : X} :
    x ∈ firstMeander F ↔ ∀ y : X, mOplus x y ∈ F → y ∈ F := by rfl

end QMV

namespace QW
open InvolutiveBEAlgebra
variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- Ideal in a quantum-Wajsberg algebra. -/
def IsIdeal (I : Set X) : Prop :=
  I.Nonempty ∧ (∀ ⦃x : X⦄, x ∈ I → ∀ y : X, odot x y ∈ I) ∧
    (∀ ⦃x y : X⦄, x ∈ I → y ∈ I → oplus x y ∈ I)
theorem isIdeal_def (I : Set X) :
    IsIdeal I = (I.Nonempty ∧ (∀ ⦃x : X⦄, x ∈ I → ∀ y : X, odot x y ∈ I) ∧
      (∀ ⦃x y : X⦄, x ∈ I → y ∈ I → oplus x y ∈ I)) := by rfl
@[simp, grind =] theorem isIdeal_iff {I : Set X} :
    IsIdeal I ↔ I.Nonempty ∧ (∀ ⦃x : X⦄, x ∈ I → ∀ y : X, odot x y ∈ I) ∧
      (∀ ⦃x y : X⦄, x ∈ I → y ∈ I → oplus x y ∈ I) := by rfl

/-- p-ideal in a quantum-Wajsberg algebra. -/
def IsPIdeal (I : Set X) : Prop := IsIdeal I ∧ ∀ ⦃x : X⦄, x ∈ I → ∀ y : X, cap x y ∈ I
theorem isPIdeal_def (I : Set X) :
    IsPIdeal I = (IsIdeal I ∧ ∀ ⦃x : X⦄, x ∈ I → ∀ y : X, cap x y ∈ I) := by rfl
@[simp, grind =] theorem isPIdeal_iff {I : Set X} :
    IsPIdeal I ↔ IsIdeal I ∧ ∀ ⦃x : X⦄, x ∈ I → ∀ y : X, cap x y ∈ I := by rfl

/-- Filter in a quantum-Wajsberg algebra. -/
def IsFilter (F : Set X) : Prop :=
  (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → odot x y ∈ F) ∧ (∀ ⦃x y : X⦄, x ∈ F → leQ x y → y ∈ F)
theorem isFilter_def (F : Set X) :
    IsFilter F = ((∀ ⦃x y : X⦄, x ∈ F → y ∈ F → odot x y ∈ F) ∧
      (∀ ⦃x y : X⦄, x ∈ F → leQ x y → y ∈ F)) := by rfl
@[simp, grind =] theorem isFilter_iff {F : Set X} :
    IsFilter F ↔ (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → odot x y ∈ F) ∧
      (∀ ⦃x y : X⦄, x ∈ F → leQ x y → y ∈ F) := by rfl

/-- First meander $\{x \in X \mid \forall y,\, x \oplus y \in F \implies y \in F\}$. -/
def firstMeander (F : Set X) : Set X := {x : X | ∀ y : X, oplus x y ∈ F → y ∈ F}
theorem firstMeander_def (F : Set X) :
    firstMeander F = {x : X | ∀ y : X, oplus x y ∈ F → y ∈ F} := by rfl
@[simp, grind =] theorem mem_firstMeander_iff {F : Set X} {x : X} :
    x ∈ firstMeander F ↔ ∀ y : X, oplus x y ∈ F → y ∈ F := by rfl

end QW

end Papers.arxiv_2303_16481

end
