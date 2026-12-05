module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Nagy, Csaba Tóth, "On a
   probabilistic problem on finite semigroups", arXiv:2310.10281,
   https://arxiv.org/abs/2310.10281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10281.Preliminaries

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Sum

/-!
# The Four Constructions of Medial Semigroups with Index-Two Right Regular Kernel

This module formalizes Constructions 3.1, 3.2, 3.3, and 3.4 and their four illustrative Cayley
table examples (Tables 1–4) from Section 3 of Attila Nagy and Csaba Tóth, *"On a probabilistic
problem on finite semigroups"* (`arXiv:2310.10281`):

- **Construction 3.1**: `SemilatticeTwoClassAlg` and `Constr1Semigroup`,
  yielding a right commutative (hence medial) semigroup whose quotient modulo $\theta_S$ is a
  two-element semilattice, together with Example 1 (`example1Alg`, Table 1).
- **Construction 3.2**: `ZeroTwoClassAlg` and `Constr2Semigroup`,
  yielding a right commutative (hence medial) semigroup whose quotient modulo $\theta_S$ is a
  two-element zero semigroup, together with Example 2 (`example2Alg`, Table 2).
- **Construction 3.3**: `GroupTwoClassAlg` and `Constr3Semigroup`,
  yielding a right commutative (hence medial) semigroup whose quotient modulo $\theta_S$ is a
  two-element group, together with Example 3 (`example3Alg`, Table 3).
- **Construction 3.4**: `RightZeroTwoClassAlg` and `Constr4Semigroup`,
  yielding a medial semigroup whose quotient modulo $\theta_S$ is a two-element right zero
  semigroup, together with Example 4 (`example4Alg`, Table 4).

## Main declarations

- `SemilatticeTwoClassAlg`, `Constr1Semigroup`, `constr1_isRightCommutative`,
  `constr1_isMedial`, `constr1_natCard_rightRegKernel_eq_two`, `example1Alg`.
- `ZeroTwoClassAlg`, `Constr2Semigroup`, `constr2_isRightCommutative`, `constr2_isMedial`,
  `constr2_natCard_rightRegKernel_eq_two`, `example2Alg`.
- `GroupTwoClassAlg`, `Constr3Semigroup`, `constr3_isRightCommutative`, `constr3_isMedial`,
  `constr3_natCard_rightRegKernel_eq_two`, `example3Alg`.
- `RightZeroTwoClassAlg`, `Constr4Semigroup`, `constr4_isMedial`,
  `constr4_natCard_rightRegKernel_eq_two`, `example4Alg`.

## Source correspondence

- `main.tex` (`arXiv:2310.10281`):
  - , : `SemilatticeTwoClassAlg`, `Constr1Semigroup`,
    `constr1_isRightCommutative`, `constr1_isMedial`, `constr1_natCard_rightRegKernel_eq_two`,
    `constr1_quotient_mulEquiv_twoElemSemilattice`, `example1Alg`, `example1_cayley_table`.
  - , : `ZeroTwoClassAlg`, `Constr2Semigroup`,
    `constr2_isRightCommutative`, `constr2_isMedial`, `constr2_natCard_rightRegKernel_eq_two`,
    `constr2_quotient_mulEquiv_twoElemZeroSemigroup`, `example2Alg`, `example2_cayley_table`.
  - , : `GroupTwoClassAlg`, `Constr3Semigroup`,
    `constr3_isRightCommutative`, `constr3_isMedial`, `constr3_natCard_rightRegKernel_eq_two`,
    `constr3_quotient_mulEquiv_twoElemGroup`, `example3Alg`, `example3_cayley_table`.
  - , : `RightZeroTwoClassAlg`, `Constr4Semigroup`,
    `constr4_isMedial`, `constr4_natCard_rightRegKernel_eq_two`,
    `constr4_quotient_mulEquiv_twoElemRightZeroSemigroup`, `example4Alg`,
    `example4_cayley_table`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_10281

/-! ### Common quotient-cardinality helper for two-class partitions on `A ⊕ B` -/

section PartitionHelpers

private noncomputable def quotientEquivBoolOfSumEquiv {S A B : Type*} [Semigroup S]
    [Nonempty A] [Nonempty B] (e : S ≃ A ⊕ B)
    (hker : ∀ x y : S, rightRegKernel S x y ↔
      ((e x).isLeft ∧ (e y).isLeft) ∨ ((e x).isRight ∧ (e y).isRight)) :
    (rightRegKernel S).Quotient ≃ Bool where
  toFun q :=
    Con.liftOn q (fun x ↦ (e x).isLeft) fun x y hxy ↦ by
      rcases (hker x y).mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · simp [hx, hy]
      · simp [Sum.not_isLeft.mpr hx, Sum.not_isLeft.mpr hy]
  invFun
    | true => (e.symm (Sum.inl (Classical.arbitrary A)) : (rightRegKernel S).Quotient)
    | false => (e.symm (Sum.inr (Classical.arbitrary B)) : (rightRegKernel S).Quotient)
  left_inv q := by
    induction q using Con.induction_on with
    | H x =>
      simp only [Con.liftOn_coe]
      cases hx : e x <;> simp [Con.eq, hker, hx]
  right_inv b := by
    cases b <;> simp

private noncomputable def quotientMulEquivOfSumEquiv {S A B Q : Type*} [Semigroup S] [Semigroup Q]
    [Nonempty A] [Nonempty B] (e : S ≃ A ⊕ B)
    (hker : ∀ x y : S, rightRegKernel S x y ↔
      ((e x).isLeft ∧ (e y).isLeft) ∨ ((e x).isRight ∧ (e y).isRight))
    (eqv : Bool ≃ Q)
    (hmul : ∀ x y : S,
      eqv (e (x * y)).isLeft = eqv (e x).isLeft * eqv (e y).isLeft) :
    (rightRegKernel S).Quotient ≃* Q where
  toEquiv := (quotientEquivBoolOfSumEquiv e hker).trans eqv
  map_mul' q₁ q₂ := by
    induction q₁ using Con.induction_on with
    | H x =>
      induction q₂ using Con.induction_on with
      | H y =>
        rw [← Con.coe_mul]
        exact hmul x y

private lemma natCard_quotient_eq_two_of_sum_equiv {S A B : Type*} [Semigroup S]
    [Nonempty A] [Nonempty B] (e : S ≃ A ⊕ B)
    (hker : ∀ x y : S, rightRegKernel S x y ↔
      ((e x).isLeft ∧ (e y).isLeft) ∨ ((e x).isRight ∧ (e y).isRight)) :
    Nat.card (rightRegKernel S).Quotient = 2 := by
  rw [Nat.card_congr (quotientEquivBoolOfSumEquiv e hker)]
  simp

private lemma natCard_left_class_eq {S A B : Type*} [Semigroup S]
    (e : S ≃ A ⊕ B)
    (hker : ∀ x y : S, rightRegKernel S x y ↔
      ((e x).isLeft ∧ (e y).isLeft) ∨ ((e x).isRight ∧ (e y).isRight))
    (a₀ : A) :
    Nat.card {x : S // (x : (rightRegKernel S).Quotient) =
      (e.symm (Sum.inl a₀) : (rightRegKernel S).Quotient)} = Nat.card A := by
  let f : A → {x : S // (x : (rightRegKernel S).Quotient) =
      (e.symm (Sum.inl a₀) : (rightRegKernel S).Quotient)} := fun a ↦
    ⟨e.symm (Sum.inl a), by
      rw [Con.eq, hker]
      simp⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a₁ a₂ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · exact Sum.inl.inj (e.symm.injective (congrArg Subtype.val h))
    · rcases h : e x with a | b
      · exact ⟨a, Subtype.ext (by dsimp only [f]; rw [← h, e.symm_apply_apply])⟩
      · exfalso
        have hrel := (hker x (e.symm (Sum.inl a₀))).mp ((rightRegKernel S).eq.mp hx)
        simp [h] at hrel
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

private lemma natCard_right_class_eq {S A B : Type*} [Semigroup S]
    (e : S ≃ A ⊕ B)
    (hker : ∀ x y : S, rightRegKernel S x y ↔
      ((e x).isLeft ∧ (e y).isLeft) ∨ ((e x).isRight ∧ (e y).isRight))
    (b₀ : B) :
    Nat.card {x : S // (x : (rightRegKernel S).Quotient) =
      (e.symm (Sum.inr b₀) : (rightRegKernel S).Quotient)} = Nat.card B := by
  let f : B → {x : S // (x : (rightRegKernel S).Quotient) =
      (e.symm (Sum.inr b₀) : (rightRegKernel S).Quotient)} := fun b ↦
    ⟨e.symm (Sum.inr b), by
      rw [Con.eq, hker]
      simp⟩
  have hf : Function.Bijective f := by
    refine ⟨fun b₁ b₂ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · exact Sum.inr.inj (e.symm.injective (congrArg Subtype.val h))
    · rcases h : e x with a | b
      · exfalso
        have hrel := (hker x (e.symm (Sum.inr b₀))).mp ((rightRegKernel S).eq.mp hx)
        simp [h] at hrel
      · exact ⟨b, Subtype.ext (by dsimp only [f]; rw [← h, e.symm_apply_apply])⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

private lemma rightRegKernel_iff_of_sum_equiv {S A B : Type*} [Semigroup S] [Nonempty A]
    (e : S ≃ A ⊕ B)
    (hL_eq : ∀ (s : S) (a₁ a₂ : A),
      s * e.symm (Sum.inl a₁) = s * e.symm (Sum.inl a₂))
    (hR_eq : ∀ (s : S) (b₁ b₂ : B),
      s * e.symm (Sum.inr b₁) = s * e.symm (Sum.inr b₂))
    (hL_left : ∀ a : A,
      (e (e.symm (Sum.inl (Classical.arbitrary A)) * e.symm (Sum.inl a))).isLeft = true)
    (hR_right : ∀ b : B,
      (e (e.symm (Sum.inl (Classical.arbitrary A)) * e.symm (Sum.inr b))).isRight = true)
    (x y : S) :
    rightRegKernel S x y ↔
      ((e x).isLeft ∧ (e y).isLeft) ∨ ((e x).isRight ∧ (e y).isRight) := by
  rw [← e.symm_apply_apply x, ← e.symm_apply_apply y]
  rcases hx : e x with a₁ | b₁ <;> rcases hy : e y with a₂ | b₂
  · simp only [rightRegKernel_iff]
    exact ⟨fun _ ↦ Or.inl ⟨by simp, by simp⟩, fun _ s ↦ hL_eq s a₁ a₂⟩
  · simp only [rightRegKernel_iff]
    refine ⟨fun hker ↦ ?_, fun h ↦ by simp at h⟩
    have h1 := hL_left a₁
    have h2 := hR_right b₂
    rw [hker (e.symm (Sum.inl (Classical.arbitrary A)))] at h1
    rcases h : e (e.symm (Sum.inl (Classical.arbitrary A)) * e.symm (Sum.inr b₂)) with _ | _ <;>
      simp [h] at h1 h2
  · simp only [rightRegKernel_iff]
    refine ⟨fun hker ↦ ?_, fun h ↦ by simp at h⟩
    have h1 := hR_right b₁
    have h2 := hL_left a₂
    rw [hker (e.symm (Sum.inl (Classical.arbitrary A)))] at h1
    rcases h : e (e.symm (Sum.inl (Classical.arbitrary A)) * e.symm (Sum.inl a₂)) with _ | _ <;>
      simp [h] at h1 h2
  · simp only [rightRegKernel_iff]
    exact ⟨fun _ ↦ Or.inr ⟨by simp, by simp⟩, fun _ s ↦ hR_eq s b₁ b₂⟩

end PartitionHelpers

/-! ### Construction 3.1: two-element semilattice quotient -/

section Construction1

/-- Algebraic ingredients for Construction 3.1: two retract ideal extensions
`A` (of a left zero semigroup `idealA` by a zero semigroup) and `B` (of a left zero semigroup
`idealB` by a zero semigroup), together with homomorphisms `α : A →ₙ* idealB` and `β : B →ₙ* B`
fixing `idealB` and satisfying equations `(1.1)`–`(1.3)`. -/
structure SemilatticeTwoClassAlg (A B : Type*) [Semigroup A] [Semigroup B] where
  /-- Left-zero retract ideal `E_A` of `A`. -/
  idealA : TwoSidedIdeal A
  /-- `E_A` is a left zero semigroup. -/
  leftZeroA : IsLeftZeroSemigroup idealA
  /-- The Rees quotient `A / E_A` is a zero semigroup. -/
  zeroQuotA : IsZeroSemigroup (ReesQuotient idealA)
  /-- Retract homomorphism `φ_A : A →ₙ* E_A`. -/
  retractA : A →ₙ* idealA
  /-- `φ_A` fixes every element of `E_A`. -/
  retractA_fix : ∀ e : idealA, retractA e = e
  /-- Left-zero retract ideal `E_B` of `B`. -/
  idealB : TwoSidedIdeal B
  /-- `E_B` is a left zero semigroup. -/
  leftZeroB : IsLeftZeroSemigroup idealB
  /-- The Rees quotient `B / E_B` is a zero semigroup. -/
  zeroQuotB : IsZeroSemigroup (ReesQuotient idealB)
  /-- Retract homomorphism `φ_B : B →ₙ* E_B`. -/
  retractB : B →ₙ* idealB
  /-- `φ_B` fixes every element of `E_B`. -/
  retractB_fix : ∀ f : idealB, retractB f = f
  /-- Homomorphism `α : A →ₙ* E_B`. -/
  alpha : A →ₙ* idealB
  /-- Endomorphism `β : B →ₙ* B`. -/
  beta : B →ₙ* B
  /-- `β` fixes every element of `E_B`. -/
  beta_fix : ∀ f : idealB, beta f = f
  /-- Equation `(1.1)`: `α ∘ φ_A = α`. -/
  eq_one : ∀ a : A, alpha (retractA a) = alpha a
  /-- Equation `(1.2)`: `β ∘ β = β`. -/
  eq_two : ∀ b : B, beta (beta b) = beta b
  /-- Equation `(1.3)`: `φ_B ∘ β = φ_B`. -/
  eq_three : ∀ b : B, retractB (beta b) = retractB b

theorem SemilatticeTwoClassAlg.eq_four_left {A B : Type*} [Semigroup A] [Semigroup B]
    (c : SemilatticeTwoClassAlg A B) (a : A) :
    c.retractB (c.alpha a) = c.alpha a :=
  c.retractB_fix (c.alpha a)

theorem SemilatticeTwoClassAlg.eq_four_right {A B : Type*} [Semigroup A] [Semigroup B]
    (c : SemilatticeTwoClassAlg A B) (a : A) :
    c.beta (c.alpha a) = (c.alpha a : B) :=
  c.beta_fix (c.alpha a)

theorem SemilatticeTwoClassAlg.eq_five {A B : Type*} [Semigroup A] [Semigroup B]
    (c : SemilatticeTwoClassAlg A B) (b : B) :
    c.beta (c.retractB b) = (c.retractB b : B) :=
  c.beta_fix (c.retractB b)

/-- The semigroup `(S; ·)` on `A ⊕ B` defined in Construction 3.1. -/
@[ext]
structure Constr1Semigroup {A B : Type*} [Semigroup A] [Semigroup B]
    (c : SemilatticeTwoClassAlg A B) where
  /-- Underlying element of `A ⊕ B`. -/
  toSum : A ⊕ B
  deriving DecidableEq

namespace Constr1Semigroup

/-- Embedding of `A` into `Constr1Semigroup c`. -/
def inl {A B : Type*} [Semigroup A] [Semigroup B] {c : SemilatticeTwoClassAlg A B} (a : A) :
    Constr1Semigroup c :=
  ⟨Sum.inl a⟩

/-- Embedding of `B` into `Constr1Semigroup c`. -/
def inr {A B : Type*} [Semigroup A] [Semigroup B] {c : SemilatticeTwoClassAlg A B} (b : B) :
    Constr1Semigroup c :=
  ⟨Sum.inr b⟩

/-- Equivalence `Constr1Semigroup c ≃ A ⊕ B`. -/
def equivSum {A B : Type*} [Semigroup A] [Semigroup B] (c : SemilatticeTwoClassAlg A B) :
    Constr1Semigroup c ≃ A ⊕ B where
  toFun := Constr1Semigroup.toSum
  invFun := Constr1Semigroup.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance {A B : Type*} [Semigroup A] [Semigroup B] [Fintype A] [Fintype B]
    (c : SemilatticeTwoClassAlg A B) : Fintype (Constr1Semigroup c) :=
  Fintype.ofEquiv (A ⊕ B) (equivSum c).symm

instance {A B : Type*} [Semigroup A] [Semigroup B] (c : SemilatticeTwoClassAlg A B) :
    Mul (Constr1Semigroup c) where
  mul x y :=
    match x.toSum, y.toSum with
    | Sum.inl a, Sum.inl _ => inl (c.retractA a)
    | Sum.inl a, Sum.inr _ => inr (c.alpha a)
    | Sum.inr b, Sum.inl _ => inr (c.beta b)
    | Sum.inr b, Sum.inr _ => inr (c.retractB b)

@[simp]
theorem mk_inl {A B : Type*} [Semigroup A] [Semigroup B] {c : SemilatticeTwoClassAlg A B}
    (a : A) : (⟨Sum.inl a⟩ : Constr1Semigroup c) = inl a :=
  rfl

@[simp]
theorem mk_inr {A B : Type*} [Semigroup A] [Semigroup B] {c : SemilatticeTwoClassAlg A B}
    (b : B) : (⟨Sum.inr b⟩ : Constr1Semigroup c) = inr b :=
  rfl

@[simp]
theorem inl_mul_inl {A B : Type*} [Semigroup A] [Semigroup B] {c : SemilatticeTwoClassAlg A B}
    (a₁ a₂ : A) :
    (inl a₁ : Constr1Semigroup c) * (inl a₂ : Constr1Semigroup c) =
      (inl (c.retractA a₁) : Constr1Semigroup c) :=
  rfl

@[simp]
theorem inl_mul_inr {A B : Type*} [Semigroup A] [Semigroup B] {c : SemilatticeTwoClassAlg A B}
    (a : A) (b : B) :
    (inl a : Constr1Semigroup c) * (inr b : Constr1Semigroup c) =
      (inr (c.alpha a) : Constr1Semigroup c) :=
  rfl

@[simp]
theorem inr_mul_inl {A B : Type*} [Semigroup A] [Semigroup B] {c : SemilatticeTwoClassAlg A B}
    (b : B) (a : A) :
    (inr b : Constr1Semigroup c) * (inl a : Constr1Semigroup c) =
      (inr (c.beta b) : Constr1Semigroup c) :=
  rfl

@[simp]
theorem inr_mul_inr {A B : Type*} [Semigroup A] [Semigroup B] {c : SemilatticeTwoClassAlg A B}
    (b₁ b₂ : B) :
    (inr b₁ : Constr1Semigroup c) * (inr b₂ : Constr1Semigroup c) =
      (inr (c.retractB b₁) : Constr1Semigroup c) :=
  rfl

instance {A B : Type*} [Semigroup A] [Semigroup B] (c : SemilatticeTwoClassAlg A B) :
    Semigroup (Constr1Semigroup c) where
  mul_assoc x y z := by
    rcases x with ⟨a | b⟩ <;> rcases y with ⟨a' | b'⟩ <;> rcases z with ⟨a'' | b''⟩
    · simp [c.retractA_fix]
    · simp [c.eq_one]
    · simp [c.eq_four_right]
    · simp [c.eq_four_left]
    · simp [c.eq_two]
    · simp [c.eq_three]
    · simp [c.eq_five]
    · simp [c.retractB_fix]

end Constr1Semigroup

/-- Construction 3.1 produces a right commutative semigroup. -/
theorem constr1_isRightCommutative {A B : Type*} [Semigroup A] [Semigroup B]
    (c : SemilatticeTwoClassAlg A B) : IsRightCommutative (Constr1Semigroup c) := by
  rintro ⟨a | b⟩ ⟨a' | b'⟩ ⟨a'' | b''⟩ <;>
    simp only [Constr1Semigroup.mk_inl, Constr1Semigroup.mk_inr,
      Constr1Semigroup.inl_mul_inl, Constr1Semigroup.inl_mul_inr,
      Constr1Semigroup.inr_mul_inl, Constr1Semigroup.inr_mul_inr,
      c.retractA_fix, c.eq_one, c.eq_four_right, c.eq_four_left,
      c.eq_two, c.eq_three, c.eq_five, c.retractB_fix]

/-- Construction 3.1 produces a medial semigroup. -/
theorem constr1_isMedial {A B : Type*} [Semigroup A] [Semigroup B]
    (c : SemilatticeTwoClassAlg A B) : IsMedial (Constr1Semigroup c) :=
  (constr1_isRightCommutative c).isMedial

/-- Characterization of `θ_S` for Construction 3.1: the `θ_S`-classes are
`A` and `B`. -/
theorem constr1_rightRegKernel_iff {A B : Type*} [Semigroup A] [Semigroup B]
    [Nonempty A] (c : SemilatticeTwoClassAlg A B) (x y : Constr1Semigroup c) :
    rightRegKernel (Constr1Semigroup c) x y ↔
      (x.toSum.isLeft ∧ y.toSum.isLeft) ∨ (x.toSum.isRight ∧ y.toSum.isRight) :=
  rightRegKernel_iff_of_sum_equiv (Constr1Semigroup.equivSum c)
    (fun s _ _ ↦ by rcases s with ⟨a | b⟩ <;> rfl)
    (fun s _ _ ↦ by rcases s with ⟨a | b⟩ <;> rfl)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    x y

/-- The index of `θ_S` in Construction 3.1 equals `2`. -/
theorem constr1_natCard_rightRegKernel_eq_two {A B : Type*} [Semigroup A] [Semigroup B]
    [Nonempty A] [Nonempty B] (c : SemilatticeTwoClassAlg A B) :
    Nat.card (rightRegKernel (Constr1Semigroup c)).Quotient = 2 :=
  natCard_quotient_eq_two_of_sum_equiv (Constr1Semigroup.equivSum c) (constr1_rightRegKernel_iff c)

/-- The factor semigroup `S / θ_S` in Construction 3.1 is isomorphic to a two-element
semilattice. -/
theorem constr1_quotient_mulEquiv_twoElemSemilattice {A B : Type*} [Semigroup A] [Semigroup B]
    [Nonempty A] [Nonempty B] (c : SemilatticeTwoClassAlg A B) :
    Nonempty ((rightRegKernel (Constr1Semigroup c)).Quotient ≃* TwoElemSemilattice) :=
  ⟨quotientMulEquivOfSumEquiv (Constr1Semigroup.equivSum c) (constr1_rightRegKernel_iff c)
    { toFun := fun b ↦ if b then .one else .zero
      invFun := fun
        | .one => true
        | .zero => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
    (fun x y ↦ by rcases x with ⟨a | b⟩ <;> rcases y with ⟨a' | b'⟩ <;> rfl)⟩

/-- Class cardinalities for Construction 3.1 (`A` and `B`). -/
theorem constr1_class_cards {A B : Type*} [Semigroup A] [Semigroup B]
    [Nonempty A] (c : SemilatticeTwoClassAlg A B) (a₀ : A) (b₀ : B) :
    Nat.card {x : Constr1Semigroup c //
      (x : (rightRegKernel (Constr1Semigroup c)).Quotient) =
        (Constr1Semigroup.inl (c := c) a₀ : (rightRegKernel (Constr1Semigroup c)).Quotient)} =
      Nat.card A ∧
    Nat.card {x : Constr1Semigroup c //
      (x : (rightRegKernel (Constr1Semigroup c)).Quotient) =
        (Constr1Semigroup.inr (c := c) b₀ : (rightRegKernel (Constr1Semigroup c)).Quotient)} =
      Nat.card B :=
  ⟨natCard_left_class_eq (Constr1Semigroup.equivSum c) (constr1_rightRegKernel_iff c) a₀,
   natCard_right_class_eq (Constr1Semigroup.equivSum c) (constr1_rightRegKernel_iff c) b₀⟩

/-- Illustrative example for Construction 3.1: `A = {a, 0}`
(`TwoElemZeroSemigroup`) and `B = {e, f}` (`TwoElemLeftZero`). -/
inductive TwoElemLeftZero : Type
  | e
  | f
  deriving DecidableEq

instance : Fintype TwoElemLeftZero :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .f else .e
      invFun := fun
        | .e => false
        | .f => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance : Semigroup TwoElemLeftZero where
  mul x _ := x
  mul_assoc _ _ _ := rfl

/-- Example 1 algebraic parameters. -/
def example1Alg : SemilatticeTwoClassAlg TwoElemZeroSemigroup TwoElemLeftZero where
  idealA :=
    { carrier := {.zero}
      nonempty' := ⟨.zero, rfl⟩
      mul_left_mem' := fun _ _ ↦ rfl
      mul_right_mem' := fun _ _ ↦ rfl }
  leftZeroA := fun x _ ↦ Subtype.ext x.2.symm
  zeroQuotA := ⟨(.zero : TwoElemZeroSemigroup), fun x y ↦ by
    induction x using Con.induction_on with
    | H x =>
      induction y using Con.induction_on with
      | H y =>
        rw [← Con.coe_mul, Con.eq]
        exact Or.inr ⟨rfl, rfl⟩⟩
  retractA :=
    { toFun := fun _ ↦ ⟨.zero, rfl⟩
      map_mul' := fun _ _ ↦ rfl }
  retractA_fix := fun x ↦ Subtype.ext x.2.symm
  idealB :=
    { carrier := Set.univ
      nonempty' := ⟨.e, trivial⟩
      mul_left_mem' := fun _ _ ↦ trivial
      mul_right_mem' := fun _ _ ↦ trivial }
  leftZeroB := fun _ _ ↦ rfl
  zeroQuotB := ⟨(.e : TwoElemLeftZero), fun x y ↦ by
    induction x using Con.induction_on with
    | H x =>
      induction y using Con.induction_on with
      | H y =>
        rw [← Con.coe_mul, Con.eq]
        exact Or.inr ⟨trivial, trivial⟩⟩
  retractB :=
    { toFun := fun x ↦ ⟨x, trivial⟩
      map_mul' := fun _ _ ↦ rfl }
  retractB_fix := fun _ ↦ rfl
  alpha :=
    { toFun := fun _ ↦ ⟨.e, trivial⟩
      map_mul' := fun _ _ ↦ rfl }
  beta := MulHom.id TwoElemLeftZero
  beta_fix := fun _ ↦ rfl
  eq_one := fun _ ↦ rfl
  eq_two := fun _ ↦ rfl
  eq_three := fun _ ↦ rfl

/-- Verification of every Cayley-table entry in Table 1. -/
theorem example1_cayley_table :
    let a : Constr1Semigroup example1Alg := Constr1Semigroup.inl .nonZero
    let z : Constr1Semigroup example1Alg := Constr1Semigroup.inl .zero
    let e : Constr1Semigroup example1Alg := Constr1Semigroup.inr .e
    let f : Constr1Semigroup example1Alg := Constr1Semigroup.inr .f
    a * a = z ∧ a * z = z ∧ a * e = e ∧ a * f = e ∧
    z * a = z ∧ z * z = z ∧ z * e = e ∧ z * f = e ∧
    e * a = e ∧ e * z = e ∧ e * e = e ∧ e * f = e ∧
    f * a = f ∧ f * z = f ∧ f * e = f ∧ f * f = f := by
  decide

end Construction1

/-! ### Construction 3.2: two-element zero semigroup quotient -/

section Construction2

/-- Algebraic ingredients for Construction 3.2: a nonempty set `A`, a
retract ideal extension `B` of a left zero semigroup `idealB` by a zero semigroup, maps
`α : A → B`, `β : A → idealB`, and an endomorphism `γ : B →ₙ* B` fixing `idealB` and satisfying
`(2.1)`, `(2.2)`, and `α ≠ β ∨ γ ≠ φ_B`. -/
structure ZeroTwoClassAlg (A B : Type*) [Semigroup B] where
  /-- Left-zero retract ideal `E_B` of `B`. -/
  idealB : TwoSidedIdeal B
  /-- `E_B` is a left zero semigroup. -/
  leftZeroB : IsLeftZeroSemigroup idealB
  /-- The Rees quotient `B / E_B` is a zero semigroup. -/
  zeroQuotB : IsZeroSemigroup (ReesQuotient idealB)
  /-- Retract homomorphism `φ_B : B →ₙ* E_B`. -/
  retractB : B →ₙ* idealB
  /-- `φ_B` fixes every element of `E_B`. -/
  retractB_fix : ∀ f : idealB, retractB f = f
  /-- Map `α : A → B`. -/
  alpha : A → B
  /-- Map `β : A → E_B`. -/
  beta : A → idealB
  /-- Endomorphism `γ : B →ₙ* B`. -/
  gamma : B →ₙ* B
  /-- `γ` fixes every element of `E_B`. -/
  gamma_fix : ∀ f : idealB, gamma f = f
  /-- Non-degeneracy condition `α ≠ β` or `γ ≠ φ_B`. -/
  nontriv : (∃ a : A, alpha a ≠ (beta a : B)) ∨ (∃ b : B, gamma b ≠ (retractB b : B))
  /-- Equation `(2.1)` left part: `φ_B ∘ α = β`. -/
  eq_one_left : ∀ a : A, retractB (alpha a) = beta a
  /-- Equation `(2.1)` right part: `γ ∘ α = β`. -/
  eq_one_right : ∀ a : A, gamma (alpha a) = (beta a : B)
  /-- Equation `(2.2)` left part: `φ_B ∘ γ = φ_B`. -/
  eq_two_left : ∀ b : B, retractB (gamma b) = retractB b
  /-- Equation `(2.2)` right part: `γ ∘ γ = φ_B`. -/
  eq_two_right : ∀ b : B, gamma (gamma b) = (retractB b : B)

theorem ZeroTwoClassAlg.eq_three_left {A B : Type*} [Semigroup B]
    (c : ZeroTwoClassAlg A B) (a : A) :
    c.retractB (c.beta a) = c.beta a :=
  c.retractB_fix (c.beta a)

theorem ZeroTwoClassAlg.eq_three_right {A B : Type*} [Semigroup B]
    (c : ZeroTwoClassAlg A B) (a : A) :
    c.gamma (c.beta a) = (c.beta a : B) :=
  c.gamma_fix (c.beta a)

theorem ZeroTwoClassAlg.eq_four {A B : Type*} [Semigroup B]
    (c : ZeroTwoClassAlg A B) (b : B) :
    c.gamma (c.retractB b) = (c.retractB b : B) :=
  c.gamma_fix (c.retractB b)

/-- The semigroup `(S; •)` on `A ⊕ B` defined in Construction 3.2. -/
@[ext]
structure Constr2Semigroup {A B : Type*} [Semigroup B] (c : ZeroTwoClassAlg A B) where
  /-- Underlying element of `A ⊕ B`. -/
  toSum : A ⊕ B
  deriving DecidableEq

namespace Constr2Semigroup

/-- Embedding of `A` into `Constr2Semigroup c`. -/
def inl {A B : Type*} [Semigroup B] {c : ZeroTwoClassAlg A B} (a : A) : Constr2Semigroup c :=
  ⟨Sum.inl a⟩

/-- Embedding of `B` into `Constr2Semigroup c`. -/
def inr {A B : Type*} [Semigroup B] {c : ZeroTwoClassAlg A B} (b : B) : Constr2Semigroup c :=
  ⟨Sum.inr b⟩

/-- Equivalence `Constr2Semigroup c ≃ A ⊕ B`. -/
def equivSum {A B : Type*} [Semigroup B] (c : ZeroTwoClassAlg A B) :
    Constr2Semigroup c ≃ A ⊕ B where
  toFun := Constr2Semigroup.toSum
  invFun := Constr2Semigroup.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance {A B : Type*} [Semigroup B] [Fintype A] [Fintype B] (c : ZeroTwoClassAlg A B) :
    Fintype (Constr2Semigroup c) :=
  Fintype.ofEquiv (A ⊕ B) (equivSum c).symm

instance {A B : Type*} [Semigroup B] (c : ZeroTwoClassAlg A B) :
    Mul (Constr2Semigroup c) where
  mul x y :=
    match x.toSum, y.toSum with
    | Sum.inl a, Sum.inl _ => inr (c.alpha a)
    | Sum.inl a, Sum.inr _ => inr (c.beta a)
    | Sum.inr b, Sum.inl _ => inr (c.gamma b)
    | Sum.inr b, Sum.inr _ => inr (c.retractB b)

@[simp]
theorem mk_inl {A B : Type*} [Semigroup B] {c : ZeroTwoClassAlg A B} (a : A) :
    (⟨Sum.inl a⟩ : Constr2Semigroup c) = inl a :=
  rfl

@[simp]
theorem mk_inr {A B : Type*} [Semigroup B] {c : ZeroTwoClassAlg A B} (b : B) :
    (⟨Sum.inr b⟩ : Constr2Semigroup c) = inr b :=
  rfl

@[simp]
theorem inl_mul_inl {A B : Type*} [Semigroup B] {c : ZeroTwoClassAlg A B} (a₁ a₂ : A) :
    (inl (c := c) a₁) * (inl (c := c) a₂) = inr (c := c) (c.alpha a₁) :=
  rfl

@[simp]
theorem inl_mul_inr {A B : Type*} [Semigroup B] {c : ZeroTwoClassAlg A B} (a : A) (b : B) :
    (inl (c := c) a) * (inr (c := c) b) = inr (c := c) (c.beta a) :=
  rfl

@[simp]
theorem inr_mul_inl {A B : Type*} [Semigroup B] {c : ZeroTwoClassAlg A B} (b : B) (a : A) :
    (inr (c := c) b) * (inl (c := c) a) = inr (c := c) (c.gamma b) :=
  rfl

@[simp]
theorem inr_mul_inr {A B : Type*} [Semigroup B] {c : ZeroTwoClassAlg A B} (b₁ b₂ : B) :
    (inr (c := c) b₁) * (inr (c := c) b₂) = inr (c := c) (c.retractB b₁) :=
  rfl

instance {A B : Type*} [Semigroup B] (c : ZeroTwoClassAlg A B) :
    Semigroup (Constr2Semigroup c) where
  mul_assoc x y z := by
    rcases x with ⟨a | b⟩ <;> rcases y with ⟨a' | b'⟩ <;> rcases z with ⟨a'' | b''⟩
    · simp [c.eq_one_right]
    · simp [c.eq_one_left]
    · simp [c.eq_three_right]
    · simp [c.eq_three_left]
    · simp [c.eq_two_right]
    · simp [c.eq_two_left]
    · simp [c.eq_four]
    · simp [c.retractB_fix]

end Constr2Semigroup

/-- Construction 3.2 produces a right commutative semigroup. -/
theorem constr2_isRightCommutative {A B : Type*} [Semigroup B] (c : ZeroTwoClassAlg A B) :
    IsRightCommutative (Constr2Semigroup c) := by
  rintro ⟨a | b⟩ ⟨a' | b'⟩ ⟨a'' | b''⟩ <;>
    simp only [Constr2Semigroup.mk_inl, Constr2Semigroup.mk_inr,
      Constr2Semigroup.inl_mul_inl, Constr2Semigroup.inl_mul_inr,
      Constr2Semigroup.inr_mul_inl, Constr2Semigroup.inr_mul_inr,
      c.eq_one_right, c.eq_one_left, c.eq_three_right, c.eq_three_left,
      c.eq_two_right, c.eq_two_left, c.eq_four, c.retractB_fix]

/-- Construction 3.2 produces a medial semigroup. -/
theorem constr2_isMedial {A B : Type*} [Semigroup B] (c : ZeroTwoClassAlg A B) :
    IsMedial (Constr2Semigroup c) :=
  (constr2_isRightCommutative c).isMedial

/-- Characterization of `θ_S` for Construction 3.2: the `θ_S`-classes are
`A` and `B`. -/
theorem constr2_rightRegKernel_iff {A B : Type*} [Semigroup B]
    (c : ZeroTwoClassAlg A B) (x y : Constr2Semigroup c) :
    rightRegKernel (Constr2Semigroup c) x y ↔
      (x.toSum.isLeft ∧ y.toSum.isLeft) ∨ (x.toSum.isRight ∧ y.toSum.isRight) := by
  have hsep : ∀ (a : A) (b : B), ¬ rightRegKernel (Constr2Semigroup c)
      (Constr2Semigroup.inl a) (Constr2Semigroup.inr b) := by
    intro a b hker
    rw [rightRegKernel_iff] at hker
    rcases c.nontriv with ⟨a', ha'⟩ | ⟨b', hb'⟩
    · have h : c.alpha a' = (c.beta a' : B) :=
        Sum.inr.inj (congrArg Constr2Semigroup.toSum (hker (Constr2Semigroup.inl a')))
      exact ha' h
    · have h : c.gamma b' = (c.retractB b' : B) :=
        Sum.inr.inj (congrArg Constr2Semigroup.toSum (hker (Constr2Semigroup.inr b')))
      exact hb' h
  rcases x with ⟨a₁ | b₁⟩ <;> rcases y with ⟨a₂ | b₂⟩
  · simp only [Sum.isLeft_inl, Sum.isRight_inl, rightRegKernel_iff]
    refine ⟨fun _ ↦ Or.inl ⟨trivial, trivial⟩, fun _ s ↦ ?_⟩
    rcases s with ⟨a | b⟩ <;> rfl
  · simp only [Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr]
    exact ⟨fun h ↦ False.elim (hsep a₁ b₂ h), fun h ↦ by simp at h⟩
  · simp only [Sum.isLeft_inr, Sum.isLeft_inl, Sum.isRight_inr, Sum.isRight_inl]
    exact ⟨fun h ↦ False.elim (hsep a₂ b₁ ((rightRegKernel _).symm h)), fun h ↦ by simp at h⟩
  · simp only [Sum.isLeft_inr, Sum.isRight_inr, rightRegKernel_iff]
    refine ⟨fun _ ↦ Or.inr ⟨trivial, trivial⟩, fun _ s ↦ ?_⟩
    rcases s with ⟨a | b⟩ <;> rfl

/-- The index of `θ_S` in Construction 3.2 equals `2`. -/
theorem constr2_natCard_rightRegKernel_eq_two {A B : Type*} [Semigroup B]
    [Nonempty A] [Nonempty B] (c : ZeroTwoClassAlg A B) :
    Nat.card (rightRegKernel (Constr2Semigroup c)).Quotient = 2 :=
  natCard_quotient_eq_two_of_sum_equiv (Constr2Semigroup.equivSum c) (constr2_rightRegKernel_iff c)

/-- The factor semigroup `S / θ_S` in Construction 3.2 is isomorphic to a two-element zero
semigroup. -/
theorem constr2_quotient_mulEquiv_twoElemZeroSemigroup {A B : Type*} [Semigroup B]
    [Nonempty A] [Nonempty B] (c : ZeroTwoClassAlg A B) :
    Nonempty ((rightRegKernel (Constr2Semigroup c)).Quotient ≃* TwoElemZeroSemigroup) :=
  ⟨quotientMulEquivOfSumEquiv (Constr2Semigroup.equivSum c) (constr2_rightRegKernel_iff c)
    { toFun := fun b ↦ if b then .nonZero else .zero
      invFun := fun
        | .nonZero => true
        | .zero => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
    (fun x y ↦ by rcases x with ⟨a | b⟩ <;> rcases y with ⟨a' | b'⟩ <;> rfl)⟩

/-- Class cardinalities for Construction 3.2 (`A` and `B`). -/
theorem constr2_class_cards {A B : Type*} [Semigroup B]
    (c : ZeroTwoClassAlg A B) (a₀ : A) (b₀ : B) :
    Nat.card {x : Constr2Semigroup c //
      (x : (rightRegKernel (Constr2Semigroup c)).Quotient) =
        (Constr2Semigroup.inl (c := c) a₀ : (rightRegKernel (Constr2Semigroup c)).Quotient)} =
      Nat.card A ∧
    Nat.card {x : Constr2Semigroup c //
      (x : (rightRegKernel (Constr2Semigroup c)).Quotient) =
        (Constr2Semigroup.inr (c := c) b₀ : (rightRegKernel (Constr2Semigroup c)).Quotient)} =
      Nat.card B :=
  ⟨natCard_left_class_eq (Constr2Semigroup.equivSum c) (constr2_rightRegKernel_iff c) a₀,
   natCard_right_class_eq (Constr2Semigroup.equivSum c) (constr2_rightRegKernel_iff c) b₀⟩

/-- Example 2 algebraic parameters: `A = {a}` (`Unit`) and
`B = {b, 0}` (`TwoElemZeroSemigroup`). -/
def example2Alg : ZeroTwoClassAlg Unit TwoElemZeroSemigroup where
  idealB :=
    { carrier := {.zero}
      nonempty' := ⟨.zero, rfl⟩
      mul_left_mem' := fun _ _ ↦ rfl
      mul_right_mem' := fun _ _ ↦ rfl }
  leftZeroB := fun x _ ↦ Subtype.ext x.2.symm
  zeroQuotB := ⟨(.zero : TwoElemZeroSemigroup), fun x y ↦ by
    induction x using Con.induction_on with
    | H x =>
      induction y using Con.induction_on with
      | H y =>
        rw [← Con.coe_mul, Con.eq]
        exact Or.inr ⟨rfl, rfl⟩⟩
  retractB :=
    { toFun := fun _ ↦ ⟨.zero, rfl⟩
      map_mul' := fun _ _ ↦ rfl }
  retractB_fix := fun x ↦ Subtype.ext x.2.symm
  alpha := fun _ ↦ .nonZero
  beta := fun _ ↦ ⟨.zero, rfl⟩
  gamma :=
    { toFun := fun _ ↦ .zero
      map_mul' := fun _ _ ↦ rfl }
  gamma_fix := fun x ↦ x.2.symm
  nontriv := Or.inl ⟨(), by decide⟩
  eq_one_left := fun _ ↦ rfl
  eq_one_right := fun _ ↦ rfl
  eq_two_left := fun _ ↦ rfl
  eq_two_right := fun _ ↦ rfl

/-- Verification of every Cayley-table entry in Table 2. -/
theorem example2_cayley_table :
    let a : Constr2Semigroup example2Alg := Constr2Semigroup.inl ()
    let b : Constr2Semigroup example2Alg := Constr2Semigroup.inr .nonZero
    let z : Constr2Semigroup example2Alg := Constr2Semigroup.inr .zero
    a * a = b ∧ a * b = z ∧ a * z = z ∧
    b * a = z ∧ b * b = z ∧ b * z = z ∧
    z * a = z ∧ z * b = z ∧ z * z = z := by
  decide

end Construction2

/-! ### Construction 3.3: two-element group quotient -/

section Construction3

/-- Algebraic ingredients for Construction 3.3: a retract ideal extension
`A` of a left zero semigroup `idealA` by a zero semigroup, a nonempty set `B`, and maps
`α : A → B` and `γ : B → idealA` satisfying `(3.1)` and `(3.2)`, with `β := α ∘ γ`. -/
structure GroupTwoClassAlg (A B : Type*) [Semigroup A] where
  /-- Left-zero retract ideal `E_A` of `A`. -/
  idealA : TwoSidedIdeal A
  /-- `E_A` is a left zero semigroup. -/
  leftZeroA : IsLeftZeroSemigroup idealA
  /-- The Rees quotient `A / E_A` is a zero semigroup. -/
  zeroQuotA : IsZeroSemigroup (ReesQuotient idealA)
  /-- Retract homomorphism `φ_A : A →ₙ* E_A`. -/
  retractA : A →ₙ* idealA
  /-- `φ_A` fixes every element of `E_A`. -/
  retractA_fix : ∀ e : idealA, retractA e = e
  /-- Map `α : A → B`. -/
  alpha : A → B
  /-- Map `γ : B → E_A`. -/
  gamma : B → idealA
  /-- Equation `(3.1)`: `α ∘ φ_A = α`. -/
  eq_one : ∀ a : A, alpha (retractA a) = alpha a
  /-- Equation `(3.2)`: `γ ∘ α = φ_A`. -/
  eq_two : ∀ a : A, gamma (alpha a) = retractA a

/-- Equation `(\ref{beta})`: `β := α ∘ γ : B → B`. -/
def GroupTwoClassAlg.beta {A B : Type*} [Semigroup A] (c : GroupTwoClassAlg A B) (b : B) : B :=
  c.alpha (c.gamma b)

theorem GroupTwoClassAlg.eq_three {A B : Type*} [Semigroup A]
    (c : GroupTwoClassAlg A B) (a : A) :
    c.beta (c.alpha a) = c.alpha a := by
  dsimp only [GroupTwoClassAlg.beta]
  rw [c.eq_two, c.eq_one]

theorem GroupTwoClassAlg.eq_four {A B : Type*} [Semigroup A]
    (c : GroupTwoClassAlg A B) (b : B) :
    c.gamma (c.beta b) = c.gamma b := by
  dsimp only [GroupTwoClassAlg.beta]
  rw [c.eq_two, c.retractA_fix]

theorem GroupTwoClassAlg.beta_idem {A B : Type*} [Semigroup A]
    (c : GroupTwoClassAlg A B) (b : B) :
    c.beta (c.beta b) = c.beta b := by
  dsimp only [GroupTwoClassAlg.beta]
  rw [c.eq_two, c.retractA_fix]

/-- The semigroup `(S; *)` on `A ⊕ B` defined in Construction 3.3. -/
@[ext]
structure Constr3Semigroup {A B : Type*} [Semigroup A] (c : GroupTwoClassAlg A B) where
  /-- Underlying element of `A ⊕ B`. -/
  toSum : A ⊕ B
  deriving DecidableEq

namespace Constr3Semigroup

/-- Embedding of `A` into `Constr3Semigroup c`. -/
def inl {A B : Type*} [Semigroup A] {c : GroupTwoClassAlg A B} (a : A) : Constr3Semigroup c :=
  ⟨Sum.inl a⟩

/-- Embedding of `B` into `Constr3Semigroup c`. -/
def inr {A B : Type*} [Semigroup A] {c : GroupTwoClassAlg A B} (b : B) : Constr3Semigroup c :=
  ⟨Sum.inr b⟩

/-- Equivalence `Constr3Semigroup c ≃ A ⊕ B`. -/
def equivSum {A B : Type*} [Semigroup A] (c : GroupTwoClassAlg A B) :
    Constr3Semigroup c ≃ A ⊕ B where
  toFun := Constr3Semigroup.toSum
  invFun := Constr3Semigroup.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance {A B : Type*} [Semigroup A] [Fintype A] [Fintype B] (c : GroupTwoClassAlg A B) :
    Fintype (Constr3Semigroup c) :=
  Fintype.ofEquiv (A ⊕ B) (equivSum c).symm

instance {A B : Type*} [Semigroup A] (c : GroupTwoClassAlg A B) :
    Mul (Constr3Semigroup c) where
  mul x y :=
    match x.toSum, y.toSum with
    | Sum.inl a, Sum.inl _ => inl (c.retractA a)
    | Sum.inl a, Sum.inr _ => inr (c.alpha a)
    | Sum.inr b, Sum.inl _ => inr (c.beta b)
    | Sum.inr b, Sum.inr _ => inl (c.gamma b)

@[simp]
theorem mk_inl {A B : Type*} [Semigroup A] {c : GroupTwoClassAlg A B} (a : A) :
    (⟨Sum.inl a⟩ : Constr3Semigroup c) = inl a :=
  rfl

@[simp]
theorem mk_inr {A B : Type*} [Semigroup A] {c : GroupTwoClassAlg A B} (b : B) :
    (⟨Sum.inr b⟩ : Constr3Semigroup c) = inr b :=
  rfl

@[simp]
theorem inl_mul_inl {A B : Type*} [Semigroup A] {c : GroupTwoClassAlg A B} (a₁ a₂ : A) :
    (inl (c := c) a₁) * (inl (c := c) a₂) = inl (c := c) (c.retractA a₁) :=
  rfl

@[simp]
theorem inl_mul_inr {A B : Type*} [Semigroup A] {c : GroupTwoClassAlg A B} (a : A) (b : B) :
    (inl (c := c) a) * (inr (c := c) b) = inr (c := c) (c.alpha a) :=
  rfl

@[simp]
theorem inr_mul_inl {A B : Type*} [Semigroup A] {c : GroupTwoClassAlg A B} (b : B) (a : A) :
    (inr (c := c) b) * (inl (c := c) a) = inr (c := c) (c.beta b) :=
  rfl

@[simp]
theorem inr_mul_inr {A B : Type*} [Semigroup A] {c : GroupTwoClassAlg A B} (b₁ b₂ : B) :
    (inr (c := c) b₁) * (inr (c := c) b₂) = inl (c := c) (c.gamma b₁) :=
  rfl

instance {A B : Type*} [Semigroup A] (c : GroupTwoClassAlg A B) :
    Semigroup (Constr3Semigroup c) where
  mul_assoc x y z := by
    rcases x with ⟨a | b⟩ <;> rcases y with ⟨a' | b'⟩ <;> rcases z with ⟨a'' | b''⟩
    · simp [c.retractA_fix]
    · simp [c.eq_one]
    · simp [c.eq_three]
    · simp [c.eq_two]
    · simp [c.beta_idem]
    · simp [c.eq_four]
    · simp [c.retractA_fix]
    · simp [GroupTwoClassAlg.beta]

end Constr3Semigroup

/-- Construction 3.3 produces a right commutative semigroup. -/
theorem constr3_isRightCommutative {A B : Type*} [Semigroup A] (c : GroupTwoClassAlg A B) :
    IsRightCommutative (Constr3Semigroup c) := by
  rintro ⟨a | b⟩ ⟨a' | b'⟩ ⟨a'' | b''⟩ <;>
    simp only [Constr3Semigroup.mk_inl, Constr3Semigroup.mk_inr,
      Constr3Semigroup.inl_mul_inl, Constr3Semigroup.inl_mul_inr,
      Constr3Semigroup.inr_mul_inl, Constr3Semigroup.inr_mul_inr,
      c.retractA_fix, c.eq_one, c.eq_two, GroupTwoClassAlg.beta]

/-- Construction 3.3 produces a medial semigroup. -/
theorem constr3_isMedial {A B : Type*} [Semigroup A] (c : GroupTwoClassAlg A B) :
    IsMedial (Constr3Semigroup c) :=
  (constr3_isRightCommutative c).isMedial

/-- Characterization of `θ_S` for Construction 3.3: the `θ_S`-classes are
`A` and `B`. -/
theorem constr3_rightRegKernel_iff {A B : Type*} [Semigroup A]
    [Nonempty A] (c : GroupTwoClassAlg A B) (x y : Constr3Semigroup c) :
    rightRegKernel (Constr3Semigroup c) x y ↔
      (x.toSum.isLeft ∧ y.toSum.isLeft) ∨ (x.toSum.isRight ∧ y.toSum.isRight) :=
  rightRegKernel_iff_of_sum_equiv (Constr3Semigroup.equivSum c)
    (fun s _ _ ↦ by rcases s with ⟨a | b⟩ <;> rfl)
    (fun s _ _ ↦ by rcases s with ⟨a | b⟩ <;> rfl)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    x y

/-- The index of `θ_S` in Construction 3.3 equals `2`. -/
theorem constr3_natCard_rightRegKernel_eq_two {A B : Type*} [Semigroup A]
    [Nonempty A] [Nonempty B] (c : GroupTwoClassAlg A B) :
    Nat.card (rightRegKernel (Constr3Semigroup c)).Quotient = 2 :=
  natCard_quotient_eq_two_of_sum_equiv (Constr3Semigroup.equivSum c) (constr3_rightRegKernel_iff c)

/-- The factor semigroup `S / θ_S` in Construction 3.3 is isomorphic to a two-element group. -/
theorem constr3_quotient_mulEquiv_twoElemGroup {A B : Type*} [Semigroup A]
    [Nonempty A] [Nonempty B] (c : GroupTwoClassAlg A B) :
    Nonempty ((rightRegKernel (Constr3Semigroup c)).Quotient ≃* TwoElemGroup) :=
  ⟨quotientMulEquivOfSumEquiv (Constr3Semigroup.equivSum c) (constr3_rightRegKernel_iff c)
    { toFun := fun b ↦ if b then .one else .inv
      invFun := fun
        | .one => true
        | .inv => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
    (fun x y ↦ by rcases x with ⟨a | b⟩ <;> rcases y with ⟨a' | b'⟩ <;> rfl)⟩

/-- Class cardinalities for Construction 3.3 (`A` and `B`). -/
theorem constr3_class_cards {A B : Type*} [Semigroup A]
    [Nonempty A] (c : GroupTwoClassAlg A B) (a₀ : A) (b₀ : B) :
    Nat.card {x : Constr3Semigroup c //
      (x : (rightRegKernel (Constr3Semigroup c)).Quotient) =
        (Constr3Semigroup.inl (c := c) a₀ : (rightRegKernel (Constr3Semigroup c)).Quotient)} =
      Nat.card A ∧
    Nat.card {x : Constr3Semigroup c //
      (x : (rightRegKernel (Constr3Semigroup c)).Quotient) =
        (Constr3Semigroup.inr (c := c) b₀ : (rightRegKernel (Constr3Semigroup c)).Quotient)} =
      Nat.card B :=
  ⟨natCard_left_class_eq (Constr3Semigroup.equivSum c) (constr3_rightRegKernel_iff c) a₀,
   natCard_right_class_eq (Constr3Semigroup.equivSum c) (constr3_rightRegKernel_iff c) b₀⟩

/-- Local semigroup structure on `Unit` for Example 3. -/
local instance instSemigroupUnit : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

/-- Example 3 algebraic parameters: `A = {e}` (`Unit`) and
`B = {x, y}` (`Bool`). -/
def example3Alg : GroupTwoClassAlg Unit Bool where
  idealA :=
    { carrier := Set.univ
      nonempty' := ⟨(), trivial⟩
      mul_left_mem' := fun _ _ ↦ trivial
      mul_right_mem' := fun _ _ ↦ trivial }
  leftZeroA := fun _ _ ↦ rfl
  zeroQuotA := ⟨(() : Unit), fun x y ↦ by
    induction x using Con.induction_on with
    | H x =>
      induction y using Con.induction_on with
      | H y =>
        rw [← Con.coe_mul, Con.eq]
        exact Or.inr ⟨trivial, trivial⟩⟩
  retractA :=
    { toFun := fun _ ↦ ⟨(), trivial⟩
      map_mul' := fun _ _ ↦ rfl }
  retractA_fix := fun _ ↦ rfl
  alpha := fun _ ↦ true
  gamma := fun _ ↦ ⟨(), trivial⟩
  eq_one := fun _ ↦ rfl
  eq_two := fun _ ↦ rfl

/-- Verification of every Cayley-table entry in Table 3. -/
theorem example3_cayley_table :
    let e : Constr3Semigroup example3Alg := Constr3Semigroup.inl ()
    let x : Constr3Semigroup example3Alg := Constr3Semigroup.inr true
    let y : Constr3Semigroup example3Alg := Constr3Semigroup.inr false
    e * e = e ∧ e * x = x ∧ e * y = x ∧
    x * e = x ∧ x * x = e ∧ x * y = e ∧
    y * e = x ∧ y * x = e ∧ y * y = e := by
  decide

end Construction3

/-! ### Construction 3.4: two-element right zero semigroup quotient -/

section Construction4

/-- Algebraic ingredients for Construction 3.4: two retract ideal extensions
`A` (of a left zero semigroup `idealA` by a zero semigroup) and `B` (of a left zero semigroup
`idealB` by a zero semigroup), together with homomorphisms `α : A →ₙ* idealB` and
`β : B →ₙ* idealA` satisfying equations `(4.1)`–`(4.4)`. -/
structure RightZeroTwoClassAlg (A B : Type*) [Semigroup A] [Semigroup B] where
  /-- Left-zero retract ideal `E_A` of `A`. -/
  idealA : TwoSidedIdeal A
  /-- `E_A` is a left zero semigroup. -/
  leftZeroA : IsLeftZeroSemigroup idealA
  /-- The Rees quotient `A / E_A` is a zero semigroup. -/
  zeroQuotA : IsZeroSemigroup (ReesQuotient idealA)
  /-- Retract homomorphism `φ_A : A →ₙ* E_A`. -/
  retractA : A →ₙ* idealA
  /-- `φ_A` fixes every element of `E_A`. -/
  retractA_fix : ∀ e : idealA, retractA e = e
  /-- Left-zero retract ideal `E_B` of `B`. -/
  idealB : TwoSidedIdeal B
  /-- `E_B` is a left zero semigroup. -/
  leftZeroB : IsLeftZeroSemigroup idealB
  /-- The Rees quotient `B / E_B` is a zero semigroup. -/
  zeroQuotB : IsZeroSemigroup (ReesQuotient idealB)
  /-- Retract homomorphism `φ_B : B →ₙ* E_B`. -/
  retractB : B →ₙ* idealB
  /-- `φ_B` fixes every element of `E_B`. -/
  retractB_fix : ∀ f : idealB, retractB f = f
  /-- Homomorphism `α : A →ₙ* E_B`. -/
  alpha : A →ₙ* idealB
  /-- Homomorphism `β : B →ₙ* E_A`. -/
  beta : B →ₙ* idealA
  /-- Equation `(4.1)` left part: `α ∘ φ_A = α`. -/
  eq_one_left : ∀ a : A, alpha (retractA a) = alpha a
  /-- Equation `(4.1)` right part: `φ_B ∘ α = α`. -/
  eq_one_right : ∀ a : A, retractB (alpha a) = alpha a
  /-- Equation `(4.2)` left part: `β ∘ φ_B = β`. -/
  eq_two_left : ∀ b : B, beta (retractB b) = beta b
  /-- Equation `(4.2)` right part: `φ_A ∘ β = β`. -/
  eq_two_right : ∀ b : B, retractA (beta b) = beta b
  /-- Equation `(4.3)`: `α ∘ β = φ_B`. -/
  eq_three : ∀ b : B, alpha (beta b) = retractB b
  /-- Equation `(4.4)`: `β ∘ α = φ_A`. -/
  eq_four : ∀ a : A, beta (alpha a) = retractA a

/-- The semigroup `(S; ⋆)` on `A ⊕ B` defined in Construction 3.4. -/
@[ext]
structure Constr4Semigroup {A B : Type*} [Semigroup A] [Semigroup B]
    (c : RightZeroTwoClassAlg A B) where
  /-- Underlying element of `A ⊕ B`. -/
  toSum : A ⊕ B
  deriving DecidableEq

namespace Constr4Semigroup

/-- Embedding of `A` into `Constr4Semigroup c`. -/
def inl {A B : Type*} [Semigroup A] [Semigroup B] {c : RightZeroTwoClassAlg A B} (a : A) :
    Constr4Semigroup c :=
  ⟨Sum.inl a⟩

/-- Embedding of `B` into `Constr4Semigroup c`. -/
def inr {A B : Type*} [Semigroup A] [Semigroup B] {c : RightZeroTwoClassAlg A B} (b : B) :
    Constr4Semigroup c :=
  ⟨Sum.inr b⟩

/-- Equivalence `Constr4Semigroup c ≃ A ⊕ B`. -/
def equivSum {A B : Type*} [Semigroup A] [Semigroup B] (c : RightZeroTwoClassAlg A B) :
    Constr4Semigroup c ≃ A ⊕ B where
  toFun := Constr4Semigroup.toSum
  invFun := Constr4Semigroup.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance {A B : Type*} [Semigroup A] [Semigroup B] [Fintype A] [Fintype B]
    (c : RightZeroTwoClassAlg A B) : Fintype (Constr4Semigroup c) :=
  Fintype.ofEquiv (A ⊕ B) (equivSum c).symm

instance {A B : Type*} [Semigroup A] [Semigroup B] (c : RightZeroTwoClassAlg A B) :
    Mul (Constr4Semigroup c) where
  mul x y :=
    match x.toSum, y.toSum with
    | Sum.inl a, Sum.inl _ => inl (c.retractA a)
    | Sum.inl a, Sum.inr _ => inr (c.alpha a)
    | Sum.inr b, Sum.inl _ => inl (c.beta b)
    | Sum.inr b, Sum.inr _ => inr (c.retractB b)

@[simp]
theorem mk_inl {A B : Type*} [Semigroup A] [Semigroup B] {c : RightZeroTwoClassAlg A B}
    (a : A) : (⟨Sum.inl a⟩ : Constr4Semigroup c) = inl a :=
  rfl

@[simp]
theorem mk_inr {A B : Type*} [Semigroup A] [Semigroup B] {c : RightZeroTwoClassAlg A B}
    (b : B) : (⟨Sum.inr b⟩ : Constr4Semigroup c) = inr b :=
  rfl

@[simp]
theorem inl_mul_inl {A B : Type*} [Semigroup A] [Semigroup B] {c : RightZeroTwoClassAlg A B}
    (a₁ a₂ : A) :
    (inl (c := c) a₁) * (inl (c := c) a₂) = inl (c := c) (c.retractA a₁) :=
  rfl

@[simp]
theorem inl_mul_inr {A B : Type*} [Semigroup A] [Semigroup B] {c : RightZeroTwoClassAlg A B}
    (a : A) (b : B) :
    (inl (c := c) a) * (inr (c := c) b) = inr (c := c) (c.alpha a) :=
  rfl

@[simp]
theorem inr_mul_inl {A B : Type*} [Semigroup A] [Semigroup B] {c : RightZeroTwoClassAlg A B}
    (b : B) (a : A) :
    (inr (c := c) b) * (inl (c := c) a) = inl (c := c) (c.beta b) :=
  rfl

@[simp]
theorem inr_mul_inr {A B : Type*} [Semigroup A] [Semigroup B] {c : RightZeroTwoClassAlg A B}
    (b₁ b₂ : B) :
    (inr (c := c) b₁) * (inr (c := c) b₂) = inr (c := c) (c.retractB b₁) :=
  rfl

instance {A B : Type*} [Semigroup A] [Semigroup B] (c : RightZeroTwoClassAlg A B) :
    Semigroup (Constr4Semigroup c) where
  mul_assoc x y z := by
    rcases x with ⟨a | b⟩ <;> rcases y with ⟨a' | b'⟩ <;> rcases z with ⟨a'' | b''⟩
    · simp [c.retractA_fix]
    · simp [c.eq_one_left]
    · simp [c.eq_four]
    · simp [c.eq_one_right]
    · simp [c.eq_two_right]
    · simp [c.eq_three]
    · simp [c.eq_two_left]
    · simp [c.retractB_fix]

end Constr4Semigroup

/-- Construction 3.4 produces a medial semigroup. -/
theorem constr4_isMedial {A B : Type*} [Semigroup A] [Semigroup B]
    (c : RightZeroTwoClassAlg A B) : IsMedial (Constr4Semigroup c) := by
  rintro ⟨a | b⟩ ⟨a' | b'⟩ ⟨a'' | b''⟩ ⟨a''' | b'''⟩ <;>
    simp only [Constr4Semigroup.mk_inl, Constr4Semigroup.mk_inr,
      Constr4Semigroup.inl_mul_inl, Constr4Semigroup.inl_mul_inr,
      Constr4Semigroup.inr_mul_inl, Constr4Semigroup.inr_mul_inr,
      c.retractA_fix, c.eq_one_left, c.eq_four, c.eq_one_right,
      c.eq_three, c.eq_two_left, c.retractB_fix]

/-- Characterization of `θ_S` for Construction 3.4: the `θ_S`-classes are
`A` and `B`. -/
theorem constr4_rightRegKernel_iff {A B : Type*} [Semigroup A] [Semigroup B]
    [Nonempty A] (c : RightZeroTwoClassAlg A B) (x y : Constr4Semigroup c) :
    rightRegKernel (Constr4Semigroup c) x y ↔
      (x.toSum.isLeft ∧ y.toSum.isLeft) ∨ (x.toSum.isRight ∧ y.toSum.isRight) :=
  rightRegKernel_iff_of_sum_equiv (Constr4Semigroup.equivSum c)
    (fun s _ _ ↦ by rcases s with ⟨a | b⟩ <;> rfl)
    (fun s _ _ ↦ by rcases s with ⟨a | b⟩ <;> rfl)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    x y

/-- The index of `θ_S` in Construction 3.4 equals `2`. -/
theorem constr4_natCard_rightRegKernel_eq_two {A B : Type*} [Semigroup A] [Semigroup B]
    [Nonempty A] [Nonempty B] (c : RightZeroTwoClassAlg A B) :
    Nat.card (rightRegKernel (Constr4Semigroup c)).Quotient = 2 :=
  natCard_quotient_eq_two_of_sum_equiv (Constr4Semigroup.equivSum c) (constr4_rightRegKernel_iff c)

/-- The factor semigroup `S / θ_S` in Construction 3.4 is isomorphic to a two-element right zero
semigroup. -/
theorem constr4_quotient_mulEquiv_twoElemRightZeroSemigroup
    {A B : Type*} [Semigroup A] [Semigroup B] [Nonempty A] [Nonempty B]
    (c : RightZeroTwoClassAlg A B) :
    Nonempty ((rightRegKernel (Constr4Semigroup c)).Quotient ≃* TwoElemRightZeroSemigroup) :=
  ⟨quotientMulEquivOfSumEquiv (Constr4Semigroup.equivSum c) (constr4_rightRegKernel_iff c)
    { toFun := fun b ↦ if b then .fst else .snd
      invFun := fun
        | .fst => true
        | .snd => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
    (fun x y ↦ by rcases x with ⟨a | b⟩ <;> rcases y with ⟨a' | b'⟩ <;> rfl)⟩

/-- Class cardinalities for Construction 3.4 (`A` and `B`). -/
theorem constr4_class_cards {A B : Type*} [Semigroup A] [Semigroup B]
    [Nonempty A] (c : RightZeroTwoClassAlg A B) (a₀ : A) (b₀ : B) :
    Nat.card {x : Constr4Semigroup c //
      (x : (rightRegKernel (Constr4Semigroup c)).Quotient) =
        (Constr4Semigroup.inl (c := c) a₀ : (rightRegKernel (Constr4Semigroup c)).Quotient)} =
      Nat.card A ∧
    Nat.card {x : Constr4Semigroup c //
      (x : (rightRegKernel (Constr4Semigroup c)).Quotient) =
        (Constr4Semigroup.inr (c := c) b₀ : (rightRegKernel (Constr4Semigroup c)).Quotient)} =
      Nat.card B :=
  ⟨natCard_left_class_eq (Constr4Semigroup.equivSum c) (constr4_rightRegKernel_iff c) a₀,
   natCard_right_class_eq (Constr4Semigroup.equivSum c) (constr4_rightRegKernel_iff c) b₀⟩

/-- Example 4 algebraic parameters: `A = {e, f}` and `B = {g, h}`
(`TwoElemLeftZero`). -/
def example4Alg : RightZeroTwoClassAlg TwoElemLeftZero TwoElemLeftZero where
  idealA :=
    { carrier := Set.univ
      nonempty' := ⟨.e, trivial⟩
      mul_left_mem' := fun _ _ ↦ trivial
      mul_right_mem' := fun _ _ ↦ trivial }
  leftZeroA := fun _ _ ↦ rfl
  zeroQuotA := ⟨(.e : TwoElemLeftZero), fun x y ↦ by
    induction x using Con.induction_on with
    | H x =>
      induction y using Con.induction_on with
      | H y =>
        rw [← Con.coe_mul, Con.eq]
        exact Or.inr ⟨trivial, trivial⟩⟩
  retractA :=
    { toFun := fun x ↦ ⟨x, trivial⟩
      map_mul' := fun _ _ ↦ rfl }
  retractA_fix := fun _ ↦ rfl
  idealB :=
    { carrier := Set.univ
      nonempty' := ⟨.e, trivial⟩
      mul_left_mem' := fun _ _ ↦ trivial
      mul_right_mem' := fun _ _ ↦ trivial }
  leftZeroB := fun _ _ ↦ rfl
  zeroQuotB := ⟨(.e : TwoElemLeftZero), fun x y ↦ by
    induction x using Con.induction_on with
    | H x =>
      induction y using Con.induction_on with
      | H y =>
        rw [← Con.coe_mul, Con.eq]
        exact Or.inr ⟨trivial, trivial⟩⟩
  retractB :=
    { toFun := fun x ↦ ⟨x, trivial⟩
      map_mul' := fun _ _ ↦ rfl }
  retractB_fix := fun _ ↦ rfl
  alpha :=
    { toFun := fun x ↦ ⟨x, trivial⟩
      map_mul' := fun _ _ ↦ rfl }
  beta :=
    { toFun := fun x ↦ ⟨x, trivial⟩
      map_mul' := fun _ _ ↦ rfl }
  eq_one_left := fun _ ↦ rfl
  eq_one_right := fun _ ↦ rfl
  eq_two_left := fun _ ↦ rfl
  eq_two_right := fun _ ↦ rfl
  eq_three := fun _ ↦ rfl
  eq_four := fun _ ↦ rfl

/-- Verification of every Cayley-table entry in Table 4. -/
theorem example4_cayley_table :
    let e : Constr4Semigroup example4Alg := Constr4Semigroup.inl .e
    let f : Constr4Semigroup example4Alg := Constr4Semigroup.inl .f
    let g : Constr4Semigroup example4Alg := Constr4Semigroup.inr .e
    let h : Constr4Semigroup example4Alg := Constr4Semigroup.inr .f
    e * e = e ∧ e * f = e ∧ e * g = g ∧ e * h = g ∧
    f * e = f ∧ f * f = f ∧ f * g = h ∧ f * h = h ∧
    g * e = e ∧ g * f = e ∧ g * g = g ∧ g * h = g ∧
    h * e = f ∧ h * f = f ∧ h * g = h ∧ h * h = h := by
  decide

end Construction4

end Papers.arxiv_2310_10281
