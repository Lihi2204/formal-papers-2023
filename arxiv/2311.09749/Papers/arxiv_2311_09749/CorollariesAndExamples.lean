module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Hosseini, Wu Jing, "Commuting Jordan
   derivations on triangular rings are zero", arXiv:2311.09749,
   https://arxiv.org/abs/2311.09749. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_09749/README.md.
-/

public import Papers.arxiv_2311_09749.MainTheorem
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Examples and Corollaries for Commuting Jordan Derivations on Triangular Rings

This module formalizes all examples and corollaries in Section 2 of `arXiv:2311.09749`
(lines 529–652):

1. **Example 1** (lines 529–567): given an associative ring `R` in which every element squares to
   zero (`∀ x : R, x * x = 0`) while some product `r₁ * r₂ ≠ 0`, the subring `Example1Subring R`
   of `3 × 3` strictly upper-triangular matrices `[[0, a, b], [0, 0, a], [0, 0, 0]]` and its
   annihilator bimodule `AnnihilatorIdeal (Example1Subring R)` form a triangular ring admitting a
   nonzero commuting Jordan derivation `example1Delta`. We also construct an explicit concrete
   instance `Example1BaseRing` over `ℤ` verifying that the hypotheses of Theorem 2 are not
   superfluous.
2. **Corollary 1** (lines 571–573): if `TriangularRing A M B` is commutative under the hypotheses
   of Theorem 2, then every Jordan derivation on `TriangularRing A M B` is identically zero.
3. **Corollary 2** (lines 575–588): every commuting Jordan higher derivation `{d_n}_{n ≥ 0}` on
   `TriangularRing A M B` under the hypotheses of Theorem 2 satisfies `d n = 0` for all `n > 0`.
4. **Corollary 3** (lines 590–595): if `B₀ ∈ TriangularRing A M B` satisfies `⁅⁅x, B₀⁆, x⁆ = 0` for
   all `x : TriangularRing A M B` under the hypotheses of Theorem 2, then `B₀` lies in the center
   `NonUnitalSubring.center (TriangularRing A M B)`.
5. **Corollary 4** (lines 599–634): if `d : A →+ A` and `D : B →+ B` are commuting Jordan
   derivations and `G : M →+ M` satisfies
   `G (a • m + op b • m) = (2 : ℕ) • (d a • m) + (2 : ℕ) • (op b • G m) =`
   `(2 : ℕ) • (a • G m) + (2 : ℕ) • (op (D b) • m)` for all `a : A`, `b : B`, `m : M`, then
   `d = 0`, `D = 0`, and `G = 0`.
6. **Example 2** (lines 637–652): the non-unital `2 × 2` scalar matrix ring
   `Example2Ring` (`{ diag(2n, 2n) : n ∈ ℤ }`) acting on the upper-triangular `2 × 2` integer
   matrix bimodule `Example2Bimodule` (`{ [[i, j], [0, k]] : i, j, k ∈ ℤ }`) satisfies every
   hypothesis of Theorem 2 without possessing a multiplicative identity.

## Main declarations

* `Example1Subring`, `AnnihilatorIdeal`, `example1DeltaAux`, `example1Delta`,
  `example1Delta_ne_zero`, `Example1BaseRing`: Example 1 and its concrete `ℤ`-realization.
* `corollary1`, `IsCommutingJordanHigherDerivation`, `corollary2`, `corollary3`, `corollary4`:
  Corollaries 1–4.
* `Example2Ring`, `Example2Bimodule`, `example2_commuting_jordan_derivation_eq_zero`: Example 2.

## Source correspondence

* `main.tex`:
  * Section 2, Example 1 (lines 529–567) — `Example1Subring`, `AnnihilatorIdeal`,
    `example1DeltaAux`, `example1Delta`, `example1Delta_ne_zero`, `Example1BaseRing`.
  * Section 2, Corollary 1 (lines 571–573) — `corollary1`.
  * Section 2, Corollary 2 (lines 575–588) — `IsCommutingJordanHigherDerivation`, `corollary2`.
  * Section 2, Corollary 3 (lines 590–595) — `corollary3`.
  * Section 2, Corollary 4 (lines 599–634) — `corollary4`.
  * Section 2, Example 2 (lines 637–652) — `Example2Ring`, `Example2Bimodule`,
    `example2_commuting_jordan_derivation_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09749

open MulOpposite

universe u v w

/-! ### 1. Example 1 (`main.tex` lines 529–567) -/

section Example1

/-- The two-sided annihilator ideal `ann(S) = { x : S | ∀ y, x * y = 0 ∧ y * x = 0 }` of a
non-unital associative ring `S`, viewed as a carrier for `(S, S)`-bimodule structures. -/
@[ext]
structure AnnihilatorIdeal (S : Type u) [NonUnitalRing S] where
  /-- Underlying element of `S`. -/
  val : S
  /-- `val` annihilates every element of `S` on both sides. -/
  ann : ∀ y : S, val * y = 0 ∧ y * val = 0

namespace AnnihilatorIdeal

variable {S : Type u} [NonUnitalRing S]

instance instZero : Zero (AnnihilatorIdeal S) :=
  ⟨⟨0, fun y ↦ ⟨zero_mul y, mul_zero y⟩⟩⟩

instance instAdd : Add (AnnihilatorIdeal S) :=
  ⟨fun x y ↦ ⟨x.val + y.val, fun z ↦
    ⟨by rw [right_distrib, (x.ann z).1, (y.ann z).1, add_zero],
     by rw [left_distrib, (x.ann z).2, (y.ann z).2, add_zero]⟩⟩⟩

instance instNeg : Neg (AnnihilatorIdeal S) :=
  ⟨fun x ↦ ⟨-x.val, fun z ↦
    ⟨by rw [neg_mul, (x.ann z).1, neg_zero],
     by rw [mul_neg, (x.ann z).2, neg_zero]⟩⟩⟩

instance instSub : Sub (AnnihilatorIdeal S) :=
  ⟨fun x y ↦ ⟨x.val - y.val, fun z ↦
    ⟨by rw [sub_mul, (x.ann z).1, (y.ann z).1, sub_zero],
     by rw [mul_sub, (x.ann z).2, (y.ann z).2, sub_zero]⟩⟩⟩

instance instNSmul : SMul ℕ (AnnihilatorIdeal S) :=
  ⟨fun n x ↦ ⟨n • x.val, fun z ↦
    ⟨by
      induction n with
      | zero => simp only [zero_nsmul, zero_mul]
      | succ n ih => simp only [succ_nsmul, right_distrib, ih, (x.ann z).1, add_zero],
     by
      induction n with
      | zero => simp only [zero_nsmul, mul_zero]
      | succ n ih => simp only [succ_nsmul, left_distrib, ih, (x.ann z).2, add_zero]⟩⟩⟩

instance instZSmul : SMul ℤ (AnnihilatorIdeal S) :=
  ⟨fun n x ↦ ⟨n • x.val, fun z ↦
    ⟨by
      induction n using Int.induction_on with
      | zero => simp only [zero_zsmul, zero_mul]
      | succ n ih => simp only [add_zsmul, one_zsmul, right_distrib, ih, (x.ann z).1, add_zero]
      | pred n ih =>
          rw [neg_zsmul, neg_mul] at ih
          rw [sub_eq_add_neg, add_zsmul, neg_zsmul, neg_one_zsmul, right_distrib, neg_mul, ih,
            neg_mul, (x.ann z).1, neg_zero, add_zero],
     by
      induction n using Int.induction_on with
      | zero => simp only [zero_zsmul, mul_zero]
      | succ n ih => simp only [add_zsmul, one_zsmul, left_distrib, ih, (x.ann z).2, add_zero]
      | pred n ih =>
          rw [neg_zsmul, mul_neg] at ih
          rw [sub_eq_add_neg, add_zsmul, neg_zsmul, neg_one_zsmul, left_distrib, mul_neg, ih,
            mul_neg, (x.ann z).2, neg_zero, add_zero]⟩⟩⟩

instance instAddCommGroup : AddCommGroup (AnnihilatorIdeal S) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul n x := n • x
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  zsmul n x := n • x
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.val
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.val
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

/-- Left multiplication of `S` on `AnnihilatorIdeal S` (identically zero by definition of
annihilator). -/
instance instLeftSMul : SMul S (AnnihilatorIdeal S) :=
  ⟨fun s x ↦ ⟨s * x.val, fun y ↦ by rw [(x.ann s).2]; exact ⟨zero_mul y, mul_zero y⟩⟩⟩

/-- Right multiplication of `S` on `AnnihilatorIdeal S` via `Sᵐᵒᵖ` (identically zero). -/
instance instRightSMul : SMul Sᵐᵒᵖ (AnnihilatorIdeal S) :=
  ⟨fun s x ↦ ⟨x.val * s.unop, fun y ↦ by rw [(x.ann s.unop).1]; exact ⟨zero_mul y, mul_zero y⟩⟩⟩

@[simp]
theorem smul_eq_zero (s : S) (x : AnnihilatorIdeal S) : s • x = 0 := by
  ext
  exact (x.ann s).2

@[simp]
theorem op_smul_eq_zero (s : Sᵐᵒᵖ) (x : AnnihilatorIdeal S) : s • x = 0 := by
  ext
  exact (x.ann s.unop).1

instance instLeftNonUnitalModule : NonUnitalModule S (AnnihilatorIdeal S) where
  smul_add _ _ _ := by simp only [smul_eq_zero, add_zero]
  smul_zero _ := by simp only [smul_eq_zero]
  mul_smul _ _ _ := by simp only [smul_eq_zero]
  add_smul _ _ _ := by simp only [smul_eq_zero, add_zero]

instance instRightNonUnitalModule : NonUnitalModule Sᵐᵒᵖ (AnnihilatorIdeal S) where
  smul_add _ _ _ := by simp only [op_smul_eq_zero, add_zero]
  smul_zero _ := by simp only [op_smul_eq_zero]
  mul_smul _ _ _ := by simp only [op_smul_eq_zero]
  add_smul _ _ _ := by simp only [op_smul_eq_zero, add_zero]

instance instSMulCommClass : SMulCommClass S Sᵐᵒᵖ (AnnihilatorIdeal S) where
  smul_comm _ _ _ := by simp only [smul_eq_zero, op_smul_eq_zero]

end AnnihilatorIdeal

/-- The ring `𝔄 = { [[0, a, b], [0, 0, a], [0, 0, 0]] : a, b ∈ R }` of Example 1
(`main.tex` lines 530–536), parameterized by `(a, b) : R × R`. -/
@[ext]
structure Example1Subring (R : Type u) where
  /-- Superdiagonal entry `a` in positions `(1, 2)` and `(2, 3)`. -/
  superDiag : R
  /-- Corner entry `b` in position `(1, 3)`. -/
  corner : R

namespace Example1Subring

variable {R : Type u} [NonUnitalRing R]

instance instZero : Zero (Example1Subring R) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (Example1Subring R) :=
  ⟨fun x y ↦ ⟨x.superDiag + y.superDiag, x.corner + y.corner⟩⟩
instance instNeg : Neg (Example1Subring R) := ⟨fun x ↦ ⟨-x.superDiag, -x.corner⟩⟩
instance instSub : Sub (Example1Subring R) :=
  ⟨fun x y ↦ ⟨x.superDiag - y.superDiag, x.corner - y.corner⟩⟩
instance instNSmul : SMul ℕ (Example1Subring R) :=
  ⟨fun n x ↦ ⟨n • x.superDiag, n • x.corner⟩⟩
instance instZSmul : SMul ℤ (Example1Subring R) :=
  ⟨fun n x ↦ ⟨n • x.superDiag, n • x.corner⟩⟩
instance instMul : Mul (Example1Subring R) :=
  ⟨fun x y ↦ ⟨0, x.superDiag * y.superDiag⟩⟩

@[simp] theorem zero_superDiag : (0 : Example1Subring R).superDiag = 0 := rfl
@[simp] theorem zero_corner : (0 : Example1Subring R).corner = 0 := rfl
@[simp] theorem add_superDiag (x y : Example1Subring R) :
    (x + y).superDiag = x.superDiag + y.superDiag := rfl
@[simp] theorem add_corner (x y : Example1Subring R) :
    (x + y).corner = x.corner + y.corner := rfl
@[simp] theorem neg_superDiag (x : Example1Subring R) : (-x).superDiag = -x.superDiag := rfl
@[simp] theorem neg_corner (x : Example1Subring R) : (-x).corner = -x.corner := rfl
@[simp] theorem sub_superDiag (x y : Example1Subring R) :
    (x - y).superDiag = x.superDiag - y.superDiag := rfl
@[simp] theorem sub_corner (x y : Example1Subring R) :
    (x - y).corner = x.corner - y.corner := rfl
@[simp] theorem nsmul_superDiag (n : ℕ) (x : Example1Subring R) :
    (n • x).superDiag = n • x.superDiag := rfl
@[simp] theorem nsmul_corner (n : ℕ) (x : Example1Subring R) :
    (n • x).corner = n • x.corner := rfl
@[simp] theorem zsmul_superDiag (n : ℤ) (x : Example1Subring R) :
    (n • x).superDiag = n • x.superDiag := rfl
@[simp] theorem zsmul_corner (n : ℤ) (x : Example1Subring R) :
    (n • x).corner = n • x.corner := rfl
@[simp] theorem mul_superDiag (x y : Example1Subring R) :
    (x * y).superDiag = 0 := rfl
@[simp] theorem mul_corner (x y : Example1Subring R) :
    (x * y).corner = x.superDiag * y.superDiag := rfl

instance instAddCommGroup : AddCommGroup (Example1Subring R) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero _ := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [succ_nsmul]
  zsmul n x := n • x
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' n x := by
    ext
    · exact SubNegMonoid.zsmul_succ' n x.superDiag
    · exact SubNegMonoid.zsmul_succ' n x.corner
  zsmul_neg' n x := by
    ext
    · exact SubNegMonoid.zsmul_neg' n x.superDiag
    · exact SubNegMonoid.zsmul_neg' n x.corner
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

instance instNonUnitalRing : NonUnitalRing (Example1Subring R) where
  left_distrib _ _ _ := by ext <;> simp [left_distrib]
  right_distrib _ _ _ := by ext <;> simp [right_distrib]
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp

/-- Characterization of `AnnihilatorIdeal (Example1Subring R)`: an element `x` lies in
`ann(𝔄)` iff `x.superDiag` annihilates `R` on both sides (`main.tex` lines 538–543). -/
theorem mem_annihilator_iff (x : Example1Subring R) :
    (∀ y : Example1Subring R, x * y = 0 ∧ y * x = 0) ↔
      (∀ r : R, x.superDiag * r = 0 ∧ r * x.superDiag = 0) := by
  constructor
  · intro h r
    have hr := h ⟨r, 0⟩
    exact ⟨congrArg corner hr.1, congrArg corner hr.2⟩
  · intro h y
    constructor
    · ext
      · rfl
      · exact (h y.superDiag).1
    · ext
      · rfl
      · exact (h y.superDiag).2

end Example1Subring

/-- The auxiliary map `δ : 𝔄 →+ 𝔄` sending `[[0, a, b], [0, 0, a], [0, 0, 0]]` to
`[[0, a, 0], [0, 0, a], [0, 0, 0]]` in Example 1 (`main.tex` lines 543–552). -/
@[expose] def example1DeltaAux (R : Type u) [NonUnitalRing R] :
    Example1Subring R →+ Example1Subring R where
  toFun x := ⟨x.superDiag, 0⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

@[simp]
theorem example1DeltaAux_superDiag {R : Type u} [NonUnitalRing R] (x : Example1Subring R) :
    (example1DeltaAux R x).superDiag = x.superDiag := rfl

@[simp]
theorem example1DeltaAux_corner {R : Type u} [NonUnitalRing R] (x : Example1Subring R) :
    (example1DeltaAux R x).corner = 0 := rfl

/-- When `∀ r : R, r * r = 0`, `example1DeltaAux R` is a Jordan derivation on
`Example1Subring R`. -/
theorem example1DeltaAux_isJordanDerivation {R : Type u} [NonUnitalRing R]
    (hsq : ∀ r : R, r * r = 0) :
    IsJordanDerivation (example1DeltaAux R) := by
  rw [isJordanDerivation_iff]
  intro x
  ext <;> simp [hsq x.superDiag]

/-- When `∀ r : R, r * r = 0`, `example1DeltaAux R` is a commuting map on `Example1Subring R`. -/
theorem example1DeltaAux_isCommutingMap {R : Type u} [NonUnitalRing R]
    (hsq : ∀ r : R, r * r = 0) :
    IsCommutingMap (example1DeltaAux R) := by
  rw [isCommutingMap_iff_mul_eq]
  intro x
  ext <;> simp [hsq x.superDiag]

/-- The additive map `Δ : Tri(𝔄, ann(𝔄), 𝔄) →+ Tri(𝔄, ann(𝔄), 𝔄)` sending
`[[A, X], [0, B]]` to `[[δ(A), 0], [0, 0]]` in Example 1 (`main.tex` lines 559–566). -/
@[expose] def example1Delta (R : Type u) [NonUnitalRing R] :
    TriangularRing (Example1Subring R)
        (AnnihilatorIdeal (Example1Subring R)) (Example1Subring R) →+
      TriangularRing (Example1Subring R)
        (AnnihilatorIdeal (Example1Subring R)) (Example1Subring R) where
  toFun x := ⟨example1DeltaAux R x.topLeft, 0, 0⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

@[simp]
theorem example1Delta_topLeft {R : Type u} [NonUnitalRing R]
    (x : TriangularRing (Example1Subring R)
      (AnnihilatorIdeal (Example1Subring R)) (Example1Subring R)) :
    (example1Delta R x).topLeft = example1DeltaAux R x.topLeft := rfl

@[simp]
theorem example1Delta_topRight {R : Type u} [NonUnitalRing R]
    (x : TriangularRing (Example1Subring R)
      (AnnihilatorIdeal (Example1Subring R)) (Example1Subring R)) :
    (example1Delta R x).topRight = 0 := rfl

@[simp]
theorem example1Delta_botRight {R : Type u} [NonUnitalRing R]
    (x : TriangularRing (Example1Subring R)
      (AnnihilatorIdeal (Example1Subring R)) (Example1Subring R)) :
    (example1Delta R x).botRight = 0 := rfl

/-- `example1Delta R` is a Jordan derivation whenever every element of `R` squares to zero
(`main.tex` line 566). -/
theorem example1Delta_isJordanDerivation {R : Type u} [NonUnitalRing R]
    (hsq : ∀ r : R, r * r = 0) :
    IsJordanDerivation (example1Delta R) := by
  rw [isJordanDerivation_iff]
  intro x
  refine TriangularRing.ext ?_ ?_ ?_
  · exact (isJordanDerivation_iff _).mp (example1DeltaAux_isJordanDerivation hsq) x.topLeft
  · simp only [TriangularRing.add_topRight, TriangularRing.mul_topRight, example1Delta_topRight,
      example1Delta_botRight, AnnihilatorIdeal.smul_eq_zero, AnnihilatorIdeal.op_smul_eq_zero,
      add_zero]
  · simp only [TriangularRing.add_botRight, TriangularRing.mul_botRight, example1Delta_botRight,
      mul_zero, zero_mul, add_zero]

/-- `example1Delta R` is a commuting map whenever every element of `R` squares to zero
(`main.tex` line 566). -/
theorem example1Delta_isCommutingMap {R : Type u} [NonUnitalRing R]
    (hsq : ∀ r : R, r * r = 0) :
    IsCommutingMap (example1Delta R) := by
  rw [isCommutingMap_iff_mul_eq]
  intro x
  refine TriangularRing.ext ?_ ?_ ?_
  · exact isCommutingMap_iff_mul_eq.mp (example1DeltaAux_isCommutingMap hsq) x.topLeft
  · simp only [TriangularRing.mul_topRight, example1Delta_topRight, example1Delta_botRight,
      AnnihilatorIdeal.smul_eq_zero, AnnihilatorIdeal.op_smul_eq_zero, add_zero]
  · simp only [TriangularRing.mul_botRight, example1Delta_botRight, mul_zero, zero_mul]

/-- If `R` has a nonzero product `r₁ * r₂ ≠ 0`, then `example1Delta R` is nonzero
(`main.tex` lines 529, 566). -/
theorem example1Delta_ne_zero {R : Type u} [NonUnitalRing R]
    (hprod : ∃ r₁ r₂ : R, r₁ * r₂ ≠ 0) :
    example1Delta R ≠ 0 := by
  rcases hprod with ⟨r₁, r₂, hr⟩
  intro hzero
  have hr₁ : r₁ ≠ 0 := fun h ↦ hr (by rw [h, zero_mul])
  have heval := congrArg (fun f ↦ (f (TriangularRing.diagTopLeft ⟨r₁, 0⟩)).topLeft.superDiag) hzero
  simp only [example1Delta_topLeft, TriangularRing.diagTopLeft_topLeft, example1DeltaAux_superDiag,
    AddMonoidHom.zero_apply, TriangularRing.zero_topLeft, Example1Subring.zero_superDiag] at heval
  exact hr₁ heval

/-- Concrete 3-dimensional skew-product ring `ℤ × ℤ × ℤ` with
`(x₁, x₂, x₃) * (y₁, y₂, y₃) = (0, 0, x₁ * y₂ - x₂ * y₁)`, realizing the base ring `R` of
Example 1 (`∀ x, x * x = 0` and `∃ r₁ r₂, r₁ * r₂ ≠ 0`). -/
@[ext]
structure Example1BaseRing where
  /-- First generator coordinate. -/
  x₁ : ℤ
  /-- Second generator coordinate. -/
  x₂ : ℤ
  /-- Central product coordinate. -/
  x₃ : ℤ

namespace Example1BaseRing

instance instZero : Zero Example1BaseRing := ⟨⟨0, 0, 0⟩⟩
instance instAdd : Add Example1BaseRing :=
  ⟨fun a b ↦ ⟨a.x₁ + b.x₁, a.x₂ + b.x₂, a.x₃ + b.x₃⟩⟩
instance instNeg : Neg Example1BaseRing := ⟨fun a ↦ ⟨-a.x₁, -a.x₂, -a.x₃⟩⟩
instance instSub : Sub Example1BaseRing :=
  ⟨fun a b ↦ ⟨a.x₁ - b.x₁, a.x₂ - b.x₂, a.x₃ - b.x₃⟩⟩
instance instNSmul : SMul ℕ Example1BaseRing :=
  ⟨fun n a ↦ ⟨n • a.x₁, n • a.x₂, n • a.x₃⟩⟩
instance instZSmul : SMul ℤ Example1BaseRing :=
  ⟨fun n a ↦ ⟨n • a.x₁, n • a.x₂, n • a.x₃⟩⟩
instance instMul : Mul Example1BaseRing :=
  ⟨fun a b ↦ ⟨0, 0, a.x₁ * b.x₂ - a.x₂ * b.x₁⟩⟩

@[simp] theorem zero_x₁ : (0 : Example1BaseRing).x₁ = 0 := rfl
@[simp] theorem zero_x₂ : (0 : Example1BaseRing).x₂ = 0 := rfl
@[simp] theorem zero_x₃ : (0 : Example1BaseRing).x₃ = 0 := rfl
@[simp] theorem add_x₁ (a b : Example1BaseRing) : (a + b).x₁ = a.x₁ + b.x₁ := rfl
@[simp] theorem add_x₂ (a b : Example1BaseRing) : (a + b).x₂ = a.x₂ + b.x₂ := rfl
@[simp] theorem add_x₃ (a b : Example1BaseRing) : (a + b).x₃ = a.x₃ + b.x₃ := rfl
@[simp] theorem neg_x₁ (a : Example1BaseRing) : (-a).x₁ = -a.x₁ := rfl
@[simp] theorem neg_x₂ (a : Example1BaseRing) : (-a).x₂ = -a.x₂ := rfl
@[simp] theorem neg_x₃ (a : Example1BaseRing) : (-a).x₃ = -a.x₃ := rfl
@[simp] theorem sub_x₁ (a b : Example1BaseRing) : (a - b).x₁ = a.x₁ - b.x₁ := rfl
@[simp] theorem sub_x₂ (a b : Example1BaseRing) : (a - b).x₂ = a.x₂ - b.x₂ := rfl
@[simp] theorem sub_x₃ (a b : Example1BaseRing) : (a - b).x₃ = a.x₃ - b.x₃ := rfl
@[simp] theorem nsmul_x₁ (n : ℕ) (a : Example1BaseRing) : (n • a).x₁ = n • a.x₁ := rfl
@[simp] theorem nsmul_x₂ (n : ℕ) (a : Example1BaseRing) : (n • a).x₂ = n • a.x₂ := rfl
@[simp] theorem nsmul_x₃ (n : ℕ) (a : Example1BaseRing) : (n • a).x₃ = n • a.x₃ := rfl
@[simp] theorem zsmul_x₁ (n : ℤ) (a : Example1BaseRing) : (n • a).x₁ = n • a.x₁ := rfl
@[simp] theorem zsmul_x₂ (n : ℤ) (a : Example1BaseRing) : (n • a).x₂ = n • a.x₂ := rfl
@[simp] theorem zsmul_x₃ (n : ℤ) (a : Example1BaseRing) : (n • a).x₃ = n • a.x₃ := rfl
@[simp] theorem mul_x₁ (a b : Example1BaseRing) : (a * b).x₁ = 0 := rfl
@[simp] theorem mul_x₂ (a b : Example1BaseRing) : (a * b).x₂ = 0 := rfl
@[simp] theorem mul_x₃ (a b : Example1BaseRing) : (a * b).x₃ = a.x₁ * b.x₂ - a.x₂ * b.x₁ := rfl

instance instAddCommGroup : AddCommGroup Example1BaseRing where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul n a := n • a
  nsmul_zero _ := by ext <;> simp
  nsmul_succ n a := by ext <;> simp <;> ring
  zsmul n a := n • a
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' n a := by
    ext
    · exact SubNegMonoid.zsmul_succ' n a.x₁
    · exact SubNegMonoid.zsmul_succ' n a.x₂
    · exact SubNegMonoid.zsmul_succ' n a.x₃
  zsmul_neg' n a := by
    ext
    · exact SubNegMonoid.zsmul_neg' n a.x₁
    · exact SubNegMonoid.zsmul_neg' n a.x₂
    · exact SubNegMonoid.zsmul_neg' n a.x₃
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

instance instNonUnitalRing : NonUnitalRing Example1BaseRing where
  left_distrib _ _ _ :=
    Example1BaseRing.ext rfl rfl (by simp only [mul_x₃, add_x₁, add_x₂, add_x₃]; ring)
  right_distrib _ _ _ :=
    Example1BaseRing.ext rfl rfl (by simp only [mul_x₃, add_x₁, add_x₂, add_x₃]; ring)
  zero_mul _ :=
    Example1BaseRing.ext rfl rfl
      (by simp only [mul_x₃, zero_x₁, zero_x₂, zero_x₃, zero_mul, sub_self])
  mul_zero _ :=
    Example1BaseRing.ext rfl rfl
      (by simp only [mul_x₃, zero_x₁, zero_x₂, zero_x₃, mul_zero, sub_self])
  mul_assoc _ _ _ :=
    Example1BaseRing.ext rfl rfl
      (by simp only [mul_x₁, mul_x₂, mul_x₃, zero_mul, mul_zero, sub_self])

/-- Every element of `Example1BaseRing` has square zero. -/
theorem sq_eq_zero (x : Example1BaseRing) : x * x = 0 :=
  Example1BaseRing.ext rfl rfl (by simp only [mul_x₃, zero_x₃]; ring)

/-- `Example1BaseRing` admits nonzero products. -/
theorem exists_mul_ne_zero : ∃ r₁ r₂ : Example1BaseRing, r₁ * r₂ ≠ 0 := by
  refine ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, fun h ↦ ?_⟩
  have hx := congrArg x₃ h
  simp only [mul_x₃, zero_x₃] at hx
  omega

end Example1BaseRing

/-- Concrete realization of Example 1: on
`TriangularRing (Example1Subring Example1BaseRing)` with annihilator bimodule
`AnnihilatorIdeal (Example1Subring Example1BaseRing)`, `example1Delta Example1BaseRing` is a
nonzero commuting Jordan derivation. -/
theorem example1_concrete_witness :
    IsJordanDerivation (example1Delta Example1BaseRing) ∧
      IsCommutingMap (example1Delta Example1BaseRing) ∧
      example1Delta Example1BaseRing ≠ 0 :=
  ⟨example1Delta_isJordanDerivation Example1BaseRing.sq_eq_zero,
   example1Delta_isCommutingMap Example1BaseRing.sq_eq_zero,
   example1Delta_ne_zero Example1BaseRing.exists_mul_ne_zero⟩

end Example1

/-! ### 2. Corollaries 1–4 (`main.tex` lines 571–634) -/

section Corollaries

variable {A : Type u} {M : Type v} {B : Type w}
  [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
  [NonUnitalModule A M] [NonUnitalModule Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- **Corollary 1** (`main.tex` lines 571–573): under the hypotheses of Theorem 2, if
`TriangularRing A M B` is commutative, then every Jordan derivation on `TriangularRing A M B`
is identically zero. -/
theorem corollary1 [IsTwoTorsionFree A] [IsTwoTorsionFree B]
    [IsTwoTorsionFree M] [IsLeftFaithfulAction A M] [IsRightFaithfulAction B M]
    [IsLeftNonDegenerateAction A M] [IsRightNonDegenerateAction B M]
    (hA : IsSemiprimeRing A ∨ IsConditionPRing A)
    (hB : IsSemiprimeRing B ∨ IsConditionPRing B)
    (hcomm : ∀ x y : TriangularRing A M B, x * y = y * x)
    {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) :
    Δ = 0 := by
  have hC : IsCommutingMap Δ :=
    isCommutingMap_iff_mul_eq.mpr fun x ↦ hcomm (Δ x) x
  exact theorem2 hA hB hJ hC

/-- A sequence `{d_n}_{n ≥ 0}` of additive maps on a non-unital ring `R` is a *commuting Jordan
higher derivation* (`main.tex` lines 575–577) if `d 0 = id`,
`d n (x * x) = ∑ k ∈ Finset.range (n + 1), d (n - k) x * d k x`, and each `d n` is a commuting
map on `R`. -/
structure IsCommutingJordanHigherDerivation (R : Type u) [NonUnitalRing R]
    (d : ℕ → R →+ R) : Prop where
  /-- Base normalization `d 0 x = x`. -/
  map_zero_index : ∀ x : R, d 0 x = x
  /-- Higher Jordan Leibniz rule `d n (x * x) = ∑ k = 0..n, d (n - k) x * d k x`. -/
  jordan_higher : ∀ (n : ℕ) (x : R),
    d n (x * x) = ∑ k ∈ Finset.range (n + 1), d (n - k) x * d k x
  /-- Each component `d n` is a commuting map on `R`. -/
  commuting : ∀ n : ℕ, IsCommutingMap (d n)

/-- **Corollary 2** (`main.tex` lines 575–588): under the hypotheses of Theorem 2, every
commuting Jordan higher derivation `{d_n}_{n ≥ 0}` on `TriangularRing A M B` satisfies `d n = 0`
for all `n > 0`. -/
theorem corollary2 [IsTwoTorsionFree A] [IsTwoTorsionFree B]
    [IsTwoTorsionFree M] [IsLeftFaithfulAction A M] [IsRightFaithfulAction B M]
    [IsLeftNonDegenerateAction A M] [IsRightNonDegenerateAction B M]
    (hA : IsSemiprimeRing A ∨ IsConditionPRing A)
    (hB : IsSemiprimeRing B ∨ IsConditionPRing B)
    {d : ℕ → TriangularRing A M B →+ TriangularRing A M B}
    (hd : IsCommutingJordanHigherDerivation (TriangularRing A M B) d)
    {n : ℕ} (hn : 0 < n) :
    d n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hJ : IsJordanDerivation (d (m + 1)) := by
      rw [isJordanDerivation_iff]
      intro x
      have hsum := hd.jordan_higher (m + 1) x
      rw [Finset.sum_range_succ, Nat.sub_self, hd.map_zero_index x,
        Finset.sum_range_succ', Nat.sub_zero, hd.map_zero_index x] at hsum
      have hmid : ∑ k ∈ Finset.range m, d (m + 1 - (k + 1)) x * d (k + 1) x = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_lt : k + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hk)
        have hdk : d (k + 1) = 0 := ih (k + 1) hk_lt (Nat.succ_pos k)
        simp only [hdk, AddMonoidHom.zero_apply, mul_zero]
      rw [hmid, zero_add, add_comm, Nat.add_comm 1 m] at hsum
      exact hsum
    exact theorem2 hA hB hJ (hd.commuting (m + 1))

/-- **Corollary 3** (`main.tex` lines 590–595): under the hypotheses of Theorem 2, if
`B₀ : TriangularRing A M B` satisfies `⁅⁅x, B₀⁆, x⁆ = 0` for all `x : TriangularRing A M B`, then
`B₀` lies in the center `NonUnitalSubring.center (TriangularRing A M B)`. -/
theorem corollary3 [IsTwoTorsionFree A] [IsTwoTorsionFree B]
    [IsTwoTorsionFree M] [IsLeftFaithfulAction A M] [IsRightFaithfulAction B M]
    [IsLeftNonDegenerateAction A M] [IsRightNonDegenerateAction B M]
    (hA : IsSemiprimeRing A ∨ IsConditionPRing A)
    (hB : IsSemiprimeRing B ∨ IsConditionPRing B)
    (B₀ : TriangularRing A M B)
    (hcomm : ∀ x : TriangularRing A M B, ⁅⁅x, B₀⁆, x⁆ = 0) :
    B₀ ∈ NonUnitalSubring.center (TriangularRing A M B) := by
  let ΔB₀ : TriangularRing A M B →+ TriangularRing A M B :=
    { toFun := fun x ↦ ⁅x, B₀⁆
      map_zero' := by simp only [Ring.lie_def, zero_mul, mul_zero, sub_self]
      map_add' := fun x y ↦ by
        simp only [Ring.lie_def, right_distrib, left_distrib]
        abel }
  have hder : IsDerivation ΔB₀ := by
    rw [isDerivation_iff]
    intro x y
    simp only [ΔB₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Ring.lie_def]
    noncomm_ring
  have hC : IsCommutingMap ΔB₀ := (isCommutingMap_iff _).mpr hcomm
  have hzero : ΔB₀ = 0 := theorem2 hA hB hder.isJordanDerivation hC
  rw [NonUnitalSubring.mem_center_iff]
  intro x
  have hx := congrArg (fun f ↦ f x) hzero
  simp only [ΔB₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Ring.lie_def, sub_eq_zero,
    AddMonoidHom.zero_apply] at hx
  exact hx

/-- **Corollary 4** (`main.tex` lines 599–634): under the hypotheses of Theorem 2, if
`d : A →+ A` and `D : B →+ B` are commuting Jordan derivations and `G : M →+ M` satisfies
`G (a • m + op b • m) = (2 : ℕ) • (d a • m) + (2 : ℕ) • (op b • G m) =`
`(2 : ℕ) • (a • G m) + (2 : ℕ) • (op (D b) • m)` for all `a : A`, `b : B`, and `m : M`, then
`d = 0`, `D = 0`, and `G = 0`. -/
theorem corollary4 [IsTwoTorsionFree A] [IsTwoTorsionFree B]
    [IsTwoTorsionFree M] [IsLeftFaithfulAction A M] [IsRightFaithfulAction B M]
    [IsLeftNonDegenerateAction A M] [IsRightNonDegenerateAction B M]
    (hA : IsSemiprimeRing A ∨ IsConditionPRing A)
    (hB : IsSemiprimeRing B ∨ IsConditionPRing B)
    {d : A →+ A} {D : B →+ B} {G : M →+ M}
    (hdJ : IsJordanDerivation d) (hdC : IsCommutingMap d)
    (hDJ : IsJordanDerivation D) (hDC : IsCommutingMap D)
    (hG₁ : ∀ (a : A) (b : B) (m : M),
      G (a • m + MulOpposite.op b • m) =
        (2 : ℕ) • (d a • m) + (2 : ℕ) • (MulOpposite.op b • G m))
    (hG₂ : ∀ (a : A) (b : B) (m : M),
      G (a • m + MulOpposite.op b • m) =
        (2 : ℕ) • (a • G m) + (2 : ℕ) • (MulOpposite.op (D b) • m)) :
    d = 0 ∧ D = 0 ∧ G = 0 := by
  let Δ : TriangularRing A M B →+ TriangularRing A M B :=
    { toFun := fun x ↦ ⟨d x.topLeft, G x.topRight, D x.botRight⟩
      map_zero' := by
        ext <;> simp only [TriangularRing.zero_topLeft, TriangularRing.zero_topRight,
          TriangularRing.zero_botRight, map_zero]
      map_add' := fun x y ↦ by
        ext <;> simp only [TriangularRing.add_topLeft, TriangularRing.add_topRight,
          TriangularRing.add_botRight, map_add] }
  have hΔJ : IsJordanDerivation Δ := by
    rw [isJordanDerivation_iff]
    intro x
    ext
    · exact (isJordanDerivation_iff _).mp hdJ x.topLeft
    · have h1 := hG₁ x.topLeft x.botRight x.topRight
      have h2 := hG₂ x.topLeft x.botRight x.topRight
      have hdouble : (2 : ℕ) • (Δ (x * x)).topRight =
          (2 : ℕ) • (Δ x * x + x * Δ x).topRight := by
        simp only [Δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, TriangularRing.mul_topRight,
          TriangularRing.add_topRight]
        rw [two_nsmul, two_nsmul]
        conv_lhs => lhs; rw [h1]
        conv_lhs => rhs; rw [h2]
        simp only [two_nsmul]
        abel
      exact IsTwoTorsionFree.eq_of_two_nsmul_eq hdouble
    · exact (isJordanDerivation_iff _).mp hDJ x.botRight
  have hΔC : IsCommutingMap Δ := by
    rw [isCommutingMap_iff_mul_eq]
    intro x
    ext
    · exact isCommutingMap_iff_mul_eq.mp hdC x.topLeft
    · have h12 := (hG₁ x.topLeft x.botRight x.topRight).symm.trans
        (hG₂ x.topLeft x.botRight x.topRight)
      have hdouble : (2 : ℕ) • (Δ x * x).topRight = (2 : ℕ) • (x * Δ x).topRight := by
        simp only [Δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, TriangularRing.mul_topRight]
        simp only [nsmul_add]
        exact h12
      exact IsTwoTorsionFree.eq_of_two_nsmul_eq hdouble
    · exact isCommutingMap_iff_mul_eq.mp hDC x.botRight
  have hΔ_zero : Δ = 0 := theorem2 hA hB hΔJ hΔC
  refine ⟨?_, ?_, ?_⟩
  · ext a
    exact congrArg (fun f ↦ (f (TriangularRing.diagTopLeft a)).topLeft) hΔ_zero
  · ext b
    exact congrArg (fun f ↦ (f (TriangularRing.diagBotRight b)).botRight) hΔ_zero
  · ext m
    exact congrArg (fun f ↦ (f (TriangularRing.offDiag m)).topRight) hΔ_zero

end Corollaries

/-! ### 3. Example 2 (`main.tex` lines 637–652) -/

section Example2

/-- The non-unital ring `𝒜 = ℬ = { [[2n, 0], [0, 2n]] : n ∈ ℤ }` from Example 2
(`main.tex` lines 639–643), parameterized by `n : ℤ` with multiplication
`n₁ * n₂ = 2 * n₁ * n₂`. -/
@[ext]
structure Example2Ring where
  /-- Integer parameter `n` corresponding to `diag(2n, 2n)`. -/
  param : ℤ

namespace Example2Ring

instance instZero : Zero Example2Ring := ⟨⟨0⟩⟩
instance instAdd : Add Example2Ring := ⟨fun a b ↦ ⟨a.param + b.param⟩⟩
instance instNeg : Neg Example2Ring := ⟨fun a ↦ ⟨-a.param⟩⟩
instance instSub : Sub Example2Ring := ⟨fun a b ↦ ⟨a.param - b.param⟩⟩
instance instNSmul : SMul ℕ Example2Ring := ⟨fun n a ↦ ⟨n • a.param⟩⟩
instance instZSmul : SMul ℤ Example2Ring := ⟨fun n a ↦ ⟨n • a.param⟩⟩
instance instMul : Mul Example2Ring := ⟨fun a b ↦ ⟨2 * a.param * b.param⟩⟩

@[simp] theorem zero_param : (0 : Example2Ring).param = 0 := rfl
@[simp] theorem add_param (a b : Example2Ring) : (a + b).param = a.param + b.param := rfl
@[simp] theorem neg_param (a : Example2Ring) : (-a).param = -a.param := rfl
@[simp] theorem sub_param (a b : Example2Ring) : (a - b).param = a.param - b.param := rfl
@[simp] theorem nsmul_param (n : ℕ) (a : Example2Ring) : (n • a).param = n • a.param := rfl
@[simp] theorem zsmul_param (n : ℤ) (a : Example2Ring) : (n • a).param = n • a.param := rfl
@[simp] theorem mul_param (a b : Example2Ring) : (a * b).param = 2 * a.param * b.param := rfl

instance instAddCommGroup : AddCommGroup Example2Ring where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul n a := n • a
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  zsmul n a := n • a
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.param
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.param
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

instance instNonUnitalRing : NonUnitalRing Example2Ring where
  left_distrib _ _ _ := by ext; simp; ring
  right_distrib _ _ _ := by ext; simp; ring
  zero_mul _ := by ext; simp
  mul_zero _ := by ext; simp
  mul_assoc _ _ _ := by ext; simp; ring

instance instIsTwoTorsionFree : IsTwoTorsionFree Example2Ring where
  two_nsmul_eq_zero a ha := by
    have h := congrArg param ha
    simp only [nsmul_param, nsmul_eq_mul, Nat.cast_ofNat, zero_param] at h
    ext
    simp only [zero_param]
    omega

/-- Embedding of `Example2Ring` into `Matrix (Fin 2) (Fin 2) ℤ` as `diag(2n, 2n)`. -/
def toMatrix (a : Example2Ring) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = j then 2 * a.param else 0

theorem toMatrix_injective : Function.Injective toMatrix := by
  intro a b h
  ext
  have h00 : toMatrix a 0 0 = toMatrix b 0 0 := congrFun (congrFun h 0) 0
  simp only [toMatrix, Matrix.of_apply, ↓reduceIte] at h00
  omega

theorem toMatrix_mul (a b : Example2Ring) :
    toMatrix (a * b) = toMatrix a * toMatrix b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix, Matrix.mul_apply] <;> ring

/-- `Example2Ring` has no two-sided multiplicative identity (`main.tex` line 644). -/
theorem no_twoSidedOne :
    ¬ ∃ e : Example2Ring, ∀ x : Example2Ring, e * x = x ∧ x * e = x := by
  rintro ⟨e, he⟩
  have h1 := congrArg param (he ⟨1⟩).1
  simp only [mul_param, mul_one] at h1
  omega

instance instIsSemiprimeRing : IsSemiprimeRing Example2Ring := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro a ha
  have h1 := congrArg param (ha ⟨1⟩)
  simp only [mul_param, mul_one, zero_param] at h1
  have hsq : a.param * a.param = 0 := by
    have h4 : 4 * (a.param * a.param) = 0 := by linarith
    omega
  ext
  simp only [zero_param]
  exact mul_eq_zero.mp hsq |>.elim id id

instance instIsConditionPRing : IsConditionPRing Example2Ring where
  eq_zero_of_mul_self_sandwich a ha := by
    have h1 := congrArg param (ha ⟨1⟩)
    simp only [mul_param, mul_one, zero_param] at h1
    ext
    simp only [zero_param]
    omega

end Example2Ring

/-- The upper-triangular integer matrix bimodule
`ℳ = { [[i, j], [0, k]] : i, j, k ∈ ℤ }` from Example 2 (`main.tex` lines 645–650). -/
@[ext]
structure Example2Bimodule where
  /-- Top-left entry `i`. -/
  topLeft : ℤ
  /-- Top-right entry `j`. -/
  topRight : ℤ
  /-- Bottom-right entry `k`. -/
  botRight : ℤ

namespace Example2Bimodule

instance instZero : Zero Example2Bimodule := ⟨⟨0, 0, 0⟩⟩
instance instAdd : Add Example2Bimodule :=
  ⟨fun x y ↦ ⟨x.topLeft + y.topLeft, x.topRight + y.topRight, x.botRight + y.botRight⟩⟩
instance instNeg : Neg Example2Bimodule :=
  ⟨fun x ↦ ⟨-x.topLeft, -x.topRight, -x.botRight⟩⟩
instance instSub : Sub Example2Bimodule :=
  ⟨fun x y ↦ ⟨x.topLeft - y.topLeft, x.topRight - y.topRight, x.botRight - y.botRight⟩⟩
instance instNSmul : SMul ℕ Example2Bimodule :=
  ⟨fun n x ↦ ⟨n • x.topLeft, n • x.topRight, n • x.botRight⟩⟩
instance instZSmul : SMul ℤ Example2Bimodule :=
  ⟨fun n x ↦ ⟨n • x.topLeft, n • x.topRight, n • x.botRight⟩⟩

@[simp] theorem zero_topLeft : (0 : Example2Bimodule).topLeft = 0 := rfl
@[simp] theorem zero_topRight : (0 : Example2Bimodule).topRight = 0 := rfl
@[simp] theorem zero_botRight : (0 : Example2Bimodule).botRight = 0 := rfl
@[simp] theorem add_topLeft (x y : Example2Bimodule) :
    (x + y).topLeft = x.topLeft + y.topLeft := rfl
@[simp] theorem add_topRight (x y : Example2Bimodule) :
    (x + y).topRight = x.topRight + y.topRight := rfl
@[simp] theorem add_botRight (x y : Example2Bimodule) :
    (x + y).botRight = x.botRight + y.botRight := rfl
@[simp] theorem neg_topLeft (x : Example2Bimodule) : (-x).topLeft = -x.topLeft := rfl
@[simp] theorem neg_topRight (x : Example2Bimodule) : (-x).topRight = -x.topRight := rfl
@[simp] theorem neg_botRight (x : Example2Bimodule) : (-x).botRight = -x.botRight := rfl
@[simp] theorem sub_topLeft (x y : Example2Bimodule) :
    (x - y).topLeft = x.topLeft - y.topLeft := rfl
@[simp] theorem sub_topRight (x y : Example2Bimodule) :
    (x - y).topRight = x.topRight - y.topRight := rfl
@[simp] theorem sub_botRight (x y : Example2Bimodule) :
    (x - y).botRight = x.botRight - y.botRight := rfl
@[simp] theorem nsmul_topLeft (n : ℕ) (x : Example2Bimodule) :
    (n • x).topLeft = n • x.topLeft := rfl
@[simp] theorem nsmul_topRight (n : ℕ) (x : Example2Bimodule) :
    (n • x).topRight = n • x.topRight := rfl
@[simp] theorem nsmul_botRight (n : ℕ) (x : Example2Bimodule) :
    (n • x).botRight = n • x.botRight := rfl
@[simp] theorem zsmul_topLeft (n : ℤ) (x : Example2Bimodule) :
    (n • x).topLeft = n • x.topLeft := rfl
@[simp] theorem zsmul_topRight (n : ℤ) (x : Example2Bimodule) :
    (n • x).topRight = n • x.topRight := rfl
@[simp] theorem zsmul_botRight (n : ℤ) (x : Example2Bimodule) :
    (n • x).botRight = n • x.botRight := rfl

instance instAddCommGroup : AddCommGroup Example2Bimodule where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero _ := by ext <;> simp
  nsmul_succ n x := by ext <;> simp <;> ring
  zsmul n x := n • x
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' n x := by
    ext
    · exact SubNegMonoid.zsmul_succ' n x.topLeft
    · exact SubNegMonoid.zsmul_succ' n x.topRight
    · exact SubNegMonoid.zsmul_succ' n x.botRight
  zsmul_neg' n x := by
    ext
    · exact SubNegMonoid.zsmul_neg' n x.topLeft
    · exact SubNegMonoid.zsmul_neg' n x.topRight
    · exact SubNegMonoid.zsmul_neg' n x.botRight
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

instance instIsTwoTorsionFree : IsTwoTorsionFree Example2Bimodule where
  two_nsmul_eq_zero x hx := by
    have h1 := congrArg topLeft hx
    have h2 := congrArg topRight hx
    have h3 := congrArg botRight hx
    simp only [nsmul_topLeft, nsmul_topRight, nsmul_botRight, nsmul_eq_mul, Nat.cast_ofNat,
      zero_topLeft, zero_topRight, zero_botRight] at h1 h2 h3
    ext <;> simp only [zero_topLeft, zero_topRight, zero_botRight] <;> omega

/-- Left multiplication of `Example2Ring` on `Example2Bimodule` corresponding to matrix product
`diag(2n, 2n) * [[i, j], [0, k]]`. -/
instance instLeftSMul : SMul Example2Ring Example2Bimodule :=
  ⟨fun a x ↦ ⟨2 * a.param * x.topLeft, 2 * a.param * x.topRight, 2 * a.param * x.botRight⟩⟩

/-- Right multiplication of `Example2Ring` on `Example2Bimodule` via `Example2Ringᵐᵒᵖ`
corresponding to `[[i, j], [0, k]] * diag(2n, 2n)`. -/
instance instRightSMul : SMul Example2Ringᵐᵒᵖ Example2Bimodule :=
  ⟨fun a x ↦ ⟨2 * a.unop.param * x.topLeft, 2 * a.unop.param * x.topRight,
    2 * a.unop.param * x.botRight⟩⟩

@[simp] theorem smul_topLeft (a : Example2Ring) (x : Example2Bimodule) :
    (a • x).topLeft = 2 * a.param * x.topLeft := rfl
@[simp] theorem smul_topRight (a : Example2Ring) (x : Example2Bimodule) :
    (a • x).topRight = 2 * a.param * x.topRight := rfl
@[simp] theorem smul_botRight (a : Example2Ring) (x : Example2Bimodule) :
    (a • x).botRight = 2 * a.param * x.botRight := rfl

@[simp] theorem op_smul_topLeft (a : Example2Ringᵐᵒᵖ) (x : Example2Bimodule) :
    (a • x).topLeft = 2 * a.unop.param * x.topLeft := rfl
@[simp] theorem op_smul_topRight (a : Example2Ringᵐᵒᵖ) (x : Example2Bimodule) :
    (a • x).topRight = 2 * a.unop.param * x.topRight := rfl
@[simp] theorem op_smul_botRight (a : Example2Ringᵐᵒᵖ) (x : Example2Bimodule) :
    (a • x).botRight = 2 * a.unop.param * x.botRight := rfl

instance instLeftNonUnitalModule : NonUnitalModule Example2Ring Example2Bimodule where
  smul_add _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring

instance instRightNonUnitalModule : NonUnitalModule Example2Ringᵐᵒᵖ Example2Bimodule where
  smul_add _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring

instance instSMulCommClass : SMulCommClass Example2Ring Example2Ringᵐᵒᵖ Example2Bimodule where
  smul_comm _ _ _ := by ext <;> simp <;> ring

/-- Embedding of `Example2Bimodule` into `Matrix (Fin 2) (Fin 2) ℤ` as `[[i, j], [0, k]]`. -/
def toMatrix (x : Example2Bimodule) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => x.topLeft
    | 0, 1 => x.topRight
    | 1, 1 => x.botRight
    | _, _ => 0

theorem toMatrix_injective : Function.Injective toMatrix := by
  intro x y h
  have h00 : toMatrix x 0 0 = toMatrix y 0 0 := congrFun (congrFun h 0) 0
  have h01 : toMatrix x 0 1 = toMatrix y 0 1 := congrFun (congrFun h 0) 1
  have h11 : toMatrix x 1 1 = toMatrix y 1 1 := congrFun (congrFun h 1) 1
  simp only [toMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one] at h00 h01 h11
  ext <;> assumption

theorem toMatrix_smul (a : Example2Ring) (x : Example2Bimodule) :
    toMatrix (a • x) = a.toMatrix * toMatrix x := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [toMatrix, Example2Ring.toMatrix, Matrix.mul_apply]

theorem toMatrix_op_smul (a : Example2Ringᵐᵒᵖ) (x : Example2Bimodule) :
    toMatrix (a • x) = toMatrix x * a.unop.toMatrix := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [toMatrix, Example2Ring.toMatrix, Matrix.mul_apply] <;> ring

instance instIsLeftFaithfulAction : IsLeftFaithfulAction Example2Ring Example2Bimodule where
  eq_zero_of_forall_smul_eq_zero a ha := by
    have h1 := congrArg topLeft (ha ⟨1, 0, 0⟩)
    simp only [smul_topLeft, mul_one, zero_topLeft] at h1
    ext
    simp only [Example2Ring.zero_param]
    omega

instance instIsRightFaithfulAction : IsRightFaithfulAction Example2Ring Example2Bimodule where
  eq_zero_of_forall_op_smul_eq_zero b hb := by
    have h1 := congrArg topLeft (hb ⟨1, 0, 0⟩)
    simp only [op_smul_topLeft, unop_op, mul_one, zero_topLeft] at h1
    ext
    simp only [Example2Ring.zero_param]
    omega

instance instIsLeftNonDegenerateAction :
    IsLeftNonDegenerateAction Example2Ring Example2Bimodule where
  eq_zero_of_forall_smul_eq_zero x hx := by
    have h := hx ⟨1⟩
    have h1 := congrArg topLeft h
    have h2 := congrArg topRight h
    have h3 := congrArg botRight h
    simp only [smul_topLeft, smul_topRight, smul_botRight, zero_topLeft, zero_topRight,
      zero_botRight] at h1 h2 h3
    ext <;> simp only [zero_topLeft, zero_topRight, zero_botRight] <;> omega

instance instIsRightNonDegenerateAction :
    IsRightNonDegenerateAction Example2Ring Example2Bimodule where
  eq_zero_of_forall_op_smul_eq_zero x hx := by
    have h := hx ⟨1⟩
    have h1 := congrArg topLeft h
    have h2 := congrArg topRight h
    have h3 := congrArg botRight h
    simp only [op_smul_topLeft, op_smul_topRight, op_smul_botRight, unop_op, zero_topLeft,
      zero_topRight, zero_botRight] at h1 h2 h3
    ext <;> simp only [zero_topLeft, zero_topRight, zero_botRight] <;> omega

end Example2Bimodule

/-- **Example 2 conclusion** (`main.tex` lines 637–652): the non-unital triangular ring
`TriangularRing Example2Ring Example2Bimodule Example2Ring` satisfies every hypothesis of
Theorem 2, and therefore every commuting Jordan derivation on it is identically zero. -/
theorem example2_commuting_jordan_derivation_eq_zero
    {Δ : TriangularRing Example2Ring Example2Bimodule Example2Ring →+
      TriangularRing Example2Ring Example2Bimodule Example2Ring}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) :
    Δ = 0 :=
  theorem2 (Or.inl Example2Ring.instIsSemiprimeRing)
    (Or.inl Example2Ring.instIsSemiprimeRing) hJ hC

end Example2

end Papers.arxiv_2311_09749
