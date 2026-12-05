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

public import Papers.arxiv_2311_09749.PreliminaryLemmas

import Mathlib.Tactic.Abel

/-!
# Main Theorem: Commuting Jordan Derivations on Triangular Rings Are Zero

This module formalizes **Theorem 2** of `arXiv:2311.09749` (lines 178–525), proving
that every commuting Jordan derivation `Δ : TriangularRing A M B →+ TriangularRing A M B` on a
(possibly non-unital) triangular ring `Tri(A, M, B)` is identically zero whenever:
1. `A` and `B` are 2-torsion-free associative rings, each of which is either semiprime or satisfies
   Condition (P) (covering all four combinations of semiprime / Condition (P) on `A` and `B`), and
2. `M` is a 2-torsion-free faithful `(A, B)`-bimodule (`IsLeftFaithfulAction A M` and
   `IsRightFaithfulAction B M`) that is also left and right non-degenerate
   (`IsLeftNonDegenerateAction A M` and `IsRightNonDegenerateAction B M`).

The formalization faithfully mirrors the six-step Peirce decomposition proof of the paper:
* **Step 1**: `(Δ (diagTopLeft a)).botRight = 0`, `(Δ (diagTopLeft a)).topRight = 0`, and
  `(Δ (diagBotRight b)).topLeft = 0`.
* **Step 2**: `(Δ (offDiag m)).topLeft ∈ Z(A)`, `(Δ (offDiag m)).topLeft = 0`, and
  `(Δ (diagTopLeft a)).topLeft = 0`.
* **Step 3**: `(Δ (diagBotRight b)).topRight = 0`.
* **Step 4**: `(Δ (offDiag m)).botRight ∈ Z(B)`, `(Δ (offDiag m)).botRight = 0`, and
  `(Δ (diagBotRight b)).botRight = 0`.
* **Step 5**: `(Δ (offDiag m)).topRight = 0`.
* **Step 6**: `Δ x = 0` for all
  `x = diagTopLeft x.topLeft + offDiag x.topRight + diagBotRight x.botRight`, so `Δ = 0`.

## Main declarations

* `theorem2_step1_i`, `theorem2_step1_ii`, `theorem2_step1_iii`: Step 1 Peirce vanishing lemmas.
* `theorem2_step2_center`, `theorem2_step2_i`, `theorem2_step2_ii`: Step 2 centrality and
  vanishing on `T₁₁` and `T₁₂`.
* `theorem2_step3`: Step 3 off-diagonal vanishing on `T₂₂`.
* `theorem2_step4_center`, `theorem2_step4_i`, `theorem2_step4_ii`: Step 4 centrality and
  vanishing on `T₂₂` and `T₁₂`.
* `theorem2_step5`: Step 5 off-diagonal vanishing on `T₁₂`.
* `theorem2_step6`, `theorem2`: main theorem showing `Δ = 0` across all four combinations of
  semiprimeness and Condition (P) on `A` and `B`.

## Source correspondence

* `main.tex` (Section 2, Theorem `\label{2}`, lines 178–525):
  * Step 1 (lines 185–229) — `theorem2_step1_i`, `theorem2_step1_ii`, `theorem2_step1_iii`.
  * Step 2 (lines 231–333) — `theorem2_step2_center`, `theorem2_step2_i`, `theorem2_step2_ii`.
  * Step 3 (lines 334–350) — `theorem2_step3`.
  * Step 4 (lines 351–478) — `theorem2_step4_center`, `theorem2_step4_i`, `theorem2_step4_ii`.
  * Step 5 (lines 479–516) — `theorem2_step5`.
  * Step 6 and Theorem `\label{2}` (lines 518–525) — `theorem2_step6`, `theorem2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09749

open MulOpposite TriangularRing

universe u v w

/-! ### Helper for Step 2 (ii) and Step 4 (ii) Across Both Semiprime and Condition (P) -/

section CommutingAnnihilatorHelper

/-- If `R` is an associative ring that is either semiprime or satisfies Condition (P), and
`F : R →+ R` is an additive map satisfying `F x * x = 0` and `x * F x = 0` for all `x : R`, then
`F = 0`. -/
private lemma eq_zero_of_mul_self_eq_zero_of_comm {R : Type u} [NonUnitalRing R]
    (hR : IsSemiprimeRing R ∨ IsConditionPRing R) {F : R →+ R}
    (hright : ∀ x : R, F x * x = 0) (hleft : ∀ x : R, x * F x = 0) : F = 0 := by
  rcases hR with hsp | hcp
  · exact @lemma2Star_right R _ hsp F hright
  · ext y
    refine hcp.eq_zero_of_mul_self_sandwich (F y) fun x ↦ ?_
    have hlin : x * F y + y * F x = 0 := by
      have hxy := hleft (x + y)
      rw [map_add, add_mul, mul_add, mul_add, hleft x, hleft y, zero_add, add_zero] at hxy
      exact hxy
    have hmul : x * F y * x + y * (F x * x) = 0 := by
      calc
        x * F y * x + y * (F x * x) = (x * F y + y * F x) * x := by
          rw [add_mul, mul_assoc, mul_assoc]
        _ = 0 * x := by rw [hlin]
        _ = 0 := zero_mul x
    rw [hright x, mul_zero, add_zero] at hmul
    exact hmul

end CommutingAnnihilatorHelper

/-! ### Step 1: Vanishing of Off-Block Projections of `Δ(T₁₁)` and `Δ(T₂₂)` -/

section Step1

variable {A : Type u} {M : Type v} {B : Type w}
  [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
  [NonUnitalModule A M] [NonUnitalModule Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

private lemma step1_identity {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (a : A) (b : B) :
    (2 : ℕ) • (Δ (diagTopLeft (M := M) (B := B) a) * diagBotRight b +
      Δ (diagBotRight (A := A) (M := M) b) * diagTopLeft a) = 0 := by
  have horth : diagTopLeft (M := M) (B := B) a * diagBotRight b +
      diagBotRight b * diagTopLeft a = 0 := by
    simp only [diagTopLeft_mul_diagBotRight, diagBotRight_mul_diagTopLeft, add_zero]
  have h1 := lemma1_ii hJ hC (diagTopLeft (M := M) (B := B) a) (diagBotRight b)
  rw [horth, map_zero] at h1
  exact h1.symm

/-- **Theorem 2, Step 1 (i)**: `(Δ (diagTopLeft a)).botRight = 0` for all `a : A`. -/
theorem theorem2_step1_i [IsTwoTorsionFree B]
    (hB : IsSemiprimeRing B ∨ IsConditionPRing B)
    {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (a : A) :
    (Δ (diagTopLeft (M := M) (B := B) a)).botRight = 0 := by
  refine eq_zero_of_forall_mul_right_eq_zero hB fun b ↦ ?_
  have hcomp := congrArg TriangularRing.botRight (step1_identity (M := M) hJ hC a b)
  simp only [nsmul_botRight, add_botRight, mul_botRight, diagBotRight_botRight,
    diagTopLeft_botRight, mul_zero, add_zero, zero_botRight] at hcomp
  exact IsTwoTorsionFree.two_nsmul_eq_zero _ hcomp

/-- **Theorem 2, Step 1 (ii)**: `(Δ (diagTopLeft a)).topRight = 0` for all `a : A`. -/
theorem theorem2_step1_ii [IsTwoTorsionFree M] [IsRightNonDegenerateAction B M]
    {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (a : A) :
    (Δ (diagTopLeft (M := M) (B := B) a)).topRight = 0 := by
  refine IsRightNonDegenerateAction.eq_zero_of_forall_op_smul_eq_zero (S := B) _ fun b ↦ ?_
  have hcomp := congrArg TriangularRing.topRight (step1_identity (M := M) hJ hC a b)
  simp only [nsmul_topRight, add_topRight, mul_topRight, diagBotRight_topRight,
    diagBotRight_botRight, diagTopLeft_topRight, diagTopLeft_botRight, smul_zero, op_zero,
    NonUnitalModule.zero_smul, zero_add, add_zero, zero_topRight] at hcomp
  exact IsTwoTorsionFree.two_nsmul_eq_zero _ hcomp

/-- **Theorem 2, Step 1 (iii)**: `(Δ (diagBotRight b)).topLeft = 0` for all `b : B`. -/
theorem theorem2_step1_iii [IsTwoTorsionFree A]
    (hA : IsSemiprimeRing A ∨ IsConditionPRing A)
    {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (b : B) :
    (Δ (diagBotRight (A := A) (M := M) b)).topLeft = 0 := by
  refine eq_zero_of_forall_mul_right_eq_zero hA fun a ↦ ?_
  have hcomp := congrArg TriangularRing.topLeft (step1_identity (M := M) hJ hC a b)
  simp only [nsmul_topLeft, add_topLeft, mul_topLeft, diagBotRight_topLeft,
    diagTopLeft_topLeft, mul_zero, zero_add, zero_topLeft] at hcomp
  exact IsTwoTorsionFree.two_nsmul_eq_zero _ hcomp

end Step1

/-! ### Step 2: Centrality and Vanishing of `(Δ(T₁₂))₁₁` and `(Δ(T₁₁))₁₁` -/

section Step2

variable {A : Type u} {M : Type v} {B : Type w}
  [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
  [NonUnitalModule A M] [NonUnitalModule Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- **Theorem 2, Step 2 (centrality)**: `(Δ (offDiag m)).topLeft` belongs to the center
`NonUnitalSubring.center A` for every `m : M`. -/
theorem theorem2_step2_center [IsTwoTorsionFree A]
    {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (m : M) :
    (Δ (offDiag (A := A) (B := B) m)).topLeft ∈ NonUnitalSubring.center A := by
  rw [NonUnitalSubring.mem_center_iff]
  intro a
  have hanti : diagTopLeft (M := M) (B := B) a * offDiag m +
      offDiag m * diagTopLeft a = offDiag (a • m) := by
    simp only [diagTopLeft_mul_offDiag, offDiag_mul_diagTopLeft, add_zero]
  have hL := lemma1_i hJ hC (diagTopLeft (M := M) (B := B) a) (offDiag m)
  have hR := lemma1_ii hJ hC (diagTopLeft (M := M) (B := B) a) (offDiag m)
  rw [hanti] at hL hR
  have hLR := hL.symm.trans hR
  have hcomp := congrArg TriangularRing.topLeft hLR
  simp only [nsmul_topLeft, add_topLeft, mul_topLeft, diagTopLeft_topLeft,
    offDiag_topLeft, mul_zero, zero_mul, zero_add, add_zero] at hcomp
  exact IsTwoTorsionFree.eq_of_two_nsmul_eq hcomp

/-- **Theorem 2, Step 2 (i)**: `(Δ (offDiag m)).topLeft = 0` for all `m : M`. -/
theorem theorem2_step2_i [IsTwoTorsionFree A] [IsTwoTorsionFree B] [IsTwoTorsionFree M]
    (hA : IsSemiprimeRing A ∨ IsConditionPRing A)
    {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (m : M) :
    (Δ (offDiag (A := A) (B := B) m)).topLeft = 0 := by
  refine lemma1Star hA (theorem2_step2_center (M := M) hJ hC m) fun a ↦ ?_
  have hzero : diagTopLeft (M := M) (B := B) a * offDiag m * diagTopLeft a = 0 := by
    simp only [diagTopLeft_mul_offDiag, offDiag_mul_diagTopLeft]
  have h3 := lemma1_iii hJ hC (diagTopLeft (M := M) (B := B) a) (offDiag m)
  rw [hzero, map_zero] at h3
  have hcomp := congrArg TriangularRing.topLeft h3.symm
  simp only [sub_topLeft, add_topLeft, nsmul_topLeft, mul_topLeft, diagTopLeft_topLeft,
    offDiag_topLeft, mul_zero, zero_mul, nsmul_zero, zero_add, sub_zero, zero_topLeft] at hcomp
  have hcomm : (a * a) * (Δ (offDiag (A := A) (B := B) m)).topLeft =
      (Δ (offDiag (A := A) (B := B) m)).topLeft * (a * a) :=
    Subsemigroup.mem_center_iff.mp (theorem2_step2_center (M := M) hJ hC m) (a * a)
  exact hcomm.trans hcomp

/-- **Theorem 2, Step 2 (ii)**: `(Δ (diagTopLeft a)).topLeft = 0` for all `a : A`. -/
theorem theorem2_step2_ii [IsTwoTorsionFree A] [IsTwoTorsionFree B]
    [IsTwoTorsionFree M] [IsLeftFaithfulAction A M] [IsRightNonDegenerateAction B M]
    (hA : IsSemiprimeRing A ∨ IsConditionPRing A)
    {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (a : A) :
    (Δ (diagTopLeft (M := M) (B := B) a)).topLeft = 0 := by
  have hmul_zero : ∀ x : A, (Δ (diagTopLeft (M := M) (B := B) x)).topLeft * x = 0 := by
    intro x
    refine IsLeftFaithfulAction.eq_zero_of_forall_smul_eq_zero (R := A) (M := M) _ fun m ↦ ?_
    have hzero : diagTopLeft (M := M) (B := B) x * offDiag m * diagTopLeft x = 0 := by
      simp only [diagTopLeft_mul_offDiag, offDiag_mul_diagTopLeft]
    have h3 := lemma1_iii hJ hC (diagTopLeft (M := M) (B := B) x) (offDiag m)
    rw [hzero, map_zero] at h3
    have hcomp := congrArg TriangularRing.topRight h3.symm
    have hs1ii := theorem2_step1_ii (M := M) (B := B) hJ hC x
    simp only [sub_topRight, add_topRight, nsmul_topRight, mul_topRight, mul_topLeft,
      mul_botRight, diagTopLeft_topLeft, diagTopLeft_topRight, diagTopLeft_botRight,
      offDiag_topLeft, offDiag_topRight, offDiag_botRight, hs1ii, smul_zero, op_zero,
      NonUnitalModule.zero_smul, zero_mul, add_zero, zero_sub, zero_topRight,
      neg_eq_zero] at hcomp
    exact hcomp
  let F11 : A →+ A :=
    { toFun := fun x ↦ (Δ (diagTopLeft (M := M) (B := B) x)).topLeft
      map_zero' := by simp only [map_zero, zero_topLeft]
      map_add' := fun x y ↦ by simp only [map_add, add_topLeft] }
  have hF11_comm : ∀ x : A, x * F11 x = 0 := by
    intro x
    have hc := congrArg TriangularRing.topLeft
      (isCommutingMap_iff_mul_eq.mp hC (diagTopLeft (M := M) (B := B) x))
    simp only [mul_topLeft, diagTopLeft_topLeft] at hc
    exact hc.symm.trans (hmul_zero x)
  have hF11_zero : F11 = 0 :=
    eq_zero_of_mul_self_eq_zero_of_comm hA hmul_zero hF11_comm
  exact congrArg (fun f : A →+ A ↦ f a) hF11_zero

end Step2

/-! ### Step 3: Vanishing of `(Δ(T₂₂))₁₂` -/

section Step3

variable {A : Type u} {M : Type v} {B : Type w}
  [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
  [NonUnitalModule A M] [NonUnitalModule Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- **Theorem 2, Step 3**: `(Δ (diagBotRight b)).topRight = 0` for all `b : B`. -/
theorem theorem2_step3 [IsTwoTorsionFree B]
    [IsTwoTorsionFree M] [IsLeftNonDegenerateAction A M]
    (hB : IsSemiprimeRing B ∨ IsConditionPRing B)
    {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (b : B) :
    (Δ (diagBotRight (A := A) (M := M) b)).topRight = 0 := by
  refine IsLeftNonDegenerateAction.eq_zero_of_forall_smul_eq_zero (R := A) _ fun a ↦ ?_
  have horth : diagTopLeft (M := M) (B := B) a * diagBotRight b +
      diagBotRight b * diagTopLeft a = 0 := by
    simp only [diagTopLeft_mul_diagBotRight, diagBotRight_mul_diagTopLeft, add_zero]
  have h1 := lemma1_i hJ hC (diagTopLeft (M := M) (B := B) a) (diagBotRight b)
  rw [horth, map_zero] at h1
  have hcomp := congrArg TriangularRing.topRight h1.symm
  have hs1i := theorem2_step1_i (M := M) hB hJ hC a
  simp only [nsmul_topRight, add_topRight, mul_topRight, diagTopLeft_topLeft,
    diagTopLeft_topRight, diagBotRight_topLeft, diagBotRight_topRight, hs1i,
    smul_zero, op_zero, NonUnitalModule.zero_smul, add_zero, zero_topRight] at hcomp
  exact IsTwoTorsionFree.two_nsmul_eq_zero _ hcomp

end Step3

/-! ### Step 4: Centrality and Vanishing of `(Δ(T₁₂))₂₂` and `(Δ(T₂₂))₂₂` -/

section Step4

variable {A : Type u} {M : Type v} {B : Type w}
  [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
  [NonUnitalModule A M] [NonUnitalModule Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- **Theorem 2, Step 4 (centrality)**: `(Δ (offDiag m)).botRight` belongs to the center
`NonUnitalSubring.center B` for every `m : M`. -/
theorem theorem2_step4_center [IsTwoTorsionFree B]
    {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (m : M) :
    (Δ (offDiag (A := A) (B := B) m)).botRight ∈ NonUnitalSubring.center B := by
  rw [NonUnitalSubring.mem_center_iff]
  intro b
  have hanti : offDiag (A := A) (B := B) m * diagBotRight b +
      diagBotRight b * offDiag m = offDiag (MulOpposite.op b • m) := by
    simp only [offDiag_mul_diagBotRight, diagBotRight_mul_offDiag, add_zero]
  have hR := lemma1_ii hJ hC (offDiag (A := A) (B := B) m) (diagBotRight b)
  have hL := lemma1_i hJ hC (offDiag (A := A) (B := B) m) (diagBotRight b)
  rw [hanti] at hR hL
  have hRL := hR.symm.trans hL
  have hcomp := congrArg TriangularRing.botRight hRL
  simp only [nsmul_botRight, add_botRight, mul_botRight, diagBotRight_botRight,
    offDiag_botRight, mul_zero, zero_mul, zero_add, add_zero] at hcomp
  exact (IsTwoTorsionFree.eq_of_two_nsmul_eq hcomp).symm

/-- **Theorem 2, Step 4 (i)**: `(Δ (offDiag m)).botRight = 0` for all `m : M`. -/
theorem theorem2_step4_i [IsTwoTorsionFree A] [IsTwoTorsionFree B] [IsTwoTorsionFree M]
    (hB : IsSemiprimeRing B ∨ IsConditionPRing B)
    {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (m : M) :
    (Δ (offDiag (A := A) (B := B) m)).botRight = 0 := by
  refine lemma1Star hB (theorem2_step4_center (M := M) hJ hC m) fun b ↦ ?_
  have hzero : diagBotRight (A := A) (M := M) b * offDiag m * diagBotRight b = 0 := by
    simp only [diagBotRight_mul_offDiag, zero_mul]
  have h4 := lemma1_iv hJ hC (diagBotRight (A := A) (M := M) b) (offDiag m)
  rw [hzero, map_zero] at h4
  have hcomp := congrArg TriangularRing.botRight h4.symm
  simp only [sub_botRight, add_botRight, nsmul_botRight, mul_botRight, diagBotRight_botRight,
    offDiag_botRight, mul_zero, zero_mul, nsmul_zero, add_zero, sub_zero, zero_botRight] at hcomp
  exact hcomp

/-- **Theorem 2, Step 4 (ii)**: `(Δ (diagBotRight b)).botRight = 0` for all `b : B`. -/
theorem theorem2_step4_ii [IsTwoTorsionFree A] [IsTwoTorsionFree B]
    [IsTwoTorsionFree M] [IsRightFaithfulAction B M] [IsLeftNonDegenerateAction A M]
    (hB : IsSemiprimeRing B ∨ IsConditionPRing B)
    {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (b : B) :
    (Δ (diagBotRight (A := A) (M := M) b)).botRight = 0 := by
  have hmul_zero : ∀ y : B, y * (Δ (diagBotRight (A := A) (M := M) y)).botRight = 0 := by
    intro y
    refine IsRightFaithfulAction.eq_zero_of_forall_op_smul_eq_zero (S := B) (M := M) _ fun m ↦ ?_
    have hzero : diagBotRight (A := A) (M := M) y * offDiag m * diagBotRight y = 0 := by
      simp only [diagBotRight_mul_offDiag, zero_mul]
    have h4 := lemma1_iv hJ hC (diagBotRight (A := A) (M := M) y) (offDiag m)
    rw [hzero, map_zero] at h4
    have hcomp := congrArg TriangularRing.topRight h4.symm
    have hs3 := theorem2_step3 (A := A) (M := M) hB hJ hC y
    simp only [sub_topRight, add_topRight, nsmul_topRight, mul_topRight, mul_topLeft,
      diagBotRight_topLeft, diagBotRight_topRight, diagBotRight_botRight,
      offDiag_topLeft, offDiag_topRight, offDiag_botRight, hs3, smul_zero, op_zero,
      NonUnitalModule.zero_smul, zero_mul, add_zero, zero_add, zero_sub, zero_topRight,
      neg_eq_zero] at hcomp
    rw [op_mul, NonUnitalModule.mul_smul]
    exact hcomp
  let F22 : B →+ B :=
    { toFun := fun y ↦ (Δ (diagBotRight (A := A) (M := M) y)).botRight
      map_zero' := by simp only [map_zero, zero_botRight]
      map_add' := fun y z ↦ by simp only [map_add, add_botRight] }
  have hF22_right : ∀ y : B, F22 y * y = 0 := by
    intro y
    have hc := congrArg TriangularRing.botRight
      (isCommutingMap_iff_mul_eq.mp hC (diagBotRight (A := A) (M := M) y))
    simp only [mul_botRight, diagBotRight_botRight] at hc
    exact hc.trans (hmul_zero y)
  have hF22_zero : F22 = 0 :=
    eq_zero_of_mul_self_eq_zero_of_comm hB hF22_right hmul_zero
  exact congrArg (fun f : B →+ B ↦ f b) hF22_zero

end Step4

/-! ### Step 5 and Step 6: Vanishing on `T₁₂` and Main Theorem -/

section Step5AndTheorem2

variable {A : Type u} {M : Type v} {B : Type w}
  [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
  [NonUnitalModule A M] [NonUnitalModule Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- **Theorem 2, Step 5**: `(Δ (offDiag m)).topRight = 0` for all `m : M`. -/
theorem theorem2_step5 [IsTwoTorsionFree A] [IsTwoTorsionFree B]
    [IsTwoTorsionFree M] [IsLeftFaithfulAction A M]
    [IsLeftNonDegenerateAction A M] [IsRightNonDegenerateAction B M]
    (hA : IsSemiprimeRing A ∨ IsConditionPRing A)
    (hB : IsSemiprimeRing B ∨ IsConditionPRing B)
    {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (m : M) :
    (Δ (offDiag (A := A) (B := B) m)).topRight = 0 := by
  refine IsLeftNonDegenerateAction.eq_zero_of_forall_smul_eq_zero (R := A) _ fun a ↦ ?_
  have hanti : diagTopLeft (M := M) (B := B) a * offDiag m +
      offDiag m * diagTopLeft a = offDiag (a • m) := by
    simp only [diagTopLeft_mul_offDiag, offDiag_mul_diagTopLeft, add_zero]
  have hL := lemma1_i hJ hC (diagTopLeft (M := M) (B := B) a) (offDiag m)
  have hR := lemma1_ii hJ hC (diagTopLeft (M := M) (B := B) a) (offDiag m)
  rw [hanti] at hL hR
  have hLR := hL.symm.trans hR
  have hcomp := congrArg TriangularRing.topRight hLR
  have hs1i := theorem2_step1_i (M := M) hB hJ hC a
  have hs1ii := theorem2_step1_ii (M := M) (B := B) hJ hC a
  have hs2ii := theorem2_step2_ii (M := M) hA hJ hC a
  simp only [nsmul_topRight, add_topRight, mul_topRight, diagTopLeft_topLeft,
    diagTopLeft_topRight, diagTopLeft_botRight, offDiag_topLeft, offDiag_topRight,
    offDiag_botRight, hs1i, hs1ii, hs2ii, smul_zero, op_zero, NonUnitalModule.zero_smul,
    add_zero] at hcomp
  exact IsTwoTorsionFree.two_nsmul_eq_zero _ hcomp

/-- **Theorem 2, Step 6 (elementwise vanishing)**: `Δ x = 0` for every
`x : TriangularRing A M B`. -/
theorem theorem2_step6 [IsTwoTorsionFree A] [IsTwoTorsionFree B]
    [IsTwoTorsionFree M] [IsLeftFaithfulAction A M] [IsRightFaithfulAction B M]
    [IsLeftNonDegenerateAction A M] [IsRightNonDegenerateAction B M]
    (hA : IsSemiprimeRing A ∨ IsConditionPRing A)
    (hB : IsSemiprimeRing B ∨ IsConditionPRing B)
    {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (x : TriangularRing A M B) :
    Δ x = 0 := by
  have h11 : Δ (diagTopLeft (M := M) (B := B) x.topLeft) = 0 := by
    ext
    · exact theorem2_step2_ii (M := M) hA hJ hC x.topLeft
    · exact theorem2_step1_ii (M := M) (B := B) hJ hC x.topLeft
    · exact theorem2_step1_i (M := M) hB hJ hC x.topLeft
  have h12 : Δ (offDiag (A := A) (B := B) x.topRight) = 0 := by
    ext
    · exact theorem2_step2_i (M := M) hA hJ hC x.topRight
    · exact theorem2_step5 (M := M) hA hB hJ hC x.topRight
    · exact theorem2_step4_i (M := M) hB hJ hC x.topRight
  have h22 : Δ (diagBotRight (A := A) (M := M) x.botRight) = 0 := by
    ext
    · exact theorem2_step1_iii (M := M) hA hJ hC x.botRight
    · exact theorem2_step3 (A := A) (M := M) hB hJ hC x.botRight
    · exact theorem2_step4_ii (M := M) hB hJ hC x.botRight
  rw [eq_diagTopLeft_add_offDiag_add_diagBotRight x, map_add, map_add, h11, h12, h22,
    add_zero, add_zero]

/-- **Theorem 2**: let `A` and `B` be 2-torsion-free associative rings such that
each of them is either semiprime or satisfies Condition (P), and let `M` be a 2-torsion-free
faithful `(A, B)`-bimodule such that `A • m = {0}` implies `m = 0` and `op b • m = 0` for all `b`
implies `m = 0`. Then every commuting Jordan derivation `Δ` on `TriangularRing A M B` is
identically zero (`Δ = 0`). -/
theorem theorem2 [IsTwoTorsionFree A] [IsTwoTorsionFree B]
    [IsTwoTorsionFree M] [IsLeftFaithfulAction A M] [IsRightFaithfulAction B M]
    [IsLeftNonDegenerateAction A M] [IsRightNonDegenerateAction B M]
    (hA : IsSemiprimeRing A ∨ IsConditionPRing A)
    (hB : IsSemiprimeRing B ∨ IsConditionPRing B)
    {Δ : TriangularRing A M B →+ TriangularRing A M B}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) :
    Δ = 0 :=
  AddMonoidHom.ext fun x ↦ theorem2_step6 hA hB hJ hC x

end Step5AndTheorem2

end Papers.arxiv_2311_09749
