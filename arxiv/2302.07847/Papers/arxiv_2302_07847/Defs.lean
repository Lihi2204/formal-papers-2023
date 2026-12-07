/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila,
"Controlled *-K-operator frame for End_A^*(H)", arXiv:2302.07847,
https://arxiv.org/abs/2302.07847. Original paper copyright (c) 2023 Hatim Labrigui, Mohamed
Rossafi, Abdeslam Touri, and Nadia Assila, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.HilbertCStarModule.Basic

import PaperLib.Analysis.HilbertCStarModule.Surjectivity
import PaperLib.Analysis.HilbertCStarModule.OperatorRange
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Definitions and Preliminaries for Controlled `⋆-K`-Operator Frames (`arXiv:2302.07847`)

This module formalizes Section 1 preliminaries (Lemma 1.2, Lemma 1.3, Theorem 1.4 repaired)
and Section 2 definitions (Definition 2.1) from Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri,
and Nadia Assila, *Controlled $\ast$-K-operator frame for $End_\mathcal{A}^\ast(\mathcal{H})$*
(`arXiv:2302.07847`, `main.tex`).

## Main declarations

* `Papers.arxiv_2302_07847.IsPosInvertible`, `Papers.arxiv_2302_07847.ofPosCLM`,
  `Papers.arxiv_2302_07847.isPosInvertible_clm_iff`: characterization of positive invertible
  bounded linear operators $GL^+(\mathcal{H})$ inside `CStarModule.AdjointableEnd A H`.
* `Papers.arxiv_2302_07847.arambasic_surjective_tfae_three`,
  `Papers.arxiv_2302_07847.paschke_inner_map_self_le`,
  `Papers.arxiv_2302_07847.douglas_tfae_of_isClosed_range_paper`: preliminary results
  from Section 1 (Arambašić's surjectivity criterion, Paschke's inequality, and the closed-range
  repaired Douglas factorization theorem).
* `Papers.arxiv_2302_07847.IsControlledStarBesselWith`,
  `Papers.arxiv_2302_07847.IsControlledStarBessel`,
  `Papers.arxiv_2302_07847.IsControlledStarKOperatorFrameWith`,
  `Papers.arxiv_2302_07847.IsControlledStarKOperatorFrame`,
  `Papers.arxiv_2302_07847.IsControlledStarOperatorFrame`,
  `Papers.arxiv_2302_07847.IsStarKOperatorFrame`,
  `Papers.arxiv_2302_07847.IsTightControlledStarKOperatorFrame`,
  `Papers.arxiv_2302_07847.IsParsevalControlledStarKOperatorFrame`,
  `Papers.arxiv_2302_07847.IsBestPosFrameBounds`.

## Source correspondence

* Section 1, $GL^+(\mathcal{H})$ — `IsPosInvertible`, `isPosInvertible_clm_iff`.
* Section 1, Lemma 1.2 — `arambasic_surjective_tfae_three`.
* Section 1, Lemma 1.3 — `paschke_inner_map_self_le`.
* Section 1, Theorem 1.4 (repaired with closed range) —
  `douglas_tfae_of_isClosed_range_paper`.
* Section 2, Definition 2.1 (Eq. (2.1)) — `IsControlledStarKOperatorFrame`,
  `IsTightControlledStarKOperatorFrame`, `IsParsevalControlledStarKOperatorFrame`.
-/

public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace
open Filter Topology

namespace Papers.arxiv_2302_07847

open CStarModule

section Section1Prelims

variable {A E F G : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G] [CompleteSpace G]

/-- Arambašić's surjectivity criterion in the three-item form cited in Section 1:
surjectivity of `T`, norm boundedness below of `T.adjoint`, and inner-product boundedness below of
`T.adjoint` are mutually equivalent. -/
theorem arambasic_surjective_tfae_three (T : AdjointableMap A E F) :
    List.TFAE [
      Function.Surjective T,
      ∃ m : ℝ, 0 < m ∧ ∀ x : F, m * ‖x‖ ≤ ‖T.adjoint x‖,
      ∃ m' : ℝ, 0 < m' ∧ ∀ x : F, m' • ⟪x, x⟫_A ≤ ⟪T.adjoint x, T.adjoint x⟫_A
    ] :=
  (AdjointableMap.arambasic_surjective_tfae T).subset (by
    intro p hp
    simp only [List.mem_cons] at hp ⊢
    rcases hp with rfl | rfl | rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · simp at h)

omit [CompleteSpace F] in
/-- Paschke's operator bound `⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A` for adjointable operators. -/
theorem paschke_inner_map_self_le (T : AdjointableEnd A E) (x : E) :
    ⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A :=
  T.inner_map_self_le x

/-- Repaired closed-range Douglas factorization theorem on Hilbert `C*`-modules: adding the
closed-range assumption `IsClosed (Set.range T)` makes operator majorization, adjoint norm
domination, adjointable factorization, and range inclusion mutually equivalent. -/
theorem douglas_tfae_of_isClosed_range_paper (T : AdjointableMap A E F)
    (T' : AdjointableMap A G F) (hclosed : IsClosed (Set.range T)) :
    List.TFAE [
      ∃ l : ℝ, 0 < l ∧ T'.comp T'.symm ≤ l • (T.comp T.symm),
      ∃ μ : ℝ, 0 < μ ∧ ∀ x : F, ‖T'.adjoint x‖ ≤ μ * ‖T.adjoint x‖,
      ∃ D : AdjointableMap A G E, T' = T.comp D,
      Set.range T' ⊆ Set.range T
    ] :=
  AdjointableMap.douglas_tfae_of_isClosed_range T T' hclosed

end Section1Prelims

section PosInvertible

variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Every continuous `ℂ`-linear operator `C : H →L[ℂ] H` satisfying `∀ x, 0 ≤ ⟪x, C x⟫_A`
is automatically symmetric with respect to the `A`-valued inner product (`IsAdjointPair A C C`),
hence `A`-linear and `A`-adjointable. -/
theorem isAdjointPair_of_forall_inner_self_nonneg (C : H →L[ℂ] H)
    (hpos : ∀ x : H, 0 ≤ ⟪x, C x⟫_A) : IsAdjointPair A C C := by
  intro x y
  have hpol : ∀ u v : H, (4 : ℂ) • ⟪u, C v⟫_A =
      (⟪u + v, C (u + v)⟫_A - ⟪u - v, C (u - v)⟫_A) -
        Complex.I • (⟪u + Complex.I • v, C (u + Complex.I • v)⟫_A -
          ⟪u - Complex.I • v, C (u - Complex.I • v)⟫_A) := by
    intro u v
    have hreal : ⟪u + v, C (u + v)⟫_A - ⟪u - v, C (u - v)⟫_A =
        (2 : ℂ) • ⟪u, C v⟫_A + (2 : ℂ) • ⟪v, C u⟫_A := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      module
    have himag : ⟪u + Complex.I • v, C (u + Complex.I • v)⟫_A -
          ⟪u - Complex.I • v, C (u - Complex.I • v)⟫_A =
        (2 * Complex.I) • ⟪u, C v⟫_A - (2 * Complex.I) • ⟪v, C u⟫_A := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left_complex, inner_smul_right_complex, Complex.star_def,
        Complex.conj_I]
      module
    have hII : Complex.I * (2 * Complex.I) = -2 := by linear_combination 2 * Complex.I_mul_I
    simp only [hreal, himag, smul_sub, smul_smul, hII]
    module
  have hdiag_star : ∀ z : H, star ⟪z, C z⟫_A = ⟪z, C z⟫_A :=
    fun z ↦ (IsSelfAdjoint.of_nonneg (hpos z)).star_eq
  have hneg_diag : ⟪y - x, C (y - x)⟫_A = ⟪x - y, C (x - y)⟫_A := by
    have h1 : y - x = -(x - y) := (neg_sub x y).symm
    rw [h1, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hI1 : ⟪y + Complex.I • x, C (y + Complex.I • x)⟫_A =
      ⟪x - Complex.I • y, C (x - Complex.I • y)⟫_A := by
    have h1 : y + Complex.I • x = Complex.I • (x - Complex.I • y) := by
      rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
    rw [h1, map_smul, inner_smul_left_complex, inner_smul_right_complex, smul_smul,
      Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hI2 : ⟪y - Complex.I • x, C (y - Complex.I • x)⟫_A =
      ⟪x + Complex.I • y, C (x + Complex.I • y)⟫_A := by
    have h1 : y - Complex.I • x = (-Complex.I) • (x + Complex.I • y) := by
      rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, add_comm,
        neg_smul, ← sub_eq_add_neg]
    rw [h1, map_smul, inner_smul_left_complex, inner_smul_right_complex, smul_smul,
      star_neg, Complex.star_def, Complex.conj_I, neg_neg, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul]
  have hstar_pol := congrArg star (hpol y x)
  rw [star_smul, star_sub, star_sub, star_smul, star_sub, hdiag_star, hdiag_star, hdiag_star,
    hdiag_star, star_inner, show star (4 : ℂ) = (4 : ℂ) by simp, Complex.star_def,
    Complex.conj_I, neg_smul, sub_neg_eq_add, add_comm y x] at hstar_pol
  have hmatch :
      (⟪x + y, C (x + y)⟫_A - ⟪y - x, C (y - x)⟫_A) +
        Complex.I • (⟪y + Complex.I • x, C (y + Complex.I • x)⟫_A -
          ⟪y - Complex.I • x, C (y - Complex.I • x)⟫_A) =
      (⟪x + y, C (x + y)⟫_A - ⟪x - y, C (x - y)⟫_A) -
        Complex.I • (⟪x + Complex.I • y, C (x + Complex.I • y)⟫_A -
          ⟪x - Complex.I • y, C (x - Complex.I • y)⟫_A) := by
    rw [hneg_diag, hI1, hI2]
    have hswap : Complex.I • (⟪x - Complex.I • y, C (x - Complex.I • y)⟫_A -
        ⟪x + Complex.I • y, C (x + Complex.I • y)⟫_A) =
      -(Complex.I • (⟪x + Complex.I • y, C (x + Complex.I • y)⟫_A -
        ⟪x - Complex.I • y, C (x - Complex.I • y)⟫_A)) := by
      rw [← smul_neg, neg_sub]
    rw [hswap, ← sub_eq_add_neg]
  have h4 : (4 : ℂ) • ⟪C x, y⟫_A = (4 : ℂ) • ⟪x, C y⟫_A :=
    hstar_pol.trans (hmatch.trans (hpol x y).symm)
  exact (smul_right_inj (by norm_num : (4 : ℂ) ≠ 0)).mp h4

/-- Lift a continuous `ℂ`-linear operator `C : H →L[ℂ] H` satisfying `∀ x, 0 ≤ ⟪x, C x⟫_A`
to a self-adjoint positive element of `AdjointableEnd A H`. -/
@[expose] noncomputable def ofPosCLM (C : H →L[ℂ] H) (hpos : ∀ x : H, 0 ≤ ⟪x, C x⟫_A) :
    AdjointableEnd A H :=
  AdjointableMap.ofIsAdjointPair C C (isAdjointPair_of_forall_inner_self_nonneg C hpos)

@[simp, grind =]
lemma ofPosCLM_apply (C : H →L[ℂ] H) (hpos : ∀ x : H, 0 ≤ ⟪x, C x⟫_A) (x : H) :
    ofPosCLM C hpos x = C x := rfl

lemma nonneg_ofPosCLM (C : H →L[ℂ] H) (hpos : ∀ x : H, 0 ≤ ⟪x, C x⟫_A) :
    0 ≤ ofPosCLM C hpos :=
  (AdjointableEnd.nonneg_iff_forall_inner_self_nonneg _).mpr hpos

/-- Predicate modeling $C \in GL^+(\mathcal{H})$: positive and invertible in
`AdjointableEnd A H`. -/
@[expose] def IsPosInvertible (C : AdjointableEnd A H) : Prop :=
  0 ≤ C ∧ IsUnit C

lemma isPosInvertible_def (C : AdjointableEnd A H) :
    IsPosInvertible C = (0 ≤ C ∧ IsUnit C) := rfl

@[grind =]
lemma isPosInvertible_iff {C : AdjointableEnd A H} :
    IsPosInvertible C ↔ 0 ≤ C ∧ IsUnit C := Iff.rfl

lemma IsPosInvertible.nonneg {C : AdjointableEnd A H} (hC : IsPosInvertible C) : 0 ≤ C := hC.1

lemma IsPosInvertible.isUnit {C : AdjointableEnd A H} (hC : IsPosInvertible C) : IsUnit C := hC.2

lemma IsPosInvertible.isSelfAdjoint {C : AdjointableEnd A H} (hC : IsPosInvertible C) :
    IsSelfAdjoint C :=
  IsSelfAdjoint.of_nonneg hC.nonneg

lemma IsPosInvertible.symm_eq {C : AdjointableEnd A H} (hC : IsPosInvertible C) : C.symm = C :=
  hC.isSelfAdjoint.star_eq

lemma IsPosInvertible.adjoint_eq {C : AdjointableEnd A H} (hC : IsPosInvertible C) :
    C.adjoint = C.toContinuousLinearMap :=
  congrArg AdjointableMap.toContinuousLinearMap hC.isSelfAdjoint.star_eq

/-- For positive invertible `C`, `C.adjoint` coincides pointwise with `C`. -/
lemma IsPosInvertible.adjoint_apply {C : AdjointableEnd A H} (hC : IsPosInvertible C) (x : H) :
    C.adjoint x = C x := by
  rw [← AdjointableMap.symm_apply, hC.symm_eq]

lemma IsPosInvertible.bijective {C : AdjointableEnd A H} (hC : IsPosInvertible C) :
    Function.Bijective C :=
  (AdjointableEnd.isUnit_iff_bijective C).mp hC.isUnit

lemma IsPosInvertible.inv_nonneg {C : AdjointableEnd A H} (hC : IsPosInvertible C) :
    0 ≤ (↑(hC.isUnit.unit⁻¹) : AdjointableEnd A H) := by
  let u := hC.isUnit.unit
  have hu : (u : AdjointableEnd A H) = C := hC.isUnit.unit_spec
  have hinv_sa : IsSelfAdjoint (↑u⁻¹ : AdjointableEnd A H) := by
    rw [isSelfAdjoint_iff]
    have hmul : C * star (↑u⁻¹ : AdjointableEnd A H) = 1 := by
      calc C * star (↑u⁻¹ : AdjointableEnd A H)
          = star C * star (↑u⁻¹ : AdjointableEnd A H) := by rw [hC.isSelfAdjoint.star_eq]
        _ = star ((↑u⁻¹ : AdjointableEnd A H) * C) :=
          (AdjointableMap.symm_comp (↑u⁻¹ : AdjointableEnd A H) C).symm
        _ = star (1 : AdjointableEnd A H) := by rw [← hu, u.inv_mul]
        _ = 1 := rfl
    have hmul' : (↑u⁻¹ : AdjointableEnd A H) * C = 1 := by
      rw [← hu]
      exact u.inv_mul
    calc star (↑u⁻¹ : AdjointableEnd A H) = 1 * star (↑u⁻¹ : AdjointableEnd A H) :=
          (one_mul _).symm
      _ = ((↑u⁻¹ : AdjointableEnd A H) * C) * star (↑u⁻¹ : AdjointableEnd A H) := by rw [hmul']
      _ = (↑u⁻¹ : AdjointableEnd A H) * (C * star (↑u⁻¹ : AdjointableEnd A H)) := mul_assoc _ _ _
      _ = (↑u⁻¹ : AdjointableEnd A H) := by rw [hmul, mul_one]
  have hrew : (↑u⁻¹ : AdjointableEnd A H) =
      (↑u⁻¹ : AdjointableEnd A H) * C * star (↑u⁻¹ : AdjointableEnd A H) := by
    rw [hinv_sa.star_eq, mul_assoc, ← hu, u.mul_inv, mul_one]
  rw [hrew]
  exact CStarAlgebra.conjugate_nonneg_of_nonneg' _ hC.nonneg

lemma IsPosInvertible.inv_isPosInvertible {C : AdjointableEnd A H} (hC : IsPosInvertible C) :
    IsPosInvertible (↑(hC.isUnit.unit⁻¹) : AdjointableEnd A H) :=
  ⟨hC.inv_nonneg, hC.isUnit.unit⁻¹.isUnit⟩

lemma isPosInvertible_one : IsPosInvertible (1 : AdjointableEnd A H) :=
  ⟨zero_le_one, isUnit_one⟩

/-- Equivalence with the paper's definition of $GL^+(\mathcal{H})$: a continuous `ℂ`-linear
operator `C : H →L[ℂ] H` induces an element of `IsPosInvertible` if and only if `0 ≤ ⟪x, C x⟫_A`
for all `x` and `C` is bijective (equivalently, invertible with bounded inverse). -/
theorem isPosInvertible_clm_iff (C : H →L[ℂ] H) :
    (∃ D : AdjointableEnd A H, D.toContinuousLinearMap = C ∧ IsPosInvertible D) ↔
      (∀ x : H, 0 ≤ ⟪x, C x⟫_A) ∧ Function.Bijective C := by
  constructor
  · rintro ⟨D, rfl, hD⟩
    exact ⟨(AdjointableEnd.nonneg_iff_forall_inner_self_nonneg D).mp hD.nonneg, hD.bijective⟩
  · rintro ⟨hpos, hbij⟩
    refine ⟨ofPosCLM C hpos, rfl, nonneg_ofPosCLM C hpos, ?_⟩
    exact (AdjointableEnd.isUnit_iff_bijective (ofPosCLM C hpos)).mpr hbij

end PosInvertible

section ControlledFrameDefs

variable {A H I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H] [CompleteSpace H]

/-- A family `T : I → AdjointableEnd A H` is a `(C, C')`-controlled Bessel `*`-operator
sequence with upper bound `B_bd : A` if `C, C'` lie in $GL^+(\mathcal{H})$, `B_bd ≠ 0`, and
`∑' i, ⟪T i (C x), T i (C' x)⟫_A` converges unconditionally and is bounded above by
`B_bd * ⟪x, x⟫_A * star B_bd`. -/
@[expose] def IsControlledStarBesselWith (C C' : AdjointableEnd A H) (T : I → AdjointableEnd A H)
    (B_bd : A) : Prop :=
  IsPosInvertible C ∧
  IsPosInvertible C' ∧
  B_bd ≠ 0 ∧
  (∀ x : H, Summable fun i : I ↦ ⟪T i (C x), T i (C' x)⟫_A) ∧
  (∀ x : H, ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A ≤ B_bd * ⟪x, x⟫_A * star B_bd)

lemma isControlledStarBesselWith_def (C C' : AdjointableEnd A H) (T : I → AdjointableEnd A H)
    (B_bd : A) :
    IsControlledStarBesselWith C C' T B_bd =
      (IsPosInvertible C ∧ IsPosInvertible C' ∧ B_bd ≠ 0 ∧
        (∀ x : H, Summable fun i : I ↦ ⟪T i (C x), T i (C' x)⟫_A) ∧
        (∀ x : H, ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A ≤ B_bd * ⟪x, x⟫_A * star B_bd)) :=
  rfl

@[grind =]
lemma isControlledStarBesselWith_iff {C C' : AdjointableEnd A H} {T : I → AdjointableEnd A H}
    {B_bd : A} :
    IsControlledStarBesselWith C C' T B_bd ↔
      IsPosInvertible C ∧ IsPosInvertible C' ∧ B_bd ≠ 0 ∧
        (∀ x : H, Summable fun i : I ↦ ⟪T i (C x), T i (C' x)⟫_A) ∧
        (∀ x : H, ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A ≤ B_bd * ⟪x, x⟫_A * star B_bd) :=
  Iff.rfl

/-- A family `T : I → AdjointableEnd A H` is a `(C, C')`-controlled Bessel `*`-operator
sequence if it admits a nonzero upper bound `B_bd : A`. -/
@[expose] def IsControlledStarBessel (C C' : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) : Prop :=
  ∃ B_bd : A, IsControlledStarBesselWith C C' T B_bd

lemma isControlledStarBessel_def (C C' : AdjointableEnd A H) (T : I → AdjointableEnd A H) :
    IsControlledStarBessel C C' T = ∃ B_bd : A, IsControlledStarBesselWith C C' T B_bd :=
  rfl

@[grind =]
lemma isControlledStarBessel_iff {C C' : AdjointableEnd A H} {T : I → AdjointableEnd A H} :
    IsControlledStarBessel C C' T ↔ ∃ B_bd : A, IsControlledStarBesselWith C C' T B_bd :=
  Iff.rfl

/-- A family `T : I → AdjointableEnd A H` is a `(C, C')`-controlled `*-K`-operator frame for
`AdjointableEnd A H` with lower and upper bounds `A_bd, B_bd : A` (`A_bd ≠ 0`, `B_bd ≠ 0`) if
`C, C'` lie in $GL^+(\mathcal{H})$ and for all `x : H` the series
`∑' i, ⟪T i (C x), T i (C' x)⟫_A` converges unconditionally and satisfies
`A_bd * ⟪K.adjoint x, K.adjoint x⟫_A * star A_bd ≤ ∑' i, ⟪T i (C x), T i (C' x)⟫_A ≤
  B_bd * ⟪x, x⟫_A * star B_bd`. -/
@[expose] def IsControlledStarKOperatorFrameWith (C C' K : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) (A_bd B_bd : A) : Prop :=
  IsControlledStarBesselWith C C' T B_bd ∧
  A_bd ≠ 0 ∧
  (∀ x : H, A_bd * ⟪K.adjoint x, K.adjoint x⟫_A * star A_bd ≤ ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A)

lemma isControlledStarKOperatorFrameWith_def (C C' K : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) (A_bd B_bd : A) :
    IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd =
      (IsControlledStarBesselWith C C' T B_bd ∧ A_bd ≠ 0 ∧
        ∀ x : H, A_bd * ⟪K.adjoint x, K.adjoint x⟫_A * star A_bd ≤
          ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A) :=
  rfl

@[grind =]
lemma isControlledStarKOperatorFrameWith_iff {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} {A_bd B_bd : A} :
    IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd ↔
      IsControlledStarBesselWith C C' T B_bd ∧ A_bd ≠ 0 ∧
        ∀ x : H, A_bd * ⟪K.adjoint x, K.adjoint x⟫_A * star A_bd ≤
          ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A :=
  Iff.rfl

lemma IsControlledStarKOperatorFrameWith.toBesselWith {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} {A_bd B_bd : A}
    (h : IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd) :
    IsControlledStarBesselWith C C' T B_bd := h.1

lemma IsControlledStarKOperatorFrameWith.posInvertible_left {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} {A_bd B_bd : A}
    (h : IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd) :
    IsPosInvertible C := h.1.1

lemma IsControlledStarKOperatorFrameWith.posInvertible_right {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} {A_bd B_bd : A}
    (h : IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd) :
    IsPosInvertible C' := h.1.2.1

lemma IsControlledStarKOperatorFrameWith.lower_ne_zero {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} {A_bd B_bd : A}
    (h : IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd) : A_bd ≠ 0 := h.2.1

lemma IsControlledStarKOperatorFrameWith.upper_ne_zero {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} {A_bd B_bd : A}
    (h : IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd) : B_bd ≠ 0 := h.1.2.2.1

lemma IsControlledStarKOperatorFrameWith.summable {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} {A_bd B_bd : A}
    (h : IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd) (x : H) :
    Summable fun i : I ↦ ⟪T i (C x), T i (C' x)⟫_A := h.1.2.2.2.1 x

lemma IsControlledStarKOperatorFrameWith.lower_le {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} {A_bd B_bd : A}
    (h : IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd) (x : H) :
    A_bd * ⟪K.adjoint x, K.adjoint x⟫_A * star A_bd ≤ ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A :=
  h.2.2 x

lemma IsControlledStarKOperatorFrameWith.upper_le {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} {A_bd B_bd : A}
    (h : IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd) (x : H) :
    ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A ≤ B_bd * ⟪x, x⟫_A * star B_bd :=
  h.1.2.2.2.2 x

/-- `(C, C')`-controlled `*-K`-operator frame for `AdjointableEnd A H`: there exist strictly
nonzero elements `A_bd, B_bd : A` satisfying `IsControlledStarKOperatorFrameWith`. -/
@[expose] def IsControlledStarKOperatorFrame (C C' K : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) : Prop :=
  ∃ A_bd B_bd : A, IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd

lemma isControlledStarKOperatorFrame_def (C C' K : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) :
    IsControlledStarKOperatorFrame C C' K T =
      ∃ A_bd B_bd : A, IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd :=
  rfl

@[grind =]
lemma isControlledStarKOperatorFrame_iff {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} :
    IsControlledStarKOperatorFrame C C' K T ↔
      ∃ A_bd B_bd : A, IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd :=
  Iff.rfl

lemma IsControlledStarKOperatorFrame.toBessel {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} (h : IsControlledStarKOperatorFrame C C' K T) :
    IsControlledStarBessel C C' T :=
  ⟨_, h.choose_spec.choose_spec.toBesselWith⟩

/-- `(C, C')`-controlled `*`-operator frame (the `K = 1` case of a controlled `*-K`-operator
frame). -/
@[expose] def IsControlledStarOperatorFrame (C C' : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) : Prop :=
  IsControlledStarKOperatorFrame C C' 1 T

lemma isControlledStarOperatorFrame_def (C C' : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) :
    IsControlledStarOperatorFrame C C' T = IsControlledStarKOperatorFrame C C' 1 T :=
  rfl

lemma isControlledStarOperatorFrame_iff {C C' : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} :
    IsControlledStarOperatorFrame C C' T ↔ IsControlledStarKOperatorFrame C C' 1 T :=
  Iff.rfl

/-- Uncontrolled `*-K`-operator frame (the `C = C' = 1` case of a controlled `*-K`-operator
frame). -/
@[expose] def IsStarKOperatorFrame (K : AdjointableEnd A H) (T : I → AdjointableEnd A H) : Prop :=
  IsControlledStarKOperatorFrame 1 1 K T

lemma isStarKOperatorFrame_def (K : AdjointableEnd A H) (T : I → AdjointableEnd A H) :
    IsStarKOperatorFrame K T = IsControlledStarKOperatorFrame 1 1 K T :=
  rfl

lemma isStarKOperatorFrame_iff {K : AdjointableEnd A H} {T : I → AdjointableEnd A H} :
    IsStarKOperatorFrame K T ↔ IsControlledStarKOperatorFrame 1 1 K T :=
  Iff.rfl

/-- `A_bd`-tight `(C, C')`-controlled `*-K`-operator frame: a `(C, C')`-controlled
`*-K`-operator frame with lower bound `A_bd` achieving exact equality for all `x : H`. -/
@[expose] def IsTightControlledStarKOperatorFrame (C C' K : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) (A_bd : A) : Prop :=
  (∃ B_bd : A, IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd) ∧
    ∀ x : H, A_bd * ⟪K.adjoint x, K.adjoint x⟫_A * star A_bd = ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A

lemma isTightControlledStarKOperatorFrame_def (C C' K : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) (A_bd : A) :
    IsTightControlledStarKOperatorFrame C C' K T A_bd =
      ((∃ B_bd : A, IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd) ∧
        ∀ x : H, A_bd * ⟪K.adjoint x, K.adjoint x⟫_A * star A_bd =
          ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A) :=
  rfl

@[grind =]
lemma isTightControlledStarKOperatorFrame_iff {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} {A_bd : A} :
    IsTightControlledStarKOperatorFrame C C' K T A_bd ↔
      (∃ B_bd : A, IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd) ∧
        ∀ x : H, A_bd * ⟪K.adjoint x, K.adjoint x⟫_A * star A_bd =
          ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A :=
  Iff.rfl

lemma IsTightControlledStarKOperatorFrame.toFrame {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} {A_bd : A}
    (h : IsTightControlledStarKOperatorFrame C C' K T A_bd) :
    IsControlledStarKOperatorFrame C C' K T :=
  ⟨A_bd, h.1⟩

/-- Parseval (normalized tight) `(C, C')`-controlled `*-K`-operator frame: `1`-tight. -/
@[expose] def IsParsevalControlledStarKOperatorFrame (C C' K : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) : Prop :=
  IsTightControlledStarKOperatorFrame C C' K T (1 : A)

lemma isParsevalControlledStarKOperatorFrame_def (C C' K : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) :
    IsParsevalControlledStarKOperatorFrame C C' K T =
      IsTightControlledStarKOperatorFrame C C' K T (1 : A) :=
  rfl

lemma isParsevalControlledStarKOperatorFrame_iff {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} :
    IsParsevalControlledStarKOperatorFrame C C' K T ↔
      IsTightControlledStarKOperatorFrame C C' K T (1 : A) :=
  Iff.rfl

/-- Best positive frame bounds `(A_bd, B_bd)` for a `(C, C')`-controlled `*-K`-operator frame:
`A_bd, B_bd` are positive frame bounds such that every positive pair of frame bounds `(A', B')`
satisfies `A' ≤ A_bd` and `B_bd ≤ B'`. -/
@[expose] def IsBestPosFrameBounds (C C' K : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) (A_bd B_bd : A) : Prop :=
  0 ≤ A_bd ∧ 0 ≤ B_bd ∧ IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd ∧
    ∀ A' B' : A, 0 ≤ A' → 0 ≤ B' → IsControlledStarKOperatorFrameWith C C' K T A' B' →
      A' ≤ A_bd ∧ B_bd ≤ B'

lemma isBestPosFrameBounds_def (C C' K : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) (A_bd B_bd : A) :
    IsBestPosFrameBounds C C' K T A_bd B_bd =
      (0 ≤ A_bd ∧ 0 ≤ B_bd ∧ IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd ∧
        ∀ A' B' : A, 0 ≤ A' → 0 ≤ B' → IsControlledStarKOperatorFrameWith C C' K T A' B' →
          A' ≤ A_bd ∧ B_bd ≤ B') :=
  rfl

@[grind =]
lemma isBestPosFrameBounds_iff {C C' K : AdjointableEnd A H}
    {T : I → AdjointableEnd A H} {A_bd B_bd : A} :
    IsBestPosFrameBounds C C' K T A_bd B_bd ↔
      0 ≤ A_bd ∧ 0 ≤ B_bd ∧ IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd ∧
        ∀ A' B' : A, 0 ≤ A' → 0 ≤ B' → IsControlledStarKOperatorFrameWith C C' K T A' B' →
          A' ≤ A_bd ∧ B_bd ≤ B' :=
  Iff.rfl

end ControlledFrameDefs

end Papers.arxiv_2302_07847
