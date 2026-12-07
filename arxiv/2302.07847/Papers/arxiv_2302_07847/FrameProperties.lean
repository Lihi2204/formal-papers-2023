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

public import Papers.arxiv_2302_07847.Defs
import PaperLib.Analysis.HilbertCStarModule.Surjectivity

/-!
# Basic Properties of Controlled `⋆-K`-Operator Frames (`arXiv:2302.07847`)

This module formalizes Propositions 1–3 of Section 2 of Hatim Labrigui, Mohamed Rossafi,
Abdeslam Touri, and Nadia Assila, *Controlled $\ast$-K-operator frame for
$End_\mathcal{A}^\ast(\mathcal{H})$* (`arXiv:2302.07847`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2302_07847.controlledStarKOperatorFrame_of_controlledStarOperatorFrame`:
  Section 2, Proposition 1 (every `(C, C')`-controlled `⋆`-operator frame is a
  `(C, C')`-controlled `⋆-K`-operator frame).
* `Papers.arxiv_2302_07847.controlledStarOperatorFrame_of_surjective`: Section 2,
  Proposition 2 (surjectivity of `K` promotes a `(C, C')`-controlled `⋆-K`-operator frame to a
  `(C, C')`-controlled `⋆`-operator frame).
* `Papers.arxiv_2302_07847.controlledStarKOperatorFrame_of_starKOperatorFrame`: Section 2,
  Proposition 3 (repaired with the mutual commutativity hypothesis `C * C' = C' * C`).

## Source correspondence

* Section 2, Proposition 1 — `controlledStarKOperatorFrame_of_controlledStarOperatorFrame`.
* Section 2, Proposition 2 — `controlledStarOperatorFrame_of_surjective`.
* Section 2, Proposition 3 — `controlledStarKOperatorFrame_of_starKOperatorFrame`.

## Formalization Notes

See `README.md#formalization-notes` for Section 2, Proposition 3 (missing mutual commutativity
`C * C' = C' * C` needed for `(C * C')^{1/2}`).
-/

public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace

namespace Papers.arxiv_2302_07847

open CStarModule

section Helpers

private lemma real_smul_conjugate {A : Type*} [CStarAlgebra A] (r : ℝ) (a u : A) :
    (r • a) * u * star (r • a) = (r * r) • (a * u * star a) := by
  have hstar : star (r • a) = r • star a := by
    rw [star_smul, star_trivial]
  rw [hstar, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]

private lemma isSelfAdjoint_comm_star {A H : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]
    {X C : AdjointableEnd A H} (hC : IsSelfAdjoint C) (h : X * C = C * X) :
    C * star X = star X * C := by
  have h1 := congrArg star h
  have hs1 : star (X * C) = star C * star X := AdjointableMap.symm_comp X C
  have hs2 : star (C * X) = star X * star C := AdjointableMap.symm_comp C X
  rw [hs1, hs2, hC.star_eq] at h1
  exact h1

private lemma inner_adjoint_sq_le_norm_sq {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]
    [CompleteSpace H] (K : AdjointableEnd A H) (x : H) :
    ⟪K.adjoint x, K.adjoint x⟫_A ≤ ‖K‖ ^ 2 • ⟪x, x⟫_A := by
  rw [← AdjointableMap.symm_apply]
  have hle := paschke_inner_map_self_le (star K) x
  simpa only [AdjointableMap.star_def, AdjointableMap.norm_symm] using hle

end Helpers

section Propositions1to3

variable {A H I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H] [CompleteSpace H]

/-- **Section 2, Proposition 1**: every `(C, C')`-controlled `*`-operator frame for
`AdjointableEnd A H` is also a `(C, C')`-controlled `*-K`-operator frame for every
`K : AdjointableEnd A H`. -/
theorem controlledStarKOperatorFrame_of_controlledStarOperatorFrame
    {C C' : AdjointableEnd A H} {T : I → AdjointableEnd A H}
    (hT : IsControlledStarOperatorFrame C C' T) (K : AdjointableEnd A H) :
    IsControlledStarKOperatorFrame C C' K T := by
  rw [isControlledStarOperatorFrame_iff, isControlledStarKOperatorFrame_iff] at hT
  obtain ⟨A_bd, B_bd, hTB⟩ := hT
  rw [isControlledStarKOperatorFrame_iff]
  by_cases hK : ‖K‖ = 0
  · refine ⟨A_bd, B_bd, hTB.toBesselWith, hTB.lower_ne_zero, fun x ↦ ?_⟩
    have hK0 : K = 0 := norm_eq_zero.mp hK
    have hadj0 : K.adjoint = 0 := by rw [hK0]; rfl
    rw [hadj0, zero_apply, inner_zero_left, mul_zero, zero_mul]
    have hlow := hTB.lower_le x
    have h1x : ⟪(1 : AdjointableEnd A H).adjoint x,
        (1 : AdjointableEnd A H).adjoint x⟫_A = ⟪x, x⟫_A := by
      simp only [AdjointableMap.adjoint_one, one_apply_eq_self]
    rw [h1x] at hlow
    exact (CStarAlgebra.conjugate_nonneg_of_nonneg' A_bd inner_self_nonneg).trans hlow
  · have hK_pos : 0 < ‖K‖ := lt_of_le_of_ne (norm_nonneg K) (Ne.symm hK)
    let A' : A := ‖K‖⁻¹ • A_bd
    have hA' : A' ≠ 0 := smul_ne_zero (inv_ne_zero hK) hTB.lower_ne_zero
    refine ⟨A', B_bd, hTB.toBesselWith, hA', fun x ↦ ?_⟩
    have hK_le : ⟪K.adjoint x, K.adjoint x⟫_A ≤ ‖K‖ ^ 2 • ⟪x, x⟫_A :=
      inner_adjoint_sq_le_norm_sq K x
    have hconj := CStarAlgebra.conjugate_le_conjugate A' hK_le
    have hlhs : A' * (‖K‖ ^ 2 • ⟪x, x⟫_A) * star A' = A_bd * ⟪x, x⟫_A * star A_bd := by
      dsimp [A']
      rw [real_smul_conjugate, mul_smul_comm, smul_mul_assoc, smul_smul]
      have hcoef : ‖K‖⁻¹ * ‖K‖⁻¹ * ‖K‖ ^ 2 = 1 := by field_simp
      rw [hcoef, one_smul]
    have hlow := hTB.lower_le x
    have h1x : ⟪(1 : AdjointableEnd A H).adjoint x,
        (1 : AdjointableEnd A H).adjoint x⟫_A = ⟪x, x⟫_A := by
      simp only [AdjointableMap.adjoint_one, one_apply_eq_self]
    rw [h1x] at hlow
    exact hconj.trans (hlhs ▸ hlow)

/-- **Section 2, Proposition 2**: if `T` is a `(C, C')`-controlled `*-K`-operator frame and `K`
is surjective, then `T` is a `(C, C')`-controlled `*`-operator frame. -/
theorem controlledStarOperatorFrame_of_surjective
    {C C' K : AdjointableEnd A H} {T : I → AdjointableEnd A H}
    (hT : IsControlledStarKOperatorFrame C C' K T) (hK : Function.Surjective K) :
    IsControlledStarOperatorFrame C C' T := by
  rw [isControlledStarKOperatorFrame_iff] at hT
  obtain ⟨A_bd, B_bd, hTB⟩ := hT
  obtain ⟨m', hm', hm'_le⟩ :=
    ((arambasic_surjective_tfae_three K).out 1 3).mp hK
  let A' : A := Real.sqrt m' • A_bd
  have hA' : A' ≠ 0 := smul_ne_zero (Real.sqrt_pos.mpr hm').ne' hTB.lower_ne_zero
  rw [isControlledStarOperatorFrame_iff, isControlledStarKOperatorFrame_iff]
  refine ⟨A', B_bd, hTB.toBesselWith, hA', fun x ↦ ?_⟩
  simp only [AdjointableMap.adjoint_one, one_apply_eq_self]
  have hconj := CStarAlgebra.conjugate_le_conjugate A_bd (hm'_le x)
  have hmul : A_bd * (m' • ⟪x, x⟫_A) * star A_bd = A' * ⟪x, x⟫_A * star A' := by
    dsimp [A']
    rw [real_smul_conjugate, mul_smul_comm, smul_mul_assoc, Real.mul_self_sqrt hm'.le]
  exact (hmul ▸ hconj).trans (hTB.lower_le x)

/-- **Section 2, Proposition 3 (repaired)**: if `C, C' ∈ GL⁺(H)` commute with each other,
commute with `T i` for all `i`, and commute with `K`, then every `*-K`-operator frame `T`
is a `(C, C')`-controlled `*-K`-operator frame. -/
theorem controlledStarKOperatorFrame_of_starKOperatorFrame
    {C C' K : AdjointableEnd A H} {T : I → AdjointableEnd A H}
    (hC : IsPosInvertible C) (hC' : IsPosInvertible C')
    (hCC' : C * C' = C' * C) (hcommT : ∀ i : I, C * T i = T i * C)
    (hcommT' : ∀ i : I, C' * T i = T i * C') (hcommK : C * K = K * C)
    (hcommK' : C' * K = K * C') (hT : IsStarKOperatorFrame K T) :
    IsControlledStarKOperatorFrame C C' K T := by
  rw [isStarKOperatorFrame_iff, isControlledStarKOperatorFrame_iff] at hT
  obtain ⟨A_bd, B_bd, hTB⟩ := hT
  let W : AdjointableEnd A H := CFC.sqrt (C * C')
  have hCC'_nn : 0 ≤ C * C' :=
    AdjointableEnd.mul_nonneg_of_commute hC.nonneg hC'.nonneg hCC'
  have hW_nn : 0 ≤ W := CFC.sqrt_nonneg (C * C')
  have hW_sa : IsSelfAdjoint W := IsSelfAdjoint.of_nonneg hW_nn
  have hW_sq : W * W = C * C' := CFC.sqrt_mul_sqrt_self (C * C') hCC'_nn
  have hW_unit : IsUnit W :=
    AdjointableEnd.isUnit_cfcSqrt_of_isUnit hCC'_nn (hC.isUnit.mul hC'.isUnit)
  have hW_surj : Function.Surjective W :=
    ((AdjointableEnd.isUnit_iff_bijective W).mp hW_unit).2
  have hW_commT : ∀ i : I, W * T i = T i * W := fun i ↦
    (AdjointableEnd.commute_cfcSqrt_of_commute (hcommT i) (hcommT' i)).eq
  have hW_commK : W * K = K * W :=
    (AdjointableEnd.commute_cfcSqrt_of_commute hcommK hcommK').eq
  have hW_commKadj : W * star K = star K * W :=
    isSelfAdjoint_comm_star hW_sa hW_commK.symm
  have hinner_eq : ∀ (i : I) (x : H), ⟪T i (C x), T i (C' x)⟫_A = ⟪T i (W x), T i (W x)⟫_A := by
    intro i x
    have hTiC : T i (C x) = C (T i x) := by
      rw [← AdjointableMap.mul_apply, ← hcommT i, AdjointableMap.mul_apply]
    have hTiC' : T i (C' x) = C' (T i x) := by
      rw [← AdjointableMap.mul_apply, ← hcommT' i, AdjointableMap.mul_apply]
    have hTiW : T i (W x) = W (T i x) := by
      rw [← AdjointableMap.mul_apply, ← hW_commT i, AdjointableMap.mul_apply]
    rw [hTiC, hTiC', hTiW]
    calc ⟪C (T i x), C' (T i x)⟫_A
        = ⟪T i x, C.adjoint (C' (T i x))⟫_A := C.inner_map_left (T i x) (C' (T i x))
      _ = ⟪T i x, (C * C') (T i x)⟫_A := by rw [hC.adjoint_apply]; rfl
      _ = ⟪T i x, (W * W) (T i x)⟫_A := by rw [hW_sq]
      _ = ⟪T i x, W.adjoint (W (T i x))⟫_A := by
            rw [AdjointableMap.mul_apply, ← AdjointableMap.symm_apply, ← AdjointableMap.star_def,
              hW_sa.star_eq]
      _ = ⟪W (T i x), W (T i x)⟫_A := (W.inner_map_left (T i x) (W (T i x))).symm
  have hsum : ∀ x : H, Summable fun i : I ↦ ⟪T i (C x), T i (C' x)⟫_A := by
    intro x
    simp_rw [hinner_eq]
    simpa only [AdjointableMap.one_apply] using hTB.summable (W x)
  have htsum_eq : ∀ x : H,
      ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A = ∑' i : I, ⟪T i (W x), T i (W x)⟫_A := by
    intro x
    simp_rw [hinner_eq]
  obtain ⟨m, hm, hm_le⟩ :=
    ((arambasic_surjective_tfae_three W).out 1 3).mp hW_surj
  let A' : A := Real.sqrt m • A_bd
  have hA' : A' ≠ 0 := smul_ne_zero (Real.sqrt_pos.mpr hm).ne' hTB.lower_ne_zero
  have hlow_all : ∀ x : H,
      A' * ⟪K.adjoint x, K.adjoint x⟫_A * star A' ≤ ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A := by
    intro x
    rw [htsum_eq]
    have hmK := hm_le (K.adjoint x)
    have hWK_eq : W.adjoint (K.adjoint x) = K.adjoint (W x) := by
      have h1 : W.adjoint (K.adjoint x) = (W * star K) x := by
        rw [AdjointableMap.mul_apply, ← AdjointableMap.symm_apply, ← AdjointableMap.star_def,
          hW_sa.star_eq]
        rfl
      have h2 : K.adjoint (W x) = (star K * W) x := rfl
      rw [h1, h2, hW_commKadj]
    rw [hWK_eq] at hmK
    have hconj := CStarAlgebra.conjugate_le_conjugate A_bd hmK
    have hrew : A_bd * (m • ⟪K.adjoint x, K.adjoint x⟫_A) * star A_bd =
        A' * ⟪K.adjoint x, K.adjoint x⟫_A * star A' := by
      dsimp [A']
      rw [real_smul_conjugate, mul_smul_comm, smul_mul_assoc, Real.mul_self_sqrt hm.le]
    have hlowWx := hTB.lower_le (W x)
    simp only [AdjointableMap.one_apply] at hlowWx
    exact (hrew ▸ hconj).trans hlowWx
  rw [isControlledStarKOperatorFrame_iff]
  by_cases hW0 : ‖W‖ = 0
  · refine ⟨A', B_bd, ⟨hC, hC', hTB.upper_ne_zero, hsum, fun x ↦ ?_⟩, hA', hlow_all⟩
    have hW_zero : W = 0 := norm_eq_zero.mp hW0
    have h10 : (1 : AdjointableEnd A H) = 0 := by
      obtain ⟨w, hw⟩ := hW_unit
      have h2 := congrArg (fun z : AdjointableEnd A H ↦ z * (↑w⁻¹ : AdjointableEnd A H)) hW_zero
      simpa only [← hw, w.mul_inv, zero_mul] using h2
    have hx0 : x = 0 := by
      calc x = (1 : AdjointableEnd A H) x := (AdjointableMap.one_apply x).symm
        _ = (0 : AdjointableEnd A H) x := by rw [h10]
        _ = 0 := rfl
    subst hx0
    simp only [map_zero, inner_zero_left, tsum_zero]
    exact CStarAlgebra.conjugate_nonneg_of_nonneg' B_bd (le_refl (0 : A))
  · let B' : A := ‖W‖ • B_bd
    have hB' : B' ≠ 0 := smul_ne_zero hW0 hTB.upper_ne_zero
    refine ⟨A', B', ⟨hC, hC', hB', hsum, fun x ↦ ?_⟩, hA', hlow_all⟩
    rw [htsum_eq]
    have hupWx := hTB.upper_le (W x)
    simp only [AdjointableMap.one_apply] at hupWx
    have hW_le : ⟪W x, W x⟫_A ≤ ‖W‖ ^ 2 • ⟪x, x⟫_A := W.inner_map_self_le x
    have hconj := CStarAlgebra.conjugate_le_conjugate B_bd hW_le
    have hrew : B_bd * (‖W‖ ^ 2 • ⟪x, x⟫_A) * star B_bd = B' * ⟪x, x⟫_A * star B' := by
      dsimp [B']
      rw [real_smul_conjugate, mul_smul_comm, smul_mul_assoc, sq]
    exact hupWx.trans (hconj.trans_eq hrew)

end Propositions1to3

end Papers.arxiv_2302_07847
