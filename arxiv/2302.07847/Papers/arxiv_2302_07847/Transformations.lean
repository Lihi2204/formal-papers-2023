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

public import Papers.arxiv_2302_07847.FrameOperators

/-!
# Operator Perturbations, Best Bounds, and Homomorphism Transfers (`arXiv:2302.07847`)

This module formalizes Theorems 1, 2, and 3 of Section 2 of Hatim Labrigui, Mohamed Rossafi,
Abdeslam Touri, and Nadia Assila, *Controlled $\ast$-K-operator frame for
$End_\mathcal{A}^\ast(\mathcal{H})$* (`arXiv:2302.07847`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2302_07847.controlledStarKOperatorFrame_comp_right`,
  `Papers.arxiv_2302_07847.controlledFrameOp_comp_right`: Section 2, Theorem 1 (generalized
  without assuming `Q` commutes with `K`).
* `Papers.arxiv_2302_07847.controlledStarKOperatorFrame_comp_right_of_isUnit`,
  `Papers.arxiv_2302_07847.bestPosFrameBounds_comp_right_bounds`: Section 2, Theorem 2 (repaired
  for positive best frame bounds with sharp lower bound `‖Q⁻¹‖⁻¹ • B ≤ N`).
* `Papers.arxiv_2302_07847.liftAdjointableToSecond`,
  `Papers.arxiv_2302_07847.controlledStarKOperatorFrame_transfer`,
  `Papers.arxiv_2302_07847.controlledFrameOp_transfer`: Section 2, Theorem 3 (repaired with
  nonzero transferred bounds `φ A ≠ 0`, `φ B ≠ 0`, `θ K = K θ`, and `θ Tᵢ* = Tᵢ* θ`).

## Source correspondence

* Section 2, Theorem 1 — `controlledStarKOperatorFrame_comp_right`,
  `controlledFrameOp_comp_right`.
* Section 2, Theorem 2 — `controlledStarKOperatorFrame_comp_right_of_isUnit`,
  `bestPosFrameBounds_comp_right_bounds`.
* Section 2, Theorem 3 — `controlledStarKOperatorFrame_transfer`, `controlledFrameOp_transfer`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 2 and Theorem 3.
-/

@[expose] public section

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

private lemma isUnit_comm_inv {A H : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]
    {Q C : AdjointableEnd A H} (hQ : IsUnit Q) (h : Q * C = C * Q) :
    (↑hQ.unit⁻¹ : AdjointableEnd A H) * C = C * (↑hQ.unit⁻¹ : AdjointableEnd A H) := by
  let qinv : AdjointableEnd A H := ↑hQ.unit⁻¹
  calc qinv * C = qinv * C * (Q * qinv) := by
        rw [← hQ.unit_spec, hQ.unit.mul_inv, mul_one]
    _ = qinv * (C * Q) * qinv := by simp only [mul_assoc]
    _ = qinv * (Q * C) * qinv := by rw [h]
    _ = (qinv * Q) * C * qinv := by simp only [mul_assoc]
    _ = C * qinv := by rw [← hQ.unit_spec, hQ.unit.inv_mul, one_mul]

end Helpers

section Theorems1and2

variable {A H I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H] [CompleteSpace H]

/-- **Section 2, Theorem 1 (frame property)**: if `T` is a `(C, C')`-controlled `*-K`-operator
frame and `Q : AdjointableEnd A H` commutes with `C` and `C'`, then `fun i ↦ T i * Q` is a
`(C, C')`-controlled `*-(star Q * K)`-operator frame. (Commutativity of `Q` with `K` is not
required.) -/
theorem controlledStarKOperatorFrame_comp_right
    {C C' K Q : AdjointableEnd A H} {T : I → AdjointableEnd A H}
    (hT : IsControlledStarKOperatorFrame C C' K T)
    (hQC : Q * C = C * Q) (hQC' : Q * C' = C' * Q) :
    IsControlledStarKOperatorFrame C C' (star Q * K) (fun i : I ↦ T i * Q) := by
  rw [isControlledStarKOperatorFrame_iff] at hT ⊢
  obtain ⟨A_bd, B_bd, hTB⟩ := hT
  have hsum : ∀ x : H, Summable fun i : I ↦ ⟪(T i * Q) (C x), (T i * Q) (C' x)⟫_A := by
    intro x
    have heq : (fun i : I ↦ ⟪(T i * Q) (C x), (T i * Q) (C' x)⟫_A) =
        fun i : I ↦ ⟪T i (C (Q x)), T i (C' (Q x))⟫_A := by
      ext i
      rw [AdjointableMap.mul_apply, AdjointableMap.mul_apply, ← AdjointableMap.mul_apply Q C,
        hQC, AdjointableMap.mul_apply, ← AdjointableMap.mul_apply Q C', hQC',
        AdjointableMap.mul_apply]
    rw [heq]
    exact hTB.summable (Q x)
  have htsum_eq : ∀ x : H,
      ∑' i : I, ⟪(T i * Q) (C x), (T i * Q) (C' x)⟫_A =
        ∑' i : I, ⟪T i (C (Q x)), T i (C' (Q x))⟫_A := by
    intro x
    refine tsum_congr fun i ↦ ?_
    rw [AdjointableMap.mul_apply, AdjointableMap.mul_apply, ← AdjointableMap.mul_apply Q C, hQC,
      AdjointableMap.mul_apply, ← AdjointableMap.mul_apply Q C', hQC', AdjointableMap.mul_apply]
  have hK_adj : ∀ x : H, (star Q * K).adjoint x = K.adjoint (Q x) := by
    intro x
    rw [← AdjointableMap.symm_apply, ← AdjointableMap.star_def, star_mul, star_star]
    rfl
  have hlow_all : ∀ x : H,
      A_bd * ⟪(star Q * K).adjoint x, (star Q * K).adjoint x⟫_A * star A_bd ≤
        ∑' i : I, ⟪(T i * Q) (C x), (T i * Q) (C' x)⟫_A := by
    intro x
    rw [hK_adj, htsum_eq]
    exact hTB.lower_le (Q x)
  by_cases hQ0 : ‖Q‖ = 0
  · refine ⟨A_bd, B_bd, ⟨hTB.posInvertible_left, hTB.posInvertible_right, hTB.upper_ne_zero,
      hsum, fun x ↦ ?_⟩, hTB.lower_ne_zero, hlow_all⟩
    have hQ_zero : Q = 0 := norm_eq_zero.mp hQ0
    rw [htsum_eq, hQ_zero]
    simp only [AdjointableMap.zero_apply, map_zero, CStarModule.inner_zero_left, tsum_zero]
    exact CStarAlgebra.conjugate_nonneg_of_nonneg' B_bd inner_self_nonneg
  · let B' : A := ‖Q‖ • B_bd
    have hB' : B' ≠ 0 := smul_ne_zero hQ0 hTB.upper_ne_zero
    refine ⟨A_bd, B', ⟨hTB.posInvertible_left, hTB.posInvertible_right, hB', hsum, fun x ↦ ?_⟩,
      hTB.lower_ne_zero, hlow_all⟩
    rw [htsum_eq]
    have hupQx := hTB.upper_le (Q x)
    have hQ_le : ⟪Q x, Q x⟫_A ≤ ‖Q‖ ^ 2 • ⟪x, x⟫_A := Q.inner_map_self_le x
    have hconj := CStarAlgebra.conjugate_le_conjugate B_bd hQ_le
    have hrew : B_bd * (‖Q‖ ^ 2 • ⟪x, x⟫_A) * star B_bd = B' * ⟪x, x⟫_A * star B' := by
      dsimp [B']
      rw [real_smul_conjugate, mul_smul_comm, smul_mul_assoc, sq]
    exact hupQx.trans (hconj.trans_eq hrew)

/-- **Section 2, Theorem 1 (frame operator identity)**: if `Q` commutes with `C` and `C'`, then
the frame operator of `fun i ↦ T i * Q` equals `star Q * S_{(C,C')} * Q`. -/
theorem controlledFrameOp_comp_right
    {C C' K Q : AdjointableEnd A H} {T : I → AdjointableEnd A H}
    (hT : IsControlledStarKOperatorFrame C C' K T) (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C')
    (hQC : Q * C = C * Q) (hQC' : Q * C' = C' * Q) :
    let hB : IsControlledStarBessel C C' T := hT.toBessel
    let hTQ : IsControlledStarKOperatorFrame C C' (star Q * K) (fun i : I ↦ T i * Q) :=
      controlledStarKOperatorFrame_comp_right hT hQC hQC'
    let hcommTQ : ∀ i : I,
        C * ((T i * Q).symm * (T i * Q)) = ((T i * Q).symm * (T i * Q)) * C := fun i ↦ by
      have hQs : C * star Q = star Q * C :=
        isSelfAdjoint_comm_star hT.toBessel.choose_spec.1.isSelfAdjoint hQC
      have hrew : (T i * Q).symm * (T i * Q) = star Q * ((T i).symm * T i) * Q := by
        rw [← AdjointableMap.star_def (T i * Q), star_mul, AdjointableMap.star_def (T i)]
        simp only [mul_assoc]
      calc C * ((T i * Q).symm * (T i * Q))
          = (C * star Q) * ((T i).symm * T i) * Q := by rw [hrew]; simp only [mul_assoc]
        _ = star Q * (C * ((T i).symm * T i)) * Q := by rw [hQs]; simp only [mul_assoc]
        _ = star Q * ((T i).symm * T i) * (C * Q) := by rw [hcommT i]; simp only [mul_assoc]
        _ = ((T i * Q).symm * (T i * Q)) * C := by rw [← hQC, hrew]; simp only [mul_assoc]
    let hcommTQ' : ∀ i : I,
        C' * ((T i * Q).symm * (T i * Q)) = ((T i * Q).symm * (T i * Q)) * C' := fun i ↦ by
      have hQs' : C' * star Q = star Q * C' :=
        isSelfAdjoint_comm_star hT.toBessel.choose_spec.2.1.isSelfAdjoint hQC'
      have hrew : (T i * Q).symm * (T i * Q) = star Q * ((T i).symm * T i) * Q := by
        rw [← AdjointableMap.star_def (T i * Q), star_mul, AdjointableMap.star_def (T i)]
        simp only [mul_assoc]
      calc C' * ((T i * Q).symm * (T i * Q))
          = (C' * star Q) * ((T i).symm * T i) * Q := by rw [hrew]; simp only [mul_assoc]
        _ = star Q * (C' * ((T i).symm * T i)) * Q := by rw [hQs']; simp only [mul_assoc]
        _ = star Q * ((T i).symm * T i) * (C' * Q) := by rw [hcommT' i]; simp only [mul_assoc]
        _ = ((T i * Q).symm * (T i * Q)) * C' := by rw [← hQC', hrew]; simp only [mul_assoc]
    controlledFrameOp C C' (fun i : I ↦ T i * Q) hTQ.toBessel hCC' hcommTQ hcommTQ' =
      star Q * controlledFrameOp C C' T hB hCC' hcommT hcommT' * Q := by
  intro hB hTQ hcommTQ hcommTQ'
  ext x
  refine ext_inner_right A fun y ↦ ?_
  rw [inner_controlledFrameOp_eq_tsum C C' (fun i ↦ T i * Q) hTQ.toBessel hCC' hcommTQ hcommTQ']
  have hlhs : ⟪(star Q * controlledFrameOp C C' T hB hCC' hcommT hcommT' * Q) x, y⟫_A =
      ⟪controlledFrameOp C C' T hB hCC' hcommT hcommT' (Q x), Q y⟫_A := by
    calc ⟪(star Q * controlledFrameOp C C' T hB hCC' hcommT hcommT' * Q) x, y⟫_A
        = ⟪Q.adjoint (controlledFrameOp C C' T hB hCC' hcommT hcommT' (Q x)), y⟫_A := rfl
      _ = ⟪controlledFrameOp C C' T hB hCC' hcommT hcommT' (Q x), Q y⟫_A :=
            (Q.inner_map_right (controlledFrameOp C C' T hB hCC' hcommT hcommT' (Q x)) y).symm
  rw [hlhs, inner_controlledFrameOp_eq_tsum C C' T hB hCC' hcommT hcommT' (Q x) (Q y)]
  refine tsum_congr fun i ↦ ?_
  rw [AdjointableMap.mul_apply, AdjointableMap.mul_apply, ← AdjointableMap.mul_apply Q C, hQC,
    AdjointableMap.mul_apply, ← AdjointableMap.mul_apply Q C', hQC', AdjointableMap.mul_apply]

/-- **Section 2, Theorem 2 (frame existence)**: if `T` is a `(C, C')`-controlled
`*-K`-operator frame and `Q` is an invertible adjointable operator commuting with `C, C'` whose
inverse commutes with `K.adjoint`, then `fun i ↦ T i * Q` is a `(C, C')`-controlled
`*-K`-operator frame. -/
theorem controlledStarKOperatorFrame_comp_right_of_isUnit
    {C C' K Q : AdjointableEnd A H} {T : I → AdjointableEnd A H}
    (hT : IsControlledStarKOperatorFrame C C' K T) (hQ : IsUnit Q)
    (hQC : Q * C = C * Q) (hQC' : Q * C' = C' * Q)
    (hQinv_K : (↑hQ.unit⁻¹ : AdjointableEnd A H) * K.symm =
      K.symm * (↑hQ.unit⁻¹ : AdjointableEnd A H)) :
    IsControlledStarKOperatorFrame C C' K (fun i : I ↦ T i * Q) := by
  rw [isControlledStarKOperatorFrame_iff] at hT ⊢
  obtain ⟨A_bd, B_bd, hTB⟩ := hT
  let Qinv : AdjointableEnd A H := ↑hQ.unit⁻¹
  have hsum : ∀ x : H, Summable fun i : I ↦ ⟪(T i * Q) (C x), (T i * Q) (C' x)⟫_A := by
    intro x
    have heq : (fun i : I ↦ ⟪(T i * Q) (C x), (T i * Q) (C' x)⟫_A) =
        fun i : I ↦ ⟪T i (C (Q x)), T i (C' (Q x))⟫_A := by
      ext i
      rw [AdjointableMap.mul_apply, AdjointableMap.mul_apply, ← AdjointableMap.mul_apply Q C,
        hQC, AdjointableMap.mul_apply, ← AdjointableMap.mul_apply Q C', hQC',
        AdjointableMap.mul_apply]
    rw [heq]
    exact hTB.summable (Q x)
  have htsum_eq : ∀ x : H,
      ∑' i : I, ⟪(T i * Q) (C x), (T i * Q) (C' x)⟫_A =
        ∑' i : I, ⟪T i (C (Q x)), T i (C' (Q x))⟫_A := by
    intro x
    refine tsum_congr fun i ↦ ?_
    rw [AdjointableMap.mul_apply, AdjointableMap.mul_apply, ← AdjointableMap.mul_apply Q C, hQC,
      AdjointableMap.mul_apply, ← AdjointableMap.mul_apply Q C', hQC', AdjointableMap.mul_apply]
  by_cases hQ0 : ‖Q‖ = 0
  · refine ⟨A_bd, B_bd, ⟨hTB.posInvertible_left, hTB.posInvertible_right, hTB.upper_ne_zero,
      hsum, fun x ↦ ?_⟩, hTB.lower_ne_zero, fun x ↦ ?_⟩
    · have hQ_zero : Q = 0 := norm_eq_zero.mp hQ0
      rw [htsum_eq, hQ_zero]
      simp only [AdjointableMap.zero_apply, map_zero, CStarModule.inner_zero_left, tsum_zero]
      exact CStarAlgebra.conjugate_nonneg_of_nonneg' B_bd inner_self_nonneg
    · have hQ_zero : Q = 0 := norm_eq_zero.mp hQ0
      have h10 : (1 : AdjointableEnd A H) = 0 := by
        calc (1 : AdjointableEnd A H) = Q * Qinv := by rw [← hQ.unit_spec, hQ.unit.mul_inv]
          _ = 0 * Qinv := by rw [hQ_zero]
          _ = 0 := zero_mul _
      have hx0 : x = 0 := by
        calc x = (1 : AdjointableEnd A H) x := (AdjointableMap.one_apply x).symm
          _ = (0 : AdjointableEnd A H) x := by rw [h10]
          _ = 0 := rfl
      subst hx0
      simp only [map_zero, CStarModule.inner_zero_left, mul_zero, zero_mul, tsum_zero, le_refl]
  · have hQinv0 : ‖Qinv‖ ≠ 0 := by
      intro h0
      have hQinv_zero : Qinv = 0 := norm_eq_zero.mp h0
      have h10 : (1 : AdjointableEnd A H) = 0 := by
        calc (1 : AdjointableEnd A H) = Q * Qinv := by rw [← hQ.unit_spec, hQ.unit.mul_inv]
          _ = Q * 0 := by rw [hQinv_zero]
          _ = 0 := mul_zero _
      have hQ1 : Q = 0 := by rw [← mul_one Q, h10, mul_zero]
      exact hQ0 (by rw [hQ1, norm_zero])
    let A' : A := ‖Qinv‖⁻¹ • A_bd
    let B' : A := ‖Q‖ • B_bd
    have hA' : A' ≠ 0 := smul_ne_zero (inv_ne_zero hQinv0) hTB.lower_ne_zero
    have hB' : B' ≠ 0 := smul_ne_zero hQ0 hTB.upper_ne_zero
    refine ⟨A', B', ⟨hTB.posInvertible_left, hTB.posInvertible_right, hB', hsum, fun x ↦ ?_⟩,
      hA', fun x ↦ ?_⟩
    · rw [htsum_eq]
      have hupQx := hTB.upper_le (Q x)
      have hQ_le : ⟪Q x, Q x⟫_A ≤ ‖Q‖ ^ 2 • ⟪x, x⟫_A := Q.inner_map_self_le x
      have hconj := CStarAlgebra.conjugate_le_conjugate B_bd hQ_le
      have hrew : B_bd * (‖Q‖ ^ 2 • ⟪x, x⟫_A) * star B_bd = B' * ⟪x, x⟫_A * star B' := by
        dsimp [B']
        rw [real_smul_conjugate, mul_smul_comm, smul_mul_assoc, sq]
      exact hupQx.trans (hconj.trans_eq hrew)
    · rw [htsum_eq]
      have hKx : K.adjoint x = Qinv (K.adjoint (Q x)) := by
        calc K.adjoint x = K.symm ((Qinv * Q) x) := by
              rw [← hQ.unit_spec, hQ.unit.inv_mul, AdjointableMap.one_apply,
                AdjointableMap.symm_apply]
          _ = (K.symm * Qinv) (Q x) := rfl
          _ = (Qinv * K.symm) (Q x) := by rw [hQinv_K]
          _ = Qinv (K.adjoint (Q x)) := rfl
      have hle_K : ⟪K.adjoint x, K.adjoint x⟫_A ≤
          ‖Qinv‖ ^ 2 • ⟪K.adjoint (Q x), K.adjoint (Q x)⟫_A := by
        rw [hKx]
        exact Qinv.inner_map_self_le (K.adjoint (Q x))
      have hconj := CStarAlgebra.conjugate_le_conjugate A' hle_K
      have hrew : A' * (‖Qinv‖ ^ 2 • ⟪K.adjoint (Q x), K.adjoint (Q x)⟫_A) * star A' =
          A_bd * ⟪K.adjoint (Q x), K.adjoint (Q x)⟫_A * star A_bd := by
        dsimp [A']
        rw [real_smul_conjugate, mul_smul_comm, smul_mul_assoc, smul_smul]
        have hcoef : ‖Qinv‖⁻¹ * ‖Qinv‖⁻¹ * ‖Qinv‖ ^ 2 = 1 := by field_simp
        rw [hcoef, one_smul]
      exact hconj.trans (hrew ▸ hTB.lower_le (Q x))

/-- **Section 2, Theorem 2 (repaired)**: for best positive frame bounds `(A_bd, B_bd)` of `T` and
`(M_bd, N_bd)` of `fun i ↦ T i * Q`, we have
`‖Q⁻¹‖⁻¹ • A_bd ≤ M_bd ≤ ‖Q‖ • A_bd` and `‖Q⁻¹‖⁻¹ • B_bd ≤ N_bd ≤ ‖Q‖ • B_bd`. -/
theorem bestPosFrameBounds_comp_right_bounds
    {C C' K Q : AdjointableEnd A H} {T : I → AdjointableEnd A H}
    {A_bd B_bd M_bd N_bd : A}
    (hT_best : IsBestPosFrameBounds C C' K T A_bd B_bd)
    (hQ : IsUnit Q) (hQC : Q * C = C * Q) (hQC' : Q * C' = C' * Q)
    (hQinv_K : (↑hQ.unit⁻¹ : AdjointableEnd A H) * K.symm =
      K.symm * (↑hQ.unit⁻¹ : AdjointableEnd A H))
    (hTQ_best : IsBestPosFrameBounds C C' K (fun i : I ↦ T i * Q) M_bd N_bd) :
    let Qinv : AdjointableEnd A H := ↑hQ.unit⁻¹
    ‖Qinv‖⁻¹ • A_bd ≤ M_bd ∧ M_bd ≤ ‖Q‖ • A_bd ∧
      ‖Qinv‖⁻¹ • B_bd ≤ N_bd ∧ N_bd ≤ ‖Q‖ • B_bd := by
  intro Qinv
  have hT_with := hT_best.2.2.1
  have hTQ_with := hTQ_best.2.2.1
  have hnt_H : Nontrivial H := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have h2A : IsControlledStarKOperatorFrameWith C C' K T ((2 : ℝ) • A_bd) B_bd := by
      refine ⟨hT_with.toBesselWith, smul_ne_zero (by norm_num) hT_with.lower_ne_zero, fun x ↦ ?_⟩
      have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0
      simp only [map_zero, CStarModule.inner_zero_left, mul_zero, zero_mul, tsum_zero, le_refl]
    have h2le := (hT_best.2.2.2 ((2 : ℝ) • A_bd) B_bd (smul_nonneg (by norm_num) hT_best.1)
      hT_best.2.1 h2A).1
    have hA_nonpos : A_bd ≤ 0 := by
      rw [← sub_nonneg] at h2le
      have hsub : A_bd - (2 : ℝ) • A_bd = -A_bd := by
        rw [two_smul]
        abel
      rw [hsub, neg_nonneg] at h2le
      exact h2le
    exact hT_with.lower_ne_zero (le_antisymm hA_nonpos hT_best.1)
  have hQ_pos : 0 < ‖Q‖ := by
    rw [norm_pos_iff]
    intro h0
    have h10 : (1 : AdjointableEnd A H) = 0 := by
      calc (1 : AdjointableEnd A H) = Q * Qinv := by rw [← hQ.unit_spec, hQ.unit.mul_inv]
        _ = 0 * Qinv := by rw [h0]
        _ = 0 := zero_mul _
    obtain ⟨x, y, hxy⟩ := hnt_H
    have hxy0 : x - y = 0 := by
      calc x - y = (1 : AdjointableEnd A H) (x - y) := (AdjointableMap.one_apply _).symm
        _ = (0 : AdjointableEnd A H) (x - y) := by rw [h10]
        _ = 0 := rfl
    exact hxy (sub_eq_zero.mp hxy0)
  have hQinv_pos : 0 < ‖Qinv‖ := by
    rw [norm_pos_iff]
    intro h0
    have h10 : (1 : AdjointableEnd A H) = 0 := by
      calc (1 : AdjointableEnd A H) = Q * Qinv := by rw [← hQ.unit_spec, hQ.unit.mul_inv]
        _ = Q * 0 := by rw [h0]
        _ = 0 := mul_zero _
    obtain ⟨x, y, hxy⟩ := hnt_H
    have hxy0 : x - y = 0 := by
      calc x - y = (1 : AdjointableEnd A H) (x - y) := (AdjointableMap.one_apply _).symm
        _ = (0 : AdjointableEnd A H) (x - y) := by rw [h10]
        _ = 0 := rfl
    exact hxy (sub_eq_zero.mp hxy0)
  have hT_with_Q : IsControlledStarKOperatorFrameWith C C' K (fun i : I ↦ T i * Q)
      (‖Qinv‖⁻¹ • A_bd) (‖Q‖ • B_bd) := by
    have hrew : ∀ x : H, ∑' i : I, ⟪(T i * Q) (C x), (T i * Q) (C' x)⟫_A =
        ∑' i : I, ⟪T i (C (Q x)), T i (C' (Q x))⟫_A := by
      intro x
      refine tsum_congr fun i ↦ ?_
      rw [AdjointableMap.mul_apply, AdjointableMap.mul_apply, ← AdjointableMap.mul_apply Q C, hQC,
        AdjointableMap.mul_apply, ← AdjointableMap.mul_apply Q C', hQC', AdjointableMap.mul_apply]
    refine ⟨⟨hT_with.posInvertible_left, hT_with.posInvertible_right,
      smul_ne_zero hQ_pos.ne' hT_with.upper_ne_zero, hTQ_with.summable, fun x ↦ ?_⟩,
      smul_ne_zero (inv_ne_zero hQinv_pos.ne') hT_with.lower_ne_zero, fun x ↦ ?_⟩
    · rw [hrew]
      have hupQx := hT_with.upper_le (Q x)
      have hconj := CStarAlgebra.conjugate_le_conjugate B_bd (Q.inner_map_self_le x)
      have hrewB : B_bd * (‖Q‖ ^ 2 • ⟪x, x⟫_A) * star B_bd =
          (‖Q‖ • B_bd) * ⟪x, x⟫_A * star (‖Q‖ • B_bd) := by
        rw [real_smul_conjugate, mul_smul_comm, smul_mul_assoc, sq]
      exact hupQx.trans (hconj.trans_eq hrewB)
    · rw [hrew]
      have hKx : K.adjoint x = Qinv (K.adjoint (Q x)) := by
        calc K.adjoint x = K.symm ((Qinv * Q) x) := by
              rw [← hQ.unit_spec, hQ.unit.inv_mul, AdjointableMap.one_apply,
                AdjointableMap.symm_apply]
          _ = (K.symm * Qinv) (Q x) := rfl
          _ = (Qinv * K.symm) (Q x) := by rw [hQinv_K]
          _ = Qinv (K.adjoint (Q x)) := rfl
      have hle_K : ⟪K.adjoint x, K.adjoint x⟫_A ≤
          ‖Qinv‖ ^ 2 • ⟪K.adjoint (Q x), K.adjoint (Q x)⟫_A := by
        rw [hKx]
        exact Qinv.inner_map_self_le (K.adjoint (Q x))
      have hconj := CStarAlgebra.conjugate_le_conjugate (‖Qinv‖⁻¹ • A_bd) hle_K
      have hrewA : (‖Qinv‖⁻¹ • A_bd) * (‖Qinv‖ ^ 2 • ⟪K.adjoint (Q x), K.adjoint (Q x)⟫_A) *
          star (‖Qinv‖⁻¹ • A_bd) = A_bd * ⟪K.adjoint (Q x), K.adjoint (Q x)⟫_A * star A_bd := by
        rw [real_smul_conjugate, mul_smul_comm, smul_mul_assoc, smul_smul]
        have hcoef : ‖Qinv‖⁻¹ * ‖Qinv‖⁻¹ * ‖Qinv‖ ^ 2 = 1 := by field_simp
        rw [hcoef, one_smul]
      exact hconj.trans (hrewA ▸ hT_with.lower_le (Q x))
  have h1 := hTQ_best.2.2.2 (‖Qinv‖⁻¹ • A_bd) (‖Q‖ • B_bd)
    (smul_nonneg (inv_nonneg.mpr hQinv_pos.le) hT_best.1)
    (smul_nonneg hQ_pos.le hT_best.2.1) hT_with_Q
  have hQinvC : Qinv * C = C * Qinv := isUnit_comm_inv hQ hQC
  have hQinvC' : Qinv * C' = C' * Qinv := isUnit_comm_inv hQ hQC'
  have hT_from_TQ : IsControlledStarKOperatorFrameWith C C' K T
      (‖Q‖⁻¹ • M_bd) (‖Qinv‖ • N_bd) := by
    have hrew : ∀ x : H, ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A =
        ∑' i : I, ⟪(T i * Q) (C (Qinv x)), (T i * Q) (C' (Qinv x))⟫_A := by
      intro x
      refine tsum_congr fun i ↦ ?_
      have h1x : (T i * Q) (C (Qinv x)) = T i (C x) := by
        calc (T i * Q) (C (Qinv x)) = T i ((Q * C * Qinv) x) := rfl
          _ = T i ((C * (Q * Qinv)) x) := by rw [hQC, mul_assoc]
          _ = T i (C x) := by rw [← hQ.unit_spec, hQ.unit.mul_inv, mul_one]
      have h2x : (T i * Q) (C' (Qinv x)) = T i (C' x) := by
        calc (T i * Q) (C' (Qinv x)) = T i ((Q * C' * Qinv) x) := rfl
          _ = T i ((C' * (Q * Qinv)) x) := by rw [hQC', mul_assoc]
          _ = T i (C' x) := by rw [← hQ.unit_spec, hQ.unit.mul_inv, mul_one]
      rw [h1x, h2x]
    refine ⟨⟨hT_with.posInvertible_left, hT_with.posInvertible_right,
      smul_ne_zero hQinv_pos.ne' hTQ_with.upper_ne_zero, hT_with.summable, fun x ↦ ?_⟩,
      smul_ne_zero (inv_ne_zero hQ_pos.ne') hTQ_with.lower_ne_zero, fun x ↦ ?_⟩
    · rw [hrew]
      have hup := hTQ_with.upper_le (Qinv x)
      have hconj := CStarAlgebra.conjugate_le_conjugate N_bd (Qinv.inner_map_self_le x)
      have hrewN : N_bd * (‖Qinv‖ ^ 2 • ⟪x, x⟫_A) * star N_bd =
          (‖Qinv‖ • N_bd) * ⟪x, x⟫_A * star (‖Qinv‖ • N_bd) := by
        rw [real_smul_conjugate, mul_smul_comm, smul_mul_assoc, sq]
      exact hup.trans (hconj.trans_eq hrewN)
    · rw [hrew]
      have hKx : K.adjoint x = Q (K.adjoint (Qinv x)) := by
        calc K.adjoint x = (Q * Qinv * K.symm) x := by
              rw [← hQ.unit_spec, hQ.unit.mul_inv, one_mul, AdjointableMap.symm_apply]
          _ = (Q * (Qinv * K.symm)) x := by rw [mul_assoc]
          _ = (Q * (K.symm * Qinv)) x := by rw [hQinv_K]
          _ = Q (K.adjoint (Qinv x)) := rfl
      have hle_K : ⟪K.adjoint x, K.adjoint x⟫_A ≤
          ‖Q‖ ^ 2 • ⟪K.adjoint (Qinv x), K.adjoint (Qinv x)⟫_A := by
        rw [hKx]
        exact Q.inner_map_self_le (K.adjoint (Qinv x))
      have hconj := CStarAlgebra.conjugate_le_conjugate (‖Q‖⁻¹ • M_bd) hle_K
      have hrewM : (‖Q‖⁻¹ • M_bd) * (‖Q‖ ^ 2 • ⟪K.adjoint (Qinv x), K.adjoint (Qinv x)⟫_A) *
          star (‖Q‖⁻¹ • M_bd) = M_bd * ⟪K.adjoint (Qinv x), K.adjoint (Qinv x)⟫_A * star M_bd := by
        rw [real_smul_conjugate, mul_smul_comm, smul_mul_assoc, smul_smul]
        have hcoef : ‖Q‖⁻¹ * ‖Q‖⁻¹ * ‖Q‖ ^ 2 = 1 := by field_simp
        rw [hcoef, one_smul]
      exact hconj.trans (hrewM ▸ hTQ_with.lower_le (Qinv x))
  have h2 := hT_best.2.2.2 (‖Q‖⁻¹ • M_bd) (‖Qinv‖ • N_bd)
    (smul_nonneg (inv_nonneg.mpr hQ_pos.le) hTQ_best.1)
    (smul_nonneg hQinv_pos.le hTQ_best.2.1) hT_from_TQ
  have hMA : M_bd ≤ ‖Q‖ • A_bd := by
    have hs := smul_le_smul_of_nonneg_left h2.1 hQ_pos.le
    rw [smul_smul, mul_inv_cancel₀ hQ_pos.ne', one_smul] at hs
    exact hs
  have hBN : ‖Qinv‖⁻¹ • B_bd ≤ N_bd := by
    have hs := smul_le_smul_of_nonneg_left h2.2 (inv_nonneg.mpr hQinv_pos.le)
    rw [smul_smul, inv_mul_cancel₀ hQinv_pos.ne', one_smul] at hs
    exact hs
  exact ⟨h1.1, hMA, hBN, h1.2⟩

end Theorems1and2

section LiftToSecond

variable {A B H₁ H₂ : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [SMul A H₁] [CStarModule A H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [SMul B H₂] [CStarModule B H₂] [CompleteSpace H₂]

/-- Lift an operator `X : AdjointableEnd A H₁` commuting with a surjective `φ`-compatible map `θ`
to `AdjointableEnd B H₂` along a `ℂ`-linear identification `ι : H₁ ≃ₗ[ℂ] H₂`. -/
noncomputable def liftAdjointableToSecond (ι : H₁ ≃ₗ[ℂ] H₂) (φ : A →⋆ₙₐ[ℂ] B)
    (θ : H₁ → H₁) (hθ_surj : Function.Surjective θ)
    (hθ_ip : ∀ x y : H₁, ⟪ι (θ x), ι (θ y)⟫_B = φ ⟪x, y⟫_A)
    (X : AdjointableEnd A H₁) (hθX : ∀ x : H₁, θ (X x) = X (θ x))
    (hθXadj : ∀ x : H₁, θ (X.adjoint x) = X.adjoint (θ x)) :
    AdjointableEnd B H₂ :=
  AdjointableMap.ofIsAdjointPair (fun w ↦ ι (X (ι.symm w)))
    (fun w ↦ ι (X.adjoint (ι.symm w))) fun w₁ w₂ ↦ by
      obtain ⟨x₁, hx₁⟩ := hθ_surj (ι.symm w₁)
      obtain ⟨x₂, hx₂⟩ := hθ_surj (ι.symm w₂)
      have hw₁ : w₁ = ι (θ x₁) := by rw [hx₁, ι.apply_symm_apply]
      have hw₂ : w₂ = ι (θ x₂) := by rw [hx₂, ι.apply_symm_apply]
      rw [hw₁, hw₂]
      dsimp only
      rw [ι.symm_apply_apply, ι.symm_apply_apply, ← hθX x₁, ← hθXadj x₂,
        hθ_ip (X x₁) x₂, hθ_ip x₁ (X.adjoint x₂), X.inner_map_left]

@[simp, grind =]
lemma liftAdjointableToSecond_apply (ι : H₁ ≃ₗ[ℂ] H₂) (φ : A →⋆ₙₐ[ℂ] B)
    (θ : H₁ → H₁) (hθ_surj : Function.Surjective θ)
    (hθ_ip : ∀ x y : H₁, ⟪ι (θ x), ι (θ y)⟫_B = φ ⟪x, y⟫_A)
    (X : AdjointableEnd A H₁) (hθX : ∀ x : H₁, θ (X x) = X (θ x))
    (hθXadj : ∀ x : H₁, θ (X.adjoint x) = X.adjoint (θ x)) (w : H₂) :
    liftAdjointableToSecond ι φ θ hθ_surj hθ_ip X hθX hθXadj w = ι (X (ι.symm w)) := rfl

@[simp, grind =]
lemma liftAdjointableToSecond_adjoint_apply (ι : H₁ ≃ₗ[ℂ] H₂) (φ : A →⋆ₙₐ[ℂ] B)
    (θ : H₁ → H₁) (hθ_surj : Function.Surjective θ)
    (hθ_ip : ∀ x y : H₁, ⟪ι (θ x), ι (θ y)⟫_B = φ ⟪x, y⟫_A)
    (X : AdjointableEnd A H₁) (hθX : ∀ x : H₁, θ (X x) = X (θ x))
    (hθXadj : ∀ x : H₁, θ (X.adjoint x) = X.adjoint (θ x)) (w : H₂) :
    (liftAdjointableToSecond ι φ θ hθ_surj hθ_ip X hθX hθXadj).adjoint w =
      ι (X.adjoint (ι.symm w)) := rfl

end LiftToSecond

section Theorem3

variable {A B H₁ H₂ I : Type*}
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [SMul A H₁] [CStarModule A H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [SMul B H₂] [CStarModule B H₂] [CompleteSpace H₂]

private lemma isPosInvertible_liftAdjointableToSecond (ι : H₁ ≃ₗ[ℂ] H₂) (φ : A →⋆ₙₐ[ℂ] B)
    (θ : H₁ → H₁) (hθ_surj : Function.Surjective θ)
    (hθ_ip : ∀ x y : H₁, ⟪ι (θ x), ι (θ y)⟫_B = φ ⟪x, y⟫_A)
    {C : AdjointableEnd A H₁} (hC : IsPosInvertible C)
    (hθC : ∀ x : H₁, θ (C x) = C (θ x)) :
    IsPosInvertible
      (liftAdjointableToSecond ι φ θ hθ_surj hθ_ip C hθC
        fun x ↦ by simp only [hC.adjoint_apply, hθC]) := by
  let C_B := liftAdjointableToSecond ι φ θ hθ_surj hθ_ip C hθC
    fun x ↦ by simp only [hC.adjoint_apply, hθC]
  refine ⟨?_, ?_⟩
  · rw [AdjointableEnd.nonneg_iff_forall_inner_self_nonneg]
    intro w
    obtain ⟨x, hx⟩ := hθ_surj (ι.symm w)
    have hw : w = ι (θ x) := by rw [hx, ι.apply_symm_apply]
    rw [hw, liftAdjointableToSecond_apply, ι.symm_apply_apply, ← hθC x, hθ_ip x (C x)]
    have hnn : 0 ≤ ⟪x, C x⟫_A :=
      (AdjointableEnd.nonneg_iff_forall_inner_self_nonneg C).mp hC.nonneg x
    exact map_nonneg φ hnn
  · rw [AdjointableEnd.isUnit_iff_bijective]
    have hcomp : ⇑C_B = (ι : H₁ → H₂) ∘ (C : H₁ → H₁) ∘ (ι.symm : H₂ → H₁) := rfl
    rw [hcomp]
    exact ι.bijective.comp (hC.bijective.comp ι.symm.bijective)

/-- **Section 2, Theorem 3 (frame transfer, repaired)**: given a `*-homomorphism` `φ : A →⋆ₙₐ[ℂ] B`,
a surjective map `θ` satisfying `⟪ι (θ x), ι (θ y)⟫_B = φ ⟪x, y⟫_A` and commuting with `T i`,
`T i.adjoint`, `C`, `C'`, `K`, and `K.adjoint`, and nonzero transferred bounds `φ A_bd ≠ 0` and
`φ B_bd ≠ 0`, the lifted family `{T_B i}` is a `(C_B, C'_B)`-controlled `*-K_B`-operator frame
for `(H₂, B)` with bounds `φ A_bd` and `φ B_bd`. -/
theorem controlledStarKOperatorFrame_transfer
    (ι : H₁ ≃ₗ[ℂ] H₂) (φ : A →⋆ₙₐ[ℂ] B)
    (θ : H₁ → H₁) (hθ_surj : Function.Surjective θ)
    (hθ_ip : ∀ x y : H₁, ⟪ι (θ x), ι (θ y)⟫_B = φ ⟪x, y⟫_A)
    {C C' K : AdjointableEnd A H₁} {T : I → AdjointableEnd A H₁}
    {A_bd B_bd : A} (hT : IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd)
    (hφA : φ A_bd ≠ 0) (hφB : φ B_bd ≠ 0)
    (hθT : ∀ (i : I) (x : H₁), θ (T i x) = T i (θ x))
    (hθTadj : ∀ (i : I) (x : H₁), θ ((T i).adjoint x) = (T i).adjoint (θ x))
    (hθC : ∀ x : H₁, θ (C x) = C (θ x)) (hθC' : ∀ x : H₁, θ (C' x) = C' (θ x))
    (hθK : ∀ x : H₁, θ (K x) = K (θ x))
    (hθKadj : ∀ x : H₁, θ (K.adjoint x) = K.adjoint (θ x)) :
    let C_B := liftAdjointableToSecond ι φ θ hθ_surj hθ_ip C hθC
      fun x ↦ by simp only [hT.posInvertible_left.adjoint_apply, hθC]
    let C'_B := liftAdjointableToSecond ι φ θ hθ_surj hθ_ip C' hθC'
      fun x ↦ by simp only [hT.posInvertible_right.adjoint_apply, hθC']
    let K_B := liftAdjointableToSecond ι φ θ hθ_surj hθ_ip K hθK hθKadj
    let T_B : I → AdjointableEnd B H₂ :=
      fun i ↦ liftAdjointableToSecond ι φ θ hθ_surj hθ_ip (T i) (hθT i) (hθTadj i)
    IsControlledStarKOperatorFrameWith C_B C'_B K_B T_B (φ A_bd) (φ B_bd) := by
  intro C_B C'_B K_B T_B
  have hC_B := isPosInvertible_liftAdjointableToSecond ι φ θ hθ_surj hθ_ip
    hT.posInvertible_left hθC
  have hC'_B := isPosInvertible_liftAdjointableToSecond ι φ θ hθ_surj hθ_ip
    hT.posInvertible_right hθC'
  have hφ_cont : Continuous φ := map_continuous φ
  have hterm_B : ∀ (i : I) (x : H₁),
      ⟪T_B i (C_B (ι (θ x))), T_B i (C'_B (ι (θ x)))⟫_B = φ ⟪T i (C x), T i (C' x)⟫_A := by
    intro i x
    simp only [T_B, C_B, C'_B, liftAdjointableToSecond_apply, ι.symm_apply_apply]
    rw [← hθC x, ← hθC' x, ← hθT i (C x), ← hθT i (C' x), hθ_ip]
  have hsum_B : ∀ w : H₂, Summable fun i : I ↦ ⟪T_B i (C_B w), T_B i (C'_B w)⟫_B := by
    intro w
    obtain ⟨x, hx⟩ := hθ_surj (ι.symm w)
    have hw : w = ι (θ x) := by rw [hx, ι.apply_symm_apply]
    rw [hw]
    simp_rw [hterm_B]
    exact ((hT.summable x).hasSum.map φ hφ_cont).summable
  have htsum_B : ∀ x : H₁,
      ∑' i : I, ⟪T_B i (C_B (ι (θ x))), T_B i (C'_B (ι (θ x)))⟫_B =
        φ (∑' i : I, ⟪T i (C x), T i (C' x)⟫_A) := by
    intro x
    simp_rw [hterm_B]
    exact (((hT.summable x).hasSum.map φ hφ_cont).tsum_eq)
  refine ⟨⟨hC_B, hC'_B, hφB, hsum_B, fun w ↦ ?_⟩, hφA, fun w ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hθ_surj (ι.symm w)
    have hw : w = ι (θ x) := by rw [hx, ι.apply_symm_apply]
    rw [hw, htsum_B x, hθ_ip x x]
    have hle := OrderHomClass.mono φ (hT.upper_le x)
    simpa only [map_mul, map_star] using hle
  · obtain ⟨x, hx⟩ := hθ_surj (ι.symm w)
    have hw : w = ι (θ x) := by rw [hx, ι.apply_symm_apply]
    rw [hw, htsum_B x]
    have hK_rew : K_B.adjoint (ι (θ x)) = ι (θ (K.adjoint x)) := by
      simp only [K_B, liftAdjointableToSecond_adjoint_apply, ι.symm_apply_apply, hθKadj]
    rw [hK_rew, hθ_ip (K.adjoint x) (K.adjoint x)]
    have hle := OrderHomClass.mono φ (hT.lower_le x)
    simpa only [map_mul, map_star] using hle

/-- **Section 2, Theorem 3 (frame operator intertwiner, repaired)**: under the hypotheses of
`controlledStarKOperatorFrame_transfer` together with the commuting assumptions defining the
frame operators `S_A` and `S_B`, we have `⟪S_B (ι (θ x)), ι (θ y)⟫_B = φ ⟪S_A x, y⟫_A` for all
`x, y : H₁`. -/
theorem controlledFrameOp_transfer
    (ι : H₁ ≃ₗ[ℂ] H₂) (φ : A →⋆ₙₐ[ℂ] B)
    (θ : H₁ → H₁) (hθ_surj : Function.Surjective θ)
    (hθ_ip : ∀ x y : H₁, ⟪ι (θ x), ι (θ y)⟫_B = φ ⟪x, y⟫_A)
    {C C' K : AdjointableEnd A H₁} {T : I → AdjointableEnd A H₁}
    {A_bd B_bd : A} (hT : IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd)
    (hφA : φ A_bd ≠ 0) (hφB : φ B_bd ≠ 0)
    (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C')
    (hθT : ∀ (i : I) (x : H₁), θ (T i x) = T i (θ x))
    (hθTadj : ∀ (i : I) (x : H₁), θ ((T i).adjoint x) = (T i).adjoint (θ x))
    (hθC : ∀ x : H₁, θ (C x) = C (θ x)) (hθC' : ∀ x : H₁, θ (C' x) = C' (θ x))
    (hθK : ∀ x : H₁, θ (K x) = K (θ x))
    (hθKadj : ∀ x : H₁, θ (K.adjoint x) = K.adjoint (θ x)) :
    let C_B := liftAdjointableToSecond ι φ θ hθ_surj hθ_ip C hθC
      fun x ↦ by simp only [hT.posInvertible_left.adjoint_apply, hθC]
    let C'_B := liftAdjointableToSecond ι φ θ hθ_surj hθ_ip C' hθC'
      fun x ↦ by simp only [hT.posInvertible_right.adjoint_apply, hθC']
    let T_B : I → AdjointableEnd B H₂ :=
      fun i ↦ liftAdjointableToSecond ι φ θ hθ_surj hθ_ip (T i) (hθT i) (hθTadj i)
    let hT_fr : IsControlledStarKOperatorFrame C C' K T := ⟨A_bd, B_bd, hT⟩
    let hT_B_with := controlledStarKOperatorFrame_transfer ι φ θ hθ_surj hθ_ip hT hφA hφB
      hθT hθTadj hθC hθC' hθK hθKadj
    let hT_B_fr : IsControlledStarKOperatorFrame C_B C'_B
        (liftAdjointableToSecond ι φ θ hθ_surj hθ_ip K hθK hθKadj) T_B :=
      ⟨φ A_bd, φ B_bd, hT_B_with⟩
    let hCC'_B : C_B * C'_B = C'_B * C_B := by
      ext w
      simp only [AdjointableMap.mul_apply, C_B, C'_B, liftAdjointableToSecond_apply,
        ι.symm_apply_apply]
      rw [← AdjointableMap.mul_apply, hCC', AdjointableMap.mul_apply]
    let hcommT_B : ∀ i : I,
        C_B * ((T_B i).symm * T_B i) = ((T_B i).symm * T_B i) * C_B := fun i ↦ by
      ext w
      simp only [AdjointableMap.mul_apply, AdjointableMap.symm_apply, C_B, T_B,
        liftAdjointableToSecond_apply, liftAdjointableToSecond_adjoint_apply, ι.symm_apply_apply]
      exact congrArg ι (DFunLike.congr_fun (hcommT i) (ι.symm w))
    let hcommT'_B : ∀ i : I,
        C'_B * ((T_B i).symm * T_B i) = ((T_B i).symm * T_B i) * C'_B := fun i ↦ by
      ext w
      simp only [AdjointableMap.mul_apply, AdjointableMap.symm_apply, C'_B, T_B,
        liftAdjointableToSecond_apply, liftAdjointableToSecond_adjoint_apply, ι.symm_apply_apply]
      exact congrArg ι (DFunLike.congr_fun (hcommT' i) (ι.symm w))
    ∀ x y : H₁,
      ⟪controlledFrameOp C_B C'_B T_B hT_B_fr.toBessel hCC'_B hcommT_B hcommT'_B (ι (θ x)),
        ι (θ y)⟫_B =
      φ ⟪controlledFrameOp C C' T hT_fr.toBessel hCC' hcommT hcommT' x, y⟫_A := by
  intro C_B C'_B T_B hT_fr hT_B_with hT_B_fr hCC'_B hcommT_B hcommT'_B x y
  rw [inner_controlledFrameOp_eq_tsum C_B C'_B T_B hT_B_fr.toBessel hCC'_B hcommT_B hcommT'_B,
    inner_controlledFrameOp_eq_tsum C C' T hT_fr.toBessel hCC' hcommT hcommT' x y]
  have hterm : ∀ i : I,
      ⟪T_B i (C_B (ι (θ x))), T_B i (C'_B (ι (θ y)))⟫_B = φ ⟪T i (C x), T i (C' y)⟫_A := by
    intro i
    simp only [T_B, C_B, C'_B, liftAdjointableToSecond_apply, ι.symm_apply_apply]
    rw [← hθC x, ← hθC' y, ← hθT i (C x), ← hθT i (C' y), hθ_ip]
  simp_rw [hterm]
  let T_A := controlledAnalysisOp C C' T hT_fr.toBessel hCC' hcommT hcommT'
  have hsumA : Summable fun i : I ↦ ⟪T i (C x), T i (C' y)⟫_A := by
    have hcross := L2.summable_inner_cross (T_A x) (T_A y)
    have heq : (fun i : I ↦ ⟪T_A x i, T_A y i⟫_A) = fun i : I ↦ ⟪T i (C x), T i (C' y)⟫_A := by
      ext i
      simp only [T_A, controlledAnalysisOp_apply]
      exact (cfcSqrt_bessel_data C C' T hT_fr.toBessel.choose hT_fr.toBessel.choose_spec
        hCC' hcommT hcommT').1 i x y
    rwa [← heq]
  have hφ_cont : Continuous φ := map_continuous φ
  exact (hsumA.hasSum.map φ hφ_cont).tsum_eq

end Theorem3

end Papers.arxiv_2302_07847
