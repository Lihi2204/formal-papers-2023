module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimosthenis Drivaliaris, Nikos Yannakakis,
   "A geometric characterization of range-kernel complementarity", arXiv:2301.08471,
   https://arxiv.org/abs/2301.08471v2, DOI: https://doi.org/10.1016/j.laa.2023.03.014.. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2301_08471.AmplitudeCalculus

/-!
# Contraction and Primitive-Contraction Amplitude Bounds (`arXiv:2301.08471`, Section 3)

Operator angle, Krein amplitude, and generalized amplitude bounds for contractions, primitive
contractions (`Corollary `), and convex combinations of contraction products,
norm-one projections, and Hilbert-space orthogonal projections (Section 3, `Remark (a)--(b)`) for
`arXiv:2301.08471v2` (`main.tex`).
-/

public section

namespace Papers.arxiv_2301_08471

open Filter Metric Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace

section ContractionsAndPrimitive

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- For every contraction `T : X →L[ℂ] X` (`‖T‖ ≤ 1`) on a complex normed space `X` and every
compatible Lumer--Giles semi-inner product `s`, `operatorAngle (1 - T) s 1 ≤ π / 2`. -/
theorem operatorAngle_one_sub_one_le_pi_div_two_of_opNorm_le_one
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {T : X →L[ℂ] X} (hT : ‖T‖ ≤ 1) :
    operatorAngle (1 - T) s 1 ≤ Real.pi / 2 := by
  refine operatorAngle_le_pi_div_two_of_re_nonneg hs fun x _ _ ↦ ?_
  change 0 ≤ RCLike.re (s (x - T x) x)
  rw [hs.sub_left, map_sub, hs.re_apply_self, sub_nonneg]
  calc RCLike.re (s (T x) x) ≤ ‖T x‖ * ‖x‖ := hs.re_le_norm_mul_norm (T x) x
    _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
    _ ≤ (1 * ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT (norm_nonneg x)) (norm_nonneg x)
    _ = ‖x‖ ^ 2 := by ring

/-- For every contraction `T : X →L[ℂ] X` (`‖T‖ ≤ 1`) on a complex Banach space `X`,
`generalizedAmplitude (1 - T) s ≤ π / 2` for every compatible semi-inner product `s`. -/
theorem generalizedAmplitude_one_sub_le_pi_div_two_of_opNorm_le_one [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {T : X →L[ℂ] X} (hT : ‖T‖ ≤ 1) :
    generalizedAmplitude (1 - T) s ≤ Real.pi / 2 :=
  (generalizedAmplitude_le_operatorAngle s (one_mem_pencilClass (1 - T))).trans
    (operatorAngle_one_sub_one_le_pi_div_two_of_opNorm_le_one hs hT)

/-- For every contraction `T : X →L[ℂ] X` (`‖T‖ ≤ 1`) on a complex normed space `X`,
`kreinAmplitude (1 - T) s ≤ π / 2` for every compatible semi-inner product `s`. -/
theorem kreinAmplitude_one_sub_le_pi_div_two_of_opNorm_le_one
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {T : X →L[ℂ] X} (hT : ‖T‖ ≤ 1) :
    kreinAmplitude (1 - T) s ≤ Real.pi / 2 :=
  (kreinAmplitude_le_operatorAngle_one (1 - T) s).trans
    (operatorAngle_one_sub_one_le_pi_div_two_of_opNorm_le_one hs hT)

/-- **Generalized amplitude `< π` for primitive contractions** (`Corollary `):
for any primitive contraction `T : X →L[ℂ] X` on a complex Banach space `X` (without assuming
reflexivity or closed range `R(1 - T)`), `generalizedAmplitude (1 - T) s < π`. -/
theorem generalizedAmplitude_one_sub_lt_pi_of_isPrimitiveContraction [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {T : X →L[ℂ] X} (hT : IsPrimitiveContraction T) :
    generalizedAmplitude (1 - T) s < Real.pi :=
  (generalizedAmplitude_one_sub_le_pi_div_two_of_opNorm_le_one hs hT.norm_le_one).trans_lt
    (by linarith [Real.pi_pos])

/-- **Krein amplitude `< π` for primitive contractions** (Section 3, `Remark (a)`): for any
primitive contraction `T : X →L[ℂ] X` on a complex normed space `X` (without assuming reflexivity,
completeness, or closed range), `kreinAmplitude (1 - T) s < π`. -/
theorem kreinAmplitude_one_sub_lt_pi_of_isPrimitiveContraction
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {T : X →L[ℂ] X} (hT : IsPrimitiveContraction T) :
    kreinAmplitude (1 - T) s < Real.pi :=
  (kreinAmplitude_one_sub_le_pi_div_two_of_opNorm_le_one hs hT.norm_le_one).trans_lt
    (by linarith [Real.pi_pos])

/-- Every strict contraction (`‖T‖ < 1`) on a complex Banach space `X` is a primitive
contraction (`IsPrimitiveContraction T`). -/
theorem isPrimitiveContraction_of_opNorm_lt_one [CompleteSpace X]
    {T : X →L[ℂ] X} (hT : ‖T‖ < 1) : IsPrimitiveContraction T := by
  refine (isPrimitiveContraction_iff).mpr ⟨hT.le, fun z hz ↦ Set.mem_insert_of_mem _ ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖z‖ ≤ ‖T‖ * ‖(1 : X →L[ℂ] X)‖ := spectrum.norm_le_norm_mul_of_mem hz
    _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg T)
    _ = ‖T‖ := mul_one ‖T‖
    _ < 1 := hT

private lemma norm_list_prod_le_one :
    ∀ L : List (X →L[ℂ] X), (∀ P ∈ L, ‖P‖ ≤ 1) → ‖L.prod‖ ≤ 1
  | [], _ => by
      rw [List.prod_nil]
      exact opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | P :: Ps, hL => by
    rw [List.prod_cons]
    have hP : ‖P‖ ≤ 1 := hL P (by simp)
    have hPs : ‖Ps.prod‖ ≤ 1 := norm_list_prod_le_one Ps fun Q hQ ↦ hL Q (by simp [hQ])
    calc ‖P * Ps.prod‖ ≤ ‖P‖ * ‖Ps.prod‖ := opNorm_comp_le P Ps.prod
      _ ≤ 1 * 1 := mul_le_mul hP hPs (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma opNorm_convex_combo_prod_le_one {ι : Type*} (idx : Finset ι) (w : ι → ℝ)
    (hw_nonneg : ∀ i ∈ idx, 0 ≤ w i) (hw_sum : ∑ i ∈ idx, w i = 1)
    (factors : ι → List (X →L[ℂ] X)) (hP : ∀ i ∈ idx, ∀ P ∈ factors i, ‖P‖ ≤ 1) :
    ‖∑ i ∈ idx, (w i : ℂ) • (factors i).prod‖ ≤ 1 := by
  calc ‖∑ i ∈ idx, (w i : ℂ) • (factors i).prod‖
      ≤ ∑ i ∈ idx, ‖(w i : ℂ) • (factors i).prod‖ := norm_sum_le idx _
    _ ≤ ∑ i ∈ idx, w i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg i hi)]
        exact mul_le_of_le_one_right (hw_nonneg i hi) (norm_list_prod_le_one _ (hP i hi))
    _ = 1 := hw_sum

/-- **Amplitude upper bound `≤ π / 2` for convex combinations of contraction products**: if `T` is
any convex combination of products of contractions (in particular norm-one projections) on a complex
Banach space `X` (without assuming uniform convexity, uniform smoothness, reflexivity, or closed
range), then `generalizedAmplitude (1 - T) s ≤ π / 2`. -/
theorem generalizedAmplitude_one_sub_le_pi_div_two_of_convex_prod
    [CompleteSpace X] {ι : Type*} (idx : Finset ι) (w : ι → ℝ)
    (hw_nonneg : ∀ i ∈ idx, 0 ≤ w i) (hw_sum : ∑ i ∈ idx, w i = 1)
    (factors : ι → List (X →L[ℂ] X)) (hP : ∀ i ∈ idx, ∀ P ∈ factors i, ‖P‖ ≤ 1)
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s) :
    generalizedAmplitude (1 - ∑ i ∈ idx, (w i : ℂ) • (factors i).prod) s ≤ Real.pi / 2 :=
  generalizedAmplitude_one_sub_le_pi_div_two_of_opNorm_le_one hs
    (opNorm_convex_combo_prod_le_one idx w hw_nonneg hw_sum factors hP)

/-- **Strict amplitude bound `< π` for convex combinations of contraction products** (Section 3,
`Remark (b)`): any convex combination of products of contractions on a complex Banach space `X`
satisfies `generalizedAmplitude (1 - T) s < π`. -/
theorem generalizedAmplitude_one_sub_lt_pi_of_convex_prod
    [CompleteSpace X] {ι : Type*} (idx : Finset ι) (w : ι → ℝ)
    (hw_nonneg : ∀ i ∈ idx, 0 ≤ w i) (hw_sum : ∑ i ∈ idx, w i = 1)
    (factors : ι → List (X →L[ℂ] X)) (hP : ∀ i ∈ idx, ∀ P ∈ factors i, ‖P‖ ≤ 1)
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s) :
    generalizedAmplitude (1 - ∑ i ∈ idx, (w i : ℂ) • (factors i).prod) s < Real.pi :=
  (generalizedAmplitude_one_sub_le_pi_div_two_of_convex_prod idx w hw_nonneg
    hw_sum factors hP hs).trans_lt (by linarith [Real.pi_pos])

/-- **Strict amplitude bound `< π` for convex combinations of products of norm-one projections**:
specialization of `generalizedAmplitude_one_sub_lt_pi_of_convex_prod` where every factor `P` is a
norm-one idempotent (`IsIdempotentElem P ∧ ‖P‖ ≤ 1`). -/
theorem generalizedAmplitude_one_sub_lt_pi_of_convex_prod_normOneProj
    [CompleteSpace X] {ι : Type*} (idx : Finset ι) (w : ι → ℝ)
    (hw_nonneg : ∀ i ∈ idx, 0 ≤ w i) (hw_sum : ∑ i ∈ idx, w i = 1)
    (factors : ι → List (X →L[ℂ] X))
    (hP : ∀ i ∈ idx, ∀ P ∈ factors i, IsIdempotentElem P ∧ ‖P‖ ≤ 1)
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s) :
    generalizedAmplitude (1 - ∑ i ∈ idx, (w i : ℂ) • (factors i).prod) s < Real.pi :=
  generalizedAmplitude_one_sub_lt_pi_of_convex_prod idx w hw_nonneg hw_sum factors
    (fun i hi P hPi ↦ (hP i hi P hPi).2) hs

end ContractionsAndPrimitive

section OrthogonalProjections

private lemma opNorm_le_one_of_isIdempotentElem_isSelfAdjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : H →L[ℂ] H} (hIdem : IsIdempotentElem P) (hSA : IsSelfAdjoint P) : ‖P‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hPP : P (P x) = P x := DFunLike.congr_fun hIdem.eq x
  have hadj : ContinuousLinearMap.adjoint P = P := ContinuousLinearMap.isSelfAdjoint_iff'.mp hSA
  have hinner : ⟪P x, P x⟫_ℂ = ⟪P x, x⟫_ℂ := by
    calc ⟪P x, P x⟫_ℂ = ⟪P x, ContinuousLinearMap.adjoint P x⟫_ℂ := by nth_rw 2 [← hadj]
      _ = ⟪P (P x), x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right P (P x) x
      _ = ⟪P x, x⟫_ℂ := by rw [hPP]
  have hsq : ‖P x‖ ^ 2 ≤ ‖P x‖ * ‖x‖ := by
    calc ‖P x‖ ^ 2 = RCLike.re ⟪P x, P x⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) (P x)).symm
      _ = RCLike.re ⟪P x, x⟫_ℂ := by rw [hinner]
      _ ≤ ‖⟪P x, x⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖P x‖ * ‖x‖ := norm_inner_le_norm (P x) x
  rcases eq_or_lt_of_le (norm_nonneg (P x)) with h0 | hpos
  · exact h0 ▸ norm_nonneg x
  · rw [sq] at hsq
    exact le_of_mul_le_mul_left hsq hpos

/-- **Strict amplitude bound `< π` for convex combinations of products of orthogonal projections**:
specialization on a complex Hilbert space `[InnerProductSpace ℂ X] [CompleteSpace X]` where every
factor `P` is an orthogonal projection (`IsIdempotentElem P ∧ IsSelfAdjoint P`). -/
theorem generalizedAmplitude_one_sub_lt_pi_of_convex_prod_orthoProj
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {ι : Type*} (idx : Finset ι) (w : ι → ℝ)
    (hw_nonneg : ∀ i ∈ idx, 0 ≤ w i) (hw_sum : ∑ i ∈ idx, w i = 1)
    (factors : ι → List (X →L[ℂ] X))
    (hP : ∀ i ∈ idx, ∀ P ∈ factors i, IsIdempotentElem P ∧ IsSelfAdjoint P)
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s) :
    generalizedAmplitude (1 - ∑ i ∈ idx, (w i : ℂ) • (factors i).prod) s < Real.pi :=
  generalizedAmplitude_one_sub_lt_pi_of_convex_prod_normOneProj idx w hw_nonneg hw_sum factors
    (fun i hi P hPi ↦ ⟨(hP i hi P hPi).1,
      opNorm_le_one_of_isIdempotentElem_isSelfAdjoint (hP i hi P hPi).1 (hP i hi P hPi).2⟩) hs

end OrthogonalProjections

end Papers.arxiv_2301_08471
