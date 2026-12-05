module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, "On commutators of
   idempotents", arXiv:2311.16724v1, https://arxiv.org/abs/2311.16724v1, DOI:
   https://doi.org/10.1080/03081087.2024.2368734. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16724.FunctionalCalculusCorollaries
public import Papers.arxiv_2311_16724.ShiftSpectrum

/-!
# Commutators of idempotents for scalar multiples of unilateral shifts

This module formalizes the complete classification of scalar multiples of the unilateral forward
and backward shifts on `ℓ^p(ℕ, ℂ)` and `C₀(ℕ, ℂ)` that arise as commutators of pairs of
idempotent operators, from Section 3 of Roman Drnovšek, *On commutators of idempotents*
(`arXiv:2311.16724`).

## Main declarations

* `Papers.arxiv_2311_16724.lp_smul_blockForwardShift_eq_commutator_iff` and
  `Papers.arxiv_2311_16724.c0_smul_blockForwardShift_eq_commutator_iff`: for `μ : ℂ`, the block
  operator `μ • S₀ = μ • offDiagOperator I S` on `ℓ^p × ℓ^p` (`1 ≤ p < ∞`) or `C₀ × C₀` is a
  commutator of `blockIdempotent` and some idempotent `Q` if and only if `‖μ‖ ≤ 1 / 2`.
* `Papers.arxiv_2311_16724.lp_smul_forwardShift_eq_commutator_iff` and
  `Papers.arxiv_2311_16724.c0_smul_forwardShift_eq_commutator_iff`: direct formulations for
  `μ • S` on `ℓ^p(ℕ, ℂ)` (`1 ≤ p < ∞`) and `C₀(ℕ, ℂ)` with respect to the even-coordinate
  idempotent projection induced by `lpParityEquiv` / `c0ParityEquiv`.
* `Papers.arxiv_2311_16724.lp_smul_blockBackwardShift_eq_commutator_iff` and
  `Papers.arxiv_2311_16724.c0_smul_blockBackwardShift_eq_commutator_iff`: for `μ : ℂ`, the
  block operator `μ • B₀ = μ • offDiagOperator B I` on `ℓ^p × ℓ^p` (`1 ≤ p ≤ ∞`) or `C₀ × C₀` is
  a commutator of `blockIdempotent` and some idempotent `Q` if and only if `‖μ‖ ≤ 1 / 2`.
* `Papers.arxiv_2311_16724.lp_smul_backwardShift_eq_commutator_iff` and
  `Papers.arxiv_2311_16724.c0_smul_backwardShift_eq_commutator_iff`: direct formulations for
  `μ • B` on `ℓ^p(ℕ, ℂ)` (`1 ≤ p ≤ ∞`) and `C₀(ℕ, ℂ)`.

## Source correspondence

* `main.tex`, Section 3, lines 232–275 (Theorems 3.2 and 3.3,
  including the full proof of the backward-shift case omitted in the text).
-/

public section

open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2311_16724

section ConjugationInvariance

private lemma isIdempotentElem_conj_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃L[ℂ] F) {Q : F →L[ℂ] F}
    (hQ : IsIdempotentElem Q) :
    IsIdempotentElem ((e.symm : F →L[ℂ] E).comp (Q.comp (e : E →L[ℂ] F))) := by
  rw [IsIdempotentElem]
  ext x
  have hQx : Q (Q (e x)) = Q (e x) := DFunLike.congr_fun hQ (e x)
  simp [ContinuousLinearMap.mul_def, hQx]

private lemma commutator_conj_equiv_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃L[ℂ] F)
    (P : F →L[ℂ] F) (T : E →L[ℂ] E) (T₀ : F →L[ℂ] F)
    (hT : ((e : E →L[ℂ] F).comp T).comp (e.symm : F →L[ℂ] E) = T₀) :
    (∃ Q : E →L[ℂ] E, IsIdempotentElem Q ∧
      T = ((e.symm : F →L[ℂ] E).comp (P.comp (e : E →L[ℂ] F))) * Q -
        Q * ((e.symm : F →L[ℂ] E).comp (P.comp (e : E →L[ℂ] F)))) ↔
    (∃ Q₀ : F →L[ℂ] F, IsIdempotentElem Q₀ ∧ T₀ = P * Q₀ - Q₀ * P) := by
  let P_E : E →L[ℂ] E := (e.symm : F →L[ℂ] E).comp (P.comp (e : E →L[ℂ] F))
  constructor
  · rintro ⟨Q, hQ, hTQ⟩
    refine ⟨((e : E →L[ℂ] F).comp Q).comp (e.symm : F →L[ℂ] E),
      ?_, ?_⟩
    · rw [IsIdempotentElem]
      ext y
      have hQy : Q (Q (e.symm y)) = Q (e.symm y) := DFunLike.congr_fun hQ (e.symm y)
      simp [ContinuousLinearMap.mul_def, hQy]
    · rw [← hT, hTQ]
      ext y
      simp [ContinuousLinearMap.mul_def]
  · rintro ⟨Q₀, hQ₀, hTQ₀⟩
    refine ⟨(e.symm : F →L[ℂ] E).comp (Q₀.comp (e : E →L[ℂ] F)),
      isIdempotentElem_conj_equiv e hQ₀, ?_⟩
    have hTeq : T = (e.symm : F →L[ℂ] E).comp (T₀.comp (e : E →L[ℂ] F)) := by
      rw [← hT]
      ext x
      simp
    rw [hTeq, hTQ₀]
    ext x
    simp [ContinuousLinearMap.mul_def]

private lemma commutator_blockIdempotent_iff_of_diag_conj
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (U₁ : X₁ ≃L[ℂ] X₁) (U₂ : X₂ ≃L[ℂ] X₂)
    (T₀ T₁ : (X₁ × X₂) →L[ℂ] (X₁ × X₂))
    (hconj :
      (diagOperator (U₁ : _ →L[ℂ] _) (U₂ : _ →L[ℂ] _)).comp
        (T₀.comp (diagOperator (U₁.symm : _ →L[ℂ] _) (U₂.symm : _ →L[ℂ] _))) = T₁) :
    (∃ Q : (X₁ × X₂) →L[ℂ] (X₁ × X₂), IsIdempotentElem Q ∧
      T₁ = blockIdempotent X₁ X₂ * Q - Q * blockIdempotent X₁ X₂) ↔
    (∃ Q : (X₁ × X₂) →L[ℂ] (X₁ × X₂), IsIdempotentElem Q ∧
      T₀ = blockIdempotent X₁ X₂ * Q - Q * blockIdempotent X₁ X₂) := by
  let W : (X₁ × X₂) ≃L[ℂ] (X₁ × X₂) := U₁.prodCongr U₂
  have hW_coe : (W : (X₁ × X₂) →L[ℂ] (X₁ × X₂)) =
      diagOperator (U₁ : _ →L[ℂ] _) (U₂ : _ →L[ℂ] _) := by
    ext x <;> simp [W]
  have hW_symm : (W.symm : (X₁ × X₂) →L[ℂ] (X₁ × X₂)) =
      diagOperator (U₁.symm : _ →L[ℂ] _) (U₂.symm : _ →L[ℂ] _) := by
    ext x <;> simp [W]
  have hP : (W.symm : (X₁ × X₂) →L[ℂ] (X₁ × X₂)).comp
      ((blockIdempotent X₁ X₂).comp (W : (X₁ × X₂) →L[ℂ] (X₁ × X₂))) =
      blockIdempotent X₁ X₂ := by
    ext x <;> simp [W]
  have hT : ((W : (X₁ × X₂) →L[ℂ] (X₁ × X₂)).comp T₀).comp
      (W.symm : (X₁ × X₂) →L[ℂ] (X₁ × X₂)) = T₁ := by
    rw [hW_coe, hW_symm, ContinuousLinearMap.comp_assoc, hconj]
  have hiff := commutator_conj_equiv_iff W (blockIdempotent X₁ X₂) T₀ T₁ hT
  rw [hP] at hiff
  exact hiff.symm

private lemma commutator_blockIdempotent_smul_iff_of_unimodular_diag_conj
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (U₁ : X₁ ≃L[ℂ] X₁) (U₂ : X₂ ≃L[ℂ] X₂)
    (T₀ : (X₁ × X₂) →L[ℂ] (X₁ × X₂)) {α μ : ℂ} (hμα : μ = α * (‖μ‖ : ℂ))
    (hconj :
      (diagOperator (U₁ : _ →L[ℂ] _) (U₂ : _ →L[ℂ] _)).comp
        (T₀.comp (diagOperator (U₁.symm : _ →L[ℂ] _) (U₂.symm : _ →L[ℂ] _))) =
      α • T₀) :
    (∃ Q : (X₁ × X₂) →L[ℂ] (X₁ × X₂), IsIdempotentElem Q ∧
      μ • T₀ = blockIdempotent X₁ X₂ * Q - Q * blockIdempotent X₁ X₂) ↔
    (∃ Q : (X₁ × X₂) →L[ℂ] (X₁ × X₂), IsIdempotentElem Q ∧
      (‖μ‖ : ℂ) • T₀ = blockIdempotent X₁ X₂ * Q - Q * blockIdempotent X₁ X₂) := by
  have hconj' :
      (diagOperator (U₁ : _ →L[ℂ] _) (U₂ : _ →L[ℂ] _)).comp
        (((‖μ‖ : ℂ) • T₀).comp
          (diagOperator (U₁.symm : _ →L[ℂ] _) (U₂.symm : _ →L[ℂ] _))) =
      μ • T₀ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hx := DFunLike.congr_fun hconj ((‖μ‖ : ℂ) • x)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul,
      smul_smul, mul_comm _ α, ← hμα] at hx ⊢
    exact hx
  exact commutator_blockIdempotent_iff_of_diag_conj U₁ U₂ ((‖μ‖ : ℂ) • T₀) (μ • T₀) hconj'

end ConjugationInvariance

section ContractionCases

private lemma coe_nnnorm_lt_quarter {E : Type*} [NormedAddCommGroup E] {x : E}
    (hx : ‖x‖ < (1 / 4 : ℝ)) : (‖x‖₊ : ℝ≥0∞) < 1 / 4 := by
  rw [← ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (by simp)]
  simpa [ENNReal.toReal_div] using hx

private lemma half_smul_one_mul_half_smul_add_quarter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : E →L[ℂ] E) :
    (((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ E).comp
        (((1 / 2 : ℝ) : ℂ) • S) + (1 / 4 : ℂ) • 1 =
      (1 / 4 : ℂ) • (1 + S) := by
  push_cast
  change ((1 / 2 : ℂ) • (1 : E →L[ℂ] E)) * ((1 / 2 : ℂ) • S) + (1 / 4 : ℂ) • 1 =
    (1 / 4 : ℂ) • (1 + S)
  rw [smul_mul_smul_comm, one_mul, smul_add]
  norm_num
  rw [add_comm]

private lemma half_smul_mul_half_smul_one_add_quarter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : E →L[ℂ] E) :
    (((1 / 2 : ℝ) : ℂ) • S).comp
        (((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ E) + (1 / 4 : ℂ) • 1 =
      (1 / 4 : ℂ) • (1 + S) := by
  push_cast
  change ((1 / 2 : ℂ) • S) * ((1 / 2 : ℂ) • (1 : E →L[ℂ] E)) + (1 / 4 : ℂ) • 1 =
    (1 / 4 : ℂ) • (1 + S)
  rw [smul_mul_smul_comm, mul_one, smul_add]
  norm_num
  rw [add_comm]

private lemma inv_sq_smul_sq_smul_add_quarter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : E →L[ℂ] E) {r : ℝ} (hr0 : (r : ℂ) ≠ 0) :
    ((r : ℂ) ^ 2)⁻¹ •
        (((r : ℂ) • S).comp ((r : ℂ) • ContinuousLinearMap.id ℂ E) + (1 / 4 : ℂ) • 1) =
      S - (-((1 / (4 * r ^ 2) : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ E := by
  change ((r : ℂ) ^ 2)⁻¹ • (((r : ℂ) • S) * ((r : ℂ) • (1 : E →L[ℂ] E)) + (1 / 4 : ℂ) • 1) =
    S - (-((1 / (4 * r ^ 2) : ℝ) : ℂ)) • 1
  rw [smul_mul_smul_comm, mul_one, ← sq, smul_add, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 hr0), one_smul, smul_smul, sub_eq_add_neg, neg_smul, neg_neg]
  congr 1
  congr 1
  push_cast
  field_simp

private lemma offDiagOperator_id_left_smul_commutator_of_norm_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (S : E →L[ℂ] E) (hS : ‖S‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ∃ Q : (E × E) →L[ℂ] (E × E), IsIdempotentElem Q ∧
      (r : ℂ) • offDiagOperator (ContinuousLinearMap.id ℂ E) S =
        blockIdempotent E E * Q - Q * blockIdempotent E E := by
  rw [smul_offDiagOperator]
  rcases lt_or_eq_of_le hr with hlt | rfl
  · refine offDiagOperator_eq_commutator_blockIdempotent_of_spectralRadius_lt _ _ ?_
    have hnorm : ‖((r : ℂ) • ContinuousLinearMap.id ℂ E).comp ((r : ℂ) • S)‖ ≤
        r ^ 2 * ‖S‖ := by
      calc ‖((r : ℂ) • ContinuousLinearMap.id ℂ E).comp ((r : ℂ) • S)‖
          ≤ ‖(r : ℂ) • ContinuousLinearMap.id ℂ E‖ * ‖(r : ℂ) • S‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖(r : ℂ)‖ * 1) * (‖(r : ℂ)‖ * ‖S‖) := by
            refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
            · exact (norm_smul_le _ _).trans
                (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _))
            · exact norm_smul_le _ _
        _ = r ^ 2 * ‖S‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hr0]
            ring
    have hr2 : r ^ 2 < 1 / 4 := by nlinarith
    have hlt_real :
        ‖((r : ℂ) • ContinuousLinearMap.id ℂ E).comp ((r : ℂ) • S)‖ < 1 / 4 :=
      hnorm.trans_lt ((mul_le_of_le_one_right (sq_nonneg r) hS).trans_lt hr2)
    exact (spectralRadius_le_nnNorm _).trans_lt (coe_nnnorm_lt_quarter hlt_real)
  · rw [offDiagOperator_eq_commutator_blockIdempotent_iff]
    let R : E →L[ℂ] E := (1 / 2 : ℂ) • binomialSqrt S
    have hR2 : R ^ 2 = (1 / 4 : ℂ) • (1 + S) := by
      dsimp only [R]
      rw [sq, smul_mul_smul_comm, ← sq (binomialSqrt S), binomialSqrt_sq hS]
      norm_num
    have hRS : R * S = S * R := by
      dsimp only [R]
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, (commute_binomialSqrt hS).eq]
    refine ⟨R, R, hR2.trans (half_smul_one_mul_half_smul_add_quarter S).symm,
      hR2.trans (half_smul_mul_half_smul_one_add_quarter S).symm, ?_, ?_⟩
    · ext x
      simp
    · ext x
      have hRSx : R (S x) = S (R x) := DFunLike.congr_fun hRS x
      simp [ContinuousLinearMap.comp_apply, hRSx]

private lemma offDiagOperator_id_right_smul_commutator_of_norm_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (B : E →L[ℂ] E) (hB : ‖B‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ∃ Q : (E × E) →L[ℂ] (E × E), IsIdempotentElem Q ∧
      (r : ℂ) • offDiagOperator B (ContinuousLinearMap.id ℂ E) =
        blockIdempotent E E * Q - Q * blockIdempotent E E := by
  rw [smul_offDiagOperator]
  rcases lt_or_eq_of_le hr with hlt | rfl
  · refine offDiagOperator_eq_commutator_blockIdempotent_of_spectralRadius_lt _ _ ?_
    have hnorm : ‖((r : ℂ) • B).comp ((r : ℂ) • ContinuousLinearMap.id ℂ E)‖ ≤
        ‖B‖ * r ^ 2 := by
      calc ‖((r : ℂ) • B).comp ((r : ℂ) • ContinuousLinearMap.id ℂ E)‖
          ≤ ‖(r : ℂ) • B‖ * ‖(r : ℂ) • ContinuousLinearMap.id ℂ E‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖(r : ℂ)‖ * ‖B‖) * (‖(r : ℂ)‖ * 1) := by
            refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
            · exact norm_smul_le _ _
            · exact (norm_smul_le _ _).trans
                (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _))
        _ = ‖B‖ * r ^ 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg hr0]
            ring
    have hr2 : r ^ 2 < 1 / 4 := by nlinarith
    have hlt_real :
        ‖((r : ℂ) • B).comp ((r : ℂ) • ContinuousLinearMap.id ℂ E)‖ < 1 / 4 :=
      hnorm.trans_lt ((mul_le_of_le_one_left (sq_nonneg r) hB).trans_lt hr2)
    exact (spectralRadius_le_nnNorm _).trans_lt (coe_nnnorm_lt_quarter hlt_real)
  · rw [offDiagOperator_eq_commutator_blockIdempotent_iff]
    let R : E →L[ℂ] E := (1 / 2 : ℂ) • binomialSqrt B
    have hR2 : R ^ 2 = (1 / 4 : ℂ) • (1 + B) := by
      dsimp only [R]
      rw [sq, smul_mul_smul_comm, ← sq (binomialSqrt B), binomialSqrt_sq hB]
      norm_num
    have hRB : R * B = B * R := by
      dsimp only [R]
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, (commute_binomialSqrt hB).eq]
    refine ⟨R, R, hR2.trans (half_smul_mul_half_smul_one_add_quarter B).symm,
      hR2.trans (half_smul_one_mul_half_smul_add_quarter B).symm, ?_, ?_⟩
    · ext x
      have hRBx : R (B x) = B (R x) := DFunLike.congr_fun hRB x
      simp [ContinuousLinearMap.comp_apply, hRBx]
    · ext x
      simp

private lemma not_offDiagOperator_id_left_smul_commutator_of_not_exists_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : E →L[ℂ] E) {r : ℝ} (hr : 1 / 2 < r)
    (hnsq : ¬ ∃ R : E →L[ℂ] E,
      R ^ 2 = S - (-((1 / (4 * r ^ 2) : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ E) :
    ¬ ∃ Q : (E × E) →L[ℂ] (E × E), IsIdempotentElem Q ∧
      (r : ℂ) • offDiagOperator (ContinuousLinearMap.id ℂ E) S =
        blockIdempotent E E * Q - Q * blockIdempotent E E := by
  rw [smul_offDiagOperator, offDiagOperator_eq_commutator_blockIdempotent_iff]
  rintro ⟨_, S₂, _, hS₂, _, _⟩
  apply hnsq
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  refine ⟨(r : ℂ)⁻¹ • S₂, ?_⟩
  have hsq : ((r : ℂ)⁻¹ • S₂) ^ 2 = ((r : ℂ) ^ 2)⁻¹ • (S₂ ^ 2) := by
    rw [sq, smul_mul_smul_comm, ← mul_inv, ← sq (r : ℂ), ← sq S₂]
  rw [hsq, hS₂]
  exact inv_sq_smul_sq_smul_add_quarter S hr0

private lemma not_offDiagOperator_id_right_smul_commutator_of_not_exists_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℂ] E) {r : ℝ} (hr : 1 / 2 < r)
    (hnsq : ¬ ∃ R : E →L[ℂ] E,
      R ^ 2 = B - (-((1 / (4 * r ^ 2) : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ E) :
    ¬ ∃ Q : (E × E) →L[ℂ] (E × E), IsIdempotentElem Q ∧
      (r : ℂ) • offDiagOperator B (ContinuousLinearMap.id ℂ E) =
        blockIdempotent E E * Q - Q * blockIdempotent E E := by
  rw [smul_offDiagOperator, offDiagOperator_eq_commutator_blockIdempotent_iff]
  rintro ⟨S₁, _, hS₁, _, _, _⟩
  apply hnsq
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  refine ⟨(r : ℂ)⁻¹ • S₁, ?_⟩
  have hsq : ((r : ℂ)⁻¹ • S₁) ^ 2 = ((r : ℂ) ^ 2)⁻¹ • (S₁ ^ 2) := by
    rw [sq, smul_mul_smul_comm, ← mul_inv, ← sq (r : ℂ), ← sq S₁]
  rw [hsq, hS₁]
  exact inv_sq_smul_sq_smul_add_quarter B hr0

private lemma norm_neg_inv_four_mul_sq_lt_one {r : ℝ} (hr : 1 / 2 < r) :
    ‖(-((1 / (4 * r ^ 2) : ℝ) : ℂ))‖ < 1 := by
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hr2 : 1 < 4 * r ^ 2 := by nlinarith
  exact (div_lt_one (by linarith)).2 hr2

private lemma unimodular_decomp {μ : ℂ} (hμ : μ ≠ 0) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ μ = α * (‖μ‖ : ℂ) := by
  refine ⟨μ / (‖μ‖ : ℂ), ?_, ?_⟩
  · have hpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  · have hne : (‖μ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hμ)
    rw [div_mul_cancel₀ _ hne]

end ContractionCases

section MainTheorems

/-- **Unilateral forward shift on `ℓ^p` (`1 ≤ p < ∞`)**: for `μ : ℂ`, the block shift
`μ • S₀ = μ • offDiagOperator I S` on `ℓ^p × ℓ^p` is a commutator of `blockIdempotent` and some
idempotent `Q` if and only if `‖μ‖ ≤ 1 / 2`. -/
theorem lp_smul_blockForwardShift_eq_commutator_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : ℂ) :
    (∃ Q, IsIdempotentElem Q ∧
      μ • offDiagOperator (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p))
          (lpForwardShift p) =
        blockIdempotent (lp (fun _ : ℕ ↦ ℂ) p) (lp (fun _ : ℕ ↦ ℂ) p) * Q -
          Q * blockIdempotent (lp (fun _ : ℕ ↦ ℂ) p) (lp (fun _ : ℕ ↦ ℂ) p)) ↔
      ‖μ‖ ≤ 1 / 2 := by
  let S₀ := offDiagOperator (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p))
    (lpForwardShift p)
  have hred :
      (∃ Q, IsIdempotentElem Q ∧ μ • S₀ = blockIdempotent _ _ * Q - Q * blockIdempotent _ _) ↔
      (∃ Q, IsIdempotentElem Q ∧
        (‖μ‖ : ℂ) • S₀ = blockIdempotent _ _ * Q - Q * blockIdempotent _ _) := by
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · obtain ⟨α, hα, hμα⟩ := unimodular_decomp hμ0
      exact commutator_blockIdempotent_smul_iff_of_unimodular_diag_conj
        (lpDiagMul p α hα 2 1) (lpDiagMul p α hα 2 0) S₀ hμα
        (lp_block_forwardShift_diag_conj p hα)
  rw [hred]
  constructor
  · intro hcomm
    by_contra hgt
    rw [not_le] at hgt
    exact not_offDiagOperator_id_left_smul_commutator_of_not_exists_sq (lpForwardShift p) hgt
      (not_exists_sq_eq_lpForwardShift_sub_smul p hp
        (norm_neg_inv_four_mul_sq_lt_one hgt)) hcomm
  · intro hle
    exact offDiagOperator_id_left_smul_commutator_of_norm_le_one (lpForwardShift p)
      (norm_lpForwardShift_le p) (norm_nonneg μ) hle

/-- **Unilateral forward shift on `C₀(ℕ, ℂ)`**: for `μ : ℂ`, the block shift
`μ • S₀ = μ • offDiagOperator I S` on `C₀ × C₀` is a commutator of `blockIdempotent` and some
idempotent `Q` if and only if `‖μ‖ ≤ 1 / 2`. -/
theorem c0_smul_blockForwardShift_eq_commutator_iff (μ : ℂ) :
    (∃ Q, IsIdempotentElem Q ∧
      μ • offDiagOperator (ContinuousLinearMap.id ℂ C₀(ℕ, ℂ)) c0ForwardShift =
        blockIdempotent C₀(ℕ, ℂ) C₀(ℕ, ℂ) * Q -
          Q * blockIdempotent C₀(ℕ, ℂ) C₀(ℕ, ℂ)) ↔
      ‖μ‖ ≤ 1 / 2 := by
  let S₀ := offDiagOperator (ContinuousLinearMap.id ℂ C₀(ℕ, ℂ)) c0ForwardShift
  have hred :
      (∃ Q, IsIdempotentElem Q ∧ μ • S₀ = blockIdempotent _ _ * Q - Q * blockIdempotent _ _) ↔
      (∃ Q, IsIdempotentElem Q ∧
        (‖μ‖ : ℂ) • S₀ = blockIdempotent _ _ * Q - Q * blockIdempotent _ _) := by
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · obtain ⟨α, hα, hμα⟩ := unimodular_decomp hμ0
      exact commutator_blockIdempotent_smul_iff_of_unimodular_diag_conj
        (c0DiagMul α hα 2 1) (c0DiagMul α hα 2 0) S₀ hμα
        (c0_block_forwardShift_diag_conj hα)
  rw [hred]
  constructor
  · intro hcomm
    by_contra hgt
    rw [not_le] at hgt
    exact not_offDiagOperator_id_left_smul_commutator_of_not_exists_sq c0ForwardShift hgt
      (not_exists_sq_eq_c0ForwardShift_sub_smul (norm_neg_inv_four_mul_sq_lt_one hgt)) hcomm
  · intro hle
    exact offDiagOperator_id_left_smul_commutator_of_norm_le_one c0ForwardShift
      norm_c0ForwardShift_le (norm_nonneg μ) hle

/-- **Unilateral backward shift on `ℓ^p` (`1 ≤ p ≤ ∞`)**: for `μ : ℂ`, the block shift
`μ • B₀ = μ • offDiagOperator B I` on `ℓ^p × ℓ^p` is a commutator of `blockIdempotent` and some
idempotent `Q` if and only if `‖μ‖ ≤ 1 / 2`. -/
theorem lp_smul_blockBackwardShift_eq_commutator_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : ℂ) :
    (∃ Q, IsIdempotentElem Q ∧
      μ • offDiagOperator (lpBackwardShift p)
          (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p)) =
        blockIdempotent (lp (fun _ : ℕ ↦ ℂ) p) (lp (fun _ : ℕ ↦ ℂ) p) * Q -
          Q * blockIdempotent (lp (fun _ : ℕ ↦ ℂ) p) (lp (fun _ : ℕ ↦ ℂ) p)) ↔
      ‖μ‖ ≤ 1 / 2 := by
  let B₀ := offDiagOperator (lpBackwardShift p)
    (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p))
  have hred :
      (∃ Q, IsIdempotentElem Q ∧ μ • B₀ = blockIdempotent _ _ * Q - Q * blockIdempotent _ _) ↔
      (∃ Q, IsIdempotentElem Q ∧
        (‖μ‖ : ℂ) • B₀ = blockIdempotent _ _ * Q - Q * blockIdempotent _ _) := by
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · obtain ⟨α, hα, hμα⟩ := unimodular_decomp hμ0
      exact commutator_blockIdempotent_smul_iff_of_unimodular_diag_conj
        (lpDiagMul p α⁻¹ (by rw [norm_inv, hα, inv_one]) 2 1)
        (lpDiagMul p α⁻¹ (by rw [norm_inv, hα, inv_one]) 2 0) B₀ hμα
        (lp_block_backwardShift_diag_conj p hα)
  rw [hred]
  constructor
  · intro hcomm
    by_contra hgt
    rw [not_le] at hgt
    have hnsq := not_exists_sq_eq_of_finrank_ker
      (finrank_ker_lpBackwardShift_sub_smul p (norm_neg_inv_four_mul_sq_lt_one hgt))
      (finrank_ker_lpBackwardShift_sub_smul_sq p (norm_neg_inv_four_mul_sq_lt_one hgt))
    exact not_offDiagOperator_id_right_smul_commutator_of_not_exists_sq (lpBackwardShift p) hgt
      hnsq hcomm
  · intro hle
    exact offDiagOperator_id_right_smul_commutator_of_norm_le_one (lpBackwardShift p)
      (norm_lpBackwardShift_le p) (norm_nonneg μ) hle

/-- **Unilateral backward shift on `C₀(ℕ, ℂ)`**: for `μ : ℂ`, the block shift
`μ • B₀ = μ • offDiagOperator B I` on `C₀ × C₀` is a commutator of `blockIdempotent` and some
idempotent `Q` if and only if `‖μ‖ ≤ 1 / 2`. -/
theorem c0_smul_blockBackwardShift_eq_commutator_iff (μ : ℂ) :
    (∃ Q, IsIdempotentElem Q ∧
      μ • offDiagOperator c0BackwardShift (ContinuousLinearMap.id ℂ C₀(ℕ, ℂ)) =
        blockIdempotent C₀(ℕ, ℂ) C₀(ℕ, ℂ) * Q -
          Q * blockIdempotent C₀(ℕ, ℂ) C₀(ℕ, ℂ)) ↔
      ‖μ‖ ≤ 1 / 2 := by
  let B₀ := offDiagOperator c0BackwardShift (ContinuousLinearMap.id ℂ C₀(ℕ, ℂ))
  have hred :
      (∃ Q, IsIdempotentElem Q ∧ μ • B₀ = blockIdempotent _ _ * Q - Q * blockIdempotent _ _) ↔
      (∃ Q, IsIdempotentElem Q ∧
        (‖μ‖ : ℂ) • B₀ = blockIdempotent _ _ * Q - Q * blockIdempotent _ _) := by
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · obtain ⟨α, hα, hμα⟩ := unimodular_decomp hμ0
      exact commutator_blockIdempotent_smul_iff_of_unimodular_diag_conj
        (c0DiagMul α⁻¹ (by rw [norm_inv, hα, inv_one]) 2 1)
        (c0DiagMul α⁻¹ (by rw [norm_inv, hα, inv_one]) 2 0) B₀ hμα
        (c0_block_backwardShift_diag_conj hα)
  rw [hred]
  constructor
  · intro hcomm
    by_contra hgt
    rw [not_le] at hgt
    have hnsq := not_exists_sq_eq_of_finrank_ker
      (finrank_ker_c0BackwardShift_sub_smul (norm_neg_inv_four_mul_sq_lt_one hgt))
      (finrank_ker_c0BackwardShift_sub_smul_sq (norm_neg_inv_four_mul_sq_lt_one hgt))
    exact not_offDiagOperator_id_right_smul_commutator_of_not_exists_sq c0BackwardShift hgt
      hnsq hcomm
  · intro hle
    exact offDiagOperator_id_right_smul_commutator_of_norm_le_one c0BackwardShift
      norm_c0BackwardShift_le (norm_nonneg μ) hle

/-- Conjugated formulation of the forward-shift theorem directly on `ℓ^p(ℕ, ℂ)` (`1 ≤ p < ∞`) with
respect to the parity idempotent projection
`P = (lpParityEquiv p)⁻¹ ∘ blockIdempotent ∘ lpParityEquiv p`. -/
theorem lp_smul_forwardShift_eq_commutator_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : ℂ) :
    let E := lp (fun _ : ℕ ↦ ℂ) p
    let P := ((lpParityEquiv p).symm : E × E →L[ℂ] E).comp
      ((blockIdempotent E E).comp (lpParityEquiv p : E →L[ℂ] E × E))
    (∃ Q : E →L[ℂ] E, IsIdempotentElem Q ∧ μ • lpForwardShift p = P * Q - Q * P) ↔
      ‖μ‖ ≤ 1 / 2 := by
  let E := lp (fun _ : ℕ ↦ ℂ) p
  have hconj :
      (((lpParityEquiv p : E →L[ℂ] E × E).comp (μ • lpForwardShift p)).comp
        ((lpParityEquiv p).symm : E × E →L[ℂ] E)) =
      μ • offDiagOperator (ContinuousLinearMap.id ℂ E) (lpForwardShift p) := by
    rw [← lpParityEquiv_conj_forwardShift p]
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  exact (commutator_conj_equiv_iff (lpParityEquiv p) (blockIdempotent E E)
    (μ • lpForwardShift p) _ hconj).trans (lp_smul_blockForwardShift_eq_commutator_iff p hp μ)

/-- Conjugated formulation of the forward-shift theorem directly on `C₀(ℕ, ℂ)` with respect to the
parity idempotent projection `P = c0ParityEquiv⁻¹ ∘ blockIdempotent ∘ c0ParityEquiv`. -/
theorem c0_smul_forwardShift_eq_commutator_iff (μ : ℂ) :
    let P := (c0ParityEquiv.symm : C₀(ℕ, ℂ) × C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)).comp
      ((blockIdempotent C₀(ℕ, ℂ) C₀(ℕ, ℂ)).comp
        (c0ParityEquiv : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) × C₀(ℕ, ℂ)))
    (∃ Q : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ),
      IsIdempotentElem Q ∧ μ • c0ForwardShift = P * Q - Q * P) ↔
      ‖μ‖ ≤ 1 / 2 := by
  have hconj :
      (((c0ParityEquiv : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) × C₀(ℕ, ℂ)).comp (μ • c0ForwardShift)).comp
        (c0ParityEquiv.symm : C₀(ℕ, ℂ) × C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ))) =
      μ • offDiagOperator (ContinuousLinearMap.id ℂ C₀(ℕ, ℂ)) c0ForwardShift := by
    rw [← c0ParityEquiv_conj_forwardShift]
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  exact (commutator_conj_equiv_iff c0ParityEquiv (blockIdempotent C₀(ℕ, ℂ) C₀(ℕ, ℂ))
    (μ • c0ForwardShift) _ hconj).trans (c0_smul_blockForwardShift_eq_commutator_iff μ)

/-- Conjugated formulation of the backward-shift theorem directly on `ℓ^p(ℕ, ℂ)` (`1 ≤ p ≤ ∞`)
with respect to the parity idempotent projection. -/
theorem lp_smul_backwardShift_eq_commutator_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : ℂ) :
    let E := lp (fun _ : ℕ ↦ ℂ) p
    let P := ((lpParityEquiv p).symm : E × E →L[ℂ] E).comp
      ((blockIdempotent E E).comp (lpParityEquiv p : E →L[ℂ] E × E))
    (∃ Q : E →L[ℂ] E, IsIdempotentElem Q ∧ μ • lpBackwardShift p = P * Q - Q * P) ↔
      ‖μ‖ ≤ 1 / 2 := by
  let E := lp (fun _ : ℕ ↦ ℂ) p
  have hconj :
      (((lpParityEquiv p : E →L[ℂ] E × E).comp (μ • lpBackwardShift p)).comp
        ((lpParityEquiv p).symm : E × E →L[ℂ] E)) =
      μ • offDiagOperator (lpBackwardShift p) (ContinuousLinearMap.id ℂ E) := by
    rw [← lpParityEquiv_conj_backwardShift p]
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  exact (commutator_conj_equiv_iff (lpParityEquiv p) (blockIdempotent E E)
    (μ • lpBackwardShift p) _ hconj).trans (lp_smul_blockBackwardShift_eq_commutator_iff p μ)

/-- Conjugated formulation of the backward-shift theorem directly on `C₀(ℕ, ℂ)` with respect to the
parity idempotent projection. -/
theorem c0_smul_backwardShift_eq_commutator_iff (μ : ℂ) :
    let P := (c0ParityEquiv.symm : C₀(ℕ, ℂ) × C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)).comp
      ((blockIdempotent C₀(ℕ, ℂ) C₀(ℕ, ℂ)).comp
        (c0ParityEquiv : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) × C₀(ℕ, ℂ)))
    (∃ Q : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ),
      IsIdempotentElem Q ∧ μ • c0BackwardShift = P * Q - Q * P) ↔
      ‖μ‖ ≤ 1 / 2 := by
  have hconj :
      (((c0ParityEquiv : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) × C₀(ℕ, ℂ)).comp (μ • c0BackwardShift)).comp
        (c0ParityEquiv.symm : C₀(ℕ, ℂ) × C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ))) =
      μ • offDiagOperator c0BackwardShift (ContinuousLinearMap.id ℂ C₀(ℕ, ℂ)) := by
    rw [← c0ParityEquiv_conj_backwardShift]
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  exact (commutator_conj_equiv_iff c0ParityEquiv (blockIdempotent C₀(ℕ, ℂ) C₀(ℕ, ℂ))
    (μ • c0BackwardShift) _ hconj).trans (c0_smul_blockBackwardShift_eq_commutator_iff μ)

end MainTheorems

end Papers.arxiv_2311_16724
