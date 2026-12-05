module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Carsten W. Scherer, Hannah
   Häring, Christian Ebenbauer, "Synthesis of constrained robust feedback policies and model
   predictive control", arXiv:2310.11404, https://arxiv.org/abs/2310.11404. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11404.InfiniteHorizonAndMPC

/-!
# Concrete Counterexamples for Compiled Source Discrepancies (`arXiv:2310.11404`)

This module formalizes compiling counterexamples on genuine `UncertainStepData` instances
satisfying all standing hypotheses of `arXiv:2310.11404` for the three compiled-TeX discrepancies
documented in `README.md#formalization-notes`:

1. **`\eqref{eq:robustCostInequality}` (`main.tex:536-556`)**: in the right outer factor
   (`main.tex:547-555`), the closed-loop transition rows `(f_k^K, A_k^K, B_k^2; g_k^{1K}, C_k^{1K},
   D_k^{12}; g_k^{3K}, C_k^{3K}, D_k^{32})` are placed in block rows 2–4 and `(1, 0, 0; 0, I, 0;
   0, 0, I)` in block rows 5–7 instead of placing `(1, 0, 0; 0, I, 0; 0, 0, I)` in block rows 2–4,
   breaking equivalence with `\eqref{eq:relaxedRobustCostBound}`.
2. **Theorem 4 `\widetilde{Q}_k` (`main.tex:611-626`)**: printing `+B_k^2, +D_k^{12}, +D_k^{32}`
   instead of `-B_k^2, -D_k^{12}, -D_k^{32}` in the left outer factor breaks the equivalence
   between `\eqref{eq:robustCostInequality}` and `\eqref{eq:robustLinearCostInequality}`.
3. **Theorem 6 `(4,4)` block (`main.tex:790`)**: printing `\tilde{\nu} I` instead of `I` in the
   inner matrix of `\widetilde{Q}_N` breaks the equivalence between
   `\eqref{eq:infiniteCostInequality}` and `\eqref{eq:infiniteRobustLinearCostInequality}` whenever
   `\tilde{\nu} ≠ 1`.
-/

@[expose] public section

namespace Papers.arxiv_2310_11404

open Matrix
open scoped MatrixOrder

section Erratum1Witness

/-- Misprinted `\eqref{eq:robustCostInequality}` matrix from `main.tex:538-555`, pairing
`robustCostMiddleMat` with the printed right outer factor whose block rows 2–4 contain
`(f_k^K, A_k^K, B_k^2; g_k^{1K}, C_k^{1K}, D_k^{12}; g_k^{3K}, C_k^{3K}, D_k^{32})` and whose block
rows 5–7 contain `(1, 0, 0; 0, I, 0; 0, 0, I)`. -/
noncomputable def misprintedRobustCostMatrix {m r s : ℕ}
    (step : UncertainStepData 1 m 1 1 r s 1)
    (P_k P_next : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ)
    (K : Matrix (Fin m) (Unit ⊕ Fin 1) ℝ)
    (M_k : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    Matrix ((Unit ⊕ Fin 1) ⊕ Fin 1) ((Unit ⊕ Fin 1) ⊕ Fin 1) ℝ :=
  let E_printed : Matrix (((Unit ⊕ Fin 1) ⊕ Fin 1) ⊕ ((Unit ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)))
      ((Unit ⊕ Fin 1) ⊕ Fin 1) ℝ :=
    fromRows
      (fromRows
        (fromRows (fromCols (fromCols 1 0) 0) (robustClStateVec step K))
        (robustClPerfMat step K))
      (fromRows
        (fromRows ((robustClChannelMat step K).submatrix (fun _ : Unit ↦ 0) id)
          (fromCols (fromCols 0 1) 0))
        (fromRows (fromCols (fromCols 0 1) 0) (fromCols 0 1)))
  E_printedᵀ * robustCostMiddleMat P_k P_next M_k * E_printed

/-- Genuine 1-state, 1-input, 1-disturbance, 1-performance-output zero system used to witness
the `\eqref{eq:robustCostInequality}` outer-factor permutation (`main.tex:536-556`). -/
noncomputable def erratum1Step : UncertainStepData 1 1 1 1 1 1 1 where
  f := 0
  A := 0
  B1 := 0
  B2 := 0
  g1 := 0
  C1 := 0
  D11 := 0
  D12 := 0
  g2 := fun _ ↦ 0
  C2 := fun _ ↦ 0
  D21 := fun _ ↦ 0
  g3 := 0
  C3 := 0
  D31 := 0
  D32 := 0

/-- Multiplier `M_k = diag(1, -1)` satisfying `IsMultiplierBlock`. -/
noncomputable def erratum1Multiplier : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks 1 0 0 (-1)

theorem erratum1Multiplier_isMultiplierBlock : IsMultiplierBlock erratum1Multiplier := by
  refine ⟨?_, ?_, ?_⟩
  · ext (i | i) (j | j) <;> simp [erratum1Multiplier, Matrix.one_apply, eq_comm]
  · have h11 : erratum1Multiplier.toBlocks₁₁ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; simp [erratum1Multiplier, Matrix.toBlocks₁₁]
    rw [h11]
    exact Matrix.PosDef.one
  · have h22 : -erratum1Multiplier.toBlocks₂₂ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; simp [erratum1Multiplier, Matrix.toBlocks₂₂]
    rw [h22]
    exact Matrix.PosDef.one

/-- At `P_k = diag(2, 1)`, `P_next = I_2`, `K = 0`, `M_k = diag(1, -1)` on `erratum1Step`:
- the true LMI `robustCostLMI` (`\eqref{eq:robustCostInequality}`) HOLDS (`-1 - x^2 - w^2 ≤ 0`);
- the printed matrix inequality `misprintedRobustCostMatrix ≤ 0` (`main.tex:538-555`) FAILS,
  since its quadratic form evaluates to `2 > 0` at `x = 0, w = ![2]`. -/
theorem erratum1_counterexample :
    let P_k : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := fromBlocks ((2 : ℝ) • 1) 0 0 1
    let P_next : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := 1
    let K : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ := 0
    robustCostLMI erratum1Step P_k P_next K erratum1Multiplier ∧
      ¬ (misprintedRobustCostMatrix erratum1Step P_k P_next K erratum1Multiplier ≤ 0) := by
  dsimp only
  set P_k : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := fromBlocks ((2 : ℝ) • 1) 0 0 1
  set P_next : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := 1
  set K : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ := 0
  have htrue : robustCostLMI erratum1Step P_k P_next K erratum1Multiplier := by
    rw [robustCostLMI_def, Matrix.le_iff, zero_sub,
      posSemidef_iff_forall_quadForm_augVec_sum_nonneg]
    · intro x w
      have hq := quadForm_robustCostInequalityMatrix erratum1Step
        P_k P_next K erratum1Multiplier x w
      have hneg : quadForm (-robustCostInequalityMatrix erratum1Step
          P_k P_next K erratum1Multiplier) (Sum.elim (augVec x) w) =
          -quadForm (robustCostInequalityMatrix erratum1Step
            P_k P_next K erratum1Multiplier) (Sum.elim (augVec x) w) := by
        simp [quadForm_def, Matrix.neg_mulVec, dotProduct_neg]
      rw [hneg, hq]
      have hexp :
          -lyapEval P_k x +
            lyapEval P_next (robustClStateVec erratum1Step K *ᵥ Sum.elim (augVec x) w) +
            (robustClPerfMat erratum1Step K *ᵥ Sum.elim (augVec x) w ⬝ᵥ
              robustClPerfMat erratum1Step K *ᵥ Sum.elim (augVec x) w) +
            quadForm erratum1Multiplier
              (Sum.elim (robustClChannelMat erratum1Step K *ᵥ Sum.elim (augVec x) w) w) =
          -1 - (x 0) ^ 2 - (w 0) ^ 2 := by
        simp [lyapEval_def, quadForm_def, P_k, P_next, K, erratum1Step, erratum1Multiplier,
          robustClStateVec_def, robustClPerfMat_def, robustClChannelMat_def,
          clStateMat_def, clPerfMat_def, clChannelMat_def, augPolicyMat_def, augVec_def,
          UncertainStepData.toNominal_def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
        ring
      rw [hexp]
      have hs1 : 0 ≤ (x 0) ^ 2 := by positivity
      have hs2 : 0 ≤ (w 0) ^ 2 := by positivity
      linarith
    · rw [IsSymm, Matrix.transpose_neg]
      congr 1
      refine (robustCostInequalityMatrix_isSymm erratum1Step ?_ ?_ K ?_).eq
      · ext (u | i) (v | j) <;> simp [P_k, Matrix.one_apply, eq_comm]
      · ext (u | i) (v | j) <;> simp [P_next, Matrix.one_apply, eq_comm]
      · exact erratum1Multiplier_isMultiplierBlock.1
  refine ⟨htrue, fun hmis ↦ ?_⟩
  rw [Matrix.le_iff, zero_sub, Matrix.posSemidef_iff_dotProduct_mulVec] at hmis
  let v : (Unit ⊕ Fin 1) ⊕ Fin 1 → ℝ := Sum.elim (augVec (0 : Fin 1 → ℝ)) (![2] : Fin 1 → ℝ)
  have hv := hmis.2 v
  have hval :
      star v ⬝ᵥ ((-misprintedRobustCostMatrix erratum1Step P_k P_next K erratum1Multiplier) *ᵥ v) =
        -2 := by
    let E_printed : Matrix (((Unit ⊕ Fin 1) ⊕ Fin 1) ⊕ ((Unit ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)))
        ((Unit ⊕ Fin 1) ⊕ Fin 1) ℝ :=
      fromRows
        (fromRows
          (fromRows (fromCols (fromCols 1 0) 0) (robustClStateVec erratum1Step K))
          (robustClPerfMat erratum1Step K))
        (fromRows
          (fromRows ((robustClChannelMat erratum1Step K).submatrix (fun _ : Unit ↦ 0) id)
            (fromCols (fromCols 0 1) 0))
          (fromRows (fromCols (fromCols 0 1) 0) (fromCols 0 1)))
    have hq_eq :
        star v ⬝ᵥ
            ((-misprintedRobustCostMatrix erratum1Step P_k P_next K erratum1Multiplier) *ᵥ v) =
          -quadForm (robustCostMiddleMat P_k P_next erratum1Multiplier) (E_printed *ᵥ v) := by
      have hmul := quadForm_conjTranspose_mul_mul
        (robustCostMiddleMat P_k P_next erratum1Multiplier) E_printed v
      simp only [quadForm_def, misprintedRobustCostMatrix, E_printed, star_trivial,
        Matrix.neg_mulVec, dotProduct_neg] at hmul ⊢
      rw [hmul]
    rw [hq_eq]
    simp [quadForm_def, robustCostMiddleMat_def, E_printed, v, P_k, P_next, K,
      erratum1Step, erratum1Multiplier, robustClStateVec_def, robustClPerfMat_def,
      robustClChannelMat_def, clStateMat_def, clPerfMat_def, clChannelMat_def,
      augPolicyMat_def, augVec_def, UncertainStepData.toNominal_def, dotProduct, Matrix.mulVec,
      Matrix.one_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₁,
      Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    norm_num
  have hv' :
      (0 : ℝ) ≤
        star v ⬝ᵥ
          ((-misprintedRobustCostMatrix erratum1Step P_k P_next K erratum1Multiplier) *ᵥ
            v) :=
    hv
  linarith [hv', hval]

end Erratum1Witness

section Erratum2Witness

/-- Misprinted `\widetilde{Q}_k` from `main.tex:613` with `+B²`, `+D¹²`, `+D³²` instead of `-`. -/
noncomputable def misprintedTildeQ {n m l p r s q : ℕ} (step : UncertainStepData n m l p r s q)
    (P_tilde_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (M_tilde : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ) :
    Matrix ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ℝ :=
  let U_Q : Matrix ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))
      (Fin l ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))) ℝ :=
    fromCols (fromRows (fromRows 0 step.B2) (fromRows step.D12 step.D32)) 1
  let Ψ_Q : Matrix (Fin l ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)))
      (Fin l ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))) ℝ :=
    fromBlocks
      M_tilde.toBlocks₂₂
      (fromCols (0 : Matrix (Fin l) (Unit ⊕ Fin n) ℝ)
        (fromCols (0 : Matrix (Fin l) (Fin p) ℝ) M_tilde.toBlocks₂₁))
      (fromRows (0 : Matrix (Unit ⊕ Fin n) (Fin l) ℝ)
        (fromRows (0 : Matrix (Fin p) (Fin l) ℝ) M_tilde.toBlocks₁₂))
      (fromBlocks P_tilde_next 0 0 (fromBlocks 1 0 0 M_tilde.toBlocks₁₁))
  U_Q * Ψ_Q * U_Qᵀ

/-- Misprinted `\eqref{eq:robustLinearCostInequality}` matrix using `misprintedTildeQ`. -/
noncomputable def misprintedRobustLinearCostMatrix {n m l p r s q : ℕ}
    (step : UncertainStepData n m l p r s q)
    (P_tilde P_tilde_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (M_tilde : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ) :
    Matrix (((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ⊕ (Unit ⊕ Fin n))
      (((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ⊕ (Unit ⊕ Fin n)) ℝ :=
  fromBlocks
    (misprintedTildeQ step P_tilde_next M_tilde)
    (robustLinearCostOffDiag step P_tilde K_tilde)
    (robustLinearCostOffDiag step P_tilde K_tilde)ᵀ
    P_tilde

/-- Genuine 1-state uncertain system with `A = !![-1/2]`, `B² = !![1]`, `C³ = !![1]`, and all
other matrices zero, witnessing the `+B²` vs `-B²` sign discrepancy in Theorem 4's `\widetilde{Q}_k`
(`main.tex:611-626`). -/
noncomputable def erratum2StepCross : UncertainStepData 1 1 1 1 1 1 1 where
  f := 0
  A := !![-1 / 2]
  B1 := 0
  B2 := !![1]
  g1 := 0
  C1 := 0
  D11 := 0
  D12 := 0
  g2 := fun _ ↦ 0
  C2 := fun _ ↦ 0
  D21 := fun _ ↦ 0
  g3 := 0
  C3 := !![1]
  D31 := 0
  D32 := 0

/-- Non-diagonal multiplier `M_k = fromBlocks (1/4) 1 1 (-4)` satisfying `IsMultiplierBlock`. -/
noncomputable def erratum2Multiplier : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks ((1 / 4 : ℝ) • 1) 1 1 ((-4 : ℝ) • 1)

theorem erratum2Multiplier_isMultiplierBlock : IsMultiplierBlock erratum2Multiplier := by
  refine ⟨?_, ?_, ?_⟩
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [erratum2Multiplier]
  · have h11 : erratum2Multiplier.toBlocks₁₁ = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; simp [erratum2Multiplier, Matrix.toBlocks₁₁]
    rw [h11]
    exact Matrix.PosDef.one.smul (by norm_num)
  · have h22 : -erratum2Multiplier.toBlocks₂₂ = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; simp [erratum2Multiplier, Matrix.toBlocks₂₂]
    rw [h22]
    exact Matrix.PosDef.one.smul (by norm_num)

/-- At `P_tilde = 1`, `K_tilde = 0`, `M_k = fromBlocks (1/4) 1 1 (-4)` on `erratum2StepCross`:
- `robustCostLMI` (`\eqref{eq:robustCostInequality}`) is TRUE
  (`-3 (w - x/6)^2 - (5/12) x^2 ≤ 0`);
- the printed Theorem 4 LMI `0 ≤ misprintedRobustLinearCostMatrix` (`main.tex:611-626`) is FALSE,
  since its quadratic form evaluates to `-1/8 < 0` at `(((0, 1), (0, -1)), (0, 2))`. -/
theorem erratum2_counterexample :
    let P_tilde : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := 1
    let K_tilde : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ := 0
    let M_k : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := erratum2Multiplier
    robustCostLMI erratum2StepCross P_tilde⁻¹ P_tilde⁻¹ (K_tilde * P_tilde⁻¹) M_k ∧
      ¬ (0 ≤ misprintedRobustLinearCostMatrix erratum2StepCross P_tilde P_tilde K_tilde M_k⁻¹) := by
  dsimp only
  set P_tilde : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := 1
  set K_tilde : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ := 0
  set M_k : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := erratum2Multiplier
  have hM_inv : M_k⁻¹ =
      fromBlocks ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((1 / 2 : ℝ) • 1)
        ((1 / 2 : ℝ) • 1) ((-1 / 8 : ℝ) • 1) := by
    apply Matrix.inv_eq_right_inv
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [M_k, erratum2Multiplier, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;>
      norm_num
  have hPinv : P_tilde⁻¹ = (1 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ) := by
    simp [P_tilde]
  have hcost_true :
      robustCostLMI erratum2StepCross P_tilde⁻¹ P_tilde⁻¹ (K_tilde * P_tilde⁻¹) M_k := by
    rw [robustCostLMI_def, Matrix.le_iff, zero_sub,
      posSemidef_iff_forall_quadForm_augVec_sum_nonneg]
    · intro x w
      have hq := quadForm_robustCostInequalityMatrix erratum2StepCross
        P_tilde⁻¹ P_tilde⁻¹ (K_tilde * P_tilde⁻¹) M_k x w
      have hneg : quadForm (-robustCostInequalityMatrix erratum2StepCross
          P_tilde⁻¹ P_tilde⁻¹ (K_tilde * P_tilde⁻¹) M_k) (Sum.elim (augVec x) w) =
          -quadForm (robustCostInequalityMatrix erratum2StepCross
            P_tilde⁻¹ P_tilde⁻¹ (K_tilde * P_tilde⁻¹) M_k) (Sum.elim (augVec x) w) := by
        simp [quadForm_def, Matrix.neg_mulVec, dotProduct_neg]
      rw [hneg, hq]
      have hexp :
          -lyapEval P_tilde⁻¹ x +
            lyapEval P_tilde⁻¹ (robustClStateVec erratum2StepCross (K_tilde * P_tilde⁻¹) *ᵥ
              Sum.elim (augVec x) w) +
            (robustClPerfMat erratum2StepCross (K_tilde * P_tilde⁻¹) *ᵥ Sum.elim (augVec x) w ⬝ᵥ
              robustClPerfMat erratum2StepCross (K_tilde * P_tilde⁻¹) *ᵥ Sum.elim (augVec x) w) +
            quadForm M_k (Sum.elim (robustClChannelMat erratum2StepCross (K_tilde * P_tilde⁻¹) *ᵥ
              Sum.elim (augVec x) w) w) =
          -(3 : ℝ) * (w 0 - (1 / 6 : ℝ) * x 0) ^ 2 - (5 / 12 : ℝ) * (x 0) ^ 2 := by
        simp [lyapEval_def, quadForm_def, hPinv, K_tilde, M_k, erratum2Multiplier,
          erratum2StepCross, robustClStateVec_def, robustClPerfMat_def, robustClChannelMat_def,
          clStateMat_def, clPerfMat_def, clChannelMat_def, augPolicyMat_def, augVec_def,
          UncertainStepData.toNominal_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
          Matrix.vecHead, Fintype.sum_sum_type]
        ring
      rw [hexp]
      have hs1 : 0 ≤ (3 : ℝ) * (w 0 - (1 / 6 : ℝ) * x 0) ^ 2 := by positivity
      have hs2 : 0 ≤ (5 / 12 : ℝ) * (x 0) ^ 2 := by positivity
      linarith
    · rw [IsSymm, Matrix.transpose_neg]
      congr 1
      refine (robustCostInequalityMatrix_isSymm erratum2StepCross ?_ ?_ (K_tilde * P_tilde⁻¹) ?_).eq
      · ext (u | i) (w | j) <;> simp [hPinv, Matrix.one_apply, eq_comm]
      · ext (u | i) (w | j) <;> simp [hPinv, Matrix.one_apply, eq_comm]
      · exact erratum2Multiplier_isMultiplierBlock.1
  refine ⟨hcost_true, fun hmis ↦ ?_⟩
  have hpsd := Matrix.le_iff.mp hmis
  rw [sub_zero, Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
  let w1 : (Unit ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) → ℝ :=
    Sum.elim (Sum.elim 0 ![1]) (Sum.elim ![0] ![-1])
  let w2 : Unit ⊕ Fin 1 → ℝ := Sum.elim 0 ![2]
  have hnonneg := hpsd.2 (Sum.elim w1 w2)
  let U_Q : Matrix ((Unit ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))
      (Fin 1 ⊕ ((Unit ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))) ℝ :=
    fromCols (fromRows (fromRows 0 erratum2StepCross.B2)
      (fromRows erratum2StepCross.D12 erratum2StepCross.D32)) 1
  let Ψ_Q : Matrix (Fin 1 ⊕ ((Unit ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)))
      (Fin 1 ⊕ ((Unit ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))) ℝ :=
    fromBlocks
      M_k⁻¹.toBlocks₂₂
      (fromCols (0 : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ)
        (fromCols (0 : Matrix (Fin 1) (Fin 1) ℝ) M_k⁻¹.toBlocks₂₁))
      (fromRows (0 : Matrix (Unit ⊕ Fin 1) (Fin 1) ℝ)
        (fromRows (0 : Matrix (Fin 1) (Fin 1) ℝ) M_k⁻¹.toBlocks₁₂))
      (fromBlocks P_tilde 0 0 (fromBlocks 1 0 0 M_k⁻¹.toBlocks₁₁))
  have hQ11 : quadForm (misprintedTildeQ erratum2StepCross P_tilde M_k⁻¹) w1 =
      quadForm Ψ_Q (U_Qᵀ *ᵥ w1) := by
    have h_eq : misprintedTildeQ erratum2StepCross P_tilde M_k⁻¹ = U_Qᵀᵀ * Ψ_Q * U_Qᵀ := by
      simp [misprintedTildeQ, U_Q, Ψ_Q]
    rw [h_eq, quadForm_conjTranspose_mul_mul]
  have hQ11_val : quadForm (misprintedTildeQ erratum2StepCross P_tilde M_k⁻¹) w1 = 15 / 8 := by
    rw [hQ11]
    dsimp [Ψ_Q]
    rw [hM_inv]
    simp [quadForm_def, U_Q, w1, erratum2StepCross, P_tilde,
      dotProduct, Matrix.mulVec, Matrix.one_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₁,
      Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    norm_num
  have hQ12_val : w1 ⬝ᵥ (robustLinearCostOffDiag erratum2StepCross P_tilde K_tilde *ᵥ w2) = -3 := by
    simp [robustLinearCostOffDiag_def, tildeClStateMat_def, tildeClPerfMat_def,
      tildeClChannelMat_def, erratum2StepCross, P_tilde, K_tilde, w1, w2,
      UncertainStepData.toNominal_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.one_apply, Fintype.sum_sum_type]
    norm_num
  have hQ21_val :
      w2 ⬝ᵥ ((robustLinearCostOffDiag erratum2StepCross P_tilde K_tilde)ᵀ *ᵥ w1) = -3 := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    exact hQ12_val
  have hQ22_val : w2 ⬝ᵥ (P_tilde *ᵥ w2) = 4 := by
    simp [P_tilde, w2, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    norm_num
  have hsplit :
      (w1 ⊕ᵥ w2) ⬝ᵥ
          (misprintedRobustLinearCostMatrix erratum2StepCross P_tilde P_tilde K_tilde M_k⁻¹ *ᵥ
            (w1 ⊕ᵥ w2)) =
        w1 ⬝ᵥ (misprintedTildeQ erratum2StepCross P_tilde M_k⁻¹ *ᵥ w1) +
          w1 ⬝ᵥ (robustLinearCostOffDiag erratum2StepCross P_tilde K_tilde *ᵥ w2) +
          (w2 ⬝ᵥ ((robustLinearCostOffDiag erratum2StepCross P_tilde K_tilde)ᵀ *ᵥ w1) +
            w2 ⬝ᵥ (P_tilde *ᵥ w2)) := by
    simp only [misprintedRobustLinearCostMatrix, Matrix.fromBlocks_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  simp only [star_trivial] at hnonneg
  rw [hsplit] at hnonneg
  change 0 ≤ quadForm (misprintedTildeQ erratum2StepCross P_tilde M_k⁻¹) w1 +
    w1 ⬝ᵥ (robustLinearCostOffDiag erratum2StepCross P_tilde K_tilde *ᵥ w2) +
    (w2 ⬝ᵥ ((robustLinearCostOffDiag erratum2StepCross P_tilde K_tilde)ᵀ *ᵥ w1) +
      w2 ⬝ᵥ (P_tilde *ᵥ w2)) at hnonneg
  rw [hQ11_val, hQ12_val, hQ21_val, hQ22_val] at hnonneg
  linarith

end Erratum2Witness

section Erratum3Witness

/-- Genuine 1-state stationary system with `C¹ = !![1]` and all other matrices zero, witnessing
Theorem 6's `(4,4)` block `\tilde{\nu} I` vs `I` discrepancy (`main.tex:790`). -/
noncomputable def erratum3Step : UncertainStepData 1 1 1 1 1 1 1 where
  f := 0
  A := 0
  B1 := 0
  B2 := 0
  g1 := 0
  C1 := !![1]
  D11 := 0
  D12 := 0
  g2 := fun _ ↦ 0
  C2 := fun _ ↦ 0
  D21 := fun _ ↦ 0
  g3 := 0
  C3 := 0
  D31 := 0
  D32 := 0

/-- Misprinted `\widetilde{Q}_N` from `main.tex:790` with `\tilde{\nu} • 1` in the `(4,4)` block
instead of `1`. -/
noncomputable def misprintedInfiniteTildeQ {n m l p r s q : ℕ}
    (step : UncertainStepData n m l p r s q)
    (P_tilde_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (M_tilde : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ)
    (ν_tilde : ℝ) :
    Matrix ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ℝ :=
  let U_Q : Matrix ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))
      (Fin l ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))) ℝ :=
    fromCols (fromRows (fromRows 0 (-step.B2)) (fromRows (-step.D12) (-step.D32))) 1
  let Ψ_Q : Matrix (Fin l ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)))
      (Fin l ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))) ℝ :=
    fromBlocks
      M_tilde.toBlocks₂₂
      (fromCols (0 : Matrix (Fin l) (Unit ⊕ Fin n) ℝ)
        (fromCols (0 : Matrix (Fin l) (Fin p) ℝ) M_tilde.toBlocks₂₁))
      (fromRows (0 : Matrix (Unit ⊕ Fin n) (Fin l) ℝ)
        (fromRows (0 : Matrix (Fin p) (Fin l) ℝ) M_tilde.toBlocks₁₂))
      (fromBlocks P_tilde_next 0 0 (fromBlocks (ν_tilde • 1) 0 0 M_tilde.toBlocks₁₁))
  U_Q * Ψ_Q * U_Qᵀ

/-- Misprinted `\eqref{eq:infiniteRobustLinearCostInequality}` matrix using
`misprintedInfiniteTildeQ`. -/
noncomputable def misprintedInfiniteLinearCostMatrix {n m l p r s q : ℕ}
    (step : UncertainStepData n m l p r s q)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (M_tilde : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ)
    (ν_tilde : ℝ) :
    Matrix (((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ⊕ (Unit ⊕ Fin n))
      (((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ⊕ (Unit ⊕ Fin n)) ℝ :=
  fromBlocks
    (misprintedInfiniteTildeQ step P_tilde M_tilde ν_tilde)
    (robustLinearCostOffDiag step P_tilde K_tilde)
    (robustLinearCostOffDiag step P_tilde K_tilde)ᵀ
    P_tilde

/-- At `P_tilde = 1`, `K_tilde = 0`, `M_k = diag(1, -1)`, `ν_tilde = 1 / 2`:
- `robustCostLMI` (`\eqref{eq:infiniteCostInequality}`) is TRUE (`-w^2 ≤ 0`).
- `0 ≤ misprintedInfiniteLinearCostMatrix` is FALSE because the `(4,4)` block `ν_tilde = 1/2`
  gives `1/2 - 1 - 1 + 1 = -1/2 < 0` on `(((0, 0), (1, 0), (0, 0)), (0, -1))`. -/
theorem erratum3_counterexample :
    let P_tilde : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := 1
    let K_tilde : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ := 0
    let M_k : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := erratum1Multiplier
    let ν_tilde : ℝ := 1 / 2
    robustCostLMI erratum3Step P_tilde⁻¹ P_tilde⁻¹ (K_tilde * P_tilde⁻¹) M_k ∧
      ¬ (0 ≤ misprintedInfiniteLinearCostMatrix erratum3Step P_tilde K_tilde M_k⁻¹ ν_tilde) := by
  dsimp only
  set P_tilde : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := 1
  set K_tilde : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ := 0
  set M_k : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := erratum1Multiplier
  set ν_tilde : ℝ := 1 / 2
  have hM_inv : M_k⁻¹ = M_k := by
    apply Matrix.inv_eq_right_inv
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [M_k, erratum1Multiplier, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hcost_true :
      robustCostLMI erratum3Step P_tilde⁻¹ P_tilde⁻¹ (K_tilde * P_tilde⁻¹) M_k := by
    rw [robustCostLMI_def, Matrix.le_iff, zero_sub,
      posSemidef_iff_forall_quadForm_augVec_sum_nonneg]
    · intro x w
      have hq := quadForm_robustCostInequalityMatrix erratum3Step
        P_tilde⁻¹ P_tilde⁻¹ (K_tilde * P_tilde⁻¹) M_k x w
      have hneg : quadForm (-robustCostInequalityMatrix erratum3Step
          P_tilde⁻¹ P_tilde⁻¹ (K_tilde * P_tilde⁻¹) M_k) (Sum.elim (augVec x) w) =
          -quadForm (robustCostInequalityMatrix erratum3Step
            P_tilde⁻¹ P_tilde⁻¹ (K_tilde * P_tilde⁻¹) M_k) (Sum.elim (augVec x) w) := by
        simp [quadForm_def, Matrix.neg_mulVec, dotProduct_neg]
      rw [hneg, hq]
      have hexp :
          -lyapEval P_tilde⁻¹ x +
            lyapEval P_tilde⁻¹ (robustClStateVec erratum3Step (K_tilde * P_tilde⁻¹) *ᵥ
              Sum.elim (augVec x) w) +
            (robustClPerfMat erratum3Step (K_tilde * P_tilde⁻¹) *ᵥ Sum.elim (augVec x) w ⬝ᵥ
              robustClPerfMat erratum3Step (K_tilde * P_tilde⁻¹) *ᵥ Sum.elim (augVec x) w) +
            quadForm M_k (Sum.elim (robustClChannelMat erratum3Step (K_tilde * P_tilde⁻¹) *ᵥ
              Sum.elim (augVec x) w) w) =
          -(w 0) ^ 2 := by
        simp [lyapEval_def, quadForm_def, P_tilde, K_tilde, M_k, erratum1Multiplier, erratum3Step,
          robustClStateVec_def, robustClPerfMat_def, robustClChannelMat_def, clStateMat_def,
          clPerfMat_def, clChannelMat_def, augPolicyMat_def, augVec_def,
          UncertainStepData.toNominal_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
          Fintype.sum_sum_type]
        ring
      rw [hexp]
      have hs : 0 ≤ (w 0) ^ 2 := sq_nonneg _
      linarith
    · rw [IsSymm, Matrix.transpose_neg]
      congr 1
      refine (robustCostInequalityMatrix_isSymm erratum3Step ?_ ?_ (K_tilde * P_tilde⁻¹) ?_).eq
      · ext (u | i) (w | j) <;> simp [P_tilde, Matrix.one_apply, eq_comm]
      · ext (u | i) (w | j) <;> simp [P_tilde, Matrix.one_apply, eq_comm]
      · exact erratum1Multiplier_isMultiplierBlock.1
  refine ⟨hcost_true, fun hmis ↦ ?_⟩
  have hpsd := Matrix.le_iff.mp hmis
  rw [sub_zero, Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
  let w1 : (Unit ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) → ℝ := Sum.elim 0 (Sum.elim ![1] 0)
  let w2 : Unit ⊕ Fin 1 → ℝ := Sum.elim 0 ![-1]
  have hnonneg := hpsd.2 (Sum.elim w1 w2)
  let U_Q : Matrix ((Unit ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))
      (Fin 1 ⊕ ((Unit ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))) ℝ :=
    fromCols (fromRows (fromRows 0 (-erratum3Step.B2))
      (fromRows (-erratum3Step.D12) (-erratum3Step.D32))) 1
  let Ψ_Q : Matrix (Fin 1 ⊕ ((Unit ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)))
      (Fin 1 ⊕ ((Unit ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))) ℝ :=
    fromBlocks
      M_k.toBlocks₂₂
      (fromCols (0 : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ)
        (fromCols (0 : Matrix (Fin 1) (Fin 1) ℝ) M_k.toBlocks₂₁))
      (fromRows (0 : Matrix (Unit ⊕ Fin 1) (Fin 1) ℝ)
        (fromRows (0 : Matrix (Fin 1) (Fin 1) ℝ) M_k.toBlocks₁₂))
      (fromBlocks P_tilde 0 0 (fromBlocks (ν_tilde • 1) 0 0 M_k.toBlocks₁₁))
  have hQ11 : quadForm (misprintedInfiniteTildeQ erratum3Step P_tilde M_k⁻¹ ν_tilde) w1 =
      quadForm Ψ_Q (U_Qᵀ *ᵥ w1) := by
    have h_eq :
        misprintedInfiniteTildeQ erratum3Step P_tilde M_k⁻¹ ν_tilde = U_Qᵀᵀ * Ψ_Q * U_Qᵀ := by
      simp [misprintedInfiniteTildeQ, hM_inv, U_Q, Ψ_Q]
    rw [h_eq, quadForm_conjTranspose_mul_mul]
  have hQ11_val :
      quadForm (misprintedInfiniteTildeQ erratum3Step P_tilde M_k⁻¹ ν_tilde) w1 = 1 / 2 := by
    rw [hQ11]
    simp [quadForm_def, Ψ_Q, U_Q, w1, erratum3Step, P_tilde, M_k, erratum1Multiplier, ν_tilde,
      dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
  have hQ12_val : w1 ⬝ᵥ (robustLinearCostOffDiag erratum3Step P_tilde K_tilde *ᵥ w2) = -1 := by
    simp [robustLinearCostOffDiag_def, tildeClStateMat_def, tildeClPerfMat_def,
      tildeClChannelMat_def, erratum3Step, P_tilde, K_tilde, w1, w2,
      UncertainStepData.toNominal_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Fintype.sum_sum_type]
  have hQ21_val : w2 ⬝ᵥ ((robustLinearCostOffDiag erratum3Step P_tilde K_tilde)ᵀ *ᵥ w1) = -1 := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm, hQ12_val]
  have hQ22_val : quadForm P_tilde w2 = 1 := by
    simp [quadForm_def, P_tilde, w2, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
  have htotal : star (Sum.elim w1 w2) ⬝ᵥ
      (misprintedInfiniteLinearCostMatrix erratum3Step P_tilde K_tilde M_k⁻¹ ν_tilde *ᵥ
        Sum.elim w1 w2) =
      quadForm (misprintedInfiniteTildeQ erratum3Step P_tilde M_k⁻¹ ν_tilde) w1 +
        w1 ⬝ᵥ (robustLinearCostOffDiag erratum3Step P_tilde K_tilde *ᵥ w2) +
        w2 ⬝ᵥ ((robustLinearCostOffDiag erratum3Step P_tilde K_tilde)ᵀ *ᵥ w1) +
        quadForm P_tilde w2 := by
    simp [quadForm_def, star_trivial, misprintedInfiniteLinearCostMatrix, dotProduct,
      Matrix.mulVec, Fintype.sum_sum_type, Finset.sum_add_distrib, mul_add]
    ring
  rw [htotal, hQ11_val, hQ12_val, hQ21_val, hQ22_val] at hnonneg
  norm_num at hnonneg

end Erratum3Witness

end Papers.arxiv_2310_11404
