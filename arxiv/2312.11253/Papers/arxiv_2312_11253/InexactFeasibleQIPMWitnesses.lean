module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.InexactFeasibleQIPM

/-!
# Section 5.1: IF-QIPM Non-Vacuity Witnesses and Literal Theorem 4 / Step 4 Errata

Formalizes the literal Theorem 4 parameter predicate `IsLiteralThm4Params`, non-vacuity of the
repaired NT parameter condition (`repaired_thm4_params_hold`) and of `IsIfQipmRun` on `Fin 2`
(`exists_ifQipmRun_pos_neg_fin_two`), and explicit `Fin 2` / `Fin 4` counterexamples refuting
Algorithm 3 literal Step 4 (`exists_ifQipmLiteralStep4_erratum_fin_two`) and all three failure
modes of literal Theorem 4 (`exists_literal_thm4_gap_ne_fin_four`,
`exists_literal_thm4_gap_increases_fin_four`, `exists_literal_thm4_neighborhood_exit_fin_four`).

## Main declarations

- **Literal Theorem 4 parameter predicate**: `IsLiteralThm4Params`, `isLiteralThm4Params_def`,
  `isLiteralThm4Params_iff`.
- **Non-vacuity witnesses**: `repaired_thm4_params_hold`, `exists_ifQipmRun_pos_neg_fin_two`.
- **Algorithm 3 Step 4 and literal Theorem 4 counterexamples**:
  `exists_ifQipmLiteralStep4_erratum_fin_two`, `exists_literal_thm4_gap_ne_fin_four`,
  `exists_literal_thm4_gap_increases_fin_four`, `exists_literal_thm4_neighborhood_exit_fin_four`.

## Source correspondence

`sn-article.tex`, Section 5.1 (lines 842–879):
- Line 857 (`\label{alg: IF-IPM}`, Step 4): `exists_ifQipmLiteralStep4_erratum_fin_two` refutes
  both the matrix expression `(X_kᵀ S_k) / n` and the un-incremented `(k)` index.
- Lines 867–879: `IsLiteralThm4Params` encodes line 870 verbatim, while
  the three `Fin 4` counterexamples witness failure of `(b)` equality even with `β < δ`, strict
  duality-gap increase when `β > δ`, and exit from `N_F(γ)` even when `rc.trace = 0`.
- `repaired_thm4_params_hold` and `exists_ifQipmRun_pos_neg_fin_two` certify non-vacuity of the
  repaired Theorem 4 assumptions and active `IsIfQipmRun` trajectories.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix
open scoped MatrixOrder

/-! ### 1. Literal Theorem 4 Parameters and Algorithm 3 Step 4 Erratum -/

section LiteralStep4AndParams

/-- Literal parameter conditions stated in Theorem 4 (`sn-article.tex`, lines 868–871) with
$\sigma = 1 - \delta / \sqrt{n}$. -/
def IsLiteralThm4Params (n : ℕ) (γ δ β : ℝ) : Prop :=
  0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < β ∧ β < 1 ∧
  2 * Real.sqrt 2 * γ / (1 - γ) ≤ 1 ∧
  β * (1 - δ / Real.sqrt n) ≤
    Real.sqrt ((γ ^ 2 + (1 - (1 - δ / Real.sqrt n)) ^ 2 * n) / (1 - γ)) ∧
  β ≤ 1 - γ / Real.sqrt n -
    21.7 * (γ ^ 2 + δ ^ 2) / ((2 + Real.sqrt 2) * (1 - δ / Real.sqrt n) * γ * (1 - γ))

lemma isLiteralThm4Params_def (n : ℕ) (γ δ β : ℝ) :
    IsLiteralThm4Params n γ δ β =
      (0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < β ∧ β < 1 ∧
      2 * Real.sqrt 2 * γ / (1 - γ) ≤ 1 ∧
      β * (1 - δ / Real.sqrt n) ≤
        Real.sqrt ((γ ^ 2 + (1 - (1 - δ / Real.sqrt n)) ^ 2 * n) / (1 - γ)) ∧
      β ≤ 1 - γ / Real.sqrt n -
        21.7 * (γ ^ 2 + δ ^ 2) /
          ((2 + Real.sqrt 2) * (1 - δ / Real.sqrt n) * γ * (1 - γ))) := by
  rfl

@[simp, grind =] lemma isLiteralThm4Params_iff {n : ℕ} {γ δ β : ℝ} :
    IsLiteralThm4Params n γ δ β ↔
      0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < β ∧ β < 1 ∧
      2 * Real.sqrt 2 * γ / (1 - γ) ≤ 1 ∧
      β * (1 - δ / Real.sqrt n) ≤
        Real.sqrt ((γ ^ 2 + (1 - (1 - δ / Real.sqrt n)) ^ 2 * n) / (1 - γ)) ∧
      β ≤ 1 - γ / Real.sqrt n -
        21.7 * (γ ^ 2 + δ ^ 2) /
          ((2 + Real.sqrt 2) * (1 - δ / Real.sqrt n) * γ * (1 - γ)) := by
  rfl

private lemma sdpNtScalingG_one_one {n : ℕ} :
    sdpNtScalingG (1 : Matrix (Fin n) (Fin n) ℝ) 1 = 1 := by
  rw [sdpNtScalingG_eq_inv_sqrt_sdpNtMatrixW PosDef.one PosDef.one,
    sdpNtMatrixW_eq_inv_sqrt_mul_sqrt_mul_inv_sqrt PosDef.one]
  simp only [CFC.sqrt_one, inv_one, Matrix.mul_one]

private lemma zhangTransform_one_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) : zhangTransform 1 M = M := by
  rw [zhangTransform_def]
  simp only [inv_one, transpose_one, Matrix.one_mul, Matrix.mul_one, hM.eq, ← two_smul ℝ M,
    smul_smul]
  norm_num

private lemma cfcSqrt_diagonal_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {a : n → ℝ} (ha : ∀ i, 0 < a i) :
    CFC.sqrt (diagonal a) = diagonal (fun i ↦ Real.sqrt (a i)) := by
  have h1 : 0 ≤ diagonal a := ((posDef_diagonal_iff).mpr ha).posSemidef.nonneg
  have h2 : 0 ≤ diagonal (fun i ↦ Real.sqrt (a i)) :=
    ((posDef_diagonal_iff).mpr fun i ↦ Real.sqrt_pos.mpr (ha i)).posSemidef.nonneg
  refine (CFC.sqrt_eq_iff _ _ h1 h2).mpr ?_
  rw [diagonal_mul_diagonal]
  congr 1; ext i; exact Real.mul_self_sqrt (ha i).le

private lemma matrixFrobNorm_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    matrixFrobNorm (diagonal d) = Real.sqrt (∑ i : n, d i ^ 2) := by
  have hsym : (diagonal d).IsSymm := diagonal_transpose d
  have hsq : matrixFrobNorm (diagonal d) ^ 2 = ∑ i : n, d i ^ 2 := by
    rw [matrixFrobNorm_sq_isSymm hsym, diagonal_mul_diagonal, trace_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hnn : 0 ≤ ∑ i : n, d i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (d i)
  rw [← sq_eq_sq₀ (matrixFrobNorm_nonneg _) (Real.sqrt_nonneg _), hsq, Real.sq_sqrt hnn]

private lemma sdoCentralityMatrix_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    sdoCentralityMatrix (c • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 c = 0 := by
  have hpd : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := PosDef.one.smul hc
  rw [sdoCentralityMatrix_def, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self _ hpd.posSemidef.nonneg, sub_self]

/-- **Counterexample to Algorithm 3 literal Step 4 (`sn-article.tex`, line 857)**:
on a single active `Fin 2` `IsIfQipmStep` starting at `X₀ = diagonal ![1, 2], S₀ = 1`:
1. the literal Step 4 matrix `(X₀ᵀ * S₀) / 2` is non-scalar (`(0, 0)` entry `1 / 2 ≠ 1` = `(1, 1)`
   entry) and unequal to `((X₁ * S₁).trace / 2) • 1`;
2. evaluating the RHS at un-incremented index `(k)` instead of `(k + 1)` strictly overstates the
   updated barrier parameter `(X₁ * S₁).trace / 2 < (X₀ * S₀).trace / 2` and misses termination at
   tolerance `ε_lag = (X₁ * S₁).trace > 0`, where `(X₁ * S₁).trace ≤ ε_lag < (X₀ * S₀).trace`. -/
theorem exists_ifQipmLiteralStep4_erratum_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (d : ℕ) (Q₂ : Matrix (UpperTriIdx 2) (Fin d) ℝ) (γ δ β ε ε_lag : ℝ)
      (X₀ X₁ : Matrix (Fin 2) (Fin 2) ℝ) (y₀ y₁ : Fin 1 → ℝ)
      (S₀ S₁ : Matrix (Fin 2) (Fin 2) ℝ) (μ₀ μ₁ : ℝ),
      (∀ i, (A i).IsSymm) ∧ IsSdoNullspaceBasis A Q₂ ∧
      IsInFrobeniusNeighborhood A b C γ X₀ y₀ S₀ ∧ (X₀ * S₀).trace = 2 * μ₀ ∧ 2 * μ₀ > ε ∧
      0 < ε_lag ∧
      IsIfQipmStep A b C Q₂ γ δ β ε X₀ X₁ y₀ y₁ S₀ S₁ μ₀ μ₁ ∧
      ifQipmLiteralStep4Matrix X₀ S₀ 0 0 ≠ ifQipmLiteralStep4Matrix X₀ S₀ 1 1 ∧
      ifQipmLiteralStep4Matrix X₀ S₀ ≠ μ₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ifQipmLiteralStep4Matrix X₀ S₀ ≠
        ((X₁ * S₁).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (X₁ * S₁).trace / 2 < (X₀ * S₀).trace / 2 ∧
      (X₁ * S₁).trace ≤ ε_lag ∧ ε_lag < (X₀ * S₀).trace := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 1; 1, 0]
  let b : Fin 1 → ℝ := 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let μ₀ : ℝ := 3 / 2
  let σ : ℝ := 1 - (1 / 4 : ℝ) / Real.sqrt 2
  let μ₁ : ℝ := σ * μ₀
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := μ₁ • 1
  let ΔX : Matrix (Fin 2) (Fin 2) ℝ := μ₁ • 1 - X₀
  have hA : ∀ i, (A i).IsSymm := fun i ↦ by
    fin_cases i; ext a b; fin_cases a <;> fin_cases b <;> rfl
  obtain ⟨d, Q₂, _, hQ₂⟩ := exists_orthonormal_isSdoNullspaceBasis A
  have hX₀_pd : X₀.PosDef := by
    rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hrt_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hσ_pos : 0 < σ := by
    dsimp [σ]
    have h1 : (1 / 4 : ℝ) / Real.sqrt 2 < 1 / 4 := div_lt_self (by norm_num) hrt_gt1
    linarith
  have hμ₁_pos : 0 < μ₁ := mul_pos hσ_pos (by norm_num)
  have hprim₀ : IsSdoPrimalInterior A b X₀ :=
    isSdoPrimalInterior_iff.mpr ⟨hX₀_pd, fun i ↦ by
      fin_cases i; simp [A, b, X₀, trace, vecMul, dotProduct, Fin.sum_univ_two]⟩
  have hdual₀ : IsSdoDualInterior A C 0 S₀ :=
    isSdoDualInterior_iff.mpr ⟨by simp [S₀, C], PosDef.one⟩
  have htr₀ : (X₀ * S₀).trace = 2 * μ₀ := by
    simp [X₀, S₀, μ₀, trace, Fin.sum_univ_two]; norm_num
  have hNF₀ : IsInFrobeniusNeighborhood A b C (1 / 2) X₀ 0 S₀ := by
    refine isInFrobeniusNeighborhood_iff.mpr ⟨hprim₀, hdual₀, μ₀, by norm_num, ?_, ?_⟩
    · simpa [Fintype.card_fin] using htr₀
    · have hcent_eq : sdoCentralityMatrix X₀ S₀ μ₀ = diagonal ![-(1 / 2 : ℝ), 1 / 2] := by
        rw [sdoCentralityMatrix_def, Matrix.mul_one,
          CFC.sqrt_mul_sqrt_self X₀ hX₀_pd.posSemidef.nonneg]
        ext i j; fin_cases i <;> fin_cases j <;> simp [X₀, μ₀] <;> norm_num
      rw [hcent_eq, matrixFrobNorm_diagonal]
      have hsum : (∑ i : Fin 2, (![-(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) i ^ 2) = 1 / 2 := by
        simp [Fin.sum_univ_two]; norm_num
      rw [hsum]
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num [μ₀])).mp ?_
      rw [Real.sq_sqrt (by norm_num)]
      norm_num [μ₀]
  have hX₁_nf : IsInFrobeniusNeighborhood A b C (1 / 2) X₁ 0 S₀ := by
    refine isInFrobeniusNeighborhood_iff.mpr
      ⟨isSdoPrimalInterior_iff.mpr ⟨PosDef.one.smul hμ₁_pos, fun i ↦ by
        fin_cases i; simp [A, b, X₁, trace, Fin.sum_univ_two]⟩,
      hdual₀, μ₁, hμ₁_pos, ?_, ?_⟩
    · simp [X₁, S₀, trace_smul, Fintype.card_fin, mul_comm]
    · rw [show S₀ = 1 from rfl, sdoCentralityMatrix_smul_one hμ₁_pos, matrixFrobNorm_zero]
      positivity
  let P := sdpNtScalingG X₀ S₀
  have hP_diag : ∃ q : Fin 2 → ℝ, (∀ i, 0 < q i) ∧ P = diagonal (fun i ↦ (q i)⁻¹) := by
    let r : Fin 2 → ℝ := fun i ↦ Real.sqrt ((![1, 2] : Fin 2 → ℝ) i)
    let q : Fin 2 → ℝ := fun i ↦ Real.sqrt (r i)
    have hr_pos : ∀ i, 0 < r i := fun i ↦ Real.sqrt_pos.mpr (by fin_cases i <;> norm_num)
    have hq_pos : ∀ i, 0 < q i := fun i ↦ Real.sqrt_pos.mpr (hr_pos i)
    have hsqrt_X₀ : CFC.sqrt X₀ = diagonal r := cfcSqrt_diagonal_of_pos fun i ↦ by
      fin_cases i <;> norm_num
    have hW : sdpNtMatrixW X₀ S₀ = diagonal r := by
      rw [sdpNtMatrixW_eq_inv_sqrt_mul_sqrt_mul_inv_sqrt (X := X₀) (S := S₀) PosDef.one,
        show S₀ = 1 from rfl]
      simp only [CFC.sqrt_one, inv_one, Matrix.one_mul, Matrix.mul_one, hsqrt_X₀]
    refine ⟨q, hq_pos, ?_⟩
    rw [show P = sdpNtScalingG X₀ S₀ from rfl,
      sdpNtScalingG_eq_inv_sqrt_sdpNtMatrixW hX₀_pd PosDef.one, hW,
      cfcSqrt_diagonal_of_pos hr_pos]
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (hq_pos i).ne'
  obtain ⟨q, hq_pos, hP_eq⟩ := hP_diag
  have hzt_diag : ∀ a : Fin 2 → ℝ, zhangTransform P (diagonal a) = diagonal a := by
    intro a
    have hPPinv : P⁻¹ = diagonal q := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hP_eq, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext i; exact inv_mul_cancel₀ (hq_pos i).ne'
    have h1 : P * diagonal a * P⁻¹ = diagonal a := by
      rw [hPPinv, hP_eq, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i
      field_simp [(hq_pos i).ne']
    have hsym : (P * diagonal a * P⁻¹).IsSymm := by rw [h1]; exact diagonal_transpose a
    have ht : P⁻¹ᵀ * (diagonal a)ᵀ * Pᵀ = P * diagonal a * P⁻¹ := by
      calc P⁻¹ᵀ * (diagonal a)ᵀ * Pᵀ = (P * diagonal a * P⁻¹)ᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = P * diagonal a * P⁻¹ := hsym.eq
    rw [zhangTransform_def, ht, ← two_smul ℝ (P * diagonal a * P⁻¹), smul_smul, h1]
    norm_num
  have hΔX_diag : ΔX = diagonal ![μ₁ - 1, μ₁ - 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ΔX, X₀]
  have hX₀_diag : X₀ = diagonal ![1, 2] := rfl
  have hΔX_symm : ΔX.IsSymm := hΔX_diag ▸ diagonal_transpose _
  have hnull : sdoConstraintMatrix A *ᵥ ΔX.svec = 0 := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [sdoConstraintMatrix_mulVec_svec 0 (hA 0) hΔX_symm, Pi.zero_apply, hΔX_diag]
    simp [A, trace, vecMul, dotProduct, Fin.sum_univ_two]
  obtain ⟨lam, hlam⟩ := (isSdoNullspaceBasis_iff.mp hQ₂).2.2 ΔX.svec hnull
  have hoss : IsInexactOssStep A Q₂ P X₀ S₀ σ μ₀ 0 lam 0 ΔX 0 0 := by
    refine isInexactOssStep_iff.mpr ⟨isSymm_zero, by simp, ?_, ?_, by simp⟩
    · rw [hlam, mulVec_zero, mulVec_zero, sub_zero,
        ← add_zero (ossMatrixE P S₀ *ᵥ ΔX.svec), ← mulVec_zero (ossMatrixF P X₀), ← svec_zero,
        ossMatrixE_mulVec_add_ossMatrixF_mulVec P
          (isHermitian_iff_isSymm.mp hX₀_pd.isHermitian) isSymm_one hΔX_symm isSymm_zero,
        Matrix.mul_zero, zero_add, show S₀ = 1 from rfl, Matrix.mul_one, add_zero, ossRhs_def,
        Matrix.mul_one, hΔX_diag, hX₀_diag, hzt_diag, hzt_diag]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [μ₁]
    · rw [hlam, svecInv_svec hΔX_symm]
  have hstep : IsIfQipmStep A b C Q₂ (1 / 2) (1 / 4) 0 (1 / 2) X₀ X₁ 0 0 S₀ S₀ μ₀ μ₁ := by
    refine isIfQipmStep_iff.mpr ⟨fun hle ↦ absurd (by norm_num [μ₀] : (2 : ℝ) * μ₀ > 1 / 2)
      (not_lt.mpr hle), fun _ ↦ ⟨lam, 0, ΔX, 0, 0, hoss, ?_, by simp, by simp, ?_, hX₁_nf⟩⟩
    · simp [ΔX, X₁]
    · simp [X₁, S₀, trace_smul, Fintype.card_fin, mul_comm]
  have hlit_00 : ifQipmLiteralStep4Matrix X₀ S₀ 0 0 = 1 / 2 := by
    simp [ifQipmLiteralStep4Matrix_apply, X₀, S₀]
  have hlit_11 : ifQipmLiteralStep4Matrix X₀ S₀ 1 1 = 1 := by
    simp [ifQipmLiteralStep4Matrix_apply, X₀, S₀]
  have hne_diag : ifQipmLiteralStep4Matrix X₀ S₀ 0 0 ≠ ifQipmLiteralStep4Matrix X₀ S₀ 1 1 := by
    rw [hlit_00, hlit_11]; norm_num
  have hne_mu : ifQipmLiteralStep4Matrix X₀ S₀ ≠ μ₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      hlit_00, hlit_11] at h0 h1
    linarith
  have htr1 : (X₁ * S₀).trace = 2 * μ₁ := by
    simp [X₁, S₀, trace_smul, Fintype.card_fin, mul_comm]
  have hne_tr : ifQipmLiteralStep4Matrix X₀ S₀ ≠
      ((X₁ * S₀).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro h
    have htr1_div : (X₁ * S₀).trace / 2 = μ₁ := by rw [htr1]; ring
    rw [htr1_div] at h
    exact hne_mu h
  have hσ_lt1 : σ < 1 := by
    dsimp [σ]
    have : 0 < (1 / 4 : ℝ) / Real.sqrt 2 := div_pos (by norm_num) (by linarith)
    linarith
  have hμ₁_lt : μ₁ < μ₀ := by
    dsimp [μ₁]; nlinarith [show (0 : ℝ) < μ₀ by norm_num [μ₀]]
  have hlag_lt : (X₁ * S₀).trace / 2 < (X₀ * S₀).trace / 2 := by
    rw [htr1, htr₀, mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero]
    exact hμ₁_lt
  exact ⟨A, b, C, d, Q₂, 1 / 2, 1 / 4, 0, 1 / 2, (X₁ * S₀).trace, X₀, X₁, 0, 0, S₀, S₀, μ₀, μ₁,
    hA, hQ₂, hNF₀, htr₀, by norm_num [μ₀], by rw [htr1]; positivity, hstep, hne_diag, hne_mu,
    hne_tr, hlag_lt, le_rfl, by rw [htr1, htr₀]; exact mul_lt_mul_of_pos_left hμ₁_lt two_pos⟩

end LiteralStep4AndParams

/-! ### 2. Repaired Non-Vacuity Witnesses (`Fin 2`) -/

section NonVacuityWitnesses

/-- Non-vacuity of the repaired Theorem 4 parameter inequalities for `γ = 1 / 4`, `δ = 1 / 5`,
`β = 1 / 50`, and every dimension `n ≥ 2`. -/
theorem repaired_thm4_params_hold {n : ℕ} (hn : 2 ≤ n) :
    let γ : ℝ := 1 / 4
    let δ : ℝ := 1 / 5
    let β : ℝ := 1 / 50
    0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 ≤ β ∧ β < δ ∧
      β + (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 / (2 * (1 - γ)) ≤
        γ * (1 - (δ + β) / Real.sqrt n) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hrt41 : Real.sqrt 41 < 13 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrt_rad : Real.sqrt ((1 / 4 : ℝ) ^ 2 + (1 / 5 : ℝ) ^ 2) = Real.sqrt 41 / 20 := by
    have heq : (1 / 4 : ℝ) ^ 2 + (1 / 5 : ℝ) ^ 2 = 41 / 20 ^ 2 := by norm_num
    rw [heq, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hrt_sum : Real.sqrt ((1 / 4 : ℝ) ^ 2 + (1 / 5 : ℝ) ^ 2) + 1 / 50 < 69 / 200 := by
    rw [hrt_rad]; linarith
  have hlhs : (1 / 50 : ℝ) + (Real.sqrt ((1 / 4 : ℝ) ^ 2 + (1 / 5 : ℝ) ^ 2) + 1 / 50) ^ 2 /
      (2 * (1 - 1 / 4)) < 1987 / 20000 := by
    have hsq : (Real.sqrt ((1 / 4 : ℝ) ^ 2 + (1 / 5 : ℝ) ^ 2) + 1 / 50) ^ 2 < (69 / 200) ^ 2 :=
      pow_lt_pow_left₀ hrt_sum (by positivity) two_ne_zero
    calc (1 / 50 : ℝ) + (Real.sqrt ((1 / 4 : ℝ) ^ 2 + (1 / 5 : ℝ) ^ 2) + 1 / 50) ^ 2 /
        (2 * (1 - 1 / 4))
      _ < 1 / 50 + (69 / 200) ^ 2 / (2 * (1 - 1 / 4)) := by gcongr
      _ = 1987 / 20000 := by norm_num
  have hrt2 : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrtn : (7 / 5 : ℝ) < Real.sqrt n :=
    hrt2.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hn))
  have hdiv : ((1 / 5 : ℝ) + 1 / 50) / Real.sqrt n < 11 / 70 := by
    rw [show (1 / 5 : ℝ) + 1 / 50 = 11 / 50 by norm_num]
    have h1 : (11 / 50 : ℝ) / Real.sqrt n < (11 / 50) / (7 / 5) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hrtn
    linarith
  linarith

private noncomputable def ifQipmWitnessMu : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    if 2 * ifQipmWitnessMu k ≤ 1 / 2 then ifQipmWitnessMu k
    else (1 - (1 / 5 : ℝ) / Real.sqrt 2 + 1 / 100) * ifQipmWitnessMu k

private lemma ifQipmWitnessMu_pos (k : ℕ) : 0 < ifQipmWitnessMu k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih =>
    simp only [ifQipmWitnessMu]; split_ifs
    · exact ih
    · have hrt : 1 < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
      have hdiv : (1 / 5 : ℝ) / Real.sqrt 2 < 1 / 5 := div_lt_self (by norm_num) hrt
      exact mul_pos (by linarith) ih

/-- Concrete `Fin 2` positive and negative witnesses for `IsIfQipmRun`: an active multi-step
inexact central-path trajectory with `γ = 1 / 4`, `δ = 1 / 5`, `β = 1 / 50`, `ε = 1 / 2`,
initial duality gap `2 > 1 / 2`, `X 1 ≠ X 0`, and nonzero step-0 residual `rc = (1 / 100) • 1 ≠ 0`,
contrasted with a stationary strictly feasible trajectory refuting `IsIfQipmRun` via
`ifQipm_converges`. -/
theorem exists_ifQipmRun_pos_neg_fin_two :
    (∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
        (d : ℕ) (Q₂ : Matrix (UpperTriIdx 2) (Fin d) ℝ)
        (X S : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ℕ → Fin 1 → ℝ) (μ : ℕ → ℝ),
      (X 0 * S 0).trace > 1 / 2 ∧ X 1 ≠ X 0 ∧
      IsIfQipmRun A b C Q₂ (1 / 4) (1 / 5) (1 / 50) (1 / 2) X y S μ ∧
      ∃ (lam : Fin d → ℝ) (Δy : Fin 1 → ℝ) (ΔX ΔS rc : Matrix (Fin 2) (Fin 2) ℝ),
        IsInexactOssStep A Q₂ (sdpNtScalingG (X 0) (S 0)) (X 0) (S 0)
          (1 - (1 / 5) / Real.sqrt 2) (μ 0) (1 / 50) lam Δy ΔX ΔS rc ∧
        X 1 = X 0 + ΔX ∧ rc ≠ 0) ∧
    (∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
        (d : ℕ) (Q₂ : Matrix (UpperTriIdx 2) (Fin d) ℝ)
        (X S : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ℕ → Fin 1 → ℝ) (μ : ℕ → ℝ),
      IsInFrobeniusNeighborhood A b C (1 / 4) (X 0) (y 0) (S 0) ∧
      ¬ IsIfQipmRun A b C Q₂ (1 / 4) (1 / 5) (1 / 50) (1 / 2) X y S μ) := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ diagonal ![1, -1]
  let b : Fin 1 → ℝ := 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA : ∀ i, (A i).IsSymm := fun _ ↦ diagonal_transpose _
  obtain ⟨d, Q₂, _, hQ₂⟩ := exists_orthonormal_isSdoNullspaceBasis A
  let Xpos : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ ifQipmWitnessMu k • 1
  let Sconst : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let yconst : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  have hcp : ∀ c : ℝ, 0 < c → IsSdoCentralPath A b C c (c • 1) 0 1 := fun c hc ↦
    isSdoCentralPath_iff.mpr
      ⟨isSdoPrimalInterior_iff.mpr ⟨PosDef.one.smul hc, fun i ↦ by
        fin_cases i; simp [A, b, trace, Fin.sum_univ_two]⟩,
      isSdoDualInterior_iff.mpr ⟨by simp [C], PosDef.one⟩,
      by simp⟩
  have htr_mu : ∀ c : ℝ, ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * 1).trace = (2 : ℕ) * c :=
    fun c ↦ by simp [trace_smul, mul_comm]
  have hrt_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hrt_lt2 : Real.sqrt 2 < 2 := by
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      _ = 2 := Real.sqrt_sq zero_le_two
  have hstep_builder : ∀ k : ℕ, ¬ (2 * ifQipmWitnessMu k ≤ 1 / 2) →
      ∃ (lam : Fin d → ℝ) (ΔX rc : Matrix (Fin 2) (Fin 2) ℝ),
        IsInexactOssStep A Q₂ (sdpNtScalingG (Xpos k) (Sconst k)) (Xpos k) (Sconst k)
          (1 - (1 / 5) / Real.sqrt 2) (ifQipmWitnessMu k) (1 / 50) lam 0 ΔX 0 rc ∧
        Xpos (k + 1) = Xpos k + ΔX ∧ rc = ((1 / 100 : ℝ) * ifQipmWitnessMu k) • 1 := by
    intro k hgt'
    set μk := ifQipmWitnessMu k
    have hμk_pos : 0 < μk := ifQipmWitnessMu_pos k
    set cΔ : ℝ := (-(1 / 5 : ℝ) / Real.sqrt 2 + 1 / 100) * μk
    let ΔX : Matrix (Fin 2) (Fin 2) ℝ := cΔ • 1
    let rc : Matrix (Fin 2) (Fin 2) ℝ := ((1 / 100 : ℝ) * μk) • 1
    have hΔX_symm : ΔX.IsSymm := isSymm_one.smul cΔ
    have hnull : sdoConstraintMatrix A *ᵥ ΔX.svec = 0 := by
      ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [sdoConstraintMatrix_mulVec_svec 0 (hA 0) hΔX_symm, Pi.zero_apply]
      simp [A, ΔX, trace_smul, Fin.sum_univ_two]
    obtain ⟨lam, hlam⟩ := (isSdoNullspaceBasis_iff.mp hQ₂).2.2 ΔX.svec hnull
    have hP_unit : IsUnit (sdpNtScalingG (Xpos k) (Sconst k)) :=
      isUnit_sdpNtScalingG (PosDef.one.smul hμk_pos) PosDef.one
    have hrc_norm : matrixFrobNorm rc ≤ (1 / 50 : ℝ) * μk := by
      have hrc_diag : rc = diagonal (fun _ ↦ (1 / 100 : ℝ) * μk) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [rc]
      rw [hrc_diag, matrixFrobNorm_diagonal]
      have hsum : (∑ _i : Fin 2, ((1 / 100 : ℝ) * μk) ^ 2) = 2 * ((1 / 100 : ℝ) * μk) ^ 2 := by
        simp
      rw [hsum, Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]
      nlinarith
    have hoss : IsInexactOssStep A Q₂ (sdpNtScalingG (Xpos k) (Sconst k))
        (Xpos k) (Sconst k) (1 - (1 / 5) / Real.sqrt 2) μk (1 / 50) lam 0 ΔX 0 rc := by
      refine isInexactOssStep_iff.mpr ⟨isSymm_one.smul _, hrc_norm, ?_, ?_, by simp⟩
      · rw [hlam, mulVec_zero, mulVec_zero, sub_zero,
          ← add_zero (ossMatrixE (sdpNtScalingG (Xpos k) (Sconst k)) (Sconst k) *ᵥ ΔX.svec),
          ← mulVec_zero (ossMatrixF (sdpNtScalingG (Xpos k) (Sconst k)) (Xpos k)), ← svec_zero,
          ossMatrixE_mulVec_add_ossMatrixF_mulVec _
            (isHermitian_iff_isSymm.mp (PosDef.one.smul hμk_pos).isHermitian)
            isSymm_one hΔX_symm isSymm_zero,
          Matrix.mul_zero, zero_add, show Sconst k = 1 from rfl, Matrix.mul_one,
          ossRhs_def, Matrix.mul_one, show Xpos k = μk • 1 from rfl,
          zhangTransform_smul_one hP_unit, zhangTransform_smul_one hP_unit]
        congr 1; ext i j
        simp only [rc, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        split_ifs <;> [ring; ring]
      · rw [hlam, svecInv_svec hΔX_symm]
    refine ⟨lam, ΔX, rc, hoss, ?_, rfl⟩
    have hμ_next : ifQipmWitnessMu (k + 1) =
        (1 - (1 / 5 : ℝ) / Real.sqrt 2 + 1 / 100) * μk := by
      simp only [ifQipmWitnessMu, μk]; split_ifs with hc
      · exact absurd hc hgt'
      · rfl
    dsimp [Xpos]; rw [hμ_next, ← add_smul]; congr 1; dsimp [cΔ]; ring
  have hX1_ne : Xpos 1 ≠ Xpos 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    have hμ1 : ifQipmWitnessMu 1 = 1 - (1 / 5 : ℝ) / Real.sqrt 2 + 1 / 100 := by
      simp [ifQipmWitnessMu]; norm_num
    simp only [Xpos, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      show ifQipmWitnessMu 0 = 1 from rfl, hμ1] at h00
    have hlt : (1 / 100 : ℝ) < (1 / 5 : ℝ) / Real.sqrt 2 := by
      have : (1 / 10 : ℝ) < (1 / 5 : ℝ) / Real.sqrt 2 :=
        (lt_div_iff₀ (zero_lt_one.trans hrt_gt1)).mpr (by linarith)
      linarith
    linarith
  obtain ⟨lam0, ΔX0, rc0, hoss0, hX1_eq, hrc0_eq⟩ :=
    hstep_builder 0 (by simp [ifQipmWitnessMu]; norm_num)
  have hrc0_ne : rc0 ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [hrc0_eq, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Matrix.zero_apply, show ifQipmWitnessMu 0 = 1 from rfl] at h00
    norm_num at h00
  have hrun_pos : IsIfQipmRun A b C Q₂ (1 / 4) (1 / 5) (1 / 50) (1 / 2)
      Xpos yconst Sconst ifQipmWitnessMu := by
    refine isIfQipmRun_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, hA, hQ₂,
      (hcp (ifQipmWitnessMu 0) (ifQipmWitnessMu_pos 0)).isInFrobeniusNeighborhood
        (ifQipmWitnessMu_pos 0) (by norm_num),
      by dsimp [Xpos, Sconst]; exact htr_mu (ifQipmWitnessMu 0),
      fun k ↦ isIfQipmStep_iff.mpr ⟨?_, ?_⟩⟩
    · intro hle
      have hle' : 2 * ifQipmWitnessMu k ≤ 1 / 2 := by simpa using hle
      have hμ_eq : ifQipmWitnessMu (k + 1) = ifQipmWitnessMu k := by
        simp only [ifQipmWitnessMu]; split_ifs with hc
        · rfl
        · exact absurd hle' hc
      exact ⟨by dsimp [Xpos]; rw [hμ_eq], rfl, rfl, hμ_eq⟩
    · intro hgt
      have hgt' : ¬ (2 * ifQipmWitnessMu k ≤ 1 / 2) := by simpa using not_le.mpr hgt
      obtain ⟨lam, ΔX, rc, hoss, hX_eq, _⟩ := hstep_builder k hgt'
      exact ⟨lam, 0, ΔX, 0, rc, hoss, hX_eq, by simp [yconst], by simp [Sconst],
        by dsimp [Xpos, Sconst]; exact htr_mu (ifQipmWitnessMu (k + 1)),
        (hcp _ (ifQipmWitnessMu_pos _)).isInFrobeniusNeighborhood (ifQipmWitnessMu_pos _)
          (by norm_num)⟩
  refine ⟨⟨A, b, C, d, Q₂, Xpos, Sconst, yconst, ifQipmWitnessMu,
      by dsimp [Xpos, Sconst, ifQipmWitnessMu]; rw [htr_mu 1]; norm_num,
      hX1_ne, hrun_pos, ⟨lam0, 0, ΔX0, 0, rc0, hoss0, hX1_eq, hrc0_ne⟩⟩,
    ⟨A, b, C, d, Q₂, Sconst, Sconst, yconst, fun _ ↦ 1,
      by simpa [Sconst, yconst] using
        (hcp 1 zero_lt_one).isInFrobeniusNeighborhood zero_lt_one (by norm_num),
      fun hbad ↦ ?_⟩⟩
  have hconv := ifQipm_converges (n := 2) (by norm_num : (0 : ℝ) < 1 / 2) hbad
    (le_refl (ifQipmIterBound 2 (1 / 5) (1 / 50) 1 (1 / 2)))
  dsimp [Sconst] at hconv; norm_num [trace_one] at hconv

end NonVacuityWitnesses

/-! ### 3. Exact `Fin 4` Counterexamples to Literal Theorem 4 -/

section Theorem4Counterexamples

private def fin4ConstraintA : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun _ ↦ diagonal ![1, -1, 0, 0]

private lemma fin4ConstraintA_isSymm (i : Fin 1) : (fin4ConstraintA i).IsSymm :=
  diagonal_transpose _

private lemma fin4ConstraintA_linearIndependent : LinearIndependent ℝ fin4ConstraintA := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  fin_cases i
  have h0 := congrFun (congrFun hc 0) 0
  simpa [fin4ConstraintA] using h0

private lemma fin4_isInFrobeniusNeighborhood_one {γ : ℝ} (hγ : 0 < γ) :
    IsInFrobeniusNeighborhood fin4ConstraintA 0 1 γ 1 0 1 := by
  refine isInFrobeniusNeighborhood_iff.mpr
    ⟨isSdoPrimalInterior_iff.mpr ⟨PosDef.one, fun i ↦ by
      fin_cases i; simp [fin4ConstraintA, trace, Fin.sum_univ_four]⟩,
    isSdoDualInterior_iff.mpr ⟨by simp, PosDef.one⟩, 1, zero_lt_one,
    by simp [trace_one, Fintype.card_fin],
    by rw [sdoCentralityMatrix_def, Matrix.mul_one, CFC.sqrt_one, Matrix.one_mul, one_smul,
      sub_self, matrixFrobNorm_zero]; positivity⟩

private lemma fin4_inexactOssStep_of_diag {k : Type*} [Fintype k]
    {Q₂ : Matrix (UpperTriIdx 4) k ℝ} (hQ₂ : IsSdoNullspaceBasis fin4ConstraintA Q₂)
    {σ β : ℝ} {d_rc : Fin 4 → ℝ} (hnorm : matrixFrobNorm (diagonal d_rc) ≤ β)
    (htr : (fin4ConstraintA 0 * ((σ - 1) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
      diagonal d_rc)).trace = 0) :
    ∃ lam : k → ℝ,
      IsInexactOssStep fin4ConstraintA Q₂ (sdpNtScalingG 1 1) 1 1 σ 1 β lam 0
        ((σ - 1) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + diagonal d_rc) 0 (diagonal d_rc) := by
  set ΔX : Matrix (Fin 4) (Fin 4) ℝ := (σ - 1) • 1 + diagonal d_rc
  have hΔX_symm : ΔX.IsSymm := (isSymm_one.smul _).add (diagonal_transpose d_rc)
  have hnull : sdoConstraintMatrix fin4ConstraintA *ᵥ ΔX.svec = 0 := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [sdoConstraintMatrix_mulVec_svec 0 (fin4ConstraintA_isSymm 0) hΔX_symm, Pi.zero_apply, htr]
  obtain ⟨lam, hlam⟩ := (isSdoNullspaceBasis_iff.mp hQ₂).2.2 ΔX.svec hnull
  refine ⟨lam, isInexactOssStep_iff.mpr ⟨diagonal_transpose d_rc, by simpa using hnorm, ?_, ?_,
    by simp⟩⟩
  · rw [sdpNtScalingG_one_one, hlam, mulVec_zero, mulVec_zero, sub_zero,
      ← add_zero (ossMatrixE 1 1 *ᵥ ΔX.svec), ← mulVec_zero (ossMatrixF 1 1), ← svec_zero,
      ossMatrixE_mulVec_add_ossMatrixF_mulVec 1 isSymm_one isSymm_one hΔX_symm isSymm_zero,
      Matrix.mul_zero, zero_add, Matrix.mul_one, zhangTransform_one_of_isSymm hΔX_symm,
      ossRhs_def, Matrix.mul_one, zhangTransform_one_of_isSymm isSymm_one, mul_one]
    congr 1; ext i j
    simp only [ΔX, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  · rw [hlam, svecInv_svec hΔX_symm]

private lemma isLiteralThm4Params_fin4_of_bounds {δ β : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h2 : β ^ 2 ≤ ((1 / 20 : ℝ) ^ 2 + δ ^ 2) / (1 - 1 / 20))
    (h3 : β ≤ 1 - (1 / 20 : ℝ) / 2 -
      21.7 * ((1 / 20 : ℝ) ^ 2 + δ ^ 2) / (3 * (1 - δ / 2) * (1 / 20) * (1 - 1 / 20))) :
    IsLiteralThm4Params 4 (1 / 20) δ β := by
  have hrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hrt2_lt2 : Real.sqrt 2 < 2 := by
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      _ = 2 := Real.sqrt_sq zero_le_two
  refine isLiteralThm4Params_iff.mpr
    ⟨by norm_num, by norm_num, hδ0, hδ1, hβ0, hβ1, ?_, ?_, ?_⟩
  · have hlt : 2 * Real.sqrt 2 * (1 / 20 : ℝ) / (1 - 1 / 20) < 1 := by
      rw [div_lt_one (by norm_num)]; linarith
    exact hlt.le
  · simp only [Nat.cast_ofNat]; rw [hrt4]
    have hσ_nn : 0 ≤ 1 - δ / 2 := by linarith
    have hσ_le1 : 1 - δ / 2 ≤ 1 := by linarith
    have hmul : β * (1 - δ / 2) ≤ β := mul_le_of_le_one_right hβ0.le hσ_le1
    have hsq : (β * (1 - δ / 2)) ^ 2 ≤
        ((1 / 20 : ℝ) ^ 2 + (1 - (1 - δ / 2)) ^ 2 * 4) / (1 - 1 / 20) := by
      have h1 : (β * (1 - δ / 2)) ^ 2 ≤ β ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hβ0.le hσ_nn) hmul 2
      have h2' : ((1 / 20 : ℝ) ^ 2 + (1 - (1 - δ / 2)) ^ 2 * 4) / (1 - 1 / 20) =
          ((1 / 20 : ℝ) ^ 2 + δ ^ 2) / (1 - 1 / 20) := by ring
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  · simp only [Nat.cast_ofNat]; rw [hrt4]
    have hσ_pos : 0 < 1 - δ / 2 := by linarith
    have hnum_nn : 0 ≤ 21.7 * ((1 / 20 : ℝ) ^ 2 + δ ^ 2) := by positivity
    have hden_pos : 0 < 3 * (1 - δ / 2) * (1 / 20 : ℝ) * (1 - 1 / 20) := by positivity
    have hden_le : 3 * (1 - δ / 2) * (1 / 20 : ℝ) * (1 - 1 / 20) ≤
        (2 + Real.sqrt 2) * (1 - δ / 2) * (1 / 20 : ℝ) * (1 - 1 / 20) := by
      have : (3 : ℝ) ≤ 2 + Real.sqrt 2 := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right this hσ_pos.le) (by norm_num)) (by norm_num)
    have hfrac : 21.7 * ((1 / 20 : ℝ) ^ 2 + δ ^ 2) /
        ((2 + Real.sqrt 2) * (1 - δ / 2) * (1 / 20 : ℝ) * (1 - 1 / 20)) ≤
        21.7 * ((1 / 20 : ℝ) ^ 2 + δ ^ 2) /
          (3 * (1 - δ / 2) * (1 / 20 : ℝ) * (1 - 1 / 20)) :=
      div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
    linarith

private lemma fin4_literalStep_setup (δ β : ℝ) {d_rc : Fin 4 → ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hnorm : matrixFrobNorm (diagonal d_rc) ≤ β) (hd01 : d_rc 0 = d_rc 1)
    (h2 : β ^ 2 ≤ ((1 / 20 : ℝ) ^ 2 + δ ^ 2) / (1 - 1 / 20))
    (h3 : β ≤ 1 - (1 / 20 : ℝ) / 2 -
      21.7 * ((1 / 20 : ℝ) ^ 2 + δ ^ 2) / (3 * (1 - δ / 2) * (1 / 20) * (1 - 1 / 20))) :
    ∃ (d : ℕ) (Q₂ : Matrix (UpperTriIdx 4) (Fin d) ℝ) (lam : Fin d → ℝ),
      Q₂ᵀ * Q₂ = 1 ∧ IsSdoNullspaceBasis fin4ConstraintA Q₂ ∧
      IsLiteralThm4Params 4 (1 / 20) δ β ∧
      IsInFrobeniusNeighborhood fin4ConstraintA 0 1 (1 / 20) 1 0 1 ∧
      IsInexactOssStep fin4ConstraintA Q₂ (sdpNtScalingG 1 1) 1 1
        (1 - δ / Real.sqrt 4) (((1 : Matrix (Fin 4) (Fin 4) ℝ) * 1).trace / 4) β lam 0
        ((1 - δ / Real.sqrt 4 - 1) • 1 + diagonal d_rc) 0 (diagonal d_rc) := by
  obtain ⟨d, Q₂, hQ₂_orth, hQ₂⟩ := exists_orthonormal_isSdoNullspaceBasis fin4ConstraintA
  have htr : (fin4ConstraintA 0 * ((1 - δ / Real.sqrt 4 - 1) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
      diagonal d_rc)).trace = 0 := by
    simp [fin4ConstraintA, trace, Fin.sum_univ_four, hd01]
  obtain ⟨lam, hoss⟩ := fin4_inexactOssStep_of_diag hQ₂ hnorm htr
  have htr_1 : ((1 : Matrix (Fin 4) (Fin 4) ℝ) * 1).trace / 4 = 1 := by
    simp [trace_one, Fintype.card_fin]
  have hoss' : IsInexactOssStep fin4ConstraintA Q₂ (sdpNtScalingG 1 1) 1 1
      (1 - δ / Real.sqrt 4) (((1 : Matrix (Fin 4) (Fin 4) ℝ) * 1).trace / 4) β lam 0
      ((1 - δ / Real.sqrt 4 - 1) • 1 + diagonal d_rc) 0 (diagonal d_rc) := by
    rwa [htr_1]
  exact ⟨d, Q₂, lam, hQ₂_orth, hQ₂,
    isLiteralThm4Params_fin4_of_bounds hδ0 hδ1 hβ0 hβ1 h2 h3,
    fin4_isInFrobeniusNeighborhood_one (by norm_num), hoss'⟩

/-- **Counterexample 1 to literal Theorem 4 (`sn-article.tex`, lines 867–879)**:
even when all three line-870 inequalities `IsLiteralThm4Params 4 (1/20) (1/20) (1/25)` and `β < δ`
hold on a strictly feasible `Fin 4` central-path point with NT scaling `P = sdpNtScalingG 1 1`,
an inexact OSS step with `rc = (1 / 50) • 1` (`rc.trace = 2 / 25 ≠ 0`) violates literal `(b)`:
`((X + ΔX) * (S + ΔS)).trace = 199 / 50 ≠ 39 / 10 = (1 - δ / √4) * (X * S).trace`. -/
theorem exists_literal_thm4_gap_ne_fin_four :
    ∃ (A : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
      (d : ℕ) (Q₂ : Matrix (UpperTriIdx 4) (Fin d) ℝ)
      (γ δ β : ℝ) (X S : Matrix (Fin 4) (Fin 4) ℝ) (y : Fin 1 → ℝ)
      (lam : Fin d → ℝ) (Δy : Fin 1 → ℝ) (ΔX ΔS rc : Matrix (Fin 4) (Fin 4) ℝ),
      (∀ i, (A i).IsSymm) ∧ LinearIndependent ℝ A ∧
      Q₂ᵀ * Q₂ = 1 ∧ IsSdoNullspaceBasis A Q₂ ∧
      IsLiteralThm4Params 4 γ δ β ∧ β < δ ∧
      IsInFrobeniusNeighborhood A b C γ X y S ∧
      IsInexactOssStep A Q₂ (sdpNtScalingG X S) X S
        (1 - δ / Real.sqrt 4) ((X * S).trace / 4) β lam Δy ΔX ΔS rc ∧
      ((X + ΔX) * (S + ΔS)).trace ≠ (1 - δ / Real.sqrt 4) * (X * S).trace := by
  let σ : ℝ := 1 - (1 / 20 : ℝ) / Real.sqrt 4
  let d_rc : Fin 4 → ℝ := fun _ ↦ 1 / 50
  have hnorm : matrixFrobNorm (diagonal d_rc) ≤ 1 / 25 := by
    rw [matrixFrobNorm_diagonal,
      show (∑ _i : Fin 4, d_rc _i ^ 2) = (1 / 25 : ℝ) ^ 2 by simp [d_rc]; norm_num,
      Real.sqrt_sq (by norm_num)]
  obtain ⟨d, Q₂, lam, hQ₂_orth, hQ₂, hparams, hNF, hoss⟩ := fin4_literalStep_setup
    (1 / 20) (1 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hnorm rfl
    (by norm_num) (by norm_num)
  have hne : ((1 + ((σ - 1) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + diagonal d_rc)) * (1 + 0)).trace ≠
      σ * ((1 : Matrix (Fin 4) (Fin 4) ℝ) * 1).trace := by
    have hrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hσ_eq : σ = 39 / 40 := by dsimp [σ]; rw [hrt4]; norm_num
    rw [add_zero, Matrix.mul_one, trace_add, trace_add, trace_smul, trace_one, trace_diagonal,
      Fintype.card_fin, hσ_eq]
    simp [d_rc]; norm_num
  exact ⟨fin4ConstraintA, 0, 1, d, Q₂, 1 / 20, 1 / 20, 1 / 25, 1, 1, 0, lam, 0,
    (σ - 1) • 1 + diagonal d_rc, 0, diagonal d_rc, fin4ConstraintA_isSymm,
    fin4ConstraintA_linearIndependent, hQ₂_orth, hQ₂, hparams, by norm_num, hNF, hoss, hne⟩

/-- **Counterexample 2 to literal Theorem 4 (`sn-article.tex`, lines 867–879)**:
because line 870 permits `β > δ` (e.g. `γ = 1/20, δ = 1/40, β = 1/20`), the duality gap can
strictly increase along an inexact OSS step (`81 / 20 > 4`). -/
theorem exists_literal_thm4_gap_increases_fin_four :
    ∃ (A : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
      (d : ℕ) (Q₂ : Matrix (UpperTriIdx 4) (Fin d) ℝ)
      (γ δ β : ℝ) (X S : Matrix (Fin 4) (Fin 4) ℝ) (y : Fin 1 → ℝ)
      (lam : Fin d → ℝ) (Δy : Fin 1 → ℝ) (ΔX ΔS rc : Matrix (Fin 4) (Fin 4) ℝ),
      (∀ i, (A i).IsSymm) ∧ LinearIndependent ℝ A ∧
      Q₂ᵀ * Q₂ = 1 ∧ IsSdoNullspaceBasis A Q₂ ∧
      IsLiteralThm4Params 4 γ δ β ∧ δ < β ∧
      IsInFrobeniusNeighborhood A b C γ X y S ∧
      IsInexactOssStep A Q₂ (sdpNtScalingG X S) X S
        (1 - δ / Real.sqrt 4) ((X * S).trace / 4) β lam Δy ΔX ΔS rc ∧
      (X * S).trace < ((X + ΔX) * (S + ΔS)).trace := by
  let σ : ℝ := 1 - (1 / 40 : ℝ) / Real.sqrt 4
  let d_rc : Fin 4 → ℝ := fun _ ↦ 1 / 40
  have hnorm : matrixFrobNorm (diagonal d_rc) ≤ 1 / 20 := by
    rw [matrixFrobNorm_diagonal,
      show (∑ _i : Fin 4, d_rc _i ^ 2) = (1 / 20 : ℝ) ^ 2 by simp [d_rc]; norm_num,
      Real.sqrt_sq (by norm_num)]
  obtain ⟨d, Q₂, lam, hQ₂_orth, hQ₂, hparams, hNF, hoss⟩ := fin4_literalStep_setup
    (1 / 40) (1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hnorm rfl
    (by norm_num) (by norm_num)
  have hinc : ((1 : Matrix (Fin 4) (Fin 4) ℝ) * 1).trace <
      ((1 + ((σ - 1) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + diagonal d_rc)) * (1 + 0)).trace := by
    have hrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hσ_eq : σ = 79 / 80 := by dsimp [σ]; rw [hrt4]; norm_num
    rw [add_zero, Matrix.mul_one, Matrix.mul_one, trace_add, trace_add, trace_smul, trace_one,
      trace_diagonal, Fintype.card_fin, hσ_eq]
    simp [d_rc]; norm_num
  exact ⟨fin4ConstraintA, 0, 1, d, Q₂, 1 / 20, 1 / 40, 1 / 20, 1, 1, 0, lam, 0,
    (σ - 1) • 1 + diagonal d_rc, 0, diagonal d_rc, fin4ConstraintA_isSymm,
    fin4ConstraintA_linearIndependent, hQ₂_orth, hQ₂, hparams, by norm_num, hNF, hoss, hinc⟩

/-- **Counterexample 3 to literal Theorem 4 (`sn-article.tex`, lines 867–879)**:
for `γ = 1/20, δ = 1/20, β = 7/100`, all three inequalities of line 870 hold and a traceless
residual `rc = (7/200) • diagonal ![1, 1, -1, -1]` preserves the exact gap `(b)`, yet the step
exits `IsInFrobeniusNeighborhood` (`‖sdoCentralityMatrix‖_F / μ₁ = 14 / 195 > 1 / 20 = γ`). -/
theorem exists_literal_thm4_neighborhood_exit_fin_four :
    ∃ (A : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
      (d : ℕ) (Q₂ : Matrix (UpperTriIdx 4) (Fin d) ℝ)
      (γ δ β : ℝ) (X S : Matrix (Fin 4) (Fin 4) ℝ) (y : Fin 1 → ℝ)
      (lam : Fin d → ℝ) (Δy : Fin 1 → ℝ) (ΔX ΔS rc : Matrix (Fin 4) (Fin 4) ℝ),
      (∀ i, (A i).IsSymm) ∧ LinearIndependent ℝ A ∧
      Q₂ᵀ * Q₂ = 1 ∧ IsSdoNullspaceBasis A Q₂ ∧
      IsLiteralThm4Params 4 γ δ β ∧
      IsInFrobeniusNeighborhood A b C γ X y S ∧
      IsInexactOssStep A Q₂ (sdpNtScalingG X S) X S
        (1 - δ / Real.sqrt 4) ((X * S).trace / 4) β lam Δy ΔX ΔS rc ∧
      ((X + ΔX) * (S + ΔS)).trace = (1 - δ / Real.sqrt 4) * (X * S).trace ∧
      ¬ IsInFrobeniusNeighborhood A b C γ (X + ΔX) (y + Δy) (S + ΔS) := by
  let σ : ℝ := 1 - (1 / 20 : ℝ) / Real.sqrt 4
  let d_rc : Fin 4 → ℝ := ![7 / 200, 7 / 200, -(7 / 200), -(7 / 200)]
  have hsum_rc : (∑ i : Fin 4, d_rc i ^ 2) = (7 / 100 : ℝ) ^ 2 := by
    simp [Fin.sum_univ_four, d_rc]; norm_num
  have hnorm : matrixFrobNorm (diagonal d_rc) ≤ 7 / 100 := by
    rw [matrixFrobNorm_diagonal, hsum_rc, Real.sqrt_sq (by norm_num)]
  obtain ⟨d, Q₂, lam, hQ₂_orth, hQ₂, hparams, hNF, hoss⟩ := fin4_literalStep_setup
    (1 / 20) (7 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hnorm
    (by simp [d_rc]) (by norm_num) (by norm_num)
  have hrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hσ_eq : σ = 39 / 40 := by dsimp [σ]; rw [hrt4]; norm_num
  have hX1_diag : (1 : Matrix (Fin 4) (Fin 4) ℝ) + ((σ - 1) • 1 + diagonal d_rc) =
      diagonal ![101 / 100, 101 / 100, 47 / 50, 47 / 50] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hσ_eq, d_rc] <;> norm_num
  have hX1_pd : ((1 : Matrix (Fin 4) (Fin 4) ℝ) + ((σ - 1) • 1 + diagonal d_rc)).PosDef := by
    rw [hX1_diag, posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hgap : ((1 + ((σ - 1) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + diagonal d_rc)) * (1 + 0)).trace =
      σ * ((1 : Matrix (Fin 4) (Fin 4) ℝ) * 1).trace := by
    rw [add_zero, Matrix.mul_one, hX1_diag, trace_diagonal, Matrix.mul_one, trace_one,
      Fintype.card_fin, hσ_eq]
    simp [Fin.sum_univ_four]; norm_num
  have hexit : ¬ IsInFrobeniusNeighborhood fin4ConstraintA 0 1 (1 / 20)
      (1 + ((σ - 1) • 1 + diagonal d_rc)) (0 + 0) (1 + 0) := by
    intro hNF1
    rcases isInFrobeniusNeighborhood_iff.mp hNF1 with ⟨_, _, μ', _, hμ'_eq, hcent'⟩
    have hμ'_val : μ' = 39 / 40 := by
      rw [hgap, Matrix.mul_one, trace_one, Fintype.card_fin, hσ_eq] at hμ'_eq
      linarith
    have hcent_eq : sdoCentralityMatrix (1 + ((σ - 1) • 1 + diagonal d_rc)) (1 + 0) μ' =
        diagonal d_rc := by
      rw [add_zero, sdoCentralityMatrix_def, Matrix.mul_one,
        CFC.sqrt_mul_sqrt_self _ hX1_pd.posSemidef.nonneg, hμ'_val, hX1_diag]
      ext i j; fin_cases i <;> fin_cases j <;> simp [d_rc] <;> norm_num
    rw [hcent_eq, matrixFrobNorm_diagonal, hμ'_val, hsum_rc, Real.sqrt_sq (by norm_num)] at hcent'
    norm_num at hcent'
  exact ⟨fin4ConstraintA, 0, 1, d, Q₂, 1 / 20, 1 / 20, 7 / 100, 1, 1, 0, lam, 0,
    (σ - 1) • 1 + diagonal d_rc, 0, diagonal d_rc, fin4ConstraintA_isSymm,
    fin4ConstraintA_linearIndependent, hQ₂_orth, hQ₂, hparams, hNF, hoss, hgap, hexit⟩

end Theorem4Counterexamples

end Papers.arxiv_2312_11253
