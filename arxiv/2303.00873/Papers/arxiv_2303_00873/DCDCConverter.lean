module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Ramadan, Robert R. Bitmead, Ke
   Huang, "State estimation for control: an approach for output-feedback stochastic MPC",
   arXiv:2303.00873 (v1), https://arxiv.org/abs/2303.00873. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00873.ChanceConstraints
public import Papers.arxiv_2303_00873.LinearQuadratic

/-!
# DC-DC Converter Benchmark (Section 6, Example 3)

This module formalizes the linear-quadratic polyhedral MPC benchmark for the DC-DC converter from
Section 6, Example 3 of Ramadan, Bitmead, and Huang (`arXiv:2303.00873v1`), verifying positivity
of the weighting matrices, the exact one-step-ahead tightened covariance, non-vacuity of the
polyhedral QP feasible set `qpPolyhedralFeasible`, and the rounded numerical values reported for
$\mathcal{A}_1$ and $\mathcal{A}_2$.

## Main declarations

- `Papers.«arxiv-2303.00873».dcdcF`, `Papers.«arxiv-2303.00873».dcdcG`,
  `Papers.«arxiv-2303.00873».dcdcSigmaW`, `Papers.«arxiv-2303.00873».dcdcSigma0`,
  `Papers.«arxiv-2303.00873».dcdcXHat0`, `Papers.«arxiv-2303.00873».dcdcT`,
  `Papers.«arxiv-2303.00873».dcdcXBar`, `Papers.«arxiv-2303.00873».dcdcQ`,
  `Papers.«arxiv-2303.00873».dcdcR`, `Papers.«arxiv-2303.00873».dcdcK`: benchmark parameters.
- `Papers.«arxiv-2303.00873».dcdc_Q_posSemidef`, `Papers.«arxiv-2303.00873».dcdc_R_posDef`:
  positive (semi)definiteness of the LQR weights $Q = \mathrm{diag}(1, 10)$ and $R = [10]$.
- `Papers.«arxiv-2303.00873».dcdc_oneStepCovOpenLoop_zero_zero`: exact $(0,0)$ entry of
  $T \Sigma''_1 T^T$.
- `Papers.«arxiv-2303.00873».dcdc_qp_feasible_witness`: feasibility witness $x'_0 = (1/2, 0)^T$
  for `qpPolyhedralFeasible` at horizon $N = 8$ and tolerance $\epsilon = 0.1$.
- `Papers.«arxiv-2303.00873».dcdc_A1_approx`, `Papers.«arxiv-2303.00873».dcdc_A2_approx`:
  numerical agreement of `quadCostMatrixA1` and `quadCostMatrixA2` with the paper's matrices.

## Source correspondence

- `SE4MPC.tex`, `\label{Section:examples}` Example 3
  (lines 671–733): all declarations in this module.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2303_00873

section DCDCConverterExample

/-- DC-DC converter state matrix
$F = \begin{bmatrix} 1 & 0.0075 \\ -0.143 & 0.996 \end{bmatrix}$. -/
noncomputable def dcdcF : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, (75 / 10000 : ℝ)], ![(-143 / 1000 : ℝ), (996 / 1000 : ℝ)]]

/-- DC-DC converter input matrix $G = \begin{bmatrix} 4.798 \\ 0.115 \end{bmatrix}$. -/
noncomputable def dcdcG : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![(4798 / 1000 : ℝ)], ![(115 / 1000 : ℝ)]]

/-- DC-DC converter process noise covariance $\Sigma_w = 0.1 I_2$. -/
noncomputable def dcdcSigmaW : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- DC-DC converter initial state covariance $\Sigma_0 = 0.1 I_2$. -/
noncomputable def dcdcSigma0 : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- DC-DC converter initial conditional mean $\hat{x}_0 = (0.6455, 1.3751)^T$. -/
noncomputable def dcdcXHat0 : Fin 2 → ℝ :=
  ![(6455 / 10000 : ℝ), (13751 / 10000 : ℝ)]

/-- DC-DC converter polyhedral state constraint row $T = (1, 0)$. -/
def dcdcT : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![1, 0]]

/-- DC-DC converter polyhedral state bound $\bar{x} = (2)$. -/
def dcdcXBar : Fin 1 → ℝ :=
  ![2]

/-- DC-DC converter LQR state weighting matrix $Q = \mathrm{diag}(1, 10)$. -/
def dcdcQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 10]]

/-- DC-DC converter LQR input weighting matrix $R = [10]$. -/
def dcdcR : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![10]]

/-- DC-DC converter nominal LQR feedback gain $K = [-0.2409, 0.3930]$. -/
noncomputable def dcdcK : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![(-2409 / 10000 : ℝ), (3930 / 10000 : ℝ)]]

/-- Positive semidefiniteness of `dcdcQ = diag(1, 10)`. -/
theorem dcdc_Q_posSemidef : dcdcQ.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [dcdcQ]
  · simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec, dcdcQ]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Positive definiteness of `dcdcR = [10]`. -/
theorem dcdc_R_posDef : dcdcR.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i
    fin_cases j
    simp [dcdcR]
  · have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      exact h0
    simp [dotProduct, Matrix.mulVec, dcdcR]
    nlinarith [mul_self_pos.mpr hx0]

/-- Exact $(0, 0)$ entry of the one-step-ahead covariance $\Sigma''_1 = F \Sigma_0 F^T + \Sigma_w$
for the DC-DC converter benchmark: $(T \Sigma''_1 T^T)_{0,0} = 0.200005625 > 0$. -/
theorem dcdc_oneStepCovOpenLoop_zero_zero :
    (dcdcT * covOpenLoopState dcdcF dcdcG dcdcK dcdcSigma0 dcdcSigmaW 1 * dcdcTᵀ) 0 0 =
      200005625 / 1000000000 := by
  rw [covOpenLoopState_one]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two, smul_eq_mul,
    dcdcT, dcdcF, dcdcSigma0, dcdcSigmaW]
  norm_num

private noncomputable def dcdcMul2 (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![A 0 0 * B 0 0 + A 0 1 * B 1 0, A 0 0 * B 0 1 + A 0 1 * B 1 1],
      ![A 1 0 * B 0 0 + A 1 1 * B 1 0, A 1 0 * B 0 1 + A 1 1 * B 1 1]]

private lemma dcdc_mul_eq_dcdcMul2 (A B : Matrix (Fin 2) (Fin 2) ℝ) : A * B = dcdcMul2 A B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dcdcMul2, Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def dcdcFPow : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 => dcdcMul2 (dcdcFPow k) dcdcF

private lemma dcdcFPow_zero : dcdcFPow 0 = 1 := rfl
private lemma dcdcFPow_one : dcdcFPow 1 = dcdcMul2 (dcdcFPow 0) dcdcF := rfl
private lemma dcdcFPow_two : dcdcFPow 2 = dcdcMul2 (dcdcFPow 1) dcdcF := rfl
private lemma dcdcFPow_three : dcdcFPow 3 = dcdcMul2 (dcdcFPow 2) dcdcF := rfl
private lemma dcdcFPow_four : dcdcFPow 4 = dcdcMul2 (dcdcFPow 3) dcdcF := rfl
private lemma dcdcFPow_five : dcdcFPow 5 = dcdcMul2 (dcdcFPow 4) dcdcF := rfl
private lemma dcdcFPow_six : dcdcFPow 6 = dcdcMul2 (dcdcFPow 5) dcdcF := rfl
private lemma dcdcFPow_seven : dcdcFPow 7 = dcdcMul2 (dcdcFPow 6) dcdcF := rfl
private lemma dcdcFPow_eight : dcdcFPow 8 = dcdcMul2 (dcdcFPow 7) dcdcF := rfl

private lemma dcdcF_pow_eq (k : ℕ) : dcdcF ^ k = dcdcFPow k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, dcdc_mul_eq_dcdcMul2, dcdcFPow]

private noncomputable def dcdcFK : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![(-779191 / 5000000 : ℝ), (946557 / 500000 : ℝ)],
      ![(-341407 / 2000000 : ℝ), (208239 / 200000 : ℝ)]]

private lemma dcdc_closedLoopMatrix_eq : closedLoopMatrix dcdcF dcdcG dcdcK = dcdcFK := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dcdcFK, dcdcF, dcdcG, dcdcK] <;>
    norm_num

private noncomputable def dcdcFKPow : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 => dcdcMul2 (dcdcFKPow k) dcdcFK

private lemma dcdcFKPow_zero : dcdcFKPow 0 = 1 := rfl
private lemma dcdcFKPow_one : dcdcFKPow 1 = dcdcMul2 (dcdcFKPow 0) dcdcFK := rfl
private lemma dcdcFKPow_two : dcdcFKPow 2 = dcdcMul2 (dcdcFKPow 1) dcdcFK := rfl
private lemma dcdcFKPow_three : dcdcFKPow 3 = dcdcMul2 (dcdcFKPow 2) dcdcFK := rfl
private lemma dcdcFKPow_four : dcdcFKPow 4 = dcdcMul2 (dcdcFKPow 3) dcdcFK := rfl
private lemma dcdcFKPow_five : dcdcFKPow 5 = dcdcMul2 (dcdcFKPow 4) dcdcFK := rfl
private lemma dcdcFKPow_six : dcdcFKPow 6 = dcdcMul2 (dcdcFKPow 5) dcdcFK := rfl
private lemma dcdcFKPow_seven : dcdcFKPow 7 = dcdcMul2 (dcdcFKPow 6) dcdcFK := rfl

private lemma dcdcFK_pow_eq (k : ℕ) : (closedLoopMatrix dcdcF dcdcG dcdcK) ^ k = dcdcFKPow k := by
  rw [dcdc_closedLoopMatrix_eq]
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, dcdc_mul_eq_dcdcMul2, dcdcFKPow]

private noncomputable def dcdcGK : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![(-5779191 / 5000000 : ℝ), (1885614 / 1000000 : ℝ)],
      ![(-277035 / 10000000 : ℝ), (451950 / 10000000 : ℝ)]]

private lemma dcdc_GK_eq : dcdcG * dcdcK = dcdcGK := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dcdcGK, dcdcG, dcdcK] <;> norm_num

private noncomputable def dcdcPsi : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 0
  | k + 1 => dcdcMul2 dcdcF (dcdcPsi k) + dcdcMul2 dcdcGK (dcdcFKPow k)

private lemma dcdcPsi_zero : dcdcPsi 0 = 0 := rfl
private lemma dcdcPsi_one :
    dcdcPsi 1 = dcdcMul2 dcdcF (dcdcPsi 0) + dcdcMul2 dcdcGK (dcdcFKPow 0) := rfl
private lemma dcdcPsi_two :
    dcdcPsi 2 = dcdcMul2 dcdcF (dcdcPsi 1) + dcdcMul2 dcdcGK (dcdcFKPow 1) := rfl
private lemma dcdcPsi_three :
    dcdcPsi 3 = dcdcMul2 dcdcF (dcdcPsi 2) + dcdcMul2 dcdcGK (dcdcFKPow 2) := rfl
private lemma dcdcPsi_four :
    dcdcPsi 4 = dcdcMul2 dcdcF (dcdcPsi 3) + dcdcMul2 dcdcGK (dcdcFKPow 3) := rfl
private lemma dcdcPsi_five :
    dcdcPsi 5 = dcdcMul2 dcdcF (dcdcPsi 4) + dcdcMul2 dcdcGK (dcdcFKPow 4) := rfl
private lemma dcdcPsi_six :
    dcdcPsi 6 = dcdcMul2 dcdcF (dcdcPsi 5) + dcdcMul2 dcdcGK (dcdcFKPow 5) := rfl
private lemma dcdcPsi_seven :
    dcdcPsi 7 = dcdcMul2 dcdcF (dcdcPsi 6) + dcdcMul2 dcdcGK (dcdcFKPow 6) := rfl
private lemma dcdcPsi_eight :
    dcdcPsi 8 = dcdcMul2 dcdcF (dcdcPsi 7) + dcdcMul2 dcdcGK (dcdcFKPow 7) := rfl

private lemma dcdc_psiMatrix_eq (k : ℕ) : psiMatrix dcdcF dcdcG dcdcK k = dcdcPsi k := by
  induction k with
  | zero => simp [dcdcPsi]
  | succ k ih =>
    rw [psiMatrix_succ, ih, dcdcFK_pow_eq, dcdc_GK_eq,
      dcdc_mul_eq_dcdcMul2, dcdc_mul_eq_dcdcMul2, dcdcPsi]

/-- **Non-vacuity of the tightened polyhedral QP constraints**:
with horizon $N = 8$, violation tolerance $\epsilon = 0.1$, and $t = 1$ row ($m = 0$ input rows),
the candidate state $x'_0 = (1/2, 0)^T$ belongs to `qpPolyhedralFeasible`. -/
theorem dcdc_qp_feasible_witness :
    qpPolyhedralFeasible dcdcF dcdcG dcdcK dcdcT dcdcXBar
      (0 : Matrix (Fin 0) (Fin 1) ℝ) (0 : Fin 0 → ℝ) (1 / 10 : ℝ) dcdcXHat0
      (covOpenLoopState dcdcF dcdcG dcdcK dcdcSigma0 dcdcSigmaW 1) dcdcSigmaW 8
      ![(1 / 2 : ℝ), 0] := by
  rw [qpPolyhedralFeasible_def]
  refine ⟨fun k hk j ↦ ?_, fun k _ j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  let x₀' : Fin 2 → ℝ := ![(1 / 2 : ℝ), 0]
  rcases j with ⟨_ | _, hj⟩
  · have hsqrt9 : Real.sqrt (((1 : ℝ) - (1 / 10 : ℝ)) / (1 / 10 : ℝ)) = 3 := by
      have h9 : (((1 : ℝ) - (1 / 10 : ℝ)) / (1 / 10 : ℝ)) = 3 ^ 2 := by norm_num
      rw [h9, Real.sqrt_sq (by norm_num)]
    have hsqrt_cov :
        Real.sqrt
            ((dcdcT * covOpenLoopState dcdcF dcdcG dcdcK dcdcSigma0 dcdcSigmaW 1 * dcdcTᵀ) 0 0) ≤
          45 / 100 := by
      rw [dcdc_oneStepCovOpenLoop_zero_zero, Real.sqrt_le_left (by norm_num)]
      norm_num
    have hmain :
        (dcdcT *ᵥ (psiMatrix dcdcF dcdcG dcdcK k *ᵥ x₀')) 0 +
          (dcdcT *ᵥ (dcdcF ^ k *ᵥ dcdcXHat0)) 0 ≤ 65 / 100 := by
      rw [dcdc_psiMatrix_eq, dcdcF_pow_eq]
      have hk_cases :
          k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
        simp only [Finset.mem_Icc] at hk
        omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [dcdcPsi_zero, dcdcPsi_one, dcdcPsi_two, dcdcPsi_three, dcdcPsi_four,
          dcdcPsi_five, dcdcPsi_six, dcdcPsi_seven, dcdcPsi_eight, dcdcFKPow_zero, dcdcFKPow_one,
          dcdcFKPow_two, dcdcFKPow_three, dcdcFKPow_four, dcdcFKPow_five, dcdcFKPow_six,
          dcdcFKPow_seven, dcdcFPow_zero, dcdcFPow_one, dcdcFPow_two, dcdcFPow_three,
          dcdcFPow_four, dcdcFPow_five, dcdcFPow_six, dcdcFPow_seven, dcdcFPow_eight, dcdcMul2,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
          Matrix.zero_apply, Matrix.of_apply, dcdcT, dcdcF, dcdcFK, dcdcGK, dcdcXHat0, x₀']
        norm_num
    have hidx : (⟨0, hj⟩ : Fin 1) = 0 := rfl
    have hbar : dcdcXBar 0 = 2 := by simp [dcdcXBar]
    simp only [hidx, Nat.cast_one]
    rw [hbar, hsqrt9]
    linarith
  · omega

/-- Entrywise agreement within $10^{-2}$ between `quadCostMatrixA1` for the DC-DC converter
benchmark ($N = 8$) and
$\begin{bmatrix} 47.23 & -43.76 \\ -43.76 & 45.51 \end{bmatrix}$. -/
theorem dcdc_A1_approx :
    let A1 := quadCostMatrixA1 dcdcF dcdcG dcdcK dcdcQ dcdcR dcdcQ 8
    |A1 0 0 - 4723 / 100| < 1 / 100 ∧
      |A1 0 1 - (-4376 / 100)| < 1 / 100 ∧
      |A1 1 0 - (-4376 / 100)| < 1 / 100 ∧
      |A1 1 1 - 4551 / 100| < 1 / 100 := by
  dsimp only
  simp only [quadCostMatrixA1_def, dcdc_psiMatrix_eq, dcdcFK_pow_eq, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  simp only [dcdcPsi_zero, dcdcPsi_one, dcdcPsi_two, dcdcPsi_three, dcdcPsi_four, dcdcPsi_five,
    dcdcPsi_six, dcdcPsi_seven, dcdcPsi_eight, dcdcFKPow_zero, dcdcFKPow_one, dcdcFKPow_two,
    dcdcFKPow_three, dcdcFKPow_four, dcdcFKPow_five, dcdcFKPow_six, dcdcFKPow_seven, dcdcMul2,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.mul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply, Matrix.of_apply,
    dcdcF, dcdcFK, dcdcGK, dcdcK, dcdcQ, dcdcR]
  norm_num

/-- Entrywise agreement within $10^{-2}$ between `quadCostMatrixA2` for the DC-DC converter
benchmark ($N = 8$) and
$\begin{bmatrix} -93.98 & 87.18 \\ 85.33 & -89.45 \end{bmatrix}$. -/
theorem dcdc_A2_approx :
    let A2 := quadCostMatrixA2 dcdcF dcdcG dcdcK dcdcQ dcdcQ 8
    |A2 0 0 - (-9398 / 100)| < 1 / 100 ∧
      |A2 0 1 - 8718 / 100| < 1 / 100 ∧
      |A2 1 0 - 8533 / 100| < 1 / 100 ∧
      |A2 1 1 - (-8945 / 100)| < 1 / 100 := by
  dsimp only
  simp only [quadCostMatrixA2_def, dcdc_psiMatrix_eq, dcdcF_pow_eq, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  simp only [dcdcPsi_zero, dcdcPsi_one, dcdcPsi_two, dcdcPsi_three, dcdcPsi_four, dcdcPsi_five,
    dcdcPsi_six, dcdcPsi_seven, dcdcPsi_eight, dcdcFKPow_zero, dcdcFKPow_one, dcdcFKPow_two,
    dcdcFKPow_three, dcdcFKPow_four, dcdcFKPow_five, dcdcFKPow_six, dcdcFKPow_seven,
    dcdcFPow_zero, dcdcFPow_one, dcdcFPow_two, dcdcFPow_three, dcdcFPow_four, dcdcFPow_five,
    dcdcFPow_six, dcdcFPow_seven, dcdcFPow_eight, dcdcMul2, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.zero_apply, Matrix.of_apply, smul_eq_mul, dcdcF, dcdcFK, dcdcGK, dcdcQ]
  norm_num

end DCDCConverterExample

end Papers.arxiv_2303_00873
