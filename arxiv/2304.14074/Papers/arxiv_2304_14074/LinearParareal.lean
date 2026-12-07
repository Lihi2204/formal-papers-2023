module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Garai, Bankim C. Mandal, "Linear
   and Nonlinear Parareal Methods for the Cahn-Hilliard Equation", arXiv:2304.14074,
   https://arxiv.org/abs/2304.14074v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.PararealContraction
public import Papers.arxiv_2304_14074.DiscreteCahnHilliard

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Parareal Methods for the 1D Cahn-Hilliard Equation

This module formalizes Section 3 (auxiliary amplification and Toeplitz matrix lemmas, the linear
Parareal algorithms `PA-I`, `PA-II`, and `PA-III`, and their stability and convergence estimates)
of Gobinda Garai and Bankim C. Mandal, "Linear and Nonlinear Parareal Methods for the Cahn-Hilliard
Equation" (`arXiv:2304.14074v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_14074.contra_lemma`,
  `Papers.arxiv_2304_14074.abs_gFun_div_pow_sub_lt_one`,
  `Papers.arxiv_2304_14074.contra_lemma2`,
  `Papers.arxiv_2304_14074.abs_gFun_step_pow_sub_lt_one`: spectral amplification interval
  bounds `g_i(y) ∈ (0, 1)` and fine-vs-coarse contraction difference bounds (`< 1`) in both the
  rescaled-frequency and fine-step-size forms.
* `Papers.arxiv_2304_14074.mat_inv`,
  `Papers.arxiv_2304_14074.mat_power`,
  `Papers.arxiv_2304_14074.mat_power_firstCol`,
  `Papers.arxiv_2304_14074.mat_row_sum`,
  `Papers.arxiv_2304_14074.mat_norm`: explicit inverse of the lower bidiagonal shift matrix,
  entrywise powers of the strictly lower-triangular geometric Toeplitz matrix, row-sum bounds, and
  $\ell^\infty$ operator-norm estimates.
* `Papers.arxiv_2304_14074.paICoarseOp`, `Papers.arxiv_2304_14074.paIFineOp`,
  `Papers.arxiv_2304_14074.paIExact`, `Papers.arxiv_2304_14074.paIIter`,
  `Papers.arxiv_2304_14074.paIError` (and their `paII` and `paIII` counterparts): coarse/fine
  linear propagators on `EuclideanSpace ℝ (Fin (Nx - 2))`, exact fine trajectories, discrete
  Parareal iterates, and error sequences for `PA-I`, `PA-II`, and `PA-III`.
* `Papers.arxiv_2304_14074.thm1_paI_stability`,
  `Papers.arxiv_2304_14074.thm2_paI_convergence`,
  `Papers.arxiv_2304_14074.thm3_paII_stability`,
  `Papers.arxiv_2304_14074.thm4_paII_convergence`,
  `Papers.arxiv_2304_14074.thm5_paIII_stability`,
  `Papers.arxiv_2304_14074.thm6_paIII_convergence`: growth stability bounds and superlinear
  / geometric convergence estimates for `PA-I`, `PA-II`, and `PA-III`.
* `Papers.arxiv_2304_14074.paI_intended_domain_witness`: concrete intended-domain witness
  verifying joint hypothesis satisfiability, strict positivity and sub-unit contraction factors,
  nonzero initial error, and exact finite-step termination at `k = N`.

## Source correspondence

* `Parareal_for_CH.tex` (`arXiv:2304.14074v1`, Section 3, `Parareal_for_CH.tex:167–411`):
  * Lemma 3.1 (`Parareal_for_CH.tex:187–202`): `contra_lemma`
  * Lemma 3.2 (`Parareal_for_CH.tex:213–221`): `abs_gFun_div_pow_sub_lt_one`, `contra_lemma2`,
    `abs_gFun_step_pow_sub_lt_one`
  * Lemma 3.3 (`Parareal_for_CH.tex:226–246`): `mat_inv`
  * Lemma 3.4 (`Parareal_for_CH.tex:267–284`): `mat_power`, `mat_power_firstCol`
  * Lemma 3.5 (`Parareal_for_CH.tex:288–292`): `mat_row_sum`, `mat_norm`
  * Algorithms `PA-I`, `PA-II`, `PA-III`: `paICoarseOp`, `paIFineOp`, `paIExact`, `paIIter`,
    `paIError`, `paIICoarseOp`, `paIIFineOp`, `paIIExact`, `paIIIter`, `paIIError`,
    `paIIICoarseOp`, `paIIIFineOp`, `paIIIExact`, `paIIIIter`, `paIIIError`
  * Theorem 3.6 (`Parareal_for_CH.tex:296–298`): `thm1_paI_stability`
  * Theorem 3.7 (`Parareal_for_CH.tex:315–317`): `thm2_paI_convergence`, `paIError_eq_zero_of_le`
  * Theorem 3.8 (`Parareal_for_CH.tex:386–388`): `thm3_paII_stability`
  * Theorem 3.9 (`Parareal_for_CH.tex:392–394`): `thm4_paII_convergence`, `paIIError_eq_zero_of_le`
  * Theorem 3.10 (`Parareal_for_CH.tex:399–401`): `thm5_paIII_stability`
  * Theorem 3.11 (`Parareal_for_CH.tex:405–407`): `thm6_paIII_convergence`,
    `paIIIError_eq_zero_of_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_14074

/-! ### 1. Auxiliary Amplification Lemmas -/

section AuxAmplification

/-- Spectral amplification bounds: for `0 < ΔT`, `0 < ε`, and `0 < y`, every amplification factor
`gFun ΔT ε i y` lies strictly in `(0, 1)`. -/
theorem contra_lemma {ΔT ε y : ℝ} (hΔT : 0 < ΔT) (hε : 0 < ε) (hy : 0 < y) (i : ℕ) :
    0 < gFun ΔT ε i y ∧ gFun ΔT ε i y < 1 :=
  ⟨gFun_pos hΔT.le ε i hy.le, gFun_lt_one hΔT hε i hy⟩

/-- Absolute difference bound `|(gFun ΔT ε i (y / J)) ^ J - gFun ΔT ε k y| < 1` for `0 < ΔT`,
`0 < ε`, `0 < y`, `1 ≤ J`, and any `i, k : ℕ`. -/
theorem abs_gFun_div_pow_sub_lt_one {ΔT ε y : ℝ} (hΔT : 0 < ΔT) (hε : 0 < ε) (hy : 0 < y)
    {J : ℕ} (hJ : 1 ≤ J) (i k : ℕ) :
    |(gFun ΔT ε i (y / (J : ℝ))) ^ J - gFun ΔT ε k y| < 1 := by
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hyJ : 0 < y / (J : ℝ) := div_pos hy hJpos
  have hf := contra_lemma hΔT hε hyJ i
  have hc := contra_lemma hΔT hε hy k
  have hf_pow_pos : 0 < (gFun ΔT ε i (y / (J : ℝ))) ^ J := pow_pos hf.1 J
  have hf_pow_lt : (gFun ΔT ε i (y / (J : ℝ))) ^ J < 1 :=
    pow_lt_one₀ hf.1.le hf.2 (by omega)
  rw [abs_lt]
  constructor <;> linarith

/-- Contraction difference bounds for the rescaled frequency argument `y / J`: for `0 < ΔT`,
`0 < ε`, `0 < y`, and `2 ≤ J`, both `|(g_i(y / J)) ^ J - g_i(y)| < 1` (`i = 1, 2`) and
`|(g_2(y / J)) ^ J - g_1(y)| < 1` hold. -/
theorem contra_lemma2 {ΔT ε y : ℝ} (hΔT : 0 < ΔT) (hε : 0 < ε) (hy : 0 < y)
    {J : ℕ} (hJ : 2 ≤ J) :
    (|(gFun ΔT ε 1 (y / (J : ℝ))) ^ J - gFun ΔT ε 1 y| < 1 ∧
      |(gFun ΔT ε 2 (y / (J : ℝ))) ^ J - gFun ΔT ε 2 y| < 1) ∧
      |(gFun ΔT ε 2 (y / (J : ℝ))) ^ J - gFun ΔT ε 1 y| < 1 :=
  ⟨⟨abs_gFun_div_pow_sub_lt_one hΔT hε hy (by omega) 1 1,
    abs_gFun_div_pow_sub_lt_one hΔT hε hy (by omega) 2 2⟩,
    abs_gFun_div_pow_sub_lt_one hΔT hε hy (by omega) 2 1⟩

/-- Fine-step amplification difference bound
`|(gFun (ΔT / J) ε i y) ^ J - gFun ΔT ε k y| < 1` matching `fineAmplification` (`P_{J_i}`)
and `coarseAmplification` (`P_k`) for `0 < ΔT`, `0 < ε`, `0 < y`, and `1 ≤ J`. -/
theorem abs_gFun_step_pow_sub_lt_one {ΔT ε y : ℝ} (hΔT : 0 < ΔT) (hε : 0 < ε) (hy : 0 < y)
    {J : ℕ} (hJ : 1 ≤ J) (i k : ℕ) :
    |(gFun (ΔT / (J : ℝ)) ε i y) ^ J - gFun ΔT ε k y| < 1 := by
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hdt : 0 < ΔT / (J : ℝ) := div_pos hΔT hJpos
  have hf := contra_lemma hdt hε hy i
  have hc := contra_lemma hΔT hε hy k
  have hf_pow_pos : 0 < (gFun (ΔT / (J : ℝ)) ε i y) ^ J := pow_pos hf.1 J
  have hf_pow_lt : (gFun (ΔT / (J : ℝ)) ε i y) ^ J < 1 :=
    pow_lt_one₀ hf.1.le hf.2 (by omega)
  rw [abs_lt]
  constructor <;> linarith

end AuxAmplification

/-! ### 2. Auxiliary Matrix Inverse, Power, and Norm Lemmas -/

section AuxMatrix

/-- Explicit inverse formula for the `n × n` constant-subdiagonal lower bidiagonal shift
matrix `Matrix.blockBidiagNeg n (fun _ ↦ β)` over `ℝ`. -/
theorem mat_inv (n : ℕ) (β : ℝ) :
    (Matrix.blockBidiagNeg n (fun _ ↦ β))⁻¹ = Matrix.blockBidiagPosInv n (fun _ ↦ β) ∧
      ∀ i j : Fin n, (Matrix.blockBidiagNeg n (fun _ ↦ β))⁻¹ i j =
        if j.1 ≤ i.1 then β ^ (i.1 - j.1) else 0 :=
  ⟨NumericalAnalysis.Parareal.blockBidiagNeg_inv n (fun _ ↦ β),
    fun i j ↦ NumericalAnalysis.Parareal.blockBidiagNeg_const_inv_apply n β i j⟩

/-- Entrywise closed-form formula for positive powers `T_n(β)^k` (`1 ≤ k`) of the strictly
lower-triangular geometric Toeplitz matrix over `ℝ`. -/
theorem mat_power (n : ℕ) (β : ℝ) {k : ℕ} (hk : 1 ≤ k) (i j : Fin n) :
    (NumericalAnalysis.Parareal.strictLowerToeplitz n β ^ k) i j =
      if j.1 + k ≤ i.1 then
        ((Nat.choose (i.1 - j.1 - 1) (k - 1) : ℕ) : ℝ) * β ^ (i.1 - j.1 - k)
      else 0 :=
  NumericalAnalysis.Parareal.strictLowerToeplitz_pow_apply n β hk i j

/-- First-column entrywise formula for positive powers `T_n(β)^k` (`1 ≤ k`, `1 ≤ n`) over `ℝ`. -/
theorem mat_power_firstCol {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {k : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    (NumericalAnalysis.Parareal.strictLowerToeplitz n β ^ k) i ⟨0, hn⟩ =
      if k ≤ i.1 then
        ((Nat.choose (i.1 - 1) (k - 1) : ℕ) : ℝ) * β ^ (i.1 - k)
      else 0 := by
  simpa using mat_power n β hk i ⟨0, hn⟩

/-- Row-sum bound for `T_n(β)^k` over `ℝ` when `1 ≤ n` and `0 ≤ β < 1`. -/
theorem mat_row_sum {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (k : ℕ)
    (i : Fin n) :
    ∑ j : Fin n, |(NumericalAnalysis.Parareal.strictLowerToeplitz n β ^ k) i j| ≤
      min (((1 - β ^ (n - 1)) / (1 - β)) ^ k) (Nat.choose (n - 1) k) :=
  NumericalAnalysis.Parareal.sum_abs_strictLowerToeplitz_pow_le hn hβ0 hβ1 k i

section MatNorm

open scoped Matrix.Norms.Operator

/-- Infinity operator-norm contraction estimate for `T_n(β)^k` over `ℝ` when `1 ≤ n` and
`0 ≤ β < 1`. -/
theorem mat_norm {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (k : ℕ) :
    ‖NumericalAnalysis.Parareal.strictLowerToeplitz n β ^ k‖ ≤
      min (((1 - β ^ (n - 1)) / (1 - β)) ^ k) (Nat.choose (n - 1) k) :=
  NumericalAnalysis.Parareal.linfty_opNorm_strictLowerToeplitz_pow_le hn hβ0 hβ1 k

end MatNorm

end AuxMatrix

/-! ### 3. Linear Parareal Algorithms `PA-I`, `PA-II`, `PA-III` -/

section LinearPararealAlgorithms

open scoped Matrix Matrix.Norms.L2Operator

/-- Coarse propagator for `PA-I` acting on `EuclideanSpace ℝ (Fin (Nx - 2))` via `P_1`. -/
noncomputable def paICoarseOp (Nx : ℕ) (h ΔT ε : ℝ) :
    EuclideanSpace ℝ (Fin (Nx - 2)) → EuclideanSpace ℝ (Fin (Nx - 2)) :=
  fun u ↦ (coarseAmplification Nx h ΔT ε 1).toEuclideanLin u

/-- Definitional unfolding of `paICoarseOp`. -/
theorem paICoarseOp_def (Nx : ℕ) (h ΔT ε : ℝ) :
    paICoarseOp Nx h ΔT ε = fun u ↦ (coarseAmplification Nx h ΔT ε 1).toEuclideanLin u := by
  rfl

/-- Evaluation of `paICoarseOp`. -/
@[simp, grind =]
theorem paICoarseOp_apply (Nx : ℕ) (h ΔT ε : ℝ) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paICoarseOp Nx h ΔT ε u = (coarseAmplification Nx h ΔT ε 1).toEuclideanLin u := by
  rfl

/-- Fine propagator for `PA-I` acting on `EuclideanSpace ℝ (Fin (Nx - 2))` via `P_{J_1}`. -/
noncomputable def paIFineOp (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) :
    EuclideanSpace ℝ (Fin (Nx - 2)) → EuclideanSpace ℝ (Fin (Nx - 2)) :=
  fun u ↦ (fineAmplification Nx h ΔT ε J 1).toEuclideanLin u

/-- Definitional unfolding of `paIFineOp`. -/
theorem paIFineOp_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) :
    paIFineOp Nx h ΔT ε J = fun u ↦ (fineAmplification Nx h ΔT ε J 1).toEuclideanLin u := by
  rfl

/-- Evaluation of `paIFineOp`. -/
@[simp, grind =]
theorem paIFineOp_apply (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIFineOp Nx h ΔT ε J u = (fineAmplification Nx h ΔT ε J 1).toEuclideanLin u := by
  rfl

/-- Exact fine trajectory for `PA-I` starting from `u₀`. -/
noncomputable def paIExact (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) : ℕ → EuclideanSpace ℝ (Fin (Nx - 2)) :=
  seqTraj (fun _ ↦ paIFineOp Nx h ΔT ε J) u₀

/-- Definitional unfolding of `paIExact`. -/
theorem paIExact_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIExact Nx h ΔT ε J u₀ =
      seqTraj (fun _ ↦ paIFineOp Nx h ΔT ε J) u₀ := by
  rfl

/-- Initial slice `paIExact ... 0 = u₀`. -/
@[simp, grind =]
theorem paIExact_zero (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIExact Nx h ΔT ε J u₀ 0 = u₀ := by
  rfl

/-- Step recurrence for `paIExact`. -/
@[simp, grind =]
theorem paIExact_succ (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (n : ℕ) :
    paIExact Nx h ΔT ε J u₀ (n + 1) = paIFineOp Nx h ΔT ε J (paIExact Nx h ΔT ε J u₀ n) := by
  rfl

/-- Discrete Parareal iterates `U_n^k` for `PA-I`. -/
noncomputable def paIIter (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) : ℕ → ℕ → EuclideanSpace ℝ (Fin (Nx - 2)) :=
  pararealIter (fun _ ↦ paICoarseOp Nx h ΔT ε) (fun _ ↦ paIFineOp Nx h ΔT ε J) u₀
    (seqTraj (fun _ ↦ paICoarseOp Nx h ΔT ε) u₀)

/-- Definitional unfolding of `paIIter`. -/
theorem paIIter_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIIter Nx h ΔT ε J u₀ =
      pararealIter (fun _ ↦ paICoarseOp Nx h ΔT ε) (fun _ ↦ paIFineOp Nx h ΔT ε J) u₀
        (seqTraj (fun _ ↦ paICoarseOp Nx h ΔT ε) u₀) := by
  rfl

/-- Zeroth iteration of `PA-I` coincides with the coarse initialization trajectory. -/
@[simp, grind =]
theorem paIIter_zero (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (n : ℕ) :
    paIIter Nx h ΔT ε J u₀ 0 n = seqTraj (fun _ ↦ paICoarseOp Nx h ΔT ε) u₀ n := by
  rfl

/-- Initial time slice of every `PA-I` iteration equals `u₀`. -/
@[simp, grind =]
theorem paIIter_slice_zero (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k : ℕ) :
    paIIter Nx h ΔT ε J u₀ k 0 = u₀ := by
  cases k <;> rfl

/-- Prediction-correction step recurrence for `PA-I`. -/
@[simp, grind =]
theorem paIIter_succ_succ (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k n : ℕ) :
    paIIter Nx h ΔT ε J u₀ (k + 1) (n + 1) =
      paICoarseOp Nx h ΔT ε (paIIter Nx h ΔT ε J u₀ (k + 1) n) +
        paIFineOp Nx h ΔT ε J (paIIter Nx h ΔT ε J u₀ k n) -
        paICoarseOp Nx h ΔT ε (paIIter Nx h ΔT ε J u₀ k n) := by
  rw [paIIter_def, pararealIter_succ, pararealStep_succ, ← add_sub_assoc]

/-- Parareal error sequence `E_n^k = U_n - U_n^k` for `PA-I`. -/
noncomputable def paIError (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  NumericalAnalysis.Parareal.pararealError
    (fun _ ↦ paICoarseOp Nx h ΔT ε) (fun _ ↦ paIFineOp Nx h ΔT ε J) u₀ k n

/-- Definitional unfolding of `paIError`. -/
theorem paIError_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k n : ℕ) :
    paIError Nx h ΔT ε J u₀ k n =
      NumericalAnalysis.Parareal.pararealError
        (fun _ ↦ paICoarseOp Nx h ΔT ε) (fun _ ↦ paIFineOp Nx h ΔT ε J) u₀ k n := by
  rfl

/-- Evaluation of `paIError` as the difference between the fine trajectory and `PA-I` iterate. -/
@[simp, grind =]
theorem paIError_apply (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k n : ℕ) :
    paIError Nx h ΔT ε J u₀ k n = paIExact Nx h ΔT ε J u₀ n - paIIter Nx h ΔT ε J u₀ k n := by
  rw [paIError_def, NumericalAnalysis.Parareal.pararealError_apply, paIExact_def, paIIter_def]

/-- Initial-slice error vanishes identically for `PA-I`. -/
theorem paIError_slice_zero (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k : ℕ) :
    paIError Nx h ΔT ε J u₀ k 0 = 0 := by
  simp

/-- Finite-step exact convergence for `PA-I`: `paIError ... k n = 0` whenever `n ≤ k`. -/
theorem paIError_eq_zero_of_le (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) {k n : ℕ} (hn : n ≤ k) :
    paIError Nx h ΔT ε J u₀ k n = 0 :=
  NumericalAnalysis.Parareal.pararealError_eq_zero_of_le
    (fun _ ↦ paICoarseOp Nx h ΔT ε) (fun _ ↦ paIFineOp Nx h ΔT ε J) u₀ hn

/-- Coarse propagator for `PA-II` acting on `EuclideanSpace ℝ (Fin (Nx - 2))` via `P_2`. -/
noncomputable def paIICoarseOp (Nx : ℕ) (h ΔT ε : ℝ) :
    EuclideanSpace ℝ (Fin (Nx - 2)) → EuclideanSpace ℝ (Fin (Nx - 2)) :=
  fun u ↦ (coarseAmplification Nx h ΔT ε 2).toEuclideanLin u

/-- Definitional unfolding of `paIICoarseOp`. -/
theorem paIICoarseOp_def (Nx : ℕ) (h ΔT ε : ℝ) :
    paIICoarseOp Nx h ΔT ε = fun u ↦ (coarseAmplification Nx h ΔT ε 2).toEuclideanLin u := by
  rfl

/-- Evaluation of `paIICoarseOp`. -/
@[simp, grind =]
theorem paIICoarseOp_apply (Nx : ℕ) (h ΔT ε : ℝ) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIICoarseOp Nx h ΔT ε u = (coarseAmplification Nx h ΔT ε 2).toEuclideanLin u := by
  rfl

/-- Fine propagator for `PA-II` acting on `EuclideanSpace ℝ (Fin (Nx - 2))` via `P_{J_2}`. -/
noncomputable def paIIFineOp (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) :
    EuclideanSpace ℝ (Fin (Nx - 2)) → EuclideanSpace ℝ (Fin (Nx - 2)) :=
  fun u ↦ (fineAmplification Nx h ΔT ε J 2).toEuclideanLin u

/-- Definitional unfolding of `paIIFineOp`. -/
theorem paIIFineOp_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) :
    paIIFineOp Nx h ΔT ε J = fun u ↦ (fineAmplification Nx h ΔT ε J 2).toEuclideanLin u := by
  rfl

/-- Evaluation of `paIIFineOp`. -/
@[simp, grind =]
theorem paIIFineOp_apply (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIIFineOp Nx h ΔT ε J u = (fineAmplification Nx h ΔT ε J 2).toEuclideanLin u := by
  rfl

/-- Exact fine trajectory for `PA-II` starting from `u₀`. -/
noncomputable def paIIExact (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) : ℕ → EuclideanSpace ℝ (Fin (Nx - 2)) :=
  seqTraj (fun _ ↦ paIIFineOp Nx h ΔT ε J) u₀

/-- Definitional unfolding of `paIIExact`. -/
theorem paIIExact_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIIExact Nx h ΔT ε J u₀ =
      seqTraj (fun _ ↦ paIIFineOp Nx h ΔT ε J) u₀ := by
  rfl

/-- Initial slice `paIIExact ... 0 = u₀`. -/
@[simp, grind =]
theorem paIIExact_zero (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIIExact Nx h ΔT ε J u₀ 0 = u₀ := by
  rfl

/-- Step recurrence for `paIIExact`. -/
@[simp, grind =]
theorem paIIExact_succ (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (n : ℕ) :
    paIIExact Nx h ΔT ε J u₀ (n + 1) = paIIFineOp Nx h ΔT ε J (paIIExact Nx h ΔT ε J u₀ n) := by
  rfl

/-- Discrete Parareal iterates `U_n^k` for `PA-II`. -/
noncomputable def paIIIter (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) : ℕ → ℕ → EuclideanSpace ℝ (Fin (Nx - 2)) :=
  pararealIter (fun _ ↦ paIICoarseOp Nx h ΔT ε) (fun _ ↦ paIIFineOp Nx h ΔT ε J) u₀
    (seqTraj (fun _ ↦ paIICoarseOp Nx h ΔT ε) u₀)

/-- Definitional unfolding of `paIIIter`. -/
theorem paIIIter_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIIIter Nx h ΔT ε J u₀ =
      pararealIter (fun _ ↦ paIICoarseOp Nx h ΔT ε) (fun _ ↦ paIIFineOp Nx h ΔT ε J) u₀
        (seqTraj (fun _ ↦ paIICoarseOp Nx h ΔT ε) u₀) := by
  rfl

/-- Zeroth iteration of `PA-II` coincides with the coarse initialization trajectory. -/
@[simp, grind =]
theorem paIIIter_zero (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (n : ℕ) :
    paIIIter Nx h ΔT ε J u₀ 0 n = seqTraj (fun _ ↦ paIICoarseOp Nx h ΔT ε) u₀ n := by
  rfl

/-- Initial time slice of every `PA-II` iteration equals `u₀`. -/
@[simp, grind =]
theorem paIIIter_slice_zero (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k : ℕ) :
    paIIIter Nx h ΔT ε J u₀ k 0 = u₀ := by
  cases k <;> rfl

/-- Prediction-correction step recurrence for `PA-II`. -/
@[simp, grind =]
theorem paIIIter_succ_succ (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k n : ℕ) :
    paIIIter Nx h ΔT ε J u₀ (k + 1) (n + 1) =
      paIICoarseOp Nx h ΔT ε (paIIIter Nx h ΔT ε J u₀ (k + 1) n) +
        paIIFineOp Nx h ΔT ε J (paIIIter Nx h ΔT ε J u₀ k n) -
        paIICoarseOp Nx h ΔT ε (paIIIter Nx h ΔT ε J u₀ k n) := by
  rw [paIIIter_def, pararealIter_succ, pararealStep_succ, ← add_sub_assoc]

/-- Parareal error sequence `E_n^k = U_n - U_n^k` for `PA-II`. -/
noncomputable def paIIError (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  NumericalAnalysis.Parareal.pararealError
    (fun _ ↦ paIICoarseOp Nx h ΔT ε) (fun _ ↦ paIIFineOp Nx h ΔT ε J) u₀ k n

/-- Definitional unfolding of `paIIError`. -/
theorem paIIError_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k n : ℕ) :
    paIIError Nx h ΔT ε J u₀ k n =
      NumericalAnalysis.Parareal.pararealError
        (fun _ ↦ paIICoarseOp Nx h ΔT ε) (fun _ ↦ paIIFineOp Nx h ΔT ε J) u₀ k n := by
  rfl

/-- Evaluation of `paIIError` as the difference between the fine trajectory and `PA-II` iterate. -/
@[simp, grind =]
theorem paIIError_apply (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k n : ℕ) :
    paIIError Nx h ΔT ε J u₀ k n = paIIExact Nx h ΔT ε J u₀ n - paIIIter Nx h ΔT ε J u₀ k n := by
  rw [paIIError_def, NumericalAnalysis.Parareal.pararealError_apply, paIIExact_def, paIIIter_def]

/-- Initial-slice error vanishes identically for `PA-II`. -/
theorem paIIError_slice_zero (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k : ℕ) :
    paIIError Nx h ΔT ε J u₀ k 0 = 0 := by
  simp

/-- Finite-step exact convergence for `PA-II`: `paIIError ... k n = 0` whenever `n ≤ k`. -/
theorem paIIError_eq_zero_of_le (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) {k n : ℕ} (hn : n ≤ k) :
    paIIError Nx h ΔT ε J u₀ k n = 0 :=
  NumericalAnalysis.Parareal.pararealError_eq_zero_of_le
    (fun _ ↦ paIICoarseOp Nx h ΔT ε) (fun _ ↦ paIIFineOp Nx h ΔT ε J) u₀ hn

/-- Coarse propagator for `PA-III` acting on `EuclideanSpace ℝ (Fin (Nx - 2))` via `P_1`. -/
noncomputable def paIIICoarseOp (Nx : ℕ) (h ΔT ε : ℝ) :
    EuclideanSpace ℝ (Fin (Nx - 2)) → EuclideanSpace ℝ (Fin (Nx - 2)) :=
  fun u ↦ (coarseAmplification Nx h ΔT ε 1).toEuclideanLin u

/-- Definitional unfolding of `paIIICoarseOp`. -/
theorem paIIICoarseOp_def (Nx : ℕ) (h ΔT ε : ℝ) :
    paIIICoarseOp Nx h ΔT ε = fun u ↦ (coarseAmplification Nx h ΔT ε 1).toEuclideanLin u := by
  rfl

/-- Evaluation of `paIIICoarseOp`. -/
@[simp, grind =]
theorem paIIICoarseOp_apply (Nx : ℕ) (h ΔT ε : ℝ) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIIICoarseOp Nx h ΔT ε u = (coarseAmplification Nx h ΔT ε 1).toEuclideanLin u := by
  rfl

/-- `PA-III` shares the same coarse propagator `P_1` as `PA-I`. -/
theorem paIIICoarseOp_eq_paICoarseOp (Nx : ℕ) (h ΔT ε : ℝ) :
    paIIICoarseOp Nx h ΔT ε = paICoarseOp Nx h ΔT ε := by
  rfl

/-- Fine propagator for `PA-III` acting on `EuclideanSpace ℝ (Fin (Nx - 2))` via `P_{J_2}`. -/
noncomputable def paIIIFineOp (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) :
    EuclideanSpace ℝ (Fin (Nx - 2)) → EuclideanSpace ℝ (Fin (Nx - 2)) :=
  fun u ↦ (fineAmplification Nx h ΔT ε J 2).toEuclideanLin u

/-- Definitional unfolding of `paIIIFineOp`. -/
theorem paIIIFineOp_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) :
    paIIIFineOp Nx h ΔT ε J = fun u ↦ (fineAmplification Nx h ΔT ε J 2).toEuclideanLin u := by
  rfl

/-- Evaluation of `paIIIFineOp`. -/
@[simp, grind =]
theorem paIIIFineOp_apply (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIIIFineOp Nx h ΔT ε J u = (fineAmplification Nx h ΔT ε J 2).toEuclideanLin u := by
  rfl

/-- `PA-III` shares the same fine propagator `P_{J_2}` as `PA-II`. -/
theorem paIIIFineOp_eq_paIIFineOp (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) :
    paIIIFineOp Nx h ΔT ε J = paIIFineOp Nx h ΔT ε J := by
  rfl

/-- Exact fine trajectory for `PA-III` starting from `u₀`. -/
noncomputable def paIIIExact (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) : ℕ → EuclideanSpace ℝ (Fin (Nx - 2)) :=
  seqTraj (fun _ ↦ paIIIFineOp Nx h ΔT ε J) u₀

/-- Definitional unfolding of `paIIIExact`. -/
theorem paIIIExact_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIIIExact Nx h ΔT ε J u₀ =
      seqTraj (fun _ ↦ paIIIFineOp Nx h ΔT ε J) u₀ := by
  rfl

/-- Initial slice `paIIIExact ... 0 = u₀`. -/
@[simp, grind =]
theorem paIIIExact_zero (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIIIExact Nx h ΔT ε J u₀ 0 = u₀ := by
  rfl

/-- Step recurrence for `paIIIExact`. -/
@[simp, grind =]
theorem paIIIExact_succ (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (n : ℕ) :
    paIIIExact Nx h ΔT ε J u₀ (n + 1) = paIIIFineOp Nx h ΔT ε J (paIIIExact Nx h ΔT ε J u₀ n) := by
  rfl

/-- `PA-III` has the same exact fine trajectory as `PA-II`. -/
theorem paIIIExact_eq_paIIExact (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIIIExact Nx h ΔT ε J u₀ = paIIExact Nx h ΔT ε J u₀ := by
  rfl

/-- Discrete Parareal iterates `U_n^k` for `PA-III`. -/
noncomputable def paIIIIter (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) : ℕ → ℕ → EuclideanSpace ℝ (Fin (Nx - 2)) :=
  pararealIter (fun _ ↦ paIIICoarseOp Nx h ΔT ε) (fun _ ↦ paIIIFineOp Nx h ΔT ε J) u₀
    (seqTraj (fun _ ↦ paIIICoarseOp Nx h ΔT ε) u₀)

/-- Definitional unfolding of `paIIIIter`. -/
theorem paIIIIter_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) :
    paIIIIter Nx h ΔT ε J u₀ =
      pararealIter (fun _ ↦ paIIICoarseOp Nx h ΔT ε) (fun _ ↦ paIIIFineOp Nx h ΔT ε J) u₀
        (seqTraj (fun _ ↦ paIIICoarseOp Nx h ΔT ε) u₀) := by
  rfl

/-- Zeroth iteration of `PA-III` coincides with the coarse initialization trajectory. -/
@[simp, grind =]
theorem paIIIIter_zero (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (n : ℕ) :
    paIIIIter Nx h ΔT ε J u₀ 0 n = seqTraj (fun _ ↦ paIIICoarseOp Nx h ΔT ε) u₀ n := by
  rfl

/-- Initial time slice of every `PA-III` iteration equals `u₀`. -/
@[simp, grind =]
theorem paIIIIter_slice_zero (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k : ℕ) :
    paIIIIter Nx h ΔT ε J u₀ k 0 = u₀ := by
  cases k <;> rfl

/-- Prediction-correction step recurrence for `PA-III`. -/
@[simp, grind =]
theorem paIIIIter_succ_succ (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k n : ℕ) :
    paIIIIter Nx h ΔT ε J u₀ (k + 1) (n + 1) =
      paIIICoarseOp Nx h ΔT ε (paIIIIter Nx h ΔT ε J u₀ (k + 1) n) +
        paIIIFineOp Nx h ΔT ε J (paIIIIter Nx h ΔT ε J u₀ k n) -
        paIIICoarseOp Nx h ΔT ε (paIIIIter Nx h ΔT ε J u₀ k n) := by
  rw [paIIIIter_def, pararealIter_succ, pararealStep_succ, ← add_sub_assoc]

/-- Parareal error sequence `E_n^k = U_n - U_n^k` for `PA-III`. -/
noncomputable def paIIIError (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  NumericalAnalysis.Parareal.pararealError
    (fun _ ↦ paIIICoarseOp Nx h ΔT ε) (fun _ ↦ paIIIFineOp Nx h ΔT ε J) u₀ k n

/-- Definitional unfolding of `paIIIError`. -/
theorem paIIIError_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k n : ℕ) :
    paIIIError Nx h ΔT ε J u₀ k n =
      NumericalAnalysis.Parareal.pararealError
        (fun _ ↦ paIIICoarseOp Nx h ΔT ε) (fun _ ↦ paIIIFineOp Nx h ΔT ε J) u₀ k n := by
  rfl

/-- Evaluation of `paIIIError` as the fine trajectory minus the `PA-III` iterate. -/
@[simp, grind =]
theorem paIIIError_apply (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k n : ℕ) :
    paIIIError Nx h ΔT ε J u₀ k n = paIIIExact Nx h ΔT ε J u₀ n - paIIIIter Nx h ΔT ε J u₀ k n := by
  rw [paIIIError_def, NumericalAnalysis.Parareal.pararealError_apply, paIIIExact_def, paIIIIter_def]

/-- Initial-slice error vanishes identically for `PA-III`. -/
theorem paIIIError_slice_zero (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k : ℕ) :
    paIIIError Nx h ΔT ε J u₀ k 0 = 0 := by
  simp

/-- Finite-step exact convergence for `PA-III`: `paIIIError ... k n = 0` whenever `n ≤ k`. -/
theorem paIIIError_eq_zero_of_le (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) {k n : ℕ} (hn : n ≤ k) :
    paIIIError Nx h ΔT ε J u₀ k n = 0 :=
  NumericalAnalysis.Parareal.pararealError_eq_zero_of_le
    (fun _ ↦ paIIICoarseOp Nx h ΔT ε) (fun _ ↦ paIIIFineOp Nx h ΔT ε J) u₀ hn

/-! ### 4. Stability and Convergence of `PA-I`, `PA-II`, and `PA-III` -/

private lemma toEuclideanLin_sub_apply {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    (A - B).toEuclideanLin u = A.toEuclideanLin u - B.toEuclideanLin u := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply]

private lemma linearParareal_stability {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (hA : ‖A‖ ≤ 1) (hBA : ‖B - A‖ ≤ 1)
    (u₀ : EuclideanSpace ℝ (Fin m)) (k n : ℕ) :
    ‖pararealIter (fun _ u ↦ A.toEuclideanLin u) (fun _ u ↦ B.toEuclideanLin u) u₀
        (seqTraj (fun _ u ↦ A.toEuclideanLin u) u₀) (k + 1) (n + 1)‖ ≤
      ‖u₀‖ + ((n : ℝ) + 1) *
        Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
          (fun j ↦ ‖pararealIter (fun _ u ↦ A.toEuclideanLin u)
            (fun _ u ↦ B.toEuclideanLin u) u₀
            (seqTraj (fun _ u ↦ A.toEuclideanLin u) u₀) k j‖) := by
  have hbound := NumericalAnalysis.Parareal.norm_pararealIter_le_of_growth
    (fun _ u ↦ A.toEuclideanLin u) (fun _ u ↦ B.toEuclideanLin u) u₀
    (seqTraj (fun _ u ↦ A.toEuclideanLin u) u₀)
    (fun _ u ↦ (Matrix.l2_opNorm_mulVec A u).trans (mul_le_of_le_one_left (norm_nonneg u) hA))
    zero_le_one
    (fun _ u ↦ by
      rw [← toEuclideanLin_sub_apply]
      exact (Matrix.l2_opNorm_mulVec (B - A) u).trans
        (mul_le_mul_of_nonneg_right hBA (norm_nonneg u)))
    k n
  simpa only [one_mul] using hbound

private lemma linearParareal_convergence {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (hA : ‖A‖ < 1) {N : ℕ} (hN : 1 ≤ N) (u₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    let α := ‖B - A‖
    let β := ‖A‖
    Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
        (fun j ↦ ‖NumericalAnalysis.Parareal.pararealError
          (fun _ u ↦ A.toEuclideanLin u) (fun _ u ↦ B.toEuclideanLin u) u₀ (k + 1) j‖) ≤
      α ^ (k + 1) *
        min (((1 - β ^ (N - 1)) / (1 - β)) ^ (k + 1)) (Nat.choose (N - 1) (k + 1)) *
        Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
          (fun j ↦ ‖NumericalAnalysis.Parareal.pararealError
            (fun _ u ↦ A.toEuclideanLin u) (fun _ u ↦ B.toEuclideanLin u) u₀ 0 j‖) := by
  intro α β
  refine NumericalAnalysis.Parareal.pararealError_sup_le
    (fun _ u ↦ A.toEuclideanLin u) (fun _ u ↦ B.toEuclideanLin u) u₀ hN
    (norm_nonneg _) (norm_nonneg _) hA (fun _ _ u v ↦ ?_) (fun _ _ u v ↦ ?_) k
  · rw [← map_sub]
    exact Matrix.l2_opNorm_mulVec A (u - v)
  · have hsub : (B.toEuclideanLin u - A.toEuclideanLin u) -
        (B.toEuclideanLin v - A.toEuclideanLin v) =
        (B - A).toEuclideanLin (u - v) := by
      rw [← toEuclideanLin_sub_apply, ← toEuclideanLin_sub_apply, ← map_sub]
    rw [hsub]
    exact Matrix.l2_opNorm_mulVec (B - A) (u - v)

/-- Strict contraction factor bounds `‖P_{J_1} - P_1‖ < 1` and `‖P_1‖ < 1` for `PA-I`. -/
theorem paI_contraction_factors_lt_one (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) :
    ‖fineAmplification Nx h ΔT ε J 1 - coarseAmplification Nx h ΔT ε 1‖ < 1 ∧
      ‖coarseAmplification Nx h ΔT ε 1‖ < 1 :=
  ⟨l2_opNorm_fine_sub_coarse_lt_one Nx hh hΔT hε hJ 1,
    l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 1⟩

/-- Growth stability bound for `PA-I`: for `h ≠ 0`, `0 < ΔT`, `0 < ε`, and `1 ≤ J`,
`‖U_{n+1}^{k+1}‖ ≤ ‖u₀‖ + (n + 1) * max_{0 ≤ j ≤ n} ‖U_j^k‖`. -/
theorem thm1_paI_stability (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε)
    {J : ℕ} (hJ : 1 ≤ J) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) :
    ‖paIIter Nx h ΔT ε J u₀ (k + 1) (n + 1)‖ ≤
      ‖u₀‖ + ((n : ℝ) + 1) *
        Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
          (fun j ↦ ‖paIIter Nx h ΔT ε J u₀ k j‖) :=
  linearParareal_stability (coarseAmplification Nx h ΔT ε 1) (fineAmplification Nx h ΔT ε J 1)
    (l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 1).le
    (l2_opNorm_fine_sub_coarse_lt_one Nx hh hΔT hε hJ 1).le u₀ k n

/-- Superlinear and geometric convergence bound for `PA-I` (`1 ≤ J`, `1 ≤ N`) with `α < 1`,
`β < 1`, where `α = ‖P_{J_1} - P_1‖` and `β = ‖P_1‖`. -/
theorem thm2_paI_convergence (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε)
    {J : ℕ} (hJ : 1 ≤ J) {N : ℕ} (hN : 1 ≤ N) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k : ℕ) :
    let α := ‖fineAmplification Nx h ΔT ε J 1 - coarseAmplification Nx h ΔT ε 1‖
    let β := ‖coarseAmplification Nx h ΔT ε 1‖
    α < 1 ∧ β < 1 ∧
      Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
          (fun j ↦ ‖paIError Nx h ΔT ε J u₀ (k + 1) j‖) ≤
        α ^ (k + 1) *
          min (((1 - β ^ (N - 1)) / (1 - β)) ^ (k + 1)) (Nat.choose (N - 1) (k + 1)) *
          Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
            (fun j ↦ ‖paIError Nx h ΔT ε J u₀ 0 j‖) :=
  ⟨l2_opNorm_fine_sub_coarse_lt_one Nx hh hΔT hε hJ 1,
    l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 1,
    linearParareal_convergence (coarseAmplification Nx h ΔT ε 1) (fineAmplification Nx h ΔT ε J 1)
      (l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 1) hN u₀ k⟩

/-- Strict contraction factor bounds `‖P_{J_2} - P_2‖ < 1` and `‖P_2‖ < 1` for `PA-II`. -/
theorem paII_contraction_factors_lt_one (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) :
    ‖fineAmplification Nx h ΔT ε J 2 - coarseAmplification Nx h ΔT ε 2‖ < 1 ∧
      ‖coarseAmplification Nx h ΔT ε 2‖ < 1 :=
  ⟨l2_opNorm_fine_sub_coarse_lt_one Nx hh hΔT hε hJ 2,
    l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 2⟩

/-- Growth stability bound for `PA-II`: for `h ≠ 0`, `0 < ΔT`, `0 < ε`, and `1 ≤ J`,
`‖U_{n+1}^{k+1}‖ ≤ ‖u₀‖ + (n + 1) * max_{0 ≤ j ≤ n} ‖U_j^k‖`. -/
theorem thm3_paII_stability (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε)
    {J : ℕ} (hJ : 1 ≤ J) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) :
    ‖paIIIter Nx h ΔT ε J u₀ (k + 1) (n + 1)‖ ≤
      ‖u₀‖ + ((n : ℝ) + 1) *
        Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
          (fun j ↦ ‖paIIIter Nx h ΔT ε J u₀ k j‖) :=
  linearParareal_stability (coarseAmplification Nx h ΔT ε 2) (fineAmplification Nx h ΔT ε J 2)
    (l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 2).le
    (l2_opNorm_fine_sub_coarse_lt_one Nx hh hΔT hε hJ 2).le u₀ k n

/-- Superlinear and geometric convergence bound for `PA-II` (`1 ≤ J`, `1 ≤ N`) with `α < 1`,
`β < 1`, where `α = ‖P_{J_2} - P_2‖` and `β = ‖P_2‖`. -/
theorem thm4_paII_convergence (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε)
    {J : ℕ} (hJ : 1 ≤ J) {N : ℕ} (hN : 1 ≤ N) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k : ℕ) :
    let α := ‖fineAmplification Nx h ΔT ε J 2 - coarseAmplification Nx h ΔT ε 2‖
    let β := ‖coarseAmplification Nx h ΔT ε 2‖
    α < 1 ∧ β < 1 ∧
      Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
          (fun j ↦ ‖paIIError Nx h ΔT ε J u₀ (k + 1) j‖) ≤
        α ^ (k + 1) *
          min (((1 - β ^ (N - 1)) / (1 - β)) ^ (k + 1)) (Nat.choose (N - 1) (k + 1)) *
          Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
            (fun j ↦ ‖paIIError Nx h ΔT ε J u₀ 0 j‖) :=
  ⟨l2_opNorm_fine_sub_coarse_lt_one Nx hh hΔT hε hJ 2,
    l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 2,
    linearParareal_convergence (coarseAmplification Nx h ΔT ε 2) (fineAmplification Nx h ΔT ε J 2)
      (l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 2) hN u₀ k⟩

/-- Strict contraction factor bounds `‖P_{J_2} - P_1‖ < 1` and `‖P_1‖ < 1` for `PA-III`. -/
theorem paIII_contraction_factors_lt_one (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) :
    ‖fineAmplification Nx h ΔT ε J 2 - coarseAmplification Nx h ΔT ε 1‖ < 1 ∧
      ‖coarseAmplification Nx h ΔT ε 1‖ < 1 :=
  ⟨l2_opNorm_fineAmplification_sub_coarseAmplification_lt_one Nx hh hΔT hε hJ 2 1,
    l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 1⟩

/-- Growth stability bound for `PA-III`: for `h ≠ 0`, `0 < ΔT`, `0 < ε`, and `1 ≤ J`,
`‖U_{n+1}^{k+1}‖ ≤ ‖u₀‖ + (n + 1) * max_{0 ≤ j ≤ n} ‖U_j^k‖`. -/
theorem thm5_paIII_stability (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε)
    {J : ℕ} (hJ : 1 ≤ J) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) :
    ‖paIIIIter Nx h ΔT ε J u₀ (k + 1) (n + 1)‖ ≤
      ‖u₀‖ + ((n : ℝ) + 1) *
        Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
          (fun j ↦ ‖paIIIIter Nx h ΔT ε J u₀ k j‖) :=
  linearParareal_stability (coarseAmplification Nx h ΔT ε 1) (fineAmplification Nx h ΔT ε J 2)
    (l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 1).le
    (l2_opNorm_fineAmplification_sub_coarseAmplification_lt_one Nx hh hΔT hε hJ 2 1).le u₀ k n

/-- Superlinear and geometric convergence bound for `PA-III` (`1 ≤ J`, `1 ≤ N`) with `α < 1`,
`β < 1`, where `α = ‖P_{J_2} - P_1‖` and `β = ‖P_1‖`. -/
theorem thm6_paIII_convergence (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε)
    {J : ℕ} (hJ : 1 ≤ J) {N : ℕ} (hN : 1 ≤ N) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (k : ℕ) :
    let α := ‖fineAmplification Nx h ΔT ε J 2 - coarseAmplification Nx h ΔT ε 1‖
    let β := ‖coarseAmplification Nx h ΔT ε 1‖
    α < 1 ∧ β < 1 ∧
      Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
          (fun j ↦ ‖paIIIError Nx h ΔT ε J u₀ (k + 1) j‖) ≤
        α ^ (k + 1) *
          min (((1 - β ^ (N - 1)) / (1 - β)) ^ (k + 1)) (Nat.choose (N - 1) (k + 1)) *
          Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
            (fun j ↦ ‖paIIIError Nx h ΔT ε J u₀ 0 j‖) :=
  ⟨l2_opNorm_fineAmplification_sub_coarseAmplification_lt_one Nx hh hΔT hε hJ 2 1,
    l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 1,
    linearParareal_convergence (coarseAmplification Nx h ΔT ε 1) (fineAmplification Nx h ΔT ε J 2)
      (l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 1) hN u₀ k⟩

end LinearPararealAlgorithms

/-! ### 5. Concrete Intended-Domain Witness -/

section Witness

open scoped Matrix Matrix.Norms.L2Operator

/-- Concrete intended-domain witness for `PA-I` (`Nx = 4`, `h = 1 / 3`, `ΔT = 1 / 4`, `ε = 1 / 2`,
`J = 2`, `N = 3`, and normalized first discrete sine mode `u₀`): all parameters satisfy the
hypotheses jointly, both contraction factors lie strictly in `(0, 1)`, the `PA-I` operators obey
the linear contraction bounds, the initial slice-1 error is nonzero, and the error vanishes at
iteration `k = N`. -/
theorem paI_intended_domain_witness :
    let Nx : ℕ := 4
    let h : ℝ := 1 / 3
    let ΔT : ℝ := 1 / 4
    let ε : ℝ := 1 / 2
    let J : ℕ := 2
    let N : ℕ := 3
    let u₀ : EuclideanSpace ℝ (Fin (Nx - 2)) :=
      WithLp.toLp 2 (fun j ↦ Matrix.dstOneMatrix (Nx - 2) j ⟨0, by omega⟩)
    let α : ℝ := ‖fineAmplification Nx h ΔT ε J 1 - coarseAmplification Nx h ΔT ε 1‖
    let β : ℝ := ‖coarseAmplification Nx h ΔT ε 1‖
    (h ≠ 0 ∧ 0 < ΔT ∧ 0 < ε ∧ 1 ≤ J ∧ 1 ≤ N ∧ u₀ ≠ 0) ∧
      ((0 < α ∧ α < 1) ∧ (0 < β ∧ β < 1)) ∧
      (∀ u : EuclideanSpace ℝ (Fin (Nx - 2)),
        ‖paICoarseOp Nx h ΔT ε u‖ ≤ β * ‖u‖ ∧
          ‖paIFineOp Nx h ΔT ε J u - paICoarseOp Nx h ΔT ε u‖ ≤ α * ‖u‖) ∧
      paIError Nx h ΔT ε J u₀ 0 1 ≠ 0 ∧
      (∀ j ≤ N, paIError Nx h ΔT ε J u₀ N j = 0) := by
  intro Nx h ΔT ε J N u₀ α β
  have hh : h ≠ 0 := by dsimp [h]; norm_num
  have hΔT : 0 < ΔT := by dsimp [ΔT]; norm_num
  have hε : 0 < ε := by dsimp [ε]; norm_num
  have hJ : 1 ≤ J := by dsimp [J]; omega
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hQu : Matrix.dstOneMatrix (Nx - 2) *ᵥ u₀.ofLp =
      Pi.single (M := fun _ ↦ ℝ) (⟨0, by omega⟩ : Fin (Nx - 2)) (1 : ℝ) := by
    ext i
    change ∑ j : Fin (Nx - 2),
        Matrix.dstOneMatrix (Nx - 2) i j * Matrix.dstOneMatrix (Nx - 2) j ⟨0, by omega⟩ =
      Pi.single (M := fun _ ↦ ℝ) (⟨0, by omega⟩ : Fin (Nx - 2)) (1 : ℝ) i
    have hmul : (Matrix.dstOneMatrix (Nx - 2) * Matrix.dstOneMatrix (Nx - 2)) i ⟨0, by omega⟩ =
        (1 : Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ) i ⟨0, by omega⟩ := by
      rw [Matrix.dstOneMatrix_mul_self]
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [hmul]
    simp [Pi.single_apply]
  have hu0 : u₀ ≠ 0 := by
    intro hzero
    have h0 : Matrix.dstOneMatrix (Nx - 2) *ᵥ u₀.ofLp = 0 := by
      simp [hzero]
    rw [hQu] at h0
    have hval := congr_fun h0 (0 : Fin (4 - 2))
    simp at hval
  have heig0 : -laplacianEig Nx h (0 : Fin (4 - 2)) = 9 := by
    rw [laplacianEig_def]
    have hcos : Real.cos (((((0 : Fin (4 - 2)).1 + 1 : ℝ) * Real.pi) /
        ((Nx : ℝ) - 1))) = 1 / 2 := by
      have hang : ((((0 : Fin (4 - 2)).1 + 1 : ℝ) * Real.pi) /
          ((Nx : ℝ) - 1)) = Real.pi / 3 := by
        dsimp [Nx]
        norm_num
      rw [hang, Real.cos_pi_div_three]
    rw [hcos]
    dsimp [h]
    norm_num
  let d : Fin (Nx - 2) → ℝ := fun p ↦
    (gFun (ΔT / (J : ℝ)) ε 1 (-laplacianEig Nx h p)) ^ J - gFun ΔT ε 1 (-laplacianEig Nx h p)
  have hd0_ne : d (0 : Fin (4 - 2)) ≠ 0 := by
    dsimp [d]
    rw [heig0, gFun_def, gFun_def]
    dsimp [ΔT, ε, J]
    norm_num
  have hdiff_diag : fineAmplification Nx h ΔT ε J 1 - coarseAmplification Nx h ΔT ε 1 =
      Matrix.dstOneMatrix (Nx - 2) * Matrix.diagonal d * Matrix.dstOneMatrix (Nx - 2) := by
    rw [fineAmplification_eq_dstOneMatrix_mul_diagonal Nx h hΔT.le ε J 1,
      coarseAmplification_eq_dstOneMatrix_mul_diagonal Nx h hΔT.le ε 1,
      ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hα_pos : 0 < α := by
    dsimp [α]
    rw [hdiff_diag, l2_opNorm_dstOneMatrix_mul_diagonal]
    have h0 : 0 < ‖d (0 : Fin (4 - 2))‖ := norm_pos_iff.mpr hd0_ne
    exact h0.trans_le (norm_le_pi_norm d (0 : Fin (4 - 2)))
  have hα_lt : α < 1 := l2_opNorm_fine_sub_coarse_lt_one Nx hh hΔT hε hJ 1
  have hβ_pos : 0 < β := l2_opNorm_coarseAmplification_pos (by dsimp [Nx]; omega) hh hΔT ε 1
  have hβ_lt : β < 1 := l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 1
  have herr1 : paIError Nx h ΔT ε J u₀ 0 1 ≠ 0 := by
    rw [paIError_apply, paIExact_succ, paIExact_zero, paIIter_zero,
      seqTraj_succ, seqTraj_zero,
      paIFineOp_apply, paICoarseOp_apply, ← toEuclideanLin_sub_apply, hdiff_diag]
    have hmul : (Matrix.dstOneMatrix (Nx - 2) * Matrix.diagonal d *
        Matrix.dstOneMatrix (Nx - 2)).toEuclideanLin u₀ = d (0 : Fin (4 - 2)) • u₀ := by
      apply WithLp.ofLp_injective 2
      simp only [Matrix.toLpLin_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hQu,
        Matrix.mulVec_single, Matrix.mulVec_smul]
      ext j
      simp [u₀, Matrix.mulVec_single]
    rw [hmul]
    exact smul_ne_zero hd0_ne hu0
  refine ⟨⟨hh, hΔT, hε, hJ, hN, hu0⟩, ⟨⟨hα_pos, hα_lt⟩, ⟨hβ_pos, hβ_lt⟩⟩, fun u ↦ ⟨?_, ?_⟩,
    herr1, fun j hj ↦ paIError_eq_zero_of_le Nx h ΔT ε J u₀ hj⟩
  · rw [paICoarseOp_apply]
    exact Matrix.l2_opNorm_mulVec _ u
  · rw [paIFineOp_apply, paICoarseOp_apply, ← toEuclideanLin_sub_apply]
    exact Matrix.l2_opNorm_mulVec _ u

end Witness

end Papers.arxiv_2304_14074
