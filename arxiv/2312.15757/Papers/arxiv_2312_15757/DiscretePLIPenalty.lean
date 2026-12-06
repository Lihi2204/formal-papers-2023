module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Jian Chen, Tony Q. S. Quek, "Dynamic MIMO Architecture Design for Near-Field Communications",
   arXiv:2312.15757 (v1), https://arxiv.org/abs/2312.15757. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15757.ContinuousWMMSE

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# PLI Penalty Reformulation `(P3.1)`–`(P3.2)` and `{Z_k, Γ_k}` Updates

This module formalizes the exact penalty reformulation `(P3.1)`, the masked streamwise penalty
surrogate `(P3.2)`, and Block 1 `{Z_k, Γ_k}` optimality updates from Sections 4.A–4.B.1
(Eqs. `(32a)`–`(36)`, `L415`–`455`) of Zhang–Liu–Wang–Chen–Quek,
*"Dynamic MIMO Architecture Design for Near-Field Communications"* (`arXiv:2312.15757v1`). All
results are proved under standard Lean axioms.

## Main declarations

- **Penalty reformulations `(P3.1)` & `(P3.2)` (Eqs. `(32a)`–`(34b)`)**: `pliExactPenaltyObj`,
  `frobenius_sq_sub_mul_binaryDiagMatrix_eq`, `frobenius_sq_sub_eq_streamwise_of_masked`,
  `pliSurrogateObj`, `pliSurrogateObj_eq_pliExactPenaltyObj_of_masked`.
- **Block 1 `{Z_k, Γ_k}` updates (Eqs. `(35)`–`(36)`)**: `pliSurrogateObj_le_optimalCombiner`,
  `pliSurrogateObj_le_optimalWeightMatrix`.

## Source correspondence

- `NF_MIIMO.tex` (`arXiv:2312.15757v1`, Sections 4.A–4.B.1):
  - Penalty reformulations `(P3.1)`–`(P3.2)` (`(32a)`–`(34b)`, `L418`–`444`): `pliExactPenaltyObj`,
    `frobenius_sq_sub_mul_binaryDiagMatrix_eq`, `frobenius_sq_sub_eq_streamwise_of_masked`,
    `pliSurrogateObj`, `pliSurrogateObj_eq_pliExactPenaltyObj_of_masked`.
  - Combiner & weight updates `(35)`–`(36)` (`L449`–`455`): `pliSurrogateObj_le_optimalCombiner`,
    `pliSurrogateObj_le_optimalWeightMatrix`.

Both `pliExactPenaltyObj` and `pliSurrogateObj` preserve the `(P2.1)` `wmmseObjective` scaling
(retaining `β log_2 |Γ_k|` and the double-shifter hardware power `P_{RF} + 2 M_t P_A`), use the
exact maximizer `Γ_k^* = (μ ln 2)⁻¹ F_k⁻¹`, and satisfy the exact streamwise penalty identity
`‖Wbar_k T_k - P W_k‖_F^2 = ∑_j T_k^{[j,j]} ‖w̄_{j,k} - P w_{j,k}‖^2` whenever the baseband
matrices are column-masked (`W_k T_k = W_k`, `frobenius_sq_sub_eq_streamwise_of_masked`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_15757

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

/-! ### 1. Penalty Reformulation `(P3.1)` & Streamwise Surrogate `(P3.2)` (Eqs. `(32a)`–`(34b)`) -/

section PenaltyReformulation

/-- Exact quadratic penalty objective of problem `(P3.1)` in Eq. `(32a)`:
`wmmseObjective - (β μ / (2ϱ)) ∑_{k=1}^K ‖Wbar_k T_k - P W_k‖_F^2`. -/
@[nolint defsWithUnderscore]
def pliExactPenaltyObj {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (σSq μ β pRF pA ϱ : ℝ) : ℝ :=
  wmmseObjective H Wbar Γ Z sel σSq μ β pRF pA -
    β * μ / (2 * ϱ) * ∑ k : Fin K, ‖Wbar k * binaryDiagMatrix (sel k) - P * W k‖ ^ 2

theorem pliExactPenaltyObj_def {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (σSq μ β pRF pA ϱ : ℝ) :
    pliExactPenaltyObj H Wbar Γ Z sel P W σSq μ β pRF pA ϱ =
      wmmseObjective H Wbar Γ Z sel σSq μ β pRF pA -
        β * μ / (2 * ϱ) * ∑ k : Fin K, ‖Wbar k * binaryDiagMatrix (sel k) - P * W k‖ ^ 2 := by rfl

private lemma mul_binaryDiagMatrix_entry_pen {mt mr : ℕ} (W : Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin mr → Fin 2) (m : Fin mt) (j : Fin mr) :
    (W * binaryDiagMatrix sel) m j = W m j * ((sel j : ℕ) : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [binaryDiagMatrix_apply_same]
  · intro c _ hcj; rw [binaryDiagMatrix_apply_ne sel hcj, mul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- **Masked Frobenius penalty decomposition (repaired Eq. `(33)`)**: multiplying both terms by
`T_k = binaryDiagMatrix sel_k` decomposes `‖Wbar_k T_k - P W_k T_k‖_F^2` into the stream-weighted
column sum `∑_j T_k^{[j,j]} ‖w̄_{j,k} - P w_{j,k}‖^2`. -/
theorem frobenius_sq_sub_mul_binaryDiagMatrix_eq {mt mr Ts : ℕ}
    (Wbar_k : Matrix (Fin mt) (Fin mr) ℂ) (sel_k : Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin Ts) ℂ) (W_k : Matrix (Fin Ts) (Fin mr) ℂ) :
    ‖Wbar_k * binaryDiagMatrix sel_k - P * W_k * binaryDiagMatrix sel_k‖ ^ 2 =
      ∑ j : Fin mr, ((sel_k j : ℕ) : ℝ) * (∑ m : Fin mt, ‖Wbar_k m j - (P * W_k) m j‖ ^ 2) := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Complex.normSq_eq_norm_sq, Matrix.sub_apply, mul_binaryDiagMatrix_entry_pen]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  generalize hx : sel_k j = x
  fin_cases x <;> simp

/-- **Exact streamwise penalty equality on column-masked baseband beamformers (Eq. `(33)`)**:
when `W_k T_k = W_k`, `‖Wbar_k T_k - P W_k‖_F^2 = ∑_j T_k^{[j,j]} ‖w̄_{j,k} - P w_{j,k}‖^2`. -/
theorem frobenius_sq_sub_eq_streamwise_of_masked {mt mr Ts : ℕ}
    (Wbar_k : Matrix (Fin mt) (Fin mr) ℂ) (sel_k : Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin Ts) ℂ) (W_k : Matrix (Fin Ts) (Fin mr) ℂ)
    (hmask : W_k * binaryDiagMatrix sel_k = W_k) :
    ‖Wbar_k * binaryDiagMatrix sel_k - P * W_k‖ ^ 2 =
      ∑ j : Fin mr, ((sel_k j : ℕ) : ℝ) * (∑ m : Fin mt, ‖Wbar_k m j - (P * W_k) m j‖ ^ 2) := by
  have hPW : P * W_k * binaryDiagMatrix sel_k = P * W_k := by rw [Matrix.mul_assoc, hmask]
  conv_lhs => rw [← hPW]
  exact frobenius_sq_sub_mul_binaryDiagMatrix_eq Wbar_k sel_k P W_k

/-- Streamwise penalty surrogate objective of problem `(P3.2)` in Eq. `(34a)`:
`wmmseObjective - (β μ / (2ϱ)) ∑_{k=1}^K ∑_{j=1}^{M_r} T_k^{[j,j]} ‖w̄_{j,k} - P w_{j,k}‖^2`. -/
@[nolint defsWithUnderscore]
def pliSurrogateObj {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (σSq μ β pRF pA ϱ : ℝ) : ℝ :=
  wmmseObjective H Wbar Γ Z sel σSq μ β pRF pA -
    β * μ / (2 * ϱ) *
      ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
        (∑ m : Fin mt, ‖Wbar k m j - (P * W k) m j‖ ^ 2)

theorem pliSurrogateObj_def {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (σSq μ β pRF pA ϱ : ℝ) :
    pliSurrogateObj H Wbar Γ Z sel P W σSq μ β pRF pA ϱ =
      wmmseObjective H Wbar Γ Z sel σSq μ β pRF pA -
        β * μ / (2 * ϱ) *
          ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
            (∑ m : Fin mt, ‖Wbar k m j - (P * W k) m j‖ ^ 2) := by rfl

/-- When every baseband matrix satisfies `W_k T_k = W_k`, the surrogate objective `(P3.2)` equals
the exact penalty objective `(P3.1)` identically. -/
theorem pliSurrogateObj_eq_pliExactPenaltyObj_of_masked {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (hmask : ∀ k : Fin K, W k * binaryDiagMatrix (sel k) = W k)
    (σSq μ β pRF pA ϱ : ℝ) :
    pliSurrogateObj H Wbar Γ Z sel P W σSq μ β pRF pA ϱ =
      pliExactPenaltyObj H Wbar Γ Z sel P W σSq μ β pRF pA ϱ := by
  rw [pliSurrogateObj_def, pliExactPenaltyObj_def]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦
    (frobenius_sq_sub_eq_streamwise_of_masked (Wbar k) (sel k) P (W k) (hmask k)).symm

end PenaltyReformulation

/-! ### 2. Block 1 `{Z_k, Γ_k}` Updates (Eqs. `(35)`–`(36)`) -/

section CombinerAndWeightBlock

/-- **Block 1a combiner optimality (Eq. `(35)`)**: for `0 < σ^2`, `0 ≤ μ`, `0 ≤ β`, and
`Γ_k ⪰ 0`, updating `Z_k` via `optimalCombiner` maximizes `pliSurrogateObj` over all `Z`. -/
theorem pliSurrogateObj_le_optimalCombiner {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin Ts) ℂ) (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    {σSq μ β : ℝ} (hσ : 0 < σSq) (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    (hΓ : ∀ k : Fin K, (Γ k).PosSemidef) (pRF pA ϱ : ℝ) :
    pliSurrogateObj H Wbar Γ Z sel P W σSq μ β pRF pA ϱ ≤
      pliSurrogateObj H Wbar Γ (fun k ↦ optimalCombiner H Wbar sel σSq k)
        sel P W σSq μ β pRF pA ϱ := by
  rw [pliSurrogateObj_def, pliSurrogateObj_def, wmmseObjective_def, wmmseObjective_def]
  have hsum : (∑ k : Fin K, wmmseUserTerm μ (Γ k) (mseMatrix H Wbar sel σSq k (Z k))) ≤
      ∑ k : Fin K,
        wmmseUserTerm μ (Γ k) (mseMatrix H Wbar sel σSq k (optimalCombiner H Wbar sel σSq k)) :=
    Finset.sum_le_sum fun k _ ↦ wmmseUserTerm_le_optimalCombiner H Wbar sel hσ hμ k (hΓ k) (Z k)
  linarith [mul_le_mul_of_nonneg_left hsum hβ]

/-- **Block 1b weight optimality (Eq. `(36)`)**: for `0 < σ^2`, `0 < μ`, `0 ≤ β`, and
`Γ_k ≻ 0`, updating `Γ_k` via `optimalWeightMatrix` maximizes `pliSurrogateObj` over all
positive-definite weights `Γ`. -/
theorem pliSurrogateObj_le_optimalWeightMatrix {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin Ts) ℂ) (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    {σSq μ β : ℝ} (hσ : 0 < σSq) (hμ : 0 < μ) (hβ : 0 ≤ β)
    (hΓ : ∀ k : Fin K, (Γ k).PosDef) (pRF pA ϱ : ℝ) :
    pliSurrogateObj H Wbar Γ Z sel P W σSq μ β pRF pA ϱ ≤
      pliSurrogateObj H Wbar
        (fun k ↦ optimalWeightMatrix μ (mseMatrix H Wbar sel σSq k (Z k)))
        Z sel P W σSq μ β pRF pA ϱ := by
  rw [pliSurrogateObj_def, pliSurrogateObj_def, wmmseObjective_def, wmmseObjective_def]
  have hsum : (∑ k : Fin K, wmmseUserTerm μ (Γ k) (mseMatrix H Wbar sel σSq k (Z k))) ≤
      ∑ k : Fin K,
        wmmseUserTerm μ (optimalWeightMatrix μ (mseMatrix H Wbar sel σSq k (Z k)))
          (mseMatrix H Wbar sel σSq k (Z k)) :=
    Finset.sum_le_sum fun k _ ↦
      wmmseUserTerm_le_optimalWeightMatrix hμ (mseMatrix_posDef H Wbar sel hσ k (Z k)) (hΓ k)
  linarith [mul_le_mul_of_nonneg_left hsum hβ]

end CombinerAndWeightBlock

end Papers.arxiv_2312_15757
