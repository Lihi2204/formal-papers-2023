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

public import Papers.arxiv_2312_15757.SignalModel

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Continuous-Phase WMMSE Reformulation and Subproblems `(P2.1)`–`(P2.3)`

This module formalizes the weighted minimum mean-square error (WMMSE) variational equivalence
between the fully-digital beamforming problem `(P2)` and the block-coordinate problem `(P2.1)`,
together with the closed-form optimal linear MMSE receiver combiners `Z_k^*` and optimal weight
matrices `Γ_k^*` from Sections 3.A–3.B of Zhang–Liu–Wang–Chen–Quek, *"Dynamic MIMO Architecture
Design for Near-Field Communications"* (`arXiv:2312.15757v1`). All results are proved under
standard Lean axioms.

## Main declarations

- **MSE matrix (Eq. `(20)`)**: `mseMatrix`, `mseMatrix_posSemidef`, `mseMatrix_isHermitian`,
  `mseMatrix_posDef`.
- **WMMSE objective `(P2.1)` (Eq. `(21a)`)**: `wmmseUserTerm`, `wmmseObjective`.
- **Optimal MMSE combiner `(P2.2)` (Eqs. `(22a)`–`(23)`)**: `totalCov`, `totalCov_posDef`,
  `optimalCombiner`, `mseMatrix_eq_optimalCombiner_add`, `mseMatrix_optimalCombiner_le`,
  `wmmseUserTerm_le_optimalCombiner`, `mseMatrix_optimalCombiner_eq_inv`,
  `inv_mseMatrix_optimalCombiner`, `logb_det_inv_mseMatrix_optimalCombiner`.
- **Optimal weight matrix `(P2.3)` (Eqs. `(24a)`–`(25)`)**: `optimalWeightMatrix`,
  `optimalWeightMatrix_posDef`, `wmmseUserTerm_optimalWeightMatrix`,
  `wmmseUserTerm_le_optimalWeightMatrix`.
- **Variational equivalence `(P2) ↔ (P2.1)`**: `wmmseObjective_le_hybridObjective_add_offset`,
  `wmmseObjective_optimal_eq_hybridObjective_add_offset`,
  `wmmseObjective_optimal_eq_hybridObjective_of_mu_eq_inv_log_two`.

## Source correspondence

- `NF_MIIMO.tex` (`arXiv:2312.15757v1`, Section 3):
  - Mean-square error matrix `𝔼(Z_k, Wbar_k, T_k)` (Eq. `(20)`, L260–266): `mseMatrix`.
  - WMMSE reformulation `(P2.1)` (Eq. `(21a)`, L269–277): `wmmseUserTerm`, `wmmseObjective`.
  - Combiner subproblem `(P2.2)` and closed-form MMSE combiner `Z_k^*` (Eqs. `(22a)`–`(23)`,
    L284–298): `totalCov`, `optimalCombiner`, `mseMatrix_eq_optimalCombiner_add`,
    `wmmseUserTerm_le_optimalCombiner`.
  - Weight subproblem `(P2.3)` and closed-form weight matrix `Γ_k^*` (Eqs. `(24a)`–`(25)`,
    L303–310): `optimalWeightMatrix`, `wmmseUserTerm_le_optimalWeightMatrix`.

In `(P2.3)` (`wmmseUserTerm`), `Γ_k ≻ 0` is maximized as inherited from `(P2.1)`, since
minimizing `log_2 |Γ_k| - μ Tr(Γ_k F_k)` is unbounded below as `Γ_k → 0`. Differentiating
`log_2 |Γ_k| = ln |Γ_k| / ln 2` with respect to `Γ_k ≻ 0` yields the global maximizer
`optimalWeightMatrix μ F_k = (μ ln 2)⁻¹ F_k⁻¹`.
-/

public section

noncomputable section

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_15757

/-! ### 1. Mean-Square Error Matrix (Eq. `(20)`) -/

section MSEMatrix

/-- Mean-square error (MSE) matrix `𝔼(Z_k, Wbar_k, T_k)` at user `k` in Eq. `(20)`:
`Z_kᴴ Q_k Z_k + (I - Z_kᴴ H_k Wbar_k T_k)(I - Z_kᴴ H_k Wbar_k T_k)ᴴ`. -/
@[nolint defsWithUnderscore]
def mseMatrix {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    (σSq : ℝ) (k : Fin K) (Zk : Matrix (Fin mr) (Fin mr) ℂ) :
    Matrix (Fin mr) (Fin mr) ℂ :=
  Zkᴴ * interferenceNoiseCov H (fun j ↦ Wbar j * binaryDiagMatrix (sel j)) σSq k * Zk +
    (1 - Zkᴴ * H k * Wbar k * binaryDiagMatrix (sel k)) *
      (1 - Zkᴴ * H k * Wbar k * binaryDiagMatrix (sel k))ᴴ

theorem mseMatrix_def {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    (σSq : ℝ) (k : Fin K) (Zk : Matrix (Fin mr) (Fin mr) ℂ) :
    mseMatrix H Wbar sel σSq k Zk =
      Zkᴴ * interferenceNoiseCov H (fun j ↦ Wbar j * binaryDiagMatrix (sel j)) σSq k * Zk +
        (1 - Zkᴴ * H k * Wbar k * binaryDiagMatrix (sel k)) *
          (1 - Zkᴴ * H k * Wbar k * binaryDiagMatrix (sel k))ᴴ := by rfl

@[simp]
theorem mseMatrix_apply {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    (σSq : ℝ) (k : Fin K) (Zk : Matrix (Fin mr) (Fin mr) ℂ) (i j : Fin mr) :
    mseMatrix H Wbar sel σSq k Zk i j =
      ((Zkᴴ * interferenceNoiseCov H (fun l ↦ Wbar l * binaryDiagMatrix (sel l)) σSq k * Zk +
        (1 - Zkᴴ * H k * Wbar k * binaryDiagMatrix (sel k)) *
          (1 - Zkᴴ * H k * Wbar k * binaryDiagMatrix (sel k))ᴴ :
            Matrix (Fin mr) (Fin mr) ℂ)) i j := by rfl

/-- When `0 < σ^2`, the MSE matrix `𝔼(Z_k, Wbar_k, T_k)` is Hermitian positive semidefinite. -/
theorem mseMatrix_posSemidef {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) (Zk : Matrix (Fin mr) (Fin mr) ℂ) :
    (mseMatrix H Wbar sel σSq k Zk).PosSemidef := by
  rw [mseMatrix_def]
  have hQ := interferenceNoiseCov_posDef H (fun j ↦ Wbar j * binaryDiagMatrix (sel j)) hσ k
  exact (hQ.posSemidef.conjTranspose_mul_mul_same Zk).add
    (Matrix.posSemidef_self_mul_conjTranspose _)

/-- When `0 < σ^2`, the MSE matrix `𝔼(Z_k, Wbar_k, T_k)` is Hermitian. -/
theorem mseMatrix_isHermitian {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) (Zk : Matrix (Fin mr) (Fin mr) ℂ) :
    (mseMatrix H Wbar sel σSq k Zk).IsHermitian :=
  (mseMatrix_posSemidef H Wbar sel hσ k Zk).isHermitian

/-- When `0 < σ^2`, the MSE matrix `𝔼(Z_k, Wbar_k, T_k)` is strictly positive definite for every
combiner `Z_k`, ensuring invertibility in Eq. `(25)`. -/
theorem mseMatrix_posDef {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) (Zk : Matrix (Fin mr) (Fin mr) ℂ) :
    (mseMatrix H Wbar sel σSq k Zk).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (mseMatrix_isHermitian H Wbar sel hσ k Zk) ?_
  intro v hv
  let F : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun j ↦ Wbar j * binaryDiagMatrix (sel j)
  let Q := interferenceNoiseCov H F σSq k
  let B := H k * Wbar k * binaryDiagMatrix (sel k)
  let M₁ := Zkᴴ * Q * Zk
  let M₂ := (1 - Zkᴴ * B) * (1 - Zkᴴ * B)ᴴ
  have hQ : Q.PosDef := interferenceNoiseCov_posDef H F hσ k
  have hM₁ : M₁.PosSemidef := hQ.posSemidef.conjTranspose_mul_mul_same Zk
  have hM₂ : M₂.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose (1 - Zkᴴ * B)
  have hmse : mseMatrix H Wbar sel σSq k Zk = M₁ + M₂ := by
    rw [mseMatrix_def]
    simp only [M₁, M₂, Q, B, F, Matrix.mul_assoc]
  rw [hmse, Matrix.add_mulVec, dotProduct_add]
  by_cases h2 : star v ⬝ᵥ (M₂ *ᵥ v) = 0
  · have hM₂v : M₂ *ᵥ v = 0 := hM₂.dotProduct_mulVec_zero_iff.mp h2
    have hnorm0 : star ((1 - Zkᴴ * B)ᴴ *ᵥ v) ⬝ᵥ ((1 - Zkᴴ * B)ᴴ *ᵥ v) = 0 := by
      let A := 1 - Zkᴴ * B
      have hM₂_mul : (A * Aᴴ) *ᵥ v = 0 := hM₂v
      calc star (Aᴴ *ᵥ v) ⬝ᵥ (Aᴴ *ᵥ v)
          = (star v ᵥ* Aᴴᴴ) ⬝ᵥ (Aᴴ *ᵥ v) := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ (Aᴴᴴ *ᵥ (Aᴴ *ᵥ v)) :=
              (Matrix.dotProduct_mulVec (star v) Aᴴᴴ (Aᴴ *ᵥ v)).symm
        _ = star v ⬝ᵥ ((A * Aᴴ) *ᵥ v) := by
              rw [Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hM₂_mul, dotProduct_zero]
    have h1Av : (1 - Zkᴴ * B)ᴴ *ᵥ v = 0 := dotProduct_star_self_eq_zero.mp hnorm0
    have hZkv_ne : Zk *ᵥ v ≠ 0 := by
      intro hZkv
      have hv_eq : v = Bᴴ *ᵥ (Zk *ᵥ v) := by
        have hsub : (1 - Bᴴ * Zk) *ᵥ v = 0 := by
          simpa [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h1Av
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero] at hsub
        exact hsub
      rw [hZkv, Matrix.mulVec_zero] at hv_eq
      exact hv hv_eq
    have hM₁_eq : star v ⬝ᵥ (M₁ *ᵥ v) = star (Zk *ᵥ v) ⬝ᵥ (Q *ᵥ (Zk *ᵥ v)) := by
      simp only [M₁, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star]
    rw [h2, add_zero, hM₁_eq]
    exact hQ.dotProduct_mulVec_pos hZkv_ne
  · have hpos2 : 0 < star v ⬝ᵥ (M₂ *ᵥ v) :=
      lt_of_le_of_ne (hM₂.dotProduct_mulVec_nonneg v) (Ne.symm h2)
    exact add_pos_of_nonneg_of_pos (hM₁.dotProduct_mulVec_nonneg v) hpos2

end MSEMatrix

/-! ### 2. WMMSE Objective `(P2.1)` (Eq. `(21a)`) -/

section WMMSEObjective

/-- Per-user WMMSE variational term `log_2(Re det Γ_k) + μ M_r - μ Re Tr(Γ_k F_k)` in Eq. `(21a)`.
-/
@[nolint defsWithUnderscore]
def wmmseUserTerm {mr : ℕ} (μ : ℝ) (Γk Fk : Matrix (Fin mr) (Fin mr) ℂ) : ℝ :=
  Real.logb 2 (Γk.det).re + μ * (mr : ℝ) - μ * (Γk * Fk).trace.re

theorem wmmseUserTerm_def {mr : ℕ} (μ : ℝ) (Γk Fk : Matrix (Fin mr) (Fin mr) ℂ) :
    wmmseUserTerm μ Γk Fk =
      Real.logb 2 (Γk.det).re + μ * (mr : ℝ) - μ * (Γk * Fk).trace.re := by rfl

/-- Full WMMSE objective of problem `(P2.1)` in Eq. `(21a)`:
`β ∑_{k=1}^K [log_2(Re det Γ_k) + μ M_r - μ Re Tr(Γ_k 𝔼_k)] - (1 - β) P_h`. -/
@[nolint defsWithUnderscore]
def wmmseObjective {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2) (σSq μ β pRF pA : ℝ) : ℝ :=
  β * (∑ k : Fin K, wmmseUserTerm μ (Γ k) (mseMatrix H Wbar sel σSq k (Z k))) -
    (1 - β) * hardwarePower mt pRF pA (activeStreamCount sel)

theorem wmmseObjective_def {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2) (σSq μ β pRF pA : ℝ) :
    wmmseObjective H Wbar Γ Z sel σSq μ β pRF pA =
      β * (∑ k : Fin K, wmmseUserTerm μ (Γ k) (mseMatrix H Wbar sel σSq k (Z k))) -
        (1 - β) * hardwarePower mt pRF pA (activeStreamCount sel) := by rfl

end WMMSEObjective

/-! ### 3. Optimal Linear MMSE Combiner `Z_k^*` and `(P2.2)` Optimality (Eqs. `(22a)`–`(23)`) -/

section OptimalCombiner

/-- Total received signal-plus-interference-plus-noise covariance at user `k`:
`R_k = Q_k + (H_k F_k)(H_k F_k)ᴴ`. -/
@[nolint defsWithUnderscore]
def totalCov {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (σSq : ℝ) (k : Fin K) :
    Matrix (Fin mr) (Fin mr) ℂ :=
  interferenceNoiseCov H F σSq k + userGram (H k) (F k)

theorem totalCov_def {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (σSq : ℝ) (k : Fin K) :
    totalCov H F σSq k = interferenceNoiseCov H F σSq k + userGram (H k) (F k) := by rfl

@[simp]
theorem totalCov_apply {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (σSq : ℝ) (k : Fin K) (i j : Fin mr) :
    totalCov H F σSq k i j =
      interferenceNoiseCov H F σSq k i j + userGram (H k) (F k) i j := by rfl

/-- When `0 < σ^2`, `totalCov H F σSq k` is Hermitian positive definite. -/
theorem totalCov_posDef {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (F : Fin K → Matrix (Fin mt) (Fin mr) ℂ) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    (totalCov H F σSq k).PosDef :=
  (interferenceNoiseCov_posDef H F hσ k).add_posSemidef (userGram_posSemidef (H k) (F k))

/-- Closed-form optimal linear MMSE receiver combiner `Z_k^*` in Eq. `(23)`:
`Z_k^* = (Q_k + H_k Wbar_k T_k T_kᴴ Wbar_kᴴ H_kᴴ)⁻¹ H_k Wbar_k T_k`. -/
@[nolint defsWithUnderscore]
def optimalCombiner {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    (σSq : ℝ) (k : Fin K) : Matrix (Fin mr) (Fin mr) ℂ :=
  (totalCov H (fun j ↦ Wbar j * binaryDiagMatrix (sel j)) σSq k)⁻¹ *
    (H k * Wbar k * binaryDiagMatrix (sel k))

theorem optimalCombiner_def {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    (σSq : ℝ) (k : Fin K) :
    optimalCombiner H Wbar sel σSq k =
      (totalCov H (fun j ↦ Wbar j * binaryDiagMatrix (sel j)) σSq k)⁻¹ *
        (H k * Wbar k * binaryDiagMatrix (sel k)) := by rfl

@[simp]
theorem optimalCombiner_apply {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    (σSq : ℝ) (k : Fin K) (i j : Fin mr) :
    optimalCombiner H Wbar sel σSq k i j =
      ((totalCov H (fun l ↦ Wbar l * binaryDiagMatrix (sel l)) σSq k)⁻¹ *
        (H k * Wbar k * binaryDiagMatrix (sel k))) i j := by rfl

/-- Exact quadratic completion-of-squares identity for the MSE matrix around `Z_k^*`:
`𝔼(Z_k) = 𝔼(Z_k^*) + (Z_k - Z_k^*)ᴴ R_k (Z_k - Z_k^*)`. -/
theorem mseMatrix_eq_optimalCombiner_add {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) (Zk : Matrix (Fin mr) (Fin mr) ℂ) :
    mseMatrix H Wbar sel σSq k Zk =
      mseMatrix H Wbar sel σSq k (optimalCombiner H Wbar sel σSq k) +
        (Zk - optimalCombiner H Wbar sel σSq k)ᴴ *
          totalCov H (fun j ↦ Wbar j * binaryDiagMatrix (sel j)) σSq k *
          (Zk - optimalCombiner H Wbar sel σSq k) := by
  let F : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun j ↦ Wbar j * binaryDiagMatrix (sel j)
  let B : Matrix (Fin mr) (Fin mr) ℂ := H k * Wbar k * binaryDiagMatrix (sel k)
  let Q := interferenceNoiseCov H F σSq k
  let R := totalCov H F σSq k
  let Zstar := optimalCombiner H Wbar sel σSq k
  have hR : R.PosDef := totalCov_posDef H F hσ k
  have hR_unit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hR_eq : R = Q + B * Bᴴ := by
    dsimp only [R, Q, B, F]
    rw [totalCov_def, userGram_def]
    simp only [Matrix.mul_assoc]
  have hZ_eq : Zstar = R⁻¹ * B := by rfl
  have hRZ : R * Zstar = B := by
    rw [hZ_eq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_unit, Matrix.one_mul]
  have hZR : Zstarᴴ * R = Bᴴ := by
    calc Zstarᴴ * R = Bᴴ * (R⁻¹)ᴴ * R := by rw [hZ_eq, Matrix.conjTranspose_mul]
      _ = Bᴴ * R⁻¹ * R := by rw [hR.inv.isHermitian.eq]
      _ = Bᴴ * (R⁻¹ * R) := by rw [Matrix.mul_assoc]
      _ = Bᴴ := by rw [Matrix.nonsing_inv_mul R hR_unit, Matrix.mul_one]
  have hexpand : ∀ X : Matrix (Fin mr) (Fin mr) ℂ,
      mseMatrix H Wbar sel σSq k X = Xᴴ * R * X - Xᴴ * B - Bᴴ * X + 1 := by
    intro X
    rw [mseMatrix_def]
    have hX_assoc : Xᴴ * H k * Wbar k * binaryDiagMatrix (sel k) = Xᴴ * B := by
      simp only [B, Matrix.mul_assoc]
    change Xᴴ * Q * X + (1 - Xᴴ * H k * Wbar k * binaryDiagMatrix (sel k)) *
      (1 - Xᴴ * H k * Wbar k * binaryDiagMatrix (sel k))ᴴ = Xᴴ * R * X - Xᴴ * B - Bᴴ * X + 1
    rw [hX_assoc, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hR_eq]
    noncomm_ring
  have hquad : (Zk - Zstar)ᴴ * R * (Zk - Zstar) =
      Zkᴴ * R * Zk - Zkᴴ * (R * Zstar) - (Zstarᴴ * R) * Zk + (Zstarᴴ * R) * Zstar := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  have hZB_symm : Zstarᴴ * B = Bᴴ * Zstar := by
    calc Zstarᴴ * B = Zstarᴴ * (R * Zstar) := by rw [hRZ]
      _ = (Zstarᴴ * R) * Zstar := by rw [Matrix.mul_assoc]
      _ = Bᴴ * Zstar := by rw [hZR]
  rw [hexpand Zk, hexpand Zstar]
  change Zkᴴ * R * Zk - Zkᴴ * B - Bᴴ * Zk + 1 =
    Zstarᴴ * R * Zstar - Zstarᴴ * B - Bᴴ * Zstar + 1 + (Zk - Zstar)ᴴ * R * (Zk - Zstar)
  rw [hquad, hRZ, hZR, hZB_symm]
  noncomm_ring

/-- Loewner matrix dominance `𝔼(Z_k^*) ≤ 𝔼(Z_k)` for every receiver combiner `Z_k`. -/
theorem mseMatrix_optimalCombiner_le {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) (Zk : Matrix (Fin mr) (Fin mr) ℂ) :
    mseMatrix H Wbar sel σSq k (optimalCombiner H Wbar sel σSq k) ≤
      mseMatrix H Wbar sel σSq k Zk := by
  rw [Matrix.le_iff, mseMatrix_eq_optimalCombiner_add H Wbar sel hσ k Zk, add_sub_cancel_left]
  exact (totalCov_posDef H _ hσ k).posSemidef.conjTranspose_mul_mul_same _

private lemma posSemidef_mul_trace_re_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  have hAh := hA.isHermitian
  let U : Matrix (Fin n) (Fin n) ℂ := hAh.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues)
  have hA_spec : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hAh.spectral_theorem
  have htr : (A * B).trace = (D * (Uᴴ * B * U)).trace := by
    rw [hA_spec]
    calc (U * D * Uᴴ * B).trace
        = (U * (D * (Uᴴ * B))).trace := by simp only [Matrix.mul_assoc]
      _ = (D * (Uᴴ * B) * U).trace := Matrix.trace_mul_comm U (D * (Uᴴ * B))
      _ = (D * (Uᴴ * B * U)).trace := by simp only [Matrix.mul_assoc]
  have hUBU : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  have hdiag_eq : ∀ i : Fin n,
      (D * (Uᴴ * B * U)) i i = ((hAh.eigenvalues i : ℝ) : ℂ) * (Uᴴ * B * U) i i := by
    intro i
    simp only [Matrix.mul_apply, D, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Matrix.diag_apply, hdiag_eq i, Complex.re_ofReal_mul]
  have hdiag_nonneg := Complex.nonneg_iff.mp (hUBU.diag_nonneg (i := i))
  exact mul_nonneg (hA.eigenvalues_nonneg i) hdiag_nonneg.1

/-- Combiner subproblem `(P2.2)` global optimality (Eq. `(22a)`–`(23)`): for `0 ≤ μ`, `Γ_k ⪰ 0`,
and `0 < σ^2`, `Z_k^*` maximizes the user WMMSE objective over all combiners `Z_k`. -/
theorem wmmseUserTerm_le_optimalCombiner {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    {σSq μ : ℝ} (hσ : 0 < σSq) (hμ : 0 ≤ μ) (k : Fin K)
    {Γk : Matrix (Fin mr) (Fin mr) ℂ} (hΓ : Γk.PosSemidef)
    (Zk : Matrix (Fin mr) (Fin mr) ℂ) :
    wmmseUserTerm μ Γk (mseMatrix H Wbar sel σSq k Zk) ≤
      wmmseUserTerm μ Γk (mseMatrix H Wbar sel σSq k (optimalCombiner H Wbar sel σSq k)) := by
  let Estar := mseMatrix H Wbar sel σSq k (optimalCombiner H Wbar sel σSq k)
  let Ek := mseMatrix H Wbar sel σSq k Zk
  have hdiff_psd : (Ek - Estar).PosSemidef :=
    Matrix.le_iff.mp (mseMatrix_optimalCombiner_le H Wbar sel hσ k Zk)
  have htr_nonneg : 0 ≤ (Γk * (Ek - Estar)).trace.re :=
    posSemidef_mul_trace_re_nonneg hΓ hdiff_psd
  have htr_le : (Γk * Estar).trace.re ≤ (Γk * Ek).trace.re := by
    have hsub : Γk * (Ek - Estar) = Γk * Ek - Γk * Estar := Matrix.mul_sub _ _ _
    rw [hsub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at htr_nonneg
    exact htr_nonneg
  rw [wmmseUserTerm_def, wmmseUserTerm_def]
  have hmul_le : μ * (Γk * Estar).trace.re ≤ μ * (Γk * Ek).trace.re :=
    mul_le_mul_of_nonneg_left htr_le hμ
  linarith

/-- Matrix inversion / push-through identity at the optimal MMSE combiner `Z_k^*`:
`(I + (H_k F_k)ᴴ Q_k⁻¹ H_k F_k) 𝔼(Z_k^*) = I`. -/
theorem mseMatrix_optimalCombiner_eq_inv {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    let F := fun j ↦ Wbar j * binaryDiagMatrix (sel j)
    (1 + (H k * F k)ᴴ * (interferenceNoiseCov H F σSq k)⁻¹ * (H k * F k)) *
      mseMatrix H Wbar sel σSq k (optimalCombiner H Wbar sel σSq k) = 1 := by
  dsimp only
  let F : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun j ↦ Wbar j * binaryDiagMatrix (sel j)
  let B : Matrix (Fin mr) (Fin mr) ℂ := H k * F k
  let Q := interferenceNoiseCov H F σSq k
  let R := totalCov H F σSq k
  let Zstar := optimalCombiner H Wbar sel σSq k
  have hQ : Q.PosDef := interferenceNoiseCov_posDef H F hσ k
  have hR : R.PosDef := totalCov_posDef H F hσ k
  have hQ_unit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hR_unit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hR_eq : R = Q + B * Bᴴ := by
    dsimp only [R, Q, B, F]
    rw [totalCov_def, userGram_def]
  have hZ_eq : Zstar = R⁻¹ * B := by
    dsimp only [Zstar, R, B, F]
    rw [optimalCombiner_def, Matrix.mul_assoc]
  have hEstar : mseMatrix H Wbar sel σSq k Zstar = 1 - Bᴴ * R⁻¹ * B := by
    have hRZ : R * Zstar = B := by
      rw [hZ_eq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_unit, Matrix.one_mul]
    have hZR : Zstarᴴ * R = Bᴴ := by
      calc Zstarᴴ * R = Bᴴ * (R⁻¹)ᴴ * R := by rw [hZ_eq, Matrix.conjTranspose_mul]
        _ = Bᴴ * R⁻¹ * R := by rw [hR.inv.isHermitian.eq]
        _ = Bᴴ * (R⁻¹ * R) := by rw [Matrix.mul_assoc]
        _ = Bᴴ := by rw [Matrix.nonsing_inv_mul R hR_unit, Matrix.mul_one]
    rw [mseMatrix_def]
    have hZ_assoc : Zstarᴴ * H k * Wbar k * binaryDiagMatrix (sel k) = Zstarᴴ * B := by
      simp only [B, F, Matrix.mul_assoc]
    change Zstarᴴ * Q * Zstar + (1 - Zstarᴴ * H k * Wbar k * binaryDiagMatrix (sel k)) *
      (1 - Zstarᴴ * H k * Wbar k * binaryDiagMatrix (sel k))ᴴ = 1 - Bᴴ * R⁻¹ * B
    rw [hZ_assoc, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have hsplit : Zstarᴴ * Q * Zstar + (1 - Zstarᴴ * B) * (1 - Bᴴ * Zstar) =
        Zstarᴴ * (Q + B * Bᴴ) * Zstar - Zstarᴴ * B - Bᴴ * Zstar + 1 := by
      noncomm_ring
    have hZterm1 : Zstarᴴ * R * Zstar = Bᴴ * R⁻¹ * B := by
      rw [hZR, hZ_eq, Matrix.mul_assoc]
    have hZterm2 : Zstarᴴ * B = Bᴴ * R⁻¹ * B := by
      calc Zstarᴴ * B = Zstarᴴ * (R * Zstar) := by rw [hRZ]
        _ = (Zstarᴴ * R) * Zstar := by rw [Matrix.mul_assoc]
        _ = Bᴴ * R⁻¹ * B := hZterm1
    have hZterm3 : Bᴴ * Zstar = Bᴴ * R⁻¹ * B := by
      rw [hZ_eq, Matrix.mul_assoc]
    rw [hsplit, ← hR_eq, hZterm1, hZterm2, hZterm3]
    noncomm_ring
  change (1 + Bᴴ * Q⁻¹ * B) * mseMatrix H Wbar sel σSq k Zstar = 1
  rw [hEstar]
  have halg : (1 + Bᴴ * Q⁻¹ * B) * (1 - Bᴴ * R⁻¹ * B) =
      1 + Bᴴ * (Q⁻¹ - R⁻¹ - Q⁻¹ * (B * Bᴴ) * R⁻¹) * B := by
    noncomm_ring
  have hwood : Q⁻¹ - R⁻¹ - Q⁻¹ * (B * Bᴴ) * R⁻¹ = 0 := by
    have h1 : Q⁻¹ * (R - Q - B * Bᴴ) * R⁻¹ = Q⁻¹ - R⁻¹ - Q⁻¹ * (B * Bᴴ) * R⁻¹ := by
      calc Q⁻¹ * (R - Q - B * Bᴴ) * R⁻¹
          = (Q⁻¹ * R) * R⁻¹ - (Q⁻¹ * Q) * R⁻¹ - Q⁻¹ * (B * Bᴴ) * R⁻¹ := by noncomm_ring
        _ = Q⁻¹ * (R * R⁻¹) - 1 * R⁻¹ - Q⁻¹ * (B * Bᴴ) * R⁻¹ := by
              rw [Matrix.mul_assoc Q⁻¹ R R⁻¹, Matrix.nonsing_inv_mul Q hQ_unit]
        _ = Q⁻¹ - R⁻¹ - Q⁻¹ * (B * Bᴴ) * R⁻¹ := by
              rw [Matrix.mul_nonsing_inv R hR_unit, Matrix.mul_one, Matrix.one_mul]
    rw [← h1, hR_eq]
    simp
  rw [halg, hwood]
  simp

/-- Closed-form inverse of the optimal MSE matrix:
`𝔼(Z_k^*)⁻¹ = I + (H_k F_k)ᴴ Q_k⁻¹ H_k F_k`. -/
theorem inv_mseMatrix_optimalCombiner {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    let F := fun j ↦ Wbar j * binaryDiagMatrix (sel j)
    (mseMatrix H Wbar sel σSq k (optimalCombiner H Wbar sel σSq k))⁻¹ =
      1 + (H k * F k)ᴴ * (interferenceNoiseCov H F σSq k)⁻¹ * (H k * F k) :=
  Matrix.inv_eq_left_inv (mseMatrix_optimalCombiner_eq_inv H Wbar sel hσ k)

/-- Determinant identity connecting the optimal MSE matrix to the user achievable rate:
`log_2(Re det(𝔼(Z_k^*)⁻¹)) = R_k`. -/
theorem logb_det_inv_mseMatrix_optimalCombiner {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    Real.logb 2
        (((mseMatrix H Wbar sel σSq k (optimalCombiner H Wbar sel σSq k))⁻¹).det).re =
      achievableRate H (fun j ↦ Wbar j * binaryDiagMatrix (sel j)) σSq k := by
  let F : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun j ↦ Wbar j * binaryDiagMatrix (sel j)
  rw [inv_mseMatrix_optimalCombiner H Wbar sel hσ k, achievableRate_def]
  have hcomm :
      (1 + (H k * F k)ᴴ * (interferenceNoiseCov H F σSq k)⁻¹ * (H k * F k)).det =
        (1 + (interferenceNoiseCov H F σSq k)⁻¹ * userGram (H k) (F k)).det := by
    calc (1 + (H k * F k)ᴴ * (interferenceNoiseCov H F σSq k)⁻¹ * (H k * F k)).det
        = (1 + (H k * F k)ᴴ * ((interferenceNoiseCov H F σSq k)⁻¹ * (H k * F k))).det := by
            simp only [Matrix.mul_assoc]
      _ = (1 + ((interferenceNoiseCov H F σSq k)⁻¹ * (H k * F k)) * (H k * F k)ᴴ).det :=
            Matrix.det_one_add_mul_comm _ _
      _ = (1 + (interferenceNoiseCov H F σSq k)⁻¹ * userGram (H k) (F k)).det := by
            rw [userGram_def, Matrix.mul_assoc]
  exact congrArg (fun z : ℂ ↦ Real.logb 2 z.re) hcomm

end OptimalCombiner

/-! ### 4. Optimal Weight Matrix `Γ_k^*` and `(P2.3)` Optimality (Eqs. `(24a)`–`(25)`) -/

section OptimalWeight

/-- Optimal auxiliary weight matrix `Γ_k^* = (μ ln 2)⁻¹ F_k⁻¹` maximizing `(P2.1)` over `Γ_k ≻ 0`
for fixed `F_k = 𝔼(Z_k, Wbar_k, T_k)`, repairing Eq. `(25)` of `arXiv:2312.15757v1` (which omits
`1 / ln 2` from differentiating `log_2 |Γ_k| = ln |Γ_k| / ln 2` and writes `min` instead of
`max` in `(24a)`). -/
@[nolint defsWithUnderscore]
def optimalWeightMatrix {mr : ℕ} (μ : ℝ) (Fk : Matrix (Fin mr) (Fin mr) ℂ) :
    Matrix (Fin mr) (Fin mr) ℂ :=
  (((μ * Real.log 2)⁻¹ : ℝ) : ℂ) • Fk⁻¹

theorem optimalWeightMatrix_def {mr : ℕ} (μ : ℝ) (Fk : Matrix (Fin mr) (Fin mr) ℂ) :
    optimalWeightMatrix μ Fk = (((μ * Real.log 2)⁻¹ : ℝ) : ℂ) • Fk⁻¹ := by rfl

@[simp]
theorem optimalWeightMatrix_apply {mr : ℕ} (μ : ℝ) (Fk : Matrix (Fin mr) (Fin mr) ℂ)
    (i j : Fin mr) :
    optimalWeightMatrix μ Fk i j = (((μ * Real.log 2)⁻¹ : ℝ) : ℂ) * Fk⁻¹ i j := by rfl

/-- When `0 < μ` and `F_k ≻ 0`, `Γ_k^* = (μ ln 2)⁻¹ F_k⁻¹` is Hermitian positive definite. -/
theorem optimalWeightMatrix_posDef {mr : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {Fk : Matrix (Fin mr) (Fin mr) ℂ} (hF : Fk.PosDef) :
    (optimalWeightMatrix μ Fk).PosDef := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < (μ * Real.log 2)⁻¹ := inv_pos.mpr (mul_pos hμ hlog2)
  exact hF.inv.smul (Complex.zero_lt_real.mpr hc)

private lemma posDef_det_re_pos {mr : ℕ} {M : Matrix (Fin mr) (Fin mr) ℂ}
    (hM : M.PosDef) : 0 < M.det.re := by
  have hprod : M.det = ((∏ i, hM.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues]
    push_cast; rfl
  rw [hprod, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hM.eigenvalues_pos i

private lemma posDef_det_eq_ofReal_re {mr : ℕ} {M : Matrix (Fin mr) (Fin mr) ℂ}
    (hM : M.PosDef) : M.det = (M.det.re : ℂ) := by
  have hprod : M.det = ((∏ i, hM.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues]
    push_cast; rfl
  rw [hprod, Complex.ofReal_re]

/-- Exact evaluation of the per-user WMMSE objective at the optimal weight matrix `Γ_k^*`. -/
theorem wmmseUserTerm_optimalWeightMatrix {mr : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {Fk : Matrix (Fin mr) (Fin mr) ℂ} (hF : Fk.PosDef) :
    wmmseUserTerm μ (optimalWeightMatrix μ Fk) Fk =
      Real.logb 2 (Fk⁻¹.det).re + μ * (mr : ℝ) -
        (mr : ℝ) / Real.log 2 - (mr : ℝ) * Real.logb 2 (μ * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hμlog2 : 0 < μ * Real.log 2 := mul_pos hμ hlog2
  let c : ℝ := (μ * Real.log 2)⁻¹
  have hc : 0 < c := inv_pos.mpr hμlog2
  have hFinv_pd : Fk⁻¹.PosDef := hF.inv
  have hFinv_det_pos : 0 < (Fk⁻¹.det).re := posDef_det_re_pos hFinv_pd
  have hFinv_det_real : Fk⁻¹.det = ((Fk⁻¹.det).re : ℂ) := posDef_det_eq_ofReal_re hFinv_pd
  have hdet : ((optimalWeightMatrix μ Fk).det).re = c ^ mr * (Fk⁻¹.det).re := by
    rw [optimalWeightMatrix_def, Matrix.det_smul, Fintype.card_fin]
    change (((c : ℂ) ^ mr) * Fk⁻¹.det).re = c ^ mr * (Fk⁻¹.det).re
    rw [hFinv_det_real, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_re]
  have hlog_det : Real.logb 2 ((optimalWeightMatrix μ Fk).det).re =
      Real.logb 2 (Fk⁻¹.det).re - (mr : ℝ) * Real.logb 2 (μ * Real.log 2) := by
    rw [hdet, Real.logb_mul (pow_ne_zero mr hc.ne') hFinv_det_pos.ne', Real.logb_pow]
    have hlog_c : Real.logb 2 c = -Real.logb 2 (μ * Real.log 2) := Real.logb_inv 2 (μ * Real.log 2)
    rw [hlog_c]
    ring
  have hF_unit : IsUnit Fk.det := (Matrix.isUnit_iff_isUnit_det Fk).mp hF.isUnit
  have htr : ((optimalWeightMatrix μ Fk) * Fk).trace.re = c * (mr : ℝ) := by
    rw [optimalWeightMatrix_def, Matrix.smul_mul, Matrix.nonsing_inv_mul Fk hF_unit,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    change ((c : ℂ) * (mr : ℂ)).re = c * (mr : ℝ)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_re]
  rw [wmmseUserTerm_def, hlog_det, htr]
  have hμc : μ * (c * (mr : ℝ)) = (mr : ℝ) / Real.log 2 := by
    dsimp only [c]
    field_simp [hμ.ne', hlog2.ne']
  rw [hμc]
  ring

/-- Weight subproblem `(P2.3)` global optimality (Eqs. `(24a)`–`(25)`): for `0 < μ`, `F_k ≻ 0`,
and `Γ_k ≻ 0`, `Γ_k^* = (μ ln 2)⁻¹ F_k⁻¹` globally maximizes `wmmseUserTerm μ Γ_k F_k`. -/
theorem wmmseUserTerm_le_optimalWeightMatrix {mr : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {Fk Γk : Matrix (Fin mr) (Fin mr) ℂ} (hF : Fk.PosDef) (hΓ : Γk.PosDef) :
    wmmseUserTerm μ Γk Fk ≤ wmmseUserTerm μ (optimalWeightMatrix μ Fk) Fk := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hμlog2 : 0 < μ * Real.log 2 := mul_pos hμ hlog2
  have hFh := hF.isHermitian
  let U : Matrix (Fin mr) (Fin mr) ℂ := hFh.eigenvectorUnitary
  let d : Fin mr → ℝ := hFh.eigenvalues
  have hd_pos : ∀ i : Fin mr, 0 < d i := hF.eigenvalues_pos
  have hUUh : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hU_unit : IsUnit U := by
    refine (Matrix.isUnit_iff_isUnit_det U).mpr (Ne.isUnit fun h0 ↦ ?_)
    have h1 := congrArg Matrix.det hUUh
    simp [Matrix.det_mul, h0] at h1
  let Dsqrt : Matrix (Fin mr) (Fin mr) ℂ :=
    Matrix.diagonal fun i ↦ ((Real.sqrt (d i) : ℝ) : ℂ)
  have hDsqrt_pd : Dsqrt.PosDef :=
    Matrix.PosDef.diagonal fun i ↦ Complex.zero_lt_real.mpr (Real.sqrt_pos.mpr (hd_pos i))
  have hDsqrt_unit : IsUnit Dsqrt := hDsqrt_pd.isUnit
  have hDsqrt_herm : Dsqrtᴴ = Dsqrt := hDsqrt_pd.isHermitian.eq
  have hDsqrt_sq : Dsqrt * Dsqrt = Matrix.diagonal (RCLike.ofReal ∘ d) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hd_pos i).le]
  have hF_eq : Fk = U * (Dsqrt * Dsqrt) * Uᴴ := by
    rw [hDsqrt_sq]
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hFh.spectral_theorem
  let M : Matrix (Fin mr) (Fin mr) ℂ := Dsqrt * (Uᴴ * Γk * U) * Dsqrt
  have hUGU_pd : (Uᴴ * Γk * U).PosDef := by
    simpa [star_eq_conjTranspose] using hU_unit.posDef_star_left_conjugate_iff.mpr hΓ
  have hM_pd : M.PosDef := by
    have h := hDsqrt_unit.posDef_star_left_conjugate_iff.mpr hUGU_pd
    simpa [M, star_eq_conjTranspose, hDsqrt_herm] using h
  let ev : Fin mr → ℝ := hM_pd.isHermitian.eigenvalues
  have hev_pos : ∀ i : Fin mr, 0 < ev i := hM_pd.eigenvalues_pos
  have hM_det : M.det.re = Γk.det.re * Fk.det.re := by
    have hdet1 : M.det = Γk.det * Fk.det := by
      calc M.det = Dsqrt.det * (Uᴴ * Γk * U).det * Dsqrt.det := by
            simp only [M, Matrix.det_mul]
        _ = Dsqrt.det * (Uᴴ.det * Γk.det * U.det) * Dsqrt.det := by
              simp only [Matrix.det_mul]
        _ = Γk.det * (U.det * (Dsqrt.det * Dsqrt.det) * Uᴴ.det) := by ring
        _ = Γk.det * (U * (Dsqrt * Dsqrt) * Uᴴ).det := by simp only [Matrix.det_mul]
        _ = Γk.det * Fk.det := by rw [hF_eq]
    have hΓr : Γk.det = (Γk.det.re : ℂ) := posDef_det_eq_ofReal_re hΓ
    have hFr : Fk.det = (Fk.det.re : ℂ) := posDef_det_eq_ofReal_re hF
    rw [hdet1, hΓr, hFr, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_re]
  have hM_det_eig : M.det.re = ∏ i : Fin mr, ev i := by
    have hprod : M.det = ((∏ i : Fin mr, ev i : ℝ) : ℂ) := by
      rw [hM_pd.isHermitian.det_eq_prod_eigenvalues]
      push_cast; rfl
    rw [hprod, Complex.ofReal_re]
  have hM_tr : M.trace.re = (Γk * Fk).trace.re := by
    have htr1 : M.trace = (Γk * Fk).trace := by
      calc M.trace = (Dsqrt * ((Uᴴ * Γk * U) * Dsqrt)).trace := by
            simp only [M, Matrix.mul_assoc]
        _ = ((Uᴴ * Γk * U) * Dsqrt * Dsqrt).trace := Matrix.trace_mul_comm Dsqrt _
        _ = (Uᴴ * (Γk * (U * (Dsqrt * Dsqrt)))).trace := by simp only [Matrix.mul_assoc]
        _ = (Γk * (U * (Dsqrt * Dsqrt)) * Uᴴ).trace := Matrix.trace_mul_comm Uᴴ _
        _ = (Γk * (U * (Dsqrt * Dsqrt) * Uᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = (Γk * Fk).trace := by rw [hF_eq]
    exact congrArg Complex.re htr1
  have hM_tr_eig : M.trace.re = ∑ i : Fin mr, ev i := by
    have := congrArg Complex.re hM_pd.isHermitian.trace_eq_sum_eigenvalues
    simpa [ev] using this
  have hsum_log : ∑ i : Fin mr, Real.log ((μ * Real.log 2) * ev i) ≤
      (μ * Real.log 2) * (∑ i : Fin mr, ev i) - (mr : ℝ) := by
    calc ∑ i : Fin mr, Real.log ((μ * Real.log 2) * ev i)
        ≤ ∑ i : Fin mr, ((μ * Real.log 2) * ev i - 1) :=
          Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (mul_pos hμlog2 (hev_pos i))
      _ = (μ * Real.log 2) * (∑ i : Fin mr, ev i) - (mr : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp
  have hprod_pos : ∀ i ∈ (Finset.univ : Finset (Fin mr)), (μ * Real.log 2) * ev i ≠ 0 :=
    fun i _ ↦ (mul_pos hμlog2 (hev_pos i)).ne'
  rw [← Real.log_prod hprod_pos] at hsum_log
  have hprod_eq : ∏ i : Fin mr, ((μ * Real.log 2) * ev i) =
      (μ * Real.log 2) ^ mr * (Γk.det.re * Fk.det.re) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← hM_det_eig, hM_det]
  rw [hprod_eq, ← hM_tr_eig, hM_tr] at hsum_log
  have hdiv : Real.logb 2 ((μ * Real.log 2) ^ mr * (Γk.det.re * Fk.det.re)) ≤
      μ * (Γk * Fk).trace.re - (mr : ℝ) / Real.log 2 := by
    rw [Real.logb, div_le_iff₀ hlog2]
    calc Real.log ((μ * Real.log 2) ^ mr * (Γk.det.re * Fk.det.re))
        ≤ (μ * Real.log 2) * (Γk * Fk).trace.re - (mr : ℝ) := hsum_log
      _ = (μ * (Γk * Fk).trace.re - (mr : ℝ) / Real.log 2) * Real.log 2 := by
          field_simp [hlog2.ne']
  have hΓ_pos : 0 < Γk.det.re := posDef_det_re_pos hΓ
  have hF_pos : 0 < Fk.det.re := posDef_det_re_pos hF
  have hFinv_det : (Fk⁻¹.det).re = (Fk.det.re)⁻¹ := by
    have hFr : Fk.det = (Fk.det.re : ℂ) := posDef_det_eq_ofReal_re hF
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hFr, ← Complex.ofReal_inv]
    simp only [Complex.ofReal_re]
  rw [Real.logb_mul (pow_ne_zero mr hμlog2.ne') (mul_pos hΓ_pos hF_pos).ne',
    Real.logb_mul hΓ_pos.ne' hF_pos.ne', Real.logb_pow] at hdiv
  rw [wmmseUserTerm_optimalWeightMatrix hμ hF, wmmseUserTerm_def, hFinv_det,
    Real.logb_inv 2 Fk.det.re]
  linarith

end OptimalWeight

/-! ### 5. Variational Equivalence Between `(P2)` and `(P2.1)` -/

section Equivalence

/-- Global upper bound relating `(P2.1)` to `(P2)`: for any combiners `Z` and positive-definite
weights `Γ`, the WMMSE objective is bounded above by the `(P2)` rate-power objective plus the
constant offset `β K [μ M_r - M_r / ln 2 - M_r log_2(μ ln 2)]`. -/
theorem wmmseObjective_le_hybridObjective_add_offset {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2) {σSq μ β : ℝ}
    (hσ : 0 < σSq) (hμ : 0 < μ) (hβ : 0 ≤ β)
    (hΓ : ∀ k : Fin K, (Γ k).PosDef) (pRF pA : ℝ) :
    wmmseObjective H Wbar Γ Z sel σSq μ β pRF pA ≤
      hybridObjective H (fun j ↦ Wbar j * binaryDiagMatrix (sel j))
        σSq β pRF pA (activeStreamCount sel) +
        β * (K : ℝ) *
          (μ * (mr : ℝ) - (mr : ℝ) / Real.log 2 - (mr : ℝ) * Real.logb 2 (μ * Real.log 2)) := by
  let F : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun j ↦ Wbar j * binaryDiagMatrix (sel j)
  let cOff : ℝ := μ * (mr : ℝ) - (mr : ℝ) / Real.log 2 - (mr : ℝ) * Real.logb 2 (μ * Real.log 2)
  have hterm : ∀ k : Fin K,
      wmmseUserTerm μ (Γ k) (mseMatrix H Wbar sel σSq k (Z k)) ≤
        achievableRate H F σSq k + cOff := by
    intro k
    let Zstar_k := optimalCombiner H Wbar sel σSq k
    let Estar_k := mseMatrix H Wbar sel σSq k Zstar_k
    have hEstar_pd : Estar_k.PosDef := mseMatrix_posDef H Wbar sel hσ k Zstar_k
    calc wmmseUserTerm μ (Γ k) (mseMatrix H Wbar sel σSq k (Z k))
        ≤ wmmseUserTerm μ (Γ k) Estar_k :=
          wmmseUserTerm_le_optimalCombiner H Wbar sel hσ hμ.le k (hΓ k).posSemidef (Z k)
      _ ≤ wmmseUserTerm μ (optimalWeightMatrix μ Estar_k) Estar_k :=
          wmmseUserTerm_le_optimalWeightMatrix hμ hEstar_pd (hΓ k)
      _ = Real.logb 2 (Estar_k⁻¹.det).re + cOff := by
          rw [wmmseUserTerm_optimalWeightMatrix hμ hEstar_pd]
          dsimp only [cOff]
          ring
      _ = achievableRate H F σSq k + cOff := by
          rw [logb_det_inv_mseMatrix_optimalCombiner H Wbar sel hσ k]
  have hsum : (∑ k : Fin K, wmmseUserTerm μ (Γ k) (mseMatrix H Wbar sel σSq k (Z k))) ≤
      (∑ k : Fin K, achievableRate H F σSq k) + (K : ℝ) * cOff := by
    calc (∑ k : Fin K, wmmseUserTerm μ (Γ k) (mseMatrix H Wbar sel σSq k (Z k)))
        ≤ ∑ k : Fin K, (achievableRate H F σSq k + cOff) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (∑ k : Fin K, achievableRate H F σSq k) + (K : ℝ) * cOff := by
          rw [Finset.sum_add_distrib]
          simp
  rw [wmmseObjective_def, hybridObjective_def]
  have hmul := mul_le_mul_of_nonneg_left hsum hβ
  dsimp only [F, cOff] at hmul
  linarith

/-- Exact attainment of the `(P2)` rate-power objective (up to the constant offset) at the joint
closed-form maximizer `(Z^*, Γ^*)`. -/
theorem wmmseObjective_optimal_eq_hybridObjective_add_offset {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2) {σSq μ : ℝ}
    (hσ : 0 < σSq) (hμ : 0 < μ) (β pRF pA : ℝ) :
    let Zstar : Fin K → Matrix (Fin mr) (Fin mr) ℂ :=
      fun k ↦ optimalCombiner H Wbar sel σSq k
    let Γstar : Fin K → Matrix (Fin mr) (Fin mr) ℂ :=
      fun k ↦ optimalWeightMatrix μ (mseMatrix H Wbar sel σSq k (Zstar k))
    wmmseObjective H Wbar Γstar Zstar sel σSq μ β pRF pA =
      hybridObjective H (fun j ↦ Wbar j * binaryDiagMatrix (sel j))
        σSq β pRF pA (activeStreamCount sel) +
        β * (K : ℝ) *
          (μ * (mr : ℝ) - (mr : ℝ) / Real.log 2 - (mr : ℝ) * Real.logb 2 (μ * Real.log 2)) := by
  dsimp only
  let F : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun j ↦ Wbar j * binaryDiagMatrix (sel j)
  let cOff : ℝ := μ * (mr : ℝ) - (mr : ℝ) / Real.log 2 - (mr : ℝ) * Real.logb 2 (μ * Real.log 2)
  have hterm : ∀ k : Fin K,
      wmmseUserTerm μ
          (optimalWeightMatrix μ
            (mseMatrix H Wbar sel σSq k (optimalCombiner H Wbar sel σSq k)))
          (mseMatrix H Wbar sel σSq k (optimalCombiner H Wbar sel σSq k)) =
        achievableRate H F σSq k + cOff := by
    intro k
    let Estar_k := mseMatrix H Wbar sel σSq k (optimalCombiner H Wbar sel σSq k)
    have hEstar_pd : Estar_k.PosDef := mseMatrix_posDef H Wbar sel hσ k _
    rw [wmmseUserTerm_optimalWeightMatrix hμ hEstar_pd,
      logb_det_inv_mseMatrix_optimalCombiner H Wbar sel hσ k]
    dsimp only [F, cOff]
    ring
  rw [wmmseObjective_def, hybridObjective_def]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [F, cOff]
  ring

/-- When `μ = (ln 2)⁻¹`, the constant offset vanishes and the optimal WMMSE objective equals the
`(P2)` objective on the nose. -/
theorem wmmseObjective_optimal_eq_hybridObjective_of_mu_eq_inv_log_two {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2) {σSq : ℝ}
    (hσ : 0 < σSq) (β pRF pA : ℝ) :
    let μ := (Real.log 2)⁻¹
    let Zstar : Fin K → Matrix (Fin mr) (Fin mr) ℂ :=
      fun k ↦ optimalCombiner H Wbar sel σSq k
    let Γstar : Fin K → Matrix (Fin mr) (Fin mr) ℂ :=
      fun k ↦ optimalWeightMatrix μ (mseMatrix H Wbar sel σSq k (Zstar k))
    wmmseObjective H Wbar Γstar Zstar sel σSq μ β pRF pA =
      hybridObjective H (fun j ↦ Wbar j * binaryDiagMatrix (sel j))
        σSq β pRF pA (activeStreamCount sel) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hμ : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hlog2
  dsimp only
  rw [wmmseObjective_optimal_eq_hybridObjective_add_offset H Wbar sel hσ hμ β pRF pA]
  have hcancel : (Real.log 2)⁻¹ * Real.log 2 = 1 := inv_mul_cancel₀ hlog2.ne'
  rw [hcancel, Real.logb_one, div_eq_inv_mul]
  ring

end Equivalence

end Papers.arxiv_2312_15757
