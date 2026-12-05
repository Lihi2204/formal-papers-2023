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

public import Papers.arxiv_2312_11253.InexactFeasibleQIPMStep

/-!
# Section 5.1: Repaired Theorem 4 and Corollary 2 (IF-QIPM Convergence and Runtime)

Formalizes repaired Theorem 4 and Corollary 2
from Section 5.1 (`sn-article.tex`, lines 867–886) of Mohammadisiahroudi, Augustino,
Sampourmahani, and Terlaky (`arXiv:2312.11253`), *Quantum Computing Inspired Iterative Refinement
for Semidefinite Optimization*, under standard Lean axioms, building on Algorithm 3 and the trace
and matrix-analytic lemmas in `Papers/arxiv_2312_11253/InexactFeasibleQIPMStep.lean`.

## Main declarations

- **Repaired Theorem 4 (`t:Converge`)**: `inexactNtStep_converges`.
- **Corollary 2 (`corr:runtimeIF`)**: `ifQipmIterBound`, `ifQipmIterBound_def`, `ifQipm_converges`,
  `isSoftOCost_ifQipm_qram_and_arith`.

## Source correspondence

`sn-article.tex`, Section 5.1 (lines 867–886):
- Lines 867–879: `inexactNtStep_converges` proves Frobenius neighborhood
  preservation and the sharp two-sided gap bounds under repaired NT parameter conditions.
- Lines 881–886: `ifQipmIterBound`, `ifQipm_converges`, and
  `isSoftOCost_ifQipm_qram_and_arith` establish iteration, QRAM, and arithmetic complexities,
  while refuting the omission of `n` inside `polylog` in literal line 885.

## Formalization Notes

See `Papers/arxiv_2312_11253/InexactFeasibleQIPMWitnesses.lean` and
`README.md#formalization-notes` for `Fin 2` and `Fin 4` counterexamples to literal Step 4
(line 857) and literal Theorem 4 (lines 867–879), and see `isSoftOCost_ifQipm_qram_and_arith`
for the missing `n` argument in literal line 885 `polylog`.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### 1. Repaired Theorem 4 (`t:Converge`): Neighborhood Preservation & Contraction -/

section Theorem4Convergence

private lemma isSymm_mul_self {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (M * M).IsSymm := by
  rw [IsSymm, transpose_mul, hM.eq]

private lemma isSymm_cong_left {n : Type*} [Fintype n] {P M : Matrix n n ℝ} (hM : M.IsSymm) :
    (P * M * Pᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, ← Matrix.mul_assoc]

/-- **Repaired Theorem 4 (`sn-article.tex`, lines 867–879)**: under Nesterov–Todd scaling
`P = sdpNtScalingG X S`, `(X, y, S) ∈ \mathcal{N}_F(\gamma)`, symmetric constraints `A` with
nullspace basis `Q₂`, and the repaired parameter inequality
`β + (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 / (2 * (1 - γ)) ≤ γ * (1 - (δ + β) / Real.sqrt n)`,
every inexact OSS step `(lam, Δy, ΔX, ΔS, rc)` satisfies:
- `(a)` `(X + ΔX, y + Δy, S + ΔS) ∈ \mathcal{N}_F(\gamma)`, and
- `(b)` the sharp two-sided duality-gap bounds
  `(1 - (δ + β) / Real.sqrt n) * (X * S).trace ≤ ((X + ΔX) * (S + ΔS)).trace` and
  `((X + ΔX) * (S + ΔS)).trace ≤ (1 - (δ - β) / Real.sqrt n) * (X * S).trace`. -/
theorem inexactNtStep_converges {n : ℕ} [NeZero n] {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {Q₂ : Matrix (UpperTriIdx n) k ℝ} {γ δ β : ℝ}
    {X S : Matrix (Fin n) (Fin n) ℝ} {y : m → ℝ}
    {lam : k → ℝ} {Δy : m → ℝ} {ΔX ΔS rc : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) (hQ₂ : IsSdoNullspaceBasis A Q₂)
    (hNF : IsInFrobeniusNeighborhood A b C γ X y S)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 ≤ β)
    (hparam : β + (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 / (2 * (1 - γ)) ≤
      γ * (1 - (δ + β) / Real.sqrt n))
    (hstep : IsInexactOssStep A Q₂ (sdpNtScalingG X S) X S
      (1 - δ / Real.sqrt n) ((X * S).trace / n) β lam Δy ΔX ΔS rc) :
    IsInFrobeniusNeighborhood A b C γ (X + ΔX) (y + Δy) (S + ΔS) ∧
      ((1 - (δ + β) / Real.sqrt n) * (X * S).trace ≤ ((X + ΔX) * (S + ΔS)).trace ∧
        ((X + ΔX) * (S + ΔS)).trace ≤ (1 - (δ - β) / Real.sqrt n) * (X * S).trace) := by
  have hQ₂_null : sdoConstraintMatrix A * Q₂ = 0 := (isSdoNullspaceBasis_iff.mp hQ₂).1
  rcases isInFrobeniusNeighborhood_iff.mp hNF with ⟨hp, hd, μ', hμ'_pos, hμ'_eq, hcent'⟩
  rcases isSdoPrimalInterior_iff.mp hp with ⟨hX_pd, -⟩
  rcases isSdoDualInterior_iff.mp hd with ⟨-, hS_pd⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero NeZero.out)
  have hrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hμ_eq_μ' : (X * S).trace / n = μ' := by
    rw [hμ'_eq, Fintype.card_fin, mul_div_cancel_left₀ _ hn_pos.ne']
  set μ : ℝ := (X * S).trace / n
  have hμ_pos : 0 < μ := hμ_eq_μ'.symm ▸ hμ'_pos
  have hμ_tr : (X * S).trace = (n : ℝ) * μ := by
    rw [hμ_eq_μ', hμ'_eq, Fintype.card_fin]
  have hcent : matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ := by
    simpa only [hμ_eq_μ'] using hcent'
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX_pd.isHermitian
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS_pd.isHermitian
  set P : Matrix (Fin n) (Fin n) ℝ := sdpNtScalingG X S
  have hP_symm : P.IsSymm := sdpNtScalingG_isSymm X S
  have hP_pd : P.PosDef := sdpNtScalingG_posDef hX_pd hS_pd
  have hP_unit : IsUnit P := isUnit_sdpNtScalingG hX_pd hS_pd
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP_unit
  have hPinv_unit : IsUnit P⁻¹ := (isUnit_iff_isUnit_det P⁻¹).mpr (isUnit_nonsing_inv_det P hP_det)
  have hPtPinv : Pᵀ * P⁻¹ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul P hP_det, transpose_one]
  have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul P hP_det
  have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P hP_det
  have hPinv_symm : (P⁻¹).IsSymm := by
    rw [IsSymm, transpose_nonsing_inv, hP_symm.eq]
  set V : Matrix (Fin n) (Fin n) ℝ := P * X * Pᵀ
  have hV_eq_S : P⁻¹ᵀ * S * P⁻¹ = V := by
    have hnt := sdpNtScalingG_inv_mul_z_mul_inv_eq hX_pd hS_pd
    simpa only [V, P, hPinv_symm.eq] using hnt
  have hV_symm : V.IsSymm := isSymm_cong_left hX_symm
  have hV_pd : V.PosDef := by
    have hstar : star P = Pᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    simpa only [V, hstar] using hP_unit.posDef_star_right_conjugate_iff.mpr hX_pd
  have hVV_eq : V * V = P * (X * S) * P⁻¹ := by
    calc V * V
      _ = (P * X * Pᵀ) * (P⁻¹ᵀ * S * P⁻¹) := by rw [hV_eq_S]
      _ = P * X * (Pᵀ * P⁻¹ᵀ) * S * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * (X * S) * P⁻¹ := by rw [hPtPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hVV_cent : matrixFrobNorm (V * V - μ • 1) ≤ γ * μ := by
    have hsq_eq : matrixFrobNorm (V * V - μ • 1) ^ 2 =
        matrixFrobNorm (sdoCentralityMatrix X S μ) ^ 2 := by
      have hV2_symm : (V * V - μ • 1).IsSymm := (isSymm_mul_self hV_symm).sub (isSymm_one.smul μ)
      have htr1 : (V * V).trace = (X * S).trace := by
        rw [hVV_eq, trace_mul_comm (P * (X * S)) P⁻¹, ← Matrix.mul_assoc P⁻¹ P, hPinvP,
          Matrix.one_mul]
      have htr2 : (V * V * (V * V)).trace = (X * S * (X * S)).trace := by
        have hsq : V * V * (V * V) = P * (X * S * (X * S)) * P⁻¹ := by
          calc V * V * (V * V)
            _ = P * (X * S) * (P⁻¹ * P) * (X * S) * P⁻¹ := by
                rw [hVV_eq]; simp only [Matrix.mul_assoc]
            _ = P * (X * S * (X * S)) * P⁻¹ := by
                rw [hPinvP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [hsq, trace_mul_comm (P * (X * S * (X * S))) P⁻¹, ← Matrix.mul_assoc P⁻¹ P, hPinvP,
          Matrix.one_mul]
      rw [matrixFrobNorm_sq_isSymm hV2_symm, matrixFrobNorm_sdoCentralityMatrix_sq hX_pd hS_pd μ]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul]
      rw [htr1, htr2]; ring
    exact (sq_le_sq₀ (matrixFrobNorm_nonneg _) (mul_nonneg hγ0.le hμ_pos.le)).mp
      (hsq_eq ▸ pow_le_pow_left₀ (matrixFrobNorm_nonneg _) hcent 2)
  rcases isInexactOssStep_iff.mp hstep with ⟨hrc_symm, hrc_norm, _, hΔX_eq, hΔS_eq⟩
  have hΔX_symm : ΔX.IsSymm := hΔX_eq ▸ isSymm_svecInv _
  have hΔS_symm : ΔS.IsSymm := by
    rw [hΔS_eq, IsSymm, transpose_neg, transpose_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [transpose_smul, (hA i).eq]
  set ΔXt : Matrix (Fin n) (Fin n) ℝ := P * ΔX * Pᵀ
  set ΔSt : Matrix (Fin n) (Fin n) ℝ := P⁻¹ᵀ * ΔS * P⁻¹
  have hΔXt_symm : ΔXt.IsSymm := isSymm_cong_left hΔX_symm
  have hΔSt_symm : ΔSt.IsSymm := by
    simpa only [ΔSt, transpose_transpose] using isSymm_cong_left (P := P⁻¹ᵀ) hΔS_symm
  have horth_t : (ΔXt * ΔSt).trace = 0 := by
    have hmid : ΔXt * ΔSt = P * (ΔX * ΔS) * P⁻¹ := by
      calc (P * ΔX * Pᵀ) * (P⁻¹ᵀ * ΔS * P⁻¹)
        _ = P * ΔX * (Pᵀ * P⁻¹ᵀ) * ΔS * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P * (ΔX * ΔS) * P⁻¹ := by rw [hPtPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmid, trace_mul_comm (P * (ΔX * ΔS)) P⁻¹, ← Matrix.mul_assoc P⁻¹ P, hPinvP,
      Matrix.one_mul, hΔX_eq, hΔS_eq]
    exact trace_mul_eq_zero_of_isOssStep hQ₂_null hA lam Δy
  set σ : ℝ := 1 - δ / Real.sqrt n
  set U : Matrix (Fin n) (Fin n) ℝ := ΔXt + ΔSt
  set R : Matrix (Fin n) (Fin n) ℝ := (σ * μ) • 1 - V * V + rc
  have hlyap : (1 / 2 : ℝ) • (V * U + U * V) = R := by
    have hz := zhangTransform_of_isInexactOssStep hA hX_symm hS_symm hstep
    have hxs_zt : zhangTransform P (X * S) = V * V := by
      have hsym : (P * (X * S) * P⁻¹).IsSymm := by
        rw [← hVV_eq]; exact isSymm_mul_self hV_symm
      have ht : P⁻¹ᵀ * (X * S)ᵀ * Pᵀ = P * (X * S) * P⁻¹ := by
        calc P⁻¹ᵀ * (X * S)ᵀ * Pᵀ = (P * (X * S) * P⁻¹)ᵀ := by
              simp only [transpose_mul, Matrix.mul_assoc]
          _ = P * (X * S) * P⁻¹ := hsym.eq
      rw [zhangTransform_def, ht, ← two_smul ℝ (P * (X * S) * P⁻¹), smul_smul, ← hVV_eq]
      norm_num
    have hstep_zt : zhangTransform P (X * ΔS + ΔX * S) = (1 / 2 : ℝ) • (V * U + U * V) := by
      have h1 : P * (X * ΔS) * P⁻¹ = V * ΔSt := by
        calc P * (X * ΔS) * P⁻¹
          _ = P * X * (Pᵀ * P⁻¹ᵀ) * ΔS * P⁻¹ := by
              rw [hPtPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = V * ΔSt := by simp only [V, ΔSt, Matrix.mul_assoc]
      have h2 : P * (ΔX * S) * P⁻¹ = ΔXt * V := by
        calc P * (ΔX * S) * P⁻¹
          _ = P * ΔX * (Pᵀ * P⁻¹ᵀ) * S * P⁻¹ := by
              rw [hPtPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = ΔXt * V := by rw [← hV_eq_S]; simp only [ΔXt, Matrix.mul_assoc]
      have hsum : P * (X * ΔS + ΔX * S) * P⁻¹ = V * ΔSt + ΔXt * V := by
        rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
      have ht : P⁻¹ᵀ * (X * ΔS + ΔX * S)ᵀ * Pᵀ = (P * (X * ΔS + ΔX * S) * P⁻¹)ᵀ := by
        simp only [transpose_mul, transpose_add, Matrix.mul_assoc]
      have hVΔSt : (V * ΔSt)ᵀ = ΔSt * V := by rw [transpose_mul, hV_symm.eq, hΔSt_symm.eq]
      have hΔXtV : (ΔXt * V)ᵀ = V * ΔXt := by rw [transpose_mul, hV_symm.eq, hΔXt_symm.eq]
      rw [zhangTransform_def, ht, hsum, transpose_add, hVΔSt, hΔXtV]
      congr 1; simp only [U, Matrix.mul_add, Matrix.add_mul]; abel
    rw [hstep_zt, ossRhs_def, hxs_zt] at hz
    exact hz
  have hR_norm : matrixFrobNorm R ≤ (Real.sqrt (γ ^ 2 + δ ^ 2) + β) * μ := by
    let D₁ : Matrix (Fin n) (Fin n) ℝ := (-(δ / Real.sqrt n) * μ) • 1
    let D₂ : Matrix (Fin n) (Fin n) ℝ := μ • 1 - V * V
    have hR_eq : R = D₁ + D₂ + rc := by
      ext i j
      simp only [R, D₁, D₂, σ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      ring
    have hD₁_symm : D₁.IsSymm := isSymm_one.smul _
    have hD₂_symm : D₂.IsSymm := (isSymm_one.smul μ).sub (isSymm_mul_self hV_symm)
    have hD₂_tr : D₂.trace = 0 := by
      have htr_vv : (V * V).trace = (X * S).trace := by
        rw [hVV_eq, trace_mul_comm (P * (X * S)) P⁻¹, ← Matrix.mul_assoc P⁻¹ P, hPinvP,
          Matrix.one_mul]
      simp only [D₂, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, htr_vv,
        hμ_tr]
      ring
    have hD₁_sq : matrixFrobNorm D₁ ^ 2 = δ ^ 2 * μ ^ 2 := by
      rw [matrixFrobNorm_sq_isSymm hD₁_symm]
      simp only [D₁, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, trace_smul, trace_one,
        Fintype.card_fin, smul_eq_mul]
      have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
      field_simp [hrt_pos.ne']
      rw [hsq]
    have hD₂_sq : matrixFrobNorm D₂ ^ 2 ≤ (γ * μ) ^ 2 := by
      have hneg : matrixFrobNorm D₂ = matrixFrobNorm (V * V - μ • 1) := by
        rw [← matrixFrobNorm_neg]; congr 1; simp [D₂]
      rw [hneg]
      exact pow_le_pow_left₀ (matrixFrobNorm_nonneg _) hVV_cent 2
    have hD12_sq : matrixFrobNorm (D₁ + D₂) ^ 2 ≤ (Real.sqrt (γ ^ 2 + δ ^ 2) * μ) ^ 2 := by
      have horth12 : (D₁ * D₂).trace = 0 := by
        simp only [D₁, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, hD₂_tr, mul_zero]
      have hexp : matrixFrobNorm (D₁ + D₂) ^ 2 = matrixFrobNorm D₁ ^ 2 + matrixFrobNorm D₂ ^ 2 := by
        rw [matrixFrobNorm_sq_isSymm (hD₁_symm.add hD₂_symm), Matrix.add_mul, Matrix.mul_add,
          Matrix.mul_add, trace_add, trace_add, trace_add, trace_mul_comm D₂ D₁, horth12,
          ← matrixFrobNorm_sq_isSymm hD₁_symm, ← matrixFrobNorm_sq_isSymm hD₂_symm]
        ring
      rw [hexp, mul_pow, Real.sq_sqrt (by positivity)]
      linarith [show (γ * μ) ^ 2 + δ ^ 2 * μ ^ 2 = (γ ^ 2 + δ ^ 2) * μ ^ 2 by ring]
    have hD12 : matrixFrobNorm (D₁ + D₂) ≤ Real.sqrt (γ ^ 2 + δ ^ 2) * μ :=
      (sq_le_sq₀ (matrixFrobNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hμ_pos.le)).mp hD12_sq
    calc matrixFrobNorm R
      _ = matrixFrobNorm (D₁ + D₂ + rc) := by rw [hR_eq]
      _ ≤ matrixFrobNorm (D₁ + D₂) + matrixFrobNorm rc := matrixFrobNorm_add_le _ _
      _ ≤ Real.sqrt (γ ^ 2 + δ ^ 2) * μ + β * μ := add_le_add hD12 hrc_norm
      _ = (Real.sqrt (γ ^ 2 + δ ^ 2) + β) * μ := by ring
  have hU_sq : matrixFrobNorm U ^ 2 ≤ (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 * μ / (1 - γ) := by
    have hlyap_bd := lyapunov_half_mul_frob_le hV_pd hγ1 hμ_pos hVV_cent hlyap
    have hR_sq : matrixFrobNorm R ^ 2 ≤ ((Real.sqrt (γ ^ 2 + δ ^ 2) + β) * μ) ^ 2 :=
      pow_le_pow_left₀ (matrixFrobNorm_nonneg _) hR_norm 2
    have hden_pos : 0 < (1 - γ) * μ := mul_pos (sub_pos.mpr hγ1) hμ_pos
    calc matrixFrobNorm U ^ 2
      _ ≤ matrixFrobNorm R ^ 2 / ((1 - γ) * μ) := hlyap_bd
      _ ≤ ((Real.sqrt (γ ^ 2 + δ ^ 2) + β) * μ) ^ 2 / ((1 - γ) * μ) :=
          div_le_div_of_nonneg_right hR_sq hden_pos.le
      _ = (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 * μ / (1 - γ) := by
          field_simp [hμ_pos.ne', (sub_pos.mpr hγ1).ne']
  set Qquad : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (ΔXt * ΔSt + ΔSt * ΔXt)
  have hQquad_norm : matrixFrobNorm Qquad ≤
      (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 * μ / (2 * (1 - γ)) := by
    have hU_orth_sq : matrixFrobNorm U ^ 2 =
        matrixFrobNorm ΔXt ^ 2 + matrixFrobNorm ΔSt ^ 2 := by
      rw [matrixFrobNorm_sq_isSymm (hΔXt_symm.add hΔSt_symm)]
      simp only [Matrix.add_mul, Matrix.mul_add, trace_add]
      rw [trace_mul_comm ΔSt ΔXt, horth_t, ← matrixFrobNorm_sq_isSymm hΔXt_symm,
        ← matrixFrobNorm_sq_isSymm hΔSt_symm]
      ring
    have hprod_le : matrixFrobNorm ΔXt * matrixFrobNorm ΔSt ≤
        (1 / 2 : ℝ) * matrixFrobNorm U ^ 2 := by
      rw [hU_orth_sq]
      nlinarith [sq_nonneg (matrixFrobNorm ΔXt - matrixFrobNorm ΔSt)]
    have hQ1 : matrixFrobNorm Qquad ≤ matrixFrobNorm ΔXt * matrixFrobNorm ΔSt := by
      have h1 : matrixFrobNorm (ΔXt * ΔSt) ≤ matrixFrobNorm ΔXt * matrixFrobNorm ΔSt :=
        matrixFrobNorm_mul_le ΔXt ΔSt
      have h2 : matrixFrobNorm (ΔSt * ΔXt) ≤ matrixFrobNorm ΔXt * matrixFrobNorm ΔSt := by
        rw [mul_comm (matrixFrobNorm ΔXt)]; exact matrixFrobNorm_mul_le ΔSt ΔXt
      calc matrixFrobNorm Qquad
        _ = (1 / 2 : ℝ) * matrixFrobNorm (ΔXt * ΔSt + ΔSt * ΔXt) := by
            rw [matrixFrobNorm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (matrixFrobNorm (ΔXt * ΔSt) + matrixFrobNorm (ΔSt * ΔXt)) :=
            mul_le_mul_of_nonneg_left (matrixFrobNorm_add_le _ _) (by norm_num)
        _ ≤ matrixFrobNorm ΔXt * matrixFrobNorm ΔSt := by linarith
    calc matrixFrobNorm Qquad
      _ ≤ (1 / 2 : ℝ) * matrixFrobNorm U ^ 2 := hQ1.trans hprod_le
      _ ≤ (1 / 2 : ℝ) * ((Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 * μ / (1 - γ)) :=
          mul_le_mul_of_nonneg_left hU_sq (by norm_num)
      _ = (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 * μ / (2 * (1 - γ)) := by
          field_simp [(sub_pos.mpr hγ1).ne']
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have h_pos_low : 0 < 1 - (δ + β) / Real.sqrt n := by
    have hsq_pos : 0 < Real.sqrt (γ ^ 2 + δ ^ 2) + β :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) hβ0
    have hlhs_pos : 0 < β + (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 / (2 * (1 - γ)) :=
      add_pos_of_nonneg_of_pos hβ0 (div_pos (sq_pos_of_pos hsq_pos) (by positivity))
    exact pos_of_mul_pos_right (hlhs_pos.trans_le hparam) hγ0.le
  have hσ_pos : 0 < σ := by
    have h1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero
      NeZero.out))
    have h2 : δ / Real.sqrt n < 1 := (div_lt_one hrt_pos).mpr (hδ1.trans_le h1)
    dsimp [σ]; linarith
  have hU_eq : (1 / 2 : ℝ) • (V * ΔXt + V * ΔSt + ΔXt * V + ΔSt * V) =
      (σ * μ) • 1 - V * V + rc := by
    calc (1 / 2 : ℝ) • (V * ΔXt + V * ΔSt + ΔXt * V + ΔSt * V)
      _ = (1 / 2 : ℝ) • (V * U + U * V) := by
          congr 1; simp only [U, Matrix.mul_add, Matrix.add_mul]; abel
      _ = R := hlyap
  have hM_hom : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 / 2 : ℝ) • ((V + t • ΔXt) * (V + t • ΔSt) +
        (V + t • ΔSt) * (V + t • ΔXt))).PosDef := by
    intro t ht
    have hE_norm : matrixFrobNorm (rc + t • Qquad) ≤ γ * (σ * μ) := by
      have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      calc matrixFrobNorm (rc + t • Qquad)
        _ ≤ matrixFrobNorm rc + matrixFrobNorm (t • Qquad) := matrixFrobNorm_add_le _ _
        _ = matrixFrobNorm rc + |t| * matrixFrobNorm Qquad := by
            rw [matrixFrobNorm_smul, Real.norm_eq_abs]
        _ ≤ β * μ + 1 * ((Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 * μ / (2 * (1 - γ))) :=
            add_le_add hrc_norm (mul_le_mul htabs hQquad_norm (matrixFrobNorm_nonneg _) zero_le_one)
        _ = (β + (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 / (2 * (1 - γ))) * μ := by ring
        _ ≤ (γ * (1 - (δ + β) / Real.sqrt n)) * μ := mul_le_mul_of_nonneg_right hparam hμ_pos.le
        _ ≤ γ * σ * μ := by
            have hle : 1 - (δ + β) / Real.sqrt n ≤ σ := by
              dsimp [σ]; rw [add_div]; linarith [div_nonneg hβ0 hrt_pos.le]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hγ0.le) hμ_pos.le
        _ = γ * (σ * μ) := mul_assoc γ σ μ
    have hN_pd : ((σ * μ) • 1 + (rc + t • Qquad)).PosDef := by
      have hσμ : 0 < σ * μ := mul_pos hσ_pos hμ_pos
      have hQquad_symm : Qquad.IsSymm := by
        have h1 : (ΔXt * ΔSt)ᵀ = ΔSt * ΔXt := by rw [transpose_mul, hΔXt_symm.eq, hΔSt_symm.eq]
        have h2 : (ΔSt * ΔXt)ᵀ = ΔXt * ΔSt := by rw [transpose_mul, hΔXt_symm.eq, hΔSt_symm.eq]
        rw [IsSymm, transpose_smul, transpose_add, h1, h2, add_comm]
      exact posDef_smul_one_add_of_frob_lt (hrc_symm.add (hQquad_symm.smul t))
        (hE_norm.trans_lt (mul_lt_of_lt_one_left hσμ hγ1))
    have hVV_pd : (V * V).PosDef := by
      refine PosDef.of_dotProduct_mulVec_pos
        (isHermitian_iff_isSymm.mpr (isSymm_mul_self hV_symm)) fun w hw ↦ ?_
      have hVw : V *ᵥ w ≠ 0 := fun h0 ↦ by
        have := hV_pd.dotProduct_mulVec_pos hw
        rw [h0, dotProduct_zero] at this
        exact lt_irrefl 0 this
      have h1 : star w ⬝ᵥ ((V * V) *ᵥ w) = (V *ᵥ w) ⬝ᵥ (V *ᵥ w) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hV_symm.eq, star_trivial]
      rw [h1]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hVw
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hM_eq : (1 / 2 : ℝ) • ((V + t • ΔXt) * (V + t • ΔSt) + (V + t • ΔSt) * (V + t • ΔXt)) =
        (1 - t) • (V * V) + t • ((σ * μ) • 1 + (rc + t • Qquad)) := by
      ext i j
      have hUV := congrFun (congrFun hU_eq i) j
      simp only [Qquad, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        at hUV ⊢
      linear_combination t * hUV
    rw [hM_eq]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hVV_pd
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
      · simpa using hN_pd
      · exact (hVV_pd.smul (sub_pos.mpr ht_lt1)).add (hN_pd.smul ht_pos)
  have hA1_pd : (V + ΔXt).PosDef :=
    homotopy_posDef_of_symm_mul_posDef (D₂ := ΔSt) hV_pd hΔXt_symm hM_hom
  have hB1_pd : (V + ΔSt).PosDef :=
    homotopy_posDef_of_symm_mul_posDef (D₂ := ΔXt) hV_pd hΔSt_symm fun t ht ↦ by
      simpa only [add_comm] using hM_hom t ht
  have hX1_pd : (X + ΔX).PosDef := by
    have hstar : star P = Pᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    have heq : P * (X + ΔX) * star P = V + ΔXt := by
      rw [hstar]; simp only [V, ΔXt, Matrix.mul_add, Matrix.add_mul]
    exact hP_unit.posDef_star_right_conjugate_iff.mp (heq ▸ hA1_pd)
  have hS1_pd : (S + ΔS).PosDef := by
    have hstar : star P⁻¹ = P⁻¹ᵀ := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    have heq : star P⁻¹ * (S + ΔS) * P⁻¹ = V + ΔSt := by
      rw [hstar, ← hV_eq_S]; simp only [ΔSt, Matrix.mul_add, Matrix.add_mul]
    exact hPinv_unit.posDef_star_left_conjugate_iff.mp (heq ▸ hB1_pd)
  have hfeas := isInexactOssStep_feasible hQ₂_null hA hp hd hstep 1
  simp only [one_smul] at hfeas
  obtain ⟨hp1, hd1⟩ := hfeas.2.2.2.2 hX1_pd hS1_pd
  have hbounds := trace_update_bounds_of_isInexactOssStep hP_unit hQ₂_null hA hX_symm hS_symm
    hμ_tr hstep
  set μ₁ : ℝ := ((X + ΔX) * (S + ΔS)).trace / n
  have hμ₁_tr : ((X + ΔX) * (S + ΔS)).trace = (Fintype.card (Fin n) : ℝ) * μ₁ := by
    rw [Fintype.card_fin]; dsimp [μ₁]; field_simp [hn_pos.ne']
  have hμ₁_pos : 0 < μ₁ := by
    have hgap_pos : 0 < (1 - (δ + β) / Real.sqrt n) * (X * S).trace :=
      mul_pos h_pos_low (hμ_tr ▸ mul_pos hn_pos hμ_pos)
    have htr1_pos : 0 < ((X + ΔX) * (S + ΔS)).trace := hgap_pos.trans_le hbounds.1
    exact div_pos htr1_pos hn_pos
  have hcent1 : matrixFrobNorm (sdoCentralityMatrix (X + ΔX) (S + ΔS) μ₁) ≤ γ * μ₁ := by
    have hsim : (X + ΔX) * (S + ΔS) = P⁻¹ * ((V + ΔXt) * (V + ΔSt)) * P := by
      have hA_eq : V + ΔXt = P * (X + ΔX) * Pᵀ := by
        simp only [V, ΔXt, Matrix.mul_add, Matrix.add_mul]
      have hB_eq : V + ΔSt = P⁻¹ᵀ * (S + ΔS) * P⁻¹ := by
        rw [← hV_eq_S]; simp only [ΔSt, Matrix.mul_add, Matrix.add_mul]
      rw [hA_eq, hB_eq]
      calc (X + ΔX) * (S + ΔS)
        _ = (P⁻¹ * P) * (X + ΔX) * (Pᵀ * P⁻¹ᵀ) * (S + ΔS) * (P⁻¹ * P) := by
            rw [hPinvP, hPtPinv, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
        _ = P⁻¹ * ((P * (X + ΔX) * Pᵀ) * (P⁻¹ᵀ * (S + ΔS) * P⁻¹)) * P := by
            simp only [Matrix.mul_assoc]
    have hle_sym : matrixFrobNorm (sdoCentralityMatrix (X + ΔX) (S + ΔS) μ₁) ≤
        matrixFrobNorm ((1 / 2 : ℝ) • ((V + ΔXt) * (V + ΔSt) + (V + ΔSt) * (V + ΔXt)) -
          μ₁ • 1) :=
      matrixFrobNorm_sdoCentralityMatrix_conj_le_symm hP_unit hX1_pd hS1_pd
        (hV_symm.add hΔXt_symm) (hV_symm.add hΔSt_symm) hsim μ₁
    have hupd := trace_update_of_isInexactOssStep hP_unit hQ₂_null hA hX_symm hS_symm hμ_tr hstep
    have hμ₁_sub : σ * μ - μ₁ = -(rc.trace / n) := by
      have h1 : (n : ℝ) * μ₁ = σ * ((n : ℝ) * μ) + rc.trace := by
        rw [hμ_tr] at hupd; dsimp [μ₁]; field_simp [hn_pos.ne']; linarith
      field_simp [hn_pos.ne']
      linarith
    have hsym_eq : (1 / 2 : ℝ) • ((V + ΔXt) * (V + ΔSt) + (V + ΔSt) * (V + ΔXt)) - μ₁ • 1 =
        (rc - (rc.trace / n) • 1) + Qquad := by
      ext i j
      have hUV := congrFun (congrFun hU_eq i) j
      have hσ_ij := congrFun (congrFun (congrArg (· • (1 : Matrix (Fin n) (Fin n) ℝ)) hμ₁_sub) i) j
      simp only [Qquad, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hUV hσ_ij ⊢
      linarith
    have hrc_proj : matrixFrobNorm (rc - (rc.trace / n) • 1) ≤ β * μ := by
      have hsq : matrixFrobNorm (rc - (rc.trace / n) • 1) ^ 2 ≤ matrixFrobNorm rc ^ 2 := by
        rw [matrixFrobNorm_sq_isSymm (hrc_symm.sub (isSymm_one.smul _)),
          matrixFrobNorm_sq_isSymm hrc_symm]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul, trace_one, Fintype.card_fin,
          smul_eq_mul]
        field_simp [hn_pos.ne']
        nlinarith [sq_nonneg rc.trace]
      exact ((sq_le_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg rc)).mp hsq).trans
        hrc_norm
    have hμ_le_μ₁ : (1 - (δ + β) / Real.sqrt n) * μ ≤ μ₁ := by
      have h1 : (n : ℝ) * ((1 - (δ + β) / Real.sqrt n) * μ) ≤ (n : ℝ) * μ₁ := by
        calc (n : ℝ) * ((1 - (δ + β) / Real.sqrt n) * μ)
          _ = (1 - (δ + β) / Real.sqrt n) * (X * S).trace := by rw [hμ_tr]; ring
          _ ≤ ((X + ΔX) * (S + ΔS)).trace := hbounds.1
          _ = (n : ℝ) * μ₁ := by simpa [Fintype.card_fin] using hμ₁_tr
      exact (mul_le_mul_iff_right₀ hn_pos).mp h1
    calc matrixFrobNorm (sdoCentralityMatrix (X + ΔX) (S + ΔS) μ₁)
      _ ≤ matrixFrobNorm ((rc - (rc.trace / n) • 1) + Qquad) := by rwa [hsym_eq] at hle_sym
      _ ≤ matrixFrobNorm (rc - (rc.trace / n) • 1) + matrixFrobNorm Qquad :=
          matrixFrobNorm_add_le _ _
      _ ≤ β * μ + (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 * μ / (2 * (1 - γ)) :=
          add_le_add hrc_proj hQquad_norm
      _ = (β + (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 / (2 * (1 - γ))) * μ := by ring
      _ ≤ γ * (1 - (δ + β) / Real.sqrt n) * μ := mul_le_mul_of_nonneg_right hparam hμ_pos.le
      _ = γ * ((1 - (δ + β) / Real.sqrt n) * μ) := by ring
      _ ≤ γ * μ₁ := mul_le_mul_of_nonneg_left hμ_le_μ₁ hγ0.le
  exact ⟨isInFrobeniusNeighborhood_iff.mpr ⟨hp1, hd1, μ₁, hμ₁_pos, hμ₁_tr, hcent1⟩, hbounds⟩

end Theorem4Convergence

/-! ### 2. Corollary 2 (`corr:runtimeIF`): Iteration, QRAM, and Arithmetic Complexities -/

section Corollary2

/-- Repaired iteration complexity bound
$\lceil \frac{\sqrt{n}}{\delta - \beta} \ln(\frac{n \mu_0}{\epsilon}) \rceil$ for IF-QIPM. -/
noncomputable def ifQipmIterBound (n : ℕ) (δ β μ₀ ε : ℝ) : ℕ :=
  Nat.ceil ((Real.sqrt n / (δ - β)) * Real.log (n * μ₀ / ε))

lemma ifQipmIterBound_def (n : ℕ) (δ β μ₀ ε : ℝ) :
    ifQipmIterBound n δ β μ₀ ε =
      Nat.ceil ((Real.sqrt n / (δ - β)) * Real.log (n * μ₀ / ε)) := by rfl

/-- **Polynomial $\mathcal{O}(\frac{\sqrt{n}}{\delta - \beta} \ln(\frac{n \mu_0}{\epsilon}))$
iteration complexity of IF-QIPM (Corollary 2)**: for `[NeZero n]` and `0 < ε`, every `IsIfQipmRun`
satisfies `(X K * S K).trace ≤ ε` for all `K ≥ ifQipmIterBound n δ β (μ 0) ε`. -/
theorem ifQipm_converges {n : ℕ} [NeZero n] {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {Q₂ : Matrix (UpperTriIdx n) k ℝ} {γ δ β ε : ℝ}
    {X : ℕ → Matrix (Fin n) (Fin n) ℝ} {y : ℕ → m → ℝ}
    {S : ℕ → Matrix (Fin n) (Fin n) ℝ} {μ : ℕ → ℝ}
    (hε : 0 < ε) (hrun : IsIfQipmRun A b C Q₂ γ δ β ε X y S μ)
    {K : ℕ} (hK : ifQipmIterBound n δ β (μ 0) ε ≤ K) :
    (X K * S K).trace ≤ ε := by
  rcases isIfQipmRun_iff.mp hrun with
    ⟨_, _, hδ0, hδ1, hβ0, hβδ, hA, hQ₂, hinit, hμ0, hstep⟩
  have hQ₂_null : sdoConstraintMatrix A * Q₂ = 0 := (isSdoNullspaceBasis_iff.mp hQ₂).1
  have hn_pos : 0 < n := Nat.pos_of_ne_zero NeZero.out
  have hsqrtn_one : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn_pos)
  have hsqrtn_pos : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one hsqrtn_one
  have hdiff_pos : 0 < δ - β := sub_pos.mpr hβδ
  have hdiff_lt1 : δ - β < 1 := by linarith
  have hratio_pos : 0 < (δ - β) / Real.sqrt n := div_pos hdiff_pos hsqrtn_pos
  have hratio_lt : (δ - β) / Real.sqrt n < 1 :=
    (div_lt_one hsqrtn_pos).mpr (hdiff_lt1.trans_le hsqrtn_one)
  have hnμ0_pos : 0 < (n : ℝ) * μ 0 :=
    hμ0 ▸ trace_mul_pos_of_posDef
      (isSdoPrimalInterior_iff.mp (isInFrobeniusNeighborhood_iff.mp hinit).1).1
      (isSdoDualInterior_iff.mp (isInFrobeniusNeighborhood_iff.mp hinit).2.1).2
  have htr_inv : ∀ j : ℕ, (X j * S j).trace = (n : ℝ) * μ j ∧
      (X j).PosDef ∧ (S j).PosDef := by
    intro j
    induction j with
    | zero =>
      rcases isInFrobeniusNeighborhood_iff.mp hinit with ⟨hp, hd, -⟩
      exact ⟨hμ0, (isSdoPrimalInterior_iff.mp hp).1, (isSdoDualInterior_iff.mp hd).2⟩
    | succ j ih =>
      obtain ⟨hμj, hXj, hSj⟩ := ih
      by_cases hle : (n : ℝ) * μ j ≤ ε
      · obtain ⟨hXeq, _, hSeq, hμeq⟩ := (isIfQipmStep_iff.mp (hstep j)).1 hle
        rw [hXeq, hSeq, hμeq]
        exact ⟨hμj, hXj, hSj⟩
      · push Not at hle
        obtain ⟨_, _, _, _, _, _, _, _, _, hμeq, hNF_next⟩ :=
          (isIfQipmStep_iff.mp (hstep j)).2 hle
        rcases isInFrobeniusNeighborhood_iff.mp hNF_next with ⟨hp1, hd1, -⟩
        exact ⟨hμeq, (isSdoPrimalInterior_iff.mp hp1).1, (isSdoDualInterior_iff.mp hd1).2⟩
  have halt_mono : ∀ {j l : ℕ}, j ≤ l → (X j * S j).trace ≤ ε → (X l * S l).trace ≤ ε := by
    intro j l hjl hle
    induction hjl with
    | refl => exact hle
    | @step m' _ ih =>
      have hμ_le : (n : ℝ) * μ m' ≤ ε := by rw [← (htr_inv m').1]; exact ih
      obtain ⟨hXeq, _, hSeq, -⟩ := (isIfQipmStep_iff.mp (hstep m')).1 hμ_le
      rwa [hXeq, hSeq]
  by_cases hearly : ∃ j < K, (X j * S j).trace ≤ ε
  · obtain ⟨j, hjK, hle⟩ := hearly; exact halt_mono hjK.le hle
  · push Not at hearly
    have hact_inv : ∀ j ≤ K,
        (X j * S j).trace ≤ (1 - (δ - β) / Real.sqrt n) ^ j * ((n : ℝ) * μ 0) := by
      intro j
      induction j with
      | zero => intro _; simp [hμ0]
      | succ j ih =>
        intro hj1
        have hj_lt : j < K := Nat.lt_of_succ_le hj1
        have hbound := ih hj_lt.le
        have hgt_tr : ε < (X j * S j).trace := hearly j hj_lt
        have hgt : (n : ℝ) * μ j > ε := by rw [← (htr_inv j).1]; exact hgt_tr
        obtain ⟨lam, Δy, ΔX, ΔS, rc, hoss, hXeq, _, hSeq, _, _⟩ :=
          (isIfQipmStep_iff.mp (hstep j)).2 hgt
        obtain ⟨hμ_eq, hXj, hSj⟩ := htr_inv j
        have hP_unit := isUnit_sdpNtScalingG hXj hSj
        have hbd := (trace_update_bounds_of_isInexactOssStep hP_unit hQ₂_null hA
          (isHermitian_iff_isSymm.mp hXj.isHermitian)
          (isHermitian_iff_isSymm.mp hSj.isHermitian) hμ_eq hoss).2
        rw [← hXeq, ← hSeq] at hbd
        calc (X (j + 1) * S (j + 1)).trace
          _ ≤ (1 - (δ - β) / Real.sqrt n) * (X j * S j).trace := hbd
          _ ≤ (1 - (δ - β) / Real.sqrt n) *
                ((1 - (δ - β) / Real.sqrt n) ^ j * ((n : ℝ) * μ 0)) :=
              mul_le_mul_of_nonneg_left hbound (by linarith)
          _ = (1 - (δ - β) / Real.sqrt n) ^ (j + 1) * ((n : ℝ) * μ 0) := by
              rw [pow_succ']; ring
    have hpow_exp : (1 - (δ - β) / Real.sqrt n) ^ K ≤
        Real.exp (-(K : ℝ) * ((δ - β) / Real.sqrt n)) := by
      have hexp_step : 1 - (δ - β) / Real.sqrt n ≤ Real.exp (-((δ - β) / Real.sqrt n)) := by
        linarith [Real.add_one_le_exp (-((δ - β) / Real.sqrt n))]
      calc (1 - (δ - β) / Real.sqrt n) ^ K
        _ ≤ Real.exp (-((δ - β) / Real.sqrt n)) ^ K := pow_le_pow_left₀ (by linarith) hexp_step K
        _ = Real.exp ((K : ℝ) * (-((δ - β) / Real.sqrt n))) := (Real.exp_nat_mul _ K).symm
        _ = Real.exp (-(K : ℝ) * ((δ - β) / Real.sqrt n)) := by ring_nf
    have hlog_le : Real.log ((n : ℝ) * μ 0 / ε) ≤ (K : ℝ) * ((δ - β) / Real.sqrt n) := by
      rw [ifQipmIterBound_def] at hK
      have hm := mul_le_mul_of_nonneg_left (Nat.ceil_le.mp hK) hratio_pos.le
      have hcancel : ((δ - β) / Real.sqrt n) * ((Real.sqrt n / (δ - β)) *
          Real.log ((n : ℝ) * μ 0 / ε)) = Real.log ((n : ℝ) * μ 0 / ε) := by
        field_simp [hdiff_pos.ne', hsqrtn_pos.ne']
      linarith
    have hneg_log : -(K : ℝ) * ((δ - β) / Real.sqrt n) ≤ Real.log (ε / ((n : ℝ) * μ 0)) := by
      rw [Real.log_div hε.ne' hnμ0_pos.ne']
      rw [Real.log_div hnμ0_pos.ne' hε.ne'] at hlog_le; linarith
    have hexp_le : Real.exp (-(K : ℝ) * ((δ - β) / Real.sqrt n)) ≤ ε / ((n : ℝ) * μ 0) := by
      have he := Real.exp_le_exp.mpr hneg_log
      rwa [Real.exp_log (div_pos hε hnμ0_pos)] at he
    calc (X K * S K).trace
      _ ≤ (1 - (δ - β) / Real.sqrt n) ^ K * ((n : ℝ) * μ 0) := hact_inv K le_rfl
      _ ≤ (ε / ((n : ℝ) * μ 0)) * ((n : ℝ) * μ 0) :=
          mul_le_mul_of_nonneg_right (hpow_exp.trans hexp_le) hnμ0_pos.le
      _ = ε := div_mul_cancel₀ ε hnμ0_pos.ne'

private lemma isSoftOCost_mul {α : Type*} {D : Set α} {f₁ f₂ g₁ g₂ L : α → ℝ}
    (h₁ : IsSoftOCost D f₁ g₁ L) (h₂ : IsSoftOCost D f₂ g₂ L) :
    IsSoftOCost D (fun x ↦ f₁ x * f₂ x) (fun x ↦ g₁ x * g₂ x) L := by
  obtain ⟨c₁, k₁, hc₁, hb₁⟩ := isSoftOCost_iff.mp h₁
  obtain ⟨c₂, k₂, hc₂, hb₂⟩ := isSoftOCost_iff.mp h₂
  refine isSoftOCost_iff.mpr ⟨c₁ * c₂, k₁ + k₂, mul_pos hc₁ hc₂, fun x hx ↦ ?_⟩
  have h1 := hb₁ x hx
  have h2 := hb₂ x hx
  have hfac_nn : 0 ≤ max 1 (Real.log (max 2 (L x))) := le_trans zero_le_one (le_max_left _ _)
  rw [abs_mul, abs_mul]
  calc |f₁ x| * |f₂ x|
    _ ≤ (c₁ * |g₁ x| * (max 1 (Real.log (max 2 (L x)))) ^ k₁) *
          (c₂ * |g₂ x| * (max 1 (Real.log (max 2 (L x)))) ^ k₂) :=
        mul_le_mul h1 h2 (abs_nonneg _)
          (mul_nonneg (mul_nonneg hc₁.le (abs_nonneg _)) (pow_nonneg hfac_nn k₁))
    _ = (c₁ * c₂) * (|g₁ x| * |g₂ x|) *
          (max 1 (Real.log (max 2 (L x)))) ^ (k₁ + k₂) := by
        rw [pow_add]; ring

/-- **Repaired Corollary 2 (`sn-article.tex`, lines 881–886)**: on the domain
`D = {(n, κ, ε) | 1 ≤ n, 1 ≤ κ, 0 < ε ≤ 1}` with polylogarithmic scale
`L (n, κ, ε) = max n (max κ (1 / ε))`:
1. `ifQipmIterBound` is $\widetilde{\mathcal{O}}_L(\sqrt{n})$;
2. multiplying by any $\widetilde{\mathcal{O}}_L(n^3 \kappa^2 / \epsilon)$ per-step QRAM cost
   gives $\widetilde{\mathcal{O}}_L(n^{3.5} \kappa^2 / \epsilon)$;
3. multiplying by any $\widetilde{\mathcal{O}}_L(n^4)$ per-step arithmetic cost gives
   $\widetilde{\mathcal{O}}_L(n^{4.5})$;
4. literal line 885's omission of `n` from `polylog(κ, 1/ε)` is false (`¬ IsSoftOCost` when
   `L_lit = max κ (1 / ε)`). -/
theorem isSoftOCost_ifQipm_qram_and_arith {δ β μ₀ : ℝ}
    (hβδ : β < δ) (hμ₀ : 0 < μ₀)
    {qramStep arithStep : ℕ × ℝ × ℝ → ℝ}
    (hqram : IsSoftOCost
      {p : ℕ × ℝ × ℝ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ 1}
      qramStep (fun p ↦ (p.1 : ℝ) ^ (3 : ℝ) * p.2.1 ^ 2 / p.2.2)
      (fun p ↦ max (p.1 : ℝ) (max p.2.1 (1 / p.2.2))))
    (harith : IsSoftOCost
      {p : ℕ × ℝ × ℝ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ 1}
      arithStep (fun p ↦ (p.1 : ℝ) ^ (4 : ℝ))
      (fun p ↦ max (p.1 : ℝ) (max p.2.1 (1 / p.2.2)))) :
    let D : Set (ℕ × ℝ × ℝ) := {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ 1}
    let L : ℕ × ℝ × ℝ → ℝ := fun p ↦ max (p.1 : ℝ) (max p.2.1 (1 / p.2.2))
    IsSoftOCost D (fun p ↦ (ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ))
      (fun p ↦ Real.sqrt p.1) L ∧
    IsSoftOCost D (fun p ↦ (ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ) * qramStep p)
      (fun p ↦ (p.1 : ℝ) ^ (7 / 2 : ℝ) * p.2.1 ^ 2 / p.2.2) L ∧
    IsSoftOCost D (fun p ↦ (ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ) * arithStep p)
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ)) L ∧
    ¬ IsSoftOCost D (fun p ↦ (ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ) * (p.1 : ℝ) ^ (4 : ℝ))
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ)) (fun p ↦ max p.2.1 (1 / p.2.2)) := by
  set D : Set (ℕ × ℝ × ℝ) := {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ 1}
  set L : ℕ × ℝ × ℝ → ℝ := fun p ↦ max (p.1 : ℝ) (max p.2.1 (1 / p.2.2))
  have hdiff : 0 < δ - β := sub_pos.mpr hβδ
  set A : ℝ := 2 + Real.log (max 1 μ₀)
  have hA_pos : 0 < A := by
    have hln : 0 ≤ Real.log (max 1 μ₀) := Real.log_nonneg (le_max_left 1 μ₀)
    linarith
  have hiter : IsSoftOCost D (fun p ↦ (ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ))
      (fun p ↦ Real.sqrt p.1) L := by
    refine isSoftOCost_iff.mpr ⟨A / (δ - β) + 1, 1, by positivity, fun p hp ↦ ?_⟩
    rcases hp with ⟨hn1, _, hε0, hε1⟩
    have hn_ge1 : (1 : ℝ) ≤ p.1 := Nat.one_le_cast.mpr hn1
    have hrt_ge1 : 1 ≤ Real.sqrt p.1 := Real.one_le_sqrt.mpr hn_ge1
    set M : ℝ := max 2 (L p)
    have hM2 : 2 ≤ M := le_max_left _ _
    have hM_n : (p.1 : ℝ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM_invε : 1 / p.2.2 ≤ M :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hM_pos : 0 < M := by linarith
    have harg_pos : 0 < (p.1 : ℝ) * μ₀ / p.2.2 := by positivity
    have harg_le : (p.1 : ℝ) * μ₀ / p.2.2 ≤ M ^ 2 * max 1 μ₀ := by
      calc (p.1 : ℝ) * μ₀ / p.2.2
        _ = (p.1 : ℝ) * (1 / p.2.2) * μ₀ := by ring
        _ ≤ M * M * max 1 μ₀ :=
            mul_le_mul (mul_le_mul hM_n hM_invε (by positivity) hM_pos.le)
              (le_max_right 1 μ₀) hμ₀.le (by positivity)
        _ = M ^ 2 * max 1 μ₀ := by ring
    have hlog_le : Real.log ((p.1 : ℝ) * μ₀ / p.2.2) ≤ A * max 1 (Real.log M) := by
      have h1 : Real.log ((p.1 : ℝ) * μ₀ / p.2.2) ≤ Real.log (M ^ 2 * max 1 μ₀) :=
        Real.log_le_log harg_pos harg_le
      have h2 : Real.log (M ^ 2 * max 1 μ₀) = 2 * Real.log M + Real.log (max 1 μ₀) := by
        rw [Real.log_mul (pow_pos hM_pos 2).ne' (lt_of_lt_of_le zero_lt_one (le_max_left 1 μ₀)).ne',
          Real.log_pow]
        ring
      have hlogM_le : Real.log M ≤ max 1 (Real.log M) := le_max_right _ _
      have h1_le : 1 ≤ max 1 (Real.log M) := le_max_left _ _
      have hln_nn : 0 ≤ Real.log (max 1 μ₀) := Real.log_nonneg (le_max_left 1 μ₀)
      rw [h2] at h1
      calc Real.log ((p.1 : ℝ) * μ₀ / p.2.2)
        _ ≤ 2 * Real.log M + Real.log (max 1 μ₀) := h1
        _ ≤ 2 * max 1 (Real.log M) + Real.log (max 1 μ₀) * max 1 (Real.log M) :=
            add_le_add (by linarith) (le_mul_of_one_le_right hln_nn h1_le)
        _ = A * max 1 (Real.log M) := by ring
    have hceil_le : (ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ) ≤
        max 0 ((Real.sqrt p.1 / (δ - β)) * Real.log (p.1 * μ₀ / p.2.2)) + 1 := by
      rw [ifQipmIterBound_def]
      set x : ℝ := (Real.sqrt p.1 / (δ - β)) * Real.log (p.1 * μ₀ / p.2.2)
      by_cases hx : x ≤ 0
      · rw [Nat.ceil_eq_zero.mpr hx]; simp only [CharP.cast_eq_zero]; positivity
      · push Not at hx
        have hlt := Nat.ceil_lt_add_one hx.le
        have : max 0 x = x := max_eq_right hx.le
        linarith
    have hterm_le : max 0 ((Real.sqrt p.1 / (δ - β)) * Real.log (p.1 * μ₀ / p.2.2)) ≤
        (A / (δ - β)) * Real.sqrt p.1 * max 1 (Real.log M) := by
      refine max_le (by positivity) ?_
      calc (Real.sqrt p.1 / (δ - β)) * Real.log (p.1 * μ₀ / p.2.2)
        _ ≤ (Real.sqrt p.1 / (δ - β)) * (A * max 1 (Real.log M)) :=
            mul_le_mul_of_nonneg_left hlog_le (div_nonneg (Real.sqrt_nonneg _) hdiff.le)
        _ = (A / (δ - β)) * Real.sqrt p.1 * max 1 (Real.log M) := by ring
    have h1_le_prod : 1 ≤ Real.sqrt p.1 * max 1 (Real.log M) :=
      one_le_mul_of_one_le_of_one_le hrt_ge1 (le_max_left 1 _)
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), pow_one]
    calc (ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ)
      _ ≤ (A / (δ - β)) * Real.sqrt p.1 * max 1 (Real.log M) + 1 := by linarith
      _ ≤ (A / (δ - β)) * Real.sqrt p.1 * max 1 (Real.log M) +
            Real.sqrt p.1 * max 1 (Real.log M) := by linarith
      _ = (A / (δ - β) + 1) * Real.sqrt p.1 * max 1 (Real.log M) := by ring
  have hqram_tot : IsSoftOCost D
      (fun p ↦ (ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ) * qramStep p)
      (fun p ↦ (p.1 : ℝ) ^ (7 / 2 : ℝ) * p.2.1 ^ 2 / p.2.2) L := by
    have hm := isSoftOCost_mul hiter hqram
    obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp hm
    refine isSoftOCost_iff.mpr ⟨c, k, hc, fun p hp ↦ ?_⟩
    have hn_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp.1)
    have hrpow : Real.sqrt p.1 * ((p.1 : ℝ) ^ (3 : ℝ) * p.2.1 ^ 2 / p.2.2) =
        (p.1 : ℝ) ^ (7 / 2 : ℝ) * p.2.1 ^ 2 / p.2.2 := by
      rw [Real.sqrt_eq_rpow]
      have hsum : (p.1 : ℝ) ^ (1 / 2 : ℝ) * (p.1 : ℝ) ^ (3 : ℝ) = (p.1 : ℝ) ^ (7 / 2 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc (p.1 : ℝ) ^ (1 / 2 : ℝ) * ((p.1 : ℝ) ^ (3 : ℝ) * p.2.1 ^ 2 / p.2.2)
        _ = ((p.1 : ℝ) ^ (1 / 2 : ℝ) * (p.1 : ℝ) ^ (3 : ℝ)) * p.2.1 ^ 2 / p.2.2 := by ring
        _ = (p.1 : ℝ) ^ (7 / 2 : ℝ) * p.2.1 ^ 2 / p.2.2 := by rw [hsum]
    simpa only [hrpow] using hb p hp
  have harith_tot : IsSoftOCost D
      (fun p ↦ (ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ) * arithStep p)
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ)) L := by
    have hm := isSoftOCost_mul hiter harith
    obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp hm
    refine isSoftOCost_iff.mpr ⟨c, k, hc, fun p hp ↦ ?_⟩
    have hn_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp.1)
    have hrpow : Real.sqrt p.1 * (p.1 : ℝ) ^ (4 : ℝ) = (p.1 : ℝ) ^ (9 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
    simpa only [hrpow] using hb p hp
  refine ⟨hiter, hqram_tot, harith_tot, fun hbad ↦ ?_⟩
  obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp hbad
  have hlog2 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.add_one_lt_exp one_ne_zero])
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (c * (δ - β) + 1) / μ₀)
  let n : ℕ := max 1 N
  have hn1 : 1 ≤ n := le_max_left 1 N
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hN_le : (N : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right 1 N)
  have hpD : (n, (1 : ℝ), (1 : ℝ)) ∈ D := ⟨hn1, le_rfl, zero_lt_one, le_rfl⟩
  have hbound := hb (n, 1, 1) hpD
  have hlog_fac : max 1 (Real.log (max 2 (max (1 : ℝ) (1 / 1)))) = 1 := by
    rw [div_one, max_self, max_eq_left (by norm_num : (1 : ℝ) ≤ 2), max_eq_left hlog2.le]
  rw [hlog_fac, one_pow, mul_one] at hbound
  have hnμ₀_gt : Real.exp (c * (δ - β) + 1) < (n : ℝ) * μ₀ := by
    have hgt : Real.exp (c * (δ - β) + 1) / μ₀ < n := hN.trans_le hN_le
    exact (div_lt_iff₀ hμ₀).mp hgt
  have hlog_gt : c * (δ - β) + 1 < Real.log ((n : ℝ) * μ₀ / 1) := by
    rw [div_one, Real.lt_log_iff_exp_lt (mul_pos hn_pos hμ₀)]
    exact hnμ₀_gt
  have hiter_gt : c * Real.sqrt n < (ifQipmIterBound n δ β μ₀ 1 : ℝ) := by
    rw [ifQipmIterBound_def]
    have hmul : c * Real.sqrt n < (Real.sqrt n / (δ - β)) * Real.log ((n : ℝ) * μ₀ / 1) := by
      have h1 : c * (δ - β) < Real.log ((n : ℝ) * μ₀ / 1) := by linarith
      have hrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      calc c * Real.sqrt n
        _ = (Real.sqrt n / (δ - β)) * (c * (δ - β)) := by field_simp [hdiff.ne']
        _ < (Real.sqrt n / (δ - β)) * Real.log ((n : ℝ) * μ₀ / 1) :=
            mul_lt_mul_of_pos_left h1 (div_pos hrt_pos hdiff)
    exact hmul.trans_le (Nat.le_ceil _)
  have hrpow : Real.sqrt n * (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (9 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
  have hlhs_gt : c * (n : ℝ) ^ (9 / 2 : ℝ) <
      (ifQipmIterBound n δ β μ₀ 1 : ℝ) * (n : ℝ) ^ (4 : ℝ) := by
    calc c * (n : ℝ) ^ (9 / 2 : ℝ)
      _ = (c * Real.sqrt n) * (n : ℝ) ^ (4 : ℝ) := by rw [← hrpow]; ring
      _ < (ifQipmIterBound n δ β μ₀ 1 : ℝ) * (n : ℝ) ^ (4 : ℝ) :=
          mul_lt_mul_of_pos_right hiter_gt (Real.rpow_pos_of_pos hn_pos 4)
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le 4)),
    abs_of_nonneg (Real.rpow_nonneg hn_pos.le (9 / 2 : ℝ))] at hbound
  linarith

end Corollary2

end Papers.arxiv_2312_11253
