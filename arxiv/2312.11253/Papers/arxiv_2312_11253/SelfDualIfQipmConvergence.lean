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

public import Papers.arxiv_2312_11253.SelfDualIfQipm

/-!
# Section 5.3: Self-Dual IF-QIPM Single-Step & Trajectory Convergence (Theorem 6 Parts 1–3)

Formalizes single-step NT neighborhood preservation and linear complementarity contraction
(`inexactSdNtStep_converges`), trajectory invariants (`selfDualIfQipm_invariants`), and
`O(√(n + |m| + 2) log((n + |m| + 2) μ₀ / ε))` convergence (`selfDualIfQipm_converges`) for
repaired Theorem 6 from Section 5.3
(`sn-article.tex`, lines 1107–1125) of Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky
(`arXiv:2312.11253`), *Quantum Computing Inspired Iterative Refinement for Semidefinite
Optimization*, under standard Lean axioms. Coupled IR-IF-QIPM convergence and complexity bounds
(Theorem 6 Part 4, Theorem 7, Table 2) live in `SelfDualIrIfQipm`.

## Main declarations

- `inexactSdNtStep_converges`: single-step self-dual NT neighborhood preservation and two-sided
  complementarity contraction.
- `selfDualIfQipmIterBound`, `selfDualIfQipmIterBound_def`: repaired iteration bound using
  barrier parameter `Nsd n |m| = n + |m| + 2`.
- `selfDualIfQipm_invariants`: trajectory-level neighborhood invariance and active linear decay.
- `selfDualIfQipm_converges`: termination of Algorithm 4 within `selfDualIfQipmIterBound`.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix
open scoped MatrixOrder

private lemma reindex_posDef_iff' {α β : Type*} (e : α ≃ β) (A : Matrix α α ℝ) :
    (Matrix.reindex e e A).PosDef ↔ A.PosDef := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ by simpa only [Matrix.reindex_apply] using h.submatrix e.symm.injective⟩
  have hsub : (Matrix.reindex e e A).submatrix e e = A := by ext i j; simp [Matrix.reindex_apply]
  simpa only [hsub] using h.submatrix e.injective

private lemma homotopy_posDef_of_symm_mul_posDef_fintype {ν : Type*} [Fintype ν] [Nonempty ν]
    {V D₁ D₂ : Matrix ν ν ℝ} (hV : V.PosDef) (hD₁ : D₁.IsSymm)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 / 2 : ℝ) • ((V + t • D₁) * (V + t • D₂) + (V + t • D₂) * (V + t • D₁))).PosDef) :
    (V + D₁).PosDef := by
  have : NeZero (Fintype.card ν) := ⟨Fintype.card_ne_zero⟩
  let e : ν ≃ Fin (Fintype.card ν) := Fintype.equivFin ν
  have hrm : ∀ A B : Matrix ν ν ℝ,
      Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := fun A B ↦ by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e.symm fun k ↦ A (e.symm i) k * B k (e.symm j)).symm
  rw [← reindex_posDef_iff' e (V + D₁)]
  have hra : ∀ A B : Matrix ν ν ℝ,
      Matrix.reindex e e (A + B) = Matrix.reindex e e A + Matrix.reindex e e B :=
    fun A B ↦ by ext i j; rfl
  have hrs : ∀ (c : ℝ) (A : Matrix ν ν ℝ),
      Matrix.reindex e e (c • A) = c • Matrix.reindex e e A :=
    fun c A ↦ by ext i j; rfl
  have hD₁_re : (Matrix.reindex e e D₁).IsSymm := by
    ext i j; simp [Matrix.reindex_apply, hD₁.apply]
  refine homotopy_posDef_of_symm_mul_posDef (D₂ := Matrix.reindex e e D₂)
    ((reindex_posDef_iff' e V).mpr hV) hD₁_re fun t ht ↦ ?_
  have heq : (1 / 2 : ℝ) • ((Matrix.reindex e e V + t • Matrix.reindex e e D₁) *
        (Matrix.reindex e e V + t • Matrix.reindex e e D₂) +
        (Matrix.reindex e e V + t • Matrix.reindex e e D₂) *
        (Matrix.reindex e e V + t • Matrix.reindex e e D₁)) =
      Matrix.reindex e e ((1 / 2 : ℝ) • ((V + t • D₁) * (V + t • D₂) +
        (V + t • D₂) * (V + t • D₁))) := by
    rw [hrs, hra, hrm, hrm, hra, hra, hrs, hrs]
  change ((1 / 2 : ℝ) • ((Matrix.reindex e e V + t • Matrix.reindex e e D₁) *
        (Matrix.reindex e e V + t • Matrix.reindex e e D₂) +
        (Matrix.reindex e e V + t • Matrix.reindex e e D₂) *
        (Matrix.reindex e e V + t • Matrix.reindex e e D₁))).PosDef
  rw [heq, reindex_posDef_iff']; exact hM t ht


/-! ### 3. Repaired Theorems 6 & 7: Convergence, Complexity, and IR-IF-QIPM -/

section RepairedTheorems6And7

open scoped Matrix.Norms.L2Operator

private lemma isSymm_mul_self' {ν : Type*} [Fintype ν] {M : Matrix ν ν ℝ} (hM : M.IsSymm) :
    (M * M).IsSymm := by rw [IsSymm, transpose_mul, hM.eq]

private lemma isSymm_cong_left' {ν : Type*} [Fintype ν] {P M : Matrix ν ν ℝ} (hM : M.IsSymm) :
    (P * M * Pᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, ← Matrix.mul_assoc]

private lemma frob_add_sq_of_trace_zero {ν : Type*} [Fintype ν]
    {A B : Matrix ν ν ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hAB : (A * B).trace = 0) :
    matrixFrobNorm (A + B) ^ 2 = matrixFrobNorm A ^ 2 + matrixFrobNorm B ^ 2 := by
  classical
  rw [matrixFrobNorm_sq_isSymm (hA.add hB), Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    trace_add, trace_add, trace_add, trace_mul_comm B A, hAB, ← matrixFrobNorm_sq_isSymm hA,
    ← matrixFrobNorm_sq_isSymm hB]
  ring

private lemma blkNtStep_converges {ν : Type*} [Fintype ν] [DecidableEq ν] [Nonempty ν]
    {P X S ΔX ΔS rc : Matrix ν ν ℝ} {γ δ β μ : ℝ}
    (hP_unit : IsUnit P) (hX_pd : X.PosDef) (hS_pd : S.PosDef)
    (hV_eq_S : P⁻¹ᵀ * S * P⁻¹ = P * X * Pᵀ)
    (hΔX_symm : ΔX.IsSymm) (hΔS_symm : ΔS.IsSymm)
    (hrc_symm : rc.IsSymm) (hrc_norm : matrixFrobNorm rc ≤ β * μ)
    (horth : (ΔX * ΔS).trace = 0)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (_hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 ≤ β)
    (hμ_pos : 0 < μ) (hμ_tr : (X * S).trace = (Fintype.card ν : ℝ) * μ)
    (hcent : matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ)
    (hparam : β + (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 / (2 * (1 - γ)) ≤
      γ * (1 - (δ + β) / Real.sqrt (Fintype.card ν)))
    (hzt : zhangTransform P (X * ΔS + ΔX * S) =
      ((1 - δ / Real.sqrt (Fintype.card ν)) * μ) • (1 : Matrix ν ν ℝ) -
        zhangTransform P (X * S) + rc) :
    (X + ΔX).PosDef ∧ (S + ΔS).PosDef ∧
      let μ₁ := ((X + ΔX) * (S + ΔS)).trace / Fintype.card ν
      0 < μ₁ ∧ ((X + ΔX) * (S + ΔS)).trace = (Fintype.card ν : ℝ) * μ₁ ∧
        matrixFrobNorm (sdoCentralityMatrix (X + ΔX) (S + ΔS) μ₁) ≤ γ * μ₁ := by
  have hn_pos : (0 : ℝ) < Fintype.card ν := Nat.cast_pos.mpr Fintype.card_pos
  have hrt_pos : 0 < Real.sqrt (Fintype.card ν) := Real.sqrt_pos.mpr hn_pos
  have hrt_one : 1 ≤ Real.sqrt (Fintype.card ν) :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX_pd.isHermitian
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS_pd.isHermitian
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP_unit
  have hPinv_unit : IsUnit P⁻¹ := (isUnit_iff_isUnit_det P⁻¹).mpr (isUnit_nonsing_inv_det P hP_det)
  have hPtPinv : Pᵀ * P⁻¹ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul P hP_det, transpose_one]
  have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul P hP_det
  have hconj : ∀ A B : Matrix ν ν ℝ,
      (P * A * Pᵀ) * (P⁻¹ᵀ * B * P⁻¹) = P * (A * B) * P⁻¹ := fun A B ↦ by
    calc (P * A * Pᵀ) * (P⁻¹ᵀ * B * P⁻¹) = P * A * (Pᵀ * P⁻¹ᵀ) * B * P⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = P * (A * B) * P⁻¹ := by rw [hPtPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr_conj : ∀ M : Matrix ν ν ℝ, (P * M * P⁻¹).trace = M.trace := fun M ↦ by
    rw [trace_mul_comm (P * M) P⁻¹, ← Matrix.mul_assoc P⁻¹ P, hPinvP, Matrix.one_mul]
  set V : Matrix ν ν ℝ := P * X * Pᵀ
  have hV_symm : V.IsSymm := isSymm_cong_left' hX_symm
  have hV_pd : V.PosDef := by
    simpa only [V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hP_unit.posDef_star_right_conjugate_iff.mpr hX_pd
  have hVV_eq : V * V = P * (X * S) * P⁻¹ := by
    conv_lhs => rhs; rw [← hV_eq_S]
    exact hconj X S
  have htr_vv : (V * V).trace = (X * S).trace := by rw [hVV_eq, htr_conj]
  have hVV_cent : matrixFrobNorm (V * V - μ • 1) ≤ γ * μ := by
    have htr2 : (V * V * (V * V)).trace = (X * S * (X * S)).trace := by
      have hsq : V * V * (V * V) = P * (X * S * (X * S)) * P⁻¹ := by
        rw [hVV_eq]
        calc P * (X * S) * P⁻¹ * (P * (X * S) * P⁻¹)
          _ = P * (X * S) * (P⁻¹ * P) * (X * S) * P⁻¹ := by simp only [Matrix.mul_assoc]
          _ = P * (X * S * (X * S)) * P⁻¹ := by
              rw [hPinvP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hsq, htr_conj]
    have hsq_eq : matrixFrobNorm (V * V - μ • 1) ^ 2 =
        matrixFrobNorm (sdoCentralityMatrix X S μ) ^ 2 := by
      rw [matrixFrobNorm_sq_isSymm ((isSymm_mul_self' hV_symm).sub (isSymm_one.smul μ)),
        matrixFrobNorm_sdoCentralityMatrix_sq hX_pd hS_pd μ]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul, htr_vv, htr2]; ring
    exact (sq_le_sq₀ (matrixFrobNorm_nonneg _) (mul_nonneg hγ0.le hμ_pos.le)).mp
      (hsq_eq ▸ pow_le_pow_left₀ (matrixFrobNorm_nonneg _) hcent 2)
  set ΔXt : Matrix ν ν ℝ := P * ΔX * Pᵀ
  set ΔSt : Matrix ν ν ℝ := P⁻¹ᵀ * ΔS * P⁻¹
  have hΔXt_symm : ΔXt.IsSymm := isSymm_cong_left' hΔX_symm
  have hΔSt_symm : ΔSt.IsSymm := by
    simpa only [ΔSt, transpose_transpose] using isSymm_cong_left' (P := P⁻¹ᵀ) hΔS_symm
  have horth_t : (ΔXt * ΔSt).trace = 0 := by rw [hconj, htr_conj, horth]
  set σ : ℝ := 1 - δ / Real.sqrt (Fintype.card ν)
  set U : Matrix ν ν ℝ := ΔXt + ΔSt
  set R : Matrix ν ν ℝ := (σ * μ) • 1 - V * V + rc
  have hlyap : (1 / 2 : ℝ) • (V * U + U * V) = R := by
    have hxs_zt : zhangTransform P (X * S) = V * V := by
      have hsym : (P * (X * S) * P⁻¹).IsSymm := hVV_eq ▸ isSymm_mul_self' hV_symm
      have ht : P⁻¹ᵀ * (X * S)ᵀ * Pᵀ = P * (X * S) * P⁻¹ := by
        simpa only [transpose_mul, Matrix.mul_assoc] using hsym.eq
      rw [zhangTransform_def, ht, ← two_smul ℝ (P * (X * S) * P⁻¹), smul_smul, ← hVV_eq]; norm_num
    have hstep_zt : zhangTransform P (X * ΔS + ΔX * S) = (1 / 2 : ℝ) • (V * U + U * V) := by
      have h1 : P * (X * ΔS) * P⁻¹ = V * ΔSt := (hconj X ΔS).symm
      have h2 : P * (ΔX * S) * P⁻¹ = ΔXt * V := hV_eq_S ▸ (hconj ΔX S).symm
      have ht : P⁻¹ᵀ * (X * ΔS + ΔX * S)ᵀ * Pᵀ = (P * (X * ΔS + ΔX * S) * P⁻¹)ᵀ := by
        simp only [transpose_mul, transpose_add, Matrix.mul_assoc]
      rw [zhangTransform_def, ht, Matrix.mul_add, Matrix.add_mul, h1, h2, transpose_add,
        transpose_mul, hV_symm.eq, hΔSt_symm.eq, transpose_mul, hV_symm.eq, hΔXt_symm.eq]
      congr 1; simp only [U, Matrix.mul_add, Matrix.add_mul]; abel
    rw [← hstep_zt, hzt, hxs_zt]
  have hR_norm : matrixFrobNorm R ≤ (Real.sqrt (γ ^ 2 + δ ^ 2) + β) * μ := by
    let D₁ : Matrix ν ν ℝ := (-(δ / Real.sqrt (Fintype.card ν)) * μ) • 1
    let D₂ : Matrix ν ν ℝ := μ • 1 - V * V
    have hR_eq : R = D₁ + D₂ + rc := by
      ext i j; simp only [R, D₁, D₂, σ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; ring
    have hD₁_symm : D₁.IsSymm := isSymm_one.smul _
    have hD₂_symm : D₂.IsSymm := (isSymm_one.smul μ).sub (isSymm_mul_self' hV_symm)
    have hD₂_tr : D₂.trace = 0 := by
      simp only [D₂, trace_sub, trace_smul, trace_one, smul_eq_mul, htr_vv, hμ_tr]; ring
    have hD₁_sq : matrixFrobNorm D₁ ^ 2 = δ ^ 2 * μ ^ 2 := by
      rw [matrixFrobNorm_sq_isSymm hD₁_symm]
      simp only [D₁, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, trace_smul, trace_one,
        smul_eq_mul]
      field_simp [hrt_pos.ne']; rw [Real.sq_sqrt hn_pos.le]
    have hD₂_sq : matrixFrobNorm D₂ ^ 2 ≤ (γ * μ) ^ 2 := by
      have hneg : matrixFrobNorm D₂ = matrixFrobNorm (V * V - μ • 1) := by
        rw [← matrixFrobNorm_neg]; congr 1; simp [D₂]
      exact hneg ▸ pow_le_pow_left₀ (matrixFrobNorm_nonneg _) hVV_cent 2
    have hD12_sq : matrixFrobNorm (D₁ + D₂) ^ 2 ≤ (Real.sqrt (γ ^ 2 + δ ^ 2) * μ) ^ 2 := by
      rw [frob_add_sq_of_trace_zero hD₁_symm hD₂_symm (by simp [D₁, hD₂_tr]),
        mul_pow, Real.sq_sqrt (by positivity), hD₁_sq]
      linarith [show (γ * μ) ^ 2 + δ ^ 2 * μ ^ 2 = (γ ^ 2 + δ ^ 2) * μ ^ 2 by ring]
    have hD12 : matrixFrobNorm (D₁ + D₂) ≤ Real.sqrt (γ ^ 2 + δ ^ 2) * μ :=
      (sq_le_sq₀ (matrixFrobNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hμ_pos.le)).mp hD12_sq
    rw [hR_eq]
    exact (matrixFrobNorm_add_le _ _).trans (by linarith [add_le_add hD12 hrc_norm])
  have hU_sq : matrixFrobNorm U ^ 2 ≤ (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 * μ / (1 - γ) := by
    have hden : 0 < (1 - γ) * μ := mul_pos (sub_pos.mpr hγ1) hμ_pos
    calc matrixFrobNorm U ^ 2
      _ ≤ matrixFrobNorm R ^ 2 / ((1 - γ) * μ) :=
          lyapunov_half_mul_frob_le hV_pd hγ1 hμ_pos hVV_cent hlyap
      _ ≤ ((Real.sqrt (γ ^ 2 + δ ^ 2) + β) * μ) ^ 2 / ((1 - γ) * μ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (matrixFrobNorm_nonneg _) hR_norm 2) hden.le
      _ = (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 * μ / (1 - γ) := by
          field_simp [hμ_pos.ne', (sub_pos.mpr hγ1).ne']
  set Qquad : Matrix ν ν ℝ := (1 / 2 : ℝ) • (ΔXt * ΔSt + ΔSt * ΔXt)
  have hQquad_norm :
      matrixFrobNorm Qquad ≤ (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 * μ / (2 * (1 - γ)) := by
    have hprod_le :
        matrixFrobNorm ΔXt * matrixFrobNorm ΔSt ≤ (1 / 2 : ℝ) * matrixFrobNorm U ^ 2 := by
      rw [frob_add_sq_of_trace_zero hΔXt_symm hΔSt_symm horth_t]
      nlinarith [sq_nonneg (matrixFrobNorm ΔXt - matrixFrobNorm ΔSt)]
    have hQ1 : matrixFrobNorm Qquad ≤ matrixFrobNorm ΔXt * matrixFrobNorm ΔSt := by
      have h2 := matrixFrobNorm_mul_le ΔSt ΔXt; rw [mul_comm (matrixFrobNorm ΔSt)] at h2
      calc matrixFrobNorm Qquad
        _ = (1 / 2 : ℝ) * matrixFrobNorm (ΔXt * ΔSt + ΔSt * ΔXt) := by
            rw [matrixFrobNorm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (matrixFrobNorm (ΔXt * ΔSt) + matrixFrobNorm (ΔSt * ΔXt)) :=
            mul_le_mul_of_nonneg_left (matrixFrobNorm_add_le _ _) (by norm_num)
        _ ≤ matrixFrobNorm ΔXt * matrixFrobNorm ΔSt := by linarith [matrixFrobNorm_mul_le ΔXt ΔSt]
    calc matrixFrobNorm Qquad ≤ (1 / 2 : ℝ) * matrixFrobNorm U ^ 2 := hQ1.trans hprod_le
      _ ≤ (1 / 2 : ℝ) * ((Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 * μ / (1 - γ)) :=
          mul_le_mul_of_nonneg_left hU_sq (by norm_num)
      _ = (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 * μ / (2 * (1 - γ)) := by
          field_simp [(sub_pos.mpr hγ1).ne']
  have h_pos_low : 0 < 1 - (δ + β) / Real.sqrt (Fintype.card ν) := by
    have hsq_pos : 0 < Real.sqrt (γ ^ 2 + δ ^ 2) + β :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) hβ0
    exact pos_of_mul_pos_right ((add_pos_of_nonneg_of_pos hβ0
      (div_pos (sq_pos_of_pos hsq_pos) (by linarith))).trans_le hparam) hγ0.le
  have hσ_pos : 0 < σ := by
    have h2 : δ / Real.sqrt (Fintype.card ν) < 1 := (div_lt_one hrt_pos).mpr (hδ1.trans_le hrt_one)
    dsimp [σ]; linarith
  have hU_eq : (1 / 2 : ℝ) • (V * ΔXt + V * ΔSt + ΔXt * V + ΔSt * V) =
      (σ * μ) • 1 - V * V + rc := by
    simpa only [U, Matrix.mul_add, Matrix.add_mul, add_assoc] using hlyap.trans rfl
  have hM_hom : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 / 2 : ℝ) • ((V + t • ΔXt) * (V + t • ΔSt) +
        (V + t • ΔSt) * (V + t • ΔXt))).PosDef := by
    intro t ht
    have hE_norm : matrixFrobNorm (rc + t • Qquad) ≤ γ * (σ * μ) := by
      have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have hle : 1 - (δ + β) / Real.sqrt (Fintype.card ν) ≤ σ := by
        dsimp [σ]; rw [add_div]; linarith [div_nonneg hβ0 hrt_pos.le]
      calc matrixFrobNorm (rc + t • Qquad)
        _ ≤ matrixFrobNorm rc + |t| * matrixFrobNorm Qquad := by
            rw [← Real.norm_eq_abs, ← matrixFrobNorm_smul]; exact matrixFrobNorm_add_le _ _
        _ ≤ β * μ + 1 * ((Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 * μ / (2 * (1 - γ))) :=
            add_le_add hrc_norm (mul_le_mul htabs hQquad_norm (matrixFrobNorm_nonneg _) zero_le_one)
        _ = (β + (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 / (2 * (1 - γ))) * μ := by ring
        _ ≤ (γ * (1 - (δ + β) / Real.sqrt (Fintype.card ν))) * μ :=
            mul_le_mul_of_nonneg_right hparam hμ_pos.le
        _ ≤ γ * (σ * μ) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hγ0.le) hμ_pos.le
    have hN_pd : ((σ * μ) • 1 + (rc + t • Qquad)).PosDef := by
      have hσμ : 0 < σ * μ := mul_pos hσ_pos hμ_pos
      have ht1 : (ΔXt * ΔSt)ᵀ = ΔSt * ΔXt := by rw [transpose_mul, hΔXt_symm.eq, hΔSt_symm.eq]
      have ht2 : (ΔSt * ΔXt)ᵀ = ΔXt * ΔSt := by rw [transpose_mul, hΔXt_symm.eq, hΔSt_symm.eq]
      have hQquad_symm : Qquad.IsSymm := by
        rw [IsSymm, transpose_smul, transpose_add, ht1, ht2, add_comm]
      exact posDef_smul_one_add_of_frob_lt (hrc_symm.add (hQquad_symm.smul t))
        (hE_norm.trans_lt (mul_lt_of_lt_one_left hσμ hγ1))
    have hVV_pd : (V * V).PosDef := by
      simpa only [Matrix.mul_one, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        hV_symm.eq] using (hV_pd.isUnit.posDef_star_right_conjugate_iff (x := 1)).mpr PosDef.one
    have hM_eq : (1 / 2 : ℝ) • ((V + t • ΔXt) * (V + t • ΔSt) + (V + t • ΔSt) * (V + t • ΔXt)) =
        (1 - t) • (V * V) + t • ((σ * μ) • 1 + (rc + t • Qquad)) := by
      ext i j; have hUV := congrFun (congrFun hU_eq i) j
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
    homotopy_posDef_of_symm_mul_posDef_fintype (D₂ := ΔSt) hV_pd hΔXt_symm hM_hom
  have hB1_pd : (V + ΔSt).PosDef :=
    homotopy_posDef_of_symm_mul_posDef_fintype (D₂ := ΔXt) hV_pd hΔSt_symm fun t ht ↦ by
      rw [add_comm]; exact hM_hom t ht
  have hX1_pd : (X + ΔX).PosDef := by
    have heq : P * (X + ΔX) * star P = V + ΔXt := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      simp only [V, ΔXt, Matrix.mul_add, Matrix.add_mul]
    exact hP_unit.posDef_star_right_conjugate_iff.mp (heq ▸ hA1_pd)
  have hS1_pd : (S + ΔS).PosDef := by
    have heq : star P⁻¹ * (S + ΔS) * P⁻¹ = V + ΔSt := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← hV_eq_S]
      simp only [ΔSt, Matrix.mul_add, Matrix.add_mul]
    exact hPinv_unit.posDef_star_left_conjugate_iff.mp (heq ▸ hB1_pd)
  have hupd : ((X + ΔX) * (S + ΔS)).trace = σ * (X * S).trace + rc.trace := by
    have htr_z := congrArg Matrix.trace hzt
    simp only [trace_zhangTransform hP_unit, trace_add, trace_sub, trace_smul, trace_one,
      smul_eq_mul, hμ_tr] at htr_z
    have hexp : ((X + ΔX) * (S + ΔS)).trace =
        (X * S).trace + ((X * ΔS).trace + (ΔX * S).trace) + (ΔX * ΔS).trace := by
      simp only [Matrix.add_mul, Matrix.mul_add, trace_add]; ring
    rw [hexp, horth, hμ_tr]; linarith
  have hlow : (1 - (δ + β) / Real.sqrt (Fintype.card ν)) * (X * S).trace ≤
      ((X + ΔX) * (S + ΔS)).trace := by
    have hcs := (abs_trace_le_sqrt_card_mul_matrixFrobNorm rc).trans
      (mul_le_mul_of_nonneg_left hrc_norm (Real.sqrt_nonneg _))
    have hscale : Real.sqrt (Fintype.card ν) * (β * μ) =
        (β / Real.sqrt (Fintype.card ν)) * (X * S).trace := by
      calc Real.sqrt (Fintype.card ν) * (β * μ)
        _ = (β / Real.sqrt (Fintype.card ν)) *
              ((Real.sqrt (Fintype.card ν) * Real.sqrt (Fintype.card ν)) * μ) := by
            field_simp [hrt_pos.ne']
        _ = (β / Real.sqrt (Fintype.card ν)) * (X * S).trace := by
            rw [Real.mul_self_sqrt hn_pos.le, hμ_tr]
    rw [hscale, abs_le] at hcs
    have : (1 - (δ + β) / Real.sqrt (Fintype.card ν)) * (X * S).trace =
        σ * (X * S).trace - (β / Real.sqrt (Fintype.card ν)) * (X * S).trace := by dsimp [σ]; ring
    linarith [hcs.1]
  set μ₁ : ℝ := ((X + ΔX) * (S + ΔS)).trace / Fintype.card ν
  have hμ₁_tr : ((X + ΔX) * (S + ΔS)).trace = (Fintype.card ν : ℝ) * μ₁ := by
    dsimp [μ₁]; field_simp [hn_pos.ne']
  have hμ₁_pos : 0 < μ₁ :=
    div_pos ((mul_pos h_pos_low (hμ_tr ▸ mul_pos hn_pos hμ_pos)).trans_le hlow) hn_pos
  have hcent1 : matrixFrobNorm (sdoCentralityMatrix (X + ΔX) (S + ΔS) μ₁) ≤ γ * μ₁ := by
    have hsim : (X + ΔX) * (S + ΔS) = P⁻¹ * ((V + ΔXt) * (V + ΔSt)) * P := by
      have hA_eq : V + ΔXt = P * (X + ΔX) * Pᵀ := by simp [V, ΔXt, Matrix.mul_add, Matrix.add_mul]
      have hB_eq : V + ΔSt = P⁻¹ᵀ * (S + ΔS) * P⁻¹ := by
        rw [← hV_eq_S]; simp [ΔSt, Matrix.mul_add, Matrix.add_mul]
      rw [hA_eq, hB_eq, hconj]
      calc (X + ΔX) * (S + ΔS)
        _ = P⁻¹ * P * ((X + ΔX) * (S + ΔS)) * (P⁻¹ * P) := by
            rw [hPinvP, Matrix.one_mul, Matrix.mul_one]
        _ = P⁻¹ * (P * ((X + ΔX) * (S + ΔS)) * P⁻¹) * P := by simp only [Matrix.mul_assoc]
    have hle_sym := matrixFrobNorm_sdoCentralityMatrix_conj_le_symm hP_unit hX1_pd hS1_pd
      (hV_symm.add hΔXt_symm) (hV_symm.add hΔSt_symm) hsim μ₁
    have hμ₁_sub : σ * μ - μ₁ = -(rc.trace / Fintype.card ν) := by
      have h1 : (Fintype.card ν : ℝ) * μ₁ = σ * ((Fintype.card ν : ℝ) * μ) + rc.trace := by
        rw [hμ_tr] at hupd; dsimp [μ₁]; field_simp [hn_pos.ne']; linarith
      field_simp [hn_pos.ne']; linarith
    have hsym_eq : (1 / 2 : ℝ) • ((V + ΔXt) * (V + ΔSt) + (V + ΔSt) * (V + ΔXt)) - μ₁ • 1 =
        (rc - (rc.trace / Fintype.card ν) • 1) + Qquad := by
      ext i j; have hUV := congrFun (congrFun hU_eq i) j
      have hσ_ij := congrFun (congrFun (congrArg (· • (1 : Matrix ν ν ℝ)) hμ₁_sub) i) j
      simp only [Qquad, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hUV hσ_ij ⊢; linarith
    have hrc_proj : matrixFrobNorm (rc - (rc.trace / Fintype.card ν) • 1) ≤ β * μ := by
      have hsq : matrixFrobNorm (rc - (rc.trace / Fintype.card ν) • 1) ^ 2 ≤
          matrixFrobNorm rc ^ 2 := by
        rw [matrixFrobNorm_sq_isSymm (hrc_symm.sub (isSymm_one.smul _)),
          matrixFrobNorm_sq_isSymm hrc_symm]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul, trace_one, smul_eq_mul]
        field_simp [hn_pos.ne']; nlinarith [sq_nonneg rc.trace]
      exact ((sq_le_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg rc)).mp hsq).trans hrc_norm
    have hμ_le_μ₁ : (1 - (δ + β) / Real.sqrt (Fintype.card ν)) * μ ≤ μ₁ := by
      have h1 : (Fintype.card ν : ℝ) * ((1 - (δ + β) / Real.sqrt (Fintype.card ν)) * μ) ≤
          (Fintype.card ν : ℝ) * μ₁ := by
        calc (Fintype.card ν : ℝ) * ((1 - (δ + β) / Real.sqrt (Fintype.card ν)) * μ)
          _ = (1 - (δ + β) / Real.sqrt (Fintype.card ν)) * (X * S).trace := by rw [hμ_tr]; ring
          _ ≤ ((X + ΔX) * (S + ΔS)).trace := hlow
          _ = (Fintype.card ν : ℝ) * μ₁ := hμ₁_tr
      exact (mul_le_mul_iff_right₀ hn_pos).mp h1
    calc matrixFrobNorm (sdoCentralityMatrix (X + ΔX) (S + ΔS) μ₁)
      _ ≤ matrixFrobNorm ((rc - (rc.trace / Fintype.card ν) • 1) + Qquad) := by
          rwa [hsym_eq] at hle_sym
      _ ≤ matrixFrobNorm (rc - (rc.trace / Fintype.card ν) • 1) + matrixFrobNorm Qquad :=
          matrixFrobNorm_add_le _ _
      _ ≤ β * μ + (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 * μ / (2 * (1 - γ)) :=
          add_le_add hrc_proj hQquad_norm
      _ = (β + (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 / (2 * (1 - γ))) * μ := by ring
      _ ≤ γ * ((1 - (δ + β) / Real.sqrt (Fintype.card ν)) * μ) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hparam hμ_pos.le
      _ ≤ γ * μ₁ := mul_le_mul_of_nonneg_left hμ_le_μ₁ hγ0.le
  exact ⟨hX1_pd, hS1_pd, hμ₁_pos, hμ₁_tr, hcent1⟩

private lemma scalar_nt_balance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < Real.sqrt (Real.sqrt (b / a)) ∧
      (Real.sqrt (Real.sqrt (b / a)))⁻¹ * b * (Real.sqrt (Real.sqrt (b / a)))⁻¹ =
        Real.sqrt (Real.sqrt (b / a)) * a * Real.sqrt (Real.sqrt (b / a)) := by
  have hdiv : 0 < b / a := div_pos hb ha
  have h1 : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr hdiv
  set p := Real.sqrt (Real.sqrt (b / a))
  have hp : 0 < p := Real.sqrt_pos.mpr h1
  have h4 : p ^ 4 = b / a := by
    calc p ^ 4 = (p ^ 2) ^ 2 := by ring
      _ = Real.sqrt (b / a) ^ 2 := by rw [Real.sq_sqrt h1.le]
      _ = b / a := Real.sq_sqrt hdiv.le
  have hba : b = a * p ^ 4 := by rw [h4, mul_div_cancel₀ b ha.ne']
  exact ⟨hp, by calc p⁻¹ * b * p⁻¹ = p⁻¹ * (a * p ^ 4) * p⁻¹ := by conv_lhs => rw [hba]
    _ = p * a * p := by field_simp [hp.ne']⟩

/-- **Repaired Theorem 6 single-step convergence (`sn-article.tex`, lines 1107–1125)**: under
Nesterov–Todd scaling `P = sdpNtScalingG X S`, `(y, X, τ, θ, u, S, φ, ρ) ∈ \mathcal{N}_F(\gamma)`,
and the repaired NT parameter inequality with `Nsd n |m| = n + |m| + 2`, every inexact self-dual
OSS step preserves `IsSelfDualFrobeniusNeighborhood` and satisfies the sharp two-sided
complementarity bounds with `(δ ± β) / Real.sqrt (Nsd n |m|)`. -/
theorem inexactSdNtStep_converges {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {γ δ β : ℝ}
    {y u Δy Δu : m → ℝ} {X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    {τ θ φ ρ Δτ Δθ Δφ Δρ : ℝ}
    {lam : SdIdx n m → ℝ} {rMat : Matrix (Fin n) (Fin n) ℝ} {rVec : m → ℝ} {rτ rθ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm)
    (hNF : IsSelfDualFrobeniusNeighborhood A b C γ y X τ θ u S φ ρ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 ≤ β)
    (hparam : β + (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 / (2 * (1 - γ)) ≤
      γ * (1 - (δ + β) / Real.sqrt (Nsd n (Fintype.card m))))
    (hstep : IsInexactSdOssStep A b C (sdpNtScalingG X S) y X τ θ u S φ ρ
      (1 - δ / Real.sqrt (Nsd n (Fintype.card m)))
      (((X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ) / Nsd n (Fintype.card m))
      β lam Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ rMat rVec rτ rθ) :
    IsSelfDualFrobeniusNeighborhood A b C γ
        (y + Δy) (X + ΔX) (τ + Δτ) (θ + Δθ) (u + Δu) (S + ΔS) (φ + Δφ) (ρ + Δρ) ∧
      ((1 - (δ + β) / Real.sqrt (Nsd n (Fintype.card m))) *
          ((X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ) ≤
        ((X + ΔX) * (S + ΔS)).trace + (y + Δy) ⬝ᵥ (u + Δu) +
          (τ + Δτ) * (φ + Δφ) + (θ + Δθ) * (ρ + Δρ) ∧
        ((X + ΔX) * (S + ΔS)).trace + (y + Δy) ⬝ᵥ (u + Δu) +
          (τ + Δτ) * (φ + Δφ) + (θ + Δθ) * (ρ + Δρ) ≤
        (1 - (δ - β) / Real.sqrt (Nsd n (Fintype.card m))) *
          ((X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ)) := by
  rcases isSelfDualFrobeniusNeighborhood_iff_sdBlockMat.mp hNF with
    ⟨hInt, μ', hμ'_pos, hμ'_tr, hcent'⟩
  rcases isSelfDualInterior_iff.mp hInt with ⟨hy, hX_pd, hτ, hθ, hu, hS_pd, hφ, hρ, -⟩
  have hN_pos : (0 : ℝ) < Nsd n (Fintype.card m) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_Nsd n (Fintype.card m)))
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX_pd.isHermitian
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS_pd.isHermitian
  set μ : ℝ := ((X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ) / Nsd n (Fintype.card m)
  have hμ_eq_μ' : μ = μ' := by
    dsimp [μ]; rw [← trace_sdBlockMat_mul, hμ'_tr, card_sdBlkIdx, mul_div_cancel_left₀ _ hN_pos.ne']
  have hμ_pos : 0 < μ := hμ_eq_μ'.symm ▸ hμ'_pos
  have hμ_tr_sd : (X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ = (Nsd n (Fintype.card m) : ℝ) * μ := by
    dsimp [μ]; field_simp [hN_pos.ne']
  set X_blk := sdBlockMat X y τ θ
  set S_blk := sdBlockMat S u φ ρ
  set ΔX_blk := sdBlockMat ΔX Δy Δτ Δθ
  set ΔS_blk := sdBlockMat ΔS Δu Δφ Δρ
  set R_blk := sdBlockMat rMat rVec rτ rθ
  set P : Matrix (Fin n) (Fin n) ℝ := sdpNtScalingG X S
  let p_vec : m → ℝ := fun i ↦ Real.sqrt (Real.sqrt (u i / y i))
  let p_τ : ℝ := Real.sqrt (Real.sqrt (φ / τ))
  let p_θ : ℝ := Real.sqrt (Real.sqrt (ρ / θ))
  set P_blk := sdBlockMat P p_vec p_τ p_θ
  have hP_unit : IsUnit P := isUnit_sdpNtScalingG hX_pd hS_pd
  have hp_vec : ∀ i : m, 0 < p_vec i ∧ (p_vec i)⁻¹ * u i * (p_vec i)⁻¹ =
      p_vec i * y i * p_vec i := fun i ↦ scalar_nt_balance (hy i) (hu i)
  have hp_τ := scalar_nt_balance hτ hφ
  have hp_θ := scalar_nt_balance hθ hρ
  have hP_blk_unit : IsUnit P_blk :=
    isUnit_sdBlockMat hP_unit (fun i ↦ (hp_vec i).1.ne') hp_τ.1.ne' hp_θ.1.ne'
  have hPinv_symm : (P⁻¹).IsSymm := by
    rw [IsSymm, transpose_nonsing_inv, (sdpNtScalingG_isSymm X S).eq]
  have hV_eq_S : P_blk⁻¹ᵀ * S_blk * P_blk⁻¹ = P_blk * X_blk * P_blkᵀ := by
    rw [sdBlockMat_inv_of_isUnit hP_unit (fun i ↦ (hp_vec i).1.ne') hp_τ.1.ne' hp_θ.1.ne',
      sdBlockMat_transpose, sdBlockMat_transpose, sdBlockMat_mul, sdBlockMat_mul, sdBlockMat_mul,
      sdBlockMat_mul]
    congr 1
    · simpa only [P, hPinv_symm.eq] using sdpNtScalingG_inv_mul_z_mul_inv_eq hX_pd hS_pd
    · ext i; exact (hp_vec i).2
    · exact hp_τ.2
    · exact hp_θ.2
  obtain ⟨hrMat_symm, hΔX_symm, hΔS_symm, _, _, _, _, hzt, hyu, hτφ, hθρ⟩ :=
    isInexactSdOssStep_unpack hA hC hX_symm hS_symm hstep
  have hR_norm : matrixFrobNorm R_blk ≤ β * μ := by
    have hsq : matrixFrobNorm R_blk ^ 2 =
        rVec ⬝ᵥ rVec + matrixFrobNorm rMat ^ 2 + rτ ^ 2 + rθ ^ 2 := by
      dsimp [R_blk]; rw [matrixFrobNorm_sq_sdBlockMat]; ring
    rw [← Real.sqrt_sq (matrixFrobNorm_nonneg R_blk), hsq]
    exact (isInexactSdOssStep_iff.mp hstep).2.1
  have hzt_blk : zhangTransform P_blk (X_blk * ΔS_blk + ΔX_blk * S_blk) =
      ((1 - δ / Real.sqrt (Fintype.card (SdBlkIdx n m))) * μ) •
        (1 : Matrix (SdBlkIdx n m) (SdBlkIdx n m) ℝ) -
        zhangTransform P_blk (X_blk * S_blk) + R_blk := by
    have h1 : X_blk * ΔS_blk + ΔX_blk * S_blk =
        sdBlockMat (X * ΔS + ΔX * S) (fun i ↦ y i * Δu i + Δy i * u i)
          (τ * Δφ + Δτ * φ) (θ * Δρ + Δθ * ρ) := by
      dsimp [X_blk, ΔS_blk, ΔX_blk, S_blk]; rw [sdBlockMat_mul, sdBlockMat_mul, sdBlockMat_add]; rfl
    have h2 : X_blk * S_blk = sdBlockMat (X * S) (fun i ↦ y i * u i) (τ * φ) (θ * ρ) := by
      dsimp [X_blk, S_blk]; rw [sdBlockMat_mul]
    dsimp [R_blk]
    rw [h1, h2, zhangTransform_sdBlockMat hP_unit (fun i ↦ (hp_vec i).1.ne') hp_τ.1.ne' hp_θ.1.ne',
      zhangTransform_sdBlockMat hP_unit (fun i ↦ (hp_vec i).1.ne') hp_τ.1.ne' hp_θ.1.ne',
      hzt, ← sdBlockMat_one, sdBlockMat_smul, sdBlockMat_sub, sdBlockMat_add, card_sdBlkIdx]
    congr 1
    · ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      rw [mul_comm (Δy i) (u i), hyu i]
    · linarith [hτφ]
    · linarith [hθρ]
  obtain ⟨hX1_blk_pd, hS1_blk_pd, hμ₁_pos, hμ₁_tr, hcent1⟩ :=
    blkNtStep_converges hP_blk_unit (posDef_sdBlockMat_iff.mpr ⟨hX_pd, hy, hτ, hθ⟩)
      (posDef_sdBlockMat_iff.mpr ⟨hS_pd, hu, hφ, hρ⟩) hV_eq_S
      (isSymm_sdBlockMat_iff.mpr hΔX_symm) (isSymm_sdBlockMat_iff.mpr hΔS_symm)
      (isSymm_sdBlockMat_iff.mpr hrMat_symm) hR_norm
      (by rw [trace_sdBlockMat_mul]; exact isInexactSdOssStep_orthogonality hA hC hstep)
      hγ0 hγ1 hδ0 hδ1 hβ0 hμ_pos (by rw [card_sdBlkIdx, trace_sdBlockMat_mul, hμ_tr_sd])
      (hμ_eq_μ'.symm ▸ hcent') (by rwa [card_sdBlkIdx]) hzt_blk
  have hX1_sum : X_blk + ΔX_blk = sdBlockMat (X + ΔX) (y + Δy) (τ + Δτ) (θ + Δθ) :=
    sdBlockMat_add _ _ _ _ _ _ _ _
  have hS1_sum : S_blk + ΔS_blk = sdBlockMat (S + ΔS) (u + Δu) (φ + Δφ) (ρ + Δρ) :=
    sdBlockMat_add _ _ _ _ _ _ _ _
  rw [hX1_sum, posDef_sdBlockMat_iff] at hX1_blk_pd
  rw [hS1_sum, posDef_sdBlockMat_iff] at hS1_blk_pd
  have haff := isInexactSdOssStep_affine_preserve hA hC hInt.isSelfDualFeasible hstep 1
  simp only [one_smul, one_mul] at haff
  have hInt1 : IsSelfDualInterior A b C
      (y + Δy) (X + ΔX) (τ + Δτ) (θ + Δθ) (u + Δu) (S + ΔS) (φ + Δφ) (ρ + Δρ) :=
    isSelfDualInterior_iff.mpr ⟨hX1_blk_pd.2.1, hX1_blk_pd.1, hX1_blk_pd.2.2.1, hX1_blk_pd.2.2.2,
      hS1_blk_pd.2.1, hS1_blk_pd.1, hS1_blk_pd.2.2.1, hS1_blk_pd.2.2.2,
      haff.1, haff.2.1, haff.2.2.1, haff.2.2.2⟩
  refine ⟨isSelfDualFrobeniusNeighborhood_iff_sdBlockMat.mpr ⟨hInt1, _, hμ₁_pos, ?_, ?_⟩,
    sdTrace_update_bounds_of_isInexactSdOssStep hP_unit hA hC hX_symm hS_symm
      hμ_tr_sd hstep⟩ <;> rwa [← hX1_sum, ← hS1_sum]

/-- Repaired iteration complexity bound
$\lceil \frac{\sqrt{n + m + 2}}{\delta - \beta} \ln(\frac{(n + m + 2) \mu_0}{\epsilon}) \rceil$
for Self-Dual IF-QIPM (Algorithm 4). -/
noncomputable def selfDualIfQipmIterBound (n mCard : ℕ) (δ β μ₀ ε : ℝ) : ℕ :=
  Nat.ceil ((Real.sqrt (Nsd n mCard) / (δ - β)) * Real.log ((Nsd n mCard : ℝ) * μ₀ / ε))

lemma selfDualIfQipmIterBound_def (n mCard : ℕ) (δ β μ₀ ε : ℝ) :
    selfDualIfQipmIterBound n mCard δ β μ₀ ε =
      Nat.ceil ((Real.sqrt (Nsd n mCard) / (δ - β)) *
        Real.log ((Nsd n mCard : ℝ) * μ₀ / ε)) := by rfl

/-- **Repaired Theorem 6 (`theorem: convergence of IF-QIPM for self-dual`, lines 1107–1116)**:
every `IsSelfDualIfQipmRun` with `0 < ε` achieves complementarity trace `≤ ε` within
`selfDualIfQipmIterBound n (Fintype.card m) δ β (μ 0) ε` iterations. -/
theorem selfDualIfQipm_converges {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {γ δ β ε : ℝ} {y : ℕ → m → ℝ} {X : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ θ : ℕ → ℝ}
    {u : ℕ → m → ℝ} {S : ℕ → Matrix (Fin n) (Fin n) ℝ} {φ ρ μ : ℕ → ℝ}
    (hε : 0 < ε) (hrun : IsSelfDualIfQipmRun A b C γ δ β ε y X τ θ u S φ ρ μ)
    {K : ℕ} (hK : selfDualIfQipmIterBound n (Fintype.card m) δ β (μ 0) ε ≤ K) :
    (X K * S K).trace + y K ⬝ᵥ u K + τ K * φ K + θ K * ρ K ≤ ε := by
  rcases isSelfDualIfQipmRun_iff.mp hrun with
    ⟨_, _, _, hδ1, _, hβδ, hA, hC, hinit, hμ0, hstep⟩
  have hN_pos : (0 : ℝ) < Nsd n (Fintype.card m) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_Nsd n (Fintype.card m)))
  have hrt_one : 1 ≤ Real.sqrt (Nsd n (Fintype.card m)) :=
    Real.one_le_sqrt.mpr (le_trans (by norm_num) (Nat.cast_le.mpr (two_le_Nsd n (Fintype.card m))))
  have hrt_pos : 0 < Real.sqrt (Nsd n (Fintype.card m)) := lt_of_lt_of_le zero_lt_one hrt_one
  have hdiff_pos : 0 < δ - β := sub_pos.mpr hβδ
  have hratio_pos : 0 < (δ - β) / Real.sqrt (Nsd n (Fintype.card m)) := div_pos hdiff_pos hrt_pos
  have hratio_lt : (δ - β) / Real.sqrt (Nsd n (Fintype.card m)) < 1 :=
    (div_lt_one hrt_pos).mpr ((by linarith : δ - β < 1).trans_le hrt_one)
  have hNμ0_pos : 0 < (Nsd n (Fintype.card m) : ℝ) * μ 0 := by
    rcases isSelfDualFrobeniusNeighborhood_iff.mp hinit with ⟨_, μ', hμ', htr', -⟩
    rw [← hμ0, htr']; exact mul_pos hN_pos hμ'
  have hinv : ∀ j : ℕ, (X j * S j).trace + y j ⬝ᵥ u j + τ j * φ j + θ j * ρ j =
      (Nsd n (Fintype.card m) : ℝ) * μ j ∧ (X j).PosDef ∧ (S j).PosDef := by
    intro j; induction j with
    | zero =>
      rcases isSelfDualInterior_iff.mp (isSelfDualFrobeniusNeighborhood_iff.mp hinit).1 with
        ⟨_, hX0, _, _, _, hS0, -⟩
      exact ⟨hμ0, hX0, hS0⟩
    | succ j ih =>
      obtain ⟨hμj, hXj, hSj⟩ := ih
      by_cases hle : (Nsd n (Fintype.card m) : ℝ) * μ j ≤ ε
      · obtain ⟨hy, hX, hτ, hθ, hu, hS, hφ, hρ, hμ⟩ := (isSelfDualIfQipmStep_iff.mp (hstep j)).1 hle
        rw [hy, hX, hτ, hθ, hu, hS, hφ, hρ, hμ]; exact ⟨hμj, hXj, hSj⟩
      · push Not at hle
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hμeq, hNF⟩ :=
          (isSelfDualIfQipmStep_iff.mp (hstep j)).2 hle
        rcases isSelfDualInterior_iff.mp (isSelfDualFrobeniusNeighborhood_iff.mp hNF).1 with
          ⟨_, hX1, _, _, _, hS1, -⟩
        exact ⟨hμeq, hX1, hS1⟩
  have halt_mono : ∀ {j l : ℕ}, j ≤ l →
      (X j * S j).trace + y j ⬝ᵥ u j + τ j * φ j + θ j * ρ j ≤ ε →
      (X l * S l).trace + y l ⬝ᵥ u l + τ l * φ l + θ l * ρ l ≤ ε := by
    intro j l hjl hle; induction hjl with
    | refl => exact hle
    | @step m' _ ih =>
      obtain ⟨hy, hX, hτ, hθ, hu, hS, hφ, hρ, -⟩ :=
        (isSelfDualIfQipmStep_iff.mp (hstep m')).1 (by rw [← (hinv m').1]; exact ih)
      rwa [hy, hX, hτ, hθ, hu, hS, hφ, hρ]
  by_cases hearly : ∃ j < K, (X j * S j).trace + y j ⬝ᵥ u j + τ j * φ j + θ j * ρ j ≤ ε
  · obtain ⟨j, hjK, hle⟩ := hearly; exact halt_mono hjK.le hle
  · push Not at hearly
    have hact_inv : ∀ j ≤ K, (X j * S j).trace + y j ⬝ᵥ u j + τ j * φ j + θ j * ρ j ≤
        (1 - (δ - β) / Real.sqrt (Nsd n (Fintype.card m))) ^ j *
          ((Nsd n (Fintype.card m) : ℝ) * μ 0) := by
      intro j; induction j with
      | zero => intro _; simp [hμ0]
      | succ j ih =>
        intro hj1; have hj_lt : j < K := Nat.lt_of_succ_le hj1
        have hgt : (Nsd n (Fintype.card m) : ℝ) * μ j > ε := by
          rw [← (hinv j).1]; exact hearly j hj_lt
        obtain ⟨lam, Δy, ΔX, Δτ, Δθ, Δu, ΔS, Δφ, Δρ, rMat, rVec, rτ, rθ,
            hoss, hy1, hX1, hτ1, hθ1, hu1, hS1, hφ1, hρ1, -⟩ :=
          (isSelfDualIfQipmStep_iff.mp (hstep j)).2 hgt
        obtain ⟨hμ_eq, hXj, hSj⟩ := hinv j
        have hbd := (sdTrace_update_bounds_of_isInexactSdOssStep (isUnit_sdpNtScalingG hXj hSj)
          hA hC (isHermitian_iff_isSymm.mp hXj.isHermitian)
          (isHermitian_iff_isSymm.mp hSj.isHermitian) hμ_eq hoss).2
        rw [← hy1, ← hX1, ← hτ1, ← hθ1, ← hu1, ← hS1, ← hφ1, ← hρ1] at hbd
        calc _ ≤ (1 - (δ - β) / Real.sqrt (Nsd n (Fintype.card m))) *
                ((X j * S j).trace + y j ⬝ᵥ u j + τ j * φ j + θ j * ρ j) := hbd
          _ ≤ (1 - (δ - β) / Real.sqrt (Nsd n (Fintype.card m))) *
                ((1 - (δ - β) / Real.sqrt (Nsd n (Fintype.card m))) ^ j *
                  ((Nsd n (Fintype.card m) : ℝ) * μ 0)) :=
              mul_le_mul_of_nonneg_left (ih hj_lt.le) (by linarith)
          _ = (1 - (δ - β) / Real.sqrt (Nsd n (Fintype.card m))) ^ (j + 1) *
                ((Nsd n (Fintype.card m) : ℝ) * μ 0) := by rw [pow_succ']; ring
    have hpow_exp : (1 - (δ - β) / Real.sqrt (Nsd n (Fintype.card m))) ^ K ≤
        Real.exp (-(K : ℝ) * ((δ - β) / Real.sqrt (Nsd n (Fintype.card m)))) := by
      have hexp := Real.add_one_le_exp (-((δ - β) / Real.sqrt (Nsd n (Fintype.card m))))
      calc (1 - (δ - β) / Real.sqrt (Nsd n (Fintype.card m))) ^ K
        _ ≤ Real.exp (-((δ - β) / Real.sqrt (Nsd n (Fintype.card m)))) ^ K :=
            pow_le_pow_left₀ (by linarith) (by linarith) K
        _ = Real.exp (-(K : ℝ) * ((δ - β) / Real.sqrt (Nsd n (Fintype.card m)))) := by
            rw [← Real.exp_nat_mul]; ring_nf
    have hlog_le : Real.log ((Nsd n (Fintype.card m) : ℝ) * μ 0 / ε) ≤
        (K : ℝ) * ((δ - β) / Real.sqrt (Nsd n (Fintype.card m))) := by
      rw [selfDualIfQipmIterBound_def] at hK
      have hm := mul_le_mul_of_nonneg_left (Nat.ceil_le.mp hK) hratio_pos.le
      have hcancel : ((δ - β) / Real.sqrt (Nsd n (Fintype.card m))) *
          ((Real.sqrt (Nsd n (Fintype.card m)) / (δ - β)) *
            Real.log ((Nsd n (Fintype.card m) : ℝ) * μ 0 / ε)) =
          Real.log ((Nsd n (Fintype.card m) : ℝ) * μ 0 / ε) := by
        field_simp [hdiff_pos.ne', hrt_pos.ne']
      linarith
    have hneg_log : -(K : ℝ) * ((δ - β) / Real.sqrt (Nsd n (Fintype.card m))) ≤
        Real.log (ε / ((Nsd n (Fintype.card m) : ℝ) * μ 0)) := by
      rw [Real.log_div hε.ne' hNμ0_pos.ne']
      rw [Real.log_div hNμ0_pos.ne' hε.ne'] at hlog_le; linarith
    have hexp_le : Real.exp (-(K : ℝ) * ((δ - β) / Real.sqrt (Nsd n (Fintype.card m)))) ≤
        ε / ((Nsd n (Fintype.card m) : ℝ) * μ 0) := by
      have he := Real.exp_le_exp.mpr hneg_log; rwa [Real.exp_log (div_pos hε hNμ0_pos)] at he
    calc (X K * S K).trace + y K ⬝ᵥ u K + τ K * φ K + θ K * ρ K
      _ ≤ (1 - (δ - β) / Real.sqrt (Nsd n (Fintype.card m))) ^ K *
            ((Nsd n (Fintype.card m) : ℝ) * μ 0) := hact_inv K le_rfl
      _ ≤ (ε / ((Nsd n (Fintype.card m) : ℝ) * μ 0)) *
            ((Nsd n (Fintype.card m) : ℝ) * μ 0) :=
          mul_le_mul_of_nonneg_right (hpow_exp.trans hexp_le) hNμ0_pos.le
      _ = ε := div_mul_cancel₀ ε hNμ0_pos.ne'

/-- **Repaired Theorem 6 Parts 1–2 (`sn-article.tex`, lines 1112–1115)**: along every
`IsSelfDualIfQipmRun`, every iterate remains in the self-dual Frobenius neighborhood
`IsSelfDualFrobeniusNeighborhood A b C γ`, preserves `(X k * S k).trace + ... = Nsd * μ k`,
and on every active step `(Nsd * μ k > ε)` contracts linearly:
`μ (k + 1) ≤ (1 - (δ - β) / Real.sqrt (Nsd n |m|)) * μ k`. -/
theorem selfDualIfQipm_invariants {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {γ δ β ε : ℝ} {y : ℕ → m → ℝ} {X : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ θ : ℕ → ℝ}
    {u : ℕ → m → ℝ} {S : ℕ → Matrix (Fin n) (Fin n) ℝ} {φ ρ μ : ℕ → ℝ}
    (hrun : IsSelfDualIfQipmRun A b C γ δ β ε y X τ θ u S φ ρ μ) :
    (∀ k : ℕ, IsSelfDualFrobeniusNeighborhood A b C γ
        (y k) (X k) (τ k) (θ k) (u k) (S k) (φ k) (ρ k) ∧
      (X k * S k).trace + y k ⬝ᵥ u k + τ k * φ k + θ k * ρ k =
        (Nsd n (Fintype.card m) : ℝ) * μ k) ∧
    (∀ k : ℕ, (Nsd n (Fintype.card m) : ℝ) * μ k > ε →
      μ (k + 1) ≤ (1 - (δ - β) / Real.sqrt (Nsd n (Fintype.card m))) * μ k) := by
  rcases isSelfDualIfQipmRun_iff.mp hrun with ⟨_, _, _, _, _, _, hA, hC, hinit, hμ0, hstep⟩
  have hN_pos : (0 : ℝ) < Nsd n (Fintype.card m) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_Nsd n (Fintype.card m)))
  have hinv : ∀ k : ℕ, IsSelfDualFrobeniusNeighborhood A b C γ
      (y k) (X k) (τ k) (θ k) (u k) (S k) (φ k) (ρ k) ∧
      (X k * S k).trace + y k ⬝ᵥ u k + τ k * φ k + θ k * ρ k =
        (Nsd n (Fintype.card m) : ℝ) * μ k := by
    intro k; induction k with
    | zero => exact ⟨hinit, hμ0⟩
    | succ k ih =>
      by_cases hle : (Nsd n (Fintype.card m) : ℝ) * μ k ≤ ε
      · obtain ⟨hy, hX, hτ, hθ, hu, hS, hφ, hρ, hμ⟩ := (isSelfDualIfQipmStep_iff.mp (hstep k)).1 hle
        rw [hy, hX, hτ, hθ, hu, hS, hφ, hρ, hμ]; exact ih
      · push Not at hle
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hμeq, hNF⟩ :=
          (isSelfDualIfQipmStep_iff.mp (hstep k)).2 hle
        exact ⟨hNF, hμeq⟩
  refine ⟨hinv, fun k hgt ↦ ?_⟩
  obtain ⟨hNFk, hμk⟩ := hinv k
  rcases isSelfDualInterior_iff.mp (isSelfDualFrobeniusNeighborhood_iff.mp hNFk).1 with
    ⟨_, hXk, _, _, _, hSk, -⟩
  obtain ⟨lam, Δy, ΔX, Δτ, Δθ, Δu, ΔS, Δφ, Δρ, rMat, rVec, rτ, rθ,
      hoss, hy1, hX1, hτ1, hθ1, hu1, hS1, hφ1, hρ1, hμ1, -⟩ :=
    (isSelfDualIfQipmStep_iff.mp (hstep k)).2 hgt
  have hbd := (sdTrace_update_bounds_of_isInexactSdOssStep (isUnit_sdpNtScalingG hXk hSk)
    hA hC (isHermitian_iff_isSymm.mp hXk.isHermitian)
    (isHermitian_iff_isSymm.mp hSk.isHermitian) hμk hoss).2
  rw [← hy1, ← hX1, ← hτ1, ← hθ1, ← hu1, ← hS1, ← hφ1, ← hρ1, hμ1, hμk] at hbd
  have hmul : (Nsd n (Fintype.card m) : ℝ) * μ (k + 1) ≤
      (Nsd n (Fintype.card m) : ℝ) *
        ((1 - (δ - β) / Real.sqrt (Nsd n (Fintype.card m))) * μ k) := by
    linarith
  exact le_of_mul_le_mul_left hmul hN_pos

end RepairedTheorems6And7

end Papers.arxiv_2312_11253
