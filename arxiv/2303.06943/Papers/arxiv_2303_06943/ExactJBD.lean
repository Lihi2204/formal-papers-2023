module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "The Joint Bidiagonalization of a
   Matrix Pair with Inaccurate Inner Iterations", arXiv:2303.06943,
   https://arxiv.org/abs/2303.06943, DOI: https://doi.org/10.1137/22m1541083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06943.GSVDDecomp

/-!
# Exact Joint Bidiagonalization of a Regular Matrix Pair

Formalization of Zha's exact `k`-step joint bidiagonalization (JBD) process from Haibo Li,
*The Joint Bidiagonalization of a Matrix Pair with Inaccurate Inner Iterations*
(`arXiv:2303.06943`), Section 2:

* `ExactJBD`: exact `k`-step JBD factorization `\label{jbd1}`–`\label{jbd3}`.
* `ExactJBD.bidiag_gram_add_eq_one`: `B_kᵀ B_k + \bar{B}_kᵀ \bar{B}_k = I_k`.
* `ExactJBD.lanczos_QA` and `ExactJBD.lanczos_QL`: induced upper
  Lanczos bidiagonalizations of `Q_A` and `Q_L`.
* `ExactJBD.jbd4_eq`: Ritz–Galerkin relations `A Z_k = U_k B_k` and
  `L Z_k = \widehat{U}_k \bar{B}_k` for `Z_k = R⁻¹ V_k`.

## Main declarations

* `Papers.arxiv_2303_06943.ExactJBD`
* `Papers.arxiv_2303_06943.ExactJBD.bidiag_gram_add_eq_one`
* `Papers.arxiv_2303_06943.ExactJBD.lanczos_QA`, `ExactJBD.lanczos_QL`, `ExactJBD.jbd4_eq`,
  `ExactJBD.exists_fin_two_witness`

## Source correspondence

Corresponds to `manuscript.tex`, Section 2 (`\label{jbd1}`–
`\label{jbd4}`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_06943

/-! ### Exact Joint Bidiagonalization (`\label{jbd1}`–`\label{jbd4}`) -/

section ExactJBDSection

/-- Exact `k`-step joint bidiagonalization of a matrix pair `(A, L)`
(`\label{jbd1}`–`\label{jbd3}`). -/
@[ext]
structure ExactJBD {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (qr : CompactQR A L) (k : ℕ) where
  /-- Left Lanczos vectors `u_1, ..., u_k` (`U_k`). -/
  u : Fin k → (Fin m → ℝ)
  /-- Left Lanczos vectors `\hat{u}_1, ..., \hat{u}_k` (`\widehat{U}_k`). -/
  uhat : Fin k → (Fin p → ℝ)
  /-- Shared stacked Lanczos vectors `\tilde{v}_1, ..., \tilde{v}_{k+1}` (`\widetilde{V}_{k+1}`). -/
  vtilde : Fin (k + 1) → (Fin (m + p) → ℝ)
  /-- Diagonal entries `α_i` of `B_k`. -/
  α : Fin k → ℝ
  /-- Superdiagonal entries `β_i` of `B_k`. -/
  β : Fin k → ℝ
  /-- Diagonal entries `\hat{α}_i` of `\widehat{B}_k`. -/
  αhat : Fin k → ℝ
  /-- Superdiagonal entries `\hat{β}_i` of `\widehat{B}_k`. -/
  βhat : Fin k → ℝ
  /-- Orthonormality of `U_k`. -/
  u_ortho : (colsMatrix u).IsOrthonormalCols
  /-- Orthonormality of `\widehat{U}_k`. -/
  uhat_ortho : (colsMatrix uhat).IsOrthonormalCols
  /-- Orthonormality of the first `k` columns `\widetilde{V}_k`. -/
  vtilde_prefix_ortho : (colsMatrix fun j : Fin k ↦ vtilde j.castSucc).IsOrthonormalCols
  /-- Orthogonality of `\tilde{v}_{k+1}` to `\widetilde{V}_k`. -/
  vtilde_last_orth : ∀ j : Fin k, dotProduct (vtilde j.castSucc) (vtilde (Fin.last k)) = 0
  /-- Unit norm (or zero termination) of `\tilde{v}_{k+1}`. -/
  vtilde_last_norm :
    (∀ hk : 0 < k, β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ = 0 ∧ vtilde (Fin.last k) = 0) ∨
      ‖WithLp.toLp 2 (vtilde (Fin.last k))‖ = 1
  /-- Coupling relation `\hat{\alpha}_i \hat{\beta}_i = \alpha_i \beta_i`. -/
  couple_ab : ∀ i : Fin k, αhat i * βhat i = α i * β i
  /-- Nonvanishing of `\hat{\alpha}_i`. -/
  αhat_ne_zero : ∀ i : Fin k, αhat i ≠ 0
  /-- Subspace containment `\tilde{v}_i ∈ R(Q)`. -/
  vtilde_in_range : ∀ i : Fin (k + 1), ∃ v : Fin n → ℝ, vtilde i = qr.Q *ᵥ v
  /-- Matrix relation `\label{jbd1}`: `(I_m, 0) \widetilde{V}_k = U_k B_k`. -/
  jbd1 : projTopMatrix m p * colsMatrix (fun j : Fin k ↦ vtilde j.castSucc) =
    colsMatrix u * upperBidiagOf α β
  /-- Matrix relation `\label{jbd2}`:
  `Q Qᵀ [U_k; 0] = \widetilde{V}_k B_kᵀ + β_k \tilde{v}_{k+1} e_kᵀ`. -/
  jbd2 : qr.Q * qr.Qᵀ * colsMatrix (fun j : Fin k ↦ Fin.append (u j) (0 : Fin p → ℝ)) =
    colsMatrix (fun j : Fin k ↦ vtilde j.castSucc) * (upperBidiagOf α β)ᵀ +
      if hk : 0 < k then
        β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ •
          Matrix.vecMulVec (vtilde (Fin.last k)) (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)
      else 0
  /-- Matrix relation `\label{jbd3}`: `(0, I_p) \widetilde{V}_k P = \widehat{U}_k \widehat{B}_k`. -/
  jbd3 : projBotMatrix m p * colsMatrix (fun j : Fin k ↦ vtilde j.castSucc) *
      Matrix.gkSignMatrix k ℝ =
    colsMatrix uhat * upperBidiagOf αhat βhat

namespace ExactJBD

variable {m p n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
  {qr : CompactQR A L}

/-- Reduced vectors `v_i = Qᵀ \tilde{v}_i`. -/
def v (e : ExactJBD A L qr k) (i : Fin (k + 1)) : Fin n → ℝ :=
  qr.Qᵀ *ᵥ e.vtilde i

/-- Alternating-sign vectors `\hat{v}_i = (-1)^{i-1} v_i`. -/
def vhat (e : ExactJBD A L qr k) (i : Fin (k + 1)) : Fin n → ℝ :=
  ((-1 : ℝ) ^ (i : ℕ)) • e.v i

/-- Upper bidiagonal matrix `B_k`. -/
def B (e : ExactJBD A L qr k) : Matrix (Fin k) (Fin k) ℝ := upperBidiagOf e.α e.β

/-- Upper bidiagonal matrix `\widehat{B}_k`. -/
def Bhat (e : ExactJBD A L qr k) : Matrix (Fin k) (Fin k) ℝ := upperBidiagOf e.αhat e.βhat

/-- Alternating-sign bidiagonal matrix `\bar{B}_k = \widehat{B}_k P`. -/
def Bbar (e : ExactJBD A L qr k) : Matrix (Fin k) (Fin k) ℝ :=
  e.Bhat * Matrix.gkSignMatrix k ℝ

theorem v_def (e : ExactJBD A L qr k) (i : Fin (k + 1)) : e.v i = qr.Qᵀ *ᵥ e.vtilde i := rfl

theorem vhat_def (e : ExactJBD A L qr k) (i : Fin (k + 1)) :
    e.vhat i = ((-1 : ℝ) ^ (i : ℕ)) • e.v i := rfl

theorem B_def (e : ExactJBD A L qr k) : e.B = upperBidiagOf e.α e.β := rfl

theorem Bhat_def (e : ExactJBD A L qr k) : e.Bhat = upperBidiagOf e.αhat e.βhat := rfl

theorem Bbar_def (e : ExactJBD A L qr k) : e.Bbar = e.Bhat * Matrix.gkSignMatrix k ℝ := rfl

theorem vtilde_eq_Q_mulVec (e : ExactJBD A L qr k) (i : Fin (k + 1)) :
    e.vtilde i = qr.Q *ᵥ e.v i := by
  obtain ⟨w, hw⟩ := e.vtilde_in_range i
  have hvw : e.v i = w := by
    rw [v, hw, Matrix.mulVec_mulVec,
      Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols, Matrix.one_mulVec]
  rw [hw, hvw]

/-- Fundamental identity `\label{B_Bh}`: `B_kᵀ B_k + \bar{B}_kᵀ \bar{B}_k = I_k`. -/
theorem bidiag_gram_add_eq_one (e : ExactJBD A L qr k) :
    e.Bᵀ * e.B + e.Bbarᵀ * e.Bbar = 1 := by
  let Vtilde_k := colsMatrix fun j : Fin k ↦ e.vtilde j.castSucc
  have htop : projTopMatrix m p * Vtilde_k = colsMatrix e.u * e.B := e.jbd1
  have hbot : projBotMatrix m p * Vtilde_k = colsMatrix e.uhat * e.Bbar := by
    have h := congrArg (· * Matrix.gkSignMatrix k ℝ) e.jbd3
    rw [Matrix.mul_assoc, Matrix.gkSignMatrix_mul_self, Matrix.mul_one] at h
    simpa only [Bbar, Bhat, Matrix.mul_assoc] using h
  have hVt : Vtilde_k = Matrix.stackRows (projTopMatrix m p * Vtilde_k)
      (projBotMatrix m p * Vtilde_k) := by
    rw [projTopMatrix_mul_colsMatrix, projBotMatrix_mul_colsMatrix,
      stackRows_colsMatrix_topBlock_botBlock]
  have hgram : Vtilde_kᵀ * Vtilde_k = 1 :=
    Matrix.isOrthonormalCols_iff.mp e.vtilde_prefix_ortho
  have hU : (colsMatrix e.u)ᵀ * colsMatrix e.u = 1 :=
    Matrix.isOrthonormalCols_iff.mp e.u_ortho
  have hUhat : (colsMatrix e.uhat)ᵀ * colsMatrix e.uhat = 1 :=
    Matrix.isOrthonormalCols_iff.mp e.uhat_ortho
  calc e.Bᵀ * e.B + e.Bbarᵀ * e.Bbar
      = e.Bᵀ * ((colsMatrix e.u)ᵀ * colsMatrix e.u) * e.B +
          e.Bbarᵀ * ((colsMatrix e.uhat)ᵀ * colsMatrix e.uhat) * e.Bbar := by
        rw [hU, hUhat, Matrix.mul_one, Matrix.mul_one]
    _ = (colsMatrix e.u * e.B)ᵀ * (colsMatrix e.u * e.B) +
          (colsMatrix e.uhat * e.Bbar)ᵀ * (colsMatrix e.uhat * e.Bbar) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (projTopMatrix m p * Vtilde_k)ᵀ * (projTopMatrix m p * Vtilde_k) +
          (projBotMatrix m p * Vtilde_k)ᵀ * (projBotMatrix m p * Vtilde_k) := by
        rw [htop, hbot]
    _ = (Matrix.stackRows (projTopMatrix m p * Vtilde_k)
          (projBotMatrix m p * Vtilde_k))ᵀ *
          Matrix.stackRows (projTopMatrix m p * Vtilde_k)
            (projBotMatrix m p * Vtilde_k) :=
        (Matrix.transpose_stackRows_mul_stackRows _ _).symm
    _ = Vtilde_kᵀ * Vtilde_k := by rw [← hVt]
    _ = 1 := hgram

/-- Matrix relation `\label{2.3}`: Lanczos bidiagonalization of `Q_A`. -/
theorem lanczos_QA (e : ExactJBD A L qr k) :
    let V_k := colsMatrix fun j : Fin k ↦ e.v j.castSucc
    qr.Q_A * V_k = colsMatrix e.u * e.B ∧
      qr.Q_Aᵀ * colsMatrix e.u = V_k * e.Bᵀ +
        if hk : 0 < k then
          e.β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ •
            Matrix.vecMulVec (e.v (Fin.last k)) (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)
        else 0 := by
  intro V_k
  have hVt_eq : colsMatrix (fun j : Fin k ↦ e.vtilde j.castSucc) = qr.Q * V_k := by
    rw [mul_colsMatrix]
    congr 1; funext j; exact e.vtilde_eq_Q_mulVec j.castSucc
  have hV_eq : V_k = qr.Qᵀ * colsMatrix (fun j : Fin k ↦ e.vtilde j.castSucc) := by
    rw [hVt_eq, ← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols,
      Matrix.one_mul]
  constructor
  · have h1 := e.jbd1
    rw [hVt_eq, mul_colsMatrix, projTopMatrix_mul_colsMatrix] at h1
    have hQA_V : qr.Q_A * V_k = colsMatrix fun j : Fin k ↦ topBlock (qr.Q *ᵥ e.v j.castSucc) := by
      rw [mul_colsMatrix]
      congr 1; funext j
      rw [qr.Q_def, topBlock_stackRows_mulVec]
    rw [hQA_V, B_def]
    exact h1
  · have h2 := congrArg (qr.Qᵀ * ·) e.jbd2
    have hproj : qr.Qᵀ * colsMatrix (fun j : Fin k ↦ Fin.append (e.u j) (0 : Fin p → ℝ)) =
        qr.Q_Aᵀ * colsMatrix e.u := by
      rw [qr.Q_def, transpose_stackRows_mul_colsMatrix_zero_bot]
    rw [← Matrix.mul_assoc qr.Qᵀ, ← Matrix.mul_assoc qr.Qᵀ,
      Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols, Matrix.one_mul, hproj] at h2
    rw [h2, Matrix.mul_add, ← Matrix.mul_assoc, ← hV_eq, B_def]
    congr 1
    split_ifs with hk
    · rw [Matrix.mul_smul, e.vtilde_eq_Q_mulVec (Fin.last k)]
      congr 1
      have hQv : qr.Qᵀ *ᵥ (qr.Q *ᵥ e.v (Fin.last k)) = e.v (Fin.last k) := by
        rw [Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols,
          Matrix.one_mulVec]
      ext i j
      have hi := congrFun hQv i
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct] at hi ⊢
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hi]
    · rw [Matrix.mul_zero]

/-- Matrix relation `\label{2.4}`: Lanczos bidiagonalization of `Q_L`. -/
theorem lanczos_QL (e : ExactJBD A L qr k) :
    let Vhat_k := colsMatrix fun j : Fin k ↦ e.vhat j.castSucc
    qr.Q_L * Vhat_k = colsMatrix e.uhat * e.Bhat ∧
      qr.Q_Lᵀ * colsMatrix e.uhat = Vhat_k * e.Bhatᵀ +
        if hk : 0 < k then
          e.βhat ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ •
            Matrix.vecMulVec (e.vhat (Fin.last k))
              (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)
        else 0 := by
  intro Vhat_k
  let V_k := colsMatrix fun j : Fin k ↦ e.v j.castSucc
  let P := Matrix.gkSignMatrix k ℝ
  have hVhat_eq : Vhat_k = V_k * P := by
    ext i j
    simp only [Vhat_k, V_k, P, Matrix.mul_apply, Matrix.gkSignMatrix_def, Matrix.diagonal_apply,
      colsMatrix_apply, vhat, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h1 : qr.Q_L * Vhat_k = colsMatrix e.uhat * e.Bhat := by
    have hVt_eq : colsMatrix (fun j : Fin k ↦ e.vtilde j.castSucc) = qr.Q * V_k := by
      rw [mul_colsMatrix]; congr 1; funext j; exact e.vtilde_eq_Q_mulVec j.castSucc
    have h3 := e.jbd3
    rw [hVt_eq, mul_colsMatrix, projBotMatrix_mul_colsMatrix] at h3
    have hQL_V : qr.Q_L * V_k = colsMatrix fun j : Fin k ↦ botBlock (qr.Q *ᵥ e.v j.castSucc) := by
      rw [mul_colsMatrix]; congr 1; funext j; rw [qr.Q_def, botBlock_stackRows_mulVec]
    rw [hVhat_eq, ← Matrix.mul_assoc, hQL_V, Bhat_def]
    exact h3
  refine ⟨h1, ?_⟩
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceDIte]
    have hdet : IsUnit e.Bhat.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_upperBidiagOf_iff.mpr e.αhat_ne_zero)
    let last : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
    have hQA := e.lanczos_QA
    have hQA1 : qr.Q_A * V_k = colsMatrix e.u * e.B := hQA.1
    have hQA2 : qr.Q_Aᵀ * colsMatrix e.u = V_k * e.Bᵀ +
        e.β last • Matrix.vecMulVec (e.v (Fin.last k)) (Pi.single last 1) := by
      simpa [hk] using hQA.2
    have hQAtQA_V : qr.Q_Aᵀ * (qr.Q_A * V_k) =
        V_k * (e.Bᵀ * e.B) + (e.α last * e.β last) •
          Matrix.vecMulVec (e.v (Fin.last k)) (Pi.single last 1) := by
      rw [hQA1, ← Matrix.mul_assoc, hQA2, Matrix.add_mul, Matrix.mul_assoc V_k,
        Matrix.smul_mul, B, vecMulVec_single_last_mul_upperBidiagOf hk, smul_smul,
        mul_comm (e.β last)]
    have hQLtQL_V : qr.Q_Lᵀ * (qr.Q_L * V_k) = qr.Q_Lᵀ * colsMatrix e.uhat * e.Bbar := by
      have hV_eq : V_k = Vhat_k * P := by
        rw [hVhat_eq, Matrix.mul_assoc, Matrix.gkSignMatrix_mul_self, Matrix.mul_one]
      rw [hV_eq, ← Matrix.mul_assoc qr.Q_L, h1, Matrix.mul_assoc (colsMatrix e.uhat),
        ← Matrix.mul_assoc qr.Q_Lᵀ]
      rfl
    have hsum : V_k = qr.Q_Aᵀ * (qr.Q_A * V_k) + qr.Q_Lᵀ * (qr.Q_L * V_k) := by
      calc V_k = 1 * V_k := (Matrix.one_mul V_k).symm
        _ = (qr.Q_Aᵀ * qr.Q_A + qr.Q_Lᵀ * qr.Q_L) * V_k := by rw [qr.gram_Q]
        _ = qr.Q_Aᵀ * (qr.Q_A * V_k) + qr.Q_Lᵀ * (qr.Q_L * V_k) := by
          rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    have hB_gram := e.bidiag_gram_add_eq_one
    have hBB : e.Bᵀ * e.B = 1 - P * (e.Bhatᵀ * e.Bhat) * P := by
      have hsub := eq_sub_of_add_eq hB_gram
      rw [hsub]
      simp only [Bbar, P, Matrix.transpose_mul, Matrix.gkSignMatrix_transpose, Matrix.mul_assoc]
    rw [hQAtQA_V, hQLtQL_V, hBB, Matrix.mul_sub, Matrix.mul_one] at hsum
    have hVhat_B : Vhat_k * (e.Bhatᵀ * e.Bhat) =
        qr.Q_Lᵀ * colsMatrix e.uhat * e.Bhat -
          (e.αhat last * e.βhat last) •
            Matrix.vecMulVec (e.vhat (Fin.last k)) (Pi.single last 1) := by
      have hmulP := congrArg (· * P) hsum
      have houterP : ((e.α last * e.β last) •
          Matrix.vecMulVec (e.v (Fin.last k)) (Pi.single last 1)) * P =
          -((e.αhat last * e.βhat last) •
            Matrix.vecMulVec (e.vhat (Fin.last k)) (Pi.single last 1)) := by
        rw [Matrix.smul_mul, e.couple_ab last]
        ext r c
        simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Matrix.vecMulVec_apply, vhat, Fin.val_last, Pi.smul_apply]
        rw [Finset.sum_eq_single last]
        · simp only [Pi.single_eq_same, mul_one, P, Matrix.gkSignMatrix_def,
            Matrix.diagonal_apply]
          by_cases hc : c = last
          · subst hc
            have hpowk : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
              conv_lhs => rw [show k = (k - 1) + 1 from (Nat.sub_add_cancel hk).symm, pow_succ]
              ring
            dsimp [last]
            rw [hpowk]
            simp only [↓reduceIte, Pi.single_eq_same, mul_one]
            ring
          · simp [Ne.symm hc]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ last) h
      have hterm1 : V_k * (P * (e.Bhatᵀ * e.Bhat) * P) * P = Vhat_k * (e.Bhatᵀ * e.Bhat) := by
        calc V_k * (P * (e.Bhatᵀ * e.Bhat) * P) * P
            = (V_k * P) * (e.Bhatᵀ * e.Bhat) * (P * P) := by simp only [Matrix.mul_assoc]
          _ = Vhat_k * (e.Bhatᵀ * e.Bhat) := by
              rw [← hVhat_eq, Matrix.gkSignMatrix_mul_self, Matrix.mul_one]
      have hterm2 : qr.Q_Lᵀ * colsMatrix e.uhat * e.Bbar * P =
          qr.Q_Lᵀ * colsMatrix e.uhat * e.Bhat := by
        rw [Bbar_def, Matrix.mul_assoc (qr.Q_Lᵀ * colsMatrix e.uhat), Matrix.mul_assoc e.Bhat,
          Matrix.gkSignMatrix_mul_self, Matrix.mul_one]
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.sub_mul, ← hVhat_eq, hterm1, houterP,
        hterm2] at hmulP
      ext i j
      have hij := congrFun (congrFun hmulP i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at hij ⊢
      linarith
    have hmul_inv := congrArg (· * e.Bhat⁻¹) hVhat_B
    have houter_inv :
        ((e.αhat last * e.βhat last) •
          Matrix.vecMulVec (e.vhat (Fin.last k)) (Pi.single last 1)) * e.Bhat⁻¹ =
          e.βhat last • Matrix.vecMulVec (e.vhat (Fin.last k)) (Pi.single last 1) := by
      have hlast_inv : e.αhat last • (Matrix.vecMulVec (e.vhat (Fin.last k)) (Pi.single last 1) *
          e.Bhat⁻¹) = Matrix.vecMulVec (e.vhat (Fin.last k)) (Pi.single last 1) := by
        calc e.αhat last • (Matrix.vecMulVec (e.vhat (Fin.last k)) (Pi.single last 1) *
                e.Bhat⁻¹)
            = (e.αhat last • Matrix.vecMulVec (e.vhat (Fin.last k)) (Pi.single last 1)) *
                e.Bhat⁻¹ := by rw [Matrix.smul_mul]
          _ = (Matrix.vecMulVec (e.vhat (Fin.last k)) (Pi.single last 1) * e.Bhat) * e.Bhat⁻¹ := by
              rw [Bhat, vecMulVec_single_last_mul_upperBidiagOf hk]
          _ = Matrix.vecMulVec (e.vhat (Fin.last k)) (Pi.single last 1) * (e.Bhat * e.Bhat⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.vecMulVec (e.vhat (Fin.last k)) (Pi.single last 1) := by
              rw [Matrix.mul_nonsing_inv e.Bhat hdet, Matrix.mul_one]
      rw [Matrix.smul_mul, mul_comm (e.αhat last), ← smul_smul, hlast_inv]
    rw [Matrix.mul_assoc Vhat_k, Matrix.mul_assoc e.Bhatᵀ e.Bhat e.Bhat⁻¹,
      Matrix.mul_nonsing_inv e.Bhat hdet, Matrix.mul_one, Matrix.sub_mul,
      Matrix.mul_assoc (qr.Q_Lᵀ * colsMatrix e.uhat),
      Matrix.mul_nonsing_inv e.Bhat hdet, Matrix.mul_one, houter_inv] at hmul_inv
    rw [hmul_inv]
    abel
  · simp only [hk, ↓reduceDIte, add_zero]
    ext i j
    exact absurd j.2 (by omega)

/-- Projected pair relations `\label{jbd4}`: `A Z_k = U_k B_k` and `L Z_k = \widehat{U}_k \bar{B}_k`
with `Z_k = R⁻¹ V_k`. -/
theorem jbd4_eq (e : ExactJBD A L qr k) :
    let V_k := colsMatrix fun j : Fin k ↦ e.v j.castSucc
    let Z_k := qr.R⁻¹ * V_k
    A * Z_k = colsMatrix e.u * e.B ∧ L * Z_k = colsMatrix e.uhat * e.Bbar := by
  intro V_k Z_k
  have hdet : IsUnit qr.R.det := (Matrix.isUnit_iff_isUnit_det qr.R).mp qr.isUnit_R
  have hRR : qr.R * qr.R⁻¹ = 1 := Matrix.mul_nonsing_inv qr.R hdet
  constructor
  · calc A * (qr.R⁻¹ * V_k)
        = (qr.Q_A * qr.R) * (qr.R⁻¹ * V_k) := congrArg (· * (qr.R⁻¹ * V_k)) qr.eq_A
      _ = qr.Q_A * (qr.R * qr.R⁻¹) * V_k := by simp only [Matrix.mul_assoc]
      _ = qr.Q_A * V_k := by rw [hRR, Matrix.mul_one]
      _ = colsMatrix e.u * e.B := e.lanczos_QA.1
  · have hV : V_k = colsMatrix (fun j : Fin k ↦ e.vhat j.castSucc) * Matrix.gkSignMatrix k ℝ := by
      ext i j
      simp only [V_k, Matrix.mul_apply, Matrix.gkSignMatrix_def, Matrix.diagonal_apply,
        colsMatrix_apply, vhat, Pi.smul_apply, smul_eq_mul, Fin.val_castSucc]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        have hsq : (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ) = 1 := by
          rw [← pow_add, Even.neg_one_pow ⟨(j : ℕ), rfl⟩]
        calc e.v j.castSucc i = 1 * e.v j.castSucc i := (one_mul _).symm
          _ = ((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ)) * e.v j.castSucc i := by rw [hsq]
          _ = (-1 : ℝ) ^ (j : ℕ) * e.v j.castSucc i * (-1 : ℝ) ^ (j : ℕ) := by ring
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ j) h
    calc L * (qr.R⁻¹ * V_k)
        = (qr.Q_L * qr.R) * (qr.R⁻¹ * V_k) := congrArg (· * (qr.R⁻¹ * V_k)) qr.eq_L
      _ = qr.Q_L * (qr.R * qr.R⁻¹) * V_k := by simp only [Matrix.mul_assoc]
      _ = qr.Q_L * V_k := by rw [hRR, Matrix.mul_one]
      _ = (qr.Q_L * colsMatrix fun j : Fin k ↦ e.vhat j.castSucc) *
            Matrix.gkSignMatrix k ℝ := by rw [hV, Matrix.mul_assoc]
      _ = (colsMatrix e.uhat * e.Bhat) * Matrix.gkSignMatrix k ℝ := by
          rw [e.lanczos_QL.1]
      _ = colsMatrix e.uhat * e.Bbar := by rw [Bbar_def, Matrix.mul_assoc]

/-- Non-degenerate `k = 2` witness on `m = p = n = 3` (`κ_2^+(C) = 3 > 1`, strictly positive
`α, β, \hat{\alpha}, \hat{\beta}`, unit `\tilde{v}_3`, and exact `\label{B_Bh}`), verifying that
`ExactJBD` is jointly inhabited beyond diagonal or single-step cases. -/
theorem exists_fin_two_witness :
    ∃ (A L : Matrix (Fin 3) (Fin 3) ℝ) (qr : CompactQR A L) (e : ExactJBD A L qr 2),
      1 < (Matrix.stackRows A L).pinvL2CondNumber ∧
      (∀ i : Fin 2, 0 < e.α i ∧ 0 < e.β i ∧ 0 < e.αhat i ∧ 0 < e.βhat i) ∧
      ‖WithLp.toLp 2 (e.vtilde (Fin.last 2))‖ = 1 := by
  let Q_A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![3 / 5, 12 / 25, 0], ![0, 12 / 25, 12 / 25], ![0, 0, 12 / 25]]
  let Q_L : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![4 / 5, -9 / 25, 0], ![0, -16 / 25, 9 / 25], ![0, 0, 16 / 25]]
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 2, 1]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Q_A * R
  let L : Matrix (Fin 3) (Fin 3) ℝ := Q_L * R
  let Q : Matrix (Fin 6) (Fin 3) ℝ := Matrix.stackRows Q_A Q_L
  have hQ_gram : Qᵀ * Q = 1 := by
    rw [Matrix.transpose_stackRows_mul_stackRows]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Q_A, Q_L, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hQ_orth : Q.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hQ_gram
  let qr : CompactQR A L :=
    { Q_A := Q_A
      Q_L := Q_L
      R := R
      orthonormalCols := hQ_orth
      upperTriangular := Matrix.blockTriangular_diagonal _
      diag_pos := fun j ↦ by fin_cases j <;> norm_num [R]
      eq_mul := by rw [Matrix.stackRows_mul] }
  let u : Fin 2 → (Fin 3 → ℝ) := ![Pi.single 0 1, Pi.single 1 1]
  let uhat : Fin 2 → (Fin 3 → ℝ) := ![Pi.single 0 1, Pi.single 1 1]
  let vtilde : Fin 3 → (Fin 6 → ℝ) := ![Q.col 0, Q.col 1, Q.col 2]
  let α : Fin 2 → ℝ := ![3 / 5, 12 / 25]
  let β : Fin 2 → ℝ := ![12 / 25, 12 / 25]
  let αhat : Fin 2 → ℝ := ![4 / 5, 16 / 25]
  let βhat : Fin 2 → ℝ := ![9 / 25, 9 / 25]
  have hQcol_dot : ∀ a b : Fin 3, dotProduct (Q.col a) (Q.col b) = if a = b then 1 else 0 := by
    intro a b
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, Matrix.one_apply,
      dotProduct] using congrFun (congrFun hQ_gram a) b
  have hlast_norm : ‖WithLp.toLp 2 (vtilde (Fin.last 2))‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [norm_toLp_sq_eq_dotProduct, one_pow]
      simpa [vtilde, Fin.last] using hQcol_dot 2 2
  have hvtilde_col : ∀ i : Fin 3, vtilde i = Q *ᵥ Pi.single i 1 := fun i ↦ by
    fin_cases i <;> simp [vtilde]
  have hjbd2 :
      qr.Q * qr.Qᵀ * colsMatrix (fun j : Fin 2 ↦ Fin.append (u j) (0 : Fin 3 → ℝ)) =
        colsMatrix (fun j : Fin 2 ↦ vtilde j.castSucc) * (upperBidiagOf α β)ᵀ +
          if hk : 0 < (2 : ℕ) then
            β ⟨2 - 1, Nat.sub_one_lt_of_lt hk⟩ •
              Matrix.vecMulVec (vtilde (Fin.last 2))
                (Pi.single ⟨2 - 1, Nat.sub_one_lt_of_lt hk⟩ 1)
          else 0 := by
    have hV_k : colsMatrix (fun j : Fin 2 ↦ vtilde j.castSucc) =
        Q * colsMatrix (fun j : Fin 2 ↦ Pi.single j.castSucc (1 : ℝ)) := by
      rw [mul_colsMatrix]
      congr 1; funext j; exact hvtilde_col j.castSucc
    have hlast_vec :
        Matrix.vecMulVec (vtilde (Fin.last 2)) (Pi.single (1 : Fin 2) (1 : ℝ)) =
          Q * Matrix.vecMulVec (Pi.single (2 : Fin 3) (1 : ℝ)) (Pi.single (1 : Fin 2) (1 : ℝ)) := by
      rw [show Fin.last 2 = (2 : Fin 3) from rfl, hvtilde_col 2]
      ext r c
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
    have hinner : Q_Aᵀ * colsMatrix u =
        colsMatrix (fun j : Fin 2 ↦ Pi.single j.castSucc (1 : ℝ)) * (upperBidiagOf α β)ᵀ +
          β 1 • Matrix.vecMulVec (Pi.single (2 : Fin 3) (1 : ℝ))
            (Pi.single (1 : Fin 2) (1 : ℝ)) := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Q_A, u, upperBidiagOf_def, Matrix.upperBidiag_def, Matrix.vecMulVec_apply, α, β,
          Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    have hLHS : qr.Q * qr.Qᵀ * colsMatrix (fun j : Fin 2 ↦ Fin.append (u j) (0 : Fin 3 → ℝ)) =
        Q * (Q_Aᵀ * colsMatrix u) := by
      rw [Matrix.mul_assoc, qr.Q_def, transpose_stackRows_mul_colsMatrix_zero_bot]
    have hRHS :
        (colsMatrix (fun j : Fin 2 ↦ vtilde j.castSucc) * (upperBidiagOf α β)ᵀ +
          if hk : 0 < (2 : ℕ) then
            β ⟨2 - 1, Nat.sub_one_lt_of_lt hk⟩ •
              Matrix.vecMulVec (vtilde (Fin.last 2))
                (Pi.single ⟨2 - 1, Nat.sub_one_lt_of_lt hk⟩ 1)
          else 0) =
          Q * (colsMatrix (fun j : Fin 2 ↦ Pi.single j.castSucc (1 : ℝ)) * (upperBidiagOf α β)ᵀ +
            β 1 • Matrix.vecMulVec (Pi.single (2 : Fin 3) (1 : ℝ))
              (Pi.single (1 : Fin 2) (1 : ℝ))) := by
      calc (colsMatrix (fun j : Fin 2 ↦ vtilde j.castSucc) * (upperBidiagOf α β)ᵀ +
              if hk : 0 < (2 : ℕ) then
                β ⟨2 - 1, Nat.sub_one_lt_of_lt hk⟩ •
                  Matrix.vecMulVec (vtilde (Fin.last 2))
                    (Pi.single ⟨2 - 1, Nat.sub_one_lt_of_lt hk⟩ 1)
              else 0)
          = (Q * colsMatrix (fun j : Fin 2 ↦ Pi.single j.castSucc (1 : ℝ))) *
                (upperBidiagOf α β)ᵀ +
              β 1 • (Q * Matrix.vecMulVec (Pi.single (2 : Fin 3) (1 : ℝ))
                (Pi.single (1 : Fin 2) (1 : ℝ))) := by
            simp only [Nat.succ_pos 1, ↓reduceDIte]
            rw [show (⟨2 - 1, Nat.sub_one_lt_of_lt (Nat.succ_pos 1)⟩ : Fin 2) = 1 from rfl,
              hV_k, hlast_vec]
        _ = Q * (colsMatrix (fun j : Fin 2 ↦ Pi.single j.castSucc (1 : ℝ)) *
                (upperBidiagOf α β)ᵀ +
              β 1 • Matrix.vecMulVec (Pi.single (2 : Fin 3) (1 : ℝ))
                (Pi.single (1 : Fin 2) (1 : ℝ))) := by
            rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul]
    rw [hLHS, hRHS]
    exact congrArg (Q * ·) hinner
  let e : ExactJBD A L qr 2 :=
    { u := u
      uhat := uhat
      vtilde := vtilde
      α := α
      β := β
      αhat := αhat
      βhat := βhat
      u_ortho := (colsMatrix_isOrthonormalCols_iff _).mpr fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [u, dotProduct, Fin.sum_univ_three]
      uhat_ortho := (colsMatrix_isOrthonormalCols_iff _).mpr fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [uhat, dotProduct, Fin.sum_univ_three]
      vtilde_prefix_ortho := (colsMatrix_isOrthonormalCols_iff _).mpr fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [vtilde, hQcol_dot]
      vtilde_last_orth := fun j ↦ by
        fin_cases j <;> simp [vtilde, Fin.last, hQcol_dot]
      vtilde_last_norm := Or.inr hlast_norm
      couple_ab := fun i ↦ by fin_cases i <;> norm_num [α, β, αhat, βhat]
      αhat_ne_zero := fun i ↦ by fin_cases i <;> norm_num [αhat]
      vtilde_in_range := fun i ↦ ⟨Pi.single i 1, hvtilde_col i⟩
      jbd1 := by
        rw [projTopMatrix_mul_colsMatrix]
        ext r c
        fin_cases r <;> fin_cases c <;>
          simp [vtilde, Q, Q_A, u, upperBidiagOf_def, Matrix.upperBidiag_def, α, β,
            Matrix.mul_apply, Fin.sum_univ_two]
      jbd2 := hjbd2
      jbd3 := by
        rw [projBotMatrix_mul_colsMatrix]
        ext r c
        fin_cases r <;> fin_cases c <;>
          simp [vtilde, Q, Q_L, uhat, upperBidiagOf_def, Matrix.upperBidiag_def, αhat, βhat,
            Matrix.gkSignMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num }
  have hnorm_single : ∀ i : Fin 3, ‖(WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin 3 → ℝ))‖ = 1 :=
    fun i ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [norm_toLp_sq_eq_dotProduct, one_pow]
      simp [dotProduct, Pi.single_apply]
  have hcond : 1 < (Matrix.stackRows A L).pinvL2CondNumber := by
    rw [qr.pinvL2CondNumber_C, Matrix.pinvL2CondNumber_eq_spectralNorm_mul,
      Matrix.IsUnit.pinv_eq_inv qr.isUnit_R]
    let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Pi.single 0 1)
    let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Pi.single 2 1)
    have hRe0 : R.toEuclideanLin e₀ = (3 : ℝ) • e₀ := by
      ext i; fin_cases i <;> simp [e₀, R, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
    have hR_lb : 3 ≤ Matrix.spectralNorm R := by
      have h := Matrix.norm_toEuclideanLin_le_spectralNorm R e₀
      rw [hRe0, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        hnorm_single 0, mul_one, mul_one] at h
      exact h
    have hRe2 : R *ᵥ Pi.single 2 (1 : ℝ) = Pi.single 2 1 := by
      ext i; fin_cases i <;> simp [R, Matrix.mulVec_diagonal]
    have hRinv_e2 : R⁻¹.toEuclideanLin e₂ = e₂ := by
      have hdet := (Matrix.isUnit_iff_isUnit_det R).mp qr.isUnit_R
      have hmul : R⁻¹ *ᵥ Pi.single 2 (1 : ℝ) = Pi.single 2 1 := by
        calc R⁻¹ *ᵥ Pi.single 2 (1 : ℝ) = R⁻¹ *ᵥ (R *ᵥ Pi.single 2 1) := by rw [hRe2]
          _ = (R⁻¹ * R) *ᵥ Pi.single 2 1 := Matrix.mulVec_mulVec _ _ _
          _ = Pi.single 2 1 := by rw [Matrix.nonsing_inv_mul R hdet, Matrix.one_mulVec]
      ext i; exact congrFun hmul i
    have hRinv_lb : 1 ≤ Matrix.spectralNorm R⁻¹ := by
      have h := Matrix.norm_toEuclideanLin_le_spectralNorm R⁻¹ e₂
      rwa [hRinv_e2, hnorm_single 2, mul_one] at h
    nlinarith
  exact ⟨A, L, qr, e, hcond, fun i ↦ by fin_cases i <;> norm_num [e, α, β, αhat, βhat],
    hlast_norm⟩

end ExactJBD

end ExactJBDSection

end Papers.arxiv_2303_06943
