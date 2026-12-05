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

public import Papers.arxiv_2303_06943.ExactJBD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresPerturbation

/-!
# Inaccurate and Reorthogonalized Joint Bidiagonalization Processes

Formalization of `InaccurateJBD` (inaccurate inner LSQR iterations under stopping criterion
`\label{stop}`) and `ReorthJBD` (reorthogonalized JBD process) from Haibo Li,
*The Joint Bidiagonalization of a Matrix Pair with Inaccurate Inner Iterations*
(`arXiv:2303.06943`), Sections 3–4:

1. `InaccurateJBD`: `k`-step JBD with inner least-squares solutions `\bar{z}_i`, exact inner error
   `\tilde{g}_i = C \tilde{z}_i - C \bar{z}_i ∈ R(Q)`, and range containment `\tilde{v}_i ∈ R(Q)`.
2. `ReorthJBD`: `k`-step rJBD maintaining column orthonormality of
   `\widetilde{V}_{k+1}` via an upper triangular reorthogonalization matrix `D_k = (\xi_{j,i})`.
3. Range invariance (`\tilde{v}_i = Q v_i`, `\tilde{g}_i = Q g_i`), norm preservation
   `\|g_i\| = \|\tilde{g}_i\|`, matrix/vector recurrences `\label{3.6}`–`\label{3.12}`, and
   classical Gram–Schmidt orthogonality preservation for Step 6.

## Main declarations

* `Papers.arxiv_2303_06943.InaccurateJBD`, `InaccurateJBD.ztilde`, `InaccurateJBD.gtilde`,
  `InaccurateJBD.v`, `InaccurateJBD.g`, `InaccurateJBD.vtilde_eq_Q_mulVec`
* `Papers.arxiv_2303_06943.ReorthJBD`, `ReorthJBD.v`, `ReorthJBD.vhat`, `ReorthJBD.B`,
  `ReorthJBD.Bhat`, `ReorthJBD.Bbar`, `ReorthJBD.ztilde`, `ReorthJBD.gtilde`, `ReorthJBD.g`
* `ReorthJBD.vtilde_eq_Q_mulVec`, `ReorthJBD.eq_3_6`, `ReorthJBD.eq_3_7`, `ReorthJBD.eq_3_8`,
  `ReorthJBD.eq_3_9`, `ReorthJBD.eq_3_10`, `ReorthJBD.eq_3_11`, `ReorthJBD.eq_3_12`,
  `ReorthJBD.eq_3_15`, `cgs_reorth_orthogonal`

## Source correspondence

Corresponds to `manuscript.tex`, Sections 3–4 (`\label{ls}`, `\label{3.6}`–`\label{3.12}`).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_06943

/-! ### 1. Inaccurate Joint Bidiagonalization -/

section InaccurateJBDSection

/-- `k`-step joint bidiagonalization process with inaccurate inner least-squares solves under
stopping tolerance `τ`. -/
@[ext]
structure InaccurateJBD {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (qr : CompactQR A L) (τ : ℝ) (k : ℕ) where
  /-- Nonnegativity of stopping tolerance `τ`. -/
  τ_nonneg : 0 ≤ τ
  /-- Outer Lanczos vectors `u_1, ..., u_k`. -/
  u : Fin k → (Fin m → ℝ)
  /-- Outer Lanczos vectors `\tilde{v}_1, ..., \tilde{v}_{k+1}`. -/
  vtilde : Fin (k + 1) → (Fin (m + p) → ℝ)
  /-- Bidiagonal diagonal scalars `α_i`. -/
  α : Fin k → ℝ
  /-- Bidiagonal superdiagonal scalars `β_i`. -/
  β : Fin k → ℝ
  /-- Approximate inner least-squares solutions `\bar{z}_i` to `\label{ls}`. -/
  zbar : Fin k → (Fin n → ℝ)
  /-- Unit Euclidean norm of each `u_i`. -/
  u_norm : ∀ i : Fin k, ‖WithLp.toLp 2 (u i)‖ = 1
  /-- Unit Euclidean norm of `\tilde{v}_1`. -/
  vtilde_zero_norm : ‖WithLp.toLp 2 (vtilde 0)‖ = 1
  /-- Subspace containment `\tilde{v}_1 ∈ R(Q)`. -/
  vtilde_zero_in_range : ∃ v₀ : Fin n → ℝ, vtilde 0 = qr.Q *ᵥ v₀
  /-- `u_i` update: `\alpha_i u_i = \tilde{v}_i(1:m) - \beta_{i-1} u_{i-1}`. -/
  step_u : ∀ i : Fin k, α i • u i = topBlock (vtilde i.castSucc) -
    if h : 0 < i.1 then β ⟨i.1 - 1, by omega⟩ • u ⟨i.1 - 1, by omega⟩ else 0
  /-- `\tilde{v}_{i+1}` update: `\beta_i \tilde{v}_{i+1} = C \bar{z}_i - \alpha_i \tilde{v}_i`. -/
  step_vtilde : ∀ i : Fin k, β i • vtilde i.succ = Matrix.stackRows A L *ᵥ zbar i -
    α i • vtilde i.castSucc
  /-- Nonvanishing of `\beta_i` (non-termination during `k` steps). -/
  β_ne_zero : ∀ i : Fin k, β i ≠ 0
  /-- Inner stopping criterion `\label{stop}` in residual normal-equation form. -/
  stop_criterion : ∀ i : Fin k,
    let utilde := Fin.append (u i) (0 : Fin p → ℝ)
    let rbar := utilde - Matrix.stackRows A L *ᵥ zbar i
    ‖(Matrix.stackRows A L)ᵀ.toEuclideanLin (WithLp.toLp 2 rbar)‖ ≤
      τ * Matrix.spectralNorm (Matrix.stackRows A L) * ‖WithLp.toLp 2 rbar‖

namespace InaccurateJBD

variable {m p n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
  {qr : CompactQR A L} {τ : ℝ}

/-- Exact least-squares solution `\tilde{z}_i = C⁺ [u_i; 0_p]` to `\label{ls}`. -/
noncomputable def ztilde (jbd : InaccurateJBD A L qr τ k) (i : Fin k) : Fin n → ℝ :=
  (Matrix.stackRows A L).pinv *ᵥ Fin.append (jbd.u i) (0 : Fin p → ℝ)

/-- Inner iteration error vector `\tilde{g}_i = C \tilde{z}_i - C \bar{z}_i`. -/
noncomputable def gtilde (jbd : InaccurateJBD A L qr τ k) (i : Fin k) : Fin (m + p) → ℝ :=
  Matrix.stackRows A L *ᵥ jbd.ztilde i - Matrix.stackRows A L *ᵥ jbd.zbar i

/-- Reduced vector `v_i = Qᵀ \tilde{v}_i`. -/
def v (jbd : InaccurateJBD A L qr τ k) (i : Fin (k + 1)) : Fin n → ℝ :=
  qr.Qᵀ *ᵥ jbd.vtilde i

/-- Reduced error vector `g_i = Qᵀ \tilde{g}_i`. -/
noncomputable def g (jbd : InaccurateJBD A L qr τ k) (i : Fin k) : Fin n → ℝ :=
  qr.Qᵀ *ᵥ jbd.gtilde i

theorem ztilde_def (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    jbd.ztilde i = (Matrix.stackRows A L).pinv *ᵥ Fin.append (jbd.u i) (0 : Fin p → ℝ) :=
  by rfl

theorem gtilde_def (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    jbd.gtilde i = Matrix.stackRows A L *ᵥ jbd.ztilde i - Matrix.stackRows A L *ᵥ jbd.zbar i :=
  by rfl

theorem v_def (jbd : InaccurateJBD A L qr τ k) (i : Fin (k + 1)) :
    jbd.v i = qr.Qᵀ *ᵥ jbd.vtilde i := by rfl

theorem g_def (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    jbd.g i = qr.Qᵀ *ᵥ jbd.gtilde i := by rfl

theorem u_dot_self (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    dotProduct (jbd.u i) (jbd.u i) = 1 := by
  rw [← norm_toLp_sq_eq_dotProduct, jbd.u_norm i, one_pow]

theorem C_mulVec_ztilde (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    Matrix.stackRows A L *ᵥ jbd.ztilde i =
      (qr.Q * qr.Qᵀ) *ᵥ Fin.append (jbd.u i) (0 : Fin p → ℝ) := by
  rw [ztilde, Matrix.mulVec_mulVec, qr.rangeProj_C]

theorem gtilde_eq_proj_sub (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    jbd.gtilde i = (qr.Q * qr.Qᵀ) *ᵥ Fin.append (jbd.u i) (0 : Fin p → ℝ) -
      Matrix.stackRows A L *ᵥ jbd.zbar i := by
  rw [gtilde, jbd.C_mulVec_ztilde i]

theorem gtilde_eq_Q_mulVec (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    jbd.gtilde i = qr.Q *ᵥ (qr.R *ᵥ (jbd.ztilde i - jbd.zbar i)) := by
  rw [gtilde, ← Matrix.mulVec_sub, qr.eq_mul, ← CompactQR.Q_def, Matrix.mulVec_mulVec]

theorem gtilde_eq_Q_mulVec_g (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    jbd.gtilde i = qr.Q *ᵥ jbd.g i := by
  obtain ⟨w, hw⟩ : ∃ w, jbd.gtilde i = qr.Q *ᵥ w := ⟨_, jbd.gtilde_eq_Q_mulVec i⟩
  rw [g, hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols, Matrix.mul_one]

theorem norm_g_eq_norm_gtilde (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    ‖WithLp.toLp 2 (jbd.g i)‖ = ‖WithLp.toLp 2 (jbd.gtilde i)‖ := by
  rw [jbd.gtilde_eq_Q_mulVec_g i, norm_mulVec_of_isOrthonormalCols qr.Q_isOrthonormalCols]

theorem vtilde_eq_Q_mulVec (jbd : InaccurateJBD A L qr τ k) (i : Fin (k + 1)) :
    jbd.vtilde i = qr.Q *ᵥ jbd.v i := by
  rcases i with ⟨idx, hidx⟩
  induction idx with
  | zero =>
    obtain ⟨v₀, hv₀⟩ := jbd.vtilde_zero_in_range
    have hv : jbd.v ⟨0, hidx⟩ = v₀ := by
      change qr.Qᵀ *ᵥ jbd.vtilde 0 = v₀
      rw [hv₀, Matrix.mulVec_mulVec,
        Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols, Matrix.one_mulVec]
    change jbd.vtilde 0 = qr.Q *ᵥ jbd.v ⟨0, hidx⟩
    rw [hv₀, hv]
  | succ m' ih =>
    let im : Fin k := ⟨m', by omega⟩
    have him : jbd.vtilde im.castSucc = qr.Q *ᵥ jbd.v im.castSucc := ih (by omega)
    have hstep := jbd.step_vtilde im
    have hCz : Matrix.stackRows A L *ᵥ jbd.zbar im = qr.Q *ᵥ (qr.R *ᵥ jbd.zbar im) := by
      rw [qr.eq_mul, ← CompactQR.Q_def, Matrix.mulVec_mulVec]
    have hLHS : jbd.β im • jbd.vtilde im.succ =
        qr.Q *ᵥ (qr.R *ᵥ jbd.zbar im - jbd.α im • jbd.v im.castSucc) := by
      rw [hstep, hCz, him, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
    have hvt_succ : jbd.vtilde im.succ =
        qr.Q *ᵥ ((jbd.β im)⁻¹ • (qr.R *ᵥ jbd.zbar im - jbd.α im • jbd.v im.castSucc)) := by
      have hne := jbd.β_ne_zero im
      calc jbd.vtilde im.succ = (jbd.β im)⁻¹ • (jbd.β im • jbd.vtilde im.succ) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (jbd.β im)⁻¹ • (qr.Q *ᵥ (qr.R *ᵥ jbd.zbar im - jbd.α im • jbd.v im.castSucc)) := by
            rw [hLHS]
        _ = qr.Q *ᵥ ((jbd.β im)⁻¹ • (qr.R *ᵥ jbd.zbar im - jbd.α im • jbd.v im.castSucc)) := by
            rw [← Matrix.mulVec_smul]
    obtain ⟨w, hw⟩ : ∃ w, jbd.vtilde ⟨m' + 1, hidx⟩ = qr.Q *ᵥ w := ⟨_, hvt_succ⟩
    have hvw : jbd.v ⟨m' + 1, hidx⟩ = w := by
      rw [v, hw, Matrix.mulVec_mulVec,
        Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols, Matrix.one_mulVec]
    rw [hw, hvw]

theorem dotProduct_v_eq_vtilde (jbd : InaccurateJBD A L qr τ k) (i j : Fin (k + 1)) :
    dotProduct (jbd.v i) (jbd.v j) = dotProduct (jbd.vtilde i) (jbd.vtilde j) := by
  rw [jbd.vtilde_eq_Q_mulVec i, jbd.vtilde_eq_Q_mulVec j,
    dotProduct_mulVec_of_isOrthonormalCols qr.Q_isOrthonormalCols]

theorem dotProduct_v_g_eq_vtilde_gtilde (jbd : InaccurateJBD A L qr τ k) (i : Fin (k + 1))
    (j : Fin k) :
    dotProduct (jbd.v i) (jbd.g j) = dotProduct (jbd.vtilde i) (jbd.gtilde j) := by
  rw [jbd.vtilde_eq_Q_mulVec i, jbd.gtilde_eq_Q_mulVec_g j,
    dotProduct_mulVec_of_isOrthonormalCols qr.Q_isOrthonormalCols]

end InaccurateJBD

end InaccurateJBDSection

/-! ### 2. Reorthogonalized JBD (`\label{alg2}`, `\label{3.6}`–`\label{3.15}`) -/

section ReorthJBDSection

/-- `k`-step reorthogonalized JBD (rJBD) process (`\label{alg2}`, `\label{3.6}`–`\label{3.12}`). -/
@[ext]
structure ReorthJBD {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (qr : CompactQR A L) (τ : ℝ) (k : ℕ) where
  /-- Nonnegativity of stopping tolerance `τ`. -/
  τ_nonneg : 0 ≤ τ
  /-- Lanczos vectors `u_1, ..., u_k` (`U_k`). -/
  u : Fin k → (Fin m → ℝ)
  /-- Lanczos vectors `\hat{u}_1, ..., \hat{u}_k` (`\widehat{U}_k`). -/
  uhat : Fin k → (Fin p → ℝ)
  /-- Reorthogonalized vectors `\tilde{v}_1, ..., \tilde{v}_{k+1}` (`\widetilde{V}_{k+1}`). -/
  vtilde : Fin (k + 1) → (Fin (m + p) → ℝ)
  /-- Bidiagonal scalars `α_i` of `B_k`. -/
  α : Fin k → ℝ
  /-- Bidiagonal scalars `β_i` of `B_k` (`β_{k-1}` corresponds to `β_k` in 1-based indexing). -/
  β : Fin k → ℝ
  /-- Bidiagonal scalars `\hat{α}_i` of `\widehat{B}_k`. -/
  αhat : Fin k → ℝ
  /-- Bidiagonal scalars `\hat{β}_i` of `\widehat{B}_k`. -/
  βhat : Fin k → ℝ
  /-- Approximate inner LS solutions `\bar{z}_i`. -/
  zbar : Fin k → (Fin n → ℝ)
  /-- Upper triangular reorthogonalization matrix `D_k = (\xi_{j,i})`. -/
  D : Matrix (Fin k) (Fin k) ℝ
  /-- Upper triangularity of `D_k`. -/
  D_upperTriangular : D.IsUpperTriangular
  /-- Unit Euclidean norm of each `u_i`. -/
  u_norm : ∀ i : Fin k, ‖WithLp.toLp 2 (u i)‖ = 1
  /-- Unit Euclidean norm of each `\hat{u}_i`. -/
  uhat_norm : ∀ i : Fin k, ‖WithLp.toLp 2 (uhat i)‖ = 1
  /-- Unit Euclidean norm of the initial vector `\tilde{v}_1`. -/
  vtilde_zero_norm : ‖WithLp.toLp 2 (vtilde 0)‖ = 1
  /-- Column orthonormality of `\widetilde{V}_k`. -/
  vtilde_prefix_ortho : (colsMatrix fun j : Fin k ↦ vtilde j.castSucc).IsOrthonormalCols
  /-- Orthogonality of `\tilde{v}_{k+1}` to `\widetilde{V}_k`. -/
  vtilde_last_orth : ∀ j : Fin k, dotProduct (vtilde j.castSucc) (vtilde (Fin.last k)) = 0
  /-- Unit norm (or zero terminal step with `β_{k-1} = 0`) of `\tilde{v}_{k+1}`. -/
  vtilde_last_norm :
    (∀ hk : 0 < k, β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ = 0 ∧ vtilde (Fin.last k) = 0) ∨
      (‖WithLp.toLp 2 (vtilde (Fin.last k))‖ = 1 ∧
        ∀ hk : 0 < k, β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ ≠ 0)
  /-- Nonnegativity of `α_i`. -/
  α_nonneg : ∀ i : Fin k, 0 ≤ α i
  /-- Nonnegativity of `β_i`. -/
  β_nonneg : ∀ i : Fin k, 0 ≤ β i
  /-- Strict positivity of `\hat{α}_i`. -/
  αhat_pos : ∀ i : Fin k, 0 < αhat i
  /-- Nonnegativity of `\hat{β}_i`. -/
  βhat_nonneg : ∀ i : Fin k, 0 ≤ βhat i
  /-- Nonvanishing of `β_i` for interior steps `i < k - 1`. -/
  β_interior_ne_zero : ∀ i : Fin k, i.1 + 1 < k → β i ≠ 0
  /-- Subspace containment `\tilde{v}_1 ∈ R(Q)`. -/
  vtilde_zero_in_range : ∃ v₀ : Fin n → ℝ, vtilde 0 = qr.Q *ᵥ v₀
  /-- `u_i` update (Step 3 of `\label{alg2}`). -/
  step_u : ∀ i : Fin k, α i • u i = topBlock (vtilde i.castSucc) -
    if h : 0 < i.1 then β ⟨i.1 - 1, by omega⟩ • u ⟨i.1 - 1, by omega⟩ else 0
  /-- Reorthogonalized `\tilde{v}_{i+1}` update (Steps 5–6 of `\label{alg2}`). -/
  step_vtilde : ∀ i : Fin k, β i • vtilde i.succ = Matrix.stackRows A L *ᵥ zbar i -
    α i • vtilde i.castSucc - ∑ j : Fin k, D j i • vtilde j.castSucc
  /-- `\hat{u}_i` update (Step 7 of `\label{alg2}`). -/
  step_uhat : ∀ i : Fin k, αhat i • uhat i =
    ((-1 : ℝ) ^ (i : ℕ)) • botBlock (vtilde i.castSucc) -
      if h : 0 < i.1 then βhat ⟨i.1 - 1, by omega⟩ • uhat ⟨i.1 - 1, by omega⟩ else 0
  /-- Coupling `\hat{\alpha}_i \hat{\beta}_i = \alpha_i \beta_i` (Step 8 of `\label{alg2}`). -/
  couple_ab : ∀ i : Fin k, αhat i * βhat i = α i * β i
  /-- Inner LSQR stopping criterion `\label{stop}` (Step 4 of `\label{alg2}`). -/
  stop_criterion : ∀ i : Fin k,
    let utilde := Fin.append (u i) (0 : Fin p → ℝ)
    let rbar := utilde - Matrix.stackRows A L *ᵥ zbar i
    ‖(Matrix.stackRows A L)ᵀ.toEuclideanLin (WithLp.toLp 2 rbar)‖ ≤
      τ * Matrix.spectralNorm (Matrix.stackRows A L) * ‖WithLp.toLp 2 rbar‖

namespace ReorthJBD

variable {m p n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
  {qr : CompactQR A L} {τ : ℝ}

/-- Reduced vector `v_i = Qᵀ \tilde{v}_i`. -/
def v (rjbd : ReorthJBD A L qr τ k) (i : Fin (k + 1)) : Fin n → ℝ :=
  qr.Qᵀ *ᵥ rjbd.vtilde i

/-- Alternating-sign vector `\hat{v}_i = (-1)^{i-1} v_i`. -/
def vhat (rjbd : ReorthJBD A L qr τ k) (i : Fin (k + 1)) : Fin n → ℝ :=
  ((-1 : ℝ) ^ (i : ℕ)) • rjbd.v i

/-- Upper bidiagonal matrix `B_k`. -/
def B (rjbd : ReorthJBD A L qr τ k) : Matrix (Fin k) (Fin k) ℝ := upperBidiagOf rjbd.α rjbd.β

/-- Upper bidiagonal matrix `\widehat{B}_k`. -/
def Bhat (rjbd : ReorthJBD A L qr τ k) : Matrix (Fin k) (Fin k) ℝ :=
  upperBidiagOf rjbd.αhat rjbd.βhat

/-- Alternating-sign bidiagonal matrix `\bar{B}_k = \widehat{B}_k P`. -/
def Bbar (rjbd : ReorthJBD A L qr τ k) : Matrix (Fin k) (Fin k) ℝ :=
  rjbd.Bhat * Matrix.gkSignMatrix k ℝ

theorem v_def (rjbd : ReorthJBD A L qr τ k) (i : Fin (k + 1)) :
    rjbd.v i = qr.Qᵀ *ᵥ rjbd.vtilde i := by rfl

theorem vhat_def (rjbd : ReorthJBD A L qr τ k) (i : Fin (k + 1)) :
    rjbd.vhat i = ((-1 : ℝ) ^ (i : ℕ)) • rjbd.v i := by rfl

theorem B_def (rjbd : ReorthJBD A L qr τ k) : rjbd.B = upperBidiagOf rjbd.α rjbd.β := by rfl

theorem Bhat_def (rjbd : ReorthJBD A L qr τ k) :
    rjbd.Bhat = upperBidiagOf rjbd.αhat rjbd.βhat := by rfl

theorem Bbar_def (rjbd : ReorthJBD A L qr τ k) :
    rjbd.Bbar = rjbd.Bhat * Matrix.gkSignMatrix k ℝ := by rfl

/-- Exact least-squares solution `\tilde{z}_i = C⁺ [u_i; 0_p]`. -/
noncomputable def ztilde (rjbd : ReorthJBD A L qr τ k) (i : Fin k) : Fin n → ℝ :=
  (Matrix.stackRows A L).pinv *ᵥ Fin.append (rjbd.u i) (0 : Fin p → ℝ)

/-- Inner error vector `\tilde{g}_i = C \tilde{z}_i - C \bar{z}_i`. -/
noncomputable def gtilde (rjbd : ReorthJBD A L qr τ k) (i : Fin k) : Fin (m + p) → ℝ :=
  Matrix.stackRows A L *ᵥ rjbd.ztilde i - Matrix.stackRows A L *ᵥ rjbd.zbar i

/-- Reduced error vector `g_i = Qᵀ \tilde{g}_i`. -/
noncomputable def g (rjbd : ReorthJBD A L qr τ k) (i : Fin k) : Fin n → ℝ :=
  qr.Qᵀ *ᵥ rjbd.gtilde i

theorem ztilde_def (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    rjbd.ztilde i = (Matrix.stackRows A L).pinv *ᵥ Fin.append (rjbd.u i) (0 : Fin p → ℝ) :=
  by rfl

theorem gtilde_def (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    rjbd.gtilde i = Matrix.stackRows A L *ᵥ rjbd.ztilde i - Matrix.stackRows A L *ᵥ rjbd.zbar i :=
  by rfl

theorem g_def (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    rjbd.g i = qr.Qᵀ *ᵥ rjbd.gtilde i := by rfl

theorem u_dot_self (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    dotProduct (rjbd.u i) (rjbd.u i) = 1 := by
  rw [← norm_toLp_sq_eq_dotProduct, rjbd.u_norm i, one_pow]

theorem uhat_dot_self (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    dotProduct (rjbd.uhat i) (rjbd.uhat i) = 1 := by
  rw [← norm_toLp_sq_eq_dotProduct, rjbd.uhat_norm i, one_pow]

theorem isUnit_Bhat (rjbd : ReorthJBD A L qr τ k) : IsUnit rjbd.Bhat :=
  isUnit_upperBidiagOf_iff.mpr fun i ↦ (rjbd.αhat_pos i).ne'

theorem C_mulVec_ztilde (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    Matrix.stackRows A L *ᵥ rjbd.ztilde i =
      (qr.Q * qr.Qᵀ) *ᵥ Fin.append (rjbd.u i) (0 : Fin p → ℝ) := by
  rw [ztilde, Matrix.mulVec_mulVec, qr.rangeProj_C]

theorem gtilde_eq_proj_sub (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    rjbd.gtilde i = (qr.Q * qr.Qᵀ) *ᵥ Fin.append (rjbd.u i) (0 : Fin p → ℝ) -
      Matrix.stackRows A L *ᵥ rjbd.zbar i := by
  rw [gtilde, rjbd.C_mulVec_ztilde i]

theorem gtilde_eq_Q_mulVec (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    rjbd.gtilde i = qr.Q *ᵥ (qr.R *ᵥ (rjbd.ztilde i - rjbd.zbar i)) := by
  rw [gtilde, ← Matrix.mulVec_sub, qr.eq_mul, ← CompactQR.Q_def, Matrix.mulVec_mulVec]

theorem gtilde_eq_Q_mulVec_g (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    rjbd.gtilde i = qr.Q *ᵥ rjbd.g i := by
  obtain ⟨w, hw⟩ : ∃ w, rjbd.gtilde i = qr.Q *ᵥ w := ⟨_, rjbd.gtilde_eq_Q_mulVec i⟩
  rw [g, hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols, Matrix.mul_one]

theorem norm_g_eq_norm_gtilde (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    ‖WithLp.toLp 2 (rjbd.g i)‖ = ‖WithLp.toLp 2 (rjbd.gtilde i)‖ := by
  rw [rjbd.gtilde_eq_Q_mulVec_g i, norm_mulVec_of_isOrthonormalCols qr.Q_isOrthonormalCols]

private theorem vtilde_in_range_aux (rjbd : ReorthJBD A L qr τ k) :
    ∀ idx : ℕ, (hidx : idx < k + 1) → ∃ w : Fin n → ℝ, rjbd.vtilde ⟨idx, hidx⟩ = qr.Q *ᵥ w := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro hidx
    cases idx with
    | zero =>
      simpa using rjbd.vtilde_zero_in_range
    | succ m' =>
      let im : Fin k := ⟨m', by omega⟩
      have hprefix : ∀ j : Fin k, j.1 ≤ m' →
          ∃ w : Fin n → ℝ, rjbd.vtilde j.castSucc = qr.Q *ᵥ w := fun j hj ↦
        ih j.1 (by omega) (by omega)
      have hsum_range : ∃ w : Fin n → ℝ,
          ∑ j : Fin k, rjbd.D j im • rjbd.vtilde j.castSucc = qr.Q *ᵥ w := by
        let w : Fin k → (Fin n → ℝ) := fun j ↦
          if j.1 ≤ m' then rjbd.D j im • rjbd.v j.castSucc else 0
        refine ⟨∑ j : Fin k, w j, ?_⟩
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.1 ≤ m'
        · obtain ⟨wj, hwj⟩ := hprefix j hj
          have hvj : rjbd.v j.castSucc = wj := by
            rw [v, hwj, Matrix.mulVec_mulVec,
              Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols, Matrix.one_mulVec]
          simp only [w, hj, ↓reduceIte, Matrix.mulVec_smul, hvj, hwj]
        · have hD0 : rjbd.D j im = 0 :=
            rjbd.D_upperTriangular (Fin.lt_def.mpr (by dsimp [im]; omega))
          simp only [w, hj, ↓reduceIte, Matrix.mulVec_zero, hD0, zero_smul]
      obtain ⟨ws, hws⟩ := hsum_range
      have hCz : Matrix.stackRows A L *ᵥ rjbd.zbar im = qr.Q *ᵥ (qr.R *ᵥ rjbd.zbar im) := by
        rw [qr.eq_mul, ← CompactQR.Q_def, Matrix.mulVec_mulVec]
      obtain ⟨wprev, hwprev⟩ := hprefix im (le_refl m')
      have hsub_range : rjbd.β im • rjbd.vtilde im.succ =
          qr.Q *ᵥ (qr.R *ᵥ rjbd.zbar im - rjbd.α im • wprev - ws) := by
        rw [rjbd.step_vtilde im, hCz, hwprev, hws, Matrix.mulVec_sub, Matrix.mulVec_sub,
          Matrix.mulVec_smul]
      have divide_by_beta (hβ : rjbd.β im ≠ 0) :
          ∃ w : Fin n → ℝ, rjbd.vtilde ⟨m' + 1, hidx⟩ = qr.Q *ᵥ w := by
        refine ⟨(rjbd.β im)⁻¹ • (qr.R *ᵥ rjbd.zbar im - rjbd.α im • wprev - ws), ?_⟩
        change rjbd.vtilde im.succ = _
        calc rjbd.vtilde im.succ = (rjbd.β im)⁻¹ • (rjbd.β im • rjbd.vtilde im.succ) := by
              rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
          _ = (rjbd.β im)⁻¹ • (qr.Q *ᵥ (qr.R *ᵥ rjbd.zbar im - rjbd.α im • wprev - ws)) := by
              rw [hsub_range]
          _ = qr.Q *ᵥ ((rjbd.β im)⁻¹ • (qr.R *ᵥ rjbd.zbar im - rjbd.α im • wprev - ws)) := by
              rw [← Matrix.mulVec_smul]
      by_cases hm_int : m' + 1 < k
      · exact divide_by_beta (rjbd.β_interior_ne_zero im hm_int)
      · have hk_pos : 0 < k := by omega
        have hm_eq : m' = k - 1 := by omega
        have him_last : im = ⟨k - 1, Nat.sub_one_lt_of_lt hk_pos⟩ := Fin.ext hm_eq
        have hidx_last : (⟨m' + 1, hidx⟩ : Fin (k + 1)) = Fin.last k :=
          Fin.ext (by simp [Fin.last]; omega)
        rcases rjbd.vtilde_last_norm with hzero | hunit
        · refine ⟨0, ?_⟩
          rw [hidx_last, (hzero hk_pos).2, Matrix.mulVec_zero]
        · exact divide_by_beta (him_last ▸ hunit.2 hk_pos)

/-- Every vector `\tilde{v}_i` lies in `R(Q)` and equals `Q v_i`. -/
theorem vtilde_eq_Q_mulVec (rjbd : ReorthJBD A L qr τ k) (i : Fin (k + 1)) :
    rjbd.vtilde i = qr.Q *ᵥ rjbd.v i := by
  obtain ⟨w, hw⟩ := rjbd.vtilde_in_range_aux i.1 i.2
  have hvw : rjbd.v i = w := by
    rw [v, hw, Matrix.mulVec_mulVec,
      Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols, Matrix.one_mulVec]
  rw [hw, hvw]

theorem V_prefix_isOrthonormalCols (rjbd : ReorthJBD A L qr τ k) :
    (colsMatrix fun j : Fin k ↦ rjbd.v j.castSucc).IsOrthonormalCols := by
  rw [colsMatrix_isOrthonormalCols_iff]
  intro i j
  have hv := (colsMatrix_isOrthonormalCols_iff _).mp rjbd.vtilde_prefix_ortho i j
  rwa [rjbd.vtilde_eq_Q_mulVec i.castSucc, rjbd.vtilde_eq_Q_mulVec j.castSucc,
    dotProduct_mulVec_of_isOrthonormalCols qr.Q_isOrthonormalCols] at hv

/-- Step count bound `k ≤ n` from column orthonormality of `V_k ∈ ℝ^{n×k}`. -/
theorem k_le_n (rjbd : ReorthJBD A L qr τ k) : k ≤ n :=
  rjbd.V_prefix_isOrthonormalCols.le_of_fin

theorem v_dot_self (rjbd : ReorthJBD A L qr τ k) (j : Fin k) :
    dotProduct (rjbd.v j.castSucc) (rjbd.v j.castSucc) = 1 := by
  simpa using (colsMatrix_isOrthonormalCols_iff _).mp rjbd.V_prefix_isOrthonormalCols j j

theorem v_dot_of_ne (rjbd : ReorthJBD A L qr τ k) {i j : Fin k} (hij : i ≠ j) :
    dotProduct (rjbd.v i.castSucc) (rjbd.v j.castSucc) = 0 := by
  simpa [hij] using (colsMatrix_isOrthonormalCols_iff _).mp rjbd.V_prefix_isOrthonormalCols i j

theorem v_last_dot (rjbd : ReorthJBD A L qr τ k) (j : Fin k) :
    dotProduct (rjbd.v j.castSucc) (rjbd.v (Fin.last k)) = 0 := by
  have h := rjbd.vtilde_last_orth j
  rwa [rjbd.vtilde_eq_Q_mulVec j.castSucc, rjbd.vtilde_eq_Q_mulVec (Fin.last k),
    dotProduct_mulVec_of_isOrthonormalCols qr.Q_isOrthonormalCols] at h

theorem norm_v_last_le_one (rjbd : ReorthJBD A L qr τ k) :
    ‖WithLp.toLp 2 (rjbd.v (Fin.last k))‖ ≤ 1 := by
  have hnorm : ‖WithLp.toLp 2 (rjbd.v (Fin.last k))‖ =
      ‖WithLp.toLp 2 (rjbd.vtilde (Fin.last k))‖ := by
    rw [rjbd.vtilde_eq_Q_mulVec (Fin.last k),
      norm_mulVec_of_isOrthonormalCols qr.Q_isOrthonormalCols]
  rw [hnorm]
  rcases rjbd.vtilde_last_norm with hzero | hunit
  · by_cases hk : 0 < k
    · rw [(hzero hk).2, show WithLp.toLp 2 (0 : Fin (m + p) → ℝ) = 0 from rfl, norm_zero]
      exact zero_le_one
    · obtain rfl : k = 0 := by omega
      exact rjbd.vtilde_zero_norm.le
  · exact hunit.1.le

theorem Vhat_prefix_isOrthonormalCols (rjbd : ReorthJBD A L qr τ k) :
    (colsMatrix fun j : Fin k ↦ rjbd.vhat j.castSucc).IsOrthonormalCols := by
  rw [colsMatrix_isOrthonormalCols_iff]
  intro i j
  simp only [vhat, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [rjbd.v_dot_self, mul_one, Fin.val_castSucc, ← pow_add, Even.neg_one_pow ⟨(i : ℕ), rfl⟩]
    simp
  · rw [rjbd.v_dot_of_ne hij, mul_zero, mul_zero]
    simp [hij]

theorem vhat_dot_self (rjbd : ReorthJBD A L qr τ k) (j : Fin k) :
    dotProduct (rjbd.vhat j.castSucc) (rjbd.vhat j.castSucc) = 1 := by
  simpa using (colsMatrix_isOrthonormalCols_iff _).mp rjbd.Vhat_prefix_isOrthonormalCols j j

theorem vhat_dot_of_ne (rjbd : ReorthJBD A L qr τ k) {i j : Fin k} (hij : i ≠ j) :
    dotProduct (rjbd.vhat i.castSucc) (rjbd.vhat j.castSucc) = 0 := by
  simpa [hij] using
    (colsMatrix_isOrthonormalCols_iff _).mp rjbd.Vhat_prefix_isOrthonormalCols i j

theorem vhat_last_dot (rjbd : ReorthJBD A L qr τ k) (j : Fin k) :
    dotProduct (rjbd.vhat j.castSucc) (rjbd.vhat (Fin.last k)) = 0 := by
  simp only [vhat, dotProduct_smul, smul_dotProduct, smul_eq_mul, rjbd.v_last_dot j, mul_zero]

theorem dotProduct_v_g_eq_vtilde_gtilde (rjbd : ReorthJBD A L qr τ k) (i : Fin (k + 1))
    (j : Fin k) :
    dotProduct (rjbd.v i) (rjbd.g j) = dotProduct (rjbd.vtilde i) (rjbd.gtilde j) := by
  rw [rjbd.vtilde_eq_Q_mulVec i, rjbd.gtilde_eq_Q_mulVec_g j,
    dotProduct_mulVec_of_isOrthonormalCols qr.Q_isOrthonormalCols]

/-- Vector recurrence `\label{3.6}` for `k`-step rJBD. -/
theorem eq_3_6 (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    rjbd.β i • rjbd.vtilde i.succ =
      (qr.Q * qr.Qᵀ) *ᵥ Fin.append (rjbd.u i) (0 : Fin p → ℝ) -
        rjbd.α i • rjbd.vtilde i.castSucc -
        (∑ j : Fin k, rjbd.D j i • rjbd.vtilde j.castSucc) - rjbd.gtilde i := by
  rw [rjbd.step_vtilde i, rjbd.gtilde_eq_proj_sub i]
  abel

/-- Matrix relation `\label{3.7}`: `(I_m, 0) \widetilde{V}_k = U_k B_k`. -/
theorem eq_3_7 (rjbd : ReorthJBD A L qr τ k) :
    projTopMatrix m p * colsMatrix (fun j : Fin k ↦ rjbd.vtilde j.castSucc) =
      colsMatrix rjbd.u * rjbd.B := by
  rw [projTopMatrix_mul_colsMatrix]
  ext r j
  have hcol := congrFun (rjbd.B_def ▸ colsMatrix_mul_upperBidiagOf_col rjbd.u rjbd.α rjbd.β j) r
  have hu := congrFun (rjbd.step_u j) r
  simp only [Matrix.col_apply, colsMatrix_apply, Pi.add_apply, Pi.sub_apply] at hcol hu ⊢
  linarith

/-- Matrix relation `\label{3.8}`:
`Q Qᵀ [U_k; 0] = \widetilde{V}_k (B_kᵀ + D_k) + β_k \tilde{v}_{k+1} e_kᵀ + \widetilde{G}_k`. -/
theorem eq_3_8 (rjbd : ReorthJBD A L qr τ k) :
    qr.Q * qr.Qᵀ * colsMatrix (fun j : Fin k ↦ Fin.append (rjbd.u j) (0 : Fin p → ℝ)) =
      colsMatrix (fun j : Fin k ↦ rjbd.vtilde j.castSucc) * (rjbd.Bᵀ + rjbd.D) +
        (if hk : 0 < k then
          rjbd.β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ •
            Matrix.vecMulVec (rjbd.vtilde (Fin.last k))
              (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)
        else 0) +
        colsMatrix rjbd.gtilde := by
  rw [mul_colsMatrix]
  ext r i
  have hk_pos : 0 < k := Nat.zero_lt_of_lt i.2
  have hstep := congrFun (rjbd.eq_3_6 i) r
  have hBcol := congrFun (colsMatrix_mul_upperBidiagOf_transpose_col
    (fun j : Fin k ↦ rjbd.vtilde j.castSucc) rjbd.α rjbd.β i) r
  have hDcol : (colsMatrix (fun j : Fin k ↦ rjbd.vtilde j.castSucc) * rjbd.D) r i =
      (∑ j : Fin k, rjbd.D j i • rjbd.vtilde j.castSucc) r := by
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_apply, hDcol, B_def]
  change ((qr.Q * qr.Qᵀ) *ᵥ Fin.append (rjbd.u i) 0) r =
    (colsMatrix (fun j : Fin k ↦ rjbd.vtilde j.castSucc) * (upperBidiagOf rjbd.α rjbd.β)ᵀ).col i r +
      (∑ j : Fin k, rjbd.D j i • rjbd.vtilde j.castSucc) r +
      (if hk : 0 < k then
        rjbd.β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ •
          Matrix.vecMulVec (rjbd.vtilde (Fin.last k))
            (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)
      else 0) r i +
      rjbd.gtilde i r
  rw [hBcol]
  simp only [hk_pos, ↓reduceDIte, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply, Matrix.vecMulVec_apply] at hstep ⊢
  by_cases hi : i.1 + 1 < k
  · have hne : i ≠ ⟨k - 1, Nat.sub_one_lt_of_lt hk_pos⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hsucc : (⟨i.1 + 1, hi⟩ : Fin k).castSucc = i.succ := Fin.ext rfl
    simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero,
      hsucc]
    linarith
  · have hi_lt : i.1 < k := i.2
    have heq : i = ⟨k - 1, Nat.sub_one_lt_of_lt hk_pos⟩ := Fin.ext (by dsimp; omega)
    have hlast : Fin.last k = i.succ := Fin.ext (by simp; omega)
    simp only [hi, ↓reduceDIte, Pi.zero_apply, add_zero]
    rw [← heq, Pi.single_eq_same, mul_one, hlast]
    linarith

/-- Matrix relation `\label{3.9}`:
`(0, I_p) \widetilde{V}_k P = \widehat{U}_k \widehat{B}_k`. -/
theorem eq_3_9 (rjbd : ReorthJBD A L qr τ k) :
    projBotMatrix m p * colsMatrix (fun j : Fin k ↦ rjbd.vtilde j.castSucc) *
        Matrix.gkSignMatrix k ℝ =
      colsMatrix rjbd.uhat * rjbd.Bhat := by
  rw [projBotMatrix_mul_colsMatrix]
  ext r j
  have hcol := congrFun (rjbd.Bhat_def ▸
    colsMatrix_mul_upperBidiagOf_col rjbd.uhat rjbd.αhat rjbd.βhat j) r
  have hu := congrFun (rjbd.step_uhat j) r
  have hlhs : (colsMatrix (fun t : Fin k ↦ botBlock (rjbd.vtilde t.castSucc)) *
      Matrix.gkSignMatrix k ℝ) r j =
      ((-1 : ℝ) ^ (j : ℕ)) * botBlock (rjbd.vtilde j.castSucc) r := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro t _ htj; simp [Matrix.gkSignMatrix_def, htj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hlhs]
  change ((-1 : ℝ) ^ (j : ℕ)) * botBlock (rjbd.vtilde j.castSucc) r =
    (colsMatrix rjbd.uhat * rjbd.Bhat).col j r
  rw [hcol]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hu ⊢
  linarith

/-- Reduced matrix relation `\label{3.10}`: `Q_A V_k = U_k B_k`. -/
theorem eq_3_10 (rjbd : ReorthJBD A L qr τ k) :
    qr.Q_A * colsMatrix (fun j : Fin k ↦ rjbd.v j.castSucc) =
      colsMatrix rjbd.u * rjbd.B := by
  have h1 := rjbd.eq_3_7
  rw [projTopMatrix_mul_colsMatrix] at h1
  rw [← h1, mul_colsMatrix]
  congr 1; funext j
  rw [rjbd.vtilde_eq_Q_mulVec j.castSucc, qr.Q_def, topBlock_stackRows_mulVec]

/-- Reduced vector recurrence `\label{3.15}`:
`Q_Aᵀ u_i = α_i v_i + β_i v_{i+1} + ∑_j ξ_{j,i} v_j + g_i`. -/
theorem eq_3_15 (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    qr.Q_Aᵀ *ᵥ rjbd.u i =
      rjbd.α i • rjbd.v i.castSucc + rjbd.β i • rjbd.v i.succ +
        (∑ j : Fin k, rjbd.D j i • rjbd.v j.castSucc) + rjbd.g i := by
  have h := congrArg (qr.Qᵀ *ᵥ ·) (rjbd.eq_3_6 i)
  have hproj : qr.Qᵀ *ᵥ ((qr.Q * qr.Qᵀ) *ᵥ Fin.append (rjbd.u i) (0 : Fin p → ℝ)) =
      qr.Q_Aᵀ *ᵥ rjbd.u i := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols, Matrix.one_mul, qr.Q_def,
      transpose_stackRows_mulVec_zero_bot]
  have hsum : qr.Qᵀ *ᵥ ∑ j : Fin k, rjbd.D j i • rjbd.vtilde j.castSucc =
      ∑ j : Fin k, rjbd.D j i • rjbd.v j.castSucc := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, rjbd.v_def]
  rw [Matrix.mulVec_smul, ← rjbd.v_def, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub,
    hproj, Matrix.mulVec_smul, ← rjbd.v_def, hsum, ← rjbd.g_def] at h
  ext r
  have hr := congrFun h r
  simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢
  linarith

/-- Reduced matrix relation `\label{3.11}`:
`Q_Aᵀ U_k = V_k (B_kᵀ + D_k) + β_k v_{k+1} e_kᵀ + G_k`. -/
theorem eq_3_11 (rjbd : ReorthJBD A L qr τ k) :
    qr.Q_Aᵀ * colsMatrix rjbd.u =
      colsMatrix (fun j : Fin k ↦ rjbd.v j.castSucc) * (rjbd.Bᵀ + rjbd.D) +
        (if hk : 0 < k then
          rjbd.β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ •
            Matrix.vecMulVec (rjbd.v (Fin.last k))
              (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)
        else 0) +
        colsMatrix rjbd.g := by
  rw [mul_colsMatrix]
  ext r i
  have hk_pos : 0 < k := Nat.zero_lt_of_lt i.2
  have hstep := congrFun (rjbd.eq_3_15 i) r
  have hBcol := congrFun (colsMatrix_mul_upperBidiagOf_transpose_col
    (fun j : Fin k ↦ rjbd.v j.castSucc) rjbd.α rjbd.β i) r
  have hDcol : (colsMatrix (fun j : Fin k ↦ rjbd.v j.castSucc) * rjbd.D) r i =
      (∑ j : Fin k, rjbd.D j i • rjbd.v j.castSucc) r := by
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_apply, hDcol, B_def]
  change (qr.Q_Aᵀ *ᵥ rjbd.u i) r =
    (colsMatrix (fun j : Fin k ↦ rjbd.v j.castSucc) * (upperBidiagOf rjbd.α rjbd.β)ᵀ).col i r +
      (∑ j : Fin k, rjbd.D j i • rjbd.v j.castSucc) r +
      (if hk : 0 < k then
        rjbd.β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ •
          Matrix.vecMulVec (rjbd.v (Fin.last k))
            (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)
      else 0) r i +
      rjbd.g i r
  rw [hBcol]
  simp only [hk_pos, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply, Matrix.vecMulVec_apply] at hstep ⊢
  by_cases hi : i.1 + 1 < k
  · have hne : i ≠ ⟨k - 1, Nat.sub_one_lt_of_lt hk_pos⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hsucc : (⟨i.1 + 1, hi⟩ : Fin k).castSucc = i.succ := Fin.ext rfl
    simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero,
      hsucc]
    linarith
  · have hi_lt : i.1 < k := i.2
    have heq : i = ⟨k - 1, Nat.sub_one_lt_of_lt hk_pos⟩ := Fin.ext (by dsimp; omega)
    have hlast : Fin.last k = i.succ := Fin.ext (by simp; omega)
    simp only [hi, ↓reduceDIte, Pi.zero_apply, add_zero]
    rw [← heq, Pi.single_eq_same, mul_one, hlast]
    linarith

/-- Reduced matrix relation `\label{3.12}`: `Q_L \widehat{V}_k = \widehat{U}_k \widehat{B}_k`. -/
theorem eq_3_12 (rjbd : ReorthJBD A L qr τ k) :
    qr.Q_L * colsMatrix (fun j : Fin k ↦ rjbd.vhat j.castSucc) =
      colsMatrix rjbd.uhat * rjbd.Bhat := by
  have hVhat : colsMatrix (fun j : Fin k ↦ rjbd.vhat j.castSucc) =
      colsMatrix (fun j : Fin k ↦ rjbd.v j.castSucc) * Matrix.gkSignMatrix k ℝ := by
    ext r j
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [vhat, mul_comm]
    · intro t _ htj; simp [Matrix.gkSignMatrix_def, htj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h3 := rjbd.eq_3_9
  rw [projBotMatrix_mul_colsMatrix] at h3
  rw [hVhat, ← Matrix.mul_assoc, ← h3]
  congr 1
  rw [mul_colsMatrix]
  congr 1; funext j
  rw [rjbd.vtilde_eq_Q_mulVec j.castSucc, qr.Q_def, botBlock_stackRows_mulVec]

end ReorthJBD

/-- Classical Gram–Schmidt Step 6 of `\label{alg2}`: subtracting `∑_j (s ⬝ᵥ v_j) • v_j` from `s`
yields a vector orthogonal to every orthonormal basis vector `v_r`. -/
theorem cgs_reorth_orthogonal {d r : ℕ} (v : Fin r → (Fin d → ℝ))
    (hv : (colsMatrix v).IsOrthonormalCols) (s : Fin d → ℝ) (idx : Fin r) :
    dotProduct (v idx) (s - ∑ j : Fin r, dotProduct s (v j) • v j) = 0 := by
  rw [dotProduct_sub, dotProduct_sum]
  have hsum : ∑ j : Fin r, dotProduct (v idx) (dotProduct s (v j) • v j) =
      dotProduct s (v idx) := by
    rw [Finset.sum_eq_single idx]
    · rw [dotProduct_smul, smul_eq_mul,
        (colsMatrix_isOrthonormalCols_iff v).mp hv idx idx]
      simp
    · intro j _ hj
      rw [dotProduct_smul, smul_eq_mul,
        (colsMatrix_isOrthonormalCols_iff v).mp hv idx j]
      simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ idx) h
  rw [hsum, dotProduct_comm (v idx) s, sub_self]

end ReorthJBDSection

end Papers.arxiv_2303_06943
