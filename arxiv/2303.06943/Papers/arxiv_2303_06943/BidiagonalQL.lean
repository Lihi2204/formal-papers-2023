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

public import Papers.arxiv_2303_06943.Defs

/-!
# Bidiagonal Reduction of `Q_L` in Reorthogonalized Joint Bidiagonalization

Bidiagonal reduction of `Q_L` for `k`-step rJBD (`arXiv:2303.06943`, Section 4): ratio growth
factor `ReorthJBD.theta`, adjacent inner products, prefix
expansion `ReorthJBD.lem4_5`, diagonal Gram perturbation `ReorthJBD.H`, and perturbed
bidiagonalization relations.

## Main declarations
* `Papers.arxiv_2303_06943.ReorthJBD.theta`, `ReorthJBD.theta_eq_sum_prod`,
  `ReorthJBD.alpha_mul_u_prev_dot_u`, `ReorthJBD.sqrt_alpha_sq_add_beta_sq_le`
* `Papers.arxiv_2303_06943.ReorthJBD.lem4_5`, `ReorthJBD.lem4_5_of_cond_mul_lt_one`,
  `ReorthJBD.H`, `ReorthJBD.eq_3_18`, `ReorthJBD.H_eq_diagonal`, `ReorthJBD.abs_H_diag_le`
* `Papers.arxiv_2303_06943.ReorthJBD.Dhat`, `ReorthJBD.Ghat`, `ReorthJBD.Dhat_upperTriangular`,
  `ReorthJBD.eq_Qb1`, `ReorthJBD.eq_Qb2`, `ReorthJBD.eq_Qb2_vec`, `ReorthJBD.spectralNorm_Ghat_le`

## Source correspondence
`manuscript.tex`, Section 4.

## Formalization Notes
None.
-/

public section
open scoped InnerProductSpace Matrix
namespace Papers.arxiv_2303_06943
namespace ReorthJBD

variable {m p n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
  {qr : CompactQR A L} {τ : ℝ}

/-! ### 1. Growth Factor `theta` -/

/-- Cumulative bidiagonal ratio growth factor `\theta_r`. -/
noncomputable def theta (rjbd : ReorthJBD A L qr τ k) : ℕ → ℝ
  | 0 => 0
  | r + 1 => if hr : r < k then (rjbd.βhat ⟨r, hr⟩ / rjbd.αhat ⟨r, hr⟩) * (1 + theta rjbd r) else 0

@[simp] theorem theta_zero (rjbd : ReorthJBD A L qr τ k) : rjbd.theta 0 = 0 := by rfl

/-- One-step unfolding of `ReorthJBD.theta`. -/
theorem theta_succ (rjbd : ReorthJBD A L qr τ k) (r : ℕ) : rjbd.theta (r + 1) =
    if hr : r < k then (rjbd.βhat ⟨r, hr⟩ / rjbd.αhat ⟨r, hr⟩) * (1 + rjbd.theta r) else 0 := by rfl

/-- Recursive step `theta (r + 1) = (\hat{\beta}_r / \hat{\alpha}_r) * (1 + theta r)`. -/
theorem theta_succ_of_lt (rjbd : ReorthJBD A L qr τ k) {r : ℕ} (hr : r < k) :
    rjbd.theta (r + 1) = (rjbd.βhat ⟨r, hr⟩ / rjbd.αhat ⟨r, hr⟩) * (1 + rjbd.theta r) := by
  rw [rjbd.theta_succ]; simp only [hr, ↓reduceDIte]

/-- Nonnegativity of `ReorthJBD.theta` at every step index `r`. -/
theorem theta_nonneg (rjbd : ReorthJBD A L qr τ k) (r : ℕ) : 0 ≤ rjbd.theta r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [rjbd.theta_succ]; by_cases hr : r < k
    · simp only [hr, ↓reduceDIte]
      exact mul_nonneg (div_nonneg (rjbd.βhat_nonneg _) (rjbd.αhat_pos _).le) (by linarith)
    · simp only [hr, ↓reduceDIte, le_rfl]

/-- Explicit sum-of-products formula for `ReorthJBD.theta`. -/
theorem theta_eq_sum_prod (rjbd : ReorthJBD A L qr τ k) {i : ℕ} (hi : i ≤ k) :
    rjbd.theta i = ∑ j : Fin i, ∏ s : Fin (j.1 + 1),
      rjbd.βhat ⟨i - 1 - s.1, by omega⟩ / rjbd.αhat ⟨i - 1 - s.1, by omega⟩ := by
  induction i with
  | zero => simp
  | succ r ih =>
    have hr : r < k := Nat.lt_of_succ_le hi
    rw [rjbd.theta_succ_of_lt hr, ih (Nat.le_of_succ_le hi), Fin.sum_univ_succ]
    have h0 : (∏ s : Fin ((0 : Fin (r + 1)).1 + 1),
        rjbd.βhat ⟨r + 1 - 1 - s.1, by omega⟩ / rjbd.αhat ⟨r + 1 - 1 - s.1, by omega⟩) =
        rjbd.βhat ⟨r, hr⟩ / rjbd.αhat ⟨r, hr⟩ := by
      change ∏ s : Fin 1, _ = _; rw [Fin.prod_univ_one]; rfl
    have hrest : (∑ j' : Fin r, ∏ s : Fin ((j'.succ).1 + 1),
        rjbd.βhat ⟨r + 1 - 1 - s.1, by omega⟩ / rjbd.αhat ⟨r + 1 - 1 - s.1, by omega⟩) =
        (rjbd.βhat ⟨r, hr⟩ / rjbd.αhat ⟨r, hr⟩) * ∑ j' : Fin r, ∏ s' : Fin (j'.1 + 1),
          rjbd.βhat ⟨r - 1 - s'.1, by omega⟩ / rjbd.αhat ⟨r - 1 - s'.1, by omega⟩ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
      change (∏ s : Fin ((j'.1 + 1) + 1), _) = _; rw [Fin.prod_univ_succ]; congr 1
      exact Finset.prod_congr rfl fun s' _ ↦ by
        rw [show (⟨r + 1 - 1 - (s'.succ).1, by omega⟩ : Fin k) = ⟨r - 1 - s'.1, by omega⟩ from
          Fin.ext (by dsimp; omega)]
    rw [h0, hrest]; ring

/-! ### 2. Inner Iteration Bounds and Adjacent Inner Products -/

private theorem topBlock_vtilde_eq (rjbd : ReorthJBD A L qr τ k) (i : Fin (k + 1)) :
    topBlock (rjbd.vtilde i) = qr.Q_A *ᵥ rjbd.v i := by
  rw [rjbd.vtilde_eq_Q_mulVec i, qr.Q_def, topBlock_stackRows_mulVec]
private theorem sign_botBlock_vtilde_eq (rjbd : ReorthJBD A L qr τ k) (i : Fin (k + 1)) :
    ((-1 : ℝ) ^ (i : ℕ)) • botBlock (rjbd.vtilde i) = qr.Q_L *ᵥ rjbd.vhat i := by
  rw [rjbd.vtilde_eq_Q_mulVec i, qr.Q_def, botBlock_stackRows_mulVec, rjbd.vhat_def i,
    Matrix.mulVec_smul]
private theorem v_eq_sign_vhat (rjbd : ReorthJBD A L qr τ k) (i : Fin (k + 1)) :
    rjbd.v i = ((-1 : ℝ) ^ (i : ℕ)) • rjbd.vhat i := by
  rw [rjbd.vhat_def i, smul_smul, ← pow_add, Even.neg_one_pow ⟨(i : ℕ), rfl⟩, one_smul]
private theorem abs_dotProduct_le_norm {d : ℕ} (x y : Fin d → ℝ) :
    |dotProduct x y| ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  rw [← inner_toLp_eq_dotProduct]; exact abs_real_inner_le_norm _ _
private theorem norm_v_castSucc_eq_one (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    ‖WithLp.toLp 2 (rjbd.v i.castSucc)‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [norm_toLp_sq_eq_dotProduct, rjbd.v_dot_self i, one_pow])
private theorem norm_vhat_castSucc_eq_one (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    ‖WithLp.toLp 2 (rjbd.vhat i.castSucc)‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [norm_toLp_sq_eq_dotProduct, rjbd.vhat_dot_self i, one_pow])
private theorem norm_vtilde_castSucc_sq_eq_one (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    ‖WithLp.toLp 2 (rjbd.vtilde i.castSucc)‖ ^ 2 = 1 := by
  rw [norm_toLp_sq_eq_dotProduct]
  simpa using (colsMatrix_isOrthonormalCols_iff _).mp rjbd.vtilde_prefix_ortho i i
private theorem dotProduct_add_smul_unit {d : ℕ} {x y : Fin d → ℝ} (hx : dotProduct x x = 1)
    (hy : dotProduct y y = 1) (a b : ℝ) :
    dotProduct (a • x + b • y) (a • x + b • y) = a ^ 2 + b ^ 2 + 2 * (a * b * dotProduct y x) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hx, hy,
    dotProduct_comm x y]; ring
private theorem step_u_pos_add (rjbd : ReorthJBD A L qr τ k) {i : Fin k} (hi : 0 < i.1) :
    rjbd.α i • rjbd.u i + rjbd.β ⟨i.1 - 1, by omega⟩ • rjbd.u ⟨i.1 - 1, by omega⟩ =
      topBlock (rjbd.vtilde i.castSucc) := by
  have hu := rjbd.step_u i; simp only [hi, ↓reduceDIte] at hu
  ext r; have hr := congrFun hu r; simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢; linarith
private theorem step_uhat_pos_add (rjbd : ReorthJBD A L qr τ k) {i : Fin k} (hi : 0 < i.1) :
    rjbd.αhat i • rjbd.uhat i + rjbd.βhat ⟨i.1 - 1, by omega⟩ • rjbd.uhat ⟨i.1 - 1, by omega⟩ =
      ((-1 : ℝ) ^ (i : ℕ)) • botBlock (rjbd.vtilde i.castSucc) := by
  have hu := rjbd.step_uhat i; simp only [hi, ↓reduceDIte] at hu
  ext r; have hr := congrFun hu r; simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢; linarith
private theorem eps_g_nonneg (rjbd : ReorthJBD A L qr τ k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) :
    0 ≤ (Matrix.stackRows A L).pinvL2CondNumber * τ /
      (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ) :=
  div_nonneg (mul_nonneg (Matrix.pinvL2CondNumber_nonneg _) rjbd.τ_nonneg) (sub_pos.mpr hκτ).le

/-- Reduced inner error bounds on `‖g_j‖` under `κ(C) τ < 1`. -/
theorem norm_g_le_of_cond_mul_lt_one (rjbd : ReorthJBD A L qr τ k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) (j : Fin k) :
    let κ := (Matrix.stackRows A L).pinvL2CondNumber
    ‖WithLp.toLp 2 (rjbd.g j)‖ ≤ κ * τ / (1 - κ * τ) ∧
      ‖WithLp.toLp 2 (rjbd.g j)‖ ≤ 3 * κ * τ + 2 * (κ * τ) ^ 2 / (1 - κ * τ) := by
  intro κ; set C := Matrix.stackRows A L; set b_vec := Fin.append (rjbd.u j) (0 : Fin p → ℝ)
  set b : EuclideanSpace ℝ (Fin (m + p)) := WithLp.toLp 2 b_vec
  set zbar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (rjbd.zbar j)
  have hb : ‖b‖ = 1 := by
    change ‖WithLp.toLp 2 b_vec‖ = 1; rw [norm_append_zero_bot, rjbd.u_norm j]
  have hgt : (WithLp.toLp 2 (rjbd.gtilde j) : EuclideanSpace ℝ (Fin (m + p))) =
      (C * C.pinv).toEuclideanLin b - C.toEuclideanLin zbar := by
    rw [rjbd.gtilde_def, rjbd.ztilde_def, Matrix.mulVec_mulVec]
    ext r; simp [b, b_vec, C, zbar, Matrix.toEuclideanLin]
  have hrb : (WithLp.toLp 2 (b_vec - C *ᵥ rjbd.zbar j) : EuclideanSpace ℝ (Fin (m + p))) =
      b - C.toEuclideanLin zbar := by ext r; simp [b, zbar, Matrix.toEuclideanLin]
  have hstop : ‖Cᵀ.toEuclideanLin (b - C.toEuclideanLin zbar)‖ ≤
      τ * Matrix.spectralNorm C * ‖b - C.toEuclideanLin zbar‖ := by
    have h0 : ‖Cᵀ.toEuclideanLin (WithLp.toLp 2 (b_vec - C *ᵥ rjbd.zbar j))‖ ≤
        τ * Matrix.spectralNorm C * ‖WithLp.toLp 2 (b_vec - C *ᵥ rjbd.zbar j)‖ :=
      rjbd.stop_criterion j
    rwa [hrb] at h0
  rw [rjbd.norm_g_eq_norm_gtilde j, hgt]
  have h1 := (Matrix.norm_rangeProj_sub_le_of_lsqr_stop C b zbar rjbd.τ_nonneg hκτ hstop).2
  have h2 := Matrix.norm_rangeProj_sub_le_three_mul C b zbar rjbd.τ_nonneg hκτ hstop
  rw [hb, mul_one] at h1 h2; exact ⟨h1, h2⟩

/-- Initial diagonal bound `\alpha_1 = \|\tilde{v}_1(1:m)\| \leq 1`. -/
theorem alpha_zero_le_one (rjbd : ReorthJBD A L qr τ k) (hk : 0 < k) : rjbd.α ⟨0, hk⟩ ≤ 1 := by
  let i₀ : Fin k := ⟨0, hk⟩; have hstep := rjbd.step_u i₀
  simp only [show ¬ (0 < i₀.1) by simp [i₀], ↓reduceDIte, sub_zero] at hstep
  have hnorm := congrArg (fun w ↦ ‖WithLp.toLp 2 w‖) hstep
  have hlhs : ‖WithLp.toLp 2 (rjbd.α i₀ • rjbd.u i₀)‖ = rjbd.α i₀ := by
    change ‖rjbd.α i₀ • (WithLp.toLp 2 (rjbd.u i₀) : EuclideanSpace ℝ (Fin m))‖ = rjbd.α i₀
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rjbd.α_nonneg i₀), rjbd.u_norm i₀, mul_one]
  rw [hlhs] at hnorm; rw [hnorm, show i₀.castSucc = 0 from rfl]
  exact (norm_topBlock_le (rjbd.vtilde 0)).trans rjbd.vtilde_zero_norm.le

/-- Adjacent inner-product identity `\alpha_i (u_{i-1}ᵀ u_i) = v_iᵀ g_{i-1}`. -/
theorem alpha_mul_u_prev_dot_u (rjbd : ReorthJBD A L qr τ k) {i : Fin k} (hi : 0 < i.1) :
    rjbd.α i * dotProduct (rjbd.u ⟨i.1 - 1, by omega⟩) (rjbd.u i) =
      dotProduct (rjbd.v i.castSucc) (rjbd.g ⟨i.1 - 1, by omega⟩) := by
  let i' : Fin k := ⟨i.1 - 1, by omega⟩
  have hstep : rjbd.α i • rjbd.u i = qr.Q_A *ᵥ rjbd.v i.castSucc - rjbd.β i' • rjbd.u i' := by
    have hu := rjbd.step_u i; simp only [hi, ↓reduceDIte] at hu; rw [hu, rjbd.topBlock_vtilde_eq]
  have hQA_adj : dotProduct (rjbd.u i') (qr.Q_A *ᵥ rjbd.v i.castSucc) =
      dotProduct (rjbd.v i.castSucc) (qr.Q_Aᵀ *ᵥ rjbd.u i') := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hsucc : i'.succ = i.castSucc := Fin.ext (by dsimp [i']; omega)
  have hne : i ≠ i' := fun h ↦ by have := congrArg Fin.val h; dsimp [i'] at this; omega
  have hsum0 : dotProduct (rjbd.v i.castSucc)
      (∑ j : Fin k, rjbd.D j i' • rjbd.v j.castSucc) = 0 := by
    rw [dotProduct_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_; by_cases hji : j = i
    · subst hji; have hlt : i' < j := Fin.lt_def.mpr (by dsimp [i']; omega)
      rw [rjbd.D_upperTriangular hlt, zero_smul, dotProduct_zero]
    · rw [dotProduct_smul, smul_eq_mul, rjbd.v_dot_of_ne (Ne.symm hji), mul_zero]
  calc rjbd.α i * dotProduct (rjbd.u i') (rjbd.u i)
      = dotProduct (rjbd.u i') (rjbd.α i • rjbd.u i) := by rw [dotProduct_smul, smul_eq_mul]
    _ = dotProduct (rjbd.v i.castSucc) (qr.Q_Aᵀ *ᵥ rjbd.u i') - rjbd.β i' := by
        rw [hstep, dotProduct_sub, dotProduct_smul, smul_eq_mul, rjbd.u_dot_self i', mul_one,
          hQA_adj]
    _ = dotProduct (rjbd.v i.castSucc) (rjbd.g i') := by
        rw [rjbd.eq_3_15 i', dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_smul,
          dotProduct_smul, smul_eq_mul, smul_eq_mul, rjbd.v_dot_of_ne hne, mul_zero, hsucc,
          rjbd.v_dot_self i, mul_one, hsum0]; ring

/-- Unconditional Euclidean bound `(\alpha_i^2 + \beta_{i-1}^2)^{1/2} \leq 1 + 2 \|g_{i-1}\|`. -/
theorem sqrt_alpha_sq_add_beta_sq_le (rjbd : ReorthJBD A L qr τ k) {i : Fin k} (hi : 0 < i.1) :
    Real.sqrt (rjbd.α i ^ 2 + rjbd.β ⟨i.1 - 1, by omega⟩ ^ 2) ≤
      1 + 2 * ‖WithLp.toLp 2 (rjbd.g ⟨i.1 - 1, by omega⟩)‖ := by
  let i' : Fin k := ⟨i.1 - 1, by omega⟩
  set S := Real.sqrt (rjbd.α i ^ 2 + rjbd.β i' ^ 2); set G := ‖WithLp.toLp 2 (rjbd.g i')‖
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _; have hG0 : 0 ≤ G := norm_nonneg _
  have hS_sq : S ^ 2 = rjbd.α i ^ 2 + rjbd.β i' ^ 2 := Real.sq_sqrt (by positivity)
  have hβ_le_S : rjbd.β i' ≤ S := (Real.sqrt_sq (rjbd.β_nonneg i')).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  have htop_le : dotProduct (topBlock (rjbd.vtilde i.castSucc))
      (topBlock (rjbd.vtilde i.castSucc)) ≤ 1 := by
    rw [← norm_toLp_sq_eq_dotProduct, ← rjbd.norm_vtilde_castSucc_sq_eq_one i]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_topBlock_le _) 2
  have hexp := dotProduct_add_smul_unit (rjbd.u_dot_self i) (rjbd.u_dot_self i')
    (rjbd.α i) (rjbd.β i')
  rw [rjbd.step_u_pos_add hi] at hexp
  have hab : rjbd.α i * rjbd.β i' * dotProduct (rjbd.u i') (rjbd.u i) =
      rjbd.β i' * dotProduct (rjbd.v i.castSucc) (rjbd.g i') := by
    rw [mul_right_comm, rjbd.alpha_mul_u_prev_dot_u hi, mul_comm]
  have hneg_dot : -dotProduct (rjbd.v i.castSucc) (rjbd.g i') ≤ G := (neg_le_abs _).trans (by
    have h := abs_dotProduct_le_norm (rjbd.v i.castSucc) (rjbd.g i')
    rwa [rjbd.norm_v_castSucc_eq_one i, one_mul] at h)
  have h1 : S ^ 2 + 2 * (rjbd.β i' * dotProduct (rjbd.v i.castSucc) (rjbd.g i')) ≤ 1 := by
    linarith [htop_le, hexp, hS_sq, hab]
  have h2 : rjbd.β i' * (-dotProduct (rjbd.v i.castSucc) (rjbd.g i')) ≤ S * G :=
    (mul_le_mul_of_nonneg_left hneg_dot (rjbd.β_nonneg i')).trans
      (mul_le_mul_of_nonneg_right hβ_le_S hG0)
  nlinarith

/-- Individual bound `α_i ≤ 1 + 2 ‖g_{i-1}‖` for `0 < i.1`. -/
theorem alpha_le_one_add_two_norm_g (rjbd : ReorthJBD A L qr τ k) {i : Fin k} (hi : 0 < i.1) :
    rjbd.α i ≤ 1 + 2 * ‖WithLp.toLp 2 (rjbd.g ⟨i.1 - 1, by omega⟩)‖ :=
  (Real.sqrt_sq (rjbd.α_nonneg i)).symm.le.trans <|
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans
      (rjbd.sqrt_alpha_sq_add_beta_sq_le hi)

/-- Individual bound `β_{i-1} ≤ 1 + 2 ‖g_{i-1}‖` for `0 < i.1`. -/
theorem beta_prev_le_one_add_two_norm_g (rjbd : ReorthJBD A L qr τ k) {i : Fin k} (hi : 0 < i.1) :
    rjbd.β ⟨i.1 - 1, by omega⟩ ≤ 1 + 2 * ‖WithLp.toLp 2 (rjbd.g ⟨i.1 - 1, by omega⟩)‖ :=
  (Real.sqrt_sq (rjbd.β_nonneg _)).symm.le.trans <|
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans
      (rjbd.sqrt_alpha_sq_add_beta_sq_le hi)

/-! ### 3. Prefix Expansion of `\hat{\beta}_i Q_Lᵀ \hat{u}_i` -/

private theorem sum_fin_le_eq {M : Type*} [AddCommMonoid M] {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    (g : ∀ t, t < r₂ → M) (hg : ∀ t (ht : t < r₂), r₁ ≤ t → g t ht = 0) :
    (∑ j : Fin r₁, g j.1 (Nat.lt_of_lt_of_le j.2 h)) = ∑ j : Fin r₂, g j.1 j.2 := by
  induction h with
  | refl => rfl
  | @step m hm ih =>
    rw [ih (fun t ht ↦ g t (Nat.lt_succ_of_lt ht)) (fun t ht h1 ↦ hg t _ h1), Fin.sum_univ_castSucc]
    simp [hg m (Nat.lt_succ_self m) hm]
private def InVhatPrefix (rjbd : ReorthJBD A L qr τ k) (r : ℕ) (hr : r ≤ k) (w : Fin n → ℝ) :
    Prop := ∃ d : Fin r → ℝ, w = colsMatrix (fun j : Fin r ↦ rjbd.vhat ⟨j.1, by omega⟩) *ᵥ d
private theorem inVhatPrefix_zero (rjbd : ReorthJBD A L qr τ k) {r : ℕ} (hr : r ≤ k) :
    rjbd.InVhatPrefix r hr 0 := ⟨0, (Matrix.mulVec_zero _).symm⟩
private theorem inVhatPrefix_add {rjbd : ReorthJBD A L qr τ k} {r : ℕ} {hr : r ≤ k}
    {w₁ w₂ : Fin n → ℝ} (h₁ : rjbd.InVhatPrefix r hr w₁) (h₂ : rjbd.InVhatPrefix r hr w₂) :
    rjbd.InVhatPrefix r hr (w₁ + w₂) := by
  rcases h₁ with ⟨d₁, rfl⟩; rcases h₂ with ⟨d₂, rfl⟩
  exact ⟨d₁ + d₂, (Matrix.mulVec_add _ _ _).symm⟩
private theorem inVhatPrefix_sub {rjbd : ReorthJBD A L qr τ k} {r : ℕ} {hr : r ≤ k}
    {w₁ w₂ : Fin n → ℝ} (h₁ : rjbd.InVhatPrefix r hr w₁) (h₂ : rjbd.InVhatPrefix r hr w₂) :
    rjbd.InVhatPrefix r hr (w₁ - w₂) := by
  rcases h₁ with ⟨d₁, rfl⟩; rcases h₂ with ⟨d₂, rfl⟩
  exact ⟨d₁ - d₂, (Matrix.mulVec_sub _ _ _).symm⟩
private theorem inVhatPrefix_smul {rjbd : ReorthJBD A L qr τ k} {r : ℕ} {hr : r ≤ k} (c : ℝ)
    {w : Fin n → ℝ} (hw : rjbd.InVhatPrefix r hr w) : rjbd.InVhatPrefix r hr (c • w) := by
  rcases hw with ⟨d, rfl⟩; exact ⟨c • d, (Matrix.mulVec_smul _ c d).symm⟩
private theorem inVhatPrefix_mono {rjbd : ReorthJBD A L qr τ k} {r₁ r₂ : ℕ} {hr₁ : r₁ ≤ k}
    {hr₂ : r₂ ≤ k} (h12 : r₁ ≤ r₂) {w : Fin n → ℝ} (hw : rjbd.InVhatPrefix r₁ hr₁ w) :
    rjbd.InVhatPrefix r₂ hr₂ w := by
  rcases hw with ⟨d, rfl⟩; refine ⟨fun j ↦ if hj : j.1 < r₁ then d ⟨j.1, hj⟩ else 0, ?_⟩
  rw [colsMatrix_mulVec, colsMatrix_mulVec, ← sum_fin_le_eq h12
    (fun t ht ↦ (if hj : t < r₁ then d ⟨t, hj⟩ else 0) • rjbd.vhat ⟨t, by omega⟩)
    (fun t _ ht1 ↦ by simp [not_lt.mpr ht1])]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
private theorem inVhatPrefix_vhat (rjbd : ReorthJBD A L qr τ k) {r : ℕ} (hr : r ≤ k)
    (t : Fin (k + 1)) (ht : t.1 < r) : rjbd.InVhatPrefix r hr (rjbd.vhat t) :=
  ⟨Pi.single ⟨t.1, ht⟩ 1, by rw [colsMatrix_mulVec_single]⟩
private theorem inVhatPrefix_v (rjbd : ReorthJBD A L qr τ k) {r : ℕ} (hr : r ≤ k)
    (t : Fin (k + 1)) (ht : t.1 < r) : rjbd.InVhatPrefix r hr (rjbd.v t) := by
  rw [rjbd.v_eq_sign_vhat t]; exact inVhatPrefix_smul _ (rjbd.inVhatPrefix_vhat hr t ht)
private theorem inVhatPrefix_sum_D (rjbd : ReorthJBD A L qr τ k) {r : ℕ} (hr : r ≤ k)
    (l : Fin k) (hl : l.1 < r) :
    rjbd.InVhatPrefix r hr (∑ j : Fin k, rjbd.D j l • rjbd.v j.castSucc) := by
  refine Finset.sum_induction _ (fun w ↦ rjbd.InVhatPrefix r hr w) (fun _ _ ↦ inVhatPrefix_add)
    (rjbd.inVhatPrefix_zero hr) fun j _ ↦ ?_
  by_cases hjl : j.1 ≤ l.1
  · exact inVhatPrefix_smul _ (rjbd.inVhatPrefix_v hr j.castSucc (by simp; omega))
  · have hlt : l < j := Fin.lt_def.mpr (by omega)
    rw [rjbd.D_upperTriangular hlt, zero_smul]; exact rjbd.inVhatPrefix_zero hr
private theorem QL_transpose_QL_mulVec (qr : CompactQR A L) (w : Fin n → ℝ) :
    qr.Q_Lᵀ *ᵥ (qr.Q_L *ᵥ w) = w - qr.Q_Aᵀ *ᵥ (qr.Q_A *ᵥ w) := by
  rw [Matrix.mulVec_mulVec, eq_sub_of_add_eq' qr.gram_Q, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec]
private theorem alpha_hat_QL_uhat_step (rjbd : ReorthJBD A L qr τ k) (i : Fin k)
    {prev_u : Fin m → ℝ} {prev_uhat : Fin p → ℝ}
    (hu_p : prev_u = if hi : 0 < i.1 then rjbd.β ⟨i.1 - 1, by omega⟩ • rjbd.u ⟨i.1 - 1, by omega⟩
      else 0)
    (huhat_p : prev_uhat = if hi : 0 < i.1 then
      rjbd.βhat ⟨i.1 - 1, by omega⟩ • rjbd.uhat ⟨i.1 - 1, by omega⟩ else 0) :
    let σ : ℝ := -((-1 : ℝ) ^ (i : ℕ))
    rjbd.αhat i • (qr.Q_Lᵀ *ᵥ rjbd.uhat i) = (rjbd.αhat i * rjbd.βhat i) • rjbd.vhat i.succ +
      (rjbd.vhat i.castSucc + (σ * rjbd.α i) • (rjbd.α i • rjbd.v i.castSucc +
        ∑ j : Fin k, rjbd.D j i • rjbd.v j.castSucc)) +
      (σ • (rjbd.α i • rjbd.g i + qr.Q_Aᵀ *ᵥ prev_u) - qr.Q_Lᵀ *ᵥ prev_uhat) := by
  intro σ
  have huhat : rjbd.αhat i • rjbd.uhat i = qr.Q_L *ᵥ rjbd.vhat i.castSucc - prev_uhat := by
    rw [rjbd.step_uhat i, ← rjbd.sign_botBlock_vtilde_eq i.castSucc, ← huhat_p]; rfl
  have hu : -(qr.Q_A *ᵥ rjbd.vhat i.castSucc) = σ • (rjbd.α i • rjbd.u i + prev_u) := by
    have h := rjbd.step_u i; rw [← hu_p] at h
    have hsum : rjbd.α i • rjbd.u i + prev_u = qr.Q_A *ᵥ rjbd.v i.castSucc := by
      rw [← rjbd.topBlock_vtilde_eq i.castSucc]; ext r; have hr := congrFun h r
      simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢; linarith
    rw [rjbd.vhat_def i.castSucc, show (i.castSucc : ℕ) = (i : ℕ) from rfl,
      Matrix.mulVec_smul, ← neg_smul, ← hsum]
  have hβv : σ • (rjbd.α i • (rjbd.β i • rjbd.v i.succ)) =
      (rjbd.αhat i * rjbd.βhat i) • rjbd.vhat i.succ := by
    have hσ_v : σ • rjbd.v i.succ = rjbd.vhat i.succ := by
      rw [rjbd.vhat_def i.succ, show (i.succ : ℕ) = (i : ℕ) + 1 from rfl]
      congr 1; dsimp [σ]; rw [pow_succ]; ring
    rw [smul_smul (rjbd.α i), ← rjbd.couple_ab i, smul_comm σ, hσ_v]
  have hQA : -(qr.Q_Aᵀ *ᵥ (qr.Q_A *ᵥ rjbd.vhat i.castSucc)) =
      σ • (rjbd.α i • (qr.Q_Aᵀ *ᵥ rjbd.u i) + qr.Q_Aᵀ *ᵥ prev_u) := by
    rw [← Matrix.mulVec_neg, hu, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hQL : rjbd.αhat i • (qr.Q_Lᵀ *ᵥ rjbd.uhat i) = rjbd.vhat i.castSucc +
      σ • (rjbd.α i • (qr.Q_Aᵀ *ᵥ rjbd.u i) + qr.Q_Aᵀ *ᵥ prev_u) - qr.Q_Lᵀ *ᵥ prev_uhat := by
    rw [← Matrix.mulVec_smul, huhat, Matrix.mulVec_sub, QL_transpose_QL_mulVec]
    ext r; have hr := congrFun hQA r; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hr ⊢
    linarith
  rw [hQL, rjbd.eq_3_15 i]; ext r; have hr := congrFun hβv r
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢; linarith
private theorem scale_alpha_hat_step (rjbd : ReorthJBD A L qr τ k) (i : Fin k)
    {w rem : Fin n → ℝ} {B : ℝ}
    (hmid : rjbd.αhat i • (qr.Q_Lᵀ *ᵥ rjbd.uhat i) =
      (rjbd.αhat i * rjbd.βhat i) • rjbd.vhat i.succ + w + rem)
    (hspan : rjbd.InVhatPrefix (i.1 + 1) i.2 w)
    (hrem : (rjbd.βhat i / rjbd.αhat i) * ‖WithLp.toLp 2 rem‖ ≤ B) :
    ∃ (d : Fin (i.1 + 1) → ℝ) (q : Fin n → ℝ),
      rjbd.βhat i • (qr.Q_Lᵀ *ᵥ rjbd.uhat i) = rjbd.βhat i ^ 2 • rjbd.vhat i.succ +
        colsMatrix (fun j : Fin (i.1 + 1) ↦ rjbd.vhat ⟨j.1, by omega⟩) *ᵥ d + q ∧
      ‖WithLp.toLp 2 q‖ ≤ B := by
  have hα : rjbd.αhat i ≠ 0 := (rjbd.αhat_pos i).ne'
  let ratio := rjbd.βhat i / rjbd.αhat i; obtain ⟨d, hd⟩ := inVhatPrefix_smul ratio hspan
  refine ⟨d, ratio • rem, ?_, ?_⟩
  · have hscale := congrArg (ratio • ·) hmid
    have h1 : ratio • ((rjbd.αhat i * rjbd.βhat i) • rjbd.vhat i.succ) =
        rjbd.βhat i ^ 2 • rjbd.vhat i.succ := by
      rw [smul_smul]; congr 1; dsimp [ratio]; field_simp [hα]
    rw [smul_smul, div_mul_cancel₀ _ hα, smul_add, smul_add, h1, hd] at hscale; exact hscale
  · change ‖ratio • (WithLp.toLp 2 rem : EuclideanSpace ℝ (Fin n))‖ ≤ B
    rwa [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (rjbd.βhat_nonneg i) (rjbd.αhat_pos i).le)]

/-- Prefix expansion of `\hat{\beta}_i Q_Lᵀ \hat{u}_i`. -/
theorem lem4_5 (rjbd : ReorthJBD A L qr τ k) {ε_g : ℝ} (hε : 0 ≤ ε_g)
    (hg : ∀ j : Fin k, ‖WithLp.toLp 2 (rjbd.g j)‖ ≤ ε_g) (i : Fin k) :
    ∃ (d : Fin (i.1 + 1) → ℝ) (q : Fin n → ℝ),
      rjbd.βhat i • (qr.Q_Lᵀ *ᵥ rjbd.uhat i) = rjbd.βhat i ^ 2 • rjbd.vhat i.succ +
        colsMatrix (fun j : Fin (i.1 + 1) ↦ rjbd.vhat ⟨j.1, by omega⟩) *ᵥ d + q ∧
      ‖WithLp.toLp 2 q‖ ≤ Real.sqrt 2 * (1 + 2 * ε_g) * rjbd.theta (i.1 + 1) * ε_g := by
  rcases i with ⟨idx, hidx⟩; induction idx with
  | zero =>
    let i₀ : Fin k := ⟨0, hidx⟩
    have hmid := rjbd.alpha_hat_QL_uhat_step i₀ (prev_u := 0) (prev_uhat := 0)
      (by simp [i₀]) (by simp [i₀])
    dsimp only at hmid; rw [show (i₀ : ℕ) = 0 from rfl, pow_zero, Matrix.mulVec_zero,
      Matrix.mulVec_zero, add_zero, sub_zero] at hmid
    refine rjbd.scale_alpha_hat_step i₀ hmid
      (inVhatPrefix_add (rjbd.inVhatPrefix_vhat hidx i₀.castSucc (by simp [i₀]))
        (inVhatPrefix_smul _ (inVhatPrefix_add
          (inVhatPrefix_smul _ (rjbd.inVhatPrefix_v hidx i₀.castSucc (by simp [i₀])))
          (rjbd.inVhatPrefix_sum_D hidx i₀ (by simp [i₀]))))) ?_
    have hr0 : 0 ≤ rjbd.βhat i₀ / rjbd.αhat i₀ :=
      div_nonneg (rjbd.βhat_nonneg i₀) (rjbd.αhat_pos i₀).le
    have hrem : ‖WithLp.toLp 2 ((-1 : ℝ) • (rjbd.α i₀ • rjbd.g i₀))‖ ≤ ε_g := by
      change ‖(-1 : ℝ) • (rjbd.α i₀ • (WithLp.toLp 2 (rjbd.g i₀) : EuclideanSpace ℝ (Fin n)))‖ ≤ _
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_one, one_mul,
        abs_of_nonneg (rjbd.α_nonneg i₀)]
      simpa only [one_mul] using
        mul_le_mul (rjbd.alpha_zero_le_one hidx) (hg i₀) (norm_nonneg _) zero_le_one
    have hθ1 : rjbd.theta 1 = rjbd.βhat i₀ / rjbd.αhat i₀ := by
      rw [rjbd.theta_succ_of_lt hidx, rjbd.theta_zero, add_zero, mul_one]
    have hs2 : 1 ≤ Real.sqrt 2 * (1 + 2 * ε_g) := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
      nlinarith
    calc (rjbd.βhat i₀ / rjbd.αhat i₀) * ‖WithLp.toLp 2 ((-1 : ℝ) • (rjbd.α i₀ • rjbd.g i₀))‖
        ≤ rjbd.theta 1 * ε_g := by rw [hθ1]; exact mul_le_mul_of_nonneg_left hrem hr0
      _ ≤ Real.sqrt 2 * (1 + 2 * ε_g) * rjbd.theta 1 * ε_g := by
          rw [mul_assoc (Real.sqrt 2 * (1 + 2 * ε_g))]
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hs2 (mul_nonneg (rjbd.theta_nonneg 1) hε)
  | succ m' ih =>
    let im1 : Fin k := ⟨m' + 1, hidx⟩; let im : Fin k := ⟨m', Nat.lt_of_succ_lt hidx⟩
    obtain ⟨d', q', ih_eq, ih_norm⟩ := ih (Nat.lt_of_succ_lt hidx)
    have him1_pos : 0 < im1.1 := Nat.succ_pos m'; let σ : ℝ := -((-1 : ℝ) ^ (m' + 1))
    have hbase := rjbd.alpha_hat_QL_uhat_step im1 (prev_u := rjbd.β im • rjbd.u im)
      (prev_uhat := rjbd.βhat im • rjbd.uhat im) (by simp [im1, im]) (by simp [im1, im])
    dsimp only at hbase
    let w_rem : Fin n → ℝ := rjbd.vhat im1.castSucc +
      (σ * rjbd.α im1) • (rjbd.α im1 • rjbd.v im1.castSucc +
        ∑ j : Fin k, rjbd.D j im1 • rjbd.v j.castSucc) +
      (σ * rjbd.β im) • (rjbd.α im • rjbd.v im.castSucc + rjbd.β im • rjbd.v im.succ +
        ∑ j : Fin k, rjbd.D j im • rjbd.v j.castSucc) -
      (rjbd.βhat im ^ 2 • rjbd.vhat im.succ +
        colsMatrix (fun j : Fin (m' + 1) ↦ rjbd.vhat ⟨j.1, by omega⟩) *ᵥ d')
    have hmid1 : rjbd.αhat im1 • (qr.Q_Lᵀ *ᵥ rjbd.uhat im1) =
        (rjbd.αhat im1 * rjbd.βhat im1) • rjbd.vhat im1.succ + w_rem +
          (σ • (rjbd.α im1 • rjbd.g im1 + rjbd.β im • rjbd.g im) - q') := by
      rw [show (im1 : ℕ) = m' + 1 from rfl, Matrix.mulVec_smul, Matrix.mulVec_smul,
        rjbd.eq_3_15 im, ih_eq] at hbase
      ext r; have hr := congrFun hbase r; dsimp only [w_rem, σ] at hr ⊢
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢; linarith
    refine rjbd.scale_alpha_hat_step im1 hmid1
      (inVhatPrefix_sub (inVhatPrefix_add
        (inVhatPrefix_add (rjbd.inVhatPrefix_vhat hidx im1.castSucc (by simp [im1]))
          (inVhatPrefix_smul _ (inVhatPrefix_add
            (inVhatPrefix_smul _ (rjbd.inVhatPrefix_v hidx im1.castSucc (by simp [im1])))
            (rjbd.inVhatPrefix_sum_D hidx im1 (by dsimp [im1]; omega)))))
        (inVhatPrefix_smul _ (inVhatPrefix_add (inVhatPrefix_add
          (inVhatPrefix_smul _ (rjbd.inVhatPrefix_v hidx im.castSucc (by simp [im])))
          (inVhatPrefix_smul _ (rjbd.inVhatPrefix_v hidx im.succ (by simp [im]))))
          (rjbd.inVhatPrefix_sum_D hidx im (by dsimp [im]; omega)))))
        (inVhatPrefix_add (inVhatPrefix_smul _ (rjbd.inVhatPrefix_vhat hidx im.succ (by simp [im])))
          (inVhatPrefix_mono (hr₁ := hidx.le) (Nat.le_succ (m' + 1)) ⟨d', rfl⟩))) ?_
    have hab_sum_le : rjbd.α im1 + rjbd.β im ≤ Real.sqrt 2 * (1 + 2 * ε_g) := by
      have hsqrt_le : Real.sqrt (rjbd.α im1 ^ 2 + rjbd.β im ^ 2) ≤ 1 + 2 * ε_g := by
        have h1 := rjbd.sqrt_alpha_sq_add_beta_sq_le him1_pos
        rw [show (⟨im1.1 - 1, by omega⟩ : Fin k) = im from Fin.ext rfl] at h1
        exact h1.trans (by linarith [hg im])
      refine ((sq_le_sq₀ (add_nonneg (rjbd.α_nonneg im1) (rjbd.β_nonneg im))
        (by positivity)).mp ?_).trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg 2))
      rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (rjbd.α im1 - rjbd.β im)]
    let g1 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (rjbd.g im1)
    let g0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (rjbd.g im)
    have hg_comb : ‖σ • (rjbd.α im1 • g1 + rjbd.β im • g0)‖ ≤
        Real.sqrt 2 * (1 + 2 * ε_g) * ε_g := by
      have hσ : |σ| = 1 := by dsimp [σ]; rw [abs_neg, abs_pow, abs_neg, abs_one, one_pow]
      rw [norm_smul, Real.norm_eq_abs, hσ, one_mul]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (rjbd.α_nonneg im1), abs_of_nonneg (rjbd.β_nonneg im)]
      exact (show rjbd.α im1 * ‖g1‖ + rjbd.β im * ‖g0‖ ≤ (rjbd.α im1 + rjbd.β im) * ε_g by
        nlinarith [hg im1, hg im, rjbd.α_nonneg im1, rjbd.β_nonneg im]).trans
        (mul_le_mul_of_nonneg_right hab_sum_le hε)
    have hrem_le : ‖WithLp.toLp 2 (σ • (rjbd.α im1 • rjbd.g im1 + rjbd.β im • rjbd.g im) - q')‖ ≤
        Real.sqrt 2 * (1 + 2 * ε_g) * (1 + rjbd.theta (m' + 1)) * ε_g :=
      ((norm_sub_le (σ • (rjbd.α im1 • g1 + rjbd.β im • g0)) (WithLp.toLp 2 q')).trans
        (add_le_add hg_comb ih_norm)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hrem_le
      (div_nonneg (rjbd.βhat_nonneg im1) (rjbd.αhat_pos im1).le)).trans_eq
      (by rw [rjbd.theta_succ_of_lt hidx]; ring)

/-- Explicit `κ(C) τ < 1` specialization of `ReorthJBD.lem4_5`. -/
theorem lem4_5_of_cond_mul_lt_one (rjbd : ReorthJBD A L qr τ k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) (i : Fin k) :
    let κ := (Matrix.stackRows A L).pinvL2CondNumber; let ε_g := κ * τ / (1 - κ * τ)
    ∃ (d : Fin (i.1 + 1) → ℝ) (q : Fin n → ℝ),
      rjbd.βhat i • (qr.Q_Lᵀ *ᵥ rjbd.uhat i) = rjbd.βhat i ^ 2 • rjbd.vhat i.succ +
        colsMatrix (fun j : Fin (i.1 + 1) ↦ rjbd.vhat ⟨j.1, by omega⟩) *ᵥ d + q ∧
      ‖WithLp.toLp 2 q‖ ≤ Real.sqrt 2 * (1 + 2 * ε_g) * rjbd.theta (i.1 + 1) * ε_g :=
  rjbd.lem4_5 (rjbd.eps_g_nonneg hκτ) (fun j ↦ (rjbd.norm_g_le_of_cond_mul_lt_one hκτ j).1) i

/-! ### 4. Joint Bidiagonal Gram Perturbation `H_k` -/

/-- Joint bidiagonal Gram perturbation `H_k = B_kᵀ B_k + \bar{B}_kᵀ \bar{B}_k - I_k`. -/
def H (rjbd : ReorthJBD A L qr τ k) : Matrix (Fin k) (Fin k) ℝ :=
  rjbd.Bᵀ * rjbd.B + rjbd.Bbarᵀ * rjbd.Bbar - 1

/-- Definitional expansion of `ReorthJBD.H`. -/
theorem H_def (rjbd : ReorthJBD A L qr τ k) :
    rjbd.H = rjbd.Bᵀ * rjbd.B + rjbd.Bbarᵀ * rjbd.Bbar - 1 := by rfl

/-- Perturbed Pythagorean identity `B_kᵀ B_k + \bar{B}_kᵀ \bar{B}_k = I_k + H_k`. -/
theorem eq_3_18 (rjbd : ReorthJBD A L qr τ k) :
    rjbd.Bᵀ * rjbd.B + rjbd.Bbarᵀ * rjbd.Bbar = 1 + rjbd.H := by rw [rjbd.H_def]; abel

/-- Every off-diagonal entry of `ReorthJBD.H` vanishes. -/
theorem H_offDiag_eq_zero (rjbd : ReorthJBD A L qr τ k) {i j : Fin k} (hij : i ≠ j) :
    rjbd.H i j = 0 := by
  rw [rjbd.H_def, Matrix.sub_apply, rjbd.B_def, rjbd.Bbar_def, rjbd.Bhat_def,
    upperBidiag_gram_offDiag_cancel rjbd.α rjbd.β rjbd.αhat rjbd.βhat rjbd.couple_ab hij,
    Matrix.one_apply_ne hij, sub_zero]

/-- `ReorthJBD.H` is a diagonal matrix. -/
theorem H_eq_diagonal (rjbd : ReorthJBD A L qr τ k) :
    rjbd.H = Matrix.diagonal fun i ↦ rjbd.H i i := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · rw [rjbd.H_offDiag_eq_zero hij, Matrix.diagonal_apply_ne _ hij]

/-- Symmetry of `ReorthJBD.H`. -/
theorem H_isSymm (rjbd : ReorthJBD A L qr τ k) : rjbd.H.IsSymm :=
  rjbd.H_eq_diagonal ▸ Matrix.isSymm_diagonal _

/-- Upper triangularity of `ReorthJBD.H`. -/
theorem H_isUpperTriangular (rjbd : ReorthJBD A L qr τ k) : rjbd.H.IsUpperTriangular :=
  rjbd.H_eq_diagonal ▸ Matrix.blockTriangular_diagonal _

private theorem upperBidiagOf_transpose_mul_self_diag {k : ℕ} (a b : Fin k → ℝ) (i : Fin k) :
    ((upperBidiagOf a b)ᵀ * upperBidiagOf a b) i i =
      a i ^ 2 + if hi : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ ^ 2 else 0 := by
  let b' : Fin (k - 1) → ℝ := fun t ↦ b ⟨t.1, by omega⟩; rw [Matrix.mul_apply]
  by_cases hi : 0 < i.1
  · let i' : Fin k := ⟨i.1 - 1, by omega⟩
    have hne : i' ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i'] at this; omega
    rw [Finset.sum_eq_add i' i hne (fun r _ ⟨hr1, hr2⟩ ↦ by
      rw [upperBidiagOf_def, Matrix.upperBidiag_apply_of_ne a b'
        ⟨fun h ↦ hr2 (Fin.ext h.symm), fun h ↦ hr1 (Fin.ext (by dsimp [i']; omega))⟩, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i') h) (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp only [hi, ↓reduceDIte, Matrix.transpose_apply, upperBidiagOf_def,
      Matrix.upperBidiag_apply_self]
    rw [Matrix.upperBidiag_apply_of_eq_add_one a b' (by dsimp [i']; omega)]; dsimp [b', i']; ring
  · simp only [hi, ↓reduceDIte, add_zero]
    rw [Finset.sum_eq_single i (fun r _ hr ↦ by
      rw [upperBidiagOf_def, Matrix.upperBidiag_apply_of_ne a b'
        ⟨fun h ↦ hr (Fin.ext h.symm), fun h ↦ hi (by omega)⟩, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp only [Matrix.transpose_apply, upperBidiagOf_def, Matrix.upperBidiag_apply_self, sq]
private theorem H_diag_eq (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    rjbd.H i i = rjbd.α i ^ 2 + (if hi : 0 < i.1 then rjbd.β ⟨i.1 - 1, by omega⟩ ^ 2 else 0) +
      (rjbd.αhat i ^ 2 + (if hi : 0 < i.1 then rjbd.βhat ⟨i.1 - 1, by omega⟩ ^ 2 else 0)) - 1 := by
  have hBbar_diag : (rjbd.Bbarᵀ * rjbd.Bbar) i i = (rjbd.Bhatᵀ * rjbd.Bhat) i i := by
    have hmul : rjbd.Bbarᵀ * rjbd.Bbar =
        Matrix.gkSignMatrix k ℝ * (rjbd.Bhatᵀ * rjbd.Bhat) * Matrix.gkSignMatrix k ℝ := by
      rw [rjbd.Bbar_def, Matrix.transpose_mul, Matrix.gkSignMatrix_transpose]
      simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.gkSignMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hsq : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
      rw [← pow_add, Even.neg_one_pow ⟨(i : ℕ), rfl⟩]
    linear_combination (rjbd.Bhatᵀ * rjbd.Bhat) i i * hsq
  rw [rjbd.H_def, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, hBbar_diag,
    rjbd.B_def, rjbd.Bhat_def, upperBidiagOf_transpose_mul_self_diag,
    upperBidiagOf_transpose_mul_self_diag]

/-- Exact vanishing `(H_k)_{1,1} = 0` of the leading diagonal entry. -/
theorem H_zero_zero (rjbd : ReorthJBD A L qr τ k) (hk : 0 < k) : rjbd.H ⟨0, hk⟩ ⟨0, hk⟩ = 0 := by
  let i₀ : Fin k := ⟨0, hk⟩
  have htop : topBlock (rjbd.vtilde i₀.castSucc) = rjbd.α i₀ • rjbd.u i₀ := by
    have h := rjbd.step_u i₀; simp [i₀] at h; exact h.symm
  have hbot : botBlock (rjbd.vtilde i₀.castSucc) = rjbd.αhat i₀ • rjbd.uhat i₀ := by
    have h := rjbd.step_uhat i₀; simp [i₀] at h; exact h.symm
  have hpyth := norm_sq_append (topBlock (rjbd.vtilde i₀.castSucc))
    (botBlock (rjbd.vtilde i₀.castSucc))
  rw [append_topBlock_botBlock, rjbd.norm_vtilde_castSucc_sq_eq_one i₀, htop, hbot,
    norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    rjbd.u_dot_self i₀, rjbd.uhat_dot_self i₀] at hpyth
  rw [rjbd.H_diag_eq i₀]; simp only [show ¬ (0 < i₀.1) by simp [i₀], ↓reduceDIte, add_zero]
  linarith

/-- Diagonal error bound of `ReorthJBD.H`. -/
theorem abs_H_diag_le (rjbd : ReorthJBD A L qr τ k) {ε_g : ℝ} (hε : 0 ≤ ε_g)
    (hg : ∀ j : Fin k, ‖WithLp.toLp 2 (rjbd.g j)‖ ≤ ε_g) (i : Fin k) :
    (i.1 = 0 → rjbd.H i i = 0) ∧
      |rjbd.H i i| ≤ 2 * (1 + 2 * ε_g) * (1 + Real.sqrt 2 * rjbd.theta i.1) * ε_g := by
  have hzero_case : i.1 = 0 → rjbd.H i i = 0 := fun hi0 ↦ by
    have hk : 0 < k := hi0 ▸ i.2; rw [show i = ⟨0, hk⟩ from Fin.ext hi0]; exact rjbd.H_zero_zero hk
  refine ⟨hzero_case, ?_⟩; by_cases hi : 0 < i.1
  · let i' : Fin k := ⟨i.1 - 1, by omega⟩
    have hbot_sq : ‖WithLp.toLp 2 (((-1 : ℝ) ^ (i : ℕ)) • botBlock (rjbd.vtilde i.castSucc))‖ ^ 2 =
        ‖WithLp.toLp 2 (botBlock (rjbd.vtilde i.castSucc))‖ ^ 2 := by
      change ‖((-1 : ℝ) ^ (i : ℕ)) •
        (WithLp.toLp 2 (botBlock (rjbd.vtilde i.castSucc)) : EuclideanSpace ℝ (Fin p))‖ ^ 2 = _
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hpyth := norm_sq_append (topBlock (rjbd.vtilde i.castSucc))
      (botBlock (rjbd.vtilde i.castSucc))
    rw [append_topBlock_botBlock, rjbd.norm_vtilde_castSucc_sq_eq_one i, ← hbot_sq,
      ← rjbd.step_u_pos_add hi, ← rjbd.step_uhat_pos_add hi, norm_toLp_sq_eq_dotProduct,
      norm_toLp_sq_eq_dotProduct, dotProduct_add_smul_unit (rjbd.u_dot_self i) (rjbd.u_dot_self i'),
      dotProduct_add_smul_unit (rjbd.uhat_dot_self i) (rjbd.uhat_dot_self i')] at hpyth
    have hH_formula : rjbd.H i i = -2 * (rjbd.α i * rjbd.β i' * dotProduct (rjbd.u i') (rjbd.u i) +
        rjbd.αhat i * rjbd.βhat i' * dotProduct (rjbd.uhat i') (rjbd.uhat i)) := by
      rw [rjbd.H_diag_eq i]; simp only [hi, ↓reduceDIte]
      change rjbd.α i ^ 2 + rjbd.β i' ^ 2 + (rjbd.αhat i ^ 2 + rjbd.βhat i' ^ 2) - 1 = _; linarith
    have hterm1 : |rjbd.α i * rjbd.β i' * dotProduct (rjbd.u i') (rjbd.u i)| ≤
        (1 + 2 * ε_g) * ε_g := by
      have hab : rjbd.α i * rjbd.β i' * dotProduct (rjbd.u i') (rjbd.u i) =
          rjbd.β i' * dotProduct (rjbd.v i.castSucc) (rjbd.g i') := by
        rw [mul_right_comm, rjbd.alpha_mul_u_prev_dot_u hi, mul_comm]
      have hdot_le : |dotProduct (rjbd.v i.castSucc) (rjbd.g i')| ≤ ε_g := by
        simpa only [rjbd.norm_v_castSucc_eq_one i, one_mul] using
          (abs_dotProduct_le_norm (rjbd.v i.castSucc) (rjbd.g i')).trans
            (mul_le_mul_of_nonneg_left (hg i') (norm_nonneg _))
      rw [hab, abs_mul, abs_of_nonneg (rjbd.β_nonneg i')]
      exact mul_le_mul ((rjbd.beta_prev_le_one_add_two_norm_g hi).trans (by linarith [hg i']))
        hdot_le (abs_nonneg _) (by positivity)
    obtain ⟨d', q', hlem_eq, hlem_norm⟩ := rjbd.lem4_5 hε hg i'
    have hterm2 : |rjbd.αhat i * rjbd.βhat i' * dotProduct (rjbd.uhat i') (rjbd.uhat i)| ≤
        Real.sqrt 2 * (1 + 2 * ε_g) * rjbd.theta i.1 * ε_g := by
      have huhat_step : rjbd.αhat i • rjbd.uhat i =
          qr.Q_L *ᵥ rjbd.vhat i.castSucc - rjbd.βhat i' • rjbd.uhat i' := by
        have h := rjbd.step_uhat i; simp only [hi, ↓reduceDIte] at h
        rw [h, ← rjbd.sign_botBlock_vtilde_eq i.castSucc]; rfl
      have hQL_adj : rjbd.βhat i' * dotProduct (rjbd.uhat i') (qr.Q_L *ᵥ rjbd.vhat i.castSucc) =
          dotProduct (rjbd.vhat i.castSucc) (rjbd.βhat i' • (qr.Q_Lᵀ *ᵥ rjbd.uhat i')) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm, dotProduct_smul,
          smul_eq_mul]
      have hprefix_orth : dotProduct (rjbd.vhat i.castSucc)
          (colsMatrix (fun j : Fin (i'.1 + 1) ↦ rjbd.vhat ⟨j.1, by omega⟩) *ᵥ d') = 0 := by
        rw [colsMatrix_mulVec, dotProduct_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        let jk : Fin k := ⟨j.1, by omega⟩
        have hne : i ≠ jk := fun h ↦ by have := congrArg Fin.val h; dsimp [jk, i'] at this; omega
        change dotProduct (rjbd.vhat i.castSucc) (d' j • rjbd.vhat jk.castSucc) = 0
        rw [dotProduct_smul, smul_eq_mul, rjbd.vhat_dot_of_ne hne, mul_zero]
      have hid : rjbd.αhat i * rjbd.βhat i' * dotProduct (rjbd.uhat i') (rjbd.uhat i) =
          dotProduct (rjbd.vhat i.castSucc) q' := by
        calc rjbd.αhat i * rjbd.βhat i' * dotProduct (rjbd.uhat i') (rjbd.uhat i)
            = rjbd.βhat i' * dotProduct (rjbd.uhat i') (rjbd.αhat i • rjbd.uhat i) := by
              rw [dotProduct_smul, smul_eq_mul]; ring
          _ = dotProduct (rjbd.vhat i.castSucc) (rjbd.βhat i' • (qr.Q_Lᵀ *ᵥ rjbd.uhat i')) -
                rjbd.βhat i' ^ 2 := by
              rw [huhat_step, dotProduct_sub, dotProduct_smul, smul_eq_mul,
                rjbd.uhat_dot_self i', mul_one, mul_sub, ← hQL_adj, sq]
          _ = dotProduct (rjbd.vhat i.castSucc) q' := by
              rw [hlem_eq, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul,
                show i'.succ = i.castSucc from Fin.ext (by dsimp [i']; omega),
                rjbd.vhat_dot_self i, mul_one, hprefix_orth]; ring
      rw [hid, show i.1 = i'.1 + 1 by dsimp [i']; omega]
      exact le_trans (by
        have h := abs_dotProduct_le_norm (rjbd.vhat i.castSucc) q'
        rwa [rjbd.norm_vhat_castSucc_eq_one i, one_mul] at h) hlem_norm
    rw [hH_formula, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hterm1 hterm2))
      zero_le_two).trans_eq (by ring)
  · rw [hzero_case (by omega), abs_zero]; have := rjbd.theta_nonneg i.1; positivity

/-- Explicit `κ(C) τ < 1` specialization of `ReorthJBD.abs_H_diag_le`. -/
theorem abs_H_diag_le_of_cond_mul_lt_one (rjbd : ReorthJBD A L qr τ k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) (i : Fin k) :
    let κ := (Matrix.stackRows A L).pinvL2CondNumber; let ε_g := κ * τ / (1 - κ * τ)
    (i.1 = 0 → rjbd.H i i = 0) ∧
      |rjbd.H i i| ≤ 2 * (1 + 2 * ε_g) * (1 + Real.sqrt 2 * rjbd.theta i.1) * ε_g :=
  rjbd.abs_H_diag_le (rjbd.eps_g_nonneg hκτ) (fun j ↦ (rjbd.norm_g_le_of_cond_mul_lt_one hκτ j).1) i

/-- Spectral norm of `ReorthJBD.H` is bounded by any uniform bound `M ≥ 0` on `|H_{i,i}|`. -/
theorem spectralNorm_H_le (rjbd : ReorthJBD A L qr τ k) {M : ℝ} (hM : 0 ≤ M)
    (hdiag : ∀ i : Fin k, |rjbd.H i i| ≤ M) : Matrix.spectralNorm rjbd.H ≤ M := by
  rw [rjbd.H_eq_diagonal]; refine (Matrix.spectralNorm_le_iff hM).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hc : ((Matrix.diagonal fun r ↦ rjbd.H r r).toEuclideanLin x) i = rjbd.H i i * x i := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [hc, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hdiag i) 2) (sq_nonneg _)

/-! ### 5. Bidiagonal Reduction Relations for `Q_L` -/

/-- Upper triangular perturbation `\widehat{D}_k = -P (D_k B_k + H_k) P \widehat{B}_k⁻¹`. -/
noncomputable def Dhat (rjbd : ReorthJBD A L qr τ k) : Matrix (Fin k) (Fin k) ℝ :=
  -(Matrix.gkSignMatrix k ℝ * (rjbd.D * rjbd.B + rjbd.H) * Matrix.gkSignMatrix k ℝ) * rjbd.Bhat⁻¹

/-- Inner-iteration error matrix `\widehat{G}_k = -G_k B_k P \widehat{B}_k⁻¹`. -/
noncomputable def Ghat (rjbd : ReorthJBD A L qr τ k) : Matrix (Fin n) (Fin k) ℝ :=
  -(colsMatrix rjbd.g * rjbd.B * Matrix.gkSignMatrix k ℝ * rjbd.Bhat⁻¹)

/-- Definitional expansion of `ReorthJBD.Dhat`. -/
theorem Dhat_def (rjbd : ReorthJBD A L qr τ k) : rjbd.Dhat =
    -(Matrix.gkSignMatrix k ℝ * (rjbd.D * rjbd.B + rjbd.H) * Matrix.gkSignMatrix k ℝ) *
      rjbd.Bhat⁻¹ := by rfl

/-- Definitional expansion of `ReorthJBD.Ghat`. -/
theorem Ghat_def (rjbd : ReorthJBD A L qr τ k) :
    rjbd.Ghat = -(colsMatrix rjbd.g * rjbd.B * Matrix.gkSignMatrix k ℝ * rjbd.Bhat⁻¹) := by rfl

private theorem isUpperTriangular_inv_of_isUnit {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsUpperTriangular) (hu : IsUnit M) : M⁻¹.IsUpperTriangular := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hu
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hdiag_ne : ∀ r : Fin k, M r r ≠ 0 :=
    have hprod_ne : ∏ r : Fin k, M r r ≠ 0 :=
      Matrix.det_of_isUpperTriangular hM ▸ isUnit_iff_ne_zero.mp hdet
    fun r ↦ (Finset.prod_ne_zero_iff.mp hprod_ne) r (Finset.mem_univ r)
  have haux : ∀ (gap : ℕ) (i j : Fin k), k - 1 - i.1 = gap → j < i → M⁻¹ i j = 0 := by
    intro gap; induction gap using Nat.strong_induction_on with
    | ind gap ih =>
      intro i j hgap hji
      have hent : (M * M⁻¹) i j = 0 := by rw [hmul, Matrix.one_apply_ne (ne_of_gt hji)]
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun t _ hti ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ i) h)] at hent
      · exact (mul_eq_zero.mp hent).resolve_left (hdiag_ne i)
      · by_cases hti_lt : t < i
        · rw [hM hti_lt, zero_mul]
        · have hit_lt : i < t := lt_of_le_of_ne (not_lt.mp hti_lt) (Ne.symm hti)
          have hgap_lt : k - 1 - t.1 < gap := by
            have := i.2; have := t.2; have : i.1 < t.1 := hit_lt; omega
          rw [ih (k - 1 - t.1) hgap_lt t j rfl (lt_trans hji hit_lt), mul_zero]
  exact fun i j hji ↦ haux (k - 1 - i.1) i j rfl hji

/-- Upper triangularity of `ReorthJBD.Dhat`. -/
theorem Dhat_upperTriangular (rjbd : ReorthJBD A L qr τ k) : rjbd.Dhat.IsUpperTriangular := by
  have hP : (Matrix.gkSignMatrix k ℝ).IsUpperTriangular :=
    Matrix.gkSignMatrix_def k ℝ ▸ Matrix.blockTriangular_diagonal _
  have hB : rjbd.B.IsUpperTriangular := rjbd.B_def ▸ upperBidiagOf_isUpperTriangular rjbd.α rjbd.β
  have hBhat_inv : rjbd.Bhat⁻¹.IsUpperTriangular := isUpperTriangular_inv_of_isUnit
    (rjbd.Bhat_def ▸ upperBidiagOf_isUpperTriangular rjbd.αhat rjbd.βhat) rjbd.isUnit_Bhat
  rw [rjbd.Dhat_def]
  exact (((hP.mul ((rjbd.D_upperTriangular.mul hB).add rjbd.H_isUpperTriangular)).mul
    hP).neg).mul hBhat_inv

/-- First bidiagonal reduction relation `Q_L \widehat{V}_k = \widehat{U}_k \widehat{B}_k`. -/
theorem eq_Qb1 (rjbd : ReorthJBD A L qr τ k) :
    qr.Q_L * colsMatrix (fun j : Fin k ↦ rjbd.vhat j.castSucc) =
      colsMatrix rjbd.uhat * rjbd.Bhat := rjbd.eq_3_12

/-- Second bidiagonal reduction relation `Q_Lᵀ \widehat{U}_k = \widehat{V}_k (\widehat{B}_kᵀ +
\widehat{D}_k) + \hat{\beta}_k \hat{v}_{k+1} e_kᵀ + \widehat{G}_k`. -/
theorem eq_Qb2 (rjbd : ReorthJBD A L qr τ k) :
    qr.Q_Lᵀ * colsMatrix rjbd.uhat =
      colsMatrix (fun j : Fin k ↦ rjbd.vhat j.castSucc) * (rjbd.Bhatᵀ + rjbd.Dhat) +
        (if hk : 0 < k then rjbd.βhat ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ •
          Matrix.vecMulVec (rjbd.vhat (Fin.last k))
            (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) else 0) + rjbd.Ghat := by
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceDIte]
    let V_k := colsMatrix fun j : Fin k ↦ rjbd.v j.castSucc
    let Vhat_k := colsMatrix fun j : Fin k ↦ rjbd.vhat j.castSucc
    set P := Matrix.gkSignMatrix k ℝ; let last : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
    have hdet : IsUnit rjbd.Bhat.det := (Matrix.isUnit_iff_isUnit_det _).mp rjbd.isUnit_Bhat
    have hVhat_eq : Vhat_k = V_k * P := by
      ext r j; rw [show P = Matrix.diagonal fun t : Fin k ↦ (-1 : ℝ) ^ (t : ℕ) from
        Matrix.gkSignMatrix_def k ℝ, Matrix.mul_diagonal]
      simp [Vhat_k, V_k, rjbd.vhat_def, mul_comm]
    have hV_eq : V_k = Vhat_k * P := by
      rw [hVhat_eq, Matrix.mul_assoc, Matrix.gkSignMatrix_mul_self, Matrix.mul_one]
    have hQA2 : qr.Q_Aᵀ * colsMatrix rjbd.u = V_k * (rjbd.Bᵀ + rjbd.D) +
        rjbd.β last • Matrix.vecMulVec (rjbd.v (Fin.last k)) (Pi.single last 1) +
        colsMatrix rjbd.g := by simpa only [hk, ↓reduceDIte] using rjbd.eq_3_11
    have hQAtQA_V : qr.Q_Aᵀ * (qr.Q_A * V_k) = V_k * (rjbd.Bᵀ * rjbd.B) + V_k * (rjbd.D * rjbd.B) +
        (rjbd.α last * rjbd.β last) • Matrix.vecMulVec (rjbd.v (Fin.last k)) (Pi.single last 1) +
        colsMatrix rjbd.g * rjbd.B := by
      rw [rjbd.eq_3_10, ← Matrix.mul_assoc, hQA2, Matrix.add_mul, Matrix.add_mul,
        Matrix.mul_add V_k, Matrix.add_mul, Matrix.mul_assoc V_k, Matrix.mul_assoc V_k,
        Matrix.smul_mul]
      conv_lhs => arg 1; arg 2; rw [rjbd.B_def, vecMulVec_single_last_mul_upperBidiagOf hk]
      rw [smul_smul, mul_comm (rjbd.β last)]
    have hQLtQL_V : qr.Q_Lᵀ * (qr.Q_L * V_k) = qr.Q_Lᵀ * colsMatrix rjbd.uhat * rjbd.Bbar := by
      rw [hV_eq, ← Matrix.mul_assoc qr.Q_L, rjbd.eq_3_12, Matrix.mul_assoc (colsMatrix rjbd.uhat),
        ← Matrix.mul_assoc qr.Q_Lᵀ, ← rjbd.Bbar_def]
    have hsum : V_k = qr.Q_Aᵀ * (qr.Q_A * V_k) + qr.Q_Lᵀ * (qr.Q_L * V_k) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, qr.gram_Q, Matrix.one_mul]
    have hBB : rjbd.Bᵀ * rjbd.B = 1 + rjbd.H - P * (rjbd.Bhatᵀ * rjbd.Bhat) * P := by
      rw [eq_sub_of_add_eq rjbd.eq_3_18, rjbd.Bbar_def, ← show P = Matrix.gkSignMatrix k ℝ from rfl,
        Matrix.transpose_mul, show Pᵀ = P from Matrix.gkSignMatrix_transpose k ℝ]
      simp only [Matrix.mul_assoc]
    rw [hQAtQA_V, hQLtQL_V, hBB, Matrix.mul_sub, Matrix.mul_add V_k 1 rjbd.H, Matrix.mul_one]
      at hsum
    have houterP : ((rjbd.α last * rjbd.β last) •
        Matrix.vecMulVec (rjbd.v (Fin.last k)) (Pi.single last 1)) * P =
        -((rjbd.αhat last * rjbd.βhat last) •
          Matrix.vecMulVec (rjbd.vhat (Fin.last k)) (Pi.single last 1)) := by
      rw [Matrix.smul_mul, rjbd.couple_ab last, show P = Matrix.diagonal
        fun t : Fin k ↦ (-1 : ℝ) ^ (t : ℕ) from Matrix.gkSignMatrix_def k ℝ]
      ext r c; rw [Matrix.smul_apply, Matrix.mul_diagonal]
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
        rjbd.vhat_def, Fin.val_last, Pi.smul_apply]
      by_cases hc : c = last
      · subst hc
        have hpowk : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
          conv_lhs => rw [show k = (k - 1) + 1 from (Nat.sub_add_cancel hk).symm, pow_succ]
          ring
        dsimp [last]; rw [hpowk, Pi.single_eq_same]; ring
      · simp [Pi.single_eq_of_ne hc]
    have hterm1 : V_k * (P * (rjbd.Bhatᵀ * rjbd.Bhat) * P) * P =
        Vhat_k * (rjbd.Bhatᵀ * rjbd.Bhat) := by
      have : V_k * (P * (rjbd.Bhatᵀ * rjbd.Bhat) * P) * P =
          (V_k * P) * (rjbd.Bhatᵀ * rjbd.Bhat) * (P * P) := by simp only [Matrix.mul_assoc]
      rw [this, ← hVhat_eq, Matrix.gkSignMatrix_mul_self, Matrix.mul_one]
    have htermQL : qr.Q_Lᵀ * colsMatrix rjbd.uhat * rjbd.Bbar * P =
        qr.Q_Lᵀ * colsMatrix rjbd.uhat * rjbd.Bhat := by
      rw [rjbd.Bbar_def, ← show P = Matrix.gkSignMatrix k ℝ from rfl,
        Matrix.mul_assoc (qr.Q_Lᵀ * colsMatrix rjbd.uhat), Matrix.mul_assoc rjbd.Bhat,
        Matrix.gkSignMatrix_mul_self, Matrix.mul_one]
    have hmulP := congrArg (· * P) hsum
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.sub_mul,
      Matrix.add_mul, ← hVhat_eq, hterm1, houterP, htermQL,
      show V_k * rjbd.H * P = Vhat_k * (P * rjbd.H * P) by rw [hV_eq]; simp only [Matrix.mul_assoc],
      show V_k * (rjbd.D * rjbd.B) * P = Vhat_k * (P * (rjbd.D * rjbd.B) * P) by
        rw [hV_eq]; simp only [Matrix.mul_assoc]] at hmulP
    have hrearr : qr.Q_Lᵀ * colsMatrix rjbd.uhat * rjbd.Bhat =
        Vhat_k * (rjbd.Bhatᵀ * rjbd.Bhat) + Vhat_k * (-(P * (rjbd.D * rjbd.B + rjbd.H) * P)) +
          (rjbd.αhat last * rjbd.βhat last) •
            Matrix.vecMulVec (rjbd.vhat (Fin.last k)) (Pi.single last 1) +
          -(colsMatrix rjbd.g * rjbd.B * P) := by
      have hDBH : Vhat_k * (-(P * (rjbd.D * rjbd.B + rjbd.H) * P)) =
          -(Vhat_k * (P * (rjbd.D * rjbd.B) * P)) - Vhat_k * (P * rjbd.H * P) := by
        rw [Matrix.mul_neg, Matrix.mul_add P, Matrix.add_mul, Matrix.mul_add Vhat_k]; abel
      rw [hDBH]; ext i j; have hij := congrFun (congrFun hmulP i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at hij ⊢; linarith
    have houter_inv : ((rjbd.αhat last * rjbd.βhat last) •
        Matrix.vecMulVec (rjbd.vhat (Fin.last k)) (Pi.single last 1)) * rjbd.Bhat⁻¹ =
        rjbd.βhat last • Matrix.vecMulVec (rjbd.vhat (Fin.last k)) (Pi.single last 1) := by
      have hlast_inv : rjbd.αhat last •
          (Matrix.vecMulVec (rjbd.vhat (Fin.last k)) (Pi.single last 1) * rjbd.Bhat⁻¹) =
          Matrix.vecMulVec (rjbd.vhat (Fin.last k)) (Pi.single last 1) := by
        rw [← Matrix.smul_mul, ← vecMulVec_single_last_mul_upperBidiagOf (β := rjbd.βhat) hk,
          ← rjbd.Bhat_def, Matrix.mul_assoc, Matrix.mul_nonsing_inv rjbd.Bhat hdet, Matrix.mul_one]
      rw [Matrix.smul_mul, mul_comm (rjbd.αhat last), ← smul_smul, hlast_inv]
    have hmul_inv := congrArg (· * rjbd.Bhat⁻¹) hrearr
    rw [Matrix.mul_assoc (qr.Q_Lᵀ * colsMatrix rjbd.uhat), Matrix.mul_nonsing_inv rjbd.Bhat hdet,
      Matrix.mul_one, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_assoc Vhat_k (rjbd.Bhatᵀ * rjbd.Bhat), Matrix.mul_assoc rjbd.Bhatᵀ rjbd.Bhat,
      Matrix.mul_nonsing_inv rjbd.Bhat hdet, Matrix.mul_one, Matrix.mul_assoc Vhat_k,
      ← rjbd.Dhat_def, ← Matrix.mul_add Vhat_k, houter_inv, Matrix.neg_mul, ← rjbd.Ghat_def]
      at hmul_inv
    exact hmul_inv
  · simp only [hk, ↓reduceDIte, add_zero]; ext i j; exact absurd j.2 (by omega)

/-- Columnwise vector recurrence from `ReorthJBD.eq_Qb2`. -/
theorem eq_Qb2_vec (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    rjbd.βhat i • rjbd.vhat i.succ = qr.Q_Lᵀ *ᵥ rjbd.uhat i - rjbd.αhat i • rjbd.vhat i.castSucc -
      (∑ j : Fin k, rjbd.Dhat j i • rjbd.vhat j.castSucc) - rjbd.Ghat.col i := by
  have hk_pos : 0 < k := Nat.zero_lt_of_lt i.2
  have hmat := rjbd.eq_Qb2; rw [mul_colsMatrix] at hmat; ext r
  have hr := congrFun (congrFun hmat r) i
  have hBcol := congrFun (colsMatrix_mul_upperBidiagOf_transpose_col
    (fun j : Fin k ↦ rjbd.vhat j.castSucc) rjbd.αhat rjbd.βhat i) r
  have hDcol : (colsMatrix (fun j : Fin k ↦ rjbd.vhat j.castSucc) * rjbd.Dhat) r i =
      (∑ j : Fin k, rjbd.Dhat j i • rjbd.vhat j.castSucc) r := by
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [colsMatrix_apply, Matrix.add_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_apply,
    hDcol, rjbd.Bhat_def] at hr
  change (qr.Q_Lᵀ *ᵥ rjbd.uhat i) r = (colsMatrix (fun j : Fin k ↦ rjbd.vhat j.castSucc) *
      (upperBidiagOf rjbd.αhat rjbd.βhat)ᵀ).col i r +
    (∑ j : Fin k, rjbd.Dhat j i • rjbd.vhat j.castSucc) r + _ + rjbd.Ghat r i at hr
  rw [hBcol] at hr
  simp only [hk_pos, ↓reduceDIte, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.col_apply] at hr ⊢
  by_cases hi : i.1 + 1 < k
  · have hne : i ≠ ⟨k - 1, Nat.sub_one_lt_of_lt hk_pos⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero,
      show (⟨i.1 + 1, hi⟩ : Fin k).castSucc = i.succ from Fin.ext rfl] at hr; linarith
  · have heq : i = ⟨k - 1, Nat.sub_one_lt_of_lt hk_pos⟩ := Fin.ext (by dsimp; omega)
    simp only [hi, ↓reduceDIte, Pi.zero_apply, add_zero] at hr
    rw [← heq, Pi.single_eq_same, mul_one, show Fin.last k = i.succ from Fin.ext (by simp; omega)]
      at hr; linarith

/-- Truncated prefix form of `ReorthJBD.eq_Qb2_vec`. -/
theorem eq_Qb2_vec_prefix (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    rjbd.βhat i • rjbd.vhat i.succ = qr.Q_Lᵀ *ᵥ rjbd.uhat i - rjbd.αhat i • rjbd.vhat i.castSucc -
      (∑ j : Fin (i.1 + 1), rjbd.Dhat ⟨j.1, by omega⟩ i • rjbd.vhat ⟨j.1, by omega⟩) -
      rjbd.Ghat.col i := by
  rw [rjbd.eq_Qb2_vec i]; congr 2; symm
  exact sum_fin_le_eq i.2 (fun t ht ↦ rjbd.Dhat ⟨t, ht⟩ i • rjbd.vhat ⟨t, by omega⟩)
    fun t ht ht1 ↦ by
      have hlt : i < ⟨t, ht⟩ := Fin.lt_def.mpr (by dsimp; omega)
      rw [rjbd.Dhat_upperTriangular hlt, zero_smul]

/-- Submultiplicative spectral-norm bound `‖\widehat{G}_k‖ ≤ ‖G_k‖ ‖B_k‖ ‖\widehat{B}_k⁻¹‖`. -/
theorem spectralNorm_Ghat_le (rjbd : ReorthJBD A L qr τ k) :
    Matrix.spectralNorm rjbd.Ghat ≤ Matrix.spectralNorm (colsMatrix rjbd.g) *
      Matrix.spectralNorm rjbd.B * Matrix.spectralNorm rjbd.Bhat⁻¹ := by
  set P := Matrix.gkSignMatrix k ℝ
  have hP_orth : P.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.gkSignMatrix_transpose, Matrix.gkSignMatrix_mul_self]
  have hP_symm : P = Pᵀ := (Matrix.gkSignMatrix_transpose k ℝ).symm
  have hP_norm : Matrix.spectralNorm (colsMatrix rjbd.g * rjbd.B * P) =
      Matrix.spectralNorm (colsMatrix rjbd.g * rjbd.B) := by
    conv_lhs => rw [hP_symm]
    exact hP_orth.spectralNorm_mul_transpose_right _
  rw [rjbd.Ghat_def, Matrix.spectralNorm_neg]
  exact (Matrix.spectralNorm_mul_le _ _).trans <| by
    rw [hP_norm]
    exact mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _)

/-- Frobenius-to-spectral bound `‖G_k‖ ≤ \sqrt{n} ε_g`. -/
theorem spectralNorm_colsMatrix_g_le (rjbd : ReorthJBD A L qr τ k) {ε_g : ℝ} (hε : 0 ≤ ε_g)
    (hg : ∀ j : Fin k, ‖WithLp.toLp 2 (rjbd.g j)‖ ≤ ε_g) :
    Matrix.spectralNorm (colsMatrix rjbd.g) ≤ Real.sqrt n * ε_g := by
  have hsum_le : (∑ r : Fin n, ∑ j : Fin k, colsMatrix rjbd.g r j ^ 2) ≤ (n : ℝ) * ε_g ^ 2 := by
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin k, (∑ r : Fin n, colsMatrix rjbd.g r j ^ 2) ≤ ε_g ^ 2 := fun j ↦ by
      have heq : (∑ r : Fin n, colsMatrix rjbd.g r j ^ 2) = ‖WithLp.toLp 2 (rjbd.g j)‖ ^ 2 := by
        rw [norm_toLp_sq_eq_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [colsMatrix_apply, sq]
      exact heq ▸ pow_le_pow_left₀ (norm_nonneg _) (hg j) 2
    exact ((Finset.sum_le_sum fun j _ ↦ hcol j).trans_eq (by simp)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rjbd.k_le_n) (sq_nonneg ε_g))
  calc Matrix.spectralNorm (colsMatrix rjbd.g)
      ≤ Real.sqrt (∑ r : Fin n, ∑ j : Fin k, colsMatrix rjbd.g r j ^ 2) := by
        rw [Matrix.spectralNorm_def]; exact Matrix.l2_opNorm_le_sqrt_sum_sq_entries _
    _ ≤ Real.sqrt ((n : ℝ) * ε_g ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt n * ε_g := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hε]

/-- Backward-perturbed Lanczos spectral-norm bound `‖B_k‖ ≤ 1 + ‖E‖`. -/
theorem spectralNorm_B_le_of_lanczos (rjbd : ReorthJBD A L qr τ k)
    (Ubar : Matrix (Fin m) (Fin k) ℝ) (E : Matrix (Fin m) (Fin n) ℝ)
    (hUbar : Ubar.IsOrthonormalCols)
    (hlanc : (qr.Q_A + E) * colsMatrix (fun j : Fin k ↦ rjbd.v j.castSucc) = Ubar * rjbd.B) :
    Matrix.spectralNorm rjbd.B ≤ 1 + Matrix.spectralNorm E := by
  rw [← hUbar.spectralNorm_mul_left, ← hlanc]
  refine (Matrix.spectralNorm_mul_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left rjbd.V_prefix_isOrthonormalCols.spectralNorm_le_one
    (Matrix.spectralNorm_nonneg _)).trans ?_
  rw [mul_one]
  exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add_left qr.spectralNorm_QA_le_one _)

/-- Unconditional spectral-norm bound `‖B_k‖ ≤ \sqrt{1 + ‖H_k‖}` from `ReorthJBD.eq_3_18`. -/
theorem spectralNorm_B_le_sqrt_add_H (rjbd : ReorthJBD A L qr τ k) :
    Matrix.spectralNorm rjbd.B ≤ Real.sqrt (1 + Matrix.spectralNorm rjbd.H) := by
  have h1H : 0 ≤ 1 + Matrix.spectralNorm rjbd.H := by linarith [Matrix.spectralNorm_nonneg rjbd.H]
  refine (Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
  rw [mul_pow, Real.sq_sqrt h1H]
  have hgram : ∀ M : Matrix (Fin k) (Fin k) ℝ,
      ‖M.toEuclideanLin x‖ ^ 2 = ⟪x, (Mᵀ * M).toEuclideanLin x⟫_ℝ := fun M ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_dotProduct, inner_toLp_eq_dotProduct]
    change dotProduct (M *ᵥ x.ofLp) (M *ᵥ x.ofLp) = dotProduct x.ofLp ((Mᵀ * M) *ᵥ x.ofLp)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  have hone : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin x = x := by
    ext r; simp [Matrix.toEuclideanLin]
  have hsum : ‖rjbd.B.toEuclideanLin x‖ ^ 2 + ‖rjbd.Bbar.toEuclideanLin x‖ ^ 2 =
      ‖x‖ ^ 2 + ⟪x, rjbd.H.toEuclideanLin x⟫_ℝ := by
    rw [hgram rjbd.B, hgram rjbd.Bbar, ← inner_add_right, ← LinearMap.add_apply,
      ← map_add Matrix.toEuclideanLin, rjbd.eq_3_18, map_add Matrix.toEuclideanLin,
      LinearMap.add_apply, inner_add_right, hone, real_inner_self_eq_norm_sq]
  have hH_quad : ⟪x, rjbd.H.toEuclideanLin x⟫_ℝ ≤ Matrix.spectralNorm rjbd.H * ‖x‖ ^ 2 :=
    (real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm rjbd.H x)
        (norm_nonneg x)).trans_eq (by ring)
  nlinarith [sq_nonneg ‖rjbd.Bbar.toEuclideanLin x‖]

/-- Columnwise Euclidean-norm bound `‖\hat{g}_i‖ ≤ ‖\widehat{G}_k‖`. -/
theorem norm_col_Ghat_le (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    ‖WithLp.toLp 2 (rjbd.Ghat.col i)‖ ≤ Matrix.spectralNorm rjbd.Ghat := by
  let e_i : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i 1
  have happly : rjbd.Ghat.toEuclideanLin e_i = WithLp.toLp 2 (rjbd.Ghat.col i) := by
    ext r; change (rjbd.Ghat *ᵥ Pi.single i 1) r = rjbd.Ghat.col i r; rw [Matrix.mulVec_single_one]
  rw [← happly]; simpa [e_i] using Matrix.norm_toEuclideanLin_le_spectralNorm rjbd.Ghat e_i

/-- Explicit spectral-norm bound on `\widehat{G}_k` under `κ(C) τ < 1`. -/
theorem spectralNorm_Ghat_le_of_cond_mul_lt_one (rjbd : ReorthJBD A L qr τ k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) :
    let κ := (Matrix.stackRows A L).pinvL2CondNumber; let ε_g := κ * τ / (1 - κ * τ)
    Matrix.spectralNorm rjbd.Ghat ≤ Real.sqrt n * ε_g *
      Real.sqrt (1 + Matrix.spectralNorm rjbd.H) * Matrix.spectralNorm rjbd.Bhat⁻¹ := by
  intro κ ε_g; have hε := rjbd.eps_g_nonneg hκτ
  have hg := rjbd.spectralNorm_colsMatrix_g_le hε
    fun j ↦ (rjbd.norm_g_le_of_cond_mul_lt_one hκτ j).1
  refine rjbd.spectralNorm_Ghat_le.trans
    (mul_le_mul_of_nonneg_right ?_ (Matrix.spectralNorm_nonneg _))
  exact mul_le_mul hg rjbd.spectralNorm_B_le_sqrt_add_H (Matrix.spectralNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg n) hε)

/-- Explicit Lanczos-based spectral-norm bound on `\widehat{G}_k` under `κ(C) τ < 1`. -/
theorem spectralNorm_Ghat_le_of_lanczos_cond_mul_lt_one (rjbd : ReorthJBD A L qr τ k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1)
    (Ubar : Matrix (Fin m) (Fin k) ℝ) (E : Matrix (Fin m) (Fin n) ℝ)
    (hUbar : Ubar.IsOrthonormalCols)
    (hlanc : (qr.Q_A + E) * colsMatrix (fun j : Fin k ↦ rjbd.v j.castSucc) = Ubar * rjbd.B) :
    let κ := (Matrix.stackRows A L).pinvL2CondNumber; let ε_g := κ * τ / (1 - κ * τ)
    Matrix.spectralNorm rjbd.Ghat ≤
      Real.sqrt n * ε_g * (1 + Matrix.spectralNorm E) * Matrix.spectralNorm rjbd.Bhat⁻¹ := by
  intro κ ε_g; have hε := rjbd.eps_g_nonneg hκτ
  have hg := rjbd.spectralNorm_colsMatrix_g_le hε
    fun j ↦ (rjbd.norm_g_le_of_cond_mul_lt_one hκτ j).1
  refine rjbd.spectralNorm_Ghat_le.trans
    (mul_le_mul_of_nonneg_right ?_ (Matrix.spectralNorm_nonneg _))
  exact mul_le_mul hg (rjbd.spectralNorm_B_le_of_lanczos Ubar E hUbar hlanc)
    (Matrix.spectralNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg n) hε)

/-- Columnwise Euclidean-norm bound on `\hat{g}_i` under `κ(C) τ < 1`. -/
theorem norm_col_Ghat_le_of_cond_mul_lt_one (rjbd : ReorthJBD A L qr τ k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) (i : Fin k) :
    let κ := (Matrix.stackRows A L).pinvL2CondNumber; let ε_g := κ * τ / (1 - κ * τ)
    ‖WithLp.toLp 2 (rjbd.Ghat.col i)‖ ≤ Real.sqrt n * ε_g *
      Real.sqrt (1 + Matrix.spectralNorm rjbd.H) * Matrix.spectralNorm rjbd.Bhat⁻¹ :=
  (rjbd.norm_col_Ghat_le i).trans (rjbd.spectralNorm_Ghat_le_of_cond_mul_lt_one hκτ)

end ReorthJBD
end Papers.arxiv_2303_06943
