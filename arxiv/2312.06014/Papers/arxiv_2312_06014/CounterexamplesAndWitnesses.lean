module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Rantzer, "Linear Quadratic Dual
   Control", arXiv:2312.06014v2, https://arxiv.org/abs/2312.06014v2. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06014.MainResults

/-!
# Intended-Domain Non-Vacuity Witness and Formalization Note Counterexamples

Concrete instantiations and counterexamples for Anders Rantzer,
*Linear Quadratic Dual Control* (`arXiv:2312.06014v2`):

1. **Intended-domain witness (`intendedDomainWitness_inModelClass_and_dissipative`)**:
   A non-degenerate 2-state, 1-input discrete-time double integrator
   $A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$,
   $B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$ with non-scalar Riccati cost matrix
   $P = \begin{bmatrix} 1 & 0 \\ 0 & 2 \end{bmatrix} \succ 0$ and
   $Q = \mathrm{diag}(1, 2, 3) \preceq 2^2 I$ (`InModelClass 2 A B`), together with admissible
   robustness parameters $\rho = 1/128$ and $\gamma = 10$ satisfying all hypotheses of
   Theorem 1 (`dataDriven_riccati_single_step_bound`) and Corollary 2
   (`adaptive_lqr_finite_l2_gain`).
2. **Counterexample 1 (`counterexample_riccati_perturbation_without_P_upper_bound`)**:
   In `lem:Ricpert0` (`main.tex` line 460), omitting the hypothesis $P \preceq \beta^2 I$ allows
   $\hat\Sigma^\top P \hat\Sigma \preceq \Sigma Q \Sigma + (\beta^2 \rho(\rho + 2) - 1)\Sigma^2$
   to fail while every stated hypothesis of Lemma 3 holds.
3. **Counterexample 2 (`counterexample_adaptive_lqr_gain_without_gamma_gt_beta`)**:
   In `thm:main` (`main.tex` lines 264–282), omitting $\gamma > \beta$ allows the $\ell_2$-gain
   inequality (`eqn:gainbound`) to fail with $\alpha > 0$ even at $\rho = 0$ on a system in
   $\mathcal{M}_3$.
-/

@[expose] public section

namespace Papers.arxiv_2312_06014

open Matrix Finset
open scoped Matrix MatrixOrder InnerProductSpace

attribute [local instance] Matrix.instL2OpNormedAddCommGroup

/-! ### Private Positivity Helpers for Diagonal and Block Matrices -/

section PrivateHelpers

private lemma posSemidef_of_isSymm_of_forall_dotProduct_nonneg' {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posDef_of_isSymm_of_forall_dotProduct_pos' {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) :
    S.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hS) fun x hx ↦ by
    simpa using h x hx

end PrivateHelpers

/-! ### Non-Vacuity Witness on a 2-State 1-Input System in $\mathcal{M}_2$ -/

section NonVacuityWitness

/-- Two-state discrete-time double-integrator state matrix
$A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$. -/
def witnessStateMat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Two-state discrete-time double-integrator input matrix
$B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$. -/
def witnessInputMat : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Riccati cost matrix $P = \begin{bmatrix} 1 & 0 \\ 0 & 2 \end{bmatrix}$ for
`(witnessStateMat, witnessInputMat)`. -/
def witnessRiccatiP : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]

/-- Joint non-vacuity witness on `Fin 2` state space and `Fin 1` input space:
`(witnessStateMat, witnessInputMat)` lies in $\mathcal{M}_2$ with positive definite Riccati
solution `witnessRiccatiP`, parameters $\rho = 1/128$ and $\gamma = 10$ satisfy all regime
assumptions of Theorem 1 and Corollary 2 (`dualControlGainCoeff 2 (1 / 128) 10 > 0`), and
Theorem 1 produces a data-driven Riccati solution $Q_t \succeq I$ with bounded single-step
Bellman cost. -/
theorem intendedDomainWitness_inModelClass_and_dissipative :
    witnessRiccatiP.PosDef ∧
    IsStandardDARE witnessStateMat witnessInputMat witnessRiccatiP ∧
    InModelClass 2 witnessStateMat witnessInputMat ∧
    2 * (2 : ℝ) ^ 2 * (1 / 128) * (1 / 128 + 2) < 1 ∧
    0 < dualControlGainCoeff 2 (1 / 128) 10 ∧
    ∃ Qt : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ,
      1 ≤ Qt ∧
      IsDataDrivenRiccatiSol (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)
        (Matrix.fromCols witnessStateMat witnessInputMat) Qt ∧
      let Kt := optimalBlockGain Qt
      (1 : Matrix (Fin 2) (Fin 2) ℝ) + Ktᵀ * Kt +
        (witnessStateMat + witnessInputMat * Kt)ᵀ * witnessRiccatiP *
          (witnessStateMat + witnessInputMat * Kt) ≤
        (1 / (1 - 2 * (2 : ℝ) ^ 2 * (1 / 128) * (1 / 128 + 2))) • witnessRiccatiP := by
  have hP_pos : witnessRiccatiP.PosDef := by
    refine posDef_of_isSymm_of_forall_dotProduct_pos' ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [witnessRiccatiP]
    · have hquad : x ⬝ᵥ (witnessRiccatiP *ᵥ x) = x 0 ^ 2 + 2 * x 1 ^ 2 := by
        simp [witnessRiccatiP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      rw [hquad]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hx
        ext i; fin_cases i <;> simp [hall.1, hall.2]
      rcases hne with h0 | h1
      · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
        linarith [sq_nonneg (x 1)]
      · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
        linarith [sq_nonneg (x 0)]
  have hP_dare : IsStandardDARE witnessStateMat witnessInputMat witnessRiccatiP := by
    rw [isStandardDARE_def, Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
    have hH : (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        witnessInputMatᵀ * witnessRiccatiP * witnessInputMat = !![3] := by
      ext i j; fin_cases i; fin_cases j
      simp [witnessInputMat, witnessRiccatiP, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hH_inv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) +
        witnessInputMatᵀ * witnessRiccatiP * witnessInputMat)⁻¹ = !![(1 / 3 : ℝ)] := by
      rw [hH]
      ext i j; fin_cases i; fin_cases j
      simp
    rw [hH_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessStateMat, witnessInputMat, witnessRiccatiP, Matrix.mul_apply,
        Fin.sum_univ_two]; norm_num
  have hQ_ge1 : (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) ≤
      liftToQ witnessStateMat witnessInputMat witnessRiccatiP := by
    rw [liftToQ_def, Matrix.le_iff, add_sub_cancel_left,
      ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hP_pos.posSemidef.conjTranspose_mul_mul_same
      (Matrix.fromCols witnessStateMat witnessInputMat)
  have hQ_le4 : liftToQ witnessStateMat witnessInputMat witnessRiccatiP ≤
      ((2 : ℝ) ^ 2) • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) := by
    refine posSemidef_of_isSymm_of_forall_dotProduct_nonneg' ?_ fun v ↦ ?_
    · rw [liftToQ_def, Matrix.IsSymm]
      simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
        Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose,
        hP_pos.isHermitian.isSymm.eq, Matrix.mul_assoc]
    · set M := Matrix.fromCols witnessStateMat witnessInputMat
      have hquad_M : v ⬝ᵥ ((Mᵀ * witnessRiccatiP * M) *ᵥ v) =
          v (Sum.inl 1) ^ 2 + 2 * v (Sum.inr 0) ^ 2 := by
        have h1 : v ⬝ᵥ ((Mᵀ * witnessRiccatiP * M) *ᵥ v) =
            (M *ᵥ v) ⬝ᵥ (witnessRiccatiP *ᵥ (M *ᵥ v)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
        rw [h1]
        simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.fromCols, witnessStateMat, witnessInputMat, witnessRiccatiP]
        ring
      rw [liftToQ_def, Matrix.sub_mulVec, dotProduct_sub, Matrix.add_mulVec, dotProduct_add,
        hquad_M]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
      norm_num
      nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inl 1)),
        sq_nonneg (v (Sum.inr 0))]
  have hM2 : InModelClass 2 witnessStateMat witnessInputMat :=
    ⟨by norm_num, liftToQ witnessStateMat witnessInputMat witnessRiccatiP, hQ_ge1, hQ_le4,
      isQRiccatiSol_liftToQ_of_isStandardDARE hP_dare⟩
  have hsmall : 2 * (2 : ℝ) ^ 2 * (1 / 128) * (1 / 128 + 2) < 1 := by norm_num
  have halpha : 0 < dualControlGainCoeff 2 (1 / 128) 10 := by
    rw [dualControlGainCoeff_def]; norm_num
  have hnorm : ‖Matrix.fromCols witnessStateMat witnessInputMat -
      Matrix.fromCols witnessStateMat witnessInputMat *
        (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)⁻¹‖ ≤ 1 / 128 := by
    rw [inv_one, Matrix.mul_one, sub_self, norm_zero]
    norm_num
  obtain ⟨Qt, hQt1, hQt_data, hKt_bound⟩ :=
    dataDriven_riccati_single_step_bound (by norm_num) hsmall hM2 hP_pos.posSemidef hP_dare
      Matrix.PosDef.one (Matrix.fromCols witnessStateMat witnessInputMat) hnorm
  exact ⟨hP_pos, hP_dare, hM2, hsmall, halpha, Qt, hQt1, hQt_data, hKt_bound⟩

end NonVacuityWitness

/-! ### Formalization Note Counterexamples (`lem:Ricpert0` and `thm:main`) -/

section ErrataCounterexamples

/-- **Counterexample for `lem:Ricpert0` (`main.tex` line 460)**:
When the omitted upper bound $P \preceq \beta^2 I$ is dropped from Lemma 3, taking
$n = m = \mathrm{Fin}\ 1$, $\beta = 2$, $\rho = 1$, $\Sigma = I$, $Q = I$,
$\hat\Sigma = \tilde\Sigma = \begin{bmatrix} 1 & 0 \end{bmatrix}$, and $P = 100 I$ satisfies every
stated hypothesis of Lemma 3 while violating
$\hat\Sigma^\top P \hat\Sigma \preceq \Sigma Q \Sigma + (\beta^2 \rho(\rho + 2) - 1)\Sigma^2$. -/
theorem counterexample_riccati_perturbation_without_P_upper_bound :
    let beta : ℝ := 2
    let rho : ℝ := 1
    let Sigma : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let hatSigma : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromCols 1 0
    let tildeSigma : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromCols 1 0
    let P : Matrix (Fin 1) (Fin 1) ℝ := (100 : ℝ) • 1
    0 < beta ∧ 0 < rho ∧
    Sigma.PosSemidef ∧ P.PosSemidef ∧ Q.PosSemidef ∧
    (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ≤ Q ∧
    Q ≤ (beta ^ 2) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∧
    (hatSigma - tildeSigma)ᵀ * P * (hatSigma - tildeSigma) = Sigma * (Q - 1) * Sigma ∧
    tildeSigmaᵀ * tildeSigma ≤ (rho ^ 2) • (Sigma * Sigma) ∧
    ¬ (hatSigmaᵀ * P * hatSigma ≤
      Sigma * Q * Sigma + (beta ^ 2 * rho * (rho + 2) - 1) • (Sigma * Sigma)) := by
  dsimp only
  have hmulVec : ∀ v : Fin 1 ⊕ Fin 1 → ℝ,
      (Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ v =
        fun _ ↦ v (Sum.inl 0) := by
    intro v
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols]
  have hquad_hat : ∀ v : Fin 1 ⊕ Fin 1 → ℝ,
      v ⬝ᵥ (((Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ *
        Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ v) =
        v (Sum.inl 0) ^ 2 := by
    intro v
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hmulVec]
    simp [dotProduct, sq]
  refine ⟨by norm_num, by norm_num, Matrix.PosDef.posSemidef Matrix.PosDef.one,
    (Matrix.PosDef.posSemidef Matrix.PosDef.one).smul (by norm_num),
    Matrix.PosDef.posSemidef Matrix.PosDef.one, le_rfl, ?_, ?_, ?_, ?_⟩
  · refine posSemidef_of_isSymm_of_forall_dotProduct_nonneg' ?_ fun v ↦ ?_
    · ext i j; rcases i with i | i <;> rcases j with j | j <;>
        fin_cases i <;> fin_cases j <;> simp
    · simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
      norm_num
      nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inr 0))]
  · simp
  · refine posSemidef_of_isSymm_of_forall_dotProduct_nonneg' ?_ fun v ↦ ?_
    · rw [Matrix.IsSymm]
      simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_one, Matrix.transpose_transpose]
    · rw [Matrix.sub_mulVec, dotProduct_sub, hquad_hat]
      simp only [one_pow, one_smul, Matrix.one_mul, Matrix.one_mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_one]
      nlinarith [sq_nonneg (v (Sum.inr 0))]
  · intro hle
    have hquad := quadForm_le_of_le hle (fun i : Fin 1 ⊕ Fin 1 ↦ match i with
      | Sum.inl 0 => 1
      | Sum.inr 0 => 0)
    rw [quadForm_def, quadForm_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_hat] at hquad
    simp only [Matrix.add_mulVec, Matrix.one_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one] at hquad
    norm_num at hquad

/-- **Counterexample for `thm:main` (`main.tex` lines 264–282)**:
When the omitted regime assumption $\gamma > \beta$ is dropped from Corollary 2, taking
$n = m = \mathrm{Fin}\ 1$, $A = 0$, $B = 0$, $\beta = 3$, $P = I$, $\rho = 0$, $\gamma = 1/2$,
$\lambda = 1/2$, $\Sigma_0 = I$, $t_0 = 0$, $T = 1$, $x_0 = 1$, and $x_t = u_t = \epsilon_t =
w_t = 0$ for $t \ge 1$ (with $u_0 = \epsilon_0 = w_0 = 0$ and $Q_t = I$) satisfies every stated
hypothesis of Corollary 2 (`alpha = 323/35 > 0`), yet the $\ell_2$-gain inequality fails:
$\mathrm{LHS} = 1 > 35/323 = \mathrm{RHS}$. -/
theorem counterexample_adaptive_lqr_gain_without_gamma_gt_beta :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let beta : ℝ := 3
    let rho : ℝ := 0
    let gamma : ℝ := 1 / 2
    let lam : ℝ := 1 / 2
    let Sigma0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let x : ℕ → Fin 1 → ℝ := fun t ↦ if t = 0 then ![1] else 0
    let w : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    let u : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    let eps : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    let Q : ℕ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun _ ↦ 1
    InModelClass beta A B ∧
    P.PosDef ∧
    IsStandardDARE A B P ∧
    0 < beta ∧ 0 ≤ rho ∧ 0 < gamma ∧
    2 * beta ^ 2 * rho * (rho + 2) < 1 ∧
    (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t + w t) ∧
    (∀ t, u t = optimalBlockGain (Q t) *ᵥ x t + eps t) ∧
    (∀ t, 1 ≤ Q t) ∧
    (∀ t, IsDataDrivenRiccatiSol (empCov lam Sigma0 x u t) (empCrossCov lam x u t) (Q t)) ∧
    (∀ t, 0 ≤ t →
      ‖Matrix.fromCols A B - empCrossCov lam x u t * (empCov lam Sigma0 x u t)⁻¹‖ ≤ rho) ∧
    0 < dualControlGainCoeff beta rho gamma ∧
    ¬ (∑ t ∈ Finset.Ico 0 1,
        (x t ⬝ᵥ x t + (optimalBlockGain (Q t) *ᵥ x t) ⬝ᵥ (optimalBlockGain (Q t) *ᵥ x t)) ≤
      (dualControlGainCoeff beta rho gamma)⁻¹ * quadForm P (x 0) +
        (gamma ^ 2 / dualControlGainCoeff beta rho gamma) *
          ∑ t ∈ Finset.Ico 0 1, ((B *ᵥ eps t + w t) ⬝ᵥ (B *ᵥ eps t + w t))) := by
  dsimp only
  have hopt1 : optimalBlockGain (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = 0 := by
    have h21 : Matrix.toBlocks₂₁ (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = 0 := by
      ext i j; simp [Matrix.toBlocks₂₁]
    rw [optimalBlockGain_def, h21, Matrix.mul_zero, neg_zero]
  have hQ_ric : IsQRiccatiSol (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
    rw [isQRiccatiSol_def]
    simp
  have hM3 : InModelClass 3 (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine ⟨by norm_num, 1, le_rfl, ?_, hQ_ric⟩
    refine posSemidef_of_isSymm_of_forall_dotProduct_nonneg' ?_ fun v ↦ ?_
    · ext i j; rcases i with i | i <;> rcases j with j | j <;>
        fin_cases i <;> fin_cases j <;> simp
    · simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
      norm_num
      nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inr 0))]
  have hP_dare : IsStandardDARE (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [isStandardDARE_def, Matrix.riccatiStep_def]
    simp
  have houter_zero : ∀ v : Fin 1 ⊕ Fin 1 → ℝ, outerProd (0 : Fin 1 → ℝ) v = 0 := by
    intro v; ext i j; simp [outerProd_apply]
  have hcross_zero : ∀ t, empCrossCov (1 / 2)
      (fun t : ℕ ↦ if t = 0 then (![1] : Fin 1 → ℝ) else 0)
      (fun _ : ℕ ↦ (0 : Fin 1 → ℝ)) t = 0 := by
    intro t
    rw [empCrossCov_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [houter_zero, smul_zero]
  have hcols_zero : Matrix.fromCols (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    ext i j; rcases j with j | j <;> simp [Matrix.fromCols]
  refine ⟨hM3, Matrix.PosDef.one, hP_dare, by norm_num, le_rfl, by norm_num, by norm_num,
    ?_, ?_, fun _ ↦ le_rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    simp
  · intro t
    simp [hopt1]
  · intro t
    rw [isDataDrivenRiccatiSol_def, hcross_zero t]
    simp
  · intro t _
    rw [hcross_zero t, hcols_zero]
    simp
  · rw [dualControlGainCoeff_def]
    norm_num
  · rw [dualControlGainCoeff_def, hopt1]
    simp
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2312_06014
