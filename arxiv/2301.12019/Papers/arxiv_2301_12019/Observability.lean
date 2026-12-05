module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Aretz, Peng Chen, Denise Degen,
   Karen Veroy, "A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian
   Inverse Problems", arXiv:2301.12019, https://arxiv.org/abs/2301.12019. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12019.ProblemSetting

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Posterior Eigenvalue Bounds and Parameter Restriction

This module formalizes Sections 3.1 and 3.2 of
*A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian Inverse Problems*
(`arXiv:2301.12019`):

1. **Optimal experimental design (OED) utility criteria and spectral decomposition**: `aOedValue`
   (trace), `dOedValue` (determinant), and `eOedValue` (spectral radius / largest eigenvalue) of
   the posterior covariance matrix $\Sigma_{\mathrm{post}}^{L, \theta}$, together with the
   orthonormal-eigenvector inverse eigenvalue identity
   $(\lambda_L^{\theta, m})^{-1} = \sigma^{-2} \|G_{L, \theta}(\psi_m)\|_{\Sigma_L^{-1}}^2 +
   \|\psi_m\|_{\Sigma_{\mathrm{pr}}^{-1}}^2$.
2. **Parameter-to-observable observability coefficient and posterior eigenvalue upper bound**:
   `paramObsCoef` ($\beta_G(\theta)$), its nonnegativity and variational inequality, the main
   posterior eigenvalue upper bound
   $\lambda_L^{\theta, m} \le (\sigma^{-2} \beta_G(\theta)^2 + 1)^{-1}
   \lambda_{\max}(\Sigma_{\mathrm{pr}})$,
   corollaries for E-, A-, and D-OED, and the uniform hyperparameter bound over $\mathcal{P}$.
3. **Parameter restriction and state-space observability factorization**: rank-nullity vanishing
   $\beta_G(\theta) = 0$ whenever $K < M$, subspace-restricted observability
   `paramObsCoefOnSubspace`, achievable state subspace `stateSubspace` ($\mathcal{W}_\theta$),
   state-space observability coefficient `stateObsCoef` ($\beta_{L|\mathcal{W}}(\theta)$),
   minimal parameter-to-state sensitivity `stateSensitivityMin` ($\underline{\eta}(\theta)$),
   and the factorization inequality
   $\beta_G(\theta) \ge \beta_{L|\mathcal{W}}(\theta)\,\underline{\eta}(\theta)$.

## Main declarations

* `Papers.arxiv_2301_12019.aOedValue`, `Papers.arxiv_2301_12019.dOedValue`,
  `Papers.arxiv_2301_12019.eOedValue`
* `Papers.arxiv_2301_12019.inv_eigenvalue_postCov_eq`,
  `Papers.arxiv_2301_12019.paramObsCoef`,
  `Papers.arxiv_2301_12019.paramObsCoef_mul_priorNorm_le`,
  `Papers.arxiv_2301_12019.eigenvalue_postCov_le`,
  `Papers.arxiv_2301_12019.eOedValue_postCov_le`,
  `Papers.arxiv_2301_12019.aOedValue_postCov_le`,
  `Papers.arxiv_2301_12019.dOedValue_postCov_le`,
  `Papers.arxiv_2301_12019.eOedValue_postCov_uniform_le`
* `Papers.arxiv_2301_12019.paramObsCoef_eq_zero_of_lt`,
  `Papers.arxiv_2301_12019.paramObsCoefOnSubspace`,
  `Papers.arxiv_2301_12019.stateSubspace`,
  `Papers.arxiv_2301_12019.stateObsCoef`,
  `Papers.arxiv_2301_12019.stateSensitivityMin`,
  `Papers.arxiv_2301_12019.stateObsCoef_mul_stateSensitivityMin_le_paramObsCoef`

## Source correspondence

* Section 3.1: A-, D-, and E-OED criteria,
  `\eqref{eq:Bayes:eigenvalue:equality}`, `\eqref{def:Bayes:paratoobsinfsup}`, and the posterior
  eigenvalue bound.
* Section 3.2: rank-nullity vanishing for $K < M$,
  parameter subspace restriction, `\eqref{eq:Bayes:paratoobsinfsup:lower}`, and
  `\eqref{def:Bayes:obsinfsup}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2301_12019

/-! ### 1. OED Criteria and Posterior Eigenvalue Upper Bound -/

section Eigenvalues

variable {K M : ℕ}

/-- A-OED utility criterion `trace(Σ_post)`. -/
def aOedValue (SigmaPost : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  Matrix.trace SigmaPost

theorem aOedValue_def (SigmaPost : Matrix (Fin M) (Fin M) ℝ) :
    aOedValue SigmaPost = Matrix.trace SigmaPost := rfl

/-- D-OED utility criterion `det(Σ_post)`. -/
def dOedValue (SigmaPost : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  Matrix.det SigmaPost

theorem dOedValue_def (SigmaPost : Matrix (Fin M) (Fin M) ℝ) :
    dOedValue SigmaPost = Matrix.det SigmaPost := rfl

/-- E-OED utility criterion `λ_max(Σ_post)` for a positive-definite covariance matrix on
`Fin (m + 1)`. -/
noncomputable def eOedValue {m : ℕ} (SigmaPost : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hS : SigmaPost.PosDef) : ℝ :=
  hS.1.eigenvalues₀ 0

theorem eOedValue_def {m : ℕ} (SigmaPost : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hS : SigmaPost.PosDef) : eOedValue SigmaPost hS = hS.1.eigenvalues₀ 0 := rfl

theorem eigenvalues₀_pos_of_posDef {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosDef)
    (i : Fin (Fintype.card (Fin M))) : 0 < hS.1.eigenvalues₀ i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M)))
  have heq : hS.1.eigenvalues₀ i = hS.1.eigenvalues (e i) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [heq]
  exact hS.eigenvalues_pos (e i)

theorem aOedValue_eq_sum_eigenvalues₀ {SigmaPost : Matrix (Fin M) (Fin M) ℝ}
    (hS : SigmaPost.PosDef) :
    aOedValue SigmaPost = ∑ i : Fin (Fintype.card (Fin M)), hS.1.eigenvalues₀ i := by
  rw [aOedValue_def, hS.1.trace_eq_sum_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M)))
  refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
  simp [Matrix.IsHermitian.eigenvalues, e]

theorem dOedValue_eq_prod_eigenvalues₀ {SigmaPost : Matrix (Fin M) (Fin M) ℝ}
    (hS : SigmaPost.PosDef) :
    dOedValue SigmaPost = ∏ i : Fin (Fintype.card (Fin M)), hS.1.eigenvalues₀ i := by
  rw [dOedValue_def, hS.1.det_eq_prod_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M)))
  refine Fintype.prod_equiv e.symm _ _ fun i ↦ ?_
  simp [Matrix.IsHermitian.eigenvalues, e]

/-- Inverse eigenvalue identity for any unit eigenvector `ψ` of `Σ_post^{L, θ}`:
`λ⁻¹ = σ⁻² ‖G_mat ψ‖_{Σ_L⁻¹}² + ‖ψ‖_{Σ_pr⁻¹}²`. -/
theorem inv_eigenvalue_postCov_eq {σSq : ℝ} (hσ : 0 < σSq)
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (Gmat : Matrix (Fin K) (Fin M) ℝ) {lam : ℝ} {ψ : Fin M → ℝ}
    (hunit : ψ ⬝ᵥ ψ = 1)
    (heig : postCov σSq SigmaL SigmaPr Gmat *ᵥ ψ = lam • ψ) :
    lam⁻¹ = (1 / σSq) * dataNorm SigmaL (Gmat *ᵥ ψ) ^ 2 + priorNorm SigmaPr ψ ^ 2 := by
  set SigmaPost := postCov σSq SigmaL SigmaPr Gmat
  set P := postPrecision σSq SigmaL SigmaPr Gmat
  have hSigmaPost : SigmaPost.PosDef := posDef_postCov hσ hSigmaL hSigmaPr Gmat
  have hP : P.PosDef := posDef_postPrecision hσ hSigmaL hSigmaPr Gmat
  have hψne : ψ ≠ 0 := by
    intro h0
    simp [h0] at hunit
  have hlam_pos : 0 < lam := by
    have h1 : ψ ⬝ᵥ (SigmaPost *ᵥ ψ) = lam := by
      rw [heig, dotProduct_smul, smul_eq_mul, hunit, mul_one]
    rw [← h1]
    exact hSigmaPost.dotProduct_mulVec_pos hψne
  have hPψ : P *ᵥ ψ = lam⁻¹ • ψ := by
    have hmul : P *ᵥ (SigmaPost *ᵥ ψ) = lam • (P *ᵥ ψ) := by
      rw [heig, Matrix.mulVec_smul]
    have hinv : P * SigmaPost = 1 := by
      dsimp [SigmaPost]
      rw [postCov_def]
      exact Matrix.mul_nonsing_inv P (Ne.isUnit hP.det_pos.ne')
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at hmul
    calc P *ᵥ ψ = lam⁻¹ • (lam • (P *ᵥ ψ)) := by
          rw [smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
      _ = lam⁻¹ • ψ := by rw [← hmul]
  have hquad : ψ ⬝ᵥ (P *ᵥ ψ) = lam⁻¹ := by
    rw [hPψ, dotProduct_smul, smul_eq_mul, hunit, mul_one]
  rw [← hquad, sq_dataNorm hSigmaL, sq_priorNorm hSigmaPr]
  simp only [P, postPrecision_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, dataInner_apply, priorInner_apply]
  have hG : ψ ⬝ᵥ ((Gmatᵀ * SigmaL⁻¹ * Gmat) *ᵥ ψ) =
      (Gmat *ᵥ ψ) ⬝ᵥ (SigmaL⁻¹ *ᵥ (Gmat *ᵥ ψ)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  rw [hG]

/-- Parameter-to-observable observability coefficient
`β_G(θ) := inf_{u ≠ 0} ‖G_{L, θ}(u)‖_{Σ_L⁻¹} / ‖u‖_{Σ_pr⁻¹}`. -/
noncomputable def paramObsCoef (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (G : (Fin M → ℝ) →L[ℝ] (Fin K → ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ u : Fin M → ℝ, u ≠ 0 ∧ r = dataNorm SigmaL (G u) / priorNorm SigmaPr u}

theorem paramObsCoef_def (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (G : (Fin M → ℝ) →L[ℝ] (Fin K → ℝ)) :
    paramObsCoef SigmaL SigmaPr G =
      sInf {r : ℝ | ∃ u : Fin M → ℝ, u ≠ 0 ∧ r = dataNorm SigmaL (G u) / priorNorm SigmaPr u} := rfl

theorem paramObsCoef_nonneg (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (G : (Fin M → ℝ) →L[ℝ] (Fin K → ℝ)) :
    0 ≤ paramObsCoef SigmaL SigmaPr G := by
  rw [paramObsCoef_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦
    hr ▸ div_nonneg (dataNorm_nonneg _ _) (priorNorm_nonneg _ _)

private lemma bddBelow_paramObsCoef_set (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (G : (Fin M → ℝ) →L[ℝ] (Fin K → ℝ)) :
    BddBelow {r : ℝ | ∃ u : Fin M → ℝ, u ≠ 0 ∧ r = dataNorm SigmaL (G u) / priorNorm SigmaPr u} :=
  ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ div_nonneg (dataNorm_nonneg _ _) (priorNorm_nonneg _ _)⟩

/-- Variational inequality `β_G(θ) ‖u‖_{Σ_pr⁻¹} ≤ ‖G_{L, θ}(u)‖_{Σ_L⁻¹}` for all `u`. -/
theorem paramObsCoef_mul_priorNorm_le {SigmaL : Matrix (Fin K) (Fin K) ℝ}
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (G : (Fin M → ℝ) →L[ℝ] (Fin K → ℝ)) (u : Fin M → ℝ) :
    paramObsCoef SigmaL SigmaPr G * priorNorm SigmaPr u ≤ dataNorm SigmaL (G u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hpr_pos : 0 < priorNorm SigmaPr u := priorNorm_pos hSigmaPr hu
    rw [← le_div_iff₀ hpr_pos, paramObsCoef_def]
    exact csInf_le (bddBelow_paramObsCoef_set SigmaL SigmaPr G) ⟨u, hu, rfl⟩

theorem le_paramObsCoef_of_forall {m : ℕ} (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (G : (Fin (m + 1) → ℝ) →L[ℝ] (Fin K → ℝ)) {c : ℝ}
    (hc : ∀ u : Fin (m + 1) → ℝ, u ≠ 0 → c * priorNorm SigmaPr u ≤ dataNorm SigmaL (G u)) :
    c ≤ paramObsCoef SigmaL SigmaPr G := by
  let u₀ : Fin (m + 1) → ℝ := Pi.single 0 1
  have hu₀ : u₀ ≠ 0 := by simp [u₀]
  have hne : {r : ℝ | ∃ u : Fin (m + 1) → ℝ,
      u ≠ 0 ∧ r = dataNorm SigmaL (G u) / priorNorm SigmaPr u}.Nonempty :=
    ⟨dataNorm SigmaL (G u₀) / priorNorm SigmaPr u₀, u₀, hu₀, rfl⟩
  rw [paramObsCoef_def]
  refine le_csInf hne ?_
  rintro r ⟨u, hu, rfl⟩
  exact (le_div_iff₀ (priorNorm_pos hSigmaPr hu)).mpr (hc u hu)

/-- **Main posterior eigenvalue upper bound** (Section 3.1): for every index `i`,
`λ_L^{θ, i} ≤ ((1 / σ²) * β_G(θ)² + 1)⁻¹ * λ_max(Σ_pr)`. -/
theorem eigenvalue_postCov_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m p : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ)
    (i : Fin (Fintype.card (Fin (m + 1)))) :
    let G := paramToObsMap obs stateMap θ
    let Gmat := paramToObsMatrix obs stateMap θ
    (posDef_postCov hσ hSigmaL hSigmaPr Gmat).1.eigenvalues₀ i ≤
      ((1 / σSq) * paramObsCoef SigmaL SigmaPr G ^ 2 + 1)⁻¹ * hSigmaPr.1.eigenvalues₀ 0 := by
  intro G Gmat
  set hSigmaPost := posDef_postCov hσ hSigmaL hSigmaPr Gmat
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
  let j : Fin (m + 1) := e i
  have heig_eq : hSigmaPost.1.eigenvalues₀ i = hSigmaPost.1.eigenvalues j := by
    simp [Matrix.IsHermitian.eigenvalues, j, e]
  let ψ : Fin (m + 1) → ℝ := ⇑(hSigmaPost.1.eigenvectorBasis j)
  have hψnorm : ‖hSigmaPost.1.eigenvectorBasis j‖ = 1 :=
    hSigmaPost.1.eigenvectorBasis.norm_eq_one j
  have hψdot : ψ ⬝ᵥ ψ = 1 := by
    have hsq : ‖hSigmaPost.1.eigenvectorBasis j‖ ^ 2 = 1 := by rw [hψnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [ψ, dotProduct, sq] using hsq
  have hinv_eq := inv_eigenvalue_postCov_eq hσ hSigmaL hSigmaPr Gmat hψdot
    (hSigmaPost.1.mulVec_eigenvectorBasis j)
  have hGu : Gmat *ᵥ ψ = G ψ := paramToObsMatrix_mulVec obs stateMap θ ψ
  rw [hGu] at hinv_eq
  have hβ_le : paramObsCoef SigmaL SigmaPr G * priorNorm SigmaPr ψ ≤ dataNorm SigmaL (G ψ) :=
    paramObsCoef_mul_priorNorm_le hSigmaPr G ψ
  have hβ_sq : paramObsCoef SigmaL SigmaPr G ^ 2 * priorNorm SigmaPr ψ ^ 2 ≤
      dataNorm SigmaL (G ψ) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (paramObsCoef_nonneg _ _ _) (priorNorm_nonneg _ _)) hβ_le 2
  have hpr_low : (hSigmaPr.1.eigenvalues₀ 0)⁻¹ ≤ priorNorm SigmaPr ψ ^ 2 := by
    simpa [hψdot] using inv_maxEigenvalue_mul_dotProduct_le_sq_priorNorm hSigmaPr ψ
  have hLamPrPos : 0 < hSigmaPr.1.eigenvalues₀ 0 := eigenvalues₀_pos_of_posDef hSigmaPr 0
  have hfactor_pos : 0 < (1 / σSq) * paramObsCoef SigmaL SigmaPr G ^ 2 + 1 := by positivity
  have hinv_ge :
      ((1 / σSq) * paramObsCoef SigmaL SigmaPr G ^ 2 + 1) * (hSigmaPr.1.eigenvalues₀ 0)⁻¹ ≤
      (hSigmaPost.1.eigenvalues j)⁻¹ := by
    calc ((1 / σSq) * paramObsCoef SigmaL SigmaPr G ^ 2 + 1) * (hSigmaPr.1.eigenvalues₀ 0)⁻¹
        ≤ ((1 / σSq) * paramObsCoef SigmaL SigmaPr G ^ 2 + 1) * priorNorm SigmaPr ψ ^ 2 :=
            mul_le_mul_of_nonneg_left hpr_low hfactor_pos.le
      _ = (1 / σSq) * (paramObsCoef SigmaL SigmaPr G ^ 2 * priorNorm SigmaPr ψ ^ 2) +
            priorNorm SigmaPr ψ ^ 2 := by
            ring
      _ ≤ (1 / σSq) * dataNorm SigmaL (G ψ) ^ 2 + priorNorm SigmaPr ψ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hβ_sq (one_div_pos.mpr hσ).le) le_rfl
      _ = (hSigmaPost.1.eigenvalues j)⁻¹ := hinv_eq.symm
  rw [heig_eq]
  have hrec := inv_anti₀ (mul_pos hfactor_pos (inv_pos.mpr hLamPrPos)) hinv_ge
  rwa [inv_inv, mul_inv, inv_inv] at hrec

/-- E-OED upper bound: `λ_max(Σ_post^{L, θ}) ≤ ((1 / σ²) * β_G(θ)² + 1)⁻¹ * λ_max(Σ_pr)`. -/
theorem eOedValue_postCov_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m p : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    let G := paramToObsMap obs stateMap θ
    let Gmat := paramToObsMatrix obs stateMap θ
    let SigmaPost := postCov σSq SigmaL SigmaPr Gmat
    eOedValue SigmaPost (posDef_postCov hσ hSigmaL hSigmaPr Gmat) ≤
      ((1 / σSq) * paramObsCoef SigmaL SigmaPr G ^ 2 + 1)⁻¹ * hSigmaPr.1.eigenvalues₀ 0 :=
  eigenvalue_postCov_le hσ hSigmaL hSigmaPr obs stateMap θ 0

/-- A-OED upper bound:
`trace(Σ_post^{L, θ}) ≤ (m + 1) * ((1 / σ²) * β_G(θ)² + 1)⁻¹ * λ_max(Σ_pr)`. -/
theorem aOedValue_postCov_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m p : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    let G := paramToObsMap obs stateMap θ
    let Gmat := paramToObsMatrix obs stateMap θ
    let SigmaPost := postCov σSq SigmaL SigmaPr Gmat
    aOedValue SigmaPost ≤ (m + 1 : ℝ) *
      (((1 / σSq) * paramObsCoef SigmaL SigmaPr G ^ 2 + 1)⁻¹ * hSigmaPr.1.eigenvalues₀ 0) := by
  intro G Gmat _
  rw [aOedValue_eq_sum_eigenvalues₀ (posDef_postCov hσ hSigmaL hSigmaPr Gmat)]
  have hsum :
      ∑ i : Fin (Fintype.card (Fin (m + 1))),
        (posDef_postCov hσ hSigmaL hSigmaPr Gmat).1.eigenvalues₀ i ≤
      ∑ _ : Fin (Fintype.card (Fin (m + 1))),
        (((1 / σSq) * paramObsCoef SigmaL SigmaPr G ^ 2 + 1)⁻¹ * hSigmaPr.1.eigenvalues₀ 0) :=
    Finset.sum_le_sum fun i _ ↦ eigenvalue_postCov_le hσ hSigmaL hSigmaPr obs stateMap θ i
  simpa [Finset.sum_const, nsmul_eq_mul] using hsum

/-- D-OED upper bound:
`det(Σ_post^{L, θ}) ≤ (((1 / σ²) * β_G(θ)² + 1)⁻¹ * λ_max(Σ_pr))^(m + 1)`. -/
theorem dOedValue_postCov_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m p : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    let G := paramToObsMap obs stateMap θ
    let Gmat := paramToObsMatrix obs stateMap θ
    let SigmaPost := postCov σSq SigmaL SigmaPr Gmat
    dOedValue SigmaPost ≤
      (((1 / σSq) * paramObsCoef SigmaL SigmaPr G ^ 2 + 1)⁻¹ *
        hSigmaPr.1.eigenvalues₀ 0) ^ (m + 1) := by
  intro G Gmat _
  set hSigmaPost := posDef_postCov hσ hSigmaL hSigmaPr Gmat
  rw [dOedValue_eq_prod_eigenvalues₀ hSigmaPost]
  have hprod :
      ∏ i : Fin (Fintype.card (Fin (m + 1))), hSigmaPost.1.eigenvalues₀ i ≤
      ∏ _ : Fin (Fintype.card (Fin (m + 1))),
        (((1 / σSq) * paramObsCoef SigmaL SigmaPr G ^ 2 + 1)⁻¹ * hSigmaPr.1.eigenvalues₀ 0) :=
    Finset.prod_le_prod₀
      (fun i _ ↦ (eigenvalues₀_pos_of_posDef hSigmaPost i).le)
      (fun i _ ↦ eigenvalue_postCov_le hσ hSigmaL hSigmaPr obs stateMap θ i)
  simpa [Finset.prod_const] using hprod

/-- Uniform hyperparameter E-OED bound over `P`: if `0 ≤ βMin ≤ β_G(θ)` for all `θ ∈ P`, then
`λ_max(Σ_post^{L, θ}) ≤ ((1 / σ²) * βMin² + 1)⁻¹ * λ_max(Σ_pr)` for all `θ ∈ P`. -/
theorem eOedValue_postCov_uniform_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m p : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    {P : Set (Fin p → ℝ)} {βMin : ℝ} (hβMin_nonneg : 0 ≤ βMin)
    (hβMin : ∀ θ ∈ P, βMin ≤ paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ))
    {θ : Fin p → ℝ} (hθ : θ ∈ P) :
    let Gmat := paramToObsMatrix obs stateMap θ
    let SigmaPost := postCov σSq SigmaL SigmaPr Gmat
    eOedValue SigmaPost (posDef_postCov hσ hSigmaL hSigmaPr Gmat) ≤
      ((1 / σSq) * βMin ^ 2 + 1)⁻¹ * hSigmaPr.1.eigenvalues₀ 0 := by
  intro _ _
  have hbase := eOedValue_postCov_le hσ hSigmaL hSigmaPr obs stateMap θ
  have hβθ := hβMin θ hθ
  have hsq : βMin ^ 2 ≤ paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) ^ 2 :=
    pow_le_pow_left₀ hβMin_nonneg hβθ 2
  have hden_pos : 0 < (1 / σSq) * βMin ^ 2 + 1 := by positivity
  have hden_le : (1 / σSq) * βMin ^ 2 + 1 ≤
      (1 / σSq) * paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) ^ 2 + 1 :=
    add_le_add (mul_le_mul_of_nonneg_left hsq (one_div_pos.mpr hσ).le) le_rfl
  have hinv_le := inv_anti₀ hden_pos hden_le
  have hLamPrPos : 0 < hSigmaPr.1.eigenvalues₀ 0 := eigenvalues₀_pos_of_posDef hSigmaPr 0
  exact hbase.trans (mul_le_mul_of_nonneg_right hinv_le hLamPrPos.le)

end Eigenvalues

/-! ### 2. Parameter Restriction and State-Space Observability Factorization -/

section ParameterReduction

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {K M p : ℕ}

/-- Underdetermined vanishing: when `K < M` (fewer sensors than parameter dimensions), the
parameter-to-observable observability coefficient `β_G(θ)` vanishes identically. -/
theorem paramObsCoef_eq_zero_of_lt (hKM : K < M)
    (SigmaL : Matrix (Fin K) (Fin K) ℝ) {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (G : (Fin M → ℝ) →L[ℝ] (Fin K → ℝ)) :
    paramObsCoef SigmaL SigmaPr G = 0 := by
  let Glin : (Fin M → ℝ) →ₗ[ℝ] (Fin K → ℝ) := G
  have hrk := LinearMap.finrank_range_add_finrank_ker Glin
  have hrange : Module.finrank ℝ (LinearMap.range Glin) ≤ K := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range Glin)
  have hdom : Module.finrank ℝ (Fin M → ℝ) = M := Module.finrank_fin_fun ℝ
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Glin) := by omega
  have hker_nontriv : Nontrivial (LinearMap.ker Glin) :=
    Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨u, hu_mem⟩, hu_ne⟩ := exists_ne (0 : LinearMap.ker Glin)
  have hu : u ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
  have hGu : G u = 0 := LinearMap.mem_ker.mp hu_mem
  have hpr_pos : 0 < priorNorm SigmaPr u := priorNorm_pos hSigmaPr hu
  have hzero_mem : (0 : ℝ) ∈
      {r : ℝ | ∃ v : Fin M → ℝ, v ≠ 0 ∧ r = dataNorm SigmaL (G v) / priorNorm SigmaPr v} := by
    refine ⟨u, hu, ?_⟩
    simp [hGu]
  apply le_antisymm
  · rw [paramObsCoef_def]
    exact csInf_le (bddBelow_paramObsCoef_set SigmaL SigmaPr G) hzero_mem
  · exact paramObsCoef_nonneg SigmaL SigmaPr G

/-- Parameter-to-observable observability coefficient restricted to a subspace `U ≤ ℝ^M`. -/
noncomputable def paramObsCoefOnSubspace (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (G : (Fin M → ℝ) →L[ℝ] (Fin K → ℝ))
    (U : Submodule ℝ (Fin M → ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ U, u ≠ 0 ∧ r = dataNorm SigmaL (G u) / priorNorm SigmaPr u}

theorem paramObsCoefOnSubspace_def (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (G : (Fin M → ℝ) →L[ℝ] (Fin K → ℝ))
    (U : Submodule ℝ (Fin M → ℝ)) :
    paramObsCoefOnSubspace SigmaL SigmaPr G U =
      sInf {r : ℝ | ∃ u ∈ U, u ≠ 0 ∧ r = dataNorm SigmaL (G u) / priorNorm SigmaPr u} := rfl

theorem paramObsCoef_le_paramObsCoefOnSubspace (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (G : (Fin M → ℝ) →L[ℝ] (Fin K → ℝ))
    {U : Submodule ℝ (Fin M → ℝ)} (hU : Nontrivial U) :
    paramObsCoef SigmaL SigmaPr G ≤ paramObsCoefOnSubspace SigmaL SigmaPr G U := by
  obtain ⟨⟨u₀, hu₀_mem⟩, hu₀_ne⟩ := exists_ne (0 : U)
  have hu₀ : u₀ ≠ 0 := fun h ↦ hu₀_ne (Subtype.ext h)
  have hne : {r : ℝ | ∃ u ∈ U, u ≠ 0 ∧ r = dataNorm SigmaL (G u) / priorNorm SigmaPr u}.Nonempty :=
    ⟨dataNorm SigmaL (G u₀) / priorNorm SigmaPr u₀, u₀, hu₀_mem, hu₀, rfl⟩
  rw [paramObsCoef_def, paramObsCoefOnSubspace_def]
  exact csInf_le_csInf (bddBelow_paramObsCoef_set SigmaL SigmaPr G) hne
    (fun r ⟨u, _, hu, hr⟩ ↦ ⟨u, hu, hr⟩)

/-- Achievable state space `W_θ := {x_θ(u) ∈ X : u ∈ ℝ^M}` as a linear subspace of `X`. -/
def stateSubspace (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    Submodule ℝ X :=
  LinearMap.range (stateMap θ : (Fin M → ℝ) →ₗ[ℝ] X)

theorem stateSubspace_def (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    stateSubspace stateMap θ = LinearMap.range (stateMap θ : (Fin M → ℝ) →ₗ[ℝ] X) := rfl

@[simp]
theorem mem_stateSubspace_iff (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ)
    (x : X) : x ∈ stateSubspace stateMap θ ↔ ∃ u : Fin M → ℝ, stateMap θ u = x :=
  Iff.rfl

/-- State-space observability coefficient
`β_{L | W}(θ) := inf_{x ∈ W_θ \ {0}} ‖L x‖_{Σ_L⁻¹} / ‖x‖_X`. -/
noncomputable def stateObsCoef (SigmaL : Matrix (Fin K) (Fin K) ℝ) (obs : X →L[ℝ] (Fin K → ℝ))
    (W : Submodule ℝ X) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ W, x ≠ 0 ∧ r = dataNorm SigmaL (obs x) / ‖x‖}

theorem stateObsCoef_def (SigmaL : Matrix (Fin K) (Fin K) ℝ) (obs : X →L[ℝ] (Fin K → ℝ))
    (W : Submodule ℝ X) :
    stateObsCoef SigmaL obs W =
      sInf {r : ℝ | ∃ x ∈ W, x ≠ 0 ∧ r = dataNorm SigmaL (obs x) / ‖x‖} := rfl

theorem stateObsCoef_nonneg (SigmaL : Matrix (Fin K) (Fin K) ℝ) (obs : X →L[ℝ] (Fin K → ℝ))
    (W : Submodule ℝ X) : 0 ≤ stateObsCoef SigmaL obs W := by
  rw [stateObsCoef_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦
    hr ▸ div_nonneg (dataNorm_nonneg _ _) (norm_nonneg _)

private lemma bddBelow_stateObsCoef_set (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (obs : X →L[ℝ] (Fin K → ℝ)) (W : Submodule ℝ X) :
    BddBelow {r : ℝ | ∃ x ∈ W, x ≠ 0 ∧ r = dataNorm SigmaL (obs x) / ‖x‖} :=
  ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ div_nonneg (dataNorm_nonneg _ _) (norm_nonneg _)⟩

theorem stateObsCoef_mul_norm_le (SigmaL : Matrix (Fin K) (Fin K) ℝ) (obs : X →L[ℝ] (Fin K → ℝ))
    {W : Submodule ℝ X} {x : X} (hxW : x ∈ W) :
    stateObsCoef SigmaL obs W * ‖x‖ ≤ dataNorm SigmaL (obs x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [← le_div_iff₀ hx_pos, stateObsCoef_def]
    exact csInf_le (bddBelow_stateObsCoef_set SigmaL obs W) ⟨x, hxW, hx, rfl⟩

/-- Minimal parameter-to-state sensitivity `η̲(θ) := inf_{u ≠ 0} ‖x_θ(u)‖_X / ‖u‖_{Σ_pr⁻¹}`. -/
noncomputable def stateSensitivityMin (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u : Fin M → ℝ, u ≠ 0 ∧ r = ‖stateMap θ u‖ / priorNorm SigmaPr u}

theorem stateSensitivityMin_def (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    stateSensitivityMin SigmaPr stateMap θ =
      sInf {r : ℝ | ∃ u : Fin M → ℝ, u ≠ 0 ∧ r = ‖stateMap θ u‖ / priorNorm SigmaPr u} := rfl

theorem stateSensitivityMin_nonneg (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    0 ≤ stateSensitivityMin SigmaPr stateMap θ := by
  rw [stateSensitivityMin_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦
    hr ▸ div_nonneg (norm_nonneg _) (priorNorm_nonneg _ _)

private lemma bddBelow_stateSensitivityMin_set (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    BddBelow {r : ℝ | ∃ u : Fin M → ℝ, u ≠ 0 ∧ r = ‖stateMap θ u‖ / priorNorm SigmaPr u} :=
  ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ div_nonneg (norm_nonneg _) (priorNorm_nonneg _ _)⟩

theorem stateSensitivityMin_mul_priorNorm_le {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) (u : Fin M → ℝ) :
    stateSensitivityMin SigmaPr stateMap θ * priorNorm SigmaPr u ≤ ‖stateMap θ u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hpr_pos : 0 < priorNorm SigmaPr u := priorNorm_pos hSigmaPr hu
    rw [← le_div_iff₀ hpr_pos, stateSensitivityMin_def]
    exact csInf_le (bddBelow_stateSensitivityMin_set SigmaPr stateMap θ) ⟨u, hu, rfl⟩

/-- Factorization lower bound (Section 3.2): `β_{L | W}(θ) * η̲(θ) ≤ β_G(θ)`. -/
theorem stateObsCoef_mul_stateSensitivityMin_le_paramObsCoef
    (SigmaL : Matrix (Fin K) (Fin K) ℝ) {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    stateObsCoef SigmaL obs (stateSubspace stateMap θ) * stateSensitivityMin SigmaPr stateMap θ ≤
      paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hzero : stateSensitivityMin SigmaPr stateMap θ = 0 := by
      rw [stateSensitivityMin_def]
      have hempty : {r : ℝ | ∃ u : Fin 0 → ℝ,
          u ≠ 0 ∧ r = ‖stateMap θ u‖ / priorNorm SigmaPr u} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨u, hu, _⟩ ↦ hu (Subsingleton.elim u 0)
      rw [hempty, Real.sInf_empty]
    rw [hzero, mul_zero]
    exact paramObsCoef_nonneg _ _ _
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, (Nat.succ_pred_eq_of_pos hM).symm⟩
    refine le_paramObsCoef_of_forall SigmaL hSigmaPr (paramToObsMap obs stateMap θ) fun u _ ↦ ?_
    have hW : stateMap θ u ∈ stateSubspace stateMap θ :=
      (mem_stateSubspace_iff stateMap θ (stateMap θ u)).mpr ⟨u, rfl⟩
    have h1 := stateObsCoef_mul_norm_le SigmaL obs hW
    have h2 := stateSensitivityMin_mul_priorNorm_le hSigmaPr stateMap θ u
    calc stateObsCoef SigmaL obs (stateSubspace stateMap θ) *
          stateSensitivityMin SigmaPr stateMap θ * priorNorm SigmaPr u
        = stateObsCoef SigmaL obs (stateSubspace stateMap θ) *
            (stateSensitivityMin SigmaPr stateMap θ * priorNorm SigmaPr u) := by ring
      _ ≤ stateObsCoef SigmaL obs (stateSubspace stateMap θ) * ‖stateMap θ u‖ :=
            mul_le_mul_of_nonneg_left h2 (stateObsCoef_nonneg _ _ _)
      _ ≤ dataNorm SigmaL (obs (stateMap θ u)) := h1

end ParameterReduction

end Papers.arxiv_2301_12019
