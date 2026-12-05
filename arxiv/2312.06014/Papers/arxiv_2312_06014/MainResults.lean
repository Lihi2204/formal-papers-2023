module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Rantzer, "Linear Quadratic Dual
   Control", arXiv:2312.06014v2, https://arxiv.org/abs/2312.06014v2. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06014.RiccatiPerturbation

/-!
# Main Results: Single-Step Riccati Suboptimality and Finite $\ell_2$-Gain Bound

Formalization of Section 5 (`Main Results`, lines 209–282) and Section 6 (`Concluding remarks`,
lines 284–292) of Anders Rantzer, *Linear Quadratic Dual Control* (`arXiv:2312.06014v2`):

1. **Theorem 1 (`thm:dataRic`, lines 214–238, proof lines 512–550)**: Existence of a solution
   $Q_t \succeq I$ to the data-driven Riccati equation (`eqn:Bellmantau`) with minimizer $K_t$
   and single-step Bellman suboptimality bound
   $$I + K_t^\top K_t + (A + B K_t)^\top P (A + B K_t) \preceq
     \frac{1}{1 - 2 \beta^2 \rho (\rho + 2)} P.$$
2. **Remark 1 (`main.tex` lines 242–244)**: Equivalence between the model estimation error bound
   $\|\begin{bmatrix} A & B \end{bmatrix} - \hat\Sigma_t \Sigma_t^{-1}\| \le \rho$ and the
   disturbance correlation bound
   $\|\begin{bmatrix} \Sigma_t^{wx} & \Sigma_t^{wu} \end{bmatrix} \Sigma_t^{-1}\| \le \rho$.
3. **Remark 2 (`main.tex` lines 246–257)**: Closed-loop Lyapunov equations for the optimal gain
   $\bar K$ (`eqn:Lyap`) and the certainty-equivalence gain $K_t$, plus exact recovery of the
   optimal Riccati equation when $\rho = 0$.
4. **Corollary 2 (`thm:main`, lines 264–282, proof lines 552–565)**: Finite $\ell_2$-gain bound
   for the certainty-equivalence adaptive LQR controller in the robust regime $0 < \beta < \gamma$,
   $2 \beta^2 \rho(\rho + 2) < 1$, $t_0 \le T$, and $\alpha > 0$.
5. **Section 6 (`Concluding remarks`, lines 284–292)**: Existence of admissible parameters
   $(\rho, \gamma)$ achieving $[1 - 2 \beta^2 \rho(\rho + 2)]^{-1} < 1 + \beta^{-2}$ and
   $\alpha > 0$ for arbitrarily large $\beta > 1$.
-/

@[expose] public section

namespace Papers.arxiv_2312_06014

open Matrix Finset
open scoped Matrix MatrixOrder InnerProductSpace

/-! ### Private Congruence and Quadratic Young Helpers -/

section PrivateHelpers

private lemma isSymm_of_one_le' {n : Type*} [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : (1 : Matrix n n ℝ) ≤ Q) : Q.IsSymm := by
  have hpsd : (Q - 1).IsSymm := (Matrix.le_iff.mp hQ).isHermitian.isSymm
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, sub_eq_iff_eq_add] at hpsd
  rw [Matrix.IsSymm, hpsd, sub_add_cancel]

private lemma posSemidef_of_one_le' {n : Type*} [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : (1 : Matrix n n ℝ) ≤ Q) : Q.PosSemidef := by
  have h := Matrix.PosSemidef.add (Matrix.PosDef.posSemidef Matrix.PosDef.one)
    (Matrix.le_iff.mp hQ)
  rwa [add_sub_cancel] at h

private lemma smul_le_smul_of_nonneg' {n : Type*}
    {c : ℝ} (hc : 0 ≤ c) {A B : Matrix n n ℝ} (hAB : A ≤ B) :
    c • A ≤ c • B := by
  rw [Matrix.le_iff] at hAB ⊢
  rw [← smul_sub]
  exact hAB.smul hc

private lemma one_le_smul_one_of_one_le {n : Type*} [DecidableEq n]
    {c : ℝ} (hc : 1 ≤ c) :
    (1 : Matrix n n ℝ) ≤ c • (1 : Matrix n n ℝ) := by
  rw [Matrix.le_iff]
  have heq : c • (1 : Matrix n n ℝ) - 1 = (c - 1) • (1 : Matrix n n ℝ) := by
    rw [sub_smul, one_smul]
  rw [heq]
  exact (Matrix.PosDef.posSemidef Matrix.PosDef.one).smul (sub_nonneg.mpr hc)

private lemma quadForm_add_sub_mul_dotProduct_le {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef)
    {beta gamma : ℝ} (hbeta : 0 < beta) (hbg : beta < gamma)
    (hPb : P ≤ (beta ^ 2) • (1 : Matrix n n ℝ))
    (y d : n → ℝ) :
    quadForm P (y + d) - gamma ^ 2 * (d ⬝ᵥ d) ≤
      (1 / (1 - beta ^ 2 / gamma ^ 2)) * quadForm P y := by
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hgamma : 0 < gamma := hbeta.trans hbg
  have hgb_pos : 0 < gamma ^ 2 - beta ^ 2 := by nlinarith
  have hbeta2_pos : 0 < beta ^ 2 := sq_pos_of_pos hbeta
  have hgamma2_pos : 0 < gamma ^ 2 := sq_pos_of_pos hgamma
  let mu : ℝ := beta ^ 2 / (gamma ^ 2 - beta ^ 2)
  have hmu_pos : 0 < mu := div_pos hbeta2_pos hgb_pos
  let s : ℝ := Real.sqrt mu
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hmu_pos
  have hs2 : s ^ 2 = mu := Real.sq_sqrt hmu_pos.le
  have hnonneg := quadForm_nonneg hP (s • y - s⁻¹ • d)
  have hexpand : quadForm P (s • y - s⁻¹ • d) =
      s ^ 2 * quadForm P y - 2 * (y ⬝ᵥ (P *ᵥ d)) + (s⁻¹) ^ 2 * quadForm P d := by
    simp only [quadForm_def, sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg,
      Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_neg, neg_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsym : d ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ d) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsymm.eq, dotProduct_comm]
    rw [hsym]
    have hexpand_ring :
        s * (s * (y ⬝ᵥ (P *ᵥ y)) + -(s⁻¹ * (y ⬝ᵥ (P *ᵥ d)))) +
          -(s⁻¹ * (s * (y ⬝ᵥ (P *ᵥ d)) + -(s⁻¹ * (d ⬝ᵥ (P *ᵥ d))))) =
        s ^ 2 * (y ⬝ᵥ (P *ᵥ y)) - 2 * (s * s⁻¹) * (y ⬝ᵥ (P *ᵥ d)) +
          (s⁻¹) ^ 2 * (d ⬝ᵥ (P *ᵥ d)) := by ring
    rw [hexpand_ring, mul_inv_cancel₀ hs_pos.ne', mul_one]
    ring
  rw [hexpand, hs2] at hnonneg
  have hcross : 2 * (y ⬝ᵥ (P *ᵥ d)) ≤ mu * quadForm P y + mu⁻¹ * quadForm P d := by
    have hinv2 : (s⁻¹) ^ 2 = mu⁻¹ := by rw [inv_pow, hs2]
    rw [hinv2] at hnonneg
    linarith
  have hsum_quad : quadForm P (y + d) =
      quadForm P y + 2 * (y ⬝ᵥ (P *ᵥ d)) + quadForm P d := by
    simp only [quadForm_def, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    have hsym : d ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ d) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsymm.eq, dotProduct_comm]
    rw [hsym]
    ring
  have hd_bound : quadForm P d ≤ beta ^ 2 * (d ⬝ᵥ d) := by
    have h1 := quadForm_le_of_le hPb d
    rwa [quadForm_smul_one] at h1
  have h1_mu : 1 + mu = 1 / (1 - beta ^ 2 / gamma ^ 2) := by
    dsimp only [mu]
    field_simp [hgb_pos.ne', hgamma2_pos.ne']
    ring
  have h1_mu_inv : (1 + mu⁻¹) * beta ^ 2 = gamma ^ 2 := by
    dsimp only [mu]
    field_simp [hgb_pos.ne', hbeta2_pos.ne']
    ring
  have h1_mu_inv_nonneg : 0 ≤ 1 + mu⁻¹ := by positivity
  calc quadForm P (y + d) - gamma ^ 2 * (d ⬝ᵥ d)
      = quadForm P y + 2 * (y ⬝ᵥ (P *ᵥ d)) + quadForm P d - gamma ^ 2 * (d ⬝ᵥ d) := by
        rw [hsum_quad]
    _ ≤ (1 + mu) * quadForm P y + (1 + mu⁻¹) * quadForm P d - gamma ^ 2 * (d ⬝ᵥ d) := by
        linarith [hcross]
    _ ≤ (1 + mu) * quadForm P y + (1 + mu⁻¹) * (beta ^ 2 * (d ⬝ᵥ d)) -
          gamma ^ 2 * (d ⬝ᵥ d) := by
        linarith [mul_le_mul_of_nonneg_left hd_bound h1_mu_inv_nonneg]
    _ = (1 / (1 - beta ^ 2 / gamma ^ 2)) * quadForm P y := by
        rw [h1_mu, ← mul_assoc, h1_mu_inv]
        ring

end PrivateHelpers

/-! ### Theorem 1 (`thm:dataRic`): Single-Step Data-Driven Riccati Suboptimality -/

section MainTheorem
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

attribute [local instance] Matrix.instL2OpNormedAddCommGroup

/-- **Theorem 1 (`thm:dataRic`, `main.tex` lines 214–238, proof lines 512–550)**:
Consider $\beta, \rho \ge 0$ with $2 \beta^2 \rho(\rho + 2) < 1$, a matrix $\hat\Sigma_t$, and
$\Sigma_t \succ 0$. Let $(A, B) \in \mathcal{M}_\beta$ with $P \succeq 0$ solving the standard
Riccati equation `IsStandardDARE A B P`, while
$\|\begin{bmatrix} A & B \end{bmatrix} - \hat\Sigma_t \Sigma_t^{-1}\| \le \rho$.
Then the data-driven Riccati equation `IsDataDrivenRiccatiSol Sigma hatSigma Q_t` admits a
solution $Q_t \succeq I$ (uniquely in $I \preceq Q_t \preceq [1 - \beta^2 \rho(\rho+2)]^{-1} Q$)
whose minimizer $K_t = -\bigl(Q_t^{uu}\bigr)^{-1} Q_t^{ux}$ satisfies
$$I + K_t^\top K_t + (A + B K_t)^\top P (A + B K_t) \preceq
  \frac{1}{1 - 2 \beta^2 \rho(\rho + 2)} P.$$ -/
theorem dataDriven_riccati_single_step_bound
    {beta rho : ℝ} (hrho : 0 ≤ rho)
    (hsmall : 2 * beta ^ 2 * rho * (rho + 2) < 1)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {P : Matrix n n ℝ}
    (hAB : InModelClass beta A B) (hP_psd : P.PosSemidef) (hP : IsStandardDARE A B P)
    {Sigma : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hSigma : Sigma.PosDef)
    (hatSigma : Matrix n (n ⊕ m) ℝ)
    (hnorm : ‖Matrix.fromCols A B - hatSigma * Sigma⁻¹‖ ≤ rho) :
    ∃ Qt : Matrix (n ⊕ m) (n ⊕ m) ℝ,
      1 ≤ Qt ∧ IsDataDrivenRiccatiSol Sigma hatSigma Qt ∧
      let Kt := optimalBlockGain Qt
      (1 : Matrix n n ℝ) + Ktᵀ * Kt + (A + B * Kt)ᵀ * P * (A + B * Kt) ≤
        (1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) • P := by
  obtain ⟨hbeta1, Q, hQ1, hQb, hQric⟩ := hAB
  have hbeta : 0 ≤ beta := by linarith
  have hPbounds := dare_bounds_of_inModelClass ⟨hbeta1, Q, hQ1, hQb, hQric⟩ hP_psd hP
  have hPb : P ≤ (beta ^ 2) • (1 : Matrix n n ℝ) := hPbounds.2.1
  have hQ_eq_lift : liftToQ A B P = Q :=
    eq_of_isQRiccatiSol hPbounds.2.2.1 hQ1 (isQRiccatiSol_liftToQ_of_isStandardDARE hP) hQric
  let c : ℝ := beta ^ 2 * rho * (rho + 2)
  have hc_nonneg : 0 ≤ c := by dsimp only [c]; positivity
  have hc2_lt1 : 2 * c < 1 := by dsimp only [c]; linarith
  let acheck : ℝ := 1 - c
  have hacheck_pos : 0 < acheck := by dsimp only [acheck]; linarith
  have hacheck_le1 : acheck ≤ 1 := by dsimp only [acheck]; linarith
  have hunit : IsUnit Sigma.det := isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'
  have hSigma_symm : Sigma.IsSymm := hSigma.isHermitian.isSymm
  have hSigma_inv_symm : Sigma⁻¹.IsSymm := hSigma_symm.inv
  let tildeSigma : Matrix n (n ⊕ m) ℝ := hatSigma - Matrix.fromCols A B * Sigma
  have heq1 : (hatSigma - tildeSigma)ᵀ * P * (hatSigma - tildeSigma) =
      Sigma * (Q - 1) * Sigma := by
    have hdiff : hatSigma - tildeSigma = Matrix.fromCols A B * Sigma := by
      dsimp only [tildeSigma]; abel
    have hQsub : Q - 1 = (Matrix.fromCols A B)ᵀ * P * Matrix.fromCols A B := by
      rw [← hQ_eq_lift, liftToQ_def, add_sub_cancel_left]
    rw [hdiff, hQsub, Matrix.transpose_mul, hSigma_symm.eq]
    simp only [Matrix.mul_assoc]
  have htilde_le : tildeSigmaᵀ * tildeSigma ≤ (rho ^ 2) • (Sigma * Sigma) :=
    tildeSigma_transpose_mul_self_le A B hSigma hatSigma hnorm
  have hpert1 : hatSigmaᵀ * P * hatSigma ≤
      Sigma * Q * Sigma + (c - 1) • (Sigma * Sigma) :=
    riccati_perturbation_bound hbeta hrho hSigma.posSemidef hP_psd hPb hQ1 hQb heq1 htilde_le
  let Kbar : Matrix m n ℝ := optimalBlockGain Q
  have hP_eq_Kbar : P = blockQuadGain Q Kbar := by
    obtain ⟨_, hP_schur⟩ := isStandardDARE_schurComplementBlock_of_isQRiccatiSol hQric
    have hP_eq_schur : P = schurComplementBlock Q :=
      eq_of_isStandardDARE hP_psd
        (posSemidef_of_one_le' (one_le_schurComplementBlock_le hQ1 hQb).1) hP hP_schur
    rw [hP_eq_schur, ← blockQuadGain_optimalBlockGain_eq (isSymm_of_one_le' hQ1)
      (posDef_toBlocks₂₂_of_one_le hQ1)]
  let Ahat : Matrix n n ℝ := Matrix.toCols₁ (hatSigma * Sigma⁻¹)
  let Bhat : Matrix n m ℝ := Matrix.toCols₂ (hatSigma * Sigma⁻¹)
  have hABhat : Matrix.fromCols Ahat Bhat = hatSigma * Sigma⁻¹ :=
    Matrix.fromCols_toCols (hatSigma * Sigma⁻¹)
  have hcongr1 : (Matrix.fromCols Ahat Bhat)ᵀ * blockQuadGain Q Kbar *
      Matrix.fromCols Ahat Bhat ≤ Q - acheck • 1 := by
    have hc1 := transpose_mul_mul_le_transpose_mul_mul hpert1 Sigma⁻¹
    rw [hSigma_inv_symm.eq] at hc1
    have hlhs : Sigma⁻¹ * (hatSigmaᵀ * P * hatSigma) * Sigma⁻¹ =
        (Matrix.fromCols Ahat Bhat)ᵀ * blockQuadGain Q Kbar * Matrix.fromCols Ahat Bhat := by
      rw [hABhat, ← hP_eq_Kbar, Matrix.transpose_mul, hSigma_inv_symm.eq]
      simp only [Matrix.mul_assoc]
    have hrhs : Sigma⁻¹ * (Sigma * Q * Sigma + (c - 1) • (Sigma * Sigma)) * Sigma⁻¹ =
        Q - acheck • 1 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have ht1 : Sigma⁻¹ * (Sigma * Q * Sigma) * Sigma⁻¹ = Q := by
        calc Sigma⁻¹ * (Sigma * Q * Sigma) * Sigma⁻¹
            = (Sigma⁻¹ * Sigma) * Q * (Sigma * Sigma⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Q := by
            rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit,
              Matrix.one_mul, Matrix.mul_one]
      have ht2 : Sigma⁻¹ * (Sigma * Sigma) * Sigma⁻¹ = 1 := by
        calc Sigma⁻¹ * (Sigma * Sigma) * Sigma⁻¹
            = (Sigma⁻¹ * Sigma) * (Sigma * Sigma⁻¹) := by simp only [Matrix.mul_assoc]
          _ = 1 := by
            rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
      rw [ht1, ht2]
      have hcoeff : c - 1 = -acheck := by dsimp only [acheck]; ring
      rw [hcoeff, neg_smul, sub_eq_add_neg]
    rw [← hlhs, ← hrhs]
    exact hc1
  let Qbar1 : Matrix (n ⊕ m) (n ⊕ m) ℝ := acheck⁻¹ • Q
  have hacheck_inv_ge1 : 1 ≤ acheck⁻¹ := (one_le_inv₀ hacheck_pos).mpr hacheck_le1
  have hQbar1_ge1 : (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) ≤ Qbar1 :=
    (one_le_smul_one_of_one_le hacheck_inv_ge1).trans
      (smul_le_smul_of_nonneg' (inv_nonneg.mpr hacheck_pos.le) hQ1)
  have hineq1 : (Matrix.fromCols Ahat Bhat)ᵀ * blockQuadGain Qbar1 Kbar *
      Matrix.fromCols Ahat Bhat ≤ Qbar1 - 1 := by
    have h1 := smul_le_smul_of_nonneg' (inv_nonneg.mpr hacheck_pos.le) hcongr1
    have hlhs : acheck⁻¹ • ((Matrix.fromCols Ahat Bhat)ᵀ * blockQuadGain Q Kbar *
        Matrix.fromCols Ahat Bhat) =
        (Matrix.fromCols Ahat Bhat)ᵀ * blockQuadGain Qbar1 Kbar *
          Matrix.fromCols Ahat Bhat := by
      dsimp only [Qbar1]
      rw [blockQuadGain_def, blockQuadGain_def, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    have hrhs : acheck⁻¹ • (Q - acheck • 1) = Qbar1 - 1 := by
      dsimp only [Qbar1]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hacheck_pos.ne', one_smul]
    rwa [hlhs, hrhs] at h1
  obtain ⟨Qt, ⟨hQt1, hQt_le_Qbar1, hQt_ric⟩, _⟩ :=
    existsUnique_qRiccatiSol_of_matrix_ineq Ahat Bhat Kbar hQbar1_ge1 hineq1
  have hQt_data : IsDataDrivenRiccatiSol Sigma hatSigma Qt :=
    (isDataDrivenRiccatiSol_iff_isQRiccatiSol hSigma hatSigma Qt).mpr hQt_ric
  let Kt : Matrix m n ℝ := optimalBlockGain Qt
  let Pt : Matrix n n ℝ := blockQuadGain Qt Kt
  have hPt_eq_schur : Pt = schurComplementBlock Qt :=
    blockQuadGain_optimalBlockGain_eq (isSymm_of_one_le' hQt1)
      (posDef_toBlocks₂₂_of_one_le hQt1)
  have hPt_psd : Pt.PosSemidef := by
    rw [hPt_eq_schur]
    exact posSemidef_of_one_le'
      (one_le_schurComplementBlock_le hQt1 (le_norm_smul_one_of_posSemidef
        (posSemidef_of_one_le' hQt1))).1
  have hPt_le_acheckP : Pt ≤ acheck⁻¹ • P := by
    have h1 : Pt ≤ blockQuadGain Qt Kbar := by
      rw [hPt_eq_schur]
      exact schurComplementBlock_le_blockQuadGain (isSymm_of_one_le' hQt1)
        (posDef_toBlocks₂₂_of_one_le hQt1) Kbar
    have h2 : blockQuadGain Qt Kbar ≤ blockQuadGain Qbar1 Kbar :=
      transpose_mul_mul_le_transpose_mul_mul hQt_le_Qbar1 (blockGainVec Kbar)
    have h3 : blockQuadGain Qbar1 Kbar = acheck⁻¹ • P := by
      dsimp only [Qbar1]
      rw [blockQuadGain_def, Matrix.mul_smul, Matrix.smul_mul, ← blockQuadGain_def, ← hP_eq_Kbar]
    exact h1.trans (h2.trans_eq h3)
  let beta' : ℝ := beta / Real.sqrt acheck
  have hbeta'_nonneg : 0 ≤ beta' := by positivity
  have hbeta'_sq : beta' ^ 2 = acheck⁻¹ * beta ^ 2 := by
    dsimp only [beta']
    rw [div_pow, Real.sq_sqrt hacheck_pos.le, div_eq_inv_mul]
  have hPt_bound : Pt ≤ (beta' ^ 2) • (1 : Matrix n n ℝ) := by
    calc Pt ≤ acheck⁻¹ • P := hPt_le_acheckP
      _ ≤ acheck⁻¹ • ((beta ^ 2) • (1 : Matrix n n ℝ)) :=
        smul_le_smul_of_nonneg' (inv_nonneg.mpr hacheck_pos.le) hPb
      _ = (beta' ^ 2) • (1 : Matrix n n ℝ) := by rw [smul_smul, hbeta'_sq]
  have hQt_ub : Qt ≤ (beta' ^ 2) • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) := by
    calc Qt ≤ acheck⁻¹ • Q := hQt_le_Qbar1
      _ ≤ acheck⁻¹ • ((beta ^ 2) • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) :=
        smul_le_smul_of_nonneg' (inv_nonneg.mpr hacheck_pos.le) hQb
      _ = (beta' ^ 2) • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) := by rw [smul_smul, hbeta'_sq]
  let SigmaBar : Matrix n (n ⊕ m) ℝ := Matrix.fromCols A B * Sigma
  have heq2 : (SigmaBar - (-tildeSigma))ᵀ * Pt * (SigmaBar - (-tildeSigma)) =
      Sigma * (Qt - 1) * Sigma := by
    have hsum : SigmaBar - (-tildeSigma) = hatSigma := by
      dsimp only [SigmaBar, tildeSigma]; abel
    rw [hsum, hPt_eq_schur, hQt_data]
  have htilde2_le : (-tildeSigma)ᵀ * (-tildeSigma) ≤ (rho ^ 2) • (Sigma * Sigma) := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact htilde_le
  have hpert2 : SigmaBarᵀ * Pt * SigmaBar ≤
      Sigma * Qt * Sigma + (beta' ^ 2 * rho * (rho + 2) - 1) • (Sigma * Sigma) :=
    riccati_perturbation_bound hbeta'_nonneg hrho hSigma.posSemidef hPt_psd
      hPt_bound hQt1 hQt_ub heq2 htilde2_le
  let ahat : ℝ := 1 - acheck⁻¹ * c
  have hahat_eq : ahat = (1 - 2 * c) / acheck := by
    dsimp only [ahat]
    rw [inv_mul_eq_div, sub_div' hacheck_pos.ne']
    dsimp only [acheck]
    ring
  have hahat_pos : 0 < ahat := by
    rw [hahat_eq]
    exact div_pos (by linarith) hacheck_pos
  have hahat_le1 : ahat ≤ 1 := by
    dsimp only [ahat]
    have hnonneg : 0 ≤ acheck⁻¹ * c := mul_nonneg (inv_nonneg.mpr hacheck_pos.le) hc_nonneg
    linarith
  have hcongr2 : (Matrix.fromCols A B)ᵀ * blockQuadGain Qt Kt * Matrix.fromCols A B ≤
      Qt - ahat • 1 := by
    have hc2 := transpose_mul_mul_le_transpose_mul_mul hpert2 Sigma⁻¹
    rw [hSigma_inv_symm.eq] at hc2
    have hlhs : Sigma⁻¹ * (SigmaBarᵀ * Pt * SigmaBar) * Sigma⁻¹ =
        (Matrix.fromCols A B)ᵀ * blockQuadGain Qt Kt * Matrix.fromCols A B := by
      dsimp only [SigmaBar]
      rw [Matrix.transpose_mul, hSigma_symm.eq]
      calc Sigma⁻¹ * (Sigma * (Matrix.fromCols A B)ᵀ * Pt * (Matrix.fromCols A B * Sigma)) *
              Sigma⁻¹
          = (Sigma⁻¹ * Sigma) * ((Matrix.fromCols A B)ᵀ * Pt * Matrix.fromCols A B) *
              (Sigma * Sigma⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (Matrix.fromCols A B)ᵀ * blockQuadGain Qt Kt * Matrix.fromCols A B := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit,
            Matrix.one_mul, Matrix.mul_one]
    have hrhs : Sigma⁻¹ * (Sigma * Qt * Sigma +
        (beta' ^ 2 * rho * (rho + 2) - 1) • (Sigma * Sigma)) * Sigma⁻¹ =
        Qt - ahat • 1 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have ht1 : Sigma⁻¹ * (Sigma * Qt * Sigma) * Sigma⁻¹ = Qt := by
        calc Sigma⁻¹ * (Sigma * Qt * Sigma) * Sigma⁻¹
            = (Sigma⁻¹ * Sigma) * Qt * (Sigma * Sigma⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Qt := by
            rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit,
              Matrix.one_mul, Matrix.mul_one]
      have ht2 : Sigma⁻¹ * (Sigma * Sigma) * Sigma⁻¹ = 1 := by
        calc Sigma⁻¹ * (Sigma * Sigma) * Sigma⁻¹
            = (Sigma⁻¹ * Sigma) * (Sigma * Sigma⁻¹) := by simp only [Matrix.mul_assoc]
          _ = 1 := by
            rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
      rw [ht1, ht2]
      have hcoeff : beta' ^ 2 * rho * (rho + 2) - 1 = -ahat := by
        rw [hbeta'_sq]
        dsimp only [ahat, c]
        ring
      rw [hcoeff, neg_smul, sub_eq_add_neg]
    rw [← hlhs, ← hrhs]
    exact hc2
  let Qbar2 : Matrix (n ⊕ m) (n ⊕ m) ℝ := ahat⁻¹ • Qt
  have hahat_inv_ge1 : 1 ≤ ahat⁻¹ := (one_le_inv₀ hahat_pos).mpr hahat_le1
  have hQbar2_ge1 : (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) ≤ Qbar2 :=
    (one_le_smul_one_of_one_le hahat_inv_ge1).trans
      (smul_le_smul_of_nonneg' (inv_nonneg.mpr hahat_pos.le) hQt1)
  have hineq2 : (Matrix.fromCols A B)ᵀ * blockQuadGain Qbar2 Kt * Matrix.fromCols A B ≤
      Qbar2 - 1 := by
    have h1 := smul_le_smul_of_nonneg' (inv_nonneg.mpr hahat_pos.le) hcongr2
    have hlhs : ahat⁻¹ • ((Matrix.fromCols A B)ᵀ * blockQuadGain Qt Kt * Matrix.fromCols A B) =
        (Matrix.fromCols A B)ᵀ * blockQuadGain Qbar2 Kt * Matrix.fromCols A B := by
      dsimp only [Qbar2]
      rw [blockQuadGain_def, blockQuadGain_def, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    have hrhs : ahat⁻¹ • (Qt - ahat • 1) = Qbar2 - 1 := by
      dsimp only [Qbar2]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hahat_pos.ne', one_smul]
    rwa [hlhs, hrhs] at h1
  obtain ⟨Q', ⟨hQ'1, hQ'_le_Qbar2, hQ'_ric⟩, _⟩ :=
    existsUnique_qRiccatiSol_of_matrix_ineq A B Kt hQbar2_ge1 hineq2
  have hQ_eq_Q' : Q = Q' := eq_of_isQRiccatiSol hQ1 hQ'1 hQric hQ'_ric
  have hQ_le_Qbar2 : Q ≤ ahat⁻¹ • Qt := hQ_eq_Q' ▸ hQ'_le_Qbar2
  refine ⟨Qt, hQt1, hQt_data, ?_⟩
  dsimp only
  have hstep_id : (A + B * Kt)ᵀ * P * (A + B * Kt) =
      blockQuadGain Q Kt - (1 + Ktᵀ * Kt) := by
    have hAB_Kt : Matrix.fromCols A B * blockGainVec Kt = A + B * Kt := by
      rw [blockGainVec_def, Matrix.fromCols_mul_fromRows, Matrix.mul_one]
    have htr : (Matrix.fromCols A B * blockGainVec Kt)ᵀ =
        (blockGainVec Kt)ᵀ * (Matrix.fromCols A B)ᵀ := Matrix.transpose_mul _ _
    have h1 : (A + B * Kt)ᵀ * P * (A + B * Kt) =
        (blockGainVec Kt)ᵀ * ((Matrix.fromCols A B)ᵀ * P * Matrix.fromCols A B) *
          blockGainVec Kt := by
      calc (A + B * Kt)ᵀ * P * (A + B * Kt)
          = ((blockGainVec Kt)ᵀ * (Matrix.fromCols A B)ᵀ) * P *
              (Matrix.fromCols A B * blockGainVec Kt) := by rw [← htr, hAB_Kt]
        _ = (blockGainVec Kt)ᵀ * ((Matrix.fromCols A B)ᵀ * P * Matrix.fromCols A B) *
              blockGainVec Kt := by simp only [Matrix.mul_assoc]
    have h2 : (Matrix.fromCols A B)ᵀ * P * Matrix.fromCols A B = Q - 1 := by
      rw [← hQ_eq_lift, liftToQ_def, add_sub_cancel_left]
    rw [h1, h2, blockQuadGain_def, Matrix.mul_sub, Matrix.sub_mul]
    have hid : (blockGainVec Kt)ᵀ * (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) * blockGainVec Kt =
        1 + Ktᵀ * Kt := by
      rw [Matrix.mul_one, blockGainVec_def, Matrix.transpose_fromRows, Matrix.transpose_one,
        Matrix.fromCols_mul_fromRows, Matrix.one_mul]
    rw [hid]
  have hprod_inv : ahat⁻¹ * acheck⁻¹ = 1 / (1 - 2 * beta ^ 2 * rho * (rho + 2)) := by
    rw [hahat_eq, inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ hacheck_pos.ne']
    dsimp only [c]
    simp only [mul_assoc]
  have hbound_sub : (A + B * Kt)ᵀ * P * (A + B * Kt) ≤
      (1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) • P - (1 + Ktᵀ * Kt) := by
    calc (A + B * Kt)ᵀ * P * (A + B * Kt)
        = blockQuadGain Q Kt - (1 + Ktᵀ * Kt) := hstep_id
      _ ≤ blockQuadGain (ahat⁻¹ • Qt) Kt - (1 + Ktᵀ * Kt) :=
        sub_le_sub_right
          (transpose_mul_mul_le_transpose_mul_mul hQ_le_Qbar2 (blockGainVec Kt)) _
      _ = ahat⁻¹ • Pt - (1 + Ktᵀ * Kt) := by
        dsimp only [Pt]
        rw [blockQuadGain_def, blockQuadGain_def, Matrix.mul_smul, Matrix.smul_mul]
      _ ≤ ahat⁻¹ • (acheck⁻¹ • P) - (1 + Ktᵀ * Kt) :=
        sub_le_sub_right
          (smul_le_smul_of_nonneg' (inv_nonneg.mpr hahat_pos.le) hPt_le_acheckP) _
      _ = (1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) • P - (1 + Ktᵀ * Kt) := by
        rw [smul_smul, hprod_inv]
  rw [Matrix.le_iff] at hbound_sub ⊢
  have heq_sub : (1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) • P -
      (1 + Ktᵀ * Kt + (A + B * Kt)ᵀ * P * (A + B * Kt)) =
      (1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) • P - (1 + Ktᵀ * Kt) -
        (A + B * Kt)ᵀ * P * (A + B * Kt) := by abel
  rwa [heq_sub]

end MainTheorem

/-! ### Remarks 1 and 2 (`main.tex` lines 242–257) -/

section Remarks
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

attribute [local instance] Matrix.instL2OpNormedAddCommGroup

/-- **Remark 1 (`main.tex` lines 242–244)**:
Along any trajectory $x_{k+1} = A x_k + B u_k + w_k$, when $\Sigma_t \succ 0$, the model
estimation error bound $\|\begin{bmatrix} A & B \end{bmatrix} - \hat\Sigma_t \Sigma_t^{-1}\| \le
\rho$ is equivalent to the disturbance-covariance bound
$\|\begin{bmatrix} \Sigma_t^{wx} & \Sigma_t^{wu} \end{bmatrix} \Sigma_t^{-1}\| \le \rho$. -/
theorem norm_model_error_iff_norm_distCov
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam : ℝ)
    (Sigma0 : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ)
    (hdyn : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k + w k) (t : ℕ)
    (hSigma : (empCov lam Sigma0 x u t).PosDef) (rho : ℝ) :
    ‖Matrix.fromCols A B - empCrossCov lam x u t * (empCov lam Sigma0 x u t)⁻¹‖ ≤ rho ↔
      ‖empDistCov A B lam Sigma0 x u w t * (empCov lam Sigma0 x u t)⁻¹‖ ≤ rho := by
  have hunit : IsUnit (empCov lam Sigma0 x u t).det :=
    isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'
  have hid : empDistCov A B lam Sigma0 x u w t * (empCov lam Sigma0 x u t)⁻¹ =
      -(Matrix.fromCols A B - empCrossCov lam x u t * (empCov lam Sigma0 x u t)⁻¹) := by
    rw [empDistCov_eq_sub A B lam Sigma0 x u w hdyn t, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
    abel
  rw [hid, norm_neg]

/-- **Remark 2 (`eqn:Lyap`, `main.tex` lines 247–251)**:
The optimal feedback gain $\bar K = -(I + B^\top P B)^{-1} B^\top P A$ from the standard Riccati
equation satisfies the closed-loop Lyapunov identity
$$P = I + \bar K^\top \bar K + (A + B \bar K)^\top P (A + B \bar K).$$ -/
theorem optimalGain_lyapunov_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {P : Matrix n n ℝ} (hP_psd : P.PosSemidef) (hP : IsStandardDARE A B P) :
    let Kbar := -Matrix.lqrGain A B 1 P
    P = (1 : Matrix n n ℝ) + Kbarᵀ * Kbar + (A + B * Kbar)ᵀ * P * (A + B * Kbar) := by
  dsimp only
  have hstein := Matrix.steinLinearMap_of_dare Matrix.PosSemidef.one Matrix.PosDef.one hP_psd hP
  have hstein_eq : Matrix.steinLinearMap (A - B * Matrix.lqrGain A B 1 P) P =
      P - (A - B * Matrix.lqrGain A B 1 P)ᵀ * P * (A - B * Matrix.lqrGain A B 1 P) := by
    rw [Matrix.steinLinearMap_def]
  have h1 : P - (A - B * Matrix.lqrGain A B 1 P)ᵀ * P * (A - B * Matrix.lqrGain A B 1 P) =
      (1 : Matrix n n ℝ) +
        (Matrix.lqrGain A B 1 P)ᵀ * (1 : Matrix m m ℝ) * Matrix.lqrGain A B 1 P :=
    hstein_eq.symm.trans hstein
  rw [sub_eq_iff_eq_add] at h1
  have hneg : A - B * Matrix.lqrGain A B 1 P = A + B * (-Matrix.lqrGain A B 1 P) := by
    rw [Matrix.mul_neg, sub_eq_add_neg]
  conv_lhs => rw [h1]
  rw [hneg]
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_one]

/-- **Remark 2 (`main.tex` lines 252–255)**:
For any solution $Q_t \succeq I$ of the data-driven Riccati equation with $\Sigma_t \succ 0$,
$P_t = Q_t^{xx} - Q_t^{xu} (Q_t^{uu})^{-1} Q_t^{ux}$ and $K_t = -(Q_t^{uu})^{-1} Q_t^{ux}$ satisfy
$$P_t = I + K_t^\top K_t + (\hat A_t + \hat B_t K_t)^\top P_t (\hat A_t + \hat B_t K_t)$$
where $\begin{bmatrix} \hat A_t & \hat B_t \end{bmatrix} = \hat\Sigma_t \Sigma_t^{-1}$. -/
theorem certaintyEquivalence_lyapunov_eq {Sigma : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hSigma : Sigma.PosDef) (hatSigma : Matrix n (n ⊕ m) ℝ)
    {Qt : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hQt1 : 1 ≤ Qt)
    (hQt : IsDataDrivenRiccatiSol Sigma hatSigma Qt) :
    let Ahat := Matrix.toCols₁ (hatSigma * Sigma⁻¹)
    let Bhat := Matrix.toCols₂ (hatSigma * Sigma⁻¹)
    let Pt := schurComplementBlock Qt
    let Kt := optimalBlockGain Qt
    Pt = (1 : Matrix n n ℝ) + Ktᵀ * Kt + (Ahat + Bhat * Kt)ᵀ * Pt * (Ahat + Bhat * Kt) := by
  dsimp only
  have hQric := (isDataDrivenRiccatiSol_iff_isQRiccatiSol hSigma hatSigma Qt).mp hQt
  obtain ⟨hlift, hPt_dare⟩ := isStandardDARE_schurComplementBlock_of_isQRiccatiSol hQric
  have hPt_psd : (schurComplementBlock Qt).PosSemidef := posSemidef_of_one_le'
    (one_le_schurComplementBlock_le hQt1
      (le_norm_smul_one_of_posSemidef (posSemidef_of_one_le' hQt1))).1
  have hlyap := optimalGain_lyapunov_eq hPt_psd hPt_dare
  dsimp only at hlyap
  have hKeq : optimalBlockGain Qt = -Matrix.lqrGain
      (Matrix.toCols₁ (hatSigma * Sigma⁻¹)) (Matrix.toCols₂ (hatSigma * Sigma⁻¹)) 1
      (schurComplementBlock Qt) := by
    conv_lhs => rw [hlift]
    exact optimalBlockGain_liftToQ (Matrix.toCols₁ (hatSigma * Sigma⁻¹))
      (Matrix.toCols₂ (hatSigma * Sigma⁻¹)) (schurComplementBlock Qt)
  rwa [← hKeq] at hlyap

/-- **Remark 2 (`main.tex` lines 256–257)**:
At $\rho = 0$ (exact identification), Theorem 1 reduces to the exact optimal Riccati identity
$I + K_t^\top K_t + (A + B K_t)^\top P (A + B K_t) = P$. -/
theorem dataDriven_riccati_exact_limit_at_zero
    {beta : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {P : Matrix n n ℝ}
    (hAB : InModelClass beta A B) (hP_psd : P.PosSemidef) (hP : IsStandardDARE A B P)
    {Sigma : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hSigma : Sigma.PosDef)
    (hatSigma : Matrix n (n ⊕ m) ℝ)
    (hnorm : ‖Matrix.fromCols A B - hatSigma * Sigma⁻¹‖ ≤ 0) :
    ∃ Qt : Matrix (n ⊕ m) (n ⊕ m) ℝ,
      1 ≤ Qt ∧ IsDataDrivenRiccatiSol Sigma hatSigma Qt ∧
      let Kt := optimalBlockGain Qt
      (1 : Matrix n n ℝ) + Ktᵀ * Kt + (A + B * Kt)ᵀ * P * (A + B * Kt) = P := by
  have hsmall : 2 * beta ^ 2 * 0 * (0 + 2) < 1 := by norm_num
  obtain ⟨Qt, hQt1, hQt_data, hbound⟩ :=
    dataDriven_riccati_single_step_bound le_rfl hsmall hAB hP_psd hP hSigma hatSigma hnorm
  dsimp only at hbound
  simp only [mul_zero, zero_mul, sub_zero, div_one, one_smul] at hbound
  refine ⟨Qt, hQt1, hQt_data, ?_⟩
  dsimp only
  let Kt := optimalBlockGain Qt
  have hjoseph := Matrix.lqr_matrix_joseph_completion_of_squares A B
    Matrix.PosSemidef.one Matrix.PosDef.one hP_psd (-Kt)
  have hrew : (1 : Matrix n n ℝ) + Ktᵀ * Kt + (A + B * Kt)ᵀ * P * (A + B * Kt) =
      (1 : Matrix n n ℝ) + (-Kt)ᵀ * (1 : Matrix m m ℝ) * (-Kt) +
        (A - B * (-Kt))ᵀ * P * (A - B * (-Kt)) := by
    simp only [Matrix.mul_one, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      sub_neg_eq_add]
  have hlower : P ≤ (1 : Matrix n n ℝ) + Ktᵀ * Kt + (A + B * Kt)ᵀ * P * (A + B * Kt) := by
    rw [isStandardDARE_def] at hP
    rw [Matrix.le_iff, hrew, hjoseph]
    rw [hP, add_sub_cancel_left, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    have hposH := Matrix.posDef_lqrControlHessian B Matrix.PosDef.one hP_psd
    exact (Matrix.PosDef.posSemidef hposH).conjTranspose_mul_mul_same _
  exact le_antisymm hbound hlower

end Remarks

/-! ### Corollary 2 (`thm:main`): Finite $\ell_2$-Gain Bound for Adaptive LQR -/

section FiniteL2Gain
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

attribute [local instance] Matrix.instL2OpNormedAddCommGroup

/-- The closed-loop dissipation rate parameter $\alpha$ in Corollary 2 (`thm:main`,
`main.tex` line 273):
$$\alpha(\beta, \rho, \gamma) := \beta^2 + \frac{1}{1 - \beta^2/\gamma^2}
  \left(1 - \frac{\beta^2}{1 - 2 \beta^2 \rho(\rho + 2)}\right).$$ -/
noncomputable def dualControlGainCoeff (beta rho gamma : ℝ) : ℝ :=
  beta ^ 2 + (1 / (1 - beta ^ 2 / gamma ^ 2)) *
    (1 - beta ^ 2 / (1 - 2 * beta ^ 2 * rho * (rho + 2)))

/-- Definitional formula for `dualControlGainCoeff`. -/
theorem dualControlGainCoeff_def (beta rho gamma : ℝ) :
    dualControlGainCoeff beta rho gamma =
      beta ^ 2 + (1 / (1 - beta ^ 2 / gamma ^ 2)) *
        (1 - beta ^ 2 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) := rfl

/-- In the robust regime $0 < \beta < \gamma$ and $0 \le 2 \beta^2 \rho(\rho + 2) < 1$, the
coefficient $\alpha(\beta, \rho, \gamma)$ satisfies $\alpha < (1 - \beta^2 / \gamma^2)^{-1}$. -/
theorem dualControlGainCoeff_lt_inv_one_sub_div
    {beta rho gamma : ℝ} (hbeta : 0 < beta) (hbg : beta < gamma) (hrho : 0 ≤ rho)
    (hsmall : 2 * beta ^ 2 * rho * (rho + 2) < 1) :
    dualControlGainCoeff beta rho gamma < 1 / (1 - beta ^ 2 / gamma ^ 2) := by
  have hgamma : 0 < gamma := hbeta.trans hbg
  have hbeta2_pos : 0 < beta ^ 2 := sq_pos_of_pos hbeta
  have hgamma2_pos : 0 < gamma ^ 2 := sq_pos_of_pos hgamma
  have hgb_pos : 0 < gamma ^ 2 - beta ^ 2 := by nlinarith
  have h1_bg : 0 < 1 - beta ^ 2 / gamma ^ 2 := by
    rw [sub_pos, div_lt_one hgamma2_pos]; nlinarith
  have h1_2c : 0 < 1 - 2 * beta ^ 2 * rho * (rho + 2) := by linarith
  have h2c_nonneg : 0 ≤ 2 * beta ^ 2 * rho * (rho + 2) := by positivity
  have hprod_lt1 : (1 - beta ^ 2 / gamma ^ 2) * (1 - 2 * beta ^ 2 * rho * (rho + 2)) < 1 := by
    have hlt1 : 1 - beta ^ 2 / gamma ^ 2 < 1 := sub_lt_self _ (div_pos hbeta2_pos hgamma2_pos)
    have hle1 : 1 - 2 * beta ^ 2 * rho * (rho + 2) ≤ 1 := by linarith
    nlinarith
  have hdiff : 1 / (1 - beta ^ 2 / gamma ^ 2) - dualControlGainCoeff beta rho gamma =
      beta ^ 2 * (1 - (1 - beta ^ 2 / gamma ^ 2) * (1 - 2 * beta ^ 2 * rho * (rho + 2))) /
        ((1 - beta ^ 2 / gamma ^ 2) * (1 - 2 * beta ^ 2 * rho * (rho + 2))) := by
    dsimp only [dualControlGainCoeff]
    set a := 1 - beta ^ 2 / gamma ^ 2
    set b := 1 - 2 * beta ^ 2 * rho * (rho + 2)
    field_simp [h1_bg.ne', h1_2c.ne']
    ring
  have hpos : 0 < 1 / (1 - beta ^ 2 / gamma ^ 2) - dualControlGainCoeff beta rho gamma := by
    rw [hdiff]
    exact div_pos (mul_pos hbeta2_pos (sub_pos.mpr hprod_lt1)) (mul_pos h1_bg h1_2c)
  linarith

/-- Single-step quadratic storage dissipation inequality (`main.tex` lines 554–563) at any time
step $t$ where $\|\begin{bmatrix} A & B \end{bmatrix} - \hat\Sigma_t \Sigma_t^{-1}\| \le \rho$. -/
theorem adaptive_lqr_single_step_dissipation
    {beta rho gamma : ℝ} (hbeta : 0 < beta) (hbg : beta < gamma) (hrho : 0 ≤ rho)
    (hsmall : 2 * beta ^ 2 * rho * (rho + 2) < 1)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {P : Matrix n n ℝ}
    (hAB : InModelClass beta A B) (hP_psd : P.PosSemidef) (hP : IsStandardDARE A B P)
    (xt xnext wt : n → ℝ) (ut epst : m → ℝ) (Kt : Matrix m n ℝ)
    (hnext : xnext = A *ᵥ xt + B *ᵥ ut + wt)
    (hu : ut = Kt *ᵥ xt + epst)
    (hKt_bound : (1 : Matrix n n ℝ) + Ktᵀ * Kt + (A + B * Kt)ᵀ * P * (A + B * Kt) ≤
      (1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) • P) :
    quadForm P xnext - quadForm P xt ≤
      gamma ^ 2 * ((B *ᵥ epst + wt) ⬝ᵥ (B *ᵥ epst + wt)) -
        dualControlGainCoeff beta rho gamma * (xt ⬝ᵥ xt + (Kt *ᵥ xt) ⬝ᵥ (Kt *ᵥ xt)) := by
  have hPb : P ≤ (beta ^ 2) • (1 : Matrix n n ℝ) :=
    (dare_bounds_of_inModelClass hAB hP_psd hP).2.1
  have hgamma : 0 < gamma := hbeta.trans hbg
  have hbeta2_pos : 0 < beta ^ 2 := sq_pos_of_pos hbeta
  have hgamma2_pos : 0 < gamma ^ 2 := sq_pos_of_pos hgamma
  have h1_bg : 0 < 1 - beta ^ 2 / gamma ^ 2 := by
    rw [sub_pos, div_lt_one hgamma2_pos]; nlinarith
  have h1_2c : 0 < 1 - 2 * beta ^ 2 * rho * (rho + 2) := by linarith
  let y : n → ℝ := (A + B * Kt) *ᵥ xt
  let d : n → ℝ := B *ᵥ epst + wt
  have hxnext_eq : xnext = y + d := by
    dsimp only [y, d]
    rw [hnext, hu, Matrix.add_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
    abel
  have hstep1 := quadForm_add_sub_mul_dotProduct_le hP_psd hbeta hbg hPb y d
  have hKt_quad := quadForm_le_of_le hKt_bound xt
  have hKt_expand : quadForm ((1 : Matrix n n ℝ) + Ktᵀ * Kt +
      (A + B * Kt)ᵀ * P * (A + B * Kt)) xt =
      (xt ⬝ᵥ xt + (Kt *ᵥ xt) ⬝ᵥ (Kt *ᵥ xt)) + quadForm P y := by
    simp only [quadForm_def, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    have hK : xt ⬝ᵥ ((Ktᵀ * Kt) *ᵥ xt) = (Kt *ᵥ xt) ⬝ᵥ (Kt *ᵥ xt) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hABK : xt ⬝ᵥ (((A + B * Kt)ᵀ * P * (A + B * Kt)) *ᵥ xt) = quadForm P y := by
      dsimp only [y]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
        ← Matrix.mulVec_mulVec, quadForm_def]
    rw [hK, hABK]
    abel
  have hKt_rhs : quadForm ((1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) • P) xt =
      (1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) * quadForm P xt := by
    rw [quadForm_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← quadForm_def]
  rw [hKt_expand, hKt_rhs] at hKt_quad
  have hy_bound : quadForm P y ≤
      (1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) * quadForm P xt -
        (xt ⬝ᵥ xt + (Kt *ᵥ xt) ⬝ᵥ (Kt *ᵥ xt)) := by linarith
  let eta : ℝ := 1 / (1 - beta ^ 2 / gamma ^ 2)
  have heta_pos : 0 < eta := div_pos zero_lt_one h1_bg
  have hstep2 : quadForm P xnext - gamma ^ 2 * (d ⬝ᵥ d) ≤
      eta * ((1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) * quadForm P xt -
        (xt ⬝ᵥ xt + (Kt *ᵥ xt) ⬝ᵥ (Kt *ᵥ xt))) := by
    rw [hxnext_eq]
    exact hstep1.trans (mul_le_mul_of_nonneg_left hy_bound heta_pos.le)
  let kappa : ℝ := eta * (1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) - 1
  have hkappa_pos : 0 < kappa := by
    dsimp only [kappa, eta]
    have hprod_lt1 : (1 - beta ^ 2 / gamma ^ 2) * (1 - 2 * beta ^ 2 * rho * (rho + 2)) < 1 := by
      have hlt1 : 1 - beta ^ 2 / gamma ^ 2 < 1 := sub_lt_self _ (div_pos hbeta2_pos hgamma2_pos)
      have hle1 : 1 - 2 * beta ^ 2 * rho * (rho + 2) ≤ 1 := by
        have : 0 ≤ 2 * beta ^ 2 * rho * (rho + 2) := by positivity
        linarith
      nlinarith
    have h1 : 1 < (1 / (1 - beta ^ 2 / gamma ^ 2)) *
        (1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) := by
      rw [one_div_mul_one_div]
      exact one_lt_one_div (mul_pos h1_bg h1_2c) hprod_lt1
    linarith
  have hPxt_bound : quadForm P xt ≤ beta ^ 2 * (xt ⬝ᵥ xt) := by
    have h1 := quadForm_le_of_le hPb xt
    rwa [quadForm_smul_one] at h1
  have halpha_le_eta : dualControlGainCoeff beta rho gamma ≤ eta :=
    (dualControlGainCoeff_lt_inv_one_sub_div hbeta hbg hrho hsmall).le
  have hu_nonneg : 0 ≤ (Kt *ᵥ xt) ⬝ᵥ (Kt *ᵥ xt) := dotProduct_self_star_nonneg (Kt *ᵥ xt)
  have hcoeff_id : (kappa * beta ^ 2 - eta) * (xt ⬝ᵥ xt) =
      -dualControlGainCoeff beta rho gamma * (xt ⬝ᵥ xt) := by
    have heq : kappa * beta ^ 2 - eta = -dualControlGainCoeff beta rho gamma := by
      dsimp only [kappa, eta, dualControlGainCoeff]
      ring
    rw [heq]
  have hstep3 : eta * ((1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) * quadForm P xt -
      (xt ⬝ᵥ xt + (Kt *ᵥ xt) ⬝ᵥ (Kt *ᵥ xt))) ≤
      quadForm P xt -
        dualControlGainCoeff beta rho gamma * (xt ⬝ᵥ xt + (Kt *ᵥ xt) ⬝ᵥ (Kt *ᵥ xt)) := by
    have hexp1 : eta * ((1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) * quadForm P xt -
        (xt ⬝ᵥ xt + (Kt *ᵥ xt) ⬝ᵥ (Kt *ᵥ xt))) =
        quadForm P xt + kappa * quadForm P xt - eta * (xt ⬝ᵥ xt) -
          eta * ((Kt *ᵥ xt) ⬝ᵥ (Kt *ᵥ xt)) := by
      dsimp only [kappa]; ring
    rw [hexp1]
    have h1 : kappa * quadForm P xt ≤ kappa * (beta ^ 2 * (xt ⬝ᵥ xt)) :=
      mul_le_mul_of_nonneg_left hPxt_bound hkappa_pos.le
    have h2 : dualControlGainCoeff beta rho gamma * ((Kt *ᵥ xt) ⬝ᵥ (Kt *ᵥ xt)) ≤
        eta * ((Kt *ᵥ xt) ⬝ᵥ (Kt *ᵥ xt)) :=
      mul_le_mul_of_nonneg_right halpha_le_eta hu_nonneg
    have h3 : kappa * (beta ^ 2 * (xt ⬝ᵥ xt)) - eta * (xt ⬝ᵥ xt) =
        -dualControlGainCoeff beta rho gamma * (xt ⬝ᵥ xt) := by
      calc kappa * (beta ^ 2 * (xt ⬝ᵥ xt)) - eta * (xt ⬝ᵥ xt)
          = (kappa * beta ^ 2 - eta) * (xt ⬝ᵥ xt) := by ring
        _ = -dualControlGainCoeff beta rho gamma * (xt ⬝ᵥ xt) := hcoeff_id
    linarith
  linarith [hstep2.trans hstep3]

/-- **Corollary 2 (`thm:main`, `main.tex` lines 264–282, proof lines 552–565)**:
Consider $(A, B) \in \mathcal{M}_\beta$ with $P \succ 0$ solving the standard Riccati equation
`IsStandardDARE A B P`, and positive parameters $\beta, \rho, \gamma$ satisfying $\beta < \gamma$
and $2 \beta^2 \rho(\rho + 2) < 1$. Along any closed-loop trajectory
$x_{t+1} = A x_t + B u_t + w_t$, $u_t = K_t x_t + \epsilon_t$ with $\Sigma_0 \succ 0$,
$\lambda > 0$, $Q_t \succeq I$ solving the data-driven Riccati equation (`eqn:Bellmantau`),
$K_t = -\bigl(Q_t^{uu}\bigr)^{-1} Q_t^{ux}$, and
$\|\begin{bmatrix} A & B \end{bmatrix} - \hat\Sigma_t \Sigma_t^{-1}\| \le \rho$ for all
$t \ge t_0$, if $\alpha = \mathrm{dualControlGainCoeff}\ \beta\ \rho\ \gamma > 0$ and $t_0 \le T$,
then
$$\sum_{t=t_0}^{T-1} \left(|x_t|^2 + |K_t x_t|^2\right) \le
  \alpha^{-1} |x_{t_0}|_P^2 + \frac{\gamma^2}{\alpha}
  \sum_{t=t_0}^{T-1} |B \epsilon_t + w_t|^2.$$ -/
theorem adaptive_lqr_finite_l2_gain
    {beta rho gamma : ℝ} (hbeta : 0 < beta) (hbg : beta < gamma) (hrho : 0 ≤ rho)
    (hsmall : 2 * beta ^ 2 * rho * (rho + 2) < 1)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {P : Matrix n n ℝ}
    (hAB : InModelClass beta A B) (hP : P.PosDef) (hPdare : IsStandardDARE A B P)
    {lam : ℝ} (hlam : 0 < lam) {Sigma0 : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hSigma0 : Sigma0.PosDef)
    (x w : ℕ → n → ℝ) (u eps : ℕ → m → ℝ)
    (Q : ℕ → Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (hdyn : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t + w t)
    (hctrl : ∀ t, u t = optimalBlockGain (Q t) *ᵥ x t + eps t)
    (hQ1 : ∀ t, 1 ≤ Q t)
    (hQdata : ∀ t, IsDataDrivenRiccatiSol (empCov lam Sigma0 x u t) (empCrossCov lam x u t) (Q t))
    {t0 T : ℕ} (ht0T : t0 ≤ T)
    (hest : ∀ t, t0 ≤ t →
      ‖Matrix.fromCols A B - empCrossCov lam x u t * (empCov lam Sigma0 x u t)⁻¹‖ ≤ rho)
    (halpha : 0 < dualControlGainCoeff beta rho gamma) :
    ∑ t ∈ Finset.Ico t0 T,
      (x t ⬝ᵥ x t + (optimalBlockGain (Q t) *ᵥ x t) ⬝ᵥ (optimalBlockGain (Q t) *ᵥ x t)) ≤
      (dualControlGainCoeff beta rho gamma)⁻¹ * quadForm P (x t0) +
        (gamma ^ 2 / dualControlGainCoeff beta rho gamma) *
          ∑ t ∈ Finset.Ico t0 T, ((B *ᵥ eps t + w t) ⬝ᵥ (B *ᵥ eps t + w t)) := by
  have htelescoping :
      (∑ t ∈ Finset.Ico t0 T, (quadForm P (x t) - quadForm P (x (t + 1)))) =
      quadForm P (x t0) - quadForm P (x T) := by
    induction T with
    | zero =>
      have ht0_zero : t0 = 0 := Nat.eq_zero_of_le_zero ht0T
      subst ht0_zero
      simp
    | succ k ih =>
      by_cases hk : t0 ≤ k
      · rw [Finset.sum_Ico_succ_top hk, ih hk]
        ring
      · have heq : t0 = k + 1 := by omega
        subst heq
        simp
  let alpha : ℝ := dualControlGainCoeff beta rho gamma
  have hstep : ∀ t ∈ Finset.Ico t0 T,
      alpha * (x t ⬝ᵥ x t +
        (optimalBlockGain (Q t) *ᵥ x t) ⬝ᵥ (optimalBlockGain (Q t) *ᵥ x t)) ≤
      quadForm P (x t) - quadForm P (x (t + 1)) +
        gamma ^ 2 * ((B *ᵥ eps t + w t) ⬝ᵥ (B *ᵥ eps t + w t)) := by
    intro t ht
    have ht0 : t0 ≤ t := (Finset.mem_Ico.mp ht).1
    have hSig_pos : (empCov lam Sigma0 x u t).PosDef := posDef_empCov hlam hSigma0 x u t
    obtain ⟨Qt', hQt'1, hQt'_data, hKt'_bound⟩ :=
      dataDriven_riccati_single_step_bound hrho hsmall hAB hP.posSemidef hPdare
        hSig_pos (empCrossCov lam x u t) (hest t ht0)
    have hQt_eq : Q t = Qt' := by
      have hr1 := (isDataDrivenRiccatiSol_iff_isQRiccatiSol hSig_pos
        (empCrossCov lam x u t) (Q t)).mp (hQdata t)
      have hr2 := (isDataDrivenRiccatiSol_iff_isQRiccatiSol hSig_pos
        (empCrossCov lam x u t) Qt').mp hQt'_data
      exact eq_of_isQRiccatiSol (hQ1 t) hQt'1 hr1 hr2
    have hKt_bound : (1 : Matrix n n ℝ) +
        (optimalBlockGain (Q t))ᵀ * optimalBlockGain (Q t) +
        (A + B * optimalBlockGain (Q t))ᵀ * P * (A + B * optimalBlockGain (Q t)) ≤
        (1 / (1 - 2 * beta ^ 2 * rho * (rho + 2))) • P := by
      rw [hQt_eq]
      exact hKt'_bound
    have hdiss := adaptive_lqr_single_step_dissipation hbeta hbg hrho hsmall hAB
      hP.posSemidef hPdare (x t) (x (t + 1)) (w t) (u t) (eps t)
      (optimalBlockGain (Q t)) (hdyn t) (hctrl t) hKt_bound
    dsimp only [alpha]
    linarith
  have hsum_le :
      ∑ t ∈ Finset.Ico t0 T,
        alpha * (x t ⬝ᵥ x t +
          (optimalBlockGain (Q t) *ᵥ x t) ⬝ᵥ (optimalBlockGain (Q t) *ᵥ x t)) ≤
      ∑ t ∈ Finset.Ico t0 T,
        (quadForm P (x t) - quadForm P (x (t + 1)) +
          gamma ^ 2 * ((B *ᵥ eps t + w t) ⬝ᵥ (B *ᵥ eps t + w t))) :=
    Finset.sum_le_sum hstep
  rw [← Finset.mul_sum] at hsum_le
  have hrhs_split :
      (∑ t ∈ Finset.Ico t0 T,
        (quadForm P (x t) - quadForm P (x (t + 1)) +
          gamma ^ 2 * ((B *ᵥ eps t + w t) ⬝ᵥ (B *ᵥ eps t + w t)))) =
      (∑ t ∈ Finset.Ico t0 T, (quadForm P (x t) - quadForm P (x (t + 1)))) +
        gamma ^ 2 * ∑ t ∈ Finset.Ico t0 T, ((B *ᵥ eps t + w t) ⬝ᵥ (B *ᵥ eps t + w t)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hxT_nonneg : 0 ≤ quadForm P (x T) := quadForm_nonneg hP.posSemidef (x T)
  have hcomb : alpha *
      ∑ t ∈ Finset.Ico t0 T,
        (x t ⬝ᵥ x t + (optimalBlockGain (Q t) *ᵥ x t) ⬝ᵥ (optimalBlockGain (Q t) *ᵥ x t)) ≤
      quadForm P (x t0) +
        gamma ^ 2 * ∑ t ∈ Finset.Ico t0 T, ((B *ᵥ eps t + w t) ⬝ᵥ (B *ᵥ eps t + w t)) := by
    rw [hrhs_split, htelescoping] at hsum_le
    linarith
  have hdiv := (le_div_iff₀' halpha).mpr hcomb
  calc ∑ t ∈ Finset.Ico t0 T,
        (x t ⬝ᵥ x t + (optimalBlockGain (Q t) *ᵥ x t) ⬝ᵥ (optimalBlockGain (Q t) *ᵥ x t))
      ≤ (quadForm P (x t0) +
          gamma ^ 2 * ∑ t ∈ Finset.Ico t0 T, ((B *ᵥ eps t + w t) ⬝ᵥ (B *ᵥ eps t + w t))) /
          alpha := hdiv
    _ = alpha⁻¹ * quadForm P (x t0) +
          (gamma ^ 2 / alpha) *
            ∑ t ∈ Finset.Ico t0 T, ((B *ᵥ eps t + w t) ⬝ᵥ (B *ᵥ eps t + w t)) := by
        rw [add_div, inv_mul_eq_div]
        ring

end FiniteL2Gain

/-! ### Section 6 (`Concluding remarks`): Parameter Existence for Arbitrarily Large $\beta > 1$ -/

section ParameterSelection

/-- **Section 6 (`Concluding remarks`, `main.tex` lines 284–292, Steps 1–2)**:
For any $\beta > 1$, there exist $\rho > 0$ and $\gamma > \beta$ satisfying
$2 \beta^2 \rho(\rho + 2) < 1$, $[1 - 2 \beta^2 \rho(\rho + 2)]^{-1} < 1 + \beta^{-2}$, and
$\alpha(\beta, \rho, \gamma) > 0$. -/
theorem exists_robust_gain_parameters {beta : ℝ} (hbeta : 1 < beta) :
    ∃ rho gamma : ℝ,
      0 < rho ∧ beta < gamma ∧
      2 * beta ^ 2 * rho * (rho + 2) < 1 ∧
      (1 - 2 * beta ^ 2 * rho * (rho + 2))⁻¹ < 1 + beta⁻¹ ^ 2 ∧
      0 < dualControlGainCoeff beta rho gamma := by
  have hbeta_pos : 0 < beta := zero_lt_one.trans hbeta
  have hbeta2_gt1 : 1 < beta ^ 2 := one_lt_pow₀ hbeta (by norm_num)
  have hbeta2_pos : 0 < beta ^ 2 := by positivity
  have hbeta4_gt1 : 1 < beta ^ 4 := one_lt_pow₀ hbeta (by norm_num)
  have hbeta4_pos : 0 < beta ^ 4 := by positivity
  refine ⟨1 / (16 * beta ^ 4), 4 * beta ^ 3, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · have h1 : beta < beta ^ 3 := lt_self_pow₀ hbeta (by norm_num)
    linarith
  · have hc_eq : 2 * beta ^ 2 * (1 / (16 * beta ^ 4)) * (1 / (16 * beta ^ 4) + 2) =
        (1 + 32 * beta ^ 4) / (128 * beta ^ 6) := by
      field_simp [hbeta_pos.ne']
      ring
    rw [hc_eq, div_lt_one (by positivity)]
    have hbeta6_gt_beta4 : beta ^ 4 < beta ^ 6 := by
      calc beta ^ 4 = beta ^ 4 * 1 := (mul_one _).symm
        _ < beta ^ 4 * beta ^ 2 := mul_lt_mul_of_pos_left hbeta2_gt1 hbeta4_pos
        _ = beta ^ 6 := by ring
    nlinarith
  · have hc_le : 2 * beta ^ 2 * (1 / (16 * beta ^ 4)) * (1 / (16 * beta ^ 4) + 2) ≤
        3 / (8 * beta ^ 2) := by
      have hc_eq : 2 * beta ^ 2 * (1 / (16 * beta ^ 4)) * (1 / (16 * beta ^ 4) + 2) =
          (1 + 32 * beta ^ 4) / (128 * beta ^ 6) := by
        field_simp [hbeta_pos.ne']
        ring
      rw [hc_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h38_lt1 : 3 / (8 * beta ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hden_pos : 0 < 1 - 2 * beta ^ 2 * (1 / (16 * beta ^ 4)) *
        (1 / (16 * beta ^ 4) + 2) := by linarith
    have hinv_le : (1 - 2 * beta ^ 2 * (1 / (16 * beta ^ 4)) *
        (1 / (16 * beta ^ 4) + 2))⁻¹ ≤ (1 - 3 / (8 * beta ^ 2))⁻¹ :=
      inv_anti₀ (by rw [sub_pos]; exact h38_lt1) (sub_le_sub_left hc_le 1)
    have hstrict : (1 - 3 / (8 * beta ^ 2))⁻¹ < 1 + beta⁻¹ ^ 2 := by
      have hsub_eq : 1 - 3 / (8 * beta ^ 2) = (8 * beta ^ 2 - 3) / (8 * beta ^ 2) := by
        field_simp [hbeta2_pos.ne']
      have h8pos : 0 < 8 * beta ^ 2 - 3 := by linarith
      rw [hsub_eq, inv_div, inv_pow, ← one_div,
        div_lt_iff₀ h8pos]
      have hrhs_eq : (1 + 1 / beta ^ 2) * (8 * beta ^ 2 - 3) =
          8 * beta ^ 2 + 5 - 3 / beta ^ 2 := by
        field_simp [hbeta2_pos.ne']; ring
      rw [hrhs_eq]
      have h3b : 3 / beta ^ 2 < 3 := by rw [div_lt_iff₀ hbeta2_pos]; linarith
      linarith
    exact hinv_le.trans_lt hstrict
  · dsimp only [dualControlGainCoeff]
    have hc_le : 2 * beta ^ 2 * (1 / (16 * beta ^ 4)) * (1 / (16 * beta ^ 4) + 2) ≤
        3 / (8 * beta ^ 2) := by
      have hc_eq : 2 * beta ^ 2 * (1 / (16 * beta ^ 4)) * (1 / (16 * beta ^ 4) + 2) =
          (1 + 32 * beta ^ 4) / (128 * beta ^ 6) := by
        field_simp [hbeta_pos.ne']
        ring
      rw [hc_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h38_lt1 : 3 / (8 * beta ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hden_pos : 0 < 1 - 2 * beta ^ 2 * (1 / (16 * beta ^ 4)) *
        (1 / (16 * beta ^ 4) + 2) := by linarith
    have hinv_le : (1 - 2 * beta ^ 2 * (1 / (16 * beta ^ 4)) *
        (1 / (16 * beta ^ 4) + 2))⁻¹ ≤ (1 - 3 / (8 * beta ^ 2))⁻¹ :=
      inv_anti₀ (by rw [sub_pos]; exact h38_lt1) (sub_le_sub_left hc_le 1)
    have heta_eq : 1 / (1 - beta ^ 2 / (4 * beta ^ 3) ^ 2) =
        (16 * beta ^ 4) / (16 * beta ^ 4 - 1) := by
      field_simp [hbeta_pos.ne']
      ring
    have h16pos : 0 < 16 * beta ^ 4 - 1 := by linarith
    have heta_pos : 0 < 1 / (1 - beta ^ 2 / (4 * beta ^ 3) ^ 2) := by
      rw [heta_eq]; positivity
    have hterm_le : beta ^ 2 / (1 - 2 * beta ^ 2 * (1 / (16 * beta ^ 4)) *
        (1 / (16 * beta ^ 4) + 2)) ≤ beta ^ 2 * (8 * beta ^ 2) / (8 * beta ^ 2 - 3) := by
      have hsub_eq : 1 - 3 / (8 * beta ^ 2) = (8 * beta ^ 2 - 3) / (8 * beta ^ 2) := by
        field_simp [hbeta2_pos.ne']
      have h8pos : 0 < 8 * beta ^ 2 - 3 := by linarith
      calc beta ^ 2 / (1 - 2 * beta ^ 2 * (1 / (16 * beta ^ 4)) *
            (1 / (16 * beta ^ 4) + 2))
          = beta ^ 2 * (1 - 2 * beta ^ 2 * (1 / (16 * beta ^ 4)) *
              (1 / (16 * beta ^ 4) + 2))⁻¹ := div_eq_mul_inv _ _
        _ ≤ beta ^ 2 * (1 - 3 / (8 * beta ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le hbeta2_pos.le
        _ = beta ^ 2 * (8 * beta ^ 2) / (8 * beta ^ 2 - 3) := by
            rw [hsub_eq, inv_div]
            ring
    have h8pos : 0 < 8 * beta ^ 2 - 3 := by linarith
    have hge : beta ^ 2 + (1 / (1 - beta ^ 2 / (4 * beta ^ 3) ^ 2)) *
        (1 - beta ^ 2 * (8 * beta ^ 2) / (8 * beta ^ 2 - 3)) ≤
        beta ^ 2 + (1 / (1 - beta ^ 2 / (4 * beta ^ 3) ^ 2)) *
          (1 - beta ^ 2 / (1 - 2 * beta ^ 2 * (1 / (16 * beta ^ 4)) *
            (1 / (16 * beta ^ 4) + 2))) := by
      gcongr
    have hpos_lb : 0 < beta ^ 2 + (1 / (1 - beta ^ 2 / (4 * beta ^ 3) ^ 2)) *
        (1 - beta ^ 2 * (8 * beta ^ 2) / (8 * beta ^ 2 - 3)) := by
      rw [heta_eq]
      have hnum : beta ^ 2 + (16 * beta ^ 4) / (16 * beta ^ 4 - 1) *
          (1 - beta ^ 2 * (8 * beta ^ 2) / (8 * beta ^ 2 - 3)) =
          (80 * beta ^ 6 - 56 * beta ^ 4 + 3 * beta ^ 2) /
            ((16 * beta ^ 4 - 1) * (8 * beta ^ 2 - 3)) := by
        set u := 16 * beta ^ 4 - 1
        set v := 8 * beta ^ 2 - 3
        field_simp [h16pos.ne', h8pos.ne']
        dsimp only [u, v]
        ring
      rw [hnum]
      refine div_pos ?_ (mul_pos h16pos h8pos)
      have hbeta6_gt : beta ^ 4 < beta ^ 6 := by
        calc beta ^ 4 = beta ^ 4 * 1 := (mul_one _).symm
          _ < beta ^ 4 * beta ^ 2 := mul_lt_mul_of_pos_left hbeta2_gt1 hbeta4_pos
          _ = beta ^ 6 := by ring
      nlinarith
    linarith

end ParameterSelection

end Papers.arxiv_2312_06014
