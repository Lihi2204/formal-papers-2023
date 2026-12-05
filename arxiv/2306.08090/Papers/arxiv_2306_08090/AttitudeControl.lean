module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningshan Wang, Reza Hamrah, Amit K. Sanyal,
   Mark N. Glauser, "Geometric Active Disturbance Rejection Control of Rotorcraft on $SE(3)$
   with Fast Finite-Time Stability", arXiv:2306.08090, https://arxiv.org/abs/2306.08090v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08090.AttitudeESO

/-!
# Rotational Fast Finite-Time Stable Attitude-Tracking ADRC Design (Section VI-B)

Under standard Lean axioms, this module formalizes the inverse-inertia spectral identity
$\lambda_{\min}(J^{-2}) = \lambda_{\max}(J)^{-2}$, Proposition 4 (attitude-tracking ADRC torque
law `attControlTorque`, integral filter `attIntegralRhs`, sliding variable `attTrackPsi`, and gain
constraints `IsAttitudeAdrcGains`), the closed-loop tracking error dynamics of Theorem 5
(`attitude_adrc_error_dynamics`, `HasAttitudeAdrcErrorOdeAt`,
`hasDerivWithinAt_attTrackPsi_of_ne_zero`), the Morse–Lyapunov candidate `attAdrcLyapunov`, the
decay constants `attAdrcGamma1`, `attAdrcGamma2`, `attAdrcSublevelGamma1`,
`attAdrcSublevelGamma2`, the 16-point equilibrium set `attAdrcEquilibriumSet`, and the
feedforward-sign residual analysis and smooth trajectory counterexample for verbatim line 1024
(`attControlTorquePaper`) of Wang, Hamrah, Sanyal, and Glauser (`arXiv:2306.08090v1`).

## Source correspondence and errata

* `IEEE_TCST_FFTSESO.tex`, Section VI-B (lines 1016–1134).
* Line 1024 writes $-J(Q^\top \dot{\Omega}^d - \omega^\times Q^\top \Omega^d)$ in
  `\eqref{eqn:Attitude Tracking}`, which carries the same sign as $+J(\omega^\times Q^\top
  \Omega^d - Q^\top \dot{\Omega}^d)$ in `\eqref{eqn:Attitude Tracking Error Kinematics and
  Dynamics}` (line 594) and doubles rather than cancels the angular-velocity feedforward term
  (`attitude_adrc_error_dynamics_paper_residual`,
  `counterexample_attControlTorque_feedforward_sign`); `attControlTorque` repairs the sign to
  $+J(Q^\top \dot{\Omega}^d - \omega^\times Q^\top \Omega^d)$ and agrees identically with
  `attControlTorquePaper` when $\Omega^d = 0$ and $\dot{\Omega}^d = 0$.
* Lines 1108 and 1129 write $k_{AP}^{(p-1)/p}$ instead of $k_{AI}^{(p-1)/p}$ in the integral-state
  term of `\Gamma_{A2}` (`attAdrcPaperGamma2` vs. `attAdrcGamma2`; see
  `AttitudeControlWitnesses.lean` for the Section VII-B counterexample).
-/

public section

open Set Filter Topology Real Matrix

namespace Papers.arxiv_2306_08090

/-! ### 1. Inverse-Inertia Spectral Identity $\lambda_{\min}(J^{-2}) = \lambda_{\max}(J)^{-2}$ -/

section MatrixInvSq

/-- Real symmetric Hermitianness of $J^{-1} J^{-1}$ for any Hermitian matrix $J$. -/
theorem isHermitian_inv_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} (hJ : J.IsHermitian) : (J⁻¹ * J⁻¹).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, (Matrix.isHermitian_iff_isSymm.1 hJ).eq]

/-- Quadratic-form identity $v^\top (J^{-1} J^{-1}) v = (J^{-1} v)^\top (J^{-1} v)$ for real
Hermitian $J$. -/
theorem dotProduct_inv_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} (hJ : J.IsHermitian) (v : n → ℝ) :
    dotProduct v ((J⁻¹ * J⁻¹) *ᵥ v) = dotProduct (J⁻¹ *ᵥ v) (J⁻¹ *ᵥ v) := by
  have hsym : (J⁻¹)ᵀ = J⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (Matrix.isHermitian_iff_isSymm.1 hJ).eq]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]

/-- Rayleigh lower bound $\lambda_{\max}(J)^{-2} (v^\top v) \le (J^{-1} v)^\top (J^{-1} v)$ for
positive-definite $J$. -/
theorem inv_maxEigenvalue_sq_mul_dotProduct_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {J : Matrix n n ℝ} (hJ : J.PosDef) (v : n → ℝ) :
    hJ.isHermitian.maxEigenvalue⁻¹ ^ 2 * dotProduct v v ≤ dotProduct (J⁻¹ *ᵥ v) (J⁻¹ *ᵥ v) := by
  by_cases hv : v = 0
  · subst hv; simp
  have hmin_inv : hJ.inv.isHermitian.minEigenvalue = hJ.isHermitian.maxEigenvalue⁻¹ :=
    hJ.minEigenvalue_inv
  have hmin_pos : 0 < hJ.inv.isHermitian.minEigenvalue := hJ.inv.minEigenvalue_pos
  have hv_pos : 0 < euclidNorm v := euclidNorm_pos_of_ne_zero hv
  have hray := hJ.inv.isHermitian.minEigenvalue_mul_dotProduct_le v
  have hcs := (le_abs_self _).trans (abs_dotProduct_le_euclidNorm_mul v (J⁻¹ *ᵥ v))
  rw [← euclidNorm_sq] at hray
  have hnorm_le : hJ.inv.isHermitian.minEigenvalue * euclidNorm v ≤ euclidNorm (J⁻¹ *ᵥ v) := by
    nlinarith [euclidNorm_nonneg (J⁻¹ *ᵥ v)]
  have hsq := pow_le_pow_left₀ (mul_nonneg hmin_pos.le hv_pos.le) hnorm_le 2
  rw [mul_pow, euclidNorm_sq, euclidNorm_sq, hmin_inv] at hsq
  exact hsq

/-- Positive definiteness of $J^{-1} J^{-1}$ whenever $J \succ 0$. -/
theorem posDef_inv_mul_inv {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {J : Matrix n n ℝ} (hJ : J.PosDef) : (J⁻¹ * J⁻¹).PosDef := by
  have hmax_pos : 0 < hJ.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hJ.minEigenvalue_pos hJ.isHermitian.minEigenvalue_le_maxEigenvalue
  refine posDef_of_rayleigh_pos (isHermitian_inv_mul_inv hJ.isHermitian)
    (sq_pos_of_pos (inv_pos.2 hmax_pos)) fun v => ?_
  rw [dotProduct_inv_mul_inv hJ.isHermitian v]
  exact inv_maxEigenvalue_sq_mul_dotProduct_le hJ v

/-- Exact spectral identity $\lambda_{\min}(J^{-2}) = \lambda_{\max}(J)^{-2}$ for $J \succ 0$. -/
theorem minEigenvalue_inv_mul_inv {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {J : Matrix n n ℝ} (hJ : J.PosDef) :
    (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue =
      hJ.isHermitian.maxEigenvalue⁻¹ ^ 2 := by
  refine minEigenvalue_eq_of_rayleigh (isHermitian_inv_mul_inv hJ.isHermitian) (fun v => ?_) ?_
  · rw [dotProduct_inv_mul_inv hJ.isHermitian v]
    exact inv_maxEigenvalue_sq_mul_dotProduct_le hJ v
  · obtain ⟨i, hi⟩ := hJ.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : n → ℝ := (hJ.isHermitian.eigenvectorBasis i).ofLp
    have hv_norm : dotProduct v v = 1 := by
      rw [← euclidNorm_sq, euclidNorm_def]
      have hb : WithLp.toLp 2 v = hJ.isHermitian.eigenvectorBasis i := rfl
      rw [hb, hJ.isHermitian.eigenvectorBasis.norm_eq_one i, one_pow]
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, dotProduct_zero] at hv_norm; norm_num at hv_norm
    have hv_eig : J *ᵥ v = hJ.isHermitian.maxEigenvalue • v := by
      simpa [v, hi] using hJ.isHermitian.mulVec_eigenvectorBasis i
    have hmax_pos : 0 < hJ.isHermitian.maxEigenvalue :=
      lt_of_lt_of_le hJ.minEigenvalue_pos hJ.isHermitian.minEigenvalue_le_maxEigenvalue
    have hv_inv : J⁻¹ *ᵥ v = hJ.isHermitian.maxEigenvalue⁻¹ • v := by
      have h1 := congrArg (J⁻¹ *ᵥ ·) hv_eig
      rw [mulVec_inv_mulVec_of_posDef hJ, Matrix.mulVec_smul] at h1
      have h2 := congrArg (hJ.isHermitian.maxEigenvalue⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hmax_pos.ne', one_smul] at h2
      exact h2.symm
    refine ⟨v, hv_ne, ?_⟩
    rw [dotProduct_inv_mul_inv hJ.isHermitian v, hv_inv, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]

/-- Exact reciprocal identity $\lambda_{\min}(J^{-2})^{-1} = \lambda_{\max}(J)^2$ for
$J \succ 0$. -/
theorem inv_minEigenvalue_inv_mul_inv {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {J : Matrix n n ℝ} (hJ : J.PosDef) :
    (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue⁻¹ =
      hJ.isHermitian.maxEigenvalue ^ 2 := by
  rw [minEigenvalue_inv_mul_inv hJ, inv_pow, inv_inv]

/-- ESO–ADRC coupling bound $\frac{1}{2} e_\tau^\top e_\tau \le
\frac{1}{2} \lambda_{\min}(J^{-2})^{-1} \lambda_{\min}(\mathcal{P}_a)^{-1} V_{a0}$. -/
theorem half_dotProduct_eTau_le_diffLyapunov {p k_a3 κ_a : ℝ} (K : Fin 3 → ℝ)
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {P_a : Matrix (Fin 2) (Fin 2) ℝ} (hP_a : P_a.PosDef)
    (E_R : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : Fin 3 → ℝ) :
    (1 / 2) * dotProduct e_τ e_τ ≤
      ((1 / 2) * (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue⁻¹ *
        hP_a.isHermitian.minEigenvalue⁻¹) *
        diffLyapunov p k_a3 P_a (attEsoPsi p κ_a K E_R e_Ω) (J⁻¹ *ᵥ e_τ) := by
  let ψ_a := attEsoPsi p κ_a K E_R e_Ω
  let e₂ := J⁻¹ *ᵥ e_τ
  let V₀ := diffLyapunov p k_a3 P_a ψ_a e₂
  have hJ2_min : 0 < (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue :=
    (posDef_inv_mul_inv hJ).minEigenvalue_pos
  have hP_min : 0 < hP_a.isHermitian.minEigenvalue := hP_a.minEigenvalue_pos
  have h1 : (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue * dotProduct e_τ e_τ ≤
      dotProduct e₂ e₂ := by
    rw [← dotProduct_inv_mul_inv hJ.isHermitian e_τ]
    exact (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue_mul_dotProduct_le e_τ
  have h2 : dotProduct e₂ e₂ ≤ euclidNorm (diffZeta p k_a3 ψ_a e₂) ^ 2 := by
    rw [diffZeta_def, euclidNorm_sum_elim_sq, euclidNorm_sq, euclidNorm_sq]
    have hnn : 0 ≤ dotProduct (holderPhi1 p k_a3 ψ_a) (holderPhi1 p k_a3 ψ_a) :=
      Fintype.sum_nonneg fun i => mul_self_nonneg (holderPhi1 p k_a3 ψ_a i)
    linarith
  have h3 : hP_a.isHermitian.minEigenvalue * euclidNorm (diffZeta p k_a3 ψ_a e₂) ^ 2 ≤ V₀ :=
    (diffLyapunov_bounds p k_a3 hP_a.isHermitian ψ_a e₂).1
  have h4 : (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue *
      hP_a.isHermitian.minEigenvalue * dotProduct e_τ e_τ ≤ V₀ := by
    calc
      (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue * hP_a.isHermitian.minEigenvalue *
          dotProduct e_τ e_τ
        = hP_a.isHermitian.minEigenvalue *
            ((isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue * dotProduct e_τ e_τ) := by
              ring
      _ ≤ hP_a.isHermitian.minEigenvalue * dotProduct e₂ e₂ :=
            mul_le_mul_of_nonneg_left h1 hP_min.le
      _ ≤ hP_a.isHermitian.minEigenvalue * euclidNorm (diffZeta p k_a3 ψ_a e₂) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 hP_min.le
      _ ≤ V₀ := h3
  have hmul := mul_le_mul_of_nonneg_left h4
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
      (mul_nonneg (inv_nonneg.2 hJ2_min.le) (inv_nonneg.2 hP_min.le)))
  calc
    (1 / 2) * dotProduct e_τ e_τ
      = ((1 / 2) * ((isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue⁻¹ *
            hP_a.isHermitian.minEigenvalue⁻¹)) *
          ((isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue *
            hP_a.isHermitian.minEigenvalue * dotProduct e_τ e_τ) := by
        field_simp [hJ2_min.ne', hP_min.ne']
    _ ≤ ((1 / 2) * ((isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue⁻¹ *
          hP_a.isHermitian.minEigenvalue⁻¹)) * V₀ := hmul
    _ = ((1 / 2) * (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue⁻¹ *
          hP_a.isHermitian.minEigenvalue⁻¹) * V₀ := by ring

end MatrixInvSq

/-! ### 2. Proposition 4: Attitude-Tracking ADRC Law, Integral Filter, and Gain Constraints -/

section AttitudeAdrcDesign

/-- Rotational tracking sliding variable
$\psi_A = \omega + \kappa_A \bigl(s_K(Q) + (s_K(Q)^\top s_K(Q))^{\frac{1-p}{p}} s_K(Q)\bigr)$
(`\eqref{eqn:psiA}`). -/
noncomputable def attTrackPsi (p κ_A : ℝ) (K : Fin 3 → ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  attEsoPsi p κ_A K Q ω

theorem attTrackPsi_def (p κ_A : ℝ) (K : Fin 3 → ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) :
    attTrackPsi p κ_A K Q ω =
      ω + κ_A • (morseGradVec K Q +
        (dotProduct (morseGradVec K Q) (morseGradVec K Q)) ^ ((1 - p) / p) •
          morseGradVec K Q) := attEsoPsi_def p κ_A K Q ω

@[simp] theorem attTrackPsi_apply (p κ_A : ℝ) (K : Fin 3 → ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) (i : Fin 3) :
    attTrackPsi p κ_A K Q ω i =
      ω i + κ_A * (morseGradVec K Q i +
        (dotProduct (morseGradVec K Q) (morseGradVec K Q)) ^ ((1 - p) / p) *
          morseGradVec K Q i) :=
  attEsoPsi_apply p κ_A K Q ω i

theorem attTrackPsi_of_morseGradVec_eq_zero (p κ_A : ℝ) {K : Fin 3 → ℝ}
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hs : morseGradVec K Q = 0) (ω : Fin 3 → ℝ) :
    attTrackPsi p κ_A K Q ω = ω :=
  attEsoPsi_of_morseGradVec_eq_zero p κ_A hs ω

@[simp] theorem attTrackPsi_one_zero (p κ_A : ℝ) (K : Fin 3 → ℝ) :
    attTrackPsi p κ_A K 1 0 = 0 :=
  attEsoPsi_one_zero p κ_A K

theorem continuous_attTrackPsi {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) (κ_A : ℝ) (K : Fin 3 → ℝ) :
    Continuous (fun z : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) =>
      attTrackPsi p κ_A K z.1 z.2) :=
  continuous_attEsoPsi hp₀ hp₂ κ_A K

/-- Integral-filter right-hand side
$\dot{\psi}_{AI} = -L_A \psi_{AI} - L_A (\psi_{AI}^\top \psi_{AI})^{\frac{1-p}{p}} \psi_{AI} +
\psi_A$ (line 1027). -/
noncomputable def attIntegralRhs (L_A : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ)
    (ψ_AI ψ_A : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(L_A *ᵥ ψ_AI) - L_A *ᵥ ((dotProduct ψ_AI ψ_AI) ^ ((1 - p) / p) • ψ_AI) + ψ_A

theorem attIntegralRhs_def (L_A : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ) (ψ_AI ψ_A : Fin 3 → ℝ) :
    attIntegralRhs L_A p ψ_AI ψ_A =
      -(L_A *ᵥ ψ_AI) - L_A *ᵥ ((dotProduct ψ_AI ψ_AI) ^ ((1 - p) / p) • ψ_AI) + ψ_A := by rfl

@[simp] theorem attIntegralRhs_zero (L_A : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ) :
    attIntegralRhs L_A p 0 0 = 0 := by
  simp [attIntegralRhs_def]

theorem continuous_attIntegralRhs (L_A : Matrix (Fin 3) (Fin 3) ℝ) {p : ℝ}
    (hp₀ : 0 < p) (hp₂ : p < 2) :
    Continuous (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => attIntegralRhs L_A p z.1 z.2) := by
  have hr : -1 / 2 < (1 - p) / p := by rw [div_lt_div_iff₀ (by norm_num) hp₀]; linarith
  have hc_lin : Continuous (fun v : Fin 3 → ℝ => L_A *ᵥ v) := by
    refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hc₁ : Continuous (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => -(L_A *ᵥ z.1)) :=
    (hc_lin.comp continuous_fst).neg
  have hc₂ : Continuous (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      L_A *ᵥ ((dotProduct z.1 z.1) ^ ((1 - p) / p) • z.1)) :=
    hc_lin.comp ((continuous_rpow_dotProduct_smul hr).comp continuous_fst)
  exact ((hc₁.sub hc₂).add continuous_snd).congr
    fun z => (attIntegralRhs_def L_A p z.1 z.2).symm

/-- Verbatim attitude-tracking control torque $\tau^{\mathrm{paper}}$ from
`\eqref{eqn:Attitude Tracking}` (line 1024), preserving the $-J(Q^\top \dot{\Omega}^d -
\omega^\times Q^\top \Omega^d)$ sign. -/
noncomputable def attControlTorquePaper (P : RotorcraftParams) (p k_AD k_AP k_AI κ_A : ℝ)
    (L_A : Matrix (Fin 3) (Fin 3) ℝ) (K : Fin 3 → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (Ω ω ψ_AI Ω_d' Ω_d τHat_D : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let ψ_A := attTrackPsi p κ_A K Q ω;
  let s_Q := morseGradVec K Q;
  let w_Q := morseGradDerivVec K Q ω;
  -(k_AD • (L_A *ᵥ (ψ_A + (dotProduct ψ_A ψ_A) ^ ((1 - p) / p) • ψ_A))) -
    k_AP • s_Q - k_AI • ψ_AI -
    P.inertia *ᵥ (Qᵀ *ᵥ Ω_d' - TauCeti.crossProductMatrix ℝ ω *ᵥ (Qᵀ *ᵥ Ω_d)) -
    ((P.inertia *ᵥ Ω) ⨯₃ Ω) - τHat_D -
    κ_A • (P.inertia *ᵥ w_Q) -
    κ_A • (P.inertia *ᵥ ((dotProduct s_Q s_Q) ^ ((1 - p) / p) •
      (reflectionPerturbMatrix3 s_Q ((p - 1) / p) *ᵥ w_Q)))

theorem attControlTorquePaper_def (P : RotorcraftParams) (p k_AD k_AP k_AI κ_A : ℝ)
    (L_A : Matrix (Fin 3) (Fin 3) ℝ) (K : Fin 3 → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (Ω ω ψ_AI Ω_d' Ω_d τHat_D : Fin 3 → ℝ) :
    attControlTorquePaper P p k_AD k_AP k_AI κ_A L_A K Q Ω ω ψ_AI Ω_d' Ω_d τHat_D =
      let ψ_A := attTrackPsi p κ_A K Q ω;
      let s_Q := morseGradVec K Q;
      let w_Q := morseGradDerivVec K Q ω;
      -(k_AD • (L_A *ᵥ (ψ_A + (dotProduct ψ_A ψ_A) ^ ((1 - p) / p) • ψ_A))) -
        k_AP • s_Q - k_AI • ψ_AI -
        P.inertia *ᵥ (Qᵀ *ᵥ Ω_d' - TauCeti.crossProductMatrix ℝ ω *ᵥ (Qᵀ *ᵥ Ω_d)) -
        ((P.inertia *ᵥ Ω) ⨯₃ Ω) - τHat_D -
        κ_A • (P.inertia *ᵥ w_Q) -
        κ_A • (P.inertia *ᵥ ((dotProduct s_Q s_Q) ^ ((1 - p) / p) •
          (reflectionPerturbMatrix3 s_Q ((p - 1) / p) *ᵥ w_Q))) := by rfl

/-- Repaired attitude-tracking control torque $\tau$ cancelling
$+J(\omega^\times Q^\top \Omega^d - Q^\top \dot{\Omega}^d)$ in
`\eqref{eqn:Attitude Tracking Error Kinematics and Dynamics}`. -/
noncomputable def attControlTorque (P : RotorcraftParams) (p k_AD k_AP k_AI κ_A : ℝ)
    (L_A : Matrix (Fin 3) (Fin 3) ℝ) (K : Fin 3 → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (Ω ω ψ_AI Ω_d' Ω_d τHat_D : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let ψ_A := attTrackPsi p κ_A K Q ω;
  let s_Q := morseGradVec K Q;
  let w_Q := morseGradDerivVec K Q ω;
  -(k_AD • (L_A *ᵥ (ψ_A + (dotProduct ψ_A ψ_A) ^ ((1 - p) / p) • ψ_A))) -
    k_AP • s_Q - k_AI • ψ_AI +
    P.inertia *ᵥ (Qᵀ *ᵥ Ω_d' - TauCeti.crossProductMatrix ℝ ω *ᵥ (Qᵀ *ᵥ Ω_d)) -
    ((P.inertia *ᵥ Ω) ⨯₃ Ω) - τHat_D -
    κ_A • (P.inertia *ᵥ w_Q) -
    κ_A • (P.inertia *ᵥ ((dotProduct s_Q s_Q) ^ ((1 - p) / p) •
      (reflectionPerturbMatrix3 s_Q ((p - 1) / p) *ᵥ w_Q)))

theorem attControlTorque_def (P : RotorcraftParams) (p k_AD k_AP k_AI κ_A : ℝ)
    (L_A : Matrix (Fin 3) (Fin 3) ℝ) (K : Fin 3 → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (Ω ω ψ_AI Ω_d' Ω_d τHat_D : Fin 3 → ℝ) :
    attControlTorque P p k_AD k_AP k_AI κ_A L_A K Q Ω ω ψ_AI Ω_d' Ω_d τHat_D =
      let ψ_A := attTrackPsi p κ_A K Q ω;
      let s_Q := morseGradVec K Q;
      let w_Q := morseGradDerivVec K Q ω;
      -(k_AD • (L_A *ᵥ (ψ_A + (dotProduct ψ_A ψ_A) ^ ((1 - p) / p) • ψ_A))) -
        k_AP • s_Q - k_AI • ψ_AI +
        P.inertia *ᵥ (Qᵀ *ᵥ Ω_d' - TauCeti.crossProductMatrix ℝ ω *ᵥ (Qᵀ *ᵥ Ω_d)) -
        ((P.inertia *ᵥ Ω) ⨯₃ Ω) - τHat_D -
        κ_A • (P.inertia *ᵥ w_Q) -
        κ_A • (P.inertia *ᵥ ((dotProduct s_Q s_Q) ^ ((1 - p) / p) •
          (reflectionPerturbMatrix3 s_Q ((p - 1) / p) *ᵥ w_Q))) := by rfl

/-- Exact agreement between verbatim `attControlTorquePaper` and `attControlTorque` when
$\Omega^d = 0$ and $\dot{\Omega}^d = 0$. -/
theorem attControlTorquePaper_eq_of_angVel_ref_zero (P : RotorcraftParams)
    (p k_AD k_AP k_AI κ_A : ℝ) (L_A : Matrix (Fin 3) (Fin 3) ℝ) (K : Fin 3 → ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (Ω ω ψ_AI τHat_D : Fin 3 → ℝ) :
    attControlTorquePaper P p k_AD k_AP k_AI κ_A L_A K Q Ω ω ψ_AI 0 0 τHat_D =
      attControlTorque P p k_AD k_AP k_AI κ_A L_A K Q Ω ω ψ_AI 0 0 τHat_D := by
  simp [attControlTorquePaper_def, attControlTorque_def]

/-- Pointwise rotational ADRC feedback + integral-state equations at time $t$ (Proposition 4). -/
def HasAttitudeAdrcControlAt (P : RotorcraftParams) (p k_AD k_AP k_AI κ_A : ℝ)
    (L_A : Matrix (Fin 3) (Fin 3) ℝ) (K : Fin 3 → ℝ)
    (R_d R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Ω_d Ω τ τHat_D ψ_AI : ℝ → Fin 3 → ℝ) (Ω_d' : Fin 3 → ℝ) (t : ℝ) : Prop :=
  let Q := attTrackingErr (R_d t) (R t)
  let ω := angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t)
  τ t = attControlTorque P p k_AD k_AP k_AI κ_A L_A K Q (Ω t) ω (ψ_AI t) Ω_d' (Ω_d t)
      (τHat_D t) ∧
    HasDerivAt ψ_AI (attIntegralRhs L_A p (ψ_AI t) (attTrackPsi p κ_A K Q ω)) t

theorem HasAttitudeAdrcControlAt_def (P : RotorcraftParams) (p k_AD k_AP k_AI κ_A : ℝ)
    (L_A : Matrix (Fin 3) (Fin 3) ℝ) (K : Fin 3 → ℝ)
    (R_d R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Ω_d Ω τ τHat_D ψ_AI : ℝ → Fin 3 → ℝ) (Ω_d' : Fin 3 → ℝ) (t : ℝ) :
    HasAttitudeAdrcControlAt P p k_AD k_AP k_AI κ_A L_A K R_d R Ω_d Ω τ τHat_D ψ_AI Ω_d' t ↔
      let Q := attTrackingErr (R_d t) (R t)
      let ω := angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t)
      τ t = attControlTorque P p k_AD k_AP k_AI κ_A L_A K Q (Ω t) ω (ψ_AI t) Ω_d' (Ω_d t)
          (τHat_D t) ∧
        HasDerivAt ψ_AI (attIntegralRhs L_A p (ψ_AI t) (attTrackPsi p κ_A K Q ω)) t := by rfl

/-- Joint ESO + attitude-tracking ADRC gain constraints of Propositions 2 and 4. -/
structure IsAttitudeAdrcGains (P : RotorcraftParams)
    (p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A : ℝ) (K : Fin 3 → ℝ)
    (Q_a : Matrix (Fin 2) (Fin 2) ℝ) (L_A : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  inertia_posDef : P.inertia.PosDef
  esoGains : IsAttitudeEsoGains p k_a1 k_a2 k_a3 κ_a K Q_a
  k_AD_pos : 0 < k_AD
  k_AP_pos : 0 < k_AP
  k_AI_pos : 0 < k_AI
  κ_A_pos : 0 < κ_A
  posDef_LA : L_A.PosDef
  damping_constraint : 0 < 2 * k_AD * posDef_LA.isHermitian.minEigenvalue - 1
  eso_coupling_constraint :
    0 < attEsoGamma1 k_a3 κ_a esoGains.posDef_P.isHermitian esoGains.posDef_Q.isHermitian -
      (1 / 2) * (isHermitian_inv_mul_inv inertia_posDef.isHermitian).minEigenvalue⁻¹ *
        esoGains.posDef_P.isHermitian.minEigenvalue⁻¹

/-- Linear decay constant $\Gamma_{A1}$ (lines 1118–1123). -/
noncomputable def attAdrcGamma1 (k_a3 κ_a k_AD κ_A : ℝ)
    {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} {J L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (hJ : J.IsHermitian) (hL_A : L_A.IsHermitian) : ℝ :=
  min
    (attEsoGamma1 k_a3 κ_a hP_a hQ_a -
      (1 / 2) * (isHermitian_inv_mul_inv hJ).minEigenvalue⁻¹ * hP_a.minEigenvalue⁻¹)
    (min
      (min (2 * (k_AD * hL_A.minEigenvalue - 1 / 2) * hJ.maxEigenvalue⁻¹) κ_A)
      (2 * hL_A.minEigenvalue))

/-- Verbatim paper fractional-power decay constant $\Gamma_{A2}^{\mathrm{paper}}$
(lines 1125–1130, containing the $k_{AP}^{(p-1)/p}$ typo in the last entry). -/
noncomputable def attAdrcPaperGamma2 (p κ_a k_AD k_AP κ_A : ℝ)
    {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} {J L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (hJ : J.IsHermitian) (hL_A : L_A.IsHermitian) : ℝ :=
  min
    (attEsoGamma2 p κ_a hP_a hQ_a)
    (min
      (min
        (2 ^ (1 / p) * k_AD * hL_A.minEigenvalue * hJ.maxEigenvalue ^ (-(1 / p)))
        (κ_A * k_AP ^ ((p - 1) / p)))
      (2 ^ (1 / p) * k_AP ^ ((p - 1) / p) * hL_A.minEigenvalue))

/-- Repaired fractional-power decay constant $\Gamma_{A2}$ with $k_{AI}^{(p-1)/p}$ on the
integral term. -/
noncomputable def attAdrcGamma2 (p κ_a k_AD k_AP k_AI κ_A : ℝ)
    {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} {J L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (hJ : J.IsHermitian) (hL_A : L_A.IsHermitian) : ℝ :=
  min
    (attEsoGamma2 p κ_a hP_a hQ_a)
    (min
      (min
        (2 ^ (1 / p) * k_AD * hL_A.minEigenvalue * hJ.maxEigenvalue ^ (-(1 / p)))
        (κ_A * k_AP ^ ((p - 1) / p)))
      (2 ^ (1 / p) * k_AI ^ ((p - 1) / p) * hL_A.minEigenvalue))

/-- Sublevel-weighted linear decay constant $\Gamma_{A1,\mu}$ for AG-FFTS on sublevels
$c < 2(K_2 + K_3)$. -/
noncomputable def attAdrcSublevelGamma1 (μ k_a3 κ_a k_AD κ_A : ℝ)
    {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} {J L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (hJ : J.IsHermitian) (hL_A : L_A.IsHermitian) : ℝ :=
  min
    (min
      (attEsoGamma1 k_a3 κ_a hP_a hQ_a -
        (1 / 2) * (isHermitian_inv_mul_inv hJ).minEigenvalue⁻¹ * hP_a.minEigenvalue⁻¹)
      (μ * (κ_a - 1 / 2)))
    (min
      (min (2 * (k_AD * hL_A.minEigenvalue - 1 / 2) * hJ.maxEigenvalue⁻¹) (μ * κ_A))
      (2 * hL_A.minEigenvalue))

/-- Sublevel-weighted fractional-power decay constant $\Gamma_{A2,\mu}$ for AG-FFTS on sublevels
$c < 2(K_2 + K_3)$. -/
noncomputable def attAdrcSublevelGamma2 (μ p κ_a k_AD k_AP k_AI κ_A : ℝ)
    {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} {J L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (hJ : J.IsHermitian) (hL_A : L_A.IsHermitian) : ℝ :=
  min
    (attEsoSublevelGamma2 μ p κ_a hP_a hQ_a)
    (min
      (min
        (2 ^ (1 / p) * k_AD * hL_A.minEigenvalue * hJ.maxEigenvalue ^ (-(1 / p)))
        (μ ^ (1 / p) * κ_A * k_AP ^ ((p - 1) / p)))
      (2 ^ (1 / p) * k_AI ^ ((p - 1) / p) * hL_A.minEigenvalue))

theorem attAdrcGamma1_def (k_a3 κ_a k_AD κ_A : ℝ)
    {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} {J L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (hJ : J.IsHermitian) (hL_A : L_A.IsHermitian) :
    attAdrcGamma1 k_a3 κ_a k_AD κ_A hP_a hQ_a hJ hL_A =
      min
        (attEsoGamma1 k_a3 κ_a hP_a hQ_a -
          (1 / 2) * (isHermitian_inv_mul_inv hJ).minEigenvalue⁻¹ * hP_a.minEigenvalue⁻¹)
        (min
          (min (2 * (k_AD * hL_A.minEigenvalue - 1 / 2) * hJ.maxEigenvalue⁻¹) κ_A)
          (2 * hL_A.minEigenvalue)) := by rfl

theorem attAdrcPaperGamma2_def (p κ_a k_AD k_AP κ_A : ℝ)
    {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} {J L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (hJ : J.IsHermitian) (hL_A : L_A.IsHermitian) :
    attAdrcPaperGamma2 p κ_a k_AD k_AP κ_A hP_a hQ_a hJ hL_A =
      min
        (attEsoGamma2 p κ_a hP_a hQ_a)
        (min
          (min
            (2 ^ (1 / p) * k_AD * hL_A.minEigenvalue * hJ.maxEigenvalue ^ (-(1 / p)))
            (κ_A * k_AP ^ ((p - 1) / p)))
          (2 ^ (1 / p) * k_AP ^ ((p - 1) / p) * hL_A.minEigenvalue)) := by rfl

theorem attAdrcGamma2_def (p κ_a k_AD k_AP k_AI κ_A : ℝ)
    {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} {J L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (hJ : J.IsHermitian) (hL_A : L_A.IsHermitian) :
    attAdrcGamma2 p κ_a k_AD k_AP k_AI κ_A hP_a hQ_a hJ hL_A =
      min
        (attEsoGamma2 p κ_a hP_a hQ_a)
        (min
          (min
            (2 ^ (1 / p) * k_AD * hL_A.minEigenvalue * hJ.maxEigenvalue ^ (-(1 / p)))
            (κ_A * k_AP ^ ((p - 1) / p)))
          (2 ^ (1 / p) * k_AI ^ ((p - 1) / p) * hL_A.minEigenvalue)) := by rfl

theorem attAdrcSublevelGamma1_def (μ k_a3 κ_a k_AD κ_A : ℝ)
    {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} {J L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (hJ : J.IsHermitian) (hL_A : L_A.IsHermitian) :
    attAdrcSublevelGamma1 μ k_a3 κ_a k_AD κ_A hP_a hQ_a hJ hL_A =
      min
        (min
          (attEsoGamma1 k_a3 κ_a hP_a hQ_a -
            (1 / 2) * (isHermitian_inv_mul_inv hJ).minEigenvalue⁻¹ * hP_a.minEigenvalue⁻¹)
          (μ * (κ_a - 1 / 2)))
        (min
          (min (2 * (k_AD * hL_A.minEigenvalue - 1 / 2) * hJ.maxEigenvalue⁻¹) (μ * κ_A))
          (2 * hL_A.minEigenvalue)) := by rfl

theorem attAdrcSublevelGamma2_def (μ p κ_a k_AD k_AP k_AI κ_A : ℝ)
    {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} {J L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (hJ : J.IsHermitian) (hL_A : L_A.IsHermitian) :
    attAdrcSublevelGamma2 μ p κ_a k_AD k_AP k_AI κ_A hP_a hQ_a hJ hL_A =
      min
        (attEsoSublevelGamma2 μ p κ_a hP_a hQ_a)
        (min
          (min
            (2 ^ (1 / p) * k_AD * hL_A.minEigenvalue * hJ.maxEigenvalue ^ (-(1 / p)))
            (μ ^ (1 / p) * κ_A * k_AP ^ ((p - 1) / p)))
          (2 ^ (1 / p) * k_AI ^ ((p - 1) / p) * hL_A.minEigenvalue)) := by rfl

theorem attAdrcSublevelGamma1_one {P : RotorcraftParams}
    {p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAttitudeAdrcGains P p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A) :
    attAdrcSublevelGamma1 1 k_a3 κ_a k_AD κ_A hg.esoGains.posDef_P.isHermitian
      hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian hg.posDef_LA.isHermitian =
      attAdrcGamma1 k_a3 κ_a k_AD κ_A hg.esoGains.posDef_P.isHermitian
        hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
        hg.posDef_LA.isHermitian := by
  rw [attAdrcSublevelGamma1_def, attAdrcGamma1_def, one_mul, one_mul]
  have hle1 : attEsoGamma1 k_a3 κ_a hg.esoGains.posDef_P.isHermitian
      hg.esoGains.posDef_Q.isHermitian ≤ κ_a - 1 / 2 := by
    rw [attEsoGamma1_def]; exact min_le_right _ _
  have hc_pos : 0 < (1 / 2) *
      (isHermitian_inv_mul_inv hg.inertia_posDef.isHermitian).minEigenvalue⁻¹ *
      hg.esoGains.posDef_P.isHermitian.minEigenvalue⁻¹ := by
    have hJ2 := (posDef_inv_mul_inv hg.inertia_posDef).minEigenvalue_pos
    have hPm := hg.esoGains.posDef_P.minEigenvalue_pos
    positivity
  have hmin : min
      (attEsoGamma1 k_a3 κ_a hg.esoGains.posDef_P.isHermitian hg.esoGains.posDef_Q.isHermitian -
        (1 / 2) * (isHermitian_inv_mul_inv hg.inertia_posDef.isHermitian).minEigenvalue⁻¹ *
          hg.esoGains.posDef_P.isHermitian.minEigenvalue⁻¹)
      (κ_a - 1 / 2) =
      attEsoGamma1 k_a3 κ_a hg.esoGains.posDef_P.isHermitian hg.esoGains.posDef_Q.isHermitian -
        (1 / 2) * (isHermitian_inv_mul_inv hg.inertia_posDef.isHermitian).minEigenvalue⁻¹ *
          hg.esoGains.posDef_P.isHermitian.minEigenvalue⁻¹ :=
    min_eq_left (by linarith)
  rw [hmin]

@[simp] theorem attAdrcSublevelGamma2_one (p κ_a k_AD k_AP k_AI κ_A : ℝ)
    {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} {J L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (hJ : J.IsHermitian) (hL_A : L_A.IsHermitian) :
    attAdrcSublevelGamma2 1 p κ_a k_AD k_AP k_AI κ_A hP_a hQ_a hJ hL_A =
      attAdrcGamma2 p κ_a k_AD k_AP k_AI κ_A hP_a hQ_a hJ hL_A := by
  simp [attAdrcSublevelGamma2_def, attAdrcGamma2_def]

theorem attAdrcSublevelGamma1_pos {P : RotorcraftParams}
    {μ p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ} (hμ : 0 < μ)
    (hg : IsAttitudeAdrcGains P p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A) :
    0 < attAdrcSublevelGamma1 μ k_a3 κ_a k_AD κ_A hg.esoGains.posDef_P.isHermitian
      hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
      hg.posDef_LA.isHermitian := by
  rw [attAdrcSublevelGamma1_def]
  have hJmax : 0 < hg.inertia_posDef.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hg.inertia_posDef.minEigenvalue_pos
      hg.inertia_posDef.isHermitian.minEigenvalue_le_maxEigenvalue
  have hLmin : 0 < hg.posDef_LA.isHermitian.minEigenvalue := hg.posDef_LA.minEigenvalue_pos
  have hκa : 1 / 2 < κ_a :=
    ((IsAttitudeEsoGains_def p k_a1 k_a2 k_a3 κ_a K Q_a).1 hg.esoGains).2.2.2.2.2.1
  exact lt_min
    (lt_min hg.eso_coupling_constraint (mul_pos hμ (by linarith)))
    (lt_min
      (lt_min (mul_pos (by linarith [hg.damping_constraint]) (inv_pos.2 hJmax))
        (mul_pos hμ hg.κ_A_pos))
      (by linarith))

theorem attAdrcSublevelGamma2_pos {P : RotorcraftParams}
    {μ p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ} (hμ : 0 < μ)
    (hg : IsAttitudeAdrcGains P p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A) :
    0 < attAdrcSublevelGamma2 μ p κ_a k_AD k_AP k_AI κ_A hg.esoGains.posDef_P.isHermitian
      hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
      hg.posDef_LA.isHermitian := by
  rw [attAdrcSublevelGamma2_def]
  have hJmax : 0 < hg.inertia_posDef.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hg.inertia_posDef.minEigenvalue_pos
      hg.inertia_posDef.isHermitian.minEigenvalue_le_maxEigenvalue
  have hLmin : 0 < hg.posDef_LA.isHermitian.minEigenvalue := hg.posDef_LA.minEigenvalue_pos
  exact lt_min (attEsoSublevelGamma2_pos hμ hg.esoGains)
    (lt_min
      (lt_min
        (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hg.k_AD_pos) hLmin)
          (Real.rpow_pos_of_pos hJmax _))
        (mul_pos (mul_pos (Real.rpow_pos_of_pos hμ _) hg.κ_A_pos)
          (Real.rpow_pos_of_pos hg.k_AP_pos _)))
      (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hg.k_AI_pos _))
        hLmin))

theorem attAdrcGamma1_pos {P : RotorcraftParams}
    {p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAttitudeAdrcGains P p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A) :
    0 < attAdrcGamma1 k_a3 κ_a k_AD κ_A hg.esoGains.posDef_P.isHermitian
      hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
      hg.posDef_LA.isHermitian := by
  rw [← attAdrcSublevelGamma1_one hg]; exact attAdrcSublevelGamma1_pos zero_lt_one hg

theorem attAdrcGamma2_pos {P : RotorcraftParams}
    {p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAttitudeAdrcGains P p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A) :
    0 < attAdrcGamma2 p κ_a k_AD k_AP k_AI κ_A hg.esoGains.posDef_P.isHermitian
      hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
      hg.posDef_LA.isHermitian := by
  rw [← attAdrcSublevelGamma2_one]; exact attAdrcSublevelGamma2_pos zero_lt_one hg

end AttitudeAdrcDesign

/-! ### 3. Closed-Loop Tracking Error Dynamics, Morse–Lyapunov Function, and Feedforward Sign -/

section AttitudeAdrcDynamics

/-- **Theorem 5, Part 1 (`\eqref{eqn:Attitude Tracking Error Dynamics}`)**: closed-loop attitude
tracking error kinematics and dynamics under `attControlTorque`. -/
theorem attitude_adrc_error_dynamics {P : RotorcraftParams}
    {p k_AD k_AP k_AI κ_A : ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ} {K : Fin 3 → ℝ}
    {R_d R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {Ω_d Ω τ τ_D τHat_D ψ_AI : ℝ → Fin 3 → ℝ} {Ω_d' Ω' : Fin 3 → ℝ} {t : ℝ}
    (hR_dSO : R_d t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRSO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR_d : HasDerivAt R_d (R_d t * TauCeti.crossProductMatrix ℝ (Ω_d t)) t)
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t)
    (hΩ_d : HasDerivAt Ω_d Ω_d' t) (hΩ : HasDerivAt Ω Ω' t)
    (hdyn : P.inertia *ᵥ Ω' = (P.inertia *ᵥ Ω t) ⨯₃ Ω t + τ t + τ_D t)
    (hctrl : HasAttitudeAdrcControlAt P p k_AD k_AP k_AI κ_A L_A K R_d R Ω_d Ω τ τHat_D ψ_AI
      Ω_d' t) :
    let Q := attTrackingErr (R_d t) (R t)
    let ω := angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t)
    let ω' := Ω' + TauCeti.crossProductMatrix ℝ ω *ᵥ (Qᵀ *ᵥ Ω_d t) - Qᵀ *ᵥ Ω_d'
    let ψ_A := attTrackPsi p κ_A K Q ω
    let s_Q := morseGradVec K Q
    let w_Q := morseGradDerivVec K Q ω
    HasDerivAt (fun s => attTrackingErr (R_d s) (R s))
        (Q * TauCeti.crossProductMatrix ℝ ω) t ∧
      HasDerivAt (fun s => angVelTrackingErr (R_d s) (R s) (Ω_d s) (Ω s)) ω' t ∧
      P.inertia *ᵥ ω' =
        torqueDistEsoErr (τ_D t) (τHat_D t) -
          k_AD • (L_A *ᵥ (ψ_A + (dotProduct ψ_A ψ_A) ^ ((1 - p) / p) • ψ_A)) -
          k_AP • s_Q - k_AI • ψ_AI t - κ_A • (P.inertia *ᵥ w_Q) -
          κ_A • (P.inertia *ᵥ ((dotProduct s_Q s_Q) ^ ((1 - p) / p) •
            (reflectionPerturbMatrix3 s_Q ((p - 1) / p) *ᵥ w_Q))) ∧
      HasDerivAt ψ_AI (attIntegralRhs L_A p (ψ_AI t) ψ_A) t := by
  obtain ⟨h1, h2, h3⟩ := attitude_tracking_error_dynamics hR_dSO hRSO hR_d hR hΩ_d hΩ hdyn
  rcases hctrl with ⟨hτ, hψAI⟩
  refine ⟨h1, h2, ?_, hψAI⟩
  rw [h3, hτ, attControlTorque_def, torqueDistEsoErr_def]; dsimp only
  have hcross : P.inertia *ᵥ (TauCeti.crossProductMatrix ℝ
        (angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t)) *ᵥ
        ((attTrackingErr (R_d t) (R t))ᵀ *ᵥ Ω_d t) -
        (attTrackingErr (R_d t) (R t))ᵀ *ᵥ Ω_d') =
      -(P.inertia *ᵥ ((attTrackingErr (R_d t) (R t))ᵀ *ᵥ Ω_d' -
        TauCeti.crossProductMatrix ℝ (angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t)) *ᵥ
          ((attTrackingErr (R_d t) (R t))ᵀ *ᵥ Ω_d t))) := by
    rw [← Matrix.mulVec_neg, neg_sub]
  rw [hcross]; abel

/-- Exact residual identity for verbatim line 1024 (`attControlTorquePaper`): replacing
`attControlTorque` with `attControlTorquePaper` leaves the uncancelled feedforward error
$2 J (\omega^\times Q^\top \Omega^d - Q^\top \dot{\Omega}^d)$. -/
theorem attitude_adrc_error_dynamics_paper_residual {P : RotorcraftParams}
    {p k_AD k_AP k_AI κ_A : ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ} {K : Fin 3 → ℝ}
    {R_d R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {Ω_d Ω τ τ_D τHat_D ψ_AI : ℝ → Fin 3 → ℝ} {Ω_d' Ω' : Fin 3 → ℝ} {t : ℝ}
    (hR_dSO : R_d t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRSO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR_d : HasDerivAt R_d (R_d t * TauCeti.crossProductMatrix ℝ (Ω_d t)) t)
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t)
    (hΩ_d : HasDerivAt Ω_d Ω_d' t) (hΩ : HasDerivAt Ω Ω' t)
    (hdyn : P.inertia *ᵥ Ω' = (P.inertia *ᵥ Ω t) ⨯₃ Ω t + τ t + τ_D t)
    (hτ : τ t = attControlTorquePaper P p k_AD k_AP k_AI κ_A L_A K
      (attTrackingErr (R_d t) (R t)) (Ω t)
      (angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t)) (ψ_AI t) Ω_d' (Ω_d t) (τHat_D t)) :
    let Q := attTrackingErr (R_d t) (R t)
    let ω := angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t)
    let ω' := Ω' + TauCeti.crossProductMatrix ℝ ω *ᵥ (Qᵀ *ᵥ Ω_d t) - Qᵀ *ᵥ Ω_d'
    let ψ_A := attTrackPsi p κ_A K Q ω
    let s_Q := morseGradVec K Q
    let w_Q := morseGradDerivVec K Q ω
    P.inertia *ᵥ ω' =
      (torqueDistEsoErr (τ_D t) (τHat_D t) -
        k_AD • (L_A *ᵥ (ψ_A + (dotProduct ψ_A ψ_A) ^ ((1 - p) / p) • ψ_A)) -
        k_AP • s_Q - k_AI • ψ_AI t - κ_A • (P.inertia *ᵥ w_Q) -
        κ_A • (P.inertia *ᵥ ((dotProduct s_Q s_Q) ^ ((1 - p) / p) •
          (reflectionPerturbMatrix3 s_Q ((p - 1) / p) *ᵥ w_Q)))) +
      (2 : ℝ) • (P.inertia *ᵥ (TauCeti.crossProductMatrix ℝ ω *ᵥ (Qᵀ *ᵥ Ω_d t) - Qᵀ *ᵥ Ω_d')) := by
  obtain ⟨_, _, h3⟩ := attitude_tracking_error_dynamics hR_dSO hRSO hR_d hR hΩ_d hΩ hdyn
  dsimp only
  rw [h3, hτ, attControlTorquePaper_def, torqueDistEsoErr_def]; dsimp only
  have hcross : P.inertia *ᵥ ((attTrackingErr (R_d t) (R t))ᵀ *ᵥ Ω_d' -
        TauCeti.crossProductMatrix ℝ (angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t)) *ᵥ
          ((attTrackingErr (R_d t) (R t))ᵀ *ᵥ Ω_d t)) =
      -(P.inertia *ᵥ (TauCeti.crossProductMatrix ℝ
        (angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t)) *ᵥ
        ((attTrackingErr (R_d t) (R t))ᵀ *ᵥ Ω_d t) -
        (attTrackingErr (R_d t) (R t))ᵀ *ᵥ Ω_d')) := by
    rw [← Matrix.mulVec_neg, neg_sub]
  rw [hcross, two_smul]; abel

/-- Pointwise closed-loop attitude-tracking error ODE system (`\eqref{eqn:Attitude Tracking Error
Dynamics}`) on a time set `s` at `t`. -/
def HasAttitudeAdrcErrorOdeAt (J : Matrix (Fin 3) (Fin 3) ℝ) (p k_AD k_AP k_AI κ_A : ℝ)
    (L_A : Matrix (Fin 3) (Fin 3) ℝ) (K : Fin 3 → ℝ)
    (Q : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ω ψ_AI e_τ : ℝ → Fin 3 → ℝ)
    (ω' : Fin 3 → ℝ) (s : Set ℝ) (t : ℝ) : Prop :=
  let ψ_A := attTrackPsi p κ_A K (Q t) (ω t)
  let s_Q := morseGradVec K (Q t)
  let w_Q := morseGradDerivVec K (Q t) (ω t)
  Q t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
    HasDerivWithinAt Q (Q t * TauCeti.crossProductMatrix ℝ (ω t)) s t ∧
    HasDerivWithinAt ω ω' s t ∧
    J *ᵥ ω' =
      e_τ t - k_AD • (L_A *ᵥ (ψ_A + (dotProduct ψ_A ψ_A) ^ ((1 - p) / p) • ψ_A)) -
        k_AP • s_Q - k_AI • ψ_AI t - κ_A • (J *ᵥ w_Q) -
        κ_A • (J *ᵥ ((dotProduct s_Q s_Q) ^ ((1 - p) / p) •
          (reflectionPerturbMatrix3 s_Q ((p - 1) / p) *ᵥ w_Q))) ∧
    HasDerivWithinAt ψ_AI (attIntegralRhs L_A p (ψ_AI t) ψ_A) s t

theorem HasAttitudeAdrcErrorOdeAt_def (J : Matrix (Fin 3) (Fin 3) ℝ) (p k_AD k_AP k_AI κ_A : ℝ)
    (L_A : Matrix (Fin 3) (Fin 3) ℝ) (K : Fin 3 → ℝ)
    (Q : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ω ψ_AI e_τ : ℝ → Fin 3 → ℝ)
    (ω' : Fin 3 → ℝ) (s : Set ℝ) (t : ℝ) :
    HasAttitudeAdrcErrorOdeAt J p k_AD k_AP k_AI κ_A L_A K Q ω ψ_AI e_τ ω' s t ↔
      let ψ_A := attTrackPsi p κ_A K (Q t) (ω t)
      let s_Q := morseGradVec K (Q t)
      let w_Q := morseGradDerivVec K (Q t) (ω t)
      Q t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
        HasDerivWithinAt Q (Q t * TauCeti.crossProductMatrix ℝ (ω t)) s t ∧
        HasDerivWithinAt ω ω' s t ∧
        J *ᵥ ω' =
          e_τ t - k_AD • (L_A *ᵥ (ψ_A + (dotProduct ψ_A ψ_A) ^ ((1 - p) / p) • ψ_A)) -
            k_AP • s_Q - k_AI • ψ_AI t - κ_A • (J *ᵥ w_Q) -
            κ_A • (J *ᵥ ((dotProduct s_Q s_Q) ^ ((1 - p) / p) •
              (reflectionPerturbMatrix3 s_Q ((p - 1) / p) *ᵥ w_Q))) ∧
        HasDerivWithinAt ψ_AI (attIntegralRhs L_A p (ψ_AI t) ψ_A) s t := by rfl

/-- Simplified $\dot{\psi}_A$ equation `\eqref{eqn:dot psiA}` away from $s_K(Q) = 0$. -/
theorem hasDerivWithinAt_attTrackPsi_of_ne_zero {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {p k_AD k_AP k_AI κ_A : ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ} {K : Fin 3 → ℝ}
    {Q : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω ψ_AI e_τ : ℝ → Fin 3 → ℝ} {ω' : Fin 3 → ℝ}
    {s : Set ℝ} {t : ℝ}
    (hode : HasAttitudeAdrcErrorOdeAt J p k_AD k_AP k_AI κ_A L_A K Q ω ψ_AI e_τ ω' s t)
    (hs_ne : morseGradVec K (Q t) ≠ 0) :
    let ψ_A := attTrackPsi p κ_A K (Q t) (ω t)
    HasDerivWithinAt (fun τ => attTrackPsi p κ_A K (Q τ) (ω τ))
      (J⁻¹ *ᵥ (e_τ t - k_AD • (L_A *ᵥ (ψ_A + (dotProduct ψ_A ψ_A) ^ ((1 - p) / p) • ψ_A)) -
        k_AP • morseGradVec K (Q t) - k_AI • ψ_AI t)) s t := by
  rcases hode with ⟨_, hQ, hω, hdyn, _⟩
  have hg := hasDerivWithinAt_morseGradVec K hQ
  have hrpow := hasDerivWithinAt_dotProduct_rpow_neg_smul ((p - 1) / p) hg hs_ne
  rw [show -((p - 1) / p) = (1 - p) / p by ring] at hrpow
  refine ((hω.add ((hg.add hrpow).const_smul κ_A)).congr
    (fun τ _ => attTrackPsi_def p κ_A K (Q τ) (ω τ))
    (attTrackPsi_def p κ_A K (Q t) (ω t))).congr_deriv ?_
  have hmul := congrArg (J⁻¹ *ᵥ ·) hdyn
  rw [mulVec_inv_mulVec_of_posDef hJ, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_smul, mulVec_inv_mulVec_of_posDef hJ, mulVec_inv_mulVec_of_posDef hJ] at hmul
  rw [hmul, smul_add]; abel

/-- Attitude ADRC Morse–Lyapunov function (`\eqref{eqn:Attitude ADRC Lyapunov Function}`,
lines 1082–1083):
$V_A = V_a + \frac{1}{2} \psi_A^\top J \psi_A + k_{AP} \langle K, I - Q \rangle +
\frac{1}{2} k_{AI} \psi_{AI}^\top \psi_{AI}$. -/
noncomputable def attAdrcLyapunov (p k_a3 κ_a k_AP k_AI κ_A : ℝ) (K : Fin 3 → ℝ)
    (J : Matrix (Fin 3) (Fin 3) ℝ) (P_a : Matrix (Fin 2) (Fin 2) ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (ω ψ_AI : Fin 3 → ℝ)
    (E_R : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : Fin 3 → ℝ) : ℝ :=
  let ψ_A := attTrackPsi p κ_A K Q ω
  attEsoLyapunov p k_a3 κ_a K J P_a E_R e_Ω e_τ +
    (1 / 2) * dotProduct ψ_A (J *ᵥ ψ_A) + k_AP * morseFunction K Q +
    (1 / 2) * k_AI * dotProduct ψ_AI ψ_AI

theorem attAdrcLyapunov_def (p k_a3 κ_a k_AP k_AI κ_A : ℝ) (K : Fin 3 → ℝ)
    (J : Matrix (Fin 3) (Fin 3) ℝ) (P_a : Matrix (Fin 2) (Fin 2) ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (ω ψ_AI : Fin 3 → ℝ)
    (E_R : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : Fin 3 → ℝ) :
    attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K J P_a Q ω ψ_AI E_R e_Ω e_τ =
      let ψ_A := attTrackPsi p κ_A K Q ω
      attEsoLyapunov p k_a3 κ_a K J P_a E_R e_Ω e_τ +
        (1 / 2) * dotProduct ψ_A (J *ᵥ ψ_A) + k_AP * morseFunction K Q +
        (1 / 2) * k_AI * dotProduct ψ_AI ψ_AI := by rfl

@[simp] theorem attAdrcLyapunov_origin (p k_a3 κ_a k_AP k_AI κ_A : ℝ) (K : Fin 3 → ℝ)
    (J : Matrix (Fin 3) (Fin 3) ℝ) (P_a : Matrix (Fin 2) (Fin 2) ℝ) :
    attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K J P_a 1 0 0 1 0 0 = 0 := by
  simp [attAdrcLyapunov_def]

theorem continuous_attAdrcLyapunov {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2)
    (k_a3 κ_a k_AP k_AI κ_A : ℝ) (K : Fin 3 → ℝ)
    (J : Matrix (Fin 3) (Fin 3) ℝ) (P_a : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun z : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) ×
        Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K J P_a
        z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  let Z := Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) ×
    Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)
  have hc_eso : Continuous (fun z : Z =>
      attEsoLyapunov p k_a3 κ_a K J P_a z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) :=
    (continuous_attEsoLyapunov hp₁ hp₂ k_a3 κ_a K J P_a).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd : Continuous fun z : Z => z.2)))
  have hc_psi : Continuous (fun z : Z => attTrackPsi p κ_A K z.1 z.2.1) :=
    (continuous_attTrackPsi (by linarith) hp₂ κ_A K).comp
      (continuous_fst.prodMk (continuous_fst.comp (continuous_snd : Continuous fun z : Z => z.2)))
  have hc_Jquad : Continuous (fun w : Fin 3 → ℝ => dotProduct w (J *ᵥ w)) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hc_dot : Continuous (fun w : Fin 3 → ℝ => dotProduct w w) := by
    simp only [dotProduct]; fun_prop
  have hc_morse : Continuous (fun z : Z => morseFunction K z.1) :=
    (continuous_morseFunction K).comp continuous_fst
  have hc_ai : Continuous (fun z : Z => z.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd : Continuous fun z : Z => z.2))
  simp_rw [attAdrcLyapunov_def]
  exact ((hc_eso.add (continuous_const.mul (hc_Jquad.comp hc_psi))).add
    (continuous_const.mul hc_morse)).add (continuous_const.mul (hc_dot.comp hc_ai))

theorem attAdrcLyapunov_nonneg {p k_a3 κ_a k_AP k_AI κ_A : ℝ}
    (hp₁ : 1 < p) (hk_a3 : 0 < k_a3) (hk_AP : 0 ≤ k_AP) (hk_AI : 0 ≤ k_AI)
    {K : Fin 3 → ℝ} (hK : IsMorseWeightVec K)
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {P_a : Matrix (Fin 2) (Fin 2) ℝ} (hP_a : P_a.PosDef)
    {Q E_R : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hE_R : E_R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ω ψ_AI e_Ω e_τ : Fin 3 → ℝ) :
    0 ≤ attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K J P_a Q ω ψ_AI E_R e_Ω e_τ := by
  rw [attAdrcLyapunov_def]
  have hVa := attEsoLyapunov_nonneg (κ_a := κ_a) hp₁ hk_a3 hK J hP_a hE_R e_Ω e_τ
  have hmQ := morseFunction_nonneg_of_mem_SO3 (fun i => (hK.pos i).le) hQ
  have hψ_nn : 0 ≤ dotProduct (attTrackPsi p κ_A K Q ω) (J *ᵥ attTrackPsi p κ_A K Q ω) := by
    by_cases h0 : attTrackPsi p κ_A K Q ω = 0
    · simp [h0]
    · exact (dotProduct_pos_of_posDef hJ h0).le
  have hai_nn : 0 ≤ dotProduct ψ_AI ψ_AI := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  nlinarith

theorem attAdrcLyapunov_eq_zero_iff {p k_a3 κ_a k_AP k_AI κ_A : ℝ}
    (hp₁ : 1 < p) (hk_a3 : 0 < k_a3) (hk_AP : 0 < k_AP) (hk_AI : 0 < k_AI)
    {K : Fin 3 → ℝ} (hK : IsMorseWeightVec K)
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {P_a : Matrix (Fin 2) (Fin 2) ℝ} (hP_a : P_a.PosDef)
    {Q E_R : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hE_R : E_R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {ω ψ_AI e_Ω e_τ : Fin 3 → ℝ} :
    attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K J P_a Q ω ψ_AI E_R e_Ω e_τ = 0 ↔
      Q = 1 ∧ ω = 0 ∧ ψ_AI = 0 ∧ E_R = 1 ∧ e_Ω = 0 ∧ e_τ = 0 := by
  refine ⟨fun h0 => ?_, fun ⟨h1, h2, h3, h4, h5, h6⟩ => by
    subst h1 h2 h3 h4 h5 h6; exact attAdrcLyapunov_origin ..⟩
  rw [attAdrcLyapunov_def] at h0
  have hVa := attEsoLyapunov_nonneg (κ_a := κ_a) hp₁ hk_a3 hK J hP_a hE_R e_Ω e_τ
  have hmQ := morseFunction_nonneg_of_mem_SO3 (fun i => (hK.pos i).le) hQ
  have hψ_nn : 0 ≤ dotProduct (attTrackPsi p κ_A K Q ω) (J *ᵥ attTrackPsi p κ_A K Q ω) := by
    by_cases hne : attTrackPsi p κ_A K Q ω = 0
    · simp [hne]
    · exact (dotProduct_pos_of_posDef hJ hne).le
  have hai_nn : 0 ≤ dotProduct ψ_AI ψ_AI := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hVa0 : attEsoLyapunov p k_a3 κ_a K J P_a E_R e_Ω e_τ = 0 := by nlinarith
  have hmQ0 : morseFunction K Q = 0 := by nlinarith
  have hQ1 : Q = 1 := (morseFunction_eq_zero_iff_of_mem_SO3 hK.pos hQ).1 hmQ0
  have hai0 : ψ_AI = 0 := by
    by_contra hne
    have : 0 < dotProduct ψ_AI ψ_AI := dotProduct_self_pos_iff.2 hne
    nlinarith
  have hψ0 : attTrackPsi p κ_A K Q ω = 0 := by
    by_contra hne
    have : 0 < dotProduct (attTrackPsi p κ_A K Q ω) (J *ᵥ attTrackPsi p κ_A K Q ω) :=
      dotProduct_pos_of_posDef hJ hne
    nlinarith
  rw [hQ1, attTrackPsi_of_morseGradVec_eq_zero _ _ (morseGradVec_one_mat K)] at hψ0
  obtain ⟨hE1, heΩ, heτ⟩ :=
    (attEsoLyapunov_eq_zero_iff hp₁ hk_a3 hK hJ hP_a hE_R).1 hVa0
  exact ⟨hQ1, hψ0, hai0, hE1, heΩ, heτ⟩

/-- 16-point closed-loop rotational ADRC equilibrium set
$C \times \{0\}^2 \times C \times \{0\}^2$. -/
def attAdrcEquilibriumSet :
    Set (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) ×
      Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {z | z.1 ∈ morseCriticalSet ∧ z.2.1 = 0 ∧ z.2.2.1 = 0 ∧
    (z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2) ∈ attEsoEquilibriumSet}

theorem attAdrcEquilibriumSet_def :
    attAdrcEquilibriumSet =
      {z | z.1 ∈ morseCriticalSet ∧ z.2.1 = 0 ∧ z.2.2.1 = 0 ∧
        (z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2) ∈ attEsoEquilibriumSet} := by rfl

@[simp] theorem mem_attAdrcEquilibriumSet_iff
    {z : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) ×
      Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)} :
    z ∈ attAdrcEquilibriumSet ↔
      z.1 ∈ morseCriticalSet ∧ z.2.1 = 0 ∧ z.2.2.1 = 0 ∧
        z.2.2.2.1 ∈ morseCriticalSet ∧ z.2.2.2.2.1 = 0 ∧ z.2.2.2.2.2 = 0 := by
  simp [attAdrcEquilibriumSet_def]

private noncomputable def rotZErr (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

private theorem rotZErr_mem_SO3 (θ : ℝ) :
    rotZErr θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hsc := Real.cos_sq_add_sin_sq θ
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, by rw [Matrix.det_fin_three]; simp [rotZErr]; nlinarith [hsc]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZErr, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hsc]

private theorem hasDerivAt_rotZErr {θ : ℝ → ℝ} {θ' t : ℝ} (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s => rotZErr (θ s))
      (rotZErr (θ t) * TauCeti.crossProductMatrix ℝ (θ' • e3Vec)) t := by
  refine hasDerivAt_matrix_iff.2 fun i j => ?_
  fin_cases i <;> fin_cases j <;> dsimp [rotZErr]
  · exact ((Real.hasDerivAt_cos (θ t)).comp t hθ).congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, e3Vec_def])
  · exact ((Real.hasDerivAt_sin (θ t)).comp t hθ).neg.congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, e3Vec_def])
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, e3Vec_def])
  · exact ((Real.hasDerivAt_sin (θ t)).comp t hθ).congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, e3Vec_def])
  · exact ((Real.hasDerivAt_cos (θ t)).comp t hθ).congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, e3Vec_def])
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, e3Vec_def])
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, e3Vec_def])
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, e3Vec_def])
  · exact (hasDerivAt_const t (1 : ℝ)).congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, e3Vec_def])

/-- **Universal smooth-trajectory counterexample to verbatim line 1024 (`attControlTorquePaper`)**:
for any rotorcraft parameters `P` and valid Proposition 2/4 ADRC gains `hg`, hovering at
$R \equiv I$, $\Omega \equiv 0$, $\tau \equiv 0$, $\tau_D \equiv 0$, $\widehat{\tau}_D \equiv 0$
against the smooth reference $R^d(t) = \mathrm{rot}_z(t^2/2)$, $\Omega^d(t) = t \mathbf{e}_3$ with
integral state $\psi_{AI}(t) = -k_{AI}^{-1} J \mathbf{e}_3 + t \, \mathrm{attIntegralRhs}(\dots)$
satisfies `IsRotorcraftMotion`, `HasAttitudeEsoAt`, reference kinematics,
`τ 0 = attControlTorquePaper ...`, and `HasDerivAt ψ_AI ... 0`, yet leaves a nonzero residual
$-2 J \mathbf{e}_3 \ne 0$ against `\eqref{eqn:Attitude Tracking Error Dynamics}`. -/
theorem counterexample_attControlTorque_feedforward_sign {P : RotorcraftParams}
    {p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAttitudeAdrcGains P p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A) :
    ∃ (R_d R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (b v ν Ω_d Ω : ℝ → Fin 3 → ℝ)
      (f : ℝ → ℝ) (τ φ_D τ_D τHat_D ψ_AI : ℝ → Fin 3 → ℝ) (Ω_d'₀ Ω'₀ ω'₀ : Fin 3 → ℝ),
      IsRotorcraftMotion P R b v ν Ω f τ φ_D τ_D ∧
      (∀ t, τ_D t = 0 ∧ τHat_D t = 0) ∧
      (∀ t, HasAttitudeEsoAt P p k_a1 k_a2 k_a3 κ_a K R R Ω Ω τHat_D τ t) ∧
      (∀ t, R_d t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
        HasDerivAt R_d (R_d t * TauCeti.crossProductMatrix ℝ (Ω_d t)) t) ∧
      HasDerivAt Ω_d Ω_d'₀ 0 ∧ HasDerivAt Ω Ω'₀ 0 ∧
      τ 0 = attControlTorquePaper P p k_AD k_AP k_AI κ_A L_A K
        (attTrackingErr (R_d 0) (R 0)) (Ω 0)
        (angVelTrackingErr (R_d 0) (R 0) (Ω_d 0) (Ω 0)) (ψ_AI 0) Ω_d'₀ (Ω_d 0) (τHat_D 0) ∧
      HasDerivAt ψ_AI (attIntegralRhs L_A p (ψ_AI 0)
        (attTrackPsi p κ_A K (attTrackingErr (R_d 0) (R 0))
          (angVelTrackingErr (R_d 0) (R 0) (Ω_d 0) (Ω 0)))) 0 ∧
      HasDerivAt (fun s => angVelTrackingErr (R_d s) (R s) (Ω_d s) (Ω s)) ω'₀ 0 ∧
      P.inertia *ᵥ ω'₀ ≠
        torqueDistEsoErr (τ_D 0) (τHat_D 0) -
          k_AD • (L_A *ᵥ (attTrackPsi p κ_A K (attTrackingErr (R_d 0) (R 0))
            (angVelTrackingErr (R_d 0) (R 0) (Ω_d 0) (Ω 0)) +
            (dotProduct (attTrackPsi p κ_A K (attTrackingErr (R_d 0) (R 0))
                (angVelTrackingErr (R_d 0) (R 0) (Ω_d 0) (Ω 0)))
              (attTrackPsi p κ_A K (attTrackingErr (R_d 0) (R 0))
                (angVelTrackingErr (R_d 0) (R 0) (Ω_d 0) (Ω 0)))) ^ ((1 - p) / p) •
              attTrackPsi p κ_A K (attTrackingErr (R_d 0) (R 0))
                (angVelTrackingErr (R_d 0) (R 0) (Ω_d 0) (Ω 0)))) -
          k_AP • morseGradVec K (attTrackingErr (R_d 0) (R 0)) - k_AI • ψ_AI 0 -
          κ_A • (P.inertia *ᵥ
            morseGradDerivVec K (attTrackingErr (R_d 0) (R 0))
              (angVelTrackingErr (R_d 0) (R 0) (Ω_d 0) (Ω 0))) -
          κ_A • (P.inertia *ᵥ
            ((dotProduct (morseGradVec K (attTrackingErr (R_d 0) (R 0)))
                (morseGradVec K (attTrackingErr (R_d 0) (R 0)))) ^ ((1 - p) / p) •
              (reflectionPerturbMatrix3 (morseGradVec K (attTrackingErr (R_d 0) (R 0)))
                  ((p - 1) / p) *ᵥ
                morseGradDerivVec K (attTrackingErr (R_d 0) (R 0))
                  (angVelTrackingErr (R_d 0) (R 0) (Ω_d 0) (Ω 0))))) := by
  let R_d : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t => rotZErr (t ^ 2 / 2)
  let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ => 1
  let Ω_d : ℝ → Fin 3 → ℝ := fun t => t • e3Vec
  let z3 : ℝ → Fin 3 → ℝ := fun _ => 0
  let ψ_AI0 : Fin 3 → ℝ := -(k_AI⁻¹) • (P.inertia *ᵥ e3Vec)
  let ψ_AI'₀ : Fin 3 → ℝ := attIntegralRhs L_A p ψ_AI0 0
  let ψ_AI : ℝ → Fin 3 → ℝ := fun t => ψ_AI0 + t • ψ_AI'₀
  have hRd_deriv : ∀ t, HasDerivAt R_d (R_d t * TauCeti.crossProductMatrix ℝ (Ω_d t)) t :=
    fun t => by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      exact hasDerivAt_rotZErr hp
  have hR_deriv : ∀ t, HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (z3 t)) t := fun t => by
    have hcross0 : TauCeti.crossProductMatrix ℝ (0 : Fin 3 → ℝ) = 0 := map_zero _
    dsimp [z3]; rw [hcross0, Matrix.mul_zero]
    exact hasDerivAt_matrix_iff.2 fun _ _ => hasDerivAt_const t _
  have hΩd_deriv : ∀ t, HasDerivAt Ω_d e3Vec t := fun t => by
    simpa using (hasDerivAt_id t).smul_const e3Vec
  have hmotion : IsRotorcraftMotion P R z3 z3 z3 z3 (fun _ => P.mass * P.gravity) z3 z3 z3 :=
    fun t => by
      refine ⟨0, 0, ⟨⟨Submonoid.one_mem _, by simp [R, z3], hasDerivAt_const t 0, hR_deriv t⟩,
        hasDerivAt_const t 0, hasDerivAt_const t 0, by simp [R, z3], by simp [z3, crossProduct]⟩⟩
  have heso_all : ∀ t, HasAttitudeEsoAt P p k_a1 k_a2 k_a3 κ_a K R R z3 z3 z3 z3 t :=
    fun t => by
      have hE : attEsoErr (R t) (R t) = 1 := by simp [R, attEsoErr_def]
      have heΩ : angVelEsoErr (R t) (R t) (z3 t) (z3 t) = 0 := by simp [angVelEsoErr_def, z3]
      rw [HasAttitudeEsoAt_def]; refine ⟨Submonoid.one_mem _, hR_deriv t, ?_, ?_⟩
      · have hrhs : attEsoAngVelRhs P p k_a1 k_a3 κ_a K (R t) (R t)
            (z3 t) (z3 t) (z3 t) (z3 t) = 0 := by
          rw [attEsoAngVelRhs_def]; dsimp only
          rw [hE, heΩ, morseGradVec_one_mat, morseGradDerivVec_zero_right, attEsoPsi_one_zero,
            holderPhi1_zero]
          simp [z3, crossProduct]
        rw [hrhs]; exact hasDerivAt_const t _
      · rw [hE, heΩ, attEsoPsi_one_zero, holderPhi2_zero, smul_zero, Matrix.mulVec_zero]
        exact hasDerivAt_const t _
  have hQ0 : attTrackingErr (R_d 0) (R 0) = 1 := by
    rw [attTrackingErr_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R_d, R, rotZErr]
  have hω0 : angVelTrackingErr (R_d 0) (R 0) (Ω_d 0) (z3 0) = 0 := by
    simp [angVelTrackingErr_def, Ω_d, z3]
  have hψAI_0 : ψ_AI 0 = ψ_AI0 := by simp [ψ_AI]
  have hctrl0 : z3 0 = attControlTorquePaper P p k_AD k_AP k_AI κ_A L_A K
      (attTrackingErr (R_d 0) (R 0)) (z3 0)
      (angVelTrackingErr (R_d 0) (R 0) (Ω_d 0) (z3 0)) (ψ_AI 0) e3Vec (Ω_d 0) (z3 0) := by
    rw [attControlTorquePaper_def]; dsimp only
    rw [hQ0, hω0, morseGradVec_one_mat, morseGradDerivVec_zero_right, attTrackPsi_one_zero, hψAI_0]
    simp only [z3, Ω_d, zero_smul, Matrix.mulVec_zero, smul_zero, sub_zero,
      Matrix.transpose_one, Matrix.one_mulVec, map_zero]
    rw [show k_AI • ψ_AI0 = -(P.inertia *ᵥ e3Vec) by
      dsimp [ψ_AI0]
      rw [smul_smul, mul_neg, mul_inv_cancel₀ hg.k_AI_pos.ne', neg_one_smul]]
    simp
  have hψAI_deriv : HasDerivAt ψ_AI (attIntegralRhs L_A p (ψ_AI 0)
      (attTrackPsi p κ_A K (attTrackingErr (R_d 0) (R 0))
        (angVelTrackingErr (R_d 0) (R 0) (Ω_d 0) (z3 0)))) 0 := by
    rw [hQ0, hω0, attTrackPsi_one_zero, hψAI_0]
    exact (((hasDerivAt_const (0 : ℝ) ψ_AI0).add
      ((hasDerivAt_id (0 : ℝ)).smul_const ψ_AI'₀)).congr_deriv (by rw [zero_add, one_smul]))
  have hdyn0 : P.inertia *ᵥ (0 : Fin 3 → ℝ) =
      (P.inertia *ᵥ z3 0) ⨯₃ z3 0 + z3 0 + z3 0 := by
    simp [z3, crossProduct]
  have hres := attitude_adrc_error_dynamics_paper_residual (P := P) (p := p) (k_AD := k_AD)
    (k_AP := k_AP) (k_AI := k_AI) (κ_A := κ_A) (L_A := L_A) (K := K) (R_d := R_d) (R := R)
    (Ω_d := Ω_d) (Ω := z3) (τ := z3) (τ_D := z3) (τHat_D := z3) (ψ_AI := ψ_AI)
    (Ω_d' := e3Vec) (Ω' := 0) (t := 0) (rotZErr_mem_SO3 _) (Submonoid.one_mem _)
    (hRd_deriv 0) (hR_deriv 0) (hΩd_deriv 0) (hasDerivAt_const 0 0) hdyn0 hctrl0
  have hω_deriv := hasDerivAt_angVelTrackingErr (R_d := R_d) (R := R) (Ω_d := Ω_d) (Ω := z3)
    (rotZErr_mem_SO3 _) (Submonoid.one_mem _) (hRd_deriv 0) (hR_deriv 0)
    (hΩd_deriv 0) (hasDerivAt_const 0 0)
  refine ⟨R_d, R, z3, z3, z3, Ω_d, z3, fun _ => P.mass * P.gravity, z3, z3, z3, z3, ψ_AI,
    e3Vec, 0, 0 + TauCeti.crossProductMatrix ℝ (angVelTrackingErr (R_d 0) (R 0) (Ω_d 0) (z3 0)) *ᵥ
      ((attTrackingErr (R_d 0) (R 0))ᵀ *ᵥ Ω_d 0) -
      (attTrackingErr (R_d 0) (R 0))ᵀ *ᵥ e3Vec,
    hmotion, fun _ => ⟨rfl, rfl⟩, heso_all, fun t => ⟨rotZErr_mem_SO3 _, hRd_deriv t⟩,
    hΩd_deriv 0, hasDerivAt_const 0 0, hctrl0, hψAI_deriv, hω_deriv, fun hbad => ?_⟩
  dsimp only at hres
  rw [hbad] at hres
  have hdiff : (2 : ℝ) • (P.inertia *ᵥ (TauCeti.crossProductMatrix ℝ
        (angVelTrackingErr (R_d 0) (R 0) (Ω_d 0) (z3 0)) *ᵥ
        ((attTrackingErr (R_d 0) (R 0))ᵀ *ᵥ Ω_d 0) -
        (attTrackingErr (R_d 0) (R 0))ᵀ *ᵥ e3Vec)) = 0 := by
    linear_combination -hres
  rw [hQ0, hω0] at hdiff
  have he3_ne : e3Vec ≠ 0 := by intro h; have := congrFun h 2; simp [e3Vec_def] at this
  have hpos := dotProduct_pos_of_posDef hg.inertia_posDef he3_ne
  have hJe3 : P.inertia *ᵥ e3Vec = 0 := by simpa [Ω_d, Matrix.mulVec_neg] using hdiff
  rw [hJe3, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

end AttitudeAdrcDynamics

end Papers.arxiv_2306_08090
