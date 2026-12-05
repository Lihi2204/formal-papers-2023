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

public import Papers.arxiv_2306_08090.HolderDifferentiator

/-!
# Differentiator Disturbance and Measurement-Noise Robustness (Corollaries 1–2 and Remark 3)

Under standard Lean axioms, this module formalizes the disturbance and measurement-noise
robustness of the HC-FFTSD from Corollaries 1–2 and Remarks 2–3 of `arXiv:2306.08090v1`.

## Main declarations
* `diffLyapunov_deriv_matched_le_four`, `diffLyapunov_deriv_matched_le_five`,
  `holder_differentiator_matched_pfts`, `holder_differentiator_matched_pfts_boundary`:
  matched-disturbance ($\delta_1 = 0$, Remark 2) derivative bounds and PFTS.
* `counterexample_unmatched_perturbation_ineq`, `holder_differentiator_weighted_pfts`,
  `holder_differentiator_collar_pfts`: smooth $\mathbb{R}^3$ counterexample and PFTS repairs.
* `holderPhi1NoiseDiff`, `holderPhi2NoiseDiff`, `noisy_differentiator_eq_perturbed`,
  `euclidNorm_holderPhi1NoiseDiff_le`, `euclidNorm_holderPhi2NoiseDiff_le`,
  `holder_differentiator_noise_weighted_pfts`, `holder_differentiator_noise_collar_pfts`,
  `strictMonoOn_diffNoiseResidualEta`: Corollary 2 noise bounds/PFTS and Remark 3 monotonicity.

## Source correspondence
* `IEEE_TCST_FFTSESO.tex`, lines 420–486 and 885–895.

## Formalization Notes
* Equations `\eqref{eqn:Lyapunov Derivative 4}`–`\eqref{eqn:Lyapunov Derivative 5}` omit
  $\phi_1'(e_1)$ on $\delta_1$ (`counterexample_unmatched_perturbation_ineq`); exact bounds hold
  for $\delta_1 = 0$ and under Jacobian-weighted or collar $\|e_1(t)\| \ge r_0 > 0$ bounds.
-/

public section
open Set Filter Topology Real Matrix
namespace Papers.arxiv_2306_08090
section DisturbanceRobustness
variable {n : ℕ} {p k₁ k₂ k₃ t₀ r₀ δBar δEff θ₀ : ℝ} {Pstar Qstar : Matrix (Fin 2) (Fin 2) ℝ}

/-- Real Hermitian symmetry of `lyapunovSol2 k₁ k₂ Qstar`. -/
theorem isHermitian_lyapunovSol2 (k₁ k₂ : ℝ) (Qstar : Matrix (Fin 2) (Fin 2) ℝ) :
    (lyapunovSol2 k₁ k₂ Qstar).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (isSymm_lyapunovSol2 k₁ k₂ Qstar)

/-- Net linear decay rate $\gamma_1 - \lambda_{\max}(\mathcal{P}^*)/\lambda_{\min}(\mathcal{P}^*)$
in equation `\eqref{eqn:Lyapunov Derivative 5}`. -/
noncomputable def diffExcessGamma1 (k₃ : ℝ) (hP : Pstar.IsHermitian) (hQ : Qstar.IsHermitian) :
    ℝ := diffGamma1 k₃ hP hQ - hP.maxEigenvalue / hP.minEigenvalue
/-- Definitional unfolding of `diffExcessGamma1`. -/
theorem diffExcessGamma1_def (k₃ : ℝ) (hP : Pstar.IsHermitian) (hQ : Qstar.IsHermitian) :
    diffExcessGamma1 k₃ hP hQ =
      diffGamma1 k₃ hP hQ - hP.maxEigenvalue / hP.minEigenvalue := by rfl

/-- Jacobian-weighted Lyapunov derivative bound (repaired `\eqref{eqn:Lyapunov Derivative 4}`). -/
theorem diffLyapunov_deriv_weighted_le_four [NeZero n] (hp₁ : 1 < p) (hk₃ : 0 < k₃)
    (hP : Pstar.PosDef) (hQ : Qstar.PosDef) {e₁ : Fin n → ℝ} (he₁ : e₁ ≠ 0) (e₂ δ₁ δ₂ : Fin n → ℝ)
    (hδ : euclidNorm (Sum.elim (holderPhi1Jacobian p k₃ e₁ *ᵥ δ₁) δ₂) ≤ δEff) :
    -dotProduct (diffZeta p k₃ e₁ e₂)
        ((augmentMatrix2 n Qstar * diffDiagJacobian p k₃ e₁) *ᵥ diffZeta p k₃ e₁ e₂) +
      2 * dotProduct (diffZeta p k₃ e₁ e₂)
        (augmentMatrix2 n Pstar *ᵥ Sum.elim (holderPhi1Jacobian p k₃ e₁ *ᵥ δ₁) δ₂) ≤
      -diffGamma1 k₃ hP.isHermitian hQ.isHermitian * diffLyapunov p k₃ Pstar e₁ e₂ -
        diffGamma2 p hP.isHermitian hQ.isHermitian * diffLyapunov p k₃ Pstar e₁ e₂ ^ (1 / p) +
        2 * hP.isHermitian.maxEigenvalue * δEff * euclidNorm (diffZeta p k₃ e₁ e₂) := by
  have hdiss := neg_dotProduct_mul_diffDiagJacobian_le hp₁ hk₃ hP hQ he₁ e₂
  have hP_aug := posDef_augmentMatrix2 n hP
  have hcs := (le_abs_self _).trans (abs_dotProduct_mulVec_le_maxEigenvalue hP_aug
    (diffZeta p k₃ e₁ e₂) (Sum.elim (holderPhi1Jacobian p k₃ e₁ *ᵥ δ₁) δ₂))
  rw [show hP_aug.isHermitian.maxEigenvalue = hP.isHermitian.maxEigenvalue from
    maxEigenvalue_augmentMatrix2 n hP.isHermitian] at hcs
  have hPmax := lt_of_lt_of_le hP.minEigenvalue_pos hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hnn := mul_nonneg hPmax.le (euclidNorm_nonneg (diffZeta p k₃ e₁ e₂))
  linarith [mul_le_mul_of_nonneg_left hδ hnn]

/-- Jacobian-weighted PFTS dissipation bound (repaired `\eqref{eqn:Lyapunov Derivative 5}`). -/
theorem diffLyapunov_deriv_weighted_le_five [NeZero n] (hp₁ : 1 < p) (hk₃ : 0 < k₃)
    (hP : Pstar.PosDef) (hQ : Qstar.PosDef) {e₁ : Fin n → ℝ} (he₁ : e₁ ≠ 0) (e₂ δ₁ δ₂ : Fin n → ℝ)
    (hδ : euclidNorm (Sum.elim (holderPhi1Jacobian p k₃ e₁ *ᵥ δ₁) δ₂) ≤ δEff) :
    -dotProduct (diffZeta p k₃ e₁ e₂)
        ((augmentMatrix2 n Qstar * diffDiagJacobian p k₃ e₁) *ᵥ diffZeta p k₃ e₁ e₂) +
      2 * dotProduct (diffZeta p k₃ e₁ e₂)
        (augmentMatrix2 n Pstar *ᵥ Sum.elim (holderPhi1Jacobian p k₃ e₁ *ᵥ δ₁) δ₂) ≤
      -diffExcessGamma1 k₃ hP.isHermitian hQ.isHermitian * diffLyapunov p k₃ Pstar e₁ e₂ -
        diffGamma2 p hP.isHermitian hQ.isHermitian * diffLyapunov p k₃ Pstar e₁ e₂ ^ (1 / p) +
        hP.isHermitian.maxEigenvalue * δEff ^ 2 := by
  have h4 := diffLyapunov_deriv_weighted_le_four hp₁ hk₃ hP hQ he₁ e₂ δ₁ δ₂ hδ
  let ζ := diffZeta p k₃ e₁ e₂; let V := diffLyapunov p k₃ Pstar e₁ e₂
  have hPmax := lt_of_lt_of_le hP.minEigenvalue_pos hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hy : 2 * δEff * euclidNorm ζ ≤ euclidNorm ζ ^ 2 + δEff ^ 2 := by
    nlinarith [sq_nonneg (euclidNorm ζ - δEff)]
  have hζ : euclidNorm ζ ^ 2 ≤ V / hP.isHermitian.minEigenvalue := by
    rw [le_div_iff₀ hP.minEigenvalue_pos, mul_comm]
    exact (diffLyapunov_bounds p k₃ hP.isHermitian e₁ e₂).1
  have hmul := mul_le_mul_of_nonneg_left (hy.trans (add_le_add_left hζ _)) hPmax.le
  rw [diffExcessGamma1_def]
  linarith [hmul, show hP.isHermitian.maxEigenvalue * (V / hP.isHermitian.minEigenvalue +
      δEff ^ 2) = (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) * V +
      hP.isHermitian.maxEigenvalue * δEff ^ 2 by ring]

private theorem euclidNorm_matched_perturbation_eq (p k₃ : ℝ) (e₁ δ₂ : Fin n → ℝ) :
    euclidNorm (Sum.elim (holderPhi1Jacobian p k₃ e₁ *ᵥ (0 : Fin n → ℝ)) δ₂) = euclidNorm δ₂ := by
  have hsq : euclidNorm (Sum.elim (holderPhi1Jacobian p k₃ e₁ *ᵥ (0 : Fin n → ℝ)) δ₂) ^ 2 =
      euclidNorm δ₂ ^ 2 := by
    rw [Matrix.mulVec_zero, euclidNorm_sum_elim_sq, euclidNorm_zero, zero_pow two_ne_zero,
      zero_add]
  nlinarith [euclidNorm_nonneg (Sum.elim (holderPhi1Jacobian p k₃ e₁ *ᵥ (0 : Fin n → ℝ)) δ₂),
    euclidNorm_nonneg δ₂]

/-- **Matched-disturbance equation `\eqref{eqn:Lyapunov Derivative 4}`** ($\delta_1 = 0$). -/
theorem diffLyapunov_deriv_matched_le_four [NeZero n] (hp₁ : 1 < p) (hk₃ : 0 < k₃)
    (hP : Pstar.PosDef) (hQ : Qstar.PosDef)
    (hLyap : (companionMatrix2 k₁ k₂)ᵀ * Pstar + Pstar * companionMatrix2 k₁ k₂ = -Qstar)
    {e₁ e₂ : ℝ → Fin n → ℝ} {δ₂ : Fin n → ℝ} {s : Set ℝ} {t : ℝ} (he₁_ne : e₁ t ≠ 0)
    (hδ₂ : euclidNorm δ₂ ≤ δBar)
    (he₁ : HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t) s t)
    (he₂ : HasDerivWithinAt e₂ (-k₂ • holderPhi2 p k₃ (e₁ t) + δ₂) s t) :
    ∃ v' : ℝ, HasDerivWithinAt (fun τ => diffLyapunov p k₃ Pstar (e₁ τ) (e₂ τ)) v' s t ∧
      v' ≤ -diffGamma1 k₃ hP.isHermitian hQ.isHermitian * diffLyapunov p k₃ Pstar (e₁ t) (e₂ t) -
        diffGamma2 p hP.isHermitian hQ.isHermitian *
          diffLyapunov p k₃ Pstar (e₁ t) (e₂ t) ^ (1 / p) +
        2 * hP.isHermitian.maxEigenvalue * δBar * euclidNorm (diffZeta p k₃ (e₁ t) (e₂ t)) :=
  ⟨_, hasDerivWithinAt_diffLyapunov_perturbed_of_ne_zero (δ₁ := 0) (δ₂ := δ₂) hp₁
      (Matrix.isHermitian_iff_isSymm.1 hP.isHermitian) hLyap he₁_ne (by simpa using he₁) he₂,
    diffLyapunov_deriv_weighted_le_four hp₁ hk₃ hP hQ he₁_ne (e₂ t) 0 δ₂
      (by rwa [euclidNorm_matched_perturbation_eq])⟩

/-- **Matched-disturbance equation `\eqref{eqn:Lyapunov Derivative 5}`** ($\delta_1 = 0$). -/
theorem diffLyapunov_deriv_matched_le_five [NeZero n] (hp₁ : 1 < p) (hk₃ : 0 < k₃)
    (hP : Pstar.PosDef) (hQ : Qstar.PosDef)
    (hLyap : (companionMatrix2 k₁ k₂)ᵀ * Pstar + Pstar * companionMatrix2 k₁ k₂ = -Qstar)
    {e₁ e₂ : ℝ → Fin n → ℝ} {δ₂ : Fin n → ℝ} {s : Set ℝ} {t : ℝ} (he₁_ne : e₁ t ≠ 0)
    (hδ₂ : euclidNorm δ₂ ≤ δBar)
    (he₁ : HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t) s t)
    (he₂ : HasDerivWithinAt e₂ (-k₂ • holderPhi2 p k₃ (e₁ t) + δ₂) s t) :
    ∃ v' : ℝ, HasDerivWithinAt (fun τ => diffLyapunov p k₃ Pstar (e₁ τ) (e₂ τ)) v' s t ∧
      v' ≤ -diffExcessGamma1 k₃ hP.isHermitian hQ.isHermitian *
          diffLyapunov p k₃ Pstar (e₁ t) (e₂ t) -
        diffGamma2 p hP.isHermitian hQ.isHermitian *
          diffLyapunov p k₃ Pstar (e₁ t) (e₂ t) ^ (1 / p) +
        hP.isHermitian.maxEigenvalue * δBar ^ 2 :=
  ⟨_, hasDerivWithinAt_diffLyapunov_perturbed_of_ne_zero (δ₁ := 0) (δ₂ := δ₂) hp₁
      (Matrix.isHermitian_iff_isSymm.1 hP.isHermitian) hLyap he₁_ne (by simpa using he₁) he₂,
    diffLyapunov_deriv_weighted_le_five hp₁ hk₃ hP hQ he₁_ne (e₂ t) 0 δ₂
      (by rwa [euclidNorm_matched_perturbation_eq])⟩

private theorem countable_singular_set_perturbed_diffLyapunov {e₁ e₂ δ₁ : ℝ → Fin n → ℝ}
    (hδ₁_zero : ∀ t ≥ t₀, e₁ t = 0 → δ₁ t = 0)
    (he₁ : ∀ t ≥ t₀,
      HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t + δ₁ t) (Ici t) t) :
    {t : ℝ | t₀ ≤ t ∧ e₁ t = 0 ∧ e₂ t ≠ 0}.Countable := by
  refine countable_of_forall_right_isolated fun t ⟨ht₀, he₁0, he₂_ne⟩ => ?_
  obtain ⟨δ, hδ, hne⟩ := exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero he₁0
    (by simpa [he₁0, hδ₁_zero t ht₀ he₁0] using he₁ t ht₀) he₂_ne
  exact ⟨δ, hδ, Set.disjoint_left.2 fun u hu ⟨_, hu0, _⟩ => hne u hu hu0⟩

private theorem exists_hasDerivWithinAt_diffLyapunov_weighted_off_singular [NeZero n]
    (hp₁ : 1 < p) (hp₂ : p < 2) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hQ : Qstar.PosDef)
    {e₁ e₂ δ₁ δ₂ : ℝ → Fin n → ℝ} (hδ_eff : ∀ t ≥ t₀, e₁ t ≠ 0 →
      euclidNorm (Sum.elim (holderPhi1Jacobian p k₃ (e₁ t) *ᵥ δ₁ t) (δ₂ t)) ≤ δEff)
    (he₁ : ∀ t ≥ t₀,
      HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t + δ₁ t) (Ici t) t)
    (he₂ : ∀ t ≥ t₀, HasDerivWithinAt e₂ (-k₂ • holderPhi2 p k₃ (e₁ t) + δ₂ t) (Ici t) t) :
    ∃ v' : ℝ → ℝ, ∀ t ≥ t₀, t ∉ {s : ℝ | t₀ ≤ s ∧ e₁ s = 0 ∧ e₂ s ≠ 0} →
      HasDerivWithinAt (fun τ => diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ τ) (e₂ τ))
        (v' t) (Ici t) t ∧
      v' t ≤ -diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian *
          diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ t) (e₂ t) -
        diffGamma2 p (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian *
          diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ t) (e₂ t) ^ (1 / p) +
        (isHermitian_lyapunovSol2 k₁ k₂ Qstar).maxEigenvalue * δEff ^ 2 := by
  let Pstar := lyapunovSol2 k₁ k₂ Qstar; let hP := posDef_lyapunovSol2 hk₁ hk₂ hQ
  have hLyap : (companionMatrix2 k₁ k₂)ᵀ * Pstar + Pstar * companionMatrix2 k₁ k₂ = -Qstar :=
    (lyapunovEq2_iff_eq_lyapunovSol2 hk₁.ne' hk₂.ne'
      (Matrix.isHermitian_iff_isSymm.1 hQ.isHermitian) (isSymm_lyapunovSol2 k₁ k₂ Qstar)).2 rfl
  refine ⟨fun t => if e₁ t = 0 then 0 else -dotProduct (diffZeta p k₃ (e₁ t) (e₂ t))
      ((augmentMatrix2 n Qstar * diffDiagJacobian p k₃ (e₁ t)) *ᵥ diffZeta p k₃ (e₁ t) (e₂ t)) +
      2 * dotProduct (diffZeta p k₃ (e₁ t) (e₂ t))
        (augmentMatrix2 n Pstar *ᵥ Sum.elim (holderPhi1Jacobian p k₃ (e₁ t) *ᵥ δ₁ t) (δ₂ t)),
    fun t ht htS => ?_⟩
  by_cases he₁0 : e₁ t = 0
  · have he₂0 : e₂ t = 0 := by by_contra hne; exact htS ⟨ht, he₁0, hne⟩
    have hPmax :=
      lt_of_lt_of_le hP.minEigenvalue_pos hP.isHermitian.minEigenvalue_le_maxEigenvalue
    simp only [he₁0, ↓reduceIte]
    refine ⟨hasDerivWithinAt_diffLyapunov_zero_of_eq_zero hp₁ hp₂ k₃ hP he₁0 he₂0
      (he₁ t ht) (he₂ t ht), ?_⟩
    rw [he₂0, diffLyapunov_zero, Real.zero_rpow (one_div_ne_zero (by linarith))]
    nlinarith [sq_nonneg δEff]
  · simp only [he₁0, ↓reduceIte]
    exact ⟨hasDerivWithinAt_diffLyapunov_perturbed_of_ne_zero hp₁
        (Matrix.isHermitian_iff_isSymm.1 hP.isHermitian) hLyap he₁0 (he₁ t ht) (he₂ t ht),
      diffLyapunov_deriv_weighted_le_five hp₁ hk₃ hP hQ he₁0 (e₂ t) (δ₁ t) (δ₂ t)
        (hδ_eff t ht he₁0)⟩

/-- **Sharp Repaired Corollary 1** (strict gain case `0 < diffExcessGamma1`). -/
theorem holder_differentiator_weighted_pfts [NeZero n] (hp₁ : 1 < p) (hp₂ : p < 2)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hQ : Qstar.PosDef) (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1)
    (hγ₁ : 0 < diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
    {e₁ e₂ δ₁ δ₂ : ℝ → Fin n → ℝ} (he₁_cont : ContinuousOn e₁ (Ici t₀))
    (he₂_cont : ContinuousOn e₂ (Ici t₀)) (hδ₁_zero : ∀ t ≥ t₀, e₁ t = 0 → δ₁ t = 0)
    (hδ_eff : ∀ t ≥ t₀, e₁ t ≠ 0 →
      euclidNorm (Sum.elim (holderPhi1Jacobian p k₃ (e₁ t) *ᵥ δ₁ t) (δ₂ t)) ≤ δEff)
    (he₁_ode : ∀ t ≥ t₀,
      HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t + δ₁ t) (Ici t) t)
    (he₂_ode : ∀ t ≥ t₀, HasDerivWithinAt e₂ (-k₂ • holderPhi2 p k₃ (e₁ t) + δ₂ t) (Ici t) t) :
    ∃ T ∈ Icc t₀ (pftsSettlingTimeBound t₀
        (diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ t₀) (e₂ t₀))
        (diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
        (diffGamma2 p (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian) (1 / p) θ₀),
      ∀ t ≥ T, diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ t) (e₂ t) ≤ pftsResidualBound
        (diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
        (diffGamma2 p (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian) (1 / p)
        ((isHermitian_lyapunovSol2 k₁ k₂ Qstar).maxEigenvalue * δEff ^ 2) θ₀ := by
  let hP := posDef_lyapunovSol2 hk₁ hk₂ hQ
  obtain ⟨v', hv'⟩ := exists_hasDerivWithinAt_diffLyapunov_weighted_off_singular hp₁ hp₂ hk₁ hk₂
    hk₃ hQ hδ_eff he₁_ode he₂_ode
  have hPmax := lt_of_lt_of_le hP.minEigenvalue_pos hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hposDef := isPosDefOn_diffLyapunov (n := n) hp₁ hk₃ hP
  obtain ⟨T, hT_mem, hT_res⟩ := scalar_pfts_of_hasDerivWithinAt_off_countable
    (countable_singular_set_perturbed_diffLyapunov hδ₁_zero he₁_ode)
    hγ₁ (diffGamma2_pos hp₁ hP hQ) (div_pos zero_lt_one (by linarith))
    ((div_lt_one (by linarith)).2 hp₁) (mul_nonneg hPmax.le (sq_nonneg δEff)) hθ₀ hθ₁
    (hposDef.continuousOn.comp (he₁_cont.prodMk he₂_cont) fun _ _ => mem_univ _)
    (fun t _ => hposDef.nonneg (z := (e₁ t, e₂ t)) (mem_univ _))
    (fun t ht _ htS => (hv' t ht htS).1) (fun t ht _ htS => (hv' t ht htS).2)
  exact ⟨T, hT_mem, hT_res⟩

/-- **Matched-disturbance Corollary 1** ($\delta_1 = 0$, $\|\delta_2\| \le \bar{\delta}$). -/
theorem holder_differentiator_matched_pfts [NeZero n] (hp₁ : 1 < p) (hp₂ : p < 2)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hQ : Qstar.PosDef) (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1)
    (hγ₁ : 0 < diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
    {e₁ e₂ δ₂ : ℝ → Fin n → ℝ} (he₁_cont : ContinuousOn e₁ (Ici t₀))
    (he₂_cont : ContinuousOn e₂ (Ici t₀)) (hδ₂_bdd : ∀ t ≥ t₀, euclidNorm (δ₂ t) ≤ δBar)
    (he₁_ode : ∀ t ≥ t₀, HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t) (Ici t) t)
    (he₂_ode : ∀ t ≥ t₀, HasDerivWithinAt e₂ (-k₂ • holderPhi2 p k₃ (e₁ t) + δ₂ t) (Ici t) t) :
    ∃ T ∈ Icc t₀ (pftsSettlingTimeBound t₀
        (diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ t₀) (e₂ t₀))
        (diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
        (diffGamma2 p (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian) (1 / p) θ₀),
      ∀ t ≥ T, diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ t) (e₂ t) ≤ pftsResidualBound
        (diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
        (diffGamma2 p (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian) (1 / p)
        ((isHermitian_lyapunovSol2 k₁ k₂ Qstar).maxEigenvalue * δBar ^ 2) θ₀ :=
  holder_differentiator_weighted_pfts (δ₁ := fun _ => 0) hp₁ hp₂ hk₁ hk₂ hk₃ hQ
    hθ₀ hθ₁ hγ₁ he₁_cont he₂_cont (fun _ _ _ => rfl)
    (fun t ht _ => by rw [euclidNorm_matched_perturbation_eq]; exact hδ₂_bdd t ht)
    (fun t ht => by simpa using he₁_ode t ht) he₂_ode

/-- **Matched-disturbance Corollary 1** (boundary-inclusive gain `0 ≤ diffExcessGamma1`). -/
theorem holder_differentiator_matched_pfts_boundary [NeZero n] (hp₁ : 1 < p) (hp₂ : p < 2)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hQ : Qstar.PosDef) (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1)
    (hγ₁ : 0 ≤ diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
    {e₁ e₂ δ₂ : ℝ → Fin n → ℝ} (he₁_cont : ContinuousOn e₁ (Ici t₀))
    (he₂_cont : ContinuousOn e₂ (Ici t₀)) (hδ₂_bdd : ∀ t ≥ t₀, euclidNorm (δ₂ t) ≤ δBar)
    (he₁_ode : ∀ t ≥ t₀, HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t) (Ici t) t)
    (he₂_ode : ∀ t ≥ t₀, HasDerivWithinAt e₂ (-k₂ • holderPhi2 p k₃ (e₁ t) + δ₂ t) (Ici t) t) :
    ∃ T ∈ Icc t₀ (t₀ + ftsSettlingTimeBound
        (diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ t₀) (e₂ t₀))
        (θ₀ * diffGamma2 p (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian) (1 / p)),
      ∀ t ≥ T, diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ t) (e₂ t) ≤
        (((isHermitian_lyapunovSol2 k₁ k₂ Qstar).maxEigenvalue * δBar ^ 2) /
          ((1 - θ₀) *
            diffGamma2 p (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)) ^ p := by
  let Pstar := lyapunovSol2 k₁ k₂ Qstar; let hP := posDef_lyapunovSol2 hk₁ hk₂ hQ
  obtain ⟨v', hv'⟩ := exists_hasDerivWithinAt_diffLyapunov_weighted_off_singular
    (δ₁ := fun _ => 0) hp₁ hp₂ hk₁ hk₂ hk₃ hQ
    (fun t ht _ => by rw [euclidNorm_matched_perturbation_eq]; exact hδ₂_bdd t ht)
    (fun t ht => by simpa using he₁_ode t ht) he₂_ode
  have hlam₂ := diffGamma2_pos hp₁ hP hQ
  have hden_pos := mul_pos (sub_pos.2 hθ₁) hlam₂
  have hbase_nn := div_nonneg (mul_nonneg (lt_of_lt_of_le hP.minEigenvalue_pos
    hP.isHermitian.minEigenvalue_le_maxEigenvalue).le (sq_nonneg δBar)) hden_pos.le
  have hR_nn := Real.rpow_nonneg hbase_nn p
  have hposDef := isPosDefOn_diffLyapunov (n := n) hp₁ hk₃ hP
  have hv_cont : ContinuousOn (fun τ => diffLyapunov p k₃ Pstar (e₁ τ) (e₂ τ)) (Ici t₀) :=
    hposDef.continuousOn.comp (he₁_cont.prodMk he₂_cont) fun _ _ => mem_univ _
  have hv_nn : ∀ t ≥ t₀, 0 ≤ diffLyapunov p k₃ Pstar (e₁ t) (e₂ t) :=
    fun t _ => hposDef.nonneg (z := (e₁ t, e₂ t)) (mem_univ _)
  obtain ⟨T, hT_mem, hT_res⟩ := scalar_fts_sublevel_of_hasDerivWithinAt_off_countable
    (countable_singular_set_diffLyapunov he₁_ode) hR_nn (mul_pos hθ₀ hlam₂)
    ((div_lt_one (by linarith)).2 hp₁) hv_cont hv_nn (fun t ht _ htS => (hv' t ht htS).1)
    (fun t ht hVt htS => by
      have hr := Real.rpow_lt_rpow hR_nn hVt (div_pos zero_lt_one (by linarith : 0 < p))
      rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one,
        div_lt_iff₀ hden_pos, mul_comm] at hr
      linarith [(hv' t ht htS).2, mul_nonneg hγ₁ (hv_nn t ht)])
  exact ⟨T, hT_mem, hT_res⟩

/-- Collar Jacobian amplification factor $\max(k_3 + (r_0^2)^{\frac{1-p}{3p-2}}, 1)$. -/
noncomputable def diffCollarAmplification (p k₃ r₀ : ℝ) : ℝ :=
  max (k₃ + (r₀ ^ 2) ^ ((1 - p) / (3 * p - 2))) 1
/-- Definitional unfolding of `diffCollarAmplification`. -/
theorem diffCollarAmplification_def (p k₃ r₀ : ℝ) :
    diffCollarAmplification p k₃ r₀ = max (k₃ + (r₀ ^ 2) ^ ((1 - p) / (3 * p - 2))) 1 := by rfl

private theorem euclidNorm_weighted_perturbation_le_collar [NeZero n] (hp₁ : 1 < p) (hk₃ : 0 < k₃)
    (hr₀ : 0 < r₀) {e₁ δ₁ δ₂ : Fin n → ℝ} (he₁_collar : r₀ ≤ euclidNorm e₁)
    (hδ : euclidNorm (Sum.elim δ₁ δ₂) ≤ δBar) :
    euclidNorm (Sum.elim (holderPhi1Jacobian p k₃ e₁ *ᵥ δ₁) δ₂) ≤
      diffCollarAmplification p k₃ r₀ * δBar := by
  have he₁_ne : e₁ ≠ 0 := fun h0 => by rw [h0, euclidNorm_zero] at he₁_collar; linarith
  let Φ := holderPhi1Jacobian p k₃ e₁; have hΦ_pd := posDef_holderPhi1Jacobian hp₁ hk₃ e₁
  have hΦ_mul : euclidNorm (Φ *ᵥ δ₁) ≤ hΦ_pd.isHermitian.maxEigenvalue * euclidNorm δ₁ := by
    have hsq := (le_abs_self _).trans (abs_dotProduct_mulVec_le_maxEigenvalue hΦ_pd (Φ *ᵥ δ₁) δ₁)
    rw [← euclidNorm_sq] at hsq
    rcases (euclidNorm_nonneg (Φ *ᵥ δ₁)).eq_or_lt with h0 | _
    · rw [← h0]; exact mul_nonneg (lt_of_lt_of_le hΦ_pd.minEigenvalue_pos
        hΦ_pd.isHermitian.minEigenvalue_le_maxEigenvalue).le (euclidNorm_nonneg δ₁)
    · nlinarith
  have hr_sq : r₀ ^ 2 ≤ dotProduct e₁ e₁ :=
    euclidNorm_sq e₁ ▸ pow_le_pow_left₀ hr₀.le he₁_collar 2
  have hr₀_sq : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀
  have hrpow_le : (dotProduct e₁ e₁) ^ ((1 - p) / (3 * p - 2)) ≤
      (r₀ ^ 2) ^ ((1 - p) / (3 * p - 2)) := by
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hr₀_sq ((p - 1) / (3 * p - 2)))
      (Real.rpow_le_rpow hr₀_sq.le hr_sq (div_nonneg (by linarith) (by linarith)))
    rwa [← Real.rpow_neg (hr₀_sq.trans_le hr_sq).le, ← Real.rpow_neg hr₀_sq.le,
      show -((p - 1) / (3 * p - 2)) = (1 - p) / (3 * p - 2) by ring] at hinv
  let M := diffCollarAmplification p k₃ r₀
  have h1 : euclidNorm (Φ *ᵥ δ₁) ≤ M * euclidNorm δ₁ :=
    hΦ_mul.trans (mul_le_mul_of_nonneg_right ((maxEigenvalue_holderPhi1Jacobian_le hp₁
      he₁_ne).trans ((add_le_add_right hrpow_le k₃).trans (le_max_left _ _)))
      (euclidNorm_nonneg δ₁))
  have h2 : euclidNorm δ₂ ≤ M * euclidNorm δ₂ :=
    le_mul_of_one_le_left (euclidNorm_nonneg δ₂) (le_max_right _ _)
  have hsq_le : euclidNorm (Sum.elim (Φ *ᵥ δ₁) δ₂) ^ 2 ≤ (M * δBar) ^ 2 := by
    have hs := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (euclidNorm_nonneg _) hδ 2) (sq_nonneg M)
    rw [euclidNorm_sum_elim_sq] at hs ⊢
    nlinarith [pow_le_pow_left₀ (euclidNorm_nonneg _) h1 2,
      pow_le_pow_left₀ (euclidNorm_nonneg _) h2 2]
  exact (abs_le_of_sq_le_sq' hsq_le
    (mul_nonneg (zero_le_one.trans (le_max_right _ _)) ((euclidNorm_nonneg _).trans hδ))).2

/-- **Collar-domain Corollary 1**: PFTS on any collar $\|e_1(t)\| \ge r_0 > 0$. -/
theorem holder_differentiator_collar_pfts [NeZero n] (hp₁ : 1 < p) (hp₂ : p < 2)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hQ : Qstar.PosDef) (hr₀ : 0 < r₀)
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1)
    (hγ₁ : 0 < diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
    {e₁ e₂ δ₁ δ₂ : ℝ → Fin n → ℝ} (he₁_cont : ContinuousOn e₁ (Ici t₀))
    (he₂_cont : ContinuousOn e₂ (Ici t₀)) (he₁_collar : ∀ t ≥ t₀, r₀ ≤ euclidNorm (e₁ t))
    (hδ_bdd : ∀ t ≥ t₀, euclidNorm (Sum.elim (δ₁ t) (δ₂ t)) ≤ δBar)
    (he₁_ode : ∀ t ≥ t₀,
      HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t) + e₂ t + δ₁ t) (Ici t) t)
    (he₂_ode : ∀ t ≥ t₀, HasDerivWithinAt e₂ (-k₂ • holderPhi2 p k₃ (e₁ t) + δ₂ t) (Ici t) t) :
    ∃ T ∈ Icc t₀ (pftsSettlingTimeBound t₀
        (diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ t₀) (e₂ t₀))
        (diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
        (diffGamma2 p (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian) (1 / p) θ₀),
      ∀ t ≥ T, diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ t) (e₂ t) ≤ pftsResidualBound
        (diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
        (diffGamma2 p (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian) (1 / p)
        ((isHermitian_lyapunovSol2 k₁ k₂ Qstar).maxEigenvalue *
          (diffCollarAmplification p k₃ r₀ * δBar) ^ 2) θ₀ :=
  holder_differentiator_weighted_pfts hp₁ hp₂ hk₁ hk₂ hk₃ hQ hθ₀ hθ₁ hγ₁ he₁_cont he₂_cont
    (fun t ht he₁0 => by have hc := he₁_collar t ht; rw [he₁0, euclidNorm_zero] at hc; linarith)
    (fun t ht _ => euclidNorm_weighted_perturbation_le_collar hp₁ hk₃ hr₀
      (he₁_collar t ht) (hδ_bdd t ht))
    he₁_ode he₂_ode

/-- Positive definiteness of the $2 \times 2$ identity matrix $I_2$. -/
theorem posDef_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
  posDef_of_rayleigh_pos Matrix.isHermitian_one zero_lt_one fun v => by simp

private theorem benchmark_lyapunovSol2_eigen_bounds :
    posDef_one_fin2.isHermitian.minEigenvalue = 1 ∧
      (1 / 4 : ℝ) ≤ (isHermitian_lyapunovSol2 2 1 1).minEigenvalue ∧
      (isHermitian_lyapunovSol2 2 1 1).maxEigenvalue ≤ 2 ∧
      72 ≤ diffExcessGamma1 160 (isHermitian_lyapunovSol2 2 1 1) posDef_one_fin2.isHermitian := by
  let hQ := posDef_one_fin2; let hP := isHermitian_lyapunovSol2 2 1 1
  have hQmin : hQ.isHermitian.minEigenvalue = 1 :=
    minEigenvalue_eq_of_rayleigh hQ.isHermitian (fun v => by simp) ⟨![1, 0],
      fun h => by have := congrFun h 0; norm_num at this, by simp [dotProduct, Fin.sum_univ_two]⟩
  have hquad : ∀ v : Fin 2 → ℝ, dotProduct v (lyapunovSol2 2 1 1 *ᵥ v) =
      (1 / 2 : ℝ) * v 0 ^ 2 - v 0 * v 1 + (3 / 2 : ℝ) * v 1 ^ 2 := fun v => by
    simp only [lyapunovSol2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]; ring
  have hPmin : (1 / 4 : ℝ) ≤ hP.minEigenvalue := le_minEigenvalue_of_rayleigh hP fun v => by
    rw [hquad v]; simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * v 0 - v 1), sq_nonneg (v 1)]
  have hPmax : hP.maxEigenvalue ≤ 2 := maxEigenvalue_le_of_rayleigh hP fun v => by
    rw [hquad v]; simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0 + (1 / 2 : ℝ) * v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  have hPmin_pos : 0 < hP.minEigenvalue := by linarith
  have hdiv := one_div_le_one_div_of_le
    (lt_of_lt_of_le hPmin_pos hP.minEigenvalue_le_maxEigenvalue) hPmax
  have hrat : hP.maxEigenvalue / hP.minEigenvalue ≤ 8 := by rw [div_le_iff₀ hPmin_pos]; linarith
  exact ⟨hQmin, hPmin, hPmax, by rw [diffExcessGamma1_def, diffGamma1_def, hQmin]; linarith⟩

/-- **Smooth $\mathbb{R}^3$ counterexample to `\eqref{eqn:Lyapunov Derivative 4}`–
`\eqref{eqn:Lyapunov Derivative 5}` for unmatched $\delta_1 \ne 0$**: constant solution with
$e_1(0) \ne 0$ and $\dot{V}(0) = 0$ where both claimed right-hand sides are strictly negative. -/
theorem counterexample_unmatched_perturbation_ineq :
    ∃ (e₁ e₂ : ℝ → Fin 3 → ℝ) (δ₁ δ₂ : Fin 3 → ℝ),
      e₁ 0 ≠ 0 ∧ euclidNorm (Sum.elim δ₁ δ₂) ≤ 1 ∧
      0 < diffExcessGamma1 160 (isHermitian_lyapunovSol2 2 1 1) posDef_one_fin2.isHermitian ∧
      (∀ t : ℝ, HasDerivAt e₁ (-(2 : ℝ) • holderPhi1 (6 / 5) 160 (e₁ t) + e₂ t + δ₁) t) ∧
      (∀ t : ℝ, HasDerivAt e₂ (-(1 : ℝ) • holderPhi2 (6 / 5) 160 (e₁ t) + δ₂) t) ∧
      HasDerivAt (fun τ => diffLyapunov (6 / 5) 160 (lyapunovSol2 2 1 1) (e₁ τ) (e₂ τ)) 0 0 ∧
      -diffGamma1 160 (isHermitian_lyapunovSol2 2 1 1) posDef_one_fin2.isHermitian *
          diffLyapunov (6 / 5) 160 (lyapunovSol2 2 1 1) (e₁ 0) (e₂ 0) -
        diffGamma2 (6 / 5) (isHermitian_lyapunovSol2 2 1 1) posDef_one_fin2.isHermitian *
          diffLyapunov (6 / 5) 160 (lyapunovSol2 2 1 1) (e₁ 0) (e₂ 0) ^ (1 / (6 / 5 : ℝ)) +
        2 * (isHermitian_lyapunovSol2 2 1 1).maxEigenvalue * 1 *
          euclidNorm (diffZeta (6 / 5) 160 (e₁ 0) (e₂ 0)) < 0 ∧
      -diffExcessGamma1 160 (isHermitian_lyapunovSol2 2 1 1) posDef_one_fin2.isHermitian *
          diffLyapunov (6 / 5) 160 (lyapunovSol2 2 1 1) (e₁ 0) (e₂ 0) -
        diffGamma2 (6 / 5) (isHermitian_lyapunovSol2 2 1 1) posDef_one_fin2.isHermitian *
          diffLyapunov (6 / 5) 160 (lyapunovSol2 2 1 1) (e₁ 0) (e₂ 0) ^ (1 / (6 / 5 : ℝ)) +
        (isHermitian_lyapunovSol2 2 1 1).maxEigenvalue * 1 ^ 2 < 0 := by
  let hQ := posDef_one_fin2; let hP := posDef_lyapunovSol2 (k₁ := 2) (k₂ := 1)
    (by norm_num) (by norm_num) hQ
  have hp₁ : (1 : ℝ) < 6 / 5 := by norm_num
  have hp₂ : (6 / 5 : ℝ) < 2 := by norm_num
  obtain ⟨hQmin, hPmin, hPmax, hexcess_ge⟩ := benchmark_lyapunovSol2_eigen_bounds
  have hγ₁_ge : 80 ≤ diffGamma1 160 hP.isHermitian hQ.isHermitian := by
    rw [diffGamma1_def, hQmin]
    linarith [one_div_le_one_div_of_le
      (lt_of_lt_of_le (by linarith) hP.isHermitian.minEigenvalue_le_maxEigenvalue) hPmax]
  let u₀ : Fin 3 → ℝ := ![1, 0, 0]
  have hu₀_norm : euclidNorm u₀ = 1 := by
    rw [euclidNorm_eq_sqrt_dotProduct]; simp [u₀, dotProduct, Fin.sum_univ_three]
  have hc_enorm : Continuous (euclidNorm : (Fin 3 → ℝ) → ℝ) := by
    rw [funext euclidNorm_eq_sqrt_dotProduct]; simp only [dotProduct]; fun_prop
  have hev₁ : ∀ᶠ ε in 𝓝 (0 : ℝ), 2 * euclidNorm (holderPhi1 (6 / 5) 160 (ε • u₀)) < 1 / 4 :=
    (continuous_const.mul (hc_enorm.comp ((continuous_holderPhi1 hp₁ 160).comp
      (continuous_id.smul continuous_const)))).tendsto 0
      (Iio_mem_nhds (by simp [holderPhi1_zero]))
  have hev₂ : ∀ᶠ ε in 𝓝 (0 : ℝ), euclidNorm (holderPhi2 (6 / 5) 160 (ε • u₀)) < 1 / 2 :=
    (hc_enorm.comp ((continuous_holderPhi2 hp₁ hp₂ 160).comp
      (continuous_id.smul continuous_const))).tendsto 0 (Iio_mem_nhds (by simp [holderPhi2_zero]))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.1 (hev₁.and hev₂)
  let ε : ℝ := r / 2; have hε_pos : 0 < ε := half_pos hr_pos
  obtain ⟨hphi1_lt, hphi2_lt⟩ := hr_ball (y := ε)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith)
  let e₁_star : Fin 3 → ℝ := ε • u₀; let δ₁ : Fin 3 → ℝ := (3 / 4 : ℝ) • u₀
  let δ₂ : Fin 3 → ℝ := (1 : ℝ) • holderPhi2 (6 / 5) 160 e₁_star
  let e₂_star : Fin 3 → ℝ := (2 : ℝ) • holderPhi1 (6 / 5) 160 e₁_star - δ₁
  have htri := euclidNorm_add_le ((2 : ℝ) • holderPhi1 (6 / 5) 160 e₁_star) (-e₂_star)
  rw [euclidNorm_neg, show (2 : ℝ) • holderPhi1 (6 / 5) 160 e₁_star + -e₂_star = δ₁ by
    ext i; simp [e₂_star], euclidNorm_smul, hu₀_norm, euclidNorm_smul,
    abs_of_pos (by norm_num), abs_of_pos (by norm_num)] at htri
  have he₂_ge : (1 / 2 : ℝ) ≤ euclidNorm e₂_star := by norm_num at htri; linarith
  let z := euclidNorm (diffZeta (6 / 5) 160 e₁_star e₂_star)
  have hz_sq : (1 / 4 : ℝ) ≤ z ^ 2 := by
    dsimp [z]; rw [diffZeta_def, euclidNorm_sum_elim_sq]; nlinarith [
      sq_nonneg (euclidNorm (holderPhi1 (6 / 5) 160 e₁_star)),
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) he₂_ge 2]
  let V := diffLyapunov (6 / 5) 160 (lyapunovSol2 2 1 1) e₁_star e₂_star
  have hV_ge_z := le_trans (mul_le_mul_of_nonneg_right hPmin (sq_nonneg z))
    (diffLyapunov_bounds (6 / 5) 160 hP.isHermitian e₁_star e₂_star).1
  have hγ₂_nn : 0 ≤ diffGamma2 (6 / 5) hP.isHermitian hQ.isHermitian * V ^ (1 / (6 / 5 : ℝ)) :=
    mul_nonneg (diffGamma2_pos hp₁ hP hQ).le (Real.rpow_nonneg (by nlinarith) _)
  refine ⟨fun _ => e₁_star, fun _ => e₂_star, δ₁, δ₂, ?_, ?_, by linarith, ?_, ?_,
    hasDerivAt_const 0 V, ?_, ?_⟩
  · intro h0; have hc := congrFun h0 0
    simp only [e₁_star, u₀, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one,
      Pi.zero_apply] at hc; exact hε_pos.ne' hc
  · have hδ₂_norm : euclidNorm δ₂ < 1 / 2 := by simpa [δ₂, one_smul] using hphi2_lt
    have hsq : euclidNorm (Sum.elim δ₁ δ₂) ^ 2 ≤ 1 ^ 2 := by
      rw [euclidNorm_sum_elim_sq, show euclidNorm δ₁ = 3 / 4 by
        rw [euclidNorm_smul, hu₀_norm, mul_one]; norm_num]
      linarith [pow_le_pow_left₀ (euclidNorm_nonneg δ₂) hδ₂_norm.le 2]
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  · intro t; refine (hasDerivAt_const t e₁_star).congr_deriv (by
      ext i; simp only [e₂_star, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply]; ring)
  · intro t; refine (hasDerivAt_const t e₂_star).congr_deriv (by
      ext i; simp only [δ₂, Pi.add_apply, Pi.smul_apply, Pi.zero_apply]; ring)
  · have hγ₁_V := mul_le_mul hγ₁_ge hV_ge_z (by positivity) (by linarith)
    nlinarith [euclidNorm_nonneg (diffZeta (6 / 5) 160 e₁_star e₂_star), sq_nonneg (z - 1 / 2)]
  · linarith [mul_le_mul hexcess_ge (show (1 / 16 : ℝ) ≤ V by nlinarith)
      (by norm_num) (by linarith)]
end DisturbanceRobustness

section NoiseRobustness
variable {n : ℕ} {p k₁ k₂ k₃ t₀ r₀ μBar δEff θ₀ : ℝ} {Pstar Qstar : Matrix (Fin 2) (Fin 2) ℝ}

/-- First noise-difference vector $\phi_1^*(e_1, \mu) = -\phi_1(e_1 + \mu) + \phi_1(e_1)$. -/
noncomputable def holderPhi1NoiseDiff (p k₃ : ℝ) (e₁ μ : Fin n → ℝ) : Fin n → ℝ :=
  -holderPhi1 p k₃ (e₁ + μ) + holderPhi1 p k₃ e₁
/-- Second noise-difference vector $\phi_2^*(e_1, \mu) = -\phi_2(e_1 + \mu) + \phi_2(e_1)$. -/
noncomputable def holderPhi2NoiseDiff (p k₃ : ℝ) (e₁ μ : Fin n → ℝ) : Fin n → ℝ :=
  -holderPhi2 p k₃ (e₁ + μ) + holderPhi2 p k₃ e₁
/-- Definitional unfolding of `holderPhi1NoiseDiff`. -/
theorem holderPhi1NoiseDiff_def (p k₃ : ℝ) (e₁ μ : Fin n → ℝ) :
    holderPhi1NoiseDiff p k₃ e₁ μ = -holderPhi1 p k₃ (e₁ + μ) + holderPhi1 p k₃ e₁ := by rfl
/-- Definitional unfolding of `holderPhi2NoiseDiff`. -/
theorem holderPhi2NoiseDiff_def (p k₃ : ℝ) (e₁ μ : Fin n → ℝ) :
    holderPhi2NoiseDiff p k₃ e₁ μ = -holderPhi2 p k₃ (e₁ + μ) + holderPhi2 p k₃ e₁ := by rfl
/-- `holderPhi1NoiseDiff` vanishes at zero noise `μ = 0`. -/
@[simp] theorem holderPhi1NoiseDiff_zero_right (p k₃ : ℝ) (e₁ : Fin n → ℝ) :
    holderPhi1NoiseDiff p k₃ e₁ 0 = 0 := by simp [holderPhi1NoiseDiff]
/-- `holderPhi2NoiseDiff` vanishes at zero noise `μ = 0`. -/
@[simp] theorem holderPhi2NoiseDiff_zero_right (p k₃ : ℝ) (e₁ : Fin n → ℝ) :
    holderPhi2NoiseDiff p k₃ e₁ 0 = 0 := by simp [holderPhi2NoiseDiff]

/-- ODE equivalence between `\eqref{eqn:Differentiator Noise 1}` and perturbed form. -/
theorem noisy_differentiator_eq_perturbed (p k₁ k₂ k₃ : ℝ) (e₁ e₂ μ : Fin n → ℝ) :
    -k₁ • holderPhi1 p k₃ (e₁ + μ) + e₂ =
        -k₁ • holderPhi1 p k₃ e₁ + e₂ + k₁ • holderPhi1NoiseDiff p k₃ e₁ μ ∧
      -k₂ • holderPhi2 p k₃ (e₁ + μ) =
        -k₂ • holderPhi2 p k₃ e₁ + k₂ • holderPhi2NoiseDiff p k₃ e₁ μ := by
  constructor <;> (ext i; simp only [holderPhi1NoiseDiff_def, holderPhi2NoiseDiff_def,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-- Paper upper bound on $\|\phi_1^*(e_1, \mu)\|$ for $\|\mu\| \le \bar{\mu}$ (line 479). -/
noncomputable def holderPhi1NoiseBound (p k₃ μBar : ℝ) : ℝ :=
  k₃ * μBar + 2 ^ (2 * (p - 1) / (3 * p - 2)) * μBar ^ (1 - 2 * (p - 1) / (3 * p - 2))
/-- Paper upper bound on $\|\phi_2^*(e_1, \mu)\|$ for $\|\mu\| \le \bar{\mu}$ (lines 480–482). -/
noncomputable def holderPhi2NoiseBound (p k₃ μBar : ℝ) : ℝ :=
  k₃ ^ 2 * μBar + (2 * k₃ * (2 * p - 1) / (3 * p - 2)) * 2 ^ (2 * (p - 1) / (3 * p - 2)) *
      μBar ^ (1 - 2 * (p - 1) / (3 * p - 2)) +
    (p / (3 * p - 2)) * 2 ^ (4 * (p - 1) / (3 * p - 2)) * μBar ^ (1 - 4 * (p - 1) / (3 * p - 2))
/-- Definitional unfolding of `holderPhi1NoiseBound`. -/
theorem holderPhi1NoiseBound_def (p k₃ μBar : ℝ) :
    holderPhi1NoiseBound p k₃ μBar = k₃ * μBar +
      2 ^ (2 * (p - 1) / (3 * p - 2)) * μBar ^ (1 - 2 * (p - 1) / (3 * p - 2)) := by rfl
/-- Definitional unfolding of `holderPhi2NoiseBound`. -/
theorem holderPhi2NoiseBound_def (p k₃ μBar : ℝ) :
    holderPhi2NoiseBound p k₃ μBar =
      k₃ ^ 2 * μBar + (2 * k₃ * (2 * p - 1) / (3 * p - 2)) * 2 ^ (2 * (p - 1) / (3 * p - 2)) *
          μBar ^ (1 - 2 * (p - 1) / (3 * p - 2)) +
        (p / (3 * p - 2)) * 2 ^ (4 * (p - 1) / (3 * p - 2)) *
          μBar ^ (1 - 4 * (p - 1) / (3 * p - 2)) := by rfl

private theorem euclidNorm_rpow_diff_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (e₁ μ : Fin n → ℝ) (hμ : euclidNorm μ ≤ μBar) :
    euclidNorm ((dotProduct e₁ e₁) ^ (-α) • e₁ -
        (dotProduct (e₁ + μ) (e₁ + μ)) ^ (-α) • (e₁ + μ)) ≤
      2 ^ (2 * α) * μBar ^ (1 - 2 * α) := by
  have htoLp : ∀ y : Fin n → ℝ, WithLp.toLp 2 ((dotProduct y y) ^ (-α) • y) =
      ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ (-2 * α) • WithLp.toLp 2 y := fun y => by
    by_cases hy : y = 0
    · subst hy; simp
    · rw [WithLp.toLp_smul]; congr 1
      rw [← euclidNorm_sq, euclidNorm_def, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (norm_nonneg _)]; ring_nf
  rw [euclidNorm_def, WithLp.toLp_sub, htoLp e₁, htoLp (e₁ + μ), WithLp.toLp_add,
    ← noiseDiffVec_def]
  exact (norm_noiseDiffVec_le hα₀ hα₁ (WithLp.toLp 2 μ) (WithLp.toLp 2 e₁)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (by rwa [← euclidNorm_def]) (by linarith)) (by positivity))

/-- **Uniform global noise-difference bound for $\phi_1^*$** (Corollary 2, line 479). -/
theorem euclidNorm_holderPhi1NoiseDiff_le (hp₁ : 1 < p) (hk₃ : 0 ≤ k₃)
    (e₁ μ : Fin n → ℝ) (hμ : euclidNorm μ ≤ μBar) :
    euclidNorm (holderPhi1NoiseDiff p k₃ e₁ μ) ≤ holderPhi1NoiseBound p k₃ μBar := by
  let α₁ : ℝ := (p - 1) / (3 * p - 2)
  have hα₁_lt : α₁ < 1 / 2 := by
    dsimp [α₁]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  let d₁ := (dotProduct e₁ e₁) ^ (-α₁) • e₁ - (dotProduct (e₁ + μ) (e₁ + μ)) ^ (-α₁) • (e₁ + μ)
  have hsplit : holderPhi1NoiseDiff p k₃ e₁ μ = -(k₃ • μ) + d₁ := by
    ext i; simp only [holderPhi1NoiseDiff_def, holderPhi1_def, d₁,
      show (1 - p) / (3 * p - 2) = -α₁ by dsimp [α₁]; ring,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsplit, holderPhi1NoiseBound_def]
  have h1 : euclidNorm (-(k₃ • μ)) ≤ k₃ * μBar := by
    rw [euclidNorm_neg, euclidNorm_smul, abs_of_nonneg hk₃]
    exact mul_le_mul_of_nonneg_left hμ hk₃
  have h2 := euclidNorm_rpow_diff_le (div_pos (by linarith) (by linarith)) hα₁_lt e₁ μ hμ
  rw [show 2 * α₁ = 2 * (p - 1) / (3 * p - 2) by dsimp [α₁]; ring] at h2
  exact (euclidNorm_add_le _ _).trans (add_le_add h1 h2)

/-- **Uniform global noise-difference bound for $\phi_2^*$** (Corollary 2, lines 480–482). -/
theorem euclidNorm_holderPhi2NoiseDiff_le (hp₁ : 1 < p) (hp₂ : p < 2) (hk₃ : 0 ≤ k₃)
    (e₁ μ : Fin n → ℝ) (hμ : euclidNorm μ ≤ μBar) :
    euclidNorm (holderPhi2NoiseDiff p k₃ e₁ μ) ≤ holderPhi2NoiseBound p k₃ μBar := by
  have hden : 0 < 3 * p - 2 := by linarith
  let α₁ : ℝ := (p - 1) / (3 * p - 2); let α₂ : ℝ := 2 * (p - 1) / (3 * p - 2)
  have hα₁_lt : α₁ < 1 / 2 := by dsimp [α₁]; rw [div_lt_div_iff₀ hden (by norm_num)]; linarith
  have hα₂_lt : α₂ < 1 / 2 := by dsimp [α₂]; rw [div_lt_div_iff₀ hden (by norm_num)]; linarith
  let c₁ : ℝ := 2 * k₃ * (2 * p - 1) / (3 * p - 2); let c₂ : ℝ := p / (3 * p - 2)
  have hc₁_nn : 0 ≤ c₁ :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hk₃) (by linarith)) hden.le
  have hc₂_nn : 0 ≤ c₂ := div_nonneg (by linarith) hden.le
  let d₁ := (dotProduct e₁ e₁) ^ (-α₁) • e₁ - (dotProduct (e₁ + μ) (e₁ + μ)) ^ (-α₁) • (e₁ + μ)
  let d₂ := (dotProduct e₁ e₁) ^ (-α₂) • e₁ - (dotProduct (e₁ + μ) (e₁ + μ)) ^ (-α₂) • (e₁ + μ)
  have hsplit : holderPhi2NoiseDiff p k₃ e₁ μ = -((k₃ ^ 2) • μ) + c₁ • d₁ + c₂ • d₂ := by
    ext i; simp only [holderPhi2NoiseDiff_def, holderPhi2_def, d₁, d₂, c₁, c₂,
      show (1 - p) / (3 * p - 2) = -α₁ by dsimp [α₁]; ring,
      show (2 * (1 - p)) / (3 * p - 2) = -α₂ by dsimp [α₂]; ring,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsplit, holderPhi2NoiseBound_def]
  have h0 : euclidNorm (-((k₃ ^ 2) • μ)) ≤ k₃ ^ 2 * μBar := by
    rw [euclidNorm_neg, euclidNorm_smul, abs_of_nonneg (sq_nonneg k₃)]
    exact mul_le_mul_of_nonneg_left hμ (sq_nonneg k₃)
  have h1 := mul_le_mul_of_nonneg_left
    (euclidNorm_rpow_diff_le (div_pos (by linarith) hden) hα₁_lt e₁ μ hμ) hc₁_nn
  have h2 := mul_le_mul_of_nonneg_left
    (euclidNorm_rpow_diff_le (div_pos (by linarith) hden) hα₂_lt e₁ μ hμ) hc₂_nn
  rw [show 2 * α₁ = 2 * (p - 1) / (3 * p - 2) by dsimp [α₁]; ring] at h1
  rw [show 2 * α₂ = 4 * (p - 1) / (3 * p - 2) by dsimp [α₂]; ring] at h2
  have ht := (euclidNorm_add_le (-((k₃ ^ 2) • μ) + c₁ • d₁) (c₂ • d₂)).trans
    (add_le_add_left (euclidNorm_add_le _ _) _)
  rw [euclidNorm_smul, abs_of_nonneg hc₁_nn, euclidNorm_smul, abs_of_nonneg hc₂_nn] at ht
  dsimp [c₁, c₂] at ht h1 h2; linarith

/-- Squared Euclidean norm bound $(k_1 B_1(\bar{\mu}))^2 + (k_2 B_2(\bar{\mu}))^2$. -/
noncomputable def diffNoisePerturbSq (p k₁ k₂ k₃ μBar : ℝ) : ℝ :=
  (k₁ * holderPhi1NoiseBound p k₃ μBar) ^ 2 + (k₂ * holderPhi2NoiseBound p k₃ μBar) ^ 2
/-- Definitional unfolding of `diffNoisePerturbSq`. -/
theorem diffNoisePerturbSq_def (p k₁ k₂ k₃ μBar : ℝ) :
    diffNoisePerturbSq p k₁ k₂ k₃ μBar =
      (k₁ * holderPhi1NoiseBound p k₃ μBar) ^ 2 + (k₂ * holderPhi2NoiseBound p k₃ μBar) ^ 2 := by
  rfl
/-- PFTS residual parameter $\eta(\bar{\mu})$ from Remark 3. -/
noncomputable def diffNoiseResidualEta (p k₁ k₂ k₃ : ℝ) (hP : Pstar.IsHermitian) (μBar : ℝ) : ℝ :=
  hP.maxEigenvalue * diffNoisePerturbSq p k₁ k₂ k₃ μBar
/-- Definitional unfolding of `diffNoiseResidualEta`. -/
theorem diffNoiseResidualEta_def (p k₁ k₂ k₃ : ℝ) (hP : Pstar.IsHermitian) (μBar : ℝ) :
    diffNoiseResidualEta p k₁ k₂ k₃ hP μBar =
      hP.maxEigenvalue * diffNoisePerturbSq p k₁ k₂ k₃ μBar := by rfl

/-- **Corollary 2 (`\label{cor:FTS Differentiator Noise Robustness}`, weighted form)**. -/
theorem holder_differentiator_noise_weighted_pfts [NeZero n] (hp₁ : 1 < p) (hp₂ : p < 2)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hQ : Qstar.PosDef) (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1)
    (hγ₁ : 0 < diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
    {e₁ e₂ μ : ℝ → Fin n → ℝ} (he₁_cont : ContinuousOn e₁ (Ici t₀))
    (he₂_cont : ContinuousOn e₂ (Ici t₀)) (hμ_zero : ∀ t ≥ t₀, e₁ t = 0 → μ t = 0)
    (hμ_eff : ∀ t ≥ t₀, e₁ t ≠ 0 → euclidNorm (Sum.elim (holderPhi1Jacobian p k₃ (e₁ t) *ᵥ
      (k₁ • holderPhi1NoiseDiff p k₃ (e₁ t) (μ t)))
      (k₂ • holderPhi2NoiseDiff p k₃ (e₁ t) (μ t))) ≤ δEff)
    (he₁_ode : ∀ t ≥ t₀,
      HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t + μ t) + e₂ t) (Ici t) t)
    (he₂_ode : ∀ t ≥ t₀, HasDerivWithinAt e₂ (-k₂ • holderPhi2 p k₃ (e₁ t + μ t)) (Ici t) t) :
    ∃ T ∈ Icc t₀ (pftsSettlingTimeBound t₀
        (diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ t₀) (e₂ t₀))
        (diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
        (diffGamma2 p (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian) (1 / p) θ₀),
      ∀ t ≥ T, diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ t) (e₂ t) ≤ pftsResidualBound
        (diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
        (diffGamma2 p (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian) (1 / p)
        ((isHermitian_lyapunovSol2 k₁ k₂ Qstar).maxEigenvalue * δEff ^ 2) θ₀ :=
  holder_differentiator_weighted_pfts hp₁ hp₂ hk₁ hk₂ hk₃ hQ hθ₀ hθ₁ hγ₁ he₁_cont he₂_cont
    (fun t ht he₁0 => by simp [hμ_zero t ht he₁0]) hμ_eff
    (fun t ht => (noisy_differentiator_eq_perturbed p k₁ k₂ k₃ (e₁ t) (e₂ t) (μ t)).1 ▸
      he₁_ode t ht)
    (fun t ht => (noisy_differentiator_eq_perturbed p k₁ k₂ k₃ (e₁ t) (e₂ t) (μ t)).2 ▸
      he₂_ode t ht)

/-- **Corollary 2 (`\label{cor:FTS Differentiator Noise Robustness}`, collar form)**. -/
theorem holder_differentiator_noise_collar_pfts [NeZero n] (hp₁ : 1 < p) (hp₂ : p < 2)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hQ : Qstar.PosDef) (hr₀ : 0 < r₀)
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1)
    (hγ₁ : 0 < diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
    {e₁ e₂ μ : ℝ → Fin n → ℝ} (he₁_cont : ContinuousOn e₁ (Ici t₀))
    (he₂_cont : ContinuousOn e₂ (Ici t₀)) (he₁_collar : ∀ t ≥ t₀, r₀ ≤ euclidNorm (e₁ t))
    (hμ_bdd : ∀ t ≥ t₀, euclidNorm (μ t) ≤ μBar)
    (he₁_ode : ∀ t ≥ t₀,
      HasDerivWithinAt e₁ (-k₁ • holderPhi1 p k₃ (e₁ t + μ t) + e₂ t) (Ici t) t)
    (he₂_ode : ∀ t ≥ t₀, HasDerivWithinAt e₂ (-k₂ • holderPhi2 p k₃ (e₁ t + μ t)) (Ici t) t) :
    ∃ T ∈ Icc t₀ (pftsSettlingTimeBound t₀
        (diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ t₀) (e₂ t₀))
        (diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
        (diffGamma2 p (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian) (1 / p) θ₀),
      ∀ t ≥ T, diffLyapunov p k₃ (lyapunovSol2 k₁ k₂ Qstar) (e₁ t) (e₂ t) ≤ pftsResidualBound
        (diffExcessGamma1 k₃ (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian)
        (diffGamma2 p (isHermitian_lyapunovSol2 k₁ k₂ Qstar) hQ.isHermitian) (1 / p)
        ((isHermitian_lyapunovSol2 k₁ k₂ Qstar).maxEigenvalue * (diffCollarAmplification p k₃ r₀ *
          Real.sqrt (diffNoisePerturbSq p k₁ k₂ k₃ μBar)) ^ 2) θ₀ := by
  refine holder_differentiator_collar_pfts hp₁ hp₂ hk₁ hk₂ hk₃ hQ hr₀ hθ₀ hθ₁ hγ₁
    he₁_cont he₂_cont he₁_collar (fun t ht => ?_)
    (fun t ht => (noisy_differentiator_eq_perturbed p k₁ k₂ k₃ (e₁ t) (e₂ t) (μ t)).1 ▸
      he₁_ode t ht)
    (fun t ht => (noisy_differentiator_eq_perturbed p k₁ k₂ k₃ (e₁ t) (e₂ t) (μ t)).2 ▸
      he₂_ode t ht)
  rw [euclidNorm_eq_sqrt_dotProduct, ← euclidNorm_sq, euclidNorm_sum_elim_sq, euclidNorm_smul,
    euclidNorm_smul, abs_of_pos hk₁, abs_of_pos hk₂]
  refine Real.sqrt_le_sqrt ?_; rw [diffNoisePerturbSq_def]
  exact add_le_add (pow_le_pow_left₀ (mul_nonneg hk₁.le (euclidNorm_nonneg _))
      (mul_le_mul_of_nonneg_left
        (euclidNorm_holderPhi1NoiseDiff_le hp₁ hk₃.le (e₁ t) (μ t) (hμ_bdd t ht)) hk₁.le) 2)
    (pow_le_pow_left₀ (mul_nonneg hk₂.le (euclidNorm_nonneg _))
      (mul_le_mul_of_nonneg_left
        (euclidNorm_holderPhi2NoiseDiff_le hp₁ hp₂ hk₃.le (e₁ t) (μ t) (hμ_bdd t ht)) hk₂.le) 2)

/-- Vanishing at zero noise: `diffNoisePerturbSq p k₁ k₂ k₃ 0 = 0` for `p ∈ (1, 2)`. -/
theorem diffNoisePerturbSq_zero (hp₁ : 1 < p) (hp₂ : p < 2) (k₁ k₂ k₃ : ℝ) :
    diffNoisePerturbSq p k₁ k₂ k₃ 0 = 0 := by
  have hden : 0 < 3 * p - 2 := by linarith
  have hexp₁ : 1 - 2 * (p - 1) / (3 * p - 2) ≠ 0 :=
    sub_ne_zero.2 fun h => by have := (div_eq_iff hden.ne').1 h.symm; linarith
  have hexp₂ : 1 - 4 * (p - 1) / (3 * p - 2) ≠ 0 :=
    sub_ne_zero.2 fun h => by have := (div_eq_iff hden.ne').1 h.symm; linarith
  simp [diffNoisePerturbSq_def, holderPhi1NoiseBound_def, holderPhi2NoiseBound_def,
    Real.zero_rpow hexp₁, Real.zero_rpow hexp₂]
/-- Vanishing at zero noise: `diffNoiseResidualEta p k₁ k₂ k₃ hP 0 = 0` for `p ∈ (1, 2)`. -/
theorem diffNoiseResidualEta_zero (hp₁ : 1 < p) (hp₂ : p < 2) (k₁ k₂ k₃ : ℝ)
    (hP : Pstar.IsHermitian) : diffNoiseResidualEta p k₁ k₂ k₃ hP 0 = 0 := by
  rw [diffNoiseResidualEta_def, diffNoisePerturbSq_zero hp₁ hp₂, mul_zero]

/-- **Remark 3**: `diffNoiseResidualEta` is strictly increasing. -/
theorem strictMonoOn_diffNoiseResidualEta (hp₁ : 1 < p) (hp₂ : p < 2)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 ≤ k₃) (hP : Pstar.PosDef) :
    StrictMonoOn (diffNoiseResidualEta p k₁ k₂ k₃ hP.isHermitian) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (_ : 0 ≤ b) hab
  have hden : 0 < 3 * p - 2 := by linarith
  have hp_pos : 0 < p := by linarith
  have hp21 : 0 < 2 * p - 1 := by linarith
  have hγ₁ : 0 < 1 - 2 * (p - 1) / (3 * p - 2) := by rw [sub_pos, div_lt_one hden]; linarith
  have hγ₂ : 0 < 1 - 4 * (p - 1) / (3 * p - 2) := by rw [sub_pos, div_lt_one hden]; linarith
  have hB₁_nn : 0 ≤ holderPhi1NoiseBound p k₃ a := by rw [holderPhi1NoiseBound_def]; positivity
  have hB₂_nn : 0 ≤ holderPhi2NoiseBound p k₃ a := by rw [holderPhi2NoiseBound_def]; positivity
  have hB₁_lt : holderPhi1NoiseBound p k₃ a < holderPhi1NoiseBound p k₃ b := by
    rw [holderPhi1NoiseBound_def, holderPhi1NoiseBound_def]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hab.le hk₃)
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha hab hγ₁) (by positivity))
  have hB₂_lt : holderPhi2NoiseBound p k₃ a < holderPhi2NoiseBound p k₃ b := by
    rw [holderPhi2NoiseBound_def, holderPhi2NoiseBound_def]
    exact add_lt_add_of_le_of_lt
      (add_le_add (mul_le_mul_of_nonneg_left hab.le (sq_nonneg k₃))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab.le hγ₁.le) (by positivity)))
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha hab hγ₂) (by positivity))
  have hsq_lt : diffNoisePerturbSq p k₁ k₂ k₃ a < diffNoisePerturbSq p k₁ k₂ k₃ b := by
    rw [diffNoisePerturbSq_def, diffNoisePerturbSq_def]
    exact add_lt_add
      (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hB₁_lt hk₁) (by positivity) (by decide))
      (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hB₂_lt hk₂) (by positivity) (by decide))
  rw [diffNoiseResidualEta_def, diffNoiseResidualEta_def]
  exact mul_lt_mul_of_pos_left hsq_lt
    (lt_of_lt_of_le hP.minEigenvalue_pos hP.isHermitian.minEigenvalue_le_maxEigenvalue)

/-- Concrete non-vacuity witness on $\mathbb{R}^3$ for Corollaries 1–2 and Remark 3. -/
theorem benchmark_differentiatorRobustness_nonvacuous :
    0 < diffExcessGamma1 160 (isHermitian_lyapunovSol2 2 1 1) posDef_one_fin2.isHermitian ∧
      StrictMonoOn (diffNoiseResidualEta (6 / 5) 2 1 160 (isHermitian_lyapunovSol2 2 1 1))
        (Ici 0) ∧
      diffNoiseResidualEta (6 / 5) 2 1 160 (isHermitian_lyapunovSol2 2 1 1) 0 = 0 ∧
      euclidNorm (holderPhi2NoiseDiff (6 / 5) 160 (![1, 0, 0] : Fin 3 → ℝ) ![0, 1, 0]) ≤
        holderPhi2NoiseBound (6 / 5) 160 1 := by
  obtain ⟨_, _, _, hexcess_ge⟩ := benchmark_lyapunovSol2_eigen_bounds
  refine ⟨by linarith, strictMonoOn_diffNoiseResidualEta (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (posDef_lyapunovSol2 (by norm_num) (by norm_num) posDef_one_fin2),
    diffNoiseResidualEta_zero (by norm_num) (by norm_num) 2 1 160 _,
    euclidNorm_holderPhi2NoiseDiff_le (by norm_num) (by norm_num) (by norm_num) _ _ ?_⟩
  rw [euclidNorm_eq_sqrt_dotProduct]; simp [dotProduct, Fin.sum_univ_three]

end NoiseRobustness

end Papers.arxiv_2306_08090
