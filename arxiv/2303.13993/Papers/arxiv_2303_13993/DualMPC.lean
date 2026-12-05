module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Girish Nair, Iman Shames,
   "Nonlinear Dual control based on Fast Moving Horizon estimation and Model Predictive Control
   with an observability constraint", arXiv:2303.13993 (v1), https://arxiv.org/abs/2303.13993,
   DOI: https://doi.org/10.1109/CDC45484.2021.9683222. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13993.RegionalISS
public import Papers.arxiv_2303_13993.ObservabilityMHE

/-!
# Observability-Seeking Model Predictive Control and Augmented Lyapunov Function

Formalization of Section 5.1 (Assumption `as:ISS_nominal_state_feedback`), Section 5.2
(Equations `eq:obs_gram_decomposition`, `eq:cost`, `eq:MPC_obs`–`eq:con4`, `eq:total_control`, and
Assumption `as:MPC_admissiblity`), and Section 6 setup (Assumptions `as:homogeneous` and
`as:initial_observability`, Equation `eq:def_lya_aug`, sublevel sets $\Omega_R$, and sandwich
bounds `eq:lya_bound_aug`) of Flayac, Nair, and Shames (`arXiv:2303.13993v1`) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2303_13993.NominalISSFeedbackAssump.isGlobalISSLyapunov`,
  `Papers.arxiv_2303_13993.NominalISSFeedbackAssump.isGloballyISS`,
  `Papers.arxiv_2303_13993.NominalISSFeedbackAssump.norm_sub_le`: ISS-Lyapunov, global ISS, and
  Lipschitz properties for Assumption `as:ISS_nominal_state_feedback` (defined in `Defs.lean`).
* `Papers.arxiv_2303_13993.isHomogeneousClassKInf_def`,
  `Papers.arxiv_2303_13993.IsHomogeneousClassKInf.apply_mul_nonneg`: characterization and
  zero-extension for Assumption `as:homogeneous` (defined in `Defs.lean`).
* `Papers.arxiv_2303_13993.pastObservabilityGramian`,
  `Papers.arxiv_2303_13993.pastObservabilityGramian_eq_of_snoc`,
  `Papers.arxiv_2303_13993.stepObservabilityTerm`,
  `Papers.arxiv_2303_13993.observabilityGramian_eq_past_add_step`,
  `Papers.arxiv_2303_13993.stageStepJacobian`,
  `Papers.arxiv_2303_13993.stageStepObservabilityGramian`,
  `Papers.arxiv_2303_13993.stepObservabilityTerm_nil_eq_stageStepObservabilityGramian`,
  `Papers.arxiv_2303_13993.stepObservabilityTerm_eq_stageStepObservabilityGramian_of_f_indep`:
  Equation `eq:obs_gram_decomposition` and single-step observability sensitivity $S_f$.
* `Papers.arxiv_2303_13993.mpcCost`,
  `Papers.arxiv_2303_13993.IsMPCFeasiblePoint`,
  `Papers.arxiv_2303_13993.MPCAdmissibilityAssump`,
  `Papers.arxiv_2303_13993.totalMPCControl`: Optimization problem `eq:MPC_obs`
  (`eq:cost`, `eq:con1`–`eq:con4`), Assumption `as:MPC_admissiblity`, and Equation
  `eq:total_control`.
* `Papers.arxiv_2303_13993.augLyapunov`, `Papers.arxiv_2303_13993.augSublevelSet`,
  `Papers.arxiv_2303_13993.augAlphaLow_le_augLyapunov`,
  `Papers.arxiv_2303_13993.augLyapunov_le_add_augAlphaHigh`: Equation `eq:def_lya_aug`,
  sublevel set $\Omega_R$, and sandwich bounds `eq:lya_bound_aug`.

## Source correspondence

* `sample.tex` (`arXiv:2303.13993v1`):
  - Section 5.1:
    `NominalISSFeedbackAssump.isGlobalISSLyapunov`, `NominalISSFeedbackAssump.isGloballyISS`,
    `NominalISSFeedbackAssump.norm_sub_le`.
  - Section 5.2 (`\label{eq:obs_gram_decomposition}`,
    `\label{eq:con1}`–`\label{eq:con4}`):
    `pastObservabilityGramian`, `pastObservabilityGramian_eq_of_snoc`,
    `stepObservabilityTerm`, `observabilityGramian_eq_past_add_step`, `stageStepJacobian`,
    `stageStepObservabilityGramian`, `stepObservabilityTerm_nil_eq_stageStepObservabilityGramian`,
    `stepObservabilityTerm_eq_stageStepObservabilityGramian_of_f_indep`, `mpcCost`,
    `IsMPCFeasiblePoint`, `MPCAdmissibilityAssump`, `totalMPCControl`.
  - Section 6: `augLyapunov`, `isHomogeneousClassKInf_def`,
    `augAlphaLow`, `augAlphaHigh`, `augSublevelSet`, `InitialObservabilityAssump`.

## Formalization notes

* For $L = L' + 2 \ge 2$, `pastObservabilityGramian` evaluates the $(L' + 1)$-step past Gramian
  $\Gamma(p, x_{\mathrm{init}}, u_{\mathrm{past}})$ on $[t - L + 2, t]$ via `Fin.snoc uPast 0`
  (`pastObservabilityGramian_eq_of_snoc` shows invariance under any trailing `uAny`), while
  `stepObservabilityTerm` evaluates the $(L' + 2)$-th step sensitivity at `Fin.last (L' + 1)` on
  `Fin.snoc (Fin.snoc uPast uCurr) 0`, yielding `observabilityGramian_eq_past_add_step` for
  `Fin.snoc (Fin.snoc uPast uCurr) uNext`.
* $S_f$ (`stageStepObservabilityGramian`) matches `stepObservabilityTerm` when $L = 2$ (`L' = 0`,
  `stepObservabilityTerm_nil_eq_stageStepObservabilityGramian`) or when $f$ is
  parameter-independent (`stepObservabilityTerm_eq_stageStepObservabilityGramian_of_f_indep`).
* `MPCAdmissibilityAssump` includes `(L' = 0 → xPastInit = xCurr)` matching $x^0_{t-L+2} = x^0_t$
  at $L = 2$ while remaining unchanged for $L' \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2303_13993

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Nominal Input-to-State Stabilizing Feedback (`as:ISS_nominal_state_feedback`) -/

section NominalFeedback

variable {nx nu np ny : ℕ}

/-- The perturbed nominal closed-loop system `eq:feedback_sys` admits `V` as a global
ISS-Lyapunov function. -/
theorem NominalISSFeedbackAssump.isGlobalISSLyapunov
    {dyn : ParamDynamics nx nu np ny}
    {κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu)}
    {Lκ : NNReal} {V : EuclideanSpace ℝ (Fin nx) → ℝ} {αLow αHigh α σ : ℝ → ℝ}
    (h : NominalISSFeedbackAssump dyn κ Lκ V αLow αHigh α σ) :
    IsGlobalISSLyapunov (fun _ x d ↦ dyn.f x (κ x dyn.trueParam + d) dyn.trueParam)
      Set.univ V :=
  isRegionalISSLyapunov_of_step
    (isUniformRPI_of_step fun _ _ _ _ _ ↦ trivial)
    (by simp) h.isClassKInf_αLow h.isClassKInf_αHigh h.isClassKInf_α h.isClassK_σ
    (fun x _ ↦ h.lyap_bounds x) (fun _ x _ d _ ↦ h.lyap_step x d)

/-- By Proposition 5.1, the perturbed nominal closed-loop system `eq:feedback_sys` is globally
ISS with respect to actuator disturbances $d_t \in \mathbb{R}^{n_u}$. -/
theorem NominalISSFeedbackAssump.isGloballyISS
    {dyn : ParamDynamics nx nu np ny}
    {κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu)}
    {Lκ : NNReal} {V : EuclideanSpace ℝ (Fin nx) → ℝ} {αLow αHigh α σ : ℝ → ℝ}
    (h : NominalISSFeedbackAssump dyn κ Lκ V αLow αHigh α σ) :
    IsGloballyISS (fun _ x d ↦ dyn.f x (κ x dyn.trueParam + d) dyn.trueParam) Set.univ :=
  isGloballyISS_of_isGlobalISSLyapunov h.isGlobalISSLyapunov

/-- Lipschitz bound $\Vert \kappa(x', p') - \kappa(x, p) \Vert \le L_\kappa (\Vert x' - x \Vert +
\Vert p' - p \Vert)$. -/
theorem NominalISSFeedbackAssump.norm_sub_le
    {dyn : ParamDynamics nx nu np ny}
    {κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu)}
    {Lκ : NNReal} {V : EuclideanSpace ℝ (Fin nx) → ℝ} {αLow αHigh α σ : ℝ → ℝ}
    (h : NominalISSFeedbackAssump dyn κ Lκ V αLow αHigh α σ)
    (x' x : EuclideanSpace ℝ (Fin nx)) (p' p : EuclideanSpace ℝ (Fin np)) :
    ‖κ x' p' - κ x p‖ ≤ (Lκ : ℝ) * (‖x' - x‖ + ‖p' - p‖) := by
  have hdist := h.lipschitz.dist_le_mul (x', p') (x, p)
  rw [dist_eq_norm, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist
  have hmax : max ‖x' - x‖ ‖p' - p‖ ≤ ‖x' - x‖ + ‖p' - p‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact hdist.trans (mul_le_mul_of_nonneg_left hmax Lκ.coe_nonneg)

end NominalFeedback

/-! ### 2. Homogeneous Class-$\mathcal{K}_\infty$ Gain (`as:homogeneous`) -/

section HomogeneousGain

/-- Definitional characterization of `IsHomogeneousClassKInf`. -/
theorem isHomogeneousClassKInf_def (σ : ℝ → ℝ) (s : ℝ) :
    IsHomogeneousClassKInf σ s =
      (0 < s ∧ ODE.IsClassKInf σ ∧
        ∀ {lam r : ℝ}, 0 < lam → 0 ≤ r → σ (lam * r) = lam ^ s * σ r) := rfl

/-- Extension of $s$-homogeneity to $\lambda_1 = 0$: $\sigma(\lambda_1 r) = \lambda_1^s \sigma(r)$
for all $\lambda_1 \ge 0$ and $r \ge 0$. -/
theorem IsHomogeneousClassKInf.apply_mul_nonneg {σ : ℝ → ℝ} {s : ℝ}
    (h : IsHomogeneousClassKInf σ s) {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) :
    σ (lam * r) = lam ^ s * σ r := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp [h.2.1.isClassK.map_zero, Real.zero_rpow h.1.ne']
  · exact h.2.2 hpos hr

end HomogeneousGain

/-! ### 3. Observability Gramian Decomposition and Observability-Seeking MPC -/

section ObservabilityMPC

variable {nx nu np ny : ℕ}

/-- Past $(L-1)$-step Observability Gramian $\Gamma(p, x_{\mathrm{init}}, u_{\mathrm{past}})$
on $[t - L + 2, t]$ for a window of length $L = L' + 2$. -/
noncomputable def pastObservabilityGramian (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L' : ℕ}
    (uPast : Fin L' → EuclideanSpace ℝ (Fin nu)) (p : EuclideanSpace ℝ (Fin np)) :
    Matrix (Fin np) (Fin np) ℝ :=
  observabilityGramian dyn xInit (Fin.snoc uPast 0) p

/-- Definitional formula for `pastObservabilityGramian`. -/
theorem pastObservabilityGramian_def (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L' : ℕ}
    (uPast : Fin L' → EuclideanSpace ℝ (Fin nu)) (p : EuclideanSpace ℝ (Fin np)) :
    pastObservabilityGramian dyn xInit uPast p =
      observabilityGramian dyn xInit (Fin.snoc uPast 0) p := rfl

/-- Next-step observability sensitivity matrix $S(p, x_{\mathrm{init}}, u_{\mathrm{past}},
u_{\mathrm{curr}}) = 2 J_{L'+1}^T J_{L'+1}$ at time $t + 1$ on the $(L' + 2)$-step rollout
`Fin.snoc (Fin.snoc uPast uCurr) 0`. -/
noncomputable def stepObservabilityTerm (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L' : ℕ}
    (uPast : Fin L' → EuclideanSpace ℝ (Fin nu)) (uCurr : EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) : Matrix (Fin np) (Fin np) ℝ :=
  (2 : ℝ) •
    ((predOutputJacobian dyn xInit (Fin.snoc (Fin.snoc uPast uCurr) 0) p (Fin.last (L' + 1)))ᵀ *
      predOutputJacobian dyn xInit (Fin.snoc (Fin.snoc uPast uCurr) 0) p (Fin.last (L' + 1)))

/-- Definitional formula for `stepObservabilityTerm`. -/
theorem stepObservabilityTerm_def (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L' : ℕ}
    (uPast : Fin L' → EuclideanSpace ℝ (Fin nu)) (uCurr : EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) :
    stepObservabilityTerm dyn xInit uPast uCurr p =
      (2 : ℝ) •
        ((predOutputJacobian dyn xInit (Fin.snoc (Fin.snoc uPast uCurr) 0) p
            (Fin.last (L' + 1)))ᵀ *
          predOutputJacobian dyn xInit (Fin.snoc (Fin.snoc uPast uCurr) 0) p
            (Fin.last (L' + 1))) := rfl

private lemma horizonState_snoc_castSucc (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L' : ℕ}
    (uPast : Fin L' → EuclideanSpace ℝ (Fin nu)) (uCurr : EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) (k : Fin L') :
    horizonState dyn xInit (Fin.snoc uPast uCurr) p k.castSucc =
      horizonState dyn xInit uPast p k := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk0 : k < L' := Nat.lt_of_succ_lt hk
    change horizonState dyn xInit (Fin.snoc uPast uCurr) p ⟨k + 1, Nat.lt_succ_of_lt hk⟩ =
      horizonState dyn xInit uPast p ⟨k + 1, hk⟩
    rw [horizonState_succ dyn xInit (Fin.snoc uPast uCurr) p (Nat.lt_succ_of_lt hk),
      horizonState_succ dyn xInit uPast p hk]
    have hst : horizonState dyn xInit (Fin.snoc uPast uCurr) p ⟨k, Nat.lt_succ_of_lt hk0⟩ =
        horizonState dyn xInit uPast p ⟨k, hk0⟩ := ih hk0
    rw [hst]
    simp [Fin.snoc, hk0]

private lemma predOutputJacobian_snoc_castSucc (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L' : ℕ}
    (uPast : Fin L' → EuclideanSpace ℝ (Fin nu)) (uCurr : EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) (k : Fin L') :
    predOutputJacobian dyn xInit (Fin.snoc uPast uCurr) p k.castSucc =
      predOutputJacobian dyn xInit uPast p k := by
  have hfn : (fun q ↦ horizonPredOutput dyn xInit (Fin.snoc uPast uCurr) q k.castSucc) =
      fun q ↦ horizonPredOutput dyn xInit uPast q k := by
    funext q; simp only [horizonPredOutput_def, horizonState_snoc_castSucc]
  simp only [predOutputJacobian_def, hfn]

private lemma horizonState_snoc_eq_snoc (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L' : ℕ}
    (uPast : Fin L' → EuclideanSpace ℝ (Fin nu)) (u₁ u₂ : EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) (k : Fin (L' + 1)) :
    horizonState dyn xInit (Fin.snoc uPast u₁) p k =
      horizonState dyn xInit (Fin.snoc uPast u₂) p k := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm0 : m < L' := Nat.lt_of_succ_lt_succ hm
    rw [horizonState_succ dyn xInit (Fin.snoc uPast u₁) p hm,
      horizonState_succ dyn xInit (Fin.snoc uPast u₂) p hm, ih (Nat.lt_of_succ_lt hm)]
    simp [Fin.snoc, hm0]

private lemma predOutputJacobian_snoc_eq_snoc (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L' : ℕ}
    (uPast : Fin L' → EuclideanSpace ℝ (Fin nu)) (u₁ u₂ : EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) (k : Fin (L' + 1)) :
    predOutputJacobian dyn xInit (Fin.snoc uPast u₁) p k =
      predOutputJacobian dyn xInit (Fin.snoc uPast u₂) p k := by
  have hfn : (fun q ↦ horizonPredOutput dyn xInit (Fin.snoc uPast u₁) q k) =
      fun q ↦ horizonPredOutput dyn xInit (Fin.snoc uPast u₂) q k := by
    funext q
    simp only [horizonPredOutput_def]
    rw [horizonState_snoc_eq_snoc dyn xInit uPast u₁ u₂ q k]
  simp only [predOutputJacobian_def, hfn]

/-- The $(L' + 1)$-step Observability Gramian of `Fin.snoc uPast uAny` does not depend on the
trailing control `uAny` and equals `pastObservabilityGramian dyn xInit uPast p`. -/
theorem pastObservabilityGramian_eq_of_snoc (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L' : ℕ}
    (uPast : Fin L' → EuclideanSpace ℝ (Fin nu)) (uAny : EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) :
    observabilityGramian dyn xInit (Fin.snoc uPast uAny) p =
      pastObservabilityGramian dyn xInit uPast p := by
  rw [pastObservabilityGramian_def, observabilityGramian_eq_two_smul_sum,
    observabilityGramian_eq_two_smul_sum]
  simp_rw [predOutputJacobian_snoc_eq_snoc dyn xInit uPast uAny 0 p]

/-- **Equation `eq:obs_gram_decomposition`**: for any trailing controls `uCurr` and `uNext`, the
$(L' + 2)$-step Observability Gramian decomposes as
$\mathcal{O}(p, x_{t+1,L}, u_{t+1,L}) = \Gamma(p, x_{t,L-1}, u_{t,L-1}) +
S(p, x_{t+1,L}, u_{t+1,L})$. -/
theorem observabilityGramian_eq_past_add_step (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L' : ℕ}
    (uPast : Fin L' → EuclideanSpace ℝ (Fin nu)) (uCurr uNext : EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) :
    observabilityGramian dyn xInit (Fin.snoc (Fin.snoc uPast uCurr) uNext) p =
      pastObservabilityGramian dyn xInit uPast p +
        stepObservabilityTerm dyn xInit uPast uCurr p := by
  rw [observabilityGramian_eq_two_smul_sum, Fin.sum_univ_castSucc, smul_add]
  simp_rw [predOutputJacobian_snoc_castSucc,
    predOutputJacobian_snoc_eq_snoc dyn xInit uPast uCurr 0 p,
    predOutputJacobian_snoc_eq_snoc dyn xInit (Fin.snoc uPast uCurr) uNext 0 p]
  rw [← observabilityGramian_eq_two_smul_sum]
  rfl

/-- Single-step predicted output Jacobian $D_p [h(f(x, u, p), p)]$ appearing in
$S_f(p, x^0_t, u_t) = S(p, f(x^0_t, u_t, p), u_t)$. -/
noncomputable def stageStepJacobian (dyn : ParamDynamics nx nu np ny)
    (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) : Matrix (Fin ny) (Fin np) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin np) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin ny) ℝ).toBasis
    (fderiv ℝ (fun q ↦ dyn.h (dyn.f x u q) q) p :
      EuclideanSpace ℝ (Fin np) →ₗ[ℝ] EuclideanSpace ℝ (Fin ny))

/-- Single-step observability Gramian contribution
$S_f(p, x, u) = 2 (D_p [h(f(x, u, p), p)])^T (D_p [h(f(x, u, p), p)])$ from Section 5.2. -/
noncomputable def stageStepObservabilityGramian (dyn : ParamDynamics nx nu np ny)
    (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) : Matrix (Fin np) (Fin np) ℝ :=
  (2 : ℝ) • ((stageStepJacobian dyn x u p)ᵀ * stageStepJacobian dyn x u p)

/-- For horizon length $L = 2$ (`L' = 0`), `stepObservabilityTerm` agrees identically with the
single-step sensitivity $S_f(p, x_{\mathrm{init}}, u_{\mathrm{curr}})$ from Section 5.2. -/
theorem stepObservabilityTerm_nil_eq_stageStepObservabilityGramian
    (dyn : ParamDynamics nx nu np ny) (xInit : EuclideanSpace ℝ (Fin nx))
    (uPast : Fin 0 → EuclideanSpace ℝ (Fin nu)) (uCurr : EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) :
    stepObservabilityTerm dyn xInit uPast uCurr p =
      stageStepObservabilityGramian dyn xInit uCurr p := by
  have hfn : (fun q ↦ horizonPredOutput dyn xInit
        (Fin.snoc (Fin.snoc uPast uCurr) 0) q (Fin.last 1)) =
      fun q ↦ dyn.h (dyn.f xInit uCurr q) q := by
    funext q
    change dyn.h (horizonState dyn xInit (Fin.snoc (Fin.snoc uPast uCurr) 0) q
      ⟨1, by omega⟩) q = _
    rw [horizonState_succ dyn xInit (Fin.snoc (Fin.snoc uPast uCurr) 0) q (by omega)]
    simp [horizonState_zero, Fin.snoc]
  simp only [stepObservabilityTerm_def, predOutputJacobian_def, stageStepObservabilityGramian,
    stageStepJacobian, hfn]

/-- Whenever the dynamics $f$ are parameter-independent, `stepObservabilityTerm` coincides with
the single-step sensitivity $S_f(p, x_t, u_{\mathrm{curr}})$ evaluated at the predicted state
$x_t = \mathrm{horizonState}(\mathrm{dyn}, x_{\mathrm{init}},
\mathrm{Fin.snoc}\;u_{\mathrm{past}}\;u_{\mathrm{curr}}, p, L')$. -/
theorem stepObservabilityTerm_eq_stageStepObservabilityGramian_of_f_indep
    (dyn : ParamDynamics nx nu np ny)
    (hf : ∀ x u p₁ p₂, dyn.f x u p₁ = dyn.f x u p₂)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L' : ℕ}
    (uPast : Fin L' → EuclideanSpace ℝ (Fin nu)) (uCurr : EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) :
    stepObservabilityTerm dyn xInit uPast uCurr p =
      stageStepObservabilityGramian dyn
        (horizonState dyn xInit (Fin.snoc uPast uCurr) p (Fin.last L')) uCurr p := by
  have hstate_indep : ∀ (q : EuclideanSpace ℝ (Fin np)) (k : Fin (L' + 1)),
      horizonState dyn xInit (Fin.snoc uPast uCurr) q k =
        horizonState dyn xInit (Fin.snoc uPast uCurr) p k := by
    intro q ⟨m, hm⟩
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [horizonState_succ dyn xInit (Fin.snoc uPast uCurr) q hm,
        horizonState_succ dyn xInit (Fin.snoc uPast uCurr) p hm, ih (Nat.lt_of_succ_lt hm)]
      exact hf _ _ q p
  have hfn : (fun q ↦ horizonPredOutput dyn xInit
        (Fin.snoc (Fin.snoc uPast uCurr) 0) q (Fin.last (L' + 1))) =
      fun q ↦ dyn.h
        (dyn.f (horizonState dyn xInit (Fin.snoc uPast uCurr) p (Fin.last L')) uCurr q) q := by
    funext q
    change dyn.h (horizonState dyn xInit (Fin.snoc (Fin.snoc uPast uCurr) 0) q
      ⟨L' + 1, by omega⟩) q = _
    rw [horizonState_succ dyn xInit (Fin.snoc (Fin.snoc uPast uCurr) 0) q (by omega)]
    have hcast : (⟨L', by omega⟩ : Fin (L' + 2)) = (Fin.last L').castSucc := rfl
    rw [hcast, horizonState_snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      hstate_indep q (Fin.last L')]
  simp only [stepObservabilityTerm_def, predOutputJacobian_def, stageStepObservabilityGramian,
    stageStepJacobian, hfn]

/-- **Objective `eq:cost` of Problem `eq:MPC_obs`**: stage cost
$-\delta + c(\kappa(x^0_t, \hat{p}_t) + u^{\mathrm{obs}}_t)$. -/
def mpcCost
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (c : EuclideanSpace ℝ (Fin nu) → ℝ)
    (xCurr : EuclideanSpace ℝ (Fin nx)) (pHat : EuclideanSpace ℝ (Fin np))
    (δ : ℝ) (uObs : EuclideanSpace ℝ (Fin nu)) : ℝ :=
  -δ + c (κ xCurr pHat + uObs)

/-- Definitional formula for `mpcCost`. -/
@[simp, grind =]
theorem mpcCost_def
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (c : EuclideanSpace ℝ (Fin nu) → ℝ)
    (xCurr : EuclideanSpace ℝ (Fin nx)) (pHat : EuclideanSpace ℝ (Fin np))
    (δ : ℝ) (uObs : EuclideanSpace ℝ (Fin nu)) :
    mpcCost κ c xCurr pHat δ uObs = -δ + c (κ xCurr pHat + uObs) := rfl

/-- **Optimization problem `eq:MPC_obs` (`eq:con1`–`eq:con4`)**: feasibility predicate for a
candidate pair $(\delta, u_t^{\mathrm{obs}})$ given measured past initial state $x^0_{t-L+2}$,
previous control sequence $u_{t, L-1}$, current measured state $x^0_t$, and parameter estimate
$\hat{p}_t$. -/
def IsMPCFeasiblePoint (dyn : ParamDynamics nx nu np ny)
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (α σ : ℝ → ℝ) (hσ : ODE.IsClassKInf σ) (μ δ' : ℝ)
    (xPastInit : EuclideanSpace ℝ (Fin nx)) {L' : ℕ}
    (uPast : Fin L' → EuclideanSpace ℝ (Fin nu))
    (xCurr : EuclideanSpace ℝ (Fin nx)) (pHat : EuclideanSpace ℝ (Fin np))
    (δ : ℝ) (uObs : EuclideanSpace ℝ (Fin nu)) : Prop :=
  κ xCurr pHat + uObs ∈ dyn.ctrlSet ∧
    ‖uObs‖ ≤ Dynamics.invClassKInf σ hσ ((μ / 2) * α ((1 / 2) * ‖xCurr‖)) ∧
    (pastObservabilityGramian dyn xPastInit uPast pHat +
      stepObservabilityTerm dyn xPastInit uPast (κ xCurr pHat + uObs) pHat -
      δ • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef ∧
    δ' ≤ δ

/-- **Constraint `eq:con2` gain bound**: any feasible $u^{\mathrm{obs}}$ satisfies
$\sigma(\Vert u^{\mathrm{obs}} \Vert) \le \frac{\mu}{2} \alpha(\frac{1}{2} \Vert x^0_t \Vert)$. -/
theorem IsMPCFeasiblePoint.sigma_norm_le
    {dyn : ParamDynamics nx nu np ny}
    {κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu)}
    {α σ : ℝ → ℝ} {hσ : ODE.IsClassKInf σ} {μ δ' : ℝ}
    {xPastInit : EuclideanSpace ℝ (Fin nx)} {L' : ℕ}
    {uPast : Fin L' → EuclideanSpace ℝ (Fin nu)}
    {xCurr : EuclideanSpace ℝ (Fin nx)} {pHat : EuclideanSpace ℝ (Fin np)}
    {δ : ℝ} {uObs : EuclideanSpace ℝ (Fin nu)}
    (hfeas : IsMPCFeasiblePoint dyn κ α σ hσ μ δ' xPastInit uPast xCurr pHat δ uObs)
    (hα : ODE.IsClassK α) (hμ : 0 ≤ μ) :
    σ ‖uObs‖ ≤ (μ / 2) * α ((1 / 2) * ‖xCurr‖) := by
  have harg : 0 ≤ (μ / 2) * α ((1 / 2) * ‖xCurr‖) :=
    mul_nonneg (div_nonneg hμ (by norm_num))
      (hα.nonneg (mul_nonneg (by norm_num) (norm_nonneg xCurr)))
  have hmono := hσ.isClassK.monotoneOn (norm_nonneg uObs)
    (Dynamics.invClassKInf_mem_Ici hσ harg) hfeas.2.1
  rwa [Dynamics.apply_invClassKInf hσ harg] at hmono

/-- **Remark 5.1 (`eq:MPC_obs` feasibility guarantee)**: any feasible point of Problem
`eq:MPC_obs` yields $\mathcal{O}(\hat{p}_t, x^0_{t-L+2}, ((u_{\mathrm{past}}, \kappa(x^0_t,
\hat{p}_t) + u^{\mathrm{obs}}_t), u_{\mathrm{next}})) \succeq \delta' I$ for any trailing
control `uNext`. -/
theorem IsMPCFeasiblePoint.observabilityGramian_sub_smul_posSemidef
    {dyn : ParamDynamics nx nu np ny}
    {κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu)}
    {α σ : ℝ → ℝ} {hσ : ODE.IsClassKInf σ} {μ δ' : ℝ}
    {xPastInit : EuclideanSpace ℝ (Fin nx)} {L' : ℕ}
    {uPast : Fin L' → EuclideanSpace ℝ (Fin nu)}
    {xCurr : EuclideanSpace ℝ (Fin nx)} {pHat : EuclideanSpace ℝ (Fin np)}
    {δ : ℝ} {uObs : EuclideanSpace ℝ (Fin nu)}
    (hfeas : IsMPCFeasiblePoint dyn κ α σ hσ μ δ' xPastInit uPast xCurr pHat δ uObs)
    (uNext : EuclideanSpace ℝ (Fin nu)) :
    (observabilityGramian dyn xPastInit
      (Fin.snoc (Fin.snoc uPast (κ xCurr pHat + uObs)) uNext) pHat -
      δ' • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef := by
  rw [observabilityGramian_eq_past_add_step]
  have hpsd := hfeas.2.2.1
  have hδ_ge : δ' ≤ δ := hfeas.2.2.2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd ⊢
  refine ⟨?_, fun w ↦ ?_⟩
  · have hsum_h : (pastObservabilityGramian dyn xPastInit uPast pHat +
        stepObservabilityTerm dyn xPastInit uPast (κ xCurr pHat + uObs) pHat).IsHermitian := by
      simpa using hpsd.1.add (Matrix.isHermitian_one.smul (star_trivial δ))
    exact hsum_h.sub (Matrix.isHermitian_one.smul (star_trivial δ'))
  · have h1 := hpsd.2 w
    simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec, smul_eq_mul] at h1 ⊢
    have hnonneg_star : 0 ≤ star w ⬝ᵥ w := by
      simpa [dotProduct] using Finset.sum_nonneg fun m _ ↦ mul_self_nonneg (w m)
    linarith [mul_le_mul_of_nonneg_right hδ_ge hnonneg_star]

/-- **Assumption 5.2 (`as:MPC_admissiblity`)**: for every $M > 0$, there exist $\delta'(M) > 0$
and $0 < \mu(M) < 1$ such that Problem `eq:MPC_obs` is feasible whenever the past initial state
and current state satisfy $\Vert x^0_{t-L+2} \Vert \le M$ and $\Vert x^0_t \Vert \le M$ under
admissible past controls (with $x^0_{t-L+2} = x^0_t$ when $L = 2$, i.e. $L' = 0$). -/
def MPCAdmissibilityAssump (dyn : ParamDynamics nx nu np ny)
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (α σ : ℝ → ℝ) (hσ : ODE.IsClassKInf σ) (L' : ℕ) : Prop :=
  ∀ {M : ℝ}, 0 < M →
    ∃ δ' μ : ℝ, 0 < δ' ∧ 0 < μ ∧ μ < 1 ∧
      ∀ (xPastInit : EuclideanSpace ℝ (Fin nx)), ‖xPastInit‖ ≤ M →
        ∀ (uPast : Fin L' → EuclideanSpace ℝ (Fin nu)), (∀ k, uPast k ∈ dyn.ctrlSet) →
          ∀ (xCurr : EuclideanSpace ℝ (Fin nx)), ‖xCurr‖ ≤ M →
            ∀ (pHat : EuclideanSpace ℝ (Fin np)),
              (L' = 0 → xPastInit = xCurr) →
              ∃ δ uObs, IsMPCFeasiblePoint dyn κ α σ hσ μ δ' xPastInit uPast xCurr pHat δ uObs

/-- **Equation `eq:total_control`**: total dual control law
$\hat{u}_t = \kappa(x^0_t, \hat{p}_t) + \hat{u}_t^{\mathrm{obs}}$. -/
def totalMPCControl
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    {L' : ℕ}
    (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (xPastInit : EuclideanSpace ℝ (Fin nx)) (uPast : Fin L' → EuclideanSpace ℝ (Fin nu))
    (xCurr : EuclideanSpace ℝ (Fin nx)) (pHat : EuclideanSpace ℝ (Fin np)) :
    EuclideanSpace ℝ (Fin nu) :=
  κ xCurr pHat + uObs xPastInit uPast xCurr pHat

/-- Definitional formula for `totalMPCControl`. -/
theorem totalMPCControl_def
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    {L' : ℕ}
    (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (xPastInit : EuclideanSpace ℝ (Fin nx)) (uPast : Fin L' → EuclideanSpace ℝ (Fin nu))
    (xCurr : EuclideanSpace ℝ (Fin nx)) (pHat : EuclideanSpace ℝ (Fin np)) :
    totalMPCControl κ uObs xPastInit uPast xCurr pHat =
      κ xCurr pHat + uObs xPastInit uPast xCurr pHat := rfl

end ObservabilityMPC

/-! ### 4. Initial Observability and Augmented ISS-Lyapunov Function (Section 6) -/

section AugmentedLyapunov

variable {nx nu np ny : ℕ}

/-- **Assumption 6.2 (`as:initial_observability`)**: there exist $M_0 > 0$ and
$\bar{\delta}_0 > 0$ such that the system is $L$-step observable after feedback on
$\widebar{B}(0, M_0)$ at time $L - 1$ with level $\bar{\delta}_0$. -/
def InitialObservabilityAssump (dyn : ParamDynamics nx nu np ny) (L : ℕ)
    (M0 δbar0 : ℝ) : Prop :=
  0 < M0 ∧ 0 < δbar0 ∧ IsLStepObservableAfterFeedback dyn L M0 δbar0

/-- **Equation `eq:def_lya_aug`**: augmented state/estimation-error Lyapunov function
$W(\chi) = V(x) + \lambda \sigma(\Vert e \Vert)$ for $\chi = (x, e) \in \mathbb{R}^{n_x} \times
\mathbb{R}^{n_p}$. -/
noncomputable def augLyapunov (V : EuclideanSpace ℝ (Fin nx) → ℝ) (σ : ℝ → ℝ) (lam : ℝ)
    (χ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin np)) : ℝ :=
  V χ.1 + lam * σ ‖χ.2‖

/-- Definitional formula for `augLyapunov`. -/
theorem augLyapunov_def (V : EuclideanSpace ℝ (Fin nx) → ℝ) (σ : ℝ → ℝ) (lam : ℝ)
    (χ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin np)) :
    augLyapunov V σ lam χ = V χ.1 + lam * σ ‖χ.2‖ := rfl

/-- Sublevel set $\Omega_R = \{ \chi \in \mathbb{R}^{n_x} \times \mathbb{R}^{n_p} \mid
W(\chi) \le R \}$. -/
def augSublevelSet (V : EuclideanSpace ℝ (Fin nx) → ℝ) (σ : ℝ → ℝ) (lam R : ℝ) :
    Set (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin np)) :=
  {χ | augLyapunov V σ lam χ ≤ R}

/-- Membership characterization for `augSublevelSet`. -/
@[simp, grind =]
theorem mem_augSublevelSet_iff {V : EuclideanSpace ℝ (Fin nx) → ℝ} {σ : ℝ → ℝ} {lam R : ℝ}
    {χ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin np)} :
    χ ∈ augSublevelSet V σ lam R ↔ augLyapunov V σ lam χ ≤ R := Iff.rfl

/-- Lower class-$\mathcal{K}_\infty$ comparison bound
$\underline{\alpha}_1(r) = \min(\underline{\alpha}(\frac{1}{2} r), \lambda \sigma(\frac{1}{2} r))$
from Equation `eq:lya_bound_aug`. -/
noncomputable def augAlphaLow (αLow σ : ℝ → ℝ) (lam r : ℝ) : ℝ :=
  min (αLow ((1 / 2 : ℝ) * r)) (lam * σ ((1 / 2 : ℝ) * r))

/-- Upper class-$\mathcal{K}_\infty$ comparison bound
$\bar{\alpha}_1(r) = \max(\bar{\alpha}(r), \lambda \sigma(r))$ from Equation `eq:lya_bound_aug`. -/
def augAlphaHigh (αHigh σ : ℝ → ℝ) (lam r : ℝ) : ℝ :=
  max (αHigh r) (lam * σ r)

/-- $\underline{\alpha}_1$ is a class-$\mathcal{K}_\infty$ function whenever $\underline{\alpha},
\sigma \in \mathcal{K}_\infty$ and $\lambda > 0$. -/
theorem isClassKInf_augAlphaLow {αLow σ : ℝ → ℝ} (hLow : ODE.IsClassKInf αLow)
    (hσ : ODE.IsClassKInf σ) {lam : ℝ} (hlam : 0 < lam) :
    ODE.IsClassKInf (augAlphaLow αLow σ lam) := by
  have hhalf : ODE.IsClassKInf (fun r : ℝ ↦ (1 / 2 : ℝ) * r) :=
    ODE.isClassKInf_id.const_mul (by norm_num : (0 : ℝ) < 1 / 2)
  exact isClassKInf_min (hLow.comp hhalf) ((hσ.const_mul hlam).comp hhalf)

/-- $\bar{\alpha}_1$ is a class-$\mathcal{K}_\infty$ function whenever $\bar{\alpha}, \sigma \in
\mathcal{K}_\infty$ and $\lambda > 0$. -/
theorem isClassKInf_augAlphaHigh {αHigh σ : ℝ → ℝ} (hHigh : ODE.IsClassKInf αHigh)
    (hσ : ODE.IsClassKInf σ) {lam : ℝ} (hlam : 0 < lam) :
    ODE.IsClassKInf (augAlphaHigh αHigh σ lam) :=
  isClassKInf_max hHigh (hσ.const_mul hlam)

/-- **Equation `eq:lya_bound_aug` (lower bound)**:
$\underline{\alpha}_1(\Vert \chi \Vert) \le W(\chi)$ for all $\chi = (x, e)$. -/
theorem augAlphaLow_le_augLyapunov {V : EuclideanSpace ℝ (Fin nx) → ℝ}
    {αLow σ : ℝ → ℝ} (hLow : ODE.IsClassKInf αLow) (hσ : ODE.IsClassKInf σ)
    {lam : ℝ} (hlam : 0 < lam)
    (hV_low : ∀ x, αLow ‖x‖ ≤ V x)
    (χ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin np)) :
    augAlphaLow αLow σ lam ‖χ‖ ≤ augLyapunov V σ lam χ := by
  have hnorm : ‖χ‖ = max ‖χ.1‖ ‖χ.2‖ := Prod.norm_def χ
  have hV_nonneg : 0 ≤ V χ.1 := (hLow.isClassK.nonneg (norm_nonneg χ.1)).trans (hV_low χ.1)
  have hσ_nonneg : 0 ≤ lam * σ ‖χ.2‖ :=
    mul_nonneg hlam.le (hσ.isClassK.nonneg (norm_nonneg χ.2))
  rcases le_total ‖χ.1‖ ‖χ.2‖ with h12 | h21
  · have hhalf : (1 / 2 : ℝ) * ‖χ‖ ≤ ‖χ.2‖ := by
      rw [hnorm, max_eq_right h12]; linarith [norm_nonneg χ.2]
    have hmono := (hσ.const_mul hlam).isClassK.monotoneOn
      (mul_nonneg (by norm_num) (norm_nonneg χ)) (norm_nonneg χ.2) hhalf
    exact (min_le_right _ _).trans (hmono.trans (le_add_of_nonneg_left hV_nonneg))
  · have hhalf : (1 / 2 : ℝ) * ‖χ‖ ≤ ‖χ.1‖ := by
      rw [hnorm, max_eq_left h21]; linarith [norm_nonneg χ.1]
    have hmono := hLow.isClassK.monotoneOn
      (mul_nonneg (by norm_num) (norm_nonneg χ)) (norm_nonneg χ.1) hhalf
    exact (min_le_left _ _).trans
      ((hmono.trans (hV_low χ.1)).trans (le_add_of_nonneg_right hσ_nonneg))

/-- **Equation `eq:lya_bound_aug` (upper bound)**:
$W(\chi) \le 2 \bar{\alpha}_1(\Vert \chi \Vert)$ for all $\chi = (x, e)$. -/
theorem augLyapunov_le_add_augAlphaHigh {V : EuclideanSpace ℝ (Fin nx) → ℝ}
    {αHigh σ : ℝ → ℝ} (hHigh : ODE.IsClassKInf αHigh) (hσ : ODE.IsClassKInf σ)
    {lam : ℝ} (hlam : 0 < lam)
    (hV_high : ∀ x, V x ≤ αHigh ‖x‖)
    (χ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin np)) :
    augLyapunov V σ lam χ ≤ 2 * augAlphaHigh αHigh σ lam ‖χ‖ := by
  have h1 : V χ.1 ≤ αHigh ‖χ‖ := (hV_high χ.1).trans
    (hHigh.isClassK.monotoneOn (norm_nonneg χ.1) (norm_nonneg χ) (norm_fst_le χ))
  have h2 : lam * σ ‖χ.2‖ ≤ lam * σ ‖χ‖ := (hσ.const_mul hlam).isClassK.monotoneOn
    (norm_nonneg χ.2) (norm_nonneg χ) (norm_snd_le χ)
  dsimp only [augLyapunov, augAlphaHigh]
  linarith [le_max_left (αHigh ‖χ‖) (lam * σ ‖χ‖), le_max_right (αHigh ‖χ‖) (lam * σ ‖χ‖)]

/-- The origin $(0, 0)$ lies in the interior of $\Omega_R$ for every $R > 0$. -/
theorem zero_mem_interior_augSublevelSet {V : EuclideanSpace ℝ (Fin nx) → ℝ}
    {αHigh σ : ℝ → ℝ} (hHigh : ODE.IsClassKInf αHigh) (hσ : ODE.IsClassKInf σ)
    {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    (hV_high : ∀ x, V x ≤ αHigh ‖x‖) :
    (0 : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin np)) ∈
      interior (augSublevelSet V σ lam R) := by
  let α1High := fun r ↦ 2 * augAlphaHigh αHigh σ lam r
  have hα1 : ODE.IsClassKInf α1High := (isClassKInf_augAlphaHigh hHigh hσ hlam).const_mul two_pos
  let δ : ℝ := Dynamics.invClassKInf α1High hα1 R
  have hδ : 0 < δ := (Dynamics.isClassKInf_invClassKInf hα1).isClassK.pos hR
  refine mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ) fun χ hχ ↦ ?_)
  rw [Metric.mem_ball, dist_zero_right] at hχ
  rw [mem_augSublevelSet_iff]
  have hle : α1High ‖χ‖ ≤ α1High δ := hα1.isClassK.monotoneOn (norm_nonneg χ) hδ.le hχ.le
  rw [Dynamics.apply_invClassKInf hα1 hR.le] at hle
  exact (augLyapunov_le_add_augAlphaHigh hHigh hσ hlam hV_high χ).trans hle

/-- Choosing $R > 0$ sufficiently small ensures $\Omega_R \subseteq \widebar{B}(0, M_0) \times
\mathbb{R}^{n_p}$ (used in the proof of Theorem `th:ISS_aug_sys` via `eq:lya_bound_aug`). -/
theorem exists_sublevelRadius_norm_fst_le {V : EuclideanSpace ℝ (Fin nx) → ℝ}
    {αLow σ : ℝ → ℝ} (hLow : ODE.IsClassKInf αLow) (hσ : ODE.IsClassKInf σ)
    {lam M0 : ℝ} (hlam : 0 < lam) (hM0 : 0 < M0)
    (hV_low : ∀ x, αLow ‖x‖ ≤ V x) :
    ∃ Rbar : ℝ, 0 < Rbar ∧
      ∀ (χ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin np)),
        χ ∈ augSublevelSet V σ lam Rbar → ‖χ.1‖ ≤ M0 := by
  refine ⟨αLow M0, hLow.isClassK.pos hM0, fun χ hχ ↦ ?_⟩
  rw [mem_augSublevelSet_iff, augLyapunov_def] at hχ
  have hσ_nonneg : 0 ≤ lam * σ ‖χ.2‖ :=
    mul_nonneg hlam.le (hσ.isClassK.nonneg (norm_nonneg χ.2))
  have hα_le : αLow ‖χ.1‖ ≤ αLow M0 := by linarith [hV_low χ.1]
  by_contra hgt
  push Not at hgt
  linarith [hLow.isClassK.strictMonoOn hM0.le (norm_nonneg χ.1) hgt]

end AugmentedLyapunov

end Papers.arxiv_2303_13993

end
