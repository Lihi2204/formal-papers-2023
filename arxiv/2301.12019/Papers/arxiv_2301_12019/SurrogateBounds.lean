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

public import Papers.arxiv_2301_12019.Observability

/-!
# Observability Under Reduced-Order Model Approximations

This module formalizes Section 3.3 of
*A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian Inverse Problems*
(`arXiv:2301.12019`):

1. **Relative state approximation accuracy**: `IsRelStateApprox` encoding
   `‖x_θ(u) - x̃_θ(u)‖_X ≤ ε_θ ‖x_θ(u)‖_X` with `0 ≤ ε_θ < 1`, together with two-sided
   norm comparison `(1 - ε_θ) ‖x_θ(u)‖_X ≤ ‖x̃_θ(u)‖_X ≤ (1 + ε_θ) ‖x_θ(u)‖_X`.
2. **Reduced-order observability coefficients**: `surrogateParamObsCoef` ($\tilde{\beta}_G(\theta)$)
   and `surrogateStateObsCoef` ($\tilde{\beta}_{L|\mathcal{W}}(\theta)$).
3. **Two-sided perturbation bounds**:
   * Proposition 1 (`surrogateStateObsCoef_bounds`):
     `(1 - ε_θ) β̃_{L|W}(θ) - γ_L ε_θ ≤ β_{L|W}(θ) ≤ (1 + ε_θ) β̃_{L|W}(θ) + γ_L ε_θ`.
   * Proposition 2 (`surrogateParamObsCoef_bounds`):
     `β̃_G(θ) - γ_L η̄(θ) ε_θ ≤ β_G(θ) ≤ β̃_G(θ) + γ_L η̄(θ) ε_θ`.
4. **Worst-case parameter substitution bounds and infimizer attainment**:
   * Proposition 3 (`paramObs_at_surrogateMinimizer_bounds`,
     `stateObs_at_surrogateMinimizer_bounds`): bounds when evaluating full-order observability
     ratios at a reduced-order infimizer `v`.
   * Compactness attainment (`exists_surrogateParamMinimizer`, `exists_surrogateStateMinimizer`)
     proving that reduced-order infimizers exist whenever `M ≥ 1` for linear surrogate maps.

## Main declarations

* `Papers.arxiv_2301_12019.IsRelStateApprox`
* `Papers.arxiv_2301_12019.surrogateParamObsCoef`,
  `Papers.arxiv_2301_12019.surrogateStateObsCoef`
* `Papers.arxiv_2301_12019.surrogateStateObsCoef_bounds`
* `Papers.arxiv_2301_12019.surrogateParamObsCoef_bounds`
* `Papers.arxiv_2301_12019.paramObs_at_surrogateMinimizer_bounds`
* `Papers.arxiv_2301_12019.stateObs_at_surrogateMinimizer_bounds`
* `Papers.arxiv_2301_12019.exists_surrogateParamMinimizer`,
  `Papers.arxiv_2301_12019.exists_surrogateStateMinimizer`

## Source correspondence

* Section 3.3, equations `\eqref{eq:Bayes:RBapprox}`,
  `\eqref{def:Bayes:myparatoobsrbinfsup}`, `\eqref{eq:Bayes:myobsinfsup:RB}`,
  `\eqref{eq:Bayes:myparatoobsinfsup:RB}`, `\eqref{eq:Bayes:argsubstituion:G}`, and
  `\eqref{eq:Bayes:argsubstituion:W}` (Propositions 1, 2, and 3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12019

section SurrogateObservability

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {K M p : ℕ}

/-- Relative state approximation condition `‖x_θ(u) - x̃_θ(u)‖_X ≤ ε_θ ‖x_θ(u)‖_X` with
`0 ≤ ε_θ < 1`. -/
def IsRelStateApprox (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ) (eps : ℝ) : Prop :=
  0 ≤ eps ∧ eps < 1 ∧ ∀ u : Fin M → ℝ, ‖stateMap θ u - surrogateMap θ u‖ ≤ eps * ‖stateMap θ u‖

theorem isRelStateApprox_def (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ) (eps : ℝ) :
    IsRelStateApprox stateMap surrogateMap θ eps =
      (0 ≤ eps ∧ eps < 1 ∧
        ∀ u : Fin M → ℝ, ‖stateMap θ u - surrogateMap θ u‖ ≤ eps * ‖stateMap θ u‖) := rfl

theorem one_sub_eps_mul_norm_le_norm_surrogate
    {stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X}
    {surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X} {θ : Fin p → ℝ} {eps : ℝ}
    (happrox : IsRelStateApprox stateMap surrogateMap θ eps) (u : Fin M → ℝ) :
    (1 - eps) * ‖stateMap θ u‖ ≤ ‖surrogateMap θ u‖ := by
  have htri : ‖stateMap θ u‖ - ‖surrogateMap θ u‖ ≤ ‖stateMap θ u - surrogateMap θ u‖ :=
    norm_sub_norm_le _ _
  have herr := happrox.2.2 u
  linarith

theorem norm_surrogate_le_one_add_eps_mul_norm
    {stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X}
    {surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X} {θ : Fin p → ℝ} {eps : ℝ}
    (happrox : IsRelStateApprox stateMap surrogateMap θ eps) (u : Fin M → ℝ) :
    ‖surrogateMap θ u‖ ≤ (1 + eps) * ‖stateMap θ u‖ := by
  have htri : ‖surrogateMap θ u‖ ≤ ‖stateMap θ u‖ + ‖stateMap θ u - surrogateMap θ u‖ := by
    calc ‖surrogateMap θ u‖
        = ‖stateMap θ u - (stateMap θ u - surrogateMap θ u)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖stateMap θ u‖ + ‖stateMap θ u - surrogateMap θ u‖ := norm_sub_le _ _
  have herr := happrox.2.2 u
  linarith

/-- Reduced-order parameter-to-observable observability coefficient
`β̃_G(θ) := inf_{u ≠ 0} ‖L x̃_θ(u)‖_{Σ_L⁻¹} / ‖u‖_{Σ_pr⁻¹}`. -/
noncomputable def surrogateParamObsCoef (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (obs : X →L[ℝ] (Fin K → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u : Fin M → ℝ,
    u ≠ 0 ∧ r = dataNorm SigmaL (obs (surrogateMap θ u)) / priorNorm SigmaPr u}

theorem surrogateParamObsCoef_def (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (obs : X →L[ℝ] (Fin K → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ) :
    surrogateParamObsCoef SigmaL SigmaPr obs surrogateMap θ =
      sInf {r : ℝ | ∃ u : Fin M → ℝ,
        u ≠ 0 ∧ r = dataNorm SigmaL (obs (surrogateMap θ u)) / priorNorm SigmaPr u} := rfl

theorem surrogateParamObsCoef_nonneg (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (obs : X →L[ℝ] (Fin K → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ) :
    0 ≤ surrogateParamObsCoef SigmaL SigmaPr obs surrogateMap θ := by
  rw [surrogateParamObsCoef_def]
  exact Real.sInf_nonneg fun r ⟨u, _, hr⟩ ↦
    hr ▸ div_nonneg (dataNorm_nonneg _ _) (priorNorm_nonneg _ _)

private lemma bddBelow_surrogateParamObsCoef_set (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ) (obs : X →L[ℝ] (Fin K → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ) :
    BddBelow {r : ℝ | ∃ u : Fin M → ℝ,
      u ≠ 0 ∧ r = dataNorm SigmaL (obs (surrogateMap θ u)) / priorNorm SigmaPr u} :=
  ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ div_nonneg (dataNorm_nonneg _ _) (priorNorm_nonneg _ _)⟩

/-- Reduced-order state-space observability coefficient
`β̃_{L | W}(θ) := inf_{u ≠ 0} ‖L x̃_θ(u)‖_{Σ_L⁻¹} / ‖x̃_θ(u)‖_X`. -/
noncomputable def surrogateStateObsCoef (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (obs : X →L[ℝ] (Fin K → ℝ)) (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X)
    (θ : Fin p → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u : Fin M → ℝ,
    u ≠ 0 ∧ r = dataNorm SigmaL (obs (surrogateMap θ u)) / ‖surrogateMap θ u‖}

theorem surrogateStateObsCoef_def (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (obs : X →L[ℝ] (Fin K → ℝ)) (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X)
    (θ : Fin p → ℝ) :
    surrogateStateObsCoef SigmaL obs surrogateMap θ =
      sInf {r : ℝ | ∃ u : Fin M → ℝ,
        u ≠ 0 ∧ r = dataNorm SigmaL (obs (surrogateMap θ u)) / ‖surrogateMap θ u‖} := rfl

theorem surrogateStateObsCoef_nonneg (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (obs : X →L[ℝ] (Fin K → ℝ)) (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X)
    (θ : Fin p → ℝ) :
    0 ≤ surrogateStateObsCoef SigmaL obs surrogateMap θ := by
  rw [surrogateStateObsCoef_def]
  exact Real.sInf_nonneg fun r ⟨u, _, hr⟩ ↦
    hr ▸ div_nonneg (dataNorm_nonneg _ _) (norm_nonneg _)

private lemma bddBelow_surrogateStateObsCoef_set (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    (obs : X →L[ℝ] (Fin K → ℝ)) (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X)
    (θ : Fin p → ℝ) :
    BddBelow {r : ℝ | ∃ u : Fin M → ℝ,
      u ≠ 0 ∧ r = dataNorm SigmaL (obs (surrogateMap θ u)) / ‖surrogateMap θ u‖} :=
  ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ div_nonneg (dataNorm_nonneg _ _) (norm_nonneg _)⟩

private lemma exists_ne_zero_of_stateSensitivityMin_pos
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} {stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X}
    {θ : Fin p → ℝ} (hη : 0 < stateSensitivityMin SigmaPr stateMap θ) :
    ∃ u₀ : Fin M → ℝ, u₀ ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hempty : {r : ℝ | ∃ u : Fin M → ℝ,
      u ≠ 0 ∧ r = ‖stateMap θ u‖ / priorNorm SigmaPr u} = ∅ := by
    ext r
    simp [hnone]
  rw [stateSensitivityMin_def, hempty, Real.sInf_empty] at hη
  exact lt_irrefl 0 hη

private lemma norm_stateMap_pos_of_ne_zero
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    {stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X} {θ : Fin p → ℝ}
    (hη : 0 < stateSensitivityMin SigmaPr stateMap θ) {u : Fin M → ℝ} (hu : u ≠ 0) :
    0 < ‖stateMap θ u‖ :=
  lt_of_lt_of_le (mul_pos hη (priorNorm_pos hSigmaPr hu))
    (stateSensitivityMin_mul_priorNorm_le hSigmaPr stateMap θ u)

/-- **Proposition 1 (`thm:Bayes:obsinfsup:approx`)**: two-sided surrogate approximation bound for
the state-space observability coefficient `β_{L | W}(θ)`:
`(1 - ε_θ) β̃_{L|W}(θ) - γ_L ε_θ ≤ β_{L|W}(θ) ≤ (1 + ε_θ) β̃_{L|W}(θ) + γ_L ε_θ`. -/
theorem surrogateStateObsCoef_bounds
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ) {eps : ℝ}
    (hη : 0 < stateSensitivityMin SigmaPr stateMap θ)
    (happrox : IsRelStateApprox stateMap surrogateMap θ eps) :
    (1 - eps) * surrogateStateObsCoef SigmaL obs surrogateMap θ - obsContinuity SigmaL obs * eps ≤
      stateObsCoef SigmaL obs (stateSubspace stateMap θ) ∧
    stateObsCoef SigmaL obs (stateSubspace stateMap θ) ≤
      (1 + eps) * surrogateStateObsCoef SigmaL obs surrogateMap θ +
        obsContinuity SigmaL obs * eps := by
  obtain ⟨u₀, hu₀⟩ := exists_ne_zero_of_stateSensitivityMin_pos hη
  have hx₀_pos : 0 < ‖stateMap θ u₀‖ := norm_stateMap_pos_of_ne_zero hSigmaPr hη hu₀
  have hx₀_ne : stateMap θ u₀ ≠ 0 := norm_pos_iff.mp hx₀_pos
  have hW_ne : {r : ℝ | ∃ x ∈ stateSubspace stateMap θ,
      x ≠ 0 ∧ r = dataNorm SigmaL (obs x) / ‖x‖}.Nonempty :=
    ⟨dataNorm SigmaL (obs (stateMap θ u₀)) / ‖stateMap θ u₀‖,
      stateMap θ u₀, (mem_stateSubspace_iff _ _ _).mpr ⟨u₀, rfl⟩, hx₀_ne, rfl⟩
  have hS_ne : {r : ℝ | ∃ u : Fin M → ℝ,
      u ≠ 0 ∧ r = dataNorm SigmaL (obs (surrogateMap θ u)) / ‖surrogateMap θ u‖}.Nonempty :=
    ⟨dataNorm SigmaL (obs (surrogateMap θ u₀)) / ‖surrogateMap θ u₀‖, u₀, hu₀, rfl⟩
  have heps1 : 0 < 1 - eps := sub_pos.mpr happrox.2.1
  have hpointwise : ∀ u : Fin M → ℝ, u ≠ 0 →
      (1 - eps) * surrogateStateObsCoef SigmaL obs surrogateMap θ -
          obsContinuity SigmaL obs * eps ≤
        dataNorm SigmaL (obs (stateMap θ u)) / ‖stateMap θ u‖ ∧
      dataNorm SigmaL (obs (stateMap θ u)) / ‖stateMap θ u‖ ≤
        (1 + eps) * (dataNorm SigmaL (obs (surrogateMap θ u)) / ‖surrogateMap θ u‖) +
          obsContinuity SigmaL obs * eps := by
    intro u hu
    have hx_pos : 0 < ‖stateMap θ u‖ := norm_stateMap_pos_of_ne_zero hSigmaPr hη hu
    have hlow_norm : (1 - eps) * ‖stateMap θ u‖ ≤ ‖surrogateMap θ u‖ :=
      one_sub_eps_mul_norm_le_norm_surrogate happrox u
    have hxtilde_pos : 0 < ‖surrogateMap θ u‖ :=
      lt_of_lt_of_le (mul_pos heps1 hx_pos) hlow_norm
    have hdiff_obs : dataNorm SigmaL (obs (stateMap θ u - surrogateMap θ u)) ≤
        obsContinuity SigmaL obs * eps * ‖stateMap θ u‖ := by
      calc dataNorm SigmaL (obs (stateMap θ u - surrogateMap θ u))
          ≤ obsContinuity SigmaL obs * ‖stateMap θ u - surrogateMap θ u‖ :=
              dataNorm_obs_le_obsContinuity_mul hSigmaL obs _
        _ ≤ obsContinuity SigmaL obs * (eps * ‖stateMap θ u‖) :=
              mul_le_mul_of_nonneg_left (happrox.2.2 u) (obsContinuity_nonneg _ _)
        _ = obsContinuity SigmaL obs * eps * ‖stateMap θ u‖ := by ring
    have hsurr_le : surrogateStateObsCoef SigmaL obs surrogateMap θ ≤
        dataNorm SigmaL (obs (surrogateMap θ u)) / ‖surrogateMap θ u‖ := by
      rw [surrogateStateObsCoef_def]
      exact csInf_le (bddBelow_surrogateStateObsCoef_set SigmaL obs surrogateMap θ) ⟨u, hu, rfl⟩
    constructor
    · have htri : dataNorm SigmaL (obs (surrogateMap θ u)) -
          dataNorm SigmaL (obs (stateMap θ u - surrogateMap θ u)) ≤
          dataNorm SigmaL (obs (stateMap θ u)) := by
        have h1 := abs_dataNorm_sub_le hSigmaL (obs (surrogateMap θ u)) (obs (stateMap θ u))
        have h2 : dataNorm SigmaL (obs (surrogateMap θ u) - obs (stateMap θ u)) =
            dataNorm SigmaL (obs (stateMap θ u - surrogateMap θ u)) := by
          rw [← map_sub, ← neg_sub (stateMap θ u), map_neg, dataNorm_def]
          exact weightedNorm_neg SigmaL⁻¹ _
        linarith [le_abs_self (dataNorm SigmaL (obs (surrogateMap θ u)) -
          dataNorm SigmaL (obs (stateMap θ u)))]
      have hdiv1 : (1 - eps) * (dataNorm SigmaL (obs (surrogateMap θ u)) / ‖surrogateMap θ u‖) ≤
          dataNorm SigmaL (obs (surrogateMap θ u)) / ‖stateMap θ u‖ := by
        rw [mul_div_assoc', div_le_div_iff₀ hxtilde_pos hx_pos]
        calc (1 - eps) * dataNorm SigmaL (obs (surrogateMap θ u)) * ‖stateMap θ u‖
            = dataNorm SigmaL (obs (surrogateMap θ u)) * ((1 - eps) * ‖stateMap θ u‖) := by
                ring
          _ ≤ dataNorm SigmaL (obs (surrogateMap θ u)) * ‖surrogateMap θ u‖ :=
                mul_le_mul_of_nonneg_left hlow_norm (dataNorm_nonneg _ _)
      have hdiv2 : dataNorm SigmaL (obs (stateMap θ u - surrogateMap θ u)) / ‖stateMap θ u‖ ≤
          obsContinuity SigmaL obs * eps :=
        (div_le_iff₀ hx_pos).mpr hdiff_obs
      calc (1 - eps) * surrogateStateObsCoef SigmaL obs surrogateMap θ -
              obsContinuity SigmaL obs * eps
          ≤ (1 - eps) * (dataNorm SigmaL (obs (surrogateMap θ u)) / ‖surrogateMap θ u‖) -
              obsContinuity SigmaL obs * eps :=
              sub_le_sub_right (mul_le_mul_of_nonneg_left hsurr_le heps1.le) _
        _ ≤ dataNorm SigmaL (obs (surrogateMap θ u)) / ‖stateMap θ u‖ -
              dataNorm SigmaL (obs (stateMap θ u - surrogateMap θ u)) / ‖stateMap θ u‖ :=
              sub_le_sub hdiv1 hdiv2
        _ = (dataNorm SigmaL (obs (surrogateMap θ u)) -
              dataNorm SigmaL (obs (stateMap θ u - surrogateMap θ u))) / ‖stateMap θ u‖ :=
              (sub_div _ _ _).symm
        _ ≤ dataNorm SigmaL (obs (stateMap θ u)) / ‖stateMap θ u‖ :=
              div_le_div_of_nonneg_right htri hx_pos.le
    · have htri : dataNorm SigmaL (obs (stateMap θ u)) ≤
          dataNorm SigmaL (obs (surrogateMap θ u)) +
            dataNorm SigmaL (obs (stateMap θ u - surrogateMap θ u)) := by
        have h1 : obs (stateMap θ u) =
            obs (surrogateMap θ u) + obs (stateMap θ u - surrogateMap θ u) := by
          rw [← map_add, add_sub_cancel]
        rw [h1]
        exact dataNorm_add_le hSigmaL _ _
      have hup_norm : ‖surrogateMap θ u‖ ≤ (1 + eps) * ‖stateMap θ u‖ :=
        norm_surrogate_le_one_add_eps_mul_norm happrox u
      have hdiv1 : dataNorm SigmaL (obs (surrogateMap θ u)) / ‖stateMap θ u‖ ≤
          (1 + eps) * (dataNorm SigmaL (obs (surrogateMap θ u)) / ‖surrogateMap θ u‖) := by
        rw [mul_div_assoc', div_le_div_iff₀ hx_pos hxtilde_pos]
        calc dataNorm SigmaL (obs (surrogateMap θ u)) * ‖surrogateMap θ u‖
            ≤ dataNorm SigmaL (obs (surrogateMap θ u)) * ((1 + eps) * ‖stateMap θ u‖) :=
                mul_le_mul_of_nonneg_left hup_norm (dataNorm_nonneg _ _)
          _ = (1 + eps) * dataNorm SigmaL (obs (surrogateMap θ u)) * ‖stateMap θ u‖ := by
                ring
      have hdiv2 : dataNorm SigmaL (obs (stateMap θ u - surrogateMap θ u)) / ‖stateMap θ u‖ ≤
          obsContinuity SigmaL obs * eps :=
        (div_le_iff₀ hx_pos).mpr hdiff_obs
      calc dataNorm SigmaL (obs (stateMap θ u)) / ‖stateMap θ u‖
          ≤ (dataNorm SigmaL (obs (surrogateMap θ u)) +
              dataNorm SigmaL (obs (stateMap θ u - surrogateMap θ u))) / ‖stateMap θ u‖ :=
              div_le_div_of_nonneg_right htri hx_pos.le
        _ = dataNorm SigmaL (obs (surrogateMap θ u)) / ‖stateMap θ u‖ +
              dataNorm SigmaL (obs (stateMap θ u - surrogateMap θ u)) / ‖stateMap θ u‖ :=
              add_div _ _ _
        _ ≤ (1 + eps) * (dataNorm SigmaL (obs (surrogateMap θ u)) / ‖surrogateMap θ u‖) +
              obsContinuity SigmaL obs * eps := add_le_add hdiv1 hdiv2
  constructor
  · rw [stateObsCoef_def]
    refine le_csInf hW_ne ?_
    rintro r ⟨x, hxW, hxne, rfl⟩
    obtain ⟨u, rfl⟩ := (mem_stateSubspace_iff stateMap θ x).mp hxW
    have hu : u ≠ 0 := fun h ↦ by simp [h] at hxne
    exact (hpointwise u hu).1
  · have h1add : 0 < 1 + eps := by linarith [happrox.1]
    have hW_bdd : BddBelow {r : ℝ | ∃ x ∈ stateSubspace stateMap θ,
        x ≠ 0 ∧ r = dataNorm SigmaL (obs x) / ‖x‖} :=
      ⟨0, fun r ⟨x, _, _, hr⟩ ↦ hr ▸ div_nonneg (dataNorm_nonneg _ _) (norm_nonneg _)⟩
    have hiff : stateObsCoef SigmaL obs (stateSubspace stateMap θ) -
          obsContinuity SigmaL obs * eps ≤
        (1 + eps) * surrogateStateObsCoef SigmaL obs surrogateMap θ ↔
        (stateObsCoef SigmaL obs (stateSubspace stateMap θ) -
          obsContinuity SigmaL obs * eps) / (1 + eps) ≤
          surrogateStateObsCoef SigmaL obs surrogateMap θ :=
      (div_le_iff₀' h1add).symm
    have hupper : (stateObsCoef SigmaL obs (stateSubspace stateMap θ) -
          obsContinuity SigmaL obs * eps) /
        (1 + eps) ≤ surrogateStateObsCoef SigmaL obs surrogateMap θ := by
      rw [surrogateStateObsCoef_def]
      refine le_csInf hS_ne ?_
      rintro r ⟨u, hu, rfl⟩
      rw [div_le_iff₀' h1add]
      have hxne : stateMap θ u ≠ 0 := norm_pos_iff.mp (norm_stateMap_pos_of_ne_zero hSigmaPr hη hu)
      have hW_le : stateObsCoef SigmaL obs (stateSubspace stateMap θ) ≤
          dataNorm SigmaL (obs (stateMap θ u)) / ‖stateMap θ u‖ := by
        rw [stateObsCoef_def]
        exact csInf_le hW_bdd
          ⟨stateMap θ u, (mem_stateSubspace_iff _ _ _).mpr ⟨u, rfl⟩, hxne, rfl⟩
      linarith [(hpointwise u hu).2]
    linarith [hiff.mpr hupper]

/-- **Proposition 2 (`thm:Bayes:paratoobsinfsup:approx`)**: two-sided surrogate approximation bound
for the parameter-to-observable observability coefficient `β_G(θ)`:
`β̃_G(θ) - γ_L η̄(θ) ε_θ ≤ β_G(θ) ≤ β̃_G(θ) + γ_L η̄(θ) ε_θ`. -/
theorem surrogateParamObsCoef_bounds
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ) {eps : ℝ}
    (happrox : IsRelStateApprox stateMap surrogateMap θ eps) :
    surrogateParamObsCoef SigmaL SigmaPr obs surrogateMap θ -
        obsContinuity SigmaL obs * stateBound SigmaPr stateMap θ * eps ≤
      paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) ∧
    paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) ≤
      surrogateParamObsCoef SigmaL SigmaPr obs surrogateMap θ +
        obsContinuity SigmaL obs * stateBound SigmaPr stateMap θ * eps := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hzero1 : paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) = 0 := by
      rw [paramObsCoef_def]
      have hempty : {r : ℝ | ∃ u : Fin 0 → ℝ,
          u ≠ 0 ∧ r = dataNorm SigmaL (paramToObsMap obs stateMap θ u) / priorNorm SigmaPr u} =
          ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨u, hu, _⟩ ↦ hu (Subsingleton.elim u 0)
      rw [hempty, Real.sInf_empty]
    have hzero2 : surrogateParamObsCoef SigmaL SigmaPr obs surrogateMap θ = 0 := by
      rw [surrogateParamObsCoef_def]
      have hempty : {r : ℝ | ∃ u : Fin 0 → ℝ,
          u ≠ 0 ∧ r = dataNorm SigmaL (obs (surrogateMap θ u)) / priorNorm SigmaPr u} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨u, hu, _⟩ ↦ hu (Subsingleton.elim u 0)
      rw [hempty, Real.sInf_empty]
    have herr_nonneg : 0 ≤ obsContinuity SigmaL obs * stateBound SigmaPr stateMap θ * eps :=
      mul_nonneg (mul_nonneg (obsContinuity_nonneg _ _) (stateBound_nonneg _ _ _)) happrox.1
    rw [hzero1, hzero2]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, (Nat.succ_pred_eq_of_pos hM).symm⟩
    let u₀ : Fin (m + 1) → ℝ := Pi.single 0 1
    have hu₀ : u₀ ≠ 0 := by simp [u₀]
    have hG_ne : {r : ℝ | ∃ u : Fin (m + 1) → ℝ, u ≠ 0 ∧
        r = dataNorm SigmaL (paramToObsMap obs stateMap θ u) / priorNorm SigmaPr u}.Nonempty :=
      ⟨dataNorm SigmaL (paramToObsMap obs stateMap θ u₀) / priorNorm SigmaPr u₀, u₀, hu₀, rfl⟩
    have hS_ne : {r : ℝ | ∃ u : Fin (m + 1) → ℝ,
        u ≠ 0 ∧ r = dataNorm SigmaL (obs (surrogateMap θ u)) / priorNorm SigmaPr u}.Nonempty :=
      ⟨dataNorm SigmaL (obs (surrogateMap θ u₀)) / priorNorm SigmaPr u₀, u₀, hu₀, rfl⟩
    have hdiff_div : ∀ u : Fin (m + 1) → ℝ, u ≠ 0 →
        |dataNorm SigmaL (obs (stateMap θ u)) / priorNorm SigmaPr u -
          dataNorm SigmaL (obs (surrogateMap θ u)) / priorNorm SigmaPr u| ≤
          obsContinuity SigmaL obs * stateBound SigmaPr stateMap θ * eps := by
      intro u hu
      have hpr_pos : 0 < priorNorm SigmaPr u := priorNorm_pos hSigmaPr hu
      have htri : |dataNorm SigmaL (obs (stateMap θ u)) -
          dataNorm SigmaL (obs (surrogateMap θ u))| ≤
          dataNorm SigmaL (obs (stateMap θ u - surrogateMap θ u)) := by
        rw [map_sub]
        exact abs_dataNorm_sub_le hSigmaL (obs (stateMap θ u)) (obs (surrogateMap θ u))
      have hbound : dataNorm SigmaL (obs (stateMap θ u - surrogateMap θ u)) ≤
          obsContinuity SigmaL obs * stateBound SigmaPr stateMap θ * eps * priorNorm SigmaPr u := by
        calc dataNorm SigmaL (obs (stateMap θ u - surrogateMap θ u))
            ≤ obsContinuity SigmaL obs * ‖stateMap θ u - surrogateMap θ u‖ :=
                dataNorm_obs_le_obsContinuity_mul hSigmaL obs _
          _ ≤ obsContinuity SigmaL obs * (eps * ‖stateMap θ u‖) :=
                mul_le_mul_of_nonneg_left (happrox.2.2 u) (obsContinuity_nonneg _ _)
          _ ≤ obsContinuity SigmaL obs *
                (eps * (stateBound SigmaPr stateMap θ * priorNorm SigmaPr u)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (norm_stateMap_le_stateBound_mul hSigmaPr stateMap θ u)
                    happrox.1)
                  (obsContinuity_nonneg _ _)
          _ = obsContinuity SigmaL obs *
                stateBound SigmaPr stateMap θ * eps * priorNorm SigmaPr u := by
                ring
      rw [← sub_div, abs_div, abs_of_pos hpr_pos, div_le_iff₀ hpr_pos]
      exact htri.trans hbound
    have hG_bdd : BddBelow {r : ℝ | ∃ u : Fin (m + 1) → ℝ,
        u ≠ 0 ∧ r = dataNorm SigmaL (paramToObsMap obs stateMap θ u) / priorNorm SigmaPr u} :=
      ⟨0, fun r ⟨u, _, hr⟩ ↦ hr ▸ div_nonneg (dataNorm_nonneg _ _) (priorNorm_nonneg _ _)⟩
    constructor
    · rw [paramObsCoef_def]
      refine le_csInf hG_ne ?_
      rintro r ⟨u, hu, rfl⟩
      have hS_le : surrogateParamObsCoef SigmaL SigmaPr obs surrogateMap θ ≤
          dataNorm SigmaL (obs (surrogateMap θ u)) / priorNorm SigmaPr u := by
        rw [surrogateParamObsCoef_def]
        exact csInf_le (bddBelow_surrogateParamObsCoef_set SigmaL SigmaPr obs surrogateMap θ)
          ⟨u, hu, rfl⟩
      have habs := (abs_sub_le_iff.mp (hdiff_div u hu)).2
      simp only [paramToObsMap_apply]
      linarith
    · have hupper : paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) -
          obsContinuity SigmaL obs * stateBound SigmaPr stateMap θ * eps ≤
          surrogateParamObsCoef SigmaL SigmaPr obs surrogateMap θ := by
        rw [surrogateParamObsCoef_def]
        refine le_csInf hS_ne ?_
        rintro r ⟨u, hu, rfl⟩
        have hG_le : paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) ≤
            dataNorm SigmaL (paramToObsMap obs stateMap θ u) / priorNorm SigmaPr u := by
          rw [paramObsCoef_def]
          exact csInf_le hG_bdd ⟨u, hu, rfl⟩
        have habs := (abs_sub_le_iff.mp (hdiff_div u hu)).1
        simp only [paramToObsMap_apply] at hG_le
        linarith
      linarith

/-- **Proposition 3, part 1 (`\eqref{eq:Bayes:argsubstituion:G}`)**: if `v ≠ 0` attains the
reduced-order parameter-to-observable observability coefficient `β̃_G(θ)`, then
`β_G(θ) ≤ ‖L x_θ(v)‖_{Σ_L⁻¹} / ‖v‖_{Σ_pr⁻¹} ≤ β_G(θ) + 2 γ_L η̄(θ) ε_θ`. -/
theorem paramObs_at_surrogateMinimizer_bounds
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ) {eps : ℝ}
    (happrox : IsRelStateApprox stateMap surrogateMap θ eps)
    {v : Fin M → ℝ} (hv : v ≠ 0)
    (hmin : dataNorm SigmaL (obs (surrogateMap θ v)) / priorNorm SigmaPr v =
      surrogateParamObsCoef SigmaL SigmaPr obs surrogateMap θ) :
    paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) ≤
      dataNorm SigmaL (obs (stateMap θ v)) / priorNorm SigmaPr v ∧
    dataNorm SigmaL (obs (stateMap θ v)) / priorNorm SigmaPr v ≤
      paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) +
        2 * obsContinuity SigmaL obs * stateBound SigmaPr stateMap θ * eps := by
  have hpr_pos : 0 < priorNorm SigmaPr v := priorNorm_pos hSigmaPr hv
  have hlow : paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) ≤
      dataNorm SigmaL (obs (stateMap θ v)) / priorNorm SigmaPr v :=
    (le_div_iff₀ hpr_pos).mpr
      (paramObsCoef_mul_priorNorm_le hSigmaPr (paramToObsMap obs stateMap θ) v)
  have htri : dataNorm SigmaL (obs (stateMap θ v)) ≤
      dataNorm SigmaL (obs (surrogateMap θ v)) +
        dataNorm SigmaL (obs (stateMap θ v - surrogateMap θ v)) := by
    have h1 : obs (stateMap θ v) =
        obs (surrogateMap θ v) + obs (stateMap θ v - surrogateMap θ v) := by
      rw [← map_add, add_sub_cancel]
    rw [h1]
    exact dataNorm_add_le hSigmaL _ _
  have hdiff : dataNorm SigmaL (obs (stateMap θ v - surrogateMap θ v)) / priorNorm SigmaPr v ≤
      obsContinuity SigmaL obs * stateBound SigmaPr stateMap θ * eps := by
    rw [div_le_iff₀ hpr_pos]
    calc dataNorm SigmaL (obs (stateMap θ v - surrogateMap θ v))
        ≤ obsContinuity SigmaL obs * ‖stateMap θ v - surrogateMap θ v‖ :=
            dataNorm_obs_le_obsContinuity_mul hSigmaL obs _
      _ ≤ obsContinuity SigmaL obs * (eps * ‖stateMap θ v‖) :=
            mul_le_mul_of_nonneg_left (happrox.2.2 v) (obsContinuity_nonneg _ _)
      _ ≤ obsContinuity SigmaL obs *
            (eps * (stateBound SigmaPr stateMap θ * priorNorm SigmaPr v)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_stateMap_le_stateBound_mul hSigmaPr stateMap θ v)
                happrox.1)
              (obsContinuity_nonneg _ _)
      _ = obsContinuity SigmaL obs * stateBound SigmaPr stateMap θ * eps * priorNorm SigmaPr v := by
            ring
  have hstep1 : dataNorm SigmaL (obs (stateMap θ v)) / priorNorm SigmaPr v ≤
      surrogateParamObsCoef SigmaL SigmaPr obs surrogateMap θ +
        obsContinuity SigmaL obs * stateBound SigmaPr stateMap θ * eps := by
    calc dataNorm SigmaL (obs (stateMap θ v)) / priorNorm SigmaPr v
        ≤ (dataNorm SigmaL (obs (surrogateMap θ v)) +
            dataNorm SigmaL (obs (stateMap θ v - surrogateMap θ v))) / priorNorm SigmaPr v :=
            div_le_div_of_nonneg_right htri hpr_pos.le
      _ = dataNorm SigmaL (obs (surrogateMap θ v)) / priorNorm SigmaPr v +
            dataNorm SigmaL (obs (stateMap θ v - surrogateMap θ v)) / priorNorm SigmaPr v :=
            add_div _ _ _
      _ ≤ surrogateParamObsCoef SigmaL SigmaPr obs surrogateMap θ +
            obsContinuity SigmaL obs * stateBound SigmaPr stateMap θ * eps :=
            add_le_add hmin.le hdiff
  have hprop2 :=
    (surrogateParamObsCoef_bounds hSigmaL hSigmaPr obs stateMap surrogateMap θ happrox).1
  refine ⟨hlow, ?_⟩
  linarith

/-- **Proposition 3, part 2 (`\eqref{eq:Bayes:argsubstituion:W}`)**: if `v ≠ 0` attains the
reduced-order state-space observability coefficient `β̃_{L | W}(θ)`, then
`β_{L|W}(θ) ≤ ‖L x_θ(v)‖_{Σ_L⁻¹} / ‖x_θ(v)‖_X ≤
((1 + ε_θ) / (1 - ε_θ)) (β_{L|W}(θ) + γ_L ε_θ) + γ_L ε_θ`. -/
theorem stateObs_at_surrogateMinimizer_bounds
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ) {eps : ℝ}
    (hη : 0 < stateSensitivityMin SigmaPr stateMap θ)
    (happrox : IsRelStateApprox stateMap surrogateMap θ eps)
    {v : Fin M → ℝ} (hv : v ≠ 0)
    (hmin : dataNorm SigmaL (obs (surrogateMap θ v)) / ‖surrogateMap θ v‖ =
      surrogateStateObsCoef SigmaL obs surrogateMap θ) :
    stateObsCoef SigmaL obs (stateSubspace stateMap θ) ≤
      dataNorm SigmaL (obs (stateMap θ v)) / ‖stateMap θ v‖ ∧
    dataNorm SigmaL (obs (stateMap θ v)) / ‖stateMap θ v‖ ≤
      ((1 + eps) / (1 - eps)) *
        (stateObsCoef SigmaL obs (stateSubspace stateMap θ) + obsContinuity SigmaL obs * eps) +
        obsContinuity SigmaL obs * eps := by
  have hx_pos : 0 < ‖stateMap θ v‖ := norm_stateMap_pos_of_ne_zero hSigmaPr hη hv
  have hlow : stateObsCoef SigmaL obs (stateSubspace stateMap θ) ≤
      dataNorm SigmaL (obs (stateMap θ v)) / ‖stateMap θ v‖ :=
    (le_div_iff₀ hx_pos).mpr
      (stateObsCoef_mul_norm_le SigmaL obs ((mem_stateSubspace_iff stateMap θ _).mpr ⟨v, rfl⟩))
  have heps1 : 0 < 1 - eps := sub_pos.mpr happrox.2.1
  have hlow_norm : (1 - eps) * ‖stateMap θ v‖ ≤ ‖surrogateMap θ v‖ :=
    one_sub_eps_mul_norm_le_norm_surrogate happrox v
  have hxtilde_pos : 0 < ‖surrogateMap θ v‖ := lt_of_lt_of_le (mul_pos heps1 hx_pos) hlow_norm
  have hup_norm : ‖surrogateMap θ v‖ ≤ (1 + eps) * ‖stateMap θ v‖ :=
    norm_surrogate_le_one_add_eps_mul_norm happrox v
  have htri : dataNorm SigmaL (obs (stateMap θ v)) ≤
      dataNorm SigmaL (obs (surrogateMap θ v)) +
        dataNorm SigmaL (obs (stateMap θ v - surrogateMap θ v)) := by
    have h1 : obs (stateMap θ v) =
        obs (surrogateMap θ v) + obs (stateMap θ v - surrogateMap θ v) := by
      rw [← map_add, add_sub_cancel]
    rw [h1]
    exact dataNorm_add_le hSigmaL _ _
  have hdiv1 : dataNorm SigmaL (obs (surrogateMap θ v)) / ‖stateMap θ v‖ ≤
      (1 + eps) * surrogateStateObsCoef SigmaL obs surrogateMap θ := by
    rw [← hmin, mul_div_assoc', div_le_div_iff₀ hx_pos hxtilde_pos]
    calc dataNorm SigmaL (obs (surrogateMap θ v)) * ‖surrogateMap θ v‖
        ≤ dataNorm SigmaL (obs (surrogateMap θ v)) * ((1 + eps) * ‖stateMap θ v‖) :=
            mul_le_mul_of_nonneg_left hup_norm (dataNorm_nonneg _ _)
      _ = (1 + eps) * dataNorm SigmaL (obs (surrogateMap θ v)) * ‖stateMap θ v‖ := by
            ring
  have hdiv2 : dataNorm SigmaL (obs (stateMap θ v - surrogateMap θ v)) / ‖stateMap θ v‖ ≤
      obsContinuity SigmaL obs * eps := by
    rw [div_le_iff₀ hx_pos]
    calc dataNorm SigmaL (obs (stateMap θ v - surrogateMap θ v))
        ≤ obsContinuity SigmaL obs * ‖stateMap θ v - surrogateMap θ v‖ :=
            dataNorm_obs_le_obsContinuity_mul hSigmaL obs _
      _ ≤ obsContinuity SigmaL obs * (eps * ‖stateMap θ v‖) :=
            mul_le_mul_of_nonneg_left (happrox.2.2 v) (obsContinuity_nonneg _ _)
      _ = obsContinuity SigmaL obs * eps * ‖stateMap θ v‖ := by ring
  have hstep1 : dataNorm SigmaL (obs (stateMap θ v)) / ‖stateMap θ v‖ ≤
      (1 + eps) * surrogateStateObsCoef SigmaL obs surrogateMap θ +
        obsContinuity SigmaL obs * eps := by
    calc dataNorm SigmaL (obs (stateMap θ v)) / ‖stateMap θ v‖
        ≤ (dataNorm SigmaL (obs (surrogateMap θ v)) +
            dataNorm SigmaL (obs (stateMap θ v - surrogateMap θ v))) / ‖stateMap θ v‖ :=
            div_le_div_of_nonneg_right htri hx_pos.le
      _ = dataNorm SigmaL (obs (surrogateMap θ v)) / ‖stateMap θ v‖ +
            dataNorm SigmaL (obs (stateMap θ v - surrogateMap θ v)) / ‖stateMap θ v‖ :=
            add_div _ _ _
      _ ≤ (1 + eps) * surrogateStateObsCoef SigmaL obs surrogateMap θ +
            obsContinuity SigmaL obs * eps :=
            add_le_add hdiv1 hdiv2
  have hprop1 :=
    (surrogateStateObsCoef_bounds hSigmaL hSigmaPr obs stateMap surrogateMap θ hη happrox).1
  have hsurr_le : surrogateStateObsCoef SigmaL obs surrogateMap θ ≤
      (stateObsCoef SigmaL obs (stateSubspace stateMap θ) +
        obsContinuity SigmaL obs * eps) / (1 - eps) := by
    rw [le_div_iff₀' heps1]
    linarith
  have h1add_nonneg : 0 ≤ 1 + eps := by linarith [happrox.1]
  have hmul : (1 + eps) * surrogateStateObsCoef SigmaL obs surrogateMap θ ≤
      ((1 + eps) / (1 - eps)) *
        (stateObsCoef SigmaL obs (stateSubspace stateMap θ) + obsContinuity SigmaL obs * eps) := by
    calc (1 + eps) * surrogateStateObsCoef SigmaL obs surrogateMap θ
        ≤ (1 + eps) * ((stateObsCoef SigmaL obs (stateSubspace stateMap θ) +
            obsContinuity SigmaL obs * eps) / (1 - eps)) :=
            mul_le_mul_of_nonneg_left hsurr_le h1add_nonneg
      _ = ((1 + eps) / (1 - eps)) *
            (stateObsCoef SigmaL obs (stateSubspace stateMap θ) +
              obsContinuity SigmaL obs * eps) := by ring
  refine ⟨hlow, ?_⟩
  linarith

private lemma continuous_weightedNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (weightedNorm M) := by
  have hrow : ∀ i : Fin n, Continuous (fun u : Fin n → ℝ ↦ ∑ j : Fin n, M i j * u j) := by
    intro i
    have hsub : ∀ s : Finset (Fin n),
        Continuous (fun u : Fin n → ℝ ↦ ∑ j ∈ s, M i j * u j) := fun s ↦
      Finset.induction_on s continuous_const fun a s ha hs ↦ by
        simp_rw [Finset.sum_insert ha]
        exact Continuous.add (Continuous.mul continuous_const (continuous_apply a)) hs
    exact hsub Finset.univ
  have hquad : Continuous (fun u : Fin n → ℝ ↦ weightedInner M u u) := by
    have hsub : ∀ s : Finset (Fin n),
        Continuous (fun u : Fin n → ℝ ↦ ∑ i ∈ s, u i * ∑ j : Fin n, M i j * u j) := fun s ↦
      Finset.induction_on s continuous_const fun a s ha hs ↦ by
        simp_rw [Finset.sum_insert ha]
        exact Continuous.add (Continuous.mul (continuous_apply a) (hrow a)) hs
    simpa [weightedInner_apply, dotProduct, Matrix.mulVec] using hsub Finset.univ
  exact hquad.sqrt

/-- Compactness attainment of a reduced-order infimizer for `β̃_G(θ)` when `M = m + 1` and
`surrogateMap θ` is a continuous linear map. -/
theorem exists_surrogateParamMinimizer {m : ℕ}
    {SigmaL : Matrix (Fin K) (Fin K) ℝ}
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    ∃ v : Fin (m + 1) → ℝ, v ≠ 0 ∧
      dataNorm SigmaL (obs (surrogateMap θ v)) / priorNorm SigmaPr v =
        surrogateParamObsCoef SigmaL SigmaPr obs (fun t u ↦ surrogateMap t u) θ := by
  let S : Set (Fin (m + 1) → ℝ) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let u₀ : Fin (m + 1) → ℝ := Pi.single 0 1
  have hu₀_mem : u₀ ∈ S := by
    dsimp [S]
    rw [Metric.mem_sphere, dist_zero_right]
    simp only [u₀]
    rw [Pi.norm_single, norm_one]
  have hS_ne : S.Nonempty := ⟨u₀, hu₀_mem⟩
  let f : (Fin (m + 1) → ℝ) → ℝ := fun u ↦
    dataNorm SigmaL (obs (surrogateMap θ u)) / priorNorm SigmaPr u
  have hf_cont : ContinuousOn f S := by
    refine ContinuousOn.div ?_ ?_ fun u hu ↦ ?_
    · exact ((continuous_weightedNorm SigmaL⁻¹).comp
        (obs.comp (surrogateMap θ)).continuous).continuousOn
    · exact (continuous_weightedNorm SigmaPr⁻¹).continuousOn
    · have hune : u ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩
      exact (priorNorm_pos hSigmaPr hune).ne'
  obtain ⟨v, hv_mem, hv_min⟩ := hS_comp.exists_isMinOn hS_ne hf_cont
  have hv_ne : v ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨v, hv_mem⟩
  refine ⟨v, hv_ne, ?_⟩
  apply le_antisymm
  · rw [surrogateParamObsCoef_def]
    refine le_csInf ⟨f v, v, hv_ne, rfl⟩ ?_
    rintro r ⟨u, hu, rfl⟩
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set w : Fin (m + 1) → ℝ := ‖u‖⁻¹ • u
    have hw_mem : w ∈ S := by
      dsimp [S]
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hunorm), inv_mul_cancel₀ hunorm.ne']
    have hfw : f w = f u := by
      have hnum : dataNorm SigmaL (obs (surrogateMap θ w)) =
          ‖u‖⁻¹ * dataNorm SigmaL (obs (surrogateMap θ u)) := by
        rw [map_smul, map_smul, dataNorm_smul SigmaL, abs_of_pos (inv_pos.mpr hunorm)]
      have hden : priorNorm SigmaPr w = ‖u‖⁻¹ * priorNorm SigmaPr u := by
        rw [priorNorm_smul SigmaPr, abs_of_pos (inv_pos.mpr hunorm)]
      simp only [f, hnum, hden]
      rw [mul_div_mul_left _ _ (inv_ne_zero hunorm.ne')]
    change f v ≤ f u
    rw [← hfw]
    exact hv_min hw_mem
  · rw [surrogateParamObsCoef_def]
    exact csInf_le
      (bddBelow_surrogateParamObsCoef_set SigmaL SigmaPr obs (fun t u ↦ surrogateMap t u) θ)
      ⟨v, hv_ne, rfl⟩

/-- Compactness attainment of a reduced-order infimizer for `β̃_{L | W}(θ)` when `M = m + 1`,
`surrogateMap θ` is a continuous linear map, and `0 < stateSensitivityMin SigmaPr stateMap θ`. -/
theorem exists_surrogateStateMinimizer {m : ℕ}
    {SigmaL : Matrix (Fin K) (Fin K) ℝ}
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) {eps : ℝ}
    (hη : 0 < stateSensitivityMin SigmaPr stateMap θ)
    (happrox : IsRelStateApprox stateMap (fun t u ↦ surrogateMap t u) θ eps) :
    ∃ v : Fin (m + 1) → ℝ, v ≠ 0 ∧
      dataNorm SigmaL (obs (surrogateMap θ v)) / ‖surrogateMap θ v‖ =
        surrogateStateObsCoef SigmaL obs (fun t u ↦ surrogateMap t u) θ := by
  let S : Set (Fin (m + 1) → ℝ) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let u₀ : Fin (m + 1) → ℝ := Pi.single 0 1
  have hu₀_mem : u₀ ∈ S := by
    dsimp [S]
    rw [Metric.mem_sphere, dist_zero_right]
    simp only [u₀]
    rw [Pi.norm_single, norm_one]
  have hS_ne : S.Nonempty := ⟨u₀, hu₀_mem⟩
  have heps1 : 0 < 1 - eps := sub_pos.mpr happrox.2.1
  have hsurr_pos : ∀ u : Fin (m + 1) → ℝ, u ≠ 0 → 0 < ‖surrogateMap θ u‖ := fun u hu ↦
    lt_of_lt_of_le (mul_pos heps1 (norm_stateMap_pos_of_ne_zero hSigmaPr hη hu))
      (one_sub_eps_mul_norm_le_norm_surrogate happrox u)
  let f : (Fin (m + 1) → ℝ) → ℝ := fun u ↦
    dataNorm SigmaL (obs (surrogateMap θ u)) / ‖surrogateMap θ u‖
  have hf_cont : ContinuousOn f S := by
    refine ContinuousOn.div ?_ ?_ fun u hu ↦ ?_
    · exact ((continuous_weightedNorm SigmaL⁻¹).comp
        (obs.comp (surrogateMap θ)).continuous).continuousOn
    · exact (continuous_norm.comp (surrogateMap θ).continuous).continuousOn
    · have hune : u ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩
      exact (hsurr_pos u hune).ne'
  obtain ⟨v, hv_mem, hv_min⟩ := hS_comp.exists_isMinOn hS_ne hf_cont
  have hv_ne : v ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨v, hv_mem⟩
  refine ⟨v, hv_ne, ?_⟩
  apply le_antisymm
  · rw [surrogateStateObsCoef_def]
    refine le_csInf ⟨f v, v, hv_ne, rfl⟩ ?_
    rintro r ⟨u, hu, rfl⟩
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set w : Fin (m + 1) → ℝ := ‖u‖⁻¹ • u
    have hw_mem : w ∈ S := by
      dsimp [S]
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hunorm), inv_mul_cancel₀ hunorm.ne']
    have hfw : f w = f u := by
      have hnum : dataNorm SigmaL (obs (surrogateMap θ w)) =
          ‖u‖⁻¹ * dataNorm SigmaL (obs (surrogateMap θ u)) := by
        rw [map_smul, map_smul, dataNorm_smul SigmaL, abs_of_pos (inv_pos.mpr hunorm)]
      have hden : ‖surrogateMap θ w‖ = ‖u‖⁻¹ * ‖surrogateMap θ u‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hunorm)]
      simp only [f, hnum, hden]
      rw [mul_div_mul_left _ _ (inv_ne_zero hunorm.ne')]
    change f v ≤ f u
    rw [← hfw]
    exact hv_min hw_mem
  · rw [surrogateStateObsCoef_def]
    exact csInf_le (bddBelow_surrogateStateObsCoef_set SigmaL obs (fun t u ↦ surrogateMap t u) θ)
      ⟨v, hv_ne, rfl⟩

end SurrogateObservability

end Papers.arxiv_2301_12019
