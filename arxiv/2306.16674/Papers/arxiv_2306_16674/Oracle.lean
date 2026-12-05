module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Yeh, Jing Yu, Yuanyuan Shi,
   Adam Wierman, "Online learning for robust voltage control under uncertain grid topology",
   arXiv:2306.16674 (v4), https://arxiv.org/abs/2306.16674, DOI:
   https://doi.org/10.1109/TSG.2024.3383804. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16674.ConsistentSet

/-!
# Robust Predictive Control Oracle: Feasibility, Minimizers, and $\rho$-Robustness

Formalizes the zero-slack and slack-regularized robust predictive control oracle problems, their
compactness, convexity, and global
minimizer existence, Theorem 3, the known-$\eta^\star$ oracle and
$\delta \to \infty$ margin convergence (`04_proofs_unknowneta.tex`:243), and the $t = 1$
discrepancy counterexample from Sections III--IV of Christopher Yeh, Jing Yu, Yuanyuan Shi, and
Adam Wierman, *Online learning for robust voltage control under uncertain grid topology*
(`arXiv:2306.16674v4`) under standard Lean axioms.

## Source correspondence

- `\label{eq:oracle_slack}` (`03_main_results_unknowneta.tex`:144--162, 190):
  `robustnessMargin`, `oracleBuffer`, `IsSlackOracleFeasible`, `slackOracleObjective`,
  `exists_slackOracle_feasible`, `exists_slackOracle_minimizer`.
- `\label{eq:oracle}`, `\label{thm:oracle}` (`04_proofs_unknowneta.tex`:137--241):
  `IsOracleFeasible`, `oracleObjective`, `isCompact_oracleFeasible`, `convex_oracleFeasible`,
  `exists_oracle_minimizer`, `oracleBuffer_ge_tight_bound`, `perturbation_le_tight_bound`,
  `oracleBuffer_le_etamax_add_eps`, `thm_oracle_feasible`,
  `thm_oracle_feasible_of_mem_consistentSetInit`, `thm_oracle_feasible_of_pos`,
  `thm_oracle_robust`, `thm_oracle`.
- Known-$\eta^\star$ oracle and $\delta \to \infty$ limit (`04_proofs_unknowneta.tex`:243):
  `robustnessMarginKnown`, `tendsto_robustnessMargin_atTop`, `IsKnownEtaOracleFeasible`,
  `IsKnownEtaSlackOracleFeasible`, `isCompact_knownEtaOracleFeasible`,
  `convex_knownEtaOracleFeasible`, `exists_knownEtaOracle_minimizer`,
  `exists_knownEtaSlackOracle_feasible`, `exists_knownEtaSlackOracle_minimizer`,
  `thm_oracle_known_eta`.

## Formalization notes

- In `arXiv:2306.16674v4`, eq. (10) omits the $t = 0$ initial
  condition $v(1) - \hat{X} q^c(0) \in \mathcal{V}^{\mathrm{par}}$ invoked in the proof of
  Theorem 3 (`04_proofs_unknowneta.tex`:170--172). When $q^c(0) \ne 0$, membership in the
  literal set `consistentSet` does not guarantee feasibility of the zero-slack oracle at the
  initial step even under all standing Assumptions 1--3 on a radial tree network
  (`not_isOracleFeasible_at_first_step_counterexample`). Using the repaired set
  `consistentSetInit` restores feasibility for all $t \ge 0$
  (`thm_oracle_feasible_of_mem_consistentSetInit`), while literal `consistentSet` suffices for
  every $t > 0$ (`thm_oracle_feasible_of_pos`).
-/

public section

namespace Papers.arxiv_2306_16674

open Matrix BigOperators Optimization

/-! ### 1. Robustness Margins and Voltage Safety Buffer -/

section MarginsAndBuffer
variable {n : ℕ}

/-- Oracle robustness margin $\rho := \frac{\delta \epsilon}{1 + \delta \|\overline{q} -
\underline{q}\|_2}$ for unknown $\eta^\star$. -/
noncomputable def robustnessMargin (δ ε : ℝ) (qMin qMax : Fin n → ℝ) : ℝ :=
  (δ * ε) / (1 + δ * l2Norm (qMax - qMin))

theorem robustnessMargin_def (δ ε : ℝ) (qMin qMax : Fin n → ℝ) :
    robustnessMargin δ ε qMin qMax = (δ * ε) / (1 + δ * l2Norm (qMax - qMin)) := by rfl

/-- Positivity of `robustnessMargin` for $\delta > 0$ and $\epsilon > 0$. -/
theorem robustnessMargin_pos {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (qMin qMax : Fin n → ℝ) :
    0 < robustnessMargin δ ε qMin qMax := by
  rw [robustnessMargin_def]
  have hden : 0 < 1 + δ * l2Norm (qMax - qMin) := by
    linarith [mul_nonneg (le_of_lt hδ) (l2Norm_nonneg (qMax - qMin))]
  exact div_pos (mul_pos hδ hε) hden

/-- Oracle robustness margin $\rho := \frac{\epsilon}{\|\overline{q} - \underline{q}\|_2}$ when
$\eta^\star$ is known. -/
noncomputable def robustnessMarginKnown (ε : ℝ) (qMin qMax : Fin n → ℝ) : ℝ :=
  ε / l2Norm (qMax - qMin)

theorem robustnessMarginKnown_def (ε : ℝ) (qMin qMax : Fin n → ℝ) :
    robustnessMarginKnown ε qMin qMax = ε / l2Norm (qMax - qMin) := by rfl

/-- Positivity of `robustnessMarginKnown` when $\epsilon > 0$ and
$\|\overline{q} - \underline{q}\|_2 > 0$. -/
theorem robustnessMarginKnown_pos {ε : ℝ} {qMin qMax : Fin n → ℝ} (hε : 0 < ε)
    (hqRange : 0 < l2Norm (qMax - qMin)) :
    0 < robustnessMarginKnown ε qMin qMax := by
  rw [robustnessMarginKnown_def]
  exact div_pos hε hqRange

/-- Limiting robustness margin as $\delta \to \infty$:
$\lim_{\delta \to \infty} \frac{\delta \epsilon}{1 + \delta \|\overline{q} - \underline{q}\|_2} =
\frac{\epsilon}{\|\overline{q} - \underline{q}\|_2}$ whenever
$\|\overline{q} - \underline{q}\|_2 > 0$. -/
theorem tendsto_robustnessMargin_atTop {ε : ℝ} {qMin qMax : Fin n → ℝ}
    (hqRange : 0 < l2Norm (qMax - qMin)) :
    Filter.Tendsto (fun δ ↦ robustnessMargin δ ε qMin qMax)
      Filter.atTop (nhds (robustnessMarginKnown ε qMin qMax)) := by
  let L := l2Norm (qMax - qMin)
  have hL0 : L ≠ 0 := ne_of_gt hqRange
  have hinv : Filter.Tendsto (fun δ : ℝ ↦ (1 : ℝ) / δ) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hden : Filter.Tendsto (fun δ : ℝ ↦ (1 : ℝ) / δ + L) Filter.atTop (nhds L) := by
    simpa using hinv.add (tendsto_const_nhds (x := L))
  have hlim : Filter.Tendsto (fun δ : ℝ ↦ ε / ((1 : ℝ) / δ + L)) Filter.atTop (nhds (ε / L)) :=
    tendsto_const_nhds.div hden hL0
  have hev : ∀ᶠ δ : ℝ in Filter.atTop,
      ε / ((1 : ℝ) / δ + L) = robustnessMargin δ ε qMin qMax := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with δ hδ
    have hδ0 : δ ≠ 0 := ne_of_gt hδ
    rw [robustnessMargin_def]
    dsimp [L]
    field_simp [hδ0]
  rw [robustnessMarginKnown_def]
  exact hlim.congr' hev

/-- Voltage safety buffer $k := \hat\eta + \rho \left(\frac{1}{\delta} + \|u\|_2\right)$ in the
robust predictive control oracle. -/
noncomputable def oracleBuffer (ηhat ρ δ : ℝ) (u : Fin n → ℝ) : ℝ :=
  ηhat + ρ * (1 / δ + l2Norm u)

theorem oracleBuffer_def (ηhat ρ δ : ℝ) (u : Fin n → ℝ) :
    oracleBuffer ηhat ρ δ u = ηhat + ρ * (1 / δ + l2Norm u) := by rfl

/-- Continuity of the oracle safety buffer $u \mapsto \hat\eta + \rho (1/\delta + \|u\|_2)$. -/
theorem continuous_oracleBuffer (ηhat ρ δ : ℝ) :
    Continuous (fun u : Fin n → ℝ ↦ oracleBuffer ηhat ρ δ u) := by
  have heq : (fun u : Fin n → ℝ ↦ oracleBuffer ηhat ρ δ u) =
      fun u ↦ ηhat + ρ * (1 / δ + l2Norm u) := funext (oracleBuffer_def ηhat ρ δ)
  rw [heq]
  exact continuous_const.add (continuous_const.mul (continuous_const.add continuous_l2Norm))

end MarginsAndBuffer

/-! ### 2. Feasibility Predicates and Quadratic Objectives -/

section FeasibilityAndObjectives
variable {n : ℕ}

/-- Feasibility of a control action $u \in \mathbb{R}^n$ for the zero-slack robust predictive
control oracle. -/
def IsOracleFeasible (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat ρ δ : ℝ) (u : Fin n → ℝ) : Prop :=
  qcPrev + u ∈ Set.Icc qMin qMax ∧
    vt + Xhat *ᵥ u ∈
      Set.Icc (vMin + oracleBuffer ηhat ρ δ u • (1 : Fin n → ℝ))
        (vMax - oracleBuffer ηhat ρ δ u • (1 : Fin n → ℝ))

theorem isOracleFeasible_def (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat ρ δ : ℝ) (u : Fin n → ℝ) :
    IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u =
      (qcPrev + u ∈ Set.Icc qMin qMax ∧
        vt + Xhat *ᵥ u ∈
          Set.Icc (vMin + oracleBuffer ηhat ρ δ u • (1 : Fin n → ℝ))
            (vMax - oracleBuffer ηhat ρ δ u • (1 : Fin n → ℝ))) := by rfl

@[simp]
theorem isOracleFeasible_iff (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat ρ δ : ℝ) (u : Fin n → ℝ) :
    IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u ↔
      qcPrev + u ∈ Set.Icc qMin qMax ∧
        vt + Xhat *ᵥ u ∈
          Set.Icc (vMin + oracleBuffer ηhat ρ δ u • (1 : Fin n → ℝ))
            (vMax - oracleBuffer ηhat ρ δ u • (1 : Fin n → ℝ)) := Iff.rfl

/-- Feasibility of $(u, \xi) \in \mathbb{R}^n \times \mathbb{R}_+$ for the slack-regularized
predictive control oracle. -/
def IsSlackOracleFeasible (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat ρ δ : ℝ) (u : Fin n → ℝ) (ξ : ℝ) : Prop :=
  0 ≤ ξ ∧
    qcPrev + u ∈ Set.Icc qMin qMax ∧
    vt + Xhat *ᵥ u ∈
      Set.Icc (vMin + (oracleBuffer ηhat ρ δ u - ξ) • (1 : Fin n → ℝ))
        (vMax - (oracleBuffer ηhat ρ δ u - ξ) • (1 : Fin n → ℝ))

theorem isSlackOracleFeasible_def (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat ρ δ : ℝ) (u : Fin n → ℝ) (ξ : ℝ) :
    IsSlackOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u ξ =
      (0 ≤ ξ ∧
        qcPrev + u ∈ Set.Icc qMin qMax ∧
        vt + Xhat *ᵥ u ∈
          Set.Icc (vMin + (oracleBuffer ηhat ρ δ u - ξ) • (1 : Fin n → ℝ))
            (vMax - (oracleBuffer ηhat ρ δ u - ξ) • (1 : Fin n → ℝ))) := by rfl

@[simp]
theorem isSlackOracleFeasible_iff (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat ρ δ : ℝ) (u : Fin n → ℝ) (ξ : ℝ) :
    IsSlackOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u ξ ↔
      0 ≤ ξ ∧
        qcPrev + u ∈ Set.Icc qMin qMax ∧
        vt + Xhat *ᵥ u ∈
          Set.Icc (vMin + (oracleBuffer ηhat ρ δ u - ξ) • (1 : Fin n → ℝ))
            (vMax - (oracleBuffer ηhat ρ δ u - ξ) • (1 : Fin n → ℝ)) := Iff.rfl

/-- Setting $\xi = 0$ in the slack-regularized oracle recovers the zero-slack oracle. -/
theorem isSlackOracleFeasible_zero_iff (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat ρ δ : ℝ) (u : Fin n → ℝ) :
    IsSlackOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u 0 ↔
      IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u := by
  simp

/-- Feasibility of $u \in \mathbb{R}^n$ for the zero-slack oracle when $\eta^\star$ is known
(buffer $k = \eta^\star + \rho \|u\|_2$). -/
def IsKnownEtaOracleFeasible (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηstar ρ : ℝ) (u : Fin n → ℝ) : Prop :=
  qcPrev + u ∈ Set.Icc qMin qMax ∧
    vt + Xhat *ᵥ u ∈
      Set.Icc (vMin + (ηstar + ρ * l2Norm u) • (1 : Fin n → ℝ))
        (vMax - (ηstar + ρ * l2Norm u) • (1 : Fin n → ℝ))

theorem isKnownEtaOracleFeasible_def (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηstar ρ : ℝ) (u : Fin n → ℝ) :
    IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ u =
      (qcPrev + u ∈ Set.Icc qMin qMax ∧
        vt + Xhat *ᵥ u ∈
          Set.Icc (vMin + (ηstar + ρ * l2Norm u) • (1 : Fin n → ℝ))
            (vMax - (ηstar + ρ * l2Norm u) • (1 : Fin n → ℝ))) := by rfl

@[simp]
theorem isKnownEtaOracleFeasible_iff (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηstar ρ : ℝ) (u : Fin n → ℝ) :
    IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ u ↔
      qcPrev + u ∈ Set.Icc qMin qMax ∧
        vt + Xhat *ᵥ u ∈
          Set.Icc (vMin + (ηstar + ρ * l2Norm u) • (1 : Fin n → ℝ))
            (vMax - (ηstar + ρ * l2Norm u) • (1 : Fin n → ℝ)) := Iff.rfl

/-- Feasibility of $(u, \xi) \in \mathbb{R}^n \times \mathbb{R}_+$ for the slack-regularized
oracle when $\eta^\star$ is known (buffer $\eta^\star + \rho \|u\|_2 - \xi$, without $1/\delta$).
-/
def IsKnownEtaSlackOracleFeasible (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηstar ρ : ℝ) (u : Fin n → ℝ) (ξ : ℝ) : Prop :=
  0 ≤ ξ ∧
    qcPrev + u ∈ Set.Icc qMin qMax ∧
    vt + Xhat *ᵥ u ∈
      Set.Icc (vMin + (ηstar + ρ * l2Norm u - ξ) • (1 : Fin n → ℝ))
        (vMax - (ηstar + ρ * l2Norm u - ξ) • (1 : Fin n → ℝ))

theorem isKnownEtaSlackOracleFeasible_def (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηstar ρ : ℝ) (u : Fin n → ℝ) (ξ : ℝ) :
    IsKnownEtaSlackOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ u ξ =
      (0 ≤ ξ ∧
        qcPrev + u ∈ Set.Icc qMin qMax ∧
        vt + Xhat *ᵥ u ∈
          Set.Icc (vMin + (ηstar + ρ * l2Norm u - ξ) • (1 : Fin n → ℝ))
            (vMax - (ηstar + ρ * l2Norm u - ξ) • (1 : Fin n → ℝ))) := by rfl

@[simp]
theorem isKnownEtaSlackOracleFeasible_iff (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηstar ρ : ℝ) (u : Fin n → ℝ) (ξ : ℝ) :
    IsKnownEtaSlackOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ u ξ ↔
      0 ≤ ξ ∧
        qcPrev + u ∈ Set.Icc qMin qMax ∧
        vt + Xhat *ᵥ u ∈
          Set.Icc (vMin + (ηstar + ρ * l2Norm u - ξ) • (1 : Fin n → ℝ))
            (vMax - (ηstar + ρ * l2Norm u - ξ) • (1 : Fin n → ℝ)) := Iff.rfl

/-- Setting $\xi = 0$ in the known-$\eta^\star$ slack oracle recovers the zero-slack
known-$\eta^\star$ oracle. -/
theorem isKnownEtaSlackOracleFeasible_zero_iff (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηstar ρ : ℝ) (u : Fin n → ℝ) :
    IsKnownEtaSlackOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ u 0 ↔
      IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ u := by
  simp

/-- Quadratic stage objective $\|\hat{v}' - v^{\mathrm{nom}}\|_{P_v}^2 + \|u\|_{P_u}^2$ with
$\hat{v}' = v(t) + \hat{X} u$. -/
def oracleObjective (Pv Pu : Matrix (Fin n) (Fin n) ℝ) (vnom vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ :=
  voltageStageCost Pv Pu vnom (vt + Xhat *ᵥ u) u

theorem oracleObjective_def (Pv Pu : Matrix (Fin n) (Fin n) ℝ) (vnom vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    oracleObjective Pv Pu vnom vt Xhat u =
      voltageStageCost Pv Pu vnom (vt + Xhat *ᵥ u) u := by rfl

private theorem continuous_mulVec_right (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ A *ᵥ x) := by
  refine continuous_pi fun i ↦ ?_
  simp only [mulVec, dotProduct]
  fun_prop

private theorem continuous_quadNormSq (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ quadNormSq A x) := by
  have heq : (fun x : Fin n → ℝ ↦ quadNormSq A x) =
      fun x ↦ ∑ i : Fin n, x i * (A *ᵥ x) i := funext fun x ↦ by
    rw [quadNormSq_def, dotProduct]
  rw [heq]
  have hmul : Continuous (fun x : Fin n → ℝ ↦ A *ᵥ x) := continuous_mulVec_right A
  fun_prop

/-- Continuity of `oracleObjective` in $u$. -/
theorem continuous_oracleObjective (Pv Pu : Matrix (Fin n) (Fin n) ℝ) (vnom vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun u : Fin n → ℝ ↦ oracleObjective Pv Pu vnom vt Xhat u) := by
  have heq : (fun u : Fin n → ℝ ↦ oracleObjective Pv Pu vnom vt Xhat u) =
      fun u ↦ quadNormSq Pv (vt + Xhat *ᵥ u - vnom) + quadNormSq Pu u := funext fun u ↦ by
    rw [oracleObjective_def, voltageStageCost_def]
  rw [heq]
  exact ((continuous_quadNormSq Pv).comp
    ((continuous_const.add (continuous_mulVec_right Xhat)).sub continuous_const)).add
    (continuous_quadNormSq Pu)

/-- Slack-regularized quadratic objective
$\|\hat{v}' - v^{\mathrm{nom}}\|_{P_v}^2 + \|u\|_{P_u}^2 + \beta \xi^2$. -/
def slackOracleObjective (Pv Pu : Matrix (Fin n) (Fin n) ℝ) (vnom vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (u : Fin n → ℝ) (ξ : ℝ) : ℝ :=
  oracleObjective Pv Pu vnom vt Xhat u + β * ξ ^ 2

theorem slackOracleObjective_def (Pv Pu : Matrix (Fin n) (Fin n) ℝ) (vnom vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (u : Fin n → ℝ) (ξ : ℝ) :
    slackOracleObjective Pv Pu vnom vt Xhat β u ξ =
      oracleObjective Pv Pu vnom vt Xhat u + β * ξ ^ 2 := by rfl

/-- Continuity of `slackOracleObjective` jointly in $(u, \xi)$. -/
theorem continuous_slackOracleObjective (Pv Pu : Matrix (Fin n) (Fin n) ℝ) (vnom vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    Continuous (fun p : (Fin n → ℝ) × ℝ ↦
      slackOracleObjective Pv Pu vnom vt Xhat β p.1 p.2) := by
  have heq : (fun p : (Fin n → ℝ) × ℝ ↦
        slackOracleObjective Pv Pu vnom vt Xhat β p.1 p.2) =
      fun p ↦ oracleObjective Pv Pu vnom vt Xhat p.1 + β * p.2 ^ 2 :=
    funext fun p ↦ slackOracleObjective_def Pv Pu vnom vt Xhat β p.1 p.2
  rw [heq]
  exact ((continuous_oracleObjective Pv Pu vnom vt Xhat).comp continuous_fst).add
    (continuous_const.mul (continuous_snd.pow 2))

end FeasibilityAndObjectives

/-! ### 3. Compactness, Convexity, and Existence of Optimal Minimizers -/

section MinimizerExistence
variable {n : ℕ}

private theorem isCompact_controlBox (qMin qMax qcPrev : Fin n → ℝ) :
    IsCompact {u : Fin n → ℝ | qcPrev + u ∈ Set.Icc qMin qMax} := by
  have heq : {u : Fin n → ℝ | qcPrev + u ∈ Set.Icc qMin qMax} =
      Set.Icc (qMin - qcPrev) (qMax - qcPrev) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi := h1 i; simp only [Pi.add_apply] at hi
        change qMin i - qcPrev i ≤ u i; linarith
      · have hi := h2 i; simp only [Pi.add_apply] at hi
        change u i ≤ qMax i - qcPrev i; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi := h1 i; simp only [Pi.sub_apply] at hi
        change qMin i ≤ qcPrev i + u i; linarith
      · have hi := h2 i; simp only [Pi.sub_apply] at hi
        change qcPrev i + u i ≤ qMax i; linarith
  rw [heq]
  exact isCompact_Icc

private theorem isClosed_bufferedVoltageBox (vMin vMax vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) {α : Type*} [TopologicalSpace α]
    (uMap : α → Fin n → ℝ) (buf : α → ℝ)
    (hu : Continuous uMap) (hbuf : Continuous buf) :
    IsClosed {p : α | vt + Xhat *ᵥ uMap p ∈
      Set.Icc (vMin + buf p • (1 : Fin n → ℝ)) (vMax - buf p • (1 : Fin n → ℝ))} := by
  have heq : {p : α | vt + Xhat *ᵥ uMap p ∈
      Set.Icc (vMin + buf p • (1 : Fin n → ℝ)) (vMax - buf p • (1 : Fin n → ℝ))} =
      (⋂ i : Fin n, {p : α | vMin i + buf p ≤ vt i + (Xhat *ᵥ uMap p) i}) ∩
      (⋂ i : Fin n, {p : α | vt i + (Xhat *ᵥ uMap p) i ≤ vMax i - buf p}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i ↦ by simpa using h1 i, fun i ↦ by simpa using h2 i⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i ↦ by simpa using h1 i, fun i ↦ by simpa using h2 i⟩
  rw [heq]
  have hXv : Continuous (fun p : α ↦ Xhat *ᵥ uMap p) :=
    (continuous_mulVec_right Xhat).comp hu
  refine (isClosed_iInter fun i ↦ isClosed_le (continuous_const.add hbuf)
      (continuous_const.add ((continuous_apply i).comp hXv))).inter
    (isClosed_iInter fun i ↦ isClosed_le
      (continuous_const.add ((continuous_apply i).comp hXv))
      (continuous_const.sub hbuf))

private theorem convex_affineBufferedSet (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) {c ρ : ℝ} (hρ : 0 ≤ ρ) :
    Convex ℝ {u : Fin n → ℝ | qcPrev + u ∈ Set.Icc qMin qMax ∧
      vt + Xhat *ᵥ u ∈
        Set.Icc (vMin + (c + ρ * l2Norm u) • (1 : Fin n → ℝ))
          (vMax - (c + ρ * l2Norm u) • (1 : Fin n → ℝ))} := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  have hnorm : l2Norm (a • u₁ + b • u₂) ≤ a * l2Norm u₁ + b * l2Norm u₂ := by
    calc
      l2Norm (a • u₁ + b • u₂) ≤ l2Norm (a • u₁) + l2Norm (b • u₂) := l2Norm_add_le _ _
      _ = a * l2Norm u₁ + b * l2Norm u₂ := by
        rw [l2Norm_smul, l2Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hbuf : c + ρ * l2Norm (a • u₁ + b • u₂) ≤
      a * (c + ρ * l2Norm u₁) + b * (c + ρ * l2Norm u₂) := by
    have hmul := mul_le_mul_of_nonneg_left hnorm hρ
    have hc : c = a * c + b * c := by linear_combination -c * hab
    linarith
  have hqcomb : qcPrev + (a • u₁ + b • u₂) = a • (qcPrev + u₁) + b • (qcPrev + u₂) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -qcPrev i * hab
  have hvcomb : vt + Xhat *ᵥ (a • u₁ + b • u₂) =
      a • (vt + Xhat *ᵥ u₁) + b • (vt + Xhat *ᵥ u₂) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul, smul_eq_mul]
    linear_combination -vt i * hab
  refine ⟨by rw [hqcomb]; exact convex_Icc qMin qMax hu₁.1 hu₂.1 ha hb hab, ?_⟩
  rw [hvcomb]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := hu₁.2.1 i
    have h2 := hu₂.2.1 i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h1 h2 ⊢
    have hvmin : vMin i = a * vMin i + b * vMin i := by linear_combination -vMin i * hab
    nlinarith
  · have h1 := hu₁.2.2 i
    have h2 := hu₂.2.2 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one] at h1 h2 ⊢
    have hvmax : vMax i = a * vMax i + b * vMax i := by linear_combination -vMax i * hab
    nlinarith

/-- The zero-slack oracle feasible set is compact. -/
theorem isCompact_oracleFeasible (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat ρ δ : ℝ) :
    IsCompact {u : Fin n → ℝ | IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u} := by
  have heq : {u : Fin n → ℝ | IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u} =
      {u : Fin n → ℝ | qcPrev + u ∈ Set.Icc qMin qMax} ∩
      {u : Fin n → ℝ | vt + Xhat *ᵥ u ∈
        Set.Icc (vMin + oracleBuffer ηhat ρ δ u • (1 : Fin n → ℝ))
          (vMax - oracleBuffer ηhat ρ δ u • (1 : Fin n → ℝ))} := by
    ext u; simp [Set.mem_inter_iff]
  rw [heq]
  exact (isCompact_controlBox qMin qMax qcPrev).inter_right
    (isClosed_bufferedVoltageBox vMin vMax vt Xhat id (oracleBuffer ηhat ρ δ)
      continuous_id (continuous_oracleBuffer ηhat ρ δ))

/-- The zero-slack oracle feasible set is convex whenever $\rho \ge 0$. -/
theorem convex_oracleFeasible (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (δ : ℝ) :
    Convex ℝ {u : Fin n → ℝ | IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u} := by
  have heq : {u : Fin n → ℝ | IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u} =
      {u : Fin n → ℝ | qcPrev + u ∈ Set.Icc qMin qMax ∧
        vt + Xhat *ᵥ u ∈
          Set.Icc (vMin + ((ηhat + ρ * (1 / δ)) + ρ * l2Norm u) • (1 : Fin n → ℝ))
            (vMax - ((ηhat + ρ * (1 / δ)) + ρ * l2Norm u) • (1 : Fin n → ℝ))} := by
    ext u
    simp only [Set.mem_ofPred_eq, isOracleFeasible_iff, oracleBuffer_def]
    have hring : ηhat + ρ * (1 / δ + l2Norm u) = (ηhat + ρ * (1 / δ)) + ρ * l2Norm u := by ring
    rw [hring]
  rw [heq]
  exact convex_affineBufferedSet qMin qMax vMin vMax qcPrev vt Xhat hρ

/-- Existence of a global minimizer for the zero-slack oracle whenever its feasible set is
nonempty. -/
theorem exists_oracle_minimizer (Pv Pu : Matrix (Fin n) (Fin n) ℝ)
    (vnom qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat ρ δ : ℝ)
    (hne : {u : Fin n → ℝ |
      IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u}.Nonempty) :
    ∃ u : Fin n → ℝ,
      IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u ∧
      ∀ u' : Fin n → ℝ,
        IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u' →
        oracleObjective Pv Pu vnom vt Xhat u ≤ oracleObjective Pv Pu vnom vt Xhat u' :=
  (isCompact_oracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ).exists_isMinOn hne
    (continuous_oracleObjective Pv Pu vnom vt Xhat).continuousOn

/-- The known-$\eta^\star$ zero-slack oracle feasible set is compact. -/
theorem isCompact_knownEtaOracleFeasible (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηstar ρ : ℝ) :
    IsCompact {u : Fin n → ℝ |
      IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ u} := by
  have heq : {u : Fin n → ℝ |
        IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ u} =
      {u : Fin n → ℝ | qcPrev + u ∈ Set.Icc qMin qMax} ∩
      {u : Fin n → ℝ | vt + Xhat *ᵥ u ∈
        Set.Icc (vMin + (ηstar + ρ * l2Norm u) • (1 : Fin n → ℝ))
          (vMax - (ηstar + ρ * l2Norm u) • (1 : Fin n → ℝ))} := by
    ext u; simp [Set.mem_inter_iff]
  rw [heq]
  exact (isCompact_controlBox qMin qMax qcPrev).inter_right
    (isClosed_bufferedVoltageBox vMin vMax vt Xhat id (fun u ↦ ηstar + ρ * l2Norm u)
      continuous_id (continuous_const.add (continuous_const.mul continuous_l2Norm)))

/-- The known-$\eta^\star$ zero-slack oracle feasible set is convex whenever $\rho \ge 0$. -/
theorem convex_knownEtaOracleFeasible (qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηstar : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Convex ℝ {u : Fin n → ℝ |
      IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ u} := by
  have heq : {u : Fin n → ℝ |
        IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ u} =
      {u : Fin n → ℝ | qcPrev + u ∈ Set.Icc qMin qMax ∧
        vt + Xhat *ᵥ u ∈
          Set.Icc (vMin + (ηstar + ρ * l2Norm u) • (1 : Fin n → ℝ))
            (vMax - (ηstar + ρ * l2Norm u) • (1 : Fin n → ℝ))} := by
    ext u; simp
  rw [heq]
  exact convex_affineBufferedSet qMin qMax vMin vMax qcPrev vt Xhat hρ

/-- Existence of a global minimizer for the known-$\eta^\star$ zero-slack oracle whenever its
feasible set is nonempty. -/
theorem exists_knownEtaOracle_minimizer (Pv Pu : Matrix (Fin n) (Fin n) ℝ)
    (vnom qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηstar ρ : ℝ)
    (hne : {u : Fin n → ℝ |
      IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ u}.Nonempty) :
    ∃ u : Fin n → ℝ,
      IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ u ∧
      ∀ u' : Fin n → ℝ,
        IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ u' →
        oracleObjective Pv Pu vnom vt Xhat u ≤ oracleObjective Pv Pu vnom vt Xhat u' :=
  (isCompact_knownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ).exists_isMinOn
    hne (continuous_oracleObjective Pv Pu vnom vt Xhat).continuousOn

private theorem exists_large_slack (vMin vMax vt : Fin n → ℝ) (Xhat : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (b : ℝ) :
    ∃ ξ : ℝ, 0 ≤ ξ ∧
      vt + Xhat *ᵥ u ∈
        Set.Icc (vMin + (b - ξ) • (1 : Fin n → ℝ)) (vMax - (b - ξ) • (1 : Fin n → ℝ)) := by
  let g : Fin n → ℝ :=
    fun j ↦ |vMin j - (vt j + (Xhat *ᵥ u) j)| + |(vt j + (Xhat *ᵥ u) j) - vMax j|
  let ξ : ℝ := |b| + ∑ j : Fin n, g j
  have hg_nonneg : ∀ j : Fin n, 0 ≤ g j := fun j ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hξ_nonneg : 0 ≤ ξ := add_nonneg (abs_nonneg b) (Finset.sum_nonneg fun j _ ↦ hg_nonneg j)
  refine ⟨ξ, hξ_nonneg, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hterm : g i ≤ ∑ j : Fin n, g j :=
      Finset.single_le_sum (f := g) (fun j _ ↦ hg_nonneg j) (Finset.mem_univ i)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    dsimp only [ξ, g] at hterm ⊢
    linarith [le_abs_self b, le_abs_self (vMin i - (vt i + (Xhat *ᵥ u) i)),
      abs_nonneg ((vt i + (Xhat *ᵥ u) i) - vMax i)]
  · have hterm : g i ≤ ∑ j : Fin n, g j :=
      Finset.single_le_sum (f := g) (fun j _ ↦ hg_nonneg j) (Finset.mem_univ i)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    dsimp only [ξ, g] at hterm ⊢
    linarith [le_abs_self b, le_abs_self ((vt i + (Xhat *ᵥ u) i) - vMax i),
      abs_nonneg (vMin i - (vt i + (Xhat *ᵥ u) i))]

/-- The slack-regularized oracle is always feasible whenever $\underline{q} \preceq \overline{q}$.
-/
theorem exists_slackOracle_feasible {qMin qMax : Fin n → ℝ} (vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat ρ δ : ℝ) (hq : ∀ i, qMin i ≤ qMax i) :
    ∃ (u : Fin n → ℝ) (ξ : ℝ),
      IsSlackOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u ξ := by
  let u₀ : Fin n → ℝ := qMin - qcPrev
  obtain ⟨ξ₀, hξ₀, hv₀⟩ := exists_large_slack vMin vMax vt Xhat u₀ (oracleBuffer ηhat ρ δ u₀)
  refine ⟨u₀, ξ₀, hξ₀, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, hv₀⟩
  · simp [u₀]
  · simpa [u₀] using hq i

private theorem exists_slack_minimizer_general {Pv Pu : Matrix (Fin n) (Fin n) ℝ}
    (vnom qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) {β : ℝ} (buf : (Fin n → ℝ) → ℝ)
    (hbuf : Continuous buf) (hPv : Pv.PosSemidef) (hPu : Pu.PosSemidef) (hβ : 0 < β)
    (hq : ∀ i, qMin i ≤ qMax i) :
    ∃ p : (Fin n → ℝ) × ℝ,
      (0 ≤ p.2 ∧ qcPrev + p.1 ∈ Set.Icc qMin qMax ∧
        vt + Xhat *ᵥ p.1 ∈
          Set.Icc (vMin + (buf p.1 - p.2) • (1 : Fin n → ℝ))
            (vMax - (buf p.1 - p.2) • (1 : Fin n → ℝ))) ∧
      ∀ q : (Fin n → ℝ) × ℝ,
        (0 ≤ q.2 ∧ qcPrev + q.1 ∈ Set.Icc qMin qMax ∧
          vt + Xhat *ᵥ q.1 ∈
            Set.Icc (vMin + (buf q.1 - q.2) • (1 : Fin n → ℝ))
              (vMax - (buf q.1 - q.2) • (1 : Fin n → ℝ))) →
        slackOracleObjective Pv Pu vnom vt Xhat β p.1 p.2 ≤
          slackOracleObjective Pv Pu vnom vt Xhat β q.1 q.2 := by
  let u₀ : Fin n → ℝ := qMin - qcPrev
  obtain ⟨ξ₀, hξ₀, hv₀⟩ := exists_large_slack vMin vMax vt Xhat u₀ (buf u₀)
  have hu₀ : qcPrev + u₀ ∈ Set.Icc qMin qMax := ⟨fun i ↦ by simp [u₀], fun i ↦ by
    simpa [u₀] using hq i⟩
  let C : ℝ := slackOracleObjective Pv Pu vnom vt Xhat β u₀ ξ₀
  have hObj_nonneg : ∀ u : Fin n → ℝ, 0 ≤ oracleObjective Pv Pu vnom vt Xhat u := fun u ↦ by
    rw [oracleObjective_def, voltageStageCost_def]
    exact add_nonneg (quadNormSq_nonneg hPv _) (quadNormSq_nonneg hPu _)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]; rw [slackOracleObjective_def]
    exact add_nonneg (hObj_nonneg u₀) (mul_nonneg (le_of_lt hβ) (sq_nonneg ξ₀))
  let M : ℝ := Real.sqrt (C / β)
  have hξ₀_le_M : ξ₀ ≤ M := by
    have hβξ : β * ξ₀ ^ 2 ≤ C := by
      have h0 := hObj_nonneg u₀
      dsimp [C]
      rw [slackOracleObjective_def]
      linarith
    have hsq : ξ₀ ^ 2 ≤ C / β := (le_div_iff₀ hβ).mpr (by linarith)
    calc
      ξ₀ = Real.sqrt (ξ₀ ^ 2) := (Real.sqrt_sq hξ₀).symm
      _ ≤ Real.sqrt (C / β) := Real.sqrt_le_sqrt hsq
  let S : Set ((Fin n → ℝ) × ℝ) :=
    {p | 0 ≤ p.2 ∧ qcPrev + p.1 ∈ Set.Icc qMin qMax ∧
      vt + Xhat *ᵥ p.1 ∈
        Set.Icc (vMin + (buf p.1 - p.2) • (1 : Fin n → ℝ))
          (vMax - (buf p.1 - p.2) • (1 : Fin n → ℝ))}
  let K : Set ((Fin n → ℝ) × ℝ) := S ∩ {p | p.2 ≤ M}
  have hK_compact : IsCompact K := by
    have hbox : IsCompact ({u : Fin n → ℝ | qcPrev + u ∈ Set.Icc qMin qMax} ×ˢ Set.Icc 0 M) :=
      (isCompact_controlBox qMin qMax qcPrev).prod isCompact_Icc
    have hK_eq : K = ({u : Fin n → ℝ | qcPrev + u ∈ Set.Icc qMin qMax} ×ˢ Set.Icc 0 M) ∩
        {p : (Fin n → ℝ) × ℝ | vt + Xhat *ᵥ p.1 ∈
          Set.Icc (vMin + (buf p.1 - p.2) • (1 : Fin n → ℝ))
            (vMax - (buf p.1 - p.2) • (1 : Fin n → ℝ))} := by
      ext ⟨u, ξ⟩
      simp only [K, S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
      tauto
    rw [hK_eq]
    exact hbox.inter_right
      (isClosed_bufferedVoltageBox vMin vMax vt Xhat Prod.fst
        (fun p : (Fin n → ℝ) × ℝ ↦ buf p.1 - p.2)
        continuous_fst ((hbuf.comp continuous_fst).sub continuous_snd))
  have hmem0 : (u₀, ξ₀) ∈ K := ⟨⟨hξ₀, hu₀, hv₀⟩, hξ₀_le_M⟩
  have hK_ne : K.Nonempty := ⟨(u₀, ξ₀), hmem0⟩
  obtain ⟨p, hpK, hpmin⟩ := hK_compact.exists_isMinOn hK_ne
    (continuous_slackOracleObjective Pv Pu vnom vt Xhat β).continuousOn
  refine ⟨p, hpK.1, fun q hqS ↦ ?_⟩
  by_cases hqM : q.2 ≤ M
  · exact hpmin ⟨hqS, hqM⟩
  · have hMlt : M < q.2 := lt_of_not_ge hqM
    have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
    have hMsq : M ^ 2 < q.2 ^ 2 := by nlinarith
    have hCdiv : M ^ 2 = C / β := Real.sq_sqrt (div_nonneg hC_nonneg (le_of_lt hβ))
    have hCq : C < β * q.2 ^ 2 := by
      have hlt : C / β < q.2 ^ 2 := hCdiv ▸ hMsq
      exact (div_lt_iff₀ hβ).mp hlt |> fun h ↦ by linarith
    have hpC : slackOracleObjective Pv Pu vnom vt Xhat β p.1 p.2 ≤ C := hpmin hmem0
    have hq_ge : β * q.2 ^ 2 ≤ slackOracleObjective Pv Pu vnom vt Xhat β q.1 q.2 := by
      rw [slackOracleObjective_def]; linarith [hObj_nonneg q.1]
    linarith

/-- Existence of a global minimizer $(u, \xi)$ for the slack-regularized oracle whenever
$P_v, P_u \succeq 0$, $\beta > 0$, and $\underline{q} \preceq \overline{q}$. -/
theorem exists_slackOracle_minimizer {Pv Pu : Matrix (Fin n) (Fin n) ℝ}
    (vnom qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat ρ δ : ℝ) {β : ℝ}
    (hPv : Pv.PosSemidef) (hPu : Pu.PosSemidef) (hβ : 0 < β) (hq : ∀ i, qMin i ≤ qMax i) :
    ∃ p : (Fin n → ℝ) × ℝ,
      IsSlackOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ p.1 p.2 ∧
      ∀ q : (Fin n → ℝ) × ℝ,
        IsSlackOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ q.1 q.2 →
        slackOracleObjective Pv Pu vnom vt Xhat β p.1 p.2 ≤
          slackOracleObjective Pv Pu vnom vt Xhat β q.1 q.2 :=
  exists_slack_minimizer_general vnom qMin qMax vMin vMax qcPrev vt Xhat
    (oracleBuffer ηhat ρ δ) (continuous_oracleBuffer ηhat ρ δ) hPv hPu hβ hq

/-- The known-$\eta^\star$ slack-regularized oracle is always feasible whenever
$\underline{q} \preceq \overline{q}$. -/
theorem exists_knownEtaSlackOracle_feasible {qMin qMax : Fin n → ℝ}
    (vMin vMax qcPrev vt : Fin n → ℝ) (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηstar ρ : ℝ)
    (hq : ∀ i, qMin i ≤ qMax i) :
    ∃ (u : Fin n → ℝ) (ξ : ℝ),
      IsKnownEtaSlackOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ u ξ := by
  let u₀ : Fin n → ℝ := qMin - qcPrev
  obtain ⟨ξ₀, hξ₀, hv₀⟩ := exists_large_slack vMin vMax vt Xhat u₀ (ηstar + ρ * l2Norm u₀)
  refine ⟨u₀, ξ₀, hξ₀, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, hv₀⟩
  · simp [u₀]
  · simpa [u₀] using hq i

/-- Existence of a global minimizer $(u, \xi)$ for the known-$\eta^\star$ slack-regularized oracle
whenever $P_v, P_u \succeq 0$, $\beta > 0$, and $\underline{q} \preceq \overline{q}$. -/
theorem exists_knownEtaSlackOracle_minimizer {Pv Pu : Matrix (Fin n) (Fin n) ℝ}
    (vnom qMin qMax vMin vMax qcPrev vt : Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηstar ρ : ℝ) {β : ℝ}
    (hPv : Pv.PosSemidef) (hPu : Pu.PosSemidef) (hβ : 0 < β) (hq : ∀ i, qMin i ≤ qMax i) :
    ∃ p : (Fin n → ℝ) × ℝ,
      IsKnownEtaSlackOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ p.1 p.2 ∧
      ∀ q : (Fin n → ℝ) × ℝ,
        IsKnownEtaSlackOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar ρ q.1 q.2 →
        slackOracleObjective Pv Pu vnom vt Xhat β p.1 p.2 ≤
          slackOracleObjective Pv Pu vnom vt Xhat β q.1 q.2 :=
  exists_slack_minimizer_general vnom qMin qMax vMin vMax qcPrev vt Xhat
    (fun u ↦ ηstar + ρ * l2Norm u)
    (continuous_const.add (continuous_const.mul continuous_l2Norm)) hPv hPu hβ hq

end MinimizerExistence

/-! ### 4. Theorem 3: Sufficient Conditions, Feasibility, and $\rho$-Robustness -/

section Theorem3
variable {n : ℕ}

/-- Convex upper bound on the tight robustness buffer: for $\rho \ge 0$ and $\delta > 0$,
$\hat\eta + \rho \sqrt{\frac{1}{\delta^2} + \|u\|_2^2} \le
\hat\eta + \rho \left(\frac{1}{\delta} + \|u\|_2\right)$. -/
theorem oracleBuffer_ge_tight_bound {ηhat ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (u : Fin n → ℝ) :
    ηhat + ρ * Real.sqrt (1 / δ ^ 2 + l2Norm u ^ 2) ≤ oracleBuffer ηhat ρ δ u := by
  rw [oracleBuffer_def]
  have h1 : Real.sqrt (1 / δ ^ 2 + l2Norm u ^ 2) ≤ 1 / δ + l2Norm u := by
    have hnonneg : 0 ≤ 1 / δ + l2Norm u :=
      add_nonneg (div_nonneg zero_le_one (le_of_lt hδ)) (l2Norm_nonneg u)
    rw [← Real.sqrt_sq hnonneg]
    refine Real.sqrt_le_sqrt ?_
    have hprod : 0 ≤ 2 * (1 / δ) * l2Norm u :=
      mul_nonneg (mul_nonneg zero_le_two (div_nonneg zero_le_one (le_of_lt hδ))) (l2Norm_nonneg u)
    have hring : (1 / δ + l2Norm u) ^ 2 = 1 / δ ^ 2 + l2Norm u ^ 2 + 2 * (1 / δ) * l2Norm u := by
      ring
    linarith
  linarith [mul_le_mul_of_nonneg_left h1 hρ]

/-- Concave maximization bound in the proof of Theorem 3: if
$\rho_X^2 + \delta^2 (\eta - \hat\eta)^2 \le \rho^2$ with $\rho \ge 0$, $\delta > 0$, and
$\rho_X \ge 0$, then
$\eta + \rho_X \|u\|_2 \le \hat\eta + \frac{1}{\delta}\sqrt{\rho^2 - \rho_X^2} + \rho_X \|u\|_2
\le \hat\eta + \rho \sqrt{\frac{1}{\delta^2} + \|u\|_2^2}$. -/
theorem perturbation_le_tight_bound {η ηhat ρ ρX δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hρX : 0 ≤ ρX) (hball : ρX ^ 2 + δ ^ 2 * (η - ηhat) ^ 2 ≤ ρ ^ 2) (u : Fin n → ℝ) :
    η + ρX * l2Norm u ≤ ηhat + (1 / δ) * Real.sqrt (ρ ^ 2 - ρX ^ 2) + ρX * l2Norm u ∧
      ηhat + (1 / δ) * Real.sqrt (ρ ^ 2 - ρX ^ 2) + ρX * l2Norm u ≤
        ηhat + ρ * Real.sqrt (1 / δ ^ 2 + l2Norm u ^ 2) := by
  have hsub_nonneg : 0 ≤ ρ ^ 2 - ρX ^ 2 := by
    have : 0 ≤ δ ^ 2 * (η - ηhat) ^ 2 := mul_nonneg (sq_nonneg δ) (sq_nonneg _)
    linarith
  constructor
  · have h1 : (δ * (η - ηhat)) ^ 2 ≤ ρ ^ 2 - ρX ^ 2 := by
      calc
        (δ * (η - ηhat)) ^ 2 = δ ^ 2 * (η - ηhat) ^ 2 := by ring
        _ ≤ ρ ^ 2 - ρX ^ 2 := by linarith
    have h2 : δ * (η - ηhat) ≤ Real.sqrt (ρ ^ 2 - ρX ^ 2) := by
      calc
        δ * (η - ηhat) ≤ |δ * (η - ηhat)| := le_abs_self _
        _ = Real.sqrt ((δ * (η - ηhat)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (ρ ^ 2 - ρX ^ 2) := Real.sqrt_le_sqrt h1
    have h3 : η - ηhat ≤ (1 / δ) * Real.sqrt (ρ ^ 2 - ρX ^ 2) := by
      have := mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one (le_of_lt hδ))
      have hcancel : (1 / δ) * (δ * (η - ηhat)) = η - ηhat := by field_simp [ne_of_gt hδ]
      linarith
    linarith
  · have hcs :
        ((1 / δ) * Real.sqrt (ρ ^ 2 - ρX ^ 2) + ρX * l2Norm u) ^ 2 ≤
          (ρ * Real.sqrt (1 / δ ^ 2 + l2Norm u ^ 2)) ^ 2 := by
      have hsq1 : Real.sqrt (ρ ^ 2 - ρX ^ 2) ^ 2 = ρ ^ 2 - ρX ^ 2 := Real.sq_sqrt hsub_nonneg
      have hsq2 : Real.sqrt (1 / δ ^ 2 + l2Norm u ^ 2) ^ 2 = 1 / δ ^ 2 + l2Norm u ^ 2 :=
        Real.sq_sqrt (add_nonneg (div_nonneg zero_le_one (sq_nonneg δ)) (sq_nonneg _))
      have hdiff :
          (ρ * Real.sqrt (1 / δ ^ 2 + l2Norm u ^ 2)) ^ 2 -
            ((1 / δ) * Real.sqrt (ρ ^ 2 - ρX ^ 2) + ρX * l2Norm u) ^ 2 =
            ((1 / δ) * ρX - l2Norm u * Real.sqrt (ρ ^ 2 - ρX ^ 2)) ^ 2 := by
        calc
          (ρ * Real.sqrt (1 / δ ^ 2 + l2Norm u ^ 2)) ^ 2 -
              ((1 / δ) * Real.sqrt (ρ ^ 2 - ρX ^ 2) + ρX * l2Norm u) ^ 2
            = ρ ^ 2 * Real.sqrt (1 / δ ^ 2 + l2Norm u ^ 2) ^ 2 -
                ((1 / δ ^ 2) * Real.sqrt (ρ ^ 2 - ρX ^ 2) ^ 2 +
                  2 * (1 / δ) * Real.sqrt (ρ ^ 2 - ρX ^ 2) * ρX * l2Norm u +
                  ρX ^ 2 * l2Norm u ^ 2) := by ring
          _ = ρ ^ 2 * (1 / δ ^ 2 + l2Norm u ^ 2) -
                ((1 / δ ^ 2) * (ρ ^ 2 - ρX ^ 2) +
                  2 * (1 / δ) * Real.sqrt (ρ ^ 2 - ρX ^ 2) * ρX * l2Norm u +
                  ρX ^ 2 * l2Norm u ^ 2) := by rw [hsq1, hsq2]
          _ = (1 / δ ^ 2) * ρX ^ 2 -
                2 * (1 / δ) * ρX * l2Norm u * Real.sqrt (ρ ^ 2 - ρX ^ 2) +
                l2Norm u ^ 2 * (ρ ^ 2 - ρX ^ 2) := by ring
          _ = (1 / δ ^ 2) * ρX ^ 2 -
                2 * (1 / δ) * ρX * l2Norm u * Real.sqrt (ρ ^ 2 - ρX ^ 2) +
                l2Norm u ^ 2 * Real.sqrt (ρ ^ 2 - ρX ^ 2) ^ 2 := by rw [hsq1]
          _ = ((1 / δ) * ρX - l2Norm u * Real.sqrt (ρ ^ 2 - ρX ^ 2)) ^ 2 := by ring
      linarith [sq_nonneg ((1 / δ) * ρX - l2Norm u * Real.sqrt (ρ ^ 2 - ρX ^ 2))]
    have hnonnegL : 0 ≤ (1 / δ) * Real.sqrt (ρ ^ 2 - ρX ^ 2) + ρX * l2Norm u :=
      add_nonneg (mul_nonneg (div_nonneg zero_le_one (le_of_lt hδ)) (Real.sqrt_nonneg _))
        (mul_nonneg hρX (l2Norm_nonneg u))
    have hnonnegR : 0 ≤ ρ * Real.sqrt (1 / δ ^ 2 + l2Norm u ^ 2) :=
      mul_nonneg hρ (Real.sqrt_nonneg _)
    have habs := sq_le_sq.mp hcs
    rw [abs_of_nonneg hnonnegL, abs_of_nonneg hnonnegR] at habs
    linarith

/-- Buffer upper bound in the proof of Theorem 3: for $\hat\eta \le \bar\eta$,
$q^c, q^c_{\mathrm{prev}} \in [\underline{q}, \overline{q}]$, $\delta > 0$, and $\epsilon > 0$,
we have $k = \hat\eta + \rho (1/\delta + \|q^c - q^c_{\mathrm{prev}}\|_2) \le
\bar\eta + \epsilon$. -/
theorem oracleBuffer_le_etamax_add_eps {ηhat ηmax δ ε : ℝ} {qMin qMax qc qcPrev : Fin n → ℝ}
    (hη : ηhat ≤ ηmax) (hδ : 0 < δ) (hε : 0 < ε)
    (hqc : qc ∈ Set.Icc qMin qMax) (hqcPrev : qcPrev ∈ Set.Icc qMin qMax) :
    oracleBuffer ηhat (robustnessMargin δ ε qMin qMax) δ (qc - qcPrev) ≤ ηmax + ε := by
  rw [oracleBuffer_def, robustnessMargin_def]
  have hu : l2Norm (qc - qcPrev) ≤ l2Norm (qMax - qMin) :=
    l2Norm_sub_le_of_mem_Icc hqc hqcPrev
  have hden : 0 < 1 + δ * l2Norm (qMax - qMin) := by
    linarith [mul_nonneg (le_of_lt hδ) (l2Norm_nonneg (qMax - qMin))]
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  have hterm :
      (δ * ε) / (1 + δ * l2Norm (qMax - qMin)) * (1 / δ + l2Norm (qc - qcPrev)) ≤ ε := by
    calc
      (δ * ε) / (1 + δ * l2Norm (qMax - qMin)) * (1 / δ + l2Norm (qc - qcPrev))
        ≤ (δ * ε) / (1 + δ * l2Norm (qMax - qMin)) * (1 / δ + l2Norm (qMax - qMin)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right hu (1 / δ)) ?_
          exact le_of_lt (div_pos (mul_pos hδ hε) hden)
      _ = ε * ((1 + δ * l2Norm (qMax - qMin)) / (1 + δ * l2Norm (qMax - qMin))) := by
        field_simp [hδ0, ne_of_gt hden]
      _ = ε := by rw [div_self (ne_of_gt hden), mul_one]
  linarith

/-- **Theorem 3 (Feasibility)**: Under Assumption 3, if $\hat{X} \in \mathcal{X}$,
$\hat\eta \in [0, \bar\eta]$, $q^c_{\mathrm{prev}} \in [\underline{q}, \overline{q}]$, and
$v(t) - \hat{X} q^c_{\mathrm{prev}} \in \mathcal{V}^{\mathrm{par}}$, then the zero-slack
predictive control oracle is feasible for $\delta > 0$. -/
theorem thm_oracle_feasible {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {Xhat : Matrix (Fin n) (Fin n) ℝ}
    {vpar : ℕ → Fin n → ℝ} {qMin qMax vMin vMax qcPrev vt : Fin n → ℝ}
    {ηhat ηmax δ ε : ℝ}
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hXhat : Xhat ∈ 𝒳) (hηhat : ηhat ∈ Set.Icc 0 ηmax)
    (hqcPrev : qcPrev ∈ Set.Icc qMin qMax)
    (hvparPrev : vt - Xhat *ᵥ qcPrev ∈ 𝒱par)
    (hδ : 0 < δ) :
    ∃ u : Fin n → ℝ,
      IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat
        (robustnessMargin δ ε qMin qMax) δ u := by
  obtain ⟨_, _, _, hε, hfeas⟩ :=
    (hasRobustFeasibleControl_iff 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε).mp hAs3
  obtain ⟨qc, hqc_mem, hqc_v⟩ := hfeas (vt - Xhat *ᵥ qcPrev) hvparPrev Xhat hXhat
  refine ⟨qc - qcPrev, ?_, ?_⟩
  · simpa using hqc_mem
  · have hv_eq : vt + Xhat *ᵥ (qc - qcPrev) = Xhat *ᵥ qc + (vt - Xhat *ᵥ qcPrev) := by
      ext i; simp [mulVec_sub]; ring
    rw [hv_eq]
    have hbuf :
        oracleBuffer ηhat (robustnessMargin δ ε qMin qMax) δ (qc - qcPrev) ≤ ηmax + ε :=
      oracleBuffer_le_etamax_add_eps hηhat.2 hδ hε hqc_mem hqcPrev
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := hqc_v.1 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hi ⊢
      linarith
    · have hi := hqc_v.2 i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hi ⊢
      linarith

/-- Feasibility of the zero-slack oracle at every step $t \in \mathbb{N}$ (including $t = 0$) from
membership in the repaired consistent set `consistentSetInit`. -/
theorem thm_oracle_feasible_of_mem_consistentSetInit {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {Xhat : Matrix (Fin n) (Fin n) ℝ}
    {vpar v u qc : ℕ → Fin n → ℝ} {qMin qMax vMin vMax : Fin n → ℝ}
    {ηhat ηmax δ ε : ℝ} {t : ℕ}
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hP : (Xhat, ηhat) ∈ consistentSetInit 𝒳 𝒱par ηmax t v u qc)
    (hqc : qc t ∈ Set.Icc qMin qMax) (hδ : 0 < δ) :
    ∃ ut : Fin n → ℝ,
      IsOracleFeasible qMin qMax vMin vMax (qc t) (v t) Xhat ηhat
        (robustnessMargin δ ε qMin qMax) δ ut := by
  obtain ⟨hXhat, hη0, hη1, hinit, hstep⟩ := mem_consistentSetInit.mp hP
  have hvpar : v t - Xhat *ᵥ qc t ∈ 𝒱par := by
    cases t with
    | zero => exact hinit
    | succ m => exact (hstep m (Nat.lt_succ_self m)).2
  exact thm_oracle_feasible hAs3 hXhat ⟨hη0, hη1⟩ hqc hvpar hδ

/-- Feasibility of the zero-slack oracle at every positive step $t > 0$ from membership in the
literal consistent set `consistentSet`. -/
theorem thm_oracle_feasible_of_pos {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {Xhat : Matrix (Fin n) (Fin n) ℝ}
    {vpar v u qc : ℕ → Fin n → ℝ} {qMin qMax vMin vMax : Fin n → ℝ}
    {ηhat ηmax δ ε : ℝ} {t : ℕ} (ht : 0 < t)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hP : (Xhat, ηhat) ∈ consistentSet 𝒳 𝒱par ηmax t v u qc)
    (hqc : qc t ∈ Set.Icc qMin qMax) (hδ : 0 < δ) :
    ∃ ut : Fin n → ℝ,
      IsOracleFeasible qMin qMax vMin vMax (qc t) (v t) Xhat ηhat
        (robustnessMargin δ ε qMin qMax) δ ut := by
  obtain ⟨hXhat, hη0, hη1, hstep⟩ := mem_consistentSet.mp hP
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt ht)
  exact thm_oracle_feasible hAs3 hXhat ⟨hη0, hη1⟩ hqc (hstep m (Nat.lt_succ_self m)).2 hδ

/-- **Theorem 3 ($\rho$-Robustness)**: Any feasible control $u$ of the zero-slack oracle keeps
$v(t) + X u + w(t) \in [\underline{v}, \overline{v}]$ for every
$(X, \eta) \in \mathcal{X} \times [0, \bar\eta]$ with
$\|(X, \eta) - (\hat{X}, \hat\eta)\|_{\triangle, \delta} \le \rho$ and $\|w(t)\|_\infty \le \eta$.
-/
theorem thm_oracle_robust {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {Xstar Xhat X : Matrix (Fin n) (Fin n) ℝ}
    {qMin qMax vMin vMax qcPrev vt u wt : Fin n → ℝ}
    {ηhat η ηmax ρ δ : ℝ}
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hXhat : Xhat ∈ 𝒳) (hX : X ∈ 𝒳) (hη : η ∈ Set.Icc 0 ηmax)
    (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hfeas : IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u)
    (hdist : triDeltaNorm δ (X - Xhat) (η - ηhat) ≤ ρ)
    (hw : ‖wt‖ ≤ η) :
    vt + X *ᵥ u + wt ∈ Set.Icc vMin vMax := by
  have hfeas' := (isOracleFeasible_iff qMin qMax vMin vMax qcPrev vt Xhat ηhat ρ δ u).mp hfeas
  let ρX := triNorm (X - Xhat)
  have hρX_nonneg : 0 ≤ ρX := triNorm_nonneg (X - Xhat)
  have hsymm : (X - Xhat).IsSymm :=
    (isSymm_of_mem_modelSet hAs2 hX).sub (isSymm_of_mem_modelSet hAs2 hXhat)
  have hXu := lemma_tri_norm hsymm u hρX_nonneg (le_refl ρX)
  have hw_bounds := (norm_le_iff_neg_smul_one_le_and_le_smul_one hη.1).mp hw
  have hball : ρX ^ 2 + δ ^ 2 * (η - ηhat) ^ 2 ≤ ρ ^ 2 := by
    have hsq : triDeltaNorm δ (X - Xhat) (η - ηhat) ^ 2 ≤ ρ ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (triDeltaNorm_nonneg δ (X - Xhat) (η - ηhat)), abs_of_nonneg hρ]
        exact hdist)
    rw [sq_triDeltaNorm, ← sq_triNorm] at hsq
    dsimp [ρX]
    linarith
  have hpert := perturbation_le_tight_bound hρ hδ hρX_nonneg hball u
  have hbuf := oracleBuffer_ge_tight_bound hρ hδ u (ηhat := ηhat)
  have hmargin : 0 ≤ oracleBuffer ηhat ρ δ u - ρX * l2Norm u - η := by
    linarith [hpert.1, hpert.2, hbuf]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := hfeas'.2.1 i
    have h2 := hXu.1 i
    have h3 := hw_bounds.1 i
    have hdecomp :
        (vt + X *ᵥ u + wt) i = vt i + (Xhat *ᵥ u) i + ((X - Xhat) *ᵥ u) i + wt i := by
      simp [sub_mulVec]
    rw [hdecomp]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h1 h2 h3
    linarith
  · have h1 := hfeas'.2.2 i
    have h2 := hXu.2 i
    have h3 := hw_bounds.2 i
    have hdecomp :
        (vt + X *ᵥ u + wt) i = vt i + (Xhat *ᵥ u) i + ((X - Xhat) *ᵥ u) i + wt i := by
      simp [sub_mulVec]
    rw [hdecomp]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one] at h1 h2 h3
    linarith

/-- **Theorem 3** (`\label{thm:oracle}`, combined feasibility, global minimizer existence, and
$\rho$-robustness): Under Assumptions 2 and 3, for any consistent
$(\hat{X}, \hat\eta) \in \mathcal{X} \times [0, \bar\eta]$ with
$q^c_{\mathrm{prev}} \in [\underline{q}, \overline{q}]$ and
$v(t) - \hat{X} q^c_{\mathrm{prev}} \in \mathcal{V}^{\mathrm{par}}$, the zero-slack oracle is
feasible, attains a global minimizer for every cost pair $(P_v, P_u)$ and nominal voltage
$v^{\mathrm{nom}}$, and every feasible action guarantees one-step voltage stability for all
$(X, \eta)$ within $\rho$ under $\|\cdot\|_{\triangle, \delta}$. -/
theorem thm_oracle {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {Xstar Xhat : Matrix (Fin n) (Fin n) ℝ}
    {vpar : ℕ → Fin n → ℝ} {qMin qMax vMin vMax qcPrev vt : Fin n → ℝ}
    {ηhat ηmax δ ε : ℝ}
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hXhat : Xhat ∈ 𝒳) (hηhat : ηhat ∈ Set.Icc 0 ηmax)
    (hqcPrev : qcPrev ∈ Set.Icc qMin qMax)
    (hvparPrev : vt - Xhat *ᵥ qcPrev ∈ 𝒱par)
    (hδ : 0 < δ) :
    (∃ u : Fin n → ℝ,
      IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat
        (robustnessMargin δ ε qMin qMax) δ u) ∧
    (∀ (Pv Pu : Matrix (Fin n) (Fin n) ℝ) (vnom : Fin n → ℝ),
      ∃ u : Fin n → ℝ,
        IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat
          (robustnessMargin δ ε qMin qMax) δ u ∧
        ∀ u' : Fin n → ℝ,
          IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat
            (robustnessMargin δ ε qMin qMax) δ u' →
          oracleObjective Pv Pu vnom vt Xhat u ≤ oracleObjective Pv Pu vnom vt Xhat u') ∧
    ∀ u : Fin n → ℝ,
      IsOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηhat
        (robustnessMargin δ ε qMin qMax) δ u →
      ∀ X ∈ 𝒳, ∀ η ∈ Set.Icc 0 ηmax,
        triDeltaNorm δ (X - Xhat) (η - ηhat) ≤ robustnessMargin δ ε qMin qMax →
        ∀ wt : Fin n → ℝ, ‖wt‖ ≤ η →
          vt + X *ᵥ u + wt ∈ Set.Icc vMin vMax := by
  have hfeas := thm_oracle_feasible hAs3 hXhat hηhat hqcPrev hvparPrev hδ
  have hε := ((hasRobustFeasibleControl_iff 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε).mp hAs3).2.2.2.1
  refine ⟨hfeas,
    fun Pv Pu vnom ↦
      exists_oracle_minimizer Pv Pu vnom qMin qMax vMin vMax qcPrev vt Xhat ηhat
        (robustnessMargin δ ε qMin qMax) δ hfeas,
    fun _ hu _ hX _ hη hdist _ hw ↦
      thm_oracle_robust hAs2 hXhat hX hη
        (le_of_lt (robustnessMargin_pos hδ hε qMin qMax)) hδ hu hdist hw⟩

/-- Known-$\eta^\star$ counterpart of Theorem 3: combines feasibility, global minimizer
existence for every cost pair $(P_v, P_u)$ and nominal voltage $v^{\mathrm{nom}}$, and
$\rho$-robustness with respect to $\|\cdot\|_\triangle$ for
$\rho = \epsilon / \|\overline{q} - \underline{q}\|_2$. -/
theorem thm_oracle_known_eta {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {Xstar Xhat : Matrix (Fin n) (Fin n) ℝ}
    {vpar : ℕ → Fin n → ℝ} {qMin qMax vMin vMax qcPrev vt : Fin n → ℝ}
    {ηstar ηmax ε : ℝ}
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hXhat : Xhat ∈ 𝒳) (hηstar : ηstar ∈ Set.Icc 0 ηmax)
    (hqcPrev : qcPrev ∈ Set.Icc qMin qMax)
    (hvparPrev : vt - Xhat *ᵥ qcPrev ∈ 𝒱par)
    (hqRange : 0 < l2Norm (qMax - qMin)) :
    (∃ u : Fin n → ℝ,
      IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar
        (robustnessMarginKnown ε qMin qMax) u) ∧
    (∀ (Pv Pu : Matrix (Fin n) (Fin n) ℝ) (vnom : Fin n → ℝ),
      ∃ u : Fin n → ℝ,
        IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar
          (robustnessMarginKnown ε qMin qMax) u ∧
        ∀ u' : Fin n → ℝ,
          IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar
            (robustnessMarginKnown ε qMin qMax) u' →
          oracleObjective Pv Pu vnom vt Xhat u ≤ oracleObjective Pv Pu vnom vt Xhat u') ∧
    ∀ u : Fin n → ℝ,
      IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar
        (robustnessMarginKnown ε qMin qMax) u →
      ∀ X ∈ 𝒳,
        triNorm (X - Xhat) ≤ robustnessMarginKnown ε qMin qMax →
        ∀ wt : Fin n → ℝ, ‖wt‖ ≤ ηstar →
          vt + X *ᵥ u + wt ∈ Set.Icc vMin vMax := by
  obtain ⟨_, _, _, hε, hfeasAs3⟩ :=
    (hasRobustFeasibleControl_iff 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε).mp hAs3
  have hfeas : ∃ u : Fin n → ℝ,
      IsKnownEtaOracleFeasible qMin qMax vMin vMax qcPrev vt Xhat ηstar
        (robustnessMarginKnown ε qMin qMax) u := by
    obtain ⟨qc, hqc_mem, hqc_v⟩ := hfeasAs3 (vt - Xhat *ᵥ qcPrev) hvparPrev Xhat hXhat
    refine ⟨qc - qcPrev, by simpa using hqc_mem, ?_⟩
    have hv_eq : vt + Xhat *ᵥ (qc - qcPrev) = Xhat *ᵥ qc + (vt - Xhat *ᵥ qcPrev) := by
      ext i; simp [mulVec_sub]; ring
    rw [hv_eq]
    have hu : l2Norm (qc - qcPrev) ≤ l2Norm (qMax - qMin) :=
      l2Norm_sub_le_of_mem_Icc hqc_mem hqcPrev
    have hbuf :
        ηstar + robustnessMarginKnown ε qMin qMax * l2Norm (qc - qcPrev) ≤ ηmax + ε := by
      rw [robustnessMarginKnown_def]
      have h1 : (ε / l2Norm (qMax - qMin)) * l2Norm (qc - qcPrev) ≤
          (ε / l2Norm (qMax - qMin)) * l2Norm (qMax - qMin) :=
        mul_le_mul_of_nonneg_left hu (le_of_lt (div_pos hε hqRange))
      rw [div_mul_cancel₀ _ (ne_of_gt hqRange)] at h1
      linarith [hηstar.2]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := hqc_v.1 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hi ⊢
      linarith
    · have hi := hqc_v.2 i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hi ⊢
      linarith
  refine ⟨hfeas,
    fun Pv Pu vnom ↦
      exists_knownEtaOracle_minimizer Pv Pu vnom qMin qMax vMin vMax qcPrev vt Xhat ηstar
        (robustnessMarginKnown ε qMin qMax) hfeas,
    fun u hu X hX hdist wt hw ↦ ?_⟩
  have hu' :=
    (isKnownEtaOracleFeasible_iff qMin qMax vMin vMax qcPrev vt Xhat ηstar
      (robustnessMarginKnown ε qMin qMax) u).mp hu
  let ρ := robustnessMarginKnown ε qMin qMax
  have hρ : 0 ≤ ρ := le_of_lt (robustnessMarginKnown_pos hε hqRange)
  have hsymm : (X - Xhat).IsSymm :=
    (isSymm_of_mem_modelSet hAs2 hX).sub (isSymm_of_mem_modelSet hAs2 hXhat)
  have hXu := lemma_tri_norm hsymm u hρ hdist
  have hw_bounds := (norm_le_iff_neg_smul_one_le_and_le_smul_one hηstar.1).mp hw
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := hu'.2.1 i
    have h2 := hXu.1 i
    have h3 := hw_bounds.1 i
    have hdecomp :
        (vt + X *ᵥ u + wt) i = vt i + (Xhat *ᵥ u) i + ((X - Xhat) *ᵥ u) i + wt i := by
      simp [sub_mulVec]
    rw [hdecomp]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h1 h2 h3
    dsimp [ρ] at h2
    linarith
  · have h1 := hu'.2.2 i
    have h2 := hXu.2 i
    have h3 := hw_bounds.2 i
    have hdecomp :
        (vt + X *ᵥ u + wt) i = vt i + (Xhat *ᵥ u) i + ((X - Xhat) *ᵥ u) i + wt i := by
      simp [sub_mulVec]
    rw [hdecomp]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one] at h1 h2 h3
    dsimp [ρ] at h2
    linarith

end Theorem3

/-! ### 5. Initial-Step Counterexample for Theorem 3 at $t = 1$ -/

section FirstStepCounterexample

/-- Initial-step counterexample for Theorem 3 at the initial step when $q^c(0) \ne 0$: on
a genuine 1-bus radial tree (`Optimization.linDistFlowMatrix` with reactance $3/2$, giving
$X^\star_{00} = 3$) satisfying all standing Assumptions 1--3 and the exact linear dynamics, the
pair $(\hat{X}, 2)$ lies in `consistentSet` yet the zero-slack oracle at $(q^c(0), v(0))$ is
infeasible. -/
theorem not_isOracleFeasible_at_first_step_counterexample :
    let parent : Fin 1 → Option (Fin 1) := fun _ ↦ none
    let hacc : ∀ j : Fin 1, Acc (fun i k ↦ parent k = some i) j :=
      fun j ↦ Acc.intro j fun _ h ↦ absurd h (by simp [parent])
    let Xstar : Matrix (Fin 1) (Fin 1) ℝ := linDistFlowMatrix parent hacc (fun _ ↦ (3 / 2 : ℝ))
    let 𝒳 : Set (Matrix (Fin 1) (Fin 1) ℝ) := {X | X 0 0 ∈ Set.Icc (1 : ℝ) 3}
    let 𝒱par : Set (Fin 1 → ℝ) := Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)
    let qMin : Fin 1 → ℝ := fun _ ↦ -1
    let qMax : Fin 1 → ℝ := fun _ ↦ 1
    let vMin : Fin 1 → ℝ := fun _ ↦ -2
    let vMax : Fin 1 → ℝ := fun _ ↦ 7
    let vpar : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    let v : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then -3 else 0
    let u : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 1 else 0
    let qc : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then -1 else 0
    let Xhat : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    IsBoundedNoiseDiff vpar 0 2 ∧
      IsCompactConvexPsdModelSet 𝒳 Xstar ∧
      HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax 2 1 ∧
      qc 0 ∈ Set.Icc qMin qMax ∧
      (∀ t : ℕ, v t = Xstar *ᵥ qc t + vpar t) ∧
      (∀ t : ℕ, qc (t + 1) = qc t + u t) ∧
      (Xhat, (2 : ℝ)) ∈ consistentSet 𝒳 𝒱par 2 1 v u qc ∧
      ¬ ∃ ut : Fin 1 → ℝ,
        IsOracleFeasible qMin qMax vMin vMax (qc 0) (v 0) Xhat 2
          (robustnessMargin 1 1 qMin qMax) 1 ut := by
  intro parent hacc Xstar 𝒳 𝒱par qMin qMax vMin vMax vpar v u qc Xhat
  have hX00 : Xstar 0 0 = 3 := by
    rw [show Xstar 0 0 = 2 * ∑ k ∈ treeAncestors parent hacc 0 ∩ treeAncestors parent hacc 0,
      (3 / 2 : ℝ) from linDistFlowMatrix_apply parent hacc _ 0 0,
      treeAncestors_eq_of_parent_none hacc (i := (0 : Fin 1)) rfl]
    norm_num
  have h𝒳_img : 𝒳 = (fun c : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ c) '' Set.Icc (1 : ℝ) 3 := by
    ext X
    refine ⟨fun hX ↦ ⟨X 0 0, hX, by ext i j; fin_cases i; fin_cases j; rfl⟩, ?_⟩
    rintro ⟨c, hc, rfl⟩; exact hc
  have hAs1 : IsBoundedNoiseDiff vpar 0 2 := by
    rw [isBoundedNoiseDiff_iff]
    refine ⟨le_rfl, zero_le_two, fun t ↦ ?_⟩
    simp [vpar]
  have hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar := by
    rw [isCompactConvexPsdModelSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h𝒳_img]
      exact isCompact_Icc.image (continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_id)
    · intro X hX Y hY a b ha hb hab
      change a * X 0 0 + b * Y 0 0 ∈ Set.Icc (1 : ℝ) 3
      exact convex_Icc (1 : ℝ) 3 hX hY ha hb hab
    · intro X hX
      rw [mem_psdNonnegCone]
      refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_, fun i j ↦ ?_⟩
      · ext i j; fin_cases i; fin_cases j; rfl
      · simp only [star_trivial, dotProduct, mulVec, Fintype.sum_unique, Fin.default_eq_zero]
        have h1 : (0 : ℝ) ≤ X 0 0 := by linarith [hX.1]
        nlinarith [sq_nonneg (x 0)]
      · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]; linarith [hX.1]
    · simp only [𝒳, Set.mem_ofPred_eq, hX00, Set.mem_Icc]
      norm_num
  have hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax 2 1 := by
    rw [hasRobustFeasibleControl_iff]
    refine ⟨isCompact_Icc, convex_Icc _ _,
      fun t ↦ ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩, zero_lt_one,
      fun vp hvp X hX ↦ ⟨fun _ ↦ 1, ⟨fun _ ↦ by norm_num [qMin], fun _ ↦ by norm_num [qMax]⟩,
        ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩⟩
    · fin_cases i
      have h1 : (0 : ℝ) ≤ vp 0 := hvp.1 0
      have h2 : (1 : ℝ) ≤ X 0 0 := hX.1
      change (-2 : ℝ) + (2 + 1) * 1 ≤ (X *ᵥ fun _ ↦ 1) 0 + vp 0
      simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, mul_one]
      linarith
    · fin_cases i
      have h1 : vp 0 ≤ 1 := hvp.2 0
      have h2 : X 0 0 ≤ 3 := hX.2
      change (X *ᵥ fun _ ↦ 1) 0 + vp 0 ≤ 7 - (2 + 1) * 1
      simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, mul_one]
      linarith
  refine ⟨hAs1, hAs2, hAs3,
    ⟨fun _ ↦ by simp [qc, qMin], fun _ ↦ by simp [qc, qMax]⟩,
    fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · ext i; fin_cases i; cases t with
    | zero => simp [v, qc, vpar, mulVec, dotProduct, hX00]
    | succ k => simp [v, qc, vpar, mulVec, dotProduct]
  · ext i; fin_cases i; cases t with
    | zero => simp [qc, u]
    | succ k => simp [qc, u]
  · rw [mem_consistentSet]
    refine ⟨⟨by norm_num [Xhat], by norm_num [Xhat]⟩, zero_le_two, le_rfl, fun t ht ↦ ?_⟩
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    refine ⟨?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg zero_le_two]
      intro i; fin_cases i
      simp [v, u, Xhat, mulVec, dotProduct]
      norm_num
    · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        (fin_cases i; simp [v, qc, Xhat, mulVec, dotProduct])
  · rintro ⟨ut, hfeas⟩
    obtain ⟨hq, hv⟩ :=
      (isOracleFeasible_iff qMin qMax vMin vMax (qc 0) (v 0) Xhat 2
        (robustnessMargin 1 1 qMin qMax) 1 ut).mp hfeas
    have hut_le : ut 0 ≤ 2 := by
      have := hq.2 0
      simp [qc, qMax] at this
      linarith
    have hv1 := hv.1 0
    have hbuf_pos :
        2 < oracleBuffer 2 (robustnessMargin 1 1 qMin qMax) 1 ut := by
      rw [oracleBuffer_def]
      have hρ := robustnessMargin_pos zero_lt_one zero_lt_one qMin qMax
      have hu0 : 0 ≤ l2Norm ut := l2Norm_nonneg ut
      have : 0 < robustnessMargin 1 1 qMin qMax * (1 / 1 + l2Norm ut) :=
        mul_pos hρ (by linarith)
      linarith
    simp only [v, vMin, Xhat, Pi.add_apply, Pi.smul_apply, Pi.one_apply, mulVec, dotProduct,
      Fin.sum_univ_one, Fin.isValue, smul_eq_mul, mul_one, one_mul, ↓reduceIte] at hv1
    linarith

end FirstStepCounterexample

end Papers.arxiv_2306_16674
