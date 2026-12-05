module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Yulong Gao, Siyi Wang, Michael
   M. Zavlanos, Alessandro Abate, Karl H. Johansson, "Policy Evaluation in Distributional LQR",
   arXiv:2303.13657, https://arxiv.org/abs/2303.13657. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import Papers.arxiv_2303_13657.BellmanExpectation
public import Papers.arxiv_2303_13657.ApproxBound
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Risk-Averse Distributional LQR, Zeroth-Order Policy Gradient, and Benchmark Verification

This module formalizes Sections 3.3 and 4 of Wang, Gao, Wang, Zavlanos, Abate, and Johansson,
*"Policy Evaluation in Distributional LQR"* (`arXiv:2303.13657v1`):

1. **Value-at-Risk and Conditional Value-at-Risk (`4_Simulation.tex`, lines 1–9)**:
   - `varLevel` ($\mathrm{VaR}_\alpha(Z)$ at tail probability $\alpha \in (0, 1]$, defined as the
     $(1 - \alpha)$-quantile `ProbabilityTheory.rvValueAtRisk μ (1 - α) Z`),
   - `cvar` ($\mathrm{CVaR}_\alpha(Z)$ at tail probability $\alpha \in (0, 1]$, defined as the
     $(1 - \alpha)$-Expected Shortfall `ProbabilityTheory.rvExpectedShortfall μ (1 - α) Z`),
   - `cvar_one_eq_integral` (risk-neutral reduction $\mathrm{CVaR}_1(Z) = \mathbb{E}[Z]$ at
     $\alpha = 1$, `4_Simulation.tex` line 64),
   - `cvar_le_rockafellarUryasev` and `cvar_eq_rockafellarUryasev_varLevel`
     (Rockafellar–Uryasev variational formula
     $\mathrm{CVaR}_\alpha(Z) = \min_t \{ t + \alpha^{-1} \mathbb{E}[\max(Z-t,0)] \}$),
   - `cvar_eq_cond_tail_integral_of_cdf` (equivalence with the conditional tail expectation
     $\alpha^{-1} \int_{\{Z > \mathrm{VaR}_\alpha(Z)\}} Z\,d\mu$ whenever
     $F_Z(\mathrm{VaR}_\alpha(Z)) = 1 - \alpha$, `4_Simulation.tex` line 5),
   - `abs_cvar_sub_cvar_le` ($L^1$ Lipschitz continuity of $\mathrm{CVaR}_\alpha$:
     $|\mathrm{CVaR}_\alpha(X) - \mathrm{CVaR}_\alpha(Y)| \le \alpha^{-1} \mathbb{E}|X - Y|$ for all
     $\alpha \in (0, 1]$).

2. **Risk-Averse Distributional LQR Objective and Truncation Error (`4_Simulation.tex`)**:
   - `exactRiskObjective` ($\mathcal{C}(K) := \mathrm{CVaR}_\alpha(G^K(x))$),
   - `approxRiskObjective` ($\hat{\mathcal{C}}_N(K) := \mathrm{CVaR}_\alpha(G^K_N(x))$),
   - `abs_exactRiskObjective_sub_approxRiskObjective_le` and `tendsto_approxRiskObjective`:
     under the stability and moment hypotheses of Theorem 2, for every $\alpha \in (0, 1]$,
     $$|\mathcal{C}(K) - \hat{\mathcal{C}}_N(K)| \le \frac{1}{\alpha} \mathbb{E}|Y_N|
       \le \frac{C_{\mathrm{tail}}}{\alpha} \gamma^N \xrightarrow[N \to \infty]{} 0.$$

3. **Algorithm 1: Model-Based Zeroth-Order Policy Gradient (`4_Simulation.tex`, Algorithm 1)**:
   - `perturbedGain` ($\hat{K}_t = K_t + U_t$), `zerothOrderGradEst` (one-point residual gradient
     estimate), `policyGradientStep` ($K_{t+1} = K_t - \eta g_t$),
   - `riskAversePGIter` and `riskAversePGGain` (iterative Algorithm 1 episode loop tracking
     $(K_t, c_{t-1})$ across episodes $t = 0, 1, \dots, T$),
   - `riskAverseEvalObj` and `posDef_and_existsUnique_discountedLyapunovSol_perturbedGain`
     (evaluating $\hat{\mathcal{C}}_N(\hat{K}_t)$ via `discountedLyapunovSol` and verifying
     unique positive-definite Lyapunov solvability at Schur-stable perturbed policies).

4. **Scalar Benchmark Verification and Joint Non-Vacuity
   (`3_Main.tex` §3.3 & `4_Simulation.tex` §4.2)**:
   - `benchmarkPStar` ($P^\star = \frac{1 + \sqrt{61}}{6}$) and `benchmarkKStar`
     ($K^\star = \frac{5 - \sqrt{61}}{6} \in (-0.4684, -0.4683)$),
   - `benchmark_scalar_riccati_and_gain`: verifies that for $A = B = Q = R = 1$ and $\gamma = 0.6$,
     $P^\star > 0$ solves the discounted algebraic Riccati equation, $K^\star \approx -0.4684$,
     $\|A_{K^\star}\|_2 < 1$, and $P^\star$ solves the closed-loop discounted Lyapunov equation,
   - `nonvacuity_benchmark_distributional_lqr`: joint non-vacuity witness on `Measure.infinitePi`
     with continuous uniform disturbances on $[-1, 1]$ (`HasPDF`, second moment $1/3$, zero mean),
     verifying all hypotheses of Theorems 1 and 2, the expectation identity
     $\mathbb{E}[G^K(x)] = V^K(x)$, and CVaR truncation convergence.
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2303_13657

/-! ### 1. Value-at-Risk and Conditional Value-at-Risk (`4_Simulation.tex`, lines 1–9) -/

section CVaR

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Value-at-Risk at tail level $\alpha \in (0, 1]$ (`4_Simulation.tex`, line 4)**:
In the paper's loss-tail convention
$\mathrm{VaR}_\alpha(Z) = \inf\{z \mid \mathbb{P}(Z \ge z) \le \alpha\} =
\inf\{z \mid F_Z(z) \ge 1 - \alpha\}$,
$\mathrm{VaR}_\alpha(Z)$ is the $(1 - \alpha)$-quantile
`ProbabilityTheory.rvValueAtRisk μ (1 - α) Z`. -/
noncomputable def varLevel (μ : Measure Ω) (α : ℝ) (Z : Ω → ℝ) : ℝ :=
  rvValueAtRisk μ (1 - α) Z

/-- Definitional equality for `varLevel`. -/
lemma varLevel_def (μ : Measure Ω) (α : ℝ) (Z : Ω → ℝ) :
    varLevel μ α Z = rvValueAtRisk μ (1 - α) Z := by rfl

/-- Pointwise evaluation of `varLevel` in terms of `Measure.quantile`. -/
@[simp]
lemma varLevel_apply (μ : Measure Ω) (α : ℝ) (Z : Ω → ℝ) :
    varLevel μ α Z = (μ.map Z).quantile (1 - α) := by
  rw [varLevel_def, rvValueAtRisk_apply, valueAtRisk_apply]

/-- **Conditional Value-at-Risk at tail level $\alpha \in (0, 1]$ (`4_Simulation.tex`, line 5)**:
$\mathrm{CVaR}_\alpha(Z) = \frac{1}{\alpha} \int_{1-\alpha}^1 F_Z^{-1}(u)\,du$, defined via the
canonical Expected Shortfall carrier `ProbabilityTheory.rvExpectedShortfall μ (1 - α) Z`. -/
noncomputable def cvar (μ : Measure Ω) (α : ℝ) (Z : Ω → ℝ) : ℝ :=
  rvExpectedShortfall μ (1 - α) Z

/-- Definitional equality for `cvar`. -/
lemma cvar_def (μ : Measure Ω) (α : ℝ) (Z : Ω → ℝ) :
    cvar μ α Z = rvExpectedShortfall μ (1 - α) Z := by rfl

/-- Pointwise evaluation of `cvar` as the tail quantile integral. -/
lemma cvar_apply (μ : Measure Ω) (α : ℝ) (Z : Ω → ℝ) :
    cvar μ α Z = (1 - (1 - α))⁻¹ * ∫ u in Set.Ioo (1 - α) 1, (μ.map Z).quantile u := by
  rw [cvar_def, rvExpectedShortfall_apply, expectedShortfall_apply]

/-- `cvar` is invariant under $\mu$-almost-everywhere equality. -/
theorem cvar_congr_ae {μ : Measure Ω} {α : ℝ} {X Y : Ω → ℝ} (hXY : X =ᵐ[μ] Y) :
    cvar μ α X = cvar μ α Y :=
  rvExpectedShortfall_congr_ae hXY

/-- **Risk-neutral reduction at $\alpha = 1$ (`4_Simulation.tex`, line 64)**:
When $\alpha = 1$, $\mathrm{CVaR}_1(Z) = \mathbb{E}[Z] = \int \omega, Z(\omega)\,d\mu(\omega)$. -/
theorem cvar_one_eq_integral {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : Integrable Z μ) :
    cvar μ 1 Z = ∫ ω, Z ω ∂μ := by
  rw [cvar_def, sub_self, rvExpectedShortfall_apply]
  have : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  rw [expectedShortfall_zero (μ.map Z)]
  exact integral_map hZ.aemeasurable aestronglyMeasurable_id

/-- **Rockafellar–Uryasev upper bound for $\mathrm{CVaR}_\alpha$**:
For $\alpha \in (0, 1)$ and any threshold $t \in \mathbb{R}$,
$\mathrm{CVaR}_\alpha(Z) \le t + \alpha^{-1} \int_\Omega \max(Z(\omega) - t, 0)\,d\mu(\omega)$. -/
theorem cvar_le_rockafellarUryasev {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {Z : Ω → ℝ} (hZ : Integrable Z μ) (t : ℝ) :
    cvar μ α Z ≤ t + α⁻¹ * ∫ ω, max (Z ω - t) 0 ∂μ := by
  have : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hZ_map : Integrable id (μ.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ
  have hβ : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hle := expectedShortfall_le_rockafellarUryasevObj hZ_map hβ t
  rw [cvar_def, rvExpectedShortfall_apply]
  refine hle.trans_eq ?_
  rw [rockafellarUryasevObj_apply, sub_sub_cancel,
    integral_map hZ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

/-- **Rockafellar–Uryasev attainment at $t = \mathrm{VaR}_\alpha(Z)$**:
For $\alpha \in (0, 1)$,
$$\mathrm{CVaR}_\alpha(Z) = \mathrm{VaR}_\alpha(Z) +
  \frac{1}{\alpha} \int_\Omega \max(Z(\omega) - \mathrm{VaR}_\alpha(Z), 0)\,d\mu(\omega).$$ -/
theorem cvar_eq_rockafellarUryasev_varLevel {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {Z : Ω → ℝ} (hZ : Integrable Z μ) :
    cvar μ α Z =
      varLevel μ α Z + α⁻¹ * ∫ ω, max (Z ω - varLevel μ α Z) 0 ∂μ := by
  have : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hZ_map : Integrable id (μ.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ
  have hβ : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have heq := (rockafellarUryasevObj_valueAtRisk hZ_map hβ).symm
  rw [cvar_def, rvExpectedShortfall_apply, heq, rockafellarUryasevObj_apply,
    sub_sub_cancel, varLevel_def, rvValueAtRisk_apply,
    integral_map hZ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

/-- **Conditional tail expectation formula (`4_Simulation.tex`, line 5)**:
When the cumulative distribution function of $Z$ attains $F_Z(\mathrm{VaR}_\alpha(Z)) = 1 - \alpha$
(which holds whenever $F_Z$ is continuous at $z = \mathrm{VaR}_\alpha(Z)$),
$\mathrm{CVaR}_\alpha(Z)$ equals the conditional expectation of $Z$ in the upper $\alpha$-tail:
$$\mathrm{CVaR}_\alpha(Z) =
  \alpha⁻¹ \int_{\{\omega \mid Z(\omega) > \mathrm{VaR}_\alpha(Z)\}} Z(\omega)\,d\mu(\omega).$$ -/
theorem cvar_eq_cond_tail_integral_of_cdf {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ : Integrable Z μ)
    (hcdf : cdf (μ.map Z) (varLevel μ α Z) = 1 - α) :
    cvar μ α Z = α⁻¹ * ∫ ω in {ω | varLevel μ α Z < Z ω}, Z ω ∂μ := by
  set v := varLevel μ α Z
  have : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  have hS_meas : MeasurableSet {ω : Ω | v < Z ω} := measurableSet_lt measurable_const hZ_meas
  have hSc_meas : MeasurableSet {ω : Ω | Z ω ≤ v} := measurableSet_le hZ_meas measurable_const
  have hSc_prob : μ.real {ω : Ω | Z ω ≤ v} = 1 - α := by
    rw [← hcdf, cdf_eq_real, map_measureReal_apply hZ_meas measurableSet_Iic]
    rfl
  have hS_eq_compl : {ω : Ω | v < Z ω} = {ω : Ω | Z ω ≤ v}ᶜ := by
    ext ω
    change v < Z ω ↔ ¬ Z ω ≤ v
    exact not_le.symm
  have hS_prob : μ.real {ω : Ω | v < Z ω} = α := by
    rw [hS_eq_compl, probReal_compl_eq_one_sub hSc_meas, hSc_prob]
    ring
  have hind : (fun ω ↦ max (Z ω - v) 0) =
      {ω : Ω | v < Z ω}.indicator (fun ω ↦ Z ω - v) := by
    ext ω
    by_cases h : v < Z ω
    · rw [Set.indicator_of_mem h, max_eq_left (sub_nonneg.mpr h.le)]
    · rw [Set.indicator_of_notMem h, max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
  have hint_max : ∫ ω, max (Z ω - v) 0 ∂μ =
      (∫ ω in {ω : Ω | v < Z ω}, Z ω ∂μ) - α * v := by
    rw [hind, integral_indicator hS_meas,
      integral_sub hZ.integrableOn (integrableOn_const (measure_ne_top μ _)),
      setIntegral_const, smul_eq_mul, hS_prob]
  rw [cvar_eq_rockafellarUryasev_varLevel hα0 hα1 hZ, hint_max, mul_sub,
    inv_mul_cancel_left₀ hα0.ne', add_sub_cancel]

/-- **$L^1$ Lipschitz continuity of $\mathrm{CVaR}_\alpha$**:
For every $\alpha \in (0, 1]$ and integrable random variables $X, Y : \Omega \to \mathbb{R}$,
$$|\mathrm{CVaR}_\alpha(X) - \mathrm{CVaR}_\alpha(Y)| \le
  \frac{1}{\alpha} \int_\Omega |X(\omega) - Y(\omega)|\,d\mu(\omega).$$ -/
theorem abs_cvar_sub_cvar_le {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ) :
    |cvar μ α X - cvar μ α Y| ≤ α⁻¹ * ∫ ω, |X ω - Y ω| ∂μ := by
  rcases hα1.eq_or_lt with rfl | hα_lt
  · rw [cvar_one_eq_integral hX, cvar_one_eq_integral hY, inv_one, one_mul,
      ← integral_sub hX hY]
    exact abs_integral_le_integral_abs
  · have h_one_side : ∀ {U V : Ω → ℝ}, Integrable U μ → Integrable V μ →
        cvar μ α U - cvar μ α V ≤ α⁻¹ * ∫ ω, |U ω - V ω| ∂μ := by
      intro U V hU hV
      set t := varLevel μ α V
      have hU_map : Integrable id (μ.map U) :=
        (integrable_map_measure aestronglyMeasurable_id hU.aemeasurable).mpr hU
      have hV_map : Integrable id (μ.map V) :=
        (integrable_map_measure aestronglyMeasurable_id hV.aemeasurable).mpr hV
      have hU_max : Integrable (fun ω ↦ max (U ω - t) 0) μ := by
        have hcall : Integrable (fun y : ℝ ↦ max (y - t) 0) (μ.map U) := by
          simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hU_map t
        exact (integrable_map_measure
          (Continuous.aestronglyMeasurable (by fun_prop)) hU.aemeasurable).mp hcall
      have hV_max : Integrable (fun ω ↦ max (V ω - t) 0) μ := by
        have hcall : Integrable (fun y : ℝ ↦ max (y - t) 0) (μ.map V) := by
          simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hV_map t
        exact (integrable_map_measure
          (Continuous.aestronglyMeasurable (by fun_prop)) hV.aemeasurable).mp hcall
      have hpt : ∀ ω, max (U ω - t) 0 ≤ max (V ω - t) 0 + |U ω - V ω| := by
        intro ω
        have h1 : U ω - t ≤ max (V ω - t) 0 + |U ω - V ω| := by
          have habs : U ω - V ω ≤ |U ω - V ω| := le_abs_self _
          have hmax : V ω - t ≤ max (V ω - t) 0 := le_max_left _ _
          linarith
        have h2 : (0 : ℝ) ≤ max (V ω - t) 0 + |U ω - V ω| :=
          add_nonneg (le_max_right _ _) (abs_nonneg _)
        exact max_le h1 h2
      have hint : ∫ ω, max (U ω - t) 0 ∂μ ≤
          (∫ ω, max (V ω - t) 0 ∂μ) + ∫ ω, |U ω - V ω| ∂μ := by
        have hadd := integral_add hV_max (hU.sub hV).abs
        dsimp only [Pi.add_apply, Pi.sub_apply] at hadd
        rw [← hadd]
        exact integral_mono hU_max (hV_max.add (hU.sub hV).abs) hpt
      have hleU := cvar_le_rockafellarUryasev hα0 hα_lt hU t
      have heqV := cvar_eq_rockafellarUryasev_varLevel hα0 hα_lt hV
      have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hα0.le)
      rw [mul_add] at hmul
      linarith
    rw [abs_sub_le_iff]
    refine ⟨h_one_side hX hY, ?_⟩
    have hYX := h_one_side hY hX
    have hsymm : (∫ ω, |Y ω - X ω| ∂μ) = ∫ ω, |X ω - Y ω| ∂μ := by
      congr 1; ext ω; exact abs_sub_comm (Y ω) (X ω)
    rwa [hsymm] at hYX

end CVaR

/-! ### 2. Risk-Averse Distributional LQR Objective and Truncation Error (`4_Simulation.tex`) -/

section RiskAverseLQR

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Exact risk-averse LQR objective (`4_Simulation.tex`, line 6)**:
$$\mathcal{C}(K) := \mathrm{CVaR}_\alpha(G^K(x)).$$ -/
noncomputable def exactRiskObjective (P A_K : Matrix n n ℝ) (γ α : ℝ)
    (w : ℕ → Ω → n → ℝ) (x : n → ℝ) (μ : Measure Ω) : ℝ :=
  cvar μ α (returnExact P A_K γ w x)

/-- Definitional equality for `exactRiskObjective`. -/
lemma exactRiskObjective_def (P A_K : Matrix n n ℝ) (γ α : ℝ)
    (w : ℕ → Ω → n → ℝ) (x : n → ℝ) (μ : Measure Ω) :
    exactRiskObjective P A_K γ α w x μ = cvar μ α (returnExact P A_K γ w x) := by rfl

/-- **Truncated $N$-step risk-averse LQR objective (`4_Simulation.tex`, Algorithm 1, Step 4)**:
$$\hat{\mathcal{C}}_N(K) := \mathrm{CVaR}_\alpha(G^K_N(x)).$$ -/
noncomputable def approxRiskObjective (P A_K : Matrix n n ℝ) (γ α : ℝ) (N : ℕ)
    (w : ℕ → Ω → n → ℝ) (x : n → ℝ) (μ : Measure Ω) : ℝ :=
  cvar μ α (returnApprox P A_K γ N w x)

/-- Definitional equality for `approxRiskObjective`. -/
lemma approxRiskObjective_def (P A_K : Matrix n n ℝ) (γ α : ℝ) (N : ℕ)
    (w : ℕ → Ω → n → ℝ) (x : n → ℝ) (μ : Measure Ω) :
    approxRiskObjective P A_K γ α N w x μ = cvar μ α (returnApprox P A_K γ N w x) := by rfl

/-- **Exponential convergence of the truncated CVaR objective $\hat{\mathcal{C}}_N(K)$ to
$\mathcal{C}(K)$**:
Under the stability and moment assumptions of Theorem 2, for every $\alpha \in (0, 1]$ and
$N \in \mathbb{N}$ (with zero Lipschitz or independence assumptions on $G^K_N(x)$ and $Y_N$),
$$|\mathcal{C}(K) - \hat{\mathcal{C}}_N(K)| \le \frac{1}{\alpha} \mathbb{E}|Y_N|
  \le \frac{\mathrm{tailL1BoundConst}\ P\ \gamma\ \rho_K\ \sigma_0\ \mu_0\ x}{\alpha} \gamma^N.$$ -/
theorem abs_exactRiskObjective_sub_approxRiskObjective_le (P A_K : Matrix n n ℝ) (x : n → ℝ)
    {γ ρ_K σ₀ μ₀ α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {w : ℕ → Ω → n → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hw_meas : ∀ k, Measurable (w k)) (hindep : iIndepFun w μ)
    (hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ)
    (hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2)
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) (N : ℕ) :
    |exactRiskObjective P A_K γ α w x μ - approxRiskObjective P A_K γ α N w x μ| ≤
      α⁻¹ * tailL1BoundConst P γ ρ_K σ₀ μ₀ x * γ ^ N := by
  obtain ⟨_, hint_tail, htail_le⟩ := integral_abs_returnTail_le P A_K x hγ0 hγ1 hρ hρ1 hμ₀
    hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le N
  have hae := returnExact_ae_eq_returnApprox_add_returnTail P A_K x hγ0 hγ1 hρ hρ1 hμ₀
    hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le N
  have hint_exact := integrable_returnExact P A_K x hγ0 hγ1 hρ hρ1 hμ₀
    hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le
  have hint_sum : Integrable (fun ω ↦
      returnApprox P A_K γ N w x ω + returnTail P A_K γ N w x ω) μ :=
    hint_exact.congr hae
  have hint_approx : Integrable (returnApprox P A_K γ N w x) μ := by
    have hdiff : Integrable (fun ω ↦
        (returnApprox P A_K γ N w x ω + returnTail P A_K γ N w x ω) -
        returnTail P A_K γ N w x ω) μ :=
      hint_sum.sub hint_tail
    have heq : (fun ω ↦ (returnApprox P A_K γ N w x ω + returnTail P A_K γ N w x ω) -
        returnTail P A_K γ N w x ω) = returnApprox P A_K γ N w x := by
      ext ω; exact add_sub_cancel_right _ _
    rwa [heq] at hdiff
  rw [exactRiskObjective_def, approxRiskObjective_def, cvar_congr_ae hae]
  have h1 := abs_cvar_sub_cvar_le hα0 hα1 hint_sum hint_approx
  have hsub : (fun ω ↦ |(returnApprox P A_K γ N w x ω + returnTail P A_K γ N w x ω) -
      returnApprox P A_K γ N w x ω|) = fun ω ↦ |returnTail P A_K γ N w x ω| := by
    ext ω; rw [add_sub_cancel_left]
  rw [hsub] at h1
  calc |cvar μ α (fun ω ↦ returnApprox P A_K γ N w x ω + returnTail P A_K γ N w x ω) -
          cvar μ α (returnApprox P A_K γ N w x)|
      ≤ α⁻¹ * ∫ ω, |returnTail P A_K γ N w x ω| ∂μ := h1
    _ ≤ α⁻¹ * (tailL1BoundConst P γ ρ_K σ₀ μ₀ x * γ ^ N) :=
        mul_le_mul_of_nonneg_left htail_le (inv_nonneg.mpr hα0.le)
    _ = α⁻¹ * tailL1BoundConst P γ ρ_K σ₀ μ₀ x * γ ^ N := (mul_assoc _ _ _).symm

/-- **Convergence of the truncated CVaR objective as $N \to \infty$**:
Under the hypotheses of Theorem 2, $\lim_{N \to \infty} \hat{\mathcal{C}}_N(K) = \mathcal{C}(K)$
for every $\alpha \in (0, 1]$. -/
theorem tendsto_approxRiskObjective (P A_K : Matrix n n ℝ) (x : n → ℝ)
    {γ ρ_K σ₀ μ₀ α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {w : ℕ → Ω → n → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hw_meas : ∀ k, Measurable (w k)) (hindep : iIndepFun w μ)
    (hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ)
    (hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2)
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) :
    Tendsto (fun N : ℕ ↦ approxRiskObjective P A_K γ α N w x μ) atTop
      (𝓝 (exactRiskObjective P A_K γ α w x μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun N : ℕ ↦ α⁻¹ * tailL1BoundConst P γ ρ_K σ₀ μ₀ x * γ ^ N)
    (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_exactRiskObjective_sub_approxRiskObjective_le P A_K x hγ0 hγ1 hρ hρ1 hμ₀ hα0 hα1
      hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le N
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_mul
        (α⁻¹ * tailL1BoundConst P γ ρ_K σ₀ μ₀ x)

end RiskAverseLQR

/-! ### 3. Algorithm 1: Model-Based Zeroth-Order Policy Gradient (`4_Simulation.tex`) -/

section ZerothOrderPolicyGradient

variable {n m : Type*}

/-- **Step 3 of Algorithm 1 (`4_Simulation.tex`, line 32)**:
Perturbed feedback gain $\hat{K}_t = K_t + U_t$, where $U_t$ is sampled uniformly on the Frobenius
sphere $\{U \in \mathbb{R}^{m \times n} \mid \|U\|_F = \delta\}$. -/
def perturbedGain (K U : Matrix m n ℝ) : Matrix m n ℝ := K + U

/-- Definitional equality for `perturbedGain`. -/
lemma perturbedGain_def (K U : Matrix m n ℝ) : perturbedGain K U = K + U := by rfl

/-- **Step 5 of Algorithm 1 (`4_Simulation.tex`, line 36)**:
Residual one-point zeroth-order policy gradient estimator
$$g_t = \frac{d}{\delta^2}
  \bigl(\hat{\mathcal{C}}(\hat{K}_t) - \hat{\mathcal{C}}(\hat{K}_{t-1})\bigr) U_t,$$
where $d$ is the dimension of the policy parameter space and $\delta > 0$ is the smoothing
radius. -/
noncomputable def zerothOrderGradEst (d : ℕ) (δ c_curr c_prev : ℝ)
    (U : Matrix m n ℝ) : Matrix m n ℝ :=
  ((d : ℝ) / δ ^ 2 * (c_curr - c_prev)) • U

/-- Definitional equality for `zerothOrderGradEst`. -/
lemma zerothOrderGradEst_def (d : ℕ) (δ c_curr c_prev : ℝ) (U : Matrix m n ℝ) :
    zerothOrderGradEst d δ c_curr c_prev U = ((d : ℝ) / δ ^ 2 * (c_curr - c_prev)) • U := by rfl

/-- When consecutive risk evaluations coincide (`c_curr = c_prev`), the one-point residual gradient
estimate vanishes. -/
@[simp]
lemma zerothOrderGradEst_self (d : ℕ) (δ c : ℝ) (U : Matrix m n ℝ) :
    zerothOrderGradEst d δ c c U = 0 := by
  simp [zerothOrderGradEst]

/-- **Step 5 of Algorithm 1 (`4_Simulation.tex`, line 37)**:
Policy gradient descent update $K_{t+1} = K_t - \eta g_t$ with step size $\eta > 0$. -/
def policyGradientStep (η : ℝ) (K g : Matrix m n ℝ) : Matrix m n ℝ :=
  K - η • g

/-- Definitional equality for `policyGradientStep`. -/
lemma policyGradientStep_def (η : ℝ) (K g : Matrix m n ℝ) :
    policyGradientStep η K g = K - η • g := by rfl

/-- With a zero gradient estimate, the policy gradient update leaves $K_t$ unchanged. -/
@[simp]
lemma policyGradientStep_zero (η : ℝ) (K : Matrix m n ℝ) :
    policyGradientStep η K 0 = K := by
  simp [policyGradientStep]

/-- **Algorithm 1 episode loop (`4_Simulation.tex`, lines 26–31)**:
Tracks `(K_t, c_prev)` across episodes `t = 0, 1, ..., T`: step `0` is `(K₀, c₀)`, and step
`t + 1` sets `K̂ = perturbedGain s.1 (U t)`, `c = evalObj K̂`,
`g = zerothOrderGradEst d δ c s.2 (U t)`, and returns `(policyGradientStep η s.1 g, c)`. -/
noncomputable def riskAversePGIter (d : ℕ) (δ η : ℝ) (evalObj : Matrix m n ℝ → ℝ)
    (K₀ : Matrix m n ℝ) (c₀ : ℝ) (U : ℕ → Matrix m n ℝ) : ℕ → Matrix m n ℝ × ℝ
  | 0 => (K₀, c₀)
  | t + 1 =>
    let s := riskAversePGIter d δ η evalObj K₀ c₀ U t
    let K_hat := perturbedGain s.1 (U t)
    let c := evalObj K_hat
    let g := zerothOrderGradEst d δ c s.2 (U t)
    (policyGradientStep η s.1 g, c)

/-- Structural recursion characterization of `riskAversePGIter`. -/
lemma riskAversePGIter_def (d : ℕ) (δ η : ℝ) (evalObj : Matrix m n ℝ → ℝ)
    (K₀ : Matrix m n ℝ) (c₀ : ℝ) (U : ℕ → Matrix m n ℝ) :
    riskAversePGIter d δ η evalObj K₀ c₀ U =
      Nat.rec (K₀, c₀) (fun t s ↦
        let K_hat := perturbedGain s.1 (U t)
        let c := evalObj K_hat
        let g := zerothOrderGradEst d δ c s.2 (U t)
        (policyGradientStep η s.1 g, c)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [riskAversePGIter, ih]

/-- Initial state `(K₀, c₀)` of `riskAversePGIter`. -/
@[simp, grind =]
lemma riskAversePGIter_zero (d : ℕ) (δ η : ℝ) (evalObj : Matrix m n ℝ → ℝ)
    (K₀ : Matrix m n ℝ) (c₀ : ℝ) (U : ℕ → Matrix m n ℝ) :
    riskAversePGIter d δ η evalObj K₀ c₀ U 0 = (K₀, c₀) := by rfl

/-- Episode update step of `riskAversePGIter`. -/
@[simp, grind =]
lemma riskAversePGIter_succ (d : ℕ) (δ η : ℝ) (evalObj : Matrix m n ℝ → ℝ)
    (K₀ : Matrix m n ℝ) (c₀ : ℝ) (U : ℕ → Matrix m n ℝ) (t : ℕ) :
    riskAversePGIter d δ η evalObj K₀ c₀ U (t + 1) =
      (policyGradientStep η (riskAversePGIter d δ η evalObj K₀ c₀ U t).1
        (zerothOrderGradEst d δ
          (evalObj (perturbedGain (riskAversePGIter d δ η evalObj K₀ c₀ U t).1 (U t)))
          (riskAversePGIter d δ η evalObj K₀ c₀ U t).2 (U t)),
       evalObj (perturbedGain (riskAversePGIter d δ η evalObj K₀ c₀ U t).1 (U t))) := by
  rfl

/-- Feedback gain $K_t$ at episode `t` of `riskAversePGIter`. -/
noncomputable def riskAversePGGain (d : ℕ) (δ η : ℝ) (evalObj : Matrix m n ℝ → ℝ)
    (K₀ : Matrix m n ℝ) (c₀ : ℝ) (U : ℕ → Matrix m n ℝ) (t : ℕ) : Matrix m n ℝ :=
  (riskAversePGIter d δ η evalObj K₀ c₀ U t).1

/-- Definitional equality for `riskAversePGGain`. -/
lemma riskAversePGGain_def (d : ℕ) (δ η : ℝ) (evalObj : Matrix m n ℝ → ℝ)
    (K₀ : Matrix m n ℝ) (c₀ : ℝ) (U : ℕ → Matrix m n ℝ) :
    riskAversePGGain d δ η evalObj K₀ c₀ U =
      fun t ↦ (riskAversePGIter d δ η evalObj K₀ c₀ U t).1 := by rfl

/-- Pointwise evaluation of `riskAversePGGain`. -/
@[simp]
lemma riskAversePGGain_apply (d : ℕ) (δ η : ℝ) (evalObj : Matrix m n ℝ → ℝ)
    (K₀ : Matrix m n ℝ) (c₀ : ℝ) (U : ℕ → Matrix m n ℝ) (t : ℕ) :
    riskAversePGGain d δ η evalObj K₀ c₀ U t =
      (riskAversePGIter d δ η evalObj K₀ c₀ U t).1 := by rfl

/-- Initial feedback gain `riskAversePGGain ... 0 = K₀`. -/
lemma riskAversePGGain_zero (d : ℕ) (δ η : ℝ) (evalObj : Matrix m n ℝ → ℝ)
    (K₀ : Matrix m n ℝ) (c₀ : ℝ) (U : ℕ → Matrix m n ℝ) :
    riskAversePGGain d δ η evalObj K₀ c₀ U 0 = K₀ := by rfl

/-- **Steps 3–4 objective evaluator for Algorithm 1 (`4_Simulation.tex`, lines 33–35)**:
Evaluates $\hat{\mathcal{C}}_N(K) = \mathrm{CVaR}_\alpha(G^K_N(x))$ via `approxRiskObjective`
using the canonical discounted Lyapunov matrix `discountedLyapunovSol` for `(Q_K, A_K, γ)`. -/
noncomputable def riskAverseEvalObj [Fintype n] [DecidableEq n] [Fintype m]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (γ α : ℝ) (N : ℕ) (w : ℕ → Ω → n → ℝ) (x : n → ℝ) (μ : Measure Ω)
    (K : Matrix m n ℝ) : ℝ :=
  approxRiskObjective
    (discountedLyapunovSol (closedLoopCostMatrix Q R K) (closedLoopMatrix A B K) γ)
    (closedLoopMatrix A B K) γ α N w x μ

/-- Definitional equality for `riskAverseEvalObj`. -/
lemma riskAverseEvalObj_def [Fintype n] [DecidableEq n] [Fintype m]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (γ α : ℝ) (N : ℕ) (w : ℕ → Ω → n → ℝ) (x : n → ℝ) (μ : Measure Ω) :
    riskAverseEvalObj A B Q R γ α N w x μ = fun K ↦
      approxRiskObjective
        (discountedLyapunovSol (closedLoopCostMatrix Q R K) (closedLoopMatrix A B K) γ)
        (closedLoopMatrix A B K) γ α N w x μ := by
  rfl

/-- Pointwise evaluation of `riskAverseEvalObj`. -/
@[simp]
lemma riskAverseEvalObj_apply [Fintype n] [DecidableEq n] [Fintype m]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (γ α : ℝ) (N : ℕ) (w : ℕ → Ω → n → ℝ) (x : n → ℝ) (μ : Measure Ω)
    (K : Matrix m n ℝ) :
    riskAverseEvalObj A B Q R γ α N w x μ K =
      approxRiskObjective
        (discountedLyapunovSol (closedLoopCostMatrix Q R K) (closedLoopMatrix A B K) γ)
        (closedLoopMatrix A B K) γ α N w x μ := by
  rfl

/-- **Well-posedness of the perturbed-policy Lyapunov equation in Algorithm 1**:
When `A_hat = closedLoopMatrix A B (perturbedGain K_t U_t)` is Schur stable, `0 ≤ γ < 1`,
`Q.PosDef`, and `R.PosSemidef`, the canonical Lyapunov matrix
`P_hat = discountedLyapunovSol (closedLoopCostMatrix Q R (perturbedGain K_t U_t)) A_hat γ`
is positive definite and is the unique solution to `IsDiscountedLyapunovSol`. -/
theorem posDef_and_existsUnique_discountedLyapunovSol_perturbedGain
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {γ : ℝ} (K_t U_t : Matrix m n ℝ)
    (hAK : (closedLoopMatrix A B (perturbedGain K_t U_t)).IsSchurStable)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hQ : Q.PosDef) (hR : R.PosSemidef) :
    let K_hat := perturbedGain K_t U_t
    let Q_hat := closedLoopCostMatrix Q R K_hat
    let A_hat := closedLoopMatrix A B K_hat
    let P_hat := discountedLyapunovSol Q_hat A_hat γ
    P_hat.PosDef ∧
      IsDiscountedLyapunovSol Q_hat A_hat γ P_hat ∧
      (∀ P : Matrix n n ℝ, IsDiscountedLyapunovSol Q_hat A_hat γ P → P = P_hat) ∧
      (∃! P : Matrix n n ℝ, IsDiscountedLyapunovSol Q_hat A_hat γ P) := by
  intro K_hat Q_hat A_hat P_hat
  have hQ_hat : Q_hat.PosDef := posDef_closedLoopCostMatrix K_hat hQ hR
  exact ⟨posDef_discountedLyapunovSol hAK hγ0 hγ1.le hQ_hat,
    isDiscountedLyapunovSol_discountedLyapunovSol hAK hγ0 hγ1.le,
    fun _ hP ↦ eq_discountedLyapunovSol_of_isDiscountedLyapunovSol hAK hγ0 hγ1.le hP,
    existsUnique_isDiscountedLyapunovSol Q_hat A_hat hAK hγ0 hγ1.le⟩

end ZerothOrderPolicyGradient

/-! ### 4. Scalar Benchmark Verification ($K^\star \approx -0.4684$) and Joint Non-Vacuity
(`3_Main.tex` §3.3 & `4_Simulation.tex` §4.2) -/

section BenchmarkAndNonVacuity

/-- Positive-definite solution $P^\star = \frac{1 + \sqrt{61}}{6}$ to the discounted algebraic
Riccati equation for the scalar benchmark system $A = B = Q = R = 1, \gamma = 0.6 = 3/5$
(`3_Main.tex` §3.3, lines 208–211; `4_Simulation.tex` §4.2, lines 60–65). -/
noncomputable def benchmarkPStar : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![(1 + Real.sqrt 61) / 6]]

/-- Optimal risk-neutral feedback gain $K^\star = \frac{5 - \sqrt{61}}{6} \approx -0.468375$
reported as $K^\star = -0.4684$ in `3_Main.tex` line 210 and `4_Simulation.tex` line 64. -/
noncomputable def benchmarkKStar : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![(5 - Real.sqrt 61) / 6]]

private lemma benchmark_closedLoopMatrix_eq :
    closedLoopMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) benchmarkKStar =
      ((11 - Real.sqrt 61) / 6) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j
  simp [benchmarkKStar]; ring

/-- **Verification of the paper's scalar benchmark (`3_Main.tex` §3.3 & `4_Simulation.tex` §4.2)**:
For the 1D LQR system on `Fin 1` with $A = B = Q = R = 1$ and discount factor $\gamma = 3/5 = 0.6$:
1. $P^\star = \frac{1 + \sqrt{61}}{6}$ is positive definite;
2. $P^\star$ is a fixed point of the discounted Riccati operator `discountedRiccatiRHS`;
3. the associated optimal risk-neutral gain `discountedOptimalGain` is
   $K^\star = \frac{5 - \sqrt{61}}{6} \in (-0.4684, -0.4683)$ (matching $K^\star = -0.4684$ in the
   paper);
4. $P^\star$ solves the closed-loop discounted Lyapunov equation for $K^\star$;
5. the closed-loop matrix $A_{K^\star} = 1 + K^\star = \frac{11 - \sqrt{61}}{6}$ satisfies
   $\|A_{K^\star}\|_2 < 1$. -/
theorem benchmark_scalar_riccati_and_gain :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let γ : ℝ := 3 / 5
    benchmarkPStar.PosDef ∧
      discountedRiccatiRHS A B Q R γ benchmarkPStar = benchmarkPStar ∧
      discountedOptimalGain A B R γ benchmarkPStar = benchmarkKStar ∧
      (-0.4684 < benchmarkKStar 0 0 ∧ benchmarkKStar 0 0 < -0.4683) ∧
      IsDiscountedLyapunovSol (closedLoopCostMatrix Q R benchmarkKStar)
        (closedLoopMatrix A B benchmarkKStar) γ benchmarkPStar ∧
      ‖closedLoopMatrix A B benchmarkKStar‖ < 1 := by
  dsimp only
  have hsq61 : Real.sqrt 61 ^ 2 = 61 := Real.sq_sqrt (by norm_num)
  have h61_lb : (7.8102 : ℝ) < Real.sqrt 61 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7.8102)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h61_ub : Real.sqrt 61 < (7.8103 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7.8103)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hP_pos : 0 < (1 + Real.sqrt 61) / 6 := by linarith
  have hP_posDef : benchmarkPStar.PosDef := by
    have hdiag : benchmarkPStar = Matrix.diagonal ![(1 + Real.sqrt 61) / 6] := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i; exact hP_pos
  have hden_ne : (11 + Real.sqrt 61 : ℝ) ≠ 0 := by linarith
  have hH_inv : (discountedControlHessian (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (3 / 5) benchmarkPStar)⁻¹ =
      Matrix.of ![![10 / (11 + Real.sqrt 61)]] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j
    suffices (1 + (3 / 5 : ℝ) * ((1 + Real.sqrt 61) / 6)) * (10 / (11 + Real.sqrt 61)) = 1 by
      simpa [discountedControlHessian_def, benchmarkPStar, Matrix.mul_apply] using this
    have h1 : 1 + (3 / 5 : ℝ) * ((1 + Real.sqrt 61) / 6) = (11 + Real.sqrt 61) / 10 := by ring
    have h2 : (10 : ℝ) / (11 + Real.sqrt 61) = ((11 + Real.sqrt 61) / 10)⁻¹ :=
      (inv_div _ _).symm
    rw [h1, h2, mul_inv_cancel₀ (div_ne_zero hden_ne (by norm_num))]
  have hK_eq : discountedOptimalGain (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (3 / 5) benchmarkPStar =
      benchmarkKStar := by
    rw [discountedOptimalGain_def, hH_inv]
    ext i j; fin_cases i; fin_cases j
    suffices -((3 / 5 : ℝ) * (10 / (11 + Real.sqrt 61) * ((1 + Real.sqrt 61) / 6))) =
        (5 - Real.sqrt 61) / 6 by
      simpa [benchmarkPStar, benchmarkKStar] using this
    apply mul_right_cancel₀ hden_ne
    have h1 : -((3 / 5 : ℝ) * (10 / (11 + Real.sqrt 61) * ((1 + Real.sqrt 61) / 6))) *
        (11 + Real.sqrt 61) =
        -(1 + Real.sqrt 61) * ((10 / (11 + Real.sqrt 61)) * (11 + Real.sqrt 61)) / 10 := by
      ring
    rw [h1, div_mul_cancel₀ _ hden_ne]
    nlinarith [hsq61]
  have hLyap : IsDiscountedLyapunovSol
      (closedLoopCostMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        benchmarkKStar)
      (closedLoopMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        benchmarkKStar) (3 / 5) benchmarkPStar := by
    rw [isDiscountedLyapunovSol_iff]
    ext i j; fin_cases i; fin_cases j
    simp [closedLoopCostMatrix_def, closedLoopMatrix_def, benchmarkPStar, benchmarkKStar,
      Matrix.mul_apply]
    nlinarith [hsq61]
  have hRiccati : discountedRiccatiRHS (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (3 / 5) benchmarkPStar = benchmarkPStar := by
    have hP_symm : benchmarkPStar.IsSymm := hP_posDef.isHermitian
    have hS : IsUnit (discountedControlHessian (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (3 / 5) benchmarkPStar) :=
      (posDef_discountedControlHessian 1 Matrix.PosDef.one (by norm_num)
        hP_posDef.posSemidef).isUnit
    rw [← discountedLyapunov_optimalGain_eq_discountedRiccatiRHS _ _ _ (3 / 5)
      Matrix.isSymm_one hP_symm hS, hK_eq]
    exact (isDiscountedLyapunovSol_iff.mp hLyap).symm
  have hK_bounds : -0.4684 < benchmarkKStar 0 0 ∧ benchmarkKStar 0 0 < -0.4683 := by
    simp only [benchmarkKStar, Matrix.of_apply, Matrix.cons_val_zero]
    constructor <;> linarith
  have hAK_norm : ‖closedLoopMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) benchmarkKStar‖ < 1 := by
    set a : ℝ := (11 - Real.sqrt 61) / 6
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have ha_lt : a < 1 := by dsimp [a]; linarith
    have hAK_smul : closedLoopMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) benchmarkKStar =
        a • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      benchmark_closedLoopMatrix_eq
    rw [hAK_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos]
    calc a * ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ a * 1 :=
          mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le ha_pos.le
      _ = a := mul_one a
      _ < 1 := ha_lt
  exact ⟨hP_posDef, hRiccati, hK_eq, hK_bounds, hLyap, hAK_norm⟩

/-- **Intended-domain joint non-vacuity of Theorems 1 and 2 on the paper's benchmark LQR system**:
On the canonical infinite-product probability space
$\Omega = \mathbb{N} \to (\mathrm{Fin}\ 1 \to \mathbb{R})$ equipped with `Measure.infinitePi`, the
paper's scalar benchmark system ($A = B = Q = R = 1$, $\gamma = 3/5$, $K = K^\star$, $P = P^\star$)
with non-degenerate i.i.d. uniform disturbances on $[-1, 1]$ simultaneously satisfies all
hypotheses of Theorem 1 (`returnApprox_distributional_bellman_step`,
`returnExact_distributional_bellman_fixed_point`), Theorem 2 (`integral_abs_returnTail_le`,
`tendsto_returnApproxCDF_of_continuousAt`), the expectation identity
$\mathbb{E}[G^K(x)] = V^K(x)$ (`integral_returnExact_eq_quadraticValueFunction`), and CVaR
convergence (`abs_exactRiskObjective_sub_approxRiskObjective_le`, `tendsto_approxRiskObjective`). -/
theorem nonvacuity_benchmark_distributional_lqr :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (μ : Measure Ω₀) (_ : IsProbabilityMeasure μ)
      (D : Measure (Fin 1 → ℝ))
      (A B Q R K P : Matrix (Fin 1) (Fin 1) ℝ) (γ ρ_K σ₀ μ₀ : ℝ)
      (v₀ : Ω₀ → Fin 1 → ℝ) (w : ℕ → Ω₀ → Fin 1 → ℝ) (x : Fin 1 → ℝ),
      Q.PosDef ∧ R.PosDef ∧ P.PosDef ∧ P.IsSymm ∧
      0 < γ ∧ γ < 1 ∧
      IsDiscountedLyapunovSol (closedLoopCostMatrix Q R K) (closedLoopMatrix A B K) γ P ∧
      ‖closedLoopMatrix A B K‖ ≤ ρ_K ∧ ρ_K < 1 ∧ 0 < μ₀ ∧
      HasLaw v₀ D μ ∧ (∀ k, HasLaw (w k) D μ) ∧
      (∀ k, HasPDF (fun ω ↦ w k ω 0) μ volume) ∧
      iIndepFun (fun k ω ↦ prependDisturbance (v₀ ω) (fun t ↦ w t ω) k) μ ∧
      (∀ k, Measurable (w k)) ∧ iIndepFun w μ ∧
      (∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ) ∧
      (∀ k, 0 < ∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ∧
      (∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2) ∧
      (∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ) ∧
      (∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) ∧
      IdentDistrib (returnExact P (closedLoopMatrix A B K) γ w x)
        (bellmanRHS (closedLoopCostMatrix Q R K) P (closedLoopMatrix A B K) γ v₀ w x) μ μ ∧
      (∫ ω, returnExact P (closedLoopMatrix A B K) γ w x ω ∂μ) =
        quadraticValueFunction P (vecSecondMoment D id) γ x ∧
      Tendsto (fun N : ℕ ↦
        approxRiskObjective P (closedLoopMatrix A B K) γ (1 / 20) N w x μ) atTop
        (𝓝 (exactRiskObjective P (closedLoopMatrix A B K) γ (1 / 20) w x μ)) := by
  obtain ⟨hP_posDef, _, _, _, hLyap, hAK_norm⟩ := benchmark_scalar_riccati_and_gain
  have hP_symm : benchmarkPStar.IsSymm := hP_posDef.isHermitian
  set A_K := closedLoopMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) benchmarkKStar
  have hAK_stable : A_K.IsSchurStable := by
    have hlo : (5 : ℝ) < Real.sqrt 61 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hhi : Real.sqrt 61 < (11 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hr : |(11 - Real.sqrt 61) / 6| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [show A_K = ((11 - Real.sqrt 61) / 6) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from
      benchmark_closedLoopMatrix_eq]
    exact Matrix.isSchurStable_smul_one hr
  set x₀ : Fin 1 → ℝ := fun _ ↦ 1
  let embed : ℝ → Fin 1 → ℝ := fun u _ ↦ u
  have hembed : Measurable embed := measurable_pi_iff.mpr fun _ ↦ measurable_id
  let U1 : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  have : IsProbabilityMeasure U1 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let D : Measure (Fin 1 → ℝ) := U1.map embed
  have : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff hembed.aemeasurable).mpr inferInstance
  let ν : ℕ → Measure (Fin 1 → ℝ) := fun _ ↦ D
  let μ : Measure (ℕ → Fin 1 → ℝ) := Measure.infinitePi ν
  let v₀ : (ℕ → Fin 1 → ℝ) → Fin 1 → ℝ := fun ω ↦ ω 0
  let w : ℕ → (ℕ → Fin 1 → ℝ) → Fin 1 → ℝ := fun k ω ↦ ω (k + 1)
  have hξ_eq : (fun k (ω : ℕ → Fin 1 → ℝ) ↦ prependDisturbance (v₀ ω) (fun t ↦ w t ω) k) =
      fun k ω ↦ ω k := by
    ext k ω i
    cases k <;> simp [v₀, w]
  have hξ_indep : iIndepFun
      (fun k (ω : ℕ → Fin 1 → ℝ) ↦ prependDisturbance (v₀ ω) (fun t ↦ w t ω) k) μ := by
    rw [hξ_eq]
    exact iIndepFun_infinitePi (P := ν) (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hindep : iIndepFun w μ :=
    (iIndepFun_infinitePi (P := ν) (X := fun _ ↦ id) (fun _ ↦ measurable_id)).precomp
      (g := Nat.succ) Nat.succ_injective
  have hv₀_meas : Measurable v₀ := measurable_pi_apply 0
  have hw_meas : ∀ k, Measurable (w k) := fun k ↦ measurable_pi_apply (k + 1)
  have hv₀_law : HasLaw v₀ D μ :=
    ⟨hv₀_meas.aemeasurable, Measure.infinitePi_map_eval (μ := ν) 0⟩
  have hw_law : ∀ k, HasLaw (w k) D μ := fun k ↦
    ⟨(hw_meas k).aemeasurable, Measure.infinitePi_map_eval (μ := ν) (k + 1)⟩
  have hw₀_law : ∀ k, HasLaw (fun ω ↦ w k ω 0) U1 μ := fun k ↦ by
    have hev : Measurable (fun v : Fin 1 → ℝ ↦ v 0) := measurable_pi_apply 0
    refine ⟨(hev.comp (hw_meas k)).aemeasurable, ?_⟩
    change Measure.map ((fun v : Fin 1 → ℝ ↦ v 0) ∘ w k) μ = U1
    rw [← Measure.map_map hev (hw_meas k), (hw_law k).map_eq, Measure.map_map hev hembed]
    have hcomp : ((fun v : Fin 1 → ℝ ↦ v 0) ∘ embed) = id := rfl
    rw [hcomp, Measure.map_id]
  have hw_pdf : ∀ k, HasPDF (fun ω ↦ w k ω 0) μ volume := fun k ↦
    TauCeti.Probability.hasPDF_of_hasLaw_uniformMeasure (hw₀_law k)
  have hU1_sq_int : Integrable (fun u : ℝ ↦ u * u) U1 :=
    TauCeti.Probability.integrable_uniformMeasure (Continuous.integrableOn_Ioc (by fun_prop))
  have hU1_sq_eq : (∫ u, u * u ∂U1) = 1 / 3 := by
    rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1)]
    have heq : (fun u : ℝ ↦ u * u) = fun u : ℝ ↦ u ^ (2 : ℕ) := by ext u; ring
    rw [heq, integral_pow, smul_eq_mul]
    norm_num
  have hdot_cont : Continuous (fun v : Fin 1 → ℝ ↦ v ⬝ᵥ v) := by fun_prop
  have hD_sq : Integrable (fun v : Fin 1 → ℝ ↦ v ⬝ᵥ v) D := by
    refine (integrable_map_measure hdot_cont.aestronglyMeasurable hembed.aemeasurable).mpr ?_
    simpa [Function.comp_def, embed, dotProduct] using hU1_sq_int
  have hD_sq_eq : (∫ v : Fin 1 → ℝ, v ⬝ᵥ v ∂D) = 1 / 3 := by
    rw [integral_map hembed.aemeasurable hdot_cont.aestronglyMeasurable]
    simpa [embed, dotProduct] using hU1_sq_eq
  have hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ := fun k ↦
    (integrable_map_measure hdot_cont.aestronglyMeasurable (hw_meas k).aemeasurable).mp
      (by rw [(hw_law k).map_eq]; exact hD_sq)
  have hw_sq_eq : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) = 1 / 3 := fun k ↦ by
    rw [← integral_map (hw_meas k).aemeasurable hdot_cont.aestronglyMeasurable,
      (hw_law k).map_eq, hD_sq_eq]
  have hw_sq_pos : ∀ k, 0 < ∫ ω, w k ω ⬝ᵥ w k ω ∂μ := fun k ↦ by rw [hw_sq_eq k]; norm_num
  have hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ (1 : ℝ) ^ 2 := fun k ↦ by
    rw [hw_sq_eq k]; norm_num
  have hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ := fun k ↦ by
    refine (((hw_sq_int k).add (integrable_const (1 : ℝ))).div_const 2).mono'
      (measurable_norm_toLp.comp (hw_meas k)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← norm_toLp_sq_eq_dotProduct]
    nlinarith [sq_nonneg (‖WithLp.toLp 2 (w k ω)‖ - 1)]
  have hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ 1 := fun k ↦ by
    have hle : (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤
        ∫ ω, (w k ω ⬝ᵥ w k ω + 1) / 2 ∂μ := by
      refine integral_mono (hw_norm_int k)
        (((hw_sq_int k).add (integrable_const (1 : ℝ))).div_const 2) fun ω ↦ ?_
      rw [← norm_toLp_sq_eq_dotProduct]
      nlinarith [sq_nonneg (‖WithLp.toLp 2 (w k ω)‖ - 1)]
    have hint_rhs : (∫ ω, (w k ω ⬝ᵥ w k ω + 1) / 2 ∂μ) = 2 / 3 := by
      rw [integral_div, integral_add (hw_sq_int k) (integrable_const _),
        integral_const, probReal_univ, one_smul, hw_sq_eq k]
      norm_num
    linarith
  have hD_mean : ∀ i : Fin 1, ∫ v : Fin 1 → ℝ, v i ∂D = 0 := fun i ↦ by
    rw [integral_map hembed.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    simpa [embed] using TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have hBellman_exp :
      (∫ ω, returnExact benchmarkPStar A_K (3 / 5) w x₀ ω ∂μ) =
        quadraticValueFunction benchmarkPStar (vecSecondMoment D id) (3 / 5) x₀ :=
    integral_returnExact_eq_quadraticValueFunction benchmarkPStar A_K
      (by norm_num) (by norm_num) hAK_stable hw_law hindep hD_sq hD_mean x₀
  refine ⟨ℕ → Fin 1 → ℝ, inferInstance, μ, inferInstance, D,
    1, 1, 1, 1, benchmarkKStar, benchmarkPStar,
    3 / 5, ‖A_K‖, 1, 1, v₀, w, x₀,
    Matrix.PosDef.one, Matrix.PosDef.one, hP_posDef, hP_symm,
    by norm_num, by norm_num, hLyap, le_rfl, hAK_norm, zero_lt_one,
    hv₀_law, hw_law, hw_pdf, hξ_indep, hw_meas, hindep,
    hw_sq_int, hw_sq_pos, hw_sq_le, hw_norm_int, hw_norm_le,
    returnExact_distributional_bellman_fixed_point (by norm_num) (by norm_num)
      hP_symm hLyap hAK_stable hv₀_law hw_law hξ_indep hD_sq x₀,
    hBellman_exp,
    tendsto_approxRiskObjective benchmarkPStar A_K x₀
      (by norm_num) (by norm_num) le_rfl hAK_norm zero_le_one (by norm_num) (by norm_num)
      hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le⟩

end BenchmarkAndNonVacuity

end Papers.arxiv_2303_13657
