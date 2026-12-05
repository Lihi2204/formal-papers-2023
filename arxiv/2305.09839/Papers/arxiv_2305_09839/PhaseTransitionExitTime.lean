module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Luís Peixoto Considera, Simon
   Thalabard, "Spontaneous stochasticity in the presence of intermittency", arXiv:2305.09839
   (v1), https://arxiv.org/abs/2305.09839. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_09839.GaussianChaosOperators
public import Papers.arxiv_2305_09839.MultifractalRoughness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Intermittency-Induced Phase Transition and Mean-Field Exit Times

This module formalizes the paradoxical ordering $\xi_\gamma > \xi > \xi_K$, the mean-field
critical intermittency curve $\gamma_c(\xi) = \frac{1}{2}\sqrt{1 - \xi}$, the mean-field
closure reduction from $(\gamma\text{-BVP})$ to $\mathcal{L}_2^* \tau_1 = -1$, well-posedness and
exact integral representation of the mean-field separation time, two-sided comparison bounds
against the effective Kraichnan exit time
$\tau_1^{\mathrm{mf}}(\xi_\gamma) = (2(1 - \xi_\gamma)(1 - \xi_\gamma/2))^{-1}$, the
$\eta \to 0^+$ phase transition between finite separation times ($\gamma < \gamma_c$) and
divergent deterministic separation times ($\gamma \ge \gamma_c$), and the 3D homogeneous
isotropic turbulence parameter evaluation under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_09839.effectiveHurst_gt_of_lt_sqrt_two`: paradoxical strict ordering
  $\xi_K(\xi, \gamma) < \xi < \xi_\gamma(\xi, \gamma)$ for $0 < |\gamma| < \sqrt{2}$.
- `Papers.arxiv_2305_09839.criticalIntermittency`,
  `Papers.arxiv_2305_09839.criticalIntermittency_lt_gmc_threshold`,
  `Papers.arxiv_2305_09839.effectiveHurst_lt_one_iff`, and
  `Papers.arxiv_2305_09839.one_le_effectiveHurst_iff`: critical curve
  $\gamma_c(\xi) = \frac{1}{2}\sqrt{1 - \xi} < \sqrt{2}/2$ and exact phase-transition criterion.
- `Papers.arxiv_2305_09839.meanFieldClosureCoefficient` and
  `Papers.arxiv_2305_09839.tendsto_meanFieldClosureCoefficient`: reduction of the averaged
  $(\gamma\text{-BVP})$ under the mean-field closure to $\mathcal{L}_2^*$ as $Z_\eta \to \infty$.
- `Papers.arxiv_2305_09839.IsMeanFieldSeparationBVP`,
  `Papers.arxiv_2305_09839.isMeanFieldSeparationBVP_unique`,
  `Papers.arxiv_2305_09839.meanFieldExitTimeFinite`, and
  `Papers.arxiv_2305_09839.meanFieldExitTime`: well-posedness and exact double-integral
  solutions of $\mathcal{L}_2^* \tau_1 = -1$.
- `Papers.arxiv_2305_09839.kraichnanMeanFieldExitTime`,
  `Papers.arxiv_2305_09839.meanFieldExitTime_bounds`,
  `Papers.arxiv_2305_09839.tendsto_meanFieldExitTimeFinite_of_lt_critical`, and
  `Papers.arxiv_2305_09839.tendsto_meanFieldExitTimeFinite_of_ge_critical`: two-sided bounds
  in terms of $\tau_1^{\mathrm{mf}}(\xi_\gamma)$ and the $\eta \to 0^+$ phase transition.
- `Papers.arxiv_2305_09839.richardsonExponent` and
  `Papers.arxiv_2305_09839.hit_effectiveHurst_and_richardson`: 3D homogeneous isotropic
  turbulence parameter evaluation ($\xi = 0.69$, $\gamma = 0.15$).

## Source correspondence

- Source: `main.tex` (`arXiv:2305.09839v1`), Eqs. (12)–(15)
  (labels `eq:meanfield`, `eq:op3`, `eq:xigamma`, `eq:xigamma_critical`), line 310
  ($\tau_1^{\mathrm{mf}}(\xi_\gamma)$), and line 370 (3D HIT values).
- `Source discrepancies`: None. (At $\xi = 0.69$ and $\gamma = 0.15$, exact arithmetic gives
  $\xi_\gamma = 0.69 + 4(0.15)^2 = 0.78$, which the paper reports to two digits as
  $\xi_\gamma \simeq 0.77$ and $R \sim t^{1/(1 - \xi_\gamma/2)} \simeq t^{1.62}$.)
-/

public section

namespace Papers.arxiv_2305_09839

open MeasureTheory Filter Set intervalIntegral
open scoped Topology

/-! ### Paradoxical Ordering $\xi_\gamma > \xi > \xi_K$ and Critical Curve $\gamma_c(\xi)$ -/

/-- Paradoxical roughness–spontaneous-stochasticity ordering (`eq:xigamma`, lines 278–280):
for any Hurst parameter $\xi \in \mathbb{R}$ and $0 < |\gamma| < \sqrt{2}$, multifractality
strictly decreases the Kolmogorov sample-path roughness $\xi_K$ below $\xi$ while strictly
increasing the effective driving Hurst exponent $\xi_\gamma$ above $\xi$:
$\xi_K(\xi, \gamma) < \xi < \xi_\gamma(\xi, \gamma)$. -/
theorem effectiveHurst_gt_of_lt_sqrt_two {ξ γ : ℝ} (hγ₀ : γ ≠ 0) (hγ₁ : |γ| < Real.sqrt 2) :
    kolmogorovRoughness ξ γ < ξ ∧ ξ < effectiveHurst ξ γ :=
  ⟨kolmogorovRoughness_lt hγ₀ hγ₁, effectiveHurst_gt hγ₀⟩

/-- Weak paradoxical ordering $\xi_K(\xi, \gamma) \le \xi \le \xi_\gamma(\xi, \gamma)$ for all
$|\gamma| \le \sqrt{2}$. -/
theorem effectiveHurst_ge_of_le_sqrt_two {ξ γ : ℝ} (hγ : |γ| ≤ Real.sqrt 2) :
    kolmogorovRoughness ξ γ ≤ ξ ∧ ξ ≤ effectiveHurst ξ γ :=
  ⟨kolmogorovRoughness_le hγ, effectiveHurst_le ξ γ⟩

/-- Mean-field critical intermittency curve $\gamma_c(\xi) = \frac{1}{2}\sqrt{1 - \xi}$
(`eq:xigamma_critical`, line 284). -/
noncomputable def criticalIntermittency (ξ : ℝ) : ℝ :=
  Real.sqrt (1 - ξ) / 2

/-- Defining equation for `criticalIntermittency`. -/
theorem criticalIntermittency_def (ξ : ℝ) :
    criticalIntermittency ξ = Real.sqrt (1 - ξ) / 2 := by rfl

/-- Nonnegativity of the critical intermittency curve $\gamma_c(\xi) \ge 0$. -/
theorem criticalIntermittency_nonneg (ξ : ℝ) : 0 ≤ criticalIntermittency ξ := by
  rw [criticalIntermittency_def]
  exact div_nonneg (Real.sqrt_nonneg _) two_pos.le

/-- For $\xi < 1$, the critical intermittency $\gamma_c(\xi)$ is strictly positive. -/
theorem criticalIntermittency_pos_of_lt_one {ξ : ℝ} (hξ : ξ < 1) :
    0 < criticalIntermittency ξ := by
  rw [criticalIntermittency_def]
  exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hξ)) two_pos

/-- At the monofractal deterministic boundary $\xi = 1$, $\gamma_c(1) = 0$ (line 287). -/
@[simp]
theorem criticalIntermittency_one : criticalIntermittency 1 = 0 := by
  simp [criticalIntermittency_def]

/-- At the log-correlated limit $\xi = 0$, $\gamma_c(0) = 1/2$ (line 287). -/
@[simp]
theorem criticalIntermittency_zero : criticalIntermittency 0 = 1 / 2 := by
  simp [criticalIntermittency_def]

/-- Square identity $4 \gamma_c(\xi)^2 = 1 - \xi$ for $\xi \le 1$. -/
theorem four_mul_criticalIntermittency_sq {ξ : ℝ} (hξ : ξ ≤ 1) :
    4 * criticalIntermittency ξ ^ 2 = 1 - ξ := by
  rw [criticalIntermittency_def]
  have hsq : Real.sqrt (1 - ξ) ^ 2 = 1 - ξ := Real.sq_sqrt (sub_nonneg.mpr hξ)
  calc
    4 * (Real.sqrt (1 - ξ) / 2) ^ 2 = Real.sqrt (1 - ξ) ^ 2 := by ring
    _ = 1 - ξ := hsq

/-- For all $0 \le \xi \le 1$, the critical intermittency satisfies
$\gamma_c(\xi) \le 1/2 < \sqrt{2}/2$, so the phase transition occurs strictly inside the
subcritical Gaussian multiplicative chaos regime $[0, \sqrt{2}/2)$ (line 287). -/
theorem criticalIntermittency_lt_gmc_threshold {ξ : ℝ} (hξ₀ : 0 ≤ ξ) :
    criticalIntermittency ξ ≤ 1 / 2 ∧ criticalIntermittency ξ < Real.sqrt 2 / 2 := by
  rw [criticalIntermittency_def]
  have hsqrt_le : Real.sqrt (1 - ξ) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
  have h1_lt : (1 : ℝ) < Real.sqrt 2 :=
    Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one one_lt_two)
  exact ⟨by linarith, by linarith⟩

/-- For $0 < \xi \le 1$, $\gamma_c(\xi) < 1/2$ strictly. -/
theorem criticalIntermittency_lt_half {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1) :
    criticalIntermittency ξ < 1 / 2 := by
  rw [criticalIntermittency_def]
  have hsqrt_lt : Real.sqrt (1 - ξ) < 1 :=
    (Real.sqrt_lt_sqrt (sub_nonneg.mpr hξ₁) (by linarith)).trans_eq Real.sqrt_one
  linarith

/-- Strict antitonicity of the critical curve $\xi \mapsto \gamma_c(\xi)$ on $(-\infty, 1]$. -/
theorem criticalIntermittency_strictAntiOn :
    StrictAntiOn criticalIntermittency (Set.Iic 1) := by
  intro ξ₁ _ ξ₂ hξ₂ h₁₂
  rw [criticalIntermittency_def, criticalIntermittency_def]
  have hlt : Real.sqrt (1 - ξ₂) < Real.sqrt (1 - ξ₁) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr hξ₂) (by linarith)
  linarith

/-- Spontaneously stochastic regime criterion (`eq:xigamma_critical`, line 286):
for $\xi < 1$, the effective driving Hurst exponent satisfies $\xi_\gamma(\xi, \gamma) < 1$ if
and only if $|\gamma| < \gamma_c(\xi)$. -/
theorem effectiveHurst_lt_one_iff {ξ γ : ℝ} (hξ : ξ < 1) :
    effectiveHurst ξ γ < 1 ↔ |γ| < criticalIntermittency ξ := by
  have h4 : 4 * criticalIntermittency ξ ^ 2 = 1 - ξ := four_mul_criticalIntermittency_sq hξ.le
  have hgc : 0 < criticalIntermittency ξ := criticalIntermittency_pos_of_lt_one hξ
  rw [effectiveHurst_def]
  constructor
  · intro hlt
    have hsq : |γ| ^ 2 < criticalIntermittency ξ ^ 2 := by
      rw [sq_abs]
      linarith
    nlinarith [abs_nonneg γ]
  · intro habs
    have hsq : γ ^ 2 < criticalIntermittency ξ ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg γ]
    linarith

/-- Deterministic regime criterion (`eq:xigamma_critical`, line 286):
for $\xi \le 1$, the effective driving Hurst exponent satisfies $1 \le \xi_\gamma(\xi, \gamma)$ if
and only if $\gamma_c(\xi) \le |\gamma|$. -/
theorem one_le_effectiveHurst_iff {ξ γ : ℝ} (hξ : ξ ≤ 1) :
    1 ≤ effectiveHurst ξ γ ↔ criticalIntermittency ξ ≤ |γ| := by
  rcases lt_or_eq_of_le hξ with hlt | rfl
  · rw [← not_lt, ← not_lt, effectiveHurst_lt_one_iff hlt]
  · simp [effectiveHurst_def, sq_nonneg]

/-- Exact critical locus $\xi_\gamma(\xi, \gamma) = 1 \iff |\gamma| = \gamma_c(\xi)$ for
$\xi \le 1$. -/
theorem effectiveHurst_eq_one_iff {ξ γ : ℝ} (hξ : ξ ≤ 1) :
    effectiveHurst ξ γ = 1 ↔ |γ| = criticalIntermittency ξ := by
  have h4 : 4 * criticalIntermittency ξ ^ 2 = 1 - ξ := four_mul_criticalIntermittency_sq hξ
  have hgc : 0 ≤ criticalIntermittency ξ := criticalIntermittency_nonneg ξ
  rw [effectiveHurst_def]
  constructor
  · intro heq
    have hsq : |γ| ^ 2 = criticalIntermittency ξ ^ 2 := by
      rw [sq_abs]
      linarith
    nlinarith [abs_nonneg γ]
  · intro habs
    have hsq : γ ^ 2 = criticalIntermittency ξ ^ 2 := by
      rw [← sq_abs, habs]
    linarith

/-! ### Mean-Field Closure Reduction from $(\gamma\text{-BVP})$ to $\mathcal{L}_2^*$ -/

/-- Pre-asymptotic mean-field diffusion coefficient obtained after averaging $(\gamma\text{-BVP})$
under the closure $\mathbb{E}[e^{\gamma \Delta Y} T_1^Y] = \mathbb{E}[e^{\gamma \Delta Y}] \tau_1$
and substituting $\mathbb{E}[e^{2\gamma \Delta Y}] = z^4 r^{4\gamma^2}$ (`eq:meanfield`–`eq:op3`,
lines 263–273):
$\frac{1}{2 z^4}\bigl(r^\xi + z^4 r^{4\gamma^2}(2 - r^\xi)\bigr) r^\xi$. -/
noncomputable def meanFieldClosureCoefficient (ξ γ z r : ℝ) : ℝ :=
  (r ^ ξ + z ^ 4 * r ^ (4 * γ ^ 2) * (2 - r ^ ξ)) * r ^ ξ / (2 * z ^ 4)

/-- Defining equation for `meanFieldClosureCoefficient`. -/
theorem meanFieldClosureCoefficient_def (ξ γ z r : ℝ) :
    meanFieldClosureCoefficient ξ γ z r =
      (r ^ ξ + z ^ 4 * r ^ (4 * γ ^ 2) * (2 - r ^ ξ)) * r ^ ξ / (2 * z ^ 4) := by rfl

/-- Exact decomposition separating the subleading $O(Z_\eta^{-4})$ term from the leading
$\mathcal{L}_2^*$ diffusion coefficient $(1 - r^\xi / 2) r^{\xi + 4\gamma^2}$ for $r > 0$ and
$z \ne 0$. -/
theorem meanFieldClosureCoefficient_eq {ξ γ z r : ℝ} (hr : 0 < r) (hz : z ≠ 0) :
    meanFieldClosureCoefficient ξ γ z r =
      r ^ (2 * ξ) / (2 * z ^ 4) + (1 - r ^ ξ / 2) * r ^ effectiveHurst ξ γ := by
  have hz4 : z ^ 4 ≠ 0 := pow_ne_zero 4 hz
  have hr_add : r ^ (4 * γ ^ 2) * r ^ ξ = r ^ effectiveHurst ξ γ := by
    rw [← Real.rpow_add hr, effectiveHurst_def]
    congr 1
    ring
  have hr_two : r ^ ξ * r ^ ξ = r ^ (2 * ξ) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  rw [meanFieldClosureCoefficient_def]
  calc
    (r ^ ξ + z ^ 4 * r ^ (4 * γ ^ 2) * (2 - r ^ ξ)) * r ^ ξ / (2 * z ^ 4) =
        (r ^ ξ * r ^ ξ) / (2 * z ^ 4) +
          (z ^ 4 / z ^ 4) * ((2 - r ^ ξ) / 2) * (r ^ (4 * γ ^ 2) * r ^ ξ) := by ring
    _ = r ^ (2 * ξ) / (2 * z ^ 4) + (1 - r ^ ξ / 2) * r ^ effectiveHurst ξ γ := by
        rw [hr_two, hr_add, div_self hz4]
        ring

/-- In the vanishing-regularization limit $Z_\eta \to +\infty$, the mean-field closure operator
converges pointwise on $r > 0$ to the effective operator $\mathcal{L}_2^*$ (`eq:op3`). -/
theorem tendsto_meanFieldClosureCoefficient (ξ γ : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun z : ℝ ↦ meanFieldClosureCoefficient ξ γ z r) atTop
      (𝓝 ((1 - r ^ ξ / 2) * r ^ effectiveHurst ξ γ)) := by
  have hev : (fun z : ℝ ↦ meanFieldClosureCoefficient ξ γ z r) =ᶠ[atTop]
      fun z : ℝ ↦ r ^ (2 * ξ) / (2 * z ^ 4) + (1 - r ^ ξ / 2) * r ^ effectiveHurst ξ γ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact meanFieldClosureCoefficient_eq hr hz.ne'
  rw [tendsto_congr' hev]
  have hz4 : Tendsto (fun z : ℝ ↦ 2 * z ^ 4) atTop atTop :=
    Tendsto.const_mul_atTop zero_lt_two (tendsto_pow_atTop (by decide : 4 ≠ 0))
  have hzero : Tendsto (fun z : ℝ ↦ r ^ (2 * ξ) / (2 * z ^ 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hz4
  simpa using hzero.add tendsto_const_nhds

/-! ### Mean-Field Boundary-Value Problem $\mathcal{L}_2^* \tau_1 = -1$ and Exact Solution -/

/-- The mean-field separation-time boundary-value problem on $[\eta, 1]$ (`eq:op3`, line 269):
$\mathcal{L}_2^* \tau_1 = -1$ on $(\eta, 1)$ with $\tau_1(1) = 0$ and
$\partial_r^+ \tau_1(\eta) = 0$. Setting $\eta = 0$ recovers the limiting BVP on $[0, 1]$. -/
structure IsMeanFieldSeparationBVP (ξ γ η : ℝ) (τ : ℝ → ℝ) : Prop where
  /-- Continuity of $\tau$ on $[\eta, 1]$. -/
  continuousOn : ContinuousOn τ (Set.Icc η 1)
  /-- Differentiability of $\tau$ on $(\eta, 1)$. -/
  differentiableOn : DifferentiableOn ℝ τ (Set.Ioo η 1)
  /-- Second-order differentiability of $\tau$ at every interior point $r \in (\eta, 1)$. -/
  deriv_differentiableAt : ∀ r ∈ Set.Ioo η 1, DifferentiableAt ℝ (deriv τ) r
  /-- Differential equation $\mathcal{L}_2^* \tau(r) = -1$ on $(\eta, 1)$. -/
  ode : ∀ r ∈ Set.Ioo η 1, meanFieldGenerator ξ γ τ r = -1
  /-- Absorbing exit boundary condition $\tau(1) = 0$. -/
  dirichlet_one : τ 1 = 0
  /-- Reflecting inner boundary condition $\partial_r^+ \tau(\eta) = 0$. -/
  neumann_eta : HasDerivWithinAt τ 0 (Set.Ici η) η

private lemma isMeanFieldSeparationBVP_deriv_deriv_neg {ξ γ η : ℝ} {τ : ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hη₀ : 0 ≤ η) (hτ : IsMeanFieldSeparationBVP ξ γ η τ)
    {r : ℝ} (hr : r ∈ Set.Ioo η 1) :
    deriv (deriv τ) r < 0 := by
  have hvar : 0 < meanFieldVariance ξ γ r :=
    meanFieldVariance_pos hξ (lt_of_le_of_lt hη₀ hr.1) hr.2.le
  have hode := hτ.ode r hr
  rw [meanFieldGenerator_def, ProbabilityTheory.diffusionGenerator_zero_drift] at hode
  nlinarith

/-- Any solution $\tau$ of the mean-field BVP on $[\eta, 1]$ with $\eta \ge 0$ has strictly
negative first derivative throughout $(\eta, 1)$. -/
theorem isMeanFieldSeparationBVP_deriv_neg {ξ γ η : ℝ} {τ : ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hη₀ : 0 ≤ η) (hτ : IsMeanFieldSeparationBVP ξ γ η τ)
    {r : ℝ} (hr : r ∈ Set.Ioo η 1) :
    deriv τ r < 0 := by
  have hd_cont : ContinuousOn (deriv τ) (Set.Ioo η 1) := fun y hy ↦
    (hτ.deriv_differentiableAt y hy).continuousAt.continuousWithinAt
  have hd_anti : StrictAntiOn (deriv τ) (Set.Ioo η 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo η 1) hd_cont
    intro y hy
    rw [interior_Ioo] at hy
    exact isMeanFieldSeparationBVP_deriv_deriv_neg hξ hη₀ hτ hy
  by_contra hnonneg
  push Not at hnonneg
  let r₀ : ℝ := (η + r) / 2
  have hr₀_mem : r₀ ∈ Set.Ioo η 1 := by
    dsimp [r₀]
    exact ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩
  have hr₀_lt : r₀ < r := by dsimp [r₀]; linarith [hr.1]
  have hd_r₀_pos : 0 < deriv τ r₀ := lt_of_le_of_lt hnonneg (hd_anti hr₀_mem hr hr₀_lt)
  have hslope_gt : ∀ x ∈ Set.Ioo η r₀, deriv τ r₀ < slope τ η x := by
    intro x hx
    have hIcc : Set.Icc η x ⊆ Set.Icc η 1 :=
      Set.Icc_subset_Icc_right (hx.2.le.trans hr₀_mem.2.le)
    have hIoo : Set.Ioo η x ⊆ Set.Ioo η 1 :=
      Set.Ioo_subset_Ioo_right (hx.2.le.trans hr₀_mem.2.le)
    obtain ⟨c, hc, hcmvt⟩ :=
      exists_deriv_eq_slope τ hx.1 (hτ.continuousOn.mono hIcc) (hτ.differentiableOn.mono hIoo)
    have hlt_c : c < r₀ := lt_trans hc.2 hx.2
    rw [← slope_def_field] at hcmvt
    rw [← hcmvt]
    exact hd_anti (hIoo hc) hr₀_mem hlt_c
  have htend : Tendsto (slope τ η) (𝓝[>] η) (𝓝 0) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp hτ.neumann_eta
    have hset : Set.Ici η \ {η} = Set.Ioi η := by
      ext x
      simp [lt_iff_le_and_ne]
    rwa [hset] at hs
  have hev : ∀ᶠ x in 𝓝[>] η, deriv τ r₀ ≤ slope τ η x :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT hr₀_mem.1) fun x hx ↦ (hslope_gt x hx).le
  have hle0 : deriv τ r₀ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend hev
  linarith

/-- Any solution $\tau$ of the mean-field BVP is strictly decreasing on $[\eta, 1]$. -/
theorem isMeanFieldSeparationBVP_strictAntiOn {ξ γ η : ℝ} {τ : ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hη₀ : 0 ≤ η) (hτ : IsMeanFieldSeparationBVP ξ γ η τ) :
    StrictAntiOn τ (Set.Icc η 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc η 1) hτ.continuousOn
  intro r hr
  rw [interior_Icc] at hr
  exact isMeanFieldSeparationBVP_deriv_neg hξ hη₀ hτ hr

/-- Any solution $\tau$ of the mean-field BVP is strictly positive on $[\eta, 1)$. -/
theorem isMeanFieldSeparationBVP_pos {ξ γ η : ℝ} {τ : ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hη₀ : 0 ≤ η) (hτ : IsMeanFieldSeparationBVP ξ γ η τ)
    {r : ℝ} (hr : r ∈ Set.Ico η 1) :
    0 < τ r := by
  have hanti := isMeanFieldSeparationBVP_strictAntiOn hξ hη₀ hτ
  have h1 : (1 : ℝ) ∈ Set.Icc η 1 := ⟨hr.1.trans hr.2.le, le_rfl⟩
  rw [← hτ.dirichlet_one]
  exact hanti ⟨hr.1, hr.2.le⟩ h1 hr.2

/-- Uniqueness of solutions to the mean-field BVP $\mathcal{L}_2^* \tau_1 = -1$ on $[\eta, 1]$
for all $0 \le \xi$ and $0 \le \eta < 1$ (including the limiting case $\eta = 0$). -/
theorem isMeanFieldSeparationBVP_unique {ξ γ η : ℝ} {τ₁ τ₂ : ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hτ₁ : IsMeanFieldSeparationBVP ξ γ η τ₁)
    (hτ₂ : IsMeanFieldSeparationBVP ξ γ η τ₂) :
    ∀ r ∈ Set.Icc η 1, τ₁ r = τ₂ r := by
  let u : ℝ → ℝ := τ₁ - τ₂
  have hu_cont : ContinuousOn u (Set.Icc η 1) := hτ₁.continuousOn.sub hτ₂.continuousOn
  have hu_diff : DifferentiableOn ℝ u (Set.Ioo η 1) :=
    hτ₁.differentiableOn.sub hτ₂.differentiableOn
  have hdu_eq : Set.EqOn (deriv u) (fun r ↦ deriv τ₁ r - deriv τ₂ r) (Set.Ioo η 1) := by
    intro r hr
    exact deriv_sub ((hτ₁.differentiableOn r hr).differentiableAt (isOpen_Ioo.mem_nhds hr))
      ((hτ₂.differentiableOn r hr).differentiableAt (isOpen_Ioo.mem_nhds hr))
  have hdu_ev : ∀ r ∈ Set.Ioo η 1, deriv u =ᶠ[𝓝 r] fun y ↦ deriv τ₁ y - deriv τ₂ y := by
    intro r hr
    filter_upwards [isOpen_Ioo.mem_nhds hr] with y hy
    exact hdu_eq hy
  have hdu_diff : DifferentiableOn ℝ (deriv u) (Set.Ioo η 1) := by
    intro r hr
    have hd12 : DifferentiableAt ℝ (fun y ↦ deriv τ₁ y - deriv τ₂ y) r :=
      (hτ₁.deriv_differentiableAt r hr).sub (hτ₂.deriv_differentiableAt r hr)
    exact (hd12.congr_of_eventuallyEq (hdu_ev r hr)).differentiableWithinAt
  have hdu_deriv_zero : Set.EqOn (deriv (deriv u)) (fun _ ↦ 0) (Set.Ioo η 1) := by
    intro r hr
    have hev_deriv : deriv (deriv u) r = deriv (fun y ↦ deriv τ₁ y - deriv τ₂ y) r :=
      (hdu_ev r hr).deriv_eq
    have hd_sub : deriv (fun y ↦ deriv τ₁ y - deriv τ₂ y) r =
        deriv (deriv τ₁) r - deriv (deriv τ₂) r :=
      deriv_sub (hτ₁.deriv_differentiableAt r hr) (hτ₂.deriv_differentiableAt r hr)
    have hvar_pos : 0 < meanFieldVariance ξ γ r :=
      meanFieldVariance_pos hξ (lt_of_le_of_lt hη₀ hr.1) hr.2.le
    have hode₁ := hτ₁.ode r hr
    have hode₂ := hτ₂.ode r hr
    rw [meanFieldGenerator_def, ProbabilityTheory.diffusionGenerator_zero_drift] at hode₁ hode₂
    have heq2 : deriv (deriv τ₁) r = deriv (deriv τ₂) r := by
      have hmul : meanFieldVariance ξ γ r * (deriv (deriv τ₁) r - deriv (deriv τ₂) r) = 0 := by
        linarith
      rcases mul_eq_zero.mp hmul with h0 | hdiff
      · exact absurd h0 hvar_pos.ne'
      · exact sub_eq_zero.mp hdiff
    rw [hev_deriv, hd_sub, heq2, sub_self]
  obtain ⟨C, hC⟩ :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo η 1).isPreconnected hdu_diff
      hdu_deriv_zero
  have hu_neu : HasDerivWithinAt u 0 (Set.Ici η) η := by
    simpa [u, sub_zero] using hτ₁.neumann_eta.sub hτ₂.neumann_eta
  have htend0 : Tendsto (slope u η) (𝓝[>] η) (𝓝 0) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp hu_neu
    have hset : Set.Ici η \ {η} = Set.Ioi η := by
      ext x
      simp [lt_iff_le_and_ne]
    rwa [hset] at hs
  have htendC : Tendsto (slope u η) (𝓝[>] η) (𝓝 C) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hη₁] with x hx
    have hIcc : Set.Icc η x ⊆ Set.Icc η 1 := Set.Icc_subset_Icc_right hx.2.le
    have hIoo : Set.Ioo η x ⊆ Set.Ioo η 1 := Set.Ioo_subset_Ioo_right hx.2.le
    obtain ⟨c, hc, hcmvt⟩ :=
      exists_deriv_eq_slope u hx.1 (hu_cont.mono hIcc) (hu_diff.mono hIoo)
    rw [← slope_def_field] at hcmvt
    rw [← hcmvt, hC c (hIoo hc)]
  have hC0 : C = 0 := tendsto_nhds_unique htendC htend0
  have hdu0 : Set.EqOn (deriv u) (fun _ ↦ 0) (Set.Ioo η 1) := by
    intro r hr
    rw [hC r hr, hC0]
  obtain ⟨K, hK⟩ :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo η 1).isPreconnected hu_diff hdu0
  have hu_eq_K : Set.EqOn u (fun _ ↦ K) (Set.Icc η 1) := by
    intro r hr
    have hr_cl : r ∈ closure (Set.Ioo η 1) := by rwa [closure_Ioo hη₁.ne]
    have : (𝓝[Set.Ioo η 1] r).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hr_cl
    have ht1 : Tendsto u (𝓝[Set.Ioo η 1] r) (𝓝 (u r)) :=
      (hu_cont r hr).tendsto.mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
    have ht2 : Tendsto u (𝓝[Set.Ioo η 1] r) (𝓝 K) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ (hK y hy).symm)
    exact tendsto_nhds_unique ht1 ht2
  have hK0 : K = 0 := by
    have h1 := hu_eq_K (right_mem_Icc.mpr hη₁.le)
    have hu1 : u 1 = 0 := by simp [u, hτ₁.dirichlet_one, hτ₂.dirichlet_one]
    linarith
  intro r hr
  have hur : u r = 0 := by rw [hu_eq_K hr, hK0]
  exact sub_eq_zero.mp hur

/-- Reciprocal diffusion coefficient $\bigl((1 - s^\xi / 2) s^{\xi_\gamma}\bigr)^{-1}$
appearing in the exact double-integral solution of $\mathcal{L}_2^* \tau_1 = -1$. -/
noncomputable def meanFieldIntegrand (ξ γ s : ℝ) : ℝ :=
  ((1 - s ^ ξ / 2) * s ^ effectiveHurst ξ γ)⁻¹

/-- Defining equation for `meanFieldIntegrand`. -/
theorem meanFieldIntegrand_def (ξ γ s : ℝ) :
    meanFieldIntegrand ξ γ s = ((1 - s ^ ξ / 2) * s ^ effectiveHurst ξ γ)⁻¹ := by rfl

/-- Exact mean-field separation time on $[\eta, 1]$ for positive regularization scale $\eta > 0$:
$\tau_{1,\eta}(r) = \int_r^1 \int_\eta^u \frac{ds}{(1 - s^\xi / 2) s^{\xi_\gamma}}\,du$. -/
noncomputable def meanFieldExitTimeFinite (ξ γ η r : ℝ) : ℝ :=
  ∫ u in r..1, ∫ s in η..u, meanFieldIntegrand ξ γ s

/-- Defining equation for `meanFieldExitTimeFinite`. -/
theorem meanFieldExitTimeFinite_def (ξ γ η r : ℝ) :
    meanFieldExitTimeFinite ξ γ η r =
      ∫ u in r..1, ∫ s in η..u, meanFieldIntegrand ξ γ s := by rfl

/-- Limiting mean-field separation time on $[0, 1]$ in the spontaneously stochastic regime
$\xi_\gamma < 1$:
$\tau_1(r) = \int_r^1 \int_0^u \frac{ds}{(1 - s^\xi / 2) s^{\xi_\gamma}}\,du$. -/
noncomputable def meanFieldExitTime (ξ γ r : ℝ) : ℝ :=
  ∫ u in r..1, ∫ s in (0 : ℝ)..u, meanFieldIntegrand ξ γ s

/-- Defining equation for `meanFieldExitTime`. -/
theorem meanFieldExitTime_def (ξ γ r : ℝ) :
    meanFieldExitTime ξ γ r =
      ∫ u in r..1, ∫ s in (0 : ℝ)..u, meanFieldIntegrand ξ γ s := by rfl

private lemma meanFieldIntegrand_pos {ξ γ s : ℝ}
    (hξ : 0 ≤ ξ) (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    0 < meanFieldIntegrand ξ γ s := by
  have hp₁ : s ^ ξ ≤ 1 := Real.rpow_le_one hs₀.le hs₁ hξ
  have heff : 0 < s ^ effectiveHurst ξ γ := Real.rpow_pos_of_pos hs₀ _
  rw [meanFieldIntegrand_def]
  exact inv_pos.mpr (mul_pos (by linarith) heff)

private lemma continuousAt_meanFieldIntegrand {ξ γ s : ℝ}
    (hξ : 0 ≤ ξ) (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    ContinuousAt (meanFieldIntegrand ξ γ) s := by
  have h1 : ContinuousAt (fun x : ℝ ↦ 1 - x ^ ξ / 2) s :=
    continuousAt_const.sub ((Real.continuousAt_rpow_const _ _ (Or.inl hs₀.ne')).div_const 2)
  have h2 : ContinuousAt (fun x : ℝ ↦ x ^ effectiveHurst ξ γ) s :=
    Real.continuousAt_rpow_const _ _ (Or.inl hs₀.ne')
  have hne : (1 - s ^ ξ / 2) * s ^ effectiveHurst ξ γ ≠ 0 := by
    have hp₁ : s ^ ξ ≤ 1 := Real.rpow_le_one hs₀.le hs₁ hξ
    have heff : 0 < s ^ effectiveHurst ξ γ := Real.rpow_pos_of_pos hs₀ _
    exact mul_ne_zero (by linarith) heff.ne'
  exact (h1.mul h2).inv₀ hne

private lemma continuousOn_meanFieldIntegrand_Icc {ξ γ a b : ℝ}
    (hξ : 0 ≤ ξ) (ha : 0 < a) (hb : b ≤ 1) :
    ContinuousOn (meanFieldIntegrand ξ γ) (Set.Icc a b) := fun _ hs ↦
  (continuousAt_meanFieldIntegrand hξ (lt_of_lt_of_le ha hs.1) (hs.2.trans hb)).continuousWithinAt

private lemma measurable_meanFieldIntegrand (ξ γ : ℝ) : Measurable (meanFieldIntegrand ξ γ) := by
  unfold meanFieldIntegrand
  fun_prop

private lemma stronglyMeasurableAtFilter_meanFieldIntegrand (ξ γ : ℝ) (l : Filter ℝ) :
    StronglyMeasurableAtFilter (meanFieldIntegrand ξ γ) l volume :=
  ⟨Set.univ, Filter.univ_mem, (measurable_meanFieldIntegrand ξ γ).aestronglyMeasurable⟩

private lemma intervalIntegrable_meanFieldIntegrand_Icc {ξ γ a b : ℝ}
    (hξ : 0 ≤ ξ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (meanFieldIntegrand ξ γ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact ((continuousOn_meanFieldIntegrand_Icc hξ ha hb).integrableOn_Icc).mono_set
    Set.Ioc_subset_Icc_self

private lemma meanFieldIntegrand_bounds {ξ γ s : ℝ}
    (hξ : 0 ≤ ξ) (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    s ^ (-effectiveHurst ξ γ) ≤ meanFieldIntegrand ξ γ s ∧
      meanFieldIntegrand ξ γ s ≤ 2 * s ^ (-effectiveHurst ξ γ) := by
  have hp₀ : 0 ≤ s ^ ξ := Real.rpow_nonneg hs₀.le ξ
  have hp₁ : s ^ ξ ≤ 1 := Real.rpow_le_one hs₀.le hs₁ hξ
  have hinv_eq : (s ^ effectiveHurst ξ γ)⁻¹ = s ^ (-effectiveHurst ξ γ) :=
    (Real.rpow_neg hs₀.le (effectiveHurst ξ γ)).symm
  rw [meanFieldIntegrand_def, mul_inv, hinv_eq]
  have hhalf : (1 / 2 : ℝ) ≤ 1 - s ^ ξ / 2 := by linarith
  have hle1 : 1 - s ^ ξ / 2 ≤ 1 := by linarith
  have hinv_ge : 1 ≤ (1 - s ^ ξ / 2)⁻¹ := (one_le_inv₀ (by linarith)).mpr hle1
  have hinv_le : (1 - s ^ ξ / 2)⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
    norm_num at h
    exact h
  constructor
  · simpa using mul_le_mul_of_nonneg_right hinv_ge (Real.rpow_nonneg hs₀.le _)
  · exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hs₀.le _)

/-- For any $\xi \ge 0$, $\gamma \in \mathbb{R}$, and $0 < \eta < 1$,
`meanFieldExitTimeFinite ξ γ η` is the unique solution of `IsMeanFieldSeparationBVP ξ γ η`. -/
theorem isMeanFieldSeparationBVP_meanFieldExitTimeFinite {ξ γ η : ℝ}
    (hξ : 0 ≤ ξ) (hη₀ : 0 < η) (hη₁ : η < 1) :
    IsMeanFieldSeparationBVP ξ γ η (meanFieldExitTimeFinite ξ γ η) := by
  let f : ℝ → ℝ := meanFieldIntegrand ξ γ
  let g : ℝ → ℝ := fun u ↦ ∫ s in η..u, f s
  have hf_int_full : IntervalIntegrable f volume η 1 :=
    intervalIntegrable_meanFieldIntegrand_Icc hξ hη₀ hη₁.le le_rfl
  have hg_hasDeriv : ∀ u ∈ Set.Icc η 1, HasDerivAt g (f u) u := by
    intro u hu
    have hf_int : IntervalIntegrable f volume η u :=
      hf_int_full.mono_set (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hη₁.le ▸ hu))
    have hcont : ContinuousAt f u :=
      continuousAt_meanFieldIntegrand hξ (lt_of_lt_of_le hη₀ hu.1) hu.2
    exact integral_hasDerivAt_right hf_int
      (stronglyMeasurableAtFilter_meanFieldIntegrand ξ γ _) hcont
  have hg_cont : ContinuousOn g (Set.Icc η 1) := fun u hu ↦
    (hg_hasDeriv u hu).continuousAt.continuousWithinAt
  have hg_int_full : IntervalIntegrable g volume η 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hη₁.le]
    exact hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have htau_eq : ∀ r ∈ Set.Icc η 1,
      meanFieldExitTimeFinite ξ γ η r = (∫ u in η..1, g u) - ∫ u in η..r, g u := by
    intro r hr
    have hr' : r ∈ Set.uIcc η 1 := Set.uIcc_of_le hη₁.le ▸ hr
    rw [meanFieldExitTimeFinite_def]
    have hsplit := integral_add_adjacent_intervals
      (hg_int_full.mono_set (Set.uIcc_subset_uIcc_left hr'))
      (hg_int_full.mono_set (Set.uIcc_subset_uIcc_right hr'))
    linarith
  have htau_hasDeriv : ∀ r ∈ Set.Ioo η 1, HasDerivAt (meanFieldExitTimeFinite ξ γ η) (-g r) r := by
    intro r hr
    have hr' : r ∈ Set.uIcc η 1 := Set.uIcc_of_le hη₁.le ▸ Set.Ioo_subset_Icc_self hr
    have hsm : StronglyMeasurableAtFilter g (𝓝 r) volume :=
      ⟨Set.Icc η 1, Icc_mem_nhds hr.1 hr.2, hg_cont.aestronglyMeasurable measurableSet_Icc⟩
    have hright : HasDerivAt (fun x ↦ (∫ u in η..1, g u) - ∫ u in η..x, g u) (-g r) r := by
      have hg_int_r : IntervalIntegrable g volume η r :=
        hg_int_full.mono_set (Set.uIcc_subset_uIcc_left hr')
      exact ((hasDerivAt_const r (∫ u in η..1, g u)).sub
        (integral_hasDerivAt_right hg_int_r hsm
          (hg_hasDeriv r (Set.Ioo_subset_Icc_self hr)).continuousAt)).congr_deriv (zero_sub (g r))
    have hev : (fun x ↦ (∫ u in η..1, g u) - ∫ u in η..x, g u) =ᶠ[𝓝 r]
        meanFieldExitTimeFinite ξ γ η :=
      Filter.Eventually.mono (Icc_mem_nhds hr.1 hr.2) fun x hx ↦ (htau_eq x hx).symm
    exact hright.congr_of_eventuallyEq hev.symm
  have htau_within_eta : HasDerivWithinAt (meanFieldExitTimeFinite ξ γ η) (-g η) (Set.Ici η) η := by
    have hsm : StronglyMeasurableAtFilter g (𝓝[Set.Ioi η] η) volume :=
      ⟨Set.Icc η 1, Filter.mem_of_superset (Ioc_mem_nhdsGT hη₁) Set.Ioc_subset_Icc_self,
        hg_cont.aestronglyMeasurable measurableSet_Icc⟩
    have hc_ioi : ContinuousWithinAt g (Set.Ioi η) η :=
      ((hg_cont η (left_mem_Icc.mpr hη₁.le)).mono Set.Ico_subset_Icc_self).mono_of_mem_nhdsWithin
        (Ico_mem_nhdsGT hη₁)
    have hright : HasDerivWithinAt (fun x ↦ (∫ u in η..1, g u) - ∫ u in η..x, g u)
        (-g η) (Set.Ici η) η := by
      have hg_int_eta : IntervalIntegrable g volume η η := IntervalIntegrable.refl
      exact ((hasDerivWithinAt_const η (Set.Ici η) (∫ u in η..1, g u)).sub
        (integral_hasDerivWithinAt_right hg_int_eta hsm hc_ioi)).congr_deriv (zero_sub (g η))
    have hev : (fun x ↦ (∫ u in η..1, g u) - ∫ u in η..x, g u) =ᶠ[𝓝[Set.Ici η] η]
        meanFieldExitTimeFinite ξ γ η :=
      Filter.Eventually.mono (Icc_mem_nhdsGE hη₁) fun x hx ↦ (htau_eq x hx).symm
    exact hright.congr_of_eventuallyEq hev.symm (htau_eq η (left_mem_Icc.mpr hη₁.le))
  have htau_within_one : HasDerivWithinAt (meanFieldExitTimeFinite ξ γ η) (-g 1) (Set.Iic 1) 1 := by
    have hsm : StronglyMeasurableAtFilter g (𝓝[Set.Iic 1] 1) volume :=
      ⟨Set.Icc η 1, Icc_mem_nhdsLE hη₁, hg_cont.aestronglyMeasurable measurableSet_Icc⟩
    have hc_iic : ContinuousWithinAt g (Set.Iic 1) 1 :=
      ((hg_cont 1 (right_mem_Icc.mpr hη₁.le)).mono Set.Ioc_subset_Icc_self).mono_of_mem_nhdsWithin
        (Ioc_mem_nhdsLE hη₁)
    have hright : HasDerivWithinAt (fun x ↦ (∫ u in η..1, g u) - ∫ u in η..x, g u)
        (-g 1) (Set.Iic 1) 1 :=
      ((hasDerivWithinAt_const 1 (Set.Iic 1) (∫ u in η..1, g u)).sub
        (integral_hasDerivWithinAt_right hg_int_full hsm hc_iic)).congr_deriv (zero_sub (g 1))
    have hev : (fun x ↦ (∫ u in η..1, g u) - ∫ u in η..x, g u) =ᶠ[𝓝[Set.Iic 1] 1]
        meanFieldExitTimeFinite ξ γ η :=
      Filter.Eventually.mono (Icc_mem_nhdsLE hη₁) fun x hx ↦ (htau_eq x hx).symm
    exact hright.congr_of_eventuallyEq hev.symm (htau_eq 1 (right_mem_Icc.mpr hη₁.le))
  refine
    { continuousOn := ?_
      differentiableOn := fun r hr ↦
        (htau_hasDeriv r hr).differentiableAt.differentiableWithinAt
      deriv_differentiableAt := ?_
      ode := ?_
      dirichlet_one := by simp [meanFieldExitTimeFinite_def]
      neumann_eta := ?_ }
  · intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hlt1
    · exact htau_within_eta.continuousWithinAt.mono Set.Icc_subset_Ici_self
    · rcases eq_or_lt_of_le hr.2 with rfl | hlt2
      · exact htau_within_one.continuousWithinAt.mono Set.Icc_subset_Iic_self
      · exact (htau_hasDeriv r ⟨hlt1, hlt2⟩).continuousAt.continuousWithinAt
  · intro r hr
    have hev : deriv (meanFieldExitTimeFinite ξ γ η) =ᶠ[𝓝 r] fun u ↦ -g u := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
      exact (htau_hasDeriv u hu).deriv
    exact ((hg_hasDeriv r (Set.Ioo_subset_Icc_self hr)).neg.congr_of_eventuallyEq
      hev).differentiableAt
  · intro r hr
    have hev : deriv (meanFieldExitTimeFinite ξ γ η) =ᶠ[𝓝 r] fun u ↦ -g u := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
      exact (htau_hasDeriv u hu).deriv
    have hd2 : deriv (deriv (meanFieldExitTimeFinite ξ γ η)) r = -f r :=
      ((hg_hasDeriv r (Set.Ioo_subset_Icc_self hr)).neg.congr_of_eventuallyEq hev).deriv
    rw [meanFieldGenerator_apply, hd2]
    have hvar_pos : 0 < meanFieldVariance ξ γ r :=
      meanFieldVariance_pos hξ (lt_trans hη₀ hr.1) hr.2.le
    rw [meanFieldVariance_def] at hvar_pos
    have hcoeff_ne : (1 - r ^ ξ / 2) * r ^ effectiveHurst ξ γ ≠ 0 := by linarith
    dsimp [f, meanFieldIntegrand]
    rw [mul_neg, mul_inv_cancel₀ hcoeff_ne]
  · have hgη : -g η = 0 := by simp [g]
    rwa [hgη] at htau_within_eta

private lemma intervalIntegrable_meanFieldIntegrand_zero_one {ξ γ : ℝ}
    (hξ : 0 ≤ ξ) (heff : effectiveHurst ξ γ < 1) :
    IntervalIntegrable (meanFieldIntegrand ξ γ) volume 0 1 := by
  have hpow_int : IntervalIntegrable (fun s : ℝ ↦ 2 * s ^ (-effectiveHurst ξ γ)) volume 0 1 :=
    (intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -effectiveHurst ξ γ)).const_mul 2
  refine hpow_int.mono_fun' (measurable_meanFieldIntegrand ξ γ).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_
  rw [Set.uIoc_of_le zero_le_one] at hs
  dsimp only
  have hb := meanFieldIntegrand_bounds (γ := γ) hξ hs.1 hs.2
  rw [Real.norm_of_nonneg (meanFieldIntegrand_pos hξ hs.1 hs.2).le]
  exact hb.2

private lemma integral_meanFieldIntegrand_zero_bounds {ξ γ u : ℝ}
    (hξ : 0 ≤ ξ) (heff : effectiveHurst ξ γ < 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    u ^ (1 - effectiveHurst ξ γ) / (1 - effectiveHurst ξ γ) ≤
        ∫ s in (0 : ℝ)..u, meanFieldIntegrand ξ γ s ∧
      ∫ s in (0 : ℝ)..u, meanFieldIntegrand ξ γ s ≤
        2 * (u ^ (1 - effectiveHurst ξ γ) / (1 - effectiveHurst ξ γ)) := by
  have h1e : 0 < 1 - effectiveHurst ξ γ := sub_pos.mpr heff
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hu' : u ∈ Set.uIcc (0 : ℝ) 1 := Set.uIcc_of_le h01 ▸ ⟨hu₀, hu₁⟩
  have hf_int : IntervalIntegrable (meanFieldIntegrand ξ γ) volume 0 u :=
    (intervalIntegrable_meanFieldIntegrand_zero_one hξ heff).mono_set
      (Set.uIcc_subset_uIcc_left hu')
  have hp_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (-effectiveHurst ξ γ)) volume 0 u :=
    intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -effectiveHurst ξ γ)
  have hrpow_eval : ∫ s in (0 : ℝ)..u, s ^ (-effectiveHurst ξ γ) =
      u ^ (1 - effectiveHurst ξ γ) / (1 - effectiveHurst ξ γ) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have hexp : -effectiveHurst ξ γ + 1 = 1 - effectiveHurst ξ γ := by ring
    rw [hexp, Real.zero_rpow h1e.ne', sub_zero]
  have h0_bounds :
      (0 : ℝ) ^ (-effectiveHurst ξ γ) ≤ meanFieldIntegrand ξ γ 0 ∧
        meanFieldIntegrand ξ γ 0 ≤ 2 * (0 : ℝ) ^ (-effectiveHurst ξ γ) := by
    rw [meanFieldIntegrand_def, mul_inv]
    by_cases hα : effectiveHurst ξ γ = 0
    · simp only [hα, neg_zero, Real.rpow_zero, mul_one, inv_one]
      have h0ξ : 0 ≤ (0 : ℝ) ^ ξ := Real.rpow_nonneg le_rfl ξ
      have h0ξ1 : (0 : ℝ) ^ ξ ≤ 1 := Real.rpow_le_one le_rfl zero_le_one hξ
      have hinv1 : 1 ≤ (1 - (0 : ℝ) ^ ξ / 2)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
      have hinv2 : (1 - (0 : ℝ) ^ ξ / 2)⁻¹ ≤ 2 := by
        have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
          (by linarith : (1 / 2 : ℝ) ≤ 1 - (0 : ℝ) ^ ξ / 2)
        norm_num at h
        exact h
      exact ⟨hinv1, hinv2⟩
    · simp [Real.zero_rpow hα, Real.zero_rpow (neg_ne_zero.mpr hα)]
  have hlo : ∫ s in (0 : ℝ)..u, s ^ (-effectiveHurst ξ γ) ≤
      ∫ s in (0 : ℝ)..u, meanFieldIntegrand ξ γ s := by
    apply integral_mono_on hu₀ hp_int hf_int
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact h0_bounds.1
    · exact (meanFieldIntegrand_bounds hξ hs_pos (hs.2.trans hu₁)).1
  have hhi : ∫ s in (0 : ℝ)..u, meanFieldIntegrand ξ γ s ≤
      ∫ s in (0 : ℝ)..u, 2 * s ^ (-effectiveHurst ξ γ) := by
    apply integral_mono_on hu₀ hf_int (hp_int.const_mul 2)
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact h0_bounds.2
    · exact (meanFieldIntegrand_bounds hξ hs_pos (hs.2.trans hu₁)).2
  rw [intervalIntegral.integral_const_mul, hrpow_eval] at hhi
  rw [hrpow_eval] at hlo
  exact ⟨hlo, hhi⟩

private lemma continuousOn_meanFieldInnerZero {ξ γ : ℝ}
    (hξ : 0 ≤ ξ) (heff : effectiveHurst ξ γ < 1) :
    ContinuousOn (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, meanFieldIntegrand ξ γ s) (Set.Icc 0 1) := by
  let f : ℝ → ℝ := meanFieldIntegrand ξ γ
  let g : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, f s
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hf_int_full : IntervalIntegrable f volume 0 1 :=
    intervalIntegrable_meanFieldIntegrand_zero_one hξ heff
  intro u hu
  by_cases hu₀ : u = 0
  · subst hu₀
    have hg0 : g 0 = 0 := by simp [g]
    rw [ContinuousWithinAt]
    change Tendsto g (𝓝[Set.Icc 0 1] 0) (𝓝 (g 0))
    rw [hg0]
    have h1e : 0 < 1 - effectiveHurst ξ γ := sub_pos.mpr heff
    have h_upper : Tendsto (fun x : ℝ ↦ 2 * (x ^ (1 - effectiveHurst ξ γ) /
        (1 - effectiveHurst ξ γ))) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ 2 * (x ^ (1 - effectiveHurst ξ γ) /
          (1 - effectiveHurst ξ γ))) 0 :=
        continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inr h1e.le)).div_const _)
      have hcw : Tendsto (fun x : ℝ ↦ 2 * (x ^ (1 - effectiveHurst ξ γ) /
          (1 - effectiveHurst ξ γ))) (𝓝[Set.Icc 0 1] 0)
          (𝓝 (2 * ((0 : ℝ) ^ (1 - effectiveHurst ξ γ) / (1 - effectiveHurst ξ γ)))) :=
        hc.continuousWithinAt
      rw [Real.zero_rpow h1e.ne', zero_div, mul_zero] at hcw
      exact hcw
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hlo := (integral_meanFieldIntegrand_zero_bounds hξ heff hx.1 hx.2).1
      exact (div_nonneg (Real.rpow_nonneg hx.1 _) h1e.le).trans hlo
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (integral_meanFieldIntegrand_zero_bounds hξ heff hx.1 hx.2).2
  · by_cases hu₁ : u = 1
    · subst hu₁
      have hf_int_sub : IntervalIntegrable f volume (1 / 2) 1 :=
        intervalIntegrable_meanFieldIntegrand_Icc hξ (by norm_num) (by norm_num) le_rfl
      have hhalf_mem : (1 / 2 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 :=
        Set.uIcc_of_le h01 ▸ ⟨by norm_num, by norm_num⟩
      have hcont1 : ContinuousAt (fun x : ℝ ↦ g (1 / 2) + ∫ s in (1 / 2 : ℝ)..x, f s) 1 := by
        exact continuousAt_const.add
          (integral_hasDerivAt_right hf_int_sub
            (stronglyMeasurableAtFilter_meanFieldIntegrand ξ γ _)
            (continuousAt_meanFieldIntegrand hξ zero_lt_one le_rfl)).continuousAt
      have hev : (fun x : ℝ ↦ g (1 / 2) + ∫ s in (1 / 2 : ℝ)..x, f s) =ᶠ[𝓝[Set.Icc 0 1] 1] g := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
          self_mem_nhdsWithin] with x hx_gt hx_icc
        dsimp [g]
        exact integral_add_adjacent_intervals
          (hf_int_full.mono_set (Set.uIcc_subset_uIcc_left hhalf_mem))
          (hf_int_full.mono_set (by
            rw [Set.uIcc_of_le hx_gt.le, Set.uIcc_of_le h01]
            exact Set.Icc_subset_Icc (by norm_num) hx_icc.2))
      exact hcont1.continuousWithinAt.congr_of_eventuallyEq hev.symm (by
        dsimp [g, f]
        exact (integral_add_adjacent_intervals
          (hf_int_full.mono_set (Set.uIcc_subset_uIcc_left hhalf_mem))
          hf_int_sub).symm)
    · have hu_int : u ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hu.1 (Ne.symm hu₀), lt_of_le_of_ne hu.2 hu₁⟩
      have hu_mem : u ∈ Set.uIcc (0 : ℝ) 1 :=
        Set.uIcc_of_le h01 ▸ Set.Ioo_subset_Icc_self hu_int
      have hf_int : IntervalIntegrable f volume 0 u :=
        hf_int_full.mono_set (Set.uIcc_subset_uIcc_left hu_mem)
      exact (integral_hasDerivAt_right hf_int
        (stronglyMeasurableAtFilter_meanFieldIntegrand ξ γ _)
        (continuousAt_meanFieldIntegrand hξ hu_int.1 hu_int.2.le)).continuousAt.continuousWithinAt

/-- In the spontaneously stochastic regime $0 \le \xi$ and $\xi_\gamma < 1$ (equivalently
$0 \le \xi < 1$ and $|\gamma| < \gamma_c(\xi)$), `meanFieldExitTime ξ γ` is the unique solution
of the limiting mean-field boundary-value problem `IsMeanFieldSeparationBVP ξ γ 0` on $[0, 1]$. -/
theorem isMeanFieldSeparationBVP_meanFieldExitTime {ξ γ : ℝ}
    (hξ : 0 ≤ ξ) (heff : effectiveHurst ξ γ < 1) :
    IsMeanFieldSeparationBVP ξ γ 0 (meanFieldExitTime ξ γ) := by
  let f : ℝ → ℝ := meanFieldIntegrand ξ γ
  let g : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, f s
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hf_int_full : IntervalIntegrable f volume 0 1 :=
    intervalIntegrable_meanFieldIntegrand_zero_one hξ heff
  have hg_hasDeriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (f u) u := by
    intro u hu
    have hu_mem : u ∈ Set.uIcc (0 : ℝ) 1 :=
      Set.uIcc_of_le h01 ▸ Set.Ioo_subset_Icc_self hu
    have hf_int : IntervalIntegrable f volume 0 u :=
      hf_int_full.mono_set (Set.uIcc_subset_uIcc_left hu_mem)
    exact integral_hasDerivAt_right hf_int
      (stronglyMeasurableAtFilter_meanFieldIntegrand ξ γ _)
      (continuousAt_meanFieldIntegrand hξ hu.1 hu.2.le)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := continuousOn_meanFieldInnerZero hξ heff
  have hg_int_full : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have htau_eq : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      meanFieldExitTime ξ γ r = (∫ u in (0 : ℝ)..1, g u) - ∫ u in (0 : ℝ)..r, g u := by
    intro r hr
    have hr' : r ∈ Set.uIcc (0 : ℝ) 1 := Set.uIcc_of_le h01 ▸ hr
    rw [meanFieldExitTime_def]
    have hsplit := integral_add_adjacent_intervals
      (hg_int_full.mono_set (Set.uIcc_subset_uIcc_left hr'))
      (hg_int_full.mono_set (Set.uIcc_subset_uIcc_right hr'))
    linarith
  have htau_hasDeriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (meanFieldExitTime ξ γ) (-g r) r := by
    intro r hr
    have hr' : r ∈ Set.uIcc (0 : ℝ) 1 := Set.uIcc_of_le h01 ▸ Set.Ioo_subset_Icc_self hr
    have hsm : StronglyMeasurableAtFilter g (𝓝 r) volume :=
      ⟨Set.Icc 0 1, Icc_mem_nhds hr.1 hr.2, hg_cont.aestronglyMeasurable measurableSet_Icc⟩
    have hright : HasDerivAt
        (fun x ↦ (∫ u in (0 : ℝ)..1, g u) - ∫ u in (0 : ℝ)..x, g u) (-g r) r := by
      have hg_int_r : IntervalIntegrable g volume 0 r :=
        hg_int_full.mono_set (Set.uIcc_subset_uIcc_left hr')
      exact ((hasDerivAt_const r (∫ u in (0 : ℝ)..1, g u)).sub
        (integral_hasDerivAt_right hg_int_r hsm
          (hg_hasDeriv r hr).continuousAt)).congr_deriv (zero_sub (g r))
    have hev : (fun x ↦ (∫ u in (0 : ℝ)..1, g u) - ∫ u in (0 : ℝ)..x, g u) =ᶠ[𝓝 r]
        meanFieldExitTime ξ γ :=
      Filter.Eventually.mono (Icc_mem_nhds hr.1 hr.2) fun x hx ↦ (htau_eq x hx).symm
    exact hright.congr_of_eventuallyEq hev.symm
  have htau_within_zero : HasDerivWithinAt (meanFieldExitTime ξ γ) (-g 0) (Set.Ici 0) 0 := by
    have hsm : StronglyMeasurableAtFilter g (𝓝[Set.Ioi 0] 0) volume :=
      ⟨Set.Icc 0 1, Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Set.Ioc_subset_Icc_self,
        hg_cont.aestronglyMeasurable measurableSet_Icc⟩
    have hc_ioi : ContinuousWithinAt g (Set.Ioi 0) 0 :=
      ((hg_cont 0 (left_mem_Icc.mpr zero_le_one)).mono
        Set.Ico_subset_Icc_self).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT zero_lt_one)
    have hright : HasDerivWithinAt (fun x ↦ (∫ u in (0 : ℝ)..1, g u) - ∫ u in (0 : ℝ)..x, g u)
        (-g 0) (Set.Ici 0) 0 := by
      have hg_int_0 : IntervalIntegrable g volume 0 0 := IntervalIntegrable.refl
      exact ((hasDerivWithinAt_const 0 (Set.Ici 0) (∫ u in (0 : ℝ)..1, g u)).sub
        (integral_hasDerivWithinAt_right hg_int_0 hsm hc_ioi)).congr_deriv (zero_sub (g 0))
    have hev : (fun x ↦ (∫ u in (0 : ℝ)..1, g u) - ∫ u in (0 : ℝ)..x, g u) =ᶠ[𝓝[Set.Ici 0] 0]
        meanFieldExitTime ξ γ :=
      Filter.Eventually.mono (Icc_mem_nhdsGE zero_lt_one) fun x hx ↦ (htau_eq x hx).symm
    exact hright.congr_of_eventuallyEq hev.symm (htau_eq 0 (left_mem_Icc.mpr zero_le_one))
  have htau_within_one : HasDerivWithinAt (meanFieldExitTime ξ γ) (-g 1) (Set.Iic 1) 1 := by
    have hsm : StronglyMeasurableAtFilter g (𝓝[Set.Iic 1] 1) volume :=
      ⟨Set.Icc 0 1, Icc_mem_nhdsLE zero_lt_one, hg_cont.aestronglyMeasurable measurableSet_Icc⟩
    have hc_iic : ContinuousWithinAt g (Set.Iic 1) 1 :=
      ((hg_cont 1 (right_mem_Icc.mpr zero_le_one)).mono
        Set.Ioc_subset_Icc_self).mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE zero_lt_one)
    have hright : HasDerivWithinAt (fun x ↦ (∫ u in (0 : ℝ)..1, g u) - ∫ u in (0 : ℝ)..x, g u)
        (-g 1) (Set.Iic 1) 1 :=
      ((hasDerivWithinAt_const 1 (Set.Iic 1) (∫ u in (0 : ℝ)..1, g u)).sub
        (integral_hasDerivWithinAt_right hg_int_full hsm hc_iic)).congr_deriv (zero_sub (g 1))
    have hev : (fun x ↦ (∫ u in (0 : ℝ)..1, g u) - ∫ u in (0 : ℝ)..x, g u) =ᶠ[𝓝[Set.Iic 1] 1]
        meanFieldExitTime ξ γ :=
      Filter.Eventually.mono (Icc_mem_nhdsLE zero_lt_one) fun x hx ↦ (htau_eq x hx).symm
    exact hright.congr_of_eventuallyEq hev.symm (htau_eq 1 (right_mem_Icc.mpr zero_le_one))
  refine
    { continuousOn := ?_
      differentiableOn := fun r hr ↦
        (htau_hasDeriv r hr).differentiableAt.differentiableWithinAt
      deriv_differentiableAt := ?_
      ode := ?_
      dirichlet_one := by simp [meanFieldExitTime_def]
      neumann_eta := ?_ }
  · intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hlt1
    · exact htau_within_zero.continuousWithinAt.mono Set.Icc_subset_Ici_self
    · rcases eq_or_lt_of_le hr.2 with rfl | hlt2
      · exact htau_within_one.continuousWithinAt.mono Set.Icc_subset_Iic_self
      · exact (htau_hasDeriv r ⟨hlt1, hlt2⟩).continuousAt.continuousWithinAt
  · intro r hr
    have hev : deriv (meanFieldExitTime ξ γ) =ᶠ[𝓝 r] fun u ↦ -g u := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
      exact (htau_hasDeriv u hu).deriv
    exact ((hg_hasDeriv r hr).neg.congr_of_eventuallyEq hev).differentiableAt
  · intro r hr
    have hev : deriv (meanFieldExitTime ξ γ) =ᶠ[𝓝 r] fun u ↦ -g u := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
      exact (htau_hasDeriv u hu).deriv
    have hd2 : deriv (deriv (meanFieldExitTime ξ γ)) r = -f r :=
      ((hg_hasDeriv r hr).neg.congr_of_eventuallyEq hev).deriv
    rw [meanFieldGenerator_apply, hd2]
    have hvar_pos : 0 < meanFieldVariance ξ γ r :=
      meanFieldVariance_pos hξ hr.1 hr.2.le
    rw [meanFieldVariance_def] at hvar_pos
    have hcoeff_ne : (1 - r ^ ξ / 2) * r ^ effectiveHurst ξ γ ≠ 0 := by linarith
    dsimp [f, meanFieldIntegrand]
    rw [mul_neg, mul_inv_cancel₀ hcoeff_ne]
  · have hg0 : -g 0 = 0 := by simp [g]
    rwa [hg0] at htau_within_zero

/-! ### Effective Kraichnan Exit Time $\tau_1^{\mathrm{mf}}(\xi_\gamma)$ and Phase Transition -/

/-- Effective Kraichnan mean-field exit time (line 310):
$\tau_1^{\mathrm{mf}}(\xi_{\mathrm{eff}}) =
\bigl(2(1 - \xi_{\mathrm{eff}})(1 - \xi_{\mathrm{eff}}/2)\bigr)^{-1}$. -/
noncomputable def kraichnanMeanFieldExitTime (ξ_eff : ℝ) : ℝ :=
  (2 * (1 - ξ_eff) * (1 - ξ_eff / 2))⁻¹

/-- Defining equation for `kraichnanMeanFieldExitTime`. -/
theorem kraichnanMeanFieldExitTime_def (ξ_eff : ℝ) :
    kraichnanMeanFieldExitTime ξ_eff = (2 * (1 - ξ_eff) * (1 - ξ_eff / 2))⁻¹ := by rfl

/-- Spatial Kraichnan exit-time profile from separation $r \in [0, 1]$ to $1$:
$T_1^{\mathrm{Kr}}(\xi_{\mathrm{eff}}, r) =
\frac{1 - r^{2 - \xi_{\mathrm{eff}}}}{2(1 - \xi_{\mathrm{eff}})(1 - \xi_{\mathrm{eff}}/2)}$. -/
noncomputable def kraichnanEffectiveProfile (ξ_eff r : ℝ) : ℝ :=
  (1 - r ^ (2 - ξ_eff)) / (2 * (1 - ξ_eff) * (1 - ξ_eff / 2))

/-- Defining equation for `kraichnanEffectiveProfile`. -/
theorem kraichnanEffectiveProfile_def (ξ_eff r : ℝ) :
    kraichnanEffectiveProfile ξ_eff r =
      (1 - r ^ (2 - ξ_eff)) / (2 * (1 - ξ_eff) * (1 - ξ_eff / 2)) := by rfl

/-- At vanishing initial separation $r = 0$, `kraichnanEffectiveProfile` equals
`kraichnanMeanFieldExitTime` for $\xi_{\mathrm{eff}} < 2$. -/
theorem kraichnanEffectiveProfile_zero {ξ_eff : ℝ} (hξ : ξ_eff < 2) :
    kraichnanEffectiveProfile ξ_eff 0 = kraichnanMeanFieldExitTime ξ_eff := by
  have h2 : 2 - ξ_eff ≠ 0 := by linarith
  rw [kraichnanEffectiveProfile_def, kraichnanMeanFieldExitTime_def, Real.zero_rpow h2]
  ring

/-- Positivity of $\tau_1^{\mathrm{mf}}(\xi_{\mathrm{eff}})$ in the spontaneously stochastic
regime $\xi_{\mathrm{eff}} < 1$. -/
theorem kraichnanMeanFieldExitTime_pos {ξ_eff : ℝ} (hξ : ξ_eff < 1) :
    0 < kraichnanMeanFieldExitTime ξ_eff := by
  rw [kraichnanMeanFieldExitTime_def]
  exact inv_pos.mpr (mul_pos (mul_pos two_pos (by linarith)) (by linarith))

/-- Strict monotonicity of $\xi_{\mathrm{eff}} \mapsto \tau_1^{\mathrm{mf}}(\xi_{\mathrm{eff}})$
on $(-\infty, 1)$: increasing intermittency increases the mean-field separation time. -/
theorem kraichnanMeanFieldExitTime_strictMonoOn :
    StrictMonoOn kraichnanMeanFieldExitTime (Set.Iio 1) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ h₁₂
  rw [kraichnanMeanFieldExitTime_def, kraichnanMeanFieldExitTime_def]
  have hd₁ : 0 < 2 * (1 - ξ₁) * (1 - ξ₁ / 2) :=
    mul_pos (mul_pos two_pos (by linarith [mem_Iio.mp hξ₁])) (by linarith [mem_Iio.mp hξ₁])
  have hd₂ : 0 < 2 * (1 - ξ₂) * (1 - ξ₂ / 2) :=
    mul_pos (mul_pos two_pos (by linarith [mem_Iio.mp hξ₂])) (by linarith [mem_Iio.mp hξ₂])
  have hlt_den : 2 * (1 - ξ₂) * (1 - ξ₂ / 2) < 2 * (1 - ξ₁) * (1 - ξ₁ / 2) := by
    have h1 : 1 - ξ₂ < 1 - ξ₁ := by linarith
    have h2 : 1 - ξ₂ / 2 < 1 - ξ₁ / 2 := by linarith
    nlinarith [mem_Iio.mp hξ₁, mem_Iio.mp hξ₂]
  exact inv_strictAnti₀ hd₂ hlt_den

/-- Blow-up of $\tau_1^{\mathrm{mf}}(\xi_{\mathrm{eff}}) \to +\infty$ as
$\xi_{\mathrm{eff}} \to 1^-$ at the deterministic transition. -/
theorem tendsto_kraichnanMeanFieldExitTime_atTop :
    Tendsto kraichnanMeanFieldExitTime (𝓝[<] 1) atTop := by
  have hden : Tendsto (fun ξ : ℝ ↦ 2 * (1 - ξ) * (1 - ξ / 2)) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun ξ : ℝ ↦ 2 * (1 - ξ) * (1 - ξ / 2)) := by fun_prop
      have hcw : Tendsto (fun ξ : ℝ ↦ 2 * (1 - ξ) * (1 - ξ / 2)) (𝓝[<] 1)
          (𝓝 (2 * (1 - 1) * (1 - 1 / 2))) := hc.continuousWithinAt
      norm_num at hcw
      exact hcw
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have hξ' : ξ < 1 := mem_Iio.mp hξ
      exact mul_pos (mul_pos two_pos (by linarith)) (by linarith)
  exact tendsto_inv_nhdsGT_zero.comp hden

/-- Exact PDE verification: for $\xi_{\mathrm{eff}} < 1$ and $r \in (0, 1)$,
`kraichnanEffectiveProfile ξ_eff` solves
`kraichnanEffectiveGenerator ξ_eff f r = -1` with $f(1) = 0$. -/
theorem kraichnanEffectiveGenerator_kraichnanEffectiveProfile {ξ_eff : ℝ} (hξ : ξ_eff < 1)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    kraichnanEffectiveGenerator ξ_eff (kraichnanEffectiveProfile ξ_eff) r = -1 := by
  have h1 : 1 - ξ_eff ≠ 0 := by linarith
  have h2 : 1 - ξ_eff / 2 ≠ 0 := by linarith
  have h2' : 2 - ξ_eff ≠ 0 := by linarith
  let g : ℝ → ℝ := fun x ↦ -x ^ (1 - ξ_eff) / (1 - ξ_eff)
  have hderiv1 : ∀ x : ℝ, 0 < x → HasDerivAt (kraichnanEffectiveProfile ξ_eff) (g x) x := by
    intro x hx
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 - ξ_eff)) ((2 - ξ_eff) * x ^ (2 - ξ_eff - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 - t ^ (2 - ξ_eff))
        (0 - (2 - ξ_eff) * x ^ (2 - ξ_eff - 1)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub hrpow
    have hfull := hnum.div_const (2 * (1 - ξ_eff) * (1 - ξ_eff / 2))
    refine hfull.congr_deriv ?_
    have hexp : 2 - ξ_eff - 1 = 1 - ξ_eff := by ring
    rw [hexp]
    dsimp [g]
    field_simp [h1, h2, h2']
    ring
  have hev : deriv (kraichnanEffectiveProfile ξ_eff) =ᶠ[𝓝 r] g := by
    filter_upwards [Ioi_mem_nhds hr₀] with x hx
    exact (hderiv1 x hx).deriv
  have hg_deriv : HasDerivAt g (-r ^ (-ξ_eff)) r := by
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 - ξ_eff)) ((1 - ξ_eff) * r ^ (1 - ξ_eff - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr₀.ne')
    have hdiv := hrpow.neg.div_const (1 - ξ_eff)
    refine hdiv.congr_deriv ?_
    have hexp : 1 - ξ_eff - 1 = -ξ_eff := by ring
    rw [hexp]
    field_simp [h1]
  have hd2 : deriv (deriv (kraichnanEffectiveProfile ξ_eff)) r = -r ^ (-ξ_eff) :=
    (hg_deriv.congr_of_eventuallyEq hev).deriv
  rw [kraichnanEffectiveGenerator_apply, hd2, mul_neg, ← Real.rpow_add hr₀, add_neg_cancel,
    Real.rpow_zero]

/-- Two-sided pointwise comparison bounds (`eq:op3` + line 310): for $0 \le \xi$,
$\xi_\gamma < 1$, and $r \in [0, 1]$, the mean-field separation time is sandwiched between
$1$ and $2$ times the effective Kraichnan exit-time profile with driving exponent $\xi_\gamma$:
$T_1^{\mathrm{Kr}}(\xi_\gamma, r) \le \tau_1(r) \le 2\,T_1^{\mathrm{Kr}}(\xi_\gamma, r)$. -/
theorem meanFieldExitTime_bounds {ξ γ r : ℝ} (hξ : 0 ≤ ξ) (heff : effectiveHurst ξ γ < 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    kraichnanEffectiveProfile (effectiveHurst ξ γ) r ≤ meanFieldExitTime ξ γ r ∧
      meanFieldExitTime ξ γ r ≤ 2 * kraichnanEffectiveProfile (effectiveHurst ξ γ) r := by
  let α := effectiveHurst ξ γ
  have h1α : 0 < 1 - α := sub_pos.mpr heff
  have h2α : 0 < 2 - α := by linarith
  let g : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, meanFieldIntegrand ξ γ s
  let p : ℝ → ℝ := fun u ↦ u ^ (1 - α) / (1 - α)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := continuousOn_meanFieldInnerZero hξ heff
  have hp_cont : ContinuousOn p (Set.Icc 0 1) := fun _ _ ↦
    ((Real.continuousAt_rpow_const _ _ (Or.inr h1α.le)).div_const _).continuousWithinAt
  have hp_eval : ∫ u in r..1, p u = kraichnanEffectiveProfile α r := by
    dsimp [p]
    rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith))]
    have hexp : 1 - α + 1 = 2 - α := by ring
    rw [hexp, Real.one_rpow, kraichnanEffectiveProfile_def]
    have h1 : 1 - α ≠ 0 := h1α.ne'
    have h2 : 1 - α / 2 ≠ 0 := by linarith
    field_simp [h1, h2]
  have hg_int : IntervalIntegrable g volume r 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁]
    exact (hg_cont.mono (Set.Icc_subset_Icc_left hr₀)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hp_int : IntervalIntegrable p volume r 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁]
    exact (hp_cont.mono (Set.Icc_subset_Icc_left hr₀)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hlo : ∫ u in r..1, p u ≤ ∫ u in r..1, g u := by
    apply integral_mono_on hr₁ hp_int hg_int
    intro u hu
    exact (integral_meanFieldIntegrand_zero_bounds hξ heff (hr₀.trans hu.1) hu.2).1
  have hhi : ∫ u in r..1, g u ≤ ∫ u in r..1, 2 * p u := by
    apply integral_mono_on hr₁ hg_int (hp_int.const_mul 2)
    intro u hu
    exact (integral_meanFieldIntegrand_zero_bounds hξ heff (hr₀.trans hu.1) hu.2).2
  rw [intervalIntegral.integral_const_mul, hp_eval] at hhi
  rw [hp_eval] at hlo
  exact ⟨hlo, hhi⟩

/-- Two-sided comparison at zero initial separation (`eq:op3` + line 310):
$\tau_1^{\mathrm{mf}}(\xi_\gamma) \le \tau_1(0) \le 2\,\tau_1^{\mathrm{mf}}(\xi_\gamma)$
for $0 \le \xi$ and $\xi_\gamma < 1$. -/
theorem meanFieldExitTime_zero_bounds {ξ γ : ℝ} (hξ : 0 ≤ ξ) (heff : effectiveHurst ξ γ < 1) :
    kraichnanMeanFieldExitTime (effectiveHurst ξ γ) ≤ meanFieldExitTime ξ γ 0 ∧
      meanFieldExitTime ξ γ 0 ≤ 2 * kraichnanMeanFieldExitTime (effectiveHurst ξ γ) := by
  have hb := meanFieldExitTime_bounds hξ heff le_rfl zero_le_one
  rw [kraichnanEffectiveProfile_zero (by linarith)] at hb
  exact hb

/-- Spontaneously stochastic phase ($\gamma < \gamma_c(\xi)$ for $0 \le \xi < 1$):
the mean-field separation time $\tau_{1,\eta}(\eta)$ from initial separation $\eta$ converges as
$\eta \to 0^+$ to the finite limiting separation time $\tau_1(0) < \infty$. -/
theorem tendsto_meanFieldExitTimeFinite_of_lt_critical {ξ γ : ℝ}
    (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ < 1) (hγ : |γ| < criticalIntermittency ξ) :
    Tendsto (fun η : ℝ ↦ meanFieldExitTimeFinite ξ γ η η) (𝓝[>] 0)
      (𝓝 (meanFieldExitTime ξ γ 0)) := by
  have heff : effectiveHurst ξ γ < 1 := (effectiveHurst_lt_one_iff hξ₁).mpr hγ
  have h1e : 0 < 1 - effectiveHurst ξ γ := sub_pos.mpr heff
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let f : ℝ → ℝ := meanFieldIntegrand ξ γ
  let g₀ : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, f s
  have hf_int_full : IntervalIntegrable f volume 0 1 :=
    intervalIntegrable_meanFieldIntegrand_zero_one hξ₀ heff
  have hg₀_cont : ContinuousOn g₀ (Set.Icc 0 1) := continuousOn_meanFieldInnerZero hξ₀ heff
  have hg₀_int : IntervalIntegrable g₀ volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hg₀_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hdecomp : (fun η : ℝ ↦ meanFieldExitTimeFinite ξ γ η η) =ᶠ[𝓝[>] 0]
      fun η : ℝ ↦ (∫ u in η..1, g₀ u) - (1 - η) * g₀ η := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
    rw [meanFieldExitTimeFinite_def]
    have hη_mem : η ∈ Set.uIcc (0 : ℝ) 1 := Set.uIcc_of_le h01 ▸ ⟨hη.1.le, hη.2.le⟩
    have hinner : ∀ u ∈ Set.Icc η 1, (∫ s in η..u, f s) = g₀ u - g₀ η := by
      intro u hu
      have hsplit := integral_add_adjacent_intervals
        (hf_int_full.mono_set (Set.uIcc_subset_uIcc_left hη_mem))
        (hf_int_full.mono_set (by
          rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le h01]
          exact Set.Icc_subset_Icc hη.1.le hu.2))
      dsimp [g₀]
      linarith
    have hcongr : ∫ u in η..1, ∫ s in η..u, f s = ∫ u in η..1, (g₀ u - g₀ η) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
        rw [Set.uIoc_of_le hη.2.le] at hu
        exact hinner u (Set.Ioc_subset_Icc_self hu))
    rw [hcongr, integral_sub (hg₀_int.mono_set (Set.uIcc_subset_uIcc_right hη_mem))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  rw [tendsto_congr' hdecomp]
  have houter : Tendsto (fun η : ℝ ↦ ∫ u in η..1, g₀ u) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, g₀ u)) := by
    have heq : ∀ η ∈ Set.Icc (0 : ℝ) 1,
        (∫ u in η..1, g₀ u) = (∫ u in (0 : ℝ)..1, g₀ u) - ∫ u in (0 : ℝ)..η, g₀ u := by
      intro η hη
      have hη_mem : η ∈ Set.uIcc (0 : ℝ) 1 := Set.uIcc_of_le h01 ▸ hη
      have hsplit := integral_add_adjacent_intervals
        (hg₀_int.mono_set (Set.uIcc_subset_uIcc_left hη_mem))
        (hg₀_int.mono_set (Set.uIcc_subset_uIcc_right hη_mem))
      linarith
    have hcont0 : Tendsto (fun η : ℝ ↦ (∫ u in (0 : ℝ)..1, g₀ u) - ∫ u in (0 : ℝ)..η, g₀ u)
        (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, g₀ u)) := by
      have h_int_zero : Tendsto (fun η : ℝ ↦ ∫ u in (0 : ℝ)..η, g₀ u) (𝓝[>] 0) (𝓝 0) := by
        have h_up : Tendsto (fun η : ℝ ↦ η * (2 / (1 - effectiveHurst ξ γ))) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
            nhdsWithin_le_nhds).mul_const (2 / (1 - effectiveHurst ξ γ))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_up ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
          apply integral_nonneg hη.1.le
          intro u hu
          have hlo := (integral_meanFieldIntegrand_zero_bounds hξ₀ heff hu.1 (hu.2.trans hη.2.le)).1
          exact (div_nonneg (Real.rpow_nonneg hu.1 _) h1e.le).trans hlo
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
          have hη_mem : η ∈ Set.uIcc (0 : ℝ) 1 := Set.uIcc_of_le h01 ▸ ⟨hη.1.le, hη.2.le⟩
          have hle : ∫ u in (0 : ℝ)..η, g₀ u ≤ ∫ u in (0 : ℝ)..η, 2 / (1 - effectiveHurst ξ γ) := by
            apply integral_mono_on hη.1.le
              (hg₀_int.mono_set (Set.uIcc_subset_uIcc_left hη_mem))
              intervalIntegrable_const
            intro u hu
            have hhi :=
              (integral_meanFieldIntegrand_zero_bounds hξ₀ heff hu.1 (hu.2.trans hη.2.le)).2
            have hu_pow : u ^ (1 - effectiveHurst ξ γ) ≤ 1 :=
              Real.rpow_le_one hu.1 (hu.2.trans hη.2.le) h1e.le
            have hdiv : u ^ (1 - effectiveHurst ξ γ) / (1 - effectiveHurst ξ γ) ≤
                1 / (1 - effectiveHurst ξ γ) := div_le_div_of_nonneg_right hu_pow h1e.le
            have h2div : 2 * (u ^ (1 - effectiveHurst ξ γ) / (1 - effectiveHurst ξ γ)) ≤
                2 / (1 - effectiveHurst ξ γ) := by
              have h2eq :
                  2 * (1 / (1 - effectiveHurst ξ γ)) = 2 / (1 - effectiveHurst ξ γ) := by ring
              linarith
            dsimp [g₀, f]
            linarith
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
          exact hle
      simpa using tendsto_const_nhds.sub h_int_zero
    refine hcont0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
    exact (heq η ⟨hη.1.le, hη.2.le⟩).symm
  have hg₀_zero : Tendsto g₀ (𝓝[>] 0) (𝓝 0) := by
    have hc := (hg₀_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto
    rw [show g₀ 0 = 0 by simp [g₀]] at hc
    have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Ioo 0 1] 0 :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsGT zero_lt_one))
    exact hc.mono_left ((nhdsWithin_mono 0 Set.Ioo_subset_Icc_self).trans' hle_nhds)
  have hprod : Tendsto (fun η : ℝ ↦ (1 - η) * g₀ η) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ ↦ 1 - η) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
    simpa using h1.mul hg₀_zero
  have hlim : Tendsto (fun η : ℝ ↦ (∫ u in η..1, g₀ u) - (1 - η) * g₀ η) (𝓝[>] 0)
      (𝓝 ((∫ u in (0 : ℝ)..1, g₀ u) - 0)) := houter.sub hprod
  simpa [meanFieldExitTime_def, g₀] using hlim

/-- Deterministic phase ($\gamma \ge \gamma_c(\xi)$ for $0 \le \xi \le 1$):
the mean-field separation time $\tau_{1,\eta}(\eta)$ from initial separation $\eta$ diverges to
$+\infty$ as $\eta \to 0^+$. -/
theorem tendsto_meanFieldExitTimeFinite_of_ge_critical {ξ γ : ℝ}
    (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hγ : criticalIntermittency ξ ≤ |γ|) :
    Tendsto (fun η : ℝ ↦ meanFieldExitTimeFinite ξ γ η η) (𝓝[>] 0) atTop := by
  have heff : 1 ≤ effectiveHurst ξ γ := (one_le_effectiveHurst_iff hξ₁).mpr hγ
  have h_lower : (fun η : ℝ ↦ (1 / 2 : ℝ) * (Real.log (1 / 2) - Real.log η)) ≤ᶠ[𝓝[>] 0]
      fun η : ℝ ↦ meanFieldExitTimeFinite ξ γ η η := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
    have hη_lt1 : η < 1 := lt_trans hη.2 (by norm_num)
    let f : ℝ → ℝ := meanFieldIntegrand ξ γ
    let g : ℝ → ℝ := fun u ↦ ∫ s in η..u, f s
    have hf_int : IntervalIntegrable f volume η 1 :=
      intervalIntegrable_meanFieldIntegrand_Icc hξ₀ hη.1 hη_lt1.le le_rfl
    have hg_nonneg : ∀ u ∈ Set.Icc η 1, 0 ≤ g u := by
      intro u hu
      apply integral_nonneg hu.1
      intro s hs
      exact (meanFieldIntegrand_pos hξ₀ (lt_of_lt_of_le hη.1 hs.1) (hs.2.trans hu.2)).le
    have hg_cont : ContinuousOn g (Set.Icc η 1) := by
      intro u hu
      have hη_le1 : η ≤ 1 := hη_lt1.le
      have hu_mem : u ∈ Set.uIcc η 1 := Set.uIcc_of_le hη_le1 ▸ hu
      have hf_u : IntervalIntegrable f volume η u :=
        hf_int.mono_set (Set.uIcc_subset_uIcc_left hu_mem)
      exact (integral_hasDerivAt_right hf_u
        (stronglyMeasurableAtFilter_meanFieldIntegrand ξ γ _)
        (continuousAt_meanFieldIntegrand hξ₀ (lt_of_lt_of_le hη.1 hu.1)
          hu.2)).continuousAt.continuousWithinAt
    have hg_int : IntervalIntegrable g volume η 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hη_lt1.le]
      exact hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hhalf_mem : (1 / 2 : ℝ) ∈ Set.uIcc η 1 :=
      Set.uIcc_of_le hη_lt1.le ▸ ⟨hη.2.le, by norm_num⟩
    have hsplit : meanFieldExitTimeFinite ξ γ η η =
        (∫ u in η..(1 / 2 : ℝ), g u) + ∫ u in (1 / 2 : ℝ)..1, g u := by
      rw [meanFieldExitTimeFinite_def]
      symm
      exact integral_add_adjacent_intervals
        (hg_int.mono_set (Set.uIcc_subset_uIcc_left hhalf_mem))
        (hg_int.mono_set (Set.uIcc_subset_uIcc_right hhalf_mem))
    have hpart1 : 0 ≤ ∫ u in η..(1 / 2 : ℝ), g u :=
      integral_nonneg hη.2.le fun u hu ↦ hg_nonneg u ⟨hu.1, hu.2.trans (by norm_num)⟩
    have hpart2 : (1 / 2 : ℝ) * (Real.log (1 / 2) - Real.log η) ≤
        ∫ u in (1 / 2 : ℝ)..1, g u := by
      have hconst : (1 / 2 : ℝ) * (Real.log (1 / 2) - Real.log η) =
          ∫ _ in (1 / 2 : ℝ)..1, (Real.log (1 / 2) - Real.log η) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hconst]
      apply integral_mono_on (by norm_num) intervalIntegrable_const
        (hg_int.mono_set (Set.uIcc_subset_uIcc_right hhalf_mem))
      intro u hu
      have hlog_le : Real.log (1 / 2) - Real.log η ≤ Real.log u - Real.log η := by
        linarith [Real.log_le_log (by norm_num) hu.1]
      have hinv_int : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume η u :=
        (continuousOn_inv₀.mono fun s hs ↦ by
          rw [Set.uIcc_of_le (hη.2.le.trans hu.1)] at hs
          exact (lt_of_lt_of_le hη.1 hs.1).ne').intervalIntegrable
      have hu_pos : 0 < u := lt_of_lt_of_le hη.1 (hη.2.le.trans hu.1)
      have hlog_eq : ∫ s in η..u, s⁻¹ = Real.log u - Real.log η := by
        rw [integral_inv_of_pos hη.1 hu_pos, Real.log_div hu_pos.ne' hη.1.ne']
      have hmono : ∫ s in η..u, s⁻¹ ≤ g u := by
        apply integral_mono_on (hη.2.le.trans hu.1) hinv_int
          (hf_int.mono_set (by
            rw [Set.uIcc_of_le (hη.2.le.trans hu.1), Set.uIcc_of_le hη_lt1.le]
            exact Set.Icc_subset_Icc le_rfl hu.2))
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le hη.1 hs.1
        have hs_le1 : s ≤ 1 := hs.2.trans hu.2
        have h1 : s⁻¹ = s ^ (-1 : ℝ) := (Real.rpow_neg_one s).symm
        have h2 : s ^ (-1 : ℝ) ≤ s ^ (-effectiveHurst ξ γ) :=
          Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le1 (by linarith)
        have h3 := (meanFieldIntegrand_bounds (γ := γ) hξ₀ hs_pos hs_le1).1
        linarith
      linarith
    linarith
  have hlog_tendsto : Tendsto (fun η : ℝ ↦ (1 / 2 : ℝ) * (Real.log (1 / 2) - Real.log η))
      (𝓝[>] 0) atTop := by
    have hneg_log : Tendsto (fun η : ℝ ↦ Real.log (1 / 2) - Real.log η) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun η : ℝ ↦ -Real.log η) (𝓝[>] 0) atTop :=
        tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atTop h1
    exact Tendsto.const_mul_atTop (by norm_num) hneg_log
  exact tendsto_atTop_mono' (𝓝[>] 0) h_lower hlog_tendsto

/-! ### 3D Homogeneous Isotropic Turbulence Parameter Evaluation -/

/-- Effective Richardson dispersion scaling exponent $(1 - \xi_{\mathrm{eff}}/2)^{-1}$ for
pair separation $R(t) \sim t^{(1 - \xi_{\mathrm{eff}}/2)^{-1}}$ (line 370). -/
noncomputable def richardsonExponent (ξ_eff : ℝ) : ℝ :=
  (1 - ξ_eff / 2)⁻¹

/-- Defining equation for `richardsonExponent`. -/
theorem richardsonExponent_def (ξ_eff : ℝ) :
    richardsonExponent ξ_eff = (1 - ξ_eff / 2)⁻¹ := by rfl

/-- In the monofractal Kolmogorov turbulence case $\xi = 2/3, \gamma = 0$, the Richardson
exponent equals the classical $3/2$ law (line 370). -/
theorem richardsonExponent_monofractal_two_thirds :
    richardsonExponent (effectiveHurst (2 / 3) 0) = 3 / 2 := by
  rw [richardsonExponent_def, effectiveHurst_zero_intermittency]
  norm_num

/-- Quantitative evaluation at the 3D homogeneous isotropic turbulence parameters
$\xi = 0.69$ and $\gamma = 0.15$ (line 370):
$\xi_\gamma = 0.78 \in (0.77, 0.79)$ and the corresponding Richardson exponent
$100 / 61 \approx 1.639 > 3/2$ (while at the two-digit value $\xi_\gamma = 0.77$,
$(1 - 0.77/2)^{-1} = 200/123 \approx 1.626$). -/
theorem hit_effectiveHurst_and_richardson :
    effectiveHurst (69 / 100) (15 / 100) = 78 / 100 ∧
      (77 / 100 : ℝ) < effectiveHurst (69 / 100) (15 / 100) ∧
      richardsonExponent (effectiveHurst (69 / 100) (15 / 100)) = 100 / 61 ∧
      (3 / 2 : ℝ) < richardsonExponent (effectiveHurst (69 / 100) (15 / 100)) ∧
      richardsonExponent (77 / 100) = 200 / 123 := by
  simp only [richardsonExponent_def, effectiveHurst_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2305_09839

end
