module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Banawan, Ahmed Arafa, Karim G.
   Seddik, "Timely Multi-Process Estimation Over Erasure Channels With and Without Feedback:
   Signal-Independent Policies", arXiv:2303.13485 (v2), https://arxiv.org/abs/2303.13485.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Exponential.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Multi-Process Ornstein–Uhlenbeck Remote Estimation System Model

This module formalizes the system model, age-of-information (AoI) and minimum mean square error
(MMSE) formulas, exact single-epoch MSE integrals, exponential service Laplace factors, and
scheduling rules from Section 2 (equations (1)–(11)) and Sections 3–4 (equations (41)–(43)) of
Banawan, Arafa, and Seddik (`arXiv:2303.13485v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.13485».MultiProcessOUSystem`: system parameters `(K, μ, fmax, ε, θ, σ)` for
  tracking `K` independent Ornstein–Uhlenbeck processes over a shared exponential-service queue
  and memoryless erasure channel, together with the Section 6 benchmark system
  `Papers.«arxiv-2303.13485».twoProcessBenchmarkSystem`.
* `Papers.«arxiv-2303.13485».ouStationaryVar` and `Papers.«arxiv-2303.13485».ouInstantMSE`:
  stationary OU variance $\sigma^2 / (2\theta)$, instantaneous MMSE
  $\frac{\sigma^2}{2\theta}(1 - e^{-2\theta\Delta})$, positivity, strict monotonicity on
  $[0, \infty)$, and asymptotic convergence to stationary variance.
* `Papers.«arxiv-2303.13485».aoiAt` and `Papers.«arxiv-2303.13485».ouMMSEEstimate`: instantaneous
  AoI $t - \tilde{S}$ and MMSE conditional expectation $x \cdot e^{-\theta(t - s)}$.
* `Papers.«arxiv-2303.13485».ouCycleMSEIntegral` and
  `Papers.«arxiv-2303.13485».integral_ouInstantMSE_Ioc_eq`: closed-form single-epoch MSE integral
  over $[D, D + \Gamma]$ with $D = \tilde{S} + Y_0$.
* `Papers.«arxiv-2303.13485».integral_exp_neg_mul_expMeasure`,
  `Papers.«arxiv-2303.13485».expectedCycleMSE`,
  `Papers.«arxiv-2303.13485».stationaryProcessMSE`, and
  `Papers.«arxiv-2303.13485».longTermCesaroMSE_eq_stationaryProcessMSE`: Laplace transform
  $\mathbb{E}[e^{-2\theta Y}] = \mu / (\mu + 2\theta)$ under `ProbabilityTheory.expMeasure μ` and
  convergence of the Cesàro long-term MSE quotient to the stationary cycle ratio.
* `Papers.«arxiv-2303.13485».mafSelectIndex`, `Papers.«arxiv-2303.13485».rrSelectIndex`,
  `Papers.«arxiv-2303.13485».SatisfiesTotalSamplingConstraint`, and
  `Papers.«arxiv-2303.13485».SatisfiesPerProcessSamplingConstraint`: Maximum-Age-First (MAF) and
  Round-Robin (RR) scheduling rules and total/per-process sampling frequency constraints.

## Source correspondence

* Section 2, equations (1)–(11) (`\label{eq_ou_evol}`, `\label{eq_smpl-const-genatwill}`,
  `\label{eq_smpl-const-maf}`, `\label{eq_aoi}`, `\label{MSE_value}`, `\label{long_term_MSE}`,
  `\label{opt_gen_maf}`): `MultiProcessOUSystem`, `ouStationaryVar`, `ouInstantMSE`, `aoiAt`,
  `ouMMSEEstimate`, `mafSelectIndex`, `rrSelectIndex`, `SatisfiesTotalSamplingConstraint`,
  `SatisfiesPerProcessSamplingConstraint`, and `longTermCesaroMSE_eq_stationaryProcessMSE`.
* Section 4, equations (41)–(43) (`\label{mse_final}`): `ouCycleMSEIntegral`,
  `integral_ouInstantMSE_Ioc_eq`, `integral_exp_neg_mul_expMeasure`, `expectedCycleMSE`, and
  `stationaryProcessMSE`.
* Section 6.1, numerical benchmark (`\label{fig:threshold_epsilon}`): `twoProcessBenchmarkSystem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_13485

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

section SystemParameters

/-- Parameter bundle for a remote estimation system tracking `K` independent Ornstein–Uhlenbeck
processes through a shared exponential-service queue of rate `μ`, a total sampling frequency
budget `fmax`, and a memoryless erasure channel with erasure probability `ε ∈ [0, 1)`. -/
@[ext]
structure MultiProcessOUSystem (K : ℕ) where
  /-- Service rate $\mu > 0$ of the shared exponential processing queue. -/
  μ : ℝ
  /-- Maximum total sampling frequency budget $f_{\max} > 0$. -/
  fmax : ℝ
  /-- Channel erasure probability $\epsilon \in [0, 1)$. -/
  ε : ℝ
  /-- Mean-reversion speed $\theta_k > 0$ of each Ornstein–Uhlenbeck process $k$. -/
  θ : Fin K → ℝ
  /-- Diffusion volatility $\sigma_k > 0$ of each Ornstein–Uhlenbeck process $k$. -/
  σ : Fin K → ℝ
  /-- Strict positivity of the number of monitored processes $K > 0$. -/
  hK : 0 < K
  /-- Strict positivity of the queue service rate $\mu > 0$. -/
  hμ : 0 < μ
  /-- Strict positivity of the total sampling frequency budget $f_{\max} > 0$. -/
  hfmax : 0 < fmax
  /-- Nonnegativity of the channel erasure probability $0 \le \epsilon$. -/
  hε_nonneg : 0 ≤ ε
  /-- Strict sub-unity bound on the channel erasure probability $\epsilon < 1$. -/
  hε_lt_one : ε < 1
  /-- Strict positivity of the drift rate $\theta_k > 0$ for every process $k$. -/
  hθ : ∀ k, 0 < θ k
  /-- Strict positivity of the volatility $\sigma_k > 0$ for every process $k$. -/
  hσ : ∀ k, 0 < σ k

namespace MultiProcessOUSystem

/-- Any valid multi-process OU system has a nonzero number of processes. -/
theorem neZero {K : ℕ} (sys : MultiProcessOUSystem K) : NeZero K :=
  ⟨Nat.ne_of_gt sys.hK⟩

/-- The successful transmission probability $1 - \epsilon$ is strictly positive. -/
theorem one_sub_eps_pos {K : ℕ} (sys : MultiProcessOUSystem K) : 0 < 1 - sys.ε :=
  sub_pos.mpr sys.hε_lt_one

/-- The successful transmission probability $1 - \epsilon$ is at most $1$. -/
theorem one_sub_eps_le_one {K : ℕ} (sys : MultiProcessOUSystem K) : 1 - sys.ε ≤ 1 :=
  sub_le_self 1 sys.hε_nonneg

/-- The minimum average global inter-sampling time $1 / f_{\max}$ is strictly positive. -/
theorem inv_fmax_pos {K : ℕ} (sys : MultiProcessOUSystem K) : 0 < 1 / sys.fmax :=
  one_div_pos.mpr sys.hfmax

/-- The minimum average per-process inter-sampling time $K / f_{\max}$ is strictly positive. -/
theorem perProcess_min_interSampling_pos {K : ℕ} (sys : MultiProcessOUSystem K) :
    0 < (K : ℝ) / sys.fmax :=
  div_pos (Nat.cast_pos.mpr sys.hK) sys.hfmax

/-- The mean single-packet service time $1 / \mu$ is strictly positive. -/
theorem expectedServiceTime_pos {K : ℕ} (sys : MultiProcessOUSystem K) : 0 < 1 / sys.μ :=
  one_div_pos.mpr sys.hμ

/-- The expected number of geometric trials $1 / (1 - \epsilon)$ until an unerased reception is at
least $1$. -/
theorem one_le_expectedAttempts {K : ℕ} (sys : MultiProcessOUSystem K) :
    1 ≤ 1 / (1 - sys.ε) :=
  one_le_one_div sys.one_sub_eps_pos sys.one_sub_eps_le_one

end MultiProcessOUSystem

/-- Concrete two-process benchmark system from Section 6.1 with $\boldsymbol{\theta} = [0.1, 0.5]$,
$\boldsymbol{\sigma} = [1, 2]$, service rate $\mu = 1$, sampling budget $f_{\max} = 1.5$, and
erasure probability $\epsilon = 0.3$. -/
def twoProcessBenchmarkSystem : MultiProcessOUSystem 2 where
  μ := 1
  fmax := 1.5
  ε := 0.3
  θ := ![0.1, 0.5]
  σ := ![1, 2]
  hK := by norm_num
  hμ := by norm_num
  hfmax := by norm_num
  hε_nonneg := by norm_num
  hε_lt_one := by norm_num
  hθ := fun k ↦ by fin_cases k <;> norm_num
  hσ := fun k ↦ by fin_cases k <;> norm_num

/-- Service rate $\mu = 1$ of `twoProcessBenchmarkSystem`. -/
@[simp]
theorem twoProcessBenchmarkSystem_μ : twoProcessBenchmarkSystem.μ = 1 := rfl

/-- Total sampling budget $f_{\max} = 1.5$ of `twoProcessBenchmarkSystem`. -/
@[simp]
theorem twoProcessBenchmarkSystem_fmax : twoProcessBenchmarkSystem.fmax = 1.5 := rfl

/-- Erasure probability $\epsilon = 0.3$ of `twoProcessBenchmarkSystem`. -/
@[simp]
theorem twoProcessBenchmarkSystem_ε : twoProcessBenchmarkSystem.ε = 0.3 := rfl

/-- Drift rate $\theta_0 = 0.1$ of the first process in `twoProcessBenchmarkSystem`. -/
@[simp]
theorem twoProcessBenchmarkSystem_θ_zero : twoProcessBenchmarkSystem.θ 0 = 0.1 := rfl

/-- Drift rate $\theta_1 = 0.5$ of the second process in `twoProcessBenchmarkSystem`. -/
@[simp]
theorem twoProcessBenchmarkSystem_θ_one : twoProcessBenchmarkSystem.θ 1 = 0.5 := rfl

/-- Volatility $\sigma_0 = 1$ of the first process in `twoProcessBenchmarkSystem`. -/
@[simp]
theorem twoProcessBenchmarkSystem_σ_zero : twoProcessBenchmarkSystem.σ 0 = 1 := rfl

/-- Volatility $\sigma_1 = 2$ of the second process in `twoProcessBenchmarkSystem`. -/
@[simp]
theorem twoProcessBenchmarkSystem_σ_one : twoProcessBenchmarkSystem.σ 1 = 2 := rfl

end SystemParameters

section OrnsteinUhlenbeckMSE

/-- Steady-state stationary variance $\sigma^2 / (2\theta)$ of a zero-mean Ornstein–Uhlenbeck
process with drift rate $\theta$ and volatility $\sigma$ (Section 2, eq. (1) footnote). -/
noncomputable def ouStationaryVar (θ σ : ℝ) : ℝ :=
  σ ^ 2 / (2 * θ)

/-- Definitional expansion of `ouStationaryVar`. -/
theorem ouStationaryVar_def (θ σ : ℝ) : ouStationaryVar θ σ = σ ^ 2 / (2 * θ) := rfl

/-- The stationary Ornstein–Uhlenbeck variance is strictly positive for $\theta > 0$ and
$\sigma > 0$. -/
theorem ouStationaryVar_pos {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) :
    0 < ouStationaryVar θ σ :=
  div_pos (sq_pos_of_pos hσ) (by positivity)

/-- The stationary Ornstein–Uhlenbeck variance is nonnegative for $\theta > 0$. -/
theorem ouStationaryVar_nonneg {θ : ℝ} (hθ : 0 < θ) (σ : ℝ) :
    0 ≤ ouStationaryVar θ σ :=
  div_nonneg (sq_nonneg σ) (by positivity)

/-- Instantaneous minimum mean square error $\frac{\sigma^2}{2\theta}(1 - e^{-2\theta\Delta})$
of estimating an Ornstein–Uhlenbeck process after elapsed age $\Delta$ (eq. (9)). -/
noncomputable def ouInstantMSE (θ σ Δ : ℝ) : ℝ :=
  (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * Δ))

/-- Definitional expansion of `ouInstantMSE`. -/
theorem ouInstantMSE_def (θ σ Δ : ℝ) :
    ouInstantMSE θ σ Δ = (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * Δ)) := rfl

/-- Factorization of `ouInstantMSE` in terms of `ouStationaryVar`. -/
theorem ouInstantMSE_eq_stationaryVar_mul (θ σ Δ : ℝ) :
    ouInstantMSE θ σ Δ = ouStationaryVar θ σ * (1 - Real.exp (-2 * θ * Δ)) := rfl

/-- At zero elapsed age $\Delta = 0$, the instantaneous Ornstein–Uhlenbeck MSE vanishes. -/
@[simp]
theorem ouInstantMSE_zero (θ σ : ℝ) : ouInstantMSE θ σ 0 = 0 := by
  simp [ouInstantMSE_def]

/-- For $\theta > 0$ and $\Delta \ge 0$, the instantaneous Ornstein–Uhlenbeck MSE is
nonnegative. -/
theorem ouInstantMSE_nonneg {θ Δ : ℝ} (hθ : 0 < θ) (hΔ : 0 ≤ Δ) (σ : ℝ) :
    0 ≤ ouInstantMSE θ σ Δ := by
  rw [ouInstantMSE_eq_stationaryVar_mul]
  exact mul_nonneg (ouStationaryVar_nonneg hθ σ)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))

/-- For $\theta > 0$ and $\sigma > 0$, the instantaneous Ornstein–Uhlenbeck MSE is strictly
bounded above by the stationary variance $\sigma^2 / (2\theta)$. -/
theorem ouInstantMSE_lt_stationaryVar {θ σ Δ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) :
    ouInstantMSE θ σ Δ < ouStationaryVar θ σ := by
  rw [ouInstantMSE_eq_stationaryVar_mul]
  have hvar : 0 < ouStationaryVar θ σ := ouStationaryVar_pos hθ hσ
  have hexp : 0 < Real.exp (-2 * θ * Δ) := Real.exp_pos _
  nlinarith

/-- For $\theta > 0$, the instantaneous Ornstein–Uhlenbeck MSE is bounded above by the stationary
variance $\sigma^2 / (2\theta)$. -/
theorem ouInstantMSE_le_stationaryVar {θ Δ : ℝ} (hθ : 0 < θ) (σ : ℝ) :
    ouInstantMSE θ σ Δ ≤ ouStationaryVar θ σ := by
  rw [ouInstantMSE_eq_stationaryVar_mul]
  have hvar : 0 ≤ ouStationaryVar θ σ := ouStationaryVar_nonneg hθ σ
  have hexp : 0 ≤ Real.exp (-2 * θ * Δ) := Real.exp_nonneg _
  nlinarith

/-- For $\theta > 0$ and $\sigma > 0$, the instantaneous Ornstein–Uhlenbeck MSE is strictly
increasing in the age $\Delta \in [0, \infty)$. -/
theorem strictMonoOn_ouInstantMSE {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) :
    StrictMonoOn (ouInstantMSE θ σ) (Ici 0) := by
  intro Δ₁ _ Δ₂ _ hlt
  simp only [ouInstantMSE_eq_stationaryVar_mul]
  have hvar : 0 < ouStationaryVar θ σ := ouStationaryVar_pos hθ hσ
  have hexp : Real.exp (-2 * θ * Δ₂) < Real.exp (-2 * θ * Δ₁) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  nlinarith

/-- For $\theta > 0$, the instantaneous Ornstein–Uhlenbeck MSE is monotone nondecreasing on
$[0, \infty)$. -/
theorem monotoneOn_ouInstantMSE {θ : ℝ} (hθ : 0 < θ) (σ : ℝ) :
    MonotoneOn (ouInstantMSE θ σ) (Ici 0) := by
  intro Δ₁ _ Δ₂ _ hle
  simp only [ouInstantMSE_eq_stationaryVar_mul]
  have hvar : 0 ≤ ouStationaryVar θ σ := ouStationaryVar_nonneg hθ σ
  have hexp : Real.exp (-2 * θ * Δ₂) ≤ Real.exp (-2 * θ * Δ₁) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  nlinarith

/-- As the elapsed age $\Delta \to +\infty$, `ouInstantMSE θ σ Δ` converges to the stationary
variance $\sigma^2 / (2\theta)$. -/
theorem tendsto_ouInstantMSE_atTop {θ : ℝ} (hθ : 0 < θ) (σ : ℝ) :
    Tendsto (ouInstantMSE θ σ) atTop (𝓝 (ouStationaryVar θ σ)) := by
  have hlin : Tendsto (fun Δ : ℝ ↦ -2 * θ * Δ) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * θ < 0)
  have hexp : Tendsto (fun Δ : ℝ ↦ Real.exp (-2 * θ * Δ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hfactor : Tendsto (fun Δ : ℝ ↦ 1 - Real.exp (-2 * θ * Δ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  have hmul : Tendsto (fun Δ : ℝ ↦ ouStationaryVar θ σ * (1 - Real.exp (-2 * θ * Δ)))
      atTop (𝓝 (ouStationaryVar θ σ * (1 - 0))) :=
    tendsto_const_nhds.mul hfactor
  rw [show ouInstantMSE θ σ =
      fun Δ : ℝ ↦ ouStationaryVar θ σ * (1 - Real.exp (-2 * θ * Δ)) from
    funext (ouInstantMSE_eq_stationaryVar_mul θ σ)]
  simpa using hmul

end OrnsteinUhlenbeckMSE

section AoIAndMMSE

/-- Instantaneous Age of Information $\mathrm{AoI}(t) = t - \tilde{S}$ at time $t$ given the
sampling timestamp $\tilde{S}$ of the most recently received packet (eq. (5)). -/
def aoiAt (S_tilde t : ℝ) : ℝ :=
  t - S_tilde

/-- Definitional expansion of `aoiAt`. -/
theorem aoiAt_def (S_tilde t : ℝ) : aoiAt S_tilde t = t - S_tilde := rfl

/-- At the generation timestamp $t = \tilde{S}$, the Age of Information is zero. -/
@[simp]
theorem aoiAt_self (S_tilde : ℝ) : aoiAt S_tilde S_tilde = 0 :=
  sub_self S_tilde

/-- Evaluating `aoiAt` at $\tilde{S} + \delta$ yields $\delta$. -/
@[simp]
theorem aoiAt_add_left (S_tilde δ : ℝ) : aoiAt S_tilde (S_tilde + δ) = δ :=
  add_sub_cancel_left S_tilde δ

/-- Age of Information is nonnegative for all $t \ge \tilde{S}$. -/
theorem aoiAt_nonneg {S_tilde t : ℝ} (hst : S_tilde ≤ t) : 0 ≤ aoiAt S_tilde t :=
  sub_nonneg.mpr hst

/-- Minimum mean square error (MMSE) predictor $\hat{X}_t = X_{\tilde{S}} e^{-\theta(t - s)}$ of
a zero-mean Ornstein–Uhlenbeck process at time $t$ given sample value $x_{\mathrm{sample}}$ taken
at time $s$ (eq. (7)). -/
noncomputable def ouMMSEEstimate (θ x_sample s t : ℝ) : ℝ :=
  x_sample * Real.exp (-θ * (t - s))

/-- Definitional expansion of `ouMMSEEstimate`. -/
theorem ouMMSEEstimate_def (θ x_sample s t : ℝ) :
    ouMMSEEstimate θ x_sample s t = x_sample * Real.exp (-θ * (t - s)) := rfl

/-- At the sampling instant $t = s$, the MMSE estimate equals the observed sample value. -/
@[simp]
theorem ouMMSEEstimate_self (θ x_sample s : ℝ) :
    ouMMSEEstimate θ x_sample s s = x_sample := by
  simp [ouMMSEEstimate_def]

/-- Instantaneous MSE expressed directly as a function of `aoiAt S_tilde t` (eq. (9)). -/
theorem ouInstantMSE_aoiAt_eq (θ σ S_tilde t : ℝ) :
    ouInstantMSE θ σ (aoiAt S_tilde t) =
      (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * θ * (t - S_tilde))) := rfl

/-- For $\theta > 0$ and $t \ge \tilde{S}$, `ouInstantMSE θ σ (aoiAt S_tilde t)` is
nonnegative. -/
theorem ouInstantMSE_aoiAt_nonneg {θ S_tilde t : ℝ} (hθ : 0 < θ) (hst : S_tilde ≤ t) (σ : ℝ) :
    0 ≤ ouInstantMSE θ σ (aoiAt S_tilde t) :=
  ouInstantMSE_nonneg hθ (aoiAt_nonneg hst) σ

end AoIAndMMSE

section SingleEpochIntegral

/-- Closed-form single-epoch cumulative MSE integral
$\frac{\sigma^2}{2\theta}\bigl(\Gamma - \frac{1}{2\theta} e^{-2\theta Y_0}(1 - e^{-2\theta\Gamma})
\bigr)$ over an epoch of duration $\Gamma$ starting after service delay $Y_0$ (eq. (34)). -/
noncomputable def ouCycleMSEIntegral (θ σ Y₀ Γ : ℝ) : ℝ :=
  (σ ^ 2 / (2 * θ)) * (Γ - (1 / (2 * θ)) * Real.exp (-2 * θ * Y₀) * (1 - Real.exp (-2 * θ * Γ)))

/-- Definitional expansion of `ouCycleMSEIntegral`. -/
theorem ouCycleMSEIntegral_def (θ σ Y₀ Γ : ℝ) :
    ouCycleMSEIntegral θ σ Y₀ Γ =
      (σ ^ 2 / (2 * θ)) *
        (Γ - (1 / (2 * θ)) * Real.exp (-2 * θ * Y₀) * (1 - Real.exp (-2 * θ * Γ))) := rfl

/-- Over an epoch of zero duration $\Gamma = 0$, `ouCycleMSEIntegral` vanishes. -/
@[simp]
theorem ouCycleMSEIntegral_zero_duration (θ σ Y₀ : ℝ) :
    ouCycleMSEIntegral θ σ Y₀ 0 = 0 := by
  simp [ouCycleMSEIntegral_def]

/-- Exact evaluation of the single-epoch MSE integral $\int_{D}^{D + \Gamma}
\mathrm{ouInstantMSE}(\theta, \sigma, t - \tilde{S})\,\mathrm{d}t$ where $D = \tilde{S} + Y_0$
and $\theta > 0$ (eq. (34)). -/
theorem integral_ouInstantMSE_Ioc_eq {θ : ℝ} (hθ : 0 < θ) (σ S_tilde Y₀ Γ : ℝ) :
    ∫ t in S_tilde + Y₀..S_tilde + Y₀ + Γ, ouInstantMSE θ σ (t - S_tilde) =
      ouCycleMSEIntegral θ σ Y₀ Γ := by
  have h2θ : 2 * θ ≠ 0 := by positivity
  let F : ℝ → ℝ := fun t ↦
    (σ ^ 2 / (2 * θ)) * (t + Real.exp (-2 * θ * (t - S_tilde)) / (2 * θ))
  have hderiv : ∀ t ∈ uIcc (S_tilde + Y₀) (S_tilde + Y₀ + Γ),
      HasDerivAt F (ouInstantMSE θ σ (t - S_tilde)) t := by
    intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ -2 * θ * (u - S_tilde)) (-2 * θ) t := by
      simpa using ((hasDerivAt_id t).sub_const S_tilde).const_mul (-2 * θ)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * θ * (u - S_tilde)))
        (Real.exp (-2 * θ * (t - S_tilde)) * (-2 * θ)) t :=
      (Real.hasDerivAt_exp _).comp t hlin
    have hinner : HasDerivAt (fun u : ℝ ↦ u + Real.exp (-2 * θ * (u - S_tilde)) / (2 * θ))
        (1 + Real.exp (-2 * θ * (t - S_tilde)) * (-2 * θ) / (2 * θ)) t :=
      (hasDerivAt_id t).add (hexp.div_const (2 * θ))
    convert hinner.const_mul (σ ^ 2 / (2 * θ)) using 1
    rw [ouInstantMSE_def]
    field_simp [h2θ]
    ring
  have hint : IntervalIntegrable (fun t ↦ ouInstantMSE θ σ (t - S_tilde)) volume
      (S_tilde + Y₀) (S_tilde + Y₀ + Γ) := by
    refine Continuous.intervalIntegrable ?_ _ _
    unfold ouInstantMSE
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hexp_split :
      Real.exp (-2 * θ * (S_tilde + Y₀ + Γ - S_tilde)) =
        Real.exp (-2 * θ * Y₀) * Real.exp (-2 * θ * Γ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_start : Real.exp (-2 * θ * (S_tilde + Y₀ - S_tilde)) = Real.exp (-2 * θ * Y₀) := by
    congr 1
    ring
  rw [hexp_split, hexp_start, ouCycleMSEIntegral_def]
  field_simp [h2θ]
  ring

/-- Corollary of `integral_ouInstantMSE_Ioc_eq` written in terms of the delivery instant
$D = \tilde{S} + Y_0$. -/
theorem integral_ouInstantMSE_delivery_eq {θ : ℝ} (hθ : 0 < θ) {D S_tilde Y₀ : ℝ}
    (hD : D = S_tilde + Y₀) (σ Γ : ℝ) :
    ∫ t in D..D + Γ, ouInstantMSE θ σ (t - S_tilde) = ouCycleMSEIntegral θ σ Y₀ Γ := by
  rw [hD]
  exact integral_ouInstantMSE_Ioc_eq hθ σ S_tilde Y₀ Γ

/-- For $\theta > 0$, $Y_0 \ge 0$, and $\Gamma \ge 0$, `ouCycleMSEIntegral θ σ Y₀ Γ` is
nonnegative. -/
theorem ouCycleMSEIntegral_nonneg {θ Y₀ Γ : ℝ} (hθ : 0 < θ) (hY : 0 ≤ Y₀) (hΓ : 0 ≤ Γ) (σ : ℝ) :
    0 ≤ ouCycleMSEIntegral θ σ Y₀ Γ := by
  rw [← integral_ouInstantMSE_Ioc_eq hθ σ 0 Y₀ Γ]
  apply intervalIntegral.integral_nonneg (by linarith)
  intro t ht
  exact ouInstantMSE_nonneg hθ (by linarith [ht.1]) σ

end SingleEpochIntegral

section ExpectedCycleAndStationaryMSE

/-- Laplace transform $\mathbb{E}[e^{-2\theta Y}] = \mu / (\mu + 2\theta)$ of an exponential
service time $Y \sim \exp(\mu)$ with rate $\mu > 0$ evaluated at $2\theta > 0$ (eq. (36)). -/
theorem integral_exp_neg_mul_expMeasure {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) :
    ∫ y, Real.exp (-2 * θ * y) ∂(ProbabilityTheory.expMeasure μ) = μ / (μ + 2 * θ) := by
  have hmgf := TauCeti.Probability.mgf_id_expMeasure hμ (t := -2 * θ) (by linarith)
  simpa [ProbabilityTheory.mgf, sub_neg_eq_add] using hmgf

/-- Expected single-cycle cumulative MSE
$\frac{\sigma^2}{2\theta}\bigl(\mathbb{E}[\Gamma] - \frac{1}{2\theta}\frac{\mu}{\mu + 2\theta}
(1 - \mathbb{E}[e^{-2\theta\Gamma}])\bigr)$ for an Ornstein–Uhlenbeck process with parameters
$(\theta, \sigma)$ served by an $\exp(\mu)$ queue (eq. (36)). -/
noncomputable def expectedCycleMSE (θ σ μ EΓ ELaplace : ℝ) : ℝ :=
  (σ ^ 2 / (2 * θ)) * (EΓ - (1 / (2 * θ)) * (μ / (μ + 2 * θ)) * (1 - ELaplace))

/-- Definitional expansion of `expectedCycleMSE`. -/
theorem expectedCycleMSE_def (θ σ μ EΓ ELaplace : ℝ) :
    expectedCycleMSE θ σ μ EΓ ELaplace =
      (σ ^ 2 / (2 * θ)) * (EΓ - (1 / (2 * θ)) * (μ / (μ + 2 * θ)) * (1 - ELaplace)) := rfl

/-- Long-term stationary time-average MSE $\overline{\mathrm{mse}} = \mathbb{E}[\text{cycle MSE}] /
\mathbb{E}[\Gamma]$ of a single Ornstein–Uhlenbeck process across i.i.d. renewal epochs
(eq. (15)). -/
noncomputable def stationaryProcessMSE (θ σ μ EΓ ELaplace : ℝ) : ℝ :=
  expectedCycleMSE θ σ μ EΓ ELaplace / EΓ

/-- Definitional expansion of `stationaryProcessMSE`. -/
theorem stationaryProcessMSE_def (θ σ μ EΓ ELaplace : ℝ) :
    stationaryProcessMSE θ σ μ EΓ ELaplace = expectedCycleMSE θ σ μ EΓ ELaplace / EΓ := rfl

/-- Long-term stationary sum MSE $\sum_{k=1}^K \overline{\mathrm{mse}}^{[k]}$ across all $K$
processes in `sys` (eq. (16)). -/
noncomputable def stationarySumMSE {K : ℕ} (sys : MultiProcessOUSystem K) (EΓ : ℝ)
    (ELaplace : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, stationaryProcessMSE (sys.θ k) (sys.σ k) sys.μ EΓ (ELaplace k)

/-- Definitional expansion of `stationarySumMSE`. -/
theorem stationarySumMSE_def {K : ℕ} (sys : MultiProcessOUSystem K) (EΓ : ℝ)
    (ELaplace : Fin K → ℝ) :
    stationarySumMSE sys EΓ ELaplace =
      ∑ k : Fin K, stationaryProcessMSE (sys.θ k) (sys.σ k) sys.μ EΓ (ELaplace k) := rfl

/-- Under stationary renewal cycles where every cycle $i$ has expected cumulative MSE equal to
`expectedCycleMSE θ σ μ EΓ ELaplace` and expected duration `EΓ ≠ 0`, the finite-horizon Cesàro
ratio over `T ≥ 1` epochs equals `stationaryProcessMSE θ σ μ EΓ ELaplace` (eq. (10) → eq. (15)). -/
theorem longTermCesaroMSE_eq_stationaryProcessMSE {θ σ μ EΓ ELaplace : ℝ} (hEΓ : EΓ ≠ 0)
    {num den : ℕ → ℝ} (hnum : ∀ i, num i = expectedCycleMSE θ σ μ EΓ ELaplace)
    (hden : ∀ i, den i = EΓ) {T : ℕ} (hT : 1 ≤ T) :
    (∑ i ∈ Finset.range T, num i) / (∑ i ∈ Finset.range T, den i) =
      stationaryProcessMSE θ σ μ EΓ ELaplace := by
  simp only [hnum, hden, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden0 : (T : ℝ) * EΓ ≠ 0 := mul_ne_zero hT0 hEΓ
  rw [stationaryProcessMSE_def, div_eq_div_iff hden0 hEΓ]
  ring

/-- Asymptotic convergence of the Cesàro MSE quotient along `Filter.atTop` under stationary
renewal cycles (eq. (10)). -/
theorem tendsto_longTermCesaroMSE_atTop {θ σ μ EΓ ELaplace : ℝ} (hEΓ : EΓ ≠ 0)
    {num den : ℕ → ℝ} (hnum : ∀ i, num i = expectedCycleMSE θ σ μ EΓ ELaplace)
    (hden : ∀ i, den i = EΓ) :
    Tendsto (fun T : ℕ ↦ (∑ i ∈ Finset.range T, num i) / (∑ i ∈ Finset.range T, den i))
      atTop (𝓝 (stationaryProcessMSE θ σ μ EΓ ELaplace)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact (longTermCesaroMSE_eq_stationaryProcessMSE hEΓ hnum hden hT).symm

end ExpectedCycleAndStationaryMSE

section SchedulingAndConstraints

/-- Maximum-Age-First (MAF) scheduling index $\kappa(t) \in \arg\max_k \mathrm{AoI}^{[k]}(t)$,
selecting a process achieving the maximum instantaneous Age of Information (Section 2, eq. (3)). -/
noncomputable def mafSelectIndex {K : ℕ} [NeZero K] (aoi : Fin K → ℝ) : Fin K :=
  Classical.choose (Finset.exists_max_image Finset.univ aoi Finset.univ_nonempty)

/-- The process index chosen by `mafSelectIndex` achieves an Age of Information at least as large
as every process $k \in \mathrm{Fin}\,K$. -/
theorem le_mafSelectIndex {K : ℕ} [NeZero K] (aoi : Fin K → ℝ) (k : Fin K) :
    aoi k ≤ aoi (mafSelectIndex aoi) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ aoi Finset.univ_nonempty)).2 k (Finset.mem_univ k)

/-- If a unique process $k$ strictly dominates all other processes in Age of Information, then
`mafSelectIndex aoi = k`. -/
theorem mafSelectIndex_eq_of_strictMax {K : ℕ} [NeZero K] (aoi : Fin K → ℝ) (k : Fin K)
    (hmax : ∀ j : Fin K, j ≠ k → aoi j < aoi k) :
    mafSelectIndex aoi = k := by
  by_contra hne
  exact not_lt_of_ge (le_mafSelectIndex aoi k) (hmax (mafSelectIndex aoi) hne)

/-- Round-Robin (RR) scheduling index at discrete transmission step `step : ℕ`, cycling through
processes $0, 1, \dots, K - 1$ modulo $K$ regardless of erasure feedback (Section 2). -/
def rrSelectIndex (K : ℕ) [NeZero K] (step : ℕ) : Fin K :=
  ⟨step % K, Nat.mod_lt step (NeZero.pos K)⟩

/-- Definitional expansion of `rrSelectIndex`. -/
theorem rrSelectIndex_def (K : ℕ) [NeZero K] (step : ℕ) :
    rrSelectIndex K step = ⟨step % K, Nat.mod_lt step (NeZero.pos K)⟩ := rfl

/-- At step `0`, Round-Robin scheduling selects process `0`. -/
@[simp]
theorem rrSelectIndex_zero (K : ℕ) [NeZero K] : rrSelectIndex K 0 = 0 := by
  ext
  simp [rrSelectIndex_def]

/-- Round-Robin scheduling is $K$-periodic: advancing by $K$ steps returns to the same process. -/
@[simp]
theorem rrSelectIndex_add_self (K : ℕ) [NeZero K] (step : ℕ) :
    rrSelectIndex K (step + K) = rrSelectIndex K step := by
  ext
  simp [rrSelectIndex_def, Nat.add_mod_right]

/-- Advancing Round-Robin scheduling by any multiple $m \cdot K$ steps preserves the selected
process. -/
@[simp]
theorem rrSelectIndex_add_mul_self (K : ℕ) [NeZero K] (step m : ℕ) :
    rrSelectIndex K (step + m * K) = rrSelectIndex K step := by
  ext
  simp [rrSelectIndex_def, Nat.add_mul_mod_self_right]

/-- Within every $K$-step round `[round * K, (round + 1) * K)`, Round-Robin scheduling visits
every process $k \in \mathrm{Fin}\,K$. -/
theorem rrSelectIndex_round_surjective (K : ℕ) [NeZero K] (round : ℕ) (k : Fin K) :
    ∃ offset < K, rrSelectIndex K (round * K + offset) = k := by
  refine ⟨k.1, k.2, ?_⟩
  ext
  simp [rrSelectIndex_def, Nat.mod_eq_of_lt k.2]

/-- Within every $K$-step round, Round-Robin scheduling is injective on offsets `offset < K`. -/
theorem rrSelectIndex_round_injOn (K : ℕ) [NeZero K] (round : ℕ) :
    Set.InjOn (fun offset ↦ rrSelectIndex K (round * K + offset)) (Set.Iio K) := by
  intro a ha b hb hab
  have hval : (round * K + a) % K = (round * K + b) % K := congrArg Fin.val hab
  simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hval

/-- Total sampling frequency constraint (Section 2, eq. (2)): the lower limit (in `EReal`) of the
expected average global inter-sampling time $\frac{1}{n}\sum_{i=1}^n \mathbb{E}[\ell_{i+1} -
\ell_i]$ is at least $1 / f_{\max}$. -/
def SatisfiesTotalSamplingConstraint (fmax : ℝ) (expectedInterSample : ℕ → ℝ) : Prop :=
  ((1 / fmax : ℝ) : EReal) ≤
    Filter.liminf
      (fun n : ℕ ↦ (((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, expectedInterSample i : ℝ) : EReal))
      Filter.atTop

/-- Per-process sampling frequency constraint (Section 2, eq. (4)): under symmetric scheduling
across $K$ processes, each process $k$ has lower limit (in `EReal`) of expected average
inter-sampling time at least $K / f_{\max}$. -/
def SatisfiesPerProcessSamplingConstraint {K : ℕ} (fmax : ℝ)
    (expectedProcessInterSample : Fin K → ℕ → ℝ) : Prop :=
  ∀ k : Fin K, (((K : ℝ) / fmax : ℝ) : EReal) ≤
    Filter.liminf
      (fun n : ℕ ↦
        (((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, expectedProcessInterSample k i : ℝ) : EReal))
      Filter.atTop

/-- Telescoping reformulation of `SatisfiesTotalSamplingConstraint` for expected global sampling
instants `expectedInstant : ℕ → ℝ` (eq. (2)). -/
theorem satisfiesTotalSamplingConstraint_telescoping_iff (fmax : ℝ)
    (expectedInstant : ℕ → ℝ) :
    SatisfiesTotalSamplingConstraint fmax
        (fun i ↦ expectedInstant (i + 1) - expectedInstant i) ↔
      ((1 / fmax : ℝ) : EReal) ≤
        Filter.liminf
          (fun n : ℕ ↦
            (((1 / (n : ℝ)) * (expectedInstant n - expectedInstant 0) : ℝ) : EReal))
          Filter.atTop := by
  simp only [SatisfiesTotalSamplingConstraint, Finset.sum_range_sub]

/-- Telescoping reformulation of `SatisfiesPerProcessSamplingConstraint` for expected
per-process sampling instants `expectedProcessInstant : Fin K → ℕ → ℝ` (eq. (4) → eq. (22)). -/
theorem satisfiesPerProcessSamplingConstraint_telescoping_iff {K : ℕ} (fmax : ℝ)
    (expectedProcessInstant : Fin K → ℕ → ℝ) :
    SatisfiesPerProcessSamplingConstraint fmax
        (fun k i ↦ expectedProcessInstant k (i + 1) - expectedProcessInstant k i) ↔
      ∀ k : Fin K, (((K : ℝ) / fmax : ℝ) : EReal) ≤
        Filter.liminf
          (fun n : ℕ ↦
            (((1 / (n : ℝ)) * (expectedProcessInstant k n - expectedProcessInstant k 0) : ℝ) :
              EReal))
          Filter.atTop := by
  simp only [SatisfiesPerProcessSamplingConstraint, Finset.sum_range_sub]

/-- For a stationary policy with constant expected global inter-sampling time `d`,
`SatisfiesTotalSamplingConstraint fmax` reduces to `1 / fmax ≤ d`. -/
theorem satisfiesTotalSamplingConstraint_const_iff (fmax d : ℝ) :
    SatisfiesTotalSamplingConstraint fmax (fun _ ↦ d) ↔ 1 / fmax ≤ d := by
  have hev :
      (fun n : ℕ ↦ (((1 / (n : ℝ)) * ∑ _i ∈ Finset.range n, d : ℝ) : EReal)) =ᶠ[atTop]
        fun _ ↦ (d : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Finset.sum_const, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hn0]
  rw [SatisfiesTotalSamplingConstraint, Filter.liminf_congr hev, Filter.liminf_const,
    EReal.coe_le_coe_iff]

/-- For a stationary policy where every process $k$ has constant expected inter-sampling time
`d`, `SatisfiesPerProcessSamplingConstraint fmax` holds iff `(K : ℝ) / fmax ≤ d` (for `K > 0`). -/
theorem satisfiesPerProcessSamplingConstraint_const_iff {K : ℕ} (hK : 0 < K) (fmax d : ℝ) :
    SatisfiesPerProcessSamplingConstraint (K := K) fmax (fun _ _ ↦ d) ↔ (K : ℝ) / fmax ≤ d := by
  have hev :
      (fun n : ℕ ↦ (((1 / (n : ℝ)) * ∑ _i ∈ Finset.range n, d : ℝ) : EReal)) =ᶠ[atTop]
        fun _ ↦ (d : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Finset.sum_const, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hn0]
  simp only [SatisfiesPerProcessSamplingConstraint, Filter.liminf_congr hev, Filter.liminf_const,
    EReal.coe_le_coe_iff]
  exact ⟨fun h ↦ h ⟨0, hK⟩, fun h _ ↦ h⟩

/-- Any global inter-sampling schedule whose running average is eventually at least `1 / fmax`
(in particular any unbounded-above schedule) satisfies `SatisfiesTotalSamplingConstraint fmax`. -/
theorem satisfiesTotalSamplingConstraint_of_tendsto_atTop (fmax : ℝ)
    (expectedInterSample : ℕ → ℝ)
    (htop :
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, expectedInterSample i)
        atTop atTop) :
    SatisfiesTotalSamplingConstraint fmax expectedInterSample := by
  rw [SatisfiesTotalSamplingConstraint]
  refine le_liminf_of_le ?_ ?_
  · isBoundedDefault
  · filter_upwards [htop.eventually_ge_atTop (1 / fmax)] with n hn
    exact EReal.coe_le_coe_iff.mpr hn

end SchedulingAndConstraints

end Papers.arxiv_2303_13485
