module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antesh Upadhyay, Abolfazl Hashemi,
   "Improved Convergence Analysis and SNR Control Strategies for Federated Learning in the
   Presence of Noise", arXiv:2307.07406 (v1), https://arxiv.org/abs/2307.07406, DOI:
   https://doi.org/10.1109/ACCESS.2023.3288613. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2307_07406.Basic
public import Papers.arxiv_2307_07406.FedAvgSystem
public import Papers.arxiv_2307_07406.FedAvgConvergence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Downlink/Uplink SNR Definitions, Uniform-Variance Rates, and SNR Control Schedules

This module formalizes the per-client downlink and uplink signal-to-noise ratio (`SNR`) quantities,
the uniform noise-variance bounds and asymptotic `Asymptotics.IsBigO` rates, and the theory-guided
online SNR scaling schedules that push both uplink and downlink channel noise into strictly
higher-order `o(1 / √K)` convergence terms (`arXiv:2307.07406v1`, Sections II and IV) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_07406.NoisyFedAvgSystem.downlinkSNROfScale`,
  `Papers.arxiv_2307_07406.NoisyFedAvgSystem.downlinkSNR`,
  `Papers.arxiv_2307_07406.NoisyFedAvgSystem.uplinkSNROfScale`,
  `Papers.arxiv_2307_07406.NoisyFedAvgSystem.uplinkSNR`: per-round, per-client downlink and uplink
  signal-to-noise ratios and guarded variance-comparison lemmas.
* `Papers.arxiv_2307_07406.noisyFedAvg_avg_variance_bound`,
  `Papers.arxiv_2307_07406.noisyFedAvg_uniform_variance_bound`,
  `Papers.arxiv_2307_07406.noisyFedAvg_uniform_variance_bound_alg1`: explicit non-asymptotic
  convergence bounds with uniform `(284 / 3) * L ^ 2` downlink variance constant.
* `Papers.arxiv_2307_07406.noisyFedAvg_coro_isBigO_with_init`,
  `Papers.arxiv_2307_07406.noisyFedAvg_coro_isBigO`: asymptotic `Asymptotics.IsBigO` rates as
  `K → ∞` under uniformly bounded noise variances.
* `Papers.arxiv_2307_07406.noisyFedAvg_snr_higher_order_rate`,
  `Papers.arxiv_2307_07406.noisyFedAvg_snr_noise_ratio_tendsto_zero`: general `O(1 / (E ^ (1 + δ₁)
  * K ^ (1 / 2 + δ₂)))` channel-noise rate and `o(1 / √K)` ratio limit for `0 < δ₂`.
* `Papers.arxiv_2307_07406.noisyFedAvg_snr_schedule_bound`,
  `Papers.arxiv_2307_07406.noisyFedAvg_snr_schedule_noise_tendsto_zero`,
  `Papers.arxiv_2307_07406.noisyFedAvg_snr_schedule_noise_isLittleO`: online round-wise SNR
  scaling schedule (`U_k² ≤ C_U / √(k + 1)` and `N_k² ≤ C_N / (E² (k + 1))`) achieving
  `O(1 / (E² K)) + O((1 + log K) / (E² K)) = o(1 / √K)` channel-noise error.

## Source correspondence

* Section II-A (`\label{eq:SNR-downlink}`, `root_one_column.tex`, lines 183–185) and Section II-C
  (`\label{eq:SNR-uplink}`, lines 215–217): `NoisyFedAvgSystem.downlinkSNROfScale`,
  `NoisyFedAvgSystem.downlinkSNR`, `NoisyFedAvgSystem.uplinkSNROfScale`,
  `NoisyFedAvgSystem.uplinkSNR`, and guarded variance comparison lemmas.
* Section IV (`\label{coro-noisy-fedavg}`, `root_one_column.tex`,
  lines 628–637): `noisyFedAvg_avg_variance_bound`, `noisyFedAvg_uniform_variance_bound`,
  `noisyFedAvg_uniform_variance_bound_alg1`, `noisyFedAvg_coro_isBigO_with_init`,
  `noisyFedAvg_coro_isBigO`.
* Section IV-A (`root_one_column.tex`, lines 639–643): `noisyFedAvg_snr_higher_order_rate`,
  `noisyFedAvg_snr_noise_ratio_tendsto_zero`, `noisyFedAvg_snr_schedule_bound`,
  `noisyFedAvg_snr_schedule_noise_tendsto_zero`, `noisyFedAvg_snr_schedule_noise_isLittleO`.

## Formalization Notes

* In `arXiv:2307.07406v1`, `\label{eq:coro-1}` omits the initialization term
  `O(f(w_0) / √(r * K))` when absorbing it into `O((1 / E) * √(r / K) * σ ^ 2)`; when
  `σ = e = ν = 0` and `f(w_0) > 0`, the right-hand side of `\label{eq:coro-1}` vanishes while the
  initialization term decays at `1 / √K`. We provide both `noisyFedAvg_coro_isBigO_with_init`
  (unconditional on `σ` and `f(w_0)`) and `noisyFedAvg_coro_isBigO` (under
  `0 < sys.σ ∨ sys.obj sys.w0 = 0`).
* In Section IV-A (`root_one_column.tex`, lines 640–642), summing the downlink variance schedule
  `N_k² = O(1 / (E² (k + 1)))` over `K` rounds incurs a harmonic factor `1 + log K`, giving
  `O((1 + log K) / (E² K))`, which remains strictly `o(1 / √K)` (`δ₂ = 1 / 2 - ε` for every
  `ε > 0`), as formalized in `noisyFedAvg_snr_schedule_bound` and
  `noisyFedAvg_snr_schedule_noise_isLittleO`.
-/

open Finset MeasureTheory ProbabilityTheory Filter

open scoped BigOperators RealInnerProductSpace ENNReal

namespace Papers.arxiv_2307_07406

public section

/-! ### Downlink and uplink signal-to-noise ratio (`SNR`) definitions -/

namespace NoisyFedAvgSystem

variable {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Downlink signal-to-noise ratio `E[‖w_k‖²] / E[‖ν_k^{(i)}‖²]` for client `i` in round `k` under
uplink scale `c`. -/
noncomputable def downlinkSNROfScale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) (i : Fin sys.n) : ℝ :=
  (∫ ω, ‖sys.globalIterateOfScale η c k ω‖ ^ 2 ∂μ) / (∫ ω, ‖sys.ν k i ω‖ ^ 2 ∂μ)

/-- Definitional expansion of `NoisyFedAvgSystem.downlinkSNROfScale`. -/
theorem downlinkSNROfScale_def (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) (i : Fin sys.n) :
    sys.downlinkSNROfScale η c k i =
      (∫ ω, ‖sys.globalIterateOfScale η c k ω‖ ^ 2 ∂μ) / (∫ ω, ‖sys.ν k i ω‖ ^ 2 ∂μ) := by rfl

/-- Evaluation of `NoisyFedAvgSystem.downlinkSNROfScale`. -/
@[simp, grind =]
theorem downlinkSNROfScale_apply (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) (i : Fin sys.n) :
    sys.downlinkSNROfScale η c k i =
      (∫ ω, ‖sys.globalIterateOfScale η c k ω‖ ^ 2 ∂μ) / (∫ ω, ‖sys.ν k i ω‖ ^ 2 ∂μ) := by rfl

/-- Non-negativity of `sys.downlinkSNROfScale η c k i`. -/
theorem downlinkSNROfScale_nonneg (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) (i : Fin sys.n) :
    0 ≤ sys.downlinkSNROfScale η c k i :=
  div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Downlink signal-to-noise ratio `E[‖w_k‖²] / E[‖ν_k^{(i)}‖²]` for client `i` in round `k` along
the unscaled iterate trajectory `sys.globalIterate η`. -/
noncomputable def downlinkSNR (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η : ℝ) (k : ℕ) (i : Fin sys.n) : ℝ :=
  (∫ ω, ‖sys.globalIterate η k ω‖ ^ 2 ∂μ) / (∫ ω, ‖sys.ν k i ω‖ ^ 2 ∂μ)

/-- Definitional expansion of `NoisyFedAvgSystem.downlinkSNR`. -/
theorem downlinkSNR_def (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η : ℝ) (k : ℕ) (i : Fin sys.n) :
    sys.downlinkSNR η k i =
      (∫ ω, ‖sys.globalIterate η k ω‖ ^ 2 ∂μ) / (∫ ω, ‖sys.ν k i ω‖ ^ 2 ∂μ) := by rfl

/-- Evaluation of `NoisyFedAvgSystem.downlinkSNR`. -/
@[simp, grind =]
theorem downlinkSNR_apply (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η : ℝ) (k : ℕ) (i : Fin sys.n) :
    sys.downlinkSNR η k i =
      (∫ ω, ‖sys.globalIterate η k ω‖ ^ 2 ∂μ) / (∫ ω, ‖sys.ν k i ω‖ ^ 2 ∂μ) := by rfl

/-- Identification of `sys.downlinkSNR η` with `sys.downlinkSNROfScale η 1`. -/
theorem downlinkSNR_eq_ofScale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η : ℝ) (k : ℕ) (i : Fin sys.n) :
    sys.downlinkSNR η k i = sys.downlinkSNROfScale η 1 k i := by
  simp

/-- Non-negativity of `sys.downlinkSNR η k i`. -/
theorem downlinkSNR_nonneg (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η : ℝ) (k : ℕ) (i : Fin sys.n) :
    0 ≤ sys.downlinkSNR η k i := by
  rw [downlinkSNR_eq_ofScale]
  exact sys.downlinkSNROfScale_nonneg η 1 k i

/-- Guarded downlink noise variance bound from a positive SNR threshold: when
`0 < ∫ ω, ‖sys.ν k i ω‖ ^ 2 ∂μ`, `0 < γ_D`, and `γ_D ≤ sys.downlinkSNROfScale η c k i`, the
downlink noise second moment is at most `E[‖w_k‖²] / γ_D`. -/
theorem downlink_noise_var_le_of_downlinkSNROfScale_ge (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η c : ℝ} {k : ℕ} {i : Fin sys.n} {γ_D : ℝ}
    (hν_pos : 0 < ∫ ω, ‖sys.ν k i ω‖ ^ 2 ∂μ) (hγ_D : 0 < γ_D)
    (hsnr : γ_D ≤ sys.downlinkSNROfScale η c k i) :
    ∫ ω, ‖sys.ν k i ω‖ ^ 2 ∂μ ≤ (∫ ω, ‖sys.globalIterateOfScale η c k ω‖ ^ 2 ∂μ) / γ_D := by
  rw [downlinkSNROfScale_apply, le_div_iff₀ hν_pos] at hsnr
  rwa [le_div_iff₀ hγ_D, mul_comm]

/-- Guarded downlink noise variance bound along `sys.globalIterate η` from a positive SNR
threshold. -/
theorem downlink_noise_var_le_of_downlinkSNR_ge (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η : ℝ} {k : ℕ} {i : Fin sys.n} {γ_D : ℝ}
    (hν_pos : 0 < ∫ ω, ‖sys.ν k i ω‖ ^ 2 ∂μ) (hγ_D : 0 < γ_D)
    (hsnr : γ_D ≤ sys.downlinkSNR η k i) :
    ∫ ω, ‖sys.ν k i ω‖ ^ 2 ∂μ ≤ (∫ ω, ‖sys.globalIterate η k ω‖ ^ 2 ∂μ) / γ_D := by
  rw [downlinkSNR_eq_ofScale] at hsnr
  simpa using sys.downlink_noise_var_le_of_downlinkSNROfScale_ge hν_pos hγ_D hsnr

/-- Lower bound on `sys.downlinkSNROfScale η c k i` in terms of the configured variance upper bound
`sys.N_sq k i` whenever `0 < ∫ ω, ‖sys.ν k i ω‖ ^ 2 ∂μ`. -/
theorem downlinkSNROfScale_ge_of_var_bound (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) {k : ℕ} {i : Fin sys.n}
    (hν_pos : 0 < ∫ ω, ‖sys.ν k i ω‖ ^ 2 ∂μ) :
    (∫ ω, ‖sys.globalIterateOfScale η c k ω‖ ^ 2 ∂μ) / sys.N_sq k i ≤
      sys.downlinkSNROfScale η c k i := by
  rw [downlinkSNROfScale_apply]
  exact div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _) hν_pos (sys.hν_var k i)

/-- Uplink signal-to-noise ratio `E[‖w_{k,0}^{(i)} - w_{k,E}^{(i)}‖²] / E[‖e_k^{(i)}‖²]` for client
`i` in round `k` under uplink scale `c`. -/
noncomputable def uplinkSNROfScale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) (i : Fin sys.n) : ℝ :=
  (∫ ω, ‖sys.localIterateOfScale η c k 0 i ω - sys.localIterateOfScale η c k sys.E i ω‖ ^ 2 ∂μ) /
    (∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ)

/-- Definitional expansion of `NoisyFedAvgSystem.uplinkSNROfScale`. -/
theorem uplinkSNROfScale_def (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) (i : Fin sys.n) :
    sys.uplinkSNROfScale η c k i =
      (∫ ω, ‖sys.localIterateOfScale η c k 0 i ω -
          sys.localIterateOfScale η c k sys.E i ω‖ ^ 2 ∂μ) /
        (∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ) := by rfl

/-- Evaluation of `NoisyFedAvgSystem.uplinkSNROfScale`. -/
@[simp, grind =]
theorem uplinkSNROfScale_apply (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) (i : Fin sys.n) :
    sys.uplinkSNROfScale η c k i =
      (∫ ω, ‖sys.localIterateOfScale η c k 0 i ω -
          sys.localIterateOfScale η c k sys.E i ω‖ ^ 2 ∂μ) /
        (∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ) := by rfl

/-- Non-negativity of `sys.uplinkSNROfScale η c k i`. -/
theorem uplinkSNROfScale_nonneg (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) (i : Fin sys.n) :
    0 ≤ sys.uplinkSNROfScale η c k i :=
  div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Uplink signal-to-noise ratio `E[‖w_{k,0}^{(i)} - w_{k,E}^{(i)}‖²] / E[‖e_k^{(i)}‖²]` for client
`i` in round `k` along the unscaled trajectory (`c = 1`). -/
noncomputable def uplinkSNR (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η : ℝ) (k : ℕ) (i : Fin sys.n) : ℝ :=
  (∫ ω, ‖sys.localIterateOfScale η 1 k 0 i ω - sys.localIterateOfScale η 1 k sys.E i ω‖ ^ 2 ∂μ) /
    (∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ)

/-- Definitional expansion of `NoisyFedAvgSystem.uplinkSNR`. -/
theorem uplinkSNR_def (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η : ℝ) (k : ℕ) (i : Fin sys.n) :
    sys.uplinkSNR η k i =
      (∫ ω, ‖sys.localIterateOfScale η 1 k 0 i ω -
          sys.localIterateOfScale η 1 k sys.E i ω‖ ^ 2 ∂μ) /
        (∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ) := by rfl

/-- Evaluation of `NoisyFedAvgSystem.uplinkSNR`. -/
@[simp, grind =]
theorem uplinkSNR_apply (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η : ℝ) (k : ℕ) (i : Fin sys.n) :
    sys.uplinkSNR η k i =
      (∫ ω, ‖sys.localIterateOfScale η 1 k 0 i ω -
          sys.localIterateOfScale η 1 k sys.E i ω‖ ^ 2 ∂μ) /
        (∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ) := by rfl

/-- Identification of `sys.uplinkSNR η` with `sys.uplinkSNROfScale η 1`. -/
theorem uplinkSNR_eq_ofScale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η : ℝ) (k : ℕ) (i : Fin sys.n) :
    sys.uplinkSNR η k i = sys.uplinkSNROfScale η 1 k i := by
  simp

/-- Non-negativity of `sys.uplinkSNR η k i`. -/
theorem uplinkSNR_nonneg (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η : ℝ) (k : ℕ) (i : Fin sys.n) :
    0 ≤ sys.uplinkSNR η k i := by
  rw [uplinkSNR_eq_ofScale]
  exact sys.uplinkSNROfScale_nonneg η 1 k i

/-- Guarded uplink noise variance bound from a positive SNR threshold: when
`0 < ∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ`, `0 < γ_U`, and `γ_U ≤ sys.uplinkSNROfScale η c k i`, the uplink
noise second moment is at most `E[‖w_{k,0}^{(i)} - w_{k,E}^{(i)}‖²] / γ_U`. -/
theorem uplink_noise_var_le_of_uplinkSNROfScale_ge (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η c : ℝ} {k : ℕ} {i : Fin sys.n} {γ_U : ℝ}
    (he_pos : 0 < ∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ) (hγ_U : 0 < γ_U)
    (hsnr : γ_U ≤ sys.uplinkSNROfScale η c k i) :
    ∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ ≤
      (∫ ω, ‖sys.localIterateOfScale η c k 0 i ω -
          sys.localIterateOfScale η c k sys.E i ω‖ ^ 2 ∂μ) / γ_U := by
  rw [uplinkSNROfScale_apply, le_div_iff₀ he_pos] at hsnr
  rwa [le_div_iff₀ hγ_U, mul_comm]

/-- Guarded uplink noise variance bound along `c = 1` from a positive SNR threshold. -/
theorem uplink_noise_var_le_of_uplinkSNR_ge (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η : ℝ} {k : ℕ} {i : Fin sys.n} {γ_U : ℝ}
    (he_pos : 0 < ∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ) (hγ_U : 0 < γ_U)
    (hsnr : γ_U ≤ sys.uplinkSNR η k i) :
    ∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ ≤
      (∫ ω, ‖sys.localIterateOfScale η 1 k 0 i ω -
          sys.localIterateOfScale η 1 k sys.E i ω‖ ^ 2 ∂μ) / γ_U := by
  rw [uplinkSNR_eq_ofScale] at hsnr
  exact sys.uplink_noise_var_le_of_uplinkSNROfScale_ge he_pos hγ_U hsnr

/-- Lower bound on `sys.uplinkSNROfScale η c k i` in terms of `sys.U_sq k i` whenever
`0 < ∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ`. -/
theorem uplinkSNROfScale_ge_of_var_bound (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) {k : ℕ} {i : Fin sys.n}
    (he_pos : 0 < ∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ) :
    (∫ ω, ‖sys.localIterateOfScale η c k 0 i ω -
        sys.localIterateOfScale η c k sys.E i ω‖ ^ 2 ∂μ) / sys.U_sq k i ≤
      sys.uplinkSNROfScale η c k i := by
  rw [uplinkSNROfScale_apply]
  exact div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _) he_pos (sys.he_var k i)

end NoisyFedAvgSystem

/-! ### Uniform noise-variance bounds and asymptotic `IsBigO` rates -/

section UniformVarianceAndAsymptotics

variable {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma sampling_heterogeneity_factor_le_one {n r : ℕ}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
  have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr_le : (r : ℝ) ≤ n := by exact_mod_cast hrn
  rw [div_le_one (by nlinarith)]
  nlinarith

private lemma inv_gamma_mul_sqrt_div_le_half {γ : ℝ} (hγ : 4 < γ) {r K : ℕ}
    (hK : 1 ≤ K) (hK_min : fedAvgMinRounds γ r ≤ (K : ℝ)) :
    γ⁻¹ * Real.sqrt ((r : ℝ) / (K : ℝ)) ≤ 1 / 2 := by
  have h := fedAvgStepSize_mul_L_mul_E_le_half (L := 1) (E := 1) hγ zero_lt_one le_rfl hK hK_min
  have hid := fedAvgStepSize_mul_L_mul_E (γ := γ) (L := 1) (E := 1)
    (by linarith) one_ne_zero one_ne_zero r K
  simp only [Nat.cast_one] at h hid
  rwa [hid] at h

private lemma downlink_prefactor_le_284_div_3 {γ : ℝ} (hγ : 4 < γ)
    {E n r K : ℕ} (hE : 1 ≤ E) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (hK : 1 ≤ K) (hK_min : fedAvgMinRounds γ r ≤ (K : ℝ)) :
    (4 / (E : ℝ)) *
      (1 + 4 * (E : ℝ) +
        (2 / (γ * (E : ℝ))) * Real.sqrt ((r : ℝ) / (K : ℝ)) *
          (1 + 2 * (E : ℝ) ^ 2 *
            ((3 / (γ * (E : ℝ) ^ 2)) * Real.sqrt ((r : ℝ) / (K : ℝ)) +
              2 * (2 + (3 / (γ ^ 2 * (E : ℝ) ^ 2)) * ((r : ℝ) / (K : ℝ))) *
                ((2 / (3 * γ)) * Real.sqrt ((r : ℝ) / (K : ℝ)) +
                  ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)))))) ≤
      (284 / 3 : ℝ) := by
  have hγ_pos : 0 < γ := by linarith
  have hE_ge : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hE_pos : (0 : ℝ) < E := by linarith
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let x := γ⁻¹ * Real.sqrt ((r : ℝ) / (K : ℝ))
  let y := x / (E : ℝ)
  let p := ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1))
  have hx_nn : 0 ≤ x := by positivity
  have hx_le : x ≤ 1 / 2 := inv_gamma_mul_sqrt_div_le_half hγ hK hK_min
  have hy_nn : 0 ≤ y := div_nonneg hx_nn hE_pos.le
  have hy_le : y ≤ 1 / 2 := by
    dsimp only [y]
    calc x / (E : ℝ) ≤ x / 1 := div_le_div_of_nonneg_left hx_nn zero_lt_one hE_ge
      _ ≤ 1 / 2 := by linarith
  have hp_nn : 0 ≤ p := by
    dsimp only [p]
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hr_le : (r : ℝ) ≤ n := by exact_mod_cast hrn
    exact div_nonneg (by linarith) (by nlinarith)
  have hp_le : p ≤ 1 := sampling_heterogeneity_factor_le_one hn hr1 hrn
  have halg : (4 / (E : ℝ)) *
        (1 + 4 * (E : ℝ) +
          (2 / (γ * (E : ℝ))) * Real.sqrt ((r : ℝ) / (K : ℝ)) *
            (1 + 2 * (E : ℝ) ^ 2 *
              ((3 / (γ * (E : ℝ) ^ 2)) * Real.sqrt ((r : ℝ) / (K : ℝ)) +
                2 * (2 + (3 / (γ ^ 2 * (E : ℝ) ^ 2)) * ((r : ℝ) / (K : ℝ))) *
                  ((2 / (3 * γ)) * Real.sqrt ((r : ℝ) / (K : ℝ)) + p)))) =
      4 * ((1 + 2 * y) / (E : ℝ)) +
        16 * (1 + 3 * y ^ 2 + 2 * x * (2 + 3 * y ^ 2) * ((2 / 3 : ℝ) * x + p)) := by
    dsimp only [x, y]
    set s := Real.sqrt ((r : ℝ) / (K : ℝ))
    have hs2 : s ^ 2 = (r : ℝ) / (K : ℝ) :=
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg r) hK_pos.le)
    rw [← hs2]
    field_simp [hγ_pos.ne', hE_pos.ne']
    ring
  have h1 : (1 + 2 * y) / (E : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hE_pos]
    linarith
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith
  have hxp : (2 / 3 : ℝ) * x + p ≤ 4 / 3 := by linarith
  have hprod1 : (2 + 3 * y ^ 2) * ((2 / 3 : ℝ) * x + p) ≤ 11 / 3 := by
    calc (2 + 3 * y ^ 2) * ((2 / 3 : ℝ) * x + p)
        ≤ (11 / 4 : ℝ) * (4 / 3 : ℝ) :=
          mul_le_mul (by linarith) hxp (by positivity) (by norm_num)
      _ = 11 / 3 := by norm_num
  have hprod2 : 2 * x * (2 + 3 * y ^ 2) * ((2 / 3 : ℝ) * x + p) ≤ 11 / 3 := by
    calc 2 * x * (2 + 3 * y ^ 2) * ((2 / 3 : ℝ) * x + p)
        = (2 * x) * ((2 + 3 * y ^ 2) * ((2 / 3 : ℝ) * x + p)) := by ring
      _ ≤ 1 * (11 / 3 : ℝ) :=
          mul_le_mul (by linarith) hprod1 (by positivity) zero_le_one
      _ = 11 / 3 := one_mul _
  change (4 / (E : ℝ)) *
      (1 + 4 * (E : ℝ) +
        (2 / (γ * (E : ℝ))) * Real.sqrt ((r : ℝ) / (K : ℝ)) *
          (1 + 2 * (E : ℝ) ^ 2 *
            ((3 / (γ * (E : ℝ) ^ 2)) * Real.sqrt ((r : ℝ) / (K : ℝ)) +
              2 * (2 + (3 / (γ ^ 2 * (E : ℝ) ^ 2)) * ((r : ℝ) / (K : ℝ))) *
                ((2 / (3 * γ)) * Real.sqrt ((r : ℝ) / (K : ℝ)) + p)))) ≤
      (284 / 3 : ℝ)
  rw [halg]
  linarith

/-- Non-asymptotic ergodic convergence bound for `Noisy-FedAvg` (`c = η`) in terms of the
round-averaged uplink variance `K⁻¹ * ∑ k < K, sys.uplinkRoundVar k` and round-averaged downlink
variance `K⁻¹ * ∑ k < K, sys.downlinkRoundVar k`, with uniform `(284 / 3) * L ^ 2` downlink
constant. -/
theorem noisyFedAvg_avg_variance_bound (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {γ : ℝ} (hγ : 4 < γ) {K : ℕ} (hK : 1 ≤ K)
    (hK_min : fedAvgMinRounds γ sys.r ≤ (K : ℝ)) :
    ∑ k ∈ Finset.range K,
        fedAvgRoundWeight
            (zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) K k *
          ∫ ω, ‖sys.grad (sys.globalIterateOfScale
              (fedAvgStepSize γ sys.L sys.E sys.r K)
              (fedAvgStepSize γ sys.L sys.E sys.r K) k ω)‖ ^ 2 ∂μ ≤
      8 * γ * sys.L * sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) +
        (4 / (γ * (sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
          ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.uplinkRoundVar k) +
        (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
          ((1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            1 / (sys.r : ℝ) +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (284 / 3 : ℝ) * sys.L ^ 2 *
          ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.downlinkRoundVar k) := by
  have hconv := noisyFedAvg_convergence sys hγ hK hK_min
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hE_ne : (sys.E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := sys.hE; omega)
  have hγ_ne : γ ≠ 0 := by linarith
  have hr_pos : (0 : ℝ) < sys.r := Nat.cast_pos.mpr sys.hr1
  have hsqrt_pos : 0 < Real.sqrt ((sys.r : ℝ) * (K : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hr_pos hK_pos)
  have hU_eq : (4 / (γ * (sys.E : ℝ) ^ 2 * (K : ℝ) * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
        ∑ k ∈ Finset.range K, sys.uplinkRoundVar k =
      (4 / (γ * (sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
        ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.uplinkRoundVar k) := by
    field_simp [hγ_ne, hE_ne, hK_pos.ne', hsqrt_pos.ne']
  have hN_nn : 0 ≤ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.downlinkRoundVar k :=
    mul_nonneg (inv_nonneg.mpr hK_pos.le)
      (Finset.sum_nonneg fun k _ ↦ sys.downlinkRoundVar_nonneg k)
  have hpre := downlink_prefactor_le_284_div_3 hγ sys.hE sys.hn sys.hr1 sys.hrn hK hK_min
  have hN_le : (4 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ))) *
        (1 + 4 * (sys.E : ℝ) +
          (2 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
            (1 + 2 * (sys.E : ℝ) ^ 2 *
              ((3 / (γ * (sys.E : ℝ) ^ 2)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                2 * (2 + (3 / (γ ^ 2 * (sys.E : ℝ) ^ 2)) * ((sys.r : ℝ) / (K : ℝ))) *
                  ((2 / (3 * γ)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                    ((sys.n : ℝ) - (sys.r : ℝ)) /
                      ((sys.r : ℝ) * ((sys.n : ℝ) - 1)))))) *
        ∑ k ∈ Finset.range K, sys.downlinkRoundVar k ≤
      (284 / 3 : ℝ) * sys.L ^ 2 *
        ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.downlinkRoundVar k) := by
    set B := 1 + 4 * (sys.E : ℝ) +
      (2 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
        (1 + 2 * (sys.E : ℝ) ^ 2 *
          ((3 / (γ * (sys.E : ℝ) ^ 2)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
            2 * (2 + (3 / (γ ^ 2 * (sys.E : ℝ) ^ 2)) * ((sys.r : ℝ) / (K : ℝ))) *
              ((2 / (3 * γ)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)))))
    calc (4 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ))) * B *
            ∑ k ∈ Finset.range K, sys.downlinkRoundVar k
        = ((4 / (sys.E : ℝ)) * B) * sys.L ^ 2 *
            ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.downlinkRoundVar k) := by
          field_simp [hE_ne, hK_pos.ne']
      _ ≤ (284 / 3 : ℝ) * sys.L ^ 2 *
            ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.downlinkRoundVar k) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpre (sq_nonneg sys.L)) hN_nn
  linarith

/-- Non-asymptotic ergodic convergence bound for `Noisy-FedAvg` (`c = η`) under uniform per-round
uplink variance `sys.uplinkRoundVar k ≤ e_max ^ 2` and downlink variance
`sys.downlinkRoundVar k ≤ ν_max ^ 2`. -/
theorem noisyFedAvg_uniform_variance_bound (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {γ e_max ν_max : ℝ} (hγ : 4 < γ)
    {K : ℕ} (hK : 1 ≤ K) (hK_min : fedAvgMinRounds γ sys.r ≤ (K : ℝ))
    (hU : ∀ k < K, sys.uplinkRoundVar k ≤ e_max ^ 2)
    (hN : ∀ k < K, sys.downlinkRoundVar k ≤ ν_max ^ 2) :
    ∑ k ∈ Finset.range K,
        fedAvgRoundWeight
            (zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) K k *
          ∫ ω, ‖sys.grad (sys.globalIterateOfScale
              (fedAvgStepSize γ sys.L sys.E sys.r K)
              (fedAvgStepSize γ sys.L sys.E sys.r K) k ω)‖ ^ 2 ∂μ ≤
      8 * γ * sys.L * sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) +
        (4 / (γ * (sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) * e_max ^ 2 +
        (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
          ((1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            1 / (sys.r : ℝ) +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (284 / 3 : ℝ) * sys.L ^ 2 * ν_max ^ 2 := by
  have havg := noisyFedAvg_avg_variance_bound sys hγ hK hK_min
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hγ_pos : 0 < γ := by linarith
  have hU_avg : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.uplinkRoundVar k ≤ e_max ^ 2 := by
    have hs := Finset.sum_le_sum fun k hk ↦ hU k (Finset.mem_range.mp hk)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    calc (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.uplinkRoundVar k
        ≤ (K : ℝ)⁻¹ * ((K : ℝ) * e_max ^ 2) :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hK_pos.le)
      _ = e_max ^ 2 := inv_mul_cancel_left₀ hK_pos.ne' _
  have hN_avg : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.downlinkRoundVar k ≤ ν_max ^ 2 := by
    have hs := Finset.sum_le_sum fun k hk ↦ hN k (Finset.mem_range.mp hk)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    calc (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.downlinkRoundVar k
        ≤ (K : ℝ)⁻¹ * ((K : ℝ) * ν_max ^ 2) :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hK_pos.le)
      _ = ν_max ^ 2 := inv_mul_cancel_left₀ hK_pos.ne' _
  have hmU := mul_le_mul_of_nonneg_left hU_avg
    (by positivity : 0 ≤ 4 / (γ * (sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ))))
  have hmN := mul_le_mul_of_nonneg_left hN_avg
    (by positivity : 0 ≤ (284 / 3 : ℝ) * sys.L ^ 2)
  linarith

/-- Non-asymptotic ergodic convergence bound for unscaled uplink aggregation
(`sys.globalIterate`, `c = 1`) under uniform per-round noise bounds `e_max ^ 2` and `ν_max ^ 2`. -/
theorem noisyFedAvg_uniform_variance_bound_alg1 (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {γ e_max ν_max : ℝ} (hγ : 4 < γ) {K : ℕ} (hK : 1 ≤ K)
    (hK_min : fedAvgMinRounds γ sys.r ≤ (K : ℝ))
    (hU : ∀ k < K, sys.uplinkRoundVar k ≤ e_max ^ 2)
    (hN : ∀ k < K, sys.downlinkRoundVar k ≤ ν_max ^ 2) :
    ∑ k ∈ Finset.range K,
        fedAvgRoundWeight
            (zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) K k *
          ∫ ω, ‖sys.grad
              (sys.globalIterate (fedAvgStepSize γ sys.L sys.E sys.r K) k ω)‖ ^ 2 ∂μ ≤
      8 * γ * sys.L * sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) +
        (4 * γ * sys.L ^ 2 * Real.sqrt ((K : ℝ) / (sys.r : ℝ)) / (sys.r : ℝ)) * e_max ^ 2 +
        (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
          ((1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            1 / (sys.r : ℝ) +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (284 / 3 : ℝ) * sys.L ^ 2 * ν_max ^ 2 := by
  have hconv := noisyFedAvg_convergence_alg1 sys hγ hK hK_min
  have hγ_pos : 0 < γ := by linarith
  have hL_pos : 0 < sys.L := sys.hL
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hr_pos : (0 : ℝ) < sys.r := Nat.cast_pos.mpr sys.hr1
  have hE_ne : (sys.E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := sys.hE; omega)
  have hU_sum : ∑ k ∈ Finset.range K, sys.uplinkRoundVar k ≤ (K : ℝ) * e_max ^ 2 := by
    have hs := Finset.sum_le_sum fun k hk ↦ hU k (Finset.mem_range.mp hk)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hs
  have hN_sum : ∑ k ∈ Finset.range K, sys.downlinkRoundVar k ≤ (K : ℝ) * ν_max ^ 2 := by
    have hs := Finset.sum_le_sum fun k hk ↦ hN k (Finset.mem_range.mp hk)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hs
  have hU_le : (4 * γ * sys.L ^ 2 / ((sys.r : ℝ) * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
        ∑ k ∈ Finset.range K, sys.uplinkRoundVar k ≤
      (4 * γ * sys.L ^ 2 * Real.sqrt ((K : ℝ) / (sys.r : ℝ)) / (sys.r : ℝ)) * e_max ^ 2 := by
    have hsqrt_id : (K : ℝ) / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) =
        Real.sqrt ((K : ℝ) / (sys.r : ℝ)) := by
      have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
      have hsqrtr_pos : 0 < Real.sqrt (sys.r : ℝ) := Real.sqrt_pos.mpr hr_pos
      rw [Real.sqrt_mul hr_pos.le, Real.sqrt_div hK_pos.le]
      nth_rw 1 [← Real.mul_self_sqrt hK_pos.le]
      field_simp [hsqrtK_pos.ne', hsqrtr_pos.ne']
    calc (4 * γ * sys.L ^ 2 / ((sys.r : ℝ) * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
            ∑ k ∈ Finset.range K, sys.uplinkRoundVar k
        ≤ (4 * γ * sys.L ^ 2 / ((sys.r : ℝ) * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
            ((K : ℝ) * e_max ^ 2) :=
          mul_le_mul_of_nonneg_left hU_sum (by positivity)
      _ = (4 * γ * sys.L ^ 2 * ((K : ℝ) / Real.sqrt ((sys.r : ℝ) * (K : ℝ))) / (sys.r : ℝ)) *
            e_max ^ 2 := by ring
      _ = (4 * γ * sys.L ^ 2 * Real.sqrt ((K : ℝ) / (sys.r : ℝ)) / (sys.r : ℝ)) * e_max ^ 2 := by
          rw [hsqrt_id]
  have hpre := downlink_prefactor_le_284_div_3 hγ sys.hE sys.hn sys.hr1 sys.hrn hK hK_min
  set B := 1 + 4 * (sys.E : ℝ) +
    (2 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
      (1 + 2 * (sys.E : ℝ) ^ 2 *
        ((3 / (γ * (sys.E : ℝ) ^ 2)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
          2 * (2 + (3 / (γ ^ 2 * (sys.E : ℝ) ^ 2)) * ((sys.r : ℝ) / (K : ℝ))) *
            ((2 / (3 * γ)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
              ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)))))
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have hp_nn : 0 ≤ ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) := by
      have hn_ge : (2 : ℝ) ≤ sys.n := by exact_mod_cast sys.hn
      have hr_le : (sys.r : ℝ) ≤ sys.n := by exact_mod_cast sys.hrn
      exact div_nonneg (by linarith) (by nlinarith)
    positivity
  have hN_le : (4 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ))) * B *
        ∑ k ∈ Finset.range K, sys.downlinkRoundVar k ≤
      (284 / 3 : ℝ) * sys.L ^ 2 * ν_max ^ 2 := by
    calc (4 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ))) * B *
            ∑ k ∈ Finset.range K, sys.downlinkRoundVar k
        ≤ (4 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ))) * B * ((K : ℝ) * ν_max ^ 2) :=
          mul_le_mul_of_nonneg_left hN_sum (by positivity)
      _ = ((4 / (sys.E : ℝ)) * B) * sys.L ^ 2 * ν_max ^ 2 := by
          field_simp [hE_ne, hK_pos.ne']
      _ ≤ (284 / 3 : ℝ) * sys.L ^ 2 * ν_max ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpre (sq_nonneg sys.L)) (sq_nonneg ν_max)
  linarith

/-- Asymptotic `Asymptotics.IsBigO` convergence rate as `K → ∞` under uniformly bounded uplink and
downlink noise variances, retaining the initialization term `sys.obj sys.w0 / √(r * K)`. -/
theorem noisyFedAvg_coro_isBigO_with_init (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {γ e_max ν_max : ℝ} (hγ : 4 < γ)
    (hU : ∀ k, sys.uplinkRoundVar k ≤ e_max ^ 2)
    (hN : ∀ k, sys.downlinkRoundVar k ≤ ν_max ^ 2) :
    Asymptotics.IsBigO Filter.atTop
      (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        fedAvgRoundWeight
            (zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) K k *
          ∫ ω, ‖sys.grad (sys.globalIterateOfScale
              (fedAvgStepSize γ sys.L sys.E sys.r K)
              (fedAvgStepSize γ sys.L sys.E sys.r K) k ω)‖ ^ 2 ∂μ)
      (fun K : ℕ ↦
        sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) +
          (sys.E : ℝ)⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) * sys.σ ^ 2 +
          ((sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))⁻¹ * e_max ^ 2 +
          ν_max ^ 2) := by
  have hγ_pos : 0 < γ := by linarith
  have hL_pos : 0 < sys.L := sys.hL
  have hn_pos : (0 : ℝ) < sys.n := Nat.cast_pos.mpr sys.hn_pos_nat
  have hr_ge1 : (1 : ℝ) ≤ sys.r := by exact_mod_cast sys.hr1
  let C_II : ℝ := (1 / (2 * (sys.n : ℝ))) *
      (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) + 2
  let M : ℝ := max (max (8 * γ * sys.L) (4 / γ)) (max (4 / γ * C_II) ((284 / 3 : ℝ) * sys.L ^ 2))
  refine Asymptotics.IsBigO.of_bound M ?_
  let K₀ : ℕ := max 1 ⌈fedAvgMinRounds γ sys.r⌉₊
  filter_upwards [Filter.eventually_ge_atTop K₀] with K hK₀
  have hK : 1 ≤ K := (le_max_left 1 _).trans hK₀
  have hK_min : fedAvgMinRounds γ sys.r ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hK₀)
  have hζ_nn : 0 ≤ zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r :=
    (zetaParam_fedAvgStepSize_pos hγ_pos hL_pos sys.hE sys.hn sys.hr1 sys.hrn hK).le
  have hlhs_nn : 0 ≤ ∑ k ∈ Finset.range K,
      fedAvgRoundWeight
          (zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) K k *
        ∫ ω, ‖sys.grad (sys.globalIterateOfScale
            (fedAvgStepSize γ sys.L sys.E sys.r K)
            (fedAvgStepSize γ sys.L sys.E sys.r K) k ω)‖ ^ 2 ∂μ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (fedAvgRoundWeight_nonneg hζ_nn K k)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hg0_nn : 0 ≤ sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) :=
    div_nonneg (sys.obj_nonneg sys.w0) (Real.sqrt_nonneg _)
  have hg1_nn : 0 ≤ (sys.E : ℝ)⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) * sys.σ ^ 2 := by
    positivity
  have hg2_nn : 0 ≤ ((sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))⁻¹ * e_max ^ 2 := by
    positivity
  have hg3_nn : 0 ≤ ν_max ^ 2 := sq_nonneg ν_max
  have hbd := noisyFedAvg_uniform_variance_bound sys hγ hK hK_min
    (fun k _ ↦ hU k) (fun k _ ↦ hN k)
  have hx_le := inv_gamma_mul_sqrt_div_le_half hγ hK hK_min
  have hp_le := sampling_heterogeneity_factor_le_one sys.hn sys.hr1 sys.hrn
  have hinv_r : 1 / (sys.r : ℝ) ≤ 1 := div_le_one_of_le₀ hr_ge1 (by positivity)
  have hinner_le : (1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
        (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
      1 / (sys.r : ℝ) +
      ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) ≤ C_II := by
    have h1 : (1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) ≤
        1 / (2 * (sys.n : ℝ)) := by
      have heq : (1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) =
          (γ⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ))) / (sys.n : ℝ) := by ring
      rw [heq]
      calc (γ⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ))) / (sys.n : ℝ)
          ≤ (1 / 2 : ℝ) / (sys.n : ℝ) := div_le_div_of_nonneg_right hx_le hn_pos.le
        _ = 1 / (2 * (sys.n : ℝ)) := by ring
    have hm := mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ 1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ))
    dsimp only [C_II]
    linarith
  have htII_le : (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
        ((1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
            (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
          1 / (sys.r : ℝ) +
          ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 ≤
      (4 / γ * C_II) * ((sys.E : ℝ)⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) * sys.σ ^ 2) := by
    calc (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
            ((1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
                (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
              1 / (sys.r : ℝ) +
              ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2
        ≤ (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) * C_II * sys.σ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinner_le (by positivity)) (sq_nonneg sys.σ)
      _ = (4 / γ * C_II) *
            ((sys.E : ℝ)⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) * sys.σ ^ 2) := by
          rw [div_mul_eq_div_div, div_eq_mul_inv (4 / γ)]
          ring
  have hM0 : 8 * γ * sys.L ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM1 : 4 / γ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM2 : 4 / γ * C_II ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : (284 / 3 : ℝ) * sys.L ^ 2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have ht0_M : 8 * γ * sys.L * sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) ≤
      M * (sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ))) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hM0 hg0_nn
  have htI_M : (4 / (γ * (sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) * e_max ^ 2 ≤
      M * (((sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))⁻¹ * e_max ^ 2) := by
    have heq : (4 / (γ * (sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) * e_max ^ 2 =
        (4 / γ) * (((sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))⁻¹ * e_max ^ 2) := by
      rw [div_mul_eq_div_div, div_mul_eq_div_div, div_div, div_eq_mul_inv 4]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hM1 hg2_nn
  have htII_M := htII_le.trans (mul_le_mul_of_nonneg_right hM2 hg1_nn)
  have htIII_M : (284 / 3 : ℝ) * sys.L ^ 2 * ν_max ^ 2 ≤ M * ν_max ^ 2 :=
    mul_le_mul_of_nonneg_right hM3 hg3_nn
  rw [Real.norm_of_nonneg hlhs_nn,
    Real.norm_of_nonneg (by positivity)]
  linarith

/-- Asymptotic `Asymptotics.IsBigO` convergence rate matching
`O((1 / E) * √(r / K) * σ ^ 2 + (1 / (E ^ 2 * √(r * K))) * e_max ^ 2 + ν_max ^ 2)` whenever
`0 < sys.σ ∨ sys.obj sys.w0 = 0`. -/
theorem noisyFedAvg_coro_isBigO (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {γ e_max ν_max : ℝ} (hγ : 4 < γ)
    (hinit : 0 < sys.σ ∨ sys.obj sys.w0 = 0)
    (hU : ∀ k, sys.uplinkRoundVar k ≤ e_max ^ 2)
    (hN : ∀ k, sys.downlinkRoundVar k ≤ ν_max ^ 2) :
    Asymptotics.IsBigO Filter.atTop
      (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        fedAvgRoundWeight
            (zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) K k *
          ∫ ω, ‖sys.grad (sys.globalIterateOfScale
              (fedAvgStepSize γ sys.L sys.E sys.r K)
              (fedAvgStepSize γ sys.L sys.E sys.r K) k ω)‖ ^ 2 ∂μ)
      (fun K : ℕ ↦
        (sys.E : ℝ)⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) * sys.σ ^ 2 +
          ((sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))⁻¹ * e_max ^ 2 +
          ν_max ^ 2) := by
  refine (noisyFedAvg_coro_isBigO_with_init sys hγ hU hN).trans ?_
  let C₀ : ℝ := if 0 < sys.σ then sys.obj sys.w0 * (sys.E : ℝ) / ((sys.r : ℝ) * sys.σ ^ 2) else 0
  refine Asymptotics.IsBigO.of_bound (C₀ + 1) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with K hK
  have hr_pos : (0 : ℝ) < sys.r := Nat.cast_pos.mpr sys.hr1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hE_pos : (0 : ℝ) < sys.E := Nat.cast_pos.mpr sys.hE
  have hg0_nn : 0 ≤ sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) :=
    div_nonneg (sys.obj_nonneg sys.w0) (Real.sqrt_nonneg _)
  have hg_rest_nn : 0 ≤ (sys.E : ℝ)⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) * sys.σ ^ 2 +
      ((sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))⁻¹ * e_max ^ 2 + ν_max ^ 2 := by
    positivity
  have hC0_nn : 0 ≤ C₀ := by
    dsimp only [C₀]
    split_ifs with hσ
    · exact div_nonneg (mul_nonneg (sys.obj_nonneg sys.w0) hE_pos.le) (by positivity)
    · exact le_rfl
  have hinit_le : sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) ≤
      C₀ * ((sys.E : ℝ)⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) * sys.σ ^ 2) := by
    rcases hinit with hσ_pos | hw0
    · dsimp only [C₀]
      simp only [hσ_pos, ↓reduceIte]
      have hsqrtr_pos : 0 < Real.sqrt (sys.r : ℝ) := Real.sqrt_pos.mpr hr_pos
      have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
      rw [Real.sqrt_mul hr_pos.le, Real.sqrt_div hr_pos.le]
      apply le_of_eq
      field_simp [hE_pos.ne', hσ_pos.ne', hr_pos.ne', hsqrtr_pos.ne', hsqrtK_pos.ne']
      rw [Real.sq_sqrt hr_pos.le]
    · rw [hw0, zero_div]
      positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hg_rest_nn]
  have he_nn : 0 ≤ ((sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))⁻¹ * e_max ^ 2 := by
    positivity
  have hrest : C₀ * ((sys.E : ℝ)⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) * sys.σ ^ 2) ≤
      C₀ * ((sys.E : ℝ)⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) * sys.σ ^ 2 +
        ((sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))⁻¹ * e_max ^ 2 + ν_max ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ν_max]) hC0_nn
  linarith

end UniformVarianceAndAsymptotics

/-! ### Theory-guided SNR control schedules and higher-order `o(1 / √K)` noise decay -/

section SNRControlSchedules

variable {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Non-asymptotic ergodic convergence bound under higher-order SNR control: when round-averaged
uplink and downlink variances satisfy
`K⁻¹ * ∑ k < K, uplinkRoundVar k ≤ C_U * E ^ (1 - δ₁) * K ^ (-δ₂)` and
`K⁻¹ * ∑ k < K, downlinkRoundVar k ≤ C_N / (E ^ (1 + δ₁) * K ^ (1 / 2 + δ₂))`, the combined
channel-noise error is `O(1 / (E ^ (1 + δ₁) * K ^ (1 / 2 + δ₂)))`. -/
theorem noisyFedAvg_snr_higher_order_rate (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {γ C_U C_N δ₁ δ₂ : ℝ} (hγ : 4 < γ)
    {K : ℕ} (hK : 1 ≤ K) (hK_min : fedAvgMinRounds γ sys.r ≤ (K : ℝ))
    (hU_ctrl : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.uplinkRoundVar k ≤
      C_U * (sys.E : ℝ) ^ (1 - δ₁) * (K : ℝ) ^ (-δ₂))
    (hN_ctrl : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.downlinkRoundVar k ≤
      C_N / ((sys.E : ℝ) ^ (1 + δ₁) * (K : ℝ) ^ ((1 / 2 : ℝ) + δ₂))) :
    ∑ k ∈ Finset.range K,
        fedAvgRoundWeight
            (zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) K k *
          ∫ ω, ‖sys.grad (sys.globalIterateOfScale
              (fedAvgStepSize γ sys.L sys.E sys.r K)
              (fedAvgStepSize γ sys.L sys.E sys.r K) k ω)‖ ^ 2 ∂μ ≤
      8 * γ * sys.L * sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) +
        (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
          ((1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            1 / (sys.r : ℝ) +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (4 * C_U / (γ * Real.sqrt (sys.r : ℝ)) + (284 / 3 : ℝ) * sys.L ^ 2 * C_N) /
          ((sys.E : ℝ) ^ (1 + δ₁) * (K : ℝ) ^ ((1 / 2 : ℝ) + δ₂)) := by
  have havg := noisyFedAvg_avg_variance_bound sys hγ hK hK_min
  have hγ_pos : 0 < γ := by linarith
  have hE_pos : (0 : ℝ) < sys.E := Nat.cast_pos.mpr sys.hE
  have hr_pos : (0 : ℝ) < sys.r := Nat.cast_pos.mpr sys.hr1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hE_pow : (sys.E : ℝ) ^ (1 - δ₁) / (sys.E : ℝ) ^ 2 = ((sys.E : ℝ) ^ (1 + δ₁))⁻¹ := by
    have h2 : ((sys.E : ℝ) ^ 2)⁻¹ = (sys.E : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hE_pos.le, Real.rpow_two]
    rw [div_eq_mul_inv, h2, ← Real.rpow_add hE_pos, ← Real.rpow_neg hE_pos.le]
    congr 1; ring
  have hK_pow : (K : ℝ) ^ (-δ₂) / Real.sqrt (K : ℝ) = ((K : ℝ) ^ ((1 / 2 : ℝ) + δ₂))⁻¹ := by
    have hs : (Real.sqrt (K : ℝ))⁻¹ = (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hK_pos.le]
    rw [div_eq_mul_inv, hs, ← Real.rpow_add hK_pos, ← Real.rpow_neg hK_pos.le]
    congr 1; ring
  have htU : (4 / (γ * (sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
        ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.uplinkRoundVar k) ≤
      (4 * C_U / (γ * Real.sqrt (sys.r : ℝ))) /
        ((sys.E : ℝ) ^ (1 + δ₁) * (K : ℝ) ^ ((1 / 2 : ℝ) + δ₂)) := by
    calc (4 / (γ * (sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
            ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.uplinkRoundVar k)
        ≤ (4 / (γ * (sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
            (C_U * (sys.E : ℝ) ^ (1 - δ₁) * (K : ℝ) ^ (-δ₂)) :=
          mul_le_mul_of_nonneg_left hU_ctrl (by positivity)
      _ = (4 * C_U / (γ * Real.sqrt (sys.r : ℝ))) *
            ((sys.E : ℝ) ^ (1 - δ₁) / (sys.E : ℝ) ^ 2) *
            ((K : ℝ) ^ (-δ₂) / Real.sqrt (K : ℝ)) := by
          rw [Real.sqrt_mul hr_pos.le]
          ring
      _ = (4 * C_U / (γ * Real.sqrt (sys.r : ℝ))) /
            ((sys.E : ℝ) ^ (1 + δ₁) * (K : ℝ) ^ ((1 / 2 : ℝ) + δ₂)) := by
          rw [hE_pow, hK_pow, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
  have htN : (284 / 3 : ℝ) * sys.L ^ 2 *
        ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.downlinkRoundVar k) ≤
      ((284 / 3 : ℝ) * sys.L ^ 2 * C_N) /
        ((sys.E : ℝ) ^ (1 + δ₁) * (K : ℝ) ^ ((1 / 2 : ℝ) + δ₂)) := by
    calc (284 / 3 : ℝ) * sys.L ^ 2 *
            ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.downlinkRoundVar k)
        ≤ (284 / 3 : ℝ) * sys.L ^ 2 *
            (C_N / ((sys.E : ℝ) ^ (1 + δ₁) * (K : ℝ) ^ ((1 / 2 : ℝ) + δ₂))) :=
          mul_le_mul_of_nonneg_left hN_ctrl (by positivity)
      _ = ((284 / 3 : ℝ) * sys.L ^ 2 * C_N) /
            ((sys.E : ℝ) ^ (1 + δ₁) * (K : ℝ) ^ ((1 / 2 : ℝ) + δ₂)) := by ring
  rw [add_div]
  linarith

/-- For `0 < E_val` and `0 < δ₂`, the controlled channel-noise rate
`C / (E_val ^ (1 + δ₁) * K ^ (1 / 2 + δ₂))` divided by `1 / √K` tends to `0` as `K → ∞`. -/
theorem noisyFedAvg_snr_noise_ratio_tendsto_zero {C E_val δ₁ δ₂ : ℝ}
    (hE : 0 < E_val) (hδ₂ : 0 < δ₂) :
    Tendsto
      (fun K : ℕ ↦
        (C / (E_val ^ (1 + δ₁) * (K : ℝ) ^ ((1 / 2 : ℝ) + δ₂))) / (Real.sqrt (K : ℝ))⁻¹)
      atTop (nhds 0) := by
  have hev : ∀ᶠ K : ℕ in atTop,
      (C / (E_val ^ (1 + δ₁) * (K : ℝ) ^ ((1 / 2 : ℝ) + δ₂))) / (Real.sqrt (K : ℝ))⁻¹ =
        (C / E_val ^ (1 + δ₁)) * (K : ℝ) ^ (-δ₂) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with K hK
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hE_pow_ne : E_val ^ (1 + δ₁) ≠ 0 := (Real.rpow_pos_of_pos hE _).ne'
    have hsqrt_ne : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
    have hsplit : (K : ℝ) ^ ((1 / 2 : ℝ) + δ₂) = Real.sqrt (K : ℝ) * (K : ℝ) ^ δ₂ := by
      rw [Real.rpow_add hK_pos, ← Real.sqrt_eq_rpow]
    rw [hsplit, Real.rpow_neg hK_pos.le]
    field_simp [hE_pow_ne, hsqrt_ne, (Real.rpow_pos_of_pos hK_pos δ₂).ne']
  rw [tendsto_congr' hev]
  simpa only [mul_zero, Function.comp_apply] using
    ((tendsto_rpow_neg_atTop hδ₂).comp tendsto_natCast_atTop_atTop).const_mul
      (C / E_val ^ (1 + δ₁))

private lemma sum_inv_sqrt_succ_le_two_sqrt (K : ℕ) :
    ∑ k ∈ Finset.range K, (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hs1_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hs0_nn : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
    have hdiff : (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤
        2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
      rw [inv_le_iff_one_le_mul₀ hs1_pos]
      have h1 : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
          Real.sq_sqrt (Nat.cast_nonneg k)]
      have h2 : Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
        linarith [Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)]
      have hsub_nn : 0 ≤ Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
      nlinarith
    linarith

/-- Non-asymptotic ergodic convergence bound under the online per-round SNR scaling schedule
`sys.uplinkRoundVar k ≤ C_U / √(k + 1)` and
`sys.downlinkRoundVar k ≤ C_N / (E ^ 2 * (k + 1))`, achieving `O(1 / (E ^ 2 * K))` uplink noise
error and `O((1 + log K) / (E ^ 2 * K))` downlink noise error. -/
theorem noisyFedAvg_snr_schedule_bound (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {γ C_U C_N : ℝ} (hγ : 4 < γ)
    {K : ℕ} (hK : 1 ≤ K) (hK_min : fedAvgMinRounds γ sys.r ≤ (K : ℝ))
    (hU_sched : ∀ k < K, sys.uplinkRoundVar k ≤ C_U / Real.sqrt ((k : ℝ) + 1))
    (hN_sched : ∀ k < K, sys.downlinkRoundVar k ≤ C_N / ((sys.E : ℝ) ^ 2 * ((k : ℝ) + 1))) :
    ∑ k ∈ Finset.range K,
        fedAvgRoundWeight
            (zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) K k *
          ∫ ω, ‖sys.grad (sys.globalIterateOfScale
              (fedAvgStepSize γ sys.L sys.E sys.r K)
              (fedAvgStepSize γ sys.L sys.E sys.r K) k ω)‖ ^ 2 ∂μ ≤
      8 * γ * sys.L * sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) +
        (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
          ((1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            1 / (sys.r : ℝ) +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (8 * C_U / (γ * Real.sqrt (sys.r : ℝ))) / ((sys.E : ℝ) ^ 2 * (K : ℝ)) +
        ((284 / 3 : ℝ) * sys.L ^ 2 * C_N) * (1 + Real.log (K : ℝ)) /
          ((sys.E : ℝ) ^ 2 * (K : ℝ)) := by
  have havg := noisyFedAvg_avg_variance_bound sys hγ hK hK_min
  have hγ_pos : 0 < γ := by linarith
  have hE_pos : (0 : ℝ) < sys.E := Nat.cast_pos.mpr sys.hE
  have hr_pos : (0 : ℝ) < sys.r := Nat.cast_pos.mpr sys.hr1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have hsqrtr_pos : 0 < Real.sqrt (sys.r : ℝ) := Real.sqrt_pos.mpr hr_pos
  have hCU : 0 ≤ C_U := by
    have h0 := (sys.uplinkRoundVar_nonneg 0).trans (hU_sched 0 hK)
    simpa using h0
  have hCN : 0 ≤ C_N := by
    have h0 := (sys.downlinkRoundVar_nonneg 0).trans (hN_sched 0 hK)
    rw [le_div_iff₀ (by positivity), zero_mul] at h0
    exact h0
  have hU_sum : ∑ k ∈ Finset.range K, sys.uplinkRoundVar k ≤ 2 * C_U * Real.sqrt (K : ℝ) := by
    calc ∑ k ∈ Finset.range K, sys.uplinkRoundVar k
        ≤ ∑ k ∈ Finset.range K, C_U * (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          simpa only [div_eq_mul_inv] using hU_sched k (Finset.mem_range.mp hk)
      _ = C_U * ∑ k ∈ Finset.range K, (Real.sqrt ((k : ℝ) + 1))⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_U * (2 * Real.sqrt (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_succ_le_two_sqrt K) hCU
      _ = 2 * C_U * Real.sqrt (K : ℝ) := by ring
  have hN_sum : ∑ k ∈ Finset.range K, sys.downlinkRoundVar k ≤
      (C_N / (sys.E : ℝ) ^ 2) * (1 + Real.log (K : ℝ)) := by
    calc ∑ k ∈ Finset.range K, sys.downlinkRoundVar k
        ≤ ∑ k ∈ Finset.range K, (C_N / (sys.E : ℝ) ^ 2) * ((k : ℝ) + 1)⁻¹ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have h := hN_sched k (Finset.mem_range.mp hk)
          rwa [← div_div, div_eq_mul_inv (C_N / _)] at h
      _ = (C_N / (sys.E : ℝ) ^ 2) * ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C_N / (sys.E : ℝ) ^ 2) * (1 + Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (ProbabilityTheory.sum_inv_succ_le_one_add_log hK)
            (div_nonneg hCN (sq_nonneg _))
  have htU : (4 / (γ * (sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
        ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.uplinkRoundVar k) ≤
      (8 * C_U / (γ * Real.sqrt (sys.r : ℝ))) / ((sys.E : ℝ) ^ 2 * (K : ℝ)) := by
    calc (4 / (γ * (sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
            ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.uplinkRoundVar k)
        ≤ (4 / (γ * (sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
            ((K : ℝ)⁻¹ * (2 * C_U * Real.sqrt (K : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hU_sum (inv_nonneg.mpr hK_pos.le)) (by positivity)
      _ = (8 * C_U / (γ * Real.sqrt (sys.r : ℝ))) / ((sys.E : ℝ) ^ 2 * (K : ℝ)) := by
          rw [Real.sqrt_mul hr_pos.le]
          field_simp [hγ_pos.ne', hE_pos.ne', hK_pos.ne', hsqrtK_pos.ne', hsqrtr_pos.ne']
          ring
  have htN : (284 / 3 : ℝ) * sys.L ^ 2 *
        ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.downlinkRoundVar k) ≤
      ((284 / 3 : ℝ) * sys.L ^ 2 * C_N) * (1 + Real.log (K : ℝ)) /
        ((sys.E : ℝ) ^ 2 * (K : ℝ)) := by
    calc (284 / 3 : ℝ) * sys.L ^ 2 *
            ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, sys.downlinkRoundVar k)
        ≤ (284 / 3 : ℝ) * sys.L ^ 2 *
            ((K : ℝ)⁻¹ * ((C_N / (sys.E : ℝ) ^ 2) * (1 + Real.log (K : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hN_sum (inv_nonneg.mpr hK_pos.le)) (by positivity)
      _ = ((284 / 3 : ℝ) * sys.L ^ 2 * C_N) * (1 + Real.log (K : ℝ)) /
            ((sys.E : ℝ) ^ 2 * (K : ℝ)) := by
          field_simp [hE_pos.ne', hK_pos.ne']
  linarith

private lemma tendsto_one_add_log_div_sqrt_atTop :
    Tendsto (fun K : ℕ ↦ (1 + Real.log (K : ℝ)) / Real.sqrt (K : ℝ)) atTop (nhds 0) := by
  have hsqrt_atTop : Tendsto (fun K : ℕ ↦ Real.sqrt (K : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h4_atTop : Tendsto (fun K : ℕ ↦ Real.sqrt (Real.sqrt (K : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hsqrt_atTop
  have hinv_sqrt : Tendsto (fun K : ℕ ↦ (Real.sqrt (K : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_atTop
  have hinv_4 : Tendsto (fun K : ℕ ↦ 4 * (Real.sqrt (Real.sqrt (K : ℝ)))⁻¹) atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp h4_atTop).const_mul 4
  have hup_lim : Tendsto
      (fun K : ℕ ↦ (Real.sqrt (K : ℝ))⁻¹ + 4 * (Real.sqrt (Real.sqrt (K : ℝ)))⁻¹)
      atTop (nhds 0) := by
    simpa only [add_zero] using hinv_sqrt.add hinv_4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with K hK
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    exact div_nonneg (add_nonneg zero_le_one (Real.log_nonneg hK1)) (Real.sqrt_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with K hK
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    let u := Real.sqrt (Real.sqrt (K : ℝ))
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hK_pos)
    have hu2 : u ^ 2 = Real.sqrt (K : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hu4 : u ^ 4 = (K : ℝ) := by
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (K : ℝ)) ^ 2 := by rw [hu2]
        _ = (K : ℝ) := Real.sq_sqrt hK_pos.le
    have hlog_le : Real.log (K : ℝ) ≤ 4 * u := by
      rw [← hu4, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos hu_pos]
    rw [add_div, one_div]
    refine add_le_add le_rfl ?_
    calc Real.log (K : ℝ) / Real.sqrt (K : ℝ)
        ≤ (4 * u) / u ^ 2 := by
          rw [← hu2]
          exact div_le_div_of_nonneg_right hlog_le (sq_nonneg u)
      _ = 4 * u⁻¹ := by
          field_simp [hu_pos.ne']

/-- Under the online per-round SNR scaling schedule (`U_k² ≤ C_U / √(k + 1)` and
`N_k² ≤ C_N / (E² (k + 1))`), the combined channel-noise error divided by `1 / √K` tends to `0`
as `K → ∞`. -/
theorem noisyFedAvg_snr_schedule_noise_tendsto_zero {A_U A_N E_val : ℝ} (hE : 0 < E_val) :
    Tendsto
      (fun K : ℕ ↦
        (A_U / (E_val ^ 2 * (K : ℝ)) + A_N * (1 + Real.log (K : ℝ)) / (E_val ^ 2 * (K : ℝ))) /
          (Real.sqrt (K : ℝ))⁻¹)
      atTop (nhds 0) := by
  have hev : ∀ᶠ K : ℕ in atTop,
      (A_U / (E_val ^ 2 * (K : ℝ)) + A_N * (1 + Real.log (K : ℝ)) / (E_val ^ 2 * (K : ℝ))) /
          (Real.sqrt (K : ℝ))⁻¹ =
        (A_U / E_val ^ 2) * (Real.sqrt (K : ℝ))⁻¹ +
          (A_N / E_val ^ 2) * ((1 + Real.log (K : ℝ)) / Real.sqrt (K : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with K hK
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
    field_simp [hE.ne', hK_pos.ne', hsqrt_pos.ne']
    rw [Real.sq_sqrt hK_pos.le]
    ring
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun K : ℕ ↦ (A_U / E_val ^ 2) * (Real.sqrt (K : ℝ))⁻¹) atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (A_U / E_val ^ 2)
  have h2 : Tendsto
      (fun K : ℕ ↦ (A_N / E_val ^ 2) * ((1 + Real.log (K : ℝ)) / Real.sqrt (K : ℝ)))
      atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_one_add_log_div_sqrt_atTop.const_mul (A_N / E_val ^ 2)
  simpa only [add_zero] using h1.add h2

/-- Asymptotic `Asymptotics.IsLittleO` formulation showing that the channel-noise error in
`noisyFedAvg_snr_schedule_bound` is strictly `o(1 / √K)` as `K → ∞`. -/
theorem noisyFedAvg_snr_schedule_noise_isLittleO {A_U A_N E_val : ℝ} (hE : 0 < E_val) :
    Asymptotics.IsLittleO Filter.atTop
      (fun K : ℕ ↦
        A_U / (E_val ^ 2 * (K : ℝ)) + A_N * (1 + Real.log (K : ℝ)) / (E_val ^ 2 * (K : ℝ)))
      (fun K : ℕ ↦ (Real.sqrt (K : ℝ))⁻¹) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact noisyFedAvg_snr_schedule_noise_tendsto_zero hE
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with K hK hzero
    exact absurd hzero (inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)).ne')

end SNRControlSchedules

end

end Papers.arxiv_2307_07406
