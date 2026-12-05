module

/- Source paper attribution (adapted work):
   Adapted from: Ashutosh Bijalwan and José J Muñoz,
   "On the numerical stability of discretised Optimal Control Problems",
   arXiv:2302.02464 (v1), https://arxiv.org/abs/2302.02464v1,
   DOI: 10.1007/978-3-031-50000-8_13. Copyright (c) 2023 Ashutosh Bijalwan
   and José J Muñoz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2302_02464.ImplicitEulerScheme
public import Papers.arxiv_2302_02464.InvertedPendulum
public import Papers.arxiv_2302_02464.MidpointScheme

/-!
# Scheme Comparison, Phase Boundaries, and Conservative Stability Scaling

Lean 4 formalization (under standard Lean axioms) of the comparative stability and oscillation
analysis between the mid-point (MP, `τ = 1 / 2`) and implicit Euler (iE, `τ = 0`) time
discretisations in Section 3.2 (lines 365–368), together with the quadratic conservative stability
scaling `α_{th} ~ O(Δt ^ 2)` in Section 4 (line 393) and Section 5 (line 410), of Ashutosh Bijalwan
and José J Muñoz, *On the numerical stability of discretised Optimal Control Problems*
(`arXiv:2302.02464v1`).

This module develops three main components:

1. **Threshold ordering, intermediate regime separation, `(α, Δt)` phase boundaries, and joint
   instability**:
   - Strict ordering `0 < mpAlphaThreshold m b dt < ieAlphaThreshold m b dt` for subcritical time
     steps `b * dt < m` (`Papers.arxiv_2302_02464.mpAlphaThreshold_pos_of_lt`,
     `Papers.arxiv_2302_02464.mpAlphaThreshold_lt_ieAlphaThreshold`) and three-regime
     eigenvalue sign classification across `(0, mpAlphaThreshold)`,
     `(mpAlphaThreshold, ieAlphaThreshold)`, and `(ieAlphaThreshold, ∞)`
     (`Papers.arxiv_2302_02464.mp_pos_and_ie_pos_of_gt_ieAlphaThreshold`,
     `Papers.arxiv_2302_02464.mp_pos_and_ie_neg_of_mem_Ioo`,
     `Papers.arxiv_2302_02464.mp_pos_and_ie_neg_iff_mem_Ioo`,
     `Papers.arxiv_2302_02464.mp_neg_and_ie_neg_of_lt_mpAlphaThreshold`), establishing that as `α`
     decreases, implicit Euler enters the oscillatory regime strictly before mid-point.
   - Closed-form critical step-size phase boundaries `mpCriticalStep` and `ieCriticalStep` in
     `(α, Δt)` coordinates (`Papers.arxiv_2302_02464.mpCriticalStep`,
     `Papers.arxiv_2302_02464.ieCriticalStep`), identities
     `mpCriticalStep = 2 / γ = 2 * ieCriticalStep` and `ieCriticalStep = 1 / γ`
     (`Papers.arxiv_2302_02464.mpCriticalStep_eq_two_div_gamma`,
     `Papers.arxiv_2302_02464.ieCriticalStep_eq_one_div_gamma`,
     `Papers.arxiv_2302_02464.mpCriticalStep_eq_two_mul_ieCriticalStep`), strict vertical
     separation `ieCriticalStep m b α < mpCriticalStep m b α`
     (`Papers.arxiv_2302_02464.ieCriticalStep_lt_mpCriticalStep`), mutual inversion with
     `mpAlphaThreshold` and `ieAlphaThreshold`
     (`Papers.arxiv_2302_02464.mpAlphaThreshold_mpCriticalStep`,
     `Papers.arxiv_2302_02464.mpCriticalStep_mpAlphaThreshold`,
     `Papers.arxiv_2302_02464.ieAlphaThreshold_ieCriticalStep`,
     `Papers.arxiv_2302_02464.ieCriticalStep_ieAlphaThreshold`), and unconditional step-size
     eigenvalue sign characterisations
     (`Papers.arxiv_2302_02464.mpEig_pos_iff_lt_mpCriticalStep`,
     `Papers.arxiv_2302_02464.ieEigSecond_pos_iff_lt_ieCriticalStep`).
   - Joint forward-marching spectral instability `1 < spectralRadius ℝ (mpMatrix m b α dt)` and
     `1 < spectralRadius ℝ (ieMatrix m b α dt)` whenever `propelledGamma m b α < 2 / dt` away from
     the iE blow-out locus
     (`Papers.arxiv_2302_02464.one_lt_both_spectralRadii_of_gamma_lt_two_div_dt`,
     `Papers.arxiv_2302_02464.one_lt_both_spectralRadii_of_gt_mpAlphaThreshold`), paired with
     symplectic vs non-symplectic structure contrast
     (`Papers.arxiv_2302_02464.symplectic_mpMatrix_and_not_ieMatrix`).
2. **Benchmark verification and joint three-regime witnesses**:
   - Exact mid-point benchmark threshold `mpAlphaThreshold 1 1 (1 / 10) = 1 / 399` and decimal
     error bounds matching the reported values `2.5 × 10⁻³` and `1.01 × 10⁻²`
     (`Papers.arxiv_2302_02464.mpAlphaThreshold_benchmark`,
     `Papers.arxiv_2302_02464.abs_mpAlphaThreshold_benchmark_sub`,
     `Papers.arxiv_2302_02464.abs_ieAlphaThreshold_benchmark_sub`).
   - Joint end-to-end witness `Papers.arxiv_2302_02464.benchmark_three_regimes_witness` on the
     linear benchmark `(m, b, a, v_o, v_t, T, dt) = (1, 1, 1, 0, 20, 10, 1 / 10)` verifying
     continuous HBVP solvability alongside non-oscillatory (`α = 1 / 50`),
     MP-positive/iE-oscillatory (`α = 1 / 200`), and jointly oscillatory (`α = 1 / 1000`) discrete
     spectra, complemented by
     `Papers.arxiv_2302_02464.benchmark_intermediate_regimes_comparison_witness` contrasting
     two-step mid-point monotone trajectories (`v 0 < v 1 < v 2`, `lam 0 < lam 1 < 0`) with
     step-by-step `ieModalSecond` sign alternation for implicit Euler at `α = 1 / 200`.
3. **Conservative stability scaling `α_{th} ~ O(Δt ^ 2)` and nonlinear pendulum benchmark bridge**:
   - Small-step limits `mpAlphaThreshold m b dt / dt ^ 2 → 1 / (4 * m ^ 2)` and
     `ieAlphaThreshold m b dt / dt ^ 2 → 1 / m ^ 2` as `dt → 0⁺`
     (`Papers.arxiv_2302_02464.tendsto_mpAlphaThreshold_div_sq`,
     `Papers.arxiv_2302_02464.tendsto_ieAlphaThreshold_div_sq`,
     `Papers.arxiv_2302_02464.tendsto_mpAlphaThreshold_div_ieAlphaThreshold`).
   - Sharp `=Θ[nhdsWithin 0 (Set.Ioi 0)]` and `=O[nhdsWithin 0 (Set.Ioi 0)]` quadratic scaling laws
     for both oscillation thresholds (`Papers.arxiv_2302_02464.isTheta_mpAlphaThreshold_sq`,
     `Papers.arxiv_2302_02464.isBigO_mpAlphaThreshold_sq`,
     `Papers.arxiv_2302_02464.isTheta_ieAlphaThreshold_sq`,
     `Papers.arxiv_2302_02464.isBigO_ieAlphaThreshold_sq`), dual `√α` critical step-size scaling
     as `α → 0⁺` (`Papers.arxiv_2302_02464.tendsto_mpCriticalStep_div_sqrt`,
     `Papers.arxiv_2302_02464.tendsto_ieCriticalStep_div_sqrt`,
     `Papers.arxiv_2302_02464.isTheta_mpCriticalStep_sqrt`,
     `Papers.arxiv_2302_02464.isTheta_ieCriticalStep_sqrt`), and the joint Section 4
     inverted-pendulum benchmark witnesses at `(1, 1, 1, 1, 2, 4, 1 / 5)` and
     `α ∈ {1 / 100, 1 / 1000, 1 / 10000}`
     (`Papers.arxiv_2302_02464.pendulum_benchmark_conservative_scaling_witness`,
     `Papers.arxiv_2302_02464.pendulum_benchmark_upright_jacobian_witness`).

## Main declarations

* `Papers.arxiv_2302_02464.mpAlphaThreshold_pos_of_lt`,
  `Papers.arxiv_2302_02464.mpAlphaThreshold_lt_ieAlphaThreshold`
* `Papers.arxiv_2302_02464.mp_pos_and_ie_pos_of_gt_ieAlphaThreshold`,
  `Papers.arxiv_2302_02464.mp_pos_and_ie_neg_of_mem_Ioo`,
  `Papers.arxiv_2302_02464.mp_pos_and_ie_neg_iff_mem_Ioo`,
  `Papers.arxiv_2302_02464.mp_neg_and_ie_neg_of_lt_mpAlphaThreshold`
* `Papers.arxiv_2302_02464.mpCriticalStep`, `Papers.arxiv_2302_02464.ieCriticalStep`,
  `Papers.arxiv_2302_02464.mpCriticalStep_eq_two_div_gamma`,
  `Papers.arxiv_2302_02464.ieCriticalStep_eq_one_div_gamma`,
  `Papers.arxiv_2302_02464.mpCriticalStep_eq_two_mul_ieCriticalStep`,
  `Papers.arxiv_2302_02464.ieCriticalStep_lt_mpCriticalStep`,
  `Papers.arxiv_2302_02464.b_mul_mpCriticalStep_lt_two_mul_m`,
  `Papers.arxiv_2302_02464.mpAlphaThreshold_mpCriticalStep`,
  `Papers.arxiv_2302_02464.mpCriticalStep_mpAlphaThreshold`,
  `Papers.arxiv_2302_02464.b_mul_ieCriticalStep_lt_m`,
  `Papers.arxiv_2302_02464.ieAlphaThreshold_ieCriticalStep`,
  `Papers.arxiv_2302_02464.ieCriticalStep_ieAlphaThreshold`
* `Papers.arxiv_2302_02464.mpEig_pos_iff_lt_mpCriticalStep`,
  `Papers.arxiv_2302_02464.mpEig_neg_iff_gt_mpCriticalStep`,
  `Papers.arxiv_2302_02464.ieEigSecond_pos_iff_lt_ieCriticalStep`,
  `Papers.arxiv_2302_02464.ieEigSecond_neg_iff_gt_ieCriticalStep`
* `Papers.arxiv_2302_02464.one_lt_spectralRadius_ieMatrix_iff`,
  `Papers.arxiv_2302_02464.one_lt_both_spectralRadii_of_gamma_lt_two_div_dt`,
  `Papers.arxiv_2302_02464.one_lt_both_spectralRadii_of_gt_mpAlphaThreshold`,
  `Papers.arxiv_2302_02464.symplectic_mpMatrix_and_not_ieMatrix`
* `Papers.arxiv_2302_02464.mpAlphaThreshold_benchmark`,
  `Papers.arxiv_2302_02464.abs_mpAlphaThreshold_benchmark_sub`,
  `Papers.arxiv_2302_02464.abs_ieAlphaThreshold_benchmark_sub`,
  `Papers.arxiv_2302_02464.benchmark_three_regimes_witness`,
  `Papers.arxiv_2302_02464.benchmark_intermediate_regimes_comparison_witness`
* `Papers.arxiv_2302_02464.tendsto_mpAlphaThreshold_div_sq`,
  `Papers.arxiv_2302_02464.tendsto_ieAlphaThreshold_div_sq`,
  `Papers.arxiv_2302_02464.tendsto_mpAlphaThreshold_div_ieAlphaThreshold`,
  `Papers.arxiv_2302_02464.isTheta_mpAlphaThreshold_sq`,
  `Papers.arxiv_2302_02464.isBigO_mpAlphaThreshold_sq`,
  `Papers.arxiv_2302_02464.isTheta_ieAlphaThreshold_sq`,
  `Papers.arxiv_2302_02464.isBigO_ieAlphaThreshold_sq`,
  `Papers.arxiv_2302_02464.tendsto_mpCriticalStep_div_sqrt`,
  `Papers.arxiv_2302_02464.tendsto_ieCriticalStep_div_sqrt`,
  `Papers.arxiv_2302_02464.isTheta_mpCriticalStep_sqrt`,
  `Papers.arxiv_2302_02464.isTheta_ieCriticalStep_sqrt`,
  `Papers.arxiv_2302_02464.pendulum_benchmark_conservative_scaling_witness`,
  `Papers.arxiv_2302_02464.pendulum_benchmark_upright_jacobian_witness`

## Source correspondence

Anchored to `BijalwanMunoz_IUTAM.tex` (`arXiv:2302.02464v1`):

* Numerical benchmark `(m, b, a, v_o, v_t, T, Δt) = (1, 1, 1, 0, 20, 10, 0.1)`, reported thresholds
  `\alpha_{th,MP} = 2.5E-3` and `\alpha_{th,iE} = 1.01E-2`, oscillation regimes, and joint
  spectral-instability region (Section 3.2, line 365):
  `Papers.arxiv_2302_02464.mpAlphaThreshold_benchmark`,
  `Papers.arxiv_2302_02464.abs_mpAlphaThreshold_benchmark_sub`,
  `Papers.arxiv_2302_02464.abs_ieAlphaThreshold_benchmark_sub`,
  `Papers.arxiv_2302_02464.one_lt_both_spectralRadii_of_gamma_lt_two_div_dt`,
  `Papers.arxiv_2302_02464.one_lt_both_spectralRadii_of_gt_mpAlphaThreshold`,
  `Papers.arxiv_2302_02464.benchmark_three_regimes_witness`,
  `Papers.arxiv_2302_02464.benchmark_intermediate_regimes_comparison_witness`.
* Phase diagram `(\alpha, \Delta t)` (`\label{fig:3}`, line 346) and phase-boundary comparison
  between MP and iE (`\label{e:aMP}`, Section 3.2, line 367):
  `Papers.arxiv_2302_02464.mpAlphaThreshold_lt_ieAlphaThreshold`,
  `Papers.arxiv_2302_02464.mp_pos_and_ie_neg_of_mem_Ioo`,
  `Papers.arxiv_2302_02464.mpCriticalStep`,
  `Papers.arxiv_2302_02464.ieCriticalStep`,
  `Papers.arxiv_2302_02464.ieCriticalStep_lt_mpCriticalStep`,
  `Papers.arxiv_2302_02464.mpAlphaThreshold_mpCriticalStep`,
  `Papers.arxiv_2302_02464.ieAlphaThreshold_ieCriticalStep`,
  `Papers.arxiv_2302_02464.mpEig_pos_iff_lt_mpCriticalStep`,
  `Papers.arxiv_2302_02464.ieEigSecond_pos_iff_lt_ieCriticalStep`.
* Conservative stability scaling `\alpha_{th} \sim \mathcal{O}(\Delta t^2)` and nonlinear pendulum
  benchmark `(m_1, m_2, k, a, x_t, T, \Delta t) = (1, 1, 1, 1, 2, 4, 0.2)` with
  `\alpha \in \{10^{-2}, 10^{-3}, 10^{-4}\}` (Section 4, line 393; Section 5, line 410):
  `Papers.arxiv_2302_02464.tendsto_mpAlphaThreshold_div_sq`,
  `Papers.arxiv_2302_02464.tendsto_ieAlphaThreshold_div_sq`,
  `Papers.arxiv_2302_02464.isTheta_mpAlphaThreshold_sq`,
  `Papers.arxiv_2302_02464.isBigO_mpAlphaThreshold_sq`,
  `Papers.arxiv_2302_02464.isTheta_ieAlphaThreshold_sq`,
  `Papers.arxiv_2302_02464.isBigO_ieAlphaThreshold_sq`,
  `Papers.arxiv_2302_02464.isTheta_mpCriticalStep_sqrt`,
  `Papers.arxiv_2302_02464.isTheta_ieCriticalStep_sqrt`,
  `Papers.arxiv_2302_02464.pendulum_benchmark_conservative_scaling_witness`,
  `Papers.arxiv_2302_02464.pendulum_benchmark_upright_jacobian_witness`.

## Formalization notes

In Section 1, the threshold-ordering and `α`-interval regime theorems carry the explicit
subcritical step-size hypothesis `b * dt < m` inherited from `\label{e:17}`/`\label{e:aMP}` and
`\label{e:24}`/`\label{e:aiE}` (see `Papers.arxiv_2302_02464.MidpointScheme` and
`Papers.arxiv_2302_02464.ImplicitEulerScheme`), which holds on the paper's benchmark
`(m, b, dt) = (1, 1, 1 / 10)`. Expressed in `(α, Δt)` phase-diagram coordinates via
`Papers.arxiv_2302_02464.mpCriticalStep` and `Papers.arxiv_2302_02464.ieCriticalStep`, the
phase-boundary ordering and eigenvalue sign criteria hold for all `0 < m`, `b : ℝ`, `0 < α`, and
`0 < dt`.
-/

public section

namespace Papers.arxiv_2302_02464

open Asymptotics Filter
open scoped Topology

/-! ### 1. Threshold Ordering, Phase-Boundary Curves, and Joint Spectral Instability -/

section ThresholdAndPhaseDiagram

/-- Under `0 < m`, `0 ≤ b`, `0 < dt`, and the implicit-Euler subcritical step-size bound
`b * dt < m`, the mid-point oscillation threshold
`Papers.arxiv_2302_02464.mpAlphaThreshold m b dt` is strictly positive. -/
theorem mpAlphaThreshold_pos_of_lt {m b dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hdt : 0 < dt) (hstep : b * dt < m) :
    0 < mpAlphaThreshold m b dt :=
  mpAlphaThreshold_pos hb hdt (by linarith)

/-- Strict ordering of oscillation thresholds: for `0 < m`, `0 ≤ b`, `0 < dt`, and `b * dt < m`,
`mpAlphaThreshold m b dt < ieAlphaThreshold m b dt`, so the mid-point scheme tolerates strictly
smaller control regularization weights than implicit Euler before oscillating. -/
theorem mpAlphaThreshold_lt_ieAlphaThreshold {m b dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hdt : 0 < dt) (hstep : b * dt < m) :
    mpAlphaThreshold m b dt < ieAlphaThreshold m b dt := by
  rw [mpAlphaThreshold_def, ieAlphaThreshold_def]
  have hbd_nn : 0 ≤ b * dt := mul_nonneg hb hdt.le
  have hden_ie : 0 < m ^ 2 - b ^ 2 * dt ^ 2 := by nlinarith
  have hden_lt : m ^ 2 - b ^ 2 * dt ^ 2 < 4 * m ^ 2 - b ^ 2 * dt ^ 2 := by
    linarith [sq_pos_of_pos hm]
  exact div_lt_div_of_pos_left (sq_pos_of_pos hdt) hden_ie hden_lt

/-- High-regularization non-oscillatory regime: when `ieAlphaThreshold m b dt < α` under `0 < m`,
`0 ≤ b`, `0 < dt`, and `b * dt < m`, all eigenvalues of both the mid-point and implicit Euler
transition matrices are strictly positive. -/
theorem mp_pos_and_ie_pos_of_gt_ieAlphaThreshold {m b α dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hdt : 0 < dt) (hstep : b * dt < m)
    (hhi : ieAlphaThreshold m b dt < α) :
    (0 < mpEigFirst m b α dt ∧ 0 < mpEigSecond m b α dt) ∧
      (0 < ieEigFirst m b α dt ∧ 0 < ieEigSecond m b α dt) := by
  have hα : 0 < α := (ieAlphaThreshold_pos hb hdt hstep).trans hhi
  have hmp_lt : mpAlphaThreshold m b dt < α :=
    (mpAlphaThreshold_lt_ieAlphaThreshold hm hb hdt hstep).trans hhi
  exact ⟨(mpEig_pos_iff_gt_mpAlphaThreshold hm hb hα hdt (by linarith)).mpr hmp_lt,
    ⟨ieEigFirst_pos hm hα hdt,
      (ieEigSecond_pos_iff_gt_ieAlphaThreshold hm hb hα hdt hstep).mpr hhi⟩⟩

/-- Intermediate separation regime `(mpAlphaThreshold m b dt, ieAlphaThreshold m b dt)`: as `α`
decreases into `(α_{th,MP}, α_{th,iE})` under `0 < m`, `0 ≤ b`, `0 < α`, `0 < dt`, and `b * dt < m`,
implicit Euler already exhibits a negative eigenvalue (`ieEigSecond < 0`, oscillatory response)
whereas both mid-point eigenvalues remain strictly positive (non-oscillatory response). -/
theorem mp_pos_and_ie_neg_of_mem_Ioo {m b α dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hα : 0 < α) (hdt : 0 < dt) (hstep : b * dt < m)
    (hlo : mpAlphaThreshold m b dt < α) (hhi : α < ieAlphaThreshold m b dt) :
    (0 < mpEigFirst m b α dt ∧ 0 < mpEigSecond m b α dt) ∧ ieEigSecond m b α dt < 0 :=
  ⟨(mpEig_pos_iff_gt_mpAlphaThreshold hm hb hα hdt (by linarith)).mpr hlo,
    (ieEigSecond_neg_iff_lt_ieAlphaThreshold hm hb hα hdt hstep).mpr hhi⟩

/-- Sharp equivalence characterising the intermediate MP-non-oscillatory / iE-oscillatory regime
under `0 < m`, `0 ≤ b`, `0 < α`, `0 < dt`, and `b * dt < m` by membership
`α ∈ Set.Ioo (mpAlphaThreshold m b dt) (ieAlphaThreshold m b dt)`. -/
theorem mp_pos_and_ie_neg_iff_mem_Ioo {m b α dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hα : 0 < α) (hdt : 0 < dt) (hstep : b * dt < m) :
    ((0 < mpEigFirst m b α dt ∧ 0 < mpEigSecond m b α dt) ∧ ieEigSecond m b α dt < 0) ↔
      α ∈ Set.Ioo (mpAlphaThreshold m b dt) (ieAlphaThreshold m b dt) := by
  rw [Set.mem_Ioo, mpEig_pos_iff_gt_mpAlphaThreshold hm hb hα hdt (by linarith),
    ieEigSecond_neg_iff_lt_ieAlphaThreshold hm hb hα hdt hstep]

/-- Low-regularization oscillatory regime: when `0 < α < mpAlphaThreshold m b dt` under `0 < m`,
`0 ≤ b`, `0 < dt`, and `b * dt < m`, both mid-point eigenvalues and the second implicit Euler
eigenvalue are strictly negative. -/
theorem mp_neg_and_ie_neg_of_lt_mpAlphaThreshold {m b α dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hα : 0 < α) (hdt : 0 < dt) (hstep : b * dt < m)
    (hlo : α < mpAlphaThreshold m b dt) :
    (mpEigFirst m b α dt < 0 ∧ mpEigSecond m b α dt < 0) ∧ ieEigSecond m b α dt < 0 := by
  have hie_lt : α < ieAlphaThreshold m b dt :=
    hlo.trans (mpAlphaThreshold_lt_ieAlphaThreshold hm hb hdt hstep)
  exact ⟨(mpEig_neg_iff_lt_mpAlphaThreshold hm hb hα hdt (by linarith)).mpr hlo,
    (ieEigSecond_neg_iff_lt_ieAlphaThreshold hm hb hα hdt hstep).mpr hie_lt⟩

/-- Critical time-step phase-boundary curve `Δt_{th,MP}(α) = 2 * m * √α / √(1 + α * b ^ 2)` of the
mid-point scheme in the `(α, Δt)` phase diagram. -/
noncomputable def mpCriticalStep (m b α : ℝ) : ℝ :=
  2 * m * √α / √(1 + α * b ^ 2)

lemma mpCriticalStep_def (m b α : ℝ) :
    mpCriticalStep m b α = 2 * m * √α / √(1 + α * b ^ 2) := by rfl

@[simp, grind =]
lemma mpCriticalStep_zero_right (m b : ℝ) : mpCriticalStep m b 0 = 0 := by
  rw [mpCriticalStep_def, Real.sqrt_zero, mul_zero, zero_div]

/-- Critical time-step phase-boundary curve `Δt_{th,iE}(α) = m * √α / √(1 + α * b ^ 2)` of the
implicit Euler scheme in the `(α, Δt)` phase diagram. -/
noncomputable def ieCriticalStep (m b α : ℝ) : ℝ :=
  m * √α / √(1 + α * b ^ 2)

lemma ieCriticalStep_def (m b α : ℝ) :
    ieCriticalStep m b α = m * √α / √(1 + α * b ^ 2) := by rfl

@[simp, grind =]
lemma ieCriticalStep_zero_right (m b : ℝ) : ieCriticalStep m b 0 = 0 := by
  rw [ieCriticalStep_def, Real.sqrt_zero, mul_zero, zero_div]

/-- The mid-point critical step size is identically twice the implicit Euler critical step size:
`mpCriticalStep m b α = 2 * ieCriticalStep m b α`. -/
theorem mpCriticalStep_eq_two_mul_ieCriticalStep (m b α : ℝ) :
    mpCriticalStep m b α = 2 * ieCriticalStep m b α := by
  rw [mpCriticalStep_def, ieCriticalStep_def]
  ring

/-- For `0 < m` and `0 < α` (and arbitrary drag `b : ℝ`),
`Papers.arxiv_2302_02464.ieCriticalStep m b α` is strictly positive. -/
theorem ieCriticalStep_pos {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    0 < ieCriticalStep m b α := by
  rw [ieCriticalStep_def]
  positivity

/-- For `0 < m` and `0 < α` (and arbitrary drag `b : ℝ`),
`Papers.arxiv_2302_02464.mpCriticalStep m b α` is strictly positive. -/
theorem mpCriticalStep_pos {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    0 < mpCriticalStep m b α := by
  rw [mpCriticalStep_eq_two_mul_ieCriticalStep]
  linarith [ieCriticalStep_pos (b := b) hm hα]

/-- For `0 < m` and `0 < α`, the implicit Euler critical step size equals the reciprocal
characteristic rate `1 / propelledGamma m b α`. -/
theorem ieCriticalStep_eq_one_div_gamma {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    ieCriticalStep m b α = 1 / propelledGamma m b α := by
  have h1 : 0 < 1 + α * b ^ 2 := by positivity
  have hγ : 0 < propelledGamma m b α := propelledGamma_pos hm hα
  have hlhs_nn : 0 ≤ ieCriticalStep m b α := (ieCriticalStep_pos hm hα).le
  have hrhs_nn : 0 ≤ 1 / propelledGamma m b α := (one_div_pos.mpr hγ).le
  refine (sq_eq_sq₀ hlhs_nn hrhs_nn).mp ?_
  rw [ieCriticalStep_def, div_pow, mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt h1.le, div_pow,
    one_pow, propelledGamma_sq hm hα]
  have hm_ne : m ≠ 0 := hm.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  field_simp
  ring

/-- For `0 < m` and `0 < α`, the mid-point critical step size equals twice the reciprocal
characteristic rate `2 / propelledGamma m b α`. -/
theorem mpCriticalStep_eq_two_div_gamma {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    mpCriticalStep m b α = 2 / propelledGamma m b α := by
  rw [mpCriticalStep_eq_two_mul_ieCriticalStep, ieCriticalStep_eq_one_div_gamma hm hα]
  ring

/-- Phase-boundary ordering in `(α, Δt)` coordinates: for every `0 < m`, `b : ℝ`, and `0 < α`,
`ieCriticalStep m b α < mpCriticalStep m b α`, so the mid-point phase boundary lies strictly above
the implicit Euler phase boundary across the entire domain `α > 0`. -/
theorem ieCriticalStep_lt_mpCriticalStep {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    ieCriticalStep m b α < mpCriticalStep m b α := by
  rw [mpCriticalStep_eq_two_mul_ieCriticalStep]
  linarith [ieCriticalStep_pos (b := b) hm hα]

/-- Every point on the implicit Euler phase boundary satisfies the subcritical step-size condition
`b * ieCriticalStep m b α < m` (`0 < m`, `0 < α`, arbitrary `b : ℝ`). -/
theorem b_mul_ieCriticalStep_lt_m {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    b * ieCriticalStep m b α < m := by
  rw [ieCriticalStep_eq_one_div_gamma hm hα, mul_one_div]
  exact (div_lt_iff₀ (propelledGamma_pos hm hα)).mpr (b_lt_m_mul_propelledGamma hm hα)

/-- Every point on the mid-point phase boundary satisfies the subcritical step-size condition
`b * mpCriticalStep m b α < 2 * m` (`0 < m`, `0 < α`, arbitrary `b : ℝ`). -/
theorem b_mul_mpCriticalStep_lt_two_mul_m {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    b * mpCriticalStep m b α < 2 * m := by
  rw [mpCriticalStep_eq_two_mul_ieCriticalStep]
  linarith [b_mul_ieCriticalStep_lt_m (b := b) hm hα]

/-- Evaluating `Papers.arxiv_2302_02464.mpAlphaThreshold` along
`Papers.arxiv_2302_02464.mpCriticalStep` recovers `α` for all `0 < m`, `b : ℝ`, and `0 < α`. -/
theorem mpAlphaThreshold_mpCriticalStep {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    mpAlphaThreshold m b (mpCriticalStep m b α) = α := by
  have h1 : 0 < 1 + α * b ^ 2 := by positivity
  have hsq : mpCriticalStep m b α ^ 2 = 4 * m ^ 2 * α / (1 + α * b ^ 2) := by
    rw [mpCriticalStep_def, div_pow, mul_pow, mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt h1.le]
    ring
  rw [mpAlphaThreshold_def, hsq]
  have hm_ne : m ≠ 0 := hm.ne'
  have h1_ne : 1 + α * b ^ 2 ≠ 0 := h1.ne'
  field_simp
  ring

/-- Evaluating `Papers.arxiv_2302_02464.mpCriticalStep` at
`Papers.arxiv_2302_02464.mpAlphaThreshold m b dt` recovers `dt` whenever `0 < m`, `0 ≤ b`,
`0 < dt`, and `b * dt < 2 * m`. -/
theorem mpCriticalStep_mpAlphaThreshold {m b dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hdt : 0 < dt) (hstep : b * dt < 2 * m) :
    mpCriticalStep m b (mpAlphaThreshold m b dt) = dt := by
  have hα : 0 < mpAlphaThreshold m b dt := mpAlphaThreshold_pos hb hdt hstep
  have hγ : propelledGamma m b (mpAlphaThreshold m b dt) = 2 / dt :=
    (propelledGamma_eq_two_div_dt_iff hm hb hα hdt hstep).mpr rfl
  rw [mpCriticalStep_eq_two_div_gamma hm hα, hγ, div_div_eq_mul_div, mul_comm,
    mul_div_cancel_right₀ _ two_ne_zero]

/-- Evaluating `Papers.arxiv_2302_02464.ieAlphaThreshold` along
`Papers.arxiv_2302_02464.ieCriticalStep` recovers `α` for all `0 < m`, `b : ℝ`, and `0 < α`. -/
theorem ieAlphaThreshold_ieCriticalStep {m b α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    ieAlphaThreshold m b (ieCriticalStep m b α) = α := by
  have h1 : 0 < 1 + α * b ^ 2 := by positivity
  have hsq : ieCriticalStep m b α ^ 2 = m ^ 2 * α / (1 + α * b ^ 2) := by
    rw [ieCriticalStep_def, div_pow, mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt h1.le]
  rw [ieAlphaThreshold_def, hsq]
  have hm_ne : m ≠ 0 := hm.ne'
  have h1_ne : 1 + α * b ^ 2 ≠ 0 := h1.ne'
  field_simp
  ring

/-- Evaluating `Papers.arxiv_2302_02464.ieCriticalStep` at
`Papers.arxiv_2302_02464.ieAlphaThreshold m b dt` recovers `dt` whenever `0 < m`, `0 ≤ b`,
`0 < dt`, and `b * dt < m`. -/
theorem ieCriticalStep_ieAlphaThreshold {m b dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hdt : 0 < dt) (hstep : b * dt < m) :
    ieCriticalStep m b (ieAlphaThreshold m b dt) = dt := by
  have hα : 0 < ieAlphaThreshold m b dt := ieAlphaThreshold_pos hb hdt hstep
  have hγ : propelledGamma m b (ieAlphaThreshold m b dt) = 1 / dt :=
    (propelledGamma_eq_one_div_dt_iff hm hb hα hdt hstep).mpr rfl
  rw [ieCriticalStep_eq_one_div_gamma hm hα, hγ, one_div_one_div]

/-- Unconditional `(α, Δt)` phase-diagram criterion for non-oscillatory mid-point eigenvalues: for
`0 < m`, `b : ℝ`, `0 < α`, and `0 < dt`, both mid-point eigenvalues are strictly positive if and
only if `dt < mpCriticalStep m b α`. -/
theorem mpEig_pos_iff_lt_mpCriticalStep {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    (0 < mpEigFirst m b α dt ∧ 0 < mpEigSecond m b α dt) ↔ dt < mpCriticalStep m b α := by
  rw [mpEig_pos_iff_gamma hm hα hdt, mpCriticalStep_eq_two_div_gamma hm hα,
    lt_div_iff₀ hdt, lt_div_iff₀ (propelledGamma_pos hm hα), mul_comm]

/-- Unconditional `(α, Δt)` phase-diagram criterion for oscillatory mid-point eigenvalues: for
`0 < m`, `b : ℝ`, `0 < α`, and `0 < dt`, both mid-point eigenvalues are strictly negative if and
only if `mpCriticalStep m b α < dt`. -/
theorem mpEig_neg_iff_gt_mpCriticalStep {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    (mpEigFirst m b α dt < 0 ∧ mpEigSecond m b α dt < 0) ↔ mpCriticalStep m b α < dt := by
  rw [mpEig_neg_iff_gamma hm hα hdt, mpCriticalStep_eq_two_div_gamma hm hα,
    div_lt_iff₀ hdt, div_lt_iff₀ (propelledGamma_pos hm hα), mul_comm]

/-- Unconditional `(α, Δt)` phase-diagram criterion for non-oscillatory implicit Euler eigenvalues:
for `0 < m`, `b : ℝ`, `0 < α`, and `0 < dt`, `0 < ieEigSecond m b α dt` holds if and only if
`dt < ieCriticalStep m b α`. -/
theorem ieEigSecond_pos_iff_lt_ieCriticalStep {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    0 < ieEigSecond m b α dt ↔ dt < ieCriticalStep m b α := by
  rw [ieEigSecond_pos_iff_gamma hdt, ieCriticalStep_eq_one_div_gamma hm hα,
    lt_div_iff₀ hdt, lt_div_iff₀ (propelledGamma_pos hm hα), mul_comm]

/-- Unconditional `(α, Δt)` phase-diagram criterion for oscillatory implicit Euler eigenvalues: for
`0 < m`, `b : ℝ`, `0 < α`, and `0 < dt`, `ieEigSecond m b α dt < 0` holds if and only if
`ieCriticalStep m b α < dt`. -/
theorem ieEigSecond_neg_iff_gt_ieCriticalStep {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    ieEigSecond m b α dt < 0 ↔ ieCriticalStep m b α < dt := by
  rw [ieEigSecond_neg_iff_gamma hdt, ieCriticalStep_eq_one_div_gamma hm hα,
    div_lt_iff₀ hdt, div_lt_iff₀ (propelledGamma_pos hm hα), mul_comm]

/-- Exact forward-marching spectral instability criterion for implicit Euler away from blow-out:
`1 < spectralRadius ℝ (ieMatrix m b α dt) ↔ propelledGamma m b α < 2 / dt`. -/
theorem one_lt_spectralRadius_ieMatrix_iff {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg_ie : propelledGamma m b α * dt ≠ 1) :
    1 < spectralRadius ℝ (ieMatrix m b α dt) ↔ propelledGamma m b α < 2 / dt := by
  rw [← not_le, spectralRadius_ieMatrix_le_one_iff hm hα hdt hreg_ie, not_le]

/-- Joint spectral instability region: whenever `0 < m`, `0 < α`, `0 < dt`,
`propelledGamma m b α * dt ≠ 1`, and `propelledGamma m b α < 2 / dt`, both forward-marching
transition matrices `mpMatrix` and `ieMatrix` have real spectral radius strictly exceeding `1`. -/
theorem one_lt_both_spectralRadii_of_gamma_lt_two_div_dt {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt)
    (hreg_ie : propelledGamma m b α * dt ≠ 1)
    (h : propelledGamma m b α < 2 / dt) :
    1 < spectralRadius ℝ (mpMatrix m b α dt) ∧ 1 < spectralRadius ℝ (ieMatrix m b α dt) := by
  have hreg_mp : propelledGamma m b α * dt ≠ 2 :=
    ((lt_div_iff₀ hdt).mp h).ne
  exact ⟨one_lt_spectralRadius_mpMatrix hm hα hdt hreg_mp,
    (one_lt_spectralRadius_ieMatrix_iff hm hα hdt hreg_ie).mpr h⟩

/-- In the subcritical step-size regime `b * dt < 2 * m` (`0 < m`, `0 ≤ b`, `0 < dt`), every
control weight `α > mpAlphaThreshold m b dt` away from the implicit Euler blow-out locus
`propelledGamma m b α * dt = 1` lies in the joint forward-marching instability region
`1 < spectralRadius ℝ (mpMatrix m b α dt) ∧ 1 < spectralRadius ℝ (ieMatrix m b α dt)`. -/
theorem one_lt_both_spectralRadii_of_gt_mpAlphaThreshold {m b α dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hdt : 0 < dt) (hstep : b * dt < 2 * m)
    (hhi : mpAlphaThreshold m b dt < α) (hreg_ie : propelledGamma m b α * dt ≠ 1) :
    1 < spectralRadius ℝ (mpMatrix m b α dt) ∧ 1 < spectralRadius ℝ (ieMatrix m b α dt) := by
  have hα : 0 < α := (mpAlphaThreshold_pos hb hdt hstep).trans hhi
  have hγ : propelledGamma m b α < 2 / dt :=
    (mpEig_pos_iff_gamma hm hα hdt).mp
      ((mpEig_pos_iff_gt_mpAlphaThreshold hm hb hα hdt hstep).mpr hhi)
  exact one_lt_both_spectralRadii_of_gamma_lt_two_div_dt hm hα hdt hreg_ie hγ

/-- Structural contrast on `ℝ × ℝ`: away from their respective singular loci (`γ * dt ≠ 2` and
`γ * dt ≠ 1`), the mid-point transition matrix induces a symplectic linear map while the implicit
Euler transition matrix does not. -/
theorem symplectic_mpMatrix_and_not_ieMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt)
    (hreg_mp : propelledGamma m b α * dt ≠ 2) (hreg_ie : propelledGamma m b α * dt ≠ 1) :
    SeparableSplitting.IsSymplecticLinear
        (VariationalIntegrator.matrixToProdCLM (mpMatrix m b α dt)) ∧
      ¬ SeparableSplitting.IsSymplecticLinear
        (VariationalIntegrator.matrixToProdCLM (ieMatrix m b α dt)) :=
  ⟨isSymplecticLinear_mpMatrix hm hα hdt hreg_mp,
    not_isSymplecticLinear_ieMatrix hm hα hdt hreg_ie⟩

end ThresholdAndPhaseDiagram

/-! ### 2. Numerical Benchmark Verification and Three-Regime Witness -/

section BenchmarkVerification

/-- Exact mid-point oscillation threshold on the benchmark `(m, b, dt) = (1, 1, 1 / 10)`:
`mpAlphaThreshold 1 1 (1 / 10) = 1 / 399` (`≈ 2.506 × 10⁻³`). -/
theorem mpAlphaThreshold_benchmark :
    mpAlphaThreshold 1 1 (1 / 10 : ℝ) = 1 / 399 := by
  rw [mpAlphaThreshold_def]
  norm_num

/-- Quantitative agreement of `mpAlphaThreshold 1 1 (1 / 10) = 1 / 399` with the benchmark decimal
value `2.5 × 10⁻³` (`25 / 10000`) within `10⁻⁵`. -/
theorem abs_mpAlphaThreshold_benchmark_sub :
    |mpAlphaThreshold 1 1 (1 / 10 : ℝ) - 25 / 10000| < 1 / 100000 := by
  rw [mpAlphaThreshold_benchmark]
  norm_num

/-- Quantitative agreement of `ieAlphaThreshold 1 1 (1 / 10) = 1 / 99` with the benchmark decimal
value `1.01 × 10⁻²` (`101 / 10000`) within `1.1 × 10⁻⁴` (in fact `1 / 990000`). -/
theorem abs_ieAlphaThreshold_benchmark_sub :
    |ieAlphaThreshold 1 1 (1 / 10 : ℝ) - 101 / 10000| < 11 / 100000 := by
  rw [ieAlphaThreshold_benchmark]
  norm_num

/-- Joint non-vacuity and three-regime separation witness on the benchmark tuple
`(m, b, a, v_o, v_t, T, dt) = (1, 1, 1, 0, 20, 10, 1 / 10)`:
1. The closed-form continuous trajectories `(propelledOptState, propelledOptControl,
   propelledOptAdjoint)` solve `Papers.arxiv_2302_02464.IsContinuousHBVP` at `α = 1 / 50`,
   `1 / 200`, and `1 / 1000`;
2. At `α = 1 / 50` (`> α_{th,iE} = 1 / 99`), all eigenvalues of both `mpMatrix` and `ieMatrix` are
   strictly positive;
3. At `α = 1 / 200` (`∈ (1 / 399, 1 / 99)`), both `mpMatrix` eigenvalues remain strictly positive
   while `ieEigSecond < 0`;
4. At `α = 1 / 1000` (`< α_{th,MP} = 1 / 399`), both `mpMatrix` eigenvalues and `ieEigSecond` are
   strictly negative. -/
theorem benchmark_three_regimes_witness :
    (IsContinuousHBVP (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ 20) (1 / 50) (propelledDriftVec 1 1 1) (fun _ ↦ 0) 10
        (fun t _ ↦ propelledOptState 1 1 1 0 20 (1 / 50) 10 t)
        (fun t _ ↦ propelledOptControl 1 1 1 0 20 (1 / 50) 10 t)
        (fun t _ ↦ propelledOptAdjoint 1 1 1 0 20 (1 / 50) 10 t) ∧
      IsContinuousHBVP (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ 20) (1 / 200) (propelledDriftVec 1 1 1) (fun _ ↦ 0) 10
        (fun t _ ↦ propelledOptState 1 1 1 0 20 (1 / 200) 10 t)
        (fun t _ ↦ propelledOptControl 1 1 1 0 20 (1 / 200) 10 t)
        (fun t _ ↦ propelledOptAdjoint 1 1 1 0 20 (1 / 200) 10 t) ∧
      IsContinuousHBVP (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ 20) (1 / 1000) (propelledDriftVec 1 1 1) (fun _ ↦ 0) 10
        (fun t _ ↦ propelledOptState 1 1 1 0 20 (1 / 1000) 10 t)
        (fun t _ ↦ propelledOptControl 1 1 1 0 20 (1 / 1000) 10 t)
        (fun t _ ↦ propelledOptAdjoint 1 1 1 0 20 (1 / 1000) 10 t)) ∧
      (0 < mpEigFirst 1 1 (1 / 50) (1 / 10) ∧ 0 < mpEigSecond 1 1 (1 / 50) (1 / 10) ∧
        0 < ieEigFirst 1 1 (1 / 50) (1 / 10) ∧ 0 < ieEigSecond 1 1 (1 / 50) (1 / 10)) ∧
      ((0 < mpEigFirst 1 1 (1 / 200) (1 / 10) ∧ 0 < mpEigSecond 1 1 (1 / 200) (1 / 10)) ∧
        ieEigSecond 1 1 (1 / 200) (1 / 10) < 0) ∧
      ((mpEigFirst 1 1 (1 / 1000) (1 / 10) < 0 ∧ mpEigSecond 1 1 (1 / 1000) (1 / 10) < 0) ∧
        ieEigSecond 1 1 (1 / 1000) (1 / 10) < 0) := by
  have hm : (0 : ℝ) < 1 := zero_lt_one
  have hb : (0 : ℝ) ≤ 1 := zero_le_one
  have hdt : (0 : ℝ) < 1 / 10 := by norm_num
  have hstep : (1 : ℝ) * (1 / 10) < 1 := by norm_num
  have hhi50 : ieAlphaThreshold 1 1 (1 / 10 : ℝ) < 1 / 50 := by
    rw [ieAlphaThreshold_benchmark]; norm_num
  have hlo200 : mpAlphaThreshold 1 1 (1 / 10 : ℝ) < 1 / 200 := by
    rw [mpAlphaThreshold_benchmark]; norm_num
  have hhi200 : (1 / 200 : ℝ) < ieAlphaThreshold 1 1 (1 / 10) := by
    rw [ieAlphaThreshold_benchmark]; norm_num
  have hlo1000 : (1 / 1000 : ℝ) < mpAlphaThreshold 1 1 (1 / 10) := by
    rw [mpAlphaThreshold_benchmark]; norm_num
  obtain ⟨⟨hmp1, hmp2⟩, ⟨hie1, hie2⟩⟩ :=
    mp_pos_and_ie_pos_of_gt_ieAlphaThreshold hm hb hdt hstep hhi50
  refine ⟨⟨isContinuousHBVP_propelledOpt hm (by norm_num),
    isContinuousHBVP_propelledOpt hm (by norm_num),
    isContinuousHBVP_propelledOpt hm (by norm_num)⟩,
    ⟨hmp1, hmp2, hie1, hie2⟩,
    mp_pos_and_ie_neg_of_mem_Ioo hm hb (by norm_num) hdt hstep hlo200 hhi200,
    mp_neg_and_ie_neg_of_lt_mpAlphaThreshold hm hb (by norm_num) hdt hstep hlo1000⟩

/-- Multi-step intermediate-regime comparison witness at `(m, b, a, v_o, v_t, dt) = (1, 1, 1, 0,
20, 1 / 10)` and `α = 1 / 200`:
1. `α = 1 / 200` lies strictly inside `(mpAlphaThreshold 1 1 (1 / 10), ieAlphaThreshold 1 1
   (1 / 10)) = (1 / 399, 1 / 99)`, so both mid-point eigenvalues are strictly positive while
   `ieEigSecond 1 1 (1 / 200) (1 / 10) < 0`;
2. On a two-step (`N = 2`) grid, `Papers.arxiv_2302_02464.IsMidpointHBVP` admits a monotone
   non-oscillatory solution `(v_mp, lam_mp, u_mp)` with `v_mp 0 < v_mp 1 < v_mp 2`,
   `lam_mp 0 < lam_mp 1 < 0`, and `0 < u_mp 1 < u_mp 0`;
3. On every `N`-step `Papers.arxiv_2302_02464.IsImplicitEulerHBVP` trajectory at `(1, 1, 1, 0,
   20, 1 / 200, 1 / 10)`, `ieModalSecond` multiplies by `ieEigSecond 1 1 (1 / 200) (1 / 10) < 0`
   and strictly reverses sign across every step where it is nonzero, accompanied by an explicit
   non-degenerate two-step implicit Euler solution `(v_ie, lam_ie, u_ie)` whose `ieModalSecond`
   strictly alternates sign (`0 < m₀`, `m₁ < 0`, `0 < m₂`). -/
theorem benchmark_intermediate_regimes_comparison_witness :
    ((1 / 200 : ℝ) ∈ Set.Ioo (mpAlphaThreshold 1 1 (1 / 10)) (ieAlphaThreshold 1 1 (1 / 10)) ∧
      (0 < mpEigFirst 1 1 (1 / 200) (1 / 10) ∧ 0 < mpEigSecond 1 1 (1 / 200) (1 / 10)) ∧
      ieEigSecond 1 1 (1 / 200) (1 / 10) < 0) ∧
    (∃ (v_mp lam_mp : Fin 3 → ℝ) (u_mp : Fin 2 → ℝ),
      IsMidpointHBVP 1 1 1 0 20 (1 / 200) (1 / 10) 2 v_mp lam_mp u_mp ∧
        v_mp 0 < v_mp 1 ∧ v_mp 1 < v_mp 2 ∧
        lam_mp 0 < lam_mp 1 ∧ lam_mp 1 < 0 ∧
        0 < u_mp 1 ∧ u_mp 1 < u_mp 0) ∧
    (∀ (N : ℕ) (v_ie lam_ie u_ie : Fin (N + 1) → ℝ),
      IsImplicitEulerHBVP 1 1 1 0 20 (1 / 200) (1 / 10) N v_ie lam_ie u_ie →
        ∀ k : Fin N,
          ieModalSecond 1 1 1 20 (1 / 200) (v_ie k.succ) (lam_ie k.succ) =
            ieEigSecond 1 1 (1 / 200) (1 / 10) *
              ieModalSecond 1 1 1 20 (1 / 200) (v_ie k.castSucc) (lam_ie k.castSucc) ∧
          (ieModalSecond 1 1 1 20 (1 / 200) (v_ie k.castSucc) (lam_ie k.castSucc) ≠ 0 →
            ieModalSecond 1 1 1 20 (1 / 200) (v_ie k.succ) (lam_ie k.succ) *
              ieModalSecond 1 1 1 20 (1 / 200) (v_ie k.castSucc) (lam_ie k.castSucc) < 0)) ∧
    (∃ v_ie lam_ie u_ie : Fin 3 → ℝ,
      IsImplicitEulerHBVP 1 1 1 0 20 (1 / 200) (1 / 10) 2 v_ie lam_ie u_ie ∧
        0 < ieModalSecond 1 1 1 20 (1 / 200) (v_ie 0) (lam_ie 0) ∧
        ieModalSecond 1 1 1 20 (1 / 200) (v_ie 1) (lam_ie 1) < 0 ∧
        0 < ieModalSecond 1 1 1 20 (1 / 200) (v_ie 2) (lam_ie 2) ∧
        ∀ k : Fin 2,
          ieModalSecond 1 1 1 20 (1 / 200) (v_ie k.succ) (lam_ie k.succ) *
            ieModalSecond 1 1 1 20 (1 / 200) (v_ie k.castSucc) (lam_ie k.castSucc) < 0) := by
  have hm : (0 : ℝ) < 1 := zero_lt_one
  have hb : (0 : ℝ) ≤ 1 := zero_le_one
  have hα : (0 : ℝ) < 1 / 200 := by norm_num
  have hdt : (0 : ℝ) < 1 / 10 := by norm_num
  have hstep : (1 : ℝ) * (1 / 10) < 1 := by norm_num
  have hlo : mpAlphaThreshold 1 1 (1 / 10 : ℝ) < 1 / 200 := by
    rw [mpAlphaThreshold_benchmark]; norm_num
  have hhi : (1 / 200 : ℝ) < ieAlphaThreshold 1 1 (1 / 10) := by
    rw [ieAlphaThreshold_benchmark]; norm_num
  have hmem : (1 / 200 : ℝ) ∈
      Set.Ioo (mpAlphaThreshold 1 1 (1 / 10)) (ieAlphaThreshold 1 1 (1 / 10)) :=
    ⟨hlo, hhi⟩
  obtain ⟨⟨hmp1, hmp2⟩, hie2⟩ := mp_pos_and_ie_neg_of_mem_Ioo hm hb hα hdt hstep hlo hhi
  have hreg_ie : propelledGamma 1 1 (1 / 200 : ℝ) * (1 / 10 : ℝ) ≠ 1 := by
    have hgt : 1 / (1 / 10 : ℝ) < propelledGamma 1 1 (1 / 200 : ℝ) :=
      (ieEigSecond_neg_iff_gamma hdt).mp hie2
    linarith
  have hie_univ :
      ∀ (N : ℕ) (v_ie lam_ie u_ie : Fin (N + 1) → ℝ),
        IsImplicitEulerHBVP 1 1 1 0 20 (1 / 200) (1 / 10) N v_ie lam_ie u_ie →
          ∀ k : Fin N,
            ieModalSecond 1 1 1 20 (1 / 200) (v_ie k.succ) (lam_ie k.succ) =
              ieEigSecond 1 1 (1 / 200) (1 / 10) *
                ieModalSecond 1 1 1 20 (1 / 200) (v_ie k.castSucc) (lam_ie k.castSucc) ∧
            (ieModalSecond 1 1 1 20 (1 / 200) (v_ie k.castSucc) (lam_ie k.castSucc) ≠ 0 →
              ieModalSecond 1 1 1 20 (1 / 200) (v_ie k.succ) (lam_ie k.succ) *
                ieModalSecond 1 1 1 20 (1 / 200) (v_ie k.castSucc) (lam_ie k.castSucc) < 0) := by
    intro N v_ie lam_ie u_ie hHBVP k
    have hred := ((isImplicitEulerHBVP_iff_reduced one_ne_zero (by norm_num)).mp hHBVP).2.2.1 k
    exact ⟨ieModalSecond_step hm hα hdt hreg_ie hred,
      fun hne ↦ (ieModalSecond_alternates_iff_lt_ieAlphaThreshold hm hb hα hdt hstep hreg_ie
        hred hne).mpr hhi⟩
  refine ⟨⟨hmem, ⟨hmp1, hmp2⟩, hie2⟩,
    exists_isMidpointHBVP_benchmark_two_oscillatory_and_monotone.2, hie_univ, ?_⟩
  let v_ie : Fin 3 → ℝ := ![0, 4409 / 321, 3979 / 321]
  let lam_ie : Fin 3 → ℝ := ![-42079 / 32100, -2441 / 3210, 0]
  let u_ie : Fin 3 → ℝ := ![0, 48820 / 321, 0]
  have hHBVP : IsImplicitEulerHBVP 1 1 1 0 20 (1 / 200) (1 / 10) 2 v_ie lam_ie u_ie := by
    rw [isImplicitEulerHBVP_iff]
    refine ⟨rfl, rfl, fun k ↦ ?_⟩
    fin_cases k <;>
      · rw [isImplicitEulerStep_iff]
        dsimp only [v_ie, lam_ie, u_ie, Fin.castSucc_zero, Fin.succ_zero_eq_one,
          Fin.castSucc_mk, Fin.succ_mk]
        norm_num
  have hγ_pos : 0 < propelledGamma 1 1 (1 / 200 : ℝ) := propelledGamma_pos hm hα
  have hγ_sq : propelledGamma 1 1 (1 / 200 : ℝ) ^ 2 = 201 := by
    rw [propelledGamma_sq hm hα]; norm_num
  have hvp : propelledParticularState 1 1 1 20 (1 / 200 : ℝ) = 1333 / 67 := by
    rw [propelledParticularState_def, hγ_sq]; norm_num
  have hlp : propelledParticularAdjoint 1 1 1 20 (1 / 200 : ℝ) = -7 / 67 := by
    rw [propelledParticularAdjoint_def, hγ_sq]; norm_num
  have hm2 : 0 < ieModalSecond 1 1 1 20 (1 / 200) (v_ie 2) (lam_ie 2) := by
    rw [ieModalSecond_def, hvp, hlp]
    have hv2 : v_ie 2 = 3979 / 321 := rfl
    have hl2 : lam_ie 2 = 0 := rfl
    rw [hv2, hl2]
    have hsplit : (1 / 1 + propelledGamma 1 1 (1 / 200 : ℝ)) * (0 - -7 / 67) -
        (3979 / 321 - 1333 / 67) =
        (7 / 67) * (1 + propelledGamma 1 1 (1 / 200 : ℝ)) + 161300 / 21507 := by ring
    rw [hsplit]
    positivity
  have hstep1 : ieModalSecond 1 1 1 20 (1 / 200) (v_ie 2) (lam_ie 2) =
      ieEigSecond 1 1 (1 / 200) (1 / 10) *
        ieModalSecond 1 1 1 20 (1 / 200) (v_ie 1) (lam_ie 1) :=
    (hie_univ 2 v_ie lam_ie u_ie hHBVP 1).1
  have hm1 : ieModalSecond 1 1 1 20 (1 / 200) (v_ie 1) (lam_ie 1) < 0 := by nlinarith
  have hstep0 : ieModalSecond 1 1 1 20 (1 / 200) (v_ie 1) (lam_ie 1) =
      ieEigSecond 1 1 (1 / 200) (1 / 10) *
        ieModalSecond 1 1 1 20 (1 / 200) (v_ie 0) (lam_ie 0) :=
    (hie_univ 2 v_ie lam_ie u_ie hHBVP 0).1
  have hm0 : 0 < ieModalSecond 1 1 1 20 (1 / 200) (v_ie 0) (lam_ie 0) := by nlinarith
  exact ⟨v_ie, lam_ie, u_ie, hHBVP, hm0, hm1, hm2,
    Fin.forall_fin_two.mpr ⟨mul_neg_of_neg_of_pos hm1 hm0, mul_neg_of_pos_of_neg hm2 hm1⟩⟩

end BenchmarkVerification

/-! ### 3. Conservative Stability Scaling `α_{th} ~ O(Δt ^ 2)` and Nonlinear Pendulum Bridge -/

section ConservativeScaling

private lemma div_self_right_of_ne_zero {x y : ℝ} (hx : x ≠ 0) : (x / y) / x = 1 / y := by
  rw [div_right_comm, div_self hx]

/-- Exact small-step quadratic scaling limit of the mid-point oscillation threshold: for `0 < m` and
any drag coefficient `b : ℝ`, `mpAlphaThreshold m b dt / dt ^ 2 → 1 / (4 * m ^ 2)` as `dt → 0⁺`. -/
theorem tendsto_mpAlphaThreshold_div_sq {m : ℝ} (hm : 0 < m) (b : ℝ) :
    Tendsto (fun dt : ℝ ↦ mpAlphaThreshold m b dt / dt ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (4 * m ^ 2))) := by
  have hden_cont : Continuous (fun dt : ℝ ↦ 4 * m ^ 2 - b ^ 2 * dt ^ 2) :=
    continuous_const.sub (continuous_const.mul (continuous_pow 2))
  have hden0 : 4 * m ^ 2 - b ^ 2 * (0 : ℝ) ^ 2 = 4 * m ^ 2 := by ring
  have hden_ne : 4 * m ^ 2 - b ^ 2 * (0 : ℝ) ^ 2 ≠ 0 := by
    rw [hden0]; positivity
  have hcont : ContinuousAt (fun dt : ℝ ↦ 1 / (4 * m ^ 2 - b ^ 2 * dt ^ 2)) 0 :=
    continuousAt_const.div hden_cont.continuousAt hden_ne
  have hlim : Tendsto (fun dt : ℝ ↦ 1 / (4 * m ^ 2 - b ^ 2 * dt ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (4 * m ^ 2))) := by
    simpa only [hden0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
  rw [mpAlphaThreshold_def, div_self_right_of_ne_zero (pow_ne_zero 2 hdt.ne')]

/-- Exact small-step quadratic scaling limit of the implicit Euler oscillation threshold: for
`0 < m` and any drag coefficient `b : ℝ`, `ieAlphaThreshold m b dt / dt ^ 2 → 1 / m ^ 2` as
`dt → 0⁺`. -/
theorem tendsto_ieAlphaThreshold_div_sq {m : ℝ} (hm : 0 < m) (b : ℝ) :
    Tendsto (fun dt : ℝ ↦ ieAlphaThreshold m b dt / dt ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / m ^ 2)) := by
  have hden_cont : Continuous (fun dt : ℝ ↦ m ^ 2 - b ^ 2 * dt ^ 2) :=
    continuous_const.sub (continuous_const.mul (continuous_pow 2))
  have hden0 : m ^ 2 - b ^ 2 * (0 : ℝ) ^ 2 = m ^ 2 := by ring
  have hden_ne : m ^ 2 - b ^ 2 * (0 : ℝ) ^ 2 ≠ 0 := by
    rw [hden0]; positivity
  have hcont : ContinuousAt (fun dt : ℝ ↦ 1 / (m ^ 2 - b ^ 2 * dt ^ 2)) 0 :=
    continuousAt_const.div hden_cont.continuousAt hden_ne
  have hlim : Tendsto (fun dt : ℝ ↦ 1 / (m ^ 2 - b ^ 2 * dt ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / m ^ 2)) := by
    simpa only [hden0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
  rw [ieAlphaThreshold_def, div_self_right_of_ne_zero (pow_ne_zero 2 hdt.ne')]

/-- Asymptotic four-to-one threshold advantage in the small-step limit `dt → 0⁺`: for `0 < m` and
any `b : ℝ`, `mpAlphaThreshold m b dt / ieAlphaThreshold m b dt → 1 / 4`. -/
theorem tendsto_mpAlphaThreshold_div_ieAlphaThreshold {m : ℝ} (hm : 0 < m) (b : ℝ) :
    Tendsto (fun dt : ℝ ↦ mpAlphaThreshold m b dt / ieAlphaThreshold m b dt)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4)) := by
  have hlim := (tendsto_mpAlphaThreshold_div_sq hm b).div
    (tendsto_ieAlphaThreshold_div_sq hm b) (by positivity)
  have hval : (1 / (4 * m ^ 2)) / (1 / m ^ 2) = (1 / 4 : ℝ) := by
    have hm_ne : m ≠ 0 := hm.ne'
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hdt.ne')
    (mpAlphaThreshold m b dt) (ieAlphaThreshold m b dt)

/-- Conservative quadratic stability scaling (`=Θ`) for the mid-point scheme: for `0 < m` and any
`b : ℝ`, `(fun dt ↦ mpAlphaThreshold m b dt) =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun dt ↦ dt ^ 2)`. -/
theorem isTheta_mpAlphaThreshold_sq {m : ℝ} (hm : 0 < m) (b : ℝ) :
    (fun dt : ℝ ↦ mpAlphaThreshold m b dt) =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun dt : ℝ ↦ dt ^ 2) :=
  (isTheta_of_div_tendsto_nhds_ne_zero
    (tendsto_mpAlphaThreshold_div_sq hm b) (by positivity)).symm

/-- Big-`O` conservative stability bound `mpAlphaThreshold m b dt = O(dt ^ 2)` as `dt → 0⁺` for
`0 < m` and any `b : ℝ`. -/
theorem isBigO_mpAlphaThreshold_sq {m : ℝ} (hm : 0 < m) (b : ℝ) :
    (fun dt : ℝ ↦ mpAlphaThreshold m b dt) =O[nhdsWithin 0 (Set.Ioi 0)] (fun dt : ℝ ↦ dt ^ 2) :=
  (isTheta_mpAlphaThreshold_sq hm b).isBigO

/-- Quadratic stability scaling (`=Θ`) for the implicit Euler scheme: for `0 < m` and any `b : ℝ`,
`(fun dt ↦ ieAlphaThreshold m b dt) =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun dt ↦ dt ^ 2)`. -/
theorem isTheta_ieAlphaThreshold_sq {m : ℝ} (hm : 0 < m) (b : ℝ) :
    (fun dt : ℝ ↦ ieAlphaThreshold m b dt) =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun dt : ℝ ↦ dt ^ 2) :=
  (isTheta_of_div_tendsto_nhds_ne_zero
    (tendsto_ieAlphaThreshold_div_sq hm b) (by positivity)).symm

/-- Big-`O` stability bound `ieAlphaThreshold m b dt = O(dt ^ 2)` as `dt → 0⁺` for `0 < m` and any
`b : ℝ`. -/
theorem isBigO_ieAlphaThreshold_sq {m : ℝ} (hm : 0 < m) (b : ℝ) :
    (fun dt : ℝ ↦ ieAlphaThreshold m b dt) =O[nhdsWithin 0 (Set.Ioi 0)] (fun dt : ℝ ↦ dt ^ 2) :=
  (isTheta_ieAlphaThreshold_sq hm b).isBigO

/-- Dual small-regularization step-size limit for the implicit Euler phase boundary: as `α → 0⁺`,
`ieCriticalStep m b α / √α → m` for any `m b : ℝ`. -/
theorem tendsto_ieCriticalStep_div_sqrt (m b : ℝ) :
    Tendsto (fun α : ℝ ↦ ieCriticalStep m b α / √α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds m) := by
  have hden_cont : Continuous (fun α : ℝ ↦ √(1 + α * b ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_id.mul continuous_const))
  have hden0 : √(1 + (0 : ℝ) * b ^ 2) = 1 := by simp
  have hcont : ContinuousAt (fun α : ℝ ↦ m / √(1 + α * b ^ 2)) 0 :=
    continuousAt_const.div hden_cont.continuousAt (by rw [hden0]; exact one_ne_zero)
  have hlim : Tendsto (fun α : ℝ ↦ m / √(1 + α * b ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds m) := by
    simpa only [hden0, div_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  have hsqrt_ne : √α ≠ 0 := (Real.sqrt_pos_of_pos hα).ne'
  rw [ieCriticalStep_def, div_right_comm, mul_div_cancel_right₀ _ hsqrt_ne]

/-- Dual small-regularization step-size limit for the mid-point phase boundary: as `α → 0⁺`,
`mpCriticalStep m b α / √α → 2 * m` for any `m b : ℝ`. -/
theorem tendsto_mpCriticalStep_div_sqrt (m b : ℝ) :
    Tendsto (fun α : ℝ ↦ mpCriticalStep m b α / √α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * m)) := by
  simpa only [mpCriticalStep_eq_two_mul_ieCriticalStep, mul_div_assoc] using
    (tendsto_ieCriticalStep_div_sqrt m b).const_mul 2

/-- Square-root step-size scaling (`=Θ`) of the mid-point phase boundary as `α → 0⁺` (`0 < m`,
arbitrary `b : ℝ`): diminishing `α` requires reducing `Δt` proportionally to `√α`. -/
theorem isTheta_mpCriticalStep_sqrt {m : ℝ} (hm : 0 < m) (b : ℝ) :
    (fun α : ℝ ↦ mpCriticalStep m b α) =Θ[nhdsWithin 0 (Set.Ioi 0)] Real.sqrt :=
  (isTheta_of_div_tendsto_nhds_ne_zero
    (tendsto_mpCriticalStep_div_sqrt m b) (by positivity)).symm

/-- Square-root step-size scaling (`=Θ`) of the implicit Euler phase boundary as `α → 0⁺` (`0 < m`,
arbitrary `b : ℝ`). -/
theorem isTheta_ieCriticalStep_sqrt {m : ℝ} (hm : 0 < m) (b : ℝ) :
    (fun α : ℝ ↦ ieCriticalStep m b α) =Θ[nhdsWithin 0 (Set.Ioi 0)] Real.sqrt :=
  (isTheta_of_div_tendsto_nhds_ne_zero
    (tendsto_ieCriticalStep_div_sqrt m b) hm.ne').symm

/-- Undamped (`b = 0`) exact conservative mid-point threshold identity
`mpAlphaThreshold m 0 dt = dt ^ 2 / (4 * m ^ 2)`. -/
@[simp, grind =]
theorem mpAlphaThreshold_zero_drag (m dt : ℝ) :
    mpAlphaThreshold m 0 dt = dt ^ 2 / (4 * m ^ 2) := by
  rw [mpAlphaThreshold_def]
  ring

/-- Joint benchmark bridge for the nonlinear inverted elastic pendulum at
`(m₁, m₂, k, a, y_t, T, dt) = (1, 1, 1, 1, 2, 4, 1 / 5)` and tested regularization weights
`α ∈ {1 / 100, 1 / 1000, 1 / 10000}` (`10⁻², 10⁻³, 10⁻⁴`):
1. At the initial benchmark configuration `Papers.arxiv_2302_02464.pendulumInitPos`, the spring
   length is strictly positive and `Papers.arxiv_2302_02464.pendulumPotential` is Fréchet
   differentiable;
2. At upright equilibrium (`l_o = 3`, `N = 20` midpoint panels of step `dt = 1 / 5` on `[0, 4]`),
   the rail-constrained nonlinear pendulum satisfies both
   `Papers.arxiv_2302_02464.IsContinuousHBVP` and the midpoint (`τ = 1 / 2`)
   `Papers.arxiv_2302_02464.IsTauDiscreteHBVP` for each `α ∈ {10⁻², 10⁻³, 10⁻⁴}`;
3. The undamped conservative mid-point threshold at `(m₁, dt) = (1, 1 / 5)` equals `1 / 100`
   (`10⁻²`), while both `1 / 1000` (`10⁻³`) and `1 / 10000` (`10⁻⁴`) lie strictly below it and yield
   strictly negative linear mid-point eigenvalues. -/
theorem pendulum_benchmark_conservative_scaling_witness :
    (0 < pendulumLength pendulumInitPos ∧
      DifferentiableAt ℝ (pendulumPotential 1 3) pendulumInitPos) ∧
      (∀ α : ℝ,
        IsContinuousHBVP pendulumStateWeightR pendulumWeightQ (pendulumStateTarget 2) α
            (pendulumRailStateDrift 1 1 3 1) (pendulumStateTarget 2) 4
            (fun _ ↦ pendulumStateTarget 2) (fun _ ↦ 0) (fun _ ↦ 0) ∧
          IsTauDiscreteHBVP pendulumStateWeightR pendulumWeightQ (pendulumStateTarget 2) α
            (pendulumRailStateDrift 1 1 3 1) (pendulumStateTarget 2) (1 / 5) (1 / 2) 20
            (fun _ ↦ pendulumStateTarget 2) (fun _ ↦ 0) (fun _ ↦ 0)) ∧
      mpAlphaThreshold 1 0 (1 / 5 : ℝ) = 1 / 100 ∧
      (mpEigFirst 1 0 (1 / 1000) (1 / 5) < 0 ∧ mpEigSecond 1 0 (1 / 1000) (1 / 5) < 0) ∧
      (mpEigFirst 1 0 (1 / 10000) (1 / 5) < 0 ∧ mpEigSecond 1 0 (1 / 10000) (1 / 5) < 0) := by
  have hm : (0 : ℝ) < 1 := zero_lt_one
  have hdt : (0 : ℝ) < 1 / 5 := by norm_num
  have hth : mpAlphaThreshold 1 0 (1 / 5 : ℝ) = 1 / 100 := by
    rw [mpAlphaThreshold_zero_drag]; norm_num
  refine ⟨⟨pendulumLength_initPos_pos, differentiableAt_pendulumPotential_initPos 1 3⟩,
    fun α ↦ isContinuousHBVP_and_isTauDiscreteHBVP_pendulumRail_upright one_ne_zero
      zero_lt_two (by norm_num) α 4 (1 / 5) (1 / 2) 20,
    hth,
    (mpEig_neg_iff_lt_mpAlphaThreshold hm le_rfl (by norm_num) hdt (by norm_num)).mpr
      (by rw [hth]; norm_num),
    (mpEig_neg_iff_lt_mpAlphaThreshold hm le_rfl (by norm_num) hdt (by norm_num)).mpr
      (by rw [hth]; norm_num)⟩

/-- Exact linearized state and control Jacobians of the rail-constrained inverted pendulum at the
Section 4 benchmark upright equilibrium `(m₁, m₂, k, l_o, a, y_t) = (1, 1, 1, 3, 1, 2)` (`l_o = 2 +
1 * 1 / 1 = 3`): horizontal control coupling `(0, 0) = 1`, kinematic velocity couplings
`(2, 6) = (3, 7) = 1`, unstable horizontal gravity-preload couplings `(6, 0) = -(1 / 2)` and
`(6, 2) = 1 / 2`, and vertical spring restoring stiffnesses `(7, 1) = 1` and `(7, 3) = -1`. -/
theorem pendulum_benchmark_upright_jacobian_witness (u : Fin 4 → ℝ) :
    pendulumRailStateDrift 1 1 3 1 (pendulumStateTarget 2) 0 = 0 ∧
      coordJacobian (fun w ↦ pendulumRailStateDrift 1 1 3 1 (pendulumStateTarget 2) w) u 0 0 = 1 ∧
      coordJacobian (fun z ↦ pendulumRailStateDrift 1 1 3 1 z 0)
        (pendulumStateTarget 2) 2 6 = 1 ∧
      coordJacobian (fun z ↦ pendulumRailStateDrift 1 1 3 1 z 0)
        (pendulumStateTarget 2) 3 7 = 1 ∧
      coordJacobian (fun z ↦ pendulumRailStateDrift 1 1 3 1 z 0)
        (pendulumStateTarget 2) 6 0 = -(1 / 2) ∧
      coordJacobian (fun z ↦ pendulumRailStateDrift 1 1 3 1 z 0)
        (pendulumStateTarget 2) 6 2 = 1 / 2 ∧
      coordJacobian (fun z ↦ pendulumRailStateDrift 1 1 3 1 z 0)
        (pendulumStateTarget 2) 7 1 = 1 ∧
      coordJacobian (fun z ↦ pendulumRailStateDrift 1 1 3 1 z 0)
        (pendulumStateTarget 2) 7 3 = -1 := by
  have hzero := pendulumRailStateDrift_upright_eq_zero (m₂ := 1) (k := 1) (l_o := 3) (a := 1)
    (y_t := 2) one_ne_zero zero_lt_two (by norm_num)
  have hctrl :
      coordJacobian (fun w ↦ pendulumRailStateDrift 1 1 3 1 (pendulumStateTarget 2) w) u 0 0 =
        1 := by
    rw [coordJacobian_pendulumRailStateDrift_control_apply]
    simp
  obtain ⟨h26, h37, h60, h62, h71, h73⟩ :=
    coordJacobian_pendulumRailStateDrift_state_upright_entries (m₂ := 1) (k := 1) (l_o := 3)
      (a := 1) (y_t := 2) one_ne_zero one_ne_zero zero_lt_two (by norm_num)
  refine ⟨hzero, hctrl, h26, h37, h60, h62, ?_, ?_⟩
  · rw [h71]; norm_num
  · rw [h73]; norm_num

end ConservativeScaling

end Papers.arxiv_2302_02464

end
