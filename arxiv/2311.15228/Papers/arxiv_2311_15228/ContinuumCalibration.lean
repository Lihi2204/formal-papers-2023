module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kalloniatis, Timothy
   McLennan-Smith, "Calibrating Coupling for Collaboration with Kuramoto", arXiv:2311.15228
   (v1), https://arxiv.org/abs/2311.15228v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15228.Models
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Continuum Self-Consistency, Team Coupling Calibration, and Star-Graph Span of Control

Formalization of Sections IV (Approach 3), V, and VI of Kalloniatis and McLennan-Smith
(`arXiv:2311.15228v1`), establishing the continuum Kuramoto mean-field bifurcation limit, the
calibrated coupling interval for human teams, and the analytical and concrete finite-network
span-of-control bounds for centralized leader-subordinate star organizations in Lean with standard
axioms:

1. **Continuum self-consistency and bifurcation limit**:
   `continuumSelfConsistencyEq`, the locked-population complex order-parameter integral identity
   `continuumOrderIntegral_eq_selfConsistency`, recovery of the critical coupling $K_c = 2 / (\pi
   g(0))$ from a nontrivial branch $r_n \to 0$ (`continuumCriticalCoupling_of_branch`), the
   continuum critical team size `continuumCriticalTeamSize` ($N_c = \frac{\pi g(0)}{2} \sigma$),
   exact linear self-consistency on the uniform distribution
   (`continuumSelfConsistency_uniform_eq`), and strict critical-size comparisons against the
   two-cluster slope and the centered truncated Gaussian distribution
   (`continuumCriticalTeamSize_uniform_lt_twoCluster`,
   `continuumCriticalTeamSize_uniform_lt_truncatedGaussian`).
2. **General team size scaling and coupling sensitivity**:
   `criticalTeamSize` ($N_c^{\mathrm{Team}} = \xi \sigma / w_{\max}$), agreement with the continuum
   uniform formula at $\xi = \pi / 4$ (`criticalTeamSize_uniform_factor`), and exact derivative
   $\partial N_c^{\mathrm{Team}} / \partial \sigma = \xi / w_{\max}$
   (`hasDerivAt_criticalTeamSize_sigma`, `hasDerivAt_criticalTeamSize_one`,
   `hasDerivAt_criticalTeamSize_uniform`).
3. **Calibrating coupling for teams**:
   equivalence between the empirical viable team-size range $5 \le N_c^{\mathrm{Team}} \le 8$ and
   the calibrated coupling ratio interval $5 / \xi \le \sigma / w_{\max} \le 8 / \xi$
   (`calibratedCouplingRatio_mem_Icc_iff`), together with exact calibration values at
   $N_c^{\mathrm{Team}} = 8$ (`calibratedCouplingRatio_at_eight`).
4. **Validation on centralized leader star graphs (span of control)**:
   `criticalLeadSize` ($N_c^{\mathrm{Lead}} = N_c^{\mathrm{Team}} / \xi + 1$), exact co-rotating
   equilibrium threshold on `leadGraph N` under quadratic degree-normalized coupling
   (`leadNetwork_isCoRotatingEquilibrium_iff`), zero-mean and calibrated critical leader-size
   characterizations (`leadNetwork_zeroMean_criticalSize_iff`,
   `leadNetwork_calibrated_criticalSize_iff`), analytical bounds $11 < N_c^{\mathrm{Lead}} < 12$ and
   $9 < N_c^{\mathrm{Lead}} < 14$ (`criticalLeadSize_uniform_at_eight_mem_Ioo`,
   `criticalLeadSize_uniform_Ioo_of_team_Icc`), concrete intended-domain synchronization on
   `leadGraph 11` and breakdown on `leadGraph 12` (`calibratedLead_eleven_synchronizes`,
   `calibratedLead_twelve_breaks`), and verification of the three empirical benchmark critical
   leader sizes inside $(9, 14)$ (`figure3_empirical_span_mem_Ioo`).

## Main declarations

- `Papers.arxiv_2311_15228.continuumSelfConsistencyEq`,
  `Papers.arxiv_2311_15228.continuumOrderIntegral_eq_selfConsistency`,
  `Papers.arxiv_2311_15228.continuumCriticalCoupling_of_branch`,
  `Papers.arxiv_2311_15228.continuumCriticalTeamSize`,
  `Papers.arxiv_2311_15228.continuumCriticalTeamSize_uniform`,
  `Papers.arxiv_2311_15228.continuumSelfConsistency_uniform_eq`,
  `Papers.arxiv_2311_15228.continuumCriticalTeamSize_uniform_lt_twoCluster`,
  `Papers.arxiv_2311_15228.continuumCriticalTeamSize_uniform_lt_truncatedGaussian`.
- `Papers.arxiv_2311_15228.criticalTeamSize`,
  `Papers.arxiv_2311_15228.criticalTeamSize_uniform_factor`,
  `Papers.arxiv_2311_15228.hasDerivAt_criticalTeamSize_sigma`,
  `Papers.arxiv_2311_15228.hasDerivAt_criticalTeamSize_one`,
  `Papers.arxiv_2311_15228.hasDerivAt_criticalTeamSize_uniform`.
- `Papers.arxiv_2311_15228.calibratedCouplingRatio_mem_Icc_iff`,
  `Papers.arxiv_2311_15228.calibratedCouplingRatio_at_eight`.
- `Papers.arxiv_2311_15228.criticalLeadSize`,
  `Papers.arxiv_2311_15228.leadNetwork_isCoRotatingEquilibrium_iff`,
  `Papers.arxiv_2311_15228.leadNetwork_zeroMean_criticalSize_iff`,
  `Papers.arxiv_2311_15228.leadNetwork_calibrated_criticalSize_iff`,
  `Papers.arxiv_2311_15228.criticalLeadSize_uniform_at_eight_mem_Ioo`,
  `Papers.arxiv_2311_15228.criticalLeadSize_uniform_Ioo_of_team_Icc`,
  `Papers.arxiv_2311_15228.calibratedLead_eleven_synchronizes`,
  `Papers.arxiv_2311_15228.calibratedLead_twelve_breaks`,
  `Papers.arxiv_2311_15228.figure3_empirical_span_mem_Ioo`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2311.15228v1`):
- Section IV (Approach 3), Eq. (14): `continuumSelfConsistencyEq`,
  `continuumOrderIntegral_eq_selfConsistency`, `continuumCriticalCoupling_of_branch`.
- Section IV (Approach 3), Eq. (15) & uniform/truncated-Gaussian comparisons:
  `continuumCriticalTeamSize`, `div_continuumCriticalTeamSize_eq`,
  `continuumCriticalTeamSize_uniform`, `continuumSelfConsistency_uniform_eq`,
  `continuumCriticalTeamSize_uniform_lt_twoCluster`,
  `continuumCriticalTeamSize_uniform_lt_truncatedGaussian`.
- Section IV, Eq. (16) & Figure 2(b): `criticalTeamSize`, `criticalTeamSize_uniform_factor`,
  `hasDerivAt_criticalTeamSize_sigma`, `hasDerivAt_criticalTeamSize_one`,
  `hasDerivAt_criticalTeamSize_uniform`.
- Section V, Eq. (17): `calibratedCouplingRatio_mem_Icc_iff`,
  `calibratedCouplingRatio_at_eight`.
- Section VI & Figure 3: `criticalLeadSize`, `leadNetwork_isCoRotatingEquilibrium_iff`,
  `leadNetwork_zeroMean_criticalSize_iff`, `leadNetwork_calibrated_criticalSize_iff`,
  `criticalLeadSize_uniform_at_eight_mem_Ioo`, `criticalLeadSize_uniform_Ioo_of_team_Icc`,
  `calibratedLead_eleven_synchronizes`, `calibratedLead_twelve_breaks`,
  `figure3_empirical_span_mem_Ioo`.

## Formalization Notes

None in Sections IV (Approach 3), V, or VI.
-/

@[expose] public section

namespace Papers.arxiv_2311_15228

/-! ### Continuum self-consistency and bifurcation limit -/

section ContinuumApproach

open PaperLib

/-- Continuum Kuramoto self-consistency fixed-point equation
$$
  r = K r \int_{-\pi / 2}^{\pi / 2} \cos^2\theta \, g(K r \sin\theta)\,d\theta
$$
for natural frequency probability density $g : \mathbb{R} \to \mathbb{R}$, effective coupling
strength $K$, and scalar order parameter $r$. -/
def continuumSelfConsistencyEq (g : ℝ → ℝ) (K r : ℝ) : Prop :=
  r = Dynamics.kuramotoSelfConsistency g K r

/-- Characterization of `continuumSelfConsistencyEq`. -/
@[simp]
theorem continuumSelfConsistencyEq_iff (g : ℝ → ℝ) (K r : ℝ) :
    continuumSelfConsistencyEq g K r ↔ r = Dynamics.kuramotoSelfConsistency g K r :=
  Iff.rfl

/-- The incoherent state $r = 0$ always solves `continuumSelfConsistencyEq`. -/
theorem continuumSelfConsistencyEq_zero (g : ℝ → ℝ) (K : ℝ) :
    continuumSelfConsistencyEq g K 0 := by
  simp [continuumSelfConsistencyEq_iff]

/-- Locked-population complex order-parameter integral identity: for an even, continuous natural
frequency density $g$ with $K > 0$ and $r > 0$, the complex order-parameter integral over locked
frequencies $\omega \in [-K r, K r]$ equals the real self-consistency operator
`Dynamics.kuramotoSelfConsistency g K r`. -/
theorem continuumOrderIntegral_eq_selfConsistency {g : ℝ → ℝ}
    (hg_even : Function.Even g) (hg_cont : Continuous g) {K r : ℝ}
    (hK : 0 < K) (hr : 0 < r) :
    (∫ ω in (-(K * r))..(K * r),
      Complex.exp (Complex.I * (Real.arcsin (ω / (K * r)) : ℂ)) * (g ω : ℂ)) =
      (Dynamics.kuramotoSelfConsistency g K r : ℂ) :=
  Dynamics.continuumOrderIntegral_eq_selfConsistency hg_even hg_cont hK hr

/-- Bifurcation threshold recovery as $r \to 0$: if $g$ is continuous at $0$ with $g(0) \neq 0$
and $r : \mathbb{N} \to \mathbb{R}$ is a sequence of nonzero solutions to
`continuumSelfConsistencyEq g K (r n)` converging to $0$, then
$K = \mathrm{kuramotoCriticalCoupling}\,g$. -/
theorem continuumCriticalCoupling_of_branch {g : ℝ → ℝ}
    (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0) {K : ℝ} {r : ℕ → ℝ}
    (hr_ne : ∀ n, r n ≠ 0) (hr_lim : Filter.Tendsto r Filter.atTop (nhds 0))
    (hbranch : ∀ n, continuumSelfConsistencyEq g K (r n)) :
    K = kuramotoCriticalCoupling g :=
  Dynamics.eq_kuramotoCriticalCoupling_of_tendsto hg hg0 hr_ne hr_lim
    (fun n ↦ (continuumSelfConsistencyEq_iff g K (r n)).mp (hbranch n))

/-- Continuum critical team size formula
$$
  N_c = \frac{\pi g(0)}{2} \sigma
$$
obtained by substituting $K_c = \sigma / N_c$ into $K_c = 2 / (\pi g(0))$. -/
noncomputable def continuumCriticalTeamSize (g : ℝ → ℝ) (σ : ℝ) : ℝ :=
  (Real.pi * g 0 / 2) * σ

/-- Definitional unfolding of `continuumCriticalTeamSize`. -/
theorem continuumCriticalTeamSize_def (g : ℝ → ℝ) (σ : ℝ) :
    continuumCriticalTeamSize g σ = (Real.pi * g 0 / 2) * σ :=
  rfl

/-- Positivity of `continuumCriticalTeamSize g σ` when $g(0) > 0$ and $\sigma > 0$. -/
theorem continuumCriticalTeamSize_pos {g : ℝ → ℝ} (hg : 0 < g 0) {σ : ℝ} (hσ : 0 < σ) :
    0 < continuumCriticalTeamSize g σ := by
  rw [continuumCriticalTeamSize_def]
  positivity

/-- Quotient relation $\sigma / N_c = K_c(g)$ between coupling $\sigma$, continuum critical team
size `continuumCriticalTeamSize g σ`, and continuum critical coupling `kuramotoCriticalCoupling g`
whenever $\sigma \neq 0$ and $g(0) \neq 0$. -/
theorem div_continuumCriticalTeamSize_eq {g : ℝ → ℝ} (hg0 : g 0 ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) :
    σ / continuumCriticalTeamSize g σ = kuramotoCriticalCoupling g := by
  rw [continuumCriticalTeamSize_def, kuramotoCriticalCoupling_eq_div]
  field_simp [hσ, hg0, Real.pi_ne_zero]

/-- Continuum critical team size for the centered uniform frequency distribution
$\mathcal{U}(-w_{\max}, w_{\max})$ with $w_{\max} > 0$:
$$
  N_c(g_{\mathrm{unif}}, \sigma) = \frac{\pi}{4} \frac{\sigma}{w_{\max}}.
$$ -/
theorem continuumCriticalTeamSize_uniform {wMax : ℝ} (hw : 0 < wMax) (σ : ℝ) :
    continuumCriticalTeamSize (uniformFrequencyPDF wMax) σ = (Real.pi / 4) * (σ / wMax) := by
  rw [continuumCriticalTeamSize_def, uniformFrequencyPDF_zero hw.le]
  field_simp [hw.ne']
  ring

/-- Exact linear self-consistency formula for the centered uniform frequency density
$\mathcal{U}(-w_{\max}, w_{\max})$ on the full-locking regime $0 \le K r \le w_{\max}$ with
$w_{\max} > 0$:
$$
  \Psi(g_{\mathrm{unif}}, K, r) = \frac{\pi K}{4 w_{\max}} r.
$$ -/
theorem continuumSelfConsistency_uniform_eq {wMax K r : ℝ} (hw : 0 < wMax)
    (hKr0 : 0 ≤ K * r) (hKrw : K * r ≤ wMax) :
    Dynamics.kuramotoSelfConsistency (uniformFrequencyPDF wMax) K r =
      (Real.pi * K / (4 * wMax)) * r :=
  Dynamics.kuramotoSelfConsistency_uniformFreqDensity hw hKr0 hKrw

/-- Non-vacuity bifurcation witness on the centered uniform frequency density: at
$K = \mathrm{kuramotoCriticalCoupling}\,(g_{\mathrm{unif}})$, there exists a strictly positive
sequence $r_n \to 0$ solving `continuumSelfConsistencyEq (uniformFrequencyPDF wMax) K (r n)`
whose limit recovers $K$. -/
theorem exists_continuum_bifurcation_branch_uniform {wMax : ℝ} (hw : 0 < wMax) :
    ∃ (K : ℝ) (r : ℕ → ℝ),
      (∀ n, 0 < r n) ∧
      Filter.Tendsto r Filter.atTop (nhds 0) ∧
      (∀ n, continuumSelfConsistencyEq (uniformFrequencyPDF wMax) K (r n)) ∧
      K = kuramotoCriticalCoupling (uniformFrequencyPDF wMax) := by
  obtain ⟨K, r, hr_pos, hr_lim, hfix, hK⟩ :=
    Dynamics.exists_continuum_bifurcation_branch_uniform hw
  refine ⟨K, r, hr_pos, hr_lim, fun n ↦ (continuumSelfConsistencyEq_iff _ K (r n)).mpr (hfix n),
    hK⟩

/-- Strict comparison between the continuum uniform critical team size
$(\pi / 4)(\sigma / w_{\max})$ and the two-cluster slope $\sigma / w_{\max}$ for $\sigma > 0$
and $w_{\max} > 0$, reflecting $\pi / 4 < 1$. -/
theorem continuumCriticalTeamSize_uniform_lt_twoCluster
    {σ wMax : ℝ} (hσ : 0 < σ) (hw : 0 < wMax) :
    continuumCriticalTeamSize (uniformFrequencyPDF wMax) σ < σ / wMax := by
  rw [continuumCriticalTeamSize_uniform hw]
  have hpi4 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_d2]
  have hratio : 0 < σ / wMax := div_pos hσ hw
  simpa only [one_mul] using mul_lt_mul_of_pos_right hpi4 hratio

/-- Strict comparison between continuum critical team sizes for the centered uniform distribution
and the centered truncated Gaussian distribution $t\mathcal{N}(0, s, -w_{\max}, w_{\max})$ for all
$s > 0$, $w_{\max} > 0$, and $\sigma > 0$. -/
theorem continuumCriticalTeamSize_uniform_lt_truncatedGaussian
    {s wMax σ : ℝ} (hs : 0 < s) (hw : 0 < wMax) (hσ : 0 < σ) :
    continuumCriticalTeamSize (uniformFrequencyPDF wMax) σ <
      continuumCriticalTeamSize (truncatedGaussianPDF s wMax) σ := by
  rw [continuumCriticalTeamSize_def, continuumCriticalTeamSize_def]
  have h0 : uniformFrequencyPDF wMax 0 < truncatedGaussianPDF s wMax 0 :=
    uniformFrequencyPDF_zero_lt_truncatedGaussianPDF_zero hs hw
  exact mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h0 Real.pi_pos) zero_lt_two) hσ

end ContinuumApproach

/-! ### General team size scaling and coupling sensitivity -/

section TeamScalingAndSensitivity

/-- General critical team size scaling law
$$
  N_c^{\mathrm{Team}} = \xi \frac{\sigma}{w_{\max}}
$$
parameterized by the distribution-dependent clustering factor $\xi$, coupling parameter $\sigma$,
and maximum frequency detuning $w_{\max}$. -/
noncomputable def criticalTeamSize (ξ σ wMax : ℝ) : ℝ :=
  ξ * (σ / wMax)

/-- Definitional unfolding of `criticalTeamSize`. -/
theorem criticalTeamSize_def (ξ σ wMax : ℝ) :
    criticalTeamSize ξ σ wMax = ξ * (σ / wMax) :=
  rfl

/-- Positivity of `criticalTeamSize ξ σ wMax` when $\xi > 0$, $\sigma > 0$, and $w_{\max} > 0$. -/
theorem criticalTeamSize_pos {ξ σ wMax : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ) (hw : 0 < wMax) :
    0 < criticalTeamSize ξ σ wMax := by
  rw [criticalTeamSize_def]
  positivity

/-- At $\xi = \pi / 4$ and $w_{\max} > 0$, `criticalTeamSize` agrees with the continuum critical
team size `continuumCriticalTeamSize` for the centered uniform distribution. -/
theorem criticalTeamSize_uniform_factor {wMax : ℝ} (hw : 0 < wMax) (σ : ℝ) :
    criticalTeamSize (Real.pi / 4) σ wMax =
      continuumCriticalTeamSize (uniformFrequencyPDF wMax) σ := by
  rw [criticalTeamSize_def, continuumCriticalTeamSize_uniform hw]

/-- Exact derivative $\partial N_c^{\mathrm{Team}} / \partial \sigma = \xi / w_{\max}$ of the
critical team size with respect to the coupling strength $\sigma$ when $w_{\max} \neq 0$. -/
theorem hasDerivAt_criticalTeamSize_sigma {ξ wMax : ℝ} (hw : wMax ≠ 0) (σ : ℝ) :
    HasDerivAt (fun σ ↦ criticalTeamSize ξ σ wMax) (ξ / wMax) σ := by
  have hdiv : HasDerivAt (fun σ ↦ σ / wMax)
      ((1 * wMax - σ * 0) / wMax ^ 2) σ :=
    (hasDerivAt_id' σ).div (hasDerivAt_const σ wMax) hw
  have hmul : HasDerivAt (fun σ ↦ criticalTeamSize ξ σ wMax)
      (ξ * ((1 * wMax - σ * 0) / wMax ^ 2)) σ := by
    simpa only [criticalTeamSize_def] using hdiv.const_mul ξ
  refine hmul.congr_deriv ?_
  field_simp [hw]
  ring

/-- Specialization of the coupling sensitivity
$\partial N_c^{\mathrm{Team}} / \partial \sigma = 1 / w_{\max}$ at unit clustering factor
$\xi = 1$ ($w_{\max} \neq 0$). -/
theorem hasDerivAt_criticalTeamSize_one {wMax : ℝ} (hw : wMax ≠ 0) (σ : ℝ) :
    HasDerivAt (fun σ ↦ criticalTeamSize 1 σ wMax) (1 / wMax) σ :=
  hasDerivAt_criticalTeamSize_sigma hw σ

/-- Specialization of the coupling sensitivity
$\partial N_c^{\mathrm{Team}} / \partial \sigma = \pi / (4 w_{\max})$ at the uniform continuum
factor $\xi = \pi / 4$ ($w_{\max} \neq 0$). -/
theorem hasDerivAt_criticalTeamSize_uniform {wMax : ℝ} (hw : wMax ≠ 0) (σ : ℝ) :
    HasDerivAt (fun σ ↦ criticalTeamSize (Real.pi / 4) σ wMax)
      (Real.pi / (4 * wMax)) σ :=
  (hasDerivAt_criticalTeamSize_sigma hw σ).congr_deriv (by ring)

end TeamScalingAndSensitivity

/-! ### Calibrating coupling for teams -/

section CouplingCalibration

/-- Equivalence between the empirical viable team-size range $N_c^{\mathrm{Team}} \in [5, 8]$ and
the calibrated dimensionless coupling interval $\sigma / w_{\max} \in [5 / \xi, 8 / \xi]$ for
$\xi > 0$ and $w_{\max} > 0$. -/
theorem calibratedCouplingRatio_mem_Icc_iff {ξ σ wMax : ℝ} (hξ : 0 < ξ) (hw : 0 < wMax) :
    criticalTeamSize ξ σ wMax ∈ Set.Icc 5 8 ↔ σ / wMax ∈ Set.Icc (5 / ξ) (8 / ξ) := by
  rw [criticalTeamSize_def, Set.mem_Icc, Set.mem_Icc]
  have hlo : 5 ≤ ξ * (σ / wMax) ↔ 5 / ξ ≤ σ / wMax := by
    rw [← mul_div_assoc, le_div_iff₀ hw]
    conv_rhs => rw [le_div_iff₀ hw, ← mul_div_right_comm, div_le_iff₀' hξ]
  have hhi : ξ * (σ / wMax) ≤ 8 ↔ σ / wMax ≤ 8 / ξ := by
    rw [← mul_div_assoc, div_le_iff₀ hw]
    conv_rhs => rw [div_le_iff₀ hw, ← mul_div_right_comm, le_div_iff₀' hξ]
  exact and_congr hlo hhi

/-- Inversion of `criticalTeamSize ξ σ wMax = NTeam` for $\xi > 0$ and $w_{\max} > 0$:
$\sigma / w_{\max} = N_{\mathrm{Team}} / \xi$. -/
theorem calibratedCouplingRatio_eq_div {ξ σ wMax NTeam : ℝ} (hξ : 0 < ξ) (hw : 0 < wMax)
    (h : criticalTeamSize ξ σ wMax = NTeam) :
    σ / wMax = NTeam / ξ := by
  rw [criticalTeamSize_def] at h
  rw [div_eq_div_iff hw.ne' hξ.ne']
  have hmul : ξ * σ = NTeam * wMax := by
    calc
      ξ * σ = ξ * (σ / wMax) * wMax := by field_simp [hw.ne']
      _ = NTeam * wMax := by rw [h]
  linarith

/-- Exact calibrated coupling ratio $\sigma / w_{\max} = 8 / \xi$ at the upper viable team size
$N_c^{\mathrm{Team}} = 8$ for $\xi > 0$ and $w_{\max} > 0$. -/
theorem calibratedCouplingRatio_at_eight {ξ σ wMax : ℝ} (hξ : 0 < ξ) (hw : 0 < wMax)
    (h : criticalTeamSize ξ σ wMax = 8) :
    σ / wMax = 8 / ξ :=
  calibratedCouplingRatio_eq_div hξ hw h

/-- Uniform continuum specialization ($\xi = \pi / 4$) at $N_c^{\mathrm{Team}} = 8$:
$\sigma / w_{\max} = 32 / \pi$ for $w_{\max} > 0$. -/
theorem calibratedCouplingRatio_uniform_at_eight {σ wMax : ℝ} (hw : 0 < wMax)
    (h : criticalTeamSize (Real.pi / 4) σ wMax = 8) :
    σ / wMax = 32 / Real.pi := by
  have hpi4 : (0 : ℝ) < Real.pi / 4 := by positivity
  rw [calibratedCouplingRatio_at_eight hpi4 hw h]
  ring

/-- Unit-slope specialization ($\xi = 1$) at $N_c^{\mathrm{Team}} = 8$:
$\sigma / w_{\max} = 8$ for $w_{\max} > 0$. -/
theorem calibratedCouplingRatio_one_at_eight {σ wMax : ℝ} (hw : 0 < wMax)
    (h : criticalTeamSize 1 σ wMax = 8) :
    σ / wMax = 8 := by
  simpa only [div_one] using calibratedCouplingRatio_at_eight zero_lt_one hw h

end CouplingCalibration

/-! ### Validation: span of control on star graphs -/

section SpanOfControlValidation

open PaperLib

/-- Analytical critical leader organizational size (span of control plus leader)
$$
  N_c^{\mathrm{Lead}} = \frac{N_c^{\mathrm{Team}}}{\xi} + 1
$$
obtained by substituting $\sigma / w_{\max} = N_c^{\mathrm{Team}} / \xi$ into the star-graph
synchronization threshold. -/
noncomputable def criticalLeadSize (NTeam ξ : ℝ) : ℝ :=
  NTeam / ξ + 1

/-- Definitional unfolding of `criticalLeadSize`. -/
theorem criticalLeadSize_def (NTeam ξ : ℝ) :
    criticalLeadSize NTeam ξ = NTeam / ξ + 1 :=
  rfl

/-- For any positive team size $N_{\mathrm{Team}} > 0$ and sub-unit clustering factor
$0 < \xi \le 1$, the critical leader organizational size strictly exceeds the critical team size:
$N_{\mathrm{Team}} < N_c^{\mathrm{Lead}}$. -/
theorem criticalTeamSize_lt_criticalLeadSize {NTeam ξ : ℝ}
    (hN : 0 < NTeam) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    NTeam < criticalLeadSize NTeam ξ := by
  rw [criticalLeadSize_def]
  have hle : NTeam ≤ NTeam / ξ := le_div_self hN.le hξ0 hξ1
  linarith

/-- Exact co-rotating equilibrium threshold on the centralized leader star graph `leadGraph N`
($N \ge 2$) under quadratic degree-normalized coupling `leadCoupling N σ` ($\sigma > 0$): a
co-rotating equilibrium exists if and only if every subordinate frequency $\omega_v$ ($v \neq 0$)
lies within $\sigma / (N - 1)$ of the ensemble mean frequency $\bar{\omega} = N^{-1}
\sum_{i=0}^{N-1} \omega_i$. -/
theorem leadNetwork_isCoRotatingEquilibrium_iff {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) {σ : ℝ} (hσ : 0 < σ) (ω : Fin N → ℝ) :
    let ωBar := (N : ℝ)⁻¹ * ∑ i : Fin N, ω i
    (∃ Ω ϕ, Dynamics.IsCoRotatingEquilibrium (leadGraph N) ω (leadCoupling N σ) Ω ϕ) ↔
      ∀ v : Fin N, v ≠ 0 → |ω v - ωBar| ≤ σ / (N - 1 : ℝ) := by
  have hσ_eq : leadCoupling N σ =
      Dynamics.quadraticDegreeCoupling (SimpleGraph.starGraph (0 : Fin N)) σ := by
    funext i j
    exact (quadraticCoupling_leadGraph_eq hN σ i j).symm
  rw [hσ_eq]
  simpa only [Fintype.card_fin] using
    Dynamics.exists_coRotatingEquilibrium_starGraph_quadratic_iff
      (0 : Fin N) (by simpa using hN) ω hσ

/-- Critical star-graph size threshold for zero-mean frequency configurations: for $N \ge 2$,
$\sigma > 0$, $w_{\max} > 0$, and $\omega : \mathrm{Fin}\,N \to \mathbb{R}$ with $\sum_{i=0}^{N-1}
\omega_i = 0$, $|\omega_v| \le w_{\max}$ for all $v \neq 0$, and $|\omega_v| = w_{\max}$ for some
subordinate $v \neq 0$, a co-rotating equilibrium exists on `leadGraph N` if and only if
$N \le \sigma / w_{\max} + 1$. -/
theorem leadNetwork_zeroMean_criticalSize_iff {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) {σ wMax : ℝ} (hσ : 0 < σ) (hw : 0 < wMax) (ω : Fin N → ℝ)
    (hsum : ∑ i : Fin N, ω i = 0)
    (hle : ∀ v : Fin N, v ≠ 0 → |ω v| ≤ wMax)
    (hmax : ∃ v : Fin N, v ≠ 0 ∧ |ω v| = wMax) :
    (∃ Ω ϕ, Dynamics.IsCoRotatingEquilibrium (leadGraph N) ω (leadCoupling N σ) Ω ϕ) ↔
      (N : ℝ) ≤ σ / wMax + 1 := by
  have hiff := leadNetwork_isCoRotatingEquilibrium_iff hN hσ ω
  dsimp only at hiff
  rw [hiff]
  simp only [hsum, mul_zero, sub_zero]
  have hNm1_pos : (0 : ℝ) < (N - 1 : ℝ) := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  constructor
  · intro hbound
    obtain ⟨v₀, hv₀_ne, hv₀_eq⟩ := hmax
    have hw_le : wMax ≤ σ / (N - 1 : ℝ) := by
      rw [← hv₀_eq]
      exact hbound v₀ hv₀_ne
    have hmul : wMax * (N - 1 : ℝ) ≤ σ := (le_div_iff₀ hNm1_pos).mp hw_le
    have hdiv : (N - 1 : ℝ) ≤ σ / wMax := (le_div_iff₀ hw).mpr (by linarith)
    linarith
  · intro hN_le v hv
    have hdiv : (N - 1 : ℝ) ≤ σ / wMax := by linarith
    have hmul : wMax * (N - 1 : ℝ) ≤ σ := by
      linarith [(le_div_iff₀ hw).mp hdiv]
    have hw_le : wMax ≤ σ / (N - 1 : ℝ) := (le_div_iff₀ hNm1_pos).mpr hmul
    exact (hle v hv).trans hw_le

/-- Calibrated span-of-control threshold on `leadGraph N`: under the hypotheses of
`leadNetwork_zeroMean_criticalSize_iff` together with $\xi > 0$ and `criticalTeamSize ξ σ wMax =
NTeam`, a co-rotating equilibrium exists if and only if
$N \le \mathrm{criticalLeadSize}\,N_{\mathrm{Team}}\,\xi$. -/
theorem leadNetwork_calibrated_criticalSize_iff {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) {ξ σ wMax NTeam : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ) (hw : 0 < wMax)
    (hcal : criticalTeamSize ξ σ wMax = NTeam) (ω : Fin N → ℝ)
    (hsum : ∑ i : Fin N, ω i = 0)
    (hle : ∀ v : Fin N, v ≠ 0 → |ω v| ≤ wMax)
    (hmax : ∃ v : Fin N, v ≠ 0 ∧ |ω v| = wMax) :
    (∃ Ω ϕ, Dynamics.IsCoRotatingEquilibrium (leadGraph N) ω (leadCoupling N σ) Ω ϕ) ↔
      (N : ℝ) ≤ criticalLeadSize NTeam ξ := by
  rw [leadNetwork_zeroMean_criticalSize_iff hN hσ hw ω hsum hle hmax,
    calibratedCouplingRatio_eq_div hξ hw hcal, criticalLeadSize_def]

/-- Sharp analytical enclosure $11 < N_c^{\mathrm{Lead}} < 12$ at $N_{\mathrm{Team}} = 8$ and
$\xi = \pi / 4$ via $3 < \pi < 3.15$. -/
theorem criticalLeadSize_uniform_at_eight_sharp :
    11 < criticalLeadSize 8 (Real.pi / 4) ∧ criticalLeadSize 8 (Real.pi / 4) < 12 := by
  rw [criticalLeadSize_def]
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have h10 : (10 : ℝ) < 8 / (Real.pi / 4) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h11 : 8 / (Real.pi / 4) < 11 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Analytical span-of-control enclosure $9 < N_c^{\mathrm{Lead}} < 14$ at $N_{\mathrm{Team}} = 8$
and $\xi = \pi / 4$. -/
theorem criticalLeadSize_uniform_at_eight_mem_Ioo :
    9 < criticalLeadSize 8 (Real.pi / 4) ∧ criticalLeadSize 8 (Real.pi / 4) < 14 := by
  obtain ⟨hlo, hhi⟩ := criticalLeadSize_uniform_at_eight_sharp
  exact ⟨by linarith, by linarith⟩

/-- Uniform analytical enclosure $9 < N_c^{\mathrm{Lead}}(N_{\mathrm{Team}}, \pi / 4) < 14$ across
all $N_{\mathrm{Team}} \in [7, 10]$ via $3.14 < \pi < 3.15$. -/
theorem criticalLeadSize_uniform_Ioo_of_team_Icc {NTeam : ℝ}
    (hN : NTeam ∈ Set.Icc (7 : ℝ) 10) :
    9 < criticalLeadSize NTeam (Real.pi / 4) ∧ criticalLeadSize NTeam (Real.pi / 4) < 14 := by
  obtain ⟨h7, h10⟩ := Set.mem_Icc.mp hN
  rw [criticalLeadSize_def]
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hlo : (8 : ℝ) < NTeam / (Real.pi / 4) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hhi : NTeam / (Real.pi / 4) < 13 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma gridFrequencies_unit_zeroMean_and_extreme {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (∑ i : Fin N, gridFrequencies N 1 i = 0) ∧
      (∀ v : Fin N, v ≠ 0 → |gridFrequencies N 1 v| ≤ 1) ∧
      (∃ v : Fin N, v ≠ 0 ∧ |gridFrequencies N 1 v| = 1) := by
  refine ⟨sum_gridFrequencies_eq_zero hN 1,
    fun v _ ↦ abs_le.mpr (gridFrequencies_mem_Icc hN zero_le_one v), ?_⟩
  refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
  · intro h
    have hval := congrArg Fin.val h
    rw [Fin.val_zero] at hval
    dsimp at hval
    omega
  · rw [gridFrequencies_last hN 1, abs_one]

/-- Any zero-mean frequency assignment on `leadGraph 11` (one leader and ten subordinates) with
subordinate frequencies in $[-1, 1]$ admits a co-rotating equilibrium at the calibrated coupling
$\sigma = 32 / \pi$. -/
theorem calibratedLead_eleven_synchronizes_of_bound {ω : Fin 11 → ℝ}
    (hsum : ∑ i : Fin 11, ω i = 0) (hle : ∀ v : Fin 11, v ≠ 0 → |ω v| ≤ 1) :
    ∃ Ω ϕ, Dynamics.IsCoRotatingEquilibrium (leadGraph 11) ω
      (leadCoupling 11 (32 / Real.pi)) Ω ϕ := by
  have hN : 2 ≤ 11 := by decide
  have hσ : (0 : ℝ) < 32 / Real.pi := by positivity
  have hiff := leadNetwork_isCoRotatingEquilibrium_iff hN hσ ω
  dsimp only at hiff
  rw [hiff]
  simp only [hsum, mul_zero, sub_zero]
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hone_le : (1 : ℝ) ≤ (32 / Real.pi) / (11 - 1 : ℝ) := by
    have h10 : (10 : ℝ) < 32 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]
      linarith
    linarith
  intro v hv
  exact (hle v hv).trans hone_le

/-- Concrete intended-domain synchronization witness on `leadGraph 11` (one leader and ten
subordinates, $11 \in (9, 14)$) with evenly spaced natural frequencies `gridFrequencies 11 1` at the
calibrated coupling $\sigma = 32 / \pi$ ($N_{\mathrm{Team}} = 8, \xi = \pi / 4, w_{\max} = 1$). -/
theorem calibratedLead_eleven_synchronizes :
    ∃ Ω ϕ, Dynamics.IsCoRotatingEquilibrium (leadGraph 11) (gridFrequencies 11 1)
      (leadCoupling 11 (32 / Real.pi)) Ω ϕ := by
  obtain ⟨hsum, hle, hmax⟩ := gridFrequencies_unit_zeroMean_and_extreme (N := 11) (by decide)
  have hcal : criticalTeamSize (Real.pi / 4) (32 / Real.pi) 1 = 8 := by
    rw [criticalTeamSize_def]
    field_simp [Real.pi_ne_zero]
    norm_num
  have hle11 : (11 : ℝ) ≤ criticalLeadSize 8 (Real.pi / 4) := by
    linarith [criticalLeadSize_uniform_at_eight_sharp.1]
  exact (leadNetwork_calibrated_criticalSize_iff (by decide) (by positivity) (by positivity)
    zero_lt_one hcal (gridFrequencies 11 1) hsum hle hmax).mpr hle11

/-- Any zero-mean frequency assignment on `leadGraph 12` (one leader and eleven subordinates)
having a subordinate with extreme frequency $|\omega_v| = 1$ admits no co-rotating equilibrium at
the calibrated coupling $\sigma = 32 / \pi$. -/
theorem calibratedLead_twelve_breaks_of_extreme {ω : Fin 12 → ℝ}
    (hsum : ∑ i : Fin 12, ω i = 0)
    (hex : ∃ v : Fin 12, v ≠ 0 ∧ |ω v| = 1) :
    ¬ ∃ Ω ϕ, Dynamics.IsCoRotatingEquilibrium (leadGraph 12) ω
      (leadCoupling 12 (32 / Real.pi)) Ω ϕ := by
  have hN : 2 ≤ 12 := by decide
  have hσ : (0 : ℝ) < 32 / Real.pi := by positivity
  have hiff := leadNetwork_isCoRotatingEquilibrium_iff hN hσ ω
  dsimp only at hiff
  rw [hiff]
  simp only [hsum, mul_zero, sub_zero]
  intro hbound
  obtain ⟨v, hv, hvv⟩ := hex
  have hle := hbound v hv
  rw [hvv] at hle
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have h11 : 32 / Real.pi < 11 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  linarith

/-- Concrete intended-domain synchronization breakdown witness on `leadGraph 12` (one leader and
eleven subordinates) with evenly spaced natural frequencies `gridFrequencies 12 1` (attaining
extreme leaf frequency $1$ at index $11$) at the calibrated coupling $\sigma = 32 / \pi$
($N_{\mathrm{Team}} = 8, \xi = \pi / 4, w_{\max} = 1$). -/
theorem calibratedLead_twelve_breaks :
    ¬ ∃ Ω ϕ, Dynamics.IsCoRotatingEquilibrium (leadGraph 12) (gridFrequencies 12 1)
      (leadCoupling 12 (32 / Real.pi)) Ω ϕ := by
  obtain ⟨hsum, hle, hmax⟩ := gridFrequencies_unit_zeroMean_and_extreme (N := 12) (by decide)
  have hcal : criticalTeamSize (Real.pi / 4) (32 / Real.pi) 1 = 8 := by
    rw [criticalTeamSize_def]
    field_simp [Real.pi_ne_zero]
    norm_num
  have hnot12 : ¬ ((12 : ℝ) ≤ criticalLeadSize 8 (Real.pi / 4)) :=
    not_le_of_gt criticalLeadSize_uniform_at_eight_sharp.2
  exact (leadNetwork_calibrated_criticalSize_iff (by decide) (by positivity) (by positivity)
    zero_lt_one hcal (gridFrequencies 12 1) hsum hle hmax).not.mpr hnot12

/-- Numerical benchmark critical leader sizes at $\bar{N}_c^{(\mathrm{Team})} = 8$ across the
three studied frequency distributions (grid $9.5 = 19/2$, uniform $13$, and truncated Gaussian
$13.55 = 271/20$) all lie strictly inside $(9, 14)$. -/
theorem figure3_empirical_span_mem_Ioo :
    (19 / 2 : ℝ) ∈ Set.Ioo (9 : ℝ) 14 ∧
      (13 : ℝ) ∈ Set.Ioo (9 : ℝ) 14 ∧
      (271 / 20 : ℝ) ∈ Set.Ioo (9 : ℝ) 14 := by
  norm_num

/-- Joint intended-domain calibration and validation witness: for $w_{\max} = 1$, $s = 3/4$, and
$\sigma = 32 / \pi$, (1) `uniformFrequencyPDF 1` and `truncatedGaussianPDF (3 / 4) 1` are normalized
even probability densities with $g_{\mathrm{unif}}(0) < g_{\mathrm{tN}}(0)$, (2) the uniform
continuum critical team size equals $8 \in [5, 8]$ with calibrated coupling ratio
$\sigma / w_{\max} = 32 / \pi \in [20 / \pi, 32 / \pi]$, (3) the analytical leader size
$N_c^{\mathrm{Lead}} = 32 / \pi + 1$ lies in $(9, 14)$, and (4) `leadGraph 11` with
`gridFrequencies 11 1` admits a co-rotating equilibrium while `leadGraph 12` with
`gridFrequencies 12 1` breaks synchronization. -/
theorem headline_teamToLead_calibration_witness :
    (∫ ω, uniformFrequencyPDF 1 ω = 1) ∧
    (∫ ω, truncatedGaussianPDF (3 / 4) 1 ω = 1) ∧
    (uniformFrequencyPDF 1 0 < truncatedGaussianPDF (3 / 4) 1 0) ∧
    (continuumCriticalTeamSize (uniformFrequencyPDF 1) (32 / Real.pi) = 8) ∧
    ((32 / Real.pi) / 1 ∈ Set.Icc (5 / (Real.pi / 4)) (8 / (Real.pi / 4))) ∧
    (criticalLeadSize 8 (Real.pi / 4) ∈ Set.Ioo (9 : ℝ) 14) ∧
    (∃ Ω ϕ, Dynamics.IsCoRotatingEquilibrium (leadGraph 11) (gridFrequencies 11 1)
      (leadCoupling 11 (32 / Real.pi)) Ω ϕ) ∧
    (¬ ∃ Ω ϕ, Dynamics.IsCoRotatingEquilibrium (leadGraph 12) (gridFrequencies 12 1)
      (leadCoupling 12 (32 / Real.pi)) Ω ϕ) := by
  have hunif : ∫ ω, uniformFrequencyPDF 1 ω = 1 :=
    integral_uniformFrequencyPDF_eq_one zero_lt_one
  have hgauss : ∫ ω, truncatedGaussianPDF (3 / 4) 1 ω = 1 :=
    integral_truncatedGaussianPDF_eq_one (3 / 4) zero_lt_one
  have hcmp : uniformFrequencyPDF 1 0 < truncatedGaussianPDF (3 / 4) 1 0 :=
    uniformFrequencyPDF_zero_lt_truncatedGaussianPDF_zero (by norm_num) zero_lt_one
  have hteam : continuumCriticalTeamSize (uniformFrequencyPDF 1) (32 / Real.pi) = 8 := by
    rw [continuumCriticalTeamSize_uniform zero_lt_one]
    field_simp [Real.pi_ne_zero]
    norm_num
  have hcal : criticalTeamSize (Real.pi / 4) (32 / Real.pi) 1 ∈ Set.Icc 5 8 := by
    rw [criticalTeamSize_uniform_factor zero_lt_one, hteam]
    norm_num
  have hratio : (32 / Real.pi) / 1 ∈ Set.Icc (5 / (Real.pi / 4)) (8 / (Real.pi / 4)) :=
    (calibratedCouplingRatio_mem_Icc_iff (by positivity) zero_lt_one).mp hcal
  exact ⟨hunif, hgauss, hcmp, hteam, hratio, criticalLeadSize_uniform_at_eight_mem_Ioo,
    calibratedLead_eleven_synchronizes, calibratedLead_twelve_breaks⟩

end SpanOfControlValidation

end Papers.arxiv_2311_15228

