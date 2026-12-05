module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasiia A. Emelianova, Vladimir I. Nekorkin,
   "Adaptation rules inducing synchronization of heterogeneous Kuramoto oscillator network with
   triadic couplings", arXiv:2311.06039 (v1), https://arxiv.org/abs/2311.06039v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06039.Model
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# Synchronization Metrics, Two-Cluster Order Parameters, and Chimera Bounds

This module formalizes the synchronization metrics and analytical cluster, chimera, and
common-frequency properties of Emelianova and Nekorkin (`arXiv:2311.06039v1`) under standard
Lean axioms:

1. **Finite-window and asymptotic pairwise coherence $R_{ij}$**: `windowPairwiseCoherence`,
   `HasAsymptoticPairwiseSync`, and `asymptoticPairwiseSync`, with nonnegativity, upper bound $1$,
   symmetry, unit coherence for phase-locked trajectories $\theta_i(t) - \theta_j(t) = \delta$,
   and zero asymptotic coherence for drifting trajectories $\omega_i t + \varphi_i$ when
   $\omega_i \ne \omega_j$.
2. **Binary synchronization matrix $\tilde{R}_{ij}$, link fraction $R_{\mathrm{link}}$, and
   element fraction $P_c$**: `binaryPairwiseSync`, `linkSyncFraction` on `SimpleGraph (Fin N)`,
   `literalPaperRLink`, and `syncElementFraction`, with $[0, 1]$ bounds, unit values in
   co-rotating synchronous states, and the $1/2$ counterexample on `⊤ : SimpleGraph (Fin 100)`.
3. **Discrete two-cluster order parameters, chimera states, and frequency sign**: exact
   evaluations $R_2 = 1$ and $R_1 = |2 N_0 / N - 1|$ for $\pi$-separated binary clusters (covering
   both rest/spiking $\{0, \pi\}$ and phase-shifted $\{\pi/2 - \beta, 3\pi/2 - \beta\}$ initial
   conditions), intermediate bounds $0 < P_c, R_{\mathrm{link}} < 1$ in chimera configurations vs.
   $P_c = R_{\mathrm{link}} = 0$ under injective effective frequencies, and the sign transition of
   $-(\Lambda / 2) \cos \beta$ across $\beta = 3\pi/2$.

## Main declarations

- `windowPairwiseCoherence`, `windowPairwiseCoherence_nonneg`, `windowPairwiseCoherence_symm`,
  `windowPairwiseCoherence_self`, `windowPairwiseCoherence_le_one`,
  `windowPairwiseCoherence_eq_one_of_sub_eq_const`.
- `HasAsymptoticPairwiseSync`, `asymptoticPairwiseSync`,
  `asymptoticPairwiseSync_eq_of_hasAsymptoticPairwiseSync`, `asymptoticPairwiseSync_symm`,
  `asymptoticPairwiseSync_self`, `hasAsymptoticPairwiseSync_one_of_sub_eq_const`,
  `asymptoticPairwiseSync_eq_one_of_sub_eq_const`,
  `hasAsymptoticPairwiseSync_zero_of_affine_ne`, `asymptoticPairwiseSync_eq_zero_of_affine_ne`.
- `binaryPairwiseSync`, `linkSyncFraction`, `literalPaperRLink`, `syncElementFraction`,
  `linkSyncFraction_nonneg`, `linkSyncFraction_le_one`, `syncElementFraction_nonneg`,
  `syncElementFraction_le_one`.
- `asymptoticPairwiseSync_coRotating`, `syncElementFraction_coRotating`,
  `linkSyncFraction_coRotating`, `literalPaperRLink_eq_half_linkSyncFraction`,
  `literalPaperRLink_le_half`, `literalPaperRLink_completeGraph_hundred_ne_one`.
- `harmonicOrderParam_two_of_twoCluster`, `harmonicOrderParam_one_of_twoCluster`,
  `harmonicOrderParam_two_of_binarySpikeRestInit`,
  `harmonicOrderParam_one_of_binarySpikeRestInit`,
  `harmonicOrderParam_two_of_phaseShiftedBinaryInit`,
  `harmonicOrderParam_one_of_phaseShiftedBinaryInit`, `syncElementFraction_chimera_eq`,
  `syncElementFraction_chimera_pos`, `syncElementFraction_chimera_lt_one`,
  `linkSyncFraction_completeGraph_chimera_pos`, `linkSyncFraction_completeGraph_chimera_lt_one`,
  `syncElementFraction_injective_freq_eq_zero`, `linkSyncFraction_injective_freq_eq_zero`.
- `adaptationFrequencyShift`, `adaptationFrequencyShift_pos_of_mem_Ioo`,
  `adaptationFrequencyShift_three_pi_div_two`, `adaptationFrequencyShift_neg_of_mem_Ioo`.

## Source correspondence

- Section 5 (`\label{sec:numerical}`, `aipsamp8.tex` lines 229–235, 264): definitions of $R_{ij}$,
  $\tilde{R}_{ij}$, $R_{\mathrm{link}}$, $P_c$, two-cluster $R_1, R_2$ behavior, chimera vs.
  desynchronized states, and common-frequency sign change.
- Section 7 (`\label{sec:conclusion}`, `aipsamp8.tex` line 292): phase-shifted binary initial
  conditions $\{\pi/2 - \beta, 3\pi/2 - \beta\}$.

## Formalization Notes

In `aipsamp8.tex` line 229, $R_{\mathrm{link}}$ is printed with an extra factor of $2$ in the
denominator (`literalPaperRLink`), which caps $R_{\mathrm{link}} \le 1/2$ and yields
$R_{\mathrm{link}} = 1/2 \ne 1$ in full synchronization on the $N = 100$ complete network; see
`literalPaperRLink_eq_half_linkSyncFraction`, `literalPaperRLink_completeGraph_hundred_ne_one`,
and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_06039

open Complex Real Finset Filter Topology

/-! ### Finite-window and asymptotic pairwise phase coherence -/

section PairwiseCoherence

/-- Finite-window pairwise phase coherence over $[T, T + \Delta t]$:
$$R_{ij}(T, \Delta t) = \left|\frac{1}{\Delta t} \int_T^{T + \Delta t}
  e^{i(\theta_i(t) - \theta_j(t))}\,dt\right|.$$ -/
noncomputable def windowPairwiseCoherence (θ_i θ_j : ℝ → ℝ) (T Δt : ℝ) : ℝ :=
  ‖((Δt : ℂ))⁻¹ * ∫ t in T..(T + Δt), Complex.exp (Complex.I * ((θ_i t - θ_j t : ℝ) : ℂ))‖

@[simp]
theorem windowPairwiseCoherence_apply (θ_i θ_j : ℝ → ℝ) (T Δt : ℝ) :
    windowPairwiseCoherence θ_i θ_j T Δt =
      ‖((Δt : ℂ))⁻¹ *
        ∫ t in T..(T + Δt), Complex.exp (Complex.I * ((θ_i t - θ_j t : ℝ) : ℂ))‖ := by
  rfl

/-- Finite-window pairwise phase coherence is nonnegative. -/
theorem windowPairwiseCoherence_nonneg (θ_i θ_j : ℝ → ℝ) (T Δt : ℝ) :
    0 ≤ windowPairwiseCoherence θ_i θ_j T Δt :=
  norm_nonneg _

/-- Finite-window pairwise phase coherence is symmetric in the two oscillator trajectories. -/
theorem windowPairwiseCoherence_symm (θ_i θ_j : ℝ → ℝ) (T Δt : ℝ) :
    windowPairwiseCoherence θ_i θ_j T Δt = windowPairwiseCoherence θ_j θ_i T Δt := by
  rw [windowPairwiseCoherence_apply, windowPairwiseCoherence_apply, norm_mul, norm_mul]
  congr 1
  have hconj :
      (∫ t in T..(T + Δt), Complex.exp (Complex.I * ((θ_j t - θ_i t : ℝ) : ℂ))) =
        starRingEnd ℂ
          (∫ t in T..(T + Δt), Complex.exp (Complex.I * ((θ_i t - θ_j t : ℝ) : ℂ))) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [hconj, Complex.norm_conj]

/-- When two oscillators have constant phase difference $\theta_i(t) - \theta_j(t) = \delta$,
their finite-window coherence equals $1$ on every positive window $\Delta t > 0$. -/
theorem windowPairwiseCoherence_eq_one_of_sub_eq_const {θ_i θ_j : ℝ → ℝ} {δ : ℝ}
    (hδ : ∀ t : ℝ, θ_i t - θ_j t = δ) (T : ℝ) {Δt : ℝ} (hΔt : 0 < Δt) :
    windowPairwiseCoherence θ_i θ_j T Δt = 1 := by
  rw [windowPairwiseCoherence_apply]
  have hint :
      (∫ t in T..(T + Δt), Complex.exp (Complex.I * ((θ_i t - θ_j t : ℝ) : ℂ))) =
        ((Δt : ℝ) : ℂ) * Complex.exp (Complex.I * (δ : ℂ)) := by
    have hfun :
        (fun t : ℝ ↦ Complex.exp (Complex.I * ((θ_i t - θ_j t : ℝ) : ℂ))) =
          fun _ ↦ Complex.exp (Complex.I * (δ : ℂ)) := by
      ext t
      rw [hδ t]
    rw [hfun, intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul]
  rw [hint, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hΔt.le,
    Complex.norm_exp_I_mul_ofReal, mul_one, inv_mul_cancel₀ hΔt.ne']

/-- Self-coherence of any phase trajectory equals $1$ on every positive window $\Delta t > 0$. -/
theorem windowPairwiseCoherence_self (θ_i : ℝ → ℝ) (T : ℝ) {Δt : ℝ} (hΔt : 0 < Δt) :
    windowPairwiseCoherence θ_i θ_i T Δt = 1 :=
  windowPairwiseCoherence_eq_one_of_sub_eq_const (fun t ↦ sub_self (θ_i t)) T hΔt

/-- Finite-window pairwise coherence is bounded above by $1$ on every positive window
$\Delta t > 0$. -/
theorem windowPairwiseCoherence_le_one (θ_i θ_j : ℝ → ℝ) (T : ℝ) {Δt : ℝ} (hΔt : 0 < Δt) :
    windowPairwiseCoherence θ_i θ_j T Δt ≤ 1 := by
  rw [windowPairwiseCoherence_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hΔt.le]
  have hint_le :
      ‖∫ t in T..(T + Δt), Complex.exp (Complex.I * ((θ_i t - θ_j t : ℝ) : ℂ))‖ ≤
        1 * |(T + Δt) - T| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦
      (Complex.norm_exp_I_mul_ofReal (θ_i t - θ_j t)).le
  rw [add_sub_cancel_left, abs_of_pos hΔt, one_mul] at hint_le
  calc
    Δt⁻¹ * ‖∫ t in T..(T + Δt), Complex.exp (Complex.I * ((θ_i t - θ_j t : ℝ) : ℂ))‖
      ≤ Δt⁻¹ * Δt := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hΔt.le)
    _ = 1 := inv_mul_cancel₀ hΔt.ne'

/-- Predicate asserting that the finite-window coherence $R_{ij}(T, \Delta t)$ converges to $r$
as $\Delta t \to +\infty$. -/
def HasAsymptoticPairwiseSync (θ_i θ_j : ℝ → ℝ) (T r : ℝ) : Prop :=
  Tendsto (fun Δt ↦ windowPairwiseCoherence θ_i θ_j T Δt) atTop (𝓝 r)

theorem hasAsymptoticPairwiseSync_iff (θ_i θ_j : ℝ → ℝ) (T r : ℝ) :
    HasAsymptoticPairwiseSync θ_i θ_j T r ↔
      Tendsto (fun Δt ↦ windowPairwiseCoherence θ_i θ_j T Δt) atTop (𝓝 r) := by
  rfl

/-- Asymptotic pairwise synchronization degree $R_{ij}$ defined as the limit as
$\Delta t \to +\infty$ of the finite-window coherence $R_{ij}(T, \Delta t)$. -/
noncomputable def asymptoticPairwiseSync {N : ℕ} (θ : ℝ → Fin N → ℝ) (T : ℝ) (i j : Fin N) : ℝ :=
  limUnder atTop (fun Δt ↦ windowPairwiseCoherence (fun t ↦ θ t i) (fun t ↦ θ t j) T Δt)

theorem asymptoticPairwiseSync_def {N : ℕ} (θ : ℝ → Fin N → ℝ) (T : ℝ) (i j : Fin N) :
    asymptoticPairwiseSync θ T i j =
      limUnder atTop (fun Δt ↦ windowPairwiseCoherence (fun t ↦ θ t i) (fun t ↦ θ t j) T Δt) := by
  rfl

/-- Whenever `HasAsymptoticPairwiseSync` holds with limit $r$, `asymptoticPairwiseSync` equals
$r$. -/
theorem asymptoticPairwiseSync_eq_of_hasAsymptoticPairwiseSync {N : ℕ} {θ : ℝ → Fin N → ℝ}
    {T r : ℝ} {i j : Fin N}
    (h : HasAsymptoticPairwiseSync (fun t ↦ θ t i) (fun t ↦ θ t j) T r) :
    asymptoticPairwiseSync θ T i j = r :=
  h.limUnder_eq

/-- Asymptotic pairwise synchronization degree is symmetric in the oscillator indices. -/
theorem asymptoticPairwiseSync_symm {N : ℕ} (θ : ℝ → Fin N → ℝ) (T : ℝ) (i j : Fin N) :
    asymptoticPairwiseSync θ T i j = asymptoticPairwiseSync θ T j i := by
  rw [asymptoticPairwiseSync_def, asymptoticPairwiseSync_def]
  congr 1
  ext Δt
  exact windowPairwiseCoherence_symm (fun t ↦ θ t i) (fun t ↦ θ t j) T Δt

/-- Every phase-locked pair $\theta_i(t) - \theta_j(t) = \delta$ has asymptotic pairwise
synchronization limit $1$. -/
theorem hasAsymptoticPairwiseSync_one_of_sub_eq_const {θ_i θ_j : ℝ → ℝ} {δ : ℝ}
    (hδ : ∀ t : ℝ, θ_i t - θ_j t = δ) (T : ℝ) :
    HasAsymptoticPairwiseSync θ_i θ_j T 1 := by
  rw [hasAsymptoticPairwiseSync_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Δt hΔt
  exact (windowPairwiseCoherence_eq_one_of_sub_eq_const hδ T hΔt).symm

/-- Every phase-locked pair $\theta_i(t) - \theta_j(t) = \delta$ satisfies $R_{ij} = 1$. -/
theorem asymptoticPairwiseSync_eq_one_of_sub_eq_const {N : ℕ} {θ : ℝ → Fin N → ℝ} {T δ : ℝ}
    {i j : Fin N} (hδ : ∀ t : ℝ, θ t i - θ t j = δ) :
    asymptoticPairwiseSync θ T i j = 1 :=
  asymptoticPairwiseSync_eq_of_hasAsymptoticPairwiseSync
    (hasAsymptoticPairwiseSync_one_of_sub_eq_const hδ T)

/-- Self-synchronization degree of every oscillator equals $1$. -/
theorem asymptoticPairwiseSync_self {N : ℕ} (θ : ℝ → Fin N → ℝ) (T : ℝ) (i : Fin N) :
    asymptoticPairwiseSync θ T i i = 1 :=
  asymptoticPairwiseSync_eq_one_of_sub_eq_const (fun t ↦ sub_self (θ t i))

/-- Two linearly drifting oscillators $\theta_i(t) = \omega_i t + \varphi_i$ and
$\theta_j(t) = \omega_j t + \varphi_j$ with distinct frequencies $\omega_i \ne \omega_j$ have
asymptotic pairwise synchronization limit $0$. -/
theorem hasAsymptoticPairwiseSync_zero_of_affine_ne {ω_i φ_i ω_j φ_j : ℝ}
    (hω : ω_i ≠ ω_j) (T : ℝ) :
    HasAsymptoticPairwiseSync (fun t ↦ ω_i * t + φ_i) (fun t ↦ ω_j * t + φ_j) T 0 := by
  rw [hasAsymptoticPairwiseSync_iff]
  set Δω : ℝ := ω_i - ω_j
  set Δφ : ℝ := φ_i - φ_j
  have hΔω : Δω ≠ 0 := sub_ne_zero.mpr hω
  have hΔω_c : (Complex.I * (Δω : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hΔω)
  have hint_bound : ∀ Δt : ℝ,
      ‖∫ t in T..(T + Δt),
        Complex.exp (Complex.I * (((ω_i * t + φ_i) - (ω_j * t + φ_j) : ℝ) : ℂ))‖ ≤
          2 / |Δω| := by
    intro Δt
    let F : ℝ → ℂ := fun t ↦
      (Complex.I * (Δω : ℂ))⁻¹ * Complex.exp (Complex.I * ((Δω * t + Δφ : ℝ) : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc T (T + Δt),
        HasDerivAt F
          (Complex.exp (Complex.I * (((ω_i * t + φ_i) - (ω_j * t + φ_j) : ℝ) : ℂ))) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((Δω * s + Δφ : ℝ) : ℂ))
          (Complex.I * (Δω : ℂ)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ Δω * s + Δφ) (Δω * 1) t :=
          ((hasDerivAt_id t).const_mul Δω).add_const Δφ
        have h2 : HasDerivAt (fun s : ℝ ↦ ((Δω * s + Δφ : ℝ) : ℂ)) ((Δω : ℂ)) t := by
          simpa [mul_one] using h1.ofReal_comp
        simpa using h2.const_mul Complex.I
      have hexp := (hlin.cexp).const_mul (Complex.I * (Δω : ℂ))⁻¹
      have harg : (ω_i * t + φ_i) - (ω_j * t + φ_j) = Δω * t + Δφ := by
        simp only [Δω, Δφ]
        ring
      convert hexp using 1
      rw [harg]
      field_simp [hΔω_c, Complex.ofReal_ne_zero.mpr hΔω]
    have hcont : Continuous fun t : ℝ ↦
        Complex.exp (Complex.I * (((ω_i * t + φ_i) - (ω_j * t + φ_j) : ℝ) : ℂ)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable T (T + Δt))]
    have hF_norm : ∀ s : ℝ, ‖F s‖ = |Δω|⁻¹ := fun s ↦ by
      simp only [F, norm_mul, norm_inv, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, mul_one]
    calc
      ‖F (T + Δt) - F T‖ ≤ ‖F (T + Δt)‖ + ‖F T‖ := norm_sub_le _ _
      _ = |Δω|⁻¹ + |Δω|⁻¹ := by rw [hF_norm, hF_norm]
      _ = 2 / |Δω| := by ring
  refine squeeze_zero' (g := fun Δt ↦ Δt⁻¹ * (2 / |Δω|)) ?_ ?_ ?_
  · exact Eventually.of_forall fun Δt ↦ windowPairwiseCoherence_nonneg _ _ T Δt
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Δt hΔt
    rw [windowPairwiseCoherence_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hΔt.le]
    exact mul_le_mul_of_nonneg_left (hint_bound Δt) (inv_nonneg.mpr hΔt.le)
  · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (2 / |Δω|)

/-- Two linearly drifting oscillators with distinct frequencies satisfy $R_{ij} = 0$. -/
theorem asymptoticPairwiseSync_eq_zero_of_affine_ne {N : ℕ} {ω φ : Fin N → ℝ} {i j : Fin N}
    (hω : ω i ≠ ω j) (T : ℝ) :
    asymptoticPairwiseSync (fun t k ↦ ω k * t + φ k) T i j = 0 :=
  asymptoticPairwiseSync_eq_of_hasAsymptoticPairwiseSync
    (hasAsymptoticPairwiseSync_zero_of_affine_ne hω T)

end PairwiseCoherence

/-! ### Binary synchronization matrix, link fraction $R_{\mathrm{link}}$, and $P_c$ -/

section NetworkSyncMetrics

/-- Binary pairwise synchronization indicator $\tilde{R}_{ij} = 1$ if $R_{ij} = 1$, and $0$
otherwise. -/
noncomputable def binaryPairwiseSync {N : ℕ} (R : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  by classical exact if R i j = 1 then 1 else 0

@[simp]
theorem binaryPairwiseSync_apply {N : ℕ} (R : Fin N → Fin N → ℝ) (i j : Fin N) :
    binaryPairwiseSync R i j = by classical exact if R i j = 1 then 1 else 0 := by
  rfl

theorem binaryPairwiseSync_eq_one_of_eq_one {N : ℕ} {R : Fin N → Fin N → ℝ} {i j : Fin N}
    (h : R i j = 1) :
    binaryPairwiseSync R i j = 1 := by
  classical
  simp [binaryPairwiseSync_apply, h]

theorem binaryPairwiseSync_eq_zero_of_ne_one {N : ℕ} {R : Fin N → Fin N → ℝ} {i j : Fin N}
    (h : R i j ≠ 1) :
    binaryPairwiseSync R i j = 0 := by
  classical
  simp [binaryPairwiseSync_apply, h]

theorem binaryPairwiseSync_nonneg {N : ℕ} (R : Fin N → Fin N → ℝ) (i j : Fin N) :
    0 ≤ binaryPairwiseSync R i j := by
  classical
  rw [binaryPairwiseSync_apply]
  split_ifs <;> norm_num

theorem binaryPairwiseSync_le_one {N : ℕ} (R : Fin N → Fin N → ℝ) (i j : Fin N) :
    binaryPairwiseSync R i j ≤ 1 := by
  classical
  rw [binaryPairwiseSync_apply]
  split_ifs <;> norm_num

/-- Normalized proportion of synchronized connected oscillator pairs on a graph $G$:
$$R_{\mathrm{link}} = \frac{\sum_{i,j=1}^N A_{ij} \tilde{R}_{ij}}{\sum_{i,j=1}^N A_{ij}},$$
where $A_{ij}$ is the adjacency matrix of $G$ (so $\sum_{i,j} A_{ij} = 2 |E(G)|$). -/
noncomputable def linkSyncFraction {N : ℕ} (G : SimpleGraph (Fin N))
    (R : Fin N → Fin N → ℝ) : ℝ := by
  classical
  exact (∑ i : Fin N, ∑ j : Fin N, G.adjMatrix ℝ i j * binaryPairwiseSync R i j) /
    (∑ i : Fin N, ∑ j : Fin N, G.adjMatrix ℝ i j)

/-- Literal displayed formula for $R_{\mathrm{link}}$ in Section 5 (`aipsamp8.tex` line 229),
which carries an extra factor of $2$ in the denominator relative to the normalized edge
proportion. -/
noncomputable def literalPaperRLink {N : ℕ} (G : SimpleGraph (Fin N))
    (R : Fin N → Fin N → ℝ) : ℝ := by
  classical
  exact (∑ i : Fin N, ∑ j : Fin N, G.adjMatrix ℝ i j * binaryPairwiseSync R i j) /
    (2 * ∑ i : Fin N, ∑ j : Fin N, G.adjMatrix ℝ i j)

/-- Proportion of network elements synchronized with at least one other oscillator ($N \ge 2$):
$$P_c = \frac{1}{N} \sum_{j=1}^N \max_{i \ne j} \tilde{R}_{ij}.$$ -/
noncomputable def syncElementFraction {N : ℕ} (hN : 1 < N) (R : Fin N → Fin N → ℝ) : ℝ :=
  ((N : ℝ))⁻¹ * ∑ j : Fin N,
    (Finset.univ.erase j).sup' (by
      rcases Fintype.exists_ne_of_one_lt_card (by simpa using hN) j with ⟨i, hij⟩
      exact ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩)
      (fun i ↦ binaryPairwiseSync R i j)

private lemma adjMatrix_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i j : Fin N) :
    0 ≤ G.adjMatrix ℝ i j := by
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

/-- Normalized link synchronization fraction $R_{\mathrm{link}}$ is nonnegative. -/
theorem linkSyncFraction_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) (R : Fin N → Fin N → ℝ) :
    0 ≤ linkSyncFraction G R := by
  classical
  unfold linkSyncFraction
  refine div_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    exact mul_nonneg (adjMatrix_nonneg G i j) (binaryPairwiseSync_nonneg R i j)
  · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ adjMatrix_nonneg G i j

/-- Normalized link synchronization fraction $R_{\mathrm{link}}$ is bounded above by $1$. -/
theorem linkSyncFraction_le_one {N : ℕ} (G : SimpleGraph (Fin N)) (R : Fin N → Fin N → ℝ) :
    linkSyncFraction G R ≤ 1 := by
  classical
  unfold linkSyncFraction
  have hden_nonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, G.adjMatrix ℝ i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ adjMatrix_nonneg G i j
  have hnum_le :
      (∑ i : Fin N, ∑ j : Fin N, G.adjMatrix ℝ i j * binaryPairwiseSync R i j) ≤
        ∑ i : Fin N, ∑ j : Fin N, G.adjMatrix ℝ i j := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    calc
      G.adjMatrix ℝ i j * binaryPairwiseSync R i j
        ≤ G.adjMatrix ℝ i j * 1 :=
          mul_le_mul_of_nonneg_left (binaryPairwiseSync_le_one R i j) (adjMatrix_nonneg G i j)
      _ = G.adjMatrix ℝ i j := mul_one _
  rcases eq_or_lt_of_le hden_nonneg with hzero | hpos
  · rw [← hzero, div_zero]
    norm_num
  · exact (div_le_one hpos).mpr hnum_le

/-- Synchronized-element fraction $P_c$ is nonnegative. -/
theorem syncElementFraction_nonneg {N : ℕ} (hN : 1 < N) (R : Fin N → Fin N → ℝ) :
    0 ≤ syncElementFraction hN R := by
  dsimp [syncElementFraction]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) ?_
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rcases Fintype.exists_ne_of_one_lt_card (by simpa using hN) j with ⟨i, hij⟩
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  exact le_trans (binaryPairwiseSync_nonneg R i j)
    (Finset.le_sup' (fun k ↦ binaryPairwiseSync R k j) hi)

/-- Synchronized-element fraction $P_c$ is bounded above by $1$. -/
theorem syncElementFraction_le_one {N : ℕ} (hN : 1 < N) (R : Fin N → Fin N → ℝ) :
    syncElementFraction hN R ≤ 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hN)
  dsimp [syncElementFraction]
  have hsum_le :
      (∑ j : Fin N,
        (Finset.univ.erase j).sup' (by
          rcases Fintype.exists_ne_of_one_lt_card (by simpa using hN) j with ⟨i, hij⟩
          exact ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩)
          (fun i ↦ binaryPairwiseSync R i j)) ≤ (N : ℝ) := by
    calc
      (∑ j : Fin N, _) ≤ ∑ _j : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Finset.sup'_le_iff]
        intro i _
        exact binaryPairwiseSync_le_one R i j
      _ = (N : ℝ) := by simp
  calc
    ((N : ℝ))⁻¹ * _ ≤ ((N : ℝ))⁻¹ * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
    _ = 1 := inv_mul_cancel₀ hN_pos.ne'

/-- In any co-rotating synchronous state $\theta_k(t) = \Omega t + \varphi_k$, every pair of
oscillators has asymptotic pairwise synchronization degree $R_{ij} = 1$. -/
theorem asymptoticPairwiseSync_coRotating {N : ℕ} (Ω : ℝ) (φ : Fin N → ℝ) (T : ℝ) (i j : Fin N) :
    asymptoticPairwiseSync (fun t k ↦ Ω * t + φ k) T i j = 1 := by
  refine asymptoticPairwiseSync_eq_one_of_sub_eq_const (δ := φ i - φ j) fun t ↦ ?_
  ring

/-- In any co-rotating synchronous state $\theta_k(t) = \Omega t + \varphi_k$ ($N \ge 2$), the
synchronized-element fraction equals $P_c = 1$. -/
theorem syncElementFraction_coRotating {N : ℕ} (hN : 1 < N) (Ω : ℝ) (φ : Fin N → ℝ) (T : ℝ) :
    syncElementFraction hN (asymptoticPairwiseSync (fun t k ↦ Ω * t + φ k) T) = 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hN)
  dsimp [syncElementFraction]
  have hterm : ∀ j : Fin N,
      (Finset.univ.erase j).sup' (by
        rcases Fintype.exists_ne_of_one_lt_card (by simpa using hN) j with ⟨i, hij⟩
        exact ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩)
        (fun i ↦
          binaryPairwiseSync (asymptoticPairwiseSync (fun t k ↦ Ω * t + φ k) T) i j) = 1 := by
    intro j
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      exact binaryPairwiseSync_le_one _ i j
    · rcases Fintype.exists_ne_of_one_lt_card (by simpa using hN) j with ⟨i, hij⟩
      have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      have hsync :
          binaryPairwiseSync (asymptoticPairwiseSync (fun t k ↦ Ω * t + φ k) T) i j = 1 :=
        binaryPairwiseSync_eq_one_of_eq_one (asymptoticPairwiseSync_coRotating Ω φ T i j)
      rw [← hsync]
      exact Finset.le_sup' (fun k ↦ binaryPairwiseSync _ k j) hi
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hN_pos.ne'

/-- In any co-rotating synchronous state $\theta_k(t) = \Omega t + \varphi_k$ on a graph $G$ with
at least one edge, the normalized link synchronization fraction equals $R_{\mathrm{link}} = 1$. -/
theorem linkSyncFraction_coRotating {N : ℕ} {G : SimpleGraph (Fin N)}
    (hG : ∃ i j : Fin N, G.Adj i j) (Ω : ℝ) (φ : Fin N → ℝ) (T : ℝ) :
    linkSyncFraction G (asymptoticPairwiseSync (fun t k ↦ Ω * t + φ k) T) = 1 := by
  classical
  unfold linkSyncFraction
  have hnum :
      (∑ i : Fin N, ∑ j : Fin N,
        G.adjMatrix ℝ i j *
          binaryPairwiseSync (asymptoticPairwiseSync (fun t k ↦ Ω * t + φ k) T) i j) =
      ∑ i : Fin N, ∑ j : Fin N, G.adjMatrix ℝ i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [binaryPairwiseSync_eq_one_of_eq_one (asymptoticPairwiseSync_coRotating Ω φ T i j),
      mul_one]
  rcases hG with ⟨i₀, j₀, hadj⟩
  have hden_pos : 0 < ∑ i : Fin N, ∑ j : Fin N, G.adjMatrix ℝ i j := by
    have hterm_pos : 0 < G.adjMatrix ℝ i₀ j₀ := by
      simp [SimpleGraph.adjMatrix_apply, hadj]
    have hinner_pos : 0 < ∑ j : Fin N, G.adjMatrix ℝ i₀ j :=
      Finset.sum_pos' (fun j _ ↦ adjMatrix_nonneg G i₀ j) ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩
    exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ adjMatrix_nonneg G i j)
      ⟨i₀, Finset.mem_univ i₀, hinner_pos⟩
  rw [hnum, div_self hden_pos.ne']

/-- The literal displayed formula `literalPaperRLink` equals exactly one half of the normalized
link synchronization proportion `linkSyncFraction`. -/
theorem literalPaperRLink_eq_half_linkSyncFraction {N : ℕ} (G : SimpleGraph (Fin N))
    (R : Fin N → Fin N → ℝ) :
    literalPaperRLink G R = (1 / 2) * linkSyncFraction G R := by
  classical
  unfold literalPaperRLink linkSyncFraction
  ring

/-- Because of the extra factor of $2$ in its denominator, `literalPaperRLink` can never exceed
$1/2$ on any graph or synchronization matrix. -/
theorem literalPaperRLink_le_half {N : ℕ} (G : SimpleGraph (Fin N)) (R : Fin N → Fin N → ℝ) :
    literalPaperRLink G R ≤ 1 / 2 := by
  rw [literalPaperRLink_eq_half_linkSyncFraction]
  linarith [linkSyncFraction_le_one G R]

/-- At the benchmark network size $N = 100$ on `⊤ : SimpleGraph (Fin 100)`, `literalPaperRLink`
can never equal $1$ (and equals $1/2$ in full synchronization, whereas `linkSyncFraction` equals
$1$). -/
theorem literalPaperRLink_completeGraph_hundred_ne_one (R : Fin 100 → Fin 100 → ℝ) :
    literalPaperRLink (⊤ : SimpleGraph (Fin 100)) R ≠ 1 := by
  linarith [literalPaperRLink_le_half (⊤ : SimpleGraph (Fin 100)) R]

end NetworkSyncMetrics

/-! ### Discrete two-cluster order parameters, chimera bounds, and frequency sign -/

section TwoClusterAndChimera

/-- For any discrete two-cluster configuration $\varphi_j \in \{\theta_0, \theta_0 + \pi\}$ with
$N > 0$, the second-harmonic scalar order parameter equals $R_2 = 1$ identically, independent of
the cluster sizes. -/
theorem harmonicOrderParam_two_of_twoCluster {N : ℕ} (hN : 0 < N) (θ₀ : ℝ) {φ : Fin N → ℝ}
    (hφ : ∀ j : Fin N, φ j = θ₀ ∨ φ j = θ₀ + Real.pi) :
    harmonicOrderParam N 2 φ = 1 := by
  classical
  let σ : Fin N → ℤ := fun j ↦ if φ j = θ₀ then 0 else 1
  have hshift : φ = fun j ↦ θ₀ + (σ j : ℝ) * Real.pi := by
    ext j
    rcases hφ j with hj | hj <;> simp [σ, hj]
  rw [hshift, harmonicOrderParam_two_add_int_mul_pi, harmonicOrderParam_def,
    harmonicMeanField_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN_c : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_ne
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hinv : (((N : ℝ) : ℂ))⁻¹ * (N : ℂ) = 1 := by simpa using inv_mul_cancel₀ hN_c
  rw [hinv, one_mul]
  exact Complex.norm_exp_I_mul_ofReal _

/-- For any discrete two-cluster configuration $\varphi_j \in \{\theta_0, \theta_0 + \pi\}$
($N > 0$) with $N_0 = |\{j : \varphi_j = \theta_0\}|$, the first-harmonic order parameter equals
$$R_1 = \left|2 \frac{N_0}{N} - 1\right|.$$ -/
theorem harmonicOrderParam_one_of_twoCluster {N : ℕ} (hN : 0 < N) (θ₀ : ℝ) {φ : Fin N → ℝ}
    (hφ : ∀ j : Fin N, φ j = θ₀ ∨ φ j = θ₀ + Real.pi) :
    harmonicOrderParam N 1 φ =
      |2 * (((Finset.univ.filter (fun j : Fin N ↦ φ j = θ₀)).card : ℝ) / (N : ℝ)) - 1| := by
  classical
  let S₀ : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ φ j = θ₀)
  let S₁ : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ ¬φ j = θ₀)
  have hcard_sum : S₀.card + S₁.card = N := by
    simpa [S₀, S₁] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j : Fin N ↦ φ j = θ₀)
  have hsum_split :
      (∑ j : Fin N, Complex.exp (Complex.I * (((1 : ℕ) : ℝ) * φ j : ℝ))) =
        ((S₀.card : ℂ) - (S₁.card : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ φ j = θ₀)]
    have hsum₀ :
        (∑ j ∈ S₀, Complex.exp (Complex.I * (((1 : ℕ) : ℝ) * φ j : ℝ))) =
          (S₀.card : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) := by
      have hterm : ∀ j ∈ S₀,
          Complex.exp (Complex.I * (((1 : ℕ) : ℝ) * φ j : ℝ)) =
            Complex.exp (Complex.I * (θ₀ : ℂ)) := fun j hj ↦ by
        rw [(Finset.mem_filter.mp hj).2]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hsum₁ :
        (∑ j ∈ S₁, Complex.exp (Complex.I * (((1 : ℕ) : ℝ) * φ j : ℝ))) =
          -(S₁.card : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) := by
      have hterm : ∀ j ∈ S₁,
          Complex.exp (Complex.I * (((1 : ℕ) : ℝ) * φ j : ℝ)) =
            -Complex.exp (Complex.I * (θ₀ : ℂ)) := fun j hj ↦ by
        rw [(hφ j).resolve_left (Finset.mem_filter.mp hj).2]
        have hexp :
            Complex.I * (((1 : ℕ) : ℝ) * (θ₀ + Real.pi) : ℝ) =
              Complex.I * (θ₀ : ℂ) + (Real.pi : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    change (∑ j ∈ S₀, _) + (∑ j ∈ S₁, _) = _
    rw [hsum₀, hsum₁]
    ring
  rw [harmonicOrderParam_def, harmonicMeanField_def, hsum_split]
  have hreal_coeff :
      ((N : ℝ)⁻¹ : ℂ) * ((S₀.card : ℂ) - (S₁.card : ℂ)) =
        ((2 * ((S₀.card : ℝ) / (N : ℝ)) - 1 : ℝ) : ℂ) := by
    have hcard_c : (S₁.card : ℂ) = (N : ℂ) - (S₀.card : ℂ) := by
      have hcast : (S₀.card : ℂ) + (S₁.card : ℂ) = (N : ℂ) := by exact_mod_cast hcard_sum
      linear_combination hcast
    have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    push_cast
    rw [hcard_c]
    field_simp [hN_c]
    ring
  rw [← mul_assoc, hreal_coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Under the binary rest/spiking initial condition `IsBinarySpikeRestInit`, $R_2 = 1$ for
every $N > 0$. -/
theorem harmonicOrderParam_two_of_binarySpikeRestInit {N : ℕ} (hN : 0 < N)
    {θ₀ : Fin N → ℝ} {κ₀ : Fin N → Fin N → Fin N → ℝ} (hinit : IsBinarySpikeRestInit N θ₀ κ₀) :
    harmonicOrderParam N 2 θ₀ = 1 :=
  harmonicOrderParam_two_of_twoCluster hN 0 fun j ↦ by
    rcases (isBinarySpikeRestInit_iff N θ₀ κ₀).mp hinit |>.1 j with hj | hj
    · exact Or.inl hj
    · exact Or.inr (by linarith)

/-- Under the binary rest/spiking initial condition `IsBinarySpikeRestInit`,
$R_1 = |2 N_0 / N - 1|$ where $N_0$ is the number of oscillators starting at $0$. -/
theorem harmonicOrderParam_one_of_binarySpikeRestInit {N : ℕ} (hN : 0 < N)
    {θ₀ : Fin N → ℝ} {κ₀ : Fin N → Fin N → Fin N → ℝ} (hinit : IsBinarySpikeRestInit N θ₀ κ₀) :
    harmonicOrderParam N 1 θ₀ =
      |2 * (((Finset.univ.filter (fun j : Fin N ↦ θ₀ j = 0)).card : ℝ) / (N : ℝ)) - 1| :=
  harmonicOrderParam_one_of_twoCluster hN 0 fun j ↦ by
    rcases (isBinarySpikeRestInit_iff N θ₀ κ₀).mp hinit |>.1 j with hj | hj
    · exact Or.inl hj
    · exact Or.inr (by linarith)

/-- Under the phase-shifted binary initial condition `IsPhaseShiftedBinaryInit`, $R_2 = 1$ for
every $N > 0$ and $\beta$. -/
theorem harmonicOrderParam_two_of_phaseShiftedBinaryInit {N : ℕ} (hN : 0 < N) (β : ℝ)
    {θ₀ : Fin N → ℝ} {κ₀ : Fin N → Fin N → Fin N → ℝ}
    (hinit : IsPhaseShiftedBinaryInit N β θ₀ κ₀) :
    harmonicOrderParam N 2 θ₀ = 1 :=
  harmonicOrderParam_two_of_twoCluster hN (Real.pi / 2 - β) fun j ↦ by
    rcases (isPhaseShiftedBinaryInit_iff N β θ₀ κ₀).mp hinit |>.1 j with hj | hj
    · exact Or.inl hj
    · exact Or.inr (by linarith)

/-- Under the phase-shifted binary initial condition `IsPhaseShiftedBinaryInit`,
$R_1 = |2 N_0 / N - 1|$ where $N_0$ is the number of oscillators starting at $\pi / 2 - \beta$. -/
theorem harmonicOrderParam_one_of_phaseShiftedBinaryInit {N : ℕ} (hN : 0 < N) (β : ℝ)
    {θ₀ : Fin N → ℝ} {κ₀ : Fin N → Fin N → Fin N → ℝ}
    (hinit : IsPhaseShiftedBinaryInit N β θ₀ κ₀) :
    harmonicOrderParam N 1 θ₀ =
      |2 * (((Finset.univ.filter (fun j : Fin N ↦ θ₀ j = Real.pi / 2 - β)).card : ℝ) /
        (N : ℝ)) - 1| :=
  harmonicOrderParam_one_of_twoCluster hN (Real.pi / 2 - β) fun j ↦ by
    rcases (isPhaseShiftedBinaryInit_iff N β θ₀ κ₀).mp hinit |>.1 j with hj | hj
    · exact Or.inl hj
    · exact Or.inr (by linarith)

/-- In a chimera configuration where a synchronized subgroup $S \subsetneq \mathrm{Fin}\,N$ with
$|S| \ge 2$ shares a common frequency $\Omega$ while all oscillators outside $S$ drift at
pairwise distinct frequencies different from $\Omega$, the synchronized-element fraction equals
$P_c = |S|/N$. -/
theorem syncElementFraction_chimera_eq {N : ℕ} (hN : 1 < N) {S : Finset (Fin N)}
    (hS_card : 2 ≤ S.card) {ωEff φ : Fin N → ℝ} {Ω : ℝ}
    (hS_sync : ∀ i ∈ S, ωEff i = Ω) (hS_out : ∀ i ∉ S, ωEff i ≠ Ω)
    (hS_inj : ∀ i ∉ S, ∀ j ∉ S, i ≠ j → ωEff i ≠ ωEff j) (T : ℝ) :
    syncElementFraction hN (asymptoticPairwiseSync (fun t k ↦ ωEff k * t + φ k) T) =
      (S.card : ℝ) / (N : ℝ) := by
  let θ : ℝ → Fin N → ℝ := fun t k ↦ ωEff k * t + φ k
  have hR_in : ∀ {i j : Fin N}, i ∈ S → j ∈ S → asymptoticPairwiseSync θ T i j = 1 := by
    intro i j hi hj
    refine asymptoticPairwiseSync_eq_one_of_sub_eq_const (δ := φ i - φ j) fun t ↦ ?_
    simp only [θ, hS_sync i hi, hS_sync j hj]
    ring
  have hR_out : ∀ {i j : Fin N}, j ∉ S → i ≠ j → asymptoticPairwiseSync θ T i j = 0 := by
    intro i j hj hij
    by_cases hi : i ∈ S
    · exact asymptoticPairwiseSync_eq_zero_of_affine_ne
        (by rw [hS_sync i hi]; exact (hS_out j hj).symm) T
    · exact asymptoticPairwiseSync_eq_zero_of_affine_ne (hS_inj i hi j hj hij) T
  have hsup_in : ∀ j ∈ S,
      (Finset.univ.erase j).sup' (by
        rcases Fintype.exists_ne_of_one_lt_card (by simpa using hN) j with ⟨i, hij⟩
        exact ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩)
        (fun i ↦ binaryPairwiseSync (asymptoticPairwiseSync θ T) i j) = 1 := by
    intro j hj
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      exact binaryPairwiseSync_le_one _ i j
    · rcases Finset.exists_mem_ne (lt_of_lt_of_le Nat.one_lt_two hS_card) j with ⟨i, hi, hij⟩
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      have hbin : binaryPairwiseSync (asymptoticPairwiseSync θ T) i j = 1 :=
        binaryPairwiseSync_eq_one_of_eq_one (hR_in hi hj)
      rw [← hbin]
      exact Finset.le_sup' (fun k ↦ binaryPairwiseSync _ k j) hi_mem
  have hsup_out : ∀ j ∉ S,
      (Finset.univ.erase j).sup' (by
        rcases Fintype.exists_ne_of_one_lt_card (by simpa using hN) j with ⟨i, hij⟩
        exact ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩)
        (fun i ↦ binaryPairwiseSync (asymptoticPairwiseSync θ T) i j) = 0 := by
    intro j hj
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i hi
      have hzero : asymptoticPairwiseSync θ T i j = 0 := hR_out hj (Finset.mem_erase.mp hi).1
      rw [binaryPairwiseSync_eq_zero_of_ne_one (by rw [hzero]; norm_num)]
    · rcases Fintype.exists_ne_of_one_lt_card (by simpa using hN) j with ⟨i, hij⟩
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      exact le_trans (binaryPairwiseSync_nonneg _ i j)
        (Finset.le_sup' (fun k ↦ binaryPairwiseSync _ k j) hi_mem)
  dsimp [syncElementFraction]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j ∈ S)]
  have hfilter_eq : Finset.univ.filter (fun j : Fin N ↦ j ∈ S) = S := by
    ext j
    simp
  rw [hfilter_eq]
  have hsum₁ :
      (∑ j ∈ S,
        (Finset.univ.erase j).sup' (by
          rcases Fintype.exists_ne_of_one_lt_card (by simpa using hN) j with ⟨i, hij⟩
          exact ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩)
          (fun i ↦ binaryPairwiseSync (asymptoticPairwiseSync θ T) i j)) = (S.card : ℝ) := by
    rw [Finset.sum_congr rfl hsup_in, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum₂ :
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬j ∈ S),
        (Finset.univ.erase j).sup' (by
          rcases Fintype.exists_ne_of_one_lt_card (by simpa using hN) j with ⟨i, hij⟩
          exact ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩)
          (fun i ↦ binaryPairwiseSync (asymptoticPairwiseSync θ T) i j)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ hsup_out j (Finset.mem_filter.mp hj).2
  change ((N : ℝ))⁻¹ * ((∑ j ∈ S, _) + (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬j ∈ S), _)) =
    (S.card : ℝ) / (N : ℝ)
  rw [hsum₁, hsum₂, add_zero, div_eq_inv_mul, mul_comm]

/-- In a chimera configuration with $2 \le |S| < N$, the synchronized-element fraction satisfies
$0 < P_c$. -/
theorem syncElementFraction_chimera_pos {N : ℕ} (hN : 1 < N) {S : Finset (Fin N)}
    (hS_card : 2 ≤ S.card) {ωEff φ : Fin N → ℝ} {Ω : ℝ}
    (hS_sync : ∀ i ∈ S, ωEff i = Ω) (hS_out : ∀ i ∉ S, ωEff i ≠ Ω)
    (hS_inj : ∀ i ∉ S, ∀ j ∉ S, i ≠ j → ωEff i ≠ ωEff j) (T : ℝ) :
    0 < syncElementFraction hN (asymptoticPairwiseSync (fun t k ↦ ωEff k * t + φ k) T) := by
  rw [syncElementFraction_chimera_eq hN hS_card hS_sync hS_out hS_inj T]
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_two hS_card)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hN)
  exact div_pos hS_pos hN_pos

/-- In a chimera configuration with $2 \le |S| < N$, the synchronized-element fraction satisfies
$P_c < 1$. -/
theorem syncElementFraction_chimera_lt_one {N : ℕ} (hN : 1 < N) {S : Finset (Fin N)}
    (hS_card : 2 ≤ S.card) (hS_lt : S.card < N) {ωEff φ : Fin N → ℝ} {Ω : ℝ}
    (hS_sync : ∀ i ∈ S, ωEff i = Ω) (hS_out : ∀ i ∉ S, ωEff i ≠ Ω)
    (hS_inj : ∀ i ∉ S, ∀ j ∉ S, i ≠ j → ωEff i ≠ ωEff j) (T : ℝ) :
    syncElementFraction hN (asymptoticPairwiseSync (fun t k ↦ ωEff k * t + φ k) T) < 1 := by
  rw [syncElementFraction_chimera_eq hN hS_card hS_sync hS_out hS_inj T]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hN)
  exact (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hS_lt)

private lemma sum_adjMatrix_pos_of_adj {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {i₀ j₀ : Fin N} (hadj : G.Adj i₀ j₀) :
    0 < ∑ i : Fin N, ∑ j : Fin N, G.adjMatrix ℝ i j := by
  have hterm_pos : 0 < G.adjMatrix ℝ i₀ j₀ := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
    norm_num
  have hinner_pos : 0 < ∑ j : Fin N, G.adjMatrix ℝ i₀ j :=
    Finset.sum_pos' (fun j _ ↦ adjMatrix_nonneg G i₀ j) ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩
  exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ adjMatrix_nonneg G i j)
    ⟨i₀, Finset.mem_univ i₀, hinner_pos⟩

/-- Whenever a graph $G$ contains an edge $(i_0, j_0)$ with $R_{i_0 j_0} = 1$, the link
synchronization fraction is strictly positive: $0 < R_{\mathrm{link}}$. -/
theorem linkSyncFraction_pos_of_adj_sync {N : ℕ} {G : SimpleGraph (Fin N)}
    {R : Fin N → Fin N → ℝ} {i₀ j₀ : Fin N} (hadj : G.Adj i₀ j₀) (hsync : R i₀ j₀ = 1) :
    0 < linkSyncFraction G R := by
  classical
  unfold linkSyncFraction
  refine div_pos ?_ (sum_adjMatrix_pos_of_adj G hadj)
  have hterm_pos : 0 < G.adjMatrix ℝ i₀ j₀ * binaryPairwiseSync R i₀ j₀ := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hadj h,
      binaryPairwiseSync_eq_one_of_eq_one hsync]
    norm_num
  have hinner_pos : 0 < ∑ j : Fin N, G.adjMatrix ℝ i₀ j * binaryPairwiseSync R i₀ j :=
    Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (adjMatrix_nonneg G i₀ j) (binaryPairwiseSync_nonneg R i₀ j))
      ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩
  exact Finset.sum_pos'
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (adjMatrix_nonneg G i j) (binaryPairwiseSync_nonneg R i j))
    ⟨i₀, Finset.mem_univ i₀, hinner_pos⟩

/-- Whenever a graph $G$ contains an edge $(i_0, j_0)$ with $R_{i_0 j_0} \ne 1$, the link
synchronization fraction satisfies $R_{\mathrm{link}} < 1$. -/
theorem linkSyncFraction_lt_one_of_adj_ne_one {N : ℕ} {G : SimpleGraph (Fin N)}
    {R : Fin N → Fin N → ℝ} {i₀ j₀ : Fin N} (hadj : G.Adj i₀ j₀) (hnsync : R i₀ j₀ ≠ 1) :
    linkSyncFraction G R < 1 := by
  classical
  unfold linkSyncFraction
  rw [div_lt_one (sum_adjMatrix_pos_of_adj G hadj)]
  refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · intro i _
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc
      G.adjMatrix ℝ i j * binaryPairwiseSync R i j
        ≤ G.adjMatrix ℝ i j * 1 :=
          mul_le_mul_of_nonneg_left (binaryPairwiseSync_le_one R i j) (adjMatrix_nonneg G i j)
      _ = G.adjMatrix ℝ i j := mul_one _
  · refine Finset.sum_lt_sum ?_ ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · intro j _
      calc
        G.adjMatrix ℝ i₀ j * binaryPairwiseSync R i₀ j
          ≤ G.adjMatrix ℝ i₀ j * 1 :=
            mul_le_mul_of_nonneg_left (binaryPairwiseSync_le_one R i₀ j) (adjMatrix_nonneg G i₀ j)
        _ = G.adjMatrix ℝ i₀ j := mul_one _
    · rw [binaryPairwiseSync_eq_zero_of_ne_one hnsync, mul_zero, SimpleGraph.adjMatrix_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
      norm_num

/-- On the complete graph `⊤ : SimpleGraph (Fin N)`, a chimera configuration with $2 \le |S| < N$
has strictly positive link synchronization fraction $0 < R_{\mathrm{link}}$. -/
theorem linkSyncFraction_completeGraph_chimera_pos {N : ℕ} {S : Finset (Fin N)}
    (hS_card : 2 ≤ S.card) {ωEff φ : Fin N → ℝ} {Ω : ℝ}
    (hS_sync : ∀ i ∈ S, ωEff i = Ω) (T : ℝ) :
    0 < linkSyncFraction (⊤ : SimpleGraph (Fin N))
      (asymptoticPairwiseSync (fun t k ↦ ωEff k * t + φ k) T) := by
  have hlt : 1 < S.card := lt_of_lt_of_le Nat.one_lt_two hS_card
  rcases Finset.one_lt_card.mp hlt with ⟨i₀, hi₀, j₀, hj₀, hij₀⟩
  have hsync_ij :
      asymptoticPairwiseSync (fun t k ↦ ωEff k * t + φ k) T i₀ j₀ = 1 := by
    refine asymptoticPairwiseSync_eq_one_of_sub_eq_const (δ := φ i₀ - φ j₀) fun t ↦ ?_
    simp only [hS_sync i₀ hi₀, hS_sync j₀ hj₀]
    ring
  exact linkSyncFraction_pos_of_adj_sync (G := (⊤ : SimpleGraph (Fin N))) hij₀ hsync_ij

/-- On the complete graph `⊤ : SimpleGraph (Fin N)`, a chimera configuration with $2 \le |S| < N$
has link synchronization fraction strictly below $1$ ($R_{\mathrm{link}} < 1$). -/
theorem linkSyncFraction_completeGraph_chimera_lt_one {N : ℕ} {S : Finset (Fin N)}
    (hS_card : 2 ≤ S.card) (hS_lt : S.card < N) {ωEff φ : Fin N → ℝ} {Ω : ℝ}
    (hS_sync : ∀ i ∈ S, ωEff i = Ω) (hS_out : ∀ i ∉ S, ωEff i ≠ Ω) (T : ℝ) :
    linkSyncFraction (⊤ : SimpleGraph (Fin N))
      (asymptoticPairwiseSync (fun t k ↦ ωEff k * t + φ k) T) < 1 := by
  have hex_in : ∃ i ∈ S, True := by
    rcases Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two hS_card) with ⟨i, hi⟩
    exact ⟨i, hi, trivial⟩
  have hex_out : ∃ j : Fin N, j ∉ S := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ ⊆ S := fun j _ ↦ hall j
    have hle : N ≤ S.card := by simpa using Finset.card_le_card hsub
    omega
  rcases hex_in with ⟨i₀, hi₀, _⟩
  rcases hex_out with ⟨j₀, hj₀⟩
  have hij₀ : i₀ ≠ j₀ := fun h ↦ hj₀ (h ▸ hi₀)
  have hsync_zero :
      asymptoticPairwiseSync (fun t k ↦ ωEff k * t + φ k) T i₀ j₀ = 0 :=
    asymptoticPairwiseSync_eq_zero_of_affine_ne
      (by rw [hS_sync i₀ hi₀]; exact (hS_out j₀ hj₀).symm) T
  exact linkSyncFraction_lt_one_of_adj_ne_one (G := (⊤ : SimpleGraph (Fin N))) hij₀
    (by rw [hsync_zero]; norm_num)

/-- In complete desynchronization where all effective oscillator frequencies are pairwise distinct
(`Function.Injective ωEff`, $N \ge 2$), the synchronized-element fraction vanishes: $P_c = 0$. -/
theorem syncElementFraction_injective_freq_eq_zero {N : ℕ} (hN : 1 < N) {ωEff φ : Fin N → ℝ}
    (hinj : Function.Injective ωEff) (T : ℝ) :
    syncElementFraction hN (asymptoticPairwiseSync (fun t k ↦ ωEff k * t + φ k) T) = 0 := by
  let θ : ℝ → Fin N → ℝ := fun t k ↦ ωEff k * t + φ k
  dsimp [syncElementFraction]
  have hsum :
      (∑ j : Fin N,
        (Finset.univ.erase j).sup' (by
          rcases Fintype.exists_ne_of_one_lt_card (by simpa using hN) j with ⟨i, hij⟩
          exact ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩)
          (fun i ↦ binaryPairwiseSync (asymptoticPairwiseSync θ T) i j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i hi
      have hzero : asymptoticPairwiseSync θ T i j = 0 :=
        asymptoticPairwiseSync_eq_zero_of_affine_ne (hinj.ne (Finset.mem_erase.mp hi).1) T
      rw [binaryPairwiseSync_eq_zero_of_ne_one (by rw [hzero]; norm_num)]
    · rcases Fintype.exists_ne_of_one_lt_card (by simpa using hN) j with ⟨i, hij⟩
      have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      exact le_trans (binaryPairwiseSync_nonneg _ i j)
        (Finset.le_sup' (fun k ↦ binaryPairwiseSync _ k j) hi)
  rw [hsum, mul_zero]

/-- In complete desynchronization where all effective oscillator frequencies are pairwise distinct
(`Function.Injective ωEff`), the link synchronization fraction vanishes on every graph $G$:
$R_{\mathrm{link}} = 0$. -/
theorem linkSyncFraction_injective_freq_eq_zero {N : ℕ} (G : SimpleGraph (Fin N))
    {ωEff φ : Fin N → ℝ} (hinj : Function.Injective ωEff) (T : ℝ) :
    linkSyncFraction G (asymptoticPairwiseSync (fun t k ↦ ωEff k * t + φ k) T) = 0 := by
  classical
  unfold linkSyncFraction
  have hnum :
      (∑ i : Fin N, ∑ j : Fin N,
        G.adjMatrix ℝ i j * binaryPairwiseSync
          (asymptoticPairwiseSync (fun t k ↦ ωEff k * t + φ k) T) i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [SimpleGraph.adjMatrix_apply]
    · have hzero : asymptoticPairwiseSync (fun t k ↦ ωEff k * t + φ k) T i j = 0 :=
        asymptoticPairwiseSync_eq_zero_of_affine_ne (hinj.ne hij) T
      rw [binaryPairwiseSync_eq_zero_of_ne_one (by rw [hzero]; norm_num), mul_zero]
  rw [hnum, zero_div]

/-- Adaptation-induced natural frequency shift $-(\Lambda / 2)\cos\beta$ governing the sign of
the common synchronous frequency relative to the center of the frequency distribution. -/
noncomputable def adaptationFrequencyShift (Λ β : ℝ) : ℝ :=
  -(Λ / 2) * Real.cos β

@[simp]
theorem adaptationFrequencyShift_apply (Λ β : ℝ) :
    adaptationFrequencyShift Λ β = -(Λ / 2) * Real.cos β := by
  rfl

/-- For $\Lambda > 0$ and $\beta \in (\pi, 3\pi/2)$, the adaptation frequency shift
$-(\Lambda / 2)\cos\beta$ is strictly positive. -/
theorem adaptationFrequencyShift_pos_of_mem_Ioo {Λ β : ℝ} (hΛ : 0 < Λ)
    (hβ : β ∈ Set.Ioo Real.pi (3 * Real.pi / 2)) :
    0 < adaptationFrequencyShift Λ β := by
  rw [adaptationFrequencyShift_apply]
  have hcos : Real.cos β < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hβ.1, Real.pi_pos]) (by linarith [hβ.2])
  have hpref : 0 < Λ / 2 := half_pos hΛ
  nlinarith

/-- At the Hebbian plasticity value $\beta = 3\pi/2$, the adaptation frequency shift vanishes. -/
theorem adaptationFrequencyShift_three_pi_div_two (Λ : ℝ) :
    adaptationFrequencyShift Λ (3 * Real.pi / 2) = 0 := by
  rw [adaptationFrequencyShift_apply]
  have harg : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
  rw [harg, Real.cos_add_pi_div_two, Real.sin_pi]
  ring

/-- For $\Lambda > 0$ and $\beta \in (3\pi/2, 2\pi)$, the adaptation frequency shift
$-(\Lambda / 2)\cos\beta$ is strictly negative. -/
theorem adaptationFrequencyShift_neg_of_mem_Ioo {Λ β : ℝ} (hΛ : 0 < Λ)
    (hβ : β ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi)) :
    adaptationFrequencyShift Λ β < 0 := by
  rw [adaptationFrequencyShift_apply]
  have hcos : 0 < Real.cos β := by
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2, Real.pi_pos]⟩
  have hpref : 0 < Λ / 2 := half_pos hΛ
  nlinarith

end TwoClusterAndChimera

end Papers.arxiv_2311_06039
