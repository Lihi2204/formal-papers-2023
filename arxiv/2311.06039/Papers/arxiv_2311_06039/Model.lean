module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasiia Emelianova, Vladimir Nekorkin,
   "Adaptation rules inducing synchronization of heterogeneous Kuramoto oscillator network with
   triadic couplings", arXiv:2311.06039 (v1), https://arxiv.org/abs/2311.06039v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.Kuramoto.Network
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Adaptive Triadic and Pairwise Kuramoto Models and Stationary States

This module formalizes the dynamical models and stationary-state reduction of Emelianova and
Nekorkin (`arXiv:2311.06039v1`) under standard Lean axioms:

1. **Adaptive Kuramoto ODEs**: the all-to-all triadic adaptive phase-plasticity network
   (`triadicPhaseRHS`, `triadicWeightRHS`, `IsTriadicSolution`), binary rest/spike initial
   conditions (`IsBinarySpikeRestInit`, `IsPhaseShiftedBinaryInit`), and the comparison pairwise
   adaptive network (`pairwisePhaseRHS`, `pairwiseWeightRHS`, `IsPairwiseSolution`), bridged to
   `Dynamics.kuramotoNetworkRHS` on the complete graph.
2. **Harmonic order parameters**: the $m$-th harmonic complex mean field `harmonicMeanField` and
   scalar order parameter `harmonicOrderParam`, bridged to `Dynamics.kuramotoMeanField` and
   `Dynamics.kuramotoOrderParam`, together with $\pi$-cluster invariance of the second harmonic.
3. **Quasi-stationary weight elimination and reduced phase dynamics**: eliminating
   $\kappa_{ijk} = -\sin(\theta_j + \theta_k - 2\theta_i + \beta)$ yields the complex-exponential
   and second-harmonic mean-field forms of the reduced phase dynamics
   (`reducedTriadicPhaseRHS_eq_complex` and `reducedTriadicPhaseRHS_eq_orderParam`), $\pi$-cluster
   invariance (`reducedTriadicPhaseRHS_add_int_mul_pi`), and the exact characterization of
   co-rotating and stationary solutions of `IsTriadicSolution` (`isTriadicSolution_coRotating_iff`,
   `isTriadicSolution_stationary_iff`).
4. **Stationary branches and Lyapunov exponents**: the excitation parameter
   `triadicExcitationParam` $\Gamma$, the stationary phase branches `stableStationaryPhase`
   ($\theta_i^{1*}$), `unstableStationaryPhase` ($\theta_i^{2*}$), and the $\Psi_2 = 0$
   cluster-aligned branch `shiftedStablePhase` ($\theta_i^{1*} - \pi/2$), together with their
   characteristic exponents (`lyapunovExponentStable`, `lyapunovExponentUnstable`) and saddle-node
   coalescence at $|\Gamma| = 1$.

## Main declarations

- `triadicPhaseRHS`, `triadicWeightRHS`, `IsTriadicSolution`, `IsBinarySpikeRestInit`,
  `IsPhaseShiftedBinaryInit`.
- `pairwisePhaseRHS`, `pairwiseWeightRHS`, `IsPairwiseSolution`,
  `pairwisePhaseRHS_eq_kuramotoNetworkRHS`.
- `harmonicMeanField`, `harmonicOrderParam`, `harmonicMeanField_one`, `harmonicOrderParam_one`,
  `harmonicOrderParam_nonneg`, `harmonicOrderParam_le_one`,
  `harmonicMeanField_two_add_int_mul_pi`, `harmonicOrderParam_two_add_int_mul_pi`.
- `quasiStationaryTriadicWeight`, `triadicWeightRHS_eq_zero_iff`, `reducedTriadicPhaseRHS`,
  `reducedTriadicPhaseRHS_add_int_mul_pi`, `reducedTriadicPhaseRHS_eq_complex`,
  `reducedTriadicPhaseRHS_eq_orderParam`, `isTriadicSolution_coRotating_iff`,
  `isTriadicSolution_stationary_iff`.
- `triadicExcitationParam`, `stableStationaryPhase`, `unstableStationaryPhase`,
  `shiftedStablePhase`, `cos_four_mul_stableStationaryPhase_sub`,
  `cos_four_mul_unstableStationaryPhase_sub`, `cos_four_mul_shiftedStablePhase_sub`,
  `stableStationaryPhase_eq_unstableStationaryPhase_iff`,
  `stableStationaryPhase_eq_unstableStationaryPhase_add_pi_div_two_iff`.
- `reducedPhaseDeriv`, `hasDerivAt_reducedPhase`, `lyapunovExponentStable`,
  `lyapunovExponentUnstable`, `reducedPhaseDeriv_stableStationaryPhase`,
  `reducedPhaseDeriv_shiftedStablePhase`, `reducedPhaseDeriv_unstableStationaryPhase`,
  `lyapunovExponentStable_neg`, `lyapunovExponentUnstable_pos`,
  `lyapunovExponentStable_eq_zero_iff`.

## Source correspondence

- Equations `(1)`–`(2)` in `aipsamp8.tex` (Section 2) and
  shifted initial conditions in Section 7 (`aipsamp8.tex` line 292).
- Equations `(3)`–`(7)` in `aipsamp8.tex` (Section 3).

## Formalization Notes

In `\label{theta_stat}`, the source writes $\theta_i^{1*} = (\beta + \arccos \Gamma)/4$ (the
$k = 0$ branch of $\cos(4\theta - \beta) = \Gamma$), whereas the Section 4 mean-field formulas
evaluate the $\Psi_2 = 0$ two-cluster order parameters on the $-\pi/2$-shifted stable branch
`shiftedStablePhase` ($\theta_i^{1*} - \pi/2$). Both branches are formalized here; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_06039

open Complex Real Finset PaperLib

/-! ### Adaptive triadic and pairwise Kuramoto oscillator networks -/

section Models

/-- Right-hand side of the phase evolution equation in the all-to-all Kuramoto oscillator network
with adaptive triadic couplings:
$$\omega_i + \frac{\Lambda}{N^2} \sum_{j,k=1}^N \kappa_{ijk}
  \sin(\theta_j + \theta_k - 2\theta_i).$$
-/
noncomputable def triadicPhaseRHS (N : ℕ) (Λ : ℝ) (ω : Fin N → ℝ)
    (θ : Fin N → ℝ) (κ : Fin N → Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  ω i + (Λ / (N : ℝ) ^ 2) *
    ∑ j : Fin N, ∑ k : Fin N, κ i j k * Real.sin (θ j + θ k - 2 * θ i)

@[simp]
theorem triadicPhaseRHS_apply (N : ℕ) (Λ : ℝ) (ω : Fin N → ℝ)
    (θ : Fin N → ℝ) (κ : Fin N → Fin N → Fin N → ℝ) (i : Fin N) :
    triadicPhaseRHS N Λ ω θ κ i =
      ω i + (Λ / (N : ℝ) ^ 2) *
        ∑ j : Fin N, ∑ k : Fin N, κ i j k * Real.sin (θ j + θ k - 2 * θ i) := by rfl

/-- Right-hand side of the triadic coupling-weight adaptation equation:
$$-\varepsilon \bigl(\sin(\theta_j + \theta_k - 2\theta_i + \beta) + \kappa_{ijk}\bigr).$$ -/
noncomputable def triadicWeightRHS (N : ℕ) (ε β : ℝ)
    (θ : Fin N → ℝ) (κ : Fin N → Fin N → Fin N → ℝ) (i j k : Fin N) : ℝ :=
  -ε * (Real.sin (θ j + θ k - 2 * θ i + β) + κ i j k)

@[simp]
theorem triadicWeightRHS_apply (N : ℕ) (ε β : ℝ)
    (θ : Fin N → ℝ) (κ : Fin N → Fin N → Fin N → ℝ) (i j k : Fin N) :
    triadicWeightRHS N ε β θ κ i j k =
      -ε * (Real.sin (θ j + θ k - 2 * θ i + β) + κ i j k) := by rfl

/-- A differentiable trajectory $(\theta(t), \kappa(t))$ on $\mathbb{R}$ solves the adaptive
triadic Kuramoto system with coupling strength $\Lambda$, adaptation rate $\varepsilon$, plasticity
phase shift $\beta$, and natural frequencies $\omega$. -/
def IsTriadicSolution (N : ℕ) (Λ ε β : ℝ) (ω : Fin N → ℝ)
    (θ : ℝ → Fin N → ℝ) (κ : ℝ → Fin N → Fin N → Fin N → ℝ) : Prop :=
  ∀ t : ℝ,
    (∀ i : Fin N, HasDerivAt (fun s ↦ θ s i) (triadicPhaseRHS N Λ ω (θ t) (κ t) i) t) ∧
    (∀ i j k : Fin N, HasDerivAt (fun s ↦ κ s i j k) (triadicWeightRHS N ε β (θ t) (κ t) i j k) t)

@[simp]
theorem isTriadicSolution_iff (N : ℕ) (Λ ε β : ℝ) (ω : Fin N → ℝ)
    (θ : ℝ → Fin N → ℝ) (κ : ℝ → Fin N → Fin N → Fin N → ℝ) :
    IsTriadicSolution N Λ ε β ω θ κ ↔
      ∀ t : ℝ,
        (∀ i : Fin N, HasDerivAt (fun s ↦ θ s i) (triadicPhaseRHS N Λ ω (θ t) (κ t) i) t) ∧
        (∀ i j k : Fin N,
          HasDerivAt (fun s ↦ κ s i j k) (triadicWeightRHS N ε β (θ t) (κ t) i j k) t) := by
  rfl

/-- Binary rest/spike initial conditions: each initial phase $\theta_i(0)$ equals either $0$
(rest) or $\pi$ (spiking), and all initial triadic coupling weights satisfy $\kappa_{ijk}(0) = 1$.
-/
def IsBinarySpikeRestInit (N : ℕ)
    (θ₀ : Fin N → ℝ) (κ₀ : Fin N → Fin N → Fin N → ℝ) : Prop :=
  (∀ i : Fin N, θ₀ i = 0 ∨ θ₀ i = Real.pi) ∧ (∀ i j k : Fin N, κ₀ i j k = 1)

@[simp]
theorem isBinarySpikeRestInit_iff (N : ℕ)
    (θ₀ : Fin N → ℝ) (κ₀ : Fin N → Fin N → Fin N → ℝ) :
    IsBinarySpikeRestInit N θ₀ κ₀ ↔
      (∀ i : Fin N, θ₀ i = 0 ∨ θ₀ i = Real.pi) ∧ (∀ i j k : Fin N, κ₀ i j k = 1) := by
  rfl

/-- Alternative $\pi$-separated binary initial conditions $\theta_i(0) \in \{\pi/2 - \beta,
3\pi/2 - \beta\}$ with unit initial coupling weights $\kappa_{ijk}(0) = 1$. -/
def IsPhaseShiftedBinaryInit (N : ℕ) (β : ℝ)
    (θ₀ : Fin N → ℝ) (κ₀ : Fin N → Fin N → Fin N → ℝ) : Prop :=
  (∀ i : Fin N, θ₀ i = Real.pi / 2 - β ∨ θ₀ i = 3 * Real.pi / 2 - β) ∧
    (∀ i j k : Fin N, κ₀ i j k = 1)

@[simp]
theorem isPhaseShiftedBinaryInit_iff (N : ℕ) (β : ℝ)
    (θ₀ : Fin N → ℝ) (κ₀ : Fin N → Fin N → Fin N → ℝ) :
    IsPhaseShiftedBinaryInit N β θ₀ κ₀ ↔
      (∀ i : Fin N, θ₀ i = Real.pi / 2 - β ∨ θ₀ i = 3 * Real.pi / 2 - β) ∧
        (∀ i j k : Fin N, κ₀ i j k = 1) := by
  rfl

/-- Right-hand side of the phase evolution equation in the comparison Kuramoto network with
adaptive pairwise couplings:
$$\omega_i + \frac{\Lambda}{N} \sum_{j=1}^N \kappa_{ij} \sin(\theta_j - \theta_i).$$ -/
noncomputable def pairwisePhaseRHS (N : ℕ) (Λ : ℝ) (ω : Fin N → ℝ)
    (θ : Fin N → ℝ) (κ : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  ω i + (Λ / (N : ℝ)) * ∑ j : Fin N, κ i j * Real.sin (θ j - θ i)

@[simp]
theorem pairwisePhaseRHS_apply (N : ℕ) (Λ : ℝ) (ω : Fin N → ℝ)
    (θ : Fin N → ℝ) (κ : Fin N → Fin N → ℝ) (i : Fin N) :
    pairwisePhaseRHS N Λ ω θ κ i =
      ω i + (Λ / (N : ℝ)) * ∑ j : Fin N, κ i j * Real.sin (θ j - θ i) := by rfl

/-- Right-hand side of the pairwise coupling-weight adaptation equation:
$$-\varepsilon \bigl(\sin(\theta_j - \theta_i + \beta) + \kappa_{ij}\bigr).$$ -/
noncomputable def pairwiseWeightRHS (N : ℕ) (ε β : ℝ)
    (θ : Fin N → ℝ) (κ : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  -ε * (Real.sin (θ j - θ i + β) + κ i j)

@[simp]
theorem pairwiseWeightRHS_apply (N : ℕ) (ε β : ℝ)
    (θ : Fin N → ℝ) (κ : Fin N → Fin N → ℝ) (i j : Fin N) :
    pairwiseWeightRHS N ε β θ κ i j =
      -ε * (Real.sin (θ j - θ i + β) + κ i j) := by rfl

/-- A differentiable trajectory $(\theta(t), \kappa(t))$ on $\mathbb{R}$ solves the comparison
adaptive pairwise Kuramoto system. -/
def IsPairwiseSolution (N : ℕ) (Λ ε β : ℝ) (ω : Fin N → ℝ)
    (θ : ℝ → Fin N → ℝ) (κ : ℝ → Fin N → Fin N → ℝ) : Prop :=
  ∀ t : ℝ,
    (∀ i : Fin N, HasDerivAt (fun s ↦ θ s i) (pairwisePhaseRHS N Λ ω (θ t) (κ t) i) t) ∧
    (∀ i j : Fin N, HasDerivAt (fun s ↦ κ s i j) (pairwiseWeightRHS N ε β (θ t) (κ t) i j) t)

@[simp]
theorem isPairwiseSolution_iff (N : ℕ) (Λ ε β : ℝ) (ω : Fin N → ℝ)
    (θ : ℝ → Fin N → ℝ) (κ : ℝ → Fin N → Fin N → ℝ) :
    IsPairwiseSolution N Λ ε β ω θ κ ↔
      ∀ t : ℝ,
        (∀ i : Fin N, HasDerivAt (fun s ↦ θ s i) (pairwisePhaseRHS N Λ ω (θ t) (κ t) i) t) ∧
        (∀ i j : Fin N,
          HasDerivAt (fun s ↦ κ s i j) (pairwiseWeightRHS N ε β (θ t) (κ t) i j) t) := by
  rfl

/-- The all-to-all pairwise adaptive phase velocity coincides identically with
`Dynamics.kuramotoNetworkRHS` on the complete graph `⊤ : SimpleGraph (Fin N)` with effective
coupling weights $\sigma_{ij} = (\Lambda / N) \kappa_{ij}$. -/
theorem pairwisePhaseRHS_eq_kuramotoNetworkRHS (N : ℕ) (Λ : ℝ) (ω : Fin N → ℝ)
    (θ : Fin N → ℝ) (κ : Fin N → Fin N → ℝ) (i : Fin N) :
    pairwisePhaseRHS N Λ ω θ κ i =
      Dynamics.kuramotoNetworkRHS (⊤ : SimpleGraph (Fin N)) ω
        (fun a b ↦ (Λ / (N : ℝ)) * κ a b) θ i := by
  rw [pairwisePhaseRHS_apply, Dynamics.kuramotoNetworkRHS_def, sub_eq_add_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp
  · have hadj : ((⊤ : SimpleGraph (Fin N)).adjMatrix ℝ) i j = 1 := by
      simp [SimpleGraph.adjMatrix_apply, hij]
    have hsin : Real.sin (θ j - θ i) = -Real.sin (θ i - θ j) := by
      rw [← Real.sin_neg]
      congr 1
      ring
    rw [hadj, mul_one, hsin]
    ring

end Models

/-! ### Harmonic Kuramoto order parameters $R_m$ -/

section OrderParameters

/-- The $m$-th harmonic complex Kuramoto mean field
$$R_m e^{i\Psi_m} = \frac{1}{N} \sum_{j=1}^N e^{i m \theta_j}.$$ -/
noncomputable def harmonicMeanField (N m : ℕ) (θ : Fin N → ℝ) : ℂ :=
  Dynamics.kuramotoMeanField N (fun j ↦ (m : ℝ) * θ j)

theorem harmonicMeanField_def (N m : ℕ) (θ : Fin N → ℝ) :
    harmonicMeanField N m θ =
      ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, Complex.exp (Complex.I * (((m : ℝ) * θ j : ℝ) : ℂ)) :=
  Dynamics.kuramotoMeanField_def N (fun j ↦ (m : ℝ) * θ j)

/-- Bridge expressing `harmonicMeanField` via `Dynamics.kuramotoMeanField`. -/
theorem harmonicMeanField_eq_kuramotoMeanField (N m : ℕ) (θ : Fin N → ℝ) :
    harmonicMeanField N m θ = Dynamics.kuramotoMeanField N (fun j ↦ (m : ℝ) * θ j) := by rfl

/-- The $m$-th harmonic scalar Kuramoto order parameter
$$R_m = \frac{1}{N} \left|\sum_{j=1}^N e^{i m \theta_j}\right| \in [0, 1].$$ -/
noncomputable def harmonicOrderParam (N m : ℕ) (θ : Fin N → ℝ) : ℝ :=
  Dynamics.kuramotoOrderParam N (fun j ↦ (m : ℝ) * θ j)

theorem harmonicOrderParam_def (N m : ℕ) (θ : Fin N → ℝ) :
    harmonicOrderParam N m θ = ‖harmonicMeanField N m θ‖ :=
  Dynamics.kuramotoOrderParam_def N (fun j ↦ (m : ℝ) * θ j)

/-- Bridge expressing `harmonicOrderParam` via `Dynamics.kuramotoOrderParam`. -/
theorem harmonicOrderParam_eq_kuramotoOrderParam (N m : ℕ) (θ : Fin N → ℝ) :
    harmonicOrderParam N m θ = Dynamics.kuramotoOrderParam N (fun j ↦ (m : ℝ) * θ j) := by rfl

/-- For $m = 1$, `harmonicMeanField N 1` equals `Dynamics.kuramotoMeanField N`. -/
@[simp]
theorem harmonicMeanField_one (N : ℕ) (θ : Fin N → ℝ) :
    harmonicMeanField N 1 θ = Dynamics.kuramotoMeanField N θ := by
  simp [harmonicMeanField]

/-- For $m = 1$, `harmonicOrderParam N 1` equals `Dynamics.kuramotoOrderParam N`. -/
@[simp]
theorem harmonicOrderParam_one (N : ℕ) (θ : Fin N → ℝ) :
    harmonicOrderParam N 1 θ = Dynamics.kuramotoOrderParam N θ := by
  simp [harmonicOrderParam]

/-- Every harmonic order parameter $R_m$ is nonnegative. -/
theorem harmonicOrderParam_nonneg (N m : ℕ) (θ : Fin N → ℝ) :
    0 ≤ harmonicOrderParam N m θ :=
  Dynamics.kuramotoOrderParam_nonneg N _

/-- Every harmonic order parameter $R_m$ is bounded above by $1$. -/
theorem harmonicOrderParam_le_one (N m : ℕ) (θ : Fin N → ℝ) :
    harmonicOrderParam N m θ ≤ 1 :=
  Dynamics.kuramotoOrderParam_le_one N _

/-- Shifting each oscillator phase $\theta_j$ by an integer multiple $\sigma_j \pi$ leaves the
second-harmonic complex mean field $R_2 e^{i\Psi_2}$ invariant. -/
theorem harmonicMeanField_two_add_int_mul_pi (N : ℕ) (θ : Fin N → ℝ) (σ : Fin N → ℤ) :
    harmonicMeanField N 2 (fun j ↦ θ j + (σ j : ℝ) * Real.pi) = harmonicMeanField N 2 θ := by
  rw [harmonicMeanField_def, harmonicMeanField_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit :
      Complex.I * ((((2 : ℕ) : ℝ) * (θ j + (σ j : ℝ) * Real.pi) : ℝ) : ℂ) =
        Complex.I * ((((2 : ℕ) : ℝ) * θ j : ℝ) : ℂ) +
          (σ j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Shifting each oscillator phase $\theta_j$ by an integer multiple $\sigma_j \pi$ leaves the
second-harmonic scalar order parameter $R_2$ invariant. -/
theorem harmonicOrderParam_two_add_int_mul_pi (N : ℕ) (θ : Fin N → ℝ) (σ : Fin N → ℤ) :
    harmonicOrderParam N 2 (fun j ↦ θ j + (σ j : ℝ) * Real.pi) = harmonicOrderParam N 2 θ := by
  rw [harmonicOrderParam_def, harmonicOrderParam_def, harmonicMeanField_two_add_int_mul_pi]

end OrderParameters

/-! ### Quasi-stationary weight elimination and reduced phase ODE -/

section StationaryStates

/-- Quasi-stationary triadic coupling weight obtained by setting $\dot{\kappa}_{ijk} = 0$:
$$\kappa_{ijk}^*(\theta) = -\sin(\theta_j + \theta_k - 2\theta_i + \beta).$$ -/
noncomputable def quasiStationaryTriadicWeight (β : ℝ) (θ_i θ_j θ_k : ℝ) : ℝ :=
  -Real.sin (θ_j + θ_k - 2 * θ_i + β)

@[simp]
theorem quasiStationaryTriadicWeight_apply (β : ℝ) (θ_i θ_j θ_k : ℝ) :
    quasiStationaryTriadicWeight β θ_i θ_j θ_k = -Real.sin (θ_j + θ_k - 2 * θ_i + β) := by rfl

/-- For $\varepsilon \ne 0$, the triadic weight derivative vanishes if and only if
$\kappa_{ijk} = \kappa_{ijk}^*(\theta)$. -/
theorem triadicWeightRHS_eq_zero_iff (N : ℕ) {ε : ℝ} (hε : ε ≠ 0) (β : ℝ)
    (θ : Fin N → ℝ) (κ : Fin N → Fin N → Fin N → ℝ) (i j k : Fin N) :
    triadicWeightRHS N ε β θ κ i j k = 0 ↔
      κ i j k = quasiStationaryTriadicWeight β (θ i) (θ j) (θ k) := by
  rw [triadicWeightRHS_apply, quasiStationaryTriadicWeight_apply]
  simp only [neg_mul, neg_eq_zero, mul_eq_zero, hε, false_or]
  constructor <;> intro h <;> linarith

/-- At phase sum $\theta_j + \theta_k - 2\theta_i + \beta = \pi / 2$, the quasi-stationary coupling
weight equals $-1$. -/
theorem quasiStationaryTriadicWeight_eq_neg_one {β θ_i θ_j θ_k : ℝ}
    (h : θ_j + θ_k - 2 * θ_i + β = Real.pi / 2) :
    quasiStationaryTriadicWeight β θ_i θ_j θ_k = -1 := by
  simp [quasiStationaryTriadicWeight_apply, h]

/-- At phase sum $\theta_j + \theta_k - 2\theta_i + \beta = 3\pi / 2$, the quasi-stationary
coupling weight equals $+1$. -/
theorem quasiStationaryTriadicWeight_eq_one {β θ_i θ_j θ_k : ℝ}
    (h : θ_j + θ_k - 2 * θ_i + β = 3 * Real.pi / 2) :
    quasiStationaryTriadicWeight β θ_i θ_j θ_k = 1 := by
  rw [quasiStationaryTriadicWeight_apply, h]
  have hpi : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [hpi, Real.sin_add_pi]
  simp

/-- Reduced phase velocity obtained after substituting $\kappa_{ijk} = \kappa_{ijk}^*(\theta)$
into the triadic phase equation. -/
noncomputable def reducedTriadicPhaseRHS (N : ℕ) (Λ β : ℝ) (ω : Fin N → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  triadicPhaseRHS N Λ ω θ (fun a b c ↦ quasiStationaryTriadicWeight β (θ a) (θ b) (θ c)) i

@[simp]
theorem reducedTriadicPhaseRHS_apply (N : ℕ) (Λ β : ℝ) (ω : Fin N → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) :
    reducedTriadicPhaseRHS N Λ β ω θ i =
      triadicPhaseRHS N Λ ω θ
        (fun a b c ↦ quasiStationaryTriadicWeight β (θ a) (θ b) (θ c)) i := by rfl

private lemma neg_sin_add_mul_sin (α β : ℝ) :
    -Real.sin (α + β) * Real.sin α = -(1 / 2) * Real.cos β + (1 / 2) * Real.cos (2 * α + β) := by
  have hsub :
      Real.cos ((α + β) - α) =
        Real.cos (α + β) * Real.cos α + Real.sin (α + β) * Real.sin α :=
    Real.cos_sub (α + β) α
  have hadd :
      Real.cos ((α + β) + α) =
        Real.cos (α + β) * Real.cos α - Real.sin (α + β) * Real.sin α :=
    Real.cos_add (α + β) α
  have h1 : α + β - α = β := by ring
  have h2 : α + β + α = 2 * α + β := by ring
  rw [h1] at hsub
  rw [h2] at hadd
  linarith

private lemma re_exp_mul_exp_eq_cos (x y : ℝ) :
    (Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (y : ℂ))).re =
      Real.cos (x + y) := by
  rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  have h : Complex.I * ((x + y : ℝ) : ℂ) = ((x + y : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [h, Complex.exp_ofReal_mul_I_re]

/-- Shifting each oscillator phase $\theta_j$ by an arbitrary integer multiple $\sigma_j \pi$
leaves `reducedTriadicPhaseRHS` identically invariant, reflecting the $\pi$-cluster symmetry of
the adapted triadic interaction. -/
theorem reducedTriadicPhaseRHS_add_int_mul_pi (N : ℕ) (Λ β : ℝ) (ω : Fin N → ℝ)
    (θ : Fin N → ℝ) (σ : Fin N → ℤ) (i : Fin N) :
    reducedTriadicPhaseRHS N Λ β ω (fun j ↦ θ j + (σ j : ℝ) * Real.pi) i =
      reducedTriadicPhaseRHS N Λ β ω θ i := by
  simp only [reducedTriadicPhaseRHS_apply, triadicPhaseRHS_apply,
    quasiStationaryTriadicWeight_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_sin_add_mul_sin, neg_sin_add_mul_sin]
  congr 2
  have hper :
      2 * (θ j + (σ j : ℝ) * Real.pi + (θ k + (σ k : ℝ) * Real.pi) -
          2 * (θ i + (σ i : ℝ) * Real.pi)) + β =
        (2 * (θ j + θ k - 2 * θ i) + β) +
          ((σ j + σ k - 2 * σ i : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [hper, Real.cos_add_int_mul_two_pi]

/-- Complex-exponential form of the reduced triadic phase velocity:
$$\dot{\theta}_i = \omega_i - \frac{\Lambda}{2}\cos\beta +
  \frac{\Lambda}{2N^2}\mathrm{Re}\Bigl\{e^{i(\beta - 4\theta_i)}
  \sum_{j,k=1}^N e^{2i(\theta_j + \theta_k)}\Bigr\}$$
for every nonempty network ($N > 0$). -/
theorem reducedTriadicPhaseRHS_eq_complex {N : ℕ} (hN : 0 < N) (Λ β : ℝ)
    (ω : Fin N → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    reducedTriadicPhaseRHS N Λ β ω θ i =
      ω i - (Λ / 2) * Real.cos β +
        (Λ / (2 * (N : ℝ) ^ 2)) *
          (Complex.exp (Complex.I * ((β - 4 * θ i : ℝ) : ℂ)) *
            ∑ j : Fin N, ∑ k : Fin N,
              Complex.exp (Complex.I * ((2 * (θ j + θ k) : ℝ) : ℂ))).re := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [reducedTriadicPhaseRHS_apply, triadicPhaseRHS_apply]
  have hsum_trig :
      (∑ j : Fin N, ∑ k : Fin N,
        quasiStationaryTriadicWeight β (θ i) (θ j) (θ k) * Real.sin (θ j + θ k - 2 * θ i)) =
      (N : ℝ) ^ 2 * (-(1 / 2) * Real.cos β) +
        (1 / 2) * ∑ j : Fin N, ∑ k : Fin N, Real.cos (2 * (θ j + θ k - 2 * θ i) + β) := by
    have hterm : ∀ j k : Fin N,
        quasiStationaryTriadicWeight β (θ i) (θ j) (θ k) * Real.sin (θ j + θ k - 2 * θ i) =
          -(1 / 2) * Real.cos β + (1 / 2) * Real.cos (2 * (θ j + θ k - 2 * θ i) + β) := by
      intro j k
      rw [quasiStationaryTriadicWeight_apply]
      exact neg_sin_add_mul_sin (θ j + θ k - 2 * θ i) β
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hsum_re :
      (Complex.exp (Complex.I * ((β - 4 * θ i : ℝ) : ℂ)) *
        ∑ j : Fin N, ∑ k : Fin N,
          Complex.exp (Complex.I * ((2 * (θ j + θ k) : ℝ) : ℂ))).re =
      ∑ j : Fin N, ∑ k : Fin N, Real.cos (2 * (θ j + θ k - 2 * θ i) + β) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [re_exp_mul_exp_eq_cos]
    congr 1
    ring
  rw [hsum_trig, hsum_re]
  field_simp [hN_ne]
  ring

/-- Second-harmonic order-parameter form of the reduced triadic phase velocity: whenever
$R_2 e^{i\Psi_2} = N^{-1}\sum_{j=1}^N e^{2i\theta_j}$,
$$\dot{\theta}_i = \omega_i - \frac{\Lambda}{2}\cos\beta +
  \frac{\Lambda R_2^2}{2}\cos(2\Psi_2 - 4\theta_i + \beta).$$ -/
theorem reducedTriadicPhaseRHS_eq_orderParam {N : ℕ} (hN : 0 < N) (Λ β : ℝ)
    (ω : Fin N → ℝ) (θ : Fin N → ℝ) {R₂ Ψ₂ : ℝ}
    (hR₂ : harmonicMeanField N 2 θ = (R₂ : ℂ) * Complex.exp (Complex.I * (Ψ₂ : ℂ)))
    (i : Fin N) :
    reducedTriadicPhaseRHS N Λ β ω θ i =
      ω i - (Λ / 2) * Real.cos β +
        (Λ * R₂ ^ 2 / 2) * Real.cos (2 * Ψ₂ - 4 * θ i + β) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN_c : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_ne
  rw [reducedTriadicPhaseRHS_eq_complex hN]
  have hsum_sq :
      (∑ j : Fin N, ∑ k : Fin N, Complex.exp (Complex.I * ((2 * (θ j + θ k) : ℝ) : ℂ))) =
        (∑ j : Fin N, Complex.exp (Complex.I * (((2 : ℕ) : ℝ) * θ j : ℝ))) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsum_R₂ :
      (∑ j : Fin N, Complex.exp (Complex.I * (((2 : ℕ) : ℝ) * θ j : ℝ))) =
        ((N : ℝ) : ℂ) * ((R₂ : ℂ) * Complex.exp (Complex.I * (Ψ₂ : ℂ))) := by
    rw [← hR₂, harmonicMeanField_def, ← mul_assoc, mul_inv_cancel₀ hN_c, one_mul]
  rw [hsum_sq, hsum_R₂]
  have hexp_prod :
      Complex.exp (Complex.I * ((β - 4 * θ i : ℝ) : ℂ)) *
        (((N : ℝ) : ℂ) * ((R₂ : ℂ) * Complex.exp (Complex.I * (Ψ₂ : ℂ)))) ^ 2 =
      (((N : ℝ) ^ 2 * R₂ ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Ψ₂ - 4 * θ i + β : ℝ) : ℂ)) := by
    have h2 :
        Complex.exp (Complex.I * (Ψ₂ : ℂ)) ^ 2 =
          Complex.exp (Complex.I * ((2 * Ψ₂ : ℝ) : ℂ)) := by
      rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    calc
      Complex.exp (Complex.I * ((β - 4 * θ i : ℝ) : ℂ)) *
          (((N : ℝ) : ℂ) * ((R₂ : ℂ) * Complex.exp (Complex.I * (Ψ₂ : ℂ)))) ^ 2
        = (((N : ℝ) : ℂ) ^ 2 * ((R₂ : ℂ) ^ 2)) *
            (Complex.exp (Complex.I * ((β - 4 * θ i : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (Ψ₂ : ℂ)) ^ 2) := by ring
      _ = (((N : ℝ) ^ 2 * R₂ ^ 2 : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((β - 4 * θ i : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * Ψ₂ : ℝ) : ℂ))) := by
            rw [h2]; push_cast; ring
      _ = (((N : ℝ) ^ 2 * R₂ ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * Ψ₂ - 4 * θ i + β : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
  rw [hexp_prod, Complex.re_ofReal_mul]
  have hcos :
      (Complex.exp (Complex.I * ((2 * Ψ₂ - 4 * θ i + β : ℝ) : ℂ))).re =
        Real.cos (2 * Ψ₂ - 4 * θ i + β) := by
    have hcomm :
        Complex.I * ((2 * Ψ₂ - 4 * θ i + β : ℝ) : ℂ) =
          ((2 * Ψ₂ - 4 * θ i + β : ℝ) : ℂ) * Complex.I := mul_comm _ _
    rw [hcomm, Complex.exp_ofReal_mul_I_re]
  rw [hcos]; field_simp [hN_ne]

/-- A co-rotating phase trajectory $\theta_i(t) = \Omega t + \varphi_i$ paired with the constant
adapted coupling weights $\kappa_{ijk}(t) = \kappa_{ijk}^*(\varphi)$ solves the full coupled
adaptive triadic ODE `IsTriadicSolution` if and only if $\varphi$ is an equilibrium of the reduced
phase field in the rotating frame $\omega_i - \Omega$. -/
theorem isTriadicSolution_coRotating_iff (N : ℕ) (Λ ε β Ω : ℝ) (ω φ : Fin N → ℝ) :
    IsTriadicSolution N Λ ε β ω
      (fun t i ↦ Ω * t + φ i)
      (fun _ i j k ↦ quasiStationaryTriadicWeight β (φ i) (φ j) (φ k)) ↔
      ∀ i : Fin N, reducedTriadicPhaseRHS N Λ β (fun j ↦ ω j - Ω) φ i = 0 := by
  have hphase_diff : ∀ (t : ℝ) (i j k : Fin N),
      (Ω * t + φ j) + (Ω * t + φ k) - 2 * (Ω * t + φ i) = φ j + φ k - 2 * φ i := fun _ _ _ _ ↦ by
    ring
  have hκ_deriv : ∀ (t : ℝ) (i j k : Fin N),
      HasDerivAt (fun _ : ℝ ↦ quasiStationaryTriadicWeight β (φ i) (φ j) (φ k))
        (triadicWeightRHS N ε β (fun m ↦ Ω * t + φ m)
          (fun a b c ↦ quasiStationaryTriadicWeight β (φ a) (φ b) (φ c)) i j k) t := by
    intro t i j k
    have hrhs :
        triadicWeightRHS N ε β (fun m ↦ Ω * t + φ m)
          (fun a b c ↦ quasiStationaryTriadicWeight β (φ a) (φ b) (φ c)) i j k = 0 := by
      simp [triadicWeightRHS_apply, quasiStationaryTriadicWeight_apply, hphase_diff t i j k]
    rw [hrhs]; exact hasDerivAt_const t _
  have hθ_rhs : ∀ (t : ℝ) (i : Fin N),
      triadicPhaseRHS N Λ ω (fun m ↦ Ω * t + φ m)
        (fun a b c ↦ quasiStationaryTriadicWeight β (φ a) (φ b) (φ c)) i =
      reducedTriadicPhaseRHS N Λ β (fun j ↦ ω j - Ω) φ i + Ω := by
    intro t i
    simp only [triadicPhaseRHS_apply, reducedTriadicPhaseRHS_apply]
    have hsum :
        (∑ j : Fin N, ∑ k : Fin N,
          quasiStationaryTriadicWeight β (φ i) (φ j) (φ k) *
            Real.sin ((Ω * t + φ j) + (Ω * t + φ k) - 2 * (Ω * t + φ i))) =
        ∑ j : Fin N, ∑ k : Fin N,
          quasiStationaryTriadicWeight β (φ i) (φ j) (φ k) *
            Real.sin (φ j + φ k - 2 * φ i) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hphase_diff t i j k]
    rw [hsum]; ring
  have hθ_base : ∀ (t : ℝ) (i : Fin N), HasDerivAt (fun s : ℝ ↦ Ω * s + φ i) Ω t := fun t i ↦ by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul Ω).add_const (φ i)
  constructor
  · intro hsol i
    have heq := ((hsol 0).1 i).unique (hθ_base 0 i)
    rw [hθ_rhs 0 i] at heq; linarith
  · intro heq t
    refine ⟨fun i ↦ ?_, fun i j k ↦ hκ_deriv t i j k⟩
    rw [hθ_rhs t i, heq i, zero_add]; exact hθ_base t i

/-- Constant phases $\theta(t) = \varphi$ and constant adapted weights
$\kappa(t) = \kappa^*(\varphi)$ form a stationary solution of `IsTriadicSolution` if and only if
`reducedTriadicPhaseRHS N Λ β ω φ i = 0` for every oscillator $i$. -/
theorem isTriadicSolution_stationary_iff (N : ℕ) (Λ ε β : ℝ) (ω φ : Fin N → ℝ) :
    IsTriadicSolution N Λ ε β ω
      (fun _ i ↦ φ i)
      (fun _ i j k ↦ quasiStationaryTriadicWeight β (φ i) (φ j) (φ k)) ↔
      ∀ i : Fin N, reducedTriadicPhaseRHS N Λ β ω φ i = 0 := by
  simpa [zero_mul, zero_add, sub_zero] using isTriadicSolution_coRotating_iff N Λ ε β 0 ω φ

/-- Dimensionless excitation parameter $\Gamma$ governing stationary phase equilibria in the
rotating frame $\Psi_2 = 0$:
$$\Gamma = -\frac{2}{\Lambda R_2^2}\Bigl(\omega - \frac{\Lambda}{2}\cos\beta\Bigr).$$ -/
noncomputable def triadicExcitationParam (Λ R₂ β ω : ℝ) : ℝ :=
  -(2 / (Λ * R₂ ^ 2)) * (ω - (Λ / 2) * Real.cos β)

@[simp]
theorem triadicExcitationParam_apply (Λ R₂ β ω : ℝ) :
    triadicExcitationParam Λ R₂ β ω =
      -(2 / (Λ * R₂ ^ 2)) * (ω - (Λ / 2) * Real.cos β) := by rfl

/-- Stable stationary phase branch $\theta_i^{1*} = \frac{\beta + \arccos \Gamma}{4}$. -/
noncomputable def stableStationaryPhase (Λ R₂ β ω : ℝ) : ℝ :=
  (β + Real.arccos (triadicExcitationParam Λ R₂ β ω)) / 4

@[simp]
theorem stableStationaryPhase_apply (Λ R₂ β ω : ℝ) :
    stableStationaryPhase Λ R₂ β ω =
      (β + Real.arccos (triadicExcitationParam Λ R₂ β ω)) / 4 := by rfl

/-- Unstable stationary phase branch $\theta_i^{2*} = \frac{\beta - \arccos \Gamma}{4}$. -/
noncomputable def unstableStationaryPhase (Λ R₂ β ω : ℝ) : ℝ :=
  (β - Real.arccos (triadicExcitationParam Λ R₂ β ω)) / 4

@[simp]
theorem unstableStationaryPhase_apply (Λ R₂ β ω : ℝ) :
    unstableStationaryPhase Λ R₂ β ω =
      (β - Real.arccos (triadicExcitationParam Λ R₂ β ω)) / 4 := by rfl

/-- Cluster-aligned stable stationary branch $\theta_{\mathrm{sync}}^* = \theta_i^{1*} - \pi/2$
placed near $\{0, \pi\}$ so that the second-harmonic mean-field phase satisfies $\Psi_2 = 0$. -/
noncomputable def shiftedStablePhase (Λ R₂ β ω : ℝ) : ℝ :=
  stableStationaryPhase Λ R₂ β ω - Real.pi / 2

@[simp]
theorem shiftedStablePhase_apply (Λ R₂ β ω : ℝ) :
    shiftedStablePhase Λ R₂ β ω = stableStationaryPhase Λ R₂ β ω - Real.pi / 2 := by rfl

/-- Whenever $|\Gamma| \le 1$, the branch $\theta_i^{1*}$ satisfies the stationary phase equation
$\cos(4\theta_i^{1*} - \beta) = \Gamma$. -/
theorem cos_four_mul_stableStationaryPhase_sub {Λ R₂ β ω : ℝ}
    (hlo : -1 ≤ triadicExcitationParam Λ R₂ β ω) (hhi : triadicExcitationParam Λ R₂ β ω ≤ 1) :
    Real.cos (4 * stableStationaryPhase Λ R₂ β ω - β) = triadicExcitationParam Λ R₂ β ω := by
  have harg : 4 * stableStationaryPhase Λ R₂ β ω - β =
      Real.arccos (triadicExcitationParam Λ R₂ β ω) := by rw [stableStationaryPhase_apply]; ring
  rw [harg, Real.cos_arccos hlo hhi]

/-- Whenever $|\Gamma| \le 1$, the branch $\theta_i^{2*}$ satisfies the stationary phase equation
$\cos(4\theta_i^{2*} - \beta) = \Gamma$. -/
theorem cos_four_mul_unstableStationaryPhase_sub {Λ R₂ β ω : ℝ}
    (hlo : -1 ≤ triadicExcitationParam Λ R₂ β ω) (hhi : triadicExcitationParam Λ R₂ β ω ≤ 1) :
    Real.cos (4 * unstableStationaryPhase Λ R₂ β ω - β) = triadicExcitationParam Λ R₂ β ω := by
  have harg : 4 * unstableStationaryPhase Λ R₂ β ω - β =
      -Real.arccos (triadicExcitationParam Λ R₂ β ω) := by
    rw [unstableStationaryPhase_apply]; ring
  rw [harg, Real.cos_neg, Real.cos_arccos hlo hhi]

/-- Whenever $|\Gamma| \le 1$, the $\Psi_2 = 0$ cluster-aligned branch $\theta_i^{1*} - \pi/2$
also satisfies $\cos(4\theta - \beta) = \Gamma$. -/
theorem cos_four_mul_shiftedStablePhase_sub {Λ R₂ β ω : ℝ}
    (hlo : -1 ≤ triadicExcitationParam Λ R₂ β ω) (hhi : triadicExcitationParam Λ R₂ β ω ≤ 1) :
    Real.cos (4 * shiftedStablePhase Λ R₂ β ω - β) = triadicExcitationParam Λ R₂ β ω := by
  have harg : 4 * shiftedStablePhase Λ R₂ β ω - β =
      (4 * stableStationaryPhase Λ R₂ β ω - β) - 2 * Real.pi := by
    rw [shiftedStablePhase_apply]; ring
  rw [harg, Real.cos_sub_two_pi, cos_four_mul_stableStationaryPhase_sub hlo hhi]

/-- For $|\Gamma| \le 1$, the two stationary branches $\theta_i^{1*}$ and $\theta_i^{2*}$ coincide
in $\mathbb{R}$ if and only if $\Gamma = 1$. -/
theorem stableStationaryPhase_eq_unstableStationaryPhase_iff {Λ R₂ β ω : ℝ}
    (hlo : -1 ≤ triadicExcitationParam Λ R₂ β ω) (hhi : triadicExcitationParam Λ R₂ β ω ≤ 1) :
    stableStationaryPhase Λ R₂ β ω = unstableStationaryPhase Λ R₂ β ω ↔
      triadicExcitationParam Λ R₂ β ω = 1 := by
  rw [stableStationaryPhase_apply, unstableStationaryPhase_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.arccos_one]; ring⟩
  have hcos := congrArg Real.cos (by linarith : Real.arccos (triadicExcitationParam Λ R₂ β ω) = 0)
  rw [Real.cos_arccos hlo hhi, Real.cos_zero] at hcos; exact hcos

/-- For $|\Gamma| \le 1$, the branch $\theta_i^{1*}$ coalesces with the adjacent $\pi/2$-periodic
copy $\theta_i^{2*} + \pi/2$ of the unstable branch if and only if $\Gamma = -1$. -/
theorem stableStationaryPhase_eq_unstableStationaryPhase_add_pi_div_two_iff {Λ R₂ β ω : ℝ}
    (hlo : -1 ≤ triadicExcitationParam Λ R₂ β ω) (hhi : triadicExcitationParam Λ R₂ β ω ≤ 1) :
    stableStationaryPhase Λ R₂ β ω = unstableStationaryPhase Λ R₂ β ω + Real.pi / 2 ↔
      triadicExcitationParam Λ R₂ β ω = -1 := by
  rw [stableStationaryPhase_apply, unstableStationaryPhase_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.arccos_neg_one]; ring⟩
  have harc : Real.arccos (triadicExcitationParam Λ R₂ β ω) = Real.pi := by linarith
  have hcos := congrArg Real.cos harc
  rw [Real.cos_arccos hlo hhi, Real.cos_pi] at hcos; exact hcos

/-- Linearized derivative
$\frac{\partial F}{\partial \theta} = -2\Lambda R_2^2 \sin(4\theta - \beta)$ of the
single-oscillator reduced phase field
$F(\theta) = \omega - \frac{\Lambda}{2}\cos\beta + \frac{\Lambda R_2^2}{2}\cos(\beta - 4\theta)$.
-/
noncomputable def reducedPhaseDeriv (Λ R₂ β θ : ℝ) : ℝ :=
  -2 * Λ * R₂ ^ 2 * Real.sin (4 * θ - β)

@[simp]
theorem reducedPhaseDeriv_apply (Λ R₂ β θ : ℝ) :
    reducedPhaseDeriv Λ R₂ β θ = -2 * Λ * R₂ ^ 2 * Real.sin (4 * θ - β) := by rfl

/-- Exact scalar derivative of the single-oscillator reduced phase field with respect to $\theta$
at fixed $R_2, \beta, \omega$. -/
theorem hasDerivAt_reducedPhase (Λ R₂ β ω θ : ℝ) :
    HasDerivAt
      (fun x ↦ ω - (Λ / 2) * Real.cos β + (Λ * R₂ ^ 2 / 2) * Real.cos (β - 4 * x))
      (reducedPhaseDeriv Λ R₂ β θ) θ := by
  have hinner : HasDerivAt (fun x ↦ β - 4 * x) (-(4 * 1)) θ :=
    ((hasDerivAt_id θ).const_mul 4).const_sub β
  have hfull :
      HasDerivAt
        (fun x ↦ ω - (Λ / 2) * Real.cos β + (Λ * R₂ ^ 2 / 2) * Real.cos (β - 4 * x))
        ((Λ * R₂ ^ 2 / 2) * (-Real.sin (β - 4 * θ) * -(4 * 1))) θ :=
    (hinner.cos.const_mul (Λ * R₂ ^ 2 / 2)).const_add (ω - (Λ / 2) * Real.cos β)
  convert hfull using 1
  rw [reducedPhaseDeriv_apply]
  have hneg : β - 4 * θ = -(4 * θ - β) := by ring
  rw [hneg, Real.sin_neg]; ring

/-- Characteristic (Lyapunov) exponent of the stable stationary branch $\theta_i^{1*}$:
$$\lambda(\theta_i^{1*}) = -2\Lambda R_2^2 \sqrt{1 - \Gamma^2}.$$ -/
noncomputable def lyapunovExponentStable (Λ R₂ β ω : ℝ) : ℝ :=
  -2 * Λ * R₂ ^ 2 * Real.sqrt (1 - triadicExcitationParam Λ R₂ β ω ^ 2)

@[simp]
theorem lyapunovExponentStable_apply (Λ R₂ β ω : ℝ) :
    lyapunovExponentStable Λ R₂ β ω =
      -2 * Λ * R₂ ^ 2 * Real.sqrt (1 - triadicExcitationParam Λ R₂ β ω ^ 2) := by rfl

/-- Characteristic (Lyapunov) exponent of the unstable stationary branch $\theta_i^{2*}$:
$$\lambda(\theta_i^{2*}) = 2\Lambda R_2^2 \sqrt{1 - \Gamma^2}.$$ -/
noncomputable def lyapunovExponentUnstable (Λ R₂ β ω : ℝ) : ℝ :=
  2 * Λ * R₂ ^ 2 * Real.sqrt (1 - triadicExcitationParam Λ R₂ β ω ^ 2)

@[simp]
theorem lyapunovExponentUnstable_apply (Λ R₂ β ω : ℝ) :
    lyapunovExponentUnstable Λ R₂ β ω =
      2 * Λ * R₂ ^ 2 * Real.sqrt (1 - triadicExcitationParam Λ R₂ β ω ^ 2) := by rfl

/-- Evaluating `reducedPhaseDeriv` at $\theta_i^{1*}$ yields `lyapunovExponentStable`. -/
theorem reducedPhaseDeriv_stableStationaryPhase (Λ R₂ β ω : ℝ) :
    reducedPhaseDeriv Λ R₂ β (stableStationaryPhase Λ R₂ β ω) =
      lyapunovExponentStable Λ R₂ β ω := by
  rw [reducedPhaseDeriv_apply, lyapunovExponentStable_apply]
  have harg : 4 * stableStationaryPhase Λ R₂ β ω - β =
      Real.arccos (triadicExcitationParam Λ R₂ β ω) := by rw [stableStationaryPhase_apply]; ring
  rw [harg, Real.sin_arccos]

/-- Evaluating `reducedPhaseDeriv` at the $\Psi_2 = 0$ cluster-aligned branch
`shiftedStablePhase` yields the same negative characteristic exponent `lyapunovExponentStable`. -/
theorem reducedPhaseDeriv_shiftedStablePhase (Λ R₂ β ω : ℝ) :
    reducedPhaseDeriv Λ R₂ β (shiftedStablePhase Λ R₂ β ω) =
      lyapunovExponentStable Λ R₂ β ω := by
  rw [reducedPhaseDeriv_apply, shiftedStablePhase_apply]
  have harg : 4 * (stableStationaryPhase Λ R₂ β ω - Real.pi / 2) - β =
      (4 * stableStationaryPhase Λ R₂ β ω - β) - 2 * Real.pi := by ring
  rw [harg, Real.sin_sub_two_pi, ← reducedPhaseDeriv_apply,
    reducedPhaseDeriv_stableStationaryPhase]

/-- Evaluating `reducedPhaseDeriv` at $\theta_i^{2*}$ yields `lyapunovExponentUnstable`. -/
theorem reducedPhaseDeriv_unstableStationaryPhase (Λ R₂ β ω : ℝ) :
    reducedPhaseDeriv Λ R₂ β (unstableStationaryPhase Λ R₂ β ω) =
      lyapunovExponentUnstable Λ R₂ β ω := by
  rw [reducedPhaseDeriv_apply, lyapunovExponentUnstable_apply]
  have harg : 4 * unstableStationaryPhase Λ R₂ β ω - β =
      -Real.arccos (triadicExcitationParam Λ R₂ β ω) := by
    rw [unstableStationaryPhase_apply]; ring
  rw [harg, Real.sin_neg, Real.sin_arccos]; ring

/-- For $\Lambda > 0$, $R_2 > 0$, and $|\Gamma| < 1$, the characteristic exponent of $\theta_i^{1*}$
is strictly negative (asymptotic linear stability). -/
theorem lyapunovExponentStable_neg {Λ R₂ β ω : ℝ} (hΛ : 0 < Λ) (hR₂ : 0 < R₂)
    (hlo : -1 < triadicExcitationParam Λ R₂ β ω) (hhi : triadicExcitationParam Λ R₂ β ω < 1) :
    lyapunovExponentStable Λ R₂ β ω < 0 := by
  rw [lyapunovExponentStable_apply]
  have hsq : triadicExcitationParam Λ R₂ β ω ^ 2 < 1 := by nlinarith
  have hsqrt : 0 < Real.sqrt (1 - triadicExcitationParam Λ R₂ β ω ^ 2) :=
    Real.sqrt_pos.mpr (by linarith)
  have hpref : 0 < 2 * Λ * R₂ ^ 2 := by positivity
  nlinarith

/-- For $\Lambda > 0$, $R_2 > 0$, and $|\Gamma| < 1$, the characteristic exponent of $\theta_i^{2*}$
is strictly positive (linear instability). -/
theorem lyapunovExponentUnstable_pos {Λ R₂ β ω : ℝ} (hΛ : 0 < Λ) (hR₂ : 0 < R₂)
    (hlo : -1 < triadicExcitationParam Λ R₂ β ω) (hhi : triadicExcitationParam Λ R₂ β ω < 1) :
    0 < lyapunovExponentUnstable Λ R₂ β ω := by
  rw [lyapunovExponentUnstable_apply]
  have hsq : triadicExcitationParam Λ R₂ β ω ^ 2 < 1 := by nlinarith
  have hsqrt : 0 < Real.sqrt (1 - triadicExcitationParam Λ R₂ β ω ^ 2) :=
    Real.sqrt_pos.mpr (by linarith)
  have hpref : 0 < 2 * Λ * R₂ ^ 2 := by positivity
  positivity

/-- For $\Lambda > 0$, $R_2 > 0$, and $|\Gamma| \le 1$, the characteristic exponent vanishes
(saddle-node bifurcation) if and only if $|\Gamma| = 1$. -/
theorem lyapunovExponentStable_eq_zero_iff {Λ R₂ β ω : ℝ} (hΛ : 0 < Λ) (hR₂ : 0 < R₂)
    (hlo : -1 ≤ triadicExcitationParam Λ R₂ β ω) (hhi : triadicExcitationParam Λ R₂ β ω ≤ 1) :
    lyapunovExponentStable Λ R₂ β ω = 0 ↔
      triadicExcitationParam Λ R₂ β ω = -1 ∨ triadicExcitationParam Λ R₂ β ω = 1 := by
  rw [lyapunovExponentStable_apply]
  have hpref : -2 * Λ * R₂ ^ 2 ≠ 0 := by
    have hp : 0 < 2 * Λ * R₂ ^ 2 := by positivity
    linarith
  have hnonneg : 0 ≤ 1 - triadicExcitationParam Λ R₂ β ω ^ 2 := by nlinarith
  rw [mul_eq_zero, or_iff_right hpref, Real.sqrt_eq_zero hnonneg, sub_eq_zero, eq_comm,
    sq_eq_one_iff, or_comm]

end StationaryStates

end Papers.arxiv_2311_06039
