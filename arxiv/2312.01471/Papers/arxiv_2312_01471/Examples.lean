module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "Nonstandard finite
   difference methods preserving general quadratic Lyapunov functions", arXiv:2312.01471v1,
   https://arxiv.org/abs/2312.01471. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01471.LyapunovPreservation
public import Papers.arxiv_2312_01471.Positivity
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Combined Lyapunov–Positivity Preservation, Section 3 Benchmarks, and Joint Witness

This module formalizes Remark 4.2 (`\label{remark2}`), Section 3 (`\label{sec3}`) numerical
examples and comparisons, the counterexample for the Section 3 numerator exponent
typo, and a coupled 2D interior-equilibrium joint non-vacuity witness for `arXiv:2312.01471v1`
(`HoangMT_NSFD_LyapunovFunctions.tex`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2312.01471».tau_ge_max_tauL_tauStarMax`,
  `Papers.«arxiv-2312.01471».nsfd_preserves_lyapunov_and_positivity`,
  `Papers.«arxiv-2312.01471».nsfd_preserves_lyapunov_positivity_and_gas`,
  `Papers.«arxiv-2312.01471».nsfd_preserves_lyapunov_positivity_and_gas_of_bddAbove_compact`:
  combined quadratic Lyapunov preservation, orthant positivity preservation, and discrete global
  asymptotic stability (Remark 4.2).
- `Papers.«arxiv-2312.01471».cubicTestField`, `Papers.«arxiv-2312.01471».cubicTestWeights`,
  `Papers.«arxiv-2312.01471».quadLyapunovDeriv_cubicTestField`,
  `Papers.«arxiv-2312.01471».isGloballyAsymptoticallyStable_cubicTestField`,
  `Papers.«arxiv-2312.01471».tauL_cubicTestField_eq`,
  `Papers.«arxiv-2312.01471».preservesDiscreteLyapunov_nsfd_cubicTestField`,
  `Papers.«arxiv-2312.01471».nsfd_discreteGAS_cubicTestField`:
  Section 3 planar cubic test system (`\eqref{eq:32}`–`\eqref{eq:32new}`), its quadratic Lyapunov
  function, exact threshold formula $\tau_L$, and NSFD Lyapunov preservation / discrete GAS.
- `Papers.«arxiv-2312.01471».forwardEulerStep_cubicTestField_not_preserves`,
  `Papers.«arxiv-2312.01471».heunStep_cubicTestField_not_preserves`:
  exact benchmark counterexamples showing that Forward Euler and explicit trapezoidal RK2
  (`heunStep`) fail to preserve the quadratic Lyapunov function at
  $(A, B, C, D) = (0.16, 1, 1, 0.1)$, $y_0 = (0.5, 0.01)$, $\Delta t = 0.8$.
- `Papers.«arxiv-2312.01471».cubicTestTauLTypo`,
  `Papers.«arxiv-2312.01471».cubicTestTauLTypo_lt_tauL_witness`,
  `Papers.«arxiv-2312.01471».cubicTestTauLTypo_not_preserves`:
  counterexample refuting the unnumbered exponent-typo formula for $\tau_L$ at L327.
- `Papers.«arxiv-2312.01471».coupledMetzlerField`,
  `Papers.«arxiv-2312.01471».coupledMetzlerEquilibrium`,
  `Papers.«arxiv-2312.01471».coupledMetzlerTau`,
  `Papers.«arxiv-2312.01471».coupledMetzlerField_joint_witness`:
  coupled 2D interior-equilibrium witness satisfying Theorems 1.1, 2.1, 4.1, and Remark 4.2
  simultaneously.

## Source correspondence

- Remark 4.2 (`\label{remark2}`, L583–585): `tau_ge_max_tauL_tauStarMax`,
  `nsfd_preserves_lyapunov_and_positivity`, `nsfd_preserves_lyapunov_positivity_and_gas`,
  `nsfd_preserves_lyapunov_positivity_and_gas_of_bddAbove_compact`.
- Section 3 (`\label{sec3}`, `\eqref{eq:32}`, `\eqref{eq:32new}`, L301–355):
  `cubicTestField`, `cubicTestWeights`, `quadLyapunovDeriv_cubicTestField`,
  `isGloballyAsymptoticallyStable_cubicTestField`, `tauL_cubicTestField_eq`,
  `preservesDiscreteLyapunov_nsfd_cubicTestField`, `nsfd_discreteGAS_cubicTestField`,
  `forwardEulerStep_cubicTestField_not_preserves`, `heunStep_cubicTestField_not_preserves`.
- Section 3 L327 (`arXiv:2312.01471v1`): the unnumbered display writes `-C y_1^4 - D y_2^4` inside
  the second squared numerator term of $\tau_L(y)$ instead of `-C y_1 - D y_2^3`; formalized and
  refuted in `cubicTestTauLTypo_lt_tauL_witness` and `cubicTestTauLTypo_not_preserves`, while the
  repaired exact formula is proved in `tauL_cubicTestField_eq`.
-/

public section

namespace Papers.arxiv_2312_01471

open Filter Metric Set Topology
open scoped NNReal

/-! ### 1. Combined Lyapunov Preservation, Positivity, and GAS (Remark 4.2) -/

section Remark4_2

/-- **Canonical combined weight lower bounds (Remark 4.2)**: setting
$\tau(y) = \max(\tau_L(y), \max_i \tau_i^*(y)) + g(y)$ with $g(y) \ge 0$ guarantees
$\tau(y) \ge 0$, $\tau(y) \ge \tau_L(y)$, and $\tau(y) \ge \tau_i^*(y)$ for all $i$. -/
theorem tau_ge_max_tauL_tauStarMax {n : ℕ} [NeZero n] {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hα : ∀ i : Fin n, 0 ≤ α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hg : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ g y) (y : EuclideanSpace ℝ (Fin n)) :
    let τ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun z ↦ max (tauL α yStar f z) (tauStarMax f z) + g z
    0 ≤ τ y ∧ tauL α yStar f y ≤ τ y ∧ tauStarMax f y ≤ τ y ∧
      ∀ i : Fin n, tauStar f y i ≤ τ y := by
  intro τ
  have htauL : tauL α yStar f y ≤ τ y :=
    (le_max_left _ _).trans (le_add_of_nonneg_right (hg y))
  have htauStarMax : tauStarMax f y ≤ τ y :=
    (le_max_right _ _).trans (le_add_of_nonneg_right (hg y))
  have hnonneg : 0 ≤ τ y := (tauL_nonneg hα hderiv y).trans htauL
  exact ⟨hnonneg, htauL, htauStarMax, fun i ↦ (tauStar_le_tauStarMax f y i).trans htauStarMax⟩

/-- **Remark 4.2 (Lyapunov and positivity preservation)**: whenever $y^*$ is an equilibrium of
$f$, $\alpha_i \ge 0$, $\dot{V}_{\mathrm{QLF}}(y) < 0$ for $y \neq y^*$, $f$ is inward on
$\mathbb{R}_+^n$, $\tau(y) \ge \tau_L(y)$ away from $y^*$, $\tau(y) \ge \tau_i^*(y)$ on
$\mathbb{R}_+^n$, and $\phi(\Delta t) > 0$ for $\Delta t > 0$, the NSFD scheme preserves both the
quadratic Lyapunov function and the nonnegative orthant for every step size $\Delta t > 0$. -/
theorem nsfd_preserves_lyapunov_and_positivity {n : ℕ} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 ≤ α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hinward : IsInwardOnNonnegOrthant f)
    (hτL : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτP : ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, tauStar f y i ≤ τ y)
    (hφ : ∀ Δt : ℝ, 0 < Δt → 0 < φ Δt) :
    PreservesDiscreteLyapunov (quadLyapunov α yStar) yStar (nsfdStep f φ τ) ∧
      ∀ Δt > 0, ∀ y₀ ∈ ODE.nonnegOrthant (Fin n), ∀ k : ℕ,
        nsfdTrajectory f φ τ Δt y₀ k ∈ ODE.nonnegOrthant (Fin n) :=
  ⟨preservesDiscreteLyapunov_nsfdStep hf_eq hα hderiv hτL hφ,
   fun Δt hΔt _ hy₀ k ↦
     nsfdTrajectory_mem_nonnegOrthant_of_tauStar_le
       (isInwardOnNonnegOrthant_iff.mp hinward) hτP (hφ Δt hΔt) hy₀ k⟩

/-- **Remark 4.2 (positive-invariance and `tauStarMax` form)**: formulation using positive
invariance of $\mathbb{R}_+^n$ and $\tau(y) \ge \max_i \tau_i^*(y)$ on $\mathbb{R}_+^n$. -/
theorem nsfd_preserves_lyapunov_and_positivity_of_isPositivelyInvariant {n : ℕ} [NeZero n]
    {α : Fin n → ℝ} {yStar : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 ≤ α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ y₀ x)
    (hinv : ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n)))
    (hτL : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτP : ∀ y ∈ ODE.nonnegOrthant (Fin n), tauStarMax f y ≤ τ y)
    (hφ : ∀ Δt : ℝ, 0 < Δt → 0 < φ Δt) :
    PreservesDiscreteLyapunov (quadLyapunov α yStar) yStar (nsfdStep f φ τ) ∧
      ∀ Δt > 0, ∀ y₀ ∈ ODE.nonnegOrthant (Fin n), ∀ k : ℕ,
        nsfdTrajectory f φ τ Δt y₀ k ∈ ODE.nonnegOrthant (Fin n) :=
  nsfd_preserves_lyapunov_and_positivity hf_eq hα hderiv
    (isInwardOnNonnegOrthant_iff.mpr
      (isPositivelyInvariant_nonnegOrthant_implies_inward hex hinv))
    hτL (fun y hy i ↦ (tauStar_le_tauStarMax f y i).trans (hτP y hy)) hφ

/-- **Remark 4.2 (`IsNsfdDenominator` variant)** of `nsfd_preserves_lyapunov_and_positivity`. -/
theorem nsfd_preserves_lyapunov_and_positivity_of_isNsfdDenominator {n : ℕ} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 ≤ α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hinward : IsInwardOnNonnegOrthant f)
    (hτL : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτP : ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, tauStar f y i ≤ τ y)
    (hφ : NumericalAnalysis.IsNsfdDenominator φ) :
    PreservesDiscreteLyapunov (quadLyapunov α yStar) yStar (nsfdStep f φ τ) ∧
      ∀ Δt > 0, ∀ y₀ ∈ ODE.nonnegOrthant (Fin n), ∀ k : ℕ,
        nsfdTrajectory f φ τ Δt y₀ k ∈ ODE.nonnegOrthant (Fin n) :=
  nsfd_preserves_lyapunov_and_positivity hf_eq hα hderiv hinward hτL hτP
    (fun _ hΔt ↦ hφ.pos hΔt)

/-- **Remark 4.2 (continuous-weight Lyapunov, positivity, and discrete GAS)**: adding continuity
of $f$, strict positivity $\alpha_i > 0$, $\tau \ge 0$, and off-equilibrium continuity of $\tau$
yields simultaneous quadratic Lyapunov preservation, positive invariance of $\mathbb{R}_+^n$, and
discrete global asymptotic stability of $y^*$ on both $\mathbb{R}^n$ and $\mathbb{R}_+^n$ for all
step sizes $\Delta t > 0$. -/
theorem nsfd_preserves_lyapunov_positivity_and_gas {n : ℕ} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 < α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hinward : IsInwardOnNonnegOrthant f) (hτ_nn : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ τ y)
    (hτL : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτP : ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, tauStar f y i ≤ τ y)
    (hτ_cont : ContinuousOn τ {y : EuclideanSpace ℝ (Fin n) | y ≠ yStar})
    (hφ : ∀ Δt : ℝ, 0 < Δt → 0 < φ Δt) :
    PreservesDiscreteLyapunov (quadLyapunov α yStar) yStar (nsfdStep f φ τ) ∧
      (∀ Δt > 0, ∀ y₀ ∈ ODE.nonnegOrthant (Fin n), ∀ k : ℕ,
        nsfdTrajectory f φ τ Δt y₀ k ∈ ODE.nonnegOrthant (Fin n)) ∧
      (∀ Δt > 0,
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (nsfdStep f φ τ Δt) Set.univ yStar) ∧
      (∀ Δt > 0,
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (nsfdStep f φ τ Δt) (ODE.nonnegOrthant (Fin n)) yStar) := by
  have hbase := nsfd_preserves_lyapunov_and_positivity hf_eq (fun i ↦ (hα i).le) hderiv hinward
    hτL hτP hφ
  have hgas : ∀ Δt > 0,
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (nsfdStep f φ τ Δt) Set.univ yStar :=
    fun Δt hΔt ↦ nsfd_discreteGAS_of_continuous hf_cont hf_eq hα hderiv hτ_nn hτL hτ_cont
      (hφ Δt hΔt)
  exact ⟨hbase.1, hbase.2, hgas, fun Δt hΔt ↦ (hgas Δt hΔt).mono (Set.subset_univ _)⟩

/-- **Remark 4.2 (compact-bounded-weight Lyapunov, positivity, and discrete GAS)**: replacing
off-equilibrium continuity of $\tau$ with boundedness above on compact sets still yields
simultaneous quadratic Lyapunov preservation, orthant invariance, and discrete GAS on both
$\mathbb{R}^n$ and $\mathbb{R}_+^n$ for all step sizes $\Delta t > 0$. -/
theorem nsfd_preserves_lyapunov_positivity_and_gas_of_bddAbove_compact {n : ℕ} {α : Fin n → ℝ}
    {yStar : EuclideanSpace ℝ (Fin n)} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 < α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hinward : IsInwardOnNonnegOrthant f)
    (hτL : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτP : ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, tauStar f y i ≤ τ y)
    (hτ_bdd : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → BddAbove (τ '' K))
    (hφ : ∀ Δt : ℝ, 0 < Δt → 0 < φ Δt) :
    PreservesDiscreteLyapunov (quadLyapunov α yStar) yStar (nsfdStep f φ τ) ∧
      (∀ Δt > 0, ∀ y₀ ∈ ODE.nonnegOrthant (Fin n), ∀ k : ℕ,
        nsfdTrajectory f φ τ Δt y₀ k ∈ ODE.nonnegOrthant (Fin n)) ∧
      (∀ Δt > 0,
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (nsfdStep f φ τ Δt) Set.univ yStar) ∧
      (∀ Δt > 0,
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (nsfdStep f φ τ Δt) (ODE.nonnegOrthant (Fin n)) yStar) := by
  have hbase := nsfd_preserves_lyapunov_and_positivity hf_eq (fun i ↦ (hα i).le) hderiv hinward
    hτL hτP hφ
  have hgas : ∀ Δt > 0,
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (nsfdStep f φ τ Δt) Set.univ yStar :=
    fun Δt hΔt ↦ nsfd_discreteGAS_of_bddAbove_compact hf_cont hf_eq hα hderiv hτL hτ_bdd
      (hφ Δt hΔt)
  exact ⟨hbase.1, hbase.2, hgas, fun Δt hΔt ↦ (hgas Δt hΔt).mono (Set.subset_univ _)⟩

/-- **Remark 4.2 (`IsPositivelyInvariant` + `IsNsfdDenominator` + compact-bounded form)**:
convenient packaged theorem matching `IsPositivelyInvariant`, `tauStarMax`, and
`NumericalAnalysis.IsNsfdDenominator`. -/
theorem nsfd_preserves_lyapunov_positivity_and_gas_of_isPositivelyInvariant_bddAbove {n : ℕ}
    [NeZero n] {α : Fin n → ℝ} {yStar : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_eq : IsEquilibrium f yStar) (hα : ∀ i : Fin n, 0 < α i)
    (hderiv : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → quadLyapunovDeriv α yStar f y < 0)
    (hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ y₀ x)
    (hinv : ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n)))
    (hτL : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ yStar → tauL α yStar f y ≤ τ y)
    (hτP : ∀ y ∈ ODE.nonnegOrthant (Fin n), tauStarMax f y ≤ τ y)
    (hτ_bdd : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → BddAbove (τ '' K))
    (hφ : NumericalAnalysis.IsNsfdDenominator φ) :
    PreservesDiscreteLyapunov (quadLyapunov α yStar) yStar (nsfdStep f φ τ) ∧
      (∀ Δt > 0, ∀ y₀ ∈ ODE.nonnegOrthant (Fin n), ∀ k : ℕ,
        nsfdTrajectory f φ τ Δt y₀ k ∈ ODE.nonnegOrthant (Fin n)) ∧
      (∀ Δt > 0,
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (nsfdStep f φ τ Δt) Set.univ yStar) ∧
      (∀ Δt > 0,
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (nsfdStep f φ τ Δt) (ODE.nonnegOrthant (Fin n)) yStar) :=
  nsfd_preserves_lyapunov_positivity_and_gas_of_bddAbove_compact hf_cont hf_eq hα hderiv
    (isInwardOnNonnegOrthant_iff.mpr
      (isPositivelyInvariant_nonnegOrthant_implies_inward hex hinv))
    hτL (fun y hy i ↦ (tauStar_le_tauStarMax f y i).trans (hτP y hy)) hτ_bdd
    (fun _ hΔt ↦ hφ.pos hΔt)

end Remark4_2

/-! ### 2. Section 3 Planar Cubic Test System (`\eqref{eq:32}`–`\eqref{eq:32new}`) -/

section Section3PlanarCubic

/-- The Section 3 planar cubic test vector field (`\eqref{eq:32}`):
$f_1(y_0, y_1) = -A y_0^3 + B y_1$, $f_2(y_0, y_1) = -C y_0 - D y_1^3$. -/
noncomputable def cubicTestField (A B C D : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-A * y 0 ^ 3 + B * y 1, -C * y 0 - D * y 1 ^ 3]

/-- Pointwise unfolding of `cubicTestField`. -/
theorem cubicTestField_def (A B C D : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    cubicTestField A B C D y =
      WithLp.toLp 2 ![-A * y 0 ^ 3 + B * y 1, -C * y 0 - D * y 1 ^ 3] := by
  rfl

/-- Zeroth coordinate of `cubicTestField A B C D y`. -/
@[simp, grind =]
theorem cubicTestField_apply_zero (A B C D : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    cubicTestField A B C D y 0 = -A * y 0 ^ 3 + B * y 1 := by
  rfl

/-- First coordinate of `cubicTestField A B C D y`. -/
@[simp, grind =]
theorem cubicTestField_apply_one (A B C D : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    cubicTestField A B C D y 1 = -C * y 0 - D * y 1 ^ 3 := by
  rfl

/-- The origin $0 \in \mathbb{R}^2$ is an equilibrium of `cubicTestField A B C D`. -/
theorem isEquilibrium_cubicTestField (A B C D : ℝ) :
    IsEquilibrium (cubicTestField A B C D) 0 := by
  rw [isEquilibrium_iff]
  ext i
  fin_cases i <;> simp

/-- Continuity of `cubicTestField A B C D` on $\mathbb{R}^2$. -/
theorem continuous_cubicTestField (A B C D : ℝ) : Continuous (cubicTestField A B C D) := by
  have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ -A * y 0 ^ 3 + B * y 1) :=
    (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).pow 3)).add
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1))
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ -C * y 0 - D * y 1 ^ 3) :=
    (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).sub
      (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).pow 3))
  have hpi : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ![-A * y 0 ^ 3 + B * y 1, -C * y 0 - D * y 1 ^ 3]) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact h0; exact h1]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp hpi

/-- Quadratic Lyapunov weights (`\eqref{eq:32new}`) for the Section 3 planar cubic system:
$\alpha_0 = \tfrac{C}{B} \alpha_2$, $\alpha_1 = \alpha_2$. -/
noncomputable def cubicTestWeights (B C α₂ : ℝ) : Fin 2 → ℝ :=
  ![C / B * α₂, α₂]

/-- Function-level unfolding of `cubicTestWeights`. -/
theorem cubicTestWeights_def (B C α₂ : ℝ) :
    cubicTestWeights B C α₂ = ![C / B * α₂, α₂] := by
  rfl

/-- Zeroth weight of `cubicTestWeights B C α₂`. -/
@[simp, grind =]
theorem cubicTestWeights_apply_zero (B C α₂ : ℝ) :
    cubicTestWeights B C α₂ 0 = C / B * α₂ := by
  rfl

/-- First weight of `cubicTestWeights B C α₂`. -/
@[simp, grind =]
theorem cubicTestWeights_apply_one (B C α₂ : ℝ) :
    cubicTestWeights B C α₂ 1 = α₂ := by
  rfl

/-- Strict positivity of `cubicTestWeights B C α₂` whenever $B, C, \alpha_2 > 0$. -/
theorem cubicTestWeights_pos {B C α₂ : ℝ} (hB : 0 < B) (hC : 0 < C) (hα₂ : 0 < α₂) :
    ∀ i : Fin 2, 0 < cubicTestWeights B C α₂ i := by
  intro i
  fin_cases i
  · exact mul_pos (div_pos hC hB) hα₂
  · exact hα₂

/-- Exact Lie derivative formula (`\label{sec3}`) for `cubicTestField` with `cubicTestWeights`:
$\dot{V}(y_0, y_1) = -2 (C/B \alpha_2) A y_0^4 - 2 \alpha_2 D y_1^4$ whenever $B \neq 0$. -/
theorem quadLyapunovDeriv_cubicTestField {A B C D α₂ : ℝ} (hB : B ≠ 0)
    (y : EuclideanSpace ℝ (Fin 2)) :
    quadLyapunovDeriv (cubicTestWeights B C α₂) 0 (cubicTestField A B C D) y =
      -2 * (C / B * α₂) * A * y 0 ^ 4 - 2 * α₂ * D * y 1 ^ 4 := by
  rw [quadLyapunovDeriv_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.zero_apply, sub_zero, cubicTestWeights_apply_zero,
    cubicTestWeights_apply_one, cubicTestField_apply_zero, cubicTestField_apply_one]
  field_simp [hB]
  ring

/-- Strict negative definiteness of `quadLyapunovDeriv` away from $0$ for `cubicTestField`
whenever $A, B, C, D, \alpha_2 > 0$. -/
theorem quadLyapunovDeriv_cubicTestField_neg {A B C D α₂ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (hα₂ : 0 < α₂) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    quadLyapunovDeriv (cubicTestWeights B C α₂) 0 (cubicTestField A B C D) y < 0 := by
  rw [quadLyapunovDeriv_cubicTestField hB.ne']
  have hc0 : 0 < 2 * (C / B * α₂) * A := by positivity
  have hc1 : 0 < 2 * α₂ * D := by positivity
  have hxy : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
    by_contra! h
    exact hy (PiLp.ext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  rcases hxy with hy0 | hy1
  · have h4 : 0 < y 0 ^ 4 := by
      rw [show y 0 ^ 4 = (y 0 ^ 2) ^ 2 by ring]
      exact sq_pos_of_pos (sq_pos_of_ne_zero hy0)
    have hpos0 : 0 < 2 * (C / B * α₂) * A * y 0 ^ 4 := mul_pos hc0 h4
    have hnn1 : 0 ≤ 2 * α₂ * D * y 1 ^ 4 := by positivity
    linarith
  · have hnn0 : 0 ≤ 2 * (C / B * α₂) * A * y 0 ^ 4 := by positivity
    have h4 : 0 < y 1 ^ 4 := by
      rw [show y 1 ^ 4 = (y 1 ^ 2) ^ 2 by ring]
      exact sq_pos_of_pos (sq_pos_of_ne_zero hy1)
    have hpos1 : 0 < 2 * α₂ * D * y 1 ^ 4 := mul_pos hc1 h4
    linarith

/-- Global asymptotic stability of the origin for `cubicTestField A B C D` whenever
$A, B, C, D > 0$ (Section 3, `\eqref{eq:32new}`). -/
theorem isGloballyAsymptoticallyStable_cubicTestField {A B C D : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) :
    ODE.IsGloballyAsymptoticallyStableIn (cubicTestField A B C D) Set.univ 0 :=
  isGloballyAsymptoticallyStableIn_of_quadLyapunovDeriv_neg
    (continuous_cubicTestField A B C D) (isEquilibrium_cubicTestField A B C D)
    (cubicTestWeights_pos hB hC zero_lt_one)
    fun _ hy ↦ quadLyapunovDeriv_cubicTestField_neg hA hB hC hD zero_lt_one hy

/-- Exact critical weight formula $\tau_L(y)$ for `cubicTestField` whenever $B \neq 0$ (holding
globally including at $y = 0$ by totalized division $0 / 0 = 0$). -/
theorem tauL_cubicTestField_eq {A B C D α₂ : ℝ} (hB : B ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    tauL (cubicTestWeights B C α₂) 0 (cubicTestField A B C D) y =
      ((C / B * α₂) * (-A * y 0 ^ 3 + B * y 1) ^ 2 + α₂ * (-C * y 0 - D * y 1 ^ 3) ^ 2) /
        (2 * A * (C / B * α₂) * y 0 ^ 4 + 2 * D * α₂ * y 1 ^ 4) := by
  rw [tauL_apply, Fin.sum_univ_two, quadLyapunovDeriv_cubicTestField hB]
  simp only [Fin.isValue, cubicTestWeights_apply_zero, cubicTestWeights_apply_one,
    cubicTestField_apply_zero, cubicTestField_apply_one]
  rw [show -2 * (C / B * α₂) * A * y 0 ^ 4 - 2 * α₂ * D * y 1 ^ 4 =
      -(2 * A * (C / B * α₂) * y 0 ^ 4 + 2 * D * α₂ * y 1 ^ 4) by ring, neg_div_neg_eq]

/-- Unconditional quadratic Lyapunov preservation of the Section 3 NSFD scheme with
$\tau(y) = \tau_L(y) + g(y)$ ($g \ge 0$) for any positive denominator $\phi$. -/
theorem preservesDiscreteLyapunov_nsfd_cubicTestField {A B C D α₂ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (hα₂ : 0 < α₂) {φ : ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ g y)
    (hφ : ∀ Δt : ℝ, 0 < Δt → 0 < φ Δt) :
    let α := cubicTestWeights B C α₂
    let τ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ tauL α 0 (cubicTestField A B C D) y + g y
    PreservesDiscreteLyapunov (quadLyapunov α 0) 0 (nsfdStep (cubicTestField A B C D) φ τ) := by
  intro α τ
  exact preservesDiscreteLyapunov_nsfdStep (isEquilibrium_cubicTestField A B C D)
    (fun i ↦ (cubicTestWeights_pos hB hC hα₂ i).le)
    (fun _ hy ↦ quadLyapunovDeriv_cubicTestField_neg hA hB hC hD hα₂ hy)
    (fun y _ ↦ tauL_le_tauL_add α 0 (cubicTestField A B C D) hg y) hφ

/-- Dynamic consistency with discrete GAS for the Section 3 NSFD scheme with
$\tau(y) = \tau_L(y) + g(y)$ ($g \ge 0$, continuous away from $0$) and any
$\phi(\Delta t) > 0$. -/
theorem nsfd_discreteGAS_cubicTestField {A B C D α₂ : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < D) (hα₂ : 0 < α₂) {φ : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ g y)
    (hg_cont : ContinuousOn g {y : EuclideanSpace ℝ (Fin 2) | y ≠ 0})
    (hφ : ∀ Δt : ℝ, 0 < Δt → 0 < φ Δt) {Δt : ℝ} (hΔt : 0 < Δt) :
    let α := cubicTestWeights B C α₂
    let τ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ tauL α 0 (cubicTestField A B C D) y + g y
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (nsfdStep (cubicTestField A B C D) φ τ Δt) Set.univ 0 := by
  intro α τ
  exact (tauL_add_nonneg_ge (continuous_cubicTestField A B C D)
    (isEquilibrium_cubicTestField A B C D) (cubicTestWeights_pos hB hC hα₂)
    (fun _ hy ↦ quadLyapunovDeriv_cubicTestField_neg hA hB hC hD hα₂ hy)
    hg hg_cont hφ hΔt).2.2.2.2

/-- **Section 3 paper NSFD benchmark**: with $(A, B, C, D) = (4/25, 1, 1, 1/10)$,
$\alpha = ![1, 1]$, $\phi = \mathrm{id}$, and $\tau(y) = \tau_L(y) + 1/1000$, the NSFD scheme
preserves $V(y) = y_0^2 + y_1^2$ and discrete GAS for every step size $\Delta t > 0$ (including
$\Delta t \in \{1, 4/5, 1/1000\}$). -/
theorem nsfd_cubicTestField_benchmark :
    let f := cubicTestField (4 / 25) 1 1 (1 / 10)
    let α : Fin 2 → ℝ := ![1, 1]
    let τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ tauL α 0 f y + (1 / 1000 : ℝ)
    PreservesDiscreteLyapunov (quadLyapunov α 0) 0 (nsfdStep f id τ) ∧
      (∀ Δt > 0, Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (nsfdStep f id τ Δt) Set.univ 0) ∧
      (∀ Δt ∈ ({1, 4 / 5, 1 / 1000} : Set ℝ),
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (nsfdStep f id τ Δt) Set.univ 0) := by
  intro f α τ
  have hα_eq : cubicTestWeights 1 1 1 = α := by
    ext i
    fin_cases i <;> simp [α]
  have hg_nn : ∀ y : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ≤ 1 / 1000 := fun _ ↦ by norm_num
  have hg_cont : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 1000 : ℝ))
      {y : EuclideanSpace ℝ (Fin 2) | y ≠ 0} := continuousOn_const
  have hpres : PreservesDiscreteLyapunov (quadLyapunov α 0) 0 (nsfdStep f id τ) := by
    simpa only [f, τ, hα_eq] using preservesDiscreteLyapunov_nsfd_cubicTestField
      (φ := id) (by norm_num) one_pos one_pos (by norm_num) one_pos hg_nn (fun _ h ↦ h)
  have hgas : ∀ Δt > 0,
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (nsfdStep f id τ Δt) Set.univ 0 := by
    intro Δt hΔt
    simpa only [f, τ, hα_eq] using nsfd_discreteGAS_cubicTestField
      (φ := id) (by norm_num) one_pos one_pos (by norm_num) one_pos
      hg_nn hg_cont (fun _ h ↦ h) hΔt
  refine ⟨hpres, hgas, fun Δt hmem ↦ ?_⟩
  rcases hmem with rfl | rfl | rfl
  · exact hgas 1 one_pos
  · exact hgas (4 / 5) (by norm_num)
  · exact hgas (1 / 1000) (by norm_num)

/-- Identification of the explicit 1-stage `forwardEulerTableau.explicitStep` with
`forwardEulerStep`. -/
theorem forwardEulerTableau_explicitStep_eq_forwardEulerStep
    {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (h : ℝ) (y₀ : E) :
    forwardEulerTableau.explicitStep f h y₀ = forwardEulerStep f h y₀ := by
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_one,
    forwardEulerTableau_weights_apply, ButcherTableau.explicitStages_zero,
    one_smul, forwardEulerStep_apply]

/-- **Section 3 benchmark (Forward Euler failure)**: at $(A, B, C, D) = (4/25, 1, 1, 1/10)$,
$\alpha = ![1, 1]$, $y_0 = (1/2, 1/100)$, and $\Delta t = 4/5$, Forward Euler increases the
quadratic Lyapunov function at step $0$, hence violates `PreservesDiscreteLyapunov`. -/
theorem forwardEulerStep_cubicTestField_not_preserves :
    let f := cubicTestField (4 / 25) 1 1 (1 / 10)
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 100]
    0 < discreteLyapunovDiff (quadLyapunov ![1, 1] 0) (forwardEulerStep f) (4 / 5) y₀ ∧
      ¬ PreservesDiscreteLyapunov (quadLyapunov ![1, 1] 0) 0 (forwardEulerStep f) ∧
      ¬ PreservesDiscreteLyapunov (quadLyapunov ![1, 1] 0) 0
          (forwardEulerTableau.explicitStep f) := by
  intro f y₀
  have hdiff :
      0 < discreteLyapunovDiff (quadLyapunov ![1, 1] 0) (forwardEulerStep f) (4 / 5) y₀ := by
    rw [discreteLyapunovDiff_apply, quadLyapunov_apply, quadLyapunov_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      forwardEulerStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      cubicTestField_apply_zero, cubicTestField_apply_one, f, y₀]
    norm_num
  have hy₀_ne : y₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [y₀, PiLp.zero_apply, Matrix.cons_val_zero] at h0
    norm_num at h0
  have hnot_fe : ¬ PreservesDiscreteLyapunov (quadLyapunov ![1, 1] 0) 0 (forwardEulerStep f) := by
    intro hpres
    exact hdiff.not_gt
      ((preservesDiscreteLyapunov_iff.mp hpres).2 (4 / 5) (by norm_num) y₀ hy₀_ne)
  have hnot_tab :
      ¬ PreservesDiscreteLyapunov (quadLyapunov ![1, 1] 0) 0
        (forwardEulerTableau.explicitStep f) := by
    intro hpres
    have heq : forwardEulerTableau.explicitStep f = forwardEulerStep f := by
      ext h y i
      rw [forwardEulerTableau_explicitStep_eq_forwardEulerStep]
    exact hnot_fe (heq ▸ hpres)
  exact ⟨hdiff, hnot_fe, hnot_tab⟩

/-- **Section 3 benchmark (Explicit Heun / trapezoidal RK2 failure)**: at
$(A, B, C, D) = (4/25, 1, 1, 1/10)$, $\alpha = ![1, 1]$, $y_0 = (1/2, 1/100)$, and
$\Delta t = 4/5$, the explicit trapezoidal RK2 method (`heunStep` /
`heunTableau.explicitStep`) increases the quadratic Lyapunov function at step $0$, hence violates
`PreservesDiscreteLyapunov`. -/
theorem heunStep_cubicTestField_not_preserves :
    let f := cubicTestField (4 / 25) 1 1 (1 / 10)
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 100]
    0 < discreteLyapunovDiff (quadLyapunov ![1, 1] 0) (heunStep f) (4 / 5) y₀ ∧
      ¬ PreservesDiscreteLyapunov (quadLyapunov ![1, 1] 0) 0 (heunStep f) ∧
      ¬ PreservesDiscreteLyapunov (quadLyapunov ![1, 1] 0) 0 (heunTableau.explicitStep f) := by
  intro f y₀
  have hdiff : 0 < discreteLyapunovDiff (quadLyapunov ![1, 1] 0) (heunStep f) (4 / 5) y₀ := by
    rw [discreteLyapunovDiff_apply, quadLyapunov_apply, quadLyapunov_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      heunStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      cubicTestField_apply_zero, cubicTestField_apply_one, f, y₀]
    norm_num
  have hy₀_ne : y₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [y₀, PiLp.zero_apply, Matrix.cons_val_zero] at h0
    norm_num at h0
  have hnot_heun : ¬ PreservesDiscreteLyapunov (quadLyapunov ![1, 1] 0) 0 (heunStep f) := by
    intro hpres
    exact hdiff.not_gt
      ((preservesDiscreteLyapunov_iff.mp hpres).2 (4 / 5) (by norm_num) y₀ hy₀_ne)
  have hnot_tab :
      ¬ PreservesDiscreteLyapunov (quadLyapunov ![1, 1] 0) 0 (heunTableau.explicitStep f) := by
    intro hpres
    have heq : heunTableau.explicitStep f = heunStep f := by
      ext h y i
      rw [heunTableau_explicitStep_eq_heunStep]
    exact hnot_heun (heq ▸ hpres)
  exact ⟨hdiff, hnot_heun, hnot_tab⟩

/-! #### Section 3 Numerator Exponent Typo Counterexample (L327) -/

/-- The erroneous Section 3 formula for $\tau_L(y)$ printed in the unnumbered display at L327,
having $-C y_0^4 - D y_1^4$ in place of $f_2(y) = -C y_0 - D y_1^3$. -/
noncomputable def cubicTestTauLTypo (A B C D α₁ α₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (α₁ * (-A * y 0 ^ 3 + B * y 1) ^ 2 + α₂ * (-C * y 0 ^ 4 - D * y 1 ^ 4) ^ 2) /
    (2 * A * α₁ * y 0 ^ 4 + 2 * D * α₂ * y 1 ^ 4)

/-- Function-level unfolding of `cubicTestTauLTypo`. -/
theorem cubicTestTauLTypo_def (A B C D α₁ α₂ : ℝ) :
    cubicTestTauLTypo A B C D α₁ α₂ = fun y ↦
      (α₁ * (-A * y 0 ^ 3 + B * y 1) ^ 2 + α₂ * (-C * y 0 ^ 4 - D * y 1 ^ 4) ^ 2) /
        (2 * A * α₁ * y 0 ^ 4 + 2 * D * α₂ * y 1 ^ 4) := by
  rfl

/-- Pointwise evaluation of `cubicTestTauLTypo`. -/
@[simp, grind =]
theorem cubicTestTauLTypo_apply (A B C D α₁ α₂ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    cubicTestTauLTypo A B C D α₁ α₂ y =
      (α₁ * (-A * y 0 ^ 3 + B * y 1) ^ 2 + α₂ * (-C * y 0 ^ 4 - D * y 1 ^ 4) ^ 2) /
        (2 * A * α₁ * y 0 ^ 4 + 2 * D * α₂ * y 1 ^ 4) := by
  rfl

/-- **Sub-threshold $\tau_L$ typo witness**: at
$(A, B, C, D) = (4/25, 1, 1, 1/10)$, $\alpha = ![1, 1]$, and $y = (1/2, 0)$, the printed L327
formula evaluates to $0.2153125$, strictly below the true critical threshold
$\tau_L(y) = 12.52$. -/
theorem cubicTestTauLTypo_lt_tauL_witness :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    cubicTestTauLTypo (4 / 25) 1 1 (1 / 10) 1 1 y <
      tauL (cubicTestWeights 1 1 1) 0 (cubicTestField (4 / 25) 1 1 (1 / 10)) y := by
  intro y
  rw [tauL_cubicTestField_eq one_ne_zero, cubicTestTauLTypo_apply]
  simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- **Failure of Lyapunov preservation under the L327 typo**: using the printed L327 formula
plus `1 / 1000` with $\phi = \mathrm{id}$ and $\Delta t = 1$ at $y = (1/2, 0)$ yields a strictly
positive Lyapunov increment $\Delta V > 0$, so `PreservesDiscreteLyapunov` fails. -/
theorem cubicTestTauLTypo_not_preserves :
    let f := cubicTestField (4 / 25) 1 1 (1 / 10)
    let τTypo : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ cubicTestTauLTypo (4 / 25) 1 1 (1 / 10) 1 1 y + (1 / 1000 : ℝ)
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    0 < discreteLyapunovDiff (quadLyapunov ![1, 1] 0) (nsfdStep f id τTypo) 1 y ∧
      ¬ PreservesDiscreteLyapunov (quadLyapunov ![1, 1] 0) 0 (nsfdStep f id τTypo) := by
  intro f τTypo y
  have hdiff :
      0 < discreteLyapunovDiff (quadLyapunov ![1, 1] 0) (nsfdStep f id τTypo) 1 y := by
    rw [discreteLyapunovDiff_apply, quadLyapunov_apply, quadLyapunov_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      nsfdStep_apply, id_eq, cubicTestField_apply_zero, cubicTestField_apply_one,
      cubicTestTauLTypo_apply, f, τTypo, y]
    norm_num
  have hy_ne : y ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [y, PiLp.zero_apply, Matrix.cons_val_zero] at h0
    norm_num at h0
  refine ⟨hdiff, fun hpres ↦
    hdiff.not_gt ((preservesDiscreteLyapunov_iff.mp hpres).2 1 one_pos y hy_ne)⟩

end Section3PlanarCubic

/-! ### 3. Coupled 2D Interior-Equilibrium Joint Non-Vacuity Witness -/

section JointNonVacuityWitness

/-- Coupled planar Metzler linear-affine vector field
$f(y_0, y_1) = (-2 y_0 + y_1 + 1,\; y_0 - 2 y_1 + 1)$ with unique interior equilibrium
$(1, 1)$. -/
noncomputable def coupledMetzlerField (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2 * y 0 + y 1 + 1, y 0 - 2 * y 1 + 1]

/-- Vector-level unfolding of `coupledMetzlerField`. -/
theorem coupledMetzlerField_def (y : EuclideanSpace ℝ (Fin 2)) :
    coupledMetzlerField y = WithLp.toLp 2 ![-2 * y 0 + y 1 + 1, y 0 - 2 * y 1 + 1] := by
  rfl

/-- Zeroth coordinate of `coupledMetzlerField y`. -/
@[simp, grind =]
theorem coupledMetzlerField_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    coupledMetzlerField y 0 = -2 * y 0 + y 1 + 1 := by
  rfl

/-- First coordinate of `coupledMetzlerField y`. -/
@[simp, grind =]
theorem coupledMetzlerField_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    coupledMetzlerField y 1 = y 0 - 2 * y 1 + 1 := by
  rfl

/-- Strict interior equilibrium $(1, 1) \in \mathbb{R}_+^2$ of `coupledMetzlerField`. -/
noncomputable def coupledMetzlerEquilibrium : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- Vector-level unfolding of `coupledMetzlerEquilibrium`. -/
theorem coupledMetzlerEquilibrium_def :
    coupledMetzlerEquilibrium = WithLp.toLp 2 ![1, 1] := by
  rfl

/-- Zeroth coordinate of `coupledMetzlerEquilibrium`. -/
@[simp, grind =]
theorem coupledMetzlerEquilibrium_apply_zero : coupledMetzlerEquilibrium 0 = 1 := by
  rfl

/-- First coordinate of `coupledMetzlerEquilibrium`. -/
@[simp, grind =]
theorem coupledMetzlerEquilibrium_apply_one : coupledMetzlerEquilibrium 1 = 1 := by
  rfl

/-- Combined Lyapunov–positivity weight function for `coupledMetzlerField`:
$\tau(y) = \max(\tau_L(y), \mathbf{1}_{y \in \mathbb{R}_+^2} \tau_{\max}^*(y)) + 1$. -/
noncomputable def coupledMetzlerTau (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (tauL ![1, 1] coupledMetzlerEquilibrium coupledMetzlerField y)
    (if 0 ≤ y 0 ∧ 0 ≤ y 1 then tauStarMax coupledMetzlerField y else 0) + 1

/-- Function-level unfolding of `coupledMetzlerTau`. -/
theorem coupledMetzlerTau_def :
    coupledMetzlerTau = fun y ↦
      max (tauL ![1, 1] coupledMetzlerEquilibrium coupledMetzlerField y)
        (if 0 ≤ y 0 ∧ 0 ≤ y 1 then tauStarMax coupledMetzlerField y else 0) + 1 := by
  rfl

/-- Pointwise evaluation of `coupledMetzlerTau`. -/
@[simp, grind =]
theorem coupledMetzlerTau_apply (y : EuclideanSpace ℝ (Fin 2)) :
    coupledMetzlerTau y =
      max (tauL ![1, 1] coupledMetzlerEquilibrium coupledMetzlerField y)
        (if 0 ≤ y 0 ∧ 0 ≤ y 1 then tauStarMax coupledMetzlerField y else 0) + 1 := by
  rfl

private lemma isEquilibrium_coupledMetzlerField :
    IsEquilibrium coupledMetzlerField coupledMetzlerEquilibrium := by
  rw [isEquilibrium_iff]
  ext i
  fin_cases i <;> simp <;> norm_num

private lemma coupledMetzlerEquilibrium_mem_nonnegOrthant :
    coupledMetzlerEquilibrium ∈ ODE.nonnegOrthant (Fin 2) := by
  rw [ODE.mem_nonnegOrthant_iff]
  intro i
  fin_cases i <;> simp

private lemma lipschitzWith_coupledMetzlerField : LipschitzWith 3 coupledMetzlerField := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.sub_apply, coupledMetzlerField_apply_zero,
    coupledMetzlerField_apply_one]
  nlinarith [sq_nonneg ((x 0 - y 0) + (x 1 - y 1))]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma continuous_coupledMetzlerField : Continuous coupledMetzlerField :=
  lipschitzWith_coupledMetzlerField.continuous

private lemma isPositivelyInvariant_coupledMetzlerField :
    ODE.IsPositivelyInvariant coupledMetzlerField (ODE.nonnegOrthant (Fin 2)) := by
  have hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin 2),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
        ODE.IsGlobalForwardODESol coupledMetzlerField Set.univ y₀ x := by
    intro y₀ _
    let x := fun t ↦ TauCeti.flowOfLipschitz coupledMetzlerField
      lipschitzWith_coupledMetzlerField t y₀
    exact ⟨x, Flow.map_zero_apply _ y₀, fun _ _ ↦ Set.mem_univ _, fun t _ ↦
      (TauCeti.hasDerivAt_flowOfLipschitz
        lipschitzWith_coupledMetzlerField y₀ t).hasDerivWithinAt⟩
  refine (isPositivelyInvariant_nonnegOrthant_iff
    lipschitzWith_coupledMetzlerField.locallyLipschitz.locallyLipschitzOn hex).mpr ?_
  intro y hy i hyi
  have hy_nn := ODE.mem_nonnegOrthant_iff.mp hy
  rcases fin2_cases i with rfl | rfl
  · simp only [coupledMetzlerField_apply_zero, hyi]
    linarith [hy_nn 1]
  · simp only [coupledMetzlerField_apply_one, hyi]
    linarith [hy_nn 0]

private lemma quadLyapunovDeriv_coupledMetzlerField_eq (y : EuclideanSpace ℝ (Fin 2)) :
    quadLyapunovDeriv ![1, 1] coupledMetzlerEquilibrium coupledMetzlerField y =
      -4 * ((y 0 - 1) ^ 2 - (y 0 - 1) * (y 1 - 1) + (y 1 - 1) ^ 2) := by
  rw [quadLyapunovDeriv_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    coupledMetzlerEquilibrium_apply_zero, coupledMetzlerEquilibrium_apply_one,
    coupledMetzlerField_apply_zero, coupledMetzlerField_apply_one]
  ring

private lemma quadLyapunovDeriv_coupledMetzlerField_neg {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ≠ coupledMetzlerEquilibrium) :
    quadLyapunovDeriv ![1, 1] coupledMetzlerEquilibrium coupledMetzlerField y < 0 := by
  rw [quadLyapunovDeriv_coupledMetzlerField_eq]
  have hne : y 0 - 1 ≠ 0 ∨ y 1 - 1 ≠ 0 := by
    by_contra! h
    refine hy (PiLp.ext fun i ↦ ?_)
    rcases fin2_cases i with rfl | rfl
    · rw [coupledMetzlerEquilibrium_apply_zero]; linarith [h.1]
    · rw [coupledMetzlerEquilibrium_apply_one]; linarith [h.2]
  have hsum_pos : 0 < (y 0 - 1) ^ 2 + (y 1 - 1) ^ 2 := by
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  nlinarith [sq_nonneg ((y 0 - 1) - (y 1 - 1))]

private lemma tauL_coupledMetzlerField_le (y : EuclideanSpace ℝ (Fin 2)) :
    tauL ![1, 1] coupledMetzlerEquilibrium coupledMetzlerField y ≤ 3 / 2 := by
  by_cases hy : y = coupledMetzlerEquilibrium
  · rw [hy, tauL_self]
    norm_num
  · have hneg : quadLyapunovDeriv ![1, 1] coupledMetzlerEquilibrium coupledMetzlerField y < 0 :=
      quadLyapunovDeriv_coupledMetzlerField_neg hy
    rw [quadLyapunovDeriv_coupledMetzlerField_eq] at hneg
    have hpos : 0 < 4 * ((y 0 - 1) ^ 2 - (y 0 - 1) * (y 1 - 1) + (y 1 - 1) ^ 2) := by linarith
    rw [tauL_apply, quadLyapunovDeriv_coupledMetzlerField_eq, Fin.sum_univ_two,
      show -4 * ((y 0 - 1) ^ 2 - (y 0 - 1) * (y 1 - 1) + (y 1 - 1) ^ 2) =
        -(4 * ((y 0 - 1) ^ 2 - (y 0 - 1) * (y 1 - 1) + (y 1 - 1) ^ 2)) by ring,
      neg_div_neg_eq, div_le_iff₀ hpos]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      coupledMetzlerField_apply_zero, coupledMetzlerField_apply_one]
    nlinarith [sq_nonneg ((y 0 - 1) + (y 1 - 1))]

private lemma bddAbove_image_coupledMetzlerTau (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hK : IsCompact K) :
    BddAbove (coupledMetzlerTau '' K) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  refine ⟨max (3 / 2) (2 * (3 * R + 1)) + 1, ?_⟩
  rintro _ ⟨y, hyK, rfl⟩
  have hy_norm : ‖y‖ ≤ R := (hR₀ y hyK).trans (le_max_left R₀ 0)
  have hy0_abs : |y 0| ≤ R := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le y 0).trans hy_norm
  have hy1_abs : |y 1| ≤ R := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le y 1).trans hy_norm
  have hy0_le : -R ≤ y 0 ∧ y 0 ≤ R := abs_le.mp hy0_abs
  have hy1_le : -R ≤ y 1 ∧ y 1 ≤ R := abs_le.mp hy1_abs
  have hf_le : ∀ i : Fin 2, -coupledMetzlerField y i ≤ 3 * R + 1 := fun i ↦ by
    rcases fin2_cases i with rfl | rfl
    · simp only [coupledMetzlerField_apply_zero]
      linarith [hy0_le.2, hy1_le.1]
    · simp only [coupledMetzlerField_apply_one]
      linarith [hy0_le.1, hy1_le.2]
  have hif_le :
      (if 0 ≤ y 0 ∧ 0 ≤ y 1 then tauStarMax coupledMetzlerField y else 0) ≤
        2 * (3 * R + 1) := by
    split_ifs with hy_orth
    · rw [tauStarMax_le_iff]
      intro i
      rw [tauStar_apply]
      split_ifs with hfi
      · positivity
      · have hfi_neg : coupledMetzlerField y i < 0 := lt_of_not_ge hfi
        have hyi_gt : 1 / 2 < y i := by
          rcases fin2_cases i with rfl | rfl
          · simp only [coupledMetzlerField_apply_zero] at hfi_neg
            linarith [hy_orth.2]
          · simp only [coupledMetzlerField_apply_one] at hfi_neg
            linarith [hy_orth.1]
        rw [div_le_iff₀ (by linarith)]
        have hpos_num : 0 ≤ -coupledMetzlerField y i := neg_nonneg.mpr hfi_neg.le
        nlinarith [hf_le i, hyi_gt]
    · positivity
  rw [coupledMetzlerTau_apply]
  linarith [max_le_max (tauL_coupledMetzlerField_le y) hif_le]

/-- **Coupled 2D interior-equilibrium joint non-vacuity witness**: for `coupledMetzlerField`
centered at `coupledMetzlerEquilibrium = (1, 1)` with weights `α = ![1, 1]`, step denominator
`φ = id`, and `coupledMetzlerTau`:
1. `(1, 1)` is an interior equilibrium in $\mathbb{R}_+^2$;
2. $\mathbb{R}_+^2$ is positively invariant for the continuous-time ODE;
3. `(1, 1)` is globally asymptotically stable in $\mathbb{R}^2$ for the ODE (Theorem 1.1);
4. `nsfdStep` preserves `quadLyapunov ![1, 1] (1, 1)` unconditionally for all $\Delta t > 0$
   (Theorem 2.1);
5. `(1, 1)` is discrete globally asymptotically stable in both $\mathbb{R}^2$ and $\mathbb{R}_+^2$
   for every $\Delta t > 0$; and
6. every NSFD trajectory starting in $\mathbb{R}_+^2$ stays in $\mathbb{R}_+^2$ for all
   $\Delta t > 0$ and all $k \in \mathbb{N}$ (Theorem 4.1 and Remark 4.2). -/
theorem coupledMetzlerField_joint_witness :
    IsEquilibrium coupledMetzlerField coupledMetzlerEquilibrium ∧
      coupledMetzlerEquilibrium ∈ ODE.nonnegOrthant (Fin 2) ∧
      ODE.IsPositivelyInvariant coupledMetzlerField (ODE.nonnegOrthant (Fin 2)) ∧
      ODE.IsGloballyAsymptoticallyStableIn coupledMetzlerField Set.univ
        coupledMetzlerEquilibrium ∧
      PreservesDiscreteLyapunov (quadLyapunov ![1, 1] coupledMetzlerEquilibrium)
        coupledMetzlerEquilibrium (nsfdStep coupledMetzlerField id coupledMetzlerTau) ∧
      (∀ Δt > 0, Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (nsfdStep coupledMetzlerField id coupledMetzlerTau Δt) Set.univ
        coupledMetzlerEquilibrium) ∧
      (∀ Δt > 0, Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (nsfdStep coupledMetzlerField id coupledMetzlerTau Δt) (ODE.nonnegOrthant (Fin 2))
        coupledMetzlerEquilibrium) ∧
      (∀ Δt > 0, ∀ y₀ ∈ ODE.nonnegOrthant (Fin 2), ∀ k : ℕ,
        nsfdTrajectory coupledMetzlerField id coupledMetzlerTau Δt y₀ k ∈
          ODE.nonnegOrthant (Fin 2)) := by
  have hα_pos : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin 2),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
        ODE.IsGlobalForwardODESol coupledMetzlerField Set.univ y₀ x := by
    intro y₀ _
    let x := fun t ↦ TauCeti.flowOfLipschitz coupledMetzlerField
      lipschitzWith_coupledMetzlerField t y₀
    exact ⟨x, Flow.map_zero_apply _ y₀, fun _ _ ↦ Set.mem_univ _, fun t _ ↦
      (TauCeti.hasDerivAt_flowOfLipschitz
        lipschitzWith_coupledMetzlerField y₀ t).hasDerivWithinAt⟩
  have hgas_ode :
      ODE.IsGloballyAsymptoticallyStableIn coupledMetzlerField Set.univ
        coupledMetzlerEquilibrium :=
    isGloballyAsymptoticallyStableIn_of_quadLyapunovDeriv_neg continuous_coupledMetzlerField
      isEquilibrium_coupledMetzlerField hα_pos
      fun _ hy ↦ quadLyapunovDeriv_coupledMetzlerField_neg hy
  have hτL : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ coupledMetzlerEquilibrium →
      tauL ![1, 1] coupledMetzlerEquilibrium coupledMetzlerField y ≤ coupledMetzlerTau y :=
    fun y _ ↦ by
      rw [coupledMetzlerTau_apply]
      exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hτP : ∀ y ∈ ODE.nonnegOrthant (Fin 2),
      tauStarMax coupledMetzlerField y ≤ coupledMetzlerTau y := fun y hy ↦ by
    rw [coupledMetzlerTau_apply, ite_eq_left_iff.mpr fun hnot ↦
      False.elim (hnot ⟨ODE.mem_nonnegOrthant_iff.mp hy 0, ODE.mem_nonnegOrthant_iff.mp hy 1⟩)]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hrem := nsfd_preserves_lyapunov_positivity_and_gas_of_isPositivelyInvariant_bddAbove
    continuous_coupledMetzlerField isEquilibrium_coupledMetzlerField hα_pos
    (fun _ hy ↦ quadLyapunovDeriv_coupledMetzlerField_neg hy) hex
    isPositivelyInvariant_coupledMetzlerField hτL hτP bddAbove_image_coupledMetzlerTau
    NumericalAnalysis.isNsfdDenominator_id
  exact ⟨isEquilibrium_coupledMetzlerField, coupledMetzlerEquilibrium_mem_nonnegOrthant,
    isPositivelyInvariant_coupledMetzlerField, hgas_ode, hrem.1, hrem.2.2.1, hrem.2.2.2, hrem.2.1⟩

end JointNonVacuityWitness

end Papers.arxiv_2312_01471
