module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Amit Acharya, "Hidden
   convexity in the heat, linear transport, and Euler's rigid body equations: A computational
   approach", arXiv:2304.09418 (v1), https://arxiv.org/abs/2304.09418. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2304_09418.AlgebraicDuality
public import Papers.arxiv_2304_09418.HeatDuality
public import Papers.arxiv_2304_09418.HeatFourierSeries
public import Papers.arxiv_2304_09418.HeatWeakForm

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Heat Equation Benchmarks, Dual Gauge Invariance, and Error-Metric Bridges

This module formalizes in Lean under standard Lean axioms the analytic heat equation benchmarks,
forward-heat uniqueness and dual-to-primal (DtP) gauge invariance, steady and transient dual
solutions, and bridges between the discontinuous/smoothed Fourier sine-series solutions and the
dual variational and percentage-error frameworks of Kouskiya and Acharya, `arXiv:2304.09418v1`.

## Main declarations

- `Papers.«arxiv-2304.09418».primalHeat_unique_of_dirichletBC`,
  `Papers.«arxiv-2304.09418».primalHeat_unique_of_mixedBC`,
  `Papers.«arxiv-2304.09418».heatDtP_gauge_invariance_dirichlet`,
  `Papers.«arxiv-2304.09418».heatDtP_gauge_invariance_mixed`: uniqueness of $C^1$ solutions to the
  first-order primal heat system under Dirichlet-right or Neumann-right lateral boundary conditions,
  and gauge invariance of the DtP-generated primal fields `(heatDtPTheta, heatDtPPi)` across
  arbitrary auxiliary dual terminal/lateral boundary conditions.
- `Papers.«arxiv-2304.09418».steadyHeatTheta`, `Papers.«arxiv-2304.09418».steadyHeatPi`,
  `Papers.«arxiv-2304.09418».isPrimalHeatFirstOrder_steadyHeat`,
  `Papers.«arxiv-2304.09418».paperSteadyDualP`, `Papers.«arxiv-2304.09418».paperSteadyDualL`,
  `Papers.«arxiv-2304.09418».paperSteadyDual_counterexample`,
  `Papers.«arxiv-2304.09418».steadyDualP`, `Papers.«arxiv-2304.09418».steadyDualL`,
  `Papers.«arxiv-2304.09418».isDualHeatSolution_steadyDual`,
  `Papers.«arxiv-2304.09418».dualHeatDirichletWeakResidual_steadyDual_eq_zero`: steady primal heat
  solution $\theta(x, t) = 3x + 1$, verification of the discrepancy in the printed steady dual
  ansatz, and the sharp two-parameter steady dual family recovering $\theta(x, t) = 3x + 1$ and
  $\pi(x, t) = 3$ for all $k \neq 0$.
- `Papers.«arxiv-2304.09418».transientHeatTheta`, `Papers.«arxiv-2304.09418».transientHeatPi`,
  `Papers.«arxiv-2304.09418».isPrimalHeatFirstOrder_transientHeat`,
  `Papers.«arxiv-2304.09418».transientHeat_recovery_of_dualSolution`: transient mixed-BC heat
  benchmark $\theta(x, t) = \sin(\pi x / 2) e^{-\pi^2 k t / 4} + 1$ and exact primal recovery from
  any smooth dual solution matching its initial and mixed lateral data.
- `Papers.«arxiv-2304.09418».discontinuousHeatSeries_partial_eq`,
  `Papers.«arxiv-2304.09418».isPrimalHeatFirstOrder_discontinuousHeatSeries_shift`,
  `Papers.«arxiv-2304.09418».smoothedHeatSeries_partial_eq`,
  `Papers.«arxiv-2304.09418».isPrimalHeatFirstOrder_smoothedHeatSeries_shift`,
  `Papers.«arxiv-2304.09418».smoothedHeatSeries_shift`,
  `Papers.«arxiv-2304.09418».smoothedHeatSeries_pointwisePctError_strictAnti`,
  `Papers.«arxiv-2304.09418».smoothedHeatSeries_localRmsPctError_strictAnti`,
  `Papers.«arxiv-2304.09418».smoothedHeatSeries_globalRmsPctError_strictAnti`: space-time PDE and
  first-order primal-system bridges for the discontinuous and smoothed-jump Fourier sine-heat
  series, constant baseline shift identity $\theta_\beta = \theta_0 + \beta$, and strict monotonic
  reduction (plus asymptotic vanishing as $\beta \to +\infty$) of pointwise and $\mathrm{rms}$
  percentage errors under baseline shifts $\beta$.

## Source correspondence

- Subsection 5.1.1 (`\label{sec:steady_heat}`, `\label{eq:heat_p1_primal_bcs}`,
  `\label{eq:dual_heat_hom_l_p}`, `\label{eq:heat_p1_steady_bc}`, `\label{eq:heat_p1_steady_duals}`,
  lines 423–516): DtP gauge invariance under primal uniqueness, steady primal benchmark, and
  steady dual solutions.
- Subsection 5.1.2 (lines 518–555): transient mixed Dirichlet–Neumann heat benchmark and dual
  recovery.
- Subsection 5.1.3 and Appendix B (`\label{eq:heat_p3_initial_condition}`, `\label{heat_p3_exact}`,
  `\label{app:heat_discontinuous}`, lines 558–693 and 1216–1244): first-order primal-system bridges
  for Fourier sine-heat solutions, baseline shift $\beta$, and percentage error measures.

-/

public section

noncomputable section

namespace Papers.arxiv_2304_09418

/-! ### Part 1: Primal Heat Uniqueness and Dual Gauge Invariance Principle -/

/-- Forward-in-time energy dissipation and uniqueness for $C^1$ solutions of the first-order primal
heat system on `[0, L] × [0, T]` whenever the difference $(\theta, \pi) = (\theta_1 - \theta_2,
\pi_1 - \pi_2)$ vanishes at $t = 0$ and satisfies $\theta(0, t)\pi(0, t) = 0$ and
$\theta(L, t)\pi(L, t) = 0$ along the lateral boundaries. -/
private theorem primalHeat_unique_of_orthogBC {k L T : ℝ} (hk : 0 < k) (hL : 0 < L) (hT : 0 < T)
    {θ₁ π₁ θ₂ π₂ : ℝ → ℝ → ℝ}
    (hθ₁ : ContDiff ℝ 1 (Function.uncurry θ₁)) (hπ₁ : ContDiff ℝ 1 (Function.uncurry π₁))
    (hθ₂ : ContDiff ℝ 1 (Function.uncurry θ₂)) (hπ₂ : ContDiff ℝ 1 (Function.uncurry π₂))
    (hsol₁ : IsPrimalHeatFirstOrder k L T θ₁ π₁) (hsol₂ : IsPrimalHeatFirstOrder k L T θ₂ π₂)
    (hinit : ∀ x ∈ Set.Icc 0 L, θ₁ x 0 = θ₂ x 0)
    (hlat0 : ∀ t ∈ Set.Icc 0 T, (θ₁ 0 t - θ₂ 0 t) * (π₁ 0 t - π₂ 0 t) = 0)
    (hlatL : ∀ t ∈ Set.Icc 0 T, (θ₁ L t - θ₂ L t) * (π₁ L t - π₂ L t) = 0) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T, θ₁ x t = θ₂ x t ∧ π₁ x t = π₂ x t := by
  rw [isPrimalHeatFirstOrder_iff] at hsol₁ hsol₂
  let θ : ℝ → ℝ → ℝ := fun x t ↦ θ₁ x t - θ₂ x t
  let π : ℝ → ℝ → ℝ := fun x t ↦ π₁ x t - π₂ x t
  have hθ : ContDiff ℝ 1 (Function.uncurry θ) := by
    change ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Function.uncurry θ₁ q - Function.uncurry θ₂ q)
    exact hθ₁.sub hθ₂
  have hπ : ContDiff ℝ 1 (Function.uncurry π) := by
    change ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Function.uncurry π₁ q - Function.uncurry π₂ q)
    exact hπ₁.sub hπ₂
  have heq1_Ioo : ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, partialX θ x t - π x t = 0 :=
    fun x hx t ht ↦ by
      rcases hsol₁ x hx t ht with ⟨h1, _⟩
      rcases hsol₂ x hx t ht with ⟨h2, _⟩
      change partialX (fun y s ↦ θ₁ y s - θ₂ y s) x t - (π₁ x t - π₂ x t) = 0
      rw [partialX_sub (differentiableAt_partialX_arg hθ₁ x t)
        (differentiableAt_partialX_arg hθ₂ x t)]
      linarith
  have heq2_Ioo : ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, partialT θ x t - k * partialX π x t = 0 :=
    fun x hx t ht ↦ by
      rcases hsol₁ x hx t ht with ⟨_, h1⟩
      rcases hsol₂ x hx t ht with ⟨_, h2⟩
      rw [partialX_const_mul] at h1 h2
      change partialT (fun y s ↦ θ₁ y s - θ₂ y s) x t -
        k * partialX (fun y s ↦ π₁ y s - π₂ y s) x t = 0
      rw [partialT_sub (differentiableAt_partialT_arg hθ₁ x t)
        (differentiableAt_partialT_arg hθ₂ x t),
        partialX_sub (differentiableAt_partialX_arg hπ₁ x t)
        (differentiableAt_partialX_arg hπ₂ x t)]
      linarith
  have hc1 : Continuous (Function.uncurry fun x t ↦ partialX θ x t - π x t) :=
    (continuous_uncurry_partialX hθ).sub hπ.continuous
  have hc2 : Continuous (Function.uncurry fun x t ↦ partialT θ x t - k * partialX π x t) :=
    (continuous_uncurry_partialT hθ).sub (continuous_const.mul (continuous_uncurry_partialX hπ))
  have heq1_Icc := eq_zero_on_Icc_of_eq_zero_on_Ioo hL hT hc1.continuousOn heq1_Ioo
  have heq2_Icc := eq_zero_on_Icc_of_eq_zero_on_Ioo hL hT hc2.continuousOn heq2_Ioo
  have hderivE : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (dualHeatSliceEnergy L θ) (-k * ∫ x in (0 : ℝ)..L, (π x s) ^ 2) s :=
    fun s hs ↦ by
      have hraw := hasDerivAt_dualHeatSliceEnergy_raw L hθ s
      have hibp := spatial_ibp L s hθ hπ
      have hb0 : θ 0 s * π 0 s = 0 := hlat0 s hs
      have hbL : θ L s * π L s = 0 := hlatL s hs
      rw [hbL, hb0, sub_zero] at hibp
      have hi1 := intervalIntegrable_sliceX (F := fun x t ↦ partialX θ x t * π x t) 0 L s
        ((continuous_uncurry_partialX hθ).mul hπ.continuous)
      have hi2 := intervalIntegrable_sliceX (F := fun x t ↦ θ x t * partialX π x t) 0 L s
        (hθ.continuous.mul (continuous_uncurry_partialX hπ))
      have hsplit : (∫ x in (0 : ℝ)..L, partialX θ x s * π x s) +
          (∫ x in (0 : ℝ)..L, θ x s * partialX π x s) = 0 := by
        rwa [← intervalIntegral.integral_add hi1 hi2]
      have hπsq : (∫ x in (0 : ℝ)..L, partialX θ x s * π x s) = ∫ x in (0 : ℝ)..L, (π x s) ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hL.le] at hx
        rw [show partialX θ x s = π x s by linarith [heq1_Icc x hx s hs]]; ring
      have hθt : (∫ x in (0 : ℝ)..L, θ x s * partialT θ x s) =
          k * ∫ x in (0 : ℝ)..L, θ x s * partialX π x s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hL.le] at hx
        rw [show partialT θ x s = k * partialX π x s by linarith [heq2_Icc x hx s hs]]; ring
      have heq_val : (∫ x in (0 : ℝ)..L, θ x s * partialT θ x s) =
          -k * ∫ x in (0 : ℝ)..L, (π x s) ^ 2 := by
        rw [hθt, show (∫ x in (0 : ℝ)..L, θ x s * partialX π x s) =
          -(∫ x in (0 : ℝ)..L, (π x s) ^ 2) by linarith [hsplit, hπsq]]
        ring
      rwa [heq_val] at hraw
  have hE0 : dualHeatSliceEnergy L θ 0 = 0 := by
    rw [dualHeatSliceEnergy_apply]
    have hint0 : (∫ x in (0 : ℝ)..L, (θ x 0) ^ 2) = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hL.le] at hx
      simp [θ, hinit x hx]
    simp [hint0]
  have hθ_zero : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T, θ x t = 0 := fun x hx t ht ↦ by
    have hπ2_cont : Continuous (Function.uncurry fun y s ↦ (π y s) ^ 2) := by
      have heq : (Function.uncurry fun y s ↦ (π y s) ^ 2) =
          fun q : ℝ × ℝ ↦ Function.uncurry π q * Function.uncurry π q := by
        ext ⟨y, s⟩; simp [sq]
      rw [heq]; exact hπ.continuous.mul hπ.continuous
    have hd_int : IntervalIntegrable
        (fun s ↦ -k * ∫ y in (0 : ℝ)..L, (π y s) ^ 2) MeasureTheory.volume 0 t :=
      (intervalIntegrable_intX L 0 t hπ2_cont).const_mul (-k)
    have hftc : (∫ s in (0 : ℝ)..t, -k * ∫ y in (0 : ℝ)..L, (π y s) ^ 2) =
        dualHeatSliceEnergy L θ t - dualHeatSliceEnergy L θ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ by
          rw [Set.uIcc_of_le ht.1] at hs
          exact hderivE s ⟨hs.1, hs.2.trans ht.2⟩)
        hd_int
    have hle_zero : (∫ s in (0 : ℝ)..t, -k * ∫ y in (0 : ℝ)..L, (π y s) ^ 2) ≤ 0 := by
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, k * ∫ y in (0 : ℝ)..L, (π y s) ^ 2 :=
        intervalIntegral.integral_nonneg ht.1 fun s _ ↦
          mul_nonneg hk.le (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
      have hneg_eq : (∫ s in (0 : ℝ)..t, -k * ∫ y in (0 : ℝ)..L, (π y s) ^ 2) =
          -(∫ s in (0 : ℝ)..t, k * ∫ y in (0 : ℝ)..L, (π y s) ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      linarith
    have hEt_zero : dualHeatSliceEnergy L θ t = 0 := by
      linarith [dualHeatSliceEnergy_nonneg hL.le θ t, hftc, hE0, hle_zero]
    rw [dualHeatSliceEnergy_apply] at hEt_zero
    have hint_t : (∫ y in (0 : ℝ)..L, (θ y t) ^ 2) = 0 := by linarith
    have hcont_slice : Continuous fun y ↦ (θ y t) ^ 2 :=
      (hθ.continuous.comp (continuous_id.prodMk continuous_const)).pow 2
    exact sq_eq_zero_iff.mp (eq_zero_on_Icc_of_intervalIntegral_eq_zero hL
      hcont_slice.continuousOn (fun _ _ ↦ sq_nonneg _) hint_t x hx)
  have hπ_Ioo : ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, π x t = 0 := fun x hx t ht ↦ by
    have ht_cc := Set.Ioo_subset_Icc_self ht
    have hθ_ev : ∀ᶠ y in nhds x, θ y t = 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hθ_zero y (Set.Ioo_subset_Icc_self hy) t ht_cc
    have hθx : partialX θ x t = 0 := by
      rw [partialX_apply, Filter.EventuallyEq.deriv_eq hθ_ev, deriv_const]
    linarith [heq1_Icc x (Set.Ioo_subset_Icc_self hx) t ht_cc, hθx]
  have hπ_zero := eq_zero_on_Icc_of_eq_zero_on_Ioo hL hT hπ.continuous.continuousOn hπ_Ioo
  exact fun x hx t ht ↦ ⟨sub_eq_zero.mp (hθ_zero x hx t ht), sub_eq_zero.mp (hπ_zero x hx t ht)⟩

/-- Uniqueness of $C^1$ solutions to the first-order primal heat system on `[0, L] × [0, T]`
(`0 < k`, `0 < L`, `0 < T`) under matching initial condition and Dirichlet lateral boundary
conditions at `x = 0` and `x = L`. -/
theorem primalHeat_unique_of_dirichletBC {k L T : ℝ} (hk : 0 < k) (hL : 0 < L) (hT : 0 < T)
    {θ₁ π₁ θ₂ π₂ : ℝ → ℝ → ℝ}
    (hθ₁ : ContDiff ℝ 1 (Function.uncurry θ₁)) (hπ₁ : ContDiff ℝ 1 (Function.uncurry π₁))
    (hθ₂ : ContDiff ℝ 1 (Function.uncurry θ₂)) (hπ₂ : ContDiff ℝ 1 (Function.uncurry π₂))
    (hsol₁ : IsPrimalHeatFirstOrder k L T θ₁ π₁) (hsol₂ : IsPrimalHeatFirstOrder k L T θ₂ π₂)
    (hinit : ∀ x ∈ Set.Icc 0 L, θ₁ x 0 = θ₂ x 0)
    (hleft : ∀ t ∈ Set.Icc 0 T, θ₁ 0 t = θ₂ 0 t)
    (hright : ∀ t ∈ Set.Icc 0 T, θ₁ L t = θ₂ L t) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T, θ₁ x t = θ₂ x t ∧ π₁ x t = π₂ x t :=
  primalHeat_unique_of_orthogBC hk hL hT hθ₁ hπ₁ hθ₂ hπ₂ hsol₁ hsol₂ hinit
    (fun t ht ↦ by simp [hleft t ht]) (fun t ht ↦ by simp [hright t ht])

/-- Uniqueness of $C^1$ solutions to the first-order primal heat system on `[0, L] × [0, T]`
(`0 < k`, `0 < L`, `0 < T`) under matching initial condition, left Dirichlet boundary condition at
`x = 0`, and right Neumann flux-gradient condition at `x = L`. -/
theorem primalHeat_unique_of_mixedBC {k L T : ℝ} (hk : 0 < k) (hL : 0 < L) (hT : 0 < T)
    {θ₁ π₁ θ₂ π₂ : ℝ → ℝ → ℝ}
    (hθ₁ : ContDiff ℝ 1 (Function.uncurry θ₁)) (hπ₁ : ContDiff ℝ 1 (Function.uncurry π₁))
    (hθ₂ : ContDiff ℝ 1 (Function.uncurry θ₂)) (hπ₂ : ContDiff ℝ 1 (Function.uncurry π₂))
    (hsol₁ : IsPrimalHeatFirstOrder k L T θ₁ π₁) (hsol₂ : IsPrimalHeatFirstOrder k L T θ₂ π₂)
    (hinit : ∀ x ∈ Set.Icc 0 L, θ₁ x 0 = θ₂ x 0)
    (hleft : ∀ t ∈ Set.Icc 0 T, θ₁ 0 t = θ₂ 0 t)
    (hright : ∀ t ∈ Set.Icc 0 T, π₁ L t = π₂ L t) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T, θ₁ x t = θ₂ x t ∧ π₁ x t = π₂ x t :=
  primalHeat_unique_of_orthogBC hk hL hT hθ₁ hπ₁ hθ₂ hπ₂ hsol₁ hsol₂ hinit
    (fun t ht ↦ by simp [hleft t ht]) (fun t ht ↦ by simp [hright t ht])

private theorem contDiff_one_uncurry_heatDtPTheta {p l : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l)) :
    ContDiff ℝ 1 (Function.uncurry (heatDtPTheta p l)) := by
  have heq : Function.uncurry (heatDtPTheta p l) =
      fun q : ℝ × ℝ ↦ Function.uncurry (partialX p) q + Function.uncurry (partialT l) q := by
    ext ⟨x, t⟩; simp [heatDtPTheta_apply]
  rw [heq]
  exact (contDiff_one_uncurry_partialX hp).add (contDiff_one_uncurry_partialT hl)

private theorem contDiff_one_uncurry_heatDtPPi (k : ℝ) {p l : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l)) :
    ContDiff ℝ 1 (Function.uncurry (heatDtPPi k p l)) := by
  have heq : Function.uncurry (heatDtPPi k p l) =
      fun q : ℝ × ℝ ↦ Function.uncurry p q - k * Function.uncurry (partialX l) q := by
    ext ⟨x, t⟩; simp [heatDtPPi_apply]
  rw [heq]
  exact (hp.of_le (by norm_num)).sub (contDiff_const.mul (contDiff_one_uncurry_partialX hl))

/-- Dual gauge invariance under Dirichlet lateral boundary conditions: any two $C^2$ solutions
`(p₁, l₁)` and `(p₂, l₂)` of `IsDualHeatSolution k L T` (`0 < k`, `0 < L`, `0 < T`) whose DtP
temperature traces agree at `t = 0`, `x = 0`, and `x = L` generate the exact same primal fields
`(heatDtPTheta, heatDtPPi)` everywhere on `[0, L] × [0, T]`, regardless of what auxiliary dual
terminal/lateral boundary values `(l_T, l_l, l_r)` are imposed. -/
theorem heatDtP_gauge_invariance_dirichlet {k L T : ℝ} (hk : 0 < k) (hL : 0 < L) (hT : 0 < T)
    {p₁ l₁ p₂ l₂ : ℝ → ℝ → ℝ}
    (hp₁ : ContDiff ℝ 2 (Function.uncurry p₁)) (hl₁ : ContDiff ℝ 2 (Function.uncurry l₁))
    (hp₂ : ContDiff ℝ 2 (Function.uncurry p₂)) (hl₂ : ContDiff ℝ 2 (Function.uncurry l₂))
    (hsol₁ : IsDualHeatSolution k L T p₁ l₁) (hsol₂ : IsDualHeatSolution k L T p₂ l₂)
    (hinit : ∀ x ∈ Set.Icc 0 L, heatDtPTheta p₁ l₁ x 0 = heatDtPTheta p₂ l₂ x 0)
    (hleft : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p₁ l₁ 0 t = heatDtPTheta p₂ l₂ 0 t)
    (hright : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p₁ l₁ L t = heatDtPTheta p₂ l₂ L t) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T,
      heatDtPTheta p₁ l₁ x t = heatDtPTheta p₂ l₂ x t ∧
        heatDtPPi k p₁ l₁ x t = heatDtPPi k p₂ l₂ x t :=
  primalHeat_unique_of_dirichletBC hk hL hT
    (contDiff_one_uncurry_heatDtPTheta hp₁ hl₁) (contDiff_one_uncurry_heatDtPPi k hp₁ hl₁)
    (contDiff_one_uncurry_heatDtPTheta hp₂ hl₂) (contDiff_one_uncurry_heatDtPPi k hp₂ hl₂)
    ((isDualHeatSolution_iff_isPrimalHeatFirstOrder k L T hp₁ hl₁).mp hsol₁)
    ((isDualHeatSolution_iff_isPrimalHeatFirstOrder k L T hp₂ hl₂).mp hsol₂)
    hinit hleft hright

/-- Dual gauge invariance under mixed Dirichlet–Neumann lateral boundary conditions: any two $C^2$
solutions `(p₁, l₁)` and `(p₂, l₂)` of `IsDualHeatSolution k L T` (`0 < k`, `0 < L`, `0 < T`) whose
DtP traces satisfy matching initial temperature at `t = 0`, left temperature at `x = 0`, and right
flux-gradient at `x = L` generate the exact same primal fields `(heatDtPTheta, heatDtPPi)`
everywhere on `[0, L] × [0, T]`, regardless of what auxiliary dual terminal/lateral boundary values
`(l_T, l_l, p_r)` are imposed. -/
theorem heatDtP_gauge_invariance_mixed {k L T : ℝ} (hk : 0 < k) (hL : 0 < L) (hT : 0 < T)
    {p₁ l₁ p₂ l₂ : ℝ → ℝ → ℝ}
    (hp₁ : ContDiff ℝ 2 (Function.uncurry p₁)) (hl₁ : ContDiff ℝ 2 (Function.uncurry l₁))
    (hp₂ : ContDiff ℝ 2 (Function.uncurry p₂)) (hl₂ : ContDiff ℝ 2 (Function.uncurry l₂))
    (hsol₁ : IsDualHeatSolution k L T p₁ l₁) (hsol₂ : IsDualHeatSolution k L T p₂ l₂)
    (hinit : ∀ x ∈ Set.Icc 0 L, heatDtPTheta p₁ l₁ x 0 = heatDtPTheta p₂ l₂ x 0)
    (hleft : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p₁ l₁ 0 t = heatDtPTheta p₂ l₂ 0 t)
    (hright : ∀ t ∈ Set.Icc 0 T, heatDtPPi k p₁ l₁ L t = heatDtPPi k p₂ l₂ L t) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T,
      heatDtPTheta p₁ l₁ x t = heatDtPTheta p₂ l₂ x t ∧
        heatDtPPi k p₁ l₁ x t = heatDtPPi k p₂ l₂ x t :=
  primalHeat_unique_of_mixedBC hk hL hT
    (contDiff_one_uncurry_heatDtPTheta hp₁ hl₁) (contDiff_one_uncurry_heatDtPPi k hp₁ hl₁)
    (contDiff_one_uncurry_heatDtPTheta hp₂ hl₂) (contDiff_one_uncurry_heatDtPPi k hp₂ hl₂)
    ((isDualHeatSolution_iff_isPrimalHeatFirstOrder k L T hp₁ hl₁).mp hsol₁)
    ((isDualHeatSolution_iff_isPrimalHeatFirstOrder k L T hp₂ hl₂).mp hsol₂)
    hinit hleft hright

/-! ### Part 2: Steady Heat Solution, Source Discrepancy, and Repaired Steady Dual Family -/

/-- Exact steady temperature profile $\theta(x, t) = 3x + 1$ for the one-dimensional heat equation
benchmark on $[0, 1]$. -/
def steadyHeatTheta (x _t : ℝ) : ℝ := 3 * x + 1

/-- Definitional unfolding of `steadyHeatTheta`. -/
theorem steadyHeatTheta_def : steadyHeatTheta = fun x _t ↦ 3 * x + 1 := by rfl

/-- Pointwise evaluation of `steadyHeatTheta`. -/
@[simp, grind =]
theorem steadyHeatTheta_apply (x t : ℝ) : steadyHeatTheta x t = 3 * x + 1 := by rfl

/-- Exact steady spatial gradient $\pi(x, t) = 3$ associated with `steadyHeatTheta`. -/
def steadyHeatPi (_x _t : ℝ) : ℝ := 3

/-- Definitional unfolding of `steadyHeatPi`. -/
theorem steadyHeatPi_def : steadyHeatPi = fun _x _t ↦ 3 := by rfl

/-- Pointwise evaluation of `steadyHeatPi`. -/
@[simp, grind =]
theorem steadyHeatPi_apply (x t : ℝ) : steadyHeatPi x t = 3 := by rfl

/-- Smoothness of `steadyHeatTheta` to arbitrary order on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_steadyHeatTheta {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry steadyHeatTheta) := by
  change ContDiff ℝ n (fun q : ℝ × ℝ ↦ 3 * q.1 + 1)
  exact (contDiff_const.mul contDiff_fst).add contDiff_const

/-- Smoothness of `steadyHeatPi` to arbitrary order on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_steadyHeatPi {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry steadyHeatPi) := by
  change ContDiff ℝ n (fun _ : ℝ × ℝ ↦ (3 : ℝ))
  exact contDiff_const

/-- Spatial partial derivative $\partial_x \theta(x, t) = 3$ of `steadyHeatTheta`. -/
theorem partialX_steadyHeatTheta (x t : ℝ) : partialX steadyHeatTheta x t = 3 :=
  partialX_eq_of_hasDerivAt
    ((((hasDerivAt_id x).const_mul 3).add_const 1).congr_deriv (by ring))

/-- `(steadyHeatTheta, steadyHeatPi)` solves the first-order primal heat system
`IsPrimalHeatFirstOrder k L T` for all parameters `k, L, T : ℝ`. -/
theorem isPrimalHeatFirstOrder_steadyHeat (k L T : ℝ) :
    IsPrimalHeatFirstOrder k L T steadyHeatTheta steadyHeatPi := by
  rw [isPrimalHeatFirstOrder_iff]
  intro x _ t _
  rw [partialX_steadyHeatTheta, steadyHeatPi_apply, steadyHeatTheta_def, partialT_const]
  have hkx : partialX (fun y s ↦ k * steadyHeatPi y s) x t = 0 := by
    simp [steadyHeatPi_def]
  rw [hkx]
  exact ⟨by ring, by ring⟩

/-- Initial condition `steadyHeatTheta x 0 = 3 * x + 1`. -/
theorem steadyHeatTheta_init (x : ℝ) : steadyHeatTheta x 0 = 3 * x + 1 := by rfl

/-- Left Dirichlet boundary value `steadyHeatTheta 0 t = 1`. -/
theorem steadyHeatTheta_left (t : ℝ) : steadyHeatTheta 0 t = 1 := by simp

/-- Right Dirichlet boundary value `steadyHeatTheta 1 t = 4`. -/
theorem steadyHeatTheta_right (t : ℝ) : steadyHeatTheta 1 t = 4 := by norm_num [steadyHeatTheta]

/-- Any $C^2$ dual solution `(p, l)` on `[0, 1] × [0, T]` (`0 < k`, `0 < T`) matching the primal
Dirichlet data of `steadyHeatTheta` (regardless of whether `l` satisfies homogeneous or
inhomogeneous terminal/lateral conditions) recovers `(steadyHeatTheta, steadyHeatPi)` everywhere on
`[0, 1] × [0, T]`. -/
theorem steadyHeat_recovery_of_dualSolution {k T : ℝ} (hk : 0 < k) (hT : 0 < T)
    {p l : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l))
    (hsol : IsDualHeatSolution k 1 T p l)
    (hinit : ∀ x ∈ Set.Icc (0 : ℝ) 1, heatDtPTheta p l x 0 = 3 * x + 1)
    (hleft : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p l 0 t = 1)
    (hright : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p l 1 t = 4) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
      heatDtPTheta p l x t = steadyHeatTheta x t ∧
        heatDtPPi k p l x t = steadyHeatPi x t :=
  primalHeat_unique_of_dirichletBC hk zero_lt_one hT
    (contDiff_one_uncurry_heatDtPTheta hp hl) (contDiff_one_uncurry_heatDtPPi k hp hl)
    contDiff_steadyHeatTheta contDiff_steadyHeatPi
    ((isDualHeatSolution_iff_isPrimalHeatFirstOrder k 1 T hp hl).mp hsol)
    (isPrimalHeatFirstOrder_steadyHeat k 1 T)
    (fun x hx ↦ by rw [hinit x hx, steadyHeatTheta_apply])
    (fun t ht ↦ by rw [hleft t ht, steadyHeatTheta_left])
    (fun t ht ↦ by rw [hright t ht, steadyHeatTheta_right])

/-- Printed steady dual field $p(x, t) = \frac{3}{2} x^2 + 2$ from the steady heat example. -/
def paperSteadyDualP (x _t : ℝ) : ℝ := 3 * x ^ 2 / 2 + 2

/-- Definitional unfolding of `paperSteadyDualP`. -/
theorem paperSteadyDualP_def : paperSteadyDualP = fun x _t ↦ 3 * x ^ 2 / 2 + 2 := by rfl

/-- Pointwise evaluation of `paperSteadyDualP`. -/
@[simp, grind =]
theorem paperSteadyDualP_apply (x t : ℝ) : paperSteadyDualP x t = 3 * x ^ 2 / 2 + 2 := by rfl

/-- Printed steady dual field $l(x, t) = \frac{1}{k}\left(\frac{1}{3} x^3 + \frac{1}{2} x^2 -
3x\right)$ from the steady heat example. -/
def paperSteadyDualL (k x _t : ℝ) : ℝ := (1 / k) * (x ^ 3 / 3 + x ^ 2 / 2 - 3 * x)

/-- Definitional unfolding of `paperSteadyDualL`. -/
theorem paperSteadyDualL_def (k : ℝ) :
    paperSteadyDualL k = fun x _t ↦ (1 / k) * (x ^ 3 / 3 + x ^ 2 / 2 - 3 * x) := by rfl

/-- Pointwise evaluation of `paperSteadyDualL`. -/
@[simp, grind =]
theorem paperSteadyDualL_apply (k x t : ℝ) :
    paperSteadyDualL k x t = (1 / k) * (x ^ 3 / 3 + x ^ 2 / 2 - 3 * x) := by rfl

private theorem contDiff_paperSteadyDualP {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry paperSteadyDualP) := by
  change ContDiff ℝ n (fun q : ℝ × ℝ ↦ 3 * q.1 ^ 2 / 2 + 2)
  exact ((contDiff_const.mul (contDiff_fst.pow 2)).div_const 2).add contDiff_const

private theorem contDiff_paperSteadyDualL (k : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (paperSteadyDualL k)) := by
  change ContDiff ℝ n (fun q : ℝ × ℝ ↦ (1 / k) * (q.1 ^ 3 / 3 + q.1 ^ 2 / 2 - 3 * q.1))
  exact contDiff_const.mul
    ((((contDiff_fst.pow 3).div_const 3).add ((contDiff_fst.pow 2).div_const 2)).sub
      (contDiff_const.mul contDiff_fst))

private theorem partialX_paperSteadyDualP (x t : ℝ) :
    partialX paperSteadyDualP x t = 3 * x := by
  refine partialX_eq_of_hasDerivAt ?_
  have hd : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2 / 2 + 2)
      ((3 * ((2 : ℕ) * x ^ (2 - 1))) / 2 + 0) x :=
    (((hasDerivAt_pow 2 x).const_mul 3).div_const 2).add (hasDerivAt_const x 2)
  exact hd.congr_deriv (by norm_num; ring)

private theorem partialX_paperSteadyDualL (k x t : ℝ) :
    partialX (paperSteadyDualL k) x t = (1 / k) * (x ^ 2 + x - 3) := by
  refine partialX_eq_of_hasDerivAt ?_
  have hd3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (((3 : ℕ) * x ^ (3 - 1)) / 3) x :=
    (hasDerivAt_pow 3 x).div_const 3
  have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (((2 : ℕ) * x ^ (2 - 1)) / 2) x :=
    (hasDerivAt_pow 2 x).div_const 2
  have hd1 : HasDerivAt (fun y : ℝ ↦ 3 * y) (3 * 1) x := (hasDerivAt_id x).const_mul 3
  exact (((hd3.add hd2).sub hd1).const_mul (1 / k)).congr_deriv (by norm_num)

/-- Left dual boundary value `paperSteadyDualL 1 0 t = 0`. -/
theorem paperSteadyDualL_left (t : ℝ) : paperSteadyDualL 1 0 t = 0 := by
  norm_num [paperSteadyDualL]

/-- Right dual boundary value `paperSteadyDualL 1 1 t = -13 / 6`. -/
theorem paperSteadyDualL_right (t : ℝ) : paperSteadyDualL 1 1 t = -13 / 6 := by
  norm_num [paperSteadyDualL]

/-- Terminal dual boundary value `paperSteadyDualL 1 x (11 / 10) = x ^ 3 / 3 + x ^ 2 / 2 - 3 * x`
on `[0, 1]`. -/
theorem paperSteadyDualL_top (x : ℝ) :
    paperSteadyDualL 1 x (11 / 10) = x ^ 3 / 3 + x ^ 2 / 2 - 3 * x := by
  simp [paperSteadyDualL]

/-- Applying `heatDtPTheta` to `(paperSteadyDualP, paperSteadyDualL k)` yields `3 * x` rather than
`3 * x + 1`. -/
theorem heatDtPTheta_paperSteadyDual (k x t : ℝ) :
    heatDtPTheta paperSteadyDualP (paperSteadyDualL k) x t = 3 * x := by
  rw [heatDtPTheta_apply, partialX_paperSteadyDualP, paperSteadyDualL_def, partialT_const,
    add_zero]

/-- Applying `heatDtPPi k` (`k ≠ 0`) to `(paperSteadyDualP, paperSteadyDualL k)` yields
`x ^ 2 / 2 - x + 5` rather than `3`. -/
theorem heatDtPPi_paperSteadyDual {k : ℝ} (hk : k ≠ 0) (x t : ℝ) :
    heatDtPPi k paperSteadyDualP (paperSteadyDualL k) x t = x ^ 2 / 2 - x + 5 := by
  rw [heatDtPPi_apply, paperSteadyDualP_apply, partialX_paperSteadyDualL]
  field_simp [hk]; ring

/-- On the benchmark parameters `k = 1`, `L = 1`, `T = 11 / 10`, `(paperSteadyDualP,
paperSteadyDualL 1)` does not solve `IsDualHeatSolution 1 1 (11 / 10)`. -/
theorem not_isDualHeatSolution_paperSteadyDual :
    ¬ IsDualHeatSolution 1 1 (11 / 10) paperSteadyDualP (paperSteadyDualL 1) := by
  intro hsol
  have hpr := (isDualHeatSolution_iff_isPrimalHeatFirstOrder 1 1 (11 / 10)
    contDiff_paperSteadyDualP (contDiff_paperSteadyDualL 1)).mp hsol
  rw [isPrimalHeatFirstOrder_iff] at hpr
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) (11 / 10) := ⟨by norm_num, by norm_num⟩
  have h1 := (hpr (1 / 2) hx (1 / 2) ht).1
  have hd : partialX (heatDtPTheta paperSteadyDualP (paperSteadyDualL 1)) (1 / 2) (1 / 2) = 3 := by
    rw [show heatDtPTheta paperSteadyDualP (paperSteadyDualL 1) = fun x _ ↦ 3 * x by
      ext x s; exact heatDtPTheta_paperSteadyDual 1 x s]
    exact partialX_eq_of_hasDerivAt
      (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).congr_deriv (by ring))
  rw [hd, heatDtPPi_paperSteadyDual one_ne_zero] at h1
  norm_num at h1

/-- Bundled standing-benchmark verification (`k = 1 > 0`, `L = 1 > 0`, `T = 11 / 10 > 0`) for
`(paperSteadyDualP, paperSteadyDualL 1)`: the pair satisfies the stated dual boundary values at
`x = 0`, `x = 1`, and `t = 11 / 10`, yet `heatDtPTheta` evaluates to `3 * x ≠ steadyHeatTheta x t`,
`heatDtPPi` evaluates to `x ^ 2 / 2 - x + 5 ≠ steadyHeatPi x t`, and `IsDualHeatSolution` fails. -/
theorem paperSteadyDual_counterexample :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 11 / 10 ∧
      (∀ t : ℝ, paperSteadyDualL 1 0 t = 0) ∧
      (∀ t : ℝ, paperSteadyDualL 1 1 t = -13 / 6) ∧
      (∀ x : ℝ, paperSteadyDualL 1 x (11 / 10) = x ^ 3 / 3 + x ^ 2 / 2 - 3 * x) ∧
      (∀ x t : ℝ, heatDtPTheta paperSteadyDualP (paperSteadyDualL 1) x t = 3 * x ∧
        heatDtPTheta paperSteadyDualP (paperSteadyDualL 1) x t ≠ steadyHeatTheta x t) ∧
      (∀ x t : ℝ, heatDtPPi 1 paperSteadyDualP (paperSteadyDualL 1) x t = x ^ 2 / 2 - x + 5 ∧
        heatDtPPi 1 paperSteadyDualP (paperSteadyDualL 1) x t ≠ steadyHeatPi x t) ∧
      ¬ IsDualHeatSolution 1 1 (11 / 10) paperSteadyDualP (paperSteadyDualL 1) := by
  refine ⟨zero_lt_one, by norm_num, paperSteadyDualL_left, paperSteadyDualL_right,
    paperSteadyDualL_top, fun x t ↦ ⟨heatDtPTheta_paperSteadyDual 1 x t, ?_⟩,
    fun x t ↦ ⟨heatDtPPi_paperSteadyDual one_ne_zero x t, ?_⟩,
    not_isDualHeatSolution_paperSteadyDual⟩
  · rw [heatDtPTheta_paperSteadyDual, steadyHeatTheta_apply]; linarith
  · rw [heatDtPPi_paperSteadyDual one_ne_zero, steadyHeatPi_apply]
    intro h
    nlinarith [sq_nonneg (x - 1)]

/-- Repaired steady dual field $p(x, t) = \frac{3}{2} x^2 + x + c_p$ parameterized by $c_p \in
\mathbb{R}$. -/
def steadyDualP (c_p x _t : ℝ) : ℝ := 3 * x ^ 2 / 2 + x + c_p

/-- Definitional unfolding of `steadyDualP`. -/
theorem steadyDualP_def (c_p : ℝ) : steadyDualP c_p = fun x _t ↦ 3 * x ^ 2 / 2 + x + c_p := by rfl

/-- Pointwise evaluation of `steadyDualP`. -/
@[simp, grind =]
theorem steadyDualP_apply (c_p x t : ℝ) : steadyDualP c_p x t = 3 * x ^ 2 / 2 + x + c_p := by rfl

/-- Repaired steady dual field
$l(x, t) = \frac{1}{k}\left(\frac{1}{2} x^3 + \frac{1}{2} x^2 + (c_p - 3)x\right) + c_l$
parameterized by conductivity $k$ and integration constants $c_p, c_l \in \mathbb{R}$. -/
def steadyDualL (k c_p c_l x _t : ℝ) : ℝ :=
  (1 / k) * (x ^ 3 / 2 + x ^ 2 / 2 + (c_p - 3) * x) + c_l

/-- Definitional unfolding of `steadyDualL`. -/
theorem steadyDualL_def (k c_p c_l : ℝ) :
    steadyDualL k c_p c_l =
      fun x _t ↦ (1 / k) * (x ^ 3 / 2 + x ^ 2 / 2 + (c_p - 3) * x) + c_l := by rfl

/-- Pointwise evaluation of `steadyDualL`. -/
@[simp, grind =]
theorem steadyDualL_apply (k c_p c_l x t : ℝ) :
    steadyDualL k c_p c_l x t = (1 / k) * (x ^ 3 / 2 + x ^ 2 / 2 + (c_p - 3) * x) + c_l := by rfl

/-- Smoothness of `steadyDualP c_p` to arbitrary order on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_steadyDualP (c_p : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (steadyDualP c_p)) := by
  change ContDiff ℝ n (fun q : ℝ × ℝ ↦ 3 * q.1 ^ 2 / 2 + q.1 + c_p)
  exact (((contDiff_const.mul (contDiff_fst.pow 2)).div_const 2).add contDiff_fst).add
    contDiff_const

/-- Smoothness of `steadyDualL k c_p c_l` to arbitrary order on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_steadyDualL (k c_p c_l : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (steadyDualL k c_p c_l)) := by
  change ContDiff ℝ n
    (fun q : ℝ × ℝ ↦ (1 / k) * (q.1 ^ 3 / 2 + q.1 ^ 2 / 2 + (c_p - 3) * q.1) + c_l)
  exact (contDiff_const.mul
    ((((contDiff_fst.pow 3).div_const 2).add ((contDiff_fst.pow 2).div_const 2)).add
      (contDiff_const.mul contDiff_fst))).add contDiff_const

private theorem partialX_steadyDualP (c_p x t : ℝ) :
    partialX (steadyDualP c_p) x t = 3 * x + 1 := by
  refine partialX_eq_of_hasDerivAt ?_
  have hd : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2 / 2 + y + c_p)
      ((3 * ((2 : ℕ) * x ^ (2 - 1))) / 2 + 1 + 0) x :=
    ((((hasDerivAt_pow 2 x).const_mul 3).div_const 2).add (hasDerivAt_id x)).add
      (hasDerivAt_const x c_p)
  exact hd.congr_deriv (by norm_num; ring)

private theorem partialX_steadyDualL (k c_p c_l x t : ℝ) :
    partialX (steadyDualL k c_p c_l) x t = (1 / k) * (3 * x ^ 2 / 2 + x + (c_p - 3)) := by
  refine partialX_eq_of_hasDerivAt ?_
  have hd3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 2) (((3 : ℕ) * x ^ (3 - 1)) / 2) x :=
    (hasDerivAt_pow 3 x).div_const 2
  have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (((2 : ℕ) * x ^ (2 - 1)) / 2) x :=
    (hasDerivAt_pow 2 x).div_const 2
  have hd1 : HasDerivAt (fun y : ℝ ↦ (c_p - 3) * y) ((c_p - 3) * 1) x :=
    (hasDerivAt_id x).const_mul (c_p - 3)
  exact ((((hd3.add hd2).add hd1).const_mul (1 / k)).add (hasDerivAt_const x c_l)).congr_deriv
    (by norm_num)

/-- Every member of `(steadyDualP c_p, steadyDualL k c_p c_l)` maps via `heatDtPTheta` to the
exact steady primal temperature `3 * x + 1`. -/
theorem heatDtPTheta_steadyDual (k c_p c_l x t : ℝ) :
    heatDtPTheta (steadyDualP c_p) (steadyDualL k c_p c_l) x t = 3 * x + 1 := by
  rw [heatDtPTheta_apply, partialX_steadyDualP, steadyDualL_def, partialT_const, add_zero]

/-- For every `k ≠ 0` and `c_p, c_l : ℝ`, `(steadyDualP c_p, steadyDualL k c_p c_l)` maps via
`heatDtPPi k` to the exact steady primal gradient `3`. -/
theorem heatDtPPi_steadyDual {k : ℝ} (hk : k ≠ 0) (c_p c_l x t : ℝ) :
    heatDtPPi k (steadyDualP c_p) (steadyDualL k c_p c_l) x t = 3 := by
  rw [heatDtPPi_apply, steadyDualP_apply, partialX_steadyDualL]
  field_simp [hk]; ring

/-- For every `k ≠ 0`, `L, T : ℝ`, and `c_p, c_l : ℝ`, `(steadyDualP c_p, steadyDualL k c_p c_l)`
is an exact classical solution of `IsDualHeatSolution k L T`. -/
theorem isDualHeatSolution_steadyDual {k : ℝ} (hk : k ≠ 0) (L T c_p c_l : ℝ) :
    IsDualHeatSolution k L T (steadyDualP c_p) (steadyDualL k c_p c_l) := by
  rw [isDualHeatSolution_iff_isPrimalHeatFirstOrder k L T
    (contDiff_steadyDualP c_p) (contDiff_steadyDualL k c_p c_l)]
  have hθ : heatDtPTheta (steadyDualP c_p) (steadyDualL k c_p c_l) = steadyHeatTheta := by
    ext x t; exact heatDtPTheta_steadyDual k c_p c_l x t
  have hπ : heatDtPPi k (steadyDualP c_p) (steadyDualL k c_p c_l) = steadyHeatPi := by
    ext x t; exact heatDtPPi_steadyDual hk c_p c_l x t
  rw [hθ, hπ]
  exact isPrimalHeatFirstOrder_steadyHeat k L T

/-- Every member of `(steadyDualL k c_p c_l, steadyDualP c_p)` (`k ≠ 0`, `0 < T`) annihilates the
Dirichlet-right weak residual `dualHeatDirichletWeakResidual` on `[0, 1] × [0, T]` for all
admissible $C^1$ test fields `(δl, δp)` vanishing on the dual Dirichlet boundary. -/
theorem dualHeatDirichletWeakResidual_steadyDual_eq_zero {k T : ℝ} (hk : k ≠ 0) (hT : 0 < T)
    (c_p c_l : ℝ) {δl δp : ℝ → ℝ → ℝ}
    (hδl : ContDiff ℝ 1 (Function.uncurry δl)) (hδp : ContDiff ℝ 1 (Function.uncurry δp))
    (hδl_left : ∀ t ∈ Set.Icc 0 T, δl 0 t = 0)
    (hδl_right : ∀ t ∈ Set.Icc 0 T, δl 1 t = 0)
    (hδl_top : ∀ x ∈ Set.Icc (0 : ℝ) 1, δl x T = 0) :
    dualHeatDirichletWeakResidual k 1 T (fun x ↦ 3 * x + 1) (fun _ ↦ 1) (fun _ ↦ 4)
      (steadyDualL k c_p c_l) (steadyDualP c_p) δl δp = 0 :=
  dualHeatDirichletWeakResidual_eq_zero_of_solution zero_lt_one hT
    (contDiff_steadyDualP c_p) (contDiff_steadyDualL k c_p c_l)
    (isDualHeatSolution_steadyDual hk 1 T c_p c_l)
    (fun x _ ↦ heatDtPTheta_steadyDual k c_p c_l x 0)
    (fun t _ ↦ by rw [heatDtPTheta_steadyDual]; ring)
    (fun t _ ↦ by rw [heatDtPTheta_steadyDual]; ring)
    hδl hδp hδl_left hδl_right hδl_top

/-- Global maximizer optimality of `(steadyDualL k c_p c_l, steadyDualP c_p)` (`k ≠ 0`, `0 < T`)
for `dualHeatDirichletFunctional` along any admissible $C^1$ test direction `(δl, δp)`. -/
theorem dualHeatDirichletFunctional_le_steadyDual {k T : ℝ} (hk : k ≠ 0) (hT : 0 < T)
    (c_p c_l : ℝ) {δl δp : ℝ → ℝ → ℝ}
    (hδl : ContDiff ℝ 1 (Function.uncurry δl)) (hδp : ContDiff ℝ 1 (Function.uncurry δp))
    (hδl_left : ∀ t ∈ Set.Icc 0 T, δl 0 t = 0)
    (hδl_right : ∀ t ∈ Set.Icc 0 T, δl 1 t = 0)
    (hδl_top : ∀ x ∈ Set.Icc (0 : ℝ) 1, δl x T = 0) (ε : ℝ) :
    dualHeatDirichletFunctional k 1 T (fun x ↦ 3 * x + 1) (fun _ ↦ 1) (fun _ ↦ 4)
      (fun x t ↦ steadyDualL k c_p c_l x t + ε * δl x t)
      (fun x t ↦ steadyDualP c_p x t + ε * δp x t) ≤
    dualHeatDirichletFunctional k 1 T (fun x ↦ 3 * x + 1) (fun _ ↦ 1) (fun _ ↦ 4)
      (steadyDualL k c_p c_l) (steadyDualP c_p) :=
  dualHeatDirichletFunctional_le_of_weakResidual_eq_zero zero_le_one hT.le
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    continuousOn_const continuousOn_const
    (contDiff_steadyDualL k c_p c_l) (contDiff_steadyDualP c_p) hδl hδp
    (dualHeatDirichletWeakResidual_steadyDual_eq_zero hk hT c_p c_l hδl hδp
      hδl_left hδl_right hδl_top) ε

/-- Boundary traces of `steadyDualL` at `c_p = 0, c_l = 0, k = 1`: `l(0, t) = 0`, `l(1, t) = -2`,
and `l(x, T) = x ^ 3 / 2 + x ^ 2 / 2 - 3 * x`. -/
theorem steadyDualL_zero_zero_traces (x t T : ℝ) :
    steadyDualL 1 0 0 0 t = 0 ∧
      steadyDualL 1 0 0 1 t = -2 ∧
      steadyDualL 1 0 0 x T = x ^ 3 / 2 + x ^ 2 / 2 - 3 * x :=
  ⟨by norm_num [steadyDualL], by norm_num [steadyDualL], by simp [steadyDualL]; ring⟩

/-- Specialization at `c_p = 2, c_l = 0, k = 1`: `steadyDualP 2 x t = 3 * x ^ 2 / 2 + x + 2`,
together with homogeneous lateral dual boundary values `l(0, t) = 0` and `l(1, t) = 0`. -/
theorem steadyDual_two_zero_traces (x t : ℝ) :
    steadyDualP 2 x t = 3 * x ^ 2 / 2 + x + 2 ∧
      steadyDualL 1 2 0 0 t = 0 ∧
      steadyDualL 1 2 0 1 t = 0 :=
  ⟨by rfl, by norm_num [steadyDualL], by norm_num [steadyDualL]⟩

/-- Explicit DtP gauge-invariance witness across the two-parameter steady family: any two distinct
parameter pairs `(c₁, d₁) ≠ (c₂, d₂)` yield genuinely distinct $C^2$ dual solutions of
`IsDualHeatSolution k L T` (`k ≠ 0`) that map via `(heatDtPTheta, heatDtPPi k)` to the identical
primal fields `(steadyHeatTheta, steadyHeatPi)`. -/
theorem steadyDual_distinct_pairs_same_dtp {k : ℝ} (hk : k ≠ 0) (L T : ℝ)
    {c₁ d₁ c₂ d₂ : ℝ} (hne : (c₁, d₁) ≠ (c₂, d₂)) :
    (steadyDualP c₁, steadyDualL k c₁ d₁) ≠ (steadyDualP c₂, steadyDualL k c₂ d₂) ∧
      IsDualHeatSolution k L T (steadyDualP c₁) (steadyDualL k c₁ d₁) ∧
      IsDualHeatSolution k L T (steadyDualP c₂) (steadyDualL k c₂ d₂) ∧
      heatDtPTheta (steadyDualP c₁) (steadyDualL k c₁ d₁) = steadyHeatTheta ∧
      heatDtPTheta (steadyDualP c₂) (steadyDualL k c₂ d₂) = steadyHeatTheta ∧
      heatDtPPi k (steadyDualP c₁) (steadyDualL k c₁ d₁) = steadyHeatPi ∧
      heatDtPPi k (steadyDualP c₂) (steadyDualL k c₂ d₂) = steadyHeatPi := by
  refine ⟨fun heq ↦ hne ?_, isDualHeatSolution_steadyDual hk L T c₁ d₁,
    isDualHeatSolution_steadyDual hk L T c₂ d₂,
    funext₂ (heatDtPTheta_steadyDual k c₁ d₁), funext₂ (heatDtPTheta_steadyDual k c₂ d₂),
    funext₂ (heatDtPPi_steadyDual hk c₁ d₁), funext₂ (heatDtPPi_steadyDual hk c₂ d₂)⟩
  have hp0 := congr_fun (congr_fun (Prod.mk.inj heq).1 0) 0
  have hl0 := congr_fun (congr_fun (Prod.mk.inj heq).2 0) 0
  simp only [steadyDualP_apply, steadyDualL_apply] at hp0 hl0
  exact Prod.ext (by linarith) (by linarith)

/-! ### Part 3: Transient Mixed-BC Heat Benchmark and Dual Primal Recovery -/

/-- Exact transient temperature solution
$\theta(x, t) = \sin(\pi x / 2) e^{-\pi^2 k t / 4} + 1$ of the one-dimensional heat equation on
`[0, 1]` with mixed Dirichlet–Neumann lateral boundary conditions. -/
def transientHeatTheta (k x t : ℝ) : ℝ :=
  Real.sin (Real.pi * x / 2) * Real.exp (-(Real.pi ^ 2 * k * t / 4)) + 1

/-- Definitional unfolding of `transientHeatTheta`. -/
theorem transientHeatTheta_def (k : ℝ) :
    transientHeatTheta k =
      fun x t ↦ Real.sin (Real.pi * x / 2) * Real.exp (-(Real.pi ^ 2 * k * t / 4)) + 1 := by rfl

/-- Pointwise evaluation of `transientHeatTheta`. -/
@[simp, grind =]
theorem transientHeatTheta_apply (k x t : ℝ) :
    transientHeatTheta k x t =
      Real.sin (Real.pi * x / 2) * Real.exp (-(Real.pi ^ 2 * k * t / 4)) + 1 := by rfl

/-- Exact transient spatial gradient
$\pi(x, t) = \frac{\pi}{2} \cos(\pi x / 2) e^{-\pi^2 k t / 4}$ associated with
`transientHeatTheta`. -/
def transientHeatPi (k x t : ℝ) : ℝ :=
  (Real.pi / 2) * Real.cos (Real.pi * x / 2) * Real.exp (-(Real.pi ^ 2 * k * t / 4))

/-- Definitional unfolding of `transientHeatPi`. -/
theorem transientHeatPi_def (k : ℝ) :
    transientHeatPi k = fun x t ↦
      (Real.pi / 2) * Real.cos (Real.pi * x / 2) * Real.exp (-(Real.pi ^ 2 * k * t / 4)) := by rfl

/-- Pointwise evaluation of `transientHeatPi`. -/
@[simp, grind =]
theorem transientHeatPi_apply (k x t : ℝ) :
    transientHeatPi k x t =
      (Real.pi / 2) * Real.cos (Real.pi * x / 2) * Real.exp (-(Real.pi ^ 2 * k * t / 4)) := by rfl

/-- Smoothness of `transientHeatTheta k` to arbitrary order on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_transientHeatTheta (k : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (transientHeatTheta k)) := by
  change ContDiff ℝ n
    (fun q : ℝ × ℝ ↦ Real.sin (Real.pi * q.1 / 2) * Real.exp (-(Real.pi ^ 2 * k * q.2 / 4)) + 1)
  exact ((Real.contDiff_sin.comp ((contDiff_const.mul contDiff_fst).div_const 2)).mul
    (Real.contDiff_exp.comp (((contDiff_const.mul contDiff_snd).div_const 4).neg))).add
    contDiff_const

/-- Smoothness of `transientHeatPi k` to arbitrary order on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_transientHeatPi (k : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (transientHeatPi k)) := by
  change ContDiff ℝ n (fun q : ℝ × ℝ ↦
    (Real.pi / 2) * Real.cos (Real.pi * q.1 / 2) * Real.exp (-(Real.pi ^ 2 * k * q.2 / 4)))
  exact (contDiff_const.mul
    (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_fst).div_const 2))).mul
    (Real.contDiff_exp.comp (((contDiff_const.mul contDiff_snd).div_const 4).neg))

/-- Spatial partial derivative of `transientHeatTheta k` equals `transientHeatPi k`. -/
theorem partialX_transientHeatTheta (k x t : ℝ) :
    partialX (transientHeatTheta k) x t = transientHeatPi k x t := by
  refine partialX_eq_of_hasDerivAt ?_
  have harg : HasDerivAt (fun y : ℝ ↦ Real.pi * y / 2) (Real.pi / 2) x :=
    (((hasDerivAt_id x).const_mul Real.pi).div_const 2).congr_deriv (by ring)
  exact ((harg.sin.mul_const (Real.exp (-(Real.pi ^ 2 * k * t / 4)))).add_const 1).congr_deriv
    (by simp only [transientHeatPi_apply]; ring)

private theorem partialX_transientHeatPi (k x t : ℝ) :
    partialX (transientHeatPi k) x t =
      -(Real.pi ^ 2 / 4) * Real.sin (Real.pi * x / 2) *
        Real.exp (-(Real.pi ^ 2 * k * t / 4)) := by
  refine partialX_eq_of_hasDerivAt ?_
  have harg : HasDerivAt (fun y : ℝ ↦ Real.pi * y / 2) (Real.pi / 2) x :=
    (((hasDerivAt_id x).const_mul Real.pi).div_const 2).congr_deriv (by ring)
  exact ((harg.cos.const_mul (Real.pi / 2)).mul_const
    (Real.exp (-(Real.pi ^ 2 * k * t / 4)))).congr_deriv (by ring)

private theorem partialT_transientHeatTheta (k x t : ℝ) :
    partialT (transientHeatTheta k) x t =
      -(Real.pi ^ 2 * k / 4) * Real.sin (Real.pi * x / 2) *
        Real.exp (-(Real.pi ^ 2 * k * t / 4)) := by
  refine partialT_eq_of_hasDerivAt ?_
  have harg : HasDerivAt (fun s : ℝ ↦ -(Real.pi ^ 2 * k * s / 4)) (-(Real.pi ^ 2 * k / 4)) t :=
    ((((hasDerivAt_id t).const_mul (Real.pi ^ 2 * k)).div_const 4).neg).congr_deriv (by ring)
  exact ((harg.exp.const_mul (Real.sin (Real.pi * x / 2))).add_const 1).congr_deriv (by ring)

/-- Classical second-order heat PDE $\partial_t \theta - k \partial_{xx} \theta = 0$ satisfied
everywhere on $\mathbb{R} \times \mathbb{R}$ by `transientHeatTheta k`. -/
theorem transientHeatTheta_heat_eq (k x t : ℝ) :
    partialT (transientHeatTheta k) x t - k * partialXX (transientHeatTheta k) x t = 0 := by
  have hxx : partialXX (transientHeatTheta k) x t = partialX (transientHeatPi k) x t := by
    rw [partialXX_apply, show partialX (transientHeatTheta k) = transientHeatPi k by
      ext y s; exact partialX_transientHeatTheta k y s]
  rw [partialT_transientHeatTheta, hxx, partialX_transientHeatPi]; ring

/-- `(transientHeatTheta k, transientHeatPi k)` solves the first-order primal heat system
`IsPrimalHeatFirstOrder k 1 T` on `(0, 1) × (0, T)`. -/
theorem isPrimalHeatFirstOrder_transientHeat (k T : ℝ) :
    IsPrimalHeatFirstOrder k 1 T (transientHeatTheta k) (transientHeatPi k) := by
  rw [show transientHeatPi k = partialX (transientHeatTheta k) by
    ext x t; exact (partialX_transientHeatTheta k x t).symm,
    isPrimalHeatFirstOrder_partialX_iff]
  exact fun x _ t _ ↦ transientHeatTheta_heat_eq k x t

/-- Initial condition `transientHeatTheta k x 0 = Real.sin (Real.pi * x / 2) + 1`. -/
theorem transientHeatTheta_init (k x : ℝ) :
    transientHeatTheta k x 0 = Real.sin (Real.pi * x / 2) + 1 := by
  simp [transientHeatTheta_apply]

/-- Left Dirichlet boundary value `transientHeatTheta k 0 t = 1`. -/
theorem transientHeatTheta_left (k t : ℝ) : transientHeatTheta k 0 t = 1 := by
  simp [transientHeatTheta_apply]

/-- Right homogeneous Neumann flux-gradient value `transientHeatPi k 1 t = 0`. -/
theorem transientHeatPi_right (k t : ℝ) : transientHeatPi k 1 t = 0 := by
  simp [transientHeatPi_apply, mul_one, Real.cos_pi_div_two]

/-- Any $C^2$ dual solution `(p, l)` of `IsDualHeatSolution k 1 T p l` (`0 < k`, `0 < T`) matching
the mixed primal initial and lateral boundary conditions of `transientHeatTheta` recovers
`(transientHeatTheta k, transientHeatPi k)` everywhere on `[0, 1] × [0, T]`. -/
theorem transientHeat_recovery_of_dualSolution {k T : ℝ} (hk : 0 < k) (hT : 0 < T)
    {p l : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l))
    (hsol : IsDualHeatSolution k 1 T p l)
    (hinit : ∀ x ∈ Set.Icc (0 : ℝ) 1, heatDtPTheta p l x 0 = Real.sin (Real.pi * x / 2) + 1)
    (hleft : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p l 0 t = 1)
    (hright : ∀ t ∈ Set.Icc 0 T, heatDtPPi k p l 1 t = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
      heatDtPTheta p l x t = transientHeatTheta k x t ∧
        heatDtPPi k p l x t = transientHeatPi k x t :=
  primalHeat_unique_of_mixedBC hk zero_lt_one hT
    (contDiff_one_uncurry_heatDtPTheta hp hl) (contDiff_one_uncurry_heatDtPPi k hp hl)
    (contDiff_transientHeatTheta k) (contDiff_transientHeatPi k)
    ((isDualHeatSolution_iff_isPrimalHeatFirstOrder k 1 T hp hl).mp hsol)
    (isPrimalHeatFirstOrder_transientHeat k T)
    (fun x hx ↦ by rw [hinit x hx, transientHeatTheta_init])
    (fun t ht ↦ by rw [hleft t ht, transientHeatTheta_left])
    (fun t ht ↦ by rw [hright t ht, transientHeatPi_right])

/-! ### Part 4: Fourier Sine-Heat Bridges and Baseline-Shift Error Analysis -/

private theorem partialXX_timeShift (f : ℝ → ℝ → ℝ) (t₀ x t : ℝ) :
    partialXX (fun y s ↦ f y (t₀ + s)) x t = partialXX f x (t₀ + t) := by
  simp only [partialXX_apply, partialX_apply]

/-- Space-time partial-derivative form $\partial_t \theta - k \partial_{xx} \theta = 0$ of the heat
equation satisfied by `discontinuousHeatSeries k` for `0 < k` and `0 < t`. -/
theorem discontinuousHeatSeries_partial_eq {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    partialT (discontinuousHeatSeries k) x t -
      k * partialXX (discontinuousHeatSeries k) x t = 0 := by
  simp only [partialT_apply, partialXX_apply, partialX_apply]
  exact sub_eq_zero.mpr (discontinuousHeatSeries_heat_eq hk ht x)

/-- `(discontinuousHeatSeries k, partialX (discontinuousHeatSeries k))` solves the first-order
primal heat system `IsPrimalHeatFirstOrder k 1 T` on `(0, 1) × (0, T)` for `0 < k`. -/
theorem isPrimalHeatFirstOrder_discontinuousHeatSeries {k : ℝ} (hk : 0 < k) (T : ℝ) :
    IsPrimalHeatFirstOrder k 1 T (discontinuousHeatSeries k)
      (partialX (discontinuousHeatSeries k)) := by
  rw [isPrimalHeatFirstOrder_partialX_iff]
  exact fun x _ t ht ↦ discontinuousHeatSeries_partial_eq hk ht.1 x

private theorem partialT_timeShift_discontinuousHeatSeries {k t₀ t : ℝ} (hk : 0 < k)
    (ht : 0 < t₀ + t) (x : ℝ) :
    partialT (fun y s ↦ discontinuousHeatSeries k y (t₀ + s)) x t =
      partialT (discontinuousHeatSeries k) x (t₀ + t) := by
  have hd := hasDerivAt_discontinuousHeatSeries_t hk ht x
  have hcomp := hd.comp t ((hasDerivAt_id t).const_add t₀)
  rw [partialT_eq_of_hasDerivAt hcomp, partialT_eq_of_hasDerivAt hd, mul_one]

/-- For every strictly positive time offset `0 < t₀` and `0 < k`, the time-shifted profile
`(x, t) ↦ discontinuousHeatSeries k x (t₀ + t)` satisfies the classical heat PDE everywhere on the
closed half-space `0 ≤ t` (including `t = 0`). -/
theorem discontinuousHeatSeries_shift_partial_eq {k t₀ : ℝ} (hk : 0 < k) (ht₀ : 0 < t₀)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    partialT (fun y s ↦ discontinuousHeatSeries k y (t₀ + s)) x t -
      k * partialXX (fun y s ↦ discontinuousHeatSeries k y (t₀ + s)) x t = 0 := by
  have hpos : 0 < t₀ + t := add_pos_of_pos_of_nonneg ht₀ ht
  rw [partialT_timeShift_discontinuousHeatSeries hk hpos x,
    partialXX_timeShift (discontinuousHeatSeries k) t₀ x t]
  exact discontinuousHeatSeries_partial_eq hk hpos x

/-- For every `0 < t₀`, `0 < k`, and `T : ℝ`, the time-shifted profile
`(x, t) ↦ discontinuousHeatSeries k x (t₀ + t)` solves `IsPrimalHeatFirstOrder k 1 T`. -/
theorem isPrimalHeatFirstOrder_discontinuousHeatSeries_shift {k t₀ : ℝ} (hk : 0 < k) (ht₀ : 0 < t₀)
    (T : ℝ) :
    IsPrimalHeatFirstOrder k 1 T (fun x t ↦ discontinuousHeatSeries k x (t₀ + t))
      (partialX (fun x t ↦ discontinuousHeatSeries k x (t₀ + t))) := by
  rw [isPrimalHeatFirstOrder_partialX_iff]
  exact fun x _ t ht ↦ discontinuousHeatSeries_shift_partial_eq hk ht₀ x ht.1.le

/-- Space-time partial-derivative form $\partial_t \theta - k \partial_{xx} \theta = 0$ of the heat
equation satisfied by `smoothedHeatSeries β ε k` for `0 < ε`, `0 < k`, and `0 < t`. -/
theorem smoothedHeatSeries_partial_eq (β : ℝ) {ε k t : ℝ} (hε : 0 < ε) (hk : 0 < k) (ht : 0 < t)
    (x : ℝ) :
    partialT (smoothedHeatSeries β ε k) x t -
      k * partialXX (smoothedHeatSeries β ε k) x t = 0 := by
  simp only [partialT_apply, partialXX_apply, partialX_apply]
  exact sub_eq_zero.mpr (smoothedHeatSeries_heat_eq β hε hk ht x)

/-- `(smoothedHeatSeries β ε k, partialX (smoothedHeatSeries β ε k))` solves the first-order primal
heat system `IsPrimalHeatFirstOrder k 1 T` on `(0, 1) × (0, T)` for `0 < ε` and `0 < k`. -/
theorem isPrimalHeatFirstOrder_smoothedHeatSeries (β : ℝ) {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k)
    (T : ℝ) :
    IsPrimalHeatFirstOrder k 1 T (smoothedHeatSeries β ε k)
      (partialX (smoothedHeatSeries β ε k)) := by
  rw [isPrimalHeatFirstOrder_partialX_iff]
  exact fun x _ t ht ↦ smoothedHeatSeries_partial_eq β hε hk ht.1 x

private theorem partialT_timeShift_smoothedHeatSeries (β : ℝ) {ε k t₀ t : ℝ} (hε : 0 < ε)
    (hk : 0 < k) (ht : 0 < t₀ + t) (x : ℝ) :
    partialT (fun y s ↦ smoothedHeatSeries β ε k y (t₀ + s)) x t =
      partialT (smoothedHeatSeries β ε k) x (t₀ + t) := by
  have hd := hasDerivAt_smoothedHeatSeries_t β hε hk ht x
  have hcomp := hd.comp t ((hasDerivAt_id t).const_add t₀)
  rw [partialT_eq_of_hasDerivAt hcomp, partialT_eq_of_hasDerivAt hd, mul_one]

/-- For every strictly positive time offset `0 < t₀`, `0 < ε`, and `0 < k`, the time-shifted
profile `(x, t) ↦ smoothedHeatSeries β ε k x (t₀ + t)` satisfies the classical heat PDE on `0 ≤ t`
(including `t = 0`). -/
theorem smoothedHeatSeries_shift_partial_eq (β : ℝ) {ε k t₀ : ℝ} (hε : 0 < ε)
    (hk : 0 < k) (ht₀ : 0 < t₀) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    partialT (fun y s ↦ smoothedHeatSeries β ε k y (t₀ + s)) x t -
      k * partialXX (fun y s ↦ smoothedHeatSeries β ε k y (t₀ + s)) x t = 0 := by
  have hpos : 0 < t₀ + t := add_pos_of_pos_of_nonneg ht₀ ht
  rw [partialT_timeShift_smoothedHeatSeries β hε hk hpos x,
    partialXX_timeShift (smoothedHeatSeries β ε k) t₀ x t]
  exact smoothedHeatSeries_partial_eq β hε hk hpos x

/-- For every `0 < t₀`, `0 < ε`, `0 < k`, and `T : ℝ`, the time-shifted profile
`(x, t) ↦ smoothedHeatSeries β ε k x (t₀ + t)` solves `IsPrimalHeatFirstOrder k 1 T`. -/
theorem isPrimalHeatFirstOrder_smoothedHeatSeries_shift (β : ℝ) {ε k t₀ : ℝ} (hε : 0 < ε)
    (hk : 0 < k) (ht₀ : 0 < t₀) (T : ℝ) :
    IsPrimalHeatFirstOrder k 1 T (fun x t ↦ smoothedHeatSeries β ε k x (t₀ + t))
      (partialX (fun x t ↦ smoothedHeatSeries β ε k x (t₀ + t))) := by
  rw [isPrimalHeatFirstOrder_partialX_iff]
  exact fun x _ t ht ↦ smoothedHeatSeries_shift_partial_eq β hε hk ht₀ x ht.1.le

/-- Exact baseline-shift identity `smoothedJumpIC β ε x = smoothedJumpIC 0 ε x + β` for the
smoothed jump initial profile. -/
theorem smoothedJumpIC_shift (β ε x : ℝ) :
    smoothedJumpIC β ε x = smoothedJumpIC 0 ε x + β := by
  simp only [smoothedJumpIC_def, smoothedJumpIntercept_def]
  split_ifs <;> ring

/-- Exact independence of the Fourier sine coefficient `paperSmoothedCoeffA β ε (m + 1)` from the
baseline shift parameter `β`. -/
theorem paperSmoothedCoeffA_succ_eq_zero_beta (β ε : ℝ) (m : ℕ) :
    paperSmoothedCoeffA β ε (m + 1) = paperSmoothedCoeffA 0 ε (m + 1) := by
  rw [paperSmoothedCoeffA_def, paperSmoothedCoeffA_def,
    paperSmoothedCoeffA1_def, paperSmoothedCoeffA1_def,
    paperSmoothedCoeffA2_def, paperSmoothedCoeffA2_def,
    paperSmoothedCoeffA3_def, paperSmoothedCoeffA3_def,
    smoothedJumpIntercept_def, smoothedJumpIntercept_def]
  push_cast
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Exact constant-shift profile identity
`smoothedHeatSeries β ε k x t = smoothedHeatSeries 0 ε k x t + β` for all `β, ε, k, x, t : ℝ`. -/
theorem smoothedHeatSeries_shift (β ε k x t : ℝ) :
    smoothedHeatSeries β ε k x t = smoothedHeatSeries 0 ε k x t + β := by
  rw [smoothedHeatSeries_def, smoothedHeatSeries_def]
  simp_rw [paperSmoothedCoeffA_succ_eq_zero_beta β ε]
  ring

/-- Spatial continuity of `x ↦ smoothedHeatSeries β ε k x t` on `ℝ` for `0 < ε`, `0 ≤ k`, and
`0 ≤ t`. -/
theorem continuous_smoothedHeatSeries_x (β : ℝ) {ε k t : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    Continuous fun x ↦ smoothedHeatSeries β ε k x t := by
  simp_rw [smoothedHeatSeries_def]
  refine continuous_const.add (continuous_const.mul
    (continuous_tsum (fun m ↦ by fun_prop) (summable_smoothedCoeff_majorant hε) fun m x ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t := by positivity
      linarith)
  calc
    |paperSmoothedCoeffA β ε (m + 1)| * |Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)| *
        Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)) ≤
      (1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * ε)) * 1 * 1 := by
      gcongr
      · exact abs_paperSmoothedCoeffA_succ_le β hε m
      · exact Real.abs_sin_le_one _
    _ = 1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * ε) := by ring

/-- Square-integrability `MemLp ... 2` of `x ↦ smoothedHeatSeries β ε k x t` on `(0, 1]` for
`0 < ε`, `0 ≤ k`, and `0 ≤ t`. -/
theorem memLp_smoothedHeatSeries (β : ℝ) {ε k t : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    MeasureTheory.MemLp (fun x ↦ smoothedHeatSeries β ε k x t) 2
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    MeasureTheory.isFiniteMeasure_restrict.2 (by simp)
  have hcont := continuous_smoothedHeatSeries_x β hε hk ht
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hcont.norm |>.bddAbove
  refine MeasureTheory.MemLp.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC ⟨x, Set.Ioc_subset_Icc_self hx, rfl⟩

/-- Spatial mean identity $\int_0^1 \theta_\beta(x, t)\,dx = \beta$ for `smoothedHeatSeries β ε k`
whenever `0 < ε`, `0 ≤ k`, and `0 ≤ t` (in particular, the `β = 0` profile has zero spatial mean on
`[0, 1]`). -/
theorem integral_smoothedHeatSeries_eq_beta (β : ℝ) {ε k t : ℝ} (hε : 0 < ε) (hk : 0 ≤ k)
    (ht : 0 ≤ t) :
    (∫ x in (0 : ℝ)..1, smoothedHeatSeries β ε k x t) = β := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : MeasureTheory.IsFiniteMeasure μ := MeasureTheory.isFiniteMeasure_restrict.2 (by simp)
  let F : ℕ → ℝ → ℝ := fun m x ↦ paperSmoothedCoeffA β ε (m + 1) *
    Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
    Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t))
  have hF_int : ∀ m : ℕ, MeasureTheory.Integrable (F m) μ := fun m ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      ((by fun_prop : Continuous (F m)).intervalIntegrable 0 1)
  have hF_sum : Summable fun m : ℕ ↦ ∫ x, ‖F m x‖ ∂μ := by
    refine (summable_smoothedCoeff_majorant hε).of_nonneg_of_le
      (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hbound : ∀ x : ℝ, ‖F m x‖ ≤ 1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * ε) := fun x ↦ by
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : 0 ≤ (2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t := by positivity
          linarith)
      calc
        |paperSmoothedCoeffA β ε (m + 1)| * |Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)| *
            Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)) ≤
          (1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * ε)) * 1 * 1 := by
          gcongr
          · exact abs_paperSmoothedCoeffA_succ_le β hε m
          · exact Real.abs_sin_le_one _
        _ = 1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * ε) := by ring
    exact (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall hbound)).trans_eq
      (by simp [μ, MeasureTheory.Measure.real, Real.volume_Ioc])
  have htsum_cont : Continuous fun x ↦ ∑' m : ℕ, F m x := by
    have heq : (fun x ↦ ∑' m : ℕ, F m x) = fun x ↦ (smoothedHeatSeries β ε k x t - β) / 2 := by
      ext x; simp only [smoothedHeatSeries_def, F]; ring
    rw [heq]
    exact ((continuous_smoothedHeatSeries_x β hε hk ht).sub continuous_const).div_const 2
  have hF_zero : ∀ m : ℕ, ∫ a, F m a ∂μ = 0 := fun m ↦ by
    rw [show ∫ a, F m a ∂μ = ∫ x in (0 : ℝ)..1, F m x from
      (intervalIntegral.integral_of_le zero_le_one).symm]
    let ω : ℝ := 2 * Real.pi * ((m : ℝ) + 1)
    have hω : ω ≠ 0 := by positivity
    have hsin_int : (∫ x in (0 : ℝ)..1, Real.sin (ω * x)) = 0 := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun y ↦ -Real.cos (ω * y) / ω) (Real.sin (ω * x)) x := fun x _ ↦ by
        have hc : HasDerivAt (fun y ↦ ω * y) ω x :=
          ((hasDerivAt_id x).const_mul ω).congr_deriv (mul_one ω)
        exact ((hc.cos.neg).div_const ω).congr_deriv (by field_simp [hω])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x ↦ Real.sin (ω * x)).intervalIntegrable 0 1)]
      have hcos1 : Real.cos (ω * 1) = 1 := by
        rw [show ω * 1 = ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) by simp only [ω]; push_cast; ring,
          Real.cos_nat_mul_two_pi]
      rw [hcos1, mul_zero, Real.cos_zero, sub_self]
    have hpull : (∫ x in (0 : ℝ)..1, F m x) =
        (paperSmoothedCoeffA β ε (m + 1) *
          Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t))) *
          ∫ x in (0 : ℝ)..1, Real.sin (ω * x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp only [F, ω]; ring
    rw [hpull, hsin_int, mul_zero]
  have htsum_zero : (∫ x in (0 : ℝ)..1, ∑' m : ℕ, F m x) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    simp [hF_zero]
  have hsplit : (fun x ↦ smoothedHeatSeries β ε k x t) =
      fun x ↦ β + 2 * (∑' m : ℕ, F m x) := by
    ext x; exact smoothedHeatSeries_def β ε k x t
  rw [hsplit, intervalIntegral.integral_add intervalIntegrable_const
    ((htsum_cont.const_mul 2).intervalIntegrable 0 1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, htsum_zero]
  simp

private theorem smoothedHeatSeries_shift_fun (β ε k : ℝ) :
    smoothedHeatSeries β ε k = fun y s ↦ smoothedHeatSeries 0 ε k y s + β :=
  funext₂ (smoothedHeatSeries_shift β ε k)

/-- Increasing the baseline shift $\beta_1 < \beta_2$ (above $-\theta_0(x, t)$) strictly decreases
`pointwisePctError` for `smoothedHeatSeries β ε k` whenever the pointwise approximation error is
nonzero. -/
theorem smoothedHeatSeries_pointwisePctError_strictAnti {u₀ : ℝ → ℝ → ℝ}
    {ε k x t β₁ β₂ : ℝ}
    (hne : u₀ x t ≠ smoothedHeatSeries 0 ε k x t)
    (hβ₁ : -smoothedHeatSeries 0 ε k x t < β₁) (hβ : β₁ < β₂) :
    pointwisePctError (fun y s ↦ u₀ y s + β₂) (smoothedHeatSeries β₂ ε k) x t <
      pointwisePctError (fun y s ↦ u₀ y s + β₁) (smoothedHeatSeries β₁ ε k) x t := by
  rw [smoothedHeatSeries_shift_fun β₁ ε k, smoothedHeatSeries_shift_fun β₂ ε k]
  exact pointwisePctError_shift_strictAnti hne hβ₁ hβ

/-- Increasing the baseline shift `0 < β₁ < β₂` strictly decreases the local $\mathrm{rms}$
percentage error `localRmsPctError 1` of a shifted approximation `u₀ + β` against
`smoothedHeatSeries β ε k` (`0 < ε`, `0 ≤ k`, `0 ≤ t`) at any point where `u₀ x t ≠
smoothedHeatSeries 0 ε k x t`. -/
theorem smoothedHeatSeries_localRmsPctError_strictAnti {u₀ : ℝ → ℝ → ℝ}
    {ε k x t β₁ β₂ : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hne : u₀ x t ≠ smoothedHeatSeries 0 ε k x t)
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) :
    localRmsPctError 1 (fun y s ↦ u₀ y s + β₂) (smoothedHeatSeries β₂ ε k) x t <
      localRmsPctError 1 (fun y s ↦ u₀ y s + β₁) (smoothedHeatSeries β₁ ε k) x t := by
  rw [smoothedHeatSeries_shift_fun β₁ ε k, smoothedHeatSeries_shift_fun β₂ ε k]
  refine localRmsPctError_shift_strictAnti zero_lt_one (memLp_smoothedHeatSeries 0 hε hk ht) hne
    ?_ hβ
  rw [integral_smoothedHeatSeries_eq_beta 0 hε hk ht]
  simpa using hβ₁

/-- Increasing the baseline shift `0 < β₁ < β₂` strictly decreases the global $\mathrm{rms}$
percentage error `globalRmsPctError 1` of a shifted approximation `u₀ + β` against
`smoothedHeatSeries β ε k` (`0 < ε`, `0 ≤ k`, `0 ≤ t`) whenever the spatial $\mathrm{rms}$ error is
positive. -/
theorem smoothedHeatSeries_globalRmsPctError_strictAnti {u₀ : ℝ → ℝ → ℝ}
    {ε k t β₁ β₂ : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (herr : 0 < spatialRms 1 (fun y s ↦ u₀ y s - smoothedHeatSeries 0 ε k y s) t)
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) :
    globalRmsPctError 1 (fun y s ↦ u₀ y s + β₂) (smoothedHeatSeries β₂ ε k) t <
      globalRmsPctError 1 (fun y s ↦ u₀ y s + β₁) (smoothedHeatSeries β₁ ε k) t := by
  rw [smoothedHeatSeries_shift_fun β₁ ε k, smoothedHeatSeries_shift_fun β₂ ε k]
  refine globalRmsPctError_shift_strictAnti zero_lt_one (memLp_smoothedHeatSeries 0 hε hk ht) herr
    ?_ hβ
  rw [integral_smoothedHeatSeries_eq_beta 0 hε hk ht]
  simpa using hβ₁

/-- As $\beta \to +\infty$, the pointwise, local $\mathrm{rms}$, and global $\mathrm{rms}$
percentage errors of `u₀ + β` against `smoothedHeatSeries β ε k` (`0 < ε`, `0 ≤ k`, `0 ≤ t`) all
converge artificially to `0`. -/
theorem tendsto_smoothedHeatSeries_pctErrors_atTop (u₀ : ℝ → ℝ → ℝ)
    {ε k t : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) (ht : 0 ≤ t) (x : ℝ) :
    Filter.Tendsto
      (fun β : ℝ ↦ pointwisePctError (fun y s ↦ u₀ y s + β) (smoothedHeatSeries β ε k) x t)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun β : ℝ ↦ localRmsPctError 1 (fun y s ↦ u₀ y s + β) (smoothedHeatSeries β ε k) x t)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun β : ℝ ↦ globalRmsPctError 1 (fun y s ↦ u₀ y s + β) (smoothedHeatSeries β ε k) t)
      Filter.atTop (nhds 0) := by
  have heq1 :
      (fun β : ℝ ↦ pointwisePctError (fun y s ↦ u₀ y s + β) (smoothedHeatSeries β ε k) x t) =
      fun β : ℝ ↦ pointwisePctError (fun y s ↦ u₀ y s + β)
        (fun y s ↦ smoothedHeatSeries 0 ε k y s + β) x t := by
    ext β; rw [smoothedHeatSeries_shift_fun β ε k]
  have heq2 :
      (fun β : ℝ ↦ localRmsPctError 1 (fun y s ↦ u₀ y s + β) (smoothedHeatSeries β ε k) x t) =
      fun β : ℝ ↦ localRmsPctError 1 (fun y s ↦ u₀ y s + β)
        (fun y s ↦ smoothedHeatSeries 0 ε k y s + β) x t := by
    ext β; rw [smoothedHeatSeries_shift_fun β ε k]
  have heq3 :
      (fun β : ℝ ↦ globalRmsPctError 1 (fun y s ↦ u₀ y s + β) (smoothedHeatSeries β ε k) t) =
      fun β : ℝ ↦ globalRmsPctError 1 (fun y s ↦ u₀ y s + β)
        (fun y s ↦ smoothedHeatSeries 0 ε k y s + β) t := by
    ext β; rw [smoothedHeatSeries_shift_fun β ε k]
  rw [heq1, heq2, heq3]
  have hlp := memLp_smoothedHeatSeries 0 hε hk ht
  exact ⟨tendsto_pointwisePctError_shift_atTop u₀ (smoothedHeatSeries 0 ε k) x t,
    tendsto_localRmsPctError_shift_atTop zero_lt_one x t hlp,
    tendsto_globalRmsPctError_shift_atTop zero_lt_one t hlp⟩

end Papers.arxiv_2304_09418

end
