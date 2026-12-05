module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Zhang, Yanli Wang, Zhennan Zhou,
   "A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
   networks with learning rules", arXiv:2305.00275 (v1, 2023-04-29),
   https://arxiv.org/abs/2305.00275v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00275.Defs

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Stationary Density and Relative Entropy for the NNLIF Fokker-Planck Equation

Analytical stationary probability density and relative entropy functionals for the Nonlinear Noisy
Leaky Integrate-and-Fire (NNLIF) Fokker-Planck equation in Section 5.3.2 of Pei Zhang, Yanli Wang,
and Zhennan Zhou, *A spectral method for a Fokker-Planck equation in neuroscience with applications
in neural networks with learning rules* (`arXiv:2305.00275v1`), proved under standard Lean axioms:

- Stationary density `stationaryDensity` expressed via `driftCoeff` and `diffusionCoeff` from
  `Papers.arxiv_2305_00275.Defs`, with positivity, continuity, piecewise derivatives, stationary
  Fokker-Planck ODEs on `(-∞, V_R)` and `(V_R, V_F)`, self-consistent firing-rate recovery via
  `firingRateFromSlope`, reset flux-jump condition at `V_R`, and concrete nonlinear witness.
- Half-line and truncated relative entropy functionals `halfLineRelativeEntropy` and
  `relativeEntropy`, quadratic generator `quadraticEntropyGen`, vanishing at `p = p_inf`, and
  nonnegativity for quadratic and general convex generators (`ConvexOn ℝ (Set.Ici 0) G`, `G 1 = 0`).

## Main declarations

- `Papers.arxiv_2305_00275.stationaryDensity`, `Papers.arxiv_2305_00275.stationaryDensity_pos`,
  `Papers.arxiv_2305_00275.continuous_stationaryDensity`,
  `Papers.arxiv_2305_00275.stationaryDensity_ode_left`,
  `Papers.arxiv_2305_00275.stationaryDensity_ode_right`,
  `Papers.arxiv_2305_00275.stationaryDensity_firingRate`,
  `Papers.arxiv_2305_00275.firingRateFromSlope_stationaryDensity`,
  `Papers.arxiv_2305_00275.stationaryDensity_deriv_jump`,
  `Papers.arxiv_2305_00275.stationaryDensity_witness`.
- `Papers.arxiv_2305_00275.halfLineRelativeEntropy`, `Papers.arxiv_2305_00275.relativeEntropy`,
  `Papers.arxiv_2305_00275.quadraticEntropyGen`,
  `Papers.arxiv_2305_00275.convexOn_quadraticEntropyGen`,
  `Papers.arxiv_2305_00275.relativeEntropy_self_eq_zero`,
  `Papers.arxiv_2305_00275.relativeEntropy_quadratic_nonneg`,
  `Papers.arxiv_2305_00275.relativeEntropy_nonneg_of_convex`,
  `Papers.arxiv_2305_00275.halfLineRelativeEntropy_nonneg_of_convex`,
  `Papers.arxiv_2305_00275.relativeEntropy_quadratic_stationaryDensity_nonneg`,
  `Papers.arxiv_2305_00275.relativeEntropy_stationaryDensity_nonneg_of_convex`.

## Source correspondence

- `numerical_test.tex`:
  - Eqs. (5.7)–(5.8) (`numerical_test.tex:205, 209`, captions at lines 223, 236, 256):
    `halfLineRelativeEntropy`, `relativeEntropy`, `quadraticEntropyGen`,
    `convexOn_quadraticEntropyGen`, `halfLineRelativeEntropy_self_eq_zero`,
    `relativeEntropy_self_eq_zero`, `halfLineRelativeEntropy_quadratic_nonneg`,
    `relativeEntropy_quadratic_nonneg`, `halfLineRelativeEntropy_nonneg_of_convex`,
    `relativeEntropy_nonneg_of_convex`, `relativeEntropy_quadratic_stationaryDensity_nonneg`,
    `relativeEntropy_stationaryDensity_nonneg_of_convex`.
  - Eq. (5.9) (`numerical_test.tex:243`): `stationaryDensity`, `stationaryDensity_apply_V_F`,
    `stationaryDensity_nonneg`, `stationaryDensity_pos`, `continuous_stationaryDensity`,
    `continuousOn_stationaryDensity`, `hasDerivAt_stationaryDensity_left`,
    `hasDerivAt_stationaryDensity_of_gt`, `hasDerivAt_stationaryDensity_right`,
    `hasDerivWithinAt_stationaryDensity_V_F`, `hasDerivWithinAt_stationaryDensity_left_V_R`,
    `hasDerivWithinAt_stationaryDensity_right_V_R`, `stationaryDensity_ode_left`,
    `stationaryDensity_ode_right`, `stationaryDensity_firingRate`,
    `stationaryDensity_firing_denom_pos`, `firingRateFromSlope_stationaryDensity`,
    `stationaryDensity_deriv_jump`, `stationaryDensity_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00275

open MeasureTheory Set Filter Topology

/-! ### Stationary Density of the NNLIF Fokker-Planck Equation -/

/-- Stationary probability density `p^∞(v)` for the NNLIF Fokker-Planck equation with drift
`driftCoeff b N_inf v`, diffusion `diffusionCoeff a₀ a₁ N_inf`, reset potential `V_R`, firing
threshold `V_F`, and steady firing rate `N_inf`. -/
def stationaryDensity (V_R V_F a₀ a₁ b N_inf v : ℝ) : ℝ :=
  (N_inf / diffusionCoeff a₀ a₁ N_inf) *
    Real.exp (-(driftCoeff b N_inf v ^ 2) / (2 * diffusionCoeff a₀ a₁ N_inf)) *
    ∫ ω in (max v V_R)..V_F,
      Real.exp ((driftCoeff b N_inf ω ^ 2) / (2 * diffusionCoeff a₀ a₁ N_inf))

lemma stationaryDensity_def (V_R V_F a₀ a₁ b N_inf v : ℝ) :
    stationaryDensity V_R V_F a₀ a₁ b N_inf v =
      (N_inf / diffusionCoeff a₀ a₁ N_inf) *
        Real.exp (-(driftCoeff b N_inf v ^ 2) / (2 * diffusionCoeff a₀ a₁ N_inf)) *
        ∫ ω in (max v V_R)..V_F,
          Real.exp ((driftCoeff b N_inf ω ^ 2) / (2 * diffusionCoeff a₀ a₁ N_inf)) := by rfl

/-- Explicit expansion of `stationaryDensity` in terms of `-v + b * N_inf` and
`a₀ + a₁ * N_inf`. -/
lemma stationaryDensity_eq_explicit (V_R V_F a₀ a₁ b N_inf v : ℝ) :
    stationaryDensity V_R V_F a₀ a₁ b N_inf v =
      (N_inf / (a₀ + a₁ * N_inf)) *
        Real.exp (-((-v + b * N_inf) ^ 2) / (2 * (a₀ + a₁ * N_inf))) *
        ∫ ω in (max v V_R)..V_F,
          Real.exp (((-ω + b * N_inf) ^ 2) / (2 * (a₀ + a₁ * N_inf))) := by
  simp only [stationaryDensity_def, driftCoeff_def, diffusionCoeff_def]

private def statNegExp (a₀ a₁ b N_inf v : ℝ) : ℝ :=
  Real.exp (-(driftCoeff b N_inf v ^ 2) / (2 * diffusionCoeff a₀ a₁ N_inf))

private def statPosExp (a₀ a₁ b N_inf ω : ℝ) : ℝ :=
  Real.exp ((driftCoeff b N_inf ω ^ 2) / (2 * diffusionCoeff a₀ a₁ N_inf))

private def statTailInt (V_F a₀ a₁ b N_inf u : ℝ) : ℝ :=
  ∫ ω in u..V_F, statPosExp a₀ a₁ b N_inf ω

private lemma statNegExp_mul_statPosExp (a₀ a₁ b N_inf v : ℝ) :
    statNegExp a₀ a₁ b N_inf v * statPosExp a₀ a₁ b N_inf v = 1 := by
  simp only [statNegExp, statPosExp, ← Real.exp_add]
  have hexp : -(driftCoeff b N_inf v ^ 2) / (2 * diffusionCoeff a₀ a₁ N_inf) +
      (driftCoeff b N_inf v ^ 2) / (2 * diffusionCoeff a₀ a₁ N_inf) = 0 := by ring
  rw [hexp, Real.exp_zero]

private lemma continuous_statPosExp (a₀ a₁ b N_inf : ℝ) :
    Continuous (statPosExp a₀ a₁ b N_inf) := by
  have heq : statPosExp a₀ a₁ b N_inf =
      fun ω : ℝ ↦ Real.exp (((-ω + b * N_inf) ^ 2) / (2 * diffusionCoeff a₀ a₁ N_inf)) := by
    ext ω; simp only [statPosExp, driftCoeff_def]
  rw [heq]; fun_prop

private lemma hasDerivAt_driftCoeff (b N_inf v : ℝ) :
    HasDerivAt (driftCoeff b N_inf) (-1) v := by
  have heq : driftCoeff b N_inf = fun x : ℝ ↦ -x + b * N_inf := by
    ext x; exact driftCoeff_def b N_inf x
  rw [heq]; exact (hasDerivAt_id v).neg.add_const (b * N_inf)

private lemma hasDerivAt_statNegExp (a₀ a₁ b N_inf v : ℝ) :
    HasDerivAt (statNegExp a₀ a₁ b N_inf)
      ((driftCoeff b N_inf v / diffusionCoeff a₀ a₁ N_inf) * statNegExp a₀ a₁ b N_inf v) v := by
  have h2 : HasDerivAt (fun x : ℝ ↦ driftCoeff b N_inf x ^ 2)
      (2 * driftCoeff b N_inf v ^ (2 - 1) * (-1)) v := (hasDerivAt_driftCoeff b N_inf v).pow 2
  have h3 : HasDerivAt (fun x : ℝ ↦ -(driftCoeff b N_inf x ^ 2) / (2 * diffusionCoeff a₀ a₁ N_inf))
      (-(2 * driftCoeff b N_inf v ^ (2 - 1) * (-1)) / (2 * diffusionCoeff a₀ a₁ N_inf)) v :=
    (h2.neg).div_const (2 * diffusionCoeff a₀ a₁ N_inf)
  refine (h3.exp).congr_deriv ?_
  unfold statNegExp; field_simp; ring

private lemma hasDerivAt_statTailInt (V_F a₀ a₁ b N_inf u : ℝ) :
    HasDerivAt (statTailInt V_F a₀ a₁ b N_inf) (-statPosExp a₀ a₁ b N_inf u) u := by
  have hcont := continuous_statPosExp a₀ a₁ b N_inf
  exact intervalIntegral.integral_hasDerivAt_left
    (hcont.intervalIntegrable u V_F) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private lemma hasDerivAt_leftBranch (V_F a₀ a₁ b N_inf u v : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ (N_inf / diffusionCoeff a₀ a₁ N_inf) * statNegExp a₀ a₁ b N_inf x *
        statTailInt V_F a₀ a₁ b N_inf u)
      ((driftCoeff b N_inf v / diffusionCoeff a₀ a₁ N_inf) *
        ((N_inf / diffusionCoeff a₀ a₁ N_inf) * statNegExp a₀ a₁ b N_inf v *
          statTailInt V_F a₀ a₁ b N_inf u)) v :=
  (((hasDerivAt_statNegExp a₀ a₁ b N_inf v).const_mul _).mul_const _).congr_deriv (by ring)

private lemma hasDerivAt_rightBranch (V_F a₀ a₁ b N_inf v : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ (N_inf / diffusionCoeff a₀ a₁ N_inf) * statNegExp a₀ a₁ b N_inf x *
        statTailInt V_F a₀ a₁ b N_inf x)
      ((driftCoeff b N_inf v / diffusionCoeff a₀ a₁ N_inf) *
        ((N_inf / diffusionCoeff a₀ a₁ N_inf) * statNegExp a₀ a₁ b N_inf v *
          statTailInt V_F a₀ a₁ b N_inf v) - N_inf / diffusionCoeff a₀ a₁ N_inf) v := by
  refine (((hasDerivAt_statNegExp a₀ a₁ b N_inf v).const_mul _).mul
    (hasDerivAt_statTailInt V_F a₀ a₁ b N_inf v)).congr_deriv ?_
  linear_combination -(N_inf / diffusionCoeff a₀ a₁ N_inf) *
    statNegExp_mul_statPosExp a₀ a₁ b N_inf v

/-- At the firing threshold `V_F`, `stationaryDensity` vanishes whenever `V_R ≤ V_F`. -/
theorem stationaryDensity_apply_V_F {V_R V_F a₀ a₁ b N_inf : ℝ} (hVR : V_R ≤ V_F) :
    stationaryDensity V_R V_F a₀ a₁ b N_inf V_F = 0 := by
  rw [stationaryDensity_def, max_eq_left hVR, intervalIntegral.integral_same, mul_zero]

/-- Nonnegativity of `stationaryDensity` on `(-∞, V_F]` for `a₀ > 0`, `a₁ ≥ 0`, `N_inf ≥ 0`,
and `V_R ≤ V_F`. -/
theorem stationaryDensity_nonneg {V_R V_F a₀ a₁ b N_inf v : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 ≤ a₁) (hN : 0 ≤ N_inf) (hVR : V_R ≤ V_F) (hv : v ≤ V_F) :
    0 ≤ stationaryDensity V_R V_F a₀ a₁ b N_inf v := by
  rw [stationaryDensity_def]
  have hA : 0 < diffusionCoeff a₀ a₁ N_inf := diffusionCoeff_pos ha₀ ha₁ hN
  have hint : 0 ≤ ∫ ω in (max v V_R)..V_F,
      Real.exp ((driftCoeff b N_inf ω ^ 2) / (2 * diffusionCoeff a₀ a₁ N_inf)) :=
    intervalIntegral.integral_nonneg (max_le hv hVR) fun _ _ ↦ (Real.exp_pos _).le
  exact mul_nonneg (mul_nonneg (div_nonneg hN hA.le) (Real.exp_pos _).le) hint

/-- Strict positivity of `stationaryDensity` strictly below the firing threshold (`v < V_F`)
when `V_R < V_F`, `a₀ > 0`, `a₁ ≥ 0`, and `N_inf > 0`. -/
theorem stationaryDensity_pos {V_R V_F a₀ a₁ b N_inf v : ℝ}
    (hVR : V_R < V_F) (ha₀ : 0 < a₀) (ha₁ : 0 ≤ a₁) (hN : 0 < N_inf) (hv : v < V_F) :
    0 < stationaryDensity V_R V_F a₀ a₁ b N_inf v := by
  rw [stationaryDensity_def]
  have hA : 0 < diffusionCoeff a₀ a₁ N_inf := diffusionCoeff_pos ha₀ ha₁ hN.le
  have hmax : max v V_R < V_F := max_lt hv hVR
  have hcont : Continuous (statPosExp a₀ a₁ b N_inf) := continuous_statPosExp a₀ a₁ b N_inf
  have hint : 0 < ∫ ω in (max v V_R)..V_F,
      Real.exp ((driftCoeff b N_inf ω ^ 2) / (2 * diffusionCoeff a₀ a₁ N_inf)) :=
    intervalIntegral.integral_pos hmax hcont.continuousOn
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨V_F, right_mem_Icc.mpr hmax.le, Real.exp_pos _⟩
  exact mul_pos (mul_pos (div_pos hN hA) (Real.exp_pos _)) hint

/-- Global continuity of `stationaryDensity` as a function of the membrane potential `v`. -/
theorem continuous_stationaryDensity (V_R V_F a₀ a₁ b N_inf : ℝ) :
    Continuous (stationaryDensity V_R V_F a₀ a₁ b N_inf) := by
  have hF : Continuous (statPosExp a₀ a₁ b N_inf) := continuous_statPosExp a₀ a₁ b N_inf
  have h_prim : Continuous (fun u : ℝ ↦ ∫ ω in (0 : ℝ)..u, statPosExp a₀ a₁ b N_inf ω) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hF.intervalIntegrable a b) 0
  have h_tail : Continuous (statTailInt V_F a₀ a₁ b N_inf) := by
    have h_eq : statTailInt V_F a₀ a₁ b N_inf =
        fun u ↦ (∫ ω in (0 : ℝ)..V_F, statPosExp a₀ a₁ b N_inf ω) -
          ∫ ω in (0 : ℝ)..u, statPosExp a₀ a₁ b N_inf ω := by
      ext u; unfold statTailInt
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable u 0) (hF.intervalIntegrable 0 V_F),
        intervalIntegral.integral_symm 0 u]; ring
    rw [h_eq]; exact continuous_const.sub h_prim
  have h_pref : Continuous (fun v : ℝ ↦
      (N_inf / diffusionCoeff a₀ a₁ N_inf) * statNegExp a₀ a₁ b N_inf v) := by
    have heq : (fun v : ℝ ↦ (N_inf / diffusionCoeff a₀ a₁ N_inf) * statNegExp a₀ a₁ b N_inf v) =
        fun v : ℝ ↦ (N_inf / diffusionCoeff a₀ a₁ N_inf) *
          Real.exp (-((-v + b * N_inf) ^ 2) / (2 * diffusionCoeff a₀ a₁ N_inf)) := by
      ext v; simp only [statNegExp, driftCoeff_def]
    rw [heq]; fun_prop
  have h_eq : stationaryDensity V_R V_F a₀ a₁ b N_inf =
      fun v : ℝ ↦ ((N_inf / diffusionCoeff a₀ a₁ N_inf) * statNegExp a₀ a₁ b N_inf v) *
        statTailInt V_F a₀ a₁ b N_inf (max v V_R) := by
    ext v; rw [stationaryDensity_def]; rfl
  rw [h_eq]; exact h_pref.mul (h_tail.comp (continuous_id.max continuous_const))

/-- Continuity of `stationaryDensity` on `(-∞, V_F]`. -/
theorem continuousOn_stationaryDensity (V_R V_F a₀ a₁ b N_inf : ℝ) :
    ContinuousOn (stationaryDensity V_R V_F a₀ a₁ b N_inf) (Iic V_F) :=
  (continuous_stationaryDensity V_R V_F a₀ a₁ b N_inf).continuousOn

/-- Derivative of `stationaryDensity` on the left region `v < V_R`. -/
theorem hasDerivAt_stationaryDensity_left {V_R V_F a₀ a₁ b N_inf v : ℝ} (hv : v ∈ Iio V_R) :
    HasDerivAt (stationaryDensity V_R V_F a₀ a₁ b N_inf)
      ((driftCoeff b N_inf v / diffusionCoeff a₀ a₁ N_inf) *
        stationaryDensity V_R V_F a₀ a₁ b N_inf v) v := by
  have heq : stationaryDensity V_R V_F a₀ a₁ b N_inf =ᶠ[nhds v]
      fun x : ℝ ↦ (N_inf / diffusionCoeff a₀ a₁ N_inf) * statNegExp a₀ a₁ b N_inf x *
        statTailInt V_F a₀ a₁ b N_inf V_R := by
    filter_upwards [isOpen_Iio.mem_nhds hv] with x hx
    rw [stationaryDensity_def, max_eq_right hx.le]; rfl
  rw [stationaryDensity_def, max_eq_right hv.le]
  exact (hasDerivAt_leftBranch V_F a₀ a₁ b N_inf V_R v).congr_of_eventuallyEq heq

/-- Derivative of `stationaryDensity` for all `v > V_R`. -/
theorem hasDerivAt_stationaryDensity_of_gt {V_R V_F a₀ a₁ b N_inf v : ℝ} (hv : V_R < v) :
    HasDerivAt (stationaryDensity V_R V_F a₀ a₁ b N_inf)
      ((driftCoeff b N_inf v / diffusionCoeff a₀ a₁ N_inf) *
          stationaryDensity V_R V_F a₀ a₁ b N_inf v - N_inf / diffusionCoeff a₀ a₁ N_inf) v := by
  have heq : stationaryDensity V_R V_F a₀ a₁ b N_inf =ᶠ[nhds v]
      fun x : ℝ ↦ (N_inf / diffusionCoeff a₀ a₁ N_inf) * statNegExp a₀ a₁ b N_inf x *
        statTailInt V_F a₀ a₁ b N_inf x := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with x hx
    rw [stationaryDensity_def, max_eq_left hx.le]; rfl
  rw [stationaryDensity_def, max_eq_left hv.le]
  exact (hasDerivAt_rightBranch V_F a₀ a₁ b N_inf v).congr_of_eventuallyEq heq

/-- Derivative of `stationaryDensity` on the interior right region `(V_R, V_F)`. -/
theorem hasDerivAt_stationaryDensity_right {V_R V_F a₀ a₁ b N_inf v : ℝ} (hv : v ∈ Ioo V_R V_F) :
    HasDerivAt (stationaryDensity V_R V_F a₀ a₁ b N_inf)
      ((driftCoeff b N_inf v / diffusionCoeff a₀ a₁ N_inf) *
          stationaryDensity V_R V_F a₀ a₁ b N_inf v - N_inf / diffusionCoeff a₀ a₁ N_inf) v :=
  hasDerivAt_stationaryDensity_of_gt hv.1

/-- Left-sided derivative of `stationaryDensity` at the firing threshold `V_F^-`. -/
theorem hasDerivWithinAt_stationaryDensity_V_F {V_R V_F a₀ a₁ b N_inf : ℝ} (hVR : V_R < V_F) :
    HasDerivWithinAt (stationaryDensity V_R V_F a₀ a₁ b N_inf)
      (-(N_inf / diffusionCoeff a₀ a₁ N_inf)) (Iic V_F) V_F := by
  have hd := hasDerivAt_stationaryDensity_of_gt (V_F := V_F) (a₀ := a₀) (a₁ := a₁) (b := b)
    (N_inf := N_inf) hVR
  rw [stationaryDensity_apply_V_F hVR.le, mul_zero, zero_sub] at hd; exact hd.hasDerivWithinAt

/-- Left-sided derivative of `stationaryDensity` at the reset potential `V_R^-`. -/
theorem hasDerivWithinAt_stationaryDensity_left_V_R (V_R V_F a₀ a₁ b N_inf : ℝ) :
    HasDerivWithinAt (stationaryDensity V_R V_F a₀ a₁ b N_inf)
      ((driftCoeff b N_inf V_R / diffusionCoeff a₀ a₁ N_inf) *
        stationaryDensity V_R V_F a₀ a₁ b N_inf V_R) (Iio V_R) V_R := by
  rw [stationaryDensity_def, max_eq_right le_rfl]
  exact (hasDerivAt_leftBranch V_F a₀ a₁ b N_inf V_R V_R).hasDerivWithinAt.congr
    (fun x hx ↦ by rw [stationaryDensity_def, max_eq_right (le_of_lt hx)]; rfl)
    (by rw [stationaryDensity_def, max_eq_right le_rfl]; rfl)

/-- Right-sided derivative of `stationaryDensity` at the reset potential `V_R^+`. -/
theorem hasDerivWithinAt_stationaryDensity_right_V_R (V_R V_F a₀ a₁ b N_inf : ℝ) :
    HasDerivWithinAt (stationaryDensity V_R V_F a₀ a₁ b N_inf)
      ((driftCoeff b N_inf V_R / diffusionCoeff a₀ a₁ N_inf) *
          stationaryDensity V_R V_F a₀ a₁ b N_inf V_R -
        N_inf / diffusionCoeff a₀ a₁ N_inf) (Ioi V_R) V_R := by
  rw [stationaryDensity_def, max_eq_left le_rfl]
  exact (hasDerivAt_rightBranch V_F a₀ a₁ b N_inf V_R).hasDerivWithinAt.congr
    (fun x hx ↦ by rw [stationaryDensity_def, max_eq_left (le_of_lt hx)]; rfl)
    (by rw [stationaryDensity_def, max_eq_left le_rfl]; rfl)

/-- Stationary Fokker-Planck ODE `d/dv (h(v, N_inf) * p^∞ - a(N_inf) * dp^∞/dv) = 0` on
`(-∞, V_R)`. -/
theorem stationaryDensity_ode_left {V_R V_F a₀ a₁ b N_inf v : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 ≤ a₁) (hN : 0 ≤ N_inf) (hv : v ∈ Iio V_R) :
    deriv (fun w ↦ driftCoeff b N_inf w * stationaryDensity V_R V_F a₀ a₁ b N_inf w -
      diffusionCoeff a₀ a₁ N_inf * deriv (stationaryDensity V_R V_F a₀ a₁ b N_inf) w) v = 0 := by
  have hA : diffusionCoeff a₀ a₁ N_inf ≠ 0 := (diffusionCoeff_pos ha₀ ha₁ hN).ne'
  have hev : (fun w ↦ driftCoeff b N_inf w * stationaryDensity V_R V_F a₀ a₁ b N_inf w -
      diffusionCoeff a₀ a₁ N_inf * deriv (stationaryDensity V_R V_F a₀ a₁ b N_inf) w) =ᶠ[nhds v]
      (fun _ ↦ 0) := by
    filter_upwards [isOpen_Iio.mem_nhds hv] with w hw
    rw [(hasDerivAt_stationaryDensity_left hw).deriv, ← mul_assoc, mul_div_cancel₀ _ hA, sub_self]
  rw [hev.deriv_eq, deriv_const]

/-- Stationary Fokker-Planck ODE `d/dv (h(v, N_inf) * p^∞ - a(N_inf) * dp^∞/dv) = 0` on
`(V_R, V_F)`. -/
theorem stationaryDensity_ode_right {V_R V_F a₀ a₁ b N_inf v : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 ≤ a₁) (hN : 0 ≤ N_inf) (hv : v ∈ Ioo V_R V_F) :
    deriv (fun w ↦ driftCoeff b N_inf w * stationaryDensity V_R V_F a₀ a₁ b N_inf w -
      diffusionCoeff a₀ a₁ N_inf * deriv (stationaryDensity V_R V_F a₀ a₁ b N_inf) w) v = 0 := by
  have hA : diffusionCoeff a₀ a₁ N_inf ≠ 0 := (diffusionCoeff_pos ha₀ ha₁ hN).ne'
  have hev : (fun w ↦ driftCoeff b N_inf w * stationaryDensity V_R V_F a₀ a₁ b N_inf w -
      diffusionCoeff a₀ a₁ N_inf * deriv (stationaryDensity V_R V_F a₀ a₁ b N_inf) w) =ᶠ[nhds v]
      (fun _ ↦ N_inf) := by
    filter_upwards [isOpen_Ioi.mem_nhds hv.1] with w hw
    rw [(hasDerivAt_stationaryDensity_of_gt hw).deriv, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hA,
      mul_div_cancel₀ _ hA, sub_sub_cancel]
  rw [hev.deriv_eq, deriv_const]

/-- Implicit firing-rate boundary condition `-a(N_inf) * ∂_v p^∞(V_F^-) = N_inf`. -/
theorem stationaryDensity_firingRate {V_R V_F a₀ a₁ b N_inf : ℝ}
    (hVR : V_R < V_F) (ha₀ : 0 < a₀) (ha₁ : 0 ≤ a₁) (hN : 0 ≤ N_inf) :
    -diffusionCoeff a₀ a₁ N_inf *
      derivWithin (stationaryDensity V_R V_F a₀ a₁ b N_inf) (Iic V_F) V_F = N_inf := by
  have hA : diffusionCoeff a₀ a₁ N_inf ≠ 0 := (diffusionCoeff_pos ha₀ ha₁ hN).ne'
  have hd := (hasDerivWithinAt_stationaryDensity_V_F (a₀ := a₀) (a₁ := a₁) (b := b)
    (N_inf := N_inf) hVR).derivWithin (uniqueDiffWithinAt_Iic V_F)
  rw [hd, neg_mul_neg, mul_div_cancel₀ _ hA]

/-- Strict positivity `0 < 1 + a₁ * ∂_v p^∞(V_F^-)` of the self-consistent firing-rate
denominator for `stationaryDensity`. -/
theorem stationaryDensity_firing_denom_pos {V_R V_F a₀ a₁ b N_inf : ℝ}
    (hVR : V_R < V_F) (ha₀ : 0 < a₀) (ha₁ : 0 ≤ a₁) (hN : 0 ≤ N_inf) :
    0 < 1 + a₁ * derivWithin (stationaryDensity V_R V_F a₀ a₁ b N_inf) (Iic V_F) V_F := by
  have hA : 0 < diffusionCoeff a₀ a₁ N_inf := diffusionCoeff_pos ha₀ ha₁ hN
  have hd := (hasDerivWithinAt_stationaryDensity_V_F (a₀ := a₀) (a₁ := a₁) (b := b)
    (N_inf := N_inf) hVR).derivWithin (uniqueDiffWithinAt_Iic V_F)
  have hAne : a₀ + a₁ * N_inf ≠ 0 := by rw [← diffusionCoeff_def]; exact hA.ne'
  have hsimp : 1 + a₁ * derivWithin (stationaryDensity V_R V_F a₀ a₁ b N_inf) (Iic V_F) V_F =
      a₀ / diffusionCoeff a₀ a₁ N_inf := by rw [hd, diffusionCoeff_def]; field_simp [hAne]; ring
  rw [hsimp]; exact div_pos ha₀ hA

/-- Self-consistent firing-rate recovery: evaluating `firingRateFromSlope` on the left-sided
boundary slope `∂_v p^∞(V_F^-)` of `stationaryDensity` recovers `N_inf`. -/
theorem firingRateFromSlope_stationaryDensity {V_R V_F a₀ a₁ b N_inf : ℝ}
    (hVR : V_R < V_F) (ha₀ : 0 < a₀) (ha₁ : 0 ≤ a₁) (hN : 0 ≤ N_inf) :
    firingRateFromSlope a₀ a₁
      (derivWithin (stationaryDensity V_R V_F a₀ a₁ b N_inf) (Iic V_F) V_F) = N_inf := by
  have hden := stationaryDensity_firing_denom_pos (b := b) hVR ha₀ ha₁ hN
  exact ((firingRate_eq_iff hden.ne').1
    (stationaryDensity_firingRate (b := b) hVR ha₀ ha₁ hN).symm).symm

/-- Flux-jump boundary condition `∂_v p^∞(V_R^-) = ∂_v p^∞(V_R^+) + N_inf / a(N_inf)` at `V_R`. -/
theorem stationaryDensity_deriv_jump (V_R V_F a₀ a₁ b N_inf : ℝ) :
    derivWithin (stationaryDensity V_R V_F a₀ a₁ b N_inf) (Iio V_R) V_R =
      derivWithin (stationaryDensity V_R V_F a₀ a₁ b N_inf) (Ioi V_R) V_R +
        N_inf / diffusionCoeff a₀ a₁ N_inf := by
  rw [(hasDerivWithinAt_stationaryDensity_left_V_R V_R V_F a₀ a₁ b N_inf).derivWithin
      (uniqueDiffWithinAt_Iio V_R),
    (hasDerivWithinAt_stationaryDensity_right_V_R V_R V_F a₀ a₁ b N_inf).derivWithin
      (uniqueDiffWithinAt_Ioi V_R)]
  ring

/-- Concrete nonlinear non-vacuity witness at `V_R = 1`, `V_F = 2`, `a₀ = 1`, `a₁ = 1 / 10`,
`b = 3 / 2`, and `N_inf = 1` verifying positivity below `V_F`, vanishing at `V_F`, the stationary
ODE on `(-∞, 1)` and `(1, 2)`, self-consistent firing-rate recovery via `firingRateFromSlope`,
and the reset-derivative jump. -/
theorem stationaryDensity_witness :
    (0 < stationaryDensity 1 2 1 (1 / 10) (3 / 2) 1 0) ∧
    (stationaryDensity 1 2 1 (1 / 10) (3 / 2) 1 2 = 0) ∧
    (deriv (fun w ↦ driftCoeff (3 / 2) 1 w * stationaryDensity 1 2 1 (1 / 10) (3 / 2) 1 w -
      diffusionCoeff 1 (1 / 10) 1 *
        deriv (stationaryDensity 1 2 1 (1 / 10) (3 / 2) 1) w) 0 = 0) ∧
    (deriv (fun w ↦ driftCoeff (3 / 2) 1 w * stationaryDensity 1 2 1 (1 / 10) (3 / 2) 1 w -
      diffusionCoeff 1 (1 / 10) 1 *
        deriv (stationaryDensity 1 2 1 (1 / 10) (3 / 2) 1) w) (3 / 2) = 0) ∧
    (firingRateFromSlope 1 (1 / 10)
      (derivWithin (stationaryDensity 1 2 1 (1 / 10) (3 / 2) 1) (Iic 2) 2) = 1) ∧
    (derivWithin (stationaryDensity 1 2 1 (1 / 10) (3 / 2) 1) (Iio 1) 1 =
      derivWithin (stationaryDensity 1 2 1 (1 / 10) (3 / 2) 1) (Ioi 1) 1 +
        1 / diffusionCoeff 1 (1 / 10) 1) :=
  ⟨stationaryDensity_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    stationaryDensity_apply_V_F (by norm_num),
    stationaryDensity_ode_left (V_R := 1) (V_F := 2) (a₀ := 1) (a₁ := 1 / 10) (b := 3 / 2)
      (N_inf := 1) (v := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    stationaryDensity_ode_right (V_R := 1) (V_F := 2) (a₀ := 1) (a₁ := 1 / 10) (b := 3 / 2)
      (N_inf := 1) (v := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩,
    firingRateFromSlope_stationaryDensity (V_R := 1) (V_F := 2) (a₀ := 1) (a₁ := 1 / 10)
      (b := 3 / 2) (N_inf := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    stationaryDensity_deriv_jump 1 2 1 (1 / 10) (3 / 2) 1⟩

/-! ### Relative Entropy Functionals and Convexity Bounds -/

/-- Half-line relative entropy functional `∫ v in Iic V_F, G (p v / p_inf v) * p_inf v` on
`(-∞, V_F]` comparing a density `p` against a stationary density `p_inf`. -/
def halfLineRelativeEntropy (G p p_inf : ℝ → ℝ) (V_F : ℝ) : ℝ :=
  ∫ v in Iic V_F, G (p v / p_inf v) * p_inf v

lemma halfLineRelativeEntropy_def (G p p_inf : ℝ → ℝ) (V_F : ℝ) :
    halfLineRelativeEntropy G p p_inf V_F = ∫ v in Iic V_F, G (p v / p_inf v) * p_inf v := by rfl

/-- Truncated relative entropy functional `∫ v in V_L..V_F, G (p v / p_inf v) * p_inf v`
measuring discrepancy between `p` and a reference stationary density `p_inf` on `[V_L, V_F]`. -/
def relativeEntropy (G p p_inf : ℝ → ℝ) (V_L V_F : ℝ) : ℝ :=
  ∫ v in V_L..V_F, G (p v / p_inf v) * p_inf v

lemma relativeEntropy_def (G p p_inf : ℝ → ℝ) (V_L V_F : ℝ) :
    relativeEntropy G p p_inf V_L V_F = ∫ v in V_L..V_F, G (p v / p_inf v) * p_inf v := by rfl

/-- Quadratic relative entropy generator `G(x) = (x - 1)^2 / 2`. -/
def quadraticEntropyGen (x : ℝ) : ℝ := (x - 1) ^ 2 / 2

lemma quadraticEntropyGen_def (x : ℝ) : quadraticEntropyGen x = (x - 1) ^ 2 / 2 := by rfl

@[simp]
lemma quadraticEntropyGen_nonneg (x : ℝ) : 0 ≤ quadraticEntropyGen x := by
  rw [quadraticEntropyGen_def]; positivity

@[simp]
lemma quadraticEntropyGen_one : quadraticEntropyGen 1 = 0 := by
  rw [quadraticEntropyGen_def]; norm_num

/-- Convexity of `quadraticEntropyGen` on `[0, ∞)`. -/
theorem convexOn_quadraticEntropyGen : ConvexOn ℝ (Ici 0) quadraticEntropyGen := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [quadraticEntropyGen_def, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hdiff : a * ((x - 1) ^ 2 / 2) + (1 - a) * ((y - 1) ^ 2 / 2) -
      (a * x + (1 - a) * y - 1) ^ 2 / 2 = a * (1 - a) * (x - y) ^ 2 / 2 := by ring
  linarith [show 0 ≤ a * (1 - a) * (x - y) ^ 2 / 2 by positivity]

/-- Vanishing of `halfLineRelativeEntropy` when `p = p_inf` is strictly positive on `(-∞, V_F)`
and `G 1 = 0`. -/
theorem halfLineRelativeEntropy_self_eq_zero {G : ℝ → ℝ} (hG_one : G 1 = 0)
    {p : ℝ → ℝ} {V_F : ℝ} (hp : ∀ v ∈ Iio V_F, 0 < p v) :
    halfLineRelativeEntropy G p p V_F = 0 := by
  rw [halfLineRelativeEntropy_def, integral_Iic_eq_integral_Iio]
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ ?_
  rw [div_self (hp v hv).ne', hG_one, zero_mul]

/-- Vanishing of `relativeEntropy` when `p = p_inf` is strictly positive on `(V_L, V_F)` and
`G 1 = 0`. -/
theorem relativeEntropy_self_eq_zero {G : ℝ → ℝ} (hG_one : G 1 = 0)
    {p : ℝ → ℝ} {V_L V_F : ℝ} (hV : V_L ≤ V_F) (hp : ∀ v ∈ Ioo V_L V_F, 0 < p v) :
    relativeEntropy G p p V_L V_F = 0 := by
  rw [relativeEntropy_def]
  have hae : (fun v ↦ G (p v / p v) * p v) =ᵐ[volume.restrict (uIoc V_L V_F)] fun _ ↦ 0 := by
    rw [uIoc_of_le hV, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [div_self (hp v hv).ne', hG_one, zero_mul]
  rw [intervalIntegral.integral_congr_ae_restrict hae, intervalIntegral.integral_zero]

/-- Nonnegativity of `halfLineRelativeEntropy` with `quadraticEntropyGen` on `(-∞, V_F]`
whenever `p_inf > 0` on `(-∞, V_F)` and the integrand is integrable on `(-∞, V_F]`. -/
theorem halfLineRelativeEntropy_quadratic_nonneg {p p_inf : ℝ → ℝ} {V_F : ℝ}
    (hp_inf : ∀ v ∈ Iio V_F, 0 < p_inf v)
    (hint : IntegrableOn (fun v ↦ quadraticEntropyGen (p v / p_inf v) * p_inf v) (Iic V_F)) :
    0 ≤ halfLineRelativeEntropy quadraticEntropyGen p p_inf V_F := by
  rw [halfLineRelativeEntropy_def, integral_Iic_eq_integral_Iio]
  have hzero : (0 : ℝ) = ∫ _ in Iio V_F, (0 : ℝ) := by simp
  rw [hzero]
  exact setIntegral_mono_on integrableOn_zero (hint.mono_set Iio_subset_Iic_self)
    measurableSet_Iio fun v hv ↦ mul_nonneg (quadraticEntropyGen_nonneg _) (hp_inf v hv).le

/-- Nonnegativity of the quadratic relative entropy on `[V_L, V_F]` whenever `p_inf > 0` on
`(V_L, V_F)` and the integrand is interval integrable. -/
theorem relativeEntropy_quadratic_nonneg {p p_inf : ℝ → ℝ} {V_L V_F : ℝ}
    (hV : V_L ≤ V_F) (hp_inf : ∀ v ∈ Ioo V_L V_F, 0 < p_inf v)
    (hint : IntervalIntegrable
      (fun v ↦ quadraticEntropyGen (p v / p_inf v) * p_inf v) volume V_L V_F) :
    0 ≤ relativeEntropy quadraticEntropyGen p p_inf V_L V_F := by
  rw [relativeEntropy_def]
  have hzero : (0 : ℝ) = ∫ _ in V_L..V_F, (0 : ℝ) := by simp
  rw [hzero]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hV intervalIntegrable_const hint fun v hv ↦
    mul_nonneg (quadraticEntropyGen_nonneg _) (hp_inf v hv).le

private lemma convexOn_Ici_zero_tangent {G : ℝ → ℝ}
    (hG_conv : ConvexOn ℝ (Ici 0) G) (hG_one : G 1 = 0) :
    ∃ c : ℝ, ∀ x : ℝ, 0 ≤ x → c * (x - 1) ≤ G x := by
  let S : Set ℝ := (fun u ↦ (G u - G 1) / (u - 1)) '' Ico 0 1
  have hS_ne : S.Nonempty := ⟨(G 0 - G 1) / (0 - 1), 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(G 2 - G 1) / (2 - 1), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hG_conv.secant_mono (a := 1) (x := u) (y := 2)
      (by norm_num) hu.1 (by norm_num) hu.2.ne (by norm_num) (hu.2.le.trans (by norm_num))
  refine ⟨sSup S, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x 1 with hxlt | rfl | hxgt
  · have hle : (G x - G 1) / (x - 1) ≤ sSup S := le_csSup hS_bdd ⟨x, ⟨hx, hxlt⟩, rfl⟩
    have hneg : x - 1 < 0 := sub_neg.mpr hxlt
    have hmul := mul_le_mul_of_nonpos_right hle hneg.le
    rwa [div_mul_cancel₀ _ hneg.ne, hG_one, sub_zero] at hmul
  · simp [hG_one]
  · have h_upper : sSup S ≤ (G x - G 1) / (x - 1) := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hG_conv.secant_mono (a := 1) (x := u) (y := x)
        (by norm_num) hu.1 hx hu.2.ne hxgt.ne' (hu.2.le.trans hxgt.le)
    have hpos : 0 < x - 1 := sub_pos.mpr hxgt
    have hmul := mul_le_mul_of_nonneg_right h_upper hpos.le
    rwa [div_mul_cancel₀ _ hpos.ne', hG_one, sub_zero] at hmul

/-- Nonnegativity of `halfLineRelativeEntropy` on `(-∞, V_F]` for any convex generator `G` on
`[0, ∞)` with `G 1 = 0`, provided `p ≥ 0` and `p_inf > 0` on `(-∞, V_F)`, equal mass on
`(-∞, V_F]`, and integrability on `(-∞, V_F]`. -/
theorem halfLineRelativeEntropy_nonneg_of_convex {G p p_inf : ℝ → ℝ} {V_F : ℝ}
    (hG_conv : ConvexOn ℝ (Ici 0) G) (hG_one : G 1 = 0)
    (hpos : ∀ v ∈ Iio V_F, 0 ≤ p v ∧ 0 < p_inf v)
    (hmass : ∫ v in Iic V_F, p v = ∫ v in Iic V_F, p_inf v)
    (hint_p : IntegrableOn p (Iic V_F)) (hint_pinf : IntegrableOn p_inf (Iic V_F))
    (hint_ent : IntegrableOn (fun v ↦ G (p v / p_inf v) * p_inf v) (Iic V_F)) :
    0 ≤ halfLineRelativeEntropy G p p_inf V_F := by
  obtain ⟨c, hc⟩ := convexOn_Ici_zero_tangent hG_conv hG_one
  have hint_lin : IntegrableOn (fun v ↦ c * (p v - p_inf v)) (Iic V_F) :=
    (hint_p.sub hint_pinf).const_mul c
  have hmono : (∫ v in Iio V_F, c * (p v - p_inf v)) ≤
      ∫ v in Iio V_F, G (p v / p_inf v) * p_inf v := by
    refine setIntegral_mono_on (hint_lin.mono_set Iio_subset_Iic_self)
      (hint_ent.mono_set Iio_subset_Iic_self) measurableSet_Iio fun v hv ↦ ?_
    obtain ⟨hpv, hpinfv⟩ := hpos v hv
    have hmul := mul_le_mul_of_nonneg_right (hc _ (div_nonneg hpv hpinfv.le)) hpinfv.le
    rwa [mul_assoc, sub_mul, div_mul_cancel₀ _ hpinfv.ne', one_mul] at hmul
  have hlin_zero : (∫ v in Iio V_F, c * (p v - p_inf v)) = 0 := by
    rw [← integral_Iic_eq_integral_Iio, integral_const_mul, integral_sub hint_p hint_pinf,
      hmass, sub_self, mul_zero]
  rw [halfLineRelativeEntropy_def, integral_Iic_eq_integral_Iio]; linarith

/-- Nonnegativity of `relativeEntropy` on `[V_L, V_F]` for any convex generator `G` on `[0, ∞)`
with `G 1 = 0`, provided `p ≥ 0` and `p_inf > 0` on `(V_L, V_F)`, equal mass over `[V_L, V_F]`,
and interval integrability. -/
theorem relativeEntropy_nonneg_of_convex {G p p_inf : ℝ → ℝ} {V_L V_F : ℝ}
    (hV : V_L ≤ V_F) (hG_conv : ConvexOn ℝ (Ici 0) G) (hG_one : G 1 = 0)
    (hpos : ∀ v ∈ Ioo V_L V_F, 0 ≤ p v ∧ 0 < p_inf v)
    (hmass : ∫ v in V_L..V_F, p v = ∫ v in V_L..V_F, p_inf v)
    (hint_p : IntervalIntegrable p volume V_L V_F)
    (hint_pinf : IntervalIntegrable p_inf volume V_L V_F)
    (hint_ent : IntervalIntegrable (fun v ↦ G (p v / p_inf v) * p_inf v) volume V_L V_F) :
    0 ≤ relativeEntropy G p p_inf V_L V_F := by
  obtain ⟨c, hc⟩ := convexOn_Ici_zero_tangent hG_conv hG_one
  have hint_lin : IntervalIntegrable (fun v ↦ c * (p v - p_inf v)) volume V_L V_F :=
    (hint_p.sub hint_pinf).const_mul c
  have hmono : (∫ v in V_L..V_F, c * (p v - p_inf v)) ≤
      ∫ v in V_L..V_F, G (p v / p_inf v) * p_inf v := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hV hint_lin hint_ent fun v hv ↦ ?_
    obtain ⟨hpv, hpinfv⟩ := hpos v hv
    have hmul := mul_le_mul_of_nonneg_right (hc _ (div_nonneg hpv hpinfv.le)) hpinfv.le
    rwa [mul_assoc, sub_mul, div_mul_cancel₀ _ hpinfv.ne', one_mul] at hmul
  have hlin_zero : (∫ v in V_L..V_F, c * (p v - p_inf v)) = 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_p hint_pinf,
      hmass, sub_self, mul_zero]
  rw [relativeEntropy_def]; linarith

/-- Nonnegativity of the quadratic relative entropy relative to `stationaryDensity` on
`[V_L, V_F]`. -/
theorem relativeEntropy_quadratic_stationaryDensity_nonneg
    {p : ℝ → ℝ} {V_L V_R V_F a₀ a₁ b N_inf : ℝ}
    (hV : V_L ≤ V_F) (hVR : V_R < V_F) (ha₀ : 0 < a₀) (ha₁ : 0 ≤ a₁) (hN : 0 < N_inf)
    (hint : IntervalIntegrable
      (fun v ↦ quadraticEntropyGen (p v / stationaryDensity V_R V_F a₀ a₁ b N_inf v) *
        stationaryDensity V_R V_F a₀ a₁ b N_inf v) volume V_L V_F) :
    0 ≤ relativeEntropy quadraticEntropyGen p (stationaryDensity V_R V_F a₀ a₁ b N_inf) V_L V_F :=
  relativeEntropy_quadratic_nonneg hV
    (fun _ hv ↦ stationaryDensity_pos hVR ha₀ ha₁ hN hv.2) hint

/-- Nonnegativity of the convex relative entropy relative to `stationaryDensity` on `[V_L, V_F]`
for any nonnegative `p` of equal mass on `[V_L, V_F]`. -/
theorem relativeEntropy_stationaryDensity_nonneg_of_convex
    {G p : ℝ → ℝ} {V_L V_R V_F a₀ a₁ b N_inf : ℝ}
    (hV : V_L ≤ V_F) (hVR : V_R < V_F) (ha₀ : 0 < a₀) (ha₁ : 0 ≤ a₁) (hN : 0 < N_inf)
    (hG_conv : ConvexOn ℝ (Ici 0) G) (hG_one : G 1 = 0) (hp : ∀ v ∈ Ioo V_L V_F, 0 ≤ p v)
    (hmass : ∫ v in V_L..V_F, p v = ∫ v in V_L..V_F, stationaryDensity V_R V_F a₀ a₁ b N_inf v)
    (hint_p : IntervalIntegrable p volume V_L V_F)
    (hint_ent : IntervalIntegrable
      (fun v ↦ G (p v / stationaryDensity V_R V_F a₀ a₁ b N_inf v) *
        stationaryDensity V_R V_F a₀ a₁ b N_inf v) volume V_L V_F) :
    0 ≤ relativeEntropy G p (stationaryDensity V_R V_F a₀ a₁ b N_inf) V_L V_F :=
  relativeEntropy_nonneg_of_convex hV hG_conv hG_one
    (fun v hv ↦ ⟨hp v hv, stationaryDensity_pos hVR ha₀ ha₁ hN hv.2⟩) hmass hint_p
    ((continuous_stationaryDensity V_R V_F a₀ a₁ b N_inf).intervalIntegrable V_L V_F) hint_ent

end Papers.arxiv_2305_00275
end
